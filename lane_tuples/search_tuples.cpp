#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cmath>
#include <numeric>
#include <iomanip>
#include <chrono>

using u64 = uint64_t;
using u128 = __uint128_t;

static inline u64 mulmod(u64 a, u64 b, u64 m) {
    return (u64)((u128)a * b % m);
}

static inline u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}

bool is_prime64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1, s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (u64 r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

u64 pollard_rho(u64 n) {
    if ((n & 1) == 0) return 2;
    if (is_prime64(n)) return n;
    for (u64 c = 1; ; c++) {
        auto f = [&](u64 x) { return (mulmod(x, x, n) + c) % n; };
        u64 x = 2, y = 2, d = 1;
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            u64 diff = x > y ? x - y : y - x;
            d = std::gcd(diff, n);
        }
        if (d != n) return d;
    }
}

void factor64_rec(u64 n, std::vector<u64>& facs) {
    if (n <= 1) return;
    if (is_prime64(n)) {
        facs.push_back(n);
        return;
    }
    u64 d = pollard_rho(n);
    factor64_rec(d, facs);
    factor64_rec(n / d, facs);
}

// Fast sieve up to limit
std::vector<uint32_t> sieve_u32(u64 limit) {
    std::vector<uint8_t> isp((limit >> 1) + 1, 1);
    isp[0] = 0; // 1 is not prime
    u64 sq = (u64)std::sqrt((double)limit);
    for (u64 i = 3; i <= sq; i += 2) {
        if (isp[i >> 1]) {
            for (u64 j = i * i; j <= limit; j += 2 * i) {
                isp[j >> 1] = 0;
            }
        }
    }
    std::vector<uint32_t> ps;
    ps.reserve(limit / 15);
    ps.push_back(2);
    for (u64 i = 3; i <= limit; i += 2) {
        if (isp[i >> 1]) ps.push_back((uint32_t)i);
    }
    return ps;
}

// Check if Phi_r(p) (when it fits in u128) has <= 1 prime factor outside S, and return distinct external prime factors if <= 2!
// Remember: every prime factor q of Phi_r(p) is either r (if p == 1 mod r, with v_r = 1) or q == 1 (mod 2r)!
struct ExtResult {
    int count; // 0, 1, 2, or 3 (>=3)
    u64 q1, q2;
};

// Check if u128 n is a prime or prime power!
bool is_u128_prime_or_square(u128 n, u64 r, u64& base_q) {
    if (n <= ~0ULL) {
        u64 n64 = (u64)n;
        if (is_prime64(n64)) { base_q = n64; return true; }
        u64 sq = (u64)std::round(std::sqrt((long double)n64));
        if ((u128)sq * sq == n && is_prime64(sq)) { base_q = sq; return true; }
        return false;
    }
    // For n > 2^64: check if perfect square of a 64-bit prime
    u64 sq = (u64)std::round(std::sqrt((long double)n));
    if ((u128)sq * sq == n && is_prime64(sq)) { base_q = sq; return true; }
    // Fermat / strong pseudoprime test in u128? Let's write u128 mulmod if needed, or trial divide by q == 1 mod 2r!
    return false;
}

// Exact u128 mulmod and Miller-Rabin for 128-bit numbers!
u128 mulmod128(u128 a, u128 b, u128 m) {
    a %= m; b %= m;
    u128 res = 0;
    while (b > 0) {
        if (b & 1) {
            if (res >= m - a) res = res - (m - a);
            else res += a;
        }
        b >>= 1;
        if (b > 0) {
            if (a >= m - a) a = a - (m - a);
            else a += a;
        }
    }
    return res;
}

u128 powmod128(u128 a, u128 e, u128 m) {
    u128 r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mulmod128(r, a, m);
        a = mulmod128(a, a, m);
        e >>= 1;
    }
    return r;
}

bool is_prime128(u128 n) {
    if (n <= ~0ULL) return is_prime64((u64)n);
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL,41ULL,43ULL,47ULL,53ULL}) {
        if (n % p == 0) return false;
    }
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (u64 a : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        u128 x = powmod128(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int i = 1; i < s; i++) {
            x = mulmod128(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

// Factor Phi_r(p) completely when r=3, 5, 7 for p up to 10^8!
// Wait: for r=3, Phi_3(p) = p^2 + p + 1 <= 10^16 + 10^8 + 1 < 2^54 (FITS IN u64!!)!
// For r=5, Phi_5(p) <= 10^32 < 2^107 (FITS IN u128!!)!
// Let's take advantage of u64 for r=3 (SUPER FAST!) and trial + 128-bit primality for r=5, 7!

ExtResult ext_phi3(u64 p, const u64* S, int k) {
    u64 v = p * p + p + 1;
    // Strip any primes in S
    for (int i = 0; i < k; i++) {
        u64 sp = S[i];
        if (sp != p && v % sp == 0) {
            do { v /= sp; } while (v % sp == 0);
        }
    }
    if (v == 1) return {0, 0, 0};
    if (is_prime64(v)) return {1, v, 0};
    // Check small factors 3, 7, 13, 19, 31, 37, 43, ... (all == 1 mod 6 or 3!)
    std::vector<u64> facs;
    factor64_rec(v, facs);
    std::sort(facs.begin(), facs.end());
    facs.erase(std::unique(facs.begin(), facs.end()), facs.end());
    if (facs.size() == 1) return {1, facs[0], 0};
    if (facs.size() == 2) return {2, facs[0], facs[1]};
    return {3, 0, 0};
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    const u64 LIMIT = 100000000ULL; // 10^8!
    std::cout << "Sieving primes up to " << LIMIT << "..." << std::endl;
    auto primes = sieve_u32(LIMIT);
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "Sieved " << primes.size() << " primes in "
              << std::chrono::duration<double>(t1 - t0).count() << "s" << std::endl;

    // 1. Check for ANY prime p <= 10^8 where Phi_3(p) = p^2 + p + 1 is:
    //    (a) a pure prime power Q^b (b >= 2), OR
    //    (b) p' * Q^b for consecutive prime p' = nextprime(p), OR
    //    (c) p_prev^c * Q^d for consecutive prime p_prev = prevprime(p)!
    // Wait: let's check ALL consecutive pairs (p_i, p_{i+1}) up to 10^8 for r1=3, r2=3 (sanity check)
    // AND find ALL p_i <= 10^8 where p_{i+1} | Phi_3(p_i) or p_i | Phi_3(p_{i+1})!
    u64 cnt_next_div_phi3 = 0, cnt_prev_div_phi3 = 0;
    for (size_t i = 0; i + 1 < primes.size(); i++) {
        u64 p1 = primes[i], p2 = primes[i + 1];
        u128 phi3_p1 = (u128)p1 * p1 + p1 + 1;
        u128 phi3_p2 = (u128)p2 * p2 + p2 + 1;
        if (phi3_p1 % p2 == 0) {
            cnt_next_div_phi3++;
            if (cnt_next_div_phi3 <= 15) {
                std::cout << "  p2 | Phi_3(p1): p1=" << p1 << ", p2=" << p2 << " (gap=" << (p2-p1)
                          << "), cofactor=" << (u64)(phi3_p1 / p2) << std::endl;
            }
        }
        if (phi3_p2 % p1 == 0) {
            cnt_prev_div_phi3++;
            if (cnt_prev_div_phi3 <= 15) {
                std::cout << "  p1 | Phi_3(p2): p1=" << p1 << ", p2=" << p2 << " (gap=" << (p2-p1)
                          << "), cofactor=" << (u64)(phi3_p2 / p1) << std::endl;
            }
        }
    }
    std::cout << "Up to 10^8 (" << primes.size() - 1 << " consecutive pairs): "
              << "p2 | Phi_3(p1) count = " << cnt_next_div_phi3
              << ", p1 | Phi_3(p2) count = " << cnt_prev_div_phi3 << std::endl;

    // 2. Check for ALL consecutive pairs up to 10^8 whether p2 | Phi_{r1}(p1) or p1 | Phi_{r2}(p2) for ANY odd prime r <= 200!
    std::vector<u64> odd_r;
    for (uint32_t p : primes) {
        if (p >= 3 && p <= 200) odd_r.push_back(p);
        if (p > 200) break;
    }
    // Wait: we proved p2 | Phi_{r1}(p1) <==> p2 == 1 (mod 2*r1) AND (-g)^{r1} == 1 (mod p2), i.e., powmod(g, r1, p2) == p2 - 1!
    // AND p1 | Phi_{r2}(p2) <==> p1 == 1 (mod 2*r2) AND powmod(g, r2, p1) == 1!
    // THAT TAKES O(1) TIME PER DIVISOR r OF (p-1)/2!! WE DON'T EVEN NEED TO LOOP OVER ALL r!!
    // WAIT A SECOND!!
    // Look at p1 | Phi_{r2}(p2) for ANY odd prime r2 >= 3 (UNBOUNDED r2!!):
    // Since p1 != r2 (by Bertrand's postulate!), p1 | Phi_{r2}(p2) for SOME odd prime r2 >= 3
    // IF AND ONLY IF ord_{p1}(g) IS AN ODD PRIME r2 >= 3!!
    // WAIT A SECOND!! READ THAT AGAIN!!
    // Let's check EVERY consecutive prime pair (p1, p2) up to 10^8 for whether:
    //   (A) ord_{p1}(p2 mod p1) = ord_{p1}(g) is an ODD PRIME r2 >= 3! (Wait: or a multiple? No, g^{r2} == 1 mod p1 with r2 prime and g != 1 mod p1 <==> ord_{p1}(g) == r2 IS AN ODD PRIME!!)
    //   (B) ord_{p2}(p1 mod p2) = ord_{p2}(p2 - g) is an ODD PRIME r1 >= 3! (<==> g^{r1} == -1 mod p2 with r1 odd prime and g != -1 mod p2 <==> ord_{p2}(g) == 2 * r1 FOR SOME ODD PRIME r1 >= 3!!)
    // OH!! MY!! GOD!!
    // WE CAN CHECK **ALL** UNBOUNDED ODD PRIMES r1, r2 AT ONCE FOR ALL 5.76 MILLION CONSECUTIVE PRIME PAIRS UP TO 10^8!!
    u64 cnt_any_r2 = 0, cnt_any_r1 = 0, cnt_both_cross = 0;
    // Wait: to find if ord_p(x) is an odd prime r:
    // Write p - 1 = 2^s * m (m odd).
    // x^m == 1 (mod p) MUST hold if ord_p(x) is an odd integer!
    // If x^m != 1 (mod p), then 2 | ord_p(x), so ord_p(x) CANNOT BE AN ODD PRIME!!
    // THAT SINGLE powmod(x, m, p) == 1 FILTERS OUT >= 75% OF ALL PAIRS IMMEDIATELY, AND THEN FACTORING m GIVES THE EXACT ODD ORDER!!

    auto odd_prime_order = [&](u64 x, u64 p) -> u64 {
        x %= p;
        if (x <= 1) return 0;
        u64 m = p - 1;
        while ((m & 1) == 0) m >>= 1;
        if (m < 3) return 0;
        if (powmod(x, m, p) != 1) return 0;
        // Compute exact order dividing m
        std::vector<u64> pf;
        factor64_rec(m, pf);
        std::sort(pf.begin(), pf.end());
        pf.erase(std::unique(pf.begin(), pf.end()), pf.end());
        u64 ord = m;
        for (u64 q : pf) {
            while (ord % q == 0 && powmod(x, ord / q, p) == 1) {
                ord /= q;
            }
        }
        return is_prime64(ord) ? ord : 0;
    };

    struct CrossHit { u64 p1, p2, r1, r2; };
    std::vector<CrossHit> both_hits;
    std::vector<CrossHit> r1_hits_sample, r2_hits_sample;

    for (size_t i = 1; i + 1 < primes.size(); i++) { // start at p1=3
        u64 p1 = primes[i], p2 = primes[i + 1];
        u64 g = p2 - p1;
        u64 r2 = odd_prime_order(g, p1);
        u64 r1 = odd_prime_order(p2 - g, p2); // p1 mod p2 == p2 - g!
        if (r1) {
            cnt_any_r1++;
            if (r1_hits_sample.size() < 15) r1_hits_sample.push_back({p1, p2, r1, 0});
        }
        if (r2) {
            cnt_any_r2++;
            if (r2_hits_sample.size() < 15) r2_hits_sample.push_back({p1, p2, 0, r2});
        }
        if (r1 && r2) {
            cnt_both_cross++;
            both_hits.push_back({p1, p2, r1, r2});
        }
    }

    auto t2 = std::chrono::steady_clock::now();
    std::cout << "\n=== UNBOUNDED EXPONENT CROSS-DIVISIBILITY CENSUS UP TO 10^8 ("
              << std::chrono::duration<double>(t2 - t1).count() << "s) ===" << std::endl;
    std::cout << "Pairs with p2 | Phi_{r1}(p1) for SOME odd prime r1 >= 3: " << cnt_any_r1 << std::endl;
    for (auto& h : r1_hits_sample)
        std::cout << "  [r1 hit] p1=" << h.p1 << ", p2=" << h.p2 << " (g=" << (h.p2-h.p1) << "), r1=" << h.r1 << std::endl;
    std::cout << "Pairs with p1 | Phi_{r2}(p2) for SOME odd prime r2 >= 3: " << cnt_any_r2 << std::endl;
    for (auto& h : r2_hits_sample)
        std::cout << "  [r2 hit] p1=" << h.p1 << ", p2=" << h.p2 << " (g=" << (h.p2-h.p1) << "), r2=" << h.r2 << std::endl;
    std::cout << "Pairs with BOTH p2 | Phi_{r1}(p1) AND p1 | Phi_{r2}(p2) (for ANY r1, r2 >= 3!): " << cnt_both_cross << std::endl;
    for (size_t idx = 0; idx < std::min<size_t>(25, both_hits.size()); idx++) {
        auto& h = both_hits[idx];
        std::cout << "  [BOTH!] p1=" << h.p1 << ", p2=" << h.p2 << " (g=" << (h.p2-h.p1)
                  << "), r1=" << h.r1 << ", r2=" << h.r2 << std::endl;
    }

    // For EVERY pair in both_hits where Phi_{r1}(p1) or Phi_{r2}(p2) fits in u128 (or check modularly!), check if they share a single external prime Q!
    // Even better: check if ANY pair in both_hits has A401379 <= 2!
    int both_checked_u128 = 0;
    for (auto& h : both_hits) {
        double l1 = h.r1 * std::log((double)h.p1);
        double l2 = h.r2 * std::log((double)h.p2);
        if (l1 < 88.0 && l2 < 88.0) {
            both_checked_u128++;
            u128 v1 = 1, pw1 = 1;
            for (u64 k = 1; k < h.r1; k++) { pw1 *= h.p1; v1 += pw1; }
            while (v1 % h.p2 == 0) v1 /= h.p2;
            u128 v2 = 1, pw2 = 1;
            for (u64 k = 1; k < h.r2; k++) { pw2 *= h.p2; v2 += pw2; }
            while (v2 % h.p1 == 0) v2 /= h.p1;
            bool p1_prime = (v1 == 1) || is_prime128(v1);
            bool p2_prime = (v2 == 1) || is_prime128(v2);
            if (p1_prime && p2_prime) {
                std::cout << "  >>> NEAR-MISS / HIT IN BOTH_HITS: p1=" << h.p1 << ", p2=" << h.p2
                          << ", r1=" << h.r1 << ", r2=" << h.r2
                          << " | v1_prime=" << p1_prime << ", v2_prime=" << p2_prime << std::endl;
                if (v1 == v2 || v1 == 1 || v2 == 1) {
                    std::cout << "  !!! COUNTEREXAMPLE FOUND !!!" << std::endl;
                }
            }
        }
    }
    std::cout << "Checked " << both_checked_u128 << " / " << both_hits.size() << " double-cross pairs in u128." << std::endl;

    return 0;
}
