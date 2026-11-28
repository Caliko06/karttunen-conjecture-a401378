#include <iostream>
#include <vector>
#include <cstdint>
#include <cmath>
#include <numeric>
#include <algorithm>
#include <chrono>

using u64 = uint64_t;
using u128 = __uint128_t;

static inline u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static inline u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}
static inline u128 mulmod128(u128 a, u128 b, u128 m) {
    a %= m; b %= m;
    u128 res = 0;
    while (b > 0) {
        if (b & 1) res = (res >= m - a) ? (res - (m - a)) : (res + a);
        b >>= 1;
        if (b > 0) a = (a >= m - a) ? (a - (m - a)) : (a + a);
    }
    return res;
}
static inline u128 powmod128(u128 a, u128 e, u128 m) {
    u128 r = 1; a %= m;
    while (e > 0) {
        if (e & 1) r = mulmod128(r, a, m);
        a = mulmod128(a, a, m);
        e >>= 1;
    }
    return r;
}

bool is_prime64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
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
            x = f(x); y = f(f(y));
            u64 diff = x > y ? x - y : y - x;
            d = std::gcd(diff, n);
        }
        if (d != n) return d;
    }
}
void factor64_rec(u64 n, std::vector<u64>& facs) {
    if (n <= 1) return;
    if (is_prime64(n)) { facs.push_back(n); return; }
    u64 d = pollard_rho(n);
    factor64_rec(d, facs);
    factor64_rec(n / d, facs);
}

std::vector<uint32_t> sieve_u32(u64 limit) {
    std::vector<uint8_t> isp((limit >> 1) + 1, 1);
    isp[0] = 0;
    u64 sq = (u64)std::sqrt((double)limit);
    for (u64 i = 3; i <= sq; i += 2)
        if (isp[i >> 1])
            for (u64 j = i * i; j <= limit; j += 2 * i) isp[j >> 1] = 0;
    std::vector<uint32_t> ps;
    ps.reserve(limit / 15);
    ps.push_back(2);
    for (u64 i = 3; i <= limit; i += 2) if (isp[i >> 1]) ps.push_back((uint32_t)i);
    return ps;
}

int main() {
    const u64 LIMIT = 100000000ULL;
    auto primes = sieve_u32(LIMIT);

    auto odd_prime_order = [&](u64 x, u64 p) -> u64 {
        x %= p;
        if (x <= 1) return 0;
        u64 m = p - 1;
        while ((m & 1) == 0) m >>= 1;
        if (m < 3) return 0;
        if (powmod(x, m, p) != 1) return 0;
        std::vector<u64> pf;
        factor64_rec(m, pf);
        std::sort(pf.begin(), pf.end());
        pf.erase(std::unique(pf.begin(), pf.end()), pf.end());
        u64 ord = m;
        for (u64 q : pf) {
            while (ord % q == 0 && powmod(x, ord / q, p) == 1) ord /= q;
        }
        return is_prime64(ord) ? ord : 0;
    };

    // Moduli for checking pure power / equality
    const u64 M1 = 1000000007ULL, M2 = 1000000009ULL, M3 = 998244353ULL;

    u64 pure_p2_power = 0, pure_p1_power = 0;
    u64 wieferich_r1 = 0, wieferich_r2 = 0;
    u64 shared_Q_candidates = 0;

    for (size_t i = 1; i + 1 < primes.size(); i++) {
        u64 p1 = primes[i], p2 = primes[i + 1];
        u64 g = p2 - p1;
        u64 r1 = odd_prime_order(p2 - g, p2);
        u64 r2 = odd_prime_order(g, p1);

        int a = 0, c = 0;
        if (r1) {
            a = 1;
            u128 p2_sq = (u128)p2 * p2;
            while (powmod128(p1, r1, p2_sq) == 1) {
                a++;
                if (a >= 2) wieferich_r1++;
                if (p2_sq > (~(u128)0) / p2) break;
                p2_sq *= p2;
            }
            // Check if Phi_{r1}(p1) == p2^a!
            long double log_phi1 = (long double)r1 * std::log((long double)p1) - std::log((long double)(p1 - 1));
            long double log_p2a = (long double)a * std::log((long double)p2);
            if (std::fabsl(log_phi1 - log_p2a) < 0.01L) {
                // Exact mod check
                u64 lhs = (powmod(p1, r1, M1) + M1 - 1) % M1;
                u64 rhs = mulmod(p1 - 1, powmod(p2, a, M1), M1);
                if (lhs == rhs) {
                    pure_p2_power++;
                    std::cout << "!!! PURE POWER Phi_{r1}(p1) = p2^a: p1=" << p1 << ", p2=" << p2 << ", r1=" << r1 << ", a=" << a << std::endl;
                }
            }
        }
        if (r2) {
            c = 1;
            u128 p1_sq = (u128)p1 * p1;
            while (powmod128(p2, r2, p1_sq) == 1) {
                c++;
                if (c >= 2) wieferich_r2++;
                if (p1_sq > (~(u128)0) / p1) break;
                p1_sq *= p1;
            }
            long double log_phi2 = (long double)r2 * std::log((long double)p2) - std::log((long double)(p2 - 1));
            long double log_p1c = (long double)c * std::log((long double)p1);
            if (std::fabsl(log_phi2 - log_p1c) < 0.01L) {
                u64 lhs = (powmod(p2, r2, M1) + M1 - 1) % M1;
                u64 rhs = mulmod(p2 - 1, powmod(p1, c, M1), M1);
                if (lhs == rhs) {
                    pure_p1_power++;
                    std::cout << "!!! PURE POWER Phi_{r2}(p2) = p1^c: p1=" << p1 << ", p2=" << p2 << ", r2=" << r2 << ", c=" << c << std::endl;
                }
            }
        }
        if (r1 && r2) {
            // Check if Phi_{r1}(p1) / p2^a == Q^b AND Phi_{r2}(p2) / p1^c == Q^d for SOME single prime Q >= 3!
            // Note: Q | Phi_{r1}(p1) => Q == r1 (with b=1) or Q >= 2*r1 + 1.
            //       Q | Phi_{r2}(p2) => Q == r2 (with d=1) or Q >= 2*r2 + 1.
            // Thus log(Q) >= log(max(min_Q1, min_Q2)) >= log(7)!
            long double L1 = (long double)r1 * std::log((long double)p1) - std::log((long double)(p1 - 1)) - a * std::log((long double)p2);
            long double L2 = (long double)r2 * std::log((long double)p2) - std::log((long double)(p2 - 1)) - c * std::log((long double)p1);
            // Notice: for r >= 5, log((p^r - 1)/(p - 1)) = r log p - log(p - 1) - O(p^{-r}) (error < 10^{-6}!).
            // If L1 = b * log(Q) and L2 = d * log(Q), then L1 / b == L2 / d == log(Q)!
            // Also Q >= 2 * max(r1, r2) + 1 unless Q == r1 or Q == r2.
            u64 minQ = (r1 == r2) ? r1 : std::min(r1, r2);
            if (minQ < 5) minQ = 5;
            u64 max_b = (u64)(L1 / std::log((long double)minQ)) + 2;
            for (u64 b = 1; b <= max_b; b++) {
                long double logQ = L1 / b;
                if (logQ < 1.0L) break;
                long double d_est = L2 / logQ;
                u64 d = (u64)std::llround(d_est);
                if (d >= 1 && std::fabsl(d_est - (long double)d) < 1e-5L) {
                    // Check if logQ could correspond to an integer Q when logQ < 44 (fits in u64)!
                    if (logQ < 44.0L) {
                        u64 Q = (u64)std::llround(std::expl(logQ));
                        // Verify mod M1, M2
                        u64 inv_p2a = powmod(powmod(p2, a, M1), M1 - 2, M1);
                        u64 v1_m1 = mulmod(mulmod((powmod(p1, r1, M1) + M1 - 1) % M1, powmod(p1 - 1, M1 - 2, M1), M1), inv_p2a, M1);
                        if (v1_m1 == powmod(Q, b, M1)) {
                            shared_Q_candidates++;
                            std::cout << "CANDIDATE SHARED Q: p1=" << p1 << ", p2=" << p2 << ", r1=" << r1 << ", r2=" << r2
                                      << ", b=" << b << ", d=" << d << ", Q=" << Q << std::endl;
                        }
                    } else {
                        // Huge logQ >= 44! Check modular identity: (Phi_{r1}(p1)/p2^a)^d == (Phi_{r2}(p2)/p1^c)^b (mod M1, M2, M3)!!
                        auto eval_v1 = [&](u64 M) {
                            u64 num = (powmod(p1, r1, M) + M - 1) % M;
                            u64 den = mulmod(p1 - 1, powmod(p2, a, M), M);
                            return mulmod(num, powmod(den, M - 2, M), M);
                        };
                        auto eval_v2 = [&](u64 M) {
                            u64 num = (powmod(p2, r2, M) + M - 1) % M;
                            u64 den = mulmod(p2 - 1, powmod(p1, c, M), M);
                            return mulmod(num, powmod(den, M - 2, M), M);
                        };
                        if (powmod(eval_v1(M1), d, M1) == powmod(eval_v2(M1), b, M1) &&
                            powmod(eval_v1(M2), d, M2) == powmod(eval_v2(M2), b, M2) &&
                            powmod(eval_v1(M3), d, M3) == powmod(eval_v2(M3), b, M3)) {
                            shared_Q_candidates++;
                            std::cout << "HUGE SHARED Q CANDIDATE: p1=" << p1 << ", p2=" << p2
                                      << ", r1=" << r1 << ", r2=" << r2 << ", b=" << b << ", d=" << d << std::endl;
                        }
                    }
                }
            }
        }
    }

    std::cout << "=== EXACT CROSS-DIVISIBILITY VERIFICATION UP TO 10^8 ===" << std::endl;
    std::cout << "Pure powers Phi_{r1}(p1) = p2^a (b=0): " << pure_p2_power << std::endl;
    std::cout << "Pure powers Phi_{r2}(p2) = p1^c (d=0): " << pure_p1_power << std::endl;
    std::cout << "Wieferich cross hits (a >= 2): " << wieferich_r1 << ", (c >= 2): " << wieferich_r2 << std::endl;
    std::cout << "Double-cross shared-Q candidates (b>=1, d>=1): " << shared_Q_candidates << std::endl;
    return 0;
}
