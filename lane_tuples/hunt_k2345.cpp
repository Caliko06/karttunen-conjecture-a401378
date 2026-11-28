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

bool is_prime128(u128 n) {
    if (n <= ~0ULL) return is_prime64((u64)n);
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL,41ULL,43ULL,47ULL,53ULL}) {
        if (n % p == 0) return false;
    }
    u128 d = n - 1; int s = 0;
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

// Check if u128 v (> 1) is a prime power Q^b (b >= 1)! Returns Q if so, else 0.
u128 prime_power_base128(u128 v) {
    if (v <= 1) return 0;
    if (is_prime128(v)) return v;
    // Check b = 2..127
    long double lv = std::log((long double)v);
    for (int b = 2; b <= 127; b++) {
        long double q_est = std::expl(lv / b);
        if (q_est < 2.5L) break;
        u64 q0 = (u64)std::llround(q_est);
        for (u64 q = (q0 > 2 ? q0 - 1 : 2); q <= q0 + 1; q++) {
            u128 pw = 1;
            bool ov = false;
            for (int k = 0; k < b; k++) {
                if (pw > v / q) { ov = true; break; }
                pw *= q;
            }
            if (!ov && pw == v && is_prime64(q)) return q;
        }
    }
    return 0;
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

std::string to_str128(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

// Compute exact Phi_r(p) in u128 if no overflow; returns 0 on overflow
u128 calc_phi128(u64 p, u64 r) {
    u128 sum = 1, pw = 1;
    for (u64 k = 1; k < r; k++) {
        if (pw > (~(u128)0) / p) return 0;
        pw *= p;
        if (sum > (~(u128)0) - pw) return 0;
        sum += pw;
    }
    return sum;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    const u64 LIMIT = 100000000ULL; // 10^8
    auto primes = sieve_u32(LIMIT);
    size_t N = primes.size();

    // =========================================================================
    // PART A: Check ALL consecutive pairs up to 10^8 for r_i in {3, 5, 7, 11, 13}
    // Notice: for N = p_1^{r1-1} ... p_k^{rk-1} to have A401379(N) <= 1 on block S = [p_a, p_b],
    // EVERY i in [a, b] MUST have Phi_{r_i}(p_i) / (S-part) equal to 1 OR a prime power Q^b!
    // Wait: how often is Phi_r(p_i) / (S-part) a prime power Q^b (or 1)?!
    // Almost ONLY when Phi_r(p_i) ITSELF is prime (or Q^b), OR divided by a neighbor in S!
    // Even better: for k = 2, 3, 4, 5, S has ONLY 2..5 primes!
    // Let's test k = 2, 3, 4, 5 directly!
    // =========================================================================

    // First, let's test ALL primes p <= 10^7 across r in {3, 5, 7, 11, 13} (when Phi_r(p) < 2^128)
    // and ALL primes p <= 10^8 for r in {3, 5}!
    // Wait: for r=5 and p=10^8, p^4 = 10^32 < 3.4 * 10^38 = 2^128! IT FITS IN u128 UP TO p = 10^8!!
    // WAIT A SECOND!! BOTH r=3 AND r=5 FIT IN u128 ALL THE WAY UP TO p = 10^8!!
    // Let's check when r=7 fits in u128: p^6 < 3.4e38 => p <= 2,600,000!
    // When r=11 fits in u128: p^10 < 3.4e38 => p <= 7,100!
    // Let's verify k = 2, 3, 4, 5 for ALL (r_1, ..., r_k) in {3, 5}^k up to p = 10^8 (Wait: 5.76M primes * Miller-Rabin128? Filter by small prime trial division first!!).

    // Fast filter: precompute small primes == 1 mod 6 and == 1 mod 10!
    std::vector<u64> sp3 = {3, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397};
    std::vector<u64> sp5 = {5, 11, 31, 41, 61, 71, 101, 131, 151, 181, 191, 211, 241, 251, 271, 281, 311, 331, 401, 421, 431, 461, 491, 521, 541, 571, 601};

    // Function: given S = {primes[a..a+k-1]} and r in {3,5,7,11,13}, find if there is ANY r making Phi_r(p_i) 0-clean or 1-clean on S!
    // Wait: for a fixed prime p_i and small S around p_i (within [p_{i-4}, p_{i+4}]), ANY prime factor of Phi_r(p_i) in S MUST be one of the 8 neighbor primes!
    // If we strip ALL neighbor primes in [p_{i-4}, p_{i+4}] from Phi_r(p_i), if the remaining cofactor is NOT 1 and NOT a prime power Q^b, then Phi_r(p_i) CANNOT be <=1-clean on ANY block of length k <= 5 containing p_i!!
    // OH!! MY!! GOD!!
    // READ THAT AGAIN!!
    // Let N_i = {primes[max(0, i-4)] .. primes[min(N-1, i+4)]} (the 8 closest consecutive neighbors of p_i)!
    // Every block S of length k <= 5 containing p_i is a SUBSET of N_i!
    // Therefore, if we strip N_i from Phi_r(p_i) and get cofactor C:
    //   - First test small primes q in sp_r (excluding N_i): if TWO DISTINCT small primes q1, q2 divide Phi_r(p_i), REJECT IMMEDIATELY IN 20 NANOSECONDS!!
    //   - If ONE small prime q1 divides C: strip q1 completely; if remaining C' > 1, REJECT IMMEDIATELY (2+ primes outside N_i)!
    //   - If ZERO small primes divide C: test `prime_power_base128(C)` ONLY on the ~8% of primes surviving small trial division!
    // THAT MEANS WE ONLY DO ONE SCAN OVER i = 0..N-1 INSTEAD OF 2^k PER BLOCK, AND IT COVERS k = 2, 3, 4, 5 SIMULTANEOUSLY UP TO 10^8!!

    auto get_clean_Q = [&](size_t i, u64 r, const std::vector<u64>& spr, bool& ok, u128& Q_out, u64& used_nb_mask) {
        // used_nb_mask bit (j - (i-4)) set if neighbor primes[j] divides Phi_r(p_i)!
        ok = false; Q_out = 0; used_nb_mask = 0;
        u64 p = primes[i];
        u128 v = calc_phi128(p, r);
        if (v == 0) return; // overflow

        size_t lo = (i >= 4) ? (i - 4) : 0;
        size_t hi = std::min(N - 1, i + 4);

        // Quick small prime filter BEFORE u128 division!
        u64 found_sp = 0;
        for (u64 q : spr) {
            if (p % q == 0) continue;
            // Check if q | Phi_r(p) using 64-bit arithmetic!
            bool div = false;
            if (q == r) div = (p % r == 1);
            else {
                u64 pm = p % q;
                if (pm != 1) {
                    u64 pw = 1;
                    for (u64 e = 0; e < r; e++) pw = (pw * pm) % q;
                    div = (pw == 1);
                }
            }
            if (div) {
                // Is q in N_i?
                bool in_nb = false;
                for (size_t j = lo; j <= hi; j++) {
                    if (primes[j] == q) {
                        in_nb = true;
                        used_nb_mask |= (1ULL << (j - lo));
                        while (v % q == 0) v /= q;
                        break;
                    }
                }
                if (!in_nb) {
                    if (found_sp != 0) return; // ALREADY 2 external primes!!
                    found_sp = q;
                }
            }
        }
        // Also check any neighbor primes[j] > max(spr)
        u64 max_spr = spr.back();
        for (size_t j = lo; j <= hi; j++) {
            u64 nb = primes[j];
            if (nb == p || nb <= max_spr) continue;
            if (v % nb == 0) {
                used_nb_mask |= (1ULL << (j - lo));
                do { v /= nb; } while (v % nb == 0);
            }
        }
        if (found_sp != 0) {
            do { v /= found_sp; } while (v % found_sp == 0);
            if (v == 1) { ok = true; Q_out = found_sp; }
            return; // if v > 1, it has another prime factor != found_sp, so >= 2 external primes!
        }
        // Now found_sp == 0, v has NO prime factors in spr or N_i!
        if (v == 1) { ok = true; Q_out = 0; return; }
        u128 qb = prime_power_base128(v);
        if (qb != 0) { ok = true; Q_out = qb; }
    };

    // Let's run this for:
    // 1) r in {3, 5} up to p <= 10^8 (all 5,761,455 primes!)
    // 2) r in {3, 5, 7, 11, 13} up to p <= 7000 (all primes where r<=13 fits in u128), plus r=7 up to p <= 2,500,000!

    std::vector<u64> sp7, sp11, sp13;
    for (uint32_t q : primes) {
        if (q > 1000) break;
        if (q == 7 || q % 14 == 1) sp7.push_back(q);
        if (q == 11 || q % 22 == 1) sp11.push_back(q);
        if (q == 13 || q % 26 == 1) sp13.push_back(q);
    }

    struct Opt { uint16_t r; u128 Q; size_t lo_base; u64 nb_mask; };
    // Store per prime i up to 2,500,000 (183,072 primes) all clean options for r in {3, 5, 7, 11, 13}!
    size_t M_med = 0;
    while (M_med < N && primes[M_med] <= 2500000) M_med++;
    std::cout << "Scanning M_med = " << M_med << " primes (p <= 2,500,000) for r in {3, 5, 7, 11, 13}..." << std::endl;

    std::vector<std::vector<Opt>> opts(M_med);
    for (size_t i = 0; i < M_med; i++) {
        size_t lo = (i >= 4) ? (i - 4) : 0;
        bool ok; u128 Q; u64 mask;
        get_clean_Q(i, 3, sp3, ok, Q, mask); if (ok) opts[i].push_back({3, Q, lo, mask});
        get_clean_Q(i, 5, sp5, ok, Q, mask); if (ok) opts[i].push_back({5, Q, lo, mask});
        get_clean_Q(i, 7, sp7, ok, Q, mask); if (ok) opts[i].push_back({7, Q, lo, mask});
        if (primes[i] <= 7100) {
            get_clean_Q(i, 11, sp11, ok, Q, mask); if (ok) opts[i].push_back({11, Q, lo, mask});
        }
        if (primes[i] <= 1900) {
            get_clean_Q(i, 13, sp13, ok, Q, mask); if (ok) opts[i].push_back({13, Q, lo, mask});
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "Finished M_med scan in " << std::chrono::duration<double>(t1 - t0).count() << "s" << std::endl;

    // Test ALL blocks of length k = 2, 3, 4, 5 in 0..M_med-1!
    for (int k = 2; k <= 5; k++) {
        u64 counterexamples = 0;
        for (size_t a = 0; a + k <= M_med; a++) {
            size_t b = a + k - 1;
            bool possible = true;
            bool constrained = false;
            std::vector<u128> allowed_Q;

            for (size_t i = a; i <= b; i++) {
                bool zero_clean = false;
                std::vector<u128> my_Q;
                for (auto& o : opts[i]) {
                    // Check if any neighbor in o.nb_mask lies OUTSIDE [a, b]!
                    int out_cnt = (o.Q != 0) ? 1 : 0;
                    u128 the_Q = o.Q;
                    u64 m = o.nb_mask;
                    while (m) {
                        int bit = __builtin_ctzll(m);
                        size_t j = o.lo_base + bit;
                        if (j < a || j > b) {
                            out_cnt++;
                            the_Q = primes[j];
                        }
                        m &= m - 1;
                    }
                    if (out_cnt == 0) { zero_clean = true; break; }
                    if (out_cnt == 1) my_Q.push_back(the_Q);
                }
                if (zero_clean) continue;
                if (my_Q.empty()) { possible = false; break; }
                std::sort(my_Q.begin(), my_Q.end());
                my_Q.erase(std::unique(my_Q.begin(), my_Q.end()), my_Q.end());
                if (!constrained) {
                    allowed_Q = std::move(my_Q);
                    constrained = true;
                } else {
                    std::vector<u128> inter;
                    std::set_intersection(allowed_Q.begin(), allowed_Q.end(),
                                          my_Q.begin(), my_Q.end(),
                                          std::back_inserter(inter));
                    allowed_Q = std::move(inter);
                    if (allowed_Q.empty()) { possible = false; break; }
                }
            }
            if (possible) {
                counterexamples++;
                std::cout << "!!! COUNTEREXAMPLE k=" << k << " at p_a=" << primes[a] << "..p_b=" << primes[b] << std::endl;
            }
        }
        std::cout << "k=" << k << " (p <= 2,500,000, r in {3,5,7,[11,13]}): counterexamples = " << counterexamples << std::endl;
    }

    // =========================================================================
    // PART B: Push ALL THE WAY TO 10^8 on:
    //   - ALL consecutive pairs k=2 with r_i in {3, 5} (wait: 5.76M primes with r=3,5!)
    //   - Specifically twin primes (g=2), cousin (g=4), sexy (g=6), triplets, quadruplets up to 10^8!
    // Notice how fast r=3, 5 is with a rolling window of size 5!
    // =========================================================================
    std::cout << "\nScanning ALL primes up to 10^8 for k=2,3,4,5 with r_i in {3, 5}..." << std::endl;
    struct SmallOpt { uint16_t r; u128 Q; size_t lo_base; u64 nb_mask; };
    std::vector<SmallOpt> win[8];

    u64 ce_1e8[6] = {0};
    u64 twin_cnt = 0, cousin_cnt = 0, sexy_cnt = 0, triplet_cnt = 0, quad_cnt = 0;

    for (size_t i = 0; i < N; i++) {
        auto& cur = win[i & 7];
        cur.clear();
        size_t lo = (i >= 4) ? (i - 4) : 0;
        bool ok; u128 Q; u64 mask;
        get_clean_Q(i, 3, sp3, ok, Q, mask); if (ok) cur.push_back({3, Q, lo, mask});
        get_clean_Q(i, 5, sp5, ok, Q, mask); if (ok) cur.push_back({5, Q, lo, mask});

        if (i >= 1) {
            u64 g = primes[i] - primes[i - 1];
            if (g == 2) twin_cnt++;
            else if (g == 4) cousin_cnt++;
            else if (g == 6) sexy_cnt++;
        }
        if (i >= 2 && primes[i] - primes[i - 2] == 6) triplet_cnt++;
        if (i >= 3 && primes[i] - primes[i - 3] == 8) quad_cnt++;

        for (int k = 2; k <= 5; k++) {
            if (i + 1 < (size_t)k) continue;
            size_t a = i + 1 - k, b = i;
            bool possible = true, constrained = false;
            u128 q_cand[2]; int q_len = 0;

            for (size_t idx = a; idx <= b; idx++) {
                auto& v = win[idx & 7];
                bool zc = false;
                u128 my_q[2]; int my_len = 0;
                for (auto& o : v) {
                    int out_cnt = (o.Q != 0) ? 1 : 0;
                    u128 tq = o.Q;
                    u64 m = o.nb_mask;
                    while (m) {
                        int bit = __builtin_ctzll(m);
                        size_t j = o.lo_base + bit;
                        if (j < a || j > b) { out_cnt++; tq = primes[j]; }
                        m &= m - 1;
                    }
                    if (out_cnt == 0) { zc = true; break; }
                    if (out_cnt == 1) my_q[my_len++] = tq;
                }
                if (zc) continue;
                if (my_len == 0) { possible = false; break; }
                if (!constrained) {
                    for (int t = 0; t < my_len; t++) q_cand[t] = my_q[t];
                    q_len = my_len;
                    constrained = true;
                } else {
                    u128 nxt[2]; int nxt_len = 0;
                    for (int t1 = 0; t1 < q_len; t1++)
                        for (int t2 = 0; t2 < my_len; t2++)
                            if (q_cand[t1] == my_q[t2]) nxt[nxt_len++] = q_cand[t1];
                    q_len = nxt_len;
                    for (int t = 0; t < q_len; t++) q_cand[t] = nxt[t];
                    if (q_len == 0) { possible = false; break; }
                }
            }
            if (possible) {
                ce_1e8[k]++;
                std::cout << "!!! COUNTEREXAMPLE UP TO 10^8: k=" << k << ", p_a=" << primes[a] << "..p_b=" << primes[b] << std::endl;
            }
        }
    }
    auto t2 = std::chrono::steady_clock::now();
    std::cout << "Finished 10^8 scan in " << std::chrono::duration<double>(t2 - t1).count() << "s!" << std::endl;
    std::cout << "Counts in [2, 10^8]: twins(g=2)=" << twin_cnt << ", cousins(g=4)=" << cousin_cnt
              << ", sexy_adj(g=6)=" << sexy_cnt << ", triplets(span 6)=" << triplet_cnt
              << ", quadruplets(span 8)=" << quad_cnt << std::endl;
    for (int k = 2; k <= 5; k++) {
        std::cout << "  k=" << k << " (p <= 10^8, r_i in {3, 5}): counterexamples = " << ce_1e8[k] << std::endl;
    }
    return 0;
}
