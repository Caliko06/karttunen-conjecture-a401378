#include <iostream>
#include <vector>
#include <cstdint>
#include <cmath>
#include <algorithm>

using u64 = uint64_t;
using u128 = __uint128_t;

u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}

std::vector<u64> sieve_primes(u64 limit) {
    std::vector<bool> isp(limit + 1, true);
    isp[0] = isp[1] = false;
    for (u64 i = 2; i * i <= limit; i++)
        if (isp[i]) for (u64 j = i * i; j <= limit; j += i) isp[j] = false;
    std::vector<u64> ps;
    for (u64 i = 2; i <= limit; i++) if (isp[i]) ps.push_back(i);
    return ps;
}

int main() {
    const int M = 2500; // first 2500 primes, up to 22307
    auto primes = sieve_primes(25000);
    std::vector<u64> odd_r;
    for (u64 p : primes) if (p >= 3 && p <= 5000) odd_r.push_back(p);
    int R = (int)odd_r.size();
    std::vector<int> r_to_idx(5005, -1);
    for (int ri = 0; ri < R; ri++) r_to_idx[odd_r[ri]] = ri;

    // Only primes q <= primes[M-1] can EVER be part of a 0-clean factorization in [a, b] (b < M)!
    u64 PMAX = primes[M - 1];
    std::vector<std::vector<u64>> qs_for_r(R);
    for (int qi = 1; qi < M; qi++) {
        u64 q = primes[qi];
        u64 m = q - 1;
        while ((m & 1) == 0) m >>= 1;
        for (int ri = 0; ri < R; ri++) {
            u64 r = odd_r[ri];
            if (r * r > m) break;
            if (m % r == 0) {
                qs_for_r[ri].push_back(q);
                while (m % r == 0) m /= r;
            }
        }
        if (m > 1 && m <= 5000 && r_to_idx[m] != -1) qs_for_r[r_to_idx[m]].push_back(q);
    }

    // For each i < M, find ALL r <= 5000 such that Phi_r(p_i) is PMAX-smooth!
    // Record (min_q, max_q) for each PMAX-smooth factorization!
    // Because F(p_i, r) subseteq [p_a, p_b] <==> min_q >= p_a AND max_q <= p_b!!
    std::vector<std::vector<std::pair<u64, u64>>> zero_clean_bounds(M);
    int total_smooth_pairs = 0;

    for (int i = 0; i < M; i++) {
        u64 p = primes[i];
        double logp = std::log((double)p);
        double logpm1 = std::log((double)(p - 1));
        for (int ri = 0; ri < R; ri++) {
            u64 r = odd_r[ri];
            double log_phi = r * logp - logpm1;
            if (r <= 7) {
                u128 pw = 1, v = 1;
                for (u64 k = 1; k < r; k++) { pw *= p; v += pw; }
                log_phi = std::log((double)v);
            }
            double cov = 0.0;
            u64 mn_q = ~0ULL, mx_q = 0;
            if (p % r == 1 && r <= PMAX) {
                cov += std::log((double)r);
                mn_q = std::min(mn_q, r);
                mx_q = std::max(mx_q, r);
            }
            for (u64 q : qs_for_r[ri]) {
                if (q == p) continue;
                if (powmod(p, r, q) == 1 && p % q != 1) {
                    mn_q = std::min(mn_q, q);
                    mx_q = std::max(mx_q, q);
                    int vq = 1;
                    u64 qpw = q;
                    while (qpw <= (~0ULL) / q) {
                        qpw *= q;
                        if (powmod(p, r, qpw) == 1) vq++;
                        else break;
                    }
                    cov += vq * std::log((double)q);
                }
            }
            if (std::abs(log_phi - cov) < 0.02) {
                zero_clean_bounds[i].push_back({mn_q, mx_q});
                total_smooth_pairs++;
            }
        }
    }
    std::cout << "Total PMAX-smooth (p_i, r) pairs for M=" << M << " (PMAX=" << PMAX << "), r<=5000: " << total_smooth_pairs << std::endl;

    // Count for EVERY interval [a, b] (0 <= a < b < M) how many primes in [a, b] are NOT 0-clean!
    int min_dirty_ge3 = 999999;
    for (int a = 0; a < M; a++) {
        u64 pa = primes[a];
        for (int b = a + 1; b < M; b++) {
            u64 pb = primes[b];
            int dirty = 0;
            for (int i = a; i <= b; i++) {
                bool ok = false;
                for (auto & pr : zero_clean_bounds[i]) {
                    if (pr.first >= pa && pr.second <= pb) { ok = true; break; }
                }
                if (!ok) {
                    dirty++;
                    if (dirty > 3 && (b - a + 1) >= 3) {
                        // keep exact only when dirty <= 3
                    }
                }
            }
            if (dirty <= 1) {
                std::cout << "ALERT dirty=" << dirty << " on [" << pa << ", " << pb << "] (len=" << (b-a+1) << ")!" << std::endl;
            }
            if (b - a + 1 >= 3 && dirty < min_dirty_ge3) {
                min_dirty_ge3 = dirty;
                std::cout << "New min dirty for len>=3: dirty=" << dirty << " on [" << pa << ", " << pb << "] (len=" << (b-a+1) << ")" << std::endl;
            }
            if (dirty == 2 && b - a + 1 >= 3) {
                std::cout << "dirty==2 (len=" << (b-a+1) << "): [" << pa << ", " << pb << "]" << std::endl;
            }
        }
    }
    return 0;
}
