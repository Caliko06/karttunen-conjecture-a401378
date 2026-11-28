#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <cmath>

using u64 = uint64_t;
using u128 = __uint128_t;

u64 mulmod(u64 a, u64 b, u64 m) {
    return (u64)((u128)a * b % m);
}
u64 powmod(u64 a, u64 e, u64 m) {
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

std::vector<u64> sieve_primes(u64 limit) {
    std::vector<bool> isp(limit + 1, true);
    isp[0] = isp[1] = false;
    for (u64 i = 2; i * i <= limit; i++)
        if (isp[i])
            for (u64 j = i * i; j <= limit; j += i) isp[j] = false;
    std::vector<u64> ps;
    for (u64 i = 2; i <= limit; i++) if (isp[i]) ps.push_back(i);
    return ps;
}

// Compute exact prime factors of Phi_r(p) when it fits in u128, or via modular sieve + 64-bit cofactor!
int main() {
    auto primes = sieve_primes(500000);
    std::unordered_map<u64, int> pidx;
    for (int i = 0; i < (int)primes.size(); i++) pidx[primes[i]] = i;

    // Odd prime exponents r
    std::vector<u64> odd_r;
    for (u64 p : primes) {
        if (p >= 3 && p <= 2000) odd_r.push_back(p);
    }

    // Inverted modular index!
    // Let M = 2500 primes (up toprimes[2499] = 22307).
    // For EVERY prime q in primes (up to 500,000), q-1 = 2^s * m.
    // Actually, for Phi_r(p) <= 2^127, we can factor Phi_r(p) directly using trial by q == 1 (mod 2r) and Miller-Rabin/Pollard!
    // EVEN BETTER: Let's use the inverted index for ALL primes q <= 500,000 to see how smooth Phi_r(p) can get for ANY r <= 2000!
    const int M = 1500; // first 1500 primes (up to 12553)
    const int R = (int)odd_r.size(); // 302 odd primes up to 2000

    // Store log_sum[i][ri] = sum of v_q(Phi_r(p_i)) * log(q) for q <= p_M? Wait: depends on interval [a, b]!
    // Instead, store for each (i, ri) the list of (q, v_q) for q <= 500,000!
    // Wait: how many pairs (p_i, q) have ord_q(p_i) = r_p (an odd prime <= 2000)?
    // For fixed p_i and q, ord_q(p_i) is a SINGLE number! So across ALL 302 values of r, a given (p_i, q) hits AT MOST ONE r (plus possibly q = r if p_i == 1 mod q)!
    // THAT MEANS ACROSS ALL 302 VALUES OF r, EACH (p_i, q) CONTRIBUTES AT MOST 2 ENTRIES TOTAL!!
    // WAIT A SECOND! 1500 * 41538 = 6.2e7 pairs, and ONLY when (q-1) has an odd prime factor <= 2000 AND p_i^((q-1)/r) != 1 or ord_q(p_i) = r!
    // In fact, ord_q(p_i) = r ONLY happens with probability 1/((q-1)/r) = r/(q-1)!!
    // Summing r/(q-1) over r | (q-1) and q <= 500,000 gives ONLY ~5 entries per q per p_i? No: sum_{q <= 500000} sum_{r | q-1} (r-1)/(q-1) is TINY: sum_{r=3}^{2000} (r-1) * sum_{k <= 500000/(2r)} 1/(2kr) = sum_{r=3}^{2000} ((r-1)/(2r)) * log(500000/(2r)) ~ 1000 * 4 = 4000 entries PER p_i across ALL r <= 2000 and ALL q <= 500,000!!
    // 1500 * 4000 = 6 MILLION ENTRIES TOTAL FOR ALL r <= 2000 AND ALL q <= 500,000!!

    std::cout << "Building inverted cyclotomic factor table for M=" << M << " primes, r <= 2000, q <= 500000..." << std::endl;

    // Map odd prime r -> index 0..R-1
    std::vector<int> r_to_idx(2005, -1);
    for (int ri = 0; ri < R; ri++) r_to_idx[odd_r[ri]] = ri;

    // Pre-group q by odd prime divisors r of q-1
    std::vector<std::vector<u64>> qs_for_r(R);
    for (u64 q : primes) {
        if (q == 2) continue;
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
        if (m > 1 && m <= 2000 && r_to_idx[m] != -1) {
            qs_for_r[r_to_idx[m]].push_back(q);
        }
    }

    // For each i in 0..M-1 and ri in 0..R-1, collect hits (q, mult)
    struct Hit {  u64 q; int mult; };
    // Let's do per-p_i processing or store compactly!
    // First, let's check for EVERY p_i (i < M), does ANY r <= 2000 make Phi_r(p_i) COMPLETELY 500,000-smooth, or 500,000-smooth times ONE prime Q?!
    int smooth_count = 0;
    std::vector<std::vector<std::pair<int, std::vector<u64>>>> clean_options(M);
    // Store options where ALL prime factors (or all except 1 cofactor) are found!

    for (int i = 0; i < M; i++) {
        u64 p = primes[i];
        double logp = std::log((double)p);
        double logpm1 = std::log((double)(p - 1));

        for (int ri = 0; ri < R; ri++) {
            u64 r = odd_r[ri];
            double log_phi = r * logp - logpm1;
            if (r <= 10) {
                // exact log_phi
                double ex = 0;
                u128 v = 1, pw = 1;
                bool ov = false;
                for (u64 k = 1; k < r; k++) {
                    if (pw > (~(u128)0) / p) { ov = true; break; }
                    pw *= p;
                    v += pw;
                }
                if (!ov) log_phi = std::log((double)v);
            }

            double cov = 0.0;
            std::vector<u64> qfacs;
            if (p % r == 1) {
                qfacs.push_back(r);
                cov += std::log((double)r);
            }
            for (u64 q : qs_for_r[ri]) {
                if (q == p) continue;
                if (powmod(p, r, q) == 1) {
                    // Since r is prime and p != 1 mod q (unless q | p-1), check p % q != 1
                    if (p % q != 1) {
                        qfacs.push_back(q);
                        int vq = 1;
                        u64 qpw = q;
                        while (q <= 1000000000ULL && qpw <= (~0ULL) / q) {
                            qpw *= q;
                            if (powmod(p, r, qpw) == 1) vq++;
                            else break;
                        }
                        cov += vq * std::log((double)q);
                    }
                }
            }
            double rem_log = log_phi - cov;
            // Notice: if rem_log < 0.05, then Phi_r(p) is COMPLETELY 500,000-SMOOTH!
            // What if rem_log < 2 * log(500000) ~ 26.24? Then the cofactor is AT MOST ONE PRIME (or prime power if Q > 500000, wait: if rem_log < 2*log(500000), cofactor < 500000^2, so since it has NO prime factors <= 500000, ANY cofactor > 1 with rem_log < 26.24 IS GUARANTEED TO BE A SINGLE PRIME Q > 500,000!!)!
            if (rem_log < 26.20) {
                // Compute exact cofactor if possible (when Phi_r(p) fits in u128, or mark Q=0 if smooth!)
                if (rem_log < 0.05) {
                    clean_options[i].push_back({(int)r, qfacs});
                } else if (r * logp < 88.0) {
                    // Fits in u128! Compute exact cofactor Q!
                    u128 pw = 1, phi = 1;
                    for (u64 k = 1; k < r; k++) { pw *= p; phi += pw; }
                    for (u64 q : qfacs) {
                        while (phi % q == 0) phi /= q;
                    }
                    if (phi == 1) {
                        clean_options[i].push_back({(int)r, qfacs});
                    } else if (phi <= (~0ULL) && is_prime64((u64)phi)) {
                        qfacs.push_back((u64)phi);
                        clean_options[i].push_back({(int)r, qfacs});
                    }
                }
            }
        }
    }

    int zero_opt_primes = 0;
    for (int i = 0; i < 200; i++) {
        if (clean_options[i].empty()) {
            zero_opt_primes++;
            std::cout << "Prime p=" << primes[i] << " has NO (500k-smooth * 1-prime) option for r<=2000 (u128)!" << std::endl;
        }
    }
    std::cout << "Among first 200 primes, count with 0 options: " << zero_opt_primes << std::endl;

    // Now test ALL intervals [a, b] with 0 <= a < b < M!
    // Wait: in interval [a, b], S = {primes[a], ..., primes[b]}.
    // An option qfacs for p_i is:
    // - 0-clean for [a, b] if ALL q in qfacs satisfy primes[a] <= q <= primes[b]!
    // - 1-clean with wildcard Q if ALL q in qfacs EXCEPT ONE Q satisfy primes[a] <= q <= primes[b]!
    // Notice: if an option has >= 2 primes outside [primes[a], primes[b]], it CANNOT be used in [a, b]!
    // Wait: what if p_i had an option NOT in clean_options[i] (i.e. with >= 2 primes > 500,000)? Since primes[b] <= primes[M-1] < 500,000, ANY option with >= 2 distinct primes > 500,000 ALREADY has >= 2 primes outside [primes[a], primes[b]]!!
    // WAIT A SECOND!! ONLY EXCEPTION: a prime POWER Q^2 > 500,000^2 with Q > 500,000! (Extremely rare Wieferich-type, we can check separately!)
    // SO THIS CHECK OVER ALL INTERVALS [a, b] (0 <= a < b < M) IS **EXACT** FOR ALL r <= 2000 (up to u128 / 500k^2)!!

    int best_len = 0;
    for (int a = 0; a < M; a++) {
        u64 pa = primes[a];
        for (int b = a + 1; b < M; b++) {
            u64 pb = primes[b];
            bool possible = true;
            bool has_constraint = false;
            std::vector<u64> allowed_Q;

            for (int i = a; i <= b; i++) {
                bool is_0clean = false;
                std::vector<u64> my_Qs;
                for (auto &opt : clean_options[i]) {
                    u64 out_q = 0;
                    int out_cnt = 0;
                    for (u64 q : opt.second) {
                        if (q < pa || q > pb) {
                            out_cnt++;
                            out_q = q;
                            if (out_cnt >= 2) break;
                        }
                    }
                    if (out_cnt == 0) { is_0clean = true; break; }
                    if (out_cnt == 1) my_Qs.push_back(out_q);
                }
                if (is_0clean) continue;
                if (my_Qs.empty()) { possible = false; break; }
                std::sort(my_Qs.begin(), my_Qs.end());
                my_Qs.erase(std::unique(my_Qs.begin(), my_Qs.end()), my_Qs.end());
                if (!has_constraint) {
                    allowed_Q = std::move(my_Qs);
                    has_constraint = true;
                } else {
                    std::vector<u64> inter;
                    std::set_intersection(allowed_Q.begin(), allowed_Q.end(),
                                          my_Qs.begin(), my_Qs.end(),
                                          std::back_inserter(inter));
                    allowed_Q = std::move(inter);
                    if (allowed_Q.empty()) { possible = false; break; }
                }
            }
            if (possible) {
                std::cout << "COUNTEREXAMPLE FOUND!! a=" << a << " (p=" << pa << "), b=" << b << " (p=" << pb << ")!" << std::endl;
                if (has_constraint) std::cout << "Wildcard Q=" << allowed_Q[0] << std::endl;
                return 0;
            } else {
                // Track farthest i reached before failing!
            }
        }
    }
    std::cout << "Checked all " << (long long)M * (M - 1) / 2 << " intervals among first " << M << " primes for r <= 2000!" << std::endl;
    return 0;
}
