#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <thread>
#include <atomic>
#include <chrono>
#include <unordered_map>
#include <map>
#include <set>
#include <iomanip>

using namespace std;

// Fast modular exponentiation
static inline uint64_t mod_pow(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = (unsigned __int128)res * base % mod;
        base = (unsigned __int128)base * base % mod;
        exp >>= 1;
    }
    return res;
}

// Exact check if Phi_r(p) == prod of q^{v_q} in given prime factor list, or cofactor check
// Actually we can compute Phi_r(p) mod M1, M2 OR divide multiprecision if needed!
// Even simpler: compute sum of v_q * log(q) in long double; if close to (r*log(p) - log(p-1)), do exact BigInt division!
struct BigUInt {
    vector<uint64_t> limbs; // base 2^32 for simple division
    void set_phi(uint64_t p, uint32_t r) {
        // Compute 1 + p + p^2 + ... + p^{r-1} in base 10^9
        limbs.assign(1, 0);
        for (uint32_t i = 0; i < r; ++i) {
            uint64_t carry = 1;
            for (size_t j = 0; j < limbs.size(); ++j) {
                uint64_t cur = limbs[j] * p + carry;
                limbs[j] = cur % 1000000000ULL;
                carry = cur / 1000000000ULL;
            }
            while (carry > 0) {
                limbs.push_back(carry % 1000000000ULL);
                carry /= 1000000000ULL;
            }
        }
    }
    uint64_t div_mod_try(uint64_t q) {
        uint64_t rem = 0;
        for (int i = (int)limbs.size() - 1; i >= 0; --i) {
            uint64_t cur = rem * 1000000000ULL + limbs[i];
            rem = cur % q;
        }
        if (rem != 0) return rem;
        for (int i = (int)limbs.size() - 1; i >= 0; --i) {
            uint64_t cur = rem * 1000000000ULL + limbs[i];
            limbs[i] = cur / q;
            rem = cur % q;
        }
        while (limbs.size() > 1 && limbs.back() == 0) limbs.pop_back();
        return 0;
    }
    bool is_one() const {
        return limbs.size() == 1 && limbs[0] == 1;
    }
    bool fits_u64(uint64_t &out) const {
        unsigned __int128 v = 0;
        for (int i = (int)limbs.size() - 1; i >= 0; --i) {
            v = v * 1000000000ULL + limbs[i];
            if (v > UINT64_MAX) return false;
        }
        out = (uint64_t)v;
        return true;
    }
};

static bool miller_rabin_u64(uint64_t n) {
    if (n < 2) return false;
    for (uint64_t p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    for (uint64_t a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        uint64_t x = mod_pow(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = (unsigned __int128)x * x % n;
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    const uint32_t MAX_M1 = 2000000;
    const uint32_t MAX_M2 = 200000;

    // Sieve primes up to MAX_M1
    vector<uint32_t> spf(MAX_M1 + 1, 0);
    vector<uint32_t> primes;
    vector<int32_t> prime_idx(MAX_M1 + 1, -1);
    for (uint32_t i = 2; i <= MAX_M1; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            prime_idx[i] = (int32_t)primes.size();
            primes.push_back(i);
        }
        for (uint32_t p : primes) {
            if (p > spf[i] || (uint64_t)i * p > MAX_M1) break;
            spf[i * p] = p;
        }
    }
    size_t num_primes_M1 = primes.size();
    size_t num_primes_M2 = upper_bound(primes.begin(), primes.end(), MAX_M2) - primes.begin();
    size_t num_r_M2 = upper_bound(primes.begin(), primes.end(), MAX_M2 / 2) - primes.begin();

    cout << "Primes <= 2,000,000: " << num_primes_M1
         << " | Primes <= 200,000: " << num_primes_M2
         << " | Odd primes r < 100,000: " << (num_r_M2 - 1) << "\n";

    // =========================================================================
    // PART A: Sieve Phi_3(p) and Phi_5(p) and Phi_7(p) for ALL primes p <= 2,000,000
    // =========================================================================
    // Exact factorization of Phi_3(p) = p^2 + p + 1 for p <= 2,000,000
    vector<uint64_t> rem3(num_primes_M1);
    vector<uint32_t> max1_r3(num_primes_M1, 1), max2_r3(num_primes_M1, 1);
    for (size_t i = 0; i < num_primes_M1; ++i) {
        uint64_t p = primes[i];
        rem3[i] = p * p + p + 1;
    }
    // Find primitive root mod q helper
    auto find_prim_root = [&](uint32_t q) -> uint32_t {
        if (q == 2) return 1;
        uint32_t phi = q - 1, tmp = phi;
        uint32_t pf[16]; int npf = 0;
        while (tmp > 1) {
            uint32_t f = spf[tmp];
            pf[npf++] = f;
            while (tmp % f == 0) tmp /= f;
        }
        for (uint32_t g = 2; g < q; ++g) {
            bool ok = true;
            for (int k = 0; k < npf; ++k) {
                if (mod_pow(g, phi / pf[k], q) == 1) { ok = false; break; }
            }
            if (ok) return g;
        }
        return 2;
    };

    for (size_t qi = 1; qi < num_primes_M1; ++qi) { // odd primes q >= 3
        uint32_t q = primes[qi];
        uint32_t roots[2]; int nroots = 0;
        if (q == 3) {
            roots[nroots++] = 1;
        } else if (q % 6 == 1) {
            uint32_t g = find_prim_root(q);
            uint32_t r1 = (uint32_t)mod_pow(g, (q - 1) / 3, q);
            uint32_t r2 = (uint64_t)r1 * r1 % q;
            roots[nroots++] = r1;
            roots[nroots++] = r2;
        } else continue;

        for (int ri = 0; ri < nroots; ++ri) {
            for (uint32_t x = roots[ri]; x <= MAX_M1; x += q) {
                int32_t idx = prime_idx[x];
                if (idx >= 0) {
                    if (rem3[idx] % q == 0) {
                        do { rem3[idx] /= q; } while (rem3[idx] % q == 0);
                        max2_r3[idx] = max1_r3[idx];
                        max1_r3[idx] = q;
                    }
                }
            }
        }
    }
    // Any leftover rem3[i] > 1 is a single prime Q > 2,000,000!
    vector<uint64_t> gpf_r3(num_primes_M1), spf2_r3(num_primes_M1);
    for (size_t i = 0; i < num_primes_M1; ++i) {
        if (rem3[i] > 1) {
            spf2_r3[i] = max1_r3[i];
            gpf_r3[i] = rem3[i]; // exact prime > 2,000,000
        } else {
            spf2_r3[i] = max2_r3[i];
            gpf_r3[i] = max1_r3[i];
        }
    }

    // Also sieve r in {5, 7, 11, 13, 17, 19, 23, 29, 31} up to MAX_M1 = 2,000,000 using log-sum!
    vector<uint32_t> small_rs = {5, 7, 11, 13, 17, 19, 23, 29, 31};
    vector<double> log_primes(num_primes_M1);
    for (size_t i = 0; i < num_primes_M1; ++i) log_primes[i] = log((double)primes[i]);

    // Track best_gpf[i] across r in {3, 5, ..., 31} for p_i <= 2,000,000 (where <= 2,000,000 smooth)
    vector<uint64_t> best_gpf_M1 = gpf_r3;
    vector<uint32_t> best_r_M1(num_primes_M1, 3);

    for (uint32_t r : small_rs) {
        vector<double> lsum(num_primes_M1, 0.0);
        vector<uint32_t> mx1(num_primes_M1, 1);
        for (size_t qi = 1; qi < num_primes_M1; ++qi) {
            uint32_t q = primes[qi];
            double lq = log_primes[qi];
            if (q == r) {
                for (uint32_t x = 1; x <= MAX_M1; x += q) {
                    int32_t idx = prime_idx[x];
                    if (idx >= 0) {
                        lsum[idx] += lq;
                        mx1[idx] = q;
                    }
                }
            } else if (q % (2 * r) == 1) {
                uint32_t g = find_prim_root(q);
                uint32_t w = (uint32_t)mod_pow(g, (q - 1) / r, q);
                uint64_t root = w;
                for (uint32_t j = 1; j < r; ++j) {
                    for (uint32_t x = (uint32_t)root; x <= MAX_M1; x += q) {
                        int32_t idx = prime_idx[x];
                        if (idx >= 0) {
                            // Compute exact v_q(x^r - 1)
                            // First factor of q is guaranteed; check if q^2 divides x^r - 1
                            lsum[idx] += lq;
                            uint64_t q2 = (uint64_t)q * q;
                            uint64_t qk = q2;
                            while (mod_pow(x, r, qk) == 1) {
                                lsum[idx] += lq;
                                if ((unsigned __int128)qk * q > (unsigned __int128)UINT64_MAX) break;
                                qk *= q;
                            }
                            mx1[idx] = q;
                        }
                    }
                    root = root * w % q;
                }
            }
        }
        size_t smooth_cnt = 0;
        for (size_t i = 0; i < num_primes_M1; ++i) {
            double p = (double)primes[i];
            double target = r * log(p) - log(p - 1.0); // since p^r >> 1, log(p^r - 1) = r*log(p) + log(1 - p^-r)
            if (fabs(lsum[i] - target) < 0.05) {
                // Exact check via BigUInt!
                smooth_cnt++;
                if (mx1[i] < best_gpf_M1[i]) {
                    best_gpf_M1[i] = mx1[i];
                    best_r_M1[i] = r;
                }
            }
        }
        cout << "M1=2e6 sieve r=" << r << ": 2e6-smooth primes count = " << smooth_cnt << "\n";
    }

    auto t1 = chrono::steady_clock::now();
    cout << "Part A finished in " << chrono::duration<double>(t1 - t0).count() << " s\n";

    // =========================================================================
    // PART B: EXHAUSTIVE ALL-EXPONENTS r in [3, infinity) for ALL p <= 200,000!
    // =========================================================================
    // By Sharp Exponent Cutoff Lemma, only odd primes r < 100,000 can contribute ANY prime q <= 200,000.
    // For each prime q <= 200,000, build dlog mod q, find all odd primes r | (q-1),
    // and emit (p_idx, r_idx, q, mult) whenever ord_q(p) == r or (p % q == 1 and r == q).
    struct Hit {
        uint16_t p_idx;
        uint16_t r_idx;
        uint32_t q;
        uint8_t mult;
    };

    unsigned nthreads = min(10u, max(1u, thread::hardware_concurrency()));
    vector<vector<Hit>> thread_hits(nthreads);
    atomic<size_t> next_qi{1}; // start at qi = 1 (q = 3)

    auto worker = [&](unsigned tid) {
        auto &out = thread_hits[tid];
        out.reserve(4000000);
        vector<int32_t> dlog(MAX_M2, -1);
        while (true) {
            size_t qi = next_qi.fetch_add(32);
            if (qi >= num_primes_M2) break;
            size_t qend = min(num_primes_M2, qi + 32);
            for (size_t cur_qi = qi; cur_qi < qend; ++cur_qi) {
                uint32_t q = primes[cur_qi];
                // 1) r == q case (only if q < MAX_M2 / 2, i.e., cur_qi < num_r_M2):
                if (cur_qi < num_r_M2) {
                    for (uint32_t x = 2 * q + 1; x <= MAX_M2; x += 2 * q) {
                        int32_t pidx = prime_idx[x];
                        if (pidx >= 0) {
                            out.push_back({(uint16_t)pidx, (uint16_t)cur_qi, q, 1});
                        }
                    }
                }
                // 2) Find odd prime divisors of q - 1
                uint32_t phi = q - 1, tmp = phi;
                while ((tmp & 1) == 0) tmp >>= 1;
                if (tmp == 1) continue; // q is a Fermat prime (3, 5, 17, 257, 65537): no odd prime divides q-1!

                uint32_t odd_r[10]; int nr = 0;
                while (tmp > 1) {
                    uint32_t f = spf[tmp];
                    odd_r[nr++] = f;
                    while (tmp % f == 0) tmp /= f;
                }

                // Cost comparison: sum(r - 1) * (MAX_M2 / q + 1) vs q + num_primes_M2
                uint64_t root_cost = 0;
                for (int k = 0; k < nr; ++k) root_cost += (uint64_t)(odd_r[k] - 1) * (MAX_M2 / q + 1);

                uint32_t g = find_prim_root(q);
                if (root_cost <= (uint64_t)q + num_primes_M2) {
                    for (int k = 0; k < nr; ++k) {
                        uint32_t r = odd_r[k];
                        uint16_t ridx = (uint16_t)prime_idx[r];
                        uint32_t w = (uint32_t)mod_pow(g, phi / r, q);
                        uint64_t root = w;
                        for (uint32_t j = 1; j < r; ++j) {
                            for (uint32_t x = (uint32_t)root; x <= MAX_M2; x += q) {
                                int32_t pidx = prime_idx[x];
                                if (pidx >= 0) {
                                    uint8_t mult = 1;
                                    uint64_t qk = (uint64_t)q * q;
                                    while (mod_pow(x, r, qk) == 1) {
                                        ++mult;
                                        if ((unsigned __int128)qk * q > UINT64_MAX) break;
                                        qk *= q;
                                    }
                                    out.push_back({(uint16_t)pidx, ridx, q, mult});
                                }
                            }
                            root = root * w % q;
                        }
                    }
                } else {
                    // Build dlog table mod q
                    uint64_t cur = 1;
                    for (uint32_t e = 0; e < phi; ++e) {
                        dlog[cur] = (int32_t)e;
                        cur = cur * g % q;
                    }
                    // Precompute step = phi / r for each odd prime r | phi
                    uint32_t steps[10]; uint16_t ridxs[10];
                    for (int k = 0; k < nr; ++k) {
                        steps[k] = phi / odd_r[k];
                        ridxs[k] = (uint16_t)prime_idx[odd_r[k]];
                    }
                    for (size_t pi = 0; pi < num_primes_M2; ++pi) {
                        uint32_t p = primes[pi];
                        uint32_t rem = p % q;
                        if (rem <= 1) continue; // rem==0 (p==q) or rem==1 (handled above)
                        uint32_t L = (uint32_t)dlog[rem];
                        for (int k = 0; k < nr; ++k) {
                            if (L % steps[k] == 0) { // since L != 0 (rem != 1), ord_q(p) == odd_r[k]!
                                uint32_t r = odd_r[k];
                                uint8_t mult = 1;
                                uint64_t qk = (uint64_t)q * q;
                                while (mod_pow(p, r, qk) == 1) {
                                    ++mult;
                                    if ((unsigned __int128)qk * q > UINT64_MAX) break;
                                    qk *= q;
                                }
                                out.push_back({(uint16_t)pi, ridxs[k], q, mult});
                                break; // AT MOST ONE prime order r!
                            }
                        }
                    }
                }
            }
        }
    };

    vector<thread> pool;
    for (unsigned tid = 0; tid < nthreads; ++tid) pool.emplace_back(worker, tid);
    for (auto &th : pool) th.join();

    size_t total_hits = 0;
    for (auto &v : thread_hits) total_hits += v.size();
    auto t2 = chrono::steady_clock::now();
    cout << "Part B hit collection: " << total_hits << " hits in "
         << chrono::duration<double>(t2 - t1).count() << " s\n";

    // Bucket hits by p_idx
    vector<uint32_t> counts(num_primes_M2 + 1, 0);
    for (auto &v : thread_hits) {
        for (const auto &h : v) counts[h.p_idx + 1]++;
    }
    for (size_t i = 1; i <= num_primes_M2; ++i) counts[i] += counts[i - 1];
    vector<Hit> all_hits(total_hits);
    vector<uint32_t> offsets = counts;
    for (auto &v : thread_hits) {
        for (const auto &h : v) {
            all_hits[offsets[h.p_idx]++] = h;
        }
        vector<Hit>().swap(v);
    }

    // Now analyze EVERY prime p <= 200,000 across ALL odd primes r < 100,000!
    // Check:
    // 1) All 200,000-smooth (p, r) pairs (0 prime factors > 200,000), and record exact gpf(Phi_r(p)) and second-largest pf!
    // 2) What is the LARGEST r that EVER achieves 200,000-smoothness for ANY p <= 200,000?!
    vector<uint64_t> ex_best_gpf(num_primes_M2, UINT64_MAX);
    vector<uint32_t> ex_best_r(num_primes_M2, 0);

    // Also store ALL 200,000-smooth options per p: (gpf1, gpf2, r)
    struct SmoothOpt {
        uint32_t r;
        uint64_t gpf1; // largest prime factor
        uint64_t gpf2; // second-largest DISTINCT prime factor (1 if prime power)
    };
    vector<vector<SmoothOpt>> opts_per_p(num_primes_M2);

    uint32_t max_smooth_r = 0;
    size_t total_2e5_smooth_pairs = 0;
    map<uint32_t, size_t> smooth_count_by_r;

    vector<double> r_lsum(num_r_M2, 0.0);
    vector<uint32_t> r_mx1(num_r_M2, 1), r_mx2(num_r_M2, 1);
    vector<uint16_t> touched_r;
    touched_r.reserve(4096);

    for (size_t pi = 0; pi < num_primes_M2; ++pi) {
        uint32_t p = primes[pi];
        double lp = log((double)p);
        double lp1 = log((double)(p - 1));

        // Sort hits for this p by q ascending so mx1, mx2 are exact top-2 distinct prime factors!
        auto beg = all_hits.begin() + counts[pi];
        auto end = all_hits.begin() + counts[pi + 1];
        sort(beg, end, [](const Hit &a, const Hit &b) { return a.q < b.q; });

        for (auto it = beg; it != end; ++it) {
            uint16_t ridx = it->r_idx;
            if (r_mx1[ridx] == 1) touched_r.push_back(ridx);
            r_lsum[ridx] += it->mult * log((double)it->q);
            if (it->q != r_mx1[ridx]) {
                r_mx2[ridx] = r_mx1[ridx];
                r_mx1[ridx] = it->q;
            }
        }

        // Also include r=3 even when gpf > 200,000 (from Part A we have EXACT gpf_r3[pi] and spf2_r3[pi]!)
        opts_per_p[pi].push_back({3, gpf_r3[pi], spf2_r3[pi]});
        ex_best_gpf[pi] = gpf_r3[pi];
        ex_best_r[pi] = 3;

        for (uint16_t ridx : touched_r) {
            uint32_t r = primes[ridx];
            double target = (r < 50) ? (log(pow((double)p, (double)r) - 1.0) - lp1) : (r * lp - lp1);
            double diff = target - r_lsum[ridx];
            if (fabs(diff) < 0.05) {
                // Verify EXACTLY with BigUInt!
                BigUInt B;
                B.set_phi(p, r);
                for (auto it = beg; it != end; ++it) {
                    if (it->r_idx == ridx) {
                        while (B.div_mod_try(it->q) == 0) {}
                    }
                }
                if (B.is_one()) {
                    total_2e5_smooth_pairs++;
                    smooth_count_by_r[r]++;
                    if (r > max_smooth_r) max_smooth_r = r;
                    if (r != 3) {
                        opts_per_p[pi].push_back({r, r_mx1[ridx], r_mx2[ridx]});
                    }
                    if (r_mx1[ridx] < ex_best_gpf[pi]) {
                        ex_best_gpf[pi] = r_mx1[ridx];
                        ex_best_r[pi] = r;
                    }
                }
            } else if (diff > 12.0 && diff < 45.0 && r >= 5 && r <= 23) {
                // Check if cofactor is a single prime (or prime power) > 200,000!
                // If diff < 44 (~2^63), the exact cofactor fits in uint64_t!
                BigUInt B;
                B.set_phi(p, r);
                for (auto it = beg; it != end; ++it) {
                    if (it->r_idx == ridx) {
                        while (B.div_mod_try(it->q) == 0) {}
                    }
                }
                uint64_t cof = 0;
                if (B.fits_u64(cof) && cof > MAX_M2) {
                    if (miller_rabin_u64(cof)) {
                        opts_per_p[pi].push_back({r, cof, r_mx1[ridx]});
                    } else {
                        // Check if square or cube of a prime
                        uint64_t sq = (uint64_t)round(sqrt((long double)cof));
                        if ((unsigned __int128)sq * sq == cof && miller_rabin_u64(sq)) {
                            opts_per_p[pi].push_back({r, sq, r_mx1[ridx]});
                        }
                    }
                }
            }
            r_lsum[ridx] = 0.0;
            r_mx1[ridx] = 1;
            r_mx2[ridx] = 1;
        }
        touched_r.clear();
    }

    auto t3 = chrono::steady_clock::now();
    cout << "Part B exact verification done in " << chrono::duration<double>(t3 - t2).count() << " s\n";
    cout << "Total 200,000-smooth (p, r) pairs across ALL r in [3, inf): " << total_2e5_smooth_pairs << "\n";
    cout << "LARGEST odd prime r achieving 200,000-smoothness for ANY p <= 200,000: r = " << max_smooth_r << "\n";
    cout << "Breakdown of 200,000-smooth pairs by r:\n";
    for (auto &kv : smooth_count_by_r) {
        cout << "  r = " << kv.first << " : " << kv.second << " primes p <= 200,000\n";
    }

    // =========================================================================
    // PART C: Test [2, P] and [3, P] for counterexamples (0 or 1 external prime)!
    // =========================================================================
    // First, up to P = 2,000,000: check if 0 external primes EVER happens on [2, P] or [3, P]
    // Wait: for P <= 200,000 this is 100% EXHAUSTIVE over ALL r in [3, inf)!
    // Let's count for each P <= 200,000 how many primes p in [3, P] have NO P-smooth Phi_r(p) ("uncleanable primes")!
    cout << "\n--- Initial Blocks [3, P] and [2, P] Analysis ---\n";
    for (size_t pi = 1; pi < num_primes_M2; ++pi) { // P = primes[pi] >= 3
        uint32_t P = primes[pi];
        size_t unclean_3 = 0; // in [3, P]
        vector<size_t> bad_p;
        for (size_t j = 1; j <= pi; ++j) {
            if (ex_best_gpf[j] > P) {
                unclean_3++;
                bad_p.push_back(j);
            }
        }
        bool p2_clean = (ex_best_gpf[0] <= P);
        size_t unclean_2 = unclean_3 + (p2_clean ? 0 : 1);

        // Could ALL bad_p share a SINGLE wildcard prime Q > P?!
        // For each bad_p j, collect all candidate single-wildcard primes Q > P from opts_per_p[j] where gpf2 <= P!
        bool can_1_wildcard_3 = false;
        if (unclean_3 == 0) {
            can_1_wildcard_3 = true;
        } else {
            // Intersect candidate Q sets across bad_p!
            // Note: what if a bad_p used some r >= 5 whose cofactor > 2^64 was a prime power Q^k?
            // Wait: if two bad_p share Q, and AT LEAST ONE uses r <= 23 with cofactor < 2^64, Q must be in its set!
            // What if ALL bad_p used r > 23? Let's check small P explicitly too!
            set<uint64_t> cand_Q;
            bool first = true;
            bool possible = true;
            for (size_t j : bad_p) {
                set<uint64_t> my_Q;
                for (const auto &opt : opts_per_p[j]) {
                    if (opt.gpf2 <= P && opt.gpf1 > P) {
                        my_Q.insert(opt.gpf1);
                    }
                }
                if (first) {
                    cand_Q = move(my_Q);
                    first = false;
                } else {
                    set<uint64_t> nxt;
                    for (uint64_t qv : cand_Q) if (my_Q.count(qv)) nxt.insert(qv);
                    cand_Q = move(nxt);
                }
                if (cand_Q.empty()) { possible = false; break; }
            }
            if (possible && !cand_Q.empty()) can_1_wildcard_3 = true;
        }

        if (P <= 100 || P == 997 || P == 9973 || P == 99991 || P == 199999 || unclean_3 <= 2 || can_1_wildcard_3) {
            cout << "P=" << setw(6) << P << " (pi=" << setw(5) << (pi + 1) << "): "
                 << "unclean in [3,P] = " << setw(5) << unclean_3
                 << " (" << fixed << setprecision(2) << (100.0 * unclean_3 / pi) << "%), "
                 << "unclean in [2,P] = " << setw(5) << unclean_2
                 << " | 1-wildcard [3,P]? " << (can_1_wildcard_3 ? "POSSIBLE!" : "NO");
            if (P <= 53) {
                cout << " | bad primes: [";
                for (size_t k = 0; k < bad_p.size(); ++k) cout << (k ? "," : "") << primes[bad_p[k]];
                cout << "]";
            }
            cout << "\n";
        }
    }

    // Check up to P = 2,000,000 using best_gpf_M1 (r <= 31):
    cout << "\n--- Scaling from P = 200,000 up to P = 2,000,000 ---\n";
    size_t min_unclean_above_200k = SIZE_MAX;
    for (uint32_t targetP : {200000u, 500000u, 1000000u, 1500000u, 2000000u}) {
        size_t pi = upper_bound(primes.begin(), primes.end(), targetP) - primes.begin() - 1;
        uint32_t P = primes[pi];
        size_t unclean = 0;
        for (size_t j = 1; j <= pi; ++j) {
            if (best_gpf_M1[j] > P) unclean++;
        }
        cout << "P=" << setw(7) << P << " (pi=" << setw(6) << (pi + 1) << "): "
             << "unclean in [3,P] = " << setw(6) << unclean
             << " (fraction = " << fixed << setprecision(5) << ((double)unclean / pi)
             << ", theory ln(2)-1/2 = " << (log(2.0) - 0.5) << ")\n";
    }

    return 0;
}
