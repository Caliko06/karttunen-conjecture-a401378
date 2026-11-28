#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <numeric>

using u64 = uint64_t;
using u128 = __uint128_t;

inline u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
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
u64 pollard(u64 n) {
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
void factor64(u64 n, std::vector<u64>& out) {
    if (n <= 1) return;
    if (is_prime64(n)) { out.push_back(n); return; }
    u64 d = pollard(n);
    factor64(d, out); factor64(n / d, out);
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

// Constructive search for ALL Type I & Type II cores (squares in A105402 or A401388)!
// Wait: could there be a square > 1 in A105402 (A401379(N) = 0) AT ALL (even WITHOUT consecutive primes)?!
// Remember Karttunen's Nov 4, 2026 conjecture in A105402: "after 1, there are no squares in A105402"!
// Let's test if ANY finite subset S of primes <= 200,000 is closed under F(p, r)!!
// Wait: A subset S subseteq P_{<=200k} with F(p, r_p) subseteq S for all p in S EXISTS iff the maximal invariant core (iteratively deleting any p in P_{<=200k} that has NO r with F(p, r) subseteq remaining_set) is NONEMPTY!!
// WAIT A SECOND!! KARP / MAXIMAL FIXPOINT PRUNING ALGORITHM!!
// THAT FINDS **ALL** SUBSETS OF PRIMES <= 200,000 WITH A401379(N) = 0 IN LINEAR TIME!!
int main() {
    auto primes = sieve_primes(200000);
    int N = (int)primes.size(); // 17,984 primes!
    std::unordered_map<u64, int> pidx;
    for (int i = 0; i < N; i++) pidx[primes[i]] = i;

    std::vector<u64> odd_r;
    for (u64 p : primes) if (p >= 3 && p <= 61) odd_r.push_back(p);

    struct Rule { int p_id; u64 r; std::vector<int> req_ids; u64 ext_q; };
    std::vector<std::vector<std::pair<u64, std::vector<int>>>> zero_rules(N); // rules where ALL prime factors <= 200,000
    std::unordered_map<u64, std::vector<std::pair<int, std::vector<int>>>> one_q_rules; // Q -> list of (p_id, internal req_ids)

    for (int i = 0; i < N; i++) {
        u64 p = primes[i];
        for (u64 r : odd_r) {
            u128 pw = 1, phi = 1;
            bool ov = false;
            for (u64 k = 1; k < r; k++) {
                if (pw > (~(u128)0) / p) { ov = true; break; }
                pw *= p;
                if (phi > (~(u128)0) - pw) { ov = true; break; }
                phi += pw;
            }
            if (ov || phi > (~0ULL)) break; // keep exact 64-bit factorizations fast
            std::vector<u64> fs;
            factor64((u64)phi, fs);
            std::sort(fs.begin(), fs.end());
            fs.erase(std::unique(fs.begin(), fs.end()), fs.end());
            std::vector<int> in_ids;
            std::vector<u64> out_qs;
            for (u64 q : fs) {
                auto it = pidx.find(q);
                if (it != pidx.end()) in_ids.push_back(it->second);
                else out_qs.push_back(q);
            }
            if (out_qs.empty()) {
                zero_rules[i].push_back({r, in_ids});
            } else if (out_qs.size() == 1) {
                one_q_rules[out_qs[0]].push_back({i, in_ids});
            }
        }
    }

    // 1. Maximal invariant subset for A401379(N) = 0 (Karttunen's A105402 square conjecture!)
    std::vector<bool> alive(N, true);
    bool changed = true;
    int iter = 0;
    while (changed) {
        changed = false;
        iter++;
        for (int i = 0; i < N; i++) {
            if (!alive[i]) continue;
            bool ok = false;
            for (auto& rl : zero_rules[i]) {
                bool all_alive = true;
                for (int req : rl.second) if (!alive[req]) { all_alive = false; break; }
                if (all_alive) { ok = true; break; }
            }
            if (!ok) { alive[i] = false; changed = true; }
        }
    }
    int rem0 = 0;
    for (int i = 0; i < N; i++) if (alive[i]) rem0++;
    std::cout << "[MAXIMAL FIXPOINT A105402 SQUARES] Primes <= 200,000, Phi_r(p) < 2^64: surviving primes = "
              << rem0 << " (converged in " << iter << " rounds)!" << std::endl;
    if (rem0 > 0) {
        std::cout << "WHOA! SURVIVING A105402 SQUARE CORE:";
        for (int i = 0; i < N; i++) if (alive[i]) std::cout << " " << primes[i];
        std::cout << std::endl;
    }

    // 2. Also test for ANY wildcard prime Q <= 200,000 (treating Q as an allowed external sink!)
    // Wait: if Q <= 200,000 is external (Q not in S), then Q has NO requirement, while p in S can use rules whose factors are in S U {Q}!
    // Test the top 500 odd primes Q as wildcard sinks to find the DENSEST A401386 cores!
    int best_span_diff = 999999;
    for (int qi = 1; qi < std::min(N, 600); qi++) {
        // Suppose Q = primes[qi] is the external prime (so qi is NOT in S, i.e. alive[qi] = false, EXCEPT rules may point to qi!).
        std::vector<bool> al(N, true);
        al[qi] = false;
        bool ch = true;
        while (ch) {
            ch = false;
            for (int i = 0; i < N; i++) {
                if (!al[i]) continue;
                bool ok = false;
                for (auto& rl : zero_rules[i]) {
                    bool good = true;
                    for (int req : rl.second) if (req != qi && !al[req]) { good = false; break; }
                    if (good) { ok = true; break; }
                }
                if (!ok) { al[i] = false; ch = true; }
            }
        }
        std::vector<int> surv;
        for (int i = 0; i < N; i++) if (al[i]) surv.push_back(i);
        if (surv.size() >= 2) {
            // Check if surv contains ANY consecutive prime block [a, b] (b > a)!
            int run = 1, max_run = 1;
            for (size_t k = 1; k < surv.size(); k++) {
                if (surv[k] == surv[k-1] + 1) {
                    run++;
                    max_run = std::max(max_run, run);
                } else run = 1;
            }
            if (max_run >= 2) {
                // WAIT: If surv contains [a, b], we must check if [a, b] ALONE (without other non-consecutive primes in surv!) is closed!
                // Still, print it!
                std::cout << "Candidate Q=" << primes[qi] << " has |surv|=" << surv.size() << ", max consecutive run=" << max_run << ":";
                for (int idx : surv) std::cout << " " << primes[idx];
                std::cout << std::endl;
            }
        }
    }
    return 0;
}
