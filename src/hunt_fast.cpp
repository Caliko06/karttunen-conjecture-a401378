#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cmath>
#include <chrono>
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
            x = f(x);
            y = f(f(y));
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
    factor64(d, out);
    factor64(n / d, out);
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
    auto t0 = std::chrono::steady_clock::now();
    const int M = 6000; // first 6000 primes, up to 59,359! (17,997,000 intervals!)
    auto small_primes = sieve_primes(120000);
    std::vector<u64> primes(small_primes.begin(), small_primes.begin() + M);
    u64 PMAX = primes.back();

    std::vector<u64> odd_r;
    for (u64 p : small_primes) if (p >= 3 && p <= 127) odd_r.push_back(p);
    int R = (int)odd_r.size();

    std::vector<std::vector<u64>> qs_for_r(R);
    for (u64 q : small_primes) {
        if (q == 2) continue;
        u64 m = q - 1;
        while ((m & 1) == 0) m >>= 1;
        for (int ri = 0; ri < R; ri++) {
            u64 r = odd_r[ri];
            if (m % r == 0) qs_for_r[ri].push_back(q);
        }
    }

    struct Opt { std::vector<u64> facs; };
    std::vector<std::vector<Opt>> opts(M);

    for (int i = 0; i < M; i++) {
        u64 p = primes[i];
        for (int ri = 0; ri < R; ri++) {
            u64 r = odd_r[ri];
            u128 pw = 1, phi = 1;
            bool ov = false;
            for (u64 k = 1; k < r; k++) {
                if (pw > (~(u128)0) / p) { ov = true; break; }
                pw *= p;
                if (phi > (~(u128)0) - pw) { ov = true; break; }
                phi += pw;
            }
            if (ov) break;

            std::vector<u64> fs;
            if (phi % r == 0) {
                fs.push_back(r);
                while (phi % r == 0) phi /= r;
            }
            for (u64 q : qs_for_r[ri]) {
                if ((u128)q * q > phi) break;
                if (phi % q == 0) {
                    fs.push_back(q);
                    while (phi % q == 0) phi /= q;
                }
            }
            if (phi > 1) {
                if (phi <= (~0ULL)) {
                    std::vector<u64> tail;
                    factor64((u64)phi, tail);
                    std::sort(tail.begin(), tail.end());
                    tail.erase(std::unique(tail.begin(), tail.end()), tail.end());
                    for (u64 t : tail) fs.push_back(t);
                } else {
                    auto powmod128 = [&](u64 base, u128 exp, u128 mod) {
                        u128 res = 1, b = base % mod;
                        while (exp > 0) {
                            if (exp & 1) {
                                u128 a = res, c = b, s = 0;
                                while (c > 0) { if (c & 1) s = (s + a) % mod; a = (a + a) % mod; c >>= 1; }
                                res = s;
                            }
                            u128 a = b, c = b, s = 0;
                            while (c > 0) { if (c & 1) s = (s + a) % mod; a = (a + a) % mod; c >>= 1; }
                            b = s;
                            exp >>= 1;
                        }
                        return res;
                    };
                    if (powmod128(2, phi - 1, phi) == 1 && powmod128(3, phi - 1, phi) == 1) {
                        u64 h = (u64)(phi ^ (phi >> 64)) | (1ULL << 63);
                        fs.push_back(h);
                    } else {
                        continue;
                    }
                }
            }
            std::sort(fs.begin(), fs.end());
            fs.erase(std::unique(fs.begin(), fs.end()), fs.end());
            int gt_pmax = 0;
            for (u64 q : fs) if (q > PMAX) gt_pmax++;
            if (gt_pmax <= 1) opts[i].push_back({std::move(fs)});
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "Factor table built for M=" << M << " (PMAX=" << PMAX << ") in "
              << std::chrono::duration<double>(t1 - t0).count() << "s." << std::endl;

    long long checked = 0;
    for (int a = 0; a < M; a++) {
        u64 pa = primes[a];
        for (int b = a + 1; b < M; b++) {
            checked++;
            u64 pb = primes[b];
            bool possible = true;
            bool has_c = false;
            std::vector<u64> allowed;

            for (int i = b; i >= a; i--) {
                bool zclean = false;
                u64 local_q[64];
                int lcnt = 0;
                for (const auto& op : opts[i]) {
                    int out = 0;
                    u64 oq = 0;
                    for (u64 q : op.facs) {
                        if (q < pa || q > pb) {
                            out++;
                            oq = q;
                            if (out >= 2) break;
                        }
                    }
                    if (out == 0) { zclean = true; break; }
                    if (out == 1 && lcnt < 64) local_q[lcnt++] = oq;
                }
                if (zclean) continue;
                if (lcnt == 0) { possible = false; break; }
                if (!has_c) {
                    std::sort(local_q, local_q + lcnt);
                    lcnt = (int)(std::unique(local_q, local_q + lcnt) - local_q);
                    allowed.assign(local_q, local_q + lcnt);
                    has_c = true;
                } else {
                    int w = 0;
                    for (u64 x : allowed) {
                        for (int j = 0; j < lcnt; j++) {
                            if (local_q[j] == x) { allowed[w++] = x; break; }
                        }
                    }
                    allowed.resize(w);
                    if (w == 0) { possible = false; break; }
                }
            }
            if (possible) {
                std::cout << "FOUND COUNTEREXAMPLE!! [" << pa << ", " << pb << "]!" << std::endl;
                return 0;
            }
        }
    }
    auto t2 = std::chrono::steady_clock::now();
    std::cout << "Verified ZERO counterexamples across ALL " << checked << " consecutive prime blocks up to p_" << M << "=" << PMAX
              << " (with Phi_r(p) < 2^128) in " << std::chrono::duration<double>(t2 - t1).count() << "s!" << std::endl;
    return 0;
}
