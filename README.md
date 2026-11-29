# Cyclotomic Reductions, Resultant Obstructions, and Unconditional Families for Karttunen's Conjecture (OEIS A401378)

**Author:** Angel Miranda

**DOI:** [10.5281/zenodo.24660683](https://doi.org/10.5281/zenodo.24660683) (Zenodo, version 1.2)

Formal Lean 4 + Mathlib proofs, Diophantine resultant obstructions, hypergraph classification, and exhaustive C++ verification for Antti Karttunen's conjecture ([OEIS A401378](https://oeis.org/A401378), October 31, 2026; see also [A401379](https://oeis.org/A401379), [A401377](https://oeis.org/A401377), [A105402](https://oeis.org/A105402), [A401386](https://oeis.org/A401386), [A166329](https://oeis.org/A166329)):

> For every perfect square $N$ whose distinct prime factors form a consecutive block of at least two primes, $\sigma(N)$ has at least two distinct prime factors that do not divide $N$ ($\omega_{\mathrm{ext}}(N) = \mathrm{A401379}(N) \ge 2$).

## Main Results

1. **Cyclotomic Prime-Index Reduction (`Karttunen.sigma1_prime_pow_dvd_of_dvd`, `Karttunen.A401379_le_of_sigma_dvd`):** Any counterexample on a prime support $S$ reduces to exponents $2e_p = r_p - 1$ where every $r_p \ge 3$ is an odd prime, i.e. $\sigma(p^{2e_p}) = \Phi_{r_p}(p)$, with $2 \nmid \sigma(m^2)$ universally (`Karttunen.sigma1_prime_even_pow_odd`).
2. **Unconditional Proof for $N = 2^{2e_1} 3^{2e_2}$ (`Karttunen.karttunen_two_three`):** Proved in full generality for all $e_1, e_2 \ge 1$ in Lean 4 via an elementary Catalan–Mersenne prime-power obstruction and quadratic reciprocity.
3. **Shifted Cyclotomic Resultants & Proof on OEIS A166329 (`Karttunen.phi3_common_divisor_dvd`):** Proves $\operatorname{Res}_x(\Phi_{r_1}(x), \Phi_{r_2}(x+g)) \neq 0$ for all $g \ge 1$ and odd $r_1, r_2 \ge 3$, and resolves $N = p_n^2 p_{n+1}^2$ unconditionally for all consecutive primes $p_n < p_{n+1}$.
4. **Hypergraph Dichotomy of A401386 & Single-Gap Sharpness (`Karttunen.sharpness_20_sq`, `Karttunen.sharpness_1386_sq`):** Isolates the parametric quadratic family $\Phi_3(2m^2 \mp m + 1) = (m^2 \mp m + 1)(4m^2 + 3)$ whose unique self-referential specialization $m = 2$ generates $\{3, 7, 11\}$, proving the consecutive-prime condition is tight to a single omitted prime ($N = 20^2$ and $N = 1386^2$ achieve $\mathrm{A401379}(N) = 1$).
5. **Computational Certificates:**
   - **17,997,000 consecutive prime blocks** verified up to $p_{6000} = 59{,}359$ ($\Phi_r(p) < 2^{128}$) in $0.50\text{ s}$ (`src/hunt_fast.cpp`).
   - **Inverted modular-order sieve** up to $r \le 5{,}000$ across $3{,}121{,}251$ blocks of length $k \ge 3$ up to $p_{2500} = 22{,}307$ (`src/diag_0clean.cpp`).
   - **Maximal-fixpoint pruning** over all $17{,}984$ primes $\le 200{,}000$ ($\Phi_r(p) < 2^{64}$), leaving $0$ survivors in $8$ iterations for squares in OEIS A105402 (`src/hunt_cycles.cpp`).

## Reproduce

```sh
./verificar.sh                                                  # C++ certificates + Lean 4 verification
cd lean && lake exe cache get && lake env lean Karttunen.lean   # standalone Lean 4 + Mathlib check
cd paper && tectonic a401378.tex                                # compile arXiv PDF
git checkout v1.2 && shasum -a 256 -c HASHES.sha256             # verify cryptographic manifest (certifies tag v1.2)
```

## Repository Structure

| Path | Description |
|---|---|
| `paper/a401378.pdf`, `paper/a401378.tex` | Publication-ready arXiv preprint (`math.NT`) and single-file LaTeX source (`paper/arxiv-source.tar.gz`) |
| `lean/Karttunen.lean` | Zero-`sorry` Lean 4.36.0 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only) |
| `src/hunt_fast.cpp`, `src/diag_0clean.cpp`, `src/hunt_cycles.cpp`, `src/hunt_exact.cpp` | Top-down interval intersection, modular-order sieve, and Karp maximal-fixpoint pruning engines |
| `demostracion.md`, `RESULTADO.md` | Detailed mathematical proofs and evidence ledger (Spanish) |
| `HASHES.sha256`, `COMMITMENT.md` | SHA-256 manifest of every file and release commitment fingerprint |

## How to Cite

```bibtex
@misc{miranda_2026_a401378,
  author       = {Miranda, Angel},
  title        = {Cyclotomic Reductions, Resultant Obstructions, and Unconditional Families for {K}arttunen's Conjecture on Prime-Consecutive Squares ({OEIS} {A401378})},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24660683},
  url          = {https://doi.org/10.5281/zenodo.24660683},
  note         = {Preprint, Version 1.2. Code: \url{https://github.com/Caliko06/karttunen-conjecture-a401378}}
}
```

## Related OEIS Sequences

[A401378](https://oeis.org/A401378) · [A401379](https://oeis.org/A401379) · [A401377](https://oeis.org/A401377) · [A105402](https://oeis.org/A105402) · [A401386](https://oeis.org/A401386) · [A401388](https://oeis.org/A401388) · [A166329](https://oeis.org/A166329) · [A401375](https://oeis.org/A401375) · [A014567](https://oeis.org/A014567)

**Keywords:** sum-of-divisors function, sigma function, consecutive prime factors, OEIS A401378, OEIS A401379, OEIS A401377, OEIS A105402, prime-deficient numbers, Pollack–Pomerance conjecture, cyclotomic polynomials, resultant bounds, Nagell–Ljunggren equation, Goormaghtigh equation, quadratic reciprocity, Lean 4, Mathlib, number theory.

## License

Paper, documentation and data: CC BY 4.0. Code and Lean proofs: MIT. See `LICENSE`.

## AI disclosure

This work was produced largely by AI agents (Claude, Codex) under the author's direction; the author checked the results and is responsible for them. Only the Lean declarations are machine-checked; the other proofs are not peer reviewed. v1.2 fixes arithmetic errors in the resultant table and in sigma(1386^2) from earlier versions.
