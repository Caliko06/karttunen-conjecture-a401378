#!/bin/zsh
# Reproduce every C++ computational certificate and Lean 4 formal proof for OEIS A401378.
set -e
cd "$(dirname "$0")"

echo "=== 1. Compiling and running exact top-down search across 17,997,000 consecutive prime blocks (p <= 59,359) ==="
clang++ -O3 -std=c++20 src/hunt_fast.cpp -o src/hunt_fast
./src/hunt_fast

echo "=== 2. Compiling and running Karp maximal-fixpoint pruning on primes <= 200,000 (OEIS A105402 / A401386) ==="
clang++ -O3 -std=c++20 src/hunt_cycles.cpp -o src/hunt_cycles
./src/hunt_cycles

echo "=== 3. Verifying Lean 4 formal proofs and axiom audit ==="
if [ -n "$MATHLIB_DIR" ]; then
  D="$(pwd)"
  (cd "$MATHLIB_DIR" && lake env lean "$D/lean/Karttunen.lean")
else
  (cd lean && [ -d .lake ] || lake exe cache get && lake env lean Karttunen.lean)
fi
echo "VERIFICATION COMPLETE: ALL CHECKS PASSED"
