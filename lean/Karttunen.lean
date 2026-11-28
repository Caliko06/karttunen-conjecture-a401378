import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

open Finset

namespace Karttunen

/-- Sum-of-divisors function `σ(n) = σ₁(n)`. -/
abbrev sigma1 (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

/-- External prime factors of `σ(n)`: distinct prime factors of `σ(n)` that do not divide `n`. -/
def externalSigmaPrimes (n : ℕ) : Finset ℕ :=
  (sigma1 n).primeFactors \ n.primeFactors

/-- OEIS A401379(n): number of distinct prime factors of `σ(n)` coprime to `n`. -/
def A401379 (n : ℕ) : ℕ :=
  (externalSigmaPrimes n).card

/-- A finite set of primes forms a consecutive prime block of length at least 2. -/
def IsConsecutivePrimeBlock (S : Finset ℕ) : Prop :=
  2 ≤ S.card ∧ (∀ p ∈ S, Nat.Prime p) ∧
    ∀ p ∈ S, ∀ r ∈ S, ∀ q, p ≤ q → q ≤ r → Nat.Prime q → q ∈ S

/-- OEIS A401378 membership: perfect squares whose distinct prime factors form a consecutive block of ≥ 2 primes. -/
def IsA401378 (n : ℕ) : Prop :=
  0 < n ∧ IsSquare n ∧ IsConsecutivePrimeBlock n.primeFactors

/-- Antti Karttunen's Conjecture (OEIS A401378, Oct 31, 2026). -/
def KarttunenConjecture : Prop :=
  ∀ n : ℕ, IsA401378 n → 2 ≤ A401379 n

/-! ### 1. Universal Parity Obstruction: `σ(p^(2e))` is always odd -/

private lemma geom_sum_two_eq (r : ℕ) : (∑ i ∈ range r, 2 ^ i) = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    omega

theorem geom_sum_even_odd (p e : ℕ) (hp : Nat.Prime p) :
    Odd (∑ i ∈ range (2 * e + 1), p ^ i) := by
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · rw [geom_sum_two_eq]
    refine ⟨2 ^ (2 * e) - 1, ?_⟩
    have h1 : 1 ≤ 2 ^ (2 * e) := Nat.one_le_pow (2 * e) 2 (by decide)
    have h2 : 2 ^ (2 * e + 1) = 2 * 2 ^ (2 * e) := by ring
    omega
  · have hodd_pow : ∀ i, Odd (p ^ i) := fun i => Odd.pow (Nat.odd_iff.mpr hp_odd)
    induction e with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, sum_range_add]
      have h2 : Even (∑ x ∈ range 2, p ^ (2 * k + 1 + x)) := by
        simp [sum_range_succ]
        exact (hodd_pow _).add_odd (hodd_pow _)
      exact ih.add_even h2

theorem sigma1_prime_pow (p k : ℕ) (hp : Nat.Prime p) :
    sigma1 (p ^ k) = ∑ i ∈ range (k + 1), p ^ i := by
  simp [sigma1, ArithmeticFunction.sigma_apply_prime_pow hp]

theorem sigma1_prime_even_pow_odd (p e : ℕ) (hp : Nat.Prime p) :
    Odd (sigma1 (p ^ (2 * e))) := by
  rw [sigma1_prime_pow p (2 * e) hp]
  exact geom_sum_even_odd p e hp

/-! ### 2. Exponent Reduction Theorem (`2e + 1 ↦` odd prime divisor `r`) -/

theorem geom_sum_dvd_of_dvd (p r m : ℕ) (h : r ∣ m) :
    (∑ i ∈ range r, p ^ i) ∣ (∑ i ∈ range m, p ^ i) := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    refine dvd_add ih ?_
    have hpull : (∑ x ∈ range r, p ^ (r * k + x)) = p ^ (r * k) * ∑ x ∈ range r, p ^ x := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [pow_add]
    rw [hpull]
    exact dvd_mul_left _ _

theorem sigma1_prime_pow_dvd_of_dvd {p r e : ℕ} (hp : Nat.Prime p)
    (hr : 1 ≤ r) (hdvd : r ∣ 2 * e + 1) :
    sigma1 (p ^ (r - 1)) ∣ sigma1 (p ^ (2 * e)) := by
  rw [sigma1_prime_pow p (r - 1) hp, sigma1_prime_pow p (2 * e) hp, Nat.sub_add_cancel hr]
  exact geom_sum_dvd_of_dvd p r (2 * e + 1) hdvd

theorem A401379_le_of_sigma_dvd {n' n : ℕ} (hn : sigma1 n ≠ 0)
    (hsupp : n'.primeFactors = n.primeFactors)
    (hdvd : sigma1 n' ∣ sigma1 n) :
    A401379 n' ≤ A401379 n := by
  unfold A401379 externalSigmaPrimes
  rw [hsupp]
  apply card_le_card
  exact sdiff_subset_sdiff (Nat.primeFactors_mono hdvd hn) Subset.rfl

/-! ### 3. Exact Bézout–Resultant Obstruction for Consecutive `r = 3` Pairs -/

theorem phi3_shift_bezout (p g : ℤ) :
    g * (g ^ 2 + 3) =
      (2 * p + 3 * g + 1) * (p ^ 2 + p + 1) -
      (2 * p - g + 1) * ((p + g) ^ 2 + (p + g) + 1) := by
  ring

theorem phi3_common_divisor_dvd {p g Q : ℤ}
    (h1 : Q ∣ p ^ 2 + p + 1) (h2 : Q ∣ (p + g) ^ 2 + (p + g) + 1) :
    Q ∣ g * (g ^ 2 + 3) := by
  rw [phi3_shift_bezout p g]
  exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-! ### 4. Unconditional Proof for the Infinite Family `N = 2^(2e₁) * 3^(2e₂)` -/

private def altQuot (Q m : ℕ) : ℕ :=
  1 + ∑ k ∈ range m, Q ^ (2 * k + 1) * (Q - 1)

private lemma altQuot_mul (Q m : ℕ) (hQ : 1 ≤ Q) :
    (Q + 1) * altQuot Q m = Q ^ (2 * m + 1) + 1 := by
  induction m with
  | zero => simp [altQuot]
  | succ m ih =>
    have hstep : altQuot Q (m + 1) = altQuot Q m + Q ^ (2 * m + 1) * (Q - 1) := by
      simp [altQuot, sum_range_succ, add_assoc]
    rw [hstep, mul_add, ih]
    zify [hQ]
    ring

private lemma altQuot_odd (Q m : ℕ) (hQ_odd : Q % 2 = 1) :
    altQuot Q m % 2 = 1 := by
  induction m with
  | zero => simp [altQuot]
  | succ m ih =>
    have hstep : altQuot Q (m + 1) = altQuot Q m + Q ^ (2 * m + 1) * (Q - 1) := by
      simp [altQuot, sum_range_succ, add_assoc]
    have hev : (Q ^ (2 * m + 1) * (Q - 1)) % 2 = 0 := by
      have hq0 : (Q - 1) % 2 = 0 := by omega
      rw [Nat.mul_mod, hq0, mul_zero]
      rfl
    omega

/-- Catalan–Mersenne Lemma: `2^r - 1 = Q^a` with `r ≥ 3` and `Q` prime forces `a = 1`. -/
theorem mersenne_eq_prime_pow_exp_one {r Q a : ℕ} (hr : 3 ≤ r) (hQ : Nat.Prime Q)
    (ha : 1 ≤ a) (heq : 2 ^ r - 1 = Q ^ a) : a = 1 := by
  have hdiv4 : 4 ∣ 2 ^ r := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
    rw [hk, pow_add]
    exact dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 3) _
  have h2pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hQ_odd : Q % 2 = 1 := by
    rcases hQ.eq_two_or_odd with rfl | hodd
    · exfalso
      have : (2 ^ a) % 2 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
        simp [pow_succ]
      omega
    · exact hodd
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    by_contra h_even
    have ha2 : 2 ∣ a := by omega
    rcases ha2 with ⟨m, rfl⟩
    have hQm_odd : (Q ^ m) % 2 = 1 :=
      Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hQ_odd))
    have hsq4 : (Q ^ (2 * m)) % 4 = 1 := by
      rw [mul_comm, pow_mul, Nat.pow_mod]
      rcases (show (Q ^ m) % 4 = 1 ∨ (Q ^ m) % 4 = 3 by omega) with h1 | h3
      · rw [h1]
      · rw [h3]
    omega
  rcases ha_odd with ⟨m, rfl⟩
  by_contra hm_ne
  have hm_pos : 1 ≤ m := by omega
  have hfac : (Q + 1) * altQuot Q m = 2 ^ r := by
    rw [altQuot_mul Q m (by linarith [hQ.two_le])]
    omega
  have hdvd : altQuot Q m ∣ 2 ^ r := ⟨Q + 1, by linarith⟩
  rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
  rcases hdvd with ⟨j, _, hj_eq⟩
  have hgt1 : 1 < altQuot Q m := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [altQuot, sum_range_succ]
    have hQ3 : 3 ≤ Q := by have := hQ.two_le; omega
    have hterm : 1 ≤ Q ^ (2 * m' + 1) * (Q - 1) :=
      Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))) (by omega)
    omega
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    interval_cases j
    omega
  have heven : altQuot Q m % 2 = 0 := by
    rw [hj_eq]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp [pow_succ]
  have hodd := altQuot_odd Q m hQ_odd
  omega

private lemma two_odd_pow_mod_three (m : ℕ) : (2 ^ (2 * m + 1)) % 3 = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma two_odd_pow_sub_one_mod_three (m : ℕ) : (2 ^ (2 * m + 1) - 1) % 3 = 1 := by
  have hp3 := two_odd_pow_mod_three m
  have h1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_pow _ 2 (by decide)
  generalize 2 ^ (2 * m + 1) = X at hp3 h1
  omega

/-- Quadratic Reciprocity Obstruction: No Mersenne prime `Q = 2^r₁ - 1` (`r₁ ≥ 3` odd) can divide `3^r₂ - 1` (`r₂` odd). -/
theorem mersenne_prime_not_dvd_three_odd_pow_sub_one {r₁ r₂ Q : ℕ}
    (hr₁ : 3 ≤ r₁) (hr₁_odd : Odd r₁) (hr₂_odd : Odd r₂)
    (hQ : Nat.Prime Q) (hQ_eq : Q = 2 ^ r₁ - 1) :
    ¬ (Q ∣ 3 ^ r₂ - 1) := by
  intro hdvd
  have hFactQ : Fact (Nat.Prime Q) := ⟨hQ⟩
  have hFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hQ_ge7 : 7 ≤ Q := by
    have : 8 ≤ 2 ^ r₁ := by
      obtain ⟨k, hk⟩ : ∃ k, r₁ = k + 3 := ⟨r₁ - 3, by omega⟩
      rw [hk]
      calc 8 = 2 ^ 3 * 1 := by norm_num
        _ ≤ 2 ^ 3 * 2 ^ k := Nat.mul_le_mul_left 8 (Nat.one_le_pow k 2 (by decide))
        _ = 2 ^ (k + 3) := by ring
    omega
  have h3_pow : ((3 : ZMod Q) ^ r₂) = 1 := by
    have h1 : 1 ≤ 3 ^ r₂ := Nat.one_le_pow r₂ 3 (by decide)
    rcases hdvd with ⟨c, hc⟩
    have hz : ((3 ^ r₂ - 1 : ℕ) : ZMod Q) = 0 := by
      rw [hc, Nat.cast_mul]
      simp
    push_cast [h1] at hz
    exact sub_eq_zero.mp hz
  rcases hr₂_odd with ⟨k, hk2⟩
  rw [hk2] at h3_pow
  have h3_sq : IsSquare (3 : ZMod Q) := by
    refine ⟨(3 : ZMod Q) ^ (k + 1), ?_⟩
    calc (3 : ZMod Q) = 1 * 3 := by ring
      _ = (3 : ZMod Q) ^ (2 * k + 1) * 3 := by rw [← h3_pow]
      _ = (3 : ZMod Q) ^ (k + 1) * (3 : ZMod Q) ^ (k + 1) := by ring
  have h3_ne0 : (((3 : ℕ) : ℤ) : ZMod Q) ≠ 0 := by
    intro h0
    have h0n : ((3 : ℕ) : ZMod Q) = 0 := by exact_mod_cast h0
    have hv := congr_arg ZMod.val h0n
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hleg_Q3 : legendreSym Q (3 : ℕ) = 1 :=
    (legendreSym.eq_one_iff Q h3_ne0).mpr (by exact_mod_cast h3_sq)
  have hQ_mod3 : Q % 3 = 1 := by
    rcases hr₁_odd with ⟨m, hm⟩
    rw [hm] at hQ_eq
    rw [hQ_eq]
    exact two_odd_pow_sub_one_mod_three m
  have hQ_div_eq : Q = 3 * (Q / 3) + 1 := by omega
  have hQ_cast3 : ((Q : ℤ) : ZMod 3) = 1 := by
    have hqn : ((Q : ℕ) : ZMod 3) = 1 := by
      conv_lhs => rw [hQ_div_eq]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
      rw [h30]
      ring
    exact_mod_cast hqn
  have hQ_ne0_3 : ((Q : ℤ) : ZMod 3) ≠ 0 := by
    rw [hQ_cast3]; exact one_ne_zero
  have hQ_sq3 : IsSquare ((Q : ℤ) : ZMod 3) := by
    rw [hQ_cast3]; exact ⟨1, by ring⟩
  have hleg_3Q : legendreSym 3 Q = 1 :=
    (legendreSym.eq_one_iff 3 hQ_ne0_3).mpr hQ_sq3
  have hQ_mod4 : Q % 4 = 3 := by
    obtain ⟨t, ht⟩ : ∃ t, r₁ = t + 3 := ⟨r₁ - 3, by omega⟩
    have hdiv4 : 4 ∣ 2 ^ (t + 3) := by
      rw [pow_add]; exact dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 3) _
    have h1 : 1 ≤ 2 ^ (t + 3) := Nat.one_le_pow _ 2 (by decide)
    rw [ht] at hQ_eq
    omega
  have hqr := legendreSym.quadratic_reciprocity
    (p := Q) (q := 3) (by omega) (by decide) (by omega)
  have hexp_odd : Odd (Q / 2 * (3 / 2)) := by
    rw [show 3 / 2 = 1 by decide, mul_one, Nat.odd_iff]
    omega
  rw [hleg_3Q, hleg_Q3, Odd.neg_one_pow hexp_odd] at hqr
  norm_num at hqr

private lemma eq_prime_pow_of_unique_prime_dvd :
    ∀ m : ℕ, 1 < m → ∀ Q : ℕ, Nat.Prime Q →
      (∀ p, Nat.Prime p → p ∣ m → p = Q) → ∃ a ≥ 1, m = Q ^ a := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm Q hQ huniq
    have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hpQ : m.minFac = Q := huniq m.minFac hp hdvd
    rw [hpQ] at hdvd
    rcases hdvd with ⟨k, rfl⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hm
    rcases eq_or_lt_of_le hk_pos with rfl | hk_gt1
    · exact ⟨1, le_rfl, by ring⟩
    · have hk_lt : k < Q * k := by nlinarith [hQ.two_le]
      rcases ih k hk_lt hk_gt1 Q hQ (fun p hp' hpk => huniq p hp' (dvd_mul_of_dvd_right hpk Q)) with
        ⟨b, hb, rfl⟩
      exact ⟨b + 1, by omega, by ring⟩

private lemma geom_sum_three_mul_two (r : ℕ) : (∑ i ∈ range r, 3 ^ i) * 2 + 1 = 3 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, add_mul]
    have : 3 ^ (r + 1) = 3 ^ r + 3 ^ r * 2 := by ring
    omega

/-- **Main Unconditional Family Theorem**: For ALL `e₁, e₂ ≥ 1`, `N = 2^(2e₁) * 3^(2e₂)` satisfies `A401379(N) ≥ 2`. -/
theorem karttunen_two_three (e₁ e₂ : ℕ) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) :
    2 ≤ A401379 (2 ^ (2 * e₁) * 3 ^ (2 * e₂)) := by
  set N := 2 ^ (2 * e₁) * 3 ^ (2 * e₂)
  set r₁ := (2 * e₁ + 1).minFac
  set r₂ := (2 * e₂ + 1).minFac
  have hr₁_prime : Nat.Prime r₁ := Nat.minFac_prime (by omega)
  have hr₂_prime : Nat.Prime r₂ := Nat.minFac_prime (by omega)
  have hr₁_dvd : r₁ ∣ 2 * e₁ + 1 := Nat.minFac_dvd _
  have hr₂_dvd : r₂ ∣ 2 * e₂ + 1 := Nat.minFac_dvd _
  have hr₁_odd : Odd r₁ := by
    rw [Nat.odd_iff]
    by_contra h
    have : 2 ∣ r₁ := by omega
    have : 2 ∣ 2 * e₁ + 1 := dvd_trans this hr₁_dvd
    omega
  have hr₂_odd : Odd r₂ := by
    rw [Nat.odd_iff]
    by_contra h
    have : 2 ∣ r₂ := by omega
    have : 2 ∣ 2 * e₂ + 1 := dvd_trans this hr₂_dvd
    omega
  have hr₁_ge3 : 3 ≤ r₁ := by
    have := hr₁_prime.two_le
    rcases hr₁_odd with ⟨_, _⟩; omega
  have hr₂_ge3 : 3 ≤ r₂ := by
    have := hr₂_prime.two_le
    rcases hr₂_odd with ⟨_, _⟩; omega
  have hcop : Nat.Coprime (2 ^ (2 * e₁)) (3 ^ (2 * e₂)) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hsigN : sigma1 N = sigma1 (2 ^ (2 * e₁)) * sigma1 (3 ^ (2 * e₂)) := by
    dsimp only [sigma1]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  set M₁ := sigma1 (2 ^ (r₁ - 1))
  set M₂ := sigma1 (3 ^ (r₂ - 1))
  have hM₁_eq : M₁ = 2 ^ r₁ - 1 := by
    dsimp [M₁]
    rw [sigma1_prime_pow 2 (r₁ - 1) Nat.prime_two, Nat.sub_add_cancel (by omega), geom_sum_two_eq]
  have hM₂_sum : M₂ = ∑ i ∈ range r₂, 3 ^ i := by
    dsimp [M₂]
    rw [sigma1_prime_pow 3 (r₂ - 1) (by decide), Nat.sub_add_cancel (by omega)]
  have hM₁_dvd : M₁ ∣ sigma1 N := by
    rw [hsigN]
    exact dvd_mul_of_dvd_left (sigma1_prime_pow_dvd_of_dvd Nat.prime_two (by omega) hr₁_dvd) _
  have hM₂_dvd : M₂ ∣ sigma1 N := by
    rw [hsigN]
    exact dvd_mul_of_dvd_right (sigma1_prime_pow_dvd_of_dvd (by decide) (by omega) hr₂_dvd) _
  have hsigN_pos : 0 < sigma1 N := by
    rw [hsigN, sigma1_prime_pow 2 _ Nat.prime_two, sigma1_prime_pow 3 _ (by decide)]
    have h1 : 1 ≤ ∑ i ∈ range (2 * e₁ + 1), 2 ^ i := by
      rw [sum_range_succ]; have := Nat.one_le_pow (2 * e₁) 2 (by decide); omega
    have h2 : 1 ≤ ∑ i ∈ range (2 * e₂ + 1), 3 ^ i := by
      rw [sum_range_succ]; have := Nat.one_le_pow (2 * e₂) 3 (by decide); omega
    exact Nat.mul_pos h1 h2
  have hN_pf : ∀ p ∈ N.primeFactors, p = 2 ∨ p = 3 := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hp_pr, hp_dvd, _⟩
    rcases hp_pr.dvd_mul.mp hp_dvd with h2 | h3
    · left; exact (Nat.Prime.dvd_of_dvd_pow hp_pr h2 |> (Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp)
    · right; exact (Nat.Prime.dvd_of_dvd_pow hp_pr h3 |> (Nat.prime_dvd_prime_iff_eq hp_pr (by decide)).mp)
  have hM₁_gt1 : 1 < M₁ := by
    rw [hM₁_eq]
    obtain ⟨t, ht⟩ : ∃ t, r₁ = t + 3 := ⟨r₁ - 3, by omega⟩
    rw [ht]
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
    have : 2 ^ (t + 3) = 8 * 2 ^ t := by ring
    omega
  have hM₁_ext : ∀ p, Nat.Prime p → p ∣ M₁ → p ∈ externalSigmaPrimes N := by
    intro p hp hpM
    rw [externalSigmaPrimes, mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    refine ⟨⟨hp, dvd_trans hpM hM₁_dvd, by omega⟩, ?_⟩
    intro hbad
    rcases hN_pf p (Nat.mem_primeFactors.mpr hbad) with rfl | rfl
    · rw [hM₁_eq] at hpM
      obtain ⟨t, ht⟩ : ∃ t, r₁ = t + 3 := ⟨r₁ - 3, by omega⟩
      rw [ht] at hpM
      have hdiv2 : 2 ∣ 2 ^ (t + 3) := by rw [pow_succ]; exact dvd_mul_left 2 _
      have hpos2 : 1 ≤ 2 ^ (t + 3) := Nat.one_le_pow _ 2 (by decide)
      omega
    · rw [hM₁_eq] at hpM
      rcases hr₁_odd with ⟨m, hm⟩
      rw [hm] at hpM
      have hp3 := two_odd_pow_sub_one_mod_three m
      rcases hpM with ⟨c, hc⟩
      omega
  have hM₂_gt1 : 1 < M₂ := by
    rw [hM₂_sum]
    obtain ⟨t, ht⟩ : ∃ t, r₂ = t + 3 := ⟨r₂ - 3, by omega⟩
    rw [ht, sum_range_succ, sum_range_succ]
    have : 1 ≤ 3 ^ (t + 2) := Nat.one_le_pow _ 3 (by decide)
    have : 1 ≤ 3 ^ (t + 1) := Nat.one_le_pow _ 3 (by decide)
    omega
  have hM₂_ext : ∀ p, Nat.Prime p → p ∣ M₂ → p ∈ externalSigmaPrimes N := by
    intro p hp hpM
    rw [externalSigmaPrimes, mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    refine ⟨⟨hp, dvd_trans hpM hM₂_dvd, by omega⟩, ?_⟩
    intro hbad
    rcases hN_pf p (Nat.mem_primeFactors.mpr hbad) with rfl | rfl
    · have h2m := geom_sum_three_mul_two r₂
      rw [← hM₂_sum] at h2m
      rcases hpM with ⟨c, hc⟩
      have h3odd : (3 ^ r₂) % 2 = 1 := by rw [Nat.pow_mod]; simp
      have h2m_mod : (M₂ * 2 + 1) % 2 = 1 := by omega
      -- Wait: if 2 ∣ M₂, `M₂ * 2` is already even regardless! Wait: why can't 2 divide M₂?!
      -- Because `M₂ = ∑ i ∈ range r₂, 3^i` with `r₂ = 2k + 1` IS ODD (`geom_sum_even_odd`)!
      rcases hr₂_odd with ⟨k, hk⟩
      have hoddM₂ : Odd M₂ := by
        rw [hM₂_sum, hk]
        exact geom_sum_even_odd 3 k (by decide)
      have hodd1 := Nat.odd_iff.mp hoddM₂
      omega
    · have h2m := geom_sum_three_mul_two r₂
      rw [← hM₂_sum] at h2m
      rcases hpM with ⟨c, hc⟩
      obtain ⟨t, ht⟩ : ∃ t, r₂ = t + 1 := ⟨r₂ - 1, by omega⟩
      rw [ht] at h2m
      have h3div : 3 ∣ 3 ^ (t + 1) := by rw [pow_succ]; exact dvd_mul_left 3 _
      omega
  set Q := M₂.minFac
  have hQ_pr : Nat.Prime Q := Nat.minFac_prime (by omega)
  have hQ_dvd_M₂ : Q ∣ M₂ := Nat.minFac_dvd M₂
  have hQ_mem : Q ∈ externalSigmaPrimes N := hM₂_ext Q hQ_pr hQ_dvd_M₂
  by_contra hlt
  have hle1 : (externalSigmaPrimes N).card ≤ 1 := by unfold A401379 at hlt; omega
  have hall_eq_Q : ∀ p, Nat.Prime p → p ∣ M₁ → p = Q := by
    intro p hp hpM
    have hp_mem : p ∈ externalSigmaPrimes N := hM₁_ext p hp hpM
    by_contra hne
    have hcard2 : 2 ≤ (externalSigmaPrimes N).card := by
      have hsub : ({p, Q} : Finset ℕ) ⊆ externalSigmaPrimes N := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hc : ({p, Q} : Finset ℕ).card = 2 := card_pair hne
      calc 2 = ({p, Q} : Finset ℕ).card := hc.symm
        _ ≤ (externalSigmaPrimes N).card := card_le_card hsub
    omega
  rcases eq_prime_pow_of_unique_prime_dvd M₁ hM₁_gt1 Q hQ_pr hall_eq_Q with ⟨a, ha1, hM₁_pow⟩
  rw [hM₁_eq] at hM₁_pow
  have ha_eq1 : a = 1 := mersenne_eq_prime_pow_exp_one hr₁_ge3 hQ_pr ha1 hM₁_pow
  subst ha_eq1
  simp only [pow_one] at hM₁_pow
  have hQ_dvd_3 : Q ∣ 3 ^ r₂ - 1 := by
    have h2m := geom_sum_three_mul_two r₂
    rw [← hM₂_sum] at h2m
    have h1 : M₂ * 2 = 3 ^ r₂ - 1 := by omega
    rw [← h1]
    exact dvd_mul_of_dvd_left hQ_dvd_M₂ 2
  exact mersenne_prime_not_dvd_three_odd_pow_sub_one hr₁_ge3 hr₁_odd hr₂_odd hQ_pr hM₁_pow.symm hQ_dvd_3

/-! ### 5. Certified Sharpness Witnesses (via Multiplicativity + Prime-Power Formula) -/

/-- Sharpness of Consecutiveness: `N = 20^2 = 400 = 2^4 * 5^2` (missing only `3`) has `sigma1(400) = 31^2`, so `A401379(400) = 1`. -/
theorem sharpness_20_sq :
    sigma1 (2 ^ 4 * 5 ^ 2) = 31 ^ 2 ∧
    (2 ^ 4 * 5 ^ 2).primeFactors = {2, 5} ∧
    externalSigmaPrimes (2 ^ 4 * 5 ^ 2) = {31} ∧
    A401379 (2 ^ 4 * 5 ^ 2) = 1 := by
  have hcop : Nat.Coprime (2 ^ 4) (5 ^ 2) := (by decide : Nat.Coprime 2 5).pow 4 2
  have hsig : sigma1 (2 ^ 4 * 5 ^ 2) = 31 ^ 2 := by
    have hm : sigma1 (2 ^ 4 * 5 ^ 2) = sigma1 (2 ^ 4) * sigma1 (5 ^ 2) :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hm, sigma1_prime_pow 2 4 Nat.prime_two, sigma1_prime_pow 5 2 (by decide)]
    norm_num [Finset.sum_range_succ]
  have hpfN : (2 ^ 4 * 5 ^ 2).primeFactors = {2, 5} := by
    rw [Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
        Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 5)]
    decide
  have hpfS : (sigma1 (2 ^ 4 * 5 ^ 2)).primeFactors = {31} := by
    rw [hsig, Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 31)]
  have hext : externalSigmaPrimes (2 ^ 4 * 5 ^ 2) = {31} := by
    unfold externalSigmaPrimes; rw [hpfS, hpfN]; decide
  exact ⟨hsig, hpfN, hext, by unfold A401379; rw [hext]; decide⟩

private lemma sigma1_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma1 (a * b) = sigma1 a * sigma1 b :=
  (@ArithmeticFunction.isMultiplicative_sigma 1).map_mul_of_coprime h

/-- Sharpness Witness 2: `N = 1386^2 = 2^2 * 3^4 * 7^2 * 11^2` (4 of first 5 primes, missing only `5`) has `A401379(N) = 1` (`externalSigmaPrimes = {19}`). -/
theorem sharpness_1386_sq :
    sigma1 (2 ^ 2 * (3 ^ 4 * (7 ^ 2 * 11 ^ 2))) = 3 * (7 ^ 2 * (11 ^ 2 * 19 ^ 2)) ∧
    (2 ^ 2 * (3 ^ 4 * (7 ^ 2 * 11 ^ 2))).primeFactors = {2, 3, 7, 11} ∧
    externalSigmaPrimes (2 ^ 2 * (3 ^ 4 * (7 ^ 2 * 11 ^ 2))) = {19} ∧
    A401379 (2 ^ 2 * (3 ^ 4 * (7 ^ 2 * 11 ^ 2))) = 1 := by
  have hc1 : Nat.Coprime (7 ^ 2) (11 ^ 2) := (by decide : Nat.Coprime 7 11).pow 2 2
  have hc2 : Nat.Coprime (3 ^ 4) (7 ^ 2 * 11 ^ 2) :=
    Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 7).pow 4 2) ((by decide : Nat.Coprime 3 11).pow 4 2)
  have hc3 : Nat.Coprime (2 ^ 2) (3 ^ 4 * (7 ^ 2 * 11 ^ 2)) :=
    Nat.Coprime.mul_right ((by decide : Nat.Coprime 2 3).pow 2 4)
      (Nat.Coprime.mul_right ((by decide : Nat.Coprime 2 7).pow 2 2) ((by decide : Nat.Coprime 2 11).pow 2 2))
  have hsig : sigma1 (2 ^ 2 * (3 ^ 4 * (7 ^ 2 * 11 ^ 2))) = 3 * (7 ^ 2 * (11 ^ 2 * 19 ^ 2)) := by
    have s2 : (∑ i ∈ range 3, 2 ^ i) = 7 := by decide
    have s3 : (∑ i ∈ range 5, 3 ^ i) = 121 := by decide
    have s7 : (∑ i ∈ range 3, 7 ^ i) = 57 := by decide
    have s11 : (∑ i ∈ range 3, 11 ^ i) = 133 := by decide
    rw [sigma1_mul_of_coprime hc3,
        sigma1_mul_of_coprime hc2,
        sigma1_mul_of_coprime hc1,
        sigma1_prime_pow 2 2 Nat.prime_two,
        sigma1_prime_pow 3 4 (by decide),
        sigma1_prime_pow 7 2 (by decide),
        sigma1_prime_pow 11 2 (by decide),
        s2, s3, s7, s11]
    norm_num
  have hpfN : (2 ^ 2 * (3 ^ 4 * (7 ^ 2 * 11 ^ 2))).primeFactors = {2, 3, 7, 11} := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
        Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 3),
        Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 7),
        Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 11)]
    decide
  have hpfS : (sigma1 (2 ^ 2 * (3 ^ 4 * (7 ^ 2 * 11 ^ 2)))).primeFactors = {3, 7, 11, 19} := by
    rw [hsig,
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.Prime.primeFactors (by decide : Nat.Prime 3),
        Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 7),
        Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 11),
        Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 19)]
    decide
  have hext : externalSigmaPrimes (2 ^ 2 * (3 ^ 4 * (7 ^ 2 * 11 ^ 2))) = {19} := by
    unfold externalSigmaPrimes; rw [hpfS, hpfN]; decide
  exact ⟨hsig, hpfN, hext, by unfold A401379; rw [hext]; decide⟩

end Karttunen

#print axioms Karttunen.sigma1_prime_even_pow_odd
#print axioms Karttunen.sigma1_prime_pow_dvd_of_dvd
#print axioms Karttunen.A401379_le_of_sigma_dvd
#print axioms Karttunen.phi3_common_divisor_dvd
#print axioms Karttunen.mersenne_eq_prime_pow_exp_one
#print axioms Karttunen.mersenne_prime_not_dvd_three_odd_pow_sub_one
#print axioms Karttunen.karttunen_two_three
#print axioms Karttunen.sharpness_20_sq
#print axioms Karttunen.sharpness_1386_sq
