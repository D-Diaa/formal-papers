module

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Integer Powers of the Golden Ratio, Binet–Lucas Identities, and Geometric Tails

Because the golden ratio `Real.goldenRatio` (`φ = (1 + √5) / 2`) and its algebraic conjugate
`Real.goldenConj` (`ψ = (1 - √5) / 2`) satisfy `φ ^ 2 = φ + 1`, `ψ ^ 2 = ψ + 1`, and `φ * ψ = -1`,
their integer powers satisfy two-step linear shift recurrences across all of `ℤ` while coupling
positive and negative exponents via Galois conjugation `ψ ^ k = (-1) ^ k * φ ^ (-k)`.

This module establishes the linear Fibonacci representation of positive powers of `φ` and `ψ`,
integer-power positivity, strict monotonicity, and shift recurrences on `ℤ`, the conjugate-inversion
identities, the Binet–Lucas formula `(Nat.lucas n : ℝ) = φ ^ n + ψ ^ n` together with the symmetric
and antisymmetric combinations `φ ^ k ± φ ^ (-k)`, and the finite telescoping sums and convergent
alternating geometric tails `∑' i : ℕ, φ ^ (j - 2 * i - 1) = φ ^ j` underlying base-`φ` expansions.

## Main declarations

* `PaperLib.Real.goldenRatio_pow_eq_fib_add`, `PaperLib.Real.goldenConj_pow_eq_fib_add`: linear
  representation `α ^ n = F_{n - 1} + F_n * α` for `α ∈ {φ, ψ}` and `1 ≤ n`.
* `PaperLib.Real.goldenRatio_zpow_pos`, `PaperLib.Real.goldenRatio_zpow_strictMono`,
  `PaperLib.Real.goldenRatio_zpow_add_two_eq`, `PaperLib.Real.goldenConj_zpow_add_two`,
  `PaperLib.Real.two_mul_goldenRatio_zpow_eq`, `PaperLib.Real.goldenRatio_zpow_sub_one_eq`,
  `PaperLib.Real.goldenRatio_zpow_sub_two_eq`: positivity, strict monotonicity, and integer-power
  shift recurrences for `φ` and `ψ`.
* `PaperLib.Real.goldenConj_zpow`, `PaperLib.Real.goldenConj_zpow_of_even`,
  `PaperLib.Real.goldenConj_zpow_of_odd`, `PaperLib.Real.abs_goldenConj_zpow`: the
  conjugate-inversion law `ψ ^ k = (-1) ^ k * φ ^ (-k)` and its parity and absolute-value
  specializations.
* `PaperLib.Real.coe_lucas_eq_goldenRatio_add_goldenConj`,
  `PaperLib.Real.goldenRatio_zpow_add_neg_of_even`,
  `PaperLib.Real.goldenRatio_zpow_add_neg_of_odd`,
  `PaperLib.Real.goldenRatio_pow_sub_zpow_neg_of_odd`,
  `PaperLib.Real.goldenRatio_pow_add_zpow_neg_of_even`,
  `PaperLib.Real.goldenRatio_zpow_neg_add_goldenConj_zpow_neg`: the Binet–Lucas formula and
  symmetric/antisymmetric power sums in terms of `Nat.lucas` and `Nat.fib`.
* `PaperLib.Real.sum_Ico_goldenRatio_zpow_two_mul_add_one`,
  `PaperLib.Real.hasSum_goldenRatio_zpow_sub_two_mul_sub_one`,
  `PaperLib.Real.summable_goldenRatio_zpow_sub_two_mul_sub_one`,
  `PaperLib.Real.tsum_goldenRatio_zpow_sub_two_mul_sub_one`,
  `PaperLib.Real.hasSum_goldenRatio_zpow_neg_two_mul_succ`,
  `PaperLib.Real.summable_goldenRatio_zpow_neg_two_mul_succ`,
  `PaperLib.Real.tsum_goldenRatio_zpow_neg_two_mul_succ`: finite odd-exponent telescoping sums and
  convergent alternating geometric tails in base `φ`.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008. DOI: `10.1093/oso/9780199219858.001.0001`.
* M. Baake and U. Grimm, *Aperiodic Order*, Encyclopedia of Mathematics and its Applications 149,
  Cambridge University Press, 2013. DOI: `10.1017/cbo9781139025256`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003. DOI: `10.1017/cbo9780511546563`.
* G. Bergman, *A Number System with an Irrational Base*, Mathematics Magazine (1957).
  DOI: `10.1080/19300980.1957.12467541`.
-/

public section

noncomputable section

namespace PaperLib.Real

open _root_.Real

/-! ### Linear Fibonacci representation of positive powers -/

/-- For every natural number `n ≥ 1`, `φ ^ n = F_{n - 1} + F_n * φ` in `ℝ`. -/
theorem goldenRatio_pow_eq_fib_add {n : ℕ} (hn : 1 ≤ n) :
    goldenRatio ^ n = (Nat.fib (n - 1) : ℝ) + (Nat.fib n : ℝ) * goldenRatio := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel, ← goldenRatio_mul_fib_succ_add_fib m]
    ring

/-- For every natural number `n ≥ 1`, `ψ ^ n = F_{n - 1} + F_n * ψ` in `ℝ`. -/
theorem goldenConj_pow_eq_fib_add {n : ℕ} (hn : 1 ≤ n) :
    goldenConj ^ n = (Nat.fib (n - 1) : ℝ) + (Nat.fib n : ℝ) * goldenConj := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel, ← goldenConj_mul_fib_succ_add_fib m]
    ring

/-! ### Integer-power positivity, monotonicity, and shift recurrences -/

/-- Every integer power of the golden ratio is strictly positive. -/
theorem goldenRatio_zpow_pos (k : ℤ) : 0 < goldenRatio ^ k :=
  zpow_pos goldenRatio_pos k

/-- Integer exponentiation `k ↦ φ ^ k` is strictly increasing on `ℤ`. -/
theorem goldenRatio_zpow_strictMono : StrictMono (fun k : ℤ ↦ goldenRatio ^ k) :=
  zpow_right_strictMono₀ one_lt_goldenRatio

/-- Two-step integer-power recurrence `φ ^ (k + 2) = φ ^ (k + 1) + φ ^ k` for all `k ∈ ℤ`. -/
theorem goldenRatio_zpow_add_two_eq (k : ℤ) :
    goldenRatio ^ (k + 2) = goldenRatio ^ (k + 1) + goldenRatio ^ k := by
  rw [zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenRatio_ne_zero, zpow_one, zpow_two, ← sq,
    goldenRatio_sq]
  ring

/-- Two-step integer-power recurrence `ψ ^ (k + 2) = ψ ^ (k + 1) + ψ ^ k` for all `k ∈ ℤ`. -/
theorem goldenConj_zpow_add_two (k : ℤ) :
    goldenConj ^ (k + 2) = goldenConj ^ (k + 1) + goldenConj ^ k := by
  rw [zpow_add₀ goldenConj_ne_zero, zpow_add₀ goldenConj_ne_zero, zpow_one, zpow_two, ← sq,
    goldenConj_sq]
  ring

/-- Doubling identity `2 * φ ^ k = φ ^ (k + 1) + φ ^ (k - 2)` for all `k ∈ ℤ`. -/
theorem two_mul_goldenRatio_zpow_eq (k : ℤ) :
    2 * goldenRatio ^ k = goldenRatio ^ (k + 1) + goldenRatio ^ (k - 2) := by
  have h1 : goldenRatio ^ (k + 1) = goldenRatio ^ k + goldenRatio ^ (k - 1) := by
    simpa [show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] using
      goldenRatio_zpow_add_two_eq (k - 1)
  have h2 : goldenRatio ^ k = goldenRatio ^ (k - 1) + goldenRatio ^ (k - 2) := by
    simpa [show k - 2 + 2 = k by ring, show k - 2 + 1 = k - 1 by ring] using
      goldenRatio_zpow_add_two_eq (k - 2)
  linarith

/-- Shift difference identity `φ ^ k - φ ^ (k - 1) = φ ^ (k - 2)` for all `k ∈ ℤ`. -/
theorem goldenRatio_zpow_sub_one_eq (k : ℤ) :
    goldenRatio ^ k - goldenRatio ^ (k - 1) = goldenRatio ^ (k - 2) := by
  have h : goldenRatio ^ k = goldenRatio ^ (k - 1) + goldenRatio ^ (k - 2) := by
    simpa [show k - 2 + 2 = k by ring, show k - 2 + 1 = k - 1 by ring] using
      goldenRatio_zpow_add_two_eq (k - 2)
  linarith

/-- Shift difference identity `φ ^ k - φ ^ (k - 2) = φ ^ (k - 1)` for all `k ∈ ℤ`. -/
theorem goldenRatio_zpow_sub_two_eq (k : ℤ) :
    goldenRatio ^ k - goldenRatio ^ (k - 2) = goldenRatio ^ (k - 1) := by
  have h : goldenRatio ^ k = goldenRatio ^ (k - 1) + goldenRatio ^ (k - 2) := by
    simpa [show k - 2 + 2 = k by ring, show k - 2 + 1 = k - 1 by ring] using
      goldenRatio_zpow_add_two_eq (k - 2)
  linarith

/-! ### Conjugate-inversion formula -/

/-- Conjugate-inversion identity `ψ ^ k = (-1) ^ k * φ ^ (-k)` for all `k ∈ ℤ`. -/
theorem goldenConj_zpow (k : ℤ) :
    goldenConj ^ k = (-1 : ℝ) ^ k * goldenRatio ^ (-k) := by
  have hψ : goldenConj = (-1 : ℝ) * goldenRatio⁻¹ := by
    linarith [inv_goldenRatio]
  rw [hψ, mul_zpow, inv_zpow']

/-- For every even integer `k`, `ψ ^ k = φ ^ (-k)`. -/
theorem goldenConj_zpow_of_even {k : ℤ} (hk : Even k) :
    goldenConj ^ k = goldenRatio ^ (-k) := by
  rw [goldenConj_zpow, hk.neg_one_zpow, one_mul]

/-- For every odd integer `k`, `ψ ^ k = -φ ^ (-k)`. -/
theorem goldenConj_zpow_of_odd {k : ℤ} (hk : Odd k) :
    goldenConj ^ k = -goldenRatio ^ (-k) := by
  rw [goldenConj_zpow, hk.neg_one_zpow, neg_one_mul]

/-- For every integer `k`, `|ψ ^ k| = φ ^ (-k)`. -/
theorem abs_goldenConj_zpow (k : ℤ) :
    |goldenConj ^ k| = goldenRatio ^ (-k) := by
  rw [goldenConj_zpow, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (goldenRatio_zpow_pos (-k))]

/-! ### Binet–Lucas formula and symmetric/antisymmetric power sums -/

/-- **Binet–Lucas formula**: `(Nat.lucas n : ℝ) = φ ^ n + ψ ^ n` for all `n ∈ ℕ`. -/
theorem coe_lucas_eq_goldenRatio_add_goldenConj (n : ℕ) :
    (Nat.lucas n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.lucas_zero]
    norm_num
  | one =>
    rw [Nat.lucas_one, Nat.cast_one, pow_one, pow_one, goldenRatio_add_goldenConj]
  | more n ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ih0, ih1]
    have hφ : goldenRatio ^ (n + 2) = goldenRatio ^ (n + 1) + goldenRatio ^ n := by
      rw [pow_add, goldenRatio_sq]
      ring
    have hψ : goldenConj ^ (n + 2) = goldenConj ^ (n + 1) + goldenConj ^ n := by
      rw [pow_add, goldenConj_sq]
      ring
    linarith

/-- For every even natural number `n`, `φ ^ n + φ ^ (-n) = L_n` in `ℝ`. -/
theorem goldenRatio_pow_add_zpow_neg_of_even {n : ℕ} (hn : Even n) :
    goldenRatio ^ n + goldenRatio ^ (-(n : ℤ)) = (Nat.lucas n : ℝ) := by
  have hn' : Even (n : ℤ) := by
    obtain ⟨m, rfl⟩ := hn
    exact ⟨m, by push_cast; rfl⟩
  have hψ : goldenConj ^ n = goldenRatio ^ (-(n : ℤ)) := by
    simpa only [zpow_natCast] using goldenConj_zpow_of_even hn'
  rw [coe_lucas_eq_goldenRatio_add_goldenConj, hψ]

/-- For every odd natural number `n`, `φ ^ n - φ ^ (-n) = L_n` in `ℝ`. -/
theorem goldenRatio_pow_sub_zpow_neg_of_odd {n : ℕ} (hn : Odd n) :
    goldenRatio ^ n - goldenRatio ^ (-(n : ℤ)) = (Nat.lucas n : ℝ) := by
  have hn' : Odd (n : ℤ) := by
    obtain ⟨m, rfl⟩ := hn
    exact ⟨m, by push_cast; rfl⟩
  have hψ : goldenConj ^ n = -goldenRatio ^ (-(n : ℤ)) := by
    simpa only [zpow_natCast] using goldenConj_zpow_of_odd hn'
  rw [coe_lucas_eq_goldenRatio_add_goldenConj, hψ]
  ring

/-- For every even integer `k`, `φ ^ k + φ ^ (-k) = L_{|k|}` in `ℝ`. -/
theorem goldenRatio_zpow_add_neg_of_even {k : ℤ} (hk : Even k) :
    goldenRatio ^ k + goldenRatio ^ (-k) = (Nat.lucas k.natAbs : ℝ) := by
  have hn : Even k.natAbs := Int.natAbs_even.mpr hk
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    rw [zpow_natCast, goldenRatio_pow_add_zpow_neg_of_even hn]
  · conv_lhs => rw [h]
    rw [neg_neg, zpow_natCast, add_comm, goldenRatio_pow_add_zpow_neg_of_even hn]

/-- For every odd integer `k`, `φ ^ k + φ ^ (-k) = F_{|k|} * √5` in `ℝ`. -/
theorem goldenRatio_zpow_add_neg_of_odd {k : ℤ} (hk : Odd k) :
    goldenRatio ^ k + goldenRatio ^ (-k) = (Nat.fib k.natAbs : ℝ) * Real.sqrt 5 := by
  set n := k.natAbs
  have hn : Odd (n : ℤ) := by
    obtain ⟨m, hm⟩ := hk
    rcases Int.natAbs_eq k with h | h
    · exact ⟨m, by omega⟩
    · exact ⟨-m - 1, by omega⟩
  have hψ : goldenConj ^ n = -goldenRatio ^ (-(n : ℤ)) := by
    simpa only [zpow_natCast] using goldenConj_zpow_of_odd hn
  have hfib : goldenRatio ^ n + goldenRatio ^ (-(n : ℤ)) = (Nat.fib n : ℝ) * Real.sqrt 5 := by
    have h5 : Real.sqrt 5 ≠ 0 := by positivity
    rw [coe_fib_eq, div_mul_cancel₀ _ h5, hψ]
    ring
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    rwa [zpow_natCast]
  · conv_lhs => rw [h]
    rwa [neg_neg, zpow_natCast, add_comm]

/-- Signed Binet–Lucas identity at negative integer exponents:
`φ ^ (-t) + ψ ^ (-t) = (-1) ^ t * L_t` for all `t ∈ ℕ`. -/
theorem goldenRatio_zpow_neg_add_goldenConj_zpow_neg (t : ℕ) :
    goldenRatio ^ (-(t : ℤ)) + goldenConj ^ (-(t : ℤ)) = (-1 : ℝ) ^ t * (Nat.lucas t : ℝ) := by
  have h1 : goldenRatio ^ (-(t : ℤ)) = (-1 : ℝ) ^ t * goldenConj ^ t := by
    have h := goldenConj_zpow (t : ℤ)
    rw [zpow_natCast, zpow_natCast] at h
    calc goldenRatio ^ (-(t : ℤ))
        = ((-1 : ℝ) ^ t * (-1 : ℝ) ^ t) * goldenRatio ^ (-(t : ℤ)) := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      _ = (-1 : ℝ) ^ t * goldenConj ^ t := by rw [mul_assoc, ← h]
  have h2 : goldenConj ^ (-(t : ℤ)) = (-1 : ℝ) ^ t * goldenRatio ^ t := by
    rw [goldenConj_zpow, neg_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, inv_neg_one]
  rw [h1, h2, coe_lucas_eq_goldenRatio_add_goldenConj]
  ring

/-! ### Convergent geometric tails and finite telescoping -/

/-- Finite odd-exponent telescoping identity:
`(∑ m ∈ Finset.Ico a b, φ ^ (2 * m + 1)) + φ ^ (2 * a) = φ ^ (2 * b)` whenever `a ≤ b` in `ℤ`. -/
theorem sum_Ico_goldenRatio_zpow_two_mul_add_one {a b : ℤ} (hab : a ≤ b) :
    (∑ m ∈ Finset.Ico a b, goldenRatio ^ (2 * m + 1)) + goldenRatio ^ (2 * a) =
      goldenRatio ^ (2 * b) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  clear hab
  rw [Int.Ico_eq_finset_map, add_sub_cancel_left, Int.toNat_natCast, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    calc (∑ x ∈ Finset.range n, goldenRatio ^ (2 * (a + (x : ℤ)) + 1) +
            goldenRatio ^ (2 * (a + (n : ℤ)) + 1)) + goldenRatio ^ (2 * a)
        = ((∑ x ∈ Finset.range n, goldenRatio ^ (2 * (a + (x : ℤ)) + 1)) +
            goldenRatio ^ (2 * a)) + goldenRatio ^ (2 * (a + (n : ℤ)) + 1) := by ring
      _ = goldenRatio ^ (2 * (a + (n : ℤ)) + 1) + goldenRatio ^ (2 * (a + (n : ℤ))) := by
            rw [ih, add_comm]
      _ = goldenRatio ^ (2 * (a + ((n : ℤ) + 1))) := by
            rw [← goldenRatio_zpow_add_two_eq (2 * (a + (n : ℤ))),
              show 2 * (a + (n : ℤ)) + 2 = 2 * (a + ((n : ℤ) + 1)) by ring]

/-- For every integer `j`, the alternating base-`φ` tail `(φ ^ (j - 2 * i - 1))_{i ∈ ℕ}` has sum
`φ ^ j`. -/
theorem hasSum_goldenRatio_zpow_sub_two_mul_sub_one (j : ℤ) :
    HasSum (fun i : ℕ ↦ goldenRatio ^ (j - 2 * (i : ℤ) - 1)) (goldenRatio ^ j) := by
  have hr0 : 0 ≤ goldenRatio ^ (-2 : ℤ) := (goldenRatio_zpow_pos (-2)).le
  have hr1 : goldenRatio ^ (-2 : ℤ) < 1 := by
    simpa using goldenRatio_zpow_strictMono (show (-2 : ℤ) < 0 by decide)
  have hsub : 1 - goldenRatio ^ (-2 : ℤ) = goldenRatio⁻¹ := by
    simpa [zpow_neg_one] using goldenRatio_zpow_sub_two_eq 0
  have hgeom := hasSum_geometric_of_lt_one hr0 hr1
  rw [hsub, inv_inv] at hgeom
  convert hgeom.mul_left (goldenRatio ^ (j - 1)) using 1
  · ext i
    rw [← zpow_natCast (goldenRatio ^ (-2 : ℤ)) i, ← zpow_mul,
      ← zpow_add₀ goldenRatio_ne_zero]
    exact congrArg (goldenRatio ^ ·) (by ring)
  · rw [← zpow_add_one₀ goldenRatio_ne_zero, sub_add_cancel]

/-- For every integer `j`, the alternating base-`φ` tail `(φ ^ (j - 2 * i - 1))_{i ∈ ℕ}` is
summable. -/
theorem summable_goldenRatio_zpow_sub_two_mul_sub_one (j : ℤ) :
    Summable (fun i : ℕ ↦ goldenRatio ^ (j - 2 * (i : ℤ) - 1)) :=
  (hasSum_goldenRatio_zpow_sub_two_mul_sub_one j).summable

/-- Evaluation `∑' i : ℕ, φ ^ (j - 2 * i - 1) = φ ^ j` for every `j ∈ ℤ`. -/
theorem tsum_goldenRatio_zpow_sub_two_mul_sub_one (j : ℤ) :
    (∑' i : ℕ, goldenRatio ^ (j - 2 * (i : ℤ) - 1)) = goldenRatio ^ j :=
  (hasSum_goldenRatio_zpow_sub_two_mul_sub_one j).tsum_eq

/-- The even negative-exponent geometric series `(φ ^ (-2 * (i + 1)))_{i ∈ ℕ}` has sum `φ⁻¹`. -/
theorem hasSum_goldenRatio_zpow_neg_two_mul_succ :
    HasSum (fun i : ℕ ↦ goldenRatio ^ (-2 * ((i : ℤ) + 1))) goldenRatio⁻¹ := by
  convert hasSum_goldenRatio_zpow_sub_two_mul_sub_one (-1) using 1
  · ext i
    exact congrArg (goldenRatio ^ ·) (by ring)
  · exact (zpow_neg_one goldenRatio).symm

/-- The even negative-exponent geometric series `(φ ^ (-2 * (i + 1)))_{i ∈ ℕ}` is summable. -/
theorem summable_goldenRatio_zpow_neg_two_mul_succ :
    Summable (fun i : ℕ ↦ goldenRatio ^ (-2 * ((i : ℤ) + 1))) :=
  hasSum_goldenRatio_zpow_neg_two_mul_succ.summable

/-- Evaluation `∑' i : ℕ, φ ^ (-2 * (i + 1)) = φ⁻¹`. -/
theorem tsum_goldenRatio_zpow_neg_two_mul_succ :
    (∑' i : ℕ, goldenRatio ^ (-2 * ((i : ℤ) + 1))) = goldenRatio⁻¹ :=
  hasSum_goldenRatio_zpow_neg_two_mul_succ.tsum_eq

end PaperLib.Real
