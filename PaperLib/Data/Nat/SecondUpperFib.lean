module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Krčadinac's Second Upper Fibonacci Sequence, Spectral Root, and Generating Functions

Krčadinac's second upper Fibonacci sequence `(Nat.secondUpperFib k)_{k ∈ ℕ}` is the nonnegative
linear recurrence defined by `a_0 = 0`, `a_1 = a_2 = a_3 = 1`, and
`a_{k + 4} = a_{k + 3} + a_{k + 2} + a_k`, whose shifted entries `a_{m + 2}` enumerate binary
strings of length `m` having no isolated `1` bits. Eliminating the spurious root `-1` of its
quartic characteristic polynomial `X^4 - X^3 - X^2 - 1 = (X + 1)(X^3 - 2 X^2 + X - 1)` yields the
signed third-order recurrence `a_{k + 3} = 2 a_{k + 2} - a_{k + 1} + a_k` over `ℤ` and `ℝ`.

The unique real root `ψ = Real.secondUpperGoldenMean ≈ 1.7548776662...` of
`X^3 - 2 X^2 + X - 1 = 0` is constructed explicitly by Cardano's formula with strictly positive
radicands `(25 ± 3 √69) / 2`. Using only real algebra and a quadratic Lyapunov energy for the
spectral residual `a_k - c ψ^k` with `c = (ψ - 1) / (3 ψ^2 - 4 ψ + 1) = (3 ψ - 1)⁻¹`, this
module establishes exponential convergence `a_k - c ψ^k → 0`, exact ratio limits
`a_{k + d} / a_k → ψ^d` and `a_k / a_{k + d} → (ψ⁻¹)^d`, and explicit `HasSum` / `tsum`
ordinary generating functions for both `Nat.secondUpperFib` (on `|z| < ψ⁻¹`) and `Nat.fib` (on
`|z| < Real.goldenRatio⁻¹`).

## Main declarations

* `Nat.secondUpperFib`: Krčadinac's second upper Fibonacci sequence, with initial values
  `secondUpperFib_zero` through `secondUpperFib_ten`, monotonicity (`secondUpperFib_monotone`),
  positivity (`secondUpperFib_pos`, `secondUpperFib_pos_iff`, `secondUpperFib_eq_zero_iff`),
  exponential bound (`secondUpperFib_le_two_pow`), and signed three-step recurrences
  (`secondUpperFib_add_three_int`, `secondUpperFib_add_three_real`).
* `Real.secondUpperGoldenMean`: explicit Cardano real root `ψ` of `X^3 - 2 X^2 + X - 1 = 0`, with
  radicand positivity (`secondUpperGoldenMean_radicand_add_pos`,
  `secondUpperGoldenMean_radicand_sub_pos`), cubic/quartic and reciprocal equations
  (`secondUpperGoldenMean_cubic`, `secondUpperGoldenMean_quartic`,
  `inv_secondUpperGoldenMean_cubic`, `inv_secondUpperGoldenMean_quartic`), uniqueness
  (`eq_secondUpperGoldenMean_of_cubic`), tight numerical enclosures
  (`secondUpperGoldenMean_gt_17548776`, `secondUpperGoldenMean_lt_17548777`,
  `secondUpperGoldenMean_gt_17548`, `secondUpperGoldenMean_lt_17549`), and denominator
  factorization and positivity (`secondUpperGoldenMean_cubic_poly_factor`,
  `secondUpperGoldenMean_quad_factor_pos`, `secondUpperGoldenMean_cubic_poly_pos`,
  `secondUpperGoldenMean_quartic_poly_pos`).
* `Real.secondUpperFibAsymptoticConst`: spectral amplitude `c = (ψ - 1) / (3 ψ^2 - 4 ψ + 1)`,
  with pure-real asymptotic convergence (`tendsto_secondUpperFib_sub_const_mul_pow`,
  `tendsto_secondUpperFib_div_pow`, `tendsto_secondUpperFib_succ_div`,
  `tendsto_secondUpperFib_add_div`, `tendsto_secondUpperFib_div_add`) and sharp exponential upper
  bound (`exists_secondUpperFib_le_const_mul_pow`).
* `Real.summable_secondUpperFib_mul_pow`, `Real.hasSum_secondUpperFib_add_two_mul_pow`,
  `Real.tsum_secondUpperFib_add_two_mul_pow`, `Real.hasSum_secondUpperFib_mul_pow`,
  `Real.tsum_secondUpperFib_mul_pow`, `Real.secondUpperFib_gf_eq_quartic`: ordinary generating
  functions of `Nat.secondUpperFib` on `|z| < ψ⁻¹`.
* `Real.summable_fib_mul_pow`, `Real.hasSum_fib_mul_pow`, `Real.hasSum_fib_add_two_mul_pow`,
  `Real.tsum_fib_mul_pow`, `Real.tsum_fib_add_two_mul_pow`: ordinary generating functions of
  `Nat.fib` on `|z| < Real.goldenRatio⁻¹`.
-/

public section

namespace Nat

/-! ### Krčadinac's second upper Fibonacci sequence -/

/-- Krčadinac's second upper Fibonacci sequence `a_0 = 0`, `a_1 = a_2 = a_3 = 1`, and
`a_{k + 4} = a_{k + 3} + a_{k + 2} + a_k`. -/
def secondUpperFib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | k + 4 => secondUpperFib (k + 3) + secondUpperFib (k + 2) + secondUpperFib k

@[simp]
theorem secondUpperFib_zero : secondUpperFib 0 = 0 := by rfl

@[simp]
theorem secondUpperFib_one : secondUpperFib 1 = 1 := by rfl

@[simp]
theorem secondUpperFib_two : secondUpperFib 2 = 1 := by rfl

@[simp]
theorem secondUpperFib_three : secondUpperFib 3 = 1 := by rfl

/-- The defining fourth-order nonnegative recurrence for `Nat.secondUpperFib`. -/
theorem secondUpperFib_add_four (k : ℕ) :
    secondUpperFib (k + 4) =
      secondUpperFib (k + 3) + secondUpperFib (k + 2) + secondUpperFib k := by rfl

/-- Evaluation `secondUpperFib 4 = 2`. -/
theorem secondUpperFib_four : secondUpperFib 4 = 2 := by rfl

/-- Evaluation `secondUpperFib 5 = 4`. -/
theorem secondUpperFib_five : secondUpperFib 5 = 4 := by rfl

/-- Evaluation `secondUpperFib 6 = 7`. -/
theorem secondUpperFib_six : secondUpperFib 6 = 7 := by rfl

/-- Evaluation `secondUpperFib 7 = 12`. -/
theorem secondUpperFib_seven : secondUpperFib 7 = 12 := by rfl

/-- Evaluation `secondUpperFib 8 = 21`. -/
theorem secondUpperFib_eight : secondUpperFib 8 = 21 := by rfl

/-- Evaluation `secondUpperFib 9 = 37`. -/
theorem secondUpperFib_nine : secondUpperFib 9 = 37 := by rfl

/-- Evaluation `secondUpperFib 10 = 65`. -/
theorem secondUpperFib_ten : secondUpperFib 10 = 65 := by rfl

/-- `Nat.secondUpperFib` is nondecreasing at every step. -/
theorem secondUpperFib_le_succ : ∀ k, secondUpperFib k ≤ secondUpperFib (k + 1)
  | 0 => by simp
  | 1 => by simp
  | 2 => by simp
  | k + 3 => by
    rw [show k + 3 + 1 = k + 4 from rfl, secondUpperFib_add_four]
    omega

/-- `Nat.secondUpperFib` is monotone on `ℕ`. -/
theorem secondUpperFib_monotone : Monotone secondUpperFib :=
  monotone_nat_of_le_succ secondUpperFib_le_succ

/-- Every positive-indexed second upper Fibonacci number is strictly positive. -/
theorem secondUpperFib_pos {k : ℕ} (hk : 0 < k) : 0 < secondUpperFib k :=
  lt_of_lt_of_le (by simp : 0 < secondUpperFib 1) (secondUpperFib_monotone hk)

@[simp]
theorem secondUpperFib_eq_zero_iff {k : ℕ} : secondUpperFib k = 0 ↔ k = 0 := by
  constructor
  · intro hk
    by_contra hne
    exact (secondUpperFib_pos (Nat.pos_of_ne_zero hne)).ne' hk
  · rintro rfl
    rfl

@[simp]
theorem secondUpperFib_pos_iff {k : ℕ} : 0 < secondUpperFib k ↔ 0 < k := by
  simp [Nat.pos_iff_ne_zero]

/-- Coarse exponential upper bound `secondUpperFib k ≤ 2 ^ k`. -/
theorem secondUpperFib_le_two_pow : ∀ k, secondUpperFib k ≤ 2 ^ k
  | 0 => by simp
  | 1 => by simp
  | 2 => by simp
  | 3 => by simp
  | k + 4 => by
    rw [secondUpperFib_add_four]
    have h3 := secondUpperFib_le_two_pow (k + 3)
    have h2 := secondUpperFib_le_two_pow (k + 2)
    have h0 := secondUpperFib_le_two_pow k
    have hpow : 2 ^ (k + 4) = 2 ^ (k + 3) + 2 ^ (k + 2) + 2 ^ (k + 2) := by ring
    have hle : 2 ^ k ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Signed third-order recurrence for `Nat.secondUpperFib` in `ℤ`:
`a_{k + 3} = 2 a_{k + 2} - a_{k + 1} + a_k`. -/
theorem secondUpperFib_add_three_int (k : ℕ) :
    (secondUpperFib (k + 3) : ℤ) =
      2 * secondUpperFib (k + 2) - secondUpperFib (k + 1) + secondUpperFib k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h4 : (secondUpperFib (k + 4) : ℤ) =
        secondUpperFib (k + 3) + secondUpperFib (k + 2) + secondUpperFib k := by
      exact_mod_cast secondUpperFib_add_four k
    linarith

/-- Signed third-order recurrence for `Nat.secondUpperFib` in `ℝ`:
`a_{k + 3} = 2 a_{k + 2} - a_{k + 1} + a_k`. -/
theorem secondUpperFib_add_three_real (k : ℕ) :
    (secondUpperFib (k + 3) : ℝ) =
      2 * secondUpperFib (k + 2) - secondUpperFib (k + 1) + secondUpperFib k := by
  exact_mod_cast secondUpperFib_add_three_int k

end Nat

namespace Real

/-! ### The real cubic root `Real.secondUpperGoldenMean` -/

/-- The unique real root `ψ ≈ 1.7548776662...` of `X^3 - 2 X^2 + X - 1 = 0`, defined explicitly
by Cardano's formula. -/
noncomputable def secondUpperGoldenMean : ℝ :=
  (2 + ((25 + 3 * √69) / 2) ^ ((1 : ℝ) / 3) + ((25 - 3 * √69) / 2) ^ ((1 : ℝ) / 3)) / 3

/-- Definitional formula for `Real.secondUpperGoldenMean`. -/
theorem secondUpperGoldenMean_def :
    secondUpperGoldenMean =
      (2 + ((25 + 3 * √69) / 2) ^ ((1 : ℝ) / 3) +
        ((25 - 3 * √69) / 2) ^ ((1 : ℝ) / 3)) / 3 := by
  rfl

/-- The upper Cardano radicand `(25 + 3 √69) / 2` is strictly positive. -/
theorem secondUpperGoldenMean_radicand_add_pos : 0 < (25 + 3 * √69) / 2 := by
  positivity

/-- The lower Cardano radicand `(25 - 3 √69) / 2` is strictly positive. -/
theorem secondUpperGoldenMean_radicand_sub_pos : 0 < (25 - 3 * √69) / 2 := by
  have hsq : (3 * √69) ^ 2 < (25 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 69)]
    norm_num
  have hlt : 3 * √69 < 25 := by
    nlinarith [Real.sqrt_nonneg 69]
  linarith

/-- `Real.secondUpperGoldenMean` satisfies the cubic equation `ψ^3 - 2 ψ^2 + ψ - 1 = 0`. -/
theorem secondUpperGoldenMean_cubic :
    secondUpperGoldenMean ^ 3 - 2 * secondUpperGoldenMean ^ 2 + secondUpperGoldenMean - 1 = 0 := by
  set A : ℝ := (25 + 3 * √69) / 2
  set B : ℝ := (25 - 3 * √69) / 2
  set u : ℝ := A ^ ((1 : ℝ) / 3)
  set v : ℝ := B ^ ((1 : ℝ) / 3)
  have hA : 0 < A := secondUpperGoldenMean_radicand_add_pos
  have hB : 0 < B := secondUpperGoldenMean_radicand_sub_pos
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hA _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hB _
  have hu3 : u ^ 3 = A := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hA.le]
    norm_num
  have hv3 : v ^ 3 = B := by
    rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hB.le]
    norm_num
  have hAB : A * B = 1 := by
    have h69 : (√69) ^ 2 = 69 := Real.sq_sqrt (by norm_num)
    dsimp only [A, B]
    linear_combination -(9 : ℝ) / 4 * h69
  have huv3 : (u * v) ^ 3 = 1 := by
    rw [mul_pow, hu3, hv3, hAB]
  have huv : u * v = 1 := by
    have hfac : (u * v - 1) * ((u * v) ^ 2 + u * v + 1) = 0 := by
      linear_combination huv3
    have hpos : 0 < (u * v) ^ 2 + u * v + 1 := by positivity
    nlinarith
  have hsum : A + B = 25 := by dsimp only [A, B]; ring
  rw [secondUpperGoldenMean_def]
  change ((2 + u + v) / 3) ^ 3 - 2 * ((2 + u + v) / 3) ^ 2 + (2 + u + v) / 3 - 1 = 0
  linear_combination (1 : ℝ) / 27 * hu3 + (1 : ℝ) / 27 * hv3 - (1 : ℝ) / 27 * hsum
    + (u + v) / 9 * huv

/-- `Real.secondUpperGoldenMean` satisfies the quartic equation `ψ^4 = ψ^3 + ψ^2 + 1`. -/
theorem secondUpperGoldenMean_quartic :
    secondUpperGoldenMean ^ 4 =
      secondUpperGoldenMean ^ 3 + secondUpperGoldenMean ^ 2 + 1 := by
  linear_combination (secondUpperGoldenMean + 1) * secondUpperGoldenMean_cubic

private lemma cubic_poly_neg_of_le_one {x : ℝ} (hx : x ≤ 1) :
    x ^ 3 - 2 * x ^ 2 + x - 1 < 0 := by
  have hrew : x ^ 3 - 2 * x ^ 2 + x - 1 = x * (x - 1) ^ 2 - 1 := by ring
  rw [hrew]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hnonpos : x * (x - 1) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (sq_nonneg _)
    linarith
  · have hsq : (x - 1) ^ 2 < 1 := by nlinarith
    have hmul : x * (x - 1) ^ 2 < 1 := by nlinarith
    linarith

private lemma cubic_poly_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ x ^ 3 - 2 * x ^ 2 + x - 1) (Set.Ici 1) := by
  intro x hx y hy hxy
  have h1 : x ^ 3 - 2 * x ^ 2 + x - 1 = x * (x - 1) ^ 2 - 1 := by ring
  have h2 : y ^ 3 - 2 * y ^ 2 + y - 1 = y * (y - 1) ^ 2 - 1 := by ring
  dsimp only
  rw [h1, h2]
  have hx1 : 1 ≤ x := hx
  have hsq : (x - 1) ^ 2 < (y - 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (x - 1)]

/-- `Real.secondUpperGoldenMean` is strictly greater than `1`. -/
theorem one_lt_secondUpperGoldenMean : 1 < secondUpperGoldenMean := by
  by_contra hle
  push Not at hle
  linarith [cubic_poly_neg_of_le_one hle, secondUpperGoldenMean_cubic]

/-- `Real.secondUpperGoldenMean` is strictly positive. -/
theorem secondUpperGoldenMean_pos : 0 < secondUpperGoldenMean :=
  lt_trans zero_lt_one one_lt_secondUpperGoldenMean

/-- `Real.secondUpperGoldenMean` is nonzero. -/
theorem secondUpperGoldenMean_ne_zero : secondUpperGoldenMean ≠ 0 :=
  secondUpperGoldenMean_pos.ne'

/-- The reciprocal `secondUpperGoldenMean⁻¹` is strictly positive. -/
theorem inv_secondUpperGoldenMean_pos : 0 < secondUpperGoldenMean⁻¹ :=
  inv_pos.mpr secondUpperGoldenMean_pos

/-- The reciprocal `secondUpperGoldenMean⁻¹` is strictly less than `1`. -/
theorem inv_secondUpperGoldenMean_lt_one : secondUpperGoldenMean⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ one_lt_secondUpperGoldenMean

/-- The reciprocal `ψ⁻¹` satisfies `1 - 2 ψ⁻¹ + (ψ⁻¹)^2 - (ψ⁻¹)^3 = 0`. -/
theorem inv_secondUpperGoldenMean_cubic :
    1 - 2 * secondUpperGoldenMean⁻¹ + (secondUpperGoldenMean⁻¹) ^ 2 -
      (secondUpperGoldenMean⁻¹) ^ 3 = 0 := by
  have hne := secondUpperGoldenMean_ne_zero
  field_simp
  linear_combination secondUpperGoldenMean_cubic

/-- The reciprocal `ψ⁻¹` satisfies `1 - ψ⁻¹ - (ψ⁻¹)^2 - (ψ⁻¹)^4 = 0`. -/
theorem inv_secondUpperGoldenMean_quartic :
    1 - secondUpperGoldenMean⁻¹ - (secondUpperGoldenMean⁻¹) ^ 2 -
      (secondUpperGoldenMean⁻¹) ^ 4 = 0 := by
  have hne := secondUpperGoldenMean_ne_zero
  field_simp
  linear_combination secondUpperGoldenMean_quartic

/-- `Real.secondUpperGoldenMean` is the unique real root of `X^3 - 2 X^2 + X - 1 = 0`. -/
theorem eq_secondUpperGoldenMean_of_cubic (x : ℝ) (hx : x ^ 3 - 2 * x ^ 2 + x - 1 = 0) :
    x = secondUpperGoldenMean := by
  have hx1 : 1 < x := by
    by_contra hle
    push Not at hle
    linarith [cubic_poly_neg_of_le_one hle]
  exact cubic_poly_strictMonoOn.injOn hx1.le one_lt_secondUpperGoldenMean.le
    (hx.trans secondUpperGoldenMean_cubic.symm)

private lemma lt_secondUpperGoldenMean_of_cubic_neg {a : ℝ} (ha : 1 ≤ a)
    (hneg : a ^ 3 - 2 * a ^ 2 + a - 1 < 0) : a < secondUpperGoldenMean := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith [secondUpperGoldenMean_cubic]
  · have hgt := cubic_poly_strictMonoOn one_lt_secondUpperGoldenMean.le ha hlt
    dsimp only at hgt
    linarith [secondUpperGoldenMean_cubic]

private lemma secondUpperGoldenMean_lt_of_cubic_pos {b : ℝ} (hb : 1 ≤ b)
    (hpos : 0 < b ^ 3 - 2 * b ^ 2 + b - 1) : secondUpperGoldenMean < b := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith [secondUpperGoldenMean_cubic]
  · have hlt' := cubic_poly_strictMonoOn hb one_lt_secondUpperGoldenMean.le hlt
    dsimp only at hlt'
    linarith [secondUpperGoldenMean_cubic]

/-- Seven-decimal lower bound `1.7548776 < Real.secondUpperGoldenMean`. -/
theorem secondUpperGoldenMean_gt_17548776 :
    (17548776 : ℝ) / 10000000 < secondUpperGoldenMean :=
  lt_secondUpperGoldenMean_of_cubic_neg (by norm_num) (by norm_num)

/-- Seven-decimal upper bound `Real.secondUpperGoldenMean < 1.7548777`. -/
theorem secondUpperGoldenMean_lt_17548777 :
    secondUpperGoldenMean < (17548777 : ℝ) / 10000000 :=
  secondUpperGoldenMean_lt_of_cubic_pos (by norm_num) (by norm_num)

/-- Four-decimal lower bound `1.7548 < Real.secondUpperGoldenMean`. -/
theorem secondUpperGoldenMean_gt_17548 :
    (17548 : ℝ) / 10000 < secondUpperGoldenMean := by
  linarith [secondUpperGoldenMean_gt_17548776]

/-- Four-decimal upper bound `Real.secondUpperGoldenMean < 1.7549`. -/
theorem secondUpperGoldenMean_lt_17549 :
    secondUpperGoldenMean < (17549 : ℝ) / 10000 := by
  linarith [secondUpperGoldenMean_lt_17548777]

/-- `Real.secondUpperGoldenMean` is strictly less than `2`. -/
theorem secondUpperGoldenMean_lt_two : secondUpperGoldenMean < 2 := by
  linarith [secondUpperGoldenMean_lt_17549]

/-- Real factorization of the cubic generating-function denominator `1 - 2 z + z^2 - z^3`. -/
theorem secondUpperGoldenMean_cubic_poly_factor (z : ℝ) :
    1 - 2 * z + z ^ 2 - z ^ 3 =
      (1 - secondUpperGoldenMean * z) *
        (1 + (secondUpperGoldenMean - 2) * z + secondUpperGoldenMean⁻¹ * z ^ 2) := by
  have hne := secondUpperGoldenMean_ne_zero
  field_simp
  linear_combination z ^ 2 * secondUpperGoldenMean_cubic

private lemma secondUpperGoldenMean_lyapunov_delta_pos :
    0 < secondUpperGoldenMean⁻¹ - (secondUpperGoldenMean - 2) ^ 2 / 4 := by
  have hψ1 := one_lt_secondUpperGoldenMean
  have hψ2 := secondUpperGoldenMean_lt_two
  have hpos := secondUpperGoldenMean_pos
  have hne := secondUpperGoldenMean_ne_zero
  have hsq : (secondUpperGoldenMean - 2) ^ 2 < 1 := by nlinarith
  have hmul : secondUpperGoldenMean * (secondUpperGoldenMean - 2) ^ 2 < 4 := by nlinarith
  have hdiv : 0 < (4 - secondUpperGoldenMean * (secondUpperGoldenMean - 2) ^ 2) /
      (4 * secondUpperGoldenMean) :=
    div_pos (by linarith) (by positivity)
  convert hdiv using 1
  field_simp

/-- The quadratic cofactor `1 + (ψ - 2) z + ψ⁻¹ z^2` is strictly positive for all `z : ℝ`. -/
theorem secondUpperGoldenMean_quad_factor_pos (z : ℝ) :
    0 < 1 + (secondUpperGoldenMean - 2) * z + secondUpperGoldenMean⁻¹ * z ^ 2 := by
  set ψ := secondUpperGoldenMean
  have hpos : 0 < ψ := secondUpperGoldenMean_pos
  have hne : ψ ≠ 0 := secondUpperGoldenMean_ne_zero
  have hδ : 0 < ψ⁻¹ - (ψ - 2) ^ 2 / 4 := secondUpperGoldenMean_lyapunov_delta_pos
  have hcomp : 1 + (ψ - 2) * z + ψ⁻¹ * z ^ 2 =
      ψ⁻¹ * (z + ψ * (ψ - 2) / 2) ^ 2 + ψ * (ψ⁻¹ - (ψ - 2) ^ 2 / 4) := by
    field_simp; ring
  rw [hcomp]
  linarith [mul_nonneg inv_secondUpperGoldenMean_pos.le (sq_nonneg (z + ψ * (ψ - 2) / 2)),
    mul_pos hpos hδ]

/-- The cubic denominator `1 - 2 z + z^2 - z^3` is strictly positive for all `z < ψ⁻¹`. -/
theorem secondUpperGoldenMean_cubic_poly_pos {z : ℝ} (hz : z < secondUpperGoldenMean⁻¹) :
    0 < 1 - 2 * z + z ^ 2 - z ^ 3 := by
  rw [secondUpperGoldenMean_cubic_poly_factor]
  have hmul : secondUpperGoldenMean * z < 1 := by
    calc secondUpperGoldenMean * z < secondUpperGoldenMean * secondUpperGoldenMean⁻¹ :=
          mul_lt_mul_of_pos_left hz secondUpperGoldenMean_pos
      _ = 1 := mul_inv_cancel₀ secondUpperGoldenMean_ne_zero
  exact mul_pos (by linarith) (secondUpperGoldenMean_quad_factor_pos z)

/-- The quartic denominator `1 - z - z^2 - z^4` is strictly positive for all `-1 < z < ψ⁻¹`. -/
theorem secondUpperGoldenMean_quartic_poly_pos {z : ℝ} (hz₁ : -1 < z)
    (hz₂ : z < secondUpperGoldenMean⁻¹) : 0 < 1 - z - z ^ 2 - z ^ 4 := by
  have hfac : 1 - z - z ^ 2 - z ^ 4 = (1 + z) * (1 - 2 * z + z ^ 2 - z ^ 3) := by ring
  rw [hfac]
  exact mul_pos (by linarith) (secondUpperGoldenMean_cubic_poly_pos hz₂)

/-! ### Pure-real spectral asymptotics of `Nat.secondUpperFib` -/

/-- The spectral amplitude `c = (ψ - 1) / (3 ψ^2 - 4 ψ + 1)` governing
`Nat.secondUpperFib k ~ c * ψ^k`. -/
noncomputable def secondUpperFibAsymptoticConst : ℝ :=
  (secondUpperGoldenMean - 1) /
    (3 * secondUpperGoldenMean ^ 2 - 4 * secondUpperGoldenMean + 1)

/-- Definitional formula for `Real.secondUpperFibAsymptoticConst`. -/
theorem secondUpperFibAsymptoticConst_def :
    secondUpperFibAsymptoticConst =
      (secondUpperGoldenMean - 1) /
        (3 * secondUpperGoldenMean ^ 2 - 4 * secondUpperGoldenMean + 1) := by
  rfl

/-- Simplified reciprocal form `secondUpperFibAsymptoticConst = (3 * ψ - 1)⁻¹`. -/
theorem secondUpperFibAsymptoticConst_eq_inv :
    secondUpperFibAsymptoticConst = (3 * secondUpperGoldenMean - 1)⁻¹ := by
  rw [secondUpperFibAsymptoticConst_def]
  have hψ1 := one_lt_secondUpperGoldenMean
  have h1 : secondUpperGoldenMean - 1 ≠ 0 := by linarith
  have h2 : 3 * secondUpperGoldenMean - 1 ≠ 0 := by linarith
  have hfac : 3 * secondUpperGoldenMean ^ 2 - 4 * secondUpperGoldenMean + 1 =
      (secondUpperGoldenMean - 1) * (3 * secondUpperGoldenMean - 1) := by ring
  rw [hfac]
  field_simp

/-- The spectral amplitude `Real.secondUpperFibAsymptoticConst` is strictly positive. -/
theorem secondUpperFibAsymptoticConst_pos : 0 < secondUpperFibAsymptoticConst := by
  rw [secondUpperFibAsymptoticConst_eq_inv]
  exact inv_pos.mpr (by linarith [one_lt_secondUpperGoldenMean])

private lemma secondUpperFib_spectral_proj (k : ℕ) :
    (Nat.secondUpperFib (k + 2) : ℝ) +
        (secondUpperGoldenMean - 2) * (Nat.secondUpperFib (k + 1) : ℝ) +
        secondUpperGoldenMean⁻¹ * (Nat.secondUpperFib k : ℝ) =
      (secondUpperGoldenMean - 1) * secondUpperGoldenMean ^ k := by
  set ψ := secondUpperGoldenMean
  induction k with
  | zero => simp; ring
  | succ k ih =>
    have hrec := Nat.secondUpperFib_add_three_real k
    have hne : ψ ≠ 0 := secondUpperGoldenMean_ne_zero
    have hinv : ψ⁻¹ - 1 = ψ * (ψ - 2) := by
      field_simp; linear_combination -secondUpperGoldenMean_cubic
    calc (Nat.secondUpperFib (k + 3) : ℝ) + (ψ - 2) * (Nat.secondUpperFib (k + 2) : ℝ) +
            ψ⁻¹ * (Nat.secondUpperFib (k + 1) : ℝ)
        = ψ * (Nat.secondUpperFib (k + 2) : ℝ) +
            (ψ⁻¹ - 1) * (Nat.secondUpperFib (k + 1) : ℝ) +
            (Nat.secondUpperFib k : ℝ) := by rw [hrec]; ring
      _ = ψ * ((Nat.secondUpperFib (k + 2) : ℝ) + (ψ - 2) * (Nat.secondUpperFib (k + 1) : ℝ) +
            ψ⁻¹ * (Nat.secondUpperFib k : ℝ)) := by rw [hinv]; field_simp
      _ = (ψ - 1) * ψ ^ (k + 1) := by rw [ih, pow_succ]; ring

private lemma secondUpperFib_residual_rec (k : ℕ) :
    let r : ℕ → ℝ := fun n ↦
      (Nat.secondUpperFib n : ℝ) - secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ n
    r (k + 2) + (secondUpperGoldenMean - 2) * r (k + 1) + secondUpperGoldenMean⁻¹ * r k = 0 := by
  intro r
  set ψ := secondUpperGoldenMean
  set c := secondUpperFibAsymptoticConst
  have hne : ψ ≠ 0 := secondUpperGoldenMean_ne_zero
  have hψ1 : 1 < ψ := one_lt_secondUpperGoldenMean
  have hden : 3 * ψ ^ 2 - 4 * ψ + 1 ≠ 0 := by
    have hfac : 3 * ψ ^ 2 - 4 * ψ + 1 = (ψ - 1) * (3 * ψ - 1) := by ring
    rw [hfac]; exact mul_ne_zero (by linarith) (by linarith)
  have hcoeff : ψ ^ 2 + (ψ - 2) * ψ + ψ⁻¹ = 3 * ψ ^ 2 - 4 * ψ + 1 := by
    field_simp; linear_combination -secondUpperGoldenMean_cubic
  have hc : c = (ψ - 1) / (3 * ψ ^ 2 - 4 * ψ + 1) := secondUpperFibAsymptoticConst_def
  have hproj := secondUpperFib_spectral_proj k
  dsimp only [r]
  calc ((Nat.secondUpperFib (k + 2) : ℝ) - c * ψ ^ (k + 2)) +
          (ψ - 2) * ((Nat.secondUpperFib (k + 1) : ℝ) - c * ψ ^ (k + 1)) +
          ψ⁻¹ * ((Nat.secondUpperFib k : ℝ) - c * ψ ^ k)
      = ((Nat.secondUpperFib (k + 2) : ℝ) + (ψ - 2) * (Nat.secondUpperFib (k + 1) : ℝ) +
          ψ⁻¹ * (Nat.secondUpperFib k : ℝ)) -
          c * (ψ ^ 2 + (ψ - 2) * ψ + ψ⁻¹) * ψ ^ k := by ring
    _ = (ψ - 1) * ψ ^ k - ((ψ - 1) / (3 * ψ ^ 2 - 4 * ψ + 1)) * (3 * ψ ^ 2 - 4 * ψ + 1) *
          ψ ^ k := by rw [hproj, hcoeff, hc]
    _ = 0 := by rw [div_mul_cancel₀ _ hden, sub_self]

private lemma secondUpperFib_lyapunov_sq_bound :
    ∃ B ≥ 0, ∀ k : ℕ,
      ((Nat.secondUpperFib k : ℝ) -
          secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ k) ^ 2 ≤
        B * (secondUpperGoldenMean⁻¹) ^ k := by
  set ψ := secondUpperGoldenMean
  let r : ℕ → ℝ := fun n ↦
    (Nat.secondUpperFib n : ℝ) - secondUpperFibAsymptoticConst * ψ ^ n
  let E : ℕ → ℝ := fun n ↦ r (n + 1) ^ 2 + (ψ - 2) * r (n + 1) * r n + ψ⁻¹ * r n ^ 2
  have hE_step : ∀ k, E (k + 1) = ψ⁻¹ * E k := fun k ↦ by
    have hrec : r (k + 2) = -(ψ - 2) * r (k + 1) - ψ⁻¹ * r k := by
      linarith [secondUpperFib_residual_rec k]
    dsimp only [E]; rw [hrec]; ring
  have hE_eq : ∀ k, E k = (ψ⁻¹) ^ k * E 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [hE_step k, ih, pow_succ']; ring
  set δ : ℝ := ψ⁻¹ - (ψ - 2) ^ 2 / 4
  have hδ : 0 < δ := secondUpperGoldenMean_lyapunov_delta_pos
  have hE_ge : ∀ k, δ * r k ^ 2 ≤ E k := fun k ↦ by
    have hsq : E k = (r (k + 1) + (ψ - 2) / 2 * r k) ^ 2 + δ * r k ^ 2 := by
      dsimp only [E, δ]; ring
    rw [hsq]; linarith [sq_nonneg (r (k + 1) + (ψ - 2) / 2 * r k)]
  have hE0 : 0 ≤ E 0 := le_trans (mul_nonneg hδ.le (sq_nonneg _)) (hE_ge 0)
  refine ⟨E 0 / δ, div_nonneg hE0 hδ.le, fun k ↦ ?_⟩
  have hle : δ * r k ^ 2 ≤ (ψ⁻¹) ^ k * E 0 := hE_eq k ▸ hE_ge k
  calc r k ^ 2 = (δ * r k ^ 2) / δ := by field_simp [hδ.ne']
    _ ≤ ((ψ⁻¹) ^ k * E 0) / δ := div_le_div_of_nonneg_right hle hδ.le
    _ = (E 0 / δ) * (ψ⁻¹) ^ k := by ring

/-- Pure-real exponential convergence of the spectral residual
`(Nat.secondUpperFib k : ℝ) - c * ψ^k → 0`. -/
theorem tendsto_secondUpperFib_sub_const_mul_pow :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Nat.secondUpperFib k : ℝ) - secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ k)
      Filter.atTop (nhds 0) := by
  obtain ⟨B, _, hB⟩ := secondUpperFib_lyapunov_sq_bound
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (secondUpperGoldenMean⁻¹) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one inv_secondUpperGoldenMean_pos.le
      inv_secondUpperGoldenMean_lt_one
  have hsq : Filter.Tendsto
      (fun k : ℕ ↦
        ((Nat.secondUpperFib k : ℝ) -
          secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ k) ^ 2)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hB (by simpa using hpow.const_mul B)
  have habs : Filter.Tendsto
      (fun k : ℕ ↦
        ‖(Nat.secondUpperFib k : ℝ) -
          secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ k‖)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

/-- Normalized asymptotic limit `(Nat.secondUpperFib k : ℝ) / ψ^k → c`. -/
theorem tendsto_secondUpperFib_div_pow :
    Filter.Tendsto
      (fun k : ℕ ↦ (Nat.secondUpperFib k : ℝ) / secondUpperGoldenMean ^ k)
      Filter.atTop (nhds secondUpperFibAsymptoticConst) := by
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (secondUpperGoldenMean⁻¹) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one inv_secondUpperGoldenMean_pos.le
      inv_secondUpperGoldenMean_lt_one
  have hprod := (tendsto_secondUpperFib_sub_const_mul_pow.mul hpow).add_const
    secondUpperFibAsymptoticConst
  rw [mul_zero, zero_add] at hprod
  refine hprod.congr fun k ↦ ?_
  have hne : secondUpperGoldenMean ^ k ≠ 0 := pow_ne_zero k secondUpperGoldenMean_ne_zero
  rw [inv_pow]; field_simp; ring

/-- Shifted ratio limit
`(Nat.secondUpperFib (k + d) : ℝ) / (Nat.secondUpperFib k : ℝ) → ψ^d`. -/
theorem tendsto_secondUpperFib_add_div (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (Nat.secondUpperFib (k + d) : ℝ) / (Nat.secondUpperFib k : ℝ))
      Filter.atTop (nhds (secondUpperGoldenMean ^ d)) := by
  have hnum := (Filter.tendsto_add_atTop_iff_nat d).mpr tendsto_secondUpperFib_div_pow
  have hquot := (hnum.div tendsto_secondUpperFib_div_pow
    secondUpperFibAsymptoticConst_pos.ne').mul_const (secondUpperGoldenMean ^ d)
  rw [div_self secondUpperFibAsymptoticConst_pos.ne', one_mul] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hψk : secondUpperGoldenMean ^ k ≠ 0 := pow_ne_zero k secondUpperGoldenMean_ne_zero
  have hψd : secondUpperGoldenMean ^ d ≠ 0 := pow_ne_zero d secondUpperGoldenMean_ne_zero
  have hfk : (Nat.secondUpperFib k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.secondUpperFib_pos hk).ne'
  dsimp only [Pi.div_apply]
  rw [pow_add]
  field_simp

/-- Consecutive ratio limit
`(Nat.secondUpperFib (k + 1) : ℝ) / (Nat.secondUpperFib k : ℝ) → ψ`. -/
theorem tendsto_secondUpperFib_succ_div :
    Filter.Tendsto
      (fun k : ℕ ↦ (Nat.secondUpperFib (k + 1) : ℝ) / (Nat.secondUpperFib k : ℝ))
      Filter.atTop (nhds secondUpperGoldenMean) := by
  simpa using tendsto_secondUpperFib_add_div 1

/-- Reciprocal shifted ratio limit
`(Nat.secondUpperFib k : ℝ) / (Nat.secondUpperFib (k + d) : ℝ) → (ψ⁻¹)^d`. -/
theorem tendsto_secondUpperFib_div_add (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (Nat.secondUpperFib k : ℝ) / (Nat.secondUpperFib (k + d) : ℝ))
      Filter.atTop (nhds ((secondUpperGoldenMean⁻¹) ^ d)) := by
  have hinv := (tendsto_secondUpperFib_add_div d).inv₀
    (pow_ne_zero d secondUpperGoldenMean_ne_zero)
  simpa only [inv_div, inv_pow] using hinv

/-- Sharp exponential upper bound `∃ C > 0, ∀ k, (Nat.secondUpperFib k : ℝ) ≤ C * ψ^k`. -/
theorem exists_secondUpperFib_le_const_mul_pow :
    ∃ C > 0, ∀ k : ℕ, (Nat.secondUpperFib k : ℝ) ≤ C * secondUpperGoldenMean ^ k := by
  obtain ⟨B, hB0, hB⟩ := secondUpperFib_lyapunov_sq_bound
  refine ⟨secondUpperFibAsymptoticConst + √B,
    add_pos_of_pos_of_nonneg secondUpperFibAsymptoticConst_pos (Real.sqrt_nonneg B), fun k ↦ ?_⟩
  have hsq : ((Nat.secondUpperFib k : ℝ) -
      secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ k) ^ 2 ≤ B :=
    (hB k).trans (mul_le_of_le_one_right hB0
      (pow_le_one₀ inv_secondUpperGoldenMean_pos.le inv_secondUpperGoldenMean_lt_one.le))
  have hr : (Nat.secondUpperFib k : ℝ) -
      secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ k ≤ √B := by
    calc _ ≤ |(Nat.secondUpperFib k : ℝ) -
            secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ k| := le_abs_self _
      _ = √(((Nat.secondUpperFib k : ℝ) -
            secondUpperFibAsymptoticConst * secondUpperGoldenMean ^ k) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √B := Real.sqrt_le_sqrt hsq
  have hsqrt_le : √B ≤ √B * secondUpperGoldenMean ^ k :=
    le_mul_of_one_le_right (Real.sqrt_nonneg B) (one_le_pow₀ one_lt_secondUpperGoldenMean.le)
  linarith

/-! ### Ordinary generating functions for `Nat.secondUpperFib` and `Nat.fib` -/

/-- Absolute summability of shifted `Nat.secondUpperFib` power series for `|z| < ψ⁻¹`. -/
theorem summable_secondUpperFib_mul_pow (d : ℕ) {z : ℝ}
    (hz : |z| < secondUpperGoldenMean⁻¹) :
    Summable (fun m : ℕ ↦ (Nat.secondUpperFib (m + d) : ℝ) * z ^ m) := by
  obtain ⟨C, hC, hle⟩ := exists_secondUpperFib_le_const_mul_pow
  have hlt : secondUpperGoldenMean * |z| < 1 := by
    calc secondUpperGoldenMean * |z| < secondUpperGoldenMean * secondUpperGoldenMean⁻¹ :=
          mul_lt_mul_of_pos_left hz secondUpperGoldenMean_pos
      _ = 1 := mul_inv_cancel₀ secondUpperGoldenMean_ne_zero
  have hgeom : Summable (fun m : ℕ ↦
      (C * secondUpperGoldenMean ^ d) * (secondUpperGoldenMean * |z|) ^ m) :=
    (summable_geometric_of_lt_one (mul_nonneg secondUpperGoldenMean_pos.le (abs_nonneg z))
      hlt).mul_left _
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_pow]
  calc (Nat.secondUpperFib (m + d) : ℝ) * |z| ^ m
      ≤ (C * secondUpperGoldenMean ^ (m + d)) * |z| ^ m := by gcongr; exact hle (m + d)
    _ = (C * secondUpperGoldenMean ^ d) * (secondUpperGoldenMean ^ m * |z| ^ m) := by
        rw [pow_add]; ring

private lemma hasSum_secondUpperFib_shift_mul_pow (d : ℕ) {z : ℝ}
    (hz : |z| < secondUpperGoldenMean⁻¹) :
    HasSum (fun m : ℕ ↦ (Nat.secondUpperFib (m + d) : ℝ) * z ^ m)
      (((Nat.secondUpperFib d : ℝ) +
          ((Nat.secondUpperFib (d + 1) : ℝ) - 2 * (Nat.secondUpperFib d : ℝ)) * z +
          ((Nat.secondUpperFib (d + 2) : ℝ) - 2 * (Nat.secondUpperFib (d + 1) : ℝ) +
            (Nat.secondUpperFib d : ℝ)) * z ^ 2) /
        (1 - 2 * z + z ^ 2 - z ^ 3)) := by
  let g : ℕ → ℝ := fun m ↦ (Nat.secondUpperFib (m + d) : ℝ) * z ^ m
  set S : ℝ := ∑' m, g m
  have hS : HasSum g S := (summable_secondUpperFib_mul_pow d hz).hasSum
  have h1 := (hasSum_nat_add_iff' 1).mpr hS
  have h2 := (hasSum_nat_add_iff' 2).mpr hS
  have h3 := (hasSum_nat_add_iff' 3).mpr hS
  have hcomb := ((h3.sub (h2.mul_left (2 * z))).add (h1.mul_left (z ^ 2))).sub (hS.mul_left (z ^ 3))
  have hzero : (fun m ↦ g (m + 3) - (2 * z) * g (m + 2) + z ^ 2 * g (m + 1) - z ^ 3 * g m) =
      fun _ ↦ (0 : ℝ) := by
    funext m
    have hrec := Nat.secondUpperFib_add_three_real (m + d)
    have h1d : m + 1 + d = m + d + 1 := by omega
    have h2d : m + 2 + d = m + d + 2 := by omega
    have h3d : m + 3 + d = m + d + 3 := by omega
    dsimp only [g]; rw [h1d, h2d, h3d, hrec]; ring
  rw [hzero] at hcomb
  have heq := hcomb.unique hasSum_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g, pow_zero, mul_one,
    pow_one] at heq
  have hden : 0 < 1 - 2 * z + z ^ 2 - z ^ 3 :=
    secondUpperGoldenMean_cubic_poly_pos ((le_abs_self z).trans_lt hz)
  have hS_eq : S = ((Nat.secondUpperFib d : ℝ) +
        ((Nat.secondUpperFib (d + 1) : ℝ) - 2 * (Nat.secondUpperFib d : ℝ)) * z +
        ((Nat.secondUpperFib (d + 2) : ℝ) - 2 * (Nat.secondUpperFib (d + 1) : ℝ) +
          (Nat.secondUpperFib d : ℝ)) * z ^ 2) /
      (1 - 2 * z + z ^ 2 - z ^ 3) := by
    rw [eq_div_iff hden.ne', add_comm 1 d, add_comm 2 d] at *
    linarith
  rwa [← hS_eq]

/-- Ordinary generating function of `m ↦ Nat.secondUpperFib (m + 2)` on `|z| < ψ⁻¹`:
`∑' m, a_{m + 2} z^m = (1 - z + z^2) / (1 - 2 z + z^2 - z^3)`. -/
theorem hasSum_secondUpperFib_add_two_mul_pow {z : ℝ} (hz : |z| < secondUpperGoldenMean⁻¹) :
    HasSum (fun m : ℕ ↦ (Nat.secondUpperFib (m + 2) : ℝ) * z ^ m)
      ((1 - z + z ^ 2) / (1 - 2 * z + z ^ 2 - z ^ 3)) := by
  convert hasSum_secondUpperFib_shift_mul_pow 2 hz using 1
  norm_num [Nat.secondUpperFib_two, Nat.secondUpperFib_three, Nat.secondUpperFib_four]
  ring

/-- `tsum` form of the shifted generating function `∑' m, a_{m + 2} z^m` on `|z| < ψ⁻¹`. -/
theorem tsum_secondUpperFib_add_two_mul_pow {z : ℝ} (hz : |z| < secondUpperGoldenMean⁻¹) :
    ∑' m : ℕ, (Nat.secondUpperFib (m + 2) : ℝ) * z ^ m =
      (1 - z + z ^ 2) / (1 - 2 * z + z ^ 2 - z ^ 3) :=
  (hasSum_secondUpperFib_add_two_mul_pow hz).tsum_eq

/-- Ordinary generating function of `Nat.secondUpperFib` on `|z| < ψ⁻¹`:
`∑' m, a_m z^m = z (1 - z) / (1 - 2 z + z^2 - z^3)`. -/
theorem hasSum_secondUpperFib_mul_pow {z : ℝ} (hz : |z| < secondUpperGoldenMean⁻¹) :
    HasSum (fun m : ℕ ↦ (Nat.secondUpperFib m : ℝ) * z ^ m)
      (z * (1 - z) / (1 - 2 * z + z ^ 2 - z ^ 3)) := by
  have h := hasSum_secondUpperFib_shift_mul_pow 0 hz
  simp only [add_zero, zero_add, Nat.secondUpperFib_zero, Nat.secondUpperFib_one,
    Nat.secondUpperFib_two] at h
  convert h using 1
  norm_num; ring

/-- `tsum` form of the generating function `∑' m, a_m z^m` on `|z| < ψ⁻¹`. -/
theorem tsum_secondUpperFib_mul_pow {z : ℝ} (hz : |z| < secondUpperGoldenMean⁻¹) :
    ∑' m : ℕ, (Nat.secondUpperFib m : ℝ) * z ^ m =
      z * (1 - z) / (1 - 2 * z + z ^ 2 - z ^ 3) :=
  (hasSum_secondUpperFib_mul_pow hz).tsum_eq

/-- Equivalence between the cubic and quartic rational forms of the shifted `secondUpperFib`
generating function on `|z| < ψ⁻¹`. -/
theorem secondUpperFib_gf_eq_quartic {z : ℝ} (hz : |z| < secondUpperGoldenMean⁻¹) :
    (1 - z + z ^ 2) / (1 - 2 * z + z ^ 2 - z ^ 3) =
      (1 + z ^ 3) / (1 - z - z ^ 2 - z ^ 4) := by
  have hz_lt : z < secondUpperGoldenMean⁻¹ := (le_abs_self z).trans_lt hz
  have hz_gt : -1 < z := by linarith [neg_lt_of_abs_lt hz, inv_secondUpperGoldenMean_lt_one]
  have h3 := secondUpperGoldenMean_cubic_poly_pos hz_lt
  have h4 := secondUpperGoldenMean_quartic_poly_pos hz_gt hz_lt
  rw [div_eq_div_iff h3.ne' h4.ne']
  ring

private lemma fib_le_goldenRatio_pow : ∀ k : ℕ, (Nat.fib k : ℝ) ≤ goldenRatio ^ k
  | 0 => by simp
  | 1 => by simpa using one_lt_goldenRatio.le
  | k + 2 => by
    rw [Nat.fib_add_two, Nat.cast_add]
    have h0 := fib_le_goldenRatio_pow k
    have h1 := fib_le_goldenRatio_pow (k + 1)
    have hpow : goldenRatio ^ (k + 2) = goldenRatio ^ k + goldenRatio ^ (k + 1) := by
      calc goldenRatio ^ (k + 2) = goldenRatio ^ k * goldenRatio ^ 2 := by rw [pow_add]
        _ = goldenRatio ^ k * (goldenRatio + 1) := by rw [goldenRatio_sq]
        _ = goldenRatio ^ k + goldenRatio ^ (k + 1) := by rw [pow_succ]; ring
    linarith

private lemma fib_denom_pos {z : ℝ} (hz : |z| < goldenRatio⁻¹) : 0 < 1 - z - z ^ 2 := by
  have hfac : 1 - z - z ^ 2 = (1 - goldenRatio * z) * (1 - goldenConj * z) := by
    linear_combination z * goldenRatio_add_goldenConj - z ^ 2 * goldenRatio_mul_goldenConj
  rw [hfac]
  have h1 : 0 < 1 - goldenRatio * z := by
    have hle := mul_le_mul_of_nonneg_left (le_abs_self z) goldenRatio_pos.le
    have hlt : goldenRatio * |z| < 1 := by
      calc goldenRatio * |z| < goldenRatio * goldenRatio⁻¹ :=
            mul_lt_mul_of_pos_left hz goldenRatio_pos
        _ = 1 := mul_inv_cancel₀ goldenRatio_ne_zero
    linarith
  have h2 : 0 < 1 - goldenConj * z := by
    have habs_c : |goldenConj| < 1 := by
      rw [abs_of_neg goldenConj_neg]; linarith [neg_one_lt_goldenConj]
    have habs_z : |z| < 1 := hz.trans (inv_lt_one_of_one_lt₀ one_lt_goldenRatio)
    have hle : goldenConj * z ≤ |goldenConj| * |z| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg goldenConj, abs_nonneg z]
  exact mul_pos h1 h2

/-- Absolute summability of shifted Fibonacci power series for `|z| < Real.goldenRatio⁻¹`. -/
theorem summable_fib_mul_pow (d : ℕ) {z : ℝ} (hz : |z| < goldenRatio⁻¹) :
    Summable (fun m : ℕ ↦ (Nat.fib (m + d) : ℝ) * z ^ m) := by
  have hlt : goldenRatio * |z| < 1 := by
    calc goldenRatio * |z| < goldenRatio * goldenRatio⁻¹ :=
          mul_lt_mul_of_pos_left hz goldenRatio_pos
      _ = 1 := mul_inv_cancel₀ goldenRatio_ne_zero
  have hgeom : Summable (fun m : ℕ ↦ goldenRatio ^ d * (goldenRatio * |z|) ^ m) :=
    (summable_geometric_of_lt_one (mul_nonneg goldenRatio_pos.le (abs_nonneg z)) hlt).mul_left _
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_pow]
  calc (Nat.fib (m + d) : ℝ) * |z| ^ m
      ≤ goldenRatio ^ (m + d) * |z| ^ m := by gcongr; exact fib_le_goldenRatio_pow (m + d)
    _ = goldenRatio ^ d * (goldenRatio ^ m * |z| ^ m) := by rw [pow_add]; ring

private lemma hasSum_fib_shift_mul_pow (d : ℕ) {z : ℝ} (hz : |z| < goldenRatio⁻¹) :
    HasSum (fun m : ℕ ↦ (Nat.fib (m + d) : ℝ) * z ^ m)
      (((Nat.fib d : ℝ) + ((Nat.fib (d + 1) : ℝ) - (Nat.fib d : ℝ)) * z) /
        (1 - z - z ^ 2)) := by
  let g : ℕ → ℝ := fun m ↦ (Nat.fib (m + d) : ℝ) * z ^ m
  set S : ℝ := ∑' m, g m
  have hS : HasSum g S := (summable_fib_mul_pow d hz).hasSum
  have h1 := (hasSum_nat_add_iff' 1).mpr hS
  have h2 := (hasSum_nat_add_iff' 2).mpr hS
  have hcomb := (h2.sub (h1.mul_left z)).sub (hS.mul_left (z ^ 2))
  have hzero : (fun m ↦ g (m + 2) - z * g (m + 1) - z ^ 2 * g m) = fun _ ↦ (0 : ℝ) := by
    funext m
    have hrec : (Nat.fib (m + d + 2) : ℝ) =
        (Nat.fib (m + d) : ℝ) + (Nat.fib (m + d + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m + d)
    have h1d : m + 1 + d = m + d + 1 := by omega
    have h2d : m + 2 + d = m + d + 2 := by omega
    dsimp only [g]; rw [h1d, h2d, hrec]; ring
  rw [hzero] at hcomb
  have heq := hcomb.unique hasSum_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g, pow_zero, mul_one,
    pow_one] at heq
  have hden := fib_denom_pos hz
  have hS_eq : S = ((Nat.fib d : ℝ) + ((Nat.fib (d + 1) : ℝ) - (Nat.fib d : ℝ)) * z) /
      (1 - z - z ^ 2) := by
    rw [eq_div_iff hden.ne', add_comm 1 d] at *
    linarith
  rwa [← hS_eq]

/-- Ordinary generating function of `Nat.fib` on `|z| < Real.goldenRatio⁻¹`:
`∑' m, F_m z^m = z / (1 - z - z^2)`. -/
theorem hasSum_fib_mul_pow {z : ℝ} (hz : |z| < goldenRatio⁻¹) :
    HasSum (fun m : ℕ ↦ (Nat.fib m : ℝ) * z ^ m) (z / (1 - z - z ^ 2)) := by
  have h := hasSum_fib_shift_mul_pow 0 hz
  simp only [add_zero, zero_add, Nat.fib_zero, Nat.fib_one] at h
  convert h using 1; norm_num

/-- Ordinary generating function of `m ↦ Nat.fib (m + 2)` on `|z| < Real.goldenRatio⁻¹`:
`∑' m, F_{m + 2} z^m = (1 + z) / (1 - z - z^2)`. -/
theorem hasSum_fib_add_two_mul_pow {z : ℝ} (hz : |z| < goldenRatio⁻¹) :
    HasSum (fun m : ℕ ↦ (Nat.fib (m + 2) : ℝ) * z ^ m) ((1 + z) / (1 - z - z ^ 2)) := by
  convert hasSum_fib_shift_mul_pow 2 hz using 1
  have hf3 : Nat.fib 3 = 2 := rfl
  simp only [Nat.fib_two, hf3]; norm_num

/-- `tsum` form of the Fibonacci generating function `∑' m, F_m z^m` on
`|z| < Real.goldenRatio⁻¹`. -/
theorem tsum_fib_mul_pow {z : ℝ} (hz : |z| < goldenRatio⁻¹) :
    ∑' m : ℕ, (Nat.fib m : ℝ) * z ^ m = z / (1 - z - z ^ 2) :=
  (hasSum_fib_mul_pow hz).tsum_eq

/-- `tsum` form of the shifted Fibonacci generating function `∑' m, F_{m + 2} z^m` on
`|z| < Real.goldenRatio⁻¹`. -/
theorem tsum_fib_add_two_mul_pow {z : ℝ} (hz : |z| < goldenRatio⁻¹) :
    ∑' m : ℕ, (Nat.fib (m + 2) : ℝ) * z ^ m = (1 + z) / (1 - z - z ^ 2) :=
  (hasSum_fib_add_two_mul_pow hz).tsum_eq

end Real
