module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Magnus Integral Exponentials, Non-Autonomous Symmetric Splitting, and Richardson Extrapolation

Develops Banach-algebra and Hilbert-space theory for first-order Magnus integral exponentials,
second-order Baker–Campbell–Hausdorff remainders and commutator obstructions, non-autonomous
symmetric three-exponential integral splitting, backward-time Hilbert adjoint duality for left Dyson
propagators, and three-level `(h, h / 2, h / 4)` Richardson extrapolation:

1. **Quadratic exponential truncation** (`NormedSpace.expQuadTrunc`, cubic tail & Lipschitz).
2. **Second-order BCH remainder & Lie–Trotter obstruction** (`NormedSpace.bchSecondOrderBound`).
3. **Non-autonomous symmetric integral splitting** (`NumericalAnalysis.leftHalfIntegral`, etc.).
4. **First-order Magnus accuracy, planar counterexample, and Dyson Hilbert adjoint**.
5. **Three-level `(h, h / 2, h / 4)` Richardson extrapolation** (`richardsonExtrapolate23`).

## Main declarations

- `NormedSpace.expQuadTrunc`, `NormedSpace.norm_exp_sub_expQuadTrunc_le`,
  `NormedSpace.norm_exp_sub_one_add_le`, `NormedSpace.norm_exp_le_max_one_mul_exp`,
  `NormedSpace.norm_exp_sub_exp_le`, `NormedSpace.bchSecondOrderBound`,
  `NormedSpace.norm_exp_mul_exp_sub_exp_bch_le`,
  `NormedSpace.tendsto_inv_sq_smul_exp_mul_exp_sub_exp_add`,
  `NormedSpace.not_exists_norm_exp_mul_exp_sub_exp_add_le_cube`,
  `Matrix.not_exists_norm_exp_mul_exp_sub_exp_add_fin_two`.
- `NumericalAnalysis.leftHalfIntegral`, `NumericalAnalysis.rightHalfIntegral`,
  `NumericalAnalysis.stepIntegral`, `NumericalAnalysis.norm_integral_sub_taylor_le`,
  `NumericalAnalysis.norm_rightHalfIntegral_sub_leftHalfIntegral_sub_deriv_le`,
  `NumericalAnalysis.norm_rightHalfIntegral_sub_leftHalfIntegral_sub_secondDeriv_le`,
  `NumericalAnalysis.exists_norm_exp_symmetric_integral_splitting_sub_le`.
- `NumericalAnalysis.exists_norm_dysonSeriesLeft_sub_exp_integral_le`,
  `NumericalAnalysis.exists_norm_dysonSeriesLeft_apply_sub_exp_integral_le`,
  `NumericalAnalysis.exists_norm_symmetric_integral_splitting_sub_dysonSeriesLeft_le`,
  `Matrix.dysonSeriesLeft_magnusWitnessGen_pi_ne_exp_integral`,
  `NumericalAnalysis.hasDerivAt_inner_adjoint_time_reversed_eq_zero`,
  `NumericalAnalysis.inner_adjoint_time_reversed_eq`, `NumericalAnalysis.adjoint_dysonSeriesLeft`.
- `NumericalAnalysis.richardsonExtrapolate23`,
  `NumericalAnalysis.richardsonExtrapolate23_quad_cubic`,
  `NumericalAnalysis.norm_richardsonExtrapolate23_sub_le`,
  `NumericalAnalysis.richardsonExtrapolate23_quartic`,
  `NumericalAnalysis.exists_richardsonExtrapolate23_quartic_ne_zero`.
-/

@[expose] public section
noncomputable section

open Filter Set intervalIntegral
open scoped ContDiff InnerProductSpace Interval Matrix Matrix.Norms.Operator Nat Topology

private lemma norm_add3_le {G : Type*} [SeminormedAddCommGroup G] (a b c : G) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
private lemma norm_add4_le {G : Type*} [SeminormedAddCommGroup G] (a b c d : G) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans (add_le_add (norm_add3_le a b c) le_rfl)
private lemma norm_commutator_le {R : Type*} [SeminormedRing R] (x y : R) :
    ‖x * y - y * x‖ ≤ 2 * (‖x‖ * ‖y‖) := by
  linarith [norm_sub_le (x * y) (y * x), norm_mul_le x y, norm_mul_le y x, mul_comm ‖x‖ ‖y‖]
private lemma norm_mul3_sub_mul3_le {R : Type*} [SeminormedRing R] (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    ‖a₁ * a₂ * a₃ - b₁ * b₂ * b₃‖ ≤
      ‖a₁ - b₁‖ * ‖a₂‖ * ‖a₃‖ + ‖b₁‖ * ‖a₂ - b₂‖ * ‖a₃‖ + ‖b₁‖ * ‖b₂‖ * ‖a₃ - b₃‖ := by
  have h3 {x y z : R} : ‖x * y * z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  rw [show a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
    (a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃) by noncomm_ring]
  exact (norm_add3_le _ _ _).trans (add_le_add (add_le_add h3 h3) h3)
private lemma factorial_mul_le_factorial_add (m : ℕ) : ∀ k : ℕ, m ! * k ! ≤ (k + m)!
  | 0 => by simp
  | k + 1 => by
    rw [Nat.factorial_succ, Nat.add_right_comm, Nat.factorial_succ]
    exact (by ring : m ! * ((k + 1) * k !) = (k + 1) * (m ! * k !)).le.trans
      (Nat.mul_le_mul (by omega) (factorial_mul_le_factorial_add m k))
private lemma mem_uIcc_of_mem_uIcc_left {a b s u : ℝ} (hs : s ∈ uIcc a b) (hu : u ∈ uIcc a s) :
    u ∈ uIcc a b := by
  rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases mem_uIcc.mp hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
  · exact mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  · exact mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  · exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
  · exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)

/-! ## 1. Quadratic Exponential Truncation and Sharp Cubic Remainder -/

namespace NormedSpace
section QuadTruncAlgebra
variable {A : Type*} [Semiring A] [Module ℝ A]
/-- Quadratic Taylor truncation `1 + X + (1 / 2 : ℝ) • X ^ 2` of the Banach-algebra exponential. -/
def expQuadTrunc (X : A) : A := 1 + X + (1 / 2 : ℝ) • X ^ 2
/-- Definitional unfolding of `NormedSpace.expQuadTrunc`. -/
lemma expQuadTrunc_def (X : A) : expQuadTrunc X = 1 + X + (1 / 2 : ℝ) • X ^ 2 := rfl
@[simp, grind =] theorem expQuadTrunc_zero : expQuadTrunc (0 : A) = 1 := by simp [expQuadTrunc]
end QuadTruncAlgebra

section QuadTruncTopRing
variable {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
/-- Third partial sum of `NormedSpace.expSeries ℝ A` equals `NormedSpace.expQuadTrunc`. -/
theorem expSeries_partialSum_three_eq_expQuadTrunc (X : A) :
    (expSeries ℝ A).partialSum 3 X = expQuadTrunc X := by
  rw [expSeries_partialSum_three, expQuadTrunc_def, one_div]
end QuadTruncTopRing

section QuadTruncNormedHelpers
variable {A : Type*} [NormedRing A]
private lemma norm_pow_add_le_pow_mul_pow {m : ℕ} (hm : 0 < m) (X : A) :
    ∀ k : ℕ, ‖X ^ (k + m)‖ ≤ ‖X‖ ^ m * ‖X‖ ^ k
  | 0 => by simpa only [zero_add, pow_zero, mul_one] using norm_pow_le' X hm
  | k + 1 => by
    rw [Nat.add_comm, pow_add]
    exact (norm_mul_le (X ^ m) (X ^ (k + 1))).trans
      (mul_le_mul (norm_pow_le' X hm) (norm_pow_le' X k.succ_pos) (norm_nonneg _) (by positivity))
private lemma norm_pow_succ_sub_pow_succ_le {U V : A} {R : ℝ} (hU : ‖U‖ ≤ R) (hV : ‖V‖ ≤ R) :
    ∀ k : ℕ, ‖U ^ (k + 1) - V ^ (k + 1)‖ ≤ (k + 1 : ℝ) * R ^ k * ‖U - V‖
  | 0 => by simp
  | k + 1 => by
    have hR : 0 ≤ R := (norm_nonneg U).trans hU
    have hVk : ‖V ^ (k + 1)‖ ≤ R ^ (k + 1) :=
      (norm_pow_le' V k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg V) hV (k + 1))
    have h1 := (norm_mul_le U (U ^ (k + 1) - V ^ (k + 1))).trans
      (mul_le_mul hU (norm_pow_succ_sub_pow_succ_le hU hV k) (norm_nonneg _) hR)
    have h2 := (norm_mul_le (U - V) (V ^ (k + 1))).trans
      (mul_le_mul_of_nonneg_left hVk (norm_nonneg _))
    rw [show U ^ (k + 2) - V ^ (k + 2) = U * (U ^ (k + 1) - V ^ (k + 1)) + (U - V) * V ^ (k + 1) by
      simp only [pow_succ']; noncomm_ring]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))
end QuadTruncNormedHelpers

section QuadTruncNormed
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
/-- Triangle-inequality bound on `NormedSpace.expQuadTrunc` requiring no `[NormOneClass A]`. -/
theorem norm_expQuadTrunc_le (X : A) :
    ‖expQuadTrunc X‖ ≤ ‖(1 : A)‖ + ‖X‖ + (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
  rw [expQuadTrunc_def]
  have hsq : ‖(1 / 2 : ℝ) • X ^ 2‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' X two_pos) (by positivity)
  exact (norm_add_le (1 + X) _).trans (add_le_add (norm_add_le 1 X) hsq)
/-- Norm bound `‖exp X‖ ≤ max ‖(1 : A)‖ 1 * Real.exp ‖X‖` without `[NormOneClass A]`. -/
theorem norm_exp_le_max_one_mul_exp (X : A) :
    ‖exp X‖ ≤ max ‖(1 : A)‖ 1 * Real.exp ‖X‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  refine TauCeti.norm_exp_le_mul_exp_of_norm_pow_le fun n ↦ ?_
  rcases n with _ | m
  · simpa only [pow_zero, mul_one] using le_max_left ‖(1 : A)‖ 1
  · exact (norm_pow_le' X m.succ_pos).trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right ‖(1 : A)‖ 1) (by positivity)))

variable [CompleteSpace A]
private lemma norm_exp_sub_range_sum_le {m : ℕ} (hm : 0 < m) (X : A) :
    ‖exp X - ∑ i ∈ Finset.range m, (i !⁻¹ : ℝ) • X ^ i‖ ≤
      (m ! : ℝ)⁻¹ * ‖X‖ ^ m * Real.exp ‖X‖ := by
  have hshift := (hasSum_nat_add_iff' m).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) X)
  have hreal : HasSum (fun k : ℕ ↦ (m ! : ℝ)⁻¹ * ‖X‖ ^ m * ((k !⁻¹ : ℝ) * ‖X‖ ^ k))
      ((m ! : ℝ)⁻¹ * ‖X‖ ^ m * Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using
      (exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).mul_left ((m ! : ℝ)⁻¹ * ‖X‖ ^ m)
  rw [← hshift.tsum_eq]; refine tsum_of_norm_bounded hreal fun k ↦ ?_
  have hm0 : (0 : ℝ) < m ! := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hk0 : (0 : ℝ) < k ! := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac : ((k + m)! : ℝ)⁻¹ ≤ (m ! : ℝ)⁻¹ * (k ! : ℝ)⁻¹ :=
    mul_inv (m ! : ℝ) (k ! : ℝ) ▸
      inv_anti₀ (by positivity) (by exact_mod_cast factorial_mul_le_factorial_add m k)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul hfac (norm_pow_add_le_pow_mul_pow hm X k) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- **Sharp cubic remainder bound for the quadratic exponential truncation.** -/
theorem norm_exp_sub_expQuadTrunc_le (X : A) :
    ‖exp X - expQuadTrunc X‖ ≤ (1 / 6 : ℝ) * ‖X‖ ^ 3 * Real.exp ‖X‖ := by
  have h := norm_exp_sub_range_sum_le (by decide : 0 < 3) X
  rw [show (∑ i ∈ Finset.range 3, (i !⁻¹ : ℝ) • X ^ i) = expQuadTrunc X by
    simp [Finset.sum_range_succ, Nat.factorial, expQuadTrunc_def, one_div] ] at h
  exact h.trans_eq (by norm_num [Nat.factorial])
/-- Sharp quadratic remainder bound `‖exp X - (1 + X)‖ ≤ (1 / 2) * ‖X‖ ^ 2 * Real.exp ‖X‖`. -/
theorem norm_exp_sub_one_add_le (X : A) :
    ‖exp X - (1 + X)‖ ≤ (1 / 2 : ℝ) * ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have h := norm_exp_sub_range_sum_le two_pos X
  rw [show (∑ i ∈ Finset.range 2, (i !⁻¹ : ℝ) • X ^ i) = 1 + X by
    simp [Finset.sum_range_succ, Nat.factorial] ] at h
  exact h.trans_eq (by norm_num [Nat.factorial])

/-- **Noncommutative Lipschitz bound for the Banach-algebra exponential:**
`‖exp U - exp V‖ ≤ ‖U - V‖ * Real.exp (max ‖U‖ ‖V‖)`. -/
theorem norm_exp_sub_exp_le (U V : A) :
    ‖exp U - exp V‖ ≤ ‖U - V‖ * Real.exp (max ‖U‖ ‖V‖) := by
  set R : ℝ := max ‖U‖ ‖V‖
  have hsub : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (U ^ n - V ^ n)) (exp U - exp V) := by
    simpa only [smul_sub] using
      (exp_series_hasSum_exp' (𝕂 := ℝ) U).sub (exp_series_hasSum_exp' (𝕂 := ℝ) V)
  have hshift := (hasSum_nat_add_iff' 1).mpr hsub
  simp only [Finset.sum_range_one, pow_zero, sub_self, smul_zero, sub_zero] at hshift
  have hreal : HasSum (fun k : ℕ ↦ ‖U - V‖ * ((k !⁻¹ : ℝ) * R ^ k)) (‖U - V‖ * Real.exp R) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using (exp_series_hasSum_exp' (𝕂 := ℝ) R).mul_left ‖U - V‖
  rw [← hshift.tsum_eq]
  refine tsum_of_norm_bounded hreal fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpow : ‖U ^ (k + 1) - V ^ (k + 1)‖ ≤ (k + 1 : ℝ) * R ^ k * ‖U - V‖ :=
    norm_pow_succ_sub_pow_succ_le (le_max_left ‖U‖ ‖V‖) (le_max_right ‖U‖ ‖V‖) k
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq
    (by rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]; push_cast; field_simp [hk1])
end QuadTruncNormed

/-! ## 2. Second-Order Baker–Campbell–Hausdorff Remainder and Noncommuting Obstruction -/

section BCHSecondOrder
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Explicit closed-form local third-order Baker–Campbell–Hausdorff remainder constant on `|h| ≤ h₀`
in any real Banach algebra `A`. -/
def bchSecondOrderBound (X Y : A) (h₀ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ‖X‖ ^ 3 * Real.exp (h₀ * ‖X‖) * (max ‖(1 : A)‖ 1 * Real.exp (h₀ * ‖Y‖)) +
    (‖(1 : A)‖ + h₀ * ‖X‖ + (1 / 2 : ℝ) * h₀ ^ 2 * ‖X‖ ^ 2) *
      ((1 / 6 : ℝ) * ‖Y‖ ^ 3 * Real.exp (h₀ * ‖Y‖)) +
    ‖(1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2) -
      (1 / 4 : ℝ) • ((X + Y) * (X * Y - Y * X) + (X * Y - Y * X) * (X + Y))‖ +
    h₀ * ‖(1 / 4 : ℝ) • (X ^ 2 * Y ^ 2) - (1 / 8 : ℝ) • (X * Y - Y * X) ^ 2‖ +
    (1 / 6 : ℝ) * (‖X + Y‖ + (h₀ / 2) * ‖X * Y - Y * X‖) ^ 3 *
      Real.exp (h₀ * (‖X + Y‖ + (h₀ / 2) * ‖X * Y - Y * X‖))

/-- Definitional unfolding of `NormedSpace.bchSecondOrderBound`. -/
lemma bchSecondOrderBound_def (X Y : A) (h₀ : ℝ) :
    bchSecondOrderBound X Y h₀ =
      (1 / 6 : ℝ) * ‖X‖ ^ 3 * Real.exp (h₀ * ‖X‖) * (max ‖(1 : A)‖ 1 * Real.exp (h₀ * ‖Y‖)) +
        (‖(1 : A)‖ + h₀ * ‖X‖ + (1 / 2 : ℝ) * h₀ ^ 2 * ‖X‖ ^ 2) *
          ((1 / 6 : ℝ) * ‖Y‖ ^ 3 * Real.exp (h₀ * ‖Y‖)) +
        ‖(1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2) -
          (1 / 4 : ℝ) • ((X + Y) * (X * Y - Y * X) + (X * Y - Y * X) * (X + Y))‖ +
        h₀ * ‖(1 / 4 : ℝ) • (X ^ 2 * Y ^ 2) - (1 / 8 : ℝ) • (X * Y - Y * X) ^ 2‖ +
        (1 / 6 : ℝ) * (‖X + Y‖ + (h₀ / 2) * ‖X * Y - Y * X‖) ^ 3 *
          Real.exp (h₀ * (‖X + Y‖ + (h₀ / 2) * ‖X * Y - Y * X‖)) := rfl

/-- Nonnegativity of `NormedSpace.bchSecondOrderBound X Y h₀` when `0 ≤ h₀`. -/
theorem bchSecondOrderBound_nonneg (X Y : A) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    0 ≤ bchSecondOrderBound X Y h₀ := by rw [bchSecondOrderBound_def]; positivity

private lemma expQuadTrunc_mul_sub_expQuadTrunc_bch (X Y : A) (h : ℝ) :
    expQuadTrunc (h • X) * expQuadTrunc (h • Y) -
        expQuadTrunc (h • (X + Y) + (h ^ 2 / 2 : ℝ) • (X * Y - Y * X)) =
      h ^ 3 • ((1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2) -
        (1 / 4 : ℝ) • ((X + Y) * (X * Y - Y * X) + (X * Y - Y * X) * (X + Y))) +
        h ^ 4 • ((1 / 4 : ℝ) • (X ^ 2 * Y ^ 2) - (1 / 8 : ℝ) • (X * Y - Y * X) ^ 2) := by
  simp only [expQuadTrunc_def, sq, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
    smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]; module

private lemma expQuadTrunc_mul_sub_expQuadTrunc_add (X Y : A) (h : ℝ) :
    expQuadTrunc (h • X) * expQuadTrunc (h • Y) - expQuadTrunc (h • (X + Y)) -
        (h ^ 2 / 2 : ℝ) • (X * Y - Y * X) =
      h ^ 3 • ((1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2)) +
        h ^ 4 • ((1 / 4 : ℝ) • (X ^ 2 * Y ^ 2)) := by
  simp only [expQuadTrunc_def, sq, mul_add, add_mul, one_mul, mul_one, smul_add, smul_sub,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]; module

variable [CompleteSpace A]

private lemma norm_exp_smul_sub_quadTrunc_le (W : A) {h₀ h : ℝ} (hh : |h| ≤ h₀) :
    ‖exp (h • W) - expQuadTrunc (h • W)‖ ≤
      (1 / 6 : ℝ) * ‖W‖ ^ 3 * Real.exp (h₀ * ‖W‖) * |h| ^ 3 := by
  refine (norm_exp_sub_expQuadTrunc_le (h • W)).trans ?_
  have hhW : |h| * ‖W‖ ≤ h₀ * ‖W‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg W)
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhW) (by positivity)).trans_eq (by ring)

private lemma norm_exp_mul_exp_sub_quadTrunc_mul_le (X Y : A) {h₀ h : ℝ} (hh : |h| ≤ h₀) :
    ‖exp (h • X) * exp (h • Y) - expQuadTrunc (h • X) * expQuadTrunc (h • Y)‖ ≤
      ((1 / 6 : ℝ) * ‖X‖ ^ 3 * Real.exp (h₀ * ‖X‖) * (max ‖(1 : A)‖ 1 * Real.exp (h₀ * ‖Y‖)) +
        (‖(1 : A)‖ + h₀ * ‖X‖ + (1 / 2 : ℝ) * h₀ ^ 2 * ‖X‖ ^ 2) *
          ((1 / 6 : ℝ) * ‖Y‖ ^ 3 * Real.exp (h₀ * ‖Y‖))) * |h| ^ 3 := by
  have hh₀ : 0 ≤ h₀ := (abs_nonneg h).trans hh
  have hhX : ‖h • X‖ ≤ h₀ * ‖X‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hh (norm_nonneg X)
  have hhY : ‖h • Y‖ ≤ h₀ * ‖Y‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hh (norm_nonneg Y)
  have heY : ‖exp (h • Y)‖ ≤ max ‖(1 : A)‖ 1 * Real.exp (h₀ * ‖Y‖) :=
    (norm_exp_le_max_one_mul_exp (h • Y)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhY) (by positivity))
  have hqX : ‖expQuadTrunc (h • X)‖ ≤ ‖(1 : A)‖ + h₀ * ‖X‖ + (1 / 2 : ℝ) * h₀ ^ 2 * ‖X‖ ^ 2 := by
    have hsq : ‖h • X‖ ^ 2 ≤ h₀ ^ 2 * ‖X‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hhX 2
    exact (norm_expQuadTrunc_le (h • X)).trans (by linarith)
  have ht1 := (norm_mul_le (exp (h • X) - expQuadTrunc (h • X)) (exp (h • Y))).trans
    (mul_le_mul (norm_exp_smul_sub_quadTrunc_le X hh) heY (norm_nonneg _) (by positivity))
  have ht2 := (norm_mul_le (expQuadTrunc (h • X)) (exp (h • Y) - expQuadTrunc (h • Y))).trans
    (mul_le_mul hqX (norm_exp_smul_sub_quadTrunc_le Y hh) (norm_nonneg _) (by positivity))
  rw [show exp (h • X) * exp (h • Y) - expQuadTrunc (h • X) * expQuadTrunc (h • Y) =
    (exp (h • X) - expQuadTrunc (h • X)) * exp (h • Y) +
      expQuadTrunc (h • X) * (exp (h • Y) - expQuadTrunc (h • Y)) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

/-- **Second-order Baker–Campbell–Hausdorff remainder bound** on `|h| ≤ h₀`. -/
theorem norm_exp_mul_exp_sub_exp_bch_le (X Y : A) {h₀ h : ℝ} (hh₀ : 0 ≤ h₀) (hh : |h| ≤ h₀) :
    ‖exp (h • X) * exp (h • Y) - exp (h • (X + Y) + (h ^ 2 / 2 : ℝ) • (X * Y - Y * X))‖ ≤
      bchSecondOrderBound X Y h₀ * |h| ^ 3 := by
  set Z : A := h • (X + Y) + (h ^ 2 / 2 : ℝ) • (X * Y - Y * X)
  set L_Z : ℝ := ‖X + Y‖ + (h₀ / 2) * ‖X * Y - Y * X‖
  have hZ_norm : ‖Z‖ ≤ L_Z * |h| := by
    have h1 : ‖h • (X + Y)‖ = |h| * ‖X + Y‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖(h ^ 2 / 2 : ℝ) • (X * Y - Y * X)‖ ≤ (h₀ / 2) * ‖X * Y - Y * X‖ * |h| := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← sq_abs]
      have hsq : |h| ^ 2 ≤ h₀ * |h| := sq |h| ▸ mul_le_mul_of_nonneg_right hh (abs_nonneg h)
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq zero_le_two)
        (norm_nonneg _)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add h1.le h2).trans_eq (by dsimp only [L_Z]; ring))
  have hZ_bdd : ‖Z‖ ≤ h₀ * L_Z :=
    hZ_norm.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (mul_comm _ _))
  have ht12 := norm_exp_mul_exp_sub_quadTrunc_mul_le X Y hh
  have ht3 : ‖expQuadTrunc (h • X) * expQuadTrunc (h • Y) - expQuadTrunc Z‖ ≤
      (‖(1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2) -
          (1 / 4 : ℝ) • ((X + Y) * (X * Y - Y * X) + (X * Y - Y * X) * (X + Y))‖ +
        h₀ * ‖(1 / 4 : ℝ) • (X ^ 2 * Y ^ 2) - (1 / 8 : ℝ) • (X * Y - Y * X) ^ 2‖) * |h| ^ 3 := by
    rw [expQuadTrunc_mul_sub_expQuadTrunc_bch]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_pow]
    have hh4 : |h| ^ 4 ≤ h₀ * |h| ^ 3 :=
      pow_succ' |h| 3 ▸ mul_le_mul_of_nonneg_right hh (by positivity)
    nlinarith [norm_nonneg ((1 / 4 : ℝ) • (X ^ 2 * Y ^ 2) - (1 / 8 : ℝ) • (X * Y - Y * X) ^ 2)]
  have ht4 : ‖expQuadTrunc Z - exp Z‖ ≤
      (1 / 6 : ℝ) * L_Z ^ 3 * Real.exp (h₀ * L_Z) * |h| ^ 3 := by
    rw [norm_sub_rev]
    have hZ3 : ‖Z‖ ^ 3 ≤ L_Z ^ 3 * |h| ^ 3 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg Z) hZ_norm 3
    exact (norm_exp_sub_expQuadTrunc_le Z).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hZ3 (by positivity)) (Real.exp_le_exp.mpr hZ_bdd)
      (by positivity) (by positivity)).trans_eq (by ring))
  rw [show exp (h • X) * exp (h • Y) - exp Z =
    (exp (h • X) * exp (h • Y) - expQuadTrunc (h • X) * expQuadTrunc (h • Y)) +
      (expQuadTrunc (h • X) * expQuadTrunc (h • Y) - expQuadTrunc Z) +
      (expQuadTrunc Z - exp Z) by abel, bchSecondOrderBound_def]
  refine (norm_add3_le _ _ _).trans ?_
  dsimp only [L_Z] at ht4; linarith

/-- Existential local `O(|h| ^ 3)` form of the second-order Baker–Campbell–Hausdorff remainder. -/
theorem exists_norm_exp_mul_exp_sub_exp_bch_le (X Y : A) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖exp (h • X) * exp (h • Y) - exp (h • (X + Y) + (h ^ 2 / 2 : ℝ) • (X * Y - Y * X))‖ ≤
        C * |h| ^ 3 :=
  ⟨bchSecondOrderBound X Y h₀, bchSecondOrderBound_nonneg X Y hh₀,
    fun _ hh ↦ norm_exp_mul_exp_sub_exp_bch_le X Y hh₀ hh⟩

/-- Quantitative local `O(|h| ^ 3)` expansion of the Lie–Trotter defect around `(h ^ 2 / 2)[X,Y]`.
-/
theorem exists_norm_exp_mul_exp_sub_exp_add_sub_comm_le (X Y : A) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖exp (h • X) * exp (h • Y) - exp (h • (X + Y)) - (h ^ 2 / 2 : ℝ) • (X * Y - Y * X)‖ ≤
        K * |h| ^ 3 := by
  set K : ℝ :=
    (1 / 6 : ℝ) * ‖X‖ ^ 3 * Real.exp (h₀ * ‖X‖) * (max ‖(1 : A)‖ 1 * Real.exp (h₀ * ‖Y‖)) +
      (‖(1 : A)‖ + h₀ * ‖X‖ + (1 / 2 : ℝ) * h₀ ^ 2 * ‖X‖ ^ 2) *
        ((1 / 6 : ℝ) * ‖Y‖ ^ 3 * Real.exp (h₀ * ‖Y‖)) +
      ‖(1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2)‖ + h₀ * ‖(1 / 4 : ℝ) • (X ^ 2 * Y ^ 2)‖ +
      (1 / 6 : ℝ) * ‖X + Y‖ ^ 3 * Real.exp (h₀ * ‖X + Y‖)
  refine ⟨K, by positivity, fun h hh ↦ ?_⟩
  have ht12 := norm_exp_mul_exp_sub_quadTrunc_mul_le X Y hh
  have ht3 : ‖expQuadTrunc (h • X) * expQuadTrunc (h • Y) - expQuadTrunc (h • (X + Y)) -
        (h ^ 2 / 2 : ℝ) • (X * Y - Y * X)‖ ≤
      (‖(1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2)‖ +
        h₀ * ‖(1 / 4 : ℝ) • (X ^ 2 * Y ^ 2)‖) * |h| ^ 3 := by
    rw [expQuadTrunc_mul_sub_expQuadTrunc_add]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖h ^ 3 • ((1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2))‖ =
        |h| ^ 3 * ‖(1 / 2 : ℝ) • (X ^ 2 * Y + X * Y ^ 2)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have h4 : ‖h ^ 4 • ((1 / 4 : ℝ) • (X ^ 2 * Y ^ 2))‖ ≤
        h₀ * ‖(1 / 4 : ℝ) • (X ^ 2 * Y ^ 2)‖ * |h| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      have hh4 : |h| ^ 4 ≤ h₀ * |h| ^ 3 :=
        pow_succ' |h| 3 ▸ mul_le_mul_of_nonneg_right hh (by positivity)
      nlinarith [norm_nonneg ((1 / 4 : ℝ) • (X ^ 2 * Y ^ 2))]
    linarith
  have ht4 : ‖expQuadTrunc (h • (X + Y)) - exp (h • (X + Y))‖ ≤
      (1 / 6 : ℝ) * ‖X + Y‖ ^ 3 * Real.exp (h₀ * ‖X + Y‖) * |h| ^ 3 := by
    rw [norm_sub_rev]; exact norm_exp_smul_sub_quadTrunc_le (X + Y) hh
  rw [show exp (h • X) * exp (h • Y) - exp (h • (X + Y)) - (h ^ 2 / 2 : ℝ) • (X * Y - Y * X) =
    (exp (h • X) * exp (h • Y) - expQuadTrunc (h • X) * expQuadTrunc (h • Y)) +
      (expQuadTrunc (h • X) * expQuadTrunc (h • Y) - expQuadTrunc (h • (X + Y)) -
        (h ^ 2 / 2 : ℝ) • (X * Y - Y * X)) +
      (expQuadTrunc (h • (X + Y)) - exp (h • (X + Y))) by abel]
  refine (norm_add3_le _ _ _).trans ?_
  dsimp only [K]; linarith

/-- **Exact second-order commutator limit of the Lie–Trotter product** along `𝓝[≠] 0`. -/
theorem tendsto_inv_sq_smul_exp_mul_exp_sub_exp_add (X Y : A) :
    Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹ • (exp (h • X) * exp (h • Y) - exp (h • (X + Y))))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) • (X * Y - Y * X))) := by
  obtain ⟨K, _, hK⟩ := exists_norm_exp_mul_exp_sub_exp_add_sub_comm_le X Y zero_le_one
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun h : ℝ ↦ K * |h|) := continuous_const.mul continuous_abs
  have hzero : Tendsto (fun h : ℝ ↦ K * |h|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  have hmem : {h : ℝ | |h| < 1} ∩ ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds
      (by norm_num))) self_mem_nhdsWithin
  filter_upwards [hmem] with h ⟨hh1, hh0⟩
  have hh0' : h ≠ 0 := by simpa using hh0
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh0'
  have hrew : (h ^ 2)⁻¹ • (exp (h • X) * exp (h • Y) - exp (h • (X + Y))) -
        (1 / 2 : ℝ) • (X * Y - Y * X) =
      (h ^ 2)⁻¹ • (exp (h • X) * exp (h • Y) - exp (h • (X + Y)) -
        (h ^ 2 / 2 : ℝ) • (X * Y - Y * X)) := by
    symm; rw [smul_sub, smul_smul, inv_mul_eq_div, div_right_comm, div_self hh2, one_div]
  have habs2 : |h| ^ 2 ≠ 0 := pow_ne_zero 2 (abs_ne_zero.mpr hh0')
  rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity), show (h ^ 2)⁻¹ = (|h| ^ 2)⁻¹ by
    rw [sq_abs] ]
  refine (mul_le_mul_of_nonneg_left (hK h hh1.le) (by positivity)).trans_eq ?_
  calc (|h| ^ 2)⁻¹ * (K * |h| ^ 3) = K * |h| * ((|h| ^ 2)⁻¹ * |h| ^ 2) := by ring
    _ = K * |h| := by rw [inv_mul_cancel₀ habs2, mul_one]

/-- **Noncommuting obstruction to `O(|h| ^ 3)` Lie–Trotter accuracy.** -/
theorem not_exists_norm_exp_mul_exp_sub_exp_add_le_cube {X Y : A} (hcomm : X * Y ≠ Y * X) :
    ¬ ∃ C : ℝ, ∃ δ > 0, ∀ h ∈ Ioo (-δ) δ,
        ‖exp (h • X) * exp (h • Y) - exp (h • (X + Y))‖ ≤ C * |h| ^ 3 := by
  rintro ⟨C, δ, hδ, hbound⟩
  have htend := (tendsto_inv_sq_smul_exp_mul_exp_sub_exp_add X Y).norm
  have hcont : Continuous (fun h : ℝ ↦ C * |h|) := continuous_const.mul continuous_abs
  have hzero : Tendsto (fun h : ℝ ↦ C * |h|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖(h ^ 2)⁻¹ • (exp (h • X) * exp (h • Y) - exp (h • (X + Y)))‖ ≤ C * |h| := by
    have hmem : Ioo (-δ) δ ∩ ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) hδ)) self_mem_nhdsWithin
    filter_upwards [hmem] with h ⟨hhδ, hh0⟩
    have habs2 : |h| ^ 2 ≠ 0 := pow_ne_zero 2 (abs_ne_zero.mpr (by simpa using hh0))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← sq_abs]
    exact (mul_le_mul_of_nonneg_left (hbound h hhδ) (by positivity)).trans_eq
      (by field_simp [habs2])
  have hle : ‖(1 / 2 : ℝ) • (X * Y - Y * X)‖ ≤ 0 := le_of_tendsto_of_tendsto htend hzero hev
  exact hcomm (sub_eq_zero.mp ((smul_eq_zero.mp (norm_le_zero_iff.mp hle)).resolve_left
    (by norm_num)))
end BCHSecondOrder
end NormedSpace

namespace Matrix

/-- Canonical planar skew-symmetric generator `J = [[0, -1], [1, 0]]` on `Fin 2`. -/
def symplecticJFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
/-- Definitional unfolding of `Matrix.symplecticJFinTwo`. -/
lemma symplecticJFinTwo_def : symplecticJFinTwo =
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := rfl
@[simp, grind =] lemma symplecticJFinTwo_apply (i j : Fin 2) :
    symplecticJFinTwo i j = if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := rfl
/-- Rank-one projection `E₀₀ = [[1, 0], [0, 0]]` onto the first coordinate of `Fin 2`. -/
def projZeroFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
/-- Definitional unfolding of `Matrix.projZeroFinTwo`. -/
lemma projZeroFinTwo_def :
    projZeroFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl
@[simp, grind =] lemma projZeroFinTwo_apply (i j : Fin 2) :
    projZeroFinTwo i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl
/-- Noncommutativity witness `J * E₀₀ ≠ E₀₀ * J` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem symplecticJFinTwo_mul_projZeroFinTwo_ne_comm :
    symplecticJFinTwo * projZeroFinTwo ≠ projZeroFinTwo * symplecticJFinTwo := by
  intro h; have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
  simp [Matrix.mul_apply] at h10
/-- Concrete `2 × 2` real matrix witness refuting any local `O(|h| ^ 3)` Lie–Trotter bound. -/
theorem not_exists_norm_exp_mul_exp_sub_exp_add_fin_two :
    ¬ ∃ C : ℝ, ∃ δ > 0, ∀ h ∈ Ioo (-δ) δ,
        ‖NormedSpace.exp (h • symplecticJFinTwo) * NormedSpace.exp (h • projZeroFinTwo) -
          NormedSpace.exp (h • (symplecticJFinTwo + projZeroFinTwo))‖ ≤ C * |h| ^ 3 :=
  NormedSpace.not_exists_norm_exp_mul_exp_sub_exp_add_le_cube
    symplecticJFinTwo_mul_projZeroFinTwo_ne_comm
end Matrix

/-! ## 3. Non-Autonomous Symmetric Integral Splitting in Banach Algebras -/

namespace NumericalAnalysis
section IntegralDefs
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- Left half-step generator integral `∫ s in t..(t + h / 2), A s`. -/
def leftHalfIntegral (A : ℝ → B) (t h : ℝ) : B := ∫ s in t..(t + h / 2), A s
/-- Definitional unfolding of `NumericalAnalysis.leftHalfIntegral`. -/
lemma leftHalfIntegral_def (A : ℝ → B) (t h : ℝ) :
    leftHalfIntegral A t h = ∫ s in t..(t + h / 2), A s := rfl
@[simp, grind =] theorem leftHalfIntegral_zero (A : ℝ → B) (t : ℝ) : leftHalfIntegral A t 0 = 0 :=
  by simp [leftHalfIntegral]
/-- Right half-step generator integral `∫ s in (t + h / 2)..(t + h), A s`. -/
def rightHalfIntegral (A : ℝ → B) (t h : ℝ) : B := ∫ s in (t + h / 2)..(t + h), A s
/-- Definitional unfolding of `NumericalAnalysis.rightHalfIntegral`. -/
lemma rightHalfIntegral_def (A : ℝ → B) (t h : ℝ) :
    rightHalfIntegral A t h = ∫ s in (t + h / 2)..(t + h), A s := rfl
@[simp, grind =] theorem rightHalfIntegral_zero (A : ℝ → B) (t : ℝ) : rightHalfIntegral A t 0 = 0 :=
  by simp [rightHalfIntegral]
/-- Full-step generator integral `∫ s in t..(t + h), B_op s`. -/
def stepIntegral (B_op : ℝ → B) (t h : ℝ) : B := ∫ s in t..(t + h), B_op s
/-- Definitional unfolding of `NumericalAnalysis.stepIntegral`. -/
lemma stepIntegral_def (B_op : ℝ → B) (t h : ℝ) :
    stepIntegral B_op t h = ∫ s in t..(t + h), B_op s := rfl
@[simp, grind =] theorem stepIntegral_zero (B_op : ℝ → B) (t : ℝ) : stepIntegral B_op t 0 = 0 := by
  simp [stepIntegral]
lemma leftHalfIntegral_eq_stepIntegral (A : ℝ → B) (t h : ℝ) :
    leftHalfIntegral A t h = stepIntegral A t (h / 2) := rfl
lemma rightHalfIntegral_eq_stepIntegral (A : ℝ → B) (t h : ℝ) :
    rightHalfIntegral A t h = stepIntegral A (t + h / 2) (h / 2) := by
  rw [rightHalfIntegral_def, stepIntegral_def]; ring_nf
/-- Additivity `leftHalfIntegral A t h + rightHalfIntegral A t h = stepIntegral A t h`. -/
theorem leftHalfIntegral_add_rightHalfIntegral {A : ℝ → B} (hA : Continuous A) (t h : ℝ) :
    leftHalfIntegral A t h + rightHalfIntegral A t h = stepIntegral A t h :=
  integral_add_adjacent_intervals (hA.intervalIntegrable t (t + h / 2))
    (hA.intervalIntegrable (t + h / 2) (t + h))
/-- Additivity of `stepIntegral` across sums of continuous paths. -/
theorem stepIntegral_add {A B_op : ℝ → B} (hA : Continuous A) (hB : Continuous B_op) (t h : ℝ) :
    stepIntegral (A + B_op) t h = stepIntegral A t h + stepIntegral B_op t h :=
  integral_add (hA.intervalIntegrable t (t + h)) (hB.intervalIntegrable t (t + h))
private lemma norm_stepIntegral_le_of_bound {A : ℝ → B} {t h M₀ : ℝ}
    (hM₀ : ∀ s ∈ uIcc t (t + h), ‖A s‖ ≤ M₀) : ‖stepIntegral A t h‖ ≤ M₀ * |h| := by
  rw [stepIntegral_def]
  exact (norm_integral_le_of_norm_le_const fun s hs ↦
    hM₀ s (uIoc_subset_uIcc hs)).trans_eq (by rw [show t + h - t = h by ring])
end IntegralDefs

private lemma abs_integral_abs_sub_right (a b : ℝ) :
    |(∫ u in a..b, |b - u|)| = (b - a) ^ 2 / 2 := by
  rcases le_total a b with hab | hba
  · rw [integral_congr fun u hu ↦ abs_of_nonneg (sub_nonneg.mpr (uIcc_of_le hab ▸ hu).2),
      integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -((b - u) ^ 2 / 2)) (f' := fun u : ℝ ↦ b - u)
        (fun u _ ↦ by
          have hd : HasDerivAt (fun u : ℝ ↦ b - u) (-1 : ℝ) u := by
            simpa using (hasDerivAt_id u).const_sub b
          exact (((hd.pow 2).div_const 2).neg).congr_deriv (by push_cast; ring))
        ((continuous_const.sub continuous_id).intervalIntegrable a b),
      show -((b - b) ^ 2 / 2) - -((b - a) ^ 2 / 2) = (b - a) ^ 2 / 2 by ring]
    exact abs_of_nonneg (by positivity)
  · rw [integral_symm, abs_neg, integral_congr (g := fun u : ℝ ↦ u - b) fun u hu ↦ by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (uIcc_of_le hba ▸ hu).1),
      integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ (u - b) ^ 2 / 2) (f' := fun u : ℝ ↦ u - b)
        (fun u _ ↦ ((((hasDerivAt_id u).sub_const b).pow 2).div_const 2).congr_deriv
          (by dsimp; ring))
        ((continuous_id.sub continuous_const).intervalIntegrable b a),
      show (a - b) ^ 2 / 2 - (b - b) ^ 2 / 2 = (b - a) ^ 2 / 2 by ring]
    exact abs_of_nonneg (by positivity)

section IntegralTaylorBounds
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
private lemma mem_Icc_sub_add_of_mem_uIcc {t h h₀ s : ℝ} (hh : |h| ≤ h₀)
    (hs : s ∈ uIcc t (t + h)) : s ∈ Icc (t - h₀) (t + h₀) := by
  have habs := abs_le.mp hh
  rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
private lemma uIcc_left_half_subset (t h : ℝ) : uIcc t (t + h / 2) ⊆ uIcc t (t + h) := fun _ hs ↦ by
  rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mem_uIcc.mpr (Or.inl ⟨h1, by linarith⟩)
  · exact mem_uIcc.mpr (Or.inr ⟨by linarith, h2⟩)
private lemma uIcc_right_half_subset (t h : ℝ) :
    uIcc (t + h / 2) (t + h) ⊆ uIcc t (t + h) := fun _ hs ↦ by
  rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mem_uIcc.mpr (Or.inl ⟨by linarith, h2⟩)
  · exact mem_uIcc.mpr (Or.inr ⟨h1, by linarith⟩)
private lemma norm_sub_deriv_le_of_contDiff_two {A : ℝ → B} (hA : ContDiff ℝ 2 A)
    {a b M₂ : ℝ} (hM₂ : ∀ u ∈ uIcc a b, ‖deriv (deriv A) u‖ ≤ M₂) :
    ‖deriv A b - deriv A a‖ ≤ M₂ * |b - a| := by
  have hd1 : ContDiff ℝ 1 (deriv A) := hA.deriv'
  rw [← integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hd1.differentiable one_ne_zero u).hasDerivAt)
    (hd1.continuous_deriv_one.intervalIntegrable a b)]
  exact norm_integral_le_of_norm_le_const fun u hu ↦ hM₂ u (uIoc_subset_uIcc hu)

private lemma norm_sub_taylor1_le_of_contDiff_two {A : ℝ → B} (hA : ContDiff ℝ 2 A)
    {a b M₂ : ℝ} (hM₂ : ∀ u ∈ uIcc a b, ‖deriv (deriv A) u‖ ≤ M₂) :
    ‖A b - A a - (b - a) • deriv A a‖ ≤ (M₂ / 2) * (b - a) ^ 2 := by
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ a left_mem_uIcc)
  have hA_diff : Differentiable ℝ A := hA.differentiable (by decide)
  have hd1 : ContDiff ℝ 1 (deriv A) := hA.deriv'
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun τ ↦ A τ + (b - τ) • deriv A τ) ((b - u) • deriv (deriv A) u) u := fun u _ ↦ by
    have hsub : HasDerivAt (fun τ : ℝ ↦ b - τ) (-1 : ℝ) u := by
      simpa using (hasDerivAt_id u).const_sub b
    exact ((hA_diff u).hasDerivAt.add
      (hsub.smul (hd1.differentiable one_ne_zero u).hasDerivAt)).congr_deriv
      (by rw [neg_one_smul]; abel)
  have hftc := integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).smul hd1.continuous_deriv_one).intervalIntegrable a b)
  simp only [sub_self, zero_smul, add_zero] at hftc
  rw [← sub_add_eq_sub_sub, ← hftc]
  have hmaj : ∀ u ∈ Ι a b, ‖(b - u) • deriv (deriv A) u‖ ≤ M₂ * |b - u| := fun u hu ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM₂ u (uIoc_subset_uIcc hu)) (abs_nonneg _)
  refine (norm_integral_le_abs_of_norm_le
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hmaj)
    ((continuous_const.mul (continuous_const.sub continuous_id).abs).intervalIntegrable
      a b)).trans_eq ?_
  rw [integral_const_mul, abs_mul, abs_of_nonneg hM₂0, abs_integral_abs_sub_right]; ring

/-- **Quantitative third-order integral Taylor remainder** for `C^2` paths `A : ℝ → B`. -/
theorem norm_integral_sub_taylor_le {A : ℝ → B} (hA : ContDiff ℝ 2 A) {t h M₂ : ℝ}
    (hM₂ : ∀ s ∈ uIcc t (t + h), ‖deriv (deriv A) s‖ ≤ M₂) :
    ‖(∫ s in t..(t + h), A s) - (h • A t + (h ^ 2 / 2 : ℝ) • deriv A t)‖ ≤
      (M₂ / 6) * |h| ^ 3 := by
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t left_mem_uIcc)
  have hg_int : IntervalIntegrable (fun s : ℝ ↦ A t + (s - t) • deriv A t)
      MeasureTheory.volume t (t + h) :=
    (continuous_const.add ((continuous_id.sub continuous_const).smul
      continuous_const)).intervalIntegrable t (t + h)
  have hpoly : ∫ s in t..(t + h), (A t + (s - t) • deriv A t) =
      h • A t + (h ^ 2 / 2 : ℝ) • deriv A t := by
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun s : ℝ ↦ (s - t) • A t + ((s - t) ^ 2 / 2 : ℝ) • deriv A t)
          (A t + (s - t) • deriv A t) s := fun s ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - t) 1 s := (hasDerivAt_id s).sub_const t
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - t) ^ 2 / 2) (s - t) s :=
        ((h1.pow 2).div_const 2).congr_deriv (by push_cast; ring)
      exact ((h1.smul_const (A t)).add (h2.smul_const (deriv A t))).congr_deriv (by simp)
    rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hg_int]
    simp only [add_sub_cancel_left, sub_self, zero_smul, zero_pow two_ne_zero, zero_div, add_zero,
      sub_zero]
  rw [← hpoly, ← integral_sub (hA.continuous.intervalIntegrable t (t + h)) hg_int]
  have hmaj : ∀ s ∈ Ι t (t + h),
      ‖A s - (A t + (s - t) • deriv A t)‖ ≤ (M₂ / 2) * (s - t) ^ 2 := fun s hs ↦
    sub_add_eq_sub_sub (A s) (A t) ((s - t) • deriv A t) ▸
      norm_sub_taylor1_le_of_contDiff_two hA fun u hu ↦
        hM₂ u (mem_uIcc_of_mem_uIcc_left (uIoc_subset_uIcc hs) hu)
  refine (norm_integral_le_abs_of_norm_le
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hmaj)
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable
      t (t + h))).trans_eq ?_
  rw [integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (M₂ / 6) * (s - t) ^ 3)
      (f' := fun s : ℝ ↦ (M₂ / 2) * (s - t) ^ 2)
      (fun s _ ↦ (((((hasDerivAt_id s).sub_const t).pow 3).const_mul (M₂ / 6))).congr_deriv
        (by dsimp; ring))
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable
        t (t + h)),
    show (M₂ / 6) * (t + h - t) ^ 3 - (M₂ / 6) * (t - t) ^ 3 = (M₂ / 6) * h ^ 3 by ring,
    abs_mul, abs_of_nonneg (by positivity), ← abs_pow]

/-- Left half-step integral Taylor bound with explicit constant `M₂ / 48`. -/
theorem norm_leftHalfIntegral_sub_taylor_le {A : ℝ → B} (hA : ContDiff ℝ 2 A) {t h M₂ : ℝ}
    (hM₂ : ∀ s ∈ uIcc t (t + h), ‖deriv (deriv A) s‖ ≤ M₂) :
    ‖leftHalfIntegral A t h - (h / 2 : ℝ) • (A t + (h / 4 : ℝ) • deriv A t)‖ ≤
      (M₂ / 48) * |h| ^ 3 := by
  have h1 := norm_integral_sub_taylor_le hA
    (t := t) (h := h / 2) (fun s hs ↦ hM₂ s (uIcc_left_half_subset t h hs))
  rw [leftHalfIntegral_def, ← show (h / 2 : ℝ) • A t + ((h / 2) ^ 2 / 2 : ℝ) • deriv A t =
      (h / 2 : ℝ) • (A t + (h / 4 : ℝ) • deriv A t) by rw [smul_add, smul_smul]; congr 2; ring]
  exact h1.trans_eq (by rw [abs_div, Nat.abs_ofNat]; ring)

/-- Right half-step integral Taylor bound around `t + h / 2` with explicit constant `M₂ / 48`. -/
theorem norm_rightHalfIntegral_sub_taylor_le {A : ℝ → B} (hA : ContDiff ℝ 2 A) {t h M₂ : ℝ}
    (hM₂ : ∀ s ∈ uIcc t (t + h), ‖deriv (deriv A) s‖ ≤ M₂) :
    ‖rightHalfIntegral A t h -
        (h / 2 : ℝ) • (A (t + h / 2) + (h / 4 : ℝ) • deriv A (t + h / 2))‖ ≤
      (M₂ / 48) * |h| ^ 3 := by
  have h1 := norm_integral_sub_taylor_le hA (t := t + h / 2) (h := h / 2) (M₂ := M₂) fun s hs ↦
    hM₂ s (uIcc_right_half_subset t h
      (by simpa [show t + h / 2 + h / 2 = t + h by ring] using hs))
  rw [rightHalfIntegral_def, show t + h = t + h / 2 + h / 2 by ring,
    ← show (h / 2 : ℝ) • A (t + h / 2) + ((h / 2) ^ 2 / 2 : ℝ) • deriv A (t + h / 2) =
      (h / 2 : ℝ) • (A (t + h / 2) + (h / 4 : ℝ) • deriv A (t + h / 2)) by
      rw [smul_add, smul_smul]; congr 2; ring]
  exact h1.trans_eq (by rw [abs_div, Nat.abs_ofNat]; ring)

/-- Third-order remainder bound `(M₂ / 6) * |h| ^ 3` for `rightHalfIntegral A t h -
leftHalfIntegral A t h - (h ^ 2 / 4) • deriv A t`. -/
theorem norm_rightHalfIntegral_sub_leftHalfIntegral_sub_deriv_le {A : ℝ → B}
    (hA : ContDiff ℝ 2 A) {t h M₂ : ℝ}
    (hM₂ : ∀ s ∈ uIcc t (t + h), ‖deriv (deriv A) s‖ ≤ M₂) :
    ‖rightHalfIntegral A t h - leftHalfIntegral A t h - (h ^ 2 / 4 : ℝ) • deriv A t‖ ≤
      (M₂ / 6) * |h| ^ 3 := by
  have hL := norm_leftHalfIntegral_sub_taylor_le hA hM₂
  have hR := norm_rightHalfIntegral_sub_taylor_le hA hM₂
  have hM_half : ∀ u ∈ uIcc t (t + h / 2), ‖deriv (deriv A) u‖ ≤ M₂ :=
    fun u hu ↦ hM₂ u (uIcc_left_half_subset t h hu)
  have htaylorA : ‖A (t + h / 2) - A t - (h / 2 : ℝ) • deriv A t‖ ≤ (M₂ / 8) * h ^ 2 := by
    simpa [show t + h / 2 - t = h / 2 by ring] using
      (norm_sub_taylor1_le_of_contDiff_two hA hM_half).trans_eq
        (by rw [show t + h / 2 - t = h / 2 by ring]; ring)
  have htaylorD : ‖deriv A (t + h / 2) - deriv A t‖ ≤ (M₂ / 2) * |h| := by
    have h0 := norm_sub_deriv_le_of_contDiff_two hA hM_half
    rw [show t + h / 2 - t = h / 2 by ring, abs_div, Nat.abs_ofNat] at h0
    exact h0.trans_eq (by ring)
  set TR := (h / 2 : ℝ) • (A (t + h / 2) + (h / 4 : ℝ) • deriv A (t + h / 2))
  set TL := (h / 2 : ℝ) • (A t + (h / 4 : ℝ) • deriv A t)
  have hmid : ‖TR - TL - (h ^ 2 / 4 : ℝ) • deriv A t‖ ≤ (M₂ / 8) * |h| ^ 3 := by
    rw [show TR - TL - (h ^ 2 / 4 : ℝ) • deriv A t =
      (h / 2 : ℝ) • (A (t + h / 2) - A t - (h / 2 : ℝ) • deriv A t) +
        (h ^ 2 / 8 : ℝ) • (deriv A (t + h / 2) - deriv A t) by
      dsimp only [TR, TL]; simp only [smul_add, smul_sub, smul_smul]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      abs_div, Nat.abs_ofNat]
    have h1 : |h| / 2 * ‖A (t + h / 2) - A t - (h / 2 : ℝ) • deriv A t‖ ≤ (M₂ / 16) * |h| ^ 3 :=
      (mul_le_mul_of_nonneg_left htaylorA (by positivity)).trans_eq (by rw [← sq_abs]; ring)
    have h2 : h ^ 2 / 8 * ‖deriv A (t + h / 2) - deriv A t‖ ≤ (M₂ / 16) * |h| ^ 3 :=
      (mul_le_mul_of_nonneg_left htaylorD (by positivity)).trans_eq (by rw [← sq_abs]; ring)
    linarith
  rw [show rightHalfIntegral A t h - leftHalfIntegral A t h - (h ^ 2 / 4 : ℝ) • deriv A t =
    (rightHalfIntegral A t h - TR) - (leftHalfIntegral A t h - TL) +
      (TR - TL - (h ^ 2 / 4 : ℝ) • deriv A t) by abel]
  have htri := (norm_add_le ((rightHalfIntegral A t h - TR) - (leftHalfIntegral A t h - TL))
    (TR - TL - (h ^ 2 / 4 : ℝ) • deriv A t)).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

/-- Third-order remainder bound `(11 * M₂ / 48) * |h| ^ 3` comparing `rightHalfIntegral -
leftHalfIntegral` with `(h / 2) • ((h / 2) • deriv A t + (h ^ 2 / 8) • deriv (deriv A) t)`. -/
theorem norm_rightHalfIntegral_sub_leftHalfIntegral_sub_secondDeriv_le {A : ℝ → B}
    (hA : ContDiff ℝ 2 A) {t h M₂ : ℝ}
    (hM₂ : ∀ s ∈ uIcc t (t + h), ‖deriv (deriv A) s‖ ≤ M₂) :
    ‖rightHalfIntegral A t h - leftHalfIntegral A t h -
        (h / 2 : ℝ) • ((h / 2 : ℝ) • deriv A t + (h ^ 2 / 8 : ℝ) • deriv (deriv A) t)‖ ≤
      (11 * M₂ / 48) * |h| ^ 3 := by
  have hd := norm_rightHalfIntegral_sub_leftHalfIntegral_sub_deriv_le hA hM₂
  have hextra : ‖(h ^ 3 / 16 : ℝ) • deriv (deriv A) t‖ ≤ (M₂ / 16) * |h| ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_ofNat, abs_pow]
    exact (mul_le_mul_of_nonneg_left (hM₂ t left_mem_uIcc) (by positivity)).trans_eq (by ring)
  rw [show rightHalfIntegral A t h - leftHalfIntegral A t h -
      (h / 2 : ℝ) • ((h / 2 : ℝ) • deriv A t + (h ^ 2 / 8 : ℝ) • deriv (deriv A) t) =
    (rightHalfIntegral A t h - leftHalfIntegral A t h - (h ^ 2 / 4 : ℝ) • deriv A t) -
      (h ^ 3 / 16 : ℝ) • deriv (deriv A) t by simp only [smul_add, smul_smul]; module]
  linarith [norm_sub_le (rightHalfIntegral A t h - leftHalfIntegral A t h -
      (h ^ 2 / 4 : ℝ) • deriv A t) ((h ^ 3 / 16 : ℝ) • deriv (deriv A) t)]

/-- Uniform `O(h ^ 2)` bound on `rightHalfIntegral A t h - leftHalfIntegral A t h` on `|h| ≤ h₀`. -/
theorem exists_norm_rightHalfIntegral_sub_leftHalfIntegral_le {A : ℝ → B}
    (hA : ContDiff ℝ 2 A) (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ C_diff ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖rightHalfIntegral A t h - leftHalfIntegral A t h‖ ≤ C_diff * h ^ 2 := by
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.deriv'.continuous_deriv_one.continuousOn (s := Icc (t - h₀) (t + h₀)))
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t ⟨by linarith, by linarith⟩)
  refine ⟨‖deriv A t‖ / 4 + (M₂ / 6) * h₀, by positivity, fun h hh ↦ ?_⟩
  have hrem := norm_rightHalfIntegral_sub_leftHalfIntegral_sub_deriv_le hA
    (t := t) (h := h) (M₂ := M₂) fun s hs ↦ hM₂ s (mem_Icc_sub_add_of_mem_uIcc hh hs)
  have hlin : ‖(h ^ 2 / 4 : ℝ) • deriv A t‖ = (‖deriv A t‖ / 4) * h ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hcube : |h| ^ 3 ≤ h₀ * h ^ 2 := by
    have h0 : |h| * h ^ 2 ≤ h₀ * h ^ 2 := mul_le_mul_of_nonneg_right hh (sq_nonneg h)
    rwa [pow_succ', sq_abs]
  have htri := norm_add_le
    (rightHalfIntegral A t h - leftHalfIntegral A t h - (h ^ 2 / 4 : ℝ) • deriv A t)
    ((h ^ 2 / 4 : ℝ) • deriv A t)
  rw [sub_add_cancel] at htri
  nlinarith
end IntegralTaylorBounds

section SymmetricIntegralSplitting
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

private lemma expQuadTrunc_three_sub_expQuadTrunc_add (U V W : B) :
    let P : B → B := fun X ↦ X + (1 / 2 : ℝ) • X ^ 2
    NormedSpace.expQuadTrunc U * NormedSpace.expQuadTrunc V * NormedSpace.expQuadTrunc W -
        NormedSpace.expQuadTrunc (U + V + W) =
      (1 / 2 : ℝ) • ((U - W) * V - V * (U - W)) + (1 / 2 : ℝ) • (U * W - W * U) +
        ((P U * P V - U * V) + (P U * P W - U * W) + (P V * P W - V * W) + P U * P V * P W) := by
  simp only [NormedSpace.expQuadTrunc_def, sq, mul_add, add_mul, mul_sub, sub_mul, one_mul,
    mul_one, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]; module

private lemma norm_quadAug_mul_sub_mul_le {X Y : B} {R S θ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hX : ‖X‖ ≤ R * θ) (hY : ‖Y‖ ≤ R * θ)
    (hPY : ‖Y + (1 / 2 : ℝ) • Y ^ 2‖ ≤ S * θ) :
    ‖(X + (1 / 2 : ℝ) • X ^ 2) * (Y + (1 / 2 : ℝ) • Y ^ 2) - X * Y‖ ≤
      ((1 / 2 : ℝ) * R ^ 3 + (1 / 2 : ℝ) * R ^ 2 * S) * θ ^ 3 := by
  have hX2 : ‖X ^ 2‖ ≤ R ^ 2 * θ ^ 2 :=
    (norm_pow_le' X two_pos).trans ((pow_le_pow_left₀ (norm_nonneg X) hX 2).trans_eq (by ring))
  have hY2 : ‖Y ^ 2‖ ≤ R ^ 2 * θ ^ 2 :=
    (norm_pow_le' Y two_pos).trans ((pow_le_pow_left₀ (norm_nonneg Y) hY 2).trans_eq (by ring))
  have h1 : ‖(1 / 2 : ℝ) • (X * Y ^ 2)‖ ≤ (1 / 2 : ℝ) * R ^ 3 * θ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hm := (norm_mul_le X (Y ^ 2)).trans (mul_le_mul hX hY2 (norm_nonneg _) (by positivity))
    linarith [show (1 / 2 : ℝ) * (R * θ * (R ^ 2 * θ ^ 2)) = (1 / 2 : ℝ) * R ^ 3 * θ ^ 3 by ring]
  have h2 : ‖(1 / 2 : ℝ) • (X ^ 2 * (Y + (1 / 2 : ℝ) • Y ^ 2))‖ ≤
      (1 / 2 : ℝ) * R ^ 2 * S * θ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hm := (norm_mul_le (X ^ 2) (Y + (1 / 2 : ℝ) • Y ^ 2)).trans
      (mul_le_mul hX2 hPY (norm_nonneg _) (by positivity))
    linarith [show (1 / 2 : ℝ) * (R ^ 2 * θ ^ 2 * (S * θ)) =
      (1 / 2 : ℝ) * R ^ 2 * S * θ ^ 3 by ring]
  rw [show (X + (1 / 2 : ℝ) • X ^ 2) * (Y + (1 / 2 : ℝ) • Y ^ 2) - X * Y =
    (1 / 2 : ℝ) • (X * Y ^ 2) + (1 / 2 : ℝ) • (X ^ 2 * (Y + (1 / 2 : ℝ) • Y ^ 2)) by
    simp only [sq, mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc]; module]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

variable [CompleteSpace B]

/-- Uniform `O(|h| ^ 3)` commutator bound between `rightHalfIntegral A t h` and
`leftHalfIntegral A t h` for `C^2` Banach-algebra paths `A : ℝ → B`. -/
theorem exists_norm_commutator_rightHalfIntegral_leftHalfIntegral_le {A : ℝ → B}
    (hA : ContDiff ℝ 2 A) (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ C_comm ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖rightHalfIntegral A t h * leftHalfIntegral A t h -
          leftHalfIntegral A t h * rightHalfIntegral A t h‖ ≤ C_comm * |h| ^ 3 := by
  obtain ⟨C_diff, hC_diff, hdiff⟩ := exists_norm_rightHalfIntegral_sub_leftHalfIntegral_le hA t hh₀
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuous.continuousOn (s := Icc (t - h₀) (t + h₀)))
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ t ⟨by linarith, by linarith⟩)
  refine ⟨M₀ * C_diff, by positivity, fun h hh ↦ ?_⟩
  set U := rightHalfIntegral A t h; set W := leftHalfIntegral A t h
  have hW_norm : ‖W‖ ≤ (M₀ / 2) * |h| := by
    have h0 := norm_stepIntegral_le_of_bound (A := A) (t := t) (h := h / 2) (M₀ := M₀)
      fun s hs ↦ hM₀ s (mem_Icc_sub_add_of_mem_uIcc hh (uIcc_left_half_subset t h hs))
    rw [← leftHalfIntegral_eq_stepIntegral, abs_div, Nat.abs_ofNat] at h0
    exact h0.trans_eq (by ring)
  have hUW : ‖U - W‖ ≤ C_diff * |h| ^ 2 := by rw [sq_abs]; exact hdiff h hh
  rw [show U * W - W * U = (U - W) * W - W * (U - W) by noncomm_ring]
  exact (norm_commutator_le (U - W) W).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul hUW hW_norm (norm_nonneg _) (by positivity))
      zero_le_two).trans_eq (by ring))

/-- **Non-autonomous symmetric three-exponential integral splitting bound** for `C^2` `A` and
continuous `B_op`. -/
theorem exists_norm_exp_symmetric_integral_splitting_sub_le {A B_op : ℝ → B}
    (hA : ContDiff ℝ 2 A) (hB : Continuous B_op) (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ C_split ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖NormedSpace.exp (rightHalfIntegral A t h) * NormedSpace.exp (stepIntegral B_op t h) *
          NormedSpace.exp (leftHalfIntegral A t h) -
        NormedSpace.exp (stepIntegral (A + B_op) t h)‖ ≤ C_split * |h| ^ 3 := by
  obtain ⟨C_diff, hC_diff, hdiff⟩ := exists_norm_rightHalfIntegral_sub_leftHalfIntegral_le hA t hh₀
  obtain ⟨C_comm, hC_comm, hcomm⟩ :=
    exists_norm_commutator_rightHalfIntegral_leftHalfIntegral_le hA t hh₀
  obtain ⟨M_A, hM_A⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuous.continuousOn (s := Icc (t - h₀) (t + h₀)))
  obtain ⟨M_B, hM_B⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuousOn (s := Icc (t - h₀) (t + h₀)))
  have hMA0 : 0 ≤ M_A := (norm_nonneg _).trans (hM_A t ⟨by linarith, by linarith⟩)
  have hMB0 : 0 ≤ M_B := (norm_nonneg _).trans (hM_B t ⟨by linarith, by linarith⟩)
  set R : ℝ := max M_A M_B; have hR0 : 0 ≤ R := hMA0.trans (le_max_left _ _)
  set S : ℝ := R + (1 / 2 : ℝ) * R ^ 2 * h₀
  set M_exp : ℝ := max ‖(1 : B)‖ 1 * Real.exp (R * h₀)
  set M_Q : ℝ := ‖(1 : B)‖ + R * h₀ + (1 / 2 : ℝ) * (R * h₀) ^ 2
  set C_tail : ℝ := (1 / 6 : ℝ) * R ^ 3 * Real.exp (R * h₀)
  set C_sum_tail : ℝ := (1 / 6 : ℝ) * (2 * R) ^ 3 * Real.exp (2 * R * h₀)
  set C_pair : ℝ := (1 / 2 : ℝ) * R ^ 3 + (1 / 2 : ℝ) * R ^ 2 * S
  set C_split : ℝ := C_tail * M_exp * M_exp + M_Q * C_tail * M_exp + M_Q * M_Q * C_tail +
    (C_diff * M_B + (1 / 2 : ℝ) * C_comm + 3 * C_pair + S ^ 3) + C_sum_tail
  refine ⟨C_split, by positivity, fun h hh ↦ ?_⟩
  set U := rightHalfIntegral A t h; set V := stepIntegral B_op t h; set W := leftHalfIntegral A t h
  have hU_ma : ‖U‖ ≤ M_A * (|h| / 2) := by
    have h0 := norm_stepIntegral_le_of_bound (A := A) (t := t + h / 2) (h := h / 2) (M₀ := M_A)
      fun s hs ↦ hM_A s (mem_Icc_sub_add_of_mem_uIcc hh
        (uIcc_right_half_subset t h (by simpa [show t + h / 2 + h / 2 = t + h by ring] using hs)))
    rwa [← rightHalfIntegral_eq_stepIntegral, abs_div, Nat.abs_ofNat] at h0
  have hW_ma : ‖W‖ ≤ M_A * (|h| / 2) := by
    have h0 := norm_stepIntegral_le_of_bound (A := A) (t := t) (h := h / 2) (M₀ := M_A)
      fun s hs ↦ hM_A s (mem_Icc_sub_add_of_mem_uIcc hh (uIcc_left_half_subset t h hs))
    rwa [← leftHalfIntegral_eq_stepIntegral, abs_div, Nat.abs_ofNat] at h0
  have hU_le : ‖U‖ ≤ R * |h| := (hU_ma.trans (by linarith [mul_nonneg hMA0 (abs_nonneg h)])).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h))
  have hW_le : ‖W‖ ≤ R * |h| := (hW_ma.trans (by linarith [mul_nonneg hMA0 (abs_nonneg h)])).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h))
  have hV_mb : ‖V‖ ≤ M_B * |h| :=
    norm_stepIntegral_le_of_bound fun s hs ↦ hM_B s (mem_Icc_sub_add_of_mem_uIcc hh hs)
  have hV_le : ‖V‖ ≤ R * |h| :=
    hV_mb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg h))
  have hUVW_le : ‖U + V + W‖ ≤ (2 * R) * |h| := by
    rw [show U + V + W = (W + U) + V by abel]
    have hWU : ‖W + U‖ ≤ M_A * |h| := (norm_add_le W U).trans (by linarith)
    refine (norm_add_le _ _).trans ((add_le_add hWU hV_mb).trans ?_)
    nlinarith [le_max_left M_A M_B, le_max_right M_A M_B, abs_nonneg h]
  have hexp_bound : ∀ {X : B}, ‖X‖ ≤ R * |h| →
      ‖NormedSpace.exp X‖ ≤ M_exp ∧ ‖NormedSpace.expQuadTrunc X‖ ≤ M_Q ∧
        ‖NormedSpace.exp X - NormedSpace.expQuadTrunc X‖ ≤ C_tail * |h| ^ 3 ∧
        ‖X + (1 / 2 : ℝ) • X ^ 2‖ ≤ S * |h| := fun {X} hX ↦ by
    have hXh₀ : ‖X‖ ≤ R * h₀ := hX.trans (mul_le_mul_of_nonneg_left hh hR0)
    refine ⟨(NormedSpace.norm_exp_le_max_one_mul_exp X).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXh₀) (by positivity)),
      (NormedSpace.norm_expQuadTrunc_le X).trans
        (by dsimp only [M_Q]; linarith [pow_le_pow_left₀ (norm_nonneg X) hXh₀ 2]), ?_, ?_⟩
    · have h3 : ‖X‖ ^ 3 ≤ R ^ 3 * |h| ^ 3 :=
        (pow_le_pow_left₀ (norm_nonneg X) hX 3).trans_eq (by ring)
      exact (NormedSpace.norm_exp_sub_expQuadTrunc_le X).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left h3 (by positivity)) (Real.exp_le_exp.mpr hXh₀)
        (by positivity) (by positivity)).trans_eq (by dsimp only [C_tail]; ring))
    · refine (norm_add_le X ((1 / 2 : ℝ) • X ^ 2)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsq : ‖X ^ 2‖ ≤ R ^ 2 * h₀ * |h| :=
        (norm_pow_le' X two_pos).trans ((pow_le_pow_left₀ (norm_nonneg X) hX 2).trans
          ((by ring : (R * |h|) ^ 2 = R ^ 2 * |h| * |h|).le.trans (by gcongr)))
      dsimp only [S]; linarith
  obtain ⟨_, hUQ, hUtail, hUP⟩ := hexp_bound hU_le
  obtain ⟨hVexp, hVQ, hVtail, hVP⟩ := hexp_bound hV_le
  obtain ⟨hWexp, _, hWtail, hWP⟩ := hexp_bound hW_le
  have ht123 : ‖NormedSpace.exp U * NormedSpace.exp V * NormedSpace.exp W -
        NormedSpace.expQuadTrunc U * NormedSpace.expQuadTrunc V * NormedSpace.expQuadTrunc W‖ ≤
      (C_tail * M_exp * M_exp + M_Q * C_tail * M_exp + M_Q * M_Q * C_tail) * |h| ^ 3 := by
    refine (norm_mul3_sub_mul3_le _ _ _ _ _ _).trans ?_
    have h1 : ‖NormedSpace.exp U - NormedSpace.expQuadTrunc U‖ * ‖NormedSpace.exp V‖ *
        ‖NormedSpace.exp W‖ ≤ C_tail * M_exp * M_exp * |h| ^ 3 :=
      (mul_le_mul (mul_le_mul hUtail hVexp (norm_nonneg _) (by positivity)) hWexp
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : ‖NormedSpace.expQuadTrunc U‖ * ‖NormedSpace.exp V - NormedSpace.expQuadTrunc V‖ *
        ‖NormedSpace.exp W‖ ≤ M_Q * C_tail * M_exp * |h| ^ 3 :=
      (mul_le_mul (mul_le_mul hUQ hVtail (norm_nonneg _) (by positivity)) hWexp
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : ‖NormedSpace.expQuadTrunc U‖ * ‖NormedSpace.expQuadTrunc V‖ *
        ‖NormedSpace.exp W - NormedSpace.expQuadTrunc W‖ ≤ M_Q * M_Q * C_tail * |h| ^ 3 :=
      (mul_le_mul (mul_le_mul hUQ hVQ (norm_nonneg _) (by positivity)) hWtail
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    linarith
  have ht4 : ‖NormedSpace.expQuadTrunc U * NormedSpace.expQuadTrunc V *
        NormedSpace.expQuadTrunc W - NormedSpace.expQuadTrunc (U + V + W)‖ ≤
      (C_diff * M_B + (1 / 2 : ℝ) * C_comm + 3 * C_pair + S ^ 3) * |h| ^ 3 := by
    rw [expQuadTrunc_three_sub_expQuadTrunc_add]
    have hpUV := norm_quadAug_mul_sub_mul_le hR0 (abs_nonneg h) hU_le hV_le hVP
    have hpUW := norm_quadAug_mul_sub_mul_le hR0 (abs_nonneg h) hU_le hW_le hWP
    have hpVW := norm_quadAug_mul_sub_mul_le hR0 (abs_nonneg h) hV_le hW_le hWP
    have hpUVW : ‖(U + (1 / 2 : ℝ) • U ^ 2) * (V + (1 / 2 : ℝ) • V ^ 2) *
        (W + (1 / 2 : ℝ) • W ^ 2)‖ ≤ S ^ 3 * |h| ^ 3 :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hUP hVP (norm_nonneg _) (by positivity))) hWP
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hdiffV : ‖(1 / 2 : ℝ) • ((U - W) * V - V * (U - W))‖ ≤ C_diff * M_B * |h| ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hUW_sq : ‖U - W‖ ≤ C_diff * |h| ^ 2 := by rw [sq_abs]; exact hdiff h hh
      have hc := (norm_commutator_le (U - W) V).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul hUW_sq hV_mb (norm_nonneg _) (by positivity))
          zero_le_two)
      linarith [show (1 / 2 : ℝ) * (2 * (C_diff * |h| ^ 2 * (M_B * |h|))) =
        C_diff * M_B * |h| ^ 3 by ring]
    have hcommUW : ‖(1 / 2 : ℝ) • (U * W - W * U)‖ ≤ (1 / 2 : ℝ) * C_comm * |h| ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [hcomm h hh]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add4_le _ _ _ _))).trans ?_
    dsimp only [C_pair]; linarith
  have ht5 : ‖NormedSpace.expQuadTrunc (U + V + W) - NormedSpace.exp (U + V + W)‖ ≤
      C_sum_tail * |h| ^ 3 := by
    rw [norm_sub_rev]
    have h3 : ‖U + V + W‖ ^ 3 ≤ (2 * R) ^ 3 * |h| ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) hUVW_le 3).trans_eq (by ring)
    have hbdd : ‖U + V + W‖ ≤ 2 * R * h₀ :=
      hUVW_le.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    exact (NormedSpace.norm_exp_sub_expQuadTrunc_le (U + V + W)).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left h3 (by positivity)) (Real.exp_le_exp.mpr hbdd)
      (by positivity) (by positivity)).trans_eq (by dsimp only [C_sum_tail]; ring))
  rw [show stepIntegral (A + B_op) t h = U + V + W by
    rw [stepIntegral_add hA.continuous hB, ← leftHalfIntegral_add_rightHalfIntegral hA.continuous]
    dsimp only [U, V, W]; abel,
    show NormedSpace.exp U * NormedSpace.exp V * NormedSpace.exp W -
        NormedSpace.exp (U + V + W) =
      (NormedSpace.exp U * NormedSpace.exp V * NormedSpace.exp W -
          NormedSpace.expQuadTrunc U * NormedSpace.expQuadTrunc V * NormedSpace.expQuadTrunc W) +
        (NormedSpace.expQuadTrunc U * NormedSpace.expQuadTrunc V * NormedSpace.expQuadTrunc W -
          NormedSpace.expQuadTrunc (U + V + W)) +
        (NormedSpace.expQuadTrunc (U + V + W) - NormedSpace.exp (U + V + W)) by abel]
  refine (norm_add3_le _ _ _).trans ?_
  dsimp only [C_split]; linarith
end SymmetricIntegralSplitting
end NumericalAnalysis

/-! ## 4. First-Order Magnus Accuracy, Noncommuting Witness, and Backward-Time Hilbert Adjoint -/

namespace NumericalAnalysis

section FirstOrderMagnusAlgebra
open TauCeti
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private lemma unop_dysonTerm_one {p : ℝ → B} (hp : Continuous p) (h : ℝ) :
    MulOpposite.unop (dysonTerm (fun s ↦ MulOpposite.op (p s)) 1 h) = ∫ s in (0 : ℝ)..h, p s := by
  let e := (MulOpposite.opContinuousLinearEquiv ℝ (M := B)).symm.toContinuousLinearMap
  rw [dysonTerm_succ]; simp only [dysonTerm_zero, one_mul]
  exact (e.intervalIntegral_comp_comm
    ((MulOpposite.continuous_op.comp hp).intervalIntegrable (μ := MeasureTheory.volume) 0 h)).symm

private lemma unop_dysonTerm_two {p : ℝ → B} (hp : Continuous p) (h : ℝ) :
    MulOpposite.unop (dysonTerm (fun s ↦ MulOpposite.op (p s)) 2 h) =
      ∫ s in (0 : ℝ)..h, p s * ∫ τ in (0 : ℝ)..s, p τ := by
  let q : ℝ → Bᵐᵒᵖ := fun s ↦ MulOpposite.op (p s)
  let e := (MulOpposite.opContinuousLinearEquiv ℝ (M := B)).symm.toContinuousLinearMap
  have hq : Continuous q := MulOpposite.continuous_op.comp hp
  rw [dysonTerm_succ]
  refine (e.intervalIntegral_comp_comm (((continuous_dysonTerm hq 1).mul hq).intervalIntegrable
    (μ := MeasureTheory.volume) 0 h)).symm.trans (integral_congr fun s _ ↦ ?_)
  change MulOpposite.unop (dysonTerm q 1 s * q s) = p s * ∫ τ in (0 : ℝ)..s, p τ
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, unop_dysonTerm_one hp s]

/-- **First-order Magnus local `O(|h| ^ 3)` accuracy** for `C^1` paths in a real Banach algebra. -/
theorem exists_norm_dysonSeriesLeft_sub_exp_integral_le {C : ℝ → B} (hC : ContDiff ℝ 1 C)
    (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖dysonSeriesLeft (fun τ ↦ C (t + τ)) h - NormedSpace.exp (∫ s in t..(t + h), C s)‖ ≤
        K * |h| ^ 3 := by
  let p : ℝ → B := fun τ ↦ C (t + τ)
  have hp_c1 : ContDiff ℝ 1 p := hC.comp (contDiff_const.add contDiff_id)
  have hp : Continuous p := hp_c1.continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp.continuousOn (s := Icc (-h₀) h₀))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp_c1.continuous_deriv_one.continuousOn (s := Icc (-h₀) h₀))
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨by linarith, by linarith⟩)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨by linarith, by linarith⟩)
  set K : ℝ := ‖(1 : B)‖ * (M₀ ^ 3 / 6) * Real.exp (M₀ * h₀) +
    (1 / 2 : ℝ) * M₀ * M₁ + (M₀ ^ 3 / 6) * Real.exp (M₀ * h₀)
  refine ⟨K, by positivity, fun h hh ↦ ?_⟩
  let q : ℝ → Bᵐᵒᵖ := fun s ↦ MulOpposite.op (p s)
  have hq : Continuous q := MulOpposite.continuous_op.comp hp
  let F : ℝ → B := fun s ↦ ∫ τ in (0 : ℝ)..s, p τ
  let I₂ : B := ∫ s in (0 : ℝ)..h, p s * F s
  have hsum_op := hasSum_dysonSeries hq h; rw [← op_dysonSeriesLeft p h] at hsum_op
  have hsum : HasSum (fun n : ℕ ↦ MulOpposite.unop (dysonTerm q n h)) (dysonSeriesLeft p h) := by
    simpa using
      (MulOpposite.opContinuousLinearEquiv ℝ (M := B)).symm.toContinuousLinearMap.hasSum hsum_op
  have hshift := (hasSum_nat_add_iff' 3).mpr hsum
  rw [show (∑ i ∈ Finset.range 3, MulOpposite.unop (dysonTerm q i h)) = 1 + F h + I₂ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [dysonTerm_zero, MulOpposite.unop_one, unop_dysonTerm_one hp h, unop_dysonTerm_two hp h] ]
    at hshift
  have htail : ‖dysonSeriesLeft p h - (1 + F h + I₂)‖ ≤
      ‖(1 : B)‖ * (M₀ ^ 3 / 6) * Real.exp (M₀ * h₀) * |h| ^ 3 := by
    set c : ℝ := ‖(1 : B)‖ * (M₀ ^ 3 / 6) * |h| ^ 3
    have hreal : HasSum (fun k : ℕ ↦ c * ((k !⁻¹ : ℝ) * (M₀ * h₀) ^ k))
        (c * Real.exp (M₀ * h₀)) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa only [smul_eq_mul] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (M₀ * h₀)).mul_left c
    rw [← hshift.tsum_eq]
    refine (tsum_of_norm_bounded hreal fun k ↦ ?_).trans_eq (by dsimp only [c]; ring)
    have hq_bdd : ∀ s, |s| ≤ h₀ → ‖q s‖ ≤ M₀ := fun s hs ↦ by
      rw [MulOpposite.norm_op]; exact hM₀ s (abs_le.mp hs)
    rw [MulOpposite.norm_unop]
    refine (norm_dysonTerm_le hq_bdd (k + 3) hh).trans ?_
    have hk0 : (0 : ℝ) < k ! := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfac : ((k + 3)! : ℝ)⁻¹ ≤ (6 * (k ! : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast factorial_mul_le_factorial_add 3 k)
    have hk_pow : (M₀ * |h|) ^ (k + 3) ≤ M₀ ^ 3 * |h| ^ 3 * (M₀ * h₀) ^ k := by
      rw [pow_add, mul_pow M₀ |h| 3, mul_comm ((M₀ * |h|) ^ k)]; gcongr
    exact (mul_div_assoc ‖(1 : B)‖ ((M₀ * |h|) ^ (k + 3)) ((k + 3)! : ℝ)).le.trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul hk_pow hfac (by positivity) (by positivity))
        (norm_nonneg _)).trans_eq (by dsimp only [c]; rw [mul_inv]; ring))
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (p s) s := fun s ↦
    (hp.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF_cont : Continuous F := Differentiable.continuous fun s ↦ (hF_deriv s).differentiableAt
  have hg_sym : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) • (p s * F s + F s * p s)) :=
    continuous_const.smul ((hp.mul hF_cont).add (hF_cont.mul hp))
  have hF_sq : ∫ s in (0 : ℝ)..h, (1 / 2 : ℝ) • (p s * F s + F s * p s) =
      (1 / 2 : ℝ) • F h ^ 2 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun τ ↦ (1 / 2 : ℝ) • F τ ^ 2)
      (fun s _ ↦ (((hF_deriv s).mul (hF_deriv s)).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp [sq]))
      (hg_sym.intervalIntegrable (μ := MeasureTheory.volume) 0 h)]
    simp [F]
  have hpF_int : IntervalIntegrable (fun s : ℝ ↦ p s * F s) MeasureTheory.volume 0 h :=
    (hp.mul hF_cont).intervalIntegrable 0 h
  have hI₂_sub : I₂ - (1 / 2 : ℝ) • F h ^ 2 =
      ∫ s in (0 : ℝ)..h, (1 / 2 : ℝ) • (p s * F s - F s * p s) := by
    rw [← hF_sq, ← integral_sub hpF_int (hg_sym.intervalIntegrable 0 h)]
    exact integral_congr fun s _ ↦ by simp only [smul_add, smul_sub]; module
  have hmid : ‖I₂ - (1 / 2 : ℝ) • F h ^ 2‖ ≤ (1 / 2 : ℝ) * M₀ * M₁ * |h| ^ 3 := by
    rw [hI₂_sub]
    have hmaj : ∀ s ∈ Ι (0 : ℝ) h,
        ‖(1 / 2 : ℝ) • (p s * F s - F s * p s)‖ ≤ ((3 / 2 : ℝ) * M₀ * M₁) * s ^ 2 := by
      intro s hs
      have hsh : |s| ≤ h₀ := by
        rcases mem_uIcc.mp (uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).1, (abs_le.mp hh).2],
            by linarith [(abs_le.mp hh).1, (abs_le.mp hh).2]⟩
      have hs_h₀ : ∀ τ ∈ uIcc 0 s, τ ∈ Icc (-h₀) h₀ := fun τ hτ ↦ by
        rcases mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [(abs_le.mp hsh).1], by linarith [(abs_le.mp hsh).2]⟩
      have hp_lip : ∀ τ ∈ uIcc 0 s, ‖p τ - p 0‖ ≤ M₁ * |τ| := fun τ hτ ↦ by
        rw [← integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ (hp_c1.differentiable one_ne_zero u).hasDerivAt)
          (hp_c1.continuous_deriv_one.intervalIntegrable 0 τ)]
        exact (norm_integral_le_of_norm_le_const fun u hu ↦
          hM₁ u (hs_h₀ u (mem_uIcc_of_mem_uIcc_left hτ (uIoc_subset_uIcc hu)))).trans_eq
          (by rw [sub_zero])
      have hF_norm : ‖F s‖ ≤ M₀ * |s| :=
        (norm_integral_le_of_norm_le_const fun τ hτ ↦
          hM₀ τ (hs_h₀ τ (uIoc_subset_uIcc hτ))).trans_eq (by rw [sub_zero])
      have hF_sub : ‖F s - s • p 0‖ ≤ (M₁ / 2) * s ^ 2 := by
        have hp0_int : IntervalIntegrable (fun _ : ℝ ↦ p 0) MeasureTheory.volume 0 s :=
          intervalIntegrable_const
        rw [← show ∫ τ in (0 : ℝ)..s, p 0 = s • p 0 by simp [intervalIntegral.integral_const],
          ← integral_sub (hp.intervalIntegrable 0 s) hp0_int]
        refine (norm_integral_le_abs_of_norm_le
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦
            hp_lip τ (uIoc_subset_uIcc hτ))
          ((continuous_const.mul continuous_abs).intervalIntegrable 0 s)).trans_eq ?_
        have hint : |(∫ τ in (0 : ℝ)..s, |τ|)| = s ^ 2 / 2 := by
          rw [integral_symm, abs_neg, show (∫ τ in s..(0 : ℝ), |τ|) =
            ∫ τ in s..(0 : ℝ), |(0 : ℝ) - τ| from integral_congr fun _ _ ↦ by simp,
            NumericalAnalysis.abs_integral_abs_sub_right]; ring
        rw [integral_const_mul, abs_mul, abs_of_nonneg hM₁0, hint]; ring
      have hp0_norm : ‖p 0‖ ≤ M₀ := hM₀ 0 ⟨by linarith, by linarith⟩
      have hps_sub : ‖p s - p 0‖ ≤ M₁ * |s| := hp_lip s right_mem_uIcc
      rw [norm_smul, Real.norm_of_nonneg (by positivity), show p s * F s - F s * p s =
        (p 0 * (F s - s • p 0) - (F s - s • p 0) * p 0) +
          ((p s - p 0) * F s - F s * (p s - p 0)) by
        simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; abel]
      have hc1 : ‖p 0 * (F s - s • p 0) - (F s - s • p 0) * p 0‖ ≤ M₀ * M₁ * s ^ 2 :=
        ((norm_commutator_le (p 0) (F s - s • p 0)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul hp0_norm hF_sub (norm_nonneg _) hM₀0)
            zero_le_two)).trans_eq (by ring)
      have hc2 : ‖(p s - p 0) * F s - F s * (p s - p 0)‖ ≤ 2 * M₀ * M₁ * s ^ 2 :=
        ((norm_commutator_le (p s - p 0) (F s)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul hps_sub hF_norm (norm_nonneg _) (by positivity))
            zero_le_two)).trans_eq (by rw [mul_mul_mul_comm, ← sq, sq_abs]; ring)
      have htri := norm_add_le (p 0 * (F s - s • p 0) - (F s - s • p 0) * p 0)
        ((p s - p 0) * F s - F s * (p s - p 0))
      linarith
    refine (norm_integral_le_abs_of_norm_le
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hmaj)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 h)).trans_eq ?_
    rw [integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ ((1 / 2 : ℝ) * M₀ * M₁) * s ^ 3)
      (f' := fun s : ℝ ↦ ((3 / 2 : ℝ) * M₀ * M₁) * s ^ 2)
      (fun s _ ↦ (((hasDerivAt_pow 3 s).const_mul ((1 / 2 : ℝ) * M₀ * M₁))).congr_deriv
        (by push_cast; ring))
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 h),
      show ((1 / 2 : ℝ) * M₀ * M₁) * h ^ 3 - ((1 / 2 : ℝ) * M₀ * M₁) * 0 ^ 3 =
        ((1 / 2 : ℝ) * M₀ * M₁) * h ^ 3 by ring,
      abs_mul, abs_of_nonneg (by positivity), abs_pow]
  have hFh_norm : ‖F h‖ ≤ M₀ * |h| := by
    refine (norm_integral_le_of_norm_le_const fun τ hτ ↦ hM₀ τ ?_).trans_eq (by rw [sub_zero])
    rcases mem_uIcc.mp (uIoc_subset_uIcc hτ) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [(abs_le.mp hh).1, (abs_le.mp hh).2],
        by linarith [(abs_le.mp hh).1, (abs_le.mp hh).2]⟩
  have hexp_tail : ‖NormedSpace.expQuadTrunc (F h) - NormedSpace.exp (F h)‖ ≤
      (M₀ ^ 3 / 6) * Real.exp (M₀ * h₀) * |h| ^ 3 := by
    rw [norm_sub_rev]
    have h3 : ‖F h‖ ^ 3 ≤ M₀ ^ 3 * |h| ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) hFh_norm 3).trans_eq (by ring)
    have hbdd : ‖F h‖ ≤ M₀ * h₀ := hFh_norm.trans (mul_le_mul_of_nonneg_left hh hM₀0)
    exact (NormedSpace.norm_exp_sub_expQuadTrunc_le (F h)).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left h3 (by positivity)) (Real.exp_le_exp.mpr hbdd)
      (by positivity) (by positivity)).trans_eq (by ring))
  rw [← show F h = ∫ s in t..(t + h), C s by
    simpa only [F, p, add_zero] using integral_comp_add_left (a := 0) (b := h) C t,
    show dysonSeriesLeft p h - NormedSpace.exp (F h) =
      (dysonSeriesLeft p h - (1 + F h + I₂)) + (I₂ - (1 / 2 : ℝ) • F h ^ 2) +
        (NormedSpace.expQuadTrunc (F h) - NormedSpace.exp (F h)) by
      rw [NormedSpace.expQuadTrunc_def]; abel]
  refine (norm_add3_le _ _ _).trans ?_
  dsimp only [K]; linarith
end FirstOrderMagnusAlgebra

section FirstOrderMagnusOperators
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **First-order Magnus local `O(|h| ^ 3)` vector accuracy** on a real Banach space `X`. -/
theorem exists_norm_dysonSeriesLeft_apply_sub_exp_integral_le {C : ℝ → X →L[ℝ] X}
    (hC : ContDiff ℝ 2 C) (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ h₀ → ∀ u₀ : X,
      ‖TauCeti.dysonSeriesLeft (fun τ ↦ C (t + τ)) h u₀ -
          NormedSpace.exp (∫ s in t..(t + h), C s) u₀‖ ≤ K * |h| ^ 3 * ‖u₀‖ := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_norm_dysonSeriesLeft_sub_exp_integral_le (hC.of_le (by decide)) t hh₀
  refine ⟨K, hK0, fun h hh u₀ ↦ ?_⟩
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ u₀).trans
    (mul_le_mul_of_nonneg_right (hK h hh) (norm_nonneg u₀))

/-- **Non-autonomous symmetric three-exponential split-step `O(|h| ^ 3)` local accuracy** against
the exact left Dyson propagator of `A + B_op` on a real Banach space `X`. -/
theorem exists_norm_symmetric_integral_splitting_sub_dysonSeriesLeft_le {A B_op : ℝ → X →L[ℝ] X}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B_op) (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ h₀ → ∀ u₀ : X,
      ‖(NormedSpace.exp (rightHalfIntegral A t h) * NormedSpace.exp (stepIntegral B_op t h) *
            NormedSpace.exp (leftHalfIntegral A t h)) u₀ -
          TauCeti.dysonSeriesLeft (fun τ ↦ (A + B_op) (t + τ)) h u₀‖ ≤ K * |h| ^ 3 * ‖u₀‖ := by
  obtain ⟨C_split, hC_split, hsplit⟩ :=
    exists_norm_exp_symmetric_integral_splitting_sub_le hA hB.continuous t hh₀
  obtain ⟨K_mag, hK_mag, hmag⟩ :=
    exists_norm_dysonSeriesLeft_apply_sub_exp_integral_le (hA.add hB) t hh₀
  refine ⟨C_split + K_mag, add_nonneg hC_split hK_mag, fun h hh u₀ ↦ ?_⟩
  have h1 : ‖(NormedSpace.exp (rightHalfIntegral A t h) * NormedSpace.exp (stepIntegral B_op t h) *
        NormedSpace.exp (leftHalfIntegral A t h)) u₀ -
        NormedSpace.exp (stepIntegral (A + B_op) t h) u₀‖ ≤ C_split * |h| ^ 3 * ‖u₀‖ := by
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ u₀).trans
      (mul_le_mul_of_nonneg_right (hsplit h hh) (norm_nonneg u₀))
  have h2 : ‖NormedSpace.exp (stepIntegral (A + B_op) t h) u₀ -
        TauCeti.dysonSeriesLeft (fun τ ↦ (A + B_op) (t + τ)) h u₀‖ ≤ K_mag * |h| ^ 3 * ‖u₀‖ := by
    rw [norm_sub_rev, stepIntegral_def]; exact hmag h hh u₀
  have htri := norm_add_le
    ((NormedSpace.exp (rightHalfIntegral A t h) * NormedSpace.exp (stepIntegral B_op t h) *
        NormedSpace.exp (leftHalfIntegral A t h)) u₀ -
      NormedSpace.exp (stepIntegral (A + B_op) t h) u₀)
    (NormedSpace.exp (stepIntegral (A + B_op) t h) u₀ -
      TauCeti.dysonSeriesLeft (fun τ ↦ (A + B_op) (t + τ)) h u₀)
  rw [sub_add_sub_cancel] at htri; linarith
end FirstOrderMagnusOperators
end NumericalAnalysis

namespace Matrix
section MagnusCounterexample
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Planar rotation matrix `R(s) = cos s • 1 + sin s • J` on `Fin 2`. -/
def rotFinTwo (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin s • symplecticJFinTwo
/-- Definitional unfolding of `Matrix.rotFinTwo`. -/
lemma rotFinTwo_def (s : ℝ) :
    rotFinTwo s = Real.cos s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin s • symplecticJFinTwo :=
  rfl
@[simp] theorem rotFinTwo_zero : rotFinTwo 0 = 1 := by simp [rotFinTwo]
@[simp] theorem rotFinTwo_pi : rotFinTwo Real.pi = -1 := by simp [rotFinTwo]

/-- Noncommuting planar generator `C(s) = J + 2 • (J * rotFinTwo s * E₀₀ * rotFinTwo (-s))`. -/
def magnusWitnessGen (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  symplecticJFinTwo +
    (2 : ℝ) • (symplecticJFinTwo * rotFinTwo s * projZeroFinTwo * rotFinTwo (-s))
/-- Definitional unfolding of `Matrix.magnusWitnessGen`. -/
lemma magnusWitnessGen_def (s : ℝ) : magnusWitnessGen s = symplecticJFinTwo +
    (2 : ℝ) • (symplecticJFinTwo * rotFinTwo s * projZeroFinTwo * rotFinTwo (-s)) := rfl

/-- Closed-form Dyson propagator `Γ(s) = rotFinTwo s * (1 + (2 * s) • (J * E₀₀))`. -/
def magnusWitnessProp (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotFinTwo s * (1 + (2 * s) • (symplecticJFinTwo * projZeroFinTwo))
/-- Definitional unfolding of `Matrix.magnusWitnessProp`. -/
lemma magnusWitnessProp_def (s : ℝ) :
    magnusWitnessProp s = rotFinTwo s * (1 + (2 * s) • (symplecticJFinTwo * projZeroFinTwo)) := rfl
@[simp] theorem magnusWitnessProp_zero : magnusWitnessProp 0 = 1 := by simp [magnusWitnessProp]

private lemma symplecticJFinTwo_sq :
    symplecticJFinTwo * symplecticJFinTwo = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma symplecticJFinTwo_mul_projZeroFinTwo_sq :
    (symplecticJFinTwo * projZeroFinTwo) * (symplecticJFinTwo * projZeroFinTwo) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma symplecticJFinTwo_mul_rotFinTwo (s : ℝ) :
    symplecticJFinTwo * rotFinTwo s = rotFinTwo s * symplecticJFinTwo := by
  rw [rotFinTwo_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul]
private lemma rotFinTwo_neg_mul_self (s : ℝ) : rotFinTwo (-s) * rotFinTwo s = 1 := by
  have hsc := Real.cos_sq_add_sin_sq s
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotFinTwo_def, Matrix.mul_apply, Real.cos_neg, Real.sin_neg] <;> nlinarith
private lemma hasDerivAt_rotFinTwo (s : ℝ) :
    HasDerivAt rotFinTwo (symplecticJFinTwo * rotFinTwo s) s := by
  refine (((Real.hasDerivAt_cos s).smul_const 1).add
    ((Real.hasDerivAt_sin s).smul_const symplecticJFinTwo)).congr_deriv ?_
  rw [rotFinTwo_def, mul_add, mul_smul_comm, mul_smul_comm, mul_one, symplecticJFinTwo_sq,
    smul_neg, neg_smul, add_comm]
private lemma continuous_magnusWitnessGen : Continuous magnusWitnessGen := by
  have hrot : Continuous rotFinTwo :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have h1 : Continuous (fun s ↦ symplecticJFinTwo * rotFinTwo s) := continuous_const.mul hrot
  have h2 : Continuous (fun s ↦ symplecticJFinTwo * rotFinTwo s * projZeroFinTwo) :=
    h1.mul continuous_const
  have h3 : Continuous
      (fun s ↦ symplecticJFinTwo * rotFinTwo s * projZeroFinTwo * rotFinTwo (-s)) :=
    h2.mul (hrot.comp continuous_neg)
  exact continuous_const.add (h3.const_smul (2 : ℝ))

/-- Values of `Matrix.magnusWitnessGen` fail to commute across time (`s = 0` vs `s = π / 4`). -/
theorem magnusWitnessGen_noncomm :
    magnusWitnessGen 0 * magnusWitnessGen (Real.pi / 4) ≠
      magnusWitnessGen (Real.pi / 4) * magnusWitnessGen 0 := by
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp only [magnusWitnessGen_def, rotFinTwo_def, Real.cos_zero, Real.sin_zero, neg_zero,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, symplecticJFinTwo_apply,
    projZeroFinTwo_apply, Fin.sum_univ_two] at h00
  norm_num at h00; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Exact Dyson propagator formula `dysonSeriesLeft magnusWitnessGen s = magnusWitnessProp s`. -/
theorem dysonSeriesLeft_magnusWitnessGen_eq (s : ℝ) :
    TauCeti.dysonSeriesLeft magnusWitnessGen s = magnusWitnessProp s := by
  symm
  refine (TauCeti.eq_dysonSeriesLeft_mul continuous_magnusWitnessGen (f := magnusWitnessProp)
    (fun t ↦ ?_) s).trans (by simp [magnusWitnessProp_zero])
  have h2 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hlin : HasDerivAt
      (fun τ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * τ) • (symplecticJFinTwo * projZeroFinTwo))
      ((2 : ℝ) • (symplecticJFinTwo * projZeroFinTwo)) t :=
    (h2.smul_const (symplecticJFinTwo * projZeroFinTwo)).const_add 1
  refine ((hasDerivAt_rotFinTwo t).mul hlin).congr_deriv ?_
  let N := symplecticJFinTwo * projZeroFinTwo
  have hmid : (symplecticJFinTwo * rotFinTwo t * projZeroFinTwo * rotFinTwo (-t)) *
      magnusWitnessProp t = rotFinTwo t * N := by
    rw [magnusWitnessProp_def, symplecticJFinTwo_mul_rotFinTwo]
    calc (rotFinTwo t * symplecticJFinTwo * projZeroFinTwo * rotFinTwo (-t)) *
          (rotFinTwo t * (1 + (2 * t) • N))
        = (rotFinTwo t * N) * ((rotFinTwo (-t) * rotFinTwo t) * (1 + (2 * t) • N)) := by
            dsimp only [N]; noncomm_ring
      _ = (rotFinTwo t * N) * (1 + (2 * t) • N) := by rw [rotFinTwo_neg_mul_self, one_mul]
      _ = rotFinTwo t * N + (2 * t) • (rotFinTwo t * (N * N)) := by
            simp only [mul_add, mul_one, mul_smul_comm, Matrix.mul_assoc]
      _ = rotFinTwo t * N := by
            rw [symplecticJFinTwo_mul_projZeroFinTwo_sq, mul_zero, smul_zero, add_zero]
  rw [magnusWitnessGen_def, add_mul, smul_mul_assoc, hmid, mul_smul_comm, magnusWitnessProp_def,
    Matrix.mul_assoc]

/-- Over `[0, π]`, `∫ s in 0..π, magnusWitnessGen s = (2 * π) • symplecticJFinTwo`. -/
theorem integral_magnusWitnessGen_pi :
    (∫ s in (0 : ℝ)..Real.pi, magnusWitnessGen s) = (2 * Real.pi) • symplecticJFinTwo := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 1 else 0
  have hdecomp : ∀ s : ℝ, magnusWitnessGen s =
      (2 : ℝ) • symplecticJFinTwo + Real.cos (2 * s) • S₁ + Real.sin (2 * s) • S₂ := fun s ↦ by
    have hcos2 := Real.cos_two_mul' s; have hsin2 := Real.sin_two_mul s
    have hsc := Real.cos_sq_add_sin_sq s
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [magnusWitnessGen_def, rotFinTwo_def, Real.cos_neg, Real.sin_neg, S₁, S₂,
        Matrix.mul_apply] <;> nlinarith
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    (2 * s) • symplecticJFinTwo + (Real.sin (2 * s) / 2) • S₁ + (-Real.cos (2 * s) / 2) • S₂
  have hP : ∀ s : ℝ, HasDerivAt P (magnusWitnessGen s) s := fun s ↦ by
    have hd2 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    have hds : HasDerivAt (fun τ : ℝ ↦ Real.sin (2 * τ) / 2) (Real.cos (2 * s)) s :=
      (((Real.hasDerivAt_sin (2 * s)).comp s hd2).div_const 2).congr_deriv (by ring)
    have hdc : HasDerivAt (fun τ : ℝ ↦ -Real.cos (2 * τ) / 2) (Real.sin (2 * s)) s :=
      ((((Real.hasDerivAt_cos (2 * s)).comp s hd2).neg).div_const 2).congr_deriv (by ring)
    exact (((hd2.smul_const symplecticJFinTwo).add (hds.smul_const S₁)).add
      (hdc.smul_const S₂)).congr_deriv (hdecomp s).symm
  rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP s)
    (continuous_magnusWitnessGen.intervalIntegrable 0 Real.pi)]
  simp [P, Real.sin_two_pi, Real.cos_two_pi]

/-- Exponentiating the integrated generator over `[0, π]` returns the identity matrix `1`. -/
theorem exp_integral_magnusWitnessGen_pi :
    NormedSpace.exp (∫ s in (0 : ℝ)..Real.pi, magnusWitnessGen s) = 1 := by
  have hexp_rot : ∀ s : ℝ, NormedSpace.exp (s • symplecticJFinTwo) = rotFinTwo s := fun s ↦
    (TauCeti.dysonSeriesLeft_const symplecticJFinTwo s).symm.trans
      ((TauCeti.eq_dysonSeriesLeft_mul continuous_const (f := rotFinTwo)
        hasDerivAt_rotFinTwo s).trans (by simp)).symm
  rw [integral_magnusWitnessGen_pi, hexp_rot (2 * Real.pi), rotFinTwo_def, Real.cos_two_pi,
    Real.sin_two_pi, one_smul, zero_smul, add_zero]

/-- **Planar noncommuting counterexample to exactness of the first-order Magnus exponential.** -/
theorem dysonSeriesLeft_magnusWitnessGen_pi_ne_exp_integral :
    TauCeti.dysonSeriesLeft magnusWitnessGen Real.pi ≠
      NormedSpace.exp (∫ s in (0 : ℝ)..Real.pi, magnusWitnessGen s) := by
  rw [dysonSeriesLeft_magnusWitnessGen_eq, exp_integral_magnusWitnessGen_pi]
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp [magnusWitnessProp_def, rotFinTwo_pi, Matrix.mul_apply] at h00; norm_num at h00
end MagnusCounterexample
end Matrix

/-! ### Backward-Time Hilbert Adjoint Conservation and Dyson Adjoint Identity -/

namespace NumericalAnalysis
section HilbertAdjoint
open TauCeti
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sub_mem_uIcc_zero {L s : ℝ} (hs : s ∈ uIcc 0 L) : L - s ∈ uIcc 0 L := by
  rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  · exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)

/-- **Time-reversed Hilbert pairing derivative identity.** -/
theorem hasDerivAt_inner_adjoint_time_reversed_eq_zero {u v : ℝ → H} {C : ℝ → H →L[ℝ] H}
    {L : ℝ} (hu : ∀ t ∈ uIcc 0 L, HasDerivAt u (C t (u t)) t)
    (hv : ∀ s ∈ uIcc 0 L, HasDerivAt v (ContinuousLinearMap.adjoint (C (L - s)) (v s)) s)
    {s : ℝ} (hs : s ∈ uIcc 0 L) : HasDerivAt (fun τ ↦ ⟪v τ, u (L - τ)⟫_ℝ) 0 s := by
  have hsub : HasDerivAt (fun τ : ℝ ↦ L - τ) (-1 : ℝ) s := by
    simpa using (hasDerivAt_id s).const_sub L
  have hu_rev : HasDerivAt (fun τ ↦ u (L - τ)) (-(C (L - s) (u (L - s)))) s := by
    simpa only [Function.comp_def, neg_one_smul] using
      (hu (L - s) (sub_mem_uIcc_zero hs)).scomp s hsub
  exact ((hv s hs).inner ℝ hu_rev).congr_deriv
    (by rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_left, neg_add_cancel])

/-- **Backward-time Hilbert adjoint conservation:** `⟪v L, u 0⟫_ℝ = ⟪v 0, u L⟫_ℝ`. -/
theorem inner_adjoint_time_reversed_eq {u v : ℝ → H} {C : ℝ → H →L[ℝ] H} {L : ℝ}
    (hu : ∀ t ∈ uIcc 0 L, HasDerivAt u (C t (u t)) t)
    (hv : ∀ s ∈ uIcc 0 L, HasDerivAt v (ContinuousLinearMap.adjoint (C (L - s)) (v s)) s) :
    ⟪v L, u 0⟫_ℝ = ⟪v 0, u L⟫_ℝ := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ ⟪v τ, u (L - τ)⟫_ℝ) (f' := fun _ : ℝ ↦ (0 : ℝ))
    (fun s hs ↦ hasDerivAt_inner_adjoint_time_reversed_eq_zero hu hv hs) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, sub_self, sub_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- **Hilbert-space adjoint of the left Dyson propagator:**
`adjoint (dysonSeriesLeft C L) = dysonSeriesLeft (fun s ↦ adjoint (C (L - s))) L`. -/
theorem adjoint_dysonSeriesLeft {C : ℝ → H →L[ℝ] H} (hC : Continuous C) (L : ℝ) :
    ContinuousLinearMap.adjoint (dysonSeriesLeft C L) =
      dysonSeriesLeft (fun s ↦ ContinuousLinearMap.adjoint (C (L - s))) L := by
  let C_adj : ℝ → H →L[ℝ] H := fun s ↦ ContinuousLinearMap.adjoint (C (L - s))
  have hC_adj : Continuous C_adj :=
    ContinuousLinearMap.adjoint.continuous.comp (hC.comp (continuous_const.sub continuous_id))
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  have hpair := inner_adjoint_time_reversed_eq
    (u := fun t ↦ dysonSeriesLeft C t y) (v := fun s ↦ dysonSeriesLeft C_adj s x)
    (C := C) (L := L) (fun t _ ↦ hasDerivAt_dysonSeriesLeft_apply hC y t)
    (fun s _ ↦ hasDerivAt_dysonSeriesLeft_apply hC_adj x s)
  rw [dysonSeriesLeft_zero, dysonSeriesLeft_zero] at hpair; exact hpair
end HilbertAdjoint

/-! ## 5. Three-Level `(h, h / 2, h / 4)` Richardson Extrapolation -/

section RichardsonModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Three-level `(h, h / 2, h / 4)` Richardson extrapolation eliminating `h ^ 2` and `h ^ 3`
errors. -/
def richardsonExtrapolate23 (Φ : ℝ → E) (h : ℝ) : E :=
  (1 / 21 : ℝ) • ((32 : ℝ) • Φ (h / 4) - (12 : ℝ) • Φ (h / 2) + Φ h)
/-- Definitional unfolding of `NumericalAnalysis.richardsonExtrapolate23`. -/
lemma richardsonExtrapolate23_def (Φ : ℝ → E) (h : ℝ) :
    richardsonExtrapolate23 Φ h =
      (1 / 21 : ℝ) • ((32 : ℝ) • Φ (h / 4) - (12 : ℝ) • Φ (h / 2) + Φ h) := rfl
@[simp, grind =] theorem richardsonExtrapolate23_zero (Φ : ℝ → E) :
    richardsonExtrapolate23 Φ 0 = Φ 0 := by rw [richardsonExtrapolate23_def]; norm_num; module
@[simp] theorem richardsonExtrapolate23_const (c : E) (h : ℝ) :
    richardsonExtrapolate23 (fun _ ↦ c) h = c := by rw [richardsonExtrapolate23_def]; module

/-- Pointwise additivity of `richardsonExtrapolate23`. -/
theorem richardsonExtrapolate23_add (Φ Ψ : ℝ → E) (h : ℝ) :
    richardsonExtrapolate23 (fun τ ↦ Φ τ + Ψ τ) h =
      richardsonExtrapolate23 Φ h + richardsonExtrapolate23 Ψ h := by
  simp only [richardsonExtrapolate23_def, smul_add, smul_sub]; module
/-- Pointwise subtraction linearity of `richardsonExtrapolate23`. -/
theorem richardsonExtrapolate23_sub (Φ Ψ : ℝ → E) (h : ℝ) :
    richardsonExtrapolate23 (fun τ ↦ Φ τ - Ψ τ) h =
      richardsonExtrapolate23 Φ h - richardsonExtrapolate23 Ψ h := by
  simp only [richardsonExtrapolate23_def, smul_add, smul_sub]; module
/-- Exact simultaneous elimination of constant, `h ^ 2`, and `h ^ 3` terms. -/
@[simp] theorem richardsonExtrapolate23_quad_cubic (u₀ c₂ c₃ : E) (h : ℝ) :
    richardsonExtrapolate23 (fun τ ↦ u₀ + τ ^ 2 • c₂ + τ ^ 3 • c₃) h = u₀ := by
  rw [richardsonExtrapolate23_def]; simp only [smul_add, smul_sub, smul_smul]; module
/-- Exact evaluation of `richardsonExtrapolate23` on a pure quartic term `τ ↦ τ ^ 4 • c₄`. -/
@[simp] theorem richardsonExtrapolate23_quartic (c₄ : E) (h : ℝ) :
    richardsonExtrapolate23 (fun τ ↦ τ ^ 4 • c₄) h = (1 / 56 : ℝ) • (h ^ 4 • c₄) := by
  rw [richardsonExtrapolate23_def]; simp only [smul_smul]; module
/-- Quartic order barrier: for `c₄ ≠ 0` and `h ≠ 0`, `τ ↦ τ ^ 4 • c₄` is not annihilated. -/
theorem richardsonExtrapolate23_quartic_ne_zero {c₄ : E} {h : ℝ} (hc₄ : c₄ ≠ 0) (hh : h ≠ 0) :
    richardsonExtrapolate23 (fun τ ↦ τ ^ 4 • c₄) h ≠ 0 := by
  rw [richardsonExtrapolate23_quartic, smul_smul]
  exact smul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hh)) hc₄
end RichardsonModule

/-- On any nontrivial real vector space `E`, for `h ≠ 0`, some quartic mode `τ ^ 4 • c₄`
survives. -/
theorem exists_richardsonExtrapolate23_quartic_ne_zero (E : Type*) [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] {h : ℝ} (hh : h ≠ 0) :
    ∃ c₄ : E, richardsonExtrapolate23 (fun τ ↦ τ ^ 4 • c₄) h ≠ 0 := by
  obtain ⟨c₄, hc₄⟩ := exists_ne (0 : E)
  exact ⟨c₄, richardsonExtrapolate23_quartic_ne_zero hc₄ hh⟩

section RichardsonSeminormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Sharp fourth-order error bound `(5 / 56) * M * |h| ^ 4`** for `richardsonExtrapolate23`. -/
theorem norm_richardsonExtrapolate23_sub_le {Φ : ℝ → E} {u₀ c₂ c₃ : E} {M h : ℝ}
    (hΦ : ∀ τ : ℝ, |τ| ≤ |h| → ‖Φ τ - (u₀ + τ ^ 2 • c₂ + τ ^ 3 • c₃)‖ ≤ M * |τ| ^ 4) :
    ‖richardsonExtrapolate23 Φ h - u₀‖ ≤ (5 / 56 : ℝ) * M * |h| ^ 4 := by
  let R : ℝ → E := fun τ ↦ Φ τ - (u₀ + τ ^ 2 • c₂ + τ ^ 3 • c₃)
  rw [show richardsonExtrapolate23 Φ h - u₀ = richardsonExtrapolate23 R h by
    rw [richardsonExtrapolate23_sub, richardsonExtrapolate23_quad_cubic],
    richardsonExtrapolate23_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖(32 : ℝ) • R (h / 4) - (12 : ℝ) • R (h / 2) + R h‖ ≤
      32 * ‖R (h / 4)‖ + 12 * ‖R (h / 2)‖ + ‖R h‖ := by
    have h1 := (norm_add_le ((32 : ℝ) • R (h / 4) - (12 : ℝ) • R (h / 2)) (R h)).trans
      (add_le_add (norm_sub_le ((32 : ℝ) • R (h / 4)) ((12 : ℝ) • R (h / 2))) le_rfl)
    simpa only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 32),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 12)] using h1
  have hb4 : ‖R (h / 4)‖ ≤ (M / 256) * |h| ^ 4 := by
    have h0 := hΦ (h / 4) (by rw [abs_div, Nat.abs_ofNat]; linarith [abs_nonneg h])
    rw [abs_div, Nat.abs_ofNat] at h0; exact h0.trans_eq (by ring)
  have hb2 : ‖R (h / 2)‖ ≤ (M / 16) * |h| ^ 4 := by
    have h0 := hΦ (h / 2) (by rw [abs_div, Nat.abs_ofNat]; linarith [abs_nonneg h])
    rw [abs_div, Nat.abs_ofNat] at h0; exact h0.trans_eq (by ring)
  have hb1 : ‖R h‖ ≤ M * |h| ^ 4 := hΦ h le_rfl
  linarith
end RichardsonSeminormed
end NumericalAnalysis

end
