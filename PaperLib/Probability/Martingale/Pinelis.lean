module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Concentration
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Pinelis' Exponential Martingale Inequality in `(2, D)`-Smooth Banach and Hilbert Spaces

This module develops Pinelis' (1994) exponential supermartingale and maximal concentration
inequalities for discrete-time martingales taking values in `(2, D)`-smooth real Banach spaces
and real inner product spaces:

1. **`(2, D)`-smooth Banach spaces** (`MeasureTheory.IsTwoSmooth`,
   `MeasureTheory.isTwoSmooth_def`, `MeasureTheory.isTwoSmooth_iff`,
   `MeasureTheory.IsTwoSmooth.nonneg`, `MeasureTheory.IsTwoSmooth.one_le`,
   `MeasureTheory.InnerProductSpace.isTwoSmooth`): parallelogram-type smoothness of the squared
   norm, lower bound `1 ≤ D` on nontrivial spaces, and `(2, 1)`-smoothness of every real inner
   product space.
2. **Analytic hyperbolic and exponential bounds** (`MeasureTheory.cosh_le_exp_sq_half`,
   `MeasureTheory.exp_le_two_mul_cosh`): Gaussian majorization `Real.cosh t ≤ Real.exp (t ^ 2 / 2)`
   and symmetric exponential domination `Real.exp t ≤ 2 * Real.cosh t`.
3. **Quadratic support, Fréchet differentiability, and hyperbolic cosine increment inequality**
   (`MeasureTheory.IsTwoSmooth.hasFDerivAt_half_norm_sq`,
   `MeasureTheory.IsTwoSmooth.opNorm_fderiv_half_norm_sq_le`,
   `MeasureTheory.IsTwoSmooth.norm_add_sq_le`,
   `MeasureTheory.IsTwoSmooth.norm_fderiv_half_norm_sq_sub_le`,
   `MeasureTheory.IsTwoSmooth.continuous_fderiv_half_norm_sq`,
   `MeasureTheory.IsTwoSmooth.cosh_norm_add_le`): Hahn–Banach construction and Lipschitz
   continuity of the Fréchet derivative `L_x = fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x`,
   sharp quadratic upper bound `‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * L_x y + D ^ 2 * ‖y‖ ^ 2`, and the
   power-series convex-combination bound on `Real.cosh (lam * ‖x + y‖)`.
4. **Pinelis' exponential supermartingale** (`MeasureTheory.pinelisExpProcess`,
   `MeasureTheory.pinelisExpProcess_def`, `MeasureTheory.pinelisExpProcess_apply`,
   `MeasureTheory.pinelisExpProcess_nonneg`, `MeasureTheory.pinelisExpProcess_zero_of_eq_zero`,
   `MeasureTheory.integral_pinelisExpProcess_zero`,
   `MeasureTheory.Supermartingale.pinelisExpProcess`,
   `MeasureTheory.Supermartingale.integral_pinelisExpProcess_le_one`): for a martingale `M` in a
   `(2, D)`-smooth space with `M 0 =ᵐ[μ] 0` and `‖M (k + 1) - M k‖ ≤ b k` a.s., the process
   `Real.cosh (lam * ‖M n ω‖) * Real.exp (-(lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k < n, b k ^ 2)` is a
   nonnegative supermartingale with unit initial expectation.
5. **Pinelis' maximal concentration inequalities**
   (`MeasureTheory.Martingale.measureReal_exists_norm_ge_le_of_isTwoSmooth`,
   `MeasureTheory.Martingale.ae_bddAbove_norm_of_summable_bound`,
   `MeasureTheory.Martingale.measureReal_iSup_norm_ge_le_of_isTwoSmooth`,
   `MeasureTheory.Martingale.measureReal_exists_le_norm_ge_le_of_isTwoSmooth`,
   `MeasureTheory.Martingale.measureReal_exists_norm_ge_le_of_innerProductSpace`,
   `MeasureTheory.Martingale.measureReal_iSup_norm_ge_le_of_innerProductSpace`,
   `MeasureTheory.Martingale.measureReal_iSup_norm_gt_quantile_le_of_innerProductSpace`,
   `MeasureTheory.Martingale.measureReal_exists_le_norm_ge_le_of_innerProductSpace`): anytime-valid
   and finite-horizon sub-Gaussian norm tail bounds and quantile concentration in `(2, D)`-smooth
   Banach spaces and Hilbert spaces via Ville's maximal inequality.
6. **Nontriviality and sharpness witnesses**
   (`MeasureTheory.exists_nontrivial_martingale_pinelis_tight`,
   `MeasureTheory.exists_not_isTwoSmooth_l1_fin_two`): fair-coin martingale witness on `Bool` /
   `EuclideanSpace ℝ (Fin 2)` and failure of `(2, D)`-smoothness on `ℓ¹(Fin 2)`.

## Main declarations

* `MeasureTheory.IsTwoSmooth`, `MeasureTheory.isTwoSmooth_def`, `MeasureTheory.isTwoSmooth_iff`,
  `MeasureTheory.IsTwoSmooth.nonneg`, `MeasureTheory.IsTwoSmooth.one_le`,
  `MeasureTheory.InnerProductSpace.isTwoSmooth`.
* `MeasureTheory.cosh_le_exp_sq_half`, `MeasureTheory.exp_le_two_mul_cosh`.
* `MeasureTheory.IsTwoSmooth.hasFDerivAt_half_norm_sq`,
  `MeasureTheory.IsTwoSmooth.opNorm_fderiv_half_norm_sq_le`,
  `MeasureTheory.IsTwoSmooth.norm_add_sq_le`,
  `MeasureTheory.IsTwoSmooth.norm_fderiv_half_norm_sq_sub_le`,
  `MeasureTheory.IsTwoSmooth.continuous_fderiv_half_norm_sq`,
  `MeasureTheory.IsTwoSmooth.cosh_norm_add_le`.
* `MeasureTheory.pinelisExpProcess`, `MeasureTheory.pinelisExpProcess_def`,
  `MeasureTheory.pinelisExpProcess_apply`, `MeasureTheory.pinelisExpProcess_nonneg`,
  `MeasureTheory.pinelisExpProcess_zero_of_eq_zero`,
  `MeasureTheory.integral_pinelisExpProcess_zero`,
  `MeasureTheory.Supermartingale.pinelisExpProcess`,
  `MeasureTheory.Supermartingale.integral_pinelisExpProcess_le_one`.
* `MeasureTheory.Martingale.measureReal_exists_norm_ge_le_of_isTwoSmooth`,
  `MeasureTheory.Martingale.ae_bddAbove_norm_of_summable_bound`,
  `MeasureTheory.Martingale.measureReal_iSup_norm_ge_le_of_isTwoSmooth`,
  `MeasureTheory.Martingale.measureReal_exists_le_norm_ge_le_of_isTwoSmooth`,
  `MeasureTheory.Martingale.measureReal_exists_norm_ge_le_of_innerProductSpace`,
  `MeasureTheory.Martingale.measureReal_iSup_norm_ge_le_of_innerProductSpace`,
  `MeasureTheory.Martingale.measureReal_iSup_norm_gt_quantile_le_of_innerProductSpace`,
  `MeasureTheory.Martingale.measureReal_exists_le_norm_ge_le_of_innerProductSpace`.
* `MeasureTheory.exists_nontrivial_martingale_pinelis_tight`,
  `MeasureTheory.exists_not_isTwoSmooth_l1_fin_two`.
-/

public section

noncomputable section

open Filter Finset Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### `(2, D)`-smooth Banach spaces -/

section TwoSmooth

/-- A real normed space `X` is `(2, D)`-smooth (with smoothness constant `D ≥ 0`) if
`‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2` for all `x, y : X`. -/
@[expose] def IsTwoSmooth (X : Type*) [NormedAddCommGroup X] (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2

/-- Definitional characterization of `(2, D)`-smoothness `MeasureTheory.IsTwoSmooth`. -/
theorem isTwoSmooth_def (X : Type*) [NormedAddCommGroup X] (D : ℝ) :
    IsTwoSmooth X D ↔
      0 ≤ D ∧ ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2 :=
  Iff.rfl

/-- Simplification lemma unfolding `(2, D)`-smoothness `MeasureTheory.IsTwoSmooth`. -/
@[simp, grind =]
theorem isTwoSmooth_iff (X : Type*) [NormedAddCommGroup X] (D : ℝ) :
    IsTwoSmooth X D ↔
      0 ≤ D ∧ ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2 :=
  Iff.rfl

/-- The smoothness constant `D` of a `(2, D)`-smooth normed space is nonnegative. -/
theorem IsTwoSmooth.nonneg {X : Type*} [NormedAddCommGroup X] {D : ℝ}
    (h : IsTwoSmooth X D) : 0 ≤ D :=
  h.1

/-- On any nontrivial `(2, D)`-smooth normed space, the smoothness constant satisfies `1 ≤ D`. -/
theorem IsTwoSmooth.one_le {X : Type*} [NormedAddCommGroup X] [Nontrivial X]
    {D : ℝ} (h : IsTwoSmooth X D) : 1 ≤ D := by
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  have hxy := h.2 0 y
  simp only [zero_add, zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add] at hxy
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hD_sq : 1 ≤ D ^ 2 := by nlinarith
  nlinarith [h.1]

/-- Every real inner product space is `(2, 1)`-smooth by the parallelogram identity. -/
theorem InnerProductSpace.isTwoSmooth (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsTwoSmooth E 1 := by
  refine ⟨zero_le_one, fun x y ↦ ?_⟩
  have hpar := parallelogram_law_with_norm ℝ x y
  linarith

end TwoSmooth

/-! ### Analytic hyperbolic and exponential inequalities -/

section AnalyticHelpers

/-- Gaussian upper bound for the hyperbolic cosine: `Real.cosh t ≤ Real.exp (t ^ 2 / 2)` for all
`t : ℝ`. -/
theorem cosh_le_exp_sq_half (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq t

/-- Symmetric exponential domination: `Real.exp t ≤ 2 * Real.cosh t` for all `t : ℝ`. -/
theorem exp_le_two_mul_cosh (t : ℝ) : Real.exp t ≤ 2 * Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

end AnalyticHelpers

/-! ### Quadratic support, Fréchet differentiability, and hyperbolic cosine increment bound -/

section SmoothCalculus

private def halfNormSq {X : Type*} [NormedAddCommGroup X] (x : X) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

private lemma exists_support_clm_of_isTwoSmooth {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x : X) :
    ∃ L : X →L[ℝ] ℝ, ‖L‖ ≤ ‖x‖ ∧
      ∀ v : X, 0 ≤ halfNormSq (x + v) - halfNormSq x - L v ∧
        halfNormSq (x + v) - halfNormSq x - L v ≤ D ^ 2 * ‖v‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, by simp, fun v ↦ ?_⟩
    simp only [halfNormSq, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, zero_apply]
    refine ⟨by positivity, ?_⟩
    have h0v := hX.2 0 v
    simp only [zero_add, zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add] at h0v
    nlinarith [sq_nonneg D, sq_nonneg ‖v‖]
  · obtain ⟨u, hu_norm, hu_x⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    have hu_x' : u x = ‖x‖ := by simpa using hu_x
    let L : X →L[ℝ] ℝ := ‖x‖ • u
    have hL_norm : ‖L‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), hu_norm, mul_one]
    have hlow : ∀ v : X, ‖x‖ ^ 2 + 2 * L v ≤ ‖x + v‖ ^ 2 := fun v ↦ by
      have habs : |‖x‖ + u v| ≤ ‖x + v‖ := by
        rw [← hu_x', ← map_add]
        exact (Real.norm_eq_abs _).symm.trans_le
          ((u.le_opNorm (x + v)).trans_eq (by rw [hu_norm, one_mul]))
      have hsq : (‖x‖ + u v) ^ 2 ≤ ‖x + v‖ ^ 2 := by
        nlinarith [sq_abs (‖x‖ + u v), abs_nonneg (‖x‖ + u v), norm_nonneg (x + v)]
      have hLv : L v = ‖x‖ * u v := rfl
      nlinarith [sq_nonneg (u v)]
    refine ⟨L, hL_norm, fun v ↦ ?_⟩
    have h1 : ‖x‖ ^ 2 + 2 * L v ≤ ‖x + v‖ ^ 2 := hlow v
    have h2 : ‖x‖ ^ 2 - 2 * L v ≤ ‖x - v‖ ^ 2 := by
      have h := hlow (-v)
      rw [map_neg, ← sub_eq_add_neg] at h
      linarith
    have hsm := hX.2 x v
    simp only [halfNormSq]
    constructor <;> linarith

private lemma hasFDerivAt_halfNormSq_of_support {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x : X) :
    HasFDerivAt (halfNormSq (X := X))
      (Classical.choose (exists_support_clm_of_isTwoSmooth hX x)) x := by
  let L := Classical.choose (exists_support_clm_of_isTwoSmooth hX x)
  have hspec := Classical.choose_spec (exists_support_clm_of_isTwoSmooth hX x)
  rw [hasFDerivAt_iff_tendsto]
  have hbound : ∀ x' : X, ‖x' - x‖⁻¹ * ‖halfNormSq x' - halfNormSq x - L (x' - x)‖ ≤
      D ^ 2 * ‖x' - x‖ := fun x' ↦ by
    obtain ⟨hlo, hhi⟩ := hspec.2 (x' - x)
    have hadd : x + (x' - x) = x' := add_sub_cancel x x'
    rw [hadd] at hlo hhi
    have hnorm : ‖halfNormSq x' - halfNormSq x - L (x' - x)‖ ≤ D ^ 2 * ‖x' - x‖ ^ 2 := by
      rw [Real.norm_of_nonneg hlo]
      exact hhi
    by_cases h0 : ‖x' - x‖ = 0
    · simp [h0]
    · calc ‖x' - x‖⁻¹ * ‖halfNormSq x' - halfNormSq x - L (x' - x)‖
          ≤ ‖x' - x‖⁻¹ * (D ^ 2 * ‖x' - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (norm_nonneg _))
        _ = D ^ 2 * ‖x' - x‖ := by field_simp
  have htend : Tendsto (fun x' : X ↦ D ^ 2 * ‖x' - x‖) (nhds x) (nhds 0) := by
    have hc : Continuous (fun x' : X ↦ D ^ 2 * ‖x' - x‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hbound)

private lemma fderiv_halfNormSq_spec {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x : X) :
    ‖fderiv ℝ (halfNormSq (X := X)) x‖ ≤ ‖x‖ ∧
      ∀ v : X, 0 ≤ halfNormSq (x + v) - halfNormSq x - fderiv ℝ (halfNormSq (X := X)) x v ∧
        halfNormSq (x + v) - halfNormSq x - fderiv ℝ (halfNormSq (X := X)) x v ≤
          D ^ 2 * ‖v‖ ^ 2 := by
  have h := hasFDerivAt_halfNormSq_of_support hX x
  rw [h.fderiv]
  exact Classical.choose_spec (exists_support_clm_of_isTwoSmooth hX x)

/-- Fréchet differentiability of `fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2` on any `(2, D)`-smooth
real normed space `X`. -/
theorem IsTwoSmooth.hasFDerivAt_half_norm_sq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x : X) :
    HasFDerivAt (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x) x := by
  have h := hasFDerivAt_halfNormSq_of_support hX x
  change HasFDerivAt (halfNormSq (X := X)) (fderiv ℝ (halfNormSq (X := X)) x) x
  rwa [h.fderiv]

/-- Operator-norm bound on the Fréchet derivative of `fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2` on any
`(2, D)`-smooth real normed space `X`: `‖fderiv ℝ (fun z ↦ (1 / 2) * ‖z‖ ^ 2) x‖ ≤ ‖x‖`. -/
theorem IsTwoSmooth.opNorm_fderiv_half_norm_sq_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x : X) :
    ‖fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x‖ ≤ ‖x‖ :=
  (fderiv_halfNormSq_spec hX x).1

private lemma geom_half_sum_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Sharp quadratic upper bound for `(2, D)`-smooth real normed spaces:
`‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * fderiv ℝ (fun z ↦ (1 / 2) * ‖z‖ ^ 2) x y + D ^ 2 * ‖y‖ ^ 2`. -/
theorem IsTwoSmooth.norm_add_sq_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x y : X) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 +
      2 * fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y + D ^ 2 * ‖y‖ ^ 2 := by
  let L := fderiv ℝ (halfNormSq (X := X)) x
  have hspec := (fderiv_halfNormSq_spec hX x).2
  let g : X → ℝ := fun v ↦ halfNormSq (x + v) - halfNormSq x - L v
  have hnorm_half : ∀ k : ℕ, ∀ w : X, ‖(1 / 2 : ℝ) ^ k • w‖ ^ 2 = (1 / 4 : ℝ) ^ k * ‖w‖ ^ 2 :=
    fun k w ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, mul_comm k 2,
        pow_mul]
      norm_num
  have hstep : ∀ w : X, g w ≤ 2 * g ((1 / 2 : ℝ) • w) + (1 / 4 : ℝ) * D ^ 2 * ‖w‖ ^ 2 := by
    intro w
    let v : X := (1 / 2 : ℝ) • w
    have hsm := hX.2 (x + v) v
    have hp : (x + v) + v = x + w := by
      dsimp only [v]
      rw [add_assoc, ← add_smul]
      norm_num
    have hm : (x + v) - v = x := add_sub_cancel_right x v
    have hnv : ‖v‖ ^ 2 = (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
      simpa only [v, pow_one] using hnorm_half 1 w
    have hLw : L w = 2 * L v := by
      dsimp only [v]
      rw [map_smul, smul_eq_mul]
      ring
    rw [hp, hm, hnv] at hsm
    simp only [g, halfNormSq]
    linarith
  have hind : ∀ n : ℕ, ∀ w : X,
      g w ≤ 2 ^ n * g ((1 / 2 : ℝ) ^ n • w) +
        (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2)) * D ^ 2 * ‖w‖ ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro w
      simp
    | succ k ih =>
      intro w
      have h1 := ih w
      have h2 := hstep ((1 / 2 : ℝ) ^ k • w)
      have hsm_eq : (1 / 2 : ℝ) • ((1 / 2 : ℝ) ^ k • w) = (1 / 2 : ℝ) ^ (k + 1) • w := by
        rw [smul_smul, pow_succ']
      rw [hsm_eq, hnorm_half k w] at h2
      have h24 : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      have hpow : (2 : ℝ) ^ k * ((1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k)) = (1 / 2 : ℝ) ^ (k + 2) := by
        rw [mul_left_comm, ← mul_pow, h24, pow_add]
        ring
      have hmul : (2 : ℝ) ^ k * (2 * g ((1 / 2 : ℝ) ^ (k + 1) • w) +
          (1 / 4 : ℝ) * D ^ 2 * ((1 / 4 : ℝ) ^ k * ‖w‖ ^ 2)) =
          2 ^ (k + 1) * g ((1 / 2 : ℝ) ^ (k + 1) • w) +
          (1 / 2 : ℝ) ^ (k + 2) * D ^ 2 * ‖w‖ ^ 2 := by
        calc (2 : ℝ) ^ k * (2 * g ((1 / 2 : ℝ) ^ (k + 1) • w) +
              (1 / 4 : ℝ) * D ^ 2 * ((1 / 4 : ℝ) ^ k * ‖w‖ ^ 2))
            = 2 ^ (k + 1) * g ((1 / 2 : ℝ) ^ (k + 1) • w) +
                ((2 : ℝ) ^ k * ((1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k))) * D ^ 2 * ‖w‖ ^ 2 := by ring
          _ = 2 ^ (k + 1) * g ((1 / 2 : ℝ) ^ (k + 1) • w) +
                (1 / 2 : ℝ) ^ (k + 2) * D ^ 2 * ‖w‖ ^ 2 := by rw [hpow]
      have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ k)
      rw [Finset.sum_range_succ (fun j ↦ (1 / 2 : ℝ) ^ (j + 2)) k]
      linarith [h1, h2', hmul]
  have hlim_le : ∀ n : ℕ,
      g y ≤ (1 / 2 : ℝ) ^ n * D ^ 2 * ‖y‖ ^ 2 + (1 / 2 : ℝ) * D ^ 2 * ‖y‖ ^ 2 := fun n ↦ by
    have h1 := hind n y
    have h2 : g ((1 / 2 : ℝ) ^ n • y) ≤ D ^ 2 * ‖(1 / 2 : ℝ) ^ n • y‖ ^ 2 :=
      (hspec ((1 / 2 : ℝ) ^ n • y)).2
    rw [hnorm_half n y] at h2
    have h2' : 2 ^ n * g ((1 / 2 : ℝ) ^ n • y) ≤ (1 / 2 : ℝ) ^ n * D ^ 2 * ‖y‖ ^ 2 := by
      calc (2 : ℝ) ^ n * g ((1 / 2 : ℝ) ^ n • y)
          ≤ 2 ^ n * (D ^ 2 * ((1 / 4 : ℝ) ^ n * ‖y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) * D ^ 2 * ‖y‖ ^ 2 := by ring
        _ = (1 / 2 : ℝ) ^ n * D ^ 2 * ‖y‖ ^ 2 := by rw [← mul_pow]; norm_num
    have hsum_le : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 := by
      rw [geom_half_sum_eq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hsum_mul : (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2)) * D ^ 2 * ‖y‖ ^ 2 ≤
        (1 / 2 : ℝ) * D ^ 2 * ‖y‖ ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
    linarith
  have htend : Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * D ^ 2 * ‖y‖ ^ 2 + (1 / 2 : ℝ) * D ^ 2 * ‖y‖ ^ 2)
      atTop (nhds ((1 / 2 : ℝ) * D ^ 2 * ‖y‖ ^ 2)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul, zero_add] using
      ((hpow.mul_const (D ^ 2)).mul_const (‖y‖ ^ 2)).add_const ((1 / 2 : ℝ) * D ^ 2 * ‖y‖ ^ 2)
  have hgy : g y ≤ (1 / 2 : ℝ) * D ^ 2 * ‖y‖ ^ 2 := ge_of_tendsto' htend hlim_le
  have hL_eq : L = fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x := rfl
  dsimp only [g, halfNormSq] at hgy
  rw [hL_eq] at hgy
  linarith

/-- Quantitative `6 * D ^ 2`-Lipschitz continuity of the Fréchet derivative map
`x ↦ fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x` on any `(2, D)`-smooth real normed space:
`‖L_{x₁} - L_{x₂}‖ ≤ 6 * D ^ 2 * ‖x₁ - x₂‖`. -/
theorem IsTwoSmooth.norm_fderiv_half_norm_sq_sub_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x₁ x₂ : X) :
    ‖fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x₁ -
      fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x₂‖ ≤ 6 * D ^ 2 * ‖x₁ - x₂‖ := by
  let L : X → (X →L[ℝ] ℝ) := fun x ↦ fderiv ℝ (halfNormSq (X := X)) x
  change ‖L x₁ - L x₂‖ ≤ 6 * D ^ 2 * ‖x₁ - x₂‖
  have hspec : ∀ x v : X, 0 ≤ halfNormSq (x + v) - halfNormSq x - L x v ∧
      halfNormSq (x + v) - halfNormSq x - L x v ≤ D ^ 2 * ‖v‖ ^ 2 :=
    fun x ↦ (fderiv_halfNormSq_spec hX x).2
  by_cases hx : x₁ = x₂
  · subst hx
    simp
  · set r : ℝ := ‖x₂ - x₁‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))
    have hunit : ∀ u : X, ‖u‖ ≤ 1 → |(L x₁ - L x₂) u| ≤ 6 * D ^ 2 * r := fun u hu ↦ by
      set v : X := r • u
      have hnv : ‖v‖ ≤ r := by
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hu
      have hnv2 : ‖x₂ - x₁ + v‖ ≤ 2 * r := by
        calc ‖x₂ - x₁ + v‖ ≤ ‖x₂ - x₁‖ + ‖v‖ := norm_add_le _ _
          _ ≤ r + r := add_le_add le_rfl hnv
          _ = 2 * r := by ring
      obtain ⟨h2_lo, h2_hi⟩ := hspec x₂ v
      obtain ⟨h1v_lo, h1v_hi⟩ := hspec x₁ (x₂ - x₁ + v)
      obtain ⟨h1_lo, h1_hi⟩ := hspec x₁ (x₂ - x₁)
      have hadd_eq : x₁ + (x₂ - x₁ + v) = x₂ + v := by abel
      have hadd_eq2 : x₁ + (x₂ - x₁) = x₂ := add_sub_cancel x₁ x₂
      rw [hadd_eq] at h1v_lo h1v_hi
      rw [hadd_eq2] at h1_lo h1_hi
      have hL_diff : L x₁ v - L x₂ v =
          (halfNormSq (x₂ + v) - halfNormSq x₂ - L x₂ v) -
            (halfNormSq (x₂ + v) - halfNormSq x₁ - L x₁ (x₂ - x₁ + v)) +
            (halfNormSq x₂ - halfNormSq x₁ - L x₁ (x₂ - x₁)) := by
        have hlin : L x₁ (x₂ - x₁ + v) = L x₁ (x₂ - x₁) + L x₁ v := map_add _ _ _
        linarith
      have hsq1 : D ^ 2 * ‖v‖ ^ 2 ≤ D ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnv 2) (sq_nonneg D)
      have hsq2 : D ^ 2 * ‖x₂ - x₁ + v‖ ^ 2 ≤ 4 * D ^ 2 * r ^ 2 := by
        calc D ^ 2 * ‖x₂ - x₁ + v‖ ^ 2
            ≤ D ^ 2 * (2 * r) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnv2 2) (sq_nonneg D)
          _ = 4 * D ^ 2 * r ^ 2 := by ring
      have habs_v : |L x₁ v - L x₂ v| ≤ 6 * D ^ 2 * r ^ 2 := by
        rw [hL_diff, abs_le]
        constructor <;> linarith
      have hscale : L x₁ v - L x₂ v = r * (L x₁ - L x₂) u := by
        simp only [v, sub_apply, map_smul, smul_eq_mul]
        ring
      rw [hscale, abs_mul, abs_of_pos hr] at habs_v
      have hdiv := div_le_div_of_nonneg_right habs_v hr.le
      have hcancel1 : r * |(L x₁ - L x₂) u| / r = |(L x₁ - L x₂) u| := by field_simp
      have hcancel2 : 6 * D ^ 2 * r ^ 2 / r = 6 * D ^ 2 * r := by field_simp
      rwa [hcancel1, hcancel2] at hdiv
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hnorm1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hu' := hunit (‖u‖⁻¹ • u) hnorm1
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hu_pos.le)] at hu'
      have hmul := mul_le_mul_of_nonneg_right hu' hu_pos.le
      rw [mul_assoc, mul_comm |(L x₁ - L x₂) u| ‖u‖, ← mul_assoc, inv_mul_cancel₀ hu_pos.ne',
        one_mul] at hmul
      rw [Real.norm_eq_abs]
      simpa only [r, norm_sub_rev] using hmul

/-- Continuity (derived from Lipschitz continuity) of the Fréchet derivative map
`x ↦ fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x` on any `(2, D)`-smooth real normed space. -/
theorem IsTwoSmooth.continuous_fderiv_half_norm_sq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) :
    Continuous (fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
  refine (LipschitzWith.of_dist_le_mul (K := (⟨6 * D ^ 2, by positivity⟩ : ℝ≥0))
    fun x₁ x₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact hX.norm_fderiv_half_norm_sq_sub_le x₁ x₂

private lemma cosh_norm_add_le_of_pos {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x y : X)
    {b : ℝ} (hb_pos : 0 < b) (hy : ‖y‖ ≤ b) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * (max D 1 * b)) +
        (@ite ℝ (x = 0) (Classical.propDecidable _) 0
          (Real.sinh (lam * ‖x‖) * Real.sinh (lam * (max D 1 * b)) /
            (max D 1 * b * ‖x‖))) *
          fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y := by
  classical
  let L := fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x
  let D_star : ℝ := max D 1
  let b' : ℝ := D_star * b
  have hD_star_ge : 1 ≤ D_star := le_max_right D 1
  have hb'_pos : 0 < b' := mul_pos (lt_of_lt_of_le zero_lt_one hD_star_ge) hb_pos
  have hb_le_b' : b ≤ b' := le_mul_of_one_le_left hb_pos.le hD_star_ge
  have hD_sq_le : D ^ 2 * ‖y‖ ^ 2 ≤ b' ^ 2 := by
    have hD_le : D ≤ D_star := le_max_left D 1
    have h1 : D ^ 2 ≤ D_star ^ 2 := sq_le_sq' (by linarith [hX.1]) hD_le
    have h2 : ‖y‖ ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
    calc D ^ 2 * ‖y‖ ^ 2 ≤ D_star ^ 2 * b ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = b' ^ 2 := by dsimp only [b']; ring
  let α : ℝ := if x = 0 then 0 else L y / ‖x‖
  have hα_abs : |α| ≤ b' := by
    by_cases hx : x = 0
    · simp only [α, hx, ↓reduceIte, abs_zero]
      exact hb'_pos.le
    · simp only [α, hx, ↓reduceIte, abs_div, abs_of_pos (norm_pos_iff.mpr hx)]
      have hLy : |L y| ≤ ‖x‖ * b := by
        calc |L y| = ‖L y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
          _ ≤ ‖x‖ * b := mul_le_mul (hX.opNorm_fderiv_half_norm_sq_le x) hy
              (norm_nonneg y) (norm_nonneg x)
      rw [div_le_iff₀ (norm_pos_iff.mpr hx)]
      calc |L y| ≤ ‖x‖ * b := hLy
        _ ≤ ‖x‖ * b' := mul_le_mul_of_nonneg_left hb_le_b' (norm_nonneg x)
        _ = b' * ‖x‖ := mul_comm _ _
  have hα_bounds : -b' ≤ α ∧ α ≤ b' := abs_le.mp hα_abs
  let p₁ : ℝ := (b' + α) / (2 * b')
  let p₂ : ℝ := (b' - α) / (2 * b')
  have hp₁ : 0 ≤ p₁ := div_nonneg (by linarith [hα_bounds.1]) (by linarith)
  have hp₂ : 0 ≤ p₂ := div_nonneg (by linarith [hα_bounds.2]) (by linarith)
  have hp_sum : p₁ + p₂ = 1 := by
    dsimp only [p₁, p₂]
    field_simp
    ring
  have hα_norm : α * ‖x‖ = L y := by
    by_cases hx : x = 0
    · have hL0 : L = 0 := by
        rw [← norm_le_zero_iff]
        simpa only [L, hx, norm_zero] using hX.opNorm_fderiv_half_norm_sq_le 0
      simp [α, hx, hL0]
    · simp only [α, hx, ↓reduceIte]
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
  have hquad_eq : p₁ * (‖x‖ + b') ^ 2 + p₂ * (‖x‖ - b') ^ 2 = ‖x‖ ^ 2 + 2 * L y + b' ^ 2 := by
    rw [← hα_norm]
    dsimp only [p₁, p₂]
    field_simp
    ring
  have hquad_le : ‖x + y‖ ^ 2 ≤ p₁ * (‖x‖ + b') ^ 2 + p₂ * (‖x‖ - b') ^ 2 := by
    rw [hquad_eq]
    linarith [hX.norm_add_sq_le x y]
  have hterm : ∀ m : ℕ,
      (lam * ‖x + y‖) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤
        p₁ * ((lam * (‖x‖ + b')) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) +
          p₂ * ((lam * (‖x‖ - b')) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := fun m ↦ by
    have hpow1 : (‖x + y‖ ^ 2) ^ m ≤ (p₁ * (‖x‖ + b') ^ 2 + p₂ * (‖x‖ - b') ^ 2) ^ m :=
      pow_le_pow_left₀ (sq_nonneg _) hquad_le m
    have hpow2 : (p₁ * (‖x‖ + b') ^ 2 + p₂ * (‖x‖ - b') ^ 2) ^ m ≤
        p₁ * ((‖x‖ + b') ^ 2) ^ m + p₂ * ((‖x‖ - b') ^ 2) ^ m := by
      simpa only [smul_eq_mul] using
        (convexOn_pow m).2 (Set.mem_Ici.mpr (sq_nonneg (‖x‖ + b')))
          (Set.mem_Ici.mpr (sq_nonneg (‖x‖ - b'))) hp₁ hp₂ hp_sum
    have hpow : ‖x + y‖ ^ (2 * m) ≤
        p₁ * (‖x‖ + b') ^ (2 * m) + p₂ * (‖x‖ - b') ^ (2 * m) := by
      simpa only [← pow_mul, mul_comm 2 m] using hpow1.trans hpow2
    have hfac : 0 ≤ lam ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hfac
    have hrew1 : lam ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * ‖x + y‖ ^ (2 * m) =
        (lam * ‖x + y‖) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
      rw [mul_pow]
      ring
    have hrew2 : lam ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) *
        (p₁ * (‖x‖ + b') ^ (2 * m) + p₂ * (‖x‖ - b') ^ (2 * m)) =
        p₁ * ((lam * (‖x‖ + b')) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) +
          p₂ * ((lam * (‖x‖ - b')) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
      rw [mul_pow, mul_pow]
      ring
    rwa [hrew1, hrew2] at hmul
  have hsum := hasSum_le hterm (Real.hasSum_cosh (lam * ‖x + y‖))
    (((Real.hasSum_cosh (lam * (‖x‖ + b'))).mul_left p₁).add
      ((Real.hasSum_cosh (lam * (‖x‖ - b'))).mul_left p₂))
  have hcosh_id : p₁ * Real.cosh (lam * (‖x‖ + b')) + p₂ * Real.cosh (lam * (‖x‖ - b')) =
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * b') +
        (if x = 0 then 0 else Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) * L y := by
    have hadd : lam * (‖x‖ + b') = lam * ‖x‖ + lam * b' := by ring
    have hsub : lam * (‖x‖ - b') = lam * ‖x‖ - lam * b' := by ring
    rw [hadd, hsub, Real.cosh_add, Real.cosh_sub]
    by_cases hx : x = 0
    · have hL0 : L = 0 := by
        rw [← norm_le_zero_iff]
        simpa only [L, hx, norm_zero] using hX.opNorm_fderiv_half_norm_sq_le 0
      simp only [hx, ↓reduceIte, α, p₁, p₂, hL0, zero_apply, mul_zero, add_zero]
      field_simp
      ring
    · simp only [hx, ↓reduceIte, α, p₁, p₂]
      field_simp
      ring
  exact hsum.trans_eq hcosh_id

/-- **Pinelis' single-step hyperbolic cosine bound** in a `(2, D)`-smooth real normed space:
for `lam ≥ 0` and `‖y‖ ≤ b`,
`Real.cosh (lam * ‖x + y‖) ≤ Real.cosh (lam * ‖x‖) * Real.cosh (lam * b') + c * L_x y`,
where `b' = max D 1 * b`, `L_x = fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x`, and
`c = if x = 0 then 0 else Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)`. -/
theorem IsTwoSmooth.cosh_norm_add_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (x y : X)
    {b : ℝ} (hy : ‖y‖ ≤ b) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * (max D 1 * b)) +
        (@ite ℝ (x = 0) (Classical.propDecidable _) 0
          (Real.sinh (lam * ‖x‖) * Real.sinh (lam * (max D 1 * b)) /
            (max D 1 * b * ‖x‖))) *
          fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y := by
  classical
  have hb : 0 ≤ b := (norm_nonneg y).trans hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hy0 : y = 0 := norm_le_zero_iff.mp hy
    subst hy0
    simp
  · exact cosh_norm_add_le_of_pos hX x y hb_pos hy hlam

end SmoothCalculus

/-! ### Pinelis' exponential supermartingale -/

section PinelisSupermartingale

/-- Pinelis' exponential supermartingale process
`Z_n(ω) = Real.cosh (lam * ‖M n ω‖) * Real.exp (-(lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k < n, b k ^ 2)`
associated with smoothness constant `D`, process `M`, increment bounds `b`, and parameter `lam`. -/
@[expose] def pinelisExpProcess {Ω X : Type*} [NormedAddCommGroup X]
    (D : ℝ) (M : ℕ → Ω → X) (b : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.cosh (lam * ‖M n ω‖) *
    Real.exp (-(lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2)

/-- Definitional equation for `MeasureTheory.pinelisExpProcess`. -/
theorem pinelisExpProcess_def {Ω X : Type*} [NormedAddCommGroup X]
    (D : ℝ) (M : ℕ → Ω → X) (b : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    pinelisExpProcess D M b lam n ω =
      Real.cosh (lam * ‖M n ω‖) *
        Real.exp (-(lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2) :=
  rfl

/-- Pointwise evaluation equation for `MeasureTheory.pinelisExpProcess`. -/
@[simp, grind =]
theorem pinelisExpProcess_apply {Ω X : Type*} [NormedAddCommGroup X]
    (D : ℝ) (M : ℕ → Ω → X) (b : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    pinelisExpProcess D M b lam n ω =
      Real.cosh (lam * ‖M n ω‖) *
        Real.exp (-(lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2) :=
  rfl

/-- Pointwise nonnegativity of `MeasureTheory.pinelisExpProcess`. -/
theorem pinelisExpProcess_nonneg {Ω X : Type*} [NormedAddCommGroup X]
    (D : ℝ) (M : ℕ → Ω → X) (b : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ pinelisExpProcess D M b lam n ω :=
  mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le

/-- At time `0`, whenever `M 0 ω = 0`, `MeasureTheory.pinelisExpProcess` equals `1`. -/
theorem pinelisExpProcess_zero_of_eq_zero {Ω X : Type*} [NormedAddCommGroup X]
    (D : ℝ) {M : ℕ → Ω → X} (b : ℕ → ℝ) (lam : ℝ) {ω : Ω} (hM0 : M 0 ω = 0) :
    pinelisExpProcess D M b lam 0 ω = 1 := by
  simp [hM0]

/-- When `M 0 =ᵐ[μ] 0` on a probability space, `MeasureTheory.pinelisExpProcess` has initial
expectation `1`. -/
theorem integral_pinelisExpProcess_zero {Ω X : Type*} [NormedAddCommGroup X]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : ℝ) {M : ℕ → Ω → X} (hM0 : M 0 =ᵐ[μ] 0) (b : ℕ → ℝ) (lam : ℝ) :
    ∫ ω, pinelisExpProcess D M b lam 0 ω ∂μ = 1 := by
  have h0 : pinelisExpProcess D M b lam 0 =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hM0] with ω hω
    exact pinelisExpProcess_zero_of_eq_zero D b lam hω
  rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma ae_norm_le_sum_range {Ω X : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup X] {M : ℕ → Ω → X} (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖M n ω‖ ≤ ∑ k ∈ Finset.range n, b k := by
  induction n with
  | zero =>
    filter_upwards [hM0] with ω hω
    simp [hω]
  | succ k ih =>
    filter_upwards [ih, hb k] with ω h1 h2
    have htri : ‖M (k + 1) ω‖ ≤ ‖M k ω‖ + ‖M (k + 1) ω - M k ω‖ := by
      simpa only [add_sub_cancel] using norm_add_le (M k ω) (M (k + 1) ω - M k ω)
    rw [Finset.sum_range_succ]
    linarith

private lemma continuous_cosh_slope_clm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : ℝ} (hX : IsTwoSmooth X D) (lam b' : ℝ)
    (hlam : 0 ≤ lam) (hb' : 0 ≤ b') :
    Continuous (fun x : X ↦
      @ite (X →L[ℝ] ℝ) (x = 0) (Classical.propDecidable _) 0
        ((Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) •
          fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x)) := by
  classical
  let Φ : X → (X →L[ℝ] ℝ) := fun x ↦
    @ite (X →L[ℝ] ℝ) (x = 0) (Classical.propDecidable _) 0
      ((Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) •
        fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x)
  change Continuous Φ
  rcases eq_or_lt_of_le hb' with rfl | hb'_pos
  · have hzero : Φ = fun _ ↦ (0 : X →L[ℝ] ℝ) := by
      ext x v
      simp [Φ]
    rw [hzero]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hcont0 : ContinuousAt
          (fun x : X ↦ Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / b') 0 :=
        Continuous.continuousAt (by fun_prop)
      have h0_val : Real.sinh (lam * ‖(0 : X)‖) * Real.sinh (lam * b') / b' = 0 := by simp
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff_ball.mp (Metric.tendsto_nhds.mp hcont0 ε hε)
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨δ, hδ, fun x hx_dist ↦ ?_⟩
      have hbound : ‖Φ x - Φ 0‖ ≤ Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / b' := by
        have hΦ0 : Φ 0 = 0 := by simp [Φ]
        rw [hΦ0, sub_zero]
        by_cases hx : x = 0
        · simp [Φ, hx]
        · simp only [Φ, hx, ↓reduceIte, norm_smul, Real.norm_eq_abs]
          have hsinh1 : 0 ≤ Real.sinh (lam * ‖x‖) :=
            Real.sinh_nonneg_iff.mpr (mul_nonneg hlam (norm_nonneg x))
          have hsinh2 : 0 ≤ Real.sinh (lam * b') :=
            Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hb'_pos.le)
          have hden : 0 < b' * ‖x‖ := mul_pos hb'_pos (norm_pos_iff.mpr hx)
          rw [abs_of_nonneg (div_nonneg (mul_nonneg hsinh1 hsinh2) hden.le)]
          calc (Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) *
                ‖fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x‖
              ≤ (Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) * ‖x‖ :=
                mul_le_mul_of_nonneg_left (hX.opNorm_fderiv_half_norm_sq_le x)
                  (div_nonneg (mul_nonneg hsinh1 hsinh2) hden.le)
            _ = Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / b' := by
                have hxne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
                field_simp
      have hdist_val : Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / b' < ε := by
        have hb := hball x hx_dist
        dsimp only at hb
        rw [h0_val, Real.dist_eq, sub_zero] at hb
        exact (le_abs_self _).trans_lt hb
      rw [dist_eq_norm]
      exact hbound.trans_lt hdist_val
    · have hcont_on : ContinuousAt
          (fun x : X ↦ (Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) •
            fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x) x₀ := by
        have hfderiv := hX.continuous_fderiv_half_norm_sq.continuousAt (x := x₀)
        have hden : b' * ‖x₀‖ ≠ 0 := mul_ne_zero hb'_pos.ne' (norm_ne_zero_iff.mpr hx₀)
        have hnum : ContinuousAt (fun x : X ↦ Real.sinh (lam * ‖x‖) * Real.sinh (lam * b')) x₀ :=
          Continuous.continuousAt (by fun_prop)
        have hdenom : ContinuousAt (fun x : X ↦ b' * ‖x‖) x₀ :=
          Continuous.continuousAt (by fun_prop)
        exact (hnum.div hdenom hden).smul hfderiv
      refine hcont_on.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm

/-- **Pinelis' exponential supermartingale theorem**: on a probability space, if `M` is a
martingale taking values in a `(2, D)`-smooth real Banach space `X` with `M 0 =ᵐ[μ] 0` and
bounded increments `‖M (k + 1) - M k‖ ≤ b k` almost surely, then for every `lam ≥ 0`,
`MeasureTheory.pinelisExpProcess D M b lam` is a nonnegative supermartingale with respect to
`(ℱ, μ)`. -/
theorem Supermartingale.pinelisExpProcess
    {Ω X : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D : ℝ} (hX : IsTwoSmooth X D)
    {M : ℕ → Ω → X} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Supermartingale (MeasureTheory.pinelisExpProcess D M b lam) ℱ μ := by
  classical
  let Z := MeasureTheory.pinelisExpProcess D M b lam
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by
    obtain ⟨ω₀, hω₀⟩ := (hb k).exists
    exact (norm_nonneg _).trans hω₀
  have hsum_nn : ∀ k, 0 ≤ ∑ j ∈ Finset.range k, b j :=
    fun k ↦ Finset.sum_nonneg fun j _ ↦ hb_nn j
  have hadp : StronglyAdapted ℱ Z := fun n ↦ by
    have hcont : Continuous (fun x : X ↦ Real.cosh (lam * ‖x‖) *
        Real.exp (-(lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2)) := by fun_prop
    change StronglyMeasurable[ℱ n] (fun ω ↦ Real.cosh (lam * ‖M n ω‖) *
      Real.exp (-(lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2))
    exact hcont.comp_stronglyMeasurable (hM.stronglyMeasurable n)
  have hintZ : ∀ n, Integrable (Z n) μ := fun n ↦ by
    let B_n : ℝ := Real.cosh (lam * ∑ k ∈ Finset.range n, b k)
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable B_n ?_
    filter_upwards [ae_norm_le_sum_range hM0 hb n] with ω hω
    rw [Real.norm_of_nonneg (pinelisExpProcess_nonneg D M b lam n ω), pinelisExpProcess_def]
    have hcosh : Real.cosh (lam * ‖M n ω‖) ≤ B_n := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam (norm_nonneg _)),
        abs_of_nonneg (mul_nonneg hlam (hsum_nn n))]
      exact mul_le_mul_of_nonneg_left hω hlam
    have hexp : Real.exp (-(lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsq_nn : 0 ≤ ∑ k ∈ Finset.range n, b k ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k)
      have hprod : 0 ≤ (lam ^ 2 * max D 1 ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2 := by
        positivity
      linarith
    exact mul_le_of_le_one_right (Real.cosh_pos _).le hexp |>.trans hcosh
  refine supermartingale_nat hadp hintZ fun k ↦ ?_
  let D_star : ℝ := max D 1
  let b' : ℝ := D_star * b k
  have hb' : 0 ≤ b' := mul_nonneg (by positivity) (hb_nn k)
  have hsum_k_nn : 0 ≤ ∑ j ∈ Finset.range k, b j := hsum_nn k
  let E_k : ℝ := Real.exp (-(lam ^ 2 * D_star ^ 2 / 2) * ∑ j ∈ Finset.range k, b j ^ 2)
  let E_k1 : ℝ := Real.exp (-(lam ^ 2 * D_star ^ 2 / 2) * ∑ j ∈ Finset.range (k + 1), b j ^ 2)
  have hE_eq : E_k1 = E_k * Real.exp (-(lam * b') ^ 2 / 2) := by
    dsimp only [E_k1, E_k, b']
    rw [Finset.sum_range_succ, ← Real.exp_add]
    congr 1
    ring
  have hcosh_exp : Real.cosh (lam * b') * Real.exp (-(lam * b') ^ 2 / 2) ≤ 1 := by
    calc Real.cosh (lam * b') * Real.exp (-(lam * b') ^ 2 / 2)
        ≤ Real.exp ((lam * b') ^ 2 / 2) * Real.exp (-(lam * b') ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (cosh_le_exp_sq_half (lam * b')) (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          ring_nf
          exact Real.exp_zero
  let Φ : X → (X →L[ℝ] ℝ) := fun x ↦
    @ite (X →L[ℝ] ℝ) (x = 0) (Classical.propDecidable _) 0
      ((Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) •
        fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x)
  let U : Ω → (X →L[ℝ] ℝ) := fun ω ↦ E_k1 • Φ (M k ω)
  let Δ : Ω → X := fun ω ↦ M (k + 1) ω - M k ω
  let B_eval : (X →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  have hΦ_cont : Continuous Φ := continuous_cosh_slope_clm hX lam b' hlam hb'
  have hU_meas : StronglyMeasurable[ℱ k] U := by
    change StronglyMeasurable[ℱ k] (fun ω ↦ E_k1 • Φ (M k ω))
    exact (hΦ_cont.comp_stronglyMeasurable (hM.stronglyMeasurable k)).const_smul E_k1
  have hΔ_meas : StronglyMeasurable Δ :=
    ((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hM.stronglyMeasurable k).mono (ℱ.le k))
  have hUΔ_meas : StronglyMeasurable (fun ω ↦ (U ω) (Δ ω)) :=
    B_eval.continuous₂.comp_stronglyMeasurable ((hU_meas.mono (ℱ.le k)).prodMk hΔ_meas)
  have hU_bdd : ∀ᵐ ω ∂μ, ‖U ω‖ ≤
      E_k1 * (Real.sinh (lam * ∑ j ∈ Finset.range k, b j) * Real.sinh (lam * b') / b') := by
    filter_upwards [ae_norm_le_sum_range hM0 hb k] with ω hω
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases eq_or_lt_of_le hb' with hb'0 | hb'_pos
    · have h0 : Φ (M k ω) = 0 := by
        ext v
        simp [Φ, ← hb'0]
      rw [h0, norm_zero]
      positivity
    · by_cases hMk0 : M k ω = 0
      · simp only [Φ, hMk0, ↓reduceIte, norm_zero]
        positivity
      · simp only [Φ, hMk0, ↓reduceIte, norm_smul, Real.norm_eq_abs]
        have hsinh1 : 0 ≤ Real.sinh (lam * ‖M k ω‖) :=
          Real.sinh_nonneg_iff.mpr (mul_nonneg hlam (norm_nonneg _))
        have hsinh2 : 0 ≤ Real.sinh (lam * b') :=
          Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hb'_pos.le)
        have hden : 0 < b' * ‖M k ω‖ := mul_pos hb'_pos (norm_pos_iff.mpr hMk0)
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hsinh1 hsinh2) hden.le)]
        have h1 : (Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / (b' * ‖M k ω‖)) *
            ‖fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (M k ω)‖ ≤
            Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / b' := by
          calc (Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / (b' * ‖M k ω‖)) *
                ‖fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (M k ω)‖
              ≤ (Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / (b' * ‖M k ω‖)) * ‖M k ω‖ :=
                mul_le_mul_of_nonneg_left (hX.opNorm_fderiv_half_norm_sq_le (M k ω))
                  (div_nonneg (mul_nonneg hsinh1 hsinh2) hden.le)
            _ = Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / b' := by
                have hxne : ‖M k ω‖ ≠ 0 := norm_ne_zero_iff.mpr hMk0
                field_simp
        have h2 : Real.sinh (lam * ‖M k ω‖) ≤ Real.sinh (lam * ∑ j ∈ Finset.range k, b j) :=
          Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hω hlam)
        exact h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 hsinh2) hb'_pos.le)
  have hUΔ_int : Integrable (fun ω ↦ (U ω) (Δ ω)) μ := by
    let C_U : ℝ := E_k1 * (Real.sinh (lam * ∑ j ∈ Finset.range k, b j) * Real.sinh (lam * b') / b')
    refine Integrable.of_bound hUΔ_meas.aestronglyMeasurable (C_U * b k) ?_
    filter_upwards [hU_bdd, hb k] with ω hUω hΔω
    calc ‖(U ω) (Δ ω)‖ ≤ ‖U ω‖ * ‖Δ ω‖ := (U ω).le_opNorm (Δ ω)
      _ ≤ C_U * b k := mul_le_mul hUω hΔω (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg
            (Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hsum_k_nn))
            (Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hb'))) hb'))
  have hpt : Z (k + 1) ≤ᵐ[μ] Z k + fun ω ↦ (U ω) (Δ ω) := by
    filter_upwards [hb k] with ω hω
    have hcosh := hX.cosh_norm_add_le (M k ω) (Δ ω) hω hlam
    have hadd_eq : M k ω + Δ ω = M (k + 1) ω := add_sub_cancel (M k ω) (M (k + 1) ω)
    rw [hadd_eq] at hcosh
    simp only [Z, Pi.add_apply, pinelisExpProcess_def]
    change Real.cosh (lam * ‖M (k + 1) ω‖) * E_k1 ≤
      Real.cosh (lam * ‖M k ω‖) * E_k + (U ω) (Δ ω)
    rw [mul_comm _ E_k1, mul_comm _ E_k]
    have hE1_nn : 0 ≤ E_k1 := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hcosh hE1_nn
    have h2 : E_k1 * (Real.cosh (lam * ‖M k ω‖) * Real.cosh (lam * b')) ≤
        E_k * Real.cosh (lam * ‖M k ω‖) := by
      rw [hE_eq]
      calc (E_k * Real.exp (-(lam * b') ^ 2 / 2)) *
            (Real.cosh (lam * ‖M k ω‖) * Real.cosh (lam * b'))
          = (Real.cosh (lam * b') * Real.exp (-(lam * b') ^ 2 / 2)) *
              (E_k * Real.cosh (lam * ‖M k ω‖)) := by ring
        _ ≤ 1 * (E_k * Real.cosh (lam * ‖M k ω‖)) :=
            mul_le_mul_of_nonneg_right hcosh_exp
              (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
        _ = E_k * Real.cosh (lam * ‖M k ω‖) := one_mul _
    have h3 : E_k1 * ((@ite ℝ (M k ω = 0) (Classical.propDecidable _) 0
        (Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / (b' * ‖M k ω‖))) *
        fderiv ℝ (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (M k ω) (Δ ω)) =
        (U ω) (Δ ω) := by
      by_cases hMk0 : M k ω = 0
      · simp [U, Φ, hMk0]
      · simp only [U, Φ, hMk0, ↓reduceIte, smul_apply, smul_eq_mul]
    linarith
  have hce_mono : μ[Z (k + 1) | ℱ k] ≤ᵐ[μ] μ[Z k + fun ω ↦ (U ω) (Δ ω) | ℱ k] :=
    condExp_mono (hintZ (k + 1)) ((hintZ k).add hUΔ_int) hpt
  have hce_add : μ[Z k + fun ω ↦ (U ω) (Δ ω) | ℱ k] =ᵐ[μ]
      μ[Z k | ℱ k] + μ[fun ω ↦ (U ω) (Δ ω) | ℱ k] :=
    condExp_add (hintZ k) hUΔ_int (ℱ k)
  have hce_Zk : μ[Z k | ℱ k] = Z k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hintZ k)
  have hΔ_int : Integrable Δ μ := (hM.integrable (k + 1)).sub (hM.integrable k)
  have hpull : μ[fun ω ↦ B_eval (U ω) (Δ ω) | ℱ k] =ᵐ[μ]
      fun ω ↦ B_eval (U ω) (μ[Δ | ℱ k] ω) :=
    condExp_bilin_of_stronglyMeasurable_left B_eval hU_meas hUΔ_int hΔ_int
  have hce_Δ : μ[Δ | ℱ k] =ᵐ[μ] 0 := by
    refine (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans ?_
    filter_upwards [hM.condExp_ae_eq (Nat.le_succ k),
      (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
        (hM.integrable k)).eventuallyEq] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]
  filter_upwards [hce_mono, hce_add, hpull, hce_Δ] with ω h1 h2 h3 h4
  have h3' : μ[fun ω' ↦ (U ω') (Δ ω') | ℱ k] ω = (U ω) (μ[Δ | ℱ k] ω) := h3
  have h4' : μ[Δ | ℱ k] ω = 0 := h4
  have h2' : μ[Z k + fun ω' ↦ (U ω') (Δ ω') | ℱ k] ω =
      Z k ω + μ[fun ω' ↦ (U ω') (Δ ω') | ℱ k] ω := by
    rw [h2, Pi.add_apply, hce_Zk]
  rw [h2', h3', h4', map_zero, add_zero] at h1
  exact h1

/-- Under the hypotheses of `MeasureTheory.Supermartingale.pinelisExpProcess`, the expectation of
`MeasureTheory.pinelisExpProcess D M b lam n` is at most `1` at every time `n : ℕ`. -/
theorem Supermartingale.integral_pinelisExpProcess_le_one
    {Ω X : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D : ℝ} (hX : IsTwoSmooth X D)
    {M : ℕ → Ω → X} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    ∫ ω, MeasureTheory.pinelisExpProcess D M b lam n ω ∂μ ≤ 1 := by
  have hZ := Supermartingale.pinelisExpProcess hX hM hM0 hb hlam
  have hle := hZ.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hle
  rwa [integral_pinelisExpProcess_zero D hM0 b lam] at hle

end PinelisSupermartingale

/-! ### Pinelis' maximal martingale concentration inequalities -/

section PinelisConcentration

private lemma ae_norm_eq_zero_of_sum_range_sq_le_zero
    {Ω X : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup X] {M : ℕ → Ω → X} (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ (0 : ℝ) ^ 2) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ‖M n ω‖ = 0 := by
  have hb0 : ∀ k, b k = 0 := fun k ↦ by
    have h := hsum (k + 1)
    have hle : b k ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), b j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ b j ^ 2) (fun j _ ↦ sq_nonneg (b j))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hsq0 : b k ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  rw [ae_all_iff]
  intro n
  filter_upwards [ae_norm_le_sum_range hM0 hb n] with ω hω
  have hsum0 : ∑ k ∈ Finset.range n, b k = 0 := Finset.sum_eq_zero fun k _ ↦ hb0 k
  rw [hsum0] at hω
  exact le_antisymm hω (norm_nonneg _)

/-- **Pinelis' maximal martingale inequality (existential trajectory form)** in a `(2, D)`-smooth
real Banach space `X`: if `M` is a martingale with `M 0 =ᵐ[μ] 0`, `‖M (k + 1) - M k‖ ≤ b k`
almost surely, and `∑ k < n, b k ^ 2 ≤ b_star ^ 2` for all `n`, then for every `r ≥ 0`,
`μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * (max D 1 * b_star) ^ 2))`. -/
theorem Martingale.measureReal_exists_norm_ge_le_of_isTwoSmooth
    {Ω X : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D : ℝ} (hX : IsTwoSmooth X D)
    {M : ℕ → Ω → X} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ b_star ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ≤
      2 * Real.exp (-r ^ 2 / (2 * (max D 1 * b_star) ^ 2)) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  by_cases hb0 : b_star = 0
  · have hsum0 : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ (0 : ℝ) ^ 2 := by
      simpa only [hb0] using hsum
    have hsub_null : {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ⊆ {ω | ¬ ∀ n : ℕ, ‖M n ω‖ = 0} := by
      rintro ω ⟨n, hn⟩ hall
      rw [hall n] at hn
      exact not_lt_of_ge hn hr_pos
    have hnull : μ {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} = 0 :=
      measure_mono_null hsub_null (ae_iff.mp (ae_norm_eq_zero_of_sum_range_sq_le_zero hM0 hb hsum0))
    rw [Measure.real, hnull, ENNReal.toReal_zero, hb0]
    norm_num
  have hb_pos : 0 < b_star := lt_of_le_of_ne hb_star (Ne.symm hb0)
  let D_star : ℝ := max D 1
  have hD_star : 0 < D_star := lt_of_lt_of_le zero_lt_one (le_max_right D 1)
  let V : ℝ := (D_star * b_star) ^ 2
  have hV : 0 < V := sq_pos_of_pos (mul_pos hD_star hb_pos)
  let lam : ℝ := r / V
  have hlam : 0 ≤ lam := div_nonneg hr_pos.le hV.le
  have hZ := Supermartingale.pinelisExpProcess hX hM hM0 hb hlam
  have hZ0 : ∫ ω, MeasureTheory.pinelisExpProcess D M b lam 0 ω ∂μ ≤ 1 :=
    (integral_pinelisExpProcess_zero D hM0 b lam).le
  let l : ℝ := (1 / 2 : ℝ) * Real.exp (r ^ 2 / (2 * V))
  have hl : 0 < l := by positivity
  have hsub : {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ⊆
      {ω | ∃ n : ℕ, l ≤ MeasureTheory.pinelisExpProcess D M b lam n ω} := by
    rintro ω ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [pinelisExpProcess_def]
    have hcosh : (1 / 2 : ℝ) * Real.exp (lam * r) ≤ Real.cosh (lam * ‖M n ω‖) := by
      have h1 : (1 / 2 : ℝ) * Real.exp (lam * r) ≤ Real.cosh (lam * r) := by
        linarith [exp_le_two_mul_cosh (lam * r)]
      have h2 : Real.cosh (lam * r) ≤ Real.cosh (lam * ‖M n ω‖) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam hr_pos.le),
          abs_of_nonneg (mul_nonneg hlam (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left hn hlam
      exact h1.trans h2
    have hexp : Real.exp (-(lam ^ 2 * D_star ^ 2 / 2) * b_star ^ 2) ≤
        Real.exp (-(lam ^ 2 * D_star ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2) := by
      rw [Real.exp_le_exp]
      have hneg : -(lam ^ 2 * D_star ^ 2 / 2) ≤ 0 := neg_nonpos.mpr (by positivity)
      exact mul_le_mul_of_nonpos_left (hsum n) hneg
    have hprod := mul_le_mul hcosh hexp (Real.exp_pos _).le (Real.cosh_pos _).le
    have hexp_eq : (1 / 2 : ℝ) * Real.exp (lam * r) *
        Real.exp (-(lam ^ 2 * D_star ^ 2 / 2) * b_star ^ 2) = l := by
      dsimp only [l]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [lam, V]
      field_simp
      ring
    exact hprod.trans_eq' hexp_eq
  calc μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω‖}
      ≤ μ.real {ω | ∃ n : ℕ, l ≤ MeasureTheory.pinelisExpProcess D M b lam n ω} :=
        measureReal_mono hsub
    _ ≤ 1 / l :=
        hZ.measureReal_exists_ge_le_inv
          (fun n ↦ ae_of_all _ (pinelisExpProcess_nonneg D M b lam n)) hZ0 hl
    _ = 2 * Real.exp (-r ^ 2 / (2 * (max D 1 * b_star) ^ 2)) := by
        dsimp only [l, V, D_star]
        rw [one_div, mul_inv, ← Real.exp_neg, neg_div']
        ring

/-- Almost-sure trajectory boundedness of a martingale in a `(2, D)`-smooth Banach space under
square-summable increment bounds `Summable (fun k ↦ b k ^ 2)`. -/
theorem Martingale.ae_bddAbove_norm_of_summable_bound
    {Ω X : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D : ℝ} (hX : IsTwoSmooth X D)
    {M : ℕ → Ω → X} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    (hsum : Summable (fun k ↦ b k ^ 2)) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n : ℕ ↦ ‖M n ω‖) := by
  let B : ℝ := √(∑' k : ℕ, b k ^ 2) + 1
  have hB_nn : 0 ≤ B := by positivity
  have hsum_B : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ B ^ 2 := fun n ↦ by
    have h1 : ∑ k ∈ Finset.range n, b k ^ 2 ≤ ∑' k : ℕ, b k ^ 2 :=
      hsum.sum_le_tsum (Finset.range n) (fun k _ ↦ sq_nonneg (b k))
    have h2 : ∑' k : ℕ, b k ^ 2 = (√(∑' k : ℕ, b k ^ 2)) ^ 2 :=
      (Real.sq_sqrt (tsum_nonneg fun k ↦ sq_nonneg (b k))).symm
    have h3 : (√(∑' k : ℕ, b k ^ 2)) ^ 2 ≤ B ^ 2 := by
      dsimp only [B]
      nlinarith [Real.sqrt_nonneg (∑' k : ℕ, b k ^ 2)]
    exact h1.trans (h2.trans_le h3)
  let S : Set Ω := ⋂ m : ℕ, {ω | ∃ n : ℕ, ((m + 1 : ℕ) : ℝ) ≤ ‖M n ω‖}
  have hS_le : ∀ m : ℕ,
      μ.real S ≤ 2 * Real.exp (-((m + 1 : ℕ) : ℝ) ^ 2 / (2 * (max D 1 * B) ^ 2)) := fun m ↦ by
    have hsub : S ⊆ {ω | ∃ n : ℕ, ((m + 1 : ℕ) : ℝ) ≤ ‖M n ω‖} := Set.iInter_subset _ m
    exact (measureReal_mono hsub).trans
      (hM.measureReal_exists_norm_ge_le_of_isTwoSmooth hX hM0 hb hB_nn hsum_B (by positivity))
  have hden_pos : 0 < 2 * (max D 1 * B) ^ 2 := by positivity
  have htend_arg : Tendsto
      (fun m : ℕ ↦ -((m + 1 : ℕ) : ℝ) ^ 2 / (2 * (max D 1 * B) ^ 2)) atTop atBot := by
    have hnat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hsq : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnat
    exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const hden_pos
  have htend_rhs : Tendsto
      (fun m : ℕ ↦ 2 * Real.exp (-((m + 1 : ℕ) : ℝ) ^ 2 / (2 * (max D 1 * B) ^ 2)))
      atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp htend_arg).const_mul 2
  have hS_zero : μ.real S = 0 :=
    le_antisymm (ge_of_tendsto' htend_rhs hS_le) measureReal_nonneg
  have hS_null : μ S = 0 := (measureReal_eq_zero_iff (measure_ne_top μ S)).mp hS_zero
  have hae : ∀ᵐ ω ∂μ, ω ∉ S :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hS_null)
  filter_upwards [hae] with ω hω
  by_contra hnb
  apply hω
  rw [Set.mem_iInter]
  intro m
  rw [not_bddAbove_iff] at hnb
  obtain ⟨y, ⟨n, rfl⟩, hy⟩ := hnb ((m + 1 : ℕ) : ℝ)
  exact ⟨n, hy.le⟩

/-- **Pinelis' maximal martingale inequality (supremum form)** in a `(2, D)`-smooth real Banach
space `X`: for every `r ≥ 0`,
`μ.real {ω | r ≤ ⨆ n : ℕ, ‖M n ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * (max D 1 * b_star) ^ 2))`. -/
theorem Martingale.measureReal_iSup_norm_ge_le_of_isTwoSmooth
    {Ω X : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D : ℝ} (hX : IsTwoSmooth X D)
    {M : ℕ → Ω → X} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ b_star ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ ⨆ n : ℕ, ‖M n ω‖} ≤
      2 * Real.exp (-r ^ 2 / (2 * (max D 1 * b_star) ^ 2)) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let s : ℕ → ℝ := fun m ↦ r * (1 - 1 / ((m + 2 : ℕ) : ℝ))
  have hs_pos : ∀ m : ℕ, 0 < s m := fun m ↦ by
    have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
    have h1 : (0 : ℝ) < 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    exact mul_pos hr_pos h1
  have hs_lt : ∀ m : ℕ, s m < r := fun m ↦ by
    have hm : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have h1 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr hm)
    simpa only [mul_one] using mul_lt_mul_of_pos_left h1 hr_pos
  have hle_m : ∀ m : ℕ,
      μ.real {ω | r ≤ ⨆ n : ℕ, ‖M n ω‖} ≤
        2 * Real.exp (-(s m) ^ 2 / (2 * (max D 1 * b_star) ^ 2)) := fun m ↦ by
    have hsub : {ω | r ≤ ⨆ n : ℕ, ‖M n ω‖} ⊆ {ω | ∃ n : ℕ, s m ≤ ‖M n ω‖} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖M n ω‖) := by
        by_contra hnb
        rw [iSup, Real.sSup_of_not_bddAbove hnb] at hω
        exact not_lt_of_ge hω hr_pos
      obtain ⟨n, hn⟩ := (lt_ciSup_iff hbdd).mp ((hs_lt m).trans_le hω)
      exact ⟨n, hn.le⟩
    exact (measureReal_mono hsub).trans
      (hM.measureReal_exists_norm_ge_le_of_isTwoSmooth hX hM0 hb hb_star hsum (hs_pos m).le)
  have htend_s : Tendsto s atTop (nhds r) := by
    have hnat : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hnat
    simpa only [s, sub_zero, mul_one] using
      (tendsto_const_nhds (x := r)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hcont : Continuous (fun t : ℝ ↦
      2 * Real.exp (-t ^ 2 / (2 * (max D 1 * b_star) ^ 2))) := by fun_prop
  exact ge_of_tendsto' (hcont.continuousAt.tendsto.comp htend_s) hle_m

/-- **Finite-horizon Pinelis maximal martingale inequality** in a `(2, D)`-smooth real Banach
space `X`: for horizon `N : ℕ`, `∑ k ∈ Finset.range N, b k ^ 2 ≤ b_star ^ 2`, and `r ≥ 0`,
`μ.real {ω | ∃ k ≤ N, r ≤ ‖M k ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * (max D 1 * b_star) ^ 2))`. -/
theorem Martingale.measureReal_exists_le_norm_ge_le_of_isTwoSmooth
    {Ω X : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D : ℝ} (hX : IsTwoSmooth X D)
    {M : ℕ → Ω → X} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    (N : ℕ) {b : ℕ → ℝ} (hb : ∀ k < N, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∑ k ∈ Finset.range N, b k ^ 2 ≤ b_star ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | ∃ k ≤ N, r ≤ ‖M k ω‖} ≤
      2 * Real.exp (-r ^ 2 / (2 * (max D 1 * b_star) ^ 2)) := by
  let M_stop : ℕ → Ω → X := fun n ω ↦ M (min n N) ω
  have hM_stop : Martingale M_stop ℱ μ := by
    have hadp : StronglyAdapted ℱ M_stop :=
      fun n ↦ (hM.stronglyMeasurable (min n N)).mono (ℱ.mono (min_le_left n N))
    have hint : ∀ n, Integrable (M_stop n) μ := fun n ↦ hM.integrable (min n N)
    refine ⟨hadp, fun i j hij ↦ ?_⟩
    by_cases hiN : i ≤ N
    · simpa only [M_stop, Nat.min_eq_left hiN] using hM.condExp_ae_eq (le_min hij hiN)
    · have hNi : N ≤ i := (not_le.mp hiN).le
      have hNj : N ≤ j := hNi.trans hij
      have hmin_eq : M_stop j = M_stop i := by
        ext ω
        simp only [M_stop, Nat.min_eq_right hNj, Nat.min_eq_right hNi]
      rw [hmin_eq]
      exact (condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)).eventuallyEq
  have hM0_stop : M_stop 0 =ᵐ[μ] 0 := by
    simpa only [M_stop, Nat.zero_min] using hM0
  let b' : ℕ → ℝ := fun k ↦ if k < N then b k else 0
  have hb_stop : ∀ k, ∀ᵐ ω ∂μ, ‖M_stop (k + 1) ω - M_stop k ω‖ ≤ b' k := fun k ↦ by
    by_cases hk : k < N
    · filter_upwards [hb k hk] with ω hω
      simp only [M_stop, Nat.min_eq_left hk, Nat.min_eq_left hk.le, b', hk, ↓reduceIte]
      exact hω
    · refine ae_of_all _ fun ω ↦ ?_
      have hle : N ≤ k := not_lt.mp hk
      simp only [M_stop, Nat.min_eq_right (hle.trans (Nat.le_succ k)), Nat.min_eq_right hle,
        sub_self, norm_zero, b', hk, ↓reduceIte, le_rfl]
  have hsum_stop : ∀ n, ∑ k ∈ Finset.range n, b' k ^ 2 ≤ b_star ^ 2 := fun n ↦ by
    have hsub_sum : ∑ k ∈ Finset.range n, b' k ^ 2 ≤ ∑ k ∈ Finset.range N, b k ^ 2 := by
      have hrew : ∑ k ∈ Finset.range n, b' k ^ 2 =
          ∑ k ∈ (Finset.range n).filter (· < N), b k ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k < N <;> simp [b', hk]
      rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ sq_nonneg (b k))
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    exact hsub_sum.trans hsum
  have hsub : {ω | ∃ k ≤ N, r ≤ ‖M k ω‖} ⊆ {ω | ∃ n : ℕ, r ≤ ‖M_stop n ω‖} := by
    rintro ω ⟨k, hkN, hkr⟩
    refine ⟨k, ?_⟩
    simpa only [M_stop, Nat.min_eq_left hkN] using hkr
  exact (measureReal_mono hsub).trans
    (hM_stop.measureReal_exists_norm_ge_le_of_isTwoSmooth hX hM0_stop hb_stop hb_star hsum_stop hr)

/-- **Pinelis' maximal martingale inequality in a real inner product space (existential form)**:
for a Hilbert-space martingale `M` with `M 0 =ᵐ[μ] 0`, `‖M (k + 1) - M k‖ ≤ b k` a.s., and
`∑ k < n, b k ^ 2 ≤ b_star ^ 2` for all `n`, every `r ≥ 0` satisfies
`μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2))`. -/
theorem Martingale.measureReal_exists_norm_ge_le_of_innerProductSpace
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ b_star ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2)) := by
  have h := hM.measureReal_exists_norm_ge_le_of_isTwoSmooth
    (InnerProductSpace.isTwoSmooth E) hM0 hb hb_star hsum hr
  simpa only [max_self, one_mul] using h

/-- **Pinelis' maximal martingale inequality in a real inner product space (supremum form)**:
for every `r ≥ 0`,
`μ.real {ω | r ≤ ⨆ n : ℕ, ‖M n ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2))`. -/
theorem Martingale.measureReal_iSup_norm_ge_le_of_innerProductSpace
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ b_star ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ ⨆ n : ℕ, ‖M n ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2)) := by
  have h := hM.measureReal_iSup_norm_ge_le_of_isTwoSmooth
    (InnerProductSpace.isTwoSmooth E) hM0 hb hb_star hsum hr
  simpa only [max_self, one_mul] using h

/-- **Pinelis' quantile maximal inequality in a real inner product space**: for every failure
probability `δ` with `0 < δ` and `δ ≤ 1`,
`μ.real {ω | b_star * √(2 * Real.log (2 / δ)) < ⨆ n : ℕ, ‖M n ω‖} ≤ δ`. -/
theorem Martingale.measureReal_iSup_norm_gt_quantile_le_of_innerProductSpace
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ b_star ^ 2)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    μ.real {ω | b_star * √(2 * Real.log (2 / δ)) < ⨆ n : ℕ, ‖M n ω‖} ≤ δ := by
  by_cases hb0 : b_star = 0
  · subst hb0
    simp only [zero_mul]
    have hsub_null : {ω | (0 : ℝ) < ⨆ n : ℕ, ‖M n ω‖} ⊆ {ω | ¬ ∀ n : ℕ, ‖M n ω‖ = 0} := by
      intro ω (hω : (0 : ℝ) < ⨆ n : ℕ, ‖M n ω‖) hall
      simp [hall] at hω
    have hnull : μ {ω | (0 : ℝ) < ⨆ n : ℕ, ‖M n ω‖} = 0 :=
      measure_mono_null hsub_null (ae_iff.mp (ae_norm_eq_zero_of_sum_range_sq_le_zero hM0 hb hsum))
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact hδ₀.le
  have hb_pos : 0 < b_star := lt_of_le_of_ne hb_star (Ne.symm hb0)
  let r : ℝ := b_star * √(2 * Real.log (2 / δ))
  have hlog : 0 ≤ 2 * Real.log (2 / δ) := by
    have h1 : 1 ≤ 2 / δ := (one_le_div hδ₀).mpr (by linarith)
    exact mul_nonneg zero_le_two (Real.log_nonneg h1)
  have hr : 0 ≤ r := mul_nonneg hb_pos.le (Real.sqrt_nonneg _)
  have hsub : {ω | r < ⨆ n : ℕ, ‖M n ω‖} ⊆ {ω | r ≤ ⨆ n : ℕ, ‖M n ω‖} :=
    fun _ (hω : r < _) ↦ le_of_lt hω
  have htail := (measureReal_mono hsub).trans
    (hM.measureReal_iSup_norm_ge_le_of_innerProductSpace hM0 hb hb_pos.le hsum hr)
  have hexp_eq : 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2)) = δ := by
    have hr_sq : r ^ 2 = b_star ^ 2 * (2 * Real.log (2 / δ)) := by
      dsimp only [r]
      rw [mul_pow, Real.sq_sqrt hlog]
    have hquot : -(b_star ^ 2 * (2 * Real.log (2 / δ))) / (2 * b_star ^ 2) = -Real.log (2 / δ) := by
      field_simp
    have hdiv : -r ^ 2 / (2 * b_star ^ 2) = Real.log (δ / 2) := by
      rw [hr_sq, hquot, ← Real.log_inv (2 / δ), inv_div]
    rw [hdiv, Real.exp_log (div_pos hδ₀ zero_lt_two)]
    ring
  exact htail.trans_eq hexp_eq

/-- **Finite-horizon Pinelis maximal martingale inequality in a real inner product space**: for
horizon `N : ℕ`, `∑ k ∈ Finset.range N, b k ^ 2 ≤ b_star ^ 2`, and `r ≥ 0`,
`μ.real {ω | ∃ k ≤ N, r ≤ ‖M k ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2))`. -/
theorem Martingale.measureReal_exists_le_norm_ge_le_of_innerProductSpace
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    (N : ℕ) {b : ℕ → ℝ} (hb : ∀ k < N, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∑ k ∈ Finset.range N, b k ^ 2 ≤ b_star ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | ∃ k ≤ N, r ≤ ‖M k ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2)) := by
  have h := hM.measureReal_exists_le_norm_ge_le_of_isTwoSmooth
    (InnerProductSpace.isTwoSmooth E) hM0 N hb hb_star hsum hr
  simpa only [max_self, one_mul] using h

end PinelisConcentration

/-! ### Nontriviality and sharpness witnesses -/

section Witnesses

private lemma martingale_clm_comp {Ω E F : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) :
    Martingale (fun n ω ↦ L (X n ω)) ℱ μ := by
  refine ⟨fun n ↦ L.continuous.comp_stronglyMeasurable (hX.stronglyMeasurable n),
    fun i j hij ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (L.integrable_comp (hX.integrable j))
    (fun s _ _ ↦ (L.integrable_comp (hX.integrable i)).integrableOn) (fun s hs _ ↦ ?_)
    ((L.continuous.comp_stronglyMeasurable (hX.stronglyMeasurable i)).aestronglyMeasurable)).symm
  rw [L.integral_comp_comm (hX.integrable i).integrableOn, hX.setIntegral_eq hij hs,
    ← L.integral_comp_comm (hX.integrable j).integrableOn]

private lemma l1_fin_two_norm (a b : ℝ) :
    ‖WithLp.toLp 1 (![a, b] : Fin 2 → ℝ)‖ = |a| + |b| := by
  rw [PiLp.norm_eq_of_L1]
  simp [Fin.sum_univ_two]

/-- **Non-vacuity and smoothness-constant tightness witness** on `Bool` and
`EuclideanSpace ℝ (Fin 2)`: the fair-coin walk along the first coordinate basis vector of
`EuclideanSpace ℝ (Fin 2)` satisfies all hypotheses of Pinelis' maximal inequality with tight
smoothness constant `D = 1`, has strictly positive unit-threshold crossing probability, and obeys
a strictly nontrivial `< 1` tail bound at threshold `r = 2`. -/
theorem exists_nontrivial_martingale_pinelis_tight :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (b : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      IsTwoSmooth (EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ D : ℝ, IsTwoSmooth (EuclideanSpace ℝ (Fin 2)) D → 1 ≤ D) ∧
      Martingale M ℱ μ ∧
      M 0 = 0 ∧
      M 1 true ≠ M 1 false ∧
      (∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) ∧
      (∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ (1 : ℝ) ^ 2) ∧
      0 < μ.real {ω | ∃ n : ℕ, 1 ≤ ‖M n ω‖} ∧
      μ.real {ω | ∃ n : ℕ, 2 ≤ ‖M n ω‖} ≤ 2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ∧
      2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let M : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ fairCoinWalk n ω • e₀
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hM_eq : M = fun n ω ↦ L (fairCoinWalk n ω) := rfl
  have hM : Martingale M fairCoinFiltration μ := by
    rw [hM_eq]
    exact martingale_clm_comp L martingale_fairCoinWalk
  have hM0 : M 0 = 0 := by
    ext ω i
    simp [M]
  have hM1_ne : M 1 true ≠ M 1 false := by
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [M, e₀] at h0
    norm_num at h0
  have hb_inc : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k := fun k ↦ by
    refine ae_of_all _ fun ω ↦ ?_
    cases k with
    | zero =>
      cases ω <;> simp [M, b, he₀_norm]
    | succ m =>
      simp [M, b]
  have hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ (1 : ℝ) ^ 2 := fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp [b]
  have hpos : 0 < μ.real {ω | ∃ n : ℕ, 1 ≤ ‖M n ω‖} := by
    have huniv : {ω : Bool | ∃ n : ℕ, 1 ≤ ‖M n ω‖} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨1, ?_⟩
      cases ω <;> simp [M, he₀_norm]
    rw [huniv, probReal_univ]
    exact zero_lt_one
  have htail := hM.measureReal_exists_norm_ge_le_of_innerProductSpace
    (EventuallyEq.of_eq hM0) hb_inc zero_le_one hsum (r := 2) (by norm_num)
  have hlt1 : 2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 := by
    have hexp_eq : -(2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -2 := by norm_num
    rw [hexp_eq, Real.exp_neg]
    have hexp2 : (2 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hinv : (Real.exp 2)⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ (by positivity) hexp2
    linarith
  exact ⟨μ, fairCoinFiltration, M, b, inferInstance, InnerProductSpace.isTwoSmooth _,
    fun D hD ↦ hD.one_le, hM, hM0, hM1_ne, hb_inc, hsum, hpos, htail, hlt1⟩

/-- **Sharpness witness**: the two-dimensional `ℓ¹` Banach space `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`
fails to be `(2, D)`-smooth for every `D : ℝ`. -/
theorem exists_not_isTwoSmooth_l1_fin_two :
    ∀ D : ℝ, ¬ IsTwoSmooth (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) D ∧
      ∃ x y : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
        2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2 < ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  intro D
  let x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 (![D ^ 2, (0 : ℝ)] : Fin 2 → ℝ)
  let y : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 (![(0 : ℝ), 1] : Fin 2 → ℝ)
  have hadd_eq : x + y = WithLp.toLp 1 (![D ^ 2, (1 : ℝ)] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp [x, y]
  have hsub_eq : x - y = WithLp.toLp 1 (![D ^ 2, (-1 : ℝ)] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp [x, y]
  have hx_norm : ‖x‖ = D ^ 2 := by
    rw [l1_fin_two_norm, abs_of_nonneg (sq_nonneg D), abs_zero, add_zero]
  have hy_norm : ‖y‖ = 1 := by
    rw [l1_fin_two_norm, abs_zero, zero_add, abs_one]
  have hxy_add : ‖x + y‖ = D ^ 2 + 1 := by
    rw [hadd_eq, l1_fin_two_norm, abs_of_nonneg (sq_nonneg D), abs_one]
  have hxy_sub : ‖x - y‖ = D ^ 2 + 1 := by
    rw [hsub_eq, l1_fin_two_norm, abs_of_nonneg (sq_nonneg D), abs_neg, abs_one]
  have hstrict : 2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2 < ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
    rw [hx_norm, hy_norm, hxy_add, hxy_sub]
    nlinarith [sq_nonneg D]
  exact ⟨fun hD ↦ not_lt_of_ge (hD.2 x y) hstrict, x, y, hstrict⟩

end Witnesses

end MeasureTheory

end
