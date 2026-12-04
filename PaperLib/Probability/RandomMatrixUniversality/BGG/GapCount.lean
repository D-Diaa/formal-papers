module

public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.Probability.RandomMatrixUniversality.BGG.ResolventSchur
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Smoothed Spectral Counting and Exact Resolvent Derivatives

Constructs the smoothed spectral counting functional `bggSmoothCnt A η E`, the smooth step
`smoothStep`, vertical FTC sub-microscopic resolvent bounds, algebraic single-entry resolvent
bootstrap, and exact FTC-in-`x` derivative bounds for products of smooth step functions of
`bggSmoothCnt`.
-/

public section
noncomputable section

open Complex Finset Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-- The real normed algebra structure on complex square matrices induced by the Euclidean `L^2`
operator norm. -/
local instance instNormedAlgebraRealMatrixComplexCount (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### 1. Vertical FTC sub-microscopic resolvent bound & single-entry bootstrap -/

section ResolventVerticalAndBootstrap

variable {N : ℕ}

private lemma hasDerivAt_resolvent_re {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (A - ((s : ℂ) + (η : ℂ) * I) • 1)⁻¹)
      ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
        (A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) x := by
  have hz : RCLike.im ((x : ℂ) + (η : ℂ) * I) ≠ 0 := by simp [hη]
  obtain ⟨u, hu⟩ := hA.isUnit_sub_smul_one_of_im_ne_zero hz
  have hfn :
      (fun s : ℝ ↦ A - ((s : ℂ) + (η : ℂ) * I) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      fun s : ℝ ↦ (A - ((η : ℂ) * I) • (1 : Matrix (Fin N) (Fin N) ℂ)) +
        s • (-(1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext s p q
    simp [add_smul, Complex.real_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hd : HasDerivAt
      (fun s : ℝ ↦ A - ((s : ℂ) + (η : ℂ) * I) • (1 : Matrix (Fin N) (Fin N) ℂ))
      (-(1 : Matrix (Fin N) (Fin N) ℂ)) x := by
    rw [hfn]
    simpa only [one_smul] using! (((hasDerivAt_id x).smul_const
      (-(1 : Matrix (Fin N) (Fin N) ℂ))).const_add
      (A - ((η : ℂ) * I) • (1 : Matrix (Fin N) (Fin N) ℂ)))
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq x hd hu
  have heq : (Ring.inverse ∘ fun s : ℝ ↦ A - ((s : ℂ) + (η : ℂ) * I) • 1) =
      fun s : ℝ ↦ (A - ((s : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by
    funext s; rw [Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse]
  rw [heq] at hi
  refine hi.congr_deriv ?_
  have hu_inv :
      (↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ) = (A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simp [ContinuousLinearMap.mulLeftRight_apply, hu_inv]

private lemma hasDerivAt_resolvent_im {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹)
      (I • ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
        (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹)) y := by
  have hz : RCLike.im ((x : ℂ) + (y : ℂ) * I) ≠ 0 := by simp [hy]
  obtain ⟨u, hu⟩ := hA.isUnit_sub_smul_one_of_im_ne_zero hz
  have hfn :
      (fun s : ℝ ↦ A - ((x : ℂ) + (s : ℂ) * I) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      fun s : ℝ ↦ (A - (x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) +
        s • (-(I • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
    ext s p q
    simp [add_smul, Complex.real_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hd : HasDerivAt
      (fun s : ℝ ↦ A - ((x : ℂ) + (s : ℂ) * I) • (1 : Matrix (Fin N) (Fin N) ℂ))
      (-(I • (1 : Matrix (Fin N) (Fin N) ℂ))) y := by
    rw [hfn]
    simpa only [one_smul] using! (((hasDerivAt_id y).smul_const
      (-(I • (1 : Matrix (Fin N) (Fin N) ℂ)))).const_add
      (A - (x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq y hd hu
  have heq : (Ring.inverse ∘ fun s : ℝ ↦ A - ((x : ℂ) + (s : ℂ) * I) • 1) =
      fun s : ℝ ↦ (A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹ := by
    funext s; rw [Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse]
  rw [heq] at hi
  refine hi.congr_deriv ?_
  have hu_inv :
      (↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ) = (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simp [ContinuousLinearMap.mulLeftRight_apply, hu_inv]

private lemma norm_resolvent_sq_apply_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (p q : Fin N) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) p q‖ ≤
      Real.sqrt (((A - z • 1)⁻¹ p p).im / z.im) *
        Real.sqrt (((A - z • 1)⁻¹ q q).im / z.im) := by
  set G := (A - z • 1)⁻¹
  have hrow : ∑ r : Fin N, ‖G p r‖ ^ 2 = (G p p).im / z.im :=
    sum_norm_resolvent_row_sq hA hz p
  have hcol : ∑ r : Fin N, ‖G r q‖ ^ 2 = (G q q).im / z.im :=
    sum_norm_resolvent_col_sq hA hz q
  have hcs : (∑ r : Fin N, ‖G p r‖ * ‖G r q‖) ^ 2 ≤
      (∑ r : Fin N, ‖G p r‖ ^ 2) * (∑ r : Fin N, ‖G r q‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ ‖G p r‖) (fun r ↦ ‖G r q‖)
  have hsum_le : ∑ r : Fin N, ‖G p r‖ * ‖G r q‖ ≤
      Real.sqrt ((G p p).im / z.im) * Real.sqrt ((G q q).im / z.im) := by
    rw [← Real.sqrt_mul (by rw [← hrow]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← hrow, ← hcol]
    exact Real.le_sqrt_of_sq_le hcs
  calc ‖(G * G) p q‖
      = ‖∑ r : Fin N, G p r * G r q‖ := by rw [Matrix.mul_apply]
    _ ≤ ∑ r : Fin N, ‖G p r * G r q‖ := norm_sum_le _ _
    _ = ∑ r : Fin N, ‖G p r‖ * ‖G r q‖ := by simp_rw [norm_mul]
    _ ≤ Real.sqrt ((G p p).im / z.im) * Real.sqrt ((G q q).im / z.im) := hsum_le

private lemma resolvent_im_diag_nonneg {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (p : Fin N) :
    0 ≤ ((A - z • 1)⁻¹ p p).im := by
  have hrow := sum_norm_resolvent_row_sq hA hz p
  have hnn : 0 ≤ ((A - z • 1)⁻¹ p p).im / z.im := by
    rw [← hrow]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (div_nonneg_iff.mp hnn).resolve_right (fun h ↦ by linarith [h.2]) |>.1

/-- **Vertical FTC sub-microscopic resolvent bound**: if every entry of
`(A - (x + i η₁) • 1)⁻¹` is bounded by `M₁`, then for all `0 < η ≤ η₁`, every entry of
`(A - (x + i η) • 1)⁻¹` is bounded by `2 * M₁ * (η₁ / η)`. -/
theorem norm_resolvent_apply_le_vertical {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {x η η₁ M₁ : ℝ} (hη : 0 < η) (hη_le : η ≤ η₁) (hM₁ : 0 ≤ M₁)
    (hbd : ∀ p q : Fin N, ‖(A - ((x : ℂ) + (η₁ : ℂ) * I) • 1)⁻¹ p q‖ ≤ M₁)
    (p q : Fin N) :
    ‖(A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ 2 * M₁ * (η₁ / η) := by
  have hη₁ : 0 < η₁ := lt_of_lt_of_le hη hη_le
  have hderiv_entry (a b : Fin N) {y : ℝ} (hy : 0 < y) :
      HasDerivAt (fun s : ℝ ↦ (A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹ a b)
        (I * ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
          (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) a b) y := by
    have h :=
      (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_resolvent_im hA x hy.ne')
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by simp [Matrix.smul_apply])
  have hmono_im (a : Fin N) :
      MonotoneOn (fun s : ℝ ↦ s * ((A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹ a a).im)
        (Icc η η₁) := by
    have hd_all : ∀ s ∈ Icc η η₁,
        HasDerivAt (fun u : ℝ ↦ u * ((A - ((x : ℂ) + (u : ℂ) * I) • 1)⁻¹ a a).im)
          (((A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹ a a).im +
            s * (((A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹ *
              (A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹) a a).re) s := fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le hη hs.1
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hderiv_entry a a hs_pos)
      have hmul := (hasDerivAt_id s).mul him
      refine hmul.congr_deriv ?_
      simp [Complex.mul_im]
    refine monotoneOn_of_deriv_nonneg (convex_Icc η η₁)
      (fun s hs ↦ (hd_all s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd_all s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Icc η η₁ := interior_subset hs
    have hs_pos : 0 < s := lt_of_lt_of_le hη hs_mem.1
    rw [(hd_all s hs_mem).deriv]
    set G := (A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹
    have him_eq : ((x : ℂ) + (s : ℂ) * I).im = s := by simp
    have hsq := norm_resolvent_sq_apply_le hA (z := (x : ℂ) + (s : ℂ) * I)
      (by rw [him_eq]; exact hs_pos) a a
    rw [him_eq] at hsq
    have him_nn : 0 ≤ (G a a).im / s :=
      div_nonneg (resolvent_im_diag_nonneg hA (by rw [him_eq]; exact hs_pos) a) hs_pos.le
    change ‖(G * G) a a‖ ≤ Real.sqrt ((G a a).im / s) * Real.sqrt ((G a a).im / s) at hsq
    rw [Real.mul_self_sqrt him_nn] at hsq
    have hre : |((G * G) a a).re| ≤ (G a a).im / s :=
      (Complex.abs_re_le_norm _).trans hsq
    have hlo : -((G a a).im / s) ≤ ((G * G) a a).re := (abs_le.mp hre).1
    have hmul_lo : -(G a a).im ≤ s * ((G * G) a a).re := by
      have := mul_le_mul_of_nonneg_left hlo hs_pos.le
      rwa [mul_neg, mul_div_cancel₀ _ hs_pos.ne'] at this
    linarith
  have him_le (a : Fin N) {y : ℝ} (hy : y ∈ Icc η η₁) :
      ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ a a).im ≤ (η₁ / y) * M₁ := by
    have hy_pos : 0 < y := lt_of_lt_of_le hη hy.1
    have hle := hmono_im a hy (right_mem_Icc.mpr hη_le) hy.2
    have h1 : ((A - ((x : ℂ) + (η₁ : ℂ) * I) • 1)⁻¹ a a).im ≤ M₁ :=
      (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hbd a a))
    have h2 : y * ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ a a).im ≤ η₁ * M₁ :=
      hle.trans (mul_le_mul_of_nonneg_left h1 hη₁.le)
    rw [show (η₁ / y) * M₁ = (η₁ * M₁) / y by ring, le_div_iff₀ hy_pos]
    linarith
  have hderiv_bd {y : ℝ} (hy : y ∈ Icc η η₁) :
      ‖I * ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
        (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) p q‖ ≤ η₁ * M₁ * (y ^ 2)⁻¹ := by
    have hy_pos : 0 < y := lt_of_lt_of_le hη hy.1
    rw [norm_mul, Complex.norm_I, one_mul]
    have him_eq : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    have hsq := norm_resolvent_sq_apply_le hA (z := (x : ℂ) + (y : ℂ) * I)
      (by rw [him_eq]; exact hy_pos) p q
    rw [him_eq] at hsq
    have hdiv (a : Fin N) : ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ a a).im / y ≤
        η₁ * M₁ * (y ^ 2)⁻¹ := by
      calc ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ a a).im / y
          ≤ ((η₁ / y) * M₁) / y := div_le_div_of_nonneg_right (him_le a hy) hy_pos.le
        _ = η₁ * M₁ * (y ^ 2)⁻¹ := by field_simp [hy_pos.ne']
    have hp_sq : Real.sqrt (((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im / y) ≤
        Real.sqrt (η₁ * M₁ * (y ^ 2)⁻¹) := Real.sqrt_le_sqrt (hdiv p)
    have hq_sq : Real.sqrt (((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ q q).im / y) ≤
        Real.sqrt (η₁ * M₁ * (y ^ 2)⁻¹) := Real.sqrt_le_sqrt (hdiv q)
    refine hsq.trans
      ((mul_le_mul hp_sq hq_sq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
    rw [Real.mul_self_sqrt (by positivity)]
  have hcont_G :
      ContinuousOn (fun y : ℝ ↦ (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) (Icc η η₁) :=
    fun y hy ↦ (hasDerivAt_resolvent_im hA x (lt_of_lt_of_le hη hy.1).ne').continuousAt
      |>.continuousWithinAt
  have hint_deriv : IntervalIntegrable
      (fun y : ℝ ↦ I * ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
        (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) p q) volume η η₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hη_le]
    exact continuousOn_const.mul
      ((Matrix.entryLinearMap ℝ ℂ p q).toContinuousLinearMap.continuous.comp_continuousOn
        (hcont_G.mul hcont_G))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ hderiv_entry p q
      (lt_of_lt_of_le hη (by rw [uIcc_of_le hη_le] at hy; exact hy.1)))
    hint_deriv
  have hint_inv2 :
      IntervalIntegrable (fun y : ℝ ↦ η₁ * M₁ * (y ^ 2)⁻¹) volume η η₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hη_le]
    exact continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun y hy ↦
      (sq_pos_of_pos (lt_of_lt_of_le hη hy.1)).ne')
  have hinv2_eq : ∫ y in η..η₁, (y ^ 2)⁻¹ = η⁻¹ - η₁⁻¹ := by
    have hd : ∀ y ∈ uIcc η η₁,
        HasDerivAt (fun s : ℝ ↦ -s⁻¹) (y ^ 2)⁻¹ y := fun y hy ↦ by
      rw [uIcc_of_le hη_le] at hy
      have h1 := (hasDerivAt_inv (lt_of_lt_of_le hη hy.1).ne').neg
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (neg_neg _)
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ (y ^ 2)⁻¹) volume η η₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hη_le]
      exact (continuousOn_id.pow 2).inv₀ fun y hy ↦
        (sq_pos_of_pos (lt_of_lt_of_le hη hy.1)).ne'
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2
    linarith
  have hdiff_le : ‖(A - ((x : ℂ) + (η₁ : ℂ) * I) • 1)⁻¹ p q -
      (A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ M₁ * (η₁ / η) := by
    rw [← hftc]
    calc ‖∫ y in η..η₁, I * ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
            (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) p q‖
        ≤ ∫ y in η..η₁, η₁ * M₁ * (y ^ 2)⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le hη_le
            (.of_forall fun y hy ↦ hderiv_bd ⟨hy.1.le, hy.2⟩) hint_inv2
      _ = η₁ * M₁ * (∫ y in η..η₁, (y ^ 2)⁻¹) :=
          intervalIntegral.integral_const_mul _ _
      _ = η₁ * M₁ * (η⁻¹ - η₁⁻¹) := by rw [hinv2_eq]
      _ ≤ η₁ * M₁ * η⁻¹ := by
          gcongr; linarith [inv_pos.mpr hη₁]
      _ = M₁ * (η₁ / η) := by ring
  have h1_le_ratio : 1 ≤ η₁ / η := (one_le_div hη).mpr hη_le
  have htri : ‖(A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤
      ‖(A - ((x : ℂ) + (η₁ : ℂ) * I) • 1)⁻¹ p q‖ +
        ‖(A - ((x : ℂ) + (η₁ : ℂ) * I) • 1)⁻¹ p q -
          (A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ := by
    simpa [norm_sub_rev] using norm_le_norm_add_norm_sub'
      ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q)
      ((A - ((x : ℂ) + (η₁ : ℂ) * I) • 1)⁻¹ p q)
  calc ‖(A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖
      ≤ M₁ + M₁ * (η₁ / η) := htri.trans (add_le_add (hbd p q) hdiff_le)
    _ ≤ M₁ * (η₁ / η) + M₁ * (η₁ / η) := by nlinarith
    _ = 2 * M₁ * (η₁ / η) := by ring

private lemma sum_sum_norm_symmElementary_le (a b : Fin N) :
    ∑ r : Fin N, ∑ s : Fin N, ‖Matrix.symmElementary a b r s‖ ≤ 2 := by
  have hsingle (u v : Fin N) :
      ∑ r : Fin N, ∑ s : Fin N, ‖Matrix.single u v (1 : ℂ) r s‖ = 1 := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro s _ hs; simp [hs.symm]
      · simp
    · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ by simp [hr.symm]
    · simp
  by_cases hab : a = b
  · subst hab
    rw [Matrix.symmElementary_self, hsingle a a]
    norm_num
  · rw [Matrix.symmElementary_of_ne hab]
    calc ∑ r : Fin N, ∑ s : Fin N,
            ‖(Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) r s‖
        ≤ ∑ r : Fin N, ∑ s : Fin N,
            (‖Matrix.single a b (1 : ℂ) r s‖ + ‖Matrix.single b a (1 : ℂ) r s‖) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ norm_add_le _ _
      _ = (∑ r : Fin N, ∑ s : Fin N, ‖Matrix.single a b (1 : ℂ) r s‖) +
            (∑ r : Fin N, ∑ s : Fin N, ‖Matrix.single b a (1 : ℂ) r s‖) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 2 := by rw [hsingle a b, hsingle b a]; norm_num

/-- **Algebraic single-entry resolvent bootstrap**: if `‖(A - z • 1)⁻¹ p q‖ ≤ M`
for all `p, q` and `2 * |t| * M ≤ 1 / 2`, then
`‖(A + t • symmElementary a b - z • 1)⁻¹ p q‖ ≤ 2 * M`. -/
theorem norm_resolvent_add_smul_symmElementary_le (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    {t M : ℝ} (hM : 0 ≤ M) (ht : 2 * |t| * M ≤ 1 / 2)
    (hbd : ∀ p q : Fin N, ‖(A - z • 1)⁻¹ p q‖ ≤ M) (a b p q : Fin N) :
    ‖(A + t • Matrix.symmElementary a b - z • 1)⁻¹ p q‖ ≤ 2 * M := by
  set B := Matrix.symmElementary a b
  set G₀ := (A - z • 1)⁻¹
  set G₁ := (A + t • B - z • 1)⁻¹
  have hA₁ : (A + t • B).IsHermitian :=
    hA.add ((Matrix.isHermitian_symmElementary a b).smul (by simp [IsSelfAdjoint]))
  have hu₀ := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  have hu₁ := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA₁.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  have hres : G₁ - G₀ = -((t : ℂ) • (G₀ * B * G₁)) := by
    have hmul : (A - z • 1) * (G₁ - G₀) = -((t : ℂ) • (B * G₁)) := by
      have h1 : (A - z • 1) = (A + t • B - z • 1) - (t : ℂ) • B := by
        ext u v; simp [Complex.real_smul]; ring
      rw [mul_sub, Matrix.mul_nonsing_inv _ hu₀, h1, sub_mul, Matrix.mul_nonsing_inv _ hu₁,
        smul_mul_assoc, sub_sub_cancel_left]
    calc G₁ - G₀ = 1 * (G₁ - G₀) := (Matrix.one_mul _).symm
      _ = (G₀ * (A - z • 1)) * (G₁ - G₀) := by rw [Matrix.nonsing_inv_mul _ hu₀]
      _ = G₀ * ((A - z • 1) * (G₁ - G₀)) := Matrix.mul_assoc _ _ _
      _ = G₀ * -((t : ℂ) • (B * G₁)) := by rw [hmul]
      _ = -((t : ℂ) • (G₀ * B * G₁)) := by simp [Matrix.mul_assoc]
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  set S : ℝ := Finset.univ.sup' hne (fun uv : Fin N × Fin N ↦ ‖G₁ uv.1 uv.2‖)
  have hS_nn : 0 ≤ S := (norm_nonneg _).trans (Finset.le_sup' (f := fun uv : Fin N × Fin N ↦
    ‖G₁ uv.1 uv.2‖) (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))
  have hS_le : ∀ u v : Fin N, ‖G₁ u v‖ ≤ M + (1 / 2 : ℝ) * S := fun u v ↦ by
    have hprod : ‖(G₀ * B * G₁) u v‖ ≤ 2 * M * S := by
      have hexp :
          (G₀ * B * G₁) u v = ∑ r : Fin N, ∑ s : Fin N, G₀ u r * B r s * G₁ s v := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hexp]
      calc ‖∑ r : Fin N, ∑ s : Fin N, G₀ u r * B r s * G₁ s v‖
          ≤ ∑ r : Fin N, ∑ s : Fin N, ‖G₀ u r * B r s * G₁ s v‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ r : Fin N, ∑ s : Fin N, ‖B r s‖ * (M * S) := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
            rw [norm_mul, norm_mul]
            have h1 : ‖G₀ u r‖ ≤ M := hbd u r
            have h2 : ‖G₁ s v‖ ≤ S := Finset.le_sup'
              (f := fun uv : Fin N × Fin N ↦ ‖G₁ uv.1 uv.2‖) (Finset.mem_univ (s, v))
            have h3 : ‖G₀ u r‖ * ‖G₁ s v‖ ≤ M * S :=
              mul_le_mul h1 h2 (norm_nonneg _) hM
            calc ‖G₀ u r‖ * ‖B r s‖ * ‖G₁ s v‖
                = ‖B r s‖ * (‖G₀ u r‖ * ‖G₁ s v‖) := by ring
              _ ≤ ‖B r s‖ * (M * S) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = (∑ r : Fin N, ∑ s : Fin N, ‖B r s‖) * (M * S) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ 2 * (M * S) :=
            mul_le_mul_of_nonneg_right (sum_sum_norm_symmElementary_le a b) (mul_nonneg hM hS_nn)
        _ = 2 * M * S := by ring
    have heq : G₁ u v = G₀ u v + -((t : ℂ) * (G₀ * B * G₁) u v) := by
      have h := congrFun (congrFun hres u) v
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h
      linear_combination h
    calc ‖G₁ u v‖
        ≤ ‖G₀ u v‖ + ‖-((t : ℂ) * (G₀ * B * G₁) u v)‖ := by
          rw [heq]; exact norm_add_le _ _
      _ = ‖G₀ u v‖ + |t| * ‖(G₀ * B * G₁) u v‖ := by
          rw [norm_neg, norm_mul, Complex.norm_real]; rfl
      _ ≤ M + |t| * (2 * M * S) :=
          add_le_add (hbd u v) (mul_le_mul_of_nonneg_left hprod (abs_nonneg t))
      _ = M + (2 * |t| * M) * S := by ring
      _ ≤ M + (1 / 2 : ℝ) * S := by nlinarith
  have hS_bd : S ≤ M + (1 / 2 : ℝ) * S :=
    Finset.sup'_le hne _ fun uv _ ↦ hS_le uv.1 uv.2
  have hS_2M : S ≤ 2 * M := by linarith
  exact (Finset.le_sup' (f := fun uv : Fin N × Fin N ↦ ‖G₁ uv.1 uv.2‖)
    (Finset.mem_univ (p, q))).trans hS_2M

end ResolventVerticalAndBootstrap

/-! ### 2. Smoothed counting function, exact FTC-in-`x` derivatives, and `smoothStep` -/

section SmoothedCountAndDerivatives

variable {N : ℕ}

/-- Smoothed spectral counting function
`𝒩_η(A, E) = π⁻¹ ∫_{-4}^E Im tr((A - (x + i η) • 1)⁻¹) dx`. -/
def bggSmoothCnt (A : Matrix (Fin N) (Fin N) ℂ) (η E : ℝ) : ℝ :=
  (Real.pi)⁻¹ *
    ∫ x in (-4 : ℝ)..E, (((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im

/-- Definitional expansion of `ProbabilityTheory.bggSmoothCnt`. -/
theorem bggSmoothCnt_def (A : Matrix (Fin N) (Fin N) ℂ) (η E : ℝ) :
    bggSmoothCnt A η E =
      (Real.pi)⁻¹ *
        ∫ x in (-4 : ℝ)..E, (((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im := (rfl)

/-- At `E = -4`, `bggSmoothCnt` vanishes. -/
@[simp] theorem smoothedCount_neg_four (A : Matrix (Fin N) (Fin N) ℂ) (η : ℝ) :
    bggSmoothCnt A η (-4) = 0 := by
  simp [bggSmoothCnt_def]

private def traceCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap

private def mulLeftTraceImCLM {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp
    ((traceCLM N).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ) B))

/-- For Hermitian `A` and `0 < η`, `E ↦ bggSmoothCnt A η E` is continuous on `ℝ`. -/
theorem continuous_smoothedCount {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {η : ℝ} (hη : 0 < η) :
    Continuous (fun E : ℝ ↦ bggSmoothCnt A η E) := by
  have htr :
      Continuous (fun x : ℝ ↦ (((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im) :=
    Complex.continuous_im.comp ((traceCLM N).continuous.comp
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_resolvent_re hA hη.ne' x).continuousAt))
  have heq : (fun E : ℝ ↦ bggSmoothCnt A η E) =
      fun E ↦ (Real.pi)⁻¹ * ∫ x in (-4 : ℝ)..E,
        (((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im :=
    funext fun E ↦ bggSmoothCnt_def A η E
  rw [heq]
  exact continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ htr.intervalIntegrable a b) (-4))

private lemma contDiff_iteratedDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ ∞ g) : ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k g)
  | 0 => by simpa only [iteratedDeriv_zero] using hg
  | k + 1 => by
      rw [iteratedDeriv_succ']
      exact contDiff_iteratedDeriv_infty (contDiff_infty_iff_deriv.mp hg).2 k

private lemma iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E}
    (hg : ContDiff ℝ ∞ g) : ∀ (k : ℕ) (t : ℝ),
    iteratedDeriv k (fun u : ℝ ↦ L (g u)) t = L (iteratedDeriv k g t)
  | 0, t => rfl
  | k + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun u : ℝ ↦ L (g u)) = fun u ↦ L (iteratedDeriv k g u) :=
      funext (iteratedDeriv_clm_comp L hg k)
    rw [heq]
    exact (L.hasFDerivAt.comp_hasDerivAt t
      (((contDiff_iteratedDeriv_infty hg k).differentiable (by simp) t).hasDerivAt)).deriv

private lemma iteratedDeriv_const_zero_of_pos {c : ℝ} {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    iteratedDeriv m (fun _ : ℝ ↦ c) t = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  rw [iteratedDeriv_succ']
  have h0 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  rw [h0]
  induction m' generalizing t with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ, funext ih, deriv_const]

/-- **Exact FTC-in-`x` first derivative of `bggSmoothCnt`**: differentiating `bggSmoothCnt`
along a Hermitian perturbation `A + t • B` eliminates the `x`-integral completely. -/
theorem hasDerivAt_smoothedCount_add_smul {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) (E t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η E)
      (-(Real.pi)⁻¹ *
        (((B * (A + t • B - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im -
          ((B * (A + t • B -
            (((-4 : ℝ) : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im)) t := by
  have hz_im (x : ℝ) : (((x : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hAt (s : ℝ) : (A + s • B).IsHermitian :=
    hA.add (hB.smul (by simp [IsSelfAdjoint]))
  set F : ℝ → ℝ → ℝ := fun s x ↦
    (((A + s • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im
  set F' : ℝ → ℝ → ℝ := fun s x ↦
    (-(((A + s • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ * B *
      (A + s • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace)).im
  have hF_diff (x s : ℝ) : HasDerivAt (fun u : ℝ ↦ F u x) (F' s x) s := by
    have hR := Matrix.hasDerivAt_perturbedResolvent hA hB (hz_im x) s
    have htr := (Complex.imCLM.comp (traceCLM N)).hasFDerivAt.comp_hasDerivAt s hR
    exact htr.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by
        simp [F, Matrix.perturbedResolvent_def, traceCLM])
      |>.congr_deriv (by simp [F', Matrix.perturbedResolvent_def, traceCLM])
  have hF_cont_x (s : ℝ) : Continuous (fun x : ℝ ↦ F s x) :=
    Complex.continuous_im.comp ((traceCLM N).continuous.comp
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_resolvent_re (hAt s) hη.ne' x).continuousAt))
  have hF'_cont_x (s : ℝ) : Continuous (fun x : ℝ ↦ F' s x) := by
    have hR_cont :
        Continuous (fun x : ℝ ↦ (A + s • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_resolvent_re (hAt s) hη.ne' x).continuousAt
    exact Complex.continuous_im.comp (continuous_neg.comp ((traceCLM N).continuous.comp
      ((hR_cont.mul continuous_const).mul hR_cont)))
  have hF'_bd (s x : ℝ) : ‖F' s x‖ ≤ (N : ℝ) * ‖B‖ / η ^ 2 := by
    set R := (A + s • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹
    have hR_op : ‖R‖ ≤ η⁻¹ := by
      have hz_im' : RCLike.im ((x : ℂ) + (η : ℂ) * I) ≠ 0 := by simp [hη.ne']
      have h := (hAt s).l2_opNorm_inv_sub_smul_one_le hz_im'
      simpa [R, abs_of_pos hη] using h
    have hprod_op : ‖R * B * R‖ ≤ ‖B‖ / η ^ 2 := by
      calc ‖R * B * R‖ ≤ ‖R‖ * ‖B‖ * ‖R‖ :=
            (norm_mul_le (R * B) R).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le R B) (norm_nonneg R))
        _ ≤ η⁻¹ * ‖B‖ * η⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hR_op (norm_nonneg B)) hR_op
              (norm_nonneg R) (by positivity)
        _ = ‖B‖ / η ^ 2 := by ring
    have htr_le : ‖(R * B * R).trace‖ ≤ (N : ℝ) * ‖R * B * R‖ := by
      rw [Matrix.trace]
      calc ‖∑ p : Fin N, (R * B * R) p p‖
          ≤ ∑ p : Fin N, ‖(R * B * R) p p‖ := norm_sum_le _ _
        _ ≤ ∑ _p : Fin N, ‖R * B * R‖ :=
            Finset.sum_le_sum fun p _ ↦ Matrix.norm_apply_le_l2_opNorm (R * B * R) p p
        _ = (N : ℝ) * ‖R * B * R‖ := by simp
    calc ‖F' s x‖
        = |(-((R * B * R).trace)).im| := rfl
      _ ≤ ‖-((R * B * R).trace)‖ := Complex.abs_im_le_norm _
      _ = ‖(R * B * R).trace‖ := norm_neg _
      _ ≤ (N : ℝ) * (‖B‖ / η ^ 2) :=
          htr_le.trans (mul_le_mul_of_nonneg_left hprod_op (Nat.cast_nonneg N))
      _ = (N : ℝ) * ‖B‖ / η ^ 2 := by ring
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Set.univ) (F := F) (F' := F') (x₀ := t) (a := -4) (b := E)
    Filter.univ_mem (.of_forall fun s ↦ (hF_cont_x s).aestronglyMeasurable)
    ((hF_cont_x t).intervalIntegrable (-4) E) (hF'_cont_x t).aestronglyMeasurable
    (.of_forall fun x _ s _ ↦ hF'_bd s x) intervalIntegrable_const
    (.of_forall fun x _ s _ ↦ hF_diff x s)
  have hftc_x : ∫ x in (-4 : ℝ)..E, F' t x =
      -(((B * (A + t • B - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im -
        ((B * (A + t • B - (((-4 : ℝ) : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im) := by
    have hd_x (x : ℝ) : HasDerivAt
        (fun u : ℝ ↦ -((B * (A + t • B - ((u : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im)
        (F' t x) x := by
      have h1 := ((mulLeftTraceImCLM B).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_resolvent_re (hAt t) hη.ne' x)).neg
      refine h1.congr_deriv ?_
      set R := (A + t • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹
      have hcyc : (B * (R * R)).trace = (R * B * R).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (B * R) R, Matrix.mul_assoc]
      simp [mulLeftTraceImCLM, traceCLM, F', R, hcyc]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd_x x)
      ((hF'_cont_x t).intervalIntegrable (-4) E)
    linarith
  have hsc : (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η E) =
      fun s ↦ (Real.pi)⁻¹ * ∫ x in (-4 : ℝ)..E, F s x := by
    funext s; rw [bggSmoothCnt_def]
  rw [hsc]
  have hmul := hparam.2.const_mul (Real.pi)⁻¹
  rw [hftc_x] at hmul
  exact hmul.congr_deriv (by ring)

/-- Along a Hermitian line `A + t • B` with `0 < η`, `bggSmoothCnt` is `C^∞`. -/
theorem contDiff_smoothedCount_add_smul {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) (E : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η E) := by
  have hz_im (x : ℝ) : (((x : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothedCount_add_smul hA hB hη E t).differentiableAt, ?_⟩
  have hderiv_eq : deriv (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η E) =
      fun t : ℝ ↦ -(Real.pi)⁻¹ *
        (mulLeftTraceImCLM B (Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) t) -
         mulLeftTraceImCLM B
           (Matrix.perturbedResolvent A B (((-4 : ℝ) : ℂ) + (η : ℂ) * I) t)) := by
    funext t
    rw [(hasDerivAt_smoothedCount_add_smul hA hB hη E t).deriv]
    simp [mulLeftTraceImCLM, traceCLM, Matrix.perturbedResolvent_def]
  rw [hderiv_eq]
  exact contDiff_const.mul
    (((mulLeftTraceImCLM B).contDiff.comp
        (Matrix.contDiff_perturbedResolvent hA hB (hz_im E))).sub
      ((mulLeftTraceImCLM B).contDiff.comp
        (Matrix.contDiff_perturbedResolvent hA hB (hz_im (-4)))))

/-- Exact `(k + 1)`-th derivative formula for `bggSmoothCnt (A + t • B) η E`, eliminating the
`x`-integral completely. -/
theorem iteratedDeriv_smoothedCount_add_smul {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) (E : ℝ)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 1) (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η E) t =
      -(Real.pi)⁻¹ * ((-1 : ℝ) ^ k * (k.factorial : ℝ)) *
        ((((B * (A + t • B - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ (k + 1)).trace).im -
         (((B * (A + t • B - (((-4 : ℝ) : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^
           (k + 1)).trace).im) := by
  have hz_im (x : ℝ) : (((x : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hderiv_eq : deriv (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η E) =
      fun u : ℝ ↦ -(Real.pi)⁻¹ *
        (mulLeftTraceImCLM B (Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) u) -
         mulLeftTraceImCLM B
           (Matrix.perturbedResolvent A B (((-4 : ℝ) : ℂ) + (η : ℂ) * I) u)) := by
    funext u
    rw [(hasDerivAt_smoothedCount_add_smul hA hB hη E u).deriv]
    simp [mulLeftTraceImCLM, traceCLM, Matrix.perturbedResolvent_def]
  have hid_x (x : ℝ) :
      iteratedDeriv k
        (fun u : ℝ ↦ mulLeftTraceImCLM B
          (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u)) t =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        (((B * (A + t • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ (k + 1)).trace).im := by
    rw [iteratedDeriv_clm_comp (mulLeftTraceImCLM B)
      (Matrix.contDiff_perturbedResolvent hA hB (hz_im x)) k t,
      Matrix.iteratedDeriv_perturbedResolvent hA hB (hz_im x) k t]
    set R := Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) t
    have hpow : B * (R * (B * R) ^ k) = (B * R) ^ (k + 1) := by
      rw [← Matrix.mul_assoc, ← pow_succ']
    have hsmul : ((-1 : ℂ) ^ k * (k.factorial : ℂ)) =
        (((-1 : ℝ) ^ k * (k.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    have hlin : mulLeftTraceImCLM B (((-1 : ℂ) ^ k * (k.factorial : ℂ)) • (R * (B * R) ^ k)) =
        (-1 : ℝ) ^ k * (k.factorial : ℝ) * (((B * R) ^ (k + 1)).trace).im := by
      rw [hsmul]
      change (((B * ((((-1 : ℝ) ^ k * (k.factorial : ℝ) : ℝ) : ℂ) •
        (R * (B * R) ^ k))).trace).im) = _
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hpow, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simpa [R, Matrix.perturbedResolvent_def] using hlin
  rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_const_mul_field]
  have h1 : ContDiff ℝ ∞ (fun u : ℝ ↦
      mulLeftTraceImCLM B (Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) u)) :=
    (mulLeftTraceImCLM B).contDiff.comp (Matrix.contDiff_perturbedResolvent hA hB (hz_im E))
  have h2 : ContDiff ℝ ∞ (fun u : ℝ ↦
      mulLeftTraceImCLM B
        (Matrix.perturbedResolvent A B (((-4 : ℝ) : ℂ) + (η : ℂ) * I) u)) :=
    (mulLeftTraceImCLM B).contDiff.comp (Matrix.contDiff_perturbedResolvent hA hB (hz_im (-4)))
  rw [iteratedDeriv_fun_sub (h1.contDiffAt.of_le (by exact_mod_cast le_top))
    (h2.contDiffAt.of_le (by exact_mod_cast le_top)), hid_x E, hid_x (-4)]
  ring

private lemma symmElementary_mul_row_bound (a b : Fin N) (R : Matrix (Fin N) (Fin N) ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ p q : Fin N, ‖R p q‖ ≤ M) :
    (∀ p q : Fin N, p ∉ ({a, b} : Finset (Fin N)) →
      (Matrix.symmElementary a b * R) p q = 0) ∧
    (∀ p q : Fin N, ‖(Matrix.symmElementary a b * R) p q‖ ≤ M) := by
  have hrow_zero (p : Fin N) (hp : p ∉ ({a, b} : Finset (Fin N))) (r : Fin N) :
      Matrix.symmElementary a b p r = 0 := by
    have hpa : p ≠ a := fun h ↦ hp (by simp [h])
    have hpb : p ≠ b := fun h ↦ hp (by simp [h])
    by_cases hab : a = b
    · subst hab; simp [hpa.symm]
    · simp [Matrix.symmElementary_of_ne hab, hpa.symm, hpb.symm]
  have hrow_sum (p : Fin N) : ∑ r : Fin N, ‖Matrix.symmElementary a b p r‖ ≤ 1 := by
    by_cases hab : a = b
    · subst hab
      rw [Matrix.symmElementary_self]
      by_cases hpa : p = a
      · subst hpa
        rw [Finset.sum_eq_single p]
        · simp
        · intro r _ hr; simp [hr.symm]
        · simp
      · rw [Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hpa]]; norm_num
    · rw [Matrix.symmElementary_of_ne hab]
      by_cases hpa : p = a
      · subst hpa
        rw [Finset.sum_eq_single b]
        · simp [hab]
        · intro r _ hr; simp [hr.symm, Ne.symm hab]
        · simp
      · by_cases hpb : p = b
        · subst hpb
          rw [Finset.sum_eq_single a]
          · simp [Ne.symm hab]
          · intro r _ hr; simp [hr.symm, hab]
          · simp
        · rw [Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hpa, Ne.symm hpb]]
          norm_num
  refine ⟨fun p q hp ↦ ?_, fun p q ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hrow_zero p hp r, zero_mul]
  · rw [Matrix.mul_apply]
    calc ‖∑ r : Fin N, Matrix.symmElementary a b p r * R r q‖
        ≤ ∑ r : Fin N, ‖Matrix.symmElementary a b p r * R r q‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin N, ‖Matrix.symmElementary a b p r‖ * M :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hR r q) (norm_nonneg _)
      _ = (∑ r : Fin N, ‖Matrix.symmElementary a b p r‖) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hrow_sum p) hM
      _ = M := one_mul M

private lemma pow_symmElementary_mul_bound (a b : Fin N) (R : Matrix (Fin N) (Fin N) ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ p q : Fin N, ‖R p q‖ ≤ M) :
    ∀ k : ℕ,
      (∀ p q : Fin N, p ∉ ({a, b} : Finset (Fin N)) →
        ((Matrix.symmElementary a b * R) ^ (k + 1)) p q = 0) ∧
      (∀ p q : Fin N,
        ‖((Matrix.symmElementary a b * R) ^ (k + 1)) p q‖ ≤ 2 ^ k * M ^ (k + 1))
  | 0 => by
      simpa using symmElementary_mul_row_bound a b R hM hR
  | k + 1 => by
      obtain ⟨h0_1, hbd_1⟩ := symmElementary_mul_row_bound a b R hM hR
      obtain ⟨h0_k, hbd_k⟩ := pow_symmElementary_mul_bound a b R hM hR k
      set X := Matrix.symmElementary a b * R
      have hcard : ({a, b} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
      refine ⟨fun p q hp ↦ ?_, fun p q ↦ ?_⟩
      · rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [h0_1 p r hp, zero_mul]
      · rw [pow_succ', Matrix.mul_apply]
        have hsum_sub : ∑ r : Fin N, X p r * (X ^ (k + 1)) r q =
            ∑ r ∈ ({a, b} : Finset (Fin N)), X p r * (X ^ (k + 1)) r q := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
            rw [h0_k r q hr, mul_zero]
        rw [hsum_sub]
        calc ‖∑ r ∈ ({a, b} : Finset (Fin N)), X p r * (X ^ (k + 1)) r q‖
            ≤ ∑ r ∈ ({a, b} : Finset (Fin N)), ‖X p r * (X ^ (k + 1)) r q‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _r ∈ ({a, b} : Finset (Fin N)), M * (2 ^ k * M ^ (k + 1)) :=
              Finset.sum_le_sum fun r _ ↦ by
                rw [norm_mul]
                exact mul_le_mul (hbd_1 p r) (hbd_k r q) (norm_nonneg _) hM
          _ = (({a, b} : Finset (Fin N)).card : ℝ) * (M * (2 ^ k * M ^ (k + 1))) := by simp
          _ ≤ 2 * (M * (2 ^ k * M ^ (k + 1))) := by
              gcongr; exact_mod_cast hcard
          _ = 2 ^ (k + 1) * M ^ (k + 2) := by ring

/-- Rank-2 trace bound: `‖((symmElementary a b * R)^k).trace‖ ≤ (2 * M)^k` for `k ≥ 1`
whenever `‖R p q‖ ≤ M` entrywise. -/
theorem norm_trace_pow_symmElementary_mul_le (a b : Fin N) (R : Matrix (Fin N) (Fin N) ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ p q : Fin N, ‖R p q‖ ≤ M) (k : ℕ) :
    ‖((Matrix.symmElementary a b * R) ^ (k + 1)).trace‖ ≤ (2 * M) ^ (k + 1) := by
  obtain ⟨h0, hbd⟩ := pow_symmElementary_mul_bound a b R hM hR k
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have hsub : ∑ p : Fin N, ((Matrix.symmElementary a b * R) ^ (k + 1)) p p =
      ∑ p ∈ ({a, b} : Finset (Fin N)), ((Matrix.symmElementary a b * R) ^ (k + 1)) p p := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ h0 p p hp
  rw [hsub]
  have hcard : ({a, b} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
  calc ‖∑ p ∈ ({a, b} : Finset (Fin N)), ((Matrix.symmElementary a b * R) ^ (k + 1)) p p‖
      ≤ ∑ p ∈ ({a, b} : Finset (Fin N)),
          ‖((Matrix.symmElementary a b * R) ^ (k + 1)) p p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ ({a, b} : Finset (Fin N)), 2 ^ k * M ^ (k + 1) :=
        Finset.sum_le_sum fun p _ ↦ hbd p p
    _ = (({a, b} : Finset (Fin N)).card : ℝ) * (2 ^ k * M ^ (k + 1)) := by simp
    _ ≤ 2 * (2 ^ k * M ^ (k + 1)) := by gcongr; exact_mod_cast hcard
    _ = (2 * M) ^ (k + 1) := by rw [mul_pow]; ring

/-- Entrywise derivative bound for `bggSmoothCnt` along `symmElementary a b` (NO `1 / η` or `N`
factor!): `|d^j/dt^j bggSmoothCnt (A + t • B) η E| ≤ j! * (2 * M)^j` for all `j ≥ 1`. -/
theorem abs_iteratedDeriv_smoothedCount_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (a b : Fin N) {η E t M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hE : ∀ p q : Fin N,
      ‖(A + t • Matrix.symmElementary a b -
        ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ M)
    (h4 : ∀ p q : Fin N,
      ‖(A + t • Matrix.symmElementary a b -
        (((-4 : ℝ) : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ M)
    {j : ℕ} (hj : 1 ≤ j) :
    |iteratedDeriv j
      (fun s : ℝ ↦ bggSmoothCnt (A + s • Matrix.symmElementary a b) η E) t| ≤
      (j.factorial : ℝ) * (2 * M) ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [iteratedDeriv_smoothedCount_add_smul hA (Matrix.isHermitian_symmElementary a b) hη E k t]
  have hpi : (2 : ℝ) / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have htr_E := norm_trace_pow_symmElementary_mul_le a b _ hM hE k
  have htr_4 := norm_trace_pow_symmElementary_mul_le a b _ hM h4 k
  have hdiff : |(((Matrix.symmElementary a b *
      (A + t • Matrix.symmElementary a b -
        ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ (k + 1)).trace).im -
      (((Matrix.symmElementary a b *
      (A + t • Matrix.symmElementary a b -
        (((-4 : ℝ) : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ (k + 1)).trace).im| ≤
      2 * (2 * M) ^ (k + 1) := by
    refine (abs_sub _ _).trans (add_le_add
      ((Complex.abs_im_le_norm _).trans htr_E) ((Complex.abs_im_le_norm _).trans htr_4))
      |>.trans_eq (by ring)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  calc (Real.pi)⁻¹ * (k.factorial : ℝ) *
          |(((Matrix.symmElementary a b *
              (A + t • Matrix.symmElementary a b -
                ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ (k + 1)).trace).im -
            (((Matrix.symmElementary a b *
              (A + t • Matrix.symmElementary a b -
                (((-4 : ℝ) : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ (k + 1)).trace).im|
      ≤ (Real.pi)⁻¹ * (k.factorial : ℝ) * (2 * (2 * M) ^ (k + 1)) := by gcongr
    _ = ((2 : ℝ) / Real.pi) * (k.factorial : ℝ) * (2 * M) ^ (k + 1) := by ring
    _ ≤ 1 * ((k + 1).factorial : ℝ) * (2 * M) ^ (k + 1) := by gcongr
    _ = ((k + 1).factorial : ℝ) * (2 * M) ^ (k + 1) := by ring

/-- Smooth step function equal to `0` on `(-∞, 1/3]` and `1` on `[2/3, ∞)`. -/
def smoothStep (u : ℝ) : ℝ := Real.smoothTransition (3 * u - 1)

/-- Definitional expansion of `ProbabilityTheory.smoothStep`. -/
theorem smoothStep_def (u : ℝ) : smoothStep u = Real.smoothTransition (3 * u - 1) := (rfl)

theorem smoothStep_nonneg (u : ℝ) : 0 ≤ smoothStep u := Real.smoothTransition.nonneg _

theorem smoothStep_le_one (u : ℝ) : smoothStep u ≤ 1 := Real.smoothTransition.le_one _

theorem smoothStep_zero_of_le {u : ℝ} (hu : u ≤ 1 / 3) : smoothStep u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothStep_one_of_ge {u : ℝ} (hu : 2 / 3 ≤ u) : smoothStep u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

@[simp] theorem smoothStep_zero : smoothStep 0 = 0 := smoothStep_zero_of_le (by norm_num)

@[simp] theorem smoothStep_one : smoothStep 1 = 1 := smoothStep_one_of_ge (by norm_num)

theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Pointwise comparison between `smoothStep (u - j)` and the discrete indicator
`1_{j + 1 ≤ n}`. -/
theorem abs_smoothStep_sub_indicator_le (u : ℝ) (j n : ℕ) :
    |smoothStep (u - (j : ℝ)) - (if j + 1 ≤ n then (1 : ℝ) else 0)| ≤
      3 * |u - (n : ℝ)| := by
  by_cases hclose : |u - (n : ℝ)| ≤ 1 / 3
  · rcases abs_le.mp hclose with ⟨hlo, hhi⟩
    split_ifs with hjn
    · have hge : (2 / 3 : ℝ) ≤ u - (j : ℝ) := by
        have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
      rw [smoothStep_one_of_ge hge, sub_self, abs_zero]; positivity
    · have hle : u - (j : ℝ) ≤ 1 / 3 := by
        have : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Nat.not_le.mp hjn)
        linarith
      rw [smoothStep_zero_of_le hle, sub_self, abs_zero]; positivity
  · push Not at hclose
    have h01 : |smoothStep (u - (j : ℝ)) - (if j + 1 ≤ n then (1 : ℝ) else 0)| ≤ 1 := by
      have h0 := smoothStep_nonneg (u - (j : ℝ))
      have h1 := smoothStep_le_one (u - (j : ℝ))
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    linarith

/-- Every derivative of `smoothStep` of order `r ≤ k` is globally bounded on `ℝ`. -/
theorem exists_iteratedDeriv_smoothStep_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r ≤ k, ∀ u : ℝ, |iteratedDeriv r smoothStep u| ≤ C := by
  have hbd_each (r : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |iteratedDeriv r smoothStep u| ≤ C := by
    have hcont : Continuous (fun u : ℝ ↦ |iteratedDeriv r smoothStep u|) :=
      continuous_abs.comp
        (contDiff_smoothStep.continuous_iteratedDeriv r (by exact_mod_cast le_top))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max 1 (max M 0), by positivity, fun u ↦ ?_⟩
    by_cases hmem : u ∈ Icc (0 : ℝ) 1
    · have h := hM u hmem
      rw [Real.norm_eq_abs, abs_abs] at h
      exact h.trans ((le_max_left M 0).trans (le_max_right 1 _))
    · cases r with
      | zero =>
        simp only [iteratedDeriv_zero, abs_of_nonneg (smoothStep_nonneg u)]
        exact (smoothStep_le_one u).trans (le_max_left 1 _)
      | succ r' =>
        have hzero : iteratedDeriv (r' + 1) smoothStep u = 0 := by
          rcases not_and_or.mp hmem with hlt | hgt
          · push Not at hlt
            have hev : smoothStep =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds (by linarith : u < 1 / 3))
                fun v hv ↦ smoothStep_zero_of_le (le_of_lt hv)
            rw [hev.iteratedDeriv_eq (r' + 1),
              iteratedDeriv_const_zero_of_pos (Nat.succ_pos r')]
          · push Not at hgt
            have hev : smoothStep =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
              Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : 2 / 3 < u))
                fun v hv ↦ smoothStep_one_of_ge (le_of_lt hv)
            rw [hev.iteratedDeriv_eq (r' + 1),
              iteratedDeriv_const_zero_of_pos (Nat.succ_pos r')]
        rw [hzero, abs_zero]; positivity
  choose C hC_nn hC_bd using hbd_each
  refine ⟨max 1 (∑ r ∈ Finset.range (k + 1), C r), le_max_left _ _, fun r hr u ↦ ?_⟩
  refine (hC_bd r u).trans ?_
  have hle : C r ≤ ∑ j ∈ Finset.range (k + 1), C j :=
    Finset.single_le_sum (fun j _ ↦ hC_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  exact hle.trans (le_max_right _ _)

private lemma abs_iteratedDeriv_comp_le :
    ∀ (k : ℕ) {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∀ {t M_g : ℝ}, 1 ≤ M_g →
      (∀ j, 1 ≤ j → j ≤ k → |iteratedDeriv j g t| ≤ (j.factorial : ℝ) * M_g ^ j) →
      |iteratedDeriv k (f ∘ g) t| ≤
        ((2 : ℝ) ^ k * (k.factorial : ℝ) * M_g ^ k) *
          (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            (fun r ↦ |iteratedDeriv r f (g t)|)
  | 0, f, g, _, _, t, _, _, _ => by simp
  | k + 1, f, g, hf, hg, t, M_g, hMg, hg_bd => by
      have hderiv_comp : deriv (f ∘ g) = (deriv f ∘ g) * deriv g := by
        funext s
        exact ((hf.differentiable (by simp) (g s)).hasDerivAt.comp s
          (hg.differentiable (by simp) s).hasDerivAt).deriv
      have hdf : ContDiff ℝ ∞ (deriv f) := contDiff_infty_iff_deriv.mp hf |>.2
      have hdg : ContDiff ℝ ∞ (deriv g) := contDiff_infty_iff_deriv.mp hg |>.2
      rw [iteratedDeriv_succ', hderiv_comp,
        iteratedDeriv_mul ((hdf.comp hg).contDiffAt.of_le (by exact_mod_cast le_top))
          (hdg.contDiffAt.of_le (by exact_mod_cast le_top))]
      set F_sup : ℝ := (Finset.range (k + 2)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun r ↦ |iteratedDeriv r f (g t)|)
      have hF_nn : 0 ≤ F_sup :=
        (abs_nonneg _).trans (Finset.le_sup' (f := fun r ↦ |iteratedDeriv r f (g t)|)
          (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
      have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
          |(k.choose i : ℝ) * iteratedDeriv i (deriv f ∘ g) t *
              iteratedDeriv (k - i) (deriv g) t| ≤
            ((2 : ℝ) ^ i * ((k + 1).factorial : ℝ) * M_g ^ (k + 1)) * F_sup := by
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hih := abs_iteratedDeriv_comp_le i hdf hg hMg
          (fun j hj1 hji ↦ hg_bd j hj1 (hji.trans (Nat.le_succ_of_le hi_le)))
        have hsup_le : (Finset.range (i + 1)).sup'
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            (fun r ↦ |iteratedDeriv r (deriv f) (g t)|) ≤ F_sup := by
          refine Finset.sup'_le _ _ fun r hr ↦ ?_
          have hr_le : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [← iteratedDeriv_succ']
          exact Finset.le_sup' (f := fun s ↦ |iteratedDeriv s f (g t)|)
            (Finset.mem_range.mpr (by omega))
        have hdg_le : |iteratedDeriv (k - i) (deriv g) t| ≤
            ((k - i + 1).factorial : ℝ) * M_g ^ (k - i + 1) := by
          rw [← iteratedDeriv_succ']
          exact hg_bd (k - i + 1) (by omega) (by omega)
        have hcomb : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i + 1).factorial : ℝ) ≤
            ((k + 1).factorial : ℝ) := by
          have h1 : k.choose i * i.factorial * (k - i).factorial = k.factorial :=
            Nat.choose_mul_factorial_mul_factorial hi_le
          have h2 : k.choose i * i.factorial * (k - i + 1).factorial =
              (k - i + 1) * k.factorial := by
            rw [Nat.factorial_succ]
            calc k.choose i * i.factorial * ((k - i + 1) * (k - i).factorial)
                = (k - i + 1) * (k.choose i * i.factorial * (k - i).factorial) := by ring
              _ = (k - i + 1) * k.factorial := by rw [h1]
          have h3 : (k - i + 1) * k.factorial ≤ (k + 1) * k.factorial :=
            Nat.mul_le_mul_right _ (by omega)
          rw [← Nat.factorial_succ] at h3
          exact_mod_cast h2 ▸ h3
        have hpow : M_g ^ i * M_g ^ (k - i + 1) = M_g ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (k.choose i : ℝ) * |iteratedDeriv i (deriv f ∘ g) t| *
                |iteratedDeriv (k - i) (deriv g) t|
            ≤ (k.choose i : ℝ) * (((2 : ℝ) ^ i * (i.factorial : ℝ) * M_g ^ i) * F_sup) *
                (((k - i + 1).factorial : ℝ) * M_g ^ (k - i + 1)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (hih.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity)))
                (Nat.cast_nonneg _)) hdg_le (abs_nonneg _) (by positivity)
          _ = ((2 : ℝ) ^ i *
                ((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i + 1).factorial : ℝ)) *
                (M_g ^ i * M_g ^ (k - i + 1))) * F_sup := by ring
          _ ≤ ((2 : ℝ) ^ i * ((k + 1).factorial : ℝ) * M_g ^ (k + 1)) * F_sup := by
              rw [hpow]; gcongr
      have hgeom : ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (k + 1) := by
        have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (k + 1)
        linarith
      calc |∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * iteratedDeriv i (deriv f ∘ g) t *
                iteratedDeriv (k - i) (deriv g) t|
          ≤ ∑ i ∈ Finset.range (k + 1),
              |(k.choose i : ℝ) * iteratedDeriv i (deriv f ∘ g) t *
                iteratedDeriv (k - i) (deriv g) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1),
              ((2 : ℝ) ^ i * ((k + 1).factorial : ℝ) * M_g ^ (k + 1)) * F_sup :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ i) *
              (((k + 1).factorial : ℝ) * M_g ^ (k + 1) * F_sup) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) * M_g ^ (k + 1) * F_sup) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * M_g ^ (k + 1)) * F_sup := by ring

private lemma contDiff_fin_prod : ∀ {d : ℕ} {h : Fin d → ℝ → ℝ},
    (∀ r, ContDiff ℝ ∞ (h r)) → ContDiff ℝ ∞ (fun s : ℝ ↦ ∏ r : Fin d, h r s)
  | 0, _, _ => by simpa only [Finset.univ_eq_empty, Finset.prod_empty] using contDiff_const
  | d + 1, h, hcd => by
      have hsplit : (fun s : ℝ ↦ ∏ r : Fin (d + 1), h r s) =
          (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) * h (Fin.last d) := by
        funext s; exact Fin.prod_univ_castSucc (fun r ↦ h r s)
      rw [hsplit]
      exact (contDiff_fin_prod fun r ↦ hcd r.castSucc).mul (hcd (Fin.last d))

private lemma abs_iteratedDeriv_fin_prod_le {k : ℕ} {C L t : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L) :
    ∀ (d : ℕ) (h : Fin d → ℝ → ℝ),
      (∀ r : Fin d, ContDiff ℝ ∞ (h r)) →
      (∀ r : Fin d, ∀ j ≤ k,
        |iteratedDeriv j (h r) t| ≤ C * (j.factorial : ℝ) * L ^ j) →
      ∀ j ≤ k,
        |iteratedDeriv j (fun s : ℝ ↦ ∏ r : Fin d, h r s) t| ≤
          ((k + 1 : ℝ) * C) ^ d * (j.factorial : ℝ) * L ^ j
  | 0, h, _, _, j, _ => by
      have hfn : (fun s : ℝ ↦ ∏ r : Fin 0, h r s) = fun _ ↦ (1 : ℝ) := by
        funext s; simp
      rw [hfn]
      cases j with
      | zero => simp
      | succ j' =>
        rw [iteratedDeriv_const_zero_of_pos (Nat.succ_pos j'), abs_zero]
        positivity
  | d + 1, h, hcd, hbd, j, hj => by
      have hsplit : (fun s : ℝ ↦ ∏ r : Fin (d + 1), h r s) =
          (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) * h (Fin.last d) := by
        funext s; exact Fin.prod_univ_castSucc (fun r ↦ h r s)
      have hcd_u : ContDiff ℝ ∞ (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) :=
        contDiff_fin_prod fun r ↦ hcd r.castSucc
      have hih := abs_iteratedDeriv_fin_prod_le hC hL d (fun r ↦ h r.castSucc)
        (fun r ↦ hcd r.castSucc) (fun r ↦ hbd r.castSucc)
      rw [hsplit, iteratedDeriv_mul (hcd_u.contDiffAt.of_le (by exact_mod_cast le_top))
        ((hcd (Fin.last d)).contDiffAt.of_le (by exact_mod_cast le_top))]
      calc |∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) *
                iteratedDeriv i (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) t *
                iteratedDeriv (j - i) (h (Fin.last d)) t|
          ≤ ∑ i ∈ Finset.range (j + 1),
              |(j.choose i : ℝ) *
                iteratedDeriv i (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) t *
                iteratedDeriv (j - i) (h (Fin.last d)) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (j + 1),
              ((k + 1 : ℝ) * C) ^ d * C * (j.factorial : ℝ) * L ^ j := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := hih i (hi_le.trans hj)
            have h2 := hbd (Fin.last d) (j - i) ((Nat.sub_le j i).trans hj)
            have hcomb : (j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ) =
                (j.factorial : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
            have hpow : L ^ i * L ^ (j - i) = L ^ j := by
              rw [← pow_add, Nat.add_sub_cancel' hi_le]
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            calc (j.choose i : ℝ) *
                    |iteratedDeriv i (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) t| *
                    |iteratedDeriv (j - i) (h (Fin.last d)) t|
                ≤ (j.choose i : ℝ) * (((k + 1 : ℝ) * C) ^ d * (i.factorial : ℝ) * L ^ i) *
                    (C * ((j - i).factorial : ℝ) * L ^ (j - i)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                    (abs_nonneg _) (by positivity)
              _ = ((k + 1 : ℝ) * C) ^ d * C *
                    ((j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ)) *
                    (L ^ i * L ^ (j - i)) := by ring
              _ = ((k + 1 : ℝ) * C) ^ d * C * (j.factorial : ℝ) * L ^ j := by
                  rw [hcomb, hpow]
        _ = (j + 1 : ℝ) * (((k + 1 : ℝ) * C) ^ d * C * (j.factorial : ℝ) * L ^ j) := by
            simp [Nat.cast_add, Nat.cast_one]
        _ ≤ (k + 1 : ℝ) * (((k + 1 : ℝ) * C) ^ d * C * (j.factorial : ℝ) * L ^ j) := by
            gcongr
        _ = ((k + 1 : ℝ) * C) ^ (d + 1) * (j.factorial : ℝ) * L ^ j := by rw [pow_succ]; ring

/-- Uniform derivative bound for finite products of
`smoothStep (bggSmoothCnt (A + t • B) η (E r) - c r)` with NO `M^d` blowup (only `M^j`!). -/
theorem exists_iteratedDeriv_prod_smoothStep_bound (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (_hA : A.IsHermitian)
        (a b : Fin N) {η t M : ℝ} (_hη : 0 < η) (_hM : 1 ≤ M)
        (E c : Fin d → ℝ),
        (∀ r : Fin d, ∀ p q : Fin N,
          ‖(A + t • Matrix.symmElementary a b -
            ((E r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ M) →
        (∀ p q : Fin N,
          ‖(A + t • Matrix.symmElementary a b -
            (((-4 : ℝ) : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ M) →
        ∀ j ≤ k,
          |iteratedDeriv j
            (fun s : ℝ ↦ ∏ r : Fin d,
              smoothStep (bggSmoothCnt
                (A + s • Matrix.symmElementary a b) η (E r) - c r)) t| ≤
            C * M ^ j := by
  obtain ⟨C_s, hCs_ge1, hCs_bd⟩ := exists_iteratedDeriv_smoothStep_bound k
  refine ⟨((k + 1 : ℝ) * C_s) ^ d * (k.factorial : ℝ) * (4 : ℝ) ^ k, by positivity, ?_⟩
  intro N A hA a b η t M hη hM E c hE h4 j hj
  set B := Matrix.symmElementary a b
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary a b
  set h : Fin d → ℝ → ℝ :=
    fun r s ↦ smoothStep (bggSmoothCnt (A + s • B) η (E r) - c r)
  have hcd (r : Fin d) : ContDiff ℝ ∞ (h r) :=
    contDiff_smoothStep.comp
      ((contDiff_smoothedCount_add_smul hA hB hη (E r)).sub contDiff_const)
  have hbd (r : Fin d) (l : ℕ) (hl : l ≤ k) :
      |iteratedDeriv l (h r) t| ≤ C_s * (l.factorial : ℝ) * (4 * M) ^ l := by
    have hg_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η (E r) - c r) :=
      (contDiff_smoothedCount_add_smul hA hB hη (E r)).sub contDiff_const
    have hg_bd (m : ℕ) (hm1 : 1 ≤ m) (_ : m ≤ l) :
        |iteratedDeriv m (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η (E r) - c r) t| ≤
          (m.factorial : ℝ) * (2 * M) ^ m := by
      have hsub : iteratedDeriv m (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η (E r) - c r) t =
          iteratedDeriv m (fun s : ℝ ↦ bggSmoothCnt (A + s • B) η (E r)) t := by
        rw [iteratedDeriv_fun_sub
          ((contDiff_smoothedCount_add_smul hA hB hη (E r)).contDiffAt.of_le
            (by exact_mod_cast le_top))
          (contDiffAt_const), iteratedDeriv_const_zero_of_pos hm1, sub_zero]
      rw [hsub]
      exact abs_iteratedDeriv_smoothedCount_le hA a b hη (by linarith) (hE r) h4 hm1
    have hcomp := abs_iteratedDeriv_comp_le l contDiff_smoothStep hg_cd (by linarith : 1 ≤ 2 * M)
      hg_bd
    have hsup : (Finset.range (l + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun q ↦
          |iteratedDeriv q smoothStep (bggSmoothCnt (A + t • B) η (E r) - c r)|) ≤ C_s :=
      Finset.sup'_le _ _ fun q hq ↦
        hCs_bd q ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans hl) _
    refine hcomp.trans ?_
    calc ((2 : ℝ) ^ l * (l.factorial : ℝ) * (2 * M) ^ l) *
            (Finset.range (l + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
              (fun q ↦ |iteratedDeriv q smoothStep (bggSmoothCnt (A + t • B) η (E r) - c r)|)
        ≤ ((2 : ℝ) ^ l * (l.factorial : ℝ) * (2 * M) ^ l) * C_s :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = C_s * (l.factorial : ℝ) * (4 * M) ^ l := by
          have h4 : (2 : ℝ) ^ l * (2 * M) ^ l = (4 * M) ^ l := by
            rw [← mul_pow]; congr 1; ring
          rw [show ((2 : ℝ) ^ l * (l.factorial : ℝ) * (2 * M) ^ l) * C_s =
            C_s * (l.factorial : ℝ) * ((2 : ℝ) ^ l * (2 * M) ^ l) by ring, h4]
  have hprod := abs_iteratedDeriv_fin_prod_le hCs_ge1 (by positivity : 0 ≤ 4 * M) d h hcd hbd j hj
  refine hprod.trans ?_
  have hfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
  have h4pow : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hj
  calc ((k + 1 : ℝ) * C_s) ^ d * (j.factorial : ℝ) * (4 * M) ^ j
      = ((k + 1 : ℝ) * C_s) ^ d * (j.factorial : ℝ) * (4 : ℝ) ^ j * M ^ j := by
        rw [mul_pow]; ring
    _ ≤ ((k + 1 : ℝ) * C_s) ^ d * (k.factorial : ℝ) * (4 : ℝ) ^ k * M ^ j := by
        gcongr

end SmoothedCountAndDerivatives

end ProbabilityTheory
