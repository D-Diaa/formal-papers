/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Complex Matrix Logarithmic Norms and Inhomogeneous Coppel--Lozinskii Bounds

Extends `PaperLib.Analysis.ODE.LogarithmicNorm` in two complementary directions following the
classical theory of Lozinskii (1958), Coppel (1965), and Söderlind (2006, 2024):

1. **Inhomogeneous Coppel--Lozinskii--Söderlind ODE norm bounds** (`namespace ODE`): for any real
   normed space `E` (without completeness or finite-dimensionality), any $L^1$-Carathéodory
   operator family `A : ℝ → E →L[ℝ] E`, forcing `f : ℝ → E` with integrable norm, and absolutely
   continuous curve `u : ℝ → E` satisfying `u'(t) = A(t) u(t) + f(t)` almost everywhere on
   `[a, b]`, the norm of `u(t)` is bounded by the homogeneous logarithmic-norm propagator factor
   plus the Duhamel-type integral modulated by `exp(∫_s^t μ(A(τ)) dτ)`. Ergonomic `ContinuousOn`
   versions on `[a, b]` and `[a, T)` deduce absolute continuity automatically via the Hahn--Banach
   mean value inequality on `(a, b)`.
2. **`RCLike` (`ℝ` and `ℂ`) induced `ℓ^p` matrix logarithmic norms** (`namespace Matrix`): for
   `A : Matrix n n 𝕜` (`[RCLike 𝕜]`) and `1 ≤ p ≤ ∞`, defines the continuous `𝕜`-linear operator
   `Matrix.rclikeToLpCLM p A` on `WithLp p (n → 𝕜)` and its logarithmic norm
   `Matrix.rclikeLpLogNorm p A` via scalar restriction to `ℝ`, proves compatibility with the
   `𝕜`-operator-norm difference-quotient limit `(‖1 + h • A‖_p - 1) / h → μ_p(A)` as `h → 0⁺`
   and with `Matrix.lpLogNorm` over `ℝ`, and establishes the closed-form diagonal formula (for all
   `1 ≤ p ≤ ∞`), the `ℓ^∞` row-sum formula, the `ℓ^1` column-sum formula, and the `ℓ^2`
   Hermitian-part spectral formula `(1 / 2) * λ_max(A + Aᴴ)` together with its explicit `2 × 2`
   trace-determinant evaluation and complex asymmetry/sharpness witnesses.

## Main declarations

* `ODE.norm_le_exp_integral_logNorm_add_integral`,
  `ODE.norm_le_exp_integral_logNorm_add_integral_shift`,
  `ODE.norm_le_exp_integral_logNorm_add_integral_of_continuousOn`,
  `ODE.norm_le_exp_integral_logNorm_add_integral_shift_of_continuousOn`,
  `ODE.norm_le_exp_integral_logNorm_add_integral_Ico`,
  `ODE.inhomogeneous_logNorm_bound_exact_scalar`.
* `Matrix.rclikeToLpCLM`, `Matrix.rclikeLpLogNorm`,
  `Matrix.rclikeLpLogNorm_real_eq_lpLogNorm`,
  `Matrix.tendsto_div_norm_one_add_smul_rclikeToLpCLM`,
  `Matrix.norm_rclikeToLpCLM_diagonal`, `Matrix.rclikeLpLogNorm_diagonal`.
* `Matrix.rclikeLpLogNorm_top_eq_sup'`, `Matrix.rclikeLpLogNorm_one_eq_sup'`,
  `Matrix.lpLogNorm_one_eq_sup'`, `Matrix.rclikeLpLogNorm_two_eq_half_maxEigenvalue`,
  `Matrix.rclikeLpLogNorm_two_eq_zero_of_conjTranspose_eq_neg`,
  `Matrix.rclikeLpLogNorm_two_fin_two`.
* `Matrix.complexAsymmWitness`, `Matrix.not_isHermitian_add_transpose_complexAsymmWitness`,
  `Matrix.rclikeLpLogNorm_complexAsymmWitness`.

## Source correspondence

* Literature: S. M. Lozinskii (1958), W. A. Coppel, *Stability and Asymptotic Behavior of
  Differential Equations* (Heath, 1965), G. Söderlind, *BIT Numerical Mathematics* 46 (2006),
  631--652, and G. Söderlind, *Logarithmic Norms: History and Modern Theory* (Springer, 2024).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Inhomogeneous Coppel--Lozinskii--Söderlind ODE norm bounds -/

namespace ODE
section Inhomogeneous
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Inhomogeneous Coppel--Lozinskii--Söderlind $L^1$-Carathéodory ODE norm estimate** on
`[a, b]`: if `u` is absolutely continuous on `[a, b]` and satisfies
`HasDerivAt u (A t (u t) + f t) t` almost everywhere on `[a, b]`, then for every `t ∈ [a, b]`,
`‖u t‖ ≤ exp(L(t)) ‖u a‖ + exp(L(t)) ∫_a^t exp(-L(s)) ‖f s‖ ds`, where
`L(r) = ∫_a^r (A τ).logNorm dτ`. -/
theorem norm_le_exp_integral_logNorm_add_integral {A : ℝ → E →L[ℝ] E} {f u : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hfnorm : IntegrableOn (fun t ↦ ‖f t‖) (Icc a b))
    (hu_ac : AbsolutelyContinuousOnInterval u a b)
    (hu_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (A t (u t) + f t) t) :
    ∀ t ∈ Icc a b,
      ‖u t‖ ≤ Real.exp (∫ τ in a..t, (A τ).logNorm) * ‖u a‖ +
        Real.exp (∫ τ in a..t, (A τ).logNorm) *
          ∫ s in a..t, Real.exp (-(∫ τ in a..s, (A τ).logNorm)) * ‖f s‖ := by
  intro t ht
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hk : IntervalIntegrable (fun τ ↦ (A τ).logNorm) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_logNorm hA hAnorm)
  let L : ℝ → ℝ := fun r ↦ ∫ τ in a..r, (A τ).logNorm
  let Eneg : ℝ → ℝ := fun r ↦ Real.exp (-L r)
  let ν : ℝ → ℝ := fun r ↦ ‖u r‖
  let Φ : ℝ → ℝ := fun r ↦ Eneg r * ν r
  have hL_ac : AbsolutelyContinuousOnInterval L a b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_ac_b : AbsolutelyContinuousOnInterval Eneg a b :=
    hL_ac.neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hE_ac : AbsolutelyContinuousOnInterval Eneg a t := hE_ac_b.mono hsub
  have hν_ac : AbsolutelyContinuousOnInterval ν a t :=
    (lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hu_ac).mono hsub
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t := hE_ac.mul hν_ac
  have hf_iv : IntervalIntegrable (fun s ↦ ‖f s‖) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hfnorm.mono_set (Icc_subset_Icc_right ht.2))
  have hrhs_iv : IntervalIntegrable (fun s ↦ Eneg s * ‖f s‖) volume a t :=
    hf_iv.continuousOn_mul hE_ac.continuousOn
  have hd_le : ∀ᵐ s ∂volume.restrict (Icc a t), deriv Φ s ≤ Eneg s * ‖f s‖ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_deriv, hν_ac.ae_differentiableAt,
      hk.ae_hasDerivAt_integral] with s hsu hsν hsL hst
    have hsb : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hsν_d : DifferentiableAt ℝ ν s := hsν (uIcc_of_le ht.1 ▸ hst)
    have hLd : HasDerivAt L ((A s).logNorm) s := hsL (uIcc_of_le hab ▸ hsb) a left_mem_uIcc
    have hdE : HasDerivAt Eneg (-(A s).logNorm * Eneg s) s :=
      (hLd.fun_neg.exp).congr_deriv (by dsimp [Eneg]; ring)
    have hdΦ : HasDerivAt Φ (Eneg s * (deriv ν s - (A s).logNorm * ν s)) s :=
      (hdE.mul hsν_d.hasDerivAt).congr_deriv (by ring)
    have htan : deriv ν s ≤ (A s).logNorm * ν s + ‖f s‖ := by
      calc deriv ν s
        _ ≤ NormedSpace.normTangentPos (u s) (A s (u s) + f s) :=
            (deriv_norm_comp_bounds (hsu hsb) hsν_d).2
        _ ≤ NormedSpace.normTangentPos (u s) (A s (u s)) +
              NormedSpace.normTangentPos (u s) (f s) :=
            NormedSpace.normTangentPos_add_le _ _ _
        _ ≤ (A s).logNorm * ν s + ‖f s‖ :=
            add_le_add (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm (A s) (u s))
              (NormedSpace.normTangentPos_le_norm (u s) (f s))
    rw [hdΦ.deriv]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
  have hint_le : Φ t - Φ a ≤ ∫ s in a..t, Eneg s * ‖f s‖ := by
    rw [← hΦ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      hrhs_iv hd_le
  have hΦa : Φ a = ‖u a‖ := by simp [Φ, Eneg, L, ν]
  have hΦt : Φ t ≤ ‖u a‖ + ∫ s in a..t, Eneg s * ‖f s‖ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hΦt (Real.exp_nonneg (L t))
  have hlhs : Real.exp (L t) * Φ t = ‖u t‖ := by
    dsimp only [Φ, Eneg, ν]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- **Single-exponential inhomogeneous Coppel--Lozinskii--Söderlind bound** on `[a, b]`:
under the hypotheses of `ODE.norm_le_exp_integral_logNorm_add_integral`,
`‖u t‖ ≤ exp(∫_a^t μ(A(τ)) dτ) ‖u a‖ + ∫_a^t exp(∫_s^t μ(A(τ)) dτ) ‖f s‖ ds`. -/
theorem norm_le_exp_integral_logNorm_add_integral_shift {A : ℝ → E →L[ℝ] E} {f u : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hfnorm : IntegrableOn (fun t ↦ ‖f t‖) (Icc a b))
    (hu_ac : AbsolutelyContinuousOnInterval u a b)
    (hu_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (A t (u t) + f t) t) :
    ∀ t ∈ Icc a b,
      ‖u t‖ ≤ Real.exp (∫ τ in a..t, (A τ).logNorm) * ‖u a‖ +
        ∫ s in a..t, Real.exp (∫ τ in s..t, (A τ).logNorm) * ‖f s‖ := by
  intro t ht
  have hbase := norm_le_exp_integral_logNorm_add_integral hab hA hAnorm hfnorm hu_ac hu_deriv t ht
  have hk : IntervalIntegrable (fun τ ↦ (A τ).logNorm) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_logNorm hA hAnorm)
  have hpull : Real.exp (∫ τ in a..t, (A τ).logNorm) *
      (∫ s in a..t, Real.exp (-(∫ τ in a..s, (A τ).logNorm)) * ‖f s‖) =
      ∫ s in a..t, Real.exp (∫ τ in s..t, (A τ).logNorm) * ‖f s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hk.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hab]
                       exact Icc_subset_Icc_right (hs.2.trans ht.2)))
      (hk.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le hab]
                       exact Icc_subset_Icc (hs.1) ht.2))
    rw [← mul_assoc, ← Real.exp_add, show (∫ τ in a..t, (A τ).logNorm) +
      -(∫ τ in a..s, (A τ).logNorm) = ∫ τ in s..t, (A τ).logNorm by linarith]
  linarith

private lemma absolutelyContinuousOnInterval_of_continuousOn_hasDerivAt_Ioo {g u : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (g t) t) :
    AbsolutelyContinuousOnInterval u a b := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) ?_
    rw [uIcc_self]
    exact fun x hx y hy ↦ by simp [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    let K : ℝ≥0 := Real.toNNReal C
    have hK_le : ∀ s ∈ Icc a b, ‖g s‖ ≤ K := fun s hs ↦
      (hC s hs).trans (Real.le_coe_toNNReal C)
    have hIoo_lip : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ‖u y - u x‖ ≤ (K : ℝ) * ‖y - x‖ :=
      fun x hx y hy ↦ Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hu_deriv z hz).hasDerivWithinAt)
        (fun z hz ↦ hK_le z (Ioo_subset_Icc_self hz)) (convex_Ioo a b) hx hy
    have hlip : LipschitzOnWith K u (uIcc a b) := by
      rw [uIcc_of_le hab]
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      let m : ℝ := (a + b) / 2
      let px : ℝ → ℝ := fun ε ↦ (1 - ε) * x + ε * m
      let py : ℝ → ℝ := fun ε ↦ (1 - ε) * y + ε * m
      have hpx_c : Continuous px := by fun_prop
      have hpy_c : Continuous py := by fun_prop
      have hpx_lim : Tendsto (u ∘ px) (𝓝[>] 0) (𝓝 (u x)) := by
        refine (hu x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have ht0 : Tendsto px (𝓝[>] 0) (𝓝 (px 0)) :=
            (hpx_c.tendsto 0).mono_left nhdsWithin_le_nhds
          rwa [show px 0 = x by simp [px]] at ht0
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
          exact ⟨by dsimp [px, m]; nlinarith [hx.1], by dsimp [px, m]; nlinarith [hx.2]⟩
      have hpy_lim : Tendsto (u ∘ py) (𝓝[>] 0) (𝓝 (u y)) := by
        refine (hu y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have ht0 : Tendsto py (𝓝[>] 0) (𝓝 (py 0)) :=
            (hpy_c.tendsto 0).mono_left nhdsWithin_le_nhds
          rwa [show py 0 = y by simp [py]] at ht0
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
          exact ⟨by dsimp [py, m]; nlinarith [hy.1], by dsimp [py, m]; nlinarith [hy.2]⟩
      have hlhs : Tendsto (fun ε : ℝ ↦ ‖u (px ε) - u (py ε)‖) (𝓝[>] 0) (𝓝 ‖u x - u y‖) :=
        (hpx_lim.sub hpy_lim).norm
      have hrhs : Tendsto (fun ε : ℝ ↦ (K : ℝ) * ‖px ε - py ε‖) (𝓝[>] 0)
          (𝓝 ((K : ℝ) * ‖x - y‖)) := by
        have hcont : Continuous fun ε : ℝ ↦ (K : ℝ) * ‖px ε - py ε‖ := by fun_prop
        have ht0 : Tendsto (fun ε : ℝ ↦ (K : ℝ) * ‖px ε - py ε‖) (𝓝[>] 0)
            (𝓝 ((K : ℝ) * ‖px 0 - py 0‖)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        rwa [show (K : ℝ) * ‖px 0 - py 0‖ = (K : ℝ) * ‖x - y‖ by simp [px, py]] at ht0
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      exact hIoo_lip (py ε) ⟨by dsimp [py, m]; nlinarith [hy.1],
        by dsimp [py, m]; nlinarith [hy.2]⟩ (px ε)
        ⟨by dsimp [px, m]; nlinarith [hx.1], by dsimp [px, m]; nlinarith [hx.2]⟩
    exact hlip.absolutelyContinuousOnInterval

/-- **Continuous-coefficient inhomogeneous Coppel--Lozinskii--Söderlind bound** on `[a, b]`:
if `A`, `f`, and `u` are continuous on `[a, b]` and `HasDerivAt u (A t (u t) + f t) t` holds on
`(a, b)`, then the logarithmic-norm Duhamel bound holds on all of `[a, b]`. -/
theorem norm_le_exp_integral_logNorm_add_integral_of_continuousOn {A : ℝ → E →L[ℝ] E}
    {f u : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (A t (u t) + f t) t) :
    ∀ t ∈ Icc a b,
      ‖u t‖ ≤ Real.exp (∫ τ in a..t, (A τ).logNorm) * ‖u a‖ +
        Real.exp (∫ τ in a..t, (A τ).logNorm) *
          ∫ s in a..t, Real.exp (-(∫ τ in a..s, (A τ).logNorm)) * ‖f s‖ := by
  have hg : ContinuousOn (fun t ↦ A t (u t) + f t) (Icc a b) := (hA.clm_apply hu).add hf
  have hu_ac := absolutelyContinuousOnInterval_of_continuousOn_hasDerivAt_Ioo hab hg hu hu_deriv
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (A t (u t) + f t) t :=
    (ae_restrict_congr_set Ioo_ae_eq_Icc).mp
      (ae_restrict_of_forall_mem measurableSet_Ioo hu_deriv)
  exact norm_le_exp_integral_logNorm_add_integral hab
    (hA.aestronglyMeasurable measurableSet_Icc) hA.norm.integrableOn_Icc
    hf.norm.integrableOn_Icc hu_ac hae

/-- **Single-exponential continuous inhomogeneous Coppel--Lozinskii--Söderlind bound** on
`[a, b]`. -/
theorem norm_le_exp_integral_logNorm_add_integral_shift_of_continuousOn {A : ℝ → E →L[ℝ] E}
    {f u : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (A t (u t) + f t) t) :
    ∀ t ∈ Icc a b,
      ‖u t‖ ≤ Real.exp (∫ τ in a..t, (A τ).logNorm) * ‖u a‖ +
        ∫ s in a..t, Real.exp (∫ τ in s..t, (A τ).logNorm) * ‖f s‖ := by
  have hg : ContinuousOn (fun t ↦ A t (u t) + f t) (Icc a b) := (hA.clm_apply hu).add hf
  have hu_ac := absolutelyContinuousOnInterval_of_continuousOn_hasDerivAt_Ioo hab hg hu hu_deriv
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (A t (u t) + f t) t :=
    (ae_restrict_congr_set Ioo_ae_eq_Icc).mp
      (ae_restrict_of_forall_mem measurableSet_Ioo hu_deriv)
  exact norm_le_exp_integral_logNorm_add_integral_shift hab
    (hA.aestronglyMeasurable measurableSet_Icc) hA.norm.integrableOn_Icc
    hf.norm.integrableOn_Icc hu_ac hae

/-- **Half-open `[a, T)` continuous inhomogeneous Coppel--Lozinskii--Söderlind bound**. -/
theorem norm_le_exp_integral_logNorm_add_integral_Ico {A : ℝ → E →L[ℝ] E} {f u : ℝ → E}
    {a T : ℝ} (hA : ContinuousOn A (Ico a T)) (hf : ContinuousOn f (Ico a T))
    (hu : ContinuousOn u (Ico a T))
    (hu_deriv : ∀ t ∈ Ioo a T, HasDerivAt u (A t (u t) + f t) t) :
    ∀ t ∈ Ico a T,
      ‖u t‖ ≤ Real.exp (∫ τ in a..t, (A τ).logNorm) * ‖u a‖ +
        Real.exp (∫ τ in a..t, (A τ).logNorm) *
          ∫ s in a..t, Real.exp (-(∫ τ in a..s, (A τ).logNorm)) * ‖f s‖ := by
  intro t ht
  have hsub : Icc a t ⊆ Ico a T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact norm_le_exp_integral_logNorm_add_integral_of_continuousOn ht.1 (hA.mono hsub)
    (hf.mono hsub) (hu.mono hsub) (fun s hs ↦ hu_deriv s ⟨hs.1, hs.2.trans_le ht.2.le⟩)
    t ⟨ht.1, le_rfl⟩

end Inhomogeneous
end ODE

/-! ### `RCLike` induced `ℓ^p` matrix operators and logarithmic norms -/

namespace Matrix

private lemma nontrivial_withLp_rclike {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Nonempty n]
    (p : ℝ≥0∞) : Nontrivial (WithLp p (n → 𝕜)) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨0, WithLp.toLp p (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp p (n → 𝕜) ↦ x.ofLp i₀) h)⟩

private lemma restrictScalars_one_rclike {𝕜 : Type*} [RCLike 𝕜] {n : Type*} (p : ℝ≥0∞) :
    ((1 : WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)).restrictScalars ℝ) = 1 := by
  ext x; rfl

private lemma tendsto_add_mul_nhdsGT_zero (m C : ℝ) :
    Tendsto (fun h : ℝ ↦ m + h * C) (𝓝[>] 0) (𝓝 m) := by
  have hc : Continuous (fun h : ℝ ↦ m + h * C) := by fun_prop
  have ht0 : Tendsto (fun h : ℝ ↦ m + h * C) (𝓝[>] 0) (𝓝 (m + 0 * C)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [zero_mul, add_zero] at ht0

section RCLikeLpCLM
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The continuous `𝕜`-linear endomorphism on `WithLp p (n → 𝕜)` induced by `A : Matrix n n 𝕜`. -/
noncomputable def rclikeToLpCLM (A : Matrix n n 𝕜) :
    WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜) :=
  (Matrix.toLpLin p p A).toContinuousLinearMap

/-- Definitional unfolding of `Matrix.rclikeToLpCLM`. -/
theorem rclikeToLpCLM_def (A : Matrix n n 𝕜) :
    rclikeToLpCLM p A = (Matrix.toLpLin p p A).toContinuousLinearMap := by rfl

@[simp, grind =] theorem rclikeToLpCLM_apply (A : Matrix n n 𝕜) (x : WithLp p (n → 𝕜)) :
    rclikeToLpCLM p A x = WithLp.toLp p (A *ᵥ WithLp.ofLp x) := by rfl

@[simp, grind =] theorem rclikeToLpCLM_zero : rclikeToLpCLM p (0 : Matrix n n 𝕜) = 0 := by
  ext x i; simp [rclikeToLpCLM_apply]

@[simp, grind =] theorem rclikeToLpCLM_one : rclikeToLpCLM p (1 : Matrix n n 𝕜) = 1 := by
  ext x i; simp [rclikeToLpCLM_apply]

@[simp, grind =] theorem rclikeToLpCLM_add (A B : Matrix n n 𝕜) :
    rclikeToLpCLM p (A + B) = rclikeToLpCLM p A + rclikeToLpCLM p B := by
  ext x i; simp [rclikeToLpCLM_apply, add_mulVec]

@[simp, grind =] theorem rclikeToLpCLM_neg (A : Matrix n n 𝕜) :
    rclikeToLpCLM p (-A) = -rclikeToLpCLM p A := by
  ext x i; simp [rclikeToLpCLM_apply, neg_mulVec]

@[simp, grind =] theorem rclikeToLpCLM_sub (A B : Matrix n n 𝕜) :
    rclikeToLpCLM p (A - B) = rclikeToLpCLM p A - rclikeToLpCLM p B := by
  ext x i; simp [rclikeToLpCLM_apply, sub_mulVec]

@[simp, grind =] theorem rclikeToLpCLM_smul (c : 𝕜) (A : Matrix n n 𝕜) :
    rclikeToLpCLM p (c • A) = c • rclikeToLpCLM p A := by
  ext x i; simp [rclikeToLpCLM_apply, smul_mulVec]

@[simp, grind =] theorem rclikeToLpCLM_real_smul (c : ℝ) (A : Matrix n n 𝕜) :
    rclikeToLpCLM p (c • A) = c • rclikeToLpCLM p A := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A,
    RCLike.real_smul_eq_coe_smul (K := 𝕜) c (rclikeToLpCLM p A), rclikeToLpCLM_smul]

@[simp, grind =] theorem rclikeToLpCLM_mul (A B : Matrix n n 𝕜) :
    rclikeToLpCLM p (A * B) = rclikeToLpCLM p A ∘L rclikeToLpCLM p B := by
  ext x i; simp [rclikeToLpCLM_apply, mulVec_mulVec]

/-- Continuity of `A ↦ Matrix.rclikeToLpCLM p A`. -/
theorem continuous_rclikeToLpCLM :
    Continuous (rclikeToLpCLM p : Matrix n n 𝕜 → WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)) := by
  let L : Matrix n n 𝕜 →ₗ[𝕜] (WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)) :=
    { toFun := rclikeToLpCLM p, map_add' := rclikeToLpCLM_add p,
      map_smul' := rclikeToLpCLM_smul p }
  exact LinearMap.continuous_of_finiteDimensional L

@[simp, grind =] theorem rclikeToLpCLM_real (A : Matrix n n ℝ) :
    rclikeToLpCLM p A = toLpCLM p A := by
  ext x i; simp [rclikeToLpCLM_apply, toLpCLM_apply]

/-- The **matrix `p`-logarithmic norm** (Söderlind--Lozinskii matrix measure) of
`A : Matrix n n 𝕜` over `𝕜` (`ℝ` or `ℂ`), defined as the operator logarithmic norm of the
`ℝ`-scalar restriction of `Matrix.rclikeToLpCLM p A`. -/
noncomputable def rclikeLpLogNorm (A : Matrix n n 𝕜) : ℝ :=
  ((rclikeToLpCLM p A).restrictScalars ℝ).logNorm

/-- Definitional unfolding of `Matrix.rclikeLpLogNorm`. -/
theorem rclikeLpLogNorm_def (A : Matrix n n 𝕜) :
    rclikeLpLogNorm p A = ((rclikeToLpCLM p A).restrictScalars ℝ).logNorm := by rfl

@[simp, grind =] theorem rclikeLpLogNorm_zero : rclikeLpLogNorm p (0 : Matrix n n 𝕜) = 0 := by
  rw [rclikeLpLogNorm_def, rclikeToLpCLM_zero]
  exact ContinuousLinearMap.logNorm_zero

@[simp, grind =] theorem rclikeLpLogNorm_one [Nonempty n] :
    rclikeLpLogNorm p (1 : Matrix n n 𝕜) = 1 := by
  have : Nontrivial (WithLp p (n → 𝕜)) := nontrivial_withLp_rclike p
  rw [rclikeLpLogNorm_def, rclikeToLpCLM_one, restrictScalars_one_rclike,
    ContinuousLinearMap.logNorm_one]

/-- Subadditivity of `Matrix.rclikeLpLogNorm`. -/
theorem rclikeLpLogNorm_add_le (A B : Matrix n n 𝕜) :
    rclikeLpLogNorm p (A + B) ≤ rclikeLpLogNorm p A + rclikeLpLogNorm p B := by
  rw [rclikeLpLogNorm_def, rclikeLpLogNorm_def, rclikeLpLogNorm_def, rclikeToLpCLM_add]
  exact ContinuousLinearMap.logNorm_add_le
    ((rclikeToLpCLM p A).restrictScalars ℝ) ((rclikeToLpCLM p B).restrictScalars ℝ)

/-- Positive real homogeneity of `Matrix.rclikeLpLogNorm` under `ℝ`-scalar multiplication. -/
theorem rclikeLpLogNorm_real_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix n n 𝕜) :
    rclikeLpLogNorm p (c • A) = c * rclikeLpLogNorm p A := by
  rw [rclikeLpLogNorm_def, rclikeLpLogNorm_def, rclikeToLpCLM_real_smul]
  exact ContinuousLinearMap.logNorm_smul_of_nonneg hc ((rclikeToLpCLM p A).restrictScalars ℝ)

/-- Positive real homogeneity of `Matrix.rclikeLpLogNorm` under `(c : 𝕜) • A`. -/
theorem rclikeLpLogNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix n n 𝕜) :
    rclikeLpLogNorm p ((c : 𝕜) • A) = c * rclikeLpLogNorm p A := by
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) c A]
  exact rclikeLpLogNorm_real_smul_of_nonneg p hc A

/-- Operator-norm domination `|rclikeLpLogNorm p A| ≤ ‖rclikeToLpCLM p A‖`. -/
theorem abs_rclikeLpLogNorm_le_norm (A : Matrix n n 𝕜) :
    |rclikeLpLogNorm p A| ≤ ‖rclikeToLpCLM p A‖ := by
  rw [rclikeLpLogNorm_def, ← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
  exact ContinuousLinearMap.abs_logNorm_le_norm ((rclikeToLpCLM p A).restrictScalars ℝ)

/-- `1`-Lipschitz continuity bound `|rclikeLpLogNorm p A - rclikeLpLogNorm p B| ≤
‖rclikeToLpCLM p (A - B)‖`. -/
theorem abs_rclikeLpLogNorm_sub_le (A B : Matrix n n 𝕜) :
    |rclikeLpLogNorm p A - rclikeLpLogNorm p B| ≤ ‖rclikeToLpCLM p (A - B)‖ := by
  rw [rclikeLpLogNorm_def, rclikeLpLogNorm_def,
    ← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (rclikeToLpCLM p (A - B)),
    rclikeToLpCLM_sub]
  exact ContinuousLinearMap.abs_logNorm_sub_logNorm_le
    ((rclikeToLpCLM p A).restrictScalars ℝ) ((rclikeToLpCLM p B).restrictScalars ℝ)

/-- Continuity of `A ↦ Matrix.rclikeLpLogNorm p A`. -/
theorem continuous_rclikeLpLogNorm : Continuous (rclikeLpLogNorm p : Matrix n n 𝕜 → ℝ) := by
  have hlin : IsBoundedLinearMap ℝ
      (fun T : WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜) ↦ T.restrictScalars ℝ) :=
    ⟨{ map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl }, 1, zero_lt_one, fun T ↦ by
      rw [one_mul, ContinuousLinearMap.norm_restrictScalars]⟩
  exact ContinuousLinearMap.continuous_logNorm.comp (hlin.continuous.comp
    (continuous_rclikeToLpCLM p))

/-- Lower dual bound `-rclikeLpLogNorm p (-A) ≤ rclikeLpLogNorm p A`. -/
theorem neg_rclikeLpLogNorm_neg_le (A : Matrix n n 𝕜) :
    -rclikeLpLogNorm p (-A) ≤ rclikeLpLogNorm p A := by
  rw [rclikeLpLogNorm_def, rclikeLpLogNorm_def, rclikeToLpCLM_neg]
  exact ContinuousLinearMap.neg_logNorm_neg_le_logNorm ((rclikeToLpCLM p A).restrictScalars ℝ)

/-- Real scalar shift identity `rclikeLpLogNorm p (A + (c : 𝕜) • 1) = rclikeLpLogNorm p A + c`. -/
theorem rclikeLpLogNorm_add_smul_one [Nonempty n] (A : Matrix n n 𝕜) (c : ℝ) :
    rclikeLpLogNorm p (A + (c : 𝕜) • (1 : Matrix n n 𝕜)) = rclikeLpLogNorm p A + c := by
  have : Nontrivial (WithLp p (n → 𝕜)) := nontrivial_withLp_rclike p
  rw [rclikeLpLogNorm_def, rclikeToLpCLM_add,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜) c (1 : Matrix n n 𝕜), rclikeToLpCLM_real_smul,
    rclikeToLpCLM_one]
  change ((rclikeToLpCLM p A).restrictScalars ℝ +
    c • ((1 : WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)).restrictScalars ℝ)).logNorm = _
  rw [restrictScalars_one_rclike, ContinuousLinearMap.logNorm_add_smul_one, ← rclikeLpLogNorm_def]

/-- Over `ℝ`, `Matrix.rclikeLpLogNorm` coincides identically with `Matrix.lpLogNorm`. -/
@[simp, grind =] theorem rclikeLpLogNorm_real_eq_lpLogNorm (A : Matrix n n ℝ) :
    rclikeLpLogNorm p A = lpLogNorm p A := by
  have hres : (rclikeToLpCLM p A).restrictScalars ℝ = toLpCLM p A := by
    ext x i; simp [toLpCLM_apply]
  rw [rclikeLpLogNorm_def, lpLogNorm_def, hres]

/-- **Right-hand `𝕜`-operator-norm difference-quotient characterization** of
`Matrix.rclikeLpLogNorm`: as `h → 0⁺`, `(‖1 + (h : 𝕜) • rclikeToLpCLM p A‖ - 1) / h` converges to
`rclikeLpLogNorm p A`. -/
theorem tendsto_div_norm_one_add_smul_rclikeToLpCLM [Nonempty n] (A : Matrix n n 𝕜) :
    Tendsto (fun h : ℝ ↦
      (‖(1 : WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)) + (h : 𝕜) • rclikeToLpCLM p A‖ - 1) / h)
      (𝓝[>] 0) (𝓝 (rclikeLpLogNorm p A)) := by
  have : Nontrivial (WithLp p (n → 𝕜)) := nontrivial_withLp_rclike p
  have hnorm_eq : ∀ h : ℝ,
      ‖(1 : WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)) + (h : 𝕜) • rclikeToLpCLM p A‖ =
        ‖(1 : WithLp p (n → 𝕜) →L[ℝ] WithLp p (n → 𝕜)) +
          h • (rclikeToLpCLM p A).restrictScalars ℝ‖ := fun h ↦ by
    rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
    congr 1; ext x; simp
  simpa only [rclikeLpLogNorm_def, hnorm_eq] using
    ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT
      ((rclikeToLpCLM p A).restrictScalars ℝ)

/-! ### Small-step norm expansion and diagonal formulas over `RCLike` -/

private lemma eq_rclikeLpLogNorm_of_norm_bounds [Nonempty n] (A : Matrix n n 𝕜) (m C δ : ℝ)
    (hδ : 0 < δ)
    (hbounds : ∀ h ∈ Ioo 0 δ,
      1 + h * m ≤ ‖(1 : WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)) + (h : 𝕜) • rclikeToLpCLM p A‖ ∧
      ‖(1 : WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)) + (h : 𝕜) • rclikeToLpCLM p A‖ ≤
        1 + h * m + h ^ 2 * C) :
    rclikeLpLogNorm p A = m := by
  refine tendsto_nhds_unique (tendsto_div_norm_one_add_smul_rclikeToLpCLM p A)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_add_mul_nhdsGT_zero m C) ?_ ?_)
  · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    rw [le_div_iff₀ hh.1]; linarith [(hbounds h hh).1]
  · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    rw [div_le_iff₀ hh.1]; linarith [(hbounds h hh).2]

private lemma norm_one_add_real_mul_bounds (z : 𝕜) {h : ℝ} (hh : 0 ≤ h)
    (hhz : h * ‖z‖ ≤ 1 / 2) :
    1 + h * RCLike.re z ≤ ‖(1 : 𝕜) + (h : 𝕜) * z‖ ∧
      ‖(1 : 𝕜) + (h : 𝕜) * z‖ ≤ 1 + h * RCLike.re z + h ^ 2 * ‖z‖ ^ 2 := by
  have hre : RCLike.re ((1 : 𝕜) + (h : 𝕜) * z) = 1 + h * RCLike.re z := by simp
  have him : RCLike.im ((1 : 𝕜) + (h : 𝕜) * z) = h * RCLike.im z := by simp
  have hlow : 1 + h * RCLike.re z ≤ ‖(1 : 𝕜) + (h : 𝕜) * z‖ :=
    hre ▸ RCLike.re_le_norm ((1 : 𝕜) + (h : 𝕜) * z)
  refine ⟨hlow, ?_⟩
  have hre_abs : -‖z‖ ≤ RCLike.re z := neg_le_of_abs_le (RCLike.abs_re_le_norm z)
  have h1re_half : 1 / 2 ≤ 1 + h * RCLike.re z := by nlinarith
  have hrhs_nn : 0 ≤ 1 + h * RCLike.re z + h ^ 2 * ‖z‖ ^ 2 := by positivity
  have hsq_z : (RCLike.re z) ^ 2 + (RCLike.im z) ^ 2 = ‖z‖ ^ 2 := by
    rw [RCLike.norm_sq_eq_def]; ring
  have hsq_w : ‖(1 : 𝕜) + (h : 𝕜) * z‖ ^ 2 =
      (1 + h * RCLike.re z) ^ 2 + h ^ 2 * (RCLike.im z) ^ 2 := by
    rw [RCLike.norm_sq_eq_def, hre, him]; ring
  have hsq_le : ‖(1 : 𝕜) + (h : 𝕜) * z‖ ^ 2 ≤
      (1 + h * RCLike.re z + h ^ 2 * ‖z‖ ^ 2) ^ 2 := by
    rw [hsq_w]
    have him_le : (RCLike.im z) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg (RCLike.re z)]
    nlinarith [sq_nonneg (h ^ 2 * ‖z‖ ^ 2), mul_nonneg (sq_nonneg h) (sq_nonneg ‖z‖)]
  nlinarith [norm_nonneg ((1 : 𝕜) + (h : 𝕜) * z)]

/-- **Induced `ℓ^p` operator norm of a diagonal matrix over `RCLike`**:
`‖rclikeToLpCLM p (diagonal d)‖ = max_i ‖d i‖`. -/
theorem norm_rclikeToLpCLM_diagonal [Nonempty n] (d : n → 𝕜) :
    ‖rclikeToLpCLM p (Matrix.diagonal d)‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖d i‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖d i‖)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (d i₀)).trans (Finset.le_sup' (fun i ↦ ‖d i‖) (Finset.mem_univ i₀))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x ↦ ?_) ?_
  · rcases p.dichotomy with rfl | hp1
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
      calc ‖(rclikeToLpCLM ∞ (Matrix.diagonal d) x).ofLp i‖
        _ = ‖d i‖ * ‖x.ofLp i‖ := by simp [rclikeToLpCLM_apply, mulVec_diagonal]
        _ ≤ M * ⨆ j, ‖x.ofLp j‖ := mul_le_mul (Finset.le_sup' (fun j ↦ ‖d j‖) (Finset.mem_univ i))
            (le_ciSup (Finite.bddAbove_range (fun j : n ↦ ‖x.ofLp j‖)) i) (norm_nonneg _) hM_nn
    · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      have hM_eq : M * (∑ i, ‖x.ofLp i‖ ^ p.toReal) ^ (1 / p.toReal) =
          (∑ i, (M * ‖x.ofLp i‖) ^ p.toReal) ^ (1 / p.toReal) := by
        conv_lhs => rw [show M = (M ^ p.toReal) ^ (1 / p.toReal) by
          rw [← Real.rpow_mul hM_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]]
        rw [← Real.mul_rpow (Real.rpow_nonneg hM_nn _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (Real.mul_rpow hM_nn (norm_nonneg _)).symm
      rw [hM_eq]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le)
        (by positivity)
      calc ‖(rclikeToLpCLM p (Matrix.diagonal d) x).ofLp i‖
        _ = ‖d i‖ * ‖x.ofLp i‖ := by simp [rclikeToLpCLM_apply, mulVec_diagonal]
        _ ≤ M * ‖x.ofLp i‖ := mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j ↦ ‖d j‖) (Finset.mem_univ i)) (norm_nonneg _)
  · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖d i‖)
    let e : WithLp p (n → 𝕜) := PiLp.single p i_max 1
    have happ : rclikeToLpCLM p (Matrix.diagonal d) e = PiLp.single p i_max (d i_max) := by
      ext j; simp [e, rclikeToLpCLM_apply]
    have hle := (rclikeToLpCLM p (Matrix.diagonal d)).le_opNorm e
    rwa [happ, PiLp.norm_single, show ‖e‖ = 1 by simp [e], mul_one, ← hi_max] at hle

/-- **Matrix `p`-logarithmic norm of a diagonal matrix over `RCLike`**: for any `1 ≤ p ≤ ∞`,
`rclikeLpLogNorm p (diagonal d) = max_i RCLike.re (d i)`. -/
theorem rclikeLpLogNorm_diagonal [Nonempty n] (d : n → 𝕜) :
    rclikeLpLogNorm p (Matrix.diagonal d) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (d i)) := by
  set m := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (d i))
  set B := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖d i‖)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hB_nn : 0 ≤ B :=
    (norm_nonneg (d i₀)).trans (Finset.le_sup' (fun i ↦ ‖d i‖) (Finset.mem_univ i₀))
  have hden_pos : 0 < 2 * (B + 1) := by positivity
  refine eq_rclikeLpLogNorm_of_norm_bounds p (Matrix.diagonal d) m (B ^ 2) (2 * (B + 1))⁻¹
    (inv_pos.mpr hden_pos) fun h ⟨hh_pos, hh_lt⟩ ↦ ?_
  have hB_half : h * B < 1 / 2 := by
    have hm := mul_lt_mul_of_pos_right hh_lt hden_pos
    rw [inv_mul_cancel₀ hden_pos.ne'] at hm; nlinarith
  have hdiag_eq : (1 : WithLp p (n → 𝕜) →L[𝕜] WithLp p (n → 𝕜)) +
      (h : 𝕜) • rclikeToLpCLM p (Matrix.diagonal d) =
      rclikeToLpCLM p (Matrix.diagonal (fun i ↦ (1 : 𝕜) + (h : 𝕜) * d i)) := by
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) h (rclikeToLpCLM p _), ← rclikeToLpCLM_one p,
      ← rclikeToLpCLM_real_smul p h, ← rclikeToLpCLM_add]
    congr 1; ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.diagonal, Algebra.smul_def (R := ℝ) (A := 𝕜)]
  rw [hdiag_eq, norm_rclikeToLpCLM_diagonal]
  refine ⟨?_, Finset.sup'_le _ _ fun i _ ↦ ?_⟩
  · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ RCLike.re (d i))
    have hd_le : ‖d i_max‖ ≤ B := Finset.le_sup' (fun i ↦ ‖d i‖) (Finset.mem_univ i_max)
    have hlow := (norm_one_add_real_mul_bounds (d i_max) hh_pos.le (by nlinarith)).1
    have hsup := Finset.le_sup' (fun i ↦ ‖(1 : 𝕜) + (h : 𝕜) * d i‖) (Finset.mem_univ i_max)
    have hm_eq : m = RCLike.re (d i_max) := hi_max
    rw [hm_eq]; linarith
  · have hd_le : ‖d i‖ ≤ B := Finset.le_sup' (fun j ↦ ‖d j‖) (Finset.mem_univ i)
    have hup := (norm_one_add_real_mul_bounds (d i) hh_pos.le (by nlinarith)).2
    have hre_le : RCLike.re (d i) ≤ m :=
      Finset.le_sup' (fun j ↦ RCLike.re (d j)) (Finset.mem_univ i)
    have hsq_le : ‖d i‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    nlinarith [sq_nonneg h]

end RCLikeLpCLM

/-! ### Explicit `p = ∞`, `p = 1`, and `p = 2` formulas over `RCLike` -/

section ExplicitFormulas
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Complex/real `ℓ^∞` matrix logarithmic norm row-sum formula** (Söderlind 2006): on a nonempty
finite index type,
`rclikeLpLogNorm ∞ A = sup_i (RCLike.re (A i i) + ∑_{j ≠ i} ‖A i j‖)`. -/
theorem rclikeLpLogNorm_top_eq_sup' [Nonempty n] (A : Matrix n n 𝕜) :
    rclikeLpLogNorm ∞ A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ RCLike.re (A i i) + ∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  set m := Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ RCLike.re (A i i) + ∑ j ∈ Finset.univ.erase i, ‖A i j‖)
  set B := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖A i i‖)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hB_nn : 0 ≤ B :=
    (norm_nonneg (A i₀ i₀)).trans (Finset.le_sup' (fun i ↦ ‖A i i‖) (Finset.mem_univ i₀))
  have hden_pos : 0 < 2 * (B + 1) := by positivity
  refine eq_rclikeLpLogNorm_of_norm_bounds ∞ A m (B ^ 2) (2 * (B + 1))⁻¹
    (inv_pos.mpr hden_pos) fun h ⟨hh_pos, hh_lt⟩ ↦ ?_
  have hB_half : h * B < 1 / 2 := by
    have hm := mul_lt_mul_of_pos_right hh_lt hden_pos
    rw [inv_mul_cancel₀ hden_pos.ne'] at hm; nlinarith
  let L : WithLp ∞ (n → 𝕜) →L[𝕜] WithLp ∞ (n → 𝕜) :=
    (1 : WithLp ∞ (n → 𝕜) →L[𝕜] WithLp ∞ (n → 𝕜)) + (h : 𝕜) • rclikeToLpCLM ∞ A
  refine ⟨?_, ?_⟩
  · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ RCLike.re (A i i) + ∑ j ∈ Finset.univ.erase i, ‖A i j‖)
    have hhi : h * ‖A i_max i_max‖ ≤ 1 / 2 := by
      have := Finset.le_sup' (fun i ↦ ‖A i i‖) (Finset.mem_univ i_max); nlinarith
    let w : 𝕜 := (1 : 𝕜) + (h : 𝕜) * A i_max i_max
    have hw_low : 1 + h * RCLike.re (A i_max i_max) ≤ ‖w‖ :=
      (norm_one_add_real_mul_bounds (A i_max i_max) hh_pos.le hhi).1
    have hw_pos : 0 < ‖w‖ := by
      have := neg_le_of_abs_le (RCLike.abs_re_le_norm (A i_max i_max)); nlinarith
    let u : 𝕜 := w / (‖w‖ : 𝕜)
    have hu_norm : ‖u‖ = 1 := by simp [u, div_self hw_pos.ne']
    have hwu : (‖w‖ : 𝕜) * u = w := by
      dsimp [u]; rw [mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr hw_pos.ne')]
    let x : WithLp ∞ (n → 𝕜) := WithLp.toLp ∞ fun j ↦
      if j = i_max then 1 else
        if A i_max j = 0 then 1 else u * (star (A i_max j) / (‖A i_max j‖ : 𝕜))
    have hx_coord_norm : ∀ j : n, ‖x.ofLp j‖ = 1 := fun j ↦ by
      change ‖if j = i_max then (1 : 𝕜) else
        if A i_max j = 0 then 1 else u * (star (A i_max j) / (‖A i_max j‖ : 𝕜))‖ = 1
      split_ifs with h1 h2
      · exact norm_one
      · exact norm_one
      · rw [norm_mul, hu_norm, one_mul, norm_div, norm_star, RCLike.norm_ofReal,
          abs_of_pos (norm_pos_iff.mpr h2), div_self (norm_ne_zero_iff.mpr h2)]
    have hx_norm : ‖x‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun j ↦ (hx_coord_norm j).le)
        (le_ciSup_of_le (Finite.bddAbove_range _) i_max (hx_coord_norm i_max).ge)
    have hLx_coord : (L x).ofLp i_max =
        ((‖w‖ + h * ∑ j ∈ Finset.univ.erase i_max, ‖A i_max j‖ : ℝ) : 𝕜) * u := by
      have hsplit : (L x).ofLp i_max =
          w * x.ofLp i_max + (h : 𝕜) * ∑ j ∈ Finset.univ.erase i_max, A i_max j * x.ofLp j := by
        simp only [L, w, add_apply, one_apply_eq_self, smul_apply, rclikeToLpCLM_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i_max j * x.ofLp j)
          (Finset.mem_univ i_max)]
        ring
      have hxmax : x.ofLp i_max = 1 := by simp [x]
      have hsum : ∑ j ∈ Finset.univ.erase i_max, A i_max j * x.ofLp j =
          ((∑ j ∈ Finset.univ.erase i_max, ‖A i_max j‖ : ℝ) : 𝕜) * u := by
        rw [RCLike.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i_max := Finset.ne_of_mem_erase hj
        have hxj : x.ofLp j =
            if A i_max j = 0 then 1 else u * (star (A i_max j) / (‖A i_max j‖ : 𝕜)) := by
          simp [x, hne]
        rw [hxj]
        split_ifs with h0
        · simp [h0]
        · have hn0 : (‖A i_max j‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          have hconj : A i_max j * star (A i_max j) = (‖A i_max j‖ : 𝕜) ^ 2 :=
            RCLike.mul_conj (A i_max j)
          calc A i_max j * (u * (star (A i_max j) / (‖A i_max j‖ : 𝕜)))
            _ = (A i_max j * star (A i_max j)) / (‖A i_max j‖ : 𝕜) * u := by ring
            _ = (‖A i_max j‖ : 𝕜) ^ 2 / (‖A i_max j‖ : 𝕜) * u := by rw [hconj]
            _ = (‖A i_max j‖ : 𝕜) * u := by rw [sq, mul_div_cancel_right₀ _ hn0]
      rw [hsplit, hxmax, mul_one, hsum, RCLike.ofReal_add, RCLike.ofReal_mul, add_mul, hwu]
      ring
    have hval_nn : 0 ≤ ‖w‖ + h * ∑ j ∈ Finset.univ.erase i_max, ‖A i_max j‖ :=
      add_nonneg hw_pos.le (mul_nonneg hh_pos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    have hm_eq : m = RCLike.re (A i_max i_max) + ∑ j ∈ Finset.univ.erase i_max, ‖A i_max j‖ :=
      hi_max
    calc 1 + h * m
      _ = 1 + h * (RCLike.re (A i_max i_max) + ∑ j ∈ Finset.univ.erase i_max, ‖A i_max j‖) := by
          rw [hm_eq]
      _ ≤ ‖w‖ + h * ∑ j ∈ Finset.univ.erase i_max, ‖A i_max j‖ := by linarith
      _ = ‖(L x).ofLp i_max‖ := by
          rw [hLx_coord, norm_mul, hu_norm, mul_one, RCLike.norm_ofReal, abs_of_nonneg hval_nn]
      _ ≤ ‖L x‖ := PiLp.norm_apply_le (L x) i_max
      _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
      _ = ‖L‖ := by rw [hx_norm, mul_one]
  · have hm_ge : -B ≤ m := by
      have h1 : -B ≤ RCLike.re (A i₀ i₀) :=
        (neg_le_neg (Finset.le_sup' (fun i ↦ ‖A i i‖) (Finset.mem_univ i₀))).trans
          (neg_le_of_abs_le (RCLike.abs_re_le_norm _))
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [Finset.le_sup'
        (fun i ↦ RCLike.re (A i i) + ∑ j ∈ Finset.univ.erase i, ‖A i j‖) (Finset.mem_univ i₀)]
    have hbound_nn : 0 ≤ 1 + h * m + h ^ 2 * B ^ 2 := by nlinarith [sq_nonneg (h * B)]
    refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun x ↦ ?_
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    have hsplit : (L x).ofLp i = ((1 : 𝕜) + (h : 𝕜) * A i i) * x.ofLp i +
        (h : 𝕜) * ∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j := by
      simp only [L, add_apply, one_apply_eq_self, smul_apply, rclikeToLpCLM_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x.ofLp j) (Finset.mem_univ i)]
      ring
    have hd_le : ‖A i i‖ ≤ B := Finset.le_sup' (fun k ↦ ‖A k k‖) (Finset.mem_univ i)
    have hup := (norm_one_add_real_mul_bounds (A i i) hh_pos.le (by nlinarith)).2
    have hsum_le : ‖∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j‖ ≤
        (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖x‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
    have hrow : RCLike.re (A i i) + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ m :=
      Finset.le_sup' (fun k ↦ RCLike.re (A k k) + ∑ j ∈ Finset.univ.erase k, ‖A k j‖)
        (Finset.mem_univ i)
    have hsq_le : ‖A i i‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    rw [hsplit]
    calc ‖((1 : 𝕜) + (h : 𝕜) * A i i) * x.ofLp i +
            (h : 𝕜) * ∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j‖
      _ ≤ ‖(1 : 𝕜) + (h : 𝕜) * A i i‖ * ‖x.ofLp i‖ +
            h * ‖∑ j ∈ Finset.univ.erase i, A i j * x.ofLp j‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hh_pos]
      _ ≤ ‖(1 : 𝕜) + (h : 𝕜) * A i i‖ * ‖x‖ +
            h * ((∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖x‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hsum_le hh_pos.le)
      _ ≤ (1 + h * RCLike.re (A i i) + h ^ 2 * ‖A i i‖ ^ 2 +
            h * ∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖x‖ := by
          have := norm_nonneg x; nlinarith
      _ ≤ (1 + h * m + h ^ 2 * B ^ 2) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h]) (norm_nonneg x)

/-- **Complex/real `ℓ^1` matrix logarithmic norm column-sum formula** (Söderlind 2006): on a
nonempty finite index type,
`rclikeLpLogNorm 1 A = sup_j (RCLike.re (A j j) + ∑_{i ≠ j} ‖A i j‖)`. -/
theorem rclikeLpLogNorm_one_eq_sup' [Nonempty n] (A : Matrix n n 𝕜) :
    rclikeLpLogNorm 1 A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ RCLike.re (A j j) + ∑ i ∈ Finset.univ.erase j, ‖A i j‖) := by
  set m := Finset.univ.sup' Finset.univ_nonempty
    (fun j ↦ RCLike.re (A j j) + ∑ i ∈ Finset.univ.erase j, ‖A i j‖)
  set B := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖A j j‖)
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hB_nn : 0 ≤ B :=
    (norm_nonneg (A j₀ j₀)).trans (Finset.le_sup' (fun j ↦ ‖A j j‖) (Finset.mem_univ j₀))
  have hden_pos : 0 < 2 * (B + 1) := by positivity
  have hnorm_l1 : ∀ y : WithLp 1 (n → 𝕜), ‖y‖ = ∑ i, ‖y.ofLp i‖ := fun y ↦ by
    simpa using PiLp.norm_eq_of_nat 1 (by norm_num) y
  have hcol_norm : ∀ (h : ℝ), 0 ≤ h → ∀ j : n,
      ‖((1 : WithLp 1 (n → 𝕜) →L[𝕜] WithLp 1 (n → 𝕜)) +
        (h : 𝕜) • rclikeToLpCLM 1 A) (PiLp.single 1 j 1)‖ =
        ‖(1 : 𝕜) + (h : 𝕜) * A j j‖ + h * ∑ i ∈ Finset.univ.erase j, ‖A i j‖ := by
    intro h hh j
    rw [hnorm_l1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : (((1 : WithLp 1 (n → 𝕜) →L[𝕜] WithLp 1 (n → 𝕜)) +
        (h : 𝕜) • rclikeToLpCLM 1 A) (PiLp.single 1 j 1)).ofLp j =
        (1 : 𝕜) + (h : 𝕜) * A j j := by
      simp [rclikeToLpCLM_apply, Algebra.smul_def]
    have hoff : ∀ i ∈ Finset.univ.erase j,
        ‖(((1 : WithLp 1 (n → 𝕜) →L[𝕜] WithLp 1 (n → 𝕜)) +
          (h : 𝕜) • rclikeToLpCLM 1 A) (PiLp.single 1 j 1)).ofLp i‖ = h * ‖A i j‖ := by
      intro i hi
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      have hval : (((1 : WithLp 1 (n → 𝕜) →L[𝕜] WithLp 1 (n → 𝕜)) +
          (h : 𝕜) • rclikeToLpCLM 1 A) (PiLp.single 1 j 1)).ofLp i = (h : 𝕜) * A i j := by
        simp [rclikeToLpCLM_apply, hne, Algebra.smul_def]
      rw [hval, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hh]
    rw [hdiag, Finset.sum_congr rfl hoff, ← Finset.mul_sum]
  refine eq_rclikeLpLogNorm_of_norm_bounds 1 A m (B ^ 2) (2 * (B + 1))⁻¹
    (inv_pos.mpr hden_pos) fun h ⟨hh_pos, hh_lt⟩ ↦ ?_
  have hB_half : h * B < 1 / 2 := by
    have hm := mul_lt_mul_of_pos_right hh_lt hden_pos
    rw [inv_mul_cancel₀ hden_pos.ne'] at hm; nlinarith
  let L := (1 : WithLp 1 (n → 𝕜) →L[𝕜] WithLp 1 (n → 𝕜)) + (h : 𝕜) • rclikeToLpCLM 1 A
  refine ⟨?_, ?_⟩
  · obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ RCLike.re (A j j) + ∑ i ∈ Finset.univ.erase j, ‖A i j‖)
    have hhj : h * ‖A j_max j_max‖ ≤ 1 / 2 := by
      have := Finset.le_sup' (fun j ↦ ‖A j j‖) (Finset.mem_univ j_max); nlinarith
    let e : WithLp 1 (n → 𝕜) := PiLp.single 1 j_max 1
    have hle := L.le_opNorm e
    rw [show ‖e‖ = 1 by simp [e], mul_one, hcol_norm h hh_pos.le j_max] at hle
    have hlow := (norm_one_add_real_mul_bounds (A j_max j_max) hh_pos.le hhj).1
    have hm_eq : m = RCLike.re (A j_max j_max) + ∑ i ∈ Finset.univ.erase j_max, ‖A i j_max‖ :=
      hj_max
    rw [hm_eq]; linarith
  · have hm_ge : -B ≤ m := by
      have h1 : -B ≤ RCLike.re (A j₀ j₀) :=
        (neg_le_neg (Finset.le_sup' (fun j ↦ ‖A j j‖) (Finset.mem_univ j₀))).trans
          (neg_le_of_abs_le (RCLike.abs_re_le_norm _))
      have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase j₀, ‖A i j₀‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [Finset.le_sup'
        (fun j ↦ RCLike.re (A j j) + ∑ i ∈ Finset.univ.erase j, ‖A i j‖) (Finset.mem_univ j₀)]
    have hbound_nn : 0 ≤ 1 + h * m + h ^ 2 * B ^ 2 := by nlinarith [sq_nonneg (h * B)]
    refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun x ↦ ?_
    have hx_sum : x = ∑ j : n, x.ofLp j • PiLp.single 1 j (1 : 𝕜) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hx_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [hnorm_l1 x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [map_smul, norm_smul, hcol_norm h hh_pos.le j, mul_comm ‖x.ofLp j‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hd_le : ‖A j j‖ ≤ B := Finset.le_sup' (fun k ↦ ‖A k k‖) (Finset.mem_univ j)
    have hup := (norm_one_add_real_mul_bounds (A j j) hh_pos.le (by nlinarith)).2
    have hcol : RCLike.re (A j j) + ∑ i ∈ Finset.univ.erase j, ‖A i j‖ ≤ m :=
      Finset.le_sup' (fun k ↦ RCLike.re (A k k) + ∑ i ∈ Finset.univ.erase k, ‖A i k‖)
        (Finset.mem_univ j)
    have hsq_le : ‖A j j‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    nlinarith [sq_nonneg h]

/-- **Real `ℓ^1` matrix logarithmic norm column-sum formula**:
`lpLogNorm 1 A = sup_j (A j j + ∑_{i ≠ j} |A i j|)`. -/
theorem lpLogNorm_one_eq_sup' [Nonempty n] (A : Matrix n n ℝ) :
    lpLogNorm 1 A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ A j j + ∑ i ∈ Finset.univ.erase j, |A i j|) := by
  simpa only [rclikeLpLogNorm_real_eq_lpLogNorm, RCLike.re_to_real, Real.norm_eq_abs] using
    rclikeLpLogNorm_one_eq_sup' A

private lemma two_mul_re_inner_rclikeToLpCLM_two (A : Matrix n n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    2 * RCLike.re ⟪x, rclikeToLpCLM 2 A x⟫_𝕜 =
      RCLike.re ⟪x, (A + Aᴴ).toEuclideanLin x⟫_𝕜 := by
  have happ : rclikeToLpCLM 2 A x = A.toEuclideanLin x := rfl
  have hH_adj : RCLike.re ⟪x, Aᴴ.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← inner_conj_symm x (A.toEuclideanLin x), RCLike.conj_re]
  have hadd : (A + Aᴴ).toEuclideanLin x = A.toEuclideanLin x + Aᴴ.toEuclideanLin x := by
    simp [map_add]
  rw [happ, hadd, inner_add_right, map_add, hH_adj]
  ring

/-- **Euclidean (`p = 2`) `RCLike` matrix logarithmic norm Hermitian-part spectral formula**:
on a nonempty finite index type,
`rclikeLpLogNorm 2 A = (1 / 2) * (isHermitian_add_transpose_self A).maxEigenvalue`. -/
theorem rclikeLpLogNorm_two_eq_half_maxEigenvalue [Nonempty n] (A : Matrix n n 𝕜) :
    rclikeLpLogNorm 2 A = (1 / 2 : ℝ) * (isHermitian_add_transpose_self A).maxEigenvalue := by
  set hH := isHermitian_add_transpose_self A
  set μ := (1 / 2 : ℝ) * hH.maxEigenvalue
  obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : EuclideanSpace 𝕜 n := hH.eigenvectorBasis j
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one j
  have hAu : (A + Aᴴ).toEuclideanLin u = (hH.maxEigenvalue : 𝕜) • u := by
    have hv := hH.mulVec_eigenvectorBasis j
    rw [hj] at hv
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact congrArg (WithLp.toLp 2) hv
  have hu_re : 2 * RCLike.re ⟪u, rclikeToLpCLM 2 A u⟫_𝕜 = 2 * μ := by
    rw [two_mul_re_inner_rclikeToLpCLM_two, hAu, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hu_norm]
    simp [μ]
  have hderiv_up : HasDerivAt
      (fun h : ℝ ↦ Real.sqrt (1 + (2 * μ) * h + ‖rclikeToLpCLM 2 A‖ ^ 2 * h ^ 2)) μ 0 :=
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * μ))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖rclikeToLpCLM 2 A‖ ^ 2))).sqrt
        (by norm_num)).congr_deriv (by simp [Real.sqrt_one])
  have hderiv_low : HasDerivAt (fun h : ℝ ↦ Real.sqrt (1 + (2 * μ) * h)) μ 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * μ))).sqrt (by norm_num)).congr_deriv
        (by simp [Real.sqrt_one])
  have hlim_up : Tendsto
      (fun h : ℝ ↦ (Real.sqrt (1 + (2 * μ) * h + ‖rclikeToLpCLM 2 A‖ ^ 2 * h ^ 2) - 1) / h)
      (𝓝[>] 0) (𝓝 μ) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv_up).mono_left
      (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)).congr
      fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  have hlim_low : Tendsto
      (fun h : ℝ ↦ (Real.sqrt (1 + (2 * μ) * h) - 1) / h) (𝓝[>] 0) (𝓝 μ) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv_low).mono_left
      (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)).congr
      fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  refine le_antisymm
    (le_of_tendsto_of_tendsto (tendsto_div_norm_one_add_smul_rclikeToLpCLM 2 A) hlim_up ?_)
    (le_of_tendsto_of_tendsto hlim_low (tendsto_div_norm_one_add_smul_rclikeToLpCLM 2 A) ?_)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    let L := (1 : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) + (h : 𝕜) • rclikeToLpCLM 2 A
    have hrad_nn : 0 ≤ 1 + (2 * μ) * h + ‖rclikeToLpCLM 2 A‖ ^ 2 * h ^ 2 := by
      have hsq := @norm_add_sq 𝕜 _ _ _ _ u ((h : 𝕜) • rclikeToLpCLM 2 A u)
      rw [hu_norm, inner_smul_right, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
        sub_zero, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hh.le, mul_pow] at hsq
      have hTn : ‖rclikeToLpCLM 2 A u‖ ^ 2 ≤ ‖rclikeToLpCLM 2 A‖ ^ 2 := by
        have hle := (rclikeToLpCLM 2 A).le_opNorm u
        rw [hu_norm, mul_one] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hTn_h := mul_le_mul_of_nonneg_left hTn (sq_nonneg h)
      have hure_h : 2 * (h * RCLike.re ⟪u, rclikeToLpCLM 2 A u⟫_𝕜) = (2 * μ) * h := by
        linear_combination h * hu_re
      linarith [sq_nonneg ‖u + (h : 𝕜) • rclikeToLpCLM 2 A u‖]
    have hop_le : ‖L‖ ≤ Real.sqrt (1 + (2 * μ) * h + ‖rclikeToLpCLM 2 A‖ ^ 2 * h ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul hrad_nn]
      refine Real.sqrt_le_sqrt ?_
      have hsq := @norm_add_sq 𝕜 _ _ _ _ y ((h : 𝕜) • rclikeToLpCLM 2 A y)
      rw [show L y = y + (h : 𝕜) • rclikeToLpCLM 2 A y by simp only [L, add_apply,
        one_apply_eq_self, smul_apply], hsq, inner_smul_right, RCLike.mul_re, RCLike.ofReal_re,
        RCLike.ofReal_im, zero_mul, sub_zero, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hh.le,
        mul_pow]
      have hray : 2 * RCLike.re ⟪y, rclikeToLpCLM 2 A y⟫_𝕜 ≤ (2 * μ) * ‖y‖ ^ 2 := by
        have hr := hH.re_inner_le_maxEigenvalue_mul_norm_sq y
        have hre2 := two_mul_re_inner_rclikeToLpCLM_two A y
        have hμ2 : hH.maxEigenvalue = 2 * μ := by dsimp [μ]; ring
        rw [hμ2] at hr
        linarith
      have hray_h := mul_le_mul_of_nonneg_left hray hh.le
      have hTy : ‖rclikeToLpCLM 2 A y‖ ^ 2 ≤ ‖rclikeToLpCLM 2 A‖ ^ 2 * ‖y‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          ((rclikeToLpCLM 2 A).le_opNorm y) 2
      have hTy_h := mul_le_mul_of_nonneg_left hTy (sq_nonneg h)
      linarith
    exact div_le_div_of_nonneg_right (sub_le_sub_right hop_le 1) hh.le
  · have hden_pos : 0 < 2 * (|μ| + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hden_pos)] with h ⟨hh_pos, hh_lt⟩
    let L := (1 : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) + (h : 𝕜) • rclikeToLpCLM 2 A
    have hrad_nn : 0 ≤ 1 + (2 * μ) * h := by
      have hm := mul_lt_mul_of_pos_right hh_lt hden_pos
      rw [inv_mul_cancel₀ hden_pos.ne'] at hm
      have := neg_abs_le μ; nlinarith
    have hLu_sq : 1 + (2 * μ) * h ≤ ‖L‖ ^ 2 := by
      have hsq := @norm_add_sq 𝕜 _ _ _ _ u ((h : 𝕜) • rclikeToLpCLM 2 A u)
      rw [hu_norm, inner_smul_right, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
        sub_zero, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hh_pos.le, mul_pow] at hsq
      have hle_op : ‖L u‖ ^ 2 ≤ ‖L‖ ^ 2 := by
        have hle := L.le_opNorm u
        rw [hu_norm, mul_one] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hLu_eq : L u = u + (h : 𝕜) • rclikeToLpCLM 2 A u := by
        simp only [L, add_apply, one_apply_eq_self, smul_apply]
      rw [hLu_eq] at hle_op
      have hure_h : 2 * (h * RCLike.re ⟪u, rclikeToLpCLM 2 A u⟫_𝕜) = (2 * μ) * h := by
        linear_combination h * hu_re
      nlinarith [sq_nonneg ‖rclikeToLpCLM 2 A u‖, sq_nonneg h]
    have hsqrt_le : Real.sqrt (1 + (2 * μ) * h) ≤ ‖L‖ :=
      (Real.sqrt_le_sqrt hLu_sq).trans_eq (Real.sqrt_sq (norm_nonneg L))
    exact div_le_div_of_nonneg_right (sub_le_sub_right hsqrt_le 1) hh_pos.le

/-- **Skew-Hermitian Euclidean logarithmic norm vanishing**: if `Aᴴ = -A`, then
`rclikeLpLogNorm 2 A = 0`. -/
theorem rclikeLpLogNorm_two_eq_zero_of_conjTranspose_eq_neg [Nonempty n] {A : Matrix n n 𝕜}
    (hA : Aᴴ = -A) : rclikeLpLogNorm 2 A = 0 := by
  rw [rclikeLpLogNorm_two_eq_half_maxEigenvalue]
  set hH := isHermitian_add_transpose_self A
  obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : EuclideanSpace 𝕜 n := hH.eigenvectorBasis j
  have hv : (A + Aᴴ) *ᵥ v.ofLp = hH.maxEigenvalue • v.ofLp := by
    rw [← hj]; exact hH.mulVec_eigenvectorBasis j
  have hz : (A + Aᴴ) *ᵥ v.ofLp = 0 := by rw [hA, add_neg_cancel, zero_mulVec]
  rw [hz] at hv
  have hv0 : hH.maxEigenvalue • v = 0 := by ext i; exact (congrFun hv i).symm
  have hnorm := congrArg norm hv0
  have hu1 : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one j
  rw [norm_smul, Real.norm_eq_abs, hu1, mul_one, norm_zero] at hnorm
  rw [abs_eq_zero.mp hnorm, mul_zero]

/-- **Explicit `2 × 2` Euclidean `RCLike` logarithmic norm formula** in terms of the trace and
determinant of the Hermitian part `A + Aᴴ`. -/
theorem rclikeLpLogNorm_two_fin_two (A : Matrix (Fin 2) (Fin 2) 𝕜) :
    rclikeLpLogNorm 2 A =
      (RCLike.re (A + Aᴴ).trace +
        Real.sqrt ((RCLike.re (A + Aᴴ).trace) ^ 2 - 4 * RCLike.re (A + Aᴴ).det)) / 4 := by
  rw [rclikeLpLogNorm_two_eq_half_maxEigenvalue,
    (isHermitian_add_transpose_self A).maxEigenvalue_fin_two]
  ring

end ExplicitFormulas

/-! ### Complex asymmetry and sharpness witnesses -/

/-- Concrete `2 × 2` complex matrix `[[0, 1], [i, 0]]` separating `A + Aᵀ` (not Hermitian over
`ℂ`) from the Hermitian part `A + Aᴴ`, and separating `μ_2(A) = √2 / 2` from
`μ_1(A) = μ_∞(A) = 1`. -/
def complexAsymmWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then Complex.I else 0

/-- Definitional unfolding of `Matrix.complexAsymmWitness`. -/
theorem complexAsymmWitness_def :
    complexAsymmWitness =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then Complex.I else 0 := by rfl

@[simp, grind =] theorem complexAsymmWitness_apply (i j : Fin 2) :
    complexAsymmWitness i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then Complex.I else 0 := by rfl

/-- Over `ℂ`, `complexAsymmWitness + complexAsymmWitnessᵀ` fails to be Hermitian, whereas
`complexAsymmWitness + complexAsymmWitnessᴴ` is Hermitian. -/
theorem not_isHermitian_add_transpose_complexAsymmWitness :
    ¬ (complexAsymmWitness + complexAsymmWitnessᵀ).IsHermitian ∧
      (complexAsymmWitness + complexAsymmWitnessᴴ).IsHermitian := by
  refine ⟨fun hH ↦ ?_, isHermitian_add_transpose_self complexAsymmWitness⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hH.eq
  have him := congrArg Complex.im h01
  simp at him
  norm_num at him

/-- Exact evaluation of `rclikeLpLogNorm` at `p = 1`, `p = ∞`, and `p = 2` on
`Matrix.complexAsymmWitness`: `μ_1 = 1`, `μ_∞ = 1`, and `μ_2 = √2 / 2`. -/
theorem rclikeLpLogNorm_complexAsymmWitness :
    rclikeLpLogNorm 1 complexAsymmWitness = 1 ∧
      rclikeLpLogNorm ∞ complexAsymmWitness = 1 ∧
      rclikeLpLogNorm 2 complexAsymmWitness = Real.sqrt 2 / 2 := by
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [rclikeLpLogNorm_one_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [herase0, herase1]
    · refine (le_of_eq ?_).trans (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
      simp [herase0]
  · rw [rclikeLpLogNorm_top_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [herase0, herase1]
    · refine (le_of_eq ?_).trans (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
      simp [herase0]
  · rw [rclikeLpLogNorm_two_fin_two]
    have htr : RCLike.re (complexAsymmWitness + complexAsymmWitnessᴴ).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    have hdet : RCLike.re (complexAsymmWitness + complexAsymmWitnessᴴ).det = -2 := by
      rw [Matrix.det_fin_two]
      simp [sub_eq_add_neg]
      norm_num
    have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [htr, hdet]
    norm_num [hsqrt8]
    ring

end Matrix

namespace ODE

/-- **Sharpness witness for the inhomogeneous Coppel--Lozinskii--Söderlind bound**: for the damped
forced scalar ODE `u'(t) = -u(t) + 1` with `u(0) = 1` on `[0, 1]`, the exact solution `u(t) = 1`
attains `ODE.norm_le_exp_integral_logNorm_add_integral_shift_of_continuousOn` with equality (`1`)
at `t = 1`, strictly below the operator-norm Grönwall quantity
`exp(1) + (exp(1) - 1) = 2 * exp(1) - 1`. -/
theorem inhomogeneous_logNorm_bound_exact_scalar :
    let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ -(1 : ℝ →L[ℝ] ℝ)
    let f : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ := fun _ ↦ 1
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (A t (u t) + f t) t) ∧
      ‖u 1‖ = Real.exp (∫ τ in (0 : ℝ)..1, (A τ).logNorm) * ‖u 0‖ +
        ∫ s in (0 : ℝ)..1, Real.exp (∫ τ in s..1, (A τ).logNorm) * ‖f s‖ ∧
      ‖u 1‖ < Real.exp 1 * ‖u 0‖ + ∫ s in (0 : ℝ)..1, Real.exp (1 - s) * ‖f s‖ := by
  intro A f u
  have hlog : ∀ τ : ℝ, (A τ).logNorm = -1 := fun _ ↦ by
    simpa using ContinuousLinearMap.logNorm_smul_one (E := ℝ) (-1 : ℝ)
  have hint_01 : ∫ τ in (0 : ℝ)..1, (A τ).logNorm = -1 := by simp [hlog]
  have hint_s1 : ∀ s : ℝ, ∫ τ in s..1, (A τ).logNorm = s - 1 := fun s ↦ by simp [hlog]
  have hduhamel : ∫ s in (0 : ℝ)..1, Real.exp (s - 1) = 1 - Real.exp (-1) := by
    have hc : Continuous fun s : ℝ ↦ Real.exp (s - 1) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Real.exp (s - 1)) (f' := fun s : ℝ ↦ Real.exp (s - 1)) (a := 0) (b := 1)
      (fun s _ ↦ ((hasDerivAt_id' s).sub_const 1).exp.congr_deriv (by ring))
      (hc.intervalIntegrable 0 1)
    linarith [show Real.exp ((1 : ℝ) - 1) = 1 by simp,
      show Real.exp ((0 : ℝ) - 1) = Real.exp (-1) by ring_nf]
  have hgron : ∫ s in (0 : ℝ)..1, Real.exp (1 - s) = Real.exp 1 - 1 := by
    have hc : Continuous fun s : ℝ ↦ Real.exp (1 - s) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -Real.exp (1 - s)) (f' := fun s : ℝ ↦ Real.exp (1 - s)) (a := 0) (b := 1)
      (fun s _ ↦ (((hasDerivAt_id' s).const_sub (1 : ℝ)).exp.neg).congr_deriv (by ring))
      (hc.intervalIntegrable 0 1)
    linarith [show -Real.exp ((1 : ℝ) - 1) = -1 by simp,
      show -Real.exp ((1 : ℝ) - 0) = -Real.exp 1 by simp]
  refine ⟨fun t _ ↦ by simpa [A, f, u] using hasDerivAt_const t (1 : ℝ), ?_, ?_⟩
  · simp only [u, f, Real.norm_eq_abs, abs_one, mul_one, hint_01, hint_s1, hduhamel]
    ring
  · simp only [u, f, Real.norm_eq_abs, abs_one, mul_one, hgron]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

end ODE
