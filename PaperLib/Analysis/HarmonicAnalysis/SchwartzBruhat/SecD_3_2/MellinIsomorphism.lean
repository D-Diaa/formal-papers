/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.L2Seminorms
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.NuclearMontel
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_2.SchwartzBruhatBridge
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ExpDecayAction
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Mellin Topological Linear Isomorphism onto Schwartz--Bergman Spaces on Vertical Strips

This module establishes the full topological `ℂ`-linear Mellin transform isomorphism from the
exponentially decaying Schwartz spaces `ExpDecaySchwartz I` and `SchwartzBruhat.ExpSchwartzPos I`
onto the Schwartz--Bergman strip space `Complex.SchwartzBergmanSpace I` for every nonempty open
convex subset `I ⊆ ℝ`, together with multiplicative-dilation equivariance, vertical-slice
Fourier identities, nested-strip restriction compatibility, nuclearity/Montel/strong-dual
reflexivity of `Complex.SchwartzBergmanSpace I`, and explicit Gaussian non-vacuity.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE`, `mellinSchwartzBergmanCLE_def`,
  `mellinSchwartzBergmanCLE_apply_of_mem`, `mellinSchwartzBergmanCLE_apply_of_notMem`,
  `mellinSchwartzBergmanCLE_eval`, `mellinSchwartzBergmanCLE_eq_mellin`,
  `mellinSchwartzBergmanCLE_symm_apply`, `mellinSchwartzBergmanCLE_symm_eq_mellinInv`,
  `expSchwartzPosMellinCLE`, `expSchwartzPosMellinCLE_def`,
  `expSchwartzPosMellinCLE_apply_eq_mellin`: Mellin topological `ℂ`-linear equivalences onto
  `Complex.SchwartzBergmanSpace I` and identification with `mellin` and `mellinInv`.
* `Complex.SchwartzBergmanSpace.mulCpowCLM`, `mulCpowCLM_apply`, `mulCpowCLE`, and
  `HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE_leftTranslate`,
  `verticalSliceCLM_mellinSchwartzBergmanCLE_eq_sliceSchwartzCLM`,
  `verticalSliceCLM_mellinSchwartzBergmanCLE_apply_eq_fourier`,
  `verticalSliceCLM_mellinSchwartzBergmanCLE_apply_eq_fourierInv`,
  `fourier_weightSchwartz_eq_verticalSliceCLM_mellinSchwartzBergmanCLE`: dilation-character
  equivariance and vertical-line Fourier identities.
* `HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE_comp_restrictCLM`,
  `mellinSchwartzBergmanCLE_restrictCLM_univ`,
  `restrictCLM_schwartzBergman_injective_of_mellin`, `mellinSchwartzBergmanCLE_univ`,
  `mellinSchwartzBergmanCLE_Ioi_zero`, `mellinSchwartzBergmanCLE_Iio_zero`,
  `mellinSchwartzBergmanCLE_Ioo`: nested-strip compatibility and strip specializations.
* `Complex.SchwartzBergmanSpace.polynormableSpace`, `isNuclearSpace`, `montelSpace`,
  `barrelledSpace`, `strongDual_t2Space`, `strongDual_completeSpace`,
  `strongDual_quasiCompleteSpace`, `strongDual_polynormableSpace`,
  `strongDual_isNuclearSpace`, `strongDual_montelSpace`, `doubleDualCLE`: locally convex
  nuclear, Montel, strong-dual, and bidual-reflexivity properties on `SchwartzBergmanSpace I`.
* `HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE_logGaussian_apply` and
  `Complex.SchwartzBergmanSpace.mellinSchwartzBergman_logGaussian_nonvacuity`: exact Gaussian
  Mellin formula on `verticalStripSet I` and non-vacuity witness on `(0, ∞)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped FourierTransform NNReal Real SchwartzMap

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Mellin topological linear isomorphism onto `Complex.SchwartzBergmanSpace I` -/

/-- Topological `ℂ`-linear Mellin transform isomorphism
`ExpDecaySchwartz I ≃L[ℂ] Complex.SchwartzBergmanSpace I` for any nonempty open convex
`I ⊆ ℝ`. -/
def mellinSchwartzBergmanCLE (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : ExpDecaySchwartz I ≃L[ℂ] Complex.SchwartzBergmanSpace I :=
  (mellinCLE I hI_open hI_conv hI_ne).trans (analyticRapidDecayEquivSchwartzBergman I)

/-- Definitional factorization of `mellinSchwartzBergmanCLE` as `mellinCLE` composed with
`analyticRapidDecayEquivSchwartzBergman`. -/
theorem mellinSchwartzBergmanCLE_def (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) :
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne =
      (mellinCLE I hI_open hI_conv hI_ne).trans (analyticRapidDecayEquivSchwartzBergman I) := by
  rfl

/-- Everywhere on `ℂ`, `mellinSchwartzBergmanCLE ... f s` equals `(mellinCLM ... f).eval s`. -/
theorem mellinSchwartzBergmanCLE_eval {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (f : ExpDecaySchwartz I) (s : ℂ) :
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f s =
      (mellinCLM I hI_open hI_conv hI_ne f).eval s := by
  change analyticRapidDecayEquivSchwartzBergman I (mellinCLE I hI_open hI_conv hI_ne f) s = _
  rw [analyticRapidDecayEquivSchwartzBergman_eval, mellinCLE_apply]

@[simp]
theorem mellinSchwartzBergmanCLE_apply_of_mem {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (f : ExpDecaySchwartz I) {s : ℂ}
    (hs : s ∈ Complex.verticalStripSet I) :
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f s =
      ∫ u : ℝ, f (expPosReal u) * Complex.exp (s * (u : ℂ)) := by
  have hs' : s ∈ verticalStrip I := hs
  change analyticRapidDecayEquivSchwartzBergman I (mellinCLE I hI_open hI_conv hI_ne f) s = _
  rw [analyticRapidDecayEquivSchwartzBergman_apply_of_mem I _ hs', mellinCLE_apply,
    mellinCLM_apply]

@[simp]
theorem mellinSchwartzBergmanCLE_apply_of_notMem {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (f : ExpDecaySchwartz I) {s : ℂ}
    (hs : s.re ∉ I) :
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f s = 0 :=
  (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f).map_zero_of_notMem hs

/-- Inside the vertical strip `Complex.verticalStripSet I`, `mellinSchwartzBergmanCLE` agrees
with the classical Mathlib Mellin transform `mellin (rPosExtendZero f) s`. -/
theorem mellinSchwartzBergmanCLE_eq_mellin {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (f : ExpDecaySchwartz I) {s : ℂ}
    (hs : s ∈ Complex.verticalStripSet I) :
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f s =
      _root_.mellin (rPosExtendZero f) s := by
  rw [mellinSchwartzBergmanCLE_apply_of_mem hI_open hI_conv hI_ne f hs, _root_.mellin]
  have hsub := integral_comp_exp (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • rPosExtendZero f t)
  rw [← hsub]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [Complex.real_smul, smul_eq_mul, rPosExtendZero_expPosReal,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add]
  have hexp : (u : ℂ) + (u : ℂ) * (s - 1) = s * (u : ℂ) := by ring
  rw [hexp, mul_comm]

/-- Vertical-line inverse Mellin integral formula for `(mellinSchwartzBergmanCLE ...).symm` at
`expPosReal u` along any vertical contour `Re(s) = a` (`a ∈ I`). -/
theorem mellinSchwartzBergmanCLE_symm_apply {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (ϕ : Complex.SchwartzBergmanSpace I)
    {a : ℝ} (ha : a ∈ I) (u : ℝ) :
    (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne).symm ϕ (expPosReal u) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, ϕ ((a : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((a : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) := by
  change (mellinCLE I hI_open hI_conv hI_ne).symm
      ((analyticRapidDecayEquivSchwartzBergman I).symm ϕ) (expPosReal u) = _
  rw [mellinCLE_symm_apply, mellinInvCLM_apply_expPosReal hI_open hI_conv hI_ne _ ha u]
  congr 2
  ext y
  have hmem : (a : ℂ) + (y : ℂ) * Complex.I ∈ verticalStrip I := by simp [ha]
  rw [AnalyticRapidDecay.eval_of_mem _ hmem, analyticRapidDecayEquivSchwartzBergman_symm_apply]

/-- Everywhere on `ℝ≥0ˣ`, `(mellinSchwartzBergmanCLE ...).symm ϕ t` agrees with Mathlib's
inverse Mellin transform `mellinInv a ϕ t` for every `a ∈ I`. -/
theorem mellinSchwartzBergmanCLE_symm_eq_mellinInv {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (ϕ : Complex.SchwartzBergmanSpace I)
    {a : ℝ} (ha : a ∈ I) (t : ℝ≥0ˣ) :
    (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne).symm ϕ t =
      _root_.mellinInv a ϕ ((t : ℝ≥0) : ℝ) := by
  conv_lhs => rw [← expPosReal_log t]
  rw [mellinSchwartzBergmanCLE_symm_apply hI_open hI_conv hI_ne ϕ ha,
    _root_.mellinInv, Complex.real_smul, one_div, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 2
  ext y
  have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  rw [smul_eq_mul, mul_comm,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
    ← Complex.ofReal_log ht_pos.le, mul_neg,
    mul_comm (Real.log ((t : ℝ≥0) : ℝ) : ℂ)]

/-- Topological `ℂ`-linear Mellin transform isomorphism
`SchwartzBruhat.ExpSchwartzPos I ≃L[ℂ] Complex.SchwartzBergmanSpace I` for any nonempty open
convex `I ⊆ ℝ`. -/
def expSchwartzPosMellinCLE (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) :
    _root_.SchwartzBruhat.ExpSchwartzPos I ≃L[ℂ] Complex.SchwartzBergmanSpace I :=
  (expDecaySchwartzEquivExpSchwartzPos I).symm.trans
    (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne)

/-- Definitional factorization of `expSchwartzPosMellinCLE`. -/
theorem expSchwartzPosMellinCLE_def (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) :
    expSchwartzPosMellinCLE I hI_open hI_conv hI_ne =
      (expDecaySchwartzEquivExpSchwartzPos I).symm.trans
        (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne) := by
  rfl

@[simp]
theorem expSchwartzPosMellinCLE_apply_of_mem {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (g : _root_.SchwartzBruhat.ExpSchwartzPos I)
    {s : ℂ} (hs : s ∈ Complex.verticalStripSet I) :
    expSchwartzPosMellinCLE I hI_open hI_conv hI_ne g s =
      ∫ u : ℝ, g (expPosReal u) * Complex.exp (s * (u : ℂ)) := by
  change mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne
      ((expDecaySchwartzEquivExpSchwartzPos I).symm g) s = _
  rw [mellinSchwartzBergmanCLE_apply_of_mem hI_open hI_conv hI_ne _ hs]
  simp_rw [expDecaySchwartzEquivExpSchwartzPos_symm_apply]

@[simp]
theorem expSchwartzPosMellinCLE_apply_of_notMem {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (g : _root_.SchwartzBruhat.ExpSchwartzPos I)
    {s : ℂ} (hs : s.re ∉ I) :
    expSchwartzPosMellinCLE I hI_open hI_conv hI_ne g s = 0 :=
  (expSchwartzPosMellinCLE I hI_open hI_conv hI_ne g).map_zero_of_notMem hs

/-- Inside `Complex.verticalStripSet I`, `expSchwartzPosMellinCLE` agrees with
`mellin (rPosExtendZero g) s`. -/
theorem expSchwartzPosMellinCLE_apply_eq_mellin {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (g : _root_.SchwartzBruhat.ExpSchwartzPos I)
    {s : ℂ} (hs : s ∈ Complex.verticalStripSet I) :
    expSchwartzPosMellinCLE I hI_open hI_conv hI_ne g s =
      _root_.mellin (rPosExtendZero g) s := by
  change mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne
      ((expDecaySchwartzEquivExpSchwartzPos I).symm g) s = _
  rw [mellinSchwartzBergmanCLE_eq_mellin hI_open hI_conv hI_ne _ hs]
  congr 1
  ext x
  by_cases hx : 0 < x
  · simp [rPosExtendZero_pos, hx]
  · simp [rPosExtendZero_of_nonpos _ (not_lt.mp hx)]

/-- Vertical-line inverse Mellin formula for `(expSchwartzPosMellinCLE ...).symm` via
`mellinInv`. -/
theorem expSchwartzPosMellinCLE_symm_apply {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (ϕ : Complex.SchwartzBergmanSpace I)
    {a : ℝ} (ha : a ∈ I) (t : ℝ≥0ˣ) :
    (expSchwartzPosMellinCLE I hI_open hI_conv hI_ne).symm ϕ t =
      _root_.mellinInv a ϕ ((t : ℝ≥0) : ℝ) := by
  change expDecaySchwartzEquivExpSchwartzPos I
      ((mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne).symm ϕ) t = _
  rw [expDecaySchwartzEquivExpSchwartzPos_apply,
    mellinSchwartzBergmanCLE_symm_eq_mellinInv hI_open hI_conv hI_ne ϕ ha t]

end HarmonicAnalysis.SchwartzBruhat

/-! ### Character multiplication on `Complex.SchwartzBergmanSpace` and equivariance -/

namespace Complex.SchwartzBergmanSpace

private lemma cpow_rPos_eq_exp (t₀ : ℝ≥0ˣ) (s : ℂ) :
    (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s = Complex.exp (s * (Real.log ((t₀ : ℝ≥0) : ℝ) : ℂ)) := by
  have ht : 0 < ((t₀ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t₀.ne_zero.bot_lt
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log ht.le, mul_comm]

private lemma norm_cpow_rPos_le {I : Set ℝ} (t₀ : ℝ≥0ˣ) (J : Complex.CompactSubinterval I)
    {s : ℂ} (hs : s ∈ Complex.verticalStripSet (Set.Icc J.lower J.upper)) :
    ‖(((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s‖ ≤
      Real.exp (max (J.lower * Real.log ((t₀ : ℝ≥0) : ℝ))
        (J.upper * Real.log ((t₀ : ℝ≥0) : ℝ))) := by
  rw [cpow_rPos_eq_exp, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  refine Real.exp_le_exp.mpr ?_
  rcases le_total (Real.log ((t₀ : ℝ≥0) : ℝ)) 0 with hv | hv
  · exact (mul_le_mul_of_nonpos_right hs.1 hv).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonneg_right hs.2 hv).trans (le_max_right _ _)

private def mulCpowFun (I : Set ℝ) (t₀ : ℝ≥0ˣ) (ϕ : SchwartzBergmanSpace I) :
    SchwartzBergmanSpace I where
  toFun s := (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ϕ s
  differentiableOn' := by
    have hce : Differentiable ℂ (fun s : ℂ ↦ (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s) := by
      simp_rw [cpow_rPos_eq_exp]
      exact (differentiable_id.mul (differentiable_const _)).cexp
    exact hce.differentiableOn.mul ϕ.differentiableOn
  decay' c d hcd hsub N := by
    let J : Complex.CompactSubinterval I := ⟨c, d, hcd, hsub⟩
    let v : ℝ := Real.log ((t₀ : ℝ≥0) : ℝ)
    refine ⟨Real.exp (max (J.lower * v) (J.upper * v)) * stripSupSeminorm I (J, N) ϕ,
      fun s hs ↦ ?_⟩
    rw [show s ^ N * ((((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ϕ s) =
      (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * (s ^ N * ϕ s) by ring, norm_mul]
    exact mul_le_mul (norm_cpow_rPos_le t₀ J hs) (norm_pow_mul_le_stripSupSeminorm ϕ J N hs)
      (norm_nonneg _) (Real.exp_nonneg _)
  eq_zero_of_notMem' z hz := by rw [ϕ.map_zero_of_notMem hz, mul_zero]

/-- Character multiplication `ϕ ↦ (s ↦ t₀ ^ s * ϕ s)` on `Complex.SchwartzBergmanSpace I` as a
continuous `ℂ`-linear operator. -/
def mulCpowCLM (I : Set ℝ) (t₀ : ℝ≥0ˣ) :
    SchwartzBergmanSpace I →L[ℂ] SchwartzBergmanSpace I :=
  let L : SchwartzBergmanSpace I →ₗ[ℂ] SchwartzBergmanSpace I :=
    { toFun := mulCpowFun I t₀
      map_add' := fun ϕ ψ ↦ ext fun s ↦ by
        change (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * (ϕ s + ψ s) =
          (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ϕ s + (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ψ s
        ring
      map_smul' := fun c ϕ ↦ ext fun s ↦ by
        change (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * (c * ϕ s) =
          c * ((((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ϕ s)
        ring }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms_stripSupSeminorm I)
        (withSeminorms_stripSupSeminorm I) L fun ⟨J, N⟩ ↦ ?_
      let v : ℝ := Real.log ((t₀ : ℝ≥0) : ℝ)
      let C : ℝ≥0 := ⟨Real.exp (max (J.lower * v) (J.upper * v)), (Real.exp_pos _).le⟩
      refine ⟨{(J, N)}, C, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton]
      refine stripSupSeminorm_le (L ϕ) J N fun s hs ↦ ?_
      change ‖s ^ N * ((((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ϕ s)‖ ≤
        (C : ℝ) * stripSupSeminorm I (J, N) ϕ
      rw [show s ^ N * ((((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ϕ s) =
        (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * (s ^ N * ϕ s) by ring, norm_mul]
      exact mul_le_mul (norm_cpow_rPos_le t₀ J hs)
        (norm_pow_mul_le_stripSupSeminorm ϕ J N hs) (norm_nonneg _) C.coe_nonneg }

/-- Pointwise evaluation formula for `mulCpowCLM` on all of `ℂ`. -/
theorem mulCpowCLM_apply (I : Set ℝ) (t₀ : ℝ≥0ˣ) (ϕ : SchwartzBergmanSpace I) (s : ℂ) :
    mulCpowCLM I t₀ ϕ s = (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ϕ s := by
  rfl

@[simp]
theorem mulCpowCLM_apply_of_mem (I : Set ℝ) (t₀ : ℝ≥0ˣ) (ϕ : SchwartzBergmanSpace I)
    {s : ℂ} (_hs : s ∈ Complex.verticalStripSet I) :
    mulCpowCLM I t₀ ϕ s = (((t₀ : ℝ≥0) : ℝ) : ℂ) ^ s * ϕ s := by
  rfl

@[simp]
theorem mulCpowCLM_apply_of_notMem (I : Set ℝ) (t₀ : ℝ≥0ˣ) (ϕ : SchwartzBergmanSpace I)
    {s : ℂ} (hs : s.re ∉ I) :
    mulCpowCLM I t₀ ϕ s = 0 :=
  (mulCpowCLM I t₀ ϕ).map_zero_of_notMem hs

/-- Character multiplication by `1` is the identity on `SchwartzBergmanSpace I`. -/
theorem mulCpowCLM_one (I : Set ℝ) :
    mulCpowCLM I 1 = ContinuousLinearMap.id ℂ (SchwartzBergmanSpace I) := by
  ext ϕ s
  by_cases hs : s.re ∈ I
  · have hs' : s ∈ Complex.verticalStripSet I := hs
    simp [hs']
  · rw [ContinuousLinearMap.id_apply, mulCpowCLM_apply_of_notMem I 1 ϕ hs,
      (ϕ.map_zero_of_notMem hs).symm]

/-- Character multiplication on `SchwartzBergmanSpace I` is multiplicative in `ℝ≥0ˣ`. -/
theorem mulCpowCLM_mul (I : Set ℝ) (t₁ t₂ : ℝ≥0ˣ) :
    mulCpowCLM I (t₁ * t₂) = (mulCpowCLM I t₁).comp (mulCpowCLM I t₂) := by
  ext ϕ s
  by_cases hs : s.re ∈ I
  · have hs' : s ∈ Complex.verticalStripSet I := hs
    simp only [ContinuousLinearMap.comp_apply, mulCpowCLM_apply_of_mem _ _ _ hs',
      Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg NNReal.zero_le_coe NNReal.zero_le_coe, mul_assoc]
  · simp [hs]

/-- Character multiplication `ϕ ↦ (s ↦ t₀ ^ s * ϕ s)` as a topological `ℂ`-linear automorphism of
`Complex.SchwartzBergmanSpace I`. -/
def mulCpowCLE (I : Set ℝ) (t₀ : ℝ≥0ˣ) :
    SchwartzBergmanSpace I ≃L[ℂ] SchwartzBergmanSpace I :=
  ContinuousLinearEquiv.equivOfInverse (mulCpowCLM I t₀) (mulCpowCLM I t₀⁻¹)
    (fun ϕ ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← mulCpowCLM_mul, inv_mul_cancel, mulCpowCLM_one]
      rfl)
    (fun ϕ ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← mulCpowCLM_mul, mul_inv_cancel, mulCpowCLM_one]
      rfl)

@[simp]
theorem mulCpowCLE_apply (I : Set ℝ) (t₀ : ℝ≥0ˣ) (ϕ : SchwartzBergmanSpace I) :
    mulCpowCLE I t₀ ϕ = mulCpowCLM I t₀ ϕ := by
  rfl

@[simp]
theorem mulCpowCLE_symm_apply (I : Set ℝ) (t₀ : ℝ≥0ˣ) (ϕ : SchwartzBergmanSpace I) :
    (mulCpowCLE I t₀).symm ϕ = mulCpowCLM I t₀⁻¹ ϕ := by
  rfl

end Complex.SchwartzBergmanSpace

namespace HarmonicAnalysis.SchwartzBruhat

/-- The bridge `analyticRapidDecayEquivSchwartzBergman I` intertwines
`AnalyticRapidDecay.charMulCLM t₀` with `Complex.SchwartzBergmanSpace.mulCpowCLM I t₀`. -/
theorem analyticRapidDecayEquivSchwartzBergman_charMulCLM (I : Set ℝ) (t₀ : ℝ≥0ˣ)
    (F : AnalyticRapidDecay I) :
    analyticRapidDecayEquivSchwartzBergman I (AnalyticRapidDecay.charMulCLM t₀ F) =
      Complex.SchwartzBergmanSpace.mulCpowCLM I t₀
        (analyticRapidDecayEquivSchwartzBergman I F) := by
  refine Complex.SchwartzBergmanSpace.ext_on_strip fun s hs ↦ ?_
  have hs' : s ∈ verticalStrip I := hs
  have ht : 0 < ((t₀ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t₀.ne_zero.bot_lt
  rw [analyticRapidDecayEquivSchwartzBergman_apply_of_mem I _ hs',
    AnalyticRapidDecay.charMulCLM_apply,
    Complex.SchwartzBergmanSpace.mulCpowCLM_apply_of_mem I t₀ _ hs,
    analyticRapidDecayEquivSchwartzBergman_apply_of_mem I F hs',
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log ht.le, mul_comm (s : ℂ) _]

/-- **Dilation-character equivariance**: `mellinSchwartzBergmanCLE` intertwines left translation
`ExpDecaySchwartz.leftTranslateCLM t₀` on `ℝ≥0ˣ` with `mulCpowCLM I t₀` on
`Complex.SchwartzBergmanSpace I`. -/
theorem mellinSchwartzBergmanCLE_leftTranslate {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (t₀ : ℝ≥0ˣ) (f : ExpDecaySchwartz I) :
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne (ExpDecaySchwartz.leftTranslateCLM t₀ f) =
      Complex.SchwartzBergmanSpace.mulCpowCLM I t₀
        (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f) := by
  change analyticRapidDecayEquivSchwartzBergman I
      (mellinCLE I hI_open hI_conv hI_ne (ExpDecaySchwartz.leftTranslateCLM t₀ f)) =
    Complex.SchwartzBergmanSpace.mulCpowCLM I t₀
      (analyticRapidDecayEquivSchwartzBergman I (mellinCLE I hI_open hI_conv hI_ne f))
  rw [mellinCLE_apply, mellinCLE_apply, mellinCLM_leftTranslate,
    analyticRapidDecayEquivSchwartzBergman_charMulCLM]

/-- Vertical-line restriction `Complex.SchwartzBergmanSpace.verticalSliceCLM` on
`mellinSchwartzBergmanCLE` agrees with `AnalyticRapidDecay.sliceSchwartzCLM` on `mellinCLM`. -/
theorem verticalSliceCLM_mellinSchwartzBergmanCLE_eq_sliceSchwartzCLM {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (a : I)
    (f : ExpDecaySchwartz I) :
    Complex.SchwartzBergmanSpace.verticalSliceCLM hI_open a.2
        (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f) =
      AnalyticRapidDecay.sliceSchwartzCLM hI_open a (mellinCLM I hI_open hI_conv hI_ne f) := by
  ext y
  have hmem : (a.1 : ℂ) + (y : ℂ) * Complex.I ∈ Complex.verticalStripSet I := by simp [a.2]
  rw [Complex.SchwartzBergmanSpace.verticalSliceCLM_apply,
    AnalyticRapidDecay.sliceSchwartzCLM_apply, mellinSchwartzBergmanCLE_eval,
    AnalyticRapidDecay.eval_of_mem _ hmem]

/-- Along any vertical line `Re(s) = a.1` (`a : I`), the vertical slice of
`mellinSchwartzBergmanCLE` evaluates to the Fourier transform of the exponentially weighted
Schwartz function `ExpDecaySchwartz.weightSchwartz a f` at `-y / (2 * π)`. -/
theorem verticalSliceCLM_mellinSchwartzBergmanCLE_apply_eq_fourier {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (a : I)
    (f : ExpDecaySchwartz I) (y : ℝ) :
    Complex.SchwartzBergmanSpace.verticalSliceCLM hI_open a.2
        (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f) y =
      𝓕 (ExpDecaySchwartz.weightSchwartz a f) (-y / (2 * Real.pi)) := by
  have hmem : (a.1 : ℂ) + (y : ℂ) * Complex.I ∈ Complex.verticalStripSet I := by simp [a.2]
  rw [Complex.SchwartzBergmanSpace.verticalSliceCLM_apply,
    mellinSchwartzBergmanCLE_apply_of_mem hI_open hI_conv hI_ne f hmem,
    SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [ExpDecaySchwartz.weightSchwartz_apply, smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show -2 * Real.pi * u * (-y / (2 * Real.pi)) = y * u by field_simp [hpi]]
  have hexp : ((a.1 : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ) =
      ((a.1 * u : ℝ) : ℂ) + ((y * u : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hexp, Complex.exp_add, Complex.ofReal_exp]
  ring

/-- Along any vertical line `Re(s) = a.1` (`a : I`), the vertical slice of
`mellinSchwartzBergmanCLE` equals the inverse Fourier transform of
`ExpDecaySchwartz.weightSchwartz a f` at `y / (2 * π)`. -/
theorem verticalSliceCLM_mellinSchwartzBergmanCLE_apply_eq_fourierInv {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (a : I)
    (f : ExpDecaySchwartz I) (y : ℝ) :
    Complex.SchwartzBergmanSpace.verticalSliceCLM hI_open a.2
        (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f) y =
      𝓕⁻ (ExpDecaySchwartz.weightSchwartz a f) (y / (2 * Real.pi)) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← neg_div]
  exact verticalSliceCLM_mellinSchwartzBergmanCLE_apply_eq_fourier hI_open hI_conv hI_ne a f y

/-- Conversely, the Fourier transform of `ExpDecaySchwartz.weightSchwartz a f` at frequency `ξ`
equals the vertical slice of `mellinSchwartzBergmanCLE` at `-2 * π * ξ`. -/
theorem fourier_weightSchwartz_eq_verticalSliceCLM_mellinSchwartzBergmanCLE {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (a : I)
    (f : ExpDecaySchwartz I) (ξ : ℝ) :
    𝓕 (ExpDecaySchwartz.weightSchwartz a f) ξ =
      Complex.SchwartzBergmanSpace.verticalSliceCLM hI_open a.2
        (mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne f) (-2 * Real.pi * ξ) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [verticalSliceCLM_mellinSchwartzBergmanCLE_apply_eq_fourier hI_open hI_conv hI_ne a f]
  congr 1
  field_simp [hpi]

/-! ### Nested-strip restriction compatibility and standard strip specializations -/

/-- `mellinSchwartzBergmanCLE` commutes with restriction maps `ExpDecaySchwartz.restrictCLM`
and `Complex.SchwartzBergmanSpace.restrictCLM` for nested nonempty open convex strips
`I₁ ⊆ I₂`. -/
theorem mellinSchwartzBergmanCLE_comp_restrictCLM {I₁ I₂ : Set ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conv : Convex ℝ I₁) (hI₁_ne : I₁.Nonempty)
    (hI₂_open : IsOpen I₂) (hI₂_conv : Convex ℝ I₂) (hI₂_ne : I₂.Nonempty)
    (hsub : I₁ ⊆ I₂) (f : ExpDecaySchwartz I₂) :
    mellinSchwartzBergmanCLE I₁ hI₁_open hI₁_conv hI₁_ne (ExpDecaySchwartz.restrictCLM hsub f) =
      Complex.SchwartzBergmanSpace.restrictCLM hsub
        (mellinSchwartzBergmanCLE I₂ hI₂_open hI₂_conv hI₂_ne f) := by
  refine Complex.SchwartzBergmanSpace.ext_on_strip fun s hs ↦ ?_
  have hs₂ : s ∈ Complex.verticalStripSet I₂ := Complex.verticalStripSet_mono hsub hs
  rw [Complex.SchwartzBergmanSpace.restrictCLM_apply_of_mem hsub _ hs,
    mellinSchwartzBergmanCLE_apply_of_mem hI₁_open hI₁_conv hI₁_ne _ hs,
    mellinSchwartzBergmanCLE_apply_of_mem hI₂_open hI₂_conv hI₂_ne _ hs₂]
  simp only [ExpDecaySchwartz.restrictCLM_apply]

/-- Restriction compatibility between `I ⊆ Set.univ` and the whole complex plane strip. -/
theorem mellinSchwartzBergmanCLE_restrictCLM_univ {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (f : ExpDecaySchwartz Set.univ) :
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne
        (ExpDecaySchwartz.restrictCLM (Set.subset_univ I) f) =
      Complex.SchwartzBergmanSpace.restrictCLM (Set.subset_univ I)
        (mellinSchwartzBergmanCLE Set.univ isOpen_univ convex_univ Set.univ_nonempty f) :=
  mellinSchwartzBergmanCLE_comp_restrictCLM hI_open hI_conv hI_ne isOpen_univ convex_univ
    Set.univ_nonempty (Set.subset_univ I) f

/-- **Analytic continuation uniqueness via Mellin**: injectivity of
`Complex.SchwartzBergmanSpace.restrictCLM hsub` for nested nonempty open convex strips `I₁ ⊆ I₂`
follows directly from `ExpDecaySchwartz.restrictCLM_injective` and Mellin intertwining. -/
theorem restrictCLM_schwartzBergman_injective_of_mellin {I₁ I₂ : Set ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conv : Convex ℝ I₁) (hI₁_ne : I₁.Nonempty)
    (hI₂_open : IsOpen I₂) (hI₂_conv : Convex ℝ I₂) (hI₂_ne : I₂.Nonempty)
    (hsub : I₁ ⊆ I₂) :
    Function.Injective (Complex.SchwartzBergmanSpace.restrictCLM hsub) := by
  intro ϕ ψ hEq
  let e₁ := mellinSchwartzBergmanCLE I₁ hI₁_open hI₁_conv hI₁_ne
  let e₂ := mellinSchwartzBergmanCLE I₂ hI₂_open hI₂_conv hI₂_ne
  have h1 : e₁ (ExpDecaySchwartz.restrictCLM hsub (e₂.symm ϕ)) =
      e₁ (ExpDecaySchwartz.restrictCLM hsub (e₂.symm ψ)) := by
    rw [mellinSchwartzBergmanCLE_comp_restrictCLM hI₁_open hI₁_conv hI₁_ne hI₂_open hI₂_conv
      hI₂_ne hsub, mellinSchwartzBergmanCLE_comp_restrictCLM hI₁_open hI₁_conv hI₁_ne hI₂_open
      hI₂_conv hI₂_ne hsub]
    simp only [e₂, ContinuousLinearEquiv.apply_symm_apply, hEq]
  have h2 : e₂.symm ϕ = e₂.symm ψ :=
    ExpDecaySchwartz.restrictCLM_injective hsub (e₁.injective h1)
  exact e₂.symm.injective h2

/-- Specialization of `mellinSchwartzBergmanCLE` to the entire complex plane (`I = Set.univ`). -/
theorem mellinSchwartzBergmanCLE_univ :
    ∃ e : ExpDecaySchwartz (Set.univ : Set ℝ) ≃L[ℂ]
        Complex.SchwartzBergmanSpace (Set.univ : Set ℝ),
      (∀ f (s : ℂ), e f s = ∫ u : ℝ, f (expPosReal u) * Complex.exp (s * (u : ℂ))) ∧
      (∀ f (s : ℂ), e f s = _root_.mellin (rPosExtendZero f) s) := by
  refine ⟨mellinSchwartzBergmanCLE Set.univ isOpen_univ convex_univ Set.univ_nonempty, ?_, ?_⟩
  · intro f s
    exact mellinSchwartzBergmanCLE_apply_of_mem isOpen_univ convex_univ Set.univ_nonempty f
      (Set.mem_univ _)
  · intro f s
    exact mellinSchwartzBergmanCLE_eq_mellin isOpen_univ convex_univ Set.univ_nonempty f
      (Set.mem_univ _)

/-- Specialization of `mellinSchwartzBergmanCLE` to the open right half-plane `Re(s) > 0`
(`I = Set.Ioi 0`). -/
theorem mellinSchwartzBergmanCLE_Ioi_zero :
    ∃ e : ExpDecaySchwartz (Set.Ioi (0 : ℝ)) ≃L[ℂ]
        Complex.SchwartzBergmanSpace (Set.Ioi (0 : ℝ)),
      (∀ f {s : ℂ}, 0 < s.re → e f s = ∫ u : ℝ, f (expPosReal u) * Complex.exp (s * (u : ℂ))) ∧
      (∀ f {s : ℂ}, 0 < s.re → e f s = _root_.mellin (rPosExtendZero f) s) := by
  refine ⟨mellinSchwartzBergmanCLE (Set.Ioi 0) isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi,
    ?_, ?_⟩
  · intro f s hs
    exact mellinSchwartzBergmanCLE_apply_of_mem isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi f hs
  · intro f s hs
    exact mellinSchwartzBergmanCLE_eq_mellin isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi f hs

/-- Specialization of `mellinSchwartzBergmanCLE` to the open left half-plane `Re(s) < 0`
(`I = Set.Iio 0`). -/
theorem mellinSchwartzBergmanCLE_Iio_zero :
    ∃ e : ExpDecaySchwartz (Set.Iio (0 : ℝ)) ≃L[ℂ]
        Complex.SchwartzBergmanSpace (Set.Iio (0 : ℝ)),
      (∀ f {s : ℂ}, s.re < 0 → e f s = ∫ u : ℝ, f (expPosReal u) * Complex.exp (s * (u : ℂ))) ∧
      (∀ f {s : ℂ}, s.re < 0 → e f s = _root_.mellin (rPosExtendZero f) s) := by
  refine ⟨mellinSchwartzBergmanCLE (Set.Iio 0) isOpen_Iio (convex_Iio 0) Set.nonempty_Iio,
    ?_, ?_⟩
  · intro f s hs
    exact mellinSchwartzBergmanCLE_apply_of_mem isOpen_Iio (convex_Iio 0) Set.nonempty_Iio f hs
  · intro f s hs
    exact mellinSchwartzBergmanCLE_eq_mellin isOpen_Iio (convex_Iio 0) Set.nonempty_Iio f hs

/-- Specialization of `mellinSchwartzBergmanCLE` to any nonempty bounded open strip
`a < Re(s) < b` (`I = Set.Ioo a b`). -/
theorem mellinSchwartzBergmanCLE_Ioo {a b : ℝ} (hab : a < b) :
    ∃ e : ExpDecaySchwartz (Set.Ioo a b) ≃L[ℂ] Complex.SchwartzBergmanSpace (Set.Ioo a b),
      (∀ f {s : ℂ}, a < s.re → s.re < b →
        e f s = ∫ u : ℝ, f (expPosReal u) * Complex.exp (s * (u : ℂ))) ∧
      (∀ f {s : ℂ}, a < s.re → s.re < b →
        e f s = _root_.mellin (rPosExtendZero f) s) := by
  refine ⟨mellinSchwartzBergmanCLE (Set.Ioo a b) isOpen_Ioo (convex_Ioo a b)
    (Set.nonempty_Ioo.mpr hab), ?_, ?_⟩
  · intro f s hsa hsb
    exact mellinSchwartzBergmanCLE_apply_of_mem isOpen_Ioo (convex_Ioo a b)
      (Set.nonempty_Ioo.mpr hab) f ⟨hsa, hsb⟩
  · intro f s hsa hsb
    exact mellinSchwartzBergmanCLE_eq_mellin isOpen_Ioo (convex_Ioo a b)
      (Set.nonempty_Ioo.mpr hab) f ⟨hsa, hsb⟩

end HarmonicAnalysis.SchwartzBruhat

/-! ### Nuclearity, Montel property, strong duals, and reflexivity of `SchwartzBergmanSpace I` -/

namespace Complex.SchwartzBergmanSpace

variable {I : Set ℝ}

/-- `SchwartzBergmanSpace I` is polynormable over `ℂ`. -/
theorem polynormableSpace : PolynormableSpace ℂ (SchwartzBergmanSpace I) :=
  (withSeminorms_stripSupSeminorm I).toPolynormableSpace

/-- For every nonempty open convex `I ⊆ ℝ`, `SchwartzBergmanSpace I` is a nuclear locally convex
space over `ℂ`. -/
theorem isNuclearSpace (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    IsNuclearSpace ℂ (SchwartzBergmanSpace I) :=
  have _ : Nonempty I := hI_ne.to_subtype
  let _ : IsNuclearSpace ℂ (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I) :=
    HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.isNuclearSpace
  IsNuclearSpace.of_continuousLinearEquiv
    (HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne).symm

/-- For every nonempty open convex `I ⊆ ℝ`, `SchwartzBergmanSpace I` is a Montel space. -/
theorem montelSpace (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    MontelSpace ℂ (SchwartzBergmanSpace I) :=
  let _ : CompleteSpace (SchwartzBergmanSpace I) := completeSpace hI_open
  let _ : PolynormableSpace ℂ (SchwartzBergmanSpace I) := polynormableSpace
  let _ : IsNuclearSpace ℂ (SchwartzBergmanSpace I) := isNuclearSpace hI_open hI_conv hI_ne
  IsNuclearSpace.toMontelSpace

/-- For every open `I ⊆ ℝ`, `SchwartzBergmanSpace I` is barrelled. -/
theorem barrelledSpace (hI_open : IsOpen I) : BarrelledSpace ℂ (SchwartzBergmanSpace I) :=
  let _ : IsFrechetSpace ℂ (SchwartzBergmanSpace I) := isFrechetSpace hI_open
  IsFrechetSpace.barrelledSpace

/-- `StrongDual ℂ (SchwartzBergmanSpace I)` is Hausdorff. -/
theorem strongDual_t2Space : T2Space (StrongDual ℂ (SchwartzBergmanSpace I)) :=
  inferInstance

/-- For every open `I ⊆ ℝ`, `StrongDual ℂ (SchwartzBergmanSpace I)` is complete. -/
theorem strongDual_completeSpace (hI_open : IsOpen I) :
    CompleteSpace (StrongDual ℂ (SchwartzBergmanSpace I)) :=
  let _ : IsFrechetSpace ℂ (SchwartzBergmanSpace I) := isFrechetSpace hI_open
  LocallyConvex.strongDual_completeSpace_of_isFrechetSpace

/-- For every open `I ⊆ ℝ`, `StrongDual ℂ (SchwartzBergmanSpace I)` is quasi-complete. -/
theorem strongDual_quasiCompleteSpace (hI_open : IsOpen I) :
    QuasiCompleteSpace ℂ (StrongDual ℂ (SchwartzBergmanSpace I)) :=
  let _ : CompleteSpace (StrongDual ℂ (SchwartzBergmanSpace I)) :=
    strongDual_completeSpace hI_open
  inferInstance

/-- `StrongDual ℂ (SchwartzBergmanSpace I)` is polynormable over `ℂ`. -/
theorem strongDual_polynormableSpace :
    PolynormableSpace ℂ (StrongDual ℂ (SchwartzBergmanSpace I)) :=
  (StrongDual.withSeminorms_boundedSupSeminorm ℂ (SchwartzBergmanSpace I)).toPolynormableSpace

/-- For every nonempty open convex `I ⊆ ℝ`, `StrongDual ℂ (SchwartzBergmanSpace I)` is
nuclear. -/
theorem strongDual_isNuclearSpace (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) :
    IsNuclearSpace ℂ (StrongDual ℂ (SchwartzBergmanSpace I)) :=
  let _ : IsFrechetSpace ℂ (SchwartzBergmanSpace I) := isFrechetSpace hI_open
  let _ : IsNuclearSpace ℂ (SchwartzBergmanSpace I) := isNuclearSpace hI_open hI_conv hI_ne
  IsNuclearSpace.strongDual_of_isFrechetSpace

/-- For every nonempty open convex `I ⊆ ℝ`, `StrongDual ℂ (SchwartzBergmanSpace I)` is a Montel
space. -/
theorem strongDual_montelSpace (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) :
    MontelSpace ℂ (StrongDual ℂ (SchwartzBergmanSpace I)) :=
  let _ : CompleteSpace (StrongDual ℂ (SchwartzBergmanSpace I)) :=
    strongDual_completeSpace hI_open
  let _ : PolynormableSpace ℂ (StrongDual ℂ (SchwartzBergmanSpace I)) :=
    strongDual_polynormableSpace
  let _ : IsNuclearSpace ℂ (StrongDual ℂ (SchwartzBergmanSpace I)) :=
    strongDual_isNuclearSpace hI_open hI_conv hI_ne
  IsNuclearSpace.toMontelSpace

/-- For every nonempty open convex `I ⊆ ℝ`, `SchwartzBergmanSpace I` is canonically
topologically isomorphic to its strong bidual
`StrongDual ℂ (StrongDual ℂ (SchwartzBergmanSpace I))`. -/
def doubleDualCLE (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    SchwartzBergmanSpace I ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (SchwartzBergmanSpace I)) :=
  let _ : MontelSpace ℂ (SchwartzBergmanSpace I) := montelSpace hI_open hI_conv hI_ne
  let _ : BarrelledSpace ℂ (SchwartzBergmanSpace I) := barrelledSpace hI_open
  MontelSpace.doubleDualCLE ℂ (SchwartzBergmanSpace I)

@[simp]
theorem doubleDualCLE_apply (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (ϕ : SchwartzBergmanSpace I) (Λ : StrongDual ℂ (SchwartzBergmanSpace I)) :
    doubleDualCLE hI_open hI_conv hI_ne ϕ Λ = Λ ϕ := by
  rfl

@[simp]
theorem apply_doubleDualCLE_symm (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (Ψ : StrongDual ℂ (StrongDual ℂ (SchwartzBergmanSpace I)))
    (Λ : StrongDual ℂ (SchwartzBergmanSpace I)) :
    Λ ((doubleDualCLE hI_open hI_conv hI_ne).symm Ψ) = Ψ Λ :=
  let _ : MontelSpace ℂ (SchwartzBergmanSpace I) := montelSpace hI_open hI_conv hI_ne
  let _ : BarrelledSpace ℂ (SchwartzBergmanSpace I) := barrelledSpace hI_open
  MontelSpace.apply_doubleDualCLE_symm ℂ (SchwartzBergmanSpace I) Ψ Λ

end Complex.SchwartzBergmanSpace

/-! ### Explicit Gaussian Mellin formula and joint non-vacuity witness -/

namespace HarmonicAnalysis.SchwartzBruhat

/-- **Exact Gaussian Mellin transform**: on every nonempty open convex strip `I ⊆ ℝ`,
`mellinSchwartzBergmanCLE` sends `logGaussian I` (`t ↦ exp(-(log t)^2)`) to
`s ↦ √π * exp(s^2 / 4)` throughout `Complex.verticalStripSet I`. -/
theorem mellinSchwartzBergmanCLE_logGaussian_apply {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) {s : ℂ} (hs : s ∈ Complex.verticalStripSet I) :
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne (logGaussian I) s =
      (√Real.pi : ℂ) * Complex.exp (s ^ 2 / 4) := by
  let ϕ : Complex.SchwartzBergmanSpace I :=
    mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne (logGaussian I)
  let g : ℂ → ℂ := fun z ↦ (√Real.pi : ℂ) * Complex.exp (z ^ 2 / 4)
  have hreal : ∀ x ∈ I, (ϕ : ℂ → ℂ) (x : ℂ) = g (x : ℂ) := by
    intro x hx
    have hx_mem : (x : ℂ) ∈ Complex.verticalStripSet I := by simpa using hx
    change mellinSchwartzBergmanCLE I hI_open hI_conv hI_ne (logGaussian I) (x : ℂ) = _
    rw [mellinSchwartzBergmanCLE_apply_of_mem hI_open hI_conv hI_ne (logGaussian I) hx_mem]
    have hpt : (fun u : ℝ ↦ logGaussian I (expPosReal u) * Complex.exp ((x : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ ((Real.exp (x ^ 2 / 4) * Real.exp (-(1 : ℝ) * (u - x / 2) ^ 2) : ℝ) : ℂ) := by
      ext u
      rw [logGaussian_apply, log_expPosReal, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hg : (∫ u : ℝ, Real.exp (-(1 : ℝ) * (u - x / 2) ^ 2)) = √Real.pi := by
      have hsh := integral_sub_right_eq_self (μ := volume)
        (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2)) (x / 2)
      rw [hsh, integral_gaussian, div_one]
    rw [hpt, integral_complex_ofReal, integral_const_mul, hg]
    simp only [g, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    ring
  obtain ⟨a, ha⟩ := hI_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI_open a ha
  have hfreq : ∃ᶠ z in 𝓝[≠] (a : ℂ), (ϕ : ℂ → ℂ) z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    set ε : ℝ := min r δ / 2
    have hε_pos : 0 < ε := half_pos (lt_min hr_pos hδ_pos)
    have hε_r : ε < r := (half_lt_self (lt_min hr_pos hδ_pos)).trans_le (min_le_left r δ)
    have hε_δ : ε < δ := (half_lt_self (lt_min hr_pos hδ_pos)).trans_le (min_le_right r δ)
    set x : ℝ := a + ε
    have hxI : x ∈ I := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, show x - a = ε by simp [x], abs_of_pos hε_pos]
      exact hε_r)
    have hx_ball : (x : ℂ) ∈ Metric.ball (a : ℂ) δ := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show x - a = ε by simp [x], abs_of_pos hε_pos]
      exact hε_δ
    have hx_ne : (x : ℂ) ≠ (a : ℂ) := by
      intro heq
      have := Complex.ofReal_inj.mp heq
      linarith
    exact ⟨(x : ℂ), hδ_sub ⟨hx_ball, hx_ne⟩, hreal x hxI⟩
  have hϕ_ana : AnalyticOnNhd ℂ (ϕ : ℂ → ℂ) (Complex.verticalStripSet I) :=
    ϕ.differentiableOn.analyticOnNhd (Complex.isOpen_verticalStripSet hI_open)
  have hg_ana : AnalyticOnNhd ℂ g (Complex.verticalStripSet I) := by
    have hgd : Differentiable ℂ g :=
      (differentiable_const _).mul (((differentiable_id.pow 2).div_const 4).cexp)
    exact hgd.differentiableOn.analyticOnNhd (Complex.isOpen_verticalStripSet hI_open)
  have hconn : IsPreconnected (Complex.verticalStripSet I) :=
    Complex.isPreconnected_verticalStripSet hI_conv.isPreconnected
  have ha_mem : (a : ℂ) ∈ Complex.verticalStripSet I := by simpa using ha
  exact hϕ_ana.eqOn_of_preconnected_of_frequently_eq hg_ana hconn ha_mem hfreq hs

end HarmonicAnalysis.SchwartzBruhat

namespace Complex.SchwartzBergmanSpace

/-- Intended-domain joint non-vacuity witness on the open right half-plane `I = (0, ∞)`:
`SchwartzBergmanSpace (Ioi 0)` is a nontrivial, nuclear, Montel, barrelled, reflexive Fréchet
space with nuclear Montel strong dual, and `mellinSchwartzBergmanCLE` evaluates `logGaussian`
explicitly and nonvanishingly at `s = 1`. -/
theorem mellinSchwartzBergman_logGaussian_nonvacuity :
    Nontrivial (SchwartzBergmanSpace (Set.Ioi (0 : ℝ))) ∧
      IsNuclearSpace ℂ (SchwartzBergmanSpace (Set.Ioi (0 : ℝ))) ∧
      MontelSpace ℂ (SchwartzBergmanSpace (Set.Ioi (0 : ℝ))) ∧
      BarrelledSpace ℂ (SchwartzBergmanSpace (Set.Ioi (0 : ℝ))) ∧
      IsNuclearSpace ℂ (StrongDual ℂ (SchwartzBergmanSpace (Set.Ioi (0 : ℝ)))) ∧
      MontelSpace ℂ (StrongDual ℂ (SchwartzBergmanSpace (Set.Ioi (0 : ℝ)))) ∧
      Nonempty (SchwartzBergmanSpace (Set.Ioi (0 : ℝ)) ≃L[ℂ]
        StrongDual ℂ (StrongDual ℂ (SchwartzBergmanSpace (Set.Ioi (0 : ℝ))))) ∧
      HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE (Set.Ioi 0) isOpen_Ioi
          (convex_Ioi 0) Set.nonempty_Ioi
          (HarmonicAnalysis.SchwartzBruhat.logGaussian (Set.Ioi 0)) 1 =
        (√Real.pi : ℂ) * Complex.exp ((1 : ℂ) / 4) ∧
      HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE (Set.Ioi 0) isOpen_Ioi
          (convex_Ioi 0) Set.nonempty_Ioi
          (HarmonicAnalysis.SchwartzBruhat.logGaussian (Set.Ioi 0)) ≠ 0 := by
  have h1 : (1 : ℂ) ∈ Complex.verticalStripSet (Set.Ioi (0 : ℝ)) := by simp
  have hval :
      HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE (Set.Ioi 0) isOpen_Ioi
          (convex_Ioi 0) Set.nonempty_Ioi
          (HarmonicAnalysis.SchwartzBruhat.logGaussian (Set.Ioi 0)) 1 =
        (√Real.pi : ℂ) * Complex.exp ((1 : ℂ) / 4) := by
    simpa only [one_pow] using
      HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE_logGaussian_apply
        isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi h1
  have hne :
      HarmonicAnalysis.SchwartzBruhat.mellinSchwartzBergmanCLE (Set.Ioi 0) isOpen_Ioi
          (convex_Ioi 0) Set.nonempty_Ioi
          (HarmonicAnalysis.SchwartzBruhat.logGaussian (Set.Ioi 0)) ≠ 0 := by
    intro h0
    have hpt := congrArg (fun ϕ : SchwartzBergmanSpace (Set.Ioi (0 : ℝ)) ↦ ϕ 1) h0
    rw [hval, zero_apply] at hpt
    have hpi : (√Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    exact (mul_ne_zero hpi (Complex.exp_ne_zero _)) hpt
  exact ⟨nontrivial Set.nonempty_Ioi,
    isNuclearSpace isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi,
    montelSpace isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi,
    barrelledSpace isOpen_Ioi,
    strongDual_isNuclearSpace isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi,
    strongDual_montelSpace isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi,
    ⟨doubleDualCLE isOpen_Ioi (convex_Ioi 0) Set.nonempty_Ioi⟩,
    hval, hne⟩

end Complex.SchwartzBergmanSpace
