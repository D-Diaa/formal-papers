/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.ProductFormula
public import PaperLib.Analysis.Fourier.DunklTransform.Schwartz
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Dunkl Translation on $L^2(\mu_k)$ and One-Dimensional Dunkl Convolution

Establishes the symmetry, adjoint relation `τ_x^* = τ_{-x}`, Fourier–Dunkl intertwining, and `L²`
contraction of the one-dimensional Dunkl translation operator `MeasureTheory.dunklTranslateLp`,
defines the one-dimensional Dunkl convolution `MeasureTheory.dunklConv1D`, and proves commutativity
on `L¹(μ_k) × L^∞(μ_k)` and `L²(μ_k) × L²(μ_k)`, the `L^\infty` bound, and the `L²(μ_k)`
convolution identity.

## Main declarations

* `MeasureTheory.dunklTranslateFun_neg_neg`, `MeasureTheory.star_dunklTranslateFun`,
  `MeasureTheory.aestronglyMeasurable_dunklTranslateFun`,
  `MeasureTheory.memLp_dunklTranslateFun`, `MeasureTheory.integrable_dunklTranslateFun`,
  `MeasureTheory.integral_dunklTranslateFun_mul`,
  `MeasureTheory.dunklIntegral1D_dunklTranslateFun`: symmetries, `L^p` preservation, duality
  adjoint identity, and `L¹` Fourier–Dunkl intertwining of `dunklTranslateFun`.
* `MeasureTheory.dunklTranslateLp`, `MeasureTheory.coeFn_dunklTranslateLp`,
  `MeasureTheory.dunklTranslateLp_zero`, `MeasureTheory.inner_dunklTranslateLp`,
  `MeasureTheory.dunklTranslateLp_adjoint`, `MeasureTheory.dunklTransform1D_dunklTranslateLp`,
  `MeasureTheory.norm_dunklTranslateLp_le`: bounded linear translation on
  `Lp ℂ 2 (dunklMeasure1D k)` with adjoint `τ_{-x}`, Fourier intertwining
  `ℱ_k(τ_x f)(ξ) = E_k(i ξ, x) (ℱ_k f)(ξ)`, and unit contraction `‖τ_x f‖ ≤ ‖f‖`.
* `MeasureTheory.dunklConv1D`, `MeasureTheory.dunklConv1D_def`,
  `MeasureTheory.dunklConv1D_neg_one_half`, `MeasureTheory.dunklConv1D_comm_of_integrable`,
  `MeasureTheory.norm_dunklConv1D_le_of_memLp_two`,
  `MeasureTheory.dunklConv1D_eq_integral_dunklTransform1D`,
  `MeasureTheory.dunklConv1D_comm_of_memLp_two`: 1D Dunkl convolution, commutativity,
  and `L²` convolution identity.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Symmetries, Adjoint Duality, and `L¹` Intertwining of `dunklTranslateFun` -/

private lemma ae_ne_zero_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) :
    ∀ᵐ x ∂(dunklMeasure1D k), x ≠ 0 := by
  simpa [ae_iff] using dunklMeasure1D_singleton_zero hk

private lemma integrable_abs_dunklTranslateKernel_left {k x w : ℝ} (hk : -1 / 2 < k)
    (hx : x ≠ 0) (hw : w ≠ 0) :
    Integrable (fun y ↦ |Real.dunklTranslateKernel k x y w|) (dunklMeasure1D k) := by
  rw [show (fun y : ℝ ↦ |Real.dunklTranslateKernel k x y w|) =
      fun y ↦ |Real.dunklTranslateKernel k x (-w) (-y)| from
      funext fun y ↦ by rw [show y = -(-y) by ring, Real.dunklTranslateKernel_neg_right, neg_neg]]
  exact (measurePreserving_neg_dunklMeasure1D k).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr
    (Real.integrable_abs_dunklTranslateKernel hk hx (neg_ne_zero.mpr hw))

/-- Joint reflection identity `(\tau_{-x} (f \circ R))(-y) = (\tau_x f)(y)`. -/
theorem dunklTranslateFun_neg_neg (k : ℝ) (f : ℝ → ℂ) (x y : ℝ) :
    dunklTranslateFun k (fun w ↦ f (-w)) (-x) (-y) = dunklTranslateFun k f x y := by
  rw [dunklTranslateFun_def, dunklTranslateFun_def]
  by_cases hk : k = -1 / 2
  · subst hk
    simp only [↓reduceIte]
    congr 1; ring
  · have hnx : (-x = 0) ↔ (x = 0) := neg_eq_zero
    have hny : (-y = 0) ↔ (y = 0) := neg_eq_zero
    by_cases hx : x = 0
    · subst hx
      simp only [hk, ↓reduceIte, neg_zero, neg_neg]
    · by_cases hy : y = 0
      · subst hy
        simp only [hk, hx, hnx.not.mpr hx, ↓reduceIte, neg_zero, neg_neg]
      · simp only [hk, hx, hy, hnx.not.mpr hx, hny.not.mpr hy, ↓reduceIte]
        rw [← integral_dunklMeasure1D_neg k
          (fun w ↦ f (-w) * (Real.dunklTranslateKernel k (-x) (-y) w : ℂ))]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp only
        rw [neg_neg, Real.dunklTranslateKernel_neg_neg]

/-- Complex conjugation commutes with `dunklTranslateFun`:
`star ((\tau_x f)(y)) = (\tau_x (star \circ f))(y)`. -/
theorem star_dunklTranslateFun (k : ℝ) (f : ℝ → ℂ) (x y : ℝ) :
    star (dunklTranslateFun k f x y) = dunklTranslateFun k (fun w ↦ star (f w)) x y := by
  rw [dunklTranslateFun_def, dunklTranslateFun_def]
  split_ifs with hk hx hy
  · rfl
  · rfl
  · rfl
  · rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal]

/-- Strong measurability of `dunklTranslateFun k f x` with respect to `dunklMeasure1D k`. -/
theorem aestronglyMeasurable_dunklTranslateFun {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (dunklMeasure1D k)) (x : ℝ) :
    AEStronglyMeasurable (dunklTranslateFun k f x) (dunklMeasure1D k) := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hmp :
        MeasurePreserving (x + ·) (dunklMeasure1D (-1 / 2)) (dunklMeasure1D (-1 / 2)) := by
      rw [dunklMeasure1D_neg_one_half]
      exact (measurePreserving_add_left (volume : Measure ℝ) x).smul_measure _
    rw [show dunklTranslateFun (-1 / 2) f x = f ∘ (x + ·) from
      funext (dunklTranslateFun_neg_one_half f x)]
    exact hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  · by_cases hx : x = 0
    · subst hx
      rwa [show dunklTranslateFun k f 0 = f from funext (dunklTranslateFun_zero_left k f)]
    · let μ := dunklMeasure1D k
      have : SigmaFinite μ := sigmaFinite_dunklMeasure1D hk
      let g := hf.mk f
      refine ⟨fun y ↦ ∫ w, g w * (Real.dunklTranslateKernel k x y w : ℂ) ∂μ,
        ((hf.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
          (Complex.continuous_ofReal.measurable.comp
            ((Real.measurable_dunklTranslateKernel k).comp
              (measurable_const.prodMk
                (measurable_fst.prodMk measurable_snd)))).stronglyMeasurable).integral_prod_right,
        ?_⟩
      filter_upwards [ae_ne_zero_dunklMeasure1D hk] with y hy
      rw [dunklTranslateFun_def, ite_eq_right hk_lt.ne', ite_eq_right hx, ite_eq_right hy]
      exact integral_congr_ae (hf.ae_eq_mk.mono fun w hw ↦ by dsimp only; rw [hw])

/-- Preservation of `MemLp · p (dunklMeasure1D k)` (`1 ≤ p`) under `dunklTranslateFun`. -/
theorem memLp_dunklTranslateFun {k : ℝ} (hk : -1 / 2 ≤ k) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f p (dunklMeasure1D k)) (x : ℝ) :
    MemLp (dunklTranslateFun k f x) p (dunklMeasure1D k) :=
  lt_of_le_of_lt (eLpNorm_dunklTranslateFun_le hk hp hf.aestronglyMeasurable x)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)

/-- Preservation of `Integrable · (dunklMeasure1D k)` under `dunklTranslateFun`. -/
theorem integrable_dunklTranslateFun {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → ℂ}
    (hf : Integrable f (dunklMeasure1D k)) (x : ℝ) :
    Integrable (dunklTranslateFun k f x) (dunklMeasure1D k) :=
  memLp_one_iff_integrable.mp (memLp_dunklTranslateFun hk le_rfl
    (memLp_one_iff_integrable.mpr hf) x)

/-- Adjoint duality identity
`∫ y, (\tau_x f)(y) g(y) d\mu_k(y) = ∫ u, f(u) (\tau_{-x} g)(u) d\mu_k(u)`
for Hölder-conjugate exponents `1 ≤ p, q ≤ ∞` (`1/p + 1/q = 1`). -/
theorem integral_dunklTranslateFun_mul {k : ℝ} (hk : -1 / 2 ≤ k)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {f g : ℝ → ℂ} (hf : MemLp f p (dunklMeasure1D k)) (hg : MemLp g q (dunklMeasure1D k))
    (x : ℝ) :
    ∫ y, dunklTranslateFun k f x y * g y ∂(dunklMeasure1D k) =
      ∫ u, f u * dunklTranslateFun k g (-x) u ∂(dunklMeasure1D k) := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [show dunklTranslateFun (-1 / 2) f x = fun y ↦ f (x + y) from
        funext (dunklTranslateFun_neg_one_half f x),
      show dunklTranslateFun (-1 / 2) g (-x) = fun u ↦ g (-x + u) from
        funext (dunklTranslateFun_neg_one_half g (-x)),
      dunklMeasure1D_neg_one_half, integral_smul_measure, integral_smul_measure]
    congr 1
    rw [← (integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ ↦ f (x + y) * g y) (-x))]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [add_neg_cancel_left]
  · by_cases hx : x = 0
    · subst hx
      rw [neg_zero,
        show dunklTranslateFun k f 0 = f from funext (dunklTranslateFun_zero_left k f),
        show dunklTranslateFun k g 0 = g from funext (dunklTranslateFun_zero_left k g)]
    · let μ := dunklMeasure1D k
      have : SigmaFinite μ := sigmaFinite_dunklMeasure1D hk
      let F : ℝ × ℝ → ℂ := fun p ↦ (f p.2 * (Real.dunklTranslateKernel k x p.1 p.2 : ℂ)) * g p.1
      have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
        ((hf.aestronglyMeasurable.comp_snd.mul (Complex.continuous_ofReal.measurable.comp
          ((Real.measurable_dunklTranslateKernel k).comp (measurable_const.prodMk
            (measurable_fst.prodMk measurable_snd)))).aestronglyMeasurable).mul
          hg.aestronglyMeasurable.comp_fst)
      let K : ℝ → ℝ → ℝ≥0∞ := fun y u ↦ ENNReal.ofReal |Real.dunklTranslateKernel k x y u|
      have hK_meas : Measurable (Function.uncurry K) := ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((Real.measurable_dunklTranslateKernel k).comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
      have hA : ∀ᵐ y ∂μ, ∫⁻ u, K y u ∂μ ≤ 4 := by
        filter_upwards [ae_ne_zero_dunklMeasure1D hk] with y hy
        rw [← ofReal_integral_eq_lintegral_ofReal
          (Real.integrable_abs_dunklTranslateKernel hk_lt hx hy)
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact (ENNReal.ofReal_le_ofReal
          (Real.integral_abs_dunklTranslateKernel_le hk_lt hx hy)).trans_eq (by norm_num)
      have hB : ∀ᵐ u ∂μ, ∫⁻ y, K y u ∂μ ≤ 4 := by
        filter_upwards [ae_ne_zero_dunklMeasure1D hk] with u hu
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_abs_dunklTranslateKernel_left hk_lt hx hu)
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact (ENNReal.ofReal_le_ofReal
          (Real.integral_abs_dunklTranslateKernel_left_le hk_lt hx hu)).trans_eq (by norm_num)
      have hschur := TauCeti.eLpNorm_lintegral_mul_le hK_meas.aemeasurable
        hf.aestronglyMeasurable.eNorm hpq.le hA hB
      have hfin : HasFiniteIntegral F (μ.prod μ) := by
        rw [hasFiniteIntegral_iff_eNorm]
        have heq_norm :
            (fun p : ℝ × ℝ ↦ ‖F p‖ₑ) = fun p ↦ ‖g p.1‖ₑ * (K p.1 p.2 * ‖f p.2‖ₑ) := by
          ext ⟨y, u⟩
          dsimp only [F, K]
          rw [eNorm_mul, eNorm_mul, ← ofReal_norm (Real.dunklTranslateKernel k x y u : ℂ),
            Complex.norm_real, Real.norm_eq_abs]
          ring
        have hmul_eq :
            (fun p : ℝ × ℝ ↦ ‖g p.1‖ₑ * (K p.1 p.2 * ‖f p.2‖ₑ)) =
              (fun p : ℝ × ℝ ↦ ‖g p.1‖ₑ) * ((Function.uncurry K) * fun p : ℝ × ℝ ↦ ‖f p.2‖ₑ) :=
          funext fun p ↦ rfl
        have hprod_eq :
            ∫⁻ p : ℝ × ℝ, ‖g p.1‖ₑ * (K p.1 p.2 * ‖f p.2‖ₑ) ∂(μ.prod μ) =
              ∫⁻ y, ‖g y‖ₑ * ∫⁻ u, K y u * ‖f u‖ₑ ∂μ ∂μ := by
          rw [hmul_eq, lintegral_prod _ (hg.aestronglyMeasurable.eNorm.comp_fst.mul
            (hK_meas.aemeasurable.mul hf.aestronglyMeasurable.eNorm.comp_snd))]
          refine lintegral_congr fun y ↦ ?_
          simp only [Pi.mul_apply, Function.uncurry_apply_pair]
          exact lintegral_const_mul'' _
            ((hK_meas.comp measurable_prodMk_left).aemeasurable.mul hf.aestronglyMeasurable.eNorm)
        rw [heq_norm, hprod_eq]
        have hT_meas : AEMeasurable (fun x ↦ ∫⁻ y, K x y * ‖f y‖ₑ ∂μ) μ :=
          (hK_meas.aemeasurable.mul hf.aestronglyMeasurable.eNorm.comp_snd).lintegral_prod_right'
        have hT_mLp := TauCeti.memLp_lintegral_mul hK_meas.aemeasurable hf.eNorm hpq.le hA hB
        let G : ℝ → ℂ := fun y ↦ ((∫⁻ u, K y u * ‖f u‖ₑ ∂μ).toReal : ℂ)
        have hG_meas : AEStronglyMeasurable G μ :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            hT_meas.ennreal_toReal.aestronglyMeasurable
        have hG_mLp : MemLp G p μ := by
          refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae hG_meas (ae_of_all _ fun y ↦ ?_)) hT_mLp
          dsimp only [G]
          rw [← ofReal_norm ((∫⁻ u, K y u * ‖f u‖ₑ ∂μ).toReal : ℂ), Complex.norm_real,
            Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
        have hT_ae_lt : ∀ᵐ y ∂μ, (∫⁻ u, K y u * ‖f u‖ₑ ∂μ) < ⊤ := by
          by_cases hp_top : p = ⊤
          · subst hp_top
            rw [MemLp, eLpNorm_exponent_top] at hT_mLp
            · filter_upwards [ae_lt_of_essSup_lt hT_mLp] with y hy
              simpa using hy
            · exact hT_meas.aestronglyMeasurable
          · have h_pow :=
              (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hpq.ne_zero hp_top
                hT_meas.aestronglyMeasurable).mp hT_mLp
            filter_upwards [ae_lt_top' (hT_meas.pow_const p.toReal) h_pow.ne] with y hy
            have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hpq.ne_zero hp_top
            simpa [ENNReal.rpow_lt_top_iff_of_pos hp_pos] using hy
        have h_ae_eq : (fun y ↦ ‖g y‖ₑ * ‖G y‖ₑ) =ᵐ[μ]
            fun y ↦ ‖g y‖ₑ * ∫⁻ u, K y u * ‖f u‖ₑ ∂μ := by
          filter_upwards [hT_ae_lt] with y hy
          dsimp only [G]
          rw [← ofReal_norm ((∫⁻ u, K y u * ‖f u‖ₑ ∂μ).toReal : ℂ), Complex.norm_real,
            Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
        rw [← lintegral_congr_ae h_ae_eq]
        have hint_gG := (hg.integrable_mul hG_mLp).2
        rw [hasFiniteIntegral_iff_eNorm] at hint_gG
        refine lt_of_eq_of_lt (lintegral_congr fun y ↦ ?_) hint_gG
        dsimp only [Pi.mul_apply]
        rw [eNorm_mul]
      have hF_int : Integrable F (μ.prod μ) := ⟨hF_meas, hfin⟩
      calc ∫ y, dunklTranslateFun k f x y * g y ∂μ
          = ∫ y, ∫ u, F (y, u) ∂μ ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_ne_zero_dunklMeasure1D hk] with y hy
            rw [dunklTranslateFun_def, ite_eq_right hk_lt.ne', ite_eq_right hx, ite_eq_right hy,
              ← integral_mul_const]
        _ = ∫ u, ∫ y, F (y, u) ∂μ ∂μ := integral_integral_swap hF_int
        _ = ∫ u, f u * dunklTranslateFun k g (-x) u ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_ne_zero_dunklMeasure1D hk] with u hu
            rw [dunklTranslateFun_def, ite_eq_right hk_lt.ne',
              ite_eq_right (neg_ne_zero.mpr hx), ite_eq_right hu, ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only [F]
            rw [Real.dunklTranslateKernel_neg_left k x y u]
            ring

/-- Fourier–Dunkl intertwining `D_k(\tau_x f)(\xi) = E_k(i \xi, x) D_k f(\xi)` for `-1 / 2 ≤ k`,
`Integrable f (dunklMeasure1D k)`, and `x, \xi \in \mathbb{R}`. -/
theorem dunklIntegral1D_dunklTranslateFun {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → ℂ}
    (hf : Integrable f (dunklMeasure1D k)) (x ξ : ℝ) :
    dunklIntegral1D k (dunklTranslateFun k f x) ξ =
      Complex.dunklKernel1D k (Complex.I * ξ) x * dunklIntegral1D k f ξ := by
  let g : ℝ → ℂ := fun y ↦ Complex.dunklKernel1D k (-Complex.I * (ξ : ℂ)) y
  have hg_memLp : MemLp g ⊤ (dunklMeasure1D k) :=
    memLp_top_of_bound
      ((Complex.continuous_dunklKernel1D_right k (-Complex.I * (ξ : ℂ))).comp
        Complex.continuous_ofReal).aestronglyMeasurable
      1 (ae_of_all _ (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk ξ))
  have hadj := integral_dunklTranslateFun_mul hk ENNReal.HolderConjugate.one_top
    (memLp_one_iff_integrable.mpr hf) hg_memLp x
  rw [dunklIntegral1D_def, hadj, dunklIntegral1D_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [g]
  rw [dunklTranslateFun_dunklKernel1D hk (-Complex.I * (ξ : ℂ)) (-x) u, Complex.ofReal_neg,
    ← Complex.dunklKernel1D_neg, show -(-Complex.I * (ξ : ℂ)) = Complex.I * (ξ : ℂ) by ring]
  ring

/-! ### 2. Dunkl Translation on $L^2(\mu_k)$, Intertwining, and Contraction -/

private def dunklTranslateLpFun {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ)
    (f : Lp ℂ 2 (dunklMeasure1D k)) : Lp ℂ 2 (dunklMeasure1D k) :=
  (memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) x).toLp (dunklTranslateFun k f x)

/-- Bounded linear Dunkl translation operator `\tau_x` on `Lp ℂ 2 (dunklMeasure1D k)` for
`-1 / 2 ≤ k` and `x : ℝ`. -/
def dunklTranslateLp {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ) :
    Lp ℂ 2 (dunklMeasure1D k) →L[ℂ] Lp ℂ 2 (dunklMeasure1D k) :=
  LinearMap.mkContinuous
    { toFun := dunklTranslateLpFun hk x
      map_add' := fun f g ↦ by
        dsimp only [dunklTranslateLpFun]
        refine Lp.ext ?_
        have hfg_ae : (⇑(f + g) : ℝ → ℂ) =ᵐ[dunklMeasure1D k] ⇑f + ⇑g := Lp.coeFn_add f g
        rcases eq_or_lt_of_le hk with rfl | hk_lt
        · have hmp : MeasurePreserving (x + ·) (dunklMeasure1D (-1 / 2))
              (dunklMeasure1D (-1 / 2)) := by
            rw [dunklMeasure1D_neg_one_half]
            exact (measurePreserving_add_left (volume : Measure ℝ) x).smul_measure _
          filter_upwards [MemLp.coeFn_toLp (memLp_dunklTranslateFun le_rfl (by norm_num)
              (Lp.memLp (f + g)) x),
            MemLp.coeFn_toLp (memLp_dunklTranslateFun le_rfl (by norm_num) (Lp.memLp f) x),
            MemLp.coeFn_toLp (memLp_dunklTranslateFun le_rfl (by norm_num) (Lp.memLp g) x),
            hmp.quasiMeasurePreserving.ae hfg_ae,
            Lp.coeFn_add ((memLp_dunklTranslateFun le_rfl (by norm_num) (Lp.memLp f) x).toLp _)
              ((memLp_dunklTranslateFun le_rfl (by norm_num) (Lp.memLp g) x).toLp _)]
            with y h1 h2 h3 hfg hsum
          rw [h1, hsum, dunklTranslateFun_neg_one_half, hfg, Pi.add_apply,
            Pi.add_apply, h2, h3, dunklTranslateFun_neg_one_half, dunklTranslateFun_neg_one_half]
        · have hint_ae : ∀ h : Lp ℂ 2 (dunklMeasure1D k),
              ∀ᵐ y ∂(dunklMeasure1D k),
                Integrable (fun w ↦ h w * (Real.dunklTranslateKernel k x y w : ℂ))
                  (dunklMeasure1D k) := fun h ↦ by
            by_cases hx0 : x = 0
            · subst hx0
              refine ae_of_all _ fun y ↦ ?_
              simp only [Real.dunklTranslateKernel_zero_left, Complex.ofReal_zero, mul_zero]
              exact integrable_zero _ _ _
            · let μ := dunklMeasure1D k
              have : SigmaFinite μ := sigmaFinite_dunklMeasure1D hk
              have hK_meas : Measurable (fun p : ℝ × ℝ ↦
                  ENNReal.ofReal |Real.dunklTranslateKernel k x p.1 p.2|) :=
                ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
                  ((Real.measurable_dunklTranslateKernel k).comp (measurable_const.prodMk
                    (measurable_fst.prodMk measurable_snd))))
              have hsq_meas : AEMeasurable (fun p : ℝ × ℝ ↦
                  ‖h p.2‖ₑ ^ 2 * ENNReal.ofReal |Real.dunklTranslateKernel k x p.1 p.2|)
                  (μ.prod μ) :=
                ((Lp.aestronglyMeasurable h).eNorm.pow_const 2).comp_snd.mul hK_meas.aemeasurable
              have hsq_fin :
                  (∫⁻ y, ∫⁻ w,
                    ‖h w‖ₑ ^ 2 * ENNReal.ofReal |Real.dunklTranslateKernel k x y w| ∂μ ∂μ) <
                    ⊤ := by
                rw [← lintegral_prod _ hsq_meas, lintegral_prod_symm _ hsq_meas]
                have h2_fin : (∫⁻ w, ‖h w‖ₑ ^ 2 ∂μ) < ⊤ := by
                  have hm :=
                    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
                      (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
                  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hm
                have h_rhs :
                    (4 : ℝ≥0∞) * (∫⁻ w, ‖h w‖ₑ ^ 2 ∂μ) =
                      ∫⁻ w, (4 : ℝ≥0∞) * ‖h w‖ₑ ^ 2 ∂μ :=
                  (lintegral_const_mul'' (4 : ℝ≥0∞)
                    ((Lp.aestronglyMeasurable h).eNorm.pow_const 2)).symm
                refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_)
                  (h_rhs ▸ ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := (4 : ℝ≥0))) h2_fin)
                dsimp only
                have hKw_meas : Measurable
                    (fun x_1 : ℝ ↦ ENNReal.ofReal |Real.dunklTranslateKernel k x x_1 w|) :=
                  hK_meas.comp measurable_prodMk_right
                rw [lintegral_const_mul'' _ hKw_meas.aemeasurable, mul_comm]
                gcongr
                by_cases hw : w = 0
                · subst hw
                  simp [Real.dunklTranslateKernel_zero_right]
                · rw [← ofReal_integral_eq_lintegral_ofReal
                    (integrable_abs_dunklTranslateKernel_left hk_lt hx0 hw)
                    (ae_of_all _ fun _ ↦ abs_nonneg _)]
                  exact (ENNReal.ofReal_le_ofReal
                    (Real.integral_abs_dunklTranslateKernel_left_le hk_lt hx0 hw)).trans_eq
                      (by norm_num)
              have hsq_ae : ∀ᵐ y ∂μ,
                  (∫⁻ w, ‖h w‖ₑ ^ 2 * ENNReal.ofReal |Real.dunklTranslateKernel k x y w| ∂μ) <
                    ⊤ :=
                ae_lt_top' (hsq_meas.lintegral_prod_right') hsq_fin.ne
              filter_upwards [hsq_ae, ae_ne_zero_dunklMeasure1D hk] with y hy_sq hy0
              refine ⟨(Lp.aestronglyMeasurable h).mul
                (Complex.continuous_ofReal.measurable.comp
                  ((Real.measurable_dunklTranslateKernel k).comp (measurable_const.prodMk
                    (measurable_const.prodMk measurable_id)))).aestronglyMeasurable, ?_⟩
              rw [hasFiniteIntegral_iff_eNorm]
              have h1_fin :
                  (∫⁻ w, ENNReal.ofReal |Real.dunklTranslateKernel k x y w| ∂μ) < ⊤ := by
                rw [← ofReal_integral_eq_lintegral_ofReal
                  (Real.integrable_abs_dunklTranslateKernel hk_lt hx0 hy0)
                  (ae_of_all _ fun _ ↦ abs_nonneg _)]
                exact ENNReal.ofReal_lt_top
              calc (∫⁻ w, ‖h w * (Real.dunklTranslateKernel k x y w : ℂ)‖ₑ ∂μ)
                  ≤ ∫⁻ w, (‖h w‖ₑ ^ 2 * ENNReal.ofReal |Real.dunklTranslateKernel k x y w| +
                      ENNReal.ofReal |Real.dunklTranslateKernel k x y w|) ∂μ := by
                    refine lintegral_mono fun w ↦ ?_
                    rw [eNorm_mul, ← ofReal_norm (Real.dunklTranslateKernel k x y w : ℂ),
                      Complex.norm_real, Real.norm_eq_abs, ← add_one_mul]
                    gcongr
                    rcases le_or_gt ‖h w‖ₑ 1 with hle1 | hgt1
                    · exact hle1.trans le_add_self
                    · calc ‖h w‖ₑ = ‖h w‖ₑ * 1 := (mul_one _).symm
                        _ ≤ ‖h w‖ₑ * ‖h w‖ₑ := by gcongr
                        _ = ‖h w‖ₑ ^ 2 := (sq _).symm
                        _ ≤ ‖h w‖ₑ ^ 2 + 1 := self_le_add_right _ _
                _ = (∫⁻ w, ‖h w‖ₑ ^ 2 * ENNReal.ofReal |Real.dunklTranslateKernel k x y w| ∂μ) +
                      ∫⁻ w, ENNReal.ofReal |Real.dunklTranslateKernel k x y w| ∂μ :=
                    lintegral_add_right _ (hK_meas.comp measurable_prodMk_left)
                _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hy_sq, h1_fin⟩
          by_cases hx : x = 0
          · subst hx
            filter_upwards [MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num)
                (Lp.memLp (f + g)) 0),
              MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) 0),
              MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp g) 0),
              hfg_ae,
              Lp.coeFn_add ((memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) 0).toLp _)
                ((memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp g) 0).toLp _)]
              with y h1 h2 h3 hfg hsum
            rw [h1, hsum, dunklTranslateFun_zero_left, hfg, Pi.add_apply,
              Pi.add_apply, h2, h3, dunklTranslateFun_zero_left, dunklTranslateFun_zero_left]
          · filter_upwards [MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num)
                (Lp.memLp (f + g)) x),
              MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) x),
              MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp g) x),
              Lp.coeFn_add ((memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) x).toLp _)
                ((memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp g) x).toLp _),
              ae_ne_zero_dunklMeasure1D hk, hint_ae f, hint_ae g]
              with y h1 h2 h3 hsum hy hintf hintg
            rw [h1, hsum, dunklTranslateFun_def, ite_eq_right hk_lt.ne',
              ite_eq_right hx, ite_eq_right hy]
            have hcongr :
                (∫ w, (f + g : Lp ℂ 2 (dunklMeasure1D k)) w *
                  (Real.dunklTranslateKernel k x y w : ℂ) ∂(dunklMeasure1D k)) =
                ∫ w, (f w + g w) * (Real.dunklTranslateKernel k x y w : ℂ)
                  ∂(dunklMeasure1D k) :=
              integral_congr_ae (hfg_ae.mono fun w hw ↦ by dsimp only; rw [hw]; rfl)
            rw [hcongr]
            simp only [add_mul, integral_add hintf hintg, Pi.add_apply, h2, h3,
              dunklTranslateFun_def, ite_eq_right hk_lt.ne', ite_eq_right hx, ite_eq_right hy]
      map_smul' := fun c f ↦ by
        dsimp only [dunklTranslateLpFun]
        refine Lp.ext ?_
        have hcf_ae : (⇑(c • f) : ℝ → ℂ) =ᵐ[dunklMeasure1D k] c • ⇑f := Lp.coeFn_smul c f
        have hcf_trans : dunklTranslateFun k (⇑(c • f)) x =ᵐ[dunklMeasure1D k]
            dunklTranslateFun k (c • ⇑f) x := by
          rcases eq_or_lt_of_le hk with rfl | hk_lt
          · have hmp : MeasurePreserving (x + ·) (dunklMeasure1D (-1 / 2))
                (dunklMeasure1D (-1 / 2)) := by
              rw [dunklMeasure1D_neg_one_half]
              exact (measurePreserving_add_left (volume : Measure ℝ) x).smul_measure _
            filter_upwards [hmp.quasiMeasurePreserving.ae hcf_ae] with y hy
            rw [dunklTranslateFun_neg_one_half, dunklTranslateFun_neg_one_half]
            exact hy
          · by_cases hx : x = 0
            · subst hx
              filter_upwards [hcf_ae] with y hy
              rw [dunklTranslateFun_zero_left, dunklTranslateFun_zero_left]
              exact hy
            · filter_upwards [ae_ne_zero_dunklMeasure1D hk] with y hy
              rw [dunklTranslateFun_def, dunklTranslateFun_def, ite_eq_right hk_lt.ne',
                ite_eq_right hx, ite_eq_right hy, ite_eq_right hk_lt.ne', ite_eq_right hx,
                ite_eq_right hy]
              exact integral_congr_ae (hcf_ae.mono fun w hw ↦ by dsimp only; rw [hw])
        filter_upwards [MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num)
            (Lp.memLp (c • f)) x),
          MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) x),
          hcf_trans,
          Lp.coeFn_smul c ((memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) x).toLp _)]
          with y h1 h2 hcf hprod
        rw [h1, hcf, RingHom.id_apply, hprod]
        have hsmul : dunklTranslateFun k (c • ⇑f) x y = c • dunklTranslateFun k f x y := by
          rw [dunklTranslateFun_def, dunklTranslateFun_def]
          split_ifs with hk0 hx0 hy0
          · rfl
          · rfl
          · rfl
          · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
            exact integral_const_mul c _
        simp only [hsmul, Pi.smul_apply, smul_eq_mul, h2] }
    4
    (fun f ↦ by
      change ‖dunklTranslateLpFun hk x f‖ ≤ 4 * ‖f‖
      dsimp only [dunklTranslateLpFun]
      rw [Lp.norm_def, Lp.norm_def]
      have h1 := eLpNorm_congr_ae (p := 2) (MemLp.coeFn_toLp
        (memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) x))
      rw [h1]
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := (4 : ℝ≥0))) (Lp.memLp f)).ne
        (eLpNorm_dunklTranslateFun_le (p := 2) hk (by norm_num) (Lp.aestronglyMeasurable f) x)
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h2)

/-- Almost-everywhere representative of `dunklTranslateLp hk x f`. -/
theorem coeFn_dunklTranslateLp {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ)
    (f : Lp ℂ 2 (dunklMeasure1D k)) :
    (dunklTranslateLp hk x f : ℝ → ℂ) =ᵐ[dunklMeasure1D k] dunklTranslateFun k f x :=
  MemLp.coeFn_toLp (memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) x)

/-- Translation by `0` on `Lp ℂ 2 (dunklMeasure1D k)` is the identity operator. -/
@[simp]
theorem dunklTranslateLp_zero {k : ℝ} (hk : -1 / 2 ≤ k) :
    dunklTranslateLp hk 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (dunklMeasure1D k)) := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_dunklTranslateLp hk 0 f] with y hy
  rw [hy, dunklTranslateFun_zero_left, ContinuousLinearMap.id_apply]

/-- Inner-product adjoint relation `⟪\tau_x f, g⟫_ℂ = ⟪f, \tau_{-x} g⟫_ℂ` on `Lp ℂ 2`. -/
theorem inner_dunklTranslateLp {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ)
    (f g : Lp ℂ 2 (dunklMeasure1D k)) :
    ⟪dunklTranslateLp hk x f, g⟫_ℂ = ⟪f, dunklTranslateLp hk (-x) g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun y : ℝ ↦ inner ℂ (dunklTranslateLp hk x f y) (g y)) =ᵐ[dunklMeasure1D k]
      fun y ↦ dunklTranslateFun k (fun w ↦ star (f w)) x y * g y := by
    filter_upwards [coeFn_dunklTranslateLp hk x f] with y hy
    rw [hy, RCLike.inner_apply, ← Complex.star_def, ← star_dunklTranslateFun, Complex.star_def,
      mul_comm]
  have h2 : (fun u : ℝ ↦ inner ℂ (f u) (dunklTranslateLp hk (-x) g u)) =ᵐ[dunklMeasure1D k]
      fun u ↦ star (f u) * dunklTranslateFun k g (-x) u := by
    filter_upwards [coeFn_dunklTranslateLp hk (-x) g] with u hu
    rw [hu, RCLike.inner_apply, ← Complex.star_def, mul_comm]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  have hf_star : MemLp (fun w : ℝ ↦ star (f w)) 2 (dunklMeasure1D k) := by
    rw [MemLp]
    refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable f).star
      (ae_of_all _ fun w ↦ ?_)) (Lp.memLp f)
    rw [← ofReal_norm, ← ofReal_norm, norm_star]
  have hpq2 : (2 : ℝ≥0∞).HolderConjugate 2 := ⟨ENNReal.inv_two_add_inv_two.trans inv_one.symm⟩
  exact integral_dunklTranslateFun_mul hk hpq2 hf_star (Lp.memLp g) x

/-- Hilbert-space adjoint `(dunklTranslateLp hk x).adjoint = dunklTranslateLp hk (-x)`. -/
@[simp]
theorem dunklTranslateLp_adjoint {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ) :
    (dunklTranslateLp hk x).adjoint = dunklTranslateLp hk (-x) := by
  refine sub_eq_zero.mp (ContinuousLinearMap.ext fun f ↦ ?_)
  have hdiff : ((dunklTranslateLp hk x).adjoint - dunklTranslateLp hk (-x)) f = 0 := by
    refine @inner_self_eq_zero ℂ _ _ _ _ |>.mp ?_
    rw [sub_apply, @inner_sub_left ℂ, ContinuousLinearMap.adjoint_inner_left,
      inner_dunklTranslateLp hk (-x), neg_neg, sub_self]
  exact hdiff

private lemma memLp_dunklPhaseMult {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ)
    (g : Lp ℂ 2 (dunklMeasure1D k)) :
    MemLp (fun ξ : ℝ ↦ Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ * g ξ)
      2 (dunklMeasure1D k) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ * g ξ)
      (dunklMeasure1D k) :=
    ((Complex.continuous_dunklKernel1D_right k (Complex.I * (x : ℂ))).comp
      Complex.continuous_ofReal).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae hmeas (ae_of_all _ fun ξ ↦ ?_)) (Lp.memLp g)
  rw [eNorm_mul]
  have hle : ‖Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Complex.norm_dunklKernel1D_neg_I_mul_le_one hk (-x) ξ
    have harg : -Complex.I * ((-x : ℝ) : ℂ) = Complex.I * (x : ℂ) := by push_cast; ring
    rwa [harg] at h
  exact mul_le_of_le_one_left' hle

private def dunklPhaseMultLp {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ) :
    Lp ℂ 2 (dunklMeasure1D k) →L[ℂ] Lp ℂ 2 (dunklMeasure1D k) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_dunklPhaseMult hk x g).toLp
        (fun ξ ↦ Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ * g ξ)
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_dunklPhaseMult hk x (g₁ + g₂)),
          MemLp.coeFn_toLp (memLp_dunklPhaseMult hk x g₁),
          MemLp.coeFn_toLp (memLp_dunklPhaseMult hk x g₂),
          Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add ((memLp_dunklPhaseMult hk x g₁).toLp _)
            ((memLp_dunklPhaseMult hk x g₂).toLp _)] with ξ h1 h2 h3 hg hsum
        rw [h1, hg, hsum, Pi.add_apply, Pi.add_apply, mul_add, h2, h3]
      map_smul' := fun c g ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_dunklPhaseMult hk x (c • g)),
          MemLp.coeFn_toLp (memLp_dunklPhaseMult hk x g),
          Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((memLp_dunklPhaseMult hk x g).toLp _)] with ξ h1 h2 hg hprod
        rw [h1, hg, RingHom.id_apply, hprod]
        simp only [Pi.smul_apply, smul_eq_mul, h2]
        ring }
    1
    (fun g ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_dunklPhaseMult hk x g))]
      have hmeas : AEStronglyMeasurable
          (fun ξ : ℝ ↦ Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ * g ξ)
          (dunklMeasure1D k) :=
        ((Complex.continuous_dunklKernel1D_right k (Complex.I * (x : ℂ))).comp
          Complex.continuous_ofReal).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
      refine eLpNorm_mono_eNorm_ae hmeas (ae_of_all _ fun ξ ↦ ?_)
      rw [eNorm_mul]
      have hle : ‖Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := Complex.norm_dunklKernel1D_neg_I_mul_le_one hk (-x) ξ
        have harg : -Complex.I * ((-x : ℝ) : ℂ) = Complex.I * (x : ℂ) := by push_cast; ring
        rwa [harg] at h
      exact mul_le_of_le_one_left' hle)

private lemma coeFn_dunklPhaseMultLp {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ)
    (g : Lp ℂ 2 (dunklMeasure1D k)) :
    (dunklPhaseMultLp hk x g : ℝ → ℂ) =ᵐ[dunklMeasure1D k]
      fun ξ ↦ Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ * g ξ := by
  unfold dunklPhaseMultLp
  exact MemLp.coeFn_toLp (memLp_dunklPhaseMult hk x g)

private lemma dunklMeasure1D_Icc_lt_top {k : ℝ} (hk : -1 / 2 ≤ k) (n : ℕ) :
    dunklMeasure1D k (Set.Icc (-(n : ℝ)) (n : ℝ)) < ⊤ := by
  obtain ⟨⟨N, hN_int⟩⟩ := hasTemperateGrowth_dunklMeasure1D hk
  have hbd : ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      (1 : ℝ) ≤ (1 + (n : ℝ)) ^ N * (1 + ‖x‖) ^ (-(N : ℝ)) := by
    intro x hx
    have hx_le : ‖x‖ ≤ (n : ℝ) := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hx.1, hx.2⟩
    have h1x_pos : 0 < 1 + ‖x‖ := by positivity
    have hpow_le : (1 + ‖x‖) ^ N ≤ (1 + (n : ℝ)) ^ N := by gcongr
    have hinv : (1 + ‖x‖) ^ (N : ℝ) * (1 + ‖x‖) ^ (-(N : ℝ)) = 1 := by
      rw [← Real.rpow_add h1x_pos, add_neg_cancel, Real.rpow_zero]
    rw [Real.rpow_natCast] at hinv
    calc (1 : ℝ) = (1 + ‖x‖) ^ N * (1 + ‖x‖) ^ (-(N : ℝ)) := hinv.symm
      _ ≤ (1 + (n : ℝ)) ^ N * (1 + ‖x‖) ^ (-(N : ℝ)) := by gcongr
  have hint_ind : Integrable ((Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
      (dunklMeasure1D k) := by
    refine (hN_int.const_mul ((1 + (n : ℝ)) ^ N)).mono'
      (aestronglyMeasurable_const.indicator measurableSet_Icc) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg zero_le_one]
      exact hbd x hx
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  simpa [integrable_indicator_iff measurableSet_Icc] using hint_ind

private lemma dunklKernel1D_I_mul_swap (k : ℝ) (x ξ : ℝ) :
    Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ =
      Complex.dunklKernel1D k (Complex.I * (ξ : ℂ)) x := by
  have h1 : Complex.dunklKernel1D k (Complex.I * (x : ℂ)) ξ =
      Complex.dunklKernel1D k Complex.I ((x : ℂ) * (ξ : ℂ)) := by
    rw [mul_comm Complex.I (x : ℂ)]
    exact Complex.dunklKernel1D_scale k (x : ℂ) Complex.I (ξ : ℂ)
  have h2 : Complex.dunklKernel1D k (Complex.I * (ξ : ℂ)) x =
      Complex.dunklKernel1D k Complex.I ((ξ : ℂ) * (x : ℂ)) := by
    rw [mul_comm Complex.I (ξ : ℂ)]
    exact Complex.dunklKernel1D_scale k (ξ : ℂ) Complex.I (x : ℂ)
  rw [h1, h2, mul_comm (x : ℂ) (ξ : ℂ)]

/-- Fourier–Dunkl intertwining on `Lp ℂ 2 (dunklMeasure1D k)`:
`dunklTransform1D k hk (dunklTranslateLp hk x f) =ᵐ[dunklMeasure1D k]
  fun ξ ↦ Complex.dunklKernel1D k (Complex.I * ξ) x * dunklTransform1D k hk f ξ`. -/
theorem dunklTransform1D_dunklTranslateLp {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ)
    (f : Lp ℂ 2 (dunklMeasure1D k)) :
    dunklTransform1D k hk (dunklTranslateLp hk x f) =ᵐ[dunklMeasure1D k]
      fun ξ ↦ Complex.dunklKernel1D k (Complex.I * ξ) x * dunklTransform1D k hk f ξ := by
  have hint_case : ∀ g : Lp ℂ 2 (dunklMeasure1D k),
      Integrable (g : ℝ → ℂ) (dunklMeasure1D k) →
      dunklTransform1D k hk (dunklTranslateLp hk x g) =
        dunklPhaseMultLp hk x (dunklTransform1D k hk g) := by
    intro g hg1
    refine Lp.ext ?_
    have htg1 : Integrable (dunklTranslateLp hk x g : ℝ → ℂ) (dunklMeasure1D k) :=
      (integrable_dunklTranslateFun hk hg1 x).congr (coeFn_dunklTranslateLp hk x g).symm
    filter_upwards
      [PaperLib.MeasureTheory.dunklTransform1D_eq_integral hk (dunklTranslateLp hk x g) htg1,
        coeFn_dunklPhaseMultLp hk x (dunklTransform1D k hk g),
        PaperLib.MeasureTheory.dunklTransform1D_eq_integral hk g hg1] with ξ h1 h2 h3
    have hcongr : dunklIntegral1D k (dunklTranslateLp hk x g : ℝ → ℂ) ξ =
        dunklIntegral1D k (dunklTranslateFun k g x) ξ := by
      rw [dunklIntegral1D_def, dunklIntegral1D_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_dunklTranslateLp hk x g] with u hu
      rw [hu]
    rw [h1, h2, h3, hcongr, dunklIntegral1D_dunklTranslateFun hk hg1 x ξ,
      dunklKernel1D_I_mul_swap]
  let seq_fun : ℕ → ℝ → ℂ := fun n ↦ (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (f : ℝ → ℂ)
  have hseq_mem (n : ℕ) : MemLp (seq_fun n) 2 (dunklMeasure1D k) :=
    (Lp.memLp f).indicator measurableSet_Icc.nullMeasurableSet
  let seq : ℕ → Lp ℂ 2 (dunklMeasure1D k) := fun n ↦ (hseq_mem n).toLp (seq_fun n)
  have hseq_tendsto : Tendsto seq atTop (𝓝 f) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' seq f).mpr ?_
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
      (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable _)
      (Lp.memLp f) (C := 1) (Eventually.of_forall fun n ↦ ?_) ?_
    · filter_upwards [(hseq_mem n).coeFn_toLp] with y hy
      rw [hy, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [seq_fun]
      by_cases hy_mem : y ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
      · rw [Set.indicator_of_mem hy_mem, sub_self, norm_zero]
        exact norm_nonneg _
      · rw [Set.indicator_of_notMem hy_mem, zero_sub, norm_neg]
    · filter_upwards [ae_all_iff.mpr fun n ↦ (hseq_mem n).coeFn_toLp] with y hy
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |y|) fun n hn ↦ ?_
      have hle : |y| ≤ (n : ℝ) := (Nat.le_ceil |y|).trans (Nat.cast_le.mpr hn)
      rw [hy n]
      exact Set.indicator_of_mem (mem_Icc.mpr (abs_le.mp hle)) _
  have hseq_eq : ∀ n : ℕ,
      dunklTransform1D k hk (dunklTranslateLp hk x (seq n)) =
        dunklPhaseMultLp hk x (dunklTransform1D k hk (seq n)) := fun n ↦ by
    refine hint_case (seq n) ?_
    have h1_mLp : MemLp ((Set.Icc (-(n : ℝ)) (n : ℝ)).indicator fun _ : ℝ ↦ (1 : ℂ))
        2 (dunklMeasure1D k) :=
      memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet
        (1 : ℂ) (Or.inr (dunklMeasure1D_Icc_lt_top hk n).ne)
    have hint_ind : Integrable (seq_fun n) (dunklMeasure1D k) := by
      refine ((Lp.memLp f).integrable_mul h1_mLp).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [seq_fun, Pi.mul_apply]
      by_cases hy : y ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
      · simp [hy]
      · simp [hy]
    exact hint_ind.congr (hseq_mem n).coeFn_toLp.symm
  have hlim : dunklTransform1D k hk (dunklTranslateLp hk x f) =
      dunklPhaseMultLp hk x (dunklTransform1D k hk f) := by
    have hc1 : Tendsto (fun n ↦ dunklTransform1D k hk (dunklTranslateLp hk x (seq n)))
        atTop (𝓝 (dunklTransform1D k hk (dunklTranslateLp hk x f))) :=
      ((dunklTransform1D k hk).continuous.comp
        (dunklTranslateLp hk x).continuous).continuousAt.tendsto.comp hseq_tendsto
    have hc2 : Tendsto (fun n ↦ dunklPhaseMultLp hk x (dunklTransform1D k hk (seq n)))
        atTop (𝓝 (dunklPhaseMultLp hk x (dunklTransform1D k hk f))) :=
      ((dunklPhaseMultLp hk x).continuous.comp
        (dunklTransform1D k hk).continuous).continuousAt.tendsto.comp hseq_tendsto
    simp_rw [hseq_eq] at hc1
    exact tendsto_nhds_unique hc1 hc2
  filter_upwards [Lp.ext_iff.mp hlim,
    coeFn_dunklPhaseMultLp hk x (dunklTransform1D k hk f)] with ξ h1 h2
  rw [h1, h2, dunklKernel1D_I_mul_swap]

/-- `L²(μ_k)` contraction `‖\tau_x f‖_{L²(μ_k)} ≤ ‖f‖_{L²(μ_k)}` for all `-1 / 2 ≤ k` and
`x : ℝ`. -/
theorem norm_dunklTranslateLp_le {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ)
    (f : Lp ℂ 2 (dunklMeasure1D k)) :
    ‖dunklTranslateLp hk x f‖ ≤ ‖f‖ := by
  rw [← norm_dunklTransform1D hk (dunklTranslateLp hk x f),
    ← norm_dunklTransform1D hk f, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (dunklTransform1D_dunklTranslateLp hk x f)]
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ Complex.dunklKernel1D k (Complex.I * (ξ : ℂ)) x * dunklTransform1D k hk f ξ)
      (dunklMeasure1D k) :=
    ((Complex.continuous_dunklKernel1D_left k (x : ℂ)).comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  refine eLpNorm_mono_eNorm_ae hmeas (ae_of_all _ fun ξ ↦ ?_)
  rw [eNorm_mul]
  have hle : ‖Complex.dunklKernel1D k (Complex.I * (ξ : ℂ)) x‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Complex.norm_dunklKernel1D_neg_I_mul_le_one hk (-x) ξ
    have harg : -Complex.I * ((-x : ℝ) : ℂ) = Complex.I * (x : ℂ) := by push_cast; ring
    rw [harg] at h
    exact dunklKernel1D_I_mul_swap k ξ x ▸ h
  exact mul_le_of_le_one_left' hle

/-! ### 3. One-Dimensional Dunkl Convolution and $L^2(\mu_k)$ Convolution Identity -/

/-- One-dimensional Dunkl convolution `(f *_k g)(x) = ∫ y, (\tau_x f)(-y) g(y) d\mu_k(y)`
for `k ≥ -1 / 2` and `f, g : ℝ → ℂ`. -/
def dunklConv1D (k : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, dunklTranslateFun k f x (-y) * g y ∂(dunklMeasure1D k)

/-- Definitional unfolding of `MeasureTheory.dunklConv1D`. -/
theorem dunklConv1D_def (k : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    dunklConv1D k f g x = ∫ y, dunklTranslateFun k f x (-y) * g y ∂(dunklMeasure1D k) := by
  unfold dunklConv1D
  rfl

/-- Classical convolution specialization at `k = -1 / 2`. -/
theorem dunklConv1D_neg_one_half (f g : ℝ → ℂ) (x : ℝ) :
    dunklConv1D (-1 / 2) f g x =
      ((Real.sqrt (2 * π))⁻¹ : ℂ) * ∫ y, f (x - y) * g y := by
  rw [dunklConv1D_def, dunklMeasure1D_neg_one_half, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [dunklTranslateFun_neg_one_half, ← sub_eq_add_neg]

/-- Pointwise commutativity `dunklConv1D k f g x = dunklConv1D k g f x` when
`Integrable f (dunklMeasure1D k)` and `MemLp g ⊤ (dunklMeasure1D k)`. -/
theorem dunklConv1D_comm_of_integrable {k : ℝ} (hk : -1 / 2 ≤ k)
    {f g : ℝ → ℂ} (hf : Integrable f (dunklMeasure1D k)) (hg : MemLp g ⊤ (dunklMeasure1D k))
    (x : ℝ) :
    dunklConv1D k f g x = dunklConv1D k g f x := by
  rw [dunklConv1D_def, dunklConv1D_def]
  have h1 : (fun y : ℝ ↦ dunklTranslateFun k f x (-y) * g y) =
      fun y ↦ dunklTranslateFun k f (-y) x * g y :=
    funext fun y ↦ by rw [dunklTranslateFun_comm]
  have h2 : (fun u : ℝ ↦ dunklTranslateFun k g x (-u) * f u) =
      fun u ↦ f u * dunklTranslateFun k g (-u) x :=
    funext fun u ↦ by rw [dunklTranslateFun_comm, mul_comm]
  rw [h1, h2]
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [dunklMeasure1D_neg_one_half, integral_smul_measure, integral_smul_measure]
    congr 1
    have hsub : (fun y : ℝ ↦ dunklTranslateFun (-1 / 2) f (-y) x * g y) =
        fun y ↦ f (x - y) * g y :=
      funext fun y ↦ by rw [dunklTranslateFun_neg_one_half, neg_add_eq_sub]
    have hsub2 : (fun u : ℝ ↦ f u * dunklTranslateFun (-1 / 2) g (-u) x) =
        fun u ↦ f u * g (x - u) :=
      funext fun u ↦ by rw [dunklTranslateFun_neg_one_half, neg_add_eq_sub]
    rw [hsub, hsub2]
    have hrefl := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u ↦ f u * g (x - u))
    rw [← hrefl, ← (integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ f (-u) * g (x - -u)) (-x))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    congr 1 <;> congr 1 <;> ring
  · by_cases hx : x = 0
    · subst hx
      simp only [dunklTranslateFun_zero_right]
      rw [← integral_dunklMeasure1D_neg k (fun u ↦ f u * g (-u))]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [neg_neg, mul_comm]
    · let μ := dunklMeasure1D k
      have : SigmaFinite μ := sigmaFinite_dunklMeasure1D hk
      let F : ℝ × ℝ → ℂ := fun p ↦ (f p.2 * (Real.dunklTranslateKernel k x (-p.1) p.2 : ℂ)) * g p.1
      have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
        ((hf.aestronglyMeasurable.comp_snd.mul (Complex.continuous_ofReal.measurable.comp
          ((Real.measurable_dunklTranslateKernel k).comp (measurable_const.prodMk
            (measurable_fst.neg.prodMk measurable_snd)))).aestronglyMeasurable).mul
          hg.aestronglyMeasurable.comp_fst)
      let C : ℝ := (eLpNormEssSup g μ).toReal
      have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
      have hC_g : ∀ᵐ y ∂μ, ‖g y‖ ≤ C := by
        have hg_meas : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
        rw [MemLp, eLpNorm_exponent_top] at hg
        · filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with y hy
          rw [← ofReal_norm] at hy
          exact (ENNReal.toReal_mono hg.ne hy).trans_eq' (ENNReal.toReal_ofReal (norm_nonneg _))
        · exact hg_meas
      have hF_int : Integrable F (μ.prod μ) := by
        rw [integrable_prod_iff' hF_meas]
        have h_inner_u : ∀ u : ℝ, u ≠ 0 →
            Integrable (fun y ↦ F (y, u)) μ ∧
              ∫ y, ‖F (y, u)‖ ∂μ ≤ 4 * C * ‖f u‖ := fun u hu ↦ by
          have hker_int :
              Integrable (fun y ↦ |Real.dunklTranslateKernel k x (-y) u|) μ :=
            (measurePreserving_neg_dunklMeasure1D k).integrable_comp_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding
              (g := fun y ↦ |Real.dunklTranslateKernel k x y u|) |>.mpr
              (integrable_abs_dunklTranslateKernel_left hk_lt hx hu)
          have hdom : Integrable
              (fun y ↦ (‖f u‖ * C) * |Real.dunklTranslateKernel k x (-y) u|) μ :=
            hker_int.const_mul (‖f u‖ * C)
          have hFy_meas : AEStronglyMeasurable (fun y ↦ F (y, u)) μ :=
            ((aestronglyMeasurable_const (b := f u)).mul
              (Complex.continuous_ofReal.measurable.comp
                ((Real.measurable_dunklTranslateKernel k).comp
                  (measurable_const.prodMk
                    (measurable_id.neg.prodMk measurable_const)))).aestronglyMeasurable).mul
              hg.aestronglyMeasurable
          have hFy_int : Integrable (fun y ↦ F (y, u)) μ := by
            refine hdom.mono' hFy_meas ?_
            filter_upwards [hC_g] with y hy
            dsimp only [F]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖f u‖ * |Real.dunklTranslateKernel k x (-y) u| * ‖g y‖
                ≤ ‖f u‖ * |Real.dunklTranslateKernel k x (-y) u| * C := by gcongr
              _ = ‖f u‖ * C * |Real.dunklTranslateKernel k x (-y) u| := by ring
          have hle1 : ∫ y, ‖F (y, u)‖ ∂μ ≤
              ∫ y, (‖f u‖ * C) * |Real.dunklTranslateKernel k x (-y) u| ∂μ := by
            refine integral_mono_ae hFy_int.norm hdom ?_
            filter_upwards [hC_g] with y hy
            dsimp only [F]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖f u‖ * |Real.dunklTranslateKernel k x (-y) u| * ‖g y‖
                ≤ ‖f u‖ * |Real.dunklTranslateKernel k x (-y) u| * C := by gcongr
              _ = ‖f u‖ * C * |Real.dunklTranslateKernel k x (-y) u| := by ring
          have hker_le : ∫ y, |Real.dunklTranslateKernel k x (-y) u| ∂μ ≤ 4 := by
            rw [← integral_dunklMeasure1D_neg k
              (fun y ↦ |Real.dunklTranslateKernel k x (-y) u|)]
            have hneg_fn : (fun y : ℝ ↦ |Real.dunklTranslateKernel k x (-(-y)) u|) =
                fun y ↦ |Real.dunklTranslateKernel k x y u| :=
              funext fun y ↦ by rw [neg_neg]
            rw [hneg_fn]
            exact Real.integral_abs_dunklTranslateKernel_left_le hk_lt hx hu
          refine ⟨hFy_int, hle1.trans ?_⟩
          rw [integral_const_mul]
          calc (‖f u‖ * C) * ∫ y, |Real.dunklTranslateKernel k x (-y) u| ∂μ
              ≤ (‖f u‖ * C) * 4 := by gcongr
            _ = 4 * C * ‖f u‖ := by ring
        refine ⟨?_, ?_⟩
        · filter_upwards [ae_ne_zero_dunklMeasure1D hk] with u hu
          exact (h_inner_u u hu).1
        · refine (hf.norm.const_mul (4 * C)).mono'
            hF_meas.prod_swap.norm.integral_prod_right' ?_
          filter_upwards [ae_ne_zero_dunklMeasure1D hk] with u hu
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact (h_inner_u u hu).2
      calc ∫ y, dunklTranslateFun k f (-y) x * g y ∂μ
          = ∫ y, ∫ u, F (y, u) ∂μ ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_ne_zero_dunklMeasure1D hk] with y hy
            rw [dunklTranslateFun_def, ite_eq_right hk_lt.ne',
              ite_eq_right (neg_ne_zero.mpr hy), ite_eq_right hx, ← integral_mul_const]
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only [F]
            rw [Real.dunklTranslateKernel_comm k (-y) x u]
        _ = ∫ u, ∫ y, F (y, u) ∂μ ∂μ := integral_integral_swap hF_int
        _ = ∫ u, f u * dunklTranslateFun k g (-u) x ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_ne_zero_dunklMeasure1D hk] with u hu
            rw [dunklTranslateFun_def, ite_eq_right hk_lt.ne',
              ite_eq_right (neg_ne_zero.mpr hu), ite_eq_right hx, ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only [F]
            rw [Real.dunklTranslateKernel_comm k (-u) x y,
              Real.dunklTranslateKernel_neg_right k x y u]
            ring

/-- Pointwise $L^\infty$ bound `‖(f *_k g)(x)‖ ≤ ‖f‖_{L²(μ_k)} ‖g‖_{L²(μ_k)}` for
`f, g : Lp ℂ 2 (dunklMeasure1D k)`. -/
theorem norm_dunklConv1D_le_of_memLp_two {k : ℝ} (hk : -1 / 2 ≤ k)
    (f g : Lp ℂ 2 (dunklMeasure1D k)) (x : ℝ) :
    ‖dunklConv1D k f g x‖ ≤ ‖f‖ * ‖g‖ := by
  have hf_trans := memLp_dunklTranslateFun hk (by norm_num) (Lp.memLp f) x
  have hf_neg : MemLp (fun y : ℝ ↦ dunklTranslateFun k f x (-y)) 2 (dunklMeasure1D k) := by
    rw [MemLp]
    change eLpNorm (dunklTranslateFun k f x ∘ Neg.neg) 2 (dunklMeasure1D k) < ⊤
    rw [eLpNorm_comp_measurePreserving hf_trans.aestronglyMeasurable
      (measurePreserving_neg_dunklMeasure1D k)]
    exact hf_trans
  let u_lp : Lp ℂ 2 (dunklMeasure1D k) := hf_neg.toLp (fun y : ℝ ↦ dunklTranslateFun k f x (-y))
  have hu_norm : ‖u_lp‖ ≤ ‖f‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hf_neg)]
    change (eLpNorm (dunklTranslateFun k f x ∘ Neg.neg) 2 (dunklMeasure1D k)).toReal ≤ ‖f‖
    rw [eLpNorm_comp_measurePreserving hf_trans.aestronglyMeasurable
      (measurePreserving_neg_dunklMeasure1D k),
      ← eLpNorm_congr_ae (coeFn_dunklTranslateLp hk x f), ← Lp.norm_def]
    exact norm_dunklTranslateLp_le hk x f
  have hconv_eq : dunklConv1D k f g x =
      ∫ y, (u_lp : ℝ → ℂ) y * g y ∂(dunklMeasure1D k) := by
    rw [dunklConv1D_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hf_neg] with y hy
    rw [hy]
  let u_abs : Lp ℝ 2 (dunklMeasure1D k) := (Lp.memLp u_lp).norm.toLp (fun y ↦ ‖(u_lp : ℝ → ℂ) y‖)
  let g_abs : Lp ℝ 2 (dunklMeasure1D k) := (Lp.memLp g).norm.toLp (fun y ↦ ‖(g : ℝ → ℂ) y‖)
  have hu_abs_norm : ‖u_abs‖ = ‖u_lp‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (Lp.memLp u_lp).norm),
      eLpNorm_norm _ (Lp.aestronglyMeasurable u_lp)]
  have hg_abs_norm : ‖g_abs‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (Lp.memLp g).norm),
      eLpNorm_norm _ (Lp.aestronglyMeasurable g)]
  calc ‖dunklConv1D k f g x‖
      ≤ ∫ y, ‖(u_lp : ℝ → ℂ) y‖ * ‖g y‖ ∂(dunklMeasure1D k) := by
        rw [hconv_eq]
        simpa only [norm_mul] using
          norm_integral_le_integral_norm (fun y ↦ (u_lp : ℝ → ℂ) y * g y)
    _ = ⟪u_abs, g_abs⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (Lp.memLp u_lp).norm,
          MemLp.coeFn_toLp (Lp.memLp g).norm] with y hy1 hy2
        rw [hy1, hy2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
    _ ≤ ‖u_abs‖ * ‖g_abs‖ := real_inner_le_norm _ _
    _ = ‖u_lp‖ * ‖g‖ := by rw [hu_abs_norm, hg_abs_norm]
    _ ≤ ‖f‖ * ‖g‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg g)

/-- **$L^2(\mu_k)$ convolution identity**: for `f, g : Lp ℂ 2 (dunklMeasure1D k)` and every
`x : ℝ`, `(f *_k g)(x) = ∫ ξ, (ℱ_k f)(ξ) (ℱ_k g)(ξ) E_k(i x, ξ) d\mu_k(ξ)`. -/
theorem dunklConv1D_eq_integral_dunklTransform1D {k : ℝ} (hk : -1 / 2 ≤ k)
    (f g : Lp ℂ 2 (dunklMeasure1D k)) (x : ℝ) :
    dunklConv1D k f g x =
      ∫ ξ, dunklTransform1D k hk f ξ * dunklTransform1D k hk g ξ *
        Complex.dunklKernel1D k (Complex.I * x) ξ ∂(dunklMeasure1D k) := by
  have hstar_tr : MemLp (fun y : ℝ ↦ star ((dunklTranslateLp hk x f : ℝ → ℂ) y))
      2 (dunklMeasure1D k) := by
    rw [MemLp]
    refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _).star
      (ae_of_all _ fun y ↦ ?_)) (Lp.memLp (dunklTranslateLp hk x f))
    rw [← ofReal_norm, ← ofReal_norm, norm_star]
  have hh_mem : MemLp (fun y : ℝ ↦ star ((dunklTranslateLp hk x f : ℝ → ℂ) (-y)))
      2 (dunklMeasure1D k) := by
    rw [MemLp]
    change eLpNorm ((fun y : ℝ ↦ star ((dunklTranslateLp hk x f : ℝ → ℂ) y)) ∘ Neg.neg)
      2 (dunklMeasure1D k) < ⊤
    rw [eLpNorm_comp_measurePreserving hstar_tr.aestronglyMeasurable
      (measurePreserving_neg_dunklMeasure1D k)]
    exact hstar_tr
  let h : Lp ℂ 2 (dunklMeasure1D k) :=
    hh_mem.toLp (fun y : ℝ ↦ star ((dunklTranslateLp hk x f : ℝ → ℂ) (-y)))
  have hinner : ⟪h, g⟫_ℂ = dunklConv1D k f g x := by
    rw [L2.inner_def, dunklConv1D_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hh_mem,
      (measurePreserving_neg_dunklMeasure1D k).quasiMeasurePreserving.ae
        (coeFn_dunklTranslateLp hk x f)] with y hy1 hy2
    rw [hy1, RCLike.inner_apply, ← Complex.star_def, hy2, star_star, mul_comm]
  have hFh : dunklTransform1D k hk h =ᵐ[dunklMeasure1D k]
      fun ξ ↦ star (dunklTransform1D k hk (dunklTranslateLp hk x f) ξ) := by
    have hparseval : ∀ u : Lp ℂ 2 (dunklMeasure1D k),
        ⟪dunklTransform1D k hk h, u⟫_ℂ =
          ∫ ξ, dunklTransform1D k hk (dunklTranslateLp hk x f) ξ * u ξ ∂(dunklMeasure1D k) := by
      intro u
      have hp1 := inner_dunklTransform1D hk h ((dunklTransform1D k hk).symm u)
      rw [(dunklTransform1D k hk).apply_symm_apply u] at hp1
      rw [hp1, L2.inner_def]
      have hconv : ∫ y, inner ℂ (h y) (((dunklTransform1D k hk).symm u) y) ∂(dunklMeasure1D k) =
          ∫ y, (dunklTranslateLp hk x f : ℝ → ℂ) y *
            ((dunklTransform1D k hk).symm u) (-y) ∂(dunklMeasure1D k) := by
        rw [← integral_dunklMeasure1D_neg k
          (fun y ↦ inner ℂ (h y) (((dunklTransform1D k hk).symm u) y))]
        refine integral_congr_ae ?_
        filter_upwards [(measurePreserving_neg_dunklMeasure1D k).quasiMeasurePreserving.ae
          (MemLp.coeFn_toLp hh_mem)] with y hy
        rw [hy, neg_neg, RCLike.inner_apply, ← Complex.star_def, star_star, mul_comm]
      rw [hconv]
      have hsymm_eq : ⇑((dunklTransform1D k hk).symm u) =ᵐ[dunklMeasure1D k]
          fun y ↦ (dunklTransform1D k hk u : ℝ → ℂ) (-y) := by
        rw [dunklTransform1D_symm_eq_reflect hk u]
        exact coeFn_lpReflect (dunklMeasure1D k) (dunklTransform1D k hk u)
      have hint_eq : ∫ y, (dunklTranslateLp hk x f : ℝ → ℂ) y *
            ((dunklTransform1D k hk).symm u) (-y) ∂(dunklMeasure1D k) =
          ∫ y, (dunklTranslateLp hk x f : ℝ → ℂ) y *
            (dunklTransform1D k hk u : ℝ → ℂ) y ∂(dunklMeasure1D k) := by
        refine integral_congr_ae ?_
        filter_upwards [(measurePreserving_neg_dunklMeasure1D k).quasiMeasurePreserving.ae
          hsymm_eq] with y hy
        rw [hy, neg_neg]
      rw [hint_eq,
        PaperLib.MeasureTheory.integral_dunklTransform1D_mul hk (dunklTranslateLp hk x f) u]
    have hstar_mLp : MemLp (fun ξ : ℝ ↦ star (dunklTransform1D k hk (dunklTranslateLp hk x f) ξ))
        2 (dunklMeasure1D k) := by
      rw [MemLp]
      refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _).star
        (ae_of_all _ fun ξ ↦ ?_)) (Lp.memLp (dunklTransform1D k hk (dunklTranslateLp hk x f)))
      rw [← ofReal_norm, ← ofReal_norm, norm_star]
    have heq_lp : dunklTransform1D k hk h =
        hstar_mLp.toLp (fun ξ ↦ star (dunklTransform1D k hk (dunklTranslateLp hk x f) ξ)) := by
      have hdiff : dunklTransform1D k hk h -
          hstar_mLp.toLp (fun ξ ↦ star (dunklTransform1D k hk (dunklTranslateLp hk x f) ξ)) =
            0 := by
        refine @inner_self_eq_zero ℂ _ _ _ _ |>.mp ?_
        rw [@inner_sub_left ℂ, hparseval, L2.inner_def]
        have hint_eq : ∫ ξ, inner ℂ (hstar_mLp.toLp
              (fun ξ ↦ star (dunklTransform1D k hk (dunklTranslateLp hk x f) ξ)) ξ)
              ((dunklTransform1D k hk h - hstar_mLp.toLp
                (fun ξ ↦ star (dunklTransform1D k hk (dunklTranslateLp hk x f) ξ))) ξ)
              ∂(dunklMeasure1D k) =
            ∫ ξ, dunklTransform1D k hk (dunklTranslateLp hk x f) ξ *
              ((dunklTransform1D k hk h - hstar_mLp.toLp
                (fun ξ ↦ star (dunklTransform1D k hk (dunklTranslateLp hk x f) ξ))) ξ)
              ∂(dunklMeasure1D k) := by
          refine integral_congr_ae ?_
          filter_upwards [hstar_mLp.coeFn_toLp] with ξ hξ
          rw [hξ, RCLike.inner_apply, ← Complex.star_def, star_star, mul_comm]
        rw [hint_eq, sub_self]
      exact sub_eq_zero.mp hdiff
    rw [heq_lp]
    exact hstar_mLp.coeFn_toLp
  rw [← hinner, ← inner_dunklTransform1D hk h g, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hFh, dunklTransform1D_dunklTranslateLp hk x f] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, ← Complex.star_def, star_star, dunklKernel1D_I_mul_swap]
  ring

/-- Pointwise commutativity `dunklConv1D k f g x = dunklConv1D k g f x` for
`f, g : Lp ℂ 2 (dunklMeasure1D k)`. -/
theorem dunklConv1D_comm_of_memLp_two {k : ℝ} (hk : -1 / 2 ≤ k)
    (f g : Lp ℂ 2 (dunklMeasure1D k)) (x : ℝ) :
    dunklConv1D k f g x = dunklConv1D k g f x := by
  rw [dunklConv1D_eq_integral_dunklTransform1D hk f g x,
    dunklConv1D_eq_integral_dunklTransform1D hk g f x]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  ring

end MeasureTheory
