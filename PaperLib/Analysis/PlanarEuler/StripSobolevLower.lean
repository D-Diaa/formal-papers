/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Supercritical Strip Sobolev and Gagliardo--Slobodeckij Lower Bounds

Reusable supercritical Sobolev--Slobodeckij ($s p > 1$) lower bounds for real-valued functions on
planar domains separating two level sets by an arbitrary threshold $m > 0$ along horizontal slices
of an axis-aligned strip rectangle $R = [a_1, a_2] \times [\delta_1, \delta_2] \subset \mathbb{C}$.

## Main declarations

* `PaperLib.Analysis.Sobolev.stripRect`, `stripRect_subset_ball`, `gagliardoSeminorm_mono_set`:
  planar strip rectangle geometry and domain monotonicity of `MeasureTheory.gagliardoSeminorm`.
* `osc_le_mul_gagliardoSeminorm_Icc`, `lintegral_horizontal_gagliardo_le`: 1D supercritical
  oscillation estimate on $[a, b]$ and 2D-to-1D horizontal slice Gagliardo inequality.
* `strip_gagliardoSeminorm_lower`, `holder_diffQuotient_lower`: 2D supercritical $W^{s,p}$
  ($s p > 1$) and Hölder ($p = \infty$) level-set separation lower bounds for threshold $m > 0$.
* `strip_W1p_grad_lower`, `strip_W1infty_grad_lower`, `strip_W21_grad_lower`,
  `stripW1AddSigmaPConst`, `strip_W1_add_sigma_p_lower`: integer-order and $W^{1+\sigma, p}$ bounds.
* `strip_Wkp_norm_lower`, `strip_W1p_norm_lower`: norm lower-bound bridges to `TauCeti.Wkp`/`W1p`.
* `ramp1D`, `ramp2D`, `integral_abs_deriv_ramp1D`: critical-borderline ($s p = 1$) sharpness.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ENNReal Real

namespace PaperLib.Analysis.Sobolev

/-! ### 1. Strip rectangle geometry -/

/-- Closed axis-aligned planar strip rectangle $[a_1, a_2] \times [b_1, b_2] \subset \mathbb{C}$. -/
@[expose] def stripRect (a₁ a₂ b₁ b₂ : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Icc a₁ a₂ ∧ z.im ∈ Icc b₁ b₂}

/-- Unfolding of `stripRect`. -/
theorem stripRect_def (a₁ a₂ b₁ b₂ : ℝ) :
    stripRect a₁ a₂ b₁ b₂ = {z : ℂ | z.re ∈ Icc a₁ a₂ ∧ z.im ∈ Icc b₁ b₂} := rfl

/-- Membership characterization for `stripRect`. -/
@[simp, grind =] theorem mem_stripRect_iff {a₁ a₂ b₁ b₂ : ℝ} {z : ℂ} :
    z ∈ stripRect a₁ a₂ b₁ b₂ ↔ z.re ∈ Icc a₁ a₂ ∧ z.im ∈ Icc b₁ b₂ := Iff.rfl

/-- Measurability of `stripRect`. -/
theorem measurableSet_stripRect (a₁ a₂ b₁ b₂ : ℝ) : MeasurableSet (stripRect a₁ a₂ b₁ b₂) :=
  (Complex.continuous_re.measurable measurableSet_Icc).inter
    (Complex.continuous_im.measurable measurableSet_Icc)

/-- Containment of $[a_1, a_2] \times [b_1, b_2]$ inside an open ball $B(c, r) \subset \mathbb{C}$
whenever the maximal corner coordinate offsets satisfy
$\max(|a_1 - c.\mathrm{re}|, |a_2 - c.\mathrm{re}|)^2 +
 \max(|b_1 - c.\mathrm{im}|, |b_2 - c.\mathrm{im}|)^2 < r^2$. -/
theorem stripRect_subset_ball {a₁ a₂ b₁ b₂ r : ℝ} {c : ℂ} (hr : 0 ≤ r)
    (h : max |a₁ - c.re| |a₂ - c.re| ^ 2 + max |b₁ - c.im| |b₂ - c.im| ^ 2 < r ^ 2) :
    stripRect a₁ a₂ b₁ b₂ ⊆ Metric.ball c r := fun z ⟨hre, him⟩ ↦ by
  have hsq : ∀ {x u v w : ℝ}, x ∈ Icc u v → (x - w) ^ 2 ≤ max |u - w| |v - w| ^ 2 :=
    fun {x u v w} hx ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [le_max_left |u - w| |v - w|, neg_abs_le (u - w), hx.1],
         by linarith [le_max_right |u - w| |v - w|, le_abs_self (v - w), hx.2]⟩) 2
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg hr, Complex.dist_eq,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; nlinarith [hsq hre (w := c.re), hsq him (w := c.im)]

/-! ### 2. Shared helpers and 1D supercritical Gagliardo--Slobodeckij bound -/

/-- Monotonicity of `gagliardoSeminorm` in the domain set. -/
theorem gagliardoSeminorm_mono_set {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) {s p : ℝ} (hp : 0 < p) {S T : Set E} (hST : S ⊆ T) (μ : Measure E) [SFinite μ]
    (u : E → ℝ) :
    gagliardoSeminorm d s p S μ u ≤ gagliardoSeminorm d s p T μ u := by
  rw [gagliardoSeminorm_apply, gagliardoSeminorm_apply]
  exact eLpNorm'_mono_measure _ (Measure.prod_mono (Measure.restrict_mono hST le_rfl)
    (Measure.restrict_mono hST le_rfl)) hp.le

private lemma gagliardoSeminorm_comp_equiv {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) [SFinite μ] (d : ℕ) (s p : ℝ) {S T : Set E}
    (e : E ≃ᵐ E) (hmp : MeasurePreserving e (μ.restrict S) (μ.restrict T))
    (hiso : ∀ x y : E, ‖e x - e y‖ = ‖x - y‖) (u : E → ℝ) :
    gagliardoSeminorm d s p S μ (fun x ↦ u (e x)) = gagliardoSeminorm d s p T μ u := by
  simp only [gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm]
  congr 1; rw [← (hmp.prod hmp).lintegral_comp_emb (e.prodCongr e).measurableEmbedding]
  exact lintegral_congr fun ⟨x, y⟩ ↦ by simp [gagliardoDiffQuotient_apply, hiso x y]

private lemma gagliardoSeminorm_comp_add_left {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] [SFinite μ]
    (d : ℕ) (s p : ℝ) (S : Set E) (c : E) (u : E → ℝ) :
    gagliardoSeminorm d s p S μ (fun x ↦ u (c + x)) =
      gagliardoSeminorm d s p ((c + ·) '' S) μ u := by
  let e : E ≃ᵐ E := MeasurableEquiv.addLeft c
  have h := (measurePreserving_add_left μ c).restrict_preimage_emb
    e.measurableEmbedding ((c + ·) '' S)
  rw [Set.preimage_image_eq S (add_right_injective c)] at h
  exact gagliardoSeminorm_comp_equiv μ d s p e h (fun _ _ ↦ by simp [e]) u

private lemma preimage_add_left_Icc (a b : ℝ) : (a + ·) ⁻¹' Icc a b = Icc 0 (b - a) := by
  ext x; simp only [mem_preimage, mem_Icc]; exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma image_add_left_Icc_zero (a b : ℝ) : (a + ·) '' Icc 0 (b - a) = Icc a b := by
  ext x; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
    fun hx ↦ ⟨x - a, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma image_add_left_stripRect_zero (a₁ a₂ δ₁ δ₂ : ℝ) :
    ((a₁ : ℂ) + ·) '' stripRect 0 (a₂ - a₁) δ₁ δ₂ = stripRect a₁ a₂ δ₁ δ₂ := by
  ext z; simp only [mem_image, mem_stripRect_iff, mem_Icc]
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨z - (a₁ : ℂ), ?_, by ring⟩⟩
  · subst hwz; simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      zero_add]; exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

private lemma gagliardoSeminorm_rpow_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (d : ℕ) {s p : ℝ} (hp : 0 < p) (S : Set E) (μ : Measure E) (u : E → ℝ) :
    (gagliardoSeminorm d s p S μ u) ^ p =
      ∫⁻ z, ‖gagliardoDiffQuotient d s p u z‖ₑ ^ p ∂((μ.restrict S).prod (μ.restrict S)) := by
  rw [gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma enorm_gagliardoDiffQuotient_rpow {E : Type*} [NormedAddCommGroup E]
    (d : ℕ) {s p : ℝ} (hp0 : 0 < p) (u : E → ℝ) (a b : E) :
    ‖gagliardoDiffQuotient d s p u (a, b)‖ₑ ^ p =
      ENNReal.ofReal |u a - u b| ^ p / ENNReal.ofReal (‖a - b‖ ^ ((d : ℝ) + s * p)) := by
  rw [gagliardoDiffQuotient_apply, Real.eNorm_eq_ofReal_abs, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  by_cases hab : a = b
  · subst hab; simp [ENNReal.zero_rpow_of_pos hp0]
  · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _),
      ENNReal.div_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hpos]; congr 3; field_simp [hp0.ne']

private lemma measurePreserving_subLeft (a : ℝ) :
    MeasurePreserving ((MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft a)) volume volume :=
  (measurePreserving_add_left volume a).comp (Measure.measurePreserving_neg volume)

private lemma continuous_mk_realProd : Continuous (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous

private lemma continuousOn_slice_re {F : Type*} [TopologicalSpace F] {g : ℂ → F} {U : Set ℂ}
    (hg : ContinuousOn g U) {a b β : ℝ} (hsub : ∀ x ∈ Icc a b, (⟨x, β⟩ : ℂ) ∈ U) :
    ContinuousOn (fun x : ℝ ↦ g ⟨x, β⟩) (Icc a b) :=
  hg.comp (continuous_mk_realProd.comp (continuous_id.prodMk continuous_const)).continuousOn hsub

private lemma measurePreserving_stripRect (a₁ a₂ δ₁ δ₂ : ℝ) :
    MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Icc a₁ a₂)).prod (volume.restrict (Icc δ₁ δ₂)))
      (volume.restrict (stripRect a₁ a₂ δ₁ δ₂)) := by
  have h1 : MeasurePreserving Complex.measurableEquivRealProd.symm (volume.prod volume) volume := by
    simpa [Measure.volume_eq_prod] using Complex.volume_preserving_equiv_real_prod.symm
  have hres := h1.restrict_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (stripRect a₁ a₂ δ₁ δ₂)
  rwa [show Complex.measurableEquivRealProd.symm ⁻¹' stripRect a₁ a₂ δ₁ δ₂ =
        Icc a₁ a₂ ×ˢ Icc δ₁ δ₂ by ext ⟨x, y⟩; simp [mem_stripRect_iff]; tauto,
    ← Measure.prod_restrict] at hres

private lemma volume_ne_top_of_subset_Icc {S : Set ℝ} {a b : ℝ} (hS : S ⊆ Icc a b) : volume S ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hS)

private lemma integrableOn_const_Icc {a b : ℝ} (c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (Icc a b) volume :=
  integrableOn_const (volume_ne_top_of_subset_Icc subset_rfl)

private lemma setIntegral_const_Icc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _ in Icc a b, c = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma toReal_le_of_ofReal_le_mul {x c : ℝ} {G : ℝ≥0∞} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hG : G ≠ ∞) (h : ENNReal.ofReal x ≤ ENNReal.ofReal c * G) : x ≤ c * G.toReal := by
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG) h
  rwa [ENNReal.toReal_ofReal hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at htr

private lemma ennreal_inv_mul_le_of_le_mul {c : ℝ} (hc : 0 < c) {a b : ℝ≥0∞}
    (h : a ≤ ENNReal.ofReal c * b) : (ENNReal.ofReal c)⁻¹ * a ≤ b := by
  have hmul := mul_le_mul_right h (ENNReal.ofReal c)⁻¹
  rwa [← mul_assoc (ENNReal.ofReal c)⁻¹,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_mul] at hmul

private lemma ennreal_rpow_inv_p_extract {a c p : ℝ} {S : Set ℝ} {B : ℝ≥0∞}
    (ha : 0 ≤ a) (hc : 0 < c) (hp0 : 0 < p) (hS_fin : volume S ≠ ∞)
    (h : ENNReal.ofReal a ^ p * volume S ≤ ENNReal.ofReal c ^ p * B ^ p) :
    ENNReal.ofReal (c⁻¹ * (volume S).toReal ^ (1 / p) * a) ≤ B := by
  have hroot := ENNReal.rpow_le_rpow h (show 0 ≤ 1 / p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.rpow_one] at hroot
  refine le_trans ?_ (ennreal_inv_mul_le_of_le_mul hc hroot)
  rw [show (volume S) ^ (1 / p) = ENNReal.ofReal ((volume S).toReal ^ (1 / p)) by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hS_fin],
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

private lemma ofReal_setIntegral_norm_Icc {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) :
    ENNReal.ofReal (∫ x in Icc a b, ‖g x‖) = ∫⁻ x in Icc a b, ‖g x‖ₑ := by
  rw [ofReal_integral_eq_lintegral_ofReal hg.norm.integrableOn_Icc
    (.of_forall fun _ ↦ norm_nonneg _)]; simp_rw [ofReal_norm]

private lemma aemeasurable_strip_enorm_rpow {F : Type*} [NormedAddCommGroup F]
    {g : ℂ → F} {a₁ a₂ δ₁ δ₂ p : ℝ} (hcont : ContinuousOn g (stripRect a₁ a₂ δ₁ δ₂)) :
    AEMeasurable (fun q : ℝ × ℝ ↦ ‖g ⟨q.1, q.2⟩‖ₑ ^ p)
      ((volume.restrict (Icc a₁ a₂)).prod (volume.restrict (Icc δ₁ δ₂))) :=
  (show AEMeasurable (fun z : ℂ ↦ ‖g z‖ₑ ^ p) (volume.restrict (stripRect a₁ a₂ δ₁ δ₂)) by
    simpa only [ofReal_norm] using ((hcont.aestronglyMeasurable
      (measurableSet_stripRect a₁ a₂ δ₁ δ₂)).norm.aemeasurable.ennreal_ofReal).pow_const p
  ).comp_quasiMeasurePreserving (measurePreserving_stripRect a₁ a₂ δ₁ δ₂).quasiMeasurePreserving

private lemma holder_lintegral_one_le {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    {p : ℝ} (hp : 1 ≤ p) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ x, g x ∂μ ≤ (μ univ) ^ (1 - 1 / p) * (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  · have hp0 : 0 < p := zero_lt_one.trans hp1; have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hhl := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.holderConjugate_iff (q := p / (p - 1))
      |>.mpr ⟨hp1, by field_simp [hp0.ne', hp1_ne]; ring⟩).symm
      (f := fun _ ↦ (1 : ℝ≥0∞)) (g := g) aemeasurable_const hg
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at hhl
    rwa [show 1 / (p / (p - 1)) = 1 - 1 / p by field_simp [hp0.ne', hp1_ne]] at hhl

private lemma abs_sub_le_sum_consecutive (A : ℕ → ℝ) (N : ℕ) :
    |A 0 - A N| ≤ ∑ k ∈ Finset.range N, |A k - A (k + 1)| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, show A 0 - A (N + 1) = (A 0 - A N) + (A N - A (N + 1)) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left ih _)

private lemma geom_sum_rpow_neg_le {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-θ)) ^ k ≤ (1 - (2 : ℝ) ^ (-θ))⁻¹ := by
  set q : ℝ := (2 : ℝ) ^ (-θ)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ)
  have hden : 0 < 1 - q := sub_pos.mpr hq
  rw [geom_sum_eq hq.ne, show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
      rw [show q - 1 = -(1 - q) by ring, div_neg, neg_div']; ring,
    div_le_iff₀ hden, inv_mul_cancel₀ hden.ne']
  linarith [pow_nonneg (Real.rpow_nonneg zero_le_two (-θ)) N]

private lemma lintegral_strip_rpow_le_eLpNorm {F : Type*} [NormedAddCommGroup F]
    {g : ℂ → F} {Ω : Set ℂ} {a₁ a₂ δ₁ δ₂ p : ℝ} (hp0 : 0 < p)
    (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hcont : ContinuousOn g (stripRect a₁ a₂ δ₁ δ₂)) :
    ∫⁻ β in Icc δ₁ δ₂, ∫⁻ x in Icc a₁ a₂, ‖g ⟨x, β⟩‖ₑ ^ p ≤
      (eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω)) ^ p := by
  have hmeas_p := aemeasurable_strip_enorm_rpow (p := p) hcont
  rw [← lintegral_lintegral_swap hmeas_p, ← lintegral_prod _ hmeas_p]
  refine (le_of_eq (by
    simpa only [Complex.measurableEquivRealProd_symm_apply] using
      (measurePreserving_stripRect a₁ a₂ δ₁ δ₂).lintegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z : ℂ ↦ ‖g z‖ₑ ^ p))).trans ?_
  rw [show ∫⁻ z in stripRect a₁ a₂ δ₁ δ₂, ‖g z‖ₑ ^ p =
      (eLpNorm g (ENNReal.ofReal p) (volume.restrict (stripRect a₁ a₂ δ₁ δ₂))) ^ p by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top (hcont.aestronglyMeasurable (measurableSet_stripRect a₁ a₂ δ₁ δ₂)),
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]]
  exact ENNReal.rpow_le_rpow (eLpNorm_mono_measure g (Measure.restrict_mono hR le_rfl)) hp0.le

private lemma eLpNorm_fderiv_eq_iteratedFDeriv {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ u) p (volume.restrict Ω) =
      eLpNorm (iteratedFDeriv ℝ 1 u) p (volume.restrict Ω) :=
  eLpNorm_congr_norm_ae
    ((hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).aestronglyMeasurable hΩ.measurableSet)
    ((ContinuousOn.continuousOn_iteratedFDeriv hu hΩ (by simp)).aestronglyMeasurable
      hΩ.measurableSet)
    (.of_forall fun z ↦ (norm_iteratedFDeriv_one (f := u) (x := z)).symm)

/-- Shared 1D dyadic averaging step for `f` (`takeAbs = false`) or `|f|` (`takeAbs = true`)
on `[0, r] ⊆ [0, a]`, for all `1 ≤ p < ∞`. -/
private lemma abs_avg_sub_avg_le_gagliardo (takeAbs : Bool) {f : ℝ → ℝ} {a s p r r₁ r₂ : ℝ}
    (hf : ContinuousOn f (Icc 0 a)) (hs : 0 < s) (hp : 1 ≤ p)
    (hr : 0 < r) (hra : r ≤ a) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₁_le : r₁ ≤ r) (hr₂_le : r₂ ≤ r) :
    ENNReal.ofReal |r₁⁻¹ * (∫ x in Icc 0 r₁, if takeAbs then |f x| else f x) -
        r₂⁻¹ * (∫ y in Icc 0 r₂, if takeAbs then |f y| else f y)| ≤
      ENNReal.ofReal (r ^ (s + 1 / p) * (r₁ * r₂) ^ (-1 / p)) *
        gagliardoSeminorm 1 s p (Icc 0 a) volume f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let φ : ℝ → ℝ := fun x ↦ if takeAbs then |f x| else f x
  have hφ_cont : ContinuousOn φ (Icc 0 a) := by
    cases takeAbs <;> simp only [φ, Bool.false_eq_true, ↓reduceIte]; exacts [hf, hf.abs]
  have hJ₁ : Icc 0 r₁ ⊆ Icc 0 a := Icc_subset_Icc_right (hr₁_le.trans hra)
  have hJ₂ : Icc 0 r₂ ⊆ Icc 0 a := Icc_subset_Icc_right (hr₂_le.trans hra)
  have hdiff_eq : r₁⁻¹ * (∫ x in Icc 0 r₁, φ x) - r₂⁻¹ * (∫ y in Icc 0 r₂, φ y) =
      (r₁ * r₂)⁻¹ * ∫ x in Icc 0 r₁, ∫ y in Icc 0 r₂, (φ x - φ y) := by
    simp_rw [fun x ↦ show ∫ y in Icc 0 r₂, (φ x - φ y) = r₂ * φ x - ∫ y in Icc 0 r₂, φ y by
      rw [integral_sub (integrableOn_const_Icc _) (hφ_cont.mono hJ₂).integrableOn_Icc,
        setIntegral_const_Icc hr₂.le, sub_zero]]
    rw [integral_sub ((hφ_cont.mono hJ₁).integrableOn_Icc.const_mul _) (integrableOn_const_Icc _),
      integral_const_mul, setIntegral_const_Icc hr₁.le, sub_zero]; field_simp [hr₁.ne', hr₂.ne']
  have hfin : ∀ t : ℝ, IsFiniteMeasure (volume.restrict (Icc 0 t)) := fun _ ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_ne_top_of_subset_Icc subset_rfl).lt_top⟩
  have := hfin r₁; have := hfin r₂
  let ν := (volume.restrict (Icc 0 r₁)).prod (volume.restrict (Icc 0 r₂))
  have hν_mem : ∀ᵐ z ∂ν, z.1 ∈ Icc 0 r₁ ∧ z.2 ∈ Icc 0 r₂ :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hint_fn : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 a) → (∀ x ∈ Icc 0 a, |g x| ≤ max M 0) →
      Integrable (fun z : ℝ × ℝ ↦ g z.1 - g z.2) ν := fun {g} hg hgb ↦
    Integrable.mono' (integrable_const (2 * max M 0))
      ((((hg.mono hJ₁).aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).sub (((hg.mono hJ₂).aestronglyMeasurable
        measurableSet_Icc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      (hν_mem.mono fun z hz ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_sub (g z.1) (g z.2), hgb z.1 (hJ₁ hz.1), hgb z.2 (hJ₂ hz.2)])
  have hsub_int : Integrable (fun z : ℝ × ℝ ↦ φ z.1 - φ z.2) ν := hint_fn hφ_cont fun x hx ↦ by
    cases takeAbs <;> simpa [φ, Real.norm_eq_abs] using (hM x hx).trans (le_max_left M 0)
  have hf_int : Integrable (fun z : ℝ × ℝ ↦ f z.1 - f z.2) ν :=
    hint_fn hf fun x hx ↦ by simpa [Real.norm_eq_abs] using (hM x hx).trans (le_max_left M 0)
  have habs_le : ENNReal.ofReal |∫ x in Icc 0 r₁, ∫ y in Icc 0 r₂, (φ x - φ y)| ≤
      ∫⁻ z, ENNReal.ofReal |f z.1 - f z.2| ∂ν := by
    rw [← integral_prod _ hsub_int,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.abs (.of_forall fun _ ↦ abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs.trans
      (integral_mono hsub_int.abs hf_int.abs fun z ↦ ?_))
    cases takeAbs; exacts [le_rfl, abs_abs_sub_abs_le_abs_sub (f z.1) (f z.2)]
  have hdiag : ∀ᵐ z ∂ν, z.1 ≠ z.2 := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    rw [ae_iff]; suffices ν {z : ℝ × ℝ | z.1 = z.2} = 0 by simpa using this
    rw [Measure.prod_apply hm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)]
    refine .of_forall fun x ↦ ?_
    dsimp only; rw [show Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} by ext y; simp [eq_comm],
      Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (by simp)
  have hpt : ∀ᵐ z ∂ν, ENNReal.ofReal |f z.1 - f z.2| ≤
      ENNReal.ofReal (r ^ (s + 1 / p)) * ‖gagliardoDiffQuotient 1 s p f z‖ₑ := by
    filter_upwards [hν_mem, hdiag] with z hz hne
    have hdist_le : ‖z.1 - z.2‖ ≤ r := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    have hdist_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gagliardoDiffQuotient_apply, show ((1 : ℕ) + s * p) / p = s + 1 / p by
        push_cast; field_simp [hp0.ne']; ring, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hdist_pos _), ← mul_div_assoc,
      le_div_iff₀ (Real.rpow_pos_of_pos hdist_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdist_pos.le hdist_le (by positivity))
      (abs_nonneg _)
  have hmeas_dq : AEMeasurable (fun z ↦ ‖gagliardoDiffQuotient 1 s p f z‖ₑ) ν := by
    convert (hf_int.aestronglyMeasurable.aemeasurable.div ((measurable_fst.sub
      measurable_snd).norm.pow_const (((1 : ℕ) + s * p) / p)).aemeasurable).eNorm using 1
    ext z; simp [gagliardoDiffQuotient_apply]
  have hprod_pos : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hprod_pos),
    ENNReal.ofReal_mul (inv_nonneg.mpr hprod_pos.le)]
  have hgag : (∫⁻ z, ‖gagliardoDiffQuotient 1 s p f z‖ₑ ^ p ∂ν) ^ (1 / p) ≤
      gagliardoSeminorm 1 s p (Icc 0 a) volume f := by
    rw [gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm]
    gcongr; exact Measure.prod_mono (Measure.restrict_mono hJ₁ le_rfl)
      (Measure.restrict_mono hJ₂ le_rfl)
  refine (mul_le_mul_right (habs_le.trans (((lintegral_mono_ae hpt).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
    (mul_le_mul_right ((holder_lintegral_one_le ν hp hmeas_dq).trans
      (mul_le_mul_right hgag _)) _))) _).trans_eq ?_
  rw [show ν univ = ENNReal.ofReal (r₁ * r₂) by
      simp [ν, Measure.prod_apply_symm, Real.volume_Icc, ENNReal.ofReal_mul hr₁.le],
    ENNReal.ofReal_rpow_of_pos hprod_pos, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hprod_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hprod_pos.le) (Real.rpow_nonneg hr.le _))]
  congr 2; rw [← show (r₁ * r₂)⁻¹ * (r₁ * r₂) ^ (1 - 1 / p) = (r₁ * r₂) ^ (-1 / p) by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hprod_pos]; congr 1; ring]; ring

private lemma abs_sub_avg_left_le {f : ℝ → ℝ} {a s p : ℝ}
    (hf : ContinuousOn f (Icc 0 a)) (ha : 0 < a) (hs : 0 < s) (hp : 1 < p) (hsp : 1 < s * p) :
    ENNReal.ofReal |f 0 - a⁻¹ * ∫ x in Icc 0 a, f x| ≤
      ENNReal.ofReal (2 ^ (1 / p) / (1 - 2 ^ (-(s - 1 / p))) * a ^ (s - 1 / p)) *
        gagliardoSeminorm 1 s p (Icc 0 a) volume f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hθ : 0 < s - 1 / p := sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-(s - 1 / p)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ))
  set G := gagliardoSeminorm 1 s p (Icc 0 a) volume f
  by_cases hGtop : G = ∞
  · rw [hGtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  let r : ℕ → ℝ := fun n ↦ a / (2 : ℝ) ^ n
  let A : ℕ → ℝ := fun n ↦ (r n)⁻¹ * ∫ x in Icc 0 (r n), f x
  have hr_pos : ∀ n, 0 < r n := fun n ↦ div_pos ha (pow_pos zero_lt_two n)
  have hr_le : ∀ n, r n ≤ a := fun n ↦ div_le_self ha.le (one_le_pow₀ one_le_two)
  have hstep : ∀ n, |A n - A (n + 1)| ≤ 2 ^ (1 / p) * (r n) ^ (s - 1 / p) * G.toReal := fun n ↦ by
    have hrn1 : r (n + 1) = r n / 2 := by simp only [r, pow_succ]; ring
    have hraw := abs_avg_sub_avg_le_gagliardo false hf hs hp.le (hr_pos n) (hr_le n)
      (hr_pos n) (hr_pos (n + 1)) le_rfl (by rw [hrn1]; linarith [hr_pos n])
    simp only [Bool.false_eq_true, ↓reduceIte] at hraw
    rw [show (r n) ^ (s + 1 / p) * (r n * r (n + 1)) ^ (-1 / p) =
        2 ^ (1 / p) * (r n) ^ (s - 1 / p) by
      rw [hrn1, show r n * (r n / 2) = 2⁻¹ * (r n) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (hr_pos n).le _),
        ← Real.rpow_mul (hr_pos n).le, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two,
        show (-1 : ℝ) * (-1 / p) = 1 / p by ring, mul_left_comm, ← Real.rpow_add (hr_pos n)]
      congr 2; ring] at hraw
    exact toReal_le_of_ofReal_le_mul (abs_nonneg _) (by positivity) hGtop hraw
  have htel : ∀ N : ℕ, |A 0 - A N| ≤
      (2 ^ (1 / p) / (1 - 2 ^ (-(s - 1 / p))) * a ^ (s - 1 / p)) * G.toReal := fun N ↦ by
    have hterm : ∀ n, (r n) ^ (s - 1 / p) = a ^ (s - 1 / p) * ((2 : ℝ) ^ (-(s - 1 / p))) ^ n :=
      fun n ↦ by
        dsimp [r]; rw [Real.div_rpow ha.le (pow_nonneg zero_le_two n), div_eq_mul_inv,
          ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(s - 1 / p))) n, ← Real.rpow_mul zero_le_two]
        congr 2; ring
    refine (((abs_sub_le_sum_consecutive A N).trans (Finset.sum_le_sum fun n _ ↦ hstep n)).trans_eq
      (by rw [← Finset.sum_mul]; congr 1; simp_rw [hterm, ← mul_assoc]; rw [← Finset.mul_sum])
      ).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_sum_rpow_neg_le hθ N)
        (by positivity)) ENNReal.toReal_nonneg).trans_eq (by ring))
  have hlim : Filter.Tendsto A Filter.atTop (nhds (f 0)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hδf⟩ :=
      Metric.continuousWithinAt_iff.mp (hf 0 ⟨le_rfl, ha.le⟩) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Filter.Tendsto r Filter.atTop (nhds 0) by
      simpa [r, div_eq_mul_inv, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).const_mul a) δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hrn_lt : r n < δ := by simpa [Real.dist_eq, abs_of_pos (hr_pos n)] using hN n hn
    have hsub_eq : A n - f 0 = (r n)⁻¹ * ∫ x in Icc 0 (r n), (f x - f 0) := by
      rw [integral_sub (hf.mono (Icc_subset_Icc_right (hr_le n))).integrableOn_Icc
          (integrableOn_const_Icc _), setIntegral_const_Icc (hr_pos n).le, sub_zero, mul_sub]
      simp [A, (hr_pos n).ne']
    have hbd_int := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc 0 (r n))
      (f := fun x ↦ f x - f 0) (C := ε / 2) (volume_ne_top_of_subset_Icc subset_rfl |>.lt_top)
      fun x hx ↦ by
        simpa [Real.dist_eq, Real.norm_eq_abs] using (hδf (Icc_subset_Icc_right (hr_le n) hx)
          (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt hrn_lt)).le
    rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (hr_pos n).le] at hbd_int
    rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr (hr_pos n))]
    exact ((mul_le_mul_of_nonneg_left hbd_int (by positivity)).trans_eq
      (by field_simp [(hr_pos n).ne'])).trans_lt (half_lt_self hε)
  rw [show a⁻¹ * ∫ x in Icc 0 a, f x = A 0 by simp [A, r],
    ← ENNReal.ofReal_toReal hGtop, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_; rw [abs_sub_comm]
  exact le_of_tendsto (tendsto_const_nhds.sub hlim).abs (Filter.Eventually.of_forall htel)

private lemma osc_le_mul_gagliardoSeminorm_Icc_zero {f : ℝ → ℝ} {a s p : ℝ}
    (hf : ContinuousOn f (Icc 0 a)) (ha : 0 < a) (hs0 : 0 < s)
    (hp : 1 < p) (hsp : 1 < s * p) :
    ENNReal.ofReal |f a - f 0| ≤
      ENNReal.ofReal ((2 * 2 ^ (1 / p) / (1 - 2 ^ (-(s - 1 / p)))) * a ^ (s - 1 / p)) *
        gagliardoSeminorm 1 s p (Icc 0 a) volume f := by
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-(s - 1 / p)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
      have : 1 / p < s := (div_lt_iff₀ (zero_lt_one.trans hp)).mpr (by linarith); linarith))
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft a)
  have he : ∀ x : ℝ, e x = a - x := fun x ↦ by simp [e, sub_eq_add_neg]
  have hpre : e ⁻¹' Icc 0 a = Icc 0 a := by
    ext x; simp only [mem_preimage, he, mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;>
      linarith
  have hmp_sub := measurePreserving_subLeft a
  have hmp : MeasurePreserving e (volume.restrict (Icc 0 a)) (volume.restrict (Icc 0 a)) := by
    have h := hmp_sub.restrict_preimage_emb e.measurableEmbedding (Icc 0 a); rwa [hpre] at h
  have hright := abs_sub_avg_left_le (f := fun x ↦ f (e x))
    (hf.comp ((continuous_const.sub continuous_id).congr fun x ↦ (he x).symm).continuousOn
      fun x hx ↦ by rw [he]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩) ha hs0 hp hsp
  have havg_eq : ∫ x in Icc 0 a, f (e x) = ∫ x in Icc 0 a, f x := by
    have h := hmp_sub.setIntegral_preimage_emb e.measurableEmbedding f (Icc 0 a); rwa [hpre] at h
  rw [havg_eq, gagliardoSeminorm_comp_equiv volume 1 s p e hmp
    (fun x y ↦ by rw [he, he, show (a - x) - (a - y) = -(x - y) by ring, norm_neg]) f,
    he, sub_zero] at hright
  refine (((ENNReal.ofReal_le_ofReal (by
      rw [show f a - f 0 = (f a - a⁻¹ * ∫ x in Icc 0 a, f x) -
        (f 0 - a⁻¹ * ∫ x in Icc 0 a, f x) by ring]; exact abs_sub _ _)).trans_eq
    (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))).trans
    (add_le_add hright (abs_sub_avg_left_le hf ha hs0 hp hsp))).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring

/-- **1D Supercritical Gagliardo--Slobodeckij Oscillation Bound** ($s > 0$, $1 < p < \infty$,
$s p > 1$). For any function $f : \mathbb{R} \to \mathbb{R}$ continuous on $[a, b]$ ($a < b$),
$$|f(b) - f(a)| \le C_{s,p} \, (b - a)^{s - 1/p} \, [f]_{W^{s,p}([a, b])}$$
with explicit constant $C_{s,p} = \frac{2 \cdot 2^{1/p}}{1 - 2^{-(s - 1/p)}} > 0$. -/
theorem osc_le_mul_gagliardoSeminorm_Icc {f : ℝ → ℝ} {a b s p : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a < b) (hs0 : 0 < s)
    (hp : 1 < p) (hsp : 1 < s * p) :
    ENNReal.ofReal |f b - f a| ≤
      ENNReal.ofReal ((2 * 2 ^ (1 / p) / (1 - 2 ^ (-(s - 1 / p)))) * (b - a) ^ (s - 1 / p)) *
        gagliardoSeminorm 1 s p (Icc a b) volume f := by
  have hcont : ContinuousOn (fun x : ℝ ↦ f (a + x)) (Icc 0 (b - a)) :=
    hf.comp (continuous_const.add continuous_id).continuousOn fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 := osc_le_mul_gagliardoSeminorm_Icc_zero hcont (sub_pos.mpr hab) hs0 hp hsp
  rwa [add_sub_cancel, add_zero, gagliardoSeminorm_comp_add_left, image_add_left_Icc_zero] at h0

/-! ### 3. 2D-to-1D horizontal slice Gagliardo inequality -/

private def sliceKernel (u : ℂ → ℝ) (s p β x y β' w : ℝ) : ℝ≥0∞ :=
  if max |x - w| |β' - β| ≤ |x - y| then
    ENNReal.ofReal |u ⟨x, β⟩ - u ⟨w, β'⟩| ^ p * ENNReal.ofReal (|x - y| ^ (-(3 + s * p)))
  else 0

private lemma measurable_sliceKernel {α : Type*} [MeasurableSpace α] {u : ℂ → ℝ}
    (hu : Measurable u) (s p : ℝ) {fβ fx fy fβ' fw : α → ℝ}
    (hβ : Measurable fβ) (hx : Measurable fx) (hy : Measurable fy)
    (hβ' : Measurable fβ') (hw : Measurable fw) :
    Measurable fun a ↦ sliceKernel u s p (fβ a) (fx a) (fy a) (fβ' a) (fw a) :=
  Measurable.ite
    (measurableSet_le (((hx.sub hw).norm).max ((hβ'.sub hβ).norm)) ((hx.sub hy).norm))
    ((((((hu.comp (continuous_mk_realProd.measurable.comp (hx.prodMk hβ))).sub
      (hu.comp (continuous_mk_realProd.measurable.comp (hw.prodMk hβ')))).norm).ennreal_ofReal)
        |>.pow_const p).mul ((((hx.sub hy).norm).pow_const _).ennreal_ofReal))
    measurable_const

private lemma lintegral_tail_rpow_le {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) (x r : ℝ) (hr : 0 < r) :
    ∫⁻ y in {y : ℝ | r ≤ |x - y|}, ENNReal.ofReal (|x - y| ^ (-(3 + s * p))) ≤
      ENNReal.ofReal (r ^ (-(2 + s * p))) := by
  have hα' : 0 < 2 + s * p := by positivity
  have hsub : {y : ℝ | r ≤ |x - y|} ⊆ Iic (x - r) ∪ Ici (x + r) := fun y hy ↦ by
    rcases le_abs.mp (show r ≤ |x - y| from hy) with h | h
    exacts [Or.inl (show y ≤ x - r by linarith), Or.inr (show x + r ≤ y by linarith)]
  have hIci : ∫⁻ t in Ici r, ENNReal.ofReal (t ^ (-(3 + s * p))) =
      ENNReal.ofReal (r ^ (-(2 + s * p)) / (2 + s * p)) := by
    have hlt : -(3 + s * p) < -1 := by nlinarith
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt hr)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ Real.rpow_nonneg (hr.trans ht).le _),
      integral_Ioi_rpow_of_lt hlt hr]
    congr 1; rw [show -(3 + s * p) + 1 = -(2 + s * p) by ring]; field_simp [hα'.ne']
  have hbranch : ∀ (e : ℝ ≃ᵐ ℝ) (T : Set ℝ), MeasurePreserving e volume volume →
      e ⁻¹' T = Ici r → (∀ t ∈ Ici r, |x - e t| = t) →
      ∫⁻ y in T, ENNReal.ofReal (|x - y| ^ (-(3 + s * p))) =
        ∫⁻ t in Ici r, ENNReal.ofReal (t ^ (-(3 + s * p))) := fun e T hmp hpre habs ↦ by
    have hres := hmp.restrict_preimage_emb e.measurableEmbedding T
    rw [hpre] at hres; rw [← hres.lintegral_comp_emb e.measurableEmbedding]
    exact setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ by rw [habs t ht]
  refine ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans ?_
  rw [hbranch ((MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft x)) (Iic (x - r))
      (measurePreserving_subLeft x)
      (by ext t; change x + -t ≤ x - r ↔ r ≤ t; constructor <;> intro <;> linarith)
      (fun t ht ↦ by simp [sub_eq_add_neg, abs_of_nonneg (hr.le.trans ht)]),
    hbranch (MeasurableEquiv.addLeft x) (Ici (x + r)) (measurePreserving_add_left volume x)
      (by ext t; simp) (fun t ht ↦ by simp [abs_of_nonneg (hr.le.trans ht)]),
    hIci, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show r ^ (-(2 + s * p)) / (2 + s * p) + r ^ (-(2 + s * p)) / (2 + s * p) =
      2 / (2 + s * p) * r ^ (-(2 + s * p)) by ring]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hα').mpr (by linarith [mul_pos hs0 hp0]))
    (Real.rpow_nonneg hr.le _)).trans_eq (one_mul _)

private lemma lintegral_sliceKernel_y_le {u : ℂ → ℝ} {L s p : ℝ}
    (hs0 : 0 < s) (hp0 : 0 < p) (x β w β' : ℝ) :
    (∫⁻ y in Icc 0 L, sliceKernel u s p β x y β' w) ≤
      ENNReal.ofReal (2 ^ (1 + s * p)) *
        (ENNReal.ofReal |u ⟨x, β⟩ - u ⟨w, β'⟩| ^ p /
          ENNReal.ofReal (‖(⟨x, β⟩ : ℂ) - ⟨w, β'⟩‖ ^ (2 + s * p))) := by
  by_cases heq : (⟨x, β⟩ : ℂ) = ⟨w, β'⟩
  · have := congrArg Complex.re heq; have := congrArg Complex.im heq
    subst_vars; simp [sliceKernel, ENNReal.zero_rpow_of_pos hp0]
  set r := max |x - w| |β' - β|
  have hr_pos : 0 < r := lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _)) fun h0 ↦
    heq (Complex.ext
      (sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm ((le_max_left _ _).trans h0.symm.le) (abs_nonneg _))))
      (sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm ((le_max_right _ _).trans h0.symm.le) (abs_nonneg _)))).symm)
  have hnorm_pos : 0 < ‖(⟨x, β⟩ : ℂ) - ⟨w, β'⟩‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hr_norm : ‖(⟨x, β⟩ : ℂ) - ⟨w, β'⟩‖ ^ 2 ≤ 2 * r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]
    have h1 : (x - w) ^ 2 ≤ r ^ 2 :=
      sq_abs (x - w) ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h2 : (β - β') ^ 2 ≤ r ^ 2 :=
      sq_abs (β - β') ▸ abs_sub_comm β β' ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    nlinarith
  have hr_rpow : r ^ (-(2 + s * p)) ≤
      2 ^ (1 + s * p) * (‖(⟨x, β⟩ : ℂ) - ⟨w, β'⟩‖ ^ (2 + s * p))⁻¹ := by
    have hsq := Real.rpow_le_rpow (sq_nonneg _) hr_norm (show 0 ≤ (2 + s * p) / 2 by positivity)
    rw [show (‖(⟨x, β⟩ : ℂ) - ⟨w, β'⟩‖ ^ 2) ^ ((2 + s * p) / 2) =
          ‖(⟨x, β⟩ : ℂ) - ⟨w, β'⟩‖ ^ (2 + s * p) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_pos.le]; congr 1; push_cast; ring,
      show (2 * r ^ 2) ^ ((2 + s * p) / 2) = 2 ^ ((2 + s * p) / 2) * r ^ (2 + s * p) by
        rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast r 2,
          ← Real.rpow_mul hr_pos.le]; congr 2; push_cast; ring] at hsq
    rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hr_pos _),
      mul_div_assoc', one_le_div (Real.rpow_pos_of_pos hnorm_pos _), mul_comm (r ^ (2 + s * p))]
    exact hsq.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_pos hs0 hp0]))
      (Real.rpow_nonneg hr_pos.le _))
  simp_rw [show ∀ y, sliceKernel u s p β x y β' w = ENNReal.ofReal |u ⟨x, β⟩ - u ⟨w, β'⟩| ^ p *
      ({y : ℝ | r ≤ |x - y|}.indicator
        (fun y ↦ ENNReal.ofReal (|x - y| ^ (-(3 + s * p)))) y) from fun y ↦ by
    change (if r ≤ |x - y| then _ else 0) = _; by_cases h : r ≤ |x - y| <;> simp [h]]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
  refine (mul_le_mul_right ((((setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator
    (measurableSet_le measurable_const (measurable_const.sub measurable_id).norm) _)).trans
    (lintegral_tail_rpow_le hs0 hp0 x r hr_pos)).trans (ENNReal.ofReal_le_ofReal hr_rpow)) _
    ).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hnorm_pos _), ENNReal.div_eq_inv_mul]; ring

private lemma horizontal_slice_pointwise_avg {u : ℂ → ℝ} (hu : Measurable u)
    {L δ₁ δ₂ s p : ℝ} (hL : L ≤ (δ₂ - δ₁) / 2) (hp : 1 ≤ p)
    {β x y : ℝ} (hβ : β ∈ Icc δ₁ ((δ₁ + δ₂) / 2)) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    ENNReal.ofReal |u ⟨x, β⟩ - u ⟨y, β⟩| ^ p / ENNReal.ofReal |x - y| ^ (1 + s * p) ≤
      ENNReal.ofReal (2 ^ (p - 1)) *
        ((∫⁻ β' in Icc δ₁ δ₂, ∫⁻ w in Icc 0 L, sliceKernel u s p β x y β' w) +
         (∫⁻ β' in Icc δ₁ δ₂, ∫⁻ w in Icc 0 L, sliceKernel u s p β y x β' w)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hxy : x = y
  · subst hxy; simp [ENNReal.zero_rpow_of_pos hp0]
  have hh : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy); set h := |x - y|
  have hhL : h ≤ L := by dsimp [h]; rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  let Ix := Icc (min x y) (max x y); let Iβ := Icc β (β + h)
  have hIx_sub : Ix ⊆ Icc 0 L := Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  have hIβ_sub : Iβ ⊆ Icc δ₁ δ₂ := Icc_subset_Icc hβ.1 (by linarith [hβ.2, hhL, hL])
  have hlen : max x y - min x y = h := by
    dsimp [h]; rcases le_total x y with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hcond : ∀ β' ∈ Iβ, ∀ w ∈ Ix, max |x - w| |β' - β| ≤ h ∧ max |y - w| |β' - β| ≤ h := by
    intro β' hβ' w hw
    have hβ'_bd : |β' - β| ≤ h := by rw [abs_le]; constructor <;> linarith [hβ'.1, hβ'.2]
    have hbd : ∀ a b : ℝ, a ∈ Ix → b ∈ Ix → |a - b| ≤ h := fun a b ha hb ↦ by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hlen]
    exact ⟨max_le (hbd x w ⟨min_le_left _ _, le_max_left _ _⟩ hw) hβ'_bd,
      max_le (hbd y w ⟨min_le_right _ _, le_max_right _ _⟩ hw) hβ'_bd⟩
  have hconst_int : ENNReal.ofReal |u ⟨x, β⟩ - u ⟨y, β⟩| ^ p / ENNReal.ofReal h ^ (1 + s * p) =
      ∫⁻ _β' in Iβ, ∫⁻ _w in Ix,
        ENNReal.ofReal |u ⟨x, β⟩ - u ⟨y, β⟩| ^ p * ENNReal.ofReal (h ^ (-(3 + s * p))) := by
    simp only [Ix, Iβ, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, hlen,
      add_sub_cancel_left]
    rw [ENNReal.div_eq_inv_mul, mul_comm, mul_assoc, mul_assoc, ← mul_assoc (ENNReal.ofReal _)]
    congr 1; rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hh.le _) hh.le),
      ENNReal.ofReal_rpow_of_pos hh, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hh _),
      ← Real.rpow_neg hh.le]
    congr 1; rw [show h ^ (-(3 + s * p)) * h * h = h ^ (-(3 + s * p)) * h ^ (2 : ℝ) by
      rw [Real.rpow_two]; ring, ← Real.rpow_add hh]; congr 1; ring
  have hmeas_u : ∀ c : ℝ, Measurable fun p' : ℝ × ℝ ↦
      ENNReal.ofReal |c - u ⟨p'.2, p'.1⟩| ^ p * ENNReal.ofReal (h ^ (-(3 + s * p))) := fun c ↦
    ((((measurable_const.sub (hu.comp (continuous_mk_realProd.measurable.comp
      (measurable_snd.prodMk measurable_fst)))).norm).ennreal_ofReal).pow_const p).mul_const _
  have hdom : ∀ a b : ℝ, |a - b| = h → (∀ β' ∈ Iβ, ∀ w ∈ Ix, max |a - w| |β' - β| ≤ h) →
      (∫⁻ β' in Iβ, ∫⁻ w in Ix,
          ENNReal.ofReal |u ⟨a, β⟩ - u ⟨w, β'⟩| ^ p * ENNReal.ofReal (h ^ (-(3 + s * p)))) ≤
        ∫⁻ β' in Icc δ₁ δ₂, ∫⁻ w in Icc 0 L, sliceKernel u s p β a b β' w :=
    fun a b hab hc ↦ (setLIntegral_mono' measurableSet_Icc fun β' hβ' ↦
      (setLIntegral_mono' measurableSet_Icc fun w hw ↦ by
        simp only [sliceKernel, hab, hc β' hβ' w hw, ↓reduceIte, le_refl]).trans
        (lintegral_mono_set hIx_sub)).trans (lintegral_mono_set hIβ_sub)
  rw [hconst_int]
  refine ((lintegral_mono fun β' ↦ lintegral_mono fun w ↦ by
      have htri : ENNReal.ofReal |u ⟨x, β⟩ - u ⟨y, β⟩| ^ p ≤ ENNReal.ofReal (2 ^ (p - 1)) *
          (ENNReal.ofReal |u ⟨x, β⟩ - u ⟨w, β'⟩| ^ p +
            ENNReal.ofReal |u ⟨y, β⟩ - u ⟨w, β'⟩| ^ p) :=
        (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal (by
          rw [show u ⟨x, β⟩ - u ⟨y, β⟩ = (u ⟨x, β⟩ - u ⟨w, β'⟩) - (u ⟨y, β⟩ - u ⟨w, β'⟩) by ring]
          exact abs_sub _ _)).trans_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)))
          hp0.le).trans ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans_eq (by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ENNReal.ofReal_rpow_of_pos zero_lt_two]))
      simpa only [mul_assoc, add_mul] using
        mul_le_mul_left htri (ENNReal.ofReal (h ^ (-(3 + s * p))))).trans_eq ?_).trans
    (mul_le_mul_right (add_le_add (hdom x y rfl fun β' hβ' w hw ↦ (hcond β' hβ' w hw).1)
      (hdom y x (abs_sub_comm y x) fun β' hβ' w hw ↦ (hcond β' hβ' w hw).2)) _)
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; rw [← lintegral_add_left ((hmeas_u (u ⟨x, β⟩)).lintegral_prod_right') _]
  exact lintegral_congr fun β' ↦ lintegral_add_left
    ((hmeas_u (u ⟨x, β⟩)).comp ((measurable_const (a := β')).prodMk measurable_id)) _

private lemma gagliardoSeminorm_stripRect_rpow {u : ℂ → ℝ} (hu : Measurable u)
    {L δ₁ δ₂ s p : ℝ} (hp0 : 0 < p) :
    (gagliardoSeminorm 2 s p (stripRect 0 L δ₁ δ₂) volume u) ^ p =
      ∫⁻ β in Icc δ₁ δ₂, ∫⁻ x in Icc 0 L, ∫⁻ β' in Icc δ₁ δ₂, ∫⁻ w in Icc 0 L,
        ENNReal.ofReal |u ⟨x, β⟩ - u ⟨w, β'⟩| ^ p /
          ENNReal.ofReal (‖(⟨x, β⟩ : ℂ) - ⟨w, β'⟩‖ ^ (2 + s * p)) := by
  rw [gagliardoSeminorm_rpow_eq 2 hp0]; let e := Complex.measurableEquivRealProd.symm
  rw [← ((measurePreserving_stripRect 0 L δ₁ δ₂).prod (measurePreserving_stripRect 0 L δ₁ δ₂)
    ).lintegral_comp_emb (e.prodCongr e).measurableEmbedding]
  have hmeas_2d : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ‖gagliardoDiffQuotient 2 s p u (Prod.map e e q)‖ₑ ^ p) := by
    convert (((hu.comp (e.measurable.comp measurable_fst)).sub
      (hu.comp (e.measurable.comp measurable_snd))).div (((e.measurable.comp measurable_fst).sub
        (e.measurable.comp measurable_snd)).norm.pow_const (((2 : ℕ) + s * p) / p))
      ).eNorm.pow_const p using 1
    ext q; simp [gagliardoDiffQuotient_apply]
  rw [lintegral_prod _ hmeas_2d.aemeasurable,
    lintegral_prod_symm _ hmeas_2d.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun β ↦ lintegral_congr fun x ↦ ?_
  rw [lintegral_prod_symm (f := fun y : ℝ × ℝ ↦
      ‖gagliardoDiffQuotient 2 s p u (Prod.map e e ((x, β), y))‖ₑ ^ p)
    (hmeas_2d.comp ((measurable_const (a := (x, β))).prodMk measurable_id)).aemeasurable]
  exact lintegral_congr fun β' ↦ lintegral_congr fun w ↦ by
    simpa [e] using enorm_gagliardoDiffQuotient_rpow 2 (s := s) hp0 u ⟨x, β⟩ ⟨w, β'⟩

private lemma lintegral_horizontal_gagliardo_le_zero {u : ℂ → ℝ} (hu : Measurable u)
    {L δ₁ δ₂ s p : ℝ} (hL0 : 0 < L) (hL : L ≤ (δ₂ - δ₁) / 2) (hs0 : 0 < s) (hp : 1 ≤ p) :
    ∫⁻ β in Icc δ₁ ((δ₁ + δ₂) / 2),
        (gagliardoSeminorm 1 s p (Icc 0 L) volume (fun x₁ ↦ u ⟨x₁, β⟩)) ^ p ≤
      ENNReal.ofReal (2 ^ (p + 1 + s * p)) *
        (gagliardoSeminorm 2 s p (stripRect 0 L δ₁ δ₂) volume u) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; set δ_mid := (δ₁ + δ₂) / 2
  have hmid_le_δ₂ : δ_mid ≤ δ₂ := by dsimp [δ_mid]; linarith
  have hstep1 : ∀ β : ℝ, (gagliardoSeminorm 1 s p (Icc 0 L) volume (fun x₁ ↦ u ⟨x₁, β⟩)) ^ p =
      ∫⁻ x in Icc 0 L, ∫⁻ y in Icc 0 L,
        ENNReal.ofReal |u ⟨x, β⟩ - u ⟨y, β⟩| ^ p / ENNReal.ofReal |x - y| ^ (1 + s * p) := by
    intro β; rw [gagliardoSeminorm_rpow_eq 1 hp0]
    have hmk : Measurable (fun x₁ : ℝ ↦ (⟨x₁, β⟩ : ℂ)) :=
      continuous_mk_realProd.measurable.comp (measurable_id.prodMk measurable_const)
    have hmeas_int : Measurable (fun z : ℝ × ℝ ↦
        ‖gagliardoDiffQuotient 1 s p (fun x₁ ↦ u ⟨x₁, β⟩) z‖ₑ ^ p) := by
      convert (((hu.comp (hmk.comp measurable_fst)).sub (hu.comp (hmk.comp measurable_snd))).div
        ((measurable_fst.sub measurable_snd).norm.pow_const (((1 : ℕ) + s * p) / p))
        ).eNorm.pow_const p using 1
      ext z; simp [gagliardoDiffQuotient_apply]
    rw [lintegral_prod _ hmeas_int.aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
      have h1 := enorm_gagliardoDiffQuotient_rpow 1 (s := s) hp0 (fun x₁ ↦ u ⟨x₁, β⟩) x y
      rwa [Nat.cast_one, Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        (by positivity)] at h1
  let K : ℝ → ℝ → ℝ → ℝ≥0∞ := fun β x y ↦
    ∫⁻ β' in Icc δ₁ δ₂, ∫⁻ w in Icc 0 L, sliceKernel u s p β x y β' w
  have hK_meas : Measurable fun t : (ℝ × ℝ) × ℝ ↦ K t.1.1 t.1.2 t.2 :=
    (measurable_sliceKernel hu s p
      (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      (measurable_snd.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst) measurable_snd :
      Measurable fun t : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) ↦
        sliceKernel u s p t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2)
      |>.lintegral_prod_right'.lintegral_prod_right'
  have hterm_bound : (∫⁻ β in Icc δ₁ δ_mid, ∫⁻ x in Icc 0 L, ∫⁻ y in Icc 0 L, K β x y) ≤
      ENNReal.ofReal (2 ^ (1 + s * p)) *
        (gagliardoSeminorm 2 s p (stripRect 0 L δ₁ δ₂) volume u) ^ p := by
    have hswap : ∀ (β x : ℝ), (∫⁻ y in Icc 0 L, K β x y) =
        ∫⁻ β' in Icc δ₁ δ₂, ∫⁻ w in Icc 0 L, ∫⁻ y in Icc 0 L, sliceKernel u s p β x y β' w := by
      intro β x
      rw [lintegral_lintegral_swap
        (measurable_sliceKernel hu s p measurable_const measurable_const
          (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
          measurable_snd : Measurable fun q : (ℝ × ℝ) × ℝ ↦
            sliceKernel u s p β x q.1.1 q.1.2 q.2).lintegral_prod_right'.aemeasurable]
      exact lintegral_congr fun β' ↦ lintegral_lintegral_swap
        (measurable_sliceKernel hu s p measurable_const measurable_const
          measurable_fst measurable_const measurable_snd).aemeasurable
    simp_rw [hswap]
    refine ((lintegral_mono_set (Icc_subset_Icc_right hmid_le_δ₂)).trans
      (lintegral_mono fun β ↦ lintegral_mono fun x ↦ lintegral_mono fun β' ↦
        lintegral_mono fun w ↦ lintegral_sliceKernel_y_le hs0 hp0 x β w β')).trans_eq ?_
    rw [gagliardoSeminorm_stripRect_rpow hu hp0]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hstep1]
  have hadd_K : (∫⁻ β in Icc δ₁ δ_mid, ∫⁻ x in Icc 0 L, ∫⁻ y in Icc 0 L, (K β x y + K β y x)) =
      2 * (∫⁻ β in Icc δ₁ δ_mid, ∫⁻ x in Icc 0 L, ∫⁻ y in Icc 0 L, K β x y) := by
    simp_rw [show ∀ β x, (∫⁻ y in Icc 0 L, (K β x y + K β y x)) =
        (∫⁻ y in Icc 0 L, K β x y) + ∫⁻ y in Icc 0 L, K β y x from fun β x ↦
      lintegral_add_left (hK_meas.comp ((measurable_const (a := (β, x))).prodMk measurable_id)) _,
      show ∀ β, (∫⁻ x in Icc 0 L, ((∫⁻ y in Icc 0 L, K β x y) + ∫⁻ y in Icc 0 L, K β y x)) =
        (∫⁻ x in Icc 0 L, ∫⁻ y in Icc 0 L, K β x y) + ∫⁻ x in Icc 0 L, ∫⁻ y in Icc 0 L, K β y x
        from fun β ↦ lintegral_add_left (hK_meas.lintegral_prod_right'.comp
          ((measurable_const (a := β)).prodMk measurable_id)) _]
    rw [lintegral_add_left hK_meas.lintegral_prod_right'.lintegral_prod_right' _,
      show (∫⁻ β in Icc δ₁ δ_mid, ∫⁻ x in Icc 0 L, ∫⁻ y in Icc 0 L, K β y x) =
          ∫⁻ β in Icc δ₁ δ_mid, ∫⁻ x in Icc 0 L, ∫⁻ y in Icc 0 L, K β x y from
        lintegral_congr fun β ↦ lintegral_lintegral_swap
          (hK_meas.comp (((measurable_const (a := β)).prodMk measurable_snd).prodMk
            measurable_fst)).aemeasurable, two_mul]
  refine (setLIntegral_mono' measurableSet_Icc fun β hβ ↦
    setLIntegral_mono' measurableSet_Icc fun x hx ↦
      setLIntegral_mono' measurableSet_Icc fun y hy ↦
        horizontal_slice_pointwise_avg (s := s) hu hL hp hβ hx hy).trans ?_
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rw [hadd_K]
  refine (mul_le_mul_right (mul_le_mul_right hterm_bound 2) _).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _) zero_le_two),
    ← Real.rpow_add_one two_ne_zero, sub_add_cancel, ← Real.rpow_add zero_lt_two]; congr 3; ring

/-- **2D-to-1D Horizontal Slice Gagliardo Inequality** ($s > 0$, $1 \le p < \infty$).
For any measurable $u : \mathbb{C} \to \mathbb{R}$, $0 < a_2 - a_1 \le (\delta_2 - \delta_1)/2$,
$R = [a_1, a_2] \times [\delta_1, \delta_2]$, and $\delta_{\mathrm{mid}} = (\delta_1 + \delta_2)/2$,
$$\int_{\delta_1}^{\delta_{\mathrm{mid}}} [u(\cdot, \beta)]_{W^{s,p}([a_1, a_2])}^p \, d\beta
  \le 2^{p + 1 + s p} \, [u]_{W^{s,p}(R)}^p.$$ -/
theorem lintegral_horizontal_gagliardo_le {u : ℂ → ℝ} (hu : Measurable u)
    {a₁ a₂ δ₁ δ₂ s p : ℝ} (ha : a₁ < a₂) (hL : a₂ - a₁ ≤ (δ₂ - δ₁) / 2)
    (hs0 : 0 < s) (hp : 1 ≤ p) :
    ∫⁻ β in Icc δ₁ ((δ₁ + δ₂) / 2),
        (gagliardoSeminorm 1 s p (Icc a₁ a₂) volume (fun x₁ ↦ u ⟨x₁, β⟩)) ^ p ≤
      ENNReal.ofReal (2 ^ (p + 1 + s * p)) *
        (gagliardoSeminorm 2 s p (stripRect a₁ a₂ δ₁ δ₂) volume u) ^ p := by
  let v : ℂ → ℝ := fun z ↦ u ((a₁ : ℂ) + z)
  have h0 := lintegral_horizontal_gagliardo_le_zero (u := v)
    (hu.comp (measurable_const.add measurable_id)) (sub_pos.mpr ha) hL hs0 hp
  have h1d : ∀ β : ℝ, gagliardoSeminorm 1 s p (Icc 0 (a₂ - a₁)) volume (fun x₁ ↦ v ⟨x₁, β⟩) =
      gagliardoSeminorm 1 s p (Icc a₁ a₂) volume (fun x₁ ↦ u ⟨x₁, β⟩) := fun β ↦ by
    have hfn : (fun x₁ : ℝ ↦ v ⟨x₁, β⟩) = fun x₁ ↦ u ⟨a₁ + x₁, β⟩ := by
      funext x₁; dsimp [v]; congr 1; exact Complex.ext (by simp) (by simp)
    rw [hfn, gagliardoSeminorm_comp_add_left volume 1 s p (Icc 0 (a₂ - a₁)) a₁
      (fun x₁ ↦ u ⟨x₁, β⟩), image_add_left_Icc_zero]
  simp_rw [h1d] at h0
  rwa [gagliardoSeminorm_comp_add_left, image_add_left_stripRect_zero] at h0

/-! ### 4. 2D supercritical fractional $W^{s,p}$ and Hölder level-set separation lower bounds -/

/-- **2D Supercritical Fractional $W^{s,p}$ ($s > 0$, $1 < p < \infty$, $s p > 1$)
Level-Set Separation Lower Bound**:
$c_{s,p} \, m \, |S|^{1/p} \, \varepsilon^{-(s - 1/p)} \le [u]_{W^{s,p}(\Omega)}$
with $c_{s,p} = \frac{1 - 2^{-(s - 1/p)}}{2 \cdot 2^{1/p} \cdot 2^{(p + 1 + s p)/p}} > 0$. -/
theorem strip_gagliardoSeminorm_lower {Ω : Set ℂ} {u : ℂ → ℝ} (hu : Measurable u)
    {a₁ a₂ δ₁ δ₂ s p ε m : ℝ} (hL : a₂ - a₁ ≤ (δ₂ - δ₁) / 2)
    (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hcont : ContinuousOn u (stripRect a₁ a₂ δ₁ δ₂))
    (hs0 : 0 < s) (hp : 1 < p) (hsp : 1 < s * p)
    (hε0 : 0 < ε) (hεL : ε ≤ a₂ - a₁) (hm : 0 < m)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc δ₁ ((δ₁ + δ₂) / 2))
    (hsep : ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    ENNReal.ofReal
        (((1 - 2 ^ (-(s - 1 / p))) / (2 * 2 ^ (1 / p) * 2 ^ ((p + 1 + s * p) / p))) *
          m * (volume S).toReal ^ (1 / p) * ε ^ (-(s - 1 / p))) ≤
      gagliardoSeminorm 2 s p Ω volume u := by
  have ha : a₁ < a₂ := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hθ : 0 < s - 1 / p := sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-(s - 1 / p)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ))
  set C1 : ℝ := 2 * 2 ^ (1 / p) / (1 - 2 ^ (-(s - 1 / p)))
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hslice_lb : ∀ β ∈ S, ENNReal.ofReal (m * (C1 * ε ^ (s - 1 / p))⁻¹) ≤
      gagliardoSeminorm 1 s p (Icc a₁ a₂) volume (fun x₁ ↦ u ⟨x₁, β⟩) := fun β hβ ↦ by
    obtain ⟨α, ⟨hα1, hαε⟩, hosc⟩ := hsep β hβ
    have hα2 : α ≤ a₂ := by linarith
    have hβ_mem : β ∈ Icc δ₁ δ₂ := Icc_subset_Icc_right (by linarith) (hS hβ)
    have h1d := osc_le_mul_gagliardoSeminorm_Icc
      (continuousOn_slice_re hcont fun x₁ hx₁ ↦ ⟨⟨hx₁.1, hx₁.2.trans hα2⟩, hβ_mem⟩) hα1 hs0 hp hsp
    have hmono := gagliardoSeminorm_mono_set 1 (s := s) hp0
      (show Icc a₁ α ⊆ Icc a₁ a₂ from Icc_subset_Icc_right hα2) volume (fun x₁ ↦ u ⟨x₁, β⟩)
    have hαpow : (α - a₁) ^ (s - 1 / p) ≤ ε ^ (s - 1 / p) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hθ.le
    rw [ENNReal.ofReal_mul hm.le, ENNReal.ofReal_inv_of_pos (by positivity), mul_comm]
    exact ennreal_inv_mul_le_of_le_mul (by positivity)
      ((ENNReal.ofReal_le_ofReal hosc).trans (h1d.trans (by gcongr)))
  set c2 : ℝ := 2 ^ ((p + 1 + s * p) / p)
  have hc2 : 0 < c2 := by dsimp [c2]; positivity
  refine le_trans (le_of_eq ?_) (ennreal_rpow_inv_p_extract (a := m * (C1 * ε ^ (s - 1 / p))⁻¹)
    (by positivity) hc2 hp0 (volume_ne_top_of_subset_Icc hS) (by
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      refine (((setLIntegral_mono' hSm fun β hβ ↦
          ENNReal.rpow_le_rpow (hslice_lb β hβ) hp0.le).trans (lintegral_mono_set hS)).trans
        (lintegral_horizontal_gagliardo_le hu ha hL hs0 hp.le)).trans ?_
      rw [ENNReal.ofReal_rpow_of_pos hc2, show c2 ^ p = 2 ^ (p + 1 + s * p) by
        dsimp [c2]; rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp [hp0.ne']]
      gcongr; exact gagliardoSeminorm_mono_set 2 hp0 hR volume u))
  congr 1; rw [Real.rpow_neg hε0.le, mul_inv]; dsimp [C1, c2]
  field_simp [hdenom.ne', (Real.rpow_pos_of_pos zero_lt_two _).ne',
    (Real.rpow_pos_of_pos hε0 _).ne']

/-- **Hölder Endpoint ($p = \infty$, $s > 0$) Level-Set Separation Lower Bound**:
attains $|u(z) - u(w)| / \|z - w\|^s \ge m \, \varepsilon^{-s}$ on $\Omega$. -/
theorem holder_diffQuotient_lower {Ω : Set ℂ} {u : ℂ → ℝ}
    {a₁ a₂ δ₁ δ₂ s ε m : ℝ} (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω)
    (hs0 : 0 < s) (hε0 : 0 < ε) (hεL : ε ≤ a₂ - a₁) (hm : 0 < m)
    {S : Set ℝ} (hS : S ⊆ Icc δ₁ δ₂) (hSne : S.Nonempty)
    (hsep : ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    ∃ z w : ℂ, z ∈ Ω ∧ w ∈ Ω ∧ z ≠ w ∧ m * ε ^ (-s) ≤ |u z - u w| / ‖z - w‖ ^ s := by
  obtain ⟨β, hβ⟩ := hSne; obtain ⟨α, ⟨hα1, hαε⟩, hosc⟩ := hsep β hβ
  have hd0 : 0 < α - a₁ := sub_pos.mpr hα1
  refine ⟨⟨α, β⟩, ⟨a₁, β⟩, hR ⟨⟨hα1.le, by linarith⟩, hS hβ⟩, hR ⟨⟨le_rfl, by linarith⟩, hS hβ⟩,
    fun heq ↦ by have := congrArg Complex.re heq; simp at this; linarith, ?_⟩
  rw [show ‖(⟨α, β⟩ : ℂ) - ⟨a₁, β⟩‖ = α - a₁ by
      rw [show (⟨α, β⟩ : ℂ) - ⟨a₁, β⟩ = ((α - a₁ : ℝ) : ℂ) from Complex.ext (by simp) (by simp),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0],
    Real.rpow_neg hε0.le, le_div_iff₀ (Real.rpow_pos_of_pos hd0 _)]
  exact ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd0.le (show α - a₁ ≤ ε by linarith) hs0.le) (by positivity)).trans_eq
    (by field_simp [(Real.rpow_pos_of_pos hε0 _).ne'])).trans hosc

/-! ### 5. Integer-order $W^{1,p}$, $W^{1,\infty}$, $W^{2,1}$, $W^{1+\sigma, p}$ bounds & bridges -/

private lemma hasDerivAt_line_re (x β : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (⟨t, β⟩ : ℂ)) (1 : ℂ) x := by
  rw [show (fun t : ℝ ↦ (⟨t, β⟩ : ℂ)) = fun t : ℝ ↦ Complex.ofRealCLM t + ⟨0, β⟩ by
    funext t; exact Complex.ext (by simp) (by simp)]
  exact ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const (⟨0, β⟩ : ℂ)).congr_deriv (by simp)

private lemma hasDerivAt_slice_re {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) {x β : ℝ} (hz : (⟨x, β⟩ : ℂ) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ u ⟨t, β⟩) (fderiv ℝ u ⟨x, β⟩ 1) x :=
  ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_line_re x β)

private lemma exists_slice_deriv_ge_mul_inv_eps {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) {a₁ a₂ δ₁ δ₂ ε m α β : ℝ} (hε0 : 0 < ε) (hεL : ε ≤ a₂ - a₁)
    (hm : 0 < m) (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ U) (hβ : β ∈ Icc δ₁ δ₂)
    (hα : α ∈ Ioo a₁ (a₁ + ε)) (hosc : m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    ∃ x₀ ∈ Ioo a₁ α, m * ε⁻¹ ≤ |fderiv ℝ u ⟨x₀, β⟩ 1| := by
  have hα2 : α ≤ a₂ := by linarith [hα.2]
  obtain ⟨x₀, hx₀, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u ⟨t, β⟩)
    (fun t ↦ fderiv ℝ u ⟨t, β⟩ 1) hα.1
    (continuousOn_slice_re hu.continuousOn fun t ht ↦ hR ⟨⟨ht.1, ht.2.trans hα2⟩, hβ⟩)
    fun t ht ↦ hasDerivAt_slice_re hU hu (hR ⟨⟨ht.1.le, ht.2.le.trans hα2⟩, hβ⟩)
  have hd0 : 0 < α - a₁ := sub_pos.mpr hα.1
  refine ⟨x₀, hx₀, ?_⟩
  rw [hslope, abs_div, abs_of_pos hd0, le_div_iff₀ hd0]
  exact ((mul_le_mul_of_nonneg_left (show α - a₁ ≤ ε by linarith [hα.2]) (by positivity)).trans_eq
    (by field_simp [hε0.ne'])).trans hosc

private lemma le_integral_abs_deriv_slice {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) {a₁ a₂ δ₁ δ₂ ε m α β : ℝ} (hεL : ε ≤ a₂ - a₁)
    (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ U) (hβ : β ∈ Icc δ₁ δ₂)
    (hα : α ∈ Ioo a₁ (a₁ + ε)) (hosc : m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    m ≤ ∫ x in Icc a₁ (a₁ + ε), |fderiv ℝ u ⟨x, β⟩ 1| := by
  have hcont_d : ContinuousOn (fun t : ℝ ↦ fderiv ℝ u ⟨t, β⟩ 1) (Icc a₁ (a₁ + ε)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn
      (continuousOn_slice_re (hu.continuousOn_fderiv_of_isOpen hU (by simp))
        fun t ht ↦ hR ⟨⟨ht.1, by linarith [ht.2]⟩, hβ⟩)
  have hftc : ∫ x in a₁..α, fderiv ℝ u ⟨x, β⟩ 1 = u ⟨α, β⟩ - u ⟨a₁, β⟩ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x ↦ fderiv ℝ u ⟨x, β⟩ 1)
      (fun t ht ↦ hasDerivAt_slice_re hU hu (hR ⟨⟨(uIcc_of_le hα.1.le ▸ ht).1,
        by linarith [(uIcc_of_le hα.1.le ▸ ht).2, hα.2]⟩, hβ⟩))
      ((hcont_d.mono (Icc_subset_Icc_right hα.2.le)).intervalIntegrable_of_Icc hα.1.le)
  exact ((hosc.trans_eq (by rw [← hftc, intervalIntegral.integral_of_le hα.1.le])).trans
    (abs_integral_le_integral_abs.trans_eq (setIntegral_congr_set Ioc_ae_eq_Icc))).trans
    (setIntegral_mono_set hcont_d.abs.integrableOn_Icc (.of_forall fun _ ↦ abs_nonneg _)
      (Icc_subset_Icc_right hα.2.le).eventuallySubset)

/-- **$W^{1,p}$ ($1 < p < \infty$) Strip Gradient Lower Bound**.
For $u \in C^1(\Omega)$ on open $\Omega \supseteq [a_1, a_2] \times [\delta_1, \delta_2]$,
measurable $S \subseteq [\delta_1, \delta_2]$, $0 < \varepsilon \le a_2 - a_1$, and $m > 0$ with
horizontal separation $\ge m$ on every $\beta \in S$,
$m \, |S|^{1/p} \, \varepsilon^{-(1 - 1/p)} \le \|\mathrm{D} u\|_{L^p(\Omega)}$. -/
theorem strip_W1p_grad_lower {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) {a₁ a₂ δ₁ δ₂ p ε m : ℝ}
    (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hp : 1 < p) (hε0 : 0 < ε) (hεL : ε ≤ a₂ - a₁)
    (hm : 0 < m) {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc δ₁ δ₂)
    (hsep : ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    ENNReal.ofReal (m * (volume S).toReal ^ (1 / p) * ε ^ (-(1 - 1 / p))) ≤
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfd_cont : ContinuousOn (fderiv ℝ u) (stripRect a₁ a₂ δ₁ δ₂) :=
    (hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hR
  have hslice : ∀ β ∈ S, ENNReal.ofReal (m * ε ^ (-(1 - 1 / p))) ^ p ≤
      ∫⁻ x in Icc a₁ a₂, ‖fderiv ℝ u ⟨x, β⟩‖ₑ ^ p := fun β hβ ↦ by
    obtain ⟨α, hα, hosc⟩ := hsep β hβ
    have hcont_fd : ContinuousOn (fun x : ℝ ↦ fderiv ℝ u ⟨x, β⟩) (Icc a₁ (a₁ + ε)) :=
      continuousOn_slice_re hfd_cont fun x hx ↦ ⟨⟨hx.1, by linarith [hx.2]⟩, hS hβ⟩
    have hm_le : ENNReal.ofReal m ≤ ∫⁻ x in Icc a₁ (a₁ + ε), ‖fderiv ℝ u ⟨x, β⟩‖ₑ := by
      rw [← ofReal_setIntegral_norm_Icc hcont_fd]
      exact ENNReal.ofReal_le_ofReal
        ((le_integral_abs_deriv_slice hΩ hu hεL hR (hS hβ) hα hosc).trans (setIntegral_mono_on
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn
            hcont_fd).abs.integrableOn_Icc hcont_fd.norm.integrableOn_Icc measurableSet_Icc
          fun x _ ↦ by simpa using (fderiv ℝ u ⟨x, β⟩).le_opNorm (1 : ℂ)))
    have hhl := holder_lintegral_one_le (volume.restrict (Icc a₁ (a₁ + ε))) hp.le
      (by simpa only [ofReal_norm] using
        (hcont_fd.aestronglyMeasurable measurableSet_Icc).norm.aemeasurable.ennreal_ofReal)
    rw [Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left] at hhl
    have hpow := ENNReal.rpow_le_rpow (hm_le.trans hhl) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, show (1 - 1 / p) * p = p - 1 by
        field_simp [hp0.ne'], ENNReal.ofReal_rpow_of_pos hε0] at hpow
    have hinv := ennreal_inv_mul_le_of_le_mul (Real.rpow_pos_of_pos hε0 _) hpow
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hε0 _), ← Real.rpow_neg hε0.le,
      show -(p - 1) = -(1 - 1 / p) * p by field_simp [hp0.ne'], Real.rpow_mul hε0.le,
      ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hε0 _),
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hε0.le _),
      mul_comm (ε ^ (-(1 - 1 / p)))] at hinv
    exact hinv.trans (lintegral_mono_set (Icc_subset_Icc_right (by linarith)))
  refine le_trans (le_of_eq (by congr 1; ring)) (ennreal_rpow_inv_p_extract
    (a := m * ε ^ (-(1 - 1 / p))) (by positivity) zero_lt_one hp0 (volume_ne_top_of_subset_Icc hS)
    (by
      rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, ← Measure.restrict_apply_univ,
        ← lintegral_const]
      exact ((setLIntegral_mono' hSm hslice).trans (lintegral_mono_set hS)).trans
        (lintegral_strip_rpow_le_eLpNorm hp0 hR hfd_cont)))

/-- **$W^{1,\infty}$ ($p = \infty$) Strip Gradient Lower Bound**: yields $z \in R$ with
$\|\mathrm{D} u(z)\| \ge m \, \varepsilon^{-1}$ and
$m \, \varepsilon^{-1} \le \|\mathrm{D} u\|_{L^\infty(\Omega)}$. -/
theorem strip_W1infty_grad_lower {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) {a₁ a₂ δ₁ δ₂ ε m : ℝ}
    (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hε0 : 0 < ε) (hεL : ε ≤ a₂ - a₁) (hm : 0 < m)
    {S : Set ℝ} (hS : S ⊆ Icc δ₁ δ₂) (hSne : S.Nonempty)
    (hsep : ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    (∃ z ∈ stripRect a₁ a₂ δ₁ δ₂, m * ε⁻¹ ≤ ‖fderiv ℝ u z‖) ∧
      ENNReal.ofReal (m * ε⁻¹) ≤ eLpNorm (fderiv ℝ u) ∞ (volume.restrict Ω) := by
  obtain ⟨β, hβ⟩ := hSne; obtain ⟨α, hα, hosc⟩ := hsep β hβ
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_slice_deriv_ge_mul_inv_eps hΩ hu hε0 hεL hm hR (hS hβ) hα hosc
  have hξ_mem : (⟨ξ, β⟩ : ℂ) ∈ stripRect a₁ a₂ δ₁ δ₂ :=
    ⟨⟨hξ.1.le, by linarith [hξ.2, hα.2]⟩, hS hβ⟩
  have hpt : m * ε⁻¹ ≤ ‖fderiv ℝ u ⟨ξ, β⟩‖ :=
    hslope.trans (by simpa using (fderiv ℝ u ⟨ξ, β⟩).le_opNorm (1 : ℂ))
  refine ⟨⟨⟨ξ, β⟩, hξ_mem, hpt⟩, ?_⟩
  rw [eLpNorm_exponent_top
    ((hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).aestronglyMeasurable hΩ.measurableSet)]
  by_contra hlt; push Not at hlt
  set C := eLpNormEssSup (fderiv ℝ u) (volume.restrict Ω)
  have hopen : IsOpen (Ω ∩ (fun z ↦ ‖fderiv ℝ u z‖ₑ) ⁻¹' Ioi C) :=
    (hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).eNorm.isOpen_inter_preimage hΩ isOpen_Ioi
  have hle : volume.restrict Ω (Ω ∩ (fun z ↦ ‖fderiv ℝ u z‖ₑ) ⁻¹' Ioi C) ≤ 0 :=
    (measure_mono inter_subset_right).trans (le_of_eq meas_eLpNormEssSup_lt)
  rw [Measure.restrict_apply hopen.measurableSet, inter_eq_left.mpr inter_subset_left] at hle
  exact hle.not_gt (hopen.measure_pos volume ⟨⟨ξ, β⟩, hR hξ_mem,
    hlt.trans_le ((ENNReal.ofReal_le_ofReal hpt).trans_eq (ofReal_norm _))⟩)

/-- **$W^{2,1}$ ($k = 2, p = 1$) Strip Derivative Lower Bound**:
$m \, |S| \, \varepsilon^{-1} \le (a_2 - a_1)^{-1} \|\mathrm{D} u\|_{L^1(\Omega)}
  + \|\mathrm{D}^2 u\|_{L^1(\Omega)}$. -/
theorem strip_W21_grad_lower {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) {a₁ a₂ δ₁ δ₂ ε m : ℝ}
    (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hε0 : 0 < ε) (hεL : ε ≤ a₂ - a₁) (hm : 0 < m)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc δ₁ δ₂)
    (hsep : ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    ENNReal.ofReal (m * (volume S).toReal * ε⁻¹) ≤
      ENNReal.ofReal (a₂ - a₁)⁻¹ * eLpNorm (fderiv ℝ u) 1 (volume.restrict Ω) +
        eLpNorm (iteratedFDeriv ℝ 2 u) 1 (volume.restrict Ω) := by
  have hL0 : 0 < a₂ - a₁ := hε0.trans_le hεL
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hfd_cont := (hu1.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hR
  have hfd2_cont : ContinuousOn (iteratedFDeriv ℝ 2 u) (stripRect a₁ a₂ δ₁ δ₂) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu hΩ (by simp)).mono hR
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hΩ (n := 1)).mp hu |>.2.2
  have hslice : ∀ β ∈ S, ENNReal.ofReal (m * ε⁻¹) ≤
      ENNReal.ofReal (a₂ - a₁)⁻¹ * (∫⁻ x in Icc a₁ a₂, ‖fderiv ℝ u ⟨x, β⟩‖ₑ) +
        ∫⁻ x in Icc a₁ a₂, ‖iteratedFDeriv ℝ 2 u ⟨x, β⟩‖ₑ := fun β hβ ↦ by
    obtain ⟨α, hα, hosc⟩ := hsep β hβ
    obtain ⟨x₀, hx₀, hg_x₀⟩ :=
      exists_slice_deriv_ge_mul_inv_eps hΩ hu1 hε0 hεL hm hR (hS hβ) hα hosc
    have hx₀_mem : x₀ ∈ Icc a₁ a₂ := ⟨hx₀.1.le, by linarith [hx₀.2, hα.2]⟩
    have hderiv_g : ∀ t ∈ Icc a₁ a₂, HasDerivAt (fun s : ℝ ↦ fderiv ℝ u ⟨s, β⟩ 1)
        (fderiv ℝ (fderiv ℝ u) ⟨t, β⟩ 1 1) t := by
      intro t ht
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp (⟨t, β⟩ : ℂ)
        ((hfd_c1.contDiffAt (hΩ.mem_nhds (hR ⟨ht, hS hβ⟩))).differentiableAt (by simp)).hasFDerivAt
      ).comp_hasDerivAt t (hasDerivAt_line_re t β)
    have hcont_g2 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) ⟨t, β⟩ 1 1) (Icc a₁ a₂) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp
        (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (1 : ℂ)).continuous).comp_continuousOn
        (continuousOn_slice_re (hfd_c1.continuousOn_fderiv_of_isOpen hΩ (by simp))
          fun t ht ↦ hR ⟨ht, hS hβ⟩)
    have hcont_n1 := continuousOn_slice_re hfd_cont fun x hx ↦ ⟨hx, hS hβ⟩
    have hcont_n2 := continuousOn_slice_re hfd2_cont fun x hx ↦ ⟨hx, hS hβ⟩
    have hpt_g : ∀ x ∈ Icc a₁ a₂, m * ε⁻¹ ≤
        ‖fderiv ℝ u ⟨x, β⟩‖ + ∫ t in Icc a₁ a₂, ‖iteratedFDeriv ℝ 2 u ⟨t, β⟩‖ := fun x hx ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f' := fun t ↦ fderiv ℝ (fderiv ℝ u) ⟨t, β⟩ 1 1)
        (fun t ht ↦ hderiv_g t (uIcc_subset_Icc hx hx₀_mem ht))
        (hcont_g2.mono (uIcc_subset_Icc hx hx₀_mem)).intervalIntegrable
      have hsub_bd : |fderiv ℝ u ⟨x₀, β⟩ 1 - fderiv ℝ u ⟨x, β⟩ 1| ≤
          ∫ t in Icc a₁ a₂, ‖iteratedFDeriv ℝ 2 u ⟨t, β⟩‖ := by
        rw [← hftc]
        refine (show |∫ t in x..x₀, fderiv ℝ (fderiv ℝ u) ⟨t, β⟩ 1 1| ≤
            ∫ t in uIoc x x₀, |fderiv ℝ (fderiv ℝ u) ⟨t, β⟩ 1 1| by
          rcases le_total x x₀ with hle | hle
          · rw [uIoc_of_le hle, intervalIntegral.integral_of_le hle]
            exact abs_integral_le_integral_abs
          · rw [uIoc_of_ge hle, intervalIntegral.integral_symm, abs_neg,
              intervalIntegral.integral_of_le hle]; exact abs_integral_le_integral_abs).trans
          ((setIntegral_mono_set hcont_g2.abs.integrableOn_Icc (.of_forall fun _ ↦ abs_nonneg _)
            (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hx hx₀_mem)).eventuallySubset).trans
            (setIntegral_mono_on hcont_g2.abs.integrableOn_Icc hcont_n2.norm.integrableOn_Icc
              measurableSet_Icc fun t _ ↦ by
                rw [show (2 : ℕ) = 1 + 1 from rfl,
                  ← norm_iteratedFDeriv_fderiv (f := u) (n := 1) (x := (⟨t, β⟩ : ℂ)),
                  norm_iteratedFDeriv_one]
                exact ((fderiv ℝ (fderiv ℝ u) ⟨t, β⟩ 1).le_opNorm 1).trans
                  (by simpa using (fderiv ℝ (fderiv ℝ u) ⟨t, β⟩).le_opNorm 1)))
      have hgx : |fderiv ℝ u ⟨x, β⟩ 1| ≤ ‖fderiv ℝ u ⟨x, β⟩‖ := by
        simpa using (fderiv ℝ u ⟨x, β⟩).le_opNorm (1 : ℂ)
      linarith [hg_x₀, abs_sub_abs_le_abs_sub (fderiv ℝ u ⟨x₀, β⟩ 1) (fderiv ℝ u ⟨x, β⟩ 1)]
    have havg_real : m * ε⁻¹ ≤ (a₂ - a₁)⁻¹ * (∫ x in Icc a₁ a₂, ‖fderiv ℝ u ⟨x, β⟩‖) +
        ∫ x in Icc a₁ a₂, ‖iteratedFDeriv ℝ 2 u ⟨x, β⟩‖ := by
      have hint_L := setIntegral_mono_on (integrableOn_const_Icc _)
        (hcont_n1.norm.integrableOn_Icc.add (integrableOn_const_Icc _)) measurableSet_Icc hpt_g
      simp only [Pi.add_apply] at hint_L
      rw [setIntegral_const_Icc (by linarith),
        integral_add hcont_n1.norm.integrableOn_Icc (integrableOn_const_Icc _),
        setIntegral_const_Icc (by linarith)] at hint_L
      have hmul := mul_le_mul_of_nonneg_left hint_L (inv_nonneg.mpr hL0.le)
      field_simp [hL0.ne'] at hmul ⊢; linarith
    refine (ENNReal.ofReal_le_ofReal havg_real).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hL0.le)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _))
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _),
      ENNReal.ofReal_mul (inv_nonneg.mpr hL0.le),
      ofReal_setIntegral_norm_Icc hcont_n1, ofReal_setIntegral_norm_Icc hcont_n2]
  have hm1 : AEMeasurable
      (fun β : ℝ ↦ ENNReal.ofReal (a₂ - a₁)⁻¹ * ∫⁻ x in Icc a₁ a₂, ‖fderiv ℝ u ⟨x, β⟩‖ₑ)
      (volume.restrict (Icc δ₁ δ₂)) := by
    have h0 := aemeasurable_strip_enorm_rpow (p := 1) hfd_cont
    simp only [ENNReal.rpow_one] at h0; exact h0.lintegral_prod_left'.const_mul _
  have hL1 := lintegral_strip_rpow_le_eLpNorm (p := 1) zero_lt_one hR hfd_cont
  have hL2 := lintegral_strip_rpow_le_eLpNorm (p := 1) zero_lt_one hR hfd2_cont
  simp only [ENNReal.rpow_one, ENNReal.ofReal_one] at hL1 hL2
  refine ((show ENNReal.ofReal (m * (volume S).toReal * ε⁻¹) =
        ∫⁻ _ in S, ENNReal.ofReal (m * ε⁻¹) by
      rw [lintegral_const, Measure.restrict_apply_univ,
        show m * (volume S).toReal * ε⁻¹ = (volume S).toReal * (m * ε⁻¹) by ring,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (volume_ne_top_of_subset_Icc hS), mul_comm]).trans_le
    ((setLIntegral_mono' hSm hslice).trans (lintegral_mono_set hS))).trans ?_
  rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr

private lemma exists_dyadic_bracket {ε L : ℝ} (hε0 : 0 < ε) (hεL : ε ≤ L) :
    ∃ N : ℕ, (2 : ℝ) ^ N * ε ≤ L ∧ L < (2 : ℝ) ^ (N + 1) * ε := by
  have hex : ∃ m : ℕ, L < (2 : ℝ) ^ m * ε := by
    obtain ⟨m, hm⟩ := exists_nat_gt (L / ε)
    have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    exact ⟨m, by linarith [(div_lt_iff₀ hε0).mp (hm.trans h2m)]⟩
  classical
  set m := Nat.find hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    have hspec : L < (2 : ℝ) ^ m * ε := Nat.find_spec hex
    rw [h0, pow_zero, one_mul] at hspec; linarith
  exact ⟨m - 1, not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)),
    by rw [Nat.sub_add_cancel hm_pos]; exact Nat.find_spec hex⟩

private lemma slice_W1_add_sigma_p_1d {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) {a₁ a₂ δ₁ δ₂ σ p η ε m β : ℝ}
    (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hσ0 : 0 < σ) (hp : 1 ≤ p)
    (hη1 : η < 1) (hη2 : η < 1 + σ - 1 / p) (hε0 : 0 < ε) (hεL : ε ≤ a₂ - a₁)
    (hβ_mem : β ∈ Icc δ₁ δ₂) (hsep : ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    ENNReal.ofReal (m * ε ^ (-η)) ≤
      ENNReal.ofReal (2 * (a₂ - a₁) ^ (1 - η - 1 / p)) *
          (∫⁻ x in Icc a₁ a₂, ‖fderiv ℝ u ⟨x, β⟩‖ₑ ^ p) ^ (1 / p) +
        ENNReal.ofReal (2 ^ σ * (a₂ - a₁) ^ (1 + σ - 1 / p - η) / (1 - 2 ^ (-(1 - η)))) *
          gagliardoSeminorm 1 σ p (Icc a₁ a₂) volume (fun x ↦ fderiv ℝ u ⟨x, β⟩ 1) := by
  set L := a₂ - a₁; have hL0 : 0 < L := hε0.trans_le hεL
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-(1 - η)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set C_top : ℝ := 2 * L ^ (1 - η - 1 / p)
  set C_sum : ℝ := 2 ^ σ * L ^ (1 + σ - 1 / p - η) / (1 - 2 ^ (-(1 - η)))
  have hCtop_pos : 0 < C_top := by dsimp [C_top]; positivity
  have hCsum_pos : 0 < C_sum := by dsimp [C_sum]; positivity
  obtain ⟨α, hα, hosc⟩ := hsep; let g : ℝ → ℝ := fun x ↦ fderiv ℝ u ⟨a₁ + x, β⟩ 1
  have hcont_fd : ContinuousOn (fun x : ℝ ↦ fderiv ℝ u ⟨a₁ + x, β⟩) (Icc 0 L) :=
    (continuousOn_slice_re ((hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hR)
      fun x hx ↦ ⟨hx, hβ_mem⟩).comp (continuous_const.add continuous_id).continuousOn
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hcont_fd
  have hLp_eq : ∫⁻ x in Icc 0 L, ‖fderiv ℝ u ⟨a₁ + x, β⟩‖ₑ ^ p =
      ∫⁻ x in Icc a₁ a₂, ‖fderiv ℝ u ⟨x, β⟩‖ₑ ^ p := by
    let e := MeasurableEquiv.addLeft a₁
    have hmp := (measurePreserving_add_left volume a₁).restrict_preimage_emb
      e.measurableEmbedding (Icc a₁ a₂)
    rw [preimage_add_left_Icc] at hmp
    simpa [e] using
      hmp.lintegral_comp_emb e.measurableEmbedding (fun x : ℝ ↦ ‖fderiv ℝ u ⟨x, β⟩‖ₑ ^ p)
  rw [← hLp_eq, ← show gagliardoSeminorm 1 σ p (Icc 0 L) volume g =
      gagliardoSeminorm 1 σ p (Icc a₁ a₂) volume (fun x ↦ fderiv ℝ u ⟨x, β⟩ 1) by
    simpa [g] using (gagliardoSeminorm_comp_add_left volume 1 σ p (Icc 0 L) a₁
      (fun x ↦ fderiv ℝ u ⟨x, β⟩ 1)).trans (by rw [image_add_left_Icc_zero])]
  set G := gagliardoSeminorm 1 σ p (Icc 0 L) volume g
  set Lp_g := (∫⁻ x in Icc 0 L, ‖fderiv ℝ u ⟨a₁ + x, β⟩‖ₑ ^ p) ^ (1 / p)
  by_cases hGtop : G = ∞
  · rw [hGtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCsum_pos).ne', add_top]; exact le_top
  by_cases hLptop : Lp_g = ∞
  · rw [hLptop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCtop_pos).ne', top_add]; exact le_top
  obtain ⟨N, hN_le, hN_gt⟩ := exists_dyadic_bracket hε0 hεL
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * ε
  let A : ℕ → ℝ := fun k ↦ (r k)⁻¹ * ∫ x in Icc 0 (r k), |g x|
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hr_le : ∀ k ≤ N, r k ≤ L := fun k hk ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) hε0.le).trans hN_le
  have hA0 : m * ε⁻¹ ≤ A 0 := by
    dsimp [A, r]; rw [pow_zero, one_mul, mul_comm,
      show ∫ x in Icc 0 ε, |g x| = ∫ x in Icc a₁ (a₁ + ε), |fderiv ℝ u ⟨x, β⟩ 1| by
        simpa [g, preimage_add_left_Icc] using (measurePreserving_add_left volume a₁
          ).setIntegral_preimage_emb (MeasurableEquiv.addLeft a₁).measurableEmbedding
          (fun x : ℝ ↦ |fderiv ℝ u ⟨x, β⟩ 1|) (Icc a₁ (a₁ + ε))]
    exact mul_le_mul_of_nonneg_left
      (le_integral_abs_deriv_slice hΩ hu hεL hR hβ_mem hα hosc) (inv_nonneg.mpr hε0.le)
  have hstep : ∀ k < N, |A k - A (k + 1)| ≤ 2 ^ σ * (r k) ^ (σ - 1 / p) * G.toReal := fun k hk ↦ by
    have hraw := abs_avg_sub_avg_le_gagliardo true hg_cont hσ0 hp (hr_pos (k + 1))
      (hr_le (k + 1) hk) (hr_pos k) (hr_pos (k + 1))
      (by dsimp [r]; rw [pow_succ]; linarith [hr_pos k]) le_rfl
    simp only [↓reduceIte] at hraw
    rw [show (r (k + 1)) ^ (σ + 1 / p) * (r k * r (k + 1)) ^ (-1 / p) =
        2 ^ σ * (r k) ^ (σ - 1 / p) by
      rw [show r (k + 1) = 2 * r k by dsimp [r]; rw [pow_succ]; ring,
        show r k * (2 * r k) = 2 * (r k) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
        Real.mul_rpow zero_le_two (hr_pos k).le,
        Real.mul_rpow zero_le_two (Real.rpow_nonneg (hr_pos k).le _), ← Real.rpow_mul (hr_pos k).le,
        mul_mul_mul_comm, ← Real.rpow_add zero_lt_two, ← Real.rpow_add (hr_pos k)]
      congr 2 <;> ring] at hraw
    exact toReal_le_of_ofReal_le_mul (abs_nonneg _) (by positivity) hGtop hraw
  have hAN : A N ≤ 2 * L ^ (-1 / p) * Lp_g.toReal := by
    have hhl := holder_lintegral_one_le (volume.restrict (Icc 0 L)) hp
      (by simpa only [ofReal_norm] using
        (hcont_fd.aestronglyMeasurable measurableSet_Icc).norm.aemeasurable.ennreal_ofReal)
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_rpow_of_pos hL0] at hhl
    have henn_N : ENNReal.ofReal (∫ x in Icc 0 (r N), |g x|) ≤
        ENNReal.ofReal (L ^ (1 - 1 / p)) * Lp_g := by
      rw [show (fun x ↦ |g x|) = fun x ↦ ‖g x‖ from rfl,
        ofReal_setIntegral_norm_Icc (hg_cont.mono (Icc_subset_Icc_right (hr_le N le_rfl)))]
      refine ((lintegral_mono_set (Icc_subset_Icc_right (hr_le N le_rfl))).trans
        (lintegral_mono fun x ↦ ?_)).trans hhl
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (by simpa using (fderiv ℝ u ⟨a₁ + x, β⟩).le_opNorm (1 : ℂ))
    have hinv_le : (r N)⁻¹ ≤ 2 * L⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (hr_pos N)]
      have hlo : L < 2 * r N := by dsimp [r]; rw [pow_succ] at hN_gt; linarith
      have := mul_le_mul_of_nonneg_left hlo.le (inv_nonneg.mpr hL0.le)
      field_simp [hL0.ne'] at this ⊢; linarith
    refine (mul_le_mul hinv_le (toReal_le_of_ofReal_le_mul
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _) (Real.rpow_nonneg hL0.le _)
      hLptop henn_N) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
      (by positivity)).trans_eq ?_
    rw [show (2 * L⁻¹) * (L ^ (1 - 1 / p) * Lp_g.toReal) =
        2 * (L⁻¹ * L ^ (1 - 1 / p)) * Lp_g.toReal by ring,
      ← Real.rpow_neg_one L, ← Real.rpow_add hL0]; congr 3; ring
  have hsum_bd : ε ^ (1 - η) * ∑ k ∈ Finset.range N, 2 ^ σ * (r k) ^ (σ - 1 / p) ≤ C_sum := by
    have hterm : ∀ k ∈ Finset.range N, ε ^ (1 - η) * (r k) ^ (σ - 1 / p) ≤
        L ^ (1 + σ - 1 / p - η) * ((2 : ℝ) ^ (-(1 - η))) ^ k := fun k hk ↦ by
      rw [show ε ^ (1 - η) * (r k) ^ (σ - 1 / p) =
          (r k) ^ (1 + σ - 1 / p - η) * ((2 : ℝ) ^ (-(1 - η))) ^ k by
        dsimp [r]; rw [Real.mul_rpow (pow_nonneg zero_le_two k) hε0.le,
          Real.mul_rpow (pow_nonneg zero_le_two k) hε0.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - η))) k, ← Real.rpow_mul zero_le_two,
          mul_left_comm (ε ^ (1 - η)), ← Real.rpow_add hε0,
          show (1 - η) + (σ - 1 / p) = 1 + σ - 1 / p - η by ring,
          mul_right_comm ((2 : ℝ) ^ _), ← Real.rpow_add zero_lt_two]; congr 2; ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hr_pos k).le
        (hr_le k (Finset.mem_range.mp hk).le) (by linarith)) (by positivity)
    rw [show ε ^ (1 - η) * ∑ k ∈ Finset.range N, 2 ^ σ * (r k) ^ (σ - 1 / p) =
        2 ^ σ * ∑ k ∈ Finset.range N, (ε ^ (1 - η) * (r k) ^ (σ - 1 / p)) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    refine ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans_eq
      (Finset.mul_sum _ _ _).symm) (by positivity)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (geom_sum_rpow_neg_le (sub_pos.mpr hη1) N) (by positivity))
      (by positivity))).trans_eq (by dsimp [C_sum]; ring)
  rw [← ENNReal.ofReal_toReal hLptop, ← ENNReal.ofReal_toReal hGtop,
    ← ENNReal.ofReal_mul hCtop_pos.le, ← ENNReal.ofReal_mul hCsum_pos.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htel : m * ε⁻¹ ≤ A N + ∑ k ∈ Finset.range N, |A k - A (k + 1)| := by
    linarith [hA0, le_abs_self (A 0 - A N), abs_sub_le_sum_consecutive A N]
  have hsum_step : ∑ k ∈ Finset.range N, |A k - A (k + 1)| ≤
      (∑ k ∈ Finset.range N, 2 ^ σ * (r k) ^ (σ - 1 / p)) * G.toReal := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  rw [show m * ε ^ (-η) = ε ^ (1 - η) * (m * ε⁻¹) by
    rw [mul_left_comm, ← Real.rpow_neg_one ε, ← Real.rpow_add hε0]; congr 2; ring]
  refine (mul_le_mul_of_nonneg_left (htel.trans (add_le_add hAN hsum_step)) (by positivity)
    ).trans ?_
  rw [mul_add, ← mul_assoc (ε ^ (1 - η)) (2 * L ^ (-1 / p)) Lp_g.toReal,
    ← mul_assoc (ε ^ (1 - η)) _ G.toReal]
  refine add_le_add (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hε0.le hεL (by linarith)) (by positivity)).trans_eq (by
    dsimp [C_top]; rw [mul_comm (L ^ (1 - η)), mul_assoc, ← Real.rpow_add hL0]; congr 2; ring))
    ENNReal.toReal_nonneg) (mul_le_mul_of_nonneg_right hsum_bd ENNReal.toReal_nonneg)

/-- Explicit positive constant $c(L, \sigma, p, \eta)$ in `strip_W1_add_sigma_p_lower`. -/
@[expose] def stripW1AddSigmaPConst (L σ p η : ℝ) : ℝ :=
  (2 ^ (1 - 1 / p) * max (2 * L ^ (1 - η - 1 / p))
    (2 ^ σ * L ^ (1 + σ - 1 / p - η) / (1 - 2 ^ (-(1 - η))) * 2 ^ ((p + 1 + σ * p) / p)))⁻¹

/-- Unfolding of `stripW1AddSigmaPConst`. -/
theorem stripW1AddSigmaPConst_def (L σ p η : ℝ) :
    stripW1AddSigmaPConst L σ p η =
      (2 ^ (1 - 1 / p) * max (2 * L ^ (1 - η - 1 / p))
        (2 ^ σ * L ^ (1 + σ - 1 / p - η) / (1 - 2 ^ (-(1 - η))) *
          2 ^ ((p + 1 + σ * p) / p)))⁻¹ := rfl

/-- Positivity of `stripW1AddSigmaPConst` for $L > 0$ and $\eta < 1$. -/
theorem stripW1AddSigmaPConst_pos {L σ p η : ℝ} (hL0 : 0 < L) (hη1 : η < 1) :
    0 < stripW1AddSigmaPConst L σ p η := by
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-(1 - η)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  exact inv_pos.mpr (mul_pos (by positivity) (lt_max_of_lt_right (by positivity)))

/-- **Fractional $W^{1+\sigma, p}$ ($\sigma > 0$, $1 \le p < \infty$) Strip Lower Bound**.
For $\eta < \min(1 + \sigma - 1/p, 1)$, $u \in C^1(\Omega)$ with measurable $\partial_1 u$, on open
$\Omega \supseteq R = [a_1, a_2] \times [\delta_1, \delta_2]$
($0 < a_2 - a_1 \le (\delta_2 - \delta_1)/2$), measurable
$S \subseteq [\delta_1, (\delta_1 + \delta_2)/2]$, $0 < \varepsilon \le a_2 - a_1$, and $m > 0$
with horizontal separation $\ge m$ on every slice $\beta \in S$,
`stripW1AddSigmaPConst (a₂ - a₁) σ p η` $\cdot \, m \, |S|^{1/p} \, \varepsilon^{-\eta} \le
\|\mathrm{D} u\|_{L^p(\Omega)} + [\partial_1 u]_{W^{\sigma, p}(\Omega)}$. -/
theorem strip_W1_add_sigma_p_lower {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (hg_meas : Measurable (fun z : ℂ ↦ fderiv ℝ u z 1))
    {a₁ a₂ δ₁ δ₂ σ p η ε m : ℝ} (hL : a₂ - a₁ ≤ (δ₂ - δ₁) / 2)
    (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hσ0 : 0 < σ) (hp : 1 ≤ p)
    (hη1 : η < 1) (hη2 : η < 1 + σ - 1 / p) (hε0 : 0 < ε) (hεL : ε ≤ a₂ - a₁) (hm : 0 < m)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc δ₁ ((δ₁ + δ₂) / 2))
    (hsep : ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    ENNReal.ofReal
        (stripW1AddSigmaPConst (a₂ - a₁) σ p η * m * (volume S).toReal ^ (1 / p) * ε ^ (-η)) ≤
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict Ω) +
        gagliardoSeminorm 2 σ p Ω volume (fun z ↦ fderiv ℝ u z 1) := by
  set L := a₂ - a₁; have hL0 : 0 < L := hε0.trans_le hεL; have ha : a₁ < a₂ := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hmid_le : (δ₁ + δ₂) / 2 ≤ δ₂ := by linarith
  have hfd_cont := (hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hR
  set C_top : ℝ := 2 * L ^ (1 - η - 1 / p)
  set C_sum : ℝ := 2 ^ σ * L ^ (1 + σ - 1 / p - η) / (1 - 2 ^ (-(1 - η)))
  set C_slice : ℝ := 2 ^ ((p + 1 + σ * p) / p); set M := max C_top (C_sum * C_slice)
  set K : ℝ := 2 ^ (1 - 1 / p) * M
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-(1 - η)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hCtop_pos : 0 < C_top := by dsimp [C_top]; positivity
  have hCsum_pos : 0 < C_sum := by dsimp [C_sum]; positivity
  have hCsl_pos : 0 < C_slice := by dsimp [C_slice]; positivity
  have hM_pos : 0 < M := lt_max_of_lt_left hCtop_pos
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hm_top : AEMeasurable (fun β : ℝ ↦ ENNReal.ofReal C_top ^ p *
      ∫⁻ x in Icc a₁ a₂, ‖fderiv ℝ u ⟨x, β⟩‖ₑ ^ p) (volume.restrict (Icc δ₁ ((δ₁ + δ₂) / 2))) :=
    (((aemeasurable_strip_enorm_rpow (p := p) hfd_cont).lintegral_prod_left').mono_measure
      (Measure.restrict_mono (Icc_subset_Icc_right hmid_le) le_rfl)).const_mul _
  have hpt_p : ∀ β ∈ S, ENNReal.ofReal (m * ε ^ (-η)) ^ p ≤ ENNReal.ofReal (2 ^ (p - 1)) *
      (ENNReal.ofReal C_top ^ p * (∫⁻ x in Icc a₁ a₂, ‖fderiv ℝ u ⟨x, β⟩‖ₑ ^ p) +
        ENNReal.ofReal C_sum ^ p *
          (gagliardoSeminorm 1 σ p (Icc a₁ a₂) volume (fun x ↦ fderiv ℝ u ⟨x, β⟩ 1)) ^ p) :=
    fun β hβ ↦ (ENNReal.rpow_le_rpow (slice_W1_add_sigma_p_1d hΩ hu hR hσ0 hp hη1 hη2 hε0 hεL
      (Icc_subset_Icc_right hmid_le (hS hβ)) (hsep β hβ)) hp0.le).trans
      ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans_eq (by
        rw [show (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ENNReal.ofReal_rpow_of_pos zero_lt_two],
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]))
  have hint_p : ENNReal.ofReal (m * ε ^ (-η)) ^ p * volume S ≤ ENNReal.ofReal (2 ^ (p - 1)) *
      (ENNReal.ofReal (C_top ^ p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict Ω) ^ p +
        ENNReal.ofReal ((C_sum * C_slice) ^ p) *
          gagliardoSeminorm 2 σ p Ω volume (fun z ↦ fderiv ℝ u z 1) ^ p) := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    refine ((setLIntegral_mono' hSm hpt_p).trans (lintegral_mono_set hS)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm_top,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
    refine mul_le_mul_right (add_le_add ?_ ?_) _
    · rw [ENNReal.ofReal_rpow_of_pos hCtop_pos]
      exact mul_le_mul_right ((lintegral_mono_set (Icc_subset_Icc_right hmid_le)).trans
        (lintegral_strip_rpow_le_eLpNorm hp0 hR hfd_cont)) _
    · refine (mul_le_mul_right ((lintegral_horizontal_gagliardo_le hg_meas ha hL hσ0 hp).trans
        (mul_le_mul_right (ENNReal.rpow_le_rpow
          (gagliardoSeminorm_mono_set 2 hp0 hR volume _) hp0.le) _)) _).trans_eq ?_
      rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hCsum_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hCsum_pos.le _),
        Real.mul_rpow hCsum_pos.le hCsl_pos.le, show C_slice ^ p = 2 ^ (p + 1 + σ * p) by
          dsimp [C_slice]; rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp [hp0.ne']]
  refine le_trans (le_of_eq ?_) (ennreal_rpow_inv_p_extract (a := m * ε ^ (-η)) (by positivity)
    hK_pos hp0 (volume_ne_top_of_subset_Icc hS) (hint_p.trans ?_))
  · congr 1; dsimp [stripW1AddSigmaPConst, K, M, C_top, C_sum, C_slice, L]; ring
  have hadd_p := (ENNReal.rpow_inv_le_iff hp0).mp (one_div p ▸ ENNReal.rpow_add_rpow_le_add
    (eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict Ω))
    (gagliardoSeminorm 2 σ p Ω volume (fun z ↦ fderiv ℝ u z 1)) hp)
  rw [ENNReal.ofReal_rpow_of_pos hK_pos, show K ^ p = 2 ^ (p - 1) * M ^ p by
      dsimp [K]; rw [Real.mul_rpow (by positivity) hM_pos.le, ← Real.rpow_mul zero_le_two]
      congr 2; field_simp [hp0.ne'], ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul_right ((add_le_add ?_ ?_).trans ((mul_add _ _ _).symm.trans_le
    (mul_le_mul_right hadd_p _))) _ <;>
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
      (by first | exact le_max_left _ _ | exact le_max_right _ _) hp0.le)) _

/-- **Bridge to `TauCeti.Wkp`**: yields $m |S|^{1/p} \varepsilon^{-(1 - 1/p)} \le \|w\|$
($k \ge 1, p > 1$) and $((a_2 - a_1)^{-1} + 1)^{-1} m |S| \varepsilon^{-1} \le \|w\|$
($k \ge 2, p = 1$). -/
theorem strip_Wkp_norm_lower {Ω : TopologicalSpace.Opens ℂ} {k : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (w : TauCeti.Wkp (volume : Measure ℂ) Ω (ENNReal.ofReal p) k)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ k u Ω)
    (hw : (TauCeti.Wkp.value k w : ℂ → ℝ) =ᵐ[volume.restrict Ω] u)
    {a₁ a₂ δ₁ δ₂ ε m : ℝ} (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hε0 : 0 < ε)
    (hεL : ε ≤ a₂ - a₁) (hm : 0 < m)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc δ₁ δ₂)
    (hsep : ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    (1 ≤ k → 1 < p → m * (volume S).toReal ^ (1 / p) * ε ^ (-(1 - 1 / p)) ≤ ‖w‖) ∧
      (2 ≤ k → p = 1 → ((a₂ - a₁)⁻¹ + 1)⁻¹ * (m * (volume S).toReal * ε⁻¹) ≤ ‖w‖) := by
  have hL0 : 0 < a₂ - a₁ := hε0.trans_le hεL
  refine ⟨fun hk hp ↦ ?_, fun hk hp ↦ ?_⟩
  · have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by exact_mod_cast hk)
    have h1 := strip_W1p_grad_lower Ω.isOpen hu1 hR hp hε0 hεL hm hSm hS hsep
    rw [eLpNorm_fderiv_eq_iteratedFDeriv Ω.isOpen hu1] at h1
    have htr := ENNReal.toReal_mono
      (TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn k w hu hw 1 hk).eLpNorm_lt_top.ne h1
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    exact htr.trans (by
      simpa only [lpNorm] using TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k w hu hw 1 hk)
  · subst hp; have hu2 : ContDiffOn ℝ 2 u Ω := hu.of_le (by exact_mod_cast hk)
    have h21 := strip_W21_grad_lower Ω.isOpen hu2 hR hε0 hεL hm hSm hS hsep
    rw [eLpNorm_fderiv_eq_iteratedFDeriv Ω.isOpen (hu2.of_le (by norm_num))] at h21
    have hle1 := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k w hu hw 1 (by omega)
    have hle2 := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k w hu hw 2 hk
    have hm1 := (TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn k w hu hw 1 (by omega)
      ).eLpNorm_lt_top.ne
    have hm2 := (TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn k w hu hw 2 hk).eLpNorm_lt_top.ne
    simp only [ENNReal.ofReal_one, lpNorm] at hle1 hle2 hm1 hm2
    have hmul_ne := ENNReal.mul_ne_top (a := ENNReal.ofReal (a₂ - a₁)⁻¹) ENNReal.ofReal_ne_top hm1
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmul_ne, hm2⟩) h21
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hmul_ne hm2,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hL0.le)]

/-- **Bridge to `TauCeti.W1p` ($1 < p < \infty$)**:
$m \, |S|^{1/p} \, \varepsilon^{-(1 - 1/p)} \le \|w\|_{W^{1,p}(\Omega)}$. -/
theorem strip_W1p_norm_lower {Ω : TopologicalSpace.Opens ℂ} {p : ℝ} (hp : 1 < p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (w : TauCeti.W1p (volume : Measure ℂ) Ω (ENNReal.ofReal p))
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hw : (TauCeti.W1p.value w : ℂ → ℝ) =ᵐ[volume.restrict Ω] u)
    {a₁ a₂ δ₁ δ₂ ε m : ℝ} (hR : stripRect a₁ a₂ δ₁ δ₂ ⊆ Ω) (hε0 : 0 < ε)
    (hεL : ε ≤ a₂ - a₁) (hm : 0 < m)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc δ₁ δ₂)
    (hsep : ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩|) :
    m * (volume S).toReal ^ (1 / p) * ε ^ (-(1 - 1 / p)) ≤ ‖w‖ :=
  (strip_Wkp_norm_lower (k := 1) (w : TauCeti.Wkp (volume : Measure ℂ) Ω (ENNReal.ofReal p) 1) hu
    (TauCeti.Wkp.value_one (w : TauCeti.Wkp _ Ω _ 1) ▸ hw) hR hε0 hεL hm hSm hS hsep).1 le_rfl hp

/-! ### 6. Critical-borderline sharpness and non-vacuity checks -/

/-- 1D piecewise-linear ramp function $\min(\max(x / \varepsilon, 0), 1)$. -/
@[expose] def ramp1D (ε x : ℝ) : ℝ := min (max (x / ε) 0) 1

/-- Unfolding of `ramp1D`. -/
theorem ramp1D_def (ε x : ℝ) : ramp1D ε x = min (max (x / ε) 0) 1 := rfl

/-- 2D horizontal ramp function $z \mapsto \min(\max(\mathrm{Re}(z) / \varepsilon, 0), 1)$. -/
@[expose] def ramp2D (ε : ℝ) (z : ℂ) : ℝ := ramp1D ε z.re

/-- Unfolding of `ramp2D`. -/
theorem ramp2D_def (ε : ℝ) (z : ℂ) : ramp2D ε z = ramp1D ε z.re := rfl

/-- Continuity of `ramp1D`. -/
theorem continuous_ramp1D (ε : ℝ) : Continuous (ramp1D ε) :=
  ((continuous_id.div_const ε).max continuous_const).min continuous_const

/-- Continuity of `ramp2D`. -/
theorem continuous_ramp2D (ε : ℝ) : Continuous (ramp2D ε) :=
  (continuous_ramp1D ε).comp Complex.continuous_re

/-- **Critical-Borderline Sharpness ($s = 1, p = 1$)**: $\int_0^L |(r_\varepsilon)'(x)|\,dx = 1$
for all $0 < \varepsilon \le L$, showing that $s p > 1$ is sharp. -/
theorem integral_abs_deriv_ramp1D {ε L : ℝ} (hε0 : 0 < ε) (hεL : ε ≤ L) :
    ∫ x in Icc 0 L, |deriv (ramp1D ε) x| = 1 := by
  have hae : (fun x : ℝ ↦ |deriv (ramp1D ε) x|) =ᵐ[volume.restrict (Icc 0 L)]
      (Ioo 0 ε).indicator (fun _ ↦ ε⁻¹) := by
    have hmem : ∀ᵐ x ∂volume.restrict (Icc 0 L), x ∈ Icc 0 L ∧ x ∉ ({0, ε, L} : Set ℝ) :=
      (ae_restrict_mem measurableSet_Icc).and (by
        rw [ae_iff]; simp only [not_not]; rw [Measure.restrict_apply (by measurability)]
        exact measure_mono_null inter_subset_left
          ((by simp : ({0, ε, L} : Set ℝ).Finite).measure_zero volume))
    filter_upwards [hmem] with x ⟨hx, hnot⟩
    by_cases hlt : x < ε
    · have hmem' : x ∈ Ioo 0 ε :=
        ⟨lt_of_le_of_ne hx.1 fun (h : 0 = x) ↦ hnot (by simp [h.symm]), hlt⟩
      have hloc : ramp1D ε =ᶠ[nhds x] fun t : ℝ ↦ t / ε :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem') fun t ht ↦ by
          simp [ramp1D_def, max_eq_left (div_nonneg ht.1.le hε0.le),
            min_eq_left ((div_le_one hε0).mpr ht.2.le)]
      rw [Set.indicator_of_mem hmem', hloc.deriv_eq]
      simp [div_eq_mul_inv, abs_of_pos (inv_pos.mpr hε0)]
    · have hgt : x ∈ Ioi ε :=
        lt_of_le_of_ne (not_lt.mp hlt) fun (h : ε = x) ↦ hnot (by simp [h.symm])
      have hloc : ramp1D ε =ᶠ[nhds x] fun _ : ℝ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht ↦ by
          have ht1 : 1 ≤ t / ε := (one_le_div hε0).mpr ht.le
          simp [ramp1D_def, max_eq_left (zero_le_one.trans ht1), min_eq_right ht1]
      rw [Set.indicator_of_notMem (show x ∉ Ioo 0 ε from fun h ↦ hlt h.2),
        hloc.deriv_eq, deriv_const, abs_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, Measure.restrict_restrict
    measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hεL)),
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hε0.le, mul_inv_cancel₀ hε0.ne']

-- Non-vacuity check: for any `a₁`, `ε > 0`, `m > 0`, and `S`, the scaled shifted ramp
-- satisfies continuity, measurability, and the horizontal level-set separation hypothesis.
example {a₁ ε m : ℝ} (hε0 : 0 < ε) (hm : 0 < m) (S : Set ℝ) :
    ∃ u : ℂ → ℝ, Continuous u ∧ Measurable u ∧
      ∀ β ∈ S, ∃ α ∈ Ioo a₁ (a₁ + ε), m ≤ |u ⟨α, β⟩ - u ⟨a₁, β⟩| := by
  have hc : Continuous fun z : ℂ ↦ m * ramp1D (ε / 2) (z.re - a₁) :=
    continuous_const.mul ((continuous_ramp1D _).comp (Complex.continuous_re.sub continuous_const))
  refine ⟨fun z ↦ m * ramp1D (ε / 2) (z.re - a₁), hc, hc.measurable, fun _ _ ↦
    ⟨a₁ + ε / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
  simp [ramp1D_def, div_self (half_pos hε0).ne', abs_of_pos hm]

end PaperLib.Analysis.Sobolev
end
