module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceKernel
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.MultiplierKernel
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-Space Boundary-Layer Operators on $L^q((0, \infty) \times \mathbb{R}^2)$

Bounded linear extensions `blOp` of Hardy–Mihlin boundary-layer kernels `blTest` to
$L^q(\mu_{\mathrm{half}}; \mathbb{C})$ ($1 < q < \infty$), together with algebraic closure,
transpose duality `blOp_duality`, $L^q$–$L^r$ compatibility `blOp_compat`, and tangential and
normal weak derivative formulas.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace SchwartzMap FourierTransform
  Distributions LineDeriv

/-! ### Section 1: Hardy–Mihlin Symbol Predicate and `blOp` Extension -/

section SymbolAndExtension

/-- Uniform order-$2$ Mihlin regularity and $(x + y)^{-1}$ Hardy decay on $(0, \infty)^2 \times
(\mathbb{R}^2 \setminus \{0\})$ for a half-space boundary-layer symbol family `m x y ξ'`. -/
@[expose] def IsHardyMihlinSymbol (m : ℝ → ℝ → Euc2 → ℂ) (A : ℝ≥0) : Prop :=
  (∀ x > 0, ∀ y > 0, ContDiffOn ℝ ∞ (m x y) {0}ᶜ) ∧
  (∀ x > 0, ∀ y > 0, ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 →
    ‖iteratedFDeriv ℝ k (m x y) ξ'‖ ≤ (A / (x + y)) / ‖ξ'‖ ^ k) ∧
  ContinuousOn (fun p : (ℝ × ℝ) × Euc2 ↦ m p.1.1 p.1.2 p.2)
    ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set Euc2))

/-- Bilinear transpose symbol `(x, y, ξ') ↦ m y x (-ξ')` paired with `blOp` via Fubini duality. -/
@[expose] def blTranspose (m : ℝ → ℝ → Euc2 → ℂ) (x y : ℝ) (ξ' : Euc2) : ℂ := m y x (-ξ')
@[simp] lemma blTranspose_apply (m : ℝ → ℝ → Euc2 → ℂ) (x y : ℝ) (ξ' : Euc2) :
    blTranspose m x y ξ' = m y x (-ξ') := rfl
lemma isHardyMihlinSymbol_zero : IsHardyMihlinSymbol (fun _ _ _ ↦ (0 : ℂ)) 0 :=
  ⟨fun _ _ _ _ ↦ contDiffOn_const, fun _ _ _ _ _ _ _ _ ↦ by simp, continuousOn_const⟩

lemma IsHardyMihlinSymbol.add {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (h₁ : IsHardyMihlinSymbol m₁ A₁) (h₂ : IsHardyMihlinSymbol m₂ A₂) :
    IsHardyMihlinSymbol (fun x y ξ' ↦ m₁ x y ξ' + m₂ x y ξ') (A₁ + A₂) := by
  refine ⟨fun x hx y hy ↦ (h₁.1 x hx y hy).add (h₂.1 x hx y hy),
    fun x hx y hy k hk ξ' hξ' ↦ ?_, h₁.2.2.add h₂.2.2⟩
  have hc₁ : ContDiffAt ℝ k (m₁ x y) ξ' :=
    ((h₁.1 x hx y hy).contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
  have hc₂ : ContDiffAt ℝ k (m₂ x y) ξ' :=
    ((h₂.1 x hx y hy).contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
  have hadd : iteratedFDeriv ℝ k (fun ξ ↦ m₁ x y ξ + m₂ x y ξ) ξ' =
      iteratedFDeriv ℝ k (m₁ x y) ξ' + iteratedFDeriv ℝ k (m₂ x y) ξ' :=
    iteratedFDeriv_add_apply hc₁ hc₂
  rw [hadd]
  refine (norm_add_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ k (m₁ x y) ξ'‖ + ‖iteratedFDeriv ℝ k (m₂ x y) ξ'‖
      ≤ (A₁ / (x + y)) / ‖ξ'‖ ^ k + (A₂ / (x + y)) / ‖ξ'‖ ^ k :=
        add_le_add (h₁.2.1 x hx y hy k hk ξ' hξ') (h₂.2.1 x hx y hy k hk ξ' hξ')
    _ = (((A₁ + A₂ : ℝ≥0) : ℝ) / (x + y)) / ‖ξ'‖ ^ k := by push_cast; ring

lemma IsHardyMihlinSymbol.smul (c : ℂ) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) :
    IsHardyMihlinSymbol (fun x y ξ' ↦ c * m x y ξ') (‖c‖₊ * A) := by
  refine ⟨fun x hx y hy ↦ contDiffOn_const.mul (hm.1 x hx y hy),
    fun x hx y hy k hk ξ' hξ' ↦ ?_, continuousOn_const.mul hm.2.2⟩
  have hc : ContDiffAt ℝ k (m x y) ξ' :=
    ((hm.1 x hx y hy).contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
  have hsm : iteratedFDeriv ℝ k (fun ξ ↦ c * m x y ξ) ξ' =
      c • iteratedFDeriv ℝ k (m x y) ξ' := by
    change iteratedFDeriv ℝ k (c • m x y) ξ' = c • iteratedFDeriv ℝ k (m x y) ξ'
    exact iteratedFDeriv_const_smul_apply (f := m x y) (a := c) hc
  rw [hsm, norm_smul]
  calc ‖c‖ * ‖iteratedFDeriv ℝ k (m x y) ξ'‖
      ≤ ‖c‖ * ((A / (x + y)) / ‖ξ'‖ ^ k) :=
        mul_le_mul_of_nonneg_left (hm.2.1 x hx y hy k hk ξ' hξ') (norm_nonneg c)
    _ = (((‖c‖₊ * A : ℝ≥0) : ℝ) / (x + y)) / ‖ξ'‖ ^ k := by
        simp only [NNReal.coe_mul, coe_nnNorm]; ring

lemma IsHardyMihlinSymbol.neg {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) :
    IsHardyMihlinSymbol (fun x y ξ' ↦ -m x y ξ') A := by
  have h := hm.smul (-1 : ℂ)
  have heq : (fun x y ξ' ↦ (-1 : ℂ) * m x y ξ') = (fun x y ξ' ↦ -m x y ξ') := by
    ext x y ξ'; ring
  simpa [heq] using h

lemma IsHardyMihlinSymbol.sub {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (h₁ : IsHardyMihlinSymbol m₁ A₁) (h₂ : IsHardyMihlinSymbol m₂ A₂) :
    IsHardyMihlinSymbol (fun x y ξ' ↦ m₁ x y ξ' - m₂ x y ξ') (A₁ + A₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

lemma IsHardyMihlinSymbol.congr {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m₁ A)
    (heq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → m₁ x y ξ' = m₂ x y ξ') :
    IsHardyMihlinSymbol m₂ A := by
  refine ⟨fun x hx y hy ↦ (hm.1 x hx y hy).congr fun ξ' hξ' ↦ (heq x hx y hy ξ' hξ').symm,
    fun x hx y hy k hk ξ' hξ' ↦ ?_,
    hm.2.2.congr fun p hp ↦ (heq p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2).symm⟩
  have hev : m₂ x y =ᶠ[𝓝 ξ'] m₁ x y :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ')
      fun ζ hζ ↦ (heq x hx y hy ζ hζ).symm
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hm.2.1 x hx y hy k hk ξ' hξ'

lemma IsHardyMihlinSymbol.transpose {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) : IsHardyMihlinSymbol (blTranspose m) A := by
  refine ⟨fun x hx y hy ↦ (hm.1 y hy x hx).comp contDiff_neg.contDiffOn
    fun ξ' hξ' ↦ neg_ne_zero.mpr hξ', fun x hx y hy k hk ξ' hξ' ↦ ?_, ?_⟩
  · have hcomp : blTranspose m x y = m y x ∘ LinearIsometryEquiv.neg ℝ := rfl
    rw [hcomp, (LinearIsometryEquiv.neg ℝ).norm_iteratedFDeriv_comp_right (m y x) ξ' k]
    have hbd := hm.2.1 y hy x hx k hk (-ξ') (neg_ne_zero.mpr hξ')
    have hneg_app : (LinearIsometryEquiv.neg ℝ) ξ' = -ξ' := rfl
    rw [hneg_app]
    simpa only [norm_neg, add_comm y x] using hbd
  · have hmap : ContinuousOn (fun p : (ℝ × ℝ) × Euc2 ↦ ((p.1.2, p.1.1), -p.2))
        ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set Euc2)) :=
      ((continuousOn_snd.comp continuousOn_fst (mapsTo_univ _ _)).prodMk
        (continuousOn_fst.comp continuousOn_fst (mapsTo_univ _ _))).prodMk continuousOn_snd.neg
    exact hm.2.2.comp hmap fun p hp ↦ ⟨⟨hp.1.2, hp.1.1⟩, neg_ne_zero.mpr hp.2⟩

private lemma ofReal_q_gt_one_op {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma finrank_euclid2_lt_op : Module.finrank ℝ Euc2 < 2 * 2 := by
  rw [finrank_euclideanSpace_fin]; norm_num

private lemma norm_exp_two_pi_I_inner_op (x' ξ' : Euc2) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)).re = 0 by simp,
    Real.exp_zero]

private lemma blTest_inner_integrable {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (φ : 𝓓(halfProdOpen Euc2, ℂ)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (x' : Euc2) :
    Integrable (fun ξ' : Euc2 ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m x y ξ' *
        𝓕 (sliceTest φ y) ξ') volume := by
  obtain ⟨_, _, Cφ, _, _, hCφ0, _, _, hdecay⟩ := sliceTest_fourier_decay 2 φ
  have hm_aesm : AEStronglyMeasurable (m x y) (volume : Measure Euc2) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set Euc2))
      (Measure.ae_ne (volume : Measure Euc2) 0)]
    exact (hm.1 x hx y hy).continuousOn.aestronglyMeasurable isOpen_compl_singleton.measurableSet
  have hdom : Integrable (fun ξ' : Euc2 ↦
      ((A : ℝ) / (x + y) * Cφ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_norm_sq_pow finrank_euclid2_lt_op).const_mul _
  refine hdom.mono' ?_ ?_
  · have h1 : Continuous (fun ξ' : Euc2 ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))) := by fun_prop
    exact (h1.aestronglyMeasurable.mul hm_aesm).mul
      (𝓕 (sliceTest φ y)).continuous.aestronglyMeasurable
  · filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
    rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner_op, one_mul]
    have hm0 : ‖m x y ξ'‖ ≤ (A : ℝ) / (x + y) := by
      simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
        hm.2.1 x hx y hy 0 (by omega) ξ' hξ'
    calc ‖m x y ξ'‖ * ‖𝓕 (sliceTest φ y) ξ'‖
        ≤ ((A : ℝ) / (x + y)) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 2) :=
          mul_le_mul hm0 (hdecay y ξ') (norm_nonneg _) (by positivity)
      _ = ((A : ℝ) / (x + y) * Cφ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by ring

private lemma blTest_outer_integrable {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (φ : 𝓓(halfProdOpen Euc2, ℂ)) {x : ℝ}
    (hx : 0 < x) (x' : Euc2) :
    IntegrableOn (fun y : ℝ ↦ ∫ ξ' : Euc2,
      Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m x y ξ' *
        𝓕 (sliceTest φ y) ξ') (Ioi (0 : ℝ)) volume := by
  obtain ⟨δ, R, Cφ, hδ, hδR, hCφ0, _, hzero, hdecay⟩ := sliceTest_fourier_decay 2 φ
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have hind : (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ∫ ξ' : Euc2,
      Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m x y ξ' *
        𝓕 (sliceTest φ y) ξ') =
      (Icc δ R).indicator (fun y : ℝ ↦ ∫ ξ' : Euc2,
      Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m x y ξ' *
        𝓕 (sliceTest φ y) ξ') := funext fun y ↦ by
    by_cases hy : y ∈ Icc δ R
    · rw [indicator_of_mem hy, indicator_of_mem (lt_of_lt_of_le hδ hy.1)]
    · rw [indicator_of_notMem hy]
      by_cases hy0 : y ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hy0, hzero y hy, FourierTransform.fourier_zero]
        simp
      · rw [indicator_of_notMem hy0]
  rw [hind, integrable_indicator_iff measurableSet_Icc]
  have hcont : ContinuousOn (fun y : ℝ ↦ ∫ ξ' : Euc2,
      Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * m x y ξ' *
        𝓕 (sliceTest φ y) ξ') (Icc δ R) := by
    intro y₀ hy₀
    refine continuousWithinAt_of_dominated
      (bound := fun ξ' : Euc2 ↦ ((A : ℝ) / δ * Cφ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹) ?_ ?_
      ((integrable_inv_one_add_norm_sq_pow finrank_euclid2_lt_op).const_mul _) ?_
    · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
      exact (blTest_inner_integrable hm φ hx (lt_of_lt_of_le hδ hy.1) x').aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
      filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
      rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner_op, one_mul]
      have hy0' : 0 < y := lt_of_lt_of_le hδ hy.1
      have hm0 : ‖m x y ξ'‖ ≤ (A : ℝ) / δ := by
        have h1 : ‖m x y ξ'‖ ≤ (A : ℝ) / (x + y) := by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
            hm.2.1 x hx y hy0' 0 (by omega) ξ' hξ'
        exact h1.trans (div_le_div_of_nonneg_left A.coe_nonneg hδ (by linarith [hx, hy.1]))
      calc ‖m x y ξ'‖ * ‖𝓕 (sliceTest φ y) ξ'‖
          ≤ ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 2) :=
            mul_le_mul hm0 (hdecay y ξ') (norm_nonneg _) (by positivity)
        _ = ((A : ℝ) / δ * Cφ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by ring
    · filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
      have hmap : ContinuousOn (fun y : ℝ ↦ ((x, y), ξ')) (Icc δ R) :=
        (continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const
      have hm_c : ContinuousWithinAt (fun y : ℝ ↦ m x y ξ') (Icc δ R) y₀ :=
        hm.2.2.comp hmap (fun y hy ↦ ⟨⟨hx, lt_of_lt_of_le hδ hy.1⟩, hξ'⟩) y₀ hy₀
      have hF_c : ContinuousWithinAt (fun y : ℝ ↦ 𝓕 (sliceTest φ y) ξ') (Icc δ R) y₀ :=
        ((continuous_fourier_sliceTest φ).comp
          (continuous_id.prodMk continuous_const)).continuousWithinAt
      exact (continuousWithinAt_const.mul hm_c).mul hF_c
  exact hcont.integrableOn_Icc

lemma blTest_add {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
    (φ ψ : 𝓓(halfProdOpen Euc2, ℂ)) {z : ℝ × Euc2} (hz : 0 < z.1) :
    blTest m (φ + ψ) z = blTest m φ z + blTest m ψ z := by
  simp only [blTest_apply]
  rw [← integral_add (blTest_outer_integrable hm φ hz z.2) (blTest_outer_integrable hm ψ hz z.2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [← integral_add (blTest_inner_integrable hm φ hz hy z.2)
    (blTest_inner_integrable hm ψ hz hy z.2)]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  simp only [sliceTest_add, FourierTransform.fourier_add, add_apply]; ring

lemma blTest_smul_real {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (_hm : IsHardyMihlinSymbol m A)
    (c : ℝ) (φ : 𝓓(halfProdOpen Euc2, ℂ)) (z : ℝ × Euc2) :
    blTest m (c • φ) z = c • blTest m φ z := by
  simp only [blTest_apply]
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  simp only [sliceTest_smul, FourierTransform.fourier_smul, smul_apply, Complex.real_smul]
  ring

lemma blTest_smul_complex {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (_hm : IsHardyMihlinSymbol m A)
    (c : ℂ) (φ : 𝓓(halfProdOpen Euc2, ℂ)) (z : ℝ × Euc2) :
    blTest m (c • φ) z = c * blTest m φ z := by
  simp only [blTest_apply]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  simp only [sliceTest_smul, FourierTransform.fourier_smul, smul_apply, smul_eq_mul]; ring

lemma blTest_zero_sym (φ : 𝓓(halfProdOpen Euc2, ℂ)) (z : ℝ × Euc2) :
    blTest (fun _ _ _ ↦ (0 : ℂ)) φ z = 0 := by
  simp only [blTest_apply, mul_zero, zero_mul, integral_zero]

lemma blTest_add_sym {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (h₁ : IsHardyMihlinSymbol m₁ A₁) (h₂ : IsHardyMihlinSymbol m₂ A₂)
    (φ : 𝓓(halfProdOpen Euc2, ℂ)) {z : ℝ × Euc2} (hz : 0 < z.1) :
    blTest (fun x y ξ' ↦ m₁ x y ξ' + m₂ x y ξ') φ z = blTest m₁ φ z + blTest m₂ φ z := by
  simp only [blTest_apply]
  rw [← integral_add (blTest_outer_integrable h₁ φ hz z.2) (blTest_outer_integrable h₂ φ hz z.2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [← integral_add (blTest_inner_integrable h₁ φ hz hy z.2)
    (blTest_inner_integrable h₂ φ hz hy z.2)]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ by ring)

lemma blTest_smul_sym (c : ℂ) (m : ℝ → ℝ → Euc2 → ℂ)
    (φ : 𝓓(halfProdOpen Euc2, ℂ)) (z : ℝ × Euc2) :
    blTest (fun x y ξ' ↦ c * m x y ξ') φ z = c * blTest m φ z := by
  simp only [blTest_apply]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ by ring)

lemma blTest_congr {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ}
    (heq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → m₁ x y ξ' = m₂ x y ξ')
    (φ : 𝓓(halfProdOpen Euc2, ℂ)) {z : ℝ × Euc2} (hz : 0 < z.1) :
    blTest m₁ φ z = blTest m₂ φ z := by
  simp only [blTest_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
  rw [heq z.1 hz y hy ξ' hξ']

private lemma ae_fst_pos_muHalf : ∀ᵐ z : ℝ × Euc2 ∂(μHalf Euc2), 0 < z.1 := by
  rw [μHalf_eq_restrict Euc2]
  exact (ae_restrict_mem (halfProdOpen Euc2).isOpen.measurableSet).mono
    fun z hz ↦ (mem_halfProdOpen_iff z).mp hz

private lemma blTest_memLp {q : ℝ} (hq : 1 < q) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (φ : 𝓓(halfProdOpen Euc2, ℂ)) :
    MemLp (blTest m φ) (ENNReal.ofReal q) (μHalf Euc2) :=
  ((blTest_memLp_and_lpNorm_le finrank_euclid2_lt_op hq).choose_spec.2
    hm.1 hm.2.1 hm.2.2 φ).1

private def blTestLinearMap {q : ℝ} (hq : 1 < q)
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A) :
    𝓓(halfProdOpen Euc2, ℂ) →ₗ[ℝ] Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) where
  toFun φ := (blTest_memLp hq hm φ).toLp (blTest m φ)
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(blTest_memLp hq hm (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add ((blTest_memLp hq hm φ).toLp _) ((blTest_memLp hq hm ψ).toLp _),
      (blTest_memLp hq hm φ).coeFn_toLp, (blTest_memLp hq hm ψ).coeFn_toLp,
      ae_fst_pos_muHalf] with z h1 h2 h3 h4 hz
    rw [h1, h2, Pi.add_apply, h3, h4, blTest_add hm φ ψ hz]
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [(blTest_memLp hq hm (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c ((blTest_memLp hq hm φ).toLp _),
      (blTest_memLp hq hm φ).coeFn_toLp] with z h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, blTest_smul_real hm c φ z]

private def blOpReal {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A) :
    Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) →L[ℝ] Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) :=
  (blTestLinearMap hq hm).extendOfNorm
    (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2)).toLinearMap

private lemma blOpReal_norm_bound {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
      (φ : 𝓓(halfProdOpen Euc2, ℂ)),
      ‖blTestLinearMap hq hm φ‖ ≤
        (C * (A : ℝ)) * ‖TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ‖ := by
  obtain ⟨C, hCpos, hC⟩ := blTest_memLp_and_lpNorm_le finrank_euclid2_lt_op hq
  refine ⟨C, hCpos, fun {m} {A} hm φ ↦ ?_⟩
  have h1 := (hC hm.1 hm.2.1 hm.2.2 φ).2
  have hmem := blTest_memLp hq hm φ
  change ‖hmem.toLp (blTest m φ)‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp, toReal_eLpNorm]
  rw [Lp.norm_def, eLpNorm_congr_ae (TestFunction.coeFn_ambientToLp (p := ENNReal.ofReal q)
    (ν := μHalf Euc2) φ), toReal_eLpNorm]
  exact h1

/-- Bounded $\mathbb{C}$-linear half-space boundary-layer operator on
$L^q(\mu_{\mathrm{half}}; \mathbb{C})$ ($1 < q < \infty$) extending `blTest m` from
$\mathcal{D}((0, \infty) \times \mathbb{R}^2; \mathbb{C})$. -/
def blOp {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A) :
    Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) →L[ℂ] Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) :=
  let T := blOpReal hq hm
  have hdense :
      DenseRange (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2)).toLinearMap :=
    denseRange_ambientToLp_halfProd ENNReal.ofReal_ne_top
  have hnorm : ∃ K : ℝ, ∀ φ : 𝓓(halfProdOpen Euc2, ℂ),
      ‖blTestLinearMap hq hm φ‖ ≤
        K * ‖TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ‖ := by
    obtain ⟨C, _, hC⟩ := blOpReal_norm_bound hq
    exact ⟨C * (A : ℝ), hC hm⟩
  have hT_test : ∀ φ : 𝓓(halfProdOpen Euc2, ℂ),
      T (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ) =
        blTestLinearMap hq hm φ := fun φ ↦
    LinearMap.extendOfNorm_eq hdense hnorm φ
  have hsmul : ∀ (c : ℂ) (f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2)),
      T (c • f) = c • T f := fun c ↦ by
    have hcont₁ : Continuous (fun f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) ↦ T (c • f)) :=
      T.continuous.comp (continuous_const_smul c)
    have hcont₂ : Continuous (fun f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) ↦ c • T f) :=
      (continuous_const_smul c).comp T.continuous
    refine fun f ↦ congrFun (hdense.equalizer hcont₁ hcont₂ (funext fun φ ↦ ?_)) f
    change T (c • TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ) =
      c • T (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ)
    rw [← ambientToLp_smul, hT_test, hT_test]
    apply Lp.ext
    filter_upwards [(blTest_memLp hq hm (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c (blTestLinearMap hq hm φ), (blTest_memLp hq hm φ).coeFn_toLp] with z h1 h2 h3
    rw [h2, Pi.smul_apply]
    change ⇑((blTest_memLp hq hm (c • φ)).toLp _) z = c • ⇑((blTest_memLp hq hm φ).toLp _) z
    rw [h1, h3, smul_eq_mul, blTest_smul_complex hm c φ z]
  { toLinearMap :=
      { toFun := T
        map_add' := T.map_add
        map_smul' := fun c f ↦ by simp only [RingHom.id_apply]; exact hsmul c f }
    cont := T.continuous }

private lemma blOp_apply_eq_real {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
    (f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2)) :
    blOp hq hm f = blOpReal hq hm f := rfl

lemma blOp_ambientToLp {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
    (φ : 𝓓(halfProdOpen Euc2, ℂ)) :
    ⇑(blOp hq hm (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ)) =ᵐ[μHalf Euc2]
      blTest m φ := by
  have hdense :
      DenseRange (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2)).toLinearMap :=
    denseRange_ambientToLp_halfProd ENNReal.ofReal_ne_top
  obtain ⟨C, _, hC⟩ := blOpReal_norm_bound hq
  have hT := LinearMap.extendOfNorm_eq hdense ⟨C * (A : ℝ), hC hm⟩ φ
  rw [blOp_apply_eq_real,
    show blOpReal hq hm (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ) =
      blTestLinearMap hq hm φ from hT]
  exact (blTest_memLp hq hm φ).coeFn_toLp

/-- Uniform operator-norm bound `‖blOp hq hm‖ ≤ C * A` with `C` depending only on `q`. -/
theorem exists_blOp_opNorm_le {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A),
      ‖blOp hq hm‖ ≤ C * (A : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := blOpReal_norm_bound hq
  refine ⟨C, hCpos, fun {m} {A} hm ↦ ?_⟩
  have hdense :
      DenseRange (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2)).toLinearMap :=
    denseRange_ambientToLp_halfProd ENNReal.ofReal_ne_top
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [blOp_apply_eq_real]
  exact LinearMap.norm_extendOfNorm_apply_le hdense (C * (A : ℝ)) (hC hm) f

lemma blOp_zero {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    blOp hq isHardyMihlinSymbol_zero = 0 := by
  have hdense := denseRange_ambientToLp_halfProd (V := Euc2) (p := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top
  refine ContinuousLinearMap.ext fun f ↦ ?_
  refine congrFun (hdense.equalizer (blOp hq isHardyMihlinSymbol_zero).continuous
    continuous_const (funext fun φ ↦ ?_)) f
  change blOp hq isHardyMihlinSymbol_zero
    (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ) = 0
  apply Lp.ext
  filter_upwards [blOp_ambientToLp hq isHardyMihlinSymbol_zero φ,
    Lp.coeFn_zero ℂ (ENNReal.ofReal q) (μHalf Euc2)] with z h1 h2
  rw [h1, h2, Pi.zero_apply, blTest_zero_sym]

lemma blOp_add {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (h₁ : IsHardyMihlinSymbol m₁ A₁) (h₂ : IsHardyMihlinSymbol m₂ A₂) :
    blOp hq (h₁.add h₂) = blOp hq h₁ + blOp hq h₂ := by
  have hdense := denseRange_ambientToLp_halfProd (V := Euc2) (p := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top
  refine ContinuousLinearMap.ext fun f ↦ ?_
  refine congrFun (hdense.equalizer (blOp hq (h₁.add h₂)).continuous
    ((blOp hq h₁).continuous.add (blOp hq h₂).continuous) (funext fun φ ↦ ?_)) f
  let gφ := TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ
  change blOp hq (h₁.add h₂) gφ = blOp hq h₁ gφ + blOp hq h₂ gφ
  apply Lp.ext
  filter_upwards [blOp_ambientToLp hq (h₁.add h₂) φ,
    Lp.coeFn_add (blOp hq h₁ gφ) (blOp hq h₂ gφ),
    blOp_ambientToLp hq h₁ φ, blOp_ambientToLp hq h₂ φ, ae_fst_pos_muHalf] with z h0 ha h1' h2' hz
  rw [h0, ha, Pi.add_apply, h1', h2', blTest_add_sym h₁ h₂ φ hz]

lemma blOp_smul {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (c : ℂ) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A) :
    blOp hq (hm.smul c) = c • blOp hq hm := by
  have hdense := denseRange_ambientToLp_halfProd (V := Euc2) (p := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top
  refine ContinuousLinearMap.ext fun f ↦ ?_
  refine congrFun (hdense.equalizer (blOp hq (hm.smul c)).continuous
    ((continuous_const_smul c).comp (blOp hq hm).continuous) (funext fun φ ↦ ?_)) f
  let gφ := TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ
  change blOp hq (hm.smul c) gφ = c • blOp hq hm gφ
  apply Lp.ext
  filter_upwards [blOp_ambientToLp hq (hm.smul c) φ,
    Lp.coeFn_smul c (blOp hq hm gφ), blOp_ambientToLp hq hm φ] with z h0 hs h1'
  rw [h0, hs, Pi.smul_apply, h1', smul_eq_mul, blTest_smul_sym c m φ z]

lemma blOp_congr {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (h₁ : IsHardyMihlinSymbol m₁ A₁) (h₂ : IsHardyMihlinSymbol m₂ A₂)
    (heq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → m₁ x y ξ' = m₂ x y ξ') :
    blOp hq h₁ = blOp hq h₂ := by
  have hdense := denseRange_ambientToLp_halfProd (V := Euc2) (p := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top
  refine ContinuousLinearMap.ext fun f ↦ ?_
  refine congrFun (hdense.equalizer (blOp hq h₁).continuous (blOp hq h₂).continuous
    (funext fun φ ↦ ?_)) f
  change blOp hq h₁ (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ) =
    blOp hq h₂ (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ)
  apply Lp.ext
  filter_upwards [blOp_ambientToLp hq h₁ φ, blOp_ambientToLp hq h₂ φ, ae_fst_pos_muHalf]
    with z h1' h2' hz
  rw [h1', h2', blTest_congr heq φ hz]

end SymbolAndExtension

/-! ### Section 2: Transpose Duality and $L^q$–$L^r$ Compatibility -/

section DualityAndCompat

private lemma blTest_eq_Icc_of_zero {m : ℝ → ℝ → Euc2 → ℂ} {φ : 𝓓(halfProdOpen Euc2, ℂ)}
    {δ R : ℝ} (hδ : 0 < δ) (hzero : ∀ y ∉ Icc δ R, sliceTest φ y = 0) (z : ℝ × Euc2) :
    blTest m φ z = ∫ y in Icc δ R, ∫ ξ' : Euc2,
      Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * m z.1 y ξ' *
        𝓕 (sliceTest φ y) ξ' := by
  simp only [blTest_apply]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Icc δ R
  · rw [indicator_of_mem hy, indicator_of_mem (lt_of_lt_of_le hδ hy.1)]
  · rw [indicator_of_notMem hy]
    by_cases hy0 : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy0, hzero y hy, FourierTransform.fourier_zero]; simp
    · rw [indicator_of_notMem hy0]

private lemma integral_exp_mul_sliceTest_eq_fourier_neg (ψ : 𝓓(halfProdOpen Euc2, ℂ))
    (x : ℝ) (ξ' : Euc2) :
    ∫ x' : Euc2,
        Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * ψ (x, x') =
      𝓕 (sliceTest ψ x) (-ξ') := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
  simp only [sliceTest_apply, inner_neg_right, mul_neg]
  congr 2; push_cast; ring

private lemma integral_blTest_mul_eq_fourier {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (φ ψ : 𝓓(halfProdOpen Euc2, ℂ))
    {δ R Cφ : ℝ} (hδ : 0 < δ) (_hδR : δ < R) (_hCφ0 : 0 ≤ Cφ)
    (hsub_ψ : tsupport (ψ : ℝ × Euc2 → ℂ) ⊆ Icc δ R ×ˢ closedBall 0 R)
    (hzero_φ : ∀ y ∉ Icc δ R, sliceTest φ y = 0)
    (hdecay_φ : ∀ (y : ℝ) (ξ' : Euc2), ‖𝓕 (sliceTest φ y) ξ'‖ ≤ Cφ / (1 + ‖ξ'‖ ^ 2) ^ 2) :
    ∫ z, blTest m φ z * ψ z ∂(μHalf Euc2) =
      ∫ x in Icc δ R, ∫ y in Icc δ R, ∫ ξ' : Euc2,
        m x y ξ' * 𝓕 (sliceTest φ y) ξ' * 𝓕 (sliceTest ψ x) (-ξ') := by
  have hψ_zero : ∀ z : ℝ × Euc2, z.1 ∉ Icc δ R → ψ z = 0 := fun z hz ↦ by
    by_contra hne; exact hz (hsub_ψ (subset_tsupport _ hne)).1
  have hmem_bl : MemLp (blTest m φ) (ENNReal.ofReal 2) (μHalf Euc2) :=
    let ⟨_, _, h⟩ := blTest_memLp_and_lpNorm_le finrank_euclid2_lt_op (q := 2) (by norm_num)
    (h hm.1 hm.2.1 hm.2.2 φ).1
  have hmem_ψ : MemLp (ψ : ℝ × Euc2 → ℂ) (ENNReal.ofReal 2) (μHalf Euc2) :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hint_prod : Integrable (fun z : ℝ × Euc2 ↦ blTest m φ z * ψ z) (μHalf Euc2) := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h2] at hmem_bl hmem_ψ
    exact hmem_bl.integrable_mul hmem_ψ
  rw [μHalf] at hint_prod ⊢
  rw [integral_prod _ hint_prod]
  have houter_eq : ∫ x in Ioi (0 : ℝ), ∫ x' : Euc2, blTest m φ (x, x') * ψ (x, x') =
      ∫ x in Icc δ R, ∫ x' : Euc2, blTest m φ (x, x') * ψ (x, x') := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc δ R
    · rw [indicator_of_mem hx, indicator_of_mem (lt_of_lt_of_le hδ hx.1)]
    · rw [indicator_of_notMem hx]
      by_cases hx0 : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx0]
        simp [hψ_zero (x, _) hx]
      · rw [indicator_of_notMem hx0]
  rw [houter_eq]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hx0 : 0 < x := lt_of_lt_of_le hδ hx.1
  let ν : Measure (ℝ × Euc2) := (volume.restrict (Icc δ R)).prod (volume : Measure Euc2)
  let G : Euc2 × (ℝ × Euc2) → ℂ := fun p ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪p.1, p.2.2⟫_ℝ : ℂ)) *
      m x p.2.1 p.2.2 * 𝓕 (sliceTest φ p.2.1) p.2.2 * ψ (x, p.1)
  have hG_int : Integrable G ((volume : Measure Euc2).prod ν) := by
    have hψ_slice : Integrable (fun x' : Euc2 ↦ ‖ψ (x, x')‖) volume :=
      ((sliceTest ψ x).integrable (μ := volume)).norm.congr
        (Eventually.of_forall fun x' ↦ by simp [sliceTest_apply])
    have hξ_int : Integrable (fun q : ℝ × Euc2 ↦
        ((A : ℝ) / δ * Cφ) * ((1 + ‖q.2‖ ^ 2) ^ 2)⁻¹) ν := by
      simpa only [one_mul] using
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mul_prod
          ((integrable_inv_one_add_norm_sq_pow finrank_euclid2_lt_op).const_mul
            ((A : ℝ) / δ * Cφ))
    refine (hψ_slice.mul_prod hξ_int).mono' ?_ ?_
    · have hS_meas : MeasurableSet ((Set.univ : Set Euc2) ×ˢ
          (Icc δ R ×ˢ ({0}ᶜ : Set Euc2))) :=
        MeasurableSet.univ.prod (measurableSet_Icc.prod isOpen_compl_singleton.measurableSet)
      have hae_S : ∀ᵐ p ∂((volume : Measure Euc2).prod ν),
          p ∈ (Set.univ : Set Euc2) ×ˢ (Icc δ R ×ˢ ({0}ᶜ : Set Euc2)) := by
        have h1 : ∀ᵐ q ∂ν, q ∈ Icc δ R ×ˢ ({0}ᶜ : Set Euc2) := by
          have h1a : ∀ᵐ y ∂volume.restrict (Icc δ R), y ∈ Icc δ R :=
            ae_restrict_mem measurableSet_Icc
          have h1b : ∀ᵐ ξ' ∂(volume : Measure Euc2), ξ' ∈ ({0}ᶜ : Set Euc2) :=
            Measure.ae_ne volume 0
          exact (Measure.quasiMeasurePreserving_fst.ae h1a).and
            (Measure.quasiMeasurePreserving_snd.ae h1b)
        exact (Measure.quasiMeasurePreserving_snd.ae h1).mono fun p hp ↦ ⟨trivial, hp⟩
      rw [← Measure.restrict_eq_self_of_ae_mem hae_S]
      have hmap_m : ContinuousOn (fun p : Euc2 × (ℝ × Euc2) ↦ ((x, p.2.1), p.2.2))
          ((Set.univ : Set Euc2) ×ˢ (Icc δ R ×ˢ ({0}ᶜ : Set Euc2))) :=
        (continuousOn_const.prodMk (continuousOn_fst.comp continuousOn_snd
          (mapsTo_univ _ _))).prodMk (continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _))
      have hm_c : ContinuousOn (fun p : Euc2 × (ℝ × Euc2) ↦ m x p.2.1 p.2.2)
          ((Set.univ : Set Euc2) ×ˢ (Icc δ R ×ˢ ({0}ᶜ : Set Euc2))) :=
        hm.2.2.comp hmap_m fun p hp ↦ ⟨⟨hx0, lt_of_lt_of_le hδ hp.2.1.1⟩, hp.2.2⟩
      have hexp_c : Continuous (fun p : Euc2 × (ℝ × Euc2) ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪p.1, p.2.2⟫_ℝ : ℂ))) := by fun_prop
      have hF_c : Continuous (fun p : Euc2 × (ℝ × Euc2) ↦ 𝓕 (sliceTest φ p.2.1) p.2.2) :=
        (continuous_fourier_sliceTest φ).comp continuous_snd
      have hψ_c : Continuous (fun p : Euc2 × (ℝ × Euc2) ↦ ψ (x, p.1)) :=
        ψ.continuous.comp (continuous_const.prodMk continuous_fst)
      exact (((hexp_c.continuousOn.mul hm_c).mul hF_c.continuousOn).mul
        hψ_c.continuousOn).aestronglyMeasurable hS_meas
    · have hae_S : ∀ᵐ p ∂((volume : Measure Euc2).prod ν),
          p.2.1 ∈ Icc δ R ∧ p.2.2 ≠ 0 := by
        have h1 : ∀ᵐ q ∂ν, q.1 ∈ Icc δ R ∧ q.2 ≠ 0 :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
            (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
        exact Measure.quasiMeasurePreserving_snd.ae h1
      refine hae_S.mono fun p ⟨hy, hξ'⟩ ↦ ?_
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, norm_exp_two_pi_I_inner_op, one_mul]
      have hy0 : 0 < p.2.1 := lt_of_lt_of_le hδ hy.1
      have hm0' : ‖m x p.2.1 p.2.2‖ ≤ (A : ℝ) / (x + p.2.1) := by
        simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
          hm.2.1 x hx0 p.2.1 hy0 0 (by omega) p.2.2 hξ'
      have hm0 : ‖m x p.2.1 p.2.2‖ ≤ (A : ℝ) / δ :=
        hm0'.trans (div_le_div_of_nonneg_left A.coe_nonneg hδ (by linarith [hx0, hy.1]))
      calc ‖m x p.2.1 p.2.2‖ * ‖𝓕 (sliceTest φ p.2.1) p.2.2‖ * ‖ψ (x, p.1)‖
          ≤ ((A : ℝ) / δ) * (Cφ / (1 + ‖p.2.2‖ ^ 2) ^ 2) * ‖ψ (x, p.1)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hm0 (hdecay_φ p.2.1 p.2.2) (norm_nonneg _) (by positivity))
              (norm_nonneg _)
        _ = ‖ψ (x, p.1)‖ * (((A : ℝ) / δ * Cφ) * ((1 + ‖p.2.2‖ ^ 2) ^ 2)⁻¹) := by ring
  have hstep1 : ∫ x' : Euc2, blTest m φ (x, x') * ψ (x, x') =
      ∫ x' : Euc2, ∫ q, G (x', q) ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    dsimp only
    rw [blTest_eq_Icc_of_zero hδ hzero_φ (x, x'), ← integral_mul_const]
    have hGq_int : Integrable (fun q : ℝ × Euc2 ↦ G (x', q)) ν := by
      have hξ_int : Integrable (fun q : ℝ × Euc2 ↦
          ((A : ℝ) / δ * Cφ * ‖ψ (x, x')‖) * ((1 + ‖q.2‖ ^ 2) ^ 2)⁻¹) ν := by
        simpa only [one_mul] using
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mul_prod
            ((integrable_inv_one_add_norm_sq_pow finrank_euclid2_lt_op).const_mul _)
      refine hξ_int.mono' ?_ ?_
      · have h1 : ∀ᵐ q ∂ν, q ∈ Icc δ R ×ˢ ({0}ᶜ : Set Euc2) :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
            (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
        rw [← Measure.restrict_eq_self_of_ae_mem h1]
        have hmap : ContinuousOn (fun q : ℝ × Euc2 ↦ ((x, q.1), q.2))
            (Icc δ R ×ˢ ({0}ᶜ : Set Euc2)) :=
          (continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd
        have hm_c : ContinuousOn (fun q : ℝ × Euc2 ↦ m x q.1 q.2)
            (Icc δ R ×ˢ ({0}ᶜ : Set Euc2)) :=
          hm.2.2.comp hmap fun q hq ↦ ⟨⟨hx0, lt_of_lt_of_le hδ hq.1.1⟩, hq.2⟩
        have hexp_c : Continuous (fun q : ℝ × Euc2 ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪x', q.2⟫_ℝ : ℂ))) := by fun_prop
        have hG_c : ContinuousOn (fun q : ℝ × Euc2 ↦ G (x', q))
            (Icc δ R ×ˢ ({0}ᶜ : Set Euc2)) :=
          ((hexp_c.continuousOn.mul hm_c).mul
            (continuous_fourier_sliceTest φ).continuousOn).mul
            (continuousOn_const (c := ψ (x, x')))
        exact hG_c.aestronglyMeasurable
          (measurableSet_Icc.prod isOpen_compl_singleton.measurableSet)
      · have h1 : ∀ᵐ q ∂ν, q.1 ∈ Icc δ R ∧ q.2 ≠ 0 :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
            (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
        refine h1.mono fun q ⟨hy, hξ'⟩ ↦ ?_
        dsimp only [G]
        rw [norm_mul, norm_mul, norm_mul, norm_exp_two_pi_I_inner_op, one_mul]
        have hy0 : 0 < q.1 := lt_of_lt_of_le hδ hy.1
        have hm0' : ‖m x q.1 q.2‖ ≤ (A : ℝ) / (x + q.1) := by
          simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
            hm.2.1 x hx0 q.1 hy0 0 (by omega) q.2 hξ'
        have hm0 : ‖m x q.1 q.2‖ ≤ (A : ℝ) / δ :=
          hm0'.trans (div_le_div_of_nonneg_left A.coe_nonneg hδ (by linarith [hx0, hy.1]))
        calc ‖m x q.1 q.2‖ * ‖𝓕 (sliceTest φ q.1) q.2‖ * ‖ψ (x, x')‖
            ≤ ((A : ℝ) / δ) * (Cφ / (1 + ‖q.2‖ ^ 2) ^ 2) * ‖ψ (x, x')‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hm0 (hdecay_φ q.1 q.2) (norm_nonneg _) (by positivity))
                (norm_nonneg _)
          _ = ((A : ℝ) / δ * Cφ * ‖ψ (x, x')‖) * ((1 + ‖q.2‖ ^ 2) ^ 2)⁻¹ := by ring
    rw [integral_prod _ hGq_int]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [← integral_mul_const]
  rw [hstep1, integral_integral_swap hG_int]
  have hswap_int : Integrable (fun q : ℝ × Euc2 ↦ ∫ x' : Euc2, G (x', q)) ν :=
    hG_int.swap.integral_prod_left
  rw [integral_prod _ hswap_int]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  have hfact : (fun x' : Euc2 ↦ G (x', (y, ξ'))) = fun x' ↦
      (m x y ξ' * 𝓕 (sliceTest φ y) ξ') *
        (Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)) * ψ (x, x')) :=
    funext fun x' ↦ by dsimp only [G]; ring
  rw [hfact, integral_const_mul, integral_exp_mul_sliceTest_eq_fourier_neg]

/-- Bilinear transpose duality for `blTest` on compactly supported test functions. -/
theorem integral_blTest_mul_eq_transpose {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (φ ψ : 𝓓(halfProdOpen Euc2, ℂ)) :
    ∫ z, blTest m φ z * ψ z ∂(μHalf Euc2) =
      ∫ z, φ z * blTest (blTranspose m) ψ z ∂(μHalf Euc2) := by
  obtain ⟨δ₁, R₁, Cφ, hδ₁, hδR₁, hCφ0, hsub_φ, hzero_φ, hdecay_φ⟩ := sliceTest_fourier_decay 2 φ
  obtain ⟨δ₂, R₂, Cψ, hδ₂, hδR₂, hCψ0, hsub_ψ, hzero_ψ, hdecay_ψ⟩ := sliceTest_fourier_decay 2 ψ
  let δ : ℝ := min δ₁ δ₂
  let R : ℝ := max R₁ R₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδR : δ < R := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hδR₁ (le_max_left _ _))
  have hsub_φ' : tsupport (φ : ℝ × Euc2 → ℂ) ⊆ Icc δ R ×ˢ closedBall 0 R :=
    hsub_φ.trans (Set.prod_mono (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
      (closedBall_subset_closedBall (le_max_left _ _)))
  have hsub_ψ' : tsupport (ψ : ℝ × Euc2 → ℂ) ⊆ Icc δ R ×ˢ closedBall 0 R :=
    hsub_ψ.trans (Set.prod_mono (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
      (closedBall_subset_closedBall (le_max_right _ _)))
  have hzero_φ' : ∀ y ∉ Icc δ R, sliceTest φ y = 0 := fun y hy ↦
    sliceTest_eq_zero_of_not_mem hsub_φ' hy
  have hzero_ψ' : ∀ y ∉ Icc δ R, sliceTest ψ y = 0 := fun y hy ↦
    sliceTest_eq_zero_of_not_mem hsub_ψ' hy
  have hLHS := integral_blTest_mul_eq_fourier hm φ ψ hδ hδR hCφ0 hsub_ψ' hzero_φ' hdecay_φ
  have hRHS := integral_blTest_mul_eq_fourier hm.transpose ψ φ hδ hδR hCψ0 hsub_φ' hzero_ψ' hdecay_ψ
  have hcomm : ∫ z, φ z * blTest (blTranspose m) ψ z ∂(μHalf Euc2) =
      ∫ z, blTest (blTranspose m) ψ z * φ z ∂(μHalf Euc2) :=
    integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
  rw [hLHS, hcomm, hRHS]
  have hneg : ∀ y ∈ Icc δ R, ∀ x ∈ Icc δ R,
      ∫ ξ' : Euc2, blTranspose m y x ξ' * 𝓕 (sliceTest ψ x) ξ' * 𝓕 (sliceTest φ y) (-ξ') =
      ∫ ξ' : Euc2, m x y ξ' * 𝓕 (sliceTest φ y) ξ' * 𝓕 (sliceTest ψ x) (-ξ') := fun y _ x _ ↦ by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
    simp only [blTranspose, neg_neg]; ring
  have hRHS_eq : ∫ y in Icc δ R, ∫ x in Icc δ R, ∫ ξ' : Euc2,
        blTranspose m y x ξ' * 𝓕 (sliceTest ψ x) ξ' * 𝓕 (sliceTest φ y) (-ξ') =
      ∫ y in Icc δ R, ∫ x in Icc δ R, ∫ ξ' : Euc2,
        m x y ξ' * 𝓕 (sliceTest φ y) ξ' * 𝓕 (sliceTest ψ x) (-ξ') :=
    setIntegral_congr_fun measurableSet_Icc fun y hy ↦
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ hneg y hy x hx
  rw [hRHS_eq]
  have hpt_bd : ∀ (p : ℝ × ℝ), p.1 ∈ Icc δ R → p.2 ∈ Icc δ R → ∀ ξ' : Euc2, ξ' ≠ 0 →
      ‖m p.1 p.2 ξ' * 𝓕 (sliceTest φ p.2) ξ' * 𝓕 (sliceTest ψ p.1) (-ξ')‖ ≤
        ((A : ℝ) / δ * Cφ * Cψ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := fun p hx hy ξ' hξ' ↦ by
    have hx0 : 0 < p.1 := lt_of_lt_of_le hδ hx.1
    have hy0 : 0 < p.2 := lt_of_lt_of_le hδ hy.1
    rw [norm_mul, norm_mul]
    have hm0' : ‖m p.1 p.2 ξ'‖ ≤ (A : ℝ) / (p.1 + p.2) := by
      simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
        hm.2.1 p.1 hx0 p.2 hy0 0 (by omega) ξ' hξ'
    have hm0 : ‖m p.1 p.2 ξ'‖ ≤ (A : ℝ) / δ :=
      hm0'.trans (div_le_div_of_nonneg_left A.coe_nonneg hδ (by linarith [hx0, hy.1]))
    have h1le : (1 : ℝ) ≤ (1 + ‖-ξ'‖ ^ 2) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + ‖-ξ'‖ ^ 2 := by linarith [sq_nonneg ‖-ξ'‖]
      nlinarith
    calc ‖m p.1 p.2 ξ'‖ * ‖𝓕 (sliceTest φ p.2) ξ'‖ * ‖𝓕 (sliceTest ψ p.1) (-ξ')‖
        ≤ ((A : ℝ) / δ) * (Cφ / (1 + ‖ξ'‖ ^ 2) ^ 2) * Cψ :=
          mul_le_mul (mul_le_mul hm0 (hdecay_φ p.2 ξ') (norm_nonneg _) (by positivity))
            ((hdecay_ψ p.1 (-ξ')).trans (div_le_self hCψ0 h1le))
            (norm_nonneg _) (by positivity)
      _ = ((A : ℝ) / δ * Cφ * Cψ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by ring
  have hxy_int : Integrable (fun p : ℝ × ℝ ↦ ∫ ξ' : Euc2,
      m p.1 p.2 ξ' * 𝓕 (sliceTest φ p.2) ξ' * 𝓕 (sliceTest ψ p.1) (-ξ'))
      ((volume.restrict (Icc δ R)).prod (volume.restrict (Icc δ R))) := by
    let B : ℝ := ((A : ℝ) / δ * Cφ * Cψ) * ∫ ξ' : Euc2, ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹
    refine (integrableOn_const (C := B)
      (hs := (measure_Icc_lt_top.ne))).mul_prod (integrableOn_const (C := (1 : ℝ))
      (hs := measure_Icc_lt_top.ne)) |>.mono' ?_ ?_
    · rw [Measure.prod_restrict]
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ' : Euc2,
          m p.1 p.2 ξ' * 𝓕 (sliceTest φ p.2) ξ' * 𝓕 (sliceTest ψ p.1) (-ξ'))
          (Icc δ R ×ˢ Icc δ R) := by
        intro p₀ hp₀
        refine continuousWithinAt_of_dominated
          (bound := fun ξ' : Euc2 ↦ ((A : ℝ) / δ * Cφ * Cψ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹) ?_ ?_
          ((integrable_inv_one_add_norm_sq_pow finrank_euclid2_lt_op).const_mul _) ?_
        · refine eventually_nhdsWithin_of_forall fun p hp ↦ ?_
          have hx0 : 0 < p.1 := lt_of_lt_of_le hδ hp.1.1
          have hy0 : 0 < p.2 := lt_of_lt_of_le hδ hp.2.1
          have hm_aesm : AEStronglyMeasurable (m p.1 p.2) (volume : Measure Euc2) := by
            rw [← Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set Euc2))
              (Measure.ae_ne volume 0)]
            exact (hm.1 p.1 hx0 p.2 hy0).continuousOn.aestronglyMeasurable
              isOpen_compl_singleton.measurableSet
          exact (hm_aesm.mul (𝓕 (sliceTest φ p.2)).continuous.aestronglyMeasurable).mul
            ((𝓕 (sliceTest ψ p.1)).continuous.comp continuous_neg).aestronglyMeasurable
        · refine eventually_nhdsWithin_of_forall fun p hp ↦ ?_
          filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
          exact hpt_bd p hp.1 hp.2 ξ' hξ'
        · filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
          have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p, ξ')) (Icc δ R ×ˢ Icc δ R) :=
            continuousOn_id.prodMk continuousOn_const
          have hm_c := hm.2.2.comp hmap (fun p hp ↦
            ⟨⟨lt_of_lt_of_le hδ hp.1.1, lt_of_lt_of_le hδ hp.2.1⟩, hξ'⟩) p₀ hp₀
          have hFφ_c : ContinuousWithinAt (fun p : ℝ × ℝ ↦ 𝓕 (sliceTest φ p.2) ξ')
              (Icc δ R ×ˢ Icc δ R) p₀ :=
            ((continuous_fourier_sliceTest φ).comp
              (continuous_snd.prodMk continuous_const)).continuousWithinAt
          have hFψ_c : ContinuousWithinAt (fun p : ℝ × ℝ ↦ 𝓕 (sliceTest ψ p.1) (-ξ'))
              (Icc δ R ×ˢ Icc δ R) p₀ :=
            ((continuous_fourier_sliceTest ψ).comp
              (continuous_fst.prodMk continuous_const)).continuousWithinAt
          exact (hm_c.mul hFφ_c).mul hFψ_c
      exact hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
    · have h1 : ∀ᵐ p ∂((volume.restrict (Icc δ R)).prod (volume.restrict (Icc δ R))),
          p.1 ∈ Icc δ R ∧ p.2 ∈ Icc δ R :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
      refine h1.mono fun p ⟨hx, hy⟩ ↦ ?_
      rw [mul_one]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hx0 : 0 < p.1 := lt_of_lt_of_le hδ hx.1
      have hy0 : 0 < p.2 := lt_of_lt_of_le hδ hy.1
      have hm_aesm : AEStronglyMeasurable (m p.1 p.2) (volume : Measure Euc2) := by
        rw [← Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set Euc2))
          (Measure.ae_ne volume 0)]
        exact (hm.1 p.1 hx0 p.2 hy0).continuousOn.aestronglyMeasurable
          isOpen_compl_singleton.measurableSet
      have hint_ξ : Integrable (fun ξ' : Euc2 ↦
          ‖m p.1 p.2 ξ' * 𝓕 (sliceTest φ p.2) ξ' * 𝓕 (sliceTest ψ p.1) (-ξ')‖) volume := by
        refine ((integrable_inv_one_add_norm_sq_pow finrank_euclid2_lt_op).const_mul
          ((A : ℝ) / δ * Cφ * Cψ)).mono'
          ((hm_aesm.mul (𝓕 (sliceTest φ p.2)).continuous.aestronglyMeasurable).mul
            ((𝓕 (sliceTest ψ p.1)).continuous.comp continuous_neg).aestronglyMeasurable).norm ?_
        filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt_bd p hx hy ξ' hξ'
      calc ∫ ξ' : Euc2, ‖m p.1 p.2 ξ' * 𝓕 (sliceTest φ p.2) ξ' * 𝓕 (sliceTest ψ p.1) (-ξ')‖
          ≤ ∫ ξ' : Euc2, ((A : ℝ) / δ * Cφ * Cψ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by
            refine integral_mono_ae hint_ξ
              ((integrable_inv_one_add_norm_sq_pow finrank_euclid2_lt_op).const_mul _) ?_
            filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
            exact hpt_bd p hx hy ξ' hξ'
        _ = B := integral_const_mul _ _
  exact integral_integral_swap hxy_int

private lemma continuous_integral_mul_lp_half {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] {g : ℝ × Euc2 → ℂ}
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (μHalf Euc2)) :
    Continuous (fun f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) ↦
      ∫ z, f z * g z ∂(μHalf Euc2)) := by
  let q' : ℝ := q / (q - 1)
  have hconj : q.HolderConjugate q' := Real.holderConjugate_iff.mpr ⟨hq, by
    dsimp only [q']; have hq0 : q ≠ 0 := by linarith
    have hq1 : q - 1 ≠ 0 := by linarith
    field_simp [hq0, hq1]; ring⟩
  have hconj_enn : (ENNReal.ofReal q).HolderTriple (ENNReal.ofReal q') 1 := hconj.ennrealOfReal
  have hint : ∀ f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2),
      Integrable (fun z : ℝ × Euc2 ↦ f z * g z) (μHalf Euc2) := fun f ↦
    (Lp.memLp f).integrable_mul hg
  let L : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ z, f z * g z ∂(μHalf Euc2)
        map_add' := fun f₁ f₂ ↦ by
          rw [← integral_add (hint f₁) (hint f₂)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f₁ f₂] with z hz
          rw [hz, Pi.add_apply, add_mul]
        map_smul' := fun c f ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with z hz
          rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc] }
      (lpNorm g (ENNReal.ofReal q') (μHalf Euc2)) fun f ↦ by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
          (Eventually.of_forall fun z ↦ norm_nonneg (f z))
          (Eventually.of_forall fun z ↦ norm_nonneg (g z))
          (Lp.memLp f).norm hg.norm
        have heq : (fun z : ℝ × Euc2 ↦ ‖f z * g z‖) = fun z ↦ ‖f z‖ * ‖g z‖ :=
          funext fun z ↦ norm_mul _ _
        rw [heq]
        refine hhold.trans_eq ?_
        have hlp_eq : ∀ {r : ℝ} (hr : 0 < r) {u : ℝ × Euc2 → ℂ}
            (hu : AEStronglyMeasurable u (μHalf Euc2)),
            (∫ z, ‖u z‖ ^ r ∂(μHalf Euc2)) ^ (1 / r) =
              (eLpNorm u (ENNReal.ofReal r) (μHalf Euc2)).toReal := fun {r} hr {u} hu ↦ by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
            ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hr.le, ← ENNReal.toReal_rpow]
          congr 1
          have hrm : AEStronglyMeasurable (fun z : ℝ × Euc2 ↦ ‖u z‖ ^ r) (μHalf Euc2) :=
            (continuous_id.rpow_const fun _ ↦ Or.inr hr.le).comp_aestronglyMeasurable hu.norm
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hrm]
          exact congrArg ENNReal.toReal (lintegral_congr fun z ↦ by
            rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm])
        rw [hlp_eq (by linarith) (Lp.aestronglyMeasurable f), ← Lp.norm_def,
          hlp_eq hconj.symm.pos hg.aestronglyMeasurable, toReal_eLpNorm, mul_comm]
  exact L.continuous

/-- Transpose duality pairing for `blOp` against any test function
$\psi \in \mathcal{D}((0, \infty) \times \mathbb{R}^2; \mathbb{C})$. -/
theorem blOp_duality {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
    (f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2)) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) :
    ∫ z, blOp hq hm f z * ψ z ∂(μHalf Euc2) =
      ∫ z, f z * blTest (blTranspose m) ψ z ∂(μHalf Euc2) := by
  let q' : ℝ := q / (q - 1)
  have hconj : q.HolderConjugate q' := Real.holderConjugate_iff.mpr ⟨hq, by
    dsimp only [q']; have hq0 : q ≠ 0 := by linarith
    have hq1 : q - 1 ≠ 0 := by linarith
    field_simp [hq0, hq1]; ring⟩
  have hq' : 1 < q' := hconj.symm.lt
  have hmem_ψ : MemLp (ψ : ℝ × Euc2 → ℂ) (ENNReal.ofReal q') (μHalf Euc2) :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hmem_tr : MemLp (blTest (blTranspose m) ψ) (ENNReal.ofReal q') (μHalf Euc2) :=
    let ⟨_, _, h⟩ := blTest_memLp_and_lpNorm_le finrank_euclid2_lt_op hq'
    (h hm.transpose.1 hm.transpose.2.1 hm.transpose.2.2 ψ).1
  have hcont₁ : Continuous (fun g : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) ↦
      ∫ z, blOp hq hm g z * ψ z ∂(μHalf Euc2)) :=
    (continuous_integral_mul_lp_half hq hmem_ψ).comp (blOp hq hm).continuous
  have hcont₂ : Continuous (fun g : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2) ↦
      ∫ z, g z * blTest (blTranspose m) ψ z ∂(μHalf Euc2)) :=
    continuous_integral_mul_lp_half hq hmem_tr
  have hdense := denseRange_ambientToLp_halfProd (V := Euc2) (p := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top
  refine congrFun (hdense.equalizer hcont₁ hcont₂ (funext fun φ ↦ ?_)) f
  change ∫ z, blOp hq hm (TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ) z *
      ψ z ∂(μHalf Euc2) =
    ∫ z, TestFunction.ambientToLp (ENNReal.ofReal q) (μHalf Euc2) φ z *
      blTest (blTranspose m) ψ z ∂(μHalf Euc2)
  refine (integral_congr_ae ((blOp_ambientToLp hq hm φ).mono fun z hz ↦ by
    rw [hz])).trans ((integral_blTest_mul_eq_transpose hm φ ψ).trans ?_)
  exact integral_congr_ae ((TestFunction.coeFn_ambientToLp (p := ENNReal.ofReal q)
    (ν := μHalf Euc2) φ).mono fun z hz ↦ by dsimp only; rw [hz])

private lemma integrable_smul_of_locallyIntegrableOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {μ : Measure X} {s : Set X}
    {u : X → ℂ} {η : X → ℝ} (hu : LocallyIntegrableOn u s μ)
    (hη_cont : Continuous η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ s) :
    Integrable (fun x ↦ η x • u x) μ := by
  have hind : (tsupport η).indicator (fun x ↦ η x • u x) = fun x ↦ η x • u x := by
    apply indicator_eq_self.2
    refine Function.support_subset_iff'.2 fun x hx ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← hind, indicator_smul]
  refine Integrable.smul_of_top_right (𝕜 := ℝ) ?_
    (hη_cont.memLp_top_of_hasCompactSupport hη_cs μ)
  rw [integrable_indicator_iff hη_cs.isClosed.measurableSet]
  exact hu.integrableOn_compact_subset hη_sub hη_cs

/-- $L^q$–$L^r$ compatibility of `blOp` on
$L^q(\mu_{\mathrm{half}}) \cap L^r(\mu_{\mathrm{half}})$. -/
theorem blOp_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
    {f : ℝ × Euc2 → ℂ} (hfq : MemLp f (ENNReal.ofReal q) (μHalf Euc2))
    (hfr : MemLp f (ENNReal.ofReal r) (μHalf Euc2)) :
    ⇑(blOp hq hm (hfq.toLp f)) =ᵐ[μHalf Euc2] ⇑(blOp hr hm (hfr.toLp f)) := by
  have hpq : (1 : ℝ≥0∞) < ENNReal.ofReal q := ofReal_q_gt_one_op hq
  have hpr : (1 : ℝ≥0∞) < ENNReal.ofReal r := ofReal_q_gt_one_op hr
  let u₁ : ℝ × Euc2 → ℂ := ⇑(blOp hq hm (hfq.toLp f))
  let u₂ : ℝ × Euc2 → ℂ := ⇑(blOp hr hm (hfr.toLp f))
  have hloc₁ : LocallyIntegrableOn u₁ (halfProdOpen Euc2 : Set (ℝ × Euc2)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (by rw [← μHalf_eq_restrict Euc2]; exact (Lp.memLp _).locallyIntegrable hpq.le)
  have hloc₂ : LocallyIntegrableOn u₂ (halfProdOpen Euc2 : Set (ℝ × Euc2)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (by rw [← μHalf_eq_restrict Euc2]; exact (Lp.memLp _).locallyIntegrable hpr.le)
  have hzero := (halfProdOpen Euc2).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hloc₁.sub hloc₂) fun η hη_cd hη_cs hη_sub ↦ ?_
  · have hrest : u₁ =ᵐ[volume.restrict (halfProdOpen Euc2 : Set (ℝ × Euc2))] u₂ := by
      filter_upwards [ae_restrict_mem (halfProdOpen Euc2).isOpen.measurableSet,
        ae_restrict_of_ae hzero] with z hz h0
      exact sub_eq_zero.mp (h0 hz)
    rwa [← μHalf_eq_restrict Euc2] at hrest
  let ψ : 𝓓(halfProdOpen Euc2, ℂ) :=
    ⟨fun z ↦ (η z : ℂ), Complex.ofRealCLM.contDiff.comp hη_cd,
      hη_cs.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero η).trans hη_sub⟩
  have hψ_apply : ∀ z : ℝ × Euc2, ψ z = (η z : ℂ) := fun _ ↦ rfl
  have hInt : ∀ (u : ℝ × Euc2 → ℂ), LocallyIntegrableOn u (halfProdOpen Euc2) volume →
      Integrable (fun z ↦ η z • u z) volume := fun u hu ↦
    integrable_smul_of_locallyIntegrableOn hu hη_cd.continuous hη_cs hη_sub
  have hsub_int : ∫ z : ℝ × Euc2, η z • (u₁ z - u₂ z) =
      (∫ z, u₁ z * ψ z ∂(μHalf Euc2)) - (∫ z, u₂ z * ψ z ∂(μHalf Euc2)) := by
    have hsplit : (fun z ↦ η z • (u₁ z - u₂ z)) = fun z ↦ η z • u₁ z - η z • u₂ z :=
      funext fun z ↦ smul_sub _ _ _
    rw [hsplit, integral_sub (hInt _ hloc₁) (hInt _ hloc₂)]
    have hrest : ∀ u : ℝ × Euc2 → ℂ,
        ∫ z : ℝ × Euc2, η z • u z = ∫ z, u z * ψ z ∂(μHalf Euc2) := fun u ↦ by
      rw [μHalf_eq_restrict Euc2,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := halfProdOpen Euc2)]
      · refine setIntegral_congr_fun (halfProdOpen Euc2).isOpen.measurableSet fun z _ ↦ ?_
        rw [Complex.real_smul, hψ_apply, mul_comm]
      · intro z hz
        have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hη_sub h)
        simp [hη0]
    rw [hrest, hrest]
  simp_rw [Pi.sub_apply]
  rw [hsub_int, blOp_duality hq hm (hfq.toLp f) ψ, blOp_duality hr hm (hfr.toLp f) ψ]
  have h1 : ∫ z, hfq.toLp f z * blTest (blTranspose m) ψ z ∂(μHalf Euc2) =
      ∫ z, f z * blTest (blTranspose m) ψ z ∂(μHalf Euc2) :=
    integral_congr_ae (hfq.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
  have h2 : ∫ z, hfr.toLp f z * blTest (blTranspose m) ψ z ∂(μHalf Euc2) =
      ∫ z, f z * blTest (blTranspose m) ψ z ∂(μHalf Euc2) :=
    integral_congr_ae (hfr.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [h1, h2, sub_self]

end DualityAndCompat

/-! ### Section 3: Tangential and Normal Weak Derivatives and `Euclid3` Transport -/

section WeakDerivativesAndTransport

private lemma fderiv_dir_test_props (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (v : ℝ × Euc2) :
    ContDiff ℝ ∞ (fun z : ℝ × Euc2 ↦ fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z v) ∧
    HasCompactSupport (fun z : ℝ × Euc2 ↦ fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z v) ∧
    tsupport (fun z : ℝ × Euc2 ↦ fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z v) ⊆ halfProdOpen Euc2 := by
  have hcd : ContDiff ℝ ∞ (fun z : ℝ × Euc2 ↦ fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z v) :=
    (ψ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hsupp : Function.support (fun z : ℝ × Euc2 ↦ fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z v) ⊆
      tsupport (ψ : ℝ × Euc2 → ℂ) := by
    intro z hz; by_contra hnot
    exact hz (by simp [fderiv_of_notMem_tsupport ℝ hnot])
  have htsupp : tsupport (fun z : ℝ × Euc2 ↦ fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z v) ⊆
      tsupport (ψ : ℝ × Euc2 → ℂ) := closure_minimal hsupp (isClosed_tsupport _)
  exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport hsupp,
    htsupp.trans ψ.tsupport_subset⟩

/-- Tangential partial derivative $\partial_{x'_k} \psi$ of a test function on
$(0, \infty) \times \mathbb{R}^2$. -/
def partialTestTang (k : Fin 2) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) : 𝓓(halfProdOpen Euc2, ℂ) :=
  let h := fderiv_dir_test_props ψ (0, EuclideanSpace.single k 1)
  ⟨fun z ↦ fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z (0, EuclideanSpace.single k 1), h.1, h.2.1, h.2.2⟩

/-- Normal partial derivative $\partial_x \psi$ of a test function on
$(0, \infty) \times \mathbb{R}^2$. -/
def partialTestNorm (ψ : 𝓓(halfProdOpen Euc2, ℂ)) : 𝓓(halfProdOpen Euc2, ℂ) :=
  let h := fderiv_dir_test_props ψ (1, 0)
  ⟨fun z ↦ fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z (1, 0), h.1, h.2.1, h.2.2⟩

@[simp]
lemma partialTestTang_apply (k : Fin 2) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (z : ℝ × Euc2) :
    partialTestTang k ψ z = fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z (0, EuclideanSpace.single k 1) := by
  unfold partialTestTang; rfl

@[simp]
lemma partialTestNorm_apply (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (z : ℝ × Euc2) :
    partialTestNorm ψ z = fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z (1, 0) := by
  unfold partialTestNorm; rfl

private lemma sliceTest_partialTestTang (k : Fin 2) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (y : ℝ) :
    sliceTest (partialTestTang k ψ) y =
      LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) (sliceTest ψ y) := by
  ext x'
  rw [sliceTest_apply, partialTestTang_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have heq_s : (sliceTest ψ y : Euc2 → ℂ) = fun u : Euc2 ↦ ψ (y, u) :=
    funext (sliceTest_apply ψ y)
  rw [heq_s]
  let ι : Euc2 → ℝ × Euc2 := fun u ↦ (y, u)
  have hι : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ Euc2) x' :=
    (hasFDerivAt_const y x').prodMk (hasFDerivAt_id x')
  have hψ : HasFDerivAt (ψ : ℝ × Euc2 → ℂ) (fderiv ℝ (ψ : ℝ × Euc2 → ℂ) (y, x')) (y, x') :=
    (ψ.contDiff.differentiable (by simp) (y, x')).hasFDerivAt
  change _ = fderiv ℝ ((ψ : ℝ × Euc2 → ℂ) ∘ ι) x' (EuclideanSpace.single k 1)
  rw [(hψ.comp x' hι).fderiv]; rfl

private lemma blTest_transpose_partialTestTang (k : Fin 2)
    {m m_k : ℝ → ℝ → Euc2 → ℂ}
    (hmk : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      m_k x y ξ' = (2 * Real.pi * Complex.I * (ξ' k : ℂ)) * m x y ξ')
    (ψ : 𝓓(halfProdOpen Euc2, ℂ)) {z : ℝ × Euc2} (hz : 0 < z.1) :
    blTest (blTranspose m) (partialTestTang k ψ) z = -blTest (blTranspose m_k) ψ z := by
  simp only [blTest_apply]
  rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
  have hF : 𝓕 (sliceTest (partialTestTang k ψ) y) ξ' =
      (2 * Real.pi * Complex.I * (ξ' k : ℂ)) * 𝓕 (sliceTest ψ y) ξ' := by
    rw [sliceTest_partialTestTang, SchwartzMap.fourier_lineDerivOp_eq]
    have hgt : Function.HasTemperateGrowth (fun ξ : Euc2 ↦ ⟪ξ, EuclideanSpace.single k 1⟫_ℝ) :=
      ((innerSL ℝ).flip (EuclideanSpace.single k (1 : ℝ))).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hgt]
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, smul_eq_mul,
      Complex.real_smul]; ring
  rw [hF, blTranspose, blTranspose, hmk y hy z.1 hz (-ξ') (neg_ne_zero.mpr hξ')]
  simp only [PiLp.neg_apply, Complex.ofReal_neg]; ring

/-- Tangential distributional derivative identity for `blOp`. -/
theorem blOp_duality_tang {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (k : Fin 2) {m m_k : ℝ → ℝ → Euc2 → ℂ} {A A_k : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm_k : IsHardyMihlinSymbol m_k A_k)
    (hmk : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      m_k x y ξ' = (2 * Real.pi * Complex.I * (ξ' k : ℂ)) * m x y ξ')
    (f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2)) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) :
    ∫ z, blOp hq hm f z * partialTestTang k ψ z ∂(μHalf Euc2) =
      -(∫ z, blOp hq hm_k f z * ψ z ∂(μHalf Euc2)) := by
  rw [blOp_duality hq hm f (partialTestTang k ψ), blOp_duality hq hm_k f ψ, ← integral_neg]
  refine integral_congr_ae (ae_fst_pos_muHalf.mono fun z hz ↦ ?_)
  dsimp only; rw [blTest_transpose_partialTestTang k hmk ψ hz]; ring

private lemma hasDerivAt_fourier_sliceTest (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (ξ' : Euc2) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 𝓕 (sliceTest ψ x) ξ')
      (𝓕 (sliceTest (partialTestNorm ψ) x₀) ξ') x₀ := by
  obtain ⟨_, R, _, _, hsub⟩ := exists_support_cylinder_halfProd ψ
  have hd_props := fderiv_dir_test_props ψ (1, 0)
  obtain ⟨M, hM⟩ := hd_props.2.1.exists_bound_of_continuous hd_props.1.continuous
  let e : Euc2 → ℂ := fun x' ↦ Complex.exp (↑(-2 * Real.pi * ⟪x', ξ'⟫_ℝ) * Complex.I)
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((innerSL ℝ).flip ξ').continuous)).mul continuous_const)
  have he_norm : ∀ x' : Euc2, ‖e x'‖ = 1 := fun x' ↦ by
    dsimp only [e]
    rw [Complex.norm_exp, show (↑(-2 * Real.pi * ⟪x', ξ'⟫_ℝ) * Complex.I).re = 0 by simp,
      Real.exp_zero]
  let F : ℝ → Euc2 → ℂ := fun x x' ↦ e x' * ψ (x, x')
  let F' : ℝ → Euc2 → ℂ := fun x x' ↦ e x' * partialTestNorm ψ (x, x')
  have heq : (fun x : ℝ ↦ 𝓕 (sliceTest ψ x) ξ') = fun x ↦ ∫ x' : Euc2, F x x' :=
    funext fun x ↦ by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      exact integral_congr_ae (Eventually.of_forall fun x' ↦ by simp [F, e, sliceTest_apply])
  have heq' : 𝓕 (sliceTest (partialTestNorm ψ) x₀) ξ' = ∫ x' : Euc2, F' x₀ x' := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    exact integral_congr_ae (Eventually.of_forall fun x' ↦ by simp [F', e, sliceTest_apply])
  rw [heq, heq']
  let bd : Euc2 → ℝ := (closedBall (0 : Euc2) R).indicator fun _ ↦ max M 0
  have hbd_int : Integrable bd volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦
      (he_cont.mul (ψ.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have hc : Continuous (F x₀) :=
      he_cont.mul (ψ.continuous.comp (continuous_const.prodMk continuous_id))
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc2) R)
        fun x' hx' ↦ ?_)
    have hψne : ψ (x₀, x') ≠ 0 := fun h0 ↦ hx' (by simp [F, h0])
    exact (hsub (subset_tsupport _ hψne)).2
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (he_cont.mul ((partialTestNorm ψ).continuous.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ x' ∂volume, ∀ x ∈ Metric.ball x₀ 1, ‖F' x x'‖ ≤ bd x' :=
    Eventually.of_forall fun x' x _ ↦ by
      dsimp only [F', bd]; rw [norm_mul, he_norm, one_mul]
      by_cases hx' : x' ∈ closedBall (0 : Euc2) R
      · rw [indicator_of_mem hx', partialTestNorm_apply]; exact (hM (x, x')).trans (le_max_left M 0)
      · rw [indicator_of_notMem hx', partialTestNorm_apply]
        have hnot : (x, x') ∉ tsupport (ψ : ℝ × Euc2 → ℂ) := fun h ↦ hx' (hsub h).2
        simp [fderiv_of_notMem_tsupport ℝ hnot]
  have h_deriv : ∀ᵐ x' ∂volume, ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (F · x') (F' x x') x :=
    Eventually.of_forall fun x' x _ ↦ by
      have hψ : HasDerivAt (fun t : ℝ ↦ ψ (t, x')) (partialTestNorm ψ (x, x')) x := by
        have h1 : HasFDerivAt (fun t : ℝ ↦ (t, x')) (ContinuousLinearMap.inl ℝ ℝ Euc2) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const x' x)
        have h2 := (ψ.contDiff.differentiable (by simp) (x, x')).hasFDerivAt
        exact (h2.comp x h1).hasDerivAt
      exact hψ.const_mul (e x')
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbd_int h_deriv).2

private lemma blTest_transpose_partialTestNorm
    {m m_x : ℝ → ℝ → Euc2 → ℂ} {A A_x : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm_x : IsHardyMihlinSymbol m_x A_x)
    (hderiv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ m t y ξ') (m_x x y ξ') x)
    (ψ : 𝓓(halfProdOpen Euc2, ℂ)) {z : ℝ × Euc2} (hz : 0 < z.1) :
    blTest (blTranspose m) (partialTestNorm ψ) z = -blTest (blTranspose m_x) ψ z := by
  obtain ⟨δ, R, Cψ, hδ, hδR, hCψ0, hsub_ψ, _, hdecay_ψ⟩ := sliceTest_fourier_decay 2 ψ
  obtain ⟨δ', R', Cψ', hδ', _, hCψ'0, hsub_dψ, _, hdecay_dψ⟩ :=
    sliceTest_fourier_decay 2 (partialTestNorm ψ)
  let a : ℝ := min δ δ' / 2
  let b : ℝ := max R R' + 1
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by
    have h1 : a < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hδ')) (min_le_left _ _)
    have h2 : δ < b := lt_of_lt_of_le hδR (le_trans (le_max_left _ _) (by dsimp only [b]; linarith))
    linarith
  have hzero_ψ : ∀ x ∉ Icc a b, sliceTest ψ x = 0 := fun x hx ↦
    sliceTest_eq_zero_of_not_mem (hsub_ψ.trans (Set.prod_mono
      (Icc_subset_Icc (le_trans (half_le_self (lt_min hδ hδ').le) (min_le_left _ _))
        (le_trans (le_max_left _ _) (by dsimp only [b]; linarith)))
      (closedBall_subset_closedBall (le_trans (le_max_left _ _) (by dsimp only [b]; linarith))))) hx
  have hzero_dψ : ∀ x ∉ Icc a b, sliceTest (partialTestNorm ψ) x = 0 := fun x hx ↦
    sliceTest_eq_zero_of_not_mem (hsub_dψ.trans (Set.prod_mono
      (Icc_subset_Icc (le_trans (half_le_self (lt_min hδ hδ').le) (min_le_right _ _))
        (le_trans (le_max_right _ _) (by dsimp only [b]; linarith)))
      (closedBall_subset_closedBall
        (le_trans (le_max_right _ _) (by dsimp only [b]; linarith))))) hx
  have hψ_a : sliceTest ψ a = 0 := sliceTest_eq_zero_of_not_mem hsub_ψ fun h ↦ by
    have : a < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hδ')) (min_le_left _ _); linarith [h.1]
  have hψ_b : sliceTest ψ b = 0 := sliceTest_eq_zero_of_not_mem hsub_ψ fun h ↦ by
    have : R < b := lt_of_le_of_lt (le_max_left R R') (by dsimp only [b]; linarith); linarith [h.2]
  have hswap : ∀ {n : ℝ → ℝ → Euc2 → ℂ} {B : ℝ≥0} (hn : IsHardyMihlinSymbol n B)
      (χ : 𝓓(halfProdOpen Euc2, ℂ)) {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ)
      (hdecay_χ : ∀ (x : ℝ) (ξ' : Euc2), ‖𝓕 (sliceTest χ x) ξ'‖ ≤ Cχ / (1 + ‖ξ'‖ ^ 2) ^ 2),
      ∫ x in Icc a b, ∫ ξ' : Euc2,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * n x z.1 (-ξ') *
            𝓕 (sliceTest χ x) ξ' =
        ∫ ξ' : Euc2, ∫ x in Icc a b,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * n x z.1 (-ξ') *
            𝓕 (sliceTest χ x) ξ' := fun {n} {B} hn χ {Cχ} hCχ0 hdecay_χ ↦ by
    refine integral_integral_swap ?_
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mul_prod
      ((integrable_inv_one_add_norm_sq_pow finrank_euclid2_lt_op).const_mul
        ((B : ℝ) / a * Cχ))).mono' ?_ ?_
    · have hS : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume : Measure Euc2)),
          p ∈ Icc a b ×ˢ ({0}ᶜ : Set Euc2) :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
          (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
      rw [← Measure.restrict_eq_self_of_ae_mem hS]
      have hmap : ContinuousOn (fun p : ℝ × Euc2 ↦ ((p.1, z.1), -p.2))
          (Icc a b ×ˢ ({0}ᶜ : Set Euc2)) :=
        (continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd.neg
      have hn_c : ContinuousOn (fun p : ℝ × Euc2 ↦ n p.1 z.1 (-p.2))
          (Icc a b ×ˢ ({0}ᶜ : Set Euc2)) :=
        hn.2.2.comp hmap fun p hp ↦ ⟨⟨lt_of_lt_of_le ha hp.1.1, hz⟩, neg_ne_zero.mpr hp.2⟩
      have hexp_c : Continuous (fun p : ℝ × Euc2 ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, p.2⟫_ℝ : ℂ))) := by fun_prop
      exact ((hexp_c.continuousOn.mul hn_c).mul
        (continuous_fourier_sliceTest χ).continuousOn).aestronglyMeasurable
          (measurableSet_Icc.prod isOpen_compl_singleton.measurableSet)
    · have hS : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume : Measure Euc2)),
          p.1 ∈ Icc a b ∧ p.2 ≠ 0 :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
          (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
      refine hS.mono fun p ⟨hx, hξ'⟩ ↦ ?_
      dsimp only [Function.uncurry]
      rw [one_mul, norm_mul, norm_mul, norm_exp_two_pi_I_inner_op, one_mul]
      have hx0 : 0 < p.1 := lt_of_lt_of_le ha hx.1
      have hn0' : ‖n p.1 z.1 (-p.2)‖ ≤ (B : ℝ) / (p.1 + z.1) := by
        simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
          hn.2.1 p.1 hx0 z.1 hz 0 (by omega) (-p.2) (neg_ne_zero.mpr hξ')
      have hn0 : ‖n p.1 z.1 (-p.2)‖ ≤ (B : ℝ) / a :=
        hn0'.trans (div_le_div_of_nonneg_left B.coe_nonneg ha (by linarith [hx.1, hz]))
      calc ‖n p.1 z.1 (-p.2)‖ * ‖𝓕 (sliceTest χ p.1) p.2‖
          ≤ ((B : ℝ) / a) * (Cχ / (1 + ‖p.2‖ ^ 2) ^ 2) :=
            mul_le_mul hn0 (hdecay_χ p.1 p.2) (norm_nonneg _) (by positivity)
        _ = ((B : ℝ) / a * Cχ) * ((1 + ‖p.2‖ ^ 2) ^ 2)⁻¹ := by ring
  rw [blTest_eq_Icc_of_zero ha hzero_dψ z, blTest_eq_Icc_of_zero ha hzero_ψ z]
  simp only [blTranspose]
  rw [hswap hm (partialTestNorm ψ) hCψ'0 hdecay_dψ, hswap hm_x ψ hCψ0 hdecay_ψ, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
  have hIoc_eq : ∀ f : ℝ → ℂ, ∫ x in Icc a b, f x = ∫ x in a..b, f x := fun f ↦ by
    rw [intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hIoc_eq, hIoc_eq, ← intervalIntegral.integral_neg]
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ m t z.1 (-ξ')) (m_x x z.1 (-ξ')) x :=
    fun x hx ↦ by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hderiv z.1 hz (-ξ') (neg_ne_zero.mpr hξ') x (lt_of_lt_of_le ha hx.1)
  have hv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ 𝓕 (sliceTest ψ t) ξ')
      (𝓕 (sliceTest (partialTestNorm ψ) x) ξ') x := fun x _ ↦
    hasDerivAt_fourier_sliceTest ψ ξ' x
  have hu'_int : IntervalIntegrable (fun x : ℝ ↦ m_x x z.1 (-ξ')) volume a b := by
    have hmap : ContinuousOn (fun x : ℝ ↦ ((x, z.1), -ξ')) (Icc a b) :=
      (continuousOn_id.prodMk continuousOn_const).prodMk continuousOn_const
    exact (hm_x.2.2.comp hmap fun x hx ↦
      ⟨⟨lt_of_lt_of_le ha hx.1, hz⟩, neg_ne_zero.mpr hξ'⟩).intervalIntegrable_of_Icc hab.le
  have hv'_int :
      IntervalIntegrable (fun x : ℝ ↦ 𝓕 (sliceTest (partialTestNorm ψ) x) ξ') volume a b :=
    ((continuous_fourier_sliceTest (partialTestNorm ψ)).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  rw [hψ_b, hψ_a, FourierTransform.fourier_zero, zero_apply,
    mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have h1 : (fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * m x z.1 (-ξ') *
          𝓕 (sliceTest (partialTestNorm ψ) x) ξ') =
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
        (m x z.1 (-ξ') * 𝓕 (sliceTest (partialTestNorm ψ) x) ξ') := funext fun x ↦ by ring
  have h2 : (fun x : ℝ ↦
        -(Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) * m_x x z.1 (-ξ') *
          𝓕 (sliceTest ψ x) ξ')) =
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
        (-(m_x x z.1 (-ξ') * 𝓕 (sliceTest ψ x) ξ')) := funext fun x ↦ by ring
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hibp, intervalIntegral.integral_neg]

/-- Normal distributional derivative identity for `blOp`. -/
theorem blOp_duality_norm {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m m_x : ℝ → ℝ → Euc2 → ℂ} {A A_x : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm_x : IsHardyMihlinSymbol m_x A_x)
    (hderiv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ m t y ξ') (m_x x y ξ') x)
    (f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2)) (ψ : 𝓓(halfProdOpen Euc2, ℂ)) :
    ∫ z, blOp hq hm f z * partialTestNorm ψ z ∂(μHalf Euc2) =
      -(∫ z, blOp hq hm_x f z * ψ z ∂(μHalf Euc2)) := by
  rw [blOp_duality hq hm f (partialTestNorm ψ), blOp_duality hq hm_x f ψ, ← integral_neg]
  refine integral_congr_ae (ae_fst_pos_muHalf.mono fun z hz ↦ ?_)
  dsimp only; rw [blTest_transpose_partialTestNorm hm hm_x hderiv ψ hz]; ring

/-- Coordinate bijection $\mathbb{R}^3 \to \mathbb{R} \times \mathbb{R}^2$ placing $x_2$ first and
$(x_0, x_1)$ second. -/
def half3ToProd (x : Euclid3) : ℝ × Euc2 := (tsEuc3ToProd x).ofLp

/-- Inverse coordinate bijection $\mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}^3$. -/
def prodToHalf3 (z : ℝ × Euc2) : Euclid3 := tsEuc3ToProd.symm (WithLp.toLp 2 z)

@[simp]
lemma half3ToProd_prodToHalf3 (z : ℝ × Euc2) : half3ToProd (prodToHalf3 z) = z := by
  rw [half3ToProd, prodToHalf3, tsEuc3ToProd.apply_symm_apply]

@[simp]
lemma prodToHalf3_half3ToProd (x : Euclid3) : prodToHalf3 (half3ToProd x) = x := by
  rw [half3ToProd, prodToHalf3, WithLp.toLp_ofLp, tsEuc3ToProd.symm_apply_apply]

@[simp]
lemma half3ToProd_fst (x : Euclid3) : (half3ToProd x).1 = x 2 := by
  rw [half3ToProd]
  exact (euclid3ToProd_fst x).trans (verticalCoord_apply_of_pos (by omega : 0 < 3) x)

lemma half3ToProd_snd_apply (x : Euclid3) (k : Fin 2) : (half3ToProd x).2 k = x k.castSucc := by
  rw [half3ToProd]; change (tsEuc3ToProd x).snd k = x k.castSucc
  rw [euclid3ToProd_snd, tangentialCoord_apply]; rfl

/-- `half3ToProd` preserves Lebesgue measure on the upper half-space $\{x_2 > 0\}$. -/
theorem measurePreserving_half3ToProd :
    MeasurePreserving half3ToProd (volume.restrict {x : Euclid3 | 0 < x 2}) (μHalf Euc2) := by
  have hfull : MeasurePreserving half3ToProd (volume : Measure Euclid3)
      (volume : Measure (ℝ × Euc2)) :=
    (WithLp.volume_preserving_ofLp ℝ Euc2).comp measurePreserving_euclid3ToProd
  have hpre :
      half3ToProd ⁻¹' (halfProdOpen Euc2 : Set (ℝ × Euc2)) = {x : Euclid3 | 0 < x 2} := by
    ext x; simp only [Set.mem_preimage, SetLike.mem_coe, mem_halfProdOpen_iff, half3ToProd_fst]; rfl
  rw [μHalf_eq_restrict Euc2, ← hpre]
  exact hfull.restrict_preimage (halfProdOpen Euc2).isOpen.measurableSet

/-- `prodToHalf3` preserves Lebesgue measure from `μHalf Euc2` to the upper half-space. -/
theorem measurePreserving_prodToHalf3 :
    MeasurePreserving prodToHalf3 (μHalf Euc2) (volume.restrict {x : Euclid3 | 0 < x 2}) := by
  have hfull : MeasurePreserving prodToHalf3 (volume : Measure (ℝ × Euc2))
      (volume : Measure Euclid3) :=
    measurePreserving_euclid3ToProd_symm.comp (WithLp.volume_preserving_toLp ℝ Euc2)
  have hpre :
      prodToHalf3 ⁻¹' {x : Euclid3 | 0 < x 2} = (halfProdOpen Euc2 : Set (ℝ × Euc2)) := by
    ext z; simp only [Set.mem_preimage, SetLike.mem_coe, mem_halfProdOpen_iff]
    change 0 < (prodToHalf3 z) 2 ↔ 0 < z.1
    rw [← half3ToProd_fst, half3ToProd_prodToHalf3]
  rw [μHalf_eq_restrict Euc2, ← hpre]
  exact hfull.restrict_preimage
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).measurableSet

private def half3ToProdCLE : Euclid3 ≃L[ℝ] (ℝ × Euc2) :=
  tsEuc3ToProd.toContinuousLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (ℝ × Euc2)).toContinuousLinearEquiv

private lemma half3ToProdCLE_apply (x : Euclid3) : half3ToProdCLE x = half3ToProd x := rfl

private lemma half3ToProdCLE_symm_apply (z : ℝ × Euc2) :
    half3ToProdCLE.symm z = prodToHalf3 z := rfl

private lemma prodToHalf3_tang_single (k : Fin 2) :
    prodToHalf3 (0, EuclideanSpace.single k 1) = EuclideanSpace.single k.castSucc 1 := by
  apply tsEuc3ToProd.injective; apply (WithLp.ext_iff _).2
  change half3ToProd (prodToHalf3 (0, EuclideanSpace.single k 1)) =
    half3ToProd (EuclideanSpace.single k.castSucc 1)
  rw [half3ToProd_prodToHalf3]
  refine Prod.ext ?_ ?_
  · rw [half3ToProd_fst, PiLp.single_apply]; fin_cases k <;> simp
  · ext i; rw [half3ToProd_snd_apply, PiLp.single_apply, PiLp.single_apply]
    fin_cases k <;> fin_cases i <;> simp

private lemma prodToHalf3_norm_unit :
    prodToHalf3 (1, (0 : Euc2)) = EuclideanSpace.single (2 : Fin 3) 1 := by
  apply tsEuc3ToProd.injective; apply (WithLp.ext_iff _).2
  change half3ToProd (prodToHalf3 (1, (0 : Euc2))) =
    half3ToProd (EuclideanSpace.single (2 : Fin 3) 1)
  rw [half3ToProd_prodToHalf3]
  refine Prod.ext ?_ ?_
  · rw [half3ToProd_fst, PiLp.single_apply]; simp
  · ext i; rw [half3ToProd_snd_apply, PiLp.single_apply]; fin_cases i <;> simp

private lemma hasWeakDeriv_halfSpace_of_duality {q : ℝ} (hq : 1 < q) {k : Fin 3}
    {u w : ℝ × Euc2 → ℂ}
    (hu : MemLp u (ENNReal.ofReal q) (μHalf Euc2))
    (hw : MemLp w (ENNReal.ofReal q) (μHalf Euc2))
    (hibp : ∀ ψ : 𝓓(halfProdOpen Euc2, ℂ),
      match k with
      | ⟨0, _⟩ => ∫ z, u z * partialTestTang 0 ψ z ∂(μHalf Euc2) = -(∫ z, w z * ψ z ∂(μHalf Euc2))
      | ⟨1, _⟩ => ∫ z, u z * partialTestTang 1 ψ z ∂(μHalf Euc2) = -(∫ z, w z * ψ z ∂(μHalf Euc2))
      | ⟨2, _⟩ => ∫ z, u z * partialTestNorm ψ z ∂(μHalf Euc2) = -(∫ z, w z * ψ z ∂(μHalf Euc2))) :
    HasComplexMultiIndexWeakDeriv {x : Euclid3 | 0 < x 2} (unitMultiIndex k)
      (fun x ↦ u (half3ToProd x)) (fun x ↦ w (half3ToProd x)) := by
  let Ω : Set Euclid3 := {x : Euclid3 | 0 < x 2}
  have hpq : (1 : ℝ≥0∞) < ENNReal.ofReal q := ofReal_q_gt_one_op hq
  have hu3 : MemLp (fun x ↦ u (half3ToProd x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    hu.comp_measurePreserving measurePreserving_half3ToProd
  have hw3 : MemLp (fun x ↦ w (half3ToProd x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    hw.comp_measurePreserving measurePreserving_half3ToProd
  have hu3_loc : LocallyIntegrableOn (fun x ↦ u (half3ToProd x)) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu3.locallyIntegrable hpq.le)
  have hw3_loc : LocallyIntegrableOn (fun x ↦ w (half3ToProd x)) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hw3.locallyIntegrable hpq.le)
  have hcmplx : ∀ (φ : Euclid3 → ℝ), IsSmoothCompactSupportedOn Ω φ →
      ∫ x in Ω, u (half3ToProd x) * (multiIndexPartialDeriv (unitMultiIndex k) φ x : ℂ) =
        -(∫ x in Ω, w (half3ToProd x) * (φ x : ℂ)) := fun φ hφ ↦ by
    have hψ_cd : ContDiff ℝ ∞ (fun z : ℝ × Euc2 ↦ (φ (prodToHalf3 z) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hφ.2.1.comp half3ToProdCLE.symm.contDiff)
    have hψ_cs : HasCompactSupport (fun z : ℝ × Euc2 ↦ (φ (prodToHalf3 z) : ℂ)) :=
      (hφ.1.comp_homeomorph half3ToProdCLE.symm.toHomeomorph).comp_left Complex.ofReal_zero
    have hψ_sub :
        tsupport (fun z : ℝ × Euc2 ↦ (φ (prodToHalf3 z) : ℂ)) ⊆ halfProdOpen Euc2 := by
      refine (tsupport_comp_subset Complex.ofReal_zero (fun z ↦ φ (prodToHalf3 z))).trans ?_
      change tsupport (φ ∘ ⇑half3ToProdCLE.symm.toHomeomorph) ⊆ _
      rw [tsupport_comp_eq_preimage φ half3ToProdCLE.symm.toHomeomorph]
      intro z hz
      have hmem : 0 < (prodToHalf3 z) 2 := hφ.2.2 hz
      rw [SetLike.mem_coe, mem_halfProdOpen_iff, ← half3ToProd_fst, half3ToProd_prodToHalf3] at *
      exact hmem
    let ψ : 𝓓(halfProdOpen Euc2, ℂ) :=
      ⟨fun z ↦ (φ (prodToHalf3 z) : ℂ), hψ_cd, hψ_cs, hψ_sub⟩
    have hψ_apply : ∀ z : ℝ × Euc2, ψ z = (φ (prodToHalf3 z) : ℂ) := fun _ ↦ rfl
    have hderiv_chain : ∀ (v : ℝ × Euc2) (z : ℝ × Euc2),
        fderiv ℝ (ψ : ℝ × Euc2 → ℂ) z v =
          (fderiv ℝ φ (prodToHalf3 z) (prodToHalf3 v) : ℂ) := fun v z ↦ by
      have h1 : HasFDerivAt (fun w : ℝ × Euc2 ↦ prodToHalf3 w)
          (half3ToProdCLE.symm : (ℝ × Euc2) →L[ℝ] Euclid3) z := half3ToProdCLE.symm.hasFDerivAt
      have h2 : HasFDerivAt φ (fderiv ℝ φ (prodToHalf3 z)) (prodToHalf3 z) :=
        (hφ.2.1.differentiable (by simp) (prodToHalf3 z)).hasFDerivAt
      have h3 : HasFDerivAt (Complex.ofReal : ℝ → ℂ) Complex.ofRealCLM (φ (prodToHalf3 z)) :=
        Complex.ofRealCLM.hasFDerivAt
      have hcomp := (h3.comp z (h2.comp z h1)).fderiv
      change fderiv ℝ (Complex.ofReal ∘ φ ∘ prodToHalf3) z v = _
      rw [hcomp]; rfl
    have hmp := measurePreserving_prodToHalf3
    have hemb : MeasurableEmbedding prodToHalf3 :=
      half3ToProdCLE.symm.toHomeomorph.measurableEmbedding
    have hRHS_eq : ∫ x in Ω, w (half3ToProd x) * (φ x : ℂ) = ∫ z, w z * ψ z ∂(μHalf Euc2) := by
      rw [← hmp.integral_comp hemb (fun x ↦ w (half3ToProd x) * (φ x : ℂ))]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ by simp [hψ_apply])
    rw [hRHS_eq, multiIndexPartialDeriv_unitMultiIndex]
    have hLHS_eq : ∀ (g : ℝ × Euc2 → ℂ),
        (∀ z : ℝ × Euc2, (partialDerivReal k φ (prodToHalf3 z) : ℂ) = g z) →
        ∫ x in Ω, u (half3ToProd x) * (partialDerivReal k φ x : ℂ) =
          ∫ z, u z * g z ∂(μHalf Euc2) := by
      intro g hg
      rw [← hmp.integral_comp hemb (fun x ↦ u (half3ToProd x) * (partialDerivReal k φ x : ℂ))]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [half3ToProd_prodToHalf3, hg z]
    fin_cases k
    · rw [hLHS_eq (partialTestTang 0 ψ) fun z ↦ by
        rw [partialTestTang_apply, hderiv_chain, prodToHalf3_tang_single (0 : Fin 2)]; rfl]
      exact hibp ψ
    · rw [hLHS_eq (partialTestTang 1 ψ) fun z ↦ by
        rw [partialTestTang_apply, hderiv_chain, prodToHalf3_tang_single (1 : Fin 2)]; rfl]
      exact hibp ψ
    · rw [hLHS_eq (partialTestNorm ψ) fun z ↦ by
        rw [partialTestNorm_apply, hderiv_chain, prodToHalf3_norm_unit]; rfl]
      exact hibp ψ
  have hreal_part : ∀ (L : ℂ →L[ℝ] ℝ),
      HasMultiIndexWeakDeriv Ω (unitMultiIndex k)
        (fun x ↦ L (u (half3ToProd x))) (fun x ↦ L (w (half3ToProd x))) := fun L ↦ by
    refine ⟨L.locallyIntegrableOn_comp hu3_loc, L.locallyIntegrableOn_comp hw3_loc, fun φ hφ ↦ ?_⟩
    have h1 := congrArg L (hcmplx φ hφ)
    have hint_u : Integrable (fun x ↦ u (half3ToProd x) *
        (multiIndexPartialDeriv (unitMultiIndex k) φ x : ℂ)) (volume.restrict Ω) := by
      have hdφ := hφ.multiIndexPartialDeriv (unitMultiIndex k)
      have hsm := integrable_smul_of_locallyIntegrableOn hu3_loc
        hdφ.2.1.continuous hdφ.1 hdφ.2.2
      exact hsm.integrableOn.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Complex.real_smul, mul_comm])
    have hint_w : Integrable (fun x ↦ w (half3ToProd x) * (φ x : ℂ)) (volume.restrict Ω) := by
      have hsm := integrable_smul_of_locallyIntegrableOn hw3_loc
        hφ.2.1.continuous hφ.1 hφ.2.2
      exact hsm.integrableOn.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Complex.real_smul, mul_comm])
    rw [← L.integral_comp_comm hint_u, map_neg, ← L.integral_comp_comm hint_w] at h1
    have hL_mul : ∀ (c : ℂ) (r : ℝ), L (c * (r : ℂ)) = L c * r := fun c r ↦ by
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hL_mul] at h1
    rw [h1, multiIndexAbs_unitMultiIndex, pow_one]; ring
  exact ⟨hreal_part Complex.reCLM, hreal_part Complex.imCLM⟩

/-- Tangential weak derivative (`k : Fin 2`) of a transported boundary-layer operator on
$\{x_2 > 0\}$. -/
theorem blOp_hasWeakDeriv_tang {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (k : Fin 2) {m m_k : ℝ → ℝ → Euc2 → ℂ} {A A_k : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm_k : IsHardyMihlinSymbol m_k A_k)
    (hmk : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      m_k x y ξ' = (2 * Real.pi * Complex.I * (ξ' k : ℂ)) * m x y ξ')
    (f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2)) :
    HasComplexMultiIndexWeakDeriv {x : Euclid3 | 0 < x 2} (unitMultiIndex k.castSucc)
      (fun x ↦ blOp hq hm f (half3ToProd x)) (fun x ↦ blOp hq hm_k f (half3ToProd x)) := by
  refine hasWeakDeriv_halfSpace_of_duality hq (Lp.memLp _) (Lp.memLp _) fun ψ ↦ ?_
  fin_cases k
  · exact blOp_duality_tang hq 0 hm hm_k hmk f ψ
  · exact blOp_duality_tang hq 1 hm hm_k hmk f ψ

/-- Normal weak derivative ($\partial_{x_2}$) of a transported boundary-layer operator on
$\{x_2 > 0\}$. -/
theorem blOp_hasWeakDeriv_norm {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m m_x : ℝ → ℝ → Euc2 → ℂ} {A A_x : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) (hm_x : IsHardyMihlinSymbol m_x A_x)
    (hderiv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ m t y ξ') (m_x x y ξ') x)
    (f : Lp ℂ (ENNReal.ofReal q) (μHalf Euc2)) :
    HasComplexMultiIndexWeakDeriv {x : Euclid3 | 0 < x 2} (unitMultiIndex 2)
      (fun x ↦ blOp hq hm f (half3ToProd x)) (fun x ↦ blOp hq hm_x f (half3ToProd x)) :=
  hasWeakDeriv_halfSpace_of_duality hq (Lp.memLp _) (Lp.memLp _) fun ψ ↦
    blOp_duality_norm hq hm hm_x hderiv f ψ

/-- Second-order mixed weak derivative from iterated first-order weak derivatives. -/
theorem hasComplexMultiIndexWeakDeriv_add_unit {Ω : Set Euclid3} {k l : Fin 3}
    {u du d2u : Euclid3 → ℂ}
    (h1 : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) u du)
    (h2 : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex l) du d2u) :
    HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k + unitMultiIndex l) u d2u := by
  have hreal : ∀ {a b c : Euclid3 → ℝ},
      HasMultiIndexWeakDeriv Ω (unitMultiIndex k) a b →
      HasMultiIndexWeakDeriv Ω (unitMultiIndex l) b c →
      HasMultiIndexWeakDeriv Ω (unitMultiIndex k + unitMultiIndex l) a c := fun ha hb ↦ by
    refine ⟨ha.1, hb.2.1, fun φ hφ ↦ ?_⟩
    rw [multiIndexPartialDeriv_add (unitMultiIndex k) (unitMultiIndex l) hφ.2.1]
    have hstep1 := ha.2.2 (multiIndexPartialDeriv (unitMultiIndex l) φ)
      (hφ.multiIndexPartialDeriv (unitMultiIndex l))
    have hstep2 := hb.2.2 φ hφ
    rw [hstep1, hstep2, multiIndexAbs_add, pow_add]; ring
  exact ⟨hreal h1.1 h2.1, hreal h1.2 h2.2⟩
end WeakDerivativesAndTransport
end TauCeti.PDE
