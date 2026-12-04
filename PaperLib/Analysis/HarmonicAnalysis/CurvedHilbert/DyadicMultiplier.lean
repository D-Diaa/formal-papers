module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.AnisotropicLittlewoodPaley
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.Basic
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.OscillatoryDecay
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.RieszThorinVector

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# $L^2$ Dyadic Fourier-Multiplier Bounds, Calderon Convergence, and Reparametrization

This module provides the $L^2$ Fourier-multiplier bounds, $L^2$ Calderon-reproducing convergence
lemmas, $L^2$ base case of the curved dyadic maximal operator, odd-power curve reparametrization,
and dyadic principal-value limit on Schwartz functions for Hilbert transforms along homogeneous
curves in $\mathbb{R}^d$, proved entirely under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.curvedDyadicCancelOp`: cancelled unsigned dyadic operator $D_k f$, with
  $L^p$ and Fourier-symbol lemmas (`eLpNorm_curvedDyadicCancelOp_le`,
  `fourier_curvedDyadicCancelOp`).
* `PaperLib.MeasureTheory.exists_eLpNorm_sq_curvedDyadicCancelOp_two_le`,
  `PaperLib.MeasureTheory.exists_eLpNorm_curvedDyadicMaximal_two_le`,
  `PaperLib.MeasureTheory.exists_eLpNorm_sq_cancelOp_comp_LP_two_le`,
  `PaperLib.MeasureTheory.exists_eLpNorm_doubleLP_curvedDyadicOp_two_le`,
  `PaperLib.MeasureTheory.exists_eLpNorm_sum_curvedDyadicOp_two_le`: $L^2$ Plancherel and maximal
  bounds.
* `PaperLib.MeasureTheory.tendsto_L2_sum_cancelOp_comp_LP`,
  `PaperLib.MeasureTheory.tendsto_L2_sum_doubleLP_curvedDyadicOp`: $L^2$ Calderon-reproducing
  convergence.
* `PaperLib.MeasureTheory.isHomogeneousCurve_comp_oddRpow`,
  `PaperLib.MeasureTheory.curvedHilbertTransform_reparam_oddRpow`,
  `PaperLib.MeasureTheory.tendsto_sum_curvedDyadicOp_schwartz`: reparametrization and Schwartz PV
  limit.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ENNReal FourierTransform NNReal Real SchwartzMap

namespace PaperLib.MeasureTheory

/-! ### 1. Cancelled Dyadic Operator -/
section CancelledDyadicOp

private lemma eNorm_ofReal_complex {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  change (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r
  rw [Complex.nnNorm_real, ← Real.eNorm_eq_ofReal hr]; rfl

/-- The `k`-th cancelled unsigned dyadic operator along a curve `γ`:
`(D_k f)(x) = (A_k f)(x) - (2 log 2) (Φ_k * f)(x)`, whose Fourier symbol vanishes at `ξ = 0`. -/
def curvedDyadicCancelOp {d : ℕ} (α : Fin d → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  curvedDyadicAbsOp γ k f x - ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k f x

theorem curvedDyadicCancelOp_def {d : ℕ} (α : Fin d → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (k : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    curvedDyadicCancelOp α γ k f = fun x ↦
      curvedDyadicAbsOp γ k f x - ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k f x := by
  rfl

@[simp]
theorem curvedDyadicCancelOp_apply {d : ℕ} (α : Fin d → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (k : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicCancelOp α γ k f x =
      curvedDyadicAbsOp γ k f x - ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k f x := by
  rfl

theorem aestronglyMeasurable_curvedDyadicCancelOp {d : ℕ} (α : Fin d → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (curvedDyadicCancelOp α γ k f) volume :=
  (aestronglyMeasurable_curvedDyadicAbsOp hγ k hf).sub
    ((aestronglyMeasurable_anisotropicGaussianConv α k hf).const_mul _)

theorem eLpNorm_curvedDyadicCancelOp_le {d : ℕ} (α : Fin d → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (k : ℤ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (curvedDyadicCancelOp α γ k f) p volume ≤
      ENNReal.ofReal (4 * Real.log 2) * eLpNorm f p volume := by
  rw [curvedDyadicCancelOp_def]
  have hlog : 0 ≤ 2 * Real.log 2 := by positivity
  have h1 : eLpNorm (fun x ↦ ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k f x)
      p volume = ENNReal.ofReal (2 * Real.log 2) * eLpNorm (anisotropicGaussianConv α k f)
        p volume := by
    have hsmul := eLpNorm_const_smul ((2 * Real.log 2 : ℝ) : ℂ)
      (anisotropicGaussianConv α k f) p volume
    rwa [eNorm_ofReal_complex hlog] at hsmul
  calc eLpNorm (curvedDyadicAbsOp γ k f -
          fun x ↦ ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k f x) p volume
      ≤ eLpNorm (curvedDyadicAbsOp γ k f) p volume +
          eLpNorm (fun x ↦ ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k f x) p volume :=
        eLpNorm_sub_le hp
    _ ≤ ENNReal.ofReal (2 * Real.log 2) * eLpNorm f p volume +
          ENNReal.ofReal (2 * Real.log 2) * eLpNorm f p volume := by
        rw [h1]; exact add_le_add (eLpNorm_curvedDyadicAbsOp_le hγ k hp hf)
          (mul_le_mul_of_nonneg_left (eLpNorm_anisotropicGaussianConv_le α k hp hf) zero_le)
    _ = ENNReal.ofReal (4 * Real.log 2) * eLpNorm f p volume := by
        rw [← add_mul, ← ENNReal.ofReal_add hlog hlog]; congr 2; ring

private lemma norm_sq_curvedDyadicDilation_eq {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖curvedDyadicDilation α ((2 : ℝ) ^ k) ξ‖ ^ 2 =
      ∑ i : Fin d, (((2 : ℝ) ^ k) ^ α i * ξ i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [curvedDyadicDilation_apply, Real.norm_eq_abs, sq_abs]

theorem fourier_curvedDyadicCancelOp {d : ℕ} (α : Fin d → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (curvedDyadicCancelOp α γ k f) ξ = curvedDyadicCancelMult α γ k ξ * 𝓕 f ξ := by
  have hf1 : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  have hint_abs : Integrable (curvedDyadicAbsOp γ k f) volume := memLp_one_iff_integrable.mp <|
    (eLpNorm_curvedDyadicAbsOp_le hγ k le_rfl hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf1.eLpNorm_lt_top)
  have hint_conv : Integrable (anisotropicGaussianConv α k f) volume :=
    memLp_one_iff_integrable.mp <|
      (eLpNorm_anisotropicGaussianConv_le α k le_rfl hf.aestronglyMeasurable).trans_lt
        hf1.eLpNorm_lt_top
  have hsub : 𝓕 (curvedDyadicCancelOp α γ k f) ξ =
      𝓕 (curvedDyadicAbsOp γ k f) ξ -
        ((2 * Real.log 2 : ℝ) : ℂ) * 𝓕 (anisotropicGaussianConv α k f) ξ := by
    rw [curvedDyadicCancelOp_def, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
      show ((2 * Real.log 2 : ℝ) : ℂ) * ∫ x, Real.fourierChar (-inner ℝ x ξ) •
          anisotropicGaussianConv α k f x = ∫ x, Real.fourierChar (-inner ℝ x ξ) •
          (((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k f x) by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          simp only [Circle.smul_def, smul_eq_mul]; ring),
      ← integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hint_abs)
        ((Real.fourierIntegral_convergent_iff ξ).mpr (hint_conv.const_mul _))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [smul_sub])
  rw [hsub, fourier_curvedDyadicAbsOp hγ k hf ξ, fourier_anisotropicGaussianConv α k hf ξ,
    curvedDyadicCancelMult_apply, curvedDyadicAbsMult_apply, norm_sq_curvedDyadicDilation_eq]
  ring

end CancelledDyadicOp

/-! ### 2. $L^2$ Fourier-Multiplier Bridge and Bounds -/
section L2MultiplierBridge

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev dyadicShellSet (k : ℤ) : Set ℝ :=
  {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}

private lemma measurableSet_dyadicShellSet (k : ℤ) : MeasurableSet (dyadicShellSet k) :=
  (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet

private lemma volume_dyadicShellSet_lt_top (k : ℤ) : volume (dyadicShellSet k) < ∞ :=
  lt_of_le_of_lt (measure_mono fun _ ht ↦ abs_lt.mp ht.2) measure_Ioo_lt_top

private lemma integrableOn_inv_abs_dyadicShellSet (k : ℤ) :
    IntegrableOn (fun t : ℝ ↦ (|t|)⁻¹) (dyadicShellSet k) volume := by
  let _ : Fact (volume (dyadicShellSet k) < ∞) := ⟨volume_dyadicShellSet_lt_top k⟩
  refine Integrable.of_bound
    continuous_abs.measurable.inv.aestronglyMeasurable.restrict ((2 : ℝ) ^ k)⁻¹ ?_
  filter_upwards [ae_restrict_mem (measurableSet_dyadicShellSet k)] with t ht
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
  exact inv_anti₀ (zpow_pos two_pos k) ht.1

private lemma lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (mem_insert_self a s)), ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma memLp_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma Lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, f i : Lp ℂ p μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero ℂ p μ).mono fun _ hx ↦ hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with _ h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma memLp_top_mul {d : ℕ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h₁ : MemLp m₁ ∞ volume) (h₂ : MemLp m₂ ∞ volume) :
    MemLp (fun ξ ↦ m₁ ξ * m₂ ξ) ∞ volume := h₁.fun_mul (r := ∞) h₂

private lemma toLp_smul_toLp {d : ℕ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h₁ : MemLp m₁ ∞ volume) (h₂ : MemLp m₂ ∞ volume) :
    (h₁.toLp m₁ • h₂.toLp m₂ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      (memLp_top_mul h₁ h₂).toLp (fun ξ ↦ m₁ ξ * m₂ ξ) := Lp.ext <| by
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (h₁.toLp m₁) (h₂.toLp m₂), h₁.coeFn_toLp,
    h₂.coeFn_toLp, (memLp_top_mul h₁ h₂).coeFn_toLp] with _ ha hb hc hd
  rw [ha, Pi.smul_apply', hb, hc, hd, smul_eq_mul]

private lemma finset_sum_toLp {d : ℕ} {ι : Type*} (F : Finset ι)
    {m : ι → EuclideanSpace ℝ (Fin d) → ℂ} (hm : ∀ i, MemLp (m i) ∞ volume) :
    (∑ i ∈ F, (hm i).toLp (m i) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      (memLp_finset_sum_fun F fun i _ ↦ hm i).toLp (fun ξ ↦ ∑ i ∈ F, m i ξ) := Lp.ext <| by
  filter_upwards [Lp_coeFn_finset_sum F (fun i ↦ (hm i).toLp (m i)),
    (ae_ball_iff F.countable_toSet).mpr (fun i _ ↦ (hm i).coeFn_toLp),
    (memLp_finset_sum_fun F fun i _ ↦ hm i).coeFn_toLp] with _ h1 h2 h3
  rw [h1, h3]; exact Finset.sum_congr rfl fun i hi ↦ h2 i hi

private lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℂ} {l : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma measurePreserving_sub_curve_prod {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ)
    (ν : Measure ℝ) [SFinite ν] :
    MeasurePreserving (fun p : E d × ℝ ↦ (p.1 - γ p.2, p.2)) (volume.prod ν) (volume.prod ν) := by
  have hm : Measurable (fun p : E d × ℝ ↦ (p.1 - γ p.2, p.2)) :=
    (measurable_fst.sub (hγ.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hm,
    lintegral_prod_symm (fun a ↦ f (a.1 - γ a.2, a.2)) (hf.comp hm).aemeasurable,
    lintegral_prod_symm f hf.aemeasurable]
  exact lintegral_congr fun t ↦ by
    simpa only [sub_eq_add_neg] using lintegral_add_right_eq_self (fun x : E d ↦ f (x, t)) (-γ t)

private lemma ae_integrableOn_dyadicShell_of_memLp_two {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ)
    (k : ℤ) {f : E d → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume,
      IntegrableOn (fun t : ℝ ↦ f (x - γ t) / (t : ℂ)) (dyadicShellSet k) volume ∧
      IntegrableOn (fun t : ℝ ↦ f (x - γ t) / ((|t| : ℝ) : ℂ)) (dyadicShellSet k) volume := by
  set ν : Measure ℝ := volume.restrict (dyadicShellSet k)
  have hfin : IsFiniteMeasure ν := ⟨by simp [ν, volume_dyadicShellSet_lt_top k]⟩
  have hcomp_meas : AEStronglyMeasurable (fun p : E d × ℝ ↦ f (p.1 - γ p.2)) (volume.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.comp_measurePreserving (measurePreserving_sub_curve_prod hγ ν)
  have hlint : ∫⁻ x : E d, ∫⁻ t : ℝ, ‖f (x - γ t)‖ₑ ^ (2 : ℝ) ∂ν ∂volume < ∞ := by
    rw [← lintegral_prod _ (hcomp_meas.eNorm.pow_const 2),
      lintegral_prod_symm _ (hcomp_meas.eNorm.pow_const 2)]
    simp_rw [show ∀ t : ℝ, ∫⁻ x : E d, ‖f (x - γ t)‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ y : E d, ‖f y‖ₑ ^ (2 : ℝ) ∂volume from fun t ↦ by
      simpa only [sub_eq_add_neg] using
        lintegral_add_right_eq_self (fun y : E d ↦ ‖f y‖ₑ ^ (2 : ℝ)) (-γ t), lintegral_const]
    have hf_fin : ∫⁻ y : E d, ‖f y‖ₑ ^ (2 : ℝ) ∂volume < ∞ := by
      have h := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable, ENNReal.toReal_ofNat] at h
      have h2 := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) h.ne
      rwa [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
    exact ENNReal.mul_lt_top hf_fin (measure_lt_top ν univ)
  have hae_meas : ∀ᵐ x ∂volume, AEStronglyMeasurable (fun t : ℝ ↦ f (x - γ t)) ν := by
    obtain ⟨g, hg_sm, hfg⟩ := hcomp_meas
    exact (Measure.ae_ae_of_ae_prod hfg).mono fun _ hx ↦
      (hg_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (hx.mono fun _ h ↦ h.symm)
  filter_upwards [ae_lt_top' (hcomp_meas.eNorm.pow_const 2).lintegral_prod_right' hlint.ne,
    hae_meas] with x hfinx hmeasx
  have hint0 : Integrable (fun t : ℝ ↦ f (x - γ t)) ν :=
    (show MemLp (fun t : ℝ ↦ f (x - γ t)) 2 ν by
      change eLpNorm (fun t : ℝ ↦ f (x - γ t)) 2 ν < ∞
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeasx,
        ENNReal.toReal_ofNat]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfinx.ne).integrable one_le_two
  have hbd : ∀ᵐ t ∂ν, ‖f (x - γ t) / (t : ℂ)‖ ≤ ((2 : ℝ) ^ k)⁻¹ * ‖f (x - γ t)‖ ∧
      ‖f (x - γ t) / ((|t| : ℝ) : ℂ)‖ ≤ ((2 : ℝ) ^ k)⁻¹ * ‖f (x - γ t)‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_dyadicShellSet k)] with t ht
    have hinv : (|t|)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (zpow_pos two_pos k) ht.1
    exact ⟨by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]; gcongr,
      by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs, div_eq_inv_mul]; gcongr⟩
  have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ f (x - γ t) / (t : ℂ)) ν := by
    simp_rw [div_eq_mul_inv]
    exact hmeasx.mul Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ f (x - γ t) / ((|t| : ℝ) : ℂ)) ν := by
    simp_rw [div_eq_mul_inv]
    exact hmeasx.mul
      (Complex.continuous_ofReal.measurable.comp continuous_abs.measurable).inv.aestronglyMeasurable
  exact ⟨(hint0.norm.const_mul _).mono' hm1 (hbd.mono fun _ h ↦ h.1),
    (hint0.norm.const_mul _).mono' hm2 (hbd.mono fun _ h ↦ h.2)⟩

private lemma ae_curvedDyadicOp_congr {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ) (k : ℤ)
    {f g : E d → ℂ} (hfg : f =ᵐ[volume] g) :
    curvedDyadicOp γ k f =ᵐ[volume] curvedDyadicOp γ k g ∧
    curvedDyadicAbsOp γ k f =ᵐ[volume] curvedDyadicAbsOp γ k g := by
  set ν : Measure ℝ := volume.restrict (dyadicShellSet k)
  have hae : ∀ᵐ x ∂volume, ∀ᵐ t ∂ν, f (x - γ t) = g (x - γ t) :=
    Measure.ae_ae_of_ae_prod ((measurePreserving_sub_curve_prod hγ ν).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hfg))
  exact ⟨hae.mono fun _ hx ↦ by
      simp_rw [curvedDyadicOp_apply]; exact integral_congr_ae (hx.mono fun _ ht ↦ by simp [ht]),
    hae.mono fun _ hx ↦ by
      simp_rw [curvedDyadicAbsOp_apply]; exact integral_congr_ae (hx.mono fun _ ht ↦ by simp [ht])⟩

private lemma integrable_anisotropicGaussian_mul_of_memLp_two {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {f : E d → ℂ} (hf : MemLp f 2 volume) (x : E d) :
    Integrable (fun y : E d ↦ (anisotropicGaussian α k (x - y) : ℂ) * f y) volume := by
  have hint1 : Integrable (fun y : E d ↦ anisotropicGaussian α k (x - y)) volume := by
    simpa using (integrable_anisotropicGaussian α k).comp_sub_left x
  have hbd : ∀ y, anisotropicGaussian α k (x - y) ≤ ∏ i : Fin d, ((2 : ℝ) ^ k) ^ (-α i) := by
    intro y; rw [anisotropicGaussian_def]
    gcongr with a _
    · exact fun _ _ ↦ gaussian1D_nonneg _ _
    · have ht : 0 < ((2 : ℝ) ^ k) ^ α a := Real.rpow_pos_of_pos (zpow_pos two_pos k) _
      rw [gaussian1D_of_pos ht, Real.rpow_neg (zpow_nonneg zero_le_two k)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr ht.le)
        (Real.exp_le_one_iff.mpr
          (by nlinarith [Real.pi_pos, sq_nonneg ((x - y) a / ((2 : ℝ) ^ k) ^ α a)]))
  have hsm : AEStronglyMeasurable (fun y : E d ↦ (anisotropicGaussian α k (x - y) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hint1.aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq_norm hsm).mpr
    ((hint1.const_mul (∏ i : Fin d, ((2 : ℝ) ^ k) ^ (-α i))).mono' (hsm.norm.pow 2)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
          Real.norm_of_nonneg (anisotropicGaussian_nonneg α k _), sq]
        exact mul_le_mul_of_nonneg_right (hbd y)
          (anisotropicGaussian_nonneg α k (x - y))))).integrable_mul hf

private lemma exists_mkL2CLM {d : ℕ} (T : (E d → ℂ) → (E d → ℂ)) {C : ℝ≥0∞} (hC_ne : C ≠ ∞)
    (hT_bound : ∀ {f}, AEStronglyMeasurable f volume →
      eLpNorm (T f) 2 volume ≤ C * eLpNorm f 2 volume)
    (hT_add : ∀ {f g}, MemLp f 2 volume → MemLp g 2 volume →
      T (fun x ↦ f x + g x) =ᵐ[volume] fun x ↦ T f x + T g x)
    (hT_smul : ∀ (c : ℂ) {f}, MemLp f 2 volume →
      T (fun x ↦ c * f x) =ᵐ[volume] fun x ↦ c * T f x)
    (hT_congr : ∀ {f g}, MemLp f 2 volume → f =ᵐ[volume] g → T f =ᵐ[volume] T g) :
    ∃ L : Lp ℂ 2 (volume : Measure (E d)) →L[ℂ] Lp ℂ 2 (volume : Measure (E d)),
      ∀ (f : E d → ℂ) (hf : MemLp f 2 volume), (L (hf.toLp f) : E d → ℂ) =ᵐ[volume] T f := by
  have hmem : ∀ f : Lp ℂ 2 (volume : Measure (E d)), MemLp (T f) 2 volume := fun f ↦
    (hT_bound (Lp.aestronglyMeasurable f)).trans_lt
      (ENNReal.mul_lt_top hC_ne.lt_top (Lp.memLp f).eLpNorm_lt_top)
  let toLin : Lp ℂ 2 (volume : Measure (E d)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (E d)) :=
    { toFun := fun f ↦ (hmem f).toLp (T f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          hT_congr (Lp.memLp (f + g)) (Lp.coeFn_add f g), hT_add (Lp.memLp f) (Lp.memLp g),
          Lp.coeFn_add ((hmem f).toLp (T f)) ((hmem g).toLp (T g)),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with _ h1 h2 h3 h4 h5 h6
        exact h1.trans (h2.trans (h3.trans (by rw [h4, Pi.add_apply, h5, h6])))
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp,
          hT_congr (Lp.memLp (c • f)) (Lp.coeFn_smul c f), hT_smul c (Lp.memLp f),
          Lp.coeFn_smul c ((hmem f).toLp (T f)), (hmem f).coeFn_toLp] with _ h1 h2 h3 h4 h5
        exact h1.trans (h2.trans (h3.trans
          (by rw [RingHom.id_apply, h4, Pi.smul_apply, smul_eq_mul, h5]))) }
  exact ⟨toLin.mkContinuous C.toReal fun f ↦ by
      change ‖(hmem f).toLp (T f)‖ ≤ C.toReal * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC_ne (Lp.memLp f).eLpNorm_lt_top.ne)
        (hT_bound (Lp.aestronglyMeasurable f)),
    fun f hf ↦ ((hmem (hf.toLp f)).coeFn_toLp).trans
      (hT_congr (Lp.memLp (hf.toLp f)) hf.coeFn_toLp)⟩

private lemma clm_eq_fourierMultiplierCLM {d : ℕ} (T : (E d → ℂ) → (E d → ℂ))
    (L : Lp ℂ 2 (volume : Measure (E d)) →L[ℂ] Lp ℂ 2 (volume : Measure (E d)))
    {m : E d → ℂ} (hm : MemLp m ∞ volume)
    (hL_schwartz : ∀ φ : 𝓢(E d, ℂ), (L (φ.toLp 2) : E d → ℂ) =ᵐ[volume] T φ)
    (hT_int : ∀ φ : 𝓢(E d, ℂ), Integrable (T φ) volume)
    (hT_fourier : ∀ (φ : 𝓢(E d, ℂ)) (ξ : E d), 𝓕 (T φ) ξ = m ξ * 𝓕 (φ : E d → ℂ) ξ) :
    L = Lp.fourierMultiplierCLM ℂ (hm.toLp m) := by
  refine ContinuousLinearMap.coeFn_injective <|
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := E d) (p := 2) ENNReal.ofNat_ne_top).equalizer
      L.continuous (Lp.fourierMultiplierCLM ℂ (hm.toLp m)).continuous (funext fun φ ↦ ?_)
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  have hh₂ : MemLp (T φ) 2 volume := (Lp.memLp (L (φ.toLp 2))).ae_eq (hL_schwartz φ)
  have hS : L (φ.toLp 2) = hh₂.toLp (T φ) := Lp.ext ((hL_schwartz φ).trans hh₂.coeFn_toLp.symm)
  have key : (𝓕 (hh₂.toLp (T φ)) : Lp ℂ 2 (volume : Measure (E d))) =
      𝓕 (Lp.fourierMultiplierCLM ℂ (hm.toLp m) (φ.toLp 2)) := by
    rw [Lp.fourier_fourierMultiplierCLM, SchwartzMap.toLp_fourier_eq]; refine Lp.ext ?_
    filter_upwards [(hT_int φ).coeFn_fourier_toLp hh₂,
      Lp.coeFn_lpSMul (r := 2) (hm.toLp m) ((𝓕 φ).toLp 2),
      (𝓕 φ).coeFn_toLp 2, hm.coeFn_toLp] with ξ hhξ hmξ hφξ hm'
    rw [hhξ, hmξ, Pi.smul_apply', hm', hφξ, smul_eq_mul, hT_fourier φ ξ, SchwartzMap.fourier_coe]
  rw [hS]; exact (Lp.fourierTransformₗᵢ (E d) ℂ).injective key

private lemma continuous_dyadicMult_of_weight {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ) (k : ℤ)
    {w : ℝ → ℂ} (hw_meas : Measurable w) (hw_norm : ∀ t : ℝ, ‖w t‖ = |t|⁻¹) :
    Continuous fun ξ : E d ↦ ∫ t in dyadicShellSet k,
      Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) * w t :=
  continuous_of_dominated (bound := fun t : ℝ ↦ (|t|)⁻¹)
    (fun _ ↦ ((Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp
          hγ))))).mul hw_meas).aestronglyMeasurable.restrict)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, hw_norm])
    (integrableOn_inv_abs_dyadicShellSet k) (Eventually.of_forall fun _ ↦ by fun_prop)

private lemma memLp_curvedDyadicMult_top {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ) (k : ℤ) :
    MemLp (curvedDyadicMult γ k) ∞ volume :=
  memLp_top_of_bound (by
      rw [curvedDyadicMult_def]; simp_rw [div_eq_mul_inv]
      exact (continuous_dyadicMult_of_weight hγ k Complex.continuous_ofReal.measurable.inv
        fun _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs]).aestronglyMeasurable)
    (2 * Real.log 2) (Eventually.of_forall (norm_curvedDyadicMult_le γ k))

private lemma memLp_curvedDyadicAbsMult_top {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ) (k : ℤ) :
    MemLp (curvedDyadicAbsMult γ k) ∞ volume :=
  memLp_top_of_bound (by
      rw [curvedDyadicAbsMult_def]; simp_rw [div_eq_mul_inv]
      exact (continuous_dyadicMult_of_weight hγ k
        (Complex.continuous_ofReal.measurable.comp continuous_abs.measurable).inv
        fun _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs]).aestronglyMeasurable)
    (2 * Real.log 2) (Eventually.of_forall (norm_curvedDyadicAbsMult_le γ k))

private lemma memLp_gaussMult_top {d : ℕ} (α : Fin d → ℝ) (k : ℤ) :
    MemLp (fun ξ : E d ↦
      Complex.exp ((-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ k) ξ‖ ^ 2 : ℝ) : ℂ))
      ∞ volume := by
  have hdil : Continuous (curvedDyadicDilation α ((2 : ℝ) ^ k)) := by
    rw [curvedDyadicDilation_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))
  exact memLp_top_of_bound
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul (hdil.norm.pow 2)))).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr
        (by nlinarith [Real.pi_pos, sq_nonneg ‖curvedDyadicDilation α ((2 : ℝ) ^ k) ξ‖]))

private lemma memLp_curvedDyadicCancelMult_top {d : ℕ} (α : Fin d → ℝ) {γ : ℝ → E d}
    (hγ : Measurable γ) (k : ℤ) : MemLp (curvedDyadicCancelMult α γ k) ∞ volume := by
  rw [curvedDyadicCancelMult_def]
  exact (memLp_curvedDyadicAbsMult_top hγ k).sub ((memLp_gaussMult_top α k).const_mul _)

private lemma memLp_anisotropicGaussianShell_top {d : ℕ} (α : Fin d → ℝ) (j : ℤ) :
    MemLp (fun ξ : E d ↦ (anisotropicGaussianShell α j ξ : ℂ)) ∞ volume := by
  rw [show (fun ξ : E d ↦ (anisotropicGaussianShell α j ξ : ℂ)) =
      fun ξ ↦ Complex.exp ((-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ j) ξ‖ ^ 2 : ℝ) : ℂ) -
        Complex.exp ((-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ (j + 1)) ξ‖ ^ 2 : ℝ) : ℂ) from
    funext fun _ ↦ by rw [anisotropicGaussianShell_apply, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_exp]]
  exact (memLp_gaussMult_top α j).sub (memLp_gaussMult_top α (j + 1))

private lemma curvedDyadicOp_ae_eq_fourierMultiplier {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ)
    (k : ℤ) {f : E d → ℂ} (hf : MemLp f 2 volume) :
    curvedDyadicOp γ k f =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_curvedDyadicMult_top hγ k).toLp _) (hf.toLp f) := by
  obtain ⟨L, hL⟩ := exists_mkL2CLM (curvedDyadicOp γ k) ENNReal.ofReal_ne_top
    (fun h ↦ eLpNorm_curvedDyadicOp_le hγ k one_le_two h)
    (fun {g₁ g₂} hg₁ hg₂ ↦ by
      filter_upwards [ae_integrableOn_dyadicShell_of_memLp_two hγ k hg₁,
        ae_integrableOn_dyadicShell_of_memLp_two hγ k hg₂] with _ hx₁ hx₂
      simp only [curvedDyadicOp_apply, add_div]; exact integral_add hx₁.1 hx₂.1)
    (fun _ {_} _ ↦ Eventually.of_forall fun _ ↦ by
      simp only [curvedDyadicOp_apply, mul_div_assoc, integral_const_mul])
    (fun {_ _} _ hfg ↦ (ae_curvedDyadicOp_congr hγ k hfg).1)
  have hEq := clm_eq_fourierMultiplierCLM (curvedDyadicOp γ k) L (memLp_curvedDyadicMult_top hγ k)
    (fun φ ↦ hL φ (φ.memLp 2 volume))
    (fun φ ↦ memLp_one_iff_integrable.mp <|
      (eLpNorm_curvedDyadicOp_le hγ k le_rfl (φ.memLp 1 volume).aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (φ.memLp 1 volume).eLpNorm_lt_top))
    (fun φ ξ ↦ by
      simpa only [curvedDyadicMult_apply] using fourier_curvedDyadicOp hγ k φ.integrable ξ)
  exact (hL f hf).symm.trans (by rw [hEq])

private lemma curvedDyadicAbsOp_ae_eq_fourierMultiplier {d : ℕ} {γ : ℝ → E d} (hγ : Measurable γ)
    (k : ℤ) {f : E d → ℂ} (hf : MemLp f 2 volume) :
    curvedDyadicAbsOp γ k f =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_curvedDyadicAbsMult_top hγ k).toLp _) (hf.toLp f) := by
  obtain ⟨L, hL⟩ := exists_mkL2CLM (curvedDyadicAbsOp γ k) ENNReal.ofReal_ne_top
    (fun h ↦ eLpNorm_curvedDyadicAbsOp_le hγ k one_le_two h)
    (fun {g₁ g₂} hg₁ hg₂ ↦ by
      filter_upwards [ae_integrableOn_dyadicShell_of_memLp_two hγ k hg₁,
        ae_integrableOn_dyadicShell_of_memLp_two hγ k hg₂] with _ hx₁ hx₂
      simp only [curvedDyadicAbsOp_apply, add_div]; exact integral_add hx₁.2 hx₂.2)
    (fun _ {_} _ ↦ Eventually.of_forall fun _ ↦ by
      simp only [curvedDyadicAbsOp_apply, mul_div_assoc, integral_const_mul])
    (fun {_ _} _ hfg ↦ (ae_curvedDyadicOp_congr hγ k hfg).2)
  have hEq := clm_eq_fourierMultiplierCLM (curvedDyadicAbsOp γ k) L
    (memLp_curvedDyadicAbsMult_top hγ k) (fun φ ↦ hL φ (φ.memLp 2 volume))
    (fun φ ↦ memLp_one_iff_integrable.mp <|
      (eLpNorm_curvedDyadicAbsOp_le hγ k le_rfl (φ.memLp 1 volume).aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (φ.memLp 1 volume).eLpNorm_lt_top))
    (fun φ ξ ↦ by
      simpa only [curvedDyadicAbsMult_apply] using fourier_curvedDyadicAbsOp hγ k φ.integrable ξ)
  exact (hL f hf).symm.trans (by rw [hEq])

private lemma anisotropicGaussianConv_ae_eq_fourierMultiplier {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {f : E d → ℂ} (hf : MemLp f 2 volume) :
    anisotropicGaussianConv α k f =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_gaussMult_top α k).toLp _) (hf.toLp f) := by
  obtain ⟨L, hL⟩ := exists_mkL2CLM (anisotropicGaussianConv α k) ENNReal.one_ne_top
    (fun h ↦ by simpa only [one_mul] using eLpNorm_anisotropicGaussianConv_le α k one_le_two h)
    (fun {g₁ g₂} hg₁ hg₂ ↦ Eventually.of_forall fun x ↦ by
      simp only [anisotropicGaussianConv_apply, mul_add]
      exact integral_add (integrable_anisotropicGaussian_mul_of_memLp_two α k hg₁ x)
        (integrable_anisotropicGaussian_mul_of_memLp_two α k hg₂ x))
    (fun _ {_} _ ↦ Eventually.of_forall fun _ ↦ by
      simp only [anisotropicGaussianConv_apply]
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
    (fun {_ _} _ hfg ↦ Eventually.of_forall fun _ ↦ by
      simp only [anisotropicGaussianConv_apply]
      exact integral_congr_ae (hfg.mono fun _ hy ↦ by dsimp only; rw [hy]))
  have hEq := clm_eq_fourierMultiplierCLM (anisotropicGaussianConv α k) L
    (memLp_gaussMult_top α k) (fun φ ↦ hL φ (φ.memLp 2 volume))
    (fun φ ↦ memLp_one_iff_integrable.mp <|
      (eLpNorm_anisotropicGaussianConv_le α k le_rfl
        (φ.memLp 1 volume).aestronglyMeasurable).trans_lt (φ.memLp 1 volume).eLpNorm_lt_top)
    (fun φ ξ ↦ by
      rw [fourier_anisotropicGaussianConv α k φ.integrable ξ, norm_sq_curvedDyadicDilation_eq])
  exact (hL f hf).symm.trans (by rw [hEq])

private lemma ae_eq_fourierMultiplier_sub_smul {d : ℕ} {m₁ m₂ m : E d → ℂ}
    (h₁ : MemLp m₁ ∞ volume) (h₂ : MemLp m₂ ∞ volume) (hm : MemLp m ∞ volume) (c : ℂ)
    (hdef : ∀ ξ, m ξ = m₁ ξ - c * m₂ ξ) {g₁ g₂ : E d → ℂ} {f : Lp ℂ 2 (volume : Measure (E d))}
    (hg₁ : g₁ =ᵐ[volume] Lp.fourierMultiplierCLM ℂ (h₁.toLp m₁) f)
    (hg₂ : g₂ =ᵐ[volume] Lp.fourierMultiplierCLM ℂ (h₂.toLp m₂) f) :
    (fun x ↦ g₁ x - c * g₂ x) =ᵐ[volume] Lp.fourierMultiplierCLM ℂ (hm.toLp m) f := by
  have hsym : hm.toLp m = h₁.toLp m₁ + (-c) • h₂.toLp m₂ := Lp.ext <| by
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_add (h₁.toLp m₁) ((-c) • h₂.toLp m₂),
      Lp.coeFn_smul (-c) (h₂.toLp m₂), h₁.coeFn_toLp, h₂.coeFn_toLp] with ξ ha hb hc hd he
    rw [ha, hb, Pi.add_apply, hc, Pi.smul_apply, smul_eq_mul, hd, he, hdef ξ]; ring
  rw [hsym, Lp.fourierMultiplierCLM_add, Lp.fourierMultiplierCLM_smul, add_apply, smul_apply]
  filter_upwards [hg₁, hg₂, Lp.coeFn_add (Lp.fourierMultiplierCLM ℂ (h₁.toLp m₁) f)
      ((-c) • Lp.fourierMultiplierCLM ℂ (h₂.toLp m₂) f),
    Lp.coeFn_smul (-c) (Lp.fourierMultiplierCLM ℂ (h₂.toLp m₂) f)] with _ ha hb hc hd
  rw [ha, hb, hc, Pi.add_apply, hd, Pi.smul_apply, smul_eq_mul]; ring

private lemma curvedDyadicCancelOp_ae_eq_fourierMultiplier {d : ℕ} (α : Fin d → ℝ)
    {γ : ℝ → E d} (hγ : Measurable γ) (k : ℤ) {f : E d → ℂ} (hf : MemLp f 2 volume) :
    curvedDyadicCancelOp α γ k f =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_curvedDyadicCancelMult_top α hγ k).toLp _) (hf.toLp f) :=
  ae_eq_fourierMultiplier_sub_smul (memLp_curvedDyadicAbsMult_top hγ k) (memLp_gaussMult_top α k)
    (memLp_curvedDyadicCancelMult_top α hγ k) ((2 * Real.log 2 : ℝ) : ℂ)
    (fun ξ ↦ curvedDyadicCancelMult_apply α γ k ξ)
    (curvedDyadicAbsOp_ae_eq_fourierMultiplier hγ k hf)
    (anisotropicGaussianConv_ae_eq_fourierMultiplier α k hf)

private lemma anisotropicLP_ae_eq_fourierMultiplier {d : ℕ} (α : Fin d → ℝ) (j : ℤ)
    {f : E d → ℂ} (hf : MemLp f 2 volume) :
    anisotropicLP α j f =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_anisotropicGaussianShell_top α j).toLp _) (hf.toLp f) := by
  simpa only [anisotropicLP_def, one_mul] using
    ae_eq_fourierMultiplier_sub_smul (memLp_gaussMult_top α j) (memLp_gaussMult_top α (j + 1))
      (memLp_anisotropicGaussianShell_top α j) 1
      (fun _ ↦ by rw [anisotropicGaussianShell_apply, Complex.ofReal_sub, Complex.ofReal_exp,
        Complex.ofReal_exp, one_mul])
      (anisotropicGaussianConv_ae_eq_fourierMultiplier α j hf)
      (anisotropicGaussianConv_ae_eq_fourierMultiplier α (j + 1) hf)

private lemma cancelOp_comp_LP_ae_eq_fourierMultiplier {d : ℕ} (α : Fin d → ℝ) {γ : ℝ → E d}
    (hγ : Measurable γ) (j k : ℤ) {f : E d → ℂ} (hf : MemLp f 2 volume) :
    curvedDyadicCancelOp α γ k (anisotropicLP α (j + k) f) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ ((memLp_top_mul (memLp_curvedDyadicCancelMult_top α hγ k)
          (memLp_anisotropicGaussianShell_top α (j + k))).toLp _) (hf.toLp f) := by
  have hLP_mem : MemLp (anisotropicLP α (j + k) f) 2 volume :=
    (eLpNorm_anisotropicLP_le α (j + k) one_le_two hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)
  refine (curvedDyadicCancelOp_ae_eq_fourierMultiplier α hγ k hLP_mem).trans ?_
  rw [show hLP_mem.toLp _ =
      Lp.fourierMultiplierCLM ℂ ((memLp_anisotropicGaussianShell_top α (j + k)).toLp _) (hf.toLp f)
    from Lp.ext (hLP_mem.coeFn_toLp.trans (anisotropicLP_ae_eq_fourierMultiplier α (j + k) hf)),
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, toLp_smul_toLp]

private lemma doubleLP_curvedDyadicOp_ae_eq_fourierMultiplier {d : ℕ} (α : Fin d → ℝ)
    {γ : ℝ → E d} (hγ : Measurable γ) (a b k : ℤ) {f : E d → ℂ} (hf : MemLp f 2 volume) :
    anisotropicLP α (k + a) (curvedDyadicOp γ k (anisotropicLP α (k + b) f)) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ
        ((memLp_top_mul (memLp_top_mul (memLp_anisotropicGaussianShell_top α (k + a))
          (memLp_curvedDyadicMult_top hγ k))
          (memLp_anisotropicGaussianShell_top α (k + b))).toLp _) (hf.toLp f) := by
  have h1_mem : MemLp (anisotropicLP α (k + b) f) 2 volume :=
    (eLpNorm_anisotropicLP_le α (k + b) one_le_two hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)
  have h2_mem : MemLp (curvedDyadicOp γ k (anisotropicLP α (k + b) f)) 2 volume :=
    (eLpNorm_curvedDyadicOp_le hγ k one_le_two h1_mem.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1_mem.eLpNorm_lt_top)
  refine (anisotropicLP_ae_eq_fourierMultiplier α (k + a) h2_mem).trans ?_
  rw [show h2_mem.toLp _ =
      Lp.fourierMultiplierCLM ℂ ((memLp_curvedDyadicMult_top hγ k).toLp _) (h1_mem.toLp _)
      from Lp.ext (h2_mem.coeFn_toLp.trans (curvedDyadicOp_ae_eq_fourierMultiplier hγ k h1_mem)),
    show h1_mem.toLp _ =
      Lp.fourierMultiplierCLM ℂ ((memLp_anisotropicGaussianShell_top α (k + b)).toLp _) (hf.toLp f)
      from Lp.ext (h1_mem.coeFn_toLp.trans (anisotropicLP_ae_eq_fourierMultiplier α (k + b) hf)),
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, toLp_smul_toLp, toLp_smul_toLp]

private lemma eLpNorm_sq_fourierMultiplierCLM_le {d : ℕ} (F : Finset ℤ) (m : ℤ → E d → ℂ)
    (hm : ∀ k, MemLp (m k) ∞ volume) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ ξ : E d, ∑ k ∈ F, ‖m k ξ‖ ^ 2 ≤ M ^ 2)
    (f : Lp ℂ 2 (volume : Measure (E d))) (g : ℤ → E d → ℂ)
    (hg : ∀ k ∈ F, g k =ᵐ[volume] Lp.fourierMultiplierCLM ℂ ((hm k).toLp (m k)) f) :
    eLpNorm (fun x ↦ (∑ k ∈ F, ‖g k x‖ ^ 2) ^ (1 / 2 : ℝ)) 2 volume ≤
      ENNReal.ofReal M * eLpNorm f 2 volume := by
  let h : ℤ → E d → ℂ := fun k ↦ (Lp.fourierMultiplierCLM ℂ ((hm k).toLp (m k)) f : E d → ℂ)
  have hg_ae : (fun x ↦ (∑ k ∈ F, ‖g k x‖ ^ 2) ^ (1 / 2 : ℝ)) =ᵐ[volume]
      fun x ↦ (∑ k ∈ F, ‖h k x‖ ^ 2) ^ (1 / 2 : ℝ) :=
    ((ae_ball_iff F.countable_toSet).mpr hg).mono fun _ hx ↦
      congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun k hk ↦ by dsimp only [h]; rw [hx k hk])
  rw [eLpNorm_congr_ae hg_ae]
  have hS_meas : AEStronglyMeasurable (fun x : E d ↦ (∑ k ∈ F, ‖h k x‖ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum F fun _ _ ↦ (Lp.aestronglyMeasurable _).norm.pow 2)
  have hS_sq : ∫⁻ x : E d, ‖(∑ k ∈ F, ‖h k x‖ ^ 2) ^ (1 / 2 : ℝ)‖ₑ ^ (2 : ℝ) =
      ∑ k ∈ F, ∫⁻ x : E d, ‖h k x‖ₑ ^ (2 : ℝ) := by
    simp_rw [show ∀ x : E d, ‖(∑ k ∈ F, ‖h k x‖ ^ 2) ^ (1 / 2 : ℝ)‖ₑ ^ (2 : ℝ) =
        ∑ k ∈ F, ‖h k x‖ₑ ^ (2 : ℝ) from fun x ↦ by
      have hnn : 0 ≤ ∑ k ∈ F, ‖h k x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn _), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg hnn _) 2, ← Real.rpow_natCast, Nat.cast_ofNat,
        ← Real.rpow_mul hnn, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]]
    exact lintegral_finset_sum_ae F fun _ _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  have hterm : ∀ k ∈ F, ∫⁻ x : E d, ‖h k x‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ : E d, ‖m k ξ‖ₑ ^ (2 : ℝ) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ‖ₑ ^ (2 : ℝ) :=
    fun k _ ↦ by
      have hpl : eLpNorm (h k) 2 volume =
          eLpNorm (𝓕 (Lp.fourierMultiplierCLM ℂ ((hm k).toLp (m k)) f) :
            Lp ℂ 2 (volume : Measure (E d))) 2 volume := by
        dsimp only [h]
        rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
      rw [Lp.fourier_fourierMultiplierCLM] at hpl
      have hsq := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) hpl
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable _),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      rw [hsq]; refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_lpSMul (r := 2) ((hm k).toLp (m k)) (𝓕 f),
        (hm k).coeFn_toLp] with _ h1 h2
      rw [h1, Pi.smul_apply', h2, smul_eq_mul, eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hS_meas,
    ENNReal.toReal_ofNat, hS_sq]
  have hsum_le : ∑ k ∈ F, ∫⁻ x : E d, ‖h k x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (M ^ 2) *
        ∫⁻ ξ : E d, ‖(𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ‖ₑ ^ (2 : ℝ) := by
    rw [Finset.sum_congr rfl hterm,
      ← lintegral_finset_sum_ae F (f := fun k ξ ↦ ‖m k ξ‖ₑ ^ (2 : ℝ) *
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ‖ₑ ^ (2 : ℝ))
        fun k _ ↦ ((hm k).aestronglyMeasurable.eNorm.pow_const 2).mul
          ((Lp.aestronglyMeasurable _).eNorm.pow_const 2),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← Finset.sum_mul,
      show ∑ k ∈ F, ‖m k ξ‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ k ∈ F, ‖m k ξ‖ ^ 2) by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hbound ξ)) zero_le
  have hpl_f : (∫⁻ ξ : E d, ‖(𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      eLpNorm f 2 volume := by
    have hEq : eLpNorm (𝓕 f : Lp ℂ 2 (volume : Measure (E d))) 2 volume = eLpNorm f 2 volume := by
      rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat] at hEq
  calc (∑ k ∈ F, ∫⁻ x, ‖h k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (M ^ 2) * ∫⁻ ξ,
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure (E d))) ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsum_le (by norm_num)
    _ = ENNReal.ofReal M * eLpNorm f 2 volume := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpl_f, ENNReal.ofReal_pow hM,
          ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          ENNReal.rpow_one]

private lemma sum_anisotropicGaussianShell_Icc_shift {d : ℕ} (α : Fin d → ℝ) (N : ℕ) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (j + k) ξ =
      ∑ r ∈ Finset.Icc (-(N : ℤ) + k) ((N : ℤ) + k), anisotropicGaussianShell α r ξ :=
  Finset.sum_nbij (· + k) (fun _ hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun r hr ↦ ⟨r - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega)), by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

private lemma tendsto_sum_anisotropicGaussianShell_shift {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) (k : ℤ) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      anisotropicGaussianShell α (j + k) ξ) atTop (𝓝 1) := by
  have h1 := tendsto_sum_anisotropicGaussianShell hα hξ
  let m : ℕ := k.natAbs
  have hm : (m : ℤ) = |k| := Int.natCast_natAbs k
  have hk1 : -|k| ≤ k := neg_abs_le k; have hk2 : k ≤ |k| := le_abs_self k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1.comp (tendsto_sub_atTop_nat m))
    (h1.comp (tendsto_add_atTop_nat m)) ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with N hN
    rw [Function.comp_apply, sum_anisotropicGaussianShell_Icc_shift]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
      simp only [Finset.mem_Icc] at hr ⊢; rw [Nat.cast_sub hN, hm] at hr; omega)
      fun r _ _ ↦ anisotropicGaussianShell_nonneg hα r ξ
  · filter_upwards with N
    rw [Function.comp_apply, sum_anisotropicGaussianShell_Icc_shift]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
      simp only [Finset.mem_Icc] at hr ⊢; push_cast; rw [hm]; omega)
      fun r _ _ ↦ anisotropicGaussianShell_nonneg hα r ξ

private lemma sum_two_rpow_neg_abs_le {r : ℝ} (hr : 0 < r) (F : Finset ℤ) :
    ∑ j ∈ F, (2 : ℝ) ^ (-r * |(j : ℝ)|) ≤ 2 / (1 - (2 : ℝ) ^ (-r)) := by
  let q : ℝ := (2 : ℝ) ^ (-r)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hr)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hgeom : ∀ S : Finset ℕ, ∑ n ∈ S, q ^ n ≤ 1 / (1 - q) := fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty]; exact div_nonneg zero_le_one h1q.le
    · let M := S.max' hne + 1
      calc ∑ n ∈ S, q ^ n ≤ ∑ n ∈ Finset.range M, q ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.le_max' S n hn))) fun _ _ _ ↦ pow_nonneg hq_nn _
        _ = (1 - q ^ M) / (1 - q) := by
            rw [geom_sum_eq hq_lt.ne M, ← neg_sub 1 (q ^ M), ← neg_sub 1 q, neg_div_neg_eq]
        _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn M]) h1q.le
  have hside : ∀ (P : ℤ → Prop) [DecidablePred P],
      (∀ a ∈ F, P a → ∀ b ∈ F, P b → a.natAbs = b.natAbs → a = b) →
      ∑ j ∈ F.filter P, (2 : ℝ) ^ (-r * |(j : ℝ)|) ≤ 1 / (1 - q) := fun P _ hinj ↦ by
    refine (Eq.trans ?_ (Finset.sum_image (s := F.filter P) (f := fun n ↦ q ^ n) (g := Int.natAbs)
      (fun a ha b hb hab ↦ hinj a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2 hab)).symm).le.trans (hgeom _)
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show |(j : ℝ)| = (j.natAbs : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs,
        Int.cast_natCast]]
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  rw [← Finset.sum_filter_add_sum_filter_not F (fun j ↦ (0 : ℤ) ≤ j)]
  exact (add_le_add (hside _ fun _ _ ha _ _ hb h ↦ by omega)
    (hside _ fun _ _ ha _ _ hb h ↦ by omega)).trans_eq (by dsimp [q]; ring)

/-- Uniform $L^2$ square-function bound for the cancelled unsigned dyadic operators
`curvedDyadicCancelOp α γ k`. -/
theorem exists_eLpNorm_sq_curvedDyadicCancelOp_two_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ),
      AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦ (∑ k ∈ F, ‖curvedDyadicCancelOp α γ k f x‖ ^ 2) ^ (1 / 2 : ℝ)) 2 volume ≤
        (C : ℝ≥0∞) * eLpNorm f 2 volume := by
  have hα_pos : ∀ i, 0 < α i := ((isHomogeneousCurve_iff α γ).mp hγ).1
  obtain ⟨C₀, hC₀_nn, ε, hε_pos, hdecay⟩ :=
    exists_decay_curvedDyadicCancelMult_mul_shell hd hα_gt hγ
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(ε / 2)) := by
    rw [sub_pos, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (half_pos hε_pos))
  let M : ℝ := Real.sqrt C₀ * (2 / (1 - (2 : ℝ) ^ (-(ε / 2))))
  have hM_nn : 0 ≤ M := by positivity
  let C : ℝ≥0 := max M.toNNReal 1
  have hC_pos : (0 : ℝ≥0) < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_le : ENNReal.ofReal M ≤ (C : ℝ≥0∞) := by
    rw [← Real.coe_toNNReal M hM_nn, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
  refine ⟨C, fun F f _ ↦ ?_⟩
  by_cases hf2 : MemLp f 2 volume
  · have hpt_bound : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ∑ k ∈ F, ‖curvedDyadicCancelMult α γ k ξ‖ ^ 2 ≤ M ^ 2 := fun ξ ↦ by
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp only [curvedDyadicCancelMult_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero]; exact sq_nonneg M
      · have hsqrt : (∑ k ∈ F, ‖curvedDyadicCancelMult α γ k ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤ M := by
          let v : ℤ → EuclideanSpace ℝ F := fun j ↦ WithLp.toLp 2 fun k : F ↦
            ‖curvedDyadicCancelMult α γ k ξ‖ * anisotropicGaussianShell α (j + k) ξ
          have hnorm_sum : ∀ N : ℕ, ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), v j‖ ≤ M := fun N ↦ by
            calc ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), v j‖
                ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖v j‖ := norm_sum_le _ _
              _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                    Real.sqrt C₀ * (2 : ℝ) ^ (-(ε / 2) * |(j : ℝ)|) :=
                      Finset.sum_le_sum fun j _ ↦ by
                  rw [PiLp.norm_eq_of_L2]
                  have hsq_j : ∑ k : F, ‖v j k‖ ^ 2 ≤ C₀ * (2 : ℝ) ^ (-ε * |(j : ℝ)|) := by
                    rw [show ∑ k : F, ‖v j k‖ ^ 2 = ∑ k ∈ F, ‖curvedDyadicCancelMult α γ k ξ‖ ^ 2 *
                        anisotropicGaussianShell α (j + k) ξ ^ 2 by
                      rw [← Finset.sum_attach F]
                      exact Finset.sum_congr rfl fun k _ ↦ by
                        simp only [v, Real.norm_eq_abs, sq_abs, mul_pow]]
                    exact hdecay j F ξ
                  calc Real.sqrt (∑ k : F, ‖v j k‖ ^ 2)
                      ≤ Real.sqrt (C₀ * (2 : ℝ) ^ (-ε * |(j : ℝ)|)) := Real.sqrt_le_sqrt hsq_j
                    _ = Real.sqrt C₀ * (2 : ℝ) ^ (-(ε / 2) * |(j : ℝ)|) := by
                        rw [Real.sqrt_mul hC₀_nn]; congr 1
                        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
              _ = Real.sqrt C₀ * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                    (2 : ℝ) ^ (-(ε / 2) * |(j : ℝ)|) := (Finset.mul_sum _ _ _).symm
              _ ≤ M := mul_le_mul_of_nonneg_left
                  (sum_two_rpow_neg_abs_le (half_pos hε_pos) _) (Real.sqrt_nonneg _)
          have hnorm_eq : ∀ N : ℕ, ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), v j‖ =
              Real.sqrt (∑ k ∈ F, (‖curvedDyadicCancelMult α γ k ξ‖ *
                ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                  anisotropicGaussianShell α (j + k) ξ) ^ 2) := fun N ↦ by
            rw [PiLp.norm_eq_of_L2, ← Finset.sum_attach F]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
              rw [WithLp.ofLp_sum, Finset.sum_apply, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
          have hsq_lim : ∀ S : Finset ℤ, Tendsto (fun N : ℕ ↦ ∑ k ∈ S,
              (‖curvedDyadicCancelMult α γ k ξ‖ *
                ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (j + k) ξ) ^ 2)
              atTop (𝓝 (∑ k ∈ S, ‖curvedDyadicCancelMult α γ k ξ‖ ^ 2)) := fun S ↦ by
            classical
            induction S using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact Tendsto.add (by simpa only [mul_one] using
                ((tendsto_sum_anisotropicGaussianShell_shift hα_pos hξ a).const_mul
                  ‖curvedDyadicCancelMult α γ a ξ‖).pow 2) ih
          rw [← Real.sqrt_eq_rpow]
          exact le_of_tendsto (((Real.continuous_sqrt.tendsto _).comp (hsq_lim F)).congr
            fun N ↦ (hnorm_eq N).symm) (Eventually.of_forall hnorm_sum)
        have hnn : 0 ≤ ∑ k ∈ F, ‖curvedDyadicCancelMult α γ k ξ‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hsqrt 2
        rwa [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hnn,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at hsq
    have hmain := eLpNorm_sq_fourierMultiplierCLM_le F (curvedDyadicCancelMult α γ)
      (fun k ↦ memLp_curvedDyadicCancelMult_top α hγ.measurable k) hM_nn hpt_bound
      (hf2.toLp f) (fun k ↦ curvedDyadicCancelOp α γ k f)
      (fun k _ ↦ curvedDyadicCancelOp_ae_eq_fourierMultiplier α hγ.measurable k hf2)
    rw [eLpNorm_congr_ae hf2.coeFn_toLp] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_right hM_le zero_le)
  · have htop : eLpNorm f 2 volume = ∞ := by by_contra hne; exact hf2 (lt_top_iff_ne_top.mpr hne)
    rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_pos.ne')]; exact le_top

/-- **$L^2$ base case for the curved dyadic maximal operator**: for `0 < d`, `1 < α i`, and a
homogeneous power curve `γ` with exponents `α`, `curvedDyadicMaximal γ` is bounded on `L²(ℝ^d)`. -/
theorem exists_eLpNorm_curvedDyadicMaximal_two_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ B : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable f volume →
      eLpNorm (curvedDyadicMaximal γ f) 2 volume ≤ (B : ℝ≥0∞) * eLpNorm f 2 volume := by
  have hα_pos : ∀ i, 0 < α i := ((isHomogeneousCurve_iff α γ).mp hγ).1
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_sq_curvedDyadicCancelOp_two_le hd hα_gt hγ
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_sup_anisotropicGaussianConv_le hα_pos one_lt_two
  let B : ℝ≥0 := max (C₁ + Real.toNNReal (2 * Real.log 2) * C₂) 1
  have hB_pos : (0 : ℝ≥0) < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B, fun f hf ↦ ?_⟩
  by_cases hf2 : MemLp f 2 volume
  · let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (‖f x‖ : ℂ)
    have hg_meas : AEStronglyMeasurable g volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hf.norm
    have hg_norm : eLpNorm g 2 volume = eLpNorm f 2 volume :=
      eLpNorm_congr_eNorm_ae hg_meas hf (Eventually.of_forall fun _ ↦ by
        simp only [g, eNorm_ofReal_complex (norm_nonneg _), ofReal_norm])
    have hg2 : MemLp g 2 volume := by
      change eLpNorm g 2 volume < ∞; rw [hg_norm]; exact hf2.eLpNorm_lt_top
    have hae_eq : ∀ᵐ x ∂volume, ∀ k : ℤ,
        ∫⁻ t in dyadicShellSet k, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t| =
          ‖curvedDyadicAbsOp γ k g x‖ₑ := by
      have hae_int : ∀ᵐ x ∂volume, ∀ k : ℤ,
          IntegrableOn (fun t : ℝ ↦ ‖f (x - γ t)‖ / |t|) (dyadicShellSet k) volume :=
        ae_all_iff.mpr fun k ↦
          (ae_integrableOn_dyadicShell_of_memLp_two hγ.measurable k hg2).mono fun _ hx ↦
            (Complex.reCLM.integrable_comp hx.2).congr
              (Eventually.of_forall fun _ ↦ by simp [g, ← Complex.ofReal_div])
      refine hae_int.mono fun x hx k ↦ ?_
      have hreal : curvedDyadicAbsOp γ k g x =
          ((∫ t in dyadicShellSet k, ‖f (x - γ t)‖ / |t| : ℝ) : ℂ) := by
        rw [curvedDyadicAbsOp_apply]
        simpa only [g, Complex.ofRealCLM_apply, Complex.ofReal_div] using
          Complex.ofRealCLM.integral_comp_comm (hx k)
      rw [hreal, eNorm_ofReal_complex (setIntegral_nonneg (measurableSet_dyadicShellSet k)
          fun _ _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)),
        ofReal_integral_eq_lintegral_ofReal (hx k)
          (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _))]
      exact setLIntegral_congr_fun (measurableSet_dyadicShellSet k) fun t ht ↦ by
        rw [ENNReal.ofReal_div_of_pos ((zpow_pos two_pos k).trans_le ht.1), ofReal_norm]
    let M : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun N x ↦
      ⨆ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∫⁻ t in dyadicShellSet k, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|
    have hM_meas : ∀ N : ℕ, AEMeasurable (M N) volume := fun _ ↦
      AEMeasurable.iSup fun k ↦ AEMeasurable.iSup fun _ ↦
        ((aestronglyMeasurable_curvedDyadicAbsOp hγ.measurable k hg_meas).eNorm).congr
          (hae_eq.mono fun _ hx ↦ (hx k).symm)
    have hM_bound : ∀ N : ℕ, eLpNorm (M N) 2 volume ≤ (B : ℝ≥0∞) * eLpNorm f 2 volume := fun N ↦ by
      let F := Finset.Icc (-(N : ℤ)) (N : ℤ)
      let S : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ (∑ k ∈ F, ‖curvedDyadicCancelOp α γ k g x‖ ^ 2) ^ (1 / 2 : ℝ)
      let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun x ↦ ⨆ k : ℤ, ‖anisotropicGaussianConv α k g x‖ₑ
      have hS_meas : AEStronglyMeasurable S volume :=
        (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum F fun k _ ↦
            (aestronglyMeasurable_curvedDyadicCancelOp α hγ.measurable k hg_meas).norm.pow 2)
      have hG_meas : AEMeasurable G volume :=
        AEMeasurable.iSup fun k ↦ (aestronglyMeasurable_anisotropicGaussianConv α k hg_meas).eNorm
      have hlog : 0 ≤ 2 * Real.log 2 := by positivity
      have hpt : ∀ᵐ x ∂volume, M N x ≤ ‖S x‖ₑ + ENNReal.ofReal (2 * Real.log 2) * G x := by
        filter_upwards [hae_eq] with x hx
        refine iSup₂_le fun k hk ↦ ?_
        rw [hx k, show curvedDyadicAbsOp γ k g x = curvedDyadicCancelOp α γ k g x +
            ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k g x by
          rw [curvedDyadicCancelOp_apply]; ring]
        have htri : ‖curvedDyadicCancelOp α γ k g x +
            ((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k g x‖ₑ ≤
            ‖curvedDyadicCancelOp α γ k g x‖ₑ +
              ‖((2 * Real.log 2 : ℝ) : ℂ) * anisotropicGaussianConv α k g x‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
        refine htri.trans (add_le_add ?_ ?_)
        · have hle : ‖curvedDyadicCancelOp α γ k g x‖ ≤ S x := by
            have h2 := Real.rpow_le_rpow (sq_nonneg _) (Finset.single_le_sum
              (f := fun m ↦ ‖curvedDyadicCancelOp α γ m g x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk)
              (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rwa [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _),
              show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
          rw [Real.eNorm_eq_ofReal ((norm_nonneg _).trans hle), ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hle
        · rw [eNorm_mul, eNorm_ofReal_complex hlog]
          exact mul_le_mul_of_nonneg_left
            (le_iSup (fun m : ℤ ↦ ‖anisotropicGaussianConv α m g x‖ₑ) k) zero_le
      have hM_le_sum : eLpNorm (M N) 2 volume ≤
          eLpNorm S 2 volume + ENNReal.ofReal (2 * Real.log 2) * eLpNorm G 2 volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            (hM_meas N).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hS_meas,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hG_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
        simp_rw [eNorm_eq_self]
        calc (∫⁻ x, (M N x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
            ≤ (∫⁻ x, (‖S x‖ₑ + ENNReal.ofReal (2 * Real.log 2) * G x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow (lintegral_mono_ae (hpt.mono fun _ hx ↦
                ENNReal.rpow_le_rpow hx (by norm_num))) (by norm_num)
          _ ≤ (∫⁻ x, ‖S x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
                (∫⁻ x, (ENNReal.ofReal (2 * Real.log 2) * G x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ENNReal.lintegral_Lp_add_le hS_meas.eNorm (hG_meas.const_mul _) one_le_two
          _ = (∫⁻ x, ‖S x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
                ENNReal.ofReal (2 * Real.log 2) * (∫⁻ x, (G x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              congr 1; simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
              rw [lintegral_const_mul' _ _
                  (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
                ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
      calc eLpNorm (M N) 2 volume
          ≤ (C₁ : ℝ≥0∞) * eLpNorm g 2 volume +
              ENNReal.ofReal (2 * Real.log 2) * ((C₂ : ℝ≥0∞) * eLpNorm g 2 volume) :=
            hM_le_sum.trans (add_le_add (hC₁ F g hg_meas) (mul_le_mul_of_nonneg_left
              (by simpa only [ENNReal.ofReal_ofNat] using hC₂ g hg_meas) zero_le))
        _ = ((C₁ + Real.toNNReal (2 * Real.log 2) * C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 volume := by
            rw [hg_norm, ← mul_assoc, ← add_mul, ENNReal.coe_add, ENNReal.coe_mul,
              show ENNReal.ofReal (2 * Real.log 2) = ((2 * Real.log 2).toNNReal : ℝ≥0∞) by
                rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hlog]]
        _ ≤ (B : ℝ≥0∞) * eLpNorm f 2 volume :=
            mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le
    have hmax_eq : ∀ x, curvedDyadicMaximal γ f x = ⨆ N : ℕ, M N x := fun x ↦ le_antisymm
      (by
        rw [curvedDyadicMaximal_apply]
        refine iSup_le fun k ↦ le_iSup_of_le k.natAbs (le_iSup₂_of_le k ?_ le_rfl)
        simp only [Finset.mem_Icc]
        have h1 := neg_abs_le k; have h2 := le_abs_self k
        rw [← Int.natCast_natAbs] at h1 h2; exact ⟨h1, h2⟩)
      (iSup_le fun _ ↦ iSup₂_le fun k _ ↦ by
        rw [curvedDyadicMaximal_apply]
        exact le_iSup (fun m : ℤ ↦ ∫⁻ t in dyadicShellSet m, ‖f (x - γ t)‖ₑ / ENNReal.ofReal |t|) k)
    have hlint_eq : ∫⁻ x : EuclideanSpace ℝ (Fin d), (curvedDyadicMaximal γ f x) ^ (2 : ℝ) =
        ⨆ N : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d), (M N x) ^ (2 : ℝ) := by
      simp_rw [show ∀ x : EuclideanSpace ℝ (Fin d),
          (curvedDyadicMaximal γ f x) ^ (2 : ℝ) = ⨆ N : ℕ, (M N x) ^ (2 : ℝ) from fun x ↦ by
        rw [hmax_eq x, ENNReal.rpow_two, ENNReal.iSup_pow (fun N ↦ M N x) 2]
        simp_rw [ENNReal.rpow_two]]
      exact lintegral_iSup' (fun N ↦ (hM_meas N).pow_const 2) (Eventually.of_forall fun _ _ _ hab ↦
        ENNReal.rpow_le_rpow (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (Finset.mem_Icc.mpr (by
          simp only [Finset.mem_Icc] at hk; omega)) le_rfl) (by norm_num))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (aemeasurable_curvedDyadicMaximal hγ.measurable hf).aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    simp_rw [eNorm_eq_self]; rw [hlint_eq]
    have hsup_le : (⨆ N : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin d), (M N x) ^ (2 : ℝ)) ≤
        ((B : ℝ≥0∞) * eLpNorm f 2 volume) ^ (2 : ℝ) := iSup_le fun N ↦ by
      have hN := hM_bound N
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (hM_meas N).aestronglyMeasurable, ENNReal.toReal_ofNat] at hN
      simp_rw [eNorm_eq_self] at hN
      have hsq := ENNReal.rpow_le_rpow hN (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    calc (⨆ N : ℕ, ∫⁻ x, (M N x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (((B : ℝ≥0∞) * eLpNorm f 2 volume) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsup_le (by norm_num)
      _ = (B : ℝ≥0∞) * eLpNorm f 2 volume := by
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  · have htop : eLpNorm f 2 volume = ∞ := by by_contra hne; exact hf2 (lt_top_iff_ne_top.mpr hne)
    rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hB_pos.ne')]; exact le_top

/-- Exponential off-diagonal $L^2$ square-function decay for `curvedDyadicCancelOp α γ k`
composed with `anisotropicLP α (j + k)`. -/
theorem exists_eLpNorm_sq_cancelOp_comp_LP_two_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧ ∀ (j : ℤ) (F : Finset ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ),
      AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦
          (∑ k ∈ F, ‖curvedDyadicCancelOp α γ k (anisotropicLP α (j + k) f) x‖ ^ 2) ^ (1 / 2 : ℝ))
        2 volume ≤
        ENNReal.ofReal ((C : ℝ) * (2 : ℝ) ^ (-ε * |(j : ℝ)|)) * eLpNorm f 2 volume := by
  obtain ⟨C₀, hC₀_nn, ε₀, hε₀_pos, hdecay⟩ :=
    exists_decay_curvedDyadicCancelMult_mul_shell hd hα_gt hγ
  let C : ℝ≥0 := max (Real.sqrt C₀).toNNReal 1
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_right _ _)
  have hC₀_le : C₀ ≤ (C : ℝ) ^ 2 := by
    have h1 : Real.sqrt C₀ ≤ (C : ℝ) :=
      (Real.coe_toNNReal _ (Real.sqrt_nonneg _)).symm.le.trans (by exact_mod_cast le_max_left _ _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hC₀_nn] at hsq
  let ε : ℝ := ε₀ / 2
  refine ⟨C, ε, half_pos hε₀_pos, fun j F f _ ↦ ?_⟩
  let M : ℝ := (C : ℝ) * (2 : ℝ) ^ (-ε * |(j : ℝ)|)
  have hM_pos : 0 < M := mul_pos hC_pos (Real.rpow_pos_of_pos two_pos _)
  by_cases hf2 : MemLp f 2 volume
  · let m : ℤ → EuclideanSpace ℝ (Fin d) → ℂ := fun k ξ ↦
      curvedDyadicCancelMult α γ k ξ * (anisotropicGaussianShell α (j + k) ξ : ℂ)
    have hpt_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ∑ k ∈ F, ‖m k ξ‖ ^ 2 ≤ M ^ 2 := fun ξ ↦ by
      rw [show ∑ k ∈ F, ‖m k ξ‖ ^ 2 = ∑ k ∈ F, ‖curvedDyadicCancelMult α γ k ξ‖ ^ 2 *
          anisotropicGaussianShell α (j + k) ξ ^ 2 from Finset.sum_congr rfl fun _ _ ↦ by
        simp only [m, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
      refine (hdecay j F ξ).trans ?_
      dsimp [M, ε]
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), Nat.cast_ofNat, ← Real.rpow_mul zero_le_two,
        show -(ε₀ / 2) * |(j : ℝ)| * 2 = -ε₀ * |(j : ℝ)| by ring]
      exact mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg zero_le_two _)
    have hmain := eLpNorm_sq_fourierMultiplierCLM_le F m (fun k ↦
        memLp_top_mul (memLp_curvedDyadicCancelMult_top α hγ.measurable k)
          (memLp_anisotropicGaussianShell_top α (j + k)))
      hM_pos.le hpt_bound (hf2.toLp f)
      (fun k ↦ curvedDyadicCancelOp α γ k (anisotropicLP α (j + k) f))
      (fun k _ ↦ cancelOp_comp_LP_ae_eq_fourierMultiplier α hγ.measurable j k hf2)
    rwa [eLpNorm_congr_ae hf2.coeFn_toLp] at hmain
  · have htop : eLpNorm f 2 volume = ∞ := by by_contra hne; exact hf2 (lt_top_iff_ne_top.mpr hne)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM_pos).ne']; exact le_top

private lemma norm_toLp_le_of_bound {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : MemLp m ∞ volume) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ξ, ‖m ξ‖ ≤ M) :
    ‖hm.toLp m‖ ≤ M := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall hbound))).trans_eq (ENNReal.toReal_ofReal hM)

private lemma ae_eq_fourierMultiplier_sum {d : ℕ} {ι : Type*} (F : Finset ι)
    {m : ι → EuclideanSpace ℝ (Fin d) → ℂ} (hm : ∀ i, MemLp (m i) ∞ volume)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume)
    {g : ι → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ∀ i ∈ F, g i =ᵐ[volume] Lp.fourierMultiplierCLM ℂ ((hm i).toLp (m i)) (hf.toLp f)) :
    (fun x ↦ ∑ i ∈ F, g i x) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ
        ((memLp_finset_sum_fun F fun i _ ↦ hm i).toLp (fun ξ ↦ ∑ i ∈ F, m i ξ)) (hf.toLp f) := by
  rw [← finset_sum_toLp F hm, Lp.fourierMultiplierCLM_sum, sum_apply]
  filter_upwards [(ae_ball_iff F.countable_toSet).mpr hg,
    Lp_coeFn_finset_sum F (fun i ↦ Lp.fourierMultiplierCLM ℂ ((hm i).toLp (m i)) (hf.toLp f))]
    with _ h1 h2
  rw [h2]; exact Finset.sum_congr rfl fun i hi ↦ h1 i hi

private lemma eLpNorm_le_of_ae_eq_fourierMultiplier {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : MemLp m ∞ volume)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ξ, ‖m ξ‖ ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : g =ᵐ[volume] Lp.fourierMultiplierCLM ℂ (hm.toLp m) (hf.toLp f)) :
    eLpNorm g 2 volume ≤ ENNReal.ofReal M * eLpNorm f 2 volume := by
  have h1 : ‖Lp.fourierMultiplierCLM ℂ (hm.toLp m) (hf.toLp f)‖ ≤ M * ‖hf.toLp f‖ :=
    (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_toLp_le_of_bound hm hM hbound) (norm_nonneg _))
  rw [eLpNorm_congr_ae hg, ← Lp.eNorm_def, ← ofReal_norm, ← eLpNorm_congr_ae hf.coeFn_toLp,
    ← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal h1

/-- Exponential double-shell off-diagonal $L^2$ bound for `anisotropicLP (k + a) ∘ curvedDyadicOp k
∘ anisotropicLP (k + b)`. -/
theorem exists_eLpNorm_doubleLP_curvedDyadicOp_two_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧ ∀ (a b : ℤ) (F : Finset ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ),
      AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦ ∑ k ∈ F,
          anisotropicLP α (k + a) (curvedDyadicOp γ k (anisotropicLP α (k + b) f)) x) 2 volume ≤
        ENNReal.ofReal ((C : ℝ) * (2 : ℝ) ^ (-ε * (|(a : ℝ)| + |(b : ℝ)|))) *
          eLpNorm f 2 volume := by
  have hα_pos : ∀ i, 0 < α i := ((isHomogeneousCurve_iff α γ).mp hγ).1
  obtain ⟨C₀, hC₀_nn, ε, hε_pos, hdecay⟩ :=
    exists_decay_curvedDyadicMult_mul_double_shell hd hα_gt hγ
  let C : ℝ≥0 := max C₀.toNNReal 1
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_right _ _)
  have hC₀_le : C₀ ≤ (C : ℝ) :=
    (Real.coe_toNNReal _ hC₀_nn).symm.le.trans (by exact_mod_cast le_max_left _ _)
  refine ⟨C, ε, hε_pos, fun a b F f _ ↦ ?_⟩
  let M : ℝ := (C : ℝ) * (2 : ℝ) ^ (-ε * (|(a : ℝ)| + |(b : ℝ)|))
  have hM_pos : 0 < M := mul_pos hC_pos (Real.rpow_pos_of_pos two_pos _)
  by_cases hf2 : MemLp f 2 volume
  · let mTerm : ℤ → EuclideanSpace ℝ (Fin d) → ℂ := fun k ξ ↦
      (anisotropicGaussianShell α (k + a) ξ : ℂ) * curvedDyadicMult γ k ξ *
        (anisotropicGaussianShell α (k + b) ξ : ℂ)
    have hmTerm : ∀ k : ℤ, MemLp (mTerm k) ∞ volume := fun k ↦
      memLp_top_mul (memLp_top_mul (memLp_anisotropicGaussianShell_top α (k + a))
        (memLp_curvedDyadicMult_top hγ.measurable k))
        (memLp_anisotropicGaussianShell_top α (k + b))
    have hpt_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖∑ k ∈ F, mTerm k ξ‖ ≤ M := fun ξ ↦ by
      calc ‖∑ k ∈ F, mTerm k ξ‖
          ≤ ∑ k ∈ F, ‖mTerm k ξ‖ := norm_sum_le _ _
        _ = ∑ k ∈ F, anisotropicGaussianShell α (k + a) ξ * ‖curvedDyadicMult γ k ξ‖ *
              anisotropicGaussianShell α (k + b) ξ := Finset.sum_congr rfl fun _ _ ↦ by
              simp only [mTerm, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (anisotropicGaussianShell_nonneg hα_pos _ ξ)]
        _ ≤ C₀ * (2 : ℝ) ^ (-ε * (|(a : ℝ)| + |(b : ℝ)|)) := hdecay a b F ξ
        _ ≤ M := mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg zero_le_two _)
    exact eLpNorm_le_of_ae_eq_fourierMultiplier (memLp_finset_sum_fun F fun k _ ↦ hmTerm k)
      hM_pos.le hpt_bound hf2 (ae_eq_fourierMultiplier_sum F hmTerm hf2 fun k _ ↦
        doubleLP_curvedDyadicOp_ae_eq_fourierMultiplier α hγ.measurable a b k hf2)
  · have htop : eLpNorm f 2 volume = ∞ := by by_contra hne; exact hf2 (lt_top_iff_ne_top.mpr hne)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM_pos).ne']; exact le_top

/-- Uniform $L^2$ bound for finite dyadic sums `∑ k ∈ F, curvedDyadicOp γ k f`. -/
theorem exists_eLpNorm_sum_curvedDyadicOp_two_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ),
      AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦ ∑ k ∈ F, curvedDyadicOp γ k f x) 2 volume ≤
        (C : ℝ≥0∞) * eLpNorm f 2 volume := by
  obtain ⟨C₀, hC₀_nn, hsum_bd⟩ := exists_sum_norm_curvedDyadicMult_le hd hα_gt hγ
  let C : ℝ≥0 := max C₀.toNNReal 1
  have hC_pos : (0 : ℝ≥0) < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₀_le : C₀ ≤ (C : ℝ) :=
    (Real.coe_toNNReal _ hC₀_nn).symm.le.trans (by exact_mod_cast le_max_left _ _)
  refine ⟨C, fun F f _ ↦ ?_⟩
  by_cases hf2 : MemLp f 2 volume
  · simpa only [ENNReal.ofReal_coe_nnreal] using eLpNorm_le_of_ae_eq_fourierMultiplier
      (memLp_finset_sum_fun F fun k _ ↦ memLp_curvedDyadicMult_top hγ.measurable k) C.coe_nonneg
      (fun ξ ↦ (norm_sum_le _ _).trans ((hsum_bd F ξ).trans hC₀_le)) hf2
      (ae_eq_fourierMultiplier_sum F (fun k ↦ memLp_curvedDyadicMult_top hγ.measurable k) hf2
        fun k _ ↦ curvedDyadicOp_ae_eq_fourierMultiplier hγ.measurable k hf2)
  · have htop : eLpNorm f 2 volume = ∞ := by by_contra hne; exact hf2 (lt_top_iff_ne_top.mpr hne)
    rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_pos.ne')]; exact le_top

private lemma ae_ne_zero_euclideanSpace {d : ℕ} (hd : 0 < d) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume, ξ ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))

private lemma tendsto_eLpNorm_sub_of_tendsto_Lp {d : ℕ}
    {u : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : Tendsto u atTop (𝓝 u₀))
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {gSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : g =ᵐ[volume] u₀) (hgSeq : ∀ N : ℕ, gSeq N =ᵐ[volume] u N) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ g x - gSeq N x) 2 volume) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun N : ℕ ↦ ‖u₀ - u N‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := u₀)).sub hu).norm
  have hofReal : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ‖u₀ - u N‖) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  refine hofReal.congr fun N ↦ ?_
  have hsub : (fun x ↦ g x - gSeq N x) =ᵐ[volume] (u₀ - u N : Lp ℂ 2 _) := by
    filter_upwards [hg, hgSeq N, Lp.coeFn_sub u₀ (u N)] with _ h1 h2 h3
    rw [h1, h2, h3, Pi.sub_apply]
  rw [eLpNorm_congr_ae hsub, ← Lp.eNorm_def, ofReal_norm]

/-- **$L^2$ Calderon-reproducing convergence** for `curvedDyadicCancelOp α γ k` against the
anisotropic Littlewood--Paley projections `anisotropicLP α (j + k)`. -/
theorem tendsto_L2_sum_cancelOp_comp_LP {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume) (k : ℤ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ curvedDyadicCancelOp α γ k f x -
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          curvedDyadicCancelOp α γ k (anisotropicLP α (j + k) f) x) 2 volume)
      atTop (𝓝 0) := by
  let mTerm : ℤ → EuclideanSpace ℝ (Fin d) → ℂ := fun j ξ ↦
    curvedDyadicCancelMult α γ k ξ * (anisotropicGaussianShell α (j + k) ξ : ℂ)
  have hmTerm : ∀ j : ℤ, MemLp (mTerm j) ∞ volume := fun j ↦
    memLp_top_mul (memLp_curvedDyadicCancelMult_top α hγ k)
      (memLp_anisotropicGaussianShell_top α (j + k))
  let hmSeq : ∀ N : ℕ, MemLp (fun ξ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), mTerm j ξ) ∞ volume :=
    fun N ↦ memLp_finset_sum_fun _ fun j _ ↦ hmTerm j
  let mSeq : ℕ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun N ↦ (hmSeq N).toLp _
  have hm_eq : ∀ N : ℕ, ∀ ξ, ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), mTerm j ξ =
      curvedDyadicCancelMult α γ k ξ *
        ((∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (j + k) ξ : ℝ) : ℂ) :=
    fun _ _ ↦ by simp only [mTerm, Complex.ofReal_sum, Finset.mul_sum]
  have hC : ∀ N : ℕ, ‖mSeq N‖ ≤ 4 * Real.log 2 := fun N ↦
    norm_toLp_le_of_bound (hmSeq N) (by positivity) fun ξ ↦ by
      rw [hm_eq N ξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ anisotropicGaussianShell_nonneg hα _ _)]
      have h2 : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (j + k) ξ ≤ 1 := by
        rw [sum_anisotropicGaussianShell_Icc_shift]
        exact sum_anisotropicGaussianShell_le_one hα _ ξ
      exact (mul_le_mul (norm_curvedDyadicCancelMult_le α γ k ξ) h2
        (Finset.sum_nonneg fun _ _ ↦ anisotropicGaussianShell_nonneg hα _ _)
          (by positivity)).trans_eq
        (mul_one _)
  have hm_lim : ∀ᵐ ξ ∂volume, Tendsto (fun N : ℕ ↦ (mSeq N : EuclideanSpace ℝ (Fin d) → ℂ) ξ)
      atTop (𝓝 (((memLp_curvedDyadicCancelMult_top α hγ k).toLp _ :
        EuclideanSpace ℝ (Fin d) → ℂ) ξ)) := by
    filter_upwards [ae_ne_zero_euclideanSpace hd, ae_all_iff.mpr fun N ↦ (hmSeq N).coeFn_toLp,
      (memLp_curvedDyadicCancelMult_top α hγ k).coeFn_toLp] with ξ hξ hseq h0
    rw [h0]
    refine Filter.Tendsto.congr (fun N ↦ (hm_eq N ξ).symm.trans (hseq N).symm) ?_
    simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using
      ((Complex.continuous_ofReal.tendsto 1).comp
        (tendsto_sum_anisotropicGaussianShell_shift hα hξ k)).const_mul
        (curvedDyadicCancelMult α γ k ξ)
  exact tendsto_eLpNorm_sub_of_tendsto_Lp
    (Lp.tendsto_fourierMultiplierCLM_apply (Eventually.of_forall hC) hm_lim (hf.toLp f))
    (curvedDyadicCancelOp_ae_eq_fourierMultiplier α hγ k hf)
    fun N ↦ ae_eq_fourierMultiplier_sum _ hmTerm hf fun j _ ↦
      cancelOp_comp_LP_ae_eq_fourierMultiplier α hγ j k hf

/-- **$L^2$ Calderon-reproducing convergence** for the double-shell decomposition of finite dyadic
sums `∑ k ∈ F, curvedDyadicOp γ k f`. -/
theorem tendsto_L2_sum_doubleLP_curvedDyadicOp {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : Measurable γ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume) (F : Finset ℤ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ (∑ k ∈ F, curvedDyadicOp γ k f x) -
        ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ k ∈ F, anisotropicLP α (k + a)
            (curvedDyadicOp γ k (anisotropicLP α (k + b) f)) x) 2 volume)
      atTop (𝓝 0) := by
  let mP : (ℤ × ℤ) × ℤ → EuclideanSpace ℝ (Fin d) → ℂ := fun p ξ ↦
    (anisotropicGaussianShell α (p.2 + p.1.1) ξ : ℂ) * curvedDyadicMult γ p.2 ξ *
      (anisotropicGaussianShell α (p.2 + p.1.2) ξ : ℂ)
  have hmP : ∀ p, MemLp (mP p) ∞ volume := fun p ↦
    memLp_top_mul (memLp_top_mul (memLp_anisotropicGaussianShell_top α (p.2 + p.1.1))
      (memLp_curvedDyadicMult_top hγ p.2)) (memLp_anisotropicGaussianShell_top α (p.2 + p.1.2))
  have hm0 := memLp_finset_sum_fun F fun k _ ↦ memLp_curvedDyadicMult_top hγ k
  let m₀ := hm0.toLp (fun ξ ↦ ∑ k ∈ F, curvedDyadicMult γ k ξ)
  let S : ℕ → Finset ((ℤ × ℤ) × ℤ) := fun N ↦
    (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ F
  have hmSeq : ∀ N : ℕ, MemLp (fun ξ ↦ ∑ p ∈ S N, mP p ξ) ∞ volume := fun N ↦
    memLp_finset_sum_fun (S N) fun p _ ↦ hmP p
  let mSeq : ℕ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun N ↦ (hmSeq N).toLp _
  have hfSeq_eq : ∀ N : ℕ, ∀ ξ, ∑ p ∈ S N, mP p ξ = ∑ k ∈ F, curvedDyadicMult γ k ξ *
      ((∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (a + k) ξ : ℝ) : ℂ) *
      ((∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (b + k) ξ : ℝ) : ℂ) := by
    intro N ξ; dsimp only [S, mP]; rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product]; simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [add_comm k a, add_comm k b]; ring
  have hC : ∀ N : ℕ, ‖mSeq N‖ ≤ (F.card : ℝ) * (2 * Real.log 2) := fun N ↦
    norm_toLp_le_of_bound (hmSeq N) (by positivity) fun ξ ↦ by
      rw [hfSeq_eq N ξ]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 2 * Real.log 2) fun k _ ↦ ?_).trans_eq (by simp))
      have hs_le : ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (a + k) ξ ≤
        1 := by
        rw [sum_anisotropicGaussianShell_Icc_shift]
        exact sum_anisotropicGaussianShell_le_one hα _ ξ
      have hs_nn : 0 ≤ ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (a + k) ξ :=
        Finset.sum_nonneg fun _ _ ↦ anisotropicGaussianShell_nonneg hα _ _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn]
      calc ‖curvedDyadicMult γ k ξ‖ *
            (∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (a + k) ξ) *
            (∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α (b + k) ξ)
          ≤ (2 * Real.log 2) * 1 * 1 := by gcongr; exact norm_curvedDyadicMult_le γ k ξ
        _ = 2 * Real.log 2 := by ring
  have hm_lim : ∀ᵐ ξ ∂volume, Tendsto (fun N : ℕ ↦ (mSeq N : EuclideanSpace ℝ (Fin d) → ℂ) ξ)
      atTop (𝓝 ((m₀ : EuclideanSpace ℝ (Fin d) → ℂ) ξ)) := by
    filter_upwards [ae_ne_zero_euclideanSpace hd, ae_all_iff.mpr fun N ↦ (hmSeq N).coeFn_toLp,
      hm0.coeFn_toLp] with ξ hξ hseq h0
    rw [h0]
    refine Filter.Tendsto.congr (fun N ↦ (hfSeq_eq N ξ).symm.trans (hseq N).symm)
      (tendsto_finset_sum_complex F fun k _ ↦ ?_)
    have hk := (Complex.continuous_ofReal.tendsto 1).comp
      (tendsto_sum_anisotropicGaussianShell_shift hα hξ k)
    simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using
      (hk.const_mul (curvedDyadicMult γ k ξ)).mul hk
  exact tendsto_eLpNorm_sub_of_tendsto_Lp
    (Lp.tendsto_fourierMultiplierCLM_apply (Eventually.of_forall hC) hm_lim (hf.toLp f))
    (ae_eq_fourierMultiplier_sum F (fun k ↦ memLp_curvedDyadicMult_top hγ k) hf fun k _ ↦
      curvedDyadicOp_ae_eq_fourierMultiplier hγ k hf)
    fun N ↦ EventuallyEq.trans (Eventually.of_forall fun _ ↦ by
        dsimp only [S]; rw [Finset.sum_product, Finset.sum_product])
      (ae_eq_fourierMultiplier_sum (S N) hmP hf fun p _ ↦
        doubleLP_curvedDyadicOp_ae_eq_fourierMultiplier α hγ p.1.1 p.1.2 p.2 hf)

end L2MultiplierBridge

/-! ### 3. Power-Curve Reparametrization and Schwartz Dyadic PV Limit -/

section ReparamAndSchwartzPV

/-- Reparametrizing a homogeneous power curve `γ` of exponents `α` by `s ↦ oddRpow r s` (`0 < r`)
produces a homogeneous power curve of exponents `i ↦ r * α i`. -/
theorem isHomogeneousCurve_comp_oddRpow {d : ℕ} {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) {r : ℝ} (hr : 0 < r) :
    IsHomogeneousCurve (fun i ↦ r * α i) (fun s ↦ γ (oddRpow r s)) := by
  obtain ⟨hα_pos, hα_mono, hγ_adm⟩ := (isHomogeneousCurve_iff α γ).mp hγ
  refine (isHomogeneousCurve_iff _ _).mpr ⟨fun i ↦ mul_pos hr (hα_pos i),
    fun i j hij ↦ mul_lt_mul_of_pos_left (hα_mono hij) hr, fun i ↦ ?_⟩
  obtain ⟨hpos, hneg⟩ := (isAdmissiblePower_iff (α i) _).mp (hγ_adm i)
  refine (isAdmissiblePower_iff (r * α i) _).mpr ⟨fun s hs ↦ by
    rw [oddRpow_of_pos r hs, hpos _ (Real.rpow_pos_of_pos hs r), ← Real.rpow_mul hs.le], ?_⟩
  rcases hneg with hodd | heven
  · exact Or.inl fun s hs ↦ by
      rw [oddRpow_of_neg r hs, hodd _ (neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hs) r)),
        neg_neg, ← Real.rpow_mul (neg_pos.mpr hs).le]
  · exact Or.inr fun s hs ↦ by
      rw [oddRpow_of_neg r hs, heven _ (neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hs) r)),
        neg_neg, ← Real.rpow_mul (neg_pos.mpr hs).le]

/-- **Power-curve reparametrization identity**: for `0 < d`, a homogeneous power curve `γ`,
`0 < r`, and any Schwartz function `f`,
`curvedHilbertTransform γ f x = r * curvedHilbertTransform (γ ∘ oddRpow r) f x`. -/
theorem curvedHilbertTransform_reparam_oddRpow {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) {r : ℝ} (hr : 0 < r)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    curvedHilbertTransform γ f x =
      (r : ℂ) * curvedHilbertTransform (fun s ↦ γ (oddRpow r s)) f x := by
  let γ' : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ γ (oddRpow r s)
  have hγ' : IsHomogeneousCurve (fun i ↦ r * α i) γ' := isHomogeneousCurve_comp_oddRpow hγ hr
  have htrunc : ∀ {ε : ℝ}, 0 < ε →
      curvedHilbertTruncated γ f ε x = (r : ℂ) * curvedHilbertTruncated γ' f (ε ^ r⁻¹) x := by
    intro ε hε
    have hδ : 0 < ε ^ r⁻¹ := Real.rpow_pos_of_pos hε r⁻¹
    rw [curvedHilbertTruncated_eq_setIntegral_Ioi hε.le
        (integrableOn_curvedHilbert_schwartz hd hγ f hε x),
      curvedHilbertTruncated_eq_setIntegral_Ioi hδ.le
        (integrableOn_curvedHilbert_schwartz hd hγ' f hδ x)]
    let φ : ℝ → ℝ := fun s ↦ s ^ r
    have hφ_img : φ '' Ioi (ε ^ r⁻¹) = Ioi ε := by
      ext t; simp only [mem_image, Set.mem_Ioi, φ]
      refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ ?_, fun ht ↦ ⟨t ^ r⁻¹,
        Real.rpow_lt_rpow hε.le ht (inv_pos.mpr hr),
        by rw [← Real.rpow_mul (hε.trans ht).le, inv_mul_cancel₀ hr.ne', Real.rpow_one]⟩⟩
      have hlt := Real.rpow_lt_rpow hδ.le hs hr
      rwa [← Real.rpow_mul hε.le, inv_mul_cancel₀ hr.ne', Real.rpow_one] at hlt
    have hφ_inj : InjOn φ (Ioi (ε ^ r⁻¹)) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have hpow := congrArg (· ^ r⁻¹) heq; dsimp only [φ] at hpow
      rwa [← Real.rpow_mul (hδ.trans hs₁).le, ← Real.rpow_mul (hδ.trans hs₂).le,
        mul_inv_cancel₀ hr.ne', Real.rpow_one, Real.rpow_one] at hpow
    have hφ_deriv : ∀ s ∈ Ioi (ε ^ r⁻¹),
        HasDerivWithinAt φ (r * s ^ (r - 1)) (Ioi (ε ^ r⁻¹)) s := fun s hs ↦
      (Real.hasDerivAt_rpow_const (p := r) (Or.inl (hδ.trans hs).ne')).hasDerivWithinAt
    rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hδ.trans hs
    have hga_pos : γ' s = γ (s ^ r) := by dsimp [γ']; rw [oddRpow_of_pos r hs0]
    have hga_neg : γ' (-s) = γ (-(s ^ r)) := by
      dsimp [γ']; rw [oddRpow_of_neg r (neg_lt_zero.mpr hs0), neg_neg]
    have hjac : |r * s ^ (r - 1)| = r * (s ^ r / s) := by
      rw [abs_of_pos (mul_pos hr (Real.rpow_pos_of_pos hs0 _)), Real.rpow_sub hs0, Real.rpow_one]
    rw [hga_pos, hga_neg, hjac, Complex.real_smul]; push_cast
    have hpow_ne : ((s ^ r : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs0 _).ne'
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    dsimp only [φ]; field_simp [hpow_ne, hs_ne]
  have hrpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ r⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ Real.rpow_pos_of_pos hε r⁻¹)
    simpa only [Real.zero_rpow (inv_ne_zero hr.ne')] using
      (Real.continuousAt_rpow_const 0 r⁻¹ (Or.inr (inv_pos.mpr hr).le)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hpv' := hasCurvedHilbertPV_curvedHilbertTransform_schwartz hd hγ' f x
  have hpv : HasCurvedHilbertPV γ f x ((r : ℂ) * curvedHilbertTransform γ' f x) := by
    rw [hasCurvedHilbertPV_iff] at hpv' ⊢
    exact ((hpv'.comp hrpow_lim).const_mul (r : ℂ)).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ (htrunc hε).symm)
  exact hpv.curvedHilbertTransform_eq

private lemma biUnion_dyadicShellSet_Ico (N : ℕ) :
    ⋃ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), dyadicShellSet k =
      {t : ℝ | (2 : ℝ) ^ (-(N : ℤ)) ≤ |t| ∧ |t| < (2 : ℝ) ^ (N : ℤ)} := by
  induction N with
  | zero => ext t; simp [dyadicShellSet]
  | succ N ih =>
    ext t; simp only [mem_iUnion, Finset.mem_Ico, dyadicShellSet, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, ⟨hlo, hhi⟩, ht1, ht2⟩ ↦
      ⟨(zpow_le_zpow_right₀ one_le_two (by omega : -((N + 1 : ℕ) : ℤ) ≤ k)).trans ht1,
        ht2.trans_le (zpow_le_zpow_right₀ one_le_two (by omega : k + 1 ≤ ((N + 1 : ℕ) : ℤ)))⟩,
      fun ⟨ht1, ht2⟩ ↦ ?_⟩
    by_cases hlow : |t| < (2 : ℝ) ^ (-(N : ℤ))
    · exact ⟨-((N + 1 : ℕ) : ℤ), ⟨le_rfl, by omega⟩, ht1,
        by simpa only [show -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) by omega] using hlow⟩
    · push Not at hlow
      by_cases hhigh : |t| < (2 : ℝ) ^ (N : ℤ)
      · have hmem : t ∈ ⋃ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), dyadicShellSet k := by
          rw [ih]; exact ⟨hlow, hhigh⟩
        simp only [mem_iUnion, Finset.mem_Ico, dyadicShellSet, Set.mem_ofPred_eq] at hmem
        rcases hmem with ⟨k, ⟨h1, h2⟩, hk1, hk2⟩; exact ⟨k, ⟨by omega, by omega⟩, hk1, hk2⟩
      · push Not at hhigh
        exact ⟨(N : ℤ), ⟨by omega, by omega⟩, hhigh,
          by simpa only [show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by omega] using ht2⟩

private lemma pairwiseDisjoint_dyadicShellSet :
    Set.PairwiseDisjoint (univ : Set ℤ) dyadicShellSet := fun k₁ _ k₂ _ hne ↦
  Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [ht₁.2, ht₂.1, zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega : k₁ + 1 ≤
      k₂)]
    · linarith [ht₂.2, ht₁.1, zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega : k₂ + 1 ≤
      k₁)]

/-- **Dyadic principal-value convergence on Schwartz functions**: for `0 < d`, a homogeneous power
curve `γ`, and `f ∈ 𝓢(ℝ^d, ℂ)`, the symmetric dyadic sums `∑_{k = -N}^{N - 1} T_k f(x)` converge
pointwise to `curvedHilbertTransform γ f x` as `N → ∞`. -/
theorem tendsto_sum_curvedDyadicOp_schwartz {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), curvedDyadicOp γ k f x)
      atTop (𝓝 (curvedHilbertTransform γ f x)) := by
  let g : ℝ → ℂ := fun t ↦ (f (x - γ t) : ℂ) / (t : ℂ)
  have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), curvedDyadicOp γ k f x =
      curvedHilbertTruncated γ f ((2 : ℝ) ^ (-(N : ℤ))) x -
        curvedHilbertTruncated γ f ((2 : ℝ) ^ (N : ℤ)) x := fun N ↦ by
    have hint_all : IntegrableOn g {t : ℝ | (2 : ℝ) ^ (-(N : ℤ) - 1) < |t|} volume :=
      integrableOn_curvedHilbert_schwartz hd hγ f (zpow_pos two_pos _) x
    have hbiUnion : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), curvedDyadicOp γ k f x =
        ∫ t in {t : ℝ | (2 : ℝ) ^ (-(N : ℤ)) ≤ |t| ∧ |t| < (2 : ℝ) ^ (N : ℤ)}, g t := by
      simp_rw [curvedDyadicOp_apply]
      rw [← integral_biUnion_finset (Finset.Ico (-(N : ℤ)) (N : ℤ))
        (fun k _ ↦ measurableSet_dyadicShellSet k)
        (pairwiseDisjoint_dyadicShellSet.subset (subset_univ _))
        (fun k hk ↦ hint_all.mono_set fun _ ht ↦
          (zpow_lt_zpow_right₀ one_lt_two (by simp only [Finset.mem_Ico] at hk; omega)).trans_le
            ht.1),
        biUnion_dyadicShellSet_Ico]
    have hae_set : ({t : ℝ | (2 : ℝ) ^ (-(N : ℤ)) ≤ |t| ∧
        |t| < (2 : ℝ) ^ (N : ℤ)} : Set ℝ) =ᵐ[volume]
        {t : ℝ | (2 : ℝ) ^ (-(N : ℤ)) < |t| ∧ |t| ≤ (2 : ℝ) ^ (N : ℤ)} := by
      have hnull : ∀ a : ℝ, volume {t : ℝ | |t| = a} = 0 := fun a ↦
        measure_mono_null (s := {t : ℝ | |t| = a}) (t := {a} ∪ {-a})
          (fun _ ht ↦ by rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl <;> simp)
          (measure_union_null (measure_singleton a) (measure_singleton (-a)))
      filter_upwards [compl_mem_ae_iff.mpr (hnull ((2 : ℝ) ^ (-(N : ℤ)))),
        compl_mem_ae_iff.mpr (hnull ((2 : ℝ) ^ (N : ℤ)))] with t (h1 : |t| ≠ _) (h2 : |t| ≠ _)
      exact ⟨fun ⟨a, b⟩ ↦ ⟨lt_of_le_of_ne a h1.symm, b.le⟩,
        fun ⟨a, b⟩ ↦ ⟨a.le, lt_of_le_of_ne b h2⟩⟩
    rw [hbiUnion, setIntegral_congr_set hae_set]
    have hunion : {t : ℝ | (2 : ℝ) ^ (-(N : ℤ)) < |t|} =
        {t : ℝ | (2 : ℝ) ^ (-(N : ℤ)) < |t| ∧ |t| ≤ (2 : ℝ) ^ (N : ℤ)} ∪
          {t : ℝ | (2 : ℝ) ^ (N : ℤ) < |t|} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_union]
      have hle : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (N : ℤ) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      exact ⟨fun h ↦ (le_or_gt |t| _).imp (fun h' ↦ ⟨h, h'⟩) id,
        fun h ↦ h.elim And.left fun h' ↦ hle.trans_lt h'⟩
    have hdisj : Disjoint {t : ℝ | (2 : ℝ) ^ (-(N : ℤ)) < |t| ∧ |t| ≤ (2 : ℝ) ^ (N : ℤ)}
        {t : ℝ | (2 : ℝ) ^ (N : ℤ) < |t|} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hint_trunc := integrableOn_curvedHilbert_schwartz hd hγ f (zpow_pos two_pos (-(N : ℤ))) x
    refine eq_sub_of_add_eq (Eq.symm ?_)
    rw [curvedHilbertTruncated_apply, curvedHilbertTruncated_apply, hunion,
      setIntegral_union hdisj (isOpen_lt continuous_const continuous_abs).measurableSet
        (hint_trunc.mono_set (hunion ▸ subset_union_left))
        (hint_trunc.mono_set (hunion ▸ subset_union_right))]
  have h1 : Tendsto (fun N : ℕ ↦ curvedHilbertTruncated γ f ((2 : ℝ) ^ (-(N : ℤ))) x)
      atTop (𝓝 (curvedHilbertTransform γ f x)) :=
    ((hasCurvedHilbertPV_iff _ _ _ _).mp
      (hasCurvedHilbertPV_curvedHilbertTransform_schwartz hd hγ f x)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          rw [show (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℤ))) = fun N : ℕ ↦ ((2 : ℝ)⁻¹) ^ N from
            funext fun N ↦ by rw [zpow_neg, zpow_natCast, inv_pow]]
          exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Eventually.of_forall fun _ ↦ zpow_pos two_pos _))
  have h2 : Tendsto (fun N : ℕ ↦ curvedHilbertTruncated γ f ((2 : ℝ) ^ (N : ℤ)) x)
      atTop (𝓝 0) := by
    have hint1 : IntegrableOn g {t : ℝ | 1 < |t|} volume :=
      integrableOn_curvedHilbert_schwartz hd hγ f zero_lt_one x
    have hrew : ∀ N : ℕ, curvedHilbertTruncated γ f ((2 : ℝ) ^ (N : ℤ)) x =
        ∫ t in {t : ℝ | 1 < |t|}, ({t : ℝ | (2 : ℝ) ^ (N : ℤ) < |t|}).indicator g t := fun N ↦ by
      rw [curvedHilbertTruncated_apply,
        setIntegral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]
      have hset : ({t : ℝ | (2 : ℝ) ^ (N : ℤ) < |t|} : Set ℝ) =
          {t : ℝ | 1 < |t|} ∩ {t : ℝ | (2 : ℝ) ^ (N : ℤ) < |t|} := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨(by rw [zpow_natCast]; exact one_le_pow₀ one_le_two : (1 : ℝ) ≤
          _).trans_lt h, h⟩, And.right⟩
      rw [← hset]
    simp_rw [hrew]
    have hdom := tendsto_integral_of_dominated_convergence (fun t ↦ ‖g t‖)
      (F := fun N ↦ ({t : ℝ | (2 : ℝ) ^ (N : ℤ) < |t|}).indicator g)
      (fun _ ↦ hint1.aestronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_abs).measurableSet)
      hint1.norm (fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt |t| one_lt_two
        filter_upwards [eventually_ge_atTop M] with N hN
        have hle : |t| ≤ (2 : ℝ) ^ (N : ℤ) := by
          rw [zpow_natCast]; exact hM.le.trans (pow_le_pow_right₀ one_le_two hN)
        exact (indicator_of_notMem (not_lt.mpr hle) g).symm)
    simpa only [integral_zero] using hdom
  simpa only [sub_zero, hsum_eq] using h1.sub h2

end ReparamAndSchwartzPV

end PaperLib.MeasureTheory
