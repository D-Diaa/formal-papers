module

public import PaperLib.InformationTheory.RateDistortion.EuclideanCoding
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.CoordinateMutualInformation
import PaperLib.InformationTheory.RateDistortion.BasicExtra
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Gaussian Rate–Distortion Function

This module completes the Euclidean Gaussian rate–distortion benchmark on `ℝ` by combining the
forward Gaussian test-channel coupling with finite-cell quantization achievability, coordinatewise
mutual-information superadditivity, the finite-codomain mutual-information bound, and the scalar
Gaussian converse:

- **Forward Gaussian test-channel coupling**:
  `InformationTheory.gaussianForwardCoupling` constructs the backward-additive Gaussian coupling
  with first marginal `gaussianReal m v`, MSE at most `d`, and mutual information equal to
  `2⁻¹ * max 0 (log (v / d))`.
- **Scalar Gaussian operational rate–distortion theorem**:
  `InformationTheory.operationalEuclideanRD_gaussianReal` proves
  `operationalEuclideanRD (gaussianReal m v) D = ENNReal.ofReal (2⁻¹ * max 0 (logb 2 (v / D)))`,
  together with the non-vacuous strict-separation witness
  `InformationTheory.exists_gaussianReal_operationalEuclideanRD_strict_separation`.

## Main declarations

- `InformationTheory.gaussianForwardCoupling`, `InformationTheory.gaussianForwardCoupling_def`,
  `InformationTheory.instIsProbabilityMeasureGaussianForwardCoupling`,
  `InformationTheory.fst_gaussianForwardCoupling`,
  `InformationTheory.memLp_snd_gaussianForwardCoupling`,
  `InformationTheory.integral_sq_sub_gaussianForwardCoupling`,
  `InformationTheory.mutualInfo_gaussianForwardCoupling`
- `InformationTheory.operationalEuclideanRD_gaussianReal`
- `InformationTheory.exists_gaussianReal_operationalEuclideanRD_strict_separation`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Forward Gaussian test channel and operational rate–distortion theorem on `ℝ` -/

section ScalarGaussianBenchmark

/-- Forward Gaussian rate–distortion test channel coupling `(X, Y)` for source `gaussianReal m v`
at MSE level `d`: if `d < v`, `Y ~ gaussianReal m (v - d.toNNReal)` and `X = Y + N` with
independent `N ~ gaussianReal 0 d.toNNReal`; if `v ≤ d`, `Y = m` deterministically. -/
@[expose] def gaussianForwardCoupling (m : ℝ) (v : ℝ≥0) (d : ℝ) : Measure (ℝ × ℝ) :=
  if d < v then
    ((gaussianReal m (v - d.toNNReal)).prod (gaussianReal 0 d.toNNReal)).map
      fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)
  else
    (gaussianReal m v).map fun x : ℝ ↦ (x, m)

/-- Definitional unfolding of `gaussianForwardCoupling`. -/
theorem gaussianForwardCoupling_def (m : ℝ) (v : ℝ≥0) (d : ℝ) :
    gaussianForwardCoupling m v d =
      if d < v then
        ((gaussianReal m (v - d.toNNReal)).prod (gaussianReal 0 d.toNNReal)).map
          fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)
      else
        (gaussianReal m v).map fun x : ℝ ↦ (x, m) := rfl

/-- `gaussianForwardCoupling m v d` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureGaussianForwardCoupling (m : ℝ) (v : ℝ≥0) (d : ℝ) :
    IsProbabilityMeasure (gaussianForwardCoupling m v d) := by
  rw [gaussianForwardCoupling_def]
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_fst.add measurable_snd).prodMk measurable_fst).aemeasurable).mpr inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff
      (measurable_id.prodMk measurable_const).aemeasurable).mpr inferInstance

/-- First marginal of `gaussianForwardCoupling m v d` equals the source law `gaussianReal m v`. -/
theorem fst_gaussianForwardCoupling (m : ℝ) (v : ℝ≥0) (d : ℝ) :
    (gaussianForwardCoupling m v d).fst = gaussianReal m v := by
  rw [gaussianForwardCoupling_def]
  split_ifs with hdv
  · have hmeas : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) :=
      (measurable_fst.add measurable_snd).prodMk measurable_fst
    rw [Measure.fst, Measure.map_map measurable_fst hmeas]
    change ((gaussianReal m (v - d.toNNReal)).prod (gaussianReal 0 d.toNNReal)).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2) = gaussianReal m v
    change (gaussianReal m (v - d.toNNReal)) ∗ (gaussianReal 0 d.toNNReal) = gaussianReal m v
    rw [gaussianReal_conv_gaussianReal, add_zero,
      tsub_add_cancel_of_le (Real.toNNReal_le_iff_le_coe.mpr hdv.le)]
  · have hcomp : Prod.fst ∘ (fun x : ℝ ↦ (x, m)) = id := rfl
    have hm_pair : Measurable fun x : ℝ ↦ (x, m) := measurable_id.prodMk measurable_const
    rw [Measure.fst, Measure.map_map measurable_fst hm_pair, hcomp, Measure.map_id]

/-- Second coordinate `Prod.snd` belongs to `L²(gaussianForwardCoupling m v d)`. -/
theorem memLp_snd_gaussianForwardCoupling (m : ℝ) (v : ℝ≥0) (d : ℝ) :
    MemLp Prod.snd 2 (gaussianForwardCoupling m v d) := by
  rw [gaussianForwardCoupling_def]
  split_ifs
  · refine (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
      ((measurable_fst.add measurable_snd).prodMk measurable_fst).aemeasurable).mpr ?_
    exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      MeasureTheory.measurePreserving_fst
  · refine (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
      (measurable_id.prodMk measurable_const).aemeasurable).mpr ?_
    exact memLp_const m

/-- Expected squared error of `gaussianForwardCoupling m v d` equals `min (max d 0) v ≤ max d 0`. -/
theorem integral_sq_sub_gaussianForwardCoupling (m : ℝ) (v : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) :
    ∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ^ 2 ∂(gaussianForwardCoupling m v d) = min d (v : ℝ) := by
  rw [gaussianForwardCoupling_def]
  split_ifs with hdv
  · have hmeas : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) :=
      (measurable_fst.add measurable_snd).prodMk measurable_fst
    rw [min_eq_left hdv.le, integral_map hmeas.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    have hsimp : (fun p : ℝ × ℝ ↦ ‖(p.1 + p.2) - p.1‖ ^ 2) = fun p : ℝ × ℝ ↦ p.2 ^ 2 := by
      ext p; simp [Real.norm_eq_abs]
    rw [hsimp, integral_prod _ (by
      have hmem : MemLp (fun p : ℝ × ℝ ↦ p.2) 2
          ((gaussianReal m (v - d.toNNReal)).prod (gaussianReal 0 d.toNNReal)) :=
        (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
          MeasureTheory.measurePreserving_snd
      exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem)]
    simp only [integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_sq_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.coe_toNNReal d hd]
  · have hvd : (v : ℝ) ≤ d := not_lt.mp hdv
    have hm_pair : Measurable fun x : ℝ ↦ (x, m) := measurable_id.prodMk measurable_const
    have hdist_meas : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2 :=
      ((measurable_fst.sub measurable_snd).norm).pow_const 2
    rw [min_eq_right hvd, integral_map hm_pair.aemeasurable hdist_meas.aestronglyMeasurable]
    have hsimp : (fun x : ℝ ↦ ‖x - m‖ ^ 2) = fun x : ℝ ↦ (x - m) ^ 2 := by
      ext x; simp [Real.norm_eq_abs]
    rw [hsimp]
    have hm : (gaussianReal m v)[id] = m := integral_id_gaussianReal
    have hv' := variance_eq_integral (μ := gaussianReal m v) measurable_id.aemeasurable
    rw [variance_id_gaussianReal, hm] at hv'
    exact hv'.symm

private lemma gaussianForwardCoupling_eq_withDensity (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {d : ℝ} (hd : 0 < d) (hdv : d < v) :
    gaussianForwardCoupling m v d =
      ((gaussianForwardCoupling m v d).fst.prod (gaussianForwardCoupling m v d).snd).withDensity
        fun z : ℝ × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal 0 d.toNNReal (z.1 - z.2) / gaussianPDFReal m v z.1) := by
  let v₁ : ℝ≥0 := v - d.toNNReal
  let v₂ : ℝ≥0 := d.toNNReal
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    have hle : v ≤ d.toNNReal := tsub_eq_zero_iff_le.mp h0
    have : (v : ℝ) ≤ d := by
      simpa [Real.coe_toNNReal d hd.le] using (NNReal.coe_le_coe.mpr hle)
    linarith
  have hv₂ : v₂ ≠ 0 := (Real.toNNReal_pos.mpr hd).ne'
  have hpair : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) :=
    (measurable_fst.add measurable_snd).prodMk measurable_fst
  have hfc_eq : gaussianForwardCoupling m v d =
      ((gaussianReal m v₁).prod (gaussianReal 0 v₂)).map fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) := by
    rw [gaussianForwardCoupling_def]; split_ifs; rfl
  have hfst : (gaussianForwardCoupling m v d).fst = gaussianReal m v :=
    fst_gaussianForwardCoupling m v d
  have hsnd : (gaussianForwardCoupling m v d).snd = gaussianReal m v₁ := by
    have hcomp_s : Prod.snd ∘ (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) = Prod.fst := rfl
    rw [hfc_eq, Measure.snd, Measure.map_map measurable_snd hpair, hcomp_s,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [hfst, hsnd]
  let f : ℝ × ℝ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (gaussianPDFReal 0 v₂ (z.1 - z.2) / gaussianPDFReal m v z.1)
  have hf_meas : Measurable f :=
    ((measurable_gaussianPDFReal 0 v₂ |>.comp (measurable_fst.sub measurable_snd)).div
      (measurable_gaussianPDFReal m v |>.comp measurable_fst)).ennreal_ofReal
  have hg_real : gaussianReal m v = volume.withDensity (gaussianPDF m v) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [gaussianReal_apply m hv s, withDensity_apply (gaussianPDF m v) hs]
  have hg_v₂ : gaussianReal 0 v₂ = volume.withDensity (gaussianPDF 0 v₂) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [gaussianReal_apply 0 hv₂ s, withDensity_apply (gaussianPDF 0 v₂) hs]
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply f hs, ← lintegral_indicator hs]
  have hprod_meas : Measurable fun z : ℝ × ℝ ↦ s.indicator f z := hf_meas.indicator hs
  rw [lintegral_prod_symm _ hprod_meas.aemeasurable]
  have hslice : ∀ y : ℝ, ∫⁻ x : ℝ, s.indicator f (x, y) ∂gaussianReal m v =
      ∫⁻ u : ℝ, s.indicator 1 (y + u, y) ∂gaussianReal 0 v₂ := fun y ↦ by
    rw [hg_real, lintegral_withDensity_eq_lintegral_mul₀ (f := gaussianPDF m v)
      (g := fun x ↦ s.indicator f (x, y))
      (measurable_gaussianPDF m v).aemeasurable
      ((hprod_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable)]
    have hpt : ∀ x : ℝ, (gaussianPDF m v * fun x ↦ s.indicator f (x, y)) x =
        s.indicator (fun z : ℝ × ℝ ↦ gaussianPDF 0 v₂ (z.1 - z.2)) (x, y) := fun x ↦ by
      dsimp only [Pi.mul_apply]
      by_cases hx : (x, y) ∈ s
      · simp only [Set.indicator_of_mem hx, f, gaussianPDF_def]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m v x),
          mul_div_cancel₀ _ (gaussianPDFReal_pos m v x hv).ne']
      · simp [Set.indicator_of_notMem hx]
    rw [lintegral_congr hpt, ← lintegral_add_left_eq_self
      (fun x : ℝ ↦ s.indicator (fun z : ℝ × ℝ ↦ gaussianPDF 0 v₂ (z.1 - z.2)) (x, y)) y]
    have hpt2 : ∀ u : ℝ,
        s.indicator (fun z : ℝ × ℝ ↦ gaussianPDF 0 v₂ (z.1 - z.2)) (y + u, y) =
          (gaussianPDF 0 v₂ * fun u ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y + u, y)) u := fun u ↦ by
      dsimp only [Pi.mul_apply]
      by_cases hu : (y + u, y) ∈ s
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    rw [lintegral_congr hpt2, ← lintegral_withDensity_eq_lintegral_mul₀ (f := gaussianPDF 0 v₂)
      (g := fun u ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y + u, y))
      (measurable_gaussianPDF 0 v₂).aemeasurable
      (((measurable_const.indicator hs).comp (measurable_const.add measurable_id |>.prodMk
        measurable_const)).aemeasurable), ← hg_v₂]
  simp_rw [hslice]
  have hmeas_p : Measurable fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1 + p.2, p.1) :=
    (measurable_const.indicator hs).comp hpair
  rw [← lintegral_prod _ hmeas_p.aemeasurable]
  have hmap_lhs : gaussianForwardCoupling m v d s =
      ∫⁻ p : ℝ × ℝ, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1 + p.2, p.1)
        ∂((gaussianReal m v₁).prod (gaussianReal 0 v₂)) := by
    rw [hfc_eq, Measure.map_apply hpair hs, ← lintegral_indicator_one (hs.preimage hpair)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : (p.1 + p.2, p.1) ∈ s
    · simp [hp]
    · simp [hp]
  exact hmap_lhs

/-- Mutual information of `gaussianForwardCoupling m v d` (`v ≠ 0`, `0 < d`) equals
`ENNReal.ofReal (2⁻¹ * max 0 (Real.log ((v : ℝ) / d)))`. -/
theorem mutualInfo_gaussianForwardCoupling (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {d : ℝ} (hd : 0 < d) :
    mutualInfo (gaussianForwardCoupling m v d) =
      ENNReal.ofReal (2⁻¹ * max 0 (Real.log ((v : ℝ) / d))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rcases le_or_gt (v : ℝ) d with hvd | hdv
  · have hnp : Real.log ((v : ℝ) / d) ≤ 0 :=
      Real.log_nonpos (div_nonneg hv_pos.le hd.le) ((div_le_one hd).mpr hvd)
    rw [max_eq_left hnp, mul_zero, ENNReal.ofReal_zero]
    have hfc_eq : gaussianForwardCoupling m v d = (gaussianReal m v).map fun x : ℝ ↦ (x, m) := by
      rw [gaussianForwardCoupling_def]; split_ifs <;> first | rfl | (exfalso; linarith)
    rw [hfc_eq]
    have hprod : ((gaussianReal m v).map fun x : ℝ ↦ (x, m)) =
        (((gaussianReal m v).map fun x : ℝ ↦ (x, m)).fst).prod
          (((gaussianReal m v).map fun x : ℝ ↦ (x, m)).snd) := by
      have hm_pair : Measurable fun x : ℝ ↦ (x, m) := measurable_id.prodMk measurable_const
      have hfst : ((gaussianReal m v).map fun x : ℝ ↦ (x, m)).fst = gaussianReal m v := by
        have hcomp : Prod.fst ∘ (fun x : ℝ ↦ (x, m)) = id := rfl
        rw [Measure.fst, Measure.map_map measurable_fst hm_pair, hcomp, Measure.map_id]
      have hsnd : ((gaussianReal m v).map fun x : ℝ ↦ (x, m)).snd = Measure.dirac m := by
        have hcomp : Prod.snd ∘ (fun x : ℝ ↦ (x, m)) = fun _ ↦ m := rfl
        rw [Measure.snd, Measure.map_map measurable_snd hm_pair, hcomp, Measure.map_const,
          measure_univ, one_smul]
      rw [hfst, hsnd]
      refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
      rw [Measure.map_apply hm_pair (hs.prod ht), Measure.prod_prod]
      by_cases hm : m ∈ t
      · have hpre : (fun x : ℝ ↦ (x, m)) ⁻¹' (s ×ˢ t) = s := by ext x; simp [hm]
        rw [hpre, Measure.dirac_apply' _ ht, Set.indicator_of_mem hm, Pi.one_apply, mul_one]
      · have hpre : (fun x : ℝ ↦ (x, m)) ⁻¹' (s ×ˢ t) = ∅ := by ext x; simp [hm]
        rw [hpre, measure_empty, Measure.dirac_apply' _ ht, Set.indicator_of_notMem hm, mul_zero]
    exact mutualInfo_eq_zero_iff.mpr hprod
  · have hnn_log : 0 ≤ Real.log ((v : ℝ) / d) := Real.log_nonneg ((one_le_div hd).mpr hdv.le)
    rw [max_eq_right hnn_log]
    set γ := gaussianForwardCoupling m v d
    set ν := γ.fst.prod γ.snd
    let f : ℝ × ℝ → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal (gaussianPDFReal 0 d.toNNReal (z.1 - z.2) / gaussianPDFReal m v z.1)
    have hf_meas : Measurable f :=
      ((measurable_gaussianPDFReal 0 d.toNNReal |>.comp (measurable_fst.sub measurable_snd)).div
        (measurable_gaussianPDFReal m v |>.comp measurable_fst)).ennreal_ofReal
    have hwd : γ = ν.withDensity f := gaussianForwardCoupling_eq_withDensity m hv hd hdv
    have hac : γ ≪ ν := hwd ▸ withDensity_absolutelyContinuous ν f
    have hrn : γ.rnDeriv ν =ᵐ[γ] f := hac.ae_le (hwd ▸ Measure.rnDeriv_withDensity ν hf_meas)
    let g : ℝ × ℝ → ℝ := fun z ↦
      2⁻¹ * Real.log ((v : ℝ) / d) - (z.1 - z.2) ^ 2 / (2 * d) + (z.1 - m) ^ 2 / (2 * (v : ℝ))
    have hllr : llr γ ν =ᵐ[γ] g := by
      filter_upwards [hrn] with z hz
      rw [llr, hz]
      dsimp only [f]
      have hv₂ : d.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hd).ne'
      have hnum : 0 < gaussianPDFReal 0 d.toNNReal (z.1 - z.2) :=
        gaussianPDFReal_pos 0 d.toNNReal (z.1 - z.2) hv₂
      have hden : 0 < gaussianPDFReal m v z.1 := gaussianPDFReal_pos m v z.1 hv
      rw [ENNReal.toReal_ofReal (div_pos hnum hden).le, gaussianPDFReal_def, gaussianPDFReal_def]
      dsimp only
      dsimp only [g]
      rw [Real.coe_toNNReal d hd.le, sub_zero,
        Real.log_div (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
          (Real.exp_pos _)).ne'
          (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)).ne',
        Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
        Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
        Real.log_inv, Real.log_inv, Real.log_exp, Real.log_exp,
        Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) hv_pos.ne',
        Real.log_div hv_pos.ne' hd.ne']
      ring
    have h2_fst : Integrable (fun z : ℝ × ℝ ↦ (z.1 - m) ^ 2) γ := by
      have hm : MemLp (fun x : ℝ ↦ x - m) 2 γ.fst := by
        rw [fst_gaussianForwardCoupling m v d]
        exact (memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)
      have hi : Integrable (fun x : ℝ ↦ (x - m) ^ 2) γ.fst :=
        (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
      exact (integrable_map_measure hi.aestronglyMeasurable measurable_fst.aemeasurable).mp hi
    have h2_diff : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) γ := by
      have h1 : MemLp Prod.fst 2 γ :=
        (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
          ⟨measurable_fst, fst_gaussianForwardCoupling m v d⟩
      have h2 := memLp_snd_gaussianForwardCoupling m v d
      exact (memLp_two_iff_integrable_sq (h1.sub h2).aestronglyMeasurable).mp (h1.sub h2)
    have hg_int : Integrable g γ :=
      ((integrable_const _).sub (h2_diff.div_const (2 * d))).add (h2_fst.div_const (2 * (v : ℝ)))
    have hllr_int : Integrable (llr γ ν) γ := hg_int.congr hllr.symm
    have hfin : klDiv γ ν ≠ ∞ := klDiv_ne_top hac hllr_int
    have hfst_val : ∫ z : ℝ × ℝ, (z.1 - m) ^ 2 ∂γ = (v : ℝ) := by
      have hm : (gaussianReal m v)[id] = m := integral_id_gaussianReal
      have hv' := variance_eq_integral (μ := gaussianReal m v) measurable_id.aemeasurable
      rw [variance_id_gaussianReal, hm] at hv'
      have hmap : ∫ x : ℝ, (x - m) ^ 2 ∂γ.fst = ∫ z : ℝ × ℝ, (z.1 - m) ^ 2 ∂γ :=
        integral_map measurable_fst.aemeasurable
          ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
      rw [← hmap, fst_gaussianForwardCoupling m v d]
      exact hv'.symm
    have hdiff_val : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂γ = d := by
      have hi := integral_sq_sub_gaussianForwardCoupling m v hd.le
      rw [min_eq_left hdv.le] at hi
      simpa only [Real.norm_eq_abs, sq_abs] using hi
    have htoReal : (klDiv γ ν).toReal = 2⁻¹ * Real.log ((v : ℝ) / d) := by
      rw [toReal_klDiv_of_measure_eq hac (by simp [γ, ν]), integral_congr_ae hllr]
      dsimp only [g]
      have h1_int : Integrable (fun z : ℝ × ℝ ↦
          2⁻¹ * Real.log ((v : ℝ) / d) - (z.1 - z.2) ^ 2 / (2 * d)) γ :=
        (integrable_const _).sub (h2_diff.div_const (2 * d))
      rw [integral_add h1_int (h2_fst.div_const (2 * (v : ℝ))),
        integral_sub (integrable_const _) (h2_diff.div_const (2 * d)),
        integral_const, probReal_univ, one_smul, integral_div, integral_div, hdiff_val, hfst_val]
      field_simp [hd.ne', hv_pos.ne']
      ring
    rw [mutualInfo_def, ← ENNReal.ofReal_toReal hfin, htoReal]

/-- **Scalar Gaussian operational rate–distortion theorem**: for any mean `m : ℝ`, positive
variance `v : ℝ≥0`, and distortion threshold `D > 0`,
`operationalEuclideanRD (gaussianReal m v) D = ENNReal.ofReal (2⁻¹ * max 0 (Real.logb 2 (v / D)))`.
-/
theorem operationalEuclideanRD_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {D : ℝ} (hD : 0 < D) :
    operationalEuclideanRD (gaussianReal m v) D =
      ENNReal.ofReal (2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : operationalEuclideanRD (gaussianReal m v) D ≤
      ENNReal.ofReal (2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D))) := by
    have h2P : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal' 2 (by norm_num)
    have hdim : 0 < Module.finrank ℝ ℝ := by simp
    have hR0 : 0 ≤ 2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D)) := by positivity
    have hmse : ∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ^ 2 ∂(gaussianForwardCoupling m v D) ≤
        (Module.finrank ℝ ℝ : ℝ) * D := by
      rw [integral_sq_sub_gaussianForwardCoupling m v hD.le, Module.finrank_self, Nat.cast_one,
        one_mul]
      exact min_le_left D (v : ℝ)
    have hmi : mutualInfo (gaussianForwardCoupling m v D) ≤
        ENNReal.ofReal ((Module.finrank ℝ ℝ : ℝ) * Real.log 2 *
          (2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D)))) := by
      rw [mutualInfo_gaussianForwardCoupling m hv hD, Module.finrank_self, Nat.cast_one, one_mul]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rcases le_or_gt (Real.log ((v : ℝ) / D)) 0 with hnp | hnn
      · have hnpb : Real.logb 2 ((v : ℝ) / D) ≤ 0 := by
          rw [Real.logb]; exact div_nonpos_of_nonpos_of_nonneg hnp hlog2.le
        rw [max_eq_left hnp, max_eq_left hnpb, mul_zero, mul_zero]
      · have hnnb : 0 ≤ Real.logb 2 ((v : ℝ) / D) := by
          rw [Real.logb]; exact div_nonneg hnn.le hlog2.le
        rw [max_eq_right hnn.le, max_eq_right hnnb, Real.logb]
        field_simp [hlog2.ne']
    exact operationalEuclideanRD_le_of_coupling h2P hdim (fst_gaussianForwardCoupling m v D)
      (memLp_snd_gaussianForwardCoupling m v D) hR0 hmse hmi
  have hge : ENNReal.ofReal (2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / D))) ≤
      operationalEuclideanRD (gaussianReal m v) D := by
    refine le_operationalEuclideanRD fun R hR ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hR0, M, C, hM_ge1, hrate, hdist⟩ := isAchievableEuclideanRDRate_iff.mp hR
    have h2P : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal' 2 (by norm_num)
    have happrox : ∀ ε > 0, 2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / (D + ε))) ≤ R + ε := by
      intro ε hε
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hrate ε hε)
      obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hdist (ε / 2) (by positivity))
      let n : ℕ := max 1 (max m₀ m₁)
      have hn1 : 1 ≤ n := le_max_left 1 _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hMn : 1 ≤ M n := hM_ge1 n hn1
      have hr_n : Real.logb 2 (M n) / (n : ℝ) ≤ R + ε := by
        have h := hm₀ n ((le_max_left m₀ m₁).trans (le_max_right 1 _))
        simpa [Module.finrank_self] using h
      have hd_n : euclideanBlockMSE (gaussianReal m v) (C n) ≤ D + ε / 2 :=
        hm₁ n ((le_max_right m₀ m₁).trans (le_max_right 1 _))
      let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal m v
      let Y : (Fin n → ℝ) → (Fin n → ℝ) := (C n).decoder ∘ (C n).encoder
      have hY_meas : Measurable Y := Measurable.of_discrete.comp (C n).measurable_encoder
      have hind_n : iIndepFun (fun t : Fin n ↦ fun x : Fin n → ℝ ↦ x t) Pn :=
        ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
      have hcoord_sum := sum_mutualInfoRV_coord_coord_le_mutualInfo_pi
        (P := Pn) (X := fun t : Fin n ↦ fun x : Fin n → ℝ ↦ x t) (Y := Y)
        (fun t ↦ (measurable_pi_apply t).aemeasurable)
        hY_meas.aemeasurable hind_n
      have hcomp_mi : mutualInfoRV (fun x t ↦ x t) Y Pn ≤
          ENNReal.ofReal (Real.log (M n : ℝ)) := by
        have h1 : mutualInfoRV id Y Pn ≤ mutualInfoRV id (C n).encoder Pn := by
          simpa only [Function.id_comp] using mutualInfoRV_comp_le measurable_id.aemeasurable
            (C n).measurable_encoder.aemeasurable measurable_id (Measurable.of_discrete)
        have _ : IsProbabilityMeasure (Pn.map fun x ↦ (x, (C n).encoder x)) :=
          (Measure.isProbabilityMeasure_map_iff
            (measurable_id.prodMk (C n).measurable_encoder).aemeasurable).mpr inferInstance
        have h2 : mutualInfoRV id (C n).encoder Pn ≤
            ENNReal.ofReal (Real.log (Fintype.card (Fin (M n)) : ℝ)) := by
          rw [mutualInfoRV_def]
          exact RateDistortion.mutualInfo_le_log_card _
        rw [Fintype.card_fin] at h2
        exact h1.trans h2
      let d_coord : Fin n → ℝ := fun t ↦ ∫ x : Fin n → ℝ, ‖x t - Y x t‖ ^ 2 ∂Pn
      let δ_coord : Fin n → ℝ := fun t ↦ d_coord t + ε / 2
      have hd_coord_nn : ∀ t : Fin n, 0 ≤ d_coord t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hδ_coord_pos : ∀ t : Fin n, 0 < δ_coord t := fun t ↦ by
        dsimp [δ_coord]; linarith [hd_coord_nn t]
      have hcoord_mi : ∀ t : Fin n,
          ENNReal.ofReal (2⁻¹ * max 0 (Real.log ((v : ℝ) / δ_coord t))) ≤
            mutualInfoRV (fun x : Fin n → ℝ ↦ x t) (fun x : Fin n → ℝ ↦ Y x t) Pn := by
        intro t
        let Yt : (Fin n → ℝ) → ℝ := fun x ↦ Y x t
        have hYt : Measurable Yt := (measurable_pi_apply t).comp hY_meas
        have hpair : Measurable fun x : Fin n → ℝ ↦ (x t, Yt x) :=
          (measurable_pi_apply t).prodMk hYt
        let γ_t : Measure (ℝ × ℝ) := Pn.map fun x : Fin n → ℝ ↦ (x t, Yt x)
        have hγ_t_prob : IsProbabilityMeasure γ_t :=
          (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance
        have hγ_t_fst : γ_t.fst = gaussianReal m v := by
          dsimp only [γ_t]
          rw [Measure.fst_map_prodMk (measurable_pi_apply t) hYt]
          exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal m v) t).map_eq
        have hint_t : Integrable (fun x : Fin n → ℝ ↦ ‖x t - Y x t‖ ^ 2) Pn :=
          integrable_euclideanBlockMSE_coord h2P (C n) t
        have hint_γ : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) γ_t := by
          have hrew : (fun x : Fin n → ℝ ↦ (x t - Yt x) ^ 2) =
              (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) ∘ fun x : Fin n → ℝ ↦ (x t, Yt x) := rfl
          refine (integrable_map_measure (by fun_prop) hpair.aemeasurable).mpr ?_
          rw [← hrew]
          exact hint_t.congr (ae_of_all _ fun x ↦ by
            dsimp only [Yt]; simp only [Real.norm_eq_abs, sq_abs])
        have hmse_γ : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂γ_t ≤ δ_coord t := by
          dsimp only [γ_t]
          rw [integral_map hpair.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
          have hd_eq : ∫ x : Fin n → ℝ, (x t - Yt x) ^ 2 ∂Pn = d_coord t := by
            dsimp only [d_coord, Yt, Real.norm_eq_abs]; simp only [sq_abs]
          rw [hd_eq]; dsimp only [δ_coord]; linarith
        have hmi_eq : mutualInfo γ_t =
            mutualInfoRV (fun x : Fin n → ℝ ↦ x t) (fun x : Fin n → ℝ ↦ Y x t) Pn :=
          (mutualInfoRV_def (fun x : Fin n → ℝ ↦ x t) Yt Pn).symm
        rw [← hmi_eq]
        exact ennreal_ofReal_half_log_div_le_mutualInfo_gaussianReal hv hγ_t_fst hint_γ
          (hδ_coord_pos t) hmse_γ
      have hsum_enn : ENNReal.ofReal (∑ t : Fin n, 2⁻¹ * max 0 (Real.log ((v : ℝ) / δ_coord t))) ≤
          ENNReal.ofReal (Real.log (M n : ℝ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ by positivity]
        exact (Finset.sum_le_sum fun t _ ↦ hcoord_mi t).trans (hcoord_sum.trans hcomp_mi)
      have hM_log_nn : 0 ≤ Real.log (M n : ℝ) := Real.log_nonneg (by exact_mod_cast hMn)
      have hsum_real : ∑ t : Fin n, 2⁻¹ * max 0 (Real.log ((v : ℝ) / δ_coord t)) ≤
          Real.log (M n : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff hM_log_nn).mp hsum_enn
      let D_bar : ℝ := (∑ t : Fin n, δ_coord t) / (n : ℝ)
      have hD_bar_pos : 0 < D_bar := by
        have hsum_pos : 0 < ∑ t : Fin n, δ_coord t :=
          Finset.sum_pos (fun t _ ↦ hδ_coord_pos t)
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩)
        exact div_pos hsum_pos hn_pos
      have hD_bar_le : D_bar ≤ D + ε := by
        have hmse_sum : euclideanBlockMSE (gaussianReal m v) (C n) =
            (∑ t : Fin n, d_coord t) / (n : ℝ) := by
          rw [euclideanBlockMSE_eq_sum h2P (C n), Module.finrank_self, Nat.cast_one, mul_one,
            div_eq_inv_mul]
          rfl
        have hδ_sum : (∑ t : Fin n, δ_coord t) =
            (∑ t : Fin n, d_coord t) + (n : ℝ) * (ε / 2) := by
          simp only [δ_coord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        dsimp [D_bar]
        rw [hδ_sum, add_div, mul_div_cancel_left₀ _ hn_pos.ne', ← hmse_sum]
        linarith
      have hjensen : (n : ℝ) * (2⁻¹ * Real.log ((v : ℝ) / D_bar)) ≤
          ∑ t : Fin n, 2⁻¹ * max 0 (Real.log ((v : ℝ) / δ_coord t)) := by
        have hpt : ∀ t : Fin n, 2⁻¹ * Real.log ((v : ℝ) / D_bar) +
            2⁻¹ * (1 - δ_coord t / D_bar) ≤ 2⁻¹ * max 0 (Real.log ((v : ℝ) / δ_coord t)) := by
          intro t
          have hlog_eq : Real.log ((v : ℝ) / δ_coord t) =
              Real.log ((v : ℝ) / D_bar) - Real.log (δ_coord t / D_bar) := by
            rw [Real.log_div hv_pos.ne' (hδ_coord_pos t).ne',
              Real.log_div hv_pos.ne' hD_bar_pos.ne',
              Real.log_div (hδ_coord_pos t).ne' hD_bar_pos.ne']
            ring
          have hlog_le := Real.log_le_sub_one_of_pos (div_pos (hδ_coord_pos t) hD_bar_pos)
          have h1 : 2⁻¹ * Real.log ((v : ℝ) / D_bar) + 2⁻¹ * (1 - δ_coord t / D_bar) ≤
              2⁻¹ * Real.log ((v : ℝ) / δ_coord t) := by
            linarith [hlog_eq, hlog_le]
          exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num))
        have hsum_zero : ∑ t : Fin n, (1 - δ_coord t / D_bar) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_div]
          have heq : (∑ t : Fin n, δ_coord t) / D_bar = (n : ℝ) := by
            dsimp [D_bar]
            rw [div_div_eq_mul_div,
              mul_div_cancel_left₀ _ (Finset.sum_pos (fun t _ ↦ hδ_coord_pos t)
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩)).ne']
          linarith
        have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hpt t
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero] at hs
        exact hs
      have hlog_D : Real.log ((v : ℝ) / (D + ε)) ≤ Real.log ((v : ℝ) / D_bar) :=
        Real.log_le_log (div_pos hv_pos (by linarith))
          (div_le_div_of_nonneg_left hv_pos.le hD_bar_pos hD_bar_le)
      have hn_max : (n : ℝ) * (2⁻¹ * max 0 (Real.log ((v : ℝ) / (D + ε)))) ≤
          Real.log (M n : ℝ) := by
        rcases le_or_gt (Real.log ((v : ℝ) / (D + ε))) 0 with hnp | hnn
        · rw [max_eq_left hnp, mul_zero, mul_zero]; exact hM_log_nn
        · rw [max_eq_right hnn.le]
          calc (n : ℝ) * (2⁻¹ * Real.log ((v : ℝ) / (D + ε)))
              ≤ (n : ℝ) * (2⁻¹ * Real.log ((v : ℝ) / D_bar)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlog_D (by norm_num)) hn_pos.le
            _ ≤ ∑ t : Fin n, 2⁻¹ * max 0 (Real.log ((v : ℝ) / δ_coord t)) := hjensen
            _ ≤ Real.log (M n : ℝ) := hsum_real
      have hdiv_le : 2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / (D + ε))) ≤
          Real.logb 2 (M n) / (n : ℝ) := by
        have hmul_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2
        rw [← mul_le_mul_iff_left₀ hmul_pos]
        have hlhs : 2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / (D + ε))) * ((n : ℝ) * Real.log 2) =
            (n : ℝ) * (2⁻¹ * max 0 (Real.log ((v : ℝ) / (D + ε)))) := by
          rcases le_or_gt (Real.log ((v : ℝ) / (D + ε))) 0 with hnp | hnn
          · have hnpb : Real.logb 2 ((v : ℝ) / (D + ε)) ≤ 0 := by
              rw [Real.logb]; exact div_nonpos_of_nonpos_of_nonneg hnp hlog2.le
            rw [max_eq_left hnp, max_eq_left hnpb]; simp
          · have hnnb : 0 ≤ Real.logb 2 ((v : ℝ) / (D + ε)) := by
              rw [Real.logb]; exact div_nonneg hnn.le hlog2.le
            rw [max_eq_right hnn.le, max_eq_right hnnb, Real.logb]
            field_simp [hlog2.ne']
        have hrhs : Real.logb 2 (M n) / (n : ℝ) * ((n : ℝ) * Real.log 2) =
            Real.log (M n : ℝ) := by
          rw [Real.logb]; field_simp [hn_pos.ne', hlog2.ne']
        rw [hlhs, hrhs]
        exact hn_max
      exact hdiv_le.trans hr_n
    let g : ℝ → ℝ := fun ε ↦ 2⁻¹ * max 0 (Real.logb 2 ((v : ℝ) / (D + ε)))
    have hg_cont : ContinuousAt g 0 := by
      have hdiv_cont : ContinuousAt (fun ε : ℝ ↦ (v : ℝ) / (D + ε)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using hD.ne')
      have hdiv_pos : (v : ℝ) / (D + 0) ≠ 0 := by simpa using (div_pos hv_pos hD).ne'
      have hlog_cont : ContinuousAt (fun ε : ℝ ↦ Real.logb 2 ((v : ℝ) / (D + ε))) 0 :=
        (ContinuousAt.comp' (f := fun ε : ℝ ↦ (v : ℝ) / (D + ε))
          (Real.continuousAt_log hdiv_pos) hdiv_cont).div_const (Real.log 2)
      exact (continuousAt_const.sup hlog_cont).const_mul (2⁻¹ : ℝ)
    have hlim_le : g 0 ≤ R := by
      have htend_l : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
        hg_cont.continuousWithinAt
      have htend_r : Tendsto (fun ε : ℝ ↦ R + ε) (𝓝[>] 0) (𝓝 (R + 0)) :=
        (continuous_const.add continuous_id).continuousAt.continuousWithinAt
      have hev : (fun ε : ℝ ↦ g ε) ≤ᶠ[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ R + ε :=
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ happrox ε hε
      simpa only [add_zero] using le_of_tendsto_of_tendsto htend_l htend_r hev
    simpa only [g, add_zero] using hlim_le
  exact le_antisymm hle hge

/-- Intended-domain non-vacuity and strict separation witness for `operationalEuclideanRD` on a
non-degenerate real Gaussian `gaussianReal 0 4`:
`0 < operationalEuclideanRD (gaussianReal 0 4) 2 < operationalEuclideanRD (gaussianReal 0 4) 1 < ∞`.
-/
theorem exists_gaussianReal_operationalEuclideanRD_strict_separation :
    let P := gaussianReal 0 4
    operationalEuclideanRD P 1 = ENNReal.ofReal 1 ∧
      operationalEuclideanRD P 2 = ENNReal.ofReal (1 / 2) ∧
      0 < operationalEuclideanRD P 2 ∧
      operationalEuclideanRD P 2 < operationalEuclideanRD P 1 ∧
      operationalEuclideanRD P 1 < ∞ := by
  have hv : (4 : ℝ≥0) ≠ 0 := by norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1 : operationalEuclideanRD (gaussianReal 0 4) 1 = ENNReal.ofReal 1 := by
    rw [operationalEuclideanRD_gaussianReal 0 hv zero_lt_one]
    have hlog : Real.logb 2 (((4 : ℝ≥0) : ℝ) / 1) = 2 := by
      rw [NNReal.coe_ofNat, div_one, Real.logb, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog2]
    rw [hlog, max_eq_right (by norm_num)]
    norm_num
  have h2 : operationalEuclideanRD (gaussianReal 0 4) 2 = ENNReal.ofReal (1 / 2) := by
    rw [operationalEuclideanRD_gaussianReal 0 hv (by norm_num)]
    have hlog : Real.logb 2 (((4 : ℝ≥0) : ℝ) / 2) = 1 := by
      rw [NNReal.coe_ofNat, show (4 : ℝ) / 2 = (2 : ℝ) by norm_num, Real.logb, div_self hlog2]
    rw [hlog, max_eq_right (by norm_num)]
    norm_num
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [h2]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [h1, h2]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  · rw [h1]; exact ENNReal.ofReal_lt_top

end ScalarGaussianBenchmark

end InformationTheory

end
