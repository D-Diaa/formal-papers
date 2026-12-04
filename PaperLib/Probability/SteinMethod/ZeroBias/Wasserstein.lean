module

public import PaperLib.Probability.SteinMethod.ZeroBias.Convolution
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Zero-Bias `W₁` Normal Approximation and Berry–Esseen CLT Bounds

Goldstein and Reinert's `1`-Wasserstein contraction bound comparing a centered square-integrable
probability measure on `ℝ` against a matching centered Gaussian via its zero-bias transform, and
quantitative `W₁` Berry–Esseen central limit bounds for independent sums, convolution powers, and
i.i.d. random variables.

## Main declarations

* `ProbabilityTheory.wassersteinEDist_one_gaussianReal_zero_one_le_two_mul_zeroBiasMeasure`,
  `ProbabilityTheory.wassersteinEDist_one_gaussianReal_le_two_mul_zeroBiasMeasure`: Goldstein–
  Reinert `W₁` contraction for unit-variance and general positive-variance centered laws.
* `ProbabilityTheory.wassersteinEDist_one_piConv_gaussianReal_le`,
  `ProbabilityTheory.wassersteinEDist_one_map_div_piConv_gaussianReal_le`,
  `ProbabilityTheory.wassersteinEDist_one_hasLaw_sum_div_gaussianReal_le`: quantitative `W₁`
  normal approximation for independent centered sums.
* `ProbabilityTheory.wassersteinEDist_one_convolutionPower_gaussianReal_le`,
  `ProbabilityTheory.wassersteinEDist_one_iid_sum_div_gaussianReal_le`: quantitative `W₁`
  Berry–Esseen rates for convolution powers and i.i.d. random variables.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal MeasureTheory NNReal Topology

namespace ProbabilityTheory
/-! ### Goldstein–Reinert Wasserstein Contraction and Independent-Sum Berry–Esseen `W₁` Bounds -/
section WassersteinCLT
private lemma abs_sub_apply_zero_le_of_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    (hB : ∀ x, |deriv f x| ≤ B) (x : ℝ) : |f x - f 0| ≤ max 0 B * |x| := by
  set L : ℝ≥0 := ⟨max 0 B, le_max_left 0 B⟩
  have hlip : LipschitzWith L f := lipschitzWith_of_nnNorm_deriv_le hf.differentiable_one fun w ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (hB w).trans (le_max_right 0 B)
  have hd := hlip.dist_le_mul x 0; rwa [Real.dist_eq, Real.dist_eq, sub_zero] at hd

private lemma integrable_mul_of_contDiff_deriv_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    (hB : ∀ x, |deriv f x| ≤ B) : Integrable (fun x ↦ x * f x) μ := by
  refine (((h2.integrable one_le_two).norm.const_mul |f 0|).add
    (h2.integrable_sq.const_mul (max 0 B))).mono'
    (continuous_id.mul hf.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  have hfx : |f x| ≤ |f 0| + max 0 B * |x| := by
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0), abs_sub_apply_zero_le_of_deriv_le hf hB x]
  calc |x| * |f x| ≤ |x| * (|f 0| + max 0 B * |x|) := mul_le_mul_of_nonneg_left hfx (abs_nonneg x)
    _ = |f 0| * |x| + max 0 B * x ^ 2 := by rw [← sq_abs]; ring

private lemma memLp_two_id_of_integrable_abs_pow_add_two {μ : Measure ℝ} [IsFiniteMeasure μ]
    {m : ℕ} (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) : MemLp id 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr ?_
  refine ((integrable_const 1).add hm_int).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, Pi.add_apply]
  have hnn : 0 ≤ |x| ^ (m + 2) := pow_nonneg (abs_nonneg x) _
  rw [abs_of_nonneg (sq_nonneg |x|)]
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [show |x| ^ 2 ≤ 1 by nlinarith [abs_nonneg x]]
  · linarith [pow_le_pow_right₀ hx.le (by omega : 2 ≤ m + 2)]

private lemma memLp_two_piConv {ι : Type*} [Finite ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i)) :
    MemLp id 2 (Measure.piConv μ) := by
  cases nonempty_fintype ι
  rw [Measure.piConv_def, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (memLp_finsetSum' Finset.univ fun i _ ↦
    (h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)).congr_norm
    (by fun_prop) (ae_of_all _ fun x ↦ by simp)

private lemma integral_id_piConv_eq_zero {ι : Type*} [Finite ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i))
    (hm : ∀ i, ∫ x, x ∂μ i = 0) : ∫ s, s ∂Measure.piConv μ = 0 := by
  cases nonempty_fintype ι
  have hcoord : ∀ i, Integrable (fun x : ι → ℝ ↦ x i) (Measure.pi μ) := fun i ↦
    ((h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)).integrable one_le_two
  rw [Measure.piConv_def, integral_map (by fun_prop) (by fun_prop),
    integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; have hi := hm i
  rwa [← (MeasureTheory.measurePreserving_eval μ i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)] at hi

private lemma integral_sq_piConv {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i))
    (hm : ∀ i, ∫ x, x ∂μ i = 0) : ∫ s, s ^ 2 ∂Measure.piConv μ = ∑ i, ∫ x, x ^ 2 ∂μ i := by
  have hvarS : variance id (Measure.piConv μ) = ∫ s, s ^ 2 ∂Measure.piConv μ := by
    rw [variance_eq_sub (memLp_two_piConv h2)]; simp [integral_id_piConv_eq_zero h2 hm]
  rw [← hvarS, Measure.piConv_def, variance_id_map (by fun_prop)]
  have hindep := iIndepFun_pi (μ := μ) (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hcoord : ∀ i, MemLp (fun x : ι → ℝ ↦ x i) 2 (Measure.pi μ) := fun i ↦
    (h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)
  have heq : (fun x : ι → ℝ ↦ ∑ i, x i) = ∑ i : ι, (fun x : ι → ℝ ↦ x i) := by ext x; simp
  rw [heq, IndepFun.variance_sum (fun i _ ↦ hcoord i) (fun i _ j _ hij ↦ hindep.indepFun hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvari : variance id (μ i) = ∫ x, x ^ 2 ∂μ i := by rw [variance_eq_sub (h2 i)]; simp [hm i]
  rw [← hvari, ← (MeasureTheory.measurePreserving_eval μ i).map_eq,
    variance_id_map (measurable_pi_apply i).aemeasurable]

private lemma hasFiniteMoment_one_of_integrable_abs {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (fun x : ℝ ↦ |x|) μ) : TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
    measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm (by fun_prop) measurable_edist_right.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [eDist_eq_eNorm_sub])).mp (memLp_one_iff_integrable.mpr h)

private lemma wassersteinEDist_one_map_const_mul {c : ℝ} (hc : c ≠ 0) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 (μ.map (fun x ↦ c * x)) (ν.map (fun x ↦ c * x)) =
      ENNReal.ofReal |c| * TauCeti.wassersteinEDist 1 μ ν := by
  have hlip : ∀ a : ℝ, LipschitzWith (Real.toNNReal |a|) (fun x : ℝ ↦ a * x) := fun a ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_toNNReal _ (abs_nonneg a)]
  have h1 := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist (by fun_prop) (hlip c)
    μ ν
  have h2 := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist (by fun_prop) (hlip c⁻¹)
    (μ.map (fun x ↦ c * x)) (ν.map (fun x ↦ c * x))
  have hinv_map : ∀ ρ : Measure ℝ, (ρ.map (fun x ↦ c * x)).map (fun y ↦ c⁻¹ * y) = ρ := fun ρ ↦ by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (fun y ↦ c⁻¹ * y) ∘ (fun x ↦ c * x) = id from funext fun x ↦ by
        simp [Function.comp_apply, inv_mul_cancel_left₀ hc], Measure.map_id]
  rw [hinv_map μ, hinv_map ν, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (abs_nonneg c⁻¹), abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc)] at h2
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (abs_nonneg c)] at h1
  refine le_antisymm h1 ?_
  calc ENNReal.ofReal |c| * TauCeti.wassersteinEDist 1 μ ν
      ≤ ENNReal.ofReal |c| * ((ENNReal.ofReal |c|)⁻¹ *
          TauCeti.wassersteinEDist 1 (μ.map (fun x ↦ c * x)) (ν.map (fun x ↦ c * x))) := by gcongr
    _ = TauCeti.wassersteinEDist 1 (μ.map (fun x ↦ c * x)) (ν.map (fun x ↦ c * x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
          ENNReal.ofReal_ne_top, one_mul]

/-- **Goldstein–Reinert `W₁` Normal Approximation Bound (Unit Variance)**: for a centered
square-integrable Borel probability measure `μ` on `ℝ` with `∫ x, x ^ 2 ∂μ = 1`,
`W₁(μ, N(0, 1)) ≤ 2 * W₁(μ, zeroBiasMeasure μ)`. -/
theorem wassersteinEDist_one_gaussianReal_zero_one_le_two_mul_zeroBiasMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0)
    (hvar : ∫ x, x ^ 2 ∂μ = 1) :
    TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≤
      2 * TauCeti.wassersteinEDist 1 μ (zeroBiasMeasure μ) := by
  have hv : 0 < ∫ x, x ^ 2 ∂μ := by rw [hvar]; positivity
  have _ : IsProbabilityMeasure (zeroBiasMeasure μ) := isProbabilityMeasure_zeroBiasMeasure h2 hm hv
  have hzb := (isZeroBiasMeasure_iff.mp (isZeroBiasMeasure_zeroBiasMeasure h2 hm hv)).2.2.2.2.2
  have hμ1 := hasFiniteMoment_one_of_integrable_abs (h2.integrable one_le_two).norm
  have hγ1 := hasFiniteMoment_one_of_integrable_abs
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hμ1 hγ1]; refine iSup₂_le fun h hh ↦ ?_
  let f := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hh
  have hf_d1 : ∀ x, |deriv f x| ≤ 1 := fun x ↦ by
    simpa using abs_deriv_normalSteinSol_le_of_lipschitzWith hh x
  have hf_lip2 : LipschitzWith 2 (deriv f) := by simpa using lipschitzWith_deriv_normalSteinSol hh
  let g : ℝ → ℝ := fun x ↦ (2⁻¹ : ℝ) * deriv f x
  have hg_lip1 : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hd := hf_lip2.dist_le_mul x y
    simp only [g, Real.dist_eq, NNReal.coe_ofNat, NNReal.coe_one, one_mul] at hd ⊢
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]; linarith
  have hdf_μ : Integrable (deriv f) μ := Integrable.of_bound
    (hf_c1.continuous_deriv le_rfl).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_d1 x)
  have hdf_ν : Integrable (deriv f) (zeroBiasMeasure μ) := Integrable.of_bound
    (hf_c1.continuous_deriv le_rfl).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_d1 x)
  have hstein : ∫ x, h x ∂μ - ∫ z, h z ∂gaussianReal 0 1 =
      2 * (∫ x, g x ∂μ - ∫ y, g y ∂zeroBiasMeasure μ) := by
    have h1 : ∫ x, (h x - ∫ z, h z ∂gaussianReal 0 1) ∂μ =
        ∫ x, h x ∂μ - ∫ z, h z ∂gaussianReal 0 1 := by
      rw [integral_sub (hμ1.integrable_of_lipschitzWith hh) (integrable_const _), integral_const]
      simp
    have hcongr : (fun x ↦ h x - ∫ z, h z ∂gaussianReal 0 1) = fun x ↦ deriv f x - x * f x :=
      funext fun x ↦ (normalSteinOp_normalSteinSol_of_lipschitzWith hh x).symm
    rw [← h1, hcongr, integral_sub hdf_μ (integrable_mul_of_contDiff_deriv_le h2 hf_c1 hf_d1),
      hzb f hf_c1 ⟨1, hf_d1⟩, hvar, one_mul]; dsimp only [g]
    rw [integral_const_mul, integral_const_mul]; ring
  rw [hstein, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; gcongr
  exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip1
    (hdf_μ.const_mul _) (hdf_ν.const_mul _)

/-- **Goldstein–Reinert `W₁` Normal Approximation Bound**: for a centered square-integrable Borel
probability measure `μ` on `ℝ` with positive variance `v = ∫ x, x ^ 2 ∂μ > 0`,
`W₁(μ, N(0, v)) ≤ 2 * W₁(μ, zeroBiasMeasure μ)`. -/
theorem wassersteinEDist_one_gaussianReal_le_two_mul_zeroBiasMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : ∫ x, x ^ 2 ∂μ = (v : ℝ)) :
    TauCeti.wassersteinEDist 1 μ (gaussianReal 0 v) ≤
      2 * TauCeti.wassersteinEDist 1 μ (zeroBiasMeasure μ) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set σ : ℝ := sqrt (v : ℝ); have hσ_pos : 0 < σ := sqrt_pos.mpr hv_pos
  have hσ_sq : σ ^ 2 = (v : ℝ) := sq_sqrt hv_pos.le
  let μ₁ : Measure ℝ := μ.map (fun x ↦ σ⁻¹ * x)
  have hmeas_inv : Measurable (fun x : ℝ ↦ σ⁻¹ * x) := by fun_prop
  have _ : IsProbabilityMeasure μ₁ :=
    ⟨by dsimp only [μ₁]; rw [Measure.map_apply hmeas_inv MeasurableSet.univ]; simp⟩
  have h2_1 : MemLp id 2 μ₁ := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hmeas_inv.aemeasurable]; exact h2.const_mul _
  have hm_1 : ∫ x, x ∂μ₁ = 0 := by
    dsimp only [μ₁]; rw [integral_map hmeas_inv.aemeasurable (by fun_prop), integral_const_mul, hm,
      mul_zero]
  have hvar_1 : ∫ x, x ^ 2 ∂μ₁ = 1 := by
    dsimp only [μ₁]; rw [integral_map hmeas_inv.aemeasurable (by fun_prop)]
    simp_rw [mul_pow]; rw [integral_const_mul, hvar, inv_pow, hσ_sq, inv_mul_cancel₀ hv_pos.ne']
  have hrec : μ₁.map (fun y ↦ σ * y) = μ := by
    dsimp only [μ₁]; rw [Measure.map_map (by fun_prop) hmeas_inv,
      show (fun y ↦ σ * y) ∘ (fun x ↦ σ⁻¹ * x) = id from funext fun x ↦ by
        simp [Function.comp_apply, mul_inv_cancel_left₀ hσ_pos.ne'], Measure.map_id]
  have hgauss : (gaussianReal 0 1).map (fun y ↦ σ * y) = gaussianReal 0 v := by
    have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 σ
    simp only [zero_add, mul_zero, mul_one] at h; rw [h]; congr 1; ext; exact hσ_sq
  have _ := isProbabilityMeasure_zeroBiasMeasure h2_1 hm_1 (by rw [hvar_1]; positivity)
  have _ := isProbabilityMeasure_zeroBiasMeasure h2 hm (hvar ▸ hv_pos)
  rw [← hrec, ← hgauss, wassersteinEDist_one_map_const_mul hσ_pos.ne', hrec]
  calc ENNReal.ofReal |σ| * TauCeti.wassersteinEDist 1 μ₁ (gaussianReal 0 1)
      ≤ ENNReal.ofReal |σ| * (2 * TauCeti.wassersteinEDist 1 μ₁ (zeroBiasMeasure μ₁)) := by
        gcongr
        exact wassersteinEDist_one_gaussianReal_zero_one_le_two_mul_zeroBiasMeasure h2_1 hm_1 hvar_1
    _ = 2 * (ENNReal.ofReal |σ| * TauCeti.wassersteinEDist 1 μ₁ (zeroBiasMeasure μ₁)) := by ring
    _ = 2 * TauCeti.wassersteinEDist 1 μ (zeroBiasMeasure μ) := by
        rw [← wassersteinEDist_one_map_const_mul hσ_pos.ne', hrec,
          ← zeroBiasMeasure_map_const_mul μ₁ hσ_pos.ne', hrec]

private lemma wassersteinEDist_one_le_add_integral_abs (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x|) μ) (hν : Integrable (fun y : ℝ ↦ |y|) ν) :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal ((∫ x, |x| ∂μ) + (∫ y, |y| ∂ν)) := by
  have hc := TauCeti.wassersteinEDist_rpow_le_lintegral (X := ℝ) (p := 1)
    measurable_edist one_ne_zero ENNReal.one_ne_top (TauCeti.isCoupling_prod μ ν)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hc
  have hle : (∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂μ.prod ν) ≤
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (|z.1| + |z.2|) ∂μ.prod ν := lintegral_mono fun z ↦ by
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal
      ((abs_sub z.1 z.2).trans (by linarith [abs_nonneg z.1, abs_nonneg z.2]))
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ |z.1| + |z.2|) (μ.prod ν) :=
    (hμ.comp_fst ν).add (hν.comp_snd μ)
  refine (hc.trans hle).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
    (ae_of_all _ fun z ↦ add_nonneg (abs_nonneg z.1) (abs_nonneg z.2)),
    integral_add (hμ.comp_fst ν) (hν.comp_snd μ),
    integral_fun_fst (fun x ↦ |x|), integral_fun_snd (fun y ↦ |y|)]; simp

private lemma integral_abs_le_div_sq_integral_abs_cube {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_sq : σ ^ 2 = ∫ x, x ^ 2 ∂μ) : ∫ x, |x| ∂μ ≤ (∫ x, |x| ^ 3 ∂μ) / σ ^ 2 := by
  have h2 := memLp_two_id_of_integrable_abs_pow_add_two (m := 1) h3
  have hint_ineq1 : ∫ x, 3 * σ * x ^ 2 ∂μ ≤ ∫ x, (2 * |x| ^ 3 + σ ^ 3) ∂μ :=
    integral_mono (h2.integrable_sq.const_mul (3 * σ))
      ((h3.const_mul 2).add (integrable_const (σ ^ 3))) fun x ↦ by
        have hfac : 2 * |x| ^ 3 + σ ^ 3 - 3 * σ * |x| ^ 2 = (|x| - σ) ^ 2 * (2 * |x| + σ) := by ring
        rw [sq_abs] at hfac
        linarith [mul_nonneg (sq_nonneg (|x| - σ)) (by positivity : 0 ≤ 2 * |x| + σ)]
  rw [integral_const_mul, ← hσ_sq, integral_add (h3.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const] at hint_ineq1
  simp only [probReal_univ, one_smul] at hint_ineq1
  have hint_ineq2 : ∫ x, 3 * σ ^ 2 * |x| ∂μ ≤ ∫ x, (|x| ^ 3 + 2 * σ ^ 3) ∂μ :=
    integral_mono ((h2.integrable one_le_two).norm.const_mul (3 * σ ^ 2))
      (h3.add (integrable_const (2 * σ ^ 3))) fun x ↦ by
        have hfac : |x| ^ 3 + 2 * σ ^ 3 - 3 * σ ^ 2 * |x| = (|x| - σ) ^ 2 * (|x| + 2 * σ) := by ring
        linarith [mul_nonneg (sq_nonneg (|x| - σ)) (by positivity : 0 ≤ |x| + 2 * σ)]
  rw [integral_const_mul, integral_add h3 (integrable_const _), integral_const] at hint_ineq2
  simp only [probReal_univ, one_smul] at hint_ineq2
  rw [le_div_iff₀ (sq_pos_of_pos hσ_pos)]; nlinarith

private lemma mul_wassersteinEDist_one_zeroBiasMeasure_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : ∫ x, x ∂μ = 0) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    ENNReal.ofReal (∫ x, x ^ 2 ∂μ) * TauCeti.wassersteinEDist 1 μ (zeroBiasMeasure μ) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * ∫ x, |x| ^ 3 ∂μ) := by
  have h2 := memLp_two_id_of_integrable_abs_pow_add_two (m := 1) h3
  rcases eq_or_lt_of_le (integral_nonneg fun x : ℝ ↦ sq_nonneg x) with h0 | hv
  · rw [← h0, ENNReal.ofReal_zero, zero_mul]; exact zero_le
  · set σ : ℝ := sqrt (∫ x, x ^ 2 ∂μ); have hσ_pos : 0 < σ := sqrt_pos.mpr hv
    have hσ_sq : σ ^ 2 = ∫ x, x ^ 2 ∂μ := sq_sqrt hv.le
    have _ := isProbabilityMeasure_zeroBiasMeasure h2 hm hv
    have hw := wassersteinEDist_one_le_add_integral_abs μ (zeroBiasMeasure μ)
      (h2.integrable one_le_two).norm
      (by simpa using integrable_abs_pow_zeroBiasMeasure (m := 1) h3)
    have h1 := integral_abs_le_div_sq_integral_abs_cube h3 hσ_pos hσ_sq; rw [hσ_sq] at h1
    calc ENNReal.ofReal (∫ x, x ^ 2 ∂μ) * TauCeti.wassersteinEDist 1 μ (zeroBiasMeasure μ)
        ≤ ENNReal.ofReal (∫ x, x ^ 2 ∂μ) *
            ENNReal.ofReal ((∫ x, |x| ∂μ) + (∫ y, |y| ∂zeroBiasMeasure μ)) := by gcongr
      _ = ENNReal.ofReal ((∫ x, x ^ 2 ∂μ) *
            ((∫ x, |x| ∂μ) + (∫ y, |y| ∂zeroBiasMeasure μ))) := (ENNReal.ofReal_mul hv.le).symm
      _ ≤ ENNReal.ofReal ((3 / 2 : ℝ) * ∫ x, |x| ^ 3 ∂μ) := by
          refine ENNReal.ofReal_le_ofReal ?_; rw [integral_abs_zeroBiasMeasure hm hv h3]
          have hmul := mul_le_mul_of_nonneg_left
            (add_le_add h1 (le_refl ((∫ x, |x| ^ 3 ∂μ) / (2 * ∫ x, x ^ 2 ∂μ)))) hv.le
          have hsimp : (∫ x, x ^ 2 ∂μ) * ((∫ x, |x| ^ 3 ∂μ) / (∫ x, x ^ 2 ∂μ) +
              (∫ x, |x| ^ 3 ∂μ) / (2 * ∫ x, x ^ 2 ∂μ)) = (3 / 2 : ℝ) * ∫ x, |x| ^ 3 ∂μ := by
            field_simp [hv.ne']; ring
          linarith

/-- **Quantitative `W₁` Normal Approximation for Independent Centered Sums (Unit Variance)**:
if `(μ i)_{i : ι}` are centered Borel probability measures on `ℝ` with finite third absolute
moments and `∑ i, ∫ x, x ^ 2 ∂μ i = 1`, then
`W₁(Measure.piConv μ, N(0, 1)) ≤ ENNReal.ofReal (3 * ∑ i, ∫ x, |x| ^ 3 ∂μ i)`. -/
theorem wassersteinEDist_one_piConv_gaussianReal_le {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hm : ∀ i, ∫ x, x ∂μ i = 0)
    (h3 : ∀ i, Integrable (fun x : ℝ ↦ |x| ^ 3) (μ i)) (hvar : ∑ i, ∫ x, x ^ 2 ∂μ i = 1) :
    TauCeti.wassersteinEDist 1 (Measure.piConv μ) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 * ∑ i, ∫ x, |x| ^ 3 ∂μ i) := by
  have h2 : ∀ i, MemLp id 2 (μ i) := fun i ↦
    memLp_two_id_of_integrable_abs_pow_add_two (m := 1) (h3 i)
  have hSvar : ∫ s, s ^ 2 ∂Measure.piConv μ = 1 := (integral_sq_piConv h2 hm).trans hvar
  let a : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (∫ x, x ^ 2 ∂μ i)
  let η : ι → Measure ℝ := fun i ↦ Measure.piConv (fun j : {j : ι // j ≠ i} ↦ μ j)
  have hsum_a : ∑ i : ι, a i = 1 := by
    dsimp only [a]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg x,
      hvar, ENNReal.ofReal_one]
  have hdecomp_S : Measure.piConv μ = ∑ i : ι, a i • (μ i ∗ η i) := by
    have hsplit : ∀ i : ι, μ i ∗ η i = Measure.piConv μ := fun i ↦
      (Measure.piConv_eq_conv_compl μ i).symm
    simp_rw [hsplit]; ext s _
    simp only [sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_mul, hsum_a, one_mul]
  have hdecomp_zb : zeroBiasMeasure (Measure.piConv μ) =
      ∑ i : ι, a i • (zeroBiasMeasure (μ i) ∗ η i) := by
    rw [zeroBiasMeasure_piConv μ h2 hm (by rw [hvar]; positivity)]; simp_rw [hvar, div_one]; rfl
  have hw_mix : TauCeti.wassersteinEDist 1 (Measure.piConv μ)
      (zeroBiasMeasure (Measure.piConv μ)) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * ∑ i, ∫ x, |x| ^ 3 ∂μ i) := by
    nth_rw 1 [hdecomp_S]; rw [hdecomp_zb]
    have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (X := ℝ) (p := 1) (a := a)
      measurable_edist one_ne_zero ENNReal.one_ne_top Finset.univ (fun i _ ↦ ENNReal.ofReal_ne_top)
      (fun i ↦ μ i ∗ η i) (fun i ↦ zeroBiasMeasure (μ i) ∗ η i)
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hmix
    have hterm : ∀ i : ι, a i * TauCeti.wassersteinEDist 1 (μ i ∗ η i)
        (zeroBiasMeasure (μ i) ∗ η i) ≤
        ENNReal.ofReal ((3 / 2 : ℝ) * ∫ x, |x| ^ 3 ∂μ i) := fun i ↦
      (mul_le_mul_right (TauCeti.wassersteinEDist_conv_right_le (G := ℝ) (p := 1)
        measurable_edist (μ i) (zeroBiasMeasure (μ i)) (η i)) (a i)).trans
        (mul_wassersteinEDist_one_zeroBiasMeasure_le (hm i) (h3 i))
    refine (hmix.trans (Finset.sum_le_sum fun i _ ↦ hterm i)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (by positivity) (integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) 3),
      ← Finset.mul_sum]
  calc TauCeti.wassersteinEDist 1 (Measure.piConv μ) (gaussianReal 0 1)
      ≤ 2 * TauCeti.wassersteinEDist 1 (Measure.piConv μ)
          (zeroBiasMeasure (Measure.piConv μ)) :=
        wassersteinEDist_one_gaussianReal_zero_one_le_two_mul_zeroBiasMeasure
          (memLp_two_piConv h2) (integral_id_piConv_eq_zero h2 hm) hSvar
    _ ≤ 2 * ENNReal.ofReal ((3 / 2 : ℝ) * ∑ i, ∫ x, |x| ^ 3 ∂μ i) := by gcongr
    _ = ENNReal.ofReal (3 * ∑ i, ∫ x, |x| ^ 3 ∂μ i) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring

/-- **Quantitative `W₁` Normal Approximation for Standardized Independent Sums**:
if `(μ i)_{i : ι}` are centered Borel probability measures on `ℝ` with finite third absolute
moments and positive total variance `σ ^ 2 = ∑ i, ∫ x, x ^ 2 ∂μ i` (`σ > 0`), then
`W₁((Measure.piConv μ).map (· / σ), N(0, 1)) ≤ ENNReal.ofReal ((3 / σ ^ 3) * ∑ i, ∫ |x|^3 ∂μ i)`.
-/
theorem wassersteinEDist_one_map_div_piConv_gaussianReal_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (hm : ∀ i, ∫ x, x ∂μ i = 0)
    (h3 : ∀ i, Integrable (fun x : ℝ ↦ |x| ^ 3) (μ i)) {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_sq : σ ^ 2 = ∑ i, ∫ x, x ^ 2 ∂μ i) :
    TauCeti.wassersteinEDist 1 ((Measure.piConv μ).map (fun s ↦ s / σ)) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((3 / σ ^ 3) * ∑ i, ∫ x, |x| ^ 3 ∂μ i) := by
  let L : ℝ →+ ℝ := AddMonoidHom.mk' (fun x ↦ x / σ) (fun x y ↦ add_div x y σ)
  have hL_coe : (L : ℝ → ℝ) = fun x ↦ x / σ := rfl
  have hL_meas : Measurable L := by rw [hL_coe]; fun_prop
  let ν : ι → Measure ℝ := fun i ↦ (μ i).map L
  have _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    ⟨by dsimp only [ν]; rw [Measure.map_apply hL_meas MeasurableSet.univ]; simp⟩
  have hν_m : ∀ i, ∫ x, x ∂ν i = 0 := fun i ↦ by
    dsimp only [ν]; rw [integral_map hL_meas.aemeasurable (by fun_prop), hL_coe]
    simp only [integral_div, hm i, zero_div]
  have hν_3 : ∀ i, Integrable (fun x : ℝ ↦ |x| ^ 3) (ν i) := fun i ↦ by
    dsimp only [ν]; rw [integrable_map_measure (by fun_prop) hL_meas.aemeasurable]
    exact ((h3 i).div_const (σ ^ 3)).congr (ae_of_all _ fun x ↦ by
      simp only [Function.comp_apply, AddMonoidHom.mk'_apply, L, abs_div, abs_of_pos hσ_pos,
        div_pow])
  have hν_var : ∑ i, ∫ x, x ^ 2 ∂ν i = 1 := by
    have hterm : ∀ i, ∫ x, x ^ 2 ∂ν i = (∫ x, x ^ 2 ∂μ i) / σ ^ 2 := fun i ↦ by
      dsimp only [ν]; rw [integral_map hL_meas.aemeasurable (by fun_prop), hL_coe]
      simp_rw [div_pow, integral_div]
    simp_rw [hterm, ← Finset.sum_div, ← hσ_sq, div_self (sq_pos_of_pos hσ_pos).ne']
  rw [← hL_coe, Measure.map_piConv_addMonoidHom μ L hL_meas]
  refine (wassersteinEDist_one_piConv_gaussianReal_le ν hν_m hν_3 hν_var).trans_eq ?_
  congr 1
  have hterm3 : ∀ i, ∫ x, |x| ^ 3 ∂ν i = (∫ x, |x| ^ 3 ∂μ i) / σ ^ 3 := fun i ↦ by
    dsimp only [ν]; rw [integral_map hL_meas.aemeasurable (by fun_prop), hL_coe]
    simp_rw [abs_div, abs_of_pos hσ_pos, div_pow, integral_div]
  simp_rw [hterm3, ← Finset.sum_div]; ring

/-- **Random-Variable `W₁` Berry–Esseen Bound for Independent Centered Sums**:
for mutually independent centered random variables `(X i)_{i : ι}` on `(Ω, P)` with finite third
absolute moments and total variance `σ ^ 2 = ∑ i, ∫ u, (X i u) ^ 2 ∂P` (`σ > 0`), the law of the
standardized sum `(∑ i, X i u) / σ` lies within `W₁`-distance `(3 / σ ^ 3) * ∑ i, ∫ |X i|^3 ∂P` of
`gaussianReal 0 1`. -/
theorem wassersteinEDist_one_hasLaw_sum_div_gaussianReal_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hm : ∀ i, ∫ u, X i u ∂P = 0) (h3 : ∀ i, Integrable (fun u ↦ |X i u| ^ 3) P)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = ∑ i, ∫ u, X i u ^ 2 ∂P) :
    TauCeti.wassersteinEDist 1 (P.map (fun u ↦ (∑ i, X i u) / σ)) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((3 / σ ^ 3) * ∑ i, ∫ u, |X i u| ^ 3 ∂P) := by
  let μ : ι → Measure ℝ := fun i ↦ P.map (X i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by dsimp only [μ]; rw [Measure.map_apply_of_aemeasurable (hmeas i) MeasurableSet.univ]; simp⟩
  have hpi : P.map (fun u i ↦ X i u) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hindep
  have hsum_law : P.map (fun u ↦ (∑ i, X i u) / σ) = (Measure.piConv μ).map (fun s ↦ s / σ) := by
    rw [Measure.piConv_def, Measure.map_map (by fun_prop) (by fun_prop), ← hpi,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (aemeasurable_pi_iff.mpr hmeas)]; rfl
  have hμ_m : ∀ i, ∫ x, x ∂μ i = 0 := fun i ↦ by
    dsimp only [μ]; rw [integral_map (hmeas i) (by fun_prop)]; exact hm i
  have hμ_3 : ∀ i, Integrable (fun x : ℝ ↦ |x| ^ 3) (μ i) := fun i ↦
    (integrable_map_measure (by fun_prop) (hmeas i)).mpr (h3 i)
  have hμ_sq : σ ^ 2 = ∑ i, ∫ x, x ^ 2 ∂μ i := by
    rw [hσ_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [μ]; rw [integral_map (hmeas i) (by fun_prop)]
  rw [hsum_law]
  refine (wassersteinEDist_one_map_div_piConv_gaussianReal_le μ hμ_m hμ_3 hσ_pos hμ_sq).trans_eq ?_
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [μ]; rw [integral_map (hmeas i) (by fun_prop)]

/-- **Quantitative `W₁` Berry–Esseen Rate for Convolution Powers (`n ≥ 1` i.i.d. Summands)**:
for a centered Borel probability measure `μ` on `ℝ` with variance `σ₀ ^ 2 = ∫ x, x ^ 2 ∂μ`
(`σ₀ > 0`), finite third absolute moment `∫ x, |x| ^ 3 ∂μ`, and `n ≠ 0`,
`W₁((μ.convolutionPower n).map (· / (σ₀ * √n)), N(0, 1)) ≤ 3 * (∫ |x|^3 ∂μ) / (σ₀ ^ 3 * √n)`. -/
theorem wassersteinEDist_one_convolutionPower_gaussianReal_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hm : ∫ x, x ∂μ = 0) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    {σ₀ : ℝ} (hσ₀_pos : 0 < σ₀) (hσ₀_sq : σ₀ ^ 2 = ∫ x, x ^ 2 ∂μ) {n : ℕ} (hn : n ≠ 0) :
    TauCeti.wassersteinEDist 1
        ((μ.convolutionPower n).map (fun s ↦ s / (σ₀ * sqrt n))) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 * (∫ x, |x| ^ 3 ∂μ) / (σ₀ ^ 3 * sqrt n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < sqrt n := sqrt_pos.mpr hn_pos
  have hconv : μ.convolutionPower n = Measure.piConv (fun _ : Fin n ↦ μ) := by
    simpa using (Measure.piConv_const_eq_convolutionPower (ι := Fin n) μ).symm
  have hσ_sq : (σ₀ * sqrt n) ^ 2 = ∑ _ : Fin n, ∫ x, x ^ 2 ∂μ := by
    rw [mul_pow, sq_sqrt hn_pos.le, hσ₀_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [hconv]
  refine (wassersteinEDist_one_map_div_piConv_gaussianReal_le (fun _ : Fin n ↦ μ)
    (fun _ ↦ hm) (fun _ ↦ h3) (mul_pos hσ₀_pos hsqrt_pos) hσ_sq).trans_eq ?_
  congr 1; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  have hsqrt_cube : (sqrt n) ^ 3 = (n : ℝ) * sqrt n := by
    calc (sqrt n) ^ 3 = (sqrt n) ^ 2 * sqrt n := by ring
      _ = (n : ℝ) * sqrt n := by rw [sq_sqrt hn_pos.le]
  rw [hsqrt_cube]; field_simp [hσ₀_pos.ne', hsqrt_pos.ne', hn_pos.ne']

/-- **Quantitative `W₁` Berry–Esseen Rate for i.i.d. Random Variables**:
for a non-empty finite family `(X i)_{i : ι}` of i.i.d. centered random variables on `(Ω, P)` with
common law `μ`, variance `σ₀ ^ 2 = ∫ x, x ^ 2 ∂μ` (`σ₀ > 0`), and finite third absolute moment,
`W₁(Law((∑ i, X i) / (σ₀ * √|ι|)), N(0, 1)) ≤ 3 * (∫ |x|^3 ∂μ) / (σ₀ ^ 3 * √|ι|)`. -/
theorem wassersteinEDist_one_iid_sum_div_gaussianReal_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hm : ∫ x, x ∂μ = 0) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    {σ₀ : ℝ} (hσ₀_pos : 0 < σ₀) (hσ₀_sq : σ₀ ^ 2 = ∫ x, x ^ 2 ∂μ) :
    TauCeti.wassersteinEDist 1
        (P.map (fun u ↦ (∑ i, X i u) / (σ₀ * sqrt (Fintype.card ι)))) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 * (∫ x, |x| ^ 3 ∂μ) / (σ₀ ^ 3 * sqrt (Fintype.card ι))) := by
  have hlaw := hindep.hasLaw_sum_convolutionPower hX
  have hdiv_meas : Measurable (fun s : ℝ ↦ s / (σ₀ * sqrt (Fintype.card ι))) := by fun_prop
  have hmap : P.map (fun u ↦ (∑ i, X i u) / (σ₀ * sqrt (Fintype.card ι))) =
      (μ.convolutionPower (Fintype.card ι)).map (fun s ↦ s / (σ₀ * sqrt (Fintype.card ι))) := by
    rw [← hlaw.map_eq,
      AEMeasurable.map_map_of_aemeasurable hdiv_meas.aemeasurable hlaw.aemeasurable]
    congr 1; ext u; simp [Function.comp_apply]
  rw [hmap]
  exact wassersteinEDist_one_convolutionPower_gaussianReal_le hm h3 hσ₀_pos hσ₀_sq
    Fintype.card_ne_zero
end WassersteinCLT
end ProbabilityTheory
