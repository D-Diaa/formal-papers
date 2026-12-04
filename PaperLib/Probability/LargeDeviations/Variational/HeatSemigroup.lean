module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multidimensional Gaussian Heat Semigroup and Parametric Differentiation

This module develops the finite-dimensional Gaussian heat semigroup `PaperLib.heatSemigroup` on
`Fin m → ℝ` and parametric differentiation of polynomial-weighted Gaussian integrals
`PaperLib.heatWeighted`:

1. **Gaussian heat kernel and Chapman–Kolmogorov semigroup**:
   `PaperLib.heatKernel1D`, `PaperLib.heatKernel`, `PaperLib.heatSemigroup`,
   `PaperLib.heatSemigroup_eq_integral_gaussianPi`, `PaperLib.heatSemigroup_bounds`, and
   `PaperLib.heatSemigroup_comp`.
2. **Smoothness and polynomial-weighted Gaussian integrals**:
   differentiation under the integral sign along arbitrary spatial directions
   (`PaperLib.hasDerivAt_heatWeighted_dir`) and in variance time `s > 0`
   (`PaperLib.hasDerivAt_heatWeighted_time`), together with uniform Gaussian-polynomial domination
   bounds (`PaperLib.heatKernel_le_dom`, `PaperLib.integrable_dom_poly`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics, vol. 19,
  AMS, Providence, RI, 2010, §2.3 (Heat kernel and fundamental solution).
* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib

/-! ### 1. Gaussian Heat Kernel and Semigroup -/

/-- One-dimensional centered Gaussian heat kernel of variance `s > 0`. -/
noncomputable def heatKernel1D (s u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-u ^ 2 / (2 * s))

/-- `m`-dimensional isotropic Gaussian heat kernel on `Fin m → ℝ` of variance `s > 0`. -/
noncomputable def heatKernel (m : ℕ) (s : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∏ k : Fin m, heatKernel1D s (x k)

/-- Weighted Gaussian heat-kernel integral `∫ w, ψ w * P s (w - x) * heatKernel m s (w - x)`. -/
noncomputable def heatWeighted (m : ℕ) (ψ : (Fin m → ℝ) → ℝ)
    (P : ℝ → (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∫ w : Fin m → ℝ, ψ w * P s (w - x) * heatKernel m s (w - x)

lemma heatWeighted_def (m : ℕ) (ψ : (Fin m → ℝ) → ℝ)
    (P : ℝ → (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) :
    heatWeighted m ψ P s x = ∫ w : Fin m → ℝ, ψ w * P s (w - x) * heatKernel m s (w - x) := by
  rfl

/-- `m`-dimensional Gaussian heat semigroup `(P_s ψ)(x) = ∫ w, ψ w * heatKernel m s (w - x)`. -/
noncomputable def heatSemigroup (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∫ w : Fin m → ℝ, ψ w * heatKernel m s (w - x)

lemma heatSemigroup_def (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) :
    heatSemigroup m ψ s x = ∫ w : Fin m → ℝ, ψ w * heatKernel m s (w - x) := by
  rfl

lemma heatKernel1D_eq_gaussianPDFReal {s : ℝ} (hs : 0 < s) (u : ℝ) :
    heatKernel1D s u = gaussianPDFReal 0 ⟨s, hs.le⟩ u := by
  simp only [heatKernel1D, gaussianPDFReal, sub_zero]
  rfl

lemma heatKernel1D_pos {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 < heatKernel1D s u := by
  rw [heatKernel1D_eq_gaussianPDFReal hs]
  exact gaussianPDFReal_pos 0 ⟨s, hs.le⟩ u (Subtype.coe_ne_coe.mp hs.ne')

lemma heatKernel1D_nonneg {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 ≤ heatKernel1D s u :=
  (heatKernel1D_pos hs u).le

lemma heatKernel_pos {m : ℕ} {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) : 0 < heatKernel m s x :=
  Finset.prod_pos fun k _ ↦ heatKernel1D_pos hs (x k)

lemma heatKernel_nonneg {m : ℕ} {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) : 0 ≤ heatKernel m s x :=
  (heatKernel_pos hs x).le

@[fun_prop]
lemma measurable_heatKernel1D {s : ℝ} (hs : 0 < s) : Measurable (heatKernel1D s) := by
  have heq : heatKernel1D s = gaussianPDFReal 0 ⟨s, hs.le⟩ :=
    funext (heatKernel1D_eq_gaussianPDFReal hs)
  rw [heq]
  exact measurable_gaussianPDFReal 0 ⟨s, hs.le⟩

@[fun_prop]
lemma measurable_heatKernel {m : ℕ} {s : ℝ} (hs : 0 < s) : Measurable (heatKernel m s) :=
  Finset.measurable_prod Finset.univ fun k _ ↦
    (measurable_heatKernel1D hs).comp (measurable_pi_apply k)

lemma integral_heatKernel1D {s : ℝ} (hs : 0 < s) : ∫ u : ℝ, heatKernel1D s u = 1 := by
  simp_rw [heatKernel1D_eq_gaussianPDFReal hs]
  exact integral_gaussianPDFReal_eq_one 0 (Subtype.coe_ne_coe.mp hs.ne')

lemma integral_heatKernel {m : ℕ} {s : ℝ} (hs : 0 < s) :
    ∫ x : Fin m → ℝ, heatKernel m s x = 1 := by
  have h : ∫ x : Fin m → ℝ, ∏ k : Fin m, heatKernel1D s (x k) =
      ∏ _k : Fin m, ∫ u : ℝ, heatKernel1D s u :=
    integral_fintype_prod_eq_prod fun _ u ↦ heatKernel1D s u
  simp [heatKernel, h, integral_heatKernel1D hs]

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integrable_abs_pow_mul_exp_neg {b : ℝ} (hb : 0 < b) (r : ℕ) :
    Integrable (fun u : ℝ ↦ |u| ^ r * Real.exp (-b * u ^ 2)) := by
  have hr : (-1 : ℝ) < (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have h1 : Integrable (fun u : ℝ ↦ u ^ (r : ℝ) * Real.exp (-b * u ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq hb hr
  have h2 : IntegrableOn (fun u : ℝ ↦ |u| ^ r * Real.exp (-b * u ^ 2)) (Ioi 0) := by
    refine h1.integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hu, Real.rpow_natCast]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, h2⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, abs_neg, neg_sq] using h2

private lemma integrable_heatKernel_mul_poly {m : ℕ} {b : ℝ} (hb : 0 < b)
    (r : Fin m → ℕ) :
    Integrable (fun x : Fin m → ℝ ↦ ∏ k : Fin m, |x k| ^ r k * Real.exp (-b * (x k) ^ 2)) :=
  MeasureTheory.Integrable.fintype_prod fun k ↦ integrable_abs_pow_mul_exp_neg hb (r k)

private lemma integrable_heatKernel {m : ℕ} {s : ℝ} (hs : 0 < s) :
    Integrable (heatKernel m s) :=
  MeasureTheory.Integrable.fintype_prod fun _ ↦ by
    have heq : heatKernel1D s = gaussianPDFReal 0 ⟨s, hs.le⟩ :=
      funext (heatKernel1D_eq_gaussianPDFReal hs)
    rw [heq]
    exact integrable_gaussianPDFReal 0 ⟨s, hs.le⟩

private lemma lintegral_fin_prod_eq_prod : ∀ {m : ℕ} {μ : Fin m → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] (f : Fin m → ℝ → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin m → ℝ, ∏ i : Fin m, f i (x i) ∂(Measure.pi μ) =
      ∏ i : Fin m, ∫⁻ x : ℝ, f i x ∂(μ i)
  | 0, _, _, _, _ => by simp
  | m + 1, μ, _, f, hf => by
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hrew : ∫⁻ x : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), f i (x i) ∂(Measure.pi μ) =
        ∫⁻ p : ℝ × (Fin m → ℝ), f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i)
          ∂((μ 0).prod (Measure.pi fun i : Fin m ↦ μ i.succ)) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      refine lintegral_congr fun p ↦ ?_
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    rw [hrew, lintegral_prod]
    swap
    · exact ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun i _ ↦
          (hf i.succ).comp ((measurable_pi_apply i).comp measurable_snd)) |>.aemeasurable
    have hinner (x : ℝ) :
        ∫⁻ y : Fin m → ℝ, f 0 x * ∏ i : Fin m, f i.succ (y i)
            ∂(Measure.pi fun i : Fin m ↦ μ i.succ) =
          f 0 x * ∏ i : Fin m, ∫⁻ z : ℝ, f i.succ z ∂(μ i.succ) := by
      rw [lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun i _ ↦
          (hf i.succ).comp (measurable_pi_apply i)),
        lintegral_fin_prod_eq_prod (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    simp_rw [hinner, lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

private lemma measure_pi_gaussianReal_eq_withDensity {m : ℕ} {s : ℝ} (hs : 0 < s) :
    Measure.pi (fun _ : Fin m ↦ gaussianReal 0 ⟨s, hs.le⟩) =
      (volume : Measure (Fin m → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (heatKernel m s x)) := by
  let vs : ℝ≥0 := ⟨s, hs.le⟩
  let _ : IsProbabilityMeasure (gaussianReal 0 vs) :=
    instIsProbabilityMeasureGaussianReal 0 vs
  let _ : ∀ _ : Fin m, SigmaFinite (gaussianReal 0 vs) := fun _ ↦ inferInstance
  have hv : vs ≠ 0 := Subtype.coe_ne_coe.mp hs.ne'
  refine Measure.pi_eq (μ := fun _ : Fin m ↦ gaussianReal 0 vs) fun t ht ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht)]
  have h_eq : ∫⁻ x in Set.univ.pi t, ENNReal.ofReal (heatKernel m s x) ∂volume =
      ∫⁻ x : Fin m → ℝ, ∏ k : Fin m,
        (t k).indicator (fun u ↦ ENNReal.ofReal (heatKernel1D s u)) (x k) ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi ht)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.univ.pi t
    · rw [Set.indicator_of_mem hx]
      have h1 : ∀ k : Fin m,
          (t k).indicator (fun u ↦ ENNReal.ofReal (heatKernel1D s u)) (x k) =
            ENNReal.ofReal (heatKernel1D s (x k)) := fun k ↦
        Set.indicator_of_mem (hx k (Set.mem_univ k)) _
      simp_rw [h1, heatKernel]
      exact ENNReal.ofReal_prod_of_nonneg fun k _ ↦ heatKernel1D_nonneg hs (x k)
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨k₀, hk₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)).symm
  rw [h_eq]
  have hvol : (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ)) :=
    rfl
  rw [hvol, lintegral_fin_prod_eq_prod]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [lintegral_indicator (ht k), gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (ht k)]
    refine setLIntegral_congr_fun (ht k) fun u _ ↦ ?_
    rw [gaussianPDF, heatKernel1D_eq_gaussianPDFReal hs]
  · intro k
    exact (ENNReal.measurable_ofReal.comp (measurable_heatKernel1D hs)).indicator (ht k)

/-- The heat semigroup equals expectation under the isotropic product Gaussian measure of
variance `s > 0`. -/
theorem heatSemigroup_eq_integral_gaussianPi {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) :
    heatSemigroup m ψ s x =
      ∫ z : Fin m → ℝ, ψ (x + z) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 ⟨s, hs.le⟩) := by
  have h1 : heatSemigroup m ψ s x = ∫ z : Fin m → ℝ, ψ (x + z) * heatKernel m s z := by
    unfold heatSemigroup
    have htr := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure (Fin m → ℝ)))
      (fun w : Fin m → ℝ ↦ ψ w * heatKernel m s (w - x)) x
    simpa [add_sub_cancel_left] using htr.symm
  rw [h1, measure_pi_gaussianReal_eq_withDensity hs]
  have hm : AEMeasurable (fun z : Fin m → ℝ ↦ ENNReal.ofReal (heatKernel m s z)) volume :=
    (ENNReal.measurable_ofReal.comp (measurable_heatKernel hs)).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (heatKernel_nonneg hs z), smul_eq_mul, mul_comm]

/-- Heat semigroup preserves uniform lower and upper bounds. -/
theorem heatSemigroup_bounds {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {a b : ℝ}
    (hψ_bdd : ∀ w, a ≤ ψ w ∧ ψ w ≤ b) {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) :
    a ≤ heatSemigroup m ψ s x ∧ heatSemigroup m ψ s x ≤ b := by
  have hkh : Integrable (fun w : Fin m → ℝ ↦ heatKernel m s (w - x)) :=
    (integrable_heatKernel hs).comp_sub_right x
  have hψk_int : Integrable (fun w : Fin m → ℝ ↦ ψ w * heatKernel m s (w - x)) := by
    refine Integrable.mono' (hkh.const_mul (max |a| |b|))
      (hψ_meas.mul hkh.aestronglyMeasurable) (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
    have hwa : |ψ w| ≤ max |a| |b| := by
      have ⟨h1, h2⟩ := hψ_bdd w
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    exact mul_le_mul_of_nonneg_right hwa (heatKernel_nonneg hs _)
  have hint1 : ∫ w : Fin m → ℝ, heatKernel m s (w - x) = 1 := by
    rw [MeasureTheory.integral_sub_right_eq_self (heatKernel m s) x, integral_heatKernel hs]
  constructor
  · have ha : a = ∫ w : Fin m → ℝ, a * heatKernel m s (w - x) := by
      rw [integral_const_mul, hint1, mul_one]
    rw [ha]
    exact integral_mono (hkh.const_mul a) hψk_int fun w ↦
      mul_le_mul_of_nonneg_right (hψ_bdd w).1 (heatKernel_nonneg hs _)
  · have hb : b = ∫ w : Fin m → ℝ, b * heatKernel m s (w - x) := by
      rw [integral_const_mul, hint1, mul_one]
    rw [hb]
    exact integral_mono hψk_int (hkh.const_mul b) fun w ↦
      mul_le_mul_of_nonneg_right (hψ_bdd w).2 (heatKernel_nonneg hs _)

/-- **Chapman–Kolmogorov semigroup identity**: `P_{s₂} (P_{s₁} ψ) = P_{s₁ + s₂} ψ` for
`s₁, s₂ > 0` and bounded measurable `ψ`. -/
theorem heatSemigroup_comp {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : Measurable ψ) {B : ℝ} (hψ_bdd : ∀ w, |ψ w| ≤ B)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (x : Fin m → ℝ) :
    heatSemigroup m (heatSemigroup m ψ s₁) s₂ x = heatSemigroup m ψ (s₁ + s₂) x := by
  let vs₁ : ℝ≥0 := ⟨s₁, hs₁.le⟩
  let vs₂ : ℝ≥0 := ⟨s₂, hs₂.le⟩
  let vs₁₂ : ℝ≥0 := ⟨s₁ + s₂, (add_pos hs₁ hs₂).le⟩
  let _ : IsProbabilityMeasure (gaussianReal 0 vs₁) :=
    instIsProbabilityMeasureGaussianReal 0 vs₁
  let _ : IsProbabilityMeasure (gaussianReal 0 vs₂) :=
    instIsProbabilityMeasureGaussianReal 0 vs₂
  let _ : IsProbabilityMeasure (gaussianReal 0 vs₁₂) :=
    instIsProbabilityMeasureGaussianReal 0 vs₁₂
  let _ : ∀ _ : Fin m, IsProbabilityMeasure (gaussianReal 0 vs₁) := fun _ ↦ inferInstance
  let _ : ∀ _ : Fin m, IsProbabilityMeasure (gaussianReal 0 vs₂) := fun _ ↦ inferInstance
  let _ : ∀ _ : Fin m, SigmaFinite (gaussianReal 0 vs₁₂) := fun _ ↦ inferInstance
  let _ : ∀ _ : Fin m, SigmaFinite ((gaussianReal 0 vs₂).prod (gaussianReal 0 vs₁)) :=
    fun _ ↦ inferInstance
  let μ₁ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 vs₁
  let μ₂ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 vs₂
  let μ₁₂ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 vs₁₂
  let _ : IsProbabilityMeasure μ₁ := inferInstance
  let _ : IsProbabilityMeasure μ₂ := inferInstance
  let _ : IsFiniteMeasure (μ₂.prod μ₁) := inferInstance
  let _ : SFinite μ₁ := inferInstance
  have hadd_m : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hconv : (μ₂.prod μ₁).map (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 + p.2) = μ₁₂ := by
    symm
    refine Measure.pi_eq (μ := fun _ : Fin m ↦ gaussianReal 0 vs₁₂) fun t ht ↦ ?_
    rw [Measure.map_apply hadd_m (MeasurableSet.univ_pi ht)]
    let zip : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ × ℝ) := fun p k ↦ (p.1 k, p.2 k)
    have hzip_m : Measurable zip := measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    have hadd1_m : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
    have hpre : (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 + p.2) ⁻¹' Set.univ.pi t =
        zip ⁻¹' Set.univ.pi (fun k ↦ (fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' t k) := by
      ext ⟨y, z⟩; simp [zip]
    have hmap_zip : (μ₂.prod μ₁).map zip =
        Measure.pi (fun _ : Fin m ↦ (gaussianReal 0 vs₂).prod (gaussianReal 0 vs₁)) := by
      symm
      refine Measure.pi_eq (μ := fun _ : Fin m ↦ (gaussianReal 0 vs₂).prod (gaussianReal 0 vs₁))
        fun u hu ↦ ?_
      rw [Measure.map_apply hzip_m (MeasurableSet.univ_pi hu)]
      have heq_pre : zip ⁻¹' Set.univ.pi u =
          {p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k, (p.1 k, p.2 k) ∈ u k} := by
        ext ⟨y, z⟩; simp [zip]
      rw [heq_pre, Measure.prod_apply (heq_pre ▸ hzip_m (MeasurableSet.univ_pi hu))]
      have hsec (y : Fin m → ℝ) :
          μ₁ (Prod.mk y ⁻¹' {p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k, (p.1 k, p.2 k) ∈ u k}) =
            ∏ k : Fin m, gaussianReal 0 vs₁ (Prod.mk (y k) ⁻¹' u k) := by
        have hset : Prod.mk y ⁻¹' {p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k, (p.1 k, p.2 k) ∈ u k} =
            Set.univ.pi (fun k ↦ Prod.mk (y k) ⁻¹' u k) := by ext z; simp
        rw [hset, Measure.pi_pi]
      simp_rw [hsec]
      rw [lintegral_fin_prod_eq_prod
        (μ := fun _ : Fin m ↦ gaussianReal 0 vs₂)
        (fun k y ↦ gaussianReal 0 vs₁ (Prod.mk y ⁻¹' u k))
        (fun k ↦ measurable_measure_prodMk_left (hu k))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Measure.prod_apply (hu k)]
    rw [hpre, ← Measure.map_apply hzip_m (MeasurableSet.univ_pi fun k ↦ hadd1_m (ht k)),
      hmap_zip, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1d : ((gaussianReal 0 vs₂).prod (gaussianReal 0 vs₁)).map
        (fun q : ℝ × ℝ ↦ q.1 + q.2) = gaussianReal 0 vs₁₂ := by
      have hc := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := vs₂) (v₂ := vs₁)
      rw [Measure.conv, add_zero] at hc
      have hv_eq : vs₂ + vs₁ = vs₁₂ := by
        apply Subtype.ext
        change s₂ + s₁ = s₁ + s₂
        ring
      rw [hv_eq] at hc
      exact hc
    rw [← Measure.map_apply hadd1_m (ht k), h1d]
  rw [heatSemigroup_eq_integral_gaussianPi hs₂ x,
    heatSemigroup_eq_integral_gaussianPi (add_pos hs₁ hs₂) x]
  simp_rw [heatSemigroup_eq_integral_gaussianPi hs₁]
  change (∫ y : Fin m → ℝ, ∫ z : Fin m → ℝ, ψ (x + y + z) ∂μ₁ ∂μ₂) =
    ∫ z : Fin m → ℝ, ψ (x + z) ∂μ₁₂
  have hint : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ψ (x + p.1 + p.2)) (μ₂.prod μ₁) :=
    Integrable.mono' (integrable_const (max B 0))
      (hψ_meas.comp
        ((measurable_const.add measurable_fst).add measurable_snd)).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact (hψ_bdd _).trans (le_max_left B 0))
  rw [← integral_prod _ hint]
  have heq_arg : (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ψ (x + p.1 + p.2)) =
      fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ψ (x + (p.1 + p.2)) := by
    ext ⟨y, z⟩; simp [add_assoc]
  have hshift_m : Measurable (fun z : Fin m → ℝ ↦ ψ (x + z)) :=
    hψ_meas.comp (measurable_const.add measurable_id)
  rw [heq_arg, ← hconv, integral_map hadd_m.aemeasurable hshift_m.aestronglyMeasurable]

/-! ### 2. Differentiation of Weighted Gaussian Integrals -/

private lemma hasDerivAt_finset_prod_aux {ι : Type*} [DecidableEq ι] (u : Finset ι)
    {f f' : ι → ℝ → ℝ} {s : ℝ} (hf : ∀ k ∈ u, HasDerivAt (f k) (f' k s) s) :
    HasDerivAt (fun t ↦ ∏ k ∈ u, f k t)
      (∑ k ∈ u, f' k s * ∏ j ∈ u.erase k, f j s) s := by
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℝ)
  | insert a t ha ih =>
    have ha_d : HasDerivAt (f a) (f' a s) s := hf a (Finset.mem_insert_self a t)
    have ht_d := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hmul := ha_d.mul ht_d
    have hfun : (fun x ↦ f a x * ∏ k ∈ t, f k x) = fun x ↦ ∏ k ∈ insert a t, f k x := by
      ext x; rw [Finset.prod_insert ha]
    change HasDerivAt (fun x ↦ f a x * ∏ k ∈ t, f k x) _ s at hmul
    rw [hfun] at hmul
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma hasDerivAt_heatKernel1D_u {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun r ↦ heatKernel1D s r) (-(u / s) * heatKernel1D s u) u := by
  unfold heatKernel1D
  have h1 : HasDerivAt (fun r ↦ -r ^ 2 / (2 * s)) (-(u / s)) u := by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    convert (hsq.neg.div_const (2 * s)) using 1
    field_simp [hs.ne']
  convert (h1.exp.const_mul (Real.sqrt (2 * Real.pi * s))⁻¹) using 1
  ring

private lemma hasDerivAt_heatKernel1D_s {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (fun t ↦ heatKernel1D t u)
      ((1 / 2 : ℝ) * (u ^ 2 / s ^ 2 - 1 / s) * heatKernel1D s u) s := by
  unfold heatKernel1D
  have h2pi_pos : 0 < 2 * Real.pi * s := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr h2pi_pos
  have hA : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi * t))⁻¹)
      (-(1 / (2 * s)) * (Real.sqrt (2 * Real.pi * s))⁻¹) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi * t))
        (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * s))) s := by
      have hcomp := hlin.sqrt h2pi_pos.ne'
      convert hcomp using 1
    have hinv := hsq.inv hsqrt_pos.ne'
    convert hinv using 1
    have hsq2 : Real.sqrt (2 * Real.pi * s) ^ 2 = 2 * Real.pi * s := Real.sq_sqrt h2pi_pos.le
    rw [hsq2]
    field_simp [hsqrt_pos.ne', hs.ne', Real.pi_pos.ne']
  have hB : HasDerivAt (fun t : ℝ ↦ Real.exp (-u ^ 2 / (2 * t)))
      ((u ^ 2 / (2 * s ^ 2)) * Real.exp (-u ^ 2 / (2 * s))) s := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ -u ^ 2 / (2 * t)) (u ^ 2 / (2 * s ^ 2)) s := by
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
        simpa using (hasDerivAt_id s).const_mul 2
      have hinv := (h2t.inv (by positivity : (2 * s) ≠ 0)).const_mul (-u ^ 2)
      have hfn : (fun t : ℝ ↦ -u ^ 2 * (2 * t)⁻¹) = fun t : ℝ ↦ -u ^ 2 / (2 * t) := by
        ext t; rw [div_eq_mul_inv]
      change HasDerivAt (fun t : ℝ ↦ -u ^ 2 * (2 * t)⁻¹) _ s at hinv
      rw [hfn] at hinv
      convert hinv using 1
      field_simp [hs.ne']
    convert hdiv.exp using 1
    ring
  convert hA.mul hB using 1
  ring

private lemma hasDerivAt_heatKernel_dir {m : ℕ} {s : ℝ} (hs : 0 < s)
    (w x v : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ heatKernel m s (w - (x + r • v)))
      ((∑ k : Fin m, ((w k - (x k + t * v k)) / s) * v k) *
        heatKernel m s (w - (x + t • v))) t := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun r : ℝ ↦ heatKernel1D s (w k - (x k + r * v k)))
        ((((w k - (x k + t * v k)) / s) * v k) *
          heatKernel1D s (w k - (x k + t * v k))) t := fun k _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ w k - (x k + r * v k)) (-v k) t := by
      have hmul : HasDerivAt (fun r : ℝ ↦ r * v k) (v k) t := by
        simpa using (hasDerivAt_id t).mul_const (v k)
      have hadd := (hasDerivAt_const t (x k)).add hmul
      have hsub := (hasDerivAt_const t (w k)).sub hadd
      convert hsub using 1
      ring
    have hcomp := (hasDerivAt_heatKernel1D_u hs (w k - (x k + t * v k))).comp t hlin
    have hcomp' : HasDerivAt (fun r : ℝ ↦ heatKernel1D s (w k - (x k + r * v k)))
        (-((w k - (x k + t * v k)) / s) * heatKernel1D s (w k - (x k + t * v k)) * -v k) t :=
      hcomp
    convert hcomp' using 1
    ring
  have hprod := hasDerivAt_finset_prod_aux (Finset.univ : Finset (Fin m))
    (f := fun k r ↦ heatKernel1D s (w k - (x k + r * v k)))
    (f' := fun k r ↦ (((w k - (x k + r * v k)) / s) * v k) *
      heatKernel1D s (w k - (x k + r * v k))) h1
  have hfun : (fun r : ℝ ↦ ∏ k : Fin m, heatKernel1D s (w k - (x k + r * v k))) =
      fun r : ℝ ↦ heatKernel m s (w - (x + r • v)) := by
    ext r; simp [heatKernel]
  rw [hfun] at hprod
  convert hprod using 1
  unfold heatKernel
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j ↦ heatKernel1D s ((w - (x + t • v)) j)) (Finset.mem_univ k)]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_heatKernel_s {m : ℕ} {s : ℝ} (hs : 0 < s) (y : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ heatKernel m t y)
      (((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / s ^ 2 - 1 / s)) * heatKernel m s y) s := by
  have hprod := hasDerivAt_finset_prod_aux (Finset.univ : Finset (Fin m))
    (f := fun k t ↦ heatKernel1D t (y k))
    (f' := fun k t ↦ (1 / 2 : ℝ) * ((y k) ^ 2 / t ^ 2 - 1 / t) * heatKernel1D t (y k))
    fun k _ ↦ hasDerivAt_heatKernel1D_s hs (y k)
  have hfun : (fun t : ℝ ↦ ∏ k : Fin m, heatKernel1D t (y k)) = fun t ↦ heatKernel m t y := by
    ext t; rfl
  rw [hfun] at hprod
  convert hprod using 1
  unfold heatKernel
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ heatKernel1D s (y j)) (Finset.mem_univ k)]
  ring

private lemma exp_sub_le_shifted {s δ S u u₀ : ℝ} (hδ : 0 < δ) (hs1 : δ / 2 ≤ s) (hs2 : s ≤ S)
    (hu : |u - u₀| ≤ 1) :
    Real.exp (-u ^ 2 / (2 * s)) ≤ Real.exp (1 / δ) * Real.exp (-(1 / (4 * S)) * u₀ ^ 2) := by
  have hS : 0 < S := lt_of_lt_of_le (half_pos hδ) (hs1.trans hs2)
  have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hδ) hs1
  have hsq : u₀ ^ 2 / 2 - 1 ≤ u ^ 2 := by
    have hdiff : (u - u₀) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (u - u₀)]
    nlinarith [sq_nonneg (2 * u - u₀)]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -u ^ 2 / (2 * s) ≤ -(u₀ ^ 2 / 2 - 1) / (2 * s) :=
    div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have h2 : -(u₀ ^ 2 / 2 - 1) / (2 * s) = 1 / (2 * s) - u₀ ^ 2 / (4 * s) := by ring
  have h3 : 1 / (2 * s) ≤ 1 / δ := by
    rw [one_div_le_one_div (by positivity) hδ]; linarith
  have h4 : u₀ ^ 2 / (4 * S) ≤ u₀ ^ 2 / (4 * s) :=
    div_le_div_of_nonneg_left (sq_nonneg u₀) (by positivity) (by linarith)
  have h5 : -(1 / (4 * S)) * u₀ ^ 2 = -(u₀ ^ 2 / (4 * S)) := by ring
  linarith

/-- Uniform Gaussian domination of `heatKernel m s (w - x)` for `s ∈ [δ/2, S]` and
`‖x - x₀‖_∞ ≤ 1`. -/
lemma heatKernel_le_dom {m : ℕ} {δ S s : ℝ} (hδ : 0 < δ) (hs1 : δ / 2 ≤ s) (hs2 : s ≤ S)
    {x x₀ w : Fin m → ℝ} (hx : ∀ k : Fin m, |x k - x₀ k| ≤ 1) :
    heatKernel m s (w - x) ≤
      ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
        ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (w k - x₀ k) ^ 2) := by
  unfold heatKernel
  have hpow : ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m =
      ∏ _k : Fin m, ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ ↦ heatKernel1D_nonneg (lt_of_lt_of_le (half_pos hδ) hs1) _)
    fun k _ ↦ ?_
  unfold heatKernel1D
  have hsqrt : (Real.sqrt (2 * Real.pi * s))⁻¹ ≤ (Real.sqrt (Real.pi * δ))⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.pi_pos]
  have hexp : Real.exp (-(w k - x k) ^ 2 / (2 * s)) ≤
      Real.exp (1 / δ) * Real.exp (-(1 / (4 * S)) * (w k - x₀ k) ^ 2) := by
    refine exp_sub_le_shifted hδ hs1 hs2 ?_
    have hdiff : (w k - x k) - (w k - x₀ k) = -(x k - x₀ k) := by ring
    rw [hdiff, abs_neg]
    exact hx k
  calc
    (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(w k - x k) ^ 2 / (2 * s))
        ≤ (Real.sqrt (Real.pi * δ))⁻¹ *
            (Real.exp (1 / δ) * Real.exp (-(1 / (4 * S)) * (w k - x₀ k) ^ 2)) :=
          mul_le_mul hsqrt hexp (Real.exp_nonneg _) (by positivity)
    _ = (Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ) *
          Real.exp (-(1 / (4 * S)) * (w k - x₀ k) ^ 2) := by ring

/-- Integrability of polynomial-weighted shifted Gaussian envelopes on `Fin m → ℝ`. -/
lemma integrable_dom_poly {m : ℕ} {b : ℝ} (hb : 0 < b) (r : ℕ) (x₀ : Fin m → ℝ) :
    Integrable (fun w : Fin m → ℝ ↦
      (1 + ∑ k : Fin m, |w k - x₀ k| ^ r) *
        ∏ k : Fin m, Real.exp (-b * (w k - x₀ k) ^ 2)) := by
  have hshift : Integrable (fun z : Fin m → ℝ ↦
      (1 + ∑ k : Fin m, |z k| ^ r) * ∏ k : Fin m, Real.exp (-b * (z k) ^ 2)) := by
    have h0 : Integrable (fun z : Fin m → ℝ ↦ ∏ k : Fin m, Real.exp (-b * (z k) ^ 2)) := by
      simpa using integrable_heatKernel_mul_poly hb (fun _ : Fin m ↦ 0)
    have hsum : Integrable (fun z : Fin m → ℝ ↦
        ∑ j : Fin m, |z j| ^ r * ∏ k : Fin m, Real.exp (-b * (z k) ^ 2)) := by
      refine integrable_finset_sum_aux Finset.univ fun j _ ↦ ?_
      have heq : (fun z : Fin m → ℝ ↦ |z j| ^ r * ∏ k : Fin m, Real.exp (-b * (z k) ^ 2)) =
          fun z : Fin m → ℝ ↦ ∏ k : Fin m,
            |z k| ^ (if k = j then r else 0) * Real.exp (-b * (z k) ^ 2) := by
        ext z
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [heq]
      exact integrable_heatKernel_mul_poly hb (fun k ↦ if k = j then r else 0)
    convert h0.add hsum using 1
    ext z; simp [add_mul, Finset.sum_mul]
  exact hshift.comp_sub_right x₀

private lemma sum_abs_pow_le_dom {m : ℕ} {x x₀ w : Fin m → ℝ}
    (hx : ∀ k : Fin m, |x k - x₀ k| ≤ 1) (r : ℕ) :
    1 + ∑ k : Fin m, |w k - x k| ^ r ≤
      (2 ^ r * (m + 1) : ℝ) * (1 + ∑ k : Fin m, |w k - x₀ k| ^ r) := by
  have hterm (k : Fin m) : |w k - x k| ^ r ≤ (2 : ℝ) ^ r * (|w k - x₀ k| ^ r + 1) := by
    have htri : |w k - x k| ≤ |w k - x₀ k| + 1 := by
      calc |w k - x k| = |(w k - x₀ k) - (x k - x₀ k)| := by ring_nf
        _ ≤ |w k - x₀ k| + |x k - x₀ k| := abs_sub _ _
        _ ≤ |w k - x₀ k| + 1 := add_le_add le_rfl (hx k)
    have hmax : |w k - x₀ k| + 1 ≤ 2 * max |w k - x₀ k| 1 := by
      linarith [le_max_left |w k - x₀ k| 1, le_max_right |w k - x₀ k| 1]
    have hpow : |w k - x k| ^ r ≤ (2 * max |w k - x₀ k| 1) ^ r :=
      pow_le_pow_left₀ (abs_nonneg _) (htri.trans hmax) r
    rw [mul_pow] at hpow
    have hm : (max |w k - x₀ k| 1) ^ r ≤ |w k - x₀ k| ^ r + 1 := by
      rcases le_total |w k - x₀ k| 1 with hle | hle
      · rw [max_eq_right hle, one_pow]; linarith [pow_nonneg (abs_nonneg (w k - x₀ k)) r]
      · rw [max_eq_left hle]; linarith
    exact hpow.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hsum : ∑ k : Fin m, |w k - x k| ^ r ≤
      (2 : ℝ) ^ r * (∑ k : Fin m, |w k - x₀ k| ^ r) + (2 : ℝ) ^ r * m := by
    calc ∑ k : Fin m, |w k - x k| ^ r
        ≤ ∑ k : Fin m, (2 : ℝ) ^ r * (|w k - x₀ k| ^ r + 1) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (2 : ℝ) ^ r * (∑ k : Fin m, |w k - x₀ k| ^ r) + (2 : ℝ) ^ r * m := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add]
  have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have hSnn : 0 ≤ ∑ k : Fin m, |w k - x₀ k| ^ r :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) r
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hexp : (2 : ℝ) ^ r * (m + 1) * (1 + ∑ k : Fin m, |w k - x₀ k| ^ r) =
      (2 : ℝ) ^ r * m + (2 : ℝ) ^ r + (2 : ℝ) ^ r * m * (∑ k : Fin m, |w k - x₀ k| ^ r) +
        (2 : ℝ) ^ r * (∑ k : Fin m, |w k - x₀ k| ^ r) := by ring
  have hprod_nn : 0 ≤ (2 : ℝ) ^ r * m * (∑ k : Fin m, |w k - x₀ k| ^ r) := by positivity
  linarith

private lemma poly_bump_le {m : ℕ} (y : Fin m → ℝ) (r : ℕ) (k : Fin m) :
    1 + ∑ j : Fin m, |y j| ^ r ≤ (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ (r + 1)) ∧
    |y k| * (1 + ∑ j : Fin m, |y j| ^ r) ≤
      2 * (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ (r + 1)) := by
  have hpow_le (u : ℝ) : |u| ^ r ≤ |u| ^ (r + 1) + 1 := by
    rcases le_total |u| 1 with hle | hle
    · linarith [pow_le_one₀ (abs_nonneg u) hle (n := r), pow_nonneg (abs_nonneg u) (r + 1)]
    · have : |u| ^ r ≤ |u| ^ (r + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (abs_nonneg u) r]
      linarith
  have hmul_le (u v : ℝ) : |u| * |v| ^ r ≤ |u| ^ (r + 1) + |v| ^ (r + 1) := by
    rcases le_total |u| |v| with hle | hle
    · calc |u| * |v| ^ r ≤ |v| * |v| ^ r :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg v) r)
        _ = |v| ^ (r + 1) := by rw [pow_succ, mul_comm]
        _ ≤ |u| ^ (r + 1) + |v| ^ (r + 1) :=
            le_add_of_nonneg_left (pow_nonneg (abs_nonneg u) (r + 1))
    · calc |u| * |v| ^ r ≤ |u| * |u| ^ r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg v) hle r) (abs_nonneg u)
        _ = |u| ^ (r + 1) := by rw [pow_succ, mul_comm]
        _ ≤ |u| ^ (r + 1) + |v| ^ (r + 1) :=
            le_add_of_nonneg_right (pow_nonneg (abs_nonneg v) (r + 1))
  have hnn : 0 ≤ ∑ j : Fin m, |y j| ^ (r + 1) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  constructor
  · have hsum_le : ∑ j : Fin m, |y j| ^ r ≤ ∑ j : Fin m, (|y j| ^ (r + 1) + 1) :=
      Finset.sum_le_sum fun j _ ↦ hpow_le (y j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum_le
    nlinarith
  · have h1 : |y k| ≤ |y k| ^ (r + 1) + 1 := by
      rcases le_total |y k| 1 with hle | hle
      · linarith [pow_nonneg (abs_nonneg (y k)) (r + 1)]
      · have : |y k| ^ 1 ≤ |y k| ^ (r + 1) :=
          pow_le_pow_right₀ hle (Nat.succ_le_succ (Nat.zero_le r))
        simp only [pow_one] at this; linarith
    have h2 : |y k| * ∑ j : Fin m, |y j| ^ r ≤
        ∑ j : Fin m, (|y k| ^ (r + 1) + |y j| ^ (r + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hmul_le (y k) (y j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    have hyk_le : |y k| ^ (r + 1) ≤ ∑ j : Fin m, |y j| ^ (r + 1) :=
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (abs_nonneg (y j)) (r + 1)) (Finset.mem_univ k)
    nlinarith

private lemma poly_bump_sq_le {m : ℕ} (y : Fin m → ℝ) (r : ℕ) :
    (1 + ∑ j : Fin m, |y j| ^ r) * (∑ k : Fin m, |y k| ^ 2) ≤
      2 * (m + 1 : ℝ) ^ 2 * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
  have h1 (k : Fin m) : |y k| ^ 2 * (1 + ∑ j : Fin m, |y j| ^ r) ≤
      2 * (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
    have hmul (u v : ℝ) : |u| ^ 2 * |v| ^ r ≤ |u| ^ (r + 2) + |v| ^ (r + 2) := by
      rcases le_total |u| |v| with hle | hle
      · calc |u| ^ 2 * |v| ^ r ≤ |v| ^ 2 * |v| ^ r :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hle 2)
                (pow_nonneg (abs_nonneg v) r)
          _ = |v| ^ (r + 2) := by rw [← pow_add, add_comm]
          _ ≤ |u| ^ (r + 2) + |v| ^ (r + 2) :=
              le_add_of_nonneg_left (pow_nonneg (abs_nonneg u) (r + 2))
      · calc |u| ^ 2 * |v| ^ r ≤ |u| ^ 2 * |u| ^ r :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg v) hle r)
                (pow_nonneg (abs_nonneg u) 2)
          _ = |u| ^ (r + 2) := by rw [← pow_add, add_comm]
          _ ≤ |u| ^ (r + 2) + |v| ^ (r + 2) :=
              le_add_of_nonneg_right (pow_nonneg (abs_nonneg v) (r + 2))
    have ha : |y k| ^ 2 ≤ |y k| ^ (r + 2) + 1 := by
      rcases le_total |y k| 1 with hle | hle
      · linarith [pow_le_one₀ (abs_nonneg (y k)) hle (n := 2),
          pow_nonneg (abs_nonneg (y k)) (r + 2)]
      · have : |y k| ^ 2 ≤ |y k| ^ (r + 2) := pow_le_pow_right₀ hle (Nat.le_add_left 2 r)
        linarith
    have hb : |y k| ^ 2 * ∑ j : Fin m, |y j| ^ r ≤
        ∑ j : Fin m, (|y k| ^ (r + 2) + |y j| ^ (r + 2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hmul (y k) (y j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hb
    have hyk_le : |y k| ^ (r + 2) ≤ ∑ j : Fin m, |y j| ^ (r + 2) :=
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (abs_nonneg (y j)) (r + 2)) (Finset.mem_univ k)
    have hnn : 0 ≤ ∑ j : Fin m, |y j| ^ (r + 2) :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  calc (1 + ∑ j : Fin m, |y j| ^ r) * (∑ k : Fin m, |y k| ^ 2)
      = ∑ k : Fin m, |y k| ^ 2 * (1 + ∑ j : Fin m, |y j| ^ r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ _k : Fin m, 2 * (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) :=
        Finset.sum_le_sum fun k _ ↦ h1 k
    _ = (m : ℝ) * (2 * (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ (r + 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * (m + 1 : ℝ) ^ 2 * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
        have hnn : 0 ≤ 1 + ∑ j : Fin m, |y j| ^ (r + 2) := by positivity
        have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith

/-- Uniform polynomial bound on a weighted Gaussian integral `heatWeighted`. -/
lemma abs_heatWeighted_le {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hψ_bdd : ∀ w, |ψ w| ≤ B)
    {P : ℝ → (Fin m → ℝ) → ℝ} {A : ℝ} {r : ℕ} (hA : 0 ≤ A)
    {δ S : ℝ} (hδ : 0 < δ)
    (hP_bdd : ∀ s ∈ Icc δ S, ∀ y : Fin m → ℝ, |P s y| ≤ A * (1 + ∑ k : Fin m, |y k| ^ r))
    {s : ℝ} (hs : s ∈ Icc δ S) (x : Fin m → ℝ) :
    |heatWeighted m ψ P s x| ≤
      B * A * ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
        ∫ z : Fin m → ℝ, (1 + ∑ k : Fin m, |z k| ^ r) *
          ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (z k) ^ 2) := by
  have hs_pos : 0 < s := lt_of_lt_of_le hδ hs.1
  have hS_pos : 0 < S := lt_of_lt_of_le hs_pos hs.2
  have hs1 : δ / 2 ≤ s := by linarith [hs.1]
  have hdom_int : Integrable (fun w : Fin m → ℝ ↦
      B * A * ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
        ((1 + ∑ k : Fin m, |w k - x k| ^ r) *
          ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (w k - x k) ^ 2))) :=
    (integrable_dom_poly (b := 1 / (4 * S)) (by positivity) r x).const_mul _
  have hnorm : ∀ w : Fin m → ℝ,
      ‖ψ w * P s (w - x) * heatKernel m s (w - x)‖ ≤
        B * A * ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
          ((1 + ∑ k : Fin m, |w k - x k| ^ r) *
            ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (w k - x k) ^ 2)) := fun w ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg hs_pos _)]
    have hk := heatKernel_le_dom hδ hs1 hs.2 (x := x) (x₀ := x) (w := w) (fun _ ↦ by simp)
    have hp := hP_bdd s hs (w - x)
    have hψw := hψ_bdd w
    have hnn1 : 0 ≤ A * (1 + ∑ k : Fin m, |w k - x k| ^ r) :=
      mul_nonneg hA (by positivity)
    have h1 : |ψ w| * |P s (w - x)| ≤ B * (A * (1 + ∑ k : Fin m, |w k - x k| ^ r)) :=
      mul_le_mul hψw hp (abs_nonneg _) hB
    calc |ψ w| * |P s (w - x)| * heatKernel m s (w - x)
        ≤ (B * (A * (1 + ∑ k : Fin m, |w k - x k| ^ r))) *
            (((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
              ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (w k - x k) ^ 2)) :=
          mul_le_mul h1 hk (heatKernel_nonneg hs_pos _) (mul_nonneg hB hnn1)
      _ = B * A * ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
            ((1 + ∑ k : Fin m, |w k - x k| ^ r) *
              ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (w k - x k) ^ 2)) := by ring
  calc |heatWeighted m ψ P s x|
      = ‖∫ w : Fin m → ℝ, ψ w * P s (w - x) * heatKernel m s (w - x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ w : Fin m → ℝ, ‖ψ w * P s (w - x) * heatKernel m s (w - x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : Fin m → ℝ,
          B * A * ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
            ((1 + ∑ k : Fin m, |w k - x k| ^ r) *
              ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (w k - x k) ^ 2)) := by
        by_cases hint : Integrable (fun w : Fin m → ℝ ↦
            ‖ψ w * P s (w - x) * heatKernel m s (w - x)‖)
        · exact integral_mono hint hdom_int hnorm
        · rw [integral_undef hint]
          exact integral_nonneg fun w ↦ le_trans (norm_nonneg _) (hnorm w)
    _ = B * A * ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
          ∫ z : Fin m → ℝ, (1 + ∑ k : Fin m, |z k| ^ r) *
            ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (z k) ^ 2) := by
        rw [integral_const_mul]
        congr 1
        have htr := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (Fin m → ℝ)))
          (fun z : Fin m → ℝ ↦ (1 + ∑ k : Fin m, |z k| ^ r) *
            ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (z k) ^ 2)) x
        simpa only [Pi.sub_apply] using htr

/-- Master directional spatial differentiation lemma for `heatWeighted`. -/
lemma hasDerivAt_heatWeighted_dir {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {B : ℝ} (hB : 0 ≤ B) (hψ_bdd : ∀ w, |ψ w| ≤ B)
    {P dP : ℝ → (Fin m → ℝ) → ℝ} {s : ℝ} (hs : 0 < s) (x v : Fin m → ℝ) (t₀ : ℝ)
    (hP_meas : Measurable (P s))
    (hdP_meas : Measurable (dP s))
    (hP_deriv : ∀ (t : ℝ) (w : Fin m → ℝ),
      HasDerivAt (fun r : ℝ ↦ P s (w - (x + r • v))) (dP s (w - (x + t • v))) t)
    {A : ℝ} {r : ℕ} (hA : 0 ≤ A)
    (hP_bdd : ∀ y : Fin m → ℝ, |P s y| ≤ A * (1 + ∑ j : Fin m, |y j| ^ r))
    (hdP_bdd : ∀ y : Fin m → ℝ, |dP s y| ≤ A * (1 + ∑ j : Fin m, |y j| ^ (r + 1))) :
    HasDerivAt (fun t : ℝ ↦ heatWeighted m ψ P s (x + t • v))
      (heatWeighted m ψ (fun u y ↦ dP u y + (∑ k : Fin m, (y k / u) * v k) * P u y)
        s (x + t₀ • v)) t₀ := by
  let x₀ : Fin m → ℝ := x + t₀ • v
  let Vnorm : ℝ := ∑ k : Fin m, |v k|
  let ρ : ℝ := (1 + Vnorm)⁻¹
  have hρ_pos : 0 < ρ := by dsimp only [ρ, Vnorm]; positivity
  let F : ℝ → (Fin m → ℝ) → ℝ := fun t w ↦
    ψ w * P s (w - (x + t • v)) * heatKernel m s (w - (x + t • v))
  let F' : ℝ → (Fin m → ℝ) → ℝ := fun t w ↦
    ψ w * (dP s (w - (x + t • v)) +
      (∑ k : Fin m, (((w - (x + t • v)) k) / s) * v k) * P s (w - (x + t • v))) *
      heatKernel m s (w - (x + t • v))
  let C_poly : ℝ := A * (1 + (2 * (m + 1 : ℝ) * Vnorm) / s) * (2 ^ (r + 1) * (m + 1) : ℝ)
  let K_dom : ℝ := B * C_poly * ((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (1 / s)) ^ m
  let bound : (Fin m → ℝ) → ℝ := fun w ↦
    K_dom * ((1 + ∑ j : Fin m, |w j - x₀ j| ^ (r + 1)) *
      ∏ j : Fin m, Real.exp (-(1 / (4 * s)) * (w j - x₀ j) ^ 2))
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume :=
    .of_forall fun t ↦ by
      have hsub : Measurable (fun w : Fin m → ℝ ↦ w - (x + t • v)) :=
        measurable_id.sub measurable_const
      exact (hψ_meas.mul (hP_meas.comp hsub).aestronglyMeasurable).mul
        ((measurable_heatKernel hs).comp hsub).aestronglyMeasurable
  have hF_int : Integrable (F t₀) volume := by
    have hm := hF_meas.self_of_nhds
    have hdom : Integrable (fun w : Fin m → ℝ ↦
        B * A * ((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (1 / s)) ^ m *
          ((1 + ∑ j : Fin m, |w j - x₀ j| ^ r) *
            ∏ j : Fin m, Real.exp (-(1 / (4 * s)) * (w j - x₀ j) ^ 2))) :=
      (integrable_dom_poly (b := 1 / (4 * s)) (by positivity) r x₀).const_mul _
    refine Integrable.mono' hdom hm (.of_forall fun w ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
    have hk := heatKernel_le_dom hs (by linarith : s / 2 ≤ s) le_rfl (x := x₀) (x₀ := x₀) (w := w)
      (fun _ ↦ by simp)
    have h1 : |ψ w| * |P s (w - x₀)| ≤ B * (A * (1 + ∑ j : Fin m, |w j - x₀ j| ^ r)) :=
      mul_le_mul (hψ_bdd w) (hP_bdd (w - x₀)) (abs_nonneg _) hB
    calc |ψ w| * |P s (w - x₀)| * heatKernel m s (w - x₀)
        ≤ (B * (A * (1 + ∑ j : Fin m, |w j - x₀ j| ^ r))) *
            (((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (1 / s)) ^ m *
              ∏ j : Fin m, Real.exp (-(1 / (4 * s)) * (w j - x₀ j) ^ 2)) :=
          mul_le_mul h1 hk (heatKernel_nonneg hs _) (mul_nonneg hB (mul_nonneg hA (by positivity)))
      _ = _ := by ring
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    have hsub : Measurable (fun w : Fin m → ℝ ↦ w - x₀) := measurable_id.sub measurable_const
    have hsum_m : Measurable (fun w : Fin m → ℝ ↦ ∑ k : Fin m, (((w - x₀) k) / s) * v k) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        (((measurable_pi_apply k).comp hsub).div_const s).mul measurable_const
    exact (hψ_meas.mul (((hdP_meas.comp hsub).add
      (hsum_m.mul (hP_meas.comp hsub))).aestronglyMeasurable)).mul
      ((measurable_heatKernel hs).comp hsub).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_dom_poly (b := 1 / (4 * s)) (by positivity) (r + 1) x₀).const_mul K_dom
  have hball_mem : Metric.ball t₀ ρ ∈ 𝓝 t₀ := Metric.ball_mem_nhds _ hρ_pos
  have h_bound : ∀ᵐ w ∂volume, ∀ t ∈ Metric.ball t₀ ρ, ‖F' t w‖ ≤ bound w :=
    .of_forall fun w t ht ↦ by
      have ht_le : |t - t₀| ≤ ρ := by
        rw [Metric.mem_ball, Real.dist_eq] at ht; exact ht.le
      have hx_close : ∀ j : Fin m, |(x + t • v) j - x₀ j| ≤ 1 := fun j ↦ by
        have hdiff : (x + t • v) j - x₀ j = (t - t₀) * v j := by
          simp only [x₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hdiff, abs_mul]
        have hvj : |v j| ≤ 1 + Vnorm := by
          have := Finset.single_le_sum (f := fun k : Fin m ↦ |v k|)
            (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)
          linarith
        calc |t - t₀| * |v j| ≤ ρ * (1 + Vnorm) :=
              mul_le_mul ht_le hvj (abs_nonneg _) hρ_pos.le
          _ = 1 := inv_mul_cancel₀ (by dsimp only [Vnorm]; positivity)
      let y : Fin m → ℝ := w - (x + t • v)
      have hmid : |dP s y + (∑ k : Fin m, (y k / s) * v k) * P s y| ≤
          A * (1 + (2 * (m + 1 : ℝ) * Vnorm) / s) * (1 + ∑ j : Fin m, |y j| ^ (r + 1)) := by
        have h1 : |dP s y + (∑ k : Fin m, (y k / s) * v k) * P s y| ≤
            |dP s y| + (∑ k : Fin m, (|y k| / s) * |v k|) * |P s y| := by
          calc |dP s y + (∑ k : Fin m, (y k / s) * v k) * P s y|
              ≤ |dP s y| + |(∑ k : Fin m, (y k / s) * v k) * P s y| := abs_add_le _ _
            _ = |dP s y| + |∑ k : Fin m, (y k / s) * v k| * |P s y| := by rw [abs_mul]
            _ ≤ |dP s y| + (∑ k : Fin m, |(y k / s) * v k|) * |P s y| :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
                  (abs_nonneg _))
            _ = |dP s y| + (∑ k : Fin m, (|y k| / s) * |v k|) * |P s y| := by
                congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [abs_mul, abs_div, abs_of_pos hs]
        have h2 : (∑ k : Fin m, (|y k| / s) * |v k|) * (1 + ∑ j : Fin m, |y j| ^ r) ≤
            ((2 * (m + 1 : ℝ) * Vnorm) / s) * (1 + ∑ j : Fin m, |y j| ^ (r + 1)) := by
          rw [Finset.sum_mul]
          calc ∑ k : Fin m, (|y k| / s) * |v k| * (1 + ∑ j : Fin m, |y j| ^ r)
              = ∑ k : Fin m, (|v k| / s) * (|y k| * (1 + ∑ j : Fin m, |y j| ^ r)) := by
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ ≤ ∑ k : Fin m, (|v k| / s) *
                  (2 * (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ (r + 1))) :=
                Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                  (poly_bump_le y r k).2 (by positivity)
            _ = ((2 * (m + 1 : ℝ) * Vnorm) / s) * (1 + ∑ j : Fin m, |y j| ^ (r + 1)) := by
                rw [← Finset.sum_mul, ← Finset.sum_div]; dsimp only [Vnorm]; ring
        have h3 : (∑ k : Fin m, (|y k| / s) * |v k|) * |P s y| ≤
            A * ((2 * (m + 1 : ℝ) * Vnorm) / s) * (1 + ∑ j : Fin m, |y j| ^ (r + 1)) := by
          have hP' := mul_le_mul_of_nonneg_left (hP_bdd y)
            (Finset.sum_nonneg fun k _ ↦ by positivity : 0 ≤ ∑ k : Fin m, (|y k| / s) * |v k|)
          calc (∑ k : Fin m, (|y k| / s) * |v k|) * |P s y|
              ≤ (∑ k : Fin m, (|y k| / s) * |v k|) * (A * (1 + ∑ j : Fin m, |y j| ^ r)) := hP'
            _ = A * ((∑ k : Fin m, (|y k| / s) * |v k|) * (1 + ∑ j : Fin m, |y j| ^ r)) := by ring
            _ ≤ A * (((2 * (m + 1 : ℝ) * Vnorm) / s) * (1 + ∑ j : Fin m, |y j| ^ (r + 1))) :=
                mul_le_mul_of_nonneg_left h2 hA
            _ = _ := by ring
        have hdP' := hdP_bdd y
        linarith
      have hdom_y := sum_abs_pow_le_dom (w := w) hx_close (r + 1)
      have hk := heatKernel_le_dom hs (by linarith : s / 2 ≤ s) le_rfl (w := w) hx_close
      dsimp only [F', bound, K_dom, C_poly]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
      have hfac_nn : 0 ≤ A * (1 + 2 * (↑m + 1) * Vnorm / s) := by
        have hV : 0 ≤ Vnorm := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        positivity
      have hmid2 : |dP s y + (∑ k : Fin m, (y k / s) * v k) * P s y| ≤
          A * (1 + 2 * (↑m + 1) * Vnorm / s) * (2 ^ (r + 1) * (↑m + 1)) *
            (1 + ∑ j : Fin m, |w j - x₀ j| ^ (r + 1)) := by
        calc |dP s y + (∑ k : Fin m, (y k / s) * v k) * P s y|
            ≤ A * (1 + 2 * (↑m + 1) * Vnorm / s) * (1 + ∑ j : Fin m, |y j| ^ (r + 1)) := hmid
          _ ≤ A * (1 + 2 * (↑m + 1) * Vnorm / s) *
                ((2 ^ (r + 1) * (↑m + 1)) * (1 + ∑ j : Fin m, |w j - x₀ j| ^ (r + 1))) :=
              mul_le_mul_of_nonneg_left hdom_y hfac_nn
          _ = _ := by ring
      have h1 : |ψ w| * |dP s y + (∑ k : Fin m, (y k / s) * v k) * P s y| ≤
          B * (A * (1 + 2 * (↑m + 1) * Vnorm / s) * (2 ^ (r + 1) * (↑m + 1)) *
            (1 + ∑ j : Fin m, |w j - x₀ j| ^ (r + 1))) :=
        mul_le_mul (hψ_bdd w) hmid2 (abs_nonneg _) hB
      calc |ψ w| * |dP s y + (∑ k : Fin m, (y k / s) * v k) * P s y| * heatKernel m s y
          ≤ (B * (A * (1 + 2 * (↑m + 1) * Vnorm / s) * (2 ^ (r + 1) * (↑m + 1)) *
              (1 + ∑ j : Fin m, |w j - x₀ j| ^ (r + 1)))) *
              (((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (1 / s)) ^ m *
                ∏ j : Fin m, Real.exp (-(1 / (4 * s)) * (w j - x₀ j) ^ 2)) :=
            mul_le_mul h1 hk (heatKernel_nonneg hs _) (mul_nonneg hB (mul_nonneg
              (mul_nonneg hfac_nn (by positivity)) (by positivity)))
        _ = _ := by ring
  have h_deriv : ∀ᵐ w ∂volume, ∀ t ∈ Metric.ball t₀ ρ,
      HasDerivAt (fun r ↦ F r w) (F' t w) t :=
    .of_forall fun w t _ ↦ by
      dsimp only [F, F']
      have hP_d := (hP_deriv t w).const_mul (ψ w)
      have hK_d := hasDerivAt_heatKernel_dir hs w x v t
      convert hP_d.mul hK_d using 1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_mem hF_meas hF_int
    hF'_meas h_bound hbound_int h_deriv).2
  exact hres

/-- Master variance-time differentiation lemma for `heatWeighted`. -/
lemma hasDerivAt_heatWeighted_time {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {B : ℝ} (hB : 0 ≤ B) (hψ_bdd : ∀ w, |ψ w| ≤ B)
    {P dP : ℝ → (Fin m → ℝ) → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (x : Fin m → ℝ)
    (hP_meas : ∀ t > 0, Measurable (P t))
    (hdP_meas : Measurable (dP s₀))
    (hP_deriv : ∀ (t : ℝ), 0 < t → ∀ (y : Fin m → ℝ),
      HasDerivAt (fun u : ℝ ↦ P u y) (dP t y) t)
    {A : ℝ} {r : ℕ} (hA : 0 ≤ A)
    (hP_bdd : ∀ t ∈ Icc (s₀ / 2) (2 * s₀), ∀ y : Fin m → ℝ,
      |P t y| ≤ A * (1 + ∑ j : Fin m, |y j| ^ r))
    (hdP_bdd : ∀ t ∈ Icc (s₀ / 2) (2 * s₀), ∀ y : Fin m → ℝ,
      |dP t y| ≤ A * (1 + ∑ j : Fin m, |y j| ^ (r + 2))) :
    HasDerivAt (fun t : ℝ ↦ heatWeighted m ψ P t x)
      (heatWeighted m ψ
        (fun u y ↦ dP u y + ((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / u ^ 2 - 1 / u)) * P u y)
        s₀ x) s₀ := by
  let ρ : ℝ := s₀ / 2
  have hρ_pos : 0 < ρ := half_pos hs₀
  let F : ℝ → (Fin m → ℝ) → ℝ := fun t w ↦ ψ w * P t (w - x) * heatKernel m t (w - x)
  let F' : ℝ → (Fin m → ℝ) → ℝ := fun t w ↦
    ψ w * (dP t (w - x) +
      ((1 / 2 : ℝ) * ∑ k : Fin m, (((w - x) k) ^ 2 / t ^ 2 - 1 / t)) * P t (w - x)) *
      heatKernel m t (w - x)
  let C_t : ℝ := A * (1 + (2 * (m + 1 : ℝ) ^ 2) / (s₀ / 2) ^ 2 +
      (m : ℝ) * (m + 1 : ℝ) ^ 2 / (s₀ / 2))
  let K_dom : ℝ := B * C_t * ((Real.sqrt (Real.pi * s₀))⁻¹ * Real.exp (1 / s₀)) ^ m
  let bound : (Fin m → ℝ) → ℝ := fun w ↦
    K_dom * ((1 + ∑ j : Fin m, |w j - x j| ^ (r + 2)) *
      ∏ j : Fin m, Real.exp (-(1 / (8 * s₀)) * (w j - x j) ^ 2))
  have hball_mem : Metric.ball s₀ ρ ∈ 𝓝 s₀ := Metric.ball_mem_nhds _ hρ_pos
  have hball_sub : ∀ t ∈ Metric.ball s₀ ρ, t ∈ Icc (s₀ / 2) (2 * s₀) := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by dsimp only [ρ] at ht; linarith, by dsimp only [ρ] at ht; linarith⟩
  have hF_meas : ∀ᶠ t in 𝓝 s₀, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hball_mem] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hs₀) (hball_sub t ht).1
    have hsub : Measurable (fun w : Fin m → ℝ ↦ w - x) := measurable_id.sub measurable_const
    exact (hψ_meas.mul ((hP_meas t ht_pos).comp hsub).aestronglyMeasurable).mul
      ((measurable_heatKernel ht_pos).comp hsub).aestronglyMeasurable
  have hF_int : Integrable (F s₀) volume := by
    have hm := hF_meas.self_of_nhds
    have hdom : Integrable (fun w : Fin m → ℝ ↦
        B * A * ((Real.sqrt (Real.pi * s₀))⁻¹ * Real.exp (1 / s₀)) ^ m *
          ((1 + ∑ j : Fin m, |w j - x j| ^ r) *
            ∏ j : Fin m, Real.exp (-(1 / (4 * s₀)) * (w j - x j) ^ 2))) :=
      (integrable_dom_poly (b := 1 / (4 * s₀)) (by positivity) r x).const_mul _
    refine Integrable.mono' hdom hm (.of_forall fun w ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg hs₀ _)]
    have hk := heatKernel_le_dom hs₀ (by linarith : s₀ / 2 ≤ s₀) le_rfl (x := x) (x₀ := x) (w := w)
      (fun _ ↦ by simp)
    have h1 : |ψ w| * |P s₀ (w - x)| ≤ B * (A * (1 + ∑ j : Fin m, |w j - x j| ^ r)) :=
      mul_le_mul (hψ_bdd w) (hP_bdd s₀ ⟨by linarith, by linarith⟩ (w - x)) (abs_nonneg _) hB
    calc |ψ w| * |P s₀ (w - x)| * heatKernel m s₀ (w - x)
        ≤ (B * (A * (1 + ∑ j : Fin m, |w j - x j| ^ r))) *
            (((Real.sqrt (Real.pi * s₀))⁻¹ * Real.exp (1 / s₀)) ^ m *
              ∏ j : Fin m, Real.exp (-(1 / (4 * s₀)) * (w j - x j) ^ 2)) :=
          mul_le_mul h1 hk (heatKernel_nonneg hs₀ _) (mul_nonneg hB (mul_nonneg hA (by positivity)))
      _ = _ := by ring
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume := by
    have hsub : Measurable (fun w : Fin m → ℝ ↦ w - x) := measurable_id.sub measurable_const
    have hsum_m : Measurable (fun w : Fin m → ℝ ↦
        (1 / 2 : ℝ) * ∑ k : Fin m, (((w - x) k) ^ 2 / s₀ ^ 2 - 1 / s₀)) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        ((((measurable_pi_apply k).comp hsub).pow_const 2).div_const _).sub measurable_const)
    exact (hψ_meas.mul (((hdP_meas.comp hsub).add
      (hsum_m.mul ((hP_meas s₀ hs₀).comp hsub))).aestronglyMeasurable)).mul
      ((measurable_heatKernel hs₀).comp hsub).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_dom_poly (b := 1 / (8 * s₀)) (by positivity) (r + 2) x).const_mul K_dom
  have h_bound : ∀ᵐ w ∂volume, ∀ t ∈ Metric.ball s₀ ρ, ‖F' t w‖ ≤ bound w :=
    .of_forall fun w t ht ↦ by
      have ht_mem := hball_sub t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hs₀) ht_mem.1
      let y : Fin m → ℝ := w - x
      have hsum_abs : |(1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)| ≤
          (1 / (s₀ / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) / (s₀ / 2) := by
        have h1 : |∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)| ≤
            ∑ k : Fin m, (|y k| ^ 2 / t ^ 2 + 1 / t) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          calc |(y k) ^ 2 / t ^ 2 - 1 / t|
              ≤ |(y k) ^ 2 / t ^ 2| + |1 / t| := abs_sub _ _
            _ = |y k| ^ 2 / t ^ 2 + 1 / t := by
                rw [abs_div, abs_div, abs_pow, abs_pow, abs_one, abs_of_pos ht_pos]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at h1
        have h2 : (∑ k : Fin m, |y k| ^ 2) / t ^ 2 ≤ (∑ k : Fin m, |y k| ^ 2) / (s₀ / 2) ^ 2 :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ (by positivity) ht_mem.1 2)
        have h3 : (m : ℝ) * (1 / t) ≤ (m : ℝ) / (s₀ / 2) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) ht_mem.1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hnn : 0 ≤ (1 / (s₀ / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) / (s₀ / 2) := by
          positivity
        have hdiv_eq : (∑ k : Fin m, |y k| ^ 2) / (s₀ / 2) ^ 2 =
            (1 / (s₀ / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) := by ring
        linarith
      have hbump2 : 1 + ∑ j : Fin m, |y j| ^ r ≤
          (m + 1 : ℝ) ^ 2 * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
        have hb : 1 + ∑ j : Fin m, |y j| ^ r ≤
            (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ (r + 1)) := by
          have hpow (u : ℝ) : |u| ^ r ≤ |u| ^ (r + 1) + 1 := by
            rcases le_total |u| 1 with hle | hle
            · linarith [pow_le_one₀ (abs_nonneg u) hle (n := r), pow_nonneg (abs_nonneg u) (r + 1)]
            · have : |u| ^ r ≤ |u| ^ (r + 1) := by
                rw [pow_succ]; nlinarith [pow_nonneg (abs_nonneg u) r]
              linarith
          have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpow (y j)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hs
          have hnn : 0 ≤ ∑ j : Fin m, |y j| ^ (r + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
          have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        have hc : 1 + ∑ j : Fin m, |y j| ^ (r + 1) ≤
            (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
          have hpow (u : ℝ) : |u| ^ (r + 1) ≤ |u| ^ (r + 2) + 1 := by
            rcases le_total |u| 1 with hle | hle
            · linarith [pow_le_one₀ (abs_nonneg u) hle (n := r + 1),
                pow_nonneg (abs_nonneg u) (r + 2)]
            · have : |u| ^ (r + 1) ≤ |u| ^ (r + 2) := by
                rw [pow_succ |u| (r + 1)]; nlinarith [pow_nonneg (abs_nonneg u) (r + 1)]
              linarith
          have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpow (y j)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hs
          have hnn : 0 ≤ ∑ j : Fin m, |y j| ^ (r + 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
          have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        have hmnn : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
        nlinarith
      have hmid : |dP t y + ((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)) * P t y| ≤
          C_t * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
        have hstep1 : |dP t y + ((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)) * P t y| ≤
            |dP t y| + |(1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)| * |P t y| := by
          calc _ ≤ |dP t y| + |((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)) * P t y| :=
                abs_add_le _ _
            _ = _ := by rw [abs_mul]
        have hprod1 : |(1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)| * |P t y| ≤
            ((1 / (s₀ / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) / (s₀ / 2)) *
              (A * (1 + ∑ j : Fin m, |y j| ^ r)) :=
          mul_le_mul hsum_abs (hP_bdd t ht_mem y) (abs_nonneg _) (by positivity)
        have hsq := poly_bump_sq_le y r
        have hterm1 : (1 / (s₀ / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) *
            (1 + ∑ j : Fin m, |y j| ^ r) ≤
            (2 * (m + 1 : ℝ) ^ 2 / (s₀ / 2) ^ 2) * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (s₀ / 2) ^ 2)
          calc (1 / (s₀ / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) * (1 + ∑ j : Fin m, |y j| ^ r)
              = (1 / (s₀ / 2) ^ 2) * ((1 + ∑ j : Fin m, |y j| ^ r) *
                  (∑ k : Fin m, |y k| ^ 2)) := by ring
            _ ≤ (1 / (s₀ / 2) ^ 2) *
                  (2 * (m + 1 : ℝ) ^ 2 * (1 + ∑ j : Fin m, |y j| ^ (r + 2))) := hmul
            _ = _ := by ring
        have hterm2 : ((m : ℝ) / (s₀ / 2)) * (1 + ∑ j : Fin m, |y j| ^ r) ≤
            ((m : ℝ) * (m + 1 : ℝ) ^ 2 / (s₀ / 2)) * (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
          have hmul := mul_le_mul_of_nonneg_left hbump2 (by positivity : 0 ≤ (m : ℝ) / (s₀ / 2))
          calc ((m : ℝ) / (s₀ / 2)) * (1 + ∑ j : Fin m, |y j| ^ r)
              ≤ ((m : ℝ) / (s₀ / 2)) * ((m + 1 : ℝ) ^ 2 * (1 + ∑ j : Fin m, |y j| ^ (r + 2))) :=
                hmul
            _ = _ := by ring
        have hdP' := hdP_bdd t ht_mem y
        dsimp only [C_t]
        have hcomb : ((1 / (s₀ / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) / (s₀ / 2)) *
            (A * (1 + ∑ j : Fin m, |y j| ^ r)) ≤
            A * (2 * (m + 1 : ℝ) ^ 2 / (s₀ / 2) ^ 2 + (m : ℝ) * (m + 1 : ℝ) ^ 2 / (s₀ / 2)) *
              (1 + ∑ j : Fin m, |y j| ^ (r + 2)) := by
          have hA' := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hA
          linarith
        linarith
      have hk := heatKernel_le_dom hs₀ ht_mem.1 ht_mem.2 (x := x) (x₀ := x) (w := w)
        (fun _ ↦ by simp)
      dsimp only [F', bound, K_dom]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg ht_pos _)]
      have hCt_nn : 0 ≤ C_t := by dsimp only [C_t]; positivity
      have h1 : |ψ w| *
            |dP t y + ((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)) * P t y| ≤
          B * (C_t * (1 + ∑ j : Fin m, |y j| ^ (r + 2))) :=
        mul_le_mul (hψ_bdd w) hmid (abs_nonneg _) hB
      have h8 : (1 : ℝ) / (4 * (2 * s₀)) = 1 / (8 * s₀) := by ring
      rw [h8] at hk
      calc |ψ w| * |dP t y + ((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)) * P t y| *
              heatKernel m t y
          ≤ (B * (C_t * (1 + ∑ j : Fin m, |y j| ^ (r + 2)))) *
              (((Real.sqrt (Real.pi * s₀))⁻¹ * Real.exp (1 / s₀)) ^ m *
                ∏ j : Fin m, Real.exp (-(1 / (8 * s₀)) * (w j - x j) ^ 2)) :=
            mul_le_mul h1 hk (heatKernel_nonneg ht_pos _)
              (mul_nonneg hB (mul_nonneg hCt_nn (by positivity)))
        _ = _ := by simp only [y, Pi.sub_apply]; ring
  have h_deriv : ∀ᵐ w ∂volume, ∀ t ∈ Metric.ball s₀ ρ,
      HasDerivAt (fun u ↦ F u w) (F' t w) t :=
    .of_forall fun w t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hs₀) (hball_sub t ht).1
      dsimp only [F, F']
      have hP_d := (hP_deriv t ht_pos (w - x)).const_mul (ψ w)
      have hK_d := hasDerivAt_heatKernel_s ht_pos (w - x)
      convert hP_d.mul hK_d using 1
      ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_mem hF_meas hF_int
    hF'_meas h_bound hbound_int h_deriv).2
  exact hres

private lemma abs_mul_le_sum_sq' {m : ℕ} (y : Fin m → ℝ) (i j : Fin m) :
    |y i * y j| ≤ ∑ k : Fin m, |y k| ^ 2 := by
  rw [abs_mul]
  have hi := Finset.single_le_sum (f := fun k : Fin m ↦ |y k| ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun k : Fin m ↦ |y k| ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have ham : |y i| * |y j| ≤ (|y i| ^ 2 + |y j| ^ 2) / 2 := by
    nlinarith [sq_nonneg (|y i| - |y j|)]
  linarith

private lemma abs_pow_le_higher' {u : ℝ} {p q : ℕ} (hpq : p ≤ q) :
    |u| ^ p ≤ |u| ^ q + 1 := by
  rcases le_total |u| 1 with hle | hle
  · linarith [pow_le_one₀ (abs_nonneg u) hle (n := p), pow_nonneg (abs_nonneg u) q]
  · linarith [pow_le_pow_right₀ hle hpq]

private lemma abs_mul3_le_sum_cube' {m : ℕ} (y : Fin m → ℝ) (i j k : Fin m) :
    |y i| * |y j| * |y k| ≤ ∑ l : Fin m, |y l| ^ 3 := by
  have hi := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 3)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 3)
    (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have hk := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 3)
    (fun _ _ ↦ by positivity) (Finset.mem_univ k)
  set M := max (max |y i| |y j|) |y k|
  have hMi : |y i| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMj : |y j| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hMk : |y k| ≤ M := le_max_right _ _
  have hMnn : 0 ≤ M := (abs_nonneg _).trans hMi
  have hprod : |y i| * |y j| * |y k| ≤ M ^ 3 := by
    have h1 : |y i| * |y j| ≤ M * M := mul_le_mul hMi hMj (abs_nonneg _) hMnn
    have h2 : |y i| * |y j| * |y k| ≤ (M * M) * M :=
      mul_le_mul h1 hMk (abs_nonneg _) (mul_nonneg hMnn hMnn)
    linarith [show (M * M) * M = M ^ 3 by ring]
  have hM3 : M ^ 3 ≤ ∑ l : Fin m, |y l| ^ 3 := by
    dsimp only [M]
    rcases le_total (max |y i| |y j|) |y k| with h1 | h1
    · rw [max_eq_right h1]; exact hk
    · rw [max_eq_left h1]
      rcases le_total |y i| |y j| with h2 | h2
      · rw [max_eq_right h2]; exact hj
      · rw [max_eq_left h2]; exact hi
  exact hprod.trans hM3

/-- Uniform directional derivative bound on the second-order weighted heat integral. -/
theorem hasDerivAt_heatHess_dir_bound {m : ℕ} {δ S B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ_abs : ∀ w, |ψ w| ≤ B)
    {s : ℝ} (hs : s ∈ Icc δ S) (x v : Fin m → ℝ) (t₀ : ℝ) (i j : Fin m) :
    ∃ h' : ℝ, HasDerivAt
        (fun t : ℝ ↦ heatWeighted m ψ
          (fun u y ↦ y i * y j / u ^ 2 - if i = j then 1 / u else 0) s (x + t • v)) h' t₀ ∧
      |h'| ≤ B * (3 * (1 / δ ^ 3 + 1 / δ ^ 2)) *
        ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
        (∫ z : Fin m → ℝ, (1 + ∑ l : Fin m, |z l| ^ 3) *
          ∏ l : Fin m, Real.exp (-(1 / (4 * S)) * (z l) ^ 2)) *
        (∑ k : Fin m, |v k|) := by
  have hs_pos : 0 < s := lt_of_lt_of_le hδ hs.1
  let V : ℝ := ∑ k : Fin m, |v k|
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hPm : Measurable (fun y : Fin m → ℝ ↦ y i * y j / s ^ 2 - if i = j then 1 / s else 0) := by
    fun_prop
  have hdPm : Measurable (fun y : Fin m → ℝ ↦ (-(v i * y j) - y i * v j) / s ^ 2) := by fun_prop
  let A_loc : ℝ := max (max (1 / s ^ 2) (1 / s)) (2 * V / s ^ 2)
  have hA_loc : 0 ≤ A_loc := by dsimp only [A_loc]; positivity
  have hd := hasDerivAt_heatWeighted_dir hψ_meas hB hψ_abs hs_pos x v t₀
    (P := fun u y ↦ y i * y j / u ^ 2 - if i = j then 1 / u else 0)
    (dP := fun u y ↦ (-(v i * y j) - y i * v j) / u ^ 2) hPm hdPm
    (fun t w ↦ by
      have hi : HasDerivAt (fun r : ℝ ↦ w i - (x i + r * v i)) (-v i) t := by
        have hm : HasDerivAt (fun r : ℝ ↦ r * v i) (v i) t := by
          simpa using (hasDerivAt_id t).mul_const (v i)
        convert (hasDerivAt_const t (w i)).sub ((hasDerivAt_const t (x i)).add hm) using 1; ring
      have hj : HasDerivAt (fun r : ℝ ↦ w j - (x j + r * v j)) (-v j) t := by
        have hm : HasDerivAt (fun r : ℝ ↦ r * v j) (v j) t := by
          simpa using (hasDerivAt_id t).mul_const (v j)
        convert (hasDerivAt_const t (w j)).sub ((hasDerivAt_const t (x j)).add hm) using 1; ring
      have hmul := ((hi.mul hj).div_const (s ^ 2)).sub_const (if i = j then 1 / s else 0)
      convert hmul using 1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (A := A_loc) (r := 2) hA_loc
    (fun y ↦ by
      have habs := abs_mul_le_sum_sq' y i j
      have h1 : |y i * y j / s ^ 2 - if i = j then 1 / s else 0| ≤
          |y i * y j| / s ^ 2 + 1 / s := by
        calc _ ≤ |y i * y j / s ^ 2| + |if i = j then 1 / s else 0| := abs_sub _ _
          _ ≤ |y i * y j| / s ^ 2 + 1 / s := by
              rw [abs_div, abs_pow, abs_of_pos hs_pos]
              refine add_le_add le_rfl ?_
              split_ifs <;> simp [abs_of_pos hs_pos, hs_pos.le]
      have h2 : |y i * y j| / s ^ 2 ≤ A_loc * ∑ k : Fin m, |y k| ^ 2 := by
        rw [div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) habs (abs_nonneg _) hA_loc
      have h3 : 1 / s ≤ A_loc * 1 := by
        rw [mul_one]; exact (le_max_right _ _).trans (le_max_left _ _)
      linarith)
    (fun y ↦ by
      have hvi : |v i| ≤ V := Finset.single_le_sum (f := fun k : Fin m ↦ |v k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have hvj : |v j| ≤ V := Finset.single_le_sum (f := fun k : Fin m ↦ |v k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hy_le (l : Fin m) : |y l| ≤ 1 + ∑ r : Fin m, |y r| ^ 3 := by
        have h := Finset.single_le_sum (f := fun r : Fin m ↦ |y r| ^ 3)
          (fun _ _ ↦ by positivity) (Finset.mem_univ l)
        linarith [show |y l| ≤ |y l| ^ 3 + 1 by
          simpa using abs_pow_le_higher' (u := y l) (p := 1) (q := 3) (by omega)]
      rw [abs_div, abs_pow, abs_of_pos hs_pos]
      have hnum : |-(v i * y j) - y i * v j| ≤
          2 * V * (1 + ∑ l : Fin m, |y l| ^ 3) := by
        calc |-(v i * y j) - y i * v j| ≤ |-(v i * y j)| + |y i * v j| := abs_sub _ _
          _ = |v i| * |y j| + |y i| * |v j| := by rw [abs_neg, abs_mul, abs_mul]
          _ ≤ V * (1 + ∑ l : Fin m, |y l| ^ 3) + (1 + ∑ l : Fin m, |y l| ^ 3) * V :=
              add_le_add (mul_le_mul hvi (hy_le j) (abs_nonneg _) hV_nn)
                (mul_le_mul (hy_le i) hvj (abs_nonneg _) (by positivity))
          _ = 2 * V * (1 + ∑ l : Fin m, |y l| ^ 3) := by ring
      calc |-(v i * y j) - y i * v j| / s ^ 2
          ≤ (2 * V * (1 + ∑ l : Fin m, |y l| ^ 3)) / s ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 * V / s ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) := by ring
        _ ≤ A_loc * (1 + ∑ l : Fin m, |y l| ^ 3) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨_, hd, ?_⟩
  have hbd := abs_heatWeighted_le hB hψ_abs
    (P := fun u y ↦ (-(v i * y j) - y i * v j) / u ^ 2 +
      (∑ k : Fin m, y k / u * v k) * (y i * y j / u ^ 2 - if i = j then 1 / u else 0))
    (A := 3 * (1 / δ ^ 3 + 1 / δ ^ 2) * V) (r := 3)
    (by positivity) hδ (fun u hu y ↦ ?_) hs (x + t₀ • v)
  · calc _ ≤ _ := hbd
      _ = _ := by ring
  have hu_pos : 0 < u := lt_of_lt_of_le hδ hu.1
  have hvi : |v i| ≤ V := Finset.single_le_sum (f := fun k : Fin m ↦ |v k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hvj : |v j| ≤ V := Finset.single_le_sum (f := fun k : Fin m ↦ |v k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hy_le (l : Fin m) : |y l| ≤ 1 + ∑ r : Fin m, |y r| ^ 3 := by
    have h := Finset.single_le_sum (f := fun r : Fin m ↦ |y r| ^ 3)
      (fun _ _ ↦ by positivity) (Finset.mem_univ l)
    linarith [show |y l| ≤ |y l| ^ 3 + 1 by
      simpa using abs_pow_le_higher' (u := y l) (p := 1) (q := 3) (by omega)]
  have h1 : |(-(v i * y j) - y i * v j) / u ^ 2| ≤
      2 * (1 / δ ^ 2) * V * (1 + ∑ l : Fin m, |y l| ^ 3) := by
    rw [abs_div, abs_pow, abs_of_pos hu_pos]
    have hnum : |-(v i * y j) - y i * v j| ≤ 2 * V * (1 + ∑ l : Fin m, |y l| ^ 3) := by
      calc |-(v i * y j) - y i * v j| ≤ |-(v i * y j)| + |y i * v j| := abs_sub _ _
        _ = |v i| * |y j| + |y i| * |v j| := by rw [abs_neg, abs_mul, abs_mul]
        _ ≤ V * (1 + ∑ l : Fin m, |y l| ^ 3) + (1 + ∑ l : Fin m, |y l| ^ 3) * V :=
            add_le_add (mul_le_mul hvi (hy_le j) (abs_nonneg _) hV_nn)
              (mul_le_mul (hy_le i) hvj (abs_nonneg _) (by positivity))
        _ = 2 * V * (1 + ∑ l : Fin m, |y l| ^ 3) := by ring
    calc |-(v i * y j) - y i * v j| / u ^ 2
        ≤ (2 * V * (1 + ∑ l : Fin m, |y l| ^ 3)) / δ ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ hδ.le hu.1 2)
      _ = 2 * (1 / δ ^ 2) * V * (1 + ∑ l : Fin m, |y l| ^ 3) := by ring
  have h2 : |(∑ k : Fin m, (y k / u) * v k) *
        (y i * y j / u ^ 2 - if i = j then 1 / u else 0)| ≤
      (1 / δ ^ 3 + 1 / δ ^ 2) * V * (1 + ∑ l : Fin m, |y l| ^ 3) := by
    rw [abs_mul]
    have hsplit : |(∑ k : Fin m, (y k / u) * v k)| *
          |y i * y j / u ^ 2 - if i = j then 1 / u else 0| ≤
        ∑ k : Fin m, ((|y k| / u * |v k|) * (|y i| * |y j| / u ^ 2 + 1 / u)) := by
      have ha : |∑ k : Fin m, (y k / u) * v k| ≤ ∑ k : Fin m, (|y k| / u * |v k|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_div, abs_of_pos hu_pos]
      have hb : |y i * y j / u ^ 2 - if i = j then 1 / u else 0| ≤
          |y i| * |y j| / u ^ 2 + 1 / u := by
        calc _ ≤ |y i * y j / u ^ 2| + |if i = j then 1 / u else 0| := abs_sub _ _
          _ ≤ |y i| * |y j| / u ^ 2 + 1 / u := by
              rw [abs_div, abs_mul, abs_pow, abs_of_pos hu_pos]
              refine add_le_add le_rfl ?_
              split_ifs <;> simp [abs_of_pos hu_pos, hu_pos.le]
      calc _ ≤ (∑ k : Fin m, (|y k| / u * |v k|)) * (|y i| * |y j| / u ^ 2 + 1 / u) :=
            mul_le_mul ha hb (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ = _ := Finset.sum_mul _ _ _
    have hterm (k : Fin m) : (|y k| / u * |v k|) * (|y i| * |y j| / u ^ 2 + 1 / u) ≤
        |v k| * ((1 / δ ^ 3 + 1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3)) := by
      have hc := abs_mul3_le_sum_cube' y i j k
      have ht1 : |y i| * |y j| * |y k| / u ^ 3 ≤ (1 / δ ^ 3) * (1 + ∑ l : Fin m, |y l| ^ 3) := by
        calc _ ≤ |y i| * |y j| * |y k| / δ ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ hδ.le hu.1 3)
          _ = (1 / δ ^ 3) * (|y i| * |y j| * |y k|) := by ring
          _ ≤ (1 / δ ^ 3) * (1 + ∑ l : Fin m, |y l| ^ 3) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have ht2 : |y k| / u ^ 2 ≤ (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) := by
        calc _ ≤ |y k| / δ ^ 2 :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                (pow_le_pow_left₀ hδ.le hu.1 2)
          _ = (1 / δ ^ 2) * |y k| := by ring
          _ ≤ (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) :=
              mul_le_mul_of_nonneg_left (hy_le k) (by positivity)
      calc (|y k| / u * |v k|) * (|y i| * |y j| / u ^ 2 + 1 / u)
          = |v k| * (|y i| * |y j| * |y k| / u ^ 3 + |y k| / u ^ 2) := by ring
        _ ≤ |v k| * ((1 / δ ^ 3 + 1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    calc _ ≤ ∑ k : Fin m, |v k| * ((1 / δ ^ 3 + 1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3)) :=
          hsplit.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = V * ((1 / δ ^ 3 + 1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3)) :=
          (Finset.sum_mul _ _ _).symm
      _ = _ := by ring
  have htot := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hnn : 0 ≤ V * (1 + ∑ l : Fin m, |y l| ^ 3) := by positivity
  have hδ3 : 0 ≤ 1 / δ ^ 3 := by positivity
  nlinarith

end PaperLib
