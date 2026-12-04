module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinDefect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quenched Variance and Talagrand Convexity–Poincaré Fluctuation Bounds

Develops two general analytical tools for linearly perturbed finite Gibbs systems and specializes
them to the generalized extended mixed $p$-spin perturbation fields:

1. **General perturbed Gibbs calculus and Panchenko's quenched variance bound**
   (`quenchedGibbsVar_integral_le`, `quenchedGibbsVar_sqrt_integral_le`, and product-measure lifts
   `quenchedGibbsVar_pi_integral_le`, `quenchedGibbsVar_pi_sqrt_integral_le`): for an arbitrary
   base Hamiltonian `H₀`, perturbation field `G`, and perturbation scale `s > 0` on `[a, b]`,
   an expectation-increment bound `E[⟨G⟩_b] - E[⟨G⟩_a] ≤ s * D` yields
   `∫ t, E[Var_t(G)] ∂μ_{[a,b]} ≤ D / (b - a)` and
   `∫ t, E[√(Var_t(G))] ∂μ_{[a,b]} ≤ √(D / (b - a))`.
2. **General Talagrand convexity–Poincaré $L^1$ fluctuation bound**
   (`talagrandConvexityPoincare_integral_abs_sub_le`,
   `talagrandConvexityPoincare_pi_integral_abs_sub_le`): for general step size `δ > 0`, scale
   `s ≥ 0`, variance bound `V ≥ 0`, and mean bound `K ≥ 0`, controls
   `s * ∫ t, E[|M_t - E[M_t]|] ∂μ_{[a,b]} ≤ 4 √V / δ + 4 δ s K / (b - a)`.
3. **Extended mixed $p$-spin specializations** (`hasDerivAt_pspinExtTermMean_update`,
   `monotone_pspinExtTermMean_update`, `integral_integral_pspinExtTermVar_le`,
   `integral_integral_sqrt_pspinExtTermVar_le`, `integral_integral_abs_pspinExtTermMean_sub_le`).

## Main definitions

* `PaperLib.ProbabilityTheory.uniformIccMeasure`: normalized Lebesgue probability measure on
  `[a, b]`.
* `PaperLib.ProbabilityTheory.perturbedGibbsPartition`,
  `PaperLib.ProbabilityTheory.perturbedGibbsWeight`,
  `PaperLib.ProbabilityTheory.perturbedGibbsMean`,
  `PaperLib.ProbabilityTheory.perturbedGibbsVar`: linearly perturbed finite Gibbs model.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics (2013),
  DOI `10.1007/978-1-4614-6289-7`.
* D. Panchenko, *The Parisi formula for mixed $p$-spin models*, Ann. Probab. **42** (2014),
  no. 3, 946–958, DOI `10.1214/12-aop800`.
* S. Ghirlanda and F. Guerra, *General properties of overlap probability distributions in
  disordered spin systems. Towards Parisi ultrametricity*, J. Phys. A **31** (1998), no. 46,
  9149–9155, DOI `10.1088/0305-4470/31/46/006`.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Vols. I–II, Springer (2011).
-/

public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section GeneralPerturbedGibbs

/-- Normalized Lebesgue probability measure on the compact interval `[a, b]`. -/
@[expose] noncomputable def uniformIccMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)

lemma uniformIccMeasure_def (a b : ℝ) :
    uniformIccMeasure a b = (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b) := rfl

lemma isProbabilityMeasure_uniformIccMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIccMeasure a b) := by
  refine ⟨?_⟩
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [uniformIccMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (by simpa [ENNReal.ofReal_eq_zero] using hpos) ENNReal.ofReal_ne_top

private lemma ae_uniformIccMeasure_mem (a b : ℝ) :
    ∀ᵐ t ∂(uniformIccMeasure a b), t ∈ Set.Icc a b := by
  rw [uniformIccMeasure_def]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private lemma ae_pi_uniformIccMeasure_mem {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b) :
    ∀ᵐ u ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b), ∀ r : ι, u r ∈ Set.Icc a b := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  rw [ae_all_iff]
  intro r
  exact (measurePreserving_eval (fun _ : ι ↦ uniformIccMeasure a b) r).quasiMeasurePreserving.ae
    (ae_uniformIccMeasure_mem a b)

private lemma integral_uniformIccMeasure {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ t, f t ∂(uniformIccMeasure a b) = (b - a)⁻¹ * ∫ t in a..b, f t := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [uniformIccMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos.le, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hab.le]

/-- Partition function `∑ σ, w σ * exp (H₀ σ + c * t * G σ)` for a linearly perturbed finite
Gibbs model. -/
@[expose] noncomputable def perturbedGibbsPartition {Config : Type*} [Fintype Config]
    (w H₀ G : Config → ℝ) (c t : ℝ) : ℝ :=
  ∑ σ : Config, w σ * Real.exp (H₀ σ + c * t * G σ)

lemma perturbedGibbsPartition_def {Config : Type*} [Fintype Config]
    (w H₀ G : Config → ℝ) (c t : ℝ) :
    perturbedGibbsPartition w H₀ G c t =
      ∑ σ : Config, w σ * Real.exp (H₀ σ + c * t * G σ) := rfl

private lemma exists_pos_of_sum_pos {Config : Type*} [Fintype Config] {w : Config → ℝ}
    (hw_pos : 0 < ∑ σ : Config, w σ) : ∃ σ : Config, 0 < w σ := by
  by_contra h; rw [not_exists] at h
  have hle : ∑ σ : Config, w σ ≤ 0 :=
    Finset.sum_nonpos (s := Finset.univ) fun σ _ ↦ not_lt.mp (h σ)
  linarith

lemma perturbedGibbsPartition_pos {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) :
    0 < perturbedGibbsPartition w H₀ G c t := by
  obtain ⟨σ₀, hσ₀⟩ := exists_pos_of_sum_pos hw_pos
  exact Finset.sum_pos' (fun σ _ ↦ mul_nonneg (hw0 σ) (Real.exp_pos _).le)
    ⟨σ₀, Finset.mem_univ _, mul_pos hσ₀ (Real.exp_pos _)⟩

/-- Gibbs probability weight proportional to `w σ * exp (H₀ σ + c * t * G σ)`. -/
@[expose] noncomputable def perturbedGibbsWeight {Config : Type*} [Fintype Config]
    (w H₀ G : Config → ℝ) (c t : ℝ) (σ : Config) : ℝ :=
  w σ * Real.exp (H₀ σ + c * t * G σ) / perturbedGibbsPartition w H₀ G c t

lemma perturbedGibbsWeight_def {Config : Type*} [Fintype Config]
    (w H₀ G : Config → ℝ) (c t : ℝ) (σ : Config) :
    perturbedGibbsWeight w H₀ G c t σ =
      w σ * Real.exp (H₀ σ + c * t * G σ) / perturbedGibbsPartition w H₀ G c t := rfl

lemma perturbedGibbsWeight_nonneg {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) (σ : Config) :
    0 ≤ perturbedGibbsWeight w H₀ G c t σ :=
  div_nonneg (mul_nonneg (hw0 σ) (Real.exp_pos _).le)
    (perturbedGibbsPartition_pos hw0 hw_pos H₀ G c t).le

lemma sum_perturbedGibbsWeight {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) :
    ∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ = 1 := by
  simp only [perturbedGibbsWeight_def, ← Finset.sum_div]
  exact div_self (perturbedGibbsPartition_pos hw0 hw_pos H₀ G c t).ne'

/-- Gibbs expectation `∑ σ, W_t(σ) * G(σ)` of the perturbation field `G`. -/
@[expose] noncomputable def perturbedGibbsMean {Config : Type*} [Fintype Config]
    (w H₀ G : Config → ℝ) (c t : ℝ) : ℝ :=
  ∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ * G σ

lemma perturbedGibbsMean_def {Config : Type*} [Fintype Config]
    (w H₀ G : Config → ℝ) (c t : ℝ) :
    perturbedGibbsMean w H₀ G c t = ∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ * G σ := rfl

/-- Gibbs variance `∑ σ, W_t(σ) * (G(σ) - ⟨G⟩_t)^2` of the perturbation field `G`. -/
@[expose] noncomputable def perturbedGibbsVar {Config : Type*} [Fintype Config]
    (w H₀ G : Config → ℝ) (c t : ℝ) : ℝ :=
  ∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ * (G σ - perturbedGibbsMean w H₀ G c t) ^ 2

lemma perturbedGibbsVar_def {Config : Type*} [Fintype Config]
    (w H₀ G : Config → ℝ) (c t : ℝ) :
    perturbedGibbsVar w H₀ G c t =
      ∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ *
        (G σ - perturbedGibbsMean w H₀ G c t) ^ 2 := rfl

lemma perturbedGibbsVar_nonneg {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) :
    0 ≤ perturbedGibbsVar w H₀ G c t :=
  Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (perturbedGibbsWeight_nonneg hw0 hw_pos H₀ G c t σ) (sq_nonneg _)

private lemma perturbedGibbsVar_eq_sum_sq_sub {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) :
    perturbedGibbsVar w H₀ G c t =
      (∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ * G σ ^ 2) -
        perturbedGibbsMean w H₀ G c t ^ 2 := by
  let wt : Config → ℝ := perturbedGibbsWeight w H₀ G c t
  let M : ℝ := perturbedGibbsMean w H₀ G c t
  have hM : ∑ σ : Config, wt σ * G σ = M := rfl
  have hwt1 : ∑ σ : Config, wt σ = 1 := sum_perturbedGibbsWeight hw0 hw_pos H₀ G c t
  rw [perturbedGibbsVar_def]
  calc ∑ σ : Config, wt σ * (G σ - M) ^ 2
      = ∑ σ : Config, (wt σ * G σ ^ 2 - 2 * M * (wt σ * G σ) + M ^ 2 * wt σ) :=
        Finset.sum_congr rfl fun σ _ ↦ by ring
    _ = (∑ σ : Config, wt σ * G σ ^ 2) - 2 * M * (∑ σ : Config, wt σ * G σ) +
        M ^ 2 * ∑ σ : Config, wt σ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (∑ σ : Config, wt σ * G σ ^ 2) - M ^ 2 := by rw [hM, hwt1]; ring

private lemma hasDerivAt_perturbedGibbsTerm {Config : Type*}
    (w H₀ G : Config → ℝ) (c t : ℝ) (σ : Config) :
    HasDerivAt (fun s ↦ w σ * Real.exp (H₀ σ + c * s * G σ))
      (w σ * Real.exp (H₀ σ + c * t * G σ) * (c * G σ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * G σ * s) (c * G σ) t := by
    simpa using (hasDerivAt_id t).const_mul (c * G σ)
  have hlin : HasDerivAt (fun s : ℝ ↦ H₀ σ + c * s * G σ) (c * G σ) t :=
    (h1.const_add (H₀ σ)).congr_of_eventuallyEq (.of_forall fun s ↦ by ring)
  simpa [mul_assoc] using (hlin.exp).const_mul (w σ)

private lemma hasDerivAt_perturbedGibbsWeight {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) (σ : Config) :
    HasDerivAt (fun s ↦ perturbedGibbsWeight w H₀ G c s σ)
      (perturbedGibbsWeight w H₀ G c t σ *
        (c * G σ - c * perturbedGibbsMean w H₀ G c t)) t := by
  have hnum := hasDerivAt_perturbedGibbsTerm w H₀ G c t σ
  have hden : HasDerivAt (fun s ↦ perturbedGibbsPartition w H₀ G c s)
      (∑ τ : Config, w τ * Real.exp (H₀ τ + c * t * G τ) * (c * G τ)) t :=
    HasDerivAt.fun_sum fun τ _ ↦ hasDerivAt_perturbedGibbsTerm w H₀ G c t τ
  have hZ_pos := perturbedGibbsPartition_pos hw0 hw_pos H₀ G c t
  refine (hnum.div hden hZ_pos.ne').congr_deriv ?_
  set Z := perturbedGibbsPartition w H₀ G c t
  have hden_eq : (∑ τ : Config, w τ * Real.exp (H₀ τ + c * t * G τ) * (c * G τ)) / Z =
      c * perturbedGibbsMean w H₀ G c t := by
    rw [perturbedGibbsMean_def, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [perturbedGibbsWeight_def]; ring
  rw [perturbedGibbsWeight_def]
  change (w σ * Real.exp (H₀ σ + c * t * G σ) * (c * G σ) * Z - w σ * Real.exp (H₀ σ + c * t * G σ)
      * ∑ τ : Config, w τ * Real.exp (H₀ τ + c * t * G τ) * (c * G τ)) / Z ^ 2 =
    w σ * Real.exp (H₀ σ + c * t * G σ) / Z * (c * G σ - c * perturbedGibbsMean w H₀ G c t)
  rw [← hden_eq]; field_simp [hZ_pos.ne']

lemma hasDerivAt_log_perturbedGibbsPartition {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (perturbedGibbsPartition w H₀ G c s))
      (c * perturbedGibbsMean w H₀ G c t) t := by
  have hZ : HasDerivAt (fun s ↦ perturbedGibbsPartition w H₀ G c s)
      (∑ σ : Config, w σ * Real.exp (H₀ σ + c * t * G σ) * (c * G σ)) t :=
    HasDerivAt.fun_sum fun σ _ ↦ hasDerivAt_perturbedGibbsTerm w H₀ G c t σ
  refine (hZ.log (perturbedGibbsPartition_pos hw0 hw_pos H₀ G c t).ne').congr_deriv ?_
  rw [perturbedGibbsMean_def]
  simp only [perturbedGibbsWeight_def, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

lemma hasDerivAt_perturbedGibbsMean {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) :
    HasDerivAt (fun s ↦ perturbedGibbsMean w H₀ G c s)
      (c * perturbedGibbsVar w H₀ G c t) t := by
  have hsum :
      HasDerivAt (fun s ↦ perturbedGibbsMean w H₀ G c s)
        (∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ *
          (c * G σ - c * perturbedGibbsMean w H₀ G c t) * G σ) t :=
    HasDerivAt.fun_sum fun σ _ ↦
      (hasDerivAt_perturbedGibbsWeight hw0 hw_pos H₀ G c t σ).mul_const _
  refine hsum.congr_deriv ?_
  let wt : Config → ℝ := perturbedGibbsWeight w H₀ G c t
  let M : ℝ := perturbedGibbsMean w H₀ G c t
  have hM : ∑ σ : Config, wt σ * G σ = M := rfl
  have hL :
      (∑ σ : Config, wt σ * (c * G σ - c * M) * G σ) =
        c * ((∑ σ : Config, wt σ * G σ ^ 2) - M ^ 2) := by
    calc ∑ σ : Config, wt σ * (c * G σ - c * M) * G σ
        = c * ∑ σ : Config, (wt σ * G σ ^ 2 - M * (wt σ * G σ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = c * ((∑ σ : Config, wt σ * G σ ^ 2) - M * ∑ σ : Config, wt σ * G σ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = c * ((∑ σ : Config, wt σ * G σ ^ 2) - M ^ 2) := by rw [hM, sq]
  rw [hL, perturbedGibbsVar_eq_sum_sq_sub hw0 hw_pos]

lemma monotone_perturbedGibbsMean {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Monotone (fun t ↦ perturbedGibbsMean w H₀ G c t) :=
  monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_perturbedGibbsMean hw0 hw_pos H₀ G c t).differentiableAt)
    (fun t ↦ by
      rw [(hasDerivAt_perturbedGibbsMean hw0 hw_pos H₀ G c t).deriv]
      exact mul_nonneg hc (perturbedGibbsVar_nonneg hw0 hw_pos H₀ G c t))

lemma abs_perturbedGibbsMean_le {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) {B : ℝ} (hGB : ∀ σ, |G σ| ≤ B) :
    |perturbedGibbsMean w H₀ G c t| ≤ B := by
  rw [perturbedGibbsMean_def]
  calc |∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ * G σ|
      ≤ ∑ σ : Config, |perturbedGibbsWeight w H₀ G c t σ * G σ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ * |G σ| :=
        Finset.sum_congr rfl fun σ _ ↦ by
          rw [abs_mul, abs_of_nonneg (perturbedGibbsWeight_nonneg hw0 hw_pos H₀ G c t σ)]
    _ ≤ ∑ σ : Config, perturbedGibbsWeight w H₀ G c t σ * B :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (hGB σ) (perturbedGibbsWeight_nonneg hw0 hw_pos H₀ G c t σ)
    _ = B := by rw [← Finset.sum_mul, sum_perturbedGibbsWeight hw0 hw_pos, one_mul]

lemma perturbedGibbsVar_le_sq {Config : Type*} [Fintype Config]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Config → ℝ) (c t : ℝ) {B : ℝ} (hGB : ∀ σ, |G σ| ≤ B) :
    perturbedGibbsVar w H₀ G c t ≤ B ^ 2 := by
  let wt : Config → ℝ := perturbedGibbsWeight w H₀ G c t
  have hwt1 : ∑ σ : Config, wt σ = 1 := sum_perturbedGibbsWeight hw0 hw_pos H₀ G c t
  have hexp := perturbedGibbsVar_eq_sum_sq_sub hw0 hw_pos H₀ G c t
  calc perturbedGibbsVar w H₀ G c t
      ≤ ∑ σ : Config, wt σ * G σ ^ 2 := by
        rw [hexp]; linarith [sq_nonneg (perturbedGibbsMean w H₀ G c t)]
    _ ≤ ∑ σ : Config, wt σ * B ^ 2 := by
        refine Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left ?_ (perturbedGibbsWeight_nonneg hw0 hw_pos H₀ G c t σ)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hGB σ) 2
    _ = B ^ 2 := by rw [← Finset.sum_mul, hwt1, one_mul]

end GeneralPerturbedGibbs

section PiUpdateHelpers

private lemma measurePreserving_update_prod_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (p : ι) :
    MeasurePreserving (fun x : α p × (∀ i, α i) ↦ Function.update x.2 p x.1)
      ((μ p).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hmeas : Measurable (fun x : α p × (∀ i, α i) ↦ Function.update x.2 p x.1) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hij : i = p
    · subst hij; simpa using measurable_fst
    · simp only [Function.update_of_ne hij]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun x : α p × (∀ i, α i) ↦ Function.update x.2 p x.1) ⁻¹' (Set.univ.pi s) =
        s p ×ˢ Set.univ.pi (Function.update s p Set.univ) := by
    ext ⟨a, u⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨by simpa using h p, fun i ↦ ?_⟩, fun ⟨ha, hu⟩ i ↦ ?_⟩
    · by_cases hij : i = p
      · subst hij; simp
      · simpa [Function.update_of_ne hij] using h i
    · by_cases hij : i = p
      · subst hij; simpa using ha
      · simpa [Function.update_of_ne hij] using hu i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ i : ι, μ i (Function.update s p Set.univ i) =
      ∏ i ∈ Finset.univ.erase p, μ i (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self,
      measure_univ, one_mul]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  exact Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (s i)) (Finset.mem_univ p)

private lemma integral_integral_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (p : ι)
    {f : (∀ i, α i) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    ∫ u : ∀ i, α i, ∫ t : α p, f (Function.update u p t) ∂(μ p) ∂(Measure.pi μ) =
      ∫ u : ∀ i, α i, f u ∂(Measure.pi μ) := by
  have hmp := measurePreserving_update_prod_pi μ p
  have hprod : Integrable (fun x : α p × (∀ i, α i) ↦ f (Function.update x.2 p x.1))
      ((μ p).prod (Measure.pi μ)) := hmp.integrable_comp_of_integrable hf
  have heq := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hmp.map_eq] at heq
  rw [← integral_prod_symm _ hprod, heq]

end PiUpdateHelpers

section GeneralQuenchedVariance

private lemma integral_sqrt_le_sqrt_integral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f ν)
    (hsqrt_int : Integrable (fun x ↦ Real.sqrt (f x)) ν) :
    ∫ x, Real.sqrt (f x) ∂ν ≤ Real.sqrt (∫ x, f x ∂ν) := by
  set m : ℝ := ∫ x, Real.sqrt (f x) ∂ν
  have hfun : (fun x ↦ (Real.sqrt (f x) - m) ^ 2) =
      fun x ↦ (f x - 2 * m * Real.sqrt (f x)) + m ^ 2 := funext fun x ↦ by
    nlinarith [Real.mul_self_sqrt (hf_nn x)]
  have hnn : 0 ≤ ∫ x, (Real.sqrt (f x) - m) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ x, (Real.sqrt (f x) - m) ^ 2 ∂ν = (∫ x, f x ∂ν) - m ^ 2 := by
    rw [hfun, integral_add (f := fun x ↦ f x - 2 * m * Real.sqrt (f x)) (g := fun _ ↦ m ^ 2)
        (hf_int.sub (hsqrt_int.const_mul (2 * m))) (integrable_const _),
      integral_sub hf_int (hsqrt_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ x, f x ∂ν) - 2 * m * m + m ^ 2 = (∫ x, f x ∂ν) - m ^ 2
    ring
  rw [hexp] at hnn
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma aemeasurable_perturbedGibbsWeight_prod {Config Ω : Type*} [Fintype Config]
    [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    (w : Config → ℝ) (H₀ G : Ω → Config → ℝ) (s : ℝ)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ) (σ : Config) :
    AEMeasurable
      (fun x : ℝ × Ω ↦ perturbedGibbsWeight w (H₀ x.2) (G x.2) s x.1 σ) (ν.prod μ) := by
  have hterm (τ : Config) : AEMeasurable
      (fun x : ℝ × Ω ↦ w τ * Real.exp (H₀ x.2 τ + s * x.1 * G x.2 τ)) (ν.prod μ) :=
    aemeasurable_const.mul (Real.continuous_exp.measurable.comp_aemeasurable
      ((hH τ).aemeasurable.comp_snd.add
        ((aemeasurable_const.mul measurable_fst.aemeasurable).mul (hG τ).aemeasurable.comp_snd)))
  simp_rw [perturbedGibbsWeight_def, perturbedGibbsPartition_def]
  exact (hterm σ).div (Finset.aemeasurable_fun_sum Finset.univ fun τ _ ↦ hterm τ)

private lemma aesm_perturbedGibbsVar_prod {Config Ω : Type*} [Fintype Config] [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ}
    (w : Config → ℝ) (H₀ G : Ω → Config → ℝ) (s : ℝ)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ) :
    AEStronglyMeasurable
      (fun x : ℝ × Ω ↦ perturbedGibbsVar w (H₀ x.2) (G x.2) s x.1) (ν.prod μ) := by
  have hwt (τ : Config) := aemeasurable_perturbedGibbsWeight_prod (ν := ν) w H₀ G s hH hG τ
  have hM : AEMeasurable
      (fun x : ℝ × Ω ↦ perturbedGibbsMean w (H₀ x.2) (G x.2) s x.1) (ν.prod μ) := by
    simp_rw [perturbedGibbsMean_def]
    exact Finset.aemeasurable_fun_sum Finset.univ fun τ _ ↦
      (hwt τ).mul (hG τ).aemeasurable.comp_snd
  simp_rw [perturbedGibbsVar_def]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
    (hwt σ).mul (((hG σ).aemeasurable.comp_snd.sub hM).pow_const 2)).aestronglyMeasurable

private lemma continuous_perturbedGibbsVar_comp {T Config : Type*} [TopologicalSpace T]
    [Fintype Config] {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ : T → Config → ℝ) (G : Config → ℝ) (s : ℝ) (τ : T → ℝ)
    (hH_cont : ∀ σ, Continuous (fun x ↦ H₀ x σ)) (hτ : Continuous τ) :
    Continuous (fun x ↦ perturbedGibbsVar w (H₀ x) G s (τ x)) := by
  have hterm (σ : Config) : Continuous (fun x ↦ w σ * Real.exp (H₀ x σ + s * τ x * G σ)) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((hH_cont σ).add ((continuous_const.mul hτ).mul continuous_const)))
  have hZ : Continuous (fun x ↦ perturbedGibbsPartition w (H₀ x) G s (τ x)) := by
    simp_rw [perturbedGibbsPartition_def]; exact continuous_finsetSum Finset.univ fun σ _ ↦ hterm σ
  have hwt (σ : Config) : Continuous (fun x ↦ perturbedGibbsWeight w (H₀ x) G s (τ x) σ) :=
    (hterm σ).div hZ fun x ↦ (perturbedGibbsPartition_pos hw0 hw_pos (H₀ x) G s (τ x)).ne'
  have hM : Continuous (fun x ↦ perturbedGibbsMean w (H₀ x) G s (τ x)) := by
    simp_rw [perturbedGibbsMean_def]
    exact continuous_finsetSum Finset.univ fun σ _ ↦ (hwt σ).mul continuous_const
  simp_rw [perturbedGibbsVar_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦ (hwt σ).mul ((continuous_const.sub hM).pow 2)

private lemma aemeasurable_perturbedGibbsWeight_q {Config Ω : Type*} [Fintype Config]
    [MeasurableSpace Ω] {μ : Measure Ω} (w : Config → ℝ) (H₀ G : Ω → Config → ℝ) (s t : ℝ)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ) (σ : Config) :
    AEMeasurable (fun q ↦ perturbedGibbsWeight w (H₀ q) (G q) s t σ) μ := by
  have hterm (τ : Config) :
      AEMeasurable (fun q ↦ w τ * Real.exp (H₀ q τ + s * t * G q τ)) μ :=
    aemeasurable_const.mul (Real.continuous_exp.measurable.comp_aemeasurable
      ((hH τ).aemeasurable.add (aemeasurable_const.mul (hG τ).aemeasurable)))
  simp_rw [perturbedGibbsWeight_def, perturbedGibbsPartition_def]
  exact (hterm σ).div (Finset.aemeasurable_fun_sum Finset.univ fun τ _ ↦ hterm τ)

private lemma aesm_perturbedGibbsMean_q {Config Ω : Type*} [Fintype Config] [MeasurableSpace Ω]
    {μ : Measure Ω} (w : Config → ℝ) (H₀ G : Ω → Config → ℝ) (s t : ℝ)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ) :
    AEStronglyMeasurable (fun q ↦ perturbedGibbsMean w (H₀ q) (G q) s t) μ := by
  simp_rw [perturbedGibbsMean_def]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
    (aemeasurable_perturbedGibbsWeight_q w H₀ G s t hH hG σ).mul
      (hG σ).aemeasurable).aestronglyMeasurable

private lemma aesm_perturbedGibbsVar_q {Config Ω : Type*} [Fintype Config] [MeasurableSpace Ω]
    {μ : Measure Ω} (w : Config → ℝ) (H₀ G : Ω → Config → ℝ) (s t : ℝ)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ) :
    AEStronglyMeasurable (fun q ↦ perturbedGibbsVar w (H₀ q) (G q) s t) μ := by
  have hM := (aesm_perturbedGibbsMean_q w H₀ G s t hH hG).aemeasurable
  simp_rw [perturbedGibbsVar_def]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
    (aemeasurable_perturbedGibbsWeight_q w H₀ G s t hH hG σ).mul
      (((hG σ).aemeasurable.sub hM).pow_const 2)).aestronglyMeasurable

private lemma integrable_perturbedGibbsMean_q {Config Ω : Type*} [Fintype Config]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Ω → Config → ℝ) (s t : ℝ)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ)
    {B : Ω → ℝ} (hB : Integrable B μ) (hGB : ∀ q σ, |G q σ| ≤ B q) :
    Integrable (fun q ↦ perturbedGibbsMean w (H₀ q) (G q) s t) μ :=
  hB.mono' (aesm_perturbedGibbsMean_q w H₀ G s t hH hG)
    (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]
      exact abs_perturbedGibbsMean_le hw0 hw_pos (H₀ q) (G q) s t (hGB q))

private lemma integrable_perturbedGibbsVar_prod {Config Ω : Type*} [Fintype Config]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ)
    (hw_pos : 0 < ∑ σ : Config, w σ) (H₀ G : Ω → Config → ℝ) {a b : ℝ} (s : ℝ) (hab : a < b)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ)
    {B : Ω → ℝ} (hB : MemLp B 2 μ) (hGB : ∀ q σ, |G q σ| ≤ B q) :
    Integrable (fun x : ℝ × Ω ↦ perturbedGibbsVar w (H₀ x.2) (G x.2) s x.1)
      ((uniformIccMeasure a b).prod μ) := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  exact (hB.integrable_sq.comp_snd (uniformIccMeasure a b)).mono'
    (aesm_perturbedGibbsVar_prod w H₀ G s hH hG)
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (perturbedGibbsVar_nonneg hw0 hw_pos (H₀ x.2) (G x.2) s x.1)]
      exact perturbedGibbsVar_le_sq hw0 hw_pos (H₀ x.2) (G x.2) s x.1 (hGB x.2))

private lemma integrable_perturbedGibbsVar_pi_outer {ι Config Ω : Type*} [Fintype ι]
    [Fintype Config] [MeasurableSpace Ω] {μ : Measure Ω}
    (p : ι) {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ : (ι → ℝ) → Ω → Config → ℝ) (G : Ω → Config → ℝ) {a b : ℝ} (s : ℝ) (hab : a < b)
    (hH_cont : ∀ q σ, Continuous (fun u ↦ H₀ u q σ))
    (hH_meas : ∀ u σ, AEStronglyMeasurable (fun q ↦ H₀ u q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ)
    {B : Ω → ℝ} (hB : MemLp B 2 μ) (hGB : ∀ q σ, |G q σ| ≤ B q) :
    Continuous (fun u ↦ ∫ q, perturbedGibbsVar w (H₀ u q) (G q) s (u p) ∂μ) ∧
      Integrable (fun u ↦ ∫ q, perturbedGibbsVar w (H₀ u q) (G q) s (u p) ∂μ)
        (Measure.pi fun _ : ι ↦ uniformIccMeasure a b) := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  let varFn : (ι → ℝ) → Ω → ℝ := fun u q ↦ perturbedGibbsVar w (H₀ u q) (G q) s (u p)
  have hvar_cont (q : Ω) : Continuous (fun u ↦ varFn u q) :=
    continuous_perturbedGibbsVar_comp hw0 hw_pos (fun u ↦ H₀ u q) (G q) s (fun u ↦ u p)
      (hH_cont q) (continuous_apply p)
  have hvar_meas (u : ι → ℝ) : AEStronglyMeasurable (varFn u) μ :=
    aesm_perturbedGibbsVar_q w (H₀ u) G s (u p) (hH_meas u) hG
  have hvar_dom (u : ι → ℝ) : ∀ q, ‖varFn u q‖ ≤ B q ^ 2 := fun q ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (perturbedGibbsVar_nonneg hw0 hw_pos _ _ _ _)]
    exact perturbedGibbsVar_le_sq hw0 hw_pos (H₀ u q) (G q) s (u p) (hGB q)
  have hvar_int (u : ι → ℝ) : Integrable (varFn u) μ :=
    hB.integrable_sq.mono' (hvar_meas u) (.of_forall (hvar_dom u))
  have hcont : Continuous (fun u ↦ ∫ q, varFn u q ∂μ) :=
    continuous_of_dominated hvar_meas (fun u ↦ .of_forall (hvar_dom u)) hB.integrable_sq
      (.of_forall hvar_cont)
  refine ⟨hcont, Integrable.of_bound hcont.aestronglyMeasurable (∫ q, B q ^ 2 ∂μ)
    (.of_forall fun u ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun q ↦
    perturbedGibbsVar_nonneg hw0 hw_pos (H₀ u q) (G q) s (u p))]
  exact integral_mono (hvar_int u) hB.integrable_sq
    fun q ↦ perturbedGibbsVar_le_sq hw0 hw_pos (H₀ u q) (G q) s (u p) (hGB q)

/-- **Panchenko's quenched perturbed-Gibbs variance bound on `[a, b]`**: for a finite Gibbs system
with base Hamiltonian `H₀(q, σ)`, observable `G(q, σ)` dominated by `B ∈ L²(μ)`, and perturbation
scale `s > 0`, an expectation increment bound `E[⟨G⟩_b] - E[⟨G⟩_a] ≤ s * D` controls the
`[a, b]`-averaged quenched variance by `D / (b - a)`. -/
theorem quenchedGibbsVar_integral_le {Config Ω : Type*} [Fintype Config] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Ω → Config → ℝ) {a b s D : ℝ} (hab : a < b) (hs : 0 < s)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ)
    {B : Ω → ℝ} (hB : MemLp B 2 μ) (hGB : ∀ q σ, |G q σ| ≤ B q)
    (hdiff : (∫ q, perturbedGibbsMean w (H₀ q) (G q) s b ∂μ) -
      (∫ q, perturbedGibbsMean w (H₀ q) (G q) s a ∂μ) ≤ s * D) :
    ∫ t, ∫ q, perturbedGibbsVar w (H₀ q) (G q) s t ∂μ ∂(uniformIccMeasure a b) ≤
      D / (b - a) := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  have hprod_int := integrable_perturbedGibbsVar_prod hw0 hw_pos H₀ G s hab hH hG hB hGB
  rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
  have hftc (q : Ω) :
      s * (b - a) * ∫ t, perturbedGibbsVar w (H₀ q) (G q) s t ∂(uniformIccMeasure a b) =
        perturbedGibbsMean w (H₀ q) (G q) s b - perturbedGibbsMean w (H₀ q) (G q) s a := by
    rw [integral_uniformIccMeasure hab]
    have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'
    have hI : s * ∫ t in a..b, perturbedGibbsVar w (H₀ q) (G q) s t =
        perturbedGibbsMean w (H₀ q) (G q) s b - perturbedGibbsMean w (H₀ q) (G q) s a := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_perturbedGibbsMean hw0 hw_pos (H₀ q) (G q) s t)
        ((continuous_const.mul (continuous_perturbedGibbsVar_comp hw0 hw_pos
          (fun _ ↦ H₀ q) (G q) s id (fun _ ↦ continuous_const) continuous_id)).intervalIntegrable
          a b)
    calc s * (b - a) * ((b - a)⁻¹ * ∫ t in a..b, perturbedGibbsVar w (H₀ q) (G q) s t)
        = s * ∫ t in a..b, perturbedGibbsVar w (H₀ q) (G q) s t := by field_simp [hba]
      _ = perturbedGibbsMean w (H₀ q) (G q) s b - perturbedGibbsMean w (H₀ q) (G q) s a := hI
  have hB1 : Integrable B μ := hB.integrable one_le_two
  have hmean_b := integrable_perturbedGibbsMean_q hw0 hw_pos H₀ G s b hH hG hB1 hGB
  have hmean_a := integrable_perturbedGibbsMean_q hw0 hw_pos H₀ G s a hH hG hB1 hGB
  have hmul : s * (b - a) *
        ∫ q, ∫ t, perturbedGibbsVar w (H₀ q) (G q) s t ∂(uniformIccMeasure a b) ∂μ ≤ s * D := by
    rw [← integral_const_mul]
    calc ∫ q, s * (b - a) * ∫ t, perturbedGibbsVar w (H₀ q) (G q) s t ∂(uniformIccMeasure a b) ∂μ
        = ∫ q, (perturbedGibbsMean w (H₀ q) (G q) s b -
            perturbedGibbsMean w (H₀ q) (G q) s a) ∂μ := integral_congr_ae (.of_forall hftc)
      _ = (∫ q, perturbedGibbsMean w (H₀ q) (G q) s b ∂μ) -
            (∫ q, perturbedGibbsMean w (H₀ q) (G q) s a ∂μ) := integral_sub hmean_b hmean_a
      _ ≤ s * D := hdiff
  rw [le_div_iff₀ (sub_pos.mpr hab)]; nlinarith

/-- **Quenched standard-deviation bound** corresponding to `quenchedGibbsVar_integral_le`:
under the same hypotheses, `∫ t, E[√(Var_t(G))] ∂μ_{[a, b]} ≤ √(D / (b - a))`. -/
theorem quenchedGibbsVar_sqrt_integral_le {Config Ω : Type*} [Fintype Config] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ G : Ω → Config → ℝ) {a b s D : ℝ} (hab : a < b) (hs : 0 < s)
    (hH : ∀ σ, AEStronglyMeasurable (fun q ↦ H₀ q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ)
    {B : Ω → ℝ} (hB : MemLp B 2 μ) (hGB : ∀ q σ, |G q σ| ≤ B q)
    (hdiff : (∫ q, perturbedGibbsMean w (H₀ q) (G q) s b ∂μ) -
      (∫ q, perturbedGibbsMean w (H₀ q) (G q) s a ∂μ) ≤ s * D) :
    ∫ t, ∫ q, Real.sqrt (perturbedGibbsVar w (H₀ q) (G q) s t) ∂μ ∂(uniformIccMeasure a b) ≤
      Real.sqrt (D / (b - a)) := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  obtain ⟨σ₀, _⟩ := exists_pos_of_sum_pos hw_pos
  have hprod_int := integrable_perturbedGibbsVar_prod hw0 hw_pos H₀ G s hab hH hG hB hGB
  have hsqrt_prod_int :
      Integrable (fun x : ℝ × Ω ↦ Real.sqrt (perturbedGibbsVar w (H₀ x.2) (G x.2) s x.1))
        ((uniformIccMeasure a b).prod μ) := by
    refine ((hB.integrable one_le_two).comp_snd (uniformIccMeasure a b)).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (aesm_perturbedGibbsVar_prod w H₀ G s hH hG)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hB0 : 0 ≤ B x.2 := le_trans (abs_nonneg _) (hGB x.2 σ₀)
    exact (Real.sqrt_le_sqrt
      (perturbedGibbsVar_le_sq hw0 hw_pos (H₀ x.2) (G x.2) s x.1 (hGB x.2))).trans_eq
      (Real.sqrt_sq hB0)
  have hprod_le := integral_sqrt_le_sqrt_integral
    (fun x : ℝ × Ω ↦ perturbedGibbsVar_nonneg hw0 hw_pos (H₀ x.2) (G x.2) s x.1)
    hprod_int hsqrt_prod_int
  rw [integral_prod _ hsqrt_prod_int, integral_prod _ hprod_int] at hprod_le
  exact hprod_le.trans (Real.sqrt_le_sqrt
    (quenchedGibbsVar_integral_le hw0 hw_pos H₀ G hab hs hH hG hB hGB hdiff))

/-- Product-measure lift of `quenchedGibbsVar_integral_le` over `(ι → ℝ)` with `u ~ μ_{[a, b]}^ι`
when `H₀` does not depend on coordinate `p : ι`. -/
theorem quenchedGibbsVar_pi_integral_le {ι Config Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Config] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : ι) {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ : (ι → ℝ) → Ω → Config → ℝ) (G : Ω → Config → ℝ) {a b s D : ℝ} (hab : a < b) (hs : 0 < s)
    (hH_indep : ∀ u t q σ, H₀ (Function.update u p t) q σ = H₀ u q σ)
    (hH_cont : ∀ q σ, Continuous (fun u ↦ H₀ u q σ))
    (hH_meas : ∀ u σ, AEStronglyMeasurable (fun q ↦ H₀ u q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ)
    {B : Ω → ℝ} (hB : MemLp B 2 μ) (hGB : ∀ q σ, |G q σ| ≤ B q)
    (hdiff : ∀ u, (∫ q, perturbedGibbsMean w (H₀ u q) (G q) s b ∂μ) -
      (∫ q, perturbedGibbsMean w (H₀ u q) (G q) s a ∂μ) ≤ s * D) :
    ∫ u, ∫ q, perturbedGibbsVar w (H₀ u q) (G q) s (u p) ∂μ
        ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b) ≤
      D / (b - a) := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  let varFn : (ι → ℝ) → Ω → ℝ := fun u q ↦ perturbedGibbsVar w (H₀ u q) (G q) s (u p)
  have hG_int :=
    (integrable_perturbedGibbsVar_pi_outer p hw0 hw_pos H₀ G s hab hH_cont hH_meas hG hB hGB).2
  rw [← integral_integral_update_pi (fun _ : ι ↦ uniformIccMeasure a b) p hG_int]
  have hinner (u : ι → ℝ) :
      ∫ t, (∫ q, varFn (Function.update u p t) q ∂μ) ∂(uniformIccMeasure a b) ≤ D / (b - a) := by
    have heq :
        (fun t ↦ ∫ q, varFn (Function.update u p t) q ∂μ) =
          fun t ↦ ∫ q, perturbedGibbsVar w (H₀ u q) (G q) s t ∂μ := by
      ext t; refine integral_congr_ae (.of_forall fun q ↦ ?_)
      simp only [varFn, Function.update_self]; congr 1; funext σ; exact hH_indep u t q σ
    rw [heq]
    exact quenchedGibbsVar_integral_le hw0 hw_pos (H₀ u) G hab hs (hH_meas u) hG hB hGB (hdiff u)
  have houter_int :
      Integrable (fun u : ι → ℝ ↦ ∫ t, ∫ q, varFn (Function.update u p t) q ∂μ
        ∂(uniformIccMeasure a b)) (Measure.pi fun _ : ι ↦ uniformIccMeasure a b) :=
    ((measurePreserving_update_prod_pi
      (fun _ : ι ↦ uniformIccMeasure a b) p).integrable_comp_of_integrable
      hG_int).integral_prod_right
  exact (integral_mono_of_nonneg (.of_forall fun u ↦ integral_nonneg fun t ↦ integral_nonneg
    fun q ↦ perturbedGibbsVar_nonneg hw0 hw_pos _ _ _ _) (integrable_const _)
    (.of_forall hinner)).trans_eq (by simp only [integral_const, probReal_univ, one_smul])

/-- Product-measure lift of `quenchedGibbsVar_sqrt_integral_le` over `(ι → ℝ)` with
`u ~ μ_{[a, b]}^ι` when `H₀` does not depend on coordinate `p : ι`. -/
theorem quenchedGibbsVar_pi_sqrt_integral_le {ι Config Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Config] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : ι) {w : Config → ℝ} (hw0 : ∀ σ, 0 ≤ w σ) (hw_pos : 0 < ∑ σ : Config, w σ)
    (H₀ : (ι → ℝ) → Ω → Config → ℝ) (G : Ω → Config → ℝ) {a b s D : ℝ} (hab : a < b) (hs : 0 < s)
    (hH_indep : ∀ u t q σ, H₀ (Function.update u p t) q σ = H₀ u q σ)
    (hH_cont : ∀ q σ, Continuous (fun u ↦ H₀ u q σ))
    (hH_meas : ∀ u σ, AEStronglyMeasurable (fun q ↦ H₀ u q σ) μ)
    (hG : ∀ σ, AEStronglyMeasurable (fun q ↦ G q σ) μ)
    {B : Ω → ℝ} (hB : MemLp B 2 μ) (hGB : ∀ q σ, |G q σ| ≤ B q)
    (hdiff : ∀ u, (∫ q, perturbedGibbsMean w (H₀ u q) (G q) s b ∂μ) -
      (∫ q, perturbedGibbsMean w (H₀ u q) (G q) s a ∂μ) ≤ s * D) :
    ∫ u, ∫ q, Real.sqrt (perturbedGibbsVar w (H₀ u q) (G q) s (u p)) ∂μ
        ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b) ≤
      Real.sqrt (D / (b - a)) := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  obtain ⟨σ₀, _⟩ := exists_pos_of_sum_pos hw_pos
  let varFn : (ι → ℝ) → Ω → ℝ := fun u q ↦ perturbedGibbsVar w (H₀ u q) (G q) s (u p)
  have hvar_cont_u (q : Ω) : Continuous (fun u ↦ varFn u q) :=
    continuous_perturbedGibbsVar_comp hw0 hw_pos (fun u ↦ H₀ u q) (G q) s (fun u ↦ u p)
      (hH_cont q) (continuous_apply p)
  have hvar_meas_q (u : ι → ℝ) : AEStronglyMeasurable (varFn u) μ :=
    aesm_perturbedGibbsVar_q w (H₀ u) G s (u p) (hH_meas u) hG
  have hvar_int (u : ι → ℝ) : Integrable (varFn u) μ :=
    hB.integrable_sq.mono' (hvar_meas_q u) (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (perturbedGibbsVar_nonneg hw0 hw_pos (H₀ u q) (G q) s (u p))]
      exact perturbedGibbsVar_le_sq hw0 hw_pos (H₀ u q) (G q) s (u p) (hGB q))
  have hB1 : Integrable B μ := hB.integrable one_le_two
  have hsqrt_le (u : ι → ℝ) (q : Ω) : Real.sqrt (varFn u q) ≤ B q := by
    have hB0 : 0 ≤ B q := le_trans (abs_nonneg _) (hGB q σ₀)
    exact (Real.sqrt_le_sqrt (perturbedGibbsVar_le_sq hw0 hw_pos _ _ _ _ (hGB q))).trans_eq
      (Real.sqrt_sq hB0)
  have hsqrt_int (u : ι → ℝ) : Integrable (fun q ↦ Real.sqrt (varFn u q)) μ :=
    hB1.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable (hvar_meas_q u))
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt_le u q)
  have houter := integrable_perturbedGibbsVar_pi_outer p hw0 hw_pos H₀ G s hab hH_cont hH_meas hG
    hB hGB
  have houter_sqrt_cont : Continuous (fun u ↦ ∫ q, Real.sqrt (varFn u q) ∂μ) :=
    continuous_of_dominated
      (fun u ↦ Real.continuous_sqrt.comp_aestronglyMeasurable (hvar_meas_q u))
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt_le u q)
      hB1 (.of_forall fun q ↦ (hvar_cont_u q).sqrt)
  have houter_sqrt_int : Integrable (fun u ↦ ∫ q, Real.sqrt (varFn u q) ∂μ)
      (Measure.pi fun _ : ι ↦ uniformIccMeasure a b) :=
    Integrable.of_bound houter_sqrt_cont.aestronglyMeasurable (∫ q, B q ∂μ) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
      exact integral_mono (hsqrt_int u) hB1 (hsqrt_le u))
  have hinner_jensen (u : ι → ℝ) :
      ∫ q, Real.sqrt (varFn u q) ∂μ ≤ Real.sqrt (∫ q, varFn u q ∂μ) :=
    integral_sqrt_le_sqrt_integral
      (fun q ↦ perturbedGibbsVar_nonneg hw0 hw_pos (H₀ u q) (G q) s (u p))
      (hvar_int u) (hsqrt_int u)
  have hsqrt_outer_int : Integrable (fun u ↦ Real.sqrt (∫ q, varFn u q ∂μ))
      (Measure.pi fun _ : ι ↦ uniformIccMeasure a b) :=
    (houter.2.add (integrable_const (1 : ℝ))).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable houter.1.aestronglyMeasurable)
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hy : 0 ≤ ∫ q, varFn u q ∂μ :=
          integral_nonneg fun q ↦ perturbedGibbsVar_nonneg hw0 hw_pos _ _ _ _
        change Real.sqrt (∫ q, varFn u q ∂μ) ≤ (∫ q, varFn u q ∂μ) + 1
        nlinarith [sq_nonneg (Real.sqrt (∫ q, varFn u q ∂μ) - 1), Real.mul_self_sqrt hy])
  calc ∫ u, ∫ q, Real.sqrt (varFn u q) ∂μ ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b)
      ≤ ∫ u, Real.sqrt (∫ q, varFn u q ∂μ) ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b) :=
        integral_mono houter_sqrt_int hsqrt_outer_int hinner_jensen
    _ ≤ Real.sqrt (∫ u, ∫ q, varFn u q ∂μ ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b)) :=
        integral_sqrt_le_sqrt_integral
          (fun u ↦ integral_nonneg fun q ↦ perturbedGibbsVar_nonneg hw0 hw_pos _ _ _ _)
          houter.2 hsqrt_outer_int
    _ ≤ Real.sqrt (D / (b - a)) :=
        Real.sqrt_le_sqrt (quenchedGibbsVar_pi_integral_le p hw0 hw_pos H₀ G hab hs hH_indep
          hH_cont hH_meas hG hB hGB hdiff)

end GeneralQuenchedVariance

section GeneralTalagrandPoincare

private lemma integral_abs_sub_integral_le_sqrt_variance' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ ≤ Real.sqrt (variance X μ) := by
  set m : ℝ := ∫ ω', X ω' ∂μ; set d : ℝ := ∫ ω, |X ω - m| ∂μ
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hY : Integrable (fun ω ↦ |X ω - m|) μ := (hX1.sub (integrable_const m)).abs
  have hY_sq : Integrable (fun ω ↦ |X ω - m| ^ 2) μ := by
    simpa only [sq_abs, Pi.sub_apply] using (hX.sub (memLp_const m)).integrable_sq
  have hsq_nn : 0 ≤ ∫ ω, (|X ω - m| - d) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ ω, (|X ω - m| - d) ^ 2 ∂μ = (∫ ω, (X ω - m) ^ 2 ∂μ) - d ^ 2 := by
    have hfun : (fun ω ↦ (|X ω - m| - d) ^ 2) =
        fun ω ↦ (|X ω - m| ^ 2 - 2 * d * |X ω - m|) + d ^ 2 := funext fun _ ↦ by ring
    rw [hfun, integral_add (f := fun ω ↦ |X ω - m| ^ 2 - 2 * d * |X ω - m|)
        (g := fun _ ↦ d ^ 2) (hY_sq.sub (hY.const_mul (2 * d))) (integrable_const (d ^ 2)),
      integral_sub (f := fun ω ↦ |X ω - m| ^ 2) (g := fun ω ↦ 2 * d * |X ω - m|)
        hY_sq (hY.const_mul (2 * d)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    simp_rw [sq_abs]
    change (∫ ω, (X ω - m) ^ 2 ∂μ) - 2 * d * d + d ^ 2 = (∫ ω, (X ω - m) ^ 2 ∂μ) - d ^ 2
    ring
  rw [hexpand, ← variance_eq_integral hX.aemeasurable] at hsq_nn
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma talagrand_mvt_bounds {Ω : Type*} (F M : ℝ → Ω → ℝ) {δ s : ℝ} (_hδ : 0 < δ)
    (hs : 0 ≤ s) (hderiv : ∀ r q, HasDerivAt (fun u ↦ F u q) (s * M r q) r)
    (hmono : ∀ q, Monotone (fun r ↦ M r q)) (hM_cont : ∀ q, Continuous (fun r ↦ M r q))
    (t : ℝ) (q : Ω) :
    δ * (s * M t q) ≤ F (t + δ) q - F t q ∧ F (t + δ) q - F t q ≤ δ * (s * M (t + δ) q) ∧
    δ * (s * M (t - δ) q) ≤ F t q - F (t - δ) q ∧ F t q - F (t - δ) q ≤ δ * (s * M t q) := by
  have hcm : Continuous (fun r : ℝ ↦ s * M r q) := continuous_const.mul (hM_cont q)
  have hftc {x y : ℝ} (hxy : x ≤ y) (c : ℝ) (hc : ∀ r ∈ Set.Icc x y, M r q ≤ c) :
      F y q - F x q ≤ (y - x) * (s * c) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r q)
        (hcm.intervalIntegrable x y), show (y - x) * (s * c) = ∫ _r in x..y, s * c by
      rw [intervalIntegral.integral_const, smul_eq_mul]]
    exact intervalIntegral.integral_mono_on hxy (hcm.intervalIntegrable x y)
      intervalIntegrable_const fun r hr ↦ mul_le_mul_of_nonneg_left (hc r hr) hs
  have hftcl {x y : ℝ} (hxy : x ≤ y) (c : ℝ) (hc : ∀ r ∈ Set.Icc x y, c ≤ M r q) :
      (y - x) * (s * c) ≤ F y q - F x q := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r q)
        (hcm.intervalIntegrable x y), show (y - x) * (s * c) = ∫ _r in x..y, s * c by
      rw [intervalIntegral.integral_const, smul_eq_mul]]
    exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const
      (hcm.intervalIntegrable x y) fun r hr ↦ mul_le_mul_of_nonneg_left (hc r hr) hs
  have htp : t ≤ t + δ := by linarith
  have htm : t - δ ≤ t := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [add_sub_cancel_left] using hftcl htp (M t q) fun _ hr ↦ hmono q hr.1
  · simpa [add_sub_cancel_left] using hftc htp (M (t + δ) q) fun _ hr ↦ hmono q hr.2
  · simpa [sub_sub_cancel] using hftcl htm (M (t - δ) q) fun _ hr ↦ hmono q hr.1
  · simpa [sub_sub_cancel] using hftc htm (M t q) fun _ hr ↦ hmono q hr.2

private lemma talagrandConvexityPoincare_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F M : ℝ → Ω → ℝ) {a b δ s V : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hderiv : ∀ r q, HasDerivAt (fun u ↦ F u q) (s * M r q) r)
    (hmono : ∀ q, Monotone (fun r ↦ M r q))
    (hM_cont : ∀ q, Continuous (fun r ↦ M r q))
    (hM_int : ∀ r, Integrable (M r) μ)
    (hF_var : ∀ r ∈ Set.Icc (a - δ) (b + δ), MemLp (F r) 2 μ ∧ variance (F r) μ ≤ V)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    s * ∫ q, |M t q - ∫ q', M t q' ∂μ| ∂μ ≤
      4 * Real.sqrt V / δ + s * ((∫ q', M (t + δ) q' ∂μ) - ∫ q', M (t - δ) q' ∂μ) := by
  let φ : ℝ → ℝ := fun r ↦ ∫ q', M r q' ∂μ
  have hvp := hF_var (t + δ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hv0 := hF_var t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvm := hF_var (t - δ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hFp_int : Integrable (F (t + δ)) μ := hvp.1.integrable one_le_two
  have hF0_int : Integrable (F t) μ := hv0.1.integrable one_le_two
  have hFm_int : Integrable (F (t - δ)) μ := hvm.1.integrable one_le_two
  have hmvt_q (q : Ω) := talagrand_mvt_bounds F M hδ hs hderiv hmono hM_cont t q
  set EF0 : ℝ := ∫ q', F t q' ∂μ; set EFp : ℝ := ∫ q', F (t + δ) q' ∂μ
  set EFm : ℝ := ∫ q', F (t - δ) q' ∂μ
  have hEA_ge : s * φ t * δ ≤ EFp - EF0 := by
    have hle := integral_mono ((hM_int t).const_mul (δ * s)) (hFp_int.sub hF0_int)
      fun q ↦ by change δ * s * M t q ≤ F (t + δ) q - F t q; linarith [(hmvt_q q).1]
    simp only [Pi.sub_apply] at hle
    rw [integral_const_mul, integral_sub hFp_int hF0_int] at hle; linarith
  have hEA_le : EFp - EF0 ≤ s * φ (t + δ) * δ := by
    have hle := integral_mono (hFp_int.sub hF0_int) ((hM_int (t + δ)).const_mul (δ * s))
      fun q ↦ by change F (t + δ) q - F t q ≤ δ * s * M (t + δ) q; linarith [(hmvt_q q).2.1]
    simp only [Pi.sub_apply] at hle
    rw [integral_const_mul, integral_sub hFp_int hF0_int] at hle; linarith
  have hEB_le : EF0 - EFm ≤ s * φ t * δ := by
    have hle := integral_mono (hF0_int.sub hFm_int) ((hM_int t).const_mul (δ * s))
      fun q ↦ by change F t q - F (t - δ) q ≤ δ * s * M t q; linarith [(hmvt_q q).2.2.2]
    simp only [Pi.sub_apply] at hle
    rw [integral_const_mul, integral_sub hF0_int hFm_int] at hle; linarith
  have hEB_ge : s * φ (t - δ) * δ ≤ EF0 - EFm := by
    have hle := integral_mono ((hM_int (t - δ)).const_mul (δ * s)) (hF0_int.sub hFm_int)
      fun q ↦ by change δ * s * M (t - δ) q ≤ F t q - F (t - δ) q; linarith [(hmvt_q q).2.2.1]
    simp only [Pi.sub_apply] at hle
    rw [integral_const_mul, integral_sub hF0_int hFm_int] at hle; linarith
  have hpt_q (q : Ω) :
      s * |M t q - φ t| ≤
        (|F (t + δ) q - EFp| + 2 * |F t q - EF0| + |F (t - δ) q - EFm|) / δ +
          s * (φ (t + δ) - φ (t - δ)) := by
    rw [← abs_of_nonneg hs, ← abs_mul, mul_sub]
    have hEFp_le : F (t + δ) q - EFp ≤ |F (t + δ) q - EFp| := le_abs_self _
    have hEF0_le : EF0 - F t q ≤ |F t q - EF0| := by rw [abs_sub_comm]; exact le_abs_self _
    have hEFm_le : F (t - δ) q - EFm ≤ |F (t - δ) q - EFm| := le_abs_self _
    have hrhs : s * φ (t + δ) * δ - s * φ (t - δ) * δ =
        δ * (s * (φ (t + δ) - φ (t - δ))) := by ring
    have h1 : δ * (s * M t q - s * φ t) ≤ |F (t + δ) q - EFp| + 2 * |F t q - EF0| +
        |F (t - δ) q - EFm| + δ * (s * (φ (t + δ) - φ (t - δ))) := by
      have hm := (hmvt_q q).1
      have hsp : δ * (s * M t q - s * φ t) = δ * (s * M t q) - s * φ t * δ := by ring
      have := abs_nonneg (F (t - δ) q - EFm); have := abs_nonneg (F t q - EF0); linarith
    have h2 : δ * (s * φ t - s * M t q) ≤ |F (t + δ) q - EFp| + 2 * |F t q - EF0| +
        |F (t - δ) q - EFm| + δ * (s * (φ (t + δ) - φ (t - δ))) := by
      have hm := (hmvt_q q).2.2.2
      have hsp : δ * (s * φ t - s * M t q) = s * φ t * δ - δ * (s * M t q) := by ring
      have := abs_nonneg (F (t + δ) q - EFp); have := abs_nonneg (F t q - EF0); linarith
    have habs_le : |s * M t q - s * φ t| * δ ≤ |F (t + δ) q - EFp| + 2 * |F t q - EF0| +
        |F (t - δ) q - EFm| + δ * (s * (φ (t + δ) - φ (t - δ))) := by
      rw [mul_comm]; by_cases hpos : 0 ≤ s * M t q - s * φ t
      · rw [abs_of_nonneg hpos]; exact h1
      · rw [abs_of_neg (not_le.mp hpos)]; simpa [neg_sub] using h2
    rw [abs_of_nonneg hs]
    exact ((le_div_iff₀ hδ).mpr habs_le).trans_eq (by rw [add_div, mul_div_cancel_left₀ _ hδ.ne'])
  have hDp_int := (hFp_int.sub (integrable_const EFp)).abs
  have hD0_int := (hF0_int.sub (integrable_const EF0)).abs
  have hDm_int := (hFm_int.sub (integrable_const EFm)).abs
  have hq_int := integral_mono (((hM_int t).sub (integrable_const (φ t))).abs.const_mul s)
    ((((hDp_int.add (hD0_int.const_mul 2)).add hDm_int).div_const δ).add (integrable_const _)) hpt_q
  rw [integral_const_mul] at hq_int
  have hRHS_eq :
      (∫ q, ((|F (t + δ) q - EFp| + 2 * |F t q - EF0| + |F (t - δ) q - EFm|) / δ +
          s * (φ (t + δ) - φ (t - δ))) ∂μ) =
        ((∫ q, |F (t + δ) q - EFp| ∂μ) + 2 * (∫ q, |F t q - EF0| ∂μ) +
          (∫ q, |F (t - δ) q - EFm| ∂μ)) / δ + s * (φ (t + δ) - φ (t - δ)) := by
    have h12 := hDp_int.add (hD0_int.const_mul 2)
    rw [integral_add (f := fun q ↦ (|F (t + δ) q - EFp| + 2 * |F t q - EF0| +
          |F (t - δ) q - EFm|) / δ) (g := fun _ ↦ s * (φ (t + δ) - φ (t - δ)))
        ((h12.add hDm_int).div_const δ) (integrable_const _),
      integral_div (f := fun q ↦ |F (t + δ) q - EFp| + 2 * |F t q - EF0| + |F (t - δ) q - EFm|) δ,
      integral_add (f := fun q ↦ |F (t + δ) q - EFp| + 2 * |F t q - EF0|)
        (g := fun q ↦ |F (t - δ) q - EFm|) h12 hDm_int,
      integral_add (f := fun q ↦ |F (t + δ) q - EFp|) (g := fun q ↦ 2 * |F t q - EF0|)
        hDp_int (hD0_int.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hb_p := (integral_abs_sub_integral_le_sqrt_variance' hvp.1).trans (Real.sqrt_le_sqrt hvp.2)
  have hb_0 := (integral_abs_sub_integral_le_sqrt_variance' hv0.1).trans (Real.sqrt_le_sqrt hv0.2)
  have hb_m := (integral_abs_sub_integral_le_sqrt_variance' hvm.1).trans (Real.sqrt_le_sqrt hvm.2)
  have hdiv_le : ((∫ q, |F (t + δ) q - EFp| ∂μ) + 2 * (∫ q, |F t q - EF0| ∂μ) +
      (∫ q, |F (t - δ) q - EFm| ∂μ)) / δ ≤ 4 * Real.sqrt V / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  exact hq_int.trans (hRHS_eq ▸ add_le_add hdiv_le le_rfl)

private lemma continuous_mean_and_fluc {T Ω : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (M : T → Ω → ℝ)
    (hM_cont : ∀ q, Continuous (fun u ↦ M u q)) (hM_meas : ∀ u, AEStronglyMeasurable (M u) μ)
    {B : Ω → ℝ} (hB : Integrable B μ) (hMB : ∀ u q, |M u q| ≤ B q) :
    Continuous (fun u ↦ ∫ q', M u q' ∂μ) ∧
      Continuous (fun u ↦ ∫ q, |M u q - ∫ q', M u q' ∂μ| ∂μ) ∧
      ∀ u, ∫ q, |M u q - ∫ q', M u q' ∂μ| ∂μ ≤ 2 * ∫ q', B q' ∂μ := by
  let φ : T → ℝ := fun u ↦ ∫ q', M u q' ∂μ
  have hM_int (u : T) : Integrable (M u) μ :=
    hB.mono' (hM_meas u) (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hMB u q)
  have hφ_cont : Continuous φ :=
    continuous_of_dominated hM_meas
      (fun u ↦ .of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hMB u q)
      hB (.of_forall hM_cont)
  have hE_bdd (u : T) : |φ u| ≤ ∫ q', B q' ∂μ := by
    have h1 : |φ u| ≤ ∫ q', |M u q'| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (M u)
    exact h1.trans (integral_mono (hM_int u).abs hB (hMB u))
  have hfluc_cont : Continuous (fun u ↦ ∫ q, |M u q - φ u| ∂μ) := by
    refine continuous_of_dominated
      (fun u ↦ continuous_abs.comp_aestronglyMeasurable
        ((hM_meas u).sub aestronglyMeasurable_const))
      (fun u ↦ .of_forall fun q ↦ ?_)
      (hB.add (integrable_const (∫ q', B q' ∂μ)))
      (.of_forall fun q ↦ ((hM_cont q).sub hφ_cont).abs)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add (hMB u q) (hE_bdd u))
  refine ⟨hφ_cont, hfluc_cont, fun u ↦ ?_⟩
  have h1 (q : Ω) : |M u q - φ u| ≤ B q + ∫ q', B q' ∂μ :=
    (abs_sub _ _).trans (add_le_add (hMB u q) (hE_bdd u))
  calc ∫ q, |M u q - φ u| ∂μ
      ≤ ∫ q, (B q + ∫ q', B q' ∂μ) ∂μ :=
        integral_mono ((hM_int u).sub (integrable_const _)).abs (hB.add (integrable_const _)) h1
    _ = 2 * ∫ q', B q' ∂μ := by
        rw [integral_add hB (integrable_const _), integral_const, probReal_univ, one_smul]; ring

private lemma integrable_uniformIcc_of_cont {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f (uniformIccMeasure a b) := by
  rw [uniformIccMeasure_def]
  exact (hf.continuousOn.integrableOn_Icc).smul_measure
    (ENNReal.inv_ne_top.mpr (by simpa [ENNReal.ofReal_eq_zero] using sub_pos.mpr hab))

/-- **Talagrand's convexity–Poincaré `L¹` fluctuation bound on `[a, b]`**: for a differentiable
log-partition-like family `t ↦ F(t, q)` with monotone derivative `s * M(t, q)` dominated by
`B ∈ L¹(μ)`, step size `δ > 0`, scale `s ≥ 0`, variance bound `V ≥ 0`, and mean bound `K`,
`s * ∫ t, E[|M(t) - E[M(t)]|] ∂μ_{[a, b]} ≤ 4 √V / δ + 4 δ s K / (b - a)`. -/
theorem talagrandConvexityPoincare_integral_abs_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F M : ℝ → Ω → ℝ) {a b δ s V K : ℝ} (hab : a < b) (hδ : 0 < δ) (hs : 0 ≤ s)
    (hderiv : ∀ r q, HasDerivAt (fun u ↦ F u q) (s * M r q) r)
    (hmono : ∀ q, Monotone (fun r ↦ M r q))
    (hM_cont : ∀ q, Continuous (fun r ↦ M r q))
    (hM_meas : ∀ r, AEStronglyMeasurable (M r) μ)
    {B : Ω → ℝ} (hB : Integrable B μ) (hMB : ∀ r q, |M r q| ≤ B q)
    (hF_var : ∀ r ∈ Set.Icc (a - δ) (b + δ), MemLp (F r) 2 μ ∧ variance (F r) μ ≤ V)
    (hφ_bnd : ∀ r ∈ Set.Icc (a - δ) (b + δ), |∫ q, M r q ∂μ| ≤ K) :
    s * ∫ t, ∫ q, |M t q - ∫ q', M t q' ∂μ| ∂μ ∂(uniformIccMeasure a b) ≤
      4 * Real.sqrt V / δ + 4 * δ * s * K / (b - a) := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  let φ : ℝ → ℝ := fun r ↦ ∫ q', M r q' ∂μ
  let fluc : ℝ → ℝ := fun t ↦ ∫ q, |M t q - φ t| ∂μ
  have hM_int (r : ℝ) : Integrable (M r) μ :=
    hB.mono' (hM_meas r) (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hMB r q)
  obtain ⟨hφ_cont, hfluc_cont, -⟩ := continuous_mean_and_fluc M hM_cont hM_meas hB hMB
  have hdiff_sub_cont : Continuous (fun t ↦ s * (φ (t + δ) - φ (t - δ))) :=
    continuous_const.mul ((hφ_cont.comp (continuous_id.add continuous_const)).sub
      (hφ_cont.comp (continuous_id.sub continuous_const)))
  have ht_mono := integral_mono_ae
    (integrable_uniformIcc_of_cont hab (f := fun t ↦ s * fluc t) (continuous_const.mul hfluc_cont))
    (integrable_uniformIcc_of_cont hab (f := fun t ↦ 4 * Real.sqrt V / δ +
      s * (φ (t + δ) - φ (t - δ))) (continuous_const.add hdiff_sub_cont))
    ((ae_uniformIccMeasure_mem a b).mono fun t ht ↦
      talagrandConvexityPoincare_pointwise F M hδ hs hderiv hmono hM_cont hM_int hF_var ht)
  rw [integral_const_mul (r := s) (f := fluc),
    integral_add (f := fun _ ↦ 4 * Real.sqrt V / δ) (g := fun t ↦ s * (φ (t + δ) - φ (t - δ)))
      (integrable_const _) (integrable_uniformIcc_of_cont hab hdiff_sub_cont),
    integral_const, probReal_univ, one_smul, integral_const_mul] at ht_mono
  have hφ_int_le : ∫ t, (φ (t + δ) - φ (t - δ)) ∂(uniformIccMeasure a b) ≤ 4 * δ * K / (b - a) := by
    rw [integral_uniformIccMeasure hab, intervalIntegral.integral_sub (f := fun t ↦ φ (t + δ))
        (g := fun t ↦ φ (t - δ))
        ((hφ_cont.comp (continuous_id.add continuous_const)).intervalIntegrable a b)
        ((hφ_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable a b),
      intervalIntegral.integral_comp_add_right φ δ,
      intervalIntegral.integral_comp_sub_right φ δ]
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) (a + δ) (b - δ))
      (hφ_cont.intervalIntegrable (μ := volume) (b - δ) (b + δ))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) (a - δ) (a + δ))
      (hφ_cont.intervalIntegrable (μ := volume) (a + δ) (b - δ))).symm
    rw [show (∫ r in (a + δ)..(b + δ), φ r) - (∫ r in (a - δ)..(b - δ), φ r) =
        (∫ r in (b - δ)..(b + δ), φ r) - (∫ r in (a - δ)..(a + δ), φ r) by
      rw [hsplit1, hsplit2]; ring]
    have hIb (c : ℝ) (hc : ∀ r ∈ Set.Icc (c - δ) (c + δ), |φ r| ≤ K) :
        |∫ r in (c - δ)..(c + δ), φ r| ≤ K * (2 * δ) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := c - δ) (b := c + δ)
        (C := K) (f := φ) fun r hr ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hr; rw [Real.norm_eq_abs]
        exact hc r ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simpa only [Real.norm_eq_abs, add_sub_sub_cancel, ← two_mul,
        abs_of_nonneg (by linarith : 0 ≤ 2 * δ)] using hle
    have hI2 := hIb b fun r hr ↦ hφ_bnd r ⟨by linarith [hr.1], hr.2⟩
    have hI1 := hIb a fun r hr ↦ hφ_bnd r ⟨hr.1, by linarith [hr.2]⟩
    have hnum : (∫ r in (b - δ)..(b + δ), φ r) - (∫ r in (a - δ)..(a + δ), φ r) ≤ 4 * δ * K := by
      linarith [(abs_le.mp hI2).2, (abs_le.mp hI1).1]
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    rw [le_div_iff₀ hba_pos]
    calc (b - a)⁻¹ * ((∫ r in (b - δ)..(b + δ), φ r) - ∫ r in (a - δ)..(a + δ), φ r) * (b - a)
        = (∫ r in (b - δ)..(b + δ), φ r) - ∫ r in (a - δ)..(a + δ), φ r := by
          field_simp [hba_pos.ne']
      _ ≤ 4 * δ * K := hnum
  exact ht_mono.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hφ_int_le hs).trans_eq (by ring)))

/-- Product-measure lift of `talagrandConvexityPoincare_integral_abs_sub_le` over `(ι → ℝ)` with
`u ~ μ_{[a, b]}^ι` along coordinate `p : ι`. -/
theorem talagrandConvexityPoincare_pi_integral_abs_sub_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (p : ι)
    (F M : (ι → ℝ) → Ω → ℝ) {a b δ s V K : ℝ} (hab : a < b) (hδ : 0 < δ) (hs : 0 ≤ s)
    (hderiv : ∀ u r q, HasDerivAt (fun t ↦ F (Function.update u p t) q)
      (s * M (Function.update u p r) q) r)
    (hmono : ∀ u q, Monotone (fun r ↦ M (Function.update u p r) q))
    (hM_cont : ∀ q, Continuous (fun u ↦ M u q))
    (hM_meas : ∀ u, AEStronglyMeasurable (M u) μ)
    {B : Ω → ℝ} (hB : Integrable B μ) (hMB : ∀ u q, |M u q| ≤ B q)
    (hF_var : ∀ u, (∀ j, u j ∈ Set.Icc a b) → ∀ r ∈ Set.Icc (a - δ) (b + δ),
      MemLp (F (Function.update u p r)) 2 μ ∧ variance (F (Function.update u p r)) μ ≤ V)
    (hφ_bnd : ∀ u, (∀ j, u j ∈ Set.Icc a b) → ∀ r ∈ Set.Icc (a - δ) (b + δ),
      |∫ q, M (Function.update u p r) q ∂μ| ≤ K) :
    s * ∫ u, ∫ q, |M u q - ∫ q', M u q' ∂μ| ∂μ
        ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b) ≤
      4 * Real.sqrt V / δ + 4 * δ * s * K / (b - a) := by
  have : IsProbabilityMeasure (uniformIccMeasure a b) := isProbabilityMeasure_uniformIccMeasure hab
  obtain ⟨-, hfluc_cont, hfluc_bnd⟩ := continuous_mean_and_fluc M hM_cont hM_meas hB hMB
  let fluc : (ι → ℝ) → ℝ := fun u ↦ ∫ q, |M u q - ∫ q', M u q' ∂μ| ∂μ
  have hfluc_int : Integrable fluc (Measure.pi fun _ : ι ↦ uniformIccMeasure a b) :=
    Integrable.of_bound hfluc_cont.aestronglyMeasurable (2 * ∫ q', B q' ∂μ)
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact hfluc_bnd u)
  have hupdate_cont (u : ι → ℝ) : Continuous (fun t : ℝ ↦ Function.update u p t) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j = p
    · subst hj; exact continuous_id.congr (fun t ↦ (Function.update_self j t u).symm)
    · exact continuous_const.congr (fun t ↦ (Function.update_of_ne hj t u).symm)
  have hinner_u (u : ι → ℝ) (hu : ∀ j : ι, u j ∈ Set.Icc a b) :
      s * ∫ t, fluc (Function.update u p t) ∂(uniformIccMeasure a b) ≤
        4 * Real.sqrt V / δ + 4 * δ * s * K / (b - a) :=
    talagrandConvexityPoincare_integral_abs_sub_le
      (fun r q ↦ F (Function.update u p r) q) (fun r q ↦ M (Function.update u p r) q)
      hab hδ hs (hderiv u) (hmono u)
      (fun q ↦ (hM_cont q).comp (hupdate_cont u)) (fun r ↦ hM_meas (Function.update u p r))
      hB (fun r q ↦ hMB (Function.update u p r) q) (hF_var u hu) (hφ_bnd u hu)
  have houter_int :
      Integrable (fun u : ι → ℝ ↦ ∫ t, fluc (Function.update u p t) ∂(uniformIccMeasure a b))
        (Measure.pi fun _ : ι ↦ uniformIccMeasure a b) :=
    ((measurePreserving_update_prod_pi
      (fun _ : ι ↦ uniformIccMeasure a b) p).integrable_comp_of_integrable
      hfluc_int).integral_prod_right
  have hpi_le := integral_mono_ae (houter_int.const_mul s) (integrable_const _)
    ((ae_pi_uniformIccMeasure_mem hab).mono hinner_u)
  rw [integral_const, probReal_univ, one_smul] at hpi_le
  have hrewrite :
      s * ∫ u, fluc u ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b) =
        ∫ u : ι → ℝ, s * ∫ t, fluc (Function.update u p t) ∂(uniformIccMeasure a b)
          ∂(Measure.pi fun _ : ι ↦ uniformIccMeasure a b) := by
    rw [integral_const_mul,
      ← integral_integral_update_pi (fun _ : ι ↦ uniformIccMeasure a b) p hfluc_int]
  rwa [hrewrite]

end GeneralTalagrandPoincare

section PSpinSpecializations

private lemma pspinPertHamiltonian_update_param_eq {N : ℕ} (s : ℝ) (u : Fin N → ℝ)
    (p : Fin N) (t : ℝ) (z : PertSpinIdx N N → ℝ) (σ : Fin N → Bool) :
    pertHamiltonian s (Function.update u p t) z σ =
      pertHamiltonian s (Function.update u p 0) z σ +
        (s * pertWeight p.1 * pertTermField p z σ) * t := by
  rw [pertHamiltonian_def, pertHamiltonian_def]
  have h1 : (∑ r : Fin N, pertWeight r.1 * Function.update u p t r * pertTermField r z σ) =
      pertWeight p.1 * t * pertTermField p z σ +
        ∑ r ∈ Finset.univ.erase p,
          pertWeight r.1 * Function.update u p t r * pertTermField r z σ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
  have h0 : (∑ r : Fin N, pertWeight r.1 * Function.update u p 0 r * pertTermField r z σ) =
      0 + ∑ r ∈ Finset.univ.erase p,
          pertWeight r.1 * Function.update u p 0 r * pertTermField r z σ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self,
      mul_zero, zero_mul]
  have her :
      (∑ r ∈ Finset.univ.erase p,
          pertWeight r.1 * Function.update u p t r * pertTermField r z σ) =
        ∑ r ∈ Finset.univ.erase p,
          pertWeight r.1 * Function.update u p 0 r * pertTermField r z σ :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr),
        Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [h1, h0, her]
  ring

private noncomputable def pspinRestWeights {N m : ℕ} {A : Type*} (w : A → ℝ) :
    (Fin (N + m) → Bool) × A → ℝ := fun x ↦ w x.2

private noncomputable def pspinBaseH {N m K : ℕ} (β_eff : ℕ → ℝ) {A : Type*}
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    (Fin (N + m) → Bool) × A → ℝ :=
  fun x ↦ canonHamiltonianK β_eff x.1 q.1 + F₀ x.1 x.2 +
    pertHamiltonian (pertScale N) (Function.update u p 0) q.2 (pertExtSpinRestr x.1)

private noncomputable def pspinPertG {N m K : ℕ} {A : Type*} (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    (Fin (N + m) → Bool) × A → ℝ :=
  fun x ↦ pertTermField p q.2 (pertExtSpinRestr x.1)

private lemma pspinRestWeights_sum_pos {A : Type*} [Fintype A] {w : A → ℝ} (hw1 : ∑ a : A, w a = 1)
    (N m : ℕ) :
    0 < ∑ x : (Fin (N + m) → Bool) × A, pspinRestWeights (N := N) (m := m) w x := by
  rw [Fintype.sum_prod_type]
  simp [pspinRestWeights, hw1]

private lemma perturbedGibbsPartition_pspinExt_eq {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N) (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    perturbedGibbsPartition (pspinRestWeights (N := N) (m := m) w) (pspinBaseH β_eff F₀ u p q)
        (pspinPertG (K := K) p q) (pertScale N * pertWeight p.1) t =
      pspinExtPartition N m K β_eff w F₀ (pertScale N) (Function.update u p t) q.1 q.2 := by
  rw [perturbedGibbsPartition_def, Fintype.sum_prod_type, pspinExtPartition_def]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [pspinRestWeights, pspinBaseH, pspinPertG]
  rw [pspinPertHamiltonian_update_param_eq (pertScale N) u p t]
  congr 1; exact congrArg Real.exp (by ring)

private lemma sum_perturbedGibbsWeight_pspinExt_eq {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N) (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) (t : ℝ)
    (σ : Fin (N + m) → Bool) :
    ∑ a : A, perturbedGibbsWeight (pspinRestWeights (N := N) (m := m) w)
        (pspinBaseH β_eff F₀ u p q) (pspinPertG (K := K) p q)
        (pertScale N * pertWeight p.1) t (σ, a) =
      pspinExtWeight β_eff w F₀ (pertScale N) (Function.update u p t) q.1 q.2 σ := by
  simp only [perturbedGibbsWeight_def, ← Finset.sum_div,
    perturbedGibbsPartition_pspinExt_eq, pspinExtWeight_def]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [pspinRestWeights, pspinBaseH, pspinPertG]
  rw [pspinPertHamiltonian_update_param_eq (pertScale N) u p t]
  congr 1; exact congrArg Real.exp (by ring)

private lemma perturbedGibbsMean_pspinExt_eq {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N) (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    perturbedGibbsMean (pspinRestWeights (N := N) (m := m) w) (pspinBaseH β_eff F₀ u p q)
        (pspinPertG (K := K) p q) (pertScale N * pertWeight p.1) t =
      pspinExtTermMean N m K β_eff w F₀ (Function.update u p t) p q := by
  rw [perturbedGibbsMean_def, Fintype.sum_prod_type, pspinExtTermMean_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp only [pspinPertG]; rw [← Finset.sum_mul, sum_perturbedGibbsWeight_pspinExt_eq]

private lemma perturbedGibbsVar_pspinExt_eq {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N) (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    perturbedGibbsVar (pspinRestWeights (N := N) (m := m) w) (pspinBaseH β_eff F₀ u p q)
        (pspinPertG (K := K) p q) (pertScale N * pertWeight p.1) t =
      pspinExtTermVar N m K β_eff w F₀ (Function.update u p t) p q := by
  rw [perturbedGibbsVar_def, Fintype.sum_prod_type, pspinExtTermVar_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [perturbedGibbsMean_pspinExt_eq]; dsimp only [pspinPertG]
  rw [← Finset.sum_mul, sum_perturbedGibbsWeight_pspinExt_eq]

/-- Pointwise derivative of `t ↦ pspinExtTermMean ... (Function.update u p t) p q` with
respect to `t`. -/
lemma hasDerivAt_pspinExtTermMean_update {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ pspinExtTermMean N m K β_eff w F₀ (Function.update u p s) p q)
      (pertScale N * pertWeight p.1 *
        pspinExtTermVar N m K β_eff w F₀ (Function.update u p t) p q)
      t := by
  have hd := hasDerivAt_perturbedGibbsMean (w := pspinRestWeights (N := N) (m := m) w)
    (fun x ↦ hw0 x.2) (pspinRestWeights_sum_pos hw1 N m) (pspinBaseH β_eff F₀ u p q)
    (pspinPertG (K := K) p q) (pertScale N * pertWeight p.1) t
  rw [perturbedGibbsVar_pspinExt_eq] at hd
  exact hd.congr_of_eventuallyEq (.of_forall fun s ↦
    (perturbedGibbsMean_pspinExt_eq β_eff w F₀ u p q s).symm)

/-- Monotonicity of `t ↦ pspinExtTermMean ... (Function.update u p t) p q` in `t`. -/
lemma monotone_pspinExtTermMean_update {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    Monotone (fun t ↦ pspinExtTermMean N m K β_eff w F₀ (Function.update u p t) p q) := by
  have hm := monotone_perturbedGibbsMean (w := pspinRestWeights (N := N) (m := m) w)
    (fun x ↦ hw0 x.2) (pspinRestWeights_sum_pos hw1 N m) (pspinBaseH β_eff F₀ u p q)
    (pspinPertG (K := K) p q) (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1))
  intro s t hst; simpa only [perturbedGibbsMean_pspinExt_eq] using hm hst

private lemma pspinPertTermField_abs_le_B {N m K : ℕ} (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) (σ : Fin N → Bool) :
    |pertTermField p q.2 σ| ≤
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩| := by
  rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]

private lemma memLp_pspinExtFieldBound (N m K : ℕ) (p : Fin N) :
    MemLp (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|)
      2 (pspinExtXZMeasure N m K) := by
  have hz_mem (α : Fin (p.1 + 1) → Fin N) :
      MemLp (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        |q.2 ⟨p, α⟩|) 2 (pspinExtXZMeasure N m K) := by
    have hz : MemLp (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|) 2 (pertCouplingMeasure N N) := by
      have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
      have h2 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm
      rw [pertCouplingMeasure_def]
      simpa [Function.comp_def, Real.norm_eq_abs] using h2.comp_measurePreserving hmp
    rw [pspinExtXZMeasure_def]; exact hz.comp_measurePreserving measurePreserving_snd
  have hsum := memLp_finsetSum' (Finset.univ : Finset (Fin (p.1 + 1) → Fin N)) fun α _ ↦ hz_mem α
  have hsum' :
      MemLp (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) 2 (pspinExtXZMeasure N m K) := by
    rw [show (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) =
        ∑ α : Fin (p.1 + 1) → Fin N, fun q ↦ |q.2 ⟨p, α⟩| by ext q; simp]
    exact hsum
  exact hsum'.const_mul _

private lemma continuous_pspinBaseH_u {N m K : ℕ} (β_eff : ℕ → ℝ) {A : Type*}
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) (x : (Fin (N + m) → Bool) × A) :
    Continuous (fun u : Fin N → ℝ ↦ pspinBaseH β_eff F₀ u p q x) := by
  simp only [pspinBaseH, pertHamiltonian_def]
  refine continuous_const.add (continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦ ?_))
  by_cases hr : r = p
  · subst hr; simp only [Function.update_self, mul_zero, zero_mul]; exact continuous_const
  · simp only [Function.update_of_ne hr]
    exact (continuous_const.mul (continuous_apply r)).mul continuous_const

private lemma aesm_pspinBaseH_q {N m K : ℕ} (β_eff : ℕ → ℝ) {A : Type*}
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (x : (Fin (N + m) → Bool) × A) :
    AEStronglyMeasurable (fun q ↦ pspinBaseH β_eff F₀ u p q x) (pspinExtXZMeasure N m K) := by
  refine Continuous.aestronglyMeasurable ?_
  simp only [pspinBaseH, canonHamiltonianK_def, pertHamiltonian_def]
  refine ((continuous_finsetSum Finset.univ fun idx _ ↦
      continuous_const.mul ((continuous_apply idx).comp continuous_fst)).add continuous_const).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
      continuous_const.mul ((continuous_pertTermField r (pertExtSpinRestr x.1)).comp
        continuous_snd)))

private lemma aesm_pspinPertG_q {N m K : ℕ} {A : Type*} (p : Fin N)
    (x : (Fin (N + m) → Bool) × A) :
    AEStronglyMeasurable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pspinPertG (K := K) p q x) (pspinExtXZMeasure N m K) :=
  ((continuous_pertTermField p (pertExtSpinRestr x.1)).comp continuous_snd).aestronglyMeasurable

private lemma abs_integral_overlap_pow_le_one {N m K : ℕ} (_hN : 1 ≤ N)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N) :
    |∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
        ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)| ≤ 1 := by
  have h1 : |∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
        ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)| ≤
      ∫ Q, |(Q (0, 1) : ℝ) ^ (p.1 + 1)|
        ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray) := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun Q : OverlapArray ↦ (Q (0, 1) : ℝ) ^ (p.1 + 1))
  refine h1.trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
    (integrable_const (1 : ℝ)) (.of_forall fun Q ↦ ?_)).trans_eq
    (by simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]))
  dsimp only; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (Q (0, 1)).2)

private lemma integral_pspinExtTermMean_update_sub_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N) :
    (∫ q, pspinExtTermMean N m K β_eff w F₀ (Function.update u p 2) p q
        ∂pspinExtXZMeasure N m K) -
      (∫ q, pspinExtTermMean N m K β_eff w F₀ (Function.update u p 1) p q
        ∂pspinExtXZMeasure N m K) ≤ 4 * (pertScale N * pertWeight p.1) := by
  rw [integral_pspinExtTermMean_eq hN m K β_eff w hw0 hw1 F₀ (Function.update u p 2) p,
    integral_pspinExtTermMean_eq hN m K β_eff w hw0 hw1 F₀ (Function.update u p 1) p,
    Function.update_self, Function.update_self]
  have h2 := abs_le.mp (abs_integral_overlap_pow_le_one (K := K) hN β_eff w hw0 hw1 F₀
    (Function.update u p 2) p)
  have h1 := abs_le.mp (abs_integral_overlap_pow_le_one (K := K) hN β_eff w hw0 hw1 F₀
    (Function.update u p 1) p)
  have hc : 0 ≤ pertScale N * pertWeight p.1 :=
    mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1)
  nlinarith

private lemma pertParamMeasure_eq_pi_uniform (N : ℕ) :
    pertParamMeasure N = Measure.pi fun _ : Fin N ↦ uniformIccMeasure 1 2 := by
  rw [pertParamMeasure_def]; congr 1; funext _; rw [uniformIccMeasure_def, pertUnifMeasure_def]
  norm_num

private lemma quenchedGibbsVar_pspinExt_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N) :
    ∫ u, ∫ q, perturbedGibbsVar (pspinRestWeights (N := N) (m := m) w)
        (pspinBaseH β_eff F₀ u p q) (pspinPertG (K := K) p q)
        (pertScale N * pertWeight p.1) (u p) ∂pspinExtXZMeasure N m K
      ∂(Measure.pi fun _ : Fin N ↦ uniformIccMeasure 1 2) ≤ 4 / (2 - 1 : ℝ) ∧
    ∫ u, ∫ q, Real.sqrt (perturbedGibbsVar (pspinRestWeights (N := N) (m := m) w)
        (pspinBaseH β_eff F₀ u p q) (pspinPertG (K := K) p q)
        (pertScale N * pertWeight p.1) (u p)) ∂pspinExtXZMeasure N m K
      ∂(Measure.pi fun _ : Fin N ↦ uniformIccMeasure 1 2) ≤ Real.sqrt (4 / (2 - 1 : ℝ)) := by
  have hc_pos : 0 < pertScale N * pertWeight p.1 :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
      (by change 0 < ((2 : ℝ) ^ (p.1 + 1))⁻¹; positivity)
  have hdiff : ∀ u, (∫ q, perturbedGibbsMean (pspinRestWeights (N := N) (m := m) w)
        (pspinBaseH β_eff F₀ u p q) (pspinPertG (K := K) p q)
        (pertScale N * pertWeight p.1) 2 ∂pspinExtXZMeasure N m K) -
      (∫ q, perturbedGibbsMean (pspinRestWeights (N := N) (m := m) w)
        (pspinBaseH β_eff F₀ u p q) (pspinPertG (K := K) p q)
        (pertScale N * pertWeight p.1) 1 ∂pspinExtXZMeasure N m K) ≤
      (pertScale N * pertWeight p.1) * 4 := fun u ↦ by
    simp_rw [perturbedGibbsMean_pspinExt_eq]
    exact (integral_pspinExtTermMean_update_sub_le hN m K β_eff w hw0 hw1 F₀ u p).trans_eq
      (by ring)
  refine ⟨quenchedGibbsVar_pi_integral_le p (w := pspinRestWeights (N := N) (m := m) w)
      (fun x ↦ hw0 x.2) (pspinRestWeights_sum_pos hw1 N m) (fun u q ↦ pspinBaseH β_eff F₀ u p q)
      (pspinPertG (K := K) p) (a := 1) (b := 2) (s := pertScale N * pertWeight p.1) (D := 4)
      (by norm_num) hc_pos (fun u t q x ↦ by simp only [pspinBaseH, Function.update_idem])
      (fun q x ↦ continuous_pspinBaseH_u β_eff F₀ p q x)
      (fun u x ↦ aesm_pspinBaseH_q β_eff F₀ u p x) (fun x ↦ aesm_pspinPertG_q p x)
      (memLp_pspinExtFieldBound N m K p)
      (fun q x ↦ pspinPertTermField_abs_le_B p q (pertExtSpinRestr x.1)) hdiff,
    quenchedGibbsVar_pi_sqrt_integral_le p (w := pspinRestWeights (N := N) (m := m) w)
      (fun x ↦ hw0 x.2) (pspinRestWeights_sum_pos hw1 N m) (fun u q ↦ pspinBaseH β_eff F₀ u p q)
      (pspinPertG (K := K) p) (a := 1) (b := 2) (s := pertScale N * pertWeight p.1) (D := 4)
      (by norm_num) hc_pos (fun u t q x ↦ by simp only [pspinBaseH, Function.update_idem])
      (fun q x ↦ continuous_pspinBaseH_u β_eff F₀ p q x)
      (fun u x ↦ aesm_pspinBaseH_q β_eff F₀ u p x) (fun x ↦ aesm_pspinPertG_q p x)
      (memLp_pspinExtFieldBound N m K p)
      (fun q x ↦ pspinPertTermField_abs_le_B p q (pertExtSpinRestr x.1)) hdiff⟩

/-- Uniform quenched Gibbs variance bound for `pspinExtTermVar`:
`∫ u, ∫ q, pspinExtTermVar ... ≤ 4`. -/
lemma integral_integral_pspinExtTermVar_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N) :
    ∫ u, ∫ q, pspinExtTermVar N m K β_eff w F₀ u p q ∂pspinExtXZMeasure N m K
      ∂pertParamMeasure N ≤ 4 := by
  have hmain := (quenchedGibbsVar_pspinExt_le hN m K β_eff w hw0 hw1 F₀ p).1
  rw [pertParamMeasure_eq_pi_uniform]
  have heq :
      (fun u ↦ ∫ q, pspinExtTermVar N m K β_eff w F₀ u p q ∂pspinExtXZMeasure N m K) =
        fun u ↦ ∫ q, perturbedGibbsVar (pspinRestWeights (N := N) (m := m) w)
          (pspinBaseH β_eff F₀ u p q) (pspinPertG (K := K) p q)
          (pertScale N * pertWeight p.1) (u p) ∂pspinExtXZMeasure N m K := by
    ext u; refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have h := perturbedGibbsVar_pspinExt_eq β_eff w F₀ u p q (u p)
    simpa [Function.update_eq_self] using h.symm
  rw [heq]; linarith

/-- Uniform quenched Gibbs standard-deviation bound for `pspinExtTermVar`:
`∫ u, ∫ q, √(pspinExtTermVar ...) ≤ 2`. -/
lemma integral_integral_sqrt_pspinExtTermVar_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N) :
    ∫ u, ∫ q, Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q)
      ∂pspinExtXZMeasure N m K ∂pertParamMeasure N ≤ 2 := by
  have hmain := (quenchedGibbsVar_pspinExt_le hN m K β_eff w hw0 hw1 F₀ p).2
  rw [pertParamMeasure_eq_pi_uniform]
  have heq :
      (fun u ↦ ∫ q, Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q)
          ∂pspinExtXZMeasure N m K) =
        fun u ↦ ∫ q, Real.sqrt (perturbedGibbsVar (pspinRestWeights (N := N) (m := m) w)
          (pspinBaseH β_eff F₀ u p q) (pspinPertG (K := K) p q)
          (pertScale N * pertWeight p.1) (u p)) ∂pspinExtXZMeasure N m K := by
    ext u; refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have h := perturbedGibbsVar_pspinExt_eq β_eff w F₀ u p q (u p)
    simpa [Function.update_eq_self] using congrArg Real.sqrt h.symm
  have h4 : Real.sqrt (4 / (2 - 1 : ℝ)) = 2 := by
    rw [show (4 / (2 - 1 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [heq]; linarith

private lemma hasDerivAt_logPspinExtPartition_update (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.log (pspinExtPartition N m K β_eff w F₀ (pertScale N)
        (Function.update u p s) q.1 q.2))
      (pertScale N * pertWeight p.1 *
        pspinExtTermMean N m K β_eff w F₀ (Function.update u p t) p q)
      t := by
  have hd := hasDerivAt_log_perturbedGibbsPartition (w := pspinRestWeights (N := N) (m := m) w)
    (fun x ↦ hw0 x.2) (pspinRestWeights_sum_pos hw1 N m) (pspinBaseH β_eff F₀ u p q)
    (pspinPertG (K := K) p q) (pertScale N * pertWeight p.1) t
  rw [perturbedGibbsMean_pspinExt_eq] at hd
  exact hd.congr_of_eventuallyEq (.of_forall fun s ↦
    congrArg Real.log (perturbedGibbsPartition_pspinExt_eq β_eff w F₀ u p q s).symm)

private lemma continuous_pspinExtWeight_u (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ)
    (gx : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) (σ : Fin (N + m) → Bool) :
    Continuous (fun u : Fin N → ℝ ↦ pspinExtWeight β_eff w F₀ s u gx z σ) := by
  have hnum (τ : Fin (N + m) → Bool) : Continuous (fun u : Fin N → ℝ ↦
      ∑ k : A, w k * Real.exp (canonHamiltonianK β_eff τ gx + F₀ τ k +
        pertHamiltonian s u z (pertExtSpinRestr τ))) := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
    refine Real.continuous_exp.comp (continuous_const.add ?_)
    simp_rw [pertHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
      (continuous_const.mul (continuous_apply q)).mul continuous_const)
  refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun u ↦ ?_
  exact (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u gx z).ne'

private lemma continuous_pspinExtTermMean_slice (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦ pspinExtTermMean N m K β_eff w F₀ u p q) := by
  simp_rw [pspinExtTermMean_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pspinExtWeight_u N m K β_eff w hw0 hw1 F₀ (pertScale N)
      q.1 q.2 σ).mul continuous_const

private lemma pspinExtTermMean_abs_le_B0 {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    |pspinExtTermMean N m K β_eff w F₀ u p q| ≤
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩| := by
  have h := abs_perturbedGibbsMean_le (w := pspinRestWeights (N := N) (m := m) w)
    (fun x ↦ hw0 x.2) (pspinRestWeights_sum_pos hw1 N m) (pspinBaseH β_eff F₀ u p q)
    (pspinPertG (K := K) p q) (pertScale N * pertWeight p.1) (u p)
    fun x ↦ pspinPertTermField_abs_le_B p q (pertExtSpinRestr x.1)
  rw [perturbedGibbsMean_pspinExt_eq, Function.update_eq_self] at h
  exact h

/-- Uniform Gaussian Poincaré `L¹` fluctuation bound for `pspinExtTermMean`:
`s_N λ_p ∫ u, E[|⟨G_p⟩_u - E[⟨G_p⟩_u]|] ≤ 4 √((2 Cβ + 3) N) N^{1/8} + 24 N^{-1/8} (s_N λ_p)^2`. -/
lemma integral_integral_abs_pspinExtTermMean_sub_le {N m K : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {Cβ : ℝ} {β_eff : ℕ → ℝ} (hβ : pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N) :
    pertScale N * pertWeight p.1 *
        ∫ u, ∫ q, |pspinExtTermMean N m K β_eff w F₀ u p q -
          ∫ q', pspinExtTermMean N m K β_eff w F₀ u p q' ∂pspinExtXZMeasure N m K|
          ∂pspinExtXZMeasure N m K ∂pertParamMeasure N ≤
      4 * Real.sqrt ((2 * Cβ + 3) * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * (pertScale N * pertWeight p.1) ^ 2 := by
  have hne : Nonempty A := by by_contra hem; rw [not_nonempty_iff] at hem; simp at hw1
  rcases hne with ⟨a₀⟩
  set c_p : ℝ := pertScale N * pertWeight p.1
  have hc_nn : 0 ≤ c_p := mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1)
  set ε : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 8)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hε_eq : ε = ((N : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
    dsimp [ε]; rw [neg_div, Real.rpow_neg hNpos.le]
  have hε_le_one : ε ≤ 1 := by
    have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    calc ε = ((N : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := hε_eq
      _ ≤ 1⁻¹ := inv_anti₀ zero_lt_one (Real.one_le_rpow h1 (by norm_num))
      _ = 1 := inv_one
  have hε_inv : ε⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 8) := by rw [hε_eq, inv_inv]
  have hφ_bnd (u : Fin N → ℝ) (_ : ∀ j, u j ∈ Set.Icc (1 : ℝ) 2)
      (r : ℝ) (hr : r ∈ Set.Icc (1 - ε) (2 + ε)) :
      |∫ q, pspinExtTermMean N m K β_eff w F₀ (Function.update u p r) p q
          ∂pspinExtXZMeasure N m K| ≤ 6 * c_p := by
    rw [integral_pspinExtTermMean_eq hN m K β_eff w hw0 hw1 F₀ (Function.update u p r) p,
      Function.update_self]
    have hint_bnd := abs_integral_overlap_pow_le_one (K := K) hN β_eff w hw0 hw1 F₀
      (Function.update u p r) p
    rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
    have hr_abs : |r| ≤ 3 :=
      abs_le.mpr ⟨by linarith [hr.1, hε_le_one], by linarith [hr.2, hε_le_one]⟩
    have h1_abs : |1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
        ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ (Function.update u p r) :
          Measure OverlapArray)| ≤ 2 :=
      (abs_sub _ _).trans (by rw [abs_one]; linarith)
    calc c_p * |r| * |1 - _| ≤ c_p * 3 * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_abs hc_nn) h1_abs (abs_nonneg _) (by positivity)
      _ = 6 * c_p := by ring
  have hmain := talagrandConvexityPoincare_pi_integral_abs_sub_le p
    (fun v q ↦ Real.log (pspinExtPartition N m K β_eff w F₀ (pertScale N) v q.1 q.2))
    (fun v q ↦ pspinExtTermMean N m K β_eff w F₀ v p q)
    (a := 1) (b := 2) (δ := ε) (s := c_p) (V := (2 * Cβ + 3) * (N : ℝ)) (K := 6 * c_p)
    (by norm_num) hε_pos hc_nn
    (fun u r q ↦ hasDerivAt_logPspinExtPartition_update N m K β_eff w hw0 hw1 F₀ u p q r)
    (fun u q ↦ monotone_pspinExtTermMean_update β_eff w hw0 hw1 F₀ u p q)
    (fun q ↦ continuous_pspinExtTermMean_slice N m K β_eff w hw0 hw1 F₀ p q)
    (fun u ↦ (continuous_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p).aestronglyMeasurable)
    ((memLp_pspinExtFieldBound N m K p).integrable one_le_two)
    (fun u q ↦ pspinExtTermMean_abs_le_B0 β_eff w hw0 hw1 F₀ u p q)
    (fun u hu r hr ↦ by
      refine @variance_logPspinExtPartition_le N m K hN hm Cβ β_eff hβ A _ ⟨a₀⟩
        w hw0 hw1 F₀ (Function.update u p r) fun j ↦ ?_
      by_cases hj : j = p
      · subst hj; rw [Function.update_self]
        exact abs_le.mpr ⟨by linarith [hr.1, hε_le_one], by linarith [hr.2, hε_le_one]⟩
      · rw [Function.update_of_ne hj]
        exact abs_le.mpr ⟨by linarith [(hu j).1], by linarith [(hu j).2]⟩)
    hφ_bnd
  rw [pertParamMeasure_eq_pi_uniform]
  calc c_p * ∫ u, ∫ q, |pspinExtTermMean N m K β_eff w F₀ u p q -
        ∫ q', pspinExtTermMean N m K β_eff w F₀ u p q' ∂pspinExtXZMeasure N m K|
        ∂pspinExtXZMeasure N m K ∂(Measure.pi fun _ : Fin N ↦ uniformIccMeasure 1 2)
      ≤ 4 * Real.sqrt ((2 * Cβ + 3) * (N : ℝ)) / ε + 4 * ε * c_p * (6 * c_p) / (2 - 1) := hmain
    _ = 4 * Real.sqrt ((2 * Cβ + 3) * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * (pertScale N * pertWeight p.1) ^ 2 := by
        rw [div_eq_mul_inv, hε_inv]; ring

end PSpinSpecializations

end PaperLib.ProbabilityTheory
