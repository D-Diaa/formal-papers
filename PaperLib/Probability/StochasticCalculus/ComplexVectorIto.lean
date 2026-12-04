module

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds

/-!
# Complex Vector-Valued Multi-Brownian Itô Processes

This module develops complex Euclidean-space-valued (`EuclideanSpace ℂ κ`) $L^2$ multi-Brownian
Itô processes on a filtered probability space $(\Omega, \mathcal{F}, P)$ driven by a finite
family of filtered real Brownian motions $(W^{(j)})_{j \in \iota}$:
$$d\psi_t = a_t\,dt + \sum_{j \in \iota} b^{(j)}_t\,dW^{(j)}_t, \qquad \psi_0 = \psi_0,$$
defined entrywise via the real and imaginary parts of each coordinate $k \in \kappa$. It establishes
coordinate projections, measurability, adaptedness, sample-path continuity, $L^2$-integrability,
initial-value agreement, closure under linear operations, deterministic matrix actions via
`Matrix.toEuclideanLin`, and inner-product testing against deterministic vectors.

## Main declarations

* `ProbabilityTheory.IsComplexVectorMultiItoProcess`,
  `ProbabilityTheory.isComplexVectorMultiItoProcess_def`,
  `ProbabilityTheory.isComplexVectorMultiItoProcess_iff`
* `ProbabilityTheory.IsComplexVectorMultiItoProcess.re_isMultiItoProcess`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.im_isMultiItoProcess`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.stronglyMeasurable_init`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.stronglyAdapted`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.ae_continuous`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.memLp_init`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.memLp`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.zero_ae_eq`
* `ProbabilityTheory.IsComplexVectorMultiItoProcess.zero`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.const`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.add`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.neg`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.sub`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.smul`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.toEuclideanLin_mul`,
  `ProbabilityTheory.IsComplexVectorMultiItoProcess.inner_const`
* `ProbabilityTheory.exists_complexVectorMultiItoProcess_witnesses`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology ComplexOrder Matrix InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Private scalar Itô and measurability helpers -/

section Helpers

private lemma isMultiItoProcess_zero {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    IsMultiItoProcess ℱ W P hW 0 0 0 0 := by
  have hbi0 : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hpred0 : IsStronglyPredictable ℱ (0 : ℝ≥0 → Ω → ℝ) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_zero)
      fun _ ↦ continuous_const
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_zero, MemLp.zero, hpred0,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ MemLp.zero, hbi0, fun _ ↦ hbi0, fun t ↦ ?_⟩
  have hito (j : ι) := ((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hito] with ω hω
  simp [Finset.sum_eq_zero fun j _ ↦ hω j]

private lemma isMultiItoProcess_const {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (c : ℝ) :
    IsMultiItoProcess ℱ W P hW (fun _ _ ↦ c) (fun _ ↦ c) 0 0 := by
  have hbi0 : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hpred_c : IsStronglyPredictable ℱ (fun _ _ ↦ c) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const c, hpred_c,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const c, hbi0, fun _ ↦ hbi0, fun t ↦ ?_⟩
  have hito (j : ι) := ((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hito] with ω hω
  simp [Finset.sum_eq_zero fun j _ ↦ hω j]

private lemma isMultiItoProcess_linearComb {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {Y Z : ℝ≥0 → Ω → ℝ} {Y₀ Z₀ : Ω → ℝ} {aY aZ : ℝ≥0 → Ω → ℝ} {dY dZ : ι → ℝ≥0 → Ω → ℝ}
    (hY : IsMultiItoProcess ℱ W P hW Y Y₀ aY dY)
    (hZ : IsMultiItoProcess ℱ W P hW Z Z₀ aZ dZ) (α β : ℝ) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ α * Y t ω + β * Z t ω) (fun ω ↦ α * Y₀ ω + β * Z₀ ω)
      (fun s ω ↦ α * aY s ω + β * aZ s ω) (fun j s ω ↦ α * dY j s ω + β * dZ j s ω) := by
  rw [isMultiItoProcess_iff]
  refine ⟨(hY.stronglyMeasurable_init.const_mul α).add (hZ.stronglyMeasurable_init.const_mul β),
    (hY.memLp_init.const_mul α).add (hZ.memLp_init.const_mul β),
    (hY.isStronglyPredictable_X.const_mul α).add (hZ.isStronglyPredictable_X.const_mul β),
    ?_, fun t ↦ ((hY.memLp_X t).const_mul α).add ((hZ.memLp_X t).const_mul β),
    (hY.brownianIntegrable_drift.const_mul α).add (hZ.brownianIntegrable_drift.const_mul β),
    fun j ↦ ((hY.brownianIntegrable_diff j).const_mul α).add
      ((hZ.brownianIntegrable_diff j).const_mul β), fun t ↦ ?_⟩
  · filter_upwards [hY.ae_continuous_X, hZ.ae_continuous_X] with ω hcY hcZ
    exact (continuous_const.mul hcY).add (continuous_const.mul hcZ)
  · have haY_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ aY s ω) (Set.Ioc 0 t) nnvolume := by
      filter_upwards [((hY.brownianIntegrable_drift.memLp_timeMeasure t).integrable
        one_le_two).prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    have haZ_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ aZ s ω) (Set.Ioc 0 t) nnvolume := by
      filter_upwards [((hZ.brownianIntegrable_drift.memLp_timeMeasure t).integrable
        one_le_two).prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    have hito_lin (j : ι) :
        (hW j).itoIntegral (fun s ω ↦ α * dY j s ω + β * dZ j s ω) t =ᵐ[P]
          fun ω ↦ α * (hW j).itoIntegral (dY j) t ω + β * (hW j).itoIntegral (dZ j) t ω := by
      have hadd := ((hW j).itoIntegral_add_indist (hW_cont j)
        ((hY.brownianIntegrable_diff j).const_mul α)
        ((hZ.brownianIntegrable_diff j).const_mul β)).ae_eq_eval t
      have hmY := ((hW j).itoIntegral_const_mul_indist (hW_cont j)
        (hY.brownianIntegrable_diff j) α).ae_eq_eval t
      have hmZ := ((hW j).itoIntegral_const_mul_indist (hW_cont j)
        (hZ.brownianIntegrable_diff j) β).ae_eq_eval t
      filter_upwards [hadd, hmY, hmZ] with ω h1 h2 h3
      exact h1.trans (by simp only [Pi.add_apply, h2, h3])
    filter_upwards [hY.ae_eq t, hZ.ae_eq t, haY_int, haZ_int,
      ae_all_iff.mpr hito_lin] with ω hYt hZt hiY hiZ hito
    have hInt : ∫ s in Set.Ioc 0 t, (α * aY s ω + β * aZ s ω) ∂nnvolume =
        α * (∫ s in Set.Ioc 0 t, aY s ω ∂nnvolume) +
          β * (∫ s in Set.Ioc 0 t, aZ s ω ∂nnvolume) := by
      rw [integral_add (hiY.const_mul α) (hiZ.const_mul β), integral_const_mul, integral_const_mul]
    have hSum : (∑ j : ι, (hW j).itoIntegral (fun s ω' ↦ α * dY j s ω' + β * dZ j s ω') t ω) =
        α * (∑ j : ι, (hW j).itoIntegral (dY j) t ω) +
          β * (∑ j : ι, (hW j).itoIntegral (dZ j) t ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hito j
    rw [hYt, hZt, hInt, hSum]; ring

private lemma isMultiItoProcess_finsetSum {Ω ι α : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (s : Finset α) {X : α → ℝ≥0 → Ω → ℝ} {X₀ : α → Ω → ℝ} {a : α → ℝ≥0 → Ω → ℝ}
    {b : α → ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i ∈ s, IsMultiItoProcess ℱ W P hW (X i) (X₀ i) (a i) (b i)) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ ∑ i ∈ s, X i t ω) (fun ω ↦ ∑ i ∈ s, X₀ i ω)
      (fun u ω ↦ ∑ i ∈ s, a i u ω) (fun j u ω ↦ ∑ i ∈ s, b i j u ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := isMultiItoProcess_zero (hW := hW) hW_cont
    simp only [Finset.sum_empty]
    exact hz
  | @insert k s hk ih =>
    simpa only [Finset.sum_insert hk, one_mul] using isMultiItoProcess_linearComb hW_cont
      (hX k (Finset.mem_insert_self k s)) (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)) 1 1

private lemma stronglyMeasurable_euclideanSpace_iff {α κ : Type*} [Finite κ]
    {mα : MeasurableSpace α} {f : α → EuclideanSpace ℂ κ} :
    StronglyMeasurable[mα] f ↔
      ∀ k : κ, StronglyMeasurable[mα] (fun x ↦ (f x k).re) ∧
        StronglyMeasurable[mα] (fun x ↦ (f x k).im) := by
  constructor
  · intro hf k
    have hk : StronglyMeasurable[mα] (fun x ↦ f x k) :=
      ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : κ ↦ ℂ))).comp_stronglyMeasurable
        hf
    exact ⟨Complex.continuous_re.comp_stronglyMeasurable hk,
      Complex.continuous_im.comp_stronglyMeasurable hk⟩
  · intro h
    let _ : MeasurableSpace α := mα
    have hmeas : Measurable (fun x k ↦ f x k) :=
      Measurable.of_eval fun k ↦ by
        have heq : (fun x ↦ f x k) = fun x ↦
            ((f x k).re : ℂ) + ((f x k).im : ℂ) * Complex.I := by
          ext x; exact (Complex.re_add_im (f x k)).symm
        rw [heq]
        exact (Complex.continuous_ofReal.measurable.comp (h k).1.measurable).add
          ((Complex.continuous_ofReal.measurable.comp (h k).2.measurable).mul measurable_const)
    have hsm : StronglyMeasurable[mα] (fun x ↦ WithLp.toLp 2 (WithLp.ofLp (f x))) :=
      (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℂ)).comp_stronglyMeasurable hmeas.stronglyMeasurable
    exact hsm

private lemma continuous_euclideanSpace_iff {κ : Type*} {f : ℝ≥0 → EuclideanSpace ℂ κ} :
    Continuous f ↔
      ∀ k : κ, Continuous (fun t ↦ (f t k).re) ∧ Continuous (fun t ↦ (f t k).im) := by
  constructor
  · intro hf k
    have hk : Continuous (fun t ↦ f t k) :=
      (continuous_apply k).comp ((PiLp.continuous_ofLp 2 (fun _ : κ ↦ ℂ)).comp hf)
    exact ⟨Complex.continuous_re.comp hk, Complex.continuous_im.comp hk⟩
  · intro h
    have hpi : Continuous (fun t k ↦ f t k) := continuous_pi fun k ↦ by
      have heq : (fun t ↦ f t k) = fun t ↦
          ((f t k).re : ℂ) + ((f t k).im : ℂ) * Complex.I := by
        ext t; exact (Complex.re_add_im (f t k)).symm
      rw [heq]
      exact (Complex.continuous_ofReal.comp (h k).1).add
        ((Complex.continuous_ofReal.comp (h k).2).mul continuous_const)
    exact (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℂ)).comp hpi

end Helpers

/-! ### 2. Complex Vector-Valued Multi-Brownian Itô Processes -/

section ComplexVectorMultiIto

variable {Ω ι κ : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- A `EuclideanSpace ℂ κ`-valued process `ψ` on `(Ω, ℱ, P)` driven by `(W j)_{j ∈ ι}` is an
$L^2$ complex vector multi-Brownian Itô process with initial value `ψ₀`, drift `a`, and diffusions
`b j` when every coordinate `(ψ · · k)` has real and imaginary parts that are scalar
`IsMultiItoProcess` processes. -/
@[expose] def IsComplexVectorMultiItoProcess (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (ψ : ℝ≥0 → Ω → EuclideanSpace ℂ κ) (ψ₀ : Ω → EuclideanSpace ℂ κ)
    (a : ℝ≥0 → Ω → EuclideanSpace ℂ κ) (b : ι → ℝ≥0 → Ω → EuclideanSpace ℂ κ) : Prop :=
  ∀ k : κ,
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ψ t ω k).re) (fun ω ↦ (ψ₀ ω k).re)
      (fun s ω ↦ (a s ω k).re) (fun j s ω ↦ (b j s ω k).re) ∧
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ψ t ω k).im) (fun ω ↦ (ψ₀ ω k).im)
      (fun s ω ↦ (a s ω k).im) (fun j s ω ↦ (b j s ω k).im)

/-- Definitional unfolding of `ProbabilityTheory.IsComplexVectorMultiItoProcess`. -/
theorem isComplexVectorMultiItoProcess_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (ψ : ℝ≥0 → Ω → EuclideanSpace ℂ κ) (ψ₀ : Ω → EuclideanSpace ℂ κ)
    (a : ℝ≥0 → Ω → EuclideanSpace ℂ κ) (b : ι → ℝ≥0 → Ω → EuclideanSpace ℂ κ) :
    IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b =
      (∀ k : κ,
        IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ψ t ω k).re) (fun ω ↦ (ψ₀ ω k).re)
          (fun s ω ↦ (a s ω k).re) (fun j s ω ↦ (b j s ω k).re) ∧
        IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ψ t ω k).im) (fun ω ↦ (ψ₀ ω k).im)
          (fun s ω ↦ (a s ω k).im) (fun j s ω ↦ (b j s ω k).im)) := by rfl

/-- Coordinatewise `IsMultiItoProcess` characterization of `IsComplexVectorMultiItoProcess`. -/
theorem isComplexVectorMultiItoProcess_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {ψ : ℝ≥0 → Ω → EuclideanSpace ℂ κ} {ψ₀ : Ω → EuclideanSpace ℂ κ}
    {a : ℝ≥0 → Ω → EuclideanSpace ℂ κ} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℂ κ} :
    IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b ↔
      ∀ k : κ,
        IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ψ t ω k).re) (fun ω ↦ (ψ₀ ω k).re)
          (fun s ω ↦ (a s ω k).re) (fun j s ω ↦ (b j s ω k).re) ∧
        IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ψ t ω k).im) (fun ω ↦ (ψ₀ ω k).im)
          (fun s ω ↦ (a s ω k).im) (fun j s ω ↦ (b j s ω k).im) := by rfl

section ProjectionsAndRegularity

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {ψ φ : ℝ≥0 → Ω → EuclideanSpace ℂ κ} {ψ₀ φ₀ : Ω → EuclideanSpace ℂ κ}
  {a c : ℝ≥0 → Ω → EuclideanSpace ℂ κ} {b d : ι → ℝ≥0 → Ω → EuclideanSpace ℂ κ}

/-- Real-part scalar `IsMultiItoProcess` projection at coordinate `k`. -/
theorem IsComplexVectorMultiItoProcess.re_isMultiItoProcess
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) (k : κ) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ψ t ω k).re) (fun ω ↦ (ψ₀ ω k).re)
      (fun s ω ↦ (a s ω k).re) (fun j s ω ↦ (b j s ω k).re) := (hψ k).1

/-- Imaginary-part scalar `IsMultiItoProcess` projection at coordinate `k`. -/
theorem IsComplexVectorMultiItoProcess.im_isMultiItoProcess
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) (k : κ) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ψ t ω k).im) (fun ω ↦ (ψ₀ ω k).im)
      (fun s ω ↦ (a s ω k).im) (fun j s ω ↦ (b j s ω k).im) := (hψ k).2

/-- The initial value of a complex vector multi-Brownian Itô process is strongly
`ℱ 0`-measurable. -/
theorem IsComplexVectorMultiItoProcess.stronglyMeasurable_init [Finite κ]
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) :
    StronglyMeasurable[ℱ 0] ψ₀ :=
  stronglyMeasurable_euclideanSpace_iff.mpr fun k ↦
    ⟨(hψ.re_isMultiItoProcess k).stronglyMeasurable_init,
     (hψ.im_isMultiItoProcess k).stronglyMeasurable_init⟩

/-- A complex vector multi-Brownian Itô process is strongly `ℱ`-adapted. -/
theorem IsComplexVectorMultiItoProcess.stronglyAdapted [Finite κ]
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) : StronglyAdapted ℱ ψ := fun t ↦
  stronglyMeasurable_euclideanSpace_iff.mpr fun k ↦
    ⟨(hψ.re_isMultiItoProcess k).isStronglyPredictable_X.stronglyAdapted t,
     (hψ.im_isMultiItoProcess k).isStronglyPredictable_X.stronglyAdapted t⟩

/-- Sample paths of a complex vector multi-Brownian Itô process are `P`-almost surely
continuous. -/
theorem IsComplexVectorMultiItoProcess.ae_continuous [Countable κ]
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ ψ t ω) := by
  have hre : ∀ᵐ ω ∂P, ∀ k : κ, Continuous (fun t ↦ (ψ t ω k).re) :=
    ae_all_iff.mpr fun k ↦ (hψ.re_isMultiItoProcess k).ae_continuous_X
  have him : ∀ᵐ ω ∂P, ∀ k : κ, Continuous (fun t ↦ (ψ t ω k).im) :=
    ae_all_iff.mpr fun k ↦ (hψ.im_isMultiItoProcess k).ae_continuous_X
  filter_upwards [hre, him] with ω hωre hωim
  exact continuous_euclideanSpace_iff.mpr fun k ↦ ⟨hωre k, hωim k⟩

/-- The initial value of a complex vector multi-Brownian Itô process belongs to `L²(P)`. -/
theorem IsComplexVectorMultiItoProcess.memLp_init [Fintype κ]
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) : MemLp ψ₀ 2 P := by
  refine memLp_piLp_iff.mpr fun k ↦ ?_
  have hre : MemLp (fun ω ↦ ((ψ₀ ω k).re : ℂ)) 2 P :=
    Complex.ofRealCLM.comp_memLp' (hψ.re_isMultiItoProcess k).memLp_init
  have him : MemLp (fun ω ↦ ((ψ₀ ω k).im : ℂ) * Complex.I) 2 P :=
    (Complex.ofRealCLM.comp_memLp' (hψ.im_isMultiItoProcess k).memLp_init).mul_const Complex.I
  have heq : (fun ω ↦ ψ₀ ω k) =
      (fun ω ↦ ((ψ₀ ω k).re : ℂ)) + fun ω ↦ ((ψ₀ ω k).im : ℂ) * Complex.I := by
    ext ω; exact (Complex.re_add_im (ψ₀ ω k)).symm
  rw [heq]
  exact hre.add him

/-- At every time `t`, a complex vector multi-Brownian Itô process belongs to `L²(P)`. -/
theorem IsComplexVectorMultiItoProcess.memLp [Fintype κ]
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) (t : ℝ≥0) : MemLp (ψ t) 2 P := by
  refine memLp_piLp_iff.mpr fun k ↦ ?_
  have hre : MemLp (fun ω ↦ ((ψ t ω k).re : ℂ)) 2 P :=
    Complex.ofRealCLM.comp_memLp' ((hψ.re_isMultiItoProcess k).memLp_X t)
  have him : MemLp (fun ω ↦ ((ψ t ω k).im : ℂ) * Complex.I) 2 P :=
    (Complex.ofRealCLM.comp_memLp' ((hψ.im_isMultiItoProcess k).memLp_X t)).mul_const Complex.I
  have heq : (fun ω ↦ ψ t ω k) =
      (fun ω ↦ ((ψ t ω k).re : ℂ)) + fun ω ↦ ((ψ t ω k).im : ℂ) * Complex.I := by
    ext ω; exact (Complex.re_add_im (ψ t ω k)).symm
  rw [heq]
  exact hre.add him

/-- At time `0`, a complex vector multi-Brownian Itô process agrees `P`-almost everywhere with
`ψ₀`. -/
theorem IsComplexVectorMultiItoProcess.zero_ae_eq [Countable κ]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) : ψ 0 =ᵐ[P] ψ₀ := by
  have hre : ∀ᵐ ω ∂P, ∀ k : κ, (ψ 0 ω k).re = (ψ₀ ω k).re :=
    ae_all_iff.mpr fun k ↦ (hψ.re_isMultiItoProcess k).zero_ae_eq hW_cont
  have him : ∀ᵐ ω ∂P, ∀ k : κ, (ψ 0 ω k).im = (ψ₀ ω k).im :=
    ae_all_iff.mpr fun k ↦ (hψ.im_isMultiItoProcess k).zero_ae_eq hW_cont
  filter_upwards [hre, him] with ω hωre hωim
  ext k; exact Complex.ext (hωre k) (hωim k)

end ProjectionsAndRegularity

section Closure

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {ψ φ : ℝ≥0 → Ω → EuclideanSpace ℂ κ} {ψ₀ φ₀ : Ω → EuclideanSpace ℂ κ}
  {a c : ℝ≥0 → Ω → EuclideanSpace ℂ κ} {b d : ι → ℝ≥0 → Ω → EuclideanSpace ℂ κ}

/-- The zero complex vector process is a complex vector multi-Brownian Itô process. -/
theorem IsComplexVectorMultiItoProcess.zero
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    IsComplexVectorMultiItoProcess ℱ W P hW (0 : ℝ≥0 → Ω → EuclideanSpace ℂ κ) 0 0 0 := fun _ ↦ by
  simpa only [Pi.zero_apply, PiLp.zero_apply, Complex.zero_re, Complex.zero_im] using
    ⟨isMultiItoProcess_zero hW_cont, isMultiItoProcess_zero hW_cont⟩

/-- Any deterministic constant vector `v` defines a complex vector multi-Brownian Itô process. -/
theorem IsComplexVectorMultiItoProcess.const
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (v : EuclideanSpace ℂ κ) :
    IsComplexVectorMultiItoProcess ℱ W P hW (fun _ _ ↦ v) (fun _ ↦ v) 0 0 := fun k ↦ by
  simpa only [Pi.zero_apply, PiLp.zero_apply, Complex.zero_re, Complex.zero_im] using
    ⟨isMultiItoProcess_const hW_cont (v k).re, isMultiItoProcess_const hW_cont (v k).im⟩

/-- Closure of `IsComplexVectorMultiItoProcess` under addition. -/
theorem IsComplexVectorMultiItoProcess.add
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b)
    (hφ : IsComplexVectorMultiItoProcess ℱ W P hW φ φ₀ c d) :
    IsComplexVectorMultiItoProcess ℱ W P hW (ψ + φ) (ψ₀ + φ₀) (a + c) (b + d) := fun k ↦ by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.add_apply, PiLp.add_apply, Complex.add_re, one_mul] using
      isMultiItoProcess_linearComb hW_cont (hψ.re_isMultiItoProcess k)
        (hφ.re_isMultiItoProcess k) 1 1
  · simpa only [Pi.add_apply, PiLp.add_apply, Complex.add_im, one_mul] using
      isMultiItoProcess_linearComb hW_cont (hψ.im_isMultiItoProcess k)
        (hφ.im_isMultiItoProcess k) 1 1

/-- Closure of `IsComplexVectorMultiItoProcess` under negation. -/
theorem IsComplexVectorMultiItoProcess.neg
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) :
    IsComplexVectorMultiItoProcess ℱ W P hW (-ψ) (-ψ₀) (-a) (-b) := fun k ↦ by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.neg_apply, PiLp.neg_apply, Complex.neg_re, neg_one_mul, zero_mul, add_zero]
      using isMultiItoProcess_linearComb hW_cont (hψ.re_isMultiItoProcess k)
        (hψ.re_isMultiItoProcess k) (-1) 0
  · simpa only [Pi.neg_apply, PiLp.neg_apply, Complex.neg_im, neg_one_mul, zero_mul, add_zero]
      using isMultiItoProcess_linearComb hW_cont (hψ.im_isMultiItoProcess k)
        (hψ.im_isMultiItoProcess k) (-1) 0

/-- Closure of `IsComplexVectorMultiItoProcess` under subtraction. -/
theorem IsComplexVectorMultiItoProcess.sub
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b)
    (hφ : IsComplexVectorMultiItoProcess ℱ W P hW φ φ₀ c d) :
    IsComplexVectorMultiItoProcess ℱ W P hW (ψ - φ) (ψ₀ - φ₀) (a - c) (b - d) := by
  simpa only [sub_eq_add_neg] using hψ.add hW_cont (hφ.neg hW_cont)

/-- Closure of `IsComplexVectorMultiItoProcess` under complex scalar multiplication. -/
theorem IsComplexVectorMultiItoProcess.smul
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) (z : ℂ) :
    IsComplexVectorMultiItoProcess ℱ W P hW (z • ψ) (z • ψ₀) (z • a) (fun j ↦ z • b j) :=
  fun k ↦ by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_re, neg_mul,
      ← sub_eq_add_neg] using
      isMultiItoProcess_linearComb hW_cont (hψ.re_isMultiItoProcess k)
        (hψ.im_isMultiItoProcess k) z.re (-z.im)
  · simpa only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_im] using
      isMultiItoProcess_linearComb hW_cont (hψ.im_isMultiItoProcess k)
        (hψ.re_isMultiItoProcess k) z.re z.im

/-- Closure of `IsComplexVectorMultiItoProcess` under deterministic matrix action
`M.toEuclideanLin`. -/
theorem IsComplexVectorMultiItoProcess.toEuclideanLin_mul [Fintype κ] [DecidableEq κ]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) (M : Matrix κ κ ℂ) :
    IsComplexVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ M.toEuclideanLin (ψ t ω)) (fun ω ↦ M.toEuclideanLin (ψ₀ ω))
      (fun s ω ↦ M.toEuclideanLin (a s ω)) (fun j s ω ↦ M.toEuclideanLin (b j s ω)) := by
  intro r
  have hcoord (x : EuclideanSpace ℂ κ) :
      M.toEuclideanLin x r = ∑ k : κ, M r k * x k := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hterm_re : ∀ k ∈ (Finset.univ : Finset κ),
      IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (M r k * ψ t ω k).re) (fun ω ↦ (M r k * ψ₀ ω k).re)
        (fun s ω ↦ (M r k * a s ω k).re) (fun j s ω ↦ (M r k * b j s ω k).re) := fun k _ ↦ by
    simpa only [Complex.mul_re, neg_mul, ← sub_eq_add_neg] using
      isMultiItoProcess_linearComb hW_cont (hψ.re_isMultiItoProcess k)
        (hψ.im_isMultiItoProcess k) (M r k).re (-(M r k).im)
  have hterm_im : ∀ k ∈ (Finset.univ : Finset κ),
      IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (M r k * ψ t ω k).im) (fun ω ↦ (M r k * ψ₀ ω k).im)
        (fun s ω ↦ (M r k * a s ω k).im) (fun j s ω ↦ (M r k * b j s ω k).im) := fun k _ ↦ by
    simpa only [Complex.mul_im] using
      isMultiItoProcess_linearComb hW_cont (hψ.im_isMultiItoProcess k)
        (hψ.re_isMultiItoProcess k) (M r k).re (M r k).im
  refine ⟨?_, ?_⟩
  · simpa only [hcoord, Complex.re_sum] using
      isMultiItoProcess_finsetSum hW_cont (Finset.univ : Finset κ) hterm_re
  · simpa only [hcoord, Complex.im_sum] using
      isMultiItoProcess_finsetSum hW_cont (Finset.univ : Finset κ) hterm_im

/-- Testing a complex vector multi-Brownian Itô process against a deterministic vector `v` via
the complex inner product `⟪v, ·⟫_ℂ` produces scalar `IsMultiItoProcess` processes for both real
and imaginary parts. -/
theorem IsComplexVectorMultiItoProcess.inner_const [Fintype κ]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b) (v : EuclideanSpace ℂ κ) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ (⟪v, ψ t ω⟫_ℂ : ℂ).re) (fun ω ↦ (⟪v, ψ₀ ω⟫_ℂ : ℂ).re)
      (fun s ω ↦ (⟪v, a s ω⟫_ℂ : ℂ).re) (fun j s ω ↦ (⟪v, b j s ω⟫_ℂ : ℂ).re) ∧
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ (⟪v, ψ t ω⟫_ℂ : ℂ).im) (fun ω ↦ (⟪v, ψ₀ ω⟫_ℂ : ℂ).im)
      (fun s ω ↦ (⟪v, a s ω⟫_ℂ : ℂ).im) (fun j s ω ↦ (⟪v, b j s ω⟫_ℂ : ℂ).im) := by
  have hinner (x : EuclideanSpace ℂ κ) :
      ⟪v, x⟫_ℂ = ∑ k : κ, (starRingEnd ℂ (v k)) * x k := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hterm_re : ∀ k ∈ (Finset.univ : Finset κ),
      IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (starRingEnd ℂ (v k) * ψ t ω k).re)
        (fun ω ↦ (starRingEnd ℂ (v k) * ψ₀ ω k).re)
        (fun s ω ↦ (starRingEnd ℂ (v k) * a s ω k).re)
        (fun j s ω ↦ (starRingEnd ℂ (v k) * b j s ω k).re) := fun k _ ↦ by
    simpa only [Complex.mul_re, neg_mul, ← sub_eq_add_neg] using
      isMultiItoProcess_linearComb hW_cont (hψ.re_isMultiItoProcess k)
        (hψ.im_isMultiItoProcess k) (starRingEnd ℂ (v k)).re (-(starRingEnd ℂ (v k)).im)
  have hterm_im : ∀ k ∈ (Finset.univ : Finset κ),
      IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ (starRingEnd ℂ (v k) * ψ t ω k).im)
        (fun ω ↦ (starRingEnd ℂ (v k) * ψ₀ ω k).im)
        (fun s ω ↦ (starRingEnd ℂ (v k) * a s ω k).im)
        (fun j s ω ↦ (starRingEnd ℂ (v k) * b j s ω k).im) := fun k _ ↦ by
    simpa only [Complex.mul_im] using
      isMultiItoProcess_linearComb hW_cont (hψ.im_isMultiItoProcess k)
        (hψ.re_isMultiItoProcess k) (starRingEnd ℂ (v k)).re (starRingEnd ℂ (v k)).im
  refine ⟨?_, ?_⟩
  · simpa only [hinner, Complex.re_sum] using
      isMultiItoProcess_finsetSum hW_cont (Finset.univ : Finset κ) hterm_re
  · simpa only [hinner, Complex.im_sum] using
      isMultiItoProcess_finsetSum hW_cont (Finset.univ : Finset κ) hterm_im

end Closure

end ComplexVectorMultiIto

/-! ### 3. Concrete Positive and Negative Witnesses on `MultiWienerSpace (Fin 2)` -/

section Witnesses

/-- **Concrete positive and negative witnesses** on `MultiWienerSpace (Fin 2)` with `κ := Fin 2`:
1. An explicit `IsComplexVectorMultiItoProcess` `ψ` with nonzero drift `a`, nonzero complex
   diffusion `b`, and a nonzero matrix `M` whose action `M.toEuclideanLin (ψ t ω)` is an
   `IsComplexVectorMultiItoProcess` with nontrivial inner-product expectation
   `E[⟪v, M.toEuclideanLin (ψ_t)⟫_ℂ] = i t`.
2. A strongly adapted discontinuous jump process `ζ` failing `IsComplexVectorMultiItoProcess`. -/
theorem exists_complexVectorMultiItoProcess_witnesses :
    ∃ (ψ ζ : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (ψ₀ : MultiWienerSpace (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (a : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (b : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      IsComplexVectorMultiItoProcess (multiWienerFiltration (Fin 2))
        (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
        (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j) ψ ψ₀ a b ∧
      a ≠ 0 ∧ b 1 ≠ 0 ∧ M ≠ 0 ∧
      IsComplexVectorMultiItoProcess (multiWienerFiltration (Fin 2))
        (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
        (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
        (fun t ω ↦ M.toEuclideanLin (ψ t ω)) (fun ω ↦ M.toEuclideanLin (ψ₀ ω))
        (fun s ω ↦ M.toEuclideanLin (a s ω)) (fun j s ω ↦ M.toEuclideanLin (b j s ω)) ∧
      (∀ t : ℝ≥0,
        ∫ ω, ⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ ∂(multiWienerMeasure (Fin 2)) =
          Complex.I * (t : ℂ)) ∧
      StronglyAdapted (multiWienerFiltration (Fin 2)) ζ ∧
      (∀ ζ₀ a' b',
        ¬ IsComplexVectorMultiItoProcess (multiWienerFiltration (Fin 2))
          (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
          (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j) ζ ζ₀ a' b') := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  let hW := fun j : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) j
  have hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hW_lp (j : Fin 2) (t : ℝ≥0) : MemLp (W j t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2) j (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hW_pred (j : Fin 2) : IsStronglyPredictable ℱ (W j) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord j t).stronglyMeasurable) (continuous_multiWienerCoord j)
  have hI0 : (hW 0).itoIntegral 1 ≡ᵐ[P] W 0 := (hW 0).itoIntegral_one_indist (hW_cont 0)
  have hI1 : (hW 1).itoIntegral 1 ≡ᵐ[P] W 1 := (hW 1).itoIntegral_one_indist (hW_cont 1)
  have hI_zero (j : Fin 2) : (hW j).itoIntegral 0 ≡ᵐ[P] 0 :=
    (hW j).itoIntegral_zero_indist (hW_cont j)
  have hW_ito (j : Fin 2) :
      IsMultiItoProcess ℱ W P hW (fun t ω ↦ W j t ω) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun k _ _ ↦ if k = j then 1 else 0) := by
    rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_const, MemLp.zero, hW_pred j, hW_cont j, hW_lp j,
      hbi_const 0, fun k ↦ ?_, fun t ↦ ?_⟩
    · by_cases hkj : k = j
      · simpa [hkj] using hbi_const 1
      · simpa [hkj] using hbi_const 0
    · fin_cases j
      · filter_upwards [hI0.ae_eq_eval t, (hI_zero 1).ae_eq_eval t] with ω h0 h1
        have h1' : (hW 0).itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = W 0 t ω := h0
        have h0' : (hW 1).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := h1
        simp [Fin.sum_univ_two, h1', h0']
      · filter_upwards [(hI_zero 0).ae_eq_eval t, hI1.ae_eq_eval t] with ω h0 h1
        have h0' : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := h0
        have h1' : (hW 1).itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = W 1 t ω := h1
        simp [Fin.sum_univ_two, h0', h1']
  have ht_ito : IsMultiItoProcess ℱ W P hW (fun t _ ↦ (t : ℝ)) (fun _ ↦ 0)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) := by
    have hpred_t : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        fun _ ↦ NNReal.continuous_coe
    rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_const, MemLp.zero, hpred_t, .of_forall fun _ ↦ NNReal.continuous_coe,
      fun t ↦ memLp_const (t : ℝ), hbi_const 1, fun _ ↦ hbi_const 0, fun t ↦ ?_⟩
    filter_upwards [(hI_zero 0).ae_eq_eval t, (hI_zero 1).ae_eq_eval t] with ω h0 h1
    have hvol : ∫ _s in Set.Ioc 0 t, (1 : ℝ) ∂nnvolume = (t : ℝ) := by
      rw [← timeMeasure_eq_nnvolume_restrict, integral_const, smul_eq_mul, mul_one,
        Measure.real, timeMeasure_univ, ENNReal.coe_toReal]
    have h0' : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := h0
    have h1' : (hW 1).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := h1
    simp [Fin.sum_univ_two, h0', h1', hvol]
  let ψ : ℝ≥0 → Ω → EuclideanSpace ℂ (Fin 2) :=
    fun t ω ↦ WithLp.toLp 2 ![(W 0 t ω : ℂ) + Complex.I * (t : ℂ), Complex.I * (W 1 t ω : ℂ)]
  let ζ : ℝ≥0 → Ω → EuclideanSpace ℂ (Fin 2) :=
    fun t _ ↦ if t = 0 then 0 else WithLp.toLp 2 ![1, 0]
  let ψ₀ : Ω → EuclideanSpace ℂ (Fin 2) := 0
  let a : ℝ≥0 → Ω → EuclideanSpace ℂ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![Complex.I, 0]
  let b : Fin 2 → ℝ≥0 → Ω → EuclideanSpace ℂ (Fin 2)
    | 0 => fun _ _ ↦ WithLp.toLp 2 ![1, 0]
    | 1 => fun _ _ ↦ WithLp.toLp 2 ![0, Complex.I]
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, 2]
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hzero_ito : IsMultiItoProcess ℱ W P hW (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
    isMultiItoProcess_zero hW_cont
  have coe_ito {X₁ X₂ : ℝ≥0 → Ω → ℝ} {I₁ I₂ : Ω → ℝ} {a₁ a₂ : ℝ≥0 → Ω → ℝ}
      {b₁ b₂ : Fin 2 → ℝ≥0 → Ω → ℝ}
      (h : IsMultiItoProcess ℱ W P hW X₁ I₁ a₁ b₁)
      (hXeq : ∀ t ω, X₁ t ω = X₂ t ω) (hIeq : ∀ ω, I₁ ω = I₂ ω)
      (haeq : ∀ s ω, a₁ s ω = a₂ s ω) (hbeq : ∀ k s ω, b₁ k s ω = b₂ k s ω) :
      IsMultiItoProcess ℱ W P hW X₂ I₂ a₂ b₂ := by
    have h1 : X₁ = X₂ := funext fun t ↦ funext fun ω ↦ hXeq t ω
    have h2 : I₁ = I₂ := funext fun ω ↦ hIeq ω
    have h3 : a₁ = a₂ := funext fun s ↦ funext fun ω ↦ haeq s ω
    have h4 : b₁ = b₂ := funext fun k ↦ funext fun s ↦ funext fun ω ↦ hbeq k s ω
    subst h1 h2 h3 h4
    exact h
  have hψ : IsComplexVectorMultiItoProcess ℱ W P hW ψ ψ₀ a b := fun k ↦ by
    fin_cases k
    · refine ⟨coe_ito (hW_ito 0) (fun t ω ↦ by simp [ψ]) (fun ω ↦ by simp [ψ₀])
        (fun s ω ↦ by simp [a]) (fun j s ω ↦ by fin_cases j <;> simp [b]),
        coe_ito ht_ito (fun t ω ↦ by simp [ψ]) (fun ω ↦ by simp [ψ₀])
          (fun s ω ↦ by simp [a]) (fun j s ω ↦ by fin_cases j <;> simp [b])⟩
    · refine ⟨coe_ito hzero_ito (fun t ω ↦ by simp [ψ]) (fun ω ↦ by simp [ψ₀])
        (fun s ω ↦ by simp [a]) (fun j s ω ↦ by fin_cases j <;> simp [b]),
        coe_ito (hW_ito 1) (fun t ω ↦ by simp [ψ]) (fun ω ↦ by simp [ψ₀])
          (fun s ω ↦ by simp [a]) (fun j s ω ↦ by fin_cases j <;> simp [b])⟩
  have ha_ne : a ≠ 0 := by
    intro h
    have h0 := congrArg (fun f ↦ f 0 (Classical.arbitrary Ω) 0) h
    simp [a] at h0
  have hb1_ne : b 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun f ↦ f 0 (Classical.arbitrary Ω) 1) h
    simp [b] at h0
  have hM_ne : M ≠ 0 := by
    intro h
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) h
    simp [M] at h0
  have hMψ : IsComplexVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ M.toEuclideanLin (ψ t ω)) (fun ω ↦ M.toEuclideanLin (ψ₀ ω))
      (fun s ω ↦ M.toEuclideanLin (a s ω)) (fun j s ω ↦ M.toEuclideanLin (b j s ω)) :=
    hψ.toEuclideanLin_mul hW_cont M
  have hinner_eq (t : ℝ≥0) :
      ∫ ω, ⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ ∂P = Complex.I * (t : ℂ) := by
    obtain ⟨hre, him⟩ := hMψ.inner_const hW_cont v
    have hre_eq := hre.integral_eq hW_cont t
    have him_eq := him.integral_eq hW_cont t
    have h0_re : ∀ ω, (⟪v, M.toEuclideanLin (ψ₀ ω)⟫_ℂ : ℂ).re = 0 := fun ω ↦ by simp [ψ₀]
    have h0_im : ∀ ω, (⟪v, M.toEuclideanLin (ψ₀ ω)⟫_ℂ : ℂ).im = 0 := fun ω ↦ by simp [ψ₀]
    have ha_re : ∀ s ω, (⟪v, M.toEuclideanLin (a s ω)⟫_ℂ : ℂ).re = 0 := by
      intro s ω
      simp [v, M, a, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Fin.sum_univ_two]
    have ha_im : ∀ s ω, (⟪v, M.toEuclideanLin (a s ω)⟫_ℂ : ℂ).im = 1 := by
      intro s ω
      simp [v, M, a, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Fin.sum_univ_two]
    simp only [h0_re, ha_re, integral_zero, zero_add] at hre_eq
    simp only [h0_im, ha_im, integral_zero, zero_add, integral_const, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one, ← timeMeasure_eq_nnvolume_restrict,
      Measure.real, timeMeasure_univ, ENNReal.coe_toReal] at him_eq
    have hint : Integrable (fun ω ↦ ⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ) P := by
      have hre_int : Integrable (fun ω ↦ (⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ : ℂ).re) P :=
        (hre.memLp_X t).integrable one_le_two
      have him_int : Integrable (fun ω ↦ (⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ : ℂ).im) P :=
        (him.memLp_X t).integrable one_le_two
      have heq : (fun ω ↦ ⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ) = fun ω ↦
          ((⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ : ℂ).re : ℂ) +
            ((⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ : ℂ).im : ℂ) * Complex.I := by
        ext ω; exact (Complex.re_add_im _).symm
      rw [heq]
      exact (Complex.ofRealCLM.integrable_comp hre_int).add
        ((Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I)
    rw [← integral_re_add_im hint]
    have h1 : ∫ ω, RCLike.re ⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ ∂P = 0 := by
      simpa [RCLike.re_eq_complex_re] using hre_eq
    have h2 : ∫ ω, RCLike.im ⟪v, M.toEuclideanLin (ψ t ω)⟫_ℂ ∂P = (t : ℝ) := by
      simpa [RCLike.im_eq_complex_im] using him_eq
    rw [h1, h2]
    simp [mul_comm]
  have hζ_sa : StronglyAdapted ℱ ζ := fun t ↦ by
    by_cases ht : t = 0
    · rw [show ζ t = 0 by ext _ _; simp [ζ, ht]]; exact stronglyMeasurable_zero
    · rw [show ζ t = fun _ ↦ WithLp.toLp 2 ![1, 0] by ext _ _; simp [ζ, ht]]
      exact stronglyMeasurable_const
  have hζ_not_cont : ¬ ∀ᵐ ω ∂P, Continuous (fun t ↦ ζ t ω) := by
    intro hc
    obtain ⟨ω, hcont⟩ := hc.exists
    have hcont0 : Continuous (fun t ↦ (ζ t ω 0).re) :=
      Complex.continuous_re.comp
        ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℂ)).comp hcont))
    have hlim : Tendsto (fun n : ℕ ↦ (ζ (1 / ((n : ℝ≥0) + 1)) ω 0).re) atTop
        (𝓝 (ζ 0 ω 0).re) :=
      (hcont0.tendsto 0).comp
        (NNReal.tendsto_coe.mp (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [show (fun n : ℕ ↦ (ζ (1 / ((n : ℝ≥0) + 1)) ω 0).re) = fun _ ↦ (1 : ℝ) from
        funext fun n ↦ by simp [ζ],
      show (ζ 0 ω 0).re = 0 by simp [ζ]] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  exact ⟨ψ, ζ, ψ₀, a, b, M, v, hψ, ha_ne, hb1_ne, hM_ne, hMψ, hinner_eq, hζ_sa,
    fun _ _ _ hζ ↦ hζ_not_cont hζ.ae_continuous⟩

end Witnesses

end ProbabilityTheory

end
end
