module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Exponential.Measure

/-!
# Multivariate Laplace–Stieltjes Transforms and Feller's Continuity Theorem

Multivariate Laplace–Stieltjes transforms on finite products `ι → ℝ≥0`, measure determinacy via
a point-separating `*`-subalgebra of bounded continuous functions, Feller's Continuity Theorem
along countably generated filters (W. Feller, *An Introduction to Probability Theory and Its
Applications*, Vol. II, Wiley, 1966, Section XIII.1, Theorem 2; O. Kallenberg, *Foundations of
Modern Probability*, 3rd ed., Springer, 2021, Theorem 5.22), convergence-in-distribution criteria
for almost everywhere nonnegative random vectors, and exponential ray distributions with positive
and sharpness witnesses, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.multivariateLaplace`, `ProbabilityTheory.continuous_multivariateLaplace`,
  `ProbabilityTheory.nnrealExpRayMeasure`, `ProbabilityTheory.multivariateLaplaceSubalgebra`,
  `ProbabilityTheory.separatesPoints_multivariateLaplaceSubalgebra`.
- `MeasureTheory.Measure.ext_of_forall_multivariateLaplace_eq`,
  `MeasureTheory.ProbabilityMeasure.eq_of_forall_multivariateLaplace_eq`,
  `MeasureTheory.isTightMeasureSet_of_tendsto_multivariateLaplace`,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_multivariateLaplace`,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_laplaceTransform`,
  `MeasureTheory.tendstoInDistribution_of_tendsto_multivariateLaplace_nonneg`,
  `MeasureTheory.tendstoInDistribution_of_tendsto_laplace_nonneg`.
- `ProbabilityTheory.tendsto_nnrealExpRayMeasure_dirac_zero`,
  `ProbabilityTheory.tendsto_nnrealExpRayMeasure_of_tendsto`,
  `ProbabilityTheory.not_exists_tendsto_dirac_natCast`.
-/

public section
noncomputable section

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory
section MultivariateLaplace
variable {ι : Type*} [Fintype ι]

/-- Multivariate Laplace–Stieltjes transform of a measure `μ` on `ι → ℝ≥0` at `u : ι → ℝ≥0`. -/
def multivariateLaplace (μ : Measure (ι → ℝ≥0)) (u : ι → ℝ≥0) : ℝ :=
  ∫ x, Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)) ∂μ

theorem multivariateLaplace_def (μ : Measure (ι → ℝ≥0)) :
    multivariateLaplace μ = fun u ↦ ∫ x, Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)) ∂μ := by rfl

theorem multivariateLaplace_apply (μ : Measure (ι → ℝ≥0)) (u : ι → ℝ≥0) :
    multivariateLaplace μ u = ∫ x, Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)) ∂μ := by rfl

private lemma exp_neg_sum_mul_le_one (u x : ι → ℝ≥0) :
    Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)) ≤ 1 := by
  rw [Real.exp_le_one_iff, Left.neg_nonpos_iff]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma continuous_exp_neg_sum_mul (u : ι → ℝ≥0) :
    Continuous (fun x : ι → ℝ≥0 ↦ Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ))) := by fun_prop

private lemma sum_piSingle_mul [DecidableEq ι] (i : ι) (t : ℝ≥0) (x : ι → ℝ≥0) :
    (∑ j, ((Pi.single i t : ι → ℝ≥0) j : ℝ) * (x j : ℝ)) = (t : ℝ) * (x i : ℝ) := by
  rw [Fintype.sum_eq_single i]; · simp
  · intro j hj; simp [hj]

/-- On any finite measure space over `ι → ℝ≥0`, the Laplace exponential kernel is integrable. -/
theorem integrable_exp_neg_sum_mul (μ : Measure (ι → ℝ≥0)) [IsFiniteMeasure μ] (u : ι → ℝ≥0) :
    Integrable (fun x : ι → ℝ≥0 ↦ Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ))) μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) (continuous_exp_neg_sum_mul u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_neg_sum_mul_le_one u x)

@[simp] theorem multivariateLaplace_zero (μ : Measure (ι → ℝ≥0)) :
    multivariateLaplace μ 0 = μ.real Set.univ := by simp [multivariateLaplace_apply]

/-- For a probability measure on `ι → ℝ≥0`, `multivariateLaplace μ 0 = 1`. -/
theorem multivariateLaplace_zero_of_isProbabilityMeasure (μ : Measure (ι → ℝ≥0))
    [IsProbabilityMeasure μ] : multivariateLaplace μ 0 = 1 := by simp

@[simp] theorem multivariateLaplace_zero_measure (u : ι → ℝ≥0) :
    multivariateLaplace (0 : Measure (ι → ℝ≥0)) u = 0 := by simp [multivariateLaplace_apply]

/-- The multivariate Laplace–Stieltjes transform of any measure on `ι → ℝ≥0` is nonnegative. -/
theorem multivariateLaplace_nonneg (μ : Measure (ι → ℝ≥0)) (u : ι → ℝ≥0) :
    0 ≤ multivariateLaplace μ u := integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- On a finite measure space, `multivariateLaplace μ u ≤ μ.real Set.univ`. -/
theorem multivariateLaplace_le_univ (μ : Measure (ι → ℝ≥0)) [IsFiniteMeasure μ] (u : ι → ℝ≥0) :
    multivariateLaplace μ u ≤ μ.real Set.univ := by
  rw [multivariateLaplace_apply]
  simpa using integral_mono (integrable_exp_neg_sum_mul μ u) (integrable_const (1 : ℝ))
    fun x ↦ exp_neg_sum_mul_le_one u x

/-- For a probability measure on `ι → ℝ≥0`, `multivariateLaplace μ u ≤ 1`. -/
theorem multivariateLaplace_le_one (μ : Measure (ι → ℝ≥0)) [IsProbabilityMeasure μ]
    (u : ι → ℝ≥0) : multivariateLaplace μ u ≤ 1 := by simpa using multivariateLaplace_le_univ μ u

@[simp] theorem multivariateLaplace_dirac (x u : ι → ℝ≥0) :
    multivariateLaplace (Measure.dirac x) u = Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)) := by
  rw [multivariateLaplace_apply, integral_dirac]

/-- For any finite measure `μ` on `ι → ℝ≥0`, `multivariateLaplace μ` is continuous. -/
theorem continuous_multivariateLaplace (μ : Measure (ι → ℝ≥0)) [IsFiniteMeasure μ] :
    Continuous (multivariateLaplace μ) := by
  rw [multivariateLaplace_def]
  refine continuous_of_dominated (fun u ↦ (continuous_exp_neg_sum_mul u).aestronglyMeasurable)
    (fun u ↦ Filter.Eventually.of_forall fun x ↦ ?_) (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_neg_sum_mul_le_one u x

/-- Pushing `μ : Measure ℝ≥0` to `Unit → ℝ≥0` identifies `multivariateLaplace` with
`TauCeti.laplaceTransform`. -/
theorem multivariateLaplace_map_const_unit (μ : Measure ℝ≥0) (t : ℝ≥0) :
    multivariateLaplace (μ.map (fun x (_ : Unit) ↦ x)) (fun _ ↦ t) =
      TauCeti.laplaceTransform μ t := by
  have hmeas : Measurable (fun x : ℝ≥0 ↦ fun _ : Unit ↦ x) := by fun_prop
  rw [multivariateLaplace_apply, TauCeti.laplaceTransform_apply, integral_map hmeas.aemeasurable
    (continuous_exp_neg_sum_mul (fun _ : Unit ↦ t)).aestronglyMeasurable]; simp

/-- Coordinate-axis evaluation of `multivariateLaplace` gives `TauCeti.laplaceTransform` of the
`i`-th marginal. -/
theorem multivariateLaplace_single [DecidableEq ι] (μ : Measure (ι → ℝ≥0)) (i : ι) (t : ℝ≥0) :
    multivariateLaplace μ (Pi.single i t) =
      TauCeti.laplaceTransform (μ.map (fun x : ι → ℝ≥0 ↦ x i)) t := by
  have hcont : Continuous (fun z : ℝ≥0 ↦ Real.exp (-((t : ℝ) * (z : ℝ)))) := by fun_prop
  rw [multivariateLaplace_apply, TauCeti.laplaceTransform_apply,
    integral_map (measurable_pi_apply i).aemeasurable hcont.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [sum_piSingle_mul])

end MultivariateLaplace

section ExponentialRay

/-- Exponential ray distribution on `ι → ℝ≥0` of rate `r` along `p : ι → ℝ≥0`. -/
def nnrealExpRayMeasure {ι : Type*} (r : ℝ) (p : ι → ℝ≥0) : Measure (ι → ℝ≥0) :=
  (TauCeti.Probability.nnrealExpMeasure r).map (fun z i ↦ z * p i)

theorem nnrealExpRayMeasure_def {ι : Type*} (r : ℝ) (p : ι → ℝ≥0) :
    nnrealExpRayMeasure r p =
      (TauCeti.Probability.nnrealExpMeasure r).map (fun z i ↦ z * p i) := by rfl

/-- For `r > 0`, `nnrealExpRayMeasure r p` is a probability measure on `ι → ℝ≥0`. -/
theorem isProbabilityMeasure_nnrealExpRayMeasure {ι : Type*} {r : ℝ} (hr : 0 < r)
    (p : ι → ℝ≥0) : IsProbabilityMeasure (nnrealExpRayMeasure r p) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  have hmeas : Measurable (fun (z : ℝ≥0) (i : ι) ↦ z * p i) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id.mul measurable_const
  rw [nnrealExpRayMeasure_def, Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable]
  infer_instance

/-- Closed-form multivariate Laplace–Stieltjes transform of `nnrealExpRayMeasure r p`. -/
theorem multivariateLaplace_nnrealExpRayMeasure {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    (p u : ι → ℝ≥0) :
    multivariateLaplace (nnrealExpRayMeasure r p) u = r / (r + ∑ i, (p i : ℝ) * (u i : ℝ)) := by
  have hmeas : Measurable (fun (z : ℝ≥0) (i : ι) ↦ z * p i) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id.mul measurable_const
  rw [multivariateLaplace_apply, nnrealExpRayMeasure_def,
    integral_map hmeas.aemeasurable (continuous_exp_neg_sum_mul u).aestronglyMeasurable]
  have hker : (fun z : ℝ≥0 ↦ Real.exp (-∑ i, (u i : ℝ) * ((z * p i : ℝ≥0) : ℝ))) =
      fun z : ℝ≥0 ↦ Real.exp (-((∑ i, (p i : ℝ) * (u i : ℝ)) * (z : ℝ))) := by
    ext z; congr 2; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [hker, ← TauCeti.laplaceTransform_apply]
  refine TauCeti.laplaceTransform_nnrealExpMeasure hr ?_
  linarith [show 0 ≤ ∑ i, (p i : ℝ) * (u i : ℝ) from Finset.sum_nonneg fun _ _ ↦ by positivity]

end ExponentialRay

section SeparatingSubalgebra
variable {ι : Type*} [Fintype ι]

/-- Bounded continuous Laplace exponential generator `x ↦ exp (- ∑ i, u i * x i)`. -/
def multivariateLaplaceBCF (u : ι → ℝ≥0) : (ι → ℝ≥0) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ι → ℝ≥0 ↦ Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)))
    (continuous_exp_neg_sum_mul u) 1 fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_neg_sum_mul_le_one u x

theorem multivariateLaplaceBCF_def (u : ι → ℝ≥0) :
    (multivariateLaplaceBCF u : (ι → ℝ≥0) → ℝ) =
      fun x ↦ Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)) := by rfl

@[simp] theorem multivariateLaplaceBCF_apply (u x : ι → ℝ≥0) :
    multivariateLaplaceBCF u x = Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)) := by rfl

@[simp] theorem multivariateLaplaceBCF_zero :
    multivariateLaplaceBCF (0 : ι → ℝ≥0) = 1 := by ext x; simp

/-- Multiplication of Laplace exponential generators adds their frequency parameters. -/
theorem multivariateLaplaceBCF_add (u v : ι → ℝ≥0) :
    multivariateLaplaceBCF (u + v) = multivariateLaplaceBCF u * multivariateLaplaceBCF v := by
  ext x; simp only [multivariateLaplaceBCF_apply, Pi.add_apply, NNReal.coe_add, add_mul,
    Finset.sum_add_distrib, neg_add, Real.exp_add, mul_apply]

/-- Integrating `multivariateLaplaceBCF u` against `μ` gives `multivariateLaplace μ u`. -/
theorem integral_multivariateLaplaceBCF (μ : Measure (ι → ℝ≥0)) (u : ι → ℝ≥0) :
    ∫ x, multivariateLaplaceBCF u x ∂μ = multivariateLaplace μ u := by
  rw [multivariateLaplace_apply]; rfl

private lemma mul_mem_span_multivariateLaplaceBCF {f g : (ι → ℝ≥0) →ᵇ ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range (multivariateLaplaceBCF (ι := ι))))
    (hg : g ∈ Submodule.span ℝ (Set.range (multivariateLaplaceBCF (ι := ι)))) :
    f * g ∈ Submodule.span ℝ (Set.range (multivariateLaplaceBCF (ι := ι))) := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨u, rfl⟩
    induction hg using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨v, rfl⟩; rw [← multivariateLaplaceBCF_add]
      exact Submodule.subset_span ⟨u + v, rfl⟩
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

variable (ι) in
/-- `*`-subalgebra of `((ι → ℝ≥0) →ᵇ ℝ)` spanned by `{multivariateLaplaceBCF u | u}`. -/
def multivariateLaplaceSubalgebra : StarSubalgebra ℝ ((ι → ℝ≥0) →ᵇ ℝ) where
  carrier := Submodule.span ℝ (Set.range (multivariateLaplaceBCF (ι := ι)))
  add_mem' := add_mem
  zero_mem' := zero_mem _
  mul_mem' := mul_mem_span_multivariateLaplaceBCF
  one_mem' := by rw [← multivariateLaplaceBCF_zero]; exact Submodule.subset_span ⟨0, rfl⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← multivariateLaplaceBCF_zero]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {g} hg := by have hstar : star g = g := by ext x; simp
                         rwa [hstar]

theorem mem_multivariateLaplaceSubalgebra_iff {g : (ι → ℝ≥0) →ᵇ ℝ} :
    g ∈ multivariateLaplaceSubalgebra ι ↔
      g ∈ Submodule.span ℝ (Set.range (multivariateLaplaceBCF (ι := ι))) := by exact Iff.rfl

theorem multivariateLaplaceBCF_mem_multivariateLaplaceSubalgebra (u : ι → ℝ≥0) :
    multivariateLaplaceBCF u ∈ multivariateLaplaceSubalgebra ι := Submodule.subset_span ⟨u, rfl⟩

variable (ι) in
/-- The image of `multivariateLaplaceSubalgebra ι` in `C(ι → ℝ≥0, ℝ)` separates points. -/
theorem separatesPoints_multivariateLaplaceSubalgebra :
    ((multivariateLaplaceSubalgebra ι).map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  classical
  intro x y hxy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  use (multivariateLaplaceBCF (Pi.single i 1)).toContinuousMap
  simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
    SetLike.mem_coe, exists_exists_and_eq_and]
  refine ⟨⟨multivariateLaplaceBCF (Pi.single i 1),
    multivariateLaplaceBCF_mem_multivariateLaplaceSubalgebra _, rfl⟩, fun heq ↦ ?_⟩
  change multivariateLaplaceBCF (Pi.single i 1) x =
    multivariateLaplaceBCF (Pi.single i 1) y at heq
  simp only [multivariateLaplaceBCF_apply, sum_piSingle_mul, NNReal.coe_one, one_mul] at heq
  exact hi (NNReal.coe_injective (neg_injective (Real.exp_injective heq)))

end SeparatingSubalgebra
end ProbabilityTheory

namespace MeasureTheory
section Determinacy
variable {ι : Type*} [Fintype ι]

/-- Finite Borel measures on `ι → ℝ≥0` are uniquely determined by `multivariateLaplace`. -/
theorem Measure.ext_of_forall_multivariateLaplace_eq {μ ν : Measure (ι → ℝ≥0)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u : ι → ℝ≥0, multivariateLaplace μ u = multivariateLaplace ν u) : μ = ν := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (𝕜 := ℝ) (A := multivariateLaplaceSubalgebra ι)
    (separatesPoints_multivariateLaplaceSubalgebra ι) fun g hg ↦ ?_
  rw [mem_multivariateLaplaceSubalgebra_iff] at hg
  induction hg using Submodule.span_induction with
  | mem _ hf =>
    rcases hf with ⟨u, rfl⟩
    rw [integral_multivariateLaplaceBCF, integral_multivariateLaplaceBCF]; exact h u
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    change ∫ x, (f₁ x + f₂ x) ∂μ = ∫ x, (f₁ x + f₂ x) ∂ν
    rw [integral_add (f₁.integrable μ) (f₂.integrable μ),
      integral_add (f₁.integrable ν) (f₂.integrable ν), ih₁, ih₂]
  | smul c f _ ih =>
    change ∫ x, c * f x ∂μ = ∫ x, c * f x ∂ν; rw [integral_const_mul, integral_const_mul, ih]

/-- Probability measures on `ι → ℝ≥0` are uniquely determined by `multivariateLaplace`. -/
theorem ProbabilityMeasure.eq_of_forall_multivariateLaplace_eq
    {μ ν : ProbabilityMeasure (ι → ℝ≥0)}
    (h : ∀ u : ι → ℝ≥0, multivariateLaplace (μ : Measure _) u =
      multivariateLaplace (ν : Measure _) u) : μ = ν :=
  ProbabilityMeasure.toMeasure_injective (Measure.ext_of_forall_multivariateLaplace_eq h)

end Determinacy

section FellerContinuity

private lemma isTightMeasureSet_finset_image {ι : Type*} [Countable ι]
    (μ : ℕ → ProbabilityMeasure (ι → ℝ≥0)) (s : Finset ℕ) :
    IsTightMeasureSet ((fun n : ℕ ↦ (μ n : Measure (ι → ℝ≥0))) '' (s : Set ℕ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty]
    exact (isTightMeasureSet_singleton (μ := (0 : Measure (ι → ℝ≥0)))).subset (Set.empty_subset _)
  | @insert k s _ ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union]
    exact (isTightMeasureSet_singleton (μ := (μ k : Measure (ι → ℝ≥0)))).union ih

variable {ι : Type*} [Fintype ι]

/-- Coordinate tail bound for a probability measure on `ι → ℝ≥0` via `multivariateLaplace`. -/
theorem measureReal_gt_le_sub_multivariateLaplace_div [DecidableEq ι]
    (μ : Measure (ι → ℝ≥0)) [IsProbabilityMeasure μ] (i : ι) {δ R : ℝ≥0}
    (hδ : 0 < δ) (hR : 0 < R) :
    μ.real {x : ι → ℝ≥0 | R < x i} ≤
      (1 - multivariateLaplace μ (Pi.single i δ)) / (1 - Real.exp (-(δ : ℝ) * (R : ℝ))) := by
  have hden : 0 < 1 - Real.exp (-(δ : ℝ) * (R : ℝ)) := by
    have : 0 < (δ : ℝ) * (R : ℝ) := mul_pos (NNReal.coe_pos.mpr hδ) (NNReal.coe_pos.mpr hR)
    linarith [Real.exp_lt_one_iff.mpr (show -(δ : ℝ) * (R : ℝ) < 0 by linarith)]
  rw [le_div_iff₀ hden, mul_comm]
  let g : (ι → ℝ≥0) →ᵇ ℝ := 1 - multivariateLaplaceBCF (Pi.single i δ)
  have hg_eq : ∀ x : ι → ℝ≥0, g x = 1 - Real.exp (-(δ : ℝ) * (x i : ℝ)) := fun x ↦ by
    simp only [g, sub_apply, one_apply, multivariateLaplaceBCF_apply, neg_mul]
    congr 2; rw [Fintype.sum_eq_single i]; · simp
    · intro j hj; simp [hj]
  have hg_nn : 0 ≤ᶠ[ae μ] (g : (ι → ℝ≥0) → ℝ) := Filter.Eventually.of_forall fun x ↦ by
    simp only [Pi.zero_apply, hg_eq, sub_nonneg, Real.exp_le_one_iff]
    linarith [show 0 ≤ (δ : ℝ) * (x i : ℝ) by positivity]
  have hS : MeasurableSet {x : ι → ℝ≥0 | R < x i} :=
    (isOpen_lt continuous_const (continuous_apply i)).measurableSet
  calc
    (1 - Real.exp (-(δ : ℝ) * (R : ℝ))) * μ.real {x : ι → ℝ≥0 | R < x i}
      = ∫ _ in {x : ι → ℝ≥0 | R < x i}, (1 - Real.exp (-(δ : ℝ) * (R : ℝ))) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in {x : ι → ℝ≥0 | R < x i}, g x ∂μ :=
        setIntegral_mono_on (integrable_const _).integrableOn (g.integrable μ).integrableOn hS
          fun x hx ↦ by
            rw [hg_eq]; have hxR : (R : ℝ) ≤ (x i : ℝ) := mod_cast hx.le
            linarith [Real.exp_le_exp.mpr (show -(δ : ℝ) * (x i : ℝ) ≤ -(δ : ℝ) * (R : ℝ) by
              nlinarith [NNReal.coe_pos.mpr hδ])]
    _ ≤ ∫ x, g x ∂μ := setIntegral_le_integral (g.integrable μ) hg_nn
    _ = 1 - multivariateLaplace μ (Pi.single i δ) := by
        change ∫ x, (1 - multivariateLaplaceBCF (Pi.single i δ) x) ∂μ = _
        rw [integral_sub (integrable_const 1) ((multivariateLaplaceBCF _).integrable μ),
          integral_const, probReal_univ, one_smul, integral_multivariateLaplaceBCF]

/-- Sequential tightness from coordinate-ray continuity at `0` and pointwise Laplace limits. -/
theorem isTightMeasureSet_of_tendsto_multivariateLaplace [DecidableEq ι]
    {μ : ℕ → ProbabilityMeasure (ι → ℝ≥0)} {f : (ι → ℝ≥0) → ℝ}
    (hf_cont : ∀ i : ι, Tendsto (fun δ : ℝ≥0 ↦ f (Pi.single i δ)) (𝓝 0) (𝓝 1))
    (h : ∀ u : ι → ℝ≥0, Tendsto (fun n ↦ multivariateLaplace (μ n) u) atTop (𝓝 (f u))) :
    IsTightMeasureSet {(μ n : Measure (ι → ℝ≥0)) | n : ℕ} := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact IsTightMeasureSet.of_compactSpace
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  let ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_ne_top : ε' ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  let η : ℝ := ε'.toReal
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let η₀ : ℝ := η / Fintype.card ι
  have hη₀_pos : 0 < η₀ := div_pos (ENNReal.toReal_pos hε'_pos.ne' hε'_ne_top) hcard_pos
  have hex_δ : ∀ i : ι, ∃ δ : ℝ≥0, 0 < δ ∧ 1 - f (Pi.single i δ) < η₀ / 4 := fun i ↦ by
    have hmem : {y : ℝ | |y - 1| < η₀ / 4} ∈ 𝓝 (1 : ℝ) :=
      IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) (by simp [hη₀_pos])
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp ((hf_cont i) hmem)
    let δ₀ : ℝ≥0 := ⟨r / 2, by positivity⟩
    have hdist : dist δ₀ 0 < r := by
      change |(r / 2 : ℝ) - 0| < r; rw [sub_zero, abs_of_pos (by positivity)]; linarith
    have hlt : |f (Pi.single i δ₀) - 1| < η₀ / 4 := hr hdist
    exact ⟨δ₀, Subtype.mk_lt_mk.mpr (by positivity), by linarith [(abs_lt.mp hlt).1]⟩
  choose δ hδ_pos hδ_lt using hex_δ
  have hex_N : ∀ i : ι, ∃ N : ℕ, ∀ n ≥ N,
      1 - multivariateLaplace (μ n) (Pi.single i (δ i)) < η₀ / 2 := fun i ↦ by
    have hmem : {y : ℝ | |y - f (Pi.single i (δ i))| < η₀ / 4} ∈ 𝓝 (f (Pi.single i (δ i))) :=
      IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) (by simp [hη₀_pos])
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h (Pi.single i (δ i))) hmem)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : |multivariateLaplace (μ n) (Pi.single i (δ i)) -
        f (Pi.single i (δ i))| < η₀ / 4 := hN n hn
    linarith [(abs_lt.mp hlt).1, hδ_lt i]
  choose N hN using hex_N
  let N_max : ℕ := Finset.univ.sup N
  let R₁ : ℝ≥0 := Finset.univ.sup (fun i ↦ (δ i)⁻¹) ⊔ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one le_sup_right
  obtain ⟨K₀, hK₀_comp, hK₀⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_finset_image μ (Finset.range N_max)) ε hε
  let K₁ : Set (ι → ℝ≥0) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ≥0) R₁
  refine ⟨K₀ ∪ K₁, hK₀_comp.union (isCompact_univ_pi fun _ ↦ isCompact_Icc), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N_max
  · exact (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans
      (hK₀ _ ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩)
  · push Not at hn
    refine (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_right)).trans ?_
    have hcompl : K₁ᶜ ⊆ ⋃ i : ι, {x : ι → ℝ≥0 | R₁ < x i} := fun x hx ↦ by
      simp only [K₁, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_Icc, zero_le, true_and, not_forall, not_le] at hx
      exact Set.mem_iUnion.mpr hx
    have htail : ∀ i : ι,
        (μ n : Measure (ι → ℝ≥0)) {x : ι → ℝ≥0 | R₁ < x i} ≤ ENNReal.ofReal η₀ := fun i ↦ by
      have h_inv_le : (δ i)⁻¹ ≤ R₁ :=
        (Finset.le_sup (f := fun j ↦ (δ j)⁻¹) (Finset.mem_univ i)).trans le_sup_left
      have hprod_ge : 1 ≤ (δ i : ℝ) * (R₁ : ℝ) := by
        have h1 : (1 : ℝ) = (δ i : ℝ) * ((δ i)⁻¹ : ℝ) := by
          simp [(NNReal.coe_pos.mpr (hδ_pos i)).ne']
        exact h1.trans_le (mul_le_mul_of_nonneg_left (mod_cast h_inv_le) (δ i).2)
      have hexp_bound : 1 / 2 ≤ 1 - Real.exp (-(δ i : ℝ) * (R₁ : ℝ)) := by
        have hexp_le : Real.exp (-(δ i : ℝ) * (R₁ : ℝ)) ≤ Real.exp (-1) :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp_neg_one : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        linarith
      have hmarkov := measureReal_gt_le_sub_multivariateLaplace_div
        (μ n : Measure (ι → ℝ≥0)) i (hδ_pos i) hR₁_pos
      have hnum : 1 - multivariateLaplace (μ n) (Pi.single i (δ i)) ≤ η₀ / 2 :=
        (hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)).le
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal
        (hmarkov.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith)))
    calc
      (μ n : Measure (ι → ℝ≥0)) K₁ᶜ
        ≤ ∑ i : ι, (μ n : Measure (ι → ℝ≥0)) {x : ι → ℝ≥0 | R₁ < x i} :=
          (measure_mono hcompl).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _i : ι, ENNReal.ofReal η₀ := Finset.sum_le_sum fun i _ ↦ htail i
      _ = ENNReal.ofReal η := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; exact mul_div_cancel₀ η hcard_pos.ne'
      _ = ε' := ENNReal.ofReal_toReal hε'_ne_top
      _ ≤ ε := min_le_left _ _

private lemma tendsto_integral_multivariateLaplaceSubalgebra {α : Type*} {l : Filter α}
    {μ : α → ProbabilityMeasure (ι → ℝ≥0)} {μ₀ : ProbabilityMeasure (ι → ℝ≥0)}
    (h : ∀ u : ι → ℝ≥0,
      Tendsto (fun a ↦ multivariateLaplace (μ a) u) l (𝓝 (multivariateLaplace μ₀ u)))
    {g : (ι → ℝ≥0) →ᵇ ℝ} (hg : g ∈ multivariateLaplaceSubalgebra ι) :
    Tendsto (fun a ↦ ∫ x, g x ∂(μ a : Measure _)) l (𝓝 (∫ x, g x ∂(μ₀ : Measure _))) := by
  rw [mem_multivariateLaplaceSubalgebra_iff] at hg
  induction hg using Submodule.span_induction with
  | mem _ hf => rcases hf with ⟨u, rfl⟩; simp_rw [integral_multivariateLaplaceBCF]; exact h u
  | zero => simpa using tendsto_const_nhds
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    have hadd : ∀ ν : ProbabilityMeasure (ι → ℝ≥0), ∫ x, (f₁ + f₂) x ∂(ν : Measure _) =
        (∫ x, f₁ x ∂(ν : Measure _)) + ∫ x, f₂ x ∂(ν : Measure _) :=
      fun _ ↦ integral_add (f₁.integrable _) (f₂.integrable _)
    simp_rw [hadd]; exact ih₁.add ih₂
  | smul c f _ ih =>
    have hsmul : ∀ ν : ProbabilityMeasure (ι → ℝ≥0),
        ∫ x, (c • f) x ∂(ν : Measure _) = c * ∫ x, f x ∂(ν : Measure _) :=
      fun _ ↦ integral_const_mul c _
    simp_rw [hsmul]; exact ih.const_mul c

/-- Weak convergence on `ι → ℝ≥0` implies pointwise convergence of `multivariateLaplace`. -/
theorem ProbabilityMeasure.tendsto_multivariateLaplace {α : Type*} {l : Filter α}
    {μ : α → ProbabilityMeasure (ι → ℝ≥0)} {μ₀ : ProbabilityMeasure (ι → ℝ≥0)}
    (h : Tendsto μ l (𝓝 μ₀)) (u : ι → ℝ≥0) :
    Tendsto (fun a ↦ multivariateLaplace (μ a) u) l (𝓝 (multivariateLaplace μ₀ u)) := by
  have hint :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (multivariateLaplaceBCF u)
  simp_rw [integral_multivariateLaplaceBCF] at hint; exact hint

/-- Sequential **Feller Continuity Theorem** on `ι → ℝ≥0`. -/
theorem ProbabilityMeasure.tendsto_of_tendsto_multivariateLaplace_nat
    {μ : ℕ → ProbabilityMeasure (ι → ℝ≥0)} {μ₀ : ProbabilityMeasure (ι → ℝ≥0)}
    (h : ∀ u : ι → ℝ≥0,
      Tendsto (fun n ↦ multivariateLaplace (μ n) u) atTop (𝓝 (multivariateLaplace μ₀ u))) :
    Tendsto μ atTop (𝓝 μ₀) := by
  classical
  have hf_cont : ∀ i : ι,
      Tendsto (fun δ : ℝ≥0 ↦ multivariateLaplace (μ₀ : Measure (ι → ℝ≥0)) (Pi.single i δ))
        (𝓝 0) (𝓝 1) := fun i ↦ by
    have hsingle : Continuous (fun δ : ℝ≥0 ↦ (Pi.single i δ : ι → ℝ≥0)) :=
      continuous_pi fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using continuous_id'
        · simpa [hj] using continuous_const
    simpa [Function.comp_def] using
      ((continuous_multivariateLaplace (μ₀ : Measure (ι → ℝ≥0))).comp hsingle).tendsto 0
  exact ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ
    (isTightMeasureSet_of_tendsto_multivariateLaplace hf_cont h)
    (separatesPoints_multivariateLaplaceSubalgebra ι)
    fun _ hg ↦ tendsto_integral_multivariateLaplaceSubalgebra h hg

/-- **Feller's Continuity Theorem** on `ι → ℝ≥0` along any countably generated filter. -/
theorem ProbabilityMeasure.tendsto_of_tendsto_multivariateLaplace {α : Type*}
    {l : Filter α} [l.IsCountablyGenerated]
    {μ : α → ProbabilityMeasure (ι → ℝ≥0)} {μ₀ : ProbabilityMeasure (ι → ℝ≥0)}
    (h : ∀ u : ι → ℝ≥0,
      Tendsto (fun a ↦ multivariateLaplace (μ a) u) l (𝓝 (multivariateLaplace μ₀ u))) :
    Tendsto μ l (𝓝 μ₀) :=
  Filter.tendsto_of_seq_tendsto fun _ hs ↦
    ProbabilityMeasure.tendsto_of_tendsto_multivariateLaplace_nat fun u ↦ (h u).comp hs

/-- Equivalence form of **Feller's Continuity Theorem** on `ι → ℝ≥0`. -/
theorem ProbabilityMeasure.tendsto_iff_tendsto_multivariateLaplace {α : Type*}
    {l : Filter α} [l.IsCountablyGenerated]
    {μ : α → ProbabilityMeasure (ι → ℝ≥0)} {μ₀ : ProbabilityMeasure (ι → ℝ≥0)} :
    Tendsto μ l (𝓝 μ₀) ↔ ∀ u : ι → ℝ≥0,
      Tendsto (fun a ↦ multivariateLaplace (μ a) u) l (𝓝 (multivariateLaplace μ₀ u)) :=
  ⟨ProbabilityMeasure.tendsto_multivariateLaplace,
    ProbabilityMeasure.tendsto_of_tendsto_multivariateLaplace⟩

/-- One-dimensional **Feller Continuity Theorem** on `ℝ≥0` via `TauCeti.laplaceTransform`. -/
theorem ProbabilityMeasure.tendsto_iff_tendsto_laplaceTransform {α : Type*}
    {l : Filter α} [l.IsCountablyGenerated]
    {μ : α → ProbabilityMeasure ℝ≥0} {μ₀ : ProbabilityMeasure ℝ≥0} :
    Tendsto μ l (𝓝 μ₀) ↔
      ∀ t : ℝ≥0, Tendsto (fun a ↦ TauCeti.laplaceTransform (μ a : Measure ℝ≥0) t) l
        (𝓝 (TauCeti.laplaceTransform (μ₀ : Measure ℝ≥0) t)) := by
  let emb : ℝ≥0 → (Unit → ℝ≥0) := fun x _ ↦ x
  let proj : (Unit → ℝ≥0) → ℝ≥0 := fun u ↦ u ()
  have hemb : Continuous emb := continuous_pi fun _ ↦ continuous_id
  have hproj : Continuous proj := continuous_apply ()
  have hcoe : ∀ (ν : ProbabilityMeasure ℝ≥0) (t : ℝ≥0),
      multivariateLaplace (ν.map emb : Measure (Unit → ℝ≥0)) (fun _ ↦ t) =
        TauCeti.laplaceTransform (ν : Measure ℝ≥0) t := fun ν t ↦ by
    rw [ProbabilityMeasure.toMeasure_map]
    exact multivariateLaplace_map_const_unit (ν : Measure ℝ≥0) t
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · have hlap := ProbabilityMeasure.tendsto_multivariateLaplace
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ μ₀ h hemb) (fun _ ↦ t)
    simp_rw [hcoe] at hlap; exact hlap
  · have hmap : Tendsto (fun a ↦ (μ a).map emb) l (𝓝 (μ₀.map emb)) := by
      refine ProbabilityMeasure.tendsto_of_tendsto_multivariateLaplace fun u ↦ ?_
      have hu : u = fun _ : Unit ↦ u () := funext fun x ↦ by cases x; rfl
      rw [hu]; simp_rw [hcoe]; exact h (u ())
    have hback := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun a ↦ (μ a).map emb) (μ₀.map emb) hmap hproj
    have hid : ∀ ν : ProbabilityMeasure ℝ≥0, (ν.map emb).map proj = ν := fun ν ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map hproj.measurable hemb.measurable]
      exact Measure.map_id
    simp_rw [hid] at hback; exact hback

end FellerContinuity

section ConvergenceInDistribution

private lemma multivariateLaplace_map_toNNReal {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (Q : Measure Ξ) {V : Ξ → ι → ℝ} (hVm : AEMeasurable V Q)
    (hVnn : ∀ᵐ ω ∂Q, ∀ i, 0 ≤ V ω i) (u : ι → ℝ≥0) :
    multivariateLaplace (Q.map ((fun (v : ι → ℝ) (i : ι) ↦ (v i).toNNReal) ∘ V)) u =
      ∫ ω, Real.exp (-∑ i, (u i : ℝ) * V ω i) ∂Q := by
  have htoNN : Continuous (fun (v : ι → ℝ) (i : ι) ↦ (v i).toNNReal) :=
    continuous_pi fun i ↦ continuous_real_toNNReal.comp (continuous_apply i)
  have hker : Continuous (fun x : ι → ℝ≥0 ↦ Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ))) := by
    fun_prop
  rw [multivariateLaplace_apply,
    integral_map (htoNN.measurable.comp_aemeasurable hVm) hker.aestronglyMeasurable]
  refine integral_congr_ae (hVnn.mono fun ω hω ↦ ?_)
  dsimp only; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Real.coe_toNNReal (V ω i) (hω i)]

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
  {Ω : α → Type*} [∀ a, MeasurableSpace (Ω a)] {P : ∀ a, Measure (Ω a)}
  [∀ a, IsProbabilityMeasure (P a)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Convergence in distribution on `ι → ℝ≥0` via `multivariateLaplace` of laws. -/
theorem tendstoInDistribution_iff_tendsto_multivariateLaplace {ι : Type*} [Fintype ι]
    {X : ∀ a, Ω a → ι → ℝ≥0} {Z : Ω' → ι → ℝ≥0}
    (hX : ∀ a, AEMeasurable (X a) (P a)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X l Z P P' ↔
      ∀ u : ι → ℝ≥0, Tendsto (fun a ↦ multivariateLaplace ((P a).map (X a)) u) l
        (𝓝 (multivariateLaplace (P'.map Z) u)) :=
  ⟨fun h u ↦ by simpa using ProbabilityMeasure.tendsto_multivariateLaplace h.tendsto u,
    fun h ↦ ⟨hX, hZ, ProbabilityMeasure.tendsto_of_tendsto_multivariateLaplace fun u ↦ by
      simpa using h u⟩⟩

/-- **Feller's Continuity Theorem for nonnegative random vectors** on `ι → ℝ`. -/
theorem tendstoInDistribution_of_tendsto_multivariateLaplace_nonneg {ι : Type*} [Fintype ι]
    {X : ∀ a, Ω a → ι → ℝ} {Z : Ω' → ι → ℝ}
    (hX_meas : ∀ a, AEMeasurable (X a) (P a)) (hZ_meas : AEMeasurable Z P')
    (hX_nn : ∀ a, ∀ᵐ ω ∂P a, ∀ i, 0 ≤ X a ω i) (hZ_nn : ∀ᵐ ω ∂P', ∀ i, 0 ≤ Z ω i)
    (hlap : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) →
      Tendsto (fun a ↦ ∫ ω, Real.exp (-∑ i, u i * X a ω i) ∂P a) l
        (𝓝 (∫ ω, Real.exp (-∑ i, u i * Z ω i) ∂P'))) :
    TendstoInDistribution X l Z P P' := by
  let toNN : (ι → ℝ) → (ι → ℝ≥0) := fun v i ↦ (v i).toNNReal
  let ofNN : (ι → ℝ≥0) → (ι → ℝ) := fun w i ↦ (w i : ℝ)
  have htoNN : Continuous toNN :=
    continuous_pi fun i ↦ continuous_real_toNNReal.comp (continuous_apply i)
  have hofNN : Continuous ofNN :=
    continuous_pi fun i ↦ NNReal.continuous_coe.comp (continuous_apply i)
  have hYW : TendstoInDistribution (fun a ↦ toNN ∘ X a) l (toNN ∘ Z) P P' := by
    rw [tendstoInDistribution_iff_tendsto_multivariateLaplace
      (fun a ↦ htoNN.measurable.comp_aemeasurable (hX_meas a))
      (htoNN.measurable.comp_aemeasurable hZ_meas)]
    intro u
    rw [funext fun a ↦ multivariateLaplace_map_toNNReal (P a) (hX_meas a) (hX_nn a) u,
      multivariateLaplace_map_toNNReal P' hZ_meas hZ_nn u]
    exact hlap (fun i ↦ (u i : ℝ)) fun i ↦ (u i).2
  exact (hYW.continuous_comp hofNN).congr
    (fun a ↦ (hX_nn a).mono fun _ hω ↦ funext fun i ↦ Real.coe_toNNReal _ (hω i))
    (hZ_nn.mono fun _ hω ↦ funext fun i ↦ Real.coe_toNNReal _ (hω i))

/-- One-dimensional **Feller Continuity Theorem for nonnegative real random variables**. -/
theorem tendstoInDistribution_of_tendsto_laplace_nonneg {X : ∀ a, Ω a → ℝ} {Z : Ω' → ℝ}
    (hX_meas : ∀ a, AEMeasurable (X a) (P a)) (hZ_meas : AEMeasurable Z P')
    (hX_nn : ∀ a, ∀ᵐ ω ∂P a, 0 ≤ X a ω) (hZ_nn : ∀ᵐ ω ∂P', 0 ≤ Z ω)
    (hlap : ∀ t : ℝ, 0 ≤ t → Tendsto (fun a ↦ ∫ ω, Real.exp (-t * X a ω) ∂P a) l
      (𝓝 (∫ ω, Real.exp (-t * Z ω) ∂P'))) : TendstoInDistribution X l Z P P' := by
  have hemb : Continuous (fun (x : ℝ) (_ : Unit) ↦ x) := continuous_pi fun _ ↦ continuous_id
  refine (tendstoInDistribution_of_tendsto_multivariateLaplace_nonneg
    (fun a ↦ hemb.measurable.comp_aemeasurable (hX_meas a))
    (hemb.measurable.comp_aemeasurable hZ_meas)
    (fun a ↦ (hX_nn a).mono fun _ hω _ ↦ hω) (hZ_nn.mono fun _ hω _ ↦ hω)
    fun u hu ↦ by simpa [neg_mul] using hlap (u ()) (hu ())).continuous_comp (continuous_apply ())

end ConvergenceInDistribution
end MeasureTheory

namespace ProbabilityTheory
section Witnesses

private lemma tendsto_inv_one_add_div_atTop (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + c / ((n : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using (tendsto_const_nhds.add hdiv).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-- As the rate `n + 1 → ∞`, `nnrealExpRayMeasure (n + 1) p` converges weakly to `dirac 0`. -/
theorem tendsto_nnrealExpRayMeasure_dirac_zero {ι : Type*} [Finite ι] (p : ι → ℝ≥0) :
    Tendsto (fun n : ℕ ↦ @Measure.toProbabilityMeasure _ _ (nnrealExpRayMeasure ((n : ℝ) + 1) p)
      (isProbabilityMeasure_nnrealExpRayMeasure (by positivity) p))
      atTop (𝓝 (Measure.dirac (0 : ι → ℝ≥0)).toProbabilityMeasure) := by
  cases nonempty_fintype ι
  refine ProbabilityMeasure.tendsto_of_tendsto_multivariateLaplace_nat fun u ↦ ?_
  simp only [Measure.coe_toProbabilityMeasure, multivariateLaplace_dirac, Pi.zero_apply,
    NNReal.coe_zero, mul_zero, Finset.sum_const_zero, neg_zero, Real.exp_zero]
  have heq : (fun n : ℕ ↦ multivariateLaplace (nnrealExpRayMeasure ((n : ℝ) + 1) p) u) =
      fun n : ℕ ↦ (1 + (∑ i, (p i : ℝ) * (u i : ℝ)) / ((n : ℝ) + 1))⁻¹ := by
    ext n; rw [multivariateLaplace_nnrealExpRayMeasure (by positivity)]; field_simp
  rw [heq]; exact tendsto_inv_one_add_div_atTop _

/-- One-dimensional specialization: `nnrealExpMeasure (n + 1)` converges weakly to `dirac 0`. -/
theorem tendsto_nnrealExpMeasure_dirac_zero :
    Tendsto (fun n : ℕ ↦ @Measure.toProbabilityMeasure _ _
      (TauCeti.Probability.nnrealExpMeasure ((n : ℝ) + 1))
      (TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (by positivity)))
      atTop (𝓝 (Measure.dirac (0 : ℝ≥0)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_laplaceTransform]; intro t
  simp only [Measure.coe_toProbabilityMeasure, TauCeti.laplaceTransform_dirac, NNReal.coe_zero,
    mul_zero, neg_zero, Real.exp_zero]
  have heq : (fun n : ℕ ↦
      TauCeti.laplaceTransform (TauCeti.Probability.nnrealExpMeasure ((n : ℝ) + 1)) t) =
      fun n : ℕ ↦ (1 + (t : ℝ) / ((n : ℝ) + 1))⁻¹ := by
    ext n; have hlt : -((n : ℝ) + 1) < (t : ℝ) := (neg_lt_zero.mpr (by positivity)).trans_le t.2
    rw [TauCeti.laplaceTransform_nnrealExpMeasure (by positivity) hlt]; field_simp
  rw [heq]; exact tendsto_inv_one_add_div_atTop _

/-- Joint weak continuity of `nnrealExpRayMeasure` in `(r, p)` along countably generated
filters. -/
theorem tendsto_nnrealExpRayMeasure_of_tendsto {ι α : Type*} [Finite ι]
    {l : Filter α} [l.IsCountablyGenerated] {r : α → ℝ} {r₀ : ℝ}
    (hr : ∀ a, 0 < r a) (hr₀ : 0 < r₀) (h_r : Tendsto r l (𝓝 r₀))
    {p : α → ι → ℝ≥0} {p₀ : ι → ℝ≥0} (h_p : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun a ↦ @Measure.toProbabilityMeasure _ _ (nnrealExpRayMeasure (r a) (p a))
      (isProbabilityMeasure_nnrealExpRayMeasure (hr a) (p a)))
      l (𝓝 (@Measure.toProbabilityMeasure _ _ (nnrealExpRayMeasure r₀ p₀)
        (isProbabilityMeasure_nnrealExpRayMeasure hr₀ p₀))) := by
  cases nonempty_fintype ι
  refine ProbabilityMeasure.tendsto_of_tendsto_multivariateLaplace fun u ↦ ?_
  simp only [Measure.coe_toProbabilityMeasure]
  simp_rw [fun a ↦ multivariateLaplace_nnrealExpRayMeasure (hr a) (p a) u,
    multivariateLaplace_nnrealExpRayMeasure hr₀ p₀ u]
  have hsum : Tendsto (fun a ↦ ∑ i, (p a i : ℝ) * (u i : ℝ)) l
      (𝓝 (∑ i, (p₀ i : ℝ) * (u i : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (NNReal.continuous_coe.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp h_p) i)).mul_const _
  have hnn : 0 ≤ ∑ i, (p₀ i : ℝ) * (u i : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
  exact h_r.div (h_r.add hsum) (by linarith)

/-- Pointwise convergence of the Laplace transforms of `dirac (n : ℝ≥0)` to `0` on `(0, ∞)`. -/
theorem tendsto_laplaceTransform_dirac_natCast {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ TauCeti.laplaceTransform (Measure.dirac (n : ℝ≥0)) t) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ TauCeti.laplaceTransform (Measure.dirac (n : ℝ≥0)) t) =
      fun n : ℕ ↦ Real.exp ((-t) * (n : ℝ)) := by
    ext n; simp [TauCeti.laplaceTransform_dirac, neg_mul]
  rw [heq]
  exact Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_natCast_atTop_atTop)

/-- **Sharpness of continuity at the origin**: `Measure.dirac (n : ℝ≥0)` has Laplace transforms
converging on `[0, ∞)` (`1` at `0`, `0` on `(0, ∞)`) yet admits no weak limit. -/
theorem not_exists_tendsto_dirac_natCast :
    ¬ ∃ μ₀ : ProbabilityMeasure ℝ≥0,
      Tendsto (fun n : ℕ ↦ (Measure.dirac (n : ℝ≥0)).toProbabilityMeasure) atTop (𝓝 μ₀) := by
  rintro ⟨μ₀, hμ₀⟩
  have hlap := (ProbabilityMeasure.tendsto_iff_tendsto_laplaceTransform.mp hμ₀) 1
  simp only [Measure.coe_toProbabilityMeasure, NNReal.coe_one] at hlap
  have hzero : TauCeti.laplaceTransform (μ₀ : Measure ℝ≥0) 1 = 0 :=
    tendsto_nhds_unique hlap (tendsto_laplaceTransform_dirac_natCast zero_lt_one)
  rw [TauCeti.laplaceTransform_apply] at hzero
  have hcont : Continuous (fun x : ℝ≥0 ↦ Real.exp (-(1 * (x : ℝ)))) := by fun_prop
  have hint : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(1 * (x : ℝ)))) (μ₀ : Measure ℝ≥0) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        linarith [show (0 : ℝ) ≤ (x : ℝ) from x.2])
  have hae : (fun x : ℝ≥0 ↦ Real.exp (-(1 * (x : ℝ)))) =ᵐ[(μ₀ : Measure ℝ≥0)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint).mp hzero
  have huniv : (μ₀ : Measure ℝ≥0) Set.univ = 0 :=
    measure_mono_null (fun _ _ ↦ (Real.exp_pos _).ne') (ae_iff.mp hae)
  exact zero_ne_one (huniv.symm.trans measure_univ)

end Witnesses
end ProbabilityTheory
