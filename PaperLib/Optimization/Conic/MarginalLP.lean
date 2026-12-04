module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence

/-!
# Multi-Marginal Linear Programming Duality and Product-Measure Separation

Infinite-dimensional multi-marginal measure linear programs over finitely many spaces, their
separable-potential dual linear programs, Prokhorov primal attainment, M. Riesz and
Riesz–Markov–Kakutani strong duality on compact Hausdorff second-countable spaces,
Stone–Weierstrass density of the tensor-product subalgebra, $C_0$ product-measure separation,
and concrete attainment and sharpness witnesses.

## Main declarations

- Primal multi-marginal LP: `IsMarginalFeasible`, `isMarginalFeasible_pi`,
  `exists_isMarginalFeasible_of_univ_eq`, `marginalPrimalValueSet`, `marginalPrimalOptVal`,
  `isCompact_isMarginalFeasible`, `exists_isLeast_marginalPrimalValueSet_of_continuous`.
- Separable dual LP & weak duality: `separableCost`, `separableContinuousMap`, `separableSpan`,
  `marginalDualFunctional`, `IsMarginalDualFeasible`, `marginalDualOptVal`,
  `marginalDualContinuousOptVal`, `marginal_weak_duality`, `marginal_complementary_slackness_iff`.
- Strong duality & $C_0$ separation: `marginalPrimalOptVal_eq_marginalDualOptVal`,
  `tensorSubalgebra_topologicalClosure_eq_top`, `eq_of_integral_prod_eq_zeroAtInfty`,
  `eq_pi_of_integral_prod_eq_zeroAtInfty`, `fin2_exact_attainment_witness`.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction ENNReal ZeroAtInfty

namespace MeasureTheory

/-! ### Primal Multi-Marginal LP and Product-Measure Feasibility -/

section PrimalMarginalLP

variable {ι : Type*} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]

/-- Primal feasibility for the multi-marginal LP: every coordinate pushforward
`μ.map (Function.eval i)` equals the prescribed marginal `σ i`. -/
def IsMarginalFeasible (σ : ∀ i, Measure (Y i)) (μ : Measure (∀ i, Y i)) : Prop :=
  TauCeti.Measure.IsMultiCoupling μ σ

/-- Definitional equality for `IsMarginalFeasible`. -/
theorem isMarginalFeasible_def (σ : ∀ i, Measure (Y i)) (μ : Measure (∀ i, Y i)) :
    IsMarginalFeasible σ μ = TauCeti.Measure.IsMultiCoupling μ σ :=
  rfl

/-- Coordinate pushforward characterization of `IsMarginalFeasible`. -/
@[simp, grind =]
theorem isMarginalFeasible_iff {σ : ∀ i, Measure (Y i)} {μ : Measure (∀ i, Y i)} :
    IsMarginalFeasible σ μ ↔ ∀ i, μ.map (Function.eval i) = σ i :=
  ⟨fun h ↦ h.marginal_eq, fun h ↦ ⟨h⟩⟩

/-- Equivalence with `TauCeti.Measure.IsMultiCoupling`. -/
theorem isMarginalFeasible_iff_isMultiCoupling {σ : ∀ i, Measure (Y i)}
    {μ : Measure (∀ i, Y i)} :
    IsMarginalFeasible σ μ ↔ TauCeti.Measure.IsMultiCoupling μ σ :=
  Iff.rfl

/-- A primal-feasible measure is a probability measure whenever some marginal is a probability
measure. -/
theorem IsMarginalFeasible.isProbabilityMeasure {σ : ∀ i, Measure (Y i)}
    {μ : Measure (∀ i, Y i)} (hμ : IsMarginalFeasible σ μ) (i : ι)
    [IsProbabilityMeasure (σ i)] : IsProbabilityMeasure μ :=
  TauCeti.Measure.IsMultiCoupling.isProbabilityMeasure hμ i

/-- A primal-feasible measure is finite whenever some marginal is finite. -/
theorem IsMarginalFeasible.isFiniteMeasure {σ : ∀ i, Measure (Y i)} {μ : Measure (∀ i, Y i)}
    (hμ : IsMarginalFeasible σ μ) (i : ι) [IsFiniteMeasure (σ i)] : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  have hmap : μ Set.univ = (μ.map (Function.eval i)) Set.univ := by
    rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, Set.preimage_univ]
  rw [hmap, hμ.marginal_eq i]
  exact measure_lt_top (σ i) Set.univ

/-- Every primal-feasible measure has total mass equal to each coordinate marginal's total mass. -/
theorem IsMarginalFeasible.univ_eq {σ : ∀ i, Measure (Y i)} {μ : Measure (∀ i, Y i)}
    (hμ : IsMarginalFeasible σ μ) (i : ι) : μ Set.univ = σ i Set.univ := by
  have hmap : μ Set.univ = (μ.map (Function.eval i)) Set.univ := by
    rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, Set.preimage_univ]
  rw [hmap, hμ.marginal_eq i]

/-- If two marginals have different total masses, no primal-feasible measure exists. -/
theorem not_isMarginalFeasible_of_univ_ne {σ : ∀ i, Measure (Y i)} {i j : ι}
    (hne : σ i Set.univ ≠ σ j Set.univ) (μ : Measure (∀ i, Y i)) :
    ¬ IsMarginalFeasible σ μ := fun hμ ↦
  hne ((hμ.univ_eq i).symm.trans (hμ.univ_eq j))

/-- The independent product measure `Measure.pi σ` is primal-feasible for probability marginals. -/
theorem isMarginalFeasible_pi [Fintype ι] (σ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (σ i)] :
    IsMarginalFeasible σ (Measure.pi σ) :=
  TauCeti.Measure.isMultiCoupling_pi σ

/-- Every finite family of finite measures with equal total masses admits a finite
primal-feasible joint measure (either `0` or the scaled product measure). -/
theorem exists_isMarginalFeasible_of_univ_eq [Finite ι] (σ : ∀ i, Measure (Y i))
    [∀ i, IsFiniteMeasure (σ i)] (hmass : ∀ i j, σ i Set.univ = σ j Set.univ) :
    ∃ μ : Measure (∀ i, Y i), IsMarginalFeasible σ μ ∧ IsFiniteMeasure μ := by
  have := Fintype.ofFinite ι
  by_cases hι : IsEmpty ι
  · exact ⟨0, isMarginalFeasible_iff.mpr fun i ↦ isEmptyElim i, inferInstance⟩
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    let i₀ : ι := Classical.arbitrary ι
    let m : ℝ≥0∞ := σ i₀ Set.univ
    by_cases hm0 : m = 0
    · refine ⟨0, isMarginalFeasible_iff.mpr fun i ↦ ?_, inferInstance⟩
      have hi0 : σ i Set.univ = 0 := (hmass i i₀).trans hm0
      rw [Measure.map_zero]
      exact (Measure.measure_univ_eq_zero.mp hi0).symm
    · have hmtop : m ≠ ⊤ := (measure_lt_top (σ i₀) Set.univ).ne
      let σ' : ∀ i, Measure (Y i) := fun i ↦ m⁻¹ • σ i
      have hprob : ∀ i, IsProbabilityMeasure (σ' i) := fun i ↦ ⟨by
        simp only [σ', smul_apply, smul_eq_mul, hmass i i₀]
        exact ENNReal.inv_mul_cancel hm0 hmtop⟩
      let μ : Measure (∀ i, Y i) := m • Measure.pi σ'
      have hμ_feas : IsMarginalFeasible σ μ := by
        rw [isMarginalFeasible_iff]
        intro i
        rw [Measure.map_smul m (measurable_pi_apply i).aemeasurable,
          (measurePreserving_eval σ' i).map_eq]
        simp only [σ', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop, one_smul]
      exact ⟨μ, hμ_feas, hμ_feas.isFiniteMeasure i₀⟩

/-- Primal objective value set `{∫ y, c y ∂μ | IsMarginalFeasible σ μ ∧ Integrable c μ}`
for the multi-marginal LP. Requiring `Integrable c μ` guards against Bochner default-zero
totalization on non-integrable unbounded costs. -/
def marginalPrimalValueSet (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) : Set ℝ :=
  {r : ℝ | ∃ μ : Measure (∀ i, Y i), IsMarginalFeasible σ μ ∧ Integrable c μ ∧ r = ∫ y, c y ∂μ}

/-- Membership characterization for `marginalPrimalValueSet`. -/
@[simp, grind =]
theorem mem_marginalPrimalValueSet_iff {σ : ∀ i, Measure (Y i)} {c : (∀ i, Y i) → ℝ} {r : ℝ} :
    r ∈ marginalPrimalValueSet σ c ↔
      ∃ μ : Measure (∀ i, Y i), IsMarginalFeasible σ μ ∧ Integrable c μ ∧ r = ∫ y, c y ∂μ :=
  Iff.rfl

/-- Optimal value `sInf (marginalPrimalValueSet σ c)` of the primal multi-marginal LP. -/
noncomputable def marginalPrimalOptVal (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) : ℝ :=
  sInf (marginalPrimalValueSet σ c)

/-- Definitional equality for `marginalPrimalOptVal`. -/
theorem marginalPrimalOptVal_def (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) :
    marginalPrimalOptVal σ c = sInf (marginalPrimalValueSet σ c) :=
  rfl

/-- Coordinatewise integrability lifted from a marginal to the joint coupling measure. -/
private lemma integrable_comp_eval_of_isMarginalFeasible {σ : ∀ i, Measure (Y i)}
    {μ : Measure (∀ i, Y i)} (hμ : IsMarginalFeasible σ μ) (i : ι) {f : Y i → ℝ}
    (hf : Integrable f (σ i)) : Integrable (fun y : ∀ j, Y j ↦ f (y i)) μ := by
  have hf' : Integrable f (μ.map (Function.eval i)) := by rwa [hμ.marginal_eq i]
  exact (integrable_map_measure hf'.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hf'

end PrimalMarginalLP

/-! ### Separable Dual Subspace, Dual Feasibility, and Weak Duality -/

section SeparableDualLP

variable {ι : Type*} {Y : ι → Type*}

/-- Separable cost `y ↦ ∑ i, φ i (y i)` induced by marginal potentials `φ`. -/
def separableCost [Fintype ι] (φ : ∀ i, Y i → ℝ) (y : ∀ i, Y i) : ℝ :=
  ∑ i, φ i (y i)

/-- Definitional equality for `separableCost`. -/
theorem separableCost_def [Fintype ι] (φ : ∀ i, Y i → ℝ) :
    separableCost φ = fun y ↦ ∑ i, φ i (y i) :=
  rfl

/-- Pointwise evaluation of `separableCost`. -/
@[simp, grind =]
theorem separableCost_apply [Fintype ι] (φ : ∀ i, Y i → ℝ) (y : ∀ i, Y i) :
    separableCost φ y = ∑ i, φ i (y i) :=
  rfl

/-- Separable cost of zero potentials vanishes identically. -/
@[simp]
theorem separableCost_zero [Fintype ι] :
    separableCost (fun (i : ι) (_ : Y i) ↦ (0 : ℝ)) = 0 := by
  ext y
  simp

/-- Separable cost is additive in the potential family. -/
theorem separableCost_add [Fintype ι] (φ ψ : ∀ i, Y i → ℝ) :
    separableCost (fun i y ↦ φ i y + ψ i y) = fun y ↦ separableCost φ y + separableCost ψ y := by
  ext y
  simp [Finset.sum_add_distrib]

/-- Separable cost is homogeneous in the potential family. -/
theorem separableCost_smul [Fintype ι] (a : ℝ) (φ : ∀ i, Y i → ℝ) :
    separableCost (fun i y ↦ a * φ i y) = fun y ↦ a * separableCost φ y := by
  ext y
  simp [Finset.mul_sum]

/-- Continuous marginal potentials induce a continuous separable function on the product space. -/
theorem continuous_separableCost [Fintype ι] [∀ i, TopologicalSpace (Y i)] {φ : ∀ i, Y i → ℝ}
    (hφ : ∀ i, Continuous (φ i)) : Continuous (separableCost φ) :=
  continuous_finsetSum _ fun i _ ↦ (hφ i).comp (continuous_apply i)

/-- Continuous separable function `y ↦ ∑ i, φ i (y i)` in `C(∀ i, Y i, ℝ)`. -/
def separableContinuousMap [Fintype ι] [∀ i, TopologicalSpace (Y i)] (φ : ∀ i, C(Y i, ℝ)) :
    C(∀ i, Y i, ℝ) :=
  ⟨separableCost (fun i y ↦ φ i y), continuous_separableCost fun i ↦ (φ i).continuous⟩

/-- Definitional equality for `separableContinuousMap`. -/
theorem separableContinuousMap_def [Fintype ι] [∀ i, TopologicalSpace (Y i)]
    (φ : ∀ i, C(Y i, ℝ)) :
    (separableContinuousMap φ : (∀ i, Y i) → ℝ) = separableCost (fun i y ↦ φ i y) :=
  rfl

/-- Pointwise evaluation of `separableContinuousMap`. -/
@[simp, grind =]
theorem separableContinuousMap_apply [Fintype ι] [∀ i, TopologicalSpace (Y i)]
    (φ : ∀ i, C(Y i, ℝ)) (y : ∀ i, Y i) :
    separableContinuousMap φ y = ∑ i, φ i (y i) :=
  rfl

/-- Linear subspace of `C(∀ i, Y i, ℝ)` spanned by continuous separable sums `∑ i, φ i (y i)`. -/
def separableSpan (ι : Type*) [Fintype ι] (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)] :
    Submodule ℝ C(∀ i, Y i, ℝ) where
  carrier := {f : C(∀ i, Y i, ℝ) | ∃ φ : ∀ i, C(Y i, ℝ), f = separableContinuousMap φ}
  zero_mem' := ⟨fun _ ↦ 0, by ext y; simp⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨fun i ↦ φ i + ψ i, by ext y; simp [Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro r _ ⟨φ, rfl⟩
    exact ⟨fun i ↦ r • φ i, by ext y; simp [Finset.mul_sum]⟩

section

variable [Fintype ι]

/-- Membership characterization for `separableSpan`. -/
@[simp, grind =]
theorem mem_separableSpan_iff [∀ i, TopologicalSpace (Y i)] {f : C(∀ i, Y i, ℝ)} :
    f ∈ separableSpan ι Y ↔ ∃ φ : ∀ i, C(Y i, ℝ), f = separableContinuousMap φ :=
  Iff.rfl

/-- Every constant continuous function belongs to `separableSpan` when the index set is
nonempty. -/
theorem const_mem_separableSpan [∀ i, TopologicalSpace (Y i)] [Nonempty ι] (a : ℝ) :
    ContinuousMap.const (∀ i, Y i) a ∈ separableSpan ι Y := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Function.update (fun i ↦ (0 : C(Y i, ℝ))) i₀ (ContinuousMap.const _ a), ?_⟩
  ext y
  rw [ContinuousMap.const_apply, separableContinuousMap_apply,
    Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Function.update, hj])
      (fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim)]
  simp [Function.update]

/-- Every single-coordinate continuous function `g ∘ eval i` belongs to `separableSpan`. -/
theorem comp_eval_mem_separableSpan [∀ i, TopologicalSpace (Y i)] (i : ι) (g : C(Y i, ℝ)) :
    g.comp (ContinuousMap.eval i) ∈ separableSpan ι Y := by
  classical
  refine ⟨Function.update (fun j ↦ (0 : C(Y j, ℝ))) i g, ?_⟩
  ext y
  rw [ContinuousMap.comp_apply, ContinuousMap.eval_apply, separableContinuousMap_apply,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [Function.update, hj])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp [Function.update]

/-- Dual feasibility for the multi-marginal LP: `∑ i, φ i (y i) ≤ c y` pointwise. -/
def IsMarginalDualFeasible (c : (∀ i, Y i) → ℝ) (φ : ∀ i, Y i → ℝ) : Prop :=
  ∀ y : ∀ i, Y i, ∑ i, φ i (y i) ≤ c y

/-- Definitional equality for `IsMarginalDualFeasible`. -/
theorem isMarginalDualFeasible_def (c : (∀ i, Y i) → ℝ) (φ : ∀ i, Y i → ℝ) :
    IsMarginalDualFeasible c φ = (∀ y : ∀ i, Y i, ∑ i, φ i (y i) ≤ c y) :=
  rfl

/-- Pointwise sum characterization of `IsMarginalDualFeasible`. -/
@[simp, grind =]
theorem isMarginalDualFeasible_iff {c : (∀ i, Y i) → ℝ} {φ : ∀ i, Y i → ℝ} :
    IsMarginalDualFeasible c φ ↔ ∀ y : ∀ i, Y i, ∑ i, φ i (y i) ≤ c y :=
  Iff.rfl

/-- Equivalence between `IsMarginalDualFeasible c φ` and `separableCost φ ≤ c`. -/
theorem isMarginalDualFeasible_iff_separableCost_le {c : (∀ i, Y i) → ℝ} {φ : ∀ i, Y i → ℝ} :
    IsMarginalDualFeasible c φ ↔ ∀ y, separableCost φ y ≤ c y :=
  Iff.rfl

/-- Lowering potentials preserves dual feasibility. -/
theorem IsMarginalDualFeasible.mono {c : (∀ i, Y i) → ℝ} {φ ψ : ∀ i, Y i → ℝ}
    (hφ : IsMarginalDualFeasible c φ) (hψ : ∀ i y, ψ i y ≤ φ i y) :
    IsMarginalDualFeasible c ψ := fun y ↦
  (Finset.sum_le_sum fun i _ ↦ hψ i (y i)).trans (hφ y)

/-- Shifting each potential by a constant summing to zero preserves dual feasibility. -/
theorem IsMarginalDualFeasible.add_const_of_sum_eq_zero {c : (∀ i, Y i) → ℝ}
    {φ : ∀ i, Y i → ℝ} (hφ : IsMarginalDualFeasible c φ) (a : ι → ℝ) (ha : ∑ i, a i = 0) :
    IsMarginalDualFeasible c (fun i y ↦ φ i y + a i) := fun y ↦ by
  simpa only [Finset.sum_add_distrib, ha, add_zero] using hφ y

section DualMeasure

variable [∀ i, MeasurableSpace (Y i)]

/-- Dual objective functional `∑ i, ∫ y, φ i y ∂(σ i)` for multi-marginal potentials `φ`. -/
noncomputable def marginalDualFunctional (σ : ∀ i, Measure (Y i)) (φ : ∀ i, Y i → ℝ) : ℝ :=
  ∑ i, ∫ y, φ i y ∂(σ i)

/-- Definitional equality for `marginalDualFunctional`. -/
theorem marginalDualFunctional_def (σ : ∀ i, Measure (Y i)) (φ : ∀ i, Y i → ℝ) :
    marginalDualFunctional σ φ = ∑ i, ∫ y, φ i y ∂(σ i) :=
  rfl

/-- The zero potential family has dual functional value `0`. -/
@[simp]
theorem marginalDualFunctional_zero (σ : ∀ i, Measure (Y i)) :
    marginalDualFunctional σ (fun _ _ ↦ 0) = 0 := by
  simp [marginalDualFunctional_def]

/-- Additivity of `marginalDualFunctional` on coordinatewise integrable potentials. -/
theorem marginalDualFunctional_add {σ : ∀ i, Measure (Y i)} {φ ψ : ∀ i, Y i → ℝ}
    (hφ : ∀ i, Integrable (φ i) (σ i)) (hψ : ∀ i, Integrable (ψ i) (σ i)) :
    marginalDualFunctional σ (fun i y ↦ φ i y + ψ i y) =
      marginalDualFunctional σ φ + marginalDualFunctional σ ψ := by
  simp only [marginalDualFunctional_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ integral_add (hφ i) (hψ i)

/-- Scalar homogeneity of `marginalDualFunctional`. -/
theorem marginalDualFunctional_smul (σ : ∀ i, Measure (Y i)) (a : ℝ) (φ : ∀ i, Y i → ℝ) :
    marginalDualFunctional σ (fun i y ↦ a * φ i y) = a * marginalDualFunctional σ φ := by
  simp only [marginalDualFunctional_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [smul_eq_mul] using integral_smul a (φ i)

/-- Against any primal-feasible measure `μ`, the dual functional of integrable potentials equals
the `μ`-integral of their separable cost. -/
theorem marginalDualFunctional_eq_integral {σ : ∀ i, Measure (Y i)} {μ : Measure (∀ i, Y i)}
    (hμ : IsMarginalFeasible σ μ) {φ : ∀ i, Y i → ℝ} (hφ : ∀ i, Integrable (φ i) (σ i)) :
    marginalDualFunctional σ φ = ∫ y, separableCost φ y ∂μ := by
  have hint : ∀ i, Integrable (fun y : ∀ j, Y j ↦ φ i (y i)) μ := fun i ↦
    integrable_comp_eval_of_isMarginalFeasible hμ i (hφ i)
  have hsum : (fun y ↦ separableCost φ y) = fun y ↦ ∑ i, φ i (y i) := rfl
  rw [hsum, integral_finsetSum _ fun i _ ↦ hint i, marginalDualFunctional_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (hμ.integral_comp_eval i (hφ i).aestronglyMeasurable).symm

/-- Dual objective value set over coordinatewise integrable dual-feasible potentials. -/
def marginalDualValueSet (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) : Set ℝ :=
  {r : ℝ | ∃ φ : ∀ i, Y i → ℝ,
    IsMarginalDualFeasible c φ ∧ (∀ i, Integrable (φ i) (σ i)) ∧
      r = marginalDualFunctional σ φ}

/-- Membership characterization for `marginalDualValueSet`. -/
@[simp, grind =]
theorem mem_marginalDualValueSet_iff {σ : ∀ i, Measure (Y i)} {c : (∀ i, Y i) → ℝ} {r : ℝ} :
    r ∈ marginalDualValueSet σ c ↔
      ∃ φ : ∀ i, Y i → ℝ, IsMarginalDualFeasible c φ ∧ (∀ i, Integrable (φ i) (σ i)) ∧
        r = marginalDualFunctional σ φ :=
  Iff.rfl

/-- Optimal value `sSup (marginalDualValueSet σ c)` of the integrable multi-marginal dual LP. -/
noncomputable def marginalDualOptVal (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) : ℝ :=
  sSup (marginalDualValueSet σ c)

/-- Definitional equality for `marginalDualOptVal`. -/
theorem marginalDualOptVal_def (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) :
    marginalDualOptVal σ c = sSup (marginalDualValueSet σ c) :=
  rfl

/-- Dual objective value set over continuous integrable dual-feasible potentials. -/
def marginalDualContinuousValueSet [∀ i, TopologicalSpace (Y i)] (σ : ∀ i, Measure (Y i))
    (c : (∀ i, Y i) → ℝ) : Set ℝ :=
  {r : ℝ | ∃ φ : ∀ i, C(Y i, ℝ),
    IsMarginalDualFeasible c (fun i y ↦ φ i y) ∧ (∀ i, Integrable (φ i) (σ i)) ∧
      r = marginalDualFunctional σ (fun i y ↦ φ i y)}

/-- Membership characterization for `marginalDualContinuousValueSet`. -/
@[simp, grind =]
theorem mem_marginalDualContinuousValueSet_iff [∀ i, TopologicalSpace (Y i)]
    {σ : ∀ i, Measure (Y i)} {c : (∀ i, Y i) → ℝ} {r : ℝ} :
    r ∈ marginalDualContinuousValueSet σ c ↔
      ∃ φ : ∀ i, C(Y i, ℝ), IsMarginalDualFeasible c (fun i y ↦ φ i y) ∧
        (∀ i, Integrable (φ i) (σ i)) ∧ r = marginalDualFunctional σ (fun i y ↦ φ i y) :=
  Iff.rfl

/-- Optimal value `sSup (marginalDualContinuousValueSet σ c)` of the continuous multi-marginal
dual LP. -/
noncomputable def marginalDualContinuousOptVal [∀ i, TopologicalSpace (Y i)]
    (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) : ℝ :=
  sSup (marginalDualContinuousValueSet σ c)

/-- Definitional equality for `marginalDualContinuousOptVal`. -/
theorem marginalDualContinuousOptVal_def [∀ i, TopologicalSpace (Y i)]
    (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) :
    marginalDualContinuousOptVal σ c = sSup (marginalDualContinuousValueSet σ c) :=
  rfl

/-- Every continuous dual-feasible value is an integrable dual-feasible value. -/
theorem marginalDualContinuousValueSet_subset [∀ i, TopologicalSpace (Y i)]
    (σ : ∀ i, Measure (Y i)) (c : (∀ i, Y i) → ℝ) :
    marginalDualContinuousValueSet σ c ⊆ marginalDualValueSet σ c := by
  rintro r ⟨φ, hfeas, hint, rfl⟩
  exact ⟨fun i y ↦ φ i y, hfeas, hint, rfl⟩

/-- Exact duality gap identity between a primal-feasible measure and integrable potentials. -/
theorem marginal_duality_gap_identity {σ : ∀ i, Measure (Y i)} {μ : Measure (∀ i, Y i)}
    (hμ : IsMarginalFeasible σ μ) {c : (∀ i, Y i) → ℝ} (hc : Integrable c μ)
    {φ : ∀ i, Y i → ℝ} (hφ : ∀ i, Integrable (φ i) (σ i)) :
    ∫ y, c y ∂μ - marginalDualFunctional σ φ = ∫ y, (c y - separableCost φ y) ∂μ := by
  have hint_sep : Integrable (separableCost φ) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_comp_eval_of_isMarginalFeasible hμ i (hφ i)
  rw [marginalDualFunctional_eq_integral hμ hφ, integral_sub hc hint_sep]

/-- **Multi-marginal LP weak duality.** Every integrable dual-feasible potential family has dual
value at most the integral of the cost under every integrable primal-feasible measure. -/
theorem marginal_weak_duality {σ : ∀ i, Measure (Y i)} {μ : Measure (∀ i, Y i)}
    (hμ : IsMarginalFeasible σ μ) {c : (∀ i, Y i) → ℝ} (hc : Integrable c μ)
    {φ : ∀ i, Y i → ℝ} (hfeas : IsMarginalDualFeasible c φ)
    (hφ : ∀ i, Integrable (φ i) (σ i)) :
    marginalDualFunctional σ φ ≤ ∫ y, c y ∂μ := by
  rw [← sub_nonneg, marginal_duality_gap_identity hμ hc hφ]
  exact integral_nonneg fun y ↦ sub_nonneg.mpr (hfeas y)

/-- Optimal-value weak duality `marginalDualOptVal σ c ≤ marginalPrimalOptVal σ c` whenever both
value sets are nonempty. -/
theorem marginalDualOptVal_le_marginalPrimalOptVal {σ : ∀ i, Measure (Y i)}
    {c : (∀ i, Y i) → ℝ} (hp : (marginalPrimalValueSet σ c).Nonempty)
    (hd : (marginalDualValueSet σ c).Nonempty) :
    marginalDualOptVal σ c ≤ marginalPrimalOptVal σ c := by
  refine csSup_le hd ?_
  rintro r ⟨φ, hfeas, hφ, rfl⟩
  refine le_csInf hp ?_
  rintro s ⟨μ, hμ, hc, rfl⟩
  exact marginal_weak_duality hμ hc hfeas hφ

/-- Continuous dual optimal value is bounded above by the general integrable dual optimal value
when the continuous dual value set is nonempty and the integrable dual value set is bounded above.
-/
theorem marginalDualContinuousOptVal_le_marginalDualOptVal [∀ i, TopologicalSpace (Y i)]
    {σ : ∀ i, Measure (Y i)} {c : (∀ i, Y i) → ℝ}
    (hdc : (marginalDualContinuousValueSet σ c).Nonempty)
    (hbd : BddAbove (marginalDualValueSet σ c)) :
    marginalDualContinuousOptVal σ c ≤ marginalDualOptVal σ c :=
  csSup_le_csSup hbd hdc (marginalDualContinuousValueSet_subset σ c)

/-- **Complementary slackness.** A primal-feasible measure `μ` and integrable dual-feasible
potentials `φ` achieve zero duality gap if and only if `∑ i, φ i (y i) = c y` holds `μ`-almost
everywhere. -/
theorem marginal_complementary_slackness_iff {σ : ∀ i, Measure (Y i)}
    {μ : Measure (∀ i, Y i)} (hμ : IsMarginalFeasible σ μ) {c : (∀ i, Y i) → ℝ}
    (hc : Integrable c μ) {φ : ∀ i, Y i → ℝ} (hfeas : IsMarginalDualFeasible c φ)
    (hφ : ∀ i, Integrable (φ i) (σ i)) :
    marginalDualFunctional σ φ = ∫ y, c y ∂μ ↔ ∀ᵐ y ∂μ, separableCost φ y = c y := by
  have hint_sep : Integrable (separableCost φ) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_comp_eval_of_isMarginalFeasible hμ i (hφ i)
  have hsub_int : Integrable (fun y ↦ c y - separableCost φ y) μ := hc.sub hint_sep
  have hnonneg : 0 ≤ᵐ[μ] fun y ↦ c y - separableCost φ y :=
    Eventually.of_forall fun y ↦ sub_nonneg.mpr (hfeas y)
  rw [eq_comm, ← sub_eq_zero, marginal_duality_gap_identity hμ hc hφ,
    integral_eq_zero_iff_of_nonneg_ae hnonneg hsub_int]
  refine eventually_congr (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.zero_apply, separableCost_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end DualMeasure

end

end SeparableDualLP

/-! ### Prokhorov Primal Attainment and M. Riesz–RMK Strong Duality on Compact Spaces -/

section CompactStrongDuality

/-- Integrability of `C(X, ℝ)` against a finite measure on a compact space. -/
private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X, ℝ)) : Integrable (fun x ↦ f x) μ := by
  simpa only [integrableOn_univ] using
    f.continuous.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ

section ContinuousDualNonempty

variable {ι : Type*} {Y : ι → Type*}
  [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
  [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]

/-- Every continuous dual-feasible potential family on compact spaces gives a valid element of
`marginalDualContinuousValueSet` for finite marginals. -/
private lemma continuous_dual_nonempty_of_compact [Fintype ι] [Nonempty ι]
    (σ : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (σ i)] (c : C(∀ i, Y i, ℝ)) :
    (marginalDualContinuousValueSet σ c).Nonempty := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  by_cases hne : Nonempty (∀ i, Y i)
  · obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuous.continuousOn
    let φ : ∀ i, C(Y i, ℝ) :=
      Function.update (fun i ↦ (0 : C(Y i, ℝ))) i₀ (ContinuousMap.const _ (-K))
    refine ⟨marginalDualFunctional σ (fun i y ↦ φ i y), φ, fun y ↦ ?_,
      fun i ↦ integrable_of_continuous_compact (σ i) (φ i), rfl⟩
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [φ, hj])
      (fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim)]
    simp only [φ, Function.update_self, ContinuousMap.const_apply]
    have hy := hK y (Set.mem_univ y)
    rw [Real.norm_eq_abs] at hy
    linarith [neg_abs_le (c y)]
  · let φ : ∀ i, C(Y i, ℝ) := fun _ ↦ 0
    exact ⟨0, φ, fun y ↦ (hne ⟨y⟩).elim, fun i ↦ integrable_of_continuous_compact (σ i) (φ i),
      by simp [φ]⟩

/-- Nonnegativity on the extended partial linear map `Iπ.toPMap (separableSpan ι Y)` enlarged by
`c ∉ separableSpan ι Y` with value `marginalDualContinuousOptVal σ c`. -/
private lemma supSpanSingleton_nonneg_of_marginalDual [Fintype ι]
    [∀ i, SecondCountableTopology (Y i)]
    (σ : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (σ i)] {π : Measure (∀ i, Y i)}
    (hπ_feas : IsMarginalFeasible σ π) [IsFiniteMeasure π] (c : C(∀ i, Y i, ℝ))
    (hc_mem : c ∉ separableSpan ι Y)
    (hd_ne : (marginalDualContinuousValueSet σ c).Nonempty)
    (hd_bdd : BddAbove (marginalDualContinuousValueSet σ c))
    (Iπ : C(∀ i, Y i, ℝ) →ₗ[ℝ] ℝ) (hIπ_eq : ∀ h : C(∀ i, Y i, ℝ), Iπ h = ∫ y, h y ∂π) :
    let p₀ : C(∀ i, Y i, ℝ) →ₗ.[ℝ] ℝ := Iπ.toPMap (separableSpan ι Y)
    let p₁ : C(∀ i, Y i, ℝ) →ₗ.[ℝ] ℝ :=
      p₀.supSpanSingleton c (marginalDualContinuousOptVal σ c) (by simpa [p₀] using hc_mem)
    ∀ z : p₁.domain, (∀ y, 0 ≤ (z : C(∀ i, Y i, ℝ)) y) → 0 ≤ p₁ z := by
  intro p₀ p₁ ⟨z, hz⟩ hz_pos
  have hc_mem' : c ∉ p₀.domain := by simpa [p₀] using hc_mem
  have hdom : p₁.domain = p₀.domain ⊔ Submodule.span ℝ {c} :=
    LinearPMap.domain_supSpanSingleton p₀ c (marginalDualContinuousOptVal σ c) hc_mem'
  rw [hdom, Submodule.mem_sup] at hz
  obtain ⟨f, hf, g, hg, rfl⟩ := hz
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hg
  have hf_sep : f ∈ separableSpan ι Y := by simpa [p₀] using hf
  have h_eq : p₁ ⟨f + r • c, hdom ▸ Submodule.mem_sup.mpr
      ⟨f, hf, r • c, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, rfl⟩⟩ =
      Iπ f + r * marginalDualContinuousOptVal σ c := by
    simpa [p₁, p₀, LinearMap.toPMap_apply] using
      LinearPMap.supSpanSingleton_apply_mk p₀ c (marginalDualContinuousOptVal σ c) hc_mem' f hf r
  rw [h_eq]
  have hIπ_sep : ∀ φ : ∀ i, C(Y i, ℝ),
      Iπ (separableContinuousMap φ) = marginalDualFunctional σ (fun i y ↦ φ i y) := fun φ ↦ by
    rw [hIπ_eq, marginalDualFunctional_eq_integral hπ_feas
      fun i ↦ integrable_of_continuous_compact (σ i) (φ i)]; rfl
  have hIπ_mono : ∀ {f g : C(∀ i, Y i, ℝ)}, (∀ y, f y ≤ g y) → Iπ f ≤ Iπ g := fun hfg ↦ by
    rw [hIπ_eq, hIπ_eq]
    exact integral_mono (integrable_of_continuous_compact π _)
      (integrable_of_continuous_compact π _) hfg
  obtain ⟨φ, rfl⟩ := mem_separableSpan_iff.mp hf_sep
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · let t : ℝ := -r
    have ht_pos : 0 < t := neg_pos.mpr hr_neg
    have hc_le : ∀ y, c y ≤ (t⁻¹ • separableContinuousMap φ) y := fun y ↦ by
      have hz_y := hz_pos y
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hz_y ⊢
      have htc : t * c y ≤ separableContinuousMap φ y := by linarith
      calc c y = t⁻¹ * (t * c y) := by rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
        _ ≤ t⁻¹ * separableContinuousMap φ y :=
          mul_le_mul_of_nonneg_left htc (inv_nonneg.mpr ht_pos.le)
    have hd_le : marginalDualContinuousOptVal σ c ≤ Iπ (t⁻¹ • separableContinuousMap φ) := by
      refine csSup_le hd_ne fun val ⟨ψ, hψ_feas, _, hval⟩ ↦ hval ▸ ?_
      rw [← hIπ_sep ψ]
      exact hIπ_mono fun y ↦ (hψ_feas y).trans (hc_le y)
    rw [map_smul, smul_eq_mul] at hd_le
    have hmul := mul_le_mul_of_nonneg_left hd_le ht_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith [show r = -t by simp [t]]
  · simp only [zero_mul, add_zero, hIπ_eq]
    exact integral_nonneg fun y ↦ by simpa using hz_pos y
  · have hle_c : ∀ y, (-r⁻¹ • separableContinuousMap φ) y ≤ c y := fun y ↦ by
      have hz_y := hz_pos y
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hz_y ⊢
      have hrc : -(separableContinuousMap φ y) ≤ r * c y := by linarith
      calc (-r⁻¹) * separableContinuousMap φ y = r⁻¹ * (-(separableContinuousMap φ y)) := by ring
        _ ≤ r⁻¹ * (r * c y) := mul_le_mul_of_nonneg_left hrc (inv_nonneg.mpr hr_pos.le)
        _ = c y := by rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    obtain ⟨ψ, hψ_eq⟩ := mem_separableSpan_iff.mp (Submodule.smul_mem _ (-r⁻¹) hf)
    have hle_dStar :
        Iπ (-r⁻¹ • separableContinuousMap φ) ≤ marginalDualContinuousOptVal σ c := by
      rw [hψ_eq, hIπ_sep ψ]
      exact le_csSup hd_bdd ⟨ψ, fun y ↦ by simpa [hψ_eq] using hle_c y,
        fun i ↦ integrable_of_continuous_compact (σ i) (ψ i), rfl⟩
    rw [map_smul, smul_eq_mul] at hle_dStar
    have hmul := mul_le_mul_of_nonneg_left hle_dStar hr_pos.le
    rw [show r * (-r⁻¹ * Iπ (separableContinuousMap φ)) = -Iπ (separableContinuousMap φ) by
      field_simp [hr_pos.ne']] at hmul
    linarith

end ContinuousDualNonempty

variable {ι : Type*} {Y : ι → Type*}
  [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, SecondCountableTopology (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]

/-- On compact Hausdorff second-countable spaces, the primal feasible probability measures for
probability marginals form a weakly compact set. -/
theorem isCompact_isMarginalFeasible [Finite ι] {σ : ∀ i, ProbabilityMeasure (Y i)} :
    IsCompact {μ : ProbabilityMeasure (∀ i, Y i) |
      IsMarginalFeasible (fun i ↦ (σ i).toMeasure) μ.toMeasure} :=
  TauCeti.isCompact_setOfPred_isMultiCoupling fun _ ↦ IsTightMeasureSet.of_compactSpace

/-- **Prokhorov primal attainment for continuous costs on compact spaces.** When `ι` is nonempty and
finite and the finite marginals have equal total mass, a continuous cost attains its primal infimum
at a primal-feasible measure. -/
theorem exists_isLeast_marginalPrimalValueSet_of_continuous [Finite ι] [Nonempty ι]
    (σ : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (σ i)]
    (hmass : ∀ i j, σ i Set.univ = σ j Set.univ) (c : C(∀ i, Y i, ℝ)) :
    ∃ μ : Measure (∀ i, Y i), IsMarginalFeasible σ μ ∧ Integrable c μ ∧
      IsLeast (marginalPrimalValueSet σ c) (∫ y, c y ∂μ) := by
  have := Fintype.ofFinite ι
  let i₀ : ι := Classical.arbitrary ι
  let m : ℝ≥0∞ := σ i₀ Set.univ
  by_cases hm0 : m = 0
  · refine ⟨0, isMarginalFeasible_iff.mpr fun i ↦ ?_, integrable_zero_measure, ?_⟩
    · rw [Measure.map_zero]
      exact (Measure.measure_univ_eq_zero.mp ((hmass i i₀).trans hm0)).symm
    · refine ⟨⟨0, isMarginalFeasible_iff.mpr fun i ↦ ?_, integrable_zero_measure, rfl⟩, ?_⟩
      · rw [Measure.map_zero]
        exact (Measure.measure_univ_eq_zero.mp ((hmass i i₀).trans hm0)).symm
      · rintro _ ⟨μ, hμ, -, rfl⟩
        have hμ0 : μ Set.univ = 0 := (hμ.univ_eq i₀).trans hm0
        simp [Measure.measure_univ_eq_zero.mp hμ0]
  · have hmtop : m ≠ ⊤ := (measure_lt_top (σ i₀) Set.univ).ne
    have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmtop
    let σ' : ∀ i, Measure (Y i) := fun i ↦ m⁻¹ • σ i
    have hprob : ∀ i, IsProbabilityMeasure (σ' i) := fun i ↦ ⟨by
      simp only [σ', smul_apply, smul_eq_mul, hmass i i₀]
      exact ENNReal.inv_mul_cancel hm0 hmtop⟩
    have hK_bound : ∃ a : ℝ, ∀ y : ∀ i, Y i, a ≤ c y := by
      by_cases hne : Nonempty (∀ i, Y i)
      · obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuous.continuousOn
        refine ⟨-K, fun y ↦ ?_⟩
        have hy := hK y (Set.mem_univ y)
        rw [Real.norm_eq_abs] at hy
        linarith [neg_abs_le (c y)]
      · exact ⟨0, fun y ↦ (hne ⟨y⟩).elim⟩
    obtain ⟨a, ha⟩ := hK_bound
    let cPos : (∀ i, Y i) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (c y - a)
    have hcPos_cont : Continuous cPos :=
      ENNReal.continuous_ofReal.comp (c.continuous.sub continuous_const)
    have htight : ∀ i, IsTightMeasureSet {σ' i} := fun _ ↦ IsTightMeasureSet.of_compactSpace
    obtain ⟨γ', hγ'_feas, hγ'_min⟩ :=
      TauCeti.exists_isMultiCoupling_isMinOn_lintegral htight hcPos_cont.lowerSemicontinuous
    have hγ'_prob : IsProbabilityMeasure γ' := hγ'_feas.isProbabilityMeasure i₀
    let γ : Measure (∀ i, Y i) := m • γ'
    have hγ_feas : IsMarginalFeasible σ γ := by
      rw [isMarginalFeasible_iff]
      intro i
      rw [Measure.map_smul m (measurable_pi_apply i).aemeasurable, hγ'_feas.marginal_eq i]
      simp only [σ', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop, one_smul]
    have hγ_fin : IsFiniteMeasure γ := hγ_feas.isFiniteMeasure i₀
    have hγ_int : Integrable c γ := integrable_of_continuous_compact γ c
    refine ⟨γ, hγ_feas, hγ_int, ⟨⟨γ, hγ_feas, hγ_int, rfl⟩, ?_⟩⟩
    rintro _ ⟨μ, hμ_feas, -, rfl⟩
    let μ' : Measure (∀ i, Y i) := m⁻¹ • μ
    have hμ'_feas : TauCeti.Measure.IsMultiCoupling μ' σ' := ⟨fun i ↦ by
      rw [Measure.map_smul m⁻¹ (measurable_pi_apply i).aemeasurable, hμ_feas.marginal_eq i]⟩
    have hμ'_prob : IsProbabilityMeasure μ' := hμ'_feas.isProbabilityMeasure i₀
    have h_lint : ∫⁻ y, cPos y ∂γ' ≤ ∫⁻ y, cPos y ∂μ' := hγ'_min hμ'_feas
    have hγ'_int : Integrable (fun y ↦ c y - a) γ' :=
      (integrable_of_continuous_compact γ' c).sub (integrable_const a)
    have hμ'_int : Integrable (fun y ↦ c y - a) μ' :=
      (integrable_of_continuous_compact μ' c).sub (integrable_const a)
    have hγ'_nonneg : 0 ≤ᵐ[γ'] fun y ↦ c y - a := Eventually.of_forall fun y ↦ sub_nonneg.mpr (ha y)
    have hμ'_nonneg : 0 ≤ᵐ[μ'] fun y ↦ c y - a := Eventually.of_forall fun y ↦ sub_nonneg.mpr (ha y)
    have h_sub_le : ∫ y, (c y - a) ∂γ' ≤ ∫ y, (c y - a) ∂μ' := by
      rw [integral_eq_lintegral_of_nonneg_ae hγ'_nonneg hγ'_int.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae hμ'_nonneg hμ'_int.aestronglyMeasurable]
      exact ENNReal.toReal_mono ((hasFiniteIntegral_iff_ofReal hμ'_nonneg).mp
        hμ'_int.hasFiniteIntegral).ne h_lint
    have h_prob_le : ∫ y, c y ∂γ' ≤ ∫ y, c y ∂μ' := by
      rw [integral_sub (integrable_of_continuous_compact γ' c) (integrable_const a),
        integral_sub (integrable_of_continuous_compact μ' c) (integrable_const a),
        integral_const, integral_const] at h_sub_le
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        at h_sub_le
      linarith
    have h_scale_γ : ∫ y, c y ∂γ = m.toReal * ∫ y, c y ∂γ' := by
      simp [γ, integral_smul_measure, smul_eq_mul]
    have h_scale_μ : ∫ y, c y ∂μ' = m.toReal⁻¹ * ∫ y, c y ∂μ := by
      simp [μ', integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    rw [h_scale_γ]
    have hle := mul_le_mul_of_nonneg_left h_prob_le hm_pos.le
    rw [h_scale_μ, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hle
    exact hle

/-- **M. Riesz + Riesz–Markov–Kakutani attainment of the continuous dual value.** For a nonempty
finite family of finite Borel measures with equal total masses on compact Hausdorff
second-countable spaces and a continuous cost `c`, there exists a regular primal-feasible measure
`μ` whose integral equals `marginalDualContinuousOptVal σ c`. -/
theorem exists_regular_isMarginalFeasible_integral_eq_marginalDualContinuousOptVal
    [Fintype ι] [Nonempty ι] (σ : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (σ i)]
    (hmass : ∀ i j, σ i Set.univ = σ j Set.univ) (c : C(∀ i, Y i, ℝ)) :
    ∃ μ : Measure (∀ i, Y i), μ.Regular ∧ IsMarginalFeasible σ μ ∧ Integrable c μ ∧
      ∫ y, c y ∂μ = marginalDualContinuousOptVal σ c := by
  obtain ⟨π, hπ_feas, hπ_fin⟩ := exists_isMarginalFeasible_of_univ_eq σ hmass
  have hd_ne : (marginalDualContinuousValueSet σ c).Nonempty :=
    continuous_dual_nonempty_of_compact σ c
  have hπ_int : Integrable c π := integrable_of_continuous_compact π c
  have hd_bdd : BddAbove (marginalDualContinuousValueSet σ c) :=
    ⟨∫ y, c y ∂π, fun r ⟨φ, hfeas, hφ_int, hr⟩ ↦
      hr ▸ marginal_weak_duality hπ_feas hπ_int hfeas hφ_int⟩
  let dStar : ℝ := marginalDualContinuousOptVal σ c
  let Iπ : C(∀ i, Y i, ℝ) →ₗ[ℝ] ℝ :=
    { toFun h := ∫ y, h y ∂π
      map_add' h₁ h₂ := integral_add (integrable_of_continuous_compact π h₁)
        (integrable_of_continuous_compact π h₂)
      map_smul' a h := by
        simpa only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] using
          integral_smul a (fun y ↦ h y) }
  have hIπ_sep : ∀ (φ : ∀ i, C(Y i, ℝ)),
      Iπ (separableContinuousMap φ) = marginalDualFunctional σ (fun i y ↦ φ i y) := fun φ ↦
    (marginalDualFunctional_eq_integral hπ_feas
      fun i ↦ integrable_of_continuous_compact (σ i) (φ i)).symm
  have hIπ_mono : ∀ {f g : C(∀ i, Y i, ℝ)}, (∀ y, f y ≤ g y) → Iπ f ≤ Iπ g := fun hfg ↦
    integral_mono (integrable_of_continuous_compact π _)
      (integrable_of_continuous_compact π _) hfg
  by_cases hc_mem : c ∈ separableSpan ι Y
  · obtain ⟨φ, rfl⟩ := mem_separableSpan_iff.mp hc_mem
    have hc_mem_val : marginalDualFunctional σ (fun i y ↦ φ i y) ∈
        marginalDualContinuousValueSet σ (separableContinuousMap φ) :=
      ⟨φ, fun _ ↦ le_rfl, fun i ↦ integrable_of_continuous_compact (σ i) (φ i), rfl⟩
    have h_eq_dStar : Iπ (separableContinuousMap φ) = dStar := by
      rw [hIπ_sep φ]
      refine le_antisymm (le_csSup hd_bdd hc_mem_val)
        (csSup_le hd_ne fun r ⟨ψ, hψ_feas, _, hr⟩ ↦ ?_)
      rw [hr, ← hIπ_sep ψ, ← hIπ_sep φ]
      exact hIπ_mono fun y ↦ by simpa only [separableContinuousMap_apply] using hψ_feas y
    exact ⟨π, inferInstance, hπ_feas, hπ_int, h_eq_dStar⟩
  · let Kpos : PointedCone ℝ C(∀ i, Y i, ℝ) :=
      { carrier := {h : C(∀ i, Y i, ℝ) | ∀ y, 0 ≤ h y}
        zero_mem' := fun _ ↦ le_rfl
        smul_mem' := fun a {h} hh y ↦ mul_nonneg a.2 (hh y)
        add_mem' := fun {h₁ h₂} hh₁ hh₂ y ↦ add_nonneg (hh₁ y) (hh₂ y) }
    let p₀ : C(∀ i, Y i, ℝ) →ₗ.[ℝ] ℝ := Iπ.toPMap (separableSpan ι Y)
    have hc_mem' : c ∉ p₀.domain := by simpa [p₀] using hc_mem
    let p₁ : C(∀ i, Y i, ℝ) →ₗ.[ℝ] ℝ := p₀.supSpanSingleton c dStar hc_mem'
    have hp₁_nonneg : ∀ z : p₁.domain, (z : C(∀ i, Y i, ℝ)) ∈ Kpos → 0 ≤ p₁ z :=
      supSpanSingleton_nonneg_of_marginalDual σ hπ_feas c hc_mem hd_ne hd_bdd Iπ fun _ ↦ rfl
    have hp₁_dense : ∀ h : C(∀ i, Y i, ℝ), ∃ z : p₁.domain, (z : C(∀ i, Y i, ℝ)) + h ∈ Kpos := by
      intro h
      by_cases hne : Nonempty (∀ i, Y i)
      · obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
        let kConst : C(∀ i, Y i, ℝ) := ContinuousMap.const _ K
        have hk_mem : kConst ∈ p₁.domain := Submodule.mem_sup_left (const_mem_separableSpan K)
        refine ⟨⟨kConst, hk_mem⟩, fun y ↦ ?_⟩
        have hy := hK y (Set.mem_univ y)
        rw [Real.norm_eq_abs] at hy
        simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, kConst]
        linarith [neg_abs_le (h y)]
      · refine ⟨0, fun y ↦ (hne ⟨y⟩).elim⟩
    obtain ⟨Λ, hΛ_ext, hΛ_pos⟩ := riesz_extension Kpos p₁ hp₁_nonneg hp₁_dense
    obtain ⟨μ, hμ_reg, hμ_eq⟩ := LinearMap.exists_regular_integral_eq Λ fun h hh ↦ hΛ_pos h hh
    have hμ_fin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
    have hμ_feas : IsMarginalFeasible σ μ := by
      rw [isMarginalFeasible_iff]
      intro i
      have h_map_fin : IsFiniteMeasure (μ.map (Function.eval i)) :=
        Measure.isFiniteMeasure_map μ (Function.eval i)
      have h_map_reg : (μ.map (Function.eval i)).Regular := inferInstance
      have hσ_reg : (σ i).Regular := inferInstance
      refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
      let gC : C(Y i, ℝ) := g.toContinuousMap
      have hgC_mem : gC.comp (ContinuousMap.eval i) ∈ p₁.domain :=
        LinearPMap.domain_supSpanSingleton p₀ c dStar hc_mem' ▸
          Submodule.mem_sup_left (by simpa [p₀] using comp_eval_mem_separableSpan i gC)
      have hΛ_gC : Λ (gC.comp (ContinuousMap.eval i)) =
          Iπ (gC.comp (ContinuousMap.eval i)) := by
        rw [hΛ_ext ⟨_, hgC_mem⟩]
        exact LinearPMap.supSpanSingleton_apply_mk_of_mem p₀ dStar hc_mem'
          (by simpa [p₀] using comp_eval_mem_separableSpan i gC)
      have h_lhs : ∫ z, g z ∂(μ.map (Function.eval i)) =
          Λ (gC.comp (ContinuousMap.eval i)) := by
        change ∫ z, gC z ∂(μ.map (Function.eval i)) = Λ (gC.comp (ContinuousMap.eval i))
        rw [integral_map (measurable_pi_apply i).aemeasurable
          gC.continuous.aestronglyMeasurable, ← hμ_eq]
        rfl
      have h_rhs : ∫ z, g z ∂(σ i) = Iπ (gC.comp (ContinuousMap.eval i)) := by
        change ∫ z, gC z ∂(σ i) = Iπ (gC.comp (ContinuousMap.eval i))
        rw [← hπ_feas.marginal_eq i,
          integral_map (measurable_pi_apply i).aemeasurable gC.continuous.aestronglyMeasurable]
        rfl
      rw [h_lhs, hΛ_gC, h_rhs]
    have hc_mem_dom : c ∈ p₁.domain :=
      LinearPMap.domain_supSpanSingleton p₀ c dStar hc_mem' ▸
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)
    have hμ_c : ∫ y, c y ∂μ = dStar := by
      rw [hμ_eq c, hΛ_ext ⟨c, hc_mem_dom⟩]
      exact LinearPMap.supSpanSingleton_apply_self p₀ dStar hc_mem'
    exact ⟨μ, hμ_reg, hμ_feas, integrable_of_continuous_compact μ c, hμ_c⟩

/-- **Multi-marginal LP strong duality (continuous potentials).** On compact Hausdorff
second-countable spaces with equal-mass finite marginals and nonempty finite index set, the primal
and continuous-dual optimal values are equal. -/
theorem marginalPrimalOptVal_eq_marginalDualContinuousOptVal [Fintype ι] [Nonempty ι]
    (σ : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (σ i)]
    (hmass : ∀ i j, σ i Set.univ = σ j Set.univ) (c : C(∀ i, Y i, ℝ)) :
    marginalPrimalOptVal σ c = marginalDualContinuousOptVal σ c := by
  obtain ⟨μ, -, hμ_feas, hμ_int, hμ_eq⟩ :=
    exists_regular_isMarginalFeasible_integral_eq_marginalDualContinuousOptVal σ hmass c
  have hdc_ne : (marginalDualContinuousValueSet σ c).Nonempty :=
    continuous_dual_nonempty_of_compact σ c
  have hp_bdd : BddBelow (marginalPrimalValueSet σ c) := by
    obtain ⟨r₀, φ₀, hfeas₀, hφ₀_int, rfl⟩ := hdc_ne
    refine ⟨marginalDualFunctional σ (fun i y ↦ φ₀ i y), ?_⟩
    rintro s ⟨ν, hν_feas, hν_int, rfl⟩
    exact marginal_weak_duality hν_feas hν_int hfeas₀ hφ₀_int
  have hle_primal : marginalPrimalOptVal σ c ≤ marginalDualContinuousOptVal σ c := by
    rw [marginalPrimalOptVal_def, ← hμ_eq]
    exact csInf_le hp_bdd ⟨μ, hμ_feas, hμ_int, rfl⟩
  have hle_dual : marginalDualContinuousOptVal σ c ≤ marginalPrimalOptVal σ c := by
    refine csSup_le hdc_ne ?_
    rintro r ⟨φ, hfeas, hφ_int, rfl⟩
    refine le_csInf ⟨∫ y, c y ∂μ, μ, hμ_feas, hμ_int, rfl⟩ ?_
    rintro s ⟨ν, hν_feas, hν_int, rfl⟩
    exact marginal_weak_duality hν_feas hν_int hfeas hφ_int
  exact le_antisymm hle_primal hle_dual

/-- **Multi-marginal LP strong duality (integrable potentials).** On compact Hausdorff
second-countable spaces with equal-mass finite marginals and nonempty finite index set, the primal
and integrable-dual optimal values are equal. -/
theorem marginalPrimalOptVal_eq_marginalDualOptVal [Fintype ι] [Nonempty ι]
    (σ : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (σ i)]
    (hmass : ∀ i j, σ i Set.univ = σ j Set.univ) (c : C(∀ i, Y i, ℝ)) :
    marginalPrimalOptVal σ c = marginalDualOptVal σ c := by
  obtain ⟨μ, -, hμ_feas, hμ_int, hμ_eq⟩ :=
    exists_regular_isMarginalFeasible_integral_eq_marginalDualContinuousOptVal σ hmass c
  have hdc_ne : (marginalDualContinuousValueSet σ c).Nonempty :=
    continuous_dual_nonempty_of_compact σ c
  have hp_ne : (marginalPrimalValueSet σ c).Nonempty := ⟨∫ y, c y ∂μ, μ, hμ_feas, hμ_int, rfl⟩
  have hd_ne : (marginalDualValueSet σ c).Nonempty :=
    hdc_ne.mono (marginalDualContinuousValueSet_subset σ c)
  have hd_bdd : BddAbove (marginalDualValueSet σ c) := by
    refine ⟨∫ y, c y ∂μ, ?_⟩
    rintro r ⟨φ, hfeas, hφ_int, rfl⟩
    exact marginal_weak_duality hμ_feas hμ_int hfeas hφ_int
  have h1 : marginalDualContinuousOptVal σ c ≤ marginalDualOptVal σ c :=
    marginalDualContinuousOptVal_le_marginalDualOptVal hdc_ne hd_bdd
  have h2 : marginalDualOptVal σ c ≤ marginalPrimalOptVal σ c :=
    marginalDualOptVal_le_marginalPrimalOptVal hp_ne hd_ne
  rw [marginalPrimalOptVal_eq_marginalDualContinuousOptVal σ hmass c] at h2 ⊢
  exact le_antisymm h1 h2

/-- On compact Hausdorff second-countable spaces with equal-mass finite marginals, continuous
potentials and general integrable potentials attain the exact same dual supremum. -/
theorem marginalDualContinuousOptVal_eq_marginalDualOptVal [Fintype ι] [Nonempty ι]
    (σ : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (σ i)]
    (hmass : ∀ i j, σ i Set.univ = σ j Set.univ) (c : C(∀ i, Y i, ℝ)) :
    marginalDualContinuousOptVal σ c = marginalDualOptVal σ c := by
  rw [← marginalPrimalOptVal_eq_marginalDualContinuousOptVal σ hmass c,
    ← marginalPrimalOptVal_eq_marginalDualOptVal σ hmass c]

end CompactStrongDuality

/-! ### Tensor Subalgebra Density and $C_0$ Product-Measure Separation -/

section TensorAndProductSeparation

/-- Subalgebra of `C(∀ i, Y i, ℝ)` generated by single-coordinate continuous functions
`f ∘ eval i`. -/
def tensorSubalgebra (ι : Type*) (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)] :
    Subalgebra ℝ C(∀ i, Y i, ℝ) :=
  Algebra.adjoin ℝ {g : C(∀ i, Y i, ℝ) | ∃ (i : ι) (f : C(Y i, ℝ)),
    g = f.comp (ContinuousMap.eval i)}

/-- Defining equation for `tensorSubalgebra`. -/
theorem tensorSubalgebra_def (ι : Type*) (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)] :
    tensorSubalgebra ι Y = Algebra.adjoin ℝ {g : C(∀ i, Y i, ℝ) |
      ∃ (i : ι) (f : C(Y i, ℝ)), g = f.comp (ContinuousMap.eval i)} := rfl

/-- Every single-coordinate continuous function belongs to `tensorSubalgebra`. -/
theorem comp_eval_mem_tensorSubalgebra {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] (i : ι) (f : C(Y i, ℝ)) :
    f.comp (ContinuousMap.eval i) ∈ tensorSubalgebra ι Y :=
  Algebra.subset_adjoin ⟨i, f, rfl⟩

/-- Every finite coordinatewise product `y ↦ ∏ i, f i (y i)` belongs to `tensorSubalgebra`. -/
theorem prod_comp_eval_mem_tensorSubalgebra {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] (f : ∀ i, C(Y i, ℝ)) :
    (⟨fun y ↦ ∏ i, f i (y i), continuous_finsetProd _ fun i _ ↦
      (f i).continuous.comp (continuous_apply i)⟩ : C(∀ i, Y i, ℝ)) ∈ tensorSubalgebra ι Y := by
  have h_eq : (⟨fun y ↦ ∏ i, f i (y i), continuous_finsetProd _ fun i _ ↦
      (f i).continuous.comp (continuous_apply i)⟩ : C(∀ i, Y i, ℝ)) =
      ∏ i, (f i).comp (ContinuousMap.eval i) := by
    ext y
    simp
  rw [h_eq]
  exact Subalgebra.prod_mem (tensorSubalgebra ι Y) fun i _ ↦ comp_eval_mem_tensorSubalgebra i (f i)

/-- **Stone–Weierstrass density of the tensor subalgebra.** On a compact Hausdorff product of
spaces, `tensorSubalgebra` is uniformly dense in `C(∀ i, Y i, ℝ)`. -/
theorem tensorSubalgebra_topologicalClosure_eq_top {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)] :
    (tensorSubalgebra ι Y).topologicalClosure = ⊤ := by
  refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (tensorSubalgebra ι Y) fun x y hxy ↦ ?_
  have hcoord : ∃ i : ι, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨i, hne⟩ := hcoord
  obtain ⟨f, hfx, hfy, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hne)
  refine ⟨_, ⟨f.comp (ContinuousMap.eval i), comp_eval_mem_tensorSubalgebra i f, rfl⟩, ?_⟩
  simp only [ContinuousMap.comp_apply, ContinuousMap.eval_apply, hfx rfl, hfy rfl]
  norm_num

/-- Approximate the indicator of an open set on a locally compact Hausdorff second-countable space
pointwise from below by `C₀(X, ℝ)` functions bounded in `[0, 1]`. -/
private lemma exists_zeroAtInfty_tendsto_indicator_of_isOpen {X : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    {U : Set X} (hU : IsOpen U) :
    ∃ f : ℕ → C₀(X, ℝ), (∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (U.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let K : CompactExhaustion X := CompactExhaustion.choice X
  by_cases hUc : Uᶜ.Nonempty
  · let F : ℕ → Set X := fun n ↦ K n ∩ {x | (n + 1 : ℝ)⁻¹ ≤ Metric.infDist x Uᶜ}
    have hF_compact : ∀ n, IsCompact (F n) := fun n ↦
      (K.isCompact n).inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
    have hF_sub : ∀ n, F n ⊆ U := fun n x hx ↦ by
      by_contra hxU
      have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hxU
      have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      have hx2 := hx.2
      rw [Set.mem_ofPred_eq, h0] at hx2
      linarith
    choose f hf_one hf_supp hf_Icc using fun n ↦
      ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen
        (hF_compact n) hU (hF_sub n)
    refine ⟨f, hf_Icc, fun x ↦ ?_⟩
    by_cases hxU : x ∈ U
    · have h_pos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (by simpa using hxU)
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt h_pos
      obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp (K.iUnion_eq.symm ▸ Set.mem_univ x)
      refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
      have hxK : x ∈ K n := K.subset (le_of_max_le_right hn) hN₂
      have hn1 : (n + 1 : ℝ)⁻¹ ≤ Metric.infDist x Uᶜ := by
        have hle : ((N₁ : ℝ) + 1) ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ (le_of_max_le_left hn)
        have hinv : (n + 1 : ℝ)⁻¹ ≤ (N₁ + 1 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) hle
        exact hinv.trans (by simpa only [one_div] using hN₁.le)
      rw [hf_one n ⟨hxK, hn1⟩, Pi.one_apply, Set.indicator_of_mem hxU]
    · have hf0 : ∀ n, f n x = 0 := fun n ↦
        Function.notMem_support.mp fun hx ↦ hxU (hf_supp n hx)
      simp only [hf0, Set.indicator_of_notMem hxU]
      exact tendsto_const_nhds
  · have hU_univ : U = Set.univ := by
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
      exact hUc
    subst hU_univ
    choose f hf_one _ hf_Icc using fun n ↦
      ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen
        (K.isCompact n) isOpen_univ (Set.subset_univ (K n))
    refine ⟨f, hf_Icc, fun x ↦ ?_⟩
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (K.iUnion_eq.symm ▸ Set.mem_univ x)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    simp [hf_one n (K.subset hn hN)]

/-- Helper: two finite Borel measures on a locally compact Hausdorff second-countable product
space agreeing on all `C₀` products agree on all open rectangles. -/
private lemma measure_univ_pi_eq_of_integral_prod_eq_zeroAtInfty {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, T2Space (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {μ ν : Measure (∀ i, Y i)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ∀ i, C₀(Y i, ℝ), ∫ y, (∏ i, f i (y i)) ∂μ = ∫ y, (∏ i, f i (y i)) ∂ν)
    {U : ∀ i, Set (Y i)} (hU : ∀ i, IsOpen (U i)) :
    μ (Set.univ.pi U) = ν (Set.univ.pi U) := by
  choose f hf_Icc hf_lim using fun i ↦ exists_zeroAtInfty_tendsto_indicator_of_isOpen (hU i)
  let g : ℕ → (∀ i, Y i) → ℝ := fun n y ↦ ∏ i, f i n (y i)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) μ := fun n ↦
    (continuous_finsetProd _ fun i _ ↦
      (map_continuous (f i n)).comp (continuous_apply i)).aestronglyMeasurable
  have hg_meas_ν : ∀ n, AEStronglyMeasurable (g n) ν := fun n ↦
    (continuous_finsetProd _ fun i _ ↦
      (map_continuous (f i n)).comp (continuous_apply i)).aestronglyMeasurable
  have hg_bound : ∀ n y, ‖g n y‖ ≤ (1 : ℝ) := fun n y ↦ by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      rw [abs_of_nonneg (hf_Icc i n (y i)).1]
      exact (hf_Icc i n (y i)).2
  have hg_lim : ∀ y, Tendsto (fun n ↦ g n y) atTop
      (𝓝 ((Set.univ.pi U).indicator (fun _ ↦ (1 : ℝ)) y)) := fun y ↦ by
    have hprod : Tendsto (fun n ↦ g n y) atTop
        (𝓝 (∏ i, (U i).indicator (fun _ ↦ (1 : ℝ)) (y i))) :=
      tendsto_finsetProd _ fun i _ ↦ hf_lim i (y i)
    have hind : (∏ i, (U i).indicator (fun _ ↦ (1 : ℝ)) (y i)) =
        (Set.univ.pi U).indicator (fun _ ↦ (1 : ℝ)) y := by
      by_cases hy : y ∈ Set.univ.pi U
      · simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hy
        rw [Set.indicator_of_mem (by simpa [Set.mem_pi] using hy)]
        exact Finset.prod_eq_one fun i _ ↦ by simp [hy i]
      · simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy
        obtain ⟨i₀, hi₀⟩ := hy
        rw [Set.indicator_of_notMem (fun hmem ↦ hi₀ (Set.mem_pi.mp hmem i₀ (Set.mem_univ i₀)))]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rwa [← hind]
  have htend_μ : Tendsto (fun n ↦ ∫ y, g n y ∂μ) atTop
      (𝓝 (∫ y, (Set.univ.pi U).indicator (fun _ ↦ (1 : ℝ)) y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hg_meas (integrable_const 1)
      (fun n ↦ Eventually.of_forall (hg_bound n)) (Eventually.of_forall hg_lim)
  have htend_ν : Tendsto (fun n ↦ ∫ y, g n y ∂ν) atTop
      (𝓝 (∫ y, (Set.univ.pi U).indicator (fun _ ↦ (1 : ℝ)) y ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hg_meas_ν (integrable_const 1)
      (fun n ↦ Eventually.of_forall (hg_bound n)) (Eventually.of_forall hg_lim)
  have heq_seq : (fun n ↦ ∫ y, g n y ∂μ) = (fun n ↦ ∫ y, g n y ∂ν) :=
    funext fun n ↦ h (fun i ↦ f i n)
  rw [heq_seq] at htend_μ
  have h_int_eq := tendsto_nhds_unique htend_μ htend_ν
  have h_ind_eq : ∫ y, (Set.univ.pi U).indicator (fun _ ↦ (1 : ℝ)) y ∂μ =
      ∫ y, (Set.univ.pi U).indicator 1 y ∂μ := rfl
  have h_ind_eq' : ∫ y, (Set.univ.pi U).indicator (fun _ ↦ (1 : ℝ)) y ∂ν =
      ∫ y, (Set.univ.pi U).indicator 1 y ∂ν := rfl
  rw [h_ind_eq, h_ind_eq'] at h_int_eq
  have hm_pi : MeasurableSet (Set.univ.pi U) := MeasurableSet.univ_pi fun i ↦ (hU i).measurableSet
  rw [integral_indicator_one hm_pi, integral_indicator_one hm_pi, measureReal_def,
    measureReal_def] at h_int_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp h_int_eq

/-- **Separation of finite Borel measures by $C_0$ product expectations.** On a finite product of
locally compact Hausdorff second-countable Borel spaces, two finite measures agreeing on all
products `∏ i, f i (y i)` with `f i : C₀(Y i, ℝ)` are equal. -/
theorem eq_of_integral_prod_eq_zeroAtInfty {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, T2Space (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {μ ν : Measure (∀ i, Y i)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ∀ i, C₀(Y i, ℝ), ∫ y, (∏ i, f i (y i)) ∂μ = ∫ y, (∏ i, f i (y i)) ∂ν) :
    μ = ν := by
  let C : ∀ i, Set (Set (Y i)) := fun _ ↦ {U | IsOpen U}
  let rectSet : Set (Set (∀ i, Y i)) := Set.univ.pi '' Set.univ.pi C
  have hC_gen : ∀ i, MeasurableSpace.generateFrom (C i) = ‹∀ j, MeasurableSpace (Y j)› i :=
    fun i ↦ (BorelSpace.measurable_eq (α := Y i)).symm
  have hC_span : ∀ i, _root_.IsCountablySpanning (C i) := fun _ ↦
    ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, Set.iUnion_const Set.univ⟩
  have h_gen : MeasurableSpace.pi = MeasurableSpace.generateFrom rectSet :=
    (_root_.generateFrom_eq_pi hC_gen hC_span).symm
  have h_piSys : IsPiSystem rectSet := IsPiSystem.pi fun _ ↦ isPiSystem_isOpen
  have h_univ : μ Set.univ = ν Set.univ := by
    simpa using measure_univ_pi_eq_of_integral_prod_eq_zeroAtInfty h (U := fun _ ↦ Set.univ)
      fun _ ↦ isOpen_univ
  refine ext_of_generate_finite rectSet h_gen h_piSys ?_ h_univ
  rintro _ ⟨U, hU, rfl⟩
  rw [Set.mem_univ_pi] at hU
  exact measure_univ_pi_eq_of_integral_prod_eq_zeroAtInfty h hU

/-- **Product-measure characterization from $C_0$ coordinate expectations.** On a finite product of
locally compact Hausdorff second-countable Borel spaces, if a finite measure `μ` satisfies
`∫ y, ∏ i, f i (y i) ∂μ = ∏ i, ∫ y, f i y ∂(σ i)` for all `f i : C₀(Y i, ℝ)`, then
`μ = Measure.pi σ`. -/
theorem eq_pi_of_integral_prod_eq_zeroAtInfty {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, T2Space (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {μ : Measure (∀ i, Y i)} [IsFiniteMeasure μ]
    {σ : ∀ i, Measure (Y i)} [∀ i, IsFiniteMeasure (σ i)]
    (h : ∀ f : ∀ i, C₀(Y i, ℝ), ∫ y, (∏ i, f i (y i)) ∂μ = ∏ i, ∫ y, f i y ∂(σ i)) :
    μ = Measure.pi σ := by
  refine eq_of_integral_prod_eq_zeroAtInfty fun f ↦ ?_
  rw [h f, ← integral_fintype_prod_eq_prod fun i y ↦ f i y]

/-- **Integral identity from $C_0$ coordinate expectations.** Any finite measure satisfying the
product-expectation property on `C₀(Y i, ℝ)` integrates every function identically to
`Measure.pi σ`. -/
theorem integral_eq_integral_pi_of_integral_prod_eq_zeroAtInfty {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, T2Space (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (∀ i, Y i)} [IsFiniteMeasure μ]
    {σ : ∀ i, Measure (Y i)} [∀ i, IsFiniteMeasure (σ i)]
    (h : ∀ f : ∀ i, C₀(Y i, ℝ), ∫ y, (∏ i, f i (y i)) ∂μ = ∏ i, ∫ y, f i y ∂(σ i))
    (g : (∀ i, Y i) → E) :
    ∫ y, g y ∂μ = ∫ y, g y ∂(Measure.pi σ) := by
  rw [eq_pi_of_integral_prod_eq_zeroAtInfty h]

end TensorAndProductSeparation

/-! ### Non-Trivial Attainment and Sharpness Witnesses -/

section Witnesses

/-- Positive coupling witness: the correlated diagonal measure on `Fin 2 → Fin 2` is primal
feasible for uniform `Fin 2` marginals and differs from the independent product measure. -/
theorem exists_isMarginalFeasible_ne_pi :
    let σ : Fin 2 → Measure (Fin 2) :=
      fun _ ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    ∃ μ : Measure (Fin 2 → Fin 2), IsMarginalFeasible σ μ ∧ μ ≠ Measure.pi σ := by
  intro σ
  let d0 : Fin 2 → Fin 2 := fun _ ↦ 0
  let d1 : Fin 2 → Fin 2 := fun _ ↦ 1
  let μ : Measure (Fin 2 → Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac d0 +
    (1 / 2 : ℝ≥0∞) • Measure.dirac d1
  have hfeas : IsMarginalFeasible σ μ := by
    rw [isMarginalFeasible_iff]
    intro i
    rw [Measure.map_add _ _ (measurable_pi_apply i),
      Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
      Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
      Measure.map_dirac' (measurable_pi_apply i),
      Measure.map_dirac' (measurable_pi_apply i)]
  refine ⟨μ, hfeas, fun hpi ↦ ?_⟩
  let z : Fin 2 → Fin 2 := ![0, 1]
  have hz_μ : μ {z} = 0 := by
    have hne0 : z ≠ d0 := fun h ↦ by simpa [z, d0] using congrFun h 1
    have hne1 : z ≠ d1 := fun h ↦ by simpa [z, d1] using congrFun h 0
    simp [μ, hne0, hne1]
  have hσ_fin : ∀ i, IsFiniteMeasure (σ i) := fun _ ↦ ⟨by
    simp only [σ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top (by norm_num) (by norm_num),
      ENNReal.div_lt_top (by norm_num) (by norm_num)⟩⟩
  have hσ_sf : ∀ i, SigmaFinite (σ i) := fun i ↦ by have := hσ_fin i; infer_instance
  have hz_pi : Measure.pi σ {z} = (1 / 4 : ℝ≥0∞) := by
    rw [@Measure.pi_singleton _ _ _ _ σ hσ_sf z, Fin.prod_univ_two]
    have h0 : σ 0 {z 0} = (1 / 2 : ℝ≥0∞) := by
      simp [σ, z, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    have h1 : σ 1 {z 1} = (1 / 2 : ℝ≥0∞) := by
      simp [σ, z, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    rw [h0, h1]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      (by simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat]; norm_num)
  have heq := congrArg (fun ν : Measure (Fin 2 → Fin 2) ↦ ν {z}) hpi
  rw [hz_μ, hz_pi] at heq
  exact absurd (congrArg ENNReal.toReal heq) (by norm_num)

/-- Finite-space nonzero attainment witness: on `Fin 2 → Fin 2` with asymmetric marginals and
indicator mismatch cost `c y = if y 0 = y 1 then 0 else 1`, both primal and dual attain `1 / 4`. -/
theorem fin2_exact_attainment_witness :
    let σ : Fin 2 → Measure (Fin 2) :=
      ![(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1,
        (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1]
    let c : (Fin 2 → Fin 2) → ℝ := fun y ↦ if y 0 = y 1 then 0 else 1
    ∃ (μ : Measure (Fin 2 → Fin 2)) (φ : ∀ _ : Fin 2, Fin 2 → ℝ),
      IsMarginalFeasible σ μ ∧ Integrable c μ ∧
        IsMarginalDualFeasible c φ ∧ (∀ i, Integrable (φ i) (σ i)) ∧
        ∫ y, c y ∂μ = (1 / 4 : ℝ) ∧ marginalDualFunctional σ φ = (1 / 4 : ℝ) ∧
        marginalPrimalOptVal σ c = (1 / 4 : ℝ) ∧ marginalDualOptVal σ c = (1 / 4 : ℝ) := by
  intro σ c
  let p00 : Fin 2 → Fin 2 := ![0, 0]
  let p01 : Fin 2 → Fin 2 := ![0, 1]
  let p11 : Fin 2 → Fin 2 := ![1, 1]
  let μ : Measure (Fin 2 → Fin 2) :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac p00 + (1 / 4 : ℝ≥0∞) • Measure.dirac p01 +
      (1 / 2 : ℝ≥0∞) • Measure.dirac p11
  let φ : ∀ _ : Fin 2, Fin 2 → ℝ :=
    ![fun x ↦ if x = 0 then 1 else 0, fun y ↦ if y = 0 then -1 else 0]
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    finiteness⟩
  have hσ_fin : ∀ i, IsFiniteMeasure (σ i) := fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> refine ⟨?_⟩ <;>
    · simp only [σ, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
        smul_eq_mul, measure_univ, mul_one]
      finiteness
  have h_q : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ :=
    (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num)
  have h_t : (4 : ℝ≥0∞)⁻¹ + 2⁻¹ = 3 / 4 :=
    (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]; norm_num)
  have hμ_feas : IsMarginalFeasible σ μ := by
    rw [isMarginalFeasible_iff]
    intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · rw [Measure.map_add _ _ (measurable_pi_apply _), Measure.map_add _ _ (measurable_pi_apply _),
        Measure.map_smul _ (measurable_pi_apply _).aemeasurable,
        Measure.map_smul _ (measurable_pi_apply _).aemeasurable,
        Measure.map_smul _ (measurable_pi_apply _).aemeasurable,
        Measure.map_dirac' (measurable_pi_apply _), Measure.map_dirac' (measurable_pi_apply _),
        Measure.map_dirac' (measurable_pi_apply _)]
      refine Measure.ext_of_singleton fun x ↦ ?_
      (rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
        simp only [σ, p00, p01, p11, Matrix.cons_val_zero, Matrix.cons_val_one, one_div,
          Fin.isValue, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator_apply,
          Set.mem_singleton_iff, Pi.one_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add])
      first | exact h_q | exact h_t
  have hμ_int : Integrable c μ := Integrable.of_finite
  have hφ_int : ∀ i, Integrable (φ i) (σ i) := fun _ ↦ Integrable.of_finite
  have hφ_feas : IsMarginalDualFeasible c φ := by
    intro y
    rw [Fin.sum_univ_two]
    generalize ha : y 0 = a
    generalize hb : y 1 = b
    fin_cases a <;> fin_cases b <;> simp [φ, c, ha, hb]
  have h_primal_val : ∫ y, c y ∂μ = (1 / 4 : ℝ) := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [measureReal_def]
    have hμ_p01 : (μ {p01}).toReal = (1 / 4 : ℝ) := by
      have hp1 : p01 ≠ p00 := fun h ↦ by simpa [p01, p00] using congrFun h 1
      have hp2 : p01 ≠ p11 := fun h ↦ by simpa [p01, p11] using congrFun h 0
      simp [μ, Measure.dirac_apply' p01 (MeasurableSet.singleton p01), hp1, hp2]
    have hμ_p10 : μ {![1, 0]} = 0 := by
      have h1 : (![1, 0] : Fin 2 → Fin 2) ≠ p00 := fun h ↦ by simpa [p00] using congrFun h 0
      have h2 : (![1, 0] : Fin 2 → Fin 2) ≠ p01 := fun h ↦ by simpa [p01] using congrFun h 0
      have h3 : (![1, 0] : Fin 2 → Fin 2) ≠ p11 := fun h ↦ by simpa [p11] using congrFun h 1
      simp [μ, h1, h2, h3]
    have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc00 : c (![0, 0] : Fin 2 → Fin 2) = 0 := by simp [c]
    have hc11 : c (![1, 1] : Fin 2 → Fin 2) = 0 := by simp [c]
    have hc01 : c (![0, 1] : Fin 2 → Fin 2) = 1 := by simp [c]
    have hc10 : c (![1, 0] : Fin 2 → Fin 2) = 1 := by simp [c]
    rw [hc00, hc11, hc01, hc10, hμ_p10, show (p01 : Fin 2 → Fin 2) = ![0, 1] from rfl] at *
    simp [hμ_p01]
  have h_dual_val : marginalDualFunctional σ φ = (1 / 4 : ℝ) := by
    rw [marginalDualFunctional_def, Fin.sum_univ_two,
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [measureReal_def]
    have hs00 : (σ 0 {0}).toReal = (1 / 2 : ℝ) := by
      simp [σ, Measure.dirac_apply' (0 : Fin 2) (MeasurableSet.singleton 0)]
    have hs10 : (σ 1 {0}).toReal = (1 / 4 : ℝ) := by
      simp [σ, Measure.dirac_apply' (0 : Fin 2) (MeasurableSet.singleton 0)]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero,
      add_zero, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    rw [hs00, hs10]
    norm_num
  have hp_opt : marginalPrimalOptVal σ c = (1 / 4 : ℝ) := le_antisymm
    (by
      rw [marginalPrimalOptVal_def, ← h_primal_val]
      exact csInf_le ⟨1 / 4, fun s ⟨ν, hνf, hνi, hs⟩ ↦
        hs ▸ h_dual_val ▸ marginal_weak_duality hνf hνi hφ_feas hφ_int⟩ ⟨μ, hμ_feas, hμ_int, rfl⟩)
    (le_csInf ⟨1 / 4, μ, hμ_feas, hμ_int, h_primal_val.symm⟩ fun s ⟨ν, hνf, hνi, hs⟩ ↦
      hs ▸ h_dual_val ▸ marginal_weak_duality hνf hνi hφ_feas hφ_int)
  have hd_opt : marginalDualOptVal σ c = (1 / 4 : ℝ) := le_antisymm
    (csSup_le ⟨1 / 4, φ, hφ_feas, hφ_int, h_dual_val.symm⟩ fun r ⟨ψ, hψf, hψi, hr⟩ ↦
      hr ▸ h_primal_val ▸ marginal_weak_duality hμ_feas hμ_int hψf hψi)
    (by rw [marginalDualOptVal_def, ← h_dual_val]; exact le_csSup ⟨1 / 4, fun r ⟨ψ, hψf, hψi, hr⟩ ↦
      hr ▸ h_primal_val ▸ marginal_weak_duality hμ_feas hμ_int hψf hψi⟩ ⟨φ, hφ_feas, hφ_int, rfl⟩)
  exact ⟨μ, φ, hμ_feas, hμ_int, hφ_feas, hφ_int, h_primal_val, h_dual_val, hp_opt, hd_opt⟩

/-- Negative primal witness: mismatched marginal masses on `Fin 2 → Fin 2` preclude feasibility. -/
theorem exists_not_isMarginalFeasible_of_mismatched_mass :
    let σ : Fin 2 → Measure (Fin 2) := ![Measure.dirac 0, (2 : ℝ≥0∞) • Measure.dirac 0]
    (∀ μ : Measure (Fin 2 → Fin 2), ¬ IsMarginalFeasible σ μ) ∧
      marginalPrimalValueSet σ (0 : (Fin 2 → Fin 2) → ℝ) = ∅ := by
  intro σ
  have hne : σ 0 Set.univ ≠ σ 1 Set.univ := by simp [σ]
  refine ⟨not_isMarginalFeasible_of_univ_ne hne, ?_⟩
  ext r
  simp only [mem_marginalPrimalValueSet_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  exact fun μ hμ ↦ (not_isMarginalFeasible_of_univ_ne hne μ hμ).elim

/-- Dual unboundedness witness under mismatched marginal masses: on `Fin 2 → Fin 2` with `σ 0` of
mass `1`, `σ 1` of mass `2`, and cost `0`, dual-feasible values are unbounded above. -/
theorem unbounded_marginalDualValueSet_of_mismatched_mass :
    let σ : Fin 2 → Measure (Fin 2) := ![Measure.dirac 0, (2 : ℝ≥0∞) • Measure.dirac 0]
    ∀ M : ℝ, ∃ r ∈ marginalDualValueSet σ (0 : (Fin 2 → Fin 2) → ℝ), M < r := by
  intro σ M
  let a : ℝ := -(M + 1)
  let φ : Fin 2 → Fin 2 → ℝ := ![fun _ ↦ a, fun _ ↦ -a]
  have hfeas : IsMarginalDualFeasible (0 : (Fin 2 → Fin 2) → ℝ) φ := fun y ↦ by
    simp [Fin.sum_univ_two, φ, a]
  have hσ_fin : ∀ i, IsFiniteMeasure (σ i) := fun i ↦ by fin_cases i <;> exact ⟨by simp [σ]⟩
  have hint : ∀ i, Integrable (φ i) (σ i) := fun _ ↦ Integrable.of_finite
  refine ⟨marginalDualFunctional σ φ, ⟨φ, hfeas, hint, rfl⟩, ?_⟩
  rw [marginalDualFunctional_def, Fin.sum_univ_two]
  simp only [σ, φ, Matrix.cons_val_zero, Matrix.cons_val_one, integral_dirac,
    integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul, a]
  linarith

/-- Negative dual feasibility witness: `φ = 1` fails `IsMarginalDualFeasible 0 φ` on
`Fin 2 → Fin 2`. -/
theorem not_isMarginalDualFeasible_witness :
    ¬ IsMarginalDualFeasible (0 : (Fin 2 → Fin 2) → ℝ) (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)) := by
  intro h
  have h0 := h (fun _ ↦ 0)
  norm_num [Fin.sum_univ_two] at h0

/-- Unbounded cost sharpness witness: for a geometric probability marginal `σ 0` on `ℕ` with
weights `2 ^ (-(n + 1))` and unbounded cost `c y = -(2 ^ (y 0 + 1))`, no integrable dual-feasible
potential family exists (`marginalDualValueSet σ c = ∅`). -/
theorem empty_marginalDualValueSet_of_unbounded_cost :
    let σ₀ : Measure ℕ := Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n
    let σ : Fin 2 → Measure ℕ := ![σ₀, Measure.dirac 0]
    let c : (Fin 2 → ℕ) → ℝ := fun y ↦ -((2 : ℝ) ^ (y 0 + 1))
    IsProbabilityMeasure σ₀ ∧ marginalDualValueSet σ c = ∅ := by
  intro σ₀ σ c
  have hσ₀_prob : IsProbabilityMeasure σ₀ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, pow_succ, one_div]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    have h_sub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
    rw [h_sub]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  refine ⟨hσ₀_prob, ?_⟩
  ext r
  simp only [mem_marginalDualValueSet_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  rintro φ hfeas hint -
  have h_le : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) ≤ |φ 0 n| + |φ 1 0| := fun n ↦ by
    have hy := hfeas ![n, 0]
    rw [Fin.sum_univ_two] at hy
    have hval : φ 0 n + φ 1 0 ≤ -((2 : ℝ) ^ (n + 1)) := hy
    linarith [neg_abs_le (φ 0 n), neg_abs_le (φ 1 0)]
  have h_hint0_abs : Integrable (fun n : ℕ ↦ |φ 0 n|) σ₀ := by
    simpa [σ] using (hint 0).abs
  have : IsProbabilityMeasure σ₀ := hσ₀_prob
  have h_int0 : Integrable (fun n : ℕ ↦ |φ 0 n| + |φ 1 0|) σ₀ :=
    h_hint0_abs.add (integrable_const (|φ 1 0|))
  have h_int_pow : Integrable (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) σ₀ := by
    refine h_int0.mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact h_le n
  have h_sum := h_int_pow.summable_of_dirac
  have h_eq : (fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal * ‖(2 : ℝ) ^ (n + 1)‖) =
      fun _ ↦ (1 : ℝ) := by
    ext n
    rw [ENNReal.toReal_pow, Real.norm_of_nonneg (by positivity), ← mul_pow]
    have h12 : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    rw [h12]
    norm_num
  rw [h_eq] at h_sum
  exact one_ne_zero (tendsto_const_nhds_iff.mp h_sum.tendsto_atTop_zero)

/-- Unbounded cost sharpness on `ℝ × ℝ`: for `c y = -(y 0)^2 - (y 1)^2` and Dirac marginals at
`0`, unbounded integrable potentials achieve zero duality gap at `0`, while no bounded (or `C₀`)
potentials are dual feasible. -/
theorem not_bounded_isMarginalDualFeasible_of_neg_sq :
    let σ : Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let c : (Fin 2 → ℝ) → ℝ := fun y ↦ -(y 0) ^ 2 - (y 1) ^ 2
    (∀ φ : ∀ _ : Fin 2, ℝ →ᵇ ℝ, ¬ IsMarginalDualFeasible c (fun i y ↦ φ i y)) ∧
      (0 : ℝ) ∈ marginalPrimalValueSet σ c ∧ (0 : ℝ) ∈ marginalDualValueSet σ c := by
  intro σ c
  refine ⟨fun φ hfeas ↦ ?_, ?_, ?_⟩
  · let A : ℝ := ‖φ 0‖ + ‖φ 1‖
    let x : ℝ := A + 1
    have hx := hfeas ![x, 0]
    rw [Fin.sum_univ_two] at hx
    have h0 : -‖φ 0‖ ≤ φ 0 x :=
      neg_le_of_abs_le (BoundedContinuousFunction.norm_coe_le_norm (φ 0) x)
    have h1 : -‖φ 1‖ ≤ φ 1 0 :=
      neg_le_of_abs_le (BoundedContinuousFunction.norm_coe_le_norm (φ 1) 0)
    have hsq : x ≤ x ^ 2 := by
      have : 1 ≤ x := by linarith [norm_nonneg (φ 0), norm_nonneg (φ 1)]
      nlinarith
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero] at hx
    linarith
  · refine ⟨Measure.dirac (fun _ ↦ 0), isMarginalFeasible_iff.mpr fun i ↦ ?_,
      integrable_dirac (by simp), by simp [c]⟩
    simp [σ]
  · let φ : Fin 2 → ℝ → ℝ := fun _ x ↦ -(x ^ 2)
    refine ⟨φ, fun y ↦ ?_, fun _ ↦ integrable_dirac (by simp), ?_⟩
    · rw [Fin.sum_univ_two]
      simp [φ, c, sub_eq_add_neg]
    · simp [marginalDualFunctional_def, σ, φ]

/-- Empty index set sharpness: on `ι = Empty` with fiber `Fin 2`, `IsMarginalFeasible` imposes no
mass bound, giving unbounded-below primal values while dual feasibility is impossible. -/
theorem empty_index_unbounded_primal_infeasible_dual :
    let σ : ∀ _ : Empty, Measure (Fin 2) := isEmptyElim
    let c : (∀ _ : Empty, Fin 2) → ℝ := fun _ ↦ -1
    (∀ M : ℝ, ∃ r ∈ marginalPrimalValueSet σ c, r < M) ∧
      (∀ φ : ∀ _ : Empty, Fin 2 → ℝ, ¬ IsMarginalDualFeasible c φ) := by
  intro σ c
  refine ⟨fun M ↦ ?_, fun φ hfeas ↦ ?_⟩
  · let k : ℕ := Nat.floor (max (-M) 0) + 1
    let μ : Measure (∀ _ : Empty, Fin 2) := (k : ℝ≥0∞) • Measure.dirac isEmptyElim
    have hfeas_μ : IsMarginalFeasible σ μ := isMarginalFeasible_iff.mpr fun i ↦ isEmptyElim i
    have hfin_μ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    refine ⟨∫ y, c y ∂μ, ⟨μ, hfeas_μ, integrable_const (-1), rfl⟩, ?_⟩
    change ∫ y, (-1 : ℝ) ∂μ < M
    rw [integral_const]
    simp only [μ, smul_apply, smul_eq_mul, measure_univ, mul_one, measureReal_def,
      ENNReal.toReal_natCast]
    have hk : max (-M) 0 < (k : ℝ) := by simpa [k] using Nat.lt_floor_add_one (max (-M) 0)
    have hM : -M < (k : ℝ) := lt_of_le_of_lt (le_max_left (-M) 0) hk
    nlinarith
  · have h0 := hfeas isEmptyElim
    norm_num [c] at h0

/-- Infinite-measure sharpness for $C_0$ product-measure separation on `Fin 2 → ℝ`: the distinct
infinite Dirac measures `μ₁ = ⊤ • dirac 0` and `μ₂ = ⊤ • dirac 1` both have zero Bochner integral
against every `f : Fin 2 → C₀(ℝ, ℝ)` product (by default-zero totalization), matching each other
and the finite marginals `σ = ![Measure.dirac 0, 0]`, yet `μ₁ ≠ μ₂` and `μ₁ ≠ Measure.pi σ`. -/
theorem infinite_measure_eq_zero_integral_prod_zeroAtInfty :
    let μ₁ : Measure (Fin 2 → ℝ) := (⊤ : ℝ≥0∞) • Measure.dirac (fun _ ↦ 0)
    let μ₂ : Measure (Fin 2 → ℝ) := (⊤ : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1)
    let σ : Fin 2 → Measure ℝ := ![Measure.dirac 0, 0]
    (∀ i, IsFiniteMeasure (σ i)) ∧
      (∀ f : Fin 2 → C₀(ℝ, ℝ), ∫ y, (∏ i, f i (y i)) ∂μ₁ = ∫ y, (∏ i, f i (y i)) ∂μ₂) ∧
      (∀ f : Fin 2 → C₀(ℝ, ℝ), ∫ y, (∏ i, f i (y i)) ∂μ₁ = ∏ i, ∫ y, f i y ∂(σ i)) ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ Measure.pi σ := by
  intro μ₁ μ₂ σ
  have hσ_fin : ∀ i, IsFiniteMeasure (σ i) := fun i ↦ by fin_cases i <;> exact ⟨by simp [σ]⟩
  have h_top_dirac_zero : ∀ (a : Fin 2 → ℝ) (f : Fin 2 → C₀(ℝ, ℝ)),
      ∫ y, (∏ i, f i (y i)) ∂((⊤ : ℝ≥0∞) • Measure.dirac a) = 0 := fun a f ↦ by
    by_cases ha : ∏ i, f i (a i) = 0
    · refine integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null (t := ({a} : Set (Fin 2 → ℝ))ᶜ)
        (fun _ hy hmem ↦ hy (by rw [Set.mem_singleton_iff.mp hmem]; exact ha)) ?_))
      simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton a).compl]
    · refine integral_undef fun hint ↦ hint.hasFiniteIntegral.ne ?_
      rw [lintegral_smul_measure, lintegral_dirac]
      exact ENNReal.top_mul (by simpa [eNorm_ne_zero] using ha)
  refine ⟨hσ_fin, fun f ↦ by rw [h_top_dirac_zero, h_top_dirac_zero],
    fun f ↦ by rw [h_top_dirac_zero, Fin.prod_univ_two]; simp [σ], fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hne : (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ (fun _ : Fin 2 ↦ (0 : ℝ)) :=
      fun h ↦ by simpa using congrFun h 0
    have h0 := congrArg (fun ν : Measure (Fin 2 → ℝ) ↦ ν {fun _ ↦ 0}) heq
    simp [μ₁, μ₂, Measure.dirac_apply' _ (MeasurableSet.singleton _), hne] at h0
  · have hσ_sf : ∀ i, SigmaFinite (σ i) := fun i ↦ by have := hσ_fin i; infer_instance
    have h0 := congrArg (fun ν : Measure (Fin 2 → ℝ) ↦ ν Set.univ) heq
    rw [@Measure.pi_univ _ _ _ _ σ hσ_sf, Fin.prod_univ_two] at h0
    simp [μ₁, σ] at h0

end Witnesses

end MeasureTheory
