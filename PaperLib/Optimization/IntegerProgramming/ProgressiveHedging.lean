module

public import PaperLib.Optimization.Benders.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Progressive Hedging Decomposition and Scenario Bundle Splitting

Reusable optimization infrastructure over `ℝ` under standard Lean axioms for scenario-based and
bundle-based Progressive Hedging (Rockafellar and Wets, 1991; Crainic, Hewitt, and Rei, 2014;
Gade et al., 2016) on two-stage stochastic mixed-binary programs:

1. **Scenario probability weights, bundle partitions, and weighted averages**: `IsProbWeight`,
   `bundleWeight`, `IsBundlePartition`, `scenarioAvg`, normalization and zero-guarded
   conditional-expectation identities (`sum_bundleWeight_eq_one`, `sum_div_bundleWeight_eq_one`,
   `sum_bundleWeight_mul_cond_eq`), and linearity of `scenarioAvg`.
2. **Two-stage extensive form, bundle splitting, and relaxation bounds**: `extensiveObj` (via
   `PaperLib.Optimization.weightedRecourse`), `bundleObj`, `bundleRelaxObj`, `singleScenarioObj`,
   `IsNonAnticipative`, feasibility splitting (`extensiveFeasible_iff_bundleSplit`), objective
   reconstruction (`sum_bundleWeight_mul_bundleObj_eq_extensiveObj`), and the relaxation hierarchy
   `singleScenarioRelaxation ≤ bundleRelaxation ≤ extensive`.
3. **Progressive Hedging penalties, dual invariant, and consensus exactness**: `phQuadPenalty`,
   `phLinearPenalty`, `phQuadShift`, `phAvg`, and `phPriceUpdate` on any finite coordinate subset
   `S : Finset ι`; exact binary linearization (`phQuadPenalty_eq_phLinearPenalty_add`,
   `isMinOn_phQuad_iff_phLinear`) with a strict `Fin 1` fractional counterexample for `ρ > 0`;
   multi-step dual zero-sum invariance (`phPriceUpdate_weighted_sum_eq_zero`,
   `phPriceUpdate_iterate_weighted_sum_eq_zero`); Lagrangian dual lower bounds
   (`ph_dual_lower_bound`); consensus exactness (`ph_consensus_feasible_and_exact`); and
   $\varepsilon$-optimality gap certificates via `Optimization.relativeOptimalityGap`.
4. **Nontrivial `Fin 2` Progressive Hedging witness**: `exists_nontrivial_ph_fin2_witness`.

## Main declarations

- **Weights, bundles & averages**: `IsProbWeight`, `bundleWeight`, `IsBundlePartition`,
  `scenarioAvg`, `bundleWeight_nonneg`, `sum_bundleWeight_eq_one`, `sum_div_bundleWeight_eq_one`,
  `sum_bundleWeight_mul_cond_eq`, `scenarioAvg_const`, `scenarioAvg_add`, `scenarioAvg_smul`.
- **Extensive form & splitting**: `extensiveObj`, `bundleObj`, `bundleRelaxObj`,
  `singleScenarioObj`, `IsNonAnticipative`, `ExtensiveFeasible`, `BundleFeasible`,
  `SingleScenarioFeasible`, `extensiveFeasible_iff_bundleSplit`,
  `sum_bundleWeight_mul_bundleObj_eq_extensiveObj`, `bundleRelaxation_le_extensive`,
  `sInf_bundleRelaxation_le_extensive`, `singleScenarioRelaxation_le_bundleRelaxation`,
  `sInf_singleScenarioRelaxation_le_bundleRelaxation`.
- **PH penalties, updates & duality**: `phQuadPenalty`, `phLinearPenalty`, `phQuadShift`,
  `phAvg`, `phPriceUpdate`, `phQuadPenalty_eq_phLinearPenalty_add`, `isMinOn_phQuad_iff_phLinear`,
  `exists_nonbinary_phQuad_not_isMinOn_phLinear`, `phPriceUpdate_weighted_sum_eq_zero`,
  `phPriceUpdate_iterate_weighted_sum_eq_zero`, `phPriceUpdate_natIterate_weighted_sum_eq_zero`,
  `ph_dual_lower_bound`, `ph_consensus_feasible_and_exact`, `ph_dual_relativeOptimalityGap`.
- **Witness**: `exists_nontrivial_ph_fin2_witness`.
-/

public section

namespace Optimization

open PaperLib.Optimization (weightedRecourse weightedRecourse_apply
  eps_optimal_of_relativeOptimalityGap_le)

/-! ### 1. Scenario probability weights, bundle partitions, and weighted averages -/

section WeightsAndPartitions

variable {Ω Ξ ι : Type*}

/-- Probability weight predicate on `Ω`: nonnegative weights summing to `1`. -/
def IsProbWeight [Fintype Ω] (p : Ω → ℝ) : Prop := (∀ ω : Ω, 0 ≤ p ω) ∧ ∑ ω : Ω, p ω = 1

lemma isProbWeight_def [Fintype Ω] (p : Ω → ℝ) :
    IsProbWeight p = ((∀ ω : Ω, 0 ≤ p ω) ∧ ∑ ω : Ω, p ω = 1) := by rfl

@[simp, grind =] lemma isProbWeight_iff [Fintype Ω] {p : Ω → ℝ} :
    IsProbWeight p ↔ (∀ ω : Ω, 0 ≤ p ω) ∧ ∑ ω : Ω, p ω = 1 := Iff.rfl

/-- Every probability weight is nonnegative. -/
theorem IsProbWeight.nonneg [Fintype Ω] {p : Ω → ℝ} (hp : IsProbWeight p) (ω : Ω) : 0 ≤ p ω :=
  hp.1 ω

/-- Probability weights sum to `1`. -/
theorem IsProbWeight.sum_eq_one [Fintype Ω] {p : Ω → ℝ} (hp : IsProbWeight p) :
    ∑ ω : Ω, p ω = 1 := hp.2

/-- Any finite index type admitting a probability weight vector is nonempty. -/
theorem IsProbWeight.nonempty [Fintype Ω] {p : Ω → ℝ} (hp : IsProbWeight p) : Nonempty Ω := by
  by_contra hEmpty
  have := not_nonempty_iff.mp hEmpty
  have h0 : ∑ ω : Ω, p ω = 0 := by simp [Finset.univ_eq_empty]
  linarith [hp.sum_eq_one]

/-- Total probability weight `∑ ω ∈ ξ, p ω` of a finite scenario bundle `ξ : Finset Ω`. -/
def bundleWeight (p : Ω → ℝ) (ξ : Finset Ω) : ℝ := ∑ ω ∈ ξ, p ω

lemma bundleWeight_def (p : Ω → ℝ) (ξ : Finset Ω) : bundleWeight p ξ = ∑ ω ∈ ξ, p ω := by rfl

@[simp, grind =] lemma bundleWeight_apply (p : Ω → ℝ) (ξ : Finset Ω) :
    bundleWeight p ξ = ∑ ω ∈ ξ, p ω := by rfl

/-- Nonnegativity of `bundleWeight` when every weight in `ξ` is nonnegative. -/
theorem bundleWeight_nonneg {p : Ω → ℝ} {ξ : Finset Ω} (hp : ∀ ω ∈ ξ, 0 ≤ p ω) :
    0 ≤ bundleWeight p ξ := Finset.sum_nonneg hp

/-- Conditional weights `p ω / bundleWeight p ξ` on `ξ` sum to `1` when `0 < bundleWeight p ξ`. -/
theorem sum_div_bundleWeight_eq_one {p : Ω → ℝ} {ξ : Finset Ω} (hPos : 0 < bundleWeight p ξ) :
    ∑ ω ∈ ξ, p ω / bundleWeight p ξ = 1 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← bundleWeight_apply, mul_inv_cancel₀ hPos.ne']

/-- Reweighting conditional expectations by `bundleWeight p ξ` recovers `∑ ω ∈ ξ, p ω * g ω`,
guarding `bundleWeight p ξ = 0` via `∀ ω ∈ ξ, 0 ≤ p ω`. -/
theorem sum_bundleWeight_mul_cond_eq {p : Ω → ℝ} {ξ : Finset Ω}
    (hp : ∀ ω ∈ ξ, 0 ≤ p ω) (g : Ω → ℝ) :
    bundleWeight p ξ * ∑ ω ∈ ξ, (p ω / bundleWeight p ξ) * g ω = ∑ ω ∈ ξ, p ω * g ω := by
  by_cases hZero : bundleWeight p ξ = 0
  · have hAllZero : ∀ ω ∈ ξ, p ω = 0 := by
      rw [bundleWeight_apply] at hZero
      exact (Finset.sum_eq_zero_iff_of_nonneg hp).mp hZero
    rw [hZero, zero_mul]
    exact (Finset.sum_eq_zero fun ω hω ↦ by simp [hAllZero ω hω]).symm
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by field_simp [hZero]

/-- Bundle partition predicate: every scenario `ω : Ω` lies in a unique bundle `B ξ`. -/
def IsBundlePartition (B : Ξ → Finset Ω) : Prop := ∀ ω : Ω, ∃! ξ : Ξ, ω ∈ B ξ

lemma isBundlePartition_def (B : Ξ → Finset Ω) :
    IsBundlePartition B = (∀ ω : Ω, ∃! ξ : Ξ, ω ∈ B ξ) := by rfl

@[simp, grind =] lemma isBundlePartition_iff {B : Ξ → Finset Ω} :
    IsBundlePartition B ↔ ∀ ω : Ω, ∃! ξ : Ξ, ω ∈ B ξ := Iff.rfl

/-- Distinct bundles in a bundle partition are disjoint. -/
theorem IsBundlePartition.disjoint {B : Ξ → Finset Ω} (hB : IsBundlePartition B)
    {ξ₁ ξ₂ : Ξ} (hne : ξ₁ ≠ ξ₂) : Disjoint (B ξ₁) (B ξ₂) :=
  Finset.disjoint_left.mpr fun ω h1 h2 ↦ hne ((hB ω).unique h1 h2)

/-- The unique bundle index containing `ω : Ω` under a bundle partition `B`. -/
noncomputable def IsBundlePartition.bundleOf {B : Ξ → Finset Ω} (hB : IsBundlePartition B)
    (ω : Ω) : Ξ := (hB ω).exists.choose

/-- `ω` belongs to `B (hB.bundleOf ω)`. -/
theorem IsBundlePartition.mem_bundleOf {B : Ξ → Finset Ω} (hB : IsBundlePartition B) (ω : Ω) :
    ω ∈ B (hB.bundleOf ω) := (hB ω).exists.choose_spec

/-- Uniqueness of `hB.bundleOf`: `ω ∈ B ξ` implies `hB.bundleOf ω = ξ`. -/
theorem IsBundlePartition.bundleOf_eq {B : Ξ → Finset Ω} (hB : IsBundlePartition B)
    {ω : Ω} {ξ : Ξ} (hω : ω ∈ B ξ) : hB.bundleOf ω = ξ :=
  (hB ω).unique (hB.mem_bundleOf ω) hω

/-- Partition summation identity: `∑ ξ, ∑ ω ∈ B ξ, f ω = ∑ ω, f ω`. -/
theorem IsBundlePartition.sum_sum_eq [Fintype Ω] [Fintype Ξ] {B : Ξ → Finset Ω}
    (hB : IsBundlePartition B) (f : Ω → ℝ) :
    ∑ ξ : Ξ, ∑ ω ∈ B ξ, f ω = ∑ ω : Ω, f ω := by
  classical
  have hBi : Finset.univ.biUnion B = (Finset.univ : Finset Ω) := by
    ext ω; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨hB.bundleOf ω, hB.mem_bundleOf ω⟩
  rw [← hBi]; exact (Finset.sum_biUnion fun ξ₁ _ ξ₂ _ hne ↦ hB.disjoint hne).symm

/-- Under a bundle partition `B` and probability weights `p`, the bundle weights sum to `1`. -/
theorem sum_bundleWeight_eq_one [Fintype Ω] [Fintype Ξ] {p : Ω → ℝ} {B : Ξ → Finset Ω}
    (hp : IsProbWeight p) (hB : IsBundlePartition B) : ∑ ξ : Ξ, bundleWeight p (B ξ) = 1 := by
  simp only [bundleWeight_apply]; rw [hB.sum_sum_eq p, hp.sum_eq_one]

/-- Scenario-weighted coordinate average `∑ ω, p ω * x ω i`. -/
def scenarioAvg [Fintype Ω] (p : Ω → ℝ) (x : Ω → ι → ℝ) (i : ι) : ℝ := ∑ ω : Ω, p ω * x ω i

lemma scenarioAvg_def [Fintype Ω] (p : Ω → ℝ) (x : Ω → ι → ℝ) (i : ι) :
    scenarioAvg p x i = ∑ ω : Ω, p ω * x ω i := by rfl

@[simp, grind =] lemma scenarioAvg_apply [Fintype Ω] (p : Ω → ℝ) (x : Ω → ι → ℝ) (i : ι) :
    scenarioAvg p x i = ∑ ω : Ω, p ω * x ω i := by rfl

/-- When `∑ ω, p ω = 1`, the scenario average of a constant vector family `x₀` is `x₀`. -/
theorem scenarioAvg_const [Fintype Ω] {p : Ω → ℝ} (hp : ∑ ω : Ω, p ω = 1)
    (x₀ : ι → ℝ) (i : ι) : scenarioAvg p (fun _ ↦ x₀) i = x₀ i := by
  rw [scenarioAvg_apply, ← Finset.sum_mul, hp, one_mul]

/-- Additivity of `scenarioAvg` in the vector family `x`. -/
theorem scenarioAvg_add [Fintype Ω] (p : Ω → ℝ) (x y : Ω → ι → ℝ) (i : ι) :
    scenarioAvg p (fun ω j ↦ x ω j + y ω j) i = scenarioAvg p x i + scenarioAvg p y i := by
  simp only [scenarioAvg_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `scenarioAvg` in the vector family `x`. -/
theorem scenarioAvg_smul [Fintype Ω] (p : Ω → ℝ) (c : ℝ) (x : Ω → ι → ℝ) (i : ι) :
    scenarioAvg p (fun ω j ↦ c * x ω j) i = c * scenarioAvg p x i := by
  simp only [scenarioAvg_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

end WeightsAndPartitions

/-! ### 2. Two-stage extensive form, bundle splitting, and relaxation bounds -/

section BundleSplitting

variable {Ω Ξ X Y : Type*}

/-- Extensive-form objective `c x + ∑ ω, p ω * q ω x (y ω)`, built on `weightedRecourse`. -/
noncomputable def extensiveObj [Fintype Ω] (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (x : X) (y : Ω → Y) : ℝ :=
  c x + weightedRecourse p (fun ω (xy : X × (Ω → Y)) ↦ q ω xy.1 (xy.2 ω)) (x, y)

lemma extensiveObj_def [Fintype Ω] (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (x : X) (y : Ω → Y) : extensiveObj p c q x y =
      c x + weightedRecourse p (fun ω (xy : X × (Ω → Y)) ↦ q ω xy.1 (xy.2 ω)) (x, y) := by rfl

@[simp, grind =] lemma extensiveObj_apply [Fintype Ω] (p : Ω → ℝ) (c : X → ℝ)
    (q : Ω → X → Y → ℝ) (x : X) (y : Ω → Y) :
    extensiveObj p c q x y = c x + ∑ ω : Ω, p ω * q ω x (y ω) := by
  rw [extensiveObj_def, weightedRecourse_apply]

/-- Conditional two-stage recourse objective on a scenario bundle `ξ : Finset Ω`. -/
noncomputable def bundleObj (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (ξ : Finset Ω) (x : X) (y : Ω → Y) : ℝ :=
  c x + ∑ ω ∈ ξ, (p ω / bundleWeight p ξ) * q ω x (y ω)

lemma bundleObj_def (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (ξ : Finset Ω) (x : X) (y : Ω → Y) :
    bundleObj p c q ξ x y = c x + ∑ ω ∈ ξ, (p ω / bundleWeight p ξ) * q ω x (y ω) := by rfl

@[simp, grind =] lemma bundleObj_apply (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (ξ : Finset Ω) (x : X) (y : Ω → Y) :
    bundleObj p c q ξ x y = c x + ∑ ω ∈ ξ, (p ω / bundleWeight p ξ) * q ω x (y ω) := by rfl

/-- Bundle-split relaxation objective aggregating `bundleWeight p (B ξ) * bundleObj ...`. -/
noncomputable def bundleRelaxObj [Fintype Ξ] (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (B : Ξ → Finset Ω) (x : Ξ → X) (y : Ω → Y) : ℝ :=
  ∑ ξ : Ξ, bundleWeight p (B ξ) * bundleObj p c q (B ξ) (x ξ) y

lemma bundleRelaxObj_def [Fintype Ξ] (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (B : Ξ → Finset Ω) (x : Ξ → X) (y : Ω → Y) : bundleRelaxObj p c q B x y =
      ∑ ξ : Ξ, bundleWeight p (B ξ) * bundleObj p c q (B ξ) (x ξ) y := by rfl

@[simp, grind =] lemma bundleRelaxObj_apply [Fintype Ξ] (p : Ω → ℝ) (c : X → ℝ)
    (q : Ω → X → Y → ℝ) (B : Ξ → Finset Ω) (x : Ξ → X) (y : Ω → Y) :
    bundleRelaxObj p c q B x y =
      ∑ ξ : Ξ, bundleWeight p (B ξ) * bundleObj p c q (B ξ) (x ξ) y := by rfl

/-- Single-scenario splitting relaxation objective `∑ ω, p ω * (c (x ω) + q ω (x ω) (y ω))`. -/
noncomputable def singleScenarioObj [Fintype Ω] (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (x : Ω → X) (y : Ω → Y) : ℝ := ∑ ω : Ω, p ω * (c (x ω) + q ω (x ω) (y ω))

lemma singleScenarioObj_def [Fintype Ω] (p : Ω → ℝ) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (x : Ω → X) (y : Ω → Y) :
    singleScenarioObj p c q x y = ∑ ω : Ω, p ω * (c (x ω) + q ω (x ω) (y ω)) := by rfl

@[simp, grind =] lemma singleScenarioObj_apply [Fintype Ω] (p : Ω → ℝ) (c : X → ℝ)
    (q : Ω → X → Y → ℝ) (x : Ω → X) (y : Ω → Y) :
    singleScenarioObj p c q x y = ∑ ω : Ω, p ω * (c (x ω) + q ω (x ω) (y ω)) := by rfl

/-- Non-anticipativity predicate: all bundle/scenario copies agree with some common `x₀`. -/
def IsNonAnticipative (x : Ξ → X) : Prop := ∃ x₀ : X, ∀ ξ : Ξ, x ξ = x₀

lemma isNonAnticipative_def (x : Ξ → X) :
    IsNonAnticipative x = (∃ x₀ : X, ∀ ξ : Ξ, x ξ = x₀) := by rfl

@[simp, grind =] lemma isNonAnticipative_iff {x : Ξ → X} :
    IsNonAnticipative x ↔ ∃ x₀ : X, ∀ ξ : Ξ, x ξ = x₀ := Iff.rfl

/-- Extensive-form feasibility: `x₀ ∈ P` and `(x₀, y ω) ∈ C ω` for all scenarios `ω`. -/
def ExtensiveFeasible (P : Set X) (C : Ω → Set (X × Y)) (x₀ : X) (y : Ω → Y) : Prop :=
  x₀ ∈ P ∧ ∀ ω : Ω, (x₀, y ω) ∈ C ω

lemma extensiveFeasible_def (P : Set X) (C : Ω → Set (X × Y)) (x₀ : X) (y : Ω → Y) :
    ExtensiveFeasible P C x₀ y = (x₀ ∈ P ∧ ∀ ω : Ω, (x₀, y ω) ∈ C ω) := by rfl

@[simp, grind =] lemma extensiveFeasible_iff {P : Set X} {C : Ω → Set (X × Y)}
    {x₀ : X} {y : Ω → Y} : ExtensiveFeasible P C x₀ y ↔ x₀ ∈ P ∧ ∀ ω : Ω, (x₀, y ω) ∈ C ω :=
  Iff.rfl

/-- Extensive-form feasible set as a subset of `X × (Ω → Y)`. -/
def extensiveFeasibleSet (P : Set X) (C : Ω → Set (X × Y)) : Set (X × (Ω → Y)) :=
  {z | ExtensiveFeasible P C z.1 z.2}

lemma extensiveFeasibleSet_def (P : Set X) (C : Ω → Set (X × Y)) :
    extensiveFeasibleSet P C = {z | ExtensiveFeasible P C z.1 z.2} := by rfl

@[simp, grind =] lemma mem_extensiveFeasibleSet_iff {P : Set X} {C : Ω → Set (X × Y)}
    {z : X × (Ω → Y)} : z ∈ extensiveFeasibleSet P C ↔ ExtensiveFeasible P C z.1 z.2 := Iff.rfl

/-- Bundle-split relaxation feasibility along `B`. -/
def BundleFeasible (P : Set X) (C : Ω → Set (X × Y)) (B : Ξ → Finset Ω)
    (x : Ξ → X) (y : Ω → Y) : Prop :=
  (∀ ξ : Ξ, x ξ ∈ P) ∧ ∀ ξ : Ξ, ∀ ω ∈ B ξ, (x ξ, y ω) ∈ C ω

lemma bundleFeasible_def (P : Set X) (C : Ω → Set (X × Y)) (B : Ξ → Finset Ω)
    (x : Ξ → X) (y : Ω → Y) : BundleFeasible P C B x y =
      ((∀ ξ : Ξ, x ξ ∈ P) ∧ ∀ ξ : Ξ, ∀ ω ∈ B ξ, (x ξ, y ω) ∈ C ω) := by rfl

@[simp, grind =] lemma bundleFeasible_iff {P : Set X} {C : Ω → Set (X × Y)}
    {B : Ξ → Finset Ω} {x : Ξ → X} {y : Ω → Y} : BundleFeasible P C B x y ↔
      (∀ ξ : Ξ, x ξ ∈ P) ∧ ∀ ξ : Ξ, ∀ ω ∈ B ξ, (x ξ, y ω) ∈ C ω := Iff.rfl

/-- Bundle-split relaxation feasible set as a subset of `(Ξ → X) × (Ω → Y)`. -/
def bundleFeasibleSet (P : Set X) (C : Ω → Set (X × Y)) (B : Ξ → Finset Ω) :
    Set ((Ξ → X) × (Ω → Y)) := {z | BundleFeasible P C B z.1 z.2}

lemma bundleFeasibleSet_def (P : Set X) (C : Ω → Set (X × Y)) (B : Ξ → Finset Ω) :
    bundleFeasibleSet P C B = {z | BundleFeasible P C B z.1 z.2} := by rfl

@[simp, grind =] lemma mem_bundleFeasibleSet_iff {P : Set X} {C : Ω → Set (X × Y)}
    {B : Ξ → Finset Ω} {z : (Ξ → X) × (Ω → Y)} :
    z ∈ bundleFeasibleSet P C B ↔ BundleFeasible P C B z.1 z.2 := Iff.rfl

/-- Single-bundle subproblem feasible set for bundle `ξ : Finset Ω`. -/
def bundleSubFeasibleSet (P : Set X) (C : Ω → Set (X × Y)) (ξ : Finset Ω) :
    Set (X × (Ω → Y)) := {z | z.1 ∈ P ∧ ∀ ω ∈ ξ, (z.1, z.2 ω) ∈ C ω}

lemma bundleSubFeasibleSet_def (P : Set X) (C : Ω → Set (X × Y)) (ξ : Finset Ω) :
    bundleSubFeasibleSet P C ξ = {z | z.1 ∈ P ∧ ∀ ω ∈ ξ, (z.1, z.2 ω) ∈ C ω} := by rfl

@[simp, grind =] lemma mem_bundleSubFeasibleSet_iff {P : Set X} {C : Ω → Set (X × Y)}
    {ξ : Finset Ω} {z : X × (Ω → Y)} :
    z ∈ bundleSubFeasibleSet P C ξ ↔ z.1 ∈ P ∧ ∀ ω ∈ ξ, (z.1, z.2 ω) ∈ C ω := Iff.rfl

/-- Single-scenario splitting feasibility of `(x, y) : (Ω → X) × (Ω → Y)`. -/
def SingleScenarioFeasible (P : Set X) (C : Ω → Set (X × Y))
    (x : Ω → X) (y : Ω → Y) : Prop := ∀ ω : Ω, x ω ∈ P ∧ (x ω, y ω) ∈ C ω

lemma singleScenarioFeasible_def (P : Set X) (C : Ω → Set (X × Y))
    (x : Ω → X) (y : Ω → Y) :
    SingleScenarioFeasible P C x y = (∀ ω : Ω, x ω ∈ P ∧ (x ω, y ω) ∈ C ω) := by rfl

@[simp, grind =] lemma singleScenarioFeasible_iff {P : Set X} {C : Ω → Set (X × Y)}
    {x : Ω → X} {y : Ω → Y} :
    SingleScenarioFeasible P C x y ↔ ∀ ω : Ω, x ω ∈ P ∧ (x ω, y ω) ∈ C ω := Iff.rfl

/-- Single-scenario splitting feasible set as a subset of `(Ω → X) × (Ω → Y)`. -/
def singleScenarioFeasibleSet (P : Set X) (C : Ω → Set (X × Y)) :
    Set ((Ω → X) × (Ω → Y)) := {z | SingleScenarioFeasible P C z.1 z.2}

lemma singleScenarioFeasibleSet_def (P : Set X) (C : Ω → Set (X × Y)) :
    singleScenarioFeasibleSet P C = {z | SingleScenarioFeasible P C z.1 z.2} := by rfl

@[simp, grind =] lemma mem_singleScenarioFeasibleSet_iff {P : Set X} {C : Ω → Set (X × Y)}
    {z : (Ω → X) × (Ω → Y)} :
    z ∈ singleScenarioFeasibleSet P C ↔ SingleScenarioFeasible P C z.1 z.2 := Iff.rfl

/-- Fixed-decision splitting equivalence under a bundle partition `B` with `[Nonempty Ξ]`. -/
theorem extensiveFeasible_iff_bundleSplit_const [Nonempty Ξ] {P : Set X} {C : Ω → Set (X × Y)}
    {B : Ξ → Finset Ω} (hB : IsBundlePartition B) (x₀ : X) (y : Ω → Y) :
    ExtensiveFeasible P C x₀ y ↔ BundleFeasible P C B (fun _ ↦ x₀) y := by
  rw [extensiveFeasible_iff, bundleFeasible_iff]
  refine ⟨fun h ↦ ⟨fun _ ↦ h.1, fun _ ω _ ↦ h.2 ω⟩, fun h ↦ ?_⟩
  obtain ⟨ξ₀⟩ := ‹Nonempty Ξ›
  exact ⟨h.1 ξ₀, fun ω ↦ h.2 (hB.bundleOf ω) ω (hB.mem_bundleOf ω)⟩

/-- Splitting equivalence: under a bundle partition `B` on `[Nonempty Ξ]`, a recourse profile
`y` admits an extensive-feasible `x₀` iff it admits a non-anticipative bundle-feasible `x`. -/
theorem extensiveFeasible_iff_bundleSplit [Nonempty Ξ] {P : Set X} {C : Ω → Set (X × Y)}
    {B : Ξ → Finset Ω} (hB : IsBundlePartition B) (y : Ω → Y) :
    (∃ x₀ : X, ExtensiveFeasible P C x₀ y) ↔
      ∃ x : Ξ → X, IsNonAnticipative x ∧ BundleFeasible P C B x y := by
  constructor
  · rintro ⟨x₀, hx₀⟩
    exact ⟨fun _ ↦ x₀, isNonAnticipative_iff.mpr ⟨x₀, fun _ ↦ rfl⟩,
      (extensiveFeasible_iff_bundleSplit_const hB x₀ y).mp hx₀⟩
  · rintro ⟨x, hNA, hFeas⟩
    obtain ⟨x₀, hx⟩ := isNonAnticipative_iff.mp hNA
    refine ⟨x₀, (extensiveFeasible_iff_bundleSplit_const hB x₀ y).mpr ?_⟩
    have hEq : x = fun _ ↦ x₀ := funext hx; rwa [← hEq]

/-- On any non-anticipative family `x ξ = x₀`, `bundleRelaxObj` equals `extensiveObj`. -/
theorem sum_bundleWeight_mul_bundleObj_eq_extensiveObj [Fintype Ω] [Fintype Ξ]
    {p : Ω → ℝ} {B : Ξ → Finset Ω} (hp : IsProbWeight p) (hB : IsBundlePartition B)
    (c : X → ℝ) (q : Ω → X → Y → ℝ) {x : Ξ → X} {x₀ : X} (hx : ∀ ξ : Ξ, x ξ = x₀)
    (y : Ω → Y) : bundleRelaxObj p c q B x y = extensiveObj p c q x₀ y := by
  rw [bundleRelaxObj_apply, extensiveObj_apply]
  have hTerm : ∀ ξ : Ξ, bundleWeight p (B ξ) * bundleObj p c q (B ξ) (x ξ) y =
      bundleWeight p (B ξ) * c x₀ + ∑ ω ∈ B ξ, p ω * q ω x₀ (y ω) := fun ξ ↦ by
    rw [hx ξ, bundleObj_apply, mul_add,
      sum_bundleWeight_mul_cond_eq (fun ω _ ↦ hp.nonneg ω) (fun ω ↦ q ω x₀ (y ω))]
  simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_bundleWeight_eq_one hp hB,
    one_mul, hB.sum_sum_eq (fun ω ↦ p ω * q ω x₀ (y ω))]

/-- Any minimizer of `bundleRelaxObj` over `bundleFeasibleSet` underestimates `extensiveObj` at
every extensive-feasible `(x₀, y₀)`. -/
theorem bundleRelaxation_le_extensive [Fintype Ω] [Fintype Ξ] {P : Set X} {C : Ω → Set (X × Y)}
    {p : Ω → ℝ} {B : Ξ → Finset Ω} (hp : IsProbWeight p) (hB : IsBundlePartition B)
    (c : X → ℝ) (q : Ω → X → Y → ℝ) {xB : Ξ → X} {yB : Ω → Y} {x₀ : X} {y₀ : Ω → Y}
    (hMin : IsMinOn (fun z : (Ξ → X) × (Ω → Y) ↦ bundleRelaxObj p c q B z.1 z.2)
      (bundleFeasibleSet P C B) (xB, yB))
    (hExt : ExtensiveFeasible P C x₀ y₀) :
    bundleRelaxObj p c q B xB yB ≤ extensiveObj p c q x₀ y₀ := by
  obtain ⟨ω₀⟩ := hp.nonempty; have : Nonempty Ξ := ⟨hB.bundleOf ω₀⟩
  have hMem : (fun _ : Ξ ↦ x₀, y₀) ∈ bundleFeasibleSet P C B :=
    mem_bundleFeasibleSet_iff.mpr ((extensiveFeasible_iff_bundleSplit_const hB x₀ y₀).mp hExt)
  have hLe := isMinOn_iff.mp hMin (fun _ ↦ x₀, y₀) hMem
  dsimp only at hLe
  rwa [sum_bundleWeight_mul_bundleObj_eq_extensiveObj hp hB c q (fun _ ↦ rfl) y₀] at hLe

/-- Infimal bundle-split relaxation bound: `sInf` of `bundleRelaxObj` over `bundleFeasibleSet`
underestimates `sInf` of `extensiveObj` over `extensiveFeasibleSet`. -/
theorem sInf_bundleRelaxation_le_extensive [Fintype Ω] [Fintype Ξ] {P : Set X}
    {C : Ω → Set (X × Y)} {p : Ω → ℝ} {B : Ξ → Finset Ω}
    (hp : IsProbWeight p) (hB : IsBundlePartition B) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (hNe : (extensiveFeasibleSet P C).Nonempty)
    (hBdd : BddBelow ((fun z : (Ξ → X) × (Ω → Y) ↦ bundleRelaxObj p c q B z.1 z.2) ''
      bundleFeasibleSet P C B)) :
    sInf ((fun z : (Ξ → X) × (Ω → Y) ↦ bundleRelaxObj p c q B z.1 z.2) ''
        bundleFeasibleSet P C B) ≤
      sInf ((fun z : X × (Ω → Y) ↦ extensiveObj p c q z.1 z.2) ''
        extensiveFeasibleSet P C) := by
  obtain ⟨ω₀⟩ := hp.nonempty; have : Nonempty Ξ := ⟨hB.bundleOf ω₀⟩
  refine csInf_le_csInf hBdd (hNe.image _) ?_
  rintro v ⟨⟨x₀, y₀⟩, hExt, rfl⟩
  rw [mem_extensiveFeasibleSet_iff] at hExt
  exact ⟨(fun _ ↦ x₀, y₀),
    mem_bundleFeasibleSet_iff.mpr ((extensiveFeasible_iff_bundleSplit_const hB x₀ y₀).mp hExt),
    sum_bundleWeight_mul_bundleObj_eq_extensiveObj hp hB c q (fun _ ↦ rfl) y₀⟩

private lemma singleScenarioObj_of_bundle {Ω Ξ X Y : Type*} [Fintype Ω] [Fintype Ξ]
    {p : Ω → ℝ} {B : Ξ → Finset Ω} (hp : ∀ ω : Ω, 0 ≤ p ω) (hB : IsBundlePartition B)
    (c : X → ℝ) (q : Ω → X → Y → ℝ) (x : Ξ → X) (y : Ω → Y) :
    singleScenarioObj p c q (fun ω ↦ x (hB.bundleOf ω)) y = bundleRelaxObj p c q B x y := by
  rw [singleScenarioObj_apply, bundleRelaxObj_apply, ← hB.sum_sum_eq]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hIn : ∀ ω ∈ B ξ, p ω * (c (x (hB.bundleOf ω)) + q ω (x (hB.bundleOf ω)) (y ω)) =
      p ω * c (x ξ) + p ω * q ω (x ξ) (y ω) := fun ω hω ↦ by rw [hB.bundleOf_eq hω, mul_add]
  rw [Finset.sum_congr rfl hIn, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← bundleWeight_apply p (B ξ), bundleObj_apply, mul_add,
    sum_bundleWeight_mul_cond_eq (fun ω _ ↦ hp ω)]

/-- Any minimizer of `singleScenarioObj` over `singleScenarioFeasibleSet` underestimates
`bundleRelaxObj p c q B xB yB` for every bundle-feasible `(xB, yB)`. -/
theorem singleScenarioRelaxation_le_bundleRelaxation [Fintype Ω] [Fintype Ξ] {P : Set X}
    {C : Ω → Set (X × Y)} {p : Ω → ℝ} {B : Ξ → Finset Ω}
    (hp : ∀ ω : Ω, 0 ≤ p ω) (hB : IsBundlePartition B) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    {xS : Ω → X} {yS : Ω → Y} {xB : Ξ → X} {yB : Ω → Y}
    (hMin : IsMinOn (fun z : (Ω → X) × (Ω → Y) ↦ singleScenarioObj p c q z.1 z.2)
      (singleScenarioFeasibleSet P C) (xS, yS))
    (hBundle : BundleFeasible P C B xB yB) :
    singleScenarioObj p c q xS yS ≤ bundleRelaxObj p c q B xB yB := by
  rw [bundleFeasible_iff] at hBundle
  have hMem : (fun ω ↦ xB (hB.bundleOf ω), yB) ∈ singleScenarioFeasibleSet P C :=
    mem_singleScenarioFeasibleSet_iff.mpr (singleScenarioFeasible_iff.mpr fun ω ↦
      ⟨hBundle.1 (hB.bundleOf ω), hBundle.2 (hB.bundleOf ω) ω (hB.mem_bundleOf ω)⟩)
  have hLe := isMinOn_iff.mp hMin (fun ω ↦ xB (hB.bundleOf ω), yB) hMem
  dsimp only at hLe; rwa [singleScenarioObj_of_bundle hp hB c q xB yB] at hLe

/-- Infimal single-scenario relaxation bound: `sInf` of `singleScenarioObj` underestimates
`sInf` of `bundleRelaxObj`. -/
theorem sInf_singleScenarioRelaxation_le_bundleRelaxation [Fintype Ω] [Fintype Ξ] {P : Set X}
    {C : Ω → Set (X × Y)} {p : Ω → ℝ} {B : Ξ → Finset Ω}
    (hp : ∀ ω : Ω, 0 ≤ p ω) (hB : IsBundlePartition B) (c : X → ℝ) (q : Ω → X → Y → ℝ)
    (hNe : (bundleFeasibleSet P C B).Nonempty)
    (hBdd : BddBelow ((fun z : (Ω → X) × (Ω → Y) ↦ singleScenarioObj p c q z.1 z.2) ''
      singleScenarioFeasibleSet P C)) :
    sInf ((fun z : (Ω → X) × (Ω → Y) ↦ singleScenarioObj p c q z.1 z.2) ''
        singleScenarioFeasibleSet P C) ≤
      sInf ((fun z : (Ξ → X) × (Ω → Y) ↦ bundleRelaxObj p c q B z.1 z.2) ''
        bundleFeasibleSet P C B) := by
  refine csInf_le_csInf hBdd (hNe.image _) ?_
  rintro v ⟨⟨xB, yB⟩, hBundle, rfl⟩
  rw [mem_bundleFeasibleSet_iff, bundleFeasible_iff] at hBundle
  exact ⟨(fun ω ↦ xB (hB.bundleOf ω), yB),
    mem_singleScenarioFeasibleSet_iff.mpr (singleScenarioFeasible_iff.mpr fun ω ↦
      ⟨hBundle.1 (hB.bundleOf ω), hBundle.2 (hB.bundleOf ω) ω (hB.mem_bundleOf ω)⟩),
    singleScenarioObj_of_bundle hp hB c q xB yB⟩

end BundleSplitting

/-! ### 3. Progressive Hedging penalties, dual invariant, and consensus exactness -/

section PenaltiesAndDuality

variable {Ω Ξ ι Y : Type*}

/-- Augmented Lagrangian PH quadratic penalty
`∑ i ∈ S, (w i * x i + (ρ / 2) * (x i - xBar i) ^ 2)`. -/
noncomputable def phQuadPenalty (S : Finset ι) (ρ : ℝ) (w xBar x : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (w i * x i + (ρ / 2) * (x i - xBar i) ^ 2)

lemma phQuadPenalty_def (S : Finset ι) (ρ : ℝ) (w xBar x : ι → ℝ) :
    phQuadPenalty S ρ w xBar x = ∑ i ∈ S, (w i * x i + (ρ / 2) * (x i - xBar i) ^ 2) := by rfl

@[simp, grind =] lemma phQuadPenalty_apply (S : Finset ι) (ρ : ℝ) (w xBar x : ι → ℝ) :
    phQuadPenalty S ρ w xBar x = ∑ i ∈ S, (w i * x i + (ρ / 2) * (x i - xBar i) ^ 2) := by rfl

/-- Linearized PH penalty `∑ i ∈ S, (w i + ρ / 2 - ρ * xBar i) * x i`. -/
noncomputable def phLinearPenalty (S : Finset ι) (ρ : ℝ) (w xBar x : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (w i + ρ / 2 - ρ * xBar i) * x i

lemma phLinearPenalty_def (S : Finset ι) (ρ : ℝ) (w xBar x : ι → ℝ) :
    phLinearPenalty S ρ w xBar x = ∑ i ∈ S, (w i + ρ / 2 - ρ * xBar i) * x i := by rfl

@[simp, grind =] lemma phLinearPenalty_apply (S : Finset ι) (ρ : ℝ) (w xBar x : ι → ℝ) :
    phLinearPenalty S ρ w xBar x = ∑ i ∈ S, (w i + ρ / 2 - ρ * xBar i) * x i := by rfl

/-- Constant quadratic shift `∑ i ∈ S, (ρ / 2) * (xBar i) ^ 2`. -/
noncomputable def phQuadShift (S : Finset ι) (ρ : ℝ) (xBar : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (ρ / 2) * (xBar i) ^ 2

lemma phQuadShift_def (S : Finset ι) (ρ : ℝ) (xBar : ι → ℝ) :
    phQuadShift S ρ xBar = ∑ i ∈ S, (ρ / 2) * (xBar i) ^ 2 := by rfl

@[simp, grind =] lemma phQuadShift_apply (S : Finset ι) (ρ : ℝ) (xBar : ι → ℝ) :
    phQuadShift S ρ xBar = ∑ i ∈ S, (ρ / 2) * (xBar i) ^ 2 := by rfl

/-- At `ρ = 0`, `phQuadPenalty` reduces to the linear dual inner product `∑ i ∈ S, w i * x i`. -/
theorem phQuadPenalty_zero (S : Finset ι) (w xBar x : ι → ℝ) :
    phQuadPenalty S 0 w xBar x = ∑ i ∈ S, w i * x i := by simp [phQuadPenalty_apply]

/-- When `x` agrees with `xBar` on `S`, `phQuadPenalty` reduces to `∑ i ∈ S, w i * x i`. -/
theorem phQuadPenalty_eq_of_eq {S : Finset ι} {ρ : ℝ} {w xBar x : ι → ℝ}
    (hEq : ∀ i ∈ S, x i = xBar i) : phQuadPenalty S ρ w xBar x = ∑ i ∈ S, w i * x i := by
  rw [phQuadPenalty_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hEq i hi, sub_self]; ring

/-- Binary quadratic-to-linear identity: if `IsBinary (x i)` for all `i ∈ S`, then
`phQuadPenalty S ρ w xBar x = phLinearPenalty S ρ w xBar x + phQuadShift S ρ xBar`. -/
theorem phQuadPenalty_eq_phLinearPenalty_add {S : Finset ι} (ρ : ℝ) (w xBar x : ι → ℝ)
    (hx : ∀ i ∈ S, IsBinary (x i)) :
    phQuadPenalty S ρ w xBar x = phLinearPenalty S ρ w xBar x + phQuadShift S ρ xBar := by
  rw [phQuadPenalty_apply, phLinearPenalty_apply, phQuadShift_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hSq : x i ^ 2 = x i := by rw [sq]; exact (hx i hi).mul_self
  calc w i * x i + ρ / 2 * (x i - xBar i) ^ 2
      = w i * x i + (ρ / 2) * (x i ^ 2 - 2 * x i * xBar i + xBar i ^ 2) := by ring
    _ = w i * x i + (ρ / 2) * (x i - 2 * x i * xBar i + xBar i ^ 2) := by rw [hSq]
    _ = (w i + ρ / 2 - ρ * xBar i) * x i + ρ / 2 * xBar i ^ 2 := by ring

/-- Exact equivalence of minimizers on binary domains `F` over coordinate subset `S`. -/
theorem isMinOn_phQuad_iff_phLinear {S : Finset ι} (ρ : ℝ) (w xBar : ι → ℝ)
    {F : Set (ι → ℝ)} (base : (ι → ℝ) → ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ F)
    (hBin : ∀ x ∈ F, ∀ i ∈ S, IsBinary (x i)) :
    IsMinOn (fun x ↦ base x + phQuadPenalty S ρ w xBar x) F x₀ ↔
      IsMinOn (fun x ↦ base x + phLinearPenalty S ρ w xBar x) F x₀ := by
  have hEq : ∀ x ∈ F, base x + phQuadPenalty S ρ w xBar x =
      base x + phLinearPenalty S ρ w xBar x + phQuadShift S ρ xBar := fun x hx ↦ by
    rw [phQuadPenalty_eq_phLinearPenalty_add ρ w xBar x (hBin x hx), add_assoc]
  refine ⟨fun hMin x hx ↦ ?_, fun hMin x hx ↦ ?_⟩
  · have hLe : base x₀ + phQuadPenalty S ρ w xBar x₀ ≤
        base x + phQuadPenalty S ρ w xBar x := hMin hx
    rw [hEq x₀ hx₀, hEq x hx] at hLe
    change base x₀ + phLinearPenalty S ρ w xBar x₀ ≤ base x + phLinearPenalty S ρ w xBar x
    linarith
  · have hLe : base x₀ + phLinearPenalty S ρ w xBar x₀ ≤
        base x + phLinearPenalty S ρ w xBar x := hMin hx
    change base x₀ + phQuadPenalty S ρ w xBar x₀ ≤ base x + phQuadPenalty S ρ w xBar x
    rw [hEq x₀ hx₀, hEq x hx]; linarith

/-- Sharpness witness for `isMinOn_phQuad_iff_phLinear`: for every `ρ > 0`, dropping binarity
on `[0, 1]^1` breaks equivalence between quadratic and linearized PH minimization. -/
theorem exists_nonbinary_phQuad_not_isMinOn_phLinear {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (F : Set (Fin 1 → ℝ)) (base : (Fin 1 → ℝ) → ℝ) (w xBar x₀ : Fin 1 → ℝ),
      (∀ x ∈ F, ∀ i : Fin 1, 0 ≤ x i ∧ x i ≤ 1) ∧
      IsMinOn (fun x ↦ base x + phQuadPenalty Finset.univ ρ w xBar x) F x₀ ∧
      ¬ IsMinOn (fun x ↦ base x + phLinearPenalty Finset.univ ρ w xBar x) F x₀ := by
  let F : Set (Fin 1 → ℝ) := {x | ∀ i : Fin 1, 0 ≤ x i ∧ x i ≤ 1}
  let base : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
  let w : Fin 1 → ℝ := fun _ ↦ 0
  let xBar : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4
  refine ⟨F, base, w, xBar, x₀, fun _ hx ↦ hx, fun x _ ↦ ?_, fun hMin ↦ ?_⟩
  · change base x₀ + phQuadPenalty Finset.univ ρ w xBar x₀ ≤
      base x + phQuadPenalty Finset.univ ρ w xBar x
    simp only [base, w, xBar, x₀, phQuadPenalty_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, zero_mul, zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]; positivity
  · have hLe : base x₀ + phLinearPenalty Finset.univ ρ w xBar x₀ ≤
        base (fun _ ↦ 0) + phLinearPenalty Finset.univ ρ w xBar (fun _ ↦ 0) :=
      hMin (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    simp only [base, w, xBar, x₀, phLinearPenalty_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, zero_add, mul_zero, add_zero] at hLe
    nlinarith

/-- Progressive Hedging weighted average vector `fun i ↦ scenarioAvg p x i`. -/
def phAvg [Fintype Ξ] (p : Ξ → ℝ) (x : Ξ → ι → ℝ) : ι → ℝ := fun i ↦ scenarioAvg p x i

lemma phAvg_def [Fintype Ξ] (p : Ξ → ℝ) (x : Ξ → ι → ℝ) :
    phAvg p x = fun i ↦ scenarioAvg p x i := by rfl

@[simp, grind =] lemma phAvg_apply [Fintype Ξ] (p : Ξ → ℝ) (x : Ξ → ι → ℝ) (i : ι) :
    phAvg p x i = scenarioAvg p x i := by rfl

/-- When weights sum to `1`, the PH average of a constant family `fun _ ↦ x₀` equals `x₀`. -/
theorem phAvg_const [Fintype Ξ] {p : Ξ → ℝ} (hp : ∑ ξ : Ξ, p ξ = 1) (x₀ : ι → ℝ) :
    phAvg p (fun _ ↦ x₀) = x₀ := funext fun i ↦ scenarioAvg_const hp x₀ i

/-- Progressive Hedging dual price update `w ξ i + ρ * (x ξ i - phAvg p x i)`. -/
def phPriceUpdate [Fintype Ξ] (p : Ξ → ℝ) (ρ : ℝ) (w x : Ξ → ι → ℝ) : Ξ → ι → ℝ :=
  fun ξ i ↦ w ξ i + ρ * (x ξ i - phAvg p x i)

lemma phPriceUpdate_def [Fintype Ξ] (p : Ξ → ℝ) (ρ : ℝ) (w x : Ξ → ι → ℝ) :
    phPriceUpdate p ρ w x = fun ξ i ↦ w ξ i + ρ * (x ξ i - phAvg p x i) := by rfl

@[simp, grind =] lemma phPriceUpdate_apply [Fintype Ξ] (p : Ξ → ℝ) (ρ : ℝ)
    (w x : Ξ → ι → ℝ) (ξ : Ξ) (i : ι) :
    phPriceUpdate p ρ w x ξ i = w ξ i + ρ * (x ξ i - phAvg p x i) := by rfl

/-- Single-step dual zero-sum invariant for `phPriceUpdate` whenever `∑ ξ, p ξ = 1`. -/
theorem phPriceUpdate_weighted_sum_eq_zero [Fintype Ξ] {p : Ξ → ℝ} (hp : ∑ ξ : Ξ, p ξ = 1)
    (ρ : ℝ) {w : Ξ → ι → ℝ} (x : Ξ → ι → ℝ) (i : ι) (hw : ∑ ξ : Ξ, p ξ * w ξ i = 0) :
    ∑ ξ : Ξ, p ξ * phPriceUpdate p ρ w x ξ i = 0 := by
  simp only [phPriceUpdate_apply, phAvg_apply, scenarioAvg_apply]
  have hExpand : ∀ ξ : Ξ, p ξ * (w ξ i + ρ * (x ξ i - ∑ ξ' : Ξ, p ξ' * x ξ' i)) =
      p ξ * w ξ i + ρ * (p ξ * x ξ i - p ξ * (∑ ξ' : Ξ, p ξ' * x ξ' i)) := fun ξ ↦ by ring
  simp_rw [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp, one_mul, sub_self, mul_zero, add_zero, hw]

/-- Multi-step dual zero-sum invariant for any `n`-step PH trajectory starting at `w 0 = 0`. -/
theorem phPriceUpdate_iterate_weighted_sum_eq_zero [Fintype Ξ] {p : Ξ → ℝ}
    (hp : ∑ ξ : Ξ, p ξ = 1) (ρ : ℝ) (xs : ℕ → Ξ → ι → ℝ) {w : ℕ → Ξ → ι → ℝ}
    (hw0 : ∀ ξ i, w 0 ξ i = 0) (hwStep : ∀ k : ℕ, w (k + 1) = phPriceUpdate p ρ (w k) (xs k))
    (n : ℕ) (i : ι) : ∑ ξ : Ξ, p ξ * w n ξ i = 0 := by
  induction n with
  | zero => simp [hw0]
  | succ k ih => rw [hwStep k]; exact phPriceUpdate_weighted_sum_eq_zero hp ρ (xs k) i ih

/-- Fixed-primal `Function.iterate` specialization of the multi-step dual invariant from `0`. -/
theorem phPriceUpdate_natIterate_weighted_sum_eq_zero [Fintype Ξ] {p : Ξ → ℝ}
    (hp : ∑ ξ : Ξ, p ξ = 1) (ρ : ℝ) (x : Ξ → ι → ℝ) (n : ℕ) (i : ι) :
    ∑ ξ : Ξ, p ξ * ((fun w ↦ phPriceUpdate p ρ w x)^[n] 0) ξ i = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact phPriceUpdate_weighted_sum_eq_zero hp ρ x i ih

private lemma sum_bundleWeight_mul_dual_eq_zero [Fintype Ξ] {p : Ω → ℝ} {B : Ξ → Finset Ω}
    {S : Finset ι} {w : Ξ → ι → ℝ}
    (hw : ∀ i ∈ S, ∑ ξ : Ξ, bundleWeight p (B ξ) * w ξ i = 0) (x₀ : ι → ℝ) :
    ∑ ξ : Ξ, bundleWeight p (B ξ) * ∑ i ∈ S, w ξ i * x₀ i = 0 := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hFactor : ∑ ξ : Ξ, bundleWeight p (B ξ) * (w ξ i * x₀ i) =
      (∑ ξ : Ξ, bundleWeight p (B ξ) * w ξ i) * x₀ i := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ξ _ ↦ by ring
  rw [hFactor, hw i hi, zero_mul]

/-- Lagrangian dual lower bound (Gade et al., 2016): given duals `w` with zero-mean invariant
`∀ i ∈ S, ∑ ξ, bundleWeight p (B ξ) * w ξ i = 0`, bundle-Lagrangian minimizers `(xStar ξ, yStar ξ)`
bound `extensiveObj p c q x₀ y₀` from below for every extensive-feasible `(x₀, y₀)`. -/
theorem ph_dual_lower_bound [Fintype Ω] [Fintype Ξ] {P : Set (ι → ℝ)}
    {C : Ω → Set ((ι → ℝ) × Y)} {p : Ω → ℝ} {B : Ξ → Finset Ω}
    (hp : IsProbWeight p) (hB : IsBundlePartition B) (c : (ι → ℝ) → ℝ)
    (q : Ω → (ι → ℝ) → Y → ℝ) (S : Finset ι) {w : Ξ → ι → ℝ}
    (hw : ∀ i ∈ S, ∑ ξ : Ξ, bundleWeight p (B ξ) * w ξ i = 0)
    {xStar : Ξ → ι → ℝ} {yStar : Ξ → Ω → Y}
    (hMin : ∀ ξ : Ξ, IsMinOn
      (fun z : (ι → ℝ) × (Ω → Y) ↦ bundleObj p c q (B ξ) z.1 z.2 + ∑ i ∈ S, w ξ i * z.1 i)
      (bundleSubFeasibleSet P C (B ξ)) (xStar ξ, yStar ξ))
    {x₀ : ι → ℝ} {y₀ : Ω → Y} (hExt : ExtensiveFeasible P C x₀ y₀) :
    ∑ ξ : Ξ, bundleWeight p (B ξ) *
        (bundleObj p c q (B ξ) (xStar ξ) (yStar ξ) + ∑ i ∈ S, w ξ i * xStar ξ i) ≤
      extensiveObj p c q x₀ y₀ := by
  rw [extensiveFeasible_iff] at hExt
  have hBundleLe : ∀ ξ : Ξ, bundleWeight p (B ξ) *
        (bundleObj p c q (B ξ) (xStar ξ) (yStar ξ) + ∑ i ∈ S, w ξ i * xStar ξ i) ≤
      bundleWeight p (B ξ) * (bundleObj p c q (B ξ) x₀ y₀ + ∑ i ∈ S, w ξ i * x₀ i) := fun ξ ↦
    mul_le_mul_of_nonneg_left
      (isMinOn_iff.mp (hMin ξ) (x₀, y₀)
        (mem_bundleSubFeasibleSet_iff.mpr ⟨hExt.1, fun ω _ ↦ hExt.2 ω⟩))
      (bundleWeight_nonneg fun ω _ ↦ hp.nonneg ω)
  calc
    ∑ ξ : Ξ, bundleWeight p (B ξ) *
          (bundleObj p c q (B ξ) (xStar ξ) (yStar ξ) + ∑ i ∈ S, w ξ i * xStar ξ i)
        ≤ ∑ ξ : Ξ, bundleWeight p (B ξ) *
            (bundleObj p c q (B ξ) x₀ y₀ + ∑ i ∈ S, w ξ i * x₀ i) :=
          Finset.sum_le_sum fun ξ _ ↦ hBundleLe ξ
    _ = bundleRelaxObj p c q B (fun _ ↦ x₀) y₀ +
          ∑ ξ : Ξ, bundleWeight p (B ξ) * ∑ i ∈ S, w ξ i * x₀ i := by
          simp_rw [mul_add, Finset.sum_add_distrib, bundleRelaxObj_apply]
    _ = extensiveObj p c q x₀ y₀ := by
          rw [sum_bundleWeight_mul_bundleObj_eq_extensiveObj hp hB c q (fun _ ↦ rfl) y₀,
            sum_bundleWeight_mul_dual_eq_zero hw x₀, add_zero]

/-- Consensus feasibility and exactness: if `BundleFeasible P C B x y` reaches consensus
`∀ ξ, x ξ = x₀` under zero-mean duals `w`, then `(x₀, y)` is extensive-feasible, `phAvg` equals
`x₀`, the weighted PH augmented-Lagrangian objective equals `extensiveObj p c q x₀ y`, and `ρ = 0`
bundle-Lagrangian optimality certifies global optimality on `extensiveFeasibleSet P C`. -/
theorem ph_consensus_feasible_and_exact [Fintype Ω] [Fintype Ξ] {P : Set (ι → ℝ)}
    {C : Ω → Set ((ι → ℝ) × Y)} {p : Ω → ℝ} {B : Ξ → Finset Ω}
    (hp : IsProbWeight p) (hB : IsBundlePartition B) (c : (ι → ℝ) → ℝ)
    (q : Ω → (ι → ℝ) → Y → ℝ) (S : Finset ι) {w : Ξ → ι → ℝ}
    (hw : ∀ i ∈ S, ∑ ξ : Ξ, bundleWeight p (B ξ) * w ξ i = 0)
    {x : Ξ → ι → ℝ} {y : Ω → Y} {x₀ : ι → ℝ}
    (hFeas : BundleFeasible P C B x y) (hCons : ∀ ξ : Ξ, x ξ = x₀) :
    ExtensiveFeasible P C x₀ y ∧ phAvg (fun ξ ↦ bundleWeight p (B ξ)) x = x₀ ∧
      (∀ ρ : ℝ, ∑ ξ : Ξ, bundleWeight p (B ξ) *
          (bundleObj p c q (B ξ) (x ξ) y + phQuadPenalty S ρ (w ξ) x₀ (x ξ)) =
        extensiveObj p c q x₀ y) ∧
      ((∀ ξ : Ξ, IsMinOn
          (fun z : (ι → ℝ) × (Ω → Y) ↦
            bundleObj p c q (B ξ) z.1 z.2 + ∑ i ∈ S, w ξ i * z.1 i)
          (bundleSubFeasibleSet P C (B ξ)) (x ξ, y)) →
        IsMinOn (fun z : (ι → ℝ) × (Ω → Y) ↦ extensiveObj p c q z.1 z.2)
          (extensiveFeasibleSet P C) (x₀, y)) := by
  obtain ⟨ω₀⟩ := hp.nonempty; have : Nonempty Ξ := ⟨hB.bundleOf ω₀⟩
  have hExt : ExtensiveFeasible P C x₀ y := by
    refine (extensiveFeasible_iff_bundleSplit_const hB x₀ y).mpr ?_
    have hEq : x = fun _ ↦ x₀ := funext hCons; rwa [← hEq]
  have hAvg : phAvg (fun ξ ↦ bundleWeight p (B ξ)) x = x₀ := by
    have hEq : x = fun _ ↦ x₀ := funext hCons
    rw [hEq]; exact phAvg_const (sum_bundleWeight_eq_one hp hB) x₀
  have hExact : ∀ ρ : ℝ, ∑ ξ : Ξ, bundleWeight p (B ξ) *
          (bundleObj p c q (B ξ) (x ξ) y + phQuadPenalty S ρ (w ξ) x₀ (x ξ)) =
        extensiveObj p c q x₀ y := fun ρ ↦ by
    have hQuad : ∀ ξ : Ξ, phQuadPenalty S ρ (w ξ) x₀ (x ξ) = ∑ i ∈ S, w ξ i * x₀ i := fun ξ ↦ by
      rw [hCons ξ]; exact phQuadPenalty_eq_of_eq fun _ _ ↦ rfl
    simp_rw [hQuad, mul_add, Finset.sum_add_distrib]
    rw [← bundleRelaxObj_apply, sum_bundleWeight_mul_bundleObj_eq_extensiveObj hp hB c q hCons y,
      sum_bundleWeight_mul_dual_eq_zero hw x₀, add_zero]
  refine ⟨hExt, hAvg, hExact, fun hMin ⟨x', y'⟩ hExt' ↦ ?_⟩
  rw [mem_extensiveFeasibleSet_iff] at hExt'
  have hDual := ph_dual_lower_bound hp hB c q S hw hMin hExt'
  have hZero := hExact 0; simp_rw [phQuadPenalty_zero] at hZero
  dsimp only; rwa [hZero] at hDual

/-- Progressive Hedging $\varepsilon$-optimality gap certificate via
`Optimization.relativeOptimalityGap`. -/
theorem ph_dual_relativeOptimalityGap [Fintype Ω] [Fintype Ξ] {P : Set (ι → ℝ)}
    {C : Ω → Set ((ι → ℝ) × Y)} {p : Ω → ℝ} {B : Ξ → Finset Ω}
    (hp : IsProbWeight p) (hB : IsBundlePartition B) (c : (ι → ℝ) → ℝ)
    (q : Ω → (ι → ℝ) → Y → ℝ) (S : Finset ι) {w : Ξ → ι → ℝ}
    (hw : ∀ i ∈ S, ∑ ξ : Ξ, bundleWeight p (B ξ) * w ξ i = 0)
    {xStar : Ξ → ι → ℝ} {yStar : Ξ → Ω → Y}
    (hMin : ∀ ξ : Ξ, IsMinOn
      (fun z : (ι → ℝ) × (Ω → Y) ↦ bundleObj p c q (B ξ) z.1 z.2 + ∑ i ∈ S, w ξ i * z.1 i)
      (bundleSubFeasibleSet P C (B ξ)) (xStar ξ, yStar ξ))
    {xInc x₀ : ι → ℝ} {yInc y₀ : Ω → Y} {ε : ℝ} (hExt₀ : ExtensiveFeasible P C x₀ y₀)
    (hPos : 0 < extensiveObj p c q xInc yInc)
    (hLeInc : extensiveObj p c q x₀ y₀ ≤ extensiveObj p c q xInc yInc)
    (hGap : relativeOptimalityGap (extensiveObj p c q xInc yInc)
      (∑ ξ : Ξ, bundleWeight p (B ξ) *
        (bundleObj p c q (B ξ) (xStar ξ) (yStar ξ) + ∑ i ∈ S, w ξ i * xStar ξ i)) ≤ ε) :
    (1 - ε) * extensiveObj p c q xInc yInc ≤ extensiveObj p c q x₀ y₀ ∧
      extensiveObj p c q xInc yInc - extensiveObj p c q x₀ y₀ ≤
        ε * extensiveObj p c q xInc yInc := by
  have hCert := eps_optimal_of_relativeOptimalityGap_le hPos
    (ph_dual_lower_bound hp hB c q S hw hMin hExt₀) hLeInc hGap
  exact ⟨hCert.1, hCert.2.1⟩

end PenaltiesAndDuality

/-! ### 4. Nontrivial `Fin 2` Progressive Hedging witness -/

section Witnesses

/-- Concrete nontrivial `Fin 2` Progressive Hedging witness demonstrating strict bundle-relaxation
gap at iteration `0` (`bundleRelaxObj = 1 < 2 = extensiveObj`), binary quadratic/linear penalty
equivalence, zero-sum dual price update, and global extensive-form optimality at consensus after
one PH update (`ρ = 2`). -/
theorem exists_nontrivial_ph_fin2_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let B : Fin 2 → Finset (Fin 2) := fun ξ ↦ {ξ}
    let P : Set (Fin 2 → ℝ) := {u | IsBinaryVec u}
    let C : Fin 2 → Set ((Fin 2 → ℝ) × Unit) := fun ω ↦ {z | 1 ≤ z.1 ω}
    let c : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0 + u 1
    let q : Fin 2 → (Fin 2 → ℝ) → Unit → ℝ := fun _ _ _ ↦ 0
    let xInit : Fin 2 → Fin 2 → ℝ := fun ξ i ↦ if ξ = i then 1 else 0
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    let w₁ : Fin 2 → Fin 2 → ℝ := phPriceUpdate (fun ξ ↦ bundleWeight p (B ξ)) 2 0 xInit
    IsProbWeight p ∧ IsBundlePartition B ∧ BundleFeasible P C B xInit (fun _ ↦ ()) ∧
      ¬ IsNonAnticipative xInit ∧
      bundleRelaxObj p c q B xInit (fun _ ↦ ()) < extensiveObj p c q x₀ (fun _ ↦ ()) ∧
      (∀ ξ : Fin 2, phQuadPenalty Finset.univ 2 (w₁ ξ) (phAvg p xInit) (xInit ξ) =
        phLinearPenalty Finset.univ 2 (w₁ ξ) (phAvg p xInit) (xInit ξ) +
          phQuadShift Finset.univ 2 (phAvg p xInit)) ∧
      (∀ i : Fin 2, ∑ ξ : Fin 2, bundleWeight p (B ξ) * w₁ ξ i = 0) ∧
      ExtensiveFeasible P C x₀ (fun _ ↦ ()) ∧
      IsMinOn (fun z : (Fin 2 → ℝ) × (Fin 2 → Unit) ↦ extensiveObj p c q z.1 z.2)
        (extensiveFeasibleSet P C) (x₀, fun _ ↦ ()) := by
  intro p B P C c q xInit x₀ w₁
  have hp : IsProbWeight p := isProbWeight_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hB : IsBundlePartition B := isBundlePartition_iff.mpr fun ω ↦
    ⟨ω, Finset.mem_singleton_self ω, fun ξ hξ ↦ (Finset.mem_singleton.mp hξ).symm⟩
  have hxInitBin : ∀ ξ : Fin 2, IsBinaryVec (xInit ξ) := fun ξ i ↦ by
    dsimp only [xInit]; split_ifs <;> simp [isBinary_iff]
  have hBundleFeas : BundleFeasible P C B xInit (fun _ ↦ ()) := bundleFeasible_iff.mpr
    ⟨hxInitBin, fun ξ ω hω ↦ by rw [Finset.mem_singleton.mp hω]; simp [C, xInit]⟩
  have hNotNonAnt : ¬ IsNonAnticipative xInit := by
    rw [isNonAnticipative_iff]; rintro ⟨u, hu⟩
    have h0 := congrFun (hu 0) 0; have h1 := congrFun (hu 1) 0; simp [xInit] at h0 h1; linarith
  have hRelaxLt :
      bundleRelaxObj p c q B xInit (fun _ ↦ ()) < extensiveObj p c q x₀ (fun _ ↦ ()) := by
    simp [bundleRelaxObj_apply, bundleWeight_apply, bundleObj_apply, extensiveObj_apply,
      p, B, c, q, xInit, x₀]; norm_num
  have hQuadLin : ∀ ξ : Fin 2,
      phQuadPenalty Finset.univ 2 (w₁ ξ) (phAvg p xInit) (xInit ξ) =
        phLinearPenalty Finset.univ 2 (w₁ ξ) (phAvg p xInit) (xInit ξ) +
          phQuadShift Finset.univ 2 (phAvg p xInit) := fun ξ ↦
    phQuadPenalty_eq_phLinearPenalty_add 2 (w₁ ξ) (phAvg p xInit) (xInit ξ)
      (fun i _ ↦ hxInitBin ξ i)
  have hwSum : ∀ i : Fin 2, ∑ ξ : Fin 2, bundleWeight p (B ξ) * w₁ ξ i = 0 := fun i ↦
    phPriceUpdate_weighted_sum_eq_zero (sum_bundleWeight_eq_one hp hB) 2 xInit i (by simp)
  have hConsFeas : BundleFeasible P C B (fun _ ↦ x₀) (fun _ ↦ ()) :=
    bundleFeasible_iff.mpr ⟨fun _ _ ↦ isBinary_one, fun _ _ _ ↦ by simp [C, x₀]⟩
  have hAvgInit : phAvg (fun ξ ↦ bundleWeight p (B ξ)) xInit = fun _ ↦ 1 / 2 := by
    ext i; fin_cases i <;> simp [phAvg_apply, scenarioAvg_apply, bundleWeight_apply, B, p, xInit]
  have hw₁Val : ∀ ξ i : Fin 2, w₁ ξ i = if ξ = i then 1 else -1 := by
    intro ξ i; dsimp only [w₁]; rw [phPriceUpdate_apply, hAvgInit]
    fin_cases ξ <;> fin_cases i <;> simp [xInit] <;> norm_num
  have hMinSub : ∀ ξ : Fin 2, IsMinOn
      (fun z : (Fin 2 → ℝ) × (Fin 2 → Unit) ↦
        bundleObj p c q (B ξ) z.1 z.2 + ∑ i ∈ Finset.univ, w₁ ξ i * z.1 i)
      (bundleSubFeasibleSet P C (B ξ)) ((fun _ ↦ x₀) ξ, fun _ ↦ ()) := by
    intro ξ ⟨u, v⟩ huv
    rw [mem_bundleSubFeasibleSet_iff] at huv
    have huBin : IsBinaryVec u := huv.1
    have huC : 1 ≤ u ξ := huv.2 ξ (Finset.mem_singleton_self ξ)
    dsimp only; simp only [bundleObj_apply, B, c, q, Finset.sum_singleton, mul_zero, add_zero,
      Fin.sum_univ_two, hw₁Val, x₀]
    fin_cases ξ
    · rcases huBin 0 with h0 | h0 <;> rcases huBin 1 with h1 | h1 <;>
        simp [h0, h1] at huC ⊢ <;> norm_num at *
    · rcases huBin 0 with h0 | h0 <;> rcases huBin 1 with h1 | h1 <;>
        simp [h0, h1] at huC ⊢ <;> norm_num at *
  have hConsensus := ph_consensus_feasible_and_exact hp hB c q Finset.univ (fun i _ ↦ hwSum i)
    hConsFeas (fun _ ↦ rfl)
  exact ⟨hp, hB, hBundleFeas, hNotNonAnt, hRelaxLt, hQuadLin, hwSum,
    hConsensus.1, hConsensus.2.2.2 hMinSub⟩

end Witnesses

end Optimization
