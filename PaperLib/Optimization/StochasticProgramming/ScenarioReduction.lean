module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.StochasticProgramming.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Discrete Optimal Transport, Scenario Reduction, and Greedy Forward Selection

This module develops minimum-cost discrete optimal transport over finite scenario sets, the
Dupačová–Gröwe-Kuska–Römisch probability redistribution theorem for optimal scenario reduction,
and the greedy Forward Selection algorithm for scenario subset selection:

1. **Minimum-cost discrete optimal transport**: `Optimization.discreteTransportDist` defines the
   infimum transportation cost between marginal weight vectors `p : ι → ℝ` and `q : κ → ℝ` over
   `MeasureTheory.IsDiscreteCoupling p q`. Compactness of the coupling polytope yields attainment
   (`Optimization.exists_isDiscreteCoupling_discreteTransportDist_eq`), greatest-lower-bound
   characterization, nonnegativity, zero self-cost, a direct bridge to
   `TauCeti.TransportMatrix.cost` (`Optimization.discreteTransportDist_pmf_eq_sInf_cost`), and an
   exact quadratic 2-Wasserstein identity
   (`Optimization.discreteTransportDist_dist_sq_eq_wassersteinEDist_two_sq`).
2. **Nearest-scenario assignment and probability redistribution**:
   `Optimization.scenarioReductionDist`, `Optimization.IsNearestAssign`, the canonical
   `LinearOrder`-tie-broken selector `Optimization.nearestAssign`, Voronoi clusters
   `Optimization.nearestCluster`, and redistributed scenario weights
   `Optimization.redistributedWeights`.
3. **Optimal probability redistribution and Dirac singletons**:
   `Optimization.isWeightVec_redistributedWeights`, the universal lower bound
   `Optimization.scenarioReductionDist_le_discreteTransportDist` over all probability laws
   supported on a nonempty retained subset `J` (requiring neither symmetry nor the triangle
   inequality on the ground cost), exact attainment
   `Optimization.discreteTransportDist_redistributedWeights_eq`, single-scenario formulas
   `Optimization.redistributedWeights_singleton`, `Optimization.scenarioReductionDist_singleton`,
   and `Optimization.discreteTransportDist_single_eq_sum`, and bridges to
   `Optimization.diracWeights` (`Optimization.diracWeights_eq_single`,
   `Optimization.isWeightVec_diracWeights`,
   `Optimization.redistributedWeights_singleton_eq_diracWeights`,
   `Optimization.finiteProbMeasure_diracWeights`,
   `Optimization.discreteTransportDist_diracWeights_eq_sum`).
4. **Greedy Forward Selection**: single-step optimality predicate
   `Optimization.IsForwardSelectionStep`, remaining-set formula
   `Optimization.scenarioReductionDist_insert_eq_sum_erase`, canonical iterated subset and weight
   constructors `Optimization.forwardSelectionSet` and `Optimization.forwardSelectionWeights`,
   cardinality, step-optimality, monotone cost-decrease, and full-cardinality recovery theorems,
   global optimality at `m = 1`, and an explicit `Fin 3` suboptimality witness at `m = 2`
   (`Optimization.exists_fin_three_forwardSelection_two_suboptimal`).

## Main declarations

- `Optimization.discreteTransportDist`, `Optimization.discreteTransportDist_def`,
  `Optimization.discreteTransportDist_le_of_isDiscreteCoupling`,
  `Optimization.exists_isDiscreteCoupling_discreteTransportDist_eq`,
  `Optimization.le_discreteTransportDist_iff`, `Optimization.discreteTransportDist_nonneg`,
  `Optimization.discreteTransportDist_self_eq_zero`, `Optimization.discreteTransportDist_symm`,
  `Optimization.discreteTransportDist_pmf_eq_sInf_cost`,
  `Optimization.discreteTransportDist_dist_sq_eq_wassersteinEDist_two_sq`.
- `Optimization.scenarioReductionDist`, `Optimization.scenarioReductionDist_def`,
  `Optimization.scenarioReductionDist_of_nonempty`, `Optimization.scenarioReductionDist_empty`,
  `Optimization.scenarioReductionDist_univ`.
- `Optimization.IsNearestAssign`, `Optimization.isNearestAssign_def`,
  `Optimization.isNearestAssign_iff`, `Optimization.nearestAssign`,
  `Optimization.nearestAssign_def`, `Optimization.nearestAssign_of_mem`,
  `Optimization.isNearestAssign_nearestAssign`, `Optimization.c_nearestAssign_eq_inf'`,
  `Optimization.nearestAssign_le_of_cost_eq_inf'`.
- `Optimization.nearestCluster`, `Optimization.nearestCluster_def`,
  `Optimization.mem_nearestCluster_iff`, `Optimization.disjoint_nearestCluster`,
  `Optimization.pairwiseDisjoint_nearestCluster`, `Optimization.biUnion_nearestCluster_eq_sdiff`,
  `Optimization.redistributedWeights`, `Optimization.redistributedWeights_def`,
  `Optimization.redistributedWeights_of_mem`, `Optimization.redistributedWeights_of_notMem`,
  `Optimization.redistributedWeights_univ`.
- `Optimization.isWeightVec_redistributedWeights`,
  `Optimization.scenarioReductionDist_le_discreteTransportDist`,
  `Optimization.discreteTransportDist_redistributedWeights_eq`,
  `Optimization.discreteTransportDist_redistributedWeights_le`,
  `Optimization.isNearestAssign_const_singleton`, `Optimization.redistributedWeights_singleton`,
  `Optimization.scenarioReductionDist_singleton`,
  `Optimization.scenarioReductionDist_singleton_eq_sum`,
  `Optimization.discreteTransportDist_single_eq_sum`, `Optimization.diracWeights_eq_single`,
  `Optimization.diracWeights_nonneg`, `Optimization.isWeightVec_diracWeights`,
  `Optimization.redistributedWeights_singleton_eq_diracWeights`,
  `Optimization.finiteProbMeasure_diracWeights`,
  `Optimization.discreteTransportDist_diracWeights_eq_sum`.
- `Optimization.IsForwardSelectionStep`, `Optimization.isForwardSelectionStep_def`,
  `Optimization.isForwardSelectionStep_iff`,
  `Optimization.scenarioReductionDist_insert_eq_sum_erase`,
  `Optimization.forwardSelectionNext`, `Optimization.forwardSelectionNext_def`,
  `Optimization.forwardSelectionSet`, `Optimization.forwardSelectionSet_zero`,
  `Optimization.forwardSelectionSet_succ_of_nonempty`,
  `Optimization.forwardSelectionSet_succ_of_not_nonempty`,
  `Optimization.forwardSelectionWeights`, `Optimization.forwardSelectionWeights_def`,
  `Optimization.forwardSelectionWeights_zero`, `Optimization.forwardSelectionWeights_of_nonempty`,
  `Optimization.card_forwardSelectionSet`, `Optimization.card_forwardSelectionSet_of_le`,
  `Optimization.forwardSelectionSet_nonempty`, `Optimization.isWeightVec_forwardSelectionWeights`,
  `Optimization.isForwardSelectionStep_of_lt_card`, `Optimization.scenarioReductionDist_insert_le`,
  `Optimization.scenarioReductionDist_forwardSelectionSet_succ_le`,
  `Optimization.forwardSelectionSet_card_univ`, `Optimization.forwardSelectionWeights_card_univ`,
  `Optimization.scenarioReductionDist_singleton_le_of_isForwardSelectionStep_empty`,
  `Optimization.sum_mul_cost_le_of_isForwardSelectionStep_empty`,
  `Optimization.discreteTransportDist_single_le_of_isForwardSelectionStep_empty`,
  `Optimization.scenarioReductionDist_forwardSelectionSet_one_le`,
  `Optimization.discreteTransportDist_forwardSelectionWeights_one_le`,
  `Optimization.exists_fin_three_forwardSelection_two_suboptimal`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Optimization

/-! ### 1. Minimum-cost discrete optimal transport -/

section DiscreteTransport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Minimum-cost discrete optimal transport functional between marginal vectors `p : ι → ℝ` and
`q : κ → ℝ` under pairwise ground cost `c : ι → κ → ℝ`, defined as the infimum of
`∑ i, ∑ j, π i j * c i j` over all discrete couplings `MeasureTheory.IsDiscreteCoupling p q π`. -/
noncomputable def discreteTransportDist (p : ι → ℝ) (q : κ → ℝ) (c : ι → κ → ℝ) : ℝ :=
  sInf ((fun π : ι → κ → ℝ ↦ ∑ i, ∑ j, π i j * c i j) ''
    {π | IsDiscreteCoupling p q π})

/-- Definitional equation for `Optimization.discreteTransportDist`. -/
theorem discreteTransportDist_def (p : ι → ℝ) (q : κ → ℝ) (c : ι → κ → ℝ) :
    discreteTransportDist p q c =
      sInf ((fun π : ι → κ → ℝ ↦ ∑ i, ∑ j, π i j * c i j) ''
        {π | IsDiscreteCoupling p q π}) :=
  rfl

private lemma continuous_discreteTransportObj (c : ι → κ → ℝ) :
    Continuous (fun π : ι → κ → ℝ ↦ ∑ i, ∑ j, π i j * c i j) := by
  fun_prop

private lemma bddBelow_image_isDiscreteCoupling (p : ι → ℝ) (q : κ → ℝ) (c : ι → κ → ℝ) :
    BddBelow ((fun π : ι → κ → ℝ ↦ ∑ i, ∑ j, π i j * c i j) ''
      {π | IsDiscreteCoupling p q π}) :=
  ((isCompact_setOf_isDiscreteCoupling p q).image (continuous_discreteTransportObj c)).bddBelow

/-- Every discrete coupling `π` between `p` and `q` bounds
`Optimization.discreteTransportDist p q c` from above by `∑ i, ∑ j, π i j * c i j`. -/
theorem discreteTransportDist_le_of_isDiscreteCoupling {p : ι → ℝ} {q : κ → ℝ} {π : ι → κ → ℝ}
    (hπ : IsDiscreteCoupling p q π) (c : ι → κ → ℝ) :
    discreteTransportDist p q c ≤ ∑ i, ∑ j, π i j * c i j :=
  csInf_le (bddBelow_image_isDiscreteCoupling p q c) ⟨π, hπ, rfl⟩

/-- **Attainment of discrete optimal transport.** For any two weight vectors `p : ι → ℝ` and
`q : κ → ℝ` and any ground cost `c : ι → κ → ℝ`, there exists a discrete coupling `π` attaining
`Optimization.discreteTransportDist p q c`. -/
theorem exists_isDiscreteCoupling_discreteTransportDist_eq {p : ι → ℝ} {q : κ → ℝ}
    (hp : IsWeightVec p) (hq : IsWeightVec q) (c : ι → κ → ℝ) :
    ∃ π : ι → κ → ℝ, IsDiscreteCoupling p q π ∧
      (∑ i, ∑ j, π i j * c i j) = discreteTransportDist p q c := by
  have hne : {π : ι → κ → ℝ | IsDiscreteCoupling p q π}.Nonempty :=
    ⟨fun i j ↦ p i * q j, isDiscreteCoupling_mul hp hq⟩
  obtain ⟨π, hπ, hmin⟩ := (isCompact_setOf_isDiscreteCoupling p q).exists_isMinOn hne
    (continuous_discreteTransportObj c).continuousOn
  refine ⟨π, hπ, le_antisymm ?_ (discreteTransportDist_le_of_isDiscreteCoupling hπ c)⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨π', hπ', rfl⟩
  exact isMinOn_iff.1 hmin π' hπ'

/-- Greatest-lower-bound characterization of `Optimization.discreteTransportDist` for weight
vectors `p` and `q`. -/
theorem le_discreteTransportDist_iff {p : ι → ℝ} {q : κ → ℝ} (hp : IsWeightVec p)
    (hq : IsWeightVec q) (c : ι → κ → ℝ) {b : ℝ} :
    b ≤ discreteTransportDist p q c ↔
      ∀ π : ι → κ → ℝ, IsDiscreteCoupling p q π → b ≤ ∑ i, ∑ j, π i j * c i j := by
  have hne : ((fun π : ι → κ → ℝ ↦ ∑ i, ∑ j, π i j * c i j) ''
      {π | IsDiscreteCoupling p q π}).Nonempty :=
    ⟨_, ⟨fun i j ↦ p i * q j, isDiscreteCoupling_mul hp hq, rfl⟩⟩
  rw [discreteTransportDist_def, le_csInf_iff (bddBelow_image_isDiscreteCoupling p q c) hne,
    Set.forall_mem_image]
  rfl

/-- For weight vectors `p` and `q` and a nonnegative ground cost `c`,
`Optimization.discreteTransportDist p q c` is nonnegative. -/
theorem discreteTransportDist_nonneg {p : ι → ℝ} {q : κ → ℝ} {c : ι → κ → ℝ}
    (hp : IsWeightVec p) (hq : IsWeightVec q) (hc : ∀ i j, 0 ≤ c i j) :
    0 ≤ discreteTransportDist p q c :=
  (le_discreteTransportDist_iff hp hq c).2 fun _ hπ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ.nonneg i j) (hc i j)

/-- If `p` is a weight vector and `c : ι → ι → ℝ` is nonnegative with zero diagonal, then the
self-transport cost `Optimization.discreteTransportDist p p c` equals `0`. -/
theorem discreteTransportDist_self_eq_zero {p : ι → ℝ} {c : ι → ι → ℝ} (hp : IsWeightVec p)
    (hcDiag : ∀ i, c i i = 0) (hcNonneg : ∀ i j, 0 ≤ c i j) :
    discreteTransportDist p p c = 0 := by
  classical
  refine le_antisymm ?_ (discreteTransportDist_nonneg hp hp hcNonneg)
  calc
    discreteTransportDist p p c
        ≤ ∑ i, ∑ j, (if i = j then p i else 0) * c i j :=
          discreteTransportDist_le_of_isDiscreteCoupling (isDiscreteCoupling_diag hp.nonneg) c
    _ = ∑ i, p i * c i i := by simp
    _ = 0 := by simp [hcDiag]

/-- Exchanging marginals and transposing the ground cost leaves
`Optimization.discreteTransportDist` invariant. -/
theorem discreteTransportDist_symm (p : ι → ℝ) (q : κ → ℝ) (c : ι → κ → ℝ) :
    discreteTransportDist p q c = discreteTransportDist q p (fun j i ↦ c i j) := by
  rw [discreteTransportDist_def, discreteTransportDist_def]
  congr 1
  ext r
  constructor
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨fun j i ↦ π i j, isDiscreteCoupling_symm hπ, ?_⟩
    dsimp only
    rw [Finset.sum_comm]
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨fun i j ↦ π j i, isDiscreteCoupling_symm hπ, ?_⟩
    dsimp only
    rw [Finset.sum_comm]

/-- **Bridge to `TauCeti.TransportMatrix`.** For finite probability mass functions `μ : PMF ι` and
`ν : PMF κ`, `Optimization.discreteTransportDist` between their real mass vectors equals the
infimum of `TauCeti.TransportMatrix.cost (Function.uncurry c)` over all transportation matrices in
`TauCeti.TransportMatrix μ ν`. -/
theorem discreteTransportDist_pmf_eq_sInf_cost (μ : PMF ι) (ν : PMF κ) (c : ι → κ → ℝ) :
    discreteTransportDist (fun i ↦ (μ i).toReal) (fun j ↦ (ν j).toReal) c =
      sInf ((TauCeti.TransportMatrix.cost (Function.uncurry c)) ''
        (Set.univ : Set (TauCeti.TransportMatrix μ ν))) := by
  rw [discreteTransportDist_def]
  congr 1
  ext r
  constructor
  · rintro ⟨π, hπ, rfl⟩
    have hf : Function.uncurry π ∈ TauCeti.RealPlans μ ν :=
      ⟨fun q ↦ hπ.nonneg q.1 q.2, fun i ↦ hπ.sum_snd i, fun j ↦ hπ.sum_fst j⟩
    refine ⟨TauCeti.TransportMatrix.ofRealFun hf, Set.mem_univ _, ?_⟩
    rw [TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rintro ⟨A, -, rfl⟩
    refine ⟨fun i j ↦ A.toRealFun (i, j),
      ⟨fun i j ↦ A.toRealFun_nonneg (i, j), A.sum_toRealFun_row, A.sum_toRealFun_col⟩, ?_⟩
    rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Quadratic 2-Wasserstein bridge.** On a pseudometric space with measurable singletons,
`Optimization.discreteTransportDist` with squared metric cost `dist (ξ i) (ζ j) ^ 2` between weight
vectors `p` and `q` equals the squared real 2-Wasserstein distance between
`MeasureTheory.finiteProbMeasure ξ p` and `MeasureTheory.finiteProbMeasure ζ q`. -/
theorem discreteTransportDist_dist_sq_eq_wassersteinEDist_two_sq {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [PseudoMetricSpace X]
    {p : ι → ℝ} {q : κ → ℝ} (hp : IsWeightVec p) (hq : IsWeightVec q)
    (ξ : ι → X) (ζ : κ → X) :
    discreteTransportDist p q (fun i j ↦ dist (ξ i) (ζ j) ^ 2) =
      (TauCeti.wassersteinEDist 2 (finiteProbMeasure ξ p) (finiteProbMeasure ζ q)).toReal ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW, heq⟩ := exists_isDiscreteCoupling_wassersteinDist_two_sq_eq ξ ζ hp hq
    exact heq ▸ discreteTransportDist_le_of_isDiscreteCoupling hW _
  · refine (le_discreteTransportDist_iff hp hq _).2 fun π hπ ↦ ?_
    exact wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling ξ ζ hπ

end DiscreteTransport

/-! ### 2. Nearest-scenario assignment, Voronoi clusters, and probability redistribution -/

section ScenarioReductionDefs

/-- Scenario-reduction functional for probability weights `p : ι → ℝ`, ground cost `c : ι → ι → ℝ`,
and retained scenario subset `J : Finset ι`, equal to
`∑ i ∈ Finset.univ \ J, p i * J.inf' hJ (fun j ↦ c i j)` when `J` is nonempty and `0` when
`J = ∅`. -/
noncomputable def scenarioReductionDist {ι : Type*} [Fintype ι] (p : ι → ℝ) (c : ι → ι → ℝ)
    (J : Finset ι) : ℝ := by
  classical
  exact if hJ : J.Nonempty then ∑ i ∈ Finset.univ \ J, p i * J.inf' hJ (fun j ↦ c i j) else 0

/-- Definitional equation for `Optimization.scenarioReductionDist`. -/
theorem scenarioReductionDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (c : ι → ι → ℝ) (J : Finset ι) :
    scenarioReductionDist p c J =
      if hJ : J.Nonempty then ∑ i ∈ Finset.univ \ J, p i * J.inf' hJ (fun j ↦ c i j) else 0 := by
  unfold scenarioReductionDist
  congr!

/-- Evaluation of `Optimization.scenarioReductionDist` on a nonempty retained subset `J`. -/
@[simp]
theorem scenarioReductionDist_of_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (c : ι → ι → ℝ) {J : Finset ι} (hJ : J.Nonempty) :
    scenarioReductionDist p c J = ∑ i ∈ Finset.univ \ J, p i * J.inf' hJ (fun j ↦ c i j) := by
  rw [scenarioReductionDist_def]
  simp [hJ]

/-- Evaluation of `Optimization.scenarioReductionDist` on the empty subset. -/
@[simp]
theorem scenarioReductionDist_empty {ι : Type*} [Fintype ι] (p : ι → ℝ) (c : ι → ι → ℝ) :
    scenarioReductionDist p c ∅ = 0 := by
  classical
  rw [scenarioReductionDist_def]
  simp

/-- Retaining the full scenario set `Finset.univ` incurs zero scenario-reduction cost. -/
@[simp]
theorem scenarioReductionDist_univ {ι : Type*} [Fintype ι] (p : ι → ℝ) (c : ι → ι → ℝ) :
    scenarioReductionDist p c Finset.univ = 0 := by
  classical
  rw [scenarioReductionDist_def]
  split_ifs with h
  · simp
  · rfl

/-- A map `σ : ι → ι` is a **nearest-scenario assignment** onto `J : Finset ι` under cost
`c : ι → ι → ℝ` if it maps every scenario into `J`, fixes every retained scenario `j ∈ J`, and
assigns each deleted scenario `i ∉ J` to a retained scenario minimizing `j ↦ c i j` over `J`. -/
def IsNearestAssign {ι : Type*} (c : ι → ι → ℝ) (J : Finset ι) (σ : ι → ι) : Prop :=
  (∀ i, σ i ∈ J) ∧ (∀ j ∈ J, σ j = j) ∧ ∀ i ∉ J, ∀ j ∈ J, c i (σ i) ≤ c i j

/-- Definitional equation for `Optimization.IsNearestAssign`. -/
theorem isNearestAssign_def {ι : Type*} (c : ι → ι → ℝ) (J : Finset ι) (σ : ι → ι) :
    IsNearestAssign c J σ =
      ((∀ i, σ i ∈ J) ∧ (∀ j ∈ J, σ j = j) ∧ ∀ i ∉ J, ∀ j ∈ J, c i (σ i) ≤ c i j) :=
  rfl

/-- Characterization of `Optimization.IsNearestAssign`. -/
@[simp, grind =]
theorem isNearestAssign_iff {ι : Type*} (c : ι → ι → ℝ) (J : Finset ι) (σ : ι → ι) :
    IsNearestAssign c J σ ↔
      (∀ i, σ i ∈ J) ∧ (∀ j ∈ J, σ j = j) ∧ ∀ i ∉ J, ∀ j ∈ J, c i (σ i) ≤ c i j :=
  Iff.rfl

/-- Every value of a nearest-scenario assignment belongs to `J`. -/
theorem IsNearestAssign.mem {ι : Type*} {c : ι → ι → ℝ} {J : Finset ι} {σ : ι → ι}
    (h : IsNearestAssign c J σ) (i : ι) : σ i ∈ J :=
  h.1 i

/-- A nearest-scenario assignment fixes every scenario in `J`. -/
theorem IsNearestAssign.eq_of_mem {ι : Type*} {c : ι → ι → ℝ} {J : Finset ι} {σ : ι → ι}
    (h : IsNearestAssign c J σ) {j : ι} (hj : j ∈ J) : σ j = j :=
  h.2.1 j hj

/-- A nearest-scenario assignment achieves a cost no greater than any retained scenario in `J`
for every deleted scenario `i ∉ J`. -/
theorem IsNearestAssign.cost_le {ι : Type*} {c : ι → ι → ℝ} {J : Finset ι} {σ : ι → ι}
    (h : IsNearestAssign c J σ) {i : ι} (hi : i ∉ J) {j : ι} (hj : j ∈ J) :
    c i (σ i) ≤ c i j :=
  h.2.2 i hi j hj

/-- For any deleted scenario `i ∉ J`, any nearest-scenario assignment onto a nonempty `J` attains
`J.inf' hJ (fun j ↦ c i j)`. -/
theorem IsNearestAssign.cost_eq_inf' {ι : Type*} {c : ι → ι → ℝ} {J : Finset ι} {σ : ι → ι}
    (h : IsNearestAssign c J σ) (hJ : J.Nonempty) {i : ι} (hi : i ∉ J) :
    c i (σ i) = J.inf' hJ (fun j ↦ c i j) :=
  le_antisymm
    ((Finset.le_inf'_iff hJ (fun j ↦ c i j)).2 fun _ hj ↦ h.cost_le hi hj)
    (Finset.inf'_le (fun j ↦ c i j) (h.mem i))

/-- The constant map `fun _ ↦ j₀` is always a nearest-scenario assignment onto `{j₀}`. -/
theorem isNearestAssign_const_singleton {ι : Type*} (c : ι → ι → ℝ) (j₀ : ι) :
    IsNearestAssign c {j₀} (fun _ ↦ j₀) := by
  refine ⟨fun _ ↦ Finset.mem_singleton_self j₀, fun j hj ↦ (Finset.mem_singleton.1 hj).symm,
    fun _ _ j hj ↦ ?_⟩
  rw [Finset.mem_singleton.1 hj]

/-- Canonical `LinearOrder`-tie-broken nearest-scenario selector onto a nonempty subset
`J : Finset ι`, fixing `i ∈ J` and sending `i ∉ J` to the least index in `J` attaining
`J.inf' hJ (fun j' ↦ c i j')`. -/
noncomputable def nearestAssign {ι : Type*} [LinearOrder ι] (c : ι → ι → ℝ) {J : Finset ι}
    (hJ : J.Nonempty) (i : ι) : ι :=
  if i ∈ J then i else
    (@Finset.filter ι (fun j ↦ c i j = J.inf' hJ (fun j' ↦ c i j'))
      (Classical.decPred _) J).min'
      (by
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hJ (fun j' ↦ c i j')
        exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj, hjeq.symm⟩⟩)

/-- Definitional equation for `Optimization.nearestAssign`. -/
theorem nearestAssign_def {ι : Type*} [LinearOrder ι] (c : ι → ι → ℝ) {J : Finset ι}
    (hJ : J.Nonempty) (i : ι) :
    nearestAssign c hJ i =
      if i ∈ J then i else
        (@Finset.filter ι (fun j ↦ c i j = J.inf' hJ (fun j' ↦ c i j'))
          (Classical.decPred _) J).min'
          (by
            obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hJ (fun j' ↦ c i j')
            exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj, hjeq.symm⟩⟩) :=
  rfl

/-- `Optimization.nearestAssign` fixes every retained scenario `i ∈ J`. -/
@[simp, grind =]
theorem nearestAssign_of_mem {ι : Type*} [LinearOrder ι] (c : ι → ι → ℝ) {J : Finset ι}
    (hJ : J.Nonempty) {i : ι} (hi : i ∈ J) :
    nearestAssign c hJ i = i := by
  rw [nearestAssign_def]
  simp [hi]

/-- The canonical selector `Optimization.nearestAssign c hJ` satisfies
`Optimization.IsNearestAssign c J`. -/
theorem isNearestAssign_nearestAssign {ι : Type*} [LinearOrder ι] (c : ι → ι → ℝ) {J : Finset ι}
    (hJ : J.Nonempty) :
    IsNearestAssign c J (nearestAssign c hJ) := by
  refine ⟨fun i ↦ ?_, fun j hj ↦ nearestAssign_of_mem c hJ hj, fun i hi j hj ↦ ?_⟩
  · by_cases hi : i ∈ J
    · simpa [nearestAssign_of_mem c hJ hi] using hi
    · let S := @Finset.filter ι (fun j ↦ c i j = J.inf' hJ (fun j' ↦ c i j'))
        (Classical.decPred _) J
      have hSne : S.Nonempty := by
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hJ (fun j' ↦ c i j')
        exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj, hjeq.symm⟩⟩
      have hdef : nearestAssign c hJ i = S.min' hSne := by
        rw [nearestAssign_def]
        simp [hi, S]
      rw [hdef]
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 (Finset.min'_mem S hSne)).1
  · let S := @Finset.filter ι (fun j' ↦ c i j' = J.inf' hJ (fun j'' ↦ c i j''))
      (Classical.decPred _) J
    have hSne : S.Nonempty := by
      obtain ⟨j', hj', hjeq⟩ := Finset.exists_mem_eq_inf' hJ (fun j'' ↦ c i j'')
      exact ⟨j', (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj', hjeq.symm⟩⟩
    have hdef : nearestAssign c hJ i = S.min' hSne := by
      rw [nearestAssign_def]
      simp [hi, S]
    have hmem := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 (Finset.min'_mem S hSne)
    rw [hdef, hmem.2]
    exact Finset.inf'_le (fun j' ↦ c i j') hj

/-- For every deleted scenario `i ∉ J`, `Optimization.nearestAssign c hJ i` attains the minimum
cost `J.inf' hJ (fun j ↦ c i j)`. -/
theorem c_nearestAssign_eq_inf' {ι : Type*} [LinearOrder ι] (c : ι → ι → ℝ) {J : Finset ι}
    (hJ : J.Nonempty) {i : ι} (hi : i ∉ J) :
    c i (nearestAssign c hJ i) = J.inf' hJ (fun j ↦ c i j) :=
  (isNearestAssign_nearestAssign c hJ).cost_eq_inf' hJ hi

/-- Canonical tie-breaking minimality of `Optimization.nearestAssign`: among all `j ∈ J` attaining
`J.inf' hJ (fun j' ↦ c i j')` for `i ∉ J`, `nearestAssign c hJ i` chooses the least index. -/
theorem nearestAssign_le_of_cost_eq_inf' {ι : Type*} [LinearOrder ι] (c : ι → ι → ℝ)
    {J : Finset ι} (hJ : J.Nonempty) {i j : ι} (hi : i ∉ J) (hj : j ∈ J)
    (hc : c i j = J.inf' hJ (fun j' ↦ c i j')) :
    nearestAssign c hJ i ≤ j := by
  rw [nearestAssign_def]
  simp only [hi, ↓reduceIte]
  exact Finset.min'_le _ j ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj, hc⟩)

/-- Deleted-scenario Voronoi cluster of `j` under assignment `σ` relative to retained set `J`,
consisting of all deleted scenarios `i ∈ Finset.univ \ J` mapped to `j` by `σ`. -/
def nearestCluster {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ι) (J : Finset ι) (j : ι) :
    Finset ι :=
  (Finset.univ \ J).filter (fun i ↦ σ i = j)

/-- Definitional equation for `Optimization.nearestCluster`. -/
theorem nearestCluster_def {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ι) (J : Finset ι)
    (j : ι) :
    nearestCluster σ J j = (Finset.univ \ J).filter (fun i ↦ σ i = j) :=
  rfl

/-- Membership characterization for `Optimization.nearestCluster`. -/
@[simp, grind =]
theorem mem_nearestCluster_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ι → ι} {J : Finset ι}
    {j i : ι} :
    i ∈ nearestCluster σ J j ↔ i ∉ J ∧ σ i = j := by
  simp [nearestCluster_def]

/-- Distinct target scenarios have disjoint Voronoi clusters `Optimization.nearestCluster`. -/
theorem disjoint_nearestCluster {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ι) (J : Finset ι)
    {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    Disjoint (nearestCluster σ J j₁) (nearestCluster σ J j₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact hne ((mem_nearestCluster_iff.1 hi₁).2.symm.trans (mem_nearestCluster_iff.1 hi₂).2)

/-- The Voronoi clusters `Optimization.nearestCluster σ J` are pairwise disjoint across any set of
indices. -/
theorem pairwiseDisjoint_nearestCluster {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ι)
    (J : Finset ι) (S : Set ι) :
    S.PairwiseDisjoint (nearestCluster σ J) :=
  fun _ _ _ _ hne ↦ disjoint_nearestCluster σ J hne

/-- When `σ` maps every scenario into `J`, the Voronoi clusters `Optimization.nearestCluster σ J j`
over `j ∈ J` partition the deleted scenarios `Finset.univ \ J`. -/
theorem biUnion_nearestCluster_eq_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ι → ι}
    {J : Finset ι} (hσ : ∀ i, σ i ∈ J) :
    J.biUnion (nearestCluster σ J) = Finset.univ \ J := by
  ext i
  simp only [Finset.mem_biUnion, mem_nearestCluster_iff, Finset.mem_sdiff, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨σ i, hσ i, hi, rfl⟩⟩

/-- Redistributed probability weights on `ι` supported on `J`, assigning each retained scenario
`i ∈ J` its original mass `p i` plus the masses of its deleted-scenario Voronoi cluster
`Optimization.nearestCluster σ J i`, and `0` to `i ∉ J`. -/
def redistributedWeights {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (σ : ι → ι)
    (J : Finset ι) (i : ι) : ℝ :=
  if i ∈ J then p i + ∑ k ∈ nearestCluster σ J i, p k else 0

/-- Definitional equation for `Optimization.redistributedWeights`. -/
theorem redistributedWeights_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (σ : ι → ι)
    (J : Finset ι) (i : ι) :
    redistributedWeights p σ J i =
      if i ∈ J then p i + ∑ k ∈ nearestCluster σ J i, p k else 0 :=
  rfl

/-- Evaluation of `Optimization.redistributedWeights` at a retained scenario `i ∈ J`. -/
@[simp, grind =]
theorem redistributedWeights_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (σ : ι → ι)
    {J : Finset ι} {i : ι} (hi : i ∈ J) :
    redistributedWeights p σ J i = p i + ∑ k ∈ nearestCluster σ J i, p k := by
  rw [redistributedWeights_def]
  simp [hi]

/-- Evaluation of `Optimization.redistributedWeights` at a deleted scenario `i ∉ J`. -/
@[simp, grind =]
theorem redistributedWeights_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (σ : ι → ι) {J : Finset ι} {i : ι} (hi : i ∉ J) :
    redistributedWeights p σ J i = 0 := by
  rw [redistributedWeights_def]
  simp [hi]

/-- Retaining all scenarios `Finset.univ` leaves weights unchanged under
`Optimization.redistributedWeights`. -/
@[simp]
theorem redistributedWeights_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (σ : ι → ι) :
    redistributedWeights p σ Finset.univ = p := by
  ext i
  simp [nearestCluster_def]

end ScenarioReductionDefs

/-! ### 3. Optimal probability redistribution -/

section OptimalRedistribution

variable {ι : Type*} [Fintype ι]

private lemma redistributedWeights_eq_sum_filter [DecidableEq ι] (p : ι → ℝ) {J : Finset ι}
    {σ : ι → ι} (hmem : ∀ i, σ i ∈ J) (hfix : ∀ j ∈ J, σ j = j) (j : ι) :
    redistributedWeights p σ J j = ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), p i := by
  by_cases hj : j ∈ J
  · rw [redistributedWeights_of_mem p σ hj]
    have hset : Finset.univ.filter (fun i ↦ σ i = j) = insert j (nearestCluster σ J j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        mem_nearestCluster_iff]
      constructor
      · intro hσi
        by_cases hi : i ∈ J
        · exact Or.inl ((hfix i hi).symm.trans hσi)
        · exact Or.inr ⟨hi, hσi⟩
      · rintro (rfl | ⟨_, hσi⟩)
        · exact hfix i hj
        · exact hσi
    have hjnot : j ∉ nearestCluster σ J j := fun h ↦ (mem_nearestCluster_iff.1 h).1 hj
    rw [hset, Finset.sum_insert hjnot]
  · rw [redistributedWeights_of_notMem p σ hj]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact False.elim (hj ((Finset.mem_filter.1 hi).2 ▸ hmem i))

/-- Redistributing a weight vector `p` along any nearest-scenario assignment `σ` produces a valid
weight vector `MeasureTheory.IsWeightVec (redistributedWeights p σ J)`. -/
theorem isWeightVec_redistributedWeights [DecidableEq ι] {p : ι → ℝ} {c : ι → ι → ℝ}
    {J : Finset ι} {σ : ι → ι} (hp : IsWeightVec p) (hσ : IsNearestAssign c J σ) :
    IsWeightVec (redistributedWeights p σ J) := by
  rw [isWeightVec_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [redistributedWeights_eq_sum_filter p hσ.mem hσ.2.1 j]
    exact Finset.sum_nonneg fun i _ ↦ hp.nonneg i
  · simp_rw [redistributedWeights_eq_sum_filter p hσ.mem hσ.2.1]
    rw [Finset.sum_fiberwise Finset.univ σ p]
    exact hp.sum_eq_one

/-- **Dupačová–Gröwe-Kuska–Römisch lower bound.** For any weight vectors `p` and `q` with `q`
supported on a nonempty subset `J` and any ground cost `c` that is nonnegative on `J × J` (without
symmetry or the triangle inequality), `Optimization.scenarioReductionDist p c J` bounds
`Optimization.discreteTransportDist p q c` from below. -/
theorem scenarioReductionDist_le_discreteTransportDist {p q : ι → ℝ} {J : Finset ι}
    {c : ι → ι → ℝ} (hp : IsWeightVec p) (hq : IsWeightVec q) (hqSupp : ∀ i ∉ J, q i = 0)
    (hJ : J.Nonempty) (hcNonneg : ∀ j₁ ∈ J, ∀ j₂ ∈ J, 0 ≤ c j₁ j₂) :
    scenarioReductionDist p c J ≤ discreteTransportDist p q c := by
  classical
  refine (le_discreteTransportDist_iff hp hq c).2 fun π hπ ↦ ?_
  have hπ_zero : ∀ i, ∀ j ∉ J, π i j = 0 := fun i j hj ↦
    le_antisymm ((hπ.le_right i j).trans_eq (hqSupp j hj)) (hπ.nonneg i j)
  have hrow_cost : ∀ i, ∑ j, π i j * c i j = ∑ j ∈ J, π i j * c i j := fun i ↦
    (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [hπ_zero i j hj]).symm
  have hrow_mass : ∀ i, ∑ j ∈ J, π i j = p i := fun i ↦ by
    rw [Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ hπ_zero i j hj]
    exact hπ.sum_snd i
  simp_rw [hrow_cost]
  rw [scenarioReductionDist_of_nonempty p c hJ, ← Finset.sum_sdiff (Finset.subset_univ J)]
  have hJ_nonneg : 0 ≤ ∑ i ∈ J, ∑ j ∈ J, π i j * c i j :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hπ.nonneg i j) (hcNonneg i hi j hj)
  have hsdiff_le :
      ∑ i ∈ Finset.univ \ J, p i * J.inf' hJ (fun j ↦ c i j) ≤
        ∑ i ∈ Finset.univ \ J, ∑ j ∈ J, π i j * c i j := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← hrow_mass i, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j' ↦ c i j') hj) (hπ.nonneg i j)
  linarith

/-- **Dupačová–Gröwe-Kuska–Römisch optimal probability redistribution.** If `p` is a weight
vector, `J` is nonempty, `σ` is a nearest-scenario assignment onto `J`, and `c` has zero diagonal
on `J` and nonnegative entries on `J × J`, then the discrete optimal transport cost from `p` to
`Optimization.redistributedWeights p σ J` equals `Optimization.scenarioReductionDist p c J`. -/
theorem discreteTransportDist_redistributedWeights_eq [DecidableEq ι] {p : ι → ℝ} {J : Finset ι}
    {c : ι → ι → ℝ} {σ : ι → ι} (hp : IsWeightVec p) (hJ : J.Nonempty)
    (hσ : IsNearestAssign c J σ) (hcDiag : ∀ j ∈ J, c j j = 0)
    (hcNonneg : ∀ j₁ ∈ J, ∀ j₂ ∈ J, 0 ≤ c j₁ j₂) :
    discreteTransportDist p (redistributedWeights p σ J) c = scenarioReductionDist p c J := by
  refine le_antisymm ?_
    (scenarioReductionDist_le_discreteTransportDist hp (isWeightVec_redistributedWeights hp hσ)
      (fun i hi ↦ redistributedWeights_of_notMem p σ hi) hJ hcNonneg)
  let π : ι → ι → ℝ := fun i j ↦ if σ i = j then p i else 0
  have hπ : IsDiscreteCoupling p (redistributedWeights p σ J) π := by
    rw [isDiscreteCoupling_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ by simp [π], fun j ↦ ?_⟩
    · dsimp only [π]
      split_ifs
      · exact hp.nonneg i
      · exact le_rfl
    · simp_rw [π, ← Finset.sum_filter]
      exact (redistributedWeights_eq_sum_filter p hσ.mem hσ.2.1 j).symm
  calc
    discreteTransportDist p (redistributedWeights p σ J) c
        ≤ ∑ i, ∑ j, π i j * c i j := discreteTransportDist_le_of_isDiscreteCoupling hπ c
    _ = ∑ i, p i * c i (σ i) := by simp [π]
    _ = ∑ i ∈ Finset.univ \ J, p i * c i (σ i) + ∑ i ∈ J, p i * c i (σ i) :=
          (Finset.sum_sdiff (Finset.subset_univ J)).symm
    _ = scenarioReductionDist p c J := by
          have hJ0 : ∑ i ∈ J, p i * c i (σ i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by rw [hσ.eq_of_mem hi, hcDiag i hi, mul_zero]
          have hsdiff :
              ∑ i ∈ Finset.univ \ J, p i * c i (σ i) =
                ∑ i ∈ Finset.univ \ J, p i * J.inf' hJ (fun j ↦ c i j) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [hσ.cost_eq_inf' hJ (Finset.mem_sdiff.1 hi).2]
          rw [hJ0, add_zero, hsdiff, scenarioReductionDist_of_nonempty p c hJ]

/-- Optimality of `Optimization.redistributedWeights` among all probability weight vectors `q`
supported on `J`. -/
theorem discreteTransportDist_redistributedWeights_le [DecidableEq ι] {p q : ι → ℝ} {J : Finset ι}
    {c : ι → ι → ℝ} {σ : ι → ι} (hp : IsWeightVec p) (hq : IsWeightVec q)
    (hqSupp : ∀ i ∉ J, q i = 0) (hJ : J.Nonempty) (hσ : IsNearestAssign c J σ)
    (hcDiag : ∀ j ∈ J, c j j = 0) (hcNonneg : ∀ j₁ ∈ J, ∀ j₂ ∈ J, 0 ≤ c j₁ j₂) :
    discreteTransportDist p (redistributedWeights p σ J) c ≤ discreteTransportDist p q c := by
  rw [discreteTransportDist_redistributedWeights_eq hp hJ hσ hcDiag hcNonneg]
  exact scenarioReductionDist_le_discreteTransportDist hp hq hqSupp hJ hcNonneg

/-- For a single retained scenario `J = {j₀}`, `Optimization.redistributedWeights` concentrates
all probability mass `1` at `j₀`. -/
theorem redistributedWeights_singleton [DecidableEq ι] {p : ι → ℝ} {c : ι → ι → ℝ} {j₀ : ι}
    {σ : ι → ι} (hp : IsWeightVec p) (hσ : IsNearestAssign c {j₀} σ) :
    redistributedWeights p σ {j₀} = Pi.single j₀ 1 := by
  ext i
  by_cases hi : i = j₀
  · subst hi
    rw [redistributedWeights_eq_sum_filter p hσ.mem hσ.2.1 i, Pi.single_eq_same]
    have hall : Finset.univ.filter (fun k ↦ σ k = i) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ Finset.mem_singleton.1 (hσ.mem k)
    rw [hall, hp.sum_eq_one]
  · rw [redistributedWeights_of_notMem p σ (Finset.notMem_singleton.2 hi),
      Pi.single_eq_of_ne hi 1]

/-- Single-scenario formula for `Optimization.scenarioReductionDist` at `{j₀}`. -/
theorem scenarioReductionDist_singleton [DecidableEq ι] (p : ι → ℝ) (c : ι → ι → ℝ) (j₀ : ι) :
    scenarioReductionDist p c {j₀} = ∑ i ∈ Finset.univ.erase j₀, p i * c i j₀ := by
  rw [scenarioReductionDist_of_nonempty p c (Finset.singleton_nonempty j₀),
    Finset.sdiff_singleton_eq_erase]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.inf'_singleton]

/-- When `c j₀ j₀ = 0`, `Optimization.scenarioReductionDist p c {j₀}` equals the full weighted sum
`∑ i, p i * c i j₀`. -/
theorem scenarioReductionDist_singleton_eq_sum (p : ι → ℝ) (c : ι → ι → ℝ) {j₀ : ι}
    (hc : c j₀ j₀ = 0) :
    scenarioReductionDist p c {j₀} = ∑ i, p i * c i j₀ := by
  classical
  rw [scenarioReductionDist_singleton, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hc,
    mul_zero, zero_add]

/-- Transporting a weight vector `p : ι → ℝ` to the Dirac weight vector `Pi.single j₀ 1 : κ → ℝ`
has exact optimal transport cost `∑ i, p i * c i j₀`. -/
theorem discreteTransportDist_single_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ι → ℝ}
    (hp : IsWeightVec p) (j₀ : κ) (c : ι → κ → ℝ) :
    discreteTransportDist p (Pi.single j₀ 1) c = ∑ i, p i * c i j₀ := by
  have hsingle : IsWeightVec (Pi.single j₀ (1 : ℝ)) := by
    rw [isWeightVec_iff]
    refine ⟨fun j ↦ ?_, by simp⟩
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [hj]
  refine le_antisymm ?_ ?_
  · let π : ι → κ → ℝ := fun i j ↦ if j = j₀ then p i else 0
    have hπ : IsDiscreteCoupling p (Pi.single j₀ 1) π := by
      rw [isDiscreteCoupling_iff]
      refine ⟨fun i j ↦ ?_, fun i ↦ by simp [π], fun j ↦ ?_⟩
      · dsimp only [π]
        split_ifs
        · exact hp.nonneg i
        · exact le_rfl
      · by_cases hj : j = j₀
        · subst hj; simp [π, hp.sum_eq_one]
        · simp [π, hj]
    calc
      discreteTransportDist p (Pi.single j₀ 1) c
          ≤ ∑ i, ∑ j, π i j * c i j := discreteTransportDist_le_of_isDiscreteCoupling hπ c
      _ = ∑ i, p i * c i j₀ := by simp [π]
  · refine (le_discreteTransportDist_iff hp hsingle c).2 fun π hπ ↦ ?_
    have hzero : ∀ i, ∀ j ≠ j₀, π i j = 0 := fun i j hj ↦
      le_antisymm ((hπ.le_right i j).trans_eq (Pi.single_eq_of_ne hj 1)) (hπ.nonneg i j)
    have hdiag : ∀ i, π i j₀ = p i := fun i ↦ by
      have hrow := hπ.sum_snd i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        Finset.sum_eq_zero (fun j hj ↦ hzero i j (Finset.ne_of_mem_erase hj)), add_zero] at hrow
      exact hrow
    have heq : ∑ i, ∑ j, π i j * c i j = ∑ i, p i * c i j₀ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        Finset.sum_eq_zero (fun j hj ↦ by rw [hzero i j (Finset.ne_of_mem_erase hj), zero_mul]),
        add_zero, hdiag i]
    exact heq.ge

end OptimalRedistribution

section DiracWeightsBasic

variable {ι : Type*}

/-- Every coordinate of `Optimization.diracWeights j` is nonnegative. -/
theorem diracWeights_nonneg (j i : ι) : 0 ≤ diracWeights j i := by
  by_cases h : i = j
  · subst h; rw [diracWeights_self]; norm_num
  · rw [diracWeights_of_ne h]

/-- Under `[DecidableEq ι]`, `Optimization.diracWeights j` coincides with `Pi.single j 1`. -/
theorem diracWeights_eq_single [DecidableEq ι] (j : ι) :
    diracWeights j = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h; rw [diracWeights_self, Pi.single_eq_same]
  · rw [diracWeights_of_ne h, Pi.single_eq_of_ne h]

end DiracWeightsBasic

section DiracWeightsTransport

variable {ι : Type*} [Fintype ι]

/-- On a finite scenario index type, `Optimization.diracWeights j` is a probability weight vector
(`MeasureTheory.IsWeightVec`). -/
theorem isWeightVec_diracWeights (j : ι) : IsWeightVec (diracWeights j) := by
  have h := isProbWeights_dirac j
  exact ⟨h.nonneg, h.sum_eq_one⟩

/-- Optimal probability redistribution of a weight vector `p` onto a singleton retained set `{j}`
along any nearest-scenario assignment equals `Optimization.diracWeights j`. -/
theorem redistributedWeights_singleton_eq_diracWeights [DecidableEq ι] {p : ι → ℝ}
    (hp : IsWeightVec p) {c : ι → ι → ℝ} {σ : ι → ι} (j : ι)
    (hσ : IsNearestAssign c {j} σ) :
    redistributedWeights p σ {j} = diracWeights j := by
  rw [redistributedWeights_singleton hp hσ, diracWeights_eq_single]

/-- The finite probability measure on `X` weighted by `Optimization.diracWeights j` equals the
Dirac measure `MeasureTheory.Measure.dirac (ξ j)`. -/
theorem finiteProbMeasure_diracWeights {X : Type*} [MeasurableSpace X] (ξ : ι → X) (j : ι) :
    finiteProbMeasure ξ (diracWeights j) = Measure.dirac (ξ j) := by
  rw [finiteProbMeasure_def, Finset.sum_eq_single j]
  · rw [diracWeights_self]; simp
  · intro i _ hij
    rw [diracWeights_of_ne hij]; simp
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Minimum-cost discrete optimal transport from a weight vector `p : ι → ℝ` to a point mass
`Optimization.diracWeights j : κ → ℝ` equals `∑ i, p i * c i j`. -/
theorem discreteTransportDist_diracWeights_eq_sum {κ : Type*} [Fintype κ] {p : ι → ℝ}
    (hp : IsWeightVec p) (j : κ) (c : ι → κ → ℝ) :
    discreteTransportDist p (diracWeights j) c = ∑ i, p i * c i j := by
  classical
  rw [diracWeights_eq_single, discreteTransportDist_single_eq_sum hp j c]

end DiracWeightsTransport

/-! ### 4. Greedy Forward Selection algorithm -/

section ForwardSelection

variable {ι : Type*} [Fintype ι]

/-- Single-step greedy Forward Selection optimality condition: `j` belongs to the remaining
scenario set `Finset.univ \ J` and minimizes `j' ↦ scenarioReductionDist p c (insert j' J)` over
all `j' ∈ Finset.univ \ J`. -/
def IsForwardSelectionStep (p : ι → ℝ) (c : ι → ι → ℝ) (J : Finset ι) (j : ι) : Prop := by
  classical
  exact j ∈ Finset.univ \ J ∧
    ∀ j' ∈ Finset.univ \ J,
      scenarioReductionDist p c (insert j J) ≤ scenarioReductionDist p c (insert j' J)

/-- Characterization of `Optimization.IsForwardSelectionStep`. -/
@[simp, grind =]
theorem isForwardSelectionStep_iff [DecidableEq ι] (p : ι → ℝ) (c : ι → ι → ℝ) (J : Finset ι)
    (j : ι) :
    IsForwardSelectionStep p c J j ↔
      j ∈ Finset.univ \ J ∧
        ∀ j' ∈ Finset.univ \ J,
          scenarioReductionDist p c (insert j J) ≤ scenarioReductionDist p c (insert j' J) := by
  unfold IsForwardSelectionStep
  constructor <;> rintro ⟨hj, hall⟩ <;> refine ⟨by simpa using hj, fun j' hj' ↦ ?_⟩
  · convert hall j' (by simpa using hj') using 2 <;> ext y <;> simp
  · convert hall j' (by simpa using hj') using 2 <;> ext y <;> simp

/-- Definitional equation for `Optimization.IsForwardSelectionStep`. -/
theorem isForwardSelectionStep_def [DecidableEq ι] (p : ι → ℝ) (c : ι → ι → ℝ) (J : Finset ι)
    (j : ι) :
    IsForwardSelectionStep p c J j =
      (j ∈ Finset.univ \ J ∧
        ∀ j' ∈ Finset.univ \ J,
          scenarioReductionDist p c (insert j J) ≤ scenarioReductionDist p c (insert j' J)) :=
  propext (isForwardSelectionStep_iff p c J j)

/-- Remaining-set representation of `Optimization.scenarioReductionDist p c (insert j' J)` over
`(Finset.univ \ J).erase j'`. -/
theorem scenarioReductionDist_insert_eq_sum_erase [DecidableEq ι] (p : ι → ℝ) (c : ι → ι → ℝ)
    (J : Finset ι) (j' : ι) :
    scenarioReductionDist p c (insert j' J) =
      ∑ i ∈ (Finset.univ \ J).erase j',
        p i * (insert j' J).inf' (Finset.insert_nonempty j' J) (fun j'' ↦ c i j'') := by
  have hsdiff : Finset.univ \ insert j' J = (Finset.univ \ J).erase j' := by
    ext i
    simp
  rw [scenarioReductionDist_of_nonempty p c (Finset.insert_nonempty j' J), hsdiff]

/-- Adding any scenario `j` to a nonempty retained set `J` cannot increase
`Optimization.scenarioReductionDist` when weights and ground costs are nonnegative. -/
theorem scenarioReductionDist_insert_le [DecidableEq ι] {p : ι → ℝ} {c : ι → ι → ℝ}
    {J : Finset ι} (hp : ∀ i, 0 ≤ p i) (hcNonneg : ∀ i j, 0 ≤ c i j) (hJ : J.Nonempty)
    (j : ι) :
    scenarioReductionDist p c (insert j J) ≤ scenarioReductionDist p c J := by
  rw [scenarioReductionDist_of_nonempty p c (Finset.insert_nonempty j J),
    scenarioReductionDist_of_nonempty p c hJ]
  have hsub : Finset.univ \ insert j J ⊆ Finset.univ \ J :=
    Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert j J)
  calc
    ∑ i ∈ Finset.univ \ insert j J,
        p i * (insert j J).inf' (Finset.insert_nonempty j J) (fun j' ↦ c i j')
        ≤ ∑ i ∈ Finset.univ \ insert j J, p i * J.inf' hJ (fun j' ↦ c i j') := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hp i)
          exact (Finset.le_inf'_iff hJ (fun j' ↦ c i j')).2 fun _ hj' ↦
            Finset.inf'_le (fun j'' ↦ c i j'') (Finset.mem_insert_of_mem hj')
    _ ≤ ∑ i ∈ Finset.univ \ J, p i * J.inf' hJ (fun j' ↦ c i j') := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ?_
          exact mul_nonneg (hp i)
            ((Finset.le_inf'_iff hJ (fun j' ↦ c i j')).2 fun j' _ ↦ hcNonneg i j')

/-- Canonical `LinearOrder`-least remaining scenario in `Finset.univ \ J` minimizing
`j ↦ scenarioReductionDist p c (insert j J)`. -/
noncomputable def forwardSelectionNext [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ)
    {J : Finset ι} (hR : (Finset.univ \ J).Nonempty) : ι :=
  (@Finset.filter ι
    (fun j ↦ scenarioReductionDist p c (insert j J) =
      (Finset.univ \ J).inf' hR (fun j' ↦ scenarioReductionDist p c (insert j' J)))
    (Classical.decPred _) (Finset.univ \ J)).min'
    (by
      obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hR
        (fun j' ↦ scenarioReductionDist p c (insert j' J))
      exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj, hjeq.symm⟩⟩)

/-- Definitional equation for `Optimization.forwardSelectionNext`. -/
theorem forwardSelectionNext_def [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ)
    {J : Finset ι} (hR : (Finset.univ \ J).Nonempty) :
    forwardSelectionNext p c hR =
      (@Finset.filter ι
        (fun j ↦ scenarioReductionDist p c (insert j J) =
          (Finset.univ \ J).inf' hR (fun j' ↦ scenarioReductionDist p c (insert j' J)))
        (Classical.decPred _) (Finset.univ \ J)).min'
        (by
          obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hR
            (fun j' ↦ scenarioReductionDist p c (insert j' J))
          exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj, hjeq.symm⟩⟩) :=
  rfl

private lemma isForwardSelectionStep_forwardSelectionNext [LinearOrder ι] (p : ι → ℝ)
    (c : ι → ι → ℝ) {J : Finset ι} (hR : (Finset.univ \ J).Nonempty) :
    IsForwardSelectionStep p c J (forwardSelectionNext p c hR) ∧
      ∀ j', IsForwardSelectionStep p c J j' → forwardSelectionNext p c hR ≤ j' := by
  let S := @Finset.filter ι
    (fun j ↦ scenarioReductionDist p c (insert j J) =
      (Finset.univ \ J).inf' hR (fun j' ↦ scenarioReductionDist p c (insert j' J)))
    (Classical.decPred _) (Finset.univ \ J)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hR
      (fun j' ↦ scenarioReductionDist p c (insert j' J))
    exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj, hjeq.symm⟩⟩
  have hdef : forwardSelectionNext p c hR = S.min' hSne := rfl
  have hmem : S.min' hSne ∈ S := Finset.min'_mem S hSne
  obtain ⟨hR_min, heq_min⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hmem
  rw [hdef]
  refine ⟨(isForwardSelectionStep_iff p c J _).2 ⟨hR_min, fun j' hj' ↦ ?_⟩, fun j' hj' ↦ ?_⟩
  · rw [heq_min]
    exact Finset.inf'_le (fun j'' ↦ scenarioReductionDist p c (insert j'' J)) hj'
  · obtain ⟨hj'R, hj'le⟩ := (isForwardSelectionStep_iff p c J j').1 hj'
    refine Finset.min'_le S j' ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hj'R, ?_⟩)
    exact le_antisymm
      ((Finset.le_inf'_iff hR (fun j'' ↦ scenarioReductionDist p c (insert j'' J))).2 hj'le)
      (Finset.inf'_le (fun j'' ↦ scenarioReductionDist p c (insert j'' J)) hj'R)

/-- Canonical `m`-step greedy Forward Selection scenario subset on a linearly ordered finite index
type `ι`, starting from `∅` and iteratively inserting `Optimization.forwardSelectionNext` while
`Finset.univ \ J` is nonempty. -/
noncomputable def forwardSelectionSet [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) : ℕ → Finset ι
  | 0 => ∅
  | k + 1 =>
    let J := forwardSelectionSet p c k
    if hR : (Finset.univ \ J).Nonempty then
      insert (forwardSelectionNext p c hR) J
    else
      J

/-- At `m = 0`, `Optimization.forwardSelectionSet` is empty. -/
@[simp]
theorem forwardSelectionSet_zero [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) :
    forwardSelectionSet p c 0 = ∅ :=
  rfl

/-- Successor step of `Optimization.forwardSelectionSet` when remaining scenarios exist. -/
theorem forwardSelectionSet_succ_of_nonempty [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) {k : ℕ}
    (hR : (Finset.univ \ forwardSelectionSet p c k).Nonempty) :
    forwardSelectionSet p c (k + 1) =
      insert (forwardSelectionNext p c hR) (forwardSelectionSet p c k) := by
  simp [forwardSelectionSet, hR]

/-- Successor step of `Optimization.forwardSelectionSet` once all scenarios are retained. -/
theorem forwardSelectionSet_succ_of_not_nonempty [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ)
    {k : ℕ} (hR : ¬ (Finset.univ \ forwardSelectionSet p c k).Nonempty) :
    forwardSelectionSet p c (k + 1) = forwardSelectionSet p c k := by
  simp [forwardSelectionSet, hR]

/-- Canonical `m`-step Forward Selection redistributed probability weights, given by
`Optimization.redistributedWeights` along `Optimization.nearestAssign` when
`Optimization.forwardSelectionSet p c m` is nonempty and `0` otherwise. -/
noncomputable def forwardSelectionWeights [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) (m : ℕ) :
    ι → ℝ :=
  if h : (forwardSelectionSet p c m).Nonempty then
    redistributedWeights p (nearestAssign c h) (forwardSelectionSet p c m)
  else
    0

/-- Definitional equation for `Optimization.forwardSelectionWeights`. -/
theorem forwardSelectionWeights_def [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) (m : ℕ) :
    forwardSelectionWeights p c m =
      if h : (forwardSelectionSet p c m).Nonempty then
        redistributedWeights p (nearestAssign c h) (forwardSelectionSet p c m)
      else
        0 :=
  rfl

/-- At `m = 0`, `Optimization.forwardSelectionWeights` is identically `0`. -/
@[simp]
theorem forwardSelectionWeights_zero [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) :
    forwardSelectionWeights p c 0 = 0 := by
  simp [forwardSelectionWeights_def]

/-- Evaluation of `Optimization.forwardSelectionWeights` when `forwardSelectionSet p c m` is
nonempty. -/
@[simp]
theorem forwardSelectionWeights_of_nonempty [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) {m : ℕ}
    (h : (forwardSelectionSet p c m).Nonempty) :
    forwardSelectionWeights p c m =
      redistributedWeights p (nearestAssign c h) (forwardSelectionSet p c m) := by
  rw [forwardSelectionWeights_def]
  simp [h]

/-- After `m` greedy Forward Selection steps, the retained scenario set has cardinality
`min m (Fintype.card ι)`. -/
theorem card_forwardSelectionSet [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) (m : ℕ) :
    (forwardSelectionSet p c m).card = min m (Fintype.card ι) := by
  induction m with
  | zero => simp
  | succ k ih =>
    set J := forwardSelectionSet p c k
    by_cases hk : k < Fintype.card ι
    · have hJcard : J.card = k := ih.trans (Nat.min_eq_left hk.le)
      have hR : (Finset.univ \ J).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ J),
          Finset.card_univ, hJcard]
        omega
      have hstep : forwardSelectionSet p c (k + 1) = insert (forwardSelectionNext p c hR) J :=
        forwardSelectionSet_succ_of_nonempty p c hR
      have hnotMem : forwardSelectionNext p c hR ∉ J := by
        have h := (isForwardSelectionStep_forwardSelectionNext p c hR).1
        exact (Finset.mem_sdiff.1 ((isForwardSelectionStep_iff p c J _).1 h).1).2
      rw [hstep, Finset.card_insert_of_notMem hnotMem, hJcard]
      omega
    · have hkle : Fintype.card ι ≤ k := Nat.le_of_not_lt hk
      have hJcard : J.card = Fintype.card ι := ih.trans (Nat.min_eq_right hkle)
      have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J hJcard
      have hR : ¬ (Finset.univ \ J).Nonempty := by simp [hJuniv]
      have hstep : forwardSelectionSet p c (k + 1) = J :=
        forwardSelectionSet_succ_of_not_nonempty p c hR
      rw [hstep, hJcard]
      omega

/-- When `m ≤ Fintype.card ι`, `Optimization.forwardSelectionSet p c m` has exact cardinality
`m`. -/
theorem card_forwardSelectionSet_of_le [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) :
    (forwardSelectionSet p c m).card = m :=
  (card_forwardSelectionSet p c m).trans (Nat.min_eq_left hm)

/-- On a nonempty index type, `Optimization.forwardSelectionSet p c m` is nonempty for every
`0 < m`. -/
theorem forwardSelectionSet_nonempty [LinearOrder ι] [Nonempty ι] (p : ι → ℝ) (c : ι → ι → ℝ)
    {m : ℕ} (hm : 0 < m) :
    (forwardSelectionSet p c m).Nonempty := by
  rw [← Finset.card_pos, card_forwardSelectionSet]
  exact lt_min hm Fintype.card_pos

/-- On a nonempty index type, `Optimization.forwardSelectionWeights p c m` is a valid weight vector
for every `0 < m` whenever `p` is a weight vector. -/
theorem isWeightVec_forwardSelectionWeights [LinearOrder ι] [Nonempty ι] {p : ι → ℝ} {m : ℕ}
    (hp : IsWeightVec p) (c : ι → ι → ℝ) (hm : 0 < m) :
    IsWeightVec (forwardSelectionWeights p c m) := by
  have hne := forwardSelectionSet_nonempty p c hm
  rw [forwardSelectionWeights_of_nonempty p c hne]
  exact isWeightVec_redistributedWeights hp (isNearestAssign_nearestAssign c hne)

/-- Every greedy step `k < Fintype.card ι` inserts the `LinearOrder`-least scenario satisfying
`Optimization.IsForwardSelectionStep` for `Optimization.forwardSelectionSet p c k`. -/
theorem isForwardSelectionStep_of_lt_card [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) {k : ℕ}
    (hk : k < Fintype.card ι) :
    ∃ j : ι,
      forwardSelectionSet p c (k + 1) = insert j (forwardSelectionSet p c k) ∧
        IsForwardSelectionStep p c (forwardSelectionSet p c k) j ∧
        ∀ j', IsForwardSelectionStep p c (forwardSelectionSet p c k) j' → j ≤ j' := by
  set J := forwardSelectionSet p c k
  have hJcard : J.card = k := card_forwardSelectionSet_of_le p c hk.le
  have hR : (Finset.univ \ J).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
      hJcard]
    omega
  obtain ⟨hstep, hmin⟩ := isForwardSelectionStep_forwardSelectionNext p c hR
  exact ⟨forwardSelectionNext p c hR, forwardSelectionSet_succ_of_nonempty p c hR, hstep, hmin⟩

/-- From step `k ≥ 1` onward on a nonempty index type, greedy Forward Selection monotonically
decreases `Optimization.scenarioReductionDist` when weights and ground costs are nonnegative. -/
theorem scenarioReductionDist_forwardSelectionSet_succ_le [LinearOrder ι] [Nonempty ι]
    {p : ι → ℝ} {c : ι → ι → ℝ} {k : ℕ} (hp : ∀ i, 0 ≤ p i) (hcNonneg : ∀ i j, 0 ≤ c i j)
    (hk : 0 < k) :
    scenarioReductionDist p c (forwardSelectionSet p c (k + 1)) ≤
      scenarioReductionDist p c (forwardSelectionSet p c k) := by
  by_cases hlt : k < Fintype.card ι
  · obtain ⟨j, hset, _, _⟩ := isForwardSelectionStep_of_lt_card p c hlt
    rw [hset]
    exact scenarioReductionDist_insert_le hp hcNonneg (forwardSelectionSet_nonempty p c hk) j
  · have hJuniv : forwardSelectionSet p c k = Finset.univ :=
      Finset.eq_univ_of_card _
        ((card_forwardSelectionSet p c k).trans (Nat.min_eq_right (Nat.le_of_not_lt hlt)))
    have hR : ¬ (Finset.univ \ forwardSelectionSet p c k).Nonempty := by simp [hJuniv]
    have hset : forwardSelectionSet p c (k + 1) = forwardSelectionSet p c k :=
      forwardSelectionSet_succ_of_not_nonempty p c hR
    rw [hset]

/-- After `Fintype.card ι` greedy Forward Selection steps, the retained scenario set equals
`Finset.univ`. -/
@[simp]
theorem forwardSelectionSet_card_univ [LinearOrder ι] (p : ι → ℝ) (c : ι → ι → ℝ) :
    forwardSelectionSet p c (Fintype.card ι) = Finset.univ :=
  Finset.eq_univ_of_card _ (card_forwardSelectionSet_of_le p c le_rfl)

/-- After `Fintype.card ι` greedy Forward Selection steps on a nonempty index type, the
redistributed weights recover the original probability vector `p`. -/
theorem forwardSelectionWeights_card_univ [LinearOrder ι] [Nonempty ι] (p : ι → ℝ)
    (c : ι → ι → ℝ) :
    forwardSelectionWeights p c (Fintype.card ι) = p := by
  have hne : (forwardSelectionSet p c (Fintype.card ι)).Nonempty :=
    forwardSelectionSet_nonempty p c Fintype.card_pos
  rw [forwardSelectionWeights_of_nonempty p c hne]
  simp only [forwardSelectionSet_card_univ, redistributedWeights_univ]

/-- **Global optimality of Forward Selection at `m = 1` (scenario-reduction distance).** Any first
Forward Selection draw `IsForwardSelectionStep p c ∅ jStar` globally minimizes
`j ↦ scenarioReductionDist p c {j}` over all `j : ι`. -/
theorem scenarioReductionDist_singleton_le_of_isForwardSelectionStep_empty {p : ι → ℝ}
    {c : ι → ι → ℝ} {jStar : ι} (h : IsForwardSelectionStep p c ∅ jStar) (j : ι) :
    scenarioReductionDist p c {jStar} ≤ scenarioReductionDist p c {j} := by
  classical
  have hiff := (isForwardSelectionStep_iff p c ∅ jStar).1 h
  simpa using hiff.2 j (by simp)

/-- **Global optimality of Forward Selection at `m = 1` (expected ground cost).** When `c` has
zero diagonal, any first Forward Selection draw `IsForwardSelectionStep p c ∅ jStar` globally
minimizes `j ↦ ∑ i, p i * c i j` over all `j : ι`. -/
theorem sum_mul_cost_le_of_isForwardSelectionStep_empty {p : ι → ℝ} {c : ι → ι → ℝ} {jStar : ι}
    (hcDiag : ∀ j, c j j = 0) (h : IsForwardSelectionStep p c ∅ jStar) (j : ι) :
    ∑ i, p i * c i jStar ≤ ∑ i, p i * c i j := by
  rw [← scenarioReductionDist_singleton_eq_sum p c (hcDiag jStar),
    ← scenarioReductionDist_singleton_eq_sum p c (hcDiag j)]
  exact scenarioReductionDist_singleton_le_of_isForwardSelectionStep_empty h j

/-- **Global optimality of Forward Selection at `m = 1` (discrete transport distance).** For a
weight vector `p` and zero-diagonal ground cost `c`, any first Forward Selection draw `jStar`
globally minimizes `j ↦ discreteTransportDist p (Pi.single j 1) c` over all `j : ι`. -/
theorem discreteTransportDist_single_le_of_isForwardSelectionStep_empty [DecidableEq ι]
    {p : ι → ℝ} {c : ι → ι → ℝ} {jStar : ι} (hp : IsWeightVec p) (hcDiag : ∀ j, c j j = 0)
    (h : IsForwardSelectionStep p c ∅ jStar) (j : ι) :
    discreteTransportDist p (Pi.single jStar 1) c ≤
      discreteTransportDist p (Pi.single j 1) c := by
  rw [discreteTransportDist_single_eq_sum hp jStar c, discreteTransportDist_single_eq_sum hp j c]
  exact sum_mul_cost_le_of_isForwardSelectionStep_empty hcDiag h j

/-- At `m = 1` on a nonempty linearly ordered index type, `Optimization.forwardSelectionSet p c 1`
globally minimizes `scenarioReductionDist` among all singleton subsets `{j}`. -/
theorem scenarioReductionDist_forwardSelectionSet_one_le [LinearOrder ι] [Nonempty ι]
    (p : ι → ℝ) (c : ι → ι → ℝ) (j : ι) :
    scenarioReductionDist p c (forwardSelectionSet p c 1) ≤ scenarioReductionDist p c {j} := by
  obtain ⟨jStar, hset, hstep, _⟩ := isForwardSelectionStep_of_lt_card p c
    (Fintype.card_pos : 0 < Fintype.card ι)
  rw [forwardSelectionSet_zero] at hset hstep
  simpa [hset] using scenarioReductionDist_singleton_le_of_isForwardSelectionStep_empty hstep j

/-- At `m = 1` on a nonempty linearly ordered index type with zero-diagonal ground cost,
`Optimization.forwardSelectionWeights p c 1` globally minimizes discrete optimal transport cost
among all Dirac distributions `Pi.single j 1`. -/
theorem discreteTransportDist_forwardSelectionWeights_one_le [LinearOrder ι] [Nonempty ι]
    {p : ι → ℝ} {c : ι → ι → ℝ} (hp : IsWeightVec p) (hcDiag : ∀ j, c j j = 0) (j : ι) :
    discreteTransportDist p (forwardSelectionWeights p c 1) c ≤
      discreteTransportDist p (Pi.single j 1) c := by
  obtain ⟨jStar, hset, hstep, _⟩ := isForwardSelectionStep_of_lt_card p c
    (Fintype.card_pos : 0 < Fintype.card ι)
  rw [forwardSelectionSet_zero] at hset hstep
  have hsingleton : forwardSelectionSet p c 1 = {jStar} := by simpa using hset
  have hne : (forwardSelectionSet p c 1).Nonempty :=
    hsingleton ▸ Finset.singleton_nonempty jStar
  have hw : forwardSelectionWeights p c 1 = Pi.single jStar 1 := by
    rw [forwardSelectionWeights_of_nonempty p c hne]
    have hJ : ∀ (S : Finset ι) (hS : S.Nonempty), S = {jStar} →
        redistributedWeights p (nearestAssign c hS) S = Pi.single jStar 1 := by
      rintro _ hS rfl
      exact redistributedWeights_singleton hp (isNearestAssign_nearestAssign c hS)
    exact hJ _ hne hsingleton
  rw [hw]
  exact discreteTransportDist_single_le_of_isForwardSelectionStep_empty hp hcDiag hstep j

/-- **Greedy Forward Selection suboptimality witness at `m = 2`.** On `Fin 3` with weights
`p = ![2/5, 1/5, 2/5]` and support points `ξ = ![-3, 0, 3]` under squared Euclidean ground cost
`c i j = (ξ i - ξ j) ^ 2`, greedy Forward Selection uniquely selects `{1}` at step `1` (cost
`36 / 5 < 81 / 5`) and `{0, 1}` at step `2` with optimal transport cost `18 / 5`, whereas the
2-scenario subset `{0, 2}` achieves strictly smaller scenario-reduction and optimal transport cost
`9 / 5 < 18 / 5`. -/
theorem exists_fin_three_forwardSelection_two_suboptimal :
    ∃ (p ξ : Fin 3 → ℝ) (J : Finset (Fin 3)) (q : Fin 3 → ℝ),
      IsWeightVec p ∧
        IsWeightVec q ∧
        (∀ i ∉ J, q i = 0) ∧
        J.card = 2 ∧
        scenarioReductionDist p (fun i j ↦ (ξ i - ξ j) ^ 2) J <
          scenarioReductionDist p (fun i j ↦ (ξ i - ξ j) ^ 2)
            (forwardSelectionSet p (fun i j ↦ (ξ i - ξ j) ^ 2) 2) ∧
        discreteTransportDist p q (fun i j ↦ (ξ i - ξ j) ^ 2) <
          discreteTransportDist p
            (forwardSelectionWeights p (fun i j ↦ (ξ i - ξ j) ^ 2) 2)
            (fun i j ↦ (ξ i - ξ j) ^ 2) := by
  let p : Fin 3 → ℝ := ![2 / 5, 1 / 5, 2 / 5]
  let ξ : Fin 3 → ℝ := ![-3, 0, 3]
  let c : Fin 3 → Fin 3 → ℝ := fun i j ↦ (ξ i - ξ j) ^ 2
  have hp : IsWeightVec p := by
    rw [isWeightVec_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], ?_⟩
    simp [Fin.sum_univ_three, p]
    norm_num
  have hcDiag : ∀ i, c i i = 0 := fun i ↦ by simp [c]
  have hcNonneg : ∀ i j, 0 ≤ c i j := fun i j ↦ sq_nonneg _
  have hd0 : scenarioReductionDist p c {0} = 81 / 5 := by
    rw [scenarioReductionDist_singleton_eq_sum p c (hcDiag 0), Fin.sum_univ_three]
    norm_num [p, ξ, c]
  have hd1 : scenarioReductionDist p c {1} = 36 / 5 := by
    rw [scenarioReductionDist_singleton_eq_sum p c (hcDiag 1), Fin.sum_univ_three]
    norm_num [p, ξ, c]
  have hd2 : scenarioReductionDist p c {2} = 81 / 5 := by
    rw [scenarioReductionDist_singleton_eq_sum p c (hcDiag 2), Fin.sum_univ_three]
    norm_num [p, ξ, c]
  obtain ⟨j₁, hset1, hstep1, _⟩ := isForwardSelectionStep_of_lt_card p c
    (by decide : 0 < Fintype.card (Fin 3))
  rw [forwardSelectionSet_zero] at hset1 hstep1
  have hj₁ : j₁ = 1 := by
    have hle1 := scenarioReductionDist_singleton_le_of_isForwardSelectionStep_empty hstep1 1
    fin_cases j₁
    · simp only [Fin.zero_eta] at hle1
      linarith [hd0, hd1]
    · rfl
    · simp only [Fin.reduceFinMk] at hle1
      linarith [hd2, hd1]
  have hFS1 : forwardSelectionSet p c 1 = {1} := by simpa [hj₁] using hset1
  have hd01 : scenarioReductionDist p c {0, 1} = 18 / 5 := by
    have hdiff : (Finset.univ \ ({0, 1} : Finset (Fin 3))) = {2} := by decide
    have hne01 : ({0, 1} : Finset (Fin 3)).Nonempty := by decide
    rw [scenarioReductionDist_of_nonempty p c hne01, hdiff, Finset.sum_singleton,
      Finset.inf'_insert (Finset.singleton_nonempty 1), Finset.inf'_singleton]
    norm_num [p, ξ, c]
  have hd21 : scenarioReductionDist p c {2, 1} = 18 / 5 := by
    have hdiff : (Finset.univ \ ({2, 1} : Finset (Fin 3))) = {0} := by decide
    have hne21 : ({2, 1} : Finset (Fin 3)).Nonempty := by decide
    rw [scenarioReductionDist_of_nonempty p c hne21, hdiff, Finset.sum_singleton,
      Finset.inf'_insert (Finset.singleton_nonempty 1), Finset.inf'_singleton]
    norm_num [p, ξ, c]
  obtain ⟨j₂, hset2, hstep2, _⟩ := isForwardSelectionStep_of_lt_card p c
    (by decide : 1 < Fintype.card (Fin 3))
  rw [hFS1] at hset2 hstep2
  have hj₂_mem : j₂ ∈ Finset.univ \ ({1} : Finset (Fin 3)) :=
    ((isForwardSelectionStep_iff p c {1} j₂).1 hstep2).1
  have hFS2_cost : scenarioReductionDist p c (forwardSelectionSet p c 2) = 18 / 5 := by
    rw [hset2]
    fin_cases j₂
    · exact hd01
    · simp at hj₂_mem
    · exact hd21
  let J : Finset (Fin 3) := {0, 2}
  have hJne : J.Nonempty := by decide
  have hd02 : scenarioReductionDist p c J = 9 / 5 := by
    have hdiff : (Finset.univ \ J) = {1} := by decide
    rw [scenarioReductionDist_of_nonempty p c hJne, hdiff, Finset.sum_singleton]
    change p 1 * ({0, 2} : Finset (Fin 3)).inf' hJne (fun j ↦ c 1 j) = 9 / 5
    rw [Finset.inf'_insert (Finset.singleton_nonempty 2), Finset.inf'_singleton]
    norm_num [p, ξ, c]
  let q : Fin 3 → ℝ := redistributedWeights p (nearestAssign c hJne) J
  have hq : IsWeightVec q :=
    isWeightVec_redistributedWeights hp (isNearestAssign_nearestAssign c hJne)
  have hqSupp : ∀ i ∉ J, q i = 0 := fun i hi ↦
    redistributedWeights_of_notMem p (nearestAssign c hJne) hi
  have hq_dist : discreteTransportDist p q c = 9 / 5 := by
    rw [discreteTransportDist_redistributedWeights_eq hp hJne (isNearestAssign_nearestAssign c hJne)
      (fun j _ ↦ hcDiag j) (fun j₁ _ j₂ _ ↦ hcNonneg j₁ j₂), hd02]
  have hneFS2 : (forwardSelectionSet p c 2).Nonempty :=
    forwardSelectionSet_nonempty p c (by decide : 0 < 2)
  have hFS2_dist : discreteTransportDist p (forwardSelectionWeights p c 2) c = 18 / 5 := by
    rw [forwardSelectionWeights_of_nonempty p c hneFS2,
      discreteTransportDist_redistributedWeights_eq hp hneFS2
        (isNearestAssign_nearestAssign c hneFS2) (fun j _ ↦ hcDiag j)
        (fun j₁ _ j₂ _ ↦ hcNonneg j₁ j₂),
      hFS2_cost]
  refine ⟨p, ξ, J, q, hp, hq, hqSupp, by decide, ?_, ?_⟩
  · change scenarioReductionDist p c J < scenarioReductionDist p c (forwardSelectionSet p c 2)
    linarith [hd02, hFS2_cost]
  · change discreteTransportDist p q c < discreteTransportDist p (forwardSelectionWeights p c 2) c
    linarith [hq_dist, hFS2_dist]

end ForwardSelection

end Optimization
