module

public import PaperLib.Statistics.Causal.CausalSpace
public import PaperLib.Statistics.Causal.BackdoorAdjustment
public import PaperLib.Statistics.ExponentialFamily.SingleParameter

import PaperLib.Combinatorics.Digraph.Acyclic
import PaperLib.Combinatorics.Digraph.Basic
import PaperLib.Probability.GraphicalModel.BayesianNetwork
import PaperLib.Probability.GraphicalModel.Graphoid
import PaperLib.Probability.ProbabilityMassFunction.Basic
import PaperLib.Statistics.Causal.DSeparation
import PaperLib.Statistics.ExponentialFamily.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Canonical Causal-Space Realizations of Acyclic Bayesian Networks and Back-Door Bridges

Bridges under standard Lean axioms across:
1. Measure-theoretic causal spaces (`ProbabilityTheory.CausalSpace`, `intervene`, `ofObs`);
2. Finite discrete Bayesian networks and Pearl's back-door criterion (`bayesianJointDist`,
   `interventionalJointDist`, `backdoor_adjustment`);
3. Single-parameter exponential families (`spefLogPartition`, `spefNaturalDomain`, `spefMean`).

## Main declarations

- `PaperLib.Statistics.ExpFamCausalSiloInterop.interveneSetCPT`, `interveneSetJointDist`,
  `dagCausalSpace`, `dagCausalSpace_obs`, `dagCausalSpace_kernel`, `dagCausalSpace_obs_cylinder`,
  `dagCausalSpace_kernel_cylinder`, `dagCausalSpace_bot_eq_ofObs`.
- `PaperLib.Statistics.ExpFamCausalSiloInterop.dagCPT_toCausalSpace_interveneMatch`,
  `dagCausalSpace_intervene_dirac_eq`, `nonDescendant_dagCausalSpace_interveneObs_eq`.
- `PaperLib.Statistics.ExpFamCausalSiloInterop.backdoorConfig_identifies_interveneObs`,
  `backdoorConfig_identifies_interveneObs_eq_cylinderMarginal`.
- `PaperLib.Statistics.ExpFamCausalSiloInterop.intervene_empty`, `intervene_intervene_self`,
  `intervene_comm_of_disjoint`, `intervene_idempotent_commute_disjoint_simp`.
- `PaperLib.Statistics.ExpFamCausalSiloInterop.bernoulliBaseMeasure`, `bernoulliExpProb`,
  `spefNaturalDomain_bernoulli`, `spefLogPartition_bernoulli`, `spefMean_bernoulli`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace PaperLib.Statistics.ExpFamCausalSiloInterop

/-! ### 1. Multi-Vertex Surgical CPTs and Canonical DAG-Realized `CausalSpace` -/

section MultiVertexSurgery

variable {V : Type*} {α : V → Type*}

/-- Multi-vertex surgical CPT family on `D.deleteInEdges S`, replacing every `v ∈ S` with the
point mass at `ω v` and retaining `K v` for `v ∉ S`. -/
noncomputable def interveneSetCPT (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (S : Set V) (ω : ∀ v, α v) (v : V)
    (u : ∀ w : (D.deleteInEdges S).inNeighborSet v, α w.1) (a : α v) : ℝ := by
  classical
  exact if hv : v ∈ S then (if a = ω v then 1 else 0)
  else K v (fun w ↦ u ⟨w.1, Digraph.mem_inNeighborSet_iff.mpr
    ⟨hv, (Digraph.mem_inNeighborSet_iff (D := D)).mp w.2⟩⟩) a

/-- Definitional unfolding of `interveneSetCPT`. -/
lemma interveneSetCPT_def (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ) (S : Set V) (ω : ∀ v, α v) :
    interveneSetCPT D K S ω = fun v u a ↦ by
      classical
      exact if hv : v ∈ S then (if a = ω v then 1 else 0)
      else K v (fun w ↦ u ⟨w.1, Digraph.mem_inNeighborSet_iff.mpr
        ⟨hv, (Digraph.mem_inNeighborSet_iff (D := D)).mp w.2⟩⟩) a := by
  rfl

/-- At `v ∈ S`, `interveneSetCPT` evaluates to the Dirac indicator at `ω v`. -/
@[simp, grind =]
theorem interveneSetCPT_mem (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    {S : Set V} {ω : ∀ v, α v} {v : V} (hv : v ∈ S)
    (u : ∀ w : (D.deleteInEdges S).inNeighborSet v, α w.1) [DecidableEq (α v)] (a : α v) :
    interveneSetCPT D K S ω v u a = if a = ω v then 1 else 0 := by
  classical
  simp only [interveneSetCPT, dite_eq_left hv]
  split_ifs <;> rfl

/-- At `v ∈ S`, `interveneSetCPT` assigns mass `1` to `ω v`. -/
theorem interveneSetCPT_mem_self (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    {S : Set V} {ω : ∀ v, α v} {v : V} (hv : v ∈ S)
    (u : ∀ w : (D.deleteInEdges S).inNeighborSet v, α w.1) :
    interveneSetCPT D K S ω v u (ω v) = 1 := by
  classical simp [interveneSetCPT, hv]

/-- At `v ∈ S`, `interveneSetCPT` assigns mass `0` to `a ≠ ω v`. -/
theorem interveneSetCPT_mem_of_ne (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    {S : Set V} {ω : ∀ v, α v} {v : V} (hv : v ∈ S)
    (u : ∀ w : (D.deleteInEdges S).inNeighborSet v, α w.1) {a : α v} (ha : a ≠ ω v) :
    interveneSetCPT D K S ω v u a = 0 := by
  classical simp [interveneSetCPT, hv, ha]

/-- At `v ∉ S`, `interveneSetCPT` agrees with `K v`. -/
@[simp, grind =]
theorem interveneSetCPT_notMem (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    {S : Set V} (ω : ∀ v, α v) {v : V} (hv : v ∉ S)
    (u : ∀ w : (D.deleteInEdges S).inNeighborSet v, α w.1) (a : α v) :
    interveneSetCPT D K S ω v u a = K v (fun w ↦ u ⟨w.1, Digraph.mem_inNeighborSet_iff.mpr
      ⟨hv, Digraph.mem_inNeighborSet_iff.mp w.2⟩⟩) a := by
  classical simp [interveneSetCPT, hv]

/-- Multi-vertex surgery preserves the CPT-family validity invariant on `D.deleteInEdges S`. -/
theorem isCondProbTableFamily_interveneSetCPT [∀ v, Fintype (α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (S : Set V) (ω : ∀ v, α v) :
    IsCondProbTableFamily (D.deleteInEdges S) (interveneSetCPT D K S ω) := by
  classical
  intro v u
  by_cases hv : v ∈ S
  · rw [isProbDist_iff]
    refine ⟨fun a ↦ by by_cases ha : a = ω v <;> simp [hv, ha], ?_⟩
    rw [Finset.sum_eq_single (ω v)]
    · exact interveneSetCPT_mem_self D K hv u
    · intro a _ ha; exact interveneSetCPT_mem_of_ne D K hv u ha
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simpa [interveneSetCPT_notMem D K ω hv] using hK v _

/-- On a singleton `{x₀}`, `interveneSetCPT` reduces to `ProbabilityTheory.interveneCPT`. -/
theorem interveneSetCPT_singleton_eq_interveneCPT (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ) (x₀ : V) (ω : ∀ v, α v) :
    interveneSetCPT D K {x₀} ω = interveneCPT D K x₀ (ω x₀) := by
  funext v u a; classical
  by_cases hv : v = x₀
  · subst hv; by_cases ha : a = ω v <;> simp [ha]
  · have hv' : v ∉ ({x₀} : Set V) := by simpa using hv
    rw [interveneSetCPT_notMem D K ω hv', interveneCPT_of_ne D K hv]

/-- Joint distribution induced by multi-vertex surgical intervention on `S` clamping to `ω`. -/
noncomputable def interveneSetJointDist [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (S : Set V) (ω : ∀ v, α v) (x : ∀ v, α v) : ℝ :=
  bayesianJointDist (D.deleteInEdges S) (interveneSetCPT D K S ω) x

/-- Definitional unfolding of `interveneSetJointDist`. -/
lemma interveneSetJointDist_def [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ) (S : Set V) (ω : ∀ v, α v) :
    interveneSetJointDist D K S ω =
      bayesianJointDist (D.deleteInEdges S) (interveneSetCPT D K S ω) := by rfl

/-- Pointwise evaluation of `interveneSetJointDist`. -/
@[simp, grind =]
lemma interveneSetJointDist_apply [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (S : Set V) (ω : ∀ v, α v) (x : ∀ v, α v) :
    interveneSetJointDist D K S ω x =
      bayesianJointDist (D.deleteInEdges S) (interveneSetCPT D K S ω) x := by rfl

/-- On an acyclic digraph over finite nonempty spaces, `interveneSetJointDist` is a probability
distribution. -/
theorem isProbDist_interveneSetJointDist [Fintype V] [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)] {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (S : Set V) (ω : ∀ v, α v) :
    IsProbDist (interveneSetJointDist D K S ω) :=
  isProbDist_bayesianJointDist (hD.deleteInEdges S) (isCondProbTableFamily_interveneSetCPT hK S ω)

/-- Any configuration differing from `ω` at some `v ∈ S` has probability `0` under
`interveneSetJointDist D K S ω`. -/
theorem interveneSetJointDist_eq_zero_of_ne [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    {S : Set V} {ω y : ∀ v, α v} {v : V} (hv : v ∈ S) (hne : y v ≠ ω v) :
    interveneSetJointDist D K S ω y = 0 := by
  rw [interveneSetJointDist_apply, bayesianJointDist_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ v) (interveneSetCPT_mem_of_ne D K hv _ hne)

/-- `interveneSetJointDist D K S ω` depends only on coordinates of `ω` in `S`. -/
theorem interveneSetJointDist_congr_on [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    {S : Set V} {ω₁ ω₂ : ∀ v, α v} (hω : ∀ v ∈ S, ω₁ v = ω₂ v) :
    interveneSetJointDist D K S ω₁ = interveneSetJointDist D K S ω₂ := by
  funext y; rw [interveneSetJointDist_apply, interveneSetJointDist_apply,
    bayesianJointDist_apply, bayesianJointDist_apply]
  refine Finset.prod_congr rfl fun v _ ↦ ?_; classical
  by_cases hv : v ∈ S <;> simp [hv, hω]

/-- Intervening on `∅` recovers `bayesianJointDist D K`. -/
@[simp]
theorem interveneSetJointDist_empty [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ) (ω : ∀ v, α v) :
    interveneSetJointDist D K ∅ ω = bayesianJointDist D K := by
  funext y; rw [interveneSetJointDist_apply, bayesianJointDist_apply, bayesianJointDist_apply]
  exact Finset.prod_congr rfl fun v _ ↦ interveneSetCPT_notMem D K ω (Set.notMem_empty v) _ _

/-- On a singleton `{x₀}`, `interveneSetJointDist` equals `interventionalJointDist`. -/
@[simp]
theorem interveneSetJointDist_singleton [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ) (x₀ : V) (ω : ∀ v, α v) :
    interveneSetJointDist D K {x₀} ω = interventionalJointDist D K x₀ (ω x₀) := by
  funext y; rw [interveneSetJointDist_apply, interventionalJointDist_apply,
    bayesianJointDist_apply, bayesianJointDist_apply]
  exact Finset.prod_congr rfl fun v _ ↦
    congrFun (congrFun (congrFun (interveneSetCPT_singleton_eq_interveneCPT D K x₀ ω) v) _) _

end MultiVertexSurgery

section DAGCausalSpace

private lemma measurableSet_cylinder_eq {V : Type*} [Finite V] {α : V → Type*}
    [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    (S : Set V) (x : ∀ v, α v) : MeasurableSet {y : ∀ v, α v | ∀ v ∈ S, y v = x v} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have heq : {y : ∀ v, α v | ∀ v ∈ S, y v = x v} =
      ⋂ v ∈ S.toFinset, (fun y : ∀ v, α v ↦ y v) ⁻¹' {x v} := by ext y; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun v _ ↦ (measurable_pi_apply v) MeasurableSet.of_discrete

private lemma toPMF_toMeasure_cylinder_eq {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    [instF : Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (S : Set V) (x : ∀ v, α v) :
    hp.toPMF.toMeasure {y : ∀ v, α v | ∀ v ∈ S, y v = x v} =
      ENNReal.ofReal (cylinderMarginal p S x) := by
  classical
  rw [PMF.toMeasure_apply hp.toPMF (measurableSet_cylinder_eq S x), tsum_fintype,
    cylinderMarginal_eq_sum,
    ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by split_ifs; exacts [hp.nonneg y, le_rfl])]
  have hsum :
      (@Finset.sum (∀ v, α v) ℝ≥0∞ _ (@Finset.univ _ instF) fun y ↦
        {y : ∀ v, α v | ∀ v ∈ S, y v = x v}.indicator (⇑hp.toPMF) y) =
      @Finset.sum (∀ v, α v) ℝ≥0∞ _ (@Finset.univ _ Pi.instFintype) fun y ↦
        {y : ∀ v, α v | ∀ v ∈ S, y v = x v}.indicator (⇑hp.toPMF) y :=
    congrArg (fun i : Fintype (∀ v, α v) ↦ @Finset.sum _ ℝ≥0∞ _ (@Finset.univ _ i) _)
      (Subsingleton.elim instF Pi.instFintype)
  rw [hsum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ S, y v = x v
  · rw [Set.indicator_of_mem (hy : y ∈ _), hp.toPMF_apply, ite_eq_left hy]
  · rw [Set.indicator_of_notMem (hy : y ∉ _), ite_eq_right hy, ENNReal.ofReal_zero]

private lemma toPMF_toMeasure_real_cylinder_eq {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (S : Set V) (x : ∀ v, α v) :
    hp.toPMF.toMeasure.real {y : ∀ v, α v | ∀ v ∈ S, y v = x v} = cylinderMarginal p S x := by
  rw [Measure.real, toPMF_toMeasure_cylinder_eq hp S x,
    ENNReal.toReal_ofReal (cylinderMarginal_nonneg hp.nonneg S x)]

private lemma toPMF_eq_of_eq {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (h : p = q) : hp.toPMF = hq.toPMF := by
  ext x; simp [IsProbDist.toPMF_apply, h]

private lemma measurableSet_of_finite_pi_restrict {V : Type*} [Finite V] {α : V → Type*}
    [∀ v, Finite (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    (S : Set V) (A : Set (∀ s : S, α s.1)) : MeasurableSet A := by
  have _ : Finite S := Subtype.finite
  have _ : MeasurableSingletonClass (∀ s : S, α s.1) := ⟨fun x ↦ by
    have heq : ({x} : Set (∀ s : S, α s.1)) =
        ⋂ s : S, (fun y : ∀ s : S, α s.1 ↦ y s) ⁻¹' {x s} := by ext y; simp [funext_iff]
    rw [heq]; exact MeasurableSet.iInter fun s ↦ (measurable_pi_apply s) MeasurableSet.of_discrete⟩
  exact (Set.toFinite A).measurableSet

private lemma measurable_patchConfig_second_local {T : Type*} {E : T → Type*}
    [∀ t, MeasurableSpace (E t)] (S U : Set T) (ω : ∀ t, E t) :
    @Measurable (∀ t, E t) (∀ t, E t) (cylinderEvents U) (cylinderEvents (S ∪ U))
      (patchConfig S ω) := by
  rw [measurable_cylinderEvents_iff]; intro t ht; classical
  by_cases htS : t ∈ S
  · rw [show (fun ω' : ∀ t, E t ↦ patchConfig S ω ω' t) = fun _ ↦ ω t from
      funext fun ω' ↦ patchConfig_of_mem ω ω' htS]
    exact @measurable_const _ _ _ (cylinderEvents U) (ω t)
  · rw [show (fun ω' : ∀ t, E t ↦ patchConfig S ω ω' t) = fun ω' ↦ ω' t from
      funext fun ω' ↦ patchConfig_of_notMem ω ω' htS]
    exact measurable_cylinderEvent_apply (ht.resolve_left htS)

private lemma measurable_patchConfig_right_local {T : Type*} {E : T → Type*}
    [∀ t, MeasurableSpace (E t)] (S : Set T) (ω : ∀ t, E t) : Measurable (patchConfig S ω) := by
  have h := measurable_patchConfig_second_local (E := E) S Set.univ ω
  rwa [Set.union_univ, cylinderEvents_univ] at h

variable {V : Type*} [Fintype V] {α : V → Type*}
  [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
  [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]

/-- Canonical `ProbabilityTheory.CausalSpace` realized by an acyclic finite Bayesian network
`(D, K)`: `.obs` is `(isProbDist_bayesianJointDist hD hK).toPMF.toMeasure` and `.kernel S ω` is
`(isProbDist_interveneSetJointDist hD hK S ω).toPMF.toMeasure`. -/
noncomputable def dagCausalSpace {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) : ProbabilityTheory.CausalSpace α := by
  classical
  let _ : Fintype (∀ v, α v) := Pi.instFintype
  let obsMeas : Measure (∀ v, α v) := (isProbDist_bayesianJointDist hD hK).toPMF.toMeasure
  let kerFun : Set V → (∀ v, α v) → Measure (∀ v, α v) := fun S ω ↦
    (isProbDist_interveneSetJointDist hD hK S ω).toPMF.toMeasure
  have hker_meas : ∀ S : Set V,
      @Measurable (∀ v, α v) (Measure (∀ v, α v)) (cylinderEvents S) _ (kerFun S) := by
    intro S
    let ext : (∀ s : S, α s.1) → ∀ v, α v := fun z v ↦
      if hv : v ∈ S then z ⟨v, hv⟩ else Classical.arbitrary (α v)
    have hfac : kerFun S = (fun z ↦ kerFun S (ext z)) ∘ S.domRestrict := by
      ext1 ω; refine congrArg PMF.toMeasure (toPMF_eq_of_eq _ _ ?_)
      exact interveneSetJointDist_congr_on D K fun v hv ↦ by simp [ext, Set.domRestrict, hv]
    rw [hfac]
    have hcomp : @Measurable (∀ s : S, α s.1) (Measure (∀ v, α v)) MeasurableSpace.pi _
        (fun z ↦ kerFun S (ext z)) := fun _ _ ↦ measurableSet_of_finite_pi_restrict S _
    exact @Measurable.comp _ _ _ (cylinderEvents S) MeasurableSpace.pi _ _ _
      hcomp (measurable_restrict_cylinderEvents S)
  refine
    { obs := obsMeas
      isProbabilityMeasure_obs := PMF.toMeasure.isProbabilityMeasure _
      kernel := fun S ↦
        @Kernel.mk (∀ v, α v) (∀ v, α v) (cylinderEvents S) MeasurableSpace.pi
          (kerFun S) (hker_meas S)
      isMarkovKernel_kernel := fun S ↦ ⟨fun ω ↦ PMF.toMeasure.isProbabilityMeasure _⟩
      kernel_empty := fun ω ↦
        congrArg PMF.toMeasure (toPMF_eq_of_eq _ _ (interveneSetJointDist_empty D K ω))
      kernel_inter_eq_indicator_mul := fun S ω {A B} hA hB ↦ by
        have hAB : MeasurableSet (A ∩ B) := (cylinderEvents_le_pi A hA).inter hB
        let p := (isProbDist_interveneSetJointDist hD hK S ω).toPMF
        change p.toMeasure (A ∩ B) = A.indicator 1 ω * p.toMeasure B
        rw [PMF.toMeasure_apply p hAB, PMF.toMeasure_apply p hB, tsum_fintype, tsum_fintype]
        have hsupp : ∀ y : ∀ v, α v, p y ≠ 0 → (y ∈ A ↔ ω ∈ A) := fun y hy ↦
          mem_of_measurableSet_cylinderEvents hA fun v hv ↦ by
            by_contra hne; apply hy
            rw [IsProbDist.toPMF_apply, interveneSetJointDist_eq_zero_of_ne D K hv hne,
              ENNReal.ofReal_zero]
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hyB : y ∈ B
          · by_cases hyA : y ∈ A
            · simp [hyA, hyB]
            · have hp0 : p y = 0 := by by_contra hne; exact hyA ((hsupp y hne).mpr hω)
              simp [hyA, hyB, hp0]
          · simp [hyB]
        · rw [Set.indicator_of_notMem hω, zero_mul]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hyAB : y ∈ A ∩ B
          · have hp0 : p y = 0 := by by_contra hne; exact hω ((hsupp y hne).mp hyAB.1)
            simp [hyAB, hp0]
          · simp [hyAB] }

/-- Observational measure of `dagCausalSpace hD hK`. -/
theorem dagCausalSpace_obs [instF : Fintype (∀ v, α v)] {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ} (hK : IsCondProbTableFamily D K) :
    (dagCausalSpace hD hK).obs = (isProbDist_bayesianJointDist hD hK).toPMF.toMeasure := by
  classical
  dsimp only [dagCausalSpace]
  refine congrArg PMF.toMeasure (PMF.ext fun x ↦ ?_)
  rw [@IsProbDist.toPMF_apply _ Pi.instFintype, @IsProbDist.toPMF_apply _ instF]

/-- Causal kernel evaluation `(dagCausalSpace hD hK).kernel S ω`. -/
theorem dagCausalSpace_kernel [instF : Fintype (∀ v, α v)] {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (S : Set V) (ω : ∀ v, α v) :
    (dagCausalSpace hD hK).kernel S ω =
      (isProbDist_interveneSetJointDist hD hK S ω).toPMF.toMeasure := by
  classical
  dsimp only [dagCausalSpace]
  refine congrArg PMF.toMeasure (PMF.ext fun x ↦ ?_)
  rw [@IsProbDist.toPMF_apply _ Pi.instFintype, @IsProbDist.toPMF_apply _ instF]

private theorem dagCausalSpace_obs_cylinder_ennreal {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (S : Set V) (x : ∀ v, α v) :
    (dagCausalSpace hD hK).obs {y | ∀ v ∈ S, y v = x v} =
      ENNReal.ofReal (cylinderMarginal (bayesianJointDist D K) S x) := by
  classical
  let _ : Fintype (∀ v, α v) := Pi.instFintype
  rw [dagCausalSpace_obs hD hK]
  exact toPMF_toMeasure_cylinder_eq (isProbDist_bayesianJointDist hD hK) S x

/-- Real-valued cylinder probability under `(dagCausalSpace hD hK).obs`. -/
theorem dagCausalSpace_obs_cylinder {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (S : Set V) (x : ∀ v, α v) :
    (dagCausalSpace hD hK).obs.real {y | ∀ v ∈ S, y v = x v} =
      cylinderMarginal (bayesianJointDist D K) S x := by
  classical
  let _ : Fintype (∀ v, α v) := Pi.instFintype
  rw [dagCausalSpace_obs hD hK]
  exact toPMF_toMeasure_real_cylinder_eq (isProbDist_bayesianJointDist hD hK) S x

/-- Real-valued cylinder probability under `(dagCausalSpace hD hK).kernel U ω`. -/
theorem dagCausalSpace_kernel_cylinder {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (U : Set V) (ω : ∀ v, α v) (S : Set V) (x : ∀ v, α v) :
    ((dagCausalSpace hD hK).kernel U ω).real {y | ∀ v ∈ S, y v = x v} =
      cylinderMarginal (interveneSetJointDist D K U ω) S x := by
  classical
  let _ : Fintype (∀ v, α v) := Pi.instFintype
  rw [dagCausalSpace_kernel hD hK U ω]
  exact toPMF_toMeasure_real_cylinder_eq (isProbDist_interveneSetJointDist hD hK U ω) S x

/-- When `D = ⊥`, `dagCausalSpace` coincides with `CausalSpace.ofObs`. -/
theorem dagCausalSpace_bot_eq_ofObs
    {K : ∀ v : V, (∀ w : (⊥ : Digraph V).inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily (⊥ : Digraph V) K) :
    dagCausalSpace (Digraph.isAcyclic_bot : (⊥ : Digraph V).IsAcyclic) hK =
      CausalSpace.ofObs
        (dagCausalSpace (Digraph.isAcyclic_bot : (⊥ : Digraph V).IsAcyclic) hK).obs := by
  classical
  let _ : Fintype (∀ v, α v) := Pi.instFintype
  let _ : IsProbabilityMeasure
      (dagCausalSpace (Digraph.isAcyclic_bot : (⊥ : Digraph V).IsAcyclic) hK).obs :=
    (dagCausalSpace Digraph.isAcyclic_bot hK).isProbabilityMeasure_obs
  refine CausalSpace.ext rfl (funext fun S ↦ Kernel.ext fun ω ↦ Measure.ext_of_singleton fun y ↦ ?_)
  rw [dagCausalSpace_kernel Digraph.isAcyclic_bot hK S ω, CausalSpace.ofObs_kernel_apply,
    Measure.map_apply (measurable_patchConfig_right_local S ω) (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), IsProbDist.toPMF_apply]
  by_cases hy : ∀ v ∈ S, y v = ω v
  · have hpre : patchConfig S ω ⁻¹' {y} = {z | ∀ v ∈ Sᶜ, z v = y v} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      refine ⟨fun hzy v hv ↦ by rw [← hzy, patchConfig_of_notMem ω z hv],
        fun hz ↦ funext fun v ↦ ?_⟩
      by_cases hv : v ∈ S
      · rw [patchConfig_of_mem ω z hv, hy v hv]
      · rw [patchConfig_of_notMem ω z hv, hz v hv]
    rw [hpre, dagCausalSpace_obs_cylinder_ennreal Digraph.isAcyclic_bot hK Sᶜ y]
    congr 1
    have hanc : (⊥ : Digraph V).IsAncestral Sᶜ := fun _ _ hadj _ ↦ False.elim hadj
    rw [cylinderMarginal_bayesianJointDist_of_isAncestral Digraph.isAcyclic_bot hK hanc y,
      interveneSetJointDist_apply, bayesianJointDist_apply,
      ← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
    have hprod_S : (∏ v : {v : V // v ∈ S},
        interveneSetCPT (⊥ : Digraph V) K S ω v.1 (fun w ↦ y w.1) (y v.1)) = 1 :=
      Finset.prod_eq_one fun v _ ↦ by
        rw [hy v.1 v.2]; exact interveneSetCPT_mem_self (⊥ : Digraph V) K v.2 _
    rw [hprod_S, one_mul]
    exact Finset.prod_congr rfl fun v _ ↦ interveneSetCPT_notMem (⊥ : Digraph V) K ω v.2 _ (y v.1)
  · push Not at hy; obtain ⟨v, hvS, hne⟩ := hy
    have hpre : patchConfig S ω ⁻¹' {y} = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hzy; have h := congrFun hzy v; rw [patchConfig_of_mem ω z hvS] at h; exact hne h.symm
    rw [hpre, measure_empty, interveneSetJointDist_eq_zero_of_ne (⊥ : Digraph V) K hvS hne,
      ENNReal.ofReal_zero]

end DAGCausalSpace

/-! ### 2. Intervention Matching Between `dagCausalSpace` and `interventionalJointDist` -/

section InterventionMatching

variable {V : Type*} [Fintype V] {α : V → Type*}
  [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
  [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]

/-- Hard point-mass intervention `{x₀}` on `dagCausalSpace hD hK` equals the PMF measure induced
by `ProbabilityTheory.interventionalJointDist D K x₀ a₀`. -/
theorem dagCPT_toCausalSpace_interveneMatch [Fintype (∀ v, α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ} (hK : IsCondProbTableFamily D K)
    (x₀ : V) (a₀ : α x₀) (ω : ∀ v, α v) (hω : ω x₀ = a₀) :
    (dagCausalSpace hD hK).interveneObs {x₀} (@Measure.dirac _ (cylinderEvents {x₀}) ω) =
      (isProbDist_interventionalJointDist hD hK x₀ a₀).toPMF.toMeasure := by
  rw [CausalSpace.interveneObs_dirac, dagCausalSpace_kernel hD hK {x₀} ω]
  exact congrArg PMF.toMeasure (toPMF_eq_of_eq _ _ (by rw [interveneSetJointDist_singleton, hω]))

/-- Cylinder event probability under `(dagCausalSpace hD hK).interveneObs {x₀} (dirac ω)`
matches `cylinderMarginal (interventionalJointDist D K x₀ a₀) S x`. -/
theorem dagCausalSpace_interveneObs_cylinder {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ} (hK : IsCondProbTableFamily D K)
    (x₀ : V) (a₀ : α x₀) (ω : ∀ v, α v) (hω : ω x₀ = a₀) (S : Set V) (x : ∀ v, α v) :
    ((dagCausalSpace hD hK).interveneObs {x₀}
        (@Measure.dirac _ (cylinderEvents {x₀}) ω)).real {y | ∀ v ∈ S, y v = x v} =
      cylinderMarginal (interventionalJointDist D K x₀ a₀) S x := by
  classical
  let _ : Fintype (∀ v, α v) := Pi.instFintype
  rw [dagCPT_toCausalSpace_interveneMatch hD hK x₀ a₀ ω hω]
  exact toPMF_toMeasure_real_cylinder_eq (isProbDist_interventionalJointDist hD hK x₀ a₀) S x

/-- Full `CausalSpace` equality for hard Dirac intervention at `{x₀}`. -/
theorem dagCausalSpace_intervene_dirac_eq {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ} (hK : IsCondProbTableFamily D K)
    (x₀ : V) (a₀ : α x₀) (ω : ∀ v, α v) (hω : ω x₀ = a₀) :
    (dagCausalSpace hD hK).intervene {x₀} (@Measure.dirac _ (cylinderEvents {x₀}) ω) =
      dagCausalSpace (hD.deleteInEdges {x₀}) (isCondProbTableFamily_interveneCPT hK x₀ a₀) := by
  classical
  let _ : Fintype (∀ v, α v) := Pi.instFintype
  have _ : @IsProbabilityMeasure _ (cylinderEvents (X := α) {x₀})
      (@Measure.dirac _ (cylinderEvents {x₀}) ω) :=
    @Measure.dirac.isProbabilityMeasure _ (cylinderEvents {x₀}) ω
  refine CausalSpace.ext ?_ (funext fun S ↦ Kernel.ext fun ω' ↦ ?_)
  · rw [CausalSpace.intervene_obs, dagCPT_toCausalSpace_interveneMatch hD hK x₀ a₀ ω hω,
      dagCausalSpace_obs (hD.deleteInEdges {x₀}) (isCondProbTableFamily_interveneCPT hK x₀ a₀)]
    exact congrArg PMF.toMeasure (toPMF_eq_of_eq _ _ (interventionalJointDist_def D K x₀ a₀))
  · rw [CausalSpace.intervene_kernel, dagCausalSpace_kernel (hD.deleteInEdges {x₀})
      (isCondProbTableFamily_interveneCPT hK x₀ a₀) S ω']
    have hker_eval :
        (dagCausalSpace hD hK).interveneKernel {x₀} (@Measure.dirac _ (cylinderEvents {x₀}) ω)
          S ω' = (dagCausalSpace hD hK).kernel (S ∪ {x₀}) (patchConfig S ω' ω) := by
      ext A hA; rw [CausalSpace.interveneKernel_apply _ _ _ S ω' hA]
      exact @lintegral_dirac' _ (cylinderEvents {x₀}) ω _
        (((dagCausalSpace hD hK).kernel (S ∪ {x₀})).measurable_coe hA |>.comp
          (measurable_patchConfig_second_local S {x₀} ω'))
    rw [hker_eval, dagCausalSpace_kernel hD hK (S ∪ {x₀}) (patchConfig S ω' ω)]
    refine congrArg PMF.toMeasure (toPMF_eq_of_eq _ _ (funext fun y ↦ ?_))
    rw [interveneSetJointDist_apply, interveneSetJointDist_apply,
      bayesianJointDist_apply, bayesianJointDist_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hvS : v ∈ S
    · have hvU : v ∈ S ∪ {x₀} := Or.inl hvS
      have hpat : patchConfig S ω' ω v = ω' v := patchConfig_of_mem ω' ω hvS
      by_cases hyv : y v = ω' v
      · rw [hyv, interveneSetCPT_mem_self (D.deleteInEdges {x₀}) _ hvS _, ← hpat]
        exact interveneSetCPT_mem_self D K hvU _
      · rw [interveneSetCPT_mem_of_ne (D.deleteInEdges {x₀}) _ hvS _ hyv]
        exact interveneSetCPT_mem_of_ne D K hvU _ (by rwa [hpat])
    · by_cases hvx : v = x₀
      · subst hvx
        have hvU : v ∈ S ∪ {v} := Or.inr rfl
        have hpat : patchConfig S ω' ω v = a₀ := (patchConfig_of_notMem ω' ω hvS).trans hω
        rw [interveneSetCPT_notMem (D.deleteInEdges {v}) _ ω' hvS]
        by_cases hya : y v = a₀
        · rw [hya, interveneCPT_self_apply, ← hpat]; exact interveneSetCPT_mem_self D K hvU _
        · rw [interveneCPT_self_of_ne D K v hya,
            interveneSetCPT_mem_of_ne D K hvU _ (by rwa [hpat])]
      · have hvU : v ∉ S ∪ {x₀} := fun h ↦ h.elim hvS hvx
        rw [interveneSetCPT_notMem D K _ hvU,
          interveneSetCPT_notMem (D.deleteInEdges {x₀}) _ ω' hvS, interveneCPT_of_ne D K hvx a₀]

/-- Non-descendants of `x₀` retain identical marginal distributions under intervention at `x₀`. -/
theorem nonDescendant_dagCausalSpace_interveneObs_eq {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ} (hK : IsCondProbTableFamily D K)
    {x₀ y₀ : V} (hy₀ : y₀ ∉ D.descendantSet {x₀}) (b₀ : α y₀) (ω : ∀ v, α v) :
    ((dagCausalSpace hD hK).interveneObs {x₀}
        (@Measure.dirac _ (cylinderEvents {x₀}) ω)).real {y | y y₀ = b₀} =
      (dagCausalSpace hD hK).obs.real {y | y y₀ = b₀} := by
  classical
  let y_cfg : ∀ v, α v := Function.update (fun v ↦ Classical.arbitrary (α v)) y₀ b₀
  have hset : {y : ∀ v, α v | y y₀ = b₀} =
      {y : ∀ v, α v | ∀ v ∈ ({y₀} : Set V), y v = y_cfg v} := by ext y; simp [y_cfg]
  rw [hset, dagCausalSpace_interveneObs_cylinder hD hK x₀ (ω x₀) ω rfl {y₀} y_cfg,
    dagCausalSpace_obs_cylinder hD hK {y₀} y_cfg]
  exact nonAncestor_interventional_eq hD hK hy₀ (ω x₀) y_cfg

end InterventionMatching

/-! ### 3. Pearl's Back-Door Adjustment on `CausalSpace.interveneObs` -/

section BackdoorIdentification

variable {V : Type*} [Fintype V] {α : V → Type*}
  [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
  [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]

private lemma backdoorConfig_term_eq_cylinderMarginal {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ} (hK : IsCondProbTableFamily D K)
    {x₀ y₀ : V} (hne : x₀ ≠ y₀) {Z : Set V} (a₀ : α x₀) (b₀ : α y₀) (z : ∀ w : Z, α w.1) :
    ((dagCausalSpace hD hK).obs)[{x | x y₀ = b₀} |
        {x | ∀ v ∈ insert x₀ Z, x v = backdoorConfig x₀ a₀ y₀ b₀ Z z v}].toReal *
      ((dagCausalSpace hD hK).obs).real
        {x | ∀ v ∈ Z, x v = backdoorConfig x₀ a₀ y₀ b₀ Z z v} =
    (cylinderMarginal (bayesianJointDist D K) (insert y₀ (insert x₀ Z))
        (backdoorConfig x₀ a₀ y₀ b₀ Z z) /
      cylinderMarginal (bayesianJointDist D K) (insert x₀ Z) (backdoorConfig x₀ a₀ y₀ b₀ Z z)) *
    cylinderMarginal (bayesianJointDist D K) Z (backdoorConfig x₀ a₀ y₀ b₀ Z z) := by
  let cfg := backdoorConfig x₀ a₀ y₀ b₀ Z z
  let Sy : Set (∀ v, α v) := {x | x y₀ = b₀}
  let Sxz : Set (∀ v, α v) := {x | ∀ v ∈ insert x₀ Z, x v = cfg v}
  have hinter : Sxz ∩ Sy = {x | ∀ v ∈ insert y₀ (insert x₀ Z), x v = cfg v} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      forall_eq_or_imp, Sy, Sxz]
    have hcfg_y : cfg y₀ = b₀ := backdoorConfig_self_right x₀ a₀ hne.symm b₀ Z z
    exact ⟨fun ⟨h1, hy⟩ ↦ ⟨hy.trans hcfg_y.symm, h1⟩, fun ⟨hy, h1⟩ ↦ ⟨h1, hy.trans hcfg_y⟩⟩
  rw [cond_apply (measurableSet_cylinder_eq (insert x₀ Z) cfg), hinter, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
    dagCausalSpace_obs_cylinder hD hK (insert x₀ Z) cfg,
    dagCausalSpace_obs_cylinder hD hK (insert y₀ (insert x₀ Z)) cfg, inv_mul_eq_div,
    dagCausalSpace_obs_cylinder hD hK Z cfg]

/-- Equivalence between the `CausalSpace.obs` conditional-probability back-door formula and the
discrete `cylinderMarginal` adjustment sum in `ProbabilityTheory.backdoor_adjustment`. -/
theorem backdoorConfig_identifies_interveneObs_eq_cylinderMarginal
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ} (hK : IsCondProbTableFamily D K)
    {x₀ y₀ : V} (hne : x₀ ≠ y₀) {Z : Set V} [DecidableEq Z] [Fintype Z]
    (a₀ : α x₀) (b₀ : α y₀) :
    (∑ z : ∀ w : Z, α w.1,
      ((dagCausalSpace hD hK).obs)[{x | x y₀ = b₀} |
        {x | ∀ v ∈ insert x₀ Z, x v = backdoorConfig x₀ a₀ y₀ b₀ Z z v}].toReal *
      ((dagCausalSpace hD hK).obs).real
        {x | ∀ v ∈ Z, x v = backdoorConfig x₀ a₀ y₀ b₀ Z z v}) =
    ∑ z : ∀ w : Z, α w.1,
      (cylinderMarginal (bayesianJointDist D K) (insert y₀ (insert x₀ Z))
          (backdoorConfig x₀ a₀ y₀ b₀ Z z) /
        cylinderMarginal (bayesianJointDist D K) (insert x₀ Z)
          (backdoorConfig x₀ a₀ y₀ b₀ Z z)) *
      cylinderMarginal (bayesianJointDist D K) Z (backdoorConfig x₀ a₀ y₀ b₀ Z z) :=
  Finset.sum_congr rfl fun z _ ↦ backdoorConfig_term_eq_cylinderMarginal hD hK hne a₀ b₀ z

/-- **Pearl's Back-Door Adjustment Theorem on `CausalSpace.interveneObs`**: under
`D.IsBackDoorSet {x₀} {y₀} Z`, `y₀ ∉ Z`, `x₀ ≠ y₀`, and strict positivity,
`((dagCausalSpace hD hK).interveneObs {x₀} (dirac ω)).real {x | x y₀ = b₀}` (with `ω x₀ = a₀`)
is identified from `(dagCausalSpace hD hK).obs` stratified on `Z`. -/
theorem backdoorConfig_identifies_interveneObs {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ} (hK : IsCondProbTableFamily D K)
    (hpos : ∀ x, 0 < bayesianJointDist D K x) {x₀ y₀ : V} (hne : x₀ ≠ y₀)
    {Z : Set V} [DecidableEq Z] [Fintype Z] (hbd : D.IsBackDoorSet {x₀} {y₀} Z) (hyZ : y₀ ∉ Z)
    (a₀ : α x₀) (b₀ : α y₀) (ω : ∀ v, α v) (hω : ω x₀ = a₀) :
    ((dagCausalSpace hD hK).interveneObs {x₀}
        (@Measure.dirac _ (cylinderEvents {x₀}) ω)).real {x | x y₀ = b₀} =
      ∑ z : ∀ w : Z, α w.1,
        ((dagCausalSpace hD hK).obs)[{x | x y₀ = b₀} |
          {x | ∀ v ∈ insert x₀ Z, x v = backdoorConfig x₀ a₀ y₀ b₀ Z z v}].toReal *
        ((dagCausalSpace hD hK).obs).real
          {x | ∀ v ∈ Z, x v = backdoorConfig x₀ a₀ y₀ b₀ Z z v} := by
  classical
  let y_cfg : ∀ v, α v := Function.update (fun v ↦ Classical.arbitrary (α v)) y₀ b₀
  have hy_cfg : y_cfg y₀ = b₀ := Function.update_self y₀ b₀ _
  have hset : {x : ∀ v, α v | x y₀ = b₀} =
      {x : ∀ v, α v | ∀ v ∈ ({y₀} : Set V), x v = y_cfg v} := by ext x; simp [y_cfg]
  rw [hset, dagCausalSpace_interveneObs_cylinder hD hK x₀ a₀ ω hω {y₀} y_cfg,
    backdoor_adjustment hD hK hpos hne hbd hyZ a₀ b₀ hy_cfg,
    ← backdoorConfig_identifies_interveneObs_eq_cylinderMarginal hD hK hne a₀ b₀]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; simp only [y_cfg, hset]

end BackdoorIdentification

/-! ### 4. General Algebraic Laws of `CausalSpace.intervene` -/

section InterventionAlgebra

universe u v

variable {T : Type u} {E : T → Type v} [∀ t, MeasurableSpace (E t)]

/-- Intervening on `∅` leaves `interveneObs` equal to `C.obs`. -/
@[simp]
theorem interveneObs_empty (C : CausalSpace E)
    (Q : @Measure (∀ t, E t) (cylinderEvents (X := E) ∅))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents (X := E) ∅) Q] :
    C.interveneObs ∅ Q = C.obs := by
  ext A hA; rw [C.interveneObs_apply ∅ Q hA]
  simp_rw [fun ω : ∀ t, E t ↦ congrArg (· A) (C.kernel_empty_apply ω)]
  rw [@lintegral_const _ (cylinderEvents (X := E) ∅) Q (C.obs A), hQ.measure_univ, mul_one]

/-- Intervening on `∅` leaves `interveneKernel` equal to `C.kernel`. -/
@[simp]
theorem interveneKernel_empty (C : CausalSpace E)
    (Q : @Measure (∀ t, E t) (cylinderEvents (X := E) ∅))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents (X := E) ∅) Q] (S : Set T) :
    C.interveneKernel ∅ Q S = C.kernel S := by
  ext ω A hA; rw [C.interveneKernel_apply ∅ Q S ω hA]
  have hcongr : ∀ ω' : ∀ t, E t, C.kernel (S ∪ ∅) (patchConfig S ω ω') A = C.kernel S ω A :=
    fun ω' ↦ by
      rw [C.kernel_eq_of_eq (Set.union_empty S)]
      exact congrArg (· A) (C.kernel_congr fun _ hs ↦ patchConfig_of_mem ω ω' hs)
  simp_rw [hcongr]
  rw [@lintegral_const _ (cylinderEvents (X := E) ∅) Q (C.kernel S ω A), hQ.measure_univ, mul_one]

/-- Empty-intervention identity: `C.intervene ∅ Q = C`. -/
@[simp]
theorem intervene_empty (C : CausalSpace E)
    (Q : @Measure (∀ t, E t) (cylinderEvents (X := E) ∅))
    [@IsProbabilityMeasure _ (cylinderEvents (X := E) ∅) Q] : C.intervene ∅ Q = C :=
  CausalSpace.ext (interveneObs_empty C Q) (funext fun S ↦ interveneKernel_empty C Q S)

/-- Hard Dirac intervention evaluation for `C.interveneKernel U (dirac ω) S ω'`. -/
@[simp]
theorem interveneKernel_dirac (C : CausalSpace E) (U : Set T) (ω : ∀ t, E t)
    (S : Set T) (ω' : ∀ t, E t) :
    C.interveneKernel U (@Measure.dirac _ (cylinderEvents U) ω) S ω' =
      C.kernel (S ∪ U) (patchConfig S ω' ω) := by
  have _ : @IsProbabilityMeasure _ (cylinderEvents U) (@Measure.dirac _ (cylinderEvents U) ω) :=
    @Measure.dirac.isProbabilityMeasure _ (cylinderEvents U) ω
  ext A hA; rw [C.interveneKernel_apply U _ S ω' hA]
  exact @lintegral_dirac' _ (cylinderEvents U) ω _
    (((C.kernel (S ∪ U)).measurable_coe hA).comp (measurable_patchConfig_second_local S U ω'))

/-- Subset absorption on `interveneObs`: if `U₁ ⊆ U₂`, intervening on `U₂` overwrites `U₁`. -/
theorem interveneObs_intervene_of_subset (C : CausalSpace E) {U₁ U₂ : Set T} (hU : U₁ ⊆ U₂)
    (Q₁ : @Measure (∀ t, E t) (cylinderEvents U₁))
    (Q₂ : @Measure (∀ t, E t) (cylinderEvents U₂))
    [hQ₁ : @IsProbabilityMeasure _ (cylinderEvents U₁) Q₁] :
    (C.intervene U₁ Q₁).interveneObs U₂ Q₂ = C.interveneObs U₂ Q₂ := by
  ext A hA; rw [CausalSpace.interveneObs_apply _ U₂ Q₂ hA,
    CausalSpace.interveneObs_apply C U₂ Q₂ hA]
  refine lintegral_congr fun ω ↦ ?_
  rw [CausalSpace.intervene_kernel, C.interveneKernel_apply U₁ Q₁ U₂ ω hA]
  have hcongr : ∀ ω' : ∀ t, E t, C.kernel (U₂ ∪ U₁) (patchConfig U₂ ω ω') A = C.kernel U₂ ω A :=
    fun ω' ↦ by
      rw [C.kernel_eq_of_eq (Set.union_eq_self_of_subset_right hU)]
      exact congrArg (· A) (C.kernel_congr fun _ hs ↦ patchConfig_of_mem ω ω' hs)
  simp_rw [hcongr]
  rw [@lintegral_const _ (cylinderEvents U₁) Q₁ (C.kernel U₂ ω A), hQ₁.measure_univ, mul_one]

/-- Subset absorption on `interveneKernel`: if `U₁ ⊆ U₂`, intervening on `U₂` overwrites `U₁`. -/
theorem interveneKernel_intervene_of_subset (C : CausalSpace E) {U₁ U₂ : Set T} (hU : U₁ ⊆ U₂)
    (Q₁ : @Measure (∀ t, E t) (cylinderEvents U₁))
    (Q₂ : @Measure (∀ t, E t) (cylinderEvents U₂))
    [hQ₁ : @IsProbabilityMeasure _ (cylinderEvents U₁) Q₁]
    [@IsProbabilityMeasure _ (cylinderEvents U₂) Q₂] (S : Set T) :
    (C.intervene U₁ Q₁).interveneKernel U₂ Q₂ S = C.interveneKernel U₂ Q₂ S := by
  ext ω A hA
  rw [CausalSpace.interveneKernel_apply _ U₂ Q₂ S ω hA,
    CausalSpace.interveneKernel_apply C U₂ Q₂ S ω hA]
  refine lintegral_congr fun ω₂ ↦ ?_
  rw [CausalSpace.intervene_kernel, C.interveneKernel_apply U₁ Q₁ (S ∪ U₂) _ hA]
  have hcongr : ∀ ω₁ : ∀ t, E t,
      C.kernel ((S ∪ U₂) ∪ U₁) (patchConfig (S ∪ U₂) (patchConfig S ω ω₂) ω₁) A =
        C.kernel (S ∪ U₂) (patchConfig S ω ω₂) A := fun ω₁ ↦ by
    rw [C.kernel_eq_of_eq (Set.union_eq_self_of_subset_right (hU.trans Set.subset_union_right))]
    exact congrArg (· A)
      (C.kernel_congr fun _ hs ↦ patchConfig_of_mem (patchConfig S ω ω₂) ω₁ hs)
  simp_rw [hcongr]
  rw [@lintegral_const _ (cylinderEvents U₁) Q₁ (C.kernel (S ∪ U₂) (patchConfig S ω ω₂) A),
    hQ₁.measure_univ, mul_one]

/-- Subset absorption on `CausalSpace.intervene`. -/
theorem intervene_intervene_of_subset (C : CausalSpace E) {U₁ U₂ : Set T} (hU : U₁ ⊆ U₂)
    (Q₁ : @Measure (∀ t, E t) (cylinderEvents U₁))
    (Q₂ : @Measure (∀ t, E t) (cylinderEvents U₂))
    [@IsProbabilityMeasure _ (cylinderEvents U₁) Q₁]
    [@IsProbabilityMeasure _ (cylinderEvents U₂) Q₂] :
    (C.intervene U₁ Q₁).intervene U₂ Q₂ = C.intervene U₂ Q₂ :=
  CausalSpace.ext (interveneObs_intervene_of_subset C hU Q₁ Q₂)
    (funext fun S ↦ interveneKernel_intervene_of_subset C hU Q₁ Q₂ S)

/-- Repeated intervention on `U` overwrites `Q₁` with `Q₂` in `interveneObs`. -/
@[simp]
theorem interveneObs_intervene_self (C : CausalSpace E) (U : Set T)
    (Q₁ Q₂ : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q₁] :
    (C.intervene U Q₁).interveneObs U Q₂ = C.interveneObs U Q₂ :=
  interveneObs_intervene_of_subset C Subset.rfl Q₁ Q₂

/-- Repeated intervention on `U` overwrites `Q₁` with `Q₂` in `interveneKernel`. -/
@[simp]
theorem interveneKernel_intervene_self (C : CausalSpace E) (U : Set T)
    (Q₁ Q₂ : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q₁]
    [@IsProbabilityMeasure _ (cylinderEvents U) Q₂] (S : Set T) :
    (C.intervene U Q₁).interveneKernel U Q₂ S = C.interveneKernel U Q₂ S :=
  interveneKernel_intervene_of_subset C Subset.rfl Q₁ Q₂ S

/-- Idempotent / overwrite law: `(C.intervene U Q₁).intervene U Q₂ = C.intervene U Q₂`. -/
@[simp]
theorem intervene_intervene_self (C : CausalSpace E) (U : Set T)
    (Q₁ Q₂ : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q₁]
    [@IsProbabilityMeasure _ (cylinderEvents U) Q₂] :
    (C.intervene U Q₁).intervene U Q₂ = C.intervene U Q₂ :=
  intervene_intervene_of_subset C Subset.rfl Q₁ Q₂

omit [∀ t, MeasurableSpace (E t)] in
private lemma patchConfig_comm_of_disjoint {U₁ U₂ : Set T} (hU : Disjoint U₁ U₂)
    (ω₁ ω₂ : ∀ t, E t) {t : T} (ht : t ∈ U₁ ∪ U₂) :
    patchConfig U₂ ω₂ ω₁ t = patchConfig U₁ ω₁ ω₂ t := by
  by_cases ht2 : t ∈ U₂
  · rw [patchConfig_of_mem ω₂ ω₁ ht2, patchConfig_of_notMem ω₁ ω₂ (Set.disjoint_right.mp hU ht2)]
  · rw [patchConfig_of_notMem ω₂ ω₁ ht2, patchConfig_of_mem ω₁ ω₂ (ht.resolve_right ht2)]

omit [∀ t, MeasurableSpace (E t)] in
private lemma patchConfig_nested_comm_of_disjoint (S : Set T) {U₁ U₂ : Set T}
    (hU : Disjoint U₁ U₂) (ω ω₁ ω₂ : ∀ t, E t) {t : T} (ht : t ∈ (S ∪ U₂) ∪ U₁) :
    patchConfig (S ∪ U₂) (patchConfig S ω ω₂) ω₁ t =
      patchConfig (S ∪ U₁) (patchConfig S ω ω₁) ω₂ t := by
  by_cases htS : t ∈ S
  · rw [patchConfig_of_mem (A := S ∪ U₂) _ _ (Or.inl htS),
      patchConfig_of_mem (A := S ∪ U₁) _ _ (Or.inl htS),
      patchConfig_of_mem ω ω₂ htS, patchConfig_of_mem ω ω₁ htS]
  · by_cases ht2 : t ∈ U₂
    · have hnot : t ∉ S ∪ U₁ := fun h ↦ h.elim htS (Set.disjoint_right.mp hU ht2)
      rw [patchConfig_of_mem (A := S ∪ U₂) _ _ (Or.inr ht2),
        patchConfig_of_notMem ω ω₂ htS, patchConfig_of_notMem (A := S ∪ U₁) _ _ hnot]
    · have ht1 : t ∈ U₁ := ht.resolve_left (fun h ↦ h.elim htS ht2)
      have hnot : t ∉ S ∪ U₂ := fun h ↦ h.elim htS ht2
      rw [patchConfig_of_notMem (A := S ∪ U₂) _ _ hnot,
        patchConfig_of_mem (A := S ∪ U₁) _ _ (Or.inr ht1), patchConfig_of_notMem ω ω₁ htS]

private lemma sfinite_of_isProbabilityMeasure {α : Type*} {_m : MeasurableSpace α}
    (μ : Measure α) [IsProbabilityMeasure μ] : SFinite μ := inferInstance

private lemma lintegral_swap_cylinder {U₁ U₂ : Set T}
    (Q₁ : @Measure (∀ t, E t) (cylinderEvents U₁))
    (Q₂ : @Measure (∀ t, E t) (cylinderEvents U₂))
    [hQ₁ : @IsProbabilityMeasure _ (cylinderEvents U₁) Q₁]
    [hQ₂ : @IsProbabilityMeasure _ (cylinderEvents U₂) Q₂]
    (f : (∀ t, E t) → (∀ t, E t) → ℝ≥0∞)
    (hf : @Measurable ((∀ t, E t) × (∀ t, E t)) ℝ≥0∞
      ((cylinderEvents U₂).prod (cylinderEvents U₁)) _ (Function.uncurry f)) :
    ∫⁻ ω₂, ∫⁻ ω₁, f ω₂ ω₁ ∂Q₁ ∂Q₂ = ∫⁻ ω₁, ∫⁻ ω₂, f ω₂ ω₁ ∂Q₂ ∂Q₁ :=
  @lintegral_lintegral_swap _ _ (cylinderEvents U₂) (cylinderEvents U₁) Q₂ Q₁
    (@sfinite_of_isProbabilityMeasure _ (cylinderEvents U₁) Q₁ hQ₁)
    (@sfinite_of_isProbabilityMeasure _ (cylinderEvents U₂) Q₂ hQ₂)
    f hf.aemeasurable

/-- Disjoint interventions commute on `interveneObs`. -/
theorem interveneObs_comm_of_disjoint (C : CausalSpace E) {U₁ U₂ : Set T} (hU : Disjoint U₁ U₂)
    (Q₁ : @Measure (∀ t, E t) (cylinderEvents U₁))
    (Q₂ : @Measure (∀ t, E t) (cylinderEvents U₂))
    [hQ₁ : @IsProbabilityMeasure _ (cylinderEvents U₁) Q₁]
    [hQ₂ : @IsProbabilityMeasure _ (cylinderEvents U₂) Q₂] :
    (C.intervene U₁ Q₁).interveneObs U₂ Q₂ = (C.intervene U₂ Q₂).interveneObs U₁ Q₁ := by
  ext A hA; rw [CausalSpace.interveneObs_apply _ U₂ Q₂ hA,
    CausalSpace.interveneObs_apply _ U₁ Q₁ hA]
  have h1 : ∀ ω₂, (C.intervene U₁ Q₁).kernel U₂ ω₂ A =
      ∫⁻ ω₁, C.kernel (U₂ ∪ U₁) (patchConfig U₂ ω₂ ω₁) A ∂Q₁ := fun ω₂ ↦ by
    rw [CausalSpace.intervene_kernel, C.interveneKernel_apply U₁ Q₁ U₂ ω₂ hA]
  have h2 : ∀ ω₁, (C.intervene U₂ Q₂).kernel U₁ ω₁ A =
      ∫⁻ ω₂, C.kernel (U₁ ∪ U₂) (patchConfig U₁ ω₁ ω₂) A ∂Q₂ := fun ω₁ ↦ by
    rw [CausalSpace.intervene_kernel, C.interveneKernel_apply U₂ Q₂ U₁ ω₁ hA]
  simp_rw [h1, h2]
  have hm : @Measurable ((∀ t, E t) × (∀ t, E t)) ℝ≥0∞
      ((cylinderEvents U₂).prod (cylinderEvents U₁)) _
      (Function.uncurry fun ω₂ ω₁ ↦ C.kernel (U₂ ∪ U₁) (patchConfig U₂ ω₂ ω₁) A) :=
    ((C.kernel (U₂ ∪ U₁)).measurable_coe hA).comp (measurable_patchConfig_cylinderEvents U₂ U₁)
  rw [lintegral_swap_cylinder Q₁ Q₂ _ hm]
  refine lintegral_congr fun ω₁ ↦ lintegral_congr fun ω₂ ↦ ?_
  rw [C.kernel_eq_of_eq (Set.union_comm U₂ U₁)]
  exact congrArg (· A) (C.kernel_congr fun _ ht ↦ patchConfig_comm_of_disjoint hU ω₁ ω₂ ht)

/-- Disjoint interventions commute on `interveneKernel`. -/
theorem interveneKernel_comm_of_disjoint (C : CausalSpace E) {U₁ U₂ : Set T} (hU : Disjoint U₁ U₂)
    (Q₁ : @Measure (∀ t, E t) (cylinderEvents U₁))
    (Q₂ : @Measure (∀ t, E t) (cylinderEvents U₂))
    [hQ₁ : @IsProbabilityMeasure _ (cylinderEvents U₁) Q₁]
    [hQ₂ : @IsProbabilityMeasure _ (cylinderEvents U₂) Q₂] (S : Set T) :
    (C.intervene U₁ Q₁).interveneKernel U₂ Q₂ S =
      (C.intervene U₂ Q₂).interveneKernel U₁ Q₁ S := by
  ext ω A hA
  rw [CausalSpace.interveneKernel_apply _ U₂ Q₂ S ω hA,
    CausalSpace.interveneKernel_apply _ U₁ Q₁ S ω hA]
  have h1 : ∀ ω₂, (C.intervene U₁ Q₁).kernel (S ∪ U₂) (patchConfig S ω ω₂) A =
      ∫⁻ ω₁, C.kernel ((S ∪ U₂) ∪ U₁) (patchConfig (S ∪ U₂) (patchConfig S ω ω₂) ω₁) A ∂Q₁ :=
    fun ω₂ ↦ by rw [CausalSpace.intervene_kernel, C.interveneKernel_apply U₁ Q₁ (S ∪ U₂) _ hA]
  have h2 : ∀ ω₁, (C.intervene U₂ Q₂).kernel (S ∪ U₁) (patchConfig S ω ω₁) A =
      ∫⁻ ω₂, C.kernel ((S ∪ U₁) ∪ U₂) (patchConfig (S ∪ U₁) (patchConfig S ω ω₁) ω₂) A ∂Q₂ :=
    fun ω₁ ↦ by rw [CausalSpace.intervene_kernel, C.interveneKernel_apply U₂ Q₂ (S ∪ U₁) _ hA]
  simp_rw [h1, h2]
  have hp_meas : @Measurable ((∀ t, E t) × (∀ t, E t)) ((∀ t, E t) × (∀ t, E t))
      ((cylinderEvents U₂).prod (cylinderEvents U₁))
      ((cylinderEvents (S ∪ U₂)).prod (cylinderEvents U₁))
      (fun p ↦ (patchConfig S ω p.1, p.2)) :=
    @Measurable.prodMk _ ((cylinderEvents U₂).prod (cylinderEvents U₁)) _ _
      (cylinderEvents (S ∪ U₂)) (cylinderEvents U₁) _ _
      (@Measurable.comp _ _ _ ((cylinderEvents U₂).prod (cylinderEvents U₁))
        (cylinderEvents U₂) (cylinderEvents (S ∪ U₂)) _ _
        (measurable_patchConfig_second_local S U₂ ω)
        (@measurable_fst _ _ (cylinderEvents U₂) (cylinderEvents U₁)))
      (@measurable_snd _ _ (cylinderEvents U₂) (cylinderEvents U₁))
  have hm : @Measurable ((∀ t, E t) × (∀ t, E t)) ℝ≥0∞
      ((cylinderEvents U₂).prod (cylinderEvents U₁)) _
      (Function.uncurry fun ω₂ ω₁ ↦
        C.kernel ((S ∪ U₂) ∪ U₁) (patchConfig (S ∪ U₂) (patchConfig S ω ω₂) ω₁) A) :=
    @Measurable.comp _ _ _ ((cylinderEvents U₂).prod (cylinderEvents U₁))
      ((cylinderEvents (S ∪ U₂)).prod (cylinderEvents U₁)) _ _ _
      (((C.kernel ((S ∪ U₂) ∪ U₁)).measurable_coe hA).comp
        (measurable_patchConfig_cylinderEvents (S ∪ U₂) U₁))
      hp_meas
  rw [lintegral_swap_cylinder Q₁ Q₂ _ hm]
  refine lintegral_congr fun ω₁ ↦ lintegral_congr fun ω₂ ↦ ?_
  rw [C.kernel_eq_of_eq (Set.union_right_comm S U₂ U₁)]
  refine congrArg (· A) (C.kernel_congr fun _ ht ↦ ?_)
  rw [Set.union_right_comm S U₁ U₂] at ht
  exact patchConfig_nested_comm_of_disjoint S hU ω ω₁ ω₂ ht

/-- Disjoint interventions commute on full causal spaces. -/
theorem intervene_comm_of_disjoint (C : CausalSpace E) {U₁ U₂ : Set T} (hU : Disjoint U₁ U₂)
    (Q₁ : @Measure (∀ t, E t) (cylinderEvents U₁))
    (Q₂ : @Measure (∀ t, E t) (cylinderEvents U₂))
    [@IsProbabilityMeasure _ (cylinderEvents U₁) Q₁]
    [@IsProbabilityMeasure _ (cylinderEvents U₂) Q₂] :
    (C.intervene U₁ Q₁).intervene U₂ Q₂ = (C.intervene U₂ Q₂).intervene U₁ Q₁ :=
  CausalSpace.ext (interveneObs_comm_of_disjoint C hU Q₁ Q₂)
    (funext fun S ↦ interveneKernel_comm_of_disjoint C hU Q₁ Q₂ S)

/-- Unified algebraic laws for `CausalSpace.intervene`: idempotence, self-overwrite, empty
identity, and disjoint-set commutativity. -/
theorem intervene_idempotent_commute_disjoint_simp (C : CausalSpace E)
    (U : Set T) (Q Q₁ Q₂ : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    [@IsProbabilityMeasure _ (cylinderEvents U) Q₁]
    [@IsProbabilityMeasure _ (cylinderEvents U) Q₂]
    (Q₀ : @Measure (∀ t, E t) (cylinderEvents (X := E) ∅))
    [@IsProbabilityMeasure _ (cylinderEvents (X := E) ∅) Q₀]
    (U₁ U₂ : Set T) (R₁ : @Measure (∀ t, E t) (cylinderEvents U₁))
    (R₂ : @Measure (∀ t, E t) (cylinderEvents U₂))
    [@IsProbabilityMeasure _ (cylinderEvents U₁) R₁]
    [@IsProbabilityMeasure _ (cylinderEvents U₂) R₂] :
    ((C.intervene U Q).intervene U Q = C.intervene U Q) ∧
      ((C.intervene U Q₁).intervene U Q₂ = C.intervene U Q₂) ∧
      (C.intervene ∅ Q₀ = C) ∧
      (Disjoint U₁ U₂ →
        (C.intervene U₁ R₁).intervene U₂ R₂ = (C.intervene U₂ R₂).intervene U₁ R₁) :=
  ⟨intervene_intervene_self C U Q Q, intervene_intervene_self C U Q₁ Q₂,
    intervene_empty C Q₀, fun hU ↦ intervene_comm_of_disjoint C hU R₁ R₂⟩

end InterventionAlgebra

/-! ### 5. Exponential-Family Binary Confounding Witness -/

section ExponentialFamilyWitness

/-- Bernoulli counting base measure `Measure.dirac 0 + Measure.dirac 1` on `ℝ`. -/
noncomputable def bernoulliBaseMeasure : Measure ℝ := Measure.dirac 0 + Measure.dirac 1

/-- Definitional unfolding of `bernoulliBaseMeasure`. -/
lemma bernoulliBaseMeasure_def : bernoulliBaseMeasure =
    Measure.dirac (0 : ℝ) + Measure.dirac 1 := by
  rfl

private lemma integral_bernoulliBaseMeasure {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    Integrable f bernoulliBaseMeasure ∧ ∫ x, f x ∂bernoulliBaseMeasure = f 0 + f 1 := by
  have h0 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac' hf (by simp)
  have h1 : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac' hf (by simp)
  refine ⟨integrable_add_measure.mpr ⟨h0, h1⟩, ?_⟩
  rw [bernoulliBaseMeasure_def, integral_add_measure h0 h1, integral_dirac f 0, integral_dirac f 1]

/-- Exact partition function `1 + Real.exp θ` of the Bernoulli SPEF. -/
theorem spefPartitionFn_bernoulli (θ : ℝ) :
    spefPartitionFn bernoulliBaseMeasure (fun _ ↦ 1) θ = 1 + Real.exp θ := by
  rw [spefPartitionFn_apply, partitionFn_apply,
    show expFamilyIntegrand (fun _ : ℝ ↦ (1 : ℝ)) spefStat (fun _ ↦ θ) =
      fun x ↦ Real.exp (θ * x) from funext fun x ↦ by simp [expFamilyIntegrand_apply]]
  have hf : StronglyMeasurable (fun x : ℝ ↦ Real.exp (θ * x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable
  rw [(integral_bernoulliBaseMeasure hf).2, mul_zero, mul_one, Real.exp_zero]

/-- Natural parameter domain of the Bernoulli SPEF is all of `ℝ`. -/
theorem spefNaturalDomain_bernoulli :
    spefNaturalDomain bernoulliBaseMeasure (fun _ ↦ 1) = Set.univ := by
  ext θ; simp only [mem_spefNaturalDomain_iff, mem_naturalParamDomain_iff, Set.mem_univ, iff_true]
  refine ⟨(integral_bernoulliBaseMeasure (measurable_expFamilyIntegrand measurable_const
    measurable_spefStat _).stronglyMeasurable).1, ?_⟩
  rw [← spefPartitionFn_apply, spefPartitionFn_bernoulli]; positivity

/-- Exact log-partition function `Real.log (1 + Real.exp θ)` of the Bernoulli SPEF. -/
theorem spefLogPartition_bernoulli (θ : ℝ) :
    spefLogPartition bernoulliBaseMeasure (fun _ ↦ 1) θ = Real.log (1 + Real.exp θ) := by
  rw [spefLogPartition_apply, logPartition_apply, ← spefPartitionFn_apply,
    spefPartitionFn_bernoulli]

/-- Exact mean parameter `Real.exp θ / (1 + Real.exp θ)` of the Bernoulli SPEF. -/
theorem spefMean_bernoulli (θ : ℝ) :
    spefMean bernoulliBaseMeasure (fun _ ↦ 1) θ = Real.exp θ / (1 + Real.exp θ) := by
  have hmem : (fun _ : Fin 1 ↦ θ) ∈
      naturalParamDomain bernoulliBaseMeasure (fun _ ↦ 1) spefStat := by
    rw [← mem_spefNaturalDomain_iff, spefNaturalDomain_bernoulli]; trivial
  rw [spefMean_apply,
    expFamilyMeanParam_eq_div measurable_const (fun _ ↦ zero_le_one) measurable_spefStat hmem 0,
    ← spefPartitionFn_apply, spefPartitionFn_bernoulli,
    show (fun x : ℝ ↦ spefStat x 0 * expFamilyIntegrand (fun _ ↦ 1) spefStat (fun _ ↦ θ) x) =
      fun x ↦ x * Real.exp (θ * x) from funext fun x ↦ by simp [expFamilyIntegrand_apply]]
  have hf : StronglyMeasurable (fun x : ℝ ↦ x * Real.exp (θ * x)) :=
    (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).stronglyMeasurable
  rw [(integral_bernoulliBaseMeasure hf).2, zero_mul, one_mul, mul_one, zero_add, div_eq_inv_mul]

/-- Logistic exponential-family probability at parameter `θ : ℝ`. -/
noncomputable def bernoulliExpProb (θ : ℝ) (b : Bool) : ℝ :=
  Real.exp (θ * (if b then 1 else 0) - spefLogPartition bernoulliBaseMeasure (fun _ ↦ 1) θ)

/-- Definitional unfolding of `bernoulliExpProb`. -/
lemma bernoulliExpProb_def (θ : ℝ) : bernoulliExpProb θ = fun b ↦
    Real.exp (θ * (if b then 1 else 0) - spefLogPartition bernoulliBaseMeasure (fun _ ↦ 1) θ) := by
  rfl

/-- Pointwise evaluation of `bernoulliExpProb`. -/
lemma bernoulliExpProb_apply (θ : ℝ) (b : Bool) : bernoulliExpProb θ b =
    Real.exp (θ * (if b then 1 else 0) - spefLogPartition bernoulliBaseMeasure (fun _ ↦ 1) θ) := by
  rfl

/-- Success probability `Real.exp θ / (1 + Real.exp θ)` at `b = true`. -/
@[simp]
theorem bernoulliExpProb_true (θ : ℝ) :
    bernoulliExpProb θ true = Real.exp θ / (1 + Real.exp θ) := by
  rw [bernoulliExpProb_apply, ite_eq_left rfl, mul_one, spefLogPartition_bernoulli, Real.exp_sub,
    Real.exp_log (by positivity)]

/-- Failure probability `1 / (1 + Real.exp θ)` at `b = false`. -/
@[simp]
theorem bernoulliExpProb_false (θ : ℝ) :
    bernoulliExpProb θ false = 1 / (1 + Real.exp θ) := by
  rw [bernoulliExpProb_apply, ite_eq_right Bool.false_ne_true, mul_zero, zero_sub,
    spefLogPartition_bernoulli, Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- `bernoulliExpProb θ true` equals `spefMean bernoulliBaseMeasure (fun _ ↦ 1) θ`. -/
theorem bernoulliExpProb_true_eq_spefMean (θ : ℝ) :
    bernoulliExpProb θ true = spefMean bernoulliBaseMeasure (fun _ ↦ 1) θ := by
  rw [bernoulliExpProb_true, spefMean_bernoulli]

/-- Strict positivity of `bernoulliExpProb θ b`. -/
theorem bernoulliExpProb_pos (θ : ℝ) (b : Bool) : 0 < bernoulliExpProb θ b := Real.exp_pos _

/-- Normalization of `bernoulliExpProb θ` over `Bool`. -/
theorem sum_bernoulliExpProb (θ : ℝ) : ∑ b : Bool, bernoulliExpProb θ b = 1 := by
  rw [Fintype.sum_bool, bernoulliExpProb_true, bernoulliExpProb_false]
  have hpos : (1 + Real.exp θ) ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- `bernoulliExpProb θ` is a probability distribution on `Bool`. -/
theorem isProbDist_bernoulliExpProb (θ : ℝ) : IsProbDist (bernoulliExpProb θ) :=
  isProbDist_iff.mpr ⟨fun b ↦ (bernoulliExpProb_pos θ b).le, sum_bernoulliExpProb θ⟩

/-- Three-vertex confounded DAG (`1 → 0`, `1 → 2`, `0 → 2`) on `Fin 3`. -/
def bernoulliConfoundedDigraph : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

/-- Definitional unfolding of `bernoulliConfoundedDigraph`. -/
lemma bernoulliConfoundedDigraph_def : bernoulliConfoundedDigraph =
    ⟨fun u v : Fin 3 ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)⟩ := by rfl

/-- Adjacency characterization of `bernoulliConfoundedDigraph`. -/
@[simp, grind =]
theorem bernoulliConfoundedDigraph_adj (u v : Fin 3) :
    bernoulliConfoundedDigraph.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) := by rfl

/-- `bernoulliConfoundedDigraph` is nontrivial (`≠ ⊥`). -/
theorem bernoulliConfoundedDigraph_ne_bot : bernoulliConfoundedDigraph ≠ ⊥ := by
  intro h; have hadj : bernoulliConfoundedDigraph.Adj 1 0 := .inl ⟨rfl, rfl⟩
  rw [h] at hadj; exact hadj

/-- `bernoulliConfoundedDigraph` is acyclic. -/
theorem isAcyclic_bernoulliConfoundedDigraph : bernoulliConfoundedDigraph.IsAcyclic := by
  let f : Fin 3 → ℕ := fun | 1 => 0 | 0 => 1 | 2 => 2
  have hstep : ∀ {a b : Fin 3}, bernoulliConfoundedDigraph.Adj a b → f a < f b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hlt : ∀ {u v : Fin 3}, Relation.TransGen bernoulliConfoundedDigraph.Adj u v → f u < f v := by
    intro u v ht
    induction ht with | single h => exact hstep h | tail _ h ih => exact ih.trans (hstep h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)

/-- Logistic exponential-family CPT on `bernoulliConfoundedDigraph` using `bernoulliExpProb` with
natural parameters `0`, `±Real.log 3`, and `Real.log 7`. -/
noncomputable def bernoulliConfoundedCPT :
    ∀ v : Fin 3, (bernoulliConfoundedDigraph.inNeighborSet v → Bool) → Bool → ℝ
  | 1, _, a => bernoulliExpProb 0 a
  | 0, u, a =>
    let z := u ⟨1, by simp [bernoulliConfoundedDigraph]⟩
    bernoulliExpProb (if z then Real.log 3 else -Real.log 3) a
  | 2, u, a =>
    let z := u ⟨1, by simp [bernoulliConfoundedDigraph]⟩
    let x := u ⟨0, by simp [bernoulliConfoundedDigraph]⟩
    bernoulliExpProb
      (if z then (if x then Real.log 7 else Real.log 3) else (if x then 0 else -Real.log 3)) a

/-- Exact rational weights `1/2`, `3/4`, `1/4`, `7/8`, `1/8` of `bernoulliConfoundedCPT`. -/
lemma bernoulliConfoundedCPT_weights :
    (∀ u a, bernoulliConfoundedCPT 1 u a = 1 / 2) ∧
    (∀ u a, bernoulliConfoundedCPT 0 u a =
      if u ⟨1, by simp [bernoulliConfoundedDigraph]⟩ then
        (if a then 3 / 4 else 1 / 4) else (if a then 1 / 4 else 3 / 4)) ∧
    (∀ u a, bernoulliConfoundedCPT 2 u a =
      if u ⟨1, by simp [bernoulliConfoundedDigraph]⟩ then
        (if u ⟨0, by simp [bernoulliConfoundedDigraph]⟩ then
          (if a then 7 / 8 else 1 / 8) else (if a then 3 / 4 else 1 / 4))
      else (if u ⟨0, by simp [bernoulliConfoundedDigraph]⟩ then
          (if a then 1 / 2 else 1 / 2) else (if a then 1 / 4 else 3 / 4))) := by
  have hlog3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hlog7 : Real.exp (Real.log 7) = 7 := Real.exp_log (by norm_num)
  have hnlog3 : Real.exp (-Real.log 3) = 1 / 3 := by rw [Real.exp_neg, hlog3, one_div]
  refine ⟨?_, ?_, ?_⟩
  · intro u a; dsimp only [bernoulliConfoundedCPT]; cases a <;> simp <;> norm_num
  · intro u a; dsimp only [bernoulliConfoundedCPT]
    cases u ⟨1, by simp [bernoulliConfoundedDigraph]⟩ <;> cases a <;>
      simp [hlog3, hnlog3] <;> norm_num
  · intro u a; dsimp only [bernoulliConfoundedCPT]
    cases u ⟨1, by simp [bernoulliConfoundedDigraph]⟩ <;>
      cases u ⟨0, by simp [bernoulliConfoundedDigraph]⟩ <;>
      cases a <;> simp [hlog3, hlog7, hnlog3] <;> norm_num

/-- `bernoulliConfoundedCPT` is a valid CPT family. -/
theorem isCondProbTableFamily_bernoulliConfoundedCPT :
    IsCondProbTableFamily (α :=
      fun _ ↦ Bool) bernoulliConfoundedDigraph bernoulliConfoundedCPT := by
  intro v u; fin_cases v <;> exact isProbDist_bernoulliExpProb _

/-- Strict joint positivity of `(bernoulliConfoundedDigraph, bernoulliConfoundedCPT)`. -/
theorem bayesianJointDist_bernoulliConfoundedCPT_pos (x : Fin 3 → Bool) :
    0 < bayesianJointDist (α := fun _ ↦ Bool)
      bernoulliConfoundedDigraph bernoulliConfoundedCPT x := by
  rw [bayesianJointDist_apply, Fin.prod_univ_three]
  exact mul_pos (mul_pos (bernoulliExpProb_pos _ _) (bernoulliExpProb_pos _ _))
    (bernoulliExpProb_pos _ _)

private lemma isBackDoorSet_bernoulliConfoundedDigraph :
    bernoulliConfoundedDigraph.IsBackDoorSet {0} {2} {1} := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; rintro z hz ⟨x, hx, hxz⟩
    rw [Set.mem_singleton_iff] at hz hx; subst hz hx
    let f : Fin 3 → ℕ := fun | 1 => 0 | 0 => 1 | 2 => 2
    have hstep : ∀ {a b : Fin 3}, bernoulliConfoundedDigraph.Adj a b → f a < f b := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    have hle : ∀ {a b : Fin 3},
        Relation.ReflTransGen bernoulliConfoundedDigraph.Adj a b → f a ≤ f b := by
      intro a b hab
      induction hab with | refl => exact le_rfl | tail _ h ih => exact ih.trans (hstep h).le
    exact absurd (hle hxz) (by decide)
  · rintro ⟨x, hx, y, hy, w, hw⟩
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    cases w with
    | consFwd h₁ _ => exact h₁.1 rfl
    | consBwd h₁ _ =>
      rcases h₁.2 with ⟨rfl, _⟩ | ⟨_, h20⟩ | ⟨_, h20⟩
      exacts [hw.2.start_notMem rfl, absurd h20 (by decide), absurd h20 (by decide)]

private lemma not_isBackDoorSet_bernoulliConfoundedDigraph_empty :
    ¬ bernoulliConfoundedDigraph.IsBackDoorSet {0} {2} ∅ := by
  intro hbd
  have h10 : (bernoulliConfoundedDigraph.deleteOutEdges {0}).Adj 1 0 :=
    ⟨by decide, .inl ⟨rfl, rfl⟩⟩
  have h12 : (bernoulliConfoundedDigraph.deleteOutEdges {0}).Adj 1 2 :=
    ⟨by decide, .inr (.inl ⟨rfl, rfl⟩)⟩
  exact hbd.2 ⟨0, rfl, 2, rfl, .consBwd h10 (.consFwd h12 .nil), ⟨by simp, by simp, by simp⟩⟩

/-- **Exponential-Family Confounded Causal-Space Witness**: on `1 → 0`, `1 → 2`, `0 → 2` with
logistic exponential-family CPTs built from `bernoulliExpProb`, establishes nontriviality,
strict separation from `CausalSpace.ofObs`, back-door admissibility of `{1}` vs `∅`, exact
`interveneObs` identification (`= 11 / 16`), and confounding bias without `{1}` (`25 / 32`). -/
private theorem bernoulliConfounded_expFamBackdoor_witness :
    bernoulliConfoundedDigraph ≠ ⊥ ∧ bernoulliConfoundedDigraph.IsAcyclic ∧
    IsCondProbTableFamily (α := fun _ ↦ Bool) bernoulliConfoundedDigraph bernoulliConfoundedCPT ∧
    (∀ x, 0 < bayesianJointDist (α := fun _ ↦ Bool)
      bernoulliConfoundedDigraph bernoulliConfoundedCPT x) ∧
    dagCausalSpace isAcyclic_bernoulliConfoundedDigraph
        isCondProbTableFamily_bernoulliConfoundedCPT ≠
      CausalSpace.ofObs (dagCausalSpace isAcyclic_bernoulliConfoundedDigraph
        isCondProbTableFamily_bernoulliConfoundedCPT).obs ∧
    bernoulliConfoundedDigraph.IsBackDoorSet {0} {2} {1} ∧
    ¬ bernoulliConfoundedDigraph.IsBackDoorSet {0} {2} ∅ ∧
    ((dagCausalSpace isAcyclic_bernoulliConfoundedDigraph
        isCondProbTableFamily_bernoulliConfoundedCPT).interveneObs {0}
      (@Measure.dirac _ (cylinderEvents {0}) (fun _ : Fin 3 ↦ true))).real
      {x : Fin 3 → Bool | x 2 = true} = 11 / 16 ∧
    (∑ z : (({1} : Set (Fin 3)) → Bool),
      ((dagCausalSpace isAcyclic_bernoulliConfoundedDigraph
          isCondProbTableFamily_bernoulliConfoundedCPT).obs)[{x : Fin 3 → Bool | x 2 = true} |
        {x : Fin 3 → Bool | ∀ v ∈ insert (0 : Fin 3) ({1} : Set (Fin 3)),
          x v = backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true {1} z v}].toReal *
      (dagCausalSpace isAcyclic_bernoulliConfoundedDigraph
          isCondProbTableFamily_bernoulliConfoundedCPT).obs.real
        {x : Fin 3 → Bool | ∀ v ∈ ({1} : Set (Fin 3)),
          x v = backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true {1} z v}) = 11 / 16 ∧
    (∑ z : ((∅ : Set (Fin 3)) → Bool),
      ((dagCausalSpace isAcyclic_bernoulliConfoundedDigraph
          isCondProbTableFamily_bernoulliConfoundedCPT).obs)[{x : Fin 3 → Bool | x 2 = true} |
        {x : Fin 3 → Bool | ∀ v ∈ insert (0 : Fin 3) (∅ : Set (Fin 3)),
          x v = backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true ∅ z v}].toReal *
      (dagCausalSpace isAcyclic_bernoulliConfoundedDigraph
          isCondProbTableFamily_bernoulliConfoundedCPT).obs.real
        {x : Fin 3 → Bool | ∀ v ∈ (∅ : Set (Fin 3)),
          x v = backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true ∅ z v}) = 25 / 32 ∧
    (11 / 16 : ℝ) ≠ 25 / 32 := by
  classical
  have hD := isAcyclic_bernoulliConfoundedDigraph
  have hK := isCondProbTableFamily_bernoulliConfoundedCPT
  have hpos := bayesianJointDist_bernoulliConfoundedCPT_pos
  set C := dagCausalSpace hD hK; set ω : Fin 3 → Bool := fun _ ↦ true
  obtain ⟨hw1, hw0, hw2⟩ := bernoulliConfoundedCPT_weights
  have hdo : (C.interveneObs {0} (@Measure.dirac _ (cylinderEvents {0}) ω)).real
      {x : Fin 3 → Bool | x 2 = true} = 11 / 16 := by
    have hset : {x : Fin 3 → Bool | x 2 = true} =
        {x : Fin 3 → Bool | ∀ v ∈ ({2} : Set (Fin 3)), x v = ω v} := by ext x; simp [ω]
    rw [hset, dagCausalSpace_interveneObs_cylinder hD hK 0 true ω rfl {2} ω]
    simp only [cylinderMarginal_fin_three_set, interventionalJointDist_apply,
      bayesianJointDist_apply, Fin.prod_univ_three, finThreeBoolEquiv_apply,
      Set.mem_singleton_iff, Fintype.sum_bool]
    have h0t : ∀ u, interveneCPT (α := fun _ ↦ Bool)
        bernoulliConfoundedDigraph bernoulliConfoundedCPT 0 true 0 u true = 1 :=
      fun u ↦ interveneCPT_self_apply (α := fun _ ↦ Bool) _ _ _ _ u
    have h0f : ∀ u, interveneCPT (α := fun _ ↦ Bool)
        bernoulliConfoundedDigraph bernoulliConfoundedCPT 0 true 0 u false = 0 :=
      fun u ↦ interveneCPT_self_of_ne (α := fun _ ↦ Bool) _ _ _ Bool.false_ne_true u
    have h1 : ∀ u a, interveneCPT (α := fun _ ↦ Bool)
        bernoulliConfoundedDigraph bernoulliConfoundedCPT 0 true 1 u a = 1 / 2 := fun u a ↦ by
      rw [interveneCPT_of_ne (α := fun _ ↦ Bool) _ _ (by decide)]; exact hw1 _ a
    have h2 : ∀ u a, interveneCPT (α := fun _ ↦ Bool)
        bernoulliConfoundedDigraph bernoulliConfoundedCPT 0 true 2 u a =
        bernoulliConfoundedCPT 2 (fun w ↦ u ⟨w.1, Digraph.mem_inNeighborSet_iff.mpr
          ⟨by decide, Digraph.mem_inNeighborSet_iff.mp w.2⟩⟩) a :=
      fun u a ↦ interveneCPT_of_ne (α := fun _ ↦ Bool) _ _ (by decide) true u a
    simp only [h0t, h0f, h1, h2, hw2, ω]; norm_num
  have hbd_sum : (∑ z : (({1} : Set (Fin 3)) → Bool),
      (C.obs)[{x : Fin 3 → Bool | x 2 = true} |
        {x : Fin 3 → Bool | ∀ v ∈ insert (0 : Fin 3) ({1} : Set (Fin 3)),
          x v = backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true {1} z v}].toReal *
      C.obs.real {x : Fin 3 → Bool | ∀ v ∈ ({1} : Set (Fin 3)),
        x v = backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true {1} z v}) = 11 / 16 := by
    rw [← backdoorConfig_identifies_interveneObs hD hK hpos (by decide : (0 : Fin 3) ≠ 2)
      isBackDoorSet_bernoulliConfoundedDigraph (by decide : (2 : Fin 3) ∉ ({1} : Set (Fin 3)))
      true true ω rfl]; exact hdo
  have hobs_y : C.obs.real {x : Fin 3 → Bool | x 2 = true} = 37 / 64 := by
    have hset : {x : Fin 3 → Bool | x 2 = true} =
        {x : Fin 3 → Bool | ∀ v ∈ ({2} : Set (Fin 3)), x v = ω v} := by ext x; simp [ω]
    rw [hset, dagCausalSpace_obs_cylinder hD hK {2} ω]
    simp only [cylinderMarginal_fin_three_set, bayesianJointDist_apply, Fin.prod_univ_three,
      finThreeBoolEquiv_apply, Set.mem_singleton_iff, Fintype.sum_bool, hw0, hw1, hw2, ω]; norm_num
  have hnot_ofObs : C ≠ CausalSpace.ofObs C.obs := by
    intro heq
    have hker := congrArg (fun cs : CausalSpace (fun _ : Fin 3 ↦ Bool) ↦
      (cs.kernel {0} ω).real {x : Fin 3 → Bool | x 2 = true}) heq
    have hlhs : (C.kernel {0} ω).real {x : Fin 3 → Bool | x 2 = true} = 11 / 16 := by
      rwa [← CausalSpace.interveneObs_dirac C {0} ω]
    have hpre : patchConfig {0} ω ⁻¹' {x : Fin 3 → Bool | x 2 = true} =
        {x : Fin 3 → Bool | x 2 = true} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [patchConfig_of_notMem ω x (by decide : (2 : Fin 3) ∉ ({0} : Set (Fin 3)))]
    have hmeas_y : MeasurableSet {x : Fin 3 → Bool | x 2 = true} := by
      rw [show {x : Fin 3 → Bool | x 2 = true} = (fun x ↦ x 2) ⁻¹' {true} by ext; simp]
      exact (measurable_pi_apply (2 : Fin 3)) (MeasurableSet.of_discrete (s := ({true} : Set Bool)))
    have hrhs : ((CausalSpace.ofObs C.obs).kernel {0} ω).real {x : Fin 3 → Bool | x 2 = true} =
        37 / 64 := by
      rw [CausalSpace.ofObs_kernel_apply, Measure.real,
        Measure.map_apply (measurable_patchConfig_right_local {0} ω) hmeas_y, hpre, ← Measure.real,
        hobs_y]
    rw [hlhs, hrhs] at hker; norm_num at hker
  have hnaive : (∑ z : ((∅ : Set (Fin 3)) → Bool),
      (C.obs)[{x : Fin 3 → Bool | x 2 = true} |
        {x : Fin 3 → Bool | ∀ v ∈ insert (0 : Fin 3) (∅ : Set (Fin 3)),
          x v = backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true ∅ z v}].toReal *
      C.obs.real {x : Fin 3 → Bool | ∀ v ∈ (∅ : Set (Fin 3)),
        x v = backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true ∅ z v}) = 25 / 32 := by
    rw [backdoorConfig_identifies_interveneObs_eq_cylinderMarginal hD hK
      (by decide : (0 : Fin 3) ≠ 2) true true]
    have huniq : Unique ((∅ : Set (Fin 3)) → Bool) :=
      ⟨⟨fun w ↦ absurd w.2 (Set.notMem_empty _)⟩,
        fun _ ↦ funext fun w ↦ absurd w.2 (Set.notMem_empty _)⟩
    rw [Fintype.sum_unique]
    simp only [cylinderMarginal_fin_three_set, bayesianJointDist_apply, Fin.prod_univ_three,
      finThreeBoolEquiv_apply, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
      Fintype.sum_bool, backdoorConfig_self_left, hw0, hw1, hw2]; norm_num
  exact ⟨bernoulliConfoundedDigraph_ne_bot, hD, hK, hpos, hnot_ofObs,
    isBackDoorSet_bernoulliConfoundedDigraph, not_isBackDoorSet_bernoulliConfoundedDigraph_empty,
    hdo, hbd_sum, hnaive, by norm_num⟩

end ExponentialFamilyWitness

end PaperLib.Statistics.ExpFamCausalSiloInterop

end
