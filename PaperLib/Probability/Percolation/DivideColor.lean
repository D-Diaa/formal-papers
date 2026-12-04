module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Probability.Percolation.GraphPercolation

import PaperLib.Probability.Percolation.TreeCriticalProb
import Mathlib.MeasureTheory.Constructions.Cylinders
import TauCeti.Probability.Independence.InfinitePi

/-!
# Divide-and-Color Percolation on Countable Graphs and Trees

Formalizes Häggström's Divide-and-Color (DaC) percolation model on any countable simple graph `G`
with measurable color space `C`, color marginal `ν`, and bond parameter `p : unitInterval`:
1. Canonical measurable cluster representatives (`SimpleGraph.bondClusterRep`), full DaC coloring
   law `SimpleGraph.dacMeasure`, vertex-pinned DaC law `SimpleGraph.dacPinnedMeasure`, and
   monochromatic color clusters `SimpleGraph.dacColorCluster`.
2. Representative-choice invariance (`SimpleGraph.dacMeasure_eq_of_clusterChoice`,
   `SimpleGraph.dacPinnedMeasure_eq_of_clusterChoice`) and root-color conditioning factorization
   (`SimpleGraph.dacMeasure_inter_eval_eq`).
3. Rooted-tree exploration coupling (`SimpleGraph.IsTree.dacPinnedMeasure_infColorCluster_eq`,
   `SimpleGraph.IsTree.dacMeasure_real_infColorCluster_eq`) identifying the monochromatic color
   cluster at `o` under `dacPinnedMeasure` with the open cluster of Bernoulli bond percolation at
   effective parameter $\tilde{p} = 1 - (1 - p)(1 - \nu(\{c\}))$, yielding Häggström's
   Propositions 2.7 and 2.8 (`SimpleGraph.IsTree.dacMeasure_exists_infColorCluster_pos_iff`),
   same-color-as-root cluster law (`SimpleGraph.IsTree.dacMeasure_infSameAsRoot_eq`), and a
   sharpness counterexample when $\nu(\{c\}) = 0$.

## Main declarations

- `SimpleGraph.bondClusterRep`, `SimpleGraph.dacColoring`, `SimpleGraph.dacMeasure`,
  `SimpleGraph.dacPinnedColoring`, `SimpleGraph.dacPinnedMeasure`, `SimpleGraph.dacColorCluster`,
  `SimpleGraph.dacEffProb`: core Divide-and-Color definitions and effective parameter.
- `SimpleGraph.dacMeasure_eq_of_clusterChoice`,
  `SimpleGraph.dacPinnedMeasure_eq_of_clusterChoice`: invariance of the DaC law under any
  measurable cluster-representative selection.
- `SimpleGraph.dacMeasure_inter_eval_eq`: exact root-color conditioning factorization
  `(G.dacMeasure p ν) (A ∩ {col | col v₀ = c}) = ν {c} * (G.dacPinnedMeasure p ν v₀ c) A`.
- `SimpleGraph.IsTree.dacPinnedMeasure_infColorCluster_eq`,
  `SimpleGraph.IsTree.dacMeasure_real_infColorCluster_eq`: rooted-tree percolation reduction.
- `SimpleGraph.IsTree.dacMeasure_exists_infColorCluster_pos_iff`,
  `SimpleGraph.IsTree.dacPinnedMeasure_infColorCluster_pos_iff`,
  `SimpleGraph.IsTree.dacMeasure_infSameAsRoot_eq`: Häggström's tree phase-transition criterion
  for fixed colors and same-color-as-root clusters.
- `SimpleGraph.exists_dacMeasure_infColorCluster_zero_of_measure_singleton_zero`: sharpness witness
  showing `0 < ν.real {c}` cannot be dropped.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace SimpleGraph

section ClusterRep

variable {V : Type*}

/-- Canonical cluster representative for `v` in `(G.bondOpenGraph ω)` on a countable vertex type,
selecting the vertex in `G.bondCluster ω v` minimizing the `Encodable.ofCountable V` index. -/
noncomputable def bondClusterRep [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    V := by
  classical
  let enc : Encodable V := Encodable.ofCountable V
  have hne : (enc.encode '' G.bondCluster ω v).Nonempty :=
    ⟨enc.encode v, v, G.self_mem_bondCluster ω v, rfl⟩
  exact Classical.choose (Nat.sInf_mem hne)

/-- The canonical representative `G.bondClusterRep ω v` always belongs to `G.bondCluster ω v`. -/
theorem bondClusterRep_mem_bondCluster [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (v : V) : G.bondClusterRep ω v ∈ G.bondCluster ω v := by
  classical
  have hne : ((Encodable.ofCountable V).encode '' G.bondCluster ω v).Nonempty :=
    ⟨(Encodable.ofCountable V).encode v, v, G.self_mem_bondCluster ω v, rfl⟩
  exact (Classical.choose_spec (Nat.sInf_mem hne)).1

private lemma bondClusterRep_encode_eq_sInf [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (v : V) :
    (Encodable.ofCountable V).encode (G.bondClusterRep ω v) =
      sInf ((Encodable.ofCountable V).encode '' G.bondCluster ω v) := by
  classical
  have hne : ((Encodable.ofCountable V).encode '' G.bondCluster ω v).Nonempty :=
    ⟨(Encodable.ofCountable V).encode v, v, G.self_mem_bondCluster ω v, rfl⟩
  exact (Classical.choose_spec (Nat.sInf_mem hne)).2

private lemma bondCluster_eq_of_mem {G : SimpleGraph V} {ω : G.edgeSet → Bool} {u v : V}
    (huv : u ∈ G.bondCluster ω v) : G.bondCluster ω u = G.bondCluster ω v := by
  ext w
  rw [G.mem_bondCluster, G.mem_bondCluster]
  have hvu : (G.bondOpenGraph ω).Reachable v u := (G.mem_bondCluster ω v u).mp huv
  exact ⟨fun huw ↦ hvu.trans huw, fun hvw ↦ hvu.symm.trans hvw⟩

/-- Two vertices in the same open bond cluster share the same canonical representative. -/
theorem bondClusterRep_eq_of_mem_bondCluster [Countable V] {G : SimpleGraph V}
    {ω : G.edgeSet → Bool} {u v : V} (huv : u ∈ G.bondCluster ω v) :
    G.bondClusterRep ω u = G.bondClusterRep ω v := by
  apply (Encodable.ofCountable V).encode_injective
  rw [bondClusterRep_encode_eq_sInf, bondClusterRep_encode_eq_sInf, bondCluster_eq_of_mem huv]

/-- Two vertices have equal canonical representatives iff they belong to the same open bond
cluster. -/
@[simp]
theorem bondClusterRep_eq_iff [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool) (u v : V) :
    G.bondClusterRep ω u = G.bondClusterRep ω v ↔ u ∈ G.bondCluster ω v := by
  refine ⟨fun h ↦ ?_, fun h ↦ G.bondClusterRep_eq_of_mem_bondCluster h⟩
  have hu := G.bondClusterRep_mem_bondCluster ω u
  have hv := G.bondClusterRep_mem_bondCluster ω v
  rw [h] at hu
  rw [G.mem_bondCluster] at hu hv ⊢
  exact hv.trans hu.symm

/-- Canonical cluster representative selection is idempotent. -/
@[simp]
theorem bondClusterRep_idempotent [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    G.bondClusterRep ω (G.bondClusterRep ω v) = G.bondClusterRep ω v :=
  G.bondClusterRep_eq_of_mem_bondCluster (G.bondClusterRep_mem_bondCluster ω v)

private lemma bondClusterRep_eq_iff_conn [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (v u : V) :
    G.bondClusterRep ω v = u ↔
      ω ∈ G.bondConnEvent v u ∧
        ∀ w : V, (Encodable.ofCountable V).encode w < (Encodable.ofCountable V).encode u →
          ω ∉ G.bondConnEvent v w := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hmin⟩ ↦ ?_⟩
  · subst h
    refine ⟨(G.mem_bondConnEvent _ _ _).mpr
      ((G.mem_bondCluster _ _ _).mp (G.bondClusterRep_mem_bondCluster ω v)), fun w hw ↦ ?_⟩
    rw [G.mem_bondConnEvent, ← G.mem_bondCluster]
    intro hmem
    have hs : sInf ((Encodable.ofCountable V).encode '' G.bondCluster ω v) ≤
        (Encodable.ofCountable V).encode w :=
      Nat.sInf_le ⟨w, hmem, rfl⟩
    rw [← bondClusterRep_encode_eq_sInf] at hs
    omega
  · apply (Encodable.ofCountable V).encode_injective
    rw [bondClusterRep_encode_eq_sInf]
    refine le_antisymm ?_ ?_
    · exact Nat.sInf_le ⟨u, (G.mem_bondCluster _ _ _).mpr ((G.mem_bondConnEvent _ _ _).mp hu), rfl⟩
    · refine le_csInf ⟨(Encodable.ofCountable V).encode v, v, G.self_mem_bondCluster ω v, rfl⟩ ?_
      rintro n ⟨w, hw, rfl⟩
      by_contra hlt
      push Not at hlt
      exact hmin w hlt ((G.mem_bondConnEvent _ _ _).mpr ((G.mem_bondCluster _ _ _).mp hw))

/-- The event `{ω | G.bondClusterRep ω v = u}` is measurable for the product σ-algebra on bond
configurations. -/
theorem measurableSet_bondClusterRep_eq [Countable V] (G : SimpleGraph V) (v u : V) :
    MeasurableSet {ω : G.edgeSet → Bool | G.bondClusterRep ω v = u} := by
  have heq : {ω : G.edgeSet → Bool | G.bondClusterRep ω v = u} =
      G.bondConnEvent v u ∩ ⋂ w : {w : V // (Encodable.ofCountable V).encode w <
        (Encodable.ofCountable V).encode u}, (G.bondConnEvent v w.1)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Subtype.forall]
    exact G.bondClusterRep_eq_iff_conn ω v u
  rw [heq]
  exact (G.measurableSet_bondConnEvent v u).inter
    (MeasurableSet.iInter fun w ↦ (G.measurableSet_bondConnEvent v w.1).compl)

end ClusterRep

section DacColoring

variable {V : Type*} {C : Type*}

/-- Divide-and-Color vertex coloring induced by bond configuration `ω` and independent color
assignments `η : V → C`, evaluated at the canonical representative `G.bondClusterRep ω v`. -/
noncomputable def dacColoring [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool) (η : V → C)
    (v : V) : C :=
  η (G.bondClusterRep ω v)

/-- Definitional unfolding of `SimpleGraph.dacColoring`. -/
theorem dacColoring_def [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool) (η : V → C) :
    G.dacColoring ω η = fun v ↦ η (G.bondClusterRep ω v) := by
  unfold dacColoring; rfl

/-- Pointwise evaluation of `SimpleGraph.dacColoring`. -/
@[simp]
theorem dacColoring_apply [Countable V] (G : SimpleGraph V) (ω : G.edgeSet → Bool) (η : V → C)
    (v : V) : G.dacColoring ω η v = η (G.bondClusterRep ω v) := by
  unfold dacColoring; rfl

/-- Root-pinned Divide-and-Color coloring fixing the open bond cluster of `v₀` to color `c` and
coloring every other bond cluster independently from `η`. -/
noncomputable def dacPinnedColoring [Countable V] (G : SimpleGraph V) (v₀ : V) (c : C)
    (ω : G.edgeSet → Bool) (η : V → C) (v : V) : C := by
  classical
  exact if G.bondClusterRep ω v = G.bondClusterRep ω v₀ then c else η (G.bondClusterRep ω v)

/-- Definitional unfolding of `SimpleGraph.dacPinnedColoring`. -/
theorem dacPinnedColoring_def [Countable V] (G : SimpleGraph V) (v₀ : V) (c : C)
    (ω : G.edgeSet → Bool) (η : V → C) (v : V) :
    G.dacPinnedColoring v₀ c ω η v =
      @ite C (G.bondClusterRep ω v = G.bondClusterRep ω v₀) (Classical.propDecidable _)
        c (η (G.bondClusterRep ω v)) := by
  unfold dacPinnedColoring; rfl

/-- At the pinned vertex `v₀`, `SimpleGraph.dacPinnedColoring` always assigns color `c`. -/
@[simp]
theorem dacPinnedColoring_root [Countable V] (G : SimpleGraph V) (v₀ : V) (c : C)
    (ω : G.edgeSet → Bool) (η : V → C) :
    G.dacPinnedColoring v₀ c ω η v₀ = c := by
  classical simp [dacPinnedColoring_def]

/-- Monochromatic DaC connected component of color `c` containing vertex `v` in coloring `col`. -/
noncomputable def dacColorCluster (G : SimpleGraph V) (col : V → C) (c : C) (v : V) : Set V := by
  classical
  exact G.siteCluster (fun u ↦ decide (col u = c)) v

/-- Membership in `SimpleGraph.dacColorCluster` holds iff there is a walk in `G` from `v` to `u`
along vertices all colored `c`. -/
theorem mem_dacColorCluster_iff (G : SimpleGraph V) (col : V → C) (c : C) (v u : V) :
    u ∈ G.dacColorCluster col c v ↔ ∃ w : G.Walk v u, ∀ z ∈ w.support, col z = c := by
  classical
  unfold dacColorCluster
  simp [G.mem_siteCluster_iff_exists_walk]

/-- Bridge identifying `SimpleGraph.dacColorCluster` with `SimpleGraph.siteCluster` under a
`DecidableEq C` instance. -/
theorem dacColorCluster_eq_siteCluster [DecidableEq C] (G : SimpleGraph V) (col : V → C) (c : C)
    (v : V) :
    G.dacColorCluster col c v = G.siteCluster (fun u ↦ decide (col u = c)) v := by
  classical
  ext u
  simp [mem_dacColorCluster_iff, G.mem_siteCluster_iff_exists_walk]

end DacColoring

section DacMeasure

variable {V : Type*} {C : Type*} [MeasurableSpace C]

private lemma measurable_repColoring [Countable V] {G : SimpleGraph V}
    (rep : (G.edgeSet → Bool) → V → V)
    (hmeas : ∀ v u : V, MeasurableSet {ω : G.edgeSet → Bool | rep ω v = u}) :
    Measurable (fun q : (G.edgeSet → Bool) × (V → C) ↦ fun v : V ↦ q.2 (rep q.1 v)) := by
  refine measurable_pi_iff.mpr fun v ↦ ?_
  intro s hs
  have hpre : (fun q : (G.edgeSet → Bool) × (V → C) ↦ q.2 (rep q.1 v)) ⁻¹' s =
      ⋃ u : V, {ω : G.edgeSet → Bool | rep ω v = u} ×ˢ {η : V → C | η u ∈ s} := by
    ext ⟨ω, η⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨rep ω v, rfl, h⟩, fun ⟨u, hu, h⟩ ↦ hu ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun u ↦ (hmeas v u).prod ((measurable_pi_apply u) hs)

/-- `SimpleGraph.dacColoring` is jointly measurable on `(G.edgeSet → Bool) × (V → C)`. -/
theorem measurable_dacColoring [Countable V] (G : SimpleGraph V) :
    Measurable (fun q : (G.edgeSet → Bool) × (V → C) ↦ G.dacColoring q.1 q.2) := by
  have heq : (fun q : (G.edgeSet → Bool) × (V → C) ↦ G.dacColoring q.1 q.2) =
      fun q v ↦ q.2 (G.bondClusterRep q.1 v) := by
    ext q v; exact G.dacColoring_apply q.1 q.2 v
  rw [heq]
  exact measurable_repColoring G.bondClusterRep G.measurableSet_bondClusterRep_eq

/-- Häggström's Divide-and-Color (DaC) probability measure on `V → C` for Bernoulli bond parameter
`p : unitInterval` and cluster color distribution `ν : Measure C`. -/
noncomputable def dacMeasure [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (ν : Measure C) : Measure (V → C) :=
  ((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map
    (fun q ↦ G.dacColoring q.1 q.2)

/-- Definitional unfolding of `SimpleGraph.dacMeasure`. -/
theorem dacMeasure_def [Countable V] (G : SimpleGraph V) (p : unitInterval) (ν : Measure C) :
    G.dacMeasure p ν =
      ((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map
        (fun q ↦ G.dacColoring q.1 q.2) := by
  unfold dacMeasure; rfl

/-- When `ν` is a probability measure, `SimpleGraph.dacMeasure G p ν` is a probability measure. -/
instance instIsProbabilityMeasureDacMeasure [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (G.dacMeasure p ν) := by
  rw [dacMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff G.measurable_dacColoring.aemeasurable).mpr
    inferInstance

private lemma measurable_repPinnedColoring [Countable V] (G : SimpleGraph V) (v₀ : V) (c : C)
    (rep : (G.edgeSet → Bool) → V → V)
    (hmeas : ∀ v u : V, MeasurableSet {ω : G.edgeSet → Bool | rep ω v = u}) :
    Measurable (fun q : (G.edgeSet → Bool) × (V → C) ↦
      fun v : V ↦ @ite C (v ∈ G.bondCluster q.1 v₀) (Classical.propDecidable _)
        c (q.2 (rep q.1 v))) := by
  classical
  refine measurable_pi_iff.mpr fun v ↦ ?_
  intro s hs
  have hpre : (fun q : (G.edgeSet → Bool) × (V → C) ↦
      if v ∈ G.bondCluster q.1 v₀ then c else q.2 (rep q.1 v)) ⁻¹' s =
      ((G.bondConnEvent v₀ v ×ˢ Set.univ) ∩
        (if c ∈ s then Set.univ else ∅)) ∪
      ((G.bondConnEvent v₀ v)ᶜ ×ˢ Set.univ ∩
        ⋃ u : V, {ω : G.edgeSet → Bool | rep ω v = u} ×ˢ {η : V → C | η u ∈ s}) := by
    ext ⟨ω, η⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, G.mem_bondConnEvent,
      ← G.mem_bondCluster]
    by_cases hv : v ∈ G.bondCluster ω v₀
    · simp only [hv, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      by_cases hc : c ∈ s <;> simp [hc]
    · simp only [hv, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
      exact ⟨fun h ↦ ⟨rep ω v, rfl, h⟩, fun ⟨u, hu, h⟩ ↦ hu ▸ h⟩
  rw [hpre]
  have hc_meas : MeasurableSet (if c ∈ s then (Set.univ : Set ((G.edgeSet → Bool) × (V → C)))
      else ∅) := by
    split_ifs <;> simp
  exact (((G.measurableSet_bondConnEvent v₀ v).prod MeasurableSet.univ).inter hc_meas).union
    (((G.measurableSet_bondConnEvent v₀ v).compl.prod MeasurableSet.univ).inter
      (MeasurableSet.iUnion fun u ↦ (hmeas v u).prod ((measurable_pi_apply u) hs)))

/-- `SimpleGraph.dacPinnedColoring` is jointly measurable on `(G.edgeSet → Bool) × (V → C)`. -/
theorem measurable_dacPinnedColoring [Countable V] (G : SimpleGraph V) (v₀ : V) (c : C) :
    Measurable (fun q : (G.edgeSet → Bool) × (V → C) ↦ G.dacPinnedColoring v₀ c q.1 q.2) := by
  have heq : (fun q : (G.edgeSet → Bool) × (V → C) ↦ G.dacPinnedColoring v₀ c q.1 q.2) =
      fun q v ↦ @ite C (v ∈ G.bondCluster q.1 v₀) (Classical.propDecidable _)
        c (q.2 (G.bondClusterRep q.1 v)) := by
    ext ⟨ω, η⟩ v
    classical simp [dacPinnedColoring_def, G.bondClusterRep_eq_iff]
  rw [heq]
  exact measurable_repPinnedColoring G v₀ c G.bondClusterRep G.measurableSet_bondClusterRep_eq

/-- Vertex-pinned Divide-and-Color measure where the bond cluster of `v₀` has fixed color `c`
and all other bond clusters are colored independently from `ν`. -/
noncomputable def dacPinnedMeasure [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (ν : Measure C) (v₀ : V) (c : C) : Measure (V → C) :=
  ((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map
    (fun q ↦ G.dacPinnedColoring v₀ c q.1 q.2)

/-- Definitional unfolding of `SimpleGraph.dacPinnedMeasure`. -/
theorem dacPinnedMeasure_def [Countable V] (G : SimpleGraph V) (p : unitInterval) (ν : Measure C)
    (v₀ : V) (c : C) :
    G.dacPinnedMeasure p ν v₀ c =
      ((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map
        (fun q ↦ G.dacPinnedColoring v₀ c q.1 q.2) := by
  unfold dacPinnedMeasure; rfl

/-- When `ν` is a probability measure, `SimpleGraph.dacPinnedMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDacPinnedMeasure [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (ν : Measure C) [IsProbabilityMeasure ν] (v₀ : V) (c : C) :
    IsProbabilityMeasure (G.dacPinnedMeasure p ν v₀ c) := by
  rw [dacPinnedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (G.measurable_dacPinnedColoring v₀ c).aemeasurable).mpr inferInstance

private noncomputable def colorIndicator (c : C) (col : V → C) (u : V) : Bool := by
  classical
  exact decide (col u = c)

omit [MeasurableSpace C] in
private lemma colorIndicator_eq_true (c : C) (col : V → C) (u : V) :
    colorIndicator c col u = true ↔ col u = c := by
  unfold colorIndicator
  simp

private lemma measurable_colorIndicator [MeasurableSingletonClass C] (c : C) :
    Measurable (colorIndicator (V := V) c) := by
  classical
  refine measurable_pi_iff.mpr fun u ↦ ?_
  intro s _
  have hpre : (fun col : V → C ↦ colorIndicator c col u) ⁻¹' s =
      (if true ∈ s then (fun col : V → C ↦ col u) ⁻¹' {c} else ∅) ∪
      (if false ∈ s then ((fun col : V → C ↦ col u) ⁻¹' {c})ᶜ else ∅) := by
    ext col
    simp only [colorIndicator, Set.mem_preimage, Set.mem_union]
    by_cases huc : col u = c
    · simp only [huc, decide_true]
      split_ifs <;> simp_all
    · simp only [huc, decide_false]
      split_ifs <;> simp_all
  rw [hpre]
  have hm : MeasurableSet ((fun col : V → C ↦ col u) ⁻¹' {c}) :=
    (measurable_pi_apply u) (measurableSet_singleton c)
  refine MeasurableSet.union ?_ ?_
  · split_ifs <;> simp [hm]
  · split_ifs <;> simp [hm.compl]

/-- For a countable graph and measurable singleton `{c}`, the event
`{col | (G.dacColorCluster col c v).Infinite}` is measurable. -/
theorem measurableSet_dacColorCluster_infinite [Countable V] [MeasurableSingletonClass C]
    (G : SimpleGraph V) (c : C) (v : V) :
    MeasurableSet {col : V → C | (G.dacColorCluster col c v).Infinite} := by
  have heq : {col : V → C | (G.dacColorCluster col c v).Infinite} =
      (colorIndicator c) ⁻¹' G.siteInfClusterEvent v := by
    ext col
    have hcl : G.dacColorCluster col c v = G.siteCluster (colorIndicator c col) v := by
      ext u
      simp [mem_dacColorCluster_iff, G.mem_siteCluster_iff_exists_walk, colorIndicator_eq_true]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, G.mem_siteInfClusterEvent, hcl]
  rw [heq]
  exact (measurable_colorIndicator c) (G.measurableSet_siteInfClusterEvent v)

/-- For a countable graph and measurable singleton `{c}`, the event that some monochromatic DaC
cluster of color `c` is infinite is measurable. -/
theorem measurableSet_exists_dacColorCluster_infinite [Countable V] [MeasurableSingletonClass C]
    (G : SimpleGraph V) (c : C) :
    MeasurableSet {col : V → C | ∃ v : V, (G.dacColorCluster col c v).Infinite} := by
  have heq : {col : V → C | ∃ v : V, (G.dacColorCluster col c v).Infinite} =
      ⋃ v : V, {col : V → C | (G.dacColorCluster col c v).Infinite} := by ext col; simp
  rw [heq]
  exact MeasurableSet.iUnion fun v ↦ G.measurableSet_dacColorCluster_infinite c v

end DacMeasure

section RepInvariance

variable {V : Type*} {C : Type*} [MeasurableSpace C]

private lemma infinitePi_restrict_finset_map {ι : Type*} (ν : Measure C) [IsProbabilityMeasure ν]
    (R : Finset ι) :
    (Measure.infinitePi (fun _ : ι ↦ ν)).map (fun (η : ι → C) (r : R) ↦ η r.1) =
      Measure.infinitePi (fun _ : R ↦ ν) := by
  simpa using Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι ↦ ν)
    (f := (Subtype.val : R → ι)) Subtype.val_injective

private lemma cylinder_rep_pushforward_eq [Countable V] (G : SimpleGraph V) (ν : Measure C)
    [IsProbabilityMeasure ν] (ω : G.edgeSet → Bool) (rep : (G.edgeSet → Bool) → V → V)
    (hequiv : ∀ (ω : G.edgeSet → Bool) (u v : V), rep ω u = rep ω v ↔ u ∈ G.bondCluster ω v)
    (s : Finset V) (S : Set (∀ _ : s, C)) :
    (Measure.infinitePi (fun _ : V ↦ ν)).map (fun (η : V → C) (i : s) ↦ η (rep ω i.1)) S =
      (Measure.infinitePi (fun _ : V ↦ ν)).map
        (fun (η : V → C) (i : s) ↦ η (G.bondClusterRep ω i.1)) S := by
  classical
  let νinf := Measure.infinitePi (fun _ : V ↦ ν)
  let R₁ : Finset V := s.image (G.bondClusterRep ω)
  let R₂ : Finset V := s.image (rep ω)
  have h12 : ∀ r₁ : R₁, ∃! r₂ : R₂, ∃ i ∈ s, G.bondClusterRep ω i = r₁.1 ∧ rep ω i = r₂.1 := by
    intro ⟨r₁, hr₁⟩
    obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp hr₁
    refine ⟨⟨rep ω i, Finset.mem_image.mpr ⟨i, his, rfl⟩⟩, ⟨i, his, rfl, rfl⟩, ?_⟩
    rintro ⟨r₂, _⟩ ⟨j, _, hj1, hj2⟩
    have hij_rep : rep ω j = rep ω i :=
      (hequiv ω j i).mpr ((G.bondClusterRep_eq_iff ω j i).mp hj1)
    exact Subtype.ext (hj2.symm.trans hij_rep)
  have h21 : ∀ r₂ : R₂, ∃! r₁ : R₁, ∃ i ∈ s, G.bondClusterRep ω i = r₁.1 ∧ rep ω i = r₂.1 := by
    intro ⟨r₂, hr₂⟩
    obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp hr₂
    refine ⟨⟨G.bondClusterRep ω i, Finset.mem_image.mpr ⟨i, his, rfl⟩⟩, ⟨i, his, rfl, rfl⟩, ?_⟩
    rintro ⟨r₁, _⟩ ⟨j, _, hj1, hj2⟩
    have hij : G.bondClusterRep ω j = G.bondClusterRep ω i :=
      (G.bondClusterRep_eq_iff ω j i).mpr ((hequiv ω j i).mp hj2)
    exact Subtype.ext (hj1.symm.trans hij)
  let e : R₁ ≃ R₂ := {
    toFun := fun r₁ ↦ Classical.choose (h12 r₁)
    invFun := fun r₂ ↦ Classical.choose (h21 r₂)
    left_inv := fun r₁ ↦ by
      obtain ⟨i, his, hi1, hi2⟩ := (Classical.choose_spec (h12 r₁)).1
      exact ((Classical.choose_spec (h21 (Classical.choose (h12 r₁)))).2 r₁
        ⟨i, his, hi1, hi2⟩).symm
    right_inv := fun r₂ ↦ by
      obtain ⟨i, his, hi1, hi2⟩ := (Classical.choose_spec (h21 r₂)).1
      exact ((Classical.choose_spec (h12 (Classical.choose (h21 r₂)))).2 r₂
        ⟨i, his, hi1, hi2⟩).symm
  }
  have he_spec : ∀ (i : V) (his : i ∈ s),
      (e ⟨G.bondClusterRep ω i, Finset.mem_image.mpr ⟨i, his, rfl⟩⟩).1 = rep ω i := by
    intro i his
    have hex := (Classical.choose_spec
      (h12 ⟨G.bondClusterRep ω i, Finset.mem_image.mpr ⟨i, his, rfl⟩⟩)).2
      ⟨rep ω i, Finset.mem_image.mpr ⟨i, his, rfl⟩⟩ ⟨i, his, rfl, rfl⟩
    exact congrArg Subtype.val hex.symm
  let ψ₁ : (R₁ → C) → (s → C) :=
    fun g i ↦ g ⟨G.bondClusterRep ω i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
  let ψ₂ : (R₂ → C) → (s → C) :=
    fun g i ↦ g ⟨rep ω i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
  have hmψ₁ : Measurable ψ₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hmψ₂ : Measurable ψ₂ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hcomp₁ : (fun (η : V → C) (i : s) ↦ η (G.bondClusterRep ω i.1)) =
      ψ₁ ∘ (fun (η : V → C) (r : R₁) ↦ η r.1) := rfl
  have hcomp₂ : (fun (η : V → C) (i : s) ↦ η (rep ω i.1)) =
      ψ₂ ∘ (fun (η : V → C) (r : R₂) ↦ η r.1) := rfl
  have hm_res₁ : Measurable (fun (η : V → C) (r : R₁) ↦ η r.1) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hm_res₂ : Measurable (fun (η : V → C) (r : R₂) ↦ η r.1) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hbridge : ψ₂ ∘ (MeasurableEquiv.piCongrLeft (fun _ ↦ C) e) = ψ₁ := by
    ext g i
    simp only [Function.comp_apply, ψ₂, ψ₁]
    have hr₂ : (⟨rep ω i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩ : R₂) =
        e ⟨G.bondClusterRep ω i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩ :=
      Subtype.ext (he_spec i.1 i.2).symm
    rw [MeasurableEquiv.coe_piCongrLeft, hr₂]
    simp only [Equiv.piCongrLeft_apply_apply]
  have hlaw : νinf.map (fun (η : V → C) (i : s) ↦ η (rep ω i.1)) =
      νinf.map (fun (η : V → C) (i : s) ↦ η (G.bondClusterRep ω i.1)) := by
    rw [hcomp₂, hcomp₁, ← Measure.map_map hmψ₂ hm_res₂, ← Measure.map_map hmψ₁ hm_res₁,
      infinitePi_restrict_finset_map ν R₂, infinitePi_restrict_finset_map ν R₁,
      ← Measure.infinitePi_map_piCongrLeft (μ := fun _ : R₂ ↦ ν) e,
      Measure.map_map hmψ₂ (MeasurableEquiv.piCongrLeft (fun _ ↦ C) e).measurable, hbridge]
  rw [hlaw]

/-- Representative-choice invariance for `SimpleGraph.dacMeasure`: any measurable cluster
representative map `rep` constant on open bond clusters and separating distinct clusters induces
the exact same coloring distribution as `SimpleGraph.dacMeasure G p ν`. -/
theorem dacMeasure_eq_of_clusterChoice [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] (rep : (G.edgeSet → Bool) → V → V)
    (hmeas : ∀ v u : V, MeasurableSet {ω : G.edgeSet → Bool | rep ω v = u})
    (hequiv : ∀ (ω : G.edgeSet → Bool) (u v : V), rep ω u = rep ω v ↔ u ∈ G.bondCluster ω v) :
    ((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map
        (fun q v ↦ q.2 (rep q.1 v)) =
      G.dacMeasure p ν := by
  let f₁ : (G.edgeSet → Bool) × (V → C) → V → C := fun q v ↦ q.2 (rep q.1 v)
  have hmf₁ : Measurable f₁ := measurable_repColoring rep hmeas
  have : IsProbabilityMeasure
      (((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map f₁) :=
    (Measure.isProbabilityMeasure_map_iff hmf₁.aemeasurable).mpr inferInstance
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders fun _ : V ↦ C)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun A hA ↦ ?_) (by simp)
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
  let proj : (V → C) → (s → C) := fun x i ↦ x i.1
  have hmproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hcyl : cylinder s S = proj ⁻¹' S := rfl
  rw [dacMeasure_def, Measure.map_apply hmf₁ (MeasurableSet.of_mem_measurableCylinders
      (cylinder_mem_measurableCylinders s S hS)),
    Measure.map_apply G.measurable_dacColoring (MeasurableSet.of_mem_measurableCylinders
      (cylinder_mem_measurableCylinders s S hS)), hcyl]
  have hm₁ : MeasurableSet (f₁ ⁻¹' (proj ⁻¹' S)) := (hmproj.comp hmf₁) hS
  have hm₂ : MeasurableSet
      ((fun q : (G.edgeSet → Bool) × (V → C) ↦ G.dacColoring q.1 q.2) ⁻¹' (proj ⁻¹' S)) :=
    (hmproj.comp G.measurable_dacColoring) hS
  rw [Measure.prod_apply hm₁, Measure.prod_apply hm₂]
  refine lintegral_congr fun ω ↦ ?_
  have hs₁ : Prod.mk ω ⁻¹' (f₁ ⁻¹' (proj ⁻¹' S)) =
      (fun (η : V → C) (i : s) ↦ η (rep ω i.1)) ⁻¹' S := rfl
  have hs₂ : Prod.mk ω ⁻¹' ((fun q : (G.edgeSet → Bool) × (V → C) ↦ G.dacColoring q.1 q.2) ⁻¹'
      (proj ⁻¹' S)) = (fun (η : V → C) (i : s) ↦ η (G.bondClusterRep ω i.1)) ⁻¹' S := rfl
  have hm_ev₁ : Measurable (fun (η : V → C) (i : s) ↦ η (rep ω i.1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hm_ev₂ : Measurable (fun (η : V → C) (i : s) ↦ η (G.bondClusterRep ω i.1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  rw [hs₁, hs₂, ← Measure.map_apply hm_ev₁ hS, ← Measure.map_apply hm_ev₂ hS]
  exact cylinder_rep_pushforward_eq G ν ω rep hequiv s S

/-- Representative-choice invariance for `SimpleGraph.dacPinnedMeasure`. -/
theorem dacPinnedMeasure_eq_of_clusterChoice [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] (v₀ : V) (c : C)
    (rep : (G.edgeSet → Bool) → V → V)
    (hmeas : ∀ v u : V, MeasurableSet {ω : G.edgeSet → Bool | rep ω v = u})
    (hequiv : ∀ (ω : G.edgeSet → Bool) (u v : V), rep ω u = rep ω v ↔ u ∈ G.bondCluster ω v) :
    ((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map
        (fun q v ↦ @ite C (v ∈ G.bondCluster q.1 v₀) (Classical.propDecidable _)
          c (q.2 (rep q.1 v))) =
      G.dacPinnedMeasure p ν v₀ c := by
  classical
  let f₁ : (G.edgeSet → Bool) × (V → C) → V → C :=
    fun q v ↦ if v ∈ G.bondCluster q.1 v₀ then c else q.2 (rep q.1 v)
  let f₂ : (G.edgeSet → Bool) × (V → C) → V → C :=
    fun q v ↦ if v ∈ G.bondCluster q.1 v₀ then c else q.2 (G.bondClusterRep q.1 v)
  have hmf₁ : Measurable f₁ := measurable_repPinnedColoring G v₀ c rep hmeas
  have hmf₂ : Measurable f₂ :=
    measurable_repPinnedColoring G v₀ c G.bondClusterRep G.measurableSet_bondClusterRep_eq
  have hf₂_eq : f₂ = fun q ↦ G.dacPinnedColoring v₀ c q.1 q.2 := by
    ext ⟨ω, η⟩ v; simp [f₂, dacPinnedColoring_def, G.bondClusterRep_eq_iff]
  have : IsProbabilityMeasure
      (((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map f₁) :=
    (Measure.isProbabilityMeasure_map_iff hmf₁.aemeasurable).mpr inferInstance
  rw [dacPinnedMeasure_def, ← hf₂_eq]
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders fun _ : V ↦ C)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun A hA ↦ ?_) (by simp)
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
  let proj : (V → C) → (s → C) := fun x i ↦ x i.1
  have hmproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hcyl : cylinder s S = proj ⁻¹' S := rfl
  rw [Measure.map_apply hmf₁ (MeasurableSet.of_mem_measurableCylinders
      (cylinder_mem_measurableCylinders s S hS)),
    Measure.map_apply hmf₂ (MeasurableSet.of_mem_measurableCylinders
      (cylinder_mem_measurableCylinders s S hS)), hcyl]
  have hm₁ : MeasurableSet (f₁ ⁻¹' (proj ⁻¹' S)) := (hmproj.comp hmf₁) hS
  have hm₂ : MeasurableSet (f₂ ⁻¹' (proj ⁻¹' S)) := (hmproj.comp hmf₂) hS
  rw [Measure.prod_apply hm₁, Measure.prod_apply hm₂]
  refine lintegral_congr fun ω ↦ ?_
  let φ : (s → C) → (s → C) := fun g i ↦ if i.1 ∈ G.bondCluster ω v₀ then c else g i
  have hmφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i.1 ∈ G.bondCluster ω v₀
    · simp only [φ, hi, ↓reduceIte]; exact measurable_const
    · simp only [φ, hi, ↓reduceIte]; exact measurable_pi_apply i
  have hm_ev₁ : Measurable (fun (η : V → C) (i : s) ↦ η (rep ω i.1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hm_ev₂ : Measurable (fun (η : V → C) (i : s) ↦ η (G.bondClusterRep ω i.1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hs₁ : Prod.mk ω ⁻¹' (f₁ ⁻¹' (proj ⁻¹' S)) =
      (φ ∘ fun (η : V → C) (i : s) ↦ η (rep ω i.1)) ⁻¹' S := by
    ext η; simp [f₁, proj, φ]
  have hs₂ : Prod.mk ω ⁻¹' (f₂ ⁻¹' (proj ⁻¹' S)) =
      (φ ∘ fun (η : V → C) (i : s) ↦ η (G.bondClusterRep ω i.1)) ⁻¹' S := by
    ext η; simp [f₂, proj, φ]
  have hlaw_s : (Measure.infinitePi (fun _ : V ↦ ν)).map (fun (η : V → C) (i : s) ↦ η (rep ω i.1)) =
      (Measure.infinitePi (fun _ : V ↦ ν)).map
        (fun (η : V → C) (i : s) ↦ η (G.bondClusterRep ω i.1)) := by
    ext T _; exact cylinder_rep_pushforward_eq G ν ω rep hequiv s T
  rw [hs₁, hs₂, ← Measure.map_apply (hmφ.comp hm_ev₁) hS,
    ← Measure.map_apply (hmφ.comp hm_ev₂) hS,
    ← Measure.map_map hmφ hm_ev₁, ← Measure.map_map hmφ hm_ev₂, hlaw_s]

private noncomputable def pinRootRep [Countable V] (G : SimpleGraph V) (v₀ : V)
    (ω : G.edgeSet → Bool) (v : V) : V := by
  classical
  exact if v ∈ G.bondCluster ω v₀ then v₀ else G.bondClusterRep ω v

private lemma measurableSet_pinRootRep_eq [Countable V] (G : SimpleGraph V) (v₀ v u : V) :
    MeasurableSet {ω : G.edgeSet → Bool | G.pinRootRep v₀ ω v = u} := by
  classical
  by_cases huv : u = v₀
  · have heq : {ω : G.edgeSet → Bool | G.pinRootRep v₀ ω v = u} = G.bondConnEvent v₀ v := by
      ext ω
      simp only [Set.mem_ofPred_eq, huv, pinRootRep, G.mem_bondConnEvent, ← G.mem_bondCluster]
      refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
      split_ifs at h with hv
      · exact hv
      · exfalso
        have hmem := G.bondClusterRep_mem_bondCluster ω v
        rw [h] at hmem
        exact hv ((G.bondCluster_eq_of_mem hmem).symm ▸ G.self_mem_bondCluster ω v)
    rw [heq]
    exact G.measurableSet_bondConnEvent v₀ v
  · have heq : {ω : G.edgeSet → Bool | G.pinRootRep v₀ ω v = u} =
        (G.bondConnEvent v₀ v)ᶜ ∩ {ω : G.edgeSet → Bool | G.bondClusterRep ω v = u} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, pinRootRep,
        G.mem_bondConnEvent, ← G.mem_bondCluster]
      refine ⟨fun h ↦ ?_, fun ⟨hv, hrep⟩ ↦ by simp [hv, hrep]⟩
      split_ifs at h with hv
      · exact False.elim (huv h.symm)
      · exact ⟨hv, h⟩
    rw [heq]
    exact (G.measurableSet_bondConnEvent v₀ v).compl.inter (G.measurableSet_bondClusterRep_eq v u)

private lemma pinRootRep_eq_iff [Countable V] (G : SimpleGraph V) (v₀ : V) (ω : G.edgeSet → Bool)
    (u v : V) : G.pinRootRep v₀ ω u = G.pinRootRep v₀ ω v ↔ u ∈ G.bondCluster ω v := by
  classical
  by_cases hu : u ∈ G.bondCluster ω v₀ <;> by_cases hv : v ∈ G.bondCluster ω v₀
  · simp only [pinRootRep, hu, ↓reduceIte, hv]
    rw [G.mem_bondCluster] at hu hv ⊢
    exact ⟨fun _ ↦ hv.symm.trans hu, fun _ ↦ by simp⟩
  · simp only [pinRootRep, hu, ↓reduceIte, hv]
    refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩
    · have hmem := G.bondClusterRep_mem_bondCluster ω v
      rw [← h] at hmem
      exact hv ((G.bondCluster_eq_of_mem hmem).symm ▸ G.self_mem_bondCluster ω v)
    · rw [G.mem_bondCluster] at hu h
      exact hv ((G.mem_bondCluster _ _ _).mpr (hu.trans h.symm))
  · simp only [pinRootRep, hu, ↓reduceIte, hv]
    refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩
    · have hmem := G.bondClusterRep_mem_bondCluster ω u
      rw [h] at hmem
      exact hu ((G.bondCluster_eq_of_mem hmem).symm ▸ G.self_mem_bondCluster ω u)
    · rw [G.mem_bondCluster] at hv h
      exact hu ((G.mem_bondCluster _ _ _).mpr (hv.trans h))
  · simp only [pinRootRep, hu, ↓reduceIte, hv, G.bondClusterRep_eq_iff]

/-- Root-color conditioning factorization on any countable graph:
`(G.dacMeasure p ν) (A ∩ {col | col v₀ = c}) = ν {c} * (G.dacPinnedMeasure p ν v₀ c) A` for every
measurable event `A` and singleton-measurable color `c`. -/
theorem dacMeasure_inter_eval_eq [Countable V] [MeasurableSingletonClass C] (G : SimpleGraph V)
    (p : unitInterval) (ν : Measure C) [IsProbabilityMeasure ν] (v₀ : V) (c : C)
    {A : Set (V → C)} (hA : MeasurableSet A) :
    G.dacMeasure p ν (A ∩ {col : V → C | col v₀ = c}) = ν {c} * G.dacPinnedMeasure p ν v₀ c A := by
  classical
  let νinf := Measure.infinitePi (fun _ : V ↦ ν)
  let P := (G.bondMeasure p).prod νinf
  have hrep1 : G.dacMeasure p ν = P.map (fun q v ↦ q.2 (G.pinRootRep v₀ q.1 v)) :=
    (G.dacMeasure_eq_of_clusterChoice p ν (G.pinRootRep v₀)
      (G.measurableSet_pinRootRep_eq v₀) (G.pinRootRep_eq_iff v₀)).symm
  have hrep2 : G.dacPinnedMeasure p ν v₀ c =
      P.map (fun q v ↦ if v ∈ G.bondCluster q.1 v₀ then c else q.2 (G.pinRootRep v₀ q.1 v)) :=
    (G.dacPinnedMeasure_eq_of_clusterChoice p ν v₀ c (G.pinRootRep v₀)
      (G.measurableSet_pinRootRep_eq v₀) (G.pinRootRep_eq_iff v₀)).symm
  let g₁ : (G.edgeSet → Bool) × (V → C) → V → C := fun q v ↦ q.2 (G.pinRootRep v₀ q.1 v)
  let g₂ : (G.edgeSet → Bool) × (V → C) → V → C :=
    fun q v ↦ if v ∈ G.bondCluster q.1 v₀ then c else q.2 (G.pinRootRep v₀ q.1 v)
  have hmg₁ : Measurable g₁ := measurable_repColoring (G.pinRootRep v₀)
    (G.measurableSet_pinRootRep_eq v₀)
  have hmg₂ : Measurable g₂ := measurable_repPinnedColoring G v₀ c (G.pinRootRep v₀)
    (G.measurableSet_pinRootRep_eq v₀)
  have heval_eq : {col : V → C | col v₀ = c} = (fun col : V → C ↦ col v₀) ⁻¹' {c} := by
    ext; simp
  have heval_set : MeasurableSet ({col : V → C | col v₀ = c}) :=
    heval_eq ▸ (measurable_pi_apply v₀) (measurableSet_singleton c)
  rw [hrep1, hrep2, Measure.map_apply hmg₁ (hA.inter heval_set), Measure.map_apply hmg₂ hA]
  have hpre_eq : g₁ ⁻¹' (A ∩ {col : V → C | col v₀ = c}) =
      (fun q : (G.edgeSet → Bool) × (V → C) ↦ q.2 v₀) ⁻¹' {c} ∩ (g₂ ⁻¹' A) := by
    ext ⟨ω, η⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hroot : g₁ (ω, η) v₀ = η v₀ := by
      simp [g₁, pinRootRep]
    rw [hroot]
    refine ⟨fun ⟨hA1, hη⟩ ↦ ⟨hη, ?_⟩, fun ⟨hη, hA2⟩ ↦ ⟨?_, hη⟩⟩
    · convert hA1 using 2; ext v; simp [g₁, g₂, pinRootRep]; split_ifs with hv <;> simp [hv, hη]
    · convert hA2 using 2; ext v; simp [g₁, g₂, pinRootRep]; split_ifs with hv <;> simp [hv, hη]
  rw [hpre_eq]
  have hm_ev : MeasurableSet ((fun q : (G.edgeSet → Bool) × (V → C) ↦ q.2 v₀) ⁻¹' {c}) :=
    (measurable_pi_apply v₀ |>.comp measurable_snd) (measurableSet_singleton c)
  have hm_A2 : MeasurableSet (g₂ ⁻¹' A) := hmg₂ hA
  rw [Measure.prod_apply (hm_ev.inter hm_A2), Measure.prod_apply hm_A2,
    ← lintegral_const_mul' (ν {c}) _ (measure_ne_top ν {c})]
  refine lintegral_congr fun ω ↦ ?_
  let extCompl : (({v₀}ᶜ : Set V) → C) → (V → C) :=
    fun y u ↦ if hu : u = v₀ then c else y ⟨u, hu⟩
  have hm_ext : Measurable extCompl := measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u = v₀
    · simp only [extCompl, hu, ↓reduceDIte]; exact measurable_const
    · simp only [extCompl, hu, ↓reduceDIte]
      let u' : ({v₀}ᶜ : Set V) := ⟨u, Set.mem_compl (Set.mem_singleton_iff.not.mpr hu)⟩
      exact measurable_pi_apply u'
  have hm_g₂ω : Measurable (fun η : V → C ↦ g₂ (ω, η)) := hmg₂.comp measurable_prodMk_left
  have hg₂_factor : (fun η : V → C ↦ g₂ (ω, η)) =
      (fun y ↦ g₂ (ω, extCompl y)) ∘ (({v₀}ᶜ : Set V).domRestrict) := by
    ext η v
    simp only [Function.comp_apply, g₂, extCompl, Set.domRestrict]
    by_cases hv : v ∈ G.bondCluster ω v₀
    · simp [hv]
    · have hne : G.pinRootRep v₀ ω v ≠ v₀ := by
        simp only [pinRootRep, hv, ↓reduceIte]
        intro heq
        have hmem := G.bondClusterRep_mem_bondCluster ω v
        rw [heq] at hmem
        exact hv ((G.bondCluster_eq_of_mem hmem).symm ▸ G.self_mem_bondCluster ω v)
      simp [hv, hne]
  have hind_dom := TauCeti.Probability.indepFun_domRestrict_infinitePi (P := fun _ : V ↦ ν)
    (disjoint_compl_right : Disjoint ({v₀} : Set V) {v₀}ᶜ)
  have hind : IndepFun (fun η : V → C ↦ η v₀) (fun η : V → C ↦ g₂ (ω, η)) νinf := by
    rw [hg₂_factor]
    let v₀' : ({v₀} : Set V) := ⟨v₀, Set.mem_singleton v₀⟩
    have hl : (fun η : V → C ↦ η v₀) = (fun y : ({v₀} : Set V) → C ↦ y v₀') ∘
        (({v₀} : Set V).domRestrict) := rfl
    rw [hl]
    exact hind_dom.comp (measurable_pi_apply v₀') (hm_g₂ω.comp hm_ext)
  have hpre1 : Prod.mk ω ⁻¹' ((fun q : (G.edgeSet → Bool) × (V → C) ↦ q.2 v₀) ⁻¹' {c} ∩
      (g₂ ⁻¹' A)) = (fun η : V → C ↦ η v₀) ⁻¹' {c} ∩ (fun η : V → C ↦ g₂ (ω, η)) ⁻¹' A := rfl
  have hpre2 : Prod.mk ω ⁻¹' (g₂ ⁻¹' A) = (fun η : V → C ↦ g₂ (ω, η)) ⁻¹' A := rfl
  rw [hpre1, hpre2, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton c) hA]
  have hmarg : νinf ((fun η : V → C ↦ η v₀) ⁻¹' {c}) = ν {c} := by
    rw [← Measure.map_apply (measurable_pi_apply v₀) (measurableSet_singleton c),
      Measure.infinitePi_map_eval]
  rw [hmarg]

end RepInvariance

section TreeCoupling

variable {V : Type*} {C : Type*}

/-- Effective bond percolation probability $\tilde{p} = 1 - (1 - p)(1 - a)$ governing the
monochromatic cluster of a color of weight $a$ in Divide-and-Color percolation on a tree. -/
def dacEffProb (p a : unitInterval) : unitInterval :=
  ⟨1 - (1 - (p : ℝ)) * (1 - (a : ℝ)),
    sub_nonneg.mpr ((mul_le_mul (sub_le_self 1 p.2.1) (sub_le_self 1 a.2.1)
      (sub_nonneg.mpr a.2.2) zero_le_one).trans_eq (mul_one 1)),
    sub_le_self 1 (mul_nonneg (sub_nonneg.mpr p.2.2) (sub_nonneg.mpr a.2.2))⟩

/-- Real coercion of `SimpleGraph.dacEffProb`. -/
@[simp]
theorem coe_dacEffProb (p a : unitInterval) :
    (dacEffProb p a : ℝ) = 1 - (1 - (p : ℝ)) * (1 - (a : ℝ)) := by
  unfold dacEffProb; rfl

/-- Additive expansion `(dacEffProb p a : ℝ) = p + (1 - p) * a`. -/
theorem dacEffProb_eq_add (p a : unitInterval) :
    (dacEffProb p a : ℝ) = (p : ℝ) + (1 - (p : ℝ)) * (a : ℝ) := by
  rw [coe_dacEffProb]; ring

private lemma childToEdge_bijective {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    Function.Bijective (fun v : {v : V // v ≠ o} ↦
      (⟨s(hG.treeParent o v.1, v.1), G.mem_edgeSet.mpr (hG.adj_treeParent v.2)⟩ : G.edgeSet)) := by
  refine ⟨fun u v heq ↦ ?_, fun e ↦ ?_⟩
  · have hs : s(hG.treeParent o u.1, u.1) = s(hG.treeParent o v.1, v.1) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hs with ⟨_, huv⟩ | ⟨huv1, huv2⟩
    · exact Subtype.ext huv
    · exfalso
      have hu := hG.vertexLength_treeParent_add_one u.2
      have hv := hG.vertexLength_treeParent_add_one v.2
      rw [vertexLength_def, vertexLength_def] at hu hv
      rw [huv1, huv2] at hu
      omega
  · obtain ⟨⟨u, v⟩, he⟩ := e
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hch
    · refine ⟨⟨v, hch.ne_root⟩, Subtype.ext ?_⟩
      simp [hG.isAncestor_treeParent_of_isChild hch]
    · refine ⟨⟨u, hch.ne_root⟩, Subtype.ext ?_⟩
      simp [hG.isAncestor_treeParent_of_isChild hch, Sym2.eq_swap]

private noncomputable def treeChildEdgeEquiv {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    {v : V // v ≠ o} ≃ G.edgeSet :=
  Equiv.ofBijective _ (childToEdge_bijective hG o)

private lemma existsUnique_treeClusterRoot {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (ω : G.edgeSet → Bool) (v : V) :
    ∃! r : V, r ∈ G.bondCluster ω v ∧ ∀ z ∈ G.bondCluster ω v, G.dist o r ≤ G.dist o z := by
  classical
  have hne : ((fun z : V ↦ G.dist o z) '' G.bondCluster ω v).Nonempty :=
    ⟨G.dist o v, v, G.self_mem_bondCluster ω v, rfl⟩
  obtain ⟨r, hr, hrd⟩ := Nat.sInf_mem hne
  dsimp only at hrd
  refine ⟨r, ⟨hr, fun z hz ↦ ?_⟩, fun r' ⟨hr', hr'd⟩ ↦ ?_⟩
  · rw [hrd]; exact Nat.sInf_le ⟨z, hz, rfl⟩
  · have hconn : (G.bondOpenGraph ω).Reachable r r' :=
      ((G.mem_bondCluster _ _ _).mp hr).symm.trans ((G.mem_bondCluster _ _ _).mp hr')
    obtain ⟨w⟩ := hconn
    have hp_eq : (w.map ⟨id, fun {a b} h ↦ (G.bondOpenGraph_le ω) h⟩).toPath.1 =
        hG.uniquePath r r' :=
      hG.uniquePath_eq_of_isPath (Walk.toPath _).2
    have hsup : ∀ x ∈ (hG.uniquePath r r').support, x ∈ G.bondCluster ω v := fun x hx ↦ by
      rw [← hp_eq] at hx
      have hxw := Walk.support_toPath_subset_support _ hx
      have hx' : x ∈ w.support := by simpa using hxw
      rw [G.mem_bondCluster]
      exact ((G.mem_bondCluster _ _ _).mp hr).trans (w.takeUntil x hx').reachable
    let c := hG.confluent o r r'
    have hc_mem : c ∈ G.bondCluster ω v := hsup c (hG.confluent_mem_uniquePath_support o r r')
    have hc_dist_r : G.dist o c ≤ G.dist o r := by
      have hle := hG.vertexLength_le_of_isAncestor (hG.confluent_isAncestor_left o r r')
      simpa [vertexLength_def] using hle
    have hc_dist_r' : G.dist o c ≤ G.dist o r' := by
      have hle := hG.vertexLength_le_of_isAncestor (hG.confluent_isAncestor_right o r r')
      simpa [vertexLength_def] using hle
    have hr_le : G.dist o r ≤ G.dist o c := by rw [hrd]; exact Nat.sInf_le ⟨c, hc_mem, rfl⟩
    have hr'_le : G.dist o r' ≤ G.dist o c := hr'd c hc_mem
    have hcr : c = r := hG.eq_of_isAncestor_of_dist_eq (hG.confluent_isAncestor_left o r r')
      (hG.isAncestor_refl o r) (le_antisymm hc_dist_r hr_le)
    have hcr' : c = r' := hG.eq_of_isAncestor_of_dist_eq (hG.confluent_isAncestor_right o r r')
      (hG.isAncestor_refl o r') (le_antisymm hc_dist_r' hr'_le)
    exact (hcr.symm.trans hcr').symm

private noncomputable def treeClusterRoot {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (ω : G.edgeSet → Bool) (v : V) : V :=
  Classical.choose (existsUnique_treeClusterRoot hG o ω v)

private lemma treeClusterRoot_mem {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (ω : G.edgeSet → Bool) (v : V) :
    treeClusterRoot hG o ω v ∈ G.bondCluster ω v :=
  (Classical.choose_spec (existsUnique_treeClusterRoot hG o ω v)).1.1

private lemma treeClusterRoot_min {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (ω : G.edgeSet → Bool) (v z : V) (hz : z ∈ G.bondCluster ω v) :
    G.dist o (treeClusterRoot hG o ω v) ≤ G.dist o z :=
  (Classical.choose_spec (existsUnique_treeClusterRoot hG o ω v)).1.2 z hz

private lemma treeClusterRoot_eq_iff_spec {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (ω : G.edgeSet → Bool) (v r : V) :
    treeClusterRoot hG o ω v = r ↔
      r ∈ G.bondCluster ω v ∧ ∀ z ∈ G.bondCluster ω v, G.dist o r ≤ G.dist o z := by
  refine ⟨fun h ↦ h ▸ (Classical.choose_spec (existsUnique_treeClusterRoot hG o ω v)).1,
    fun h ↦ ?_⟩
  exact ((Classical.choose_spec (existsUnique_treeClusterRoot hG o ω v)).2 r h).symm

private lemma treeClusterRoot_eq_iff {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (ω : G.edgeSet → Bool) (u v : V) :
    treeClusterRoot hG o ω u = treeClusterRoot hG o ω v ↔ u ∈ G.bondCluster ω v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu := treeClusterRoot_mem hG o ω u
    have hv := treeClusterRoot_mem hG o ω v
    rw [h] at hu
    rw [G.mem_bondCluster] at hu hv ⊢
    exact hv.trans hu.symm
  · have hcl := bondCluster_eq_of_mem h
    exact (treeClusterRoot_eq_iff_spec hG o ω u (treeClusterRoot hG o ω v)).mpr
      ⟨hcl ▸ treeClusterRoot_mem hG o ω v, fun z hz ↦ treeClusterRoot_min hG o ω v z (hcl ▸ hz)⟩

private lemma measurableSet_treeClusterRoot_eq {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree)
    (o v u : V) :
    MeasurableSet {ω : G.edgeSet → Bool | treeClusterRoot hG o ω v = u} := by
  have : Countable V := hG.countable_of_locallyFinite
  have heq : {ω : G.edgeSet → Bool | treeClusterRoot hG o ω v = u} =
      G.bondConnEvent v u ∩
        ⋂ z : {z : V // G.dist o z < G.dist o u}, (G.bondConnEvent v z.1)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Subtype.forall, G.mem_bondConnEvent, ← G.mem_bondCluster, treeClusterRoot_eq_iff_spec]
    refine ⟨fun ⟨hu, hmin⟩ ↦ ⟨hu, fun z hz hmem ↦ ?_⟩, fun ⟨hu, hmin⟩ ↦ ⟨hu, fun z hmem ↦ ?_⟩⟩
    · have hle := hmin z hmem; omega
    · by_contra hlt; push Not at hlt; exact hmin z hlt hmem
  rw [heq]
  exact (G.measurableSet_bondConnEvent v u).inter
    (MeasurableSet.iInter fun z ↦ (G.measurableSet_bondConnEvent v z.1).compl)

private lemma reachable_isAncestor_of_parent_edge_false {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {ω : G.edgeSet → Bool} {v : V} (hv : v ≠ o)
    (hclosed : ω ⟨s(hG.treeParent o v, v), G.mem_edgeSet.mpr (hG.adj_treeParent hv)⟩ = false)
    {z : V} (hz : z ∈ G.bondCluster ω v) : hG.IsAncestor o v z := by
  rw [G.mem_bondCluster] at hz
  obtain ⟨w⟩ := hz
  have hrev := w.reverse
  clear w
  suffices ∀ {y x : V} (u : (G.bondOpenGraph ω).Walk y x), x = v → hG.IsAncestor o v y by
    exact this hrev rfl
  intro y x u hx
  induction u with
  | nil => rw [hx]; exact hG.isAncestor_refl o v
  | @cons a b d hab hbd ih =>
    have hanc_b : hG.IsAncestor o v b := ih hx
    rw [G.bondOpenGraph_adj] at hab
    obtain ⟨hadj, hopen⟩ := hab
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hch
    · by_cases hbv : b = v
      · subst hbv
        have hpar : hG.treeParent o b = a := hG.isAncestor_treeParent_of_isChild hch
        have heq : s(hG.treeParent o b, b) = s(a, b) := by rw [hpar]
        have hfl : ω ⟨s(a, b), G.mem_edgeSet.mpr hadj⟩ = false := by
          simpa [heq] using hclosed
        rw [hopen] at hfl
        exact False.elim (Bool.noConfusion hfl)
      · have hvb_ne : v ≠ b := Ne.symm hbv
        rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hch.ne_root).mp hanc_b with
          hveq | hvp
        · exact False.elim (hvb_ne hveq)
        · rwa [hG.isAncestor_treeParent_of_isChild hch] at hvp
    · exact hG.isAncestor_trans hanc_b hch.isAncestor

private lemma treeClusterRoot_eq_self_of_parent_edge_false {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) {ω : G.edgeSet → Bool} {v : V} (hv : v ≠ o)
    (hclosed : ω ⟨s(hG.treeParent o v, v), G.mem_edgeSet.mpr (hG.adj_treeParent hv)⟩ = false) :
    treeClusterRoot hG o ω v = v := by
  refine (treeClusterRoot_eq_iff_spec hG o ω v v).mpr ⟨G.self_mem_bondCluster ω v, fun z hz ↦ ?_⟩
  have hanc := reachable_isAncestor_of_parent_edge_false hG o hv hclosed hz
  simpa [vertexLength_def] using hG.vertexLength_le_of_isAncestor hanc

private lemma mem_dacColorCluster_iff_treeParent {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (col : V → C) (c : C) {u : V} (hu : u ≠ o) :
    u ∈ G.dacColorCluster col c o ↔ hG.treeParent o u ∈ G.dacColorCluster col c o ∧ col u = c := by
  classical
  rw [G.mem_dacColorCluster_iff, G.mem_dacColorCluster_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨⟨w, hw⟩, huc⟩ ↦ ?_⟩
  · have huc : col u = c := hw u w.end_mem_support
    have hpar_mem : hG.treeParent o u ∈ (hG.uniquePath o u).support := by
      rw [← hG.isAncestor_def]
      exact hG.treeParent_isAncestor hu
    have hpath_eq : w.toPath.1 = hG.uniquePath o u :=
      hG.uniquePath_eq_of_isPath w.toPath.2
    have hpar_w : hG.treeParent o u ∈ w.support :=
      Walk.support_toPath_subset_support w (hpath_eq ▸ hpar_mem)
    let w1 := w.takeUntil (hG.treeParent o u) hpar_w
    refine ⟨⟨w1, fun z hz ↦ hw z (w.support_takeUntil_subset_support hpar_w hz)⟩, huc⟩
  · refine ⟨w.concat (hG.adj_treeParent hu), fun z hz ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hzw | rfl
    · exact hw z hzw
    · exact huc

private noncomputable def edgeTreeY {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (c : C) (q : (G.edgeSet → Bool) × (V → C)) (e : G.edgeSet) : Bool := by
  classical
  exact q.1 e || decide (q.2 ((treeChildEdgeEquiv hG o).symm e).1 = c)

private lemma edgeTreeY_apply {G : SimpleGraph V} (hG : G.IsTree) (o : V) (c : C)
    (q : (G.edgeSet → Bool) × (V → C)) (e : G.edgeSet) :
    edgeTreeY hG o c q e =
      (q.1 e || @decide (q.2 ((treeChildEdgeEquiv hG o).symm e).1 = c)
        (Classical.propDecidable _)) := by
  unfold edgeTreeY; rfl

private lemma cluster_pointwise_iff_treeCoupling {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (c : C) (ω : G.edgeSet → Bool) (η : V → C) :
    let col : V → C := fun v ↦ by
      classical
      exact if v ∈ G.bondCluster ω o then c else η (treeClusterRoot hG o ω v)
    let Y : G.edgeSet → Bool := edgeTreeY hG o c (ω, η)
    ∀ u : V, u ∈ G.dacColorCluster col c o ↔ u ∈ G.bondCluster Y o := by
  intro col Y u
  suffices ∀ n : ℕ, ∀ v : V, G.dist o v = n →
      (v ∈ G.dacColorCluster col c o ↔ v ∈ G.bondCluster Y o) by
    exact this (G.dist o u) u rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hvo : v = o := (hG.connected.dist_eq_zero_iff.mp hv).symm
    subst v
    have hcolo : col o = c := by simp [col, G.self_mem_bondCluster]
    rw [G.mem_dacColorCluster_iff, G.mem_bondCluster]
    exact ⟨fun _ ↦ SimpleGraph.Reachable.refl o,
      fun _ ↦ ⟨Walk.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ hcolo⟩⟩
  | succ n ih =>
    intro v hv
    have hvo : v ≠ o := by intro h; rw [h, dist_self] at hv; omega
    have hpar_dist : G.dist o (hG.treeParent o v) = n := by
      have hlen := hG.vertexLength_treeParent_add_one hvo
      rw [vertexLength_def, vertexLength_def] at hlen
      omega
    have ihp := ih (hG.treeParent o v) hpar_dist
    rw [mem_dacColorCluster_iff_treeParent hG o col c hvo, G.mem_bondCluster,
      ← G.mem_bondConnEvent, hG.mem_bondConnEvent_iff_treeParent_and_edge hvo Y,
      G.mem_bondConnEvent, ← G.mem_bondCluster, ihp]
    refine and_congr_right fun hpar_cl ↦ ?_
    have hpar_dac : hG.treeParent o v ∈ G.dacColorCluster col c o := ihp.mpr hpar_cl
    have hpar_c : col (hG.treeParent o v) = c := by
      rw [G.mem_dacColorCluster_iff] at hpar_dac
      obtain ⟨wp, hwp⟩ := hpar_dac
      exact hwp _ wp.end_mem_support
    let e : G.edgeSet := treeChildEdgeEquiv hG o ⟨v, hvo⟩
    have he_val : e = ⟨s(hG.treeParent o v, v), G.mem_edgeSet.mpr (hG.adj_treeParent hvo)⟩ := rfl
    have he_symm : ((treeChildEdgeEquiv hG o).symm e).1 = v := by
      simp [e]
    by_cases hωe : ω ⟨s(hG.treeParent o v, v), G.mem_edgeSet.mpr (hG.adj_treeParent hvo)⟩ = true
    · have hY : Y e = true := by
        classical
        simp [Y, edgeTreeY_apply, he_val, hωe]
      have hadj_ω : (G.bondOpenGraph ω).Adj (hG.treeParent o v) v :=
        (G.bondOpenGraph_adj ω _ _).mpr ⟨hG.adj_treeParent hvo, hωe⟩
      have hv_mem : v ∈ G.bondCluster ω o ↔ hG.treeParent o v ∈ G.bondCluster ω o := by
        rw [G.mem_bondCluster, G.mem_bondCluster]
        exact ⟨fun h ↦ h.trans hadj_ω.symm.reachable, fun h ↦ h.trans hadj_ω.reachable⟩
      have hroot_eq : treeClusterRoot hG o ω v = treeClusterRoot hG o ω (hG.treeParent o v) := by
        rw [treeClusterRoot_eq_iff, G.mem_bondCluster]
        exact hadj_ω.reachable
      have hcolv : col v = col (hG.treeParent o v) := by
        by_cases hp : hG.treeParent o v ∈ G.bondCluster ω o
        · have hv' : v ∈ G.bondCluster ω o := hv_mem.mpr hp
          simp only [col, hv', hp, ↓reduceIte]
        · have hv' : v ∉ G.bondCluster ω o := mt hv_mem.mp hp
          simp only [col, hv', hp, ↓reduceIte, hroot_eq]
      rw [← he_val]
      simp [hcolv, hpar_c, hY]
    · have hωf : ω ⟨s(hG.treeParent o v, v), G.mem_edgeSet.mpr (hG.adj_treeParent hvo)⟩ =
          false := Bool.eq_false_iff.mpr hωe
      have hv_not : v ∉ G.bondCluster ω o := by
        rw [G.mem_bondCluster, ← G.mem_bondConnEvent,
          hG.mem_bondConnEvent_iff_treeParent_and_edge hvo ω]
        intro h
        rw [hωf] at h
        exact Bool.noConfusion h.2
      have htr : treeClusterRoot hG o ω v = v :=
        treeClusterRoot_eq_self_of_parent_edge_false hG o hvo hωf
      have hcolv : col v = η v := by
        simp only [col, hv_not, ↓reduceIte, htr]
      have hωe_f : ω e = false := he_val ▸ hωf
      have hY : Y e = true ↔ η v = c := by
        dsimp only [Y]
        rw [edgeTreeY_apply]
        dsimp
        by_cases hηc : η v = c <;> simp [hωe_f, he_symm, hηc]
      rw [← he_val]
      exact ⟨fun h ↦ hY.mpr (hcolv ▸ h), fun h ↦ hcolv ▸ (hY.mp h)⟩

end TreeCoupling

section TreeCouplingMeas

variable {V : Type*} {C : Type*} [MeasurableSpace C]

private lemma measurable_edgeTreeY {G : SimpleGraph V} [MeasurableSingletonClass C]
    (hG : G.IsTree) (o : V) (c : C) :
    Measurable (edgeTreeY hG o c) := by
  classical
  refine measurable_pi_iff.mpr fun e ↦ ?_
  intro s _
  let v : V := ((treeChildEdgeEquiv hG o).symm e).1
  have hme : MeasurableSet {q : (G.edgeSet → Bool) × (V → C) | q.1 e = true} := by
    change MeasurableSet ((fun q : (G.edgeSet → Bool) × (V → C) ↦ q.1 e) ⁻¹' {true})
    exact (measurable_pi_apply e |>.comp measurable_fst) (measurableSet_singleton true)
  have hmv : MeasurableSet {q : (G.edgeSet → Bool) × (V → C) | q.2 v = c} := by
    change MeasurableSet ((fun q : (G.edgeSet → Bool) × (V → C) ↦ q.2 v) ⁻¹' {c})
    exact (measurable_pi_apply v |>.comp measurable_snd) (measurableSet_singleton c)
  have hpre : (fun q ↦ edgeTreeY hG o c q e) ⁻¹' s =
      (if true ∈ s then {q | q.1 e = true} ∪ {q | q.2 v = c} else ∅) ∪
      (if false ∈ s then ({q | q.1 e = true} ∪ {q | q.2 v = c})ᶜ else ∅) := by
    ext q
    simp only [edgeTreeY_apply, v, Set.mem_preimage, Set.mem_union]
    by_cases h1 : q.1 e = true <;> by_cases h2 : q.2 v = c
    · have h2' : q.2 ((treeChildEdgeEquiv hG o).symm e).1 = c := h2
      have hd : @decide (q.2 ((treeChildEdgeEquiv hG o).symm e).1 = c)
          (Classical.propDecidable _) = true := decide_eq_true h2'
      simp [h1, hd]
    · have h2' : q.2 ((treeChildEdgeEquiv hG o).symm e).1 ≠ c := h2
      have hd : @decide (q.2 ((treeChildEdgeEquiv hG o).symm e).1 = c)
          (Classical.propDecidable _) = false := decide_eq_false h2'
      simp [h1, hd]
    · have h1f : q.1 e = false := Bool.eq_false_iff.mpr h1
      have h2' : q.2 ((treeChildEdgeEquiv hG o).symm e).1 = c := h2
      simp [h1f, h2']
    · have h1f : q.1 e = false := Bool.eq_false_iff.mpr h1
      have h2' : q.2 ((treeChildEdgeEquiv hG o).symm e).1 ≠ c := h2
      simp [h1f, h2']
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hme.union hmv
    · exact MeasurableSet.empty
  · split_ifs
    · exact (hme.union hmv).compl
    · exact MeasurableSet.empty

private lemma prod_map_edgeTreeY_eq_bondMeasure {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (p : unitInterval) (ν : Measure C) [IsProbabilityMeasure ν] [MeasurableSingletonClass C]
    (c : C) :
    ((G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)).map (edgeTreeY hG o c) =
      G.bondMeasure (dacEffProb p ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩) := by
  classical
  let Y := edgeTreeY hG o c
  have hmY : Measurable Y := measurable_edgeTreeY hG o c
  let a : unitInterval := ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩
  let pt := dacEffProb p a
  let P := (G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  change P.map Y = G.bondMeasure pt
  conv_rhs => rw [G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  refine Measure.eq_infinitePi (fun _ : G.edgeSet ↦ bernoulliMeasure true false pt) fun s t ht ↦ ?_
  rw [Measure.map_apply hmY (MeasurableSet.pi s.countable_toSet fun e _ ↦ ht e)]
  let f : G.edgeSet → Bool → Set C := fun e b ↦ {x : C | (b || decide (x = c)) ∈ t e}
  have hmf : ∀ e b, MeasurableSet (f e b) := fun e b ↦ by
    by_cases hbt : (b || true) ∈ t e <;> by_cases hbf : (b || false) ∈ t e <;>
      rw [Bool.or_true] at hbt <;> rw [Bool.or_false] at hbf
    · have hf_eq : f e b = Set.univ := by ext x; by_cases hx : x = c <;> simp [f, hx, hbt, hbf]
      rw [hf_eq]; exact MeasurableSet.univ
    · have hf_eq : f e b = {c} := by ext x; by_cases hx : x = c <;> simp [f, hx, hbt, hbf]
      rw [hf_eq]; exact measurableSet_singleton c
    · have hf_eq : f e b = ({c} : Set C)ᶜ := by
        ext x; by_cases hx : x = c <;> simp [f, hx, hbt, hbf]
      rw [hf_eq]; exact (measurableSet_singleton c).compl
    · have hf_eq : f e b = ∅ := by ext x; by_cases hx : x = c <;> simp [f, hx, hbt, hbf]
      rw [hf_eq]; exact MeasurableSet.empty
  let B : (s → Bool) → Set (G.edgeSet → Bool) := fun b ↦ {ω | ∀ e : s, ω e.1 = b e}
  let E : (s → Bool) → Set (V → C) :=
    fun b ↦ {η | ∀ e : s, η ((treeChildEdgeEquiv hG o).symm e.1).1 ∈ f e.1 (b e)}
  have hpre : Y ⁻¹' (Set.pi (s : Set G.edgeSet) t) = ⋃ b : s → Bool, B b ×ˢ E b := by
    ext ⟨ω, η⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_prod,
      B, E, f, Set.mem_ofPred_eq, Y, edgeTreeY_apply]
    refine ⟨fun h ↦ ⟨fun e ↦ ω e.1, fun _ ↦ rfl, fun e ↦ h e.1 e.2⟩,
      fun ⟨b, hb, hη⟩ e he ↦ ?_⟩
    have hη' := hη ⟨e, he⟩
    rw [← hb ⟨e, he⟩] at hη'
    exact hη'
  have hmB : ∀ b : s → Bool, MeasurableSet (B b) := fun b ↦ by
    have hB_int : B b = ⋂ e : s, (fun ω : G.edgeSet → Bool ↦ ω e.1) ⁻¹' {b e} := by
      ext ω; simp [B]
    rw [hB_int]
    exact MeasurableSet.iInter fun e ↦ (measurable_pi_apply e.1) (measurableSet_singleton _)
  have hmE : ∀ b : s → Bool, MeasurableSet (E b) := fun b ↦ by
    have hE_int : E b = ⋂ e : s,
        (fun η : V → C ↦ η ((treeChildEdgeEquiv hG o).symm e.1).1) ⁻¹' f e.1 (b e) := by
      ext η; simp [E]
    rw [hE_int]
    exact MeasurableSet.iInter fun e ↦ (measurable_pi_apply _) (hmf e.1 (b e))
  have hdisj : Pairwise fun b₁ b₂ : s → Bool ↦ Disjoint (B b₁ ×ˢ E b₁) (B b₂ ×ˢ E b₂) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    rintro ⟨ω, η⟩ ⟨h1, _⟩ ⟨h2, _⟩
    apply hne; ext e; exact (h1 e).symm.trans (h2 e)
  rw [hpre, measure_iUnion hdisj fun b ↦ (hmB b).prod (hmE b), tsum_fintype]
  have hterm : ∀ b : s → Bool, P (B b ×ˢ E b) =
      ∏ e : s, bernoulliMeasure true false p {b e} * ν (f e.1 (b e)) := fun b ↦ by
    rw [Measure.prod_prod]
    have hB_eq : B b = Set.pi (s : Set G.edgeSet) (fun e ↦
        if h : e ∈ s then {b ⟨e, h⟩} else Set.univ) := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
      refine ⟨fun h e he ↦ by simp [he, h ⟨e, he⟩], fun h ⟨e, he⟩ ↦ by simpa [he] using h e he⟩
    have hB_meas : G.bondMeasure p (B b) = ∏ e : s, bernoulliMeasure true false p {b e} := by
      rw [hB_eq, G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
        Measure.infinitePi_pi _ fun e he ↦ by simp [he]]
      rw [← Finset.prod_coe_sort s]
      refine Finset.prod_congr rfl fun e _ ↦ by simp [e.2]
    let g_v : s → V := fun e ↦ ((treeChildEdgeEquiv hG o).symm e.1).1
    have hgv_inj : Function.Injective g_v := fun e₁ e₂ h ↦ Subtype.ext <|
      (treeChildEdgeEquiv hG o).symm.injective (Subtype.ext h)
    let Vsub : Finset V := Finset.univ.image g_v
    have hE_eq : E b = Set.pi (Vsub : Set V) (fun v ↦
        if h : ∃ e : s, g_v e = v then f (Classical.choose h).1 (b (Classical.choose h))
        else Set.univ) := by
      ext η
      simp only [E, Vsub, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_range]
      refine ⟨fun h v ⟨e, he⟩ ↦ ?_, fun h e ↦ ?_⟩
      · subst he
        have hex : ∃ e' : s, g_v e' = g_v e := ⟨e, rfl⟩
        have hch : Classical.choose hex = e := hgv_inj (Classical.choose_spec hex)
        simp only [hex, ↓reduceDIte, hch]; exact h e
      · have hex : ∃ e' : s, g_v e' = g_v e := ⟨e, rfl⟩
        have hch : Classical.choose hex = e := hgv_inj (Classical.choose_spec hex)
        have h' := h (g_v e) ⟨e, rfl⟩
        simp only [hex, ↓reduceDIte, hch] at h'; exact h'
    have hE_meas : (Measure.infinitePi fun _ : V ↦ ν) (E b) = ∏ e : s, ν (f e.1 (b e)) := by
      rw [hE_eq, Measure.infinitePi_pi]
      · rw [Finset.prod_image (fun e₁ _ e₂ _ h ↦ hgv_inj h)]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        have hex : ∃ e' : s, g_v e' = g_v e := ⟨e, rfl⟩
        have hch : Classical.choose hex = e := hgv_inj (Classical.choose_spec hex)
        simp only [hex, ↓reduceDIte, hch]
      · intro v _; split_ifs with hex
        · exact hmf _ _
        · exact MeasurableSet.univ
    rw [hB_meas, hE_meas, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.prod_coe_sort s fun e ↦ bernoulliMeasure true false pt (t e)]
  rw [← Fintype.prod_sum (fun (e : s) (b₀ : Bool) ↦
    bernoulliMeasure true false p {b₀} * ν (f e.1 b₀))]
  refine Finset.prod_congr rfl fun ⟨e, _⟩ _ ↦ ?_
  rw [Fintype.sum_bool]
  have hp_t : bernoulliMeasure true false p {true} = (unitInterval.toNNReal p : ℝ≥0∞) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
  have hp_f : bernoulliMeasure true false p {false} = (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
  have ha_eq : (unitInterval.toNNReal a : ℝ≥0∞) = ν {c} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _),
      ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg]
    congr 1
  have hac_eq : (unitInterval.toNNReal (σ a) : ℝ≥0∞) = ν ({c} : Set C)ᶜ := by
    have hprob := prob_compl_eq_one_sub (μ := ν) (measurableSet_singleton c)
    rw [← ha_eq] at hprob
    have hsum1 : (unitInterval.toNNReal a : ℝ≥0∞) + (unitInterval.toNNReal (σ a) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add]
      congr 1; ext; simp
    have h1 :
        (1 : ℝ≥0∞) - (unitInterval.toNNReal a : ℝ≥0∞) = (unitInterval.toNNReal (σ a) : ℝ≥0∞) := by
      rw [← hsum1, ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
    exact (hprob.trans h1).symm
  have hpt_t : bernoulliMeasure true false pt {true} =
      (unitInterval.toNNReal p : ℝ≥0∞) +
        (unitInterval.toNNReal (σ p) : ℝ≥0∞) * (unitInterval.toNNReal a : ℝ≥0∞) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem pt (measurableSet_singleton true) rfl (by simp)]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1; ext; simp [pt]; ring
  have hpt_f : bernoulliMeasure true false pt {false} =
      (unitInterval.toNNReal (σ p) : ℝ≥0∞) * (unitInterval.toNNReal (σ a) : ℝ≥0∞) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem pt (measurableSet_singleton false) (by simp) rfl]
    rw [← ENNReal.coe_mul]
    congr 1; ext; simp [pt]
  by_cases ht1 : true ∈ t e <;> by_cases hf1 : false ∈ t e
  · have hft : f e true = Set.univ := by ext x; simp [f, ht1]
    have hff : f e false = Set.univ := by ext x; by_cases hx : x = c <;> simp [f, hx, ht1, hf1]
    have hte : t e = Set.univ := by ext b; cases b <;> simp [ht1, hf1]
    rw [hft, hff, hte, measure_univ, measure_univ, mul_one, mul_one, hp_t, hp_f]
    rw [← ENNReal.coe_add]; congr 1; ext; simp
  · have hft : f e true = Set.univ := by ext x; simp [f, ht1]
    have hff : f e false = {c} := by ext x; by_cases hx : x = c <;> simp [f, hx, ht1, hf1]
    have hte : t e = {true} := by ext b; cases b <;> simp [ht1, hf1]
    rw [hft, hff, hte, measure_univ, mul_one, hp_t, hp_f, ← ha_eq, hpt_t]
  · have hft : f e true = ∅ := by ext x; simp [f, ht1]
    have hff : f e false = ({c} : Set C)ᶜ := by
      ext x; by_cases hx : x = c <;> simp [f, hx, ht1, hf1]
    have hte : t e = {false} := by ext b; cases b <;> simp [ht1, hf1]
    rw [hft, hff, hte, measure_empty, mul_zero, zero_add, hp_f, ← hac_eq, hpt_f]
  · have hft : f e true = ∅ := by ext x; simp [f, ht1]
    have hff : f e false = ∅ := by ext x; by_cases hx : x = c <;> simp [f, hx, ht1, hf1]
    have hte : t e = ∅ := by ext b; cases b <;> simp [ht1, hf1]
    simp [hft, hff, hte]

/-- **Rooted-Tree DaC Coupling**: on a locally finite rooted tree `(G, o)`, under the pinned
Divide-and-Color measure `G.dacPinnedMeasure p ν o c`, the monochromatic cluster of color `c` at
`o` has the exact same infinitude probability as the Bernoulli bond percolation open cluster at `o`
under effective parameter `dacEffProb p ⟨ν.real {c}, ...⟩`. -/
theorem IsTree.dacPinnedMeasure_infColorCluster_eq {G : SimpleGraph V} [Countable V]
    [G.LocallyFinite] [MeasurableSingletonClass C] (hG : G.IsTree) (o : V) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] (c : C) :
    (G.dacPinnedMeasure p ν o c) {col : V → C | (G.dacColorCluster col c o).Infinite} =
      G.bondMeasure (dacEffProb p ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩)
        (G.bondInfClusterEvent o) := by
  let P := (G.bondMeasure p).prod (Measure.infinitePi fun _ : V ↦ ν)
  let colTree : (G.edgeSet → Bool) × (V → C) → V → C := fun q v ↦ by
    classical
    exact if v ∈ G.bondCluster q.1 o then c else q.2 (treeClusterRoot hG o q.1 v)
  have hmcol : Measurable colTree := measurable_repPinnedColoring G o c
    (treeClusterRoot hG o) (measurableSet_treeClusterRoot_eq hG o)
  have hrep_pin : G.dacPinnedMeasure p ν o c = P.map colTree :=
    (G.dacPinnedMeasure_eq_of_clusterChoice p ν o c (treeClusterRoot hG o)
      (measurableSet_treeClusterRoot_eq hG o) (treeClusterRoot_eq_iff hG o)).symm
  let Y := edgeTreeY hG o c
  have hmY : Measurable Y := measurable_edgeTreeY hG o c
  have hY_law := prod_map_edgeTreeY_eq_bondMeasure hG o p ν c
  have hpre_eq : colTree ⁻¹' {col : V → C | (G.dacColorCluster col c o).Infinite} =
      Y ⁻¹' (G.bondInfClusterEvent o) := by
    ext ⟨ω, η⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, G.mem_bondInfClusterEvent]
    have hset : G.dacColorCluster (colTree (ω, η)) c o = G.bondCluster (Y (ω, η)) o := by
      ext u; exact cluster_pointwise_iff_treeCoupling hG o c ω η u
    rw [hset]
  rw [hrep_pin, Measure.map_apply hmcol (G.measurableSet_dacColorCluster_infinite c o),
    hpre_eq, ← Measure.map_apply hmY (G.measurableSet_bondInfClusterEvent o)]
  exact congrArg (fun m ↦ m (G.bondInfClusterEvent o)) hY_law

/-- Real-valued root-cluster probability identity for `SimpleGraph.dacPinnedMeasure` on a locally
finite rooted tree `(G, o)`. -/
theorem IsTree.dacPinnedMeasure_real_infColorCluster_eq {G : SimpleGraph V} [Countable V]
    [G.LocallyFinite] [MeasurableSingletonClass C] (hG : G.IsTree) (o : V) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] (c : C) :
    (G.dacPinnedMeasure p ν o c).real {col : V → C | (G.dacColorCluster col c o).Infinite} =
      G.bondTheta (dacEffProb p ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩) o := by
  rw [Measure.real, hG.dacPinnedMeasure_infColorCluster_eq o p ν c, G.bondTheta_def]
  unfold Measure.real
  rfl

/-- Real-valued root-cluster probability identity for unpinned `SimpleGraph.dacMeasure` on a
locally finite rooted tree `(G, o)`:
`(G.dacMeasure p ν).real {col | (G.dacColorCluster col c o).Infinite} = ν.real {c} * bondTheta`.
-/
theorem IsTree.dacMeasure_real_infColorCluster_eq {G : SimpleGraph V} [Countable V]
    [G.LocallyFinite] [MeasurableSingletonClass C] (hG : G.IsTree) (o : V) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] (c : C) :
    (G.dacMeasure p ν).real {col : V → C | (G.dacColorCluster col c o).Infinite} =
      ν.real {c} *
        G.bondTheta (dacEffProb p ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩) o := by
  have hsub : {col : V → C | (G.dacColorCluster col c o).Infinite} ⊆ {col : V → C | col o = c} :=
    fun col hinf ↦ by
      obtain ⟨u, hu⟩ := hinf.nonempty
      rw [G.mem_dacColorCluster_iff] at hu
      obtain ⟨w, hw⟩ := hu
      exact hw o w.start_mem_support
  have hinter : {col : V → C | (G.dacColorCluster col c o).Infinite} =
      {col : V → C | (G.dacColorCluster col c o).Infinite} ∩ {col : V → C | col o = c} :=
    (Set.inter_eq_left.mpr hsub).symm
  rw [Measure.real, hinter, G.dacMeasure_inter_eval_eq p ν o c
      (G.measurableSet_dacColorCluster_infinite c o),
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
    hG.dacPinnedMeasure_real_infColorCluster_eq o p ν c]

/-- Pinned survival criterion on any locally finite tree `(G, o)`: the root color cluster is
infinite with positive `dacPinnedMeasure` probability iff `0 < G.bondTheta pt o`. -/
theorem IsTree.dacPinnedMeasure_infColorCluster_pos_iff {G : SimpleGraph V} [Countable V]
    [G.LocallyFinite] [MeasurableSingletonClass C] (hG : G.IsTree) (o : V) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] (c : C) :
    0 < (G.dacPinnedMeasure p ν o c) {col : V → C | (G.dacColorCluster col c o).Infinite} ↔
      0 < G.bondTheta (dacEffProb p ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩) o := by
  rw [hG.dacPinnedMeasure_infColorCluster_eq o p ν c, G.bondTheta_def]
  change 0 < G.bondMeasure _ _ ↔ 0 < ((G.bondMeasure _ _).toReal)
  exact ⟨fun h ↦ ENNReal.toReal_pos h.ne' (measure_ne_top _ _),
    fun h ↦ (ENNReal.ofReal_pos.mpr h).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))⟩

/-- **Häggström (2001), Propositions 2.7 and 2.8**: on a locally finite tree `G`, if color `c`
has positive weight `0 < ν.real {c}`, then `G.dacMeasure p ν` admits an infinite monochromatic
component of color `c` with positive probability iff Bernoulli bond percolation at effective
parameter `pt = 1 - (1 - p)(1 - ν.real {c})` admits an infinite open cluster with positive
probability. -/
theorem IsTree.dacMeasure_exists_infColorCluster_pos_iff {G : SimpleGraph V} [Countable V]
    [G.LocallyFinite] [MeasurableSingletonClass C] (hG : G.IsTree) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] {c : C} (hc : 0 < ν.real {c}) :
    0 < (G.dacMeasure p ν) {col : V → C | ∃ v : V, (G.dacColorCluster col c v).Infinite} ↔
      0 < G.bondMeasure (dacEffProb p ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩)
        G.bondGlobalInfEvent := by
  let pt := dacEffProb p ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩
  have hL : 0 < (G.dacMeasure p ν) {col : V → C | ∃ v : V, (G.dacColorCluster col c v).Infinite} ↔
      ∃ v : V, 0 < (G.dacMeasure p ν) {col : V → C | (G.dacColorCluster col c v).Infinite} := by
    have huL : {col : V → C | ∃ v : V, (G.dacColorCluster col c v).Infinite} =
        ⋃ v : V, {col : V → C | (G.dacColorCluster col c v).Infinite} := by ext col; simp
    rw [huL]
    refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · by_contra hall
      push Not at hall
      have h0 : ∀ v : V, (G.dacMeasure p ν) {col : V → C | (G.dacColorCluster col c v).Infinite} =
          0 := fun v ↦ le_antisymm (hall v) bot_le
      exact h.ne' (measure_iUnion_null h0)
    · exact hv.trans_le (measure_mono fun col hcol ↦ Set.mem_iUnion.mpr ⟨v, hcol⟩)
  have hR : 0 < G.bondMeasure pt G.bondGlobalInfEvent ↔
      ∃ v : V, 0 < G.bondMeasure pt (G.bondInfClusterEvent v) := by
    have huR : G.bondGlobalInfEvent = ⋃ v : V, G.bondInfClusterEvent v := by
      ext ω; simp [G.mem_bondGlobalInfEvent, G.mem_bondInfClusterEvent]
    rw [huR]
    refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · by_contra hall
      push Not at hall
      have h0 : ∀ v : V, G.bondMeasure pt (G.bondInfClusterEvent v) = 0 :=
        fun v ↦ le_antisymm (hall v) bot_le
      exact h.ne' (measure_iUnion_null h0)
    · exact hv.trans_le (measure_mono fun ω hω ↦ Set.mem_iUnion.mpr ⟨v, hω⟩)
  rw [hL, hR]
  refine exists_congr fun v ↦ ?_
  have h1 : 0 < (G.dacMeasure p ν) {col : V → C | (G.dacColorCluster col c v).Infinite} ↔
      0 < (G.dacMeasure p ν).real {col : V → C | (G.dacColorCluster col c v).Infinite} := by
    rw [Measure.real]
    exact ⟨fun h ↦ ENNReal.toReal_pos h.ne' (measure_ne_top _ _),
      fun h ↦ (ENNReal.ofReal_pos.mpr h).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))⟩
  have h2 : 0 < G.bondMeasure pt (G.bondInfClusterEvent v) ↔ 0 < G.bondTheta pt v := by
    rw [G.bondTheta_def, Measure.real]
    exact ⟨fun h ↦ ENNReal.toReal_pos h.ne' (measure_ne_top _ _),
      fun h ↦ (ENNReal.ofReal_pos.mpr h).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))⟩
  rw [h1, h2, hG.dacMeasure_real_infColorCluster_eq v p ν c]
  exact mul_pos_iff_of_pos_left hc

/-- Exact same-color-as-root infinite-cluster probability on a locally finite rooted tree `(G, o)`
for countable measurable-singleton colors `C`. -/
theorem IsTree.dacMeasure_infSameAsRoot_eq {G : SimpleGraph V} [Countable V] [G.LocallyFinite]
    [Countable C] [MeasurableSingletonClass C] (hG : G.IsTree) (o : V) (p : unitInterval)
    (ν : Measure C) [IsProbabilityMeasure ν] :
    (G.dacMeasure p ν) {col : V → C | (G.dacColorCluster col (col o) o).Infinite} =
      ∑' c : C, ν {c} *
        G.bondMeasure (dacEffProb p ⟨ν.real {c}, measureReal_nonneg, measureReal_le_one⟩)
          (G.bondInfClusterEvent o) := by
  let E : C → Set (V → C) := fun c ↦ {col : V → C | (G.dacColorCluster col c o).Infinite}
  have hU : {col : V → C | (G.dacColorCluster col (col o) o).Infinite} = ⋃ c : C, E c := by
    ext col
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    refine ⟨fun h ↦ ⟨col o, h⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨u, hu⟩ := hc.nonempty
    rw [G.mem_dacColorCluster_iff] at hu
    obtain ⟨w, hw⟩ := hu
    have hco : col o = c := hw o w.start_mem_support
    rwa [hco]
  have hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (E c₁) (E c₂) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro col h₁ h₂
    obtain ⟨u₁, hu₁⟩ := h₁.nonempty
    obtain ⟨u₂, hu₂⟩ := h₂.nonempty
    rw [G.mem_dacColorCluster_iff] at hu₁ hu₂
    obtain ⟨w₁, hw₁⟩ := hu₁
    obtain ⟨w₂, hw₂⟩ := hu₂
    exact hne ((hw₁ o w₁.start_mem_support).symm.trans (hw₂ o w₂.start_mem_support))
  rw [hU, measure_iUnion hdisj fun c ↦ G.measurableSet_dacColorCluster_infinite c o]
  refine tsum_congr fun c ↦ ?_
  have hinter : E c = E c ∩ {col : V → C | col o = c} := by
    refine (Set.inter_eq_left.mpr fun col hcol ↦ ?_).symm
    obtain ⟨u, hu⟩ := hcol.nonempty
    rw [G.mem_dacColorCluster_iff] at hu
    obtain ⟨w, hw⟩ := hu
    exact hw o w.start_mem_support
  rw [hinter, G.dacMeasure_inter_eval_eq p ν o c (G.measurableSet_dacColorCluster_infinite c o),
    hG.dacPinnedMeasure_infColorCluster_eq o p ν c]

/-- Sharpness witness for `0 < ν.real {c}` in
`IsTree.dacMeasure_exists_infColorCluster_pos_iff`: on `homogeneousTree 2` with `p = 3/4` and
atom `ν = Measure.dirac (1 : Fin 2)`, `pt = 3/4 > 1/2` produces an infinite bond cluster a.s.,
whereas color `0` has probability `0` of an infinite DaC cluster. -/
theorem exists_dacMeasure_infColorCluster_zero_of_measure_singleton_zero :
    let G := homogeneousTree 2
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let ν : Measure (Fin 2) := Measure.dirac 1
    let pt := dacEffProb p ⟨ν.real {0}, measureReal_nonneg, measureReal_le_one⟩
    0 < G.bondMeasure pt G.bondGlobalInfEvent ∧
      G.dacMeasure p ν {col : (SphericallySymmetricVertex fun _ ↦ 2) → Fin 2 |
        ∃ v, (G.dacColorCluster col 0 v).Infinite} = 0 := by
  intro G p ν pt
  have hν0 : ν.real {0} = 0 := by simp [ν, Measure.real]
  have hpt : pt = p := Subtype.ext (by simp [pt, hν0])
  have hpos_theta : 0 < G.bondTheta p (.root _) :=
    exists_homogeneousTree_two_phase_witness.2.2
  have hpos_global : 0 < G.bondMeasure pt G.bondGlobalInfEvent := by
    rw [hpt]
    refine lt_of_lt_of_le ?_ (measure_mono fun ω hω ↦
      (G.mem_bondGlobalInfEvent ω).mpr ⟨.root _, (G.mem_bondInfClusterEvent _ _).mp hω⟩)
    rw [G.bondTheta_def, Measure.real] at hpos_theta
    exact (ENNReal.ofReal_pos.mpr hpos_theta).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  refine ⟨hpos_global, ?_⟩
  have hu : {col : (SphericallySymmetricVertex fun _ ↦ 2) → Fin 2 |
      ∃ v, (G.dacColorCluster col 0 v).Infinite} =
      ⋃ v : SphericallySymmetricVertex fun _ ↦ 2,
        {col | (G.dacColorCluster col 0 v).Infinite} := by ext col; simp
  rw [hu]
  refine measure_iUnion_null fun v ↦ ?_
  have hreal0 : (G.dacMeasure p ν).real {col | (G.dacColorCluster col 0 v).Infinite} = 0 := by
    rw [(isTree_homogeneousTree 2).dacMeasure_real_infColorCluster_eq v p ν 0]
    conv_lhs => arg 1; rw [hν0]
    rw [zero_mul]
  rw [Measure.real] at hreal0
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)

end TreeCouplingMeas

end SimpleGraph
