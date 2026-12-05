module

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.Partition

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Canonical Weighted Independent Set, Binary Weight Verification, and $\mathrm{NP}$-Completeness

Formalizes the maximum-weight independent set functional (`SimpleGraph.maxIndepSetWeight`) and the
canonical binary-encoded Weighted Independent Set (equivalently, Weighted Stable Set) decision
problem (`Computability.WeightedIndependentSetInstance`,
`Computability.weightedIndependentSetLanguage`) under `Computability.encodeWeightedIndependentSet`.
Establishes polynomial-time binary list indexing, unary-to-binary conversion, and instance
extractors, proves unconditional $\mathrm{NP}$ membership
(`Computability.weightedIndependentSetLanguage_inNP`) via deterministic polynomial-time
multi-precision binary addition and comparison on `ArrayMachine`, constructs the unit-weight
polynomial-time reduction `Computability.independentSetToWeighted` from unweighted Independent Set,
and deduces unconditional $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the
$\mathrm{P} = \mathrm{NP}$ collapse criterion strictly under standard Lean axioms.

## Main declarations

- **Maximum-weight independent set functional (`SimpleGraph.*`)**:
  `SimpleGraph.maxIndepSetWeight`, `SimpleGraph.IsIndepSet.sum_le_maxIndepSetWeight`,
  `SimpleGraph.exists_isIndepSet_sum_eq_maxIndepSetWeight`, `SimpleGraph.maxIndepSetWeight_le_iff`,
  `SimpleGraph.le_maxIndepSetWeight_iff`, `SimpleGraph.maxIndepSetWeight_zero`,
  `SimpleGraph.maxIndepSetWeight_one`, `SimpleGraph.maxIndepSetWeight_bot`.
- **Carrier, binary encoding, language, & witnesses (`Computability.*`)**:
  `Computability.WeightedIndependentSetInstance`,
  `Computability.WeightedIndependentSetInstance.toFinGraph`,
  `Computability.encodeWeightedIndependentSet`,
  `Computability.encodeWeightedIndependentSet_injective`,
  `Computability.length_encodeWeightedIndependentSet`,
  `Computability.weightedIndependentSetLanguage`,
  `Computability.mem_weightedIndependentSetLanguage_iff_le_maxIndepSetWeight`,
  `Computability.mem_weightedIndependentSetLanguage_of_target_eq_zero`,
  `Computability.yesWitnessWeightedIndependentSet`, `Computability.noWitnessWeightedIndependentSet`,
  `Computability.yesWitnessWeightedIndependentSet_beats_max_card`,
  `Computability.exists_mem_and_not_mem_weightedIndependentSetLanguage`.
- **Binary list extractors, unary-to-binary conversion, & $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_getD_encodeBinaryNatList`,
  `Computability.computableInPolyTime_tail_encodeBinaryNatList`,
  `Computability.computableInPolyTime_unary_to_encodeBinaryNat`,
  `Computability.computableInPolyTime_toFinGraph_weightedIndependentSet`,
  `Computability.computableInPolyTime_numVertices_weightedIndependentSet`,
  `Computability.computableInPolyTime_weightList_weightedIndependentSet`,
  `Computability.computableInPolyTime_encodeBinaryWeights_weightedIndependentSet`,
  `Computability.computableInPolyTime_vertexWeights_weightedIndependentSet`,
  `Computability.computableInPolyTime_target_weightedIndependentSet`,
  `Computability.computableInPolyTime_weightAt_weightedIndependentSet`,
  `Computability.weightedIndependentSetLanguage_inNP`.
- **Karp reduction & unconditional $\mathrm{NP}$-completeness**:
  `Computability.independentSetToWeighted`, `Computability.independentSetToWeighted_mem_iff`,
  `Computability.computableInPolyTime_independentSetToWeighted`,
  `Computability.polyTimeManyOneReducible_independentSet_weightedIndependentSet`,
  `Computability.polyTimeManyOneReducible_threeSAT_weightedIndependentSet`,
  `Computability.weightedIndependentSetLanguage_isNPHard`,
  `Computability.weightedIndependentSetLanguage_isNPComplete`,
  `Computability.inP_weightedIndependentSetLanguage_iff_eq`,
  `Computability.independentSetToWeighted_yesWitness_mem`,
  `Computability.independentSetToWeighted_noWitness_not_mem`.
-/

@[expose] public section

/-! ### Section 1: Maximum-Weight Independent Set Functional (`SimpleGraph.*`) -/

namespace SimpleGraph

private lemma indepWeightSet_nonempty {V : Type*} (G : SimpleGraph V) (w : V → ℕ) :
    ((fun s : Finset V ↦ ∑ v ∈ s, w v) '' {s : Finset V | G.IsIndepSet (s : Set V)}).Nonempty :=
  ⟨0, ∅, fun _ hu ↦ False.elim (by simp at hu), Finset.sum_empty⟩

/-- Maximum total vertex weight of an independent set in a simple graph `G` with respect to
vertex weights `w : V → ℕ`, defined as the supremum of `∑ v ∈ s, w v` over all independent finite
subsets `s : Finset V`. -/
noncomputable def maxIndepSetWeight {V : Type*} (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sSup ((fun s : Finset V ↦ ∑ v ∈ s, w v) '' {s : Finset V | G.IsIndepSet (s : Set V)})

lemma maxIndepSetWeight_def {V : Type*} (G : SimpleGraph V) (w : V → ℕ) :
    G.maxIndepSetWeight w =
      sSup ((fun s : Finset V ↦ ∑ v ∈ s, w v) '' {s : Finset V | G.IsIndepSet (s : Set V)}) := rfl

section MaxIndepSetWeight
variable {V : Type*} [Finite V]

private lemma indepWeightSet_bddAbove (G : SimpleGraph V) (w : V → ℕ) :
    BddAbove ((fun s : Finset V ↦ ∑ v ∈ s, w v) '' {s : Finset V | G.IsIndepSet (s : Set V)}) := by
  classical
  let _ := Fintype.ofFinite V
  exact ⟨∑ v : V, w v, fun _ ⟨_, _, hsum⟩ ↦
    hsum ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _⟩

/-- Every independent finite vertex set `s` in `G` has total weight bounded by
`G.maxIndepSetWeight w`. -/
theorem IsIndepSet.sum_le_maxIndepSetWeight {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsIndepSet (s : Set V)) (w : V → ℕ) :
    ∑ v ∈ s, w v ≤ G.maxIndepSetWeight w :=
  le_csSup (indepWeightSet_bddAbove G w) ⟨s, hs, rfl⟩

/-- `G.maxIndepSetWeight w` is attained by some independent finite vertex set `s : Finset V`. -/
theorem exists_isIndepSet_sum_eq_maxIndepSetWeight (G : SimpleGraph V) (w : V → ℕ) :
    ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ ∑ v ∈ s, w v = G.maxIndepSetWeight w := by
  classical
  let _ := Fintype.ofFinite V
  let F : Finset (Finset V) := Finset.univ.filter fun s ↦ G.IsIndepSet (s : Set V)
  have h0 : (∅ : Finset V) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, fun _ hu ↦ False.elim (by simp at hu)⟩
  obtain ⟨s, hsF, hmax⟩ := Finset.exists_max_image F (fun t ↦ ∑ v ∈ t, w v) ⟨∅, h0⟩
  have hs : G.IsIndepSet (s : Set V) := (Finset.mem_filter.mp hsF).2
  refine ⟨s, hs, le_antisymm (hs.sum_le_maxIndepSetWeight w) ?_⟩
  rw [maxIndepSetWeight_def]
  exact csSup_le (indepWeightSet_nonempty G w) fun x ⟨t, ht, hsum⟩ ↦ by
    rw [← hsum]
    exact hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)

/-- Upper-bound characterization of `G.maxIndepSetWeight w`. -/
theorem maxIndepSetWeight_le_iff (G : SimpleGraph V) (w : V → ℕ) {k : ℕ} :
    G.maxIndepSetWeight w ≤ k ↔
      ∀ s : Finset V, G.IsIndepSet (s : Set V) → ∑ v ∈ s, w v ≤ k :=
  ⟨fun h s hs ↦ (hs.sum_le_maxIndepSetWeight w).trans h,
   fun h ↦ csSup_le (indepWeightSet_nonempty G w) fun x ⟨s, hs, hsum⟩ ↦ by
     rw [← hsum]; exact h s hs⟩

/-- Lower-bound characterization of `G.maxIndepSetWeight w`: `k ≤ G.maxIndepSetWeight w` holds if
and only if `G` admits an independent set of weight at least `k`. -/
theorem le_maxIndepSetWeight_iff (G : SimpleGraph V) (w : V → ℕ) {k : ℕ} :
    k ≤ G.maxIndepSetWeight w ↔
      ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ k ≤ ∑ v ∈ s, w v :=
  ⟨fun hk ↦ let ⟨s, hs, hsum⟩ := G.exists_isIndepSet_sum_eq_maxIndepSetWeight w
    ⟨s, hs, hk.trans_eq hsum.symm⟩,
   fun ⟨_, hs, hk⟩ ↦ hk.trans (hs.sum_le_maxIndepSetWeight w)⟩

/-- Zero vertex weights yield maximum independent-set weight `0`. -/
@[simp, grind =]
theorem maxIndepSetWeight_zero (G : SimpleGraph V) : G.maxIndepSetWeight (fun _ ↦ 0) = 0 :=
  Nat.eq_zero_of_le_zero ((G.maxIndepSetWeight_le_iff _).mpr fun _ _ ↦ by simp)

/-- Unit vertex weights recover the unweighted independence number `G.indepNum`. -/
@[simp, grind =]
theorem maxIndepSetWeight_one (G : SimpleGraph V) :
    G.maxIndepSetWeight (fun _ ↦ 1) = G.indepNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hsum⟩ := G.exists_isIndepSet_sum_eq_maxIndepSetWeight (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    exact hsum ▸ hs.card_le_indepNum
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hle := hs.isIndepSet.sum_le_maxIndepSetWeight (fun _ ↦ 1)
    simpa [hs.card_eq] using hle

end MaxIndepSetWeight

/-- On the edgeless graph `⊥` over a `Fintype`, `maxIndepSetWeight` sums all vertex weights. -/
@[simp]
theorem maxIndepSetWeight_bot {V : Type*} [Fintype V] (w : V → ℕ) :
    (⊥ : SimpleGraph V).maxIndepSetWeight w = ∑ v : V, w v := by
  refine le_antisymm ((maxIndepSetWeight_le_iff ⊥ w).mpr fun s _ ↦ ?_) ?_
  · classical exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  · have hindep : (⊥ : SimpleGraph V).IsIndepSet ((Finset.univ : Finset V) : Set V) :=
      fun _ _ _ _ _ h ↦ h
    exact hindep.sum_le_maxIndepSetWeight w

end SimpleGraph

/-! ### Section 2: Carrier, Binary Encoding, Decision Language, and Concrete Witnesses -/

namespace Computability

/-- Canonical carrier for the Weighted Independent Set (equivalently, Weighted Stable Set)
decision problem: a finite simple graph `graph : SimpleGraph (Fin numVertices)` on
`numVertices : ℕ` vertices equipped with vertex weights `weight : Fin numVertices → ℕ` and a target
weight threshold `target : ℕ`. -/
structure WeightedIndependentSetInstance where
  /-- The number of vertices in the graph. -/
  numVertices : ℕ
  /-- The underlying simple graph on `Fin numVertices`. -/
  graph : SimpleGraph (Fin numVertices)
  /-- The nonnegative integer vertex weight assignment `Fin numVertices → ℕ`. -/
  weight : Fin numVertices → ℕ
  /-- The target independent-set weight threshold. -/
  target : ℕ

/-- Extensionality for `WeightedIndependentSetInstance`. -/
@[ext]
theorem WeightedIndependentSetInstance.ext {I₁ I₂ : WeightedIndependentSetInstance}
    (hn : I₁.numVertices = I₂.numVertices) (hg : HEq I₁.graph I₂.graph)
    (hw : HEq I₁.weight I₂.weight) (ht : I₁.target = I₂.target) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hg hw ht; subst hn; cases hg; cases hw; subst ht; rfl

namespace WeightedIndependentSetInstance

/-- Underlying `SimpleGraph.FinGraph` `⟨I.numVertices, I.graph⟩` of `I`. -/
def toFinGraph (I : WeightedIndependentSetInstance) : SimpleGraph.FinGraph :=
  ⟨I.numVertices, I.graph⟩

lemma toFinGraph_def (I : WeightedIndependentSetInstance) :
    I.toFinGraph = ⟨I.numVertices, I.graph⟩ := rfl

@[simp, grind =]
lemma toFinGraph_fst (I : WeightedIndependentSetInstance) : I.toFinGraph.1 = I.numVertices := rfl

@[simp, grind =]
lemma toFinGraph_snd (I : WeightedIndependentSetInstance) : I.toFinGraph.2 = I.graph := rfl

end WeightedIndependentSetInstance

/-- Canonical binary encoding of `I : WeightedIndependentSetInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph I.toFinGraph` with the prefix-free 2-bit
delimited binary list encoding `encodeBinaryNatList (I.target :: List.ofFn I.weight)`. -/
noncomputable def encodeWeightedIndependentSet
    (I : WeightedIndependentSetInstance) : List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList
    (I.toFinGraph, I.target :: List.ofFn I.weight)

lemma encodeWeightedIndependentSet_def (I : WeightedIndependentSetInstance) :
    encodeWeightedIndependentSet I =
      encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList
        (I.toFinGraph, I.target :: List.ofFn I.weight) := rfl

@[simp, grind =]
lemma encodeWeightedIndependentSet_apply (I : WeightedIndependentSetInstance) :
    encodeWeightedIndependentSet I =
      (SimpleGraph.encodeFinGraph I.toFinGraph).map Sum.inl ++
        (encodeBinaryNatList (I.target :: List.ofFn I.weight)).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph encodeBinaryNatList
    I.toFinGraph (I.target :: List.ofFn I.weight)

@[grind =]
lemma length_encodeWeightedIndependentSet (I : WeightedIndependentSetInstance) :
    (encodeWeightedIndependentSet I).length =
      I.numVertices * I.numVertices +
        (encodeBinaryNatList (I.target :: List.ofFn I.weight)).length := by simp

/-- `encodeWeightedIndependentSet` is injective on `WeightedIndependentSetInstance`. -/
theorem encodeWeightedIndependentSet_injective :
    Function.Injective encodeWeightedIndependentSet := by
  rintro ⟨n₁, G₁, w₁, t₁⟩ ⟨n₂, G₂, w₂, t₂⟩ h
  have hp := PaperLib.Computability.encodeProdList_injective SimpleGraph.encodeFinGraph_injective
    encodeBinaryNatList_injective h
  obtain ⟨hfinG, hlist⟩ := Prod.mk.inj hp
  dsimp only [WeightedIndependentSetInstance.toFinGraph] at hfinG hlist
  have hn : n₁ = n₂ := congrArg Sigma.fst hfinG
  subst hn
  have hG_eq : G₁ = G₂ := eq_of_heq (Sigma.mk.inj_iff.mp hfinG).right
  subst hG_eq
  obtain ⟨rfl, hofFn⟩ := List.cons.injEq _ _ _ _ |>.mp hlist
  have hw_eq : w₁ = w₂ := List.ofFn_injective hofFn
  subst hw_eq
  rfl

/-- The canonical Weighted Independent Set decision language: instances `I` admitting an
independent vertex set `s : Finset (Fin I.numVertices)` whose total vertex weight is at least
`I.target`. -/
def weightedIndependentSetLanguage : Set WeightedIndependentSetInstance :=
  {I | ∃ s : Finset (Fin I.numVertices),
    I.graph.IsIndepSet (s : Set (Fin I.numVertices)) ∧ I.target ≤ ∑ v ∈ s, I.weight v}

lemma weightedIndependentSetLanguage_def :
    weightedIndependentSetLanguage =
      {I : WeightedIndependentSetInstance | ∃ s : Finset (Fin I.numVertices),
        I.graph.IsIndepSet (s : Set (Fin I.numVertices)) ∧ I.target ≤ ∑ v ∈ s, I.weight v} := rfl

@[simp, grind =]
lemma mem_weightedIndependentSetLanguage_iff {I : WeightedIndependentSetInstance} :
    I ∈ weightedIndependentSetLanguage ↔
      ∃ s : Finset (Fin I.numVertices),
        I.graph.IsIndepSet (s : Set (Fin I.numVertices)) ∧ I.target ≤ ∑ v ∈ s, I.weight v :=
  Iff.rfl

/-- Characterization of `weightedIndependentSetLanguage` via `SimpleGraph.maxIndepSetWeight`:
`I ∈ weightedIndependentSetLanguage` holds if and only if
`I.target ≤ I.graph.maxIndepSetWeight I.weight`. -/
theorem mem_weightedIndependentSetLanguage_iff_le_maxIndepSetWeight
    (I : WeightedIndependentSetInstance) :
    I ∈ weightedIndependentSetLanguage ↔ I.target ≤ I.graph.maxIndepSetWeight I.weight :=
  (I.graph.le_maxIndepSetWeight_iff I.weight).symm

/-- Every weighted independent set instance with `I.target = 0` belongs to
`weightedIndependentSetLanguage` (witnessed by the empty independent set). -/
theorem mem_weightedIndependentSetLanguage_of_target_eq_zero {I : WeightedIndependentSetInstance}
    (h : I.target = 0) : I ∈ weightedIndependentSetLanguage :=
  ⟨∅, fun _ hu ↦ False.elim (by simp at hu), by simp [h]⟩

/-- Concrete positive Weighted Independent Set witness on the 3-vertex path $P_3$ (`0 - 1 - 2`)
with vertex weights `(2, 5, 2)` and target `5`: the singleton center `{1}` (cardinality `1`,
weight `5`) strictly beats the unique maximum-cardinality independent set `{0, 2}` (cardinality
`2`, weight `4`). -/
def yesWitnessWeightedIndependentSet : WeightedIndependentSetInstance where
  numVertices := 3
  graph :=
    { Adj := fun u v ↦ Nat.dist u.1 v.1 = 1
      symm := ⟨fun u v h ↦ Nat.dist_comm u.1 v.1 ▸ h⟩
      loopless := ⟨fun _ h ↦ by simp at h⟩ }
  weight := fun v ↦ if v.1 = 1 then 5 else 2
  target := 5

/-- Concrete negative Weighted Independent Set witness on the 3-vertex path $P_3$ (`0 - 1 - 2`)
with vertex weights `(2, 5, 2)` and unreachable target `6`. -/
def noWitnessWeightedIndependentSet : WeightedIndependentSetInstance where
  numVertices := 3
  graph :=
    { Adj := fun u v ↦ Nat.dist u.1 v.1 = 1
      symm := ⟨fun u v h ↦ Nat.dist_comm u.1 v.1 ▸ h⟩
      loopless := ⟨fun _ h ↦ by simp at h⟩ }
  weight := fun v ↦ if v.1 = 1 then 5 else 2
  target := 6

/-- `yesWitnessWeightedIndependentSet` belongs to `weightedIndependentSetLanguage`. -/
theorem yesWitnessWeightedIndependentSet_mem :
    yesWitnessWeightedIndependentSet ∈ weightedIndependentSetLanguage := by
  rw [mem_weightedIndependentSetLanguage_iff]
  dsimp only [yesWitnessWeightedIndependentSet]
  refine ⟨{1}, ?_, by decide⟩
  intro u hu v hv hne
  obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hu)
  obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hv)
  exact (hne rfl).elim

private lemma path3_indep_weight_le_five (s : Finset (Fin 3))
    (hs : yesWitnessWeightedIndependentSet.graph.IsIndepSet (s : Set (Fin 3))) :
    ∑ v ∈ s, yesWitnessWeightedIndependentSet.weight v ≤ 5 ∧ (2 ≤ s.card →
      ∑ v ∈ s, yesWitnessWeightedIndependentSet.weight v = 4) := by
  dsimp only [yesWitnessWeightedIndependentSet] at hs ⊢
  by_cases h1 : (1 : Fin 3) ∈ s
  · have hno0 : (0 : Fin 3) ∉ s := fun h0 ↦ hs h0 h1 (by decide) (by decide)
    have hno2 : (2 : Fin 3) ∉ s := fun h2 ↦ hs h1 h2 (by decide) (by decide)
    have heq : s = {1} := by ext x; fin_cases x <;> simp [hno0, h1, hno2]
    subst heq; exact ⟨by decide, fun hc ↦ absurd hc (by decide)⟩
  · have hsub : s ⊆ ({0, 2} : Finset (Fin 3)) := fun x hx ↦ by fin_cases x <;> simp_all
    have hle := Finset.sum_le_sum_of_subset (f := fun v : Fin 3 ↦ if v.1 = 1 then 5 else 2) hsub
    have hsum02 : (∑ v ∈ ({0, 2} : Finset (Fin 3)), if v.1 = 1 then 5 else 2) = 4 := by decide
    refine ⟨hle.trans (by omega), fun hc ↦ ?_⟩
    rw [Finset.eq_of_subset_of_card_le hsub (by simpa using hc), hsum02]

/-- `noWitnessWeightedIndependentSet` does not belong to `weightedIndependentSetLanguage`. -/
theorem noWitnessWeightedIndependentSet_not_mem :
    noWitnessWeightedIndependentSet ∉ weightedIndependentSetLanguage := by
  rw [mem_weightedIndependentSetLanguage_iff]
  rintro ⟨s, hs, hle⟩
  have h5 := (path3_indep_weight_le_five s hs).1
  dsimp only [noWitnessWeightedIndependentSet, yesWitnessWeightedIndependentSet] at hle h5
  omega

/-- Explicit separation between weighted and unweighted independence on
`yesWitnessWeightedIndependentSet`: the independence number is `2`, the maximum independent-set
weight is `5`, and every independent set of cardinality at least `2` has total weight `4 < 5`. -/
theorem yesWitnessWeightedIndependentSet_beats_max_card :
    yesWitnessWeightedIndependentSet.graph.indepNum = 2 ∧
    yesWitnessWeightedIndependentSet.graph.maxIndepSetWeight
      yesWitnessWeightedIndependentSet.weight = 5 ∧
    ∀ s : Finset (Fin 3),
      yesWitnessWeightedIndependentSet.graph.IsIndepSet (s : Set (Fin 3)) →
      2 ≤ s.card → ∑ v ∈ s, yesWitnessWeightedIndependentSet.weight v = 4 := by
  have hindep02 : yesWitnessWeightedIndependentSet.graph.IsIndepSet
      (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    dsimp only [yesWitnessWeightedIndependentSet]
    intro u hu v hv hne
    simp only [Finset.coe_insert, Finset.coe_singleton] at hu hv
    rcases hu with rfl | h2 <;> rcases hv with rfl | h2'
    · exact (hne rfl).elim
    · rw [Set.mem_singleton_iff.mp h2']; decide
    · rw [Set.mem_singleton_iff.mp h2]; decide
    · rw [Set.mem_singleton_iff.mp h2, Set.mem_singleton_iff.mp h2'] at hne; exact (hne rfl).elim
  have hindepNum : yesWitnessWeightedIndependentSet.graph.indepNum = 2 := by
    dsimp only [yesWitnessWeightedIndependentSet] at hindep02 ⊢
    rw [← SimpleGraph.maxIndepSetWeight_one]
    refine le_antisymm ((SimpleGraph.maxIndepSetWeight_le_iff _ _).mpr fun s hs ↦ ?_)
      (le_trans (by decide) (hindep02.sum_le_maxIndepSetWeight (fun _ ↦ 1)))
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    by_contra hgt
    have hle_univ : s.card ≤ 3 := by simpa using s.card_le_univ
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simp; omega)
    have h0 : (0 : Fin 3) ∈ s := by simp [huniv]
    have h1 : (1 : Fin 3) ∈ s := by simp [huniv]
    exact hs h0 h1 (by decide) (by decide)
  have hmaxW : yesWitnessWeightedIndependentSet.graph.maxIndepSetWeight
      yesWitnessWeightedIndependentSet.weight = 5 :=
    le_antisymm ((SimpleGraph.maxIndepSetWeight_le_iff _ _).mpr
      fun s hs ↦ (path3_indep_weight_le_five s hs).1)
      ((mem_weightedIndependentSetLanguage_iff_le_maxIndepSetWeight
        yesWitnessWeightedIndependentSet).mp yesWitnessWeightedIndependentSet_mem)
  exact ⟨hindepNum, hmaxW, fun s hs hc ↦ (path3_indep_weight_le_five s hs).2 hc⟩

/-- Non-vacuity: `weightedIndependentSetLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_weightedIndependentSetLanguage :
    ∃ I₁ I₂ : WeightedIndependentSetInstance,
      I₁ ∈ weightedIndependentSetLanguage ∧ I₂ ∉ weightedIndependentSetLanguage :=
  ⟨yesWitnessWeightedIndependentSet, noWitnessWeightedIndependentSet,
    yesWitnessWeightedIndependentSet_mem, noWitnessWeightedIndependentSet_not_mem⟩

/-! ### Section 3: Binary List Indexing, Extractors, Binary Arithmetic, and `InNP` -/

open PaperLib.Computability
open Turing.MultiTapeTM (encBits encBool encUnary encNat encList encPair)

private noncomputable def encFinGraph : SimpleGraph.FinGraph ↪ List Bool :=
  ⟨SimpleGraph.encodeFinGraph, SimpleGraph.encodeFinGraph_injective⟩

private local instance instHasCslibEncodingFinGraph :
    HasCslibEncoding SimpleGraph.encodeFinGraph encFinGraph :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

private local instance instHasCslibEncodingBinaryNat :
    HasCslibEncoding encodeBinaryNat encNat :=
  HasCslibEncoding.of_eq fun n ↦ by rw [encodeBinaryNat_def]; rfl

private local instance instHasCslibEncodingBinaryNatList :
    HasCslibEncoding encodeBinaryNatList (encList encNat) :=
  HasCslibEncoding.of_framedList fun ds ↦ by
    simp only [encodeBinaryNatList_def, encodeBinaryNat_def]; rfl

private local instance instHasCslibEncodingIS :
    HasCslibEncoding encodeIndependentSet (encPair encFinGraph encUnary) :=
  inferInstanceAs (HasCslibEncoding
    (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
    (encPair encFinGraph encUnary))

private noncomputable def encWIS : WeightedIndependentSetInstance ↪ List Bool :=
  ⟨fun I ↦ encPair encFinGraph (encList encNat) (I.toFinGraph, I.target :: List.ofFn I.weight),
    fun _ _ h ↦ encodeWeightedIndependentSet_injective <|
      congrArg (encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList)
        ((encPair encFinGraph (encList encNat)).injective h)⟩

private local instance instHasCslibEncodingWIS :
    HasCslibEncoding encodeWeightedIndependentSet encWIS where
  to_cslib := computableInPolyTime_reencode_along
    (instHasCslibEncodingProd
      (ea := SimpleGraph.encodeFinGraph) (eb := encodeBinaryNatList)).to_cslib
    (fun I ↦ (I.toFinGraph, I.target :: List.ofFn I.weight)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  of_cslib := computableInPolyTime_reencode_along
    (instHasCslibEncodingProd
      (ea := SimpleGraph.encodeFinGraph) (eb := encodeBinaryNatList)).of_cslib
    (fun I ↦ (I.toFinGraph, I.target :: List.ofFn I.weight)) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[local fun_prop]
private theorem finGraph_bits_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → SimpleGraph.FinGraph}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encFinGraph) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ SimpleGraph.encodeFinGraph (f x))
      enc encBits :=
  Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp hf

@[local fun_prop]
private theorem finGraph_numVertices_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → SimpleGraph.FinGraph}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encFinGraph) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).fst) enc encUnary := by
  have hsq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun l : List Bool ↦ ((List.range l.length).filter
        fun k ↦ decide ((k + 1) * (k + 1) ≤ l.length)).length)
      encBits encUnary := by polytime
  refine (hsq.comp (finGraph_bits_mt hf)).of_enc_eq fun x ↦ congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  rw [SimpleGraph.length_encodeFinGraph, List.filter_congr (q := fun k ↦ decide (k < (f x).fst))
    fun k _ ↦ Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]; exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩),
    length_filter_range_lt _ _ (Nat.le_mul_self _)]

private theorem wis_pair_mt :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : WeightedIndependentSetInstance ↦ (I.toFinGraph, I.target :: List.ofFn I.weight))
      encWIS (encPair encFinGraph (encList encNat)) :=
  Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ ↦ rfl

@[local fun_prop]
private theorem wis_toFinGraph_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → WeightedIndependentSetInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWIS) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).toFinGraph) enc encFinGraph :=
  (wis_pair_mt.comp hf).fst'

@[local fun_prop]
private theorem wis_weightList_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → WeightedIndependentSetInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWIS) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ (f x).target :: List.ofFn (f x).weight) enc (encList encNat) :=
  (wis_pair_mt.comp hf).snd'

@[local fun_prop]
private theorem wis_numVertices_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → WeightedIndependentSetInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWIS) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).numVertices) enc encUnary :=
  finGraph_numVertices_mt (wis_toFinGraph_mt hf)

@[local fun_prop]
private theorem wis_target_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → WeightedIndependentSetInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWIS) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).target) enc encNat :=
  (Turing.MultiTapeTM.ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
    (wis_weightList_mt hf)

@[local fun_prop]
private theorem wis_vertexWeights_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → WeightedIndependentSetInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWIS) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ List.ofFn (f x).weight) enc (encList encNat) :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listTail encNat).comp (wis_weightList_mt hf)

private def wisWeightAt (I : WeightedIndependentSetInstance) (u : ℕ) : ℕ :=
  if h : u < I.numVertices then I.weight ⟨u, h⟩ else 0

@[local fun_prop]
private theorem wis_weightAt_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → WeightedIndependentSetInstance} {u : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWIS)
    (hu : Turing.MultiTapeTM.ComputableInPolyTime u enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ wisWeightAt (f x) (u x)) enc encNat := by
  refine (Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput
    (wis_vertexWeights_mt hf) hu 0).of_enc_eq fun x ↦ congrArg encNat ?_
  rw [wisWeightAt, List.getD_eq_getElem?_getD]
  by_cases h : u x < (f x).numVertices
  · simp [h]
  · rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega)]; simp [h]

/-- Indexing `ds.getD k 0` (defaulting to `0` out of bounds) from an `encodeBinaryNatList`-encoded
list `ds` and unary index `k` into `encodeBinaryNat` is computable in polynomial time. -/
theorem computableInPolyTime_getD_encodeBinaryNatList :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.getD p.2 0) :=
  computableInPolyTime_of_cslib (by polytime)

/-- Dropping the head element `List.tail` on `encodeBinaryNatList` is computable in polynomial
time. -/
theorem computableInPolyTime_tail_encodeBinaryNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList List.tail :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting the underlying finite graph `I.toFinGraph` from `I : WeightedIndependentSetInstance`
is computable in polynomial time. -/
theorem computableInPolyTime_toFinGraph_weightedIndependentSet :
    ComputableInPolyTime encodeWeightedIndependentSet SimpleGraph.encodeFinGraph
      WeightedIndependentSetInstance.toFinGraph :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting the vertex count `I.numVertices` in unary from `I : WeightedIndependentSetInstance`
is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_weightedIndependentSet :
    ComputableInPolyTime encodeWeightedIndependentSet unaryUnit
      WeightedIndependentSetInstance.numVertices :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting `I.target :: List.ofFn I.weight` under `encodeBinaryNatList` from
`I : WeightedIndependentSetInstance` is computable in polynomial time. -/
theorem computableInPolyTime_weightList_weightedIndependentSet :
    ComputableInPolyTime encodeWeightedIndependentSet encodeBinaryNatList
      (fun I ↦ I.target :: List.ofFn I.weight) :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting the raw bit-string `encodeBinaryNatList (I.target :: List.ofFn I.weight)` from
`I : WeightedIndependentSetInstance` is computable in polynomial time. -/
theorem computableInPolyTime_encodeBinaryWeights_weightedIndependentSet :
    ComputableInPolyTime encodeWeightedIndependentSet (id : List Bool → List Bool)
      (fun I ↦ encodeBinaryNatList (I.target :: List.ofFn I.weight)) :=
  (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Bool → Option Bool)).reencode fun I ↦ by
    simp [encodeWeightedIndependentSet_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def]

/-- Extracting the vertex weight list `List.ofFn I.weight` under `encodeBinaryNatList` from
`I : WeightedIndependentSetInstance` is computable in polynomial time. -/
theorem computableInPolyTime_vertexWeights_weightedIndependentSet :
    ComputableInPolyTime encodeWeightedIndependentSet encodeBinaryNatList
      (fun I ↦ List.ofFn I.weight) :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting the target threshold `I.target` in binary (`encodeBinaryNat`) from
`I : WeightedIndependentSetInstance` is computable in polynomial time. -/
theorem computableInPolyTime_target_weightedIndependentSet :
    ComputableInPolyTime encodeWeightedIndependentSet encodeBinaryNat
      WeightedIndependentSetInstance.target :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting vertex `u`'s weight `I.weight ⟨u, _⟩` (defaulting to `0` when `u ≥ I.numVertices`)
in binary (`encodeBinaryNat`) from `(I, u)` is computable in polynomial time. -/
theorem computableInPolyTime_weightAt_weightedIndependentSet :
    ComputableInPolyTime (encodeProdList encodeWeightedIndependentSet unaryUnit) encodeBinaryNat
      (fun p ↦ if h : p.2 < p.1.numVertices then p.1.weight ⟨p.2, h⟩ else 0) :=
  computableInPolyTime_of_cslib (f := fun p : WeightedIndependentSetInstance × ℕ ↦
    wisWeightAt p.fst p.snd) (by polytime)

/-- Converting a natural number from unary (`unaryUnit`) to canonical LSB-first binary
(`encodeBinaryNat`) is computable in polynomial time. -/
theorem computableInPolyTime_unary_to_encodeBinaryNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id :=
  computableInPolyTime_of_cslib (by polytime)

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.fst) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.fst + j.val) false =
      let _ := Classical.decRel G.snd.Adj; decide (G.snd.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.fst) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma sum_map_range_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma wisWeightSum_eq (I : WeightedIndependentSetInstance) (w : List Bool) :
    ((List.range I.numVertices).map fun u ↦
        if w.getD u false then wisWeightAt I u else 0).sum =
      ∑ u ∈ (Finset.univ : Finset (Fin I.numVertices)).filter (fun u ↦ w.getD u.val false = true),
        I.weight u := by
  rw [sum_map_range_eq_finset_sum, ← Fin.sum_univ_eq_sum_range, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by cases w.getD u.val false <;> simp [wisWeightAt, u.isLt]

/-- `weightedIndependentSetLanguage` belongs unconditionally to
`InNP encodeWeightedIndependentSet`. -/
theorem weightedIndependentSetLanguage_inNP :
    InNP encodeWeightedIndependentSet weightedIndependentSetLanguage := by
  let V : WeightedIndependentSetInstance × List Bool → Bool := fun p ↦
    decide (p.fst.numVertices ≤ p.snd.length) &&
    ((List.range p.fst.numVertices).all fun u ↦ (List.range p.fst.numVertices).all fun v ↦
      !((SimpleGraph.encodeFinGraph p.fst.toFinGraph).getD (u * p.fst.numVertices + v) false &&
        p.snd.getD u false && p.snd.getD v false)) &&
    decide (p.fst.target ≤
      ((List.range p.fst.numVertices).map fun u ↦
        if p.snd.getD u false then wisWeightAt p.fst u else 0).sum)
  have hV : ComputableInPolyTime
      (encodeProdList encodeWeightedIndependentSet (id : List Bool → List Bool)) encodeBool V :=
    computableInPolyTime_of_cslib (by polytime [V])
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun I ↦ ?_⟩
  simp only [V, mem_weightedIndependentSetLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, wisWeightSum_eq]
  constructor
  · rintro ⟨s, hs, htarget⟩
    let w : List Bool := (List.finRange I.numVertices).map fun u ↦ decide (u ∈ s)
    have hw_len : w.length = I.numVertices := by simp [w]
    have hle_enc : w.length ≤ (encodeWeightedIndependentSet I).length := by
      rw [hw_len, length_encodeWeightedIndependentSet]
      have := Nat.le_mul_self I.numVertices; omega
    refine ⟨w, hle_enc, ⟨hw_len.ge, fun u hu v hv ↦ ?_⟩, ?_⟩
    · by_cases hadj : (SimpleGraph.encodeFinGraph I.toFinGraph).getD (u * I.numVertices + v)
          false = true
      · have hbit := encodeFinGraph_getD_entry I.toFinGraph ⟨u, hu⟩ ⟨v, hv⟩
        change (SimpleGraph.encodeFinGraph I.toFinGraph).getD (u * I.numVertices + v) false =
          (let _ := Classical.decRel I.graph.Adj; decide (I.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩)) at hbit
        rw [hbit] at hadj; let _ := Classical.decRel I.graph.Adj
        have hadjG : I.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := of_decide_eq_true hadj
        by_cases hwu : w.getD u false = true
        · right; by_contra hwv
          have hwvt : w.getD v false = true := by cases h : w.getD v false <;> simp_all
          rw [show w.getD u false = decide (⟨u, hu⟩ ∈ s) from getD_map_finRange _ false hu] at hwu
          rw [show w.getD v false = decide (⟨v, hv⟩ ∈ s) from getD_map_finRange _ false hv] at hwvt
          exact hs (of_decide_eq_true hwu) (of_decide_eq_true hwvt)
            (I.graph.ne_of_adj hadjG) hadjG
        · left; right; exact Bool.eq_false_iff.mpr hwu
      · left; left; exact Bool.eq_false_iff.mpr hadj
    · have hflt_eq : ((Finset.univ : Finset (Fin I.numVertices)).filter
          fun u ↦ w.getD u.val false = true) = s := by
        ext u; simp [w]
      rwa [hflt_eq]
  · rintro ⟨w, _, ⟨_, hindep⟩, hsum⟩
    let s : Finset (Fin I.numVertices) :=
      (Finset.univ : Finset (Fin I.numVertices)).filter fun u ↦ w.getD u.val false = true
    refine ⟨s, fun u hu v hv _ hadjG ↦ ?_, hsum⟩
    simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hbit := encodeFinGraph_getD_entry I.toFinGraph u v
    change (SimpleGraph.encodeFinGraph I.toFinGraph).getD (u.val * I.numVertices + v.val) false =
      (let _ := Classical.decRel I.graph.Adj; decide (I.graph.Adj u v)) at hbit
    let _ := Classical.decRel I.graph.Adj
    have hadj_bit : (SimpleGraph.encodeFinGraph I.toFinGraph).getD
        (u.val * I.numVertices + v.val) false = true := by rw [hbit]; exact decide_eq_true hadjG
    rcases hindep u.val u.isLt v.val v.isLt with (h | h) | h
    · exact Bool.noConfusion (h.symm.trans hadj_bit)
    · exact Bool.noConfusion (h.symm.trans hu)
    · exact Bool.noConfusion (h.symm.trans hv)

/-! ### Section 4: Unit-Weight Reduction from Independent Set and Unconditional `IsNPComplete` -/

/-- Canonical polynomial-time reduction mapping an unweighted Independent Set instance
`I = (⟨n, G⟩, k)` to the Weighted Independent Set instance on `⟨n, G⟩` with unit vertex weights
`fun _ ↦ 1` and target threshold `k`. -/
def independentSetToWeighted (I : IndependentSetInstance) : WeightedIndependentSetInstance where
  numVertices := I.1.1
  graph := I.1.2
  weight := fun _ ↦ 1
  target := I.2

lemma independentSetToWeighted_def (I : IndependentSetInstance) :
    independentSetToWeighted I =
      { numVertices := I.1.1, graph := I.1.2, weight := fun _ ↦ 1, target := I.2 } := rfl

@[simp, grind =] lemma independentSetToWeighted_numVertices (I : IndependentSetInstance) :
    (independentSetToWeighted I).numVertices = I.1.1 := rfl

@[simp, grind =] lemma independentSetToWeighted_graph (I : IndependentSetInstance) :
    (independentSetToWeighted I).graph = I.1.2 := rfl

@[simp, grind =] lemma independentSetToWeighted_weight (I : IndependentSetInstance)
    (v : Fin I.1.1) : (independentSetToWeighted I).weight v = 1 := rfl

@[simp, grind =] lemma independentSetToWeighted_target (I : IndependentSetInstance) :
    (independentSetToWeighted I).target = I.2 := rfl

@[simp, grind =] lemma independentSetToWeighted_toFinGraph (I : IndependentSetInstance) :
    (independentSetToWeighted I).toFinGraph = I.1 := rfl

/-- Exact soundness and completeness of the unit-weight reduction `independentSetToWeighted`:
`I ∈ independentSetLanguage` if and only if
`independentSetToWeighted I ∈ weightedIndependentSetLanguage`. -/
theorem independentSetToWeighted_mem_iff (I : IndependentSetInstance) :
    I ∈ independentSetLanguage ↔ independentSetToWeighted I ∈ weightedIndependentSetLanguage := by
  rw [mem_independentSetLanguage_iff_exists_isIndepSet_le, mem_weightedIndependentSetLanguage_iff]
  dsimp only [independentSetToWeighted]
  refine ⟨fun ⟨s, hs, hk⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, hk⟩ ↦ ⟨s, hs, ?_⟩⟩
  · rw [Finset.sum_const, smul_eq_mul, mul_one]; exact hk
  · rw [Finset.sum_const, smul_eq_mul, mul_one] at hk; exact hk

/-- `independentSetToWeighted` is computable in polynomial time from `encodeIndependentSet` to
`encodeWeightedIndependentSet`. -/
theorem computableInPolyTime_independentSetToWeighted :
    ComputableInPolyTime encodeIndependentSet encodeWeightedIndependentSet
      independentSetToWeighted := by
  refine computableInPolyTime_of_cslib ?_
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ (I.fst, I.snd :: List.replicate I.fst.fst 1))
      (encPair encFinGraph encUnary) (encPair encFinGraph (encList encNat)) := by
    polytime
  exact h.of_enc_eq fun I ↦ by
    simp [encWIS, independentSetToWeighted, WeightedIndependentSetInstance.toFinGraph,
      List.ofFn_const]

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`weightedIndependentSetLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_weightedIndependentSet :
    PolyTimeManyOneReducible encodeIndependentSet encodeWeightedIndependentSet
      independentSetLanguage weightedIndependentSetLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToWeighted, computableInPolyTime_independentSetToWeighted,
      independentSetToWeighted_mem_iff⟩

/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to
`weightedIndependentSetLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_weightedIndependentSet :
    PolyTimeManyOneReducible encodeThreeSAT encodeWeightedIndependentSet
      threeSATLanguage weightedIndependentSetLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_weightedIndependentSet

/-- `weightedIndependentSetLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeWeightedIndependentSet`. -/
theorem weightedIndependentSetLanguage_isNPHard :
    IsNPHard encodeWeightedIndependentSet weightedIndependentSetLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_weightedIndependentSet

/-- `weightedIndependentSetLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeWeightedIndependentSet`. -/
theorem weightedIndependentSetLanguage_isNPComplete :
    IsNPComplete encodeWeightedIndependentSet weightedIndependentSetLanguage :=
  IsNPComplete.of_threeSAT_reducible weightedIndependentSetLanguage_inNP
    polyTimeManyOneReducible_threeSAT_weightedIndependentSet

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Weighted Independent Set**:
`weightedIndependentSetLanguage` belongs to `InP encodeWeightedIndependentSet` if and only if
`InP encodeWeightedIndependentSet` and `InNP encodeWeightedIndependentSet` coincide on all decision
languages over `WeightedIndependentSetInstance`. -/
theorem inP_weightedIndependentSetLanguage_iff_eq :
    InP encodeWeightedIndependentSet weightedIndependentSetLanguage ↔
      {S : Set WeightedIndependentSetInstance | InP encodeWeightedIndependentSet S} =
        {S : Set WeightedIndependentSetInstance | InNP encodeWeightedIndependentSet S} :=
  weightedIndependentSetLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness under `independentSetToWeighted`:
`independentSetToWeighted yesWitnessIndependentSet ∈ weightedIndependentSetLanguage`. -/
theorem independentSetToWeighted_yesWitness_mem :
    independentSetToWeighted yesWitnessIndependentSet ∈ weightedIndependentSetLanguage :=
  (independentSetToWeighted_mem_iff yesWitnessIndependentSet).mp yesWitnessIndependentSet_mem

/-- Concrete no-instance witness under `independentSetToWeighted`:
`independentSetToWeighted noWitnessIndependentSet ∉ weightedIndependentSetLanguage`. -/
theorem independentSetToWeighted_noWitness_not_mem :
    independentSetToWeighted noWitnessIndependentSet ∉ weightedIndependentSetLanguage :=
  fun h ↦
    noWitnessIndependentSet_not_mem
      ((independentSetToWeighted_mem_iff noWitnessIndependentSet).mpr h)

end Computability
