module

public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth.Basic
public import Mathlib.Order.Setoid.Partition

/-!
# Partition Merges, Trigraph Quotients, and Iterated Coarsening Isomorphisms

This module develops vertex partitions, elementary two-part merges, quotient trigraphs modulo part
families, simple-graph quotient trigraphs, and the canonical discrete, single-merge, and iterated
flattening isomorphisms on the canonical `_root_.Trigraph` (`TwinWidth.Basic`) and
`Setoid.IsPartition` carriers:

1. **Discrete partitions and elementary two-part merges
   (`\label{def:sd_trigraph_quotient}`, `\label{lem:sd_partition_merge}`)**:
   `Trigraph.discretePartition`, `Trigraph.mergeParts`, `Trigraph.IsMergeStep`, partition
   preservation `Trigraph.isPartition_mergeParts`, and finite cardinality decrement
   `Trigraph.ncard_mergeParts`.
2. **Quotient trigraphs and simple-graph quotients
   (`\label{def:sd_trigraph_quotient}`, `\label{thm:sd_quotient_coarsening}`)**:
   `Trigraph.quotient`, `SimpleGraph.quotientTrigraph`, inhomogeneity characterization
   `SimpleGraph.quotientTrigraph_red_iff`, and complement commutation `Trigraph.quotient_compl`.
3. **Discrete, elementary-merge, and nested-flattening isomorphisms
   (`\label{thm:sd_quotient_coarsening}`)**:
   `Trigraph.quotientDiscreteIso`, `Trigraph.quotientMergeIso`, `Trigraph.flattenPartition`,
   and `Trigraph.quotientQuotientIso`.

## Main declarations

* `Trigraph.discretePartition`, `Trigraph.mergeParts`, `Trigraph.IsMergeStep`
* `Trigraph.quotient`, `SimpleGraph.quotientTrigraph`, `SimpleGraph.quotientTrigraph_adj_iff`,
  `SimpleGraph.quotientTrigraph_red_iff`
* `Trigraph.quotient_compl`, `Trigraph.quotientDiscreteIso`, `Trigraph.quotientMergeIso`,
  `Trigraph.flattenPartition`, `Trigraph.quotientQuotientIso`
-/

public section

universe u

namespace Trigraph

open scoped Trigraph

/-! ### 1. Discrete partitions and elementary two-part merges -/
section Partitions

variable {V : Type u}

/-- The *discrete partition* of `V` into singleton subsets `{{v} | v : V}`. -/
def discretePartition (V : Type u) : Set (Set V) := Set.range singleton

/-- Definitional unfolding of `Trigraph.discretePartition`. -/
lemma discretePartition_def (V : Type u) : discretePartition V = Set.range singleton := by rfl

@[simp, grind =] theorem mem_discretePartition_iff {P : Set V} :
    P ∈ discretePartition V ↔ ∃ x : V, {x} = P := by rfl

/-- The discrete partition `discretePartition V` is a `Setoid.IsPartition` of `V`. -/
theorem isPartition_discretePartition (V : Type u) :
    Setoid.IsPartition (discretePartition V) := by
  refine ⟨fun ⟨x, hx⟩ ↦ Set.singleton_ne_empty x hx,
    fun a ↦ ⟨{a}, ⟨⟨a, rfl⟩, Set.mem_singleton a⟩, ?_⟩⟩
  rintro b ⟨⟨x, rfl⟩, hab⟩; rw [Set.mem_singleton_iff.mp hab]

@[simp] theorem subsingleton_discretePartition_iff :
    (discretePartition V).Subsingleton ↔ Subsingleton V := by
  refine ⟨fun h ↦ ⟨fun x y ↦ Set.singleton_injective (h ⟨x, rfl⟩ ⟨y, rfl⟩)⟩, ?_⟩
  rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; rw [Subsingleton.elim x y]

/-- The cardinality of `discretePartition V` equals `Nat.card V`. -/
@[simp] theorem ncard_discretePartition : (discretePartition V).ncard = Nat.card V :=
  Set.ncard_range_of_injective Set.singleton_injective

/-- Merge two parts `P` and `Q` in a set family `parts : Set (Set V)` by replacing `P` and `Q` with
their union `P ∪ Q`. -/
def mergeParts (parts : Set (Set V)) (P Q : Set V) : Set (Set V) := insert (P ∪ Q) (parts \ {P, Q})

/-- Definitional unfolding of `Trigraph.mergeParts`. -/
lemma mergeParts_def (parts : Set (Set V)) (P Q : Set V) :
    mergeParts parts P Q = insert (P ∪ Q) (parts \ {P, Q}) := by rfl

@[simp, grind =] theorem mem_mergeParts_iff {parts : Set (Set V)} {P Q R : Set V} :
    R ∈ mergeParts parts P Q ↔ R = P ∪ Q ∨ R ∈ parts ∧ R ≠ P ∧ R ≠ Q := by
  simp [mergeParts, Set.mem_insert_iff, Set.mem_sdiff, not_or]

/-- Symmetry of `mergeParts` in the merged parts `P` and `Q`. -/
theorem mergeParts_comm (parts : Set (Set V)) (P Q : Set V) :
    mergeParts parts P Q = mergeParts parts Q P := by
  rw [mergeParts, mergeParts, Set.union_comm P Q, Set.pair_comm P Q]

/-- `IsMergeStep parts parts'` asserts that `parts'` arises from `parts` by merging two distinct
parts `P, Q ∈ parts`. -/
def IsMergeStep (parts parts' : Set (Set V)) : Prop :=
  ∃ P ∈ parts, ∃ Q ∈ parts, P ≠ Q ∧ parts' = mergeParts parts P Q

/-- Definitional unfolding of `Trigraph.IsMergeStep`. -/
lemma isMergeStep_def (parts parts' : Set (Set V)) :
    IsMergeStep parts parts' =
      (∃ P ∈ parts, ∃ Q ∈ parts, P ≠ Q ∧ parts' = mergeParts parts P Q) := by rfl

/-- Equivalence unfolding `Trigraph.IsMergeStep`. -/
@[grind =] theorem isMergeStep_iff {parts parts' : Set (Set V)} :
    IsMergeStep parts parts' ↔
      ∃ P ∈ parts, ∃ Q ∈ parts, P ≠ Q ∧ parts' = mergeParts parts P Q := by rfl

/-- Distinct parts of a `Setoid.IsPartition` are disjoint. -/
theorem disjoint_of_mem_partition {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    {P Q : Set V} (hPm : P ∈ parts) (hQm : Q ∈ parts) (hne : P ≠ Q) : Disjoint P Q :=
  hP.pairwiseDisjoint hPm hQm hne

/-- Every part of a `Setoid.IsPartition` is nonempty. -/
theorem nonempty_of_mem_partition {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    {P : Set V} (hPm : P ∈ parts) : P.Nonempty :=
  Setoid.nonempty_of_mem_partition hP hPm

/-- The union of two distinct parts of a `Setoid.IsPartition` does not belong to the partition. -/
theorem union_notMem_partition {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    {P Q : Set V} (hPm : P ∈ parts) (hQm : Q ∈ parts) (hne : P ≠ Q) : P ∪ Q ∉ parts := by
  intro hPQ
  obtain ⟨x, hx⟩ := nonempty_of_mem_partition hP hPm
  obtain ⟨y, hy⟩ := nonempty_of_mem_partition hP hQm
  exact hne (((hP.2 x).unique ⟨hPm, hx⟩ ⟨hPQ, Or.inl hx⟩).trans
    ((hP.2 y).unique ⟨hPQ, Or.inr hy⟩ ⟨hQm, hy⟩))

/-- Merging parts `P, Q ∈ parts` of a partition `parts` yields a partition of `V`. -/
theorem isPartition_mergeParts {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    {P Q : Set V} (hPm : P ∈ parts) (hQm : Q ∈ parts) :
    Setoid.IsPartition (mergeParts parts P Q) := by
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · intro A hA B hB hAB
    rcases mem_mergeParts_iff.mp hA with rfl | ⟨hAm, hAP, hAQ⟩ <;>
      rcases mem_mergeParts_iff.mp hB with rfl | ⟨hBm, hBP, hBQ⟩
    · exact (hAB rfl).elim
    · exact (disjoint_of_mem_partition hP hPm hBm hBP.symm).union_left
        (disjoint_of_mem_partition hP hQm hBm hBQ.symm)
    · exact (disjoint_of_mem_partition hP hAm hPm hAP).union_right
        (disjoint_of_mem_partition hP hAm hQm hAQ)
    · exact disjoint_of_mem_partition hP hAm hBm hAB
  · classical
    intro a; obtain ⟨R, ⟨hRm, haR⟩, _⟩ := hP.2 a
    by_cases hRP : R = P
    · exact ⟨P ∪ Q, mem_mergeParts_iff.mpr (Or.inl rfl), Or.inl (hRP ▸ haR)⟩
    · by_cases hRQ : R = Q
      · exact ⟨P ∪ Q, mem_mergeParts_iff.mpr (Or.inl rfl), Or.inr (hRQ ▸ haR)⟩
      · exact ⟨R, mem_mergeParts_iff.mpr (Or.inr ⟨hRm, hRP, hRQ⟩), haR⟩
  · intro hemp
    rcases mem_mergeParts_iff.mp hemp with hPQ | ⟨h0, _, _⟩
    · obtain ⟨x, hx⟩ := nonempty_of_mem_partition hP hPm
      exact Set.notMem_empty x (hPQ ▸ Or.inl hx)
    · exact hP.1 h0

/-- Partition coarsening via `IsMergeStep` preserves `Setoid.IsPartition`. -/
theorem IsMergeStep.isPartition {parts parts' : Set (Set V)} (hP : Setoid.IsPartition parts)
    (hm : IsMergeStep parts parts') : Setoid.IsPartition parts' := by
  obtain ⟨P, hPm, Q, hQm, _, rfl⟩ := hm; exact isPartition_mergeParts hP hPm hQm

/-- Merging two distinct parts of a finite partition `parts` decreases the number of parts by `1`:
`(mergeParts parts P Q).ncard + 1 = parts.ncard`. -/
theorem ncard_mergeParts {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    {P Q : Set V} (hPm : P ∈ parts) (hQm : Q ∈ parts) (hne : P ≠ Q) (hPf : parts.Finite) :
    (mergeParts parts P Q).ncard + 1 = parts.ncard := by
  have hnotMem : P ∪ Q ∉ parts \ {P, Q} := fun h ↦ union_notMem_partition hP hPm hQm hne h.1
  have hins : (mergeParts parts P Q).ncard = (parts \ {P, Q}).ncard + 1 :=
    Set.ncard_insert_of_notMem hnotMem hPf.sdiff
  have heq : parts \ {P, Q} = (parts \ {P}) \ {Q} := by ext R; simp [and_assoc]
  have hQmem : Q ∈ parts \ {P} := ⟨hQm, hne.symm⟩
  rw [hins, heq, Set.ncard_sdiff_singleton_add_one hQmem hPf.sdiff,
    Set.ncard_sdiff_singleton_add_one hPm hPf]

/-- Every merge step on a finite partition decreases `.ncard` by `1`. -/
theorem IsMergeStep.ncard_add_one {parts parts' : Set (Set V)} (hP : Setoid.IsPartition parts)
    (hm : IsMergeStep parts parts') (hPf : parts.Finite) : parts'.ncard + 1 = parts.ncard := by
  obtain ⟨P, hPm, Q, hQm, hne, rfl⟩ := hm; exact ncard_mergeParts hP hPm hQm hne hPf

end Partitions

/-! ### 2. Quotient trigraphs and nested coarsening isomorphisms -/
section Quotients

variable {V : Type u}

/-- The *quotient trigraph* `T.quotient parts` of `T : Trigraph V` on a family of parts
`parts : Set (Set V)`: distinct parts `P ≠ Q` are black-adjacent when every `(x, y) ∈ P × Q` is
black-adjacent in `T`, and red-adjacent when at least one black or red edge of `T` crosses `(P, Q)`
without all pairs in `P × Q` being black-adjacent. -/
def quotient (T : Trigraph V) (parts : Set (Set V)) : Trigraph parts where
  Adj P Q := P ≠ Q ∧ ∀ x ∈ P.1, ∀ y ∈ Q.1, T.Adj x y
  Red P Q :=
    P ≠ Q ∧ ¬ (∀ x ∈ P.1, ∀ y ∈ Q.1, T.Adj x y) ∧
      (∃ x ∈ P.1, ∃ y ∈ Q.1, T.Union x y)
  symm_adj := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, fun y hy x hx ↦ T.symm_adj.symm _ _ (h x hx y hy)⟩⟩
  loopless_adj := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
  symm_red := ⟨fun _ _ ⟨hne, hnb, x, hx, y, hy, hbr⟩ ↦
    ⟨hne.symm, fun hb ↦ hnb fun a ha b hb' ↦ T.symm_adj.symm _ _ (hb b hb' a ha),
      y, hy, x, hx, hbr.imp (T.symm_adj.symm _ _) (T.symm_red.symm _ _)⟩⟩
  loopless_red := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
  disjoint _ _ h := h.2.2.1 h.1.2

/-- Characterization of `Trigraph.quotient` by its black and red adjacency relations. -/
lemma quotient_def (T : Trigraph V) (parts : Set (Set V)) :
    (∀ P Q : parts,
      (T.quotient parts).Adj P Q ↔ P ≠ Q ∧ ∀ x ∈ P.1, ∀ y ∈ Q.1, T.Adj x y) ∧
    (∀ P Q : parts,
      (T.quotient parts).Red P Q ↔
        P ≠ Q ∧ ¬ (∀ x ∈ P.1, ∀ y ∈ Q.1, T.Adj x y) ∧
          (∃ x ∈ P.1, ∃ y ∈ Q.1, T.Union x y)) := by
  exact ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

@[simp, grind =] theorem quotient_adj {T : Trigraph V} {parts : Set (Set V)} {P Q : parts} :
    (T.quotient parts).Adj P Q ↔ P ≠ Q ∧ ∀ x ∈ P.1, ∀ y ∈ Q.1, T.Adj x y := by rfl

@[simp, grind =] theorem quotient_red {T : Trigraph V} {parts : Set (Set V)} {P Q : parts} :
    (T.quotient parts).Red P Q ↔
      P ≠ Q ∧ ¬ (∀ x ∈ P.1, ∀ y ∈ Q.1, T.Adj x y) ∧
        (∃ x ∈ P.1, ∃ y ∈ Q.1, T.Union x y) := by rfl

/-- For distinct nonempty parts `P, Q ∈ parts`, `P` and `Q` are union-adjacent in
`T.quotient parts` if and only if some pair `(x, y) ∈ P × Q` is union-adjacent in `T`. -/
theorem quotient_union {T : Trigraph V} {parts : Set (Set V)} {P Q : parts}
    (hP : P.1.Nonempty) (hQ : Q.1.Nonempty) (hne : P ≠ Q) :
    (T.quotient parts).Union P Q ↔ ∃ x ∈ P.1, ∃ y ∈ Q.1, T.Union x y := by
  rw [union_iff, quotient_adj, quotient_red]
  refine ⟨?_, fun hex ↦ ?_⟩
  · rintro (⟨_, hall⟩ | ⟨_, _, hex⟩)
    · obtain ⟨x, hx⟩ := hP; obtain ⟨y, hy⟩ := hQ; exact ⟨x, hx, y, hy, Or.inl (hall x hx y hy)⟩
    · exact hex
  · by_cases hall : ∀ x ∈ P.1, ∀ y ∈ Q.1, T.Adj x y
    · exact Or.inl ⟨hne, hall⟩
    · exact Or.inr ⟨hne, hall, hex⟩

/-- Taking the quotient by a partition `parts` commutes with trigraph complementation:
`T.compl.quotient parts = (T.quotient parts).compl`. -/
theorem quotient_compl (T : Trigraph V) {parts : Set (Set V)} (hP : Setoid.IsPartition parts) :
    T.compl.quotient parts = (T.quotient parts).compl := by
  ext P Q
  · by_cases hne : P = Q
    · subst hne; simp
    · have hdisj := disjoint_of_mem_partition hP P.2 Q.2 (Subtype.ext_iff.not.mp hne)
      have hne_xy : ∀ x ∈ P.1, ∀ y ∈ Q.1, x ≠ y := fun x hx y hy hxy ↦
        Set.disjoint_left.mp hdisj hx (hxy ▸ hy)
      rw [quotient_adj, compl_adj, ← not_or, ← union_iff,
        quotient_union (nonempty_of_mem_partition hP P.2) (nonempty_of_mem_partition hP Q.2) hne]
      refine and_congr_right fun _ ↦ ?_
      simp only [compl_adj, union_iff]; push Not
      exact ⟨fun h x hx y hy ↦ (h x hx y hy).2, fun h x hx y hy ↦ ⟨hne_xy x hx y hy, h x hx y hy⟩⟩
  · by_cases hne : P = Q
    · subst hne; simp
    · have hdisj := disjoint_of_mem_partition hP P.2 Q.2 (Subtype.ext_iff.not.mp hne)
      have hne_xy : ∀ x ∈ P.1, ∀ y ∈ Q.1, x ≠ y := fun x hx y hy hxy ↦
        Set.disjoint_left.mp hdisj hx (hxy ▸ hy)
      rw [compl_red, quotient_red, quotient_red]; refine and_congr_right fun _ ↦ ?_
      simp only [union_iff, compl_adj, compl_red]
      have hall_iff :
          (∀ x ∈ P.1, ∀ y ∈ Q.1, x ≠ y ∧ ¬ T.Adj x y ∧ ¬ T.Red x y) ↔
            ¬ (∃ x ∈ P.1, ∃ y ∈ Q.1, T.Adj x y ∨ T.Red x y) := by
        push Not
        exact ⟨fun h x hx y hy ↦ (h x hx y hy).2,
          fun h x hx y hy ↦ ⟨hne_xy x hx y hy, h x hx y hy⟩⟩
      have hex_iff :
          (∃ x ∈ P.1, ∃ y ∈ Q.1,
              (x ≠ y ∧ ¬ T.Adj x y ∧ ¬ T.Red x y) ∨ T.Red x y) ↔
            ¬ (∀ x ∈ P.1, ∀ y ∈ Q.1, T.Adj x y) := by
        push Not; refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, y, hy, ⟨_, hnb, _⟩ | hr⟩
          · exact ⟨x, hx, y, hy, hnb⟩
          · exact ⟨x, hx, y, hy, T.not_adj_of_red hr⟩
        · rintro ⟨x, hx, y, hy, hnb⟩
          by_cases hr : T.Red x y
          · exact ⟨x, hx, y, hy, Or.inr hr⟩
          · exact ⟨x, hx, y, hy, Or.inl ⟨hne_xy x hx y hy, hnb, hr⟩⟩
      rw [hall_iff, hex_iff, not_not, and_comm]

/-- Canonical trigraph isomorphism `T.quotient (discretePartition V) ≃ₜ T` identifying the
singleton quotient of `T` with `T` itself. -/
noncomputable def quotientDiscreteIso (T : Trigraph V) :
    T.quotient (discretePartition V) ≃ₜ T := by
  let e : discretePartition V ≃ V :=
    { toFun := fun P ↦ (mem_discretePartition_iff.mp P.2).choose
      invFun := fun v ↦ ⟨{v}, mem_discretePartition_iff.mpr ⟨v, rfl⟩⟩
      left_inv := fun P ↦ Subtype.ext (mem_discretePartition_iff.mp P.2).choose_spec
      right_inv := fun v ↦
        Set.singleton_injective
          (mem_discretePartition_iff.mp (mem_discretePartition_iff.mpr ⟨v, rfl⟩)).choose_spec }
  have he : ∀ P : discretePartition V, ({e P} : Set V) = P.1 := fun P ↦
    (mem_discretePartition_iff.mp P.2).choose_spec
  refine ⟨e, fun {P Q} ↦ ?_, fun {P Q} ↦ ?_⟩
  · rw [quotient_adj, ← he P, ← he Q]
    simp only [Set.mem_singleton_iff, forall_eq, ne_eq, ← e.apply_eq_iff_eq]
    exact ⟨fun hb ↦ ⟨T.adj_ne hb, hb⟩, And.right⟩
  · rw [quotient_red, ← he P, ← he Q]
    simp only [Set.mem_singleton_iff, forall_eq, exists_eq_left, union_iff, ne_eq,
      ← e.apply_eq_iff_eq]
    exact ⟨fun hr ↦ ⟨T.red_ne hr, T.not_adj_of_red hr, Or.inr hr⟩,
      fun ⟨_, hnb, hbr⟩ ↦ hbr.resolve_left hnb⟩

@[simp] theorem singleton_quotientDiscreteIso_apply (T : Trigraph V) (P : discretePartition V) :
    ({T.quotientDiscreteIso P} : Set V) = P.1 :=
  (mem_discretePartition_iff.mp P.2).choose_spec

@[simp] theorem quotientDiscreteIso_symm_apply (T : Trigraph V) (v : V) :
    (T.quotientDiscreteIso).equiv.symm v = ⟨{v}, mem_discretePartition_iff.mpr ⟨v, rfl⟩⟩ := by
  apply T.quotientDiscreteIso.injective
  rw [← Iso.coe_equiv, Equiv.apply_symm_apply]
  change _ = T.quotientDiscreteIso ⟨{v}, _⟩
  exact Set.singleton_injective
    (T.singleton_quotientDiscreteIso_apply ⟨{v}, mem_discretePartition_iff.mpr ⟨v, rfl⟩⟩).symm

/-- Canonical functorial isomorphism `(T.quotient parts).contract hne ≃ₜ T.quotient (mergeParts ..)`
identifying elementary vertex contraction on a quotient trigraph with quotienting by the merged
partition (`P` becomes `P ∪ Q`, and every other `R` stays `R`). -/
noncomputable def quotientMergeIso (T : Trigraph V) {parts : Set (Set V)}
    (hP : Setoid.IsPartition parts) {P Q : parts} (hne : P ≠ Q) :
    (T.quotient parts).contract hne ≃ₜ T.quotient (mergeParts parts P.1 Q.1) := by
  classical
  have hPQ_notMem := union_notMem_partition hP P.2 Q.2 (Subtype.ext_iff.not.mp hne)
  let e : {Z : parts // Z ≠ Q} ≃ mergeParts parts P.1 Q.1 :=
    { toFun := fun Z ↦
        if hZP : Z.1 = P then ⟨P.1 ∪ Q.1, mem_mergeParts_iff.mpr (Or.inl rfl)⟩
        else ⟨Z.1.1, mem_mergeParts_iff.mpr
          (Or.inr ⟨Z.1.2, fun h ↦ hZP (Subtype.ext h), Subtype.ext_iff.not.mp Z.2⟩)⟩
      invFun := fun S ↦
        if hS : S.1 = P.1 ∪ Q.1 then ⟨P, hne⟩
        else
          let hmem := (mem_mergeParts_iff.mp S.2).resolve_left hS
          ⟨⟨S.1, hmem.1⟩, fun h ↦ hmem.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun Z ↦ by
        dsimp only
        by_cases hZP : Z.1 = P
        · simp [hZP, Subtype.ext_iff]
        · have hne_un : Z.1.1 ≠ P.1 ∪ Q.1 := fun h ↦ hPQ_notMem (h ▸ Z.1.2)
          simp [hZP, hne_un]
      right_inv := fun S ↦ by
        dsimp only
        by_cases hS : S.1 = P.1 ∪ Q.1
        · simp [hS, Subtype.ext_iff]
        · have hmem := (mem_mergeParts_iff.mp S.2).resolve_left hS
          have hneP : (⟨S.1, hmem.1⟩ : parts) ≠ P := fun h ↦ hmem.2.1 (congrArg Subtype.val h)
          simp [hS, hneP] }
  have hPne := nonempty_of_mem_partition hP P.2
  have hQne := nonempty_of_mem_partition hP Q.2
  have he_P : (e ⟨P, hne⟩).1 = P.1 ∪ Q.1 := by simp [e]
  have he_other : ∀ {R : {Z : parts // Z ≠ Q}}, R.1 ≠ P → (e R).1 = R.1.1 := fun hRP ↦ by
    simp [e, hRP]
  have hall_ns : ∀ {R : {Z : parts // Z ≠ Q}}, R.1 ≠ P →
      ((∀ z ∈ P.1 ∪ Q.1, ∀ x ∈ R.1.1, T.Adj z x) ↔
        (T.quotient parts).Adj P R.1 ∧ (T.quotient parts).Adj Q R.1) := fun {R} hRP ↦ by
    rw [quotient_adj, quotient_adj]
    refine ⟨fun h ↦ ⟨⟨hRP.symm, fun z hz x hx ↦ h z (Or.inl hz) x hx⟩,
      ⟨R.2.symm, fun z hz x hx ↦ h z (Or.inr hz) x hx⟩⟩, ?_⟩
    rintro ⟨⟨_, hPR⟩, ⟨_, hQR⟩⟩ z (hzP | hzQ) x hx
    · exact hPR z hzP x hx
    · exact hQR z hzQ x hx
  have hex_ns : ∀ {R : {Z : parts // Z ≠ Q}}, R.1 ≠ P →
      ((∃ z ∈ P.1 ∪ Q.1, ∃ x ∈ R.1.1, T.Union z x) ↔
        (T.quotient parts).Union P R.1 ∨ (T.quotient parts).Union Q R.1) := fun {R} hRP ↦ by
    have hRne := nonempty_of_mem_partition hP R.1.2
    rw [quotient_union hPne hRne hRP.symm, quotient_union hQne hRne R.2.symm]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hzP | hzQ, x, hx, hbr⟩
      · exact Or.inl ⟨z, hzP, x, hx, hbr⟩
      · exact Or.inr ⟨z, hzQ, x, hx, hbr⟩
    · rintro (⟨z, hzP, x, hx, hbr⟩ | ⟨z, hzQ, x, hx, hbr⟩)
      · exact ⟨z, Or.inl hzP, x, hx, hbr⟩
      · exact ⟨z, Or.inr hzQ, x, hx, hbr⟩
  have hb_ns : ∀ {R : {Z : parts // Z ≠ Q}}, R.1 ≠ P →
      ((T.quotient (mergeParts parts P.1 Q.1)).Adj (e ⟨P, hne⟩) (e R) ↔
        ((T.quotient parts).contract hne).Adj ⟨P, hne⟩ R) := fun {R} hRP ↦ by
    rw [quotient_adj, contract_adj_left hne rfl hRP, he_P, he_other hRP]
    have hne_e : e ⟨P, hne⟩ ≠ e R := e.injective.ne (fun h ↦ hRP (congrArg Subtype.val h).symm)
    exact (and_iff_right hne_e).trans (hall_ns hRP)
  have hr_ns : ∀ {R : {Z : parts // Z ≠ Q}}, R.1 ≠ P →
      ((T.quotient (mergeParts parts P.1 Q.1)).Red (e ⟨P, hne⟩) (e R) ↔
        ((T.quotient parts).contract hne).Red ⟨P, hne⟩ R) := fun {R} hRP ↦ by
    rw [quotient_red, contract_red_left hne rfl hRP, he_P, he_other hRP]
    have hne_e : e ⟨P, hne⟩ ≠ e R := e.injective.ne (fun h ↦ hRP (congrArg Subtype.val h).symm)
    rw [hall_ns hRP, hex_ns hRP]
    exact (and_iff_right hne_e).trans and_comm
  refine ⟨e, fun {a b} ↦ ?_, fun {a b} ↦ ?_⟩
  · by_cases ha : a.1 = P <;> by_cases hb : b.1 = P
    · have hab : a = b := Subtype.ext (ha.trans hb.symm); subst hab; simp
    · have ha' : a = ⟨P, hne⟩ := Subtype.ext ha; subst ha'; exact hb_ns hb
    · have hb' : b = ⟨P, hne⟩ := Subtype.ext hb; subst hb'
      rw [adj_comm, ((T.quotient parts).contract hne).adj_comm]; exact hb_ns ha
    · rw [quotient_adj, contract_adj_other hne ha hb, quotient_adj, he_other ha, he_other hb,
        e.injective.ne_iff, ne_eq, Subtype.ext_iff]
  · by_cases ha : a.1 = P <;> by_cases hb : b.1 = P
    · have hab : a = b := Subtype.ext (ha.trans hb.symm); subst hab; simp
    · have ha' : a = ⟨P, hne⟩ := Subtype.ext ha; subst ha'; exact hr_ns hb
    · have hb' : b = ⟨P, hne⟩ := Subtype.ext hb; subst hb'
      rw [red_comm, ((T.quotient parts).contract hne).red_comm]; exact hr_ns ha
    · rw [quotient_red, contract_red_other hne ha hb, quotient_red, he_other ha, he_other hb,
        e.injective.ne_iff, ne_eq, Subtype.ext_iff]

@[simp] theorem quotientMergeIso_coe_eq (T : Trigraph V) {parts : Set (Set V)}
    (hP : Setoid.IsPartition parts) {P Q : parts} (hne : P ≠ Q) (R : {Z : parts // Z ≠ Q}) :
    ((T.quotientMergeIso hP hne R) : Set V) = if R.1 = P then P.1 ∪ Q.1 else R.1.1 := by
  rw [← Iso.coe_equiv]
  dsimp only [quotientMergeIso]
  by_cases hRP : R.1 = P <;> simp [hRP]

/-- Flatten a family `blocks : Set (Set parts)` of blocks over `parts : Set (Set V)` into a family
of subsets of `V` by replacing each block `B ∈ blocks` with `⋃ P ∈ B, P.1`. -/
def flattenPartition {parts : Set (Set V)} (blocks : Set (Set parts)) : Set (Set V) :=
  (fun B : Set parts ↦ ⋃ P ∈ B, P.1) '' blocks

/-- Definitional unfolding of `Trigraph.flattenPartition`. -/
lemma flattenPartition_def {parts : Set (Set V)} (blocks : Set (Set parts)) :
    flattenPartition blocks = (fun B : Set parts ↦ ⋃ P ∈ B, P.1) '' blocks := by rfl

@[simp, grind =] theorem mem_flattenPartition_iff {parts : Set (Set V)}
    {blocks : Set (Set parts)} {S : Set V} :
    S ∈ flattenPartition blocks ↔ ∃ B ∈ blocks, (⋃ P ∈ B, P.1) = S := by rfl

/-- When `parts` is a partition of `V`, the block-union map `B ↦ ⋃ P ∈ B, P.1` is injective. -/
theorem flattenBlock_injective {parts : Set (Set V)} (hP : Setoid.IsPartition parts) :
    Function.Injective (fun B : Set parts ↦ ⋃ P ∈ B, P.1) := by
  intro B₁ B₂ h; dsimp only at h; ext P
  obtain ⟨x, hx⟩ := nonempty_of_mem_partition hP P.2
  have hmem : ∀ B : Set parts, x ∈ (⋃ P' ∈ B, P'.1) ↔ P ∈ B := fun B ↦ by
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨P', hP'B, hxP'⟩ ↦ ?_, fun hPB ↦ ⟨P, hPB, hx⟩⟩
    exact Subtype.ext ((hP.2 x).unique ⟨P.2, hx⟩ ⟨P'.2, hxP'⟩) ▸ hP'B
  rw [← hmem B₁, ← hmem B₂, h]

/-- For a partition `parts` of `V`, flattening preserves the cardinality of any block family. -/
theorem ncard_flattenPartition {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    (blocks : Set (Set parts)) : (flattenPartition blocks).ncard = blocks.ncard :=
  Set.ncard_image_of_injective blocks (flattenBlock_injective hP)

/-- Flattening commutes with `mergeParts`. -/
theorem flattenPartition_mergeParts {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    (blocks : Set (Set parts)) (B₁ B₂ : Set parts) :
    flattenPartition (mergeParts blocks B₁ B₂) =
      mergeParts (flattenPartition blocks) (⋃ P ∈ B₁, P.1) (⋃ P ∈ B₂, P.1) := by
  let f : Set parts → Set V := fun B ↦ ⋃ P ∈ B, P.1
  have hinj : Function.Injective f := flattenBlock_injective hP
  ext S; simp only [mem_flattenPartition_iff, mem_mergeParts_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, rfl | ⟨hBm, hB1, hB2⟩, rfl⟩
    · exact Or.inl (Set.biUnion_union B₁ B₂ Subtype.val)
    · exact Or.inr ⟨⟨B, hBm, rfl⟩, hinj.ne hB1, hinj.ne hB2⟩
  · rintro (rfl | ⟨⟨B, hBm, rfl⟩, hne1, hne2⟩)
    · exact ⟨B₁ ∪ B₂, Or.inl rfl, Set.biUnion_union B₁ B₂ Subtype.val⟩
    · exact ⟨B, Or.inr ⟨hBm, fun h ↦ hne1 (congrArg f h), fun h ↦ hne2 (congrArg f h)⟩, rfl⟩

/-- If `parts` is a partition of `V` and `blocks` is a partition of the subtype `parts`, then
`flattenPartition blocks` is a partition of `V`. -/
theorem isPartition_flattenPartition {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    {blocks : Set (Set parts)} (hQ : Setoid.IsPartition blocks) :
    Setoid.IsPartition (flattenPartition blocks) := by
  let f : Set parts → Set V := fun B ↦ ⋃ P ∈ B, P.1
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
    have hdisjB := disjoint_of_mem_partition hQ hB₁ hB₂ (fun h ↦ hne (congrArg f h))
    change Disjoint (f B₁) (f B₂); rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases Set.mem_iUnion₂.mp hx₁ with ⟨P₁, hP₁, hxP₁⟩
    rcases Set.mem_iUnion₂.mp hx₂ with ⟨P₂, hP₂, hxP₂⟩
    have heq : P₁ = P₂ := Subtype.ext ((hP.2 x).unique ⟨P₁.2, hxP₁⟩ ⟨P₂.2, hxP₂⟩)
    exact Set.disjoint_left.mp hdisjB hP₁ (heq ▸ hP₂)
  · intro x
    obtain ⟨P, ⟨hPm, hxP⟩, _⟩ := hP.2 x
    obtain ⟨B, ⟨hBm, hPB⟩, _⟩ := hQ.2 ⟨P, hPm⟩
    exact ⟨⋃ P' ∈ B, P'.1, ⟨B, hBm, rfl⟩, Set.mem_biUnion hPB hxP⟩
  · rintro ⟨B, hBm, hemp⟩
    obtain ⟨P, hPB⟩ := nonempty_of_mem_partition hQ hBm
    obtain ⟨x, hxP⟩ := nonempty_of_mem_partition hP P.2
    exact Set.notMem_empty x (hemp ▸ Set.mem_biUnion hPB hxP)

/-- Flattening transports a merge step `IsMergeStep blocks blocks'` on `parts` to a merge step on
`V`. -/
theorem IsMergeStep.flattenPartition {parts : Set (Set V)} (hP : Setoid.IsPartition parts)
    {blocks blocks' : Set (Set parts)} (hm : IsMergeStep blocks blocks') :
    IsMergeStep (flattenPartition blocks) (flattenPartition blocks') := by
  obtain ⟨B₁, hB₁, B₂, hB₂, hne, rfl⟩ := hm
  exact ⟨_, ⟨B₁, hB₁, rfl⟩, _, ⟨B₂, hB₂, rfl⟩, (flattenBlock_injective hP).ne hne,
    flattenPartition_mergeParts hP blocks B₁ B₂⟩

/-- Transitivity of trigraph quotients along nested partitions:
`(T.quotient parts).quotient blocks ≃ₜ T.quotient (flattenPartition blocks)`. -/
noncomputable def quotientQuotientIso (T : Trigraph V) {parts : Set (Set V)}
    {blocks : Set (Set parts)} (hP : Setoid.IsPartition parts) (hQ : Setoid.IsPartition blocks) :
    (T.quotient parts).quotient blocks ≃ₜ T.quotient (flattenPartition blocks) := by
  let e : blocks ≃ flattenPartition blocks :=
    Equiv.Set.image (fun B : Set parts ↦ ⋃ P ∈ B, P.1) blocks (flattenBlock_injective hP)
  have hP_ne_Q : ∀ {B₁ B₂ : blocks}, B₁ ≠ B₂ → ∀ P ∈ B₁.1, ∀ Q ∈ B₂.1, P ≠ Q :=
    fun {B₁ B₂} hne P hPB₁ Q hQB₂ hPQ ↦ Set.disjoint_left.mp
      (disjoint_of_mem_partition hQ B₁.2 B₂.2 (Subtype.ext_iff.not.mp hne)) hPB₁ (hPQ ▸ hQB₂)
  have hall_iff : ∀ {B₁ B₂ : blocks}, B₁ ≠ B₂ →
      ((∀ x ∈ (e B₁).1, ∀ y ∈ (e B₂).1, T.Adj x y) ↔
        ∀ P ∈ B₁.1, ∀ Q ∈ B₂.1, (T.quotient parts).Adj P Q) := fun {B₁ B₂} hne ↦ by
    change (∀ x ∈ ⋃ P ∈ B₁.1, P.1, ∀ y ∈ ⋃ Q ∈ B₂.1, Q.1, T.Adj x y) ↔ _
    simp only [Set.mem_iUnion, forall_exists_index, quotient_adj]
    exact ⟨fun h P hPB₁ Q hQB₂ ↦
      ⟨hP_ne_Q hne P hPB₁ Q hQB₂, fun x hx y hy ↦ h x P hPB₁ hx y Q hQB₂ hy⟩,
      fun h x P hPB₁ hx y Q hQB₂ hy ↦ (h P hPB₁ Q hQB₂).2 x hx y hy⟩
  refine ⟨e, fun {B₁ B₂} ↦ ?_, fun {B₁ B₂} ↦ ?_⟩
  · by_cases hne : B₁ = B₂
    · subst hne; simp
    · rw [quotient_adj, quotient_adj, e.injective.ne_iff]
      exact and_congr_right fun hne' ↦ hall_iff hne'
  · by_cases hne : B₁ = B₂
    · subst hne; simp
    · rw [quotient_red, quotient_red, e.injective.ne_iff]
      refine and_congr_right fun hne' ↦ and_congr (not_congr (hall_iff hne')) ?_
      change (∃ x ∈ ⋃ P ∈ B₁.1, P.1, ∃ y ∈ ⋃ Q ∈ B₂.1, Q.1, T.Union x y) ↔ _
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, y, hy, hbr⟩
        rcases Set.mem_iUnion₂.mp hx with ⟨P, hPB₁, hxP⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨Q, hQB₂, hyQ⟩
        exact ⟨P, hPB₁, Q, hQB₂,
          (quotient_union (nonempty_of_mem_partition hP P.2)
            (nonempty_of_mem_partition hP Q.2) (hP_ne_Q hne' P hPB₁ Q hQB₂)).mpr
            ⟨x, hxP, y, hyQ, hbr⟩⟩
      · rintro ⟨P, hPB₁, Q, hQB₂, hbr⟩
        obtain ⟨x, hxP, y, hyQ, hxy⟩ :=
          (quotient_union (nonempty_of_mem_partition hP P.2)
            (nonempty_of_mem_partition hP Q.2) (hP_ne_Q hne' P hPB₁ Q hQB₂)).mp hbr
        exact ⟨x, Set.mem_biUnion hPB₁ hxP, y, Set.mem_biUnion hQB₂ hyQ, hxy⟩

@[simp] theorem quotientQuotientIso_apply_coe (T : Trigraph V) {parts : Set (Set V)}
    {blocks : Set (Set parts)} (hP : Setoid.IsPartition parts) (hQ : Setoid.IsPartition blocks)
    (B : blocks) : ((T.quotientQuotientIso hP hQ B) : Set V) = ⋃ P ∈ B.1, P.1 := by rfl

end Quotients

end Trigraph

namespace SimpleGraph

/-! ### 3. Simple-graph quotient trigraphs -/
section SimpleGraphQuotient

variable {V : Type u}

/-- Quotient trigraph `G.toTrigraph.quotient parts` of a simple graph `G` by a family
of vertex subsets `parts : Set (Set V)`. -/
abbrev quotientTrigraph (G : SimpleGraph V) (parts : Set (Set V)) : Trigraph parts :=
  G.toTrigraph.quotient parts

/-- Two parts `P, Q : parts` are black-adjacent in `G.quotientTrigraph parts` if and only if
`P ≠ Q` and every vertex of `P` is `G`-adjacent to every vertex of `Q`. -/
theorem quotientTrigraph_adj_iff {G : SimpleGraph V} {parts : Set (Set V)} {P Q : parts} :
    (G.quotientTrigraph parts).Adj P Q ↔ P ≠ Q ∧ ∀ x ∈ P.1, ∀ y ∈ Q.1, G.Adj x y := by
  simp [quotientTrigraph]

/-- Two parts `P, Q : parts` are red-adjacent in `G.quotientTrigraph parts` if and only if `P ≠ Q`
and `P × Q` contains both a `G`-edge and a `G`-non-edge. -/
theorem quotientTrigraph_red_iff {G : SimpleGraph V} {parts : Set (Set V)} {P Q : parts} :
    (G.quotientTrigraph parts).Red P Q ↔
      P ≠ Q ∧ (∃ x ∈ P.1, ∃ y ∈ Q.1, G.Adj x y) ∧ (∃ x ∈ P.1, ∃ y ∈ Q.1, ¬ G.Adj x y) := by
  rw [quotientTrigraph, Trigraph.quotient_red]
  simp only [Trigraph.union_iff, toTrigraph_adj, toTrigraph_red, or_false]
  push Not; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ ↦ ⟨h1, h2, h3⟩⟩

end SimpleGraphQuotient

end SimpleGraph
