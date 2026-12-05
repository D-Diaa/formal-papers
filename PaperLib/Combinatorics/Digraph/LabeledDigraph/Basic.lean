module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

/-!
# Edge-Labelled Directed Multigraphs: Complete Lattice, Directed Walks, Levels, and Isomorphisms

This module develops edge-labelled directed multigraphs (`PaperLib.Digraph.LabeledDigraph α L`),
specifying an active vertex subset `vertexSet : Set α` and an arc set `arcSet : Set (α × α × L)`
(with incidence predicate `HasArc u v l := (u, v, l) ∈ arcSet`) whose endpoints belong to
`vertexSet`:

1. **Multigraph arcs and action-weight pairs**: `arcSet`, `HasArc`, `arcTail`, `arcHead`, `arcEnds`,
   `arcLabel`, `arcAction`, `arcWeight`, and `labelSet`.
2. **Complete lattice and induced subgraphs**: `instPartialOrder`, `instCompleteLattice` (`⊔`,
   `sSup`, `⨆`), `noArcs`, `singleArc`, `eq_noArcs_sup_iSup_singleArc`, `induce`, `deleteVertices`,
   and `mapVertices`.
3. **Walks, acyclicity, sources, and extended-natural topological levels**: `Adj`, `SymmAdj`,
   `IsLoopless`, `IsAcyclic`, `IsConnected`, `IsFinite`, `IsSource`, `DirWalk`, and `level`
   (valued in `ℕ∞`, with unconditional source characterizations and finite-DAG attainment bounds).
4. **Morphisms, isomorphism invariants, and `Fin 3` separating benchmarks**: `Hom`, `Embedding`,
   `Iso` (`arcEquiv`, `level_eq`), and three-vertex separating multigraphs (`tournamentFin3`,
   `cycleFin3`, `parallelPathFin3`, `simplePathFin3`).

## Main declarations

- `PaperLib.Digraph.LabeledDigraph`, `PaperLib.Digraph.LabeledDigraph.arcSet`,
  `PaperLib.Digraph.LabeledDigraph.HasArc`, `PaperLib.Digraph.LabeledDigraph.arcTail`,
  `PaperLib.Digraph.LabeledDigraph.arcHead`, `PaperLib.Digraph.LabeledDigraph.arcEnds`,
  `PaperLib.Digraph.LabeledDigraph.arcLabel`, `PaperLib.Digraph.LabeledDigraph.arcAction`,
  `PaperLib.Digraph.LabeledDigraph.arcWeight`, `PaperLib.Digraph.LabeledDigraph.labelSet`
- `PaperLib.Digraph.LabeledDigraph.instPartialOrder`,
  `PaperLib.Digraph.LabeledDigraph.instCompleteLattice`,
  `PaperLib.Digraph.LabeledDigraph.noArcs`, `PaperLib.Digraph.LabeledDigraph.singleArc`,
  `PaperLib.Digraph.LabeledDigraph.eq_noArcs_sup_iSup_singleArc`,
  `PaperLib.Digraph.LabeledDigraph.induce`,
  `PaperLib.Digraph.LabeledDigraph.induce_eq_self_of_subset`,
  `PaperLib.Digraph.LabeledDigraph.deleteVertices`,
  `PaperLib.Digraph.LabeledDigraph.deleteVertices_deleteVertices`,
  `PaperLib.Digraph.LabeledDigraph.mapVertices`
- `PaperLib.Digraph.LabeledDigraph.Adj`, `PaperLib.Digraph.LabeledDigraph.SymmAdj`,
  `PaperLib.Digraph.LabeledDigraph.IsLoopless`, `PaperLib.Digraph.LabeledDigraph.IsAcyclic`,
  `PaperLib.Digraph.LabeledDigraph.isAcyclic_of_strict_pot`,
  `PaperLib.Digraph.LabeledDigraph.IsConnected`, `PaperLib.Digraph.LabeledDigraph.IsFinite`,
  `PaperLib.Digraph.LabeledDigraph.IsSource`, `PaperLib.Digraph.LabeledDigraph.DirWalk`,
  `PaperLib.Digraph.LabeledDigraph.level`,
  `PaperLib.Digraph.LabeledDigraph.DirWalk.length_le_level`,
  `PaperLib.Digraph.LabeledDigraph.level_eq_zero_iff_isSource`,
  `PaperLib.Digraph.LabeledDigraph.level_pos_iff_not_isSource`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.exists_dirWalk_length_eq_level`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.level_lt_ncard`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.level_ne_top`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.add_one_le_level_of_hasArc`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.level_lt_level_of_hasArc`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.exists_isSource_dirWalk`
- `PaperLib.Digraph.LabeledDigraph.Hom`, `PaperLib.Digraph.LabeledDigraph.Embedding`,
  `PaperLib.Digraph.LabeledDigraph.Iso`, `PaperLib.Digraph.LabeledDigraph.Iso.arcEquiv`,
  `PaperLib.Digraph.LabeledDigraph.Iso.level_eq`,
  `PaperLib.Digraph.LabeledDigraph.tournamentFin3`, `PaperLib.Digraph.LabeledDigraph.cycleFin3`,
  `PaperLib.Digraph.LabeledDigraph.parallelPathFin3`,
  `PaperLib.Digraph.LabeledDigraph.simplePathFin3`,
  `PaperLib.Digraph.LabeledDigraph.cycleFin3_not_iso_tournamentFin3`,
  `PaperLib.Digraph.LabeledDigraph.parallelPathFin3_not_iso_simplePathFin3`,
  `PaperLib.Digraph.LabeledDigraph.parallelPathFin3_not_iso_tournamentFin3`
-/

public section

open Function Relation Set

namespace PaperLib.Digraph

/-- An edge-labelled directed multigraph on ambient vertex type `α` and arc label type `L`,
consisting of an active vertex subset `vertexSet : Set α` and a set of directed labelled arcs
`arcSet : Set (α × α × L)` whose tails and heads belong to `vertexSet`. -/
@[ext]
structure LabeledDigraph (α L : Type*) where
  /-- The set of vertices of the edge-labelled directed multigraph. -/
  vertexSet : Set α
  /-- The set of directed labelled arcs `(u, v, l)` of the edge-labelled directed multigraph,
  where `u` is the tail, `v` is the head, and `l` is the label. -/
  arcSet : Set (α × α × L)
  /-- The tail of every arc belongs to `vertexSet`. -/
  tail_mem_of_hasArc : ∀ ⦃u v l⦄, (u, v, l) ∈ arcSet → u ∈ vertexSet
  /-- The head of every arc belongs to `vertexSet`. -/
  head_mem_of_hasArc : ∀ ⦃u v l⦄, (u, v, l) ∈ arcSet → v ∈ vertexSet

namespace LabeledDigraph

/-! ### Carrier extensionality, arc sets, endpoint maps, and label sets -/

section Incidence
variable {α L : Type*} (G : LabeledDigraph α L)
/-- Directed labelled arc incidence: `G.HasArc u v l` means `(u, v, l) ∈ G.arcSet`, i.e., there is
a directed arc from tail `u` to head `v` carrying label `l`. -/
@[expose] def HasArc (u v : α) (l : L) : Prop := (u, v, l) ∈ G.arcSet

/-- Equality of `LabeledDigraph`s from vertex-set equality and pointwise `HasArc` equivalence. -/
theorem ext_of_eq {G₁ G₂ : LabeledDigraph α L} (hv : G₁.vertexSet = G₂.vertexSet)
    (ha : ∀ u v l, G₁.HasArc u v l ↔ G₂.HasArc u v l) : G₁ = G₂ :=
  LabeledDigraph.ext hv (Set.ext fun ⟨u, v, l⟩ ↦ ha u v l)

lemma arcSet_def : G.arcSet = {e | G.HasArc e.1 e.2.1 e.2.2} := rfl

@[simp, grind =] theorem mem_arcSet_iff {G : LabeledDigraph α L} {e : α × α × L} :
    e ∈ G.arcSet ↔ G.HasArc e.1 e.2.1 e.2.2 := Iff.rfl

/-- The tail vertex of an arc `e : G.arcSet` as an element of `G.vertexSet`. -/
@[expose] def arcTail (e : G.arcSet) : G.vertexSet := ⟨e.1.1, G.tail_mem_of_hasArc e.2⟩

lemma arcTail_def (e : G.arcSet) : G.arcTail e = ⟨e.1.1, G.tail_mem_of_hasArc e.2⟩ := rfl

@[simp, grind =] theorem val_arcTail (e : G.arcSet) : (G.arcTail e : α) = e.1.1 := rfl

/-- The head vertex of an arc `e : G.arcSet` as an element of `G.vertexSet`. -/
@[expose] def arcHead (e : G.arcSet) : G.vertexSet := ⟨e.1.2.1, G.head_mem_of_hasArc e.2⟩

lemma arcHead_def (e : G.arcSet) : G.arcHead e = ⟨e.1.2.1, G.head_mem_of_hasArc e.2⟩ := rfl

@[simp, grind =] theorem val_arcHead (e : G.arcSet) : (G.arcHead e : α) = e.1.2.1 := rfl

/-- The ordered pair `(tail, head)` of active endpoints of an arc `e : G.arcSet`. -/
@[expose] def arcEnds (e : G.arcSet) : G.vertexSet × G.vertexSet := (G.arcTail e, G.arcHead e)

lemma arcEnds_def (e : G.arcSet) : G.arcEnds e = (G.arcTail e, G.arcHead e) := rfl

@[simp, grind =] theorem fst_arcEnds (e : G.arcSet) : (G.arcEnds e).1 = G.arcTail e := rfl

@[simp, grind =] theorem snd_arcEnds (e : G.arcSet) : (G.arcEnds e).2 = G.arcHead e := rfl

/-- The label carried by an arc `e : G.arcSet`. -/
@[expose] def arcLabel (e : G.arcSet) : L := e.1.2.2

lemma arcLabel_def (e : G.arcSet) : G.arcLabel e = e.1.2.2 := rfl

@[simp, grind =] theorem arcLabel_mk {G : LabeledDigraph α L} {u v : α} {l : L}
    (h : (u, v, l) ∈ G.arcSet) : G.arcLabel ⟨(u, v, l), h⟩ = l := rfl

/-- An arc in `G.arcSet` is uniquely determined by its ordered endpoint pair and its label. -/
theorem arcEnds_and_arcLabel_injective :
    Injective fun e : G.arcSet ↦ (G.arcEnds e, G.arcLabel e) := by
  rintro ⟨⟨u₁, v₁, l₁⟩, h₁⟩ ⟨⟨u₂, v₂, l₂⟩, h₂⟩ heq
  have h1 := congrArg (fun p ↦ ((p.1.1 : α), (p.1.2 : α), p.2)) heq
  simp only [fst_arcEnds, snd_arcEnds, val_arcTail, val_arcHead, arcLabel_mk, Prod.mk.injEq] at h1
  rcases h1 with ⟨rfl, rfl, rfl⟩; rfl

/-- The set of labels carried by at least one arc of `G`. -/
@[expose] def labelSet : Set L := {l | ∃ u v, G.HasArc u v l}

lemma labelSet_def : G.labelSet = {l | ∃ u v, G.HasArc u v l} := rfl

@[grind =] theorem mem_labelSet_iff {G : LabeledDigraph α L} {l : L} :
    l ∈ G.labelSet ↔ ∃ u v, G.HasArc u v l := Iff.rfl

theorem arcLabel_mem_labelSet (e : G.arcSet) : G.arcLabel e ∈ G.labelSet := ⟨e.1.1, e.1.2.1, e.2⟩

/-- The label set of `G` equals the range of `G.arcLabel` on `G.arcSet`. -/
theorem labelSet_eq_range_arcLabel : G.labelSet = range G.arcLabel := by
  ext l; exact ⟨fun ⟨u, v, h⟩ ↦ ⟨⟨(u, v, l), h⟩, rfl⟩, fun ⟨e, he⟩ ↦ he ▸ G.arcLabel_mem_labelSet e⟩
end Incidence

section ActionWeight
variable {α Act Weight : Type*} (G : LabeledDigraph α (Act × Weight))
/-- The action component of the label of an arc in an action-weight labelled digraph. -/
@[expose] def arcAction (e : G.arcSet) : Act := (G.arcLabel e).1

lemma arcAction_def (e : G.arcSet) : G.arcAction e = (G.arcLabel e).1 := rfl

/-- The weight component of the label of an arc in an action-weight labelled digraph. -/
@[expose] def arcWeight (e : G.arcSet) : Weight := (G.arcLabel e).2

lemma arcWeight_def (e : G.arcSet) : G.arcWeight e = (G.arcLabel e).2 := rfl

@[simp, grind =] theorem fst_arcLabel (e : G.arcSet) : (G.arcLabel e).1 = G.arcAction e := rfl

@[simp, grind =] theorem snd_arcLabel (e : G.arcSet) : (G.arcLabel e).2 = G.arcWeight e := rfl

@[simp, grind =] theorem prod_arcAction_arcWeight (e : G.arcSet) :
    (G.arcAction e, G.arcWeight e) = G.arcLabel e := rfl

@[simp, grind =] theorem arcAction_mk {G : LabeledDigraph α (Act × Weight)} {u v : α} {a : Act}
    {w : Weight} (h : (u, v, (a, w)) ∈ G.arcSet) : G.arcAction ⟨(u, v, (a, w)), h⟩ = a := rfl

@[simp, grind =] theorem arcWeight_mk {G : LabeledDigraph α (Act × Weight)} {u v : α} {a : Act}
    {w : Weight} (h : (u, v, (a, w)) ∈ G.arcSet) : G.arcWeight ⟨(u, v, (a, w)), h⟩ = w := rfl
end ActionWeight

/-! ### Complete lattice, atomic constructors, induced subgraphs, and vertex pushforward -/

section Lattice
variable {α β γ L : Type*}
/-- Subgraph ordering on `LabeledDigraph α L` by inclusion of vertices and labelled arcs. -/
instance instLE : LE (LabeledDigraph α L) where
  le G₁ G₂ := G₁.vertexSet ⊆ G₂.vertexSet ∧ ∀ ⦃u v l⦄, G₁.HasArc u v l → G₂.HasArc u v l

theorem le_def {G₁ G₂ : LabeledDigraph α L} :
    G₁ ≤ G₂ ↔ G₁.vertexSet ⊆ G₂.vertexSet ∧ ∀ ⦃u v l⦄, G₁.HasArc u v l → G₂.HasArc u v l := Iff.rfl

theorem vertexSet_mono {G₁ G₂ : LabeledDigraph α L} (h : G₁ ≤ G₂) : G₁.vertexSet ⊆ G₂.vertexSet :=
  h.1

theorem hasArc_mono {G₁ G₂ : LabeledDigraph α L} (h : G₁ ≤ G₂) {u v : α} {l : L}
    (ha : G₁.HasArc u v l) : G₂.HasArc u v l := h.2 ha

theorem arcSet_mono {G₁ G₂ : LabeledDigraph α L} (h : G₁ ≤ G₂) : G₁.arcSet ⊆ G₂.arcSet :=
  fun _ ha ↦ h.2 ha

theorem labelSet_mono {G₁ G₂ : LabeledDigraph α L} (h : G₁ ≤ G₂) : G₁.labelSet ⊆ G₂.labelSet :=
  fun _ ⟨u, v, ha⟩ ↦ ⟨u, v, h.2 ha⟩

/-- Partial order on `LabeledDigraph α L` by subgraph inclusion. -/
instance instPartialOrder : PartialOrder (LabeledDigraph α L) where
  le := instLE.le
  le_refl _ := ⟨Subset.rfl, fun _ _ _ h ↦ h⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, fun _ _ _ h ↦ h₂₃.2 (h₁₂.2 h)⟩
  le_antisymm _ _ h₁₂ h₂₁ := ext_of_eq (Subset.antisymm h₁₂.1 h₂₁.1)
    fun u v l ↦ ⟨@h₁₂.2 u v l, @h₂₁.2 u v l⟩

/-- Complete lattice structure on `LabeledDigraph α L` ordered by subgraph inclusion. -/
instance instCompleteLattice : CompleteLattice (LabeledDigraph α L) where
  __ := instPartialOrder
  bot := ⟨∅, ∅, fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩
  bot_le _ := ⟨empty_subset _, fun _ _ _ h ↦ False.elim h⟩
  top := ⟨univ, univ, fun u _ _ _ ↦ mem_univ u, fun _ v _ _ ↦ mem_univ v⟩
  le_top _ := ⟨subset_univ _, fun _ _ _ _ ↦ trivial⟩
  sup G₁ G₂ :=
    ⟨G₁.vertexSet ∪ G₂.vertexSet, G₁.arcSet ∪ G₂.arcSet,
      fun _ _ _ h ↦ h.imp (@G₁.tail_mem_of_hasArc _ _ _) (@G₂.tail_mem_of_hasArc _ _ _),
      fun _ _ _ h ↦ h.imp (@G₁.head_mem_of_hasArc _ _ _) (@G₂.head_mem_of_hasArc _ _ _)⟩
  le_sup_left _ _ := ⟨subset_union_left, fun _ _ _ h ↦ Or.inl h⟩
  le_sup_right _ _ := ⟨subset_union_right, fun _ _ _ h ↦ Or.inr h⟩
  sup_le _ _ _ h₁ h₂ := ⟨union_subset h₁.1 h₂.1, fun _ _ _ h ↦ h.elim (@h₁.2 _ _ _) (@h₂.2 _ _ _)⟩
  inf G₁ G₂ :=
    ⟨G₁.vertexSet ∩ G₂.vertexSet, G₁.arcSet ∩ G₂.arcSet,
      fun _ _ _ h ↦ ⟨G₁.tail_mem_of_hasArc h.1, G₂.tail_mem_of_hasArc h.2⟩,
      fun _ _ _ h ↦ ⟨G₁.head_mem_of_hasArc h.1, G₂.head_mem_of_hasArc h.2⟩⟩
  inf_le_left _ _ := ⟨inter_subset_left, fun _ _ _ h ↦ h.1⟩
  inf_le_right _ _ := ⟨inter_subset_right, fun _ _ _ h ↦ h.2⟩
  le_inf _ _ _ h₁ h₂ := ⟨subset_inter h₁.1 h₂.1, fun _ _ _ h ↦ ⟨h₁.2 h, h₂.2 h⟩⟩
  sSup s :=
    ⟨⋃ G ∈ s, G.vertexSet, {e | ∃ G ∈ s, G.HasArc e.1 e.2.1 e.2.2},
      fun _ _ _ ⟨G, hG, ha⟩ ↦ mem_biUnion hG (G.tail_mem_of_hasArc ha),
      fun _ _ _ ⟨G, hG, ha⟩ ↦ mem_biUnion hG (G.head_mem_of_hasArc ha)⟩
  isLUB_sSup _ :=
    ⟨fun G hG ↦ ⟨subset_biUnion_of_mem hG, fun _ _ _ ha ↦ ⟨G, hG, ha⟩⟩,
      fun _ hB ↦ ⟨iUnion₂_subset fun _ hG ↦ (hB hG).1, fun _ _ _ ⟨_, hG, ha⟩ ↦ (hB hG).2 ha⟩⟩
  sInf s :=
    ⟨⋂ G ∈ s, G.vertexSet,
      {e | e.1 ∈ (⋂ G ∈ s, G.vertexSet) ∧ e.2.1 ∈ (⋂ G ∈ s, G.vertexSet) ∧
        ∀ G ∈ s, G.HasArc e.1 e.2.1 e.2.2},
      fun _ _ _ h ↦ h.1, fun _ _ _ h ↦ h.2.1⟩
  isGLB_sInf _ :=
    ⟨fun G hG ↦ ⟨biInter_subset_of_mem hG, fun _ _ _ h ↦ h.2.2 G hG⟩,
      fun B hB ↦ ⟨subset_iInter₂ fun _ hG ↦ (hB hG).1,
        fun _ _ _ ha ↦ ⟨mem_iInter₂.mpr fun _ hG ↦ (hB hG).1 (B.tail_mem_of_hasArc ha),
          mem_iInter₂.mpr fun _ hG ↦ (hB hG).1 (B.head_mem_of_hasArc ha),
          fun _ hG ↦ (hB hG).2 ha⟩⟩⟩

@[simp, grind =] theorem vertexSet_bot : (⊥ : LabeledDigraph α L).vertexSet = ∅ := rfl

@[simp] theorem hasArc_bot (u v : α) (l : L) : ¬ (⊥ : LabeledDigraph α L).HasArc u v l := id

@[simp, grind =] theorem arcSet_bot : (⊥ : LabeledDigraph α L).arcSet = ∅ := rfl

@[simp, grind =] theorem labelSet_bot : (⊥ : LabeledDigraph α L).labelSet = ∅ := by
  ext l; simp [mem_labelSet_iff]

@[simp, grind =] theorem vertexSet_top : (⊤ : LabeledDigraph α L).vertexSet = univ := rfl

@[simp] theorem hasArc_top (u v : α) (l : L) : (⊤ : LabeledDigraph α L).HasArc u v l := trivial

@[simp, grind =] theorem arcSet_top : (⊤ : LabeledDigraph α L).arcSet = univ := rfl

@[simp, grind =] theorem labelSet_top [Nonempty α] : (⊤ : LabeledDigraph α L).labelSet = univ := by
  ext l; obtain ⟨u⟩ := ‹Nonempty α›; exact ⟨fun _ ↦ mem_univ l, fun _ ↦ ⟨u, u, trivial⟩⟩

section LatticeSimp
variable (G₁ G₂ : LabeledDigraph α L) (s : Set (LabeledDigraph α L))
/-- Binary join takes the union of active vertex sets. -/
@[simp, grind =] theorem vertexSet_sup : (G₁ ⊔ G₂).vertexSet = G₁.vertexSet ∪ G₂.vertexSet := rfl

/-- Binary join takes the disjunction of labelled arc incidences. -/
@[simp, grind =] theorem hasArc_sup (u v : α) (l : L) :
    (G₁ ⊔ G₂).HasArc u v l ↔ G₁.HasArc u v l ∨ G₂.HasArc u v l := Iff.rfl

/-- Binary join takes the union of arc sets. -/
@[simp, grind =] theorem arcSet_sup : (G₁ ⊔ G₂).arcSet = G₁.arcSet ∪ G₂.arcSet := rfl

/-- Binary join takes the union of label sets. -/
@[simp, grind =] theorem labelSet_sup : (G₁ ⊔ G₂).labelSet = G₁.labelSet ∪ G₂.labelSet := by
  ext l; simp only [mem_labelSet_iff, hasArc_sup, mem_union]; aesop

@[simp, grind =] theorem vertexSet_inf : (G₁ ⊓ G₂).vertexSet = G₁.vertexSet ∩ G₂.vertexSet := rfl

@[simp, grind =] theorem hasArc_inf (u v : α) (l : L) :
    (G₁ ⊓ G₂).HasArc u v l ↔ G₁.HasArc u v l ∧ G₂.HasArc u v l := Iff.rfl

@[simp, grind =] theorem arcSet_inf : (G₁ ⊓ G₂).arcSet = G₁.arcSet ∩ G₂.arcSet := rfl

theorem labelSet_inf_subset : (G₁ ⊓ G₂).labelSet ⊆ G₁.labelSet ∩ G₂.labelSet :=
  subset_inter (labelSet_mono inf_le_left) (labelSet_mono inf_le_right)

@[simp, grind =] theorem vertexSet_sSup : (sSup s).vertexSet = ⋃ H ∈ s, H.vertexSet := rfl

@[simp, grind =] theorem hasArc_sSup (u v : α) (l : L) :
    (sSup s).HasArc u v l ↔ ∃ H ∈ s, H.HasArc u v l := Iff.rfl

@[simp, grind =] theorem arcSet_sSup : (sSup s).arcSet = ⋃ H ∈ s, H.arcSet := by ext e; simp

@[simp, grind =] theorem labelSet_sSup : (sSup s).labelSet = ⋃ H ∈ s, H.labelSet := by
  ext l; simp only [mem_labelSet_iff, hasArc_sSup, mem_iUnion]; aesop

@[simp, grind =] theorem vertexSet_sInf : (sInf s).vertexSet = ⋂ H ∈ s, H.vertexSet := rfl

@[simp, grind =] theorem hasArc_sInf (u v : α) (l : L) :
    (sInf s).HasArc u v l ↔
      u ∈ (⋂ H ∈ s, H.vertexSet) ∧ v ∈ (⋂ H ∈ s, H.vertexSet) ∧ ∀ H ∈ s, H.HasArc u v l := Iff.rfl
end LatticeSimp

/-- Indexed supremum takes the union of active vertex sets. -/
@[simp, grind =] theorem vertexSet_iSup {ι : Sort*} (f : ι → LabeledDigraph α L) :
    (⨆ i, f i).vertexSet = ⋃ i, (f i).vertexSet := by ext x; simp [iSup]

/-- Indexed supremum takes the existential quantification of labelled arc incidences. -/
@[simp, grind =] theorem hasArc_iSup {ι : Sort*} (f : ι → LabeledDigraph α L) (u v : α) (l : L) :
    (⨆ i, f i).HasArc u v l ↔ ∃ i, (f i).HasArc u v l := by simp [iSup]

/-- Indexed supremum takes the union of arc sets. -/
@[simp, grind =] theorem arcSet_iSup {ι : Sort*} (f : ι → LabeledDigraph α L) :
    (⨆ i, f i).arcSet = ⋃ i, (f i).arcSet := by ext e; simp

/-- Indexed supremum takes the union of label sets. -/
@[simp, grind =] theorem labelSet_iSup {ι : Sort*} (f : ι → LabeledDigraph α L) :
    (⨆ i, f i).labelSet = ⋃ i, (f i).labelSet := by
  ext l; simp only [mem_labelSet_iff, hasArc_iSup, mem_iUnion]; aesop

/-- The arc-free labelled digraph with active vertex set `S` and no arcs. -/
@[expose] def noArcs (S : Set α) : LabeledDigraph α L :=
  ⟨S, ∅, fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩

lemma noArcs_def (S : Set α) :
    (noArcs S : LabeledDigraph α L) = ⟨S, ∅,
      fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩ := rfl

@[simp, grind =] theorem vertexSet_noArcs (S : Set α) :
    (noArcs S : LabeledDigraph α L).vertexSet = S := rfl

@[simp] theorem hasArc_noArcs (S : Set α) (u v : α) (l : L) :
    ¬ (noArcs S : LabeledDigraph α L).HasArc u v l := id

@[simp, grind =] theorem arcSet_noArcs (S : Set α) :
    (noArcs S : LabeledDigraph α L).arcSet = ∅ := rfl

@[simp, grind =] theorem labelSet_noArcs (S : Set α) :
    (noArcs S : LabeledDigraph α L).labelSet = ∅ := by ext l; simp [mem_labelSet_iff]

@[simp, grind =] theorem noArcs_empty : (noArcs ∅ : LabeledDigraph α L) = ⊥ := rfl

@[simp, grind =] theorem noArcs_le_iff {S : Set α} {G : LabeledDigraph α L} :
    noArcs S ≤ G ↔ S ⊆ G.vertexSet :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ ha ↦ False.elim ha⟩⟩

/-- The labelled digraph consisting of a single directed arc `(u, v, l)` on vertex set `{u, v}`. -/
@[expose] def singleArc (u v : α) (l : L) : LabeledDigraph α L :=
  ⟨{u, v}, {e | e.1 = u ∧ e.2.1 = v ∧ e.2.2 = l},
    fun _ _ _ h ↦ mem_insert_iff.mpr (Or.inl h.1),
    fun _ _ _ h ↦ mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h.2.1))⟩

lemma singleArc_def (u v : α) (l : L) :
    singleArc u v l = ⟨{u, v}, {e | e.1 = u ∧ e.2.1 = v ∧ e.2.2 = l},
      fun _ _ _ h ↦ mem_insert_iff.mpr (Or.inl h.1),
      fun _ _ _ h ↦ mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h.2.1))⟩ := rfl

@[simp, grind =] theorem vertexSet_singleArc (u v : α) (l : L) :
    (singleArc u v l).vertexSet = {u, v} := rfl

@[simp, grind =] theorem hasArc_singleArc (u v x y : α) (l m : L) :
    (singleArc u v l).HasArc x y m ↔ x = u ∧ y = v ∧ m = l := Iff.rfl

@[simp, grind =] theorem arcSet_singleArc (u v : α) (l : L) :
    (singleArc u v l).arcSet = {(u, v, l)} := by ext ⟨x, y, m⟩; simp

@[simp, grind =] theorem labelSet_singleArc (u v : α) (l : L) :
    (singleArc u v l).labelSet = {l} := by
  ext m; simp only [mem_labelSet_iff, hasArc_singleArc, mem_singleton_iff]
  exact ⟨fun ⟨_, _, _, _, hm⟩ ↦ hm, fun hm ↦ ⟨u, v, rfl, rfl, hm⟩⟩

@[simp, grind =] theorem singleArc_le_iff {u v : α} {l : L} {G : LabeledDigraph α L} :
    singleArc u v l ≤ G ↔ G.HasArc u v l := by
  refine ⟨fun h ↦ h.2 ⟨rfl, rfl, rfl⟩, fun ha ↦ ⟨?_, fun _ _ _ h ↦ ?_⟩⟩
  · rintro x (rfl | rfl)
    · exact G.tail_mem_of_hasArc ha
    · exact G.head_mem_of_hasArc ha
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact ha

/-- Every edge-labelled directed multigraph decomposes as the join of its arc-free vertex graph
and the indexed supremum of its single-arc subgraphs. -/
theorem eq_noArcs_sup_iSup_singleArc (G : LabeledDigraph α L) :
    G = noArcs G.vertexSet ⊔ ⨆ e : G.arcSet, singleArc e.1.1 e.1.2.1 e.1.2.2 := by
  refine le_antisymm (le_def.mpr ⟨subset_union_left, fun u v l ha ↦ Or.inr ?_⟩)
    (sup_le (noArcs_le_iff.mpr Subset.rfl) (iSup_le fun e ↦ singleArc_le_iff.mpr e.2))
  rw [mem_arcSet_iff, hasArc_iSup]
  exact ⟨⟨(u, v, l), ha⟩, rfl, rfl, rfl⟩

section InduceAndDelete
variable (G : LabeledDigraph α L) (S T : Set α)
/-- The subgraph of `G` induced by `S : Set α`, retaining active vertices and arcs inside `S`. -/
@[expose] def induce : LabeledDigraph α L :=
  ⟨G.vertexSet ∩ S, {e | G.HasArc e.1 e.2.1 e.2.2 ∧ e.1 ∈ S ∧ e.2.1 ∈ S},
    fun _ _ _ h ↦ ⟨G.tail_mem_of_hasArc h.1, h.2.1⟩,
    fun _ _ _ h ↦ ⟨G.head_mem_of_hasArc h.1, h.2.2⟩⟩

lemma induce_def :
    G.induce S = ⟨G.vertexSet ∩ S, {e | G.HasArc e.1 e.2.1 e.2.2 ∧ e.1 ∈ S ∧ e.2.1 ∈ S},
      fun _ _ _ h ↦ ⟨G.tail_mem_of_hasArc h.1, h.2.1⟩,
      fun _ _ _ h ↦ ⟨G.head_mem_of_hasArc h.1, h.2.2⟩⟩ := rfl

@[simp, grind =] theorem vertexSet_induce : (G.induce S).vertexSet = G.vertexSet ∩ S := rfl

@[simp, grind =] theorem hasArc_induce (u v : α) (l : L) :
    (G.induce S).HasArc u v l ↔ G.HasArc u v l ∧ u ∈ S ∧ v ∈ S := Iff.rfl

@[simp, grind =] theorem arcSet_induce :
    (G.induce S).arcSet = {e ∈ G.arcSet | e.1 ∈ S ∧ e.2.1 ∈ S} := rfl

/-- Every induced subgraph of `G` is a subgraph of `G`. -/
theorem induce_le : G.induce S ≤ G := ⟨inter_subset_left, fun _ _ _ h ↦ h.1⟩

/-- Inducing on `Set.univ` leaves `G` unchanged. -/
@[simp, grind =] theorem induce_univ : G.induce univ = G :=
  ext_of_eq (inter_univ G.vertexSet) fun _ _ _ ↦ by simp

/-- Iterated induced subgraphs compose via set intersection. -/
@[simp, grind =] theorem induce_induce : (G.induce S).induce T = G.induce (S ∩ T) :=
  ext_of_eq (inter_assoc G.vertexSet S T) fun _ _ _ ↦ by
    simp only [hasArc_induce, mem_inter_iff]; tauto

/-- Inducing is monotone in both the graph and the inducing vertex subset. -/
theorem induce_mono {G₁ G₂ : LabeledDigraph α L} {S₁ S₂ : Set α}
    (hG : G₁ ≤ G₂) (hS : S₁ ⊆ S₂) : G₁.induce S₁ ≤ G₂.induce S₂ :=
  ⟨inter_subset_inter hG.1 hS, fun _ _ _ ⟨ha, hu, hv⟩ ↦ ⟨hG.2 ha, hS hu, hS hv⟩⟩

/-- Deletion of a vertex subset `S : Set α` from `G`, defined as `G.induce Sᶜ`. -/
@[expose] def deleteVertices : LabeledDigraph α L := G.induce Sᶜ

lemma deleteVertices_def : G.deleteVertices S = G.induce Sᶜ := rfl

@[simp, grind =] theorem vertexSet_deleteVertices :
    (G.deleteVertices S).vertexSet = G.vertexSet \ S := rfl

@[simp, grind =] theorem hasArc_deleteVertices (u v : α) (l : L) :
    (G.deleteVertices S).HasArc u v l ↔ G.HasArc u v l ∧ u ∉ S ∧ v ∉ S := Iff.rfl

theorem deleteVertices_le : G.deleteVertices S ≤ G := G.induce_le Sᶜ

/-- Iterated vertex deletions compose via set union. -/
@[simp, grind =] theorem deleteVertices_deleteVertices :
    (G.deleteVertices S).deleteVertices T = G.deleteVertices (S ∪ T) := by
  rw [deleteVertices_def, deleteVertices_def, induce_induce, ← compl_union, ← deleteVertices_def]
end InduceAndDelete

/-- Inducing on any superset of `G.vertexSet` leaves `G` unchanged. -/
theorem induce_eq_self_of_subset {G : LabeledDigraph α L} {S : Set α} (hS : G.vertexSet ⊆ S) :
    G.induce S = G :=
  ext_of_eq (inter_eq_left.mpr hS) fun _ _ _ ↦
    ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, hS (G.tail_mem_of_hasArc ha), hS (G.head_mem_of_hasArc ha)⟩⟩

section MapVertices
variable (f : α → β) (G G₁ G₂ : LabeledDigraph α L)
/-- Pushforward of an edge-labelled directed multigraph along a vertex map `f : α → β`. -/
@[expose] def mapVertices : LabeledDigraph β L :=
  ⟨f '' G.vertexSet, {e | ∃ u v, G.HasArc u v e.2.2 ∧ f u = e.1 ∧ f v = e.2.1},
    fun _ _ _ ⟨u, _, ha, hfu, _⟩ ↦ ⟨u, G.tail_mem_of_hasArc ha, hfu⟩,
    fun _ _ _ ⟨_, v, ha, _, hfv⟩ ↦ ⟨v, G.head_mem_of_hasArc ha, hfv⟩⟩

lemma mapVertices_def :
    G.mapVertices f = ⟨f '' G.vertexSet,
      {e | ∃ u v, G.HasArc u v e.2.2 ∧ f u = e.1 ∧ f v = e.2.1},
      fun _ _ _ ⟨u, _, ha, hfu, _⟩ ↦ ⟨u, G.tail_mem_of_hasArc ha, hfu⟩,
      fun _ _ _ ⟨_, v, ha, _, hfv⟩ ↦ ⟨v, G.head_mem_of_hasArc ha, hfv⟩⟩ := rfl

@[simp, grind =] theorem vertexSet_mapVertices : (G.mapVertices f).vertexSet = f '' G.vertexSet :=
  rfl

@[simp, grind =] theorem hasArc_mapVertices (x y : β) (l : L) :
    (G.mapVertices f).HasArc x y l ↔ ∃ u v, G.HasArc u v l ∧ f u = x ∧ f v = y := Iff.rfl

@[simp, grind =] theorem labelSet_mapVertices : (G.mapVertices f).labelSet = G.labelSet := by
  ext l; simp only [mem_labelSet_iff, hasArc_mapVertices]
  exact ⟨fun ⟨_, _, u, v, ha, _, _⟩ ↦ ⟨u, v, ha⟩, fun ⟨u, v, ha⟩ ↦ ⟨f u, f v, u, v, ha, rfl, rfl⟩⟩

/-- Vertex pushforward along `id` is the identity on `LabeledDigraph α L`. -/
@[simp, grind =] theorem mapVertices_id : G.mapVertices id = G :=
  ext_of_eq (image_id G.vertexSet) fun _ _ _ ↦ by simp

theorem mapVertices_mono {H₁ H₂ : LabeledDigraph α L} (h : H₁ ≤ H₂) :
    H₁.mapVertices f ≤ H₂.mapVertices f :=
  ⟨image_mono h.1, fun _ _ _ ⟨u, v, ha, hu, hv⟩ ↦ ⟨u, v, h.2 ha, hu, hv⟩⟩

/-- Vertex pushforward distributes over binary joins. -/
@[simp, grind =] theorem mapVertices_sup :
    (G₁ ⊔ G₂).mapVertices f = G₁.mapVertices f ⊔ G₂.mapVertices f :=
  ext_of_eq (image_union f G₁.vertexSet G₂.vertexSet) fun _ _ _ ↦ by
    simp only [hasArc_mapVertices, hasArc_sup]; aesop
end MapVertices
/-- Vertex pushforward is functorial under function composition. -/
@[simp, grind =] theorem mapVertices_comp (g : β → γ) (f : α → β) (G : LabeledDigraph α L) :
    (G.mapVertices f).mapVertices g = G.mapVertices (g ∘ f) :=
  ext_of_eq (image_image g f G.vertexSet) fun _ _ _ ↦ by
    simp only [hasArc_mapVertices, comp_apply]
    exact ⟨fun ⟨_, _, ⟨u, v, ha, hfu, hfv⟩, hgx, hgy⟩ ↦ ⟨u, v, ha, hfu ▸ hgx, hfv ▸ hgy⟩,
      fun ⟨u, v, ha, hx, hy⟩ ↦ ⟨f u, f v, ⟨u, v, ha, rfl, rfl⟩, hx, hy⟩⟩

/-- Vertex pushforward distributes over arbitrary indexed suprema. -/
@[simp, grind =] theorem mapVertices_iSup {ι : Sort*} (f : α → β) (F : ι → LabeledDigraph α L) :
    (⨆ i, F i).mapVertices f = ⨆ i, (F i).mapVertices f :=
  ext_of_eq (by simp only [vertexSet_mapVertices, vertexSet_iSup, image_iUnion]) fun _ _ _ ↦ by
    simp only [hasArc_mapVertices, hasArc_iSup]; aesop

theorem hasArc_mapVertices_of_injective {f : α → β} (hf : Injective f)
    (G : LabeledDigraph α L) (u v : α) (l : L) :
    (G.mapVertices f).HasArc (f u) (f v) l ↔ G.HasArc u v l := by
  simp only [hasArc_mapVertices, hf.eq_iff]
  exact ⟨fun ⟨_, _, ha, rfl, rfl⟩ ↦ ha, fun ha ↦ ⟨u, v, ha, rfl, rfl⟩⟩
end Lattice

/-! ### Adjacency, walks, acyclicity, connectedness, finiteness, sources, and levels -/

section WalksAndLevels
variable {α L : Type*}
/-- Directed adjacency in `G`, forgetting arc labels. -/
def Adj (G : LabeledDigraph α L) (u v : α) : Prop := ∃ l, G.HasArc u v l

lemma adj_def (G : LabeledDigraph α L) (u v : α) : G.Adj u v ↔ ∃ l, G.HasArc u v l := Iff.rfl

theorem HasArc.adj {G : LabeledDigraph α L} {u v : α} {l : L} (h : G.HasArc u v l) : G.Adj u v :=
  ⟨l, h⟩

theorem Adj.left_mem {G : LabeledDigraph α L} {u v : α} (h : G.Adj u v) : u ∈ G.vertexSet :=
  let ⟨_, ha⟩ := h; G.tail_mem_of_hasArc ha

theorem Adj.right_mem {G : LabeledDigraph α L} {u v : α} (h : G.Adj u v) : v ∈ G.vertexSet :=
  let ⟨_, ha⟩ := h; G.head_mem_of_hasArc ha

theorem Adj.mono {G₁ G₂ : LabeledDigraph α L} (hle : G₁ ≤ G₂) {u v : α} (h : G₁.Adj u v) :
    G₂.Adj u v := let ⟨l, ha⟩ := h; ⟨l, hle.2 ha⟩

/-- Symmetric underlying adjacency in `G`. -/
def SymmAdj (G : LabeledDigraph α L) (u v : α) : Prop := G.Adj u v ∨ G.Adj v u

lemma symmAdj_def (G : LabeledDigraph α L) (u v : α) :
    G.SymmAdj u v ↔ G.Adj u v ∨ G.Adj v u := Iff.rfl

theorem SymmAdj.symm {G : LabeledDigraph α L} {u v : α} (h : G.SymmAdj u v) : G.SymmAdj v u :=
  Or.symm h

theorem SymmAdj.left_mem {G : LabeledDigraph α L} {u v : α} (h : G.SymmAdj u v) : u ∈ G.vertexSet :=
  h.elim Adj.left_mem Adj.right_mem

theorem SymmAdj.right_mem {G : LabeledDigraph α L} {u v : α} (h : G.SymmAdj u v) :
    v ∈ G.vertexSet := h.elim Adj.right_mem Adj.left_mem

/-- A labelled digraph is loopless when no vertex carries a self-loop arc with any label. -/
def IsLoopless (G : LabeledDigraph α L) : Prop := ∀ u l, ¬ G.HasArc u u l

lemma isLoopless_def (G : LabeledDigraph α L) : G.IsLoopless ↔ ∀ u l, ¬ G.HasArc u u l := Iff.rfl

/-- A labelled digraph is acyclic (a DAG) when `TransGen G.Adj` is irreflexive. -/
def IsAcyclic (G : LabeledDigraph α L) : Prop := ∀ u, ¬ TransGen G.Adj u u

lemma isAcyclic_def (G : LabeledDigraph α L) : G.IsAcyclic ↔ ∀ u, ¬ TransGen G.Adj u u := Iff.rfl

/-- Every acyclic labelled digraph is loopless. -/
theorem IsAcyclic.isLoopless {G : LabeledDigraph α L} (hG : G.IsAcyclic) : G.IsLoopless :=
  fun u l ha ↦ hG u (.single ⟨l, ha⟩)

/-- Any subgraph of an acyclic labelled digraph is acyclic. -/
theorem IsAcyclic.mono {H G : LabeledDigraph α L} (hle : H ≤ G) (hG : G.IsAcyclic) : H.IsAcyclic :=
  fun u hc ↦ hG u (@TransGen.mono _ H.Adj G.Adj (fun _ _ hadj ↦ Adj.mono hle hadj) u u hc)

private lemma strict_pot_lt_of_transGen {G : LabeledDigraph α L} {f : α → ℕ}
    (hf : ∀ u v l, G.HasArc u v l → f u < f v) {u v : α} (ht : TransGen G.Adj u v) :
    f u < f v := by
  induction ht with
  | single hadj => rcases hadj with ⟨l, ha⟩; exact hf _ _ l ha
  | tail _ hadj ih => rcases hadj with ⟨l, ha⟩; exact ih.trans (hf _ _ l ha)

/-- Strict topological-potential criterion for acyclicity. -/
theorem isAcyclic_of_strict_pot {G : LabeledDigraph α L}
    (h : ∃ f : α → ℕ, ∀ u v l, G.HasArc u v l → f u < f v) : G.IsAcyclic :=
  let ⟨f, hf⟩ := h; fun u hc ↦ Nat.lt_irrefl (f u) (strict_pot_lt_of_transGen hf hc)

/-- Weak connectedness of `G`: `G.vertexSet` is nonempty and vertices are `SymmAdj`-linked. -/
def IsConnected (G : LabeledDigraph α L) : Prop :=
  G.vertexSet.Nonempty ∧
    ∀ ⦃u⦄, u ∈ G.vertexSet → ∀ ⦃v⦄, v ∈ G.vertexSet → ReflTransGen G.SymmAdj u v

lemma isConnected_def (G : LabeledDigraph α L) :
    G.IsConnected ↔ G.vertexSet.Nonempty ∧
      ∀ ⦃u⦄, u ∈ G.vertexSet → ∀ ⦃v⦄, v ∈ G.vertexSet → ReflTransGen G.SymmAdj u v := Iff.rfl

/-- Finiteness of an edge-labelled directed multigraph: `G.vertexSet` and `G.arcSet` are finite. -/
def IsFinite (G : LabeledDigraph α L) : Prop := G.vertexSet.Finite ∧ G.arcSet.Finite

lemma isFinite_def (G : LabeledDigraph α L) :
    G.IsFinite ↔ G.vertexSet.Finite ∧ G.arcSet.Finite := Iff.rfl

/-- Any subgraph of a finite labelled digraph is finite. -/
theorem IsFinite.mono {H G : LabeledDigraph α L} (hle : H ≤ G) (hG : G.IsFinite) : H.IsFinite :=
  ⟨hG.1.subset hle.1, hG.2.subset (arcSet_mono hle)⟩

/-- A finite labelled digraph uses only finitely many arc labels. -/
theorem IsFinite.labelSet_finite {G : LabeledDigraph α L} (hG : G.IsFinite) : G.labelSet.Finite :=
  (hG.2.image fun e : α × α × L ↦ e.2.2).subset fun l ⟨u, v, ha⟩ ↦ ⟨(u, v, l), ha, rfl⟩

/-- Every labelled digraph on finite ambient vertex and label types is finite. -/
theorem isFinite_of_finite (G : LabeledDigraph α L) [Finite α] [Finite L] : G.IsFinite :=
  ⟨toFinite G.vertexSet, toFinite G.arcSet⟩

/-- A vertex `v` is a source of `G` when `v ∈ G.vertexSet` and no arc of `G` enters `v`. -/
def IsSource (G : LabeledDigraph α L) (v : α) : Prop := v ∈ G.vertexSet ∧ ∀ u l, ¬ G.HasArc u v l

lemma isSource_def (G : LabeledDigraph α L) (v : α) :
    G.IsSource v ↔ v ∈ G.vertexSet ∧ ∀ u l, ¬ G.HasArc u v l := Iff.rfl

theorem IsSource.mem_vertexSet {G : LabeledDigraph α L} {v : α} (hv : G.IsSource v) :
    v ∈ G.vertexSet := hv.1

theorem IsSource.not_hasArc {G : LabeledDigraph α L} {v : α} (hv : G.IsSource v)
    (u : α) (l : L) : ¬ G.HasArc u v l := hv.2 u l

/-- A typed directed walk in `G` from `u` to `v`. -/
inductive DirWalk (G : LabeledDigraph α L) : α → α → Type _
  /-- The zero-arc directed walk at an active vertex `u ∈ G.vertexSet`. -/
  | nil {u : α} (hu : u ∈ G.vertexSet) : DirWalk G u u
  /-- Prepending a labelled arc `G.HasArc u v l` to a directed walk from `v` to `w`. -/
  | cons {u v w : α} {l : L} (h : G.HasArc u v l) (p : DirWalk G v w) : DirWalk G u w

namespace DirWalk
variable {G : LabeledDigraph α L}
theorem start_mem {u v : α} : G.DirWalk u v → u ∈ G.vertexSet
  | .nil hu => hu | .cons h _ => G.tail_mem_of_hasArc h

theorem end_mem {u v : α} : G.DirWalk u v → v ∈ G.vertexSet
  | .nil hu => hu | .cons _ p => p.end_mem

/-- The one-arc directed walk induced by `h : G.HasArc u v l`. -/
@[expose] def single {u v : α} {l : L} (h : G.HasArc u v l) : G.DirWalk u v :=
  .cons h (.nil (G.head_mem_of_hasArc h))

/-- The number of arcs in a directed walk `p : G.DirWalk u v`. -/
@[expose] def length {u v : α} : G.DirWalk u v → ℕ | .nil _ => 0 | .cons _ p => p.length + 1

@[simp, grind =] theorem length_nil {u : α} (hu : u ∈ G.vertexSet) :
    (DirWalk.nil hu : G.DirWalk u u).length = 0 := rfl

@[simp, grind =] theorem length_cons {u v w : α} {l : L} (h : G.HasArc u v l)
    (p : G.DirWalk v w) : (DirWalk.cons h p).length = p.length + 1 := rfl

@[simp, grind =] theorem length_single {u v : α} {l : L} (h : G.HasArc u v l) :
    (DirWalk.single h).length = 1 := rfl

/-- Endpoint reindexing of a directed walk along vertex equalities, preserving walk length. -/
@[expose] def copy {u u' v v' : α} (p : G.DirWalk u v) (hu : u = u') (hv : v = v') :
    G.DirWalk u' v' :=
  hu ▸ hv ▸ p

@[simp, grind =] theorem length_copy {u u' v v' : α} (p : G.DirWalk u v) (hu : u = u')
    (hv : v = v') : (p.copy hu hv).length = p.length := by subst hu; subst hv; rfl

/-- Concatenation of two directed walks `p : G.DirWalk u v` and `q : G.DirWalk v w`. -/
@[expose] def append {u v w : α} : G.DirWalk u v → G.DirWalk v w → G.DirWalk u w
  | .nil _, q => q | .cons h p, q => .cons h (p.append q)

@[simp, grind =] theorem nil_append {u v : α} (hu : u ∈ G.vertexSet) (q : G.DirWalk u v) :
    (DirWalk.nil hu).append q = q := rfl

@[simp, grind =] theorem cons_append {u v w z : α} {l : L} (h : G.HasArc u v l)
    (p : G.DirWalk v w) (q : G.DirWalk w z) :
    (DirWalk.cons h p).append q = .cons h (p.append q) := rfl

@[simp, grind =] theorem length_append {u v w : α} (p : G.DirWalk u v) (q : G.DirWalk v w) :
    (p.append q).length = p.length + q.length := by
  induction p with | nil _ => simp | cons _ _ ih => simp only [cons_append, length_cons, ih]; omega

/-- The ordered list of vertices visited by `p : G.DirWalk u v`, of length `p.length + 1`. -/
@[expose] def support {u v : α} : G.DirWalk u v → List α
  | .nil (u := u) _ => [u] | .cons (u := u) _ p => u :: p.support

@[simp, grind =] theorem support_nil {u : α} (hu : u ∈ G.vertexSet) :
    (DirWalk.nil hu : G.DirWalk u u).support = [u] := rfl

@[simp, grind =] theorem support_cons {u v w : α} {l : L} (h : G.HasArc u v l)
    (p : G.DirWalk v w) : (DirWalk.cons h p).support = u :: p.support := rfl

@[simp, grind =] theorem length_support {u v : α} (p : G.DirWalk u v) :
    p.support.length = p.length + 1 := by
  induction p with | nil _ => rfl | cons _ _ ih => simp [ih]

theorem start_mem_support {u v : α} (p : G.DirWalk u v) : u ∈ p.support := by cases p <;> simp

theorem mem_vertexSet_of_mem_support {u v x : α} (p : G.DirWalk u v) (hx : x ∈ p.support) :
    x ∈ G.vertexSet := by
  induction p with
  | nil hu => simp only [support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | cons h _ ih =>
    simp only [support_cons, List.mem_cons] at hx
    exact hx.elim (fun hxu ↦ hxu ▸ G.tail_mem_of_hasArc h) ih

theorem eq_or_transGen_of_mem_support {u v x : α} (p : G.DirWalk u v) (hx : x ∈ p.support) :
    u = x ∨ TransGen G.Adj u x := by
  induction p with
  | nil _ => simp only [support_nil, List.mem_singleton] at hx; exact Or.inl hx.symm
  | cons h _ ih =>
    simp only [support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact Or.inl rfl
    · exact (ih hxq).elim (fun hwx ↦ Or.inr (hwx ▸ .single h.adj))
        fun ht ↦ Or.inr (.head h.adj ht)

theorem transGen_of_length_pos {u v : α} (p : G.DirWalk u v) (hp : 0 < p.length) :
    TransGen G.Adj u v := by
  induction p with
  | nil _ => nomatch hp
  | cons h q ih =>
    cases q with
    | nil _ => exact .single h.adj
    | cons _ _ => exact .head h.adj (ih (Nat.succ_pos _))

theorem exists_incoming_of_length_pos {u v : α} (p : G.DirWalk u v) (hp : 0 < p.length) :
    ∃ w l, G.HasArc w v l := by
  induction p with
  | nil _ => nomatch hp
  | @cons x _ _ l h q ih =>
    cases q with | nil _ => exact ⟨x, l, h⟩ | cons _ _ => exact ih (Nat.succ_pos _)
end DirWalk

section LevelAPI
variable {G : LabeledDigraph α L}
private lemma exists_dirWalk_pos_of_transGen {u v : α}
    (ht : TransGen G.Adj u v) : ∃ p : G.DirWalk u v, 0 < p.length := by
  induction ht with
  | single hadj => rcases hadj with ⟨l, ha⟩; exact ⟨.single ha, Nat.one_pos⟩
  | tail _ hadj ih =>
    rcases hadj with ⟨l, ha⟩; rcases ih with ⟨p, _⟩
    refine ⟨p.append (.single ha), ?_⟩
    simp only [DirWalk.length_append, DirWalk.length_single]; omega

theorem exists_dirWalk_length_pos_iff {u v : α} :
    (∃ p : G.DirWalk u v, 0 < p.length) ↔ TransGen G.Adj u v :=
  ⟨fun ⟨p, hp⟩ ↦ p.transGen_of_length_pos hp, exists_dirWalk_pos_of_transGen⟩

/-- A directed walk from `u` to `v` exists iff `u = v ∈ G.vertexSet` or `TransGen G.Adj u v`. -/
theorem nonempty_dirWalk_iff {u v : α} :
    Nonempty (G.DirWalk u v) ↔ (u = v ∧ u ∈ G.vertexSet) ∨ TransGen G.Adj u v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases p with
    | nil hu => exact Or.inl ⟨rfl, hu⟩
    | cons h q => exact Or.inr ((DirWalk.cons h q).transGen_of_length_pos (Nat.succ_pos _))
  · rcases h with ⟨rfl, hu⟩ | ht
    · exact ⟨.nil hu⟩
    · rcases exists_dirWalk_pos_of_transGen ht with ⟨p, _⟩; exact ⟨p⟩

/-- In an acyclic labelled digraph, the vertex support of every directed walk has no duplicates. -/
theorem IsAcyclic.nodup_support (hG : G.IsAcyclic) {u v : α} (p : G.DirWalk u v) :
    p.support.Nodup := by
  induction p with
  | nil _ => exact List.nodup_singleton _
  | cons h q ih =>
    rw [DirWalk.support_cons, List.nodup_cons]
    refine ⟨fun huq ↦ ?_, ih⟩
    rcases q.eq_or_transGen_of_mem_support huq with rfl | ht
    · exact hG _ (.single h.adj)
    · exact hG _ (.head h.adj ht)

/-- On a finite-vertex DAG, every directed walk has length strictly below `G.vertexSet.ncard`. -/
theorem IsAcyclic.length_lt_ncard (hG : G.IsAcyclic) (hfin : G.vertexSet.Finite) {u v : α}
    (p : G.DirWalk u v) : p.length < G.vertexSet.ncard := by
  classical
  have hsub : (p.support.toFinset : Set α) ⊆ G.vertexSet :=
    fun _ hx ↦ p.mem_vertexSet_of_mem_support (List.mem_toFinset.mp hx)
  have hle := ncard_le_ncard hsub hfin
  rw [ncard_coe_finset, List.toFinset_card_of_nodup (hG.nodup_support p),
    DirWalk.length_support] at hle
  exact Nat.lt_of_succ_le hle

/-- The topological level of `v` in `G` in `ℕ∞`: supremum of lengths of directed walks in `G`
terminating at `v` (`0` when `v ∉ G.vertexSet`, and `⊤` when walk lengths are unbounded). -/
@[expose] noncomputable def level (G : LabeledDigraph α L) (v : α) : ℕ∞ :=
  ⨆ (u : α) (p : G.DirWalk u v), (p.length : ℕ∞)

lemma level_def (G : LabeledDigraph α L) (v : α) :
    G.level v = ⨆ (u : α) (p : G.DirWalk u v), (p.length : ℕ∞) := rfl

/-- Any vertex outside `G.vertexSet` has `level` equal to `0`. -/
theorem level_of_notMem {v : α} (hv : v ∉ G.vertexSet) : G.level v = 0 := by
  simp only [level_def, ENat.iSup_eq_zero]
  exact fun _ p ↦ absurd p.end_mem hv

/-- The length of any directed walk terminating at `v` is bounded above by `G.level v`. -/
theorem DirWalk.length_le_level {u v : α} (p : G.DirWalk u v) :
    (p.length : ℕ∞) ≤ G.level v :=
  le_iSup₂_of_le u p le_rfl

/-- For any active vertex `v ∈ G.vertexSet`, `G.level v = 0` iff `v` is a source of `G`. -/
theorem level_eq_zero_iff_isSource {v : α} (hv : v ∈ G.vertexSet) :
    G.level v = 0 ↔ G.IsSource v := by
  refine ⟨fun hl ↦ ⟨hv, fun u l ha ↦ ?_⟩, fun hs ↦ ?_⟩
  · have hle := (DirWalk.single ha).length_le_level
    rw [DirWalk.length_single, Nat.cast_one, hl] at hle
    exact not_le_of_gt zero_lt_one hle
  · simp only [level_def, ENat.iSup_eq_zero, Nat.cast_eq_zero]
    intro u p
    by_contra hpos
    rcases p.exists_incoming_of_length_pos (Nat.pos_of_ne_zero hpos) with ⟨w, l, ha⟩
    exact hs.not_hasArc w l ha

/-- For any active vertex `v ∈ G.vertexSet`, `0 < G.level v` iff `v` is not a source of `G`. -/
theorem level_pos_iff_not_isSource {v : α} (hv : v ∈ G.vertexSet) :
    0 < G.level v ↔ ¬ G.IsSource v :=
  pos_iff_ne_zero.trans (not_congr (G.level_eq_zero_iff_isSource hv))

/-- On a finite-vertex DAG, every vertex has finite topological level `G.level v ≠ ⊤`. -/
theorem IsAcyclic.level_ne_top (hG : G.IsAcyclic) (hfin : G.vertexSet.Finite) {v : α} :
    G.level v ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top G.vertexSet.ncard)
    (iSup₂_le fun _ p ↦ Nat.cast_le.mpr (hG.length_lt_ncard hfin p).le)

/-- On a finite-vertex DAG, `G.level v` is attained by a directed walk ending at `v`. -/
theorem IsAcyclic.exists_dirWalk_length_eq_level (hG : G.IsAcyclic) (hfin : G.vertexSet.Finite)
    {v : α} (hv : v ∈ G.vertexSet) :
    ∃ u, ∃ p : G.DirWalk u v, (p.length : ℕ∞) = G.level v := by
  have hne : Nonempty (Σ u : α, G.DirWalk u v) := ⟨⟨v, .nil hv⟩⟩
  have hlt : ⨆ x : Σ u : α, G.DirWalk u v, (x.2.length : ℕ∞) < ⊤ := by
    rw [iSup_sigma, ← level_def]
    exact lt_top_iff_ne_top.mpr (hG.level_ne_top hfin)
  rcases ENat.exists_eq_iSup_of_lt_top hlt with ⟨⟨u, p⟩, hp⟩
  rw [iSup_sigma, ← level_def] at hp
  exact ⟨u, p, hp⟩

/-- On a finite-vertex DAG, every active vertex has `G.level v < G.vertexSet.ncard`. -/
theorem IsAcyclic.level_lt_ncard (hG : G.IsAcyclic) (hfin : G.vertexSet.Finite)
    {v : α} (hv : v ∈ G.vertexSet) : G.level v < (G.vertexSet.ncard : ℕ∞) := by
  rcases hG.exists_dirWalk_length_eq_level hfin hv with ⟨_, p, hp⟩
  exact hp ▸ Nat.cast_lt.mpr (hG.length_lt_ncard hfin p)

/-- On a finite-vertex DAG, every arc `G.HasArc u v l` satisfies `G.level u + 1 ≤ G.level v`. -/
theorem IsAcyclic.add_one_le_level_of_hasArc (hG : G.IsAcyclic) (hfin : G.vertexSet.Finite)
    {u v : α} {l : L} (ha : G.HasArc u v l) : G.level u + 1 ≤ G.level v := by
  rcases hG.exists_dirWalk_length_eq_level hfin (G.tail_mem_of_hasArc ha) with ⟨_, p, hp⟩
  have hle := (p.append (.single ha)).length_le_level
  rw [DirWalk.length_append, DirWalk.length_single, Nat.cast_add, Nat.cast_one, hp] at hle
  exact hle

/-- On a finite-vertex DAG, topological levels strictly increase along every directed arc. -/
theorem IsAcyclic.level_lt_level_of_hasArc (hG : G.IsAcyclic) (hfin : G.vertexSet.Finite)
    {u v : α} {l : L} (ha : G.HasArc u v l) : G.level u < G.level v :=
  (ENat.add_one_le_iff (hG.level_ne_top hfin)).mp (hG.add_one_le_level_of_hasArc hfin ha)

/-- On a finite-vertex DAG, every active vertex is reachable by a directed walk from a source. -/
theorem IsAcyclic.exists_isSource_dirWalk (hG : G.IsAcyclic) (hfin : G.vertexSet.Finite)
    {v : α} (hv : v ∈ G.vertexSet) : ∃ s, G.IsSource s ∧ Nonempty (G.DirWalk s v) := by
  rcases hG.exists_dirWalk_length_eq_level hfin hv with ⟨s, p, hp⟩
  refine ⟨s, ⟨p.start_mem, fun _ _ ha ↦ ?_⟩, ⟨p⟩⟩
  have hle := (DirWalk.cons ha p).length_le_level
  rw [DirWalk.length_cons, Nat.cast_add, Nat.cast_one, hp] at hle
  exact not_lt_of_ge hle ((ENat.lt_add_one_iff (hG.level_ne_top hfin)).mpr le_rfl)
end LevelAPI
end WalksAndLevels

/-! ### Morphisms, embeddings, isomorphisms, and structural invariants -/

section Morphisms

/-- A homomorphism of edge-labelled directed multigraphs preserving active vertices and arcs. -/
@[ext]
structure Hom {α β L : Type*} (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) where
  /-- The map between active vertex sets. -/
  toFun : G₁.vertexSet → G₂.vertexSet
  /-- Every labelled arc between active vertices in `G₁` maps to an arc with the same label. -/
  map_hasArc : ∀ {u v : G₁.vertexSet} {l : L},
    G₁.HasArc u.1 v.1 l → G₂.HasArc (toFun u).1 (toFun v).1 l

namespace Hom
variable {α β γ L : Type*} {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
  {G₃ : LabeledDigraph γ L}
/-- The identity homomorphism on `G`. -/
def id (G : LabeledDigraph α L) : G.Hom G := ⟨_root_.id, fun h ↦ h⟩

/-- Composition of homomorphisms of edge-labelled directed multigraphs. -/
def comp (g : G₂.Hom G₃) (f : G₁.Hom G₂) : G₁.Hom G₃ :=
  ⟨g.toFun ∘ f.toFun, fun h ↦ g.map_hasArc (f.map_hasArc h)⟩

/-- Canonical inclusion homomorphism associated to `H₁ ≤ H₂`. -/
def ofLE {H₁ H₂ : LabeledDigraph α L} (h : H₁ ≤ H₂) : H₁.Hom H₂ :=
  ⟨fun u ↦ ⟨u.1, h.1 u.2⟩, fun ha ↦ h.2 ha⟩

/-- Pushforward of a directed walk in `G₁` along `f : G₁.Hom G₂`, preserving walk length. -/
def mapDirWalk (f : G₁.Hom G₂) :
    ∀ {u v : α} (hu : u ∈ G₁.vertexSet) (hv : v ∈ G₁.vertexSet),
      G₁.DirWalk u v → G₂.DirWalk (f.toFun ⟨u, hu⟩).1 (f.toFun ⟨v, hv⟩).1
  | _, _, hu, _, .nil _ => .nil (f.toFun ⟨_, hu⟩).2
  | _, _, hu, hv, .cons h q =>
    .cons (f.map_hasArc (u := ⟨_, hu⟩) (v := ⟨_, G₁.head_mem_of_hasArc h⟩) h)
      (f.mapDirWalk (G₁.head_mem_of_hasArc h) hv q)

@[simp, grind =] theorem length_mapDirWalk (f : G₁.Hom G₂) {u v : α} (hu : u ∈ G₁.vertexSet)
    (hv : v ∈ G₁.vertexSet) (p : G₁.DirWalk u v) : (f.mapDirWalk hu hv p).length = p.length := by
  induction p with | nil _ => rfl | cons _ _ ih => simp [mapDirWalk, ih]
end Hom

/-- An induced embedding of edge-labelled directed multigraphs. -/
@[ext]
structure Embedding {α β L : Type*} (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) where
  /-- The injective map between active vertex sets. -/
  toEmbedding : G₁.vertexSet ↪ G₂.vertexSet
  /-- Labelled arc incidence is preserved and reflected across `toEmbedding`. -/
  hasArc_iff : ∀ {u v : G₁.vertexSet} {l : L},
    G₁.HasArc u.1 v.1 l ↔ G₂.HasArc (toEmbedding u).1 (toEmbedding v).1 l

namespace Embedding
variable {α β γ L : Type*} {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
  {G₃ : LabeledDigraph γ L}
/-- The underlying homomorphism of an embedding. -/
def toHom (f : G₁.Embedding G₂) : G₁.Hom G₂ := ⟨f.toEmbedding, fun h ↦ f.hasArc_iff.mp h⟩

/-- The identity embedding on `G`. -/
@[expose] def refl (G : LabeledDigraph α L) : G.Embedding G := ⟨Function.Embedding.refl _, Iff.rfl⟩

/-- Composition of embeddings of edge-labelled directed multigraphs. -/
@[expose] def trans (f : G₁.Embedding G₂) (g : G₂.Embedding G₃) : G₁.Embedding G₃ :=
  ⟨f.toEmbedding.trans g.toEmbedding, f.hasArc_iff.trans g.hasArc_iff⟩

/-- Canonical embedding of an induced subgraph `G.induce S` into `G`. -/
def ofInduce (G : LabeledDigraph α L) (S : Set α) : (G.induce S).Embedding G where
  toEmbedding := ⟨fun u ↦ ⟨u.1, u.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  hasArc_iff {u v _} := ⟨fun h ↦ h.1, fun h ↦ ⟨h, u.2.2, v.2.2⟩⟩
end Embedding

/-- An isomorphism of edge-labelled directed multigraphs. -/
@[ext]
structure Iso {α β L : Type*} (G₁ : LabeledDigraph α L) (G₂ : LabeledDigraph β L) where
  /-- The bijection between the active vertex sets of `G₁` and `G₂`. -/
  vertexEquiv : G₁.vertexSet ≃ G₂.vertexSet
  /-- Labelled arc incidence is preserved and reflected across `vertexEquiv`. -/
  hasArc_iff : ∀ {u v : G₁.vertexSet} {l : L},
    G₁.HasArc u.1 v.1 l ↔ G₂.HasArc (vertexEquiv u).1 (vertexEquiv v).1 l

namespace Iso
section Constructors
variable {α β γ L : Type*} {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
  {G₃ : LabeledDigraph γ L}
/-- The underlying induced embedding of an isomorphism. -/
def toEmbedding (φ : G₁.Iso G₂) : G₁.Embedding G₂ := ⟨φ.vertexEquiv.toEmbedding, φ.hasArc_iff⟩

/-- The underlying homomorphism of an isomorphism. -/
def toHom (φ : G₁.Iso G₂) : G₁.Hom G₂ := φ.toEmbedding.toHom

/-- The identity isomorphism of `G`. -/
@[expose] def refl (G : LabeledDigraph α L) : G.Iso G := ⟨Equiv.refl _, Iff.rfl⟩

@[simp, grind =] theorem vertexEquiv_refl (G : LabeledDigraph α L) :
    (Iso.refl G).vertexEquiv = Equiv.refl G.vertexSet := rfl

/-- The inverse isomorphism of `φ : G₁.Iso G₂`. -/
@[expose] def symm (φ : G₁.Iso G₂) : G₂.Iso G₁ where
  vertexEquiv := φ.vertexEquiv.symm
  hasArc_iff {u v l} := by
    have h := φ.hasArc_iff (u := φ.vertexEquiv.symm u) (v := φ.vertexEquiv.symm v) (l := l)
    rw [φ.vertexEquiv.apply_symm_apply, φ.vertexEquiv.apply_symm_apply] at h; exact h.symm

@[simp, grind =] theorem vertexEquiv_symm (φ : G₁.Iso G₂) :
    φ.symm.vertexEquiv = φ.vertexEquiv.symm := rfl

@[simp, grind =] theorem symm_symm (φ : G₁.Iso G₂) : φ.symm.symm = φ := rfl

/-- Composition of isomorphisms of edge-labelled directed multigraphs. -/
@[expose] def trans (φ : G₁.Iso G₂) (ψ : G₂.Iso G₃) : G₁.Iso G₃ :=
  ⟨φ.vertexEquiv.trans ψ.vertexEquiv, φ.hasArc_iff.trans ψ.hasArc_iff⟩

@[simp, grind =] theorem vertexEquiv_trans (φ : G₁.Iso G₂) (ψ : G₂.Iso G₃) :
    (φ.trans ψ).vertexEquiv = φ.vertexEquiv.trans ψ.vertexEquiv := rfl

/-- Canonical isomorphism induced by equality `H₁ = H₂`. -/
@[expose] def ofEq {H₁ H₂ : LabeledDigraph α L} (h : H₁ = H₂) : H₁.Iso H₂ where
  vertexEquiv := ⟨fun u ↦ ⟨u.1, h ▸ u.2⟩, fun u ↦ ⟨u.1, h.symm ▸ u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  hasArc_iff := by subst h; exact Iff.rfl

@[simp, grind =] theorem val_vertexEquiv_ofEq {H₁ H₂ : LabeledDigraph α L} (h : H₁ = H₂)
    (u : H₁.vertexSet) : ((Iso.ofEq h).vertexEquiv u : α) = u.1 := rfl

/-- Pushing `G` forward along an injective map `f` yields `G.Iso (G.mapVertices f)`. -/
@[expose] noncomputable def mapVerticesOfInjective {G : LabeledDigraph α L} {f : α → β}
    (hf : Injective f) :
    G.Iso (G.mapVertices f) where
  vertexEquiv := Equiv.Set.image f G.vertexSet hf
  hasArc_iff {u v l} := (hasArc_mapVertices_of_injective hf G u.1 v.1 l).symm

theorem val_vertexEquiv_mapVerticesOfInjective {G : LabeledDigraph α L}
    {f : α → β} (hf : Injective f) (u : G.vertexSet) :
    ((mapVerticesOfInjective (G := G) hf).vertexEquiv u : β) = f u.1 := rfl
end Constructors

section Invariants
variable {α β L : Type*} {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
/-- Bijection between `G₁.arcSet` and `G₂.arcSet` induced by `φ : G₁.Iso G₂`. -/
@[expose] def arcEquiv (φ : G₁.Iso G₂) : G₁.arcSet ≃ G₂.arcSet where
  toFun e := ⟨((φ.vertexEquiv (G₁.arcTail e)).1, (φ.vertexEquiv (G₁.arcHead e)).1, G₁.arcLabel e),
    φ.hasArc_iff.mp e.2⟩
  invFun e := ⟨((φ.symm.vertexEquiv (G₂.arcTail e)).1, (φ.symm.vertexEquiv (G₂.arcHead e)).1,
    G₂.arcLabel e), φ.symm.hasArc_iff.mp e.2⟩
  left_inv e := Subtype.ext <| Prod.ext
    (congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply (G₁.arcTail e)))
    (Prod.ext (congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply (G₁.arcHead e))) rfl)
  right_inv e := Subtype.ext <| Prod.ext
    (congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply (G₂.arcTail e)))
    (Prod.ext (congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply (G₂.arcHead e))) rfl)

@[simp, grind =] theorem arcTail_arcEquiv (φ : G₁.Iso G₂) (e : G₁.arcSet) :
    G₂.arcTail (φ.arcEquiv e) = φ.vertexEquiv (G₁.arcTail e) := Subtype.ext rfl

@[simp, grind =] theorem arcHead_arcEquiv (φ : G₁.Iso G₂) (e : G₁.arcSet) :
    G₂.arcHead (φ.arcEquiv e) = φ.vertexEquiv (G₁.arcHead e) := Subtype.ext rfl

@[simp, grind =] theorem arcEnds_arcEquiv (φ : G₁.Iso G₂) (e : G₁.arcSet) :
    G₂.arcEnds (φ.arcEquiv e) = Prod.map φ.vertexEquiv φ.vertexEquiv (G₁.arcEnds e) :=
  Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

@[simp, grind =] theorem arcLabel_arcEquiv (φ : G₁.Iso G₂) (e : G₁.arcSet) :
    G₂.arcLabel (φ.arcEquiv e) = G₁.arcLabel e := rfl

@[simp] theorem arcEquiv_symm (φ : G₁.Iso G₂) : φ.symm.arcEquiv = φ.arcEquiv.symm := rfl

@[simp, grind =] theorem arcAction_arcEquiv {Act Weight : Type*}
    {H₁ : LabeledDigraph α (Act × Weight)} {H₂ : LabeledDigraph β (Act × Weight)}
    (ψ : H₁.Iso H₂) (e : H₁.arcSet) : H₂.arcAction (ψ.arcEquiv e) = H₁.arcAction e := rfl

@[simp, grind =] theorem arcWeight_arcEquiv {Act Weight : Type*}
    {H₁ : LabeledDigraph α (Act × Weight)} {H₂ : LabeledDigraph β (Act × Weight)}
    (ψ : H₁.Iso H₂) (e : H₁.arcSet) : H₂.arcWeight (ψ.arcEquiv e) = H₁.arcWeight e := rfl

/-- Isomorphic edge-labelled directed multigraphs have identical label sets. -/
theorem labelSet_eq (φ : G₁.Iso G₂) : G₁.labelSet = G₂.labelSet := by
  rw [labelSet_eq_range_arcLabel, labelSet_eq_range_arcLabel]; ext l
  exact ⟨fun ⟨e, he⟩ ↦ ⟨φ.arcEquiv e, he⟩, fun ⟨e, he⟩ ↦ ⟨φ.arcEquiv.symm e, he⟩⟩

/-- Isomorphic edge-labelled directed multigraphs have the same vertex cardinality `ncard`. -/
theorem ncard_vertexSet_eq (φ : G₁.Iso G₂) : G₁.vertexSet.ncard = G₂.vertexSet.ncard :=
  ncard_congr' φ.vertexEquiv

/-- Isomorphic edge-labelled directed multigraphs have the same arc cardinality `ncard`. -/
theorem ncard_arcSet_eq (φ : G₁.Iso G₂) : G₁.arcSet.ncard = G₂.arcSet.ncard :=
  ncard_congr' φ.arcEquiv

theorem adj_iff (φ : G₁.Iso G₂) {u v : G₁.vertexSet} :
    G₁.Adj u.1 v.1 ↔ G₂.Adj (φ.vertexEquiv u).1 (φ.vertexEquiv v).1 :=
  exists_congr fun _ ↦ φ.hasArc_iff

theorem symmAdj_iff (φ : G₁.Iso G₂) {u v : G₁.vertexSet} :
    G₁.SymmAdj u.1 v.1 ↔ G₂.SymmAdj (φ.vertexEquiv u).1 (φ.vertexEquiv v).1 :=
  or_congr φ.adj_iff φ.adj_iff

private lemma transGen_adj_map (φ : G₁.Iso G₂) {u v : α} (ht : TransGen G₁.Adj u v) :
    ∃ (hu : u ∈ G₁.vertexSet) (hv : v ∈ G₁.vertexSet),
      TransGen G₂.Adj (φ.vertexEquiv ⟨u, hu⟩).1 (φ.vertexEquiv ⟨v, hv⟩).1 := by
  induction ht with
  | single hadj => exact ⟨hadj.left_mem, hadj.right_mem, .single (φ.adj_iff.mp hadj)⟩
  | tail _ hadj ih =>
    rcases ih with ⟨hu, hm, htr⟩
    exact ⟨hu, hadj.right_mem,
      .tail htr (φ.adj_iff (u := ⟨_, hm⟩) (v := ⟨_, hadj.right_mem⟩) |>.mp hadj)⟩

private lemma reflTransGen_symmAdj_map (φ : G₁.Iso G₂) {u v : α} (hu : u ∈ G₁.vertexSet)
    (hrt : ReflTransGen G₁.SymmAdj u v) :
    ∃ hv : v ∈ G₁.vertexSet,
      ReflTransGen G₂.SymmAdj (φ.vertexEquiv ⟨u, hu⟩).1 (φ.vertexEquiv ⟨v, hv⟩).1 := by
  induction hrt with
  | refl => exact ⟨hu, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨hm, htr⟩
    exact ⟨hstep.right_mem,
      .tail htr (φ.symmAdj_iff (u := ⟨_, hm⟩) (v := ⟨_, hstep.right_mem⟩) |>.mp hstep)⟩

/-- Looplessness is invariant under isomorphism of edge-labelled directed multigraphs. -/
theorem isLoopless_iff (φ : G₁.Iso G₂) : G₁.IsLoopless ↔ G₂.IsLoopless :=
  ⟨fun h₁ v l ha ↦
    let hv := G₂.tail_mem_of_hasArc ha
    h₁ (φ.symm.vertexEquiv ⟨v, hv⟩).1 l
      (φ.symm.hasArc_iff (u := ⟨v, hv⟩) (v := ⟨v, hv⟩) |>.mp ha),
   fun h₂ u l ha ↦
    let hu := G₁.tail_mem_of_hasArc ha
    h₂ (φ.vertexEquiv ⟨u, hu⟩).1 l (φ.hasArc_iff (u := ⟨u, hu⟩) (v := ⟨u, hu⟩) |>.mp ha)⟩

/-- Acyclicity is invariant under isomorphism of edge-labelled directed multigraphs. -/
theorem isAcyclic_iff (φ : G₁.Iso G₂) : G₁.IsAcyclic ↔ G₂.IsAcyclic := by
  refine ⟨fun h₁ _ hc ↦ ?_, fun h₂ _ hc ↦ ?_⟩
  · rcases transGen_adj_map φ.symm hc with ⟨hv, _, hc'⟩
    exact h₁ (φ.symm.vertexEquiv ⟨_, hv⟩).1 hc'
  · rcases transGen_adj_map φ hc with ⟨hu, _, hc'⟩
    exact h₂ (φ.vertexEquiv ⟨_, hu⟩).1 hc'

/-- Finiteness is invariant under isomorphism of edge-labelled directed multigraphs. -/
theorem isFinite_iff (φ : G₁.Iso G₂) : G₁.IsFinite ↔ G₂.IsFinite := by
  simp only [isFinite_def, Set.Finite]
  exact ⟨fun ⟨hv, ha⟩ ↦ ⟨@Finite.of_equiv _ _ hv φ.vertexEquiv, @Finite.of_equiv _ _ ha φ.arcEquiv⟩,
    fun ⟨hv, ha⟩ ↦ ⟨@Finite.of_equiv _ _ hv φ.symm.vertexEquiv,
      @Finite.of_equiv _ _ ha φ.symm.arcEquiv⟩⟩

/-- Being a source vertex is preserved and reflected across an isomorphism. -/
theorem isSource_iff (φ : G₁.Iso G₂) (v : G₁.vertexSet) :
    G₁.IsSource v.1 ↔ G₂.IsSource (φ.vertexEquiv v).1 := by
  refine ⟨fun hs ↦ ⟨(φ.vertexEquiv v).2, fun x l ha ↦ ?_⟩, fun hs ↦ ⟨v.2, fun u l ha ↦ ?_⟩⟩
  · have hx := G₂.tail_mem_of_hasArc ha
    have ha₁ := φ.symm.hasArc_iff (u := ⟨x, hx⟩) (v := φ.vertexEquiv v) (l := l) |>.mp ha
    rw [vertexEquiv_symm, φ.vertexEquiv.symm_apply_apply] at ha₁
    exact hs.2 (φ.symm.vertexEquiv ⟨x, hx⟩).1 l ha₁
  · have hu := G₁.tail_mem_of_hasArc ha
    exact hs.2 (φ.vertexEquiv ⟨u, hu⟩).1 l (φ.hasArc_iff (u := ⟨u, hu⟩) (v := v) |>.mp ha)

/-- Topological `level` is invariant under isomorphism of edge-labelled directed multigraphs. -/
theorem level_eq (φ : G₁.Iso G₂) (v : G₁.vertexSet) :
    G₁.level v.1 = G₂.level (φ.vertexEquiv v).1 := by
  refine le_antisymm (iSup₂_le fun _ p ↦ ?_) (iSup₂_le fun _ q ↦ ?_)
  · rw [← φ.toHom.length_mapDirWalk p.start_mem v.2 p]
    exact (φ.toHom.mapDirWalk p.start_mem v.2 p).length_le_level
  · have hsymm : (φ.symm.toHom.toFun ⟨(φ.vertexEquiv v).1, (φ.vertexEquiv v).2⟩).1 = v.1 :=
      congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply v)
    let p₀ := (φ.symm.toHom.mapDirWalk q.start_mem (φ.vertexEquiv v).2 q).copy rfl hsymm
    have hlen : p₀.length = q.length := by
      simp only [p₀, DirWalk.length_copy, Hom.length_mapDirWalk]
    exact hlen ▸ p₀.length_le_level
end Invariants

private lemma isConnected_imp {α' β' L' : Type*}
    {G₁ : LabeledDigraph α' L'} {G₂ : LabeledDigraph β' L'} (φ : G₁.Iso G₂)
    (h₁ : G₁.IsConnected) : G₂.IsConnected := by
  rcases h₁ with ⟨⟨u₀, hu₀⟩, hconn⟩
  refine ⟨⟨(φ.vertexEquiv ⟨u₀, hu₀⟩).1, (φ.vertexEquiv ⟨u₀, hu₀⟩).2⟩, fun x hx y hy ↦ ?_⟩
  let u := φ.symm.vertexEquiv ⟨x, hx⟩
  let v := φ.symm.vertexEquiv ⟨y, hy⟩
  rcases reflTransGen_symmAdj_map φ u.2 (hconn u.2 v.2) with ⟨_, hrt⟩
  have hux : φ.vertexEquiv u = ⟨x, hx⟩ := φ.vertexEquiv.apply_symm_apply ⟨x, hx⟩
  have hvy : φ.vertexEquiv v = ⟨y, hy⟩ := φ.vertexEquiv.apply_symm_apply ⟨y, hy⟩
  simpa only [u, v, hux, hvy] using hrt

/-- Weak connectedness is invariant under isomorphism of edge-labelled directed multigraphs. -/
theorem isConnected_iff {α β L : Type*} {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (φ : G₁.Iso G₂) : G₁.IsConnected ↔ G₂.IsConnected :=
  ⟨isConnected_imp φ, isConnected_imp φ.symm⟩
end Iso
end Morphisms

/-! ### Concrete `Fin 3` separating benchmarks: tournament, cycle, parallel path, simple path -/

section Benchmarks
/-- Benchmark transitive tournament on `Fin 3` with arcs `(0, 1, false)`, `(1, 2, false)`, and
`(0, 2, true)`. -/
@[expose] def tournamentFin3 : LabeledDigraph (Fin 3) Bool :=
  singleArc 0 1 false ⊔ singleArc 1 2 false ⊔ singleArc 0 2 true

lemma tournamentFin3_def :
    tournamentFin3 = singleArc 0 1 false ⊔ singleArc 1 2 false ⊔ singleArc 0 2 true := rfl

/-- Benchmark directed three-cycle on `Fin 3` with arcs `(0, 1, false)`, `(1, 2, false)`, and
`(2, 0, false)`. -/
@[expose] def cycleFin3 : LabeledDigraph (Fin 3) Bool :=
  singleArc 0 1 false ⊔ singleArc 1 2 false ⊔ singleArc 2 0 false

lemma cycleFin3_def :
    cycleFin3 = singleArc 0 1 false ⊔ singleArc 1 2 false ⊔ singleArc 2 0 false := rfl

/-- Benchmark multigraph on `Fin 3` with two distinct `Bool`-labelled parallel arcs from `0` to `1`
and one arc from `1` to `2`. -/
@[expose] def parallelPathFin3 : LabeledDigraph (Fin 3) Bool :=
  singleArc 0 1 false ⊔ singleArc 0 1 true ⊔ singleArc 1 2 false

lemma parallelPathFin3_def :
    parallelPathFin3 = singleArc 0 1 false ⊔ singleArc 0 1 true ⊔ singleArc 1 2 false := rfl

/-- Benchmark simple directed path `0 → 1 → 2` on `Fin 3` carrying uniform label `false`. -/
@[expose] def simplePathFin3 : LabeledDigraph (Fin 3) Bool :=
  singleArc 0 1 false ⊔ singleArc 1 2 false

lemma simplePathFin3_def :
    simplePathFin3 = singleArc 0 1 false ⊔ singleArc 1 2 false := rfl

private lemma mem_tournamentFin3_vertexSet : ∀ x : Fin 3, x ∈ tournamentFin3.vertexSet
  | 0 => Or.inl (Or.inl (Or.inl rfl))
  | 1 => Or.inl (Or.inl (Or.inr rfl)) | 2 => Or.inr (Or.inr rfl)

private lemma mem_cycleFin3_vertexSet : ∀ x : Fin 3, x ∈ cycleFin3.vertexSet
  | 0 => Or.inl (Or.inl (Or.inl rfl))
  | 1 => Or.inl (Or.inl (Or.inr rfl)) | 2 => Or.inr (Or.inl rfl)

private lemma mem_parallelPathFin3_vertexSet : ∀ x : Fin 3, x ∈ parallelPathFin3.vertexSet
  | 0 => Or.inl (Or.inl (Or.inl rfl))
  | 1 => Or.inl (Or.inl (Or.inr rfl)) | 2 => Or.inr (Or.inr rfl)

private lemma mem_simplePathFin3_vertexSet : ∀ x : Fin 3, x ∈ simplePathFin3.vertexSet
  | 0 => Or.inl (Or.inl rfl) | 1 => Or.inl (Or.inr rfl) | 2 => Or.inr (Or.inr rfl)

private lemma isConnected_fin3_of_chain {G : LabeledDigraph (Fin 3) Bool} (h0 : 0 ∈ G.vertexSet)
    (h01 : G.SymmAdj 0 1) (h12 : G.SymmAdj 1 2) : G.IsConnected := by
  refine ⟨⟨0, h0⟩, fun u _ v _ ↦ ?_⟩
  have hfr : ∀ w : Fin 3, ReflTransGen G.SymmAdj 0 w
    | 0 => .refl | 1 => .single h01 | 2 => .tail (.single h01) h12
  have hto : ∀ w : Fin 3, ReflTransGen G.SymmAdj w 0
    | 0 => .refl | 1 => .single h01.symm | 2 => .tail (.single h12.symm) h01.symm
  exact (hto u).trans (hfr v)

private lemma ncard_vertexSet_eq_three {G : LabeledDigraph (Fin 3) Bool}
    (hv : G.vertexSet = univ) : G.vertexSet.ncard = 3 := by
  rw [hv, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma levels_fin3_of_chain {G : LabeledDigraph (Fin 3) Bool} (hv : G.vertexSet = univ)
    (hacyc : G.IsAcyclic) (hsrc0 : G.IsSource 0) (ha01 : G.HasArc 0 1 false)
    (ha12 : G.HasArc 1 2 false) : G.level 0 = 0 ∧ G.level 1 = 1 ∧ G.level 2 = 2 := by
  have hfin : G.vertexSet.Finite := toFinite _
  have hl0 : G.level 0 = 0 := (G.level_eq_zero_iff_isSource hsrc0.1).mpr hsrc0
  rcases hacyc.exists_dirWalk_length_eq_level hfin (hv ▸ mem_univ 1) with ⟨_, p₁, hp₁⟩
  rcases hacyc.exists_dirWalk_length_eq_level hfin (hv ▸ mem_univ 2) with ⟨_, p₂, hp₂⟩
  have hge1 : (1 : ℕ∞) ≤ G.level 1 := (DirWalk.single ha01).length_le_level
  have hle12 : G.level 1 + 1 ≤ G.level 2 := hacyc.add_one_le_level_of_hasArc hfin ha12
  rw [← hp₁] at hge1 hle12; rw [← hp₂] at hle12
  norm_cast at hge1 hle12
  have hlt2 := hacyc.length_lt_ncard hfin p₂
  rw [ncard_vertexSet_eq_three hv] at hlt2
  have h1 : p₁.length = 1 := by omega
  have h2 : p₂.length = 2 := by omega
  exact ⟨hl0, by simp [← hp₁, h1], by simp [← hp₂, h2]⟩

private lemma ncard_arcSet_three {u₁ v₁ u₂ v₂ u₃ v₃ : Fin 3} {b₁ b₂ b₃ : Bool}
    (h12 : (u₁, v₁, b₁) ≠ (u₂, v₂, b₂)) (h13 : (u₁, v₁, b₁) ≠ (u₃, v₃, b₃))
    (h23 : (u₂, v₂, b₂) ≠ (u₃, v₃, b₃)) :
    (singleArc u₁ v₁ b₁ ⊔ singleArc u₂ v₂ b₂ ⊔ singleArc u₃ v₃ b₃).arcSet.ncard = 3 := by
  have ha : (singleArc u₁ v₁ b₁ ⊔ singleArc u₂ v₂ b₂ ⊔ singleArc u₃ v₃ b₃).arcSet =
      {(u₁, v₁, b₁), (u₂, v₂, b₂), (u₃, v₃, b₃)} := by
    ext ⟨u, v, b⟩
    simp only [arcSet_sup, arcSet_singleArc, mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  have hnot1 : (u₁, v₁, b₁) ∉ ({(u₂, v₂, b₂), (u₃, v₃, b₃)} : Set (Fin 3 × Fin 3 × Bool)) := by
    simp [h12, h13]
  rw [ha, ncard_insert_of_notMem hnot1, ncard_insert_of_notMem (by simp [h23]), ncard_singleton]

private lemma ncard_arcSet_tournamentFin3 : tournamentFin3.arcSet.ncard = 3 :=
  ncard_arcSet_three (by decide) (by decide) (by decide)

private lemma ncard_arcSet_cycleFin3 : cycleFin3.arcSet.ncard = 3 :=
  ncard_arcSet_three (by decide) (by decide) (by decide)

private lemma ncard_arcSet_parallelPathFin3 : parallelPathFin3.arcSet.ncard = 3 :=
  ncard_arcSet_three (by decide) (by decide) (by decide)

/-- `tournamentFin3` is finite, connected, loopless, and directed acyclic. -/
theorem isAcyclic_and_isConnected_tournamentFin3 :
    tournamentFin3.IsFinite ∧ tournamentFin3.IsConnected ∧
      tournamentFin3.IsLoopless ∧ tournamentFin3.IsAcyclic := by
  have hacyc : tournamentFin3.IsAcyclic := by
    refine isAcyclic_of_strict_pot ⟨Fin.val, fun u v l ha ↦ ?_⟩
    simp only [tournamentFin3, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with ((⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩) | ⟨rfl, rfl, -⟩) <;> decide
  exact ⟨isFinite_of_finite tournamentFin3,
    isConnected_fin3_of_chain (mem_tournamentFin3_vertexSet 0)
      (Or.inl ⟨false, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩)
      (Or.inl ⟨false, Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)⟩),
    hacyc.isLoopless, hacyc⟩

/-- Vertex `0` is the unique source of `tournamentFin3`. -/
theorem isSource_tournamentFin3_iff (i : Fin 3) : tournamentFin3.IsSource i ↔ i = 0 := by
  refine ⟨fun hs ↦ ?_, fun hi ↦ ?_⟩
  · match i with
    | 0 => rfl
    | 1 => exact absurd (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)) (hs.not_hasArc 0 false)
    | 2 => exact absurd (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)) (hs.not_hasArc 1 false)
  · subst hi
    refine ⟨mem_tournamentFin3_vertexSet 0, fun _ _ ha ↦ ?_⟩
    simp only [tournamentFin3, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with ((⟨-, h, -⟩ | ⟨-, h, -⟩) | ⟨-, h, -⟩) <;> exact absurd h (by decide)

/-- Exact topological levels `(0, 1, 2)` on the transitive tournament `tournamentFin3`. -/
theorem level_tournamentFin3 :
    tournamentFin3.level 0 = 0 ∧ tournamentFin3.level 1 = 1 ∧ tournamentFin3.level 2 = 2 :=
  levels_fin3_of_chain (eq_univ_of_forall mem_tournamentFin3_vertexSet)
    isAcyclic_and_isConnected_tournamentFin3.2.2.2 ((isSource_tournamentFin3_iff 0).mpr rfl)
    (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))

/-- `cycleFin3` is finite, connected, and loopless, but not directed acyclic. -/
theorem isLoopless_and_not_isAcyclic_cycleFin3 :
    cycleFin3.IsFinite ∧ cycleFin3.IsConnected ∧ cycleFin3.IsLoopless ∧ ¬ cycleFin3.IsAcyclic := by
  refine ⟨isFinite_of_finite cycleFin3,
    isConnected_fin3_of_chain (mem_cycleFin3_vertexSet 0)
      (Or.inl ⟨false, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩)
      (Or.inl ⟨false, Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)⟩),
    fun u l ha ↦ ?_, fun hacyc ↦ ?_⟩
  · simp only [cycleFin3, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with ((⟨rfl, h, -⟩ | ⟨rfl, h, -⟩) | ⟨rfl, h, -⟩) <;> exact absurd h (by decide)
  · have h01 : cycleFin3.Adj 0 1 := ⟨false, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    have h12 : cycleFin3.Adj 1 2 := ⟨false, Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    have h20 : cycleFin3.Adj 2 0 := ⟨false, Or.inr ⟨rfl, rfl, rfl⟩⟩
    exact hacyc 0 (.head h01 (.head h12 (.single h20)))

/-- `cycleFin3` has no source vertices. -/
theorem not_isSource_cycleFin3 : ∀ i : Fin 3, ¬ cycleFin3.IsSource i
  | 0, hs => hs.not_hasArc 2 false (Or.inr ⟨rfl, rfl, rfl⟩)
  | 1, hs => hs.not_hasArc 0 false (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))
  | 2, hs => hs.not_hasArc 1 false (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))

/-- Every vertex of the directed three-cycle `cycleFin3` has unbounded topological level `⊤`. -/
theorem level_cycleFin3 (i : Fin 3) : cycleFin3.level i = ⊤ := by
  have ha01 : cycleFin3.HasArc 0 1 false := Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
  have ha12 : cycleFin3.HasArc 1 2 false := Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
  have ha20 : cycleFin3.HasArc 2 0 false := Or.inr ⟨rfl, rfl, rfl⟩
  have hwalk : ∀ (n : ℕ) (j : Fin 3), ∃ u, ∃ p : cycleFin3.DirWalk u j, p.length = n := by
    intro n; induction n with
    | zero => exact fun j ↦ ⟨j, .nil (mem_cycleFin3_vertexSet j), rfl⟩
    | succ n ih =>
      intro j; match j with
      | 0 => rcases ih 2 with ⟨u, p, hp⟩; exact ⟨u, p.append (.single ha20), by simp [hp]⟩
      | 1 => rcases ih 0 with ⟨u, p, hp⟩; exact ⟨u, p.append (.single ha01), by simp [hp]⟩
      | 2 => rcases ih 1 with ⟨u, p, hp⟩; exact ⟨u, p.append (.single ha12), by simp [hp]⟩
  refine top_unique (ENat.iSup_natCast ▸ iSup_le fun n ↦ ?_)
  rcases hwalk n i with ⟨_, p, rfl⟩
  exact p.length_le_level

/-- `cycleFin3` and `tournamentFin3` both have `3` vertices and `3` arcs, yet are not isomorphic. -/
theorem cycleFin3_not_iso_tournamentFin3 :
    cycleFin3.vertexSet.ncard = 3 ∧ tournamentFin3.vertexSet.ncard = 3 ∧
      cycleFin3.arcSet.ncard = 3 ∧ tournamentFin3.arcSet.ncard = 3 ∧
      ¬ Nonempty (cycleFin3.Iso tournamentFin3) :=
  ⟨ncard_vertexSet_eq_three (eq_univ_of_forall mem_cycleFin3_vertexSet),
    ncard_vertexSet_eq_three (eq_univ_of_forall mem_tournamentFin3_vertexSet),
    ncard_arcSet_cycleFin3, ncard_arcSet_tournamentFin3,
    fun ⟨φ⟩ ↦ isLoopless_and_not_isAcyclic_cycleFin3.2.2.2
      (φ.isAcyclic_iff.mpr isAcyclic_and_isConnected_tournamentFin3.2.2.2)⟩

/-- `parallelPathFin3` and `simplePathFin3` share `vertexSet = univ` on `Fin 3`, yet are not
isomorphic because their arc cardinalities are `3` and `2`. -/
theorem parallelPathFin3_not_iso_simplePathFin3 :
    parallelPathFin3.vertexSet = univ ∧ simplePathFin3.vertexSet = univ ∧
      parallelPathFin3.arcSet.ncard = 3 ∧ simplePathFin3.arcSet.ncard = 2 ∧
      ¬ Nonempty (parallelPathFin3.Iso simplePathFin3) := by
  have ha₂ : simplePathFin3.arcSet = {(0, 1, false), (1, 2, false)} := by
    ext ⟨u, v, b⟩; simp only [simplePathFin3, arcSet_sup, arcSet_singleArc, mem_union,
      mem_insert_iff, mem_singleton_iff]
  have hc₁ := ncard_arcSet_parallelPathFin3
  have hc₂ : simplePathFin3.arcSet.ncard = 2 := by
    rw [ha₂, ncard_insert_of_notMem (by decide), ncard_singleton]
  refine ⟨eq_univ_of_forall mem_parallelPathFin3_vertexSet,
    eq_univ_of_forall mem_simplePathFin3_vertexSet, hc₁, hc₂, fun ⟨φ⟩ ↦ ?_⟩
  have heq := φ.ncard_arcSet_eq; omega

/-- `parallelPathFin3` is finite, acyclic, and connected. -/
theorem isAcyclic_and_isConnected_parallelPathFin3 :
    parallelPathFin3.IsFinite ∧ parallelPathFin3.IsAcyclic ∧ parallelPathFin3.IsConnected := by
  refine ⟨isFinite_of_finite parallelPathFin3, ?_,
    isConnected_fin3_of_chain (mem_parallelPathFin3_vertexSet 0)
      (Or.inl ⟨false, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩)
      (Or.inl ⟨false, Or.inr ⟨rfl, rfl, rfl⟩⟩)⟩
  refine isAcyclic_of_strict_pot ⟨Fin.val, fun u v l ha ↦ ?_⟩
  simp only [parallelPathFin3, hasArc_sup, hasArc_singleArc] at ha
  rcases ha with ((⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩) | ⟨rfl, rfl, -⟩) <;> decide

/-- Exact topological levels `(0, 1, 2)` on the parallel-arc multigraph `parallelPathFin3`. -/
theorem level_parallelPathFin3 :
    parallelPathFin3.level 0 = 0 ∧ parallelPathFin3.level 1 = 1 ∧ parallelPathFin3.level 2 = 2 := by
  have hsrc0 : parallelPathFin3.IsSource 0 := by
    refine ⟨mem_parallelPathFin3_vertexSet 0, fun _ _ ha ↦ ?_⟩
    simp only [parallelPathFin3, hasArc_sup, hasArc_singleArc] at ha
    rcases ha with ((⟨-, h, -⟩ | ⟨-, h, -⟩) | ⟨-, h, -⟩) <;> exact absurd h (by decide)
  exact levels_fin3_of_chain (eq_univ_of_forall mem_parallelPathFin3_vertexSet)
    isAcyclic_and_isConnected_parallelPathFin3.2.1 hsrc0
    (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inr ⟨rfl, rfl, rfl⟩)

/-- `parallelPathFin3` and `tournamentFin3` share `vertexSet = univ`, `arcSet.ncard = 3`,
`labelSet = univ`, acyclicity, and topological levels `(0, 1, 2)`, yet are not isomorphic. -/
theorem parallelPathFin3_not_iso_tournamentFin3 :
    parallelPathFin3.vertexSet = univ ∧ tournamentFin3.vertexSet = univ ∧
      parallelPathFin3.arcSet.ncard = 3 ∧ tournamentFin3.arcSet.ncard = 3 ∧
      parallelPathFin3.labelSet = univ ∧ tournamentFin3.labelSet = univ ∧
      parallelPathFin3.IsAcyclic ∧ tournamentFin3.IsAcyclic ∧
      (∀ i : Fin 3, parallelPathFin3.level i = tournamentFin3.level i) ∧
      ¬ Nonempty (parallelPathFin3.Iso tournamentFin3) := by
  have hl₁ : parallelPathFin3.labelSet = univ := eq_univ_of_forall fun b ↦ match b with
    | false => ⟨0, 1, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | true => ⟨0, 1, Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  have hl₂ : tournamentFin3.labelSet = univ := eq_univ_of_forall fun b ↦ match b with
    | false => ⟨0, 1, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | true => ⟨0, 2, Or.inr ⟨rfl, rfl, rfl⟩⟩
  have hlev : ∀ i : Fin 3, parallelPathFin3.level i = tournamentFin3.level i
    | 0 => level_parallelPathFin3.1.trans level_tournamentFin3.1.symm
    | 1 => level_parallelPathFin3.2.1.trans level_tournamentFin3.2.1.symm
    | 2 => level_parallelPathFin3.2.2.trans level_tournamentFin3.2.2.symm
  refine ⟨eq_univ_of_forall mem_parallelPathFin3_vertexSet,
    eq_univ_of_forall mem_tournamentFin3_vertexSet, ncard_arcSet_parallelPathFin3,
    ncard_arcSet_tournamentFin3, hl₁, hl₂, isAcyclic_and_isConnected_parallelPathFin3.2.1,
    isAcyclic_and_isConnected_tournamentFin3.2.2.2, hlev, fun ⟨φ⟩ ↦ ?_⟩
  let v₀ : parallelPathFin3.vertexSet := ⟨0, mem_parallelPathFin3_vertexSet 0⟩
  let v₂ : parallelPathFin3.vertexSet := ⟨2, mem_parallelPathFin3_vertexSet 2⟩
  have hv₀ : (φ.vertexEquiv v₀).1 = 0 := by
    have h0 := (φ.level_eq v₀).symm.trans level_parallelPathFin3.1
    match h : (φ.vertexEquiv v₀).1 with
    | 0 => rfl
    | 1 => rw [h, level_tournamentFin3.2.1] at h0; exact absurd h0 one_ne_zero
    | 2 => rw [h, level_tournamentFin3.2.2] at h0; norm_cast at h0
  have hv₂ : (φ.vertexEquiv v₂).1 = 2 := by
    have h2 := (φ.level_eq v₂).symm.trans level_parallelPathFin3.2.2
    match h : (φ.vertexEquiv v₂).1 with
    | 0 => rw [h, level_tournamentFin3.1] at h2; norm_cast at h2
    | 1 => rw [h, level_tournamentFin3.2.1] at h2; norm_cast at h2
    | 2 => rfl
  have haT : tournamentFin3.HasArc (φ.vertexEquiv v₀).1 (φ.vertexEquiv v₂).1 true :=
    hv₀.symm ▸ hv₂.symm ▸ (Or.inr ⟨rfl, rfl, rfl⟩ : tournamentFin3.HasArc 0 2 true)
  have haP : parallelPathFin3.HasArc 0 2 true := φ.hasArc_iff.mpr haT
  simp only [parallelPathFin3, hasArc_sup, hasArc_singleArc] at haP
  rcases haP with ((⟨-, h, -⟩ | ⟨-, h, -⟩) | ⟨h, -, -⟩) <;> exact absurd h (by decide)
end Benchmarks
end LabeledDigraph
end PaperLib.Digraph
