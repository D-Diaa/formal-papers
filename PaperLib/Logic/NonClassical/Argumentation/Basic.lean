module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.QuasiKernel

/-!
# Abstract Argumentation Frameworks and Dung Semantics on Digraphs

This module develops the foundational set-theoretic and order-theoretic semantics of abstract
argumentation frameworks (Dung 1995; Bondarenko, Dung, Kowalski, and Toni 1997; Coste-Marquis,
Devred, and Marquis 2005) directly on directed graphs `Digraph V` over arbitrary (possibly
infinite) vertex types `V`, where vertices represent arguments and directed arcs `D.Adj x y`
represent attacks from `x` against `y`:

1. **Incident neighborhoods and self-attacking vertices**:
   the set-level incident neighborhood `PaperLib.Digraph.incidentImage`
   (`D.outImage S ∪ D.inImage S`), vertex-level incident neighborhood
   `PaperLib.Digraph.incidentNeighborSet`, and self-attack locus `PaperLib.Digraph.selfAttackSet`
   (`{x | D.Adj x x}`), with monotonicity, converse invariance, and looplessness
   characterizations.
2. **Acceptability, characteristic defense operator, and conflict-free sets**:
   the defense relation `PaperLib.Digraph.Accepts`, Dung's monotone characteristic operator
   `PaperLib.Digraph.acceptableOrderHom : Set V →o Set V`, and conflict-freeness
   `PaperLib.Digraph.IsConflictFree` defined as `Digraph.IsIndepSet` (with
   `PaperLib.Digraph.isConflictFree_iff_isIndepSet` and
   `PaperLib.Digraph.isConflictFree_iff_disjoint_outImage`), together with
   `PaperLib.Digraph.conflictFreeFamily` and exact `insert` / singleton-union characterizations via
   `selfAttackSet` and `incidentNeighborSet`.
3. **Naive extensions**:
   inclusion-maximal conflict-free sets `PaperLib.Digraph.IsNaive` defined as
   `Digraph.IsMaximalIndepSet` (with `PaperLib.Digraph.isNaive_iff_isMaximalIndepSet` and
   `PaperLib.Digraph.isNaive_def` identifying it with `Maximal (IsConflictFree D) S`) and
   `PaperLib.Digraph.naiveFamily`, their elementwise external-conflict characterization, and Zorn
   extension (`PaperLib.Digraph.IsConflictFree.exists_subset_isNaive`,
   `PaperLib.Digraph.naiveFamily_nonempty`) on arbitrary carrier types, yielding
   `⋃₀ naiveFamily D = (selfAttackSet D)ᶜ`.
4. **Self-defending sets, admissible sets, and preferred extensions**:
   self-defense `PaperLib.Digraph.IsSelfDefending` (`D.inImage S ⊆ D.outImage S`) and its closure
   under arbitrary unions, admissibility `PaperLib.Digraph.IsAdmissibleSet`, Dung's Fundamental
   Lemma (`PaperLib.Digraph.IsAdmissibleSet.insert_of_accepts`), preferred extensions
   `PaperLib.Digraph.IsPreferred` (`Maximal (IsAdmissibleSet D) S`), fixed-point identity
   `PaperLib.Digraph.IsPreferred.eq_acceptableOrderHom`, Zorn existence
   (`PaperLib.Digraph.IsAdmissibleSet.exists_subset_isPreferred`,
   `PaperLib.Digraph.preferredFamily_nonempty`), and exact criteria equating naive and preferred
   families (`PaperLib.Digraph.naiveFamily_eq_preferredFamily_iff_subset_selfDefending`,
   `PaperLib.Digraph.IsSymmetric.naiveFamily_eq_preferredFamily`, and the two-framework sandwich
   criterion `PaperLib.Digraph.naiveFamily_eq_preferredFamily_of_subset`).
5. **Isomorphism invariance and benchmark witnesses**:
   transport of all argumentation semantics along digraph isomorphisms `Digraph.Iso`, and concrete
   witnesses on `Fin 3` separating `IsNaive` from `IsSelfDefending` on the directed path
   `0 → 1 → 2` while demonstrating sharpness of symmetry for `naiveFamily = preferredFamily`.

## Main declarations

- `PaperLib.Digraph.incidentImage`, `PaperLib.Digraph.incidentNeighborSet`,
  `PaperLib.Digraph.selfAttackSet`
- `PaperLib.Digraph.Accepts`, `PaperLib.Digraph.acceptableOrderHom`,
  `PaperLib.Digraph.IsConflictFree`, `PaperLib.Digraph.isConflictFree_iff_isIndepSet`,
  `PaperLib.Digraph.isConflictFree_iff_disjoint_outImage`,
  `PaperLib.Digraph.conflictFreeFamily`, `PaperLib.Digraph.isConflictFree_insert_iff`
- `PaperLib.Digraph.IsNaive`, `PaperLib.Digraph.isNaive_iff_isMaximalIndepSet`,
  `PaperLib.Digraph.naiveFamily`, `PaperLib.Digraph.IsConflictFree.exists_subset_isNaive`,
  `PaperLib.Digraph.naiveFamily_nonempty`, `PaperLib.Digraph.sUnion_naiveFamily`
- `PaperLib.Digraph.IsSelfDefending`, `PaperLib.Digraph.selfDefendingFamily`,
  `PaperLib.Digraph.isSelfDefending_sUnion`, `PaperLib.Digraph.IsSymmetric.isSelfDefending`
- `PaperLib.Digraph.IsAdmissibleSet`, `PaperLib.Digraph.admissibleFamily`,
  `PaperLib.Digraph.IsAdmissibleSet.insert_of_accepts`, `PaperLib.Digraph.IsPreferred`,
  `PaperLib.Digraph.preferredFamily`, `PaperLib.Digraph.IsPreferred.eq_acceptableOrderHom`,
  `PaperLib.Digraph.IsAdmissibleSet.exists_subset_isPreferred`,
  `PaperLib.Digraph.preferredFamily_nonempty`
- `PaperLib.Digraph.IsNaive.isPreferred_of_isSelfDefending`,
  `PaperLib.Digraph.naiveFamily_eq_preferredFamily_iff_subset_selfDefending`,
  `PaperLib.Digraph.IsSymmetric.naiveFamily_eq_preferredFamily`,
  `PaperLib.Digraph.naiveFamily_eq_preferredFamily_of_subset`
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph

section IncidentAndSelfAttack
variable {V : Type*}

/-- The set-level incident neighborhood `D.outImage S ∪ D.inImage S` of a vertex subset `S` in a
digraph `D`, consisting of all vertices attacked by or attacking some vertex of `S`. -/
@[expose] def incidentImage (D : Digraph V) (S : Set V) : Set V := D.outImage S ∪ D.inImage S

/-- Definitional unfolding of `PaperLib.Digraph.incidentImage`. -/
lemma incidentImage_def (D : Digraph V) (S : Set V) :
    incidentImage D S = D.outImage S ∪ D.inImage S := rfl

/-- Membership characterization for `PaperLib.Digraph.incidentImage`. -/
@[grind =] theorem mem_incidentImage_iff {D : Digraph V} {S : Set V} {x : V} :
    x ∈ incidentImage D S ↔ ∃ y ∈ S, D.Adj y x ∨ D.Adj x y := by
  simp only [incidentImage_def, Set.mem_union, mem_outImage_iff, mem_inImage_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, .inl hyx⟩)
      (fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, .inr hxy⟩),
    fun ⟨y, hy, h⟩ ↦ h.elim (fun hyx ↦ .inl ⟨y, hy, hyx⟩) (fun hxy ↦ .inr ⟨y, hy, hxy⟩)⟩

/-- The incident neighborhood of the empty set is empty. -/
@[simp] theorem incidentImage_empty (D : Digraph V) : incidentImage D ∅ = ∅ := by
  simp [incidentImage_def]

/-- Every subset has empty incident neighborhood in the empty digraph `⊥`. -/
@[simp] theorem incidentImage_bot (S : Set V) : incidentImage (⊥ : Digraph V) S = ∅ := by
  ext; simp [mem_incidentImage_iff]

/-- `PaperLib.Digraph.incidentImage` distributes over binary unions. -/
@[simp] theorem incidentImage_union (D : Digraph V) (S T : Set V) :
    incidentImage D (S ∪ T) = incidentImage D S ∪ incidentImage D T := by
  ext x
  simp only [mem_incidentImage_iff, Set.mem_union]
  exact ⟨fun ⟨y, hy, h⟩ ↦ hy.elim (fun hS ↦ .inl ⟨y, hS, h⟩) (fun hT ↦ .inr ⟨y, hT, h⟩),
    fun h ↦ h.elim (fun ⟨y, hS, hadj⟩ ↦ ⟨y, .inl hS, hadj⟩)
      (fun ⟨y, hT, hadj⟩ ↦ ⟨y, .inr hT, hadj⟩)⟩

/-- `PaperLib.Digraph.incidentImage` is monotone with respect to subset inclusion. -/
@[gcongr, mono] theorem incidentImage_mono (D : Digraph V) : Monotone (incidentImage D) :=
  fun _ _ hST _ hx ↦ by
    rw [mem_incidentImage_iff] at hx ⊢
    rcases hx with ⟨y, hy, h⟩
    exact ⟨y, hST hy, h⟩

/-- The out-image of `S` is contained in its incident neighborhood. -/
theorem outImage_subset_incidentImage (D : Digraph V) (S : Set V) :
    D.outImage S ⊆ incidentImage D S := Set.subset_union_left

/-- The in-image of `S` is contained in its incident neighborhood. -/
theorem inImage_subset_incidentImage (D : Digraph V) (S : Set V) :
    D.inImage S ⊆ incidentImage D S := Set.subset_union_right

/-- Arc reversal preserves `PaperLib.Digraph.incidentImage`. -/
@[simp] theorem incidentImage_reverse (D : Digraph V) (S : Set V) :
    incidentImage D.reverse S = incidentImage D S := by
  rw [incidentImage_def, outImage_reverse, inImage_reverse, Set.union_comm, incidentImage_def]

/-- The incident neighborhood `incidentImage D {v}` of a vertex `v` in a digraph `D`, consisting
of all out-neighbors and in-neighbors of `v`. -/
@[expose] def incidentNeighborSet (D : Digraph V) (v : V) : Set V := incidentImage D {v}

/-- Definitional unfolding of `PaperLib.Digraph.incidentNeighborSet`. -/
lemma incidentNeighborSet_def (D : Digraph V) (v : V) :
    incidentNeighborSet D v = incidentImage D {v} := rfl

/-- The incident neighborhood of `{v}` equals `incidentNeighborSet D v`. -/
@[simp] theorem incidentImage_singleton (D : Digraph V) (v : V) :
    incidentImage D {v} = incidentNeighborSet D v := rfl

/-- Membership characterization for `PaperLib.Digraph.incidentNeighborSet`. -/
@[simp, grind =] theorem mem_incidentNeighborSet_iff {D : Digraph V} {v x : V} :
    x ∈ incidentNeighborSet D v ↔ D.Adj v x ∨ D.Adj x v := by
  rw [incidentNeighborSet_def, mem_incidentImage_iff]
  simp

/-- `incidentNeighborSet D v` is the union of `D.outNeighborSet v` and `D.inNeighborSet v`. -/
theorem incidentNeighborSet_eq_union (D : Digraph V) (v : V) :
    incidentNeighborSet D v = D.outNeighborSet v ∪ D.inNeighborSet v := by
  rw [incidentNeighborSet_def, incidentImage_def, outImage_singleton, inImage_singleton]

/-- Every member `v ∈ S` has its incident neighborhood contained in `incidentImage D S`. -/
theorem incidentNeighborSet_subset_incidentImage {D : Digraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    incidentNeighborSet D v ⊆ incidentImage D S :=
  incidentImage_mono D (Set.singleton_subset_iff.mpr hv)

/-- Membership in `PaperLib.Digraph.incidentNeighborSet` is symmetric in the two vertices. -/
theorem symm_mem_incidentNeighborSet_iff {D : Digraph V} {x y : V} :
    x ∈ incidentNeighborSet D y ↔ y ∈ incidentNeighborSet D x := by
  simp only [mem_incidentNeighborSet_iff, or_comm]

/-- Every vertex has empty incident neighborhood in the empty digraph `⊥`. -/
@[simp] theorem incidentNeighborSet_bot (v : V) : incidentNeighborSet (⊥ : Digraph V) v = ∅ := by
  ext; simp

/-- Arc reversal preserves `PaperLib.Digraph.incidentNeighborSet`. -/
@[simp] theorem incidentNeighborSet_reverse (D : Digraph V) (v : V) :
    incidentNeighborSet D.reverse v = incidentNeighborSet D v :=
  incidentImage_reverse D {v}

/-- The set `{x | D.Adj x x}` of self-attacking vertices (vertices with a self-loop) in a digraph
`D`. -/
@[expose] def selfAttackSet (D : Digraph V) : Set V := {x | D.Adj x x}

/-- Definitional unfolding of `PaperLib.Digraph.selfAttackSet`. -/
lemma selfAttackSet_def (D : Digraph V) : selfAttackSet D = {x | D.Adj x x} := rfl

/-- Membership characterization for `PaperLib.Digraph.selfAttackSet`. -/
@[simp, grind =] theorem mem_selfAttackSet_iff {D : Digraph V} {x : V} :
    x ∈ selfAttackSet D ↔ D.Adj x x := .rfl

/-- A digraph has empty self-attack set if and only if it is loopless. -/
@[simp] theorem selfAttackSet_eq_empty_iff {D : Digraph V} :
    selfAttackSet D = ∅ ↔ D.IsLoopless := by
  rw [Set.eq_empty_iff_forall_notMem, isLoopless_iff]
  rfl

/-- The empty digraph `⊥` has empty self-attack set. -/
@[simp] theorem selfAttackSet_bot : selfAttackSet (⊥ : Digraph V) = ∅ := rfl

/-- Every vertex of the complete digraph `⊤` is self-attacking. -/
@[simp] theorem selfAttackSet_top : selfAttackSet (⊤ : Digraph V) = Set.univ := rfl

/-- Arc reversal preserves `PaperLib.Digraph.selfAttackSet`. -/
@[simp] theorem selfAttackSet_reverse (D : Digraph V) :
    selfAttackSet D.reverse = selfAttackSet D := rfl

/-- Loopless truncation removes all self-attacking vertices. -/
@[simp] theorem selfAttackSet_loopless (D : Digraph V) : selfAttackSet D.loopless = ∅ :=
  selfAttackSet_eq_empty_iff.mpr (isLoopless_loopless D)

/-- `PaperLib.Digraph.selfAttackSet` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem selfAttackSet_mono : Monotone (selfAttackSet (V := V)) :=
  fun _ _ h _ hx ↦ h hx

end IncidentAndSelfAttack

section AcceptabilityAndConflictFree
variable {V : Type*}

/-- A vertex subset `S` accepts (or defends) a vertex `x` in `D` if every attacker `y` of `x` is
counterattacked by at least one vertex `z ∈ S`. -/
@[expose] def Accepts (D : Digraph V) (S : Set V) (x : V) : Prop :=
  ∀ ⦃y : V⦄, D.Adj y x → ∃ z ∈ S, D.Adj z y

/-- Definitional unfolding of `PaperLib.Digraph.Accepts`. -/
lemma accepts_def (D : Digraph V) (S : Set V) (x : V) :
    Accepts D S x = (∀ ⦃y : V⦄, D.Adj y x → ∃ z ∈ S, D.Adj z y) := rfl

/-- Elementwise defense characterization of `PaperLib.Digraph.Accepts`. -/
@[grind =] theorem accepts_iff {D : Digraph V} {S : Set V} {x : V} :
    Accepts D S x ↔ ∀ ⦃y : V⦄, D.Adj y x → ∃ z ∈ S, D.Adj z y := .rfl

/-- A subset `S` accepts `x` if and only if the in-neighborhood of `x` is contained in the
out-image of `S`. -/
theorem accepts_iff_inNeighborSet_subset_outImage {D : Digraph V} {S : Set V} {x : V} :
    Accepts D S x ↔ D.inNeighborSet x ⊆ D.outImage S := .rfl

/-- Acceptability is monotone in the defending set `S`. -/
theorem Accepts.mono {D : Digraph V} {S T : Set V} {x : V} (hST : S ⊆ T) (h : Accepts D S x) :
    Accepts D T x :=
  fun _ hyx ↦ let ⟨z, hz, hzy⟩ := h hyx; ⟨z, hST hz, hzy⟩

/-- Dung's characteristic defense operator on `D` as an order homomorphism `Set V →o Set V`,
sending each subset `S` to the set `{x | Accepts D S x}` of vertices acceptable with respect to
`S`. -/
@[expose] def acceptableOrderHom (D : Digraph V) : Set V →o Set V where
  toFun S := {x | Accepts D S x}
  monotone' _ _ hST _ hx := hx.mono hST

/-- Definitional unfolding of `PaperLib.Digraph.acceptableOrderHom`. -/
lemma acceptableOrderHom_def (D : Digraph V) (S : Set V) :
    acceptableOrderHom D S = {x | Accepts D S x} := rfl

/-- Membership characterization for `PaperLib.Digraph.acceptableOrderHom`. -/
@[simp, grind =] theorem mem_acceptableOrderHom_iff {D : Digraph V} {S : Set V} {x : V} :
    x ∈ acceptableOrderHom D S ↔ Accepts D S x := .rfl

/-- A vertex subset `S` is conflict-free in `D` (an independent set of the attack digraph) if no
directed arc of `D` joins two vertices of `S`. -/
@[expose] def IsConflictFree (D : Digraph V) (S : Set V) : Prop := D.IsIndepSet S

/-- Definitional unfolding of `PaperLib.Digraph.IsConflictFree`. -/
lemma isConflictFree_def (D : Digraph V) (S : Set V) :
    IsConflictFree D S = D.IsIndepSet S := rfl

/-- Equivalence between `PaperLib.Digraph.IsConflictFree` and `Digraph.IsIndepSet`. -/
@[simp, grind =] theorem isConflictFree_iff_isIndepSet {D : Digraph V} {S : Set V} :
    IsConflictFree D S ↔ D.IsIndepSet S := .rfl

/-- Pairwise non-attack characterization of `PaperLib.Digraph.IsConflictFree`. -/
@[grind =] theorem isConflictFree_iff_forall {D : Digraph V} {S : Set V} :
    IsConflictFree D S ↔ ∀ ⦃x : V⦄, x ∈ S → ∀ ⦃y : V⦄, y ∈ S → ¬ D.Adj x y :=
  isIndepSet_iff

/-- A subset `S` is conflict-free if and only if it is disjoint from its out-image `D.outImage S`.
-/
theorem isConflictFree_iff_disjoint_outImage {D : Digraph V} {S : Set V} :
    IsConflictFree D S ↔ Disjoint S (D.outImage S) := by
  rw [isConflictFree_iff_isIndepSet, isIndepSet_iff, Set.disjoint_left]
  exact ⟨fun h _ hy ⟨_, hx, hxy⟩ ↦ h hx hy hxy, fun h _ hx _ hy hxy ↦ h hy ⟨_, hx, hxy⟩⟩

/-- No two vertices of a conflict-free set attack one another. -/
theorem IsConflictFree.not_adj {D : Digraph V} {S : Set V} (h : IsConflictFree D S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : ¬ D.Adj x y :=
  isIndepSet_iff.mp h hx hy

/-- A subset `S` is conflict-free if and only if it is disjoint from its in-image. -/
theorem isConflictFree_iff_disjoint_inImage {D : Digraph V} {S : Set V} :
    IsConflictFree D S ↔ Disjoint S (D.inImage S) := by
  rw [isConflictFree_iff_forall, Set.disjoint_left]
  exact ⟨fun h x hx ⟨y, hy, hxy⟩ ↦ h hx hy hxy, fun h x hx y hy hxy ↦ h hx ⟨y, hy, hxy⟩⟩

/-- A subset `S` is conflict-free if and only if it is disjoint from its incident neighborhood. -/
theorem isConflictFree_iff_disjoint_incidentImage {D : Digraph V} {S : Set V} :
    IsConflictFree D S ↔ Disjoint S (incidentImage D S) := by
  rw [incidentImage_def, Set.disjoint_union_right, ← isConflictFree_iff_disjoint_outImage,
    ← isConflictFree_iff_disjoint_inImage, and_self]

/-- Conflict-freeness is downward closed under subset inclusion. -/
theorem IsConflictFree.mono {D : Digraph V} {S T : Set V} (hST : S ⊆ T)
    (hT : IsConflictFree D T) : IsConflictFree D S :=
  IsIndepSet.mono hST hT

/-- Conflict-freeness is antitone with respect to spanning subdigraph inclusion. -/
theorem IsConflictFree.anti_digraph {D₁ D₂ : Digraph V} {S : Set V} (hle : D₁ ≤ D₂)
    (h : IsConflictFree D₂ S) : IsConflictFree D₁ S :=
  IsIndepSet.anti_digraph hle h

/-- The empty set is conflict-free in every digraph. -/
theorem isConflictFree_empty (D : Digraph V) : IsConflictFree D ∅ :=
  isIndepSet_empty D

/-- Every subset is conflict-free in the empty digraph `⊥`. -/
theorem isConflictFree_bot (S : Set V) : IsConflictFree (⊥ : Digraph V) S :=
  isConflictFree_iff_forall.mpr fun _ _ _ _ h ↦ h

/-- Arc reversal preserves and reflects conflict-freeness. -/
theorem isConflictFree_reverse_iff {D : Digraph V} {S : Set V} :
    IsConflictFree D.reverse S ↔ IsConflictFree D S :=
  isIndepSet_reverse_iff

/-- A singleton `{x}` is conflict-free if and only if `x` is not self-attacking. -/
theorem isConflictFree_singleton_iff {D : Digraph V} {x : V} :
    IsConflictFree D {x} ↔ x ∉ selfAttackSet D :=
  isIndepSet_singleton_iff

/-- Every conflict-free set is disjoint from `selfAttackSet D`. -/
theorem IsConflictFree.disjoint_selfAttackSet {D : Digraph V} {S : Set V}
    (h : IsConflictFree D S) : Disjoint S (selfAttackSet D) :=
  Set.disjoint_left.mpr fun _ hx hself ↦ h.not_adj hx hx hself

/-- No vertex of a conflict-free set is self-attacking. -/
theorem IsConflictFree.notMem_selfAttackSet {D : Digraph V} {S : Set V}
    (h : IsConflictFree D S) {x : V} (hx : x ∈ S) : x ∉ selfAttackSet D :=
  Set.disjoint_left.mp h.disjoint_selfAttackSet hx

/-- Exact characterization of conflict-freeness after inserting a vertex `z`: `insert z S` is
conflict-free if and only if `S` is conflict-free, `z` is not self-attacking, and `S` is disjoint
from `incidentNeighborSet D z`. -/
theorem isConflictFree_insert_iff {D : Digraph V} {S : Set V} {z : V} :
    IsConflictFree D (insert z S) ↔
      IsConflictFree D S ∧ z ∉ selfAttackSet D ∧ Disjoint S (incidentNeighborSet D z) := by
  rw [isConflictFree_iff_isIndepSet, isIndepSet_insert_iff, isConflictFree_iff_isIndepSet,
    mem_selfAttackSet_iff, Set.disjoint_left]
  simp only [mem_incidentNeighborSet_iff, not_or]
  tauto

/-- Exact characterization of conflict-freeness for `S ∪ {z}` in terms of `selfAttackSet` and
`incidentNeighborSet`. -/
theorem isConflictFree_union_singleton_iff {D : Digraph V} {S : Set V} {z : V} :
    IsConflictFree D (S ∪ {z}) ↔
      IsConflictFree D S ∧ z ∉ selfAttackSet D ∧ Disjoint S (incidentNeighborSet D z) := by
  rw [Set.union_singleton, isConflictFree_insert_iff]

/-- The family `{S | IsConflictFree D S}` of all conflict-free vertex subsets of `D`. -/
@[expose] def conflictFreeFamily (D : Digraph V) : Set (Set V) := {S | IsConflictFree D S}

/-- Definitional unfolding of `PaperLib.Digraph.conflictFreeFamily`. -/
lemma conflictFreeFamily_def (D : Digraph V) :
    conflictFreeFamily D = {S | IsConflictFree D S} := rfl

/-- Membership characterization for `PaperLib.Digraph.conflictFreeFamily`. -/
@[simp, grind =] theorem mem_conflictFreeFamily_iff {D : Digraph V} {S : Set V} :
    S ∈ conflictFreeFamily D ↔ IsConflictFree D S := .rfl

/-- `PaperLib.Digraph.conflictFreeFamily` is antitone with respect to spanning subdigraph
inclusion. -/
theorem conflictFreeFamily_anti : Antitone (conflictFreeFamily (V := V)) :=
  fun _ _ hle _ hS ↦ hS.anti_digraph hle

/-- The union of all conflict-free subsets of `D` is the complement of `selfAttackSet D`. -/
theorem sUnion_conflictFreeFamily (D : Digraph V) :
    ⋃₀ conflictFreeFamily D = (selfAttackSet D)ᶜ := by
  ext x
  simp only [Set.mem_sUnion, mem_conflictFreeFamily_iff, Set.mem_compl_iff]
  exact ⟨fun ⟨S, hS, hx⟩ ↦ hS.notMem_selfAttackSet hx,
    fun hx ↦ ⟨{x}, isConflictFree_singleton_iff.mpr hx, Set.mem_singleton x⟩⟩

end AcceptabilityAndConflictFree

section NaiveExtensions
variable {V : Type*}

/-- A vertex subset `S` is a naive extension of `D` if it is a maximal independent
(conflict-free) set of `D`. -/
@[expose] def IsNaive (D : Digraph V) (S : Set V) : Prop := D.IsMaximalIndepSet S

/-- Definitional unfolding of `PaperLib.Digraph.IsNaive` as `Maximal (IsConflictFree D)`. -/
lemma isNaive_def (D : Digraph V) (S : Set V) :
    IsNaive D S = Maximal (IsConflictFree D) S := rfl

/-- Equivalence between `PaperLib.Digraph.IsNaive` and `Digraph.IsMaximalIndepSet`. -/
@[simp, grind =] theorem isNaive_iff_isMaximalIndepSet {D : Digraph V} {S : Set V} :
    IsNaive D S ↔ D.IsMaximalIndepSet S := .rfl

/-- Every naive extension is conflict-free. -/
theorem IsNaive.isConflictFree {D : Digraph V} {S : Set V} (h : IsNaive D S) :
    IsConflictFree D S :=
  IsMaximalIndepSet.isIndepSet h

/-- Single-element insertion characterization of naive extensions: `S` is naive if and only if `S`
is conflict-free and adjoining any vertex outside `S` breaks conflict-freeness. -/
theorem isNaive_iff {D : Digraph V} {S : Set V} :
    IsNaive D S ↔ IsConflictFree D S ∧ ∀ z ∉ S, ¬ IsConflictFree D (insert z S) :=
  isMaximalIndepSet_iff_insert

/-- External-conflict characterization of naive extensions: `S` is naive if and only if `S` is
conflict-free and every vertex `z ∉ S` either is self-attacking or has an incident neighbor in
`S`. -/
theorem isNaive_iff_forall_notMem_selfAttackSet_or_incident {D : Digraph V} {S : Set V} :
    IsNaive D S ↔
      IsConflictFree D S ∧
        ∀ z ∉ S, z ∈ selfAttackSet D ∨ (S ∩ incidentNeighborSet D z).Nonempty := by
  rw [isNaive_iff]
  refine and_congr_right fun hCF ↦ forall₂_congr fun z _ ↦ ?_
  rw [isConflictFree_insert_iff, ← Set.not_disjoint_iff_nonempty_inter]
  tauto

/-- Arc reversal preserves and reflects being a naive extension. -/
theorem isNaive_reverse_iff {D : Digraph V} {S : Set V} :
    IsNaive D.reverse S ↔ IsNaive D S := by
  simp only [isNaive_iff, isConflictFree_reverse_iff]

/-- The family `{S | IsNaive D S}` of all naive extensions of `D`. -/
@[expose] def naiveFamily (D : Digraph V) : Set (Set V) := {S | IsNaive D S}

/-- Definitional unfolding of `PaperLib.Digraph.naiveFamily`. -/
lemma naiveFamily_def (D : Digraph V) : naiveFamily D = {S | IsNaive D S} := rfl

/-- Membership characterization for `PaperLib.Digraph.naiveFamily`. -/
@[simp, grind =] theorem mem_naiveFamily_iff {D : Digraph V} {S : Set V} :
    S ∈ naiveFamily D ↔ IsNaive D S := .rfl

/-- Every naive extension belongs to `conflictFreeFamily D`. -/
theorem naiveFamily_subset_conflictFreeFamily (D : Digraph V) :
    naiveFamily D ⊆ conflictFreeFamily D :=
  fun _ h ↦ h.isConflictFree

/-- Every conflict-free subset of a digraph `D` on an arbitrary vertex type extends to a naive
extension of `D`. -/
theorem IsConflictFree.exists_subset_isNaive {D : Digraph V} {S : Set V}
    (hS : IsConflictFree D S) : ∃ N, S ⊆ N ∧ IsNaive D N :=
  IsIndepSet.exists_isMaximalIndepSet_superset hS

/-- Every digraph on an arbitrary vertex type has at least one naive extension. -/
theorem naiveFamily_nonempty (D : Digraph V) : (naiveFamily D).Nonempty := by
  obtain ⟨N, _, hN⟩ := (isConflictFree_empty D).exists_subset_isNaive
  exact ⟨N, hN⟩

/-- The union of all naive extensions of `D` equals the complement of `selfAttackSet D`. -/
theorem sUnion_naiveFamily (D : Digraph V) : ⋃₀ naiveFamily D = (selfAttackSet D)ᶜ := by
  ext x
  simp only [Set.mem_sUnion, mem_naiveFamily_iff, Set.mem_compl_iff]
  refine ⟨fun ⟨N, hN, hx⟩ ↦ hN.isConflictFree.notMem_selfAttackSet hx, fun hx ↦ ?_⟩
  obtain ⟨N, hsub, hN⟩ := (isConflictFree_singleton_iff.mpr hx).exists_subset_isNaive
  exact ⟨N, hN, hsub (Set.mem_singleton x)⟩

/-- In the empty digraph `⊥`, the unique naive extension is `Set.univ`. -/
@[simp] theorem naiveFamily_bot : naiveFamily (⊥ : Digraph V) = {Set.univ} := by
  ext S
  simp only [mem_naiveFamily_iff, isNaive_def, Set.mem_singleton_iff]
  exact maximal_iff_eq (isConflictFree_bot Set.univ) fun _ _ ↦ Set.subset_univ _

end NaiveExtensions

section SelfDefendingAdmissiblePreferred
variable {V : Type*}

/-- A vertex subset `S` is self-defending in `D` if every attacker of `S` is attacked by some
vertex of `S`, i.e., `D.inImage S ⊆ D.outImage S`. -/
@[expose] def IsSelfDefending (D : Digraph V) (S : Set V) : Prop := D.inImage S ⊆ D.outImage S

/-- Definitional unfolding of `PaperLib.Digraph.IsSelfDefending`. -/
lemma isSelfDefending_def (D : Digraph V) (S : Set V) :
    IsSelfDefending D S = (D.inImage S ⊆ D.outImage S) := rfl

/-- Elementwise characterization of `PaperLib.Digraph.IsSelfDefending`: `S` is self-defending if
and only if `S` accepts every vertex of `S`. -/
@[grind =] theorem isSelfDefending_iff {D : Digraph V} {S : Set V} :
    IsSelfDefending D S ↔ ∀ ⦃x : V⦄, x ∈ S → Accepts D S x :=
  ⟨fun h _ hx _ hyx ↦ h ⟨_, hx, hyx⟩, fun h _ ⟨_, hx, hyx⟩ ↦ h hx hyx⟩

/-- Order-theoretic characterization of `PaperLib.Digraph.IsSelfDefending` as a pre-fixed point of
Dung's characteristic operator `acceptableOrderHom D`. -/
theorem isSelfDefending_iff_le_acceptableOrderHom {D : Digraph V} {S : Set V} :
    IsSelfDefending D S ↔ S ≤ acceptableOrderHom D S :=
  isSelfDefending_iff

/-- The empty set is self-defending in every digraph. -/
@[simp] theorem isSelfDefending_empty (D : Digraph V) : IsSelfDefending D ∅ := by
  simp [isSelfDefending_def]

/-- Every subset is self-defending in the empty digraph `⊥`. -/
@[simp] theorem isSelfDefending_bot (S : Set V) : IsSelfDefending (⊥ : Digraph V) S :=
  isSelfDefending_iff.mpr fun _ _ _ h ↦ h.elim

/-- Binary unions of self-defending sets are self-defending. -/
theorem IsSelfDefending.union {D : Digraph V} {S T : Set V}
    (hS : IsSelfDefending D S) (hT : IsSelfDefending D T) : IsSelfDefending D (S ∪ T) := by
  rw [isSelfDefending_def, inImage_union, outImage_union]
  exact Set.union_subset_union hS hT

/-- Arbitrary set-system unions of self-defending sets are self-defending. -/
theorem isSelfDefending_sUnion {D : Digraph V} {ℱ : Set (Set V)}
    (hℱ : ∀ S ∈ ℱ, IsSelfDefending D S) : IsSelfDefending D (⋃₀ ℱ) := by
  rw [isSelfDefending_iff]
  rintro x ⟨S, hS, hxS⟩ y hyx
  obtain ⟨z, hzS, hzy⟩ := isSelfDefending_iff.mp (hℱ S hS) hxS hyx
  exact ⟨z, Set.mem_sUnion_of_mem hzS hS, hzy⟩

/-- Arbitrary indexed unions of self-defending sets are self-defending. -/
theorem isSelfDefending_iUnion {D : Digraph V} {ι : Sort*} {f : ι → Set V}
    (hf : ∀ i, IsSelfDefending D (f i)) : IsSelfDefending D (⋃ i, f i) := by
  rw [← Set.sUnion_range]
  exact isSelfDefending_sUnion (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Coste-Marquis, Devred, and Marquis (2005): in a symmetric digraph, every vertex subset is
self-defending. -/
theorem IsSymmetric.isSelfDefending {D : Digraph V} (hD : D.IsSymmetric) (S : Set V) :
    IsSelfDefending D S :=
  fun _ ⟨x, hx, hyx⟩ ↦ ⟨x, hx, hD hyx⟩

/-- The family `{S | IsSelfDefending D S}` of all self-defending vertex subsets of `D`. -/
@[expose] def selfDefendingFamily (D : Digraph V) : Set (Set V) := {S | IsSelfDefending D S}

/-- Definitional unfolding of `PaperLib.Digraph.selfDefendingFamily`. -/
lemma selfDefendingFamily_def (D : Digraph V) :
    selfDefendingFamily D = {S | IsSelfDefending D S} := rfl

/-- Membership characterization for `PaperLib.Digraph.selfDefendingFamily`. -/
@[simp, grind =] theorem mem_selfDefendingFamily_iff {D : Digraph V} {S : Set V} :
    S ∈ selfDefendingFamily D ↔ IsSelfDefending D S := .rfl

/-- A vertex subset `S` is admissible in `D` if it is both conflict-free and self-defending. -/
@[expose] def IsAdmissibleSet (D : Digraph V) (S : Set V) : Prop :=
  IsConflictFree D S ∧ IsSelfDefending D S

/-- Definitional unfolding of `PaperLib.Digraph.IsAdmissibleSet`. -/
lemma isAdmissibleSet_def (D : Digraph V) (S : Set V) :
    IsAdmissibleSet D S = (IsConflictFree D S ∧ IsSelfDefending D S) := rfl

/-- Conjunction characterization of `PaperLib.Digraph.IsAdmissibleSet`. -/
@[grind =] theorem isAdmissibleSet_iff {D : Digraph V} {S : Set V} :
    IsAdmissibleSet D S ↔ IsConflictFree D S ∧ IsSelfDefending D S := .rfl

/-- Every admissible set is conflict-free. -/
theorem IsAdmissibleSet.isConflictFree {D : Digraph V} {S : Set V} (h : IsAdmissibleSet D S) :
    IsConflictFree D S := h.1

/-- Every admissible set is self-defending. -/
theorem IsAdmissibleSet.isSelfDefending {D : Digraph V} {S : Set V} (h : IsAdmissibleSet D S) :
    IsSelfDefending D S := h.2

/-- Every element of an admissible set `S` is acceptable with respect to `S`. -/
theorem IsAdmissibleSet.accepts_of_mem {D : Digraph V} {S : Set V} (h : IsAdmissibleSet D S)
    {x : V} (hx : x ∈ S) : Accepts D S x :=
  isSelfDefending_iff.mp h.2 hx

/-- The empty set is admissible in every digraph. -/
@[simp] theorem isAdmissibleSet_empty (D : Digraph V) : IsAdmissibleSet D ∅ :=
  ⟨isConflictFree_empty D, isSelfDefending_empty D⟩

/-- Every subset is admissible in the empty digraph `⊥`. -/
@[simp] theorem isAdmissibleSet_bot (S : Set V) : IsAdmissibleSet (⊥ : Digraph V) S :=
  ⟨isConflictFree_bot S, isSelfDefending_bot S⟩

/-- In a symmetric digraph, admissibility coincides with conflict-freeness. -/
theorem IsSymmetric.isAdmissibleSet_iff_isConflictFree {D : Digraph V} (hD : D.IsSymmetric)
    {S : Set V} : IsAdmissibleSet D S ↔ IsConflictFree D S :=
  ⟨IsAdmissibleSet.isConflictFree, fun h ↦ ⟨h, IsSymmetric.isSelfDefending hD S⟩⟩

/-- The family `{S | IsAdmissibleSet D S}` of all admissible vertex subsets of `D`. -/
@[expose] def admissibleFamily (D : Digraph V) : Set (Set V) := {S | IsAdmissibleSet D S}

/-- Definitional unfolding of `PaperLib.Digraph.admissibleFamily`. -/
lemma admissibleFamily_def (D : Digraph V) :
    admissibleFamily D = {S | IsAdmissibleSet D S} := rfl

/-- Membership characterization for `PaperLib.Digraph.admissibleFamily`. -/
@[simp, grind =] theorem mem_admissibleFamily_iff {D : Digraph V} {S : Set V} :
    S ∈ admissibleFamily D ↔ IsAdmissibleSet D S := .rfl

/-- `admissibleFamily D` is the intersection of `conflictFreeFamily D` and
`selfDefendingFamily D`. -/
theorem admissibleFamily_eq_inter (D : Digraph V) :
    admissibleFamily D = conflictFreeFamily D ∩ selfDefendingFamily D := rfl

/-- Every admissible set belongs to `conflictFreeFamily D`. -/
theorem admissibleFamily_subset_conflictFreeFamily (D : Digraph V) :
    admissibleFamily D ⊆ conflictFreeFamily D :=
  fun _ h ↦ h.isConflictFree

/-- Every admissible set belongs to `selfDefendingFamily D`. -/
theorem admissibleFamily_subset_selfDefendingFamily (D : Digraph V) :
    admissibleFamily D ⊆ selfDefendingFamily D :=
  fun _ h ↦ h.isSelfDefending

/-- Dung's Fundamental Lemma (Dung 1995): if `S` is admissible in `D` and accepts `x`, then
`insert x S` is also admissible in `D`. -/
theorem IsAdmissibleSet.insert_of_accepts {D : Digraph V} {S : Set V} {x : V}
    (hS : IsAdmissibleSet D S) (hx : Accepts D S x) : IsAdmissibleSet D (insert x S) := by
  refine ⟨isConflictFree_insert_iff.mpr ⟨hS.1, ?_, ?_⟩, isSelfDefending_iff.mpr ?_⟩
  · intro hxx
    obtain ⟨z, hz, hzx⟩ := hx hxx
    obtain ⟨w, hw, hwz⟩ := hx hzx
    exact hS.1.not_adj hw hz hwz
  · refine Set.disjoint_left.mpr fun y hy hinc ↦ ?_
    rw [mem_incidentNeighborSet_iff] at hinc
    rcases hinc with hxy | hyx
    · obtain ⟨z, hz, hzx⟩ := hS.accepts_of_mem hy hxy
      obtain ⟨w, hw, hwz⟩ := hx hzx
      exact hS.1.not_adj hw hz hwz
    · obtain ⟨w, hw, hwy⟩ := hx hyx
      exact hS.1.not_adj hw hy hwy
  · intro u hu
    rcases Set.eq_or_mem_of_mem_insert hu with rfl | huS
    · exact hx.mono (Set.subset_insert u S)
    · exact (hS.accepts_of_mem huS).mono (Set.subset_insert x S)

/-- A vertex subset `S` is a preferred extension of `D` if it is inclusion-maximal among admissible
subsets of `D`. -/
@[expose] def IsPreferred (D : Digraph V) (S : Set V) : Prop := Maximal (IsAdmissibleSet D) S

/-- Definitional unfolding of `PaperLib.Digraph.IsPreferred`. -/
lemma isPreferred_def (D : Digraph V) (S : Set V) :
    IsPreferred D S = Maximal (IsAdmissibleSet D) S := rfl

/-- Maximality characterization of `PaperLib.Digraph.IsPreferred` in terms of set equality. -/
theorem isPreferred_iff {D : Digraph V} {S : Set V} :
    IsPreferred D S ↔
      IsAdmissibleSet D S ∧ ∀ ⦃T : Set V⦄, IsAdmissibleSet D T → S ⊆ T → S = T :=
  maximal_subset_iff

/-- Every preferred extension is admissible. -/
theorem IsPreferred.isAdmissibleSet {D : Digraph V} {S : Set V} (h : IsPreferred D S) :
    IsAdmissibleSet D S := h.prop

/-- Every preferred extension is conflict-free. -/
theorem IsPreferred.isConflictFree {D : Digraph V} {S : Set V} (h : IsPreferred D S) :
    IsConflictFree D S := h.isAdmissibleSet.isConflictFree

/-- Every preferred extension is self-defending. -/
theorem IsPreferred.isSelfDefending {D : Digraph V} {S : Set V} (h : IsPreferred D S) :
    IsSelfDefending D S := h.isAdmissibleSet.isSelfDefending

/-- Dung (1995): every preferred extension `S` is a fixed point of the characteristic defense
operator `acceptableOrderHom D`. -/
theorem IsPreferred.eq_acceptableOrderHom {D : Digraph V} {S : Set V} (h : IsPreferred D S) :
    S = acceptableOrderHom D S :=
  Set.Subset.antisymm (isSelfDefending_iff_le_acceptableOrderHom.mp h.isSelfDefending)
    fun _ hx ↦ h.mem_of_prop_insert (h.isAdmissibleSet.insert_of_accepts hx)

/-- The family `{S | IsPreferred D S}` of all preferred extensions of `D`. -/
@[expose] def preferredFamily (D : Digraph V) : Set (Set V) := {S | IsPreferred D S}

/-- Definitional unfolding of `PaperLib.Digraph.preferredFamily`. -/
lemma preferredFamily_def (D : Digraph V) : preferredFamily D = {S | IsPreferred D S} := rfl

/-- Membership characterization for `PaperLib.Digraph.preferredFamily`. -/
@[simp, grind =] theorem mem_preferredFamily_iff {D : Digraph V} {S : Set V} :
    S ∈ preferredFamily D ↔ IsPreferred D S := .rfl

/-- Every preferred extension belongs to `admissibleFamily D`. -/
theorem preferredFamily_subset_admissibleFamily (D : Digraph V) :
    preferredFamily D ⊆ admissibleFamily D :=
  fun _ h ↦ h.isAdmissibleSet

/-- Dung (1995): every admissible subset of a digraph `D` on an arbitrary vertex type extends to a
preferred extension of `D`. -/
theorem IsAdmissibleSet.exists_subset_isPreferred {D : Digraph V} {S : Set V}
    (hS : IsAdmissibleSet D S) : ∃ P, S ⊆ P ∧ IsPreferred D P := by
  refine zorn_subset_nonempty {T : Set V | IsAdmissibleSet D T}
    (fun c hc_sub hc_chain _ ↦ ?_) S hS
  refine ⟨⋃₀ c, ⟨isConflictFree_iff_forall.mpr ?_,
    isSelfDefending_sUnion fun T hT ↦ (hc_sub hT).isSelfDefending⟩,
    fun _ ↦ Set.subset_sUnion_of_mem⟩
  rintro x ⟨A, hA, hxA⟩ y ⟨B, hB, hyB⟩
  rcases hc_chain.total hA hB with hAB | hBA
  · exact (hc_sub hB).isConflictFree.not_adj (hAB hxA) hyB
  · exact (hc_sub hA).isConflictFree.not_adj hxA (hBA hyB)

/-- Dung (1995): every digraph on an arbitrary vertex type has at least one preferred extension. -/
theorem preferredFamily_nonempty (D : Digraph V) : (preferredFamily D).Nonempty := by
  obtain ⟨P, _, hP⟩ := (isAdmissibleSet_empty D).exists_subset_isPreferred
  exact ⟨P, hP⟩

/-- Credulous acceptance under admissible and preferred semantics coincides: the union of all
admissible sets equals the union of all preferred extensions. -/
theorem sUnion_admissibleFamily_eq_sUnion_preferredFamily (D : Digraph V) :
    ⋃₀ admissibleFamily D = ⋃₀ preferredFamily D := by
  apply Set.Subset.antisymm
  · rintro x ⟨S, hS, hxS⟩
    obtain ⟨P, hSP, hP⟩ := hS.exists_subset_isPreferred
    exact ⟨P, hP, hSP hxS⟩
  · exact Set.sUnion_mono (preferredFamily_subset_admissibleFamily D)

/-- In the empty digraph `⊥`, the unique preferred extension is `Set.univ`. -/
@[simp] theorem preferredFamily_bot : preferredFamily (⊥ : Digraph V) = {Set.univ} := by
  ext S
  simp only [mem_preferredFamily_iff, isPreferred_def, Set.mem_singleton_iff]
  exact maximal_iff_eq (isAdmissibleSet_bot Set.univ) fun _ _ ↦ Set.subset_univ _

/-- Every naive extension that is self-defending is a preferred extension. -/
theorem IsNaive.isPreferred_of_isSelfDefending {D : Digraph V} {S : Set V}
    (hN : IsNaive D S) (hSD : IsSelfDefending D S) : IsPreferred D S :=
  hN.and_right hSD

/-- Sandwich criterion equating the naive extensions of `D'` with the preferred extensions of `D`:
if `naiveFamily D' ⊆ admissibleFamily D` and `admissibleFamily D ⊆ conflictFreeFamily D'`, then
`naiveFamily D' = preferredFamily D`. -/
theorem naiveFamily_eq_preferredFamily_of_subset {D D' : Digraph V}
    (h₁ : naiveFamily D' ⊆ admissibleFamily D)
    (h₂ : admissibleFamily D ⊆ conflictFreeFamily D') :
    naiveFamily D' = preferredFamily D := by
  ext S
  simp only [mem_naiveFamily_iff, mem_preferredFamily_iff, isNaive_def, isPreferred_def]
  exact maximal_iff_maximal_of_imp_of_forall (fun _ hA ↦ h₂ hA) fun _ hCF ↦
    let ⟨N, hTN, hN⟩ := hCF.exists_subset_isNaive
    ⟨N, hTN, h₁ hN⟩

/-- The naive and preferred families of `D` coincide if and only if every naive extension of `D` is
admissible. -/
theorem naiveFamily_eq_preferredFamily_iff_subset_admissible (D : Digraph V) :
    naiveFamily D = preferredFamily D ↔ naiveFamily D ⊆ admissibleFamily D :=
  ⟨fun h ↦ h ▸ preferredFamily_subset_admissibleFamily D,
    fun h ↦ naiveFamily_eq_preferredFamily_of_subset h
      (admissibleFamily_subset_conflictFreeFamily D)⟩

/-- The naive and preferred families of `D` coincide if and only if every naive extension of `D` is
self-defending. -/
theorem naiveFamily_eq_preferredFamily_iff_subset_selfDefending (D : Digraph V) :
    naiveFamily D = preferredFamily D ↔ naiveFamily D ⊆ selfDefendingFamily D := by
  rw [naiveFamily_eq_preferredFamily_iff_subset_admissible D, admissibleFamily_eq_inter D,
    Set.subset_inter_iff]
  exact and_iff_right (naiveFamily_subset_conflictFreeFamily D)

/-- Coste-Marquis, Devred, and Marquis (2005): in a symmetric digraph, the family of naive
extensions equals the family of preferred extensions. -/
theorem IsSymmetric.naiveFamily_eq_preferredFamily {D : Digraph V} (hD : D.IsSymmetric) :
    naiveFamily D = preferredFamily D :=
  (naiveFamily_eq_preferredFamily_iff_subset_selfDefending D).mpr fun S _ ↦
    IsSymmetric.isSelfDefending hD S

end SelfDefendingAdmissiblePreferred

section IsoInvarianceAndWitnesses
variable {V W : Type*}

private lemma maximal_image_iff_of_equiv (e : V ≃ W) {P : Set V → Prop} {Q : Set W → Prop}
    (hPQ : ∀ T : Set V, Q (e '' T) ↔ P T) {S : Set V} :
    Maximal Q (e '' S) ↔ Maximal P S := by
  constructor
  · intro h
    refine ⟨(hPQ S).mp h.1, fun T hT hST ↦ ?_⟩
    exact (Set.image_subset_image_iff e.injective).mp
      (h.2 ((hPQ T).mpr hT) (Set.image_mono hST))
  · intro h
    refine ⟨(hPQ S).mpr h.1, fun U hU hSU ↦ ?_⟩
    have hpre : U = e '' (e.symm '' U) := by ext w; simp
    have hU' : P (e.symm '' U) := (hPQ (e.symm '' U)).mp (hpre ▸ hU)
    have hSU' : S ⊆ e.symm '' U := by
      intro x hx
      exact ⟨e x, hSU ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    rw [hpre]
    exact Set.image_mono (h.2 hU' hSU')

/-- Digraph isomorphisms intertwine `PaperLib.Digraph.incidentImage` with set image. -/
theorem Iso.incidentImage_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Set V) :
    incidentImage E (φ '' S) = φ '' incidentImage D S := by
  rw [incidentImage_def, φ.outImage_image, φ.inImage_image, ← Set.image_union, incidentImage_def]

/-- Digraph isomorphisms map incident neighborhoods to incident neighborhoods. -/
theorem Iso.incidentNeighborSet_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    incidentNeighborSet E (φ v) = φ '' incidentNeighborSet D v := by
  rw [incidentNeighborSet_def, ← Set.image_singleton, Iso.incidentImage_image φ,
    incidentNeighborSet_def]

/-- Digraph isomorphisms map `PaperLib.Digraph.selfAttackSet` onto
`PaperLib.Digraph.selfAttackSet`. -/
theorem Iso.selfAttackSet_eq_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    selfAttackSet E = φ '' selfAttackSet D := by
  ext w
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hvw⟩ ↦ hvw ▸ φ.map_rel_iff.mpr hv⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  exact ⟨v, φ.map_rel_iff.mp hw, rfl⟩

/-- Digraph isomorphisms preserve and reflect `PaperLib.Digraph.Accepts`. -/
theorem Iso.accepts_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} {x : V} : Accepts E (φ '' S) (φ x) ↔ Accepts D S x := by
  rw [accepts_iff_inNeighborSet_subset_outImage, accepts_iff_inNeighborSet_subset_outImage,
    φ.inNeighborSet_apply, φ.outImage_image, Set.image_subset_image_iff φ.injective]

/-- Digraph isomorphisms preserve and reflect conflict-freeness. -/
theorem Iso.isConflictFree_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    IsConflictFree E (φ '' S) ↔ IsConflictFree D S :=
  φ.isIndepSet_image_iff

/-- Digraph isomorphisms preserve and reflect self-defense. -/
theorem Iso.isSelfDefending_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    IsSelfDefending E (φ '' S) ↔ IsSelfDefending D S := by
  rw [isSelfDefending_def, isSelfDefending_def, φ.inImage_image, φ.outImage_image,
    Set.image_subset_image_iff φ.injective]

/-- Digraph isomorphisms preserve and reflect admissibility. -/
theorem Iso.isAdmissibleSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    IsAdmissibleSet E (φ '' S) ↔ IsAdmissibleSet D S := by
  rw [isAdmissibleSet_iff, isAdmissibleSet_iff, Iso.isConflictFree_image_iff φ,
    Iso.isSelfDefending_image_iff φ]

/-- Digraph isomorphisms preserve and reflect naive extensions. -/
theorem Iso.isNaive_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    IsNaive E (φ '' S) ↔ IsNaive D S :=
  maximal_image_iff_of_equiv φ.toEquiv fun _ ↦ Iso.isConflictFree_image_iff φ

/-- Digraph isomorphisms preserve and reflect preferred extensions. -/
theorem Iso.isPreferred_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    IsPreferred E (φ '' S) ↔ IsPreferred D S :=
  maximal_image_iff_of_equiv φ.toEquiv fun _ ↦ Iso.isAdmissibleSet_image_iff φ

/-- Concrete benchmark on `Fin 3` (`0 → 1 → 2`): `{1}` is a naive extension that is not
self-defending (hence neither admissible nor preferred), `{0, 2}` is both naive and preferred via
non-vacuous defense of `2` by `0` against `1`, and consequently
`naiveFamily D ≠ preferredFamily D`. -/
theorem exists_fin_three_isNaive_not_isSelfDefending_and_isPreferred :
    ∃ D : Digraph (Fin 3),
      D.IsLoopless ∧ IsNaive D {1} ∧ ¬ IsSelfDefending D {1} ∧
        IsPreferred D ({0, 2} : Set (Fin 3)) ∧ naiveFamily D ≠ preferredFamily D := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  have hloop : D.IsLoopless := by
    rw [isLoopless_iff]
    decide
  have hN1 : IsNaive D {1} := by
    rw [isNaive_iff]
    refine ⟨isConflictFree_singleton_iff.mpr (by rw [mem_selfAttackSet_iff]; decide),
      fun z hz hcf ↦ ?_⟩
    fin_cases z
    · exact hcf.not_adj (Set.mem_insert 0 {1}) (Set.mem_insert_of_mem 0 rfl) (.inl ⟨rfl, rfl⟩)
    · exact hz (Set.mem_singleton 1)
    · exact hcf.not_adj (Set.mem_insert_of_mem 2 rfl) (Set.mem_insert 2 {1}) (.inr ⟨rfl, rfl⟩)
  have hnotSD1 : ¬ IsSelfDefending D {1} := by
    rw [isSelfDefending_iff]
    intro h
    obtain ⟨z, hz, hz0⟩ := h (Set.mem_singleton 1) (.inl ⟨rfl, rfl⟩ : D.Adj 0 1)
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact absurd hz0 (by decide)
  have hN02 : IsNaive D ({0, 2} : Set (Fin 3)) := by
    rw [isNaive_iff]
    refine ⟨isConflictFree_iff_forall.mpr ?_, fun z hz hcf ↦ ?_⟩
    · rintro x (rfl | rfl) y (rfl | rfl) <;> decide
    · fin_cases z
      · exact hz (.inl rfl)
      · exact hcf.not_adj (Set.mem_insert_of_mem 1 (.inl rfl)) (Set.mem_insert 1 _)
          (.inl ⟨rfl, rfl⟩)
      · exact hz (.inr rfl)
  have hSD02 : IsSelfDefending D ({0, 2} : Set (Fin 3)) := by
    rw [isSelfDefending_iff]
    rintro x (rfl | rfl) y hyx
    · fin_cases y <;> exact absurd hyx (by decide)
    · fin_cases y
      · exact absurd hyx (by decide)
      · exact ⟨0, .inl rfl, .inl ⟨rfl, rfl⟩⟩
      · exact absurd hyx (by decide)
  have hP02 : IsPreferred D ({0, 2} : Set (Fin 3)) := hN02.isPreferred_of_isSelfDefending hSD02
  refine ⟨D, hloop, hN1, hnotSD1, hP02, fun heq ↦ ?_⟩
  have hmem : ({1} : Set (Fin 3)) ∈ preferredFamily D := heq ▸ hN1
  exact hnotSD1 hmem.isSelfDefending

/-- Sharpness of symmetry for `naiveFamily = preferredFamily`: on `Fin 3`, the non-symmetric
digraph with arcs `0 → 1`, `1 → 2`, and self-loop `1 → 1` satisfies
`naiveFamily D = preferredFamily D`. -/
theorem exists_fin_three_not_isSymmetric_and_naiveFamily_eq_preferredFamily :
    ∃ D : Digraph (Fin 3), ¬ D.IsSymmetric ∧ naiveFamily D = preferredFamily D := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 1)⟩
  refine ⟨D, ?_, ?_⟩
  · rw [isSymmetric_iff]
    intro hsymm
    exact absurd (hsymm (.inl ⟨rfl, rfl⟩ : D.Adj 0 1)) (by decide)
  · rw [naiveFamily_eq_preferredFamily_iff_subset_selfDefending D]
    intro S hN
    rw [mem_selfDefendingFamily_iff, isSelfDefending_iff]
    intro x hx y hyx
    have hx1 : x ≠ 1 := fun h1 ↦
      hN.isConflictFree.notMem_selfAttackSet (h1 ▸ hx) (.inr (.inr ⟨rfl, rfl⟩))
    fin_cases x
    · fin_cases y <;> exact absurd hyx (by decide)
    · exact (hx1 rfl).elim
    · fin_cases y
      · exact absurd hyx (by decide)
      · refine ⟨0, by_contra fun h0 ↦ ?_, .inl ⟨rfl, rfl⟩⟩
        have hins : IsConflictFree D (insert 0 S) := by
          rw [isConflictFree_insert_iff]
          refine ⟨hN.isConflictFree, by rw [mem_selfAttackSet_iff]; decide,
            Set.disjoint_left.mpr fun u hu hinc ↦ ?_⟩
          fin_cases u
          · exact h0 hu
          · exact hN.isConflictFree.notMem_selfAttackSet hu (.inr (.inr ⟨rfl, rfl⟩))
          · rw [mem_incidentNeighborSet_iff] at hinc
            exact absurd hinc (by decide)
        exact (isNaive_iff.mp hN).2 0 h0 hins
      · exact absurd hyx (by decide)

end IsoInvarianceAndWitnesses

end PaperLib.Digraph
