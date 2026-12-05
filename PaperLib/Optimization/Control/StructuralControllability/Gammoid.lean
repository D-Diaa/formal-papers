module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import TauCeti.Combinatorics.Digraph.Menger
public import TauCeti.Combinatorics.Network.Menger.SetToSet
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Basic.Finite.Sum

/-!
# Set-to-Set Vertex Separators, Disjoint Stems, Submodularity, and Gammoids on Digraphs

This module develops the domain-agnostic theory of set-to-set vertex cuts, vertex-disjoint
directed stems from a root/source set `L` to a target set `T`, Menger min–max duality,
uncrossing submodularity of minimum vertex-cut rank, strict gammoid matroid augmentation, and
coloop and unique-maximum characterizations on directed graphs (`Digraph V`):

1. **Set-to-set vertex cuts and minimum separator rank** (`PaperLib.Digraph.IsVertexCutBetween`,
   `PaperLib.Digraph.minVertexCutCard`):
   vertex subsets `X` meeting every directed walk from `L` to `T` (formulated via
   `TauCeti.ReachableAvoiding D.AdjHom`), endpoint cuts `L` and `T`, monotonicity in `X` and
   anti-monotonicity in `L`, `T`, and `D`, attainment of `minVertexCutCard`, and cardinality
   bounds `minVertexCutCard ≤ #L` and `minVertexCutCard ≤ #T`.
2. **Disjoint stems, Menger duality, auxiliary `(s, t)` reduction, and `maxStemTargetCard`**
   (`PaperLib.Digraph.HasDisjointStemsTo`, `PaperLib.Digraph.maxStemTargetCard`):
   families of pairwise vertex-disjoint `IsDirectedPathFromTo` stems from `L` to `T`, heredity,
   source monotonicity, singleton reachability `hasDisjointStemsTo_singleton_iff`, equivalence
   with `TauCeti.ArrowWalk` packings via `Digraph.arrowWalkEquiv`, set-to-set Menger duality
   `hasDisjointStemsTo_iff_minVertexCutCard_eq`, the auxiliary source-sink reduction bridge on
   `TauCeti.AuxTerminalHom D.AdjHom L S`, and `maxStemTargetCard_eq_minVertexCutCard`.
3. **Submodularity of `minVertexCutCard`, matroid augmentation, and gammoid matroids**
   (`PaperLib.Digraph.minVertexCutCard_union_add_inter_le`,
   `PaperLib.Digraph.HasDisjointStemsTo.exists_insert_of_card_lt`, `PaperLib.Digraph.gammoid`,
   `PaperLib.Digraph.strictGammoid`):
   exact uncrossing submodularity of `minVertexCutCard` (and `TauCeti.IsSubmodular`), gammoid
   matroid augmentation and basis extension for `HasDisjointStemsTo`, and canonical bundling as
   finite `Matroid V` instances `PaperLib.Digraph.gammoid` and `PaperLib.Digraph.strictGammoid`.
4. **Coloop and unique-maximum characterizations** (`PaperLib.Digraph.IsMaxStemTarget`):
   equivalence between membership in every maximum stem-target set `M ⊆ S` and rank drop upon
   erasing `v` from `S`, coloop insertion into any independent subset of `S`, unconditional
   invariance `maxStemTargetCard (insert v L) S = maxStemTargetCard L S` for coloops, the converse
   equivalence when no positive-length walk goes from `v` into `S`, and the influenceable
   unique-maximum theorem `IsMaxStemTarget.eq_of_unique_of_forall_reflTransGen`.
5. **Concrete `Fin 4` tree digraph gammoid configurations** (`PaperLib.Digraph.treeFinFour`):
   the 4-vertex rooted tree `0 → 1`, `1 → 2`, `1 → 3` reachable from `{0}`, illustrating
   bottleneck cuts, separation of coloops from non-coloops, non-trivial matroid augmentation, and
   unique maximum stem-target full coverage.

## Main definitions

- `PaperLib.Digraph.IsVertexCutBetween`, `PaperLib.Digraph.minVertexCutCard`
- `PaperLib.Digraph.HasDisjointStemsTo`, `PaperLib.Digraph.maxStemTargetCard`
- `PaperLib.Digraph.gammoid`, `PaperLib.Digraph.strictGammoid`
- `PaperLib.Digraph.IsMaxStemTarget`
- `PaperLib.Digraph.treeFinFour`

## Main results

- `PaperLib.Digraph.exists_isVertexCutBetween_card_eq`
- `PaperLib.Digraph.hasDisjointStemsTo_singleton_iff`,
  `PaperLib.Digraph.hasDisjointStemsTo_iff_exists_arrowWalk`,
  `PaperLib.Digraph.hasDisjointStemsTo_iff_minVertexCutCard_eq`
- `PaperLib.Digraph.exists_internallyDisjoint_auxTerminalHom_iff_le_minVertexCutCard`,
  `PaperLib.Digraph.sSup_internallyDisjoint_auxTerminalHom_eq_minVertexCutCard`
- `PaperLib.Digraph.maxStemTargetCard_eq_minVertexCutCard`
- `PaperLib.Digraph.minVertexCutCard_union_add_inter_le`,
  `PaperLib.Digraph.isSubmodular_minVertexCutCard`,
  `PaperLib.Digraph.HasDisjointStemsTo.exists_insert_of_card_lt`,
  `PaperLib.Digraph.HasDisjointStemsTo.exists_subset_superset_card_eq`
- `PaperLib.Digraph.forall_mem_of_isMaxStemTarget_iff_maxStemTargetCard_erase_lt`,
  `PaperLib.Digraph.forall_mem_of_isMaxStemTarget_iff_minVertexCutCard_erase_lt`,
  `PaperLib.Digraph.HasDisjointStemsTo.insert_of_forall_isMaxStemTarget`,
  `PaperLib.Digraph.maxStemTargetCard_insert_left_eq_of_forall_isMaxStemTarget`,
  `PaperLib.Digraph.forall_mem_of_isMaxStemTarget_iff_maxStemTargetCard_insert_eq`,
  `PaperLib.Digraph.IsMaxStemTarget.eq_of_unique_of_forall_reflTransGen`
- `PaperLib.Digraph.treeFinFour_reflTransGen_zero`,
  `PaperLib.Digraph.treeFinFour_exists_reflTransGen_singleton_zero`,
  `PaperLib.Digraph.treeFinFour_isMaxStemTarget_singleton_zero_iff`,
  `PaperLib.Digraph.treeFinFour_isMaxStemTarget_zero_two_one_two_three_iff`,
  `PaperLib.Digraph.treeFinFour_nontrivial_augmentation`,
  `PaperLib.Digraph.treeFinFour_isMaxStemTarget_zero_two_two_three_iff`

## References

- J. H. Mason, *On a Class of Matroids Arising From Paths in Graphs*, Proceedings of the London
  Mathematical Society, s3-25(1) (1972), 55–74, `doi:10.1112/plms/s3-25.1.55`.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011),
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
- K. Murota, *Matrices and Matroids for Systems Analysis*, Algorithms and Combinatorics 20,
  Springer, Berlin, Heidelberg (2009), `doi:10.1007/978-3-642-03994-2`.
-/

public section

open Finset TauCeti
open _root_.Digraph (arrowWalkEquiv_apply_coe vertices_arrowWalkEquiv_symm_apply
  nonempty_arrowWalk_iff_reflTransGen)

namespace PaperLib.Digraph

/-! ### Section 1: Vertex Cuts and Minimum Separator Rank -/

section VertexCut
variable {V : Type*}

/-- A finite vertex set `X` is a vertex cut (set-to-set separator) from `L` to `T` in `D` if no
vertex in `T` is reachable in `D` from any vertex in `L` by a directed walk avoiding `X` (including
endpoints, so vertices of `L` or `T` may belong to `X`). -/
@[expose] def IsVertexCutBetween (D : Digraph V) (L T X : Finset V) : Prop :=
  ∀ a ∈ L, ∀ b ∈ T, ¬ReachableAvoiding D.AdjHom (X : Set V) a b

lemma isVertexCutBetween_def (D : Digraph V) (L T X : Finset V) :
    IsVertexCutBetween D L T X =
      ∀ a ∈ L, ∀ b ∈ T, ¬ReachableAvoiding D.AdjHom (X : Set V) a b := rfl

@[grind =] theorem isVertexCutBetween_iff {D : Digraph V} {L T X : Finset V} :
    IsVertexCutBetween D L T X ↔
      ∀ a ∈ L, ∀ b ∈ T, ¬ReachableAvoiding D.AdjHom (X : Set V) a b := .rfl

/-- The source set `L` itself separates `L` from any target set `T`. -/
theorem isVertexCutBetween_left (D : Digraph V) (L T : Finset V) :
    IsVertexCutBetween D L T L := fun _ ha _ _ h ↦ h.source_notMem ha

/-- The target set `T` itself separates any source set `L` from `T`. -/
theorem isVertexCutBetween_right (D : Digraph V) (L T : Finset V) :
    IsVertexCutBetween D L T T := fun _ _ _ hb h ↦ h.target_notMem hb

/-- Every vertex set separates the empty source set `∅` from `T`. -/
theorem isVertexCutBetween_empty_left (D : Digraph V) (T X : Finset V) :
    IsVertexCutBetween D ∅ T X := fun _ ha ↦ (notMem_empty _ ha).elim

/-- Every vertex set separates `L` from the empty target set `∅`. -/
theorem isVertexCutBetween_empty_right (D : Digraph V) (L X : Finset V) :
    IsVertexCutBetween D L ∅ X := fun _ _ _ hb ↦ (notMem_empty _ hb).elim

/-- Enlarging the deleted vertex set `X` preserves `IsVertexCutBetween`. -/
theorem IsVertexCutBetween.mono {D : Digraph V} {L T X₁ X₂ : Finset V} (hX : X₁ ⊆ X₂)
    (h : IsVertexCutBetween D L T X₁) : IsVertexCutBetween D L T X₂ :=
  fun a ha b hb hr ↦ h a ha b hb (hr.mono (Finset.coe_subset.mpr hX))

/-- Shrinking the source set `L` preserves `IsVertexCutBetween`. -/
theorem IsVertexCutBetween.anti_left {D : Digraph V} {L₁ L₂ T X : Finset V} (hL : L₁ ⊆ L₂)
    (h : IsVertexCutBetween D L₂ T X) : IsVertexCutBetween D L₁ T X :=
  fun a ha b hb ↦ h a (hL ha) b hb

/-- Shrinking the target set `T` preserves `IsVertexCutBetween`. -/
theorem IsVertexCutBetween.anti_right {D : Digraph V} {L T₁ T₂ X : Finset V} (hT : T₁ ⊆ T₂)
    (h : IsVertexCutBetween D L T₂ X) : IsVertexCutBetween D L T₁ X :=
  fun a ha b hb ↦ h a ha b (hT hb)

/-- Passing to a spanning subdigraph preserves `IsVertexCutBetween`. -/
theorem IsVertexCutBetween.anti_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {L T X : Finset V} (h : IsVertexCutBetween D₂ L T X) : IsVertexCutBetween D₁ L T X := by
  intro a ha b hb hr
  apply h a ha b hb
  obtain ⟨p, hp⟩ := reachableAvoiding_def.mp hr
  let l := D₁.arrowWalkEquiv a b p
  have hl_eq : l.1 = p.vertices := arrowWalkEquiv_apply_coe p
  have hl₂ : l.1.IsChain D₂.Adj := l.2.1.imp fun _ _ hadj ↦ hle hadj
  refine reachableAvoiding_def.mpr ⟨(D₂.arrowWalkEquiv a b).symm ⟨l.1, hl₂, l.2.2.1, l.2.2.2⟩, ?_⟩
  rwa [vertices_arrowWalkEquiv_symm_apply, hl_eq]

/-- Every vertex common to `L` and `T` belongs to any vertex cut between `L` and `T`. -/
theorem IsVertexCutBetween.mem_of_mem_of_mem {D : Digraph V} {L T X : Finset V}
    (h : IsVertexCutBetween D L T X) {v : V} (hvL : v ∈ L) (hvT : v ∈ T) : v ∈ X := by
  by_contra hvX; exact h v hvL v hvT (ReachableAvoiding.refl hvX)

/-- The set of finite vertex cuts between `L` and `T` in `D` is always nonempty (`T` is a cut). -/
theorem nonempty_setOf_isVertexCutBetween (D : Digraph V) (L T : Finset V) :
    {X : Finset V | IsVertexCutBetween D L T X}.Nonempty :=
  ⟨T, isVertexCutBetween_right D L T⟩

/-- The minimum cardinality of a finite vertex cut separating `L` from `T` in `D`. -/
@[expose] noncomputable def minVertexCutCard (D : Digraph V) (L T : Finset V) : ℕ :=
  sInf (Finset.card '' {X : Finset V | IsVertexCutBetween D L T X})

lemma minVertexCutCard_def (D : Digraph V) (L T : Finset V) :
    minVertexCutCard D L T =
      sInf (Finset.card '' {X : Finset V | IsVertexCutBetween D L T X}) := rfl

/-- Attainment of `minVertexCutCard`: there exists a finite vertex cut `X` between `L` and `T` of
cardinality `minVertexCutCard D L T`. -/
theorem exists_isVertexCutBetween_card_eq (D : Digraph V) (L T : Finset V) :
    ∃ X : Finset V, IsVertexCutBetween D L T X ∧ #X = minVertexCutCard D L T :=
  let ⟨X, hX, hcard⟩ := Nat.sInf_mem ((nonempty_setOf_isVertexCutBetween D L T).image _)
  ⟨X, hX, hcard⟩

/-- Every vertex cut `X` between `L` and `T` has cardinality at least `minVertexCutCard D L T`. -/
theorem minVertexCutCard_le_of_isVertexCutBetween {D : Digraph V} {L T X : Finset V}
    (hX : IsVertexCutBetween D L T X) : minVertexCutCard D L T ≤ #X :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- `k ≤ minVertexCutCard D L T` holds iff every vertex cut between `L` and `T` has size `≥ k`. -/
theorem le_minVertexCutCard_iff {D : Digraph V} {L T : Finset V} {k : ℕ} :
    k ≤ minVertexCutCard D L T ↔ ∀ X : Finset V, IsVertexCutBetween D L T X → k ≤ #X := by
  refine ⟨fun hk X hX ↦ hk.trans (minVertexCutCard_le_of_isVertexCutBetween hX), fun h ↦ ?_⟩
  obtain ⟨X, hX, hcard⟩ := exists_isVertexCutBetween_card_eq D L T
  exact hcard ▸ h X hX

/-- The minimum vertex-cut cardinality between `L` and `T` is at most `#L`. -/
theorem minVertexCutCard_le_left (D : Digraph V) (L T : Finset V) :
    minVertexCutCard D L T ≤ #L :=
  minVertexCutCard_le_of_isVertexCutBetween (isVertexCutBetween_left D L T)

/-- The minimum vertex-cut cardinality between `L` and `T` is at most `#T`. -/
theorem minVertexCutCard_le_right (D : Digraph V) (L T : Finset V) :
    minVertexCutCard D L T ≤ #T :=
  minVertexCutCard_le_of_isVertexCutBetween (isVertexCutBetween_right D L T)

@[simp, grind =] theorem minVertexCutCard_empty_left (D : Digraph V) (T : Finset V) :
    minVertexCutCard D ∅ T = 0 :=
  Nat.eq_zero_of_le_zero ((minVertexCutCard_le_left D ∅ T).trans_eq card_empty)

@[simp, grind =] theorem minVertexCutCard_empty_right (D : Digraph V) (L : Finset V) :
    minVertexCutCard D L ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((minVertexCutCard_le_right D L ∅).trans_eq card_empty)

/-- `minVertexCutCard` is monotone in the source set `L`. -/
theorem minVertexCutCard_mono_left {D : Digraph V} {L₁ L₂ : Finset V} (hL : L₁ ⊆ L₂)
    (T : Finset V) : minVertexCutCard D L₁ T ≤ minVertexCutCard D L₂ T :=
  let ⟨_, hX, hcard⟩ := exists_isVertexCutBetween_card_eq D L₂ T
  hcard ▸ minVertexCutCard_le_of_isVertexCutBetween (hX.anti_left hL)

/-- `minVertexCutCard` is monotone in the target set `T`. -/
theorem minVertexCutCard_mono_right (D : Digraph V) (L : Finset V) {T₁ T₂ : Finset V}
    (hT : T₁ ⊆ T₂) : minVertexCutCard D L T₁ ≤ minVertexCutCard D L T₂ :=
  let ⟨_, hX, hcard⟩ := exists_isVertexCutBetween_card_eq D L T₂
  hcard ▸ minVertexCutCard_le_of_isVertexCutBetween (hX.anti_right hT)

/-- `minVertexCutCard` is monotone with respect to spanning subdigraph inclusion. -/
theorem minVertexCutCard_mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (L T : Finset V) :
    minVertexCutCard D₁ L T ≤ minVertexCutCard D₂ L T :=
  let ⟨_, hX, hcard⟩ := exists_isVertexCutBetween_card_eq D₂ L T
  hcard ▸ minVertexCutCard_le_of_isVertexCutBetween (hX.anti_digraph hle)

end VertexCut

/-! ### Section 2: Disjoint Stems, Set-to-Set Menger Duality, and `maxStemTargetCard` -/

section DisjointStems
variable {V : Type*}

/-- A target set `T` admits pairwise vertex-disjoint directed stems from `L` in `D` if there exists
a family `P : T → List V` of pairwise vertex-disjoint directed paths in `D` such that, for each
`t : T`, `P t` starts at some vertex `ℓ ∈ L` and ends at `t.1`. -/
@[expose] def HasDisjointStemsTo (D : Digraph V) (L T : Finset V) : Prop :=
  ∃ P : T → List V, (∀ t : T, ∃ ℓ ∈ L, D.IsDirectedPathFromTo (P t) ℓ t.1) ∧
    Pairwise fun t₁ t₂ ↦ List.Disjoint (P t₁) (P t₂)

lemma hasDisjointStemsTo_def (D : Digraph V) (L T : Finset V) :
    HasDisjointStemsTo D L T =
      (∃ P : T → List V, (∀ t : T, ∃ ℓ ∈ L, D.IsDirectedPathFromTo (P t) ℓ t.1) ∧
        Pairwise fun t₁ t₂ ↦ List.Disjoint (P t₁) (P t₂)) := rfl

@[grind =] theorem hasDisjointStemsTo_iff {D : Digraph V} {L T : Finset V} :
    HasDisjointStemsTo D L T ↔
      ∃ P : T → List V, (∀ t : T, ∃ ℓ ∈ L, D.IsDirectedPathFromTo (P t) ℓ t.1) ∧
        Pairwise fun t₁ t₂ ↦ List.Disjoint (P t₁) (P t₂) := .rfl

/-- The empty target set `∅` is trivially reachable by pairwise disjoint stems from `L`. -/
theorem hasDisjointStemsTo_empty (D : Digraph V) (L : Finset V) :
    HasDisjointStemsTo D L ∅ :=
  ⟨fun t ↦ (notMem_empty _ t.2).elim, fun t ↦ (notMem_empty _ t.2).elim,
    fun t ↦ (notMem_empty _ t.2).elim⟩

/-- Subset-heredity: restricting the target set from `T₂` to `T₁ ⊆ T₂` preserves
`HasDisjointStemsTo`. -/
theorem HasDisjointStemsTo.subset {D : Digraph V} {L T₁ T₂ : Finset V} (hT : T₁ ⊆ T₂)
    (h : HasDisjointStemsTo D L T₂) : HasDisjointStemsTo D L T₁ := by
  obtain ⟨P, hP, hdisj⟩ := h
  exact ⟨fun t ↦ P ⟨t.1, hT t.2⟩, fun t ↦ hP ⟨t.1, hT t.2⟩,
    fun _ _ hne ↦ hdisj fun hEq ↦ hne (Subtype.ext (Subtype.mk.inj hEq))⟩

/-- Enlarging the source set `L` preserves `HasDisjointStemsTo`. -/
theorem HasDisjointStemsTo.mono_left {D : Digraph V} {L₁ L₂ T : Finset V} (hL : L₁ ⊆ L₂)
    (h : HasDisjointStemsTo D L₁ T) : HasDisjointStemsTo D L₂ T :=
  let ⟨P, hP, hdisj⟩ := h
  ⟨P, fun t ↦ let ⟨ℓ, hℓ, hp⟩ := hP t; ⟨ℓ, hL hℓ, hp⟩, hdisj⟩

/-- Enlarging the digraph `D` preserves `HasDisjointStemsTo`. -/
theorem HasDisjointStemsTo.mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {L T : Finset V} (h : HasDisjointStemsTo D₁ L T) : HasDisjointStemsTo D₂ L T :=
  let ⟨P, hP, hdisj⟩ := h
  ⟨P, fun t ↦ let ⟨ℓ, hℓ, hp⟩ := hP t; ⟨ℓ, hℓ, hp.mono hle⟩, hdisj⟩

/-- If `T` admits disjoint stems from `L`, then `#T ≤ #L` because the starting vertices of the
stems inject `T` into `L`. -/
theorem card_le_of_hasDisjointStemsTo {D : Digraph V} {L T : Finset V}
    (h : HasDisjointStemsTo D L T) : #T ≤ #L := by
  obtain ⟨P, hP, hdisj⟩ := h
  choose f hfL hfP using hP
  have hinj : Function.Injective (fun t : T ↦ (⟨f t, hfL t⟩ : L)) := fun t₁ t₂ hEq ↦ by
    by_contra hne
    exact hdisj hne (List.mem_of_head? (hfP t₁).head?_eq)
      (Subtype.mk.inj hEq ▸ List.mem_of_head? (hfP t₂).head?_eq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

/-- Any subset `T ⊆ L` admits trivial singleton stems `[t]` from `L`. -/
theorem hasDisjointStemsTo_subset_left {D : Digraph V} {L T : Finset V} (hTL : T ⊆ L) :
    HasDisjointStemsTo D L T :=
  ⟨fun t ↦ [t.1], fun t ↦ ⟨t.1, hTL t.2, D.isDirectedPath_singleton t.1, rfl, rfl⟩,
    fun _ _ hne ↦ List.disjoint_singleton.mpr (by simpa using (Subtype.coe_ne_coe.mpr hne).symm)⟩

/-- The vertex list `p.vertices` of a simple `TauCeti.ArrowWalk` in `D.AdjHom` satisfies
`Digraph.IsDirectedPathFromTo`. -/
theorem isDirectedPathFromTo_vertices {D : Digraph V} {s t : V}
    {p : ArrowWalk D.AdjHom s t} (hp : p.IsPath) :
    D.IsDirectedPathFromTo p.vertices s t := by
  have hprop := (D.arrowWalkEquiv s t p).2
  rw [arrowWalkEquiv_apply_coe] at hprop
  exact ⟨⟨fun h ↦ by simp [h] at hprop, (ArrowWalk.isPath_def p).mp hp, hprop.1⟩,
    hprop.2.1, hprop.2.2⟩

/-- Bridge from `TauCeti.ArrowWalk.IsPath` to `Digraph.IsDirectedPathFromTo` via
`Digraph.arrowWalkEquiv`. -/
theorem isDirectedPathFromTo_arrowWalkEquiv {D : Digraph V} {s t : V}
    {p : ArrowWalk D.AdjHom s t} (hp : p.IsPath) :
    D.IsDirectedPathFromTo (D.arrowWalkEquiv s t p : List V) s t := by
  rw [arrowWalkEquiv_apply_coe]; exact isDirectedPathFromTo_vertices hp

/-- Exact equivalence between `Digraph.IsDirectedPathFromTo P s t` and a simple `TauCeti.ArrowWalk`
whose `arrowWalkEquiv` vertex list equals `P`. -/
theorem isDirectedPathFromTo_iff_exists_arrowWalk {D : Digraph V} {P : List V} {s t : V} :
    D.IsDirectedPathFromTo P s t ↔
      ∃ p : ArrowWalk D.AdjHom s t, p.IsPath ∧ (D.arrowWalkEquiv s t p : List V) = P := by
  refine ⟨fun hP ↦ ?_, fun ⟨p, hp, hEq⟩ ↦ hEq ▸ isDirectedPathFromTo_arrowWalkEquiv hp⟩
  let p : ArrowWalk D.AdjHom s t :=
    (D.arrowWalkEquiv s t).symm ⟨P, hP.1.isChain, hP.head?_eq, hP.getLast?_eq⟩
  have hveq : p.vertices = P := vertices_arrowWalkEquiv_symm_apply _
  exact ⟨p, (ArrowWalk.isPath_def p).mpr (hveq ▸ hP.1.nodup),
    (arrowWalkEquiv_apply_coe p).trans hveq⟩

/-- Existence of a directed path from `u` to `v` in `D` is equivalent to
`Relation.ReflTransGen D.Adj u v`. -/
theorem exists_isDirectedPathFromTo_iff_reflTransGen {D : Digraph V} {u v : V} :
    (∃ P : List V, D.IsDirectedPathFromTo P u v) ↔ Relation.ReflTransGen D.Adj u v := by
  rw [← nonempty_arrowWalk_iff_reflTransGen]
  refine ⟨fun ⟨_, hP⟩ ↦ ⟨(isDirectedPathFromTo_iff_exists_arrowWalk.mp hP).choose⟩, fun ⟨p⟩ ↦ ?_⟩
  obtain ⟨p', hp', -⟩ := p.exists_isPath_vertices_subset
  exact ⟨p'.vertices, isDirectedPathFromTo_vertices hp'⟩

/-- Singleton characterization: `HasDisjointStemsTo D L {v}` holds if and only if `v` is reachable
along `D.Adj` from some vertex `ℓ ∈ L`. -/
@[grind =] theorem hasDisjointStemsTo_singleton_iff {D : Digraph V} {L : Finset V} {v : V} :
    HasDisjointStemsTo D L {v} ↔ ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ v := by
  refine ⟨fun ⟨P, hP, _⟩ ↦ ?_, fun ⟨ℓ, hℓ, hreach⟩ ↦ ?_⟩
  · obtain ⟨ℓ, hℓ, hp⟩ := hP ⟨v, mem_singleton_self v⟩
    exact ⟨ℓ, hℓ, exists_isDirectedPathFromTo_iff_reflTransGen.mp ⟨P _, hp⟩⟩
  · obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_iff_reflTransGen.mpr hreach
    refine ⟨fun _ ↦ P, fun t ↦ ⟨ℓ, hℓ, by rw [mem_singleton.mp t.2]; exact hP⟩, fun t₁ t₂ hne ↦ ?_⟩
    exact absurd (Subtype.ext ((mem_singleton.mp t₁.2).trans (mem_singleton.mp t₂.2).symm)) hne

/-- Bridge between `PaperLib.Digraph.HasDisjointStemsTo` and families of pairwise vertex-disjoint
`TauCeti.ArrowWalk` paths in `D.AdjHom`. -/
theorem hasDisjointStemsTo_iff_exists_arrowWalk {D : Digraph V} {L T : Finset V} :
    HasDisjointStemsTo D L T ↔
      ∃ (a : T → V) (P : ∀ t : T, ArrowWalk D.AdjHom (a t) t.1),
        (∀ t : T, a t ∈ L) ∧ (∀ t : T, (P t).IsPath) ∧
        Pairwise fun t₁ t₂ ↦ (P t₁).vertices.Disjoint (P t₂).vertices := by
  constructor
  · rintro ⟨P, hP, hdisj⟩
    choose a haL hpath using hP
    choose Q hQpath hQeq using fun t ↦ isDirectedPathFromTo_iff_exists_arrowWalk.mp (hpath t)
    refine ⟨a, Q, haL, hQpath, fun t₁ t₂ hne ↦ ?_⟩
    change List.Disjoint (Q t₁).vertices (Q t₂).vertices
    rw [(arrowWalkEquiv_apply_coe _).symm.trans (hQeq t₁),
      (arrowWalkEquiv_apply_coe _).symm.trans (hQeq t₂)]
    exact hdisj hne
  · rintro ⟨a, P, haL, hP, hdisj⟩
    exact ⟨fun t ↦ (P t).vertices, fun t ↦ ⟨a t, haL t, isDirectedPathFromTo_vertices (hP t)⟩,
      fun _ _ hne ↦ hdisj hne⟩

/-- Weak duality for disjoint stems: if `HasDisjointStemsTo D L T`, then every vertex cut between
`L` and `T` has size at least `#T`, so `minVertexCutCard D L T = #T`. -/
theorem HasDisjointStemsTo.minVertexCutCard_eq {D : Digraph V} {L T : Finset V}
    (h : HasDisjointStemsTo D L T) : minVertexCutCard D L T = #T := by
  refine le_antisymm (minVertexCutCard_le_right D L T) (le_minVertexCutCard_iff.mpr fun X hX ↦ ?_)
  obtain ⟨a, P, haL, -, hdisj⟩ := hasDisjointStemsTo_iff_exists_arrowWalk.mp h
  simpa only [Fintype.card_coe] using TauCeti.card_le_card_of_forall_not_reachableAvoiding
    (Q := D.AdjHom) (A := L) (B := T) haL (fun t : T ↦ t.2) hdisj hX

/-- **Set-to-set Menger duality for disjoint stems**: on a finite digraph, `T` admits pairwise
vertex-disjoint stems from `L` if and only if the minimum vertex-cut cardinality between `L` and
`T` equals `#T`. -/
theorem hasDisjointStemsTo_iff_minVertexCutCard_eq [Finite V] {D : Digraph V} {L T : Finset V} :
    HasDisjointStemsTo D L T ↔ minVertexCutCard D L T = #T := by
  refine ⟨HasDisjointStemsTo.minVertexCutCard_eq, fun hcut ↦ ?_⟩
  obtain ⟨k, a, b, P, X, ha, hb, hP, -, hdisj, hX, hXk⟩ :=
    TauCeti.exists_paths_setSeparator_card_eq (Q := D.AdjHom) L T
  have hTle : #T ≤ k := hcut ▸ hXk ▸ minVertexCutCard_le_of_isVertexCutBetween hX
  let β : Fin k → T := fun i ↦ ⟨b i, hb i⟩
  have hβinj : Function.Injective β := fun i j hEq ↦ by
    by_contra hne
    exact List.disjoint_iff_ne.mp (hdisj hne) (b i)
      (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ (P i)) (b j)
      (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ (P j)) (Subtype.mk.inj hEq)
  have hk_le : k ≤ #T := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective β hβinj
  have hβbij : Function.Bijective β :=
    (Fintype.bijective_iff_injective_and_card β).mpr ⟨hβinj, by simp [le_antisymm hk_le hTle]⟩
  let e : Fin k ≃ T := Equiv.ofBijective β hβbij
  refine ⟨fun t ↦ (P (e.symm t)).vertices, fun t ↦ ?_,
    fun _ _ hne ↦ hdisj (e.symm.injective.ne hne)⟩
  have hbt : b (e.symm t) = t.1 := congrArg Subtype.val (e.apply_symm_apply t)
  exact ⟨a (e.symm t), ha (e.symm t), hbt ▸ isDirectedPathFromTo_vertices (hP (e.symm t))⟩

/-- **Auxiliary `(s, t)` source-sink reduction bridge (threshold form)**: in the auxiliary arrow
family `TauCeti.AuxTerminalHom D.AdjHom L S` on `V ⊕ Bool` with fresh source `Sum.inr false` and
fresh sink `Sum.inr true`, there exist `k` pairwise internally vertex-disjoint directed paths from
`Sum.inr false` to `Sum.inr true` if and only if `k ≤ minVertexCutCard D L S`. -/
theorem exists_internallyDisjoint_auxTerminalHom_iff_le_minVertexCutCard [Finite V]
    {D : Digraph V} {L S : Finset V} {k : ℕ} :
    (∃ P : Fin k → ArrowWalk (AuxTerminalHom D.AdjHom L S) (Sum.inr false) (Sum.inr true),
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ↔
      k ≤ minVertexCutCard D L S := by
  classical
  constructor
  · rintro ⟨P, -, hdisj⟩
    refine le_minVertexCutCard_iff.mpr fun X hX ↦ ?_
    let X' : Finset (V ⊕ Bool) := X.map Function.Embedding.inl
    have hsep : ¬ReachableAvoiding (AuxTerminalHom D.AdjHom L S)
        (X' : Set (V ⊕ Bool)) (Sum.inr false) (Sum.inr true) := by
      rw [reachableAvoiding_auxTerminalHom_iff (by simp [X']) (by simp [X'])]
      rintro ⟨a, ha, b, hb, hr⟩
      exact hX a ha b hb (by simpa [X', Set.preimage_image_eq _ Sum.inl_injective] using hr)
    simpa [X'] using TauCeti.card_le_card_of_not_reachableAvoiding hdisj
      (hs := by simp [X']) (ht := by simp [X']) hsep
  · intro hk
    rw [← TauCeti.forall_reachableAvoiding_iff_exists_paths
      (Q := AuxTerminalHom D.AdjHom L S) (s := Sum.inr false) (t := Sum.inr true) k]
    intro X' hσ hτ hcard
    have hright : X'.toRight = ∅ := by ext (_ | _) <;> simp [hσ, hτ]
    have hleft_card : #X'.toLeft = #X' := by
      have hsum := card_toLeft_add_card_toRight (u := X')
      rwa [hright, card_empty, add_zero] at hsum
    have hlt : #X'.toLeft < minVertexCutCard D L S := (hleft_card.trans_lt hcard).trans_le hk
    have hnot_cut : ¬IsVertexCutBetween D L S X'.toLeft :=
      fun hcut ↦ hlt.not_ge (minVertexCutCard_le_of_isVertexCutBetween hcut)
    rw [isVertexCutBetween_iff] at hnot_cut
    push Not at hnot_cut
    obtain ⟨a, ha, b, hb, hr⟩ := hnot_cut
    have hpre : Sum.inl ⁻¹' (X' : Set (V ⊕ Bool)) = (X'.toLeft : Set V) := by ext v; simp
    exact (reachableAvoiding_auxTerminalHom_iff (by simpa using hσ) (by simpa using hτ)).mpr
      ⟨a, ha, b, hb, hpre ▸ hr⟩

/-- **Auxiliary `(s, t)` source-sink reduction bridge (supremum form)**: the maximum cardinality of
a family of pairwise internally vertex-disjoint directed paths from `Sum.inr false` to
`Sum.inr true` in `AuxTerminalHom D.AdjHom L S` equals `minVertexCutCard D L S`. -/
theorem sSup_internallyDisjoint_auxTerminalHom_eq_minVertexCutCard [Finite V]
    (D : Digraph V) (L S : Finset V) :
    sSup {k : ℕ | ∃ P : Fin k →
          ArrowWalk (AuxTerminalHom D.AdjHom L S) (Sum.inr false) (Sum.inr true),
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)} =
      minVertexCutCard D L S := by
  have hset : {k : ℕ | ∃ P : Fin k →
          ArrowWalk (AuxTerminalHom D.AdjHom L S) (Sum.inr false) (Sum.inr true),
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)} =
      Set.Iic (minVertexCutCard D L S) :=
    Set.ext fun _ ↦ exists_internallyDisjoint_auxTerminalHom_iff_le_minVertexCutCard
  rw [hset, csSup_Iic]

/-- The set of stem-reachable subsets `T ⊆ S` is nonempty (`∅` belongs to it). -/
theorem nonempty_setOf_subset_hasDisjointStemsTo (D : Digraph V) (L S : Finset V) :
    {T : Finset V | T ⊆ S ∧ HasDisjointStemsTo D L T}.Nonempty :=
  ⟨∅, empty_subset S, hasDisjointStemsTo_empty D L⟩

/-- The cardinalities of subsets `T ⊆ S` with `HasDisjointStemsTo D L T` are bounded above. -/
theorem bddAbove_image_card_hasDisjointStemsTo (D : Digraph V) (L S : Finset V) :
    BddAbove (Finset.card '' {T : Finset V | T ⊆ S ∧ HasDisjointStemsTo D L T}) :=
  ⟨#S, by rintro _ ⟨T, ⟨hTS, -⟩, rfl⟩; exact card_le_card hTS⟩

/-- The maximum cardinality of a subset `T ⊆ S` admitting pairwise vertex-disjoint directed stems
from `L` in `D`. -/
@[expose] noncomputable def maxStemTargetCard (D : Digraph V) (L S : Finset V) : ℕ :=
  sSup (Finset.card '' {T : Finset V | T ⊆ S ∧ HasDisjointStemsTo D L T})

lemma maxStemTargetCard_def (D : Digraph V) (L S : Finset V) :
    maxStemTargetCard D L S =
      sSup (Finset.card '' {T : Finset V | T ⊆ S ∧ HasDisjointStemsTo D L T}) := rfl

/-- Attainment of `maxStemTargetCard`: some `T ⊆ S` satisfies `HasDisjointStemsTo D L T` and
`#T = maxStemTargetCard D L S`. -/
theorem exists_subset_hasDisjointStemsTo_card_eq (D : Digraph V) (L S : Finset V) :
    ∃ T : Finset V, T ⊆ S ∧ HasDisjointStemsTo D L T ∧ #T = maxStemTargetCard D L S :=
  let ⟨T, ⟨hTS, hT⟩, hcard⟩ := Nat.sSup_mem
    ((nonempty_setOf_subset_hasDisjointStemsTo D L S).image _)
    (bddAbove_image_card_hasDisjointStemsTo D L S)
  ⟨T, hTS, hT, hcard⟩

/-- Every `T ⊆ S` with `HasDisjointStemsTo D L T` has `#T ≤ maxStemTargetCard D L S`. -/
theorem card_le_maxStemTargetCard_of_hasDisjointStemsTo {D : Digraph V} {L S T : Finset V}
    (hTS : T ⊆ S) (hT : HasDisjointStemsTo D L T) : #T ≤ maxStemTargetCard D L S :=
  le_csSup (bddAbove_image_card_hasDisjointStemsTo D L S) ⟨T, ⟨hTS, hT⟩, rfl⟩

/-- `maxStemTargetCard D L S ≤ k` iff `#T ≤ k` for every `T ⊆ S` with `HasDisjointStemsTo D L T`. -/
theorem maxStemTargetCard_le_iff {D : Digraph V} {L S : Finset V} {k : ℕ} :
    maxStemTargetCard D L S ≤ k ↔
      ∀ T : Finset V, T ⊆ S → HasDisjointStemsTo D L T → #T ≤ k := by
  refine ⟨fun hk T hTS hT ↦ (card_le_maxStemTargetCard_of_hasDisjointStemsTo hTS hT).trans hk,
    fun h ↦ ?_⟩
  obtain ⟨T, hTS, hT, hcard⟩ := exists_subset_hasDisjointStemsTo_card_eq D L S
  exact hcard ▸ h T hTS hT

/-- `maxStemTargetCard D L S` never exceeds `#L`. -/
theorem maxStemTargetCard_le_left (D : Digraph V) (L S : Finset V) :
    maxStemTargetCard D L S ≤ #L :=
  let ⟨_, _, hT, hcard⟩ := exists_subset_hasDisjointStemsTo_card_eq D L S
  hcard ▸ card_le_of_hasDisjointStemsTo hT

/-- `maxStemTargetCard D L S` never exceeds `#S`. -/
theorem maxStemTargetCard_le_right (D : Digraph V) (L S : Finset V) :
    maxStemTargetCard D L S ≤ #S :=
  let ⟨_, hTS, _, hcard⟩ := exists_subset_hasDisjointStemsTo_card_eq D L S
  hcard ▸ card_le_card hTS

@[simp, grind =] theorem maxStemTargetCard_empty_left (D : Digraph V) (S : Finset V) :
    maxStemTargetCard D ∅ S = 0 :=
  Nat.eq_zero_of_le_zero ((maxStemTargetCard_le_left D ∅ S).trans_eq card_empty)

@[simp, grind =] theorem maxStemTargetCard_empty_right (D : Digraph V) (L : Finset V) :
    maxStemTargetCard D L ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((maxStemTargetCard_le_right D L ∅).trans_eq card_empty)

/-- `maxStemTargetCard` is monotone in the source set `L`. -/
theorem maxStemTargetCard_mono_left {D : Digraph V} {L₁ L₂ : Finset V} (hL : L₁ ⊆ L₂)
    (S : Finset V) : maxStemTargetCard D L₁ S ≤ maxStemTargetCard D L₂ S :=
  let ⟨_, hTS, hT, hcard⟩ := exists_subset_hasDisjointStemsTo_card_eq D L₁ S
  hcard ▸ card_le_maxStemTargetCard_of_hasDisjointStemsTo hTS (hT.mono_left hL)

/-- `maxStemTargetCard` is monotone in the ambient target set `S`. -/
theorem maxStemTargetCard_mono_right (D : Digraph V) (L : Finset V) {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) : maxStemTargetCard D L S₁ ≤ maxStemTargetCard D L S₂ :=
  let ⟨_, hTS₁, hT, hcard⟩ := exists_subset_hasDisjointStemsTo_card_eq D L S₁
  hcard ▸ card_le_maxStemTargetCard_of_hasDisjointStemsTo (hTS₁.trans hS) hT

/-- `maxStemTargetCard` is monotone with respect to spanning subdigraph inclusion. -/
theorem maxStemTargetCard_mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (L S : Finset V) :
    maxStemTargetCard D₁ L S ≤ maxStemTargetCard D₂ L S :=
  let ⟨_, hTS, hT, hcard⟩ := exists_subset_hasDisjointStemsTo_card_eq D₁ L S
  hcard ▸ card_le_maxStemTargetCard_of_hasDisjointStemsTo hTS (hT.mono_digraph hle)

/-- `HasDisjointStemsTo D L T` holds if and only if `maxStemTargetCard D L T = #T`. -/
theorem hasDisjointStemsTo_iff_maxStemTargetCard_eq {D : Digraph V} {L T : Finset V} :
    HasDisjointStemsTo D L T ↔ maxStemTargetCard D L T = #T := by
  refine ⟨fun hT ↦ le_antisymm (maxStemTargetCard_le_right D L T)
    (card_le_maxStemTargetCard_of_hasDisjointStemsTo Subset.rfl hT), fun hcard ↦ ?_⟩
  obtain ⟨T', hT'T, hT', hcard'⟩ := exists_subset_hasDisjointStemsTo_card_eq D L T
  exact eq_of_subset_of_card_le hT'T (by omega) ▸ hT'

/-- **Min–max stem-target / vertex-cut duality**: on a finite digraph, the maximum size of a subset
`T ⊆ S` admitting pairwise vertex-disjoint stems from `L` equals the minimum size of a vertex cut
between `L` and `S`. -/
theorem maxStemTargetCard_eq_minVertexCutCard [Finite V] (D : Digraph V) (L S : Finset V) :
    maxStemTargetCard D L S = minVertexCutCard D L S := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hTS, hT, hcard⟩ := exists_subset_hasDisjointStemsTo_card_eq D L S
    exact hcard ▸ hT.minVertexCutCard_eq ▸ minVertexCutCard_mono_right D L hTS
  · obtain ⟨k, a, b, P, X, ha, hb, hP, -, hdisj, hX, hXk⟩ :=
      TauCeti.exists_paths_setSeparator_card_eq (Q := D.AdjHom) L S
    have hbinj : Function.Injective b := fun i j hEq ↦ by
      by_contra hne
      exact List.disjoint_iff_ne.mp (hdisj hne) (b i)
        (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ (P i)) (b j)
        (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ (P j)) hEq
    let T : Finset V := Finset.univ.image b
    have hTS : T ⊆ S := fun _ hv ↦ let ⟨i, _, hi⟩ := mem_image.mp hv; hi ▸ hb i
    have hTcard : #T = k := by simp [T, card_image_of_injective _ hbinj]
    let β : Fin k → T := fun i ↦ ⟨b i, mem_image_of_mem b (mem_univ i)⟩
    have hβbij : Function.Bijective β := (Fintype.bijective_iff_injective_and_card β).mpr
      ⟨fun _ _ h ↦ hbinj (Subtype.mk.inj h), by simp [hTcard]⟩
    let e : Fin k ≃ T := Equiv.ofBijective β hβbij
    have hTstems : HasDisjointStemsTo D L T := by
      refine ⟨fun t ↦ (P (e.symm t)).vertices, fun t ↦ ?_,
        fun _ _ hne ↦ hdisj (e.symm.injective.ne hne)⟩
      have hbt : b (e.symm t) = t.1 := congrArg Subtype.val (e.apply_symm_apply t)
      exact ⟨a (e.symm t), ha (e.symm t), hbt ▸ isDirectedPathFromTo_vertices (hP (e.symm t))⟩
    exact (minVertexCutCard_le_of_isVertexCutBetween hX).trans <|
      (hXk.trans hTcard.symm).trans_le
        (card_le_maxStemTargetCard_of_hasDisjointStemsTo hTS hTstems)

end DisjointStems

/-! ### Section 3: Submodularity of `minVertexCutCard` and Strict Gammoid Augmentation -/

section SubmodularityAndGammoid
variable {V : Type*}

private lemma exists_prefix_first_mem {Q : V → V → Type*} {a b : V} (p : ArrowWalk Q a b)
    {Z : Set V} (hZ : ∃ w ∈ p.vertices, w ∈ Z) :
    ∃ v ∈ p.vertices, v ∈ Z ∧ ∃ q : ArrowWalk Q a v, ∀ u ∈ q.vertices, u ∈ Z → u = v := by
  induction p with
  | nil =>
    obtain ⟨w, hw, hwZ⟩ := hZ
    obtain rfl : w = a := by simpa using hw
    exact ⟨w, by simp, hwZ, .nil w, fun u hu _ ↦ by simpa using hu⟩
  | @cons y z p₀ e ih =>
    have hmem_cons {u : V} (hu : u ∈ ArrowWalk.vertices (Q := Q) p₀) :
        u ∈ ArrowWalk.vertices (Q := Q) (ArrowWalk.cons p₀ e) := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]; exact List.mem_append_left _ hu
    by_cases h₀ : ∃ w ∈ ArrowWalk.vertices (Q := Q) p₀, w ∈ Z
    · obtain ⟨v, hv, hvZ, q, hq⟩ := ih h₀
      exact ⟨v, hmem_cons hv, hvZ, q, hq⟩
    · push Not at h₀
      obtain ⟨w, hw, hwZ⟩ := hZ
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hw
      obtain rfl : w = z := hw.elim (fun hwp ↦ (h₀ w hwp hwZ).elim) id
      have hw_end : w ∈ ArrowWalk.vertices (Q := Q) (ArrowWalk.cons p₀ e) := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_right _ (List.mem_singleton_self w)
      refine ⟨w, hw_end, hwZ, ArrowWalk.cons p₀ e, fun u hu huZ ↦ ?_⟩
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hu
      exact hu.elim (fun hup ↦ (h₀ u hup huZ).elim) id

private lemma exists_suffix_last_mem {Q : V → V → Type*} {a b : V} (p : ArrowWalk Q a b)
    {Z : Set V} (hZ : ∃ w ∈ p.vertices, w ∈ Z) :
    ∃ v ∈ p.vertices, v ∈ Z ∧ ∃ q : ArrowWalk Q v b, ∀ u ∈ q.vertices, u ∈ Z → u = v := by
  induction p with
  | nil =>
    obtain ⟨w, hw, hwZ⟩ := hZ
    obtain rfl : w = a := by simpa using hw
    exact ⟨w, by simp, hwZ, .nil w, fun u hu _ ↦ by simpa using hu⟩
  | @cons y z p₀ e ih =>
    by_cases hz : z ∈ Z
    · have hz_end : z ∈ ArrowWalk.vertices (Q := Q) (ArrowWalk.cons p₀ e) := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_right _ (List.mem_singleton_self z)
      exact ⟨z, hz_end, hz, .nil z, fun u hu _ ↦ by simpa using hu⟩
    · have h₀ : ∃ w ∈ ArrowWalk.vertices (Q := Q) p₀, w ∈ Z := by
        obtain ⟨w, hw, hwZ⟩ := hZ
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hw
        exact hw.elim (fun hwp ↦ ⟨w, hwp, hwZ⟩) fun hwz ↦ (hz (hwz ▸ hwZ)).elim
      obtain ⟨v, hv, hvZ, q₀, hq₀⟩ := ih h₀
      have hv_cons : v ∈ ArrowWalk.vertices (Q := Q) (ArrowWalk.cons p₀ e) := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append]; exact List.mem_append_left _ hv
      refine ⟨v, hv_cons, hvZ, q₀.cons e, fun u hu huZ ↦ ?_⟩
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hu
      exact hu.elim (fun huq ↦ hq₀ u huq huZ) fun huz ↦ (hz (huz ▸ huZ)).elim

/-- **Uncrossing submodularity of `minVertexCutCard`**: for a fixed source set `L`, the minimum
vertex-cut cardinality `S ↦ minVertexCutCard D L S` is submodular across all target sets `S, T`. -/
theorem minVertexCutCard_union_add_inter_le [DecidableEq V] (D : Digraph V) (L S T : Finset V) :
    minVertexCutCard D L (S ∪ T) + minVertexCutCard D L (S ∩ T) ≤
      minVertexCutCard D L S + minVertexCutCard D L T := by
  classical
  obtain ⟨X, hX, hXcard⟩ := exists_isVertexCutBetween_card_eq D L S
  obtain ⟨Y, hY, hYcard⟩ := exists_isVertexCutBetween_card_eq D L T
  let RX : V → Prop := fun v ↦ ∃ a ∈ L, ReachableAvoiding D.AdjHom (X : Set V) a v
  let RY : V → Prop := fun v ↦ ∃ a ∈ L, ReachableAvoiding D.AdjHom (Y : Set V) a v
  let C_union : Finset V := (X \ Y).filter RY ∪ (Y \ X).filter RX ∪ (X ∩ Y)
  let C_inter : Finset V :=
    (X \ Y).filter (fun v ↦ ¬RY v) ∪ (Y \ X).filter (fun v ↦ ¬RX v) ∪ (X ∩ Y)
  have hdisj_u12 : Disjoint ((X \ Y).filter RY) ((Y \ X).filter RX) :=
    disjoint_left.mpr fun _ hv₁ hv₂ ↦
      (mem_sdiff.mp (mem_filter.mp hv₂).1).2 (mem_sdiff.mp (mem_filter.mp hv₁).1).1
  have hdisj_u123 : Disjoint ((X \ Y).filter RY ∪ (Y \ X).filter RX) (X ∩ Y) :=
    disjoint_left.mpr fun _ hv₁ hv₂ ↦ (mem_union.mp hv₁).elim
      (fun h ↦ (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hv₂).2)
      (fun h ↦ (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hv₂).1)
  have hdisj_i12 : Disjoint ((X \ Y).filter fun v ↦ ¬RY v) ((Y \ X).filter fun v ↦ ¬RX v) :=
    disjoint_left.mpr fun _ hv₁ hv₂ ↦
      (mem_sdiff.mp (mem_filter.mp hv₂).1).2 (mem_sdiff.mp (mem_filter.mp hv₁).1).1
  have hdisj_i123 :
      Disjoint (((X \ Y).filter fun v ↦ ¬RY v) ∪ (Y \ X).filter fun v ↦ ¬RX v) (X ∩ Y) :=
    disjoint_left.mpr fun _ hv₁ hv₂ ↦ (mem_union.mp hv₁).elim
      (fun h ↦ (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hv₂).2)
      (fun h ↦ (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hv₂).1)
  have hcard_sum : #C_union + #C_inter = #X + #Y := by
    have hc_u : #C_union = #((X \ Y).filter RY) + #((Y \ X).filter RX) + #(X ∩ Y) := by
      rw [card_union_of_disjoint hdisj_u123, card_union_of_disjoint hdisj_u12]
    have hc_i : #C_inter = #((X \ Y).filter fun v ↦ ¬RY v) +
        #((Y \ X).filter fun v ↦ ¬RX v) + #(X ∩ Y) := by
      rw [card_union_of_disjoint hdisj_i123, card_union_of_disjoint hdisj_i12]
    have hx_part : #((X \ Y).filter RY) + #((X \ Y).filter fun v ↦ ¬RY v) + #(X ∩ Y) = #X := by
      rw [card_filter_add_card_filter_not, card_sdiff_add_card_inter]
    have hy_part : #((Y \ X).filter RX) + #((Y \ X).filter fun v ↦ ¬RX v) + #(X ∩ Y) = #Y := by
      rw [card_filter_add_card_filter_not, inter_comm X Y, card_sdiff_add_card_inter]
    omega
  have hcut_union : IsVertexCutBetween D L (S ∪ T) C_union := by
    intro a ha b hb hr
    obtain ⟨p, hp⟩ := reachableAvoiding_def.mp hr
    have hhit : ∃ w ∈ p.vertices, w ∈ (X ∪ Y : Set V) := by
      rcases mem_union.mp hb with hbS | hbT <;> by_contra! hno
      · exact hX a ha b hbS (reachableAvoiding_def.mpr ⟨p, fun u hu huX ↦ hno u hu (.inl huX)⟩)
      · exact hY a ha b hbT (reachableAvoiding_def.mpr ⟨p, fun u hu huY ↦ hno u hu (.inr huY)⟩)
    obtain ⟨v, hvp, hvXY, q, hq⟩ := exists_prefix_first_mem p hhit
    apply hp v hvp
    change v ∈ C_union
    by_cases hvX : v ∈ X
    · by_cases hvY : v ∈ Y
      · exact mem_union_right _ (mem_inter.mpr ⟨hvX, hvY⟩)
      · have hry : RY v := ⟨a, ha, reachableAvoiding_def.mpr ⟨q, fun u hu huY ↦
          hvY (hq u hu (.inr huY) ▸ huY)⟩⟩
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvX, hvY⟩, hry⟩))
    · have hvY : v ∈ Y := hvXY.resolve_left hvX
      have hrx : RX v := ⟨a, ha, reachableAvoiding_def.mpr ⟨q, fun u hu huX ↦
        hvX (hq u hu (.inl huX) ▸ huX)⟩⟩
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvY, hvX⟩, hrx⟩))
  have hcut_inter : IsVertexCutBetween D L (S ∩ T) C_inter := by
    intro a ha b hb hr
    obtain ⟨hbS, hbT⟩ := mem_inter.mp hb
    obtain ⟨p, hp⟩ := reachableAvoiding_def.mp hr
    have hhit : ∃ w ∈ p.vertices, w ∈ (X ∪ Y : Set V) := by
      by_contra! hno
      exact hX a ha b hbS (reachableAvoiding_def.mpr ⟨p, fun u hu huX ↦ hno u hu (.inl huX)⟩)
    obtain ⟨v, hvp, hvXY, q, hq⟩ := exists_suffix_last_mem p hhit
    apply hp v hvp
    change v ∈ C_inter
    by_cases hvX : v ∈ X
    · by_cases hvY : v ∈ Y
      · exact mem_union_right _ (mem_inter.mpr ⟨hvX, hvY⟩)
      · have hvb_Y : ReachableAvoiding D.AdjHom (Y : Set V) v b :=
          reachableAvoiding_def.mpr ⟨q, fun u hu huY ↦ hvY (hq u hu (.inr huY) ▸ huY)⟩
        have hnry : ¬RY v := fun ⟨a', ha', ha'v⟩ ↦ hY a' ha' b hbT (ha'v.trans hvb_Y)
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvX, hvY⟩, hnry⟩))
    · have hvY : v ∈ Y := hvXY.resolve_left hvX
      have hvb_X : ReachableAvoiding D.AdjHom (X : Set V) v b :=
        reachableAvoiding_def.mpr ⟨q, fun u hu huX ↦ hvX (hq u hu (.inl huX) ▸ huX)⟩
      have hnrx : ¬RX v := fun ⟨a', ha', ha'v⟩ ↦ hX a' ha' b hbS (ha'v.trans hvb_X)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvY, hvX⟩, hnrx⟩))
  calc
    minVertexCutCard D L (S ∪ T) + minVertexCutCard D L (S ∩ T)
      ≤ #C_union + #C_inter := Nat.add_le_add (minVertexCutCard_le_of_isVertexCutBetween
          hcut_union) (minVertexCutCard_le_of_isVertexCutBetween hcut_inter)
    _ = #X + #Y := hcard_sum
    _ = minVertexCutCard D L S + minVertexCutCard D L T := by rw [hXcard, hYcard]

/-- `minVertexCutCard D L` is submodular (`TauCeti.IsSubmodular`) on the lattice `Finset V`. -/
theorem isSubmodular_minVertexCutCard [DecidableEq V] (D : Digraph V) (L : Finset V) :
    TauCeti.IsSubmodular (minVertexCutCard D L) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦ minVertexCutCard_union_add_inter_le D L S T

/-- Submodularity of `maxStemTargetCard` on a finite digraph. -/
theorem maxStemTargetCard_union_add_inter_le [Finite V] [DecidableEq V] (D : Digraph V)
    (L S T : Finset V) :
    maxStemTargetCard D L (S ∪ T) + maxStemTargetCard D L (S ∩ T) ≤
      maxStemTargetCard D L S + maxStemTargetCard D L T := by
  simpa only [maxStemTargetCard_eq_minVertexCutCard D] using
    minVertexCutCard_union_add_inter_le D L S T

/-- `maxStemTargetCard D L` is submodular (`TauCeti.IsSubmodular`) on a finite digraph. -/
theorem isSubmodular_maxStemTargetCard [Finite V] [DecidableEq V] (D : Digraph V)
    (L : Finset V) : TauCeti.IsSubmodular (maxStemTargetCard D L) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦ maxStemTargetCard_union_add_inter_le D L S T

/-- **Strict gammoid matroid augmentation**: if `A` and `B` both admit pairwise vertex-disjoint
stems from `L` in a finite digraph `D` and `#A < #B`, then there exists `b ∈ B \ A` such that
`insert b A` also admits pairwise vertex-disjoint stems from `L`. -/
theorem HasDisjointStemsTo.exists_insert_of_card_lt [Finite V] [DecidableEq V]
    {D : Digraph V} {L A B : Finset V} (hA : HasDisjointStemsTo D L A)
    (hB : HasDisjointStemsTo D L B) (hlt : #A < #B) :
    ∃ b ∈ B \ A, HasDisjointStemsTo D L (insert b A) := by
  by_contra! hnone
  have hArank : minVertexCutCard D L A = #A := hA.minVertexCutCard_eq
  have hBrank : minVertexCutCard D L B = #B := hB.minVertexCutCard_eq
  have hsingle (b : V) (hb : b ∈ B \ A) : minVertexCutCard D L (insert b A) = #A := by
    have hbA : b ∉ A := (mem_sdiff.mp hb).2
    have hne : minVertexCutCard D L (insert b A) ≠ #(insert b A) := fun hEq ↦
      hnone b hb (hasDisjointStemsTo_iff_minVertexCutCard_eq.mpr hEq)
    rw [card_insert_of_notMem hbA] at hne
    have hlo := hArank ▸ minVertexCutCard_mono_right D L (subset_insert b A)
    have hhi := (minVertexCutCard_le_right D L (insert b A)).trans_eq (card_insert_of_notMem hbA)
    omega
  have hunion_eq : ∀ F : Finset V, F ⊆ B \ A → minVertexCutCard D L (A ∪ F) = #A := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simpa using hArank
    | @insert x F hxF ih =>
      intro hsub
      have hxBA : x ∈ B \ A := hsub (mem_insert_self x F)
      have hxA : x ∉ A := (mem_sdiff.mp hxBA).2
      have hIH : minVertexCutCard D L (A ∪ F) = #A := ih ((subset_insert x F).trans hsub)
      have hx_eq : minVertexCutCard D L (insert x A) = #A := hsingle x hxBA
      have hu_eq : (A ∪ F) ∪ insert x A = A ∪ insert x F := by
        ext y; simp only [mem_union, mem_insert]; tauto
      have hi_eq : (A ∪ F) ∩ insert x A = A := by
        ext y; simp only [mem_inter, mem_union, mem_insert]
        refine ⟨fun ⟨h₁, h₂⟩ ↦ h₂.elim (fun hyx ↦ ?_) id, fun hyA ↦ ⟨.inl hyA, .inr hyA⟩⟩
        subst hyx; exact h₁.elim (fun h ↦ (hxA h).elim) (fun h ↦ (hxF h).elim)
      have hsubm := minVertexCutCard_union_add_inter_le D L (A ∪ F) (insert x A)
      rw [hu_eq, hi_eq, hArank, hIH, hx_eq] at hsubm
      have hlo := hArank ▸ minVertexCutCard_mono_right D L subset_union_left (T₂ := A ∪ insert x F)
      omega
  have hB_le : #B ≤ #A := by
    rw [← hBrank, ← hunion_eq (B \ A) Subset.rfl, union_sdiff_self_eq_union]
    exact minVertexCutCard_mono_right D L subset_union_right
  omega

/-- **Basis extension for disjoint stems**: on a finite digraph, every `A ⊆ S` admitting disjoint
stems from `L` extends to some `M ⊆ S` with `A ⊆ M`, `HasDisjointStemsTo D L M`, and
`#M = maxStemTargetCard D L S`. -/
theorem HasDisjointStemsTo.exists_subset_superset_card_eq [Finite V] {D : Digraph V}
    {L S A : Finset V} (hAS : A ⊆ S) (hA : HasDisjointStemsTo D L A) :
    ∃ M : Finset V, M ⊆ S ∧ A ⊆ M ∧ HasDisjointStemsTo D L M ∧
      #M = maxStemTargetCard D L S := by
  classical
  obtain ⟨B, hBS, hB, hBcard⟩ := exists_subset_hasDisjointStemsTo_card_eq D L S
  suffices ∀ (k : ℕ) (C : Finset V), C ⊆ S → HasDisjointStemsTo D L C → #B - #C = k →
      ∃ M : Finset V, M ⊆ S ∧ C ⊆ M ∧ HasDisjointStemsTo D L M ∧ #M = #B by
    obtain ⟨M, hMS, hAM, hM, hMcard⟩ := this (#B - #A) A hAS hA rfl
    exact ⟨M, hMS, hAM, hM, hMcard.trans hBcard⟩
  intro k
  induction k with
  | zero =>
    intro C hCS hC hdiff
    have hle : #C ≤ #B := hBcard ▸ card_le_maxStemTargetCard_of_hasDisjointStemsTo hCS hC
    exact ⟨C, hCS, Subset.rfl, hC, by omega⟩
  | succ k ih =>
    intro C hCS hC hdiff
    obtain ⟨b, hb, hCb⟩ := hC.exists_insert_of_card_lt hB (by omega)
    obtain ⟨hbB, hbC⟩ := mem_sdiff.mp hb
    have hcard_ins : #(insert b C) = #C + 1 := card_insert_of_notMem hbC
    obtain ⟨M, hMS, hCM, hM, hMcard⟩ := ih (insert b C) (insert_subset (hBS hbB) hCS) hCb (by omega)
    exact ⟨M, hMS, (subset_insert b C).trans hCM, hM, hMcard⟩

/-- The **gammoid** `gammoid D L S` on ground set `(S : Set V)` induced by root set `L` in a finite
digraph `D`, constructed via `IndepMatroid.ofFinset`: a subset of `S` is independent if and only if
it admits pairwise vertex-disjoint stems from `L` in `D`. -/
noncomputable def gammoid [Finite V] (D : Digraph V) (L S : Finset V) : Matroid V := by
  classical
  exact (IndepMatroid.ofFinset
    (E := (S : Set V))
    (Indep := fun T ↦ T ⊆ S ∧ HasDisjointStemsTo D L T)
    (indep_empty := ⟨empty_subset S, hasDisjointStemsTo_empty D L⟩)
    (indep_subset := fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.subset hIJ⟩)
    (indep_aug := fun _ _ hI hJ hlt ↦ by
      obtain ⟨b, hb, haug⟩ := hI.2.exists_insert_of_card_lt hJ.2 hlt
      obtain ⟨hbJ, hbI⟩ := mem_sdiff.mp hb
      exact ⟨b, hbJ, hbI, insert_subset (hJ.1 hbJ) hI.1, haug⟩)
    (subset_ground := fun _ hI ↦ Finset.coe_subset.mpr hI.1)).matroid

@[simp] theorem gammoid_ground [Finite V] (D : Digraph V) (L S : Finset V) :
    (gammoid D L S).E = (S : Set V) := by simp [gammoid]

/-- Every gammoid `gammoid D L S` is a finite matroid. -/
instance instFiniteGammoid [Finite V] (D : Digraph V) (L S : Finset V) :
    (gammoid D L S).Finite := ⟨by rw [gammoid_ground]; exact S.finite_toSet⟩

@[simp, grind =] theorem gammoid_indep_coe_iff [Finite V] {D : Digraph V} {L S T : Finset V} :
    (gammoid D L S).Indep (T : Set V) ↔ T ⊆ S ∧ HasDisjointStemsTo D L T := by
  classical simp [gammoid]

/-- The **strict gammoid** `strictGammoid D L` on ground set `Set.univ` induced by root set `L` in
a finite digraph `D`. -/
@[expose] noncomputable def strictGammoid [Fintype V] (D : Digraph V) (L : Finset V) : Matroid V :=
  gammoid D L Finset.univ

lemma strictGammoid_def [Fintype V] (D : Digraph V) (L : Finset V) :
    strictGammoid D L = gammoid D L Finset.univ := rfl

@[simp] theorem strictGammoid_ground [Fintype V] (D : Digraph V) (L : Finset V) :
    (strictGammoid D L).E = Set.univ := by simp [strictGammoid]

@[simp, grind =] theorem strictGammoid_indep_coe_iff [Fintype V] {D : Digraph V}
    {L T : Finset V} : (strictGammoid D L).Indep (T : Set V) ↔ HasDisjointStemsTo D L T := by
  simp [strictGammoid]

end SubmodularityAndGammoid

/-! ### Section 4: Coloop and Unique-Maximum Characterizations -/

section ColoopAndUniqueMax
variable {V : Type*}

/-- `M` is a maximum stem-target set inside `S` from root set `L` in `D` (i.e., a base of
`gammoid D L S`) if `M ⊆ S`, `HasDisjointStemsTo D L M`, and `#M = maxStemTargetCard D L S`. -/
@[expose] def IsMaxStemTarget (D : Digraph V) (L S M : Finset V) : Prop :=
  M ⊆ S ∧ HasDisjointStemsTo D L M ∧ #M = maxStemTargetCard D L S

lemma isMaxStemTarget_def (D : Digraph V) (L S M : Finset V) :
    IsMaxStemTarget D L S M =
      (M ⊆ S ∧ HasDisjointStemsTo D L M ∧ #M = maxStemTargetCard D L S) := rfl

@[grind =] theorem isMaxStemTarget_iff {D : Digraph V} {L S M : Finset V} :
    IsMaxStemTarget D L S M ↔
      M ⊆ S ∧ HasDisjointStemsTo D L M ∧ #M = maxStemTargetCard D L S := .rfl

/-- Extract `M ⊆ S` from `IsMaxStemTarget D L S M`. -/
theorem IsMaxStemTarget.subset {D : Digraph V} {L S M : Finset V}
    (hM : IsMaxStemTarget D L S M) : M ⊆ S := hM.1

/-- Extract `HasDisjointStemsTo D L M` from `IsMaxStemTarget D L S M`. -/
theorem IsMaxStemTarget.hasDisjointStemsTo {D : Digraph V} {L S M : Finset V}
    (hM : IsMaxStemTarget D L S M) : HasDisjointStemsTo D L M := hM.2.1

/-- Extract `#M = maxStemTargetCard D L S` from `IsMaxStemTarget D L S M`. -/
theorem IsMaxStemTarget.card_eq {D : Digraph V} {L S M : Finset V}
    (hM : IsMaxStemTarget D L S M) : #M = maxStemTargetCard D L S := hM.2.2

/-- Existence of a maximum stem-target set `M` inside `S` from `L`. -/
theorem exists_isMaxStemTarget (D : Digraph V) (L S : Finset V) :
    ∃ M : Finset V, IsMaxStemTarget D L S M :=
  exists_subset_hasDisjointStemsTo_card_eq D L S

/-- Finite base characterization of `gammoid D L S`: `(M : Set V)` is a base of `gammoid D L S`
if and only if `IsMaxStemTarget D L S M`. -/
@[simp, grind =] theorem gammoid_isBase_coe_iff [Finite V] {D : Digraph V} {L S M : Finset V} :
    (gammoid D L S).IsBase (M : Set V) ↔ IsMaxStemTarget D L S M := by
  classical
  rw [Matroid.isBase_iff_maximal_indep, Maximal]
  constructor
  · rintro ⟨hind, hmax⟩
    obtain ⟨hMS, hM⟩ := gammoid_indep_coe_iff.mp hind
    obtain ⟨M', hM'S, hMM', hM', hM'card⟩ := hM.exists_subset_superset_card_eq hMS
    have hsub := hmax (gammoid_indep_coe_iff.mpr ⟨hM'S, hM'⟩) (Finset.coe_subset.mpr hMM')
    exact ⟨hMS, hM, Subset.antisymm (Finset.coe_subset.mp hsub) hMM' ▸ hM'card⟩
  · rintro ⟨hMS, hM, hMcard⟩
    refine ⟨gammoid_indep_coe_iff.mpr ⟨hMS, hM⟩, fun B hBind hMB ↦ ?_⟩
    have hBfin : B.Finite := Set.toFinite B
    let Bf : Finset V := hBfin.toFinset
    have hBf_coe : (Bf : Set V) = B := hBfin.coe_toFinset
    obtain ⟨hBfS, hBf⟩ := gammoid_indep_coe_iff.mp (hBf_coe.symm ▸ hBind)
    have hMBf : M ⊆ Bf := Finset.coe_subset.mp (hBf_coe.symm ▸ hMB)
    have hle : #Bf ≤ #M := hMcard ▸ card_le_maxStemTargetCard_of_hasDisjointStemsTo hBfS hBf
    rw [← hBf_coe, ← eq_of_subset_of_card_le hMBf hle]

/-- **Coloop rank-drop criterion**: a vertex `v` belongs to every maximum stem-target set
`M` of `S` from `L` if and only if erasing `v` from `S` strictly decreases `maxStemTargetCard`. -/
theorem forall_mem_of_isMaxStemTarget_iff_maxStemTargetCard_erase_lt [DecidableEq V]
    {D : Digraph V} {L S : Finset V} {v : V} :
    (∀ M, IsMaxStemTarget D L S M → v ∈ M) ↔
      maxStemTargetCard D L (S.erase v) < maxStemTargetCard D L S := by
  constructor
  · intro hcoloop
    obtain ⟨M₀, hM₀S, hM₀, hM₀card⟩ := exists_subset_hasDisjointStemsTo_card_eq D L (S.erase v)
    have hM₀_sub : M₀ ⊆ S := hM₀S.trans (erase_subset v S)
    have hle := card_le_maxStemTargetCard_of_hasDisjointStemsTo hM₀_sub hM₀
    have hne : #M₀ ≠ maxStemTargetCard D L S := fun hEq ↦
      notMem_erase v S (hM₀S (hcoloop M₀ ⟨hM₀_sub, hM₀, hEq⟩))
    omega
  · intro hlt M hM
    by_contra hvM
    have hle : maxStemTargetCard D L S ≤ maxStemTargetCard D L (S.erase v) := hM.card_eq ▸
      card_le_maxStemTargetCard_of_hasDisjointStemsTo (subset_erase.mpr ⟨hM.subset, hvM⟩)
        hM.hasDisjointStemsTo
    exact hlt.not_ge hle

/-- **Coloop minimum-cut criterion**: on a finite digraph, a vertex `v` belongs to every maximum
stem-target set `M` of `S` from `L` if and only if erasing `v` from `S` strictly decreases
`minVertexCutCard`. -/
theorem forall_mem_of_isMaxStemTarget_iff_minVertexCutCard_erase_lt [Finite V] [DecidableEq V]
    {D : Digraph V} {L S : Finset V} {v : V} :
    (∀ M, IsMaxStemTarget D L S M → v ∈ M) ↔
      minVertexCutCard D L (S.erase v) < minVertexCutCard D L S := by
  simpa only [maxStemTargetCard_eq_minVertexCutCard D] using
    forall_mem_of_isMaxStemTarget_iff_maxStemTargetCard_erase_lt (D := D) (L := L) (S := S) (v := v)

/-- If `v` belongs to every maximum stem-target set `M` of `S` from `L`, then
`maxStemTargetCard D L (S.erase v) + 1 = maxStemTargetCard D L S`. -/
theorem maxStemTargetCard_erase_add_one_of_forall_isMaxStemTarget [DecidableEq V]
    {D : Digraph V} {L S : Finset V} {v : V}
    (hcoloop : ∀ M, IsMaxStemTarget D L S M → v ∈ M) :
    maxStemTargetCard D L (S.erase v) + 1 = maxStemTargetCard D L S := by
  have hlt := forall_mem_of_isMaxStemTarget_iff_maxStemTargetCard_erase_lt.mp hcoloop
  obtain ⟨M, hM⟩ := exists_isMaxStemTarget D L S
  have hge := card_le_maxStemTargetCard_of_hasDisjointStemsTo (erase_subset_erase v hM.subset)
    (hM.hasDisjointStemsTo.subset (erase_subset v M))
  have hcard_erase : #(M.erase v) + 1 = #M := card_erase_add_one (hcoloop M hM)
  have hMcard := hM.card_eq
  omega

/-- **Coloop insertion**: on a finite digraph, if `v` belongs to every maximum stem-target set of
`S` from `L`, then inserting `v` into any `A ⊆ S` with `HasDisjointStemsTo D L A` preserves
`HasDisjointStemsTo`. -/
theorem HasDisjointStemsTo.insert_of_forall_isMaxStemTarget [Finite V] [DecidableEq V]
    {D : Digraph V} {L S A : Finset V} {v : V}
    (hcoloop : ∀ M, IsMaxStemTarget D L S M → v ∈ M) (hAS : A ⊆ S)
    (hA : HasDisjointStemsTo D L A) :
    HasDisjointStemsTo D L (insert v A) := by
  obtain ⟨M, hMS, hAM, hM, hMcard⟩ := hA.exists_subset_superset_card_eq hAS
  exact hM.subset (insert_subset (hcoloop M ⟨hMS, hM, hMcard⟩) hAM)

/-- **Unconditional coloop source-augmentation invariance**: on a finite digraph, if `v` belongs
to every maximum stem-target set of `S` from `L`, then adding `v` to the source set `L` does not
increase `maxStemTargetCard`: `maxStemTargetCard D (insert v L) S = maxStemTargetCard D L S`. -/
theorem maxStemTargetCard_insert_left_eq_of_forall_isMaxStemTarget [Finite V] [DecidableEq V]
    {D : Digraph V} {L S : Finset V} {v : V}
    (hcoloop : ∀ M, IsMaxStemTarget D L S M → v ∈ M) :
    maxStemTargetCard D (insert v L) S = maxStemTargetCard D L S := by
  refine le_antisymm ?_ (maxStemTargetCard_mono_left (D := D) (subset_insert v L) S)
  rw [maxStemTargetCard_eq_minVertexCutCard D (insert v L) S,
    maxStemTargetCard_eq_minVertexCutCard D L S]
  have hstep := maxStemTargetCard_erase_add_one_of_forall_isMaxStemTarget hcoloop
  rw [maxStemTargetCard_eq_minVertexCutCard D L (S.erase v),
    maxStemTargetCard_eq_minVertexCutCard D L S] at hstep
  obtain ⟨Y, hY, hYcard⟩ := exists_isVertexCutBetween_card_eq D L (S.erase v)
  have hcut : IsVertexCutBetween D (insert v L) S (insert v Y) := fun a ha b hb hr ↦
    hY a (mem_of_mem_insert_of_ne ha fun h ↦ hr.source_notMem (h ▸ mem_insert_self v Y))
      b (mem_erase.mpr ⟨fun h ↦ hr.target_notMem (h ▸ mem_insert_self v Y), hb⟩)
      (hr.mono (Finset.coe_subset.mpr (subset_insert v Y)))
  have hle := minVertexCutCard_le_of_isVertexCutBetween hcut
  have hcard_ins : #(insert v Y) ≤ #Y + 1 := card_insert_le v Y
  omega

private lemma transGen_of_isChain_of_mem_of_ne {D : Digraph V} {P : List V}
    (hchain : P.IsChain D.Adj) {b : V} (hlast : P.getLast? = some b) {v : V} (hv : v ∈ P)
    (hvb : v ≠ b) : Relation.TransGen D.Adj v b := by
  induction P generalizing v with
  | nil => simp at hv
  | cons x xs ih =>
    cases xs with
    | nil => exact (hvb ((by simpa using hv : v = x).trans (by simpa using hlast))).elim
    | cons y ys =>
      obtain ⟨hxy, hchain_tail⟩ := List.isChain_cons_cons.mp hchain
      have hlast_tail : (y :: ys).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlast
      rcases List.mem_cons.mp hv with rfl | hv_tail
      · by_cases hyb : y = b
        · exact hyb ▸ .single hxy
        · exact .head hxy (ih hchain_tail hlast_tail List.mem_cons_self hyb)
      · exact ih hchain_tail hlast_tail hv_tail hvb

/-- **Coloop source-augmentation characterization on DAG layers / sink-isolated vertices**: for
`v ∈ S` with no positive-length directed walk from `v` to any vertex of `S`
(`∀ u ∈ S, ¬Relation.TransGen D.Adj v u`), `v` belongs to every maximum stem-target set of `S` from
`L` if and only if `maxStemTargetCard D (insert v L) S = maxStemTargetCard D L S`. -/
theorem forall_mem_of_isMaxStemTarget_iff_maxStemTargetCard_insert_eq [Finite V] [DecidableEq V]
    {D : Digraph V} {L S : Finset V} {v : V} (hv : v ∈ S)
    (hno : ∀ u ∈ S, ¬Relation.TransGen D.Adj v u) :
    (∀ M, IsMaxStemTarget D L S M → v ∈ M) ↔
      maxStemTargetCard D (insert v L) S = maxStemTargetCard D L S := by
  refine ⟨maxStemTargetCard_insert_left_eq_of_forall_isMaxStemTarget, fun heq M hM ↦ ?_⟩
  by_contra hvM
  obtain ⟨P, hP, hdisj⟩ := hM.hasDisjointStemsTo
  have hv_notMem_P (m : M) : v ∉ P m := fun hvm ↦
    let ⟨_, _, hm_path⟩ := hP m
    hno m.1 (hM.subset m.2) (transGen_of_isChain_of_mem_of_ne hm_path.1.isChain
      hm_path.getLast?_eq hvm fun hEq ↦ hvM (hEq ▸ m.2))
  let Q : ↥(insert v M) → List V := fun t ↦
    if ht : t.1 = v then [v] else P ⟨t.1, mem_of_mem_insert_of_ne t.2 ht⟩
  have hstems_ins : HasDisjointStemsTo D (insert v L) (insert v M) := by
    refine ⟨Q, fun t ↦ ?_, fun t₁ t₂ hne ↦ ?_⟩
    · by_cases ht : t.1 = v
      · refine ⟨v, mem_insert_self v L, ?_⟩
        simp only [Q, ht, ↓reduceDIte]
        exact ⟨D.isDirectedPath_singleton v, rfl, rfl⟩
      · obtain ⟨ℓ, hℓL, hm_path⟩ := hP ⟨t.1, mem_of_mem_insert_of_ne t.2 ht⟩
        simp only [Q, ht, ↓reduceDIte]; exact ⟨ℓ, mem_insert_of_mem hℓL, hm_path⟩
    · by_cases ht₁ : t₁.1 = v <;> by_cases ht₂ : t₂.1 = v
      · exact absurd (Subtype.ext (ht₁.trans ht₂.symm)) hne
      · simp only [Q, ht₁, ht₂, ↓reduceDIte]
        exact fun _ hw₁ hw₂ ↦ hv_notMem_P _ (List.mem_singleton.mp hw₁ ▸ hw₂)
      · simp only [Q, ht₁, ht₂, ↓reduceDIte]
        exact fun _ hw₁ hw₂ ↦ hv_notMem_P _ (List.mem_singleton.mp hw₂ ▸ hw₁)
      · simp only [Q, ht₁, ht₂, ↓reduceDIte]
        exact hdisj fun hEq ↦ hne (Subtype.ext (Subtype.mk.inj hEq))
  have hle := card_le_maxStemTargetCard_of_hasDisjointStemsTo (insert_subset hv hM.subset)
    hstems_ins
  rw [card_insert_of_notMem hvM, hM.card_eq, heq] at hle
  omega

/-- **Influenceable Unique-Maximum Lemma**: on a finite digraph, if every vertex `u ∈ S` is
reachable along `D.Adj` from some `ℓ ∈ L`, and `M` is the unique maximum stem-target set inside `S`
from `L`, then `M = S`. -/
theorem IsMaxStemTarget.eq_of_unique_of_forall_reflTransGen [Finite V] {D : Digraph V}
    {L S M : Finset V} (hreach : ∀ u ∈ S, ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ u)
    (hM : IsMaxStemTarget D L S M) (huniq : ∀ M', IsMaxStemTarget D L S M' → M' = M) :
    M = S := by
  refine Subset.antisymm hM.subset fun u huS ↦ ?_
  obtain ⟨M', hM'S, huM', hM', hM'card⟩ :=
    (hasDisjointStemsTo_singleton_iff.mpr (hreach u huS)).exists_subset_superset_card_eq
      (singleton_subset_iff.mpr huS)
  exact huniq M' ⟨hM'S, hM', hM'card⟩ ▸ huM' (mem_singleton_self u)

end ColoopAndUniqueMax

/-! ### Section 5: Concrete `Fin 4` Tree Digraph Gammoid Witnesses -/

section Fin4Witnesses

/-- The `4`-vertex rooted tree digraph on `Fin 4` with directed arcs `0 → 1`, `1 → 2`, and `1 → 3`
(`0`-based model of the tree on `{1, 2, 3, 4}` with arc set `{(1, 2), (2, 3), (2, 4)}`). -/
@[expose] def treeFinFour : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)

/-- Definitional unfolding of `PaperLib.Digraph.treeFinFour`. -/
theorem treeFinFour_def :
    treeFinFour = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.treeFinFour`. -/
@[simp, grind =] theorem treeFinFour_adj (u v : Fin 4) :
    treeFinFour.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) := .rfl

/-- Decidability of adjacency in `PaperLib.Digraph.treeFinFour`. -/
instance instDecidableRelTreeFinFourAdj : DecidableRel treeFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)))

/-- Every vertex of `treeFinFour` is reachable along a directed walk from the root `0`. -/
theorem treeFinFour_reflTransGen_zero (v : Fin 4) :
    Relation.ReflTransGen treeFinFour.Adj 0 v := by
  fin_cases v <;> first | exact .refl | exact .single (by decide) |
    exact (Relation.ReflTransGen.single (by decide : treeFinFour.Adj 0 1)).tail (by decide)

/-- Every vertex of `treeFinFour` is reachable from some vertex in `{0}` (influenceability). -/
theorem treeFinFour_exists_reflTransGen_singleton_zero (v : Fin 4) :
    ∃ ℓ ∈ ({0} : Finset (Fin 4)), Relation.ReflTransGen treeFinFour.Adj ℓ v :=
  ⟨0, mem_singleton_self 0, treeFinFour_reflTransGen_zero v⟩

private lemma treeFinFour_hasDisjointStems_pair {L : Finset (Fin 4)} {v₁ v₂ ℓ₁ ℓ₂ : Fin 4}
    {P₁ P₂ : List (Fin 4)} (hne_v : v₁ ≠ v₂) (hℓ₁ : ℓ₁ ∈ L) (hℓ₂ : ℓ₂ ∈ L)
    (hP₁ : treeFinFour.IsDirectedPathFromTo P₁ ℓ₁ v₁)
    (hP₂ : treeFinFour.IsDirectedPathFromTo P₂ ℓ₂ v₂) (hdisj : List.Disjoint P₁ P₂) :
    HasDisjointStemsTo treeFinFour L {v₁, v₂} := by
  refine ⟨fun t ↦ if t.1 = v₁ then P₁ else P₂, fun t ↦ ?_, fun t₁ t₂ hne ↦ ?_⟩
  · exact (mem_insert.mp t.2).elim (fun ht ↦ ⟨ℓ₁, hℓ₁, by simpa only [ht, ↓reduceIte] using hP₁⟩)
      fun ht ↦ ⟨ℓ₂, hℓ₂, by simpa only [mem_singleton.mp ht, hne_v.symm, ↓reduceIte] using hP₂⟩
  · rcases mem_insert.mp t₁.2 with ht₁ | ht₁ <;> rcases mem_insert.mp t₂.2 with ht₂ | ht₂
    · exact absurd (Subtype.ext (ht₁.trans ht₂.symm)) hne
    · simpa only [ht₁, mem_singleton.mp ht₂, hne_v.symm, ↓reduceIte] using hdisj
    · simpa only [mem_singleton.mp ht₁, ht₂, hne_v.symm, ↓reduceIte] using hdisj.symm
    · exact absurd (Subtype.ext ((mem_singleton.mp ht₁).trans (mem_singleton.mp ht₂).symm)) hne

private lemma treeFinFour_hasDisjointStems_bases :
    HasDisjointStemsTo treeFinFour {0, 2} {1, 2} ∧ HasDisjointStemsTo treeFinFour {0, 2} {2, 3} :=
  ⟨treeFinFour_hasDisjointStems_pair (P₁ := [0, 1]) (P₂ := [2]) (by decide) (by decide) (by decide)
      ⟨⟨by decide, by decide, by decide⟩, rfl, rfl⟩
      ⟨treeFinFour.isDirectedPath_singleton 2, rfl, rfl⟩ (by simp [List.Disjoint]),
    treeFinFour_hasDisjointStems_pair (P₁ := [2]) (P₂ := [0, 1, 3]) (by decide) (by decide)
      (by decide) ⟨treeFinFour.isDirectedPath_singleton 2, rfl, rfl⟩
      ⟨⟨by decide, by decide, by decide⟩, rfl, rfl⟩ (by simp [List.Disjoint])⟩

private lemma treeFinFour_isVertexCut_zero_two_one_three :
    IsVertexCutBetween treeFinFour {0, 2} {1, 3} {0} := fun a ha b hb hr ↦ by
  rcases mem_insert.mp ha with rfl | ha₂
  · exact hr.source_notMem (mem_singleton_self 0)
  · obtain ⟨p, -⟩ := reachableAvoiding_def.mp (mem_singleton.mp ha₂ ▸ hr)
    have h2 : ∀ w : Fin 4, Relation.ReflTransGen treeFinFour.Adj 2 w → w = 2 := fun w hw ↦ by
      induction hw with | refl => rfl | tail _ hadj ih => subst ih; simp at hadj
    obtain rfl : b = 2 := h2 b (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩); simp at hb

private lemma treeFinFour_ranks_singleton_zero :
    HasDisjointStemsTo treeFinFour {0} {2} ∧ HasDisjointStemsTo treeFinFour {0} {3} ∧
      maxStemTargetCard treeFinFour {0} {2, 3} = 1 := by
  have h2 := hasDisjointStemsTo_singleton_iff.mpr (treeFinFour_exists_reflTransGen_singleton_zero 2)
  have h3 := hasDisjointStemsTo_singleton_iff.mpr (treeFinFour_exists_reflTransGen_singleton_zero 3)
  exact ⟨h2, h3, le_antisymm ((maxStemTargetCard_le_left treeFinFour {0} {2, 3}).trans_eq
    (by decide)) ((by decide : 1 = #({2} : Finset (Fin 4))).trans_le
      (card_le_maxStemTargetCard_of_hasDisjointStemsTo (by decide) h2))⟩

/-- For root set `L = {0}` and candidate target set `S = {2, 3}` in `treeFinFour`, the maximum
stem-target subsets are precisely `{2}` and `{3}`. -/
theorem treeFinFour_isMaxStemTarget_singleton_zero_iff (M : Finset (Fin 4)) :
    IsMaxStemTarget treeFinFour {0} {2, 3} M ↔ M = {2} ∨ M = {3} := by
  obtain ⟨h2, h3, hmax⟩ := treeFinFour_ranks_singleton_zero
  refine ⟨fun hM ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
    exact ⟨by decide, by assumption, by rw [hmax]; decide⟩⟩
  obtain ⟨x, rfl⟩ := card_eq_one.mp (hM.card_eq.trans hmax)
  exact (mem_insert.mp (hM.subset (mem_singleton_self x))).imp (congrArg singleton)
    (fun hx ↦ congrArg singleton (mem_singleton.mp hx))

/-- **Bottleneck cut and non-unique maximum stem-target witness on `treeFinFour`**: `treeFinFour`
is reachable from `{0}`, has stem-target and minimum vertex-cut rank `1 < 2 = #{2, 3}` from `{0}`
to `{2, 3}`, has maximum stem-target subsets `{2}` and `{3}`, and neither `2` nor `3` is a coloop
on `{2, 3}`. -/
private theorem treeFinFour_bottleneck_witness :
    (∀ v : Fin 4, ∃ ℓ ∈ ({0} : Finset (Fin 4)), Relation.ReflTransGen treeFinFour.Adj ℓ v) ∧
      maxStemTargetCard treeFinFour {0} {2, 3} = 1 ∧ minVertexCutCard treeFinFour {0} {2, 3} = 1 ∧
      (∀ M, IsMaxStemTarget treeFinFour {0} {2, 3} M ↔ M = {2} ∨ M = {3}) ∧
      ¬(∀ M, IsMaxStemTarget treeFinFour {0} {2, 3} M → (2 : Fin 4) ∈ M) ∧
      ¬(∀ M, IsMaxStemTarget treeFinFour {0} {2, 3} M → (3 : Fin 4) ∈ M) ∧
      minVertexCutCard treeFinFour {0} (({2, 3} : Finset (Fin 4)).erase 2) = 1 ∧
      minVertexCutCard treeFinFour {0} (({2, 3} : Finset (Fin 4)).erase 3) = 1 := by
  obtain ⟨h2, h3, hmax⟩ := treeFinFour_ranks_singleton_zero
  let hiff := treeFinFour_isMaxStemTarget_singleton_zero_iff
  refine ⟨treeFinFour_exists_reflTransGen_singleton_zero, hmax,
    (maxStemTargetCard_eq_minVertexCutCard treeFinFour {0} {2, 3}).symm.trans hmax, hiff,
    fun h ↦ absurd (h {3} ((hiff {3}).mpr (.inr rfl))) (by decide),
    fun h ↦ absurd (h {2} ((hiff {2}).mpr (.inl rfl))) (by decide), ?_, ?_⟩
  · rw [show ({2, 3} : Finset (Fin 4)).erase 2 = {3} by decide]
    exact h3.minVertexCutCard_eq.trans (by decide)
  · rw [show ({2, 3} : Finset (Fin 4)).erase 3 = {2} by decide]
    exact h2.minVertexCutCard_eq.trans (by decide)

private lemma treeFinFour_ranks_zero_two :
    maxStemTargetCard treeFinFour {0, 2} {1, 2, 3} = 2 ∧
      minVertexCutCard treeFinFour {0, 2} {1, 2, 3} = 2 ∧
      minVertexCutCard treeFinFour {0, 2} {1, 3} = 1 ∧
      minVertexCutCard treeFinFour {0, 2} {2, 3} = 2 ∧
      minVertexCutCard treeFinFour {0, 2} {1, 2} = 2 ∧
      maxStemTargetCard treeFinFour {0, 2} {2, 3} = 2 := by
  obtain ⟨h12, h23⟩ := treeFinFour_hasDisjointStems_bases
  have hcut12 := h12.minVertexCutCard_eq.trans (by decide : #({1, 2} : Finset (Fin 4)) = 2)
  have hcut23 := h23.minVertexCutCard_eq.trans (by decide : #({2, 3} : Finset (Fin 4)) = 2)
  have hmax123 : maxStemTargetCard treeFinFour {0, 2} {1, 2, 3} = 2 := le_antisymm
    ((maxStemTargetCard_le_left treeFinFour {0, 2} {1, 2, 3}).trans_eq (by decide))
    ((by decide : 2 = #({1, 2} : Finset (Fin 4))).trans_le
      (card_le_maxStemTargetCard_of_hasDisjointStemsTo (by decide) h12))
  have h1 := h12.subset (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 2})
  have hcut13 : minVertexCutCard treeFinFour {0, 2} {1, 3} = 1 := le_antisymm
    ((minVertexCutCard_le_of_isVertexCutBetween
      treeFinFour_isVertexCut_zero_two_one_three).trans_eq (by decide))
    ((by decide : 1 = #({1} : Finset (Fin 4))).trans_le (h1.minVertexCutCard_eq.symm.trans_le
      (minVertexCutCard_mono_right treeFinFour {0, 2} (by decide))))
  exact ⟨hmax123, (maxStemTargetCard_eq_minVertexCutCard treeFinFour {0, 2} {1, 2, 3}).symm.trans
    hmax123, hcut13, hcut23, hcut12,
    (maxStemTargetCard_eq_minVertexCutCard treeFinFour {0, 2} {2, 3}).trans hcut23⟩

/-- For root set `L' = {0, 2}` and candidate target set `S' = {1, 2, 3}` in `treeFinFour`, the
maximum stem-target subsets are precisely `{1, 2}` and `{2, 3}`. -/
theorem treeFinFour_isMaxStemTarget_zero_two_one_two_three_iff (M : Finset (Fin 4)) :
    IsMaxStemTarget treeFinFour {0, 2} {1, 2, 3} M ↔ M = {1, 2} ∨ M = {2, 3} := by
  obtain ⟨hmax123, hcut123, hcut13, -, -, -⟩ := treeFinFour_ranks_zero_two
  obtain ⟨h12, h23⟩ := treeFinFour_hasDisjointStems_bases
  have hcoloop2 : ∀ M', IsMaxStemTarget treeFinFour {0, 2} {1, 2, 3} M' → (2 : Fin 4) ∈ M' :=
    forall_mem_of_isMaxStemTarget_iff_minVertexCutCard_erase_lt.mpr (by
      rw [show ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} by decide, hcut13, hcut123]; decide)
  refine ⟨fun hM ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
    exact ⟨by decide, by assumption, by rw [hmax123]; decide⟩⟩
  by_cases h1M : (1 : Fin 4) ∈ M
  · exact .inl (eq_of_subset_of_card_le
      (insert_subset h1M (singleton_subset_iff.mpr (hcoloop2 M hM)))
      (by rw [hM.card_eq, hmax123]; decide)).symm
  · refine .inr (eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hM.card_eq, hmax123]; decide))
    exact (mem_insert.mp (hM.subset hx)).elim (fun hx1 ↦ (h1M (hx1 ▸ hx)).elim) id

/-- **Coloop vs. non-coloop separation witness on `treeFinFour`**: for `L' = {0, 2}` and
`S' = {1, 2, 3}`, both `maxStemTargetCard` and `minVertexCutCard` equal `2`, the maximum stem-target
subsets are `{1, 2}` and `{2, 3}`, vertex `2` has erased cut rank `1 < 2` (coloop on `S'`), and
vertices `1` and `3` have erased cut rank `2` (non-coloops on `S'`). -/
private theorem treeFinFour_coloop_separation_witness :
    maxStemTargetCard treeFinFour {0, 2} {1, 2, 3} = 2 ∧
      minVertexCutCard treeFinFour {0, 2} {1, 2, 3} = 2 ∧
      (∀ M, IsMaxStemTarget treeFinFour {0, 2} {1, 2, 3} M ↔ M = {1, 2} ∨ M = {2, 3}) ∧
      minVertexCutCard treeFinFour {0, 2} (({1, 2, 3} : Finset (Fin 4)).erase 2) = 1 ∧
      (∀ M, IsMaxStemTarget treeFinFour {0, 2} {1, 2, 3} M → (2 : Fin 4) ∈ M) ∧
      minVertexCutCard treeFinFour {0, 2} (({1, 2, 3} : Finset (Fin 4)).erase 1) = 2 ∧
      minVertexCutCard treeFinFour {0, 2} (({1, 2, 3} : Finset (Fin 4)).erase 3) = 2 ∧
      ¬(∀ M, IsMaxStemTarget treeFinFour {0, 2} {1, 2, 3} M → (1 : Fin 4) ∈ M) ∧
      ¬(∀ M, IsMaxStemTarget treeFinFour {0, 2} {1, 2, 3} M → (3 : Fin 4) ∈ M) := by
  obtain ⟨hmax123, hcut123, hcut13, hcut23, hcut12, -⟩ := treeFinFour_ranks_zero_two
  let hiff := treeFinFour_isMaxStemTarget_zero_two_one_two_three_iff
  have her2 : minVertexCutCard treeFinFour {0, 2} (({1, 2, 3} : Finset (Fin 4)).erase 2) = 1 := by
    rwa [show ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} by decide]
  exact ⟨hmax123, hcut123, hiff, her2,
    forall_mem_of_isMaxStemTarget_iff_minVertexCutCard_erase_lt.mpr (by rw [her2, hcut123]; decide),
    by rwa [show ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} by decide],
    by rwa [show ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} by decide],
    fun h ↦ absurd (h {2, 3} ((hiff {2, 3}).mpr (.inr rfl))) (by decide),
    fun h ↦ absurd (h {1, 2} ((hiff {1, 2}).mpr (.inl rfl))) (by decide)⟩

/-- **Non-trivial matroid augmentation witness on `treeFinFour`**: from `L' = {0, 2}`, between
`A = {1}` (`#A = 1`) and `B = {2, 3}` (`#B = 2`), inserting `3` fails and inserting `2` succeeds. -/
theorem treeFinFour_nontrivial_augmentation :
    HasDisjointStemsTo treeFinFour {0, 2} {1} ∧ HasDisjointStemsTo treeFinFour {0, 2} {2, 3} ∧
      ¬HasDisjointStemsTo treeFinFour {0, 2} (insert 3 {1}) ∧
      HasDisjointStemsTo treeFinFour {0, 2} (insert 2 {1}) := by
  obtain ⟨-, -, hcut13, -, -, -⟩ := treeFinFour_ranks_zero_two
  obtain ⟨h12, h23⟩ := treeFinFour_hasDisjointStems_bases
  refine ⟨h12.subset (by decide), h23, ?_,
    by simpa only [show (insert 2 {1} : Finset (Fin 4)) = {1, 2} by decide] using h12⟩
  rw [show (insert 3 {1} : Finset (Fin 4)) = {1, 3} by decide,
    hasDisjointStemsTo_iff_minVertexCutCard_eq, hcut13]; decide

/-- For `L' = {0, 2}` and `S'' = {2, 3}` in `treeFinFour`, `{2, 3}` is the unique maximum
stem-target subset. -/
theorem treeFinFour_isMaxStemTarget_zero_two_two_three_iff (M : Finset (Fin 4)) :
    IsMaxStemTarget treeFinFour {0, 2} {2, 3} M ↔ M = {2, 3} := by
  obtain ⟨-, -, -, -, -, hmax23⟩ := treeFinFour_ranks_zero_two
  refine ⟨fun hM ↦ eq_of_subset_of_card_le hM.subset (by rw [hM.card_eq, hmax23]; decide), ?_⟩
  rintro rfl; exact ⟨Subset.rfl, treeFinFour_hasDisjointStems_bases.2, by rw [hmax23]; decide⟩

/-- **Unique maximum stem-target and full-coverage witness on `treeFinFour`**: for `L' = {0, 2}` and
`S'' = {2, 3}`, `maxStemTargetCard` and `minVertexCutCard` equal `2 = #{2, 3}`, and `{2, 3}` is the
unique maximum stem-target subset of `{2, 3}`. -/
private theorem treeFinFour_unique_maxStemTarget_witness :
    maxStemTargetCard treeFinFour {0, 2} {2, 3} = 2 ∧
      minVertexCutCard treeFinFour {0, 2} {2, 3} = 2 ∧
      (∀ M, IsMaxStemTarget treeFinFour {0, 2} {2, 3} M ↔ M = {2, 3}) ∧
      (∃! M, IsMaxStemTarget treeFinFour {0, 2} {2, 3} M) := by
  obtain ⟨-, -, -, hcut23, -, hmax23⟩ := treeFinFour_ranks_zero_two
  let hiff := treeFinFour_isMaxStemTarget_zero_two_two_three_iff
  exact ⟨hmax23, hcut23, hiff, ⟨{2, 3}, (hiff {2, 3}).mpr rfl, fun M ↦ (hiff M).mp⟩⟩

end Fin4Witnesses

end PaperLib.Digraph
