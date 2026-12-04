module

public import PaperLib.Combinatorics.GraphMinor.OCPTreewidth

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Tame OCP Tree Decompositions, Rooted Subtrees, and Tame OCP Treewidth

This module introduces *tame odd-cycle-packing (OCP) tree decompositions*
(`SimpleGraph.IsTameOCPTreeDecomposition`), the corresponding width parameter *tame OCP treewidth*
(`SimpleGraph.tameOCPTreewidth`), and *rooted OCP tree decompositions*
(`SimpleGraph.RootedOCPTreeDecomposition`) with a rooted subtree, parent-child, and bag-separation
API on canonical `SimpleGraph` carriers:

1. **Tame OCP tree decompositions (`SimpleGraph.IsTameOCPTreeDecomposition`)**: OCP tree
   decompositions `(T, β, α)` whose adhesions leave at most one non-apex vertex across every
   tree edge, `((β d ∩ β t) \ α d).encard ≤ 1`, with spanning-subgraph antitonicity, tree- and
   graph-isomorphism transport, and finite-cardinality extraction `.ncard_le_one`.
2. **Tame width and tame OCP treewidth (`SimpleGraph.IsTameOCPTreeDecompositionOfWidthLe`,
   `SimpleGraph.HasTameOCPTreewidthLe`, `SimpleGraph.tameOCPTreewidth`)**: width-`≤ k` tame
   OCP tree decompositions, finite-index reindexing, width monotonicity, subgraph monotonicity,
   isomorphism invariance, the trivial one-bag upper bound `tameOCPTreewidth ≤ oddCyclePackingNum`,
   and the fundamental inequality `G.ocpTreewidth ≤ G.tameOCPTreewidth`.
3. **Rooted OCP tree decompositions (`SimpleGraph.RootedOCPTreeDecomposition`)**: rooted index
   trees `(T, root, β, α, isOCPTD)` equipped with rooted subtrees `subtree d`, unique non-root
   parents `IsParent d t`, subtree union `subtreeUnion d`, the edge-separator theorem across
   parent-child adhesions, and equivalence of tameness with parent-child adhesion conditions.
4. **Concrete witnesses**: exact values `(cycleGraph 4).tameOCPTreewidth = 0` and
   `(cycleGraph 3).tameOCPTreewidth = 1`, together with a positive/negative separation witness on
   `Fin 2` exhibiting a valid `IsOCPTreeDecomposition` that fails tameness and a tame variant on
   the same underlying tree and bag family.

## Main declarations

* `SimpleGraph.IsTameOCPTreeDecomposition`, `SimpleGraph.isTameOCPTreeDecomposition_def`,
  `SimpleGraph.isTameOCPTreeDecomposition_iff`,
  `SimpleGraph.IsTameOCPTreeDecomposition.isOCPTreeDecomposition`,
  `SimpleGraph.IsTameOCPTreeDecomposition.ncard_le_one`,
  `SimpleGraph.IsTameOCPTreeDecomposition.anti`,
  `SimpleGraph.IsTameOCPTreeDecomposition.comap_treeIso`,
  `SimpleGraph.Iso.isTameOCPTreeDecomposition_iff`.
* `SimpleGraph.IsTameOCPTreeDecompositionOfWidthLe`,
  `SimpleGraph.HasTameOCPTreewidthLe`, `SimpleGraph.tameOCPTreewidth`,
  `SimpleGraph.ocpTreewidth_le_tameOCPTreewidth`.
* `SimpleGraph.RootedOCPTreeDecomposition`, `SimpleGraph.RootedOCPTreeDecomposition.subtree`,
  `SimpleGraph.RootedOCPTreeDecomposition.IsParent`,
  `SimpleGraph.RootedOCPTreeDecomposition.subtreeUnion`,
  `SimpleGraph.RootedOCPTreeDecomposition.IsTame`,
  `SimpleGraph.RootedOCPTreeDecomposition.reroot`.
* Concrete witnesses on `cycleGraph 4`, `cycleGraph 3`, and `Fin 2`.
-/

public section

namespace SimpleGraph

universe u v

section TameOCPTreeDecomposition

variable {V : Type u} {I : Type v} {W : Type*} {J : Type*}

/-- An OCP tree decomposition `(T, β, α)` of `G` is *tame* if for every tree edge `T.Adj d t`,
the non-apex adhesion `(β d ∩ β t) \ α d` has extended cardinality at most `1`. -/
def IsTameOCPTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I)
    (β α : I → Set V) : Prop :=
  G.IsOCPTreeDecomposition T β α ∧ ∀ ⦃d t : I⦄, T.Adj d t → ((β d ∩ β t) \ α d).encard ≤ 1

/-- Definitional expansion of `SimpleGraph.IsTameOCPTreeDecomposition`. -/
lemma isTameOCPTreeDecomposition_def (G : SimpleGraph V) (T : SimpleGraph I) (β α : I → Set V) :
    G.IsTameOCPTreeDecomposition T β α =
      (G.IsOCPTreeDecomposition T β α ∧
        ∀ ⦃d t : I⦄, T.Adj d t → ((β d ∩ β t) \ α d).encard ≤ 1) := by
  rfl

/-- Unfolding characterization of `SimpleGraph.IsTameOCPTreeDecomposition`. -/
lemma isTameOCPTreeDecomposition_iff {G : SimpleGraph V} {T : SimpleGraph I} {β α : I → Set V} :
    G.IsTameOCPTreeDecomposition T β α ↔
      G.IsOCPTreeDecomposition T β α ∧
        ∀ ⦃d t : I⦄, T.Adj d t → ((β d ∩ β t) \ α d).encard ≤ 1 := by
  rfl

/-- Underlying OCP tree decomposition of a tame OCP tree decomposition. -/
theorem IsTameOCPTreeDecomposition.isOCPTreeDecomposition {G : SimpleGraph V}
    {T : SimpleGraph I} {β α : I → Set V} (h : G.IsTameOCPTreeDecomposition T β α) :
    G.IsOCPTreeDecomposition T β α :=
  h.1

/-- Non-apex adhesion bound in extended cardinality along any tree edge. -/
theorem IsTameOCPTreeDecomposition.encard_le_one {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} (h : G.IsTameOCPTreeDecomposition T β α) {d t : I} (hadj : T.Adj d t) :
    ((β d ∩ β t) \ α d).encard ≤ 1 :=
  h.2 hadj

/-- Every non-apex adhesion across a tree edge of a tame OCP tree decomposition is a subsingleton.
-/
theorem IsTameOCPTreeDecomposition.subsingleton {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} (h : G.IsTameOCPTreeDecomposition T β α) {d t : I} (hadj : T.Adj d t) :
    ((β d ∩ β t) \ α d).Subsingleton :=
  Set.encard_le_one_iff_subsingleton.mp (h.2 hadj)

/-- Every non-apex adhesion across a tree edge of a tame OCP tree decomposition is finite. -/
theorem IsTameOCPTreeDecomposition.finite {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} (h : G.IsTameOCPTreeDecomposition T β α) {d t : I} (hadj : T.Adj d t) :
    ((β d ∩ β t) \ α d).Finite :=
  (h.subsingleton hadj).finite

/-- Non-apex adhesion bound in natural-number cardinality along any tree edge. -/
theorem IsTameOCPTreeDecomposition.ncard_le_one {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} (h : G.IsTameOCPTreeDecomposition T β α) {d t : I} (hadj : T.Adj d t) :
    ((β d ∩ β t) \ α d).ncard ≤ 1 := by
  have hfin : ((β d ∩ β t) \ α d).Finite := h.finite hadj
  have hle : ((β d ∩ β t) \ α d).encard ≤ 1 := h.encard_le_one hadj
  rw [← hfin.cast_ncard_eq] at hle
  exact_mod_cast hle

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsTameOCPTreeDecomposition`. -/
theorem IsTameOCPTreeDecomposition.anti {G₁ G₂ : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} (hle : G₁ ≤ G₂) (h : G₂.IsTameOCPTreeDecomposition T β α) :
    G₁.IsTameOCPTreeDecomposition T β α :=
  ⟨h.1.anti hle, h.2⟩

/-- Reindexing the index tree of a tame OCP tree decomposition along `e : T' ≃g T`. -/
theorem IsTameOCPTreeDecomposition.comap_treeIso {G : SimpleGraph V} {T : SimpleGraph I}
    {T' : SimpleGraph J} {β α : I → Set V} (h : G.IsTameOCPTreeDecomposition T β α)
    (e : T' ≃g T) : G.IsTameOCPTreeDecomposition T' (β ∘ e) (α ∘ e) :=
  ⟨h.1.comap_treeIso e, fun _ _ hadj ↦ h.2 (e.map_rel_iff.mpr hadj)⟩

/-- Graph isomorphism transport for `SimpleGraph.IsTameOCPTreeDecomposition`. -/
theorem Iso.isTameOCPTreeDecomposition_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {T : SimpleGraph I} {β α : I → Set V} :
    G.IsTameOCPTreeDecomposition T β α ↔
      H.IsTameOCPTreeDecomposition T (fun t ↦ e '' β t) (fun t ↦ e '' α t) := by
  simp only [SimpleGraph.isTameOCPTreeDecomposition_iff, e.isOCPTreeDecomposition_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun d t ↦ forall_congr' fun _ ↦ ?_
  have himg : (e '' β d ∩ e '' β t) \ e '' α d = e '' ((β d ∩ β t) \ α d) := by
    rw [← Set.image_inter e.injective, ← Set.image_sdiff e.injective]
  rw [himg, e.injective.encard_image]

end TameOCPTreeDecomposition

section TameOCPWidthAndTreewidth

variable {V : Type u} {I : Type v} {W : Type*} {J : Type*}

/-- A tame OCP tree decomposition `(T, β, α)` *has width at most `k`* if it is tame, has
adhesion at most `k`, and every bag `t` has finite apex set `α t` with `|α t| + m ≤ k` for every
odd cycle packing of size `m` in `G[β t \ α t]`. -/
def IsTameOCPTreeDecompositionOfWidthLe (G : SimpleGraph V) (T : SimpleGraph I)
    (β α : I → Set V) (k : ℕ) : Prop :=
  G.IsTameOCPTreeDecomposition T β α ∧ HasAdhesionLe T β k ∧
    ∀ t : I, (α t).Finite ∧
      ∀ m : ℕ, (G.induce (β t \ α t)).HasOddCyclePacking m → (α t).ncard + m ≤ k

/-- Definitional expansion of `SimpleGraph.IsTameOCPTreeDecompositionOfWidthLe`. -/
lemma isTameOCPTreeDecompositionOfWidthLe_def (G : SimpleGraph V) (T : SimpleGraph I)
    (β α : I → Set V) (k : ℕ) :
    G.IsTameOCPTreeDecompositionOfWidthLe T β α k =
      (G.IsTameOCPTreeDecomposition T β α ∧ HasAdhesionLe T β k ∧
        ∀ t : I, (α t).Finite ∧
          ∀ m : ℕ, (G.induce (β t \ α t)).HasOddCyclePacking m → (α t).ncard + m ≤ k) := by
  rfl

/-- Unfolding characterization of `SimpleGraph.IsTameOCPTreeDecompositionOfWidthLe`. -/
lemma isTameOCPTreeDecompositionOfWidthLe_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k : ℕ} :
    G.IsTameOCPTreeDecompositionOfWidthLe T β α k ↔
      G.IsTameOCPTreeDecomposition T β α ∧ HasAdhesionLe T β k ∧
        ∀ t : I, (α t).Finite ∧
          ∀ m : ℕ, (G.induce (β t \ α t)).HasOddCyclePacking m → (α t).ncard + m ≤ k := by
  rfl

/-- Characterization of `SimpleGraph.IsTameOCPTreeDecompositionOfWidthLe` via
`IsOCPTreeDecompositionOfWidthLe` and the non-apex adhesion bound. -/
theorem isTameOCPTreeDecompositionOfWidthLe_iff_isOCPTreeDecompositionOfWidthLe
    {G : SimpleGraph V} {T : SimpleGraph I} {β α : I → Set V} {k : ℕ} :
    G.IsTameOCPTreeDecompositionOfWidthLe T β α k ↔
      G.IsOCPTreeDecompositionOfWidthLe T β α k ∧
        ∀ ⦃d t : I⦄, T.Adj d t → ((β d ∩ β t) \ α d).encard ≤ 1 := by
  simp only [isTameOCPTreeDecompositionOfWidthLe_iff, isTameOCPTreeDecomposition_iff,
    isOCPTreeDecompositionOfWidthLe_iff]
  tauto

/-- Finite-graph characterization of `SimpleGraph.IsTameOCPTreeDecompositionOfWidthLe` via
`oddCyclePackingNum`. -/
theorem isTameOCPTreeDecompositionOfWidthLe_iff_oddCyclePackingNum [Finite V] (G : SimpleGraph V)
    (T : SimpleGraph I) (β α : I → Set V) (k : ℕ) :
    G.IsTameOCPTreeDecompositionOfWidthLe T β α k ↔
      G.IsTameOCPTreeDecomposition T β α ∧ HasAdhesionLe T β k ∧
        ∀ t : I, (α t).Finite ∧
          (α t).ncard + (G.induce (β t \ α t)).oddCyclePackingNum ≤ k := by
  simp only [isTameOCPTreeDecompositionOfWidthLe_iff,
    forall_hasOddCyclePacking_le_iff_oddCyclePackingNum]

/-- Underlying tame OCP tree decomposition of a width-`≤ k` tame OCP tree decomposition. -/
theorem IsTameOCPTreeDecompositionOfWidthLe.isTameOCPTreeDecomposition {G : SimpleGraph V}
    {T : SimpleGraph I} {β α : I → Set V} {k : ℕ}
    (h : G.IsTameOCPTreeDecompositionOfWidthLe T β α k) :
    G.IsTameOCPTreeDecomposition T β α :=
  h.1

/-- Underlying width-`≤ k` OCP tree decomposition (forgetting tameness). -/
theorem IsTameOCPTreeDecompositionOfWidthLe.isOCPTreeDecompositionOfWidthLe {G : SimpleGraph V}
    {T : SimpleGraph I} {β α : I → Set V} {k : ℕ}
    (h : G.IsTameOCPTreeDecompositionOfWidthLe T β α k) :
    G.IsOCPTreeDecompositionOfWidthLe T β α k :=
  ⟨h.1.1, h.2⟩

/-- Width monotonicity of `SimpleGraph.IsTameOCPTreeDecompositionOfWidthLe`. -/
theorem IsTameOCPTreeDecompositionOfWidthLe.mono {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k m : ℕ} (h : G.IsTameOCPTreeDecompositionOfWidthLe T β α k)
    (hkm : k ≤ m) : G.IsTameOCPTreeDecompositionOfWidthLe T β α m :=
  isTameOCPTreeDecompositionOfWidthLe_iff_isOCPTreeDecompositionOfWidthLe.mpr
    ⟨h.isOCPTreeDecompositionOfWidthLe.mono hkm, h.1.2⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsTameOCPTreeDecompositionOfWidthLe`. -/
theorem IsTameOCPTreeDecompositionOfWidthLe.anti {G₁ G₂ : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.IsTameOCPTreeDecompositionOfWidthLe T β α k) :
    G₁.IsTameOCPTreeDecompositionOfWidthLe T β α k :=
  isTameOCPTreeDecompositionOfWidthLe_iff_isOCPTreeDecompositionOfWidthLe.mpr
    ⟨h.isOCPTreeDecompositionOfWidthLe.anti hle, h.1.2⟩

/-- Reindexing a width-`≤ k` tame OCP tree decomposition along `e : T' ≃g T`. -/
theorem IsTameOCPTreeDecompositionOfWidthLe.comap_treeIso {G : SimpleGraph V} {T : SimpleGraph I}
    {T' : SimpleGraph J} {β α : I → Set V} {k : ℕ}
    (h : G.IsTameOCPTreeDecompositionOfWidthLe T β α k) (e : T' ≃g T) :
    G.IsTameOCPTreeDecompositionOfWidthLe T' (β ∘ e) (α ∘ e) k :=
  ⟨h.1.comap_treeIso e, fun _ _ hadj ↦ h.2.1 (e.map_rel_iff.mpr hadj), fun t ↦ h.2.2 (e t)⟩

/-- `G` *has tame OCP treewidth at most `k`* if it admits a width-`≤ k` tame OCP tree
decomposition on `Fin n` for some `n : ℕ`. -/
def HasTameOCPTreewidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β α : Fin n → Set V),
    G.IsTameOCPTreeDecompositionOfWidthLe T β α k

/-- Definitional expansion of `SimpleGraph.HasTameOCPTreewidthLe`. -/
lemma hasTameOCPTreewidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasTameOCPTreewidthLe k =
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β α : Fin n → Set V),
        G.IsTameOCPTreeDecompositionOfWidthLe T β α k := by
  rfl

/-- Unfolding characterization of `SimpleGraph.HasTameOCPTreewidthLe`. -/
lemma hasTameOCPTreewidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasTameOCPTreewidthLe k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (β α : Fin n → Set V),
        G.IsTameOCPTreeDecompositionOfWidthLe T β α k := by
  rfl

/-- Dropping tameness yields an ordinary OCP tree decomposition bound `G.HasOCPTreewidthLe k`. -/
theorem HasTameOCPTreewidthLe.hasOCPTreewidthLe {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTameOCPTreewidthLe k) : G.HasOCPTreewidthLe k :=
  let ⟨n, T, β, α, hD⟩ := h
  ⟨n, T, β, α, hD.isOCPTreeDecompositionOfWidthLe⟩

/-- Any width-`≤ k` tame OCP tree decomposition on a finite index type witnesses
`G.HasTameOCPTreewidthLe k`. -/
theorem HasTameOCPTreewidthLe.of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {β α : I → Set V} {k : ℕ} (h : G.IsTameOCPTreeDecompositionOfWidthLe T β α k) :
    G.HasTameOCPTreewidthLe k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I, T.comap e, β ∘ e, α ∘ e,
    h.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }⟩

/-- Width monotonicity of `SimpleGraph.HasTameOCPTreewidthLe`. -/
theorem HasTameOCPTreewidthLe.mono {G : SimpleGraph V} {k m : ℕ} (h : G.HasTameOCPTreewidthLe k)
    (hkm : k ≤ m) : G.HasTameOCPTreewidthLe m :=
  let ⟨n, T, β, α, hD⟩ := h
  ⟨n, T, β, α, hD.mono hkm⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasTameOCPTreewidthLe`. -/
theorem HasTameOCPTreewidthLe.anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {k : ℕ}
    (h : G₂.HasTameOCPTreewidthLe k) : G₁.HasTameOCPTreewidthLe k :=
  let ⟨n, T, β, α, hD⟩ := h
  ⟨n, T, β, α, hD.anti hle⟩

private lemma Iso.hasTameOCPTreewidthLe_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : G.HasTameOCPTreewidthLe k) : H.HasTameOCPTreewidthLe k := by
  rcases h with ⟨n, T, β, α, hD⟩
  have hW : H.IsOCPTreeDecompositionOfWidthLe T (fun t ↦ e '' β t) (fun t ↦ e '' α t) k := by
    refine ⟨(e.isOCPTreeDecomposition_iff).mp hD.1.1, fun s t hadj ↦ ?_, fun t ↦ ?_⟩
    · have hinter : (e '' β s) ∩ (e '' β t) = e '' (β s ∩ β t) :=
        (Set.image_inter e.injective).symm
      rw [hinter]
      exact ⟨(hD.isOCPTreeDecompositionOfWidthLe.hasAdhesionLe hadj).1.image e,
        (Set.ncard_image_of_injective _ e.injective).symm ▸
          (hD.isOCPTreeDecompositionOfWidthLe.hasAdhesionLe hadj).2⟩
    · refine ⟨(hD.isOCPTreeDecompositionOfWidthLe.finite_apex t).image e, fun m hm ↦ ?_⟩
      have hdiff : (e '' β t) \ (e '' α t) = e '' (β t \ α t) :=
        (Set.image_sdiff e.injective _ _).symm
      have he_sub : (G.induce (β t \ α t)) ≃g (H.induce ((e '' β t) \ (e '' α t))) :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨e x.1, hdiff ▸ ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦
                ⟨e.symm y.1, by
                  have hy : y.1 ∈ e '' (β t \ α t) := hdiff ▸ y.2
                  rcases hy with ⟨x, hx, hxy⟩
                  simpa [← hxy] using hx⟩
              left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
              right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
          map_rel_iff' := fun {x₁ x₂} ↦ e.map_rel_iff }
      rw [Set.ncard_image_of_injective _ e.injective]
      exact hD.isOCPTreeDecompositionOfWidthLe.apex_add_packing_le t
        ((he_sub.hasOddCyclePacking_iff).mpr hm)
  exact ⟨n, T, fun t ↦ e '' β t, fun t ↦ e '' α t,
    isTameOCPTreeDecompositionOfWidthLe_iff_isOCPTreeDecompositionOfWidthLe.mpr
      ⟨hW, ((e.isTameOCPTreeDecomposition_iff).mp hD.1).2⟩⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasTameOCPTreewidthLe`. -/
theorem Iso.hasTameOCPTreewidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasTameOCPTreewidthLe k ↔ H.HasTameOCPTreewidthLe k :=
  ⟨e.hasTameOCPTreewidthLe_imp, e.symm.hasTameOCPTreewidthLe_imp⟩

/-- The trivial one-bag OCP tree decomposition is tame (vacuously, as `⊥ : SimpleGraph (Fin 1)`
has no edges). -/
theorem isTameOCPTreeDecomposition_trivial (G : SimpleGraph V) :
    G.IsTameOCPTreeDecomposition (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ Set.univ) (fun _ ↦ ∅) :=
  ⟨G.isOCPTreeDecomposition_trivial, fun _ _ hadj ↦ False.elim hadj⟩

/-- Every finite simple graph `G` satisfies `G.HasTameOCPTreewidthLe G.oddCyclePackingNum` via the
trivial one-bag decomposition. -/
theorem hasTameOCPTreewidthLe_oddCyclePackingNum [Finite V] (G : SimpleGraph V) :
    G.HasTameOCPTreewidthLe G.oddCyclePackingNum := by
  refine ⟨1, ⊥, fun _ ↦ Set.univ, fun _ ↦ ∅,
    isTameOCPTreeDecompositionOfWidthLe_iff_isOCPTreeDecompositionOfWidthLe.mpr ⟨?_, fun _ _ h ↦
      False.elim h⟩⟩
  refine ⟨G.isOCPTreeDecomposition_trivial, fun _ _ h ↦ False.elim h, fun _ ↦
    ⟨Set.finite_empty, fun m hm ↦ ?_⟩⟩
  let e : G.induce (Set.univ \ (∅ : Set V)) ≃g G :=
    { toEquiv :=
        { toFun := fun x ↦ x.1
          invFun := fun v ↦ ⟨v, ⟨trivial, id⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  simpa using G.le_oddCyclePackingNum ((e.hasOddCyclePacking_iff).mp hm)

/-- The *tame OCP treewidth* `G.tameOCPTreewidth` of a finite simple graph `G` is the minimum
`k : ℕ` for which `G.HasTameOCPTreewidthLe k` holds. -/
noncomputable def tameOCPTreewidth [Finite V] (G : SimpleGraph V) : ℕ :=
  let _ := ‹Finite V›
  sInf {k : ℕ | G.HasTameOCPTreewidthLe k}

/-- Definitional expansion of `SimpleGraph.tameOCPTreewidth`. -/
lemma tameOCPTreewidth_def [Finite V] (G : SimpleGraph V) :
    G.tameOCPTreewidth = sInf {k : ℕ | G.HasTameOCPTreewidthLe k} := by
  rfl

/-- Every finite simple graph attains a width-`≤ G.tameOCPTreewidth` tame OCP tree decomposition.
-/
theorem hasTameOCPTreewidthLe_tameOCPTreewidth [Finite V] (G : SimpleGraph V) :
    G.HasTameOCPTreewidthLe G.tameOCPTreewidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasTameOCPTreewidthLe k})
    ⟨G.oddCyclePackingNum, G.hasTameOCPTreewidthLe_oddCyclePackingNum⟩

/-- Characterization of `G.tameOCPTreewidth ≤ k` on a finite vertex type. -/
@[simp, grind =]
theorem tameOCPTreewidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.tameOCPTreewidth ≤ k ↔ G.HasTameOCPTreewidthLe k :=
  ⟨G.hasTameOCPTreewidthLe_tameOCPTreewidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- The tame OCP treewidth of a finite graph is bounded above by its odd cycle packing number. -/
theorem tameOCPTreewidth_le_oddCyclePackingNum [Finite V] (G : SimpleGraph V) :
    G.tameOCPTreewidth ≤ G.oddCyclePackingNum :=
  tameOCPTreewidth_le_iff.mpr G.hasTameOCPTreewidthLe_oddCyclePackingNum

/-- The tame OCP treewidth of a finite graph is bounded above by `Nat.card V`. -/
theorem tameOCPTreewidth_le_natCard [Finite V] (G : SimpleGraph V) :
    G.tameOCPTreewidth ≤ Nat.card V := by
  have h1 : G.tameOCPTreewidth ≤ G.oddCyclePackingNum := G.tameOCPTreewidth_le_oddCyclePackingNum
  have h2 : 3 * G.oddCyclePackingNum ≤ Nat.card V := G.three_mul_oddCyclePackingNum_le_card
  omega

/-- Spanning-subgraph monotonicity of `SimpleGraph.tameOCPTreewidth`. -/
theorem tameOCPTreewidth_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.tameOCPTreewidth ≤ G₂.tameOCPTreewidth :=
  tameOCPTreewidth_le_iff.mpr (G₂.hasTameOCPTreewidthLe_tameOCPTreewidth.anti hle)

/-- Graph isomorphism invariance of `SimpleGraph.tameOCPTreewidth`. -/
theorem Iso.tameOCPTreewidth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.tameOCPTreewidth = H.tameOCPTreewidth :=
  le_antisymm
    (tameOCPTreewidth_le_iff.mpr
      ((e.hasTameOCPTreewidthLe_iff).mpr H.hasTameOCPTreewidthLe_tameOCPTreewidth))
    (tameOCPTreewidth_le_iff.mpr
      ((e.hasTameOCPTreewidthLe_iff).mp G.hasTameOCPTreewidthLe_tameOCPTreewidth))

/-- Every finite graph satisfies `G.ocpTreewidth ≤ G.tameOCPTreewidth`. -/
theorem ocpTreewidth_le_tameOCPTreewidth [Finite V] (G : SimpleGraph V) :
    G.ocpTreewidth ≤ G.tameOCPTreewidth :=
  ocpTreewidth_le_iff.mpr G.hasTameOCPTreewidthLe_tameOCPTreewidth.hasOCPTreewidthLe

end TameOCPWidthAndTreewidth

section RootedOCPTreeDecomposition

variable {V : Type u} {I : Type v} {W : Type*} {J : Type*}

/-- A *rooted OCP tree decomposition* of `G` bundles an index tree `T`, a distinguished root
node `root : I`, bag sets `β`, apex sets `α`, and a proof `isOCPTD` that `(T, β, α)` is an OCP
tree decomposition of `G`. -/
structure RootedOCPTreeDecomposition (G : SimpleGraph V) (I : Type*) where
  /-- The underlying index tree. -/
  T : SimpleGraph I
  /-- The distinguished root node of the index tree. -/
  root : I
  /-- The bag family assigning a vertex set to each tree node. -/
  β : I → Set V
  /-- The apex set family assigning a subset of `β t` to each tree node. -/
  α : I → Set V
  /-- Proof that `(T, β, α)` is an OCP tree decomposition of `G`. -/
  isOCPTD : G.IsOCPTreeDecomposition T β α

namespace RootedOCPTreeDecomposition

/-- Extensionality for `SimpleGraph.RootedOCPTreeDecomposition`. -/
@[ext] theorem ext {G : SimpleGraph V} {D₁ D₂ : RootedOCPTreeDecomposition G I}
    (hT : D₁.T = D₂.T) (hr : D₁.root = D₂.root) (hβ : D₁.β = D₂.β) (hα : D₁.α = D₂.α) :
    D₁ = D₂ := by
  cases D₁; cases D₂; simp only at hT hr hβ hα; subst hT; subst hr; subst hβ; subst hα; rfl

/-- The underlying index graph `D.T` is a tree. -/
theorem isTree {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) : D.T.IsTree :=
  D.isOCPTD.isTreeDecomposition.isTree

/-- Underlying tree decomposition of a rooted OCP tree decomposition. -/
theorem isTreeDecomposition {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) :
    G.IsTreeDecomposition D.T D.β :=
  D.isOCPTD.isTreeDecomposition

/-- Every apex set `D.α t` is contained in `D.β t`. -/
theorem apex_subset {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (t : I) :
    D.α t ⊆ D.β t :=
  D.isOCPTD.apex_subset t

/-- The rooted subtree `D.subtree d` consists of all nodes `t : I` whose unique simple path from
`D.root` passes through `d`. -/
def subtree {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d : I) : Set I :=
  {t : I | ∀ p : D.T.Walk D.root t, p.IsPath → d ∈ p.support}

/-- Definitional expansion of `RootedOCPTreeDecomposition.subtree`. -/
lemma subtree_def {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d : I) :
    D.subtree d = {t : I | ∀ p : D.T.Walk D.root t, p.IsPath → d ∈ p.support} := by
  rfl

/-- Membership characterization for `RootedOCPTreeDecomposition.subtree`. -/
lemma mem_subtree_iff {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d t : I} :
    t ∈ D.subtree d ↔ ∀ p : D.T.Walk D.root t, p.IsPath → d ∈ p.support := by
  rfl

/-- Existential characterization of `t ∈ D.subtree d`. -/
theorem mem_subtree_iff_exists {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I}
    {d t : I} : t ∈ D.subtree d ↔ ∃ p : D.T.Walk D.root t, p.IsPath ∧ d ∈ p.support := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hdp⟩ q hq ↦ ?_⟩
  · obtain ⟨p, hp, -⟩ := D.isTree.existsUnique_path D.root t
    exact ⟨p, hp, h p hp⟩
  · rw [(D.isTree.existsUnique_path D.root t).unique hq hp]
    exact hdp

/-- Every node belongs to its own rooted subtree. -/
theorem mem_subtree_self {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d : I) :
    d ∈ D.subtree d := fun p _ ↦ p.end_mem_support

/-- The rooted subtree of the root equals `Set.univ`. -/
@[simp]
theorem subtree_root {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) :
    D.subtree D.root = Set.univ := by
  ext t; simp only [mem_subtree_iff, Set.mem_univ, iff_true]
  intro p _; exact p.start_mem_support

/-- Transitivity of the rooted subtree relation: if `u ∈ D.subtree d` and `t ∈ D.subtree u`, then
`t ∈ D.subtree d`. -/
theorem subtree_trans {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d u t : I}
    (hdu : u ∈ D.subtree d) (hut : t ∈ D.subtree u) : t ∈ D.subtree d := by
  classical
  intro p hp
  have hu : u ∈ p.support := hut p hp
  have hd : d ∈ (p.takeUntil u hu).support := hdu (p.takeUntil u hu) (hp.takeUntil hu)
  exact p.support_takeUntil_subset_support hu hd

/-- Antisymmetry of the rooted subtree relation. -/
theorem subtree_antisymm {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d u : I}
    (hdu : u ∈ D.subtree d) (hud : d ∈ D.subtree u) : d = u := by
  classical
  by_contra hne
  obtain ⟨p, hp, -⟩ := D.isTree.existsUnique_path D.root u
  obtain ⟨q, hq, -⟩ := D.isTree.existsUnique_path D.root d
  have hd_p : d ∈ p.support := hdu p hp
  have hu_q : u ∈ q.support := hud q hq
  have hp_eq : p.takeUntil d hd_p = q :=
    (D.isTree.existsUnique_path D.root d).unique (hp.takeUntil hd_p) hq
  have hq_eq : q.takeUntil u hu_q = p :=
    (D.isTree.existsUnique_path D.root u).unique (hq.takeUntil hu_q) hp
  have hp_len_raw := congrArg Walk.length (p.take_spec hd_p)
  have hq_len_raw := congrArg Walk.length (q.take_spec hu_q)
  rw [Walk.length_append, hp_eq] at hp_len_raw
  rw [Walk.length_append, hq_eq] at hq_len_raw
  have hpos1 : 0 < (p.dropUntil d hd_p).length :=
    Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
  have hpos2 : 0 < (q.dropUntil u hu_q).length :=
    Nat.pos_of_ne_zero fun h0 ↦ Ne.symm hne (Walk.eq_of_length_eq_zero h0)
  omega

private lemma mem_takeUntil_of_mem_dropUntil {G' : SimpleGraph I} [DecidableEq I] {r t d z : I}
    {p : G'.Walk r t} (hp : p.IsPath) (hd : d ∈ p.support)
    (hz : z ∈ (p.dropUntil d hd).support) :
    d ∈ (p.takeUntil z (p.support_dropUntil_subset_support hd hz)).support := by
  have hz_p : z ∈ p.support := p.support_dropUntil_subset_support hd hz
  let p₁ := p.takeUntil d hd
  let p₂ := p.dropUntil d hd
  let q₁ := p.takeUntil z hz_p
  let q₂ := p.dropUntil z hz_p
  have hspec_d : p₁.append p₂ = p := p.take_spec hd
  have hspec_z : q₁.append q₂ = p := p.take_spec hz_p
  obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hlen_z : q₁.length ≤ p.length := by
    have h := congrArg Walk.length hspec_z; rw [Walk.length_append] at h; omega
  have hp_d : p.getVert p₁.length = d := by
    rw [← hspec_d, Walk.getVert_append]
    simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero]
  have hp_z1 : p.getVert (p₁.length + j) = z := by
    rw [← hspec_d, Walk.getVert_append]
    have hnot : ¬ (p₁.length + j < p₁.length) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    exact hj_eq
  have hp_z2 : p.getVert q₁.length = z := by
    rw [← hspec_z, Walk.getVert_append]
    simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero]
  have hlen_dj : p₁.length + j ≤ p.length := by
    have hj_le' : j ≤ p₂.length := hj_le
    have h := congrArg Walk.length hspec_d; rw [Walk.length_append] at h; omega
  have hidx_eq : q₁.length = p₁.length + j :=
    hp.getVert_injOn hlen_z hlen_dj (hp_z2.trans hp_z1.symm)
  have hle_q : p₁.length ≤ q₁.length := by omega
  have hq_d : q₁.getVert p₁.length = d := by
    by_cases hlt : p₁.length < q₁.length
    · have := Walk.getVert_append q₁ q₂ p₁.length
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt hnot), hspec_z] at this
      exact this.symm.trans hp_d
    · have heq : p₁.length = q₁.length := by omega
      rw [heq, Walk.getVert_length]
      rw [heq] at hp_d
      exact (hp_d.symm.trans hp_z2).symm
  have hmem : q₁.getVert p₁.length ∈ q₁.support := Walk.getVert_mem_support q₁ p₁.length
  rw [hq_d] at hmem
  exact hmem

/-- Every rooted subtree `D.subtree d` induces a connected subgraph of `D.T`. -/
theorem subtree_induce_connected {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I)
    (d : I) : (D.T.induce (D.subtree d)).Connected := by
  classical
  rw [connected_iff]
  have to_d : ∀ t (ht : t ∈ D.subtree d),
      (D.T.induce (D.subtree d)).Reachable ⟨d, D.mem_subtree_self d⟩ ⟨t, ht⟩ := by
    intro t ht
    obtain ⟨p, hp, -⟩ := D.isTree.existsUnique_path D.root t
    have hd : d ∈ p.support := ht p hp
    let r := p.dropUntil d hd
    have hr_sub : ∀ z ∈ r.support, z ∈ D.subtree d := by
      intro z hz
      have hz_p : z ∈ p.support := p.support_dropUntil_subset_support hd hz
      exact mem_subtree_iff_exists.mpr ⟨p.takeUntil z hz_p, hp.takeUntil hz_p,
        mem_takeUntil_of_mem_dropUntil hp hd hz⟩
    exact ⟨r.induce (D.subtree d) hr_sub⟩
  refine ⟨fun a b ↦ (to_d a.1 a.2).symm.trans (to_d b.1 b.2), ⟨⟨d, D.mem_subtree_self d⟩⟩⟩

/-- Every rooted subtree `D.subtree d` induces a preconnected subgraph of `D.T`. -/
theorem subtree_induce_preconnected {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I)
    (d : I) : (D.T.induce (D.subtree d)).Preconnected :=
  (D.subtree_induce_connected d).preconnected

/-- Every rooted subtree `D.subtree d` induces a tree in `D.T`. -/
theorem isTree_induce_subtree {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d : I) :
    (D.T.induce (D.subtree d)).IsTree :=
  ⟨D.subtree_induce_connected d, D.isTree.isAcyclic.induce _⟩

/-- `d` is the *parent* of `t` in `D` if `D.T.Adj d t` and `t` lies in the rooted subtree of `d`.
-/
def IsParent {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d t : I) : Prop :=
  D.T.Adj d t ∧ t ∈ D.subtree d

/-- Definitional expansion of `RootedOCPTreeDecomposition.IsParent`. -/
lemma isParent_def {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d t : I) :
    D.IsParent d t = (D.T.Adj d t ∧ t ∈ D.subtree d) := by
  rfl

/-- Characterization of `RootedOCPTreeDecomposition.IsParent`. -/
lemma isParent_iff {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d t : I} :
    D.IsParent d t ↔ D.T.Adj d t ∧ t ∈ D.subtree d := by
  rfl

theorem IsParent.adj {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d t : I}
    (h : D.IsParent d t) : D.T.Adj d t :=
  h.1

theorem IsParent.ne {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d t : I}
    (h : D.IsParent d t) : d ≠ t :=
  h.1.ne

theorem IsParent.mem_subtree {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d t : I}
    (h : D.IsParent d t) : t ∈ D.subtree d :=
  h.2

/-- The root has no parent. -/
theorem not_isParent_root {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d : I) :
    ¬ D.IsParent d D.root := by
  intro h
  have hroot : d ∈ D.subtree D.root := by rw [D.subtree_root]; trivial
  exact h.ne (D.subtree_antisymm h.2 hroot)

/-- Parentship is asymmetric. -/
theorem IsParent.not_symm {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d t : I}
    (h : D.IsParent d t) : ¬ D.IsParent t d :=
  fun hsym ↦ h.ne (D.subtree_antisymm h.2 hsym.2)

/-- Every tree edge `{d, t}` is oriented from parent to child in one of the two directions. -/
theorem isParent_or_symm_of_adj {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I}
    {d t : I} (hadj : D.T.Adj d t) : D.IsParent d t ∨ D.IsParent t d := by
  classical
  obtain ⟨p, hp, -⟩ := D.isTree.existsUnique_path D.root d
  by_cases ht : t ∈ p.support
  · refine Or.inr ⟨hadj.symm, fun q hq ↦ ?_⟩
    rw [(D.isTree.existsUnique_path D.root d).unique hq hp]
    exact ht
  · refine Or.inl ⟨hadj, mem_subtree_iff_exists.mpr ⟨p.concat hadj, ?_, ?_⟩⟩
    · exact hp.concat ht hadj
    · simp [Walk.support_concat]

private lemma dropUntil_eq_toWalk_of_isParent {G : SimpleGraph V}
    {D : RootedOCPTreeDecomposition G I} [DecidableEq I] {d t : I} (h : D.IsParent d t)
    {p : D.T.Walk D.root t} (hp : p.IsPath) :
    p.dropUntil d (h.2 p hp) = h.1.toWalk := by
  have hpath_toWalk : h.1.toWalk.IsPath :=
    (Walk.IsPath.nil (G := D.T)).cons (by simp [h.ne])
  exact (D.isTree.existsUnique_path d t).unique (hp.dropUntil (h.2 p hp)) hpath_toWalk

/-- Any node `t` has at most one parent. -/
theorem IsParent.unique {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {d₁ d₂ t : I}
    (h₁ : D.IsParent d₁ t) (h₂ : D.IsParent d₂ t) : d₁ = d₂ := by
  classical
  obtain ⟨p, hp, -⟩ := D.isTree.existsUnique_path D.root t
  have hget : ∀ d : I, D.IsParent d t → d = p.getVert (p.length - 1) := by
    intro d hd
    have hdrop := dropUntil_eq_toWalk_of_isParent hd hp
    have hspec := p.take_spec (hd.2 p hp)
    have hlen : (p.takeUntil d (hd.2 p hp)).length + 1 = p.length := by
      have hlen_raw := congrArg Walk.length hspec
      rw [Walk.length_append, hdrop] at hlen_raw
      simpa using hlen_raw
    have hv := Walk.getVert_append (p.takeUntil d (hd.2 p hp)) (p.dropUntil d (hd.2 p hp))
      (p.length - 1)
    rw [hspec] at hv
    have hnot : ¬ (p.length - 1 < (p.takeUntil d (hd.2 p hp)).length) := by omega
    rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hnot), hdrop] at hv
    have hsub : p.length - 1 - (p.takeUntil d (hd.2 p hp)).length = 0 := by omega
    rw [hsub, Walk.getVert_zero] at hv
    exact hv.symm
  exact (hget d₁ h₁).trans (hget d₂ h₂).symm

/-- Every non-root node has a unique parent. -/
theorem existsUnique_isParent_of_ne_root {G : SimpleGraph V}
    (D : RootedOCPTreeDecomposition G I) {t : I} (ht : t ≠ D.root) :
    ∃! d : I, D.IsParent d t := by
  classical
  obtain ⟨p, hp, -⟩ := D.isTree.existsUnique_path D.root t
  have hnil : ¬ p.Nil := fun h ↦ ht (Walk.Nil.eq h).symm
  have hpen_mem : p.penultimate ∈ p.support := by
    cases p with
    | nil => exact (hnil .nil).elim
    | cons _ _ => exact Walk.getVert_mem_support _ _
  refine ⟨p.penultimate, ⟨p.adj_penultimate hnil, ?_⟩,
    fun d hd ↦ hd.unique ⟨p.adj_penultimate hnil, ?_⟩⟩
  · intro q hq
    rw [(D.isTree.existsUnique_path D.root t).unique hq hp]
    exact hpen_mem
  · intro q hq
    rw [(D.isTree.existsUnique_path D.root t).unique hq hp]
    exact hpen_mem

/-- Union of all bags inside the rooted subtree `D.subtree d`. -/
def subtreeUnion {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d : I) : Set V :=
  ⋃ t ∈ D.subtree d, D.β t

/-- Definitional expansion of `RootedOCPTreeDecomposition.subtreeUnion`. -/
lemma subtreeUnion_def {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (d : I) :
    D.subtreeUnion d = ⋃ t ∈ D.subtree d, D.β t := by
  rfl

/-- Membership characterization for `RootedOCPTreeDecomposition.subtreeUnion`. -/
lemma mem_subtreeUnion_iff {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I}
    {d : I} {v : V} : v ∈ D.subtreeUnion d ↔ ∃ t ∈ D.subtree d, v ∈ D.β t := by
  simp only [subtreeUnion, Set.mem_iUnion, exists_prop]

/-- The bag `D.β d` is contained in `D.subtreeUnion d`. -/
theorem bag_subset_subtreeUnion {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I)
    (d : I) : D.β d ⊆ D.subtreeUnion d :=
  fun _ hv ↦ mem_subtreeUnion_iff.mpr ⟨d, D.mem_subtree_self d, hv⟩

private lemma mem_subtree_of_adj_mem_subtree {G : SimpleGraph V}
    {D : RootedOCPTreeDecomposition G I} {d t a b : I} (hdt : D.IsParent d t)
    (ha : a ∈ D.subtree t) (hadj : D.T.Adj a b) (hb : b ∉ D.subtree t) :
    a = t ∧ b = d := by
  rcases isParent_or_symm_of_adj hadj with hab | hba
  · exact absurd (subtree_trans ha hab.2) hb
  · classical
    obtain ⟨p, hp, -⟩ := D.isTree.existsUnique_path D.root a
    have ht_p : t ∈ p.support := ha p hp
    have hdrop := dropUntil_eq_toWalk_of_isParent hba hp
    have hspec := p.take_spec (hba.2 p hp)
    rw [← hspec, hdrop, Walk.support_append] at ht_p
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_append, List.mem_singleton] at ht_p
    rcases ht_p with ht_take | rfl
    · exact absurd (mem_subtree_iff_exists.mpr
        ⟨p.takeUntil b (hba.2 p hp), hp.takeUntil _, ht_take⟩) hb
    · exact ⟨rfl, hba.unique hdt⟩

/-- **Rooted tree separator property**: if `d` is the parent of `t` and a vertex `v` appears in
some bag `D.β s` with `s ∈ D.subtree t` as well as some bag `D.β u` with `u ∉ D.subtree t`, then
`v ∈ D.β d ∩ D.β t`. -/
theorem mem_parent_bag_of_mem_subtree_of_notMem_subtree {G : SimpleGraph V}
    {D : RootedOCPTreeDecomposition G I} {d t s u : I} {v : V} (hdt : D.IsParent d t)
    (hs : s ∈ D.subtree t) (hu : u ∉ D.subtree t) (hvs : v ∈ D.β s) (hvu : v ∈ D.β u) :
    v ∈ D.β d ∩ D.β t := by
  obtain ⟨q⟩ := D.isTreeDecomposition.preconnected_fiber v ⟨s, hvs⟩ ⟨u, hvu⟩
  have haux : ∀ {x y : {i : I | v ∈ D.β i}} (w : (D.T.induce {i : I | v ∈ D.β i}).Walk x y),
      x.1 ∈ D.subtree t → y.1 ∉ D.subtree t → v ∈ D.β d ∩ D.β t := by
    intro x y w
    induction w with
    | nil => intro hx hy; exact absurd hx hy
    | @cons x z y hxz w' ih =>
      intro hx hy
      by_cases hz : z.1 ∈ D.subtree t
      · exact ih hz hy
      · obtain ⟨rfl, rfl⟩ := mem_subtree_of_adj_mem_subtree hdt hx hxz hz
        exact ⟨z.2, x.2⟩
  exact haux q hs hu

/-- Every vertex in `D.subtreeUnion t` that also appears in a bag outside `D.subtree t` lies in
the parent-child adhesion `D.β d ∩ D.β t`. -/
theorem subtreeUnion_inter_compl_subset_adhesion {G : SimpleGraph V}
    {D : RootedOCPTreeDecomposition G I} {d t : I} (hdt : D.IsParent d t) :
    D.subtreeUnion t ∩ (⋃ u ∈ (D.subtree t)ᶜ, D.β u) ⊆ D.β d ∩ D.β t := by
  intro v ⟨hsub, hcomp⟩
  rw [mem_subtreeUnion_iff] at hsub
  simp only [Set.mem_iUnion, exists_prop] at hcomp
  obtain ⟨s, hs, hvs⟩ := hsub
  obtain ⟨u, hu, hvu⟩ := hcomp
  exact mem_parent_bag_of_mem_subtree_of_notMem_subtree hdt hs hu hvs hvu

/-- A rooted OCP tree decomposition `D` is *tame* if its underlying decomposition is tame. -/
def IsTame {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) : Prop :=
  G.IsTameOCPTreeDecomposition D.T D.β D.α

/-- Definitional expansion of `RootedOCPTreeDecomposition.IsTame`. -/
lemma isTame_def {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) :
    D.IsTame = G.IsTameOCPTreeDecomposition D.T D.β D.α := by
  rfl

/-- Characterization of `RootedOCPTreeDecomposition.IsTame`. -/
lemma isTame_iff {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} :
    D.IsTame ↔ G.IsTameOCPTreeDecomposition D.T D.β D.α := by
  rfl

theorem IsTame.encard_le_one {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I}
    (h : D.IsTame) {d t : I} (hadj : D.T.Adj d t) :
    ((D.β d ∩ D.β t) \ D.α d).encard ≤ 1 :=
  h.2 hadj

theorem IsTame.ncard_le_one {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I}
    (h : D.IsTame) {d t : I} (hadj : D.T.Adj d t) :
    ((D.β d ∩ D.β t) \ D.α d).ncard ≤ 1 :=
  IsTameOCPTreeDecomposition.ncard_le_one h hadj

/-- A rooted OCP tree decomposition is tame if and only if every parent-child edge satisfies the
non-apex adhesion bound at both endpoints. -/
theorem isTame_iff_forall_isParent {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) :
    D.IsTame ↔ ∀ ⦃d t : I⦄, D.IsParent d t →
      ((D.β d ∩ D.β t) \ D.α d).encard ≤ 1 ∧ ((D.β d ∩ D.β t) \ D.α t).encard ≤ 1 := by
  refine ⟨fun h d t hdt ↦ ⟨h.2 hdt.adj, ?_⟩, fun h ↦ ⟨D.isOCPTD, fun d t hadj ↦ ?_⟩⟩
  · simpa only [Set.inter_comm (D.β d)] using h.2 hdt.adj.symm
  · rcases isParent_or_symm_of_adj hadj with hdt | htd
    · exact (h hdt).1
    · simpa only [Set.inter_comm (D.β d)] using (h htd).2

/-- In a tame rooted OCP tree decomposition, for every parent-child pair `(d, t)`, the boundary of
`D.subtreeUnion t` outside `D.α d` has `encard ≤ 1`. -/
theorem IsTame.subtreeUnion_inter_compl_sdiff_encard_le_one {G : SimpleGraph V}
    {D : RootedOCPTreeDecomposition G I} (h : D.IsTame) {d t : I} (hdt : D.IsParent d t) :
    ((D.subtreeUnion t ∩ (⋃ u ∈ (D.subtree t)ᶜ, D.β u)) \ D.α d).encard ≤ 1 :=
  (Set.encard_le_encard
    (Set.sdiff_subset_sdiff_left (subtreeUnion_inter_compl_subset_adhesion hdt))).trans
    (h.encard_le_one hdt.adj)

/-- Re-rooting a rooted OCP tree decomposition at a new root node `r : I`. -/
@[expose] def reroot {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (r : I) :
    RootedOCPTreeDecomposition G I where
  T := D.T
  root := r
  β := D.β
  α := D.α
  isOCPTD := D.isOCPTD

theorem reroot_isTame_iff {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I)
    (r : I) : (D.reroot r).IsTame ↔ D.IsTame :=
  Iff.rfl

/-- Pulling back a rooted OCP tree decomposition along a spanning subgraph `G₁ ≤ G₂`. -/
@[expose] def anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (D : RootedOCPTreeDecomposition G₂ I) :
    RootedOCPTreeDecomposition G₁ I where
  T := D.T
  root := D.root
  β := D.β
  α := D.α
  isOCPTD := D.isOCPTD.anti hle

/-- Reindexing a rooted OCP tree decomposition along a tree isomorphism `e : T' ≃g D.T`. -/
@[expose] def comapTreeIso {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I)
    {T' : SimpleGraph J} (e : T' ≃g D.T) : RootedOCPTreeDecomposition G J where
  T := T'
  root := e.symm D.root
  β := D.β ∘ e
  α := D.α ∘ e
  isOCPTD := D.isOCPTD.comap_treeIso e

/-- Predicate asserting that a rooted OCP tree decomposition is tame of width at most `k`. -/
def HasWidthLe {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (k : ℕ) : Prop :=
  G.IsTameOCPTreeDecompositionOfWidthLe D.T D.β D.α k

lemma hasWidthLe_def {G : SimpleGraph V} (D : RootedOCPTreeDecomposition G I) (k : ℕ) :
    D.HasWidthLe k = G.IsTameOCPTreeDecompositionOfWidthLe D.T D.β D.α k := by
  rfl

lemma hasWidthLe_iff {G : SimpleGraph V} {D : RootedOCPTreeDecomposition G I} {k : ℕ} :
    D.HasWidthLe k ↔ G.IsTameOCPTreeDecompositionOfWidthLe D.T D.β D.α k := by
  rfl

end RootedOCPTreeDecomposition

/-- Every `G.HasTameOCPTreewidthLe k` witness yields a rooted tame OCP tree decomposition of
width at most `k` on some `Fin n` (with `0 < n`). -/
theorem HasTameOCPTreewidthLe.exists_rooted {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTameOCPTreewidthLe k) :
    ∃ (n : ℕ) (D : RootedOCPTreeDecomposition G (Fin n)), D.HasWidthLe k := by
  rcases h with ⟨n, T, β, α, hD⟩
  obtain ⟨r⟩ := hD.1.1.isTreeDecomposition.isTree.connected.nonempty
  exact ⟨n, ⟨T, r, β, α, hD.1.1⟩, hD⟩

end RootedOCPTreeDecomposition

section Witnesses

/-- Positive witness: `cycleGraph 4` has tame OCP treewidth at most `0`. -/
theorem hasTameOCPTreewidthLe_cycleGraph_four_zero :
    (cycleGraph 4).HasTameOCPTreewidthLe 0 := by
  have h := (cycleGraph 4).hasTameOCPTreewidthLe_oddCyclePackingNum
  rwa [oddCyclePackingNum_cycleGraph_four] at h

/-- Exact tame OCP treewidth witness: `(cycleGraph 4).tameOCPTreewidth = 0`. -/
theorem tameOCPTreewidth_cycleGraph_four : (cycleGraph 4).tameOCPTreewidth = 0 :=
  Nat.eq_zero_of_le_zero (tameOCPTreewidth_le_iff.mpr hasTameOCPTreewidthLe_cycleGraph_four_zero)

/-- Positive witness: `cycleGraph 3` has tame OCP treewidth at most `1`. -/
theorem hasTameOCPTreewidthLe_cycleGraph_three_one :
    (cycleGraph 3).HasTameOCPTreewidthLe 1 := by
  have h := (cycleGraph 3).hasTameOCPTreewidthLe_oddCyclePackingNum
  rwa [oddCyclePackingNum_cycleGraph_three] at h

/-- Negative witness: `cycleGraph 3` does not have tame OCP treewidth at most `0`. -/
theorem not_hasTameOCPTreewidthLe_cycleGraph_three_zero :
    ¬ (cycleGraph 3).HasTameOCPTreewidthLe 0 :=
  fun h ↦ not_hasOCPTreewidthLe_cycleGraph_three_zero h.hasOCPTreewidthLe

/-- Exact tame OCP treewidth witness: `(cycleGraph 3).tameOCPTreewidth = 1`. -/
theorem tameOCPTreewidth_cycleGraph_three : (cycleGraph 3).tameOCPTreewidth = 1 := by
  have h1 : (cycleGraph 3).tameOCPTreewidth ≤ 1 :=
    tameOCPTreewidth_le_iff.mpr hasTameOCPTreewidthLe_cycleGraph_three_one
  have h0 : (cycleGraph 3).ocpTreewidth ≤ (cycleGraph 3).tameOCPTreewidth :=
    (cycleGraph 3).ocpTreewidth_le_tameOCPTreewidth
  rw [ocpTreewidth_cycleGraph_three] at h0
  omega

private lemma isTree_pathGraph_two : (pathGraph 2).IsTree :=
  isTree_pathGraph.mpr (by decide)

/-- Valid OCP tree decomposition of `completeGraph (Fin 2)` on `pathGraph 2` with empty apex
sets and full bags. -/
theorem isOCPTreeDecomposition_pathGraph_two_empty_apex :
    (completeGraph (Fin 2)).IsOCPTreeDecomposition (pathGraph 2)
      (fun _ : Fin 2 ↦ (Set.univ : Set (Fin 2))) (fun _ : Fin 2 ↦ (∅ : Set (Fin 2))) := by
  refine ⟨⟨isTree_pathGraph_two, Set.iUnion_const Set.univ, fun _ _ _ ↦ ⟨0, trivial, trivial⟩,
    fun _ ↦ ?_⟩, fun _ ↦ Set.empty_subset _, fun _ _ _ _ _ _ _ _ _ ↦ trivial⟩
  intro ⟨a, _⟩ ⟨b, _⟩
  obtain ⟨p⟩ := isTree_pathGraph_two.connected a b
  exact ⟨p.induce _ fun _ _ ↦ trivial⟩

/-- Negative tameness witness: the decomposition `(pathGraph 2, fun _ ↦ Set.univ, fun _ ↦ ∅)`
is an `IsOCPTreeDecomposition` of `completeGraph (Fin 2)`, yet it is not tame because its
adhesion across `0 ~ 1` has `encard = 2`. -/
theorem not_isTameOCPTreeDecomposition_pathGraph_two_empty_apex :
    ¬ (completeGraph (Fin 2)).IsTameOCPTreeDecomposition (pathGraph 2)
        (fun _ : Fin 2 ↦ (Set.univ : Set (Fin 2))) (fun _ : Fin 2 ↦ (∅ : Set (Fin 2))) := by
  intro h
  have hadj : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  have hle := h.encard_le_one hadj
  rw [Set.inter_self, Set.sdiff_empty, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at hle
  exact absurd hle (by decide)

/-- Positive tameness witness on the same tree `pathGraph 2` and bags `fun _ ↦ Set.univ`: choosing
singleton apex sets `α := fun _ ↦ {0}` leaves non-apex adhesion `{1}` of `encard = 1`. -/
theorem isTameOCPTreeDecomposition_pathGraph_two_singleton_apex :
    (completeGraph (Fin 2)).IsTameOCPTreeDecomposition (pathGraph 2)
      (fun _ : Fin 2 ↦ (Set.univ : Set (Fin 2))) (fun _ : Fin 2 ↦ ({0} : Set (Fin 2))) := by
  refine ⟨⟨⟨isTree_pathGraph_two, Set.iUnion_const Set.univ, fun _ _ _ ↦ ⟨0, trivial, trivial⟩,
    fun _ ⟨a, _⟩ ⟨b, _⟩ ↦ ?_⟩, fun _ ↦ Set.subset_univ _,
    fun _ _ _ _ _ _ _ _ _ ↦ trivial⟩, fun d t _ ↦ ?_⟩
  · obtain ⟨p⟩ := isTree_pathGraph_two.connected a b
    exact ⟨p.induce _ fun _ _ ↦ trivial⟩
  · have hdiff : ((Set.univ ∩ Set.univ) \ ({0} : Set (Fin 2))) = {1} := by
      ext x; fin_cases x <;> simp
    rw [hdiff, Set.encard_singleton]

/-- Concrete rooted tame OCP tree decomposition witness on `Fin 2` with root `0`, child `1`, and
`IsParent 0 1`. -/
@[expose] def rootedOCPTreeDecompositionFinTwo :
    RootedOCPTreeDecomposition (completeGraph (Fin 2)) (Fin 2) where
  T := pathGraph 2
  root := 0
  β := fun _ ↦ Set.univ
  α := fun _ ↦ {0}
  isOCPTD := isTameOCPTreeDecomposition_pathGraph_two_singleton_apex.isOCPTreeDecomposition

theorem rootedOCPTreeDecompositionFinTwo_witness :
    rootedOCPTreeDecompositionFinTwo.IsTame ∧
      rootedOCPTreeDecompositionFinTwo.IsParent 0 1 ∧
      ¬ rootedOCPTreeDecompositionFinTwo.IsParent 1 0 := by
  have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  have hP : rootedOCPTreeDecompositionFinTwo.IsParent 0 1 :=
    ⟨h01, fun p _ ↦ p.start_mem_support⟩
  exact ⟨isTameOCPTreeDecomposition_pathGraph_two_singleton_apex, hP, hP.not_symm⟩

end Witnesses

end SimpleGraph
