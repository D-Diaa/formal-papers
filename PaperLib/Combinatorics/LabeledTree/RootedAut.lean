module

public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.Fintype.Perm

/-!
# Rooted Tree Automorphism Wreath Structure and Cardinality

This module develops the recursive semidirect-product decomposition and cardinality formula for the
automorphism group of a finite rooted tree `(T, r)`, building on the canonical labeling and child
subtree infrastructure in `PaperLib.Combinatorics.LabeledTree.RootedCanonLabel`:

1. **Automorphism group wreath / semidirect decomposition & cardinality formula**:
   the child-subtree product `SimpleGraph.RootedAutBase`, the isomorphism-class permutation product
   `SimpleGraph.RootedAutTop`, the conjugation action `SimpleGraph.rootedAutSemidirectAct`, the
   explicit group isomorphism `SimpleGraph.rootedAutSubgroupMulEquivSemidirect` decomposing
   `rootedAutSubgroup T r` as `(∏ c, Aut(T_c)) ⋊ (∏ C, Perm C)`, and the exact cardinality
   formula `SimpleGraph.natCard_rootedAutSubgroup_eq`.
2. **Concrete `[Nontrivial]` witnesses**:
   exact automorphism counts and orbit separations on `pathGraph 3` (at midpoint `1` and endpoint
   `0`) and `starGraph (0 : Fin 4)` (at center `0`).

## Main declarations

- `SimpleGraph.RootedAutBase`, `SimpleGraph.RootedAutTop`,
  `SimpleGraph.rootedAutSemidirectAct`, `SimpleGraph.rootedAutSubgroupMulEquivSemidirect`,
  `SimpleGraph.natCard_rootedAutSubgroup_eq`
- `SimpleGraph.natCard_rootedAutSubgroup_pathGraph_three_mid`,
  `SimpleGraph.same_orbit_pathGraph_three_mid_leaves`,
  `SimpleGraph.natCard_rootedAutSubgroup_pathGraph_three_end`,
  `SimpleGraph.distinct_orbits_pathGraph_three_end`,
  `SimpleGraph.natCard_rootedAutSubgroup_starGraph_four`
-/

@[expose] public section

open scoped Nat

namespace SimpleGraph

/-! ### 4. Automorphism Group Wreath / Semidirect Decomposition and Cardinality -/

section AutDecomposition

/-- Child-subtree automorphism product `∏ c, Aut(T_c)` at root `r`. -/
abbrev RootedAutBase {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) : Type _ :=
  ∀ c : T.neighborSet r,
    rootedAutSubgroup (subtreeGraph T hT r c.1) ⟨c.1, self_mem_subtreeVerts hT r c.1⟩

/-- Product of symmetric groups over isomorphism classes of root-child subtrees. -/
noncomputable abbrev RootedAutTop {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : Type _ :=
  ∀ s : {s : CanonTree // ∃ c : T.neighborSet r, canonLabel T hT r c.1 = s},
    Equiv.Perm {c : T.neighborSet r // canonLabel T hT r c.1 = s.1}

theorem rootAutTop_congr {V : Type*} [Finite V] {T : SimpleGraph V} {hT : T.IsTree}
    {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r)
    {s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s}}
    (hs : canonLabel T hT r c.1 = s.1) :
    (σ ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩ ⟨c, rfl⟩).1 = (σ s ⟨c, hs⟩).1 := by
  have h : (⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩ :
      {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s}) = s := Subtype.ext hs
  subst h; rfl

theorem rootAutTop_symm_congr {V : Type*} [Finite V] {T : SimpleGraph V} {hT : T.IsTree}
    {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r)
    {s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s}}
    (hs : canonLabel T hT r c.1 = s.1) :
    ((σ ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩).symm ⟨c, rfl⟩).1 = ((σ s).symm ⟨c, hs⟩).1 := by
  have h : (⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩ :
      {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s}) = s := Subtype.ext hs
  subst h; rfl

/-- Underlying permutation of `T.neighborSet r` induced by an element of `RootedAutTop T hT r`. -/
noncomputable def rootedAutTopPerm {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} : RootedAutTop T hT r →* Equiv.Perm (T.neighborSet r) where
  toFun σ :=
    { toFun := fun c ↦ (σ ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩ ⟨c, rfl⟩).1
      invFun := fun c ↦ ((σ ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩).symm ⟨c, rfl⟩).1
      left_inv := fun c ↦ by
        dsimp only
        let s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s} :=
          ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩
        exact (rootAutTop_symm_congr σ (σ s ⟨c, rfl⟩).1 (σ s ⟨c, rfl⟩).2).trans
          (congrArg Subtype.val ((σ s).symm_apply_apply ⟨c, rfl⟩))
      right_inv := fun c ↦ by
        dsimp only
        let s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s} :=
          ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩
        exact (rootAutTop_congr σ ((σ s).symm ⟨c, rfl⟩).1 ((σ s).symm ⟨c, rfl⟩).2).trans
          (congrArg Subtype.val ((σ s).apply_symm_apply ⟨c, rfl⟩)) }
  map_one' := by ext c; rfl
  map_mul' σ₁ σ₂ := by
    ext c
    let s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s} :=
      ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩
    exact congrArg Subtype.val
      (rootAutTop_congr σ₁ (σ₂ s ⟨c, rfl⟩).1 (σ₂ s ⟨c, rfl⟩).2).symm

@[simp]
theorem rootedAutTopPerm_apply {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r) :
    rootedAutTopPerm hT σ c = (σ ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩ ⟨c, rfl⟩).1 := rfl

theorem rootedAutTopPerm_preserves_label {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r) :
    canonLabel T hT r (rootedAutTopPerm hT σ c).1 = canonLabel T hT r c.1 :=
  (σ ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩ ⟨c, rfl⟩).2

theorem rootedAutTopPerm_symm_preserves_label {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (σ : RootedAutTop T hT r) (c : T.neighborSet r) :
    canonLabel T hT r c.1 = canonLabel T hT r ((rootedAutTopPerm hT σ).symm c).1 := by
  calc canonLabel T hT r c.1
      = canonLabel T hT r (rootedAutTopPerm hT σ ((rootedAutTopPerm hT σ).symm c)).1 := by
        rw [(rootedAutTopPerm hT σ).apply_symm_apply]
    _ = canonLabel T hT r ((rootedAutTopPerm hT σ).symm c).1 :=
        rootedAutTopPerm_preserves_label hT σ _

/-- Chosen reference rooted isomorphism from a fixed class representative `rep s` to any child
`c : T.neighborSet r` with `canonLabel T hT r c.1 = s.1`. -/
noncomputable def childRepIso {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s})
    (c : T.neighborSet r) (hc : canonLabel T hT r c.1 = s.1) :
    RootedTreeIso (subtreeGraph T hT r (Classical.choose s.2).1)
      ⟨(Classical.choose s.2).1, self_mem_subtreeVerts hT r _⟩
      (subtreeGraph T hT r c.1) ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ :=
  let rep := Classical.choose s.2
  have hrep : canonLabel T hT r rep.1 = s.1 := Classical.choose_spec s.2
  have hcanon :
      canonLabel (subtreeGraph T hT r rep.1) (hT.isTree_subtreeGraph r rep.1)
        ⟨rep.1, self_mem_subtreeVerts hT r rep.1⟩ ⟨rep.1, self_mem_subtreeVerts hT r rep.1⟩ =
      canonLabel (subtreeGraph T hT r c.1) (hT.isTree_subtreeGraph r c.1)
        ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ := by
    rw [canonLabel_subtreeGraph, canonLabel_subtreeGraph, hrep, hc]
  Classical.choice (nonempty_rootedTreeIso_of_canonLabel_eq
    (hT.isTree_subtreeGraph r rep.1) (hT.isTree_subtreeGraph r c.1) hcanon)

/-- Transport rooted isomorphism between two child subtrees having equal canonical label,
satisfying the cocycle laws `transport c c = refl`, `transport d e ∘ transport c d = transport c e`,
and `(transport c d).symm = transport d c`. -/
noncomputable def childTransport {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} {c d : T.neighborSet r}
    (hcd : canonLabel T hT r c.1 = canonLabel T hT r d.1) :
    RootedTreeIso (subtreeGraph T hT r c.1) ⟨c.1, self_mem_subtreeVerts hT r c.1⟩
      (subtreeGraph T hT r d.1) ⟨d.1, self_mem_subtreeVerts hT r d.1⟩ :=
  (childRepIso hT r ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩ c rfl).symm.trans
    (childRepIso hT r ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩ d hcd.symm)

@[simp]
theorem childTransport_self {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (c : T.neighborSet r) :
    childTransport hT (rfl : canonLabel T hT r c.1 = canonLabel T hT r c.1) =
      RootedTreeIso.refl _ _ := by
  ext x; simp [childTransport]

theorem childTransport_trans {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d e : T.neighborSet r}
    (hcd : canonLabel T hT r c.1 = canonLabel T hT r d.1)
    (hde : canonLabel T hT r d.1 = canonLabel T hT r e.1) :
    (childTransport hT hcd).trans (childTransport hT hde) =
      childTransport hT (hcd.trans hde) := by
  let s : {s : CanonTree // ∃ x : T.neighborSet r, canonLabel T hT r x.1 = s} :=
    ⟨canonLabel T hT r c.1, ⟨c, rfl⟩⟩
  let s' : {s : CanonTree // ∃ x : T.neighborSet r, canonLabel T hT r x.1 = s} :=
    ⟨canonLabel T hT r d.1, ⟨d, rfl⟩⟩
  have h1 : ∀ (t : {s : CanonTree // ∃ x : T.neighborSet r, canonLabel T hT r x.1 = s})
      (ht : t = s) (hd' : canonLabel T hT r d.1 = t.1) (he' : canonLabel T hT r e.1 = t.1)
      (y : subtreeVerts T hT r d.1),
      (childRepIso hT r t e he' ((childRepIso hT r t d hd').symm y)).1 =
      (childRepIso hT r s e (hcd.trans hde).symm ((childRepIso hT r s d hcd.symm).symm y)).1 := by
    intro t ht hd' he' y; subst ht; rfl
  ext x
  dsimp only [childTransport, RootedTreeIso.trans_apply]
  rw [h1 s' (Subtype.ext hcd.symm) rfl hde.symm]
  exact congrArg (fun z ↦ (childRepIso hT r s e (hcd.trans hde).symm z).1)
    ((childRepIso hT r s d hcd.symm).symm_apply_apply _)

theorem childTransport_symm {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r}
    (hcd : canonLabel T hT r c.1 = canonLabel T hT r d.1) :
    (childTransport hT hcd).symm = childTransport hT hcd.symm := by
  ext x
  have hl : (childTransport hT hcd) ((childTransport hT hcd.symm) x) = x :=
    Subtype.ext (congrArg (fun φ ↦ (φ x).1)
      ((childTransport_trans hT hcd.symm hcd).trans (childTransport_self hT d)))
  calc
    ((childTransport hT hcd).symm x).1
      = ((childTransport hT hcd).symm
          ((childTransport hT hcd) ((childTransport hT hcd.symm) x))).1 := by rw [hl]
    _ = ((childTransport hT hcd.symm) x).1 := by simp

/-- Conjugating a child-subtree automorphism along `childTransport`. -/
noncomputable def childAutConj {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {c d : T.neighborSet r} (hcd : canonLabel T hT r c.1 = canonLabel T hT r d.1)
    (g : rootedAutSubgroup (subtreeGraph T hT r d.1) ⟨d.1, self_mem_subtreeVerts hT r d.1⟩) :
    rootedAutSubgroup (subtreeGraph T hT r c.1) ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ :=
  let τ := childTransport hT hcd
  let gIso := (rootedAutSubgroupEquivRootedTreeIso _ _ g)
  let f := τ.trans (gIso.trans τ.symm)
  ⟨f.1, f.2⟩

@[simp]
theorem childAutConj_apply {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r} (hcd : canonLabel T hT r c.1 = canonLabel T hT r d.1)
    (g : rootedAutSubgroup (subtreeGraph T hT r d.1)
      ⟨d.1, self_mem_subtreeVerts hT r d.1⟩)
    (x : subtreeVerts T hT r c.1) :
    (childAutConj hT hcd g).1 x =
      (childTransport hT hcd).symm (g.1 (childTransport hT hcd x)) := rfl

theorem childAutConj_apply_val {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r} (hcd : canonLabel T hT r c.1 = canonLabel T hT r d.1)
    (g : rootedAutSubgroup (subtreeGraph T hT r d.1)
      ⟨d.1, self_mem_subtreeVerts hT r d.1⟩)
    (x : subtreeVerts T hT r c.1) :
    ((childAutConj hT hcd g).1 x).1 =
      ((childTransport hT hcd).symm (g.1 (childTransport hT hcd x))).1 := rfl

private lemma childTransport_conj_id {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r}
    (h1 : canonLabel T hT r c.1 = canonLabel T hT r d.1)
    (h2 : canonLabel T hT r d.1 = canonLabel T hT r c.1)
    (f : rootedAutSubgroup (subtreeGraph T hT r c.1) ⟨c.1, self_mem_subtreeVerts hT r c.1⟩)
    (x : subtreeVerts T hT r c.1) :
    ((childTransport hT h1).symm
      ((childTransport hT h2).symm
        ((f.1 (childTransport hT h2 (childTransport hT h1 x)))))).1 = (f.1 x).1 := by
  have h12 : (childTransport hT h1).trans (childTransport hT h2) = RootedTreeIso.refl _ _ := by
    rw [childTransport_trans, childTransport_self]
  have hinv : (childTransport hT h2).symm.trans (childTransport hT h1).symm =
      RootedTreeIso.refl _ _ := by
    rw [childTransport_symm, childTransport_symm, childTransport_trans, childTransport_self]
  change (((childTransport hT h2).symm.trans (childTransport hT h1).symm)
    (f.1 (((childTransport hT h1).trans (childTransport hT h2)) x))).1 = (f.1 x).1
  rw [h12, hinv]; rfl

private lemma childAutConj_mul {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r} (hcd : canonLabel T hT r c.1 = canonLabel T hT r d.1)
    (g₁ g₂ : rootedAutSubgroup (subtreeGraph T hT r d.1)
      ⟨d.1, self_mem_subtreeVerts hT r d.1⟩) :
    childAutConj hT hcd (g₁ * g₂) = childAutConj hT hcd g₁ * childAutConj hT hcd g₂ := by
  apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
  change ((childAutConj hT hcd (g₁ * g₂)).1 x).1 =
    ((childAutConj hT hcd g₁).1 ((childAutConj hT hcd g₂).1 x)).1
  rw [childAutConj_apply, childAutConj_apply, childAutConj_apply]
  simp only [RootedTreeIso.apply_symm_apply]
  rfl

private lemma childAutConj_self_eq {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d : T.neighborSet r} (hdc : d = c)
    (hl : canonLabel T hT r c.1 = canonLabel T hT r d.1)
    (g : rootedAutSubgroup (subtreeGraph T hT r d.1) ⟨d.1, self_mem_subtreeVerts hT r d.1⟩)
    (x : subtreeVerts T hT r c.1) :
    ((childAutConj hT hl g).1 x).1 = (g.1 ⟨x.1, hdc ▸ x.2⟩).1 := by
  subst hdc
  rw [childAutConj_apply_val, childTransport_self]
  rfl

private lemma childAutConj_conj_cancel {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} {c d e : T.neighborSet r}
    (h1 : canonLabel T hT r c.1 = canonLabel T hT r d.1)
    (h2 : canonLabel T hT r d.1 = canonLabel T hT r e.1)
    (he : c = e)
    (f : ∀ k : T.neighborSet r,
      rootedAutSubgroup (subtreeGraph T hT r k.1) ⟨k.1, self_mem_subtreeVerts hT r k.1⟩)
    (x : subtreeVerts T hT r c.1) :
    ((childTransport hT h1).symm ((childAutConj hT h2 (f e)).1 (childTransport hT h1 x))).1 =
      ((f c).1 x).1 := by
  subst he
  rw [childAutConj_apply]
  exact childTransport_conj_id hT h1 h2 (f c) x

/-- Automorphism of `RootedAutBase T hT r` induced by `σ : RootedAutTop T hT r`. -/
noncomputable def rootedAutTopMulAut {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (σ : RootedAutTop T hT r) : MulAut (RootedAutBase T hT r) where
  toFun f c :=
    childAutConj hT (rootedAutTopPerm_symm_preserves_label hT σ c)
      (f ((rootedAutTopPerm hT σ).symm c))
  invFun f c :=
    childAutConj hT (rootedAutTopPerm_preserves_label hT σ c).symm
      (f (rootedAutTopPerm hT σ c))
  left_inv f := by
    funext c; apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
    dsimp only
    rw [childAutConj_apply_val]
    exact childAutConj_conj_cancel hT
      (rootedAutTopPerm_preserves_label hT σ c).symm
      (rootedAutTopPerm_symm_preserves_label hT σ (rootedAutTopPerm hT σ c))
      ((rootedAutTopPerm hT σ).symm_apply_apply c).symm f x
  right_inv f := by
    funext c; apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
    dsimp only
    rw [childAutConj_apply_val]
    exact childAutConj_conj_cancel hT
      (rootedAutTopPerm_symm_preserves_label hT σ c)
      (rootedAutTopPerm_preserves_label hT σ ((rootedAutTopPerm hT σ).symm c)).symm
      ((rootedAutTopPerm hT σ).apply_symm_apply c).symm f x
  map_mul' f₁ f₂ := by
    funext c
    exact childAutConj_mul hT _ (f₁ _) (f₂ _)

/-- Action of `RootedAutTop T hT r` on `RootedAutBase T hT r` by conjugating child automorphisms
along the cocycle `childTransport`. -/
noncomputable def rootedAutSemidirectAct {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : RootedAutTop T hT r →* MulAut (RootedAutBase T hT r) where
  toFun := rootedAutTopMulAut hT
  map_one' := by
    ext f c x
    dsimp only [rootedAutTopMulAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.one_apply]
    have h1 : (rootedAutTopPerm hT (1 : RootedAutTop T hT r)).symm c = c := by
      rw [map_one]; rfl
    rw [childAutConj_self_eq hT h1]
    rfl
  map_mul' σ₁ σ₂ := by
    ext f c x
    dsimp only [rootedAutTopMulAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply]
    have hsymm : (rootedAutTopPerm hT (σ₁ * σ₂)).symm c =
        (rootedAutTopPerm hT σ₂).symm ((rootedAutTopPerm hT σ₁).symm c) := by
      rw [map_mul]; rfl
    have haux : ∀ (d : T.neighborSet r)
        (hd : d = (rootedAutTopPerm hT σ₂).symm ((rootedAutTopPerm hT σ₁).symm c))
        (hl : canonLabel T hT r c.1 = canonLabel T hT r d.1),
        ((childAutConj hT hl (f d)).1 x).1 =
        ((childAutConj hT (rootedAutTopPerm_symm_preserves_label hT σ₁ c)
          (childAutConj hT (rootedAutTopPerm_symm_preserves_label hT σ₂
            ((rootedAutTopPerm hT σ₁).symm c))
            (f ((rootedAutTopPerm hT σ₂).symm ((rootedAutTopPerm hT σ₁).symm c))))).1 x).1 := by
      intro d hd hl; subst hd
      rw [childAutConj_apply_val, childAutConj_apply_val, childAutConj_apply]
      rw [childTransport_symm, childTransport_symm, childTransport_symm]
      have h12 : childTransport hT hl =
          (childTransport hT (rootedAutTopPerm_symm_preserves_label hT σ₁ c)).trans
            (childTransport hT (rootedAutTopPerm_symm_preserves_label hT σ₂
              ((rootedAutTopPerm hT σ₁).symm c))) :=
        (childTransport_trans hT _ _).symm
      have h21 : childTransport hT hl.symm =
          (childTransport hT (rootedAutTopPerm_symm_preserves_label hT σ₂
              ((rootedAutTopPerm hT σ₁).symm c)).symm).trans
            (childTransport hT (rootedAutTopPerm_symm_preserves_label hT σ₁ c).symm) :=
        (childTransport_trans hT _ _).symm
      rw [h12, h21]; rfl
    exact haux _ hsymm _

@[simp]
theorem rootedAutSemidirectAct_apply {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (σ : RootedAutTop T hT r) (f : RootedAutBase T hT r) (c : T.neighborSet r) :
    rootedAutSemidirectAct T hT r σ f c =
      childAutConj hT (rootedAutTopPerm_symm_preserves_label hT σ c)
        (f ((rootedAutTopPerm hT σ).symm c)) := rfl

theorem rootedAutSubgroup_map_child {V : Type*} {T : SimpleGraph V} {r : V}
    (φ : rootedAutSubgroup T r) (c : T.neighborSet r) : φ.1 c.1 ∈ T.neighborSet r := by
  have hadj := φ.1.map_adj_iff.mpr ((mem_neighborSet T r c.1).mp c.2)
  rw [rootedAutSubgroup_map_root φ] at hadj
  exact (mem_neighborSet T r (φ.1 c.1)).mpr hadj

theorem rootedAutSubgroup_map_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (φ : rootedAutSubgroup T r) (c : T.neighborSet r) (x : subtreeVerts T hT r c.1) :
    φ.1 x.1 ∈ subtreeVerts T hT r (φ.1 c.1) := by
  rw [mem_subtreeVerts_iff]
  have hsupp := support_uniquePath_map_iso hT hT
    (rootedAutSubgroupEquivRootedTreeIso T r φ) x.1
  change (hT.uniquePath r (φ.1 x.1)).support = (hT.uniquePath r x.1).support.map φ.1 at hsupp
  rw [hsupp]; exact List.mem_map_of_mem x.2

theorem rootedAutSubgroup_pull_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r)
    (y : subtreeVerts T hT r (φ.1.symm c.1)) :
    φ.1 y.1 ∈ subtreeVerts T hT r c.1 := by
  have h := rootedAutSubgroup_map_subtree hT φ ⟨φ.1.symm c.1, rootedAutSubgroup_map_child φ⁻¹ c⟩ y
  simpa [φ.1.apply_symm_apply] using h

theorem rootedAutSubgroup_symm_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r)
    (x : subtreeVerts T hT r c.1) :
    φ.1.symm x.1 ∈ subtreeVerts T hT r (φ.1.symm c.1) :=
  rootedAutSubgroup_map_subtree hT φ⁻¹ c x

/-- Top-level permutation of root children induced by a rooted tree automorphism. -/
noncomputable def rootedAutTopMap {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) : RootedAutTop T hT r :=
  fun _ ↦
    { toFun := fun c ↦
        ⟨⟨φ.1 c.1.1, rootedAutSubgroup_map_child φ c.1⟩, by
          have hc := canonLabel_map_rootedTreeIso hT hT
            (rootedAutSubgroupEquivRootedTreeIso T r φ) c.1.1
          change canonLabel T hT r (φ.1 c.1.1) = _
          rw [rootedAutSubgroupEquivRootedTreeIso_apply] at hc
          exact hc.trans c.2⟩
      invFun := fun c ↦
        ⟨⟨φ.1.symm c.1.1, rootedAutSubgroup_map_child φ⁻¹ c.1⟩, by
          have hc := canonLabel_map_rootedTreeIso hT hT
            (rootedAutSubgroupEquivRootedTreeIso T r φ⁻¹) c.1.1
          change canonLabel T hT r (φ.1.symm c.1.1) = _
          rw [rootedAutSubgroupEquivRootedTreeIso_apply] at hc
          exact hc.trans c.2⟩
      left_inv := fun c ↦ Subtype.ext (Subtype.ext (φ.1.symm_apply_apply c.1.1))
      right_inv := fun c ↦ Subtype.ext (Subtype.ext (φ.1.apply_symm_apply c.1.1)) }

@[simp]
theorem rootedAutTopMap_apply_val {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r)
    (s : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s})
    (c : {c : T.neighborSet r // canonLabel T hT r c.1 = s.1}) :
    ((rootedAutTopMap hT φ s c).1).1 = φ.1 c.1.1 := rfl

/-- Rooted tree isomorphism pulling back the subtree at `φ⁻¹ c` to the subtree at `c`. -/
noncomputable def subtreePullIso {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r) :
    RootedTreeIso (subtreeGraph T hT r (φ.1.symm c.1))
      ⟨φ.1.symm c.1, self_mem_subtreeVerts hT r _⟩
      (subtreeGraph T hT r c.1) ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ :=
  ⟨{ toEquiv :=
      { toFun := fun y ↦ ⟨φ.1 y.1, rootedAutSubgroup_pull_subtree hT φ c y⟩
        invFun := fun x ↦ ⟨φ.1.symm x.1, rootedAutSubgroup_symm_subtree hT φ c x⟩
        left_inv := fun y ↦ Subtype.ext (φ.1.symm_apply_apply y.1)
        right_inv := fun x ↦ Subtype.ext (φ.1.apply_symm_apply x.1) }
     map_rel_iff' := fun {_ _} ↦ φ.1.map_adj_iff }, Subtype.ext (φ.1.apply_symm_apply c.1)⟩

theorem canonLabel_symm_child_eq {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r) :
    canonLabel T hT r c.1 = canonLabel T hT r (φ.1.symm c.1) := by
  have hc := canonLabel_map_rootedTreeIso hT hT
    (rootedAutSubgroupEquivRootedTreeIso T r φ⁻¹) c.1
  rw [rootedAutSubgroupEquivRootedTreeIso_apply] at hc
  exact hc.symm

/-- Base child-subtree automorphism tuple induced by a rooted tree automorphism. -/
noncomputable def rootedAutBaseMap {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) : RootedAutBase T hT r := fun c ↦
  let τ := childTransport hT (d := ⟨φ.1.symm c.1, rootedAutSubgroup_map_child φ⁻¹ c⟩)
    (canonLabel_symm_child_eq hT φ c)
  let g := τ.trans (subtreePullIso hT φ c)
  ⟨g.1, g.2⟩

theorem rootedAutBaseMap_apply {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r)
    (x : subtreeVerts T hT r c.1) :
    (rootedAutBaseMap hT φ c).1 x =
      subtreePullIso hT φ c
        (childTransport hT (d := ⟨φ.1.symm c.1, rootedAutSubgroup_map_child φ⁻¹ c⟩)
          (canonLabel_symm_child_eq hT φ c) x) := rfl

@[simp]
theorem rootedAutBaseMap_apply_val {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) (c : T.neighborSet r)
    (x : subtreeVerts T hT r c.1) :
    ((rootedAutBaseMap hT φ c).1 x).1 =
      φ.1 (childTransport hT (d := ⟨φ.1.symm c.1, rootedAutSubgroup_map_child φ⁻¹ c⟩)
        (canonLabel_symm_child_eq hT φ c) x).1 := rfl

/-- Reconstructing a rooted tree automorphism from a semidirect pair `(f, σ)`. -/
noncomputable def rootedAutFromSemidirect {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) :
    rootedAutSubgroup T r :=
  let π := rootedAutTopPerm hT p.right
  let g := glueRootedTreeIso hT hT π fun c ↦
    (childTransport hT (rootedAutTopPerm_preserves_label hT p.right c).symm).trans
      (rootedAutSubgroupEquivRootedTreeIso _ _ (p.left (π c)))
  ⟨g.1, g.2⟩

@[simp]
theorem rootedAutFromSemidirect_apply_mem {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r)
    (c : T.neighborSet r) (x : subtreeVerts T hT r c.1) :
    (rootedAutFromSemidirect hT p).1 x.1 =
      ((p.left (rootedAutTopPerm hT p.right c)).1
        (childTransport hT (rootedAutTopPerm_preserves_label hT p.right c).symm x)).1 := by
  let π := rootedAutTopPerm hT p.right
  let ψ : ∀ d : T.neighborSet r,
      RootedTreeIso (subtreeGraph T hT r d.1) ⟨d.1, self_mem_subtreeVerts hT r d.1⟩
        (subtreeGraph T hT r (π d).1) ⟨(π d).1, self_mem_subtreeVerts hT r (π d).1⟩ := fun d ↦
    (childTransport hT (rootedAutTopPerm_preserves_label hT p.right d).symm).trans
      (rootedAutSubgroupEquivRootedTreeIso _ _ (p.left (π d)))
  change (glueRootedTreeIso hT hT π ψ) x.1 = (ψ c x).1
  exact glueRootedTreeIso_apply_mem hT hT π ψ c x

theorem rootedAutFromSemidirect_left_inv {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ : rootedAutSubgroup T r) :
    rootedAutFromSemidirect hT ⟨rootedAutBaseMap hT φ, rootedAutTopMap hT φ⟩ = φ := by
  apply rootedAutSubgroup_ext; intro v
  by_cases hv : v = r
  · subst hv
    rw [rootedAutSubgroup_map_root (rootedAutFromSemidirect hT _),
      rootedAutSubgroup_map_root φ]
  · obtain ⟨c, ⟨hc, hvc⟩, _⟩ := hT.existsUnique_child_mem_subtreeVerts hv
    let c' : T.neighborSet r := ⟨c, hc⟩
    change (rootedAutFromSemidirect hT ⟨rootedAutBaseMap hT φ, rootedAutTopMap hT φ⟩).1
      (⟨v, hvc⟩ : subtreeVerts T hT r c'.1).1 = φ.1 v
    rw [rootedAutFromSemidirect_apply_mem]
    have hπ : rootedAutTopPerm hT (rootedAutTopMap hT φ) c' =
        ⟨φ.1 c'.1, rootedAutSubgroup_map_child φ c'⟩ := Subtype.ext rfl
    have haux : ∀ (d : T.neighborSet r) (hd : d = ⟨φ.1 c'.1, rootedAutSubgroup_map_child φ c'⟩)
        (hl1 : canonLabel T hT r c'.1 = canonLabel T hT r d.1)
        (hl2 : canonLabel T hT r d.1 = canonLabel T hT r (φ.1.symm d.1)),
        φ.1 ((childTransport hT (d := ⟨φ.1.symm d.1, rootedAutSubgroup_map_child φ⁻¹ d⟩) hl2)
          ((childTransport hT hl1) ⟨v, hvc⟩)).1 = φ.1 v := by
      intro d hd hl1 hl2; subst hd; congr 1
      change ((childTransport hT hl1).trans
        (childTransport hT (d := ⟨φ.1.symm (φ.1 c'.1), _⟩) hl2) ⟨v, hvc⟩).1 = v
      rw [childTransport_trans hT hl1 hl2]
      have hsym : (⟨φ.1.symm (φ.1 c'.1), rootedAutSubgroup_map_child φ⁻¹
          ⟨φ.1 c'.1, rootedAutSubgroup_map_child φ c'⟩⟩ : T.neighborSet r) = c' :=
        Subtype.ext (φ.1.symm_apply_apply c'.1)
      have hself : ∀ (e : T.neighborSet r) (he : e = c')
          (hle : canonLabel T hT r c'.1 = canonLabel T hT r e.1),
          (childTransport hT hle ⟨v, hvc⟩).1 = v := by
        intro e he hle; subst he; rw [childTransport_self]; rfl
      exact hself _ hsym _
    have hstep : ∀ (d : T.neighborSet r) (_ : d = rootedAutTopPerm hT (rootedAutTopMap hT φ) c')
        (hl1 : canonLabel T hT r c'.1 = canonLabel T hT r d.1),
        ((rootedAutBaseMap hT φ d).1 (childTransport hT hl1 ⟨v, hvc⟩)).1 =
        φ.1 ((childTransport hT (d := ⟨φ.1.symm d.1, rootedAutSubgroup_map_child φ⁻¹ d⟩)
          (canonLabel_symm_child_eq hT φ d)) ((childTransport hT hl1) ⟨v, hvc⟩)).1 := by
      intro d _ hl1; rw [rootedAutBaseMap_apply_val]
    rw [hstep _ rfl _]
    exact haux _ hπ _ _

private lemma rootedAutFromSemidirect_right_inv_base {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) :
    rootedAutBaseMap hT (rootedAutFromSemidirect hT p) = p.left := by
  funext c; apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
  let π := rootedAutTopPerm hT p.right
  let φ' := rootedAutFromSemidirect hT p
  have hφ'c : ∀ (y : subtreeVerts T hT r (π.symm c).1),
      φ'.1 y.1 = ((p.left c).1
        (childTransport hT ((rootedAutTopPerm_preserves_label hT p.right (π.symm c)).symm.trans
          (congrArg (fun z : T.neighborSet r ↦ canonLabel T hT r z.1)
            (π.apply_symm_apply c))) y)).1 := by
    intro y
    rw [rootedAutFromSemidirect_apply_mem]
    have haux : ∀ (e : T.neighborSet r) (he : e = c)
        (hl : canonLabel T hT r (π.symm c).1 = canonLabel T hT r e.1),
        ((p.left e).1 (childTransport hT hl y)).1 =
        ((p.left c).1 (childTransport hT (hl.trans
          (congrArg (fun z : T.neighborSet r ↦ canonLabel T hT r z.1) he)) y)).1 := by
      intro e he hl; subst he; rfl
    exact haux _ (π.apply_symm_apply c) _
  have hπinv : (⟨φ'.1.symm c.1, rootedAutSubgroup_map_child φ'⁻¹ c⟩ : T.neighborSet r) =
      π.symm c := by
    apply Subtype.ext
    have h1 : φ'.1 (π.symm c).1 = c.1 := by
      have h0 : (⟨(π.symm c).1, self_mem_subtreeVerts hT r (π.symm c).1⟩ :
          subtreeVerts T hT r (π.symm c).1).1 = (π.symm c).1 := rfl
      rw [← h0, hφ'c]
      have hroot :
          childTransport hT ((rootedAutTopPerm_preserves_label hT p.right (π.symm c)).symm.trans
            (congrArg (fun z : T.neighborSet r ↦ canonLabel T hT r z.1)
              (π.apply_symm_apply c)))
            ⟨(π.symm c).1, self_mem_subtreeVerts hT r (π.symm c).1⟩ =
          ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ :=
        RootedTreeIso.map_root _
      rw [hroot]
      exact congrArg Subtype.val (rootedAutSubgroup_map_root (p.left c))
    exact φ'.1.symm_apply_eq.mpr h1.symm
  rw [rootedAutBaseMap_apply_val]
  have hx' : (childTransport hT (d := ⟨φ'.1.symm c.1, rootedAutSubgroup_map_child φ'⁻¹ c⟩)
      (canonLabel_symm_child_eq hT φ' c) x).1 ∈ subtreeVerts T hT r (π.symm c).1 :=
    hπinv ▸ (childTransport hT (d := ⟨φ'.1.symm c.1, rootedAutSubgroup_map_child φ'⁻¹ c⟩)
      (canonLabel_symm_child_eq hT φ' c) x).2
  rw [hφ'c ⟨_, hx'⟩]
  congr 2; apply Subtype.ext
  have haux2 : ∀ (d : T.neighborSet r) (hd : d = π.symm c)
      (hl1 : canonLabel T hT r c.1 = canonLabel T hT r d.1)
      (hl2 : canonLabel T hT r (π.symm c).1 = canonLabel T hT r c.1)
      (hx : (childTransport hT hl1 x).1 ∈ subtreeVerts T hT r (π.symm c).1),
      (childTransport hT hl2 ⟨(childTransport hT hl1 x).1, hx⟩).1 = x.1 := by
    intro d hd hl1 hl2 hx; subst hd
    change ((childTransport hT hl1).trans (childTransport hT hl2) x).1 = x.1
    rw [childTransport_trans hT hl1 hl2, childTransport_self]; rfl
  exact haux2 _ hπinv _ _ hx'

private lemma rootedAutFromSemidirect_right_inv_top {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) :
    rootedAutTopMap hT (rootedAutFromSemidirect hT p) = p.right := by
  funext s; apply Equiv.ext; intro c; apply Subtype.ext; apply Subtype.ext
  have hc0 : (⟨c.1.1, self_mem_subtreeVerts hT r c.1.1⟩ :
      subtreeVerts T hT r c.1.1).1 = c.1.1 := rfl
  rw [rootedAutTopMap_apply_val, ← hc0, rootedAutFromSemidirect_apply_mem]
  have hroot :
      ((p.left (rootedAutTopPerm hT p.right c.1)).1
        (childTransport hT (rootedAutTopPerm_preserves_label hT p.right c.1).symm
          ⟨c.1.1, self_mem_subtreeVerts hT r c.1.1⟩)).1 =
      (rootedAutTopPerm hT p.right c.1).1 := by
    rw [RootedTreeIso.map_root]
    exact congrArg Subtype.val
      (rootedAutSubgroup_map_root (p.left (rootedAutTopPerm hT p.right c.1)))
  rw [hroot, rootedAutTopPerm_apply]
  have haux : ∀ (t : {s : CanonTree // ∃ d : T.neighborSet r, canonLabel T hT r d.1 = s})
      (ht : t = s) (hc : canonLabel T hT r c.1.1 = t.1),
      (p.right t ⟨c.1, hc⟩).1.1 = (p.right s c).1.1 := by
    intro t ht hc; subst ht; rfl
  exact haux ⟨canonLabel T hT r c.1.1, ⟨c.1, rfl⟩⟩ (Subtype.ext c.2) rfl

theorem rootedAutFromSemidirect_right_inv {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V}
    (p : RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) :
    (⟨rootedAutBaseMap hT (rootedAutFromSemidirect hT p),
      rootedAutTopMap hT (rootedAutFromSemidirect hT p)⟩ :
      RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) = p := by
  ext1
  · exact rootedAutFromSemidirect_right_inv_base hT p
  · exact rootedAutFromSemidirect_right_inv_top hT p

theorem rootedAutSubgroup_map_mul {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (φ₁ φ₂ : rootedAutSubgroup T r) :
    (⟨rootedAutBaseMap hT (φ₁ * φ₂), rootedAutTopMap hT (φ₁ * φ₂)⟩ :
      RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) =
    ⟨rootedAutBaseMap hT φ₁, rootedAutTopMap hT φ₁⟩ *
      ⟨rootedAutBaseMap hT φ₂, rootedAutTopMap hT φ₂⟩ := by
  ext1
  · funext c; apply rootedAutSubgroup_ext; intro x; apply Subtype.ext
    rw [SemidirectProduct.mul_left]
    dsimp only [Pi.mul_apply, MulAut.mul_apply]
    rw [rootedAutSemidirectAct_apply]
    change ((rootedAutBaseMap hT (φ₁ * φ₂) c).1 x).1 =
      ((rootedAutBaseMap hT φ₁ c).1
        ((childAutConj hT
          (rootedAutTopPerm_symm_preserves_label hT (rootedAutTopMap hT φ₁) c)
          (rootedAutBaseMap hT φ₂
            ((rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).symm c))).1 x)).1
    rw [rootedAutBaseMap_apply_val, rootedAutBaseMap_apply_val, childAutConj_apply,
      rootedAutBaseMap_apply]
    let d₁ : T.neighborSet r := ⟨φ₁.1.symm c.1, rootedAutSubgroup_map_child φ₁⁻¹ c⟩
    have hd₁ : (rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).symm c = d₁ := by
      apply Subtype.ext
      have h1 : (rootedAutTopPerm hT (rootedAutTopMap hT φ₁))
          ((rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).symm c) = c :=
        (rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).apply_symm_apply c
      have h2 : φ₁.1 ((rootedAutTopPerm hT (rootedAutTopMap hT φ₁)).symm c).1 = c.1 :=
        congrArg Subtype.val h1
      exact φ₁.1.symm_apply_eq.mpr h2.symm
    have hsymm_mul : (⟨(φ₁ * φ₂).1.symm c.1,
        rootedAutSubgroup_map_child (φ₁ * φ₂)⁻¹ c⟩ : T.neighborSet r) =
        ⟨φ₂.1.symm d₁.1, rootedAutSubgroup_map_child φ₂⁻¹ d₁⟩ := by
      apply Subtype.ext; rfl
    have haux : ∀ (e : T.neighborSet r) (he : e = d₁)
        (hlab₁ : canonLabel T hT r c.1 = canonLabel T hT r e.1)
        (hlab₂ : canonLabel T hT r e.1 = canonLabel T hT r (φ₂.1.symm e.1)),
        φ₁.1 (φ₂.1 (childTransport hT (d := ⟨(φ₁ * φ₂).1.symm c.1,
          rootedAutSubgroup_map_child (φ₁ * φ₂)⁻¹ c⟩)
            (canonLabel_symm_child_eq hT (φ₁ * φ₂) c) x).1) =
        φ₁.1 ((childTransport hT (d := ⟨φ₁.1.symm c.1,
          rootedAutSubgroup_map_child φ₁⁻¹ c⟩) (canonLabel_symm_child_eq hT φ₁ c))
          ⟨((childTransport hT hlab₁).symm
            (subtreePullIso hT φ₂ e
              (childTransport hT (d := ⟨φ₂.1.symm e.1,
                rootedAutSubgroup_map_child φ₂⁻¹ e⟩) hlab₂ (childTransport hT hlab₁ x)))).1,
            he ▸ ((childTransport hT hlab₁).symm
              (subtreePullIso hT φ₂ e
                (childTransport hT (d := ⟨φ₂.1.symm e.1,
                  rootedAutSubgroup_map_child φ₂⁻¹ e⟩) hlab₂
                  (childTransport hT hlab₁ x)))).2⟩).1 := by
      intro e he hlab₁ hlab₂; subst he
      congr 1
      have hcancel : ∀ (y : subtreeVerts T hT r d₁.1),
          ((childTransport hT (d := ⟨φ₁.1.symm c.1, rootedAutSubgroup_map_child φ₁⁻¹ c⟩)
            (canonLabel_symm_child_eq hT φ₁ c))
            ⟨((childTransport hT hlab₁).symm y).1,
              ((childTransport hT hlab₁).symm y).2⟩).1 = y.1 := by
        intro y
        rw [childTransport_symm hT hlab₁]
        change ((childTransport hT hlab₁.symm).trans (childTransport hT
          (d := ⟨φ₁.1.symm c.1, rootedAutSubgroup_map_child φ₁⁻¹ c⟩)
          (canonLabel_symm_child_eq hT φ₁ c)) y).1 = y.1
        rw [childTransport_trans, childTransport_self]; rfl
      rw [hcancel]
      dsimp only [subtreePullIso]; congr 1
      have hcomp : ∀ (f : T.neighborSet r)
          (hf : f = ⟨φ₂.1.symm d₁.1, rootedAutSubgroup_map_child φ₂⁻¹ d₁⟩)
          (hlf : canonLabel T hT r c.1 = canonLabel T hT r f.1),
          (childTransport hT hlf x).1 =
          (childTransport hT (d := ⟨φ₂.1.symm d₁.1, rootedAutSubgroup_map_child φ₂⁻¹ d₁⟩)
            hlab₂ (childTransport hT hlab₁ x)).1 := by
        intro f hf hlf; subst hf
        exact (congrArg (fun ψ ↦ (ψ x).1)
          (childTransport_trans hT hlab₁
            (e := ⟨φ₂.1.symm d₁.1, rootedAutSubgroup_map_child φ₂⁻¹ d₁⟩) hlab₂)).symm
      exact hcomp _ hsymm_mul _
    exact haux _ hd₁ _ _
  · funext s; apply Equiv.ext; intro c; apply Subtype.ext; apply Subtype.ext; rfl

/-- **Automorphism Group Semidirect-Product Decomposition**: for any finite rooted tree `(T, r)`,
`rootedAutSubgroup T r` is isomorphic to the semidirect product `(∏ c, Aut(T_c)) ⋊ (∏ C, Perm C)`
of child-subtree automorphism groups and permutations within each child isomorphism class. -/
noncomputable def rootedAutSubgroupMulEquivSemidirect {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    rootedAutSubgroup T r ≃*
      RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r where
  toFun φ := ⟨rootedAutBaseMap hT φ, rootedAutTopMap hT φ⟩
  invFun := rootedAutFromSemidirect hT
  left_inv := rootedAutFromSemidirect_left_inv hT
  right_inv := rootedAutFromSemidirect_right_inv hT
  map_mul' := rootedAutSubgroup_map_mul hT

/-- **Automorphism Group Cardinality Formula**: for a finite tree `T` rooted at `r`,
`|Aut(T, r)| = (∏ c ∈ N(r), |Aut(T_c, c)|) * ∏ s ∈ canon(N(r)), |{c ∈ N(r) | canon(c) = s}|!`. -/
theorem natCard_rootedAutSubgroup_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    Nat.card (rootedAutSubgroup T r) =
      (∏ c : T.neighborSet r,
        Nat.card (rootedAutSubgroup (subtreeGraph T hT r c.1)
          ⟨c.1, self_mem_subtreeVerts hT r c.1⟩)) *
      ∏ s ∈ (T.neighborFinset r).image (canonLabel T hT r),
        ((T.neighborFinset r).filter fun c ↦ canonLabel T hT r c = s).card ! := by
  classical
  let eProd :
      (RootedAutBase T hT r ⋊[rootedAutSemidirectAct T hT r] RootedAutTop T hT r) ≃
      RootedAutBase T hT r × RootedAutTop T hT r :=
    { toFun := fun p ↦ (p.left, p.right)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have himg : ∀ s, (s ∈ (T.neighborFinset r).image (canonLabel T hT r)) ↔
      (∃ c : T.neighborSet r, canonLabel T hT r c.1 = s) := by
    intro s
    simp only [Finset.mem_image, mem_neighborFinset, mem_neighborSet, Subtype.exists]
    exact ⟨fun ⟨c, hc, hcs⟩ ↦ ⟨c, hc, hcs⟩, fun ⟨c, hc, hcs⟩ ↦ ⟨c, hc, hcs⟩⟩
  let eIdx :
      {s : CanonTree // ∃ c : T.neighborSet r, canonLabel T hT r c.1 = s} ≃
      ((T.neighborFinset r).image (canonLabel T hT r)) :=
    { toFun := fun s ↦ ⟨s.1, (himg s.1).mpr s.2⟩
      invFun := fun s ↦ ⟨s.1, (himg s.1).mp s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype {s : CanonTree // ∃ c : T.neighborSet r, canonLabel T hT r c.1 = s} :=
    Fintype.ofEquiv _ eIdx.symm
  have heq : Nat.card (rootedAutSubgroup T r) =
      Nat.card (RootedAutBase T hT r) * Nat.card (RootedAutTop T hT r) := by
    rw [Nat.card_congr (rootedAutSubgroupMulEquivSemidirect hT r).toEquiv,
      Nat.card_congr eProd, Nat.card_prod]
  rw [heq]
  congr 1
  · exact Nat.card_pi
  · rw [Nat.card_pi, ← Finset.prod_coe_sort ((T.neighborFinset r).image (canonLabel T hT r))]
    refine Fintype.prod_equiv eIdx _ _ fun s ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    congr 1
    let eFib :
        {c : T.neighborSet r // canonLabel T hT r c.1 = s.1} ≃
        ((T.neighborFinset r).filter fun c ↦ canonLabel T hT r c = s.1) :=
      { toFun := fun c ↦ ⟨c.1.1, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset T r c.1.1).mpr c.1.2, c.2⟩⟩
        invFun := fun c ↦ ⟨⟨c.1, (mem_neighborFinset T r c.1).mp
          (Finset.mem_filter.mp c.2).1⟩, (Finset.mem_filter.mp c.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl

end AutDecomposition

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma pathGraph3_aut_mid_cases (φ : rootedAutSubgroup (pathGraph 3) 1) :
    φ = 1 ∨ φ.1 = ⟨Equiv.swap 0 2, by decide⟩ := by
  have h1 : φ.1 1 = 1 := φ.2
  have hadj0 : (pathGraph 3).Adj 1 (φ.1 0) := by
    have h01 : (pathGraph 3).Adj 1 0 := by decide
    simpa [h1] using φ.1.map_adj_iff.mpr h01
  have h0 : φ.1 0 = 0 ∨ φ.1 0 = 2 := by
    have hval := (pathGraph_adj).mp hadj0
    rcases fin3_cases (φ.1 0) with h0' | h0' | h0' <;> simp_all
  rcases h0 with h0 | h0
  · left; apply rootedAutSubgroup_ext; intro i
    have h2 : φ.1 2 = 2 := by
      have hn0 : φ.1 2 ≠ φ.1 0 := φ.1.injective.ne (by decide)
      have hn1 : φ.1 2 ≠ φ.1 1 := φ.1.injective.ne (by decide)
      rw [h0] at hn0; rw [h1] at hn1
      rcases fin3_cases (φ.1 2) with h2' | h2' | h2' <;> simp_all
    fin_cases i <;> simp [h0, h1, h2]
  · right; ext i
    have h2 : φ.1 2 = 0 := by
      have hn0 : φ.1 2 ≠ φ.1 0 := φ.1.injective.ne (by decide)
      have hn1 : φ.1 2 ≠ φ.1 1 := φ.1.injective.ne (by decide)
      rw [h0] at hn0; rw [h1] at hn1
      rcases fin3_cases (φ.1 2) with h2' | h2' | h2' <;> simp_all
    fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]

/-- The 3-vertex path rooted at its midpoint `1` has automorphism group of order `2`. -/
theorem natCard_rootedAutSubgroup_pathGraph_three_mid :
    Nat.card (rootedAutSubgroup (pathGraph 3) 1) = 2 := by
  let swap02 : rootedAutSubgroup (pathGraph 3) 1 := ⟨⟨Equiv.swap 0 2, by decide⟩, rfl⟩
  let e : rootedAutSubgroup (pathGraph 3) 1 ≃ Bool :=
    { toFun := fun φ ↦ decide (φ.1 0 = 2)
      invFun := fun b ↦ if b then swap02 else 1
      left_inv := fun φ ↦ by
        rcases pathGraph3_aut_mid_cases φ with rfl | h
        · simp
        · have h0 : φ.1 0 = 2 := by rw [h]; rfl
          simp only [h0, decide_true, ↓reduceIte]
          exact Subtype.ext h.symm
      right_inv := fun b ↦ by cases b <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- In `pathGraph 3` rooted at `1`, the two leaves `0` and `2` lie in the same orbit and share the
same `rootPathLabels`. -/
theorem same_orbit_pathGraph_three_mid_leaves :
    (∃ φ ∈ rootedAutSubgroup (pathGraph 3) 1, φ 0 = 2) ∧
      rootPathLabels (pathGraph 3) (isTree_pathGraph_add_one 2) 1 0 =
        rootPathLabels (pathGraph 3) (isTree_pathGraph_add_one 2) 1 2 := by
  refine ⟨⟨⟨Equiv.swap 0 2, by decide⟩, rfl, rfl⟩, ?_⟩
  exact (same_orbit_rootedAut_iff_rootPathLabels_eq
    (isTree_pathGraph_add_one 2) 1 0 2).mp ⟨⟨Equiv.swap 0 2, by decide⟩, rfl, rfl⟩

/-- The 3-vertex path rooted at an endpoint `0` has trivial automorphism group of order `1`. -/
theorem natCard_rootedAutSubgroup_pathGraph_three_end :
    Nat.card (rootedAutSubgroup (pathGraph 3) 0) = 1 := by
  have huniq : ∀ φ : rootedAutSubgroup (pathGraph 3) 0, φ = 1 := by
    intro φ
    have h0 : φ.1 0 = 0 := φ.2
    have hadj1 : (pathGraph 3).Adj 0 (φ.1 1) := by
      have h01 : (pathGraph 3).Adj 0 1 := by decide
      simpa [h0] using φ.1.map_adj_iff.mpr h01
    have h1 : φ.1 1 = 1 := by
      have hval := (pathGraph_adj).mp hadj1
      rcases fin3_cases (φ.1 1) with h1' | h1' | h1' <;> simp_all
    have h2 : φ.1 2 = 2 := by
      have hn0 : φ.1 2 ≠ φ.1 0 := φ.1.injective.ne (by decide)
      have hn1 : φ.1 2 ≠ φ.1 1 := φ.1.injective.ne (by decide)
      rw [h0] at hn0; rw [h1] at hn1
      rcases fin3_cases (φ.1 2) with h2' | h2' | h2' <;> simp_all
    apply rootedAutSubgroup_ext; intro i; fin_cases i <;> simp [h0, h1, h2]
  let e : rootedAutSubgroup (pathGraph 3) 0 ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ 1
      left_inv := fun φ ↦ (huniq φ).symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]

/-- In `pathGraph 3` rooted at `0`, all three vertices have pairwise distinct `rootPathLabels`. -/
theorem distinct_orbits_pathGraph_three_end :
    Pairwise fun i j : Fin 3 ↦
      rootPathLabels (pathGraph 3) (isTree_pathGraph_add_one 2) 0 i ≠
        rootPathLabels (pathGraph 3) (isTree_pathGraph_add_one 2) 0 j := by
  intro i j hij heq
  obtain ⟨φ, hφ, hφij⟩ :=
    (same_orbit_rootedAut_iff_rootPathLabels_eq (isTree_pathGraph_add_one 2) 0 i j).mpr heq
  have h1 : (⟨φ, hφ⟩ : rootedAutSubgroup (pathGraph 3) 0) = 1 := by
    have hcard := natCard_rootedAutSubgroup_pathGraph_three_end
    exact (Nat.card_eq_one_iff_unique.mp hcard).1.elim _ _
  have hid : φ = Iso.refl := congrArg Subtype.val h1
  rw [hid] at hφij
  exact hij hφij

/-- The 4-vertex star graph centered at `0` has automorphism group of order `3! = 6`. -/
theorem natCard_rootedAutSubgroup_starGraph_four :
    Nat.card (rootedAutSubgroup (starGraph (0 : Fin 4)) 0) = 6 := by
  classical
  let L := {x : Fin 4 // x ≠ 0}
  let e : rootedAutSubgroup (starGraph (0 : Fin 4)) 0 ≃ Equiv.Perm L :=
    { toFun := fun φ ↦
        { toFun := fun x ↦ ⟨φ.1 x.1, fun h ↦ x.2 (φ.1.injective (h.trans φ.2.symm))⟩
          invFun := fun x ↦ ⟨φ.1.symm x.1, fun h ↦
            x.2 (φ.1.symm.injective (h.trans (φ.1.symm_apply_eq.mpr φ.2.symm).symm))⟩
          left_inv := fun x ↦ Subtype.ext (φ.1.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (φ.1.apply_symm_apply x.1) }
      invFun := fun σ ↦
        let f : Fin 4 ≃ Fin 4 :=
          { toFun := fun x ↦ if hx : x = 0 then 0 else (σ ⟨x, hx⟩).1
            invFun := fun y ↦ if hy : y = 0 then 0 else (σ.symm ⟨y, hy⟩).1
            left_inv := fun x ↦ by
              by_cases hx : x = 0
              · simp [hx]
              · simp [hx, (σ ⟨x, hx⟩).2]
            right_inv := fun y ↦ by
              by_cases hy : y = 0
              · simp [hy]
              · simp [hy, (σ.symm ⟨y, hy⟩).2] }
        have hf0 : f 0 = 0 := by simp [f]
        have hfne : ∀ {x : Fin 4} (hx : x ≠ 0), f x ≠ 0 := by
          intro x hx; simp [f, hx, (σ ⟨x, hx⟩).2]
        have hadj : ∀ {u v : Fin 4},
            (starGraph (0 : Fin 4)).Adj (f u) (f v) ↔ (starGraph (0 : Fin 4)).Adj u v := by
          intro u v
          simp only [starGraph_adj, ne_eq, f.injective.eq_iff]
          by_cases hu : u = 0 <;> by_cases hv : v = 0
          · simp [hu, hv]
          · simp [hu, hv, hf0]
          · simp [hu, hv, hf0]
          · simp [hu, hv, hfne hu, hfne hv]
        ⟨⟨f, hadj⟩, hf0⟩
      left_inv := fun φ ↦ by
        apply rootedAutSubgroup_ext; intro x
        by_cases hx : x = 0
        · simp [hx, show φ.1 0 = 0 from φ.2]
        · simp [hx]
      right_inv := fun σ ↦ by ext x; simp [x.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm]
  have hcard : Fintype.card L = 3 := by decide
  rw [hcard]; decide

end Witnesses

end SimpleGraph
