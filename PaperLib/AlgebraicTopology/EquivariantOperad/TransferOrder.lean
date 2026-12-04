module

public import PaperLib.AlgebraicTopology.EquivariantOperad.Defs
public import PaperLib.AlgebraicTopology.EquivariantOperad.LinearIsometries
public import PaperLib.Order.TransferLattice.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.GroupTheory.Coset.Basic

/-!
# Equivariant Subgroup Transfer Orders and the Transfer Functor from $N_\infty$-Operads

This module defines $G$-equivariant subgroup transfer orders
`CategoryTheory.SubgroupTransferOrder G` (transfer orders on the subgroup lattice `Subgroup G`
closed under `G`-conjugation), constructs their bounded complete lattice structure and their order
isomorphism with `Order.TransferOrder (Subgroup G)` when `G` is commutative (or Dedekind),
constructs coset-graph subgroups `cosetGraphSubgroup K H` and their finite-index realizations
`cosetGraphSubgroupEquiv`, proves that `NInftyOperad.toSubgroupTransferOrder` defines a
$G$-transfer order functor `toSubgroupTransferOrderFunctor G : NInftyOperad G ⥤
SubgroupTransferOrder G` inverting weak equivalences and lifting to
`hoNInftyToTransferOrder G : HoNInftyOperad G ⥤ SubgroupTransferOrder G`, and computes
`toSubgroupTransferOrder` on `linearIsometries G`, `trivialLinearIsometries G`, and subsingleton
groups.

## Main declarations

- `CategoryTheory.SubgroupTransferOrder`: $G$-transfer orders on `Subgroup G` with complete API
  (`rel`, `mkOfInf`, `ext_rel`, `le_of_rel`, `rel_refl`, `rel_trans`, `inf_closed`, `conj_closed`).
- `CategoryTheory.SubgroupTransferOrder.instPartialOrder`,
  `CategoryTheory.SubgroupTransferOrder.instCompleteLattice`: partial order, bounded order (`⊥` =
  equality, `⊤` = `≤`), and complete lattice structure on `SubgroupTransferOrder G`.
- `CategoryTheory.SubgroupTransferOrder.dedekindOrderIso`,
  `CategoryTheory.SubgroupTransferOrder.commGroupOrderIso`,
  `CategoryTheory.SubgroupTransferOrder.instUniqueOfSubsingleton`: identifications with
  `Order.TransferOrder (Subgroup G)` for Dedekind and commutative groups, and uniqueness for
  subsingleton groups.
- `CategoryTheory.cosetGraphSubgroup`, `CategoryTheory.cosetGraphSubgroupEquiv`,
  `CategoryTheory.nonempty_fixedPoints_cosetGraph_iff_fin`: coset-graph subgroups for
  `H ⧸ K.subgroupOf H` and finite-index equivalence via `O.toTopGOperad.reindexHomeomorph`.
- `CategoryTheory.NInftyOperad.toSubgroupTransferOrder`,
  `CategoryTheory.toSubgroupTransferOrderFunctor`,
  `CategoryTheory.isInvertedBy_toSubgroupTransferOrderFunctor`,
  `CategoryTheory.hoNInftyToTransferOrder`: the transfer order of an $N_\infty$-operad,
  functoriality, invariance under weak equivalences, and factorization through `HoNInftyOperad G`.
- `CategoryTheory.NInftyOperad.toSubgroupTransferOrder_linearIsometries_rel`,
  `CategoryTheory.NInftyOperad.toSubgroupTransferOrder_linearIsometries`,
  `CategoryTheory.NInftyOperad.toSubgroupTransferOrder_trivialLinearIsometries`: exact evaluations
  on the complete and trivial linear isometries operads.

## Source correspondence

- Standard equivariant transfer-system theory following A. J. Blumberg and M. A. Hill,
  *Operadic multiplications in equivariant spectra, norms, and transfers*, Adv. Math. 285 (2015),
  Section 4, J. Rubin, *Detecting Steiner and linear isometries operads*, Algebr. Geom. Topol. 21
  (2021), Section 3, and E. E. Franchere, K. Ormsby, A. M. Osorno, W. Qin, and R. Waugh,
  *Self-duality of the lattice of transfer systems via weak factorization systems*, Prop. 3.8.
-/

@[expose] public section

namespace CategoryTheory

universe u

section SubgroupTransferOrderDefs

/-- A $G$-equivariant transfer order (transfer system) on the subgroup lattice `Subgroup G` of a
group `G`: a transfer order on `Subgroup G` that is additionally closed under conjugation by all
elements `g : G`. -/
@[ext]
structure SubgroupTransferOrder (G : Type u) [Group G] : Type u where
  /-- The underlying transfer order on the poset `Subgroup G`. -/
  toTransferOrder : Order.TransferOrder (Subgroup G)
  /-- Conjugation closure: `K` transfers to `H` implies `gKg⁻¹` transfers to `gHg⁻¹`. -/
  conj_closed' : ∀ {K H : Subgroup G} (g : G),
    toTransferOrder.rel K H →
    toTransferOrder.rel
      (Subgroup.map (MulAut.conj g).toMonoidHom K)
      (Subgroup.map (MulAut.conj g).toMonoidHom H)

namespace SubgroupTransferOrder

section BasicAPI

variable {G : Type u} [Group G]

/-- The underlying binary relation on `Subgroup G` of a `SubgroupTransferOrder G`. -/
def rel (R : SubgroupTransferOrder G) (K H : Subgroup G) : Prop :=
  R.toTransferOrder.rel K H

/-- Definitional unfolding of `SubgroupTransferOrder.rel`. -/
lemma rel_def (R : SubgroupTransferOrder G) (K H : Subgroup G) :
    R.rel K H = R.toTransferOrder.rel K H := rfl

/-- Evaluation of `(SubgroupTransferOrder.mk T hconj).rel`. -/
@[simp, grind =]
lemma mk_rel (T : Order.TransferOrder (Subgroup G))
    (hconj : ∀ {K H : Subgroup G} (g : G), T.rel K H →
      T.rel (Subgroup.map (MulAut.conj g).toMonoidHom K)
        (Subgroup.map (MulAut.conj g).toMonoidHom H))
    (K H : Subgroup G) :
    (SubgroupTransferOrder.mk T hconj).rel K H ↔ T.rel K H := Iff.rfl

/-- Pointwise extensionality for `SubgroupTransferOrder G`. -/
lemma ext_rel {R₁ R₂ : SubgroupTransferOrder G}
    (h : ∀ K H : Subgroup G, R₁.rel K H ↔ R₂.rel K H) : R₁ = R₂ :=
  SubgroupTransferOrder.ext (Order.TransferOrder.ext_rel h)

/-- Pointwise extensionality equivalence for `SubgroupTransferOrder G`. -/
lemma ext_rel_iff {R₁ R₂ : SubgroupTransferOrder G} :
    R₁ = R₂ ↔ ∀ K H : Subgroup G, R₁.rel K H ↔ R₂.rel K H :=
  ⟨fun h _ _ ↦ h ▸ Iff.rfl, ext_rel⟩

/-- Every related pair of subgroups satisfies `K ≤ H`. -/
theorem le_of_rel (R : SubgroupTransferOrder G) {K H : Subgroup G} (h : R.rel K H) : K ≤ H :=
  R.toTransferOrder.le_of_rel h

/-- Reflexivity of a `SubgroupTransferOrder`. -/
@[simp, grind .]
theorem rel_refl (R : SubgroupTransferOrder G) (H : Subgroup G) : R.rel H H :=
  R.toTransferOrder.rel_refl H

/-- Equality implies relatedness in any `SubgroupTransferOrder`. -/
theorem rel_of_eq (R : SubgroupTransferOrder G) {K H : Subgroup G} (h : K = H) : R.rel K H :=
  R.toTransferOrder.rel_of_eq h

/-- Transitivity of a `SubgroupTransferOrder`. -/
theorem rel_trans (R : SubgroupTransferOrder G) {L K H : Subgroup G}
    (hLK : R.rel L K) (hKH : R.rel K H) : R.rel L H :=
  R.toTransferOrder.rel_trans hLK hKH

/-- `Trans` instance enabling `calc` chains on `R.rel`. -/
instance instTransRel (R : SubgroupTransferOrder G) : Trans R.rel R.rel R.rel where
  trans hLK hKH := R.rel_trans hLK hKH

/-- Antisymmetry of a `SubgroupTransferOrder`. -/
theorem rel_antisymm (R : SubgroupTransferOrder G) {K H : Subgroup G}
    (hKH : R.rel K H) (hHK : R.rel H K) : K = H :=
  R.toTransferOrder.rel_antisymm hKH hHK

/-- Stability under greatest lower bounds for a `SubgroupTransferOrder`. -/
theorem glb_closed (R : SubgroupTransferOrder G) {K H M W : Subgroup G}
    (hKH : R.rel K H) (hMH : M ≤ H) (hglb : IsGLB {K, M} W) : R.rel W M :=
  R.toTransferOrder.glb_closed hKH hMH hglb

/-- Restriction closure: `R.rel K H` and `M ≤ H` imply `R.rel (K ⊓ M) M`. -/
theorem inf_closed (R : SubgroupTransferOrder G) {K H M : Subgroup G}
    (hKH : R.rel K H) (hMH : M ≤ H) : R.rel (K ⊓ M) M :=
  R.toTransferOrder.inf_closed hKH hMH

/-- Conjugation closure: `R.rel K H` implies `R.rel (gKg⁻¹) (gHg⁻¹)`. -/
theorem conj_closed (R : SubgroupTransferOrder G) {K H : Subgroup G} (g : G)
    (hKH : R.rel K H) :
    R.rel (Subgroup.map (MulAut.conj g).toMonoidHom K)
      (Subgroup.map (MulAut.conj g).toMonoidHom H) :=
  R.conj_closed' g hKH

/-- Constructs a `SubgroupTransferOrder G` from a relation satisfying inclusion refinement,
reflexivity, transitivity, meet-restriction closure, and conjugation closure. -/
def mkOfInf (r : Subgroup G → Subgroup G → Prop)
    (hle : ∀ {K H : Subgroup G}, r K H → K ≤ H)
    (hrefl : ∀ H : Subgroup G, r H H)
    (htrans : ∀ {L K H : Subgroup G}, r L K → r K H → r L H)
    (hinf : ∀ {K H M : Subgroup G}, r K H → M ≤ H → r (K ⊓ M) M)
    (hconj : ∀ {K H : Subgroup G} (g : G), r K H →
      r (Subgroup.map (MulAut.conj g).toMonoidHom K)
        (Subgroup.map (MulAut.conj g).toMonoidHom H)) :
    SubgroupTransferOrder G where
  toTransferOrder := Order.TransferOrder.mkOfInf r hle hrefl htrans hinf
  conj_closed' := hconj

/-- Definitional unfolding of `SubgroupTransferOrder.mkOfInf`. -/
lemma mkOfInf_def (r : Subgroup G → Subgroup G → Prop)
    (hle : ∀ {K H : Subgroup G}, r K H → K ≤ H)
    (hrefl : ∀ H : Subgroup G, r H H)
    (htrans : ∀ {L K H : Subgroup G}, r L K → r K H → r L H)
    (hinf : ∀ {K H M : Subgroup G}, r K H → M ≤ H → r (K ⊓ M) M)
    (hconj : ∀ {K H : Subgroup G} (g : G), r K H →
      r (Subgroup.map (MulAut.conj g).toMonoidHom K)
        (Subgroup.map (MulAut.conj g).toMonoidHom H)) :
    (mkOfInf r hle hrefl htrans hinf hconj).rel = r := rfl

/-- Pointwise relation characterization for `SubgroupTransferOrder.mkOfInf`. -/
@[simp, grind =]
lemma mkOfInf_rel (r : Subgroup G → Subgroup G → Prop)
    (hle : ∀ {K H : Subgroup G}, r K H → K ≤ H)
    (hrefl : ∀ H : Subgroup G, r H H)
    (htrans : ∀ {L K H : Subgroup G}, r L K → r K H → r L H)
    (hinf : ∀ {K H M : Subgroup G}, r K H → M ≤ H → r (K ⊓ M) M)
    (hconj : ∀ {K H : Subgroup G} (g : G), r K H →
      r (Subgroup.map (MulAut.conj g).toMonoidHom K)
        (Subgroup.map (MulAut.conj g).toMonoidHom H))
    (K H : Subgroup G) :
    (mkOfInf r hle hrefl htrans hinf hconj).rel K H ↔ r K H := Iff.rfl

end BasicAPI

section CompleteLattice

variable {G : Type u} [Group G]

/-- Refinement partial order on `SubgroupTransferOrder G`: `R₁ ≤ R₂` iff `R₁.rel K H → R₂.rel K H`.
-/
instance instPartialOrder : PartialOrder (SubgroupTransferOrder G) where
  le R₁ R₂ := ∀ ⦃K H : Subgroup G⦄, R₁.rel K H → R₂.rel K H
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := ext_rel fun _ _ ↦ ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩

/-- Definitional characterization of `≤` on `SubgroupTransferOrder G`. -/
lemma le_def {R₁ R₂ : SubgroupTransferOrder G} :
    R₁ ≤ R₂ ↔ ∀ ⦃K H : Subgroup G⦄, R₁.rel K H → R₂.rel K H := Iff.rfl

/-- Strict order characterization on `SubgroupTransferOrder G`. -/
lemma lt_iff_exists_not_rel {R₁ R₂ : SubgroupTransferOrder G} :
    R₁ < R₂ ↔ R₁ ≤ R₂ ∧ ∃ K H : Subgroup G, R₂.rel K H ∧ ¬ R₁.rel K H := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  push Not
  rfl

/-- Order embedding forgetting conjugation closure to `Order.TransferOrder (Subgroup G)`. -/
def toTransferOrderHom : SubgroupTransferOrder G ↪o Order.TransferOrder (Subgroup G) where
  toFun := SubgroupTransferOrder.toTransferOrder
  inj' _ _ h := SubgroupTransferOrder.ext h
  map_rel_iff' := Iff.rfl

/-- Evaluation of `SubgroupTransferOrder.toTransferOrderHom`. -/
@[simp, grind =]
lemma toTransferOrderHom_apply (R : SubgroupTransferOrder G) :
    toTransferOrderHom R = R.toTransferOrder := rfl

/-- Discrete $G$-transfer order `⊥` relating only equal subgroups. -/
instance instBot : Bot (SubgroupTransferOrder G) where
  bot :=
    { toTransferOrder := ⊥
      conj_closed' := fun {K H} g hKH ↦ by
        rw [Order.TransferOrder.bot_rel] at hKH ⊢
        exact congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) hKH }

/-- Complete $G$-transfer order `⊤` given by subgroup inclusion `≤`. -/
instance instTop : Top (SubgroupTransferOrder G) where
  top :=
    { toTransferOrder := ⊤
      conj_closed' := fun {K H} g hKH ↦ by
        rw [Order.TransferOrder.top_rel] at hKH ⊢
        exact Subgroup.map_mono hKH }

/-- `Inhabited` instance on `SubgroupTransferOrder G` via `⊥`. -/
instance instInhabited : Inhabited (SubgroupTransferOrder G) := ⟨⊥⟩

/-- Pointwise relation characterization for `⊥ : SubgroupTransferOrder G`. -/
@[simp, grind =]
lemma bot_rel (K H : Subgroup G) : (⊥ : SubgroupTransferOrder G).rel K H ↔ K = H :=
  Iff.rfl

/-- Pointwise relation characterization for `⊤ : SubgroupTransferOrder G`. -/
@[simp, grind =]
lemma top_rel (K H : Subgroup G) : (⊤ : SubgroupTransferOrder G).rel K H ↔ K ≤ H :=
  Iff.rfl

/-- Underlying `Order.TransferOrder` of `⊥ : SubgroupTransferOrder G` is `⊥`. -/
@[simp, grind =]
lemma toTransferOrder_bot :
    (⊥ : SubgroupTransferOrder G).toTransferOrder = ⊥ := rfl

/-- Underlying `Order.TransferOrder` of `⊤ : SubgroupTransferOrder G` is `⊤`. -/
@[simp, grind =]
lemma toTransferOrder_top :
    (⊤ : SubgroupTransferOrder G).toTransferOrder = ⊤ := rfl

/-- Binary meet (intersection) of $G$-transfer orders. -/
instance instMin : Min (SubgroupTransferOrder G) where
  min R₁ R₂ :=
    { toTransferOrder := R₁.toTransferOrder ⊓ R₂.toTransferOrder
      conj_closed' := fun {K H} g hKH ↦ by
        rw [Order.TransferOrder.inf_rel] at hKH ⊢
        exact ⟨R₁.conj_closed g hKH.1, R₂.conj_closed g hKH.2⟩ }

/-- Pointwise relation characterization for `R₁ ⊓ R₂`. -/
@[simp, grind =]
lemma inf_rel (R₁ R₂ : SubgroupTransferOrder G) (K H : Subgroup G) :
    (R₁ ⊓ R₂).rel K H ↔ R₁.rel K H ∧ R₂.rel K H := Iff.rfl

/-- Underlying `Order.TransferOrder` of `R₁ ⊓ R₂` is `R₁.toTransferOrder ⊓ R₂.toTransferOrder`. -/
@[simp, grind =]
lemma toTransferOrder_inf (R₁ R₂ : SubgroupTransferOrder G) :
    (R₁ ⊓ R₂).toTransferOrder = R₁.toTransferOrder ⊓ R₂.toTransferOrder := rfl

/-- Arbitrary infimum of a set of $G$-transfer orders, intersecting with `≤` so `sInf ∅ = ⊤`. -/
instance instInfSet : InfSet (SubgroupTransferOrder G) where
  sInf S :=
    { toTransferOrder :=
        { rel := fun K H ↦ K ≤ H ∧ ∀ R ∈ S, R.rel K H
          le_of_rel' := fun h ↦ h.1
          refl' := fun H ↦ ⟨le_rfl, fun R _ ↦ R.rel_refl H⟩
          trans' := fun h₁ h₂ ↦
            ⟨h₁.1.trans h₂.1, fun R hR ↦ R.rel_trans (h₁.2 R hR) (h₂.2 R hR)⟩
          glb_closed' := fun hKH hMH hglb ↦
            ⟨hglb.1 (Set.mem_insert_of_mem _ rfl),
              fun R hR ↦ R.glb_closed (hKH.2 R hR) hMH hglb⟩ }
      conj_closed' := fun g hKH ↦
        ⟨Subgroup.map_mono hKH.1, fun R hR ↦ R.conj_closed g (hKH.2 R hR)⟩ }

/-- Pointwise relation characterization for `sInf S`. -/
@[simp, grind =]
lemma sInf_rel (S : Set (SubgroupTransferOrder G)) (K H : Subgroup G) :
    (sInf S).rel K H ↔ K ≤ H ∧ ∀ R ∈ S, R.rel K H := Iff.rfl

/-- On a nonempty family of $G$-transfer orders, `sInf S` is pure pointwise intersection. -/
lemma sInf_rel_of_nonempty {S : Set (SubgroupTransferOrder G)} (hS : S.Nonempty)
    (K H : Subgroup G) :
    (sInf S).rel K H ↔ ∀ R ∈ S, R.rel K H :=
  ⟨fun h ↦ h.2, fun h ↦ let ⟨R, hR⟩ := hS; ⟨R.le_of_rel (h R hR), h⟩⟩

/-- Complete lattice (and bounded order) structure on `SubgroupTransferOrder G`. -/
instance instCompleteLattice : CompleteLattice (SubgroupTransferOrder G) where
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top R _ _ h := R.le_of_rel h
  bot := ⊥
  bot_le R _ _ h := h ▸ R.rel_refl _
  __ := completeLatticeOfInf (SubgroupTransferOrder G) fun S ↦
    ⟨fun R hR _ _ h ↦ (sInf_rel S _ _).mp h |>.2 R hR,
      fun B hB _ _ h ↦ (sInf_rel S _ _).mpr ⟨B.le_of_rel h, fun _ hR ↦ hB hR h⟩⟩

/-- Definitional characterization of `sSup S` on `SubgroupTransferOrder G` as
`sInf (upperBounds S)`. -/
lemma sSup_def (S : Set (SubgroupTransferOrder G)) :
    sSup S = sInf (upperBounds S) := rfl

/-- Definitional characterization of `R₁ ⊔ R₂` on `SubgroupTransferOrder G` as the infimum of
upper bounds. -/
lemma sup_def (R₁ R₂ : SubgroupTransferOrder G) :
    R₁ ⊔ R₂ = sInf {R : SubgroupTransferOrder G | R₁ ≤ R ∧ R₂ ≤ R} := rfl

/-- Pointwise relation characterization for `⨅ i, f i`. -/
@[simp, grind =]
lemma iInf_rel {ι : Sort*} (f : ι → SubgroupTransferOrder G) (K H : Subgroup G) :
    (⨅ i, f i).rel K H ↔ K ≤ H ∧ ∀ i, (f i).rel K H := by
  simp [iInf]

/-- Pointwise relation characterization for `sSup S` via upper bounds. -/
lemma sSup_rel (S : Set (SubgroupTransferOrder G)) (K H : Subgroup G) :
    (sSup S).rel K H ↔ ∀ R : SubgroupTransferOrder G, (∀ R' ∈ S, R' ≤ R) → R.rel K H := by
  have hne : (upperBounds S).Nonempty := ⟨⊤, fun _ _ ↦ le_top⟩
  rw [sSup_def, sInf_rel_of_nonempty hne]
  rfl

/-- Pointwise relation characterization for `R₁ ⊔ R₂` via upper bounds. -/
lemma sup_rel (R₁ R₂ : SubgroupTransferOrder G) (K H : Subgroup G) :
    (R₁ ⊔ R₂).rel K H ↔ ∀ R : SubgroupTransferOrder G, R₁ ≤ R → R₂ ≤ R → R.rel K H := by
  have hne : {R : SubgroupTransferOrder G | R₁ ≤ R ∧ R₂ ≤ R}.Nonempty := ⟨⊤, le_top, le_top⟩
  rw [sup_def, sInf_rel_of_nonempty hne]
  simp

/-- For any Dedekind group (a group in which every subgroup is normal / conjugation-invariant),
`SubgroupTransferOrder G` is order-isomorphic to `Order.TransferOrder (Subgroup G)`. -/
def dedekindOrderIso (hded : ∀ (K : Subgroup G) (g : G),
    Subgroup.map (MulAut.conj g).toMonoidHom K = K) :
    SubgroupTransferOrder G ≃o Order.TransferOrder (Subgroup G) where
  toFun := SubgroupTransferOrder.toTransferOrder
  invFun T :=
    { toTransferOrder := T
      conj_closed' := fun {K H} g hKH ↦ by
        rw [hded K g, hded H g]
        exact hKH }
  left_inv _ := SubgroupTransferOrder.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `SubgroupTransferOrder.dedekindOrderIso`. -/
@[simp, grind =]
lemma dedekindOrderIso_apply
    (hded : ∀ (K : Subgroup G) (g : G), Subgroup.map (MulAut.conj g).toMonoidHom K = K)
    (R : SubgroupTransferOrder G) :
    dedekindOrderIso hded R = R.toTransferOrder := rfl

/-- Underlying relation of `SubgroupTransferOrder.dedekindOrderIso.symm T`. -/
@[simp, grind =]
lemma dedekindOrderIso_symm_rel
    (hded : ∀ (K : Subgroup G) (g : G), Subgroup.map (MulAut.conj g).toMonoidHom K = K)
    (T : Order.TransferOrder (Subgroup G)) (K H : Subgroup G) :
    ((dedekindOrderIso hded).symm T).rel K H ↔ T.rel K H := Iff.rfl

/-- When `G` is a subsingleton, `SubgroupTransferOrder G` has a unique element (`⊥ = ⊤`). -/
instance instUniqueOfSubsingleton [Subsingleton G] :
    Unique (SubgroupTransferOrder G) where
  default := ⊥
  uniq R := ext_rel fun K H ↦ by
    have hKH : K = H := Subsingleton.elim K H
    subst hKH
    simp

/-- When `G` is a subsingleton, `⊥ = ⊤` in `SubgroupTransferOrder G`. -/
theorem bot_eq_top_of_subsingleton [Subsingleton G] :
    (⊥ : SubgroupTransferOrder G) = ⊤ :=
  Subsingleton.elim _ _

end CompleteLattice

section CommGroup

/-- For any commutative group `G`, `SubgroupTransferOrder G` is order-isomorphic to
`Order.TransferOrder (Subgroup G)`. -/
def commGroupOrderIso (G : Type u) [CommGroup G] :
    SubgroupTransferOrder G ≃o Order.TransferOrder (Subgroup G) :=
  dedekindOrderIso fun K g ↦ by
    ext x
    simp [Subgroup.mem_map, mul_assoc]

/-- Forward evaluation of `SubgroupTransferOrder.commGroupOrderIso`. -/
@[simp, grind =]
lemma commGroupOrderIso_apply {G : Type u} [CommGroup G] (R : SubgroupTransferOrder G) :
    commGroupOrderIso G R = R.toTransferOrder := rfl

/-- Underlying relation of `(SubgroupTransferOrder.commGroupOrderIso G).symm T`. -/
@[simp, grind =]
lemma commGroupOrderIso_symm_rel {G : Type u} [CommGroup G]
    (T : Order.TransferOrder (Subgroup G)) (K H : Subgroup G) :
    ((commGroupOrderIso G).symm T).rel K H ↔ T.rel K H := Iff.rfl

end CommGroup

end SubgroupTransferOrder

end SubgroupTransferOrderDefs

section CosetGraphSubgroup

variable {G : Type u} [Group G]

/-- Homomorphism `H →* G × Equiv.Perm (H ⧸ K.subgroupOf H)` pairing the subgroup inclusion
`H.subtype` with the left-multiplication permutation representation of `H` on `H ⧸ K.subgroupOf H`.
-/
def cosetGraphHom (K H : Subgroup G) : H →* G × Equiv.Perm (H ⧸ K.subgroupOf H) :=
  MonoidHom.prod H.subtype (MulAction.toPermHom H (H ⧸ K.subgroupOf H))

/-- Graph subgroup of `G × Equiv.Perm (H ⧸ K.subgroupOf H)` associated to the left `H`-set
`H ⧸ K.subgroupOf H`. -/
def cosetGraphSubgroup (K H : Subgroup G) : Subgroup (G × Equiv.Perm (H ⧸ K.subgroupOf H)) :=
  (cosetGraphHom K H).range

/-- Definitional unfolding of `cosetGraphSubgroup`. -/
lemma cosetGraphSubgroup_def (K H : Subgroup G) :
    cosetGraphSubgroup K H =
      (MonoidHom.prod H.subtype (MulAction.toPermHom H (H ⧸ K.subgroupOf H))).range := rfl

/-- Membership characterization for `cosetGraphSubgroup K H`. -/
@[simp, grind =]
lemma mem_cosetGraphSubgroup_iff (K H : Subgroup G)
    (p : G × Equiv.Perm (H ⧸ K.subgroupOf H)) :
    p ∈ cosetGraphSubgroup K H ↔
      ∃ h : H, (h : G) = p.1 ∧ MulAction.toPermHom H (H ⧸ K.subgroupOf H) h = p.2 := by
  simp only [cosetGraphSubgroup, cosetGraphHom, MonoidHom.mem_range, MonoidHom.prod_apply,
    Subgroup.coe_subtype, Prod.ext_iff]

/-- Transported graph subgroup of `G × Equiv.Perm I` along a bijection
`e : (H ⧸ K.subgroupOf H) ≃ I`. -/
def cosetGraphSubgroupEquiv {K H : Subgroup G} {I : Type*}
    (e : (H ⧸ K.subgroupOf H) ≃ I) : Subgroup (G × Equiv.Perm I) :=
  (MonoidHom.prod H.subtype
    ((Equiv.permCongrHom e).toMonoidHom.comp
      (MulAction.toPermHom H (H ⧸ K.subgroupOf H)))).range

/-- Definitional unfolding of `cosetGraphSubgroupEquiv`. -/
lemma cosetGraphSubgroupEquiv_def {K H : Subgroup G} {I : Type*}
    (e : (H ⧸ K.subgroupOf H) ≃ I) :
    cosetGraphSubgroupEquiv e =
      (MonoidHom.prod H.subtype
        ((Equiv.permCongrHom e).toMonoidHom.comp
          (MulAction.toPermHom H (H ⧸ K.subgroupOf H)))).range := rfl

/-- Membership characterization for `cosetGraphSubgroupEquiv e`. -/
@[simp, grind =]
lemma mem_cosetGraphSubgroupEquiv_iff {K H : Subgroup G} {I : Type*}
    (e : (H ⧸ K.subgroupOf H) ≃ I) (p : G × Equiv.Perm I) :
    p ∈ cosetGraphSubgroupEquiv e ↔
      ∃ h : H, (h : G) = p.1 ∧
        Equiv.permCongr e (MulAction.toPermHom H (H ⧸ K.subgroupOf H) h) = p.2 := by
  simp only [cosetGraphSubgroupEquiv, MonoidHom.mem_range, MonoidHom.prod_apply,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, Prod.ext_iff]
  rfl

/-- Along `Equiv.refl (H ⧸ K.subgroupOf H)`, `cosetGraphSubgroupEquiv` equals
`cosetGraphSubgroup K H`. -/
@[simp, grind =]
lemma cosetGraphSubgroupEquiv_refl (K H : Subgroup G) :
    cosetGraphSubgroupEquiv (Equiv.refl (H ⧸ K.subgroupOf H)) = cosetGraphSubgroup K H := by
  ext p
  simp only [mem_cosetGraphSubgroupEquiv_iff, mem_cosetGraphSubgroup_iff]
  constructor <;>
    · rintro ⟨h, hh1, hh2⟩
      refine ⟨h, hh1, ?_⟩
      simpa [← Equiv.Perm.one_def] using hh2

/-- Every `cosetGraphSubgroupEquiv e` is a graph subgroup: `(1, σ) ∈ cosetGraphSubgroupEquiv e`
implies `σ = 1`. -/
theorem eq_one_of_one_mem_cosetGraphSubgroupEquiv {K H : Subgroup G} {I : Type*}
    (e : (H ⧸ K.subgroupOf H) ≃ I) (σ : Equiv.Perm I)
    (hmem : ((1 : G), σ) ∈ cosetGraphSubgroupEquiv e) : σ = 1 := by
  rcases (mem_cosetGraphSubgroupEquiv_iff e ((1 : G), σ)).mp hmem with ⟨h, hh1, hh2⟩
  have h1 : h = 1 := Subtype.ext hh1
  subst h1
  rw [map_one] at hh2
  ext x
  have hx := Equiv.Perm.ext_iff.mp hh2 x
  simpa [Equiv.permCongr_apply] using hx.symm

/-- Compatibility of `O.toTopGOperad.reindex` with `(G × Equiv.Perm I)` scalar multiplication via
`Equiv.permCongr`. -/
theorem prod_permCongr_smul_reindex {O : NInftyOperad G} {I I' : Type} [Finite I] [Finite I']
    (f : I' ≃ I) (g : G) (σ : Equiv.Perm I) (θ : O.Op I) :
    (g, Equiv.permCongr f.symm σ) • O.toTopGOperad.reindex f θ =
      O.toTopGOperad.reindex f ((g, σ) • θ) := by
  change g • O.toTopGOperad.reindex (Equiv.permCongr f.symm σ)⁻¹ (O.toTopGOperad.reindex f θ) =
    O.toTopGOperad.reindex f (g • O.toTopGOperad.reindex σ⁻¹ θ)
  rw [← O.toTopGOperad.smul_reindex, ← O.toTopGOperad.reindex_trans,
    ← O.toTopGOperad.reindex_trans]
  congr 1
  apply congrArg (fun e ↦ O.toTopGOperad.reindex e θ)
  ext x
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
  have h1 : (f.symm.permCongr σ) (f.symm (σ.symm (f x))) = x := by
    simp [Equiv.permCongr_apply]
  exact (congrArg f ((f.symm.permCongr σ).symm_apply_eq.mpr h1.symm)).trans
    (f.apply_symm_apply _)

private lemma cosetGraphSubgroupEquiv_mem_iff_permCongr {K H : Subgroup G} {I I' : Type*}
    (e : (H ⧸ K.subgroupOf H) ≃ I) (e' : (H ⧸ K.subgroupOf H) ≃ I') (g : G)
    (σ' : Equiv.Perm I') :
    (g, σ') ∈ cosetGraphSubgroupEquiv e' ↔
      (g, Equiv.permCongr (e'.symm.trans e) σ') ∈ cosetGraphSubgroupEquiv e := by
  simp only [mem_cosetGraphSubgroupEquiv_iff]
  constructor
  · rintro ⟨h, hh1, hσ⟩
    refine ⟨h, hh1, ?_⟩
    ext x
    have hx := Equiv.Perm.ext_iff.mp hσ (e' (e.symm x))
    simpa [Equiv.permCongr_apply] using congrArg (e ∘ e'.symm) hx
  · rintro ⟨h, hh1, hσ⟩
    refine ⟨h, hh1, ?_⟩
    ext y
    have hy := Equiv.Perm.ext_iff.mp hσ (e (e'.symm y))
    simpa [Equiv.permCongr_apply] using congrArg (e' ∘ e.symm) hy

/-- Reindexing along `e'.symm.trans e` maps `cosetGraphSubgroupEquiv e`-fixed operations into
`cosetGraphSubgroupEquiv e'`-fixed operations. -/
theorem fixedPointsCosetGraphEquiv_toFun_mem (O : NInftyOperad G)
    {K H : Subgroup G} {I I' : Type} [Finite I] [Finite I']
    (e : (H ⧸ K.subgroupOf H) ≃ I) (e' : (H ⧸ K.subgroupOf H) ≃ I')
    (θ : MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op I)) :
    O.toTopGOperad.reindexHomeomorph (e'.symm.trans e) θ.1 ∈
      MulAction.fixedPoints (cosetGraphSubgroupEquiv e') (O.Op I') := by
  rintro ⟨⟨g, σ'⟩, hmem⟩
  have hmem' : (g, Equiv.permCongr (e'.symm.trans e) σ') ∈ cosetGraphSubgroupEquiv e :=
    (cosetGraphSubgroupEquiv_mem_iff_permCongr e e' g σ').mp hmem
  have hfix := θ.2 ⟨(g, Equiv.permCongr (e'.symm.trans e) σ'), hmem'⟩
  change (g, Equiv.permCongr (e'.symm.trans e) σ') • θ.1 = θ.1 at hfix
  change (g, σ') • O.toTopGOperad.reindex (e'.symm.trans e) θ.1 =
    O.toTopGOperad.reindex (e'.symm.trans e) θ.1
  have hσeq : Equiv.permCongr (e'.symm.trans e).symm
      (Equiv.permCongr (e'.symm.trans e) σ') = σ' := by
    ext y; simp
  rw [← hσeq, prod_permCongr_smul_reindex, hfix]

/-- Inverse reindexing along `(e'.symm.trans e).symm` maps `cosetGraphSubgroupEquiv e'`-fixed
operations into `cosetGraphSubgroupEquiv e`-fixed operations. -/
theorem fixedPointsCosetGraphEquiv_invFun_mem (O : NInftyOperad G)
    {K H : Subgroup G} {I I' : Type} [Finite I] [Finite I']
    (e : (H ⧸ K.subgroupOf H) ≃ I) (e' : (H ⧸ K.subgroupOf H) ≃ I')
    (θ' : MulAction.fixedPoints (cosetGraphSubgroupEquiv e') (O.Op I')) :
    (O.toTopGOperad.reindexHomeomorph (e'.symm.trans e)).symm θ'.1 ∈
      MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op I) := by
  rintro ⟨⟨g, σ⟩, hmem⟩
  have hmem' : (g, Equiv.permCongr (e'.symm.trans e).symm σ) ∈
      cosetGraphSubgroupEquiv e' := by
    rw [cosetGraphSubgroupEquiv_mem_iff_permCongr e e']
    have hσeq : Equiv.permCongr (e'.symm.trans e)
        (Equiv.permCongr (e'.symm.trans e).symm σ) = σ := by
      ext x; simp
    rwa [hσeq]
  have hfix := θ'.2 ⟨(g, Equiv.permCongr (e'.symm.trans e).symm σ), hmem'⟩
  change (g, Equiv.permCongr (e'.symm.trans e).symm σ) • θ'.1 = θ'.1 at hfix
  change (g, σ) • O.toTopGOperad.reindex (e'.symm.trans e).symm θ'.1 =
    O.toTopGOperad.reindex (e'.symm.trans e).symm θ'.1
  have hσeq : Equiv.permCongr (e'.symm.trans e)
      (Equiv.permCongr (e'.symm.trans e).symm σ) = σ := by
    ext x; simp
  rw [← hσeq]
  simpa using (prod_permCongr_smul_reindex (O := O) (e'.symm.trans e).symm g
    (Equiv.permCongr (e'.symm.trans e).symm σ) θ'.1).trans
    (congrArg (O.toTopGOperad.reindex (e'.symm.trans e).symm) hfix)

/-- Homeomorphism between `cosetGraphSubgroupEquiv`-fixed-point spaces induced by reindexing
between finite label sets `I` and `I'` via `O.toTopGOperad.reindexHomeomorph (e'.symm.trans e)`.
-/
def fixedPointsCosetGraphEquivHomeomorph (O : NInftyOperad G) {K H : Subgroup G}
    {I I' : Type} [Finite I] [Finite I']
    (e : (H ⧸ K.subgroupOf H) ≃ I) (e' : (H ⧸ K.subgroupOf H) ≃ I') :
    MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op I) ≃ₜ
      MulAction.fixedPoints (cosetGraphSubgroupEquiv e') (O.Op I') where
  toFun θ :=
    ⟨O.toTopGOperad.reindexHomeomorph (e'.symm.trans e) θ.1,
      fixedPointsCosetGraphEquiv_toFun_mem O e e' θ⟩
  invFun θ' :=
    ⟨(O.toTopGOperad.reindexHomeomorph (e'.symm.trans e)).symm θ'.1,
      fixedPointsCosetGraphEquiv_invFun_mem O e e' θ'⟩
  left_inv θ := Subtype.ext
    ((O.toTopGOperad.reindexHomeomorph (e'.symm.trans e)).symm_apply_apply θ.1)
  right_inv θ' := Subtype.ext
    ((O.toTopGOperad.reindexHomeomorph (e'.symm.trans e)).apply_symm_apply θ'.1)
  continuous_toFun :=
    ((O.toTopGOperad.reindexHomeomorph (e'.symm.trans e)).continuous.comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((O.toTopGOperad.reindexHomeomorph (e'.symm.trans e)).symm.continuous.comp
      continuous_subtype_val).subtype_mk _

end CosetGraphSubgroup

section CosetGraphFin

/-- For a group `G : Type` and subgroups `K, H : Subgroup G` with finite quotient
`H ⧸ K.subgroupOf H`, any bijection `e : (H ⧸ K.subgroupOf H) ≃ Fin m` induces a homeomorphism
between the `cosetGraphSubgroup K H`-fixed points in `O.Op (H ⧸ K.subgroupOf H)` and the
`cosetGraphSubgroupEquiv e`-fixed points in `O.Op (Fin m)`. -/
def fixedPointsCosetGraphFinHomeomorph {G : Type} [Group G] (O : NInftyOperad G)
    {K H : Subgroup G} [Finite (H ⧸ K.subgroupOf H)] {m : ℕ}
    (e : (H ⧸ K.subgroupOf H) ≃ Fin m) :
    MulAction.fixedPoints (cosetGraphSubgroup K H) (O.Op (H ⧸ K.subgroupOf H)) ≃ₜ
      MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op (Fin m)) :=
  let S₁ : Set (O.Op (H ⧸ K.subgroupOf H)) :=
    MulAction.fixedPoints (cosetGraphSubgroup K H) (O.Op (H ⧸ K.subgroupOf H))
  let S₂ : Set (O.Op (H ⧸ K.subgroupOf H)) :=
    MulAction.fixedPoints (cosetGraphSubgroupEquiv (Equiv.refl (H ⧸ K.subgroupOf H)))
      (O.Op (H ⧸ K.subgroupOf H))
  have hS : S₁ = S₂ := by
    dsimp only [S₁, S₂]
    rw [cosetGraphSubgroupEquiv_refl]
  (Homeomorph.setCongr hS).trans
    (fixedPointsCosetGraphEquivHomeomorph O (Equiv.refl (H ⧸ K.subgroupOf H)) e)

/-- For any bijection `e : (H ⧸ K.subgroupOf H) ≃ Fin m`, nonemptiness of
`cosetGraphSubgroup K H`-fixed points in `O.Op (H ⧸ K.subgroupOf H)` is equivalent to
nonemptiness of `cosetGraphSubgroupEquiv e`-fixed points in `O.Op (Fin m)` via
`O.toTopGOperad.reindexHomeomorph e`. -/
theorem nonempty_fixedPoints_cosetGraph_iff_fin {G : Type} [Group G] (O : NInftyOperad G)
    {K H : Subgroup G} [Finite (H ⧸ K.subgroupOf H)] {m : ℕ}
    (e : (H ⧸ K.subgroupOf H) ≃ Fin m) :
    Nonempty (MulAction.fixedPoints (cosetGraphSubgroup K H) (O.Op (H ⧸ K.subgroupOf H))) ↔
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op (Fin m))) :=
  (fixedPointsCosetGraphFinHomeomorph O e).toEquiv.nonempty_congr

end CosetGraphFin

section NInftyToSubgroupTransferOrder

variable {G : Type u} [Group G]

private lemma nonempty_fixedPoints_of_equiv {O : NInftyOperad G} {K H : Subgroup G}
    {I I' : Type} [Finite I] [Finite I']
    {e : (H ⧸ K.subgroupOf H) ≃ I} (e' : (H ⧸ K.subgroupOf H) ≃ I')
    (h : Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op I))) :
    Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e') (O.Op I')) :=
  (fixedPointsCosetGraphEquivHomeomorph O e e').toEquiv.nonempty_congr.mp h

/-- Reflexivity witness for coset-graph fixed points: on `H ⧸ H.subgroupOf H`, every
$N_\infty$-operad `O` admits a `cosetGraphSubgroupEquiv`-fixed unary operation. -/
theorem fixedPoints_cosetGraph_refl (O : NInftyOperad G) (H : Subgroup G) :
    ∃ (m : ℕ) (e : (H ⧸ H.subgroupOf H) ≃ Fin m),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op (Fin m))) := by
  let _ : Unique (H ⧸ H.subgroupOf H) :=
    { default := QuotientGroup.mk (1 : H)
      uniq := fun q ↦ _root_.Quotient.inductionOn' q fun h ↦
        QuotientGroup.eq.mpr (by simp) }
  let e : (H ⧸ H.subgroupOf H) ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ QuotientGroup.mk (1 : H)
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  obtain ⟨θ, hθ⟩ := O.nonempty_fixedPoints_group (I := Fin 1)
  refine ⟨1, e, ⟨⟨θ, fun ⟨⟨g, σ⟩, hmem⟩ ↦ ?_⟩⟩⟩
  rcases (mem_cosetGraphSubgroupEquiv_iff e (g, σ)).mp hmem with ⟨h, hh1, _⟩
  dsimp only at hh1
  subst hh1
  have hσ1 : σ = 1 := Subsingleton.elim σ 1
  change (h.1, σ) • θ = θ
  rw [hσ1, TopGOperad.prod_mk_smul, inv_one, Equiv.Perm.one_def, O.toTopGOperad.reindex_refl]
  exact hθ h.1

private noncomputable def splitQuotRep {K H : Subgroup G} {I : Type}
    (e : (H ⧸ K.subgroupOf H) ≃ I) (i : I) : H :=
  _root_.Quotient.out (e.symm i)

private lemma splitQuotRep_mk {K H : Subgroup G} {I : Type}
    (e : (H ⧸ K.subgroupOf H) ≃ I) (i : I) :
    (splitQuotRep e i : H ⧸ K.subgroupOf H) = e.symm i :=
  QuotientGroup.out_eq' (e.symm i)

private lemma splitQuotRep_inv_mul_mem {K H : Subgroup G} {I : Type}
    (e : (H ⧸ K.subgroupOf H) ≃ I) (h : H) :
    ((splitQuotRep e (e (h : H ⧸ K.subgroupOf H)))⁻¹ * h : G) ∈ K := by
  have hq : ((splitQuotRep e (e (h : H ⧸ K.subgroupOf H)) : H) : H ⧸ K.subgroupOf H) =
      (h : H ⧸ K.subgroupOf H) := by
    rw [splitQuotRep_mk, e.symm_apply_apply]
  exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)

private noncomputable def splitQuotEquiv {L K H : Subgroup G} (hLK : L ≤ K) (hKH : K ≤ H)
    {I₁ I₂ : Type} (e₁ : (K ⧸ L.subgroupOf K) ≃ I₁) (e₂ : (H ⧸ K.subgroupOf H) ≃ I₂) :
    (H ⧸ L.subgroupOf H) ≃ Σ _ : I₂, I₁ where
  toFun q := _root_.Quotient.liftOn' q
    (fun h ↦ ⟨e₂ (h : H ⧸ K.subgroupOf H),
      e₁ ((⟨((splitQuotRep e₂ (e₂ (h : H ⧸ K.subgroupOf H)))⁻¹ * h : G),
        splitQuotRep_inv_mul_mem e₂ h⟩ : K) : K ⧸ L.subgroupOf K)⟩)
    fun h₁ h₂ hrel ↦ by
      have hmemL : (h₁⁻¹ * h₂ : G) ∈ L :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
      have hqK : (h₁ : H ⧸ K.subgroupOf H) = (h₂ : H ⧸ K.subgroupOf H) :=
        QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (hLK hmemL))
      have hi : e₂ (h₁ : H ⧸ K.subgroupOf H) = e₂ (h₂ : H ⧸ K.subgroupOf H) :=
        congrArg e₂ hqK
      refine Sigma.ext hi (heq_of_eq (congrArg e₁ (QuotientGroup.eq.mpr ?_)))
      rw [Subgroup.mem_subgroupOf]
      change (((splitQuotRep e₂ (e₂ (h₁ : H ⧸ K.subgroupOf H)) : G)⁻¹ * h₁)⁻¹ *
        ((splitQuotRep e₂ (e₂ (h₂ : H ⧸ K.subgroupOf H)) : G)⁻¹ * h₂)) ∈ L
      rw [hi, mul_inv_rev, inv_inv, mul_assoc,
        ← mul_assoc (splitQuotRep e₂ (e₂ (h₂ : H ⧸ K.subgroupOf H)) : G) _ h₂,
        mul_inv_cancel, one_mul]
      exact hmemL
  invFun p :=
    ((splitQuotRep e₂ p.1 * ⟨(_root_.Quotient.out (e₁.symm p.2) : K).1,
      hKH (_root_.Quotient.out (e₁.symm p.2) : K).2⟩ : H) : H ⧸ L.subgroupOf H)
  left_inv q := _root_.Quotient.inductionOn' q fun h ↦ by
    let i := e₂ (h : H ⧸ K.subgroupOf H)
    let k : K := ⟨((splitQuotRep e₂ i)⁻¹ * h : G), splitQuotRep_inv_mul_mem e₂ h⟩
    let k' : K := _root_.Quotient.out (e₁.symm (e₁ (k : K ⧸ L.subgroupOf K)))
    have hk' : (k' : K ⧸ L.subgroupOf K) = (k : K ⧸ L.subgroupOf K) := by
      dsimp only [k']
      rw [QuotientGroup.out_eq', e₁.symm_apply_apply]
    have hmemL : (k⁻¹ * k' : G) ∈ L :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hk'.symm)
    change ((splitQuotRep e₂ i * ⟨k'.1, hKH k'.2⟩ : H) : H ⧸ L.subgroupOf H) =
      (h : H ⧸ L.subgroupOf H)
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_subgroupOf]
    change ((splitQuotRep e₂ i : G) * k'.1)⁻¹ * (h : G) ∈ L
    have hmul : (splitQuotRep e₂ i : G) * k.1 = h := by
      change (splitQuotRep e₂ i : G) * ((splitQuotRep e₂ i : G)⁻¹ * (h : G)) = h
      rw [mul_inv_cancel_left]
    rw [← hmul, mul_inv_rev, mul_assoc,
      ← mul_assoc (splitQuotRep e₂ i : G)⁻¹ (splitQuotRep e₂ i : G) k.1,
      inv_mul_cancel, one_mul, show (k' : G)⁻¹ * (k : G) = ((k : G)⁻¹ * (k' : G))⁻¹ by
        rw [mul_inv_rev, inv_inv]]
    exact L.inv_mem hmemL
  right_inv p := by
    rcases p with ⟨i, j⟩
    let k : K := _root_.Quotient.out (e₁.symm j)
    let kh : H := ⟨k.1, hKH k.2⟩
    have hKeq : ((splitQuotRep e₂ i * kh : H) : H ⧸ K.subgroupOf H) = e₂.symm i := by
      rw [QuotientGroup.mk_mul_of_mem _ (show kh ∈ K.subgroupOf H from k.2), splitQuotRep_mk]
    have hi : e₂ ((splitQuotRep e₂ i * kh : H) : H ⧸ K.subgroupOf H) = i := by
      rw [hKeq, e₂.apply_symm_apply]
    refine Sigma.ext hi (heq_of_eq ?_)
    have hk_eq : (⟨((splitQuotRep e₂ (e₂ ((splitQuotRep e₂ i * kh : H) :
        H ⧸ K.subgroupOf H)))⁻¹ * (splitQuotRep e₂ i * kh) : G),
        splitQuotRep_inv_mul_mem e₂ (splitQuotRep e₂ i * kh)⟩ : K) = k := by
      apply Subtype.ext
      change (splitQuotRep e₂ (e₂ ((splitQuotRep e₂ i * kh : H) : H ⧸ K.subgroupOf H)) : G)⁻¹ *
        ((splitQuotRep e₂ i : G) * (k : G)) = (k : G)
      rw [hi, inv_mul_cancel_left]
    change e₁ ((⟨((splitQuotRep e₂ (e₂ ((splitQuotRep e₂ i * kh : H) :
        H ⧸ K.subgroupOf H)))⁻¹ * (splitQuotRep e₂ i * kh) : G),
        splitQuotRep_inv_mul_mem e₂ (splitQuotRep e₂ i * kh)⟩ : K) : K ⧸ L.subgroupOf K) = j
    rw [hk_eq]
    dsimp only [k]
    rw [QuotientGroup.out_eq', e₁.apply_symm_apply]

private lemma splitQuotCocycle_mem {K H : Subgroup G} {I₂ : Type}
    (e₂ : (H ⧸ K.subgroupOf H) ≃ I₂) (h₀ : H) (i : I₂) :
    ((splitQuotRep e₂
      (Equiv.permCongr e₂ (MulAction.toPermHom H (H ⧸ K.subgroupOf H) h₀) i))⁻¹ *
      h₀ * splitQuotRep e₂ i : G) ∈ K := by
  let σ₂ := Equiv.permCongr e₂ (MulAction.toPermHom H (H ⧸ K.subgroupOf H) h₀)
  have hq : ((h₀ * splitQuotRep e₂ i : H) : H ⧸ K.subgroupOf H) =
      ((splitQuotRep e₂ (σ₂ i) : H) : H ⧸ K.subgroupOf H) := by
    rw [splitQuotRep_mk]
    change (h₀ • (splitQuotRep e₂ i : H ⧸ K.subgroupOf H)) = e₂.symm (e₂ (h₀ • e₂.symm i))
    rw [e₂.symm_apply_apply, splitQuotRep_mk]
  have hdiv := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq.symm)
  simpa [σ₂, mul_assoc] using hdiv

private lemma permCongr_splitQuotEquiv_toPermHom {L K H : Subgroup G}
    (hLK : L ≤ K) (hKH : K ≤ H) {I₁ I₂ : Type}
    (e₁ : (K ⧸ L.subgroupOf K) ≃ I₁) (e₂ : (H ⧸ K.subgroupOf H) ≃ I₂) (h₀ : H) :
    let σ₂ := Equiv.permCongr e₂ (MulAction.toPermHom H (H ⧸ K.subgroupOf H) h₀)
    let c : I₂ → K := fun i ↦
      ⟨((splitQuotRep e₂ (σ₂ i))⁻¹ * h₀ * splitQuotRep e₂ i : G),
        splitQuotCocycle_mem e₂ h₀ i⟩
    let τ : I₂ → Equiv.Perm I₁ :=
      fun i ↦ Equiv.permCongr e₁ (MulAction.toPermHom K (K ⧸ L.subgroupOf K) (c i))
    Equiv.permCongr (splitQuotEquiv hLK hKH e₁ e₂)
      (MulAction.toPermHom H (H ⧸ L.subgroupOf H) h₀) = Equiv.sigmaCongr σ₂ τ := by
  intro σ₂ c τ
  refine Equiv.Perm.ext fun ⟨i, j⟩ ↦ Sigma.ext ?_ ?_
  · dsimp only [Equiv.permCongr_apply, MulAction.toPermHom_apply]
    change (splitQuotEquiv hLK hKH e₁ e₂
      (h₀ • (splitQuotEquiv hLK hKH e₁ e₂).symm ⟨i, j⟩)).1 = σ₂ i
    let k : K := _root_.Quotient.out (e₁.symm j)
    let kh : H := ⟨k.1, hKH k.2⟩
    change e₂ ((h₀ * (splitQuotRep e₂ i * kh) : H) : H ⧸ K.subgroupOf H) = σ₂ i
    have hKeq : ((h₀ * (splitQuotRep e₂ i * kh) : H) : H ⧸ K.subgroupOf H) =
        (h₀ * splitQuotRep e₂ i : H ⧸ K.subgroupOf H) := by
      rw [← mul_assoc]
      exact QuotientGroup.mk_mul_of_mem _ (show kh ∈ K.subgroupOf H from k.2)
    rw [hKeq]
    change e₂ (h₀ • (splitQuotRep e₂ i : H ⧸ K.subgroupOf H)) = e₂ (h₀ • e₂.symm i)
    rw [splitQuotRep_mk]
  · refine heq_of_eq ?_
    dsimp only [Equiv.permCongr_apply, MulAction.toPermHom_apply]
    let k : K := _root_.Quotient.out (e₁.symm j)
    let kh : H := ⟨k.1, hKH k.2⟩
    have hKeq : ((h₀ * (splitQuotRep e₂ i * kh) : H) : H ⧸ K.subgroupOf H) =
        e₂.symm (σ₂ i) := by
      rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ (show kh ∈ K.subgroupOf H from k.2)]
      change h₀ • (splitQuotRep e₂ i : H ⧸ K.subgroupOf H) = e₂.symm (e₂ (h₀ • e₂.symm i))
      rw [splitQuotRep_mk, e₂.symm_apply_apply]
    have hi' : e₂ ((h₀ * (splitQuotRep e₂ i * kh) : H) : H ⧸ K.subgroupOf H) = σ₂ i := by
      rw [hKeq, e₂.apply_symm_apply]
    have hkeq : (⟨((splitQuotRep e₂ (e₂ ((h₀ * (splitQuotRep e₂ i * kh) : H) :
        H ⧸ K.subgroupOf H)))⁻¹ * (h₀ * (splitQuotRep e₂ i * kh)) : G),
        splitQuotRep_inv_mul_mem e₂ (h₀ * (splitQuotRep e₂ i * kh))⟩ : K) = c i * k := by
      apply Subtype.ext
      change (splitQuotRep e₂ (e₂ ((h₀ * (splitQuotRep e₂ i * kh) : H) :
        H ⧸ K.subgroupOf H)) : G)⁻¹ * ((h₀ : G) * ((splitQuotRep e₂ i : G) * (k : G))) =
        ((splitQuotRep e₂ (σ₂ i) : G)⁻¹ * (h₀ : G) * (splitQuotRep e₂ i : G)) * (k : G)
      rw [hi']
      simp only [mul_assoc]
    change e₁ ((⟨((splitQuotRep e₂ (e₂ ((h₀ * (splitQuotRep e₂ i * kh) : H) :
        H ⧸ K.subgroupOf H)))⁻¹ * (h₀ * (splitQuotRep e₂ i * kh)) : G),
        splitQuotRep_inv_mul_mem e₂ (h₀ * (splitQuotRep e₂ i * kh))⟩ : K) :
        K ⧸ L.subgroupOf K) = e₁ (c i • e₁.symm j)
    rw [hkeq]
    change e₁ (c i • (k : K ⧸ L.subgroupOf K)) = e₁ (c i • e₁.symm j)
    dsimp only [k]
    rw [QuotientGroup.out_eq']

/-- Transitivity witness for coset-graph fixed points along a chain `L ≤ K ≤ H`, constructed via
coset representatives `_root_.Quotient.out` and operadic composition `O.toTopGOperad.comp`. -/
theorem fixedPoints_cosetGraph_trans (O : NInftyOperad G) {L K H : Subgroup G}
    (hLK : L ≤ K) (hKH : K ≤ H)
    (h₁ : ∃ (m₁ : ℕ) (e₁ : (K ⧸ L.subgroupOf K) ≃ Fin m₁),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e₁) (O.Op (Fin m₁))))
    (h₂ : ∃ (m₂ : ℕ) (e₂ : (H ⧸ K.subgroupOf H) ≃ Fin m₂),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e₂) (O.Op (Fin m₂)))) :
    ∃ (m₃ : ℕ) (e₃ : (H ⧸ L.subgroupOf H) ≃ Fin m₃),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e₃) (O.Op (Fin m₃))) := by
  rcases h₁ with ⟨m₁, e₁, ⟨θ₁, hθ₁⟩⟩
  rcases h₂ with ⟨m₂, e₂, ⟨θ₂, hθ₂⟩⟩
  let r : Fin m₂ → H := splitQuotRep e₂
  let e₃ := splitQuotEquiv hLK hKH e₁ e₂
  let φ : Fin m₂ → O.Op (Fin m₁) := fun i ↦ (r i : G) • θ₁
  let θ₃ : O.Op (Σ _ : Fin m₂, Fin m₁) := O.toTopGOperad.comp θ₂ φ
  have hθ₃ : θ₃ ∈ MulAction.fixedPoints (cosetGraphSubgroupEquiv e₃)
      (O.Op (Σ _ : Fin m₂, Fin m₁)) := by
    rintro ⟨⟨g, σ₃⟩, hmem⟩
    rcases (mem_cosetGraphSubgroupEquiv_iff e₃ (g, σ₃)).mp hmem with ⟨h₀, hg₀, hσ₃⟩
    dsimp only at hg₀ hσ₃
    subst hg₀
    let σ₂ : Equiv.Perm (Fin m₂) :=
      Equiv.permCongr e₂ (MulAction.toPermHom H (H ⧸ K.subgroupOf H) h₀)
    let c : Fin m₂ → K := fun i ↦
      ⟨((r (σ₂ i))⁻¹ * h₀ * r i : G), splitQuotCocycle_mem e₂ h₀ i⟩
    let τ : Fin m₂ → Equiv.Perm (Fin m₁) :=
      fun i ↦ Equiv.permCongr e₁ (MulAction.toPermHom K (K ⧸ L.subgroupOf K) (c i))
    have hσ₃_eq : σ₃ = Equiv.sigmaCongr σ₂ τ :=
      hσ₃.symm.trans (permCongr_splitQuotEquiv_toPermHom hLK hKH e₁ e₂ h₀)
    have hsmul_θ₂ : (h₀ : G) • θ₂ = O.toTopGOperad.reindex σ₂ θ₂ := by
      have hfix₂ := hθ₂ ⟨((h₀ : G), σ₂), (mem_cosetGraphSubgroupEquiv_iff e₂ _).mpr ⟨h₀, rfl, rfl⟩⟩
      change (h₀ : G) • O.toTopGOperad.reindex σ₂⁻¹ θ₂ = θ₂ at hfix₂
      have hre := congrArg (O.toTopGOperad.reindex σ₂) hfix₂
      rw [← O.toTopGOperad.smul_reindex, Equiv.Perm.inv_def,
        O.toTopGOperad.toOperad.reindex_reindex_symm] at hre
      exact hre
    have hsmul_φ : ∀ i : Fin m₂, (h₀ : G) • φ i = O.toTopGOperad.reindex (τ i) (φ (σ₂ i)) := by
      intro i
      have hfix₁ := hθ₁ ⟨(((c i : K) : G), τ i),
        (mem_cosetGraphSubgroupEquiv_iff e₁ _).mpr ⟨c i, rfl, rfl⟩⟩
      change ((c i : K) : G) • O.toTopGOperad.reindex (τ i)⁻¹ θ₁ = θ₁ at hfix₁
      have hre := congrArg (O.toTopGOperad.reindex (τ i)) hfix₁
      rw [← O.toTopGOperad.smul_reindex, Equiv.Perm.inv_def,
        O.toTopGOperad.toOperad.reindex_reindex_symm] at hre
      dsimp only [φ]
      rw [← mul_smul]
      have hmul : (h₀ : G) * (r i : G) = (r (σ₂ i) : G) * ((c i : K) : G) := by
        change (h₀ : G) * (r i : G) = (r (σ₂ i) : G) * ((r (σ₂ i) : G)⁻¹ * (h₀ : G) * (r i : G))
        rw [← mul_assoc (r (σ₂ i) : G), ← mul_assoc (r (σ₂ i) : G), mul_inv_cancel, one_mul]
      rw [hmul, mul_smul, hre, O.toTopGOperad.smul_reindex]
    have hsmul_θ₃ : (h₀ : G) • θ₃ = O.toTopGOperad.reindex σ₃ θ₃ := by
      change (h₀ : G) • O.toTopGOperad.toOperad.comp θ₂ φ = O.toTopGOperad.toOperad.reindex σ₃ _
      rw [O.toTopGOperad.smul_comp, hsmul_θ₂]
      simp_rw [hsmul_φ]
      rw [hσ₃_eq]
      exact O.toTopGOperad.toOperad.reindex_comp_reindex σ₂ τ θ₂ φ
    change (h₀.1, σ₃) • θ₃ = θ₃
    rw [TopGOperad.prod_mk_smul, O.toTopGOperad.smul_reindex, hsmul_θ₃, Equiv.Perm.inv_def]
    exact O.toTopGOperad.toOperad.reindex_symm_reindex σ₃ θ₃
  let e_fin : (Σ _ : Fin m₂, Fin m₁) ≃ Fin (m₂ * m₁) :=
    (Equiv.sigmaEquivProd (Fin m₂) (Fin m₁)).trans finProdFinEquiv
  exact ⟨m₂ * m₁, e₃.trans e_fin, nonempty_fixedPoints_of_equiv (e₃.trans e_fin) ⟨⟨θ₃, hθ₃⟩⟩⟩

/-- Conjugation witness for coset-graph fixed points: translating an `H`-fixed operation by
`g : G` yields a fixed operation for the `g`-conjugate quotient. -/
theorem fixedPoints_cosetGraph_conj (O : NInftyOperad G) {K H : Subgroup G} (g : G)
    (h : ∃ (m : ℕ) (e : (H ⧸ K.subgroupOf H) ≃ Fin m),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op (Fin m)))) :
    ∃ (m : ℕ) (e :
        (Subgroup.map (MulAut.conj g).toMonoidHom H ⧸
          (Subgroup.map (MulAut.conj g).toMonoidHom K).subgroupOf
            (Subgroup.map (MulAut.conj g).toMonoidHom H)) ≃ Fin m),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op (Fin m))) := by
  rcases h with ⟨m, e, ⟨θ, hθ⟩⟩
  let K' := Subgroup.map (MulAut.conj g).toMonoidHom K
  let H' := Subgroup.map (MulAut.conj g).toMonoidHom H
  let conjIso : H' ≃* H :=
    { toFun := fun h' ↦ ⟨g⁻¹ * h'.1 * g, by
        rcases Subgroup.mem_map.mp h'.2 with ⟨x, hx, hxe⟩
        have hx' : g * x * g⁻¹ = h'.1 := by simpa [MulAut.conj_apply] using hxe
        rw [← hx']
        simpa [mul_assoc] using hx⟩
      invFun := fun h ↦ ⟨g * h.1 * g⁻¹,
        Subgroup.mem_map.mpr ⟨h.1, h.2, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
      left_inv := fun h' ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun h ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
  let c : (H' ⧸ K'.subgroupOf H') ≃ (H ⧸ K.subgroupOf H) :=
    { toFun := fun q' ↦ _root_.Quotient.liftOn' q' (fun h' ↦ (conjIso h' : H ⧸ K.subgroupOf H))
        fun a b hrel ↦ by
          have hab : (a⁻¹ * b : G) ∈ K' :=
            Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
          refine QuotientGroup.eq.mpr ?_
          rw [Subgroup.mem_subgroupOf]
          rcases Subgroup.mem_map.mp hab with ⟨k, hk, heq⟩
          have hval : ((conjIso a)⁻¹ * conjIso b : G) = k := by
            have hconj_eq : g * k * g⁻¹ = (a : G)⁻¹ * (b : G) := by
              simpa [MulAut.conj_apply, mul_assoc] using heq
            change (g⁻¹ * a.1 * g)⁻¹ * (g⁻¹ * b.1 * g) = k
            rw [mul_inv_rev, mul_inv_rev, inv_inv]
            calc g⁻¹ * (a.1⁻¹ * g) * (g⁻¹ * b.1 * g)
                = g⁻¹ * (a.1⁻¹ * b.1 : G) * g := by simp [mul_assoc]
              _ = g⁻¹ * (g * k * g⁻¹) * g := by rw [← hconj_eq]
              _ = k := by simp [mul_assoc]
          change ((conjIso a)⁻¹ * conjIso b : G) ∈ K
          rwa [hval]
      invFun := fun q ↦ _root_.Quotient.liftOn' q
        (fun h ↦ (conjIso.symm h : H' ⧸ K'.subgroupOf H'))
        fun a b hrel ↦ by
          have hab : (a⁻¹ * b : G) ∈ K :=
            Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
          refine QuotientGroup.eq.mpr ?_
          rw [Subgroup.mem_subgroupOf]
          refine Subgroup.mem_map.mpr ⟨(a⁻¹ * b : G), hab, ?_⟩
          change g * ((a : G)⁻¹ * (b : G)) * g⁻¹ = (g * (a : G) * g⁻¹)⁻¹ * (g * (b : G) * g⁻¹)
          simp [mul_assoc]
      left_inv := fun q' ↦ _root_.Quotient.inductionOn' q' fun h' ↦ by simp
      right_inv := fun q ↦ _root_.Quotient.inductionOn' q fun h ↦ by simp }
  let e' : (H' ⧸ K'.subgroupOf H') ≃ Fin m := c.trans e
  refine ⟨m, e', ⟨⟨g • θ, fun ⟨⟨g', σ'⟩, hmem⟩ ↦ ?_⟩⟩⟩
  rcases (mem_cosetGraphSubgroupEquiv_iff e' (g', σ')).mp hmem with ⟨h', hg', hσ'⟩
  dsimp only at hg' hσ'
  subst hg'
  let h : H := conjIso h'
  have hh'_eq : (h'.1 : G) = g * h.1 * g⁻¹ := by
    change h'.1 = g * (g⁻¹ * h'.1 * g) * g⁻¹
    simp [mul_assoc]
  have hσ_eq : σ' = Equiv.permCongr e (MulAction.toPermHom H (H ⧸ K.subgroupOf H) h) := by
    rw [← hσ']
    refine Equiv.Perm.ext fun i ↦ congrArg e ?_
    obtain ⟨x', hx'⟩ := _root_.Quotient.exists_rep (c.symm (e.symm i))
    have hx'' : (x' : H' ⧸ K'.subgroupOf H') = c.symm (e.symm i) := hx'
    have hce : e.symm i = c (x' : H' ⧸ K'.subgroupOf H') := by
      rw [hx'', c.apply_symm_apply]
    change c (h' • c.symm (e.symm i)) = h • e.symm i
    rw [hce, c.symm_apply_apply]
    change c ((h' * x' : H') : H' ⧸ K'.subgroupOf H') = h • c (x' : H' ⧸ K'.subgroupOf H')
    change (conjIso (h' * x') : H ⧸ K.subgroupOf H) =
      ((conjIso h' * conjIso x' : H) : H ⧸ K.subgroupOf H)
    rw [map_mul]
  have hfix := hθ ⟨(h.1, σ'), (mem_cosetGraphSubgroupEquiv_iff e _).mpr ⟨h, rfl, hσ_eq.symm⟩⟩
  change (h.1, σ') • θ = θ at hfix
  change (h'.1, σ') • (g • θ) = g • θ
  rw [TopGOperad.prod_mk_smul] at hfix ⊢
  rw [O.toTopGOperad.smul_reindex, ← mul_smul, ← O.toTopGOperad.smul_reindex, hh'_eq]
  have hmul : g * h.1 * g⁻¹ * g = g * h.1 := by simp [mul_assoc]
  rw [hmul, mul_smul, hfix]

/-- Restriction witness for coset-graph fixed points along `M ≤ H`: constructed via `O.comp`
inserting `O.unit` on the `M`-orbit `M ⧸ (K ⊓ M).subgroupOf M` and a `G`-fixed nullary
operation on all remaining cosets of `H ⧸ K.subgroupOf H`. -/
theorem fixedPoints_cosetGraph_inf (O : NInftyOperad G) {K H M : Subgroup G}
    (hMH : M ≤ H)
    (h : ∃ (m : ℕ) (e : (H ⧸ K.subgroupOf H) ≃ Fin m),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op (Fin m)))) :
    ∃ (n : ℕ) (e' : (M ⧸ (K ⊓ M).subgroupOf M) ≃ Fin n),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e') (O.Op (Fin n))) := by
  classical
  rcases h with ⟨m, e, ⟨θ, hθ⟩⟩
  let ι : (M ⧸ (K ⊓ M).subgroupOf M) → (H ⧸ K.subgroupOf H) := fun q ↦
    _root_.Quotient.liftOn' q (fun a : M ↦ ((⟨a.1, hMH a.2⟩ : H) : H ⧸ K.subgroupOf H))
      fun a b hrel ↦ QuotientGroup.eq.mpr (by
        rw [Subgroup.mem_subgroupOf]
        exact (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)).1)
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ hq
    induction q₁ using _root_.Quotient.inductionOn' with | h a₁ =>
    induction q₂ using _root_.Quotient.inductionOn' with | h a₂ =>
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_subgroupOf]
    have hmemK : (⟨a₁.1, hMH a₁.2⟩ : H)⁻¹ * ⟨a₂.1, hMH a₂.2⟩ ∈ K.subgroupOf H :=
      QuotientGroup.eq.mp hq
    exact ⟨Subgroup.mem_subgroupOf.mp hmemK, M.mul_mem (M.inv_mem a₁.2) a₂.2⟩
  have hfinQ : Finite (M ⧸ (K ⊓ M).subgroupOf M) :=
    Finite.of_injective (e ∘ ι) (e.injective.comp hι_inj)
  let S : Set (Fin m) := Set.range (e ∘ ι)
  let J : Fin m → Type := fun i ↦ { _u : PUnit.{1} // i ∈ S }
  have hJfin : ∀ i : Fin m, Finite (J i) := fun _ ↦ inferInstance
  let σEquiv : (M ⧸ (K ⊓ M).subgroupOf M) ≃ Σ i : Fin m, J i :=
    { toFun := fun q ↦ ⟨e (ι q), ⟨PUnit.unit, q, rfl⟩⟩
      invFun := fun p ↦ Classical.choose p.2.2
      left_inv := fun q ↦
        (e.injective.comp hι_inj) (Classical.choose_spec (⟨q, rfl⟩ : e (ι q) ∈ S))
      right_inv := fun ⟨i, ⟨u, hi⟩⟩ ↦ by
        have hce : e (ι (Classical.choose hi)) = i := Classical.choose_spec hi
        refine Sigma.ext hce ((Subtype.heq_iff_coe_eq (fun _ ↦ by
          change (e (ι (Classical.choose hi)) ∈ S) ↔ (i ∈ S)
          rw [hce])).mpr (Subsingleton.elim _ u)) }
  obtain ⟨θ₀, hθ₀⟩ := O.nonempty_fixedPoints_group (I := PEmpty)
  let φ : ∀ i : Fin m, O.Op (J i) := fun i ↦
    if hi : i ∈ S then
      O.toTopGOperad.reindex ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨PUnit.unit, hi⟩,
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩ O.toTopGOperad.unit
    else
      O.toTopGOperad.reindex ⟨fun x ↦ absurd x.2 hi, PEmpty.elim,
        fun x ↦ absurd x.2 hi, fun x ↦ PEmpty.elim x⟩ θ₀
  let θ' : O.Op (Σ i : Fin m, J i) := O.toTopGOperad.comp θ φ
  have hι_smul : ∀ (a : M) (q : M ⧸ (K ⊓ M).subgroupOf M),
      ι (a • q) = (⟨a.1, hMH a.2⟩ : H) • ι q := fun a q ↦
    _root_.Quotient.inductionOn' q fun _ ↦ rfl
  have hθ' : θ' ∈ MulAction.fixedPoints (cosetGraphSubgroupEquiv σEquiv)
      (O.Op (Σ i : Fin m, J i)) := by
    rintro ⟨⟨g, σ'⟩, hmem⟩
    rcases (mem_cosetGraphSubgroupEquiv_iff σEquiv (g, σ')).mp hmem with ⟨a, hg, hσ'⟩
    dsimp only at hg hσ'
    subst hg
    let ah : H := ⟨a.1, hMH a.2⟩
    let σ : Equiv.Perm (Fin m) :=
      Equiv.permCongr e (MulAction.toPermHom H (H ⧸ K.subgroupOf H) ah)
    have hS_iff : ∀ i : Fin m, i ∈ S ↔ σ i ∈ S := by
      intro i
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨a • q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨a⁻¹ • q, ?_⟩⟩
      · change e (ι (a • q)) = σ i
        rw [hι_smul]
        change e (ah • ι q) = e (ah • e.symm i)
        have hq' : ι q = e.symm i := e.eq_symm_apply.mpr hq
        rw [hq']
      · change e (ι (a⁻¹ • q)) = i
        rw [hι_smul]
        have h1 : (⟨(a⁻¹).1, hMH (M.inv_mem a.2)⟩ : H) = ah⁻¹ := Subtype.ext rfl
        rw [h1]
        change e (ah⁻¹ • ι q) = i
        have hq' : ι q = e.symm (σ i) := e.eq_symm_apply.mpr hq
        rw [hq']
        simp [σ, Equiv.permCongr_apply]
    let τ : ∀ i : Fin m, J i ≃ J (σ i) := fun i ↦
      { toFun := fun x ↦ ⟨PUnit.unit, (hS_iff i).mp x.2⟩
        invFun := fun y ↦ ⟨PUnit.unit, (hS_iff i).mpr y.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hσ'_eq : σ' = Equiv.sigmaCongr σ τ := by
      rw [← hσ']
      refine Equiv.Perm.ext fun ⟨i, ⟨u, hi⟩⟩ ↦ ?_
      have h_fst : (σEquiv.permCongr (MulAction.toPermHom M (M ⧸ (K ⊓ M).subgroupOf M) a)
          ⟨i, ⟨u, hi⟩⟩).1 = σ i := by
        dsimp only [Equiv.permCongr_apply, MulAction.toPermHom_apply]
        have hsymm : σEquiv.symm ⟨i, ⟨u, hi⟩⟩ = Classical.choose hi := rfl
        rw [hsymm]
        change e (ι (a • Classical.choose hi)) = σ i
        rw [hι_smul]
        change e (ah • ι (Classical.choose hi)) = σ i
        have hq : ι (Classical.choose hi) = e.symm i :=
          e.eq_symm_apply.mpr (Classical.choose_spec hi)
        rw [hq]
        simp [σ, Equiv.permCongr_apply]
      refine Sigma.ext h_fst ((Subtype.heq_iff_coe_eq (fun _ ↦ by
        change (σEquiv.permCongr (MulAction.toPermHom M (M ⧸ (K ⊓ M).subgroupOf M) a)
            ⟨i, ⟨u, hi⟩⟩).1 ∈ S ↔ σ i ∈ S
        rw [h_fst])).mpr (Subsingleton.elim _ _))
    have hsmul_θ : (a.1 : G) • θ = O.toTopGOperad.reindex σ θ := by
      have hfix := hθ ⟨(ah.1, σ), (mem_cosetGraphSubgroupEquiv_iff e _).mpr ⟨ah, rfl, rfl⟩⟩
      change (ah.1, σ) • θ = θ at hfix
      change ah.1 • O.toTopGOperad.reindex σ⁻¹ θ = θ at hfix
      have hre := congrArg (O.toTopGOperad.reindex σ) hfix
      rw [← O.toTopGOperad.smul_reindex, Equiv.Perm.inv_def,
        O.toTopGOperad.toOperad.reindex_reindex_symm] at hre
      exact hre
    have hsmul_φ : ∀ i : Fin m, (a.1 : G) • φ i = O.toTopGOperad.reindex (τ i) (φ (σ i)) := by
      intro i
      by_cases hi : i ∈ S
      · have hsi : σ i ∈ S := (hS_iff i).mp hi
        dsimp only [φ]
        simp only [hi, hsi, ↓reduceDIte]
        rw [O.toTopGOperad.smul_reindex, O.toTopGOperad.smul_unit,
          ← O.toTopGOperad.toOperad.reindex_trans]
      · have hsni : σ i ∉ S := fun h ↦ hi ((hS_iff i).mpr h)
        dsimp only [φ]
        simp only [hi, hsni, ↓reduceDIte]
        rw [O.toTopGOperad.smul_reindex, hθ₀ a.1, ← O.toTopGOperad.toOperad.reindex_trans]
        exact O.toTopGOperad.toOperad.reindex_congr (fun x ↦ absurd x.2 hi) θ₀
    have hsmul_θ' : (a.1 : G) • θ' = O.toTopGOperad.reindex σ' θ' := by
      change (a.1 : G) • O.toTopGOperad.toOperad.comp θ φ = O.toTopGOperad.toOperad.reindex σ' _
      rw [O.toTopGOperad.smul_comp, hsmul_θ]
      simp_rw [hsmul_φ]
      rw [hσ'_eq]
      exact O.toTopGOperad.toOperad.reindex_comp_reindex σ τ θ φ
    change (a.1, σ') • θ' = θ'
    rw [TopGOperad.prod_mk_smul, O.toTopGOperad.smul_reindex, hsmul_θ', Equiv.Perm.inv_def]
    exact O.toTopGOperad.toOperad.reindex_symm_reindex σ' θ'
  let e_fin : (M ⧸ (K ⊓ M).subgroupOf M) ≃ Fin (Nat.card (M ⧸ (K ⊓ M).subgroupOf M)) :=
    Finite.equivFin (M ⧸ (K ⊓ M).subgroupOf M)
  exact ⟨Nat.card (M ⧸ (K ⊓ M).subgroupOf M), e_fin,
    nonempty_fixedPoints_of_equiv e_fin ⟨⟨θ', hθ'⟩⟩⟩

/-- The $G$-subgroup transfer order `O.toSubgroupTransferOrder` associated to an $N_\infty$-operad
`O : NInftyOperad G`: `K` transfers to `H` if `K ≤ H`, the coset space `H ⧸ K.subgroupOf H` is
finite, and the coset-graph fixed points of `O` on `H ⧸ K.subgroupOf H` are nonempty. -/
noncomputable def NInftyOperad.toSubgroupTransferOrder (O : NInftyOperad G) :
    SubgroupTransferOrder G :=
  SubgroupTransferOrder.mkOfInf
    (fun K H ↦ K ≤ H ∧ ∃ (m : ℕ) (e : (H ⧸ K.subgroupOf H) ≃ Fin m),
      Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op (Fin m))))
    (fun h ↦ h.1)
    (fun H ↦ ⟨le_rfl, fixedPoints_cosetGraph_refl O H⟩)
    (fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fixedPoints_cosetGraph_trans O h₁.1 h₂.1 h₁.2 h₂.2⟩)
    (fun {_ _ _} hKH hMH ↦ ⟨inf_le_right, fixedPoints_cosetGraph_inf O hMH hKH.2⟩)
    (fun g hKH ↦ ⟨Subgroup.map_mono hKH.1, fixedPoints_cosetGraph_conj O g hKH.2⟩)

/-- Definitional unfolding of `NInftyOperad.toSubgroupTransferOrder`. -/
lemma NInftyOperad.toSubgroupTransferOrder_def (O : NInftyOperad G) (K H : Subgroup G) :
    O.toSubgroupTransferOrder.rel K H ↔
      K ≤ H ∧ ∃ (m : ℕ) (e : (H ⧸ K.subgroupOf H) ≃ Fin m),
        Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op (Fin m))) :=
  Iff.rfl

/-- Characterization of `O.toSubgroupTransferOrder.rel K H` along any bijection
`e : (H ⧸ K.subgroupOf H) ≃ I` to a finite label type `I : Type`. -/
theorem NInftyOperad.toSubgroupTransferOrder_rel_iff_equiv (O : NInftyOperad G)
    {K H : Subgroup G} {I : Type} [Finite I] (e : (H ⧸ K.subgroupOf H) ≃ I) :
    O.toSubgroupTransferOrder.rel K H ↔
      K ≤ H ∧ Nonempty (MulAction.fixedPoints (cosetGraphSubgroupEquiv e) (O.Op I)) := by
  refine ⟨fun ⟨hle, m, e₀, hne⟩ ↦ ⟨hle, nonempty_fixedPoints_of_equiv e hne⟩, fun ⟨hle, hne⟩ ↦ ?_⟩
  have hfin : Finite (H ⧸ K.subgroupOf H) := Finite.of_equiv I e.symm
  let e_fin := Finite.equivFin (H ⧸ K.subgroupOf H)
  exact ⟨hle, Nat.card (H ⧸ K.subgroupOf H), e_fin, nonempty_fixedPoints_of_equiv e_fin hne⟩

/-- Any transfer relation `O.toSubgroupTransferOrder.rel K H` implies finiteness of the quotient
`H ⧸ K.subgroupOf H`. -/
theorem NInftyOperad.finite_quotient_of_toSubgroupTransferOrder_rel (O : NInftyOperad G)
    {K H : Subgroup G} (h : O.toSubgroupTransferOrder.rel K H) :
    Finite (H ⧸ K.subgroupOf H) := by
  rcases (O.toSubgroupTransferOrder_def K H).mp h with ⟨_, m, e, _⟩
  exact Finite.of_equiv (Fin m) e.symm

/-- Every morphism `f : O₁ ⟶ O₂` of $N_\infty$-operads induces an order comparison
`O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder`. -/
theorem NInftyOperad.toSubgroupTransferOrder_mono_of_hom {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) :
    O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder := by
  intro K H h
  rcases (O₁.toSubgroupTransferOrder_def K H).mp h with ⟨hle, m, e, ⟨θ⟩⟩
  exact (O₂.toSubgroupTransferOrder_def K H).mpr
    ⟨hle, m, e, ⟨NInftyOperad.fixedPointsMap f (Fin m) (cosetGraphSubgroupEquiv e) θ⟩⟩

/-- Every weak equivalence `f : O₁ ⟶ O₂` of $N_\infty$-operads induces an equality
`O₁.toSubgroupTransferOrder = O₂.toSubgroupTransferOrder`. -/
theorem NInftyOperad.toSubgroupTransferOrder_eq_of_isWeakEquivalence
    {O₁ O₂ : NInftyOperad G} {f : O₁ ⟶ O₂} (hf : NInftyOperad.IsWeakEquivalence f) :
    O₁.toSubgroupTransferOrder = O₂.toSubgroupTransferOrder := by
  refine le_antisymm (NInftyOperad.toSubgroupTransferOrder_mono_of_hom f) fun K H h ↦ ?_
  rcases (O₂.toSubgroupTransferOrder_def K H).mp h with ⟨hle, m, e, ⟨y⟩⟩
  obtain ⟨x, _⟩ := (hf (I := Fin m) (cosetGraphSubgroupEquiv e)).exists_joined y
  exact (O₁.toSubgroupTransferOrder_def K H).mpr ⟨hle, m, e, ⟨x⟩⟩

end NInftyToSubgroupTransferOrder

section NInftyToSubgroupTransferOrderFunctor

/-- When `G : Type` and `H ⧸ K.subgroupOf H` is finite, `O.toSubgroupTransferOrder.rel K H`
holds if and only if `K ≤ H` and `O.Op (H ⧸ K.subgroupOf H)` has a `cosetGraphSubgroup K H`-fixed
point. -/
theorem NInftyOperad.toSubgroupTransferOrder_rel_iff {G : Type} [Group G] (O : NInftyOperad G)
    {K H : Subgroup G} [Finite (H ⧸ K.subgroupOf H)] :
    O.toSubgroupTransferOrder.rel K H ↔
      K ≤ H ∧ Nonempty (MulAction.fixedPoints (cosetGraphSubgroup K H)
        (O.Op (H ⧸ K.subgroupOf H))) := by
  let e_fin := Finite.equivFin (H ⧸ K.subgroupOf H)
  rw [O.toSubgroupTransferOrder_rel_iff_equiv e_fin,
    ← nonempty_fixedPoints_cosetGraph_iff_fin O e_fin]

/-- The transfer-order functor `NInftyOperad G ⥤ SubgroupTransferOrder G`. -/
noncomputable def toSubgroupTransferOrderFunctor (G : Type u) [Group G] :
    NInftyOperad G ⥤ SubgroupTransferOrder G where
  obj := NInftyOperad.toSubgroupTransferOrder
  map f := homOfLE (NInftyOperad.toSubgroupTransferOrder_mono_of_hom f)

/-- Object action of `toSubgroupTransferOrderFunctor G`. -/
@[simp, grind =]
lemma toSubgroupTransferOrderFunctor_obj (G : Type u) [Group G] (O : NInftyOperad G) :
    (toSubgroupTransferOrderFunctor G).obj O = O.toSubgroupTransferOrder := rfl

/-- Morphism action of `toSubgroupTransferOrderFunctor G`. -/
@[simp, grind =]
lemma toSubgroupTransferOrderFunctor_map {G : Type u} [Group G]
    {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) :
    (toSubgroupTransferOrderFunctor G).map f =
      homOfLE (NInftyOperad.toSubgroupTransferOrder_mono_of_hom f) := rfl

/-- `toSubgroupTransferOrderFunctor G` inverts all weak equivalences of $N_\infty$-operads. -/
theorem isInvertedBy_toSubgroupTransferOrderFunctor (G : Type u) [Group G] :
    (NInftyOperad.weakEquivalences G).IsInvertedBy (toSubgroupTransferOrderFunctor G) := by
  intro O₁ O₂ f hf
  have heq : O₁.toSubgroupTransferOrder = O₂.toSubgroupTransferOrder :=
    NInftyOperad.toSubgroupTransferOrder_eq_of_isWeakEquivalence hf
  exact homOfLE_isIso_of_eq (NInftyOperad.toSubgroupTransferOrder_mono_of_hom f) heq

/-- Canonical homotopy-category functor `HoNInftyOperad G ⥤ SubgroupTransferOrder G` lifted from
`toSubgroupTransferOrderFunctor G` via `Localization.Construction.lift`. -/
noncomputable def hoNInftyToTransferOrder (G : Type u) [Group G] :
    HoNInftyOperad G ⥤ SubgroupTransferOrder G :=
  Localization.Construction.lift (toSubgroupTransferOrderFunctor G)
    (isInvertedBy_toSubgroupTransferOrderFunctor G)

/-- Precomposing `hoNInftyToTransferOrder G` with `hoFunctor G` equals
`toSubgroupTransferOrderFunctor G`. -/
@[simp]
theorem hoFunctor_comp_hoNInftyToTransferOrder (G : Type u) [Group G] :
    hoFunctor G ⋙ hoNInftyToTransferOrder G = toSubgroupTransferOrderFunctor G :=
  Localization.Construction.fac (toSubgroupTransferOrderFunctor G)
    (isInvertedBy_toSubgroupTransferOrderFunctor G)

/-- Object evaluation of `hoNInftyToTransferOrder G` on `(hoFunctor G).obj O` is
`O.toSubgroupTransferOrder`. -/
@[simp]
theorem hoNInftyToTransferOrder_obj_hoFunctor (G : Type u) [Group G] (O : NInftyOperad G) :
    (hoNInftyToTransferOrder G).obj ((hoFunctor G).obj O) = O.toSubgroupTransferOrder := rfl

end NInftyToSubgroupTransferOrderFunctor

section LinearIsometriesComputations

/-- Exact characterization of the transfer order of `NInftyOperad.linearIsometries G` for an
arbitrary (possibly infinite) group `G`: `K` transfers to `H` iff `K ≤ H` and `H ⧸ K.subgroupOf H`
is finite. -/
theorem NInftyOperad.toSubgroupTransferOrder_linearIsometries_rel (G : Type u) [Group G]
    (K H : Subgroup G) :
    (NInftyOperad.linearIsometries G).toSubgroupTransferOrder.rel K H ↔
      K ≤ H ∧ Finite (H ⧸ K.subgroupOf H) := by
  refine ⟨fun h ↦ ⟨SubgroupTransferOrder.le_of_rel _ h,
    NInftyOperad.finite_quotient_of_toSubgroupTransferOrder_rel _ h⟩, fun ⟨hle, hfin⟩ ↦ ?_⟩
  let e := Finite.equivFin (H ⧸ K.subgroupOf H)
  refine ((NInftyOperad.linearIsometries G).toSubgroupTransferOrder_rel_iff_equiv e).mpr ⟨hle, ?_⟩
  exact (NInftyOperad.nonempty_fixedPoints_linearIsometries_iff
    (cosetGraphSubgroupEquiv e)).mpr (eq_one_of_one_mem_cosetGraphSubgroupEquiv e)

/-- For every finite group `G`, the complete linear isometries $N_\infty$-operad
`NInftyOperad.linearIsometries G` realizes the top transfer order `⊤`. -/
@[simp]
theorem NInftyOperad.toSubgroupTransferOrder_linearIsometries (G : Type u) [Group G] [Finite G] :
    (NInftyOperad.linearIsometries G).toSubgroupTransferOrder = ⊤ := by
  refine SubgroupTransferOrder.ext_rel fun K H ↦ ?_
  rw [NInftyOperad.toSubgroupTransferOrder_linearIsometries_rel, SubgroupTransferOrder.top_rel]
  exact ⟨fun h ↦ h.1, fun hle ↦ ⟨hle, inferInstance⟩⟩

/-- For every group `G`, the trivial linear isometries $N_\infty$-operad
`NInftyOperad.trivialLinearIsometries G` realizes the bottom transfer order `⊥`. -/
@[simp]
theorem NInftyOperad.toSubgroupTransferOrder_trivialLinearIsometries (G : Type u) [Group G] :
    (NInftyOperad.trivialLinearIsometries G).toSubgroupTransferOrder = ⊥ := by
  refine SubgroupTransferOrder.ext_rel fun K H ↦ ?_
  rw [SubgroupTransferOrder.bot_rel]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ SubgroupTransferOrder.rel_refl _ K⟩
  rcases ((NInftyOperad.trivialLinearIsometries G).toSubgroupTransferOrder_def K H).mp h with
    ⟨hle, m, e, ⟨θ⟩⟩
  have htriv := (NInftyOperad.nonempty_fixedPoints_trivialLinearIsometries_iff
    (cosetGraphSubgroupEquiv e)).mp ⟨θ⟩
  refine le_antisymm hle fun g hg ↦ ?_
  let h : H := ⟨g, hg⟩
  have hmem : (g, Equiv.permCongr e (MulAction.toPermHom H (H ⧸ K.subgroupOf H) h)) ∈
      cosetGraphSubgroupEquiv e :=
    (mem_cosetGraphSubgroupEquiv_iff e _).mpr ⟨h, rfl, rfl⟩
  have h1 : Equiv.permCongr e (MulAction.toPermHom H (H ⧸ K.subgroupOf H) h) = 1 :=
    htriv _ hmem
  have happ := Equiv.Perm.ext_iff.mp h1 (e (QuotientGroup.mk (s := K.subgroupOf H) (1 : H)))
  have happ' : (h • QuotientGroup.mk (s := K.subgroupOf H) (1 : H)) =
      QuotientGroup.mk (s := K.subgroupOf H) (1 : H) := by
    apply e.injective
    simpa [Equiv.permCongr_apply] using happ
  have hq : QuotientGroup.mk (s := K.subgroupOf H) h =
      QuotientGroup.mk (s := K.subgroupOf H) (1 : H) := by
    simpa [smul_eq_mul, mul_one] using happ'
  exact K.inv_mem_iff.mp (by simpa using Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq))

end LinearIsometriesComputations

end CategoryTheory
