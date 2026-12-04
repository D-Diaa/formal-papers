module

public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.Order.BooleanAlgebra.GeneralizedBoolean.StoneDuality
public import Mathlib.Topology.Sets.Compacts

import PaperLib.Order.BooleanAlgebra.Atomic
import Mathlib.Order.BooleanSubalgebra

/-!
# Countable Boolean Algebras, Pseudo-Indecomposability, and Omega-Stone Spaces

This module develops the direct-factor preorder on Boolean algebras, pseudo-indecomposable (PI)
elements and primitive generalized Boolean algebras, and the compact-open basis,
zero-dimensionality, and countability duality for locally compact Boolean spaces.

## Main declarations

- `BooleanAlgebra.IsDirectFactor`, `BooleanAlgebra.isDirectFactor_def`,
  `BooleanAlgebra.isDirectFactor_iff`, `BooleanAlgebra.isDirectFactor_refl`,
  `BooleanAlgebra.isDirectFactor_trans`, `BooleanAlgebra.isDirectFactor_of_orderIso`,
  `BooleanAlgebra.isDirectFactor_prod_left`, `BooleanAlgebra.isDirectFactor_prod_right`:
  the direct-factor preorder `A ≤_df B` (`∃ b : B, Nonempty (A ≃o Set.Iic b)`).
- `GeneralizedBooleanAlgebra.IsPseudoIndecomposable`,
  `GeneralizedBooleanAlgebra.isPseudoIndecomposable_def`,
  `GeneralizedBooleanAlgebra.isPseudoIndecomposable_iff`,
  `GeneralizedBooleanAlgebra.IsPseudoIndecomposable.ne_bot`,
  `OrderIso.isPseudoIndecomposable_iff`,
  `GeneralizedBooleanAlgebra.IsPrimitive`, `GeneralizedBooleanAlgebra.isPrimitive_def`,
  `GeneralizedBooleanAlgebra.isPrimitive_iff`: pseudo-indecomposable elements and primitive
  generalized Boolean algebras.
- `StoneSpectrum.secondCountableTopology`, `StoneSpectrum.instIsBooleanSpace`: second-countability
  and Boolean-space structure of `StoneSpectrum B`.
- `IsBooleanSpace.toZeroDimensionalSpace`, `IsBooleanSpace.of_locallyCompact_zeroDimensional`,
  `IsBooleanSpace.instCompactOpensSubtype`, `IsBooleanSpace.instSigma`: zero-dimensionality,
  locally compact zero-dimensional equivalence, compact-open subspaces, and discrete disjoint unions
  for `PaperLib.IsBooleanSpace`.
- `TopologicalSpace.CompactOpens.isTopologicalBasis`,
  `TopologicalSpace.CompactOpens.instCountable_iff_secondCountableTopology`,
  `TopologicalSpace.CompactOpens.subspaceCompactOpensOrderIso`,
  `TopologicalSpace.CompactOpens.subspaceClopensOrderIso`: compact-open basis, countable
  compact-open characterization of $\omega$-Stone spaces, and principal-interval subspace
  isomorphisms.
-/

@[expose] public section

/-! ### Principal-interval order isomorphisms and direct factors -/

section DirectFactors

namespace Set.Iic

/-- Order isomorphism between a principal lower interval `Set.Iic ⟨b, hab⟩` inside `Set.Iic a`
and the ambient principal lower interval `Set.Iic b` in a generalized Boolean algebra. -/
def orderIsoIicOfMem {R : Type*} [GeneralizedBooleanAlgebra R] {a b : R} (hab : b ≤ a) :
    Set.Iic (⟨b, hab⟩ : Set.Iic a) ≃o Set.Iic b where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, y.2.trans hab⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma coe_orderIsoIicOfMem_apply {R : Type*} [GeneralizedBooleanAlgebra R] {a b : R} (hab : b ≤ a)
    (x : Set.Iic (⟨b, hab⟩ : Set.Iic a)) :
    (orderIsoIicOfMem hab x : R) = x.1.1 := rfl

@[simp, grind =]
lemma coe_orderIsoIicOfMem_symm_apply {R : Type*} [GeneralizedBooleanAlgebra R] {a b : R}
    (hab : b ≤ a) (y : Set.Iic b) :
    ((orderIsoIicOfMem hab).symm y : R) = y.1 := rfl

/-- Relative complement interval `Set.Iic (⟨b, hab⟩ᶜ : Set.Iic a)` is order-isomorphic to
`Set.Iic (a \ b)`. -/
def orderIsoIicComplOfMem {R : Type*} [GeneralizedBooleanAlgebra R] {a b : R} (hab : b ≤ a) :
    Set.Iic (⟨b, hab⟩ᶜ : Set.Iic a) ≃o Set.Iic (a \ b) :=
  orderIsoIicOfMem sdiff_le

/-- Disjoint binary join interval `Set.Iic (b ⊔ c)` is order-isomorphic to `Set.Iic b × Set.Iic c`
in any generalized Boolean algebra. -/
def prodOrderIsoSup {R : Type*} [GeneralizedBooleanAlgebra R] {b c : R} (hbc : Disjoint b c) :
    Set.Iic b × Set.Iic c ≃o Set.Iic (b ⊔ c) where
  toFun p := ⟨p.1.1 ⊔ p.2.1, sup_le_sup p.1.2 p.2.2⟩
  invFun x := (⟨x.1 ⊓ b, inf_le_right⟩, ⟨x.1 ⊓ c, inf_le_right⟩)
  left_inv p := by
    rcases p with ⟨u, v⟩
    have hvb : (v : R) ⊓ b = ⊥ := (hbc.symm.mono_left v.2).eq_bot
    have huc : (u : R) ⊓ c = ⊥ := (hbc.mono_left u.2).eq_bot
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ((u : R) ⊔ (v : R)) ⊓ b = u.1
      rw [inf_sup_right, inf_eq_left.mpr u.2, hvb, sup_bot_eq]
    · change ((u : R) ⊔ (v : R)) ⊓ c = v.1
      rw [inf_sup_right, huc, inf_eq_left.mpr v.2, bot_sup_eq]
  right_inv x := Subtype.ext <| by
    change (x.1 ⊓ b) ⊔ (x.1 ⊓ c) = x.1
    rw [← inf_sup_left, inf_eq_left.mpr x.2]
  map_rel_iff' {p q} := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ sup_le_sup h.1 h.2⟩
    · calc
        (p.1 : R) = (p.1.1 ⊔ p.2.1) ⊓ b := by
          rw [inf_sup_right, inf_eq_left.mpr p.1.2, (hbc.symm.mono_left p.2.2).eq_bot, sup_bot_eq]
        _ ≤ (q.1.1 ⊔ q.2.1) ⊓ b := inf_le_inf_right b h
        _ = (q.1 : R) := by
          rw [inf_sup_right, inf_eq_left.mpr q.1.2, (hbc.symm.mono_left q.2.2).eq_bot, sup_bot_eq]
    · calc
        (p.2 : R) = (p.1.1 ⊔ p.2.1) ⊓ c := by
          rw [inf_sup_right, (hbc.mono_left p.1.2).eq_bot, inf_eq_left.mpr p.2.2, bot_sup_eq]
        _ ≤ (q.1.1 ⊔ q.2.1) ⊓ c := inf_le_inf_right c h
        _ = (q.2 : R) := by
          rw [inf_sup_right, (hbc.mono_left q.1.2).eq_bot, inf_eq_left.mpr q.2.2, bot_sup_eq]

@[simp, grind =]
lemma coe_prodOrderIsoSup_apply {R : Type*} [GeneralizedBooleanAlgebra R] {b c : R}
    (hbc : Disjoint b c) (p : Set.Iic b × Set.Iic c) :
    (prodOrderIsoSup hbc p : R) = p.1.1 ⊔ p.2.1 := rfl

@[simp, grind =]
lemma fst_prodOrderIsoSup_symm_apply {R : Type*} [GeneralizedBooleanAlgebra R] {b c : R}
    (hbc : Disjoint b c) (x : Set.Iic (b ⊔ c)) :
    ((prodOrderIsoSup hbc).symm x).1 = ⟨x.1 ⊓ b, inf_le_right⟩ := rfl

@[simp, grind =]
lemma snd_prodOrderIsoSup_symm_apply {R : Type*} [GeneralizedBooleanAlgebra R] {b c : R}
    (hbc : Disjoint b c) (x : Set.Iic (b ⊔ c)) :
    ((prodOrderIsoSup hbc).symm x).2 = ⟨x.1 ⊓ c, inf_le_right⟩ := rfl

end Set.Iic

namespace BooleanAlgebra

/-- A Boolean algebra `A` is a **direct factor** of a Boolean algebra `B` (`IsDirectFactor A B`)
if `A` is order-isomorphic to a principal lower interval `Set.Iic b` for some `b : B`. -/
def IsDirectFactor (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] : Prop :=
  ∃ b : B, Nonempty (A ≃o Set.Iic b)

/-- Definitional equality for `BooleanAlgebra.IsDirectFactor`. -/
theorem isDirectFactor_def (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] :
    IsDirectFactor A B = ∃ b : B, Nonempty (A ≃o Set.Iic b) := rfl

/-- Equivalence characterization of `BooleanAlgebra.IsDirectFactor`. -/
@[simp, grind =]
theorem isDirectFactor_iff (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] :
    IsDirectFactor A B ↔ ∃ b : B, Nonempty (A ≃o Set.Iic b) := Iff.rfl

/-- Every Boolean algebra is a direct factor of itself (via `b = ⊤`). -/
theorem isDirectFactor_refl (A : Type*) [BooleanAlgebra A] : IsDirectFactor A A :=
  ⟨⊤, ⟨{
    toFun := fun a ↦ ⟨a, @le_top A _ a⟩
    invFun := Subtype.val
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }⟩⟩

/-- Order-isomorphic Boolean algebras are direct factors of each other. -/
theorem isDirectFactor_of_orderIso {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) : IsDirectFactor A B :=
  ⟨⊤, ⟨{
    toFun := fun a ↦ ⟨e a, @le_top B _ (e a)⟩
    invFun := fun b ↦ e.symm b.1
    left_inv := fun a ↦ e.symm_apply_apply a
    right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1)
    map_rel_iff' := e.le_iff_le }⟩⟩

/-- Transitivity of `BooleanAlgebra.IsDirectFactor`. -/
theorem isDirectFactor_trans {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [BooleanAlgebra C] (hAB : IsDirectFactor A B) (hBC : IsDirectFactor B C) :
    IsDirectFactor A C := by
  obtain ⟨b, ⟨e₁⟩⟩ := hAB
  obtain ⟨c, ⟨e₂⟩⟩ := hBC
  refine ⟨(e₂ b).1, ⟨?_⟩⟩
  exact (e₁.trans (e₂.Iic b)).trans (Set.Iic.orderIsoIicOfMem (e₂ b).2)

/-- Congruence of `BooleanAlgebra.IsDirectFactor` under order isomorphisms in both arguments. -/
theorem isDirectFactor_congr {A₁ A₂ B₁ B₂ : Type*} [BooleanAlgebra A₁] [BooleanAlgebra A₂]
    [BooleanAlgebra B₁] [BooleanAlgebra B₂] (eA : A₁ ≃o A₂) (eB : B₁ ≃o B₂) :
    IsDirectFactor A₁ B₁ ↔ IsDirectFactor A₂ B₂ :=
  ⟨fun h ↦ isDirectFactor_trans (isDirectFactor_of_orderIso eA.symm)
    (isDirectFactor_trans h (isDirectFactor_of_orderIso eB)),
   fun h ↦ isDirectFactor_trans (isDirectFactor_of_orderIso eA)
    (isDirectFactor_trans h (isDirectFactor_of_orderIso eB.symm))⟩

/-- `A` is a direct factor of the binary product `A × B`. -/
theorem isDirectFactor_prod_left (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] :
    IsDirectFactor A (A × B) :=
  ⟨(⊤, ⊥), ⟨{
    toFun := fun a ↦ ⟨(a, ⊥), @le_top A _ a, le_rfl⟩
    invFun := fun p ↦ p.1.1
    left_inv := fun _ ↦ rfl
    right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (le_bot_iff.mp p.2.2).symm)
    map_rel_iff' := ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl⟩⟩ }⟩⟩

/-- `B` is a direct factor of the binary product `A × B`. -/
theorem isDirectFactor_prod_right (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] :
    IsDirectFactor B (A × B) :=
  ⟨(⊥, ⊤), ⟨{
    toFun := fun b ↦ ⟨(⊥, b), le_rfl, @le_top B _ b⟩
    invFun := fun p ↦ p.1.2
    left_inv := fun _ ↦ rfl
    right_inv := fun p ↦ Subtype.ext (Prod.ext (le_bot_iff.mp p.2.1).symm rfl)
    map_rel_iff' := ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩ }⟩⟩

/-- In a generalized Boolean algebra, `a ≤ b` makes `Set.Iic a` a direct factor of `Set.Iic b`. -/
theorem isDirectFactor_iic_of_le {R : Type*} [GeneralizedBooleanAlgebra R] {a b : R} (hab : a ≤ b) :
    IsDirectFactor (Set.Iic a) (Set.Iic b) :=
  ⟨⟨a, hab⟩, ⟨(Set.Iic.orderIsoIicOfMem hab).symm⟩⟩

/-- If `B` is subsingleton and `IsDirectFactor A B`, then `A` is subsingleton. -/
theorem subsingleton_of_isDirectFactor {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [Subsingleton B] (hAB : IsDirectFactor A B) : Subsingleton A := by
  obtain ⟨b, ⟨e⟩⟩ := hAB
  exact e.toEquiv.subsingleton

end BooleanAlgebra

end DirectFactors

/-! ### Pseudo-indecomposable elements and primitive generalized Boolean algebras -/

section PseudoIndecomposableAndPrimitive

namespace GeneralizedBooleanAlgebra

/-- An element `a` of a generalized Boolean algebra `R` is **pseudo-indecomposable (PI)** if
`a ≠ ⊥` and for every `b ≤ a`, either `Set.Iic b ≃o Set.Iic a` or
`Set.Iic (a \ b) ≃o Set.Iic a`. -/
def IsPseudoIndecomposable {R : Type*} [GeneralizedBooleanAlgebra R] (a : R) : Prop :=
  a ≠ ⊥ ∧ ∀ b : R, b ≤ a →
    Nonempty (Set.Iic b ≃o Set.Iic a) ∨ Nonempty (Set.Iic (a \ b) ≃o Set.Iic a)

/-- Definitional equality for `GeneralizedBooleanAlgebra.IsPseudoIndecomposable`. -/
theorem isPseudoIndecomposable_def {R : Type*} [GeneralizedBooleanAlgebra R] (a : R) :
    IsPseudoIndecomposable a = (a ≠ ⊥ ∧ ∀ b : R, b ≤ a →
      Nonempty (Set.Iic b ≃o Set.Iic a) ∨ Nonempty (Set.Iic (a \ b) ≃o Set.Iic a)) :=
  rfl

/-- Equivalence characterization of `GeneralizedBooleanAlgebra.IsPseudoIndecomposable`. -/
@[simp, grind =]
theorem isPseudoIndecomposable_iff {R : Type*} [GeneralizedBooleanAlgebra R] (a : R) :
    IsPseudoIndecomposable a ↔ a ≠ ⊥ ∧ ∀ b : R, b ≤ a →
      Nonempty (Set.Iic b ≃o Set.Iic a) ∨ Nonempty (Set.Iic (a \ b) ≃o Set.Iic a) :=
  Iff.rfl

/-- Every pseudo-indecomposable element is nonzero (`a ≠ ⊥`). -/
theorem IsPseudoIndecomposable.ne_bot {R : Type*} [GeneralizedBooleanAlgebra R] {a : R}
    (ha : IsPseudoIndecomposable a) : a ≠ ⊥ :=
  ha.1

/-- Pseudo-indecomposability depends only on the order-isomorphism type of the principal lower
interval `Set.Iic a`. -/
theorem isPseudoIndecomposable_of_orderIso_Iic {R S : Type*} [GeneralizedBooleanAlgebra R]
    [GeneralizedBooleanAlgebra S] {a : R} {b : S} (ha : IsPseudoIndecomposable a)
    (e : Set.Iic a ≃o Set.Iic b) : IsPseudoIndecomposable b := by
  refine ⟨fun hb0 ↦ ha.ne_bot ?_, fun y hyb ↦ ?_⟩
  · have hne : (⟨⊥, bot_le⟩ : Set.Iic a) ≠ ⟨a, le_rfl⟩ :=
      fun h ↦ ha.ne_bot (Subtype.ext_iff.mp h).symm
    have heq : e ⟨⊥, bot_le⟩ = e ⟨a, le_rfl⟩ :=
      Subtype.ext (le_bot_iff.mp ((e ⟨⊥, bot_le⟩).2.trans hb0.le) |>.trans
        (le_bot_iff.mp ((e ⟨a, le_rfl⟩).2.trans hb0.le)).symm)
    exact False.elim (hne (e.injective heq))
  · let y' : Set.Iic b := ⟨y, hyb⟩
    let x' : Set.Iic a := e.symm y'
    have hcomp : e.symm y'ᶜ = x'ᶜ := map_compl e.symm y'
    rcases ha.2 x'.1 x'.2 with hx | hx
    · obtain ⟨ex⟩ := hx
      refine Or.inl ⟨?_⟩
      exact (((Set.Iic.orderIsoIicOfMem hyb).symm.trans
        ((e.symm.Iic y').trans (Set.Iic.orderIsoIicOfMem x'.2))).trans ex).trans e
    · obtain ⟨ex⟩ := hx
      refine Or.inr ⟨?_⟩
      let hexc : Set.Iic (y'ᶜ : Set.Iic b) ≃o Set.Iic (x'ᶜ : Set.Iic a) :=
        (e.symm.Iic y'ᶜ).trans
          { toFun := fun z ↦ ⟨z.1, hcomp ▸ z.2⟩
            invFun := fun z ↦ ⟨z.1, hcomp.symm ▸ z.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
      exact (((Set.Iic.orderIsoIicComplOfMem hyb).symm.trans hexc).trans
        ((Set.Iic.orderIsoIicComplOfMem x'.2).trans ex)).trans e

/-- Two elements with order-isomorphic principal lower intervals are simultaneously
pseudo-indecomposable. -/
theorem isPseudoIndecomposable_iff_of_orderIso_Iic {R S : Type*} [GeneralizedBooleanAlgebra R]
    [GeneralizedBooleanAlgebra S] {a : R} {b : S} (e : Set.Iic a ≃o Set.Iic b) :
    IsPseudoIndecomposable a ↔ IsPseudoIndecomposable b :=
  ⟨fun ha ↦ isPseudoIndecomposable_of_orderIso_Iic ha e,
   fun hb ↦ isPseudoIndecomposable_of_orderIso_Iic hb e.symm⟩

end GeneralizedBooleanAlgebra

/-- Every atom in a generalized Boolean algebra is pseudo-indecomposable. -/
theorem IsAtom.isPseudoIndecomposable {R : Type*} [GeneralizedBooleanAlgebra R] {a : R}
    (ha : IsAtom a) : GeneralizedBooleanAlgebra.IsPseudoIndecomposable a := by
  refine ⟨ha.ne_bot, fun b hba ↦ ?_⟩
  rcases eq_or_lt_of_le hba with rfl | hlt
  · exact Or.inl ⟨OrderIso.refl _⟩
  · have hb0 : b = ⊥ := ha.2 b hlt
    rw [hb0, sdiff_bot]
    exact Or.inr ⟨OrderIso.refl _⟩

namespace GeneralizedBooleanAlgebra

/-- A generalized Boolean algebra `R` is **primitive** if every element of `R` is a finite
supremum of pairwise disjoint pseudo-indecomposable elements. -/
class IsPrimitive (R : Type*) [GeneralizedBooleanAlgebra R] : Prop where
  /-- Every element is a finite supremum of pairwise disjoint pseudo-indecomposable elements. -/
  exists_finset_disjoint_sup : ∀ a : R, ∃ s : Finset R,
    (s : Set R).Pairwise Disjoint ∧ (∀ b ∈ s, IsPseudoIndecomposable b) ∧ s.sup id = a

/-- Definitional characterization of `GeneralizedBooleanAlgebra.IsPrimitive`. -/
theorem isPrimitive_def (R : Type*) [GeneralizedBooleanAlgebra R] :
    IsPrimitive R ↔ ∀ a : R, ∃ s : Finset R,
      (s : Set R).Pairwise Disjoint ∧ (∀ b ∈ s, IsPseudoIndecomposable b) ∧ s.sup id = a :=
  ⟨fun h ↦ h.exists_finset_disjoint_sup, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `GeneralizedBooleanAlgebra.IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff (R : Type*) [GeneralizedBooleanAlgebra R] :
    IsPrimitive R ↔ ∀ a : R, ∃ s : Finset R,
      (s : Set R).Pairwise Disjoint ∧ (∀ b ∈ s, IsPseudoIndecomposable b) ∧ s.sup id = a :=
  ⟨fun h ↦ h.exists_finset_disjoint_sup, fun h ↦ ⟨h⟩⟩

end GeneralizedBooleanAlgebra

/-- Pseudo-indecomposability is preserved and reflected by order isomorphisms. -/
theorem OrderIso.isPseudoIndecomposable_iff {R S : Type*} [GeneralizedBooleanAlgebra R]
    [GeneralizedBooleanAlgebra S] (e : R ≃o S) (a : R) :
    GeneralizedBooleanAlgebra.IsPseudoIndecomposable a ↔
      GeneralizedBooleanAlgebra.IsPseudoIndecomposable (e a) :=
  GeneralizedBooleanAlgebra.isPseudoIndecomposable_iff_of_orderIso_Iic (e.Iic a)

private lemma isPrimitive_of_orderIso {R S : Type*} [GeneralizedBooleanAlgebra R]
    [GeneralizedBooleanAlgebra S] (e : R ≃o S) [GeneralizedBooleanAlgebra.IsPrimitive R] :
    GeneralizedBooleanAlgebra.IsPrimitive S := by
  classical
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨s, hdisj, hpi, hsup⟩ :=
    GeneralizedBooleanAlgebra.IsPrimitive.exists_finset_disjoint_sup (e.symm b)
  refine ⟨s.image e, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    have hxy : x' ≠ y' := fun h ↦ hne (congrArg e h)
    rw [disjoint_iff, ← map_inf, disjoint_iff.mp (hdisj hx' hy' hxy), map_bot]
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨x', hx', rfl⟩
    exact (e.isPseudoIndecomposable_iff x').mp (hpi x' hx')
  · rw [Finset.sup_image]
    have hmap : ∀ t : Finset R, t.sup (id ∘ ⇑e) = e (t.sup id) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert x t _ ih => rw [Finset.sup_insert, Finset.sup_insert, map_sup, ih]; rfl
    rw [hmap s, hsup, e.apply_symm_apply]

/-- Primitivity of generalized Boolean algebras is invariant under order isomorphism. -/
theorem OrderIso.isPrimitive_iff {R S : Type*} [GeneralizedBooleanAlgebra R]
    [GeneralizedBooleanAlgebra S] (e : R ≃o S) :
    GeneralizedBooleanAlgebra.IsPrimitive R ↔ GeneralizedBooleanAlgebra.IsPrimitive S :=
  ⟨fun _ ↦ isPrimitive_of_orderIso e, fun _ ↦ isPrimitive_of_orderIso e.symm⟩

namespace GeneralizedBooleanAlgebra

/-- Every well-founded generalized Boolean algebra (in particular, every finite Boolean algebra) is
primitive. -/
instance (priority := 100) instIsPrimitiveOfWellFoundedLT {R : Type*}
    [GeneralizedBooleanAlgebra R] [WellFoundedLT R] : IsPrimitive R := by
  classical
  refine ⟨fun a ↦ ?_⟩
  let s₀ := BooleanAlgebra.atomsBelow (⊤ : Set.Iic a)
  refine ⟨s₀.map ⟨fun z ↦ z.1.1, fun z₁ z₂ h ↦ Subtype.ext (Subtype.ext h)⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨x', _, rfl⟩
    rcases hy with ⟨y', _, rfl⟩
    have hxy : x' ≠ y' := fun h ↦ hne (congrArg (fun z : {z : Set.Iic a // IsAtom z} ↦ z.1.1) h)
    have hdisj := BooleanAlgebra.disjoint_coe_atom_iff_ne.mpr hxy
    rw [disjoint_iff] at hdisj ⊢
    exact congrArg Subtype.val hdisj
  · intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨x', _, rfl⟩
    have hatom : IsAtom x'.1.1 :=
      ⟨fun h ↦ x'.2.ne_bot (Subtype.ext h), fun z hza ↦ by
        rcases x'.2.le_iff.mp (show (⟨z, hza.le.trans x'.1.2⟩ : Set.Iic a) ≤ x'.1 from hza.le) with
          h0 | h1
        · exact congrArg Subtype.val h0
        · exact False.elim (hza.ne (congrArg Subtype.val h1))⟩
    exact hatom.isPseudoIndecomposable
  · rw [Finset.sup_map]
    have hval : (s₀.sup (fun z : {z : Set.Iic a // IsAtom z} ↦ z.1.1)) =
        (s₀.sup Subtype.val : Set.Iic a).1 := by
      induction s₀ using Finset.induction_on with
      | empty => rfl
      | insert z s _ ih => rw [Finset.sup_insert, Finset.sup_insert, ih]; rfl
    exact hval.trans (congrArg Subtype.val (BooleanAlgebra.sup_atomsBelow (⊤ : Set.Iic a)))

end GeneralizedBooleanAlgebra

end PseudoIndecomposableAndPrimitive

/-! ### Locally compact $\omega$-Stone spaces and compact opens -/

section BooleanSpaces

open scoped PaperLib

namespace StoneSpectrum

/-- Second-countability of `StoneSpectrum B` for any countable Boolean algebra `B`. -/
instance secondCountableTopology (B : Type*) [BooleanAlgebra B] [Countable B] :
    SecondCountableTopology (StoneSpectrum B) :=
  StoneSpectrum.isTopologicalBasis_range_basicSet.secondCountableTopology (Set.countable_range _)

/-- Every `StoneSpectrum B` is a Boolean space. -/
instance instIsBooleanSpace (B : Type*) [BooleanAlgebra B] :
    PaperLib.IsBooleanSpace (StoneSpectrum B) where
  t2Space := inferInstance
  isTopologicalBasis_isCompact_isOpen :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.2) fun x U hx hU ↦ by
      obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ :=
        StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hx hU
      exact ⟨StoneSpectrum.basicSet a,
        ⟨(StoneSpectrum.isClopen_basicSet a).isClosed.isCompact,
          (StoneSpectrum.isClopen_basicSet a).isOpen⟩, hxa, haU⟩

end StoneSpectrum

namespace IsBooleanSpace

/-- Every Boolean space is zero-dimensional. -/
scoped instance (priority := 100) toZeroDimensionalSpace {X : Type*} [TopologicalSpace X]
    [PaperLib.IsBooleanSpace X] : ZeroDimensionalSpace X :=
  zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr <|
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun x U hx hU ↦ by
      obtain ⟨K, hKc, hKo, hxK, hKU⟩ :=
        PaperLib.IsBooleanSpace.exists_isCompact_isOpen_subset hU hx
      exact ⟨K, ⟨hKc.isClosed, hKo⟩, hxK, hKU⟩

/-- Every compact-open subspace of a Boolean space is a Boolean space. -/
instance instCompactOpensSubtype {W : Type*} [TopologicalSpace W] [PaperLib.IsBooleanSpace W]
    (A : TopologicalSpace.CompactOpens W) : PaperLib.IsBooleanSpace (A : Set W) where
  t2Space := inferInstance
  isTopologicalBasis_isCompact_isOpen :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.2) fun x U hx hU ↦ by
      obtain ⟨K, hKc, hKo, hxK, hKU⟩ :=
        PaperLib.IsBooleanSpace.exists_isCompact_isOpen_subset
          (A.isOpen.isOpenMap_subtype_val U hU) ⟨x, hx, rfl⟩
      refine ⟨Subtype.val ⁻¹' (K ∩ A),
        ⟨Topology.IsInducing.subtypeVal.isCompact_preimage' (hKc.inter_right A.isCompact.isClosed)
          (by rw [Subtype.range_coe]; exact Set.inter_subset_right),
         (hKo.inter A.isOpen).preimage continuous_subtype_val⟩, ⟨hxK, x.2⟩, fun y hy ↦ ?_⟩
      obtain ⟨z, hzU, hzy⟩ := hKU hy.1
      exact Subtype.ext hzy ▸ hzU

/-- A disjoint union of Boolean spaces is a Boolean space. -/
instance instSigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, PaperLib.IsBooleanSpace (X i)] : PaperLib.IsBooleanSpace (Σ i, X i) where
  t2Space := inferInstance
  isTopologicalBasis_isCompact_isOpen :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.2)
      fun ⟨i, x⟩ U hx hU ↦ by
        obtain ⟨K, hKc, hKo, hxK, hKU⟩ :=
          PaperLib.IsBooleanSpace.exists_isCompact_isOpen_subset
            (hU.preimage continuous_sigmaMk) hx
        exact ⟨Sigma.mk i '' K,
          ⟨hKc.image continuous_sigmaMk, isOpenMap_sigmaMk _ hKo⟩,
          ⟨x, hxK, rfl⟩, Set.image_subset_iff.mpr hKU⟩

end IsBooleanSpace

namespace TopologicalSpace

namespace CompactOpens

/-- In a locally compact zero-dimensional space `W`, the family of compact open subsets
forms a topological basis. -/
theorem isTopologicalBasis (W : Type*) [TopologicalSpace W]
    [LocallyCompactSpace W] [ZeroDimensionalSpace W] :
    IsTopologicalBasis (Set.range (fun A : CompactOpens W ↦ (A : Set W))) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨A, rfl⟩
    exact A.isOpen
  · intro w U hw hU
    obtain ⟨K, hKc, hwK, hKU⟩ := exists_compact_subset hU hw
    obtain ⟨V, ⟨hVcl, hwV⟩, hVK⟩ :=
      (nhds_basis_isClopen w).mem_iff.mp (isOpen_interior.mem_nhds hwK)
    have hVsub : V ⊆ K := fun x hx ↦ interior_subset (hVK hx)
    have hVc : IsCompact V := hKc.of_isClosed_subset hVcl.isClosed hVsub
    exact ⟨V, ⟨⟨⟨V, hVc⟩, hVcl.isOpen⟩, rfl⟩, hwV, hVsub.trans hKU⟩

end CompactOpens

end TopologicalSpace

/-- Every locally compact Hausdorff zero-dimensional space is a Boolean space. -/
theorem IsBooleanSpace.of_locallyCompact_zeroDimensional (W : Type*) [TopologicalSpace W]
    [T2Space W] [LocallyCompactSpace W] [ZeroDimensionalSpace W] :
    PaperLib.IsBooleanSpace W where
  t2Space := inferInstance
  isTopologicalBasis_isCompact_isOpen := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.2)
      fun w U hw hU ↦ ?_
    obtain ⟨_, ⟨A, rfl⟩, hwA, hAU⟩ :=
      (TopologicalSpace.CompactOpens.isTopologicalBasis W).exists_subset_of_mem_open hw hU
    exact ⟨A, ⟨A.isCompact, A.isOpen⟩, hwA, hAU⟩

namespace TopologicalSpace

namespace CompactOpens

/-- In a second-countable locally compact zero-dimensional space `W`, the family `CompactOpens W`
of compact open subsets is countable. -/
scoped instance instCountable (W : Type*) [TopologicalSpace W] [LocallyCompactSpace W]
    [ZeroDimensionalSpace W] [SecondCountableTopology W] : Countable (CompactOpens W) := by
  classical
  obtain ⟨S, hSB, hSc, hS⟩ := (isTopologicalBasis W).exists_countable
  let B₀ : Set (CompactOpens W) := (fun A : CompactOpens W ↦ (A : Set W)) ⁻¹' S
  have hB₀c : B₀.Countable := hSc.preimage SetLike.coe_injective
  let _ : Countable B₀ := hB₀c.to_subtype
  have himg : (fun A : CompactOpens W ↦ (A : Set W)) '' B₀ = S :=
    Set.image_preimage_eq_iff.mpr hSB
  have hS_basis : IsTopologicalBasis ((fun A : CompactOpens W ↦ (A : Set W)) '' B₀) :=
    himg ▸ hS
  let f : Finset B₀ → CompactOpens W := fun s ↦ s.sup Subtype.val
  have hsurj : Function.Surjective f := by
    intro A
    have hex : ∀ w : A, ∃ U : B₀, w.1 ∈ (U.1 : Set W) ∧ (U.1 : Set W) ⊆ (A : Set W) := fun w ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hwU, hUA⟩ :=
        hS_basis.exists_subset_of_mem_open w.2 A.isOpen
      exact ⟨⟨U, hU⟩, hwU, hUA⟩
    choose U hwU hUA using hex
    obtain ⟨t, ht⟩ := A.isCompact.elim_finite_subcover
      (fun w : A ↦ (U w : Set W)) (fun w ↦ (U w).1.isOpen)
      (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwU ⟨w, hw⟩⟩)
    refine ⟨t.image U, CompactOpens.ext ?_⟩
    dsimp only [f]
    rw [Finset.sup_image, coe_finsetSup]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun w _ ↦ hUA w) ?_
    intro w hw
    obtain ⟨w₀, hw₀t, hww₀⟩ := Set.mem_iUnion₂.mp (ht hw)
    exact Set.mem_iUnion₂.mpr ⟨w₀, hw₀t, hww₀⟩
  exact hsurj.countable

/-- A locally compact zero-dimensional space `W` is second-countable if and only if
its family `CompactOpens W` of compact open subsets is countable. -/
theorem instCountable_iff_secondCountableTopology (W : Type*) [TopologicalSpace W]
    [LocallyCompactSpace W] [ZeroDimensionalSpace W] :
    Countable (CompactOpens W) ↔ SecondCountableTopology W :=
  ⟨fun _ ↦ (isTopologicalBasis W).secondCountableTopology (Set.countable_range _),
   fun _ ↦ instCountable W⟩

/-- In a compact Hausdorff space `X`, compact open subsets coincide order-isomorphically with
clopen subsets. -/
def toClopensOrderIso (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    CompactOpens X ≃o Clopens X where
  toFun A := A.toClopens
  invFun K := ⟨⟨K, K.isClosed.isCompact⟩, K.isOpen⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma coe_toClopensOrderIso_apply {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : CompactOpens X) : (toClopensOrderIso X A : Set X) = (A : Set X) := rfl

@[simp, grind =]
lemma coe_toClopensOrderIso_symm_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (K : Clopens X) : ((toClopensOrderIso X).symm K : Set X) = (K : Set X) := rfl

/-- For a compact open subset `A` of a topological space `W`, the principal lower interval
`Set.Iic A` in `CompactOpens W` is order-isomorphic to `CompactOpens A`. -/
def subspaceCompactOpensOrderIso {W : Type*} [TopologicalSpace W]
    (A : CompactOpens W) : Set.Iic A ≃o CompactOpens A where
  toFun B :=
    ⟨⟨Subtype.val ⁻¹' (B.1 : Set W),
      Topology.IsInducing.subtypeVal.isCompact_preimage' B.1.isCompact
        (by rw [Subtype.range_coe]; exact B.2)⟩,
     B.1.isOpen.preimage continuous_subtype_val⟩
  invFun K :=
    ⟨⟨⟨Subtype.val '' (K : Set A), K.isCompact.image continuous_subtype_val⟩,
      A.isOpen.isOpenMap_subtype_val _ K.isOpen⟩,
     Subtype.coe_image_subset (A : Set W) (K : Set A)⟩
  left_inv B := Subtype.ext (CompactOpens.ext (Set.image_preimage_eq_iff.mpr
    (by rw [Subtype.range_coe]; exact B.2)))
  right_inv K := CompactOpens.ext (Set.preimage_image_eq _ Subtype.val_injective)
  map_rel_iff' {B₁ B₂} := by
    change Subtype.val ⁻¹' (B₁.1 : Set W) ⊆ Subtype.val ⁻¹' (B₂.1 : Set W) ↔
      (B₁.1 : Set W) ⊆ (B₂.1 : Set W)
    rw [Set.preimage_subset_preimage_iff (by rw [Subtype.range_coe]; exact B₁.2)]

@[simp, grind =]
lemma coe_subspaceCompactOpensOrderIso_apply {W : Type*} [TopologicalSpace W]
    (A : CompactOpens W) (B : Set.Iic A) :
    (subspaceCompactOpensOrderIso A B : Set A) = Subtype.val ⁻¹' (B.1 : Set W) := rfl

@[simp, grind =]
lemma coe_subspaceCompactOpensOrderIso_symm_apply {W : Type*} [TopologicalSpace W]
    (A : CompactOpens W) (K : CompactOpens A) :
    ((subspaceCompactOpensOrderIso A).symm K : Set W) = Subtype.val '' (K : Set A) :=
  rfl

/-- For a compact open subset `A` of a Hausdorff space `W`, the principal lower interval
`Set.Iic A` in `CompactOpens W` is order-isomorphic to `Clopens A`. -/
def subspaceClopensOrderIso {W : Type*} [TopologicalSpace W] [T2Space W]
    (A : CompactOpens W) : Set.Iic A ≃o Clopens A :=
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp A.isCompact
  (subspaceCompactOpensOrderIso A).trans (toClopensOrderIso A)

@[simp, grind =]
lemma coe_subspaceClopensOrderIso_apply {W : Type*} [TopologicalSpace W] [T2Space W]
    (A : CompactOpens W) (B : Set.Iic A) :
    (subspaceClopensOrderIso A B : Set A) = Subtype.val ⁻¹' (B.1 : Set W) := rfl

@[simp, grind =]
lemma coe_subspaceClopensOrderIso_symm_apply {W : Type*} [TopologicalSpace W] [T2Space W]
    (A : CompactOpens W) (K : Clopens A) :
    ((subspaceClopensOrderIso A).symm K : Set W) = Subtype.val '' (K : Set A) := rfl

end CompactOpens

end TopologicalSpace

namespace IsBooleanSpace

/-- In a second-countable Boolean space `W`, the family `CompactOpens W` of compact open subsets
is countable. -/
scoped instance instCountableCompactOpens (W : Type*) [TopologicalSpace W]
    [PaperLib.IsBooleanSpace W] [SecondCountableTopology W] :
    Countable (TopologicalSpace.CompactOpens W) :=
  TopologicalSpace.CompactOpens.instCountable W

end IsBooleanSpace

end BooleanSpaces

/-! ### Positive and negative domain witnesses -/

namespace GeneralizedBooleanAlgebra

/-- Positive witness: `Bool × Bool` is a primitive Boolean algebra. -/
theorem isPrimitive_boolProd : IsPrimitive (Bool × Bool) :=
  inferInstance

/-- Negative witness: `(true, true) : Bool × Bool` is not pseudo-indecomposable, as splitting
along `(true, false)` leaves two two-element intervals whereas `Set.Iic (true, true)` has
cardinality four. -/
theorem not_isPseudoIndecomposable_top_boolProd :
    ¬ IsPseudoIndecomposable (⊤ : Bool × Bool) := by
  intro hpi
  have hle : (true, false) ≤ (⊤ : Bool × Bool) := ⟨le_rfl, Bool.false_le true⟩
  rcases hpi.2 (true, false) hle with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have hc := Fintype.card_congr e.toEquiv
    have h1 : Fintype.card (Set.Iic (true, false)) = 2 := by decide
    have h2 : Fintype.card (Set.Iic (⊤ : Bool × Bool)) = 4 := by decide
    omega
  · have hc := Fintype.card_congr e.toEquiv
    have h1 : Fintype.card (Set.Iic ((⊤ : Bool × Bool) \ (true, false))) = 2 := by decide
    have h2 : Fintype.card (Set.Iic (⊤ : Bool × Bool)) = 4 := by decide
    omega

end GeneralizedBooleanAlgebra
