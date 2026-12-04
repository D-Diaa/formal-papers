module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLatticeIntervals

import Mathlib.Order.Bounds.OrderIso
import Mathlib.Tactic.TFAE

/-!
# Saturated Complete Lattices and the Powerset Representation Theorem

This module develops saturated (atomistic) complete lattices and the powerset representation
theorem for frames and complete distributive lattices, together with principal-downset
(`Set.Iic u`) atom, completeness, and atomisticity transfer lemmas.

In a complete lattice `α`, being atomistic (`IsAtomistic α`) is equivalent to the saturation
identity `∀ x : α, x = sSup {a : α | IsAtom a ∧ a ≤ x}` (and equivalently to taking the supremum
over proper atoms together with `⊥`, corresponding to conventions where `⊥` is counted among
improper atoms). Every complete, modular, atomic, complemented lattice — in particular every
complete distributive atomic complemented lattice — is atomistic. In a frame `Order.Frame α`
(and in particular in any `CompleteDistribLattice α`), atomisticity, being atomic and
complemented, and being order-isomorphic to the powerset `Set {a : α // IsAtom a}` of its atoms
are all equivalent, and every atomistic frame upgrades to a `CompleteAtomicBooleanAlgebra`.

## Main declarations

- `Order.isAtom_or_eq_bot_iff`, `Order.isAtomic_iff_forall_ne_bot`: bridge between Mathlib's
  proper-atom predicate `IsAtom` (`a ≠ ⊥` minimal) and the improper-atom convention
  `∀ q, q ≤ p ↔ q = p ∨ q = ⊥`, together with the `q ≠ ⊥ ↔ ∃ a, IsAtom a ∧ a ≤ q` characterization
  of `IsAtomic`.
- `Order.isAtomistic_iff_forall_eq_sSup_atoms`,
  `Order.isAtomistic_iff_forall_eq_sSup_atoms_or_bot`: saturation characterizations of
  `IsAtomistic α` in a complete lattice.
- `Order.Frame.atomOrderIso`: explicit powerset order isomorphism `α ≃o Set {a : α // IsAtom a}`
  for an atomistic frame, with `atomOrderIso_def`, `atomOrderIso_apply`, `mem_atomOrderIso_iff`,
  `atomOrderIso_symm_apply`, `atomOrderIso_bot`, `atomOrderIso_top`, `atomOrderIso_sup`, and
  `atomOrderIso_inf`.
- `Order.OrderIso.isAtomistic_iff`: order-isomorphism invariance of `IsAtomistic`.
- `Order.isAtomistic_of_isAtomic_of_complemented`: every complete, modular, atomic,
  complemented lattice is atomistic.
- `Order.Frame.isAtomistic_tfae`: `List.TFAE` equivalence between `IsAtomistic α`,
  `IsAtomic α ∧ ComplementedLattice α`, and `Nonempty (α ≃o Set {a : α // IsAtom a})` in any
  frame `Order.Frame α`, with pairwise equivalence corollaries
  `Order.Frame.isAtomistic_iff_isAtomic_and_complementedLattice` and
  `Order.Frame.isAtomistic_iff_nonempty_atomOrderIso`.
- `Order.Frame.completeAtomicBooleanAlgebraOfIsAtomistic`: non-instance upgrade from an
  atomistic frame to `CompleteAtomicBooleanAlgebra α`.
- `Order.isAtom_Iic_iff`, `Order.Iic.atomEquiv`, `Order.Iic.frame`,
  `Order.Iic.completeDistribLattice`, `Order.sSup_coe_Iic`, `Order.isAtomistic_Iic_iff`,
  `Order.isAtomistic_Iic_of_isAtomistic`, `Order.Iic.atomOrderIso`: principal-downset atom,
  distributivity, supremum, atomisticity, and powerset-isomorphism APIs on `Set.Iic u`.
- `Order.not_complementedLattice_fin_three`, `Order.not_isAtomistic_fin_three`,
  `Order.set_fin_three_satisfies_isAtomistic_tfae`: hypothesis-sharpness counterexample on
  `Fin 3` and concrete powerset witness on `Set (Fin 3)`.
-/

@[expose] public section

namespace Order

/-! ### Proper vs. improper atoms and saturation characterizations -/

section AtomAndSaturation

/-- In a partially ordered set with bottom `⊥`, an element `p` is either a proper atom (`IsAtom p`)
or equal to `⊥` if and only if the elements below `p` are precisely `p` and `⊥`. -/
theorem isAtom_or_eq_bot_iff {α : Type*} [PartialOrder α] [OrderBot α] {p : α} :
    (IsAtom p ∨ p = ⊥) ↔ ∀ q : α, q ≤ p ↔ q = p ∨ q = ⊥ := by
  constructor
  · rintro (hp | rfl) q
    · rw [hp.le_iff, or_comm]
    · simp [le_bot_iff]
  · intro h
    by_cases hp : p = ⊥
    · exact Or.inr hp
    · refine Or.inl ⟨hp, fun q hqp ↦ ?_⟩
      exact ((h q).mp hqp.le).resolve_left hqp.ne

/-- A partially ordered set with bottom `⊥` is atomic (`IsAtomic α`) if and only if every element
satisfies `q ≠ ⊥ ↔ ∃ a : α, IsAtom a ∧ a ≤ q`. -/
theorem isAtomic_iff_forall_ne_bot {α : Type*} [PartialOrder α] [OrderBot α] :
    IsAtomic α ↔ ∀ q : α, q ≠ ⊥ ↔ ∃ a : α, IsAtom a ∧ a ≤ q := by
  rw [isAtomic_iff]
  refine forall_congr' fun q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨fun hq ↦ h.resolve_left hq, ?_⟩
    rintro ⟨a, ha, haq⟩ rfl
    exact ha.ne_bot (le_bot_iff.mp haq)
  · by_cases hq : q = ⊥
    · exact Or.inl hq
    · exact Or.inr (h.mp hq)

section CompleteLattice

variable {α : Type*} [CompleteLattice α]

/-- A complete lattice `α` is atomistic (saturated) if and only if every element `x : α` equals
the supremum of the atoms lying below `x`. -/
theorem isAtomistic_iff_forall_eq_sSup_atoms :
    IsAtomistic α ↔ ∀ x : α, x = sSup {a : α | IsAtom a ∧ a ≤ x} := by
  refine ⟨fun _ x ↦ (sSup_atoms_le_eq x).symm, fun h ↦ ?_⟩
  exact CompleteLattice.isAtomistic_iff.mpr fun x ↦
    ⟨{a : α | IsAtom a ∧ a ≤ x}, h x, fun _ ha ↦ ha.1⟩

/-- Including `⊥` among the summands does not alter the saturation supremum: for every `x : α`,
`sSup {a : α | (IsAtom a ∨ a = ⊥) ∧ a ≤ x} = sSup {a : α | IsAtom a ∧ a ≤ x}`. -/
theorem sSup_atoms_or_bot_le_eq (x : α) :
    sSup {a : α | (IsAtom a ∨ a = ⊥) ∧ a ≤ x} = sSup {a : α | IsAtom a ∧ a ≤ x} := by
  refine le_antisymm (sSup_le fun a ha ↦ ?_) (sSup_le_sSup fun a ha ↦ ⟨Or.inl ha.1, ha.2⟩)
  rcases ha.1 with hatom | rfl
  · exact le_sSup ⟨hatom, ha.2⟩
  · exact bot_le

/-- A complete lattice `α` is atomistic if and only if every element `x : α` equals the supremum
of all elements `a ≤ x` that are either atoms or `⊥`. -/
theorem isAtomistic_iff_forall_eq_sSup_atoms_or_bot :
    IsAtomistic α ↔ ∀ x : α, x = sSup {a : α | (IsAtom a ∨ a = ⊥) ∧ a ≤ x} := by
  simp_rw [sSup_atoms_or_bot_le_eq]
  exact isAtomistic_iff_forall_eq_sSup_atoms

end CompleteLattice

end AtomAndSaturation

/-! ### Order-isomorphism invariance of atomisticity -/

section OrderIsoTransfer

variable {α β : Type*} [PartialOrder α] [OrderBot α] [PartialOrder β] [OrderBot β]

/-- An order isomorphism preserves `IsAtomistic`. -/
theorem OrderIso.isAtomistic (e : α ≃o β) [IsAtomistic α] : IsAtomistic β where
  isLUB_atoms b := by
    obtain ⟨s, hsb, hs⟩ := isLUB_atoms (e.symm b)
    refine ⟨e '' s, e.isLUB_image.mpr hsb, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (e.isAtom_iff a).mpr (hs a ha)

/-- An order isomorphism preserves and reflects `IsAtomistic`. -/
theorem OrderIso.isAtomistic_iff (e : α ≃o β) : IsAtomistic α ↔ IsAtomistic β :=
  ⟨fun _ ↦ OrderIso.isAtomistic e, fun _ ↦ OrderIso.isAtomistic e.symm⟩

end OrderIsoTransfer

/-! ### Complemented atomic modular complete lattices are atomistic -/

section AtomicComplemented

/-- Every complete, modular, atomic, complemented lattice (in particular every complete
distributive atomic complemented lattice) is atomistic. -/
theorem isAtomistic_of_isAtomic_of_complemented {α : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsAtomic α] [ComplementedLattice α] : IsAtomistic α := by
  rw [isAtomistic_iff_forall_eq_sSup_atoms]
  intro x
  let s : α := sSup {a : α | IsAtom a ∧ a ≤ x}
  have hsx : s ≤ x := sSup_le fun _ ha ↦ ha.2
  obtain ⟨c, hc⟩ := exists_isCompl s
  have hdisj : c ⊓ x = ⊥ := by
    by_contra hne
    obtain ⟨a, ha, halex⟩ := (eq_bot_or_exists_atom_le (c ⊓ x)).resolve_left hne
    have hac : a ≤ c := halex.trans inf_le_left
    have has : a ≤ s := le_sSup ⟨ha, halex.trans inf_le_right⟩
    exact ha.ne_bot (le_bot_iff.mp ((le_inf has hac).trans hc.disjoint.le_bot))
  refine le_antisymm ?_ hsx
  exact (calc
    x = ⊤ ⊓ x := (top_inf_eq x).symm
    _ = (s ⊔ c) ⊓ x := by rw [hc.sup_eq_top]
    _ = s ⊔ (c ⊓ x) := sup_inf_assoc_of_le c hsx
    _ = s := by rw [hdisj, sup_bot_eq]).le

end AtomicComplemented

/-! ### Powerset representation theorem for frames and complete distributive lattices -/

section FramePowerset

variable {α : Type*} [Order.Frame α]

/-- **Powerset representation isomorphism**: every atomistic frame `α` is order-isomorphic to the
powerset `Set {a : α // IsAtom a}` of its atoms via `x ↦ {a | a.1 ≤ x}` with inverse
`S ↦ sSup (Subtype.val '' S)`. -/
def Frame.atomOrderIso [IsAtomistic α] : α ≃o Set {a : α // IsAtom a} where
  toFun x := {a | a.1 ≤ x}
  invFun S := sSup (Subtype.val '' S)
  left_inv x := by
    change sSup (Subtype.val '' {a : {a : α // IsAtom a} | a.1 ≤ x}) = x
    have himg : Subtype.val '' {a : {a : α // IsAtom a} | a.1 ≤ x} =
        {a : α | IsAtom a ∧ a ≤ x} := by
      ext a
      constructor
      · rintro ⟨⟨a, ha⟩, hax, rfl⟩
        exact ⟨ha, hax⟩
      · rintro ⟨ha, hax⟩
        exact ⟨⟨a, ha⟩, hax, rfl⟩
    rw [himg, sSup_atoms_le_eq]
  right_inv S := by
    ext a
    change a.1 ≤ sSup (Subtype.val '' S) ↔ a ∈ S
    rw [a.2.le_sSup]
    constructor
    · rintro ⟨_, ⟨b, hbS, rfl⟩, hab⟩
      have heq : a.1 = b.1 := (b.2.le_iff_eq a.2.ne_bot).mp hab
      exact Subtype.ext heq ▸ hbS
    · intro haS
      exact ⟨a.1, ⟨a, haS, rfl⟩, le_rfl⟩
  map_rel_iff' {x y} := by
    change ({a : {a : α // IsAtom a} | a.1 ≤ x} : Set _) ⊆ {a | a.1 ≤ y} ↔ x ≤ y
    constructor
    · intro h
      exact le_iff_atom_le_imp.mpr fun a ha hax ↦ h (a := ⟨a, ha⟩) hax
    · intro hxy a hax
      exact hax.trans hxy

lemma Frame.atomOrderIso_def [IsAtomistic α] :
    (Frame.atomOrderIso : α ≃o Set {a : α // IsAtom a}).toFun =
      fun x ↦ {a : {a : α // IsAtom a} | a.1 ≤ x} := rfl

lemma Frame.atomOrderIso_apply [IsAtomistic α] (x : α) :
    Frame.atomOrderIso x = {a : {a : α // IsAtom a} | a.1 ≤ x} := rfl

@[simp, grind =]
theorem Frame.mem_atomOrderIso_iff [IsAtomistic α] {x : α} {a : {a : α // IsAtom a}} :
    a ∈ Frame.atomOrderIso x ↔ a.1 ≤ x := Iff.rfl

@[simp, grind =]
theorem Frame.atomOrderIso_symm_apply [IsAtomistic α] (S : Set {a : α // IsAtom a}) :
    (Frame.atomOrderIso (α := α)).symm S = sSup (Subtype.val '' S) := rfl

@[grind =]
theorem Frame.atomOrderIso_bot [IsAtomistic α] :
    Frame.atomOrderIso (⊥ : α) = ∅ :=
  map_bot Frame.atomOrderIso

@[grind =]
theorem Frame.atomOrderIso_top [IsAtomistic α] :
    Frame.atomOrderIso (⊤ : α) = Set.univ := by
  ext a
  simp

@[grind =]
theorem Frame.atomOrderIso_sup [IsAtomistic α] (x y : α) :
    Frame.atomOrderIso (x ⊔ y) = Frame.atomOrderIso x ∪ Frame.atomOrderIso y :=
  map_sup Frame.atomOrderIso x y

@[grind =]
theorem Frame.atomOrderIso_inf [IsAtomistic α] (x y : α) :
    Frame.atomOrderIso (x ⊓ y) = Frame.atomOrderIso x ∩ Frame.atomOrderIso y :=
  map_inf Frame.atomOrderIso x y

/-- **Powerset representation theorem**: in any frame `α` (and in particular in any
`CompleteDistribLattice α`), the following three statements are equivalent:
1. `α` is atomistic (saturated);
2. `α` is atomic and complemented;
3. `α` is order-isomorphic to the powerset `Set {a : α // IsAtom a}` of its atoms. -/
theorem Frame.isAtomistic_tfae :
    List.TFAE
      [IsAtomistic α,
       IsAtomic α ∧ ComplementedLattice α,
       Nonempty (α ≃o Set {a : α // IsAtom a})] := by
  tfae_have 1 → 3 := fun _ ↦ ⟨Frame.atomOrderIso⟩
  tfae_have 3 → 2 := by
    rintro ⟨e⟩
    exact ⟨e.isAtomic_iff.mpr inferInstance, e.complementedLattice_iff.mpr inferInstance⟩
  tfae_have 2 → 1 := by
    rintro ⟨_, _⟩
    exact isAtomistic_of_isAtomic_of_complemented
  tfae_finish

/-- A frame `α` is atomistic if and only if it is both atomic and complemented. -/
theorem Frame.isAtomistic_iff_isAtomic_and_complementedLattice :
    IsAtomistic α ↔ IsAtomic α ∧ ComplementedLattice α :=
  (Frame.isAtomistic_tfae (α := α)).out 1 2

/-- A frame `α` is atomistic if and only if it is order-isomorphic to the powerset of its atoms. -/
theorem Frame.isAtomistic_iff_nonempty_atomOrderIso :
    IsAtomistic α ↔ Nonempty (α ≃o Set {a : α // IsAtom a}) :=
  (Frame.isAtomistic_tfae (α := α)).out 1 3

/-- Every atomistic frame `α` upgrades to a `CompleteAtomicBooleanAlgebra α` (whose underlying
`CompleteLattice` coincides with that of `α`). Not made a global instance to avoid diamonds. -/
@[instance_reducible]
noncomputable def Frame.completeAtomicBooleanAlgebraOfIsAtomistic [IsAtomistic α] :
    CompleteAtomicBooleanAlgebra α :=
  let hcompl : ComplementedLattice α :=
    ((Frame.isAtomistic_iff_isAtomic_and_complementedLattice (α := α)).mp ‹IsAtomistic α›).2
  let instBA : BooleanAlgebra α := DistribLattice.booleanAlgebraOfComplemented α
  let instCBA : CompleteBooleanAlgebra α :=
    { __ := (inferInstance : CompleteLattice α)
      __ := instBA }
  @CompleteBooleanAlgebra.toCompleteAtomicBooleanAlgebra α instCBA inferInstance

end FramePowerset

/-! ### Principal downsets `Set.Iic u`: atoms, distributivity, and atomisticity -/

section PrincipalDownset

/-- An element of a principal downset `Set.Iic u` is an atom in `Set.Iic u` if and only if its
underlying value is an atom in `α`. -/
theorem isAtom_Iic_iff {α : Type*} [Preorder α] [OrderBot α] {u : α} {a : Set.Iic u} :
    IsAtom a ↔ IsAtom (a : α) :=
  ⟨IsAtom.of_isAtom_coe_Iic, fun ha ↦ ha.Iic a.2⟩

/-- Canonical equivalence between the atoms of the principal downset `Set.Iic u` and the subtype
`{a : α // IsAtom a ∧ a ≤ u}` of atoms of `α` lying below `u`. -/
def Iic.atomEquiv {α : Type*} [Preorder α] [OrderBot α] (u : α) :
    {a : Set.Iic u // IsAtom a} ≃ {a : α // IsAtom a ∧ a ≤ u} where
  toFun a := ⟨a.1.1, isAtom_Iic_iff.mp a.2, a.1.2⟩
  invFun a := ⟨⟨a.1, a.2.2⟩, isAtom_Iic_iff.mpr a.2.1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

lemma Iic.atomEquiv_def {α : Type*} [Preorder α] [OrderBot α] (u : α) :
    (Iic.atomEquiv u).toFun = fun a ↦ ⟨a.1.1, isAtom_Iic_iff.mp a.2, a.1.2⟩ := rfl

@[simp, grind =]
theorem Iic.coe_atomEquiv_apply {α : Type*} [Preorder α] [OrderBot α] (u : α)
    (a : {a : Set.Iic u // IsAtom a}) :
    ((Iic.atomEquiv u a : {a : α // IsAtom a ∧ a ≤ u}) : α) = (a.1 : α) := rfl

@[simp, grind =]
theorem Iic.coe_atomEquiv_symm_apply {α : Type*} [Preorder α] [OrderBot α] (u : α)
    (a : {a : α // IsAtom a ∧ a ≤ u}) :
    (((Iic.atomEquiv u).symm a : {a : Set.Iic u // IsAtom a}).1 : α) = a.1 := rfl

/-- Coercion lemma for `sSup` in a principal downset `Set.Iic u`: the supremum in `Set.Iic u` of
a subset `S : Set (Set.Iic u)` coerces to `sSup ((↑) '' S : Set α)` in the ambient complete
lattice `α`. -/
theorem sSup_coe_Iic {α : Type*} [CompleteLattice α] {u : α} (S : Set (Set.Iic u)) :
    (↑(sSup S : Set.Iic u) : α) = sSup ((↑) '' S : Set α) :=
  Set.Iic.coe_sSup S

/-- Frame structure on a principal downset `Set.Iic u` of a frame `α`, extending Mathlib's
canonical `Set.Iic.instCompleteLattice` without creating `CompleteLattice` diamonds. Not a global
instance to avoid diamonds with existing `HeytingAlgebra` instances on intervals. -/
@[instance_reducible]
def Iic.frame {α : Type*} [Order.Frame α] (u : α) : Order.Frame (Set.Iic u) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a S ↦ by
        change (a : α) ⊓ sSup (Subtype.val '' S) ≤ (⨆ b ∈ S, a ⊓ b : Set.Iic u)
        rw [inf_sSup_eq, Set.Iic.coe_biSup]
        refine iSup₂_le fun x hx ↦ ?_
        rcases hx with ⟨b, hbS, rfl⟩
        exact le_iSup₂_of_le b hbS le_rfl }

/-- Complete distributive lattice structure on a principal downset `Set.Iic u` of a
`CompleteDistribLattice α`, extending Mathlib's canonical `Set.Iic.instCompleteLattice` without
creating `CompleteLattice` diamonds. Not a global instance to avoid diamonds. -/
@[instance_reducible]
def Iic.completeDistribLattice {α : Type*} [CompleteDistribLattice α] (u : α) :
    CompleteDistribLattice (Set.Iic u) :=
  CompleteDistribLattice.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a S ↦ by
        change (a : α) ⊓ sSup (Subtype.val '' S) ≤ (⨆ b ∈ S, a ⊓ b : Set.Iic u)
        rw [inf_sSup_eq, Set.Iic.coe_biSup]
        refine iSup₂_le fun x hx ↦ ?_
        rcases hx with ⟨b, hbS, rfl⟩
        exact le_iSup₂_of_le b hbS le_rfl
      iInf_sup_le_sup_sInf := fun a S ↦ by
        change ((⨅ b ∈ S, a ⊔ b : Set.Iic u) : α) ≤ (a : α) ⊔ (u ⊓ sInf (Subtype.val '' S))
        rw [Set.Iic.coe_biInf, sup_inf_left, sup_eq_right.mpr a.2, sup_sInf_eq]
        refine le_inf inf_le_left (le_iInf₂ fun x hx ↦ ?_)
        rcases hx with ⟨b, hbS, rfl⟩
        exact inf_le_of_right_le (iInf₂_le b hbS) }

/-- A principal downset `Set.Iic u` of a complete lattice `α` is atomistic if and only if every
element `p ≤ u` equals the supremum in `α` of the atoms of `α` lying below `p`. -/
theorem isAtomistic_Iic_iff {α : Type*} [CompleteLattice α] {u : α} :
    IsAtomistic (Set.Iic u) ↔ ∀ p ≤ u, p = sSup {a : α | IsAtom a ∧ a ≤ p} := by
  rw [isAtomistic_iff_forall_eq_sSup_atoms]
  constructor
  · intro h p hpu
    have hp := congrArg Subtype.val (h ⟨p, hpu⟩)
    rw [Set.Iic.coe_sSup] at hp
    have himg : Subtype.val '' {a : Set.Iic u | IsAtom a ∧ a ≤ ⟨p, hpu⟩} =
        {a : α | IsAtom a ∧ a ≤ p} := by
      ext a
      constructor
      · rintro ⟨⟨a, _⟩, ⟨ha, hap⟩, rfl⟩
        exact ⟨isAtom_Iic_iff.mp ha, hap⟩
      · rintro ⟨ha, hap⟩
        exact ⟨⟨a, hap.trans hpu⟩, ⟨isAtom_Iic_iff.mpr ha, hap⟩, rfl⟩
    rw [himg] at hp
    exact hp
  · intro h p
    apply Subtype.ext
    rw [Set.Iic.coe_sSup]
    have himg : Subtype.val '' {a : Set.Iic u | IsAtom a ∧ a ≤ p} =
        {a : α | IsAtom a ∧ a ≤ (p : α)} := by
      ext a
      constructor
      · rintro ⟨⟨a, _⟩, ⟨ha, hap⟩, rfl⟩
        exact ⟨isAtom_Iic_iff.mp ha, hap⟩
      · rintro ⟨ha, hap⟩
        exact ⟨⟨a, hap.trans p.2⟩, ⟨isAtom_Iic_iff.mpr ha, hap⟩, rfl⟩
    rw [himg]
    exact h p.1 p.2

/-- Every principal downset `Set.Iic u` of an atomistic complete lattice is atomistic. -/
theorem isAtomistic_Iic_of_isAtomistic {α : Type*} [CompleteLattice α] [IsAtomistic α] (u : α) :
    IsAtomistic (Set.Iic u) :=
  isAtomistic_Iic_iff.mpr fun p _ ↦ (sSup_atoms_le_eq p).symm

/-- Powerset order isomorphism for an atomistic principal downset `Set.Iic u` inside a frame `α`:
`Set.Iic u ≃o Set {a : α // IsAtom a ∧ a ≤ u}` sending `p ↦ {a | a.1 ≤ p.1}` with inverse
`S ↦ ⟨sSup (Subtype.val '' S), ...⟩`. -/
def Iic.atomOrderIso {α : Type*} [Order.Frame α] {u : α} [IsAtomistic (Set.Iic u)] :
    Set.Iic u ≃o Set {a : α // IsAtom a ∧ a ≤ u} where
  toFun p := {a | a.1 ≤ (p : α)}
  invFun S := ⟨sSup (Subtype.val '' S), sSup_le fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2.2⟩
  left_inv p := by
    apply Subtype.ext
    change sSup (Subtype.val '' {a : {a : α // IsAtom a ∧ a ≤ u} | a.1 ≤ (p : α)}) = (p : α)
    have himg : Subtype.val '' {a : {a : α // IsAtom a ∧ a ≤ u} | a.1 ≤ (p : α)} =
        {a : α | IsAtom a ∧ a ≤ (p : α)} := by
      ext a
      constructor
      · rintro ⟨⟨a, ha, _⟩, hap, rfl⟩
        exact ⟨ha, hap⟩
      · rintro ⟨ha, hap⟩
        exact ⟨⟨a, ha, hap.trans p.2⟩, hap, rfl⟩
    rw [himg, ← isAtomistic_Iic_iff.mp ‹IsAtomistic (Set.Iic u)› p.1 p.2]
  right_inv S := by
    ext a
    change a.1 ≤ sSup (Subtype.val '' S) ↔ a ∈ S
    rw [a.2.1.le_sSup]
    constructor
    · rintro ⟨_, ⟨b, hbS, rfl⟩, hab⟩
      have heq : a.1 = b.1 := (b.2.1.le_iff_eq a.2.1.ne_bot).mp hab
      exact Subtype.ext heq ▸ hbS
    · intro haS
      exact ⟨a.1, ⟨a, haS, rfl⟩, le_rfl⟩
  map_rel_iff' {p q} := by
    change ({a : {a : α // IsAtom a ∧ a ≤ u} | a.1 ≤ (p : α)} : Set _) ⊆
      {a | a.1 ≤ (q : α)} ↔ p ≤ q
    constructor
    · intro h
      rw [← Subtype.coe_le_coe, isAtomistic_Iic_iff.mp ‹IsAtomistic (Set.Iic u)› p.1 p.2]
      exact sSup_le fun a ⟨ha, hap⟩ ↦ h (a := ⟨a, ha, hap.trans p.2⟩) hap
    · intro hpq a hap
      exact hap.trans hpq

lemma Iic.atomOrderIso_def {α : Type*} [Order.Frame α] {u : α} [IsAtomistic (Set.Iic u)] :
    (Iic.atomOrderIso (α := α) (u := u)).toFun =
      fun (p : Set.Iic u) ↦ {a : {a : α // IsAtom a ∧ a ≤ u} | a.1 ≤ (p : α)} := rfl

@[simp, grind =]
theorem Iic.mem_atomOrderIso_iff {α : Type*} [Order.Frame α] {u : α} [IsAtomistic (Set.Iic u)]
    {p : Set.Iic u} {a : {a : α // IsAtom a ∧ a ≤ u}} :
    a ∈ Iic.atomOrderIso p ↔ a.1 ≤ (p : α) := Iff.rfl

@[simp, grind =]
theorem Iic.coe_atomOrderIso_symm_apply {α : Type*} [Order.Frame α] {u : α}
    [IsAtomistic (Set.Iic u)] (S : Set {a : α // IsAtom a ∧ a ≤ u}) :
    ((Iic.atomOrderIso (α := α) (u := u)).symm S : α) = sSup (Subtype.val '' S) := rfl

end PrincipalDownset

/-! ### Hypothesis-sharpness counterexample and concrete powerset witness -/

section ConcreteWitnesses

/-- The three-element chain `Fin 3` is a `CompleteDistribLattice` and `IsAtomic`, yet is not
complemented: its middle element `(1 : Fin 3)` admits no complement. -/
theorem not_complementedLattice_fin_three : ¬ ComplementedLattice (Fin 3) := by
  intro h
  obtain ⟨c, hc⟩ := exists_isCompl (1 : Fin 3)
  have hinf : (1 : Fin 3) ⊓ c = ⊥ := hc.disjoint.eq_bot
  have hsup : (1 : Fin 3) ⊔ c = ⊤ := hc.codisjoint.eq_top
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
  · exact absurd hsup (by decide)
  · rcases Fin.eq_zero_or_eq_succ c' with rfl | ⟨c'', rfl⟩
    · exact absurd hinf (by decide)
    · rcases Fin.eq_zero_or_eq_succ c'' with rfl | ⟨c''', _⟩
      · exact absurd hinf (by decide)
      · exact Fin.elim0 c'''

/-- Hypothesis sharpness for `Order.isAtomistic_of_isAtomic_of_complemented` and
`Order.Frame.isAtomistic_tfae`: `Fin 3` is a complete, completely distributive, atomic lattice
that fails to be atomistic because it is not complemented. -/
theorem not_isAtomistic_fin_three : ¬ IsAtomistic (Fin 3) := by
  intro h
  exact not_complementedLattice_fin_three
    ((Frame.isAtomistic_iff_isAtomic_and_complementedLattice (α := Fin 3)).mp h).2

/-- Concrete positive witness: the powerset `Set (Fin 3)` simultaneously satisfies all three
equivalent conditions of `Order.Frame.isAtomistic_tfae`. -/
theorem set_fin_three_satisfies_isAtomistic_tfae :
    IsAtomistic (Set (Fin 3)) ∧
    (IsAtomic (Set (Fin 3)) ∧ ComplementedLattice (Set (Fin 3))) ∧
    Nonempty (Set (Fin 3) ≃o Set {a : Set (Fin 3) // IsAtom a}) :=
  ⟨inferInstance, ⟨inferInstance, inferInstance⟩, ⟨Frame.atomOrderIso⟩⟩

end ConcreteWitnesses

end Order
