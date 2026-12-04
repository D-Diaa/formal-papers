/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.Pentagon
public import PaperLib.Order.Betweenness.MedianAlgebra.Basic

import Mathlib.Tactic.FinCases
import PaperLib.Order.Lattice.BirkhoffSublattice

/-!
# Birkhoff's $M_3$--$N_5$ Theorem, Ternary Medians, and Unique Complements

This module develops the classical characterization of distributive lattices via forbidden
sublattices ($N_5$ and $M_3$), lattice cancellation, the Birkhoff--Kiss ternary median operation,
Sholander's equational laws, metric-style ternary betweenness, and uniqueness of complements in
bounded distributive lattices. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.PriestleySikorski.IsDistributiveLattice`,
  `Order.PriestleySikorski.distribLatticeOfIsDistributive`: `Prop`-level distributivity predicate
  and definitional upgrade to `DistribLattice`.
- `Order.PriestleySikorski.HasLatticeCancellation`: lattice cancellation law
  (`a ⊓ x = a ⊓ y → a ⊔ x = a ⊔ y → x = y`).
- `Order.PriestleySikorski.IsPentagonConfig`, `Order.PriestleySikorski.IsDiamondTuple`:
  five-tuple characterizations of embedded pentagon ($N_5$) and diamond ($M_3$) configurations.
- `Order.PriestleySikorski.latticeMedian`, `Order.PriestleySikorski.latticeDualMedian`:
  Birkhoff--Kiss ternary lattice median and its dual.
- `Order.PriestleySikorski.MedianBetween`: ternary median betweenness (`latticeMedian a x b = x`).
- `Order.PriestleySikorski.booleanAlgebraOfDistribComplemented`: `BooleanAlgebra` upgrade on a
  complemented bounded lattice satisfying `IsDistributiveLattice`.

## Main results

- `Order.PriestleySikorski.isDistributiveLattice_iff_hasLatticeCancellation`: equivalence of
  distributivity and lattice cancellation.
- `Order.PriestleySikorski.distributive_iff_noPentagonNoDiamond`,
  `Order.PriestleySikorski.distributive_iff_noPentagonTupleNoDiamondTuple`,
  `Order.PriestleySikorski.distributive_tfae`: Birkhoff's $M_3$--$N_5$ theorem in sublattice,
  homomorphism, and tuple forms, combined into a six-way `List.TFAE` equivalence.
- `Order.PriestleySikorski.latticeMedian_le_latticeDualMedian`,
  `Order.PriestleySikorski.distributive_iff_medianSelfDual`: general-lattice median comparison
  and the Birkhoff--Kiss self-duality characterization of distributivity.
- `Order.PriestleySikorski.latticeMedian_distrib`,
  `Order.PriestleySikorski.latticeMedian_distrib_right`,
  `Order.PriestleySikorski.latticeMedian_distrib_three`,
  `Order.PriestleySikorski.latticeMedian_absorb_left`,
  `Order.PriestleySikorski.latticeMedian_absorb_right`: Sholander equational laws.
- `Order.PriestleySikorski.medianBetween_iff_mem_Icc`,
  `Order.PriestleySikorski.medianBetween_antisymm`,
  `Order.PriestleySikorski.medianBetween_convex`,
  `Order.PriestleySikorski.medianBetween_triple_iff`: interval characterization, metric axioms,
  and unique-median property of ternary betweenness.
- `Order.PriestleySikorski.compl_unique_of_distribLattice`,
  `Order.PriestleySikorski.compl_unique_of_isDistributiveLattice`: uniqueness of complements in
  bounded distributive lattices.
- `Order.PriestleySikorski.boolProd_distrib_median_compl_witness`,
  `Order.PriestleySikorski.pentagonN5_sharpness_witness`,
  `Order.PriestleySikorski.modularM_fin_three_sharpness_witness`: positive witness on
  `Bool × Bool` and sharpness witnesses on `PentagonN5` and `ModularM (Fin 3)`.

## References

- Garrett Birkhoff, *Lattice Theory*, Colloquium Publications 25, American Mathematical Society,
  1940.
- Garrett Birkhoff and S. A. Kiss, *A ternary operation in distributive lattices*,
  Bull. Amer. Math. Soc. **53** (1947), 749–752, `doi:10.1090/s0002-9904-1947-08864-9`.
- Marlow Sholander, *Trees, lattices, order, and betweenness*,
  Proc. Amer. Math. Soc. **3** (1952), 369–381, `doi:10.1090/s0002-9939-1952-0048405-5`.
- Marlow Sholander, *Medians, lattices, and trees*,
  Proc. Amer. Math. Soc. **5** (1954), 808–812, `doi:10.1090/s0002-9939-1954-0064750-3`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ISBN `0-521-78451-4`, `doi:10.1017/cbo9780511809088`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  ISBN `978-3-0348-0018-1`, `doi:10.1007/978-3-0348-0018-1`, MR2768581.
-/

public section

namespace Order.PriestleySikorski

open PaperLib

/-! ### 1. Distributivity, Cancellation, and Birkhoff's $M_3$--$N_5$ Theorem -/

section DistributivityAndCancellation

/-- A lattice `L` is distributive (in `Prop`-predicate form) if it satisfies the distributive
inequality `(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)` for all `x y z : L`. -/
@[expose]
def IsDistributiveLattice (L : Type*) [Lattice L] : Prop :=
  ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)

/-- Definitional equality for `IsDistributiveLattice`. -/
theorem isDistributiveLattice_def (L : Type*) [Lattice L] :
    IsDistributiveLattice L = ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := rfl

/-- Characterization of `IsDistributiveLattice`. -/
@[simp, grind =]
theorem isDistributiveLattice_iff (L : Type*) [Lattice L] :
    IsDistributiveLattice L ↔ ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := Iff.rfl

/-- Every `DistribLattice` satisfies `IsDistributiveLattice`. -/
theorem isDistributiveLattice_of_distribLattice (L : Type*) [DistribLattice L] :
    IsDistributiveLattice L :=
  fun _ _ _ ↦ le_sup_inf

/-- Upgrades a `[Lattice L]` satisfying `IsDistributiveLattice L` to a `DistribLattice L`
preserving the underlying `Lattice` structure definitionally. -/
@[instance_reducible, expose]
def distribLatticeOfIsDistributive (L : Type*) [Lattice L] (h : IsDistributiveLattice L) :
    DistribLattice L where
  le_sup_inf := h

/-- Every lattice satisfying `IsDistributiveLattice` is modular. -/
theorem IsDistributiveLattice.isModularLattice {L : Type*} [Lattice L]
    (h : IsDistributiveLattice L) : IsModularLattice L :=
  ⟨fun {x} y {z} hxz ↦ by
    have hD := h x y z
    rwa [sup_eq_right.mpr hxz] at hD⟩

/-- A lattice `L` satisfies the cancellation law if `a ⊓ x = a ⊓ y` and `a ⊔ x = a ⊔ y` imply
`x = y` for all `a x y : L`. -/
@[expose]
def HasLatticeCancellation (L : Type*) [Lattice L] : Prop :=
  ∀ a x y : L, a ⊓ x = a ⊓ y → a ⊔ x = a ⊔ y → x = y

/-- Definitional equality for `HasLatticeCancellation`. -/
theorem hasLatticeCancellation_def (L : Type*) [Lattice L] :
    HasLatticeCancellation L =
      ∀ a x y : L, a ⊓ x = a ⊓ y → a ⊔ x = a ⊔ y → x = y := rfl

/-- Characterization of `HasLatticeCancellation`. -/
@[simp, grind =]
theorem hasLatticeCancellation_iff (L : Type*) [Lattice L] :
    HasLatticeCancellation L ↔
      ∀ a x y : L, a ⊓ x = a ⊓ y → a ⊔ x = a ⊔ y → x = y := Iff.rfl

/-- A lattice is distributive if and only if it satisfies the lattice cancellation law
(`a ⊓ x = a ⊓ y → a ⊔ x = a ⊔ y → x = y`). -/
theorem isDistributiveLattice_iff_hasLatticeCancellation (L : Type*) [Lattice L] :
    IsDistributiveLattice L ↔ HasLatticeCancellation L := by
  constructor
  · intro hD a x y hinf hsup
    let _ : DistribLattice L := distribLatticeOfIsDistributive L hD
    calc x = x ⊓ (a ⊔ x) := by rw [sup_comm a x, inf_sup_self]
      _ = x ⊓ (a ⊔ y) := by rw [hsup]
      _ = (x ⊓ a) ⊔ (x ⊓ y) := inf_sup_left x a y
      _ = (a ⊓ x) ⊔ (x ⊓ y) := by rw [inf_comm x a]
      _ = (a ⊓ y) ⊔ (x ⊓ y) := by rw [hinf]
      _ = (y ⊓ a) ⊔ (y ⊓ x) := by rw [inf_comm a y, inf_comm x y]
      _ = y ⊓ (a ⊔ x) := (inf_sup_left y a x).symm
      _ = y ⊓ (a ⊔ y) := by rw [hsup]
      _ = y := by rw [sup_comm a y, inf_sup_self]
  · intro hC
    rw [isDistributiveLattice_iff, Order.birkhoff_distrib_iff_isEmpty_latticeHom]
    refine ⟨⟨fun ⟨f, hf⟩ ↦ ?_⟩, ⟨fun ⟨f, hf⟩ ↦ ?_⟩⟩
    · have hinf : f PentagonN5.c ⊓ f PentagonN5.a = f PentagonN5.c ⊓ f PentagonN5.b := by
        rw [← map_inf, ← map_inf]
        exact congrArg f rfl
      have hsup : f PentagonN5.c ⊔ f PentagonN5.a = f PentagonN5.c ⊔ f PentagonN5.b := by
        rw [← map_sup, ← map_sup]
        exact congrArg f rfl
      exact PentagonN5.noConfusion (hf (hC (f PentagonN5.c) (f PentagonN5.a) (f PentagonN5.b)
        hinf hsup))
    · have hinf : f (ModularM.atom 2) ⊓ f (ModularM.atom 0) =
          f (ModularM.atom 2) ⊓ f (ModularM.atom 1) := by
        rw [← map_inf, ← map_inf, ModularM.atom_inf_atom_of_ne (by decide),
          ModularM.atom_inf_atom_of_ne (by decide)]
      have hsup : f (ModularM.atom 2) ⊔ f (ModularM.atom 0) =
          f (ModularM.atom 2) ⊔ f (ModularM.atom 1) := by
        rw [← map_sup, ← map_sup, ModularM.atom_sup_atom_of_ne (by decide),
          ModularM.atom_sup_atom_of_ne (by decide)]
      have heq := hf (hC (f (ModularM.atom 2)) (f (ModularM.atom 0)) (f (ModularM.atom 1))
        hinf hsup)
      exact absurd (ModularM.atom.inj heq) (by decide)

end DistributivityAndCancellation

section ForbiddenConfigurations

/-- A five-tuple `(o, a, b, c, i)` forms a pentagon ($N_5$) configuration in a lattice `L` if
`o < a < b < i`, `o < c < i`, `a ⊔ c = i`, and `b ⊓ c = o`. -/
@[expose]
def IsPentagonConfig {L : Type*} [Lattice L] (o a b c i : L) : Prop :=
  o < a ∧ a < b ∧ b < i ∧ o < c ∧ c < i ∧ a ⊔ c = i ∧ b ⊓ c = o

/-- Definitional equality for `IsPentagonConfig`. -/
theorem isPentagonConfig_def {L : Type*} [Lattice L] (o a b c i : L) :
    IsPentagonConfig o a b c i =
      (o < a ∧ a < b ∧ b < i ∧ o < c ∧ c < i ∧ a ⊔ c = i ∧ b ⊓ c = o) := rfl

/-- Characterization of `IsPentagonConfig`. -/
@[simp, grind =]
theorem isPentagonConfig_iff {L : Type*} [Lattice L] (o a b c i : L) :
    IsPentagonConfig o a b c i ↔
      o < a ∧ a < b ∧ b < i ∧ o < c ∧ c < i ∧ a ⊔ c = i ∧ b ⊓ c = o := Iff.rfl

/-- In a pentagon configuration `(o, a, b, c, i)`, `a ⊓ c = o`. -/
theorem IsPentagonConfig.inf_eq {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) : a ⊓ c = o := by
  rcases h with ⟨hoa, hab, _, hoc, _, _, hbc_inf⟩
  exact le_antisymm (hbc_inf ▸ inf_le_inf_right c hab.le) (le_inf hoa.le hoc.le)

/-- In a pentagon configuration `(o, a, b, c, i)`, `b ⊔ c = i`. -/
theorem IsPentagonConfig.sup_eq {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) : b ⊔ c = i := by
  rcases h with ⟨_, hab, hbi, _, hci, hac_sup, _⟩
  exact le_antisymm (sup_le hbi.le hci.le) (hac_sup ▸ sup_le_sup_right hab.le c)

/-- Any lattice containing a pentagon configuration is non-modular. -/
theorem IsPentagonConfig.not_modular {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) : ¬ IsModularLattice L := by
  rcases h with ⟨hoa, hab, hbi, _, _, hac_sup, hbc_inf⟩
  intro hmod
  have hlaw : (a ⊔ c) ⊓ b = a ⊔ (c ⊓ b) := sup_inf_assoc_of_le c hab.le
  rw [hac_sup, inf_eq_right.mpr hbi.le, inf_comm c b, hbc_inf, sup_eq_left.mpr hoa.le] at hlaw
  exact hab.ne hlaw.symm

/-- Any lattice containing a pentagon configuration is non-distributive. -/
theorem IsPentagonConfig.not_distributive {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) : ¬ IsDistributiveLattice L :=
  fun hD ↦ h.not_modular hD.isModularLattice

private def pentagonFun {L : Type*} (o a b c i : L) : PentagonN5 → L
  | .bot => o
  | .a => a
  | .b => b
  | .c => c
  | .top => i

private lemma pentagonFun_strictMono {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) : StrictMono (pentagonFun o a b c i) := by
  rcases h with ⟨hoa, hab, hbi, hoc, hci, _, _⟩
  intro u v huv
  cases u <;> cases v <;> simp only [pentagonFun] <;>
    first
    | exact hoa | exact hab | exact hbi | exact hoc | exact hci
    | exact hoa.trans hab | exact hab.trans hbi | exact hoa.trans (hab.trans hbi)
    | exact absurd huv (by decide)

private lemma pentagonFun_injective {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) : Function.Injective (pentagonFun o a b c i) := by
  have hsm := pentagonFun_strictMono h
  have hac_inf : a ⊓ c = o := h.inf_eq
  have hbc_sup : b ⊔ c = i := h.sup_eq
  rcases h with ⟨hoa, _, hbi, _, _, _, _⟩
  have hac_ne : a ≠ c := fun h' ↦ hoa.ne (hac_inf.symm.trans (by rw [← h', inf_idem]))
  have hbc_ne : b ≠ c := fun h' ↦ hbi.ne (by rw [← h', sup_idem] at hbc_sup; exact hbc_sup)
  intro u v huv
  by_contra hne
  by_cases hle : u ≤ v
  · exact (hsm (lt_of_le_of_ne hle hne)).ne huv
  · by_cases hge : v ≤ u
    · exact (hsm (lt_of_le_of_ne hge (Ne.symm hne))).ne huv.symm
    · cases u <;> cases v <;> simp only [pentagonFun] at huv <;>
        first
        | exact absurd (by decide : _ ≤ _) hle
        | exact absurd (by decide : _ ≤ _) hge
        | exact hac_ne huv | exact hac_ne huv.symm
        | exact hbc_ne huv | exact hbc_ne huv.symm

private def pentagonHom {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) : LatticeHom PentagonN5 L where
  toFun := pentagonFun o a b c i
  map_sup' u v := by
    have hmono := (pentagonFun_strictMono h).monotone
    have hbc_sup : b ⊔ c = i := h.sup_eq
    rcases h with ⟨_, _, _, _, _, hac_sup, _⟩
    by_cases huv : u ≤ v
    · rw [sup_eq_right.mpr huv, sup_eq_right.mpr (hmono huv)]
    · by_cases hvu : v ≤ u
      · rw [sup_eq_left.mpr hvu, sup_eq_left.mpr (hmono hvu)]
      · cases u <;> cases v <;> simp only [pentagonFun] <;>
          first
          | exact absurd (by decide : _ ≤ _) huv
          | exact absurd (by decide : _ ≤ _) hvu
          | exact hac_sup.symm | exact sup_comm c a ▸ hac_sup.symm
          | exact hbc_sup.symm | exact sup_comm c b ▸ hbc_sup.symm
  map_inf' u v := by
    have hmono := (pentagonFun_strictMono h).monotone
    have hac_inf : a ⊓ c = o := h.inf_eq
    rcases h with ⟨_, _, _, _, _, _, hbc_inf⟩
    by_cases huv : u ≤ v
    · rw [inf_eq_left.mpr huv, inf_eq_left.mpr (hmono huv)]
    · by_cases hvu : v ≤ u
      · rw [inf_eq_right.mpr hvu, inf_eq_right.mpr (hmono hvu)]
      · cases u <;> cases v <;> simp only [pentagonFun] <;>
          first
          | exact absurd (by decide : _ ≤ _) huv
          | exact absurd (by decide : _ ≤ _) hvu
          | exact hac_inf.symm | exact inf_comm c a ▸ hac_inf.symm
          | exact hbc_inf.symm | exact inf_comm c b ▸ hbc_inf.symm

private def rangeSublatticeOfHom {A L : Type*} [Lattice A] [Lattice L] (f : LatticeHom A L) :
    Sublattice L where
  carrier := Set.range f
  supClosed' := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊔ y, map_sup f x y⟩
  infClosed' := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊓ y, map_inf f x y⟩

private noncomputable def rangeSublatticeIso {A L : Type*} [Lattice A] [Lattice L]
    (f : LatticeHom A L) (hf : Function.Injective f) :
    rangeSublatticeOfHom f ≃o A :=
  OrderIso.symm
    { toEquiv := Equiv.ofInjective f hf
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
          rw [← inf_eq_left]
          exact hf (by rw [map_inf, inf_eq_left.mpr (show f a ≤ f b from h)]),
         fun h ↦ OrderHomClass.mono f h⟩ }

/-- Any pentagon configuration `(o, a, b, c, i)` induces an injective lattice homomorphism
from `PentagonN5` into `L`. -/
theorem IsPentagonConfig.exists_injective_latticeHom {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) :
    ∃ f : LatticeHom PentagonN5 L, Function.Injective f :=
  ⟨pentagonHom h, pentagonFun_injective h⟩

/-- Any pentagon configuration `(o, a, b, c, i)` spans a sublattice of `L` order-isomorphic to
`PentagonN5`. -/
theorem IsPentagonConfig.exists_sublattice_orderIso {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsPentagonConfig o a b c i) :
    ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5) :=
  ⟨rangeSublatticeOfHom (pentagonHom h),
    ⟨rangeSublatticeIso (pentagonHom h) (pentagonFun_injective h)⟩⟩

/-- Any injective lattice homomorphism `PentagonN5 → L` produces a pentagon configuration in `L`.
-/
theorem isPentagonConfig_of_injective_latticeHom {L : Type*} [Lattice L]
    (f : LatticeHom PentagonN5 L) (hf : Function.Injective f) :
    IsPentagonConfig (f .bot) (f .a) (f .b) (f .c) (f .top) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (OrderHomClass.mono f (show (PentagonN5.bot : PentagonN5) ≤ .a from rfl)).lt_of_ne
      (hf.ne (by decide))
  · exact (OrderHomClass.mono f (show (PentagonN5.a : PentagonN5) ≤ .b from rfl)).lt_of_ne
      (hf.ne (by decide))
  · exact (OrderHomClass.mono f (show (PentagonN5.b : PentagonN5) ≤ .top from rfl)).lt_of_ne
      (hf.ne (by decide))
  · exact (OrderHomClass.mono f (show (PentagonN5.bot : PentagonN5) ≤ .c from rfl)).lt_of_ne
      (hf.ne (by decide))
  · exact (OrderHomClass.mono f (show (PentagonN5.c : PentagonN5) ≤ .top from rfl)).lt_of_ne
      (hf.ne (by decide))
  · rw [← map_sup]; exact congrArg f rfl
  · rw [← map_inf]; exact congrArg f rfl

/-- Any sublattice of `L` order-isomorphic to `PentagonN5` yields a pentagon configuration in `L`.
-/
theorem isPentagonConfig_of_sublattice_orderIso {L : Type*} [Lattice L]
    (S : Sublattice L) (e : S ≃o PentagonN5) :
    ∃ o a b c i : L, IsPentagonConfig o a b c i := by
  let f : LatticeHom PentagonN5 L := S.subtype.comp (e.symm : LatticeHom PentagonN5 S)
  have hf : Function.Injective f := Subtype.coe_injective.comp e.symm.injective
  exact ⟨_, _, _, _, _, isPentagonConfig_of_injective_latticeHom f hf⟩

/-- A five-tuple `(o, a, b, c, i)` forms a diamond ($M_3$) configuration in a lattice `L` if
`o < a, b, c < i` and the three elements `a, b, c` have pairwise meet `o` and pairwise join `i`.
-/
@[expose]
def IsDiamondTuple {L : Type*} [Lattice L] (o a b c i : L) : Prop :=
  o < a ∧ a < i ∧ o < b ∧ b < i ∧ o < c ∧ c < i ∧
    a ⊓ b = o ∧ b ⊓ c = o ∧ c ⊓ a = o ∧
    a ⊔ b = i ∧ b ⊔ c = i ∧ c ⊔ a = i

/-- Definitional equality for `IsDiamondTuple`. -/
theorem isDiamondTuple_def {L : Type*} [Lattice L] (o a b c i : L) :
    IsDiamondTuple o a b c i =
      (o < a ∧ a < i ∧ o < b ∧ b < i ∧ o < c ∧ c < i ∧
        a ⊓ b = o ∧ b ⊓ c = o ∧ c ⊓ a = o ∧
        a ⊔ b = i ∧ b ⊔ c = i ∧ c ⊔ a = i) := rfl

/-- Characterization of `IsDiamondTuple`. -/
@[simp, grind =]
theorem isDiamondTuple_iff {L : Type*} [Lattice L] (o a b c i : L) :
    IsDiamondTuple o a b c i ↔
      o < a ∧ a < i ∧ o < b ∧ b < i ∧ o < c ∧ c < i ∧
        a ⊓ b = o ∧ b ⊓ c = o ∧ c ⊓ a = o ∧
        a ⊔ b = i ∧ b ⊔ c = i ∧ c ⊔ a = i := Iff.rfl

/-- Any lattice containing a diamond tuple is non-distributive. -/
theorem IsDiamondTuple.not_distributive {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsDiamondTuple o a b c i) : ¬ IsDistributiveLattice L := by
  rcases h with ⟨hoa, hai, _, _, _, _, _, hbc_inf, _, hab_sup, _, hca_sup⟩
  intro hD
  have hle := hD a b c
  rw [hab_sup, sup_comm a c, hca_sup, inf_idem, hbc_inf, sup_eq_left.mpr hoa.le] at hle
  exact hai.not_ge hle

private def diamondFun {L : Type*} (o a b c i : L) : ModularM (Fin 3) → L
  | .bot => o
  | .atom 0 => a
  | .atom 1 => b
  | .atom 2 => c
  | .top => i

private lemma diamondFun_strictMono {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsDiamondTuple o a b c i) : StrictMono (diamondFun o a b c i) := by
  rcases h with ⟨hoa, hai, hob, hbi, hoc, hci, _, _, _, _, _, _⟩
  intro u v huv
  rcases ModularM.le_def.mp huv.le with rfl | rfl | rfl
  · rcases v with _ | k | _
    · exact absurd rfl huv.ne
    · fin_cases k <;> assumption
    · exact hoa.trans hai
  · rcases u with _ | j | _
    · exact hoa.trans hai
    · fin_cases j <;> assumption
    · exact absurd rfl huv.ne
  · exact absurd rfl huv.ne

private lemma diamondFun_injective {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsDiamondTuple o a b c i) : Function.Injective (diamondFun o a b c i) := by
  have hsm := diamondFun_strictMono h
  rcases h with ⟨hoa, _, hob, _, hoc, _, hab_inf, hbc_inf, hca_inf, _, _, _⟩
  have hab_ne : a ≠ b := fun h' ↦ hoa.ne (hab_inf.symm.trans (by rw [← h', inf_idem]))
  have hbc_ne : b ≠ c := fun h' ↦ hob.ne (hbc_inf.symm.trans (by rw [← h', inf_idem]))
  have hca_ne : c ≠ a := fun h' ↦ hoc.ne (hca_inf.symm.trans (by rw [← h', inf_idem]))
  intro u v huv
  by_contra hne
  by_cases hle : u ≤ v
  · exact (hsm (lt_of_le_of_ne hle hne)).ne huv
  · by_cases hge : v ≤ u
    · exact (hsm (lt_of_le_of_ne hge (Ne.symm hne))).ne huv.symm
    · rcases u with _ | j | _
      · exact hle bot_le
      · rcases v with _ | k | _
        · exact hge bot_le
        · fin_cases j <;> fin_cases k <;> simp only [diamondFun] at huv
          · exact hne rfl
          · exact hab_ne huv
          · exact hca_ne huv.symm
          · exact hab_ne huv.symm
          · exact hne rfl
          · exact hbc_ne huv
          · exact hca_ne huv
          · exact hbc_ne huv.symm
          · exact hne rfl
        · exact hle le_top
      · exact hge le_top

private def diamondHom {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsDiamondTuple o a b c i) : LatticeHom (ModularM (Fin 3)) L where
  toFun := diamondFun o a b c i
  map_sup' u v := by
    have hmono := (diamondFun_strictMono h).monotone
    rcases h with ⟨_, _, _, _, _, _, _, _, _, hab_sup, hbc_sup, hca_sup⟩
    by_cases huv : u ≤ v
    · rw [sup_eq_right.mpr huv, sup_eq_right.mpr (hmono huv)]
    · by_cases hvu : v ≤ u
      · rw [sup_eq_left.mpr hvu, sup_eq_left.mpr (hmono hvu)]
      · rcases u with _ | j | _
        · exact absurd bot_le huv
        · rcases v with _ | k | _
          · exact absurd bot_le hvu
          · fin_cases j <;> fin_cases k <;>
              first
              | exact absurd le_rfl huv
              | (rw [ModularM.atom_sup_atom_of_ne (by decide)]; simp only [diamondFun];
                 first
                 | exact hab_sup.symm | exact sup_comm b a ▸ hab_sup.symm
                 | exact hbc_sup.symm | exact sup_comm c b ▸ hbc_sup.symm
                 | exact hca_sup.symm | exact sup_comm a c ▸ hca_sup.symm)
          · exact absurd le_top huv
        · exact absurd le_top hvu
  map_inf' u v := by
    have hmono := (diamondFun_strictMono h).monotone
    rcases h with ⟨_, _, _, _, _, _, hab_inf, hbc_inf, hca_inf, _, _, _⟩
    by_cases huv : u ≤ v
    · rw [inf_eq_left.mpr huv, inf_eq_left.mpr (hmono huv)]
    · by_cases hvu : v ≤ u
      · rw [inf_eq_right.mpr hvu, inf_eq_right.mpr (hmono hvu)]
      · rcases u with _ | j | _
        · exact absurd bot_le huv
        · rcases v with _ | k | _
          · exact absurd bot_le hvu
          · fin_cases j <;> fin_cases k <;>
              first
              | exact absurd le_rfl huv
              | (rw [ModularM.atom_inf_atom_of_ne (by decide)]; simp only [diamondFun];
                 first
                 | exact hab_inf.symm | exact inf_comm b a ▸ hab_inf.symm
                 | exact hbc_inf.symm | exact inf_comm c b ▸ hbc_inf.symm
                 | exact hca_inf.symm | exact inf_comm a c ▸ hca_inf.symm)
          · exact absurd le_top huv
        · exact absurd le_top hvu

/-- Any diamond tuple `(o, a, b, c, i)` induces an injective lattice homomorphism from
`ModularM (Fin 3)` into `L`. -/
theorem IsDiamondTuple.exists_injective_latticeHom {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsDiamondTuple o a b c i) :
    ∃ f : LatticeHom (ModularM (Fin 3)) L, Function.Injective f :=
  ⟨diamondHom h, diamondFun_injective h⟩

/-- Any diamond tuple `(o, a, b, c, i)` spans a sublattice of `L` order-isomorphic to
`ModularM (Fin 3)`. -/
theorem IsDiamondTuple.exists_sublattice_orderIso {L : Type*} [Lattice L] {o a b c i : L}
    (h : IsDiamondTuple o a b c i) :
    ∃ S : Sublattice L, Nonempty (S ≃o ModularM (Fin 3)) :=
  ⟨rangeSublatticeOfHom (diamondHom h),
    ⟨rangeSublatticeIso (diamondHom h) (diamondFun_injective h)⟩⟩

/-- Any injective lattice homomorphism `ModularM (Fin 3) → L` produces a diamond tuple in `L`. -/
theorem isDiamondTuple_of_injective_latticeHom {L : Type*} [Lattice L]
    (f : LatticeHom (ModularM (Fin 3)) L) (hf : Function.Injective f) :
    IsDiamondTuple (f .bot) (f (.atom 0)) (f (.atom 1)) (f (.atom 2)) (f .top) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (OrderHomClass.mono f bot_le).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f le_top).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f bot_le).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f le_top).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f bot_le).lt_of_ne (hf.ne (by decide))
  · exact (OrderHomClass.mono f le_top).lt_of_ne (hf.ne (by decide))
  · rw [← map_inf, ModularM.atom_inf_atom_of_ne (by decide)]
  · rw [← map_inf, ModularM.atom_inf_atom_of_ne (by decide)]
  · rw [← map_inf, ModularM.atom_inf_atom_of_ne (by decide)]
  · rw [← map_sup, ModularM.atom_sup_atom_of_ne (by decide)]
  · rw [← map_sup, ModularM.atom_sup_atom_of_ne (by decide)]
  · rw [← map_sup, ModularM.atom_sup_atom_of_ne (by decide)]

/-- Any sublattice of `L` order-isomorphic to `ModularM (Fin 3)` yields a diamond tuple in `L`.
-/
theorem isDiamondTuple_of_sublattice_orderIso {L : Type*} [Lattice L]
    (S : Sublattice L) (e : S ≃o ModularM (Fin 3)) :
    ∃ o a b c i : L, IsDiamondTuple o a b c i := by
  let f : LatticeHom (ModularM (Fin 3)) L :=
    S.subtype.comp (e.symm : LatticeHom (ModularM (Fin 3)) S)
  have hf : Function.Injective f := Subtype.coe_injective.comp e.symm.injective
  exact ⟨_, _, _, _, _, isDiamondTuple_of_injective_latticeHom f hf⟩

/-- **Birkhoff's $M_3$--$N_5$ theorem** (sublattice form): a lattice `L` is distributive if and
only if it contains no sublattice order-isomorphic to `PentagonN5` and no sublattice
order-isomorphic to `ModularM (Fin 3)`. -/
theorem distributive_iff_noPentagonNoDiamond (L : Type*) [Lattice L] :
    IsDistributiveLattice L ↔
      (¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5)) ∧
        (¬ ∃ S : Sublattice L, Nonempty (S ≃o ModularM (Fin 3))) :=
  Order.birkhoff_distrib_iff_not_exists_sublattice L

/-- **Birkhoff's $M_3$--$N_5$ theorem** (tuple form): a lattice `L` is distributive if and only
if it admits neither a pentagon configuration nor a diamond tuple. -/
theorem distributive_iff_noPentagonTupleNoDiamondTuple (L : Type*) [Lattice L] :
    IsDistributiveLattice L ↔
      (¬ ∃ o a b c i : L, IsPentagonConfig o a b c i) ∧
        (¬ ∃ o a b c i : L, IsDiamondTuple o a b c i) := by
  rw [isDistributiveLattice_iff, Order.birkhoff_distrib_iff_isEmpty_latticeHom]
  constructor
  · rintro ⟨hN5, hM3⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨o, a, b, c, i, hp⟩
      obtain ⟨f, hf⟩ := hp.exists_injective_latticeHom
      exact hN5.false ⟨f, hf⟩
    · rintro ⟨o, a, b, c, i, hd⟩
      obtain ⟨f, hf⟩ := hd.exists_injective_latticeHom
      exact hM3.false ⟨f, hf⟩
  · rintro ⟨hN5, hM3⟩
    refine ⟨⟨fun ⟨f, hf⟩ ↦ hN5 ⟨_, _, _, _, _, isPentagonConfig_of_injective_latticeHom f hf⟩⟩,
      ⟨fun ⟨f, hf⟩ ↦ hM3 ⟨_, _, _, _, _, isDiamondTuple_of_injective_latticeHom f hf⟩⟩⟩

end ForbiddenConfigurations

/-! ### 2. Birkhoff--Kiss Ternary Median, Self-Duality, and Sholander Axioms -/

section TernaryMedian

/-- The Birkhoff--Kiss ternary lattice median `(a ⊓ b) ⊔ (b ⊓ c) ⊔ (c ⊓ a)` in any lattice `L`.
-/
@[expose]
def latticeMedian {L : Type*} [Lattice L] (a b c : L) : L :=
  (a ⊓ b) ⊔ (b ⊓ c) ⊔ (c ⊓ a)

/-- Definitional expansion of `latticeMedian`. -/
@[simp, grind =]
theorem latticeMedian_def {L : Type*} [Lattice L] (a b c : L) :
    latticeMedian a b c = (a ⊓ b) ⊔ (b ⊓ c) ⊔ (c ⊓ a) := rfl

/-- The dual ternary lattice median `(a ⊔ b) ⊓ (b ⊔ c) ⊓ (c ⊔ a)` in any lattice `L`. -/
@[expose]
def latticeDualMedian {L : Type*} [Lattice L] (a b c : L) : L :=
  (a ⊔ b) ⊓ (b ⊔ c) ⊓ (c ⊔ a)

/-- Definitional expansion of `latticeDualMedian`. -/
@[simp, grind =]
theorem latticeDualMedian_def {L : Type*} [Lattice L] (a b c : L) :
    latticeDualMedian a b c = (a ⊔ b) ⊓ (b ⊔ c) ⊓ (c ⊔ a) := rfl

/-- In any lattice `L`, `latticeMedian a b c ≤ latticeDualMedian a b c`. -/
theorem latticeMedian_le_latticeDualMedian {L : Type*} [Lattice L] (a b c : L) :
    latticeMedian a b c ≤ latticeDualMedian a b c := by
  rw [latticeMedian_def, latticeDualMedian_def]
  refine sup_le (sup_le ?_ ?_) ?_
  · exact le_inf (le_inf (inf_le_of_left_le le_sup_left) (inf_le_of_right_le le_sup_left))
      (inf_le_of_left_le le_sup_right)
  · exact le_inf (le_inf (inf_le_of_left_le le_sup_right) (inf_le_of_left_le le_sup_left))
      (inf_le_of_right_le le_sup_left)
  · exact le_inf (le_inf (inf_le_of_right_le le_sup_left) (inf_le_of_left_le le_sup_right))
      (inf_le_of_left_le le_sup_left)

/-- Left transposition symmetry of `latticeMedian`. -/
theorem latticeMedian_comm_left {L : Type*} [Lattice L] (a b c : L) :
    latticeMedian a b c = latticeMedian b a c := by
  simp only [latticeMedian_def]; ac_rfl

/-- Right transposition symmetry of `latticeMedian`. -/
theorem latticeMedian_comm_right {L : Type*} [Lattice L] (a b c : L) :
    latticeMedian a b c = latticeMedian a c b := by
  simp only [latticeMedian_def]; ac_rfl

/-- Outer transposition symmetry of `latticeMedian`. -/
theorem latticeMedian_comm_outer {L : Type*} [Lattice L] (a b c : L) :
    latticeMedian a b c = latticeMedian c b a := by
  simp only [latticeMedian_def]; ac_rfl

/-- Cyclic rotation symmetry of `latticeMedian`: `latticeMedian a b c = latticeMedian b c a`. -/
theorem latticeMedian_rotate {L : Type*} [Lattice L] (a b c : L) :
    latticeMedian a b c = latticeMedian b c a := by
  simp only [latticeMedian_def]; ac_rfl

/-- Left majority / idempotence law for `latticeMedian` in any lattice. -/
@[grind =]
theorem latticeMedian_self_left {L : Type*} [Lattice L] (a b : L) :
    latticeMedian a a b = a := by
  simp only [latticeMedian_def, inf_idem, inf_comm b a, sup_inf_self]

/-- Right majority / idempotence law for `latticeMedian` in any lattice. -/
@[grind =]
theorem latticeMedian_self_right {L : Type*} [Lattice L] (a b : L) :
    latticeMedian a b b = b := by
  rw [latticeMedian_rotate, latticeMedian_self_left]

/-- Outer majority / idempotence law for `latticeMedian` in any lattice. -/
@[grind =]
theorem latticeMedian_self_mid {L : Type*} [Lattice L] (a b : L) :
    latticeMedian a b a = a := by
  rw [latticeMedian_comm_right, latticeMedian_self_left]

/-- Monotonicity of `latticeMedian` in all three arguments. -/
theorem latticeMedian_mono {L : Type*} [Lattice L] {a₁ a₂ b₁ b₂ c₁ c₂ : L}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    latticeMedian a₁ b₁ c₁ ≤ latticeMedian a₂ b₂ c₂ := by
  simp only [latticeMedian_def]
  exact sup_le_sup (sup_le_sup (inf_le_inf ha hb) (inf_le_inf hb hc)) (inf_le_inf hc ha)

/-- Along any chain `a ≤ b ≤ c` in a lattice, `latticeMedian a b c = b`. -/
theorem latticeMedian_of_le {L : Type*} [Lattice L] {a b c : L} (hab : a ≤ b) (hbc : b ≤ c) :
    latticeMedian a b c = b := by
  simp only [latticeMedian_def, inf_eq_left.mpr hab, inf_eq_left.mpr hbc,
    inf_eq_right.mpr (hab.trans hbc), sup_eq_right.mpr hab, sup_eq_left.mpr hab]

/-- **Birkhoff--Kiss self-duality theorem**: a lattice `L` is distributive if and only if
`latticeMedian` coincides identically with `latticeDualMedian`. -/
theorem distributive_iff_medianSelfDual (L : Type*) [Lattice L] :
    IsDistributiveLattice L ↔ ∀ a b c : L, latticeMedian a b c = latticeDualMedian a b c := by
  constructor
  · intro hD a b c
    let _ : DistribLattice L := distribLatticeOfIsDistributive L hD
    calc latticeMedian a b c
        = (a ⊓ b) ⊔ (b ⊓ c) ⊔ (c ⊓ a) := latticeMedian_def a b c
      _ = (b ⊓ c) ⊔ (b ⊓ a) ⊔ (a ⊓ c) := by ac_rfl
      _ = (b ⊓ (c ⊔ a)) ⊔ (a ⊓ c) := by rw [inf_sup_left b c a]
      _ = (b ⊔ (a ⊓ c)) ⊓ ((c ⊔ a) ⊔ (a ⊓ c)) := sup_inf_right b (c ⊔ a) (a ⊓ c)
      _ = (b ⊔ (a ⊓ c)) ⊓ (c ⊔ a) := by
        rw [sup_eq_left.mpr (show a ⊓ c ≤ c ⊔ a from inf_le_right.trans le_sup_left)]
      _ = (b ⊔ a) ⊓ (b ⊔ c) ⊓ (c ⊔ a) := by rw [sup_inf_left b a c]
      _ = (a ⊔ b) ⊓ (b ⊔ c) ⊓ (c ⊔ a) := by rw [sup_comm b a]
      _ = latticeDualMedian a b c := (latticeDualMedian_def a b c).symm
  · intro hself
    rw [isDistributiveLattice_iff_hasLatticeCancellation]
    intro a x y hinf hsup
    have hle : ∀ {u v : L}, a ⊓ u = a ⊓ v → a ⊔ u = a ⊔ v → u ≤ v := fun {u v} hi hs ↦ by
      have h1 : u ≤ latticeDualMedian u a v := by
        rw [latticeDualMedian_def]
        exact le_inf (le_inf le_sup_left (hs ▸ le_sup_right)) le_sup_right
      have h2 : latticeMedian u a v ≤ v := by
        rw [latticeMedian_def]
        refine sup_le (sup_le ?_ inf_le_right) inf_le_left
        rw [inf_comm u a, hi]
        exact inf_le_right
      exact h1.trans ((hself u a v).symm.le.trans h2)
    exact le_antisymm (hle hinf hsup) (hle hinf.symm hsup.symm)

/-- Six-way `List.TFAE` equivalence characterizing distributive lattices via cancellation,
forbidden `N_5`/`M_3` sublattices, injective homomorphisms, pentagon/diamond tuples, and
self-duality of the ternary lattice median. -/
theorem distributive_tfae (L : Type*) [Lattice L] :
    List.TFAE
      [IsDistributiveLattice L,
       HasLatticeCancellation L,
       (¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5)) ∧
         (¬ ∃ S : Sublattice L, Nonempty (S ≃o ModularM (Fin 3))),
       IsEmpty {f : LatticeHom PentagonN5 L // Function.Injective f} ∧
         IsEmpty {f : LatticeHom (ModularM (Fin 3)) L // Function.Injective f},
       (¬ ∃ o a b c i : L, IsPentagonConfig o a b c i) ∧
         (¬ ∃ o a b c i : L, IsDiamondTuple o a b c i),
       ∀ a b c : L, latticeMedian a b c = latticeDualMedian a b c] := by
  tfae_have 1 ↔ 2 := isDistributiveLattice_iff_hasLatticeCancellation L
  tfae_have 1 ↔ 3 := distributive_iff_noPentagonNoDiamond L
  tfae_have 1 ↔ 4 := by
    rw [isDistributiveLattice_iff]
    exact Order.birkhoff_distrib_iff_isEmpty_latticeHom L
  tfae_have 1 ↔ 5 := distributive_iff_noPentagonTupleNoDiamondTuple L
  tfae_have 1 ↔ 6 := distributive_iff_medianSelfDual L
  tfae_finish

section SholanderAxioms

variable {L : Type*} [DistribLattice L]

/-- In any `DistribLattice`, `latticeMedian` agrees identically with
`PaperLib.DistribLattice.toMedianAlgebra.median`. -/
theorem latticeMedian_eq_toMedianAlgebra_median (a b c : L) :
    latticeMedian a b c =
      @MedianAlgebra.median L PaperLib.DistribLattice.toMedianAlgebra a b c := rfl

/-- Sholander five-point distributivity (associativity) on the left in any `DistribLattice`. -/
theorem latticeMedian_distrib (a b c d e : L) :
    latticeMedian (latticeMedian a b c) d e =
      latticeMedian a (latticeMedian b d e) (latticeMedian c d e) :=
  @MedianAlgebra.median_distrib L PaperLib.DistribLattice.toMedianAlgebra a b c d e

/-- Sholander five-point distributivity on the right in any `DistribLattice`. -/
theorem latticeMedian_distrib_right (u v x y z : L) :
    latticeMedian u v (latticeMedian x y z) =
      latticeMedian (latticeMedian u v x) (latticeMedian u v y) z :=
  @MedianAlgebra.median_distrib_right L PaperLib.DistribLattice.toMedianAlgebra u v x y z

/-- Full three-argument distributivity of `latticeMedian` in any `DistribLattice`. -/
theorem latticeMedian_distrib_three (u v x y z : L) :
    latticeMedian u v (latticeMedian x y z) =
      latticeMedian (latticeMedian u v x) (latticeMedian u v y) (latticeMedian u v z) :=
  @MedianAlgebra.median_distrib_three L PaperLib.DistribLattice.toMedianAlgebra u v x y z

/-- Left absorption law for `latticeMedian` in any `DistribLattice`. -/
@[grind =]
theorem latticeMedian_absorb_left (x u v : L) :
    latticeMedian (latticeMedian x u v) u v = latticeMedian x u v :=
  @MedianAlgebra.median_absorb_left L PaperLib.DistribLattice.toMedianAlgebra x u v

/-- Right absorption law for `latticeMedian` in any `DistribLattice`. -/
@[grind =]
theorem latticeMedian_absorb_right (u v x : L) :
    latticeMedian u v (latticeMedian u v x) = latticeMedian u v x :=
  @MedianAlgebra.median_absorb_right L PaperLib.DistribLattice.toMedianAlgebra u v x

end SholanderAxioms

end TernaryMedian

/-! ### 3. Metric-Style Ternary Betweenness -/

section TernaryBetweenness

/-- Metric-style ternary betweenness in a lattice `L`: `x` lies between `a` and `b` if
`latticeMedian a x b = x`. -/
@[expose]
def MedianBetween {L : Type*} [Lattice L] (a x b : L) : Prop :=
  latticeMedian a x b = x

/-- Definitional characterization of `MedianBetween`. -/
@[simp, grind =]
theorem medianBetween_def {L : Type*} [Lattice L] (a x b : L) :
    MedianBetween a x b ↔ latticeMedian a x b = x := Iff.rfl

/-- Relational characterization of `MedianBetween`. -/
theorem medianBetween_iff {L : Type*} [Lattice L] (a x b : L) :
    MedianBetween a x b ↔ latticeMedian a x b = x := Iff.rfl

private lemma medianBetween_iff_mem_interval {L : Type*} [DistribLattice L] {a x b : L} :
    MedianBetween a x b ↔
      x ∈ @MedianAlgebra.interval L PaperLib.DistribLattice.toMedianAlgebra a b := by
  rw [medianBetween_def, latticeMedian_comm_right, latticeMedian_eq_toMedianAlgebra_median,
    @MedianAlgebra.mem_interval_iff L PaperLib.DistribLattice.toMedianAlgebra]

/-- In a distributive lattice, `x` lies between `a` and `b` if and only if `x` belongs to the
order interval `[a ⊓ b, a ⊔ b]`. -/
theorem medianBetween_iff_mem_Icc {L : Type*} [DistribLattice L] {a x b : L} :
    MedianBetween a x b ↔ a ⊓ b ≤ x ∧ x ≤ a ⊔ b := by
  rw [medianBetween_iff_mem_interval,
    PaperLib.DistribLattice.interval_eq_Icc (α := L) a b, Set.mem_Icc]

/-- Symmetry of ternary betweenness in its endpoints: `MedianBetween a x b ↔ MedianBetween b x a`.
-/
theorem medianBetween_comm {L : Type*} [Lattice L] (a x b : L) :
    MedianBetween a x b ↔ MedianBetween b x a := by
  simp only [medianBetween_def, latticeMedian_comm_outer a x b]

/-- Endpoint symmetry projection for `MedianBetween`. -/
theorem MedianBetween.symm {L : Type*} [Lattice L] {a x b : L} (h : MedianBetween a x b) :
    MedianBetween b x a :=
  (medianBetween_comm a x b).mp h

/-- Every point lies between itself and any second point: `MedianBetween a a b`. -/
theorem medianBetween_left {L : Type*} [Lattice L] (a b : L) : MedianBetween a a b :=
  latticeMedian_self_left a b

/-- Every point lies between any first point and itself: `MedianBetween a b b`. -/
theorem medianBetween_right {L : Type*} [Lattice L] (a b : L) : MedianBetween a b b :=
  latticeMedian_self_right a b

/-- Degenerate interval characterization: `MedianBetween a x a ↔ x = a`. -/
theorem medianBetween_self_iff {L : Type*} [Lattice L] {a x : L} :
    MedianBetween a x a ↔ x = a := by
  rw [medianBetween_def, latticeMedian_self_mid, eq_comm]

/-- Antisymmetry of ternary betweenness: if `x` is between `a` and `b` and `b` is between `a` and
`x`, then `x = b`. -/
theorem medianBetween_antisymm {L : Type*} [Lattice L] {a x b : L}
    (h₁ : MedianBetween a x b) (h₂ : MedianBetween a b x) : x = b := by
  rw [medianBetween_def] at h₁ h₂
  rw [← h₁, latticeMedian_comm_right, h₂]

/-- Interval transitivity of `MedianBetween` in a distributive lattice. -/
theorem medianBetween_trans_left {L : Type*} [DistribLattice L] {a x y b : L}
    (hx : MedianBetween a x b) (hy : MedianBetween a y x) : MedianBetween a y b :=
  medianBetween_iff_mem_interval.mpr <|
    (@MedianAlgebra.interval_subset_of_mem L PaperLib.DistribLattice.toMedianAlgebra a x b
      (medianBetween_iff_mem_interval.mp hx)) (medianBetween_iff_mem_interval.mp hy)

/-- Interval convexity of `MedianBetween` in a distributive lattice. -/
theorem medianBetween_convex {L : Type*} [DistribLattice L] {a x y b z : L}
    (hx : MedianBetween a x b) (hy : MedianBetween a y b) (hz : MedianBetween x z y) :
    MedianBetween a z b :=
  medianBetween_iff_mem_interval.mpr <|
    (@MedianAlgebra.isConvex_interval L PaperLib.DistribLattice.toMedianAlgebra a b)
      (medianBetween_iff_mem_interval.mp hx) (medianBetween_iff_mem_interval.mp hy)
      (medianBetween_iff_mem_interval.mp hz)

/-- The median `latticeMedian a b c` always lies between `a` and `b`. -/
theorem medianBetween_latticeMedian {L : Type*} [DistribLattice L] (a b c : L) :
    MedianBetween a (latticeMedian a b c) b := by
  rw [medianBetween_def, latticeMedian_comm_right]
  exact latticeMedian_absorb_right a b c

/-- Unique-median characterization: in a distributive lattice, `m` lies simultaneously between
`(a, b)`, `(b, c)`, and `(c, a)` if and only if `m = latticeMedian a b c`. -/
theorem medianBetween_triple_iff {L : Type*} [DistribLattice L] (a b c m : L) :
    (MedianBetween a m b ∧ MedianBetween b m c ∧ MedianBetween c m a) ↔
      m = latticeMedian a b c := by
  simp only [medianBetween_iff_mem_interval, latticeMedian_eq_toMedianAlgebra_median]
  have hinter := @MedianAlgebra.interval_inter_interval_inter_interval L
    PaperLib.DistribLattice.toMedianAlgebra a b c
  simpa [Set.mem_inter_iff, Set.mem_singleton_iff, and_assoc] using Set.ext_iff.mp hinter m

end TernaryBetweenness

/-! ### 4. Uniqueness of Complements and Boolean Algebra Upgrade -/

section UniqueComplements

/-- In any bounded distributive lattice, complements are unique. -/
theorem compl_unique_of_distribLattice {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a b c : L} (hb : IsCompl a b) (hc : IsCompl a c) : b = c :=
  hb.right_unique hc

/-- In any bounded lattice satisfying `IsDistributiveLattice`, complements are unique. -/
theorem compl_unique_of_isDistributiveLattice {L : Type*} [Lattice L] [BoundedOrder L]
    (hD : IsDistributiveLattice L) {a b c : L} (hb : IsCompl a b) (hc : IsCompl a c) :
    b = c := by
  let _ : DistribLattice L := distribLatticeOfIsDistributive L hD
  exact compl_unique_of_distribLattice hb hc

/-- Every complemented bounded lattice satisfying `IsDistributiveLattice` admits a `BooleanAlgebra`
structure (via classical choice of the unique complement). -/
@[instance_reducible, expose]
noncomputable def booleanAlgebraOfDistribComplemented (L : Type*) [Lattice L] [BoundedOrder L]
    (hD : IsDistributiveLattice L) (hC : ComplementedLattice L) : BooleanAlgebra L :=
  let _ : DistribLattice L := distribLatticeOfIsDistributive L hD
  @DistribLattice.booleanAlgebraOfComplemented L _ _ hC

/-- In `booleanAlgebraOfDistribComplemented`, the chosen complement `aᶜ` is indeed a complement
of `a`. -/
theorem booleanAlgebraOfDistribComplemented_compl_isCompl (L : Type*) [Lattice L]
    [BoundedOrder L] (hD : IsDistributiveLattice L) (hC : ComplementedLattice L) (a : L) :
    let _ := booleanAlgebraOfDistribComplemented L hD hC
    IsCompl a aᶜ := by
  let _ := booleanAlgebraOfDistribComplemented L hD hC
  exact isCompl_compl

end UniqueComplements

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `Bool × Bool`: distributive, satisfies lattice cancellation, has
self-dual ternary median, has unique complements, and exhibits nontrivial ternary betweenness. -/
theorem boolProd_distrib_median_compl_witness :
    IsDistributiveLattice (Bool × Bool) ∧
      HasLatticeCancellation (Bool × Bool) ∧
      (∀ a b c : Bool × Bool, latticeMedian a b c = latticeDualMedian a b c) ∧
      (∀ x y z : Bool × Bool, IsCompl x y → IsCompl x z → y = z) ∧
      (∃ a x b : Bool × Bool, a ≠ x ∧ x ≠ b ∧ MedianBetween a x b) := by
  refine ⟨isDistributiveLattice_of_distribLattice (Bool × Bool), ?_, ?_, ?_, ?_⟩
  · exact (isDistributiveLattice_iff_hasLatticeCancellation (Bool × Bool)).mp
      (isDistributiveLattice_of_distribLattice (Bool × Bool))
  · exact (distributive_iff_medianSelfDual (Bool × Bool)).mp
      (isDistributiveLattice_of_distribLattice (Bool × Bool))
  · exact fun x y z hy hz ↦ compl_unique_of_distribLattice hy hz
  · refine ⟨(false, false), (true, false), (true, true), by decide, by decide, ?_⟩
    rw [medianBetween_def, latticeMedian_def]
    decide

/-- Sharpness witness on `PentagonN5`: non-modular, non-distributive, fails lattice cancellation,
fails median self-duality, and exhibits non-unique complements. -/
theorem pentagonN5_sharpness_witness :
    ¬ IsModularLattice PentagonN5 ∧
      ¬ IsDistributiveLattice PentagonN5 ∧
      ¬ HasLatticeCancellation PentagonN5 ∧
      (∃ x y z : PentagonN5, latticeMedian x y z ≠ latticeDualMedian x y z) ∧
      (∃ u v w : PentagonN5, v ≠ w ∧ IsCompl u v ∧ IsCompl u w) := by
  have hnotD : ¬ IsDistributiveLattice PentagonN5 :=
    fun hD ↦ PentagonN5.not_isModularLattice hD.isModularLattice
  refine ⟨PentagonN5.not_isModularLattice, hnotD, ?_, ?_, ?_⟩
  · exact fun hC ↦ hnotD ((isDistributiveLattice_iff_hasLatticeCancellation PentagonN5).mpr hC)
  · refine ⟨.a, .c, .b, ?_⟩
    rw [latticeMedian_def, latticeDualMedian_def]
    decide
  · refine ⟨.c, .a, .b, by decide, ?_, ?_⟩
    · exact IsCompl.of_eq (by decide) (by decide)
    · exact IsCompl.of_eq (by decide) (by decide)

/-- Sharpness witness on `ModularM (Fin 3)`: modular yet non-distributive, fails lattice
cancellation, fails median self-duality, and exhibits non-unique complements. -/
theorem modularM_fin_three_sharpness_witness :
    IsModularLattice (ModularM (Fin 3)) ∧
      ¬ IsDistributiveLattice (ModularM (Fin 3)) ∧
      ¬ HasLatticeCancellation (ModularM (Fin 3)) ∧
      (∃ x y z : ModularM (Fin 3), latticeMedian x y z ≠ latticeDualMedian x y z) ∧
      (∃ u v w : ModularM (Fin 3), v ≠ w ∧ IsCompl u v ∧ IsCompl u w) := by
  have hnotD : ¬ IsDistributiveLattice (ModularM (Fin 3)) := by
    intro hD
    obtain ⟨x, y, z, hnot⟩ := ModularM.not_distrib_fin_three
    exact hnot (hD x y z)
  refine ⟨inferInstance, hnotD, ?_, ?_, ?_⟩
  · exact fun hC ↦ hnotD
      ((isDistributiveLattice_iff_hasLatticeCancellation (ModularM (Fin 3))).mpr hC)
  · refine ⟨.atom 0, .atom 1, .atom 2, ?_⟩
    rw [latticeMedian_def, latticeDualMedian_def,
      ModularM.atom_inf_atom_of_ne (by decide), ModularM.atom_inf_atom_of_ne (by decide),
      ModularM.atom_inf_atom_of_ne (by decide), ModularM.atom_sup_atom_of_ne (by decide),
      ModularM.atom_sup_atom_of_ne (by decide), ModularM.atom_sup_atom_of_ne (by decide),
      sup_idem, sup_idem, inf_idem, inf_idem]
    exact fun h ↦ nomatch h
  · refine ⟨.atom 0, .atom 1, .atom 2, fun h ↦ absurd (ModularM.atom.inj h) (by decide), ?_, ?_⟩
    · exact IsCompl.of_eq (ModularM.atom_inf_atom_of_ne (by decide))
        (ModularM.atom_sup_atom_of_ne (by decide))
    · exact IsCompl.of_eq (ModularM.atom_inf_atom_of_ne (by decide))
        (ModularM.atom_sup_atom_of_ne (by decide))

end Witnesses

end Order.PriestleySikorski
