/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Disjoint
public import PaperLib.Order.Heyting.Brouwerian
public import PaperLib.Order.Heyting.SemiHeyting.Pseudocomplement
public import PaperLib.Order.UpperLower.NoetherianPoset

/-!
# Pseudocomplemented Posets

This module develops unbundled `Prop`-class foundations for pseudocomplemented partially ordered
sets (`PaperLib.Order.HasPosetPCompl`), generalizing pseudocomplemented meet-semilattices and
pseudocomplemented lattices to arbitrary partially ordered sets with bottom element `⊥` where
binary meets and joins need not exist. Every element `a` admits a greatest element `c` disjoint
from `a` (`∀ x, x ≤ c ↔ Disjoint x a`), yielding a pure order-theoretic calculus for
`PaperLib.Order.posetPCompl`, the class of `*-closed` elements (`PaperLib.Order.IsPComplClosed`),
canonical bridges from `IsPseudocomplemented`, `PaperLib.PseudocomplementedLattice`, and
`OrderIso`, and separating positive and negative witnesses under standard Lean axioms.

## Main declarations

- `PaperLib.Order.HasPosetPCompl`, `PaperLib.Order.hasPosetPCompl_iff`,
  `PaperLib.Order.hasPosetPCompl_iff_exists_isGreatest`, `PaperLib.Order.posetPCompl_unique`,
  `PaperLib.Order.posetPCompl`, `PaperLib.Order.posetPCompl_def`,
  `PaperLib.Order.le_posetPCompl_iff`, `PaperLib.Order.eq_posetPCompl_iff`,
  `PaperLib.Order.isGreatest_disjoint_posetPCompl`: unbundled definition, uniqueness, and
  Galois/greatest-element characterization of pseudocomplements on posets.
- `PaperLib.Order.disjoint_self_posetPCompl`, `PaperLib.Order.disjoint_posetPCompl_self`,
  `PaperLib.Order.posetPCompl_anti`, `PaperLib.Order.posetPCompl_antitone`,
  `PaperLib.Order.le_posetPCompl_posetPCompl`, `PaperLib.Order.le_posetPCompl_comm`,
  `PaperLib.Order.posetPCompl_pcompl_pcompl`, `PaperLib.Order.posetPCompl_bot`,
  `PaperLib.Order.posetPCompl_top`: pure poset calculus without lattice meets or joins.
- `PaperLib.Order.IsPComplClosed`, `PaperLib.Order.isPComplClosed_def`,
  `PaperLib.Order.isPComplClosed_iff`, `PaperLib.Order.isPComplClosed_iff_exists_posetPCompl`,
  `PaperLib.Order.isPComplClosed_posetPCompl`, `PaperLib.Order.isPComplClosed_bot`,
  `PaperLib.Order.isPComplClosed_top`: `posetPCompl`-closed elements.
- `PaperLib.Order.hasPosetPCompl_of_isPseudocomplemented`,
  `PaperLib.Order.posetPCompl_eq_pseudocompl`,
  `PaperLib.Order.hasPosetPCompl_of_pseudocomplementedLattice`,
  `PaperLib.Order.posetPCompl_eq_pcompl`, `PaperLib.Order.hasPosetPCompl_of_orderIso`,
  `PaperLib.Order.hasPosetPCompl_iff_of_orderIso`,
  `PaperLib.Order.map_posetPCompl_of_orderIso`: canonical bridges from `IsPseudocomplemented`,
  `PaperLib.PseudocomplementedLattice`, and `OrderIso`.
- `PaperLib.Order.fin3_hasPosetPCompl`, `PaperLib.Order.fin3_posetPCompl_one`,
  `PaperLib.Order.fin3_not_isPComplClosed_one`,
  `PaperLib.Order.not_exists_posetPCompl_withBot_discreteAntichain_zero`,
  `PaperLib.Order.not_hasPosetPCompl_withBot_discreteAntichain`: positive non-Boolean witness on
  `Fin 3` and negative witness on `WithBot (Order.DiscreteAntichain (Fin 3))`.

## References

- P. V. Venkatanarasimhan, *Pseudo-Complements in Posets*, Proceedings of the American Mathematical
  Society, 28 (1971), 9–17, `doi:10.1090/s0002-9939-1971-0272687-x`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`.
- Ivan Chajda, Helmut Länger, and Jan Paseka, *Sectionally Pseudocomplemented Posets*, Order, 38
  (2021), 527–546, `doi:10.1007/s11083-021-09555-6`.
-/

public section

namespace PaperLib.Order

open _root_.Order (DiscreteAntichain fin3_pseudocompl_one)

/-! ### Unbundled pseudocomplemented posets -/

/-- A partially ordered set `P` with bottom element `⊥` is *pseudocomplemented* if every element
`a` admits a greatest element `c` disjoint from `a` (`∀ x, x ≤ c ↔ Disjoint x a`). -/
class HasPosetPCompl (P : Type*) [PartialOrder P] [OrderBot P] : Prop where
  /-- Every element admits a greatest disjoint element. -/
  exists_posetPCompl : ∀ a : P, ∃ c : P, ∀ x : P, x ≤ c ↔ Disjoint x a

/-- Characterization of `Order.HasPosetPCompl` via existence of pseudocomplements. -/
theorem hasPosetPCompl_iff {P : Type*} [PartialOrder P] [OrderBot P] :
    HasPosetPCompl P ↔ ∀ a : P, ∃ c : P, ∀ x : P, x ≤ c ↔ Disjoint x a :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

section PartialOrderBot

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- Characterization of `Order.HasPosetPCompl` in terms of greatest elements of
`{x : P | Disjoint x a}`. -/
theorem hasPosetPCompl_iff_exists_isGreatest :
    HasPosetPCompl P ↔ ∀ a : P, ∃ c : P, IsGreatest {x : P | Disjoint x a} c := by
  refine (hasPosetPCompl_iff (P := P)).trans (forall_congr' fun a ↦ ?_)
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (hc c).mp le_rfl, fun x hx ↦ (hc x).mpr hx⟩
  · rintro ⟨c, hca, hmax⟩
    exact ⟨c, fun x ↦ ⟨fun hxc ↦ hca.mono_left hxc, fun hx ↦ hmax hx⟩⟩

/-- Uniqueness of pseudocomplements in any partially ordered set with bottom element `⊥`. -/
theorem posetPCompl_unique {a c₁ c₂ : P} (h₁ : ∀ x : P, x ≤ c₁ ↔ Disjoint x a)
    (h₂ : ∀ x : P, x ≤ c₂ ↔ Disjoint x a) : c₁ = c₂ :=
  eq_of_forall_le_iff fun x ↦ (h₁ x).trans (h₂ x).symm

section PseudocomplementedPoset

variable [HasPosetPCompl P]

/-- The pseudocomplement of an element `a` in a pseudocomplemented poset with `⊥`. -/
noncomputable def posetPCompl (a : P) : P :=
  (HasPosetPCompl.exists_posetPCompl a).choose

/-- Definitional unfolding of `Order.posetPCompl`. -/
theorem posetPCompl_def (a : P) :
    posetPCompl a = (HasPosetPCompl.exists_posetPCompl a).choose := by
  rfl

/-- Fundamental adjunction characterizing `Order.posetPCompl a`:
`x ≤ posetPCompl a ↔ Disjoint x a`. -/
@[simp, grind =]
theorem le_posetPCompl_iff {x a : P} : x ≤ posetPCompl a ↔ Disjoint x a :=
  (HasPosetPCompl.exists_posetPCompl a).choose_spec x

/-- Equality characterization for `Order.posetPCompl a`. -/
theorem eq_posetPCompl_iff {a c : P} : c = posetPCompl a ↔ ∀ x : P, x ≤ c ↔ Disjoint x a :=
  ⟨fun h _ ↦ h ▸ le_posetPCompl_iff,
    fun h ↦ posetPCompl_unique h fun _ ↦ le_posetPCompl_iff⟩

/-- `Order.posetPCompl a` is the greatest element of `{x : P | Disjoint x a}`. -/
theorem isGreatest_disjoint_posetPCompl (a : P) :
    IsGreatest {x : P | Disjoint x a} (posetPCompl a) :=
  ⟨le_posetPCompl_iff.mp le_rfl, fun _ hx ↦ le_posetPCompl_iff.mpr hx⟩

/-! ### Calculus without lattice meets or joins -/

/-- Every element is disjoint from its poset pseudocomplement on the right. -/
@[simp]
theorem disjoint_self_posetPCompl (a : P) : Disjoint a (posetPCompl a) :=
  (le_posetPCompl_iff.mp le_rfl).symm

/-- Every element is disjoint from its poset pseudocomplement on the left. -/
@[simp]
theorem disjoint_posetPCompl_self (a : P) : Disjoint (posetPCompl a) a :=
  le_posetPCompl_iff.mp le_rfl

/-- Poset pseudocomplementation reverses order: `a ≤ b → posetPCompl b ≤ posetPCompl a`. -/
theorem posetPCompl_anti {a b : P} (hab : a ≤ b) : posetPCompl b ≤ posetPCompl a :=
  le_posetPCompl_iff.mpr ((disjoint_posetPCompl_self b).mono_right hab)

/-- Poset pseudocomplementation `Order.posetPCompl` is antitone. -/
theorem posetPCompl_antitone : Antitone (posetPCompl : P → P) :=
  fun _ _ hab ↦ posetPCompl_anti hab

/-- Every element lies below its double poset pseudocomplement. -/
theorem le_posetPCompl_posetPCompl (a : P) : a ≤ posetPCompl (posetPCompl a) :=
  le_posetPCompl_iff.mpr (disjoint_self_posetPCompl a)

/-- Contraposition symmetry for `Order.posetPCompl`:
`a ≤ posetPCompl b ↔ b ≤ posetPCompl a`. -/
theorem le_posetPCompl_comm {a b : P} : a ≤ posetPCompl b ↔ b ≤ posetPCompl a := by
  simp only [le_posetPCompl_iff, disjoint_comm]

/-- Triple poset pseudocomplementation collapses to single poset pseudocomplementation. -/
@[simp]
theorem posetPCompl_pcompl_pcompl (a : P) :
    posetPCompl (posetPCompl (posetPCompl a)) = posetPCompl a :=
  (posetPCompl_anti (le_posetPCompl_posetPCompl a)).antisymm
    (le_posetPCompl_posetPCompl (posetPCompl a))

section OrderTop

variable [OrderTop P]

/-- In a bounded pseudocomplemented poset, `posetPCompl ⊥ = ⊤`. -/
@[simp]
theorem posetPCompl_bot : posetPCompl (⊥ : P) = ⊤ :=
  (eq_posetPCompl_iff.mpr fun _ ↦ by simp only [le_top, disjoint_bot_right]).symm

/-- In a bounded pseudocomplemented poset, `posetPCompl ⊤ = ⊥`. -/
@[simp]
theorem posetPCompl_top : posetPCompl (⊤ : P) = ⊥ :=
  (eq_posetPCompl_iff.mpr fun _ ↦
    ⟨fun h _ ha _ ↦ ha.trans h, fun h ↦ h le_rfl le_top⟩).symm

end OrderTop

/-! ### `posetPCompl`-closed (`*-closed`) elements -/

/-- An element `a` of a pseudocomplemented poset is *`posetPCompl`-closed* (`*-closed`) if
`posetPCompl (posetPCompl a) = a`. -/
def IsPComplClosed (a : P) : Prop :=
  posetPCompl (posetPCompl a) = a

/-- Definitional unfolding of `Order.IsPComplClosed`. -/
theorem isPComplClosed_def (a : P) :
    IsPComplClosed a = (posetPCompl (posetPCompl a) = a) := by
  rfl

/-- Characterization of `Order.IsPComplClosed`. -/
@[simp, grind =]
theorem isPComplClosed_iff {a : P} :
    IsPComplClosed a ↔ posetPCompl (posetPCompl a) = a := Iff.rfl

/-- An element is `posetPCompl`-closed if and only if it lies in the image of
`Order.posetPCompl`. -/
theorem isPComplClosed_iff_exists_posetPCompl {a : P} :
    IsPComplClosed a ↔ ∃ b : P, posetPCompl b = a :=
  ⟨fun h ↦ ⟨posetPCompl a, h⟩, fun ⟨b, hb⟩ ↦ hb ▸ posetPCompl_pcompl_pcompl b⟩

/-- Every pseudocomplement `posetPCompl a` is `posetPCompl`-closed. -/
theorem isPComplClosed_posetPCompl (a : P) : IsPComplClosed (posetPCompl a) :=
  posetPCompl_pcompl_pcompl a

/-- In a bounded pseudocomplemented poset, `⊥` is `posetPCompl`-closed. -/
theorem isPComplClosed_bot [OrderTop P] : IsPComplClosed (⊥ : P) := by
  rw [isPComplClosed_iff, posetPCompl_bot, posetPCompl_top]

/-- In a bounded pseudocomplemented poset, `⊤` is `posetPCompl`-closed. -/
theorem isPComplClosed_top [OrderTop P] : IsPComplClosed (⊤ : P) := by
  rw [isPComplClosed_iff, posetPCompl_top, posetPCompl_bot]

end PseudocomplementedPoset

end PartialOrderBot

/-! ### Canonical bridges and order-isomorphism invariance -/

/-- Every pseudocomplemented meet-semilattice with bottom (`IsPseudocomplemented`) is a
pseudocomplemented poset (`Order.HasPosetPCompl`). -/
instance (priority := 100) hasPosetPCompl_of_isPseudocomplemented {L : Type*}
    [SemilatticeInf L] [OrderBot L] [IsPseudocomplemented L] : HasPosetPCompl L where
  exists_posetPCompl a := ⟨pseudocompl a, fun x ↦ by
    simpa only [disjoint_iff] using (le_pseudocompl_iff (x := x) (a := a))⟩

/-- In a pseudocomplemented meet-semilattice with bottom, `Order.posetPCompl` coincides with
`pseudocompl`. -/
theorem posetPCompl_eq_pseudocompl {L : Type*} [SemilatticeInf L] [OrderBot L]
    [IsPseudocomplemented L] (a : L) :
    posetPCompl a = pseudocompl a :=
  (eq_posetPCompl_iff.mpr fun _ ↦ le_pseudocompl_iff.trans disjoint_iff.symm).symm

/-- Every `PseudocomplementedLattice` induces an `Order.HasPosetPCompl` structure.
Declared as a `theorem` rather than a global `instance` to avoid typeclass diamonds with
`IsPseudocomplemented`. -/
theorem hasPosetPCompl_of_pseudocomplementedLattice (A : Type*)
    [PseudocomplementedLattice A] : HasPosetPCompl A where
  exists_posetPCompl a := ⟨PseudocomplementedLattice.pcompl a, fun _ ↦ by
    rw [disjoint_iff]
    exact PseudocomplementedLattice.le_pcompl_iff_inf_eq_bot⟩

/-- In a `PseudocomplementedLattice`, the poset pseudocomplement under
`Order.hasPosetPCompl_of_pseudocomplementedLattice` coincides with
`PseudocomplementedLattice.pcompl`. -/
theorem posetPCompl_eq_pcompl (A : Type*) [PseudocomplementedLattice A] (a : A) :
    @posetPCompl A _ _ (hasPosetPCompl_of_pseudocomplementedLattice A) a =
      PseudocomplementedLattice.pcompl a := by
  let _ := hasPosetPCompl_of_pseudocomplementedLattice A
  exact (eq_posetPCompl_iff.mpr fun _ ↦ by
    rw [disjoint_iff]
    exact PseudocomplementedLattice.le_pcompl_iff_inf_eq_bot).symm

section OrderIsoTransfer

variable {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q]

private lemma map_bot_of_orderIso (e : P ≃o Q) : e ⊥ = ⊥ := by
  refine le_bot_iff.mp ?_
  calc
    e ⊥ ≤ e (e.symm ⊥) := e.monotone bot_le
    _ = ⊥ := e.apply_symm_apply ⊥

private lemma disjoint_map_iff_of_orderIso (e : P ≃o Q) {x y : P} :
    Disjoint (e x) (e y) ↔ Disjoint x y := by
  constructor
  · intro h z hzx hzy
    have hle : e z ≤ ⊥ := h (e.monotone hzx) (e.monotone hzy)
    rw [← map_bot_of_orderIso e, e.le_iff_le] at hle
    exact hle
  · intro h w hwx hwy
    have hle : e.symm w ≤ ⊥ := h (e.symm_apply_le.mpr hwx) (e.symm_apply_le.mpr hwy)
    rw [← e.apply_symm_apply w, ← map_bot_of_orderIso e, e.le_iff_le]
    exact hle

/-- Transfer `Order.HasPosetPCompl` forward along an order isomorphism `P ≃o Q`. -/
theorem hasPosetPCompl_of_orderIso [HasPosetPCompl P] (e : P ≃o Q) :
    HasPosetPCompl Q where
  exists_posetPCompl a := ⟨e (posetPCompl (e.symm a)), fun x ↦ by
    rw [← e.symm_apply_le, le_posetPCompl_iff, ← disjoint_map_iff_of_orderIso e,
      e.apply_symm_apply, e.apply_symm_apply]⟩

/-- `Order.HasPosetPCompl` is invariant under order isomorphism. -/
theorem hasPosetPCompl_iff_of_orderIso (e : P ≃o Q) :
    HasPosetPCompl P ↔ HasPosetPCompl Q :=
  ⟨fun _ ↦ hasPosetPCompl_of_orderIso e,
    fun _ ↦ hasPosetPCompl_of_orderIso e.symm⟩

/-- Every order isomorphism between pseudocomplemented posets preserves `Order.posetPCompl`. -/
@[simp, grind =]
theorem map_posetPCompl_of_orderIso [HasPosetPCompl P] [HasPosetPCompl Q]
    (e : P ≃o Q) (a : P) : e (posetPCompl a) = posetPCompl (e a) := by
  refine eq_posetPCompl_iff.mpr fun y ↦ ?_
  rw [← e.symm_apply_le, le_posetPCompl_iff, ← disjoint_map_iff_of_orderIso e,
    e.apply_symm_apply]

end OrderIsoTransfer

/-! ### Positive and negative witnesses -/

/-- The three-element chain `Fin 3` is a pseudocomplemented poset. -/
theorem fin3_hasPosetPCompl : HasPosetPCompl (Fin 3) :=
  inferInstance

/-- In `Fin 3`, the middle element `1` has poset pseudocomplement `0`. -/
theorem fin3_posetPCompl_one : posetPCompl (1 : Fin 3) = 0 :=
  (posetPCompl_eq_pseudocompl (1 : Fin 3)).trans fin3_pseudocompl_one

/-- In `Fin 3`, the middle element `1` is not `posetPCompl`-closed (confirming non-Booleanity). -/
theorem fin3_not_isPComplClosed_one : ¬ IsPComplClosed (1 : Fin 3) := by
  rw [isPComplClosed_iff, fin3_posetPCompl_one]
  have hbot : (0 : Fin 3) = ⊥ := rfl
  rw [hbot, posetPCompl_bot]
  decide

/-- In `WithBot (Order.DiscreteAntichain (Fin 3))`, the element `↑(ofVal (0 : Fin 3))` admits no
pseudocomplement because both `↑(ofVal 1)` and `↑(ofVal 2)` are disjoint from it without an upper
bound. -/
theorem not_exists_posetPCompl_withBot_discreteAntichain_zero :
    ¬ ∃ c : WithBot (DiscreteAntichain (Fin 3)),
      ∀ x : WithBot (DiscreteAntichain (Fin 3)),
        x ≤ c ↔ Disjoint x ↑(DiscreteAntichain.ofVal (0 : Fin 3)) := by
  rintro ⟨c, hc⟩
  have hdisj : ∀ i : Fin 3, i ≠ 0 →
      Disjoint (↑(DiscreteAntichain.ofVal i) : WithBot (DiscreteAntichain (Fin 3)))
        ↑(DiscreteAntichain.ofVal (0 : Fin 3)) := by
    intro i hi z hzi hz0
    cases z with
    | bot => exact le_rfl
    | coe u =>
      have hu1 : u = DiscreteAntichain.ofVal i :=
        DiscreteAntichain.le_iff_eq.mp (WithBot.coe_le_coe.mp hzi)
      have hu0 : u = DiscreteAntichain.ofVal 0 :=
        DiscreteAntichain.le_iff_eq.mp (WithBot.coe_le_coe.mp hz0)
      exact absurd (congrArg DiscreteAntichain.val (hu1.symm.trans hu0)) hi
  have h1 : (↑(DiscreteAntichain.ofVal (1 : Fin 3)) : WithBot (DiscreteAntichain (Fin 3))) ≤ c :=
    (hc _).mpr (hdisj 1 (by decide))
  have h2 : (↑(DiscreteAntichain.ofVal (2 : Fin 3)) : WithBot (DiscreteAntichain (Fin 3))) ≤ c :=
    (hc _).mpr (hdisj 2 (by decide))
  cases c with
  | bot => exact WithBot.not_coe_le_bot _ h1
  | coe v =>
    have hv1 : DiscreteAntichain.ofVal (1 : Fin 3) = v :=
      DiscreteAntichain.le_iff_eq.mp (WithBot.coe_le_coe.mp h1)
    have hv2 : DiscreteAntichain.ofVal (2 : Fin 3) = v :=
      DiscreteAntichain.le_iff_eq.mp (WithBot.coe_le_coe.mp h2)
    have h12 : (1 : Fin 3) = 2 := congrArg DiscreteAntichain.val (hv1.trans hv2.symm)
    exact absurd h12 (by decide)

/-- The flat three-atom poset `WithBot (Order.DiscreteAntichain (Fin 3))` is not a
pseudocomplemented poset. -/
theorem not_hasPosetPCompl_withBot_discreteAntichain :
    ¬ HasPosetPCompl (WithBot (DiscreteAntichain (Fin 3))) := fun h ↦
  not_exists_posetPCompl_withBot_discreteAntichain_zero
    (h.exists_posetPCompl ↑(DiscreteAntichain.ofVal (0 : Fin 3)))

end PaperLib.Order
