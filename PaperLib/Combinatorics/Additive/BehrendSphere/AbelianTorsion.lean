module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Torsion Obstructions, Invariant Factors, and Behrend Sets in Finite Abelian Groups

This module develops the structural role of `2`-torsion in `3`-AP-free (`ThreeAPFree`) subsets of
finite abelian groups, proves the canonical divisibility-ordered cyclic invariant-factor theorem
from primary decomposition, and transfers Behrend's sphere `3`-AP-free construction to odd-order and
general finite abelian groups (Behrend 1946, *Proc. Nat. Acad. Sci. U.S.A.* 32, 331–332, and Tao &
Vu 2006, *Additive Combinatorics*, Cambridge University Press, §10.2).

## Main declarations

* `Additive.AbelianTorsion.twoNsmulHom`, `Additive.AbelianTorsion.twoTorsionSubgroup`,
  `Additive.AbelianTorsion.doublingImageSubgroup`,
  `Additive.AbelianTorsion.card_eq_natCard_twoTorsion_mul_doublingImage`.
* `Additive.AbelianTorsion.injOn_twoNsmulHom_of_threeAPFree`,
  `Additive.AbelianTorsion.card_le_natCard_doublingImage_of_threeAPFree`,
  `Additive.AbelianTorsion.addRothNumber_univ_le_card_div_twoTorsion`,
  `Additive.AbelianTorsion.addRothNumber_univ_eq_one_of_forall_add_self_eq_zero`.
* `Additive.AbelianTorsion.twoNsmulAddEquiv`, `Additive.AbelianTorsion.odd_card_threeAPFree_equiv`,
  `Additive.AbelianTorsion.no_pairwise_distinct_three_ap_zmod_two`,
  `Additive.AbelianTorsion.not_threeAPFree_univ_zmod_two`.
* `Additive.AbelianTorsion.exists_invariantFactor_piZMod`,
  `Additive.AbelianTorsion.odd_card_piZMod_invariants`,
  `Additive.AbelianTorsion.natCard_twoTorsionSubgroup_eq_two_pow_of_piZMod`,
  `Additive.AbelianTorsion.natCard_doublingImageSubgroup_eq_prod_of_piZMod`.
* `Additive.AbelianTorsion.odd_group_behrend_lower_bound`,
  `Additive.AbelianTorsion.general_group_behrend_lower_bound`,
  `Additive.AbelianTorsion.addRothNumber_univ_zmod_three`,
  `Additive.AbelianTorsion.addRothNumber_univ_zmod_four`,
  `Additive.AbelianTorsion.natCard_invariants_zmod_two_six`.
-/

@[expose] public section

open Finset
open scoped BigOperators DirectSum

namespace Additive.AbelianTorsion

/-! ### 1. Doubling Endomorphism, `2`-Torsion Subgroup, and First Isomorphism Cardinality Law -/

/-- The doubling endomorphism `x ↦ x + x` on an additive commutative group `G`. -/
def twoNsmulHom (G : Type*) [AddCommGroup G] : G →+ G where
  toFun x := x + x
  map_zero' := add_zero 0
  map_add' x y := add_add_add_comm x y x y

/-- Definitional unfolding of `twoNsmulHom`. -/
theorem twoNsmulHom_def (G : Type*) [AddCommGroup G] :
    twoNsmulHom G =
      { toFun := fun x ↦ x + x, map_zero' := add_zero 0,
        map_add' := fun x y ↦ add_add_add_comm x y x y } := rfl

@[simp]
theorem twoNsmulHom_apply {G : Type*} [AddCommGroup G] (x : G) :
    twoNsmulHom G x = x + x := rfl

/-- Compatibility of `twoNsmulHom` with scalar multiplication by `2 : ℕ`. -/
theorem twoNsmulHom_eq_two_nsmul {G : Type*} [AddCommGroup G] (x : G) :
    twoNsmulHom G x = 2 • x := (two_nsmul x).symm

/-- The `2`-torsion subgroup `G[2] = ker(x ↦ x + x)` of an additive commutative group `G`. -/
def twoTorsionSubgroup (G : Type*) [AddCommGroup G] : AddSubgroup G := (twoNsmulHom G).ker

/-- Definitional unfolding of `twoTorsionSubgroup`. -/
theorem twoTorsionSubgroup_def (G : Type*) [AddCommGroup G] :
    twoTorsionSubgroup G = (twoNsmulHom G).ker := rfl

@[simp]
theorem mem_twoTorsionSubgroup_iff {G : Type*} [AddCommGroup G] {x : G} :
    x ∈ twoTorsionSubgroup G ↔ x + x = 0 := Iff.rfl

/-- An element belongs to `twoTorsionSubgroup G` if and only if it equals its negation. -/
theorem mem_twoTorsionSubgroup_iff_eq_neg {G : Type*} [AddCommGroup G] {x : G} :
    x ∈ twoTorsionSubgroup G ↔ x = -x := add_eq_zero_iff_eq_neg

/-- The doubling image subgroup `2G = range(x ↦ x + x)` of an additive commutative group `G`. -/
def doublingImageSubgroup (G : Type*) [AddCommGroup G] : AddSubgroup G := (twoNsmulHom G).range

/-- Definitional unfolding of `doublingImageSubgroup`. -/
theorem doublingImageSubgroup_def (G : Type*) [AddCommGroup G] :
    doublingImageSubgroup G = (twoNsmulHom G).range := rfl

@[simp]
theorem mem_doublingImageSubgroup_iff {G : Type*} [AddCommGroup G] {y : G} :
    y ∈ doublingImageSubgroup G ↔ ∃ x : G, x + x = y := Iff.rfl

/-- Every doubled element `twoNsmulHom G x` belongs to `doublingImageSubgroup G`. -/
theorem twoNsmulHom_mem_doublingImageSubgroup {G : Type*} [AddCommGroup G] (x : G) :
    twoNsmulHom G x ∈ doublingImageSubgroup G := ⟨x, rfl⟩

/-- First Isomorphism additive equivalence `(G ⧸ G[2]) ≃+ 2G` induced by `twoNsmulHom G`. -/
noncomputable def quotientTwoTorsionEquivDoublingImage (G : Type*) [AddCommGroup G] :
    G ⧸ twoTorsionSubgroup G ≃+ doublingImageSubgroup G :=
  QuotientAddGroup.quotientKerEquivRange (twoNsmulHom G)

/-- Definitional unfolding of `quotientTwoTorsionEquivDoublingImage`. -/
theorem quotientTwoTorsionEquivDoublingImage_def (G : Type*) [AddCommGroup G] :
    quotientTwoTorsionEquivDoublingImage G =
      QuotientAddGroup.quotientKerEquivRange (twoNsmulHom G) := rfl

@[simp]
theorem coe_quotientTwoTorsionEquivDoublingImage_mk {G : Type*} [AddCommGroup G] (x : G) :
    (quotientTwoTorsionEquivDoublingImage G (QuotientAddGroup.mk x) : G) = x + x := rfl

/-- An additive equivalence `G ≃+ H` restricts to an additive equivalence `G[2] ≃+ H[2]`. -/
def twoTorsionCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    twoTorsionSubgroup G ≃+ twoTorsionSubgroup H where
  toFun x := ⟨e x.1, by
    rw [mem_twoTorsionSubgroup_iff, ← map_add, mem_twoTorsionSubgroup_iff.mp x.2, map_zero]⟩
  invFun y := ⟨e.symm y.1, by
    rw [mem_twoTorsionSubgroup_iff, ← map_add, mem_twoTorsionSubgroup_iff.mp y.2, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (map_add e x₁.1 x₂.1)

/-- Definitional unfolding of `twoTorsionCongr`. -/
theorem twoTorsionCongr_def {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    (twoTorsionCongr e : twoTorsionSubgroup G → twoTorsionSubgroup H) =
      fun x ↦ ⟨e x.1, by
        rw [mem_twoTorsionSubgroup_iff, ← map_add,
          mem_twoTorsionSubgroup_iff.mp x.2, map_zero]⟩ := rfl

@[simp]
theorem coe_twoTorsionCongr_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (x : twoTorsionSubgroup G) : (twoTorsionCongr e x : H) = e x := rfl

/-- Invariance of `Nat.card (twoTorsionSubgroup G)` under additive equivalence. -/
theorem natCard_twoTorsionSubgroup_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : Nat.card (twoTorsionSubgroup G) = Nat.card (twoTorsionSubgroup H) :=
  Nat.card_congr (twoTorsionCongr e).toEquiv

/-- An additive equivalence `G ≃+ H` restricts to an additive equivalence `2G ≃+ 2H`. -/
def doublingImageCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    doublingImageSubgroup G ≃+ doublingImageSubgroup H where
  toFun y := ⟨e y.1, by
    rcases mem_doublingImageSubgroup_iff.mp y.2 with ⟨x, hx⟩
    exact ⟨e x, (map_add e x x).symm.trans (congrArg e hx)⟩⟩
  invFun z := ⟨e.symm z.1, by
    rcases mem_doublingImageSubgroup_iff.mp z.2 with ⟨w, hw⟩
    exact ⟨e.symm w, (map_add e.symm w w).symm.trans (congrArg e.symm hw)⟩⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv z := Subtype.ext (e.apply_symm_apply z.1)
  map_add' y₁ y₂ := Subtype.ext (map_add e y₁.1 y₂.1)

/-- Definitional unfolding of `doublingImageCongr`. -/
theorem doublingImageCongr_def {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    (doublingImageCongr e : doublingImageSubgroup G → doublingImageSubgroup H) =
      fun y ↦ ⟨e y.1, by
        rcases mem_doublingImageSubgroup_iff.mp y.2 with ⟨x, hx⟩
        exact ⟨e x, (map_add e x x).symm.trans (congrArg e hx)⟩⟩ := rfl

@[simp]
theorem coe_doublingImageCongr_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (y : doublingImageSubgroup G) : (doublingImageCongr e y : H) = e y := rfl

/-- Invariance of `Nat.card (doublingImageSubgroup G)` under additive equivalence. -/
theorem natCard_doublingImageSubgroup_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : Nat.card (doublingImageSubgroup G) = Nat.card (doublingImageSubgroup H) :=
  Nat.card_congr (doublingImageCongr e).toEquiv

/-- **First Isomorphism Cardinality Law for Doubling**: `|G| = |G[2]| * |2G|`. -/
theorem card_eq_natCard_twoTorsion_mul_doublingImage (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype.card G = Nat.card (twoTorsionSubgroup G) * Nat.card (doublingImageSubgroup G) := by
  rw [← Nat.card_eq_fintype_card,
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (twoTorsionSubgroup G), mul_comm]
  exact congrArg (Nat.card (twoTorsionSubgroup G) * ·)
    (Nat.card_congr (quotientTwoTorsionEquivDoublingImage G).toEquiv)

/-- In any finite additive commutative group, `twoTorsionSubgroup G` has positive cardinality. -/
theorem natCard_twoTorsionSubgroup_pos (G : Type*) [AddCommGroup G] [Finite G] :
    0 < Nat.card (twoTorsionSubgroup G) := Nat.card_pos

/-- In any finite additive commutative group, `doublingImageSubgroup G` has positive cardinality. -/
theorem natCard_doublingImageSubgroup_pos (G : Type*) [AddCommGroup G] [Finite G] :
    0 < Nat.card (doublingImageSubgroup G) := Nat.card_pos

/-- The order of `twoTorsionSubgroup G` divides `Fintype.card G`. -/
theorem natCard_twoTorsionSubgroup_dvd_card (G : Type*) [AddCommGroup G] [Fintype G] :
    Nat.card (twoTorsionSubgroup G) ∣ Fintype.card G :=
  ⟨Nat.card (doublingImageSubgroup G), card_eq_natCard_twoTorsion_mul_doublingImage G⟩

/-- Exact quotient formula `|2G| = |G| / |G[2]|` for any finite additive commutative group `G`. -/
theorem natCard_doublingImageSubgroup_eq_div (G : Type*) [AddCommGroup G] [Fintype G] :
    Nat.card (doublingImageSubgroup G) = Fintype.card G / Nat.card (twoTorsionSubgroup G) := by
  rw [card_eq_natCard_twoTorsion_mul_doublingImage G,
    Nat.mul_div_right _ (natCard_twoTorsionSubgroup_pos G)]

/-! ### 2. Injectivity of Doubling on `ThreeAPFree` Sets and Universal `2`-Torsion Bound -/

/-- **Injectivity of doubling on every `ThreeAPFree` set**: if `A ⊆ G` is `3`-AP-free, then
`twoNsmulHom G` (`x ↦ x + x`) is injective on `A`. -/
theorem injOn_twoNsmulHom_of_threeAPFree {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : ThreeAPFree A) : Set.InjOn (twoNsmulHom G) A :=
  fun _ ha _ hb hab ↦ hA ha hb ha hab

/-- Every finite `3`-AP-free subset `A : Finset G` has cardinality at most `|2G|`. -/
theorem card_le_natCard_doublingImage_of_threeAPFree {G : Type*} [AddCommGroup G] [Finite G]
    {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    #A ≤ Nat.card (doublingImageSubgroup G) := by
  have hfin : Fintype (doublingImageSubgroup G) := Fintype.ofFinite _
  let f : A → doublingImageSubgroup G :=
    fun a ↦ ⟨twoNsmulHom G a.1, twoNsmulHom_mem_doublingImageSubgroup a.1⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Subtype.ext (injOn_twoNsmulHom_of_threeAPFree hA a.2 b.2 (congrArg Subtype.val hab))
  have hcard : Fintype.card A ≤ Fintype.card (doublingImageSubgroup G) :=
    Fintype.card_le_of_injective f hf_inj
  rw [← Fintype.card_coe, @Nat.card_eq_fintype_card (doublingImageSubgroup G) hfin]
  exact hcard

/-- Product form of the universal `2`-torsion upper bound: `#A * |G[2]| ≤ |G|`. -/
theorem card_mul_natCard_twoTorsion_le_card_of_threeAPFree {G : Type*} [AddCommGroup G]
    [Fintype G] {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    #A * Nat.card (twoTorsionSubgroup G) ≤ Fintype.card G := by
  rw [card_eq_natCard_twoTorsion_mul_doublingImage G, mul_comm (Nat.card (twoTorsionSubgroup G))]
  exact Nat.mul_le_mul_right _ (card_le_natCard_doublingImage_of_threeAPFree hA)

/-- The additive Roth number of `Finset.univ : Finset G` is at most `|2G|`. -/
theorem addRothNumber_univ_le_natCard_doublingImage (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    addRothNumber (Finset.univ : Finset G) ≤ Nat.card (doublingImageSubgroup G) := by
  obtain ⟨A, _, hcard, hA⟩ := addRothNumber_spec (Finset.univ : Finset G)
  exact hcard ▸ card_le_natCard_doublingImage_of_threeAPFree hA

/-- **Universal `2`-torsion upper bound on Roth numbers**:
`addRothNumber (Finset.univ : Finset G) ≤ Fintype.card G / |G[2]|`. -/
theorem addRothNumber_univ_le_card_div_twoTorsion (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    addRothNumber (Finset.univ : Finset G) ≤ Fintype.card G / Nat.card (twoTorsionSubgroup G) :=
  natCard_doublingImageSubgroup_eq_div G ▸ addRothNumber_univ_le_natCard_doublingImage G

/-- In an elementary abelian `2`-group (`∀ g : G, g + g = 0`), `twoTorsionSubgroup G = ⊤`. -/
theorem twoTorsionSubgroup_eq_top_of_forall_add_self_eq_zero {G : Type*} [AddCommGroup G]
    (hG : ∀ g : G, g + g = 0) : twoTorsionSubgroup G = ⊤ := by
  ext g
  simp [hG g]

/-- In an elementary abelian `2`-group (`∀ g : G, g + g = 0`), `doublingImageSubgroup G = ⊥`. -/
theorem doublingImageSubgroup_eq_bot_of_forall_add_self_eq_zero {G : Type*} [AddCommGroup G]
    (hG : ∀ g : G, g + g = 0) : doublingImageSubgroup G = ⊥ := by
  ext y
  rw [mem_doublingImageSubgroup_iff, AddSubgroup.mem_bot]
  exact ⟨fun ⟨x, hx⟩ ↦ hx.symm.trans (hG x), fun hy ↦ ⟨0, (add_zero (0 : G)).trans hy.symm⟩⟩

/-- **Elementary abelian `2`-group collapse**: if `∀ g : G, g + g = 0`, then
`addRothNumber (Finset.univ : Finset G) = 1`. -/
theorem addRothNumber_univ_eq_one_of_forall_add_self_eq_zero {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hG : ∀ g : G, g + g = 0) :
    addRothNumber (Finset.univ : Finset G) = 1 := by
  refine le_antisymm ?_ (by simpa using addRothNumber.mono (subset_univ ({0} : Finset G)))
  calc addRothNumber (Finset.univ : Finset G)
      ≤ Nat.card (doublingImageSubgroup G) := addRothNumber_univ_le_natCard_doublingImage G
    _ = 1 := by simp [doublingImageSubgroup_eq_bot_of_forall_add_self_eq_zero hG]

/-- On `Fin r → ZMod 2`, `addRothNumber (Finset.univ : Finset (Fin r → ZMod 2)) = 1`. -/
theorem addRothNumber_univ_pi_zmod_two (r : ℕ) :
    addRothNumber (Finset.univ : Finset (Fin r → ZMod 2)) = 1 :=
  addRothNumber_univ_eq_one_of_forall_add_self_eq_zero fun g ↦ funext fun i ↦ by
    change g i + g i = 0
    match g i with
    | 0 => rfl
    | 1 => rfl

/-! ### 3. Odd-Order Finite Abelian Groups and `ThreeAPFree` Equivalences -/

/-- In a finite additive commutative group of odd cardinality, `twoTorsionSubgroup G = ⊥`. -/
theorem twoTorsionSubgroup_eq_bot_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : twoTorsionSubgroup G = ⊥ := by
  ext x
  rw [mem_twoTorsionSubgroup_iff, AddSubgroup.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ add_zero (0 : G)⟩
  rcases hodd with ⟨m, hm⟩
  have hcard : Fintype.card G • x = 0 := card_nsmul_eq_zero
  have h2m : (2 * m) • x = 0 := by
    rw [mul_comm 2 m, mul_nsmul' x m 2, two_nsmul, hx, nsmul_zero]
  rwa [hm, add_nsmul, h2m, one_nsmul, zero_add] at hcard

/-- In a finite additive commutative group of odd cardinality, `|G[2]| = 1`. -/
theorem natCard_twoTorsionSubgroup_eq_one_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : Nat.card (twoTorsionSubgroup G) = 1 := by
  simp [twoTorsionSubgroup_eq_bot_of_odd_card hodd]

/-- In a finite additive commutative group of odd cardinality, `|2G| = |G|`. -/
theorem natCard_doublingImageSubgroup_eq_card_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : Nat.card (doublingImageSubgroup G) = Fintype.card G := by
  have hlaw := card_eq_natCard_twoTorsion_mul_doublingImage G
  rw [natCard_twoTorsionSubgroup_eq_one_of_odd_card hodd, one_mul] at hlaw
  exact hlaw.symm

/-- Explicit additive automorphism `x ↦ x + x` on a finite additive commutative group `G` of odd
order, with explicit inverse `y ↦ ((Fintype.card G + 1) / 2) • y`. -/
def twoNsmulAddEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : G ≃+ G where
  toFun := twoNsmulHom G
  invFun y := ((Fintype.card G + 1) / 2) • y
  left_inv x := by
    rcases hodd with ⟨m, hm⟩
    have hmul : ((Fintype.card G + 1) / 2) * 2 = Fintype.card G + 1 := by omega
    calc ((Fintype.card G + 1) / 2) • twoNsmulHom G x
        = (((Fintype.card G + 1) / 2) * 2) • x := by
          rw [twoNsmulHom_eq_two_nsmul, mul_nsmul']
      _ = Fintype.card G • x + 1 • x := by rw [hmul, add_nsmul]
      _ = x := by rw [card_nsmul_eq_zero, one_nsmul, zero_add]
  right_inv y := by
    rcases hodd with ⟨m, hm⟩
    have hmul : 2 * ((Fintype.card G + 1) / 2) = Fintype.card G + 1 := by omega
    calc twoNsmulHom G (((Fintype.card G + 1) / 2) • y)
        = (2 * ((Fintype.card G + 1) / 2)) • y := by
          rw [twoNsmulHom_eq_two_nsmul, mul_nsmul']
      _ = Fintype.card G • y + 1 • y := by rw [hmul, add_nsmul]
      _ = y := by rw [card_nsmul_eq_zero, one_nsmul, zero_add]
  map_add' x y := map_add (twoNsmulHom G) x y

/-- Definitional unfolding of `twoNsmulAddEquiv`. -/
theorem twoNsmulAddEquiv_def {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : (twoNsmulAddEquiv hodd).toAddMonoidHom = twoNsmulHom G := rfl

@[simp]
theorem twoNsmulAddEquiv_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (x : G) : twoNsmulAddEquiv hodd x = x + x := rfl

@[simp]
theorem twoNsmulAddEquiv_symm_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (y : G) :
    (twoNsmulAddEquiv hodd).symm y = ((Fintype.card G + 1) / 2) • y := rfl

/-- Doubling `twoNsmulHom G` is bijective on every odd-order finite additive commutative group. -/
theorem bijective_twoNsmulHom_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : Function.Bijective (twoNsmulHom G) :=
  (twoNsmulAddEquiv hodd).bijective

/-- In any additive commutative group `G`, `ThreeAPFree A` is equivalent to full equality
`x = y ∧ z = y` whenever `x, y, z ∈ A` satisfy `x + z = y + y`. -/
theorem threeAPFree_iff_eq_and_eq {G : Type*} [AddCommGroup G] {A : Set G} :
    ThreeAPFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y ∧ z = y := by
  refine ⟨fun hA x hx y hy z hz hxyz ↦ ?_,
    fun hA x hx y hy z hz hxyz ↦ (hA x hx y hy z hz hxyz).1⟩
  have hxy : x = y := hA hx hy hz hxyz
  exact ⟨hxy, add_left_cancel (hxy ▸ hxyz)⟩

/-- In any additive commutative group `G`, `ThreeAPFree A` is equivalent to `d = 0` for every
`3`-term progression `a, a + d, a + (d + d)` in `A`. -/
theorem threeAPFree_iff_step_eq_zero {G : Type*} [AddCommGroup G] {A : Set G} :
    ThreeAPFree A ↔ ∀ a ∈ A, ∀ d : G, a + d ∈ A → a + (d + d) ∈ A → d = 0 := by
  constructor
  · intro hA a ha d had hadd
    have hrel : a + (a + (d + d)) = (a + d) + (a + d) := by abel
    exact (add_left_cancel ((add_zero a).trans (hA ha had hadd hrel))).symm
  · intro hstep x hx y hy z hz hxyz
    have hd1 : x + (y - x) ∈ A := by rwa [show x + (y - x) = y by abel]
    have hd2 : x + ((y - x) + (y - x)) ∈ A := by
      have heq : x + ((y - x) + (y - x)) = z := by
        calc x + ((y - x) + (y - x)) = (y + y) - x := by abel
          _ = (x + z) - x := by rw [← hxyz]
          _ = z := by abel
      rwa [heq]
    exact (sub_eq_zero.mp (hstep x hx (y - x) hd1 hd2)).symm

/-- In an odd-order finite additive commutative group `G`, `ThreeAPFree A` is also equivalent to the
absence of three pairwise distinct elements `x, y, z ∈ A` satisfying `x + z = y + y`. -/
theorem threeAPFree_iff_no_distinct_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {A : Set G} :
    ThreeAPFree A ↔
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z) := by
  refine ⟨fun hA x hx y hy z hz hxyz hdist ↦ hdist.1 (hA hx hy hz hxyz), ?_⟩
  intro hnodist x hx y hy z hz hxyz
  by_contra hxy
  have hyz : y ≠ z := by
    intro hyz_eq
    subst hyz_eq
    exact hxy (add_right_cancel hxyz)
  have hxz : x ≠ z := by
    intro hxz_eq
    subst hxz_eq
    exact hxy ((bijective_twoNsmulHom_of_odd_card hodd).1 hxyz)
  exact hnodist x hx y hy z hz hxyz ⟨hxy, hyz, hxz⟩

/-- **Odd-order `3`-AP-freeness equivalence package**: when `Odd (Fintype.card G)`, `ThreeAPFree A`
is equivalent to full collapse, step-vanishing, and absence of pairwise distinct solutions. -/
theorem odd_card_threeAPFree_equiv {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (A : Set G) :
    (ThreeAPFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y ∧ z = y) ∧
      (ThreeAPFree A ↔ ∀ a ∈ A, ∀ d : G, a + d ∈ A → a + (d + d) ∈ A → d = 0) ∧
      (ThreeAPFree A ↔
        ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z)) :=
  ⟨threeAPFree_iff_eq_and_eq, threeAPFree_iff_step_eq_zero,
    threeAPFree_iff_no_distinct_of_odd_card hodd⟩

/-- **Characteristic-`2` sharpness (part 1)**: `Set.univ : Set (ZMod 2)` contains no three pairwise
distinct elements `x, y, z` with `x + z = y + y`. -/
theorem no_pairwise_distinct_three_ap_zmod_two :
    ∀ x ∈ (Set.univ : Set (ZMod 2)), ∀ y ∈ (Set.univ : Set (ZMod 2)),
      ∀ z ∈ (Set.univ : Set (ZMod 2)), x + z = y + y → ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z) := by
  rintro x _ y _ z _ _ ⟨hxy, hyz, hxz⟩
  match x, y, z with
  | 0, 0, _ => exact hxy rfl
  | 1, 1, _ => exact hxy rfl
  | 0, 1, 0 => exact hxz rfl
  | 0, 1, 1 => exact hyz rfl
  | 1, 0, 0 => exact hyz rfl
  | 1, 0, 1 => exact hxz rfl

/-- **Characteristic-`2` sharpness (part 2)**: `Set.univ : Set (ZMod 2)` fails `ThreeAPFree`. -/
theorem not_threeAPFree_univ_zmod_two : ¬ ThreeAPFree (Set.univ : Set (ZMod 2)) :=
  fun hA ↦ zero_ne_one (hA (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ 0) rfl)

/-! ### 4. Divisibility-Ordered Cyclic Invariant-Factor Decomposition -/

/-- Reindexing a dependent product of additive commutative groups along `σ : α ≃ β`. -/
private def piReindexAddEquiv {α β : Type*} (σ : α ≃ β) (M : β → Type*)
    [∀ b, AddCommGroup (M b)] : (∀ b : β, M b) ≃+ ∀ a : α, M (σ a) :=
  { Equiv.piCongrLeft' M σ.symm with map_add' := fun _ _ ↦ rfl }

/-- Dropping exponent-`0` (`ZMod 1`) coordinates from a finite product of prime-power cyclic
groups. -/
private def dropZeroExpPiEquiv {ι : Type*} (p e : ι → ℕ) :
    (∀ i : ι, ZMod (p i ^ e i)) ≃+ ∀ j : { i : ι // e i ≠ 0 }, ZMod (p j.1 ^ e j.1) where
  toFun f j := f j.1
  invFun g i := if hi : e i = 0 then 0 else g ⟨i, hi⟩
  left_inv f := funext fun i ↦ by
    by_cases hi : e i = 0
    · simp only [hi, ↓reduceDIte]
      exact (ZMod.subsingleton_iff.mpr (by rw [hi, pow_zero])).elim 0 (f i)
    · simp [hi]
  right_inv g := funext fun j ↦ by simp [j.2]
  map_add' _ _ := rfl

/-- Splitting a finite dependent product over `Fin m` along `S` and `Sᶜ`. -/
private def piSplitFinsetAddEquiv {m : ℕ} (β : Fin m → Type*) [∀ k, AddCommGroup (β k)]
    (S : Finset (Fin m)) :
    (∀ k : Fin m, β k) ≃+
      (∀ k : { x : Fin m // x ∈ Sᶜ }, β k.1) × (∀ k : { x : Fin m // x ∈ S }, β k.1) where
  toFun f := (fun k ↦ f k.1, fun k ↦ f k.1)
  invFun p k := if hk : k ∈ S then p.2 ⟨k, hk⟩ else p.1 ⟨k, mem_compl.mpr hk⟩
  left_inv f := funext fun k ↦ by
    by_cases hk : k ∈ S
    · simp [hk]
    · simp [hk]
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext
    (funext fun k ↦ by
      have hk : k.1 ∉ S := mem_compl.mp k.2
      simp [hk])
    (funext fun k ↦ by simp [k.2])
  map_add' _ _ := rfl

/-- Appending one final `ZMod dLast` coordinate to `∀ i : Fin r, ZMod (d i)` via `Fin.snoc`. -/
private def piSnocZModAddEquiv {r : ℕ} (d : Fin r → ℕ) (dLast : ℕ) :
    ((∀ i : Fin r, ZMod (d i)) × ZMod dLast) ≃+
      ∀ i : Fin (r + 1), ZMod (Fin.snoc (α := fun _ ↦ ℕ) d dLast i) := by
  let fam : Fin (r + 1) → Type := fun i ↦ ZMod (Fin.snoc (α := fun _ ↦ ℕ) d dLast i)
  let eLast : ZMod dLast ≃+ fam (Fin.last r) :=
    (ZMod.ringEquivCongr (by simp [Fin.snoc_last])).toAddEquiv
  let eInit : (∀ i : Fin r, ZMod (d i)) ≃+ ∀ i : Fin r, fam i.castSucc :=
    AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by simp [Fin.snoc_castSucc])).toAddEquiv
  let eSnoc : (fam (Fin.last r) × (∀ i : Fin r, fam i.castSucc)) ≃+ ∀ i : Fin (r + 1), fam i :=
    ({ (Fin.snocEquiv fam).symm with map_add' := fun _ _ ↦ rfl } :
      (∀ i : Fin (r + 1), fam i) ≃+ _).symm
  exact (AddEquiv.prodComm.trans (eLast.prodCongr eInit)).trans eSnoc

/-- Product of pairwise coprime natural numbers dividing `M` also divides `M`. -/
private theorem prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (a : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime a)) {M : ℕ}
    (hdvd : ∀ i ∈ s, a i ∣ M) : (∏ i ∈ s, a i) ∣ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt]
    have hcop_prod : Nat.Coprime (a x) (∏ i ∈ t, a i) :=
      Nat.Coprime.prod_right fun y hy ↦ hcop (fun hxy ↦ hxt (hxy ▸ hy))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd x (mem_insert_self x t))
      (ih (fun i hi ↦ hdvd i (mem_insert_of_mem hi)))

/-- Inductive core for the invariant-factor decomposition. -/
private theorem invariantFactors_of_primePowers :
    ∀ (m : ℕ) (p e : Fin m → ℕ), (∀ k, Nat.Prime (p k)) → (∀ k, 1 ≤ e k) →
      ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
        (∀ i : Fin r, ∀ M : ℕ, (∀ k : Fin m, p k ^ e k ∣ M) → d i ∣ M) ∧
        Nonempty ((∀ k : Fin m, ZMod (p k ^ e k)) ≃+ ∀ i : Fin r, ZMod (d i)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p e hp he
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        ⟨{ toFun := fun _ i ↦ i.elim0, invFun := fun _ k ↦ k.elim0,
           left_inv := fun _ ↦ funext fun k ↦ k.elim0,
           right_inv := fun _ ↦ funext fun i ↦ i.elim0,
           map_add' := fun _ _ ↦ funext fun i ↦ i.elim0 }⟩⟩
    · classical
      let P : Finset ℕ := Finset.univ.image p
      have hP_ne : P.Nonempty := ⟨p ⟨0, hm_pos⟩, mem_image_of_mem p (mem_univ _)⟩
      have hmax : ∀ q : { x : ℕ // x ∈ P },
          ∃ k : Fin m, p k = q.1 ∧ ∀ k' : Fin m, p k' = q.1 → e k' ≤ e k := fun q ↦ by
        rcases mem_image.mp q.2 with ⟨k₀, _, hk₀⟩
        obtain ⟨k_max, hk_mem, hk_max⟩ := Finset.exists_max_image
          (Finset.univ.filter (fun k ↦ p k = q.1)) e ⟨k₀, mem_filter.mpr ⟨mem_univ k₀, hk₀⟩⟩
        exact ⟨k_max, (mem_filter.mp hk_mem).2,
          fun k' hk' ↦ hk_max k' (mem_filter.mpr ⟨mem_univ k', hk'⟩)⟩
      choose idx hidx_p hidx_max using hmax
      have hidx_inj : Function.Injective idx := fun q₁ q₂ hq ↦
        Subtype.ext (by rw [← hidx_p q₁, ← hidx_p q₂, hq])
      let S : Finset (Fin m) := Finset.univ.image idx
      have hS_ne : S.Nonempty :=
        let ⟨q₀, hq₀⟩ := hP_ne
        ⟨idx ⟨q₀, hq₀⟩, mem_image_of_mem idx (mem_univ _)⟩
      let m' : ℕ := Fintype.card { x : Fin m // x ∈ Sᶜ }
      have hm'_lt : m' < m := by
        have hS_pos : 0 < #S := Finset.Nonempty.card_pos hS_ne
        have hsum : #(Sᶜ) + #S = m := by simp
        have hcoe : m' = #(Sᶜ) := Fintype.card_coe (Sᶜ)
        omega
      let a : { x : ℕ // x ∈ P } → ℕ := fun q ↦ p (idx q) ^ e (idx q)
      have ha_gt : ∀ q : { x : ℕ // x ∈ P }, 1 < a q := fun q ↦
        one_lt_pow₀ (hp (idx q)).one_lt (Nat.one_le_iff_ne_zero.mp (he (idx q)))
      have ha_cop : Pairwise (Function.onFun Nat.Coprime a) := fun q₁ q₂ hne ↦ by
        have hp_ne : p (idx q₁) ≠ p (idx q₂) := by
          rw [hidx_p q₁, hidx_p q₂]
          exact fun hval ↦ hne (Subtype.ext hval)
        exact ((Nat.coprime_primes (hp (idx q₁)) (hp (idx q₂))).mpr hp_ne).pow _ _
      let dLast : ℕ := ∏ q : { x : ℕ // x ∈ P }, a q
      have hdLast_gt : 1 < dLast := by
        rcases hP_ne with ⟨q₀, hq₀⟩
        let q₀' : { x : ℕ // x ∈ P } := ⟨q₀, hq₀⟩
        have hpos : 0 < dLast := Finset.prod_pos fun q _ ↦ zero_lt_one.trans (ha_gt q)
        exact lt_of_lt_of_le (ha_gt q₀') (Nat.le_of_dvd hpos (dvd_prod_of_mem a (mem_univ q₀')))
      have hall_dvd : ∀ k : Fin m, p k ^ e k ∣ dLast := fun k ↦ by
        let qk : { x : ℕ // x ∈ P } := ⟨p k, mem_image_of_mem p (mem_univ k)⟩
        have hpow : p k ^ e k ∣ a qk := by
          dsimp only [a]
          rw [hidx_p qk]
          exact Nat.pow_dvd_pow (p k) (hidx_max qk k rfl)
        exact hpow.trans (dvd_prod_of_mem a (mem_univ qk))
      let idxEquivS : { x : ℕ // x ∈ P } ≃ { x : Fin m // x ∈ S } :=
        { toFun := fun q ↦ ⟨idx q, mem_image_of_mem idx (mem_univ q)⟩
          invFun := fun x ↦ Classical.choose (mem_image.mp x.2)
          left_inv := fun q ↦ hidx_inj (Classical.choose_spec (mem_image.mp
            (mem_image_of_mem idx (mem_univ q)))).2
          right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (mem_image.mp x.2)).2 }
      let eS_iso : (∀ k : { x : Fin m // x ∈ S }, ZMod (p k.1 ^ e k.1)) ≃+ ZMod dLast :=
        (piReindexAddEquiv idxEquivS (fun k ↦ ZMod (p k.1 ^ e k.1))).trans
          (ZMod.prodEquivPi a ha_cop).toAddEquiv.symm
      let eSc : Fin m' ≃ { x : Fin m // x ∈ Sᶜ } := (Fintype.equivFin _).symm
      obtain ⟨r', d', hd'_gt, hd'_dvd, hd'_univ, ⟨e_ih⟩⟩ :=
        ih m' hm'_lt (fun j ↦ p (eSc j).1) (fun j ↦ e (eSc j).1)
          (fun j ↦ hp (eSc j).1) (fun j ↦ he (eSc j).1)
      have hd'_last : ∀ i : Fin r', d' i ∣ dLast :=
        fun i ↦ hd'_univ i dLast (fun j ↦ hall_dvd (eSc j).1)
      let d : Fin (r' + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) d' dLast
      refine ⟨r' + 1, d, ?_, ?_, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa [d, Fin.snoc_last] using hdLast_gt
        | cast i => simpa [d, Fin.snoc_castSucc] using hd'_gt i
      · intro i j hij
        induction j using Fin.lastCases with
        | last =>
          induction i using Fin.lastCases with
          | last => simp [d, Fin.snoc_last]
          | cast i => simpa [d, Fin.snoc_castSucc, Fin.snoc_last] using hd'_last i
        | cast j =>
          induction i using Fin.lastCases with
          | last =>
            have hlt : j.val < r' := j.isLt
            have hle : r' ≤ j.val := hij
            omega
          | cast i =>
            simpa [d, Fin.snoc_castSucc] using hd'_dvd i j (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i M hM
        induction i using Fin.lastCases with
        | last =>
          have hdvd_last : dLast ∣ M :=
            prod_dvd_of_pairwise_coprime Finset.univ a ha_cop (fun q _ ↦ hM (idx q))
          simpa [d, Fin.snoc_last] using hdvd_last
        | cast i =>
          simpa [d, Fin.snoc_castSucc] using hd'_univ i M (fun j ↦ hM (eSc j).1)
      · let eSc_pi := piReindexAddEquiv eSc (fun k ↦ ZMod (p k.1 ^ e k.1))
        exact ⟨(piSplitFinsetAddEquiv (fun k ↦ ZMod (p k ^ e k)) S).trans
          (((eSc_pi.trans e_ih).prodCongr eS_iso).trans (piSnocZModAddEquiv d' dLast))⟩

/-- **Canonical Divisibility-Ordered Cyclic Invariant-Factor Decomposition**: every finite additive
commutative group `G` is additively equivalent to a product `∀ i : Fin r, ZMod (d i)` with
`1 < d i` and `d i ∣ d j` for all `i ≤ j`. -/
theorem exists_invariantFactor_piZMod (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃+ ∀ i : Fin r, ZMod (d i)) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let κ := { i : ι // e i ≠ 0 }
  let e₁ : G ≃+ ∀ j : κ, ZMod (p j.1 ^ e j.1) :=
    (e₀.trans (DirectSum.addEquivProd _)).trans (dropZeroExpPiEquiv p e)
  let eqFin : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let e₂ := piReindexAddEquiv eqFin (fun j : κ ↦ ZMod (p j.1 ^ e j.1))
  obtain ⟨r, d, hd_gt, hd_dvd, _, ⟨e₃⟩⟩ :=
    invariantFactors_of_primePowers (Fintype.card κ) (fun k ↦ p (eqFin k).1)
      (fun k ↦ e (eqFin k).1) (fun k ↦ hp (eqFin k).1)
      (fun k ↦ Nat.one_le_iff_ne_zero.mpr (eqFin k).2)
  exact ⟨r, d, hd_gt, hd_dvd, ⟨(e₁.trans e₂).trans e₃⟩⟩

/-- Under an additive equivalence `G ≃+ ∀ i : Fin r, ZMod (d i)`, the group order is `∏ i, d i`. -/
theorem card_eq_prod_of_piZMod {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} {d : Fin r → ℕ} (e : G ≃+ ∀ i : Fin r, ZMod (d i)) :
    Fintype.card G = ∏ i : Fin r, d i := by
  calc Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
    _ = Nat.card (∀ i : Fin r, ZMod (d i)) := Nat.card_congr e.toEquiv
    _ = ∏ i : Fin r, Nat.card (ZMod (d i)) := Nat.card_pi
    _ = ∏ i : Fin r, d i := prod_congr rfl fun i _ ↦ Nat.card_zmod (d i)

/-- If `Odd (Fintype.card G)` and `G ≃+ ∀ i : Fin r, ZMod (d i)`, then every factor `d i` is odd. -/
theorem odd_of_odd_card_piZMod {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {r : ℕ} {d : Fin r → ℕ}
    (e : G ≃+ ∀ i : Fin r, ZMod (d i)) (i : Fin r) : Odd (d i) :=
  Odd.of_dvd_nat hodd (card_eq_prod_of_piZMod e ▸ dvd_prod_of_mem d (mem_univ i))

/-- If `Odd (Fintype.card G)` and `G ≃+ ∀ i : Fin r, ZMod (d i)` with `1 < d i`, then `3 ≤ d i`. -/
theorem three_le_of_odd_card_piZMod {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 < d i)
    (e : G ≃+ ∀ i : Fin r, ZMod (d i)) (i : Fin r) : 3 ≤ d i := by
  have hgt : 1 < d i := hd i
  rcases odd_of_odd_card_piZMod hodd e i with ⟨m, hm⟩
  omega

/-- Combined odd-order invariant-factor package: `Odd (d i)`, `3 ≤ d i`, and `|G| = ∏ i, d i`. -/
theorem odd_card_piZMod_invariants {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 < d i)
    (e : G ≃+ ∀ i : Fin r, ZMod (d i)) :
    (∀ i : Fin r, Odd (d i)) ∧ (∀ i : Fin r, 3 ≤ d i) ∧ Fintype.card G = ∏ i : Fin r, d i :=
  ⟨odd_of_odd_card_piZMod hodd e, three_le_of_odd_card_piZMod hodd hd e, card_eq_prod_of_piZMod e⟩

/-- Cardinality of `twoTorsionSubgroup (ZMod n)` for `1 < n`: `2` if `2 ∣ n` and `1` otherwise. -/
theorem natCard_twoTorsionSubgroup_zmod {n : ℕ} (hn : 1 < n) :
    Nat.card (twoTorsionSubgroup (ZMod n)) = if 2 ∣ n then 2 else 1 := by
  have hne : NeZero n := ⟨(zero_lt_one.trans hn).ne'⟩
  by_cases h2 : 2 ∣ n
  · simp only [h2, ↓reduceIte]
    rcases h2 with ⟨m, rfl⟩
    have hm_lt : m < 2 * m := by omega
    let halfElt : twoTorsionSubgroup (ZMod (2 * m)) :=
      ⟨(m : ZMod (2 * m)), by
        rw [mem_twoTorsionSubgroup_iff, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]⟩
    have hmem_iff : ∀ x : twoTorsionSubgroup (ZMod (2 * m)), x = 0 ∨ x = halfElt := fun x ↦ by
      have hx2 : ((2 * x.1.val : ℕ) : ZMod (2 * m)) = 0 := by
        simpa [two_mul, ZMod.natCast_zmod_val] using mem_twoTorsionSubgroup_iff.mp x.2
      rcases (ZMod.natCast_eq_zero_iff _ _).mp hx2 with ⟨k, hk⟩
      have hlt : x.1.val < 2 * m := ZMod.val_lt x.1
      have hk_le : k < 2 := by nlinarith
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact Or.inl (Subtype.ext ((ZMod.val_eq_zero x.1).mp (by nlinarith)))
      · have hk1 : k = 1 := by omega
        subst hk1
        have hval_m : x.1.val = m := by linarith
        exact Or.inr (Subtype.ext
          ((ZMod.natCast_zmod_val x.1).symm.trans (congrArg Nat.cast hval_m)))
    have hhalf_ne : (0 : twoTorsionSubgroup (ZMod (2 * m))) ≠ halfElt := fun heq ↦ by
      have hval : (0 : ZMod (2 * m)).val = (m : ZMod (2 * m)).val :=
        congrArg (fun z : twoTorsionSubgroup (ZMod (2 * m)) ↦ z.1.val) heq
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hm_lt] at hval
      omega
    let eqBool : Bool ≃ twoTorsionSubgroup (ZMod (2 * m)) :=
      { toFun := fun b ↦ if b then halfElt else 0, invFun := fun x ↦ decide (x = halfElt)
        left_inv := fun b ↦ by cases b with | false => simp [hhalf_ne] | true => simp
        right_inv := fun x ↦ by
          rcases hmem_iff x with rfl | rfl
          · simp [hhalf_ne]
          · simp }
    simpa using (Nat.card_congr eqBool).symm
  · simp only [h2, ↓reduceIte]
    have hodd_n : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    exact natCard_twoTorsionSubgroup_eq_one_of_odd_card (by rwa [ZMod.card n])

/-- Cardinality of `doublingImageSubgroup (ZMod n)` for `1 < n`: `n / 2` if `2 ∣ n`, else `n`. -/
theorem natCard_doublingImageSubgroup_zmod {n : ℕ} (hn : 1 < n) :
    Nat.card (doublingImageSubgroup (ZMod n)) = if 2 ∣ n then n / 2 else n := by
  have hne : NeZero n := ⟨(zero_lt_one.trans hn).ne'⟩
  have hlaw := card_eq_natCard_twoTorsion_mul_doublingImage (ZMod n)
  rw [ZMod.card n, natCard_twoTorsionSubgroup_zmod hn] at hlaw
  by_cases h2 : 2 ∣ n
  · simp only [h2, ↓reduceIte] at hlaw ⊢
    omega
  · simp only [h2, ↓reduceIte] at hlaw ⊢
    omega

/-- Componentwise additive equivalence for `twoTorsionSubgroup` across a dependent product. -/
private def twoTorsionPiEquiv {ι : Type*} (α : ι → Type*) [∀ i, AddCommGroup (α i)] :
    twoTorsionSubgroup (∀ i : ι, α i) ≃+ ∀ i : ι, twoTorsionSubgroup (α i) where
  toFun f i := ⟨f.1 i, congr_fun (mem_twoTorsionSubgroup_iff.mp f.2) i⟩
  invFun g := ⟨fun i ↦ (g i).1,
    mem_twoTorsionSubgroup_iff.mpr (funext fun i ↦ mem_twoTorsionSubgroup_iff.mp (g i).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Componentwise additive equivalence for `doublingImageSubgroup` across a dependent product. -/
private noncomputable def doublingImagePiEquiv {ι : Type*} (α : ι → Type*)
    [∀ i, AddCommGroup (α i)] :
    doublingImageSubgroup (∀ i : ι, α i) ≃+ ∀ i : ι, doublingImageSubgroup (α i) where
  toFun g i := ⟨g.1 i,
    let ⟨f, hf⟩ := mem_doublingImageSubgroup_iff.mp g.2
    ⟨f i, congr_fun hf i⟩⟩
  invFun h := ⟨fun i ↦ (h i).1,
    ⟨fun i ↦ Classical.choose (mem_doublingImageSubgroup_iff.mp (h i).2),
      funext fun i ↦ Classical.choose_spec (mem_doublingImageSubgroup_iff.mp (h i).2)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Exact `2`-torsion cardinality under `G ≃+ ∀ i : Fin r, ZMod (d i)` (`∀ i, 1 < d i`):
`Nat.card (twoTorsionSubgroup G) = 2 ^ #{i : Fin r | 2 ∣ d i}`. -/
theorem natCard_twoTorsionSubgroup_eq_two_pow_of_piZMod {G : Type*} [AddCommGroup G]
    {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 < d i) (e : G ≃+ ∀ i : Fin r, ZMod (d i)) :
    Nat.card (twoTorsionSubgroup G) = 2 ^ #{i : Fin r | 2 ∣ d i} := by
  calc Nat.card (twoTorsionSubgroup G)
      = Nat.card (∀ i : Fin r, twoTorsionSubgroup (ZMod (d i))) :=
        (natCard_twoTorsionSubgroup_congr e).trans
          (Nat.card_congr (twoTorsionPiEquiv (fun i : Fin r ↦ ZMod (d i))).toEquiv)
    _ = ∏ i : Fin r, (if 2 ∣ d i then 2 else 1) :=
        Nat.card_pi.trans (prod_congr rfl fun i _ ↦ natCard_twoTorsionSubgroup_zmod (hd i))
    _ = 2 ^ #{i : Fin r | 2 ∣ d i} := by simp [Finset.prod_ite]

/-- Exact doubling-image cardinality under `G ≃+ ∀ i : Fin r, ZMod (d i)` (`∀ i, 1 < d i`):
`Nat.card (doublingImageSubgroup G) = ∏ i : Fin r, (if 2 ∣ d i then d i / 2 else d i)`. -/
theorem natCard_doublingImageSubgroup_eq_prod_of_piZMod {G : Type*} [AddCommGroup G]
    {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 < d i) (e : G ≃+ ∀ i : Fin r, ZMod (d i)) :
    Nat.card (doublingImageSubgroup G) = ∏ i : Fin r, (if 2 ∣ d i then d i / 2 else d i) := by
  calc Nat.card (doublingImageSubgroup G)
      = Nat.card (∀ i : Fin r, doublingImageSubgroup (ZMod (d i))) :=
        (natCard_doublingImageSubgroup_congr e).trans
          (Nat.card_congr (doublingImagePiEquiv (fun i : Fin r ↦ ZMod (d i))).toEquiv)
    _ = ∏ i : Fin r, (if 2 ∣ d i then d i / 2 else d i) :=
        Nat.card_pi.trans (prod_congr rfl fun i _ ↦ natCard_doublingImageSubgroup_zmod (hd i))

/-! ### 5. Transfer of Behrend `3`-AP-Free Sets via Invariant Factors -/

/-- Carry-free embedding of `Finset.range ((d + 1) / 2)` into `ZMod d`. -/
theorem rothNumberNat_half_le_addRothNumber_zmod (d : ℕ) [NeZero d] :
    rothNumberNat ((d + 1) / 2) ≤ addRothNumber (Finset.univ : Finset (ZMod d)) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  obtain ⟨S, hS_range, hS_card, hS_ap⟩ := rothNumberNat_spec ((d + 1) / 2)
  let T : Finset (ZMod d) := S.image (Nat.cast : ℕ → ZMod d)
  have hlt_d : ∀ x ∈ S, x < d := fun x hx ↦ by
    have hx_lt : x < (d + 1) / 2 := mem_range.mp (hS_range hx)
    omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod d) (S : Set ℕ) := fun x hx y hy hxy ↦ by
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (hlt_d x hx), ZMod.val_natCast_of_lt (hlt_d y hy)] at hval
  have hT_ap : ThreeAPFree (T : Set (ZMod d)) := by
    intro x hx y hy z hz hxyz
    rw [coe_image] at hx hy hz
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    rcases hz with ⟨c, hc, rfl⟩
    have ha_lt : a < (d + 1) / 2 := mem_range.mp (hS_range ha)
    have hb_lt : b < (d + 1) / 2 := mem_range.mp (hS_range hb)
    have hc_lt : c < (d + 1) / 2 := mem_range.mp (hS_range hc)
    have hac_lt : a + c < d := by omega
    have hbb_lt : b + b < d := by omega
    have hval := congrArg ZMod.val
      (show ((a + c : ℕ) : ZMod d) = ((b + b : ℕ) : ZMod d) by simpa [Nat.cast_add] using hxyz)
    rw [ZMod.val_natCast_of_lt hac_lt, ZMod.val_natCast_of_lt hbb_lt] at hval
    rw [hS_ap ha hb hc hval]
  rw [← hS_card, ← card_image_of_injOn hinj]
  exact hT_ap.le_addRothNumber (subset_univ T)

/-- Supermultiplicativity of `addRothNumber Finset.univ` across finite products. -/
theorem prod_addRothNumber_univ_le_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, AddCommMonoid (α i)] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    ∏ i : ι, addRothNumber (Finset.univ : Finset (α i)) ≤
      addRothNumber (Finset.univ : Finset (∀ i : ι, α i)) := by
  choose t _ ht_card ht_ap using fun i : ι ↦ addRothNumber_spec (Finset.univ : Finset (α i))
  let T : Finset (∀ i : ι, α i) := Fintype.piFinset t
  have hT_ap : ThreeAPFree (T : Set (∀ i : ι, α i)) :=
    Fintype.coe_piFinset t ▸ threeAPFree_pi ht_ap
  have hcard : #T = ∏ i : ι, addRothNumber (Finset.univ : Finset (α i)) :=
    (Fintype.card_piFinset t).trans (prod_congr rfl fun i _ ↦ ht_card i)
  exact hcard ▸ hT_ap.le_addRothNumber (subset_univ T)

/-- One-way monotonicity of `addRothNumber Finset.univ` along an additive equivalence. -/
private theorem addRothNumber_univ_le_of_addEquiv {A B : Type*} [AddCommMonoid A]
    [AddCommMonoid B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : A ≃+ B) :
    addRothNumber (Finset.univ : Finset A) ≤ addRothNumber (Finset.univ : Finset B) := by
  obtain ⟨S, _, hS_card, hS_ap⟩ := addRothNumber_spec (Finset.univ : Finset A)
  let T : Finset B := S.map f.toEmbedding
  have hT_ap : ThreeAPFree (T : Set B) := by
    intro x hx y hy z hz hxyz
    rw [coe_map] at hx hy hz
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    rcases hz with ⟨c, hc, rfl⟩
    exact congrArg f (hS_ap ha hb hc (f.injective (by simpa [map_add] using hxyz)))
  rw [← hS_card, ← card_map f.toEmbedding]
  exact hT_ap.le_addRothNumber (subset_univ T)

/-- Invariance of `addRothNumber Finset.univ` along an additive equivalence `G ≃+ H`. -/
theorem addRothNumber_univ_congr {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : G ≃+ H) :
    addRothNumber (Finset.univ : Finset G) = addRothNumber (Finset.univ : Finset H) :=
  le_antisymm (addRothNumber_univ_le_of_addEquiv e) (addRothNumber_univ_le_of_addEquiv e.symm)

/-- Product of `rothNumberNat ((d i + 1) / 2)` lower-bounds `addRothNumber Finset.univ`. -/
theorem prod_rothNumberNat_le_addRothNumber_of_piZMod {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 < d i)
    (e : G ≃+ ∀ i : Fin r, ZMod (d i)) :
    ∏ i : Fin r, rothNumberNat ((d i + 1) / 2) ≤ addRothNumber (Finset.univ : Finset G) := by
  have hne : ∀ i : Fin r, NeZero (d i) := fun i ↦ ⟨(zero_lt_one.trans (hd i)).ne'⟩
  calc ∏ i : Fin r, rothNumberNat ((d i + 1) / 2)
      ≤ ∏ i : Fin r, addRothNumber (Finset.univ : Finset (ZMod (d i))) :=
        Finset.prod_le_prod fun i _ ↦ rothNumberNat_half_le_addRothNumber_zmod (d i)
    _ ≤ addRothNumber (Finset.univ : Finset (∀ i : Fin r, ZMod (d i))) :=
        prod_addRothNumber_univ_le_pi (fun i : Fin r ↦ ZMod (d i))
    _ = addRothNumber (Finset.univ : Finset G) := addRothNumber_univ_congr e.symm

/-- Upgraded exponential helper: `(4 / 3) * exp (-2 * x) < exp (2 - ⌈x⌉₊) / ⌈x⌉₊` for `x > 0`. -/
private theorem four_thirds_mul_exp_neg_two_lt {x : ℝ} (hx : 0 < x) :
    (4 / 3 : ℝ) * Real.exp (-2 * x) < Real.exp (2 - ⌈x⌉₊) / ⌈x⌉₊ := by
  have hceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hceil_pos : (0 : ℝ) < (⌈x⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hx)
  have hexp_mono : Real.exp (1 - x) ≤ Real.exp (2 - (⌈x⌉₊ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hquad : (4 / 3 : ℝ) * (x + 1) ≤ Real.exp (x + 1) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x + 1)
    nlinarith
  have hstep1 : (4 / 3 : ℝ) * Real.exp (-2 * x) ≤ Real.exp (1 - x) / (x + 1) := by
    rw [le_div_iff₀ (by positivity : 0 < x + 1)]
    calc (4 / 3 : ℝ) * Real.exp (-2 * x) * (x + 1)
        = ((4 / 3 : ℝ) * (x + 1)) * Real.exp (-2 * x) := by ring
      _ ≤ Real.exp (x + 1) * Real.exp (-2 * x) :=
          mul_le_mul_of_nonneg_right hquad (Real.exp_nonneg _)
      _ = Real.exp ((x + 1) + (-2 * x)) := (Real.exp_add _ _).symm
      _ = Real.exp (1 - x) := by ring_nf
  exact (hstep1.trans (div_le_div_of_nonneg_right hexp_mono (by positivity))).trans_lt
    (div_lt_div_of_pos_left (Real.exp_pos _) hceil_pos hceil_lt)

/-- Strengthened large-`N` Behrend lower bound: for `4096 ≤ N`,
`(4 / 3) * N * exp (-4 * √(log N)) < rothNumberNat N`. -/
private theorem four_thirds_roth_lower_bound {N : ℕ} (hN : 4096 ≤ N) :
    (4 / 3 : ℝ) * (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) < rothNumberNat N := by
  let n := Behrend.nValue N
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Behrend.nValue_pos (by omega))
  have hd : 0 < Behrend.dValue N := Behrend.dValue_pos (by omega)
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₂ : 2 < n := Behrend.three_le_nValue (by omega)
  have hpow_le : (2 * Behrend.dValue N - 1) ^ n ≤ N := Behrend.le_N (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hrhs_eq : ((N : ℝ) ^ (Behrend.nValue N : ℝ)⁻¹ / Real.exp 1) ^ (n - 2) / n =
      (N : ℝ) * ((N : ℝ) ^ (-(2 / (n : ℝ))) * (Real.exp (2 - (n : ℝ)) / (n : ℝ))) := by
    rw [← Real.rpow_natCast, Real.div_rpow (Real.rpow_nonneg hN₀.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul hN₀.le, inv_mul_eq_div, Nat.cast_sub hn₂.le, Nat.cast_two,
      same_sub_div hn.ne', Real.exp_one_rpow, div_div, Real.rpow_sub hN₀, Real.rpow_one,
      div_div, div_eq_mul_inv, mul_inv, mul_inv, ← Real.exp_neg,
      ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub, ← div_eq_mul_inv]
  have hlhs_eq : (4 / 3 : ℝ) * (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) =
      (N : ℝ) * (Real.exp (-2 * Real.sqrt (Real.log N)) *
        ((4 / 3 : ℝ) * Real.exp (-2 * Real.sqrt (Real.log N)))) := by
    have hexp_add : Real.exp (-4 * Real.sqrt (Real.log N)) =
        Real.exp (-2 * Real.sqrt (Real.log N)) * Real.exp (-2 * Real.sqrt (Real.log N)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp_add]
    ring
  have hbase : (4 / 3 : ℝ) * (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤
      ((N : ℝ) ^ (Behrend.nValue N : ℝ)⁻¹ / Real.exp 1) ^ (n - 2) / n := by
    rw [hlhs_eq, hrhs_eq]
    refine mul_le_mul_of_nonneg_left ?_ hN₀.le
    have hfirst : Real.exp (-2 * Real.sqrt (Real.log N)) ≤ (N : ℝ) ^ (-(2 / (n : ℝ))) := by
      rw [← Real.le_log_iff_exp_le (Real.rpow_pos_of_pos hN₀ _), Real.log_rpow hN₀]
      have hceil : Real.sqrt (Real.log (N : ℝ)) ≤ (n : ℝ) := Nat.le_ceil _
      have hsq := Real.mul_self_sqrt hlog_pos.le
      have hdiv : 2 * Real.log (N : ℝ) / (n : ℝ) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
        rw [div_le_iff₀ hn]
        nlinarith
      have heq_neg : -(2 / (n : ℝ)) * Real.log (N : ℝ) = -(2 * Real.log (N : ℝ) / (n : ℝ)) := by
        ring
      linarith
    exact mul_le_mul hfirst (four_thirds_mul_exp_neg_two_lt hsqrt_pos).le
      (by positivity) (by positivity)
  have hstrict : ((N : ℝ) ^ (Behrend.nValue N : ℝ)⁻¹ / Real.exp 1) ^ (n - 2) / n <
      ((Behrend.dValue N : ℝ) ^ (n - 2)) / n :=
    div_lt_div_of_pos_right (pow_lt_pow_left₀ (Behrend.bound hN)
      (div_nonneg (Real.rpow_nonneg hN₀.le _) (Real.exp_pos _).le) (tsub_pos_of_lt hn₂).ne') hn
  exact (hbase.trans_lt hstrict).trans_le
    ((Behrend.bound_aux hd.ne' hn₂.le).trans (by exact_mod_cast rothNumberNat.mono hpow_le))

/-- Single-factor Behrend inequality covering both even and odd invariant factors `d > 1`. -/
private theorem two_thirds_doublingFactor_behrend_le {d : ℕ} (hd : 1 < d) :
    (2 / 3 : ℝ) * ((if 2 ∣ d then d / 2 else d : ℕ) : ℝ) *
        Real.exp (-4 * Real.sqrt (Real.log ((if 2 ∣ d then d / 2 else d : ℕ) : ℝ))) ≤
      (rothNumberNat ((d + 1) / 2) : ℝ) := by
  by_cases h2 : 2 ∣ d
  · simp only [h2, ↓reduceIte]
    rcases h2 with ⟨k, rfl⟩
    rw [show (2 * k + 1) / 2 = 2 * k / 2 by omega]
    have hbeh := Behrend.roth_lower_bound (N := 2 * k / 2)
    have hnn : 0 ≤ ((2 * k / 2 : ℕ) : ℝ) *
        Real.exp (-4 * Real.sqrt (Real.log ((2 * k / 2 : ℕ) : ℝ))) := by positivity
    linarith
  · simp only [h2, ↓reduceIte]
    set N : ℕ := (d + 1) / 2
    have hN_pos : 1 ≤ N := by omega
    by_cases hN_large : 4096 ≤ N
    · have hd_lt_twoN : (d : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : d < 2 * N)
      have hN_le_d : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : N ≤ d)
      have hexp_mono : Real.exp (-4 * Real.sqrt (Real.log (d : ℝ))) ≤
          Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) := by
        have hsqrt_le := Real.sqrt_le_sqrt (Real.log_le_log (by positivity) hN_le_d)
        exact Real.exp_le_exp.mpr (by linarith)
      calc (2 / 3 : ℝ) * (d : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (d : ℝ)))
          ≤ (4 / 3 : ℝ) * (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (d : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
        _ ≤ (4 / 3 : ℝ) * (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_mono (by positivity)
        _ ≤ (rothNumberNat N : ℝ) := (four_thirds_roth_lower_bound hN_large).le
    · have hd_le : (d : ℝ) ≤ 8191 := by exact_mod_cast (by omega : d ≤ 8191)
      have hd_lt_exp16 : (d : ℝ) < Real.exp 16 := by
        have he4 : (13 : ℝ) ≤ Real.exp 4 := by
          have hq := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 4)
          linarith [show (13 : ℝ) = 1 + 4 + 4 ^ 2 / 2 by norm_num]
        have he16 : Real.exp 4 ^ 4 = Real.exp 16 := by
          rw [← Real.exp_nat_mul]
          norm_num
        have hpow : (13 : ℝ) ^ 4 ≤ Real.exp 16 := he16 ▸ pow_le_pow_left₀ (by positivity) he4 4
        linarith [show (8191 : ℝ) < (13 : ℝ) ^ 4 by norm_num]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hlog_lt : Real.log (d : ℝ) ≤ 16 := ((Real.log_lt_iff_lt_exp hd_pos).mpr hd_lt_exp16).le
      have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd.le)
      have hsqrt_le : Real.sqrt (Real.log (d : ℝ)) ≤ 4 := by
        have hs := Real.sqrt_le_sqrt hlog_lt
        rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)] at hs
      have hlog_np : Real.log (d : ℝ) + (-4 * Real.sqrt (Real.log (d : ℝ))) ≤ 0 := by
        nlinarith [Real.mul_self_sqrt hlog_nn, Real.sqrt_nonneg (Real.log (d : ℝ))]
      have hprod_le_one : (d : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (d : ℝ))) ≤ 1 := by
        rw [show (d : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (d : ℝ))) =
          Real.exp (Real.log (d : ℝ) + (-4 * Real.sqrt (Real.log (d : ℝ)))) by
          rw [Real.exp_add, Real.exp_log hd_pos]]
        exact Real.exp_le_one_iff.mpr hlog_np
      have hr1 : rothNumberNat 1 = 1 := by decide
      have hroth_ge_one : (1 : ℝ) ≤ (rothNumberNat N : ℝ) := by
        exact_mod_cast (hr1 ▸ rothNumberNat.monotone hN_pos : 1 ≤ rothNumberNat N)
      linarith

/-- Cauchy–Schwarz aggregation of Behrend factors across `Fin r`. -/
private theorem prod_two_thirds_behrend_factors_ge {r : ℕ} (m : Fin r → ℕ)
    (hm : ∀ i : Fin r, 1 ≤ m i) :
    ((2 / 3 : ℝ) ^ r) * ((∏ i : Fin r, m i : ℕ) : ℝ) *
        Real.exp (-4 * Real.sqrt (r : ℝ) * Real.sqrt (Real.log ((∏ i : Fin r, m i : ℕ) : ℝ))) ≤
      ∏ i : Fin r, ((2 / 3 : ℝ) * (m i : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m i : ℝ)))) := by
  have hm_pos : ∀ i : Fin r, (0 : ℝ) < (m i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hm i)
  have hlog_nn : ∀ i : Fin r, 0 ≤ Real.log (m i : ℝ) :=
    fun i ↦ Real.log_nonneg (by exact_mod_cast hm i)
  have hsum_log : ∑ i : Fin r, Real.log (m i : ℝ) = Real.log ((∏ i : Fin r, m i : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ ↦ (hm_pos i).ne')]
  have hcs : ∑ i : Fin r, Real.sqrt (Real.log (m i : ℝ)) ≤
      Real.sqrt (r : ℝ) * Real.sqrt (Real.log ((∏ i : Fin r, m i : ℕ) : ℝ)) := by
    simpa [hsum_log] using Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin r))
      (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ Real.log (m i : ℝ)) (fun _ ↦ zero_le_one) hlog_nn
  have hexp_le : Real.exp (-4 * Real.sqrt (r : ℝ) *
        Real.sqrt (Real.log ((∏ i : Fin r, m i : ℕ) : ℝ))) ≤
      Real.exp (∑ i : Fin r, (-4 * Real.sqrt (Real.log (m i : ℝ)))) := by
    rw [← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Nat.cast_prod, ← Real.exp_sum]
  exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- **Behrend lower bound for arbitrary finite abelian groups via invariant factors**: for any
`G ≃+ ∀ i : Fin r, ZMod (d i)` (`∀ i, 1 < d i`), both the discrete product bound and the explicit
subexponential lower bound in terms of `|2G| = Nat.card (doublingImageSubgroup G)` hold. -/
theorem general_group_behrend_lower_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 < d i)
    (e : G ≃+ ∀ i : Fin r, ZMod (d i)) :
    ∏ i : Fin r, rothNumberNat ((d i + 1) / 2) ≤ addRothNumber (Finset.univ : Finset G) ∧
      ((2 / 3 : ℝ) ^ r) * (Nat.card (doublingImageSubgroup G) : ℝ) *
          Real.exp (-4 * Real.sqrt (r : ℝ) *
            Real.sqrt (Real.log (Nat.card (doublingImageSubgroup G) : ℝ))) ≤
        (addRothNumber (Finset.univ : Finset G) : ℝ) := by
  have hprod_nat := prod_rothNumberNat_le_addRothNumber_of_piZMod hd e
  refine ⟨hprod_nat, ?_⟩
  let m : Fin r → ℕ := fun i ↦ if 2 ∣ d i then d i / 2 else d i
  have hm_pos : ∀ i : Fin r, 1 ≤ m i := fun i ↦ by
    have hdi := hd i
    by_cases h2 : 2 ∣ d i
    · simp only [m, h2, ↓reduceIte]
      omega
    · simp only [m, h2, ↓reduceIte]
      omega
  rw [natCard_doublingImageSubgroup_eq_prod_of_piZMod hd e]
  calc ((2 / 3 : ℝ) ^ r) * ((∏ i : Fin r, m i : ℕ) : ℝ) *
          Real.exp (-4 * Real.sqrt (r : ℝ) * Real.sqrt (Real.log ((∏ i : Fin r, m i : ℕ) : ℝ)))
      ≤ ∏ i : Fin r, ((2 / 3 : ℝ) * (m i : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (m i : ℝ)))) :=
        prod_two_thirds_behrend_factors_ge m hm_pos
    _ ≤ ∏ i : Fin r, (rothNumberNat ((d i + 1) / 2) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          (fun i _ ↦ two_thirds_doublingFactor_behrend_le (hd i))
    _ = ((∏ i : Fin r, rothNumberNat ((d i + 1) / 2) : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
    _ ≤ (addRothNumber (Finset.univ : Finset G) : ℝ) := by exact_mod_cast hprod_nat

/-- **Behrend lower bound for odd-order finite abelian groups via invariant factors**: when
`Odd (Fintype.card G)` and `G ≃+ ∀ i : Fin r, ZMod (d i)` (`∀ i, 1 < d i`), both the product bound
and `((2 / 3) ^ r) * |G| * exp (-4 * √r * √(log |G|)) ≤ addRothNumber univ` hold. -/
theorem odd_group_behrend_lower_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hodd : Odd (Fintype.card G)) {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ i, 1 < d i) (e : G ≃+ ∀ i : Fin r, ZMod (d i)) :
    ∏ i : Fin r, rothNumberNat ((d i + 1) / 2) ≤ addRothNumber (Finset.univ : Finset G) ∧
      ((2 / 3 : ℝ) ^ r) * (Fintype.card G : ℝ) *
          Real.exp (-4 * Real.sqrt (r : ℝ) * Real.sqrt (Real.log (Fintype.card G : ℝ))) ≤
        (addRothNumber (Finset.univ : Finset G) : ℝ) := by
  obtain ⟨hprod, hreal⟩ := general_group_behrend_lower_bound hd e
  rw [natCard_doublingImageSubgroup_eq_card_of_odd_card hodd] at hreal
  exact ⟨hprod, hreal⟩

/-- Existence of canonical divisibility-ordered invariant factors realizing the Behrend lower bound
on any finite additive commutative group `G`. -/
theorem exists_invariantFactor_general_behrend_lower_bound (G : Type*) [AddCommGroup G]
    [Fintype G] [DecidableEq G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃+ ∀ i : Fin r, ZMod (d i)) ∧
      ((2 / 3 : ℝ) ^ r) * (Nat.card (doublingImageSubgroup G) : ℝ) *
          Real.exp (-4 * Real.sqrt (r : ℝ) *
            Real.sqrt (Real.log (Nat.card (doublingImageSubgroup G) : ℝ))) ≤
        (addRothNumber (Finset.univ : Finset G) : ℝ) := by
  obtain ⟨r, d, hd, hdvd, ⟨e⟩⟩ := exists_invariantFactor_piZMod G
  exact ⟨r, d, hd, hdvd, ⟨e⟩, (general_group_behrend_lower_bound hd e).2⟩

/-- Existence of canonical divisibility-ordered odd invariant factors realizing the full-group
Behrend lower bound on any odd-order finite additive commutative group `G`. -/
theorem exists_invariantFactor_odd_behrend_lower_bound (G : Type*) [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hodd : Odd (Fintype.card G)) :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃+ ∀ i : Fin r, ZMod (d i)) ∧
      ((2 / 3 : ℝ) ^ r) * (Fintype.card G : ℝ) *
          Real.exp (-4 * Real.sqrt (r : ℝ) * Real.sqrt (Real.log (Fintype.card G : ℝ))) ≤
        (addRothNumber (Finset.univ : Finset G) : ℝ) := by
  obtain ⟨r, d, hd, hdvd, ⟨e⟩⟩ := exists_invariantFactor_piZMod G
  exact ⟨r, d, hd, hdvd, ⟨e⟩, (odd_group_behrend_lower_bound hodd hd e).2⟩

/-! ### 6. Concrete Witnesses and Sharpness Counterexamples -/

/-- Concrete evaluation `addRothNumber (Finset.univ : Finset (ZMod 2)) = 1`. -/
theorem addRothNumber_univ_zmod_two : addRothNumber (Finset.univ : Finset (ZMod 2)) = 1 :=
  addRothNumber_univ_eq_one_of_forall_add_self_eq_zero fun | 0 => rfl | 1 => rfl

/-- On `Fin r → ZMod 2`, the `2`-torsion subgroup has cardinality `2 ^ r`. -/
theorem natCard_twoTorsion_pi_zmod_two (r : ℕ) :
    Nat.card (twoTorsionSubgroup (Fin r → ZMod 2)) = 2 ^ r := by
  simpa using natCard_twoTorsionSubgroup_eq_two_pow_of_piZMod
    (d := fun _ : Fin r ↦ 2) (fun _ ↦ by decide) (AddEquiv.refl _)

/-- On `Fin r → ZMod 2`, the doubling image subgroup has cardinality `1`. -/
theorem natCard_doublingImage_pi_zmod_two (r : ℕ) :
    Nat.card (doublingImageSubgroup (Fin r → ZMod 2)) = 1 := by
  simpa using natCard_doublingImageSubgroup_eq_prod_of_piZMod
    (d := fun _ : Fin r ↦ 2) (fun _ ↦ by decide) (AddEquiv.refl _)

/-- On `ZMod 3`, `Nat.card (twoTorsionSubgroup (ZMod 3)) = 1`. -/
theorem natCard_twoTorsion_zmod_three : Nat.card (twoTorsionSubgroup (ZMod 3)) = 1 := by
  simpa using natCard_twoTorsionSubgroup_zmod (n := 3) (by decide)

/-- On `ZMod 3`, `Nat.card (doublingImageSubgroup (ZMod 3)) = 3`. -/
theorem natCard_doublingImage_zmod_three : Nat.card (doublingImageSubgroup (ZMod 3)) = 3 := by
  simpa using natCard_doublingImageSubgroup_zmod (n := 3) (by decide)

/-- On `ZMod 3`, `addRothNumber univ = 2 < 3 = |ZMod 3| / |ZMod 3[2]|`, witnessing strictness of the
universal `2`-torsion upper bound on nontrivial odd-order groups. -/
theorem addRothNumber_univ_zmod_three : addRothNumber (Finset.univ : Finset (ZMod 3)) = 2 := by
  apply le_antisymm
  · have hlt : addRothNumber (Finset.univ : Finset (ZMod 3)) < 3 :=
      addRothNumber_lt_of_forall_not_threeAPFree fun t ht hAp ↦ by
        have ht_eq : t = Finset.univ :=
          Finset.eq_of_subset_of_card_le (subset_univ t) (by simp [(mem_powersetCard.mp ht).2])
        rw [ht_eq, coe_univ] at hAp
        exact zero_ne_one (hAp (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ 2) (by decide))
    omega
  · have hpair : ThreeAPFree (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)) := by decide
    calc 2 = #({0, 1} : Finset (ZMod 3)) := by decide
      _ ≤ addRothNumber (Finset.univ : Finset (ZMod 3)) :=
          hpair.le_addRothNumber (subset_univ ({0, 1} : Finset (ZMod 3)))

/-- On `ZMod 4`, `Nat.card (twoTorsionSubgroup (ZMod 4)) = 2`. -/
theorem natCard_twoTorsion_zmod_four : Nat.card (twoTorsionSubgroup (ZMod 4)) = 2 := by
  simpa using natCard_twoTorsionSubgroup_zmod (n := 4) (by decide)

/-- On `ZMod 4`, `Nat.card (doublingImageSubgroup (ZMod 4)) = 2`. -/
theorem natCard_doublingImage_zmod_four : Nat.card (doublingImageSubgroup (ZMod 4)) = 2 := by
  simpa using natCard_doublingImageSubgroup_zmod (n := 4) (by decide)

/-- **Tightness witness for the universal `2`-torsion bound**: on `ZMod 4`,
`addRothNumber univ = 2 = Fintype.card (ZMod 4) / Nat.card (twoTorsionSubgroup (ZMod 4))`. -/
theorem addRothNumber_univ_zmod_four : addRothNumber (Finset.univ : Finset (ZMod 4)) = 2 := by
  apply le_antisymm
  · exact natCard_doublingImage_zmod_four ▸ addRothNumber_univ_le_natCard_doublingImage (ZMod 4)
  · have hpair : ThreeAPFree (({0, 1} : Finset (ZMod 4)) : Set (ZMod 4)) := by decide
    calc 2 = #({0, 1} : Finset (ZMod 4)) := by decide
      _ ≤ addRothNumber (Finset.univ : Finset (ZMod 4)) :=
          hpair.le_addRothNumber (subset_univ ({0, 1} : Finset (ZMod 4)))

/-- Concrete rank-`2` divisibility-ordered bicyclic witness `ZMod 2 × ZMod 6` (`d 0 = 2`,
`d 1 = 6` with `2 ∣ 6`), exhibiting `|G| = 12`, `|G[2]| = 4`, and `|2G| = 3`. -/
theorem natCard_invariants_zmod_two_six :
    let d : Fin 2 → ℕ := fun i ↦ (4 * i.val + 1) + 1
    (∀ i, 1 < d i) ∧ (∀ i j : Fin 2, i ≤ j → d i ∣ d j) ∧
      Fintype.card (∀ i : Fin 2, ZMod (d i)) = 12 ∧
      Nat.card (twoTorsionSubgroup (∀ i : Fin 2, ZMod (d i))) = 4 ∧
      Nat.card (doublingImageSubgroup (∀ i : Fin 2, ZMod (d i))) = 3 := by
  let d : Fin 2 → ℕ := fun i ↦ (4 * i.val + 1) + 1
  have hd : ∀ i : Fin 2, 1 < d i := by decide
  have hdvd : ∀ i j : Fin 2, i ≤ j → d i ∣ d j := by decide
  have hcard : Fintype.card (∀ i : Fin 2, ZMod (d i)) = 12 := by
    rw [card_eq_prod_of_piZMod (d := d) (AddEquiv.refl _), Fin.prod_univ_two]
    decide
  have htor : Nat.card (twoTorsionSubgroup (∀ i : Fin 2, ZMod (d i))) = 4 := by
    rw [natCard_twoTorsionSubgroup_eq_two_pow_of_piZMod hd (AddEquiv.refl _)]
    decide
  have himg : Nat.card (doublingImageSubgroup (∀ i : Fin 2, ZMod (d i))) = 3 := by
    rw [natCard_doublingImageSubgroup_eq_prod_of_piZMod hd (AddEquiv.refl _), Fin.prod_univ_two]
    decide
  exact ⟨hd, hdvd, hcard, htor, himg⟩

end Additive.AbelianTorsion
