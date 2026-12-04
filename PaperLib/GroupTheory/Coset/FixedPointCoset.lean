/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.IsPerfect
import TauCeti.Algebra.Group.Conj

/-!
# Fixed-Point-Free Automorphisms and Conjugate Coset Solvability Reductions

This module develops the Classification-free structural theory of left cosets `x N` contained in a
single conjugacy class (`∀ n ∈ N, IsConj x (x * n)`), establishing the bidirection between
fixed-point-free group automorphisms and conjugate cosets in semidirect products, unconditional
solvability for central-square and involutive coset representatives, Camina class-size divisibility,
and the minimal-counterexample reduction to perfect minimal normal subgroups. All results are
proved under standard Lean axioms:

1. **Fixed-point-free automorphisms and Rowley holomorph reduction**:
   - `PaperLib.MulAut.IsFixedPointFree` (`∀ k : K, α k = k → k = 1`), its unfolding lemma
     `PaperLib.MulAut.isFixedPointFree_iff`, and inversion invariance
     `PaperLib.MulAut.isFixedPointFree_inv_iff`.
   - Three concrete fixed-point-free automorphisms on distinct finite groups of cardinality at
     least `3`: `PaperLib.GroupTheory.Coset.zmodThreeInvAut` of order `2` on
     `Multiplicative (ZMod 3)`, `PaperLib.GroupTheory.Coset.zmodFiveDoubleAut` of order `4` on
     `Multiplicative (ZMod 5)`, and `PaperLib.GroupTheory.Coset.kleinFourCycleAut` of order `3` on
     `Multiplicative (ZMod 2 × ZMod 2)`.
   - Twisted coboundary bijections `h ↦ α⁻¹ h * h⁻¹` and `h ↦ h⁻¹ * α h` on finite groups,
     semidirect-product coset conjugacy in `K ⋊[φ] Q` along `SemidirectProduct.rightHom.ker` (with
     exact equivalence when `q ∈ Subgroup.center Q` or `Q` is commutative), the holomorph reduction
     `PaperLib.GroupTheory.Coset.fpf_aut_isSolvable_of_conjugateCoset_solvable` of Rowley's
     fixed-point-free automorphism solvability theorem to Guralnick–Navarro's conjugate-coset
     theorem, and Burnside's Classification-free involution theorem
     `PaperLib.GroupTheory.Coset.burnside_involution_fpf_aut`.
2. **Central-square and involution coset-conjugacy solvability**:
   - For arbitrary (not necessarily finite) groups `G`, subgroups `N ≤ G` (not necessarily normal),
     and `x : G` with `x ^ 2 ∈ Subgroup.center G` and `∀ n ∈ N, IsConj x (x * n)`, proof that
     `(x * n) ^ 2 = x ^ 2`, conjugation by `x` and `x⁻¹` inverts every element of `N`, and `N` is
     commutative and solvable.
   - Specialization to involutions (`x ^ 2 = 1`), oddness of `Nat.card N` when `[Finite N]` and
     `x` has no nontrivial fixed points in `N`, and sharpness on `DihedralGroup 4` where
     `N = Subgroup.center (DihedralGroup 4)` has even cardinality `2`.
3. **Camina class-absorption divisibility, commutator bounds, and solvable-radical lift**:
   - Two-sided `N`-absorption of `(ConjClasses.mk x).carrier` when `N ◁ G`, coset-fiber divisibility
     `Nat.card N ∣ Nat.card (ConjClasses.mk x).carrier`, orbit-stabilizer divisibility
     `Nat.card N * Nat.card (Subgroup.centralizer {x}) ∣ Nat.card G`, inclusion
     `N ⊓ Subgroup.center G ≤ commutator G`, triviality `N = ⊥` when `x ∈ Subgroup.center G` or
     `IsMulCommutative G`, and the solvable-radical extension lift
     `PaperLib.GroupTheory.Coset.isSolvable_of_normal_le_of_map_quotient_isSolvable`.
4. **Perfect minimal normal chief-factor reduction**:
   - Exact Classification-free reduction
     `PaperLib.GroupTheory.Coset.exists_perfect_minimal_normal_quotient_of_not_isSolvable` from
     any hypothetical finite non-solvable normal conjugate-coset configuration `(G, N, x)` to a
     quotient `G ⧸ K` carrying a nontrivial perfect minimal normal subgroup `M̄` satisfying coset
     conjugacy under `QuotientGroup.mk' K x`, together with the universe-exact equivalence
     `PaperLib.GroupTheory.Coset.conjugateCoset_solvable_iff_no_perfect_minimal_normal`.

## Main definitions

- `PaperLib.MulAut.IsFixedPointFree`
- `PaperLib.GroupTheory.Coset.zmodThreeInvAut`
- `PaperLib.GroupTheory.Coset.zmodFiveDoubleAut`
- `PaperLib.GroupTheory.Coset.kleinFourCycleAut`
- `PaperLib.GroupTheory.Coset.IsMinimalNormal`

## Main results

- `PaperLib.MulAut.isFixedPointFree_iff`, `PaperLib.MulAut.isFixedPointFree_inv_iff`.
- `PaperLib.GroupTheory.Coset.zmodThreeInvAut_apply`,
  `PaperLib.GroupTheory.Coset.isFixedPointFree_zmodThreeInvAut`,
  `PaperLib.GroupTheory.Coset.orderOf_zmodThreeInvAut`,
  `PaperLib.GroupTheory.Coset.zmodFiveDoubleAut_apply`,
  `PaperLib.GroupTheory.Coset.isFixedPointFree_zmodFiveDoubleAut`,
  `PaperLib.GroupTheory.Coset.orderOf_zmodFiveDoubleAut`,
  `PaperLib.GroupTheory.Coset.kleinFourCycleAut_apply`,
  `PaperLib.GroupTheory.Coset.isFixedPointFree_kleinFourCycleAut`,
  `PaperLib.GroupTheory.Coset.orderOf_kleinFourCycleAut`.
- `PaperLib.GroupTheory.Coset.isFixedPointFree_iff_bijective_inv_mul_inv`,
  `PaperLib.GroupTheory.Coset.isFixedPointFree_iff_bijective_inv_mul_apply`,
  `PaperLib.GroupTheory.Coset.semidirectProduct_exists_conj_inl_of_isFixedPointFree`,
  `PaperLib.GroupTheory.Coset.semidirectProduct_forall_mem_ker_isConj_of_isFixedPointFree`,
  `PaperLib.GroupTheory.Coset.semidirectProduct_forall_mem_ker_isConj_iff_isFixedPointFree`,
  `PaperLib.GroupTheory.Coset.semidirectProduct_forall_mem_ker_isConj_iff_of_comm`,
  `PaperLib.GroupTheory.Coset.fpf_aut_isSolvable_of_conjugateCoset_solvable`,
  `PaperLib.GroupTheory.Coset.burnside_involution_fpf_aut`.
- `PaperLib.GroupTheory.Coset.mul_sq_eq_sq_of_sq_mem_center`,
  `PaperLib.GroupTheory.Coset.conj_eq_inv_of_sq_mem_center`,
  `PaperLib.GroupTheory.Coset.isMulCommutative_and_isSolvable_of_sq_mem_center`,
  `PaperLib.GroupTheory.Coset.isMulCommutative_and_isSolvable_of_sq_eq_one`,
  `PaperLib.GroupTheory.Coset.odd_natCard_of_sq_eq_one_of_conj_fixed_eq_one`,
  `PaperLib.GroupTheory.Coset.dihedralFour_center_involution_even`.
- `PaperLib.GroupTheory.Coset.conjClass_mul_and_left_mul_eq`,
  `PaperLib.GroupTheory.Coset.camina_natCard_dvd_conjClass_and_group`,
  `PaperLib.GroupTheory.Coset.inf_center_le_commutator`,
  `PaperLib.GroupTheory.Coset.eq_bot_and_isSolvable_of_mem_center_or_comm`,
  `PaperLib.GroupTheory.Coset.isSolvable_of_normal_le_of_map_quotient_isSolvable`,
  `PaperLib.GroupTheory.Coset.isMinimalNormal_iff`,
  `PaperLib.GroupTheory.Coset.exists_perfect_minimal_normal_quotient_of_not_isSolvable`,
  `PaperLib.GroupTheory.Coset.conjugateCoset_solvable_iff_no_perfect_minimal_normal`.

## References

- W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge University Press, 1911.
- A. R. Camina, *Some conditions which almost characterize Frobenius groups*, Israel J. Math. 31
  (1978), 153–160.
- P. Rowley, *Finite groups admitting a fixed-point-free automorphism group*, J. Algebra 174
  (1995), 724–727.
- R. M. Guralnick and G. Navarro, *Squaring a conjugacy class and cosets of normal subgroups*,
  Proc. Amer. Math. Soc. 144 (2016), no. 5, 1939–1945.
-/

public section

open scoped Pointwise IsMulCommutative commutatorElement

universe u

/-! ### 1. Fixed-Point-Free Automorphisms and Semidirect Coset Conjugacy -/

namespace PaperLib.MulAut

/-- An automorphism `α : MulAut K` of a group `K` is fixed-point-free if `1` is the unique element
of `K` fixed by `α`. -/
def IsFixedPointFree {K : Type u} [Group K] (α : MulAut K) : Prop :=
  ∀ k : K, α k = k → k = 1

/-- Unfolding characterization of `PaperLib.MulAut.IsFixedPointFree`. -/
theorem isFixedPointFree_iff {K : Type u} [Group K] {α : MulAut K} :
    IsFixedPointFree α ↔ ∀ k : K, α k = k → k = 1 :=
  Iff.rfl

/-- An automorphism `α : MulAut K` is fixed-point-free if and only if its inverse `α⁻¹` is
fixed-point-free. -/
theorem isFixedPointFree_inv_iff {K : Type u} [Group K] {α : MulAut K} :
    IsFixedPointFree α⁻¹ ↔ IsFixedPointFree α := by
  refine ⟨fun hinv k hk ↦ hinv k ?_, fun hα k hk ↦ hα k ?_⟩
  · exact (congrArg (fun x : K ↦ α⁻¹ x) hk).symm.trans (MulAut.inv_apply_self K α k)
  · exact (congrArg (fun x : K ↦ α x) hk).symm.trans (MulAut.apply_inv_self K α k)

end PaperLib.MulAut

namespace PaperLib.GroupTheory.Coset

open PaperLib.MulAut

/-- Concrete fixed-point-free involution on `Multiplicative (ZMod 3)` induced by negation on
`ZMod 3`. -/
@[expose]
def zmodThreeInvAut : MulAut (Multiplicative (ZMod 3)) where
  toFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  left_inv x := by
    change Multiplicative.ofAdd (- -Multiplicative.toAdd x) = x
    rw [neg_neg]
    rfl
  right_inv x := by
    change Multiplicative.ofAdd (- -Multiplicative.toAdd x) = x
    rw [neg_neg]
    rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (-(Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (-Multiplicative.toAdd x + -Multiplicative.toAdd y)
    congr 1
    ring

/-- Evaluation of `zmodThreeInvAut` on `Multiplicative.ofAdd a`. -/
@[scoped simp]
theorem zmodThreeInvAut_apply (a : ZMod 3) :
    zmodThreeInvAut (Multiplicative.ofAdd a) = Multiplicative.ofAdd (-a) :=
  rfl

/-- `Multiplicative (ZMod 3)` has cardinality `3` and `zmodThreeInvAut` is fixed-point-free. -/
theorem isFixedPointFree_zmodThreeInvAut :
    Nat.card (Multiplicative (ZMod 3)) = 3 ∧ IsFixedPointFree zmodThreeInvAut := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · intro k hk
    have hdec : ∀ a : ZMod 3, -a = a → a = 0 := by decide
    have ha : -Multiplicative.toAdd k = Multiplicative.toAdd k :=
      Multiplicative.ofAdd.injective hk
    exact Multiplicative.toAdd.injective (hdec (Multiplicative.toAdd k) ha)

/-- The fixed-point-free automorphism `zmodThreeInvAut` on `Multiplicative (ZMod 3)` has exact
order `2`. -/
theorem orderOf_zmodThreeInvAut : orderOf zmodThreeInvAut = 2 := by
  have hsq : zmodThreeInvAut ^ 2 = 1 := by
    ext x
    rw [sq, MulAut.mul_apply, MulAut.one_apply]
    change Multiplicative.ofAdd (- -Multiplicative.toAdd x) = x
    rw [neg_neg]
    rfl
  have hne : zmodThreeInvAut ≠ 1 := by
    intro heq
    have hval : zmodThreeInvAut (Multiplicative.ofAdd (1 : ZMod 3)) =
        (1 : MulAut (Multiplicative (ZMod 3))) (Multiplicative.ofAdd (1 : ZMod 3)) :=
      congrFun (congrArg DFunLike.coe heq) (Multiplicative.ofAdd (1 : ZMod 3))
    have hmod : (-(1 : ZMod 3)) = (1 : ZMod 3) := Multiplicative.ofAdd.injective hval
    have hfalse : (-(1 : ZMod 3)) ≠ (1 : ZMod 3) := by decide
    exact hfalse hmod
  exact orderOf_eq_prime hsq hne

/-- Concrete fixed-point-free automorphism of order `4` on `Multiplicative (ZMod 5)` induced by
doubling `a ↦ 2 * a` on `ZMod 5`. -/
@[expose]
def zmodFiveDoubleAut : MulAut (Multiplicative (ZMod 5)) where
  toFun x := Multiplicative.ofAdd (2 * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (3 * Multiplicative.toAdd x)
  left_inv x := by
    have hlinv : ∀ a : ZMod 5, 3 * (2 * a) = a := by decide
    exact congrArg Multiplicative.ofAdd (hlinv (Multiplicative.toAdd x))
  right_inv x := by
    have hrinv : ∀ a : ZMod 5, 2 * (3 * a) = a := by decide
    exact congrArg Multiplicative.ofAdd (hrinv (Multiplicative.toAdd x))
  map_mul' x y := by
    change Multiplicative.ofAdd (2 * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (2 * Multiplicative.toAdd x + 2 * Multiplicative.toAdd y)
    congr 1
    ring

/-- Evaluation of `zmodFiveDoubleAut` on `Multiplicative.ofAdd a`. -/
@[scoped simp]
theorem zmodFiveDoubleAut_apply (a : ZMod 5) :
    zmodFiveDoubleAut (Multiplicative.ofAdd a) = Multiplicative.ofAdd (2 * a) :=
  rfl

/-- `Multiplicative (ZMod 5)` has cardinality `5` and `zmodFiveDoubleAut` is fixed-point-free. -/
theorem isFixedPointFree_zmodFiveDoubleAut :
    Nat.card (Multiplicative (ZMod 5)) = 5 ∧ IsFixedPointFree zmodFiveDoubleAut := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · intro k hk
    have hdec : ∀ a : ZMod 5, 2 * a = a → a = 0 := by decide
    have ha : 2 * Multiplicative.toAdd k = Multiplicative.toAdd k :=
      Multiplicative.ofAdd.injective hk
    exact Multiplicative.toAdd.injective (hdec (Multiplicative.toAdd k) ha)

/-- The fixed-point-free automorphism `zmodFiveDoubleAut` on `Multiplicative (ZMod 5)` has exact
order `4`. -/
theorem orderOf_zmodFiveDoubleAut : orderOf zmodFiveDoubleAut = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨?_, ?_⟩
  · ext x
    have hpow4 : ∀ a : ZMod 5, 2 * (2 * (2 * (2 * a))) = a := by decide
    change zmodFiveDoubleAut (zmodFiveDoubleAut (zmodFiveDoubleAut (zmodFiveDoubleAut x))) = x
    exact congrArg Multiplicative.ofAdd (hpow4 (Multiplicative.toAdd x))
  · intro m hm4 hm0 heq
    have hval := congrFun (congrArg DFunLike.coe heq) (Multiplicative.ofAdd (1 : ZMod 5))
    interval_cases m
    · rw [pow_one] at hval
      exact (by decide : (2 * (1 : ZMod 5)) ≠ 1) (Multiplicative.ofAdd.injective hval)
    · exact (by decide : (2 * (2 * (1 : ZMod 5))) ≠ 1) (Multiplicative.ofAdd.injective hval)
    · exact (by decide : (2 * (2 * (2 * (1 : ZMod 5)))) ≠ 1) (Multiplicative.ofAdd.injective hval)

/-- Concrete fixed-point-free automorphism of order `3` on the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)` sending `(a, b)` to `(b, a + b)`. -/
@[expose]
def kleinFourCycleAut : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd
    ((Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2)
  invFun x := Multiplicative.ofAdd
    ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1)
  left_inv x := by
    have hlinv : ∀ p : ZMod 2 × ZMod 2, (p.2 + (p.1 + p.2), p.2) = p := by decide
    exact congrArg Multiplicative.ofAdd (hlinv (Multiplicative.toAdd x))
  right_inv x := by
    have hrinv : ∀ p : ZMod 2 × ZMod 2, (p.1, (p.1 + p.2) + p.1) = p := by decide
    exact congrArg Multiplicative.ofAdd (hrinv (Multiplicative.toAdd x))
  map_mul' x y := by
    have hmul : ∀ p q : ZMod 2 × ZMod 2,
        ((p + q).2, (p + q).1 + (p + q).2) = (p.2, p.1 + p.2) + (q.2, q.1 + q.2) := by
      decide
    exact congrArg Multiplicative.ofAdd (hmul (Multiplicative.toAdd x) (Multiplicative.toAdd y))

/-- Evaluation of `kleinFourCycleAut` on `Multiplicative.ofAdd (a, b)`. -/
@[scoped simp]
theorem kleinFourCycleAut_apply (a b : ZMod 2) :
    kleinFourCycleAut (Multiplicative.ofAdd (a, b)) = Multiplicative.ofAdd (b, a + b) :=
  rfl

/-- `Multiplicative (ZMod 2 × ZMod 2)` has cardinality `4` and `kleinFourCycleAut` is
fixed-point-free. -/
theorem isFixedPointFree_kleinFourCycleAut :
    Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧ IsFixedPointFree kleinFourCycleAut := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · intro k hk
    have hdec : ∀ p : ZMod 2 × ZMod 2, (p.2, p.1 + p.2) = p → p = 0 := by decide
    have hp : ((Multiplicative.toAdd k).2,
        (Multiplicative.toAdd k).1 + (Multiplicative.toAdd k).2) = Multiplicative.toAdd k :=
      Multiplicative.ofAdd.injective hk
    exact Multiplicative.toAdd.injective (hdec (Multiplicative.toAdd k) hp)

/-- The fixed-point-free automorphism `kleinFourCycleAut` on `Multiplicative (ZMod 2 × ZMod 2)` has
exact order `3`. -/
theorem orderOf_kleinFourCycleAut : orderOf kleinFourCycleAut = 3 := by
  have hcube : kleinFourCycleAut ^ 3 = 1 :=
    MulEquiv.ext fun x ↦ by
      have hfull : ∀ p : ZMod 2 × ZMod 2,
          (p.2 + (p.1 + p.2), (p.1 + p.2) + (p.2 + (p.1 + p.2))) = p := by decide
      change kleinFourCycleAut (kleinFourCycleAut (kleinFourCycleAut x)) = x
      exact congrArg Multiplicative.ofAdd (hfull (Multiplicative.toAdd x))
  have hne : kleinFourCycleAut ≠ 1 := by
    intro heq
    have hval :=
      congrFun (congrArg DFunLike.coe heq) (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
    have hmod : ((0 : ZMod 2), (1 : ZMod 2) + 0) = ((1 : ZMod 2), (0 : ZMod 2)) :=
      Multiplicative.ofAdd.injective hval
    exact (by decide : ((0 : ZMod 2), (1 : ZMod 2) + 0) ≠ ((1 : ZMod 2), (0 : ZMod 2))) hmod
  exact orderOf_eq_prime hcube hne

private lemma isFixedPointFree_iff_injective_inv_mul_inv_aux {K : Type u} [Group K]
    (α : MulAut K) :
    IsFixedPointFree α ↔ Function.Injective (fun h : K ↦ α⁻¹ h * h⁻¹) := by
  constructor
  · intro hα a b hab
    dsimp only at hab
    have hα_inv : IsFixedPointFree α⁻¹ := isFixedPointFree_inv_iff.mpr hα
    have hfix : α⁻¹ (b⁻¹ * a) = b⁻¹ * a := by
      rw [map_mul, map_inv]
      calc
        (α⁻¹ b)⁻¹ * α⁻¹ a = (α⁻¹ b)⁻¹ * (α⁻¹ a * a⁻¹) * a := by group
        _ = (α⁻¹ b)⁻¹ * (α⁻¹ b * b⁻¹) * a := by rw [hab]
        _ = b⁻¹ * a := by group
    have hone : b⁻¹ * a = 1 := hα_inv (b⁻¹ * a) hfix
    exact (inv_mul_eq_one.mp hone).symm
  · intro hinj k hk
    have hkinv : α⁻¹ k = k := (congrArg (fun x : K ↦ α⁻¹ x) hk).symm.trans (by simp)
    apply hinj
    dsimp only
    rw [hkinv, mul_inv_cancel, map_one, inv_one, mul_one]

private lemma isFixedPointFree_iff_injective_inv_mul_apply_aux {K : Type u} [Group K]
    (α : MulAut K) :
    IsFixedPointFree α ↔ Function.Injective (fun h : K ↦ h⁻¹ * α h) := by
  constructor
  · intro hα a b hab
    dsimp only at hab
    have hfix : α (b * a⁻¹) = b * a⁻¹ := by
      rw [map_mul, map_inv]
      calc
        α b * (α a)⁻¹ = b * (b⁻¹ * α b) * (α a)⁻¹ := by group
        _ = b * (a⁻¹ * α a) * (α a)⁻¹ := by rw [← hab]
        _ = b * a⁻¹ := by group
    have hone : b * a⁻¹ = 1 := hα (b * a⁻¹) hfix
    exact (mul_inv_eq_one.mp hone).symm
  · intro hinj k hk
    apply hinj
    dsimp only
    rw [hk, inv_mul_cancel, inv_one, map_one, mul_one]

/-- **Twisted Left Coboundary Bijection**: on a finite group `K`, an automorphism `α : MulAut K` is
fixed-point-free if and only if `h ↦ α⁻¹ h * h⁻¹` is bijective. -/
theorem isFixedPointFree_iff_bijective_inv_mul_inv {K : Type u} [Group K] [Finite K]
    (α : MulAut K) :
    IsFixedPointFree α ↔ Function.Bijective (fun h : K ↦ α⁻¹ h * h⁻¹) := by
  rw [isFixedPointFree_iff_injective_inv_mul_inv_aux, Finite.injective_iff_bijective]

/-- **Twisted Right Coboundary Bijection**: on a finite group `K`, an automorphism `α : MulAut K` is
fixed-point-free if and only if `h ↦ h⁻¹ * α h` is bijective. -/
theorem isFixedPointFree_iff_bijective_inv_mul_apply {K : Type u} [Group K] [Finite K]
    (α : MulAut K) :
    IsFixedPointFree α ↔ Function.Bijective (fun h : K ↦ h⁻¹ * α h) := by
  rw [isFixedPointFree_iff_injective_inv_mul_apply_aux, Finite.injective_iff_bijective]

private lemma semidirectProduct_inl_conj_inr {K : Type u} {Q : Type*} [Group K] [Group Q]
    (φ : Q →* MulAut K) (q : Q) (h : K) :
    SemidirectProduct.inl h * SemidirectProduct.inr q * (SemidirectProduct.inl h)⁻¹ =
      (SemidirectProduct.inr q : K ⋊[φ] Q) * SemidirectProduct.inl ((φ q)⁻¹ h * h⁻¹) := by
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, SemidirectProduct.left_inr, mul_one,
      SemidirectProduct.mul_right, one_mul, SemidirectProduct.right_inr, ← map_inv]
    rw [map_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul, ← map_inv, mul_one]

/-- **Semidirect Product Explicit Kernel Conjugation**: if `IsFixedPointFree (φ q)` on a finite
group `K`, then for every `n ∈ (SemidirectProduct.rightHom : (K ⋊[φ] Q) →* Q).ker` there exists
`h : K` conjugating `SemidirectProduct.inr q` to `SemidirectProduct.inr q * n` via
`SemidirectProduct.inl h`. -/
theorem semidirectProduct_exists_conj_inl_of_isFixedPointFree
    {K : Type u} {Q : Type*} [Group K] [Finite K] [Group Q]
    (φ : Q →* MulAut K) {q : Q} (hq : IsFixedPointFree (φ q)) :
    ∀ n ∈ (SemidirectProduct.rightHom : (K ⋊[φ] Q) →* Q).ker,
      ∃ h : K,
        SemidirectProduct.inl h * SemidirectProduct.inr q * (SemidirectProduct.inl h)⁻¹ =
          SemidirectProduct.inr q * n := by
  intro n hn
  have hbij : Function.Bijective (fun h : K ↦ (φ q)⁻¹ h * h⁻¹) :=
    (isFixedPointFree_iff_bijective_inv_mul_inv (φ q)).mp hq
  obtain ⟨h, hh⟩ := hbij.2 n.left
  dsimp only at hh
  have hn_eq : SemidirectProduct.inl n.left = n := by
    have hright : n.right = 1 := MonoidHom.mem_ker.mp hn
    ext
    · rfl
    · exact hright.symm
  refine ⟨h, ?_⟩
  rw [semidirectProduct_inl_conj_inr, hh, hn_eq]

/-- **Semidirect Product Coset Conjugacy**: if `IsFixedPointFree (φ q)` on a finite group `K`, then
every element of the coset `SemidirectProduct.inr q * SemidirectProduct.rightHom.ker` in
`K ⋊[φ] Q` is conjugate to `SemidirectProduct.inr q`. -/
theorem semidirectProduct_forall_mem_ker_isConj_of_isFixedPointFree
    {K : Type u} {Q : Type*} [Group K] [Finite K] [Group Q]
    (φ : Q →* MulAut K) {q : Q} (hq : IsFixedPointFree (φ q)) :
    ∀ n ∈ (SemidirectProduct.rightHom : (K ⋊[φ] Q) →* Q).ker,
      IsConj (SemidirectProduct.inr q) (SemidirectProduct.inr q * n) := by
  intro n hn
  obtain ⟨h, hh⟩ := semidirectProduct_exists_conj_inl_of_isFixedPointFree φ hq n hn
  exact isConj_iff.mpr ⟨SemidirectProduct.inl h, hh⟩

/-- **Semidirect Product Central Coset-Conjugacy Equivalence**: when `q ∈ Subgroup.center Q` and
`K` is finite, all elements of `SemidirectProduct.inr q * SemidirectProduct.rightHom.ker` are
conjugate to `SemidirectProduct.inr q` in `K ⋊[φ] Q` if and only if `IsFixedPointFree (φ q)`. -/
theorem semidirectProduct_forall_mem_ker_isConj_iff_isFixedPointFree
    {K : Type u} {Q : Type*} [Group K] [Finite K] [Group Q]
    (φ : Q →* MulAut K) {q : Q} (hq : q ∈ Subgroup.center Q) :
    (∀ n ∈ (SemidirectProduct.rightHom : (K ⋊[φ] Q) →* Q).ker,
      IsConj (SemidirectProduct.inr q) (SemidirectProduct.inr q * n)) ↔
      IsFixedPointFree (φ q) := by
  refine ⟨fun hconj ↦ ?_, semidirectProduct_forall_mem_ker_isConj_of_isFixedPointFree φ⟩
  rw [isFixedPointFree_iff_bijective_inv_mul_inv, ← Finite.surjective_iff_bijective]
  intro k
  have hmem : (SemidirectProduct.inl k : K ⋊[φ] Q) ∈ SemidirectProduct.rightHom.ker := by
    rw [MonoidHom.mem_ker, SemidirectProduct.rightHom_inl]
  obtain ⟨g, hg⟩ := isConj_iff.mp (hconj (SemidirectProduct.inl k) hmem)
  have hleft : (g * SemidirectProduct.inr q * g⁻¹).left =
      (SemidirectProduct.inr q * SemidirectProduct.inl k : K ⋊[φ] Q).left :=
    congrArg SemidirectProduct.left hg
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, map_one, mul_one,
    SemidirectProduct.mul_right, SemidirectProduct.right_inr, SemidirectProduct.inv_left,
    SemidirectProduct.left_inl, one_mul] at hleft
  have hqcomm : g.right * q = q * g.right := Subgroup.mem_center_iff.mp hq g.right
  have hinner : (φ g.right) ((φ g.right⁻¹) g.left⁻¹) = g.left⁻¹ := by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  rw [hqcomm, map_mul, MulAut.mul_apply, hinner] at hleft
  refine ⟨g.left, ?_⟩
  dsimp only
  calc
    (φ q)⁻¹ g.left * g.left⁻¹ = (φ q)⁻¹ (g.left * φ q g.left⁻¹) := by
      rw [map_mul, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]
    _ = (φ q)⁻¹ (φ q k) := by rw [hleft]
    _ = k := by rw [← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]

/-- **Semidirect Product Commutative-Quotient Coset-Conjugacy Equivalence**: when `Q` is
commutative and `K` is finite, coset conjugacy along `SemidirectProduct.rightHom.ker` at
`SemidirectProduct.inr q` holds if and only if `IsFixedPointFree (φ q)`. -/
theorem semidirectProduct_forall_mem_ker_isConj_iff_of_comm
    {K : Type u} {Q : Type*} [Group K] [Finite K] [Group Q] [IsMulCommutative Q]
    (φ : Q →* MulAut K) (q : Q) :
    (∀ n ∈ (SemidirectProduct.rightHom : (K ⋊[φ] Q) →* Q).ker,
      IsConj (SemidirectProduct.inr q) (SemidirectProduct.inr q * n)) ↔
      IsFixedPointFree (φ q) := by
  apply semidirectProduct_forall_mem_ker_isConj_iff_isFixedPointFree
  rw [Subgroup.mem_center_iff]
  intro g
  exact mul_comm' g q

/-- **Rowley's Fixed-Point-Free Automorphism Solvability Reduction to Guralnick–Navarro**: assuming
that every finite group `H : Type u`, normal subgroup `N ◁ H`, and `x : H` satisfying
`∀ n ∈ N, IsConj x (x * n)` has `Group.IsSolvable N`, every finite group `K : Type u` admitting a
fixed-point-free automorphism `α : MulAut K` is solvable (via the finite holomorph
`K ⋊[MulEquiv.refl (MulAut K)] MulAut K`). -/
theorem fpf_aut_isSolvable_of_conjugateCoset_solvable
    (hGN : ∀ {H : Type u} [Group H] [Finite H] (N : Subgroup H) [N.Normal] (x : H),
      (∀ n ∈ N, IsConj x (x * n)) → Group.IsSolvable N)
    {K : Type u} [Group K] [Finite K] (α : MulAut K) (hα : IsFixedPointFree α) :
    Group.IsSolvable K := by
  let φ : MulAut K →* MulAut K := (MulEquiv.refl (MulAut K)).toMonoidHom
  have hfinAut : Finite (MulAut K) :=
    Finite.of_injective (fun β : MulAut K ↦ (β : K → K)) DFunLike.coe_injective
  have hfinHol : Finite (K ⋊[φ] MulAut K) :=
    Finite.of_equiv (K × MulAut K) SemidirectProduct.equivProd.symm
  let N : Subgroup (K ⋊[φ] MulAut K) := SemidirectProduct.rightHom.ker
  have hφ_fpf : IsFixedPointFree (φ α) := hα
  have hconj : ∀ n ∈ N, IsConj (SemidirectProduct.inr α) (SemidirectProduct.inr α * n) :=
    semidirectProduct_forall_mem_ker_isConj_of_isFixedPointFree φ hφ_fpf
  have hsolvN : Group.IsSolvable N := hGN N (SemidirectProduct.inr α) hconj
  let ι : K →* N :=
    (SemidirectProduct.inl : K →* K ⋊[φ] MulAut K).codRestrict N fun k ↦ by
      rw [MonoidHom.mem_ker, SemidirectProduct.rightHom_inl]
  have hinj : Function.Injective ι := fun a b hab ↦
    SemidirectProduct.inl_injective (congrArg Subtype.val hab)
  exact Group.isSolvable_of_isSolvable_injective hinj

private lemma odd_natCard_of_forall_sq_eq_one_eq_one
    {H : Type*} [Group H] [Finite H] (h : ∀ y : H, y ^ 2 = 1 → y = 1) :
    Odd (Nat.card H) := by
  rcases Nat.even_or_odd (Nat.card H) with heven | hodd
  · exfalso
    have hdvd : 2 ∣ Nat.card H := even_iff_two_dvd.mp heven
    have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
    have hy_ne : y ≠ 1 := by
      intro hy1
      rw [hy1, orderOf_one] at hy
      omega
    have hy2 : y ^ 2 = 1 := by
      rw [← hy]
      exact pow_orderOf_eq_one y
    exact hy_ne (h y hy2)
  · exact hodd

/-- **Burnside's Fixed-Point-Free Involution Theorem**: if a finite group `K` admits a
fixed-point-free automorphism `α : MulAut K` satisfying `α ^ 2 = 1`, then `α` inverts every element
of `K`, and `K` is commutative, solvable, and of odd cardinality. -/
theorem burnside_involution_fpf_aut
    {K : Type u} [Group K] [Finite K] (α : MulAut K)
    (hα : IsFixedPointFree α) (hsq : α ^ 2 = 1) :
    (∀ k : K, α k = k⁻¹) ∧ IsMulCommutative K ∧ Group.IsSolvable K ∧ Odd (Nat.card K) := by
  have hbij : Function.Bijective (fun h : K ↦ h⁻¹ * α h) :=
    (isFixedPointFree_iff_bijective_inv_mul_apply α).mp hα
  have hinv : ∀ k : K, α k = k⁻¹ := by
    intro k
    obtain ⟨h, rfl⟩ := hbij.2 k
    have hα2 : α (α h) = h := by
      change (α ^ 2) h = h
      rw [hsq, MulAut.one_apply]
    rw [map_mul, map_inv, hα2, mul_inv_rev, inv_inv]
  have hcomm : IsMulCommutative K :=
    ⟨⟨fun a b ↦ by
      have hab : α (a⁻¹ * b⁻¹) = (a⁻¹ * b⁻¹)⁻¹ := hinv (a⁻¹ * b⁻¹)
      rw [map_mul, hinv a⁻¹, hinv b⁻¹, inv_inv, inv_inv, mul_inv_rev, inv_inv, inv_inv] at hab
      exact hab⟩⟩
  have hsolv : Group.IsSolvable K := inferInstance
  have hodd : Odd (Nat.card K) := odd_natCard_of_forall_sq_eq_one_eq_one fun x hx2 ↦ by
    have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx2)
    have hfix : α x = x := by rw [hinv x, hx_inv]
    exact hα x hfix
  exact ⟨hinv, hcomm, hsolv, hodd⟩

/-! ### 2. Central-Square and Involution Coset-Conjugacy Solvability Theorems -/

/-- **Central-Square Coset Invariance**: in any group `G` (not necessarily finite), if `N ≤ G` and
`x : G` satisfy `x ^ 2 ∈ Subgroup.center G` and `∀ n ∈ N, IsConj x (x * n)`, then
`(x * n) ^ 2 = x ^ 2` for every `n ∈ N`. -/
theorem mul_sq_eq_sq_of_sq_mem_center
    {G : Type u} [Group G] (N : Subgroup G) {x : G}
    (hx2 : x ^ 2 ∈ Subgroup.center G) (hconj : ∀ n ∈ N, IsConj x (x * n)) :
    ∀ n ∈ N, (x * n) ^ 2 = x ^ 2 := by
  intro n hn
  obtain ⟨g, hg⟩ := isConj_iff.mp (hconj n hn)
  rw [← hg]
  have hsq_conj : (g * x * g⁻¹) ^ 2 = g * x ^ 2 * g⁻¹ := by
    simp only [sq]
    group
  rw [hsq_conj]
  have hcent : g * x ^ 2 = x ^ 2 * g := Subgroup.mem_center_iff.mp hx2 g
  rw [hcent, mul_inv_cancel_right]

/-- **Central-Square Conjugation Inversion**: in any group `G`, if `x ^ 2 ∈ Subgroup.center G` and
`∀ n ∈ N, IsConj x (x * n)`, then both `x⁻¹ * n * x = n⁻¹` and `x * n * x⁻¹ = n⁻¹` hold for every
`n ∈ N`. -/
theorem conj_eq_inv_of_sq_mem_center
    {G : Type u} [Group G] (N : Subgroup G) {x : G}
    (hx2 : x ^ 2 ∈ Subgroup.center G) (hconj : ∀ n ∈ N, IsConj x (x * n)) :
    (∀ n ∈ N, x⁻¹ * n * x = n⁻¹) ∧ (∀ n ∈ N, x * n * x⁻¹ = n⁻¹) := by
  have hinv_left : ∀ n ∈ N, x⁻¹ * n * x = n⁻¹ := by
    intro n hn
    have hsq : (x * n) ^ 2 = x ^ 2 := mul_sq_eq_sq_of_sq_mem_center N hx2 hconj n hn
    simp only [sq] at hsq
    have hnxn : n * (x * n) = x := mul_left_cancel (by simpa only [mul_assoc] using hsq)
    apply eq_inv_of_mul_eq_one_left
    calc
      x⁻¹ * n * x * n = x⁻¹ * (n * (x * n)) := by group
      _ = x⁻¹ * x := by rw [hnxn]
      _ = 1 := inv_mul_cancel x
  refine ⟨hinv_left, fun n hn ↦ ?_⟩
  have hcent : x ^ 2 * n⁻¹ = n⁻¹ * x ^ 2 := (Subgroup.mem_center_iff.mp hx2 n⁻¹).symm
  calc
    x * n * x⁻¹ = x ^ 2 * (x⁻¹ * n * x) * (x ^ 2)⁻¹ := by
      simp only [sq]
      group
    _ = x ^ 2 * n⁻¹ * (x ^ 2)⁻¹ := by rw [hinv_left n hn]
    _ = n⁻¹ * x ^ 2 * (x ^ 2)⁻¹ := by rw [hcent]
    _ = n⁻¹ := mul_inv_cancel_right n⁻¹ (x ^ 2)

/-- **Unconditional Central-Square Coset-Conjugacy Solvability Theorem**: in any group `G` (without
finiteness of `G`, normality of `N`, or the Classification of Finite Simple Groups), if `N ≤ G` and
`x : G` satisfy `x ^ 2 ∈ Subgroup.center G` and `∀ n ∈ N, IsConj x (x * n)`, then `N` is
commutative and solvable. -/
theorem isMulCommutative_and_isSolvable_of_sq_mem_center
    {G : Type u} [Group G] (N : Subgroup G) {x : G}
    (hx2 : x ^ 2 ∈ Subgroup.center G) (hconj : ∀ n ∈ N, IsConj x (x * n)) :
    IsMulCommutative N ∧ Group.IsSolvable N := by
  have hinv : ∀ n ∈ N, x⁻¹ * n * x = n⁻¹ := (conj_eq_inv_of_sq_mem_center N hx2 hconj).1
  have hcomm : IsMulCommutative N :=
    ⟨⟨fun a b ↦ Subtype.ext <| by
      have hab : x⁻¹ * (a.1⁻¹ * b.1⁻¹) * x = (a.1⁻¹ * b.1⁻¹)⁻¹ :=
        hinv (a.1⁻¹ * b.1⁻¹) (N.mul_mem (N.inv_mem a.2) (N.inv_mem b.2))
      have hsplit : x⁻¹ * (a.1⁻¹ * b.1⁻¹) * x = (x⁻¹ * a.1⁻¹ * x) * (x⁻¹ * b.1⁻¹ * x) := by group
      rw [hsplit, hinv a.1⁻¹ (N.inv_mem a.2), hinv b.1⁻¹ (N.inv_mem b.2),
        inv_inv, inv_inv, mul_inv_rev, inv_inv, inv_inv] at hab
      exact hab⟩⟩
  exact ⟨hcomm, inferInstance⟩

/-- **Unconditional Involution Case of Guralnick–Navarro**: in any group `G` (without finiteness or
normality), if `x ^ 2 = 1` and `∀ n ∈ N, IsConj x (x * n)`, then `N` is commutative and solvable. -/
theorem isMulCommutative_and_isSolvable_of_sq_eq_one
    {G : Type u} [Group G] (N : Subgroup G) {x : G}
    (hx2 : x ^ 2 = 1) (hconj : ∀ n ∈ N, IsConj x (x * n)) :
    IsMulCommutative N ∧ Group.IsSolvable N := by
  apply isMulCommutative_and_isSolvable_of_sq_mem_center N _ hconj
  rw [hx2]
  exact Subgroup.one_mem (Subgroup.center G)

/-- **Oddness Criterion for Involutive Conjugate Cosets**: if `N ≤ G` is finite, `x ^ 2 = 1`,
`∀ n ∈ N, IsConj x (x * n)`, and conjugation by `x` fixes no nontrivial element of `N`, then
`Odd (Nat.card N)`. -/
theorem odd_natCard_of_sq_eq_one_of_conj_fixed_eq_one
    {G : Type u} [Group G] (N : Subgroup G) [Finite N] {x : G}
    (hx2 : x ^ 2 = 1) (hconj : ∀ n ∈ N, IsConj x (x * n))
    (hfix : ∀ n ∈ N, x * n * x⁻¹ = n → n = 1) :
    Odd (Nat.card N) := by
  have hxc : x ^ 2 ∈ Subgroup.center G := by
    rw [hx2]
    exact Subgroup.one_mem (Subgroup.center G)
  have hinv : ∀ n ∈ N, x * n * x⁻¹ = n⁻¹ := (conj_eq_inv_of_sq_mem_center N hxc hconj).2
  refine odd_natCard_of_forall_sq_eq_one_eq_one fun y hy_sq ↦ ?_
  have hy2 : (y : G) ^ 2 = 1 := congrArg Subtype.val hy_sq
  have hy_inv : (y : G)⁻¹ = (y : G) := inv_eq_of_mul_eq_one_right (by simpa [sq] using hy2)
  have hy_fixed : x * (y : G) * x⁻¹ = (y : G) := by rw [hinv (y : G) y.2, hy_inv]
  exact Subtype.ext (hfix (y : G) y.2 hy_fixed)

/-- **Sharpness of Centralizer Triviality on `DihedralGroup 4`**: for
`N = Subgroup.center (DihedralGroup 4)` and the involution `x = DihedralGroup.sr 0`, one has
`x ^ 2 = 1` and `∀ n ∈ N, IsConj x (x * n)`, while `Nat.card N = 2` is even. -/
theorem dihedralFour_center_involution_even :
    (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 ∧
      (∀ n ∈ Subgroup.center (DihedralGroup 4),
        IsConj (DihedralGroup.sr (0 : ZMod 4)) (DihedralGroup.sr 0 * n)) ∧
      Nat.card (Subgroup.center (DihedralGroup 4)) = 2 ∧
      Even (Nat.card (Subgroup.center (DihedralGroup 4))) := by
  have hsr2 : (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 := by decide
  have hr2_mem : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]
    have hdec : ∀ g : DihedralGroup 4,
        g * DihedralGroup.r 2 = DihedralGroup.r 2 * g := by decide
    exact hdec
  have hcent_characterize : ∀ z : DihedralGroup 4,
      z ∈ Subgroup.center (DihedralGroup 4) ↔ z = 1 ∨ z = DihedralGroup.r 2 := by
    intro z
    constructor
    · intro hz
      rw [Subgroup.mem_center_iff] at hz
      have h1 : DihedralGroup.r 1 * z = z * DihedralGroup.r 1 := hz (DihedralGroup.r 1)
      have h2 : DihedralGroup.sr 0 * z = z * DihedralGroup.sr 0 := hz (DihedralGroup.sr 0)
      have hdec : ∀ w : DihedralGroup 4,
          DihedralGroup.r 1 * w = w * DihedralGroup.r 1 →
          DihedralGroup.sr 0 * w = w * DihedralGroup.sr 0 →
          w = 1 ∨ w = DihedralGroup.r 2 := by decide
      exact hdec z h1 h2
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact hr2_mem
  have hcard : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    have hset : (Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) =
        {1, DihedralGroup.r 2} := by
      ext z
      simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hcent_characterize z
    rw [hset]
    exact Set.ncard_pair (by decide)
  have hconj : ∀ n ∈ Subgroup.center (DihedralGroup 4),
      IsConj (DihedralGroup.sr (0 : ZMod 4)) (DihedralGroup.sr 0 * n) := by
    intro n hn
    rcases (hcent_characterize n).mp hn with rfl | rfl
    · rw [mul_one]
    · exact isConj_iff.mpr ⟨DihedralGroup.r 1, by decide⟩
  have heven : Even (Nat.card (Subgroup.center (DihedralGroup 4))) := by
    rw [hcard]
    exact even_two
  exact ⟨hsr2, hconj, hcard, heven⟩

/-! ### 3. Camina Class-Absorption Divisibility and Center-Commutator Corollaries -/

/-- **Two-Sided Conjugacy-Class Absorption**: when `N ◁ G` is normal and
`∀ n ∈ N, IsConj x (x * n)`, the conjugacy class `(ConjClasses.mk x).carrier` is invariant under
both right and left pointwise multiplication by `N`. -/
theorem conjClass_mul_and_left_mul_eq
    {G : Type u} [Group G] (N : Subgroup G) [N.Normal] {x : G}
    (hconj : ∀ n ∈ N, IsConj x (x * n)) :
    (ConjClasses.mk x).carrier * (N : Set G) = (ConjClasses.mk x).carrier ∧
      (N : Set G) * (ConjClasses.mk x).carrier = (ConjClasses.mk x).carrier := by
  have hright : (ConjClasses.mk x).carrier * (N : Set G) = (ConjClasses.mk x).carrier := by
    refine Set.Subset.antisymm ?_ fun y hy ↦ ⟨y, hy, 1, N.one_mem, mul_one y⟩
    rintro z ⟨y, hy, n, hn, rfl⟩
    have hyx : IsConj x y :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).symm
    obtain ⟨g, rfl⟩ := isConj_iff.mp hyx
    have hgn : g⁻¹ * n * g ∈ N := Subgroup.Normal.conj_mem' ‹N.Normal› n hn g
    have heq : g * x * g⁻¹ * n = g * (x * (g⁻¹ * n * g)) * g⁻¹ := by group
    have hzx : IsConj x (g * x * g⁻¹ * n) := by
      rw [heq]
      exact (hconj (g⁻¹ * n * g) hgn).trans (isConj_iff.mpr ⟨g, rfl⟩)
    exact ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr hzx.symm)
  refine ⟨hright, Set.Subset.antisymm ?_ fun y hy ↦ ⟨1, N.one_mem, y, hy, one_mul y⟩⟩
  rintro z ⟨n, hn, y, hy, rfl⟩
  have hy_inv_n : y⁻¹ * n * y ∈ N := Subgroup.Normal.conj_mem' ‹N.Normal› n hn y
  have hmul_eq : n * y = y * (y⁻¹ * n * y) := by group
  change n * y ∈ (ConjClasses.mk x).carrier
  rw [hmul_eq, ← hright]
  exact ⟨y, hy, y⁻¹ * n * y, hy_inv_n, rfl⟩

/-- **Camina Class-Size and Centralizer Divisibility**: if `G` is finite, `N ◁ G` is normal, and
`∀ n ∈ N, IsConj x (x * n)`, then `(ConjClasses.mk x).carrier` has positive cardinality divisible
by `Nat.card N`, orbit-stabilizer gives
`Nat.card (ConjClasses.mk x).carrier * Nat.card C_G(x) = Nat.card G`,
`Nat.card N * Nat.card C_G(x) ∣ Nat.card G`, and `Nat.card N ∣ C_G(x).index`. -/
theorem camina_natCard_dvd_conjClass_and_group
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {x : G}
    (hconj : ∀ n ∈ N, IsConj x (x * n)) :
    0 < Nat.card (ConjClasses.mk x).carrier ∧
      Nat.card N ∣ Nat.card (ConjClasses.mk x).carrier ∧
      Nat.card (ConjClasses.mk x).carrier *
        Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card G ∧
      Nat.card N * Nat.card (Subgroup.centralizer ({x} : Set G)) ∣ Nat.card G ∧
      Nat.card N ∣ (Subgroup.centralizer ({x} : Set G)).index := by
  -- Step 1: Positivity of `Nat.card C` and fiber bijection `N × π '' C ≃ C` via class absorption.
  let C : Set G := (ConjClasses.mk x).carrier
  have hneC : Nonempty ↥C := ⟨⟨x, ConjClasses.mem_carrier_mk⟩⟩
  have hposC : 0 < Nat.card C := Nat.card_pos
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have habs : C * (N : Set G) = C := (conjClass_mul_and_left_mul_eq N hconj).1
  let rep : ↥(π '' C) → G := fun q ↦ q.2.choose
  have hrep_mem : ∀ q : ↥(π '' C), rep q ∈ C := fun q ↦ q.2.choose_spec.1
  have hrep_mk : ∀ q : ↥(π '' C), π (rep q) = q.1 := fun q ↦ q.2.choose_spec.2
  let proj : ↥C → ↥(π '' C) := fun y ↦ ⟨π y.1, y.1, y.2, rfl⟩
  have hfib_mem : ∀ y : ↥C, (rep (proj y))⁻¹ * y.1 ∈ N := by
    intro y
    rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]
    change π ((rep (proj y))⁻¹ * y.1) = 1
    rw [map_mul, map_inv, hrep_mk (proj y)]
    exact inv_mul_cancel (π y.1)
  have hprod_mem : ∀ p : N × ↥(π '' C), rep p.2 * p.1.1 ∈ C := fun p ↦
    habs.subset ⟨rep p.2, hrep_mem p.2, p.1.1, p.1.2, rfl⟩
  let equivFib : (N × ↥(π '' C)) ≃ ↥C :=
    { toFun := fun p ↦ ⟨rep p.2 * p.1.1, hprod_mem p⟩
      invFun := fun y ↦ (⟨(rep (proj y))⁻¹ * y.1, hfib_mem y⟩, proj y)
      left_inv := fun p ↦ by
        have hproj : proj ⟨rep p.2 * p.1.1, hprod_mem p⟩ = p.2 := by
          apply Subtype.ext
          change π (rep p.2 * p.1.1) = p.2.1
          have hn_ker : π p.1.1 = 1 :=
            MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).symm ▸ p.1.2)
          rw [map_mul, hrep_mk p.2, hn_ker, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          change (rep _)⁻¹ * (rep p.2 * p.1.1) = p.1.1
          rw [hproj, inv_mul_cancel_left]
        · exact hproj
      right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left (rep (proj y)) y.1) }
  -- Step 2: Conclude divisibility of `Nat.card C`, orbit-stabilizer, and index divisibility.
  have hdvdC : Nat.card N ∣ Nat.card C := by
    refine ⟨Nat.card ↥(π '' C), ?_⟩
    rw [← Nat.card_prod, Nat.card_congr equivFib]
  have horb : Nat.card C * Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card G := by
    rw [ConjClasses.card_carrier_mk x, Subgroup.index_mul_card]
  have hdvdG : Nat.card N * Nat.card (Subgroup.centralizer ({x} : Set G)) ∣ Nat.card G := by
    rw [← horb]
    exact mul_dvd_mul_right hdvdC (Nat.card (Subgroup.centralizer ({x} : Set G)))
  have hdvdIdx : Nat.card N ∣ (Subgroup.centralizer ({x} : Set G)).index := by
    rw [← ConjClasses.card_carrier_mk x]
    exact hdvdC
  exact ⟨hposC, hdvdC, horb, hdvdG, hdvdIdx⟩

/-- **Center-Intersection Commutator Bound**: in any group `G` (without finiteness or normality),
if `∀ n ∈ N, IsConj x (x * n)`, then `N ≤ commutator G` and in particular
`N ⊓ Subgroup.center G ≤ commutator G`. -/
theorem inf_center_le_commutator
    {G : Type u} [Group G] (N : Subgroup G) {x : G}
    (hconj : ∀ n ∈ N, IsConj x (x * n)) :
    N ≤ commutator G ∧ N ⊓ Subgroup.center G ≤ commutator G := by
  have hle : N ≤ commutator G := by
    intro n hn
    obtain ⟨g, hg⟩ := isConj_iff.mp (hconj n hn)
    have hn_comm : n = ⁅x⁻¹, g⁆ := by
      calc
        n = x⁻¹ * (x * n) := (inv_mul_cancel_left x n).symm
        _ = x⁻¹ * (g * x * g⁻¹) := by rw [hg]
        _ = ⁅x⁻¹, g⁆ := by
          rw [commutatorElement_def]
          group
    rw [hn_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x⁻¹) (Subgroup.mem_top g)
  exact ⟨hle, inf_le_left.trans hle⟩

/-- **Central Representative and Commutative Group Triviality**: in any group `G`, if
`∀ n ∈ N, IsConj x (x * n)` and either `x ∈ Subgroup.center G` or `IsMulCommutative G`, then
`N = ⊥` and `Group.IsSolvable N`. -/
theorem eq_bot_and_isSolvable_of_mem_center_or_comm
    {G : Type u} [Group G] (N : Subgroup G) {x : G}
    (hconj : ∀ n ∈ N, IsConj x (x * n)) :
    (x ∈ Subgroup.center G → N = ⊥ ∧ Group.IsSolvable N) ∧
      (IsMulCommutative G → N = ⊥ ∧ Group.IsSolvable N) := by
  refine ⟨fun hxc ↦ ?_, fun hcomm ↦ ?_⟩
  · have hbot : N = ⊥ := by
      rw [eq_bot_iff]
      intro n hn
      obtain ⟨g, hg⟩ := isConj_iff.mp (hconj n hn)
      have hgx : g * x = x * g := Subgroup.mem_center_iff.mp hxc g
      rw [hgx, mul_inv_cancel_right] at hg
      have hn1 : n = 1 := mul_left_cancel ((mul_one x).trans hg).symm
      exact Subgroup.mem_bot.mpr hn1
    rw [hbot]
    exact ⟨rfl, inferInstance⟩
  · have hbot : N = ⊥ := by
      apply le_bot_iff.mp
      exact (inf_center_le_commutator N hconj).1.trans (commutator_eq_bot G).le
    rw [hbot]
    exact ⟨rfl, inferInstance⟩

/-- **Solvable-Radical Extension Lift**: if `K ◁ G` is a normal subgroup contained in `N ≤ G` such
that both `K` and the quotient image `N.map (QuotientGroup.mk' K)` are solvable, then `N` is
solvable. -/
theorem isSolvable_of_normal_le_of_map_quotient_isSolvable
    {G : Type u} [Group G] {K N : Subgroup G} [K.Normal]
    (hKN : K ≤ N) (hK : Group.IsSolvable K)
    (hQ : Group.IsSolvable (N.map (QuotientGroup.mk' K))) :
    Group.IsSolvable N := by
  let f : K →* N := Subgroup.inclusion hKN
  let g : N →* N.map (QuotientGroup.mk' K) :=
    ((QuotientGroup.mk' K).comp N.subtype).codRestrict (N.map (QuotientGroup.mk' K)) fun y ↦
      ⟨y.1, y.2, rfl⟩
  have hfg : g.ker ≤ f.range := by
    intro y hy
    have hy_val : (g y : G ⧸ K) = 1 :=
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hy)).trans (Subgroup.coe_one _)
    have hy_mk : QuotientGroup.mk' K y.1 = 1 := hy_val
    have hyK : y.1 ∈ K := (QuotientGroup.eq_one_iff y.1).mp hy_mk
    exact ⟨⟨y.1, hyK⟩, rfl⟩
  exact Group.isSolvable_of_ker_le_range f g hfg

/-! ### 4. Perfect Minimal Normal Chief-Factor Reduction for Guralnick–Navarro -/

/-- A subgroup `M ≤ G` is a minimal normal subgroup of `G` if `M` is normal, nontrivial, and has
no proper nontrivial normal subgroup of `G`. -/
def IsMinimalNormal {G : Type u} [Group G] (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ L : Subgroup G, L.Normal → L < M → L = ⊥

/-- Unfolding characterization of `PaperLib.GroupTheory.Coset.IsMinimalNormal`. -/
theorem isMinimalNormal_iff {G : Type u} [Group G] {M : Subgroup G} :
    IsMinimalNormal M ↔ M.Normal ∧ M ≠ ⊥ ∧ ∀ L : Subgroup G, L.Normal → L < M → L = ⊥ :=
  Iff.rfl

/-- **Classification-Free Minimal-Counterexample Reduction to Perfect Minimal Normal Subgroups**:
if `G` is finite, `N ◁ G` is normal, `∀ n ∈ N, IsConj x (x * n)`, and `¬ Group.IsSolvable N`, then
there exist normal subgroups `K, M ◁ G` with `K < M ≤ N` such that in `G ⧸ K` the normal subgroup
`M̄ := M.map (QuotientGroup.mk' K)` is a minimal normal subgroup of `G ⧸ K`, non-solvable, and
perfect (`commutator M̄ = ⊤`), while `QuotientGroup.mk' K x` satisfies
`∀ y ∈ M̄, IsConj (QuotientGroup.mk' K x) (QuotientGroup.mk' K x * y)`. -/
theorem exists_perfect_minimal_normal_quotient_of_not_isSolvable
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {x : G}
    (hconj : ∀ n ∈ N, IsConj x (x * n)) (hnsolv : ¬ Group.IsSolvable N) :
    ∃ (K M : Subgroup G) (hK : K.Normal),
      M.Normal ∧ K < M ∧ M ≤ N ∧
        IsMinimalNormal (M.map (QuotientGroup.mk' K (nN := hK))) ∧
        ¬ Group.IsSolvable (M.map (QuotientGroup.mk' K)) ∧
        commutator (M.map (QuotientGroup.mk' K)) = ⊤ ∧
        (∀ y ∈ M.map (QuotientGroup.mk' K),
          IsConj (QuotientGroup.mk' K x) (QuotientGroup.mk' K x * y)) := by
  -- Step 1: Choose a minimal non-solvable normal subgroup `M ≤ N` and maximal normal `K < M`.
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  let badSet : Set (Subgroup G) :=
    { H : Subgroup G | H.Normal ∧ H ≤ N ∧ ¬ Group.IsSolvable H }
  have hbad_ne : badSet.Nonempty := ⟨N, inferInstance, le_rfl, hnsolv⟩
  obtain ⟨M, ⟨hM_norm, hMN, hM_nsolv⟩, hM_min⟩ := (Set.toFinite badSet).exists_minimal hbad_ne
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    rw [hbot] at hM_nsolv
    exact hM_nsolv inferInstance
  let subSet : Set (Subgroup G) := { H : Subgroup G | H.Normal ∧ H < M }
  have hsub_ne : subSet.Nonempty := ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hM_ne_bot⟩
  obtain ⟨K, ⟨hK_norm, hKM⟩, hK_max⟩ := (Set.toFinite subSet).exists_maximal hsub_ne
  have hK_solv : Group.IsSolvable K := by
    by_contra hK_nsolv
    have hK_bad : K ∈ badSet := ⟨hK_norm, hKM.le.trans hMN, hK_nsolv⟩
    exact hKM.not_ge (hM_min hK_bad hKM.le)
  -- Step 2: Show `M̄ := M.map π` in `G ⧸ K` is a minimal normal subgroup of `G ⧸ K`.
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective K
  let Mbar : Subgroup (G ⧸ K) := M.map π
  have hMbar_norm : Mbar.Normal := Subgroup.Normal.map hM_norm π hπ_surj
  have hMbar_ne_bot : Mbar ≠ ⊥ := by
    intro hbot
    have hle_ker : M ≤ K := by
      intro m hm
      have hπm : π m ∈ Mbar := ⟨m, hm, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hπm
      rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker]
      exact hπm
    exact hKM.not_ge hle_ker
  have hMbar_min : ∀ L : Subgroup (G ⧸ K), L.Normal → L < Mbar → L = ⊥ := by
    intro L hL_norm hLM
    let H : Subgroup G := L.comap π
    have hH_norm : H.Normal := Subgroup.Normal.comap hL_norm π
    have hKH : K ≤ H := by
      rw [← QuotientGroup.ker_mk' K]
      exact MonoidHom.ker_le_comap π L
    have hmapH : H.map π = L := Subgroup.map_comap_eq_self_of_surjective hπ_surj L
    have hHM : H ≤ M := by
      intro g hg
      have hπg : π g ∈ Mbar := hLM.le hg
      obtain ⟨m, hm, hm_eq⟩ := hπg
      have hker : m⁻¹ * g ∈ K := by
        rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker]
        change π (m⁻¹ * g) = 1
        rw [map_mul, map_inv, hm_eq, inv_mul_cancel]
      have hg_eq : g = m * (m⁻¹ * g) := (mul_inv_cancel_left m g).symm
      rw [hg_eq]
      exact M.mul_mem hm (hKM.le hker)
    have hHM_ne : H ≠ M := by
      intro heq
      apply hLM.ne
      rw [← hmapH, heq]
    have hHM_lt : H < M := lt_of_le_of_ne hHM hHM_ne
    have hHK : H ≤ K := hK_max ⟨hH_norm, hHM_lt⟩ hKH
    have hH_eq_K : H = K := le_antisymm hHK hKH
    rw [← hmapH, hH_eq_K, eq_bot_iff]
    rintro y ⟨k, hk, rfl⟩
    have hk_ker : π k = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk' K]
      exact hk
    exact Subgroup.mem_bot.mpr hk_ker
  -- Step 3: Deduce non-solvability, perfection, and conjugate-coset invariance of `M̄`.
  have hMbar_nsolv : ¬ Group.IsSolvable Mbar := by
    intro hsolv
    exact hM_nsolv (isSolvable_of_normal_le_of_map_quotient_isSolvable hKM.le hK_solv hsolv)
  have hMbar_perf : commutator Mbar = ⊤ := by
    have hcomm_norm : ⁅Mbar, Mbar⁆.Normal := Subgroup.commutator_normal Mbar Mbar
    have hcomm_le : ⁅Mbar, Mbar⁆ ≤ Mbar := Mbar.commutator_le_self
    have hcomm_eq : ⁅Mbar, Mbar⁆ = Mbar := by
      by_contra hne
      have hbot : ⁅Mbar, Mbar⁆ = ⊥ :=
        hMbar_min ⁅Mbar, Mbar⁆ hcomm_norm (lt_of_le_of_ne hcomm_le hne)
      have hcommMbar : IsMulCommutative Mbar := Subgroup.commutator_self_eq_bot_iff.mp hbot
      exact hMbar_nsolv inferInstance
    exact Group.isPerfect_def.mp (Subgroup.isPerfect_iff.mpr hcomm_eq)
  have hMbar_conj : ∀ y ∈ Mbar, IsConj (π x) (π x * y) := by
    rintro y ⟨m, hm, rfl⟩
    rw [← map_mul]
    exact π.map_isConj (hconj m (hMN hm))
  exact ⟨K, M, hK_norm, hM_norm, hKM, hMN, ⟨hMbar_norm, hMbar_ne_bot, hMbar_min⟩, hMbar_nsolv,
    hMbar_perf, hMbar_conj⟩

/-- **Exact Equivalence of Guralnick–Navarro Solvability with Absence of Perfect Minimal Normal
Coset Configurations**: Guralnick–Navarro's solvability theorem holds for all finite groups in
`Type u` if and only if no finite group `H : Type u` admits a nontrivial perfect minimal normal
subgroup `M ◁ H` and an element `y : H` such that `∀ m ∈ M, IsConj y (y * m)`. -/
theorem conjugateCoset_solvable_iff_no_perfect_minimal_normal :
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G),
      (∀ n ∈ N, IsConj x (x * n)) → Group.IsSolvable N) ↔
    ∀ (H : Type u) [Group H] [Finite H] (M : Subgroup H) (y : H),
      IsMinimalNormal M → commutator M = ⊤ → ¬ ∀ m ∈ M, IsConj y (y * m) := by
  constructor
  · intro hGN H instG instFin M y hM_min hM_perf hconj
    obtain ⟨hM_norm, hM_ne, _⟩ := hM_min
    have hsolv : Group.IsSolvable M := hGN H M y hconj
    have hnt : Nontrivial M := by
      by_contra hnot_nt
      rw [not_nontrivial_iff_subsingleton] at hnot_nt
      apply hM_ne
      rw [eq_bot_iff]
      intro m hm
      have hm_eq : (⟨m, hm⟩ : M) = 1 := Subsingleton.elim (⟨m, hm⟩ : M) 1
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm_eq)
    have hperf : Group.IsPerfect M := Group.isPerfect_def.mpr hM_perf
    exact Group.IsPerfect.not_isSolvable M hsolv
  · intro hno G instG instFin N instNorm x hconj
    by_contra hnsolv
    obtain ⟨K, M, hK_norm, _, _, _, hmin, _, hperf, hqconj⟩ :=
      exists_perfect_minimal_normal_quotient_of_not_isSolvable N hconj hnsolv
    exact hno (G ⧸ K) (M.map (QuotientGroup.mk' K)) (QuotientGroup.mk' K x) hmin hperf hqconj

end PaperLib.GroupTheory.Coset

end
