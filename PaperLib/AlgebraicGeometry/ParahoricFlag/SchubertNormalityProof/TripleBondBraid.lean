/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism

import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.Algebra.Lie.Presentation.Serre.SingleBond
import TauCeti.Algebra.Lie.Presentation.Serre.TripleBond

/-!
# Orthogonal and triple-bond Weyl braid relations for Serre systems

In any associative rational algebra, the pinned Weyl units `TauCeti.weylUnit` of a Serre system
with nilpotent root operators satisfy the Coxeter braid relations corresponding to every finite
Cartan bond:

* At an orthogonal entry (`CM i j = 0`), the raising and lowering operators at `i` commute with
  those at `j` (or `i = j`), so the corresponding Weyl units commute.
* At a triple bond (`CM i i = 2`, `CM j j = 2`, `CM i j = -1`, `CM j i = -3`, or symmetrically
  `CM i j = -3`, `CM j i = -1`), the pinned Weyl units satisfy the length-six braid relation in the
  unit group of the ambient associative algebra.

As in `TauCeti.Algebra.Lie.Presentation.Serre.SingleBond` and
`TauCeti.Algebra.Lie.Presentation.Serre.DoubleBond`, these are equalities in the unit group itself,
not merely of conjugation actions, and require neither faithfulness nor nonvanishing of the Serre
system. For the triple bond, conjugation by the five-letter alternating word `a b a b a` fixes `E j`
via the four-element `E j`-string of `E i` (whose middle element `⁅E j, ⁅E j, E i⁆⁆` commutes with
both `E i` and `F i`); signed exchange (`IsSerreSystem.neg_swap`) and `IsSl2Triple.weylAut_neg_symm`
transfer the identity to `F j`, and functoriality of the nilpotent exponential upgrades it to
commutation with `b`.

## Main declarations

* `TauCeti.IsSerreSystem.weylUnit_braid_of_cartan_eq_zero`: commutation of pinned Weyl units at a
  zero Cartan entry `CM i j = 0`.
* `TauCeti.IsSerreSystem.weylUnit_braid_of_cartan_eq_neg_three_triple_bond_braid`: length-six braid
  relation for pinned Weyl units at a triple bond (`CM i j = -1`, `CM j i = -3`).
* `TauCeti.IsSerreSystem.weylUnit_braid_of_cartan_eq_neg_three_symm`: symmetric form of the
  length-six braid relation (`CM i j = -3`, `CM j i = -1`).

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 19 and Chapter 6.
* R. W. Carter, *Simple Groups of Lie Type*, §6.4.
-/

public section

namespace TauCeti.IsSerreSystem

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasUniqueDiv.of_module_rat

private theorem commute_of_lie_eq_zero {A : Type*} [Ring A] {x y : A} (h : ⁅x, y⁆ = 0) :
    Commute x y :=
  sub_eq_zero.mp h

variable {B A : Type*} [Ring A] [Algebra ℚ A]
  {CM : Matrix B B ℤ} {H E F : B → A}

private theorem commute_exp_left {x y : A} (hx : IsNilpotent x) (hxy : Commute x y) :
    Commute (IsNilpotent.exp x) y := by
  obtain ⟨n, hn⟩ := hx
  rw [IsNilpotent.exp_eq_sum hn]
  exact Commute.sum_left _ _ _ fun k _ ↦ (hxy.pow_left k).smul_left _

private theorem commute_weylUnit_left {e f x : A}
    (he : IsNilpotent e) (hf : IsNilpotent f)
    (hex : Commute e x) (hfx : Commute f x) :
    Commute (weylUnit he hf : A) x := by
  rw [coe_weylUnit]
  exact ((commute_exp_left he hex).mul_left
    (commute_exp_left hf.neg hfx.neg_left)).mul_left (commute_exp_left he hex)

/-- At a zero Cartan entry `CM i j = 0`, the pinned Weyl units of a Serre system commute in the
unit group of the ambient associative rational algebra. -/
theorem weylUnit_braid_of_cartan_eq_zero (hs : IsSerreSystem ℚ CM H E F)
    {i j : B} (hij : CM i j = 0)
    (hEi : IsNilpotent (E i)) (hFi : IsNilpotent (F i))
    (hEj : IsNilpotent (E j)) (hFj : IsNilpotent (F j)) :
    weylUnit hEi hFi * weylUnit hEj hFj =
      weylUnit hEj hFj * weylUnit hEi hFi := by
  classical
  by_cases hij_eq : i = j
  · subst hij_eq
    rfl
  have hEE : Commute (E i) (E j) := commute_of_lie_eq_zero (hs.lie_E_E_of_eq_zero hij)
  have hFF : Commute (F i) (F j) := commute_of_lie_eq_zero (hs.lie_F_F_of_eq_zero hij)
  have hEF : Commute (E i) (F j) := commute_of_lie_eq_zero (hs.lie_E_F_of_ne i j hij_eq)
  have hFE : Commute (F i) (E j) :=
    (commute_of_lie_eq_zero (hs.lie_E_F_of_ne j i (Ne.symm hij_eq))).symm
  have hEj_comm : Commute (weylUnit hEi hFi : A) (E j) :=
    commute_weylUnit_left hEi hFi hEE hFE
  have hFj_comm : Commute (weylUnit hEi hFi : A) (F j) :=
    commute_weylUnit_left hEi hFi hEF hFF
  exact Units.ext (commute_weylUnit_left hEj hFj hEj_comm.symm hFj_comm.symm).symm.eq

private theorem weylUnit_conj_quintuple_E_of_tripleBond (hs : IsSerreSystem ℚ CM H E F)
    {i j : B} (hii : CM i i = 2) (hjj : CM j j = 2)
    (hij : CM i j = -1) (hji : CM j i = -3)
    (hi : H i ≠ 0) (hj : H j ≠ 0)
    (hEi : IsNilpotent (E i)) (hFi : IsNilpotent (F i))
    (hEj : IsNilpotent (E j)) (hFj : IsNilpotent (F j)) :
    let a := weylUnit hEi hFi
    let b := weylUnit hEj hFj
    ((a * b * a * b * a : Aˣ) : A) * E j * ↑(a * b * a * b * a)⁻¹ = E j := by
  dsimp only
  let a := weylUnit hEi hFi
  let b := weylUnit hEj hFj
  let c (u : Aˣ) := MulSemiringAction.toAlgEquiv ℚ A (ConjAct.toConjAct u)
  have hc (u : Aˣ) (x : A) : c u x = (u : A) * x * ↑u⁻¹ := by
    simp only [c, MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def,
      ConjAct.ofConjAct_toConjAct]
  have hne : i ≠ j := by intro h; subst j; omega
  let x₁ := ⁅E j, E i⁆
  let x₂ := ⁅E j, x₁⁆
  let x₃ := ⁅E j, x₂⁆
  have haEj : c a (E j) = ⁅E i, E j⁆ :=
    hs.weylUnit_conj_E_of_cartan_eq_neg_one hii hij hEi hFi
  have hbEi : c b (E i) = (6⁻¹ : ℚ) • x₃ :=
    hs.weylUnit_conj_of_cartan_eq_neg_three hjj hji hEj hFj
  have haEi : c a (E i) = -F i := by
    simpa only [hc, a, coe_weylUnit, coe_inv_weylUnit] using
      weylUnit_conj_e (hs.isSl2Triple hii hi) hEi hFi
  have hbEj : c b (E j) = -F j := by
    simpa only [hc, b, coe_weylUnit, coe_inv_weylUnit] using
      weylUnit_conj_e (hs.isSl2Triple hjj hj) hEj hFj
  have maplie (u : Aˣ) (x y : A) : c u ⁅x, y⁆ = ⁅c u x, c u y⁆ := by
    simp only [Ring.lie_def, map_sub, map_mul]
  -- Weights and F_j-contractions along the four-element E_j-string of E_i.
  have hFjEj : ⁅F j, E j⁆ = -H j := by
    rw [← lie_skew, hs.lie_E_F_self]
  have hFjEi : ⁅F j, E i⁆ = 0 := by
    rw [← lie_skew, hs.lie_E_F_of_ne i j hne, neg_zero]
  have hFiEj : ⁅F i, E j⁆ = 0 := by
    rw [← lie_skew, hs.lie_E_F_of_ne j i hne.symm, neg_zero]
  have hw1 : ⁅H j, x₁⁆ = -x₁ := by
    rw [leibniz_lie, hs.lie_H_E, hs.lie_H_E]
    simp only [hjj, hji, lie_zsmul, zsmul_lie]
    abel
  have hw2 : ⁅H j, x₂⁆ = x₂ := by
    rw [leibniz_lie, hs.lie_H_E, hw1]
    simp only [hjj, lie_neg, zsmul_lie]
    abel
  have hFx1 : ⁅F j, x₁⁆ = (3 : ℚ) • E i := by
    rw [leibniz_lie, hFjEj, neg_lie, hs.lie_H_E, hFjEi, lie_zero, add_zero, hji]
    norm_num [← Int.cast_smul_eq_zsmul ℚ]
  have hFx2 : ⁅F j, x₂⁆ = (4 : ℚ) • x₁ := by
    rw [leibniz_lie, hFjEj, neg_lie, hw1, hFx1, lie_smul, neg_neg]
    module
  have hFx3 : ⁅F j, x₃⁆ = (3 : ℚ) • x₂ := by
    rw [leibniz_lie, hFjEj, neg_lie, hw2, hFx2, lie_smul]
    module
  -- The middle root vector x₂ commutes with both E_i and F_i, so conjugation by a fixes it.
  have hEix1 : ⁅E i, x₁⁆ = 0 := by
    rw [show x₁ = -⁅E i, E j⁆ from (lie_skew (E j) (E i)).symm, lie_neg,
      hs.lie_E_lie_E_E_of_eq_neg_one hij, neg_zero]
  have hEix2 : ⁅E i, x₂⁆ = 0 := by
    rw [leibniz_lie, hEix1, lie_zero, add_zero,
      show ⁅E i, E j⁆ = -x₁ from (lie_skew (E i) (E j)).symm, neg_lie, lie_self, neg_zero]
  have hFix1 : ⁅F i, x₁⁆ = -E j := by
    have hFiEi : ⁅F i, E i⁆ = -H i := by rw [← lie_skew, hs.lie_E_F_self]
    rw [leibniz_lie, hFiEj, zero_lie, zero_add, hFiEi, lie_neg, ← lie_skew (E j) (H i),
      neg_neg, hs.lie_H_E, hij, neg_one_zsmul]
  have hFix2 : ⁅F i, x₂⁆ = 0 := by
    rw [leibniz_lie, hFiEj, zero_lie, zero_add, hFix1, lie_neg, lie_self, neg_zero]
  have hax2 : c a x₂ = x₂ := by
    have hcomm := commute_weylUnit_left hEi hFi
      (commute_of_lie_eq_zero hEix2) (commute_of_lie_eq_zero hFix2)
    rw [hc, hcomm.eq, mul_assoc, Units.mul_inv, mul_one]
  -- Track E_j through the five alternating Weyl conjugations.
  have h12 : c b (c a (E j)) = (2⁻¹ : ℚ) • x₂ := by
    rw [haEj, maplie, hbEi, hbEj, smul_lie, lie_neg, ← lie_skew x₃ (F j), neg_neg, hFx3,
      smul_smul]
    norm_num
  have hbx2 : c b x₂ = (2 : ℚ) • x₁ := by
    rw [show x₂ = ⁅E j, ⁅E j, E i⁆⁆ from rfl, maplie, maplie, hbEj, hbEi, lie_smul, lie_smul,
      neg_lie, neg_lie, lie_neg, neg_neg, hFx3, lie_smul, hFx2, smul_smul, smul_smul]
    norm_num
  have hax1 : c a x₁ = E j := by
    rw [show x₁ = ⁅E j, E i⁆ from rfl, maplie, haEj, haEi, ← lie_skew (E i) (E j),
      neg_lie, lie_neg, neg_neg, hs.lie_lie_E_E_F_of_ne hne.symm]
    simp [hij]
  have hfix : c a (c b (c a (c b (c a (E j))))) = E j := by
    rw [h12, map_smul, hax2, map_smul, hbx2, smul_smul]
    norm_num [hax1]
  simpa only [hc, Units.val_mul, Units.val_inv, mul_inv_rev, mul_assoc] using hfix

/-- At a triple bond (`CM i j = -1`, `CM j i = -3`), the pinned Weyl units satisfy the length-six
braid relation in the unit group of an associative rational algebra. Only the four root operators
at the two nodes need be nilpotent; no faithfulness or nonvanishing assumption is required. -/
theorem weylUnit_braid_of_cartan_eq_neg_three_triple_bond_braid (hs : IsSerreSystem ℚ CM H E F)
    {i j : B} (hii : CM i i = 2) (hjj : CM j j = 2)
    (hij : CM i j = -1) (hji : CM j i = -3)
    (hEi : IsNilpotent (E i)) (hFi : IsNilpotent (F i))
    (hEj : IsNilpotent (E j)) (hFj : IsNilpotent (F j)) :
    weylUnit hEi hFi * weylUnit hEj hFj * weylUnit hEi hFi * weylUnit hEj hFj *
        weylUnit hEi hFi * weylUnit hEj hFj =
      weylUnit hEj hFj * weylUnit hEi hFi * weylUnit hEj hFj * weylUnit hEi hFi *
        weylUnit hEj hFj * weylUnit hEi hFi := by
  let a := weylUnit hEi hFi
  let b := weylUnit hEj hFj
  let c (u : Aˣ) := MulSemiringAction.toAlgEquiv ℚ A (ConjAct.toConjAct u)
  have hc (u : Aˣ) (x : A) : c u x = (u : A) * x * ↑u⁻¹ := by
    simp only [c, MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def,
      ConjAct.ofConjAct_toConjAct]
  -- Degenerate Serre systems are allowed: a zero Cartan operator kills the entire bond.
  by_cases hj : H j = 0
  · have hEi0 : E i = 0 := hs.E_eq_zero_of_H_eq_zero hj (by omega : CM j i ≠ 0)
    have hFi0 : F i = 0 := hs.F_eq_zero_of_H_eq_zero hj (by omega : CM j i ≠ 0)
    have hi0 : H i = 0 := by rw [← hs.lie_E_F_self i, hEi0, zero_lie]
    have hEj0 : E j = 0 := hs.E_eq_zero_of_H_eq_zero hi0 (by omega : CM i j ≠ 0)
    have hFj0 : F j = 0 := hs.F_eq_zero_of_H_eq_zero hi0 (by omega : CM i j ≠ 0)
    apply Units.ext
    simp [hEi0, hFi0, hEj0, hFj0]
  have hi : H i ≠ 0 := by
    intro hi
    have hEj0 : E j = 0 := hs.E_eq_zero_of_H_eq_zero hi (by omega : CM i j ≠ 0)
    exact hj (by rw [← hs.lie_E_F_self j, hEj0, zero_lie])
  have hE : c a (c b (c a (c b (c a (E j))))) = E j := by
    simpa only [hc, Units.val_mul, Units.val_inv, mul_inv_rev, mul_assoc] using
      hs.weylUnit_conj_quintuple_E_of_tripleBond hii hjj hij hji hi hj hEi hFi hEj hFj
  -- Signed exchange preserves each Weyl conjugation, transferring the identity to F_j.
  have hcneg {k : B} (hkk : CM k k = 2) (hk : H k ≠ 0)
      (hEk : IsNilpotent (E k)) (hFk : IsNilpotent (F k)) :
      c (weylUnit hFk.neg hEk.neg) = c (weylUnit hEk hFk) := by
    ext x
    rw [hc, hc, ← weylAut_apply_eq_weylUnit_conj (K := ℚ)
      (hs.isSl2Triple hkk hk).neg_symm, ← weylAut_apply_eq_weylUnit_conj (K := ℚ)
      (hs.isSl2Triple hkk hk)]
    exact (hs.isSl2Triple hkk hk).weylAut_neg_symm _ _ _ _ x
  have hF : c a (c b (c a (c b (c a (F j))))) = F j := by
    have h : c (weylUnit hFi.neg hEi.neg)
        (c (weylUnit hFj.neg hEj.neg)
          (c (weylUnit hFi.neg hEi.neg)
            (c (weylUnit hFj.neg hEj.neg)
              (c (weylUnit hFi.neg hEi.neg) (-F j))))) = -F j := by
      simpa only [hc, Units.val_mul, Units.val_inv, mul_inv_rev, mul_assoc] using
        hs.neg_swap.weylUnit_conj_quintuple_E_of_tripleBond hii hjj hij hji
          (neg_ne_zero.mpr hi) (neg_ne_zero.mpr hj) hFi.neg hEi.neg hFj.neg hEj.neg
    rw [hcneg hii hi hEi hFi, hcneg hjj hj hEj hFj] at h
    simpa only [map_neg, neg_inj] using h
  -- Exponentiating upgrades operator fixation to commutation with the Weyl unit b itself.
  let d := (c a).toRingHom.comp ((c b).toRingHom.comp ((c a).toRingHom.comp
    ((c b).toRingHom.comp (c a).toRingHom)))
  have hdE : d (E j) = E j := hE
  have hdF : d (F j) = F j := hF
  have hd : d (b : A) = (b : A) := by
    simp only [b, coe_weylUnit, map_mul, hEj.map_exp d, hFj.neg.map_exp d,
      map_neg, hdE, hdF]
  have hu : (a * b * a * b * a) * b * (a * b * a * b * a)⁻¹ = b := by
    apply Units.ext
    simpa only [d, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_toRingEquiv, hc, Units.val_mul, Units.val_inv, mul_inv_rev, mul_assoc] using hd
  calc
    _ = b * (a * b * a * b * a) := mul_inv_eq_iff_eq_mul.mp hu
    _ = _ := by simp only [a, b, mul_assoc]

/-- Symmetric form of `weylUnit_braid_of_cartan_eq_neg_three_triple_bond_braid` for a triple bond
oriented with `CM i j = -3` and `CM j i = -1`. -/
theorem weylUnit_braid_of_cartan_eq_neg_three_symm (hs : IsSerreSystem ℚ CM H E F)
    {i j : B} (hii : CM i i = 2) (hjj : CM j j = 2)
    (hij : CM i j = -3) (hji : CM j i = -1)
    (hEi : IsNilpotent (E i)) (hFi : IsNilpotent (F i))
    (hEj : IsNilpotent (E j)) (hFj : IsNilpotent (F j)) :
    weylUnit hEi hFi * weylUnit hEj hFj * weylUnit hEi hFi * weylUnit hEj hFj *
        weylUnit hEi hFi * weylUnit hEj hFj =
      weylUnit hEj hFj * weylUnit hEi hFi * weylUnit hEj hFj * weylUnit hEi hFi *
        weylUnit hEj hFj * weylUnit hEi hFi :=
  (hs.weylUnit_braid_of_cartan_eq_neg_three_triple_bond_braid hjj hii hji hij hEj hFj hEi hFi).symm

end TauCeti.IsSerreSystem
