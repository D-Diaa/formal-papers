/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semidihedral Group `SD_{2^{a+4}}` and Mod-`2` Group-Algebra Relations

Defines the semidihedral `2`-groups `SemidihedralGroup a` of order `2^{a+4}` (`m = 2^{a+3} ≥ 8`,
`r = 2^{a+2} - 1`), their elementary abelian `C_2 × C_2` subgroup `t2ToSd a : KleinTwo →*
SemidihedralGroup a`, and establishes the mod-`2` group-algebra identities and exactness kernel
characterizations (`sdX_sq`, `sdA_mul_sdX_add`, `sdDg_pow_eq_sdNg`, `sd_ker_mul_sdDg`,
`sd_ker_mul_sdDs`, `sd_ker_mul_sdNg`, `sd_exists_preimage_aug`) supporting the Wall projective
resolution in `SemidihedralRes`.

## References

* C. T. C. Wall, *Resolutions for extensions of groups*, Proc. Cambridge Philos. Soc. **57**
  (1961), 251–255.
* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Section 9.
-/

public noncomputable section

open PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralAlg

/-! ### 1. Semidihedral Group `SD_{2^{a+4}}` and Subgroup `T_2 ≃ C_2 × C_2` -/

/-- The semidihedral group
`SD_{2^{a+4}} = ⟨g, s | g^{2^{a+3}} = s^2 = 1, s g s = g^{2^{a+2} - 1}⟩`
represented in normal form `s^e * g^i` (`\label{def:sct-smt-sd}`). -/
@[ext]
structure SemidihedralGroup (a : ℕ) where
  /-- Parity bit `e ∈ {false, true}` for the involution factor `s^e`. -/
  e : Bool
  /-- Cyclic exponent `i ∈ ZMod (2 ^ (a + 3))` for the generator `g^i`. -/
  i : ZMod (2 ^ (a + 3))

/-- Semidihedral conjugation multiplier `r = 2^{a+2} - 1 ∈ ZMod (2^{a+3})`. -/
@[expose] def sdR (a : ℕ) : ZMod (2 ^ (a + 3)) :=
  ((2 ^ (a + 2) - 1 : ℕ) : ZMod (2 ^ (a + 3)))

theorem sdR_sq (a : ℕ) : sdR a * sdR a = 1 := by
  have h1 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_pow _ _ (by decide)
  have h1' : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
  have hnat : (2 ^ (a + 2) - 1) * (2 ^ (a + 2) - 1) = (2 ^ (a + 1) - 1) * 2 ^ (a + 3) + 1 := by
    zify [h1, h1']
    have h2 : (2 : ℤ) ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
    have h3 : (2 : ℤ) ^ (a + 3) = 4 * 2 ^ (a + 1) := by ring
    rw [h2, h3]; ring
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ (a + 3)))) hnat
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, mul_zero, zero_add]
    at hcast
  exact hcast

theorem sdR_mul_half (a : ℕ) :
    sdR a * ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) =
      ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) := by
  have h1 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_pow _ _ (by decide)
  have h1' : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
  have hnat : (2 ^ (a + 2) - 1) * 2 ^ (a + 2) = (2 ^ (a + 1) - 1) * 2 ^ (a + 3) + 2 ^ (a + 2) := by
    zify [h1, h1']
    have h2 : (2 : ℤ) ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
    have h3 : (2 : ℤ) ^ (a + 3) = 4 * 2 ^ (a + 1) := by ring
    rw [h2, h3]; ring
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ (a + 3)))) hnat
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, mul_zero, zero_add] at hcast
  exact hcast

theorem half_add_half (a : ℕ) :
    ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) +
      ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) = 0 := by
  have hnat : 2 ^ (a + 2) + 2 ^ (a + 2) = 2 ^ (a + 3) := by ring
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ (a + 3)))) hnat
  simpa only [Nat.cast_add, ZMod.natCast_self] using hcast

private lemma sdR_mul_two_mul (a k : ℕ) :
    sdR a * ((2 * k : ℕ) : ZMod (2 ^ (a + 3))) = -((2 * k : ℕ) : ZMod (2 ^ (a + 3))) := by
  have h1 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_pow _ _ (by decide)
  have hnat : (2 ^ (a + 2) - 1) * (2 * k) + 2 * k = k * 2 ^ (a + 3) := by
    zify [h1]; ring
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ (a + 3)))) hnat
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero] at hcast
  exact eq_neg_of_add_eq_zero_left (by simpa [sdR] using hcast)

private lemma sdR_mul_odd (a k : ℕ) :
    sdR a * ((2 * k + 1 : ℕ) : ZMod (2 ^ (a + 3))) =
      -((2 ^ (a + 2) + (2 * k + 1) : ℕ) : ZMod (2 ^ (a + 3))) := by
  have h1 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_pow _ _ (by decide)
  have hnat : (2 ^ (a + 2) - 1) * (2 * k + 1) + (2 ^ (a + 2) + (2 * k + 1)) =
      (k + 1) * 2 ^ (a + 3) := by
    zify [h1]; ring
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ (a + 3)))) hnat
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero] at hcast
  exact eq_neg_of_add_eq_zero_left (by simpa [sdR] using hcast)

instance instGroupSemidihedralGroup (a : ℕ) : Group (SemidihedralGroup a) where
  mul x y := ⟨xor x.e y.e, (if y.e then sdR a * x.i else x.i) + y.i⟩
  one := ⟨false, 0⟩
  inv x := ⟨x.e, if x.e then -(sdR a * x.i) else -x.i⟩
  mul_assoc x y z := by
    rcases x with ⟨ex, ix⟩; rcases y with ⟨ey, iy⟩; rcases z with ⟨ez, iz⟩
    apply SemidihedralGroup.ext
    · cases ex <;> cases ey <;> cases ez <;> rfl
    · cases ey <;> cases ez
      · change (ix + iy) + iz = ix + (iy + iz); ring
      · change sdR a * (ix + iy) + iz = sdR a * ix + (sdR a * iy + iz); ring
      · change (sdR a * ix + iy) + iz = sdR a * ix + (iy + iz); ring
      · change sdR a * (sdR a * ix + iy) + iz = ix + (sdR a * iy + iz)
        rw [mul_add, ← mul_assoc, sdR_sq, one_mul, add_assoc]
  one_mul x := by
    rcases x with ⟨ex, ix⟩
    apply SemidihedralGroup.ext
    · cases ex <;> rfl
    · cases ex <;> (change (if _ then sdR a * 0 else 0) + ix = ix; simp)
  mul_one x := by
    rcases x with ⟨ex, ix⟩
    apply SemidihedralGroup.ext
    · cases ex <;> rfl
    · change ix + 0 = ix; simp
  inv_mul_cancel x := by
    rcases x with ⟨ex, ix⟩
    apply SemidihedralGroup.ext
    · cases ex <;> rfl
    · cases ex
      · change -ix + ix = 0; simp
      · change sdR a * -(sdR a * ix) + ix = 0
        rw [mul_neg, ← mul_assoc, sdR_sq, one_mul, neg_add_cancel]

private theorem sd_mul_e (a : ℕ) (x y : SemidihedralGroup a) : (x * y).e = xor x.e y.e := rfl

private theorem sd_mul_i (a : ℕ) (x y : SemidihedralGroup a) :
    (x * y).i = (if y.e then sdR a * x.i else x.i) + y.i := rfl

/-- Underlying-set equivalence `SemidihedralGroup a ≃ Bool × ZMod (2^{a+3})`. -/
@[expose] def sdEquivProd (a : ℕ) : SemidihedralGroup a ≃ Bool × ZMod (2 ^ (a + 3)) where
  toFun x := (x.e, x.i)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def zmodFinEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod n)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

instance instFintypeSemidihedralGroup (a : ℕ) : Fintype (SemidihedralGroup a) :=
  Fintype.ofEquiv _ (sdEquivProd a).symm

instance instDecidableEqSemidihedralGroup (a : ℕ) : DecidableEq (SemidihedralGroup a) :=
  (sdEquivProd a).decidableEq

theorem natCard_semidihedralGroup (a : ℕ) :
    Nat.card (SemidihedralGroup a) = 2 ^ (a + 4) := by
  rw [Nat.card_congr (sdEquivProd a), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_bool, ZMod.card]
  ring

/-- Cyclic generator `g = (false, 1)` of `SemidihedralGroup a`. -/
@[expose] def sdG (a : ℕ) : SemidihedralGroup a := ⟨false, 1⟩

/-- Involution generator `s = (true, 0)` of `SemidihedralGroup a`. -/
@[expose] def sdS (a : ℕ) : SemidihedralGroup a := ⟨true, 0⟩

/-- Central involution `z = g^{2^{a+2}}` of `SemidihedralGroup a`. -/
@[expose] def sdZ (a : ℕ) : SemidihedralGroup a :=
  ⟨false, ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3)))⟩

theorem sdG_pow (a n : ℕ) : sdG a ^ n = ⟨false, (n : ZMod (2 ^ (a + 3)))⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply SemidihedralGroup.ext
    · rfl
    · simp only [Nat.cast_zero]; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply SemidihedralGroup.ext
    · rfl
    · change (n : ZMod (2 ^ (a + 3))) + 1 = ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))
      simp

theorem sdS_mul_sdS (a : ℕ) : sdS a * sdS a = 1 := by
  apply SemidihedralGroup.ext
  · rfl
  · change sdR a * 0 + 0 = 0; simp

theorem sdZ_mul_sdZ (a : ℕ) : sdZ a * sdZ a = 1 := by
  apply SemidihedralGroup.ext
  · rfl
  · change ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) +
        ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) = 0
    exact half_add_half a

theorem sdS_mul_sdZ (a : ℕ) : sdS a * sdZ a = sdZ a * sdS a := by
  apply SemidihedralGroup.ext
  · rfl
  · change (0 : ZMod (2 ^ (a + 3))) + ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) =
      sdR a * ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) + 0
    rw [zero_add, add_zero, sdR_mul_half]

theorem sd_mul_s (a : ℕ) (e : Bool) (i : ZMod (2 ^ (a + 3))) :
    (⟨e, i⟩ : SemidihedralGroup a) * sdS a = ⟨!e, sdR a * i⟩ := by
  apply SemidihedralGroup.ext
  · cases e <;> rfl
  · change sdR a * i + 0 = sdR a * i; rw [add_zero]

theorem sd_s_mul (a : ℕ) (e : Bool) (i : ZMod (2 ^ (a + 3))) :
    sdS a * (⟨e, i⟩ : SemidihedralGroup a) = ⟨!e, i⟩ := by
  apply SemidihedralGroup.ext
  · cases e <;> rfl
  · cases e <;> (change (if _ then sdR a * 0 else 0) + i = i; simp)

theorem sd_mul_g (a : ℕ) (e : Bool) (i : ZMod (2 ^ (a + 3))) :
    (⟨e, i⟩ : SemidihedralGroup a) * sdG a = ⟨e, i + 1⟩ := by
  apply SemidihedralGroup.ext
  · cases e <;> rfl
  · rfl

/-- Elementary abelian subgroup `T_2 = Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`
embedded into `SemidihedralGroup a` via `(s, z) ↦ (sdS a, sdZ a)` (`\label{def:sct-smt-t2}`). -/
abbrev KleinTwo : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- Canonical inclusion `KleinTwo →* SemidihedralGroup a` (`\label{def:sct-smt-t2}`). -/
@[expose] def t2ToSd (a : ℕ) : KleinTwo →* SemidihedralGroup a where
  toFun p :=
    ⟨p.1.toAdd = 1, if p.2.toAdd = 1 then ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) else 0⟩
  map_one' := by
    apply SemidihedralGroup.ext
    · change decide ((0 : ZMod 2) = 1) = false; decide
    · change (if (0 : ZMod 2) = 1 then ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) else 0) = 0; simp
  map_mul' p q := by
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    have hp1 : p1 = Multiplicative.ofAdd (0 : ZMod 2) ∨
        p1 = Multiplicative.ofAdd (1 : ZMod 2) := by
      generalize h : p1.toAdd = x; fin_cases x
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hp2 : p2 = Multiplicative.ofAdd (0 : ZMod 2) ∨
        p2 = Multiplicative.ofAdd (1 : ZMod 2) := by
      generalize h : p2.toAdd = x; fin_cases x
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hq1 : q1 = Multiplicative.ofAdd (0 : ZMod 2) ∨
        q1 = Multiplicative.ofAdd (1 : ZMod 2) := by
      generalize h : q1.toAdd = x; fin_cases x
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hq2 : q2 = Multiplicative.ofAdd (0 : ZMod 2) ∨
        q2 = Multiplicative.ofAdd (1 : ZMod 2) := by
      generalize h : q2.toAdd = x; fin_cases x
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;>
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
      (apply SemidihedralGroup.ext
       · simp [sd_mul_e]
       · simp only [sd_mul_i, Prod.mk_mul_mk, toAdd_mul, toAdd_ofAdd, add_zero, zero_add,
           zmod2_one_add_one, zero_ne_one, ↓reduceIte, decide_false, decide_true,
           Bool.false_eq_true, mul_zero, sdR_mul_half, half_add_half])

/-! ### 2. Mod-`2` Group-Algebra Identities in `𝔽_2[SD_{2^{a+4}}]` -/

/-- Mod-`2` group algebra `𝔽_2[SD_{2^{a+4}}]`. -/
abbrev SdAlg (a : ℕ) := MonoidAlgebra (ZMod 2) (SemidihedralGroup a)

/-- Augmentation difference `D_s = 1 + s ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdDs (a : ℕ) : SdAlg a := 1 + maSingle (sdS a)

/-- Augmentation difference `D_g = 1 + g ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdDg (a : ℕ) : SdAlg a := 1 + maSingle (sdG a)

/-- Central augmentation difference `D_z = 1 + z ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdDz (a : ℕ) : SdAlg a := 1 + maSingle (sdZ a)

/-- Cyclic subgroup norm `N_g = ∑_i g^i ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdNg (a : ℕ) : SdAlg a :=
  ∑ i : ZMod (2 ^ (a + 3)), maSingle (⟨false, i⟩ : SemidihedralGroup a)

/-- Truncated cyclic sum `T_r = ∑_{i < 2^{a+2} - 1} g^i ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdTr (a : ℕ) : SdAlg a :=
  ∑ i ∈ Finset.range (2 ^ (a + 2) - 1),
    maSingle (⟨false, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)

/-- Resolution element `X = 1 + s · T_r ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdX (a : ℕ) : SdAlg a := 1 + maSingle (sdS a) * sdTr a

/-- Odd-exponent cyclic sum `Q_r = ∑_{k < 2^{a+1} - 1} g^{2k+1} ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdQr (a : ℕ) : SdAlg a :=
  ∑ k ∈ Finset.range (2 ^ (a + 1) - 1),
    maSingle (⟨false, ((2 * k + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)

/-- Half-cycle sum `A = ∑_{i < 2^{a+2}} g^i ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdA (a : ℕ) : SdAlg a :=
  ∑ i ∈ Finset.range (2 ^ (a + 2)),
    maSingle (⟨false, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)

/-- Even-exponent half-cycle sum `B = ∑_{k < 2^{a+1}} g^{2k} ∈ 𝔽_2[SD_{2^{a+4}}]`. -/
@[expose] def sdB (a : ℕ) : SdAlg a :=
  ∑ k ∈ Finset.range (2 ^ (a + 1)),
    maSingle (⟨false, ((2 * k : ℕ) : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)

@[simp] theorem sdZ_e (a : ℕ) : (sdZ a).e = false := rfl

@[simp] theorem sdZ_i (a : ℕ) :
    (sdZ a).i = ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) := rfl

@[simp] theorem maAug_sdDs (a : ℕ) : maAug (sdDs a) = 0 := by
  simp [sdDs, maAug_single, zmod2_one_add_one]

@[simp] theorem maAug_sdDg (a : ℕ) : maAug (sdDg a) = 0 := by
  simp [sdDg, maAug_single, zmod2_one_add_one]

@[simp] theorem maAug_sdDz (a : ℕ) : maAug (sdDz a) = 0 := by
  simp [sdDz, maAug_single, zmod2_one_add_one]

@[simp] theorem maAug_sdNg (a : ℕ) : maAug (sdNg a) = 0 := by
  simp only [sdNg, map_sum, maAug_single, Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [show 2 ^ (a + 3) = 2 * 2 ^ (a + 2) by ring, mul_nsmul, two_nsmul, zmod2_one_add_one,
    smul_zero]

@[simp] theorem maAug_sdX (a : ℕ) : maAug (sdX a) = 0 := by
  simp only [sdX, sdTr, map_add, map_one, map_mul, maAug_single, one_mul, map_sum,
    Finset.sum_const, Finset.card_range]
  have h1 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_pow _ _ (by decide)
  have hodd : ∃ t, 2 ^ (a + 2) - 1 = 2 * t + 1 :=
    ⟨2 ^ (a + 1) - 1, by
      have h0 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
      have : 2 ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
      omega⟩
  obtain ⟨t, ht⟩ := hodd
  rw [ht, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, zmod2_one_add_one, smul_zero, zero_add,
    zmod2_one_add_one]

@[simp] theorem maAug_sdQr (a : ℕ) : maAug (sdQr a) = 1 := by
  simp only [sdQr, map_sum, maAug_single, Finset.sum_const, Finset.card_range]
  have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
  have hodd : ∃ t, 2 ^ (a + 1) - 1 = 2 * t + 1 :=
    ⟨2 ^ a - 1, by
      have h0 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega⟩
  obtain ⟨t, ht⟩ := hodd
  rw [ht, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, zmod2_one_add_one, smul_zero, zero_add]

@[simp] theorem maAug_sdA (a : ℕ) : maAug (sdA a) = 0 := by
  simp only [sdA, map_sum, maAug_single, Finset.sum_const, Finset.card_range]
  rw [show 2 ^ (a + 2) = 2 * 2 ^ (a + 1) by ring, mul_nsmul, two_nsmul, zmod2_one_add_one,
    smul_zero]

@[simp] theorem maAug_sdB (a : ℕ) : maAug (sdB a) = 0 := by
  simp only [sdB, map_sum, maAug_single, Finset.sum_const, Finset.card_range]
  rw [show 2 ^ (a + 1) = 2 * 2 ^ a by ring, mul_nsmul, two_nsmul, zmod2_one_add_one, smul_zero]

theorem sdDs_mul_sdNg_eq_sum (a : ℕ) :
    sdDs a * sdNg a = ∑ g : SemidihedralGroup a, maSingle g := by
  simp only [sdDs, sdNg, add_mul, one_mul, Finset.mul_sum, maSingle_mul, sd_s_mul]
  conv_rhs =>
    rw [Fintype.sum_equiv (sdEquivProd a) (fun g ↦ maSingle g)
      (fun p : Bool × ZMod (2 ^ (a + 3)) ↦ maSingle (⟨p.1, p.2⟩ : SemidihedralGroup a))
      (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rw [Finset.sum_add_distrib]; rfl

theorem sdDz_mul_sdA_comm (a : ℕ) : sdDz a * sdA a = sdA a * sdDz a := by
  rw [sdDz, sdA, add_mul, mul_add, one_mul, mul_one]; congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [maSingle_mul, maSingle_mul]; congr 1; apply SemidihedralGroup.ext; · rfl
  · change ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) + (i : ZMod (2 ^ (a + 3))) =
      (i : ZMod (2 ^ (a + 3))) + ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3)))
    ring

theorem maSingle_sdS_mul_sdDs (a : ℕ) :
    maSingle (sdS a) * sdDs a = sdDs a * maSingle (sdS a) := by
  simp only [sdDs, mul_add, add_mul, mul_one, one_mul]

theorem sdDz_mul_maSingle_sdS (a : ℕ) :
    sdDz a * maSingle (sdS a) = maSingle (sdS a) * sdDz a := by
  simp only [sdDz, add_mul, mul_add, one_mul, mul_one, maSingle_mul, sdS_mul_sdZ]

theorem sdDs_eq_one_add (a : ℕ) : sdDs a = 1 + maSingle (sdS a) := rfl

theorem sdDz_eq_one_add (a : ℕ) : sdDz a = 1 + maSingle (sdZ a) := rfl

theorem sdDs_sq (a : ℕ) : sdDs a * sdDs a = 0 := by
  simp only [sdDs, add_mul, mul_add, one_mul, mul_one, maSingle_mul, sdS_mul_sdS, maSingle_one]
  calc (1 + maSingle (sdS a)) + (maSingle (sdS a) + 1)
      = (1 + 1) + (maSingle (sdS a) + maSingle (sdS a)) := by abel
    _ = 0 := by rw [ma_add_self, ma_add_self, add_zero]

theorem sdDg_mul_sdNg (a : ℕ) : sdDg a * sdNg a = 0 := by
  have hshift : maSingle (sdG a) * sdNg a = sdNg a := by
    simp only [sdNg, Finset.mul_sum, maSingle_mul]
    exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod (2 ^ (a + 3)))) _ _ fun _ ↦ rfl
  simp only [sdDg, add_mul, one_mul, hshift, ma_add_self]

theorem sdNg_mul_sdDg (a : ℕ) : sdNg a * sdDg a = 0 := by
  have hshift : sdNg a * maSingle (sdG a) = sdNg a := by
    simp only [sdNg, Finset.sum_mul, maSingle_mul]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 ^ (a + 3)))) _ _ fun _ ↦ rfl
  simp only [sdDg, mul_add, mul_one, hshift, ma_add_self]

private lemma sdNg_mul_single_g (a : ℕ) (j : ZMod (2 ^ (a + 3))) :
    sdNg a * maSingle (⟨false, j⟩ : SemidihedralGroup a) = sdNg a := by
  simp only [sdNg, Finset.sum_mul, maSingle_mul]
  exact Fintype.sum_equiv (Equiv.addRight j) _ _ fun _ ↦ rfl

private lemma sdNg_mul_s (a : ℕ) : sdNg a * maSingle (sdS a) = maSingle (sdS a) * sdNg a := by
  simp only [sdNg, Finset.sum_mul, Finset.mul_sum, maSingle_mul, sd_mul_s, sd_s_mul]
  let e : ZMod (2 ^ (a + 3)) ≃ ZMod (2 ^ (a + 3)) :=
    { toFun := fun i ↦ sdR a * i
      invFun := fun i ↦ sdR a * i
      left_inv := fun i ↦ by dsimp only; rw [← mul_assoc, sdR_sq, one_mul]
      right_inv := fun i ↦ by dsimp only; rw [← mul_assoc, sdR_sq, one_mul] }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

theorem sdNg_mul_sdX (a : ℕ) : sdNg a * sdX a = sdDs a * sdNg a := by
  simp only [sdX, sdDs, mul_add, add_mul, mul_one, one_mul, ← mul_assoc, sdNg_mul_s]
  congr 1
  rw [mul_assoc]
  have hTr : sdNg a * sdTr a = sdNg a := by
    simp only [sdTr, Finset.mul_sum, sdNg_mul_single_g, Finset.sum_const, Finset.card_range]
    have hodd : ∃ t, 2 ^ (a + 2) - 1 = 2 * t + 1 :=
      ⟨2 ^ (a + 1) - 1, by
        have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
        zify [h1, show 1 ≤ 2 ^ (a + 2) from Nat.one_le_pow _ _ (by decide)]
        have h2 : (2 : ℤ) ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
        rw [h2]; ring⟩
    obtain ⟨t, ht⟩ := hodd
    rw [ht, succ_nsmul, mul_nsmul, two_nsmul, ma_add_self, smul_zero, zero_add]
  rw [hTr]

private lemma sdDg_mul_sdTr (a : ℕ) :
    sdDg a * sdTr a = 1 + maSingle (⟨false, sdR a⟩ : SemidihedralGroup a) := by
  have hsum : ∀ n : ℕ, (1 + maSingle (sdG a)) *
      (∑ i ∈ Finset.range n,
        maSingle (⟨false, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)) =
      1 + maSingle (⟨false, (n : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) := by
    intro n; induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero,
        show (⟨false, (0 : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) = 1 from rfl,
        maSingle_one, ma_add_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, maSingle_mul]
      have hstep : sdG a * (⟨false, (n : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) =
          ⟨false, ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ := by
        apply SemidihedralGroup.ext; · rfl
        · change (1 : ZMod (2 ^ (a + 3))) + (n : ZMod (2 ^ (a + 3))) = _
          simp [add_comm]
      rw [hstep]
      calc (1 + maSingle (⟨false, (n : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)) +
            (maSingle ⟨false, (n : ZMod (2 ^ (a + 3)))⟩ +
              maSingle ⟨false, ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩)
          = 1 + (maSingle (⟨false, (n : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) +
              maSingle ⟨false, (n : ZMod (2 ^ (a + 3)))⟩) +
              maSingle ⟨false, ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ := by abel
        _ = 1 + maSingle ⟨false, ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ := by
              rw [ma_add_self, add_zero]
  simpa only [sdDg, sdTr, sdR] using hsum (2 ^ (a + 2) - 1)

theorem sdA_mul_sdDg (a : ℕ) : sdA a * sdDg a = sdDz a := by
  have hcomm : ∀ u : SdAlg a,
      (∀ g, u.coeff g ≠ 0 → g.e = false) → u * sdDg a = sdDg a * u := by
    intro u hu
    rw [ma_sum_coeff u, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases h0 : u.coeff g = 0
    · simp [h0]
    · have he := hu g h0
      rw [smul_mul_assoc, mul_smul_comm]; congr 1
      simp only [sdDg, mul_add, add_mul, mul_one, one_mul, maSingle_mul]
      congr 1; congr 1
      rcases g with ⟨e, i⟩; subst he
      apply SemidihedralGroup.ext; · rfl
      · change i + 1 = 1 + i; ring
  have hsum : ∀ n : ℕ, (1 + maSingle (sdG a)) *
      (∑ i ∈ Finset.range n,
        maSingle (⟨false, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)) =
      1 + maSingle (⟨false, (n : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) := by
    intro n; induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero,
        show (⟨false, (0 : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) = 1 from rfl,
        maSingle_one, ma_add_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, maSingle_mul]
      have hstep : sdG a * (⟨false, (n : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) =
          ⟨false, ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ := by
        apply SemidihedralGroup.ext; · rfl
        · change (1 : ZMod (2 ^ (a + 3))) + (n : ZMod (2 ^ (a + 3))) = _; simp [add_comm]
      rw [hstep]
      calc (1 + maSingle (⟨false, (n : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)) +
            (maSingle ⟨false, (n : ZMod (2 ^ (a + 3)))⟩ +
              maSingle ⟨false, ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩)
          = 1 + (maSingle (⟨false, (n : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) +
              maSingle ⟨false, (n : ZMod (2 ^ (a + 3)))⟩) +
              maSingle ⟨false, ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ := by abel
        _ = 1 + maSingle ⟨false, ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ := by
              rw [ma_add_self, add_zero]
  have hAcomm : sdA a * sdDg a = sdDg a * sdA a := hcomm (sdA a) fun g hg ↦ by
    by_contra hne
    have hzero : (sdA a).coeff g = 0 := by
      simp only [sdA, MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom g) _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne' : (⟨false, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) ≠ g := fun h ↦
        hne (by rw [← h])
      simp [maSingle_coeff, hne']
    exact hg hzero
  rw [hAcomm]; exact hsum (2 ^ (a + 2))

theorem sdA_mul_sdDz (a : ℕ) : sdA a * sdDz a = sdNg a := by
  simp only [sdDz, mul_add, mul_one, sdA, Finset.sum_mul, maSingle_mul]
  have hsplit : ∑ i : ZMod (2 ^ (a + 3)), maSingle (⟨false, i⟩ : SemidihedralGroup a) =
      ∑ i ∈ Finset.range (2 ^ (a + 3)),
        maSingle (⟨false, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (zmodFinEquiv (2 ^ (a + 3))) _ _ fun i ↦ ?_
    congr 1; apply SemidihedralGroup.ext; · rfl
    · exact (ZMod.natCast_zmod_val i).symm
  conv_rhs =>
    rw [sdNg, hsplit,
      show Finset.range (2 ^ (a + 3)) = Finset.range (2 ^ (a + 2) + 2 ^ (a + 2)) by
        congr 1; ring,
      Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; apply SemidihedralGroup.ext; · rfl
  · change (i : ZMod (2 ^ (a + 3))) + ((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3))) =
      ((2 ^ (a + 2) + i : ℕ) : ZMod (2 ^ (a + 3)))
    simp [add_comm]

theorem sdB_mul_sdDg (a : ℕ) : sdB a * sdDg a = sdA a := by
  simp only [sdB, sdDg, mul_add, mul_one, Finset.sum_mul, maSingle_mul, sd_mul_g]
  have h2 : 2 ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
  rw [sdA, h2]
  have hpair : ∀ n : ℕ,
      ∑ i ∈ Finset.range (2 * n),
        maSingle (⟨false, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) =
      (∑ k ∈ Finset.range n,
          maSingle (⟨false, ((2 * k : ℕ) : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)) +
      (∑ k ∈ Finset.range n,
          maSingle (⟨false, (((2 * k : ℕ) : ZMod (2 ^ (a + 3))) + 1)⟩ :
            SemidihedralGroup a)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      abel
  exact (hpair (2 ^ (a + 1))).symm

theorem sdDg_mul_sdDs (a : ℕ) : sdDg a * sdDs a = sdX a * sdDg a := by
  have h1 : sdDg a * maSingle (sdS a) = maSingle (sdS a) * (sdDg a * sdTr a) := by
    rw [sdDg_mul_sdTr]
    simp only [sdDg, add_mul, mul_add, one_mul, mul_one, maSingle_mul]
    congr 1; congr 1
    apply SemidihedralGroup.ext
    · rfl
    · change sdR a * 1 + 0 = 0 + sdR a; simp
  have hcomm : sdDg a * sdTr a = sdTr a * sdDg a := by
    calc sdDg a * sdTr a = sdTr a + maSingle (sdG a) * sdTr a := by
          simp only [sdDg, add_mul, one_mul]
      _ = sdTr a + sdTr a * maSingle (sdG a) := by
            congr 1
            simp only [sdTr, Finset.mul_sum, Finset.sum_mul, maSingle_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; apply SemidihedralGroup.ext; · rfl
            · change (1 : ZMod (2 ^ (a + 3))) + (i : ZMod (2 ^ (a + 3))) =
                (i : ZMod (2 ^ (a + 3))) + 1; ring
      _ = sdTr a * sdDg a := by simp only [sdDg, mul_add, mul_one]
  simp only [sdDs, sdX, mul_add, add_mul, mul_one, one_mul]
  rw [h1, mul_assoc, hcomm]

theorem sdX_add_sdDs (a : ℕ) : sdX a + sdDs a = maSingle (sdS a) * sdQr a * sdDg a := by
  have hQr : sdQr a * sdDg a = 1 + sdTr a := by
    simp only [sdQr, sdDg, mul_add, mul_one, Finset.sum_mul, maSingle_mul, sd_mul_g]
    have hodd_pair : ∀ n : ℕ,
        (∑ k ∈ Finset.range n,
            maSingle (⟨false, ((2 * k + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ :
              SemidihedralGroup a)) +
        (∑ k ∈ Finset.range n,
            maSingle (⟨false, (((2 * k + 1 : ℕ) : ZMod (2 ^ (a + 3))) + 1)⟩ :
              SemidihedralGroup a)) =
        ∑ i ∈ Finset.range (2 * n),
          maSingle (⟨false, ((i + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        simp only [Nat.cast_add, Nat.cast_one]
        abel
    rw [hodd_pair (2 ^ (a + 1) - 1)]
    have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
    have hr : 2 ^ (a + 2) - 1 = 2 * (2 ^ (a + 1) - 1) + 1 := by
      zify [h1, show 1 ≤ 2 ^ (a + 2) from Nat.one_le_pow _ _ (by decide)]
      have h2 : (2 : ℤ) ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
      rw [h2]; ring
    rw [sdTr, hr, Finset.sum_range_succ']
    simp only [Nat.cast_zero,
      show (⟨false, 0⟩ : SemidihedralGroup a) = 1 from rfl, maSingle_one]
    calc ∑ i ∈ Finset.range (2 * (2 ^ (a + 1) - 1)),
          maSingle (⟨false, ((i + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)
        = (1 + 1) + ∑ i ∈ Finset.range (2 * (2 ^ (a + 1) - 1)),
            maSingle (⟨false, ((i + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) := by
          rw [ma_add_self, zero_add]
      _ = 1 + ((∑ i ∈ Finset.range (2 * (2 ^ (a + 1) - 1)),
            maSingle (⟨false, ((i + 1 : ℕ) : ZMod (2 ^ (a + 3)))⟩ :
              SemidihedralGroup a)) + 1) := by
          abel
  rw [mul_assoc, hQr, mul_add, mul_one]
  simp only [sdX, sdDs]
  calc (1 + maSingle (sdS a) * sdTr a) + (1 + maSingle (sdS a))
      = (1 + 1) + (maSingle (sdS a) + maSingle (sdS a) * sdTr a) := by abel
    _ = maSingle (sdS a) + maSingle (sdS a) * sdTr a := by rw [ma_add_self, zero_add]

theorem sdDg_pow_eq_sdNg (a : ℕ) : sdDg a ^ (2 ^ (a + 3) - 1) = sdNg a := by
  have hpow : ∀ t : ℕ, sdDg a ^ (2 ^ t) = 1 + maSingle (sdG a ^ (2 ^ t)) := by
    intro t; induction t with
    | zero => simp [sdDg]
    | succ t ih =>
      rw [pow_succ, pow_mul, ih, sq]
      simp only [add_mul, mul_add, one_mul, mul_one, maSingle_mul, ← pow_add,
        show 2 ^ t + 2 ^ t = 2 ^ t * 2 by ring]
      calc (1 + maSingle (sdG a ^ (2 ^ t))) +
            (maSingle (sdG a ^ (2 ^ t)) + maSingle (sdG a ^ (2 ^ t * 2)))
          = 1 + (maSingle (sdG a ^ (2 ^ t)) + maSingle (sdG a ^ (2 ^ t))) +
              maSingle (sdG a ^ (2 ^ t * 2)) := by abel
        _ = 1 + maSingle (sdG a ^ (2 ^ t * 2)) := by rw [ma_add_self, add_zero]
  have hsum : ∀ t : ℕ, sdDg a ^ (2 ^ t - 1) =
      ∑ i ∈ Finset.range (2 ^ t),
        maSingle (⟨false, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) := by
    intro t; induction t with
    | zero =>
      simp only [pow_zero, tsub_self, pow_zero, Finset.sum_range_one, Nat.cast_zero,
        show (⟨false, (0 : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) = 1 from rfl,
        maSingle_one]
    | succ t ih =>
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
      have hexp : 2 ^ (t + 1) - 1 = 2 ^ t + (2 ^ t - 1) := by
        zify [h1, show 1 ≤ 2 ^ (t + 1) from Nat.one_le_pow _ _ (by decide)]; ring
      rw [hexp, pow_add, hpow t, ih, add_mul, one_mul, Finset.mul_sum,
        show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by ring, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [maSingle_mul, sdG_pow]
      congr 1; apply SemidihedralGroup.ext; · rfl
      · change ((2 ^ t : ℕ) : ZMod (2 ^ (a + 3))) + (i : ZMod (2 ^ (a + 3))) =
          ((2 ^ t + i : ℕ) : ZMod (2 ^ (a + 3)))
        simp
  rw [hsum (a + 3), sdNg, ← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (zmodFinEquiv (2 ^ (a + 3))) _ _ fun i ↦ ?_).symm
  congr 1; apply SemidihedralGroup.ext; · rfl
  · exact (ZMod.natCast_zmod_val i).symm

theorem sd_ker_mul_sdDg (a : ℕ) (u : SdAlg a) (h : u * sdDg a = 0) :
    u = u.coeff 1 • sdNg a + u.coeff (sdS a) • (maSingle (sdS a) * sdNg a) := by
  have hstep : ∀ (e : Bool) (i : ZMod (2 ^ (a + 3))),
      u.coeff ⟨e, i⟩ = u.coeff ⟨e, i - 1⟩ := fun e i ↦ by
    have hc : (u * sdDg a).coeff ⟨e, i⟩ = 0 := by rw [h]; rfl
    simp only [sdDg, mul_add, mul_one, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      ma_coeff_mul_single] at hc
    have hinv : (⟨e, i⟩ : SemidihedralGroup a) * (sdG a)⁻¹ = ⟨e, i - 1⟩ := by
      apply SemidihedralGroup.ext
      · cases e <;> rfl
      · change i + (-1 : ZMod (2 ^ (a + 3))) = i - 1; ring
    rw [hinv] at hc
    have hneg : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact hneg _ _ hc
  have hconst : ∀ (e : Bool) (i : ZMod (2 ^ (a + 3))),
      u.coeff ⟨e, i⟩ = u.coeff ⟨e, 0⟩ := by
    intro e i
    have hnat : ∀ n : ℕ,
        u.coeff ⟨e, (n : ZMod (2 ^ (a + 3)))⟩ = u.coeff ⟨e, 0⟩ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hstep e ((n + 1 : ℕ) : ZMod (2 ^ (a + 3)))]
        simpa [Nat.cast_add, Nat.cast_one] using ih
    simpa using hnat i.val
  apply MonoidAlgebra.ext; ext ⟨e, i⟩
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  have hN : ∀ (b : Bool), (sdNg a).coeff ⟨b, i⟩ = if b = false then 1 else 0 := fun b ↦ by
    simp only [sdNg, MonoidAlgebra.coeff_sum]
    change (Finsupp.applyAddHom (⟨b, i⟩ : SemidihedralGroup a)) _ = _
    rw [map_sum]
    cases b with
    | false =>
      rw [Finset.sum_eq_single i]
      · simp [maSingle_coeff]
      · intro j _ hj; simp [maSingle_coeff, hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [maSingle_coeff]
  have hsN : ∀ (b : Bool), (maSingle (sdS a) * sdNg a).coeff ⟨b, i⟩ =
      if b = true then 1 else 0 := fun b ↦ by
    simp only [sdNg, Finset.mul_sum, maSingle_mul, sd_s_mul, MonoidAlgebra.coeff_sum]
    change (Finsupp.applyAddHom (⟨b, i⟩ : SemidihedralGroup a)) _ = _
    rw [map_sum]
    cases b with
    | true =>
      rw [Finset.sum_eq_single i]
      · simp [maSingle_coeff]
      · intro j _ hj; simp [maSingle_coeff, hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [maSingle_coeff]
  cases e with
  | false =>
    rw [hconst false i, hN false, hsN false]
    simp [show (⟨false, 0⟩ : SemidihedralGroup a) = 1 from rfl]
  | true =>
    rw [hconst true i, hN true, hsN true]
    simp [sdS]

private lemma sd_tr_pair_count (a : ℕ) (M : ℕ) (hM : M = 2 ^ (a + 2) - 1 ∨ M = 2 ^ (a + 2)) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (2 ^ (a + 2) - 1),
      if sdR a * (i : ZMod (2 ^ (a + 3))) + (j : ZMod (2 ^ (a + 3))) = 0 then (1 : ZMod 2)
      else 0) = 0 := by
  have h1 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_pow _ _ (by decide)
  have hinner : ∀ i ∈ Finset.range M,
      (∑ j ∈ Finset.range (2 ^ (a + 2) - 1),
        if sdR a * (i : ZMod (2 ^ (a + 3))) + (j : ZMod (2 ^ (a + 3))) = 0 then (1 : ZMod 2)
        else 0) = if i % 2 = 0 then (1 : ZMod 2) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul] at hi ⊢
      have hmod0 : (2 * k) % 2 = 0 := by omega
      simp only [hmod0, ↓reduceIte]
      have h2k_lt : 2 * k < 2 ^ (a + 2) - 1 := by
        have h2e : 2 ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
        rcases hM with rfl | rfl <;> omega
      rw [Finset.sum_eq_single (2 * k)]
      · simp only [sdR_mul_two_mul, neg_add_cancel, ↓reduceIte]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        refine ite_eq_right fun heq ↦ ?_
        rw [sdR_mul_two_mul, neg_add_eq_zero] at heq
        have hlt1 : 2 * k < 2 ^ (a + 3) := by
          have : 2 ^ (a + 2) ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hlt2 : j < 2 ^ (a + 3) := by
          have : 2 ^ (a + 2) ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        exact hne hv.symm
      · intro hm; exact absurd (Finset.mem_range.2 h2k_lt) hm
    · have hmod1 : (2 * k + 1) % 2 ≠ 0 := by omega
      simp only [hmod1, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      refine ite_eq_right fun heq ↦ ?_
      rw [sdR_mul_odd, neg_add_eq_zero] at heq
      have hlt1 : 2 ^ (a + 2) + (2 * k + 1) < 2 ^ (a + 3) := by
        have h23 : 2 ^ (a + 3) = 2 ^ (a + 2) + 2 ^ (a + 2) := by ring
        rcases hM with rfl | rfl <;> omega
      have hlt2 : j < 2 ^ (a + 3) := by
        have : 2 ^ (a + 2) ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      omega
  rw [Finset.sum_congr rfl hinner]
  have hcount : ∀ n : ℕ,
      (∑ i ∈ Finset.range (2 * n), if i % 2 = 0 then (1 : ZMod 2) else 0) = (n : ZMod 2) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih]
      have h0 : (2 * n) % 2 = 0 := by omega
      have h1' : (2 * n + 1) % 2 ≠ 0 := by omega
      simp only [h0, h1', ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_one]
  have h2pow : ((2 ^ (a + 1) : ℕ) : ZMod 2) = 0 := by
    rw [pow_succ, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, mul_zero]
  rcases hM with rfl | rfl
  · have h1' : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
    have hsplit : 2 ^ (a + 2) = (2 ^ (a + 2) - 1) + 1 := by omega
    have htot := hcount (2 ^ (a + 1))
    rw [show 2 * 2 ^ (a + 1) = 2 ^ (a + 2) by ring, hsplit, Finset.sum_range_succ] at htot
    have hlast : (2 ^ (a + 2) - 1) % 2 ≠ 0 := by
      have : 2 ^ (a + 2) = 2 * 2 ^ (a + 1) := by ring
      omega
    simp only [hlast, ↓reduceIte, add_zero, h2pow] at htot
    exact htot
  · rw [show 2 ^ (a + 2) = 2 * 2 ^ (a + 1) by ring, hcount, h2pow]

theorem sdX_sq (a : ℕ) : sdX a * sdX a = sdNg a := by
  have hmul0 : (sdX a * sdX a) * sdDg a = 0 := by
    calc (sdX a * sdX a) * sdDg a = sdX a * (sdX a * sdDg a) := mul_assoc _ _ _
      _ = sdX a * (sdDg a * sdDs a) := by rw [← sdDg_mul_sdDs]
      _ = (sdX a * sdDg a) * sdDs a := (mul_assoc _ _ _).symm
      _ = (sdDg a * sdDs a) * sdDs a := by rw [← sdDg_mul_sdDs]
      _ = sdDg a * (sdDs a * sdDs a) := mul_assoc _ _ _
      _ = 0 := by rw [sdDs_sq, mul_zero]
  have hker := sd_ker_mul_sdDg a (sdX a * sdX a) hmul0
  have hexpand : sdX a * sdX a = 1 +
      ∑ i ∈ Finset.range (2 ^ (a + 2) - 1), ∑ j ∈ Finset.range (2 ^ (a + 2) - 1),
        maSingle (⟨false, sdR a * (i : ZMod (2 ^ (a + 3))) +
          (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) := by
    simp only [sdX, add_mul, mul_add, one_mul, mul_one]
    have hcancel : (1 + maSingle (sdS a) * sdTr a) +
        (maSingle (sdS a) * sdTr a + (maSingle (sdS a) * sdTr a) * (maSingle (sdS a) * sdTr a)) =
        1 + (maSingle (sdS a) * sdTr a) * (maSingle (sdS a) * sdTr a) := by
      calc _ = 1 + (maSingle (sdS a) * sdTr a + maSingle (sdS a) * sdTr a) +
              (maSingle (sdS a) * sdTr a) * (maSingle (sdS a) * sdTr a) := by abel
        _ = 1 + (maSingle (sdS a) * sdTr a) * (maSingle (sdS a) * sdTr a) := by
              rw [ma_add_self, add_zero]
    rw [hcancel]; congr 1
    simp only [sdTr]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [maSingle_mul, maSingle_mul, maSingle_mul]
    congr 1
    apply SemidihedralGroup.ext
    · rfl
    · change sdR a * (0 + (i : ZMod (2 ^ (a + 3)))) + (0 + (j : ZMod (2 ^ (a + 3)))) = _
      simp
  have hc1 : (sdX a * sdX a).coeff 1 = 1 := by
    rw [hexpand, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      ← maSingle_one, maSingle_coeff, Finsupp.single_eq_same]
    have hsum0 : (∑ i ∈ Finset.range (2 ^ (a + 2) - 1),
        ∑ j ∈ Finset.range (2 ^ (a + 2) - 1),
        maSingle (⟨false, sdR a * (i : ZMod (2 ^ (a + 3))) +
          (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)).coeff 1 = 0 := by
      simp only [MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (1 : SemidihedralGroup a)) _ = 0
      simp only [map_sum, maSingle_coeff, Finsupp.applyAddHom_apply, Finsupp.single_apply]
      have hrew : ∀ i j : ℕ,
          (if (⟨false, sdR a * (i : ZMod (2 ^ (a + 3))) +
                (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) = 1
            then (1 : ZMod 2) else 0) =
          if sdR a * (i : ZMod (2 ^ (a + 3))) + (j : ZMod (2 ^ (a + 3))) = 0
            then (1 : ZMod 2) else 0 := fun i j ↦ by
        congr 1; exact propext ⟨fun h ↦ congrArg SemidihedralGroup.i h,
          fun h ↦ SemidihedralGroup.ext rfl h⟩
      simp_rw [hrew]
      exact sd_tr_pair_count a (2 ^ (a + 2) - 1) (Or.inl rfl)
    rw [hsum0, add_zero]
  have hcS : (sdX a * sdX a).coeff (sdS a) = 0 := by
    rw [hexpand, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      ← maSingle_one, maSingle_coeff,
      Finsupp.single_eq_of_ne
        (by intro h; have := congrArg SemidihedralGroup.e h; simp [sdS] at this),
      zero_add]
    simp only [MonoidAlgebra.coeff_sum]
    change (Finsupp.applyAddHom (sdS a)) _ = 0
    simp only [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (⟨false, sdR a * (i : ZMod (2 ^ (a + 3))) +
        (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) ≠ sdS a := by
      intro h; have := congrArg SemidihedralGroup.e h; simp [sdS] at this
    simp [maSingle_coeff, hne]
  rw [hc1, hcS, one_smul, zero_smul, add_zero] at hker
  exact hker

theorem sdA_mul_sdX_add (a : ℕ) :
    sdA a * sdX a + sdDs a * sdA a = maSingle (sdS a) * sdNg a := by
  have hmul0 : (sdA a * sdX a + sdDs a * sdA a) * sdDg a = 0 := by
    rw [add_mul, mul_assoc, ← sdDg_mul_sdDs, ← mul_assoc, sdA_mul_sdDg, mul_assoc, sdA_mul_sdDg]
    have hcomm : sdDz a * sdDs a = sdDs a * sdDz a := by
      simp only [sdDz, sdDs, add_mul, mul_add, one_mul, mul_one, maSingle_mul, sdS_mul_sdZ]
      abel
    rw [hcomm, ma_add_self]
  have hker := sd_ker_mul_sdDg a (sdA a * sdX a + sdDs a * sdA a) hmul0
  have hexpand : sdA a * sdX a + sdDs a * sdA a =
      maSingle (sdS a) * sdA a +
      ∑ i ∈ Finset.range (2 ^ (a + 2)), ∑ j ∈ Finset.range (2 ^ (a + 2) - 1),
        maSingle (⟨true, sdR a * (i : ZMod (2 ^ (a + 3))) +
          (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) := by
    simp only [sdX, sdDs, mul_add, add_mul, mul_one, one_mul]
    have hcancel : (sdA a + sdA a * (maSingle (sdS a) * sdTr a)) +
        (sdA a + maSingle (sdS a) * sdA a) =
        maSingle (sdS a) * sdA a + sdA a * (maSingle (sdS a) * sdTr a) := by
      calc _ = (sdA a + sdA a) +
              (maSingle (sdS a) * sdA a + sdA a * (maSingle (sdS a) * sdTr a)) := by abel
        _ = maSingle (sdS a) * sdA a + sdA a * (maSingle (sdS a) * sdTr a) := by
              rw [ma_add_self, zero_add]
    rw [hcancel]; congr 1
    simp only [sdA, sdTr]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [maSingle_mul, maSingle_mul]
    congr 1
    apply SemidihedralGroup.ext
    · rfl
    · change sdR a * (i : ZMod (2 ^ (a + 3))) + (0 + (j : ZMod (2 ^ (a + 3)))) = _
      simp
  have hc1 : (sdA a * sdX a + sdDs a * sdA a).coeff 1 = 0 := by
    rw [hexpand, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h1 : (maSingle (sdS a) * sdA a).coeff 1 = 0 := by
      simp only [sdA, Finset.mul_sum, maSingle_mul, sd_s_mul, MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (1 : SemidihedralGroup a)) _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (⟨true, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) ≠ 1 := by
        intro h; have := congrArg SemidihedralGroup.e h; simp at this
      simp [maSingle_coeff, hne]
    have h2 : (∑ i ∈ Finset.range (2 ^ (a + 2)), ∑ j ∈ Finset.range (2 ^ (a + 2) - 1),
        maSingle (⟨true, sdR a * (i : ZMod (2 ^ (a + 3))) +
          (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)).coeff 1 = 0 := by
      simp only [MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (1 : SemidihedralGroup a)) _ = 0
      simp only [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (⟨true, sdR a * (i : ZMod (2 ^ (a + 3))) +
          (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) ≠ 1 := by
        intro h; have := congrArg SemidihedralGroup.e h; simp at this
      simp [maSingle_coeff, hne]
    rw [h1, h2, zero_add]
  have hcS : (sdA a * sdX a + sdDs a * sdA a).coeff (sdS a) = 1 := by
    rw [hexpand, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h1 : (maSingle (sdS a) * sdA a).coeff (sdS a) = 1 := by
      simp only [sdA, Finset.mul_sum, maSingle_mul, sd_s_mul, MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (sdS a)) _ = 1
      rw [map_sum, Finset.sum_eq_single 0]
      · simp [sdS, maSingle_coeff]
      · intro i hi hi0
        rw [Finset.mem_range] at hi
        have hne : (⟨true, (i : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) ≠ sdS a := by
          intro h
          have hv := congrArg (fun x : SemidihedralGroup a ↦ x.i.val) h
          have hlt : i < 2 ^ (a + 3) := by
            have : 2 ^ (a + 2) ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [ZMod.val_natCast_of_lt hlt] at hv
          simp only [sdS, ZMod.val_zero] at hv
          exact hi0 hv
        simp [maSingle_coeff, hne]
      · intro hm
        exact absurd (Finset.mem_range.2 (Nat.pow_pos (by decide))) hm
    have h2 : (∑ i ∈ Finset.range (2 ^ (a + 2)), ∑ j ∈ Finset.range (2 ^ (a + 2) - 1),
        maSingle (⟨true, sdR a * (i : ZMod (2 ^ (a + 3))) +
          (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)).coeff (sdS a) = 0 := by
      simp only [MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (sdS a)) _ = 0
      simp only [map_sum, maSingle_coeff, Finsupp.applyAddHom_apply, Finsupp.single_apply]
      have hrew : ∀ i j : ℕ,
          (if (⟨true, sdR a * (i : ZMod (2 ^ (a + 3))) +
                (j : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) = sdS a
            then (1 : ZMod 2) else 0) =
          if sdR a * (i : ZMod (2 ^ (a + 3))) + (j : ZMod (2 ^ (a + 3))) = 0
            then (1 : ZMod 2) else 0 := fun i j ↦ by
        congr 1; exact propext ⟨fun h ↦ congrArg SemidihedralGroup.i h,
          fun h ↦ SemidihedralGroup.ext rfl h⟩
      simp_rw [hrew]
      exact sd_tr_pair_count a (2 ^ (a + 2)) (Or.inr rfl)
    rw [h1, h2, add_zero]
  rw [hc1, hcS, zero_smul, one_smul, zero_add] at hker
  exact hker

theorem sd_ker_mul_sdDs (a : ℕ) (u : SdAlg a) (h : u * sdDs a = 0) :
    ∃ v : SdAlg a, v * sdDs a = u := by
  have heq : ∀ x : SemidihedralGroup a, u.coeff (x * sdS a) = u.coeff x := fun x ↦ by
    have hc : (u * sdDs a).coeff x = 0 := by rw [h]; rfl
    simp only [sdDs, mul_add, mul_one, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      ma_coeff_mul_single] at hc
    have hinv : (sdS a)⁻¹ = sdS a := inv_eq_of_mul_eq_one_right (sdS_mul_sdS a)
    rw [hinv] at hc
    have hneg : ∀ p q : ZMod 2, p + q = 0 → q = p := by decide
    exact hneg _ _ hc
  let v : SdAlg a := ∑ i : ZMod (2 ^ (a + 3)),
    u.coeff ⟨false, i⟩ • maSingle (⟨false, i⟩ : SemidihedralGroup a)
  refine ⟨v, MonoidAlgebra.ext (Finsupp.ext fun ⟨e, i⟩ ↦ ?_)⟩
  have hv : ∀ b : Bool, ∀ j : ZMod (2 ^ (a + 3)),
      v.coeff ⟨b, j⟩ = if b = false then u.coeff ⟨false, j⟩ else 0 := fun b j ↦ by
    simp only [v, MonoidAlgebra.coeff_sum]
    change (Finsupp.applyAddHom (⟨b, j⟩ : SemidihedralGroup a)) _ = _
    rw [map_sum]
    cases b with
    | false =>
      rw [Finset.sum_eq_single j]
      · simp [maSingle_coeff]
      · intro k _ hk; simp [maSingle_coeff, hk]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [maSingle_coeff]
  simp only [sdDs, mul_add, mul_one, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    ma_coeff_mul_single]
  have hinv : (sdS a)⁻¹ = sdS a := inv_eq_of_mul_eq_one_right (sdS_mul_sdS a)
  rw [hinv, sd_mul_s, hv e i, hv (!e) (sdR a * i)]
  cases e with
  | false => simp
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_true, zero_add]
    have hxs : (⟨false, sdR a * i⟩ : SemidihedralGroup a) * sdS a = ⟨true, i⟩ := by
      rw [sd_mul_s]; apply SemidihedralGroup.ext; · rfl
      · rw [← mul_assoc, sdR_sq, one_mul]
    rw [← hxs]; exact (heq _).symm

theorem sd_ker_mul_sdNg (a : ℕ) (u : SdAlg a) (h : u * sdNg a = 0) :
    ∃ v : SdAlg a, v * sdDg a = u := by
  have hsum0 : ∀ e : Bool, ∑ i : ZMod (2 ^ (a + 3)), u.coeff ⟨e, i⟩ = 0 := fun e ↦ by
    have hc : (u * sdNg a).coeff ⟨e, 0⟩ = 0 := by rw [h]; rfl
    simp only [sdNg, Finset.mul_sum, MonoidAlgebra.coeff_sum] at hc
    change (Finsupp.applyAddHom (⟨e, 0⟩ : SemidihedralGroup a)) _ = 0 at hc
    rw [map_sum] at hc
    have hrew : ∑ j : ZMod (2 ^ (a + 3)),
        (u * maSingle (⟨false, j⟩ : SemidihedralGroup a)).coeff ⟨e, 0⟩ =
        ∑ i : ZMod (2 ^ (a + 3)), u.coeff ⟨e, i⟩ := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod (2 ^ (a + 3)))) _ _ fun j ↦ ?_
      rw [ma_coeff_mul_single]
      congr 1; apply SemidihedralGroup.ext
      · cases e <;> rfl
      · change (0 : ZMod (2 ^ (a + 3))) + -j = -j; rw [zero_add]
    exact hrew.symm.trans hc
  let v : SdAlg a := ∑ e : Bool, ∑ k ∈ Finset.range (2 ^ (a + 3)),
    (∑ j ∈ Finset.range (k + 1), u.coeff ⟨e, (j : ZMod (2 ^ (a + 3)))⟩) •
      maSingle (⟨e, (k : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)
  refine ⟨v, MonoidAlgebra.ext (Finsupp.ext fun ⟨e, i⟩ ↦ ?_)⟩
  have hv : ∀ (b : Bool) (m : ℕ), m < 2 ^ (a + 3) →
      v.coeff ⟨b, (m : ZMod (2 ^ (a + 3)))⟩ =
        ∑ j ∈ Finset.range (m + 1), u.coeff ⟨b, (j : ZMod (2 ^ (a + 3)))⟩ := by
    intro b m hm
    change (Finsupp.applyAddHom
      (⟨b, (m : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a)) v.coeff = _
    simp only [v, MonoidAlgebra.coeff_sum, map_sum, Finsupp.applyAddHom_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single m]
      · simp [maSingle_coeff]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        have hne' : (⟨b, (k : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) ≠ ⟨b, m⟩ := by
          intro h
          have hv' := congrArg (fun x : SemidihedralGroup a ↦ x.i.val) h
          rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hm] at hv'
          exact hne hv'
        simp [maSingle_coeff, hne']
      · intro hm'; exact absurd (Finset.mem_range.2 hm) hm'
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne' : (⟨b', (k : ZMod (2 ^ (a + 3)))⟩ : SemidihedralGroup a) ≠ ⟨b, m⟩ := by
        intro h
        exact hb' (congrArg SemidihedralGroup.e h)
      simp [maSingle_coeff, hne']
    · intro hm'; exact absurd (Finset.mem_univ b) hm'
  simp only [sdDg, mul_add, mul_one, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    ma_coeff_mul_single]
  have hinv : (⟨e, i⟩ : SemidihedralGroup a) * (sdG a)⁻¹ = ⟨e, i - 1⟩ := by
    apply SemidihedralGroup.ext
    · cases e <;> rfl
    · change i + (-1 : ZMod (2 ^ (a + 3))) = i - 1; ring
  rw [hinv]
  have hi_lt : i.val < 2 ^ (a + 3) := i.val_lt
  have hcast : ((i.val : ℕ) : ZMod (2 ^ (a + 3))) = i := ZMod.natCast_zmod_val i
  cases hval : i.val with
  | zero =>
    have hi0 : i = 0 := by rw [← hcast, hval]; simp
    subst hi0
    have hm1 : (-1 : ZMod (2 ^ (a + 3))) = ((2 ^ (a + 3) - 1 : ℕ) : ZMod (2 ^ (a + 3))) := by
      have h1 : 1 ≤ 2 ^ (a + 3) := Nat.one_le_pow _ _ (by decide)
      have hnat : 1 + (2 ^ (a + 3) - 1) = 2 ^ (a + 3) := by omega
      have hc := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ (a + 3)))) hnat
      simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hc
      exact eq_neg_of_add_eq_zero_right hc |>.symm
    have hlt1 : 2 ^ (a + 3) - 1 < 2 ^ (a + 3) :=
      Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
    rw [zero_sub, hm1,
      show (0 : ZMod (2 ^ (a + 3))) = ((0 : ℕ) : ZMod (2 ^ (a + 3))) from Nat.cast_zero.symm,
      hv e 0 (Nat.pow_pos (by decide)), hv e (2 ^ (a + 3) - 1) hlt1]
    have hfull : ∑ j ∈ Finset.range (2 ^ (a + 3) - 1 + 1),
        u.coeff ⟨e, (j : ZMod (2 ^ (a + 3)))⟩ = 0 := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), ← Fin.sum_univ_eq_sum_range]
      refine (Fintype.sum_equiv (zmodFinEquiv (2 ^ (a + 3))) _ _ fun j ↦ ?_).symm.trans (hsum0 e)
      congr 1; apply SemidihedralGroup.ext; · rfl
      · exact (ZMod.natCast_zmod_val j).symm
    rw [hfull, add_zero, Finset.sum_range_one]
  | succ k =>
    have hk_lt : k < 2 ^ (a + 3) := by omega
    have hsub : i - 1 = (k : ZMod (2 ^ (a + 3))) := by
      rw [← hcast, hval]; simp
    rw [hsub, ← hcast, hval, hv e (k + 1) (by omega), hv e k hk_lt, Finset.sum_range_succ]
    have hadd : ∀ p q : ZMod 2, p + q + p = q := by decide
    exact hadd _ _

theorem sd_exists_preimage_aug (a : ℕ) (u : SdAlg a) (h : maAug u = 0) :
    ∃ a0 a1 : SdAlg a, a0 * sdDs a + a1 * sdDg a = u := by
  let a0 : SdAlg a := ∑ i : ZMod (2 ^ (a + 3)),
    u.coeff ⟨true, i⟩ • maSingle (⟨false, sdR a * i⟩ : SemidihedralGroup a)
  have hrem : (u + a0 * sdDs a) * sdNg a = 0 := by
    have htrue : ∀ j : ZMod (2 ^ (a + 3)),
        (u + a0 * sdDs a).coeff ⟨true, j⟩ = 0 := by
      intro j
      simp only [sdDs, mul_add, mul_one, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        ma_coeff_mul_single]
      have hinv : (sdS a)⁻¹ = sdS a := inv_eq_of_mul_eq_one_right (sdS_mul_sdS a)
      rw [hinv, sd_mul_s]
      have ha0_true : a0.coeff ⟨true, j⟩ = 0 := by
        simp only [a0, MonoidAlgebra.coeff_sum]
        change (Finsupp.applyAddHom (⟨true, j⟩ : SemidihedralGroup a)) _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [maSingle_coeff]
      have ha0_false : a0.coeff ⟨false, sdR a * j⟩ = u.coeff ⟨true, j⟩ := by
        simp only [a0, MonoidAlgebra.coeff_sum]
        change (Finsupp.applyAddHom (⟨false, sdR a * j⟩ : SemidihedralGroup a)) _ = _
        rw [map_sum, Finset.sum_eq_single j]
        · simp [maSingle_coeff]
        · intro i _ hi
          have hne : (⟨false, sdR a * i⟩ : SemidihedralGroup a) ≠
              ⟨false, sdR a * j⟩ := by
            intro h
            have he := congrArg SemidihedralGroup.i h
            have he' := congrArg (sdR a * ·) he
            simp only [← mul_assoc, sdR_sq, one_mul] at he'
            exact hi he'
          simp [maSingle_coeff, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      simp only [Bool.not_true]
      rw [ha0_true, zero_add, ha0_false]
      have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
      exact h2 _
    have haug0 : maAug (u + a0 * sdDs a) = 0 := by
      rw [map_add, map_mul, h, zero_add, show maAug (sdDs a) = 0 by
        simp [sdDs, maAug_single, zmod2_one_add_one], mul_zero]
    have hfalse : ∑ i : ZMod (2 ^ (a + 3)), (u + a0 * sdDs a).coeff ⟨false, i⟩ = 0 := by
      rw [maAug_eq_sum] at haug0
      rw [Fintype.sum_equiv (sdEquivProd a) (fun g ↦ (u + a0 * sdDs a).coeff g)
        (fun p : Bool × ZMod (2 ^ (a + 3)) ↦ (u + a0 * sdDs a).coeff ⟨p.1, p.2⟩)
        (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool] at haug0
      have ht0 : ∑ i : ZMod (2 ^ (a + 3)), (u + a0 * sdDs a).coeff ⟨true, i⟩ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ htrue i
      rwa [ht0, zero_add] at haug0
    apply MonoidAlgebra.ext; ext ⟨e, i⟩
    simp only [sdNg, Finset.mul_sum, MonoidAlgebra.coeff_sum]
    change (Finsupp.applyAddHom (⟨e, i⟩ : SemidihedralGroup a)) _ = 0
    rw [map_sum]
    have hrew : ∑ j : ZMod (2 ^ (a + 3)),
        ((u + a0 * sdDs a) * maSingle (⟨false, j⟩ : SemidihedralGroup a)).coeff ⟨e, i⟩ =
        ∑ k : ZMod (2 ^ (a + 3)), (u + a0 * sdDs a).coeff ⟨e, k⟩ := by
      refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
      rw [ma_coeff_mul_single]
      congr 1; apply SemidihedralGroup.ext
      · cases e <;> rfl
      · change i + -j = i - j; ring
    simp only [Finsupp.applyAddHom_apply]
    rw [hrew]
    cases e with
    | false => exact hfalse
    | true => exact Finset.sum_eq_zero fun k _ ↦ htrue k
  obtain ⟨a1, ha1⟩ := sd_ker_mul_sdNg a (u + a0 * sdDs a) hrem
  refine ⟨a0, a1, ?_⟩
  rw [ha1]
  calc a0 * sdDs a + (u + a0 * sdDs a) = u + (a0 * sdDs a + a0 * sdDs a) := by abel
    _ = u := by rw [ma_add_self, add_zero]

/-! ### 3. Ground Witnesses and Sharpness -/

/-- Ground witnesses and sharpness for `SemidihedralAlg`:
1. `|SemidihedralGroup 0| = 16` (`SD_{16}`);
2. `sdX 0 * sdX 0 = sdNg 0` and `sdA 0 * sdX 0 + sdDs 0 * sdA 0 = maSingle (sdS 0) * sdNg 0`;
3. Sharpness: `SemidihedralGroup 0` is non-abelian (`sdS 0 * sdG 0 ≠ sdG 0 * sdS 0`)
   (`\label{prop:sct-sda-ground}`). -/
theorem ground_and_sharpness_semidihedralAlg :
    Nat.card (SemidihedralGroup 0) = 16 ∧
      sdX 0 * sdX 0 = sdNg 0 ∧
      sdA 0 * sdX 0 + sdDs 0 * sdA 0 = maSingle (sdS 0) * sdNg 0 ∧
      sdS 0 * sdG 0 ≠ sdG 0 * sdS 0 := by
  refine ⟨by rw [natCard_semidihedralGroup]; norm_num, sdX_sq 0, sdA_mul_sdX_add 0, ?_⟩
  intro h
  have hi := congrArg (fun x : SemidihedralGroup 0 ↦ x.i) h
  have hne : (1 : ZMod 8) ≠ (3 : ZMod 8) := by decide
  exact hne hi

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralAlg
