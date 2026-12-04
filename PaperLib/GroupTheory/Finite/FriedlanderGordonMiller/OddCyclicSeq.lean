/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.RotationalOrtho

import Mathlib.Data.ZMod.Basic

/-!
# Rotational Orthomorphisms and Odd Four-Point Splices on Odd Cyclic Groups

This module constructs explicit closed-form rotational additive orthomorphisms on `ZMod m` for all
odd `m ≥ 3` (`oddZModRotPerm`), establishing
`isAddRSequenceable_zmod_of_odd`, and proves
`exists_oddFourSplice_zmod_of_odd` for every odd `m ≥ 5` with `m ≠ 7` via a closed-form
`m % 20` witness table on `oddZModRotPerm m` and its negated inverse
`negConjPerm (ZMod m) (oddZModRotPerm m)⁻¹`.
-/

public section

namespace PaperLib.FriedlanderGordonMiller

section OddCyclicRotational

/-- Forward value formula on `{0, ..., m - 1}` for the Friedlander–Gordon–Miller rotational
additive orthomorphism of `ZMod m` (`Odd m`, `3 ≤ m`). -/
@[expose]
def oddPhiNat (m x : ℕ) : ℕ :=
  let k := (m - 1) / 2
  let r := (k + 1) / 2
  if x = 0 then 0
  else if x ≤ r then 2 * r + 1 - x
  else if x ≤ 2 * r - 1 then 2 * r - x
  else if x ≤ r + k - 1 then m + 2 * r - 1 - x
  else if x = r + k then r
  else m + 2 * r - x

/-- Inverse value formula on `{0, ..., m - 1}` for `oddPhiNat m`. -/
@[expose]
def oddPhiInvNat (m y : ℕ) : ℕ :=
  let k := (m - 1) / 2
  let r := (k + 1) / 2
  if y = 0 then 0
  else if y ≤ r - 1 then 2 * r - y
  else if y = r then r + k
  else if y ≤ 2 * r then 2 * r + 1 - y
  else if y ≤ k + r then m + 2 * r - y
  else m + 2 * r - 1 - y

/-- Explicit `(m - 1)`-step orbit parameterization `i ↦ oddOrbitNat m i` of `{1, ..., m - 1}` under
`oddPhiNat m`. -/
@[expose]
def oddOrbitNat (m i : ℕ) : ℕ :=
  let k := (m - 1) / 2
  let r := (k + 1) / 2
  if i < k then
    if i % 2 = 0 then r - i / 2
    else r + (i + 1) / 2
  else
    let j := 2 * k - 1 - i
    let mag := k - j / 2
    if j % 2 = 0 then r + mag
    else m + r - mag

/-- Inverse index lookup on `{1, ..., m - 1}` for `oddOrbitNat m`. -/
@[expose]
def oddOrbitIdxNat (m x : ℕ) : ℕ :=
  let k := (m - 1) / 2
  let r := (k + 1) / 2
  if x ≤ r then 2 * (r - x)
  else if x ≤ k then 2 * (x - r) - 1
  else if x ≤ r + k then 2 * k - 1 - 2 * (r + k - x)
  else 2 * k - 2 - 2 * (x + k - m - r)

private theorem oddPhiNat_lt {m x : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hx : x < m) :
    oddPhiNat m x < m := by
  rw [Nat.odd_iff] at hm_odd
  simp only [oddPhiNat]
  split_ifs
  all_goals omega

private theorem oddPhiInvNat_lt {m y : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hy : y < m) :
    oddPhiInvNat m y < m := by
  rw [Nat.odd_iff] at hm_odd
  simp only [oddPhiInvNat]
  split_ifs
  all_goals omega

private theorem oddPhiInvNat_oddPhiNat {m x : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hx : x < m) :
    oddPhiInvNat m (oddPhiNat m x) = x := by
  rcases hm_odd with ⟨u, rfl⟩
  simp only [oddPhiNat]
  split_ifs
  all_goals simp only [oddPhiInvNat]
  all_goals split_ifs
  all_goals omega

private theorem oddPhiNat_oddPhiInvNat {m y : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hy : y < m) :
    oddPhiNat m (oddPhiInvNat m y) = y := by
  rcases hm_odd with ⟨u, rfl⟩
  simp only [oddPhiInvNat]
  split_ifs
  all_goals simp only [oddPhiNat]
  all_goals split_ifs
  all_goals omega

/-- Explicit rotational additive orthomorphism of `ZMod m` (acting as `1` otherwise). -/
@[expose]
def oddZModRotPerm (m : ℕ) : Equiv.Perm (ZMod m) :=
  if hm : Odd m ∧ 3 ≤ m then
    { toFun := fun z ↦ (oddPhiNat m z.val : ZMod m)
      invFun := fun z ↦ (oddPhiInvNat m z.val : ZMod m)
      left_inv := fun z ↦ by
        have : NeZero m := ⟨by omega⟩
        dsimp only
        have hz : z.val < m := z.val_lt
        have hlt : oddPhiNat m z.val < m := oddPhiNat_lt hm.1 hm.2 hz
        have hval : ((oddPhiNat m z.val : ℕ) : ZMod m).val = oddPhiNat m z.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hval, oddPhiInvNat_oddPhiNat hm.1 hm.2 hz, ZMod.natCast_zmod_val]
      right_inv := fun z ↦ by
        have : NeZero m := ⟨by omega⟩
        dsimp only
        have hz : z.val < m := z.val_lt
        have hlt : oddPhiInvNat m z.val < m := oddPhiInvNat_lt hm.1 hm.2 hz
        have hval : ((oddPhiInvNat m z.val : ℕ) : ZMod m).val = oddPhiInvNat m z.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hval, oddPhiNat_oddPhiInvNat hm.1 hm.2 hz, ZMod.natCast_zmod_val] }
  else 1

@[simp]
theorem oddZModRotPerm_zero (m : ℕ) : oddZModRotPerm m 0 = 0 := by
  unfold oddZModRotPerm
  split_ifs with hm
  · have : NeZero m := ⟨by omega⟩
    change (oddPhiNat m (0 : ZMod m).val : ZMod m) = 0
    rw [ZMod.val_zero]
    simp [oddPhiNat]
  · rfl

theorem oddZModRotPerm_apply_natCast {m x : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hx : x < m) :
    oddZModRotPerm m (x : ZMod m) = (oddPhiNat m x : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  have hm : Odd m ∧ 3 ≤ m := ⟨hm_odd, hm3⟩
  rw [oddZModRotPerm, dite_eq_left_of_eq_true (eq_true hm)]
  change (oddPhiNat m (x : ZMod m).val : ZMod m) = (oddPhiNat m x : ZMod m)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]

theorem oddZModRotPerm_symm_apply_natCast {m y : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hy : y < m) :
    (oddZModRotPerm m)⁻¹ (y : ZMod m) = (oddPhiInvNat m y : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  have hm : Odd m ∧ 3 ≤ m := ⟨hm_odd, hm3⟩
  rw [Equiv.Perm.inv_def, oddZModRotPerm, dite_eq_left_of_eq_true (eq_true hm)]
  change (oddPhiInvNat m (y : ZMod m).val : ZMod m) = (oddPhiInvNat m y : ZMod m)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]

private theorem natCast_eq_imp_of_lt_two_mul {m A B : ℕ} (hm : 0 < m)
    (hA : A < 2 * m) (hB : B < 2 * m) (heq : (A : ZMod m) = (B : ZMod m)) :
    A = B ∨ A + m = B ∨ B + m = A := by
  have : NeZero m := ⟨by omega⟩
  have hval : (A : ZMod m).val = (B : ZMod m).val := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have hA_mod : A % m = if A < m then A else A - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hB_mod : B % m = if B < m then B else B - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hA_mod, hB_mod] at hval
  split_ifs at hval
  all_goals omega

private theorem oddPhiNat_diff_inj {m x y : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hx : x < m) (hy : y < m)
    (hdiff : (oddPhiNat m x : ZMod m) - (x : ZMod m) =
      (oddPhiNat m y : ZMod m) - (y : ZMod m)) :
    x = y := by
  have hfx : oddPhiNat m x < m := oddPhiNat_lt hm_odd hm3 hx
  have hfy : oddPhiNat m y < m := oddPhiNat_lt hm_odd hm3 hy
  have hadd : ((oddPhiNat m x + y : ℕ) : ZMod m) = ((oddPhiNat m y + x : ℕ) : ZMod m) := by
    push_cast
    exact sub_eq_sub_iff_add_eq_add.mp hdiff
  have hcases := natCast_eq_imp_of_lt_two_mul (by omega) (by omega) (by omega) hadd
  rcases hm_odd with ⟨u, rfl⟩
  simp only [oddPhiNat] at hcases
  split_ifs at hcases
  all_goals omega

private theorem oddOrbitNat_of_lt_even {u i : ℕ} (hik : i < u) (hiev : i % 2 = 0) :
    oddOrbitNat (2 * u + 1) i = (u + 1) / 2 - i / 2 := by
  have hk : (2 * u + 1 - 1) / 2 = u := by omega
  simp only [oddOrbitNat, hk, hik, hiev, ↓reduceIte]

private theorem oddOrbitNat_of_lt_odd {u i : ℕ} (hik : i < u) (hiod : ¬ i % 2 = 0) :
    oddOrbitNat (2 * u + 1) i = (u + 1) / 2 + (i + 1) / 2 := by
  have hk : (2 * u + 1 - 1) / 2 = u := by omega
  simp only [oddOrbitNat, hk, hik, hiod, ↓reduceIte]

private theorem oddOrbitNat_of_ge_even {u i : ℕ} (hik : ¬ i < u)
    (hjev : (2 * u - 1 - i) % 2 = 0) :
    oddOrbitNat (2 * u + 1) i = (u + 1) / 2 + (u - (2 * u - 1 - i) / 2) := by
  have hk : (2 * u + 1 - 1) / 2 = u := by omega
  simp only [oddOrbitNat, hk, hik, hjev, ↓reduceIte]

private theorem oddOrbitNat_of_ge_odd {u i : ℕ} (hik : ¬ i < u)
    (hjod : ¬ (2 * u - 1 - i) % 2 = 0) :
    oddOrbitNat (2 * u + 1) i = (2 * u + 1) + (u + 1) / 2 - (u - (2 * u - 1 - i) / 2) := by
  have hk : (2 * u + 1 - 1) / 2 = u := by omega
  simp only [oddOrbitNat, hk, hik, hjod, ↓reduceIte]

private theorem oddOrbitNat_step {m i : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hi : i + 1 < m - 1) :
    oddPhiNat m (oddOrbitNat m i) = oddOrbitNat m (i + 1) := by
  rcases hm_odd with ⟨u, rfl⟩
  have hk : (2 * u + 1 - 1) / 2 = u := by omega
  have hlhs :
      (oddOrbitNat (2 * u + 1) i = (u + 1) / 2 - i / 2 ∧ i < u ∧ i % 2 = 0) ∨
      (oddOrbitNat (2 * u + 1) i = (u + 1) / 2 + (i + 1) / 2 ∧ i < u ∧ i % 2 = 1) ∨
      (oddOrbitNat (2 * u + 1) i = (u + 1) / 2 + (u - (2 * u - 1 - i) / 2) ∧
        u ≤ i ∧ (2 * u - 1 - i) % 2 = 0) ∨
      (oddOrbitNat (2 * u + 1) i = (2 * u + 1) + (u + 1) / 2 - (u - (2 * u - 1 - i) / 2) ∧
        u ≤ i ∧ (2 * u - 1 - i) % 2 = 1) := by
    by_cases hik : i < u
    · by_cases hiev : i % 2 = 0
      · exact Or.inl ⟨oddOrbitNat_of_lt_even hik hiev, hik, hiev⟩
      · exact Or.inr (Or.inl ⟨oddOrbitNat_of_lt_odd hik hiev, hik, by omega⟩)
    · by_cases hjev : (2 * u - 1 - i) % 2 = 0
      · exact Or.inr (Or.inr (Or.inl ⟨oddOrbitNat_of_ge_even hik hjev, by omega, hjev⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨oddOrbitNat_of_ge_odd hik hjev, by omega, by omega⟩))
  have hrhs :
      (oddOrbitNat (2 * u + 1) (i + 1) = (u + 1) / 2 - (i + 1) / 2 ∧
        i + 1 < u ∧ (i + 1) % 2 = 0) ∨
      (oddOrbitNat (2 * u + 1) (i + 1) = (u + 1) / 2 + (i + 2) / 2 ∧
        i + 1 < u ∧ (i + 1) % 2 = 1) ∨
      (oddOrbitNat (2 * u + 1) (i + 1) = (u + 1) / 2 + (u - (2 * u - 1 - (i + 1)) / 2) ∧
        u ≤ i + 1 ∧ (2 * u - 1 - (i + 1)) % 2 = 0) ∨
      (oddOrbitNat (2 * u + 1) (i + 1) =
          (2 * u + 1) + (u + 1) / 2 - (u - (2 * u - 1 - (i + 1)) / 2) ∧
        u ≤ i + 1 ∧ (2 * u - 1 - (i + 1)) % 2 = 1) := by
    by_cases hik : i + 1 < u
    · by_cases hiev : (i + 1) % 2 = 0
      · exact Or.inl ⟨oddOrbitNat_of_lt_even hik hiev, hik, hiev⟩
      · exact Or.inr (Or.inl ⟨oddOrbitNat_of_lt_odd hik hiev, hik, by omega⟩)
    · by_cases hjev : (2 * u - 1 - (i + 1)) % 2 = 0
      · exact Or.inr (Or.inr (Or.inl ⟨oddOrbitNat_of_ge_even hik hjev, by omega, hjev⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨oddOrbitNat_of_ge_odd hik hjev, by omega, by omega⟩))
  rcases hlhs with ⟨hl, h1, h2⟩ | ⟨hl, h1, h2⟩ | ⟨hl, h1, h2⟩ | ⟨hl, h1, h2⟩
  · rcases hrhs with ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩
    all_goals rw [hl, hr]
    all_goals simp only [oddPhiNat, hk]
    all_goals split_ifs
    all_goals omega
  · rcases hrhs with ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩
    all_goals rw [hl, hr]
    all_goals simp only [oddPhiNat, hk]
    all_goals split_ifs
    all_goals omega
  · rcases hrhs with ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩
    all_goals rw [hl, hr]
    all_goals simp only [oddPhiNat, hk]
    all_goals split_ifs
    all_goals omega
  · rcases hrhs with ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩ | ⟨hr, _h3, _h4⟩
    all_goals rw [hl, hr]
    all_goals simp only [oddPhiNat, hk]
    all_goals split_ifs
    all_goals omega

private theorem oddOrbitNat_lt {m i : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hi : i < m - 1) :
    oddOrbitNat m i < m := by
  rcases hm_odd with ⟨u, rfl⟩
  simp only [oddOrbitNat]
  split_ifs
  all_goals omega

private theorem oddOrbitIdxNat_lt {m x : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hx_pos : 0 < x) (hx_lt : x < m) :
    oddOrbitIdxNat m x < m - 1 := by
  rcases hm_odd with ⟨u, rfl⟩
  simp only [oddOrbitIdxNat]
  split_ifs
  all_goals omega

private theorem oddOrbitNat_oddOrbitIdxNat {m x : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hx_pos : 0 < x) (hx_lt : x < m) :
    oddOrbitNat m (oddOrbitIdxNat m x) = x := by
  rcases hm_odd with ⟨u, rfl⟩
  simp only [oddOrbitIdxNat]
  split_ifs
  all_goals simp only [oddOrbitNat]
  all_goals split_ifs
  all_goals omega

private theorem oddZModRotPerm_pow_orbit0 {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∀ i < m - 1,
      ((oddZModRotPerm m) ^ i) (oddOrbitNat m 0 : ZMod m) = (oddOrbitNat m i : ZMod m)
  | 0, _ => rfl
  | i + 1, hi => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      oddZModRotPerm_pow_orbit0 hm_odd hm3 i (by omega),
      oddZModRotPerm_apply_natCast hm_odd hm3 (oddOrbitNat_lt hm_odd hm3 (by omega)),
      oddOrbitNat_step hm_odd hm3 hi]

/-- `oddZModRotPerm m` is a rotational additive orthomorphism of `ZMod m` for every odd `m ≥ 3`. -/
theorem oddZModRotPerm_isAddRotationalOrtho {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    IsAddRotationalOrtho (oddZModRotPerm m) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨oddZModRotPerm_zero m, ?_, ?_⟩
  · rw [isAddOrtho_iff_injective]
    intro x y hxy
    dsimp only at hxy
    have hx_eq : oddZModRotPerm m x = (oddPhiNat m x.val : ZMod m) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact oddZModRotPerm_apply_natCast hm_odd hm3 x.val_lt
    have hy_eq : oddZModRotPerm m y = (oddPhiNat m y.val : ZMod m) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      exact oddZModRotPerm_apply_natCast hm_odd hm3 y.val_lt
    have hxy' : (oddPhiNat m x.val : ZMod m) - (x.val : ZMod m) =
        (oddPhiNat m y.val : ZMod m) - (y.val : ZMod m) := by
      calc
        (oddPhiNat m x.val : ZMod m) - (x.val : ZMod m) = oddZModRotPerm m x - x := by
          rw [hx_eq, ZMod.natCast_zmod_val]
        _ = oddZModRotPerm m y - y := hxy
        _ = (oddPhiNat m y.val : ZMod m) - (y.val : ZMod m) := by
          rw [hy_eq, ZMod.natCast_zmod_val]
    exact ZMod.val_injective m (oddPhiNat_diff_inj hm_odd hm3 x.val_lt y.val_lt hxy')
  · have hwrap : ((oddZModRotPerm m) ^ (m - 1)) (oddOrbitNat m 0 : ZMod m) =
        (oddOrbitNat m 0 : ZMod m) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1, pow_succ', Equiv.Perm.mul_apply,
        oddZModRotPerm_pow_orbit0 hm_odd hm3 (m - 2) (by omega),
        oddZModRotPerm_apply_natCast hm_odd hm3 (oddOrbitNat_lt hm_odd hm3 (by omega))]
      have hlast : oddPhiNat m (oddOrbitNat m (m - 2)) = oddOrbitNat m 0 := by
        rcases hm_odd with ⟨u, rfl⟩
        have hk : (2 * u + 1 - 1) / 2 = u := by omega
        have hlhs : oddOrbitNat (2 * u + 1) (2 * u + 1 - 2) = (u + 1) / 2 + u := by
          rw [oddOrbitNat_of_ge_even (by omega) (by omega)]
          omega
        have hrhs : oddOrbitNat (2 * u + 1) 0 = (u + 1) / 2 := by
          rw [oddOrbitNat_of_lt_even (by omega) rfl]
          omega
        rw [hlhs, hrhs]
        simp only [oddPhiNat, hk]
        split_ifs
        all_goals omega
      rw [hlast]
    intro x y hx hy
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0)
    have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h0 ↦ hy ((ZMod.val_eq_zero y).mp h0)
    let ix := oddOrbitIdxNat m x.val
    let iy := oddOrbitIdxNat m y.val
    have hix_lt : ix < m - 1 := oddOrbitIdxNat_lt hm_odd hm3 hx_pos x.val_lt
    have hiy_lt : iy < m - 1 := oddOrbitIdxNat_lt hm_odd hm3 hy_pos y.val_lt
    have horb_x : ((oddZModRotPerm m) ^ ix) (oddOrbitNat m 0 : ZMod m) = x := by
      rw [oddZModRotPerm_pow_orbit0 hm_odd hm3 ix hix_lt,
        oddOrbitNat_oddOrbitIdxNat hm_odd hm3 hx_pos x.val_lt, ZMod.natCast_zmod_val]
    have horb_y : ((oddZModRotPerm m) ^ iy) (oddOrbitNat m 0 : ZMod m) = y := by
      rw [oddZModRotPerm_pow_orbit0 hm_odd hm3 iy hiy_lt,
        oddOrbitNat_oddOrbitIdxNat hm_odd hm3 hy_pos y.val_lt, ZMod.natCast_zmod_val]
    by_cases hle : ix ≤ iy
    · refine ⟨iy - ix, ?_⟩
      have hsum : (iy - ix) + ix = iy := by omega
      rw [← horb_x, ← Equiv.Perm.mul_apply, ← pow_add, hsum, horb_y]
    · refine ⟨(m - 1 - ix) + iy, ?_⟩
      have hsum : ((m - 1 - ix) + iy) + ix = iy + (m - 1) := by omega
      rw [← horb_x, ← Equiv.Perm.mul_apply, ← pow_add, hsum, pow_add, Equiv.Perm.mul_apply,
        hwrap, horb_y]

/-- Every nontrivial finite cyclic group `ZMod m` of odd order `m > 1` is additively
R-sequenceable. -/
theorem isAddRSequenceable_zmod_of_odd {m : ℕ} (hm_odd : Odd m) (hm_gt : 1 < m) :
    IsAddRSequenceable (ZMod m) := by
  have hm3 : 3 ≤ m := by
    rw [Nat.odd_iff] at hm_odd
    omega
  have : Fact (1 < m) := ⟨hm_gt⟩
  exact (oddZModRotPerm_isAddRotationalOrtho hm_odd hm3).isAddRSequenceable

end OddCyclicRotational

section OddCyclicFourSplice

/-- Natural-number value formula on `{0, ..., m - 1}` for
`negConjPerm (ZMod m) (oddZModRotPerm m)⁻¹`. -/
@[expose]
def oddPsiNat (m x : ℕ) : ℕ :=
  if x = 0 then 0 else m - oddPhiInvNat m (m - x)

private theorem oddPsiNat_of_ne_zero {m x : ℕ} (hx : x ≠ 0) :
    oddPsiNat m x = m - oddPhiInvNat m (m - x) := by
  simp [oddPsiNat, hx]

private theorem oddPsi_apply_natCast {m x : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hx : x < m) :
    negConjPerm (ZMod m) (oddZModRotPerm m)⁻¹ (x : ZMod m) = (oddPsiNat m x : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  rw [negConjPerm_apply]
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : (oddZModRotPerm m)⁻¹ 0 = 0 :=
      ((oddZModRotPerm_isAddRotationalOrtho hm_odd hm3).inv).1
    simp [oddPsiNat, h0]
  · have hneg_x : -(x : ZMod m) = ((m - x : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hmx_lt : m - x < m := by omega
    have hinv_lt : oddPhiInvNat m (m - x) < m := oddPhiInvNat_lt hm_odd hm3 hmx_lt
    rw [hneg_x, oddZModRotPerm_symm_apply_natCast hm_odd hm3 hmx_lt]
    simp only [oddPsiNat, hx0, ↓reduceIte]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]

private theorem natCast_ne_zero_of_pos_lt {m a : ℕ} (hpos : 0 < a) (hlt : a < m) :
    (a : ZMod m) ≠ 0 := by
  intro h0
  have hv : (a : ZMod m).val = 0 := by rw [h0, ZMod.val_zero]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
  omega

private theorem natCast_ne_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    (a : ZMod m) ≠ (b : ZMod m) := by
  intro heq
  have hv : (a : ZMod m).val = (b : ZMod m).val := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hne hv

private theorem hasOddFourSplice_of_nat_eval {m : ℕ} {f : Equiv.Perm (ZMod m)}
    {F : ℕ → ℕ}
    (hf : ∀ x < m, f (x : ZMod m) = (F x : ZMod m))
    {q₂ q₁ q₃ fq₁ fq₃ : ℕ}
    (hq₂_pos : 0 < q₂) (hq₂_lt : q₂ < m)
    (hq₁_eq : F q₂ = q₁) (hq₁_pos : 0 < q₁) (hq₁_lt : q₁ < m)
    (hq₃_eq : (if q₁ ≤ q₂ then q₂ - q₁ else m + q₂ - q₁) = q₃)
    (hq₃_pos : 0 < q₃) (hq₃_lt : q₃ < m) (hq₃_ne_q₁ : q₃ ≠ q₁)
    (hfq₁_eq : F q₁ = fq₁) (hfq₃_eq : F q₃ = fq₃)
    (hrel : fq₁ + q₃ = fq₃ ∨ fq₁ + q₃ = fq₃ + m) :
    HasOddFourSplice f := by
  have hf_q₂ : f (q₂ : ZMod m) = (q₁ : ZMod m) := by rw [hf q₂ hq₂_lt, hq₁_eq]
  have hsub_q₃ : (q₂ : ZMod m) - (q₁ : ZMod m) = (q₃ : ZMod m) := by
    rw [← hq₃_eq]
    by_cases hle : q₁ ≤ q₂
    · simp only [hle, ↓reduceIte]
      rw [Nat.cast_sub hle]
    · simp only [hle, ↓reduceIte]
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
  have hf_q₁ : f (q₁ : ZMod m) = (fq₁ : ZMod m) := by rw [hf q₁ hq₁_lt, hfq₁_eq]
  have hf_q₃ : f (q₃ : ZMod m) = (fq₃ : ZMod m) := by rw [hf q₃ hq₃_lt, hfq₃_eq]
  refine ⟨(q₂ : ZMod m),
    natCast_ne_zero_of_pos_lt hq₂_pos hq₂_lt,
    by
      rw [hf_q₂]
      exact natCast_ne_zero_of_pos_lt hq₁_pos hq₁_lt,
    by
      rw [hf_q₂, hsub_q₃]
      exact natCast_ne_zero_of_pos_lt hq₃_pos hq₃_lt,
    by
      rw [hf_q₂, hsub_q₃]
      exact natCast_ne_of_lt hq₃_lt hq₁_lt hq₃_ne_q₁,
    ?_⟩
  rw [hf_q₂, hsub_q₃, hf_q₁, hf_q₃, eq_sub_iff_add_eq]
  rcases hrel with h1 | h2
  · calc
      (fq₁ : ZMod m) + (q₃ : ZMod m) = ((fq₁ + q₃ : ℕ) : ZMod m) := (Nat.cast_add fq₁ q₃).symm
      _ = (fq₃ : ZMod m) := by rw [h1]
  · calc
      (fq₁ : ZMod m) + (q₃ : ZMod m) = ((fq₁ + q₃ : ℕ) : ZMod m) := (Nat.cast_add fq₁ q₃).symm
      _ = ((fq₃ + m : ℕ) : ZMod m) := by rw [h2]
      _ = (fq₃ : ZMod m) := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]

private def OddNatSpliceWitness (m : ℕ) : Prop :=
  ∃ (usePsi : Bool) (q₂ q₁ q₃ fq₁ fq₃ : ℕ),
    let F : ℕ → ℕ := if usePsi then oddPsiNat m else oddPhiNat m
    0 < q₂ ∧ q₂ < m ∧
    F q₂ = q₁ ∧ 0 < q₁ ∧ q₁ < m ∧
    (if q₁ ≤ q₂ then q₂ - q₁ else m + q₂ - q₁) = q₃ ∧
    0 < q₃ ∧ q₃ < m ∧ q₃ ≠ q₁ ∧
    F q₁ = fq₁ ∧ F q₃ = fq₃ ∧
    (fq₁ + q₃ = fq₃ ∨ fq₁ + q₃ = fq₃ + m)

private theorem exists_oddFourSplice_nat_low {m : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m)
    (hm7 : m ≠ 7) (hm_eq5 : m ≠ 5) (hlow : m % 20 < 10) :
    OddNatSpliceWitness m := by
  have hrem : m % 20 = 1 ∨ m % 20 = 3 ∨ m % 20 = 5 ∨ m % 20 = 7 ∨ m % 20 = 9 := by
    rw [Nat.odd_iff] at hm_odd
    omega
  rcases hrem with hr1 | hr3 | hr5 | hr7 | hr9
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 1 := ⟨m / 20, by omega⟩
    clear hr1 hm_odd hlow
    subst ht
    have _ht1 : 1 ≤ t := by omega
    have hk : (20 * t + 1 - 1) / 2 = 10 * t := by omega
    have hr : (10 * t + 1) / 2 = 5 * t := by omega
    refine ⟨false, 6 * t, 4 * t, 2 * t, 6 * t + 1, 8 * t + 1,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPhiNat (20 * t + 1) (6 * t) = 4 * t
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 1) (4 * t) = 6 * t + 1
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 1) (2 * t) = 8 * t + 1
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 3 := ⟨m / 20, by omega⟩
    clear hr3 hm_odd hlow
    subst ht
    have _ht1 : 1 ≤ t := by omega
    have hk : (20 * t + 3 - 1) / 2 = 10 * t + 1 := by omega
    have hr : (10 * t + 1 + 1) / 2 = 5 * t + 1 := by omega
    refine ⟨false, 2 * t + 1, 8 * t + 2, 14 * t + 2, 2 * t, 16 * t + 2,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPhiNat (20 * t + 3) (2 * t + 1) = 8 * t + 2
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 3) (8 * t + 2) = 2 * t
      simp only [oddPhiNat, hk, hr]
      have h1 : ¬ (8 * t + 2 = 0) := by omega
      have h2 : ¬ (8 * t + 2 ≤ 5 * t + 1) := by omega
      have h3 : 8 * t + 2 ≤ 2 * (5 * t + 1) - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      omega
    · change oddPhiNat (20 * t + 3) (14 * t + 2) = 16 * t + 2
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 5 := ⟨m / 20, by omega⟩
    clear hr5 hm_odd hlow
    subst ht
    have ht1 : 1 ≤ t := by omega
    have hk : (20 * t + 5 - 1) / 2 = 10 * t + 2 := by omega
    have hr : (10 * t + 2 + 1) / 2 = 5 * t + 1 := by omega
    refine ⟨true, 18 * t + 5, 12 * t + 3, 6 * t + 2, 18 * t + 4, 4 * t + 1,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPsiNat (20 * t + 5) (18 * t + 5) = 12 * t + 3
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 5) (12 * t + 3) = 18 * t + 4
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 5) (6 * t + 2) = 4 * t + 1
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 7 := ⟨m / 20, by omega⟩
    clear hr7 hm_odd hlow
    subst ht
    have ht1 : 1 ≤ t := by omega
    have hk : (20 * t + 7 - 1) / 2 = 10 * t + 3 := by omega
    have hr : (10 * t + 3 + 1) / 2 = 5 * t + 2 := by omega
    refine ⟨true, 14 * t + 4, 16 * t + 5, 18 * t + 6, 14 * t + 5, 12 * t + 4,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPsiNat (20 * t + 7) (14 * t + 4) = 16 * t + 5
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 7) (16 * t + 5) = 14 * t + 5
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 7) (18 * t + 6) = 12 * t + 4
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 9 := ⟨m / 20, by omega⟩
    clear hr9 hm_odd hlow
    subst ht
    have hk : (20 * t + 9 - 1) / 2 = 10 * t + 4 := by omega
    have hr : (10 * t + 4 + 1) / 2 = 5 * t + 2 := by omega
    refine ⟨true, 6 * t + 3, 4 * t + 2, 2 * t + 1, 6 * t + 4, 8 * t + 5,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPsiNat (20 * t + 9) (6 * t + 3) = 4 * t + 2
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 9) (4 * t + 2) = 6 * t + 4
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 9) (2 * t + 1) = 8 * t + 5
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega

private theorem exists_oddFourSplice_nat_high {m : ℕ} (hm_odd : Odd m) (hhigh : ¬ m % 20 < 10) :
    OddNatSpliceWitness m := by
  have hrem : m % 20 = 11 ∨ m % 20 = 13 ∨ m % 20 = 15 ∨ m % 20 = 17 ∨ m % 20 = 19 := by
    rw [Nat.odd_iff] at hm_odd
    omega
  rcases hrem with hr11 | hr13 | hr15 | hr17 | hr19
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 11 := ⟨m / 20, by omega⟩
    clear hr11 hm_odd hhigh
    subst ht
    have hk : (20 * t + 11 - 1) / 2 = 10 * t + 5 := by omega
    have hr : (10 * t + 5 + 1) / 2 = 5 * t + 3 := by omega
    refine ⟨true, 6 * t + 3, 4 * t + 2, 2 * t + 1, 6 * t + 4, 8 * t + 5,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPsiNat (20 * t + 11) (6 * t + 3) = 4 * t + 2
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 11) (4 * t + 2) = 6 * t + 4
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 11) (2 * t + 1) = 8 * t + 5
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 13 := ⟨m / 20, by omega⟩
    clear hr13 hm_odd hhigh
    subst ht
    have hk : (20 * t + 13 - 1) / 2 = 10 * t + 6 := by omega
    have hr : (10 * t + 6 + 1) / 2 = 5 * t + 3 := by omega
    refine ⟨true, 2 * t + 2, 8 * t + 6, 14 * t + 9, 2 * t + 1, 16 * t + 10,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPsiNat (20 * t + 13) (2 * t + 2) = 8 * t + 6
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 13) (8 * t + 6) = 2 * t + 1
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPsiNat (20 * t + 13) (14 * t + 9) = 16 * t + 10
      rw [oddPsiNat_of_ne_zero (by omega)]
      simp only [oddPhiInvNat, hk, hr]
      split_ifs
      all_goals omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 15 := ⟨m / 20, by omega⟩
    clear hr15 hm_odd hhigh
    subst ht
    have hk : (20 * t + 15 - 1) / 2 = 10 * t + 7 := by omega
    have hr : (10 * t + 7 + 1) / 2 = 5 * t + 4 := by omega
    refine ⟨false, 18 * t + 14, 12 * t + 9, 6 * t + 5, 18 * t + 13, 4 * t + 3,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPhiNat (20 * t + 15) (18 * t + 14) = 12 * t + 9
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 15) (12 * t + 9) = 18 * t + 13
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 15) (6 * t + 5) = 4 * t + 3
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 17 := ⟨m / 20, by omega⟩
    clear hr17 hm_odd hhigh
    subst ht
    have hk : (20 * t + 17 - 1) / 2 = 10 * t + 8 := by omega
    have hr : (10 * t + 8 + 1) / 2 = 5 * t + 4 := by omega
    refine ⟨false, 14 * t + 11, 16 * t + 13, 18 * t + 15, 14 * t + 12, 12 * t + 10,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPhiNat (20 * t + 17) (14 * t + 11) = 16 * t + 13
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 17) (16 * t + 13) = 14 * t + 12
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 17) (18 * t + 15) = 12 * t + 10
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 20 * t + 19 := ⟨m / 20, by omega⟩
    clear hr19 hm_odd hhigh
    subst ht
    have hk : (20 * t + 19 - 1) / 2 = 10 * t + 9 := by omega
    have hr : (10 * t + 9 + 1) / 2 = 5 * t + 5 := by omega
    refine ⟨false, 6 * t + 6, 4 * t + 4, 2 * t + 2, 6 * t + 7, 8 * t + 9,
      by omega, by omega, ?_, by omega, by omega, ?_, by omega, by omega, by omega,
      ?_, ?_, by omega⟩
    · change oddPhiNat (20 * t + 19) (6 * t + 6) = 4 * t + 4
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 19) (4 * t + 4) = 6 * t + 7
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega
    · change oddPhiNat (20 * t + 19) (2 * t + 2) = 8 * t + 9
      simp only [oddPhiNat, hk, hr]
      split_ifs
      all_goals omega

/-- **Odd Cyclic Four-Point Splice Witness Theorem**: every odd `m ≥ 5` with `m ≠ 7` admits a
rotational additive orthomorphism `Φ` on `ZMod m` satisfying `HasOddFourSplice Φ`. -/
theorem exists_oddFourSplice_zmod_of_odd {m : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m) (hm7 : m ≠ 7) :
    ∃ Φ : Equiv.Perm (ZMod m), IsAddRotationalOrtho Φ ∧ HasOddFourSplice Φ := by
  have hwit : OddNatSpliceWitness m := by
    by_cases hm_eq5 : m = 5
    · subst hm_eq5
      refine ⟨false, 1, 2, 4, 4, 3, ?_⟩
      decide
    · by_cases hlow : m % 20 < 10
      · exact exists_oddFourSplice_nat_low hm_odd hm5 hm7 hm_eq5 hlow
      · exact exists_oddFourSplice_nat_high hm_odd hlow
  obtain ⟨usePsi, q₂, q₁, q₃, fq₁, fq₃, hq₂_pos, hq₂_lt, hq₁_eq, hq₁_pos, hq₁_lt, hq₃_eq,
      hq₃_pos, hq₃_lt, hq₃_ne, hfq₁_eq, hfq₃_eq, hrel⟩ := hwit
  have hm3 : 3 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let φ := oddZModRotPerm m
  have hφ : IsAddRotationalOrtho φ := oddZModRotPerm_isAddRotationalOrtho hm_odd hm3
  cases usePsi
  · refine ⟨φ, hφ,
      hasOddFourSplice_of_nat_eval (fun x hx ↦ oddZModRotPerm_apply_natCast hm_odd hm3 hx)
        hq₂_pos hq₂_lt hq₁_eq hq₁_pos hq₁_lt hq₃_eq hq₃_pos hq₃_lt hq₃_ne hfq₁_eq hfq₃_eq hrel⟩
  · refine ⟨negConjPerm (ZMod m) φ⁻¹, hφ.inv.negConj,
      hasOddFourSplice_of_nat_eval (fun x hx ↦ oddPsi_apply_natCast hm_odd hm3 hx)
        hq₂_pos hq₂_lt hq₁_eq hq₁_pos hq₁_lt hq₃_eq hq₃_pos hq₃_lt hq₃_ne hfq₁_eq hfq₃_eq hrel⟩

end OddCyclicFourSplice

end PaperLib.FriedlanderGordonMiller
