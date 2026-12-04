/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.RotationalOrtho

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Rotational Orthomorphisms and Even Four-Point Splices on `ZMod 2 × ZMod (2 * b)`

This module establishes `exists_evenFourSplice_zmod_two_prod`: for every integer
`b ≥ 2`, the direct product `ZMod 2 × ZMod (2 * b)` admits a rotational additive orthomorphism `Φ`
satisfying `HasEvenFourSplice Φ`, and is therefore additively R-sequenceable
(`isAddRSequenceable_zmod_two_prod_even`).

It also provides the general finite orbit-table constructor `orbitTablePerm` and its
verification theorem `isAddRotationalOrtho_orbitTablePerm`, used here for the `b = 2`
base group `ZMod 2 × ZMod 4` and downstream for the small non-cyclic 2-group base tables.
-/

public section

namespace PaperLib.FriedlanderGordonMiller

section OrbitTable

/-- Forward map of the permutation on `G` cycling a `0`-free table `g : Fin M → G` (`0 < M`) and
fixing every element outside the range of `g`. -/
@[expose]
def orbitTableFun {G : Type*} [DecidableEq G] {M : ℕ} (g : Fin M → G) (hM : 0 < M) (x : G) : G :=
  match (List.finRange M).find? (fun i ↦ decide (g i = x)) with
  | some i => g ⟨(i.1 + 1) % M, Nat.mod_lt _ hM⟩
  | none => x

/-- Inverse map of `orbitTableFun g hM`. -/
@[expose]
def orbitTableInv {G : Type*} [DecidableEq G] {M : ℕ} (g : Fin M → G) (hM : 0 < M) (x : G) : G :=
  match (List.finRange M).find? (fun i ↦ decide (g i = x)) with
  | some i => g ⟨(i.1 + M - 1) % M, Nat.mod_lt _ hM⟩
  | none => x

/-- Permutation of `G` packaged from `orbitTableFun` and `orbitTableInv`. -/
@[expose]
def orbitTablePerm {G : Type*} [DecidableEq G] {M : ℕ} (g : Fin M → G) (hM : 0 < M)
    (hl : ∀ x : G, orbitTableInv g hM (orbitTableFun g hM x) = x)
    (hr : ∀ x : G, orbitTableFun g hM (orbitTableInv g hM x) = x) : Equiv.Perm G where
  toFun := orbitTableFun g hM
  invFun := orbitTableInv g hM
  left_inv := hl
  right_inv := hr

@[simp]
theorem orbitTablePerm_apply {G : Type*} [DecidableEq G] {M : ℕ} (g : Fin M → G) (hM : 0 < M)
    (hl : ∀ x : G, orbitTableInv g hM (orbitTableFun g hM x) = x)
    (hr : ∀ x : G, orbitTableFun g hM (orbitTableInv g hM x) = x) (x : G) :
    orbitTablePerm g hM hl hr x = orbitTableFun g hM x :=
  rfl

/-- Decidable verification criterion showing that `orbitTablePerm g hM hl hr` is a rotational
additive orthomorphism of `G`. -/
theorem isAddRotationalOrtho_orbitTablePerm {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {M : ℕ} (g : Fin M → G) (hM : 0 < M)
    (hl : ∀ x : G, orbitTableInv g hM (orbitTableFun g hM x) = x)
    (hr : ∀ x : G, orbitTableFun g hM (orbitTableInv g hM x) = x)
    (h0 : orbitTableFun g hM 0 = 0)
    (hortho : ∀ x y : G, orbitTableFun g hM x - x = orbitTableFun g hM y - y → x = y)
    (hstep : ∀ i : Fin M, orbitTableFun g hM (g i) = g ⟨(i.1 + 1) % M, Nat.mod_lt _ hM⟩)
    (hsurj : ∀ x : G, x ≠ 0 → ∃ i : Fin M, g i = x) :
    IsAddRotationalOrtho (orbitTablePerm g hM hl hr) := by
  let Φ := orbitTablePerm g hM hl hr
  let g0 : G := g ⟨0, hM⟩
  have hpow : ∀ k : ℕ, (hlk : k < M) → (Φ ^ k) g0 = g ⟨k, hlk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ n ih =>
      intro hlt
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      change orbitTableFun g hM (g ⟨n, by omega⟩) = g ⟨n + 1, hlt⟩
      rw [hstep ⟨n, by omega⟩]
      congr 1
      ext
      exact Nat.mod_eq_of_lt hlt
  have hwrap : (Φ ^ M) g0 = g0 := by
    have hsplit : M = (M - 1) + 1 := by omega
    rw [hsplit, pow_succ', Equiv.Perm.mul_apply, hpow (M - 1) (by omega)]
    change orbitTableFun g hM (g ⟨M - 1, by omega⟩) = g ⟨0, hM⟩
    rw [hstep ⟨M - 1, by omega⟩]
    congr 1
    ext
    dsimp only
    rw [show M - 1 + 1 = M by omega, Nat.mod_self]
  refine ⟨h0, isAddOrtho_iff_injective.mpr hortho, fun x y hx hy ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hsurj x hx
  obtain ⟨j, rfl⟩ := hsurj y hy
  by_cases hij : i.1 ≤ j.1
  · refine ⟨j.1 - i.1, ?_⟩
    rw [← hpow i.1 i.2, ← Equiv.Perm.mul_apply, ← pow_add, show j.1 - i.1 + i.1 = j.1 by omega,
      hpow j.1 j.2]
  · refine ⟨j.1 + (M - i.1), ?_⟩
    rw [← hpow i.1 i.2, ← Equiv.Perm.mul_apply, ← pow_add,
      show j.1 + (M - i.1) + i.1 = j.1 + M by omega, pow_add, Equiv.Perm.mul_apply, hwrap,
      hpow j.1 j.2]

private def zmodTwoFourTable : Fin 7 → ZMod 2 × ZMod 4 :=
  ![(0, 2), (0, 1), (1, 1), (0, 3), (1, 0), (1, 2), (1, 3)]

private def zmodTwoFourPerm : Equiv.Perm (ZMod 2 × ZMod 4) :=
  orbitTablePerm zmodTwoFourTable (by decide) (by decide) (by decide)

private theorem exists_evenFourSplice_zmod_two_four :
    ∃ Φ : Equiv.Perm (ZMod 2 × ZMod 4), IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ :=
  ⟨zmodTwoFourPerm,
    isAddRotationalOrtho_orbitTablePerm zmodTwoFourTable (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    ⟨(0, 1), by decide, by decide, by decide, by decide, by decide⟩⟩

end OrbitTable

section NatPairBridge

private def natPairPerm (M : ℕ) (hM : 2 ≤ M) (phi phiInv : ℕ × ℕ → ℕ × ℕ)
    (hphi_bnd : ∀ e < 2, ∀ y < M, (phi (e, y)).1 < 2 ∧ (phi (e, y)).2 < M)
    (hinv_bnd : ∀ e < 2, ∀ y < M, (phiInv (e, y)).1 < 2 ∧ (phiInv (e, y)).2 < M)
    (hleft : ∀ e < 2, ∀ y < M, phiInv (phi (e, y)) = (e, y))
    (hright : ∀ e < 2, ∀ y < M, phi (phiInv (e, y)) = (e, y)) :
    Equiv.Perm (ZMod 2 × ZMod M) where
  toFun p :=
    let r := phi (p.1.val, p.2.val)
    ((r.1 : ZMod 2), (r.2 : ZMod M))
  invFun p :=
    let r := phiInv (p.1.val, p.2.val)
    ((r.1 : ZMod 2), (r.2 : ZMod M))
  left_inv p := by
    have : NeZero M := ⟨by omega⟩
    dsimp only
    have h1 : p.1.val < 2 := p.1.val_lt
    have h2 : p.2.val < M := p.2.val_lt
    have hbnd := hphi_bnd p.1.val h1 p.2.val h2
    have hv1 : ((phi (p.1.val, p.2.val)).1 : ZMod 2).val = (phi (p.1.val, p.2.val)).1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hbnd.1]
    have hv2 : ((phi (p.1.val, p.2.val)).2 : ZMod M).val = (phi (p.1.val, p.2.val)).2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hbnd.2]
    rw [hv1, hv2, Prod.mk.eta, hleft p.1.val h1 p.2.val h2]
    ext
    · exact ZMod.natCast_zmod_val p.1
    · exact ZMod.natCast_zmod_val p.2
  right_inv p := by
    have : NeZero M := ⟨by omega⟩
    dsimp only
    have h1 : p.1.val < 2 := p.1.val_lt
    have h2 : p.2.val < M := p.2.val_lt
    have hbnd := hinv_bnd p.1.val h1 p.2.val h2
    have hv1 : ((phiInv (p.1.val, p.2.val)).1 : ZMod 2).val = (phiInv (p.1.val, p.2.val)).1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hbnd.1]
    have hv2 : ((phiInv (p.1.val, p.2.val)).2 : ZMod M).val = (phiInv (p.1.val, p.2.val)).2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hbnd.2]
    rw [hv1, hv2, Prod.mk.eta, hright p.1.val h1 p.2.val h2]
    ext
    · exact ZMod.natCast_zmod_val p.1
    · exact ZMod.natCast_zmod_val p.2

private theorem natPairPerm_apply_natCast {M e y : ℕ} (hM : 2 ≤ M)
    (phi phiInv : ℕ × ℕ → ℕ × ℕ)
    (hphi_bnd : ∀ e < 2, ∀ y < M, (phi (e, y)).1 < 2 ∧ (phi (e, y)).2 < M)
    (hinv_bnd : ∀ e < 2, ∀ y < M, (phiInv (e, y)).1 < 2 ∧ (phiInv (e, y)).2 < M)
    (hleft : ∀ e < 2, ∀ y < M, phiInv (phi (e, y)) = (e, y))
    (hright : ∀ e < 2, ∀ y < M, phi (phiInv (e, y)) = (e, y))
    (he : e < 2) (hy : y < M) :
    natPairPerm M hM phi phiInv hphi_bnd hinv_bnd hleft hright ((e : ZMod 2), (y : ZMod M)) =
      (((phi (e, y)).1 : ZMod 2), ((phi (e, y)).2 : ZMod M)) := by
  have : NeZero M := ⟨by omega⟩
  change (((phi ((e : ZMod 2).val, (y : ZMod M).val)).1 : ZMod 2),
      ((phi ((e : ZMod 2).val, (y : ZMod M).val)).2 : ZMod M)) = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt he, ZMod.val_natCast, Nat.mod_eq_of_lt hy]

private theorem zmod_two_sub_eq_imp {e₁ x₁ e₂ x₂ : ℕ}
    (he₁ : e₁ < 2) (hx₁ : x₁ < 2) (he₂ : e₂ < 2) (hx₂ : x₂ < 2)
    (h : (e₁ : ZMod 2) - (x₁ : ZMod 2) = (e₂ : ZMod 2) - (x₂ : ZMod 2)) :
    (e₁ + x₁) % 2 = (e₂ + x₂) % 2 := by
  have h1 : e₁ = 0 ∨ e₁ = 1 := by omega
  have h2 : x₁ = 0 ∨ x₁ = 1 := by omega
  have h3 : e₂ = 0 ∨ e₂ = 1 := by omega
  have h4 : x₂ = 0 ∨ x₂ = 1 := by omega
  rcases h1 with rfl | rfl
  all_goals rcases h2 with rfl | rfl
  all_goals rcases h3 with rfl | rfl
  all_goals rcases h4 with rfl | rfl
  all_goals revert h
  all_goals decide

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

private theorem isAddRotationalOrtho_natPairPerm {M : ℕ} (hM : 2 ≤ M)
    (phi phiInv : ℕ × ℕ → ℕ × ℕ) (orb : ℕ → ℕ × ℕ) (orbIdx : ℕ → ℕ → ℕ)
    (hphi_bnd : ∀ e < 2, ∀ y < M, (phi (e, y)).1 < 2 ∧ (phi (e, y)).2 < M)
    (hinv_bnd : ∀ e < 2, ∀ y < M, (phiInv (e, y)).1 < 2 ∧ (phiInv (e, y)).2 < M)
    (hleft : ∀ e < 2, ∀ y < M, phiInv (phi (e, y)) = (e, y))
    (hright : ∀ e < 2, ∀ y < M, phi (phiInv (e, y)) = (e, y))
    (h00 : phi (0, 0) = (0, 0))
    (hdiff : ∀ e₁ < 2, ∀ y₁ < M, ∀ e₂ < 2, ∀ y₂ < M,
      ((phi (e₁, y₁)).1 + e₁) % 2 = ((phi (e₂, y₂)).1 + e₂) % 2 →
      ((phi (e₁, y₁)).2 + y₂ = (phi (e₂, y₂)).2 + y₁ ∨
       (phi (e₁, y₁)).2 + y₂ + M = (phi (e₂, y₂)).2 + y₁ ∨
       (phi (e₂, y₂)).2 + y₁ + M = (phi (e₁, y₁)).2 + y₂) →
      e₁ = e₂ ∧ y₁ = y₂)
    (horb_bnd : ∀ i < 2 * M - 1, (orb i).1 < 2 ∧ (orb i).2 < M)
    (hidx_lt : ∀ e < 2, ∀ y < M, ¬ (e = 0 ∧ y = 0) → orbIdx e y < 2 * M - 1)
    (horb_idx : ∀ e < 2, ∀ y < M, ¬ (e = 0 ∧ y = 0) → orb (orbIdx e y) = (e, y))
    (hstep : ∀ i, i + 1 < 2 * M - 1 → phi (orb i) = orb (i + 1))
    (hwrap : phi (orb (2 * M - 2)) = orb 0) :
    IsAddRotationalOrtho (natPairPerm M hM phi phiInv hphi_bnd hinv_bnd hleft hright) := by
  have : NeZero M := ⟨by omega⟩
  let Φ := natPairPerm M hM phi phiInv hphi_bnd hinv_bnd hleft hright
  have happ : ∀ {e y : ℕ}, e < 2 → y < M →
      Φ ((e : ZMod 2), (y : ZMod M)) =
        (((phi (e, y)).1 : ZMod 2), ((phi (e, y)).2 : ZMod M)) :=
    fun he hy ↦ natPairPerm_apply_natCast hM phi phiInv hphi_bnd hinv_bnd hleft hright he hy
  refine ⟨?_, ?_, ?_⟩
  · have h0 := happ (e := 0) (y := 0) (by decide) (by omega)
    rw [h00] at h0
    simpa [Prod.mk_zero_zero] using h0
  · rw [isAddOrtho_iff_injective]
    intro p₁ p₂ hp
    change Φ p₁ - p₁ = Φ p₂ - p₂ at hp
    have he₁ : p₁.1.val < 2 := p₁.1.val_lt
    have hy₁ : p₁.2.val < M := p₁.2.val_lt
    have he₂ : p₂.1.val < 2 := p₂.1.val_lt
    have hy₂ : p₂.2.val < M := p₂.2.val_lt
    have hb₁ := hphi_bnd p₁.1.val he₁ p₁.2.val hy₁
    have hb₂ := hphi_bnd p₂.1.val he₂ p₂.2.val hy₂
    have hrew₁ : Φ p₁ = (((phi (p₁.1.val, p₁.2.val)).1 : ZMod 2),
        ((phi (p₁.1.val, p₁.2.val)).2 : ZMod M)) := by
      conv_lhs => rw [show p₁ = ((p₁.1.val : ZMod 2), (p₁.2.val : ZMod M)) by
        ext
        · exact (ZMod.natCast_zmod_val p₁.1).symm
        · exact (ZMod.natCast_zmod_val p₁.2).symm]
      exact happ he₁ hy₁
    have hrew₂ : Φ p₂ = (((phi (p₂.1.val, p₂.2.val)).1 : ZMod 2),
        ((phi (p₂.1.val, p₂.2.val)).2 : ZMod M)) := by
      conv_lhs => rw [show p₂ = ((p₂.1.val : ZMod 2), (p₂.2.val : ZMod M)) by
        ext
        · exact (ZMod.natCast_zmod_val p₂.1).symm
        · exact (ZMod.natCast_zmod_val p₂.2).symm]
      exact happ he₂ hy₂
    have hfst : ((phi (p₁.1.val, p₁.2.val)).1 : ZMod 2) - (p₁.1.val : ZMod 2) =
        ((phi (p₂.1.val, p₂.2.val)).1 : ZMod 2) - (p₂.1.val : ZMod 2) := by
      have h := congrArg Prod.fst hp
      rw [Prod.fst_sub, Prod.fst_sub, hrew₁, hrew₂] at h
      simpa [ZMod.natCast_zmod_val] using h
    have hsnd : ((phi (p₁.1.val, p₁.2.val)).2 : ZMod M) - (p₁.2.val : ZMod M) =
        ((phi (p₂.1.val, p₂.2.val)).2 : ZMod M) - (p₂.2.val : ZMod M) := by
      have h := congrArg Prod.snd hp
      rw [Prod.snd_sub, Prod.snd_sub, hrew₁, hrew₂] at h
      simpa [ZMod.natCast_zmod_val] using h
    have hd1 := zmod_two_sub_eq_imp hb₁.1 he₁ hb₂.1 he₂ hfst
    have hadd : (((phi (p₁.1.val, p₁.2.val)).2 + p₂.2.val : ℕ) : ZMod M) =
        (((phi (p₂.1.val, p₂.2.val)).2 + p₁.2.val : ℕ) : ZMod M) := by
      push_cast
      exact sub_eq_sub_iff_add_eq_add.mp hsnd
    rcases hb₁ with ⟨_, hb₁2⟩
    rcases hb₂ with ⟨_, hb₂2⟩
    have hd2 := natCast_eq_imp_of_lt_two_mul (m := M) (by omega) (by omega) (by omega) hadd
    have heq := hdiff p₁.1.val he₁ p₁.2.val hy₁ p₂.1.val he₂ p₂.2.val hy₂ hd1 hd2
    ext
    · exact ZMod.val_injective 2 heq.1
    · exact ZMod.val_injective M heq.2
  · let g : ℕ → ZMod 2 × ZMod M := fun i ↦ (((orb i).1 : ZMod 2), ((orb i).2 : ZMod M))
    have hpow : ∀ i < 2 * M - 1, (Φ ^ i) (g 0) = g i := by
      intro i
      induction i with
      | zero =>
        intro _
        rfl
      | succ n ih =>
        intro hi
        have hbnd := horb_bnd n (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        dsimp only [g]
        rw [happ hbnd.1 hbnd.2, Prod.mk.eta, hstep n hi]
    have hwrap' : (Φ ^ (2 * M - 1)) (g 0) = g 0 := by
      have hsplit : 2 * M - 1 = (2 * M - 2) + 1 := by omega
      have hbnd := horb_bnd (2 * M - 2) (by omega)
      rw [hsplit, pow_succ', Equiv.Perm.mul_apply, hpow (2 * M - 2) (by omega)]
      dsimp only [g]
      rw [happ hbnd.1 hbnd.2, Prod.mk.eta, hwrap]
    have hsurj : ∀ p : ZMod 2 × ZMod M, p ≠ 0 → ∃ i < 2 * M - 1, (Φ ^ i) (g 0) = p := by
      intro p hp
      have he : p.1.val < 2 := p.1.val_lt
      have hy : p.2.val < M := p.2.val_lt
      have hne0 : ¬ (p.1.val = 0 ∧ p.2.val = 0) := by
        intro ⟨h1, h2⟩
        apply hp
        ext
        · exact (ZMod.val_eq_zero p.1).mp h1
        · exact (ZMod.val_eq_zero p.2).mp h2
      let idx := orbIdx p.1.val p.2.val
      have hlt : idx < 2 * M - 1 := hidx_lt p.1.val he p.2.val hy hne0
      refine ⟨idx, hlt, ?_⟩
      rw [hpow idx hlt]
      dsimp only [g, idx]
      rw [horb_idx p.1.val he p.2.val hy hne0]
      ext
      · exact ZMod.natCast_zmod_val p.1
      · exact ZMod.natCast_zmod_val p.2
    intro x y hx hy
    obtain ⟨ix, hix, rfl⟩ := hsurj x hx
    obtain ⟨iy, _hiy, rfl⟩ := hsurj y hy
    by_cases hle : ix ≤ iy
    · refine ⟨iy - ix, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, show iy - ix + ix = iy by omega]
    · refine ⟨iy + ((2 * M - 1) - ix), ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add,
        show iy + ((2 * M - 1) - ix) + ix = iy + (2 * M - 1) by omega,
        pow_add, Equiv.Perm.mul_apply, hwrap']

end NatPairBridge

section ThreeResidueClasses

-- Residue class b = 2 * k (2 ≤ k):
private def evenPhiEven (k : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (0, y) =>
    if y = 0 then (0, 0)
    else if y = 1 then (1, k)
    else if y ≤ k then (0, 2 * k + 2 - y)
    else if y ≤ 2 * k then (0, 2 * k + 1 - y)
    else if y ≤ 3 * k then (1, 3 * k - y)
    else (1, 7 * k - y)
  | (_ + 1, y) =>
    if y ≤ k then (0, 3 * k + 1 - y)
    else if y ≤ 2 * k then (1, 4 * k + 1 - y)
    else if y = 2 * k + 1 then (0, k + 1)
    else if y ≤ 3 * k + 1 then (1, 4 * k + 2 - y)
    else (0, 7 * k + 1 - y)

private def evenPhiInvEven (k : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (0, y) =>
    if y = 0 then (0, 0)
    else if y ≤ k then (0, 2 * k + 1 - y)
    else if y = k + 1 then (1, 2 * k + 1)
    else if y ≤ 2 * k then (0, 2 * k + 2 - y)
    else if y ≤ 3 * k + 1 then (1, 3 * k + 1 - y)
    else (1, 7 * k + 1 - y)
  | (_ + 1, y) =>
    if y < k then (0, 3 * k - y)
    else if y = k then (0, 1)
    else if y ≤ 2 * k then (1, 4 * k + 2 - y)
    else if y ≤ 3 * k then (1, 4 * k + 1 - y)
    else (0, 7 * k - y)

private def evenOrbitEven (k i : ℕ) : ℕ × ℕ :=
  if i < 2 * k then
    if i % 2 = 0 then (0, k + 1 + i / 2)
    else (0, k - i / 2)
  else if i < 6 * k - 2 then
    if (i - 2 * k) % 2 = 0 then
      if (i - 2 * k) / 2 ≤ k then (1, k - (i - 2 * k) / 2)
      else (1, 5 * k - (i - 2 * k) / 2)
    else (0, 2 * k + 1 + (i - 2 * k) / 2)
  else
    if (i - (6 * k - 2)) % 2 = 0 then (1, 3 * k + 1 - (i - (6 * k - 2)) / 2)
    else (1, k + 1 + (i - (6 * k - 2)) / 2)

private def evenOrbitIdxEven (k : ℕ) : ℕ → ℕ → ℕ
  | 0, y =>
    if y ≤ k then 2 * (k - y) + 1
    else if y ≤ 2 * k then 2 * (y - k - 1)
    else 2 * k + 2 * (y - 2 * k - 1) + 1
  | _ + 1, y =>
    if y ≤ k then 2 * k + 2 * (k - y)
    else if y ≤ 2 * k then (6 * k - 2) + 2 * (y - k - 1) + 1
    else if y ≤ 3 * k + 1 then (6 * k - 2) + 2 * (3 * k + 1 - y)
    else 2 * k + 2 * (5 * k - y)

private theorem even_phi_bnd {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ e < 2, ∀ y < 2 * (2 * k),
      (evenPhiEven k (e, y)).1 < 2 ∧ (evenPhiEven k (e, y)).2 < 2 * (2 * k) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiEven]
  all_goals split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem even_inv_bnd {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ e < 2, ∀ y < 2 * (2 * k),
      (evenPhiInvEven k (e, y)).1 < 2 ∧ (evenPhiInvEven k (e, y)).2 < 2 * (2 * k) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiInvEven]
  all_goals split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem even_left {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ e < 2, ∀ y < 2 * (2 * k),
      evenPhiInvEven k (evenPhiEven k (e, y)) = (e, y) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiEven]
  all_goals split_ifs
  all_goals dsimp only [evenPhiInvEven]
  all_goals split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

private theorem even_right {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ e < 2, ∀ y < 2 * (2 * k),
      evenPhiEven k (evenPhiInvEven k (e, y)) = (e, y) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiInvEven]
  all_goals split_ifs
  all_goals dsimp only [evenPhiEven]
  all_goals split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

private theorem even_diff_00 {k y₁ y₂ : ℕ} (hk2 : 2 ≤ k) (hy₁ : y₁ < 2 * (2 * k))
    (hy₂ : y₂ < 2 * (2 * k))
    (hd1 : ((evenPhiEven k (0, y₁)).1 + 0) % 2 = ((evenPhiEven k (0, y₂)).1 + 0) % 2)
    (hd2 : (evenPhiEven k (0, y₁)).2 + y₂ = (evenPhiEven k (0, y₂)).2 + y₁ ∨
      (evenPhiEven k (0, y₁)).2 + y₂ + 2 * (2 * k) = (evenPhiEven k (0, y₂)).2 + y₁ ∨
      (evenPhiEven k (0, y₂)).2 + y₁ + 2 * (2 * k) = (evenPhiEven k (0, y₁)).2 + y₂) :
    y₁ = y₂ := by
  dsimp only [evenPhiEven] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem even_diff_01 {k y₁ y₂ : ℕ} (hk2 : 2 ≤ k) (hy₁ : y₁ < 2 * (2 * k))
    (hy₂ : y₂ < 2 * (2 * k))
    (hd1 : ((evenPhiEven k (0, y₁)).1 + 0) % 2 = ((evenPhiEven k (1, y₂)).1 + 1) % 2)
    (hd2 : (evenPhiEven k (0, y₁)).2 + y₂ = (evenPhiEven k (1, y₂)).2 + y₁ ∨
      (evenPhiEven k (0, y₁)).2 + y₂ + 2 * (2 * k) = (evenPhiEven k (1, y₂)).2 + y₁ ∨
      (evenPhiEven k (1, y₂)).2 + y₁ + 2 * (2 * k) = (evenPhiEven k (0, y₁)).2 + y₂) :
    False := by
  dsimp only [evenPhiEven] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem even_diff_11 {k y₁ y₂ : ℕ} (hk2 : 2 ≤ k) (hy₁ : y₁ < 2 * (2 * k))
    (hy₂ : y₂ < 2 * (2 * k))
    (hd1 : ((evenPhiEven k (1, y₁)).1 + 1) % 2 = ((evenPhiEven k (1, y₂)).1 + 1) % 2)
    (hd2 : (evenPhiEven k (1, y₁)).2 + y₂ = (evenPhiEven k (1, y₂)).2 + y₁ ∨
      (evenPhiEven k (1, y₁)).2 + y₂ + 2 * (2 * k) = (evenPhiEven k (1, y₂)).2 + y₁ ∨
      (evenPhiEven k (1, y₂)).2 + y₁ + 2 * (2 * k) = (evenPhiEven k (1, y₁)).2 + y₂) :
    y₁ = y₂ := by
  dsimp only [evenPhiEven] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem even_diff {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ e₁ < 2, ∀ y₁ < 2 * (2 * k), ∀ e₂ < 2, ∀ y₂ < 2 * (2 * k),
      ((evenPhiEven k (e₁, y₁)).1 + e₁) % 2 = ((evenPhiEven k (e₂, y₂)).1 + e₂) % 2 →
      ((evenPhiEven k (e₁, y₁)).2 + y₂ = (evenPhiEven k (e₂, y₂)).2 + y₁ ∨
       (evenPhiEven k (e₁, y₁)).2 + y₂ + 2 * (2 * k) = (evenPhiEven k (e₂, y₂)).2 + y₁ ∨
       (evenPhiEven k (e₂, y₂)).2 + y₁ + 2 * (2 * k) = (evenPhiEven k (e₁, y₁)).2 + y₂) →
      e₁ = e₂ ∧ y₁ = y₂ := by
  intro e₁ he₁ y₁ hy₁ e₂ he₂ y₂ hy₂ hd1 hd2
  have h1 : e₁ = 0 ∨ e₁ = 1 := by omega
  have h2 : e₂ = 0 ∨ e₂ = 1 := by omega
  rcases h1 with rfl | rfl
  · rcases h2 with rfl | rfl
    · exact ⟨rfl, even_diff_00 hk2 hy₁ hy₂ hd1 hd2⟩
    · exact False.elim (even_diff_01 hk2 hy₁ hy₂ hd1 hd2)
  · rcases h2 with rfl | rfl
    · have hd2_symm :
          (evenPhiEven k (0, y₂)).2 + y₁ = (evenPhiEven k (1, y₁)).2 + y₂ ∨
          (evenPhiEven k (0, y₂)).2 + y₁ + 2 * (2 * k) = (evenPhiEven k (1, y₁)).2 + y₂ ∨
          (evenPhiEven k (1, y₁)).2 + y₂ + 2 * (2 * k) = (evenPhiEven k (0, y₂)).2 + y₁ := by
        rcases hd2 with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      exact False.elim (even_diff_01 hk2 hy₂ hy₁ hd1.symm hd2_symm)
    · exact ⟨rfl, even_diff_11 hk2 hy₁ hy₂ hd1 hd2⟩

private theorem even_orb_bnd {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ i < 2 * (2 * (2 * k)) - 1,
      (evenOrbitEven k i).1 < 2 ∧ (evenOrbitEven k i).2 < 2 * (2 * k) := by
  intro i hi
  unfold evenOrbitEven
  split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem even_idx_lt {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ e < 2, ∀ y < 2 * (2 * k), ¬ (e = 0 ∧ y = 0) →
      evenOrbitIdxEven k e y < 2 * (2 * (2 * k)) - 1 := by
  intro e he y hy hne0
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenOrbitIdxEven]
  all_goals split_ifs
  all_goals omega

private theorem even_orb_idx {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ e < 2, ∀ y < 2 * (2 * k), ¬ (e = 0 ∧ y = 0) →
      evenOrbitEven k (evenOrbitIdxEven k e y) = (e, y) := by
  intro e he y hy hne0
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenOrbitIdxEven]
  all_goals split_ifs
  all_goals unfold evenOrbitEven
  all_goals split_ifs
  all_goals exact Prod.ext (by omega) (by omega)

private theorem even_step_s1 {k i : ℕ} (hk2 : 2 ≤ k) (hi1 : i < 2 * k) :
    evenPhiEven k (evenOrbitEven k i) = evenOrbitEven k (i + 1) := by
  by_cases hp : i % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = 2 * d := ⟨i / 2, by omega⟩
    have hp0 : 2 * d % 2 = 0 := by omega
    have hl : evenOrbitEven k (2 * d) = (0, k + 1 + d) := by
      simp only [evenOrbitEven, hi1, hp0, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    rw [hl]
    dsimp only [evenPhiEven]
    unfold evenOrbitEven
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = 2 * d + 1 := ⟨i / 2, by omega⟩
    have hl : evenOrbitEven k (2 * d + 1) = (0, k - d) := by
      simp only [evenOrbitEven, hi1, hp, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    rw [hl]
    dsimp only [evenPhiEven]
    unfold evenOrbitEven
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem even_step_s2 {k i : ℕ} (hk2 : 2 ≤ k) (hi1 : ¬ i < 2 * k)
    (hi2 : i < 6 * k - 2) :
    evenPhiEven k (evenOrbitEven k i) = evenOrbitEven k (i + 1) := by
  by_cases hp : (i - 2 * k) % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = 2 * k + 2 * d := ⟨(i - 2 * k) / 2, by omega⟩
    have hd : (2 * k + 2 * d - 2 * k) / 2 = d := by omega
    by_cases hu : d ≤ k
    · have hl : evenOrbitEven k (2 * k + 2 * d) = (1, k - d) := by
        simp only [evenOrbitEven, hi1, hi2, hp, hd, hu, ↓reduceIte]
      rw [hl]
      dsimp only [evenPhiEven]
      unfold evenOrbitEven
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    · have hl : evenOrbitEven k (2 * k + 2 * d) = (1, 5 * k - d) := by
        simp only [evenOrbitEven, hi1, hi2, hp, hd, hu, ↓reduceIte]
      rw [hl]
      dsimp only [evenPhiEven]
      unfold evenOrbitEven
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = 2 * k + 2 * d + 1 := ⟨(i - 2 * k) / 2, by omega⟩
    have hd : (2 * k + 2 * d + 1 - 2 * k) / 2 = d := by omega
    have hl : evenOrbitEven k (2 * k + 2 * d + 1) = (0, 2 * k + 1 + d) := by
      simp only [evenOrbitEven, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiEven]
    unfold evenOrbitEven
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem even_step_s3 {k i : ℕ} (hk2 : 2 ≤ k) (hi1 : ¬ i < 2 * k)
    (hi2 : ¬ i < 6 * k - 2) (hi : i + 1 < 2 * (2 * (2 * k)) - 1) :
    evenPhiEven k (evenOrbitEven k i) = evenOrbitEven k (i + 1) := by
  by_cases hp : (i - (6 * k - 2)) % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = (6 * k - 2) + 2 * d := ⟨(i - (6 * k - 2)) / 2, by omega⟩
    have hd : ((6 * k - 2) + 2 * d - (6 * k - 2)) / 2 = d := by omega
    have hl : evenOrbitEven k ((6 * k - 2) + 2 * d) = (1, 3 * k + 1 - d) := by
      simp only [evenOrbitEven, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiEven]
    unfold evenOrbitEven
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = (6 * k - 2) + 2 * d + 1 := ⟨(i - (6 * k - 2)) / 2, by omega⟩
    have hd : ((6 * k - 2) + 2 * d + 1 - (6 * k - 2)) / 2 = d := by omega
    have hl : evenOrbitEven k ((6 * k - 2) + 2 * d + 1) = (1, k + 1 + d) := by
      simp only [evenOrbitEven, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiEven]
    unfold evenOrbitEven
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem even_step {k : ℕ} (hk2 : 2 ≤ k) :
    ∀ i, i + 1 < 2 * (2 * (2 * k)) - 1 →
      evenPhiEven k (evenOrbitEven k i) = evenOrbitEven k (i + 1) := by
  intro i hi
  by_cases hi1 : i < 2 * k
  · exact even_step_s1 hk2 hi1
  · by_cases hi2 : i < 6 * k - 2
    · exact even_step_s2 hk2 hi1 hi2
    · exact even_step_s3 hk2 hi1 hi2 hi

private theorem even_wrap {k : ℕ} (hk2 : 2 ≤ k) :
    evenPhiEven k (evenOrbitEven k (2 * (2 * (2 * k)) - 2)) = evenOrbitEven k 0 := by
  have hl : evenOrbitEven k (2 * (2 * (2 * k)) - 2) = (1, 2 * k + 1) := by
    unfold evenOrbitEven
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  have hr : evenOrbitEven k 0 = (0, k + 1) := by
    unfold evenOrbitEven
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  rw [hl, hr]
  dsimp only [evenPhiEven]
  split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

-- Residue class b = 4 * t + 1 (1 ≤ t):
private def evenPhiMod1 (t : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (0, y) =>
    if y = 0 then (0, 0)
    else if y ≤ 2 * t then (0, 4 * t + 2 - y)
    else if y ≤ 4 * t then (0, 4 * t + 1 - y)
    else if y ≤ 6 * t then (1, 6 * t - y)
    else if y < 8 * t + 1 then (1, 14 * t + 2 - y)
    else (1, 2 * t)
  | (_ + 1, y) =>
    if y ≤ 2 * t - 1 then (0, 6 * t + 1 - y)
    else if y ≤ 4 * t then (1, 8 * t + 1 - y)
    else if y = 4 * t + 1 then (0, 2 * t + 1)
    else if y ≤ 6 * t + 1 then (1, 8 * t + 2 - y)
    else (0, 14 * t + 3 - y)

private def evenPhiInvMod1 (t : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (0, y) =>
    if y = 0 then (0, 0)
    else if y ≤ 2 * t then (0, 4 * t + 1 - y)
    else if y = 2 * t + 1 then (1, 4 * t + 1)
    else if y ≤ 4 * t + 1 then (0, 4 * t + 2 - y)
    else if y ≤ 6 * t + 1 then (1, 6 * t + 1 - y)
    else (1, 14 * t + 3 - y)
  | (_ + 1, y) =>
    if y < 2 * t then (0, 6 * t - y)
    else if y = 2 * t then (0, 8 * t + 1)
    else if y ≤ 4 * t then (1, 8 * t + 2 - y)
    else if y ≤ 6 * t + 1 then (1, 8 * t + 1 - y)
    else (0, 14 * t + 2 - y)

private def evenOrbitMod1 (t i : ℕ) : ℕ × ℕ :=
  if i < 4 * t + 1 then
    if i % 2 = 0 then (0, 2 * t + 1 + i / 2)
    else (0, 2 * t - i / 2)
  else if i < 12 * t + 1 then
    if (i - (4 * t + 1)) % 2 = 0 then
      if (i - (4 * t + 1)) / 2 ≤ 2 * t - 1 then (1, 2 * t - 1 - (i - (4 * t + 1)) / 2)
      else (1, 10 * t + 1 - (i - (4 * t + 1)) / 2)
    else (0, 4 * t + 2 + (i - (4 * t + 1)) / 2)
  else
    if (i - (12 * t + 1)) % 2 = 0 then (1, 2 * t + (i - (12 * t + 1)) / 2)
    else (1, 6 * t + 1 - (i - (12 * t + 1)) / 2)

private def evenOrbitIdxMod1 (t : ℕ) : ℕ → ℕ → ℕ
  | 0, y =>
    if y ≤ 2 * t then 2 * (2 * t - y) + 1
    else if y ≤ 4 * t + 1 then 2 * (y - 2 * t - 1)
    else (4 * t + 1) + 2 * (y - (4 * t + 2)) + 1
  | _ + 1, y =>
    if y ≤ 2 * t - 1 then (4 * t + 1) + 2 * (2 * t - 1 - y)
    else if y ≤ 4 * t then (12 * t + 1) + 2 * (y - 2 * t)
    else if y ≤ 6 * t + 1 then (12 * t + 1) + 2 * (6 * t + 1 - y) + 1
    else (4 * t + 1) + 2 * (10 * t + 1 - y)

private theorem mod1_phi_bnd {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 1),
      (evenPhiMod1 t (e, y)).1 < 2 ∧ (evenPhiMod1 t (e, y)).2 < 2 * (4 * t + 1) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiMod1]
  all_goals split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem mod1_inv_bnd {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 1),
      (evenPhiInvMod1 t (e, y)).1 < 2 ∧ (evenPhiInvMod1 t (e, y)).2 < 2 * (4 * t + 1) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiInvMod1]
  all_goals split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem mod1_left {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 1),
      evenPhiInvMod1 t (evenPhiMod1 t (e, y)) = (e, y) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiMod1]
  all_goals split_ifs
  all_goals dsimp only [evenPhiInvMod1]
  all_goals split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

private theorem mod1_right {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 1),
      evenPhiMod1 t (evenPhiInvMod1 t (e, y)) = (e, y) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiInvMod1]
  all_goals split_ifs
  all_goals dsimp only [evenPhiMod1]
  all_goals split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

private theorem mod1_diff_00 {t y₁ y₂ : ℕ} (_ht1 : 1 ≤ t) (hy₁ : y₁ < 2 * (4 * t + 1))
    (hy₂ : y₂ < 2 * (4 * t + 1))
    (hd1 : ((evenPhiMod1 t (0, y₁)).1 + 0) % 2 = ((evenPhiMod1 t (0, y₂)).1 + 0) % 2)
    (hd2 : (evenPhiMod1 t (0, y₁)).2 + y₂ = (evenPhiMod1 t (0, y₂)).2 + y₁ ∨
      (evenPhiMod1 t (0, y₁)).2 + y₂ + 2 * (4 * t + 1) = (evenPhiMod1 t (0, y₂)).2 + y₁ ∨
      (evenPhiMod1 t (0, y₂)).2 + y₁ + 2 * (4 * t + 1) = (evenPhiMod1 t (0, y₁)).2 + y₂) :
    y₁ = y₂ := by
  dsimp only [evenPhiMod1] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem mod1_diff_01 {t y₁ y₂ : ℕ} (ht1 : 1 ≤ t) (hy₁ : y₁ < 2 * (4 * t + 1))
    (hy₂ : y₂ < 2 * (4 * t + 1))
    (hd1 : ((evenPhiMod1 t (0, y₁)).1 + 0) % 2 = ((evenPhiMod1 t (1, y₂)).1 + 1) % 2)
    (hd2 : (evenPhiMod1 t (0, y₁)).2 + y₂ = (evenPhiMod1 t (1, y₂)).2 + y₁ ∨
      (evenPhiMod1 t (0, y₁)).2 + y₂ + 2 * (4 * t + 1) = (evenPhiMod1 t (1, y₂)).2 + y₁ ∨
      (evenPhiMod1 t (1, y₂)).2 + y₁ + 2 * (4 * t + 1) = (evenPhiMod1 t (0, y₁)).2 + y₂) :
    False := by
  dsimp only [evenPhiMod1] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem mod1_diff_11 {t y₁ y₂ : ℕ} (ht1 : 1 ≤ t) (hy₁ : y₁ < 2 * (4 * t + 1))
    (hy₂ : y₂ < 2 * (4 * t + 1))
    (hd1 : ((evenPhiMod1 t (1, y₁)).1 + 1) % 2 = ((evenPhiMod1 t (1, y₂)).1 + 1) % 2)
    (hd2 : (evenPhiMod1 t (1, y₁)).2 + y₂ = (evenPhiMod1 t (1, y₂)).2 + y₁ ∨
      (evenPhiMod1 t (1, y₁)).2 + y₂ + 2 * (4 * t + 1) = (evenPhiMod1 t (1, y₂)).2 + y₁ ∨
      (evenPhiMod1 t (1, y₂)).2 + y₁ + 2 * (4 * t + 1) = (evenPhiMod1 t (1, y₁)).2 + y₂) :
    y₁ = y₂ := by
  dsimp only [evenPhiMod1] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem mod1_diff {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ e₁ < 2, ∀ y₁ < 2 * (4 * t + 1), ∀ e₂ < 2, ∀ y₂ < 2 * (4 * t + 1),
      ((evenPhiMod1 t (e₁, y₁)).1 + e₁) % 2 = ((evenPhiMod1 t (e₂, y₂)).1 + e₂) % 2 →
      ((evenPhiMod1 t (e₁, y₁)).2 + y₂ = (evenPhiMod1 t (e₂, y₂)).2 + y₁ ∨
       (evenPhiMod1 t (e₁, y₁)).2 + y₂ + 2 * (4 * t + 1) = (evenPhiMod1 t (e₂, y₂)).2 + y₁ ∨
       (evenPhiMod1 t (e₂, y₂)).2 + y₁ + 2 * (4 * t + 1) = (evenPhiMod1 t (e₁, y₁)).2 + y₂) →
      e₁ = e₂ ∧ y₁ = y₂ := by
  intro e₁ he₁ y₁ hy₁ e₂ he₂ y₂ hy₂ hd1 hd2
  have h1 : e₁ = 0 ∨ e₁ = 1 := by omega
  have h2 : e₂ = 0 ∨ e₂ = 1 := by omega
  rcases h1 with rfl | rfl
  · rcases h2 with rfl | rfl
    · exact ⟨rfl, mod1_diff_00 ht1 hy₁ hy₂ hd1 hd2⟩
    · exact False.elim (mod1_diff_01 ht1 hy₁ hy₂ hd1 hd2)
  · rcases h2 with rfl | rfl
    · have hd2_symm :
          (evenPhiMod1 t (0, y₂)).2 + y₁ = (evenPhiMod1 t (1, y₁)).2 + y₂ ∨
          (evenPhiMod1 t (0, y₂)).2 + y₁ + 2 * (4 * t + 1) = (evenPhiMod1 t (1, y₁)).2 + y₂ ∨
          (evenPhiMod1 t (1, y₁)).2 + y₂ + 2 * (4 * t + 1) = (evenPhiMod1 t (0, y₂)).2 + y₁ := by
        rcases hd2 with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      exact False.elim (mod1_diff_01 ht1 hy₂ hy₁ hd1.symm hd2_symm)
    · exact ⟨rfl, mod1_diff_11 ht1 hy₁ hy₂ hd1 hd2⟩

private theorem mod1_orb_bnd {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ i < 2 * (2 * (4 * t + 1)) - 1,
      (evenOrbitMod1 t i).1 < 2 ∧ (evenOrbitMod1 t i).2 < 2 * (4 * t + 1) := by
  intro i hi
  unfold evenOrbitMod1
  split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem mod1_idx_lt {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 1), ¬ (e = 0 ∧ y = 0) →
      evenOrbitIdxMod1 t e y < 2 * (2 * (4 * t + 1)) - 1 := by
  intro e he y hy hne0
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenOrbitIdxMod1]
  all_goals split_ifs
  all_goals omega

private theorem mod1_orb_idx {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 1), ¬ (e = 0 ∧ y = 0) →
      evenOrbitMod1 t (evenOrbitIdxMod1 t e y) = (e, y) := by
  intro e he y hy hne0
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenOrbitIdxMod1]
  all_goals split_ifs
  all_goals unfold evenOrbitMod1
  all_goals split_ifs
  all_goals exact Prod.ext (by omega) (by omega)

private theorem mod1_step_s1 {t i : ℕ} (ht1 : 1 ≤ t) (hi1 : i < 4 * t + 1) :
    evenPhiMod1 t (evenOrbitMod1 t i) = evenOrbitMod1 t (i + 1) := by
  by_cases hp : i % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = 2 * d := ⟨i / 2, by omega⟩
    have hp0 : 2 * d % 2 = 0 := by omega
    have hl : evenOrbitMod1 t (2 * d) = (0, 2 * t + 1 + d) := by
      simp only [evenOrbitMod1, hi1, hp0, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    rw [hl]
    dsimp only [evenPhiMod1]
    unfold evenOrbitMod1
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = 2 * d + 1 := ⟨i / 2, by omega⟩
    have hl : evenOrbitMod1 t (2 * d + 1) = (0, 2 * t - d) := by
      simp only [evenOrbitMod1, hi1, hp, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    rw [hl]
    dsimp only [evenPhiMod1]
    unfold evenOrbitMod1
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem mod1_step_s2 {t i : ℕ} (ht1 : 1 ≤ t) (hi1 : ¬ i < 4 * t + 1)
    (hi2 : i < 12 * t + 1) :
    evenPhiMod1 t (evenOrbitMod1 t i) = evenOrbitMod1 t (i + 1) := by
  by_cases hp : (i - (4 * t + 1)) % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = (4 * t + 1) + 2 * d := ⟨(i - (4 * t + 1)) / 2, by omega⟩
    have hd : ((4 * t + 1) + 2 * d - (4 * t + 1)) / 2 = d := by omega
    by_cases hu : d ≤ 2 * t - 1
    · have hl : evenOrbitMod1 t ((4 * t + 1) + 2 * d) = (1, 2 * t - 1 - d) := by
        simp only [evenOrbitMod1, hi1, hi2, hp, hd, hu, ↓reduceIte]
      rw [hl]
      dsimp only [evenPhiMod1]
      unfold evenOrbitMod1
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    · have hl : evenOrbitMod1 t ((4 * t + 1) + 2 * d) = (1, 10 * t + 1 - d) := by
        simp only [evenOrbitMod1, hi1, hi2, hp, hd, hu, ↓reduceIte]
      rw [hl]
      dsimp only [evenPhiMod1]
      unfold evenOrbitMod1
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = (4 * t + 1) + 2 * d + 1 := ⟨(i - (4 * t + 1)) / 2, by omega⟩
    have hd : ((4 * t + 1) + 2 * d + 1 - (4 * t + 1)) / 2 = d := by omega
    have hl : evenOrbitMod1 t ((4 * t + 1) + 2 * d + 1) = (0, 4 * t + 2 + d) := by
      simp only [evenOrbitMod1, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiMod1]
    unfold evenOrbitMod1
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem mod1_step_s3 {t i : ℕ} (ht1 : 1 ≤ t) (hi1 : ¬ i < 4 * t + 1)
    (hi2 : ¬ i < 12 * t + 1) (hi : i + 1 < 2 * (2 * (4 * t + 1)) - 1) :
    evenPhiMod1 t (evenOrbitMod1 t i) = evenOrbitMod1 t (i + 1) := by
  by_cases hp : (i - (12 * t + 1)) % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = (12 * t + 1) + 2 * d := ⟨(i - (12 * t + 1)) / 2, by omega⟩
    have hd : ((12 * t + 1) + 2 * d - (12 * t + 1)) / 2 = d := by omega
    have hl : evenOrbitMod1 t ((12 * t + 1) + 2 * d) = (1, 2 * t + d) := by
      simp only [evenOrbitMod1, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiMod1]
    unfold evenOrbitMod1
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = (12 * t + 1) + 2 * d + 1 := ⟨(i - (12 * t + 1)) / 2, by omega⟩
    have hd : ((12 * t + 1) + 2 * d + 1 - (12 * t + 1)) / 2 = d := by omega
    have hl : evenOrbitMod1 t ((12 * t + 1) + 2 * d + 1) = (1, 6 * t + 1 - d) := by
      simp only [evenOrbitMod1, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiMod1]
    unfold evenOrbitMod1
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem mod1_step {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ i, i + 1 < 2 * (2 * (4 * t + 1)) - 1 →
      evenPhiMod1 t (evenOrbitMod1 t i) = evenOrbitMod1 t (i + 1) := by
  intro i hi
  by_cases hi1 : i < 4 * t + 1
  · exact mod1_step_s1 ht1 hi1
  · by_cases hi2 : i < 12 * t + 1
    · exact mod1_step_s2 ht1 hi1 hi2
    · exact mod1_step_s3 ht1 hi1 hi2 hi

private theorem mod1_wrap {t : ℕ} (ht1 : 1 ≤ t) :
    evenPhiMod1 t (evenOrbitMod1 t (2 * (2 * (4 * t + 1)) - 2)) = evenOrbitMod1 t 0 := by
  have hl : evenOrbitMod1 t (2 * (2 * (4 * t + 1)) - 2) = (1, 4 * t + 1) := by
    unfold evenOrbitMod1
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  have hr : evenOrbitMod1 t 0 = (0, 2 * t + 1) := by
    unfold evenOrbitMod1
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  rw [hl, hr]
  dsimp only [evenPhiMod1]
  split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

-- Residue class b = 4 * t + 3 (0 ≤ t):
private def evenPhiMod3 (t : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (0, y) =>
    if y = 0 then (0, 0)
    else if y ≤ 2 * t + 1 then (0, 4 * t + 4 - y)
    else if y ≤ 4 * t + 2 then (0, 4 * t + 3 - y)
    else if y = 4 * t + 3 then (1, 6 * t + 5)
    else if y ≤ 6 * t + 5 then (1, 6 * t + 5 - y)
    else (1, 14 * t + 11 - y)
  | (_ + 1, y) =>
    if y ≤ 2 * t then (0, 6 * t + 4 - y)
    else if y ≤ 4 * t + 2 then (1, 8 * t + 5 - y)
    else if y = 4 * t + 3 then (0, 2 * t + 2)
    else if y ≤ 6 * t + 4 then (1, 8 * t + 6 - y)
    else (0, 14 * t + 10 - y)

private def evenPhiInvMod3 (t : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (0, y) =>
    if y = 0 then (0, 0)
    else if y ≤ 2 * t + 1 then (0, 4 * t + 3 - y)
    else if y = 2 * t + 2 then (1, 4 * t + 3)
    else if y ≤ 4 * t + 3 then (0, 4 * t + 4 - y)
    else if y ≤ 6 * t + 4 then (1, 6 * t + 4 - y)
    else (1, 14 * t + 10 - y)
  | (_ + 1, y) =>
    if y ≤ 2 * t + 1 then (0, 6 * t + 5 - y)
    else if y ≤ 4 * t + 2 then (1, 8 * t + 6 - y)
    else if y ≤ 6 * t + 4 then (1, 8 * t + 5 - y)
    else if y = 6 * t + 5 then (0, 4 * t + 3)
    else (0, 14 * t + 11 - y)

private def evenOrbitMod3 (t i : ℕ) : ℕ × ℕ :=
  if i < 4 * t + 3 then
    if i % 2 = 0 then (0, 2 * t + 2 + i / 2)
    else (0, 2 * t + 1 - i / 2)
  else if i < 12 * t + 7 then
    if (i - (4 * t + 3)) % 2 = 0 then
      if 2 * t + 1 ≤ (i - (4 * t + 3)) / 2 then (1, (i - (4 * t + 3)) / 2 - (2 * t + 1))
      else (1, 6 * t + 5 + (i - (4 * t + 3)) / 2)
    else (0, 8 * t + 5 - (i - (4 * t + 3)) / 2)
  else
    if (i - (12 * t + 7)) % 2 = 0 then (1, 2 * t + 1 + (i - (12 * t + 7)) / 2)
    else (1, 6 * t + 4 - (i - (12 * t + 7)) / 2)

private def evenOrbitIdxMod3 (t : ℕ) : ℕ → ℕ → ℕ
  | 0, y =>
    if y ≤ 2 * t + 1 then 2 * (2 * t + 1 - y) + 1
    else if y ≤ 4 * t + 3 then 2 * (y - (2 * t + 2))
    else (4 * t + 3) + 2 * (8 * t + 5 - y) + 1
  | _ + 1, y =>
    if y ≤ 2 * t then (4 * t + 3) + 2 * (y + 2 * t + 1)
    else if y ≤ 4 * t + 2 then (12 * t + 7) + 2 * (y - (2 * t + 1))
    else if y ≤ 6 * t + 4 then (12 * t + 7) + 2 * (6 * t + 4 - y) + 1
    else (4 * t + 3) + 2 * (y - (6 * t + 5))

private theorem mod3_phi_bnd (t : ℕ) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 3),
      (evenPhiMod3 t (e, y)).1 < 2 ∧ (evenPhiMod3 t (e, y)).2 < 2 * (4 * t + 3) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiMod3]
  all_goals split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem mod3_inv_bnd (t : ℕ) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 3),
      (evenPhiInvMod3 t (e, y)).1 < 2 ∧ (evenPhiInvMod3 t (e, y)).2 < 2 * (4 * t + 3) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiInvMod3]
  all_goals split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem mod3_left (t : ℕ) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 3),
      evenPhiInvMod3 t (evenPhiMod3 t (e, y)) = (e, y) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiMod3]
  all_goals split_ifs
  all_goals dsimp only [evenPhiInvMod3]
  all_goals split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

private theorem mod3_right (t : ℕ) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 3),
      evenPhiMod3 t (evenPhiInvMod3 t (e, y)) = (e, y) := by
  intro e he y hy
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenPhiInvMod3]
  all_goals split_ifs
  all_goals dsimp only [evenPhiMod3]
  all_goals split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

private theorem mod3_diff_00 {t y₁ y₂ : ℕ} (hy₁ : y₁ < 2 * (4 * t + 3))
    (hy₂ : y₂ < 2 * (4 * t + 3))
    (hd1 : ((evenPhiMod3 t (0, y₁)).1 + 0) % 2 = ((evenPhiMod3 t (0, y₂)).1 + 0) % 2)
    (hd2 : (evenPhiMod3 t (0, y₁)).2 + y₂ = (evenPhiMod3 t (0, y₂)).2 + y₁ ∨
      (evenPhiMod3 t (0, y₁)).2 + y₂ + 2 * (4 * t + 3) = (evenPhiMod3 t (0, y₂)).2 + y₁ ∨
      (evenPhiMod3 t (0, y₂)).2 + y₁ + 2 * (4 * t + 3) = (evenPhiMod3 t (0, y₁)).2 + y₂) :
    y₁ = y₂ := by
  dsimp only [evenPhiMod3] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem mod3_diff_01 {t y₁ y₂ : ℕ} (hy₁ : y₁ < 2 * (4 * t + 3))
    (hy₂ : y₂ < 2 * (4 * t + 3))
    (hd1 : ((evenPhiMod3 t (0, y₁)).1 + 0) % 2 = ((evenPhiMod3 t (1, y₂)).1 + 1) % 2)
    (hd2 : (evenPhiMod3 t (0, y₁)).2 + y₂ = (evenPhiMod3 t (1, y₂)).2 + y₁ ∨
      (evenPhiMod3 t (0, y₁)).2 + y₂ + 2 * (4 * t + 3) = (evenPhiMod3 t (1, y₂)).2 + y₁ ∨
      (evenPhiMod3 t (1, y₂)).2 + y₁ + 2 * (4 * t + 3) = (evenPhiMod3 t (0, y₁)).2 + y₂) :
    False := by
  dsimp only [evenPhiMod3] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem mod3_diff_11 {t y₁ y₂ : ℕ} (hy₁ : y₁ < 2 * (4 * t + 3))
    (hy₂ : y₂ < 2 * (4 * t + 3))
    (hd1 : ((evenPhiMod3 t (1, y₁)).1 + 1) % 2 = ((evenPhiMod3 t (1, y₂)).1 + 1) % 2)
    (hd2 : (evenPhiMod3 t (1, y₁)).2 + y₂ = (evenPhiMod3 t (1, y₂)).2 + y₁ ∨
      (evenPhiMod3 t (1, y₁)).2 + y₂ + 2 * (4 * t + 3) = (evenPhiMod3 t (1, y₂)).2 + y₁ ∨
      (evenPhiMod3 t (1, y₂)).2 + y₁ + 2 * (4 * t + 3) = (evenPhiMod3 t (1, y₁)).2 + y₂) :
    y₁ = y₂ := by
  dsimp only [evenPhiMod3] at hd1 hd2
  split_ifs at hd1 hd2
  all_goals dsimp only at hd1 hd2
  all_goals omega

private theorem mod3_diff (t : ℕ) :
    ∀ e₁ < 2, ∀ y₁ < 2 * (4 * t + 3), ∀ e₂ < 2, ∀ y₂ < 2 * (4 * t + 3),
      ((evenPhiMod3 t (e₁, y₁)).1 + e₁) % 2 = ((evenPhiMod3 t (e₂, y₂)).1 + e₂) % 2 →
      ((evenPhiMod3 t (e₁, y₁)).2 + y₂ = (evenPhiMod3 t (e₂, y₂)).2 + y₁ ∨
       (evenPhiMod3 t (e₁, y₁)).2 + y₂ + 2 * (4 * t + 3) = (evenPhiMod3 t (e₂, y₂)).2 + y₁ ∨
       (evenPhiMod3 t (e₂, y₂)).2 + y₁ + 2 * (4 * t + 3) = (evenPhiMod3 t (e₁, y₁)).2 + y₂) →
      e₁ = e₂ ∧ y₁ = y₂ := by
  intro e₁ he₁ y₁ hy₁ e₂ he₂ y₂ hy₂ hd1 hd2
  have h1 : e₁ = 0 ∨ e₁ = 1 := by omega
  have h2 : e₂ = 0 ∨ e₂ = 1 := by omega
  rcases h1 with rfl | rfl
  · rcases h2 with rfl | rfl
    · exact ⟨rfl, mod3_diff_00 hy₁ hy₂ hd1 hd2⟩
    · exact False.elim (mod3_diff_01 hy₁ hy₂ hd1 hd2)
  · rcases h2 with rfl | rfl
    · have hd2_symm :
          (evenPhiMod3 t (0, y₂)).2 + y₁ = (evenPhiMod3 t (1, y₁)).2 + y₂ ∨
          (evenPhiMod3 t (0, y₂)).2 + y₁ + 2 * (4 * t + 3) = (evenPhiMod3 t (1, y₁)).2 + y₂ ∨
          (evenPhiMod3 t (1, y₁)).2 + y₂ + 2 * (4 * t + 3) = (evenPhiMod3 t (0, y₂)).2 + y₁ := by
        rcases hd2 with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      exact False.elim (mod3_diff_01 hy₂ hy₁ hd1.symm hd2_symm)
    · exact ⟨rfl, mod3_diff_11 hy₁ hy₂ hd1 hd2⟩

private theorem mod3_orb_bnd (t : ℕ) :
    ∀ i < 2 * (2 * (4 * t + 3)) - 1,
      (evenOrbitMod3 t i).1 < 2 ∧ (evenOrbitMod3 t i).2 < 2 * (4 * t + 3) := by
  intro i hi
  unfold evenOrbitMod3
  split_ifs
  all_goals exact ⟨by omega, by omega⟩

private theorem mod3_idx_lt (t : ℕ) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 3), ¬ (e = 0 ∧ y = 0) →
      evenOrbitIdxMod3 t e y < 2 * (2 * (4 * t + 3)) - 1 := by
  intro e he y hy hne0
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenOrbitIdxMod3]
  all_goals split_ifs
  all_goals omega

private theorem mod3_orb_idx (t : ℕ) :
    ∀ e < 2, ∀ y < 2 * (4 * t + 3), ¬ (e = 0 ∧ y = 0) →
      evenOrbitMod3 t (evenOrbitIdxMod3 t e y) = (e, y) := by
  intro e he y hy hne0
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  all_goals dsimp only [evenOrbitIdxMod3]
  all_goals split_ifs
  all_goals unfold evenOrbitMod3
  all_goals split_ifs
  all_goals exact Prod.ext (by omega) (by omega)

private theorem mod3_step_s1 {t i : ℕ} (hi1 : i < 4 * t + 3) :
    evenPhiMod3 t (evenOrbitMod3 t i) = evenOrbitMod3 t (i + 1) := by
  by_cases hp : i % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = 2 * d := ⟨i / 2, by omega⟩
    have hp0 : 2 * d % 2 = 0 := by omega
    have hl : evenOrbitMod3 t (2 * d) = (0, 2 * t + 2 + d) := by
      simp only [evenOrbitMod3, hi1, hp0, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    rw [hl]
    dsimp only [evenPhiMod3]
    unfold evenOrbitMod3
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = 2 * d + 1 := ⟨i / 2, by omega⟩
    have hl : evenOrbitMod3 t (2 * d + 1) = (0, 2 * t + 1 - d) := by
      simp only [evenOrbitMod3, hi1, hp, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    rw [hl]
    dsimp only [evenPhiMod3]
    unfold evenOrbitMod3
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem mod3_step_s2 {t i : ℕ} (hi1 : ¬ i < 4 * t + 3)
    (hi2 : i < 12 * t + 7) :
    evenPhiMod3 t (evenOrbitMod3 t i) = evenOrbitMod3 t (i + 1) := by
  by_cases hp : (i - (4 * t + 3)) % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = (4 * t + 3) + 2 * d := ⟨(i - (4 * t + 3)) / 2, by omega⟩
    have hd : ((4 * t + 3) + 2 * d - (4 * t + 3)) / 2 = d := by omega
    by_cases hu : 2 * t + 1 ≤ d
    · have hl : evenOrbitMod3 t ((4 * t + 3) + 2 * d) = (1, d - (2 * t + 1)) := by
        simp only [evenOrbitMod3, hi1, hi2, hp, hd, hu, ↓reduceIte]
      rw [hl]
      dsimp only [evenPhiMod3]
      unfold evenOrbitMod3
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    · have hl : evenOrbitMod3 t ((4 * t + 3) + 2 * d) = (1, 6 * t + 5 + d) := by
        simp only [evenOrbitMod3, hi1, hi2, hp, hd, hu, ↓reduceIte]
      rw [hl]
      dsimp only [evenPhiMod3]
      unfold evenOrbitMod3
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = (4 * t + 3) + 2 * d + 1 := ⟨(i - (4 * t + 3)) / 2, by omega⟩
    have hd : ((4 * t + 3) + 2 * d + 1 - (4 * t + 3)) / 2 = d := by omega
    have hl : evenOrbitMod3 t ((4 * t + 3) + 2 * d + 1) = (0, 8 * t + 5 - d) := by
      simp only [evenOrbitMod3, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiMod3]
    unfold evenOrbitMod3
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem mod3_step_s3 {t i : ℕ} (hi1 : ¬ i < 4 * t + 3)
    (hi2 : ¬ i < 12 * t + 7) (hi : i + 1 < 2 * (2 * (4 * t + 3)) - 1) :
    evenPhiMod3 t (evenOrbitMod3 t i) = evenOrbitMod3 t (i + 1) := by
  by_cases hp : (i - (12 * t + 7)) % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, i = (12 * t + 7) + 2 * d := ⟨(i - (12 * t + 7)) / 2, by omega⟩
    have hd : ((12 * t + 7) + 2 * d - (12 * t + 7)) / 2 = d := by omega
    have hl : evenOrbitMod3 t ((12 * t + 7) + 2 * d) = (1, 2 * t + 1 + d) := by
      simp only [evenOrbitMod3, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiMod3]
    unfold evenOrbitMod3
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, i = (12 * t + 7) + 2 * d + 1 := ⟨(i - (12 * t + 7)) / 2, by omega⟩
    have hd : ((12 * t + 7) + 2 * d + 1 - (12 * t + 7)) / 2 = d := by omega
    have hl : evenOrbitMod3 t ((12 * t + 7) + 2 * d + 1) = (1, 6 * t + 4 - d) := by
      simp only [evenOrbitMod3, hi1, hi2, hp, hd, ↓reduceIte]
    rw [hl]
    dsimp only [evenPhiMod3]
    unfold evenOrbitMod3
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)

private theorem mod3_step (t : ℕ) :
    ∀ i, i + 1 < 2 * (2 * (4 * t + 3)) - 1 →
      evenPhiMod3 t (evenOrbitMod3 t i) = evenOrbitMod3 t (i + 1) := by
  intro i hi
  by_cases hi1 : i < 4 * t + 3
  · exact mod3_step_s1 hi1
  · by_cases hi2 : i < 12 * t + 7
    · exact mod3_step_s2 hi1 hi2
    · exact mod3_step_s3 hi1 hi2 hi

private theorem mod3_wrap (t : ℕ) :
    evenPhiMod3 t (evenOrbitMod3 t (2 * (2 * (4 * t + 3)) - 2)) = evenOrbitMod3 t 0 := by
  have hl : evenOrbitMod3 t (2 * (2 * (4 * t + 3)) - 2) = (1, 4 * t + 3) := by
    unfold evenOrbitMod3
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  have hr : evenOrbitMod3 t 0 = (0, 2 * t + 2) := by
    unfold evenOrbitMod3
    split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  rw [hl, hr]
  dsimp only [evenPhiMod3]
  split_ifs
  all_goals first | contradiction | exact Prod.ext (by omega) (by omega)

private theorem zmod_natCast_ne_zero_of_pos_lt {m a : ℕ} (ha0 : 0 < a) (ha : a < m) :
    (a : ZMod m) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt ha] at hv
  omega

private theorem zmod_sub_eq_natCast {m a b c q : ℕ} (heq : c + b = q * m + a) :
    (a : ZMod m) - (b : ZMod m) = (c : ZMod m) := by
  have hzero : (m : ZMod m) = 0 := ZMod.natCast_self m
  have hsum : (c : ZMod m) + (b : ZMod m) = (a : ZMod m) := by
    calc
      (c : ZMod m) + (b : ZMod m) = ((c + b : ℕ) : ZMod m) := (Nat.cast_add c b).symm
      _ = ((q * m + a : ℕ) : ZMod m) := congrArg Nat.cast heq
      _ = (q : ZMod m) * (m : ZMod m) + (a : ZMod m) := by
        push_cast
        ring
      _ = (a : ZMod m) := by rw [hzero, mul_zero, zero_add]
  exact sub_eq_iff_eq_add.mpr hsum.symm

private theorem exists_evenFourSplice_even {k : ℕ} (hk2 : 2 ≤ k) :
    ∃ Φ : Equiv.Perm (ZMod 2 × ZMod (2 * (2 * k))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  have hM : 2 ≤ 2 * (2 * k) := by omega
  have : NeZero (2 * (2 * k)) := ⟨by omega⟩
  let Φ := natPairPerm (2 * (2 * k)) hM (evenPhiEven k) (evenPhiInvEven k)
    (even_phi_bnd hk2) (even_inv_bnd hk2) (even_left hk2) (even_right hk2)
  have hrot : IsAddRotationalOrtho Φ :=
    isAddRotationalOrtho_natPairPerm hM (evenPhiEven k) (evenPhiInvEven k)
      (evenOrbitEven k) (evenOrbitIdxEven k) (even_phi_bnd hk2) (even_inv_bnd hk2)
      (even_left hk2) (even_right hk2) rfl (even_diff hk2) (even_orb_bnd hk2)
      (even_idx_lt hk2) (even_orb_idx hk2) (even_step hk2) (even_wrap hk2)
  have happ : ∀ {e y : ℕ}, e < 2 → y < 2 * (2 * k) →
      Φ ((e : ZMod 2), (y : ZMod (2 * (2 * k)))) =
        (((evenPhiEven k (e, y)).1 : ZMod 2), ((evenPhiEven k (e, y)).2 : ZMod (2 * (2 * k)))) :=
    fun he hy ↦ natPairPerm_apply_natCast hM _ _ _ _ _ _ he hy
  let q₂ : ZMod 2 × ZMod (2 * (2 * k)) := ((0 : ℕ), (1 : ℕ))
  let q₁ : ZMod 2 × ZMod (2 * (2 * k)) := ((1 : ℕ), (k : ℕ))
  let q₃ : ZMod 2 × ZMod (2 * (2 * k)) := ((1 : ℕ), (3 * k + 1 : ℕ))
  have hq₁ : Φ q₂ = q₁ := happ (by decide) (by omega)
  have hΦ_q₁ : Φ q₁ = (((0 : ℕ) : ZMod 2), ((2 * k + 1 : ℕ) : ZMod (2 * (2 * k)))) := by
    rw [happ (by decide) (by omega)]
    have hf : evenPhiEven k (1, k) = (0, 2 * k + 1) := by
      dsimp only [evenPhiEven]
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    rw [hf]
  have hsub_q₃ : q₂ - q₁ = q₃ := by
    ext
    · simp only [Prod.fst_sub, q₂, q₁, q₃]
      decide
    · exact zmod_sub_eq_natCast (q := 1) (by ring)
  have hΦ_q₃ : Φ q₃ = (((1 : ℕ) : ZMod 2), ((k + 1 : ℕ) : ZMod (2 * (2 * k)))) := by
    rw [happ (by decide) (by omega)]
    have hf : evenPhiEven k (1, 3 * k + 1) = (1, k + 1) := by
      dsimp only [evenPhiEven]
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    rw [hf]
  refine ⟨Φ, hrot, q₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h0 ↦ zmod_natCast_ne_zero_of_pos_lt (m := 2 * (2 * k)) (by omega) (by omega)
      (congrArg Prod.snd h0)
  · rw [hq₁]
    exact fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  · rw [hq₁, hsub_q₃]
    exact fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  · rw [hq₁, hsub_q₃]
    intro h
    have hv := congrArg (fun p : ZMod 2 × ZMod (2 * (2 * k)) ↦ p.2.val) h
    dsimp only [q₃, q₁] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [hq₁, hsub_q₃, hΦ_q₃, hΦ_q₁]
    ext
    · simp only [Prod.fst_sub, q₁]
      decide
    · exact (zmod_sub_eq_natCast (q := 0) (by ring)).symm

private theorem exists_evenFourSplice_mod1 {t : ℕ} (ht1 : 1 ≤ t) :
    ∃ Φ : Equiv.Perm (ZMod 2 × ZMod (2 * (4 * t + 1))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  have hM : 2 ≤ 2 * (4 * t + 1) := by omega
  have : NeZero (2 * (4 * t + 1)) := ⟨by omega⟩
  let Φ := natPairPerm (2 * (4 * t + 1)) hM (evenPhiMod1 t) (evenPhiInvMod1 t)
    (mod1_phi_bnd ht1) (mod1_inv_bnd ht1) (mod1_left ht1) (mod1_right ht1)
  have hrot : IsAddRotationalOrtho Φ :=
    isAddRotationalOrtho_natPairPerm hM (evenPhiMod1 t) (evenPhiInvMod1 t)
      (evenOrbitMod1 t) (evenOrbitIdxMod1 t) (mod1_phi_bnd ht1) (mod1_inv_bnd ht1)
      (mod1_left ht1) (mod1_right ht1) rfl (mod1_diff ht1) (mod1_orb_bnd ht1)
      (mod1_idx_lt ht1) (mod1_orb_idx ht1) (mod1_step ht1) (mod1_wrap ht1)
  have happ : ∀ {e y : ℕ}, e < 2 → y < 2 * (4 * t + 1) →
      Φ ((e : ZMod 2), (y : ZMod (2 * (4 * t + 1)))) =
        (((evenPhiMod1 t (e, y)).1 : ZMod 2),
          ((evenPhiMod1 t (e, y)).2 : ZMod (2 * (4 * t + 1)))) :=
    fun he hy ↦ natPairPerm_apply_natCast hM _ _ _ _ _ _ he hy
  let q₂ : ZMod 2 × ZMod (2 * (4 * t + 1)) := ((0 : ℕ), (5 * t : ℕ))
  let q₁ : ZMod 2 × ZMod (2 * (4 * t + 1)) := ((1 : ℕ), (t : ℕ))
  let q₃ : ZMod 2 × ZMod (2 * (4 * t + 1)) := ((1 : ℕ), (4 * t : ℕ))
  have hq₁ : Φ q₂ = q₁ := by
    rw [happ (by decide) (by omega)]
    have hf : evenPhiMod1 t (0, 5 * t) = (1, t) := by
      dsimp only [evenPhiMod1]
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    rw [hf]
  have hΦ_q₁ : Φ q₁ = (((0 : ℕ) : ZMod 2), ((5 * t + 1 : ℕ) : ZMod (2 * (4 * t + 1)))) := by
    rw [happ (by decide) (by omega)]
    have hf : evenPhiMod1 t (1, t) = (0, 5 * t + 1) := by
      dsimp only [evenPhiMod1]
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    rw [hf]
  have hsub_q₃ : q₂ - q₁ = q₃ := by
    ext
    · simp only [Prod.fst_sub, q₂, q₁, q₃]
      decide
    · exact zmod_sub_eq_natCast (q := 0) (by ring)
  have hΦ_q₃ : Φ q₃ = (((1 : ℕ) : ZMod 2), ((4 * t + 1 : ℕ) : ZMod (2 * (4 * t + 1)))) := by
    rw [happ (by decide) (by omega)]
    have hf : evenPhiMod1 t (1, 4 * t) = (1, 4 * t + 1) := by
      dsimp only [evenPhiMod1]
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    rw [hf]
  refine ⟨Φ, hrot, q₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h0 ↦ zmod_natCast_ne_zero_of_pos_lt (m := 2 * (4 * t + 1)) (by omega) (by omega)
      (congrArg Prod.snd h0)
  · rw [hq₁]
    exact fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  · rw [hq₁, hsub_q₃]
    exact fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  · rw [hq₁, hsub_q₃]
    intro h
    have hv := congrArg (fun p : ZMod 2 × ZMod (2 * (4 * t + 1)) ↦ p.2.val) h
    dsimp only [q₃, q₁] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [hq₁, hsub_q₃, hΦ_q₃, hΦ_q₁]
    ext
    · simp only [Prod.fst_sub, q₁]
      decide
    · exact (zmod_sub_eq_natCast (q := 0) (by ring)).symm

private theorem exists_evenFourSplice_mod3 (t : ℕ) :
    ∃ Φ : Equiv.Perm (ZMod 2 × ZMod (2 * (4 * t + 3))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  have hM : 2 ≤ 2 * (4 * t + 3) := by omega
  have : NeZero (2 * (4 * t + 3)) := ⟨by omega⟩
  let Φ := natPairPerm (2 * (4 * t + 3)) hM (evenPhiMod3 t) (evenPhiInvMod3 t)
    (mod3_phi_bnd t) (mod3_inv_bnd t) (mod3_left t) (mod3_right t)
  have hrot : IsAddRotationalOrtho Φ :=
    isAddRotationalOrtho_natPairPerm hM (evenPhiMod3 t) (evenPhiInvMod3 t)
      (evenOrbitMod3 t) (evenOrbitIdxMod3 t) (mod3_phi_bnd t) (mod3_inv_bnd t)
      (mod3_left t) (mod3_right t) rfl (mod3_diff t) (mod3_orb_bnd t)
      (mod3_idx_lt t) (mod3_orb_idx t) (mod3_step t) (mod3_wrap t)
  have happ : ∀ {e y : ℕ}, e < 2 → y < 2 * (4 * t + 3) →
      Φ ((e : ZMod 2), (y : ZMod (2 * (4 * t + 3)))) =
        (((evenPhiMod3 t (e, y)).1 : ZMod 2),
          ((evenPhiMod3 t (e, y)).2 : ZMod (2 * (4 * t + 3)))) :=
    fun he hy ↦ natPairPerm_apply_natCast hM _ _ _ _ _ _ he hy
  let q₂ : ZMod 2 × ZMod (2 * (4 * t + 3)) := ((1 : ℕ), (t : ℕ))
  let q₁ : ZMod 2 × ZMod (2 * (4 * t + 3)) := ((0 : ℕ), (5 * t + 4 : ℕ))
  let q₃ : ZMod 2 × ZMod (2 * (4 * t + 3)) := ((1 : ℕ), (4 * t + 2 : ℕ))
  have hq₁ : Φ q₂ = q₁ := by
    rw [happ (by decide) (by omega)]
    have hf : evenPhiMod3 t (1, t) = (0, 5 * t + 4) := by
      dsimp only [evenPhiMod3]
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    rw [hf]
  have hΦ_q₁ : Φ q₁ = (((1 : ℕ) : ZMod 2), ((t + 1 : ℕ) : ZMod (2 * (4 * t + 3)))) := by
    rw [happ (by decide) (by omega)]
    have hf : evenPhiMod3 t (0, 5 * t + 4) = (1, t + 1) := by
      dsimp only [evenPhiMod3]
      split_ifs
      all_goals first | contradiction | exact Prod.ext (by omega) (by omega)
    rw [hf]
  have hsub_q₃ : q₂ - q₁ = q₃ := by
    ext
    · simp only [Prod.fst_sub, q₂, q₁, q₃]
      decide
    · exact zmod_sub_eq_natCast (q := 1) (by ring)
  have hΦ_q₃ : Φ q₃ = (((1 : ℕ) : ZMod 2), ((4 * t + 3 : ℕ) : ZMod (2 * (4 * t + 3)))) := by
    rw [happ (by decide) (by omega)]
    have hf : evenPhiMod3 t (1, 4 * t + 2) = (1, 4 * t + 3) := by
      dsimp only [evenPhiMod3]
      split_ifs
      all_goals exact Prod.ext (by omega) (by omega)
    rw [hf]
  refine ⟨Φ, hrot, q₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  · rw [hq₁]
    exact fun h0 ↦ zmod_natCast_ne_zero_of_pos_lt (m := 2 * (4 * t + 3)) (by omega) (by omega)
      (congrArg Prod.snd h0)
  · rw [hq₁, hsub_q₃]
    exact fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  · rw [hq₁, hsub_q₃]
    exact fun h ↦ one_ne_zero (congrArg Prod.fst h)
  · rw [hq₁, hsub_q₃, hΦ_q₃, hΦ_q₁]
    ext
    · simp only [Prod.fst_sub, q₁]
      decide
    · exact (zmod_sub_eq_natCast (q := 1) (by ring)).symm

/-- **Even Cyclic Product Theorem**: for every `b ≥ 2`, `ZMod 2 × ZMod (2 * b)` admits a rotational
additive orthomorphism `Φ` satisfying `HasEvenFourSplice Φ`. -/
theorem exists_evenFourSplice_zmod_two_prod {b : ℕ} (hb : 2 ≤ b) :
    ∃ Φ : Equiv.Perm (ZMod 2 × ZMod (2 * b)),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  by_cases hb2 : b = 2
  · subst hb2
    exact exists_evenFourSplice_zmod_two_four
  · by_cases hm2 : b % 2 = 0
    · obtain ⟨k, hk2, rfl⟩ : ∃ k, 2 ≤ k ∧ b = 2 * k := ⟨b / 2, by omega, by omega⟩
      exact exists_evenFourSplice_even hk2
    · by_cases hm4 : b % 4 = 1
      · obtain ⟨t, ht1, rfl⟩ : ∃ t, 1 ≤ t ∧ b = 4 * t + 1 := ⟨b / 4, by omega, by omega⟩
        exact exists_evenFourSplice_mod1 ht1
      · obtain ⟨t, rfl⟩ : ∃ t, b = 4 * t + 3 := ⟨b / 4, by omega⟩
        exact exists_evenFourSplice_mod3 t

/-- Every product `ZMod 2 × ZMod (2 * b)` with `b ≥ 2` is additively R-sequenceable. -/
theorem isAddRSequenceable_zmod_two_prod_even {b : ℕ} (hb : 2 ≤ b) :
    IsAddRSequenceable (ZMod 2 × ZMod (2 * b)) := by
  have : NeZero (2 * b) := ⟨by omega⟩
  obtain ⟨Φ, hΦ, _⟩ := exists_evenFourSplice_zmod_two_prod hb
  exact hΦ.isAddRSequenceable

end ThreeResidueClasses

end PaperLib.FriedlanderGordonMiller
