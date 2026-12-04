/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.RotationalOrtho

import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.EvenFourSplice
import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.OddCyclicSeq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Additive R-Sequenceability of All Nontrivial Finite Odd-Order Abelian Groups

This module proves that every nontrivial finite abelian group of odd order is additively
R-sequenceable (`isAddRSequenceable_pi_zmod_odd`), combining:

1. **Finite-field rotational orthomorphisms**
   (`exists_isAddRotationalOrtho_finiteField` and
   `isAddRSequenceable_pi_zmod_prime`), handling elementary abelian groups
   `Fin s → ZMod p` (in particular `p = 3` and `p = 7`).
2. **Odd four-cycle splice lift** (`exists_oddFourSplice_prod_zmod`), lifting
   `IsAddRotationalOrtho α ∧ HasOddFourSplice α` from any odd-order `Q` (`5 ≤ Fintype.card Q`) to
   `Q × ZMod m` for EVERY odd `m ≥ 3` while preserving `HasOddFourSplice`.
3. **Invariant-factor assembly** (`isAddRSequenceable_pi_zmod_odd`), combining a factor
   `m j₀ ∉ {3, 7}`, or `ZMod 3 × ZMod 7 ≃+ ZMod 21`, or uniform `Fin s → ZMod 3` / `Fin s → ZMod 7`.
-/

public section

namespace PaperLib.FriedlanderGordonMiller

section FiniteFieldSeq

/-- Every finite field `F` of cardinality `3 ≤ Nat.card F` admits a rotational additive
orthomorphism `x ↦ α * x` given by a multiplicative generator `α` of `Fˣ`. -/
theorem exists_isAddRotationalOrtho_finiteField {F : Type*} [Field F] [Finite F]
    (hcard : 3 ≤ Nat.card F) :
    ∃ φ : Equiv.Perm F, IsAddRotationalOrtho φ := by
  classical
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hα_ne1 : α ≠ 1 := by
    intro h1
    have hall : ∀ x : F, x ≠ 0 → x = 1 := by
      intro x hx
      obtain ⟨z, hz⟩ := hα (Units.mk0 x hx)
      dsimp only at hz
      rw [h1, one_zpow] at hz
      exact congrArg Units.val hz.symm
    have hinj : Function.Injective (fun x : F ↦ decide (x = 0)) := by
      intro x y hxy
      by_cases hx0 : x = 0
      · have hy0 : y = 0 := of_decide_eq_true (by simpa [hx0] using hxy.symm)
        rw [hx0, hy0]
      · have hy0 : y ≠ 0 := of_decide_eq_false (by simpa [hx0] using hxy.symm)
        rw [hall x hx0, hall y hy0]
    have hle : Nat.card F ≤ Nat.card Bool := Nat.card_le_card_of_injective _ hinj
    have hbool : Nat.card Bool = 2 := by simp
    omega
  let φ : Equiv.Perm F :=
    { toFun := fun x ↦ (α : F) * x
      invFun := fun x ↦ ((α⁻¹ : Fˣ) : F) * x
      left_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  have hφ_pow : ∀ (k : ℕ) (x : F), (φ ^ k) x = ((α ^ k : Fˣ) : F) * x := by
    intro k x
    induction k generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih x]
      change (α : F) * (((α ^ n : Fˣ) : F) * x) = ((α ^ (n + 1) : Fˣ) : F) * x
      rw [pow_succ', Units.val_mul, mul_assoc]
  refine ⟨φ, ?_, ?_, ?_⟩
  · change (α : F) * 0 = 0
    exact mul_zero _
  · rw [isAddOrtho_iff_injective]
    intro x y hxy
    change (α : F) * x - x = (α : F) * y - y at hxy
    have hsub : ((α : F) - 1) * x = ((α : F) - 1) * y := by
      calc
        ((α : F) - 1) * x = (α : F) * x - x := by ring
        _ = (α : F) * y - y := hxy
        _ = ((α : F) - 1) * y := by ring
    have hne0 : (α : F) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hα_ne1 (Units.ext h)
    exact mul_left_cancel₀ hne0 hsub
  · intro x y hx hy
    let u : Fˣ := Units.mk0 y hy * (Units.mk0 x hx)⁻¹
    obtain ⟨z, hz⟩ := hα u
    dsimp only at hz
    have hord : 0 < orderOf α := orderOf_pos α
    let k : ℕ := (z % (orderOf α : ℤ)).toNat
    have hk_cast : (k : ℤ) = z % (orderOf α : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    have hpow_u : α ^ k = u := by
      calc
        α ^ k = α ^ (k : ℤ) := (zpow_natCast α k).symm
        _ = α ^ (z % (orderOf α : ℤ)) := by rw [hk_cast]
        _ = α ^ z := zpow_mod_orderOf α z
        _ = u := hz
    refine ⟨k, ?_⟩
    rw [hφ_pow, hpow_u]
    change (y * x⁻¹) * x = y
    exact inv_mul_cancel_right₀ hx y

/-- Every elementary abelian `p`-group `Fin s → ZMod p` of cardinality `p ^ s ≥ 3` (`1 ≤ s`,
`Nat.Prime p`) is additively R-sequenceable. -/
theorem isAddRSequenceable_pi_zmod_prime {p s : ℕ} (hp : Nat.Prime p) (hs : 1 ≤ s)
    (hcard : 3 ≤ p ^ s) :
    IsAddRSequenceable (Fin s → ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  let F := GaloisField p s
  have hs_ne0 : s ≠ 0 := by omega
  have hcardF : Nat.card F = p ^ s := GaloisField.card p s hs_ne0
  obtain ⟨φ, hφ⟩ := exists_isAddRotationalOrtho_finiteField (F := F) (by omega)
  let B := Module.Free.chooseBasis (ZMod p) F
  let ι := Module.Free.ChooseBasisIndex (ZMod p) F
  cases nonempty_fintype ι
  let e1 : F ≃+ (ι → ZMod p) := B.equivFun.toAddEquiv
  have hcard_pi : p ^ Fintype.card ι = p ^ s := by
    have hc1 : Nat.card (ι → ZMod p) = Nat.card F := (Nat.card_congr e1.toEquiv).symm
    rw [hcardF, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] at hc1
    exact hc1
  have hι_eq : Fintype.card ι = s := Nat.pow_right_injective hp.two_le hcard_pi
  let e_idx : ι ≃ Fin s := Fintype.equivOfCardEq (by simp [hι_eq])
  let e2 : (ι → ZMod p) ≃+ (Fin s → ZMod p) :=
    { toFun := fun f j ↦ f (e_idx.symm j)
      invFun := fun g i ↦ g (e_idx i)
      left_inv := fun f ↦ funext fun i ↦ congrArg f (e_idx.symm_apply_apply i)
      right_inv := fun g ↦ funext fun j ↦ congrArg g (e_idx.apply_symm_apply j)
      map_add' := fun _ _ ↦ rfl }
  exact (hφ.map_addEquiv (e1.trans e2)).isAddRSequenceable

end FiniteFieldSeq

section OddFourSpliceLift

/-- Reflection permutation `y ↦ c - y` on an additive commutative group. -/
@[expose]
def negAddPerm {G : Type*} [AddCommGroup G] (c : G) : Equiv.Perm G where
  toFun y := c - y
  invFun y := c - y
  left_inv y := by
    dsimp only
    abel
  right_inv y := by
    dsimp only
    abel

@[simp]
theorem negAddPerm_apply {G : Type*} [AddCommGroup G] (c y : G) :
    negAddPerm c y = c - y :=
  rfl

@[simp]
theorem negAddPerm_symm_apply {G : Type*} [AddCommGroup G] (c y : G) :
    (negAddPerm c)⁻¹ y = c - y :=
  rfl

/-- For odd `m ≥ 3`, every reflection `negAddPerm c` on `ZMod m` is an additive orthomorphism. -/
theorem isAddOrtho_negAddPerm_zmod {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (c : ZMod m) :
    IsAddOrtho (negAddPerm c) := by
  have : NeZero m := ⟨by omega⟩
  rw [isAddOrtho_iff_injective]
  intro x y hxy
  dsimp only [negAddPerm_apply] at hxy
  have h2 : (2 : ZMod m) * (x - y) = 0 := by
    calc
      (2 : ZMod m) * (x - y) = (c - y - y) - (c - x - x) := by ring
      _ = 0 := sub_eq_zero.mpr hxy.symm
  rcases hm_odd with ⟨u, rfl⟩
  have hinv : (((u + 1 : ℕ) : ZMod (2 * u + 1)) * 2) = 1 := by
    have hcast : (((2 * u + 1 : ℕ) : ZMod (2 * u + 1)) + 1) = 1 := by
      rw [ZMod.natCast_self, zero_add]
    calc
      (((u + 1 : ℕ) : ZMod (2 * u + 1)) * 2) = (((2 * u + 1 : ℕ) : ZMod (2 * u + 1)) + 1) := by
        push_cast
        ring
      _ = 1 := hcast
  have hxy0 : x - y = 0 := by
    calc
      x - y = 1 * (x - y) := (one_mul _).symm
      _ = (((u + 1 : ℕ) : ZMod (2 * u + 1)) * 2) * (x - y) := by rw [hinv]
      _ = ((u + 1 : ℕ) : ZMod (2 * u + 1)) * ((2 : ZMod (2 * u + 1)) * (x - y)) := by ring
      _ = 0 := by rw [h2, mul_zero]
  exact sub_eq_zero.mp hxy0

private def reflIndexChain {B : Type*} [AddCommGroup B] (d : ℕ → B) : ℕ → Equiv.Perm B
  | 0 => 1
  | k + 1 => negAddPerm (d k) * reflIndexChain d k

private def reflChainConst {B : Type*} [AddCommGroup B] (d : ℕ → B) : ℕ → B
  | 0 => 0
  | k + 1 => d k - reflChainConst d k

private theorem reflIndexChain_apply {B : Type*} [AddCommGroup B] (d : ℕ → B) :
    ∀ (k : ℕ) (y : B),
      reflIndexChain d k y = reflChainConst d k + (if Even k then y else -y)
  | 0, y => by simp [reflIndexChain, reflChainConst]
  | k + 1, y => by
    rw [reflIndexChain, Equiv.Perm.mul_apply, reflIndexChain_apply d k y, negAddPerm_apply,
      reflChainConst]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_iff] at hk ⊢
        omega
      simp only [hk, hk1, ↓reduceIte]
      abel
    · have hk1 : Even (k + 1) := by
        rw [Nat.even_iff] at hk ⊢
        omega
      simp only [hk, hk1, ↓reduceIte]
      abel

private theorem reflChainConst_congr {B : Type*} [AddCommGroup B] {d₁ d₂ : ℕ → B} :
    ∀ {n : ℕ}, (∀ k < n, d₁ k = d₂ k) → reflChainConst d₁ n = reflChainConst d₂ n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [reflChainConst]
    rw [h n (Nat.lt_succ_self n), reflChainConst_congr fun k hk ↦ h k (Nat.lt_succ_of_lt hk)]

private theorem reflChainConst_zero_mid {B : Type*} [AddCommGroup B] (d : ℕ → B)
    (hd2 : ∀ k, 2 ≤ k → d k = 0) :
    ∀ k, 2 ≤ k → reflChainConst d k = if Even k then d 1 - d 0 else d 0 - d 1
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by
    simp [reflChainConst]
  | n + 3, _ => by
    have ih := reflChainConst_zero_mid d hd2 (n + 2) (by omega)
    have hstep : reflChainConst d (n + 3) = d (n + 2) - reflChainConst d (n + 2) := rfl
    rw [hstep, hd2 (n + 2) (by omega), zero_sub, ih]
    by_cases hev : Even (n + 2)
    · have h1 : ¬ Even (n + 3) := by
        rw [Nat.even_iff] at hev ⊢
        omega
      simp only [hev, h1, ↓reduceIte]
      abel
    · have h1 : Even (n + 3) := by
        rw [Nat.even_iff] at hev ⊢
        omega
      simp only [hev, h1, ↓reduceIte]
      abel

private theorem reflChainConst_update_add {B : Type*} [AddCommGroup B] (d : ℕ → B)
    (kw : ℕ) (hd_kw : d kw = 0) (w : B) :
    ∀ t : ℕ,
      reflChainConst (Function.update d kw w) (kw + 1 + t) =
        reflChainConst d (kw + 1 + t) + (if Even t then w else -w)
  | 0 => by
    have h1 : reflChainConst (Function.update d kw w) (kw + 1) =
        Function.update d kw w kw - reflChainConst (Function.update d kw w) kw := rfl
    have h2 : reflChainConst d (kw + 1) = d kw - reflChainConst d kw := rfl
    have hcongr : reflChainConst (Function.update d kw w) kw = reflChainConst d kw :=
      reflChainConst_congr fun k hk ↦ Function.update_of_ne (by omega) w d
    simp only [Nat.add_zero, h1, h2, Function.update_self, hcongr, hd_kw, zero_sub, Even.zero,
      ↓reduceIte]
    abel
  | t + 1 => by
    have ih := reflChainConst_update_add d kw hd_kw w t
    have heq : kw + 1 + (t + 1) = (kw + 1 + t) + 1 := by omega
    rw [heq]
    simp only [reflChainConst]
    have hne : Function.update d kw w (kw + 1 + t) = d (kw + 1 + t) :=
      Function.update_of_ne (by omega) w d
    rw [hne, ih]
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_iff] at ht ⊢
        omega
      simp only [ht, ht1, ↓reduceIte]
      abel
    · have ht1 : Even (t + 1) := by
        rw [Nat.even_iff] at ht ⊢
        omega
      simp only [ht, ht1, ↓reduceIte]
      abel

private theorem exists_delta_for_lap_lt_case1 {m : ℕ} (_hm_odd : Odd m) (hm3 : 3 ≤ m)
    {u D : ZMod m} (hu : u ≠ 0) (hD : D ≠ 0) :
    ∃ δ : ZMod m, (δ = 1 ∨ δ = -1) ∧ (-u * δ).val - 1 < (D * δ).val := by
  have : NeZero m := ⟨by omega⟩
  have hu_pos : 0 < (-u).val := Nat.pos_of_ne_zero fun h0 ↦
    hu (neg_eq_zero.mp ((ZMod.val_eq_zero (-u)).mp h0))
  have hu_lt : (-u).val < m := ZMod.val_lt (-u)
  have _hD_pos : 0 < D.val := Nat.pos_of_ne_zero fun h0 ↦ hD ((ZMod.val_eq_zero D).mp h0)
  have hD_lt : D.val < m := ZMod.val_lt D
  have hneg_u : (u).val = m - (-u).val := by
    have h1 := ZMod.neg_val (-u)
    rw [neg_neg, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hu (neg_eq_zero.mp h0))] at h1
    exact h1
  have hneg_D : (-D).val = m - D.val := by
    rw [ZMod.neg_val D, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hD h0)]
  by_cases hlt : (-u).val - 1 < D.val
  · exact ⟨1, Or.inl rfl, by simpa using hlt⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have h1 : (-u * (-1)).val = u.val := by simp
    have h2 : (D * (-1)).val = (-D).val := by simp
    rw [h1, h2, hneg_u, hneg_D]
    omega

private theorem exists_delta_for_lap_lt_case2 {m : ℕ} (_hm_odd : Odd m) (hm3 : 3 ≤ m)
    {u E : ZMod m} (hu : u ≠ 0) (hE0 : E ≠ 0) (hEu : E ≠ -u) :
    ∃ δ : ZMod m, (δ = 1 ∨ δ = -1) ∧ (-u * δ).val - 1 < (E * δ - 1).val := by
  have : NeZero m := ⟨by omega⟩
  have hu_pos : 0 < (-u).val := Nat.pos_of_ne_zero fun h0 ↦
    hu (neg_eq_zero.mp ((ZMod.val_eq_zero (-u)).mp h0))
  have hu_lt : (-u).val < m := ZMod.val_lt (-u)
  have hE_pos : 0 < E.val := Nat.pos_of_ne_zero fun h0 ↦ hE0 ((ZMod.val_eq_zero E).mp h0)
  have hE_lt : E.val < m := ZMod.val_lt E
  have hval_ne : E.val ≠ (-u).val := fun hv ↦ hEu (ZMod.val_injective m hv)
  have hsub1 : ∀ x : ZMod m, x ≠ 0 → (x - 1).val = x.val - 1 := by
    intro x hx
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0)
    have hx_lt : x.val < m := ZMod.val_lt x
    have hcast : x = ((x.val - 1 : ℕ) : ZMod m) + 1 := by
      calc
        x = (x.val : ZMod m) := (ZMod.natCast_zmod_val x).symm
        _ = (((x.val - 1) + 1 : ℕ) : ZMod m) := congrArg Nat.cast (by omega)
        _ = ((x.val - 1 : ℕ) : ZMod m) + 1 := by
          push_cast
          rfl
    have hxm1 : x - 1 = ((x.val - 1 : ℕ) : ZMod m) := (eq_sub_iff_add_eq.mpr hcast.symm).symm
    rw [hxm1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : (-u).val < E.val
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [mul_one, mul_one, hsub1 E hE0]
    omega
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have h1 : -u * (-1) = u := by ring
    have h2 : E * (-1) = -E := by ring
    have hneg_u : u.val = m - (-u).val := by
      have h := ZMod.neg_val (-u)
      rw [neg_neg, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hu (neg_eq_zero.mp h0))] at h
      exact h
    have hneg_E : (-E).val = m - E.val := by
      rw [ZMod.neg_val E, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hE0 h0)]
    rw [h1, h2, hsub1 (-E) (neg_ne_zero.mpr hE0), hneg_u, hneg_E]
    omega

private theorem zmod_natCast_ne_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m)
    (hab : a ≠ b) : (a : ZMod m) ≠ (b : ZMod m) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hab hv

private theorem exists_y0_avoiding_three {m : ℕ} (hm5 : 5 ≤ m) (b₁ b₂ b₃ : ZMod m) :
    ∃ y₀ : ZMod m, y₀ ≠ 0 ∧ y₀ ≠ b₁ ∧ y₀ ≠ b₂ ∧ y₀ ≠ b₃ := by
  have : NeZero m := ⟨by omega⟩
  let cands : Finset (ZMod m) := {1, 2, 3, 4}
  have h12 : (1 : ZMod m) ≠ 2 := by
    simpa using zmod_natCast_ne_of_lt (m := m) (a := 1) (b := 2) (by omega) (by omega) (by decide)
  have h13 : (1 : ZMod m) ≠ 3 := by
    simpa using zmod_natCast_ne_of_lt (m := m) (a := 1) (b := 3) (by omega) (by omega) (by decide)
  have h14 : (1 : ZMod m) ≠ 4 := by
    simpa using zmod_natCast_ne_of_lt (m := m) (a := 1) (b := 4) (by omega) (by omega) (by decide)
  have h23 : (2 : ZMod m) ≠ 3 := by
    simpa using zmod_natCast_ne_of_lt (m := m) (a := 2) (b := 3) (by omega) (by omega) (by decide)
  have h24 : (2 : ZMod m) ≠ 4 := by
    simpa using zmod_natCast_ne_of_lt (m := m) (a := 2) (b := 4) (by omega) (by omega) (by decide)
  have h34 : (3 : ZMod m) ≠ 4 := by
    simpa using zmod_natCast_ne_of_lt (m := m) (a := 3) (b := 4) (by omega) (by omega) (by decide)
  have hcard_cands : cands.card = 4 := by
    simp [cands, h12, h13, h14, h23, h24, h34]
  let bad : Finset (ZMod m) := {b₁, b₂, b₃}
  have hcard_bad : bad.card ≤ 3 := by
    calc
      bad.card ≤ ({b₂, b₃} : Finset (ZMod m)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({b₃} : Finset (ZMod m)).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have hnonempty : (cands \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : cands ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : cands.card ≤ bad.card := Finset.card_le_card hsub
    omega
  obtain ⟨y₀, hy₀⟩ := hnonempty
  rw [Finset.mem_sdiff] at hy₀
  have hy₀_ne0 : y₀ ≠ 0 := by
    have hmem : y₀ = 1 ∨ y₀ = 2 ∨ y₀ = 3 ∨ y₀ = 4 := by simpa [cands] using hy₀.1
    rcases hmem with rfl | rfl | rfl | rfl
    · simpa using zmod_natCast_ne_of_lt (m := m) (a := 1) (b := 0) (by omega) (by omega) (by decide)
    · simpa using zmod_natCast_ne_of_lt (m := m) (a := 2) (b := 0) (by omega) (by omega) (by decide)
    · simpa using zmod_natCast_ne_of_lt (m := m) (a := 3) (b := 0) (by omega) (by omega) (by decide)
    · simpa using zmod_natCast_ne_of_lt (m := m) (a := 4) (b := 0) (by omega) (by omega) (by decide)
  have hnot : ¬ (y₀ = b₁ ∨ y₀ = b₂ ∨ y₀ = b₃) := by simpa [bad] using hy₀.2
  exact ⟨y₀, hy₀_ne0, fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr (Or.inl h)),
    fun h ↦ hnot (Or.inr (Or.inr h))⟩

private theorem odd_splice_params_exists {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    {M r : ℕ} (hM4 : 4 ≤ M) (hM_even : Even M) (_hr2 : 2 ≤ r) (hrM : r < M) :
    ∃ (β : Equiv.Perm (ZMod m)) (y₀ z₁ c₁ c₂ δ : ZMod m)
      (witOnQ2 : Bool) (v_wit : ZMod m),
      IsAddRotationalOrtho β ∧
      y₀ ≠ 0 ∧
      (δ = 1 ∨ δ = -1) ∧
      (let u := β y₀ - y₀
       let z₂ := c₂ - z₁ - u
       let z₃ := y₀ - u - 2 * z₁ + c₂
       let c₃ := c₁ + 2 * c₂ + y₀ - 2 * u - 5 * z₁
       let s₁ := c₂ - z₁
       let s₃ := if r < M - 1 then
                   (if Even r then (c₂ - c₁) + z₃ else (c₂ - c₁) - z₃)
                 else c₃ - z₃ - δ
       ((-u * δ).val - 1 < ((s₃ - s₁) * δ).val) ∧
       (if witOnQ2 then
          v_wit ≠ z₂ ∧ (c₂ - v_wit) ≠ z₁ ∧ (2 * v_wit - c₂) ≠ z₃ ∧
          c₁ - (c₂ - v_wit) = (c₃ - (2 * v_wit - c₂)) - (2 * v_wit - c₂)
        else
          v_wit ≠ 0 ∧ β v_wit ≠ 0 ∧ v_wit - β v_wit ≠ 0 ∧ v_wit - β v_wit ≠ β v_wit ∧
          β (β v_wit) = β (v_wit - β v_wit) - (v_wit - β v_wit) ∧
          y₀ ≠ v_wit ∧ y₀ ≠ β v_wit ∧ y₀ ≠ v_wit - β v_wit)) := by
  have : NeZero m := ⟨by omega⟩
  have hr_even_lt : Even r → r < M - 1 := by
    intro hrev
    rw [Nat.even_iff] at hrev hM_even
    omega
  by_cases hm_eq3 : m = 3
  · subst hm_eq3
    let β := oddZModRotPerm 3
    have hβ : IsAddRotationalOrtho β := oddZModRotPerm_isAddRotationalOrtho ⟨1, rfl⟩ (by decide)
    have hβ1 : β 1 = 2 := by decide
    by_cases hrev : Even r
    · have hrlt : r < M - 1 := hr_even_lt hrev
      refine ⟨β, 1, 0, 0, 1, -1, true, 2, hβ, by decide, Or.inr rfl, ?_⟩
      simp only [hrlt, hrev, ↓reduceIte, hβ1]
      decide
    · by_cases hrlt : r < M - 1
      · refine ⟨β, 1, 0, 1, 0, 1, true, 1, hβ, by decide, Or.inl rfl, ?_⟩
        simp only [hrlt, hrev, ↓reduceIte, hβ1]
        decide
      · refine ⟨β, 1, 0, 1, 0, -1, true, 1, hβ, by decide, Or.inr rfl, ?_⟩
        simp only [hrlt, ↓reduceIte, hβ1]
        decide
  · by_cases hm_eq7 : m = 7
    · subst hm_eq7
      let β := oddZModRotPerm 7
      have hβ : IsAddRotationalOrtho β := oddZModRotPerm_isAddRotationalOrtho ⟨3, rfl⟩ (by decide)
      have hβ5 : β 5 = 2 := by decide
      by_cases hrev : Even r
      · have hrlt : r < M - 1 := hr_even_lt hrev
        refine ⟨β, 5, 0, 0, 0, -1, true, 5, hβ, by decide, Or.inr rfl, ?_⟩
        simp only [hrlt, hrev, ↓reduceIte, hβ5]
        decide
      · by_cases hrlt : r < M - 1
        · refine ⟨β, 5, 0, 1, 0, 1, true, 5, hβ, by decide, Or.inl rfl, ?_⟩
          simp only [hrlt, hrev, ↓reduceIte, hβ5]
          decide
        · refine ⟨β, 5, 0, 1, 0, 1, true, 5, hβ, by decide, Or.inl rfl, ?_⟩
          simp only [hrlt, ↓reduceIte, hβ5]
          decide
    · have hm5 : 5 ≤ m := by
        rw [Nat.odd_iff] at hm_odd
        omega
      obtain ⟨β, hβ, ⟨b₂, hb₂0, hb₁0, hb₃0, hb₃1, hbsp⟩⟩ :=
        exists_oddFourSplice_zmod_of_odd hm_odd hm5 hm_eq7
      obtain ⟨y₀, hy₀0, hy₀_b₂, hy₀_b₁, hy₀_b₃⟩ :=
        exists_y0_avoiding_three hm5 b₂ (β b₂) (b₂ - β b₂)
      let u := β y₀ - y₀
      have hu : u ≠ 0 := sub_ne_zero.mpr (hβ.apply_ne_self hy₀0)
      have : Fact (1 < m) := ⟨by omega⟩
      have h3_ne0 : (3 : ZMod m) ≠ 0 := by
        simpa using
          zmod_natCast_ne_of_lt (m := m) (a := 3) (b := 0) (by omega) (by omega) (by decide)
      have h2_ne0 : (2 : ZMod m) ≠ 0 := by
        simpa using
          zmod_natCast_ne_of_lt (m := m) (a := 2) (b := 0) (by omega) (by omega) (by decide)
      have h4_ne0 : (4 : ZMod m) ≠ 0 := by
        simpa using
          zmod_natCast_ne_of_lt (m := m) (a := 4) (b := 0) (by omega) (by omega) (by decide)
      by_cases hrlt : r < M - 1
      · by_cases hrev : Even r
        · let z₁ : ZMod m := if y₀ - u ≠ 0 then 0 else 1
          have hD : (y₀ - u - z₁) ≠ 0 := by
            simp only [z₁]
            split_ifs with h0
            · simpa using h0
            · push Not at h0
              rw [h0, zero_sub, neg_ne_zero]
              exact one_ne_zero
          obtain ⟨δ, hδ, hlap⟩ := exists_delta_for_lap_lt_case1 hm_odd hm3 hu hD
          refine ⟨β, y₀, z₁, 0, 0, δ, false, b₂, hβ, hy₀0, hδ, ?_⟩
          simp only [hrlt, hrev, ↓reduceIte, Bool.false_eq_true]
          refine ⟨?_, hb₂0, hb₁0, hb₃0, hb₃1, hbsp, hy₀_b₂, hy₀_b₁, hy₀_b₃⟩
          have heqD : (0 - 0 + (y₀ - u - 2 * z₁ + 0) - (0 - z₁)) = y₀ - u - z₁ := by ring
          rwa [heqD]
        · let z₁ : ZMod m := if -(y₀ - u) ≠ 0 then 0 else 1
          have hD : (3 * z₁ - (y₀ - u)) ≠ 0 := by
            simp only [z₁]
            split_ifs with h0
            · simpa using h0
            · push Not at h0
              have hyu : y₀ - u = 0 := neg_eq_zero.mp h0
              rw [hyu, sub_zero, mul_one]
              exact h3_ne0
          obtain ⟨δ, hδ, hlap⟩ := exists_delta_for_lap_lt_case1 hm_odd hm3 hu hD
          refine ⟨β, y₀, z₁, 0, 0, δ, false, b₂, hβ, hy₀0, hδ, ?_⟩
          simp only [hrlt, hrev, ↓reduceIte, Bool.false_eq_true]
          refine ⟨?_, hb₂0, hb₁0, hb₃0, hb₃1, hbsp, hy₀_b₂, hy₀_b₁, hy₀_b₃⟩
          have heqD : (0 - 0 - (y₀ - u - 2 * z₁ + 0) - (0 - z₁)) = 3 * z₁ - (y₀ - u) := by ring
          rwa [heqD]
      · let z₁ : ZMod m := if -u - 2 ≠ 0 then 1 else 2
        let E : ZMod m := -u - 2 * z₁
        have hE0 : E ≠ 0 := by
          simp only [E, z₁]
          split_ifs with h0
          · simpa using h0
          · push Not at h0
            have hu2 : -u = 2 := sub_eq_zero.mp h0
            have hsub2 : (2 : ZMod m) - 2 * 2 = -2 := by ring
            rw [hu2, hsub2]
            exact neg_ne_zero.mpr h2_ne0
        have hEu : E ≠ -u := by
          simp only [E, z₁]
          split_ifs
          · intro h
            have h2 : (-2 : ZMod m) = 0 := by
              calc
                (-2 : ZMod m) = (-u - 2 * 1) - (-u) := by ring
                _ = 0 := sub_eq_zero.mpr h
            exact h2_ne0 (neg_eq_zero.mp h2)
          · intro h
            have h4 : (-4 : ZMod m) = 0 := by
              calc
                (-4 : ZMod m) = (-u - 2 * 2) - (-u) := by ring
                _ = 0 := sub_eq_zero.mpr h
            exact h4_ne0 (neg_eq_zero.mp h4)
        obtain ⟨δ, hδ, hlap⟩ := exists_delta_for_lap_lt_case2 hm_odd hm3 hu hE0 hEu
        refine ⟨β, y₀, z₁, 0, 0, δ, false, b₂, hβ, hy₀0, hδ, ?_⟩
        simp only [hrlt, ↓reduceIte, Bool.false_eq_true]
        refine ⟨?_, hb₂0, hb₁0, hb₃0, hb₃1, hbsp, hy₀_b₂, hy₀_b₁, hy₀_b₃⟩
        have hδ2 : δ * δ = 1 := by
          rcases hδ with rfl | rfl
          · ring
          · ring
        have heqE : ((0 + 2 * 0 + y₀ - 2 * u - 5 * z₁ - (y₀ - u - 2 * z₁ + 0) - δ - (0 - z₁)) *
            δ) = E * δ - 1 := by
          calc
            ((0 + 2 * 0 + y₀ - 2 * u - 5 * z₁ - (y₀ - u - 2 * z₁ + 0) - δ - (0 - z₁)) * δ) =
                E * δ - δ * δ := by
              simp only [E]
              ring
            _ = E * δ - 1 := by rw [hδ2]
        rwa [heqE]

/-- **Odd Four-Cycle Splice Lift**: if `Q` (`5 ≤ Fintype.card Q`, `Odd (Fintype.card Q)`) admits
`α` with `IsAddRotationalOrtho α ∧ HasOddFourSplice α`, and `m ≥ 3` is odd, then `Q × ZMod m`
admits `Φ` with `IsAddRotationalOrtho Φ ∧ HasOddFourSplice Φ`. -/
theorem exists_oddFourSplice_prod_zmod {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (hcardQ : 5 ≤ Fintype.card Q) (hoddQ : Odd (Fintype.card Q))
    {α : Equiv.Perm Q} (hα : IsAddRotationalOrtho α) (hsp : HasOddFourSplice α)
    {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∃ Φ : Equiv.Perm (Q × ZMod m), IsAddRotationalOrtho Φ ∧ HasOddFourSplice Φ := by
  classical
  have : NeZero m := ⟨by omega⟩
  let M := Fintype.card Q - 1
  have hM4 : 4 ≤ M := by omega
  have hM_even : Even M := by
    rw [Nat.odd_iff] at hoddQ
    rw [Nat.even_iff]
    omega
  obtain ⟨q₂, hq₂0, hq₁0, hq₃0, hq₃1, heq_sp⟩ := hsp
  let q₁ := α q₂
  let q₃ := q₂ - q₁
  have hq₃2 : q₃ ≠ q₂ := fun h ↦ hq₁0 (sub_eq_self.mp h)
  obtain ⟨hinj, hsurj, hwrap⟩ :=
    orbit_bijective_of_isAddRotationalOrtho hα (by omega) hq₂0
  obtain ⟨r, hrM, hr_eq⟩ := hsurj q₃ hq₃0
  have hr2 : 2 ≤ r := by
    have hr0 : r ≠ 0 := fun h0 ↦ hq₃2 (by simpa [h0] using hr_eq.symm)
    have hr1 : r ≠ 1 := fun h1 ↦ hq₃1 (by simpa [h1, q₁] using hr_eq.symm)
    omega
  obtain ⟨β, y₀, z₁, c₁, c₂, δ, witOnQ2, v_wit, hβ, hy₀0, hδ, hlap_and_wit⟩ :=
    odd_splice_params_exists hm_odd hm3 hM4 hM_even hr2 hrM
  dsimp only at hlap_and_wit
  rcases hlap_and_wit with ⟨hlap_lt, hwit_prop⟩
  let u := β y₀ - y₀
  have hu : u ≠ 0 := sub_ne_zero.mpr (hβ.apply_ne_self hy₀0)
  let z₂ := c₂ - z₁ - u
  let z₃ := y₀ - u - 2 * z₁ + c₂
  let c₃ := c₁ + 2 * c₂ + y₀ - 2 * u - 5 * z₁
  let kw : ℕ := if r < M - 1 then M - 1 else 2
  have hkw_lt : kw < M := by
    simp only [kw]
    split_ifs
    all_goals omega
  have hkw_ne0 : kw ≠ 0 := by
    simp only [kw]
    split_ifs
    all_goals omega
  have hkw_ne1 : kw ≠ 1 := by
    simp only [kw]
    split_ifs
    all_goals omega
  have hkw_ner : kw ≠ r := by
    simp only [kw]
    split_ifs
    all_goals omega
  let d₀ : ℕ → ZMod m := fun k ↦
    if k = 0 then c₂ else if k = 1 then c₁ else if k = r then c₃ else 0
  have hd₀_kw : d₀ kw = 0 := by
    simp [d₀, hkw_ne0, hkw_ne1, hkw_ner]
  let t_rem : ℕ := M - (kw + 1)
  let w : ZMod m :=
    if Even t_rem then δ - reflChainConst d₀ M else reflChainConst d₀ M - δ
  let d : ℕ → ZMod m := Function.update d₀ kw w
  have hd_M : reflChainConst d M = δ := by
    have hM_split : M = kw + 1 + t_rem := by omega
    have hupd := reflChainConst_update_add d₀ kw hd₀_kw w t_rem
    rw [← hM_split] at hupd
    rw [hupd]
    simp only [w]
    split_ifs
    · abel
    · abel
  have hd0 : d 0 = c₂ := by
    simp [d, d₀, hkw_ne0.symm]
  have hd1 : d 1 = c₁ := by
    simp [d, d₀, hkw_ne1.symm]
  have hdr : d r = c₃ := by
    have hr0 : r ≠ 0 := by omega
    have hr1 : r ≠ 1 := by omega
    simp [d, d₀, hkw_ner.symm, hr0, hr1]
  let γ : Q → Equiv.Perm (ZMod m) := fun q ↦
    if hq : q = 0 then β else negAddPerm (d (Nat.find (hsurj q hq)))
  have hγ0 : γ 0 = β := by simp [γ]
  have hγ_orb : ∀ k < M, γ ((α ^ k) q₂) = negAddPerm (d k) := by
    intro k hk
    have hne0 : (α ^ k) q₂ ≠ 0 := by
      induction k with
      | zero => exact hq₂0
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hα.apply_ne_zero (ih (by omega))
    simp only [γ, hne0, ↓reduceDIte]
    congr 2
    exact hinj _ k (Nat.find_spec (hsurj _ hne0)).1 hk (Nat.find_spec (hsurj _ hne0)).2
  have hγ_q₂ : γ q₂ = negAddPerm c₂ := by
    have h := hγ_orb 0 (by omega)
    simpa [hd0] using h
  have hγ_q₁ : γ q₁ = negAddPerm c₁ := by
    change γ ((α ^ 1) q₂) = _
    rw [hγ_orb 1 (by omega), hd1]
  have hγ_q₃ : γ q₃ = negAddPerm c₃ := by
    rw [← hr_eq, hγ_orb r hrM, hdr]
  have hγ_ortho : ∀ q : Q, IsAddOrtho (γ q) := by
    intro q
    by_cases hq : q = 0
    · rw [hq, hγ0]
      exact hβ.2.1
    · simp only [γ, hq, ↓reduceDIte]
      exact isAddOrtho_negAddPerm_zmod hm_odd hm3 _
  have hchain_eq : ∀ k ≤ M, fiberProdChain α γ q₂ k = reflIndexChain d k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [fiberProdChain_succ, reflIndexChain, ih (by omega), hγ_orb n (by omega)]
  let Φ₀ := bundlePerm α γ
  have hΦ₀_ortho : IsAddOrtho Φ₀ := isAddOrtho_bundlePerm hα.2.1 hγ_ortho
  have hΦ₀_lap : ∀ (t : ℕ) (s : ZMod m),
      (Φ₀ ^ (t * M)) (q₂, s) = (q₂, s + (t : ZMod m) * δ) := by
    intro t s
    induction t with
    | zero => simp
    | succ n ih =>
      have hsplit : (n + 1) * M = M + n * M := by ring
      rw [hsplit, pow_add, Equiv.Perm.mul_apply, ih, bundlePerm_pow_apply, hwrap,
        hchain_eq M (le_refl M), reflIndexChain_apply, hd_M]
      simp only [hM_even, ↓reduceIte]
      ext
      · rfl
      · push_cast
        ring
  have hΦ₀_zero_pow : ∀ (k : ℕ) (y : ZMod m), (Φ₀ ^ k) (0, y) = (0, (β ^ k) y) := by
    intro k y
    induction k generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, bundlePerm_apply, hα.1, hγ0,
        pow_succ', Equiv.Perm.mul_apply]
  let p₀ : Q × ZMod m := (0, y₀)
  let p₁ : Q × ZMod m := (q₁, z₁)
  let p₂ : Q × ZMod m := (q₂, z₂)
  let p₃ : Q × ZMod m := (q₃, z₃)
  let s₁ : ZMod m := c₂ - z₁
  have hp₁_from_s₁ : Φ₀ (q₂, s₁) = p₁ := by
    change (α q₂, γ q₂ s₁) = (q₁, z₁)
    rw [hγ_q₂, negAddPerm_apply]
    ext
    · rfl
    · dsimp only [s₁]
      abel
  have hp₁_pow_s₁ : ∀ k : ℕ, (Φ₀ ^ k) p₁ = (Φ₀ ^ (k + 1)) (q₂, s₁) := by
    intro k
    rw [pow_succ, Equiv.Perm.mul_apply, hp₁_from_s₁]
  let L : ℕ := M * m
  have hL_pos : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hs₁_wrap : (Φ₀ ^ L) (q₂, s₁) = (q₂, s₁) := by
    have hL_comm : L = m * M := Nat.mul_comm M m
    rw [hL_comm, hΦ₀_lap, ZMod.natCast_self, zero_mul, add_zero]
  have hp₁_wrap : (Φ₀ ^ L) p₁ = p₁ := by
    rw [← hp₁_from_s₁, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply,
      hs₁_wrap]
  have hδ_sq : δ * δ = 1 := by
    rcases hδ with rfl | rfl
    · ring
    · ring
  have hs₁_inj : ∀ a b : ℕ, a < L → b < L →
      (Φ₀ ^ a) (q₂, s₁) = (Φ₀ ^ b) (q₂, s₁) → a = b := by
    intro a b ha hb hab
    have ha_div : a = (a % M) + (a / M) * M := by rw [mul_comm, Nat.mod_add_div]
    have hb_div : b = (b % M) + (b / M) * M := by rw [mul_comm, Nat.mod_add_div]
    have hfa : ((Φ₀ ^ a) (q₂, s₁)).1 = (α ^ (a % M)) q₂ := by
      conv_lhs => rw [ha_div]
      rw [pow_add, Equiv.Perm.mul_apply, hΦ₀_lap, bundlePerm_pow_apply]
    have hfb : ((Φ₀ ^ b) (q₂, s₁)).1 = (α ^ (b % M)) q₂ := by
      conv_lhs => rw [hb_div]
      rw [pow_add, Equiv.Perm.mul_apply, hΦ₀_lap, bundlePerm_pow_apply]
    have hmod_eq : a % M = b % M :=
      hinj (a % M) (b % M) (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega))
        (hfa.symm.trans ((congrArg Prod.fst hab).trans hfb))
    have hsa : ((Φ₀ ^ a) (q₂, s₁)).2 =
        reflIndexChain d (a % M) (s₁ + ((a / M : ℕ) : ZMod m) * δ) := by
      conv_lhs => rw [ha_div]
      rw [pow_add, Equiv.Perm.mul_apply, hΦ₀_lap, bundlePerm_pow_apply,
        hchain_eq (a % M) (le_of_lt (Nat.mod_lt a (by omega)))]
    have hsb : ((Φ₀ ^ b) (q₂, s₁)).2 =
        reflIndexChain d (b % M) (s₁ + ((b / M : ℕ) : ZMod m) * δ) := by
      conv_lhs => rw [hb_div]
      rw [pow_add, Equiv.Perm.mul_apply, hΦ₀_lap, bundlePerm_pow_apply,
        hchain_eq (b % M) (le_of_lt (Nat.mod_lt b (by omega)))]
    have harg_eq : s₁ + ((a / M : ℕ) : ZMod m) * δ = s₁ + ((b / M : ℕ) : ZMod m) * δ := by
      have hval_eq := hsa.symm.trans ((congrArg Prod.snd hab).trans hsb)
      rw [hmod_eq] at hval_eq
      exact (reflIndexChain d (b % M)).injective hval_eq
    have hmul_eq : (((a / M : ℕ) : ZMod m) * δ) * δ = (((b / M : ℕ) : ZMod m) * δ) * δ :=
      congrArg (· * δ) (add_left_cancel harg_eq)
    rw [mul_assoc, mul_assoc, hδ_sq, mul_one, mul_one] at hmul_eq
    have hqa_lt : a / M < m := Nat.div_lt_of_lt_mul (by simpa [L, mul_comm] using ha)
    have hqb_lt : b / M < m := Nat.div_lt_of_lt_mul (by simpa [L, mul_comm] using hb)
    have hdiv_eq : a / M = b / M := by
      have hv := congrArg ZMod.val hmul_eq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hqa_lt,
        Nat.mod_eq_of_lt hqb_lt] at hv
      exact hv
    rw [ha_div, hb_div, hmod_eq, hdiv_eq]
  have hp₁_inj : ∀ a b : ℕ, a < L → b < L → (Φ₀ ^ a) p₁ = (Φ₀ ^ b) p₁ → a = b := by
    intro a b ha hb hab
    rw [hp₁_pow_s₁, hp₁_pow_s₁] at hab
    by_cases haL : a + 1 = L
    · by_cases hbL : b + 1 = L
      · omega
      · rw [haL, hs₁_wrap] at hab
        have h0 := hs₁_inj 0 (b + 1) hL_pos (by omega) (by simpa using hab)
        omega
    · by_cases hbL : b + 1 = L
      · rw [hbL, hs₁_wrap] at hab
        have h0 := hs₁_inj (a + 1) 0 (by omega) hL_pos (by simpa using hab)
        omega
      · have h1 := hs₁_inj (a + 1) (b + 1) (by omega) (by omega) hab
        omega
  have hcover : ∀ x : Q × ZMod m, x ≠ (0, 0) →
      Φ₀.SameCycle p₀ x ∨ ∃ i < L, (Φ₀ ^ i) p₁ = x := by
    intro ⟨q, y⟩ hne0
    by_cases hq0 : q = 0
    · subst hq0
      have hy0 : y ≠ 0 := fun hy ↦ hne0 (Prod.ext rfl hy)
      obtain ⟨k, hk⟩ := hβ.2.2 y₀ y hy₀0 hy0
      exact Or.inl ⟨(k : ℤ), by rw [zpow_natCast, hΦ₀_zero_pow, hk]⟩
    · obtain ⟨f, hfM, hfq⟩ := hsurj q hq0
      let s := (reflIndexChain d f)⁻¹ y
      let t := ((s - s₁) * δ).val
      have ht_lt : t < m := ZMod.val_lt _
      have hs_eq : s₁ + (t : ZMod m) * δ = s := by
        calc
          s₁ + (t : ZMod m) * δ = s₁ + ((s - s₁) * δ) * δ := by
            rw [ZMod.natCast_zmod_val]
          _ = s₁ + (s - s₁) * (δ * δ) := by ring
          _ = s := by
            rw [hδ_sq]
            ring
      have h_reach : (Φ₀ ^ (f + t * M)) (q₂, s₁) = (q, y) := by
        rw [pow_add, Equiv.Perm.mul_apply, hΦ₀_lap, hs_eq, bundlePerm_pow_apply, hfq,
          hchain_eq f (le_of_lt hfM)]
        dsimp only [s]
        rw [Equiv.Perm.inv_def, (reflIndexChain d f).apply_symm_apply]
      have hft_lt : f + t * M < L := by
        calc
          f + t * M < M + t * M := Nat.add_lt_add_right hfM _
          _ = (t + 1) * M := by ring
          _ ≤ m * M := Nat.mul_le_mul_right M ht_lt
          _ = L := Nat.mul_comm m M
      refine Or.inr ?_
      by_cases hft0 : f + t * M = 0
      · refine ⟨L - 1, by omega, ?_⟩
        rw [hp₁_pow_s₁, show L - 1 + 1 = L by omega, hs₁_wrap]
        rw [hft0] at h_reach
        exact h_reach
      · refine ⟨f + t * M - 1, by omega, ?_⟩
        rw [hp₁_pow_s₁, show f + t * M - 1 + 1 = f + t * M by omega]
        exact h_reach
  have hnot_p₀_p₁ : ¬ Φ₀.SameCycle p₀ p₁ := by
    intro hsc
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    rw [hΦ₀_zero_pow] at hk
    exact hq₁0 (congrArg Prod.fst hk).symm
  -- Compute exact step indices `i₂ < i₃ < L` of `p₂` and `p₃` from `p₁`:
  let t₂ : ℕ := (-u * δ).val - 1
  have huδ_ne0 : -u * δ ≠ 0 := by
    intro h0
    have h1 : (-u * δ) * δ = 0 := by rw [h0, zero_mul]
    rw [mul_assoc, hδ_sq, mul_one, neg_eq_zero] at h1
    exact hu h1
  have huδ_pos : 0 < (-u * δ).val :=
    Nat.pos_of_ne_zero fun h0 ↦ huδ_ne0 ((ZMod.val_eq_zero _).mp h0)
  let i₂ : ℕ := t₂ * M + (M - 1)
  have hi₂_pos : 0 < i₂ := by omega
  have hi₂_eq : (Φ₀ ^ i₂) p₁ = p₂ := by
    rw [hp₁_pow_s₁]
    have hstep : i₂ + 1 = (t₂ + 1) * M := by
      dsimp only [i₂]
      calc
        t₂ * M + (M - 1) + 1 = t₂ * M + (M - 1 + 1) := by omega
        _ = t₂ * M + M := by rw [show M - 1 + 1 = M by omega]
        _ = (t₂ + 1) * M := by ring
    rw [hstep, hΦ₀_lap]
    have ht₂_succ : ((t₂ + 1 : ℕ) : ZMod m) = -u * δ := by
      rw [show t₂ + 1 = (-u * δ).val by omega, ZMod.natCast_zmod_val]
    rw [ht₂_succ]
    ext
    · rfl
    · change s₁ + (-u * δ) * δ = z₂
      calc
        s₁ + (-u * δ) * δ = (c₂ - z₁) - u * (δ * δ) := by
          dsimp only [s₁]
          ring
        _ = z₂ := by
          rw [hδ_sq]
          dsimp only [z₂]
          ring
  let s₃ : ZMod m :=
    if r < M - 1 then
      (if Even r then (c₂ - c₁) + z₃ else (c₂ - c₁) - z₃)
    else c₃ - z₃ - δ
  have hs₃_step : reflIndexChain d r s₃ = z₃ := by
    by_cases hrlt : r < M - 1
    · have hd_mid : reflChainConst d r = if Even r then c₁ - c₂ else c₂ - c₁ := by
        let d_base : ℕ → ZMod m := fun k ↦ if k = 0 then c₂ else if k = 1 then c₁ else 0
        have hcongr : reflChainConst d r = reflChainConst d_base r :=
          reflChainConst_congr fun k hk ↦ by
            have hk_ne_kw : k ≠ kw := by
              simp only [kw, hrlt, ↓reduceIte]
              omega
            have hk_ne_r : k ≠ r := by omega
            simp [d, d₀, d_base, hk_ne_kw, hk_ne_r]
        rw [hcongr, reflChainConst_zero_mid d_base (fun k hk ↦ by
          have hk0 : k ≠ 0 := by omega
          have hk1 : k ≠ 1 := by omega
          simp [d_base, hk0, hk1]) r hr2]
        simp [d_base]
      rw [reflIndexChain_apply, hd_mid]
      simp only [s₃, hrlt, ↓reduceIte]
      by_cases hrev : Even r
      · simp only [hrev, ↓reduceIte]
        abel
      · simp only [hrev, ↓reduceIte]
        abel
    · have hr_eq_M1 : r = M - 1 := by omega
      have hM_step : reflChainConst d M = d (M - 1) - reflChainConst d (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega]
        rfl
      rw [hd_M, ← hr_eq_M1, hdr] at hM_step
      have hc_r : reflChainConst d r = c₃ - δ := by
        calc
          reflChainConst d r = c₃ - (c₃ - reflChainConst d r) := by abel
          _ = c₃ - δ := by rw [← hM_step]
      have hr_not_ev : ¬ Even r := by
        rw [hr_eq_M1]
        rw [Nat.even_iff] at hM_even ⊢
        omega
      rw [reflIndexChain_apply, hc_r]
      simp only [s₃, hrlt, hr_not_ev, ↓reduceIte]
      abel
  let t₃ : ℕ := ((s₃ - s₁) * δ).val
  have ht₃_lt : t₃ < m := ZMod.val_lt _
  let i₃ : ℕ := t₃ * M + (r - 1)
  have hi₂_lt_i₃ : i₂ < i₃ := by
    have ht_lt : t₂ < t₃ := hlap_lt
    calc
      i₂ = t₂ * M + (M - 1) := rfl
      _ < t₂ * M + M := by omega
      _ = (t₂ + 1) * M := by ring
      _ ≤ t₃ * M := Nat.mul_le_mul_right M ht_lt
      _ ≤ t₃ * M + (r - 1) := Nat.le_add_right _ _
  have hi₃_lt_L : i₃ < L := by
    calc
      i₃ = t₃ * M + (r - 1) := rfl
      _ < t₃ * M + M := by omega
      _ = (t₃ + 1) * M := by ring
      _ ≤ m * M := Nat.mul_le_mul_right M ht₃_lt
      _ = L := Nat.mul_comm m M
  have hi₃_eq : (Φ₀ ^ i₃) p₁ = p₃ := by
    rw [hp₁_pow_s₁]
    have hstep : i₃ + 1 = r + t₃ * M := by
      dsimp only [i₃]
      omega
    have hs₃_eq : s₁ + (t₃ : ZMod m) * δ = s₃ := by
      calc
        s₁ + (t₃ : ZMod m) * δ = s₁ + ((s₃ - s₁) * δ) * δ := by
          rw [ZMod.natCast_zmod_val]
        _ = s₁ + (s₃ - s₁) * (δ * δ) := by ring
        _ = s₃ := by
          rw [hδ_sq]
          ring
    rw [hstep, pow_add, Equiv.Perm.mul_apply, hΦ₀_lap, hs₃_eq, bundlePerm_pow_apply, hr_eq,
      hchain_eq r (le_of_lt hrM), hs₃_step]
  let Φ : Equiv.Perm (Q × ZMod m) := Φ₀ * fourCyclePerm p₀ p₁ p₂ p₃
  have hp₀_ne0 : p₀ ≠ (0, 0) := fun h ↦ hy₀0 (congrArg Prod.snd h)
  have hcyc : ∀ x y : Q × ZMod m, x ≠ (0, 0) → y ≠ (0, 0) → ∃ k : ℕ, (Φ ^ k) x = y := by
    have h2_eq : p₂ = (Φ₀ ^ i₂) p₁ := hi₂_eq.symm
    have h3_eq : p₃ = (Φ₀ ^ i₃) p₁ := hi₃_eq.symm
    rw [show Φ = Φ₀ * fourCyclePerm p₀ p₁ ((Φ₀ ^ i₂) p₁) ((Φ₀ ^ i₃) p₁) by
      rw [← h2_eq, ← h3_eq]]
    exact pow_eq_of_fourCycle_two_orbits hi₂_pos hi₂_lt_i₃ hi₃_lt_L hp₁_wrap hp₁_inj
      hnot_p₀_p₁ hcover
  have hp01 : p₀ ≠ p₁ := fun h ↦ hq₁0 (congrArg Prod.fst h).symm
  have hp02 : p₀ ≠ p₂ := fun h ↦ hq₂0 (congrArg Prod.fst h).symm
  have hp03 : p₀ ≠ p₃ := fun h ↦ hq₃0 (congrArg Prod.fst h).symm
  have hq₁2 : q₁ ≠ q₂ := hα.apply_ne_self hq₂0
  have hp12 : p₁ ≠ p₂ := fun h ↦ hq₁2 (congrArg Prod.fst h)
  have hp13 : p₁ ≠ p₃ := fun h ↦ hq₃1 (congrArg Prod.fst h).symm
  have hp23 : p₂ ≠ p₃ := fun h ↦ hq₃2 (congrArg Prod.fst h).symm
  have hΦ_00 : Φ (0, 0) = (0, 0) := by
    have hn0 : (0, (0 : ZMod m)) ≠ p₀ := hp₀_ne0.symm
    have hn1 : (0, (0 : ZMod m)) ≠ p₁ := fun h ↦ hq₁0 (congrArg Prod.fst h).symm
    have hn2 : (0, (0 : ZMod m)) ≠ p₂ := fun h ↦ hq₂0 (congrArg Prod.fst h).symm
    have hn3 : (0, (0 : ZMod m)) ≠ p₃ := fun h ↦ hq₃0 (congrArg Prod.fst h).symm
    simp [Φ, Φ₀, fourCyclePerm_apply_outside hn0 hn1 hn2 hn3, hα.1, hγ0, hβ.1]
  have hΦ_p0 : Φ p₀ = Φ₀ p₁ := by
    simp [Φ, fourCyclePerm_apply_zero hp01 hp02 hp03]
  have hΦ_p1 : Φ p₁ = Φ₀ p₂ := by
    simp [Φ, fourCyclePerm_apply_one hp12 hp13 hp02.symm]
  have hΦ_p2 : Φ p₂ = Φ₀ p₃ := by
    simp [Φ, fourCyclePerm_apply_two hp23 hp03.symm hp13.symm]
  have hΦ_p3 : Φ p₃ = Φ₀ p₀ := by
    simp [Φ, fourCyclePerm_apply_three]
  let P_tup : Fin 4 → Q × ZMod m := ![p₀, p₁, p₂, p₃]
  -- The four forward differences under `Φ` permute those of `Φ₀` by the 4-cycle `(3 2 1 0)`:
  -- `0 ↦ 3` (`α q₁ = α q₃ - q₃`), `1 ↦ 0` (`0`), `2 ↦ 1` (`α q₁ - q₁`), `3 ↦ 2` (`-q₃`).
  let π_4 : Equiv.Perm (Fin 4) := fourCyclePerm 3 2 1 0
  have hΦ_ortho : IsAddOrtho Φ := by
    refine isAddOrtho_of_four_perm hΦ₀_ortho P_tup ?_ π_4 ?_
    · intro x hx
      have hx0 : x ≠ p₀ := by simpa [P_tup] using hx 0
      have hx1 : x ≠ p₁ := by simpa [P_tup] using hx 1
      have hx2 : x ≠ p₂ := by simpa [P_tup] using hx 2
      have hx3 : x ≠ p₃ := by simpa [P_tup] using hx 3
      simp [Φ, fourCyclePerm_apply_outside hx0 hx1 hx2 hx3]
    · intro i
      fin_cases i
      · change Φ (P_tup 0) - P_tup 0 = Φ₀ (P_tup (π_4 0)) - P_tup (π_4 0)
        have hπ : π_4 0 = 3 := by decide
        rw [hπ]
        change Φ p₀ - p₀ = Φ₀ p₃ - p₃
        rw [hΦ_p0]
        ext
        · simp only [Prod.fst_sub, Φ₀, bundlePerm_apply, p₀, p₁, p₃, q₁, q₃, sub_zero, heq_sp]
        · simp only [Prod.snd_sub, Φ₀, bundlePerm_apply, p₀, p₁, p₃, hγ_q₁, hγ_q₃,
            negAddPerm_apply, c₃, z₃, u]
          ring
      · change Φ (P_tup 1) - P_tup 1 = Φ₀ (P_tup (π_4 1)) - P_tup (π_4 1)
        have hπ : π_4 1 = 0 := by decide
        rw [hπ]
        change Φ p₁ - p₁ = Φ₀ p₀ - p₀
        rw [hΦ_p1]
        ext
        · simp only [Prod.fst_sub, Φ₀, bundlePerm_apply, p₀, p₁, p₂, q₁, hα.1, sub_self]
        · simp only [Prod.snd_sub, Φ₀, bundlePerm_apply, p₀, p₁, p₂, hγ_q₂, hγ0,
            negAddPerm_apply, z₂, u]
          ring
      · change Φ (P_tup 2) - P_tup 2 = Φ₀ (P_tup (π_4 2)) - P_tup (π_4 2)
        have hπ : π_4 2 = 1 := by decide
        rw [hπ]
        change Φ p₂ - p₂ = Φ₀ p₁ - p₁
        rw [hΦ_p2]
        ext
        · simp only [Prod.fst_sub, Φ₀, bundlePerm_apply, p₁, p₂, p₃, q₁, q₃]
          have h_a3 : α q₃ = α q₁ + (q₂ - q₁) := eq_add_of_sub_eq heq_sp.symm
          rw [h_a3]
          abel
        · simp only [Prod.snd_sub, Φ₀, bundlePerm_apply, p₁, p₂, p₃, hγ_q₃, hγ_q₁,
            negAddPerm_apply, c₃, z₃, z₂, u]
          ring
      · change Φ (P_tup 3) - P_tup 3 = Φ₀ (P_tup (π_4 3)) - P_tup (π_4 3)
        have hπ : π_4 3 = 2 := by decide
        rw [hπ]
        change Φ p₃ - p₃ = Φ₀ p₂ - p₂
        rw [hΦ_p3]
        ext
        · simp only [Prod.fst_sub, Φ₀, bundlePerm_apply, p₀, p₂, p₃, q₁, q₃, hα.1]
          abel
        · simp only [Prod.snd_sub, Φ₀, bundlePerm_apply, p₀, p₂, p₃, hγ0, hγ_q₂,
            negAddPerm_apply, z₃, z₂, u]
          ring
  have hΦ_rot : IsAddRotationalOrtho Φ := ⟨hΦ_00, hΦ_ortho, hcyc⟩
  -- Finally, verify `HasOddFourSplice Φ`:
  cases witOnQ2
  · simp only [Bool.false_eq_true, ↓reduceIte] at hwit_prop
    rcases hwit_prop with ⟨hb₂0, hb₁0, hb₃0, hb₃1, hbsp, hy₀_b₂, hy₀_b₁, hy₀_b₃⟩
    have hout0 : ∀ y : ZMod m, y ≠ y₀ → Φ (0, y) = (0, β y) := by
      intro y hy
      have hn0 : (0, y) ≠ p₀ := fun h ↦ hy (congrArg Prod.snd h)
      have hn1 : (0, y) ≠ p₁ := fun h ↦ hq₁0 (congrArg Prod.fst h).symm
      have hn2 : (0, y) ≠ p₂ := fun h ↦ hq₂0 (congrArg Prod.fst h).symm
      have hn3 : (0, y) ≠ p₃ := fun h ↦ hq₃0 (congrArg Prod.fst h).symm
      simp [Φ, Φ₀, fourCyclePerm_apply_outside hn0 hn1 hn2 hn3, hα.1, hγ0]
    have hΦ_b₂ : Φ (0, v_wit) = (0, β v_wit) := hout0 v_wit hy₀_b₂.symm
    have hΦ_b₁ : Φ (0, β v_wit) = (0, β (β v_wit)) := hout0 (β v_wit) hy₀_b₁.symm
    have hΦ_b₃ : Φ (0, v_wit - β v_wit) = (0, β (v_wit - β v_wit)) :=
      hout0 (v_wit - β v_wit) hy₀_b₃.symm
    refine ⟨Φ, hΦ_rot, (0, v_wit),
      fun h ↦ hb₂0 (congrArg Prod.snd h),
      by
        rw [hΦ_b₂]
        exact fun h ↦ hb₁0 (congrArg Prod.snd h),
      by
        rw [hΦ_b₂]
        exact fun h ↦ hb₃0 (congrArg Prod.snd h),
      by
        rw [hΦ_b₂]
        exact fun h ↦ hb₃1 (congrArg Prod.snd h),
      ?_⟩
    have hsub0 : ((0 : Q), v_wit) - (0, β v_wit) = (0, v_wit - β v_wit) := by
      ext
      · simp
      · rfl
    rw [hΦ_b₂, hΦ_b₁, hsub0, hΦ_b₃]
    ext
    · simp
    · exact hbsp
  · rcases hwit_prop with ⟨hv_ne_z₂, hv₁_ne_z₁, hv₃_ne_z₃, hrel_v⟩
    have hΦ_w₂ : Φ (q₂, v_wit) = (q₁, c₂ - v_wit) := by
      have hn0 : (q₂, v_wit) ≠ p₀ := fun h ↦ hq₂0 (congrArg Prod.fst h)
      have hn1 : (q₂, v_wit) ≠ p₁ := fun h ↦ hq₁2 (congrArg Prod.fst h).symm
      have hn2 : (q₂, v_wit) ≠ p₂ := fun h ↦ hv_ne_z₂ (congrArg Prod.snd h)
      have hn3 : (q₂, v_wit) ≠ p₃ := fun h ↦ hq₃2 (congrArg Prod.fst h).symm
      simp [Φ, Φ₀, fourCyclePerm_apply_outside hn0 hn1 hn2 hn3, hγ_q₂, q₁]
    have hΦ_w₁ : Φ (q₁, c₂ - v_wit) = (α q₁, c₁ - (c₂ - v_wit)) := by
      have hn0 : (q₁, c₂ - v_wit) ≠ p₀ := fun h ↦ hq₁0 (congrArg Prod.fst h)
      have hn1 : (q₁, c₂ - v_wit) ≠ p₁ := fun h ↦ hv₁_ne_z₁ (congrArg Prod.snd h)
      have hn2 : (q₁, c₂ - v_wit) ≠ p₂ := fun h ↦ hq₁2 (congrArg Prod.fst h)
      have hn3 : (q₁, c₂ - v_wit) ≠ p₃ := fun h ↦ hq₃1 (congrArg Prod.fst h).symm
      simp [Φ, Φ₀, fourCyclePerm_apply_outside hn0 hn1 hn2 hn3, hγ_q₁]
    have hsub_w : (q₂, v_wit) - (q₁, c₂ - v_wit) = (q₃, 2 * v_wit - c₂) := by
      ext
      · rfl
      · simp only [Prod.snd_sub]
        ring
    have hΦ_w₃ : Φ (q₃, 2 * v_wit - c₂) = (α q₃, c₃ - (2 * v_wit - c₂)) := by
      have hn0 : (q₃, 2 * v_wit - c₂) ≠ p₀ := fun h ↦ hq₃0 (congrArg Prod.fst h)
      have hn1 : (q₃, 2 * v_wit - c₂) ≠ p₁ := fun h ↦ hq₃1 (congrArg Prod.fst h)
      have hn2 : (q₃, 2 * v_wit - c₂) ≠ p₂ := fun h ↦ hq₃2 (congrArg Prod.fst h)
      have hn3 : (q₃, 2 * v_wit - c₂) ≠ p₃ := fun h ↦ hv₃_ne_z₃ (congrArg Prod.snd h)
      simp [Φ, Φ₀, fourCyclePerm_apply_outside hn0 hn1 hn2 hn3, hγ_q₃]
    refine ⟨Φ, hΦ_rot, (q₂, v_wit),
      fun h ↦ hq₂0 (congrArg Prod.fst h),
      by
        rw [hΦ_w₂]
        exact fun h ↦ hq₁0 (congrArg Prod.fst h),
      by
        rw [hΦ_w₂, hsub_w]
        exact fun h ↦ hq₃0 (congrArg Prod.fst h),
      by
        rw [hΦ_w₂, hsub_w]
        exact fun h ↦ hq₃1 (congrArg Prod.fst h),
      ?_⟩
    rw [hΦ_w₂, hΦ_w₁, hsub_w, hΦ_w₃]
    ext
    · exact heq_sp
    · exact hrel_v

end OddFourSpliceLift

section OddAbelianAssembly

private theorem predIdx_lt_left {t : ℕ} {i j : Fin (t + 1)} (hlt : j.1 < i.1) : j.1 < t := by
  have _hi := i.2
  omega

private theorem predIdx_lt_right {t : ℕ} {i j : Fin (t + 1)} (h : j ≠ i) (hnlt : ¬ j.1 < i.1) :
    j.1 - 1 < t := by
  have _hj := j.2
  have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne h
  omega

private def predIdx {t : ℕ} (i j : Fin (t + 1)) (h : j ≠ i) : Fin t :=
  if hlt : j.1 < i.1 then ⟨j.1, predIdx_lt_left hlt⟩
  else ⟨j.1 - 1, predIdx_lt_right h hlt⟩

private theorem succAbove_predIdx {t : ℕ} (i j : Fin (t + 1)) (h : j ≠ i) :
    i.succAbove (predIdx i j h) = j := by
  ext
  have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne h
  simp only [Fin.succAbove, predIdx, Fin.lt_def]
  split_ifs
  all_goals dsimp only [Fin.val_succ, Fin.val_castSucc] at *
  all_goals omega

private def zmodCongrAddEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl (ZMod a)

private theorem zmodCongr_apply_pi {α : Type*} (m : α → ℕ) (f : ∀ a, ZMod (m a)) {a b : α}
    (h : a = b) : zmodCongrAddEquiv (congrArg m h) (f a) = f b := by
  subst h
  rfl

private def piSplitZModAddEquiv {t : ℕ} (m : Fin (t + 1) → ℕ) (i : Fin (t + 1)) :
    (∀ j : Fin (t + 1), ZMod (m j)) ≃+ ZMod (m i) × (∀ j : Fin t, ZMod (m (i.succAbove j))) where
  toFun f := (f i, fun j ↦ f (i.succAbove j))
  invFun p j :=
    if h : j = i then zmodCongrAddEquiv (congrArg m h.symm) p.1
    else zmodCongrAddEquiv (congrArg m (succAbove_predIdx i j h)) (p.2 (predIdx i j h))
  left_inv f := by
    funext j
    dsimp only
    by_cases h : j = i
    · simp only [h, ↓reduceDIte]
      exact zmodCongr_apply_pi m f h.symm
    · simp only [h, ↓reduceDIte]
      exact zmodCongr_apply_pi m f (succAbove_predIdx i j h)
  right_inv p := by
    rcases p with ⟨x, g⟩
    ext
    · simp [zmodCongrAddEquiv]
    · rename_i j
      dsimp only
      have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
      simp only [hne, ↓reduceDIte]
      have h_idx : ∀ (k : Fin t) (hk : i.succAbove k = i.succAbove j),
          zmodCongrAddEquiv (congrArg m hk) (g k) = g j := by
        intro k hk
        have hkj : k = j := Fin.succAbove_right_injective hk
        subst hkj
        rfl
      exact h_idx (predIdx i (i.succAbove j) hne) (succAbove_predIdx i (i.succAbove j) hne)
  map_add' _ _ := rfl

private theorem exists_oddFourSplice_pi_lift :
    ∀ (t : ℕ) {Q : Type*} [AddCommGroup Q] [Fintype Q]
      (_hcardQ : 5 ≤ Fintype.card Q) (_hoddQ : Odd (Fintype.card Q))
      {α : Equiv.Perm Q} (_hα : IsAddRotationalOrtho α) (_hsp : HasOddFourSplice α)
      {m : Fin t → ℕ} (_hm : ∀ j, Odd (m j) ∧ 3 ≤ m j),
      ∃ Φ : Equiv.Perm (Q × (∀ j : Fin t, ZMod (m j))),
        IsAddRotationalOrtho Φ ∧ HasOddFourSplice Φ
  | 0, Q, _, _, _, _, α, hα, hsp, m, _ => by
    let e : Q ≃+ Q × (∀ j : Fin 0, ZMod (m j)) :=
      { toFun := fun q ↦ (q, fun j ↦ Fin.elim0 j)
        invFun := fun p ↦ p.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun j ↦ Fin.elim0 j)
        map_add' := fun _ _ ↦ Prod.ext rfl (funext fun j ↦ Fin.elim0 j) }
    exact ⟨e.toEquiv.permCongr α, hα.map_addEquiv e, hsp.map_addEquiv e⟩
  | t + 1, Q, _, _, hcardQ, hoddQ, _, hα, hsp, m, hm => by
    have hm0 := hm 0
    have : NeZero (m 0) := ⟨by omega⟩
    obtain ⟨α₁, hα₁, hsp₁⟩ := exists_oddFourSplice_prod_zmod hcardQ hoddQ hα hsp hm0.1 hm0.2
    have hcard₁ : 5 ≤ Fintype.card (Q × ZMod (m 0)) := by
      rw [Fintype.card_prod, ZMod.card]
      calc
        5 ≤ 5 * 3 := by decide
        _ ≤ Fintype.card Q * m 0 := Nat.mul_le_mul hcardQ hm0.2
    have hodd₁ : Odd (Fintype.card (Q × ZMod (m 0))) := by
      rw [Fintype.card_prod, ZMod.card]
      exact Odd.mul hoddQ hm0.1
    obtain ⟨Φ', hΦ', hsp'⟩ :=
      exists_oddFourSplice_pi_lift t hcard₁ hodd₁ hα₁ hsp₁
        (m := fun j : Fin t ↦ m (Fin.succAbove 0 j)) (fun j ↦ hm _)
    let e_split := piSplitZModAddEquiv m 0
    let e_assoc : (Q × ZMod (m 0)) × (∀ j : Fin t, ZMod (m (Fin.succAbove 0 j))) ≃+
        Q × (∀ j : Fin (t + 1), ZMod (m j)) :=
      AddEquiv.prodAssoc.trans
        (AddEquiv.prodCongr (AddEquiv.refl Q) e_split.symm)
    exact ⟨e_assoc.toEquiv.permCongr Φ', hΦ'.map_addEquiv e_assoc, hsp'.map_addEquiv e_assoc⟩

/-- **Nontrivial Odd-Order Abelian R-Sequenceability Theorem**: every finite product
`∀ j : Fin s, ZMod (m j)` with `1 ≤ s` and odd factors `m j > 1` is additively R-sequenceable. -/
theorem isAddRSequenceable_pi_zmod_odd {s : ℕ} (hs : 1 ≤ s) {m : Fin s → ℕ}
    (hm : ∀ j : Fin s, Odd (m j) ∧ 1 < m j) :
    IsAddRSequenceable (∀ j : Fin s, ZMod (m j)) := by
  have hm3 : ∀ j : Fin s, Odd (m j) ∧ 3 ≤ m j := fun j ↦ by
    have hj := hm j
    refine ⟨hj.1, ?_⟩
    rw [Nat.odd_iff] at hj
    omega
  have : ∀ j : Fin s, NeZero (m j) := fun j ↦ ⟨by
    have hge := (hm3 j).2
    omega⟩
  have : Nontrivial (∀ j : Fin s, ZMod (m j)) := by
    let j₀ : Fin s := ⟨0, by omega⟩
    have : Fact (1 < m j₀) := ⟨(hm j₀).2⟩
    refine ⟨0, Function.update 0 j₀ 1, fun h ↦ ?_⟩
    have hj := congrFun h j₀
    simp at hj
  by_cases hex_other : ∃ j₀ : Fin s, m j₀ ≠ 3 ∧ m j₀ ≠ 7
  · obtain ⟨j₀, hj₀3, hj₀7⟩ := hex_other
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hj₀_odd : Odd (m j₀) := (hm3 j₀).1
    have hj₀5 : 5 ≤ m j₀ := by
      have := (hm3 j₀).2
      rw [Nat.odd_iff] at hj₀_odd
      omega
    obtain ⟨α₀, hα₀, hsp₀⟩ := exists_oddFourSplice_zmod_of_odd hj₀_odd hj₀5 hj₀7
    have hcard₀ : 5 ≤ Fintype.card (ZMod (m j₀)) := by rwa [ZMod.card]
    have hodd₀ : Odd (Fintype.card (ZMod (m j₀))) := by rwa [ZMod.card]
    obtain ⟨Φ, hΦ, _⟩ :=
      exists_oddFourSplice_pi_lift t hcard₀ hodd₀ hα₀ hsp₀
        (m := fun j : Fin t ↦ m (j₀.succAbove j)) (fun j ↦ hm3 _)
    let e := (piSplitZModAddEquiv m j₀).symm
    exact (hΦ.map_addEquiv e).isAddRSequenceable
  · have hall_37 : ∀ j : Fin s, m j = 3 ∨ m j = 7 := fun j ↦ by
      by_contra hnot
      exact hex_other ⟨j, fun h3 ↦ hnot (Or.inl h3), fun h7 ↦ hnot (Or.inr h7)⟩
    by_cases hall3 : ∀ j : Fin s, m j = 3
    · let e3 : (∀ j : Fin s, ZMod (m j)) ≃+ (Fin s → ZMod 3) :=
        { toFun := fun f j ↦ zmodCongrAddEquiv (hall3 j) (f j)
          invFun := fun g j ↦ (zmodCongrAddEquiv (hall3 j)).symm (g j)
          left_inv := fun f ↦ funext fun j ↦ (zmodCongrAddEquiv (hall3 j)).symm_apply_apply (f j)
          right_inv := fun g ↦ funext fun j ↦ (zmodCongrAddEquiv (hall3 j)).apply_symm_apply (g j)
          map_add' := fun f₁ f₂ ↦ funext fun j ↦ map_add (zmodCongrAddEquiv (hall3 j)) _ _ }
      have hcard3 : 3 ≤ 3 ^ s := by
        calc
          3 = 3 ^ 1 := rfl
          _ ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hs
      have hseq3 := isAddRSequenceable_pi_zmod_prime (by decide : Nat.Prime 3) hs hcard3
      have : Fact (1 < 3) := ⟨by decide⟩
      have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
      obtain ⟨φ, hφ⟩ := IsAddRSequenceable.exists_isAddRotationalOrtho hseq3
      exact (hφ.map_addEquiv e3.symm).isAddRSequenceable
    · by_cases hall7 : ∀ j : Fin s, m j = 7
      · let e7 : (∀ j : Fin s, ZMod (m j)) ≃+ (Fin s → ZMod 7) :=
          { toFun := fun f j ↦ zmodCongrAddEquiv (hall7 j) (f j)
            invFun := fun g j ↦ (zmodCongrAddEquiv (hall7 j)).symm (g j)
            left_inv := fun f ↦ funext fun j ↦ (zmodCongrAddEquiv (hall7 j)).symm_apply_apply (f j)
            right_inv := fun g ↦ funext fun j ↦ (zmodCongrAddEquiv (hall7 j)).apply_symm_apply (g j)
            map_add' := fun f₁ f₂ ↦ funext fun j ↦ map_add (zmodCongrAddEquiv (hall7 j)) _ _ }
        have hcard7 : 3 ≤ 7 ^ s := by
          calc
            3 ≤ 7 ^ 1 := by decide
            _ ≤ 7 ^ s := Nat.pow_le_pow_right (by decide) hs
        have hseq7 := isAddRSequenceable_pi_zmod_prime (by decide : Nat.Prime 7) hs hcard7
        have : Fact (1 < 7) := ⟨by decide⟩
        have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
        obtain ⟨φ, hφ⟩ := IsAddRSequenceable.exists_isAddRotationalOrtho hseq7
        exact (hφ.map_addEquiv e7.symm).isAddRSequenceable
      · push Not at hall3 hall7
        obtain ⟨k₇, hk₇_ne3⟩ := hall3
        obtain ⟨i₃, hi₃_ne7⟩ := hall7
        have hi₃ : m i₃ = 3 := (hall_37 i₃).resolve_right hi₃_ne7
        have hk₇ : m k₇ = 7 := (hall_37 k₇).resolve_left hk₇_ne3
        have hik_ne : k₇ ≠ i₃ := by
          intro h
          rw [h, hi₃] at hk₇
          omega
        have hs2 : 2 ≤ s := by
          by_contra hlt2
          have hs1 : s = 1 := by omega
          subst hs1
          exact hik_ne (Subsingleton.elim k₇ i₃)
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
        let e_first := piSplitZModAddEquiv m i₃
        let k' : Fin (t + 1) := predIdx i₃ k₇ hik_ne
        have hk'_eq : i₃.succAbove k' = k₇ := succAbove_predIdx i₃ k₇ hik_ne
        let e_second := piSplitZModAddEquiv (fun j : Fin (t + 1) ↦ m (i₃.succAbove j)) k'
        let e_21 : ZMod 21 ≃+ ZMod (m i₃) × ZMod (m (i₃.succAbove k')) :=
          ((ZMod.chineseRemainder (by decide : Nat.Coprime 3 7)).toAddEquiv).trans
            (AddEquiv.prodCongr (zmodCongrAddEquiv hi₃.symm)
              (zmodCongrAddEquiv (hk'_eq.symm ▸ hk₇).symm))
        obtain ⟨α₂₁, hα₂₁, hsp₂₁⟩ :=
          exists_oddFourSplice_zmod_of_odd (m := 21) ⟨10, rfl⟩ (by decide) (by decide)
        let α_pair := e_21.toEquiv.permCongr α₂₁
        have hα_pair : IsAddRotationalOrtho α_pair := hα₂₁.map_addEquiv e_21
        have hsp_pair : HasOddFourSplice α_pair := hsp₂₁.map_addEquiv e_21
        have hcard_pair : 5 ≤ Fintype.card (ZMod (m i₃) × ZMod (m (i₃.succAbove k'))) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, hi₃, hk'_eq, hk₇]
          decide
        have hodd_pair : Odd (Fintype.card (ZMod (m i₃) × ZMod (m (i₃.succAbove k')))) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, hi₃, hk'_eq, hk₇]
          exact ⟨10, rfl⟩
        obtain ⟨Φ, hΦ, _⟩ :=
          exists_oddFourSplice_pi_lift t hcard_pair hodd_pair hα_pair hsp_pair
            (m := fun j : Fin t ↦ m (i₃.succAbove (k'.succAbove j))) (fun j ↦ hm3 _)
        let e_total :
            (ZMod (m i₃) × ZMod (m (i₃.succAbove k'))) ×
              (∀ j : Fin t, ZMod (m (i₃.succAbove (k'.succAbove j)))) ≃+
            (∀ j : Fin (t + 2), ZMod (m j)) :=
          (AddEquiv.prodAssoc.trans
            (AddEquiv.prodCongr (AddEquiv.refl _) e_second.symm)).trans e_first.symm
        exact (hΦ.map_addEquiv e_total).isAddRSequenceable

end OddAbelianAssembly

end PaperLib.FriedlanderGordonMiller
