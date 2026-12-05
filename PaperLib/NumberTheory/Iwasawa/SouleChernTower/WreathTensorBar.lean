/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cyclic Wreath Products `H ≀ C_p` and the `p`-Fold Tensor Bar Complex `B_•(H)^{⊗ p}`

For a positive integer `p > 0`, a group `H`, and a commutative ring `k`, this module defines the
cyclic group `Cyc p = Multiplicative (ZMod p)` acting by shift on `Fin p`, the cyclic wreath
product `WreathCyc H p = (Fin p → H) ⋊ Cyc p`, the Koszul-signed cyclic shift action on the
`p`-fold tensor bar basis `TensorBarIdx H p m`, and the base chain complex
`tensorBarComplex k H p` (`B_•(H)^{⊗ p}`) in `Rep k (Fin p → H)`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar

/-! ### Section 1: Cyclic Group `Cyc p` and Wreath Product `WreathCyc H p` -/

section WreathGroup

/-- The multiplicative cyclic group of order `p`: `Multiplicative (ZMod p)`
(`\label{def:sct-wrc-group}`). -/
abbrev Cyc (p : ℕ) : Type := Multiplicative (ZMod p)

/-- Canonical generator `1 ∈ ZMod p` of `Cyc p` (`\label{def:sct-wrc-group}`). -/
@[expose] def cycGen (p : ℕ) : Cyc p := Multiplicative.ofAdd (1 : ZMod p)

theorem card_cyc (p : ℕ) [NeZero p] : Fintype.card (Cyc p) = p :=
  (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card p)

theorem cycGen_eq (p : ℕ) : cycGen p = Multiplicative.ofAdd (1 : ZMod p) := by rfl

/-- Left cyclic shift action of `Cyc p` on `Fin p`: `ofAdd t • i = (i + t) mod p`
(`\label{def:sct-wrc-group}`). -/
instance instMulActionCycFin (p : ℕ) [NeZero p] : MulAction (Cyc p) (Fin p) where
  smul c i := ⟨(i.val + (Multiplicative.toAdd c).val) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  one_smul i := Fin.ext <| by
    change (i.val + (0 : ZMod p).val) % p = i.val
    rw [ZMod.val_zero, add_zero, Nat.mod_eq_of_lt i.isLt]
  mul_smul c₁ c₂ i := Fin.ext <| by
    change (i.val + (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂).val) % p =
      ((i.val + (Multiplicative.toAdd c₂).val) % p + (Multiplicative.toAdd c₁).val) % p
    rw [ZMod.val_add, Nat.add_mod_mod, Nat.mod_add_mod, add_assoc,
      add_comm (Multiplicative.toAdd c₁).val, ← add_assoc]

theorem cyc_smul_val {p : ℕ} [NeZero p] (c : Cyc p) (i : Fin p) :
    (c • i).val = (i.val + (Multiplicative.toAdd c).val) % p := by rfl

theorem shiftIdxInv_val {p : ℕ} (hp : 0 < p) (i : Fin p) :
    (shiftIdxInv hp i).val = (i.val + 1) % p := by
  by_cases hi : i.val + 1 < p
  · rw [shiftIdxInv_lt hp hi, Nat.mod_eq_of_lt hi]
  · have heq : i = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
    subst heq
    rw [shiftIdxInv_last hp, Nat.sub_add_cancel hp, Nat.mod_self]

theorem shiftIdx_val {p : ℕ} (hp : 0 < p) (i : Fin p) :
    (shiftIdx hp i).val = (i.val + p - 1) % p := by
  by_cases hi : i.val = 0
  · have h0 : i = ⟨0, hp⟩ := Fin.ext hi
    subst h0
    rw [shiftIdx_zero hp, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp Nat.one_pos)]
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
    rw [shiftIdx_pos hp hpos]
    have h1 : i.val + p - 1 = (i.val - 1) + p := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

theorem cycGen_smul {p : ℕ} [NeZero p] (i : Fin p) :
    cycGen p • i = shiftIdxInv (NeZero.pos p) i := by
  ext
  rw [cyc_smul_val, cycGen_eq, toAdd_ofAdd, shiftIdxInv_val]
  have h1 : (1 : ZMod p).val = 1 % p := by simpa using ZMod.val_natCast (n := p) 1
  change (i.val + (1 : ZMod p).val) % p = (i.val + 1) % p
  rw [h1, Nat.add_mod_mod]

theorem cycGen_inv_smul {p : ℕ} [NeZero p] (i : Fin p) :
    (cycGen p)⁻¹ • i = shiftIdx (NeZero.pos p) i := by
  have h1 : cycGen p • ((cycGen p)⁻¹ • i) = cycGen p • shiftIdx (NeZero.pos p) i := by
    rw [smul_inv_smul, cycGen_smul, shiftIdxInv_inv]
  exact MulAction.injective (cycGen p) h1

theorem cycGen_pow_toAdd {p : ℕ} (n : ℕ) :
    Multiplicative.toAdd (cycGen p ^ n) = (n : ZMod p) := by
  induction n with
  | zero => simp [cycGen]
  | succ n ih =>
    rw [pow_succ, toAdd_mul, ih, cycGen_eq, toAdd_ofAdd, Nat.cast_succ]

theorem cycGen_mem_zpowers (p : ℕ) [NeZero p] (c : Cyc p) :
    c ∈ Subgroup.zpowers (cycGen p) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨((Multiplicative.toAdd c).val : ℤ), ?_⟩
  rw [zpow_natCast]
  apply Multiplicative.toAdd.injective
  rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]

theorem orderOf_cycGen (p : ℕ) [NeZero p] : orderOf (cycGen p) = p := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (cycGen_mem_zpowers p),
    Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

theorem natCard_cyc (p : ℕ) [NeZero p] : Nat.card (Cyc p) = p := by
  rw [← orderOf_eq_card_of_forall_mem_zpowers (cycGen_mem_zpowers p), orderOf_cycGen]

/-- The cyclic wreath product `H ≀ C_p = (Fin p → H) ⋊ Cyc p`
(`\label{def:sct-wrc-group}`). -/
abbrev WreathCyc (H : Type) [Group H] (p : ℕ) [NeZero p] : Type :=
  TauCeti.PermutationWreathProduct H (Cyc p) (Fin p)

/-- Base inclusion `H^p ↪ H ≀ C_p` (`\label{def:sct-wrc-group}`). -/
@[expose] def wreathBaseIncl (H : Type) [Group H] (p : ℕ) [NeZero p] :
    (Fin p → H) →* WreathCyc H p :=
  SemidirectProduct.inl

@[simp] theorem wreathBaseIncl_apply {H : Type} [Group H] {p : ℕ} [NeZero p] (f : Fin p → H) :
    wreathBaseIncl H p f = SemidirectProduct.inl f := by rfl

/-- Diagonal-cyclic inclusion `C_p × H ↪ H ≀ C_p` sending `(c, h)` to `(const h, c)`
(`\label{def:sct-wrc-group}`). -/
@[expose] def wreathDiagIncl (H : Type) [Group H] (p : ℕ) [NeZero p] :
    Cyc p × H →* WreathCyc H p where
  toFun ch := ⟨fun _ ↦ ch.2, ch.1⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext _; rfl
    · rfl
  map_mul' a b := by
    apply SemidirectProduct.ext
    · funext i
      rw [TauCeti.PermutationWreathProduct.mul_left]
      rfl
    · rfl

theorem wreathDiagIncl_left {H : Type} [Group H] {p : ℕ} [NeZero p]
    (c : Cyc p) (h : H) (i : Fin p) :
    (wreathDiagIncl H p (c, h)).left i = h := by rfl

theorem wreathDiagIncl_right {H : Type} [Group H] {p : ℕ} [NeZero p] (c : Cyc p) (h : H) :
    (wreathDiagIncl H p (c, h)).right = c := by rfl

@[simp] theorem wreathDiagIncl_apply {H : Type} [Group H] {p : ℕ} [NeZero p] (ch : Cyc p × H) :
    wreathDiagIncl H p ch = ⟨fun _ ↦ ch.2, ch.1⟩ := rfl

/-- Functorial wreath product map `H₁ ≀ C_p →* H₂ ≀ C_p` induced by `φ : H₁ →* H₂`
(`\label{def:sct-wrc-group}`). -/
@[expose] def wreathMap {H₁ H₂ : Type} [Group H₁] [Group H₂] (p : ℕ) [NeZero p] (φ : H₁ →* H₂) :
    WreathCyc H₁ p →* WreathCyc H₂ p :=
  SemidirectProduct.map (MonoidHom.piMap fun _ ↦ φ) (MonoidHom.id (Cyc p)) fun _ ↦ by
    ext _ _; rfl

@[simp] theorem wreathMap_left {H₁ H₂ : Type} [Group H₁] [Group H₂] {p : ℕ} [NeZero p]
    (φ : H₁ →* H₂) (w : WreathCyc H₁ p) (i : Fin p) :
    (wreathMap p φ w).left i = φ (w.left i) := rfl

@[simp] theorem wreathMap_right {H₁ H₂ : Type} [Group H₁] [Group H₂] {p : ℕ} [NeZero p]
    (φ : H₁ →* H₂) (w : WreathCyc H₁ p) :
    (wreathMap p φ w).right = w.right := rfl

theorem wreathMap_comp_baseIncl {H₁ H₂ : Type} [Group H₁] [Group H₂] {p : ℕ} [NeZero p]
    (φ : H₁ →* H₂) :
    (wreathMap p φ).comp (wreathBaseIncl H₁ p) =
      (wreathBaseIncl H₂ p).comp (MonoidHom.piMap fun _ ↦ φ) := by
  ext w i <;> rfl

theorem wreathMap_comp_diagIncl {H₁ H₂ : Type} [Group H₁] [Group H₂] {p : ℕ} [NeZero p]
    (φ : H₁ →* H₂) :
    (wreathMap p φ).comp (wreathDiagIncl H₁ p) =
      (wreathDiagIncl H₂ p).comp (MonoidHom.prodMap (MonoidHom.id (Cyc p)) φ) := by
  ext ch i <;> rfl

end WreathGroup

/-! ### Section 2: Tensor Bar Basis and Koszul-Signed Cyclic Shift Action -/

section TensorBasis

/-- Degree-`m` basis tuples for the `p`-fold tensor power `B_•(H)^{⊗ p}`: a multidegree
`a : Fin p → ℕ` summing to `m` together with inhomogeneous bar tuples `x i : Fin (a i) → H`
(`\label{def:sct-wrc-basis}`). -/
structure TensorBarIdx (H : Type) (p m : ℕ) : Type where
  /-- Multidegree vector assigning bar degree `deg i` to each tensor slot `i : Fin p`. -/
  deg : Fin p → ℕ
  sum_deg : ∑ i : Fin p, deg i = m
  /-- Inhomogeneous bar tuple of length `deg i` in each tensor slot `i : Fin p`. -/
  tuple : ∀ i : Fin p, Fin (deg i) → H

attribute [ext] TensorBarIdx

lemma TensorBarIdx.ext_iff' {H : Type} {p m : ℕ} (x y : TensorBarIdx H p m) :
    x = y ↔ x.deg = y.deg ∧ HEq x.tuple y.tuple := by
  cases x; cases y; simp [TensorBarIdx.mk.injEq]

/-- Basis index type for the degree-`d` free `k[H ≀ C_p]`-module `(W_• ⊗ B_•(H)^{⊗ p})_d`
(`\label{def:sct-wrc-basis}`). -/
abbrev WreathIdx (H : Type) (p d : ℕ) : Type :=
  Σ r : Fin (d + 1), TensorBarIdx H p (d - r.val)

/-- Empty degree-`0` tensor bar basis element `[]^{⊗ p}` (`\label{def:sct-wrc-basis}`). -/
@[expose] def emptyTensorBar (H : Type) (p : ℕ) : TensorBarIdx H p 0 where
  deg := fun _ ↦ 0
  sum_deg := by simp
  tuple := fun _ j ↦ Fin.elim0 j

@[simp] theorem emptyTensorBar_deg (H : Type) (p : ℕ) :
    (emptyTensorBar H p).deg = fun _ ↦ 0 := rfl

lemma eq_emptyTensorBar {H : Type} {p : ℕ} (x : TensorBarIdx H p 0) :
    x = emptyTensorBar H p := by
  have hdeg : x.deg = fun _ ↦ 0 := by
    funext i
    have hle : x.deg i ≤ ∑ j : Fin p, x.deg j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hs := x.sum_deg
    omega
  refine (TensorBarIdx.ext_iff' _ _).2 ⟨hdeg, ?_⟩
  cases x with
  | mk deg sum_deg tuple =>
    dsimp only at hdeg
    subst hdeg
    refine heq_of_eq <| funext fun _ ↦ funext fun j ↦ Fin.elim0 j

/-- Helper extracting `a.val = b.val` from `HEq a b` across equal `Fin` lengths. -/
theorem fin_heq_val {n m : ℕ} {a : Fin n} {b : Fin m} (hnm : n = m) (hab : HEq a b) :
    a.val = b.val := by
  subst hnm; cases hab; rfl

/-- Helper: `zSign (2 * m) = 1`. -/
theorem zSign_two_mul_eq_one (m : ℕ) : zSign (2 * m) = 1 := by
  rw [two_mul, zSign_add, zSign_mul_self]

/-- Helper: `zSign` depends only on parity. -/
theorem zSign_eq_of_mod_two {x y : ℕ} (h : x % 2 = y % 2) : zSign x = zSign y := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
  rcases Nat.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [← two_mul, ← two_mul, zSign_two_mul_eq_one, zSign_two_mul_eq_one]
  · omega
  · omega
  · rw [zSign_succ, zSign_succ, zSign_two_mul_eq_one, zSign_two_mul_eq_one]

/-- Prefix degree sum `∑_{j < i} a j` (`\label{def:sct-wrc-basis}`). -/
@[expose] def degPrefix {p : ℕ} (a : Fin p → ℕ) (i : Fin p) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), a j

theorem degPrefix_eq_sum {p : ℕ} (a : Fin p → ℕ) (i : Fin p) :
    degPrefix a i = ∑ j ∈ Finset.univ.filter (· < i), a j := rfl

@[simp] theorem degPrefix_const_zero {p : ℕ} (i : Fin p) :
    degPrefix (fun _ : Fin p ↦ 0) i = 0 := by simp [degPrefix]

lemma degPrefix_zero {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) :
    degPrefix a ⟨0, hp⟩ = 0 := by
  unfold degPrefix
  have hemp : Finset.univ.filter (· < (⟨0, hp⟩ : Fin p)) = ∅ := by
    ext j; simp [Fin.lt_def]
  rw [hemp, Finset.sum_empty]

lemma degPrefix_last_add {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) :
    a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ + degPrefix a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
      ∑ i : Fin p, a i := by
  unfold degPrefix
  let last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  have hj := j.isLt
  have hp1 : 1 ≤ p := hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
    Fin.lt_def, Fin.ext_iff, last]
  change j.val < p - 1 ↔ j.val ≠ p - 1
  omega

lemma degPrefix_update_of_le {p : ℕ} (a : Fin p → ℕ) {i j : Fin p} (hij : j ≤ i) (n : ℕ) :
    degPrefix (Function.update a i n) j = degPrefix a j := by
  unfold degPrefix
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlt : l < j := (Finset.mem_filter.1 hl).2
  exact Function.update_of_ne (lt_of_lt_of_le hlt hij).ne n a

lemma degPrefix_update_of_lt {p : ℕ} (a : Fin p → ℕ) {i j : Fin p} (hij : i < j) (n : ℕ) :
    degPrefix (Function.update a i n) j + a i = degPrefix a j + n := by
  unfold degPrefix
  have hi : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi, Function.update_self]
  have hrest :
      ∑ l ∈ (Finset.univ.filter (· < j)).erase i, Function.update a i n l =
        ∑ l ∈ (Finset.univ.filter (· < j)).erase i, a l :=
    Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.mem_erase.1 hl).1 n a
  rw [hrest]; omega

/-- Right cyclic shift on multidegrees: `i ↦ a (shiftIdx i)` (`\label{def:sct-wrc-basis}`). -/
@[expose] def shiftDeg {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) : Fin p → ℕ :=
  fun i ↦ a (shiftIdx hp i)

lemma sum_shiftDeg {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) :
    ∑ i : Fin p, shiftDeg hp a i = ∑ i : Fin p, a i :=
  Fintype.sum_equiv ⟨shiftIdx hp, shiftIdxInv hp, shiftIdxInv_inv hp, shiftIdx_inv hp⟩ _ _
    fun _ ↦ rfl

/-- Single right cyclic shift on `TensorBarIdx H p m` (`\label{def:sct-wrc-basis}`). -/
@[expose] def shiftBarIdx {H : Type} {p m : ℕ} (hp : 0 < p) (x : TensorBarIdx H p m) :
    TensorBarIdx H p m where
  deg := shiftDeg hp x.deg
  sum_deg := (sum_shiftDeg hp x.deg).trans x.sum_deg
  tuple := fun i ↦ x.tuple (shiftIdx hp i)

/-- Koszul sign of one cyclic right shift on multidegree `a` (`\label{def:sct-wrc-basis}`). -/
@[expose] def shiftDegSign {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) : ℤ :=
  zSign (a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ * degPrefix a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)

/-- `t`-fold right cyclic shift on multidegrees (`\label{def:sct-wrc-basis}`). -/
@[expose] def shiftDegPow {p : ℕ} (hp : 0 < p) : ℕ → (Fin p → ℕ) → (Fin p → ℕ)
  | 0, a => a
  | t + 1, a => shiftDeg hp (shiftDegPow hp t a)

/-- `t`-fold right cyclic shift on `TensorBarIdx H p m` (`\label{def:sct-wrc-basis}`). -/
@[expose] def shiftBarIdxPow {H : Type} {p m : ℕ} (hp : 0 < p) :
    ℕ → TensorBarIdx H p m → TensorBarIdx H p m
  | 0, x => x
  | t + 1, x => shiftBarIdx hp (shiftBarIdxPow hp t x)

/-- Accumulated Koszul sign of `t` cyclic right shifts on multidegree `a`
(`\label{def:sct-wrc-basis}`). -/
@[expose] def shiftDegSignPow {p : ℕ} (hp : 0 < p) : ℕ → (Fin p → ℕ) → ℤ
  | 0, _ => 1
  | t + 1, a => shiftDegSign hp (shiftDegPow hp t a) * shiftDegSignPow hp t a

@[simp] theorem shiftDeg_apply {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) (i : Fin p) :
    shiftDeg hp a i = a (shiftIdx hp i) := rfl

@[simp] theorem shiftBarIdx_deg {H : Type} {p m : ℕ} (hp : 0 < p) (x : TensorBarIdx H p m) :
    (shiftBarIdx hp x).deg = shiftDeg hp x.deg := rfl

@[simp] theorem shiftBarIdx_tuple {H : Type} {p m : ℕ} (hp : 0 < p) (x : TensorBarIdx H p m)
    (i : Fin p) : (shiftBarIdx hp x).tuple i = x.tuple (shiftIdx hp i) := rfl

theorem shiftDegSign_eq_zSign {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) :
    shiftDegSign hp a =
      zSign (a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ *
        degPrefix a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) :=
  rfl

@[simp] theorem shiftDegSign_const_zero {p : ℕ} (hp : 0 < p) :
    shiftDegSign hp (fun _ ↦ 0) = 1 := by simp [shiftDegSign, zSign_zero]

@[simp] theorem shiftDegPow_zero {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) :
    shiftDegPow hp 0 a = a := rfl

@[simp] theorem shiftDegPow_succ {p : ℕ} (hp : 0 < p) (t : ℕ) (a : Fin p → ℕ) :
    shiftDegPow hp (t + 1) a = shiftDeg hp (shiftDegPow hp t a) := rfl

@[simp] theorem shiftBarIdxPow_zero {H : Type} {p m : ℕ} (hp : 0 < p) (x : TensorBarIdx H p m) :
    shiftBarIdxPow hp 0 x = x := rfl

@[simp] theorem shiftBarIdxPow_succ {H : Type} {p m : ℕ} (hp : 0 < p) (t : ℕ)
    (x : TensorBarIdx H p m) :
    shiftBarIdxPow hp (t + 1) x = shiftBarIdx hp (shiftBarIdxPow hp t x) := rfl

@[simp] theorem shiftDegSignPow_zero {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) :
    shiftDegSignPow hp 0 a = 1 := rfl

@[simp] theorem shiftDegSignPow_succ {p : ℕ} (hp : 0 < p) (t : ℕ) (a : Fin p → ℕ) :
    shiftDegSignPow hp (t + 1) a =
      shiftDegSign hp (shiftDegPow hp t a) * shiftDegSignPow hp t a := rfl

lemma shiftBarIdxPow_deg {H : Type} {p m : ℕ} (hp : 0 < p) (t : ℕ) (x : TensorBarIdx H p m) :
    (shiftBarIdxPow hp t x).deg = shiftDegPow hp t x.deg := by
  induction t with
  | zero => rfl
  | succ t ih => simp [shiftBarIdxPow, shiftDegPow, shiftBarIdx, ih]

lemma shiftDegPow_add {p : ℕ} (hp : 0 < p) (t₁ t₂ : ℕ) (a : Fin p → ℕ) :
    shiftDegPow hp (t₁ + t₂) a = shiftDegPow hp t₁ (shiftDegPow hp t₂ a) := by
  induction t₁ with
  | zero => simp [shiftDegPow]
  | succ t₁ ih =>
    rw [Nat.succ_add, shiftDegPow, ih, shiftDegPow]

lemma shiftBarIdxPow_add {H : Type} {p m : ℕ} (hp : 0 < p) (t₁ t₂ : ℕ)
    (x : TensorBarIdx H p m) :
    shiftBarIdxPow hp (t₁ + t₂) x = shiftBarIdxPow hp t₁ (shiftBarIdxPow hp t₂ x) := by
  induction t₁ with
  | zero => simp [shiftBarIdxPow]
  | succ t₁ ih =>
    rw [Nat.succ_add, shiftBarIdxPow, ih, shiftBarIdxPow]

lemma shiftDegSignPow_add {p : ℕ} (hp : 0 < p) (t₁ t₂ : ℕ) (a : Fin p → ℕ) :
    shiftDegSignPow hp (t₁ + t₂) a =
      shiftDegSignPow hp t₁ (shiftDegPow hp t₂ a) * shiftDegSignPow hp t₂ a := by
  induction t₁ with
  | zero => simp [shiftDegSignPow]
  | succ t₁ ih =>
    rw [Nat.succ_add, shiftDegSignPow, ih, shiftDegPow_add, shiftDegSignPow, mul_assoc]

lemma shiftIdx_pow_apply {p : ℕ} (hp : 0 < p) (t : ℕ) (i : Fin p) :
    ((shiftIdx hp)^[t] i).val = (i.val + t * (p - 1)) % p := by
  induction t generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, shiftIdx_val]
    have h1 : (i.val + p - 1) % p + t * (p - 1) ≡ (i.val + p - 1) + t * (p - 1) [MOD p] :=
      (Nat.mod_modEq _ _).add_right _
    have h2 : (i.val + p - 1) + t * (p - 1) = i.val + (t + 1) * (p - 1) := by
      have hp1 : 1 ≤ p := hp
      have hip : 1 ≤ i.val + p := by omega
      zify [hp1, hip]; ring
    rw [← h2]; exact h1

lemma shiftDegPow_apply {p : ℕ} (hp : 0 < p) (t : ℕ) (a : Fin p → ℕ) (i : Fin p) :
    shiftDegPow hp t a i = a ((shiftIdx hp)^[t] i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [shiftDegPow, shiftDeg, ih, ← Function.iterate_succ_apply]

lemma shiftBarIdxPow_tuple {H : Type} {p m : ℕ} (hp : 0 < p) (t : ℕ) (x : TensorBarIdx H p m)
    (i : Fin p) :
    HEq ((shiftBarIdxPow hp t x).tuple i) (x.tuple ((shiftIdx hp)^[t] i)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change HEq ((shiftBarIdxPow hp t x).tuple (shiftIdx hp i)) (x.tuple ((shiftIdx hp)^[t + 1] i))
    rw [Function.iterate_succ_apply]
    exact ih (shiftIdx hp i)

lemma shiftIdx_pow_p {p : ℕ} (hp : 0 < p) (i : Fin p) :
    (shiftIdx hp)^[p] i = i := by
  ext
  rw [shiftIdx_pow_apply hp p i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

lemma shiftDegPow_p {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) :
    shiftDegPow hp p a = a := by
  funext i; rw [shiftDegPow_apply, shiftIdx_pow_p]

lemma shiftBarIdxPow_p {H : Type} {p m : ℕ} (hp : 0 < p) (x : TensorBarIdx H p m) :
    shiftBarIdxPow hp p x = x := by
  refine (TensorBarIdx.ext_iff' _ _).2 ⟨?_, ?_⟩
  · rw [shiftBarIdxPow_deg, shiftDegPow_p]
  · refine Function.hfunext rfl fun i j hij ↦ ?_
    obtain rfl : i = j := eq_of_heq hij
    have h := shiftBarIdxPow_tuple hp p x i
    rwa [shiftIdx_pow_p] at h

lemma shiftDegSignPow_p {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) :
    shiftDegSignPow hp p a = 1 := by
  set S := ∑ j : Fin p, a j
  have hstep (t : ℕ) :
      shiftDegSign hp (shiftDegPow hp t a) =
        zSign (shiftDegPow hp t a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ *
          (S - shiftDegPow hp t a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)) := by
    unfold shiftDegSign
    have hsum : ∑ i : Fin p, shiftDegPow hp t a i = S := by
      induction t with
      | zero => rfl
      | succ t ih => rw [shiftDegPow, sum_shiftDeg, ih]
    have hadd := degPrefix_last_add hp (shiftDegPow hp t a)
    rw [hsum] at hadd
    congr 2; omega
  have hprod : ∀ n : ℕ, shiftDegSignPow hp n a =
      zSign (∑ t ∈ Finset.range n,
        shiftDegPow hp t a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ *
          (S - shiftDegPow hp t a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)) := by
    intro n; induction n with
    | zero => simp [shiftDegSignPow, zSign_zero]
    | succ n ih =>
      rw [shiftDegSignPow, hstep, ih, ← zSign_add, Finset.sum_range_succ, add_comm]
  rw [hprod p]
  have hbij : ∑ t ∈ Finset.range p,
        shiftDegPow hp t a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ *
          (S - shiftDegPow hp t a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) =
      ∑ i : Fin p, a i * (S - a i) := by
    refine Finset.sum_nbij'
      (fun t ↦ (shiftIdx hp)^[t] ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)
      (fun i ↦ p - 1 - i.val)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ Finset.mem_range.2 (by omega))
      (fun t ht ↦ ?_)
      (fun i _ ↦ ?_)
      (fun t _ ↦ by rw [shiftDegPow_apply])
    · have htlt : t < p := Finset.mem_range.1 ht
      rw [shiftIdx_pow_apply]
      have hmod : (p - 1 + t * (p - 1)) % p = p - 1 - t := by
        have h1 : p - 1 + t * (p - 1) + t * p = t * p + (p - 1 - t) + t * p := by
          have : 1 ≤ p := hp; zify [this, show t ≤ p - 1 by omega]; ring
        have h2 : p - 1 + t * (p - 1) = (p - 1 - t) + t * p := by omega
        rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · ext; rw [shiftIdx_pow_apply]
      have h1 : p - 1 + (p - 1 - i.val) * (p - 1) = i.val + (p - 1 - i.val) * p := by
        have hp1 : 1 ≤ p := hp
        have hi : i.val ≤ p - 1 := by have := i.isLt; omega
        zify [hp1, hi]; ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  rw [hbij]
  have hev : Even (∑ i : Fin p, a i * (S - a i)) := by
    have hsum_eq : ∑ i : Fin p, a i * (S - a i) + ∑ i : Fin p, a i * a i = S * S := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin p, a i * (S - a i) + a i * a i = a i * S := fun i ↦ by
        have hle : a i ≤ S := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      simp_rw [h1, ← Finset.sum_mul]
      rfl
    have hsq : ∀ n : ℕ, (n * n) % 2 = n % 2 := fun n ↦ by
      rw [Nat.mul_mod]
      have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h2 with h | h <;> simp [h]
    have hpar : (∑ i : Fin p, a i * a i) % 2 = S % 2 := by
      have hrec : ∀ s : Finset (Fin p), (∑ i ∈ s, a i * a i) % 2 = (∑ i ∈ s, a i) % 2 := by
        classical
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, Nat.add_mod, hsq, ih, ← Nat.add_mod]
      exact hrec Finset.univ
    have hS2 : (S * S) % 2 = S % 2 := hsq S
    rw [Nat.even_iff]; omega
  rcases hev with ⟨m, hm⟩
  rw [hm, ← two_mul, zSign_two_mul_eq_one]

lemma shiftDegPow_mod {p : ℕ} (hp : 0 < p) (t : ℕ) (a : Fin p → ℕ) :
    shiftDegPow hp (t % p) a = shiftDegPow hp t a := by
  have hmul : ∀ q : ℕ, shiftDegPow hp (q * p) a = a := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, shiftDegPow_add, shiftDegPow_p, ih]
  conv_rhs => rw [← Nat.mod_add_div t p, mul_comm p, shiftDegPow_add, hmul]

lemma shiftBarIdxPow_mod {H : Type} {p m : ℕ} (hp : 0 < p) (t : ℕ) (x : TensorBarIdx H p m) :
    shiftBarIdxPow hp (t % p) x = shiftBarIdxPow hp t x := by
  have hmul : ∀ q : ℕ, shiftBarIdxPow hp (q * p) x = x := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, shiftBarIdxPow_add, shiftBarIdxPow_p, ih]
  conv_rhs => rw [← Nat.mod_add_div t p, mul_comm p, shiftBarIdxPow_add, hmul]

lemma shiftDegSignPow_mod {p : ℕ} (hp : 0 < p) (t : ℕ) (a : Fin p → ℕ) :
    shiftDegSignPow hp (t % p) a = shiftDegSignPow hp t a := by
  have hmul : ∀ q : ℕ, shiftDegSignPow hp (q * p) a = 1 := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, shiftDegSignPow_add, shiftDegPow_p, ih, shiftDegSignPow_p, one_mul]
  have hdmul : ∀ q : ℕ, shiftDegPow hp (q * p) a = a := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, shiftDegPow_add, shiftDegPow_p, ih]
  conv_rhs => rw [← Nat.mod_add_div t p, mul_comm p, shiftDegSignPow_add, hdmul, hmul, mul_one]

/-- Cyclic group action `c • x` on `TensorBarIdx H p m` (`\label{def:sct-wrc-basis}`). -/
@[expose] def cycActBar {H : Type} {p m : ℕ} [NeZero p] (c : Cyc p) (x : TensorBarIdx H p m) :
    TensorBarIdx H p m :=
  shiftBarIdxPow (NeZero.pos p) (Multiplicative.toAdd c).val x

/-- Koszul sign of `c : Cyc p` acting on multidegree `a` (`\label{def:sct-wrc-basis}`). -/
@[expose] def cycActSign {p : ℕ} [NeZero p] (c : Cyc p) (a : Fin p → ℕ) : ℤ :=
  shiftDegSignPow (NeZero.pos p) (Multiplicative.toAdd c).val a

lemma cycActBar_one {H : Type} {p m : ℕ} [NeZero p] (x : TensorBarIdx H p m) :
    cycActBar (1 : Cyc p) x = x := by
  simp [cycActBar]

lemma cycActSign_one {p : ℕ} [NeZero p] (a : Fin p → ℕ) :
    cycActSign (1 : Cyc p) a = 1 := by
  simp [cycActSign]

lemma cycActBar_mul {H : Type} {p m : ℕ} [NeZero p] (c₁ c₂ : Cyc p) (x : TensorBarIdx H p m) :
    cycActBar (c₁ * c₂) x = cycActBar c₁ (cycActBar c₂ x) := by
  simp only [cycActBar, toAdd_mul, ZMod.val_add]
  rw [shiftBarIdxPow_mod, shiftBarIdxPow_add]

lemma cycActSign_mul {p : ℕ} [NeZero p] (c₁ c₂ : Cyc p) (a : Fin p → ℕ) :
    cycActSign (c₁ * c₂) a =
      cycActSign c₁ (shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c₂).val a) *
        cycActSign c₂ a := by
  simp only [cycActSign, toAdd_mul, ZMod.val_add]
  rw [shiftDegSignPow_mod, shiftDegSignPow_add]

lemma cycActSign_mul_inv {p : ℕ} [NeZero p] (c : Cyc p) (a : Fin p → ℕ) :
    cycActSign c (shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c⁻¹).val a) *
      cycActSign c⁻¹ a = 1 := by
  rw [← cycActSign_mul, mul_inv_cancel, cycActSign_one]

lemma cycActBar_deg {H : Type} {p m : ℕ} [NeZero p] (c : Cyc p) (x : TensorBarIdx H p m) :
    (cycActBar c x).deg = shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c).val x.deg :=
  shiftBarIdxPow_deg _ _ _

lemma cycActBar_cycGen {H : Type} {p m : ℕ} [NeZero p] (x : TensorBarIdx H p m) :
    cycActBar (cycGen p) x = shiftBarIdx (NeZero.pos p) x := by
  simp only [cycActBar, cycGen_eq, toAdd_ofAdd]
  have h1 : (1 : ZMod p).val = 1 % p := by simpa using ZMod.val_natCast (n := p) 1
  change shiftBarIdxPow (NeZero.pos p) (1 : ZMod p).val x = _
  rw [h1, shiftBarIdxPow_mod]; rfl

lemma cycActSign_cycGen {p : ℕ} [NeZero p] (a : Fin p → ℕ) :
    cycActSign (cycGen p) a = shiftDegSign (NeZero.pos p) a := by
  simp only [cycActSign, cycGen_eq, toAdd_ofAdd]
  have h1 : (1 : ZMod p).val = 1 % p := by simpa using ZMod.val_natCast (n := p) 1
  change shiftDegSignPow (NeZero.pos p) (1 : ZMod p).val a = _
  rw [h1, shiftDegSignPow_mod]
  simp [shiftDegSignPow, shiftDegPow]

lemma cycActSign_sq {p : ℕ} [NeZero p] (c : Cyc p) (a : Fin p → ℕ) :
    cycActSign c a * cycActSign c a = 1 := by
  have hsq : ∀ t a,
      shiftDegSignPow (NeZero.pos p) t a * shiftDegSignPow (NeZero.pos p) t a = 1 := by
    intro t; induction t with
    | zero => intro a; simp [shiftDegSignPow]
    | succ t ih =>
      intro a; simp only [shiftDegSignPow]
      have h1 : shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t a) *
          shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t a) = 1 := zSign_mul_self _
      calc _ = (shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t a) *
              shiftDegSign (NeZero.pos p) (shiftDegPow (NeZero.pos p) t a)) *
            (shiftDegSignPow (NeZero.pos p) t a * shiftDegSignPow (NeZero.pos p) t a) := by ring
        _ = 1 := by rw [h1, ih, mul_one]
  exact hsq _ a

/-- Updating coordinate `i` of `x : TensorBarIdx H p (m + 1)` from `n + 1` to `n`
(`\label{def:sct-wrc-basis}`). -/
@[expose] def updateBarIdx {H : Type} {p m : ℕ} (x : TensorBarIdx H p (m + 1)) (i : Fin p)
    {n : ℕ} (hn : x.deg i = n + 1) (u : Fin n → H) : TensorBarIdx H p m where
  deg := Function.update x.deg i n
  sum_deg := by
    have h1 := Finset.add_sum_erase _ x.deg (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase _ (Function.update x.deg i n) (Finset.mem_univ i)
    rw [Function.update_self] at h2
    have hrest :
        ∑ j ∈ Finset.univ.erase i, Function.update x.deg i n j =
          ∑ j ∈ Finset.univ.erase i, x.deg j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.1 hj).1 n x.deg
    rw [hrest] at h2
    have hsum := x.sum_deg
    omega
  tuple j :=
    if hji : j = i then
      u ∘ Fin.cast (by subst hji; rw [Function.update_self])
    else
      x.tuple j ∘ Fin.cast (by rw [Function.update_of_ne hji])

@[simp] theorem updateBarIdx_deg {H : Type} {p m : ℕ} (x : TensorBarIdx H p (m + 1)) (i : Fin p)
    {n : ℕ} (hn : x.deg i = n + 1) (u : Fin n → H) :
    (updateBarIdx x i hn u).deg = Function.update x.deg i n := rfl

theorem updateBarIdx_tuple_apply {H : Type} {p m : ℕ} (x : TensorBarIdx H p (m + 1)) (i : Fin p)
    {n : ℕ} (hn : x.deg i = n + 1) (u : Fin n → H) (j : Fin p) :
    (updateBarIdx x i hn u).tuple j =
      if hji : j = i then u ∘ Fin.cast (by subst hji; simp [updateBarIdx_deg])
      else x.tuple j ∘ Fin.cast (by simp [updateBarIdx_deg, hji]) := rfl

@[simp] theorem updateBarIdx_tuple_self {H : Type} {p m : ℕ} (x : TensorBarIdx H p (m + 1))
    (i : Fin p) {n : ℕ} (hn : x.deg i = n + 1) (u : Fin n → H) :
    (updateBarIdx x i hn u).tuple i =
      u ∘ Fin.cast (by simp [updateBarIdx_deg]) := by
  simp [updateBarIdx]

@[simp] theorem updateBarIdx_tuple_of_ne {H : Type} {p m : ℕ} (x : TensorBarIdx H p (m + 1))
    (i : Fin p) {n : ℕ} (hn : x.deg i = n + 1) (u : Fin n → H) {j : Fin p} (hji : j ≠ i) :
    (updateBarIdx x i hn u).tuple j =
      x.tuple j ∘ Fin.cast (by simp [updateBarIdx_deg, hji]) := by
  simp [updateBarIdx, hji]

lemma shiftBarIdx_updateBarIdx {H : Type} {p m : ℕ} (hp : 0 < p)
    (x : TensorBarIdx H p (m + 1)) (i : Fin p) {n : ℕ} (hn : x.deg i = n + 1) (u : Fin n → H) :
    shiftBarIdx hp (updateBarIdx x i hn u) =
      updateBarIdx (shiftBarIdx hp x) (shiftIdxInv hp i)
        (by simp [shiftBarIdx, shiftDeg, shiftIdx_inv, hn]) u := by
  refine (TensorBarIdx.ext_iff' _ _).2 ⟨?_, ?_⟩
  · funext j
    simp only [shiftBarIdx, shiftDeg, updateBarIdx]
    by_cases hj : j = shiftIdxInv hp i
    · subst hj; rw [shiftIdx_inv, Function.update_self, Function.update_self]
    · have hj' : shiftIdx hp j ≠ i := fun h ↦ hj (by rw [← h, shiftIdxInv_inv])
      rw [Function.update_of_ne hj', Function.update_of_ne hj]; rfl
  · refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
    obtain rfl : j₁ = j₂ := eq_of_heq hj
    simp only [shiftBarIdx, updateBarIdx]
    by_cases hje : j₁ = shiftIdxInv hp i
    · subst hje
      have hs : shiftIdx hp (shiftIdxInv hp i) = i := shiftIdx_inv hp i
      simp only [hs, ↓reduceDIte]
      have hlen : Function.update x.deg i n (shiftIdx hp (shiftIdxInv hp i)) =
          Function.update (shiftDeg hp x.deg) (shiftIdxInv hp i) n (shiftIdxInv hp i) := by
        simp [hs]
      refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
      have hav : a.val = b.val := fin_heq_val hlen hab
      exact heq_of_eq (congrArg u (Fin.ext hav))
    · have hs : shiftIdx hp j₁ ≠ i := fun h ↦ hje (by rw [← h, shiftIdxInv_inv])
      simp only [hs, hje, ↓reduceDIte]
      have hlen : Function.update x.deg i n (shiftIdx hp j₁) =
          Function.update (shiftDeg hp x.deg) (shiftIdxInv hp i) n j₁ := by
        simp [shiftDeg, Function.update_of_ne hs, Function.update_of_ne hje]
      refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
      have hav : a.val = b.val := fin_heq_val hlen hab
      exact heq_of_eq (congrArg (x.tuple (shiftIdx hp j₁)) (Fin.ext hav))

/-- Key Koszul sign commutation law between `shiftDegSign` and decreasing coordinate `i` by `1`
(`\label{lem:sct-wrc-shift-sign}`). -/
lemma shiftDegSign_update {p : ℕ} (hp : 0 < p) (a : Fin p → ℕ) (i : Fin p) {n : ℕ}
    (hn : a i = n + 1) :
    zSign (degPrefix a i) * shiftDegSign hp (Function.update a i n) =
      shiftDegSign hp a * zSign (degPrefix (shiftDeg hp a) (shiftIdxInv hp i)) := by
  unfold shiftDegSign
  rw [← zSign_add, ← zSign_add]
  have hpar :
      (degPrefix a i + Function.update a i n ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ *
        degPrefix (Function.update a i n) ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) % 2 =
      (a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ * degPrefix a ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ +
        degPrefix (shiftDeg hp a) (shiftIdxInv hp i)) % 2 := by
    let last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
    by_cases hil : i = last
    · subst hil
      have hupd : Function.update a last n last = n := Function.update_self last n a
      have hpre : degPrefix (Function.update a last n) last = degPrefix a last :=
        degPrefix_update_of_le a le_rfl n
      have hinv : shiftIdxInv hp last = ⟨0, hp⟩ := shiftIdxInv_last hp
      have hdp0 : degPrefix (shiftDeg hp a) ⟨0, hp⟩ = 0 := degPrefix_zero hp _
      rw [hupd, hpre, hinv, hdp0, add_zero, hn]
      have h1 : degPrefix a last + n * degPrefix a last = (n + 1) * degPrefix a last := by ring
      rw [h1]
    · have hilt : i < last := Fin.lt_def.2 (by
        have hlt := i.isLt
        have hne : i.val ≠ p - 1 := fun h ↦ hil (Fin.ext h)
        dsimp only [last]; omega)
      have hi1 : i.val + 1 < p := by
        have := Fin.lt_def.1 hilt; dsimp only [last] at this; omega
      have hupd : Function.update a i n last = a last := Function.update_of_ne (Ne.symm hil) n a
      have hpre := degPrefix_update_of_lt a hilt n
      have hshift_pre :
          degPrefix (shiftDeg hp a) (shiftIdxInv hp i) = a last + degPrefix a i := by
        unfold degPrefix shiftDeg
        rw [shiftIdxInv_lt hp hi1]
        let z0 : Fin p := ⟨0, hp⟩
        have hz0 : z0 ∈ Finset.univ.filter (· < ⟨i.val + 1, hi1⟩) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 (by dsimp [z0]; omega)⟩
        rw [← Finset.add_sum_erase _ _ hz0, shiftIdx_zero hp]
        congr 1
        refine Finset.sum_nbij' (fun k ↦ shiftIdx hp k) (fun k ↦ shiftIdxInv hp k)
          (fun k hk ↦ ?_) (fun k hk ↦ ?_)
          (fun k _ ↦ shiftIdxInv_inv hp k) (fun k _ ↦ shiftIdx_inv hp k)
          (fun _ _ ↦ rfl)
        · rw [Finset.mem_erase, Finset.mem_filter] at hk
          have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk.1 (Fin.ext h)
          rw [shiftIdx_pos hp hk0, Finset.mem_filter]
          have hlt := Fin.lt_def.1 hk.2.2
          dsimp only at hlt
          exact ⟨Finset.mem_univ _, Fin.lt_def.2 (by dsimp only; omega)⟩
        · rw [Finset.mem_filter] at hk
          have hki : k.val < i.val := Fin.lt_def.1 hk.2
          rw [Finset.mem_erase, Finset.mem_filter, shiftIdxInv_lt hp (by omega)]
          exact ⟨by intro h; have := congrArg Fin.val h; dsimp [z0] at this; omega,
            Finset.mem_univ _, Fin.lt_def.2 (by dsimp; omega)⟩
      rw [hupd, hshift_pre]
      have hsub : degPrefix (Function.update a i n) last + 1 = degPrefix a last := by omega
      have hmul : a last * degPrefix a last =
          a last * degPrefix (Function.update a i n) last + a last := by
        rw [← hsub, Nat.mul_add, mul_one]
      rw [hmul]
      have h2 : a last * degPrefix (Function.update a i n) last + a last +
            (a last + degPrefix a i) =
          (degPrefix a i + a last * degPrefix (Function.update a i n) last) + 2 * a last := by ring
      rw [h2, Nat.add_mul_mod_self_left]
  exact zSign_eq_of_mod_two hpar

end TensorBasis

/-! ### Section 3: Unsheared Tensor Bar Complex `B_•(H)^{⊗ p}` and Contracting Homotopy -/

section TensorBarComplex

variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ)

/-- Base group `H^p` (`\label{def:sct-wrc-tensorbar}`). -/
abbrev BaseGrp (H : Type) (p : ℕ) : Type := Fin p → H

/-- Degree-`m` vertical differential on `free k (Fin p → H) (TensorBarIdx H p (m + 1))`
(`\label{def:sct-wrc-tensorbar}`). -/
@[expose] def tensorBarDiff (m : ℕ) :
    free k (Fin p → H) (TensorBarIdx H p (m + 1)) ⟶ free k (Fin p → H) (TensorBarIdx H p m) :=
  freeLift k (Fin p → H) _ fun x ↦
    ∑ i : Fin p,
      if h : 0 < x.deg i then
        let n := x.deg i - 1
        have hn : x.deg i = n + 1 := by omega
        let xi : Fin (n + 1) → H := x.tuple i ∘ Fin.cast hn.symm
        (zSign (degPrefix x.deg i) : k) • (
          Finsupp.single (updateBarIdx x i hn (fun j ↦ xi j.succ))
            (MonoidAlgebra.single (Pi.mulSingle (M := fun _ : Fin p ↦ H) i (xi 0)) (1 : k)) +
          ∑ j : Fin (n + 1),
            Finsupp.single (updateBarIdx x i hn (j.contractNth (· * ·) xi))
              (MonoidAlgebra.single (1 : Fin p → H) ((-1 : k) ^ (j.val + 1))))
      else 0

theorem tensorBarDiff_single (m : ℕ) (x : TensorBarIdx H p (m + 1)) :
    (tensorBarDiff k H p m).hom (Finsupp.single x (MonoidAlgebra.single 1 1)) =
      ∑ i : Fin p,
        if h : 0 < x.deg i then
          let n := x.deg i - 1
          have hn : x.deg i = n + 1 := by omega
          let xi : Fin (n + 1) → H := x.tuple i ∘ Fin.cast hn.symm
          (zSign (degPrefix x.deg i) : k) • (
            Finsupp.single (updateBarIdx x i hn (fun j ↦ xi j.succ))
              (MonoidAlgebra.single (Pi.mulSingle (M := fun _ : Fin p ↦ H) i (xi 0)) (1 : k)) +
            ∑ j : Fin (n + 1),
              Finsupp.single (updateBarIdx x i hn (j.contractNth (· * ·) xi))
                (MonoidAlgebra.single (1 : Fin p → H) ((-1 : k) ^ (j.val + 1))))
        else 0 := by
  simp [tensorBarDiff]

/-- Coordinatewise `G`-left-multiplication helper for `free k G α`
(`\label{def:sct-wrc-tensorbar}`). -/
theorem map_free_single_mul_gen {G α β : Type} [Group G]
    (f : free k G α ⟶ free k G β) (a : α) (m : MonoidAlgebra k G) :
    f.hom (Finsupp.single a m) =
      (f.hom (Finsupp.single a (MonoidAlgebra.single 1 1))).mapRange (m * ·) (mul_zero m) := by
  induction m using MonoidAlgebra.induction_on with
  | of g₀ =>
    rw [MonoidAlgebra.of_apply,
      show Finsupp.single a (MonoidAlgebra.single g₀ (1 : k)) =
          (free k G α).ρ g₀ (Finsupp.single a (MonoidAlgebra.single 1 1))
        by simp [Rep.free, Representation.ofMulAction_single], Rep.hom_comm_apply]
    induction f.hom (Finsupp.single a (MonoidAlgebra.single 1 1))
        using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, Finsupp.mapRange_add (mul_add _), h₁, h₂]
    | single b y =>
      rw [Finsupp.mapRange_single]
      induction y using MonoidAlgebra.induction_on with
      | of z =>
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
        simp [Rep.free, Representation.ofMulAction_single]
      | add _ _ h₁ h₂ => rw [Finsupp.single_add, map_add, mul_add, Finsupp.single_add, h₁, h₂]
      | smul _ _ hy =>
        rw [← Finsupp.smul_single, map_smul, mul_smul_comm, ← Finsupp.smul_single, hy]
  | add _ _ h₁ h₂ =>
    rw [Finsupp.single_add, map_add, h₁, h₂]; ext b; simp [Finsupp.mapRange_apply, add_mul]
  | smul _ _ hm =>
    rw [← Finsupp.smul_single, map_smul, hm]; ext b; simp [Finsupp.mapRange_apply]

/-- `Finsupp.mapRange (m * ·)` distributes over finite sums. -/
theorem mapRange_mulLeft_finset_sum {α R M ι : Type*} [CommRing R] [Monoid M]
    (m : MonoidAlgebra R M) (s : Finset ι) (g : ι → α →₀ MonoidAlgebra R M) :
    (∑ i ∈ s, g i).mapRange (m * ·) (mul_zero m) =
      ∑ i ∈ s, (g i).mapRange (m * ·) (mul_zero m) :=
  mapRange_finset_sum (AddMonoidHom.mulLeft m) s g

/-- `Rep.Hom.hom` applied to a finite sum of morphisms. -/
theorem rep_hom_sum_apply {G ι : Type} [Group G] {A B : Rep k G}
    (s : Finset ι) (f : ι → (A ⟶ B)) (x : A.V) :
    (∑ i ∈ s, f i).hom x = ∑ i ∈ s, (f i).hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply,
      ih, Finset.sum_insert ha]

/-- Single-coordinate bar differential in coordinate `i` (`\label{def:sct-wrc-tensorbar}`). -/
@[expose] def coordBarDiff (m : ℕ) (i : Fin p) :
    free k (Fin p → H) (TensorBarIdx H p (m + 1)) ⟶ free k (Fin p → H) (TensorBarIdx H p m) :=
  freeLift k (Fin p → H) _ fun x ↦
    if h : 0 < x.deg i then
      let n := x.deg i - 1
      have hn : x.deg i = n + 1 := by omega
      let xi : Fin (n + 1) → H := x.tuple i ∘ Fin.cast hn.symm
      (zSign (degPrefix x.deg i) : k) • (
        Finsupp.single (updateBarIdx x i hn (fun j ↦ xi j.succ))
          (MonoidAlgebra.single (Pi.mulSingle (M := fun _ : Fin p ↦ H) i (xi 0)) (1 : k)) +
        ∑ j : Fin (n + 1),
          Finsupp.single (updateBarIdx x i hn (j.contractNth (· * ·) xi))
            (MonoidAlgebra.single (1 : Fin p → H) ((-1 : k) ^ (j.val + 1))))
    else 0

lemma tensorBarDiff_eq_sum_coord (m : ℕ) :
    tensorBarDiff k H p m = ∑ i : Fin p, coordBarDiff k H p m i := by
  refine free_ext _ _ _ _ _ fun x ↦ ?_
  rw [rep_hom_sum_apply, tensorBarDiff_single]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [coordBarDiff]

lemma coordBarDiff_single_zero (m : ℕ) (i : Fin p) (x : TensorBarIdx H p (m + 1))
    (h0 : x.deg i = 0) :
    (coordBarDiff k H p m i).hom (Finsupp.single x (MonoidAlgebra.single 1 1)) = 0 := by
  have hne : ¬ 0 < x.deg i := by omega
  simp [coordBarDiff, hne]

lemma coordBarDiff_single_succ (m : ℕ) (i : Fin p) (x : TensorBarIdx H p (m + 1))
    {n : ℕ} (hn : x.deg i = n + 1) :
    (coordBarDiff k H p m i).hom (Finsupp.single x (MonoidAlgebra.single 1 1)) =
      (zSign (degPrefix x.deg i) : k) • (
        Finsupp.single (updateBarIdx x i hn (fun j ↦ (x.tuple i ∘ Fin.cast hn.symm) j.succ))
          (MonoidAlgebra.single
            (Pi.mulSingle (M := fun _ : Fin p ↦ H) i ((x.tuple i ∘ Fin.cast hn.symm) 0)) (1 : k)) +
        ∑ j : Fin (n + 1),
          Finsupp.single (updateBarIdx x i hn (j.contractNth (· * ·)
              (x.tuple i ∘ Fin.cast hn.symm)))
            (MonoidAlgebra.single (1 : Fin p → H) ((-1 : k) ^ (j.val + 1)))) := by
  have hex : 0 < x.deg i := by omega
  simp only [coordBarDiff, Rep.hom_ofHom, Representation.freeLift_single_single, one_smul,
    map_one, one_apply_eq_self, hex, ↓reduceDIte]
  have hneq : x.deg i - 1 = n := by omega
  subst hneq; rfl

private lemma coordBarDiff_comp_self (m : ℕ) (i : Fin p) :
    coordBarDiff k H p (m + 1) i ≫ coordBarDiff k H p m i = 0 := by
  refine free_ext _ _ _ _ _ fun x ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (coordBarDiff k H p m i).hom
      ((coordBarDiff k H p (m + 1) i).hom (Finsupp.single x (MonoidAlgebra.single 1 1))) = 0
  rcases hdeg : x.deg i with _ | n
  · rw [coordBarDiff_single_zero k H p (m + 1) i x hdeg, map_zero]
  · rcases n with _ | q
    · rw [coordBarDiff_single_succ k H p (m + 1) i x hdeg, map_smul, map_add, map_sum,
        map_free_single_mul_gen, coordBarDiff_single_zero k H p m i _ (by simp [updateBarIdx]),
        Finsupp.mapRange_zero, zero_add, Finset.sum_eq_zero fun j _ ↦ by
          rw [map_free_single_mul_gen, coordBarDiff_single_zero k H p m i _
            (by simp [updateBarIdx]), Finsupp.mapRange_zero],
        smul_zero]
    · -- Reduce directly to `(Rep.barComplex k H).d_comp_d (q + 2) (q + 1) q`
      let inHom : H →* (Fin p → H) :=
        { toFun := Pi.mulSingle (M := fun _ : Fin p ↦ H) i
          map_one' := Pi.mulSingle_one i
          map_mul' := fun a b ↦ Pi.mulSingle_mul (f := fun _ : Fin p ↦ H) i a b }
      let inCoord : MonoidAlgebra k H →ₐ[k] MonoidAlgebra k (Fin p → H) :=
        MonoidAlgebra.mapDomainAlgHom k k inHom
      have hrest_sum : ∑ j ∈ Finset.univ.erase i, x.deg j + (q + 2) = m + 2 := by
        have h := Finset.add_sum_erase _ x.deg (Finset.mem_univ i)
        have hs := x.sum_deg; omega
      let emb (t : ℕ) :
          free k H (Fin (q + t) → H) →ₗ[k] free k (Fin p → H) (TensorBarIdx H p (m + t)) :=
        Finsupp.lmapDomain (MonoidAlgebra k (Fin p → H)) k (fun (u : Fin (q + t) → H) ↦
          ({ deg := Function.update x.deg i (q + t)
             sum_deg := by
               rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
               have hrest : ∑ j ∈ Finset.univ.erase i, Function.update x.deg i (q + t) j =
                   ∑ j ∈ Finset.univ.erase i, x.deg j :=
                 Finset.sum_congr rfl fun j hj ↦
                   Function.update_of_ne (Finset.mem_erase.1 hj).1 (q + t) x.deg
               rw [hrest]; omega
             tuple := fun j ↦
               if hji : j = i then u ∘ Fin.cast (by subst hji; rw [Function.update_self])
               else x.tuple j ∘ Fin.cast (by rw [Function.update_of_ne hji]) } :
            TensorBarIdx H p (m + t))) ∘ₗ
          Finsupp.mapRange.linearMap inCoord.toLinearMap
      have hcomm : ∀ (t : ℕ) (u : free k H (Fin (q + t + 1) → H)),
          (coordBarDiff k H p (m + t) i).hom (emb (t + 1) u) =
            (zSign (degPrefix x.deg i) : k) • emb t ((Rep.barComplex.d k H (q + t)).hom u) := by
        intro t u
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
        | single v a =>
          induction a using MonoidAlgebra.induction_on with
          | of g =>
            rw [MonoidAlgebra.of_apply]
            have hsH : Finsupp.single v (MonoidAlgebra.single g (1 : k)) =
                (free k H (Fin (q + t + 1) → H)).ρ g
                  (Finsupp.single v (MonoidAlgebra.single 1 1)) := by
              simp [Rep.free, Representation.ofMulAction_single]
            have hact : ∀ (w : Fin (q + t) → H) (y : H) (c : k),
                emb t ((free k H (Fin (q + t) → H)).ρ g
                  (Finsupp.single w (MonoidAlgebra.single y c))) =
                Finsupp.single
                  ({ deg := Function.update x.deg i (q + t)
                     sum_deg := by
                       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
                       have hrest : ∑ j ∈ Finset.univ.erase i, Function.update x.deg i (q + t) j =
                           ∑ j ∈ Finset.univ.erase i, x.deg j :=
                         Finset.sum_congr rfl fun j hj ↦
                           Function.update_of_ne (Finset.mem_erase.1 hj).1 (q + t) x.deg
                       rw [hrest]; omega
                     tuple := fun j ↦
                       if hji : j = i then w ∘ Fin.cast (by subst hji; rw [Function.update_self])
                       else x.tuple j ∘ Fin.cast (by rw [Function.update_of_ne hji]) } :
                    TensorBarIdx H p (m + t))
                  (MonoidAlgebra.single
                    (Pi.mulSingle (M := fun _ : Fin p ↦ H) i (g * y)) c) := fun w y c ↦ by
              simp [emb, inCoord, inHom, Rep.free, Representation.ofMulAction_single,
                MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
            have hemb1 : emb (t + 1) (Finsupp.single v (MonoidAlgebra.single g 1)) =
                Finsupp.single
                  ({ deg := Function.update x.deg i (q + t + 1)
                     sum_deg := by
                       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
                       have hrr : ∑ j ∈ Finset.univ.erase i,
                           Function.update x.deg i (q + t + 1) j =
                           ∑ j ∈ Finset.univ.erase i, x.deg j :=
                         Finset.sum_congr rfl fun j hj ↦
                           Function.update_of_ne (Finset.mem_erase.1 hj).1 (q + t + 1) x.deg
                       rw [hrr]; omega
                     tuple := fun j ↦
                       if hji : j = i then v ∘ Fin.cast (by subst hji; rw [Function.update_self])
                       else x.tuple j ∘ Fin.cast (by rw [Function.update_of_ne hji]) } :
                    TensorBarIdx H p (m + t + 1))
                  (MonoidAlgebra.single (Pi.mulSingle (M := fun _ : Fin p ↦ H) i g) 1) := by
              simp [emb, inCoord, inHom, MonoidAlgebra.mapDomainAlgHom_apply,
                MonoidAlgebra.mapDomain_single]; rfl
            rw [hemb1, map_free_single_mul_gen,
              coordBarDiff_single_succ k H p (m + t) i _ (n := q + t)
                (Function.update_self i (q + t + 1) x.deg),
              hsH, Rep.hom_comm_apply, Rep.barComplex.d_single, mapRange_mulLeft_smul,
              Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
              mapRange_mulLeft_finset_sum, map_add, map_sum, map_add, map_sum,
              hact, Finset.sum_congr rfl fun j _ ↦ hact _ _ _,
              degPrefix_update_of_le x.deg le_rfl (q + t + 1)]
            simp only [Finsupp.mapRange_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
              Pi.mulSingle_mul]
            refine congrArg ((zSign (degPrefix x.deg i) : k) • ·) (congrArg₂ (· + ·) ?_ ?_)
            · congr 1
              · refine (TensorBarIdx.ext_iff' _ _).2 ⟨by simp [updateBarIdx], ?_⟩
                refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
                obtain rfl : j₁ = j₂ := eq_of_heq hj
                by_cases hji : j₁ = i
                · subst hji; simp only [updateBarIdx, ↓reduceDIte]
                  have hlen : Function.update (Function.update x.deg j₁ (q + t + 1)) j₁ (q + t) j₁ =
                      Function.update x.deg j₁ (q + t) j₁ := by simp
                  refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
                  have hav : a.val = b.val := fin_heq_val hlen hab
                  exact heq_of_eq (congrArg v (Fin.ext (by simp [hav])))
                · simp only [updateBarIdx, hji, ↓reduceDIte]
                  have hlen : Function.update (Function.update x.deg i (q + t + 1)) i (q + t) j₁ =
                      Function.update x.deg i (q + t) j₁ := by
                    simp [Function.update_of_ne hji]
                  refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
                  have hav : a.val = b.val := fin_heq_val hlen hab
                  exact heq_of_eq (congrArg (x.tuple j₁) (Fin.ext hav))
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              congr 1
              refine (TensorBarIdx.ext_iff' _ _).2 ⟨by simp [updateBarIdx], ?_⟩
              refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
              obtain rfl : j₁ = j₂ := eq_of_heq hj
              by_cases hji : j₁ = i
              · subst hji; simp only [updateBarIdx, ↓reduceDIte]
                have hlen : Function.update (Function.update x.deg j₁ (q + t + 1)) j₁ (q + t) j₁ =
                    Function.update x.deg j₁ (q + t) j₁ := by simp
                refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
                have hav : a.val = b.val := fin_heq_val hlen hab
                have hv_eq : (v ∘ Fin.cast (by rw [Function.update_self])) ∘
                    Fin.cast (Function.update_self j₁ (q + t + 1) x.deg).symm = v :=
                  funext fun _ ↦ rfl
                rw [hv_eq]
                exact heq_of_eq (congrArg (j.contractNth (· * ·) v) (Fin.ext hav))
              · simp only [updateBarIdx, hji, ↓reduceDIte]
                have hlen : Function.update (Function.update x.deg i (q + t + 1)) i (q + t) j₁ =
                    Function.update x.deg i (q + t) j₁ := by
                  simp [Function.update_of_ne hji]
                refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
                have hav : a.val = b.val := fin_heq_val hlen hab
                exact heq_of_eq (congrArg (x.tuple j₁) (Fin.ext hav))
          | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, smul_add]
          | smul _ _ ha =>
            rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, ha, smul_comm]
      have hbar0 : (Rep.barComplex.d k H q).hom ((Rep.barComplex.d k H (q + 1)).hom
          (Finsupp.single (x.tuple i ∘ Fin.cast hdeg.symm) (MonoidAlgebra.single 1 1))) = 0 := by
        have hd2 := ConcreteCategory.congr_hom ((Rep.barComplex k H).d_comp_d (q + 1 + 1) (q + 1) q)
          (Finsupp.single (x.tuple i ∘ Fin.cast hdeg.symm) (MonoidAlgebra.single 1 1))
        simpa [Rep.barComplex.d_def] using hd2
      have hx_eq : Finsupp.single x (MonoidAlgebra.single (1 : Fin p → H) (1 : k)) =
          emb 2 (Finsupp.single (x.tuple i ∘ Fin.cast hdeg.symm) (MonoidAlgebra.single 1 1)) := by
        simp only [emb, inCoord, inHom, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
          Finsupp.mapRange_single, AlgHom.toLinearMap_apply, MonoidAlgebra.mapDomainAlgHom_apply,
          MonoidAlgebra.mapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_one]
        congr 1
        refine (TensorBarIdx.ext_iff' _ _).2 ⟨by funext j; by_cases hji : j = i <;>
          simp [hji, hdeg], ?_⟩
        refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
        obtain rfl : j₁ = j₂ := eq_of_heq hj
        by_cases hji : j₁ = i
        · subst hji; simp only [↓reduceDIte]
          have hlen : x.deg j₁ = Function.update x.deg j₁ (q + 2) j₁ := by simp [hdeg]
          refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
          have hav : a.val = b.val := fin_heq_val hlen hab
          exact heq_of_eq (congrArg (x.tuple j₁) (Fin.ext (by simp [hav])))
        · simp only [hji, ↓reduceDIte]
          have hlen : x.deg j₁ = Function.update x.deg i (q + 2) j₁ := by
            simp [Function.update_of_ne hji]
          refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
          have hav : a.val = b.val := fin_heq_val hlen hab
          exact heq_of_eq (congrArg (x.tuple j₁) (Fin.ext (by simp [hav])))
      rw [hx_eq]
      change (coordBarDiff k H p (m + 0) i).hom
        ((coordBarDiff k H p (m + 1) i).hom (emb (1 + 1) _)) = 0
      have hbar0' : (Rep.barComplex.d k H (q + 0)).hom ((Rep.barComplex.d k H (q + 1)).hom
          (Finsupp.single (x.tuple i ∘ Fin.cast hdeg.symm) (MonoidAlgebra.single 1 1))) = 0 :=
        hbar0
      rw [hcomm 1, map_smul, hcomm 0, hbar0', map_zero, smul_zero, smul_zero]

private lemma coordBarDiff_anticomm (m : ℕ) {i j : Fin p} (hij : i < j) :
    coordBarDiff k H p (m + 1) i ≫ coordBarDiff k H p m j +
      coordBarDiff k H p (m + 1) j ≫ coordBarDiff k H p m i = 0 := by
  refine free_ext _ _ _ _ _ fun x ↦ ?_
  rw [Rep.add_hom, Rep.hom_comp, Rep.hom_comp, Rep.zero_hom]
  change (coordBarDiff k H p m j).hom ((coordBarDiff k H p (m + 1) i).hom
      (Finsupp.single x (MonoidAlgebra.single 1 1))) +
    (coordBarDiff k H p m i).hom ((coordBarDiff k H p (m + 1) j).hom
      (Finsupp.single x (MonoidAlgebra.single 1 1))) = 0
  rcases hi : x.deg i with _ | ni
  · rw [coordBarDiff_single_zero k H p (m + 1) i x hi, map_zero, zero_add]
    rcases hj : x.deg j with _ | nj
    · rw [coordBarDiff_single_zero k H p (m + 1) j x hj, map_zero]
    · rw [coordBarDiff_single_succ k H p (m + 1) j x hj, map_smul, map_add, map_sum,
        map_free_single_mul_gen, coordBarDiff_single_zero k H p m i _
          (by simp [updateBarIdx, Function.update_of_ne hij.ne, hi]),
        Finsupp.mapRange_zero, zero_add, Finset.sum_eq_zero fun l _ ↦ by
          rw [map_free_single_mul_gen, coordBarDiff_single_zero k H p m i _
            (by simp [updateBarIdx, Function.update_of_ne hij.ne, hi]), Finsupp.mapRange_zero],
        smul_zero]
  · rcases hj : x.deg j with _ | nj
    · rw [coordBarDiff_single_zero k H p (m + 1) j x hj, map_zero, add_zero,
        coordBarDiff_single_succ k H p (m + 1) i x hi, map_smul, map_add, map_sum,
        map_free_single_mul_gen, coordBarDiff_single_zero k H p m j _
          (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]),
        Finsupp.mapRange_zero, zero_add, Finset.sum_eq_zero fun l _ ↦ by
          rw [map_free_single_mul_gen, coordBarDiff_single_zero k H p m j _
            (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]), Finsupp.mapRange_zero],
        smul_zero]
    · -- Both `x.deg i = ni + 1` and `x.deg j = nj + 1`: terms match with opposite Koszul signs!
      let xi : Fin (ni + 1) → H := x.tuple i ∘ Fin.cast hi.symm
      let xj : Fin (nj + 1) → H := x.tuple j ∘ Fin.cast hj.symm
      have hupd_comm : ∀ (ui : Fin ni → H) (uj : Fin nj → H),
          updateBarIdx (updateBarIdx x i hi ui) j
              (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]) uj =
            updateBarIdx (updateBarIdx x j hj uj) i
              (by simp [updateBarIdx, Function.update_of_ne hij.ne, hi]) ui := by
        intro ui uj
        refine (TensorBarIdx.ext_iff' _ _).2 ⟨by
          funext l; by_cases hli : l = i
          · subst hli; simp [updateBarIdx, Function.update_of_ne hij.ne]
          · by_cases hlj : l = j
            · subst hlj; simp [updateBarIdx, Function.update_of_ne hij.ne']
            · simp [updateBarIdx, Function.update_of_ne hli, Function.update_of_ne hlj], ?_⟩
        refine Function.hfunext rfl fun l₁ l₂ hl ↦ ?_
        obtain rfl : l₁ = l₂ := eq_of_heq hl
        by_cases hli : l₁ = i
        · subst hli
          simp only [updateBarIdx, hij.ne, ↓reduceDIte]
          have hlen : Function.update (Function.update x.deg l₁ ni) j nj l₁ =
              Function.update (Function.update x.deg j nj) l₁ ni l₁ := by
            simp [Function.update_of_ne hij.ne]
          refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
          have hav : a.val = b.val := fin_heq_val hlen hab
          exact heq_of_eq (congrArg ui (Fin.ext hav))
        · by_cases hlj : l₁ = j
          · subst hlj
            simp only [updateBarIdx, hij.ne', ↓reduceDIte]
            have hlen : Function.update (Function.update x.deg i ni) l₁ nj l₁ =
                Function.update (Function.update x.deg l₁ nj) i ni l₁ := by
              simp [Function.update_of_ne hij.ne']
            refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
            have hav : a.val = b.val := fin_heq_val hlen hab
            exact heq_of_eq (congrArg uj (Fin.ext hav))
          · simp only [updateBarIdx, hli, hlj, ↓reduceDIte]
            have hlen : Function.update (Function.update x.deg i ni) j nj l₁ =
                Function.update (Function.update x.deg j nj) i ni l₁ := by
              simp [Function.update_of_ne hli, Function.update_of_ne hlj]
            refine Function.hfunext (by rw [hlen]) fun a b hab ↦ ?_
            have hav : a.val = b.val := fin_heq_val hlen hab
            exact heq_of_eq (congrArg (x.tuple l₁) (Fin.ext hav))
      have hmul_comm : ∀ (a b : H),
          MonoidAlgebra.single (Pi.mulSingle (M := fun _ : Fin p ↦ H) i a) (1 : k) *
            MonoidAlgebra.single (Pi.mulSingle (M := fun _ : Fin p ↦ H) j b) (1 : k) =
          MonoidAlgebra.single (Pi.mulSingle (M := fun _ : Fin p ↦ H) j b) (1 : k) *
            MonoidAlgebra.single (Pi.mulSingle (M := fun _ : Fin p ↦ H) i a) (1 : k) := fun a b ↦ by
        simp only [MonoidAlgebra.single_mul_single, one_mul]
        congr 1; funext l
        by_cases hli : l = i
        · subst hli; simp [Pi.mulSingle_eq_of_ne hij.ne]
        · by_cases hlj : l = j
          · subst hlj; simp [Pi.mulSingle_eq_of_ne hij.ne']
          · simp [Pi.mulSingle_eq_of_ne hli, Pi.mulSingle_eq_of_ne hlj]
      have hsign_opp :
          (zSign (degPrefix x.deg i) : k) *
              (zSign (degPrefix (Function.update x.deg i ni) j) : k) =
            -((zSign (degPrefix x.deg j) : k) *
              (zSign (degPrefix (Function.update x.deg j nj) i) : k)) := by
        have h1 : degPrefix (Function.update x.deg j nj) i = degPrefix x.deg i :=
          degPrefix_update_of_le x.deg hij.le nj
        have h2 := degPrefix_update_of_lt x.deg hij ni
        have h3 : degPrefix x.deg j = degPrefix (Function.update x.deg i ni) j + 1 := by omega
        rw [h1, h3, zSign_succ, Int.cast_neg, neg_mul, neg_neg, mul_comm]
      -- Expand both compositions using `coordBarDiff_single_succ`
      have hA : (coordBarDiff k H p m j).hom ((coordBarDiff k H p (m + 1) i).hom
            (Finsupp.single x (MonoidAlgebra.single 1 1))) =
          ((zSign (degPrefix x.deg i) : k) *
              (zSign (degPrefix (Function.update x.deg i ni) j) : k)) • (
            Finsupp.single (updateBarIdx (updateBarIdx x i hi (fun l ↦ xi l.succ)) j
                (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]) (fun l ↦ xj l.succ))
              (MonoidAlgebra.single (Pi.mulSingle i (xi 0)) 1 *
                MonoidAlgebra.single (Pi.mulSingle j (xj 0)) 1) +
            ∑ l₂ : Fin (nj + 1),
              Finsupp.single (updateBarIdx (updateBarIdx x i hi (fun l ↦ xi l.succ)) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj])
                  (l₂.contractNth (· * ·) xj))
                (MonoidAlgebra.single (Pi.mulSingle i (xi 0)) ((-1 : k) ^ (l₂.val + 1))) +
            ∑ l₁ : Fin (ni + 1),
              Finsupp.single (updateBarIdx (updateBarIdx x i hi (l₁.contractNth (· * ·) xi)) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]) (fun l ↦ xj l.succ))
                (MonoidAlgebra.single (Pi.mulSingle j (xj 0)) ((-1 : k) ^ (l₁.val + 1))) +
            ∑ l₁ : Fin (ni + 1), ∑ l₂ : Fin (nj + 1),
              Finsupp.single (updateBarIdx (updateBarIdx x i hi (l₁.contractNth (· * ·) xi)) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj])
                  (l₂.contractNth (· * ·) xj))
                (MonoidAlgebra.single 1 ((-1 : k) ^ (l₁.val + 1) * (-1 : k) ^ (l₂.val + 1)))) := by
        rw [coordBarDiff_single_succ k H p (m + 1) i x hi, map_smul, map_add, map_sum]
        have hstep (ui : Fin ni → H) (g : Fin p → H) (c : k) :
            (coordBarDiff k H p m j).hom (Finsupp.single (updateBarIdx x i hi ui)
              (MonoidAlgebra.single g c)) =
            (zSign (degPrefix (Function.update x.deg i ni) j) : k) • (
              Finsupp.single (updateBarIdx (updateBarIdx x i hi ui) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]) (fun l ↦ xj l.succ))
                (MonoidAlgebra.single g c * MonoidAlgebra.single (Pi.mulSingle j (xj 0)) 1) +
              ∑ l₂ : Fin (nj + 1),
                Finsupp.single (updateBarIdx (updateBarIdx x i hi ui) j
                    (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj])
                    (l₂.contractNth (· * ·) xj))
                  (MonoidAlgebra.single g (c * (-1 : k) ^ (l₂.val + 1)))) := by
          rw [map_free_single_mul_gen,
            coordBarDiff_single_succ k H p m j _ (n := nj)
              (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]),
            mapRange_mulLeft_smul, Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
            mapRange_mulLeft_finset_sum]
          have hxj_eq : ((updateBarIdx x i hi ui).tuple j ∘
              Fin.cast (show (updateBarIdx x i hi ui).deg j = nj + 1 by
                simp [updateBarIdx, Function.update_of_ne hij.ne', hj]).symm) = xj := by
            funext l; simp only [Function.comp_apply, updateBarIdx, hij.ne', ↓reduceDIte, xj]
            congr 1
          simp only [hxj_eq, Finsupp.mapRange_single, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [hstep, Finset.sum_congr rfl fun l₁ _ ↦ hstep _ _ _]
        simp only [one_mul, mul_one, MonoidAlgebra.single_mul_single, smul_add,
          Finset.sum_add_distrib, ← Finset.smul_sum, smul_smul, add_assoc]
        rfl
      have hB : (coordBarDiff k H p m i).hom ((coordBarDiff k H p (m + 1) j).hom
            (Finsupp.single x (MonoidAlgebra.single 1 1))) =
          ((zSign (degPrefix x.deg j) : k) *
              (zSign (degPrefix (Function.update x.deg j nj) i) : k)) • (
            Finsupp.single (updateBarIdx (updateBarIdx x i hi (fun l ↦ xi l.succ)) j
                (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]) (fun l ↦ xj l.succ))
              (MonoidAlgebra.single (Pi.mulSingle i (xi 0)) 1 *
                MonoidAlgebra.single (Pi.mulSingle j (xj 0)) 1) +
            ∑ l₂ : Fin (nj + 1),
              Finsupp.single (updateBarIdx (updateBarIdx x i hi (fun l ↦ xi l.succ)) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj])
                  (l₂.contractNth (· * ·) xj))
                (MonoidAlgebra.single (Pi.mulSingle i (xi 0)) ((-1 : k) ^ (l₂.val + 1))) +
            ∑ l₁ : Fin (ni + 1),
              Finsupp.single (updateBarIdx (updateBarIdx x i hi (l₁.contractNth (· * ·) xi)) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj]) (fun l ↦ xj l.succ))
                (MonoidAlgebra.single (Pi.mulSingle j (xj 0)) ((-1 : k) ^ (l₁.val + 1))) +
            ∑ l₁ : Fin (ni + 1), ∑ l₂ : Fin (nj + 1),
              Finsupp.single (updateBarIdx (updateBarIdx x i hi (l₁.contractNth (· * ·) xi)) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj])
                  (l₂.contractNth (· * ·) xj))
                (MonoidAlgebra.single 1 ((-1 : k) ^ (l₁.val + 1) * (-1 : k) ^ (l₂.val + 1)))) := by
        rw [coordBarDiff_single_succ k H p (m + 1) j x hj, map_smul, map_add, map_sum]
        have hstep (uj : Fin nj → H) (g : Fin p → H) (c : k) :
            (coordBarDiff k H p m i).hom (Finsupp.single (updateBarIdx x j hj uj)
              (MonoidAlgebra.single g c)) =
            (zSign (degPrefix (Function.update x.deg j nj) i) : k) • (
              Finsupp.single (updateBarIdx (updateBarIdx x j hj uj) i
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne, hi]) (fun l ↦ xi l.succ))
                (MonoidAlgebra.single g c * MonoidAlgebra.single (Pi.mulSingle i (xi 0)) 1) +
              ∑ l₁ : Fin (ni + 1),
                Finsupp.single (updateBarIdx (updateBarIdx x j hj uj) i
                    (by simp [updateBarIdx, Function.update_of_ne hij.ne, hi])
                    (l₁.contractNth (· * ·) xi))
                  (MonoidAlgebra.single g (c * (-1 : k) ^ (l₁.val + 1)))) := by
          rw [map_free_single_mul_gen,
            coordBarDiff_single_succ k H p m i _ (n := ni)
              (by simp [updateBarIdx, Function.update_of_ne hij.ne, hi]),
            mapRange_mulLeft_smul, Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
            mapRange_mulLeft_finset_sum]
          have hxi_eq : ((updateBarIdx x j hj uj).tuple i ∘
              Fin.cast (show (updateBarIdx x j hj uj).deg i = ni + 1 by
                simp [updateBarIdx, Function.update_of_ne hij.ne, hi]).symm) = xi := by
            funext l; simp only [Function.comp_apply, updateBarIdx, hij.ne, ↓reduceDIte, xi]
            congr 1
          simp only [hxi_eq, Finsupp.mapRange_single, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [hstep, Finset.sum_congr rfl fun l₂ _ ↦ hstep _ _ _]
        simp_rw [← hupd_comm]
        rw [← Finset.smul_sum, ← smul_add, smul_smul]
        congr 1
        rw [Finset.sum_add_distrib, ← hmul_comm (xi 0) (xj 0)]
        simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
        have hswap :
            ∑ l₂ : Fin (nj + 1), ∑ l₁ : Fin (ni + 1),
              Finsupp.single (updateBarIdx (updateBarIdx x i hi (l₁.contractNth (· * ·) xi)) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj])
                  (l₂.contractNth (· * ·) xj))
                (MonoidAlgebra.single (1 : Fin p → H)
                  ((-1 : k) ^ (l₂.val + 1) * (-1 : k) ^ (l₁.val + 1))) =
            ∑ l₁ : Fin (ni + 1), ∑ l₂ : Fin (nj + 1),
              Finsupp.single (updateBarIdx (updateBarIdx x i hi (l₁.contractNth (· * ·) xi)) j
                  (by simp [updateBarIdx, Function.update_of_ne hij.ne', hj])
                  (l₂.contractNth (· * ·) xj))
                (MonoidAlgebra.single (1 : Fin p → H)
                  ((-1 : k) ^ (l₁.val + 1) * (-1 : k) ^ (l₂.val + 1))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
          rw [mul_comm ((-1 : k) ^ (l₂.val + 1))]
        have hxj0 : (x.tuple j ∘ Fin.cast hj.symm) = xj := rfl
        rw [hxj0]
        change (_ + _) + (_ + _) = _
        rw [hswap]; abel
      rw [hA, hB, hsign_opp, neg_smul, neg_add_cancel]

theorem tensorBarDiff_comp_tensorBarDiff (m : ℕ) :
    tensorBarDiff k H p (m + 1) ≫ tensorBarDiff k H p m = 0 := by
  rw [tensorBarDiff_eq_sum_coord, tensorBarDiff_eq_sum_coord, Preadditive.sum_comp]
  simp_rw [Preadditive.comp_sum]
  let T : Fin p → Fin p →
      (free k (Fin p → H) (TensorBarIdx H p (m + 2)) ⟶ free k (Fin p → H) (TensorBarIdx H p m)) :=
    fun i j ↦ coordBarDiff k H p (m + 1) i ≫ coordBarDiff k H p m j
  change ∑ i : Fin p, ∑ j : Fin p, T i j = 0
  have hsplit : ∑ i : Fin p, ∑ j : Fin p, T i j =
      ∑ i : Fin p, (∑ j ∈ Finset.univ.filter (i < ·), (T i j + T j i) + T i i) := by
    have hpair : ∑ i : Fin p, ∑ j : Fin p, T i j =
        (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), T i j) +
        (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· < i), T i j) +
        (∑ i : Fin p, T i i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (Finset.univ : Finset (Fin p)) =
          Finset.univ.filter (i < ·) ∪ (Finset.univ.filter (· < i) ∪ {i}) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          Finset.mem_singleton, true_iff]; exact lt_trichotomy i j |> fun h ↦ by
            rcases h with h | rfl | h <;> tauto
      have hd1 : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i) ∪ {i}) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton] at hj1 hj2
        rcases hj2 with hj2 | rfl
        · exact lt_asymm hj1 hj2
        · exact lt_irrefl _ hj1
      have hd2 : Disjoint (Finset.univ.filter (· < i)) {i} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]; intro h; exact lt_irrefl _ h.2
      conv_lhs => rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      abel
    have hswap : ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· < i), T i j =
        ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (i < ·), T j i := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hpair, hswap, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
  rw [hsplit]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  dsimp only [T]
  rw [coordBarDiff_comp_self k H p m i, add_zero]
  refine Finset.sum_eq_zero fun j hj ↦ coordBarDiff_anticomm k H p m (Finset.mem_filter.1 hj).2

/-- Augmentation `B_0(H)^{⊗ p} ⟶ k` (`\label{def:sct-wrc-tensorbar}`). -/
@[expose] def tensorBarAug :
    free k (Fin p → H) (TensorBarIdx H p 0) ⟶ Rep.trivial k (Fin p → H) k :=
  freeLift k (Fin p → H) (Rep.trivial k (Fin p → H) k) fun _ ↦ (1 : k)

@[simp] theorem tensorBarAug_single_one (x : TensorBarIdx H p 0) :
    (tensorBarAug k H p).hom (Finsupp.single x (MonoidAlgebra.single 1 (1 : k))) = 1 := by
  simp [tensorBarAug]

@[simp] theorem tensorBarAug_single (x : TensorBarIdx H p 0) (g : Fin p → H) (c : k) :
    (tensorBarAug k H p).hom (Finsupp.single x (MonoidAlgebra.single g c)) = c := by
  have hs : Finsupp.single x (MonoidAlgebra.single g c) =
      c • (free k (Fin p → H) (TensorBarIdx H p 0)).ρ g
        (Finsupp.single x (MonoidAlgebra.single 1 1)) := by
    simp [Rep.free, Representation.ofMulAction_single, Finsupp.smul_single,
      MonoidAlgebra.smul_single]
  rw [hs, map_smul, Rep.hom_comm_apply, tensorBarAug_single_one]
  simp

lemma tensorBarDiff_zero_comp_aug :
    tensorBarDiff k H p 0 ≫ tensorBarAug k H p = 0 := by
  refine free_ext _ _ _ _ _ fun x ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom, tensorBarDiff_single]
  change (tensorBarAug k H p).hom _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · have hn0 : x.deg i = 1 := by
      have hle : x.deg i ≤ ∑ j : Fin p, x.deg j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hs := x.sum_deg; omega
    have hact : ∀ (y : TensorBarIdx H p 0) (g : Fin p → H) (c : k),
        (tensorBarAug k H p).hom (Finsupp.single y (MonoidAlgebra.single g c)) = c := fun y g c ↦ by
      have hs : Finsupp.single y (MonoidAlgebra.single g c) =
          c • (free k (Fin p → H) (TensorBarIdx H p 0)).ρ g
            (Finsupp.single y (MonoidAlgebra.single 1 1)) := by
        simp [Rep.free, Representation.ofMulAction_single, Finsupp.smul_single,
          MonoidAlgebra.smul_single]
      rw [hs, map_smul, Rep.hom_comm_apply]; simp [tensorBarAug]
    have hlen : x.deg i - 1 = 0 := by omega
    rw [map_smul, map_add, map_sum, hact]
    have hsum1 : ∑ j : Fin (x.deg i - 1 + 1), (tensorBarAug k H p).hom
        (Finsupp.single (updateBarIdx x i (by omega)
            (j.contractNth (· * ·) (x.tuple i ∘ Fin.cast (by omega))))
          (MonoidAlgebra.single (1 : Fin p → H) ((-1 : k) ^ (j.val + 1)))) =
        -1 := by
      have heq : x.deg i - 1 + 1 = 1 := by omega
      rw [← Equiv.sum_comp (finCongr heq.symm), Fin.sum_univ_one]
      rw [hact]; simp
    rw [hsum1, add_neg_cancel, smul_zero]
  · simp

/-- The base tensor bar complex `B_•(H)^{⊗ p}` in `Rep k (Fin p → H)`
(`\label{def:sct-wrc-tensorbar}`). -/
@[expose] def tensorBarComplex : ChainComplex (Rep k (Fin p → H)) ℕ :=
  ChainComplex.of (fun m ↦ free k (Fin p → H) (TensorBarIdx H p m))
    (tensorBarDiff k H p) (tensorBarDiff_comp_tensorBarDiff k H p)

/-- Augmentation chain map `tensorBarComplex ⟶ single₀ k`
(`\label{thm:sct-wrc-tensorbar-res}`). -/
@[expose] def tensorBarAugToSingle₀ :
    tensorBarComplex k H p ⟶ (ChainComplex.single₀ _).obj (Rep.trivial k (Fin p → H) k) :=
  ((tensorBarComplex k H p).toSingle₀Equiv _).symm
    ⟨tensorBarAug k H p, tensorBarDiff_zero_comp_aug k H p⟩

end TensorBarComplex

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathTensorBar`:
1. `orderOf (cycGen 3) = 3` and `Nat.card (Cyc 5) = 5`;
2. `shiftDegSignPow` at `p = 3` returns `1` on `![1, 2, 1]`;
3. Sharpness: `tensorBarDiff 0 ≫ tensorBarAug = 0` for `H = Cyc 2`, `p = 2`, `k = ZMod 2`. -/
theorem ground_and_sharpness_wreathTensorBar :
    orderOf (cycGen 3) = 3 ∧
      Nat.card (Cyc 5) = 5 ∧
      shiftDegSignPow (by omega : 0 < 3) 3 ![1, 2, 1] = 1 ∧
      tensorBarDiff (ZMod 2) (Cyc 2) 2 0 ≫ tensorBarAug (ZMod 2) (Cyc 2) 2 = 0 :=
  ⟨orderOf_cycGen 3, natCard_cyc 5, shiftDegSignPow_p (by omega) _,
    tensorBarDiff_zero_comp_aug (ZMod 2) (Cyc 2) 2⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
