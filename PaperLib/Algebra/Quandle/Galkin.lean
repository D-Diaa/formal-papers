/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quandle.Symmetric.Duality
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Galkin Quandles

Develops the Galkin quandle `Quandle.Galkin A c` over an additive abelian group `A` with parameter
`c : A` on the carrier `ZMod 3 × A`, establishing its quandle axioms, faithfulness, connectedness,
involutivity criterion (`c = 0`), unconditional self-duality, complete classification of good
involutions (`c + c = 0`), the corresponding symmetric rack `SymmetricRack.galkin`, and finite
connected witnesses of orders `6` and `9`.

## Main definitions

* `Quandle.Galkin.mu`, `Quandle.Galkin.tau`: auxiliary cocycle functions on `ZMod 3` defining the
  Galkin quandle action.
* `Quandle.Galkin`, `Quandle.Galkin.mk`, `Quandle.Galkin.equiv`, `Quandle.Galkin.instQuandle`:
  carrier type, constructor, equivalence to `ZMod 3 × A`, and quandle instance.
* `Quandle.Galkin.antiPerm`, `Quandle.Galkin.goodPerm`, `SymmetricRack.galkin`: canonical
  involutive antiautomorphism, candidate good involution, and symmetric rack packaging when
  `c + c = 0`.

## Main results

* `Quandle.Galkin.act_eq`, `Quandle.Galkin.invAct_eq`, `Quandle.Galkin.act_mk`,
  `Quandle.Galkin.invAct_mk`, `Quandle.card_galkin`, `Quandle.natCard_galkin`: action formulas
  and cardinality formulas (`3 * |A|`).
* `Quandle.isFaithful_galkin`, `Quandle.isConnected_galkin`, `Quandle.isInvolutory_galkin_iff`,
  `Quandle.antiPerm_mem_anti`, `Quandle.isSelfDual_galkin`: faithfulness, connectedness,
  involutivity criterion, and unconditional self-duality.
* `Quandle.Galkin.goodPerm_mem_good_iff`, `Quandle.good_galkin_eq_singleton`,
  `Quandle.good_galkin_eq_empty`, `Quandle.good_galkin_eq`, `Quandle.good_galkin_nonempty_iff`:
  complete classification of good involutions of `Quandle.Galkin A c`.
* `Quandle.exists_connected_noninvolutory_symmetric_galkin`,
  `Quandle.exists_selfDual_galkin_good_empty`: finite faithful connected witnesses of orders `6`
  and `9`.

## Tags

quandle, rack, Galkin quandle, symmetric rack, good involution, self-duality
-/

public section

open scoped Quandles

universe u

namespace Quandle

/-- Carrier of the Galkin quandle `Galkin A c` over an additive abelian group `A` with parameter
`c : A`, modeled on `ZMod 3 × A`. -/
@[ext]
structure Galkin (A : Type u) [AddCommGroup A] (c : A) where
  /-- Wraps a pair `(x, a) : ZMod 3 × A` into `Quandle.Galkin A c`. -/
  ofProd ::
  /-- Extracts the underlying coordinate pair in `ZMod 3 × A`. -/
  val : ZMod 3 × A

namespace Galkin

section Aux

private theorem zmod3_cases (n : ZMod 3) : n = 0 ∨ n = 1 ∨ n = 2 := by
  revert n; decide

/-- Auxiliary scalar coefficient `Galkin.mu : ZMod 3 → ℤ` taking value `2` at `0` and `-1` at
`1, 2`. -/
def mu (n : ZMod 3) : ℤ := if n = 0 then 2 else -1

/-- Definitional unfolding of `Quandle.Galkin.mu`. -/
theorem mu_def (n : ZMod 3) : mu n = if n = 0 then 2 else -1 := by rfl

/-- Value of `Quandle.Galkin.mu` at `0`. -/
@[simp, grind =] theorem mu_zero : mu 0 = 2 := by simp [mu]

/-- Value of `Quandle.Galkin.mu` at `1`. -/
@[simp, grind =] theorem mu_one : mu 1 = -1 := by simp [mu]

/-- Value of `Quandle.Galkin.mu` at `2`. -/
@[simp, grind =] theorem mu_two : mu 2 = -1 := by
  rw [mu_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

/-- `Quandle.Galkin.mu` is an even function on `ZMod 3`. -/
@[simp] theorem mu_neg (n : ZMod 3) : mu (-n) = mu n := by
  rcases zmod3_cases n with rfl | rfl | rfl
  · simp
  · have h : -(1 : ZMod 3) = 2 := by decide
    simp [h]
  · have h : -(2 : ZMod 3) = 1 := by decide
    simp [h]

private theorem mu_sub_comm (x y : ZMod 3) : mu (x - y) = mu (y - x) := by
  rw [← neg_sub y x, mu_neg]

/-- Auxiliary translation cocycle `Galkin.tau c : ZMod 3 → A` taking value `c` at `2` and `0`
elsewhere. -/
def tau {A : Type u} [Zero A] (c : A) (n : ZMod 3) : A := if n = 2 then c else 0

/-- Definitional unfolding of `Quandle.Galkin.tau`. -/
theorem tau_def {A : Type u} [Zero A] (c : A) (n : ZMod 3) :
    tau c n = if n = 2 then c else 0 := by rfl

/-- Value of `Quandle.Galkin.tau c` at `0`. -/
@[simp, grind =] theorem tau_zero {A : Type u} [Zero A] (c : A) : tau c 0 = 0 := by
  rw [tau_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

/-- Value of `Quandle.Galkin.tau c` at `1`. -/
@[simp, grind =] theorem tau_one {A : Type u} [Zero A] (c : A) : tau c 1 = 0 := by
  rw [tau_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

/-- Value of `Quandle.Galkin.tau c` at `2`. -/
@[simp, grind =] theorem tau_two {A : Type u} [Zero A] (c : A) : tau c 2 = c := by simp [tau]

/-- `Quandle.Galkin.tau` vanishes identically when the parameter is `0`. -/
@[simp] theorem tau_zero_left {A : Type u} [Zero A] (n : ZMod 3) : tau (0 : A) n = 0 := by
  rw [tau_def]; split_ifs <;> rfl

end Aux

section Carrier

section

variable {A : Type u} [AddCommGroup A] {c : A}

/-- Extracting `.val` after `Quandle.Galkin.ofProd` recovers the pair. -/
@[simp] theorem val_ofProd (p : ZMod 3 × A) : (ofProd p : Galkin A c).val = p := by rfl

/-- Wrapping `p.val` via `Quandle.Galkin.ofProd` recovers `p`. -/
@[simp] theorem ofProd_val (p : Galkin A c) : ofProd p.val = p := by rfl

/-- Convenience constructor `Galkin.mk x a` wrapping `(x, a) : ZMod 3 × A`. -/
def mk (x : ZMod 3) (a : A) : Galkin A c := ofProd (x, a)

/-- Definitional unfolding of `Quandle.Galkin.mk`. -/
theorem mk_def (x : ZMod 3) (a : A) : (mk x a : Galkin A c) = ofProd (x, a) := by rfl

/-- Underlying pair of `Quandle.Galkin.mk x a`. -/
@[simp, grind =] theorem val_mk (x : ZMod 3) (a : A) : (mk x a : Galkin A c).val = (x, a) := by
  rfl

/-- Reconstructing `p : Galkin A c` from its coordinates via `Galkin.mk`. -/
@[simp] theorem mk_val (p : Galkin A c) : mk p.val.1 p.val.2 = p := by rfl

/-- Injectivity characterization for `Quandle.Galkin.mk`. -/
@[simp] theorem mk_inj {x₁ x₂ : ZMod 3} {a₁ a₂ : A} :
    (mk x₁ a₁ : Galkin A c) = mk x₂ a₂ ↔ x₁ = x₂ ∧ a₁ = a₂ := by
  simp [mk_def, Prod.ext_iff]

end

/-- Canonical bijection between `Quandle.Galkin A c` and `ZMod 3 × A`. -/
def equiv (A : Type u) [AddCommGroup A] (c : A) : Galkin A c ≃ ZMod 3 × A :=
  ⟨val, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩

section

variable {A : Type u} [AddCommGroup A] {c : A}

/-- Evaluation of `Quandle.Galkin.equiv A c`. -/
@[simp, grind =] theorem equiv_apply (p : Galkin A c) : equiv A c p = p.val := by rfl

/-- Evaluation of `(Quandle.Galkin.equiv A c).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (p : ZMod 3 × A) :
    (equiv A c).symm p = ofProd p := by rfl

/-- `Quandle.Galkin A c` is always nonempty (`mk 0 0`). -/
instance instNonempty : Nonempty (Galkin A c) := ⟨mk 0 0⟩

/-- `Quandle.Galkin A c` is inhabited by `mk 0 0`. -/
instance instInhabited : Inhabited (Galkin A c) := ⟨mk 0 0⟩

/-- `Quandle.Galkin A c` is always nontrivial (`mk 0 0 ≠ mk 1 0`). -/
instance instNontrivial : Nontrivial (Galkin A c) :=
  ⟨⟨mk 0 0, mk 1 0, fun h ↦ by
    have h01 : (0 : ZMod 3) = 1 := (mk_inj.mp h).1
    exact absurd h01 (by decide)⟩⟩

/-- `Quandle.Galkin A c` is finite whenever `A` is finite. -/
instance instFinite [Finite A] : Finite (Galkin A c) :=
  Finite.of_equiv (ZMod 3 × A) (equiv A c).symm

/-- `Quandle.Galkin A c` carries a canonical `Fintype` structure whenever `A` does. -/
instance instFintype [Fintype A] : Fintype (Galkin A c) :=
  Fintype.ofEquiv (ZMod 3 × A) (equiv A c).symm

/-- `Quandle.Galkin A c` inherits decidable equality from `A`. -/
instance instDecidableEq [DecidableEq A] : DecidableEq (Galkin A c) :=
  (equiv A c).decidableEq

end

end Carrier

section QuandleInstance

private theorem mu_distrib_zmod3 :
    ∀ u v : ZMod 3, mu (2 * v - u) = -mu u + mu (v - u) * mu v := by
  decide

private theorem tau_distrib_zmod3 {A : Type u} [AddCommGroup A] (c : A) (u v : ZMod 3) :
    -tau c (u - v) + tau c (2 * v - u) =
      -tau c u + mu (v - u) • tau c v + tau c (v - u) := by
  rcases zmod3_cases u with rfl | rfl | rfl <;>
    rcases zmod3_cases v with rfl | rfl | rfl <;>
    simp [show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
      show (1 : ZMod 3) - 2 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide,
      show (2 : ZMod 3) * 2 - 0 = 1 by decide, show (2 : ZMod 3) * 2 - 1 = 0 by decide,
      show (2 : ZMod 3) * 2 - 2 = 2 by decide, two_zsmul]

/-- Quandle structure on `Quandle.Galkin A c`. -/
instance instQuandle {A : Type u} [AddCommGroup A] {c : A} : Quandle (Galkin A c) where
  act p q :=
    ofProd (2 * p.val.1 - q.val.1,
      -q.val.2 + mu (q.val.1 - p.val.1) • p.val.2 + tau c (q.val.1 - p.val.1))
  invAct p q :=
    ofProd (2 * p.val.1 - q.val.1,
      -q.val.2 + mu (p.val.1 - q.val.1) • p.val.2 + tau c (p.val.1 - q.val.1))
  self_distrib {p q r} := by
    obtain ⟨⟨z, d⟩⟩ := p
    obtain ⟨⟨y, b⟩⟩ := q
    obtain ⟨⟨x, a⟩⟩ := r
    apply Galkin.ext
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      have h1 : (2 * z - x) - (2 * z - y) = y - x := by ring
      have h2 : 2 * y - x - z = 2 * (y - z) - (x - z) := by ring
      have h3 : x - y = (x - z) - (y - z) := by ring
      have h4 : y - x = (y - z) - (x - z) := by ring
      rw [h1, neg_add, neg_add, neg_neg, neg_add, neg_add, neg_neg, smul_add, smul_add,
        smul_neg, ← mul_smul, h2, mu_distrib_zmod3 (x - z) (y - z),
        show mu ((y - z) - (x - z)) = mu (x - y) by rw [← h4, ← neg_sub x y, mu_neg]]
      have ht := tau_distrib_zmod3 c (x - z) (y - z)
      rw [← h3, ← h4, ← h2] at ht
      calc
        a + -(mu (x - y) • b) + -(tau c (x - y)) +
            (-mu (x - z) + mu (x - y) * mu (y - z)) • d + tau c (2 * (y - z) - (x - z))
          = a - mu (x - y) • b +
              ((-tau c (x - y) + tau c (2 * (y - z) - (x - z))) - mu (x - z) • d +
                (mu (x - y) * mu (y - z)) • d) := by
              rw [add_smul, neg_smul]; abel
        _ = a - mu (x - y) • b +
              ((-tau c (x - z) + mu (y - x) • tau c (y - z) + tau c (y - x)) -
                mu (x - z) • d + (mu (y - x) * mu (y - z)) • d) := by
              rw [← h2, ht, show mu (x - y) = mu (y - x) by rw [← neg_sub y x, mu_neg]]
        _ = a + -(mu (x - z) • d) + -(tau c (x - z)) +
              (-(mu (y - x) • b) + (mu (y - x) * mu (y - z)) • d +
                mu (y - x) • tau c (y - z)) + tau c (y - x) := by
              rw [show mu (x - y) = mu (y - x) by rw [← neg_sub y x, mu_neg]]
              abel
  left_inv p q := by
    obtain ⟨⟨y, b⟩⟩ := p
    obtain ⟨⟨x, a⟩⟩ := q
    apply Galkin.ext
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      have hsub : y - (2 * y - x) = x - y := by ring
      rw [hsub]
      abel
  right_inv p q := by
    obtain ⟨⟨y, b⟩⟩ := p
    obtain ⟨⟨x, a⟩⟩ := q
    apply Galkin.ext
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      have hsub : 2 * y - x - y = y - x := by ring
      rw [hsub]
      abel
  fix {p} := by
    obtain ⟨⟨x, a⟩⟩ := p
    apply Galkin.ext
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      rw [sub_self, mu_zero, tau_zero, two_zsmul]
      abel

/-- Forward quandle action formula on `Quandle.Galkin A c`. -/
@[simp, grind =] theorem act_eq {A : Type u} [AddCommGroup A] {c : A} (p q : Galkin A c) :
    p ◃ q = mk (2 * p.val.1 - q.val.1)
      (-q.val.2 + mu (q.val.1 - p.val.1) • p.val.2 + tau c (q.val.1 - p.val.1)) := by rfl

/-- Inverse quandle action formula on `Quandle.Galkin A c`. -/
@[simp, grind =] theorem invAct_eq {A : Type u} [AddCommGroup A] {c : A} (p q : Galkin A c) :
    p ◃⁻¹ q = mk (2 * p.val.1 - q.val.1)
      (-q.val.2 + mu (p.val.1 - q.val.1) • p.val.2 + tau c (p.val.1 - q.val.1)) := by rfl

/-- Coordinate form of `mk y b ◃ mk x a` in `Quandle.Galkin A c`. -/
theorem act_mk {A : Type u} [AddCommGroup A] {c : A} (y x : ZMod 3) (b a : A) :
    (mk y b : Galkin A c) ◃ mk x a =
      mk (2 * y - x) (-a + mu (x - y) • b + tau c (x - y)) := by rfl

/-- Coordinate form of `mk y b ◃⁻¹ mk x a` in `Quandle.Galkin A c`. -/
theorem invAct_mk {A : Type u} [AddCommGroup A] {c : A} (y x : ZMod 3) (b a : A) :
    (mk y b : Galkin A c) ◃⁻¹ mk x a =
      mk (2 * y - x) (-a + mu (y - x) • b + tau c (y - x)) := by rfl

end QuandleInstance

end Galkin

section Cardinality

/-- Finite cardinality of `Quandle.Galkin A c` equals `3 * Fintype.card A`. -/
theorem card_galkin (A : Type u) [AddCommGroup A] [Fintype A] (c : A) :
    Fintype.card (Galkin A c) = 3 * Fintype.card A := by
  rw [Fintype.card_congr (Galkin.equiv A c), Fintype.card_prod, ZMod.card]

/-- Cardinality `Nat.card (Quandle.Galkin A c)` equals `3 * Nat.card A`. -/
theorem natCard_galkin (A : Type u) [AddCommGroup A] (c : A) :
    Nat.card (Galkin A c) = 3 * Nat.card A := by
  rw [Nat.card_congr (Galkin.equiv A c), Nat.card_prod, Nat.card_zmod]

end Cardinality

section StructureProperties

private theorem zmod3_two_mul_injective : ∀ x y : ZMod 3, 2 * x = 2 * y → x = y := by
  decide

/-- Every Galkin quandle `Quandle.Galkin A c` is faithful. -/
theorem isFaithful_galkin (A : Type u) [AddCommGroup A] (c : A) :
    Rack.IsFaithful (Galkin A c) := by
  rw [Rack.isFaithful_iff]
  intro p q hpq
  have hfst0 := congrArg (fun z : Galkin A c ↦ z.val.1) (hpq (Galkin.mk 0 0))
  simp only [Galkin.act_eq, Galkin.val_mk, sub_zero] at hfst0
  have hfst : p.val.1 = q.val.1 := zmod3_two_mul_injective p.val.1 q.val.1 hfst0
  have hsnd := congrArg (fun z : Galkin A c ↦ z.val.2) (hpq (Galkin.mk (p.val.1 + 1) 0))
  have hp1 : p.val.1 + 1 - p.val.1 = 1 := by abel
  have hq1 : p.val.1 + 1 - q.val.1 = 1 := by rw [hfst]; abel
  simp only [Galkin.act_eq, Galkin.val_mk, hp1, hq1, Galkin.mu_one, Galkin.tau_one,
    neg_zero, zero_add, add_zero, neg_one_zsmul] at hsnd
  exact Galkin.ext (Prod.ext hfst (neg_inj.mp hsnd))

private theorem exists_innerAutSubgroup_mk_zero_apply {A : Type u} [AddCommGroup A] (c : A)
    (y : Galkin A c) :
    ∃ g ∈ Rack.innerAutSubgroup (Galkin A c), g (Galkin.mk 0 0) = y := by
  obtain ⟨⟨x, a⟩⟩ := y
  have h0b : ∀ b : A,
      ((Rack.innerAut (Galkin.mk 1 0 : Galkin A c))⁻¹ *
          Rack.innerAut (Galkin.mk 1 b : Galkin A c))
        (Galkin.mk 0 0) = Galkin.mk 0 b := by
    intro b
    rw [ShelfEquiv.mul_apply, Rack.innerAut_apply, Rack.innerAut_inv_apply, Galkin.act_mk,
      Galkin.invAct_mk]
    have h01 : (0 : ZMod 3) - 1 = 2 := by decide
    have h12 : (1 : ZMod 3) - (2 * 1 - 0) = 2 := by decide
    have h212 : 2 * (1 : ZMod 3) - (2 * 1 - 0) = 0 := by decide
    rw [h01, h12, h212, Galkin.mu_two, Galkin.tau_two, neg_zero, zero_add, neg_one_zsmul,
      smul_zero, add_zero]
    exact Galkin.ext (Prod.ext rfl (by rw [neg_add, neg_neg, neg_add_cancel_right]))
  rcases Galkin.zmod3_cases x with rfl | rfl | rfl
  · refine ⟨(Rack.innerAut (Galkin.mk 1 0 : Galkin A c))⁻¹ * Rack.innerAut (Galkin.mk 1 a),
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup _))
        (Rack.innerAut_mem_innerAutSubgroup _), h0b a⟩
  · refine ⟨Rack.innerAut (Galkin.mk 2 0 : Galkin A c) *
        ((Rack.innerAut (Galkin.mk 1 0 : Galkin A c))⁻¹ * Rack.innerAut (Galkin.mk 1 (-a))),
      Subgroup.mul_mem _ (Rack.innerAut_mem_innerAutSubgroup _)
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup _))
          (Rack.innerAut_mem_innerAutSubgroup _)), ?_⟩
    rw [ShelfEquiv.mul_apply, h0b (-a), Rack.innerAut_apply, Galkin.act_mk]
    have h02 : (0 : ZMod 3) - 2 = 1 := by decide
    have h220 : 2 * (2 : ZMod 3) - 0 = 1 := by decide
    rw [h02, h220, Galkin.mu_one, Galkin.tau_one, smul_zero, add_zero, add_zero, neg_neg]
    rfl
  · refine ⟨Rack.innerAut (Galkin.mk 1 (c - a)), Rack.innerAut_mem_innerAutSubgroup _, ?_⟩
    rw [Rack.innerAut_apply, Galkin.act_mk]
    have h01 : (0 : ZMod 3) - 1 = 2 := by decide
    have h210 : 2 * (1 : ZMod 3) - 0 = 2 := by decide
    rw [h01, h210, Galkin.mu_two, Galkin.tau_two, neg_zero, zero_add, neg_one_zsmul, neg_sub,
      sub_add_cancel]
    rfl

/-- Every Galkin quandle `Quandle.Galkin A c` is connected (`Rack.IsConnected`). -/
theorem isConnected_galkin (A : Type u) [AddCommGroup A] (c : A) :
    Rack.IsConnected (Galkin A c) := by
  rw [Rack.isConnected_iff]
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  obtain ⟨g₁, hg₁, hx⟩ := exists_innerAutSubgroup_mk_zero_apply c x
  obtain ⟨g₂, hg₂, hy⟩ := exists_innerAutSubgroup_mk_zero_apply c y
  refine ⟨⟨g₂ * g₁⁻¹, Subgroup.mul_mem _ hg₂ (Subgroup.inv_mem _ hg₁)⟩, ?_⟩
  change (g₂ * g₁⁻¹) x = y
  rw [ShelfEquiv.mul_apply, ← hx, ShelfEquiv.inv_apply_self, hy]

/-- `Quandle.Galkin A c` is involutory if and only if `c = 0`. -/
theorem isInvolutory_galkin_iff (A : Type u) [AddCommGroup A] (c : A) :
    Rack.IsInvolutory (Galkin A c) ↔ c = 0 := by
  rw [Rack.isInvolutory_iff_invAct_eq_act]
  refine ⟨fun h ↦ ?_, fun hc p q ↦ ?_⟩
  · have h02 := congrArg (fun z : Galkin A c ↦ z.val.2)
      (h (Galkin.mk 0 0) (Galkin.mk 2 0))
    simp only [Galkin.invAct_mk, Galkin.act_mk, Galkin.val_mk] at h02
    have h02' : (0 : ZMod 3) - 2 = 1 := by decide
    have h20' : (2 : ZMod 3) - 0 = 2 := by decide
    rw [h02', h20', Galkin.mu_one, Galkin.mu_two, Galkin.tau_one, Galkin.tau_two,
      smul_zero, neg_zero, zero_add, add_zero, zero_add] at h02
    exact h02.symm
  · subst hc
    simp only [Galkin.invAct_eq, Galkin.act_eq, Galkin.tau_zero_left]
    rw [Galkin.mu_sub_comm p.val.1 q.val.1]

namespace Galkin

/-- Canonical involutive antiautomorphism `(x, a) ↦ (-x, a)` on `Quandle.Galkin A c`. -/
def antiPerm (A : Type u) [AddCommGroup A] (c : A) : Equiv.Perm (Galkin A c) where
  toFun p := mk (-p.val.1) p.val.2
  invFun p := mk (-p.val.1) p.val.2
  left_inv p := Galkin.ext (Prod.ext (neg_neg p.val.1) rfl)
  right_inv p := Galkin.ext (Prod.ext (neg_neg p.val.1) rfl)

/-- Evaluation of `Quandle.Galkin.antiPerm`. -/
@[simp, grind =] theorem antiPerm_apply (A : Type u) [AddCommGroup A] (c : A) (p : Galkin A c) :
    antiPerm A c p = mk (-p.val.1) p.val.2 := by rfl

/-- Coordinate evaluation of `Quandle.Galkin.antiPerm`. -/
theorem antiPerm_mk (A : Type u) [AddCommGroup A] (c : A) (x : ZMod 3) (a : A) :
    antiPerm A c (mk x a) = mk (-x) a := by rfl

/-- `Quandle.Galkin.antiPerm A c` is involutive. -/
theorem antiPerm_involutive (A : Type u) [AddCommGroup A] (c : A) :
    Function.Involutive (antiPerm A c) := fun p ↦
  Galkin.ext (Prod.ext (neg_neg p.val.1) rfl)

end Galkin

/-- `Quandle.Galkin.antiPerm A c` is a rack antiautomorphism of `Quandle.Galkin A c`. -/
theorem antiPerm_mem_anti (A : Type u) [AddCommGroup A] (c : A) :
    Galkin.antiPerm A c ∈ Rack.Anti (Galkin A c) := by
  rw [Rack.mem_anti_iff, Rack.isAntiAut_iff]
  intro p q
  apply Galkin.ext
  apply Prod.ext
  · simp only [Galkin.antiPerm_apply, Galkin.act_eq, Galkin.invAct_eq, Galkin.val_mk]
    ring
  · simp only [Galkin.antiPerm_apply, Galkin.act_eq, Galkin.invAct_eq, Galkin.val_mk]
    have hsub : -p.val.1 - -q.val.1 = q.val.1 - p.val.1 := by abel
    rw [hsub]

/-- Every Galkin quandle `Quandle.Galkin A c` is self-dual (`Rack.IsSelfDual`). -/
theorem isSelfDual_galkin (A : Type u) [AddCommGroup A] (c : A) :
    Rack.IsSelfDual (Galkin A c) :=
  Rack.isSelfDual_iff.mpr ⟨Galkin.antiPerm A c, Rack.mem_anti_iff.mp (antiPerm_mem_anti A c)⟩

end StructureProperties

section GoodInvolutions

namespace Galkin

/-- Candidate good involution `(x, a) ↦ (x, a + c)` on `Quandle.Galkin A c`. -/
def goodPerm (A : Type u) [AddCommGroup A] (c : A) : Equiv.Perm (Galkin A c) where
  toFun p := mk p.val.1 (p.val.2 + c)
  invFun p := mk p.val.1 (p.val.2 - c)
  left_inv p := Galkin.ext (Prod.ext rfl (add_sub_cancel_right p.val.2 c))
  right_inv p := Galkin.ext (Prod.ext rfl (sub_add_cancel p.val.2 c))

/-- Evaluation of `Quandle.Galkin.goodPerm`. -/
@[simp, grind =] theorem goodPerm_apply (A : Type u) [AddCommGroup A] (c : A) (p : Galkin A c) :
    goodPerm A c p = mk p.val.1 (p.val.2 + c) := by rfl

/-- Evaluation of `(Quandle.Galkin.goodPerm A c).symm`. -/
@[simp, grind =] theorem goodPerm_symm_apply (A : Type u) [AddCommGroup A] (c : A)
    (p : Galkin A c) : (goodPerm A c).symm p = mk p.val.1 (p.val.2 - c) := by rfl

/-- Coordinate evaluation of `Quandle.Galkin.goodPerm`. -/
theorem goodPerm_mk (A : Type u) [AddCommGroup A] (c : A) (x : ZMod 3) (a : A) :
    goodPerm A c (mk x a) = mk x (a + c) := by rfl

/-- `Quandle.Galkin.goodPerm A c` is involutive if and only if `c + c = 0`. -/
theorem goodPerm_involutive_iff (A : Type u) [AddCommGroup A] (c : A) :
    Function.Involutive (goodPerm A c) ↔ c + c = 0 := by
  refine ⟨fun h ↦ ?_, fun hc p ↦ ?_⟩
  · have h0 := congrArg (fun z : Galkin A c ↦ z.val.2) (h (mk 0 0))
    simpa [goodPerm_apply, zero_add] using h0
  · apply Galkin.ext
    apply Prod.ext
    · rfl
    · simp only [goodPerm_apply, val_mk]
      rw [add_assoc, hc, add_zero]

private theorem zsmul_mu_add_tau {A : Type u} [AddCommGroup A] {c : A} (hc : c + c = 0)
    (d : ZMod 3) : mu d • c + tau c d = tau c (-d) := by
  have hneg : -c = c := (eq_neg_of_add_eq_zero_right hc).symm
  rcases zmod3_cases d with rfl | rfl | rfl
  · simp [two_zsmul, hc]
  · have h1 : -(1 : ZMod 3) = 2 := by decide
    simp [h1, hneg]
  · have h2 : -(2 : ZMod 3) = 1 := by decide
    simp [h2]

/-- `Quandle.Galkin.goodPerm A c` is a good involution of `Quandle.Galkin A c` if and only if
`c + c = 0`. -/
theorem goodPerm_mem_good_iff (A : Type u) [AddCommGroup A] (c : A) :
    goodPerm A c ∈ Rack.Good (Galkin A c) ↔ c + c = 0 := by
  rw [Rack.mem_good_iff, Rack.isGoodInvolution_iff]
  refine ⟨fun h ↦ (goodPerm_involutive_iff A c).mp h.1, fun hc ↦ ?_⟩
  have hneg : -c = c := (eq_neg_of_add_eq_zero_right hc).symm
  refine ⟨(goodPerm_involutive_iff A c).mpr hc, fun p q ↦ ?_, fun p q ↦ ?_⟩
  · apply Galkin.ext
    apply Prod.ext
    · rfl
    · simp only [goodPerm_apply, act_eq, val_mk, neg_add, hneg]
      abel
  · apply Galkin.ext
    apply Prod.ext
    · rfl
    · simp only [act_eq, invAct_eq, goodPerm_apply, val_mk, smul_add]
      rw [show q.val.1 - p.val.1 = -(p.val.1 - q.val.1) by abel, mu_neg,
        ← zsmul_mu_add_tau hc (p.val.1 - q.val.1)]
      abel

/-- `Quandle.Galkin.goodPerm A c` is a good involution of `Quandle.Galkin A c` if and only if
`2 • c = 0`. -/
theorem goodPerm_mem_good_iff_two_nsmul (A : Type u) [AddCommGroup A] (c : A) :
    goodPerm A c ∈ Rack.Good (Galkin A c) ↔ 2 • c = 0 := by
  rw [goodPerm_mem_good_iff, two_nsmul]

end Galkin

private theorem eq_goodPerm_and_add_self_of_mem_good {A : Type u} [AddCommGroup A] {c : A}
    {ρ : Equiv.Perm (Galkin A c)} (hρ : ρ ∈ Rack.Good (Galkin A c)) :
    ρ = Galkin.goodPerm A c ∧ c + c = 0 := by
  have hgood (x y : Galkin A c) : ρ x ◃ y = x ◃⁻¹ y :=
    (Rack.mem_good_iff.mp hρ).symm_act_eq_invAct y x
  have hpoint : ∀ p : Galkin A c, ρ p = Galkin.goodPerm A c p ∧ c + c = 0 := by
    intro p
    -- Step 1: evaluate at `(0, 0)` to fix the `ZMod 3` coordinate of `ρ p`.
    have hfst0 := congrArg (fun z : Galkin A c ↦ z.val.1) (hgood p (Galkin.mk 0 0))
    simp only [Galkin.act_eq, Galkin.invAct_eq, Galkin.val_mk, sub_zero] at hfst0
    have hfst : (ρ p).val.1 = p.val.1 := zmod3_two_mul_injective (ρ p).val.1 p.val.1 hfst0
    -- Step 2: evaluate at `(p.1 + 1, 0)` and `(p.1 + 2, 0)` to obtain `(ρ p).2 = p.2 ± c`.
    have hsub1a : p.val.1 + 1 - (ρ p).val.1 = 1 := by rw [hfst]; abel
    have hsub1b : p.val.1 - (p.val.1 + 1) = 2 := by
      have : p.val.1 - (p.val.1 + 1) = (-1 : ZMod 3) := by abel
      rw [this]; decide
    have hsnd1 := congrArg (fun z : Galkin A c ↦ z.val.2)
      (hgood p (Galkin.mk (p.val.1 + 1) 0))
    simp only [Galkin.act_eq, Galkin.invAct_eq, Galkin.val_mk, hsub1a, hsub1b,
      Galkin.mu_one, Galkin.mu_two, Galkin.tau_one, Galkin.tau_two,
      neg_zero, zero_add, add_zero, neg_one_zsmul] at hsnd1
    have hsub2a : p.val.1 + 2 - (ρ p).val.1 = 2 := by rw [hfst]; abel
    have hsub2b : p.val.1 - (p.val.1 + 2) = 1 := by
      have : p.val.1 - (p.val.1 + 2) = (-2 : ZMod 3) := by abel
      rw [this]; decide
    have hsnd2 := congrArg (fun z : Galkin A c ↦ z.val.2)
      (hgood p (Galkin.mk (p.val.1 + 2) 0))
    simp only [Galkin.act_eq, Galkin.invAct_eq, Galkin.val_mk, hsub2a, hsub2b,
      Galkin.mu_two, Galkin.mu_one, Galkin.tau_two, Galkin.tau_one,
      neg_zero, zero_add, add_zero, neg_one_zsmul] at hsnd2
    have hb1 : (ρ p).val.2 = p.val.2 - c := by
      rw [← neg_neg (ρ p).val.2, hsnd1]; abel
    have hb2 : (ρ p).val.2 = p.val.2 + c := by
      have h' : -(ρ p).val.2 = -p.val.2 - c := eq_sub_of_add_eq hsnd2
      rw [← neg_neg (ρ p).val.2, h']; abel
    -- Step 3: equate `p.2 - c` and `p.2 + c` to deduce `c + c = 0`.
    have hcc : c + c = 0 := by
      have hdiff : p.val.2 + (-c) = p.val.2 + c := by
        simpa [sub_eq_add_neg] using hb1.symm.trans hb2
      have hnegc : -c = c := add_left_cancel hdiff
      calc c + c = -c + c := by rw [hnegc]
        _ = 0 := neg_add_cancel c
    exact ⟨Galkin.ext (Prod.ext hfst hb2), hcc⟩
  exact ⟨Equiv.ext fun p ↦ (hpoint p).1, (hpoint (Galkin.mk 0 0)).2⟩

/-- When `c + c = 0`, `Galkin.goodPerm A c` is the unique good involution of `Galkin A c`. -/
theorem good_galkin_eq_singleton {A : Type u} [AddCommGroup A] {c : A} (hc : c + c = 0) :
    Rack.Good (Galkin A c) = {Galkin.goodPerm A c} := by
  ext ρ
  exact ⟨fun hρ ↦ (eq_goodPerm_and_add_self_of_mem_good hρ).1,
    fun hρ ↦ hρ.symm ▸ (Galkin.goodPerm_mem_good_iff A c).mpr hc⟩

/-- When `c + c ≠ 0`, `Quandle.Galkin A c` admits no good involutions. -/
theorem good_galkin_eq_empty {A : Type u} [AddCommGroup A] {c : A} (hc : c + c ≠ 0) :
    Rack.Good (Galkin A c) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hρ ↦ hc (eq_goodPerm_and_add_self_of_mem_good hρ).2

/-- Complete description of `Rack.Good (Quandle.Galkin A c)`. -/
theorem good_galkin_eq (A : Type u) [AddCommGroup A] (c : A) [Decidable (c + c = 0)] :
    Rack.Good (Galkin A c) = if c + c = 0 then {Galkin.goodPerm A c} else ∅ := by
  split_ifs with hc
  · exact good_galkin_eq_singleton hc
  · exact good_galkin_eq_empty hc

/-- `Quandle.Galkin A c` admits a good involution if and only if `c + c = 0`. -/
theorem good_galkin_nonempty_iff (A : Type u) [AddCommGroup A] (c : A) :
    (Rack.Good (Galkin A c)).Nonempty ↔ c + c = 0 :=
  ⟨fun ⟨_, hρ⟩ ↦ (eq_goodPerm_and_add_self_of_mem_good hρ).2,
    fun hc ↦ ⟨Galkin.goodPerm A c, (Galkin.goodPerm_mem_good_iff A c).mpr hc⟩⟩

end GoodInvolutions

end Quandle

namespace SymmetricRack

/-- Packages the Galkin quandle `Quandle.Galkin A c` together with `Quandle.Galkin.goodPerm A c`
as a `SymmetricRack` whenever `c + c = 0`. -/
@[expose] def galkin (A : Type u) [AddCommGroup A] (c : A) (hc : c + c = 0) :
    SymmetricRack.{u} :=
  of (Quandle.Galkin.goodPerm A c) ((Quandle.Galkin.goodPerm_mem_good_iff A c).mpr hc)

/-- Distinguished good involution of `SymmetricRack.galkin A c hc`. -/
@[simp] theorem galkin_goodInv (A : Type u) [AddCommGroup A] (c : A) (hc : c + c = 0) :
    (galkin A c hc).goodInv = Quandle.Galkin.goodPerm A c := by rfl

end SymmetricRack

namespace Quandle

section Witnesses

/-- Witness of a connected, faithful, non-involutory finite symmetric quandle of order `6`,
namely `Quandle.Galkin (ZMod 2) 1`. -/
theorem exists_connected_noninvolutory_symmetric_galkin :
    ∃ (Q : Type) (_ : Quandle Q) (_ : Finite Q),
      Nat.card Q = 6 ∧ Rack.IsConnected Q ∧ Rack.IsFaithful Q ∧
        ¬ Rack.IsInvolutory Q ∧ (Rack.Good Q).Nonempty := by
  have hc2 : (1 : ZMod 2) + 1 = 0 := by decide
  have hc0 : (1 : ZMod 2) ≠ 0 := by decide
  have hcard : Nat.card (Galkin (ZMod 2) 1) = 6 := by
    rw [natCard_galkin, Nat.card_zmod]
  refine ⟨Galkin (ZMod 2) 1, inferInstance, inferInstance, hcard,
    isConnected_galkin (ZMod 2) 1, isFaithful_galkin (ZMod 2) 1,
    fun h ↦ hc0 ((isInvolutory_galkin_iff (ZMod 2) 1).mp h),
    (good_galkin_nonempty_iff (ZMod 2) 1).mpr hc2⟩

/-- Witness of a finite connected, faithful, self-dual quandle of order `9` with no good
involutions, namely `Quandle.Galkin (ZMod 3) 1`. -/
theorem exists_selfDual_galkin_good_empty :
    ∃ (Q : Type) (_ : Quandle Q) (_ : Finite Q),
      Nat.card Q = 9 ∧ Rack.IsSelfDual Q ∧ Rack.IsFaithful Q ∧
        Rack.IsConnected Q ∧ Rack.Good Q = ∅ := by
  have hc2 : (1 : ZMod 3) + 1 ≠ 0 := by decide
  have hcard : Nat.card (Galkin (ZMod 3) 1) = 9 := by
    rw [natCard_galkin, Nat.card_zmod]
  exact ⟨Galkin (ZMod 3) 1, inferInstance, inferInstance, hcard,
    isSelfDual_galkin (ZMod 3) 1, isFaithful_galkin (ZMod 3) 1,
    isConnected_galkin (ZMod 3) 1, good_galkin_eq_empty hc2⟩

end Witnesses

end Quandle

end
