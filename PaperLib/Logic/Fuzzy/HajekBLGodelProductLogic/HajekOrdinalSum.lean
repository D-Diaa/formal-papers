/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Fuzzy.HajekBLGodelProductLogic.HajekGodelDummett
public import PaperLib.Order.Lattice.OrdinalSum

/-!
# Ordinal-Sum Closure of Hájek BL-Chains

This module develops ordinal-sum closure for linearly ordered Hájek BL-algebras
(`Logic.EliasHajekSambin.HajekBLAlgebra`) inside `namespace PaperLib.Logic.Fuzzy`, constructing
arbitrary `LinearOrder I`-indexed ordinal sums `PaperLib.Logic.Fuzzy.OrdinalSumChain`, bridging
the binary case to the glued ordinal sum `OrdinalSum L₁ L₂`, and proving non-closure when the lower
summand is not linearly ordered.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.Fuzzy.OrdinalSumChain`: ordinal sum of a linearly ordered family of BL-chains
  `(L i)_{i ∈ I}`, formed by removing top elements from each component and adjoining a global
  top element.
* `PaperLib.Logic.Fuzzy.OrdinalSumChain.le`,
  `PaperLib.Logic.Fuzzy.OrdinalSumChain.instLinearOrder`,
  `PaperLib.Logic.Fuzzy.OrdinalSumChain.instBoundedOrder`,
  `PaperLib.Logic.Fuzzy.OrdinalSumChain.instNontrivial`: linear order, bounded order, and
  nontriviality instances on `OrdinalSumChain L`.
* `PaperLib.Logic.Fuzzy.OrdinalSumChain.mul`, `PaperLib.Logic.Fuzzy.OrdinalSumChain.himp`,
  `PaperLib.Logic.Fuzzy.OrdinalSumChain.instHajekBLAlgebra`: monoid multiplication, residual
  implication, and `HajekBLAlgebra` structure on `OrdinalSumChain L`.
* `PaperLib.Logic.Fuzzy.OrdinalSumChain.embBot`: canonical bottom-component BL-homomorphism
  `L ⊥ → OrdinalSumChain L`.
* `PaperLib.Logic.Fuzzy.boolSumFamily`, `PaperLib.Logic.Fuzzy.boolSumChainOfFalse`,
  `PaperLib.Logic.Fuzzy.boolSumChainOfTrue`, `PaperLib.Logic.Fuzzy.ordinalSumChainBoolOrderIso`,
  `PaperLib.Logic.Fuzzy.ordinalSumHajekBLAlgebra`,
  `PaperLib.Logic.Fuzzy.ordinalSumChainBoolEquiv`: canonical `Bool`-indexed family, component
  embeddings, order isomorphism, and BL-algebra equivalence identifying
  `OrdinalSumChain (boolSumFamily L₁ L₂)` with the glued ordinal sum `OrdinalSum L₁ L₂`.

## Main results

* `PaperLib.Logic.Fuzzy.OrdinalSumChain.mul_comm'`,
  `PaperLib.Logic.Fuzzy.OrdinalSumChain.mul_assoc'`,
  `PaperLib.Logic.Fuzzy.OrdinalSumChain.mul_le_iff_le_himp'`: commutativity, associativity, and
  residuation adjunction on `OrdinalSumChain L`.
* `PaperLib.Logic.Fuzzy.OrdinalSumChain.embBot_injective`: injectivity of the canonical
  bottom-component embedding `embBot L`.
* `PaperLib.Logic.Fuzzy.not_exists_hajekBLAlgebra_ordinalSum_of_not_total_chain`,
  `PaperLib.Logic.Fuzzy.not_exists_hajekBLAlgebra_ordinalSum_bool_prod_bool`: non-closure
  obstruction showing that `OrdinalSum L₁ L₂` admits no compatible `HajekBLAlgebra` when `L₁` is
  not total and `L₂` is a nontrivial chain (instantiated at `(Bool × Bool) ⊕ Bool`).

## References

* P. Hájek, *Metamathematics of Fuzzy Logic*, Trends in Logic, Vol. 4, Kluwer Academic
  Publishers (1998), Ch. 2–4.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  Cambridge University Press, Ch. 1–2, doi:10.1017/CBO9780511809088, ISBN 0-521-78451-4,
  MR1902334.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. I,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.

## Tags

fuzzy logic, BL-algebra, BL-chain, ordinal sum, residuated lattice
-/

public section

namespace PaperLib.Logic.Fuzzy

open Logic.EliasHajekSambin

/-! ## Section 1: Arbitrary Ordinal-Sum Closure of BL-Chains -/

/-- Ordinal sum of a family of BL-chains indexed by a linear order `I`, obtained by removing
top elements from each component `L i` and adjoining a global `top`. -/
inductive OrdinalSumChain {I : Type*} (L : I → Type*)
    [∀ i, Preorder (L i)] [∀ i, Top (L i)] : Type _
  /-- Element `val < ⊤` from the `i`-th component `L i`. -/
  | of (i : I) (val : {x : L i // x < ⊤})
  /-- Global adjoined top element of the ordinal sum. -/
  | top

namespace OrdinalSumChain

/-- `OrdinalSumChain L` is inhabited by its global top element `OrdinalSumChain.top`. -/
instance instInhabited {I : Type*} (L : I → Type*)
    [∀ i, Preorder (L i)] [∀ i, Top (L i)] : Inhabited (OrdinalSumChain L) :=
  ⟨.top⟩

section Order

variable {I : Type*} {L : I → Type*} [LinearOrder I]
  [∀ i, PartialOrder (L i)] [∀ i, Top (L i)]

/-- Underlying order relation on `OrdinalSumChain L`. -/
@[expose] def le : OrdinalSumChain L → OrdinalSumChain L → Prop
  | _, .top => True
  | .top, .of _ _ => False
  | .of i a, .of j b => if h : i = j then a.1 ≤ cast (congrArg L h.symm) b.1 else i < j

/-- Every element precedes `OrdinalSumChain.top` under `OrdinalSumChain.le`. -/
@[simp] theorem le_top_mk (x : OrdinalSumChain L) : le x .top := by cases x <;> trivial

/-- `OrdinalSumChain.top` does not precede any component element `of i a` under `le`. -/
@[simp] theorem top_le_of_iff (i : I) (a : {x : L i // x < ⊤}) : ¬ le .top (.of i a) := id

/-- Within the same component `i`, `OrdinalSumChain.le` coincides with `≤` in `L i`. -/
@[simp] theorem le_of_same {i : I} (a b : {x : L i // x < ⊤}) :
    le (.of i a) (.of i b) ↔ a.1 ≤ b.1 := by simp [le]

/-- Across distinct components `i ≠ j`, `OrdinalSumChain.le` reduces to `i < j`. -/
@[simp] theorem le_of_ne {i j : I} (h : i ≠ j) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : le (.of i a) (.of j b) ↔ i < j := by simp [le, h]

noncomputable instance instLinearOrder [∀ i, Std.Total (α := L i) (· ≤ ·)] :
    LinearOrder (OrdinalSumChain L) :=
  { le := OrdinalSumChain.le
    le_refl := fun x ↦ by cases x <;> simp
    le_trans := fun a b c hab hbc ↦ by
      match a, b, c with
      | _, _, .top => trivial
      | .top, .of _ _, .of _ _ => exact absurd hab (top_le_of_iff _ _)
      | .of _ _, .top, .of _ _ => exact absurd hbc (top_le_of_iff _ _)
      | .of i x, .of j y, .of k z =>
        by_cases hij : i = j <;> by_cases hjk : j = k
        · subst hij; subst hjk; exact (le_of_same x z).mpr
            (((le_of_same x y).mp hab).trans ((le_of_same y z).mp hbc))
        · subst hij; exact (le_of_ne hjk x z).mpr ((le_of_ne hjk y z).mp hbc)
        · subst hjk; exact (le_of_ne hij x z).mpr ((le_of_ne hij x y).mp hab)
        · have hik : i < k := ((le_of_ne hij x y).mp hab).trans ((le_of_ne hjk y z).mp hbc)
          exact (le_of_ne (ne_of_lt hik) x z).mpr hik
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
    le_antisymm := fun a b h1 h2 ↦ by
      match a, b with
      | .top, .top => rfl
      | .top, .of _ _ => exact absurd h1 (top_le_of_iff _ _)
      | .of _ _, .top => exact absurd h2 (top_le_of_iff _ _)
      | .of i x, .of j y =>
        by_cases hij : i = j
        · subst hij; exact congrArg (of i) (Subtype.ext (le_antisymm
            ((le_of_same x y).mp h1) ((le_of_same y x).mp h2)))
        · exact absurd (((le_of_ne hij x y).mp h1).trans ((le_of_ne (Ne.symm hij) y x).mp h2))
            (lt_irrefl i)
    le_total := fun a b ↦ by
      match a, b with
      | _, .top => exact Or.inl (le_top_mk _)
      | .top, _ => exact Or.inr (le_top_mk _)
      | .of i x, .of j y =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact Or.inl ((le_of_ne (ne_of_lt hij) x y).mpr hij)
        · rcases (‹∀ k, Std.Total (α := L k) (· ≤ ·)› i).total x.1 y.1 with h | h
          · exact Or.inl ((le_of_same x y).mpr h)
          · exact Or.inr ((le_of_same y x).mpr h)
        · exact Or.inr ((le_of_ne (ne_of_lt hji) y x).mpr hji)
    toDecidableLE := Classical.decRel _ }

/-- Totality of the order `(· ≤ ·)` on `OrdinalSumChain L`. -/
theorem total_le [∀ i, Std.Total (α := L i) (· ≤ ·)] :
    Std.Total (α := OrdinalSumChain L) (· ≤ ·) := ⟨le_total⟩

/-- Within the same component `i`, `of i a ≤ of i b` iff `a.1 ≤ b.1`. -/
@[simp] theorem le_of_of_same [∀ i, Std.Total (α := L i) (· ≤ ·)] {i : I}
    {a b : {x : L i // x < ⊤}} : (of i a : OrdinalSumChain L) ≤ of i b ↔ a.1 ≤ b.1 :=
  le_of_same a b

/-- Across distinct components `i ≠ j`, `of i a ≤ of j b` iff `i < j`. -/
@[simp] theorem le_of_of_ne [∀ i, Std.Total (α := L i) (· ≤ ·)] {i j : I} (h : i ≠ j)
    {a : {x : L i // x < ⊤}} {b : {x : L j // x < ⊤}} :
    (of i a : OrdinalSumChain L) ≤ of j b ↔ i < j := le_of_ne h a b

/-- `OrdinalSumChain.top` is not below any component element `of i a`. -/
@[simp] theorem top_le_of_not [∀ i, Std.Total (α := L i) (· ≤ ·)] {i : I}
    {a : {x : L i // x < ⊤}} : ¬ (top : OrdinalSumChain L) ≤ of i a := top_le_of_iff i a

/-- Every element of `OrdinalSumChain L` is below `OrdinalSumChain.top`. -/
@[simp] theorem of_le_top [∀ i, Std.Total (α := L i) (· ≤ ·)]
    (x : OrdinalSumChain L) : x ≤ top := le_top_mk x

end Order

section Bounded

variable {I : Type*} {L : I → Type*} [LinearOrder I] [OrderBot I]
  [∀ i, PartialOrder (L i)] [∀ i, BoundedOrder (L i)]
  [∀ i, Std.Total (α := L i) (· ≤ ·)] [Nontrivial (L ⊥)]

instance instBoundedOrder : BoundedOrder (OrdinalSumChain L) where
  top := .top
  bot := .of ⊥ ⟨⊥, bot_lt_top⟩
  le_top x := le_top_mk x
  bot_le x := by
    cases x with
    | top => exact le_top_mk _
    | of i a =>
      by_cases hi : (⊥ : I) = i
      · subst hi; exact le_of_of_same.mpr bot_le
      · exact (le_of_of_ne hi).mpr (lt_of_le_of_ne bot_le hi)

omit [LinearOrder I] [∀ i, Std.Total (α := L i) (· ≤ ·)] in
instance instNontrivial : Nontrivial (OrdinalSumChain L) :=
  ⟨⟨.of ⊥ ⟨⊥, bot_lt_top⟩, .top, fun h ↦ by cases h⟩⟩

/-- The top element `⊤` of `OrdinalSumChain L` is the constructor `OrdinalSumChain.top`. -/
@[simp] theorem top_eq : (⊤ : OrdinalSumChain L) = .top := rfl

/-- The bottom element `⊥` of `OrdinalSumChain L` is `of ⊥ ⟨⊥, bot_lt_top⟩`. -/
@[simp] theorem bot_eq : (⊥ : OrdinalSumChain L) = .of ⊥ ⟨⊥, bot_lt_top⟩ := rfl

end Bounded

section MulHimp

variable {I : Type*} {L : I → Type*} [LinearOrder I] [∀ i, HajekBLAlgebra (L i)]

/-- Monoid multiplication on `OrdinalSumChain L`. -/
@[expose] noncomputable def mul : OrdinalSumChain L → OrdinalSumChain L → OrdinalSumChain L
  | .top, y => y
  | x, .top => x
  | .of i a, .of j b =>
      if h : i = j then .of i ⟨a.1 * cast (congrArg L h.symm) b.1,
        (HajekBLAlgebra.mul_le_left a.1 _).trans_lt a.2⟩
      else if i < j then .of i a else .of j b

/-- Residual implication on `OrdinalSumChain L`. -/
@[expose] noncomputable def himp : OrdinalSumChain L → OrdinalSumChain L → OrdinalSumChain L
  | _, .top => .top
  | .top, y => y
  | .of i a, .of j b =>
      if h : i = j then
        let b' : L i := cast (congrArg L h.symm) b.1
        let _ := Classical.propDecidable (a.1 ≤ b')
        if hle : a.1 ≤ b' then .top
        else .of i ⟨a.1 ⇨ b', lt_of_le_of_ne le_top (mt HajekBLAlgebra.himp_eq_top_iff.mp hle)⟩
      else if i < j then .top else .of j b

/-- Left identity of `OrdinalSumChain.mul` with `.top`. -/
@[simp] theorem mul_top_left (y : OrdinalSumChain L) : mul .top y = y := by cases y <;> rfl

/-- Right identity of `OrdinalSumChain.mul` with `.top`. -/
@[simp] theorem mul_top_right (x : OrdinalSumChain L) : mul x .top = x := by cases x <;> rfl

/-- Same-component product under `OrdinalSumChain.mul`. -/
@[simp] theorem mul_of_same {i : I} (a b : {x : L i // x < ⊤}) :
    mul (.of i a) (.of i b) =
      .of i ⟨a.1 * b.1, (HajekBLAlgebra.mul_le_left a.1 b.1).trans_lt a.2⟩ := by simp [mul]

/-- Lower-index absorption of `OrdinalSumChain.mul` when `i < j`. -/
@[simp] theorem mul_of_lt {i j : I} (h : i < j) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : mul (.of i a) (.of j b) = .of i a := by simp [mul, ne_of_lt h, h]

/-- Lower-index absorption of `OrdinalSumChain.mul` when `j < i`. -/
@[simp] theorem mul_of_gt {i j : I} (h : j < i) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : mul (.of i a) (.of j b) = .of j b := by
  simp [mul, ne_of_gt h, not_lt.mpr h.le]

/-- Implication into `.top` equals `.top` under `OrdinalSumChain.himp`. -/
@[simp] theorem himp_top_right (x : OrdinalSumChain L) : himp x .top = .top := by cases x <;> rfl

/-- Implication from `.top` is the identity under `OrdinalSumChain.himp`. -/
@[simp] theorem himp_top_left (y : OrdinalSumChain L) : himp .top y = y := by cases y <;> rfl

/-- Implication from a strictly lower component `i < j` equals `.top`. -/
@[simp] theorem himp_of_lt {i j : I} (h : i < j) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : himp (.of i a) (.of j b) = .top := by simp [himp, ne_of_lt h, h]

/-- Implication from a strictly higher component `j < i` returns `.of j b`. -/
@[simp] theorem himp_of_gt {i j : I} (h : j < i) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : himp (.of i a) (.of j b) = .of j b := by
  simp [himp, ne_of_gt h, not_lt.mpr h.le]

/-- Same-component implication when `a.1 ≤ b.1` equals `.top`. -/
theorem himp_of_same_pos {i : I} {a b : {x : L i // x < ⊤}} (h : a.1 ≤ b.1) :
    himp (.of i a) (.of i b) = .top := by classical simp [himp, h]

/-- Same-component implication when `¬ a.1 ≤ b.1` computes `a.1 ⇨ b.1` in `L i`. -/
theorem himp_of_same_neg {i : I} {a b : {x : L i // x < ⊤}} (h : ¬ a.1 ≤ b.1) :
    himp (.of i a) (.of i b) =
      .of i ⟨a.1 ⇨ b.1, lt_of_le_of_ne le_top (mt HajekBLAlgebra.himp_eq_top_iff.mp h)⟩ := by
  classical simp [himp, h]

/-- Commutativity of `OrdinalSumChain.mul`. -/
theorem mul_comm' (x y : OrdinalSumChain L) : mul x y = mul y x := by
  match x, y with
  | .top, _ | _, .top => simp
  | .of i a, .of j b =>
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [mul_of_lt hij, mul_of_gt hij]
    · simp [mul_comm]
    · rw [mul_of_gt hji, mul_of_lt hji]

/-- Associativity of `OrdinalSumChain.mul`. -/
theorem mul_assoc' (x y z : OrdinalSumChain L) : mul (mul x y) z = mul x (mul y z) := by
  match x, y, z with
  | .top, _, _ | _, .top, _ | _, _, .top => simp
  | .of i a, .of j b, .of k c =>
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [mul_of_lt hij, mul_of_lt (hij.trans hjk), mul_of_lt hjk, mul_of_lt hij]
      · rw [mul_of_lt hij, mul_of_same, mul_of_lt hij, mul_of_lt hij]
      · rw [mul_of_lt hij, mul_of_gt hkj]
    · rcases lt_trichotomy i k with hik | rfl | hki
      · rw [mul_of_same, mul_of_lt hik, mul_of_lt hik, mul_of_same]
      · simp [mul_assoc]
      · rw [mul_of_same, mul_of_gt hki, mul_of_gt hki, mul_of_gt hki]
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [mul_of_gt hji, mul_of_lt hjk, mul_of_gt hji]
      · rw [mul_of_gt hji, mul_of_same, mul_of_gt hji]
      · rw [mul_of_gt hji, mul_of_gt hkj, mul_of_gt (hkj.trans hji)]

end MulHimp

section BLInstance

variable {I : Type*} {L : I → Type*} [LinearOrder I]
  [∀ i, HajekBLAlgebra (L i)] [∀ i, Std.Total (α := L i) (· ≤ ·)]

/-- Residuation adjunction `mul x z ≤ y ↔ z ≤ himp x y` on `OrdinalSumChain L`. -/
theorem mul_le_iff_le_himp' {x y z : OrdinalSumChain L} : mul x z ≤ y ↔ z ≤ himp x y := by
  classical
  match x, y, z with
  | .top, _, _ | _, .top, _ => simp
  | .of i a, .of j b, .top =>
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ne_of_lt hij]
    · by_cases hab : a.1 ≤ b.1 <;> simp [himp, hab]
    · simp [hji, ne_of_gt hji, not_lt.mpr hji.le]
  | .of i a, .of j b, .of k c =>
    rcases lt_trichotomy i k with hik | rfl | hki <;>
      rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hik, hij, ne_of_lt hij]
    · by_cases hab : a.1 ≤ b.1 <;> simp [hik, himp, hab, ne_of_gt hik, not_lt.mpr hik.le]
    · simp [hik, hji, ne_of_gt hji, not_lt.mpr hji.le, ne_of_gt (hji.trans hik),
        not_lt.mpr (hji.trans hik).le]
    · simp [hij, ne_of_lt hij]
    · by_cases hab : a.1 ≤ b.1
      · simp [himp, hab, (HajekBLAlgebra.mul_le_left a.1 c.1).trans hab]
      · simp [himp, hab, HajekBLAlgebra.le_himp_iff]
    · simp [hji, ne_of_gt hji, not_lt.mpr hji.le]
    · simp [hki, hij, ne_of_lt (hki.trans hij), hki.trans hij]
    · by_cases hab : a.1 ≤ b.1 <;> simp [hki, himp, hab, ne_of_lt hki]
    · simp [hki, hji]

private theorem himp_eq_top_of_le {a b : OrdinalSumChain L} (hab : a ≤ b) : himp a b = .top :=
  le_antisymm (of_le_top _) ((mul_le_iff_le_himp' (z := .top)).mp (by simpa using hab))

noncomputable instance instHajekBLAlgebra [OrderBot I] [Nontrivial (L ⊥)] :
    HajekBLAlgebra (OrdinalSumChain L) :=
  { mul := mul, mul_assoc := mul_assoc', one := .top, one_mul := mul_top_left,
    mul_one := mul_top_right, mul_comm := mul_comm',
    npow := @npowRec (OrdinalSumChain L) ⟨.top⟩ ⟨mul⟩, himp := himp,
    mul_le_iff_le_himp := mul_le_iff_le_himp', one_eq_top := rfl,
    inf_eq_mul_himp := fun a b ↦ by
      classical
      rcases le_total a b with hab | hba
      · rw [inf_eq_left.mpr hab]; change a = mul a (himp a b)
        rw [himp_eq_top_of_le hab, mul_top_right]
      · rw [inf_eq_right.mpr hba]
        match a, b with
        | .top, _ => change _ = mul .top (himp .top _); rw [himp_top_left, mul_top_left]
        | .of _ _, .top => exact absurd hba top_le_of_not
        | .of i x, .of j y =>
          rcases lt_trichotomy j i with hji | rfl | hij
          · change .of j y = mul (.of i x) (himp (.of i x) (.of j y))
            rw [himp_of_gt hji, mul_of_gt hji]
          · change .of j y = mul (.of j x) (himp (.of j x) (.of j y))
            by_cases hxy : x.1 ≤ y.1
            · rw [himp_of_same_pos hxy, mul_top_right]
              exact congrArg (of j) (Subtype.ext (le_antisymm (le_of_of_same.mp hba) hxy))
            · rw [himp_of_same_neg hxy, mul_of_same]; congr 1; apply Subtype.ext
              exact ((HajekBLAlgebra.inf_eq_mul_himp x.1 y.1).symm.trans
                (inf_eq_right.mpr (le_of_of_same.mp hba))).symm
          · exact absurd (le_of_of_ne (ne_of_gt hij) |>.mp hba) (not_lt.mpr hij.le),
    himp_sup_himp := fun a b ↦ by
      rcases le_total a b with hab | hba
      · change himp a b ⊔ himp b a = ⊤; rw [himp_eq_top_of_le hab]; exact top_sup_eq _
      · change himp a b ⊔ himp b a = ⊤; rw [himp_eq_top_of_le hba]; exact sup_top_eq _ }

section AlgebraicAPI

variable [OrderBot I] [Nontrivial (L ⊥)]

/-- Same-component product in `OrdinalSumChain L` under `instHajekBLAlgebra`. -/
@[simp] theorem of_mul_of_same {i : I} (a b : {x : L i // x < ⊤}) :
    (of i a : OrdinalSumChain L) * of i b =
      of i ⟨a.1 * b.1, (HajekBLAlgebra.mul_le_left a.1 b.1).trans_lt a.2⟩ :=
  mul_of_same a b

/-- Lower-index absorption for `*` in `OrdinalSumChain L` when `i < j`. -/
@[simp] theorem of_mul_of_lt {i j : I} (h : i < j) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : (of i a : OrdinalSumChain L) * of j b = of i a :=
  mul_of_lt h a b

/-- Lower-index absorption for `*` in `OrdinalSumChain L` when `j < i`. -/
@[simp] theorem of_mul_of_gt {i j : I} (h : j < i) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : (of i a : OrdinalSumChain L) * of j b = of j b :=
  mul_of_gt h a b

/-- Implication from a strictly lower component `i < j` equals `.top`. -/
@[simp] theorem of_himp_of_lt {i j : I} (h : i < j) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : (of i a : OrdinalSumChain L) ⇨ of j b = .top :=
  himp_of_lt h a b

/-- Implication from a strictly higher component `j < i` returns `of j b`. -/
@[simp] theorem of_himp_of_gt {i j : I} (h : j < i) (a : {x : L i // x < ⊤})
    (b : {x : L j // x < ⊤}) : (of i a : OrdinalSumChain L) ⇨ of j b = of j b :=
  himp_of_gt h a b

/-- Same-component implication when `a.1 ≤ b.1` equals `.top`. -/
theorem of_himp_of_same_pos {i : I} {a b : {x : L i // x < ⊤}} (h : a.1 ≤ b.1) :
    (of i a : OrdinalSumChain L) ⇨ of i b = .top :=
  himp_of_same_pos h

/-- Same-component implication when `¬ a.1 ≤ b.1` computes `a.1 ⇨ b.1` in `L i`. -/
theorem of_himp_of_same_neg {i : I} {a b : {x : L i // x < ⊤}} (h : ¬ a.1 ≤ b.1) :
    (of i a : OrdinalSumChain L) ⇨ of i b =
      of i ⟨a.1 ⇨ b.1, lt_of_le_of_ne le_top (mt HajekBLAlgebra.himp_eq_top_iff.mp h)⟩ :=
  himp_of_same_neg h

end AlgebraicAPI

end BLInstance

private noncomputable def embBotFun {I : Type*} (L : I → Type*) [LE I] [OrderBot I]
    [∀ i, Preorder (L i)] [∀ i, Top (L i)] (x : L ⊥) : OrdinalSumChain L :=
  let _ := Classical.propDecidable (x < ⊤); if h : x < ⊤ then .of ⊥ ⟨x, h⟩ else .top

private theorem embBotFun_top {I : Type*} (L : I → Type*) [LinearOrder I] [OrderBot I]
    [∀ i, PartialOrder (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, Std.Total (α := L i) (· ≤ ·)] [Nontrivial (L ⊥)] :
    embBotFun L (⊤ : L ⊥) = ⊤ := by
  classical simp [embBotFun]

private theorem embBotFun_one {I : Type*} (L : I → Type*) [LinearOrder I] [OrderBot I]
    [∀ i, HajekBLAlgebra (L i)] [∀ i, Std.Total (α := L i) (· ≤ ·)] [Nontrivial (L ⊥)] :
    embBotFun L (1 : L ⊥) = 1 := by
  rw [HajekBLAlgebra.one_eq_top, embBotFun_top, HajekBLAlgebra.one_eq_top]

private theorem embBotFun_le_iff {I : Type*} (L : I → Type*) [LinearOrder I] [OrderBot I]
    [∀ i, PartialOrder (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, Std.Total (α := L i) (· ≤ ·)]
    (a b : L ⊥) : embBotFun L a ≤ embBotFun L b ↔ a ≤ b := by
  classical
  rcases lt_or_eq_of_le (le_top : a ≤ ⊤) with ha | rfl <;>
    rcases lt_or_eq_of_le (le_top : b ≤ ⊤) with hb | rfl
  · simp [embBotFun, ha, hb]
  · simp [embBotFun, ha]
  · simp [embBotFun, hb, not_le_of_gt hb]
  · simp [embBotFun]

/-- Canonical embedding of the bottom component `L ⊥` into `OrdinalSumChain L`. -/
noncomputable def embBot {I : Type*} (L : I → Type*) [LinearOrder I] [OrderBot I]
    [∀ i, HajekBLAlgebra (L i)] [∀ i, Std.Total (α := L i) (· ≤ ·)] [Nontrivial (L ⊥)] :
    HajekBLHom (L ⊥) (OrdinalSumChain L) where
  toFun := embBotFun L
  map_bot' := by classical simp [embBotFun, bot_lt_top]
  map_top' := embBotFun_top L
  map_inf' a b := by
    change embBotFun L (a ⊓ b) = embBotFun L a ⊓ embBotFun L b
    rcases (‹∀ i, Std.Total (α := L i) (· ≤ ·)› ⊥).total a b with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr ((embBotFun_le_iff L a b).mpr h)]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr ((embBotFun_le_iff L b a).mpr h)]
  map_sup' a b := by
    change embBotFun L (a ⊔ b) = embBotFun L a ⊔ embBotFun L b
    rcases (‹∀ i, Std.Total (α := L i) (· ≤ ·)› ⊥).total a b with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr ((embBotFun_le_iff L a b).mpr h)]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr ((embBotFun_le_iff L b a).mpr h)]
  map_mul' a b := by
    classical
    change embBotFun L (a * b) = embBotFun L a * embBotFun L b
    rcases lt_or_eq_of_le (le_top : a ≤ ⊤) with ha | rfl <;>
      rcases lt_or_eq_of_le (le_top : b ≤ ⊤) with hb | rfl
    · simp only [embBotFun, ha, hb, (HajekBLAlgebra.mul_le_left a b).trans_lt ha, ↓reduceDIte]
      exact (mul_of_same ⟨a, ha⟩ ⟨b, hb⟩).symm
    · rw [← HajekBLAlgebra.one_eq_top (L := L ⊥), mul_one, embBotFun_one, mul_one]
    · rw [← HajekBLAlgebra.one_eq_top (L := L ⊥), one_mul, embBotFun_one, one_mul]
    · rw [← HajekBLAlgebra.one_eq_top (L := L ⊥), one_mul, embBotFun_one, one_mul]
  map_himp' a b := by
    classical
    change embBotFun L (a ⇨ b) = embBotFun L a ⇨ embBotFun L b
    by_cases hab : a ≤ b
    · have ht := HajekBLAlgebra.himp_eq_top_iff.mpr hab
      rcases lt_or_eq_of_le (le_top : a ≤ ⊤) with ha | rfl <;>
        rcases lt_or_eq_of_le (le_top : b ≤ ⊤) with hb | rfl
      · simp only [embBotFun, ht, lt_irrefl, ↓reduceDIte, ha, hb]
        exact (himp_of_same_pos (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab).symm
      · rw [HajekBLAlgebra.himp_top, embBotFun_top, HajekBLAlgebra.himp_top]
      · exact absurd (le_antisymm le_top hab) (lt_top_iff_ne_top.mp hb)
      · rw [HajekBLAlgebra.himp_top, embBotFun_top, HajekBLAlgebra.himp_top]
    · have hb : b < ⊤ := lt_of_le_of_ne le_top fun hb1 ↦ hab (hb1 ▸ le_top)
      have hlt : a ⇨ b < ⊤ := lt_of_le_of_ne le_top (mt HajekBLAlgebra.himp_eq_top_iff.mp hab)
      rcases lt_or_eq_of_le (le_top : a ≤ ⊤) with ha | rfl
      · simp only [embBotFun, hlt, hb, ha, ↓reduceDIte]
        exact (himp_of_same_neg (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab).symm
      · simp only [embBotFun, hlt, hb, lt_irrefl, ↓reduceDIte]
        change _ = himp .top _; rw [himp_top_left]
        exact congrArg (of ⊥) (Subtype.ext (HajekBLAlgebra.top_himp b))

/-- Evaluation of `embBot L` on a non-top element `x < ⊤` of `L ⊥`. -/
@[simp] theorem embBot_apply_of_lt {I : Type*} (L : I → Type*) [LinearOrder I] [OrderBot I]
    [∀ i, HajekBLAlgebra (L i)] [∀ i, Std.Total (α := L i) (· ≤ ·)] [Nontrivial (L ⊥)]
    {x : L ⊥} (hx : x < ⊤) : embBot L x = .of ⊥ ⟨x, hx⟩ := by
  classical
  change embBotFun L x = _
  simp [embBotFun, hx]

/-- Order-reflection of the canonical bottom-component embedding `embBot L`. -/
@[simp] theorem embBot_le_iff {I : Type*} (L : I → Type*) [LinearOrder I] [OrderBot I]
    [∀ i, HajekBLAlgebra (L i)] [∀ i, Std.Total (α := L i) (· ≤ ·)] [Nontrivial (L ⊥)]
    (a b : L ⊥) : embBot L a ≤ embBot L b ↔ a ≤ b :=
  embBotFun_le_iff L a b

/-- Injectivity of the canonical bottom-component embedding `embBot L`. -/
theorem embBot_injective {I : Type*} (L : I → Type*) [LinearOrder I] [OrderBot I]
    [∀ i, HajekBLAlgebra (L i)] [∀ i, Std.Total (α := L i) (· ≤ ·)] [Nontrivial (L ⊥)] :
    Function.Injective (embBot L) := fun a b h ↦
  le_antisymm ((embBot_le_iff L a b).mp h.le) ((embBot_le_iff L b a).mp h.symm.le)

end OrdinalSumChain

/-! ## Section 2: Binary Glued Ordinal Sum Closure and Non-Closure Witness -/

section BinaryOrdinalSum

/-- Two-component `Bool`-indexed family with `false ↦ L₁` and `true ↦ L₂`. -/
@[expose] def boolSumFamily.{u} (L₁ L₂ : Type u) : Bool → Type u :=
  fun b ↦ cond b L₂ L₁

/-- Canonical BL-algebra instance on `boolSumFamily L₁ L₂ b`. -/
instance instHajekBLAlgebraBoolSumFamily.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] (b : Bool) :
    HajekBLAlgebra (boolSumFamily L₁ L₂ b) :=
  match b with
  | false => inferInstanceAs (HajekBLAlgebra L₁)
  | true => inferInstanceAs (HajekBLAlgebra L₂)

/-- Canonical totality instance on `boolSumFamily L₁ L₂ b`. -/
instance instTotalBoolSumFamily.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂]
    [Std.Total (α := L₁) (· ≤ ·)] [Std.Total (α := L₂) (· ≤ ·)] (b : Bool) :
    Std.Total (α := boolSumFamily L₁ L₂ b) (· ≤ ·) :=
  match b with
  | false => inferInstanceAs (Std.Total (α := L₁) (· ≤ ·))
  | true => inferInstanceAs (Std.Total (α := L₂) (· ≤ ·))

/-- Canonical nontriviality instance on `boolSumFamily L₁ L₂ ⊥`. -/
instance instNontrivialBoolSumFamilyBot.{u} {L₁ L₂ : Type u} [Nontrivial L₁] :
    Nontrivial (boolSumFamily L₁ L₂ (⊥ : Bool)) :=
  inferInstanceAs (Nontrivial L₁)

/-- Embeds `a : {x : L₁ // x < ⊤}` into the lower (`false`) component of
`OrdinalSumChain (boolSumFamily L₁ L₂)`. -/
@[expose] def boolSumChainOfFalse.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] (a : {x : L₁ // x < ⊤}) :
    OrdinalSumChain (boolSumFamily L₁ L₂) :=
  .of false a

/-- Embeds `b : {x : L₂ // x < ⊤}` into the upper (`true`) component of
`OrdinalSumChain (boolSumFamily L₁ L₂)`. -/
@[expose] def boolSumChainOfTrue.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] (b : {x : L₂ // x < ⊤}) :
    OrdinalSumChain (boolSumFamily L₁ L₂) :=
  .of true b

private def boolChainToOrdinalSum.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] :
    OrdinalSumChain (boolSumFamily L₁ L₂) → OrdinalSum L₁ L₂
  | .top => OrdinalSum.inr ⊤
  | .of false a => OrdinalSum.inl a.1
  | .of true b => OrdinalSum.inr b.1

private lemma boolChainToOrdinalSum_top.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] :
    boolChainToOrdinalSum (L₁ := L₁) (L₂ := L₂) .top = OrdinalSum.inr ⊤ := rfl

private lemma boolChainToOrdinalSum_of_false.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] (a : {x : L₁ // x < ⊤}) :
    boolChainToOrdinalSum (L₁ := L₁) (L₂ := L₂) (boolSumChainOfFalse L₁ L₂ a) =
      OrdinalSum.inl a.1 := rfl

private lemma boolChainToOrdinalSum_of_true.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] (b : {x : L₂ // x < ⊤}) :
    boolChainToOrdinalSum (L₁ := L₁) (L₂ := L₂) (boolSumChainOfTrue L₁ L₂ b) =
      OrdinalSum.inr b.1 := rfl

private noncomputable def ordinalSumToChain.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] :
    OrdinalSum L₁ L₂ → OrdinalSumChain (boolSumFamily L₁ L₂) :=
  Quotient.lift
    (fun s ↦ match s with
      | .inl a => let _ := Classical.propDecidable (a < ⊤)
          if ha : a < ⊤ then .of false ⟨a, ha⟩
          else let _ := Classical.propDecidable ((⊥ : L₂) < ⊤)
            if hb : (⊥ : L₂) < ⊤ then .of true ⟨⊥, hb⟩ else .top
      | .inr b => let _ := Classical.propDecidable (b < ⊤)
          if hb : b < ⊤ then .of true ⟨b, hb⟩ else .top)
    (fun x y h ↦ by
      change OrdinalSum.glueSetoid L₁ L₂ x y at h
      rcases x with a | b <;> rcases y with a' | b' <;> rw [OrdinalSum.glueSetoid_rel] at h
      · rw [OrdinalSum.glueRel_inl_inl] at h; subst h; rfl
      · rw [OrdinalSum.glueRel_inl_inr] at h; rcases h with ⟨rfl, rfl⟩; simp; rfl
      · rw [OrdinalSum.glueRel_inr_inl] at h; rcases h with ⟨rfl, rfl⟩; simp; rfl
      · rw [OrdinalSum.glueRel_inr_inr] at h; subst h; rfl)

private lemma ordinalSumToChain_inl.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] (a : L₁) :
    ordinalSumToChain (L₁ := L₁) (L₂ := L₂) (OrdinalSum.inl a) =
      (let _ := Classical.propDecidable (a < ⊤)
      if ha : a < ⊤ then .of false ⟨a, ha⟩
      else let _ := Classical.propDecidable ((⊥ : L₂) < ⊤)
        if hb : (⊥ : L₂) < ⊤ then .of true ⟨⊥, hb⟩ else .top) :=
  rfl

private lemma ordinalSumToChain_inr.{u} {L₁ L₂ : Type u}
    [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] (b : L₂) :
    ordinalSumToChain (L₁ := L₁) (L₂ := L₂) (OrdinalSum.inr b) =
      (let _ := Classical.propDecidable (b < ⊤)
      if hb : b < ⊤ then .of true ⟨b, hb⟩ else .top) :=
  rfl

/-- Order isomorphism between `OrdinalSumChain (boolSumFamily L₁ L₂)` and `OrdinalSum L₁ L₂`. -/
noncomputable def ordinalSumChainBoolOrderIso.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)] :
    OrdinalSumChain (boolSumFamily L₁ L₂) ≃o OrdinalSum L₁ L₂ where
  toFun := boolChainToOrdinalSum
  invFun := ordinalSumToChain
  left_inv x := by
    classical
    cases x with
    | top => rw [boolChainToOrdinalSum_top, ordinalSumToChain_inr]; simp
    | of b a =>
      cases b
      · change ordinalSumToChain (OrdinalSum.inl a.1) = .of false a
        rw [ordinalSumToChain_inl]; simp [show (a.1 : L₁) < ⊤ from a.2]; rfl
      · change ordinalSumToChain (OrdinalSum.inr a.1) = .of true a
        rw [ordinalSumToChain_inr]; simp [show (a.1 : L₂) < ⊤ from a.2]; rfl
  right_inv z := by
    classical
    rcases OrdinalSum.eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [ordinalSumToChain_inl]
      by_cases ha : a < ⊤
      · simp [ha]; rfl
      · obtain rfl : a = ⊤ := lt_top_iff_ne_top.not_left.mp ha
        simp only [lt_irrefl, ↓reduceDIte]
        by_cases hb : (⊥ : L₂) < ⊤
        · simp only [hb, ↓reduceDIte]
          exact OrdinalSum.inl_top_eq_inr_bot.symm
        · simp only [hb, ↓reduceDIte, boolChainToOrdinalSum_top]
          exact (OrdinalSum.inl_top_eq_inr_bot.trans
            (congrArg OrdinalSum.inr (lt_top_iff_ne_top.not_left.mp hb))).symm
    · rw [ordinalSumToChain_inr]
      by_cases hb : b < ⊤
      · simp [hb]; rfl
      · obtain rfl : b = ⊤ := lt_top_iff_ne_top.not_left.mp hb
        simp [boolChainToOrdinalSum_top]
  map_rel_iff' {x y} := by
    cases x with
    | top =>
      cases y with
      | top => simp [boolChainToOrdinalSum_top]
      | of by' ay =>
        cases by'
        · exact iff_of_false
            (fun h ↦ ay.2.ne (OrdinalSum.inr_le_inl_iff.mp h).2)
            OrdinalSumChain.top_le_of_not
        · exact iff_of_false
            (fun h ↦ ay.2.ne (le_antisymm le_top (OrdinalSum.inr_le_inr.mp h)))
            OrdinalSumChain.top_le_of_not
    | of bx ax =>
      cases y with
      | top =>
        cases bx
        · exact iff_of_true (OrdinalSum.inl_le_inr _ _) (OrdinalSumChain.of_le_top _)
        · exact iff_of_true (OrdinalSum.inr_le_inr.mpr le_top) (OrdinalSumChain.of_le_top _)
      | of by' ay =>
        cases bx <;> cases by'
        · exact OrdinalSum.inl_le_inl.trans OrdinalSumChain.le_of_of_same.symm
        · exact iff_of_true (OrdinalSum.inl_le_inr _ _)
            ((OrdinalSumChain.le_of_of_ne (by decide)).mpr (by decide))
        · exact iff_of_false
            (fun h ↦ ay.2.ne (OrdinalSum.inr_le_inl_iff.mp h).2)
            (fun h ↦ absurd ((OrdinalSumChain.le_of_of_ne (by decide)).mp h) (by decide))
        · exact OrdinalSum.inr_le_inr.trans OrdinalSumChain.le_of_of_same.symm

/-- `ordinalSumChainBoolOrderIso L₁ L₂` maps `.top` to `OrdinalSum.inr ⊤`. -/
@[simp] theorem ordinalSumChainBoolOrderIso_top.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)] :
    ordinalSumChainBoolOrderIso L₁ L₂ .top = OrdinalSum.inr ⊤ := by
  dsimp [ordinalSumChainBoolOrderIso, boolChainToOrdinalSum]

/-- `ordinalSumChainBoolOrderIso L₁ L₂` maps `boolSumChainOfFalse L₁ L₂ a` to
`OrdinalSum.inl a.1`. -/
@[simp] theorem ordinalSumChainBoolOrderIso_of_false.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)]
    (a : {x : L₁ // x < ⊤}) :
    ordinalSumChainBoolOrderIso L₁ L₂ (boolSumChainOfFalse L₁ L₂ a) = OrdinalSum.inl a.1 := by
  dsimp [ordinalSumChainBoolOrderIso, boolChainToOrdinalSum, boolSumChainOfFalse]

/-- `ordinalSumChainBoolOrderIso L₁ L₂` maps `boolSumChainOfTrue L₁ L₂ b` to
`OrdinalSum.inr b.1`. -/
@[simp] theorem ordinalSumChainBoolOrderIso_of_true.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)]
    (b : {x : L₂ // x < ⊤}) :
    ordinalSumChainBoolOrderIso L₁ L₂ (boolSumChainOfTrue L₁ L₂ b) = OrdinalSum.inr b.1 := by
  dsimp [ordinalSumChainBoolOrderIso, boolChainToOrdinalSum, boolSumChainOfTrue]

/-- The inverse of `ordinalSumChainBoolOrderIso L₁ L₂` maps `OrdinalSum.inl a` (`a < ⊤`) to
`boolSumChainOfFalse L₁ L₂ ⟨a, ha⟩`. -/
@[simp] theorem ordinalSumChainBoolOrderIso_symm_inl_of_lt.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)] {a : L₁} (ha : a < ⊤) :
    (ordinalSumChainBoolOrderIso L₁ L₂).symm (OrdinalSum.inl a) =
      boolSumChainOfFalse L₁ L₂ ⟨a, ha⟩ :=
  (ordinalSumChainBoolOrderIso L₁ L₂).symm_apply_eq.mpr
    (ordinalSumChainBoolOrderIso_of_false L₁ L₂ ⟨a, ha⟩).symm

/-- The inverse of `ordinalSumChainBoolOrderIso L₁ L₂` maps `OrdinalSum.inr b` (`b < ⊤`) to
`boolSumChainOfTrue L₁ L₂ ⟨b, hb⟩`. -/
@[simp] theorem ordinalSumChainBoolOrderIso_symm_inr_of_lt.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)] {b : L₂} (hb : b < ⊤) :
    (ordinalSumChainBoolOrderIso L₁ L₂).symm (OrdinalSum.inr b) =
      boolSumChainOfTrue L₁ L₂ ⟨b, hb⟩ :=
  (ordinalSumChainBoolOrderIso L₁ L₂).symm_apply_eq.mpr
    (ordinalSumChainBoolOrderIso_of_true L₁ L₂ ⟨b, hb⟩).symm

/-- The inverse of `ordinalSumChainBoolOrderIso L₁ L₂` maps `OrdinalSum.inr ⊤` to `.top`. -/
@[simp] theorem ordinalSumChainBoolOrderIso_symm_inr_top.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)] :
    (ordinalSumChainBoolOrderIso L₁ L₂).symm (OrdinalSum.inr ⊤) = .top :=
  (ordinalSumChainBoolOrderIso L₁ L₂).symm_apply_eq.mpr
    (ordinalSumChainBoolOrderIso_top L₁ L₂).symm

/-- Named BL-algebra structure on the binary `OrdinalSum L₁ L₂` of two BL-chains
(`Nontrivial L₁`). -/
@[expose, instance_reducible]
noncomputable def ordinalSumHajekBLAlgebra.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)] :
    HajekBLAlgebra (OrdinalSum L₁ L₂) :=
  let e := ordinalSumChainBoolOrderIso L₁ L₂
  { mul := fun x y ↦ e (e.symm x * e.symm y),
    mul_assoc := fun x y z ↦ by
      change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
        e (e.symm x * e.symm (e (e.symm y * e.symm z)))
      simp [mul_assoc],
    one := ⊤,
    one_mul := fun x ↦ by
      change e (e.symm ⊤ * e.symm x) = x
      rw [e.symm.map_top, ← HajekBLAlgebra.one_eq_top, one_mul, e.apply_symm_apply],
    mul_one := fun x ↦ by
      change e (e.symm x * e.symm ⊤) = x
      rw [e.symm.map_top, ← HajekBLAlgebra.one_eq_top, mul_one, e.apply_symm_apply],
    mul_comm := fun x y ↦ by
      change e (e.symm x * e.symm y) = e (e.symm y * e.symm x); rw [mul_comm],
    npow := @npowRec (OrdinalSum L₁ L₂) ⟨⊤⟩ ⟨fun x y ↦ e (e.symm x * e.symm y)⟩,
    himp := fun x y ↦ e (e.symm x ⇨ e.symm y),
    mul_le_iff_le_himp := fun {x y z} ↦ by
      change e (e.symm x * e.symm y) ≤ z ↔ y ≤ e (e.symm x ⇨ e.symm z)
      rw [← e.le_symm_apply, ← e.symm_apply_le]; exact HajekBLAlgebra.le_himp_iff.symm,
    one_eq_top := rfl,
    inf_eq_mul_himp := fun a b ↦ by
      change a ⊓ b = e (e.symm a * e.symm (e (e.symm a ⇨ e.symm b)))
      rw [e.symm_apply_apply, ← HajekBLAlgebra.inf_eq_mul_himp, e.map_inf,
        e.apply_symm_apply, e.apply_symm_apply],
    himp_sup_himp := fun a b ↦ by
      change e (e.symm a ⇨ e.symm b) ⊔ e (e.symm b ⇨ e.symm a) = ⊤
      rw [← e.map_sup, HajekBLAlgebra.himp_sup_himp, e.map_top] }

/-- BL-algebra equivalence between `OrdinalSumChain (boolSumFamily L₁ L₂)` and
`OrdinalSum L₁ L₂`. -/
noncomputable def ordinalSumChainBoolEquiv.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)] :
    @HajekBLEquiv (OrdinalSumChain (boolSumFamily L₁ L₂)) (OrdinalSum L₁ L₂)
      _ (ordinalSumHajekBLAlgebra L₁ L₂) :=
  let _ := ordinalSumHajekBLAlgebra L₁ L₂; let e := ordinalSumChainBoolOrderIso L₁ L₂
  { toEquiv := e.toEquiv, map_bot' := e.map_bot, map_top' := e.map_top,
    map_inf' := e.map_inf, map_sup' := e.map_sup,
    map_mul' := fun x y ↦ by change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp,
    map_himp' := fun x y ↦ by change e (x ⇨ y) = e (e.symm (e x) ⇨ e.symm (e y)); simp }

/-- Evaluation of `ordinalSumChainBoolEquiv L₁ L₂` agrees with `ordinalSumChainBoolOrderIso`. -/
@[simp] theorem ordinalSumChainBoolEquiv_apply.{u} (L₁ L₂ : Type u)
    [HajekBLAlgebra L₁] [Std.Total (α := L₁) (· ≤ ·)] [Nontrivial L₁]
    [HajekBLAlgebra L₂] [Std.Total (α := L₂) (· ≤ ·)]
    (x : OrdinalSumChain (boolSumFamily L₁ L₂)) :
    ordinalSumChainBoolEquiv L₁ L₂ x = ordinalSumChainBoolOrderIso L₁ L₂ x := by
  dsimp [ordinalSumChainBoolEquiv]; rfl

private theorem ordinalSum_sup_ne_top {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁]
    [LinearOrder L₂] [BoundedOrder L₂] [Nontrivial L₂] :
    ∀ x y : OrdinalSum L₁ L₂, x ≠ ⊤ → y ≠ ⊤ → x ⊔ y ≠ ⊤ := fun x y hx hy ↦ by
  rcases OrdinalSum.eq_inl_or_eq_inr x with ⟨cx, rfl⟩ | ⟨dx, rfl⟩ <;>
    rcases OrdinalSum.eq_inl_or_eq_inr y with ⟨cy, rfl⟩ | ⟨dy, rfl⟩
  · rw [OrdinalSum.inl_sup_inl, OrdinalSum.top_eq_inr]; intro h
    rw [OrdinalSum.inl_eq_inr_iff] at h; exact bot_ne_top h.2.symm
  · rw [OrdinalSum.inl_sup_inr]; exact hy
  · rw [OrdinalSum.inr_sup_inl]; exact hx
  · rw [OrdinalSum.inr_sup_inr, OrdinalSum.top_eq_inr]; intro h; rw [OrdinalSum.inr_inj] at h
    rcases le_total dx dy with hle | hle
    · rw [sup_eq_right.mpr hle] at h; exact hy (by rw [OrdinalSum.top_eq_inr, h])
    · rw [sup_eq_left.mpr hle] at h; exact hx (by rw [OrdinalSum.top_eq_inr, h])

/-- Failure of `OrdinalSum L₁ L₂` to admit a compatible BL-algebra when `L₁` is not total
and `L₂` is a nontrivial chain. -/
theorem not_exists_hajekBLAlgebra_ordinalSum_of_not_total_chain
    (L₁ L₂ : Type*) [Lattice L₁] [BoundedOrder L₁] (hnot : ¬ Std.Total (α := L₁) (· ≤ ·))
    [LinearOrder L₂] [BoundedOrder L₂] [Nontrivial L₂] :
    ¬ ∃ H : HajekBLAlgebra (OrdinalSum L₁ L₂), H.toLattice = OrdinalSum.instLattice := by
  rintro ⟨H, hlat⟩
  -- Step 1: pick incomparable elements `a₁, a₂` in the non-total lattice `L₁`.
  obtain ⟨a₁, a₂, h12, h21⟩ : ∃ a₁ a₂ : L₁, ¬ (a₁ ≤ a₂) ∧ ¬ (a₂ ≤ a₁) := by
    by_contra h; apply hnot; refine ⟨fun a b ↦ ?_⟩
    by_contra hor; rw [not_or] at hor; exact h ⟨a, b, hor⟩
  -- Step 2: transfer order, join, and top between `H` and `OrdinalSum.instLattice`.
  have hle_eq : ∀ x y : OrdinalSum L₁ L₂, @LE.le _ H.toLE x y ↔ x ≤ y := fun x y ↦ by
    rw [congrArg (fun l : Lattice (OrdinalSum L₁ L₂) ↦ l.toLE) hlat]
  have hsup_eq : ∀ x y : OrdinalSum L₁ L₂, @Max.max _ H.toMax x y = x ⊔ y := fun x y ↦ by
    rw [congrArg (fun l : Lattice (OrdinalSum L₁ L₂) ↦ l.toMax) hlat]
  have htop_eq : @Top.top _ H.toTop = (⊤ : OrdinalSum L₁ L₂) := le_antisymm le_top
    ((hle_eq ⊤ (@Top.top _ H.toTop)).mp (@OrderTop.le_top _ H.toLE H.toOrderTop ⊤))
  have hne_top : ∀ {x y : OrdinalSum L₁ L₂}, ¬ (x ≤ y) → @HImp.himp _ H.toHImp x y ≠ ⊤ :=
    fun hxy htop ↦ hxy ((hle_eq _ _).mp ((@HajekBLAlgebra.himp_eq_top_iff _ H _ _).mp
      (htop_eq ▸ htop)))
  -- Step 3: derive a contradiction from prelinearity at `inl a₁` and `inl a₂`.
  have hpre := @HajekBLAlgebra.himp_sup_himp _ H (OrdinalSum.inl a₁) (OrdinalSum.inl a₂)
  rw [hsup_eq, htop_eq] at hpre
  exact ordinalSum_sup_ne_top _ _ (hne_top fun h ↦ h12 (OrdinalSum.inl_le_inl.mp h))
    (hne_top fun h ↦ h21 (OrdinalSum.inl_le_inl.mp h)) hpre

/-- Concrete non-BL witness: `OrdinalSum (Bool × Bool) Bool` admits no compatible BL-algebra. -/
theorem not_exists_hajekBLAlgebra_ordinalSum_bool_prod_bool :
    ¬ ∃ H : HajekBLAlgebra (OrdinalSum (Bool × Bool) Bool),
      H.toLattice = OrdinalSum.instLattice :=
  not_exists_hajekBLAlgebra_ordinalSum_of_not_total_chain (Bool × Bool) Bool (fun htot ↦ by
    rcases htot.total (true, false) (false, true) with h | h <;> exact absurd h (by decide))

-- Non-vacuity check: `OrdinalSum Bool Bool` inherits a compatible `HajekBLAlgebra` structure.
example : ∃ H : HajekBLAlgebra (OrdinalSum Bool Bool), H.toLattice = OrdinalSum.instLattice :=
  let hBool : HajekBLAlgebra Bool :=
    { mul := (· && ·), mul_assoc := by decide, one := true, one_mul := by decide,
      mul_one := by decide, mul_comm := by decide,
      npow := fun n b ↦ if n = 0 then true else b,
      npow_zero _ := rfl, npow_succ n b := by cases n <;> cases b <;> rfl,
      mul_le_iff_le_himp := by decide, one_eq_top := rfl, inf_eq_mul_himp := by decide,
      himp_sup_himp := by decide }
  ⟨@ordinalSumHajekBLAlgebra Bool Bool hBool ⟨le_total⟩ inferInstance hBool ⟨le_total⟩, rfl⟩

end BinaryOrdinalSum

end PaperLib.Logic.Fuzzy
