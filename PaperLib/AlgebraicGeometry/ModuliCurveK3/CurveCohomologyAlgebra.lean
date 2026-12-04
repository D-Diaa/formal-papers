module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Tensor Power of the Curve Cohomology Algebra

Explicit finite-dimensional graded-commutative `ℚ`-algebra `CurveCohomAlg g n` modeling
`H^*(C, ℚ)^{\otimes n}` for a genus-`g` curve `C`, together with the point classes `pt a`,
diagonal classes `delta a b`, symmetric point sum `sumPt`, and theta class `theta`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherFormula

open scoped BigOperators

/-! ### 1. Basis and Single-Factor Multiplication -/

/-- Basis elements of `H^*(C, ℚ)` for a genus-`g` curve: `one`, `alpha i`, `beta i`, `pt`. -/
inductive CurveBasis (g : ℕ) : Type
  | one
  | alpha (i : Fin g)
  | beta (i : Fin g)
  | pt
  deriving DecidableEq

namespace CurveBasis

/-- Explicit equivalence to a finite sum type, supplying `Fintype (CurveBasis g)`. -/
def toSum (g : ℕ) : CurveBasis g ≃ Unit ⊕ Fin g ⊕ Fin g ⊕ Unit where
  toFun
    | .one => Sum.inl ()
    | .alpha i => Sum.inr (Sum.inl i)
    | .beta i => Sum.inr (Sum.inr (Sum.inl i))
    | .pt => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl () => .one
    | Sum.inr (Sum.inl i) => .alpha i
    | Sum.inr (Sum.inr (Sum.inl i)) => .beta i
    | Sum.inr (Sum.inr (Sum.inr ())) => .pt
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | i | ⟨⟩ <;> rfl

instance instFintype (g : ℕ) : Fintype (CurveBasis g) :=
  Fintype.ofEquiv _ (toSum g).symm

/-- Cohomological degree in `{0, 1, 2}`. -/
def deg {g : ℕ} : CurveBasis g → ℕ
  | .one => 0
  | .alpha _ => 1
  | .beta _ => 1
  | .pt => 2

/-- Parity: `true` for odd classes (`alpha i`, `beta i`), `false` for even classes. -/
def isOdd {g : ℕ} : CurveBasis g → Bool
  | .one => false
  | .alpha _ => true
  | .beta _ => true
  | .pt => false

/-- Multiplication of two basis elements in `H^*(C, ℚ)`: returns `(coeff, basisElem)`. -/
def mulOne {g : ℕ} : CurveBasis g → CurveBasis g → ℚ × CurveBasis g
  | .one, y => (1, y)
  | x, .one => (1, x)
  | .alpha i, .beta j => if i = j then (1, .pt) else (0, .one)
  | .beta i, .alpha j => if i = j then (-1, .pt) else (0, .one)
  | _, _ => (0, .one)

lemma mulOne_one_left {g : ℕ} (y : CurveBasis g) : mulOne .one y = (1, y) := rfl

lemma mulOne_one_right {g : ℕ} (x : CurveBasis g) : mulOne x .one = (1, x) := by
  cases x <;> rfl

lemma mulOne_deg {g : ℕ} (x y : CurveBasis g) (h : (mulOne x y).1 ≠ 0) :
    (mulOne x y).2.deg = x.deg + y.deg := by
  cases x <;> cases y
  all_goals first
    | rfl
    | exact (h rfl).elim
    | (rename_i i j; by_cases hij : i = j
       · subst hij; simp [mulOne, deg]
       · exfalso; exact h (by simp [mulOne, hij]))

lemma mulOne_isOdd {g : ℕ} (x y : CurveBasis g) (h : (mulOne x y).1 ≠ 0) :
    (mulOne x y).2.isOdd = xor x.isOdd y.isOdd := by
  cases x <;> cases y
  all_goals first
    | rfl
    | exact (h rfl).elim
    | (rename_i i j; by_cases hij : i = j
       · subst hij; simp [mulOne, isOdd]
       · exfalso; exact h (by simp [mulOne, hij]))

lemma mulOne_comm {g : ℕ} (x y : CurveBasis g) :
    (mulOne x y).1 = (if x.isOdd && y.isOdd then -1 else 1) * (mulOne y x).1 ∧
    ((mulOne x y).1 ≠ 0 → (mulOne x y).2 = (mulOne y x).2) := by
  cases x <;> cases y
  all_goals first
    | (simp [mulOne, isOdd]; done)
    | (rename_i i j; by_cases hij : i = j
       · subst hij; simp [mulOne, isOdd]
       · simp [mulOne, isOdd, hij, Ne.symm hij])

lemma mulOne_assoc {g : ℕ} (x y z : CurveBasis g) :
    (mulOne x y).1 * (mulOne (mulOne x y).2 z).1 =
      (mulOne y z).1 * (mulOne x (mulOne y z).2).1 ∧
    ((mulOne x y).1 * (mulOne (mulOne x y).2 z).1 ≠ 0 →
      (mulOne (mulOne x y).2 z).2 = (mulOne x (mulOne y z).2).2) := by
  cases x <;> cases y <;> cases z <;> (simp only [mulOne]; repeat split_ifs) <;> simp_all

end CurveBasis

/-! ### 2. Basis Tuples and Koszul-Signed Multiplication -/

/-- Basis tuple of `H^*(C, ℚ)^{\otimes n}`. -/
abbrev BasisTuple (g n : ℕ) := Fin n → CurveBasis g

/-- Total cohomological degree of a basis tuple in `{0, ..., 2n}`. -/
def tupleDeg {g n : ℕ} (u : BasisTuple g n) : ℕ :=
  ∑ a : Fin n, (u a).deg

/-- Number of odd entries of a basis tuple. -/
def oddCount {g n : ℕ} (u : BasisTuple g n) : ℕ :=
  (Finset.univ.filter fun a : Fin n => (u a).isOdd).card

/-- Koszul sign `(-1)^{#{a < b | isOdd (u b) ∧ isOdd (v a)}}`. -/
def koszulSign {g n : ℕ} (u v : BasisTuple g n) : ℚ :=
  (-1 : ℚ) ^ (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ (u p.2).isOdd ∧ (v p.1).isOdd).card

/-- Coordinatewise product coefficient with Koszul sign. -/
def mulTupleCoeff {g n : ℕ} (u v : BasisTuple g n) : ℚ :=
  koszulSign u v * ∏ a : Fin n, (CurveBasis.mulOne (u a) (v a)).1

/-- Coordinatewise product target basis tuple. -/
def mulTupleTarget {g n : ℕ} (u v : BasisTuple g n) : BasisTuple g n :=
  fun a => (CurveBasis.mulOne (u a) (v a)).2

/-- The unit basis tuple `(one, ..., one)`. -/
def oneTuple (g n : ℕ) : BasisTuple g n := fun _ => .one

/-- The top basis tuple `(pt, ..., pt)`. -/
def ptTuple (g n : ℕ) : BasisTuple g n := fun _ => .pt

lemma mulTupleCoeff_ne_zero_iff {g n : ℕ} (u v : BasisTuple g n) :
    mulTupleCoeff u v ≠ 0 ↔ ∀ a : Fin n, (CurveBasis.mulOne (u a) (v a)).1 ≠ 0 := by
  unfold mulTupleCoeff koszulSign
  have hpow : ((-1 : ℚ) ^ (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (u p.2).isOdd ∧ (v p.1).isOdd).card) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  rw [mul_ne_zero_iff, and_iff_right hpow, Finset.prod_ne_zero_iff]
  simp

lemma mulTupleTarget_deg {g n : ℕ} (u v : BasisTuple g n) (h : mulTupleCoeff u v ≠ 0) :
    tupleDeg (mulTupleTarget u v) = tupleDeg u + tupleDeg v := by
  have ha := (mulTupleCoeff_ne_zero_iff u v).mp h
  unfold tupleDeg mulTupleTarget
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => CurveBasis.mulOne_deg (u a) (v a) (ha a)

lemma koszulSign_one_left {g n : ℕ} (v : BasisTuple g n) :
    koszulSign (oneTuple g n) v = 1 := by
  simp [koszulSign, oneTuple, CurveBasis.isOdd]

lemma koszulSign_one_right {g n : ℕ} (u : BasisTuple g n) :
    koszulSign u (oneTuple g n) = 1 := by
  simp [koszulSign, oneTuple, CurveBasis.isOdd]

lemma mulTupleCoeff_one_left {g n : ℕ} (v : BasisTuple g n) :
    mulTupleCoeff (oneTuple g n) v = 1 := by
  simp [mulTupleCoeff, koszulSign_one_left, oneTuple, CurveBasis.mulOne]

lemma mulTupleCoeff_one_right {g n : ℕ} (u : BasisTuple g n) :
    mulTupleCoeff u (oneTuple g n) = 1 := by
  simp [mulTupleCoeff, koszulSign_one_right, oneTuple, CurveBasis.mulOne_one_right]

lemma mulTupleTarget_one_left {g n : ℕ} (v : BasisTuple g n) :
    mulTupleTarget (oneTuple g n) v = v := by
  funext a; rfl

lemma mulTupleTarget_one_right {g n : ℕ} (u : BasisTuple g n) :
    mulTupleTarget u (oneTuple g n) = u := by
  funext a; exact congrArg Prod.snd (CurveBasis.mulOne_one_right (u a))

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
  simp [pow_add, pow_mul]

private lemma card_filter_xor_left_mod_two {n : ℕ} (p q r : Fin n → Bool) :
    (Finset.univ.filter fun x : Fin n × Fin n =>
      x.1 < x.2 ∧ xor (p x.2) (q x.2) ∧ r x.1).card % 2 =
    ((Finset.univ.filter fun x : Fin n × Fin n =>
        x.1 < x.2 ∧ p x.2 ∧ r x.1).card +
     (Finset.univ.filter fun x : Fin n × Fin n =>
        x.1 < x.2 ∧ q x.2 ∧ r x.1).card) % 2 := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have hmod : ∀ s : Finset (Fin n × Fin n),
      (∑ x ∈ s, (if x.1 < x.2 ∧ xor (p x.2) (q x.2) ∧ r x.1 then 1 else 0)) % 2 =
      (∑ x ∈ s, ((if x.1 < x.2 ∧ p x.2 ∧ r x.1 then 1 else 0) +
                 (if x.1 < x.2 ∧ q x.2 ∧ r x.1 then 1 else 0))) % 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s _ ih =>
      simp only [Finset.sum_cons]
      have hx : (if x.1 < x.2 ∧ xor (p x.2) (q x.2) ∧ r x.1 then 1 else 0) % 2 =
          ((if x.1 < x.2 ∧ p x.2 ∧ r x.1 then 1 else 0) +
           (if x.1 < x.2 ∧ q x.2 ∧ r x.1 then 1 else 0)) % 2 := by
        by_cases hlt : x.1 < x.2
        · cases p x.2 <;> cases q x.2 <;> cases r x.1 <;> simp [hlt]
        · simp [hlt]
      omega
  exact hmod Finset.univ

private lemma card_filter_xor_right_mod_two {n : ℕ} (p q r : Fin n → Bool) :
    (Finset.univ.filter fun x : Fin n × Fin n =>
      x.1 < x.2 ∧ p x.2 ∧ xor (q x.1) (r x.1)).card % 2 =
    ((Finset.univ.filter fun x : Fin n × Fin n =>
        x.1 < x.2 ∧ p x.2 ∧ q x.1).card +
     (Finset.univ.filter fun x : Fin n × Fin n =>
        x.1 < x.2 ∧ p x.2 ∧ r x.1).card) % 2 := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have hmod : ∀ s : Finset (Fin n × Fin n),
      (∑ x ∈ s, (if x.1 < x.2 ∧ p x.2 ∧ xor (q x.1) (r x.1) then 1 else 0)) % 2 =
      (∑ x ∈ s, ((if x.1 < x.2 ∧ p x.2 ∧ q x.1 then 1 else 0) +
                 (if x.1 < x.2 ∧ p x.2 ∧ r x.1 then 1 else 0))) % 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s _ ih =>
      simp only [Finset.sum_cons]
      have hx : (if x.1 < x.2 ∧ p x.2 ∧ xor (q x.1) (r x.1) then 1 else 0) % 2 =
          ((if x.1 < x.2 ∧ p x.2 ∧ q x.1 then 1 else 0) +
           (if x.1 < x.2 ∧ p x.2 ∧ r x.1 then 1 else 0)) % 2 := by
        by_cases hlt : x.1 < x.2
        · cases p x.2 <;> cases q x.1 <;> cases r x.1 <;> simp [hlt]
        · simp [hlt]
      omega
  exact hmod Finset.univ

lemma mulTuple_assoc {g n : ℕ} (u v w : BasisTuple g n) :
    mulTupleCoeff u v * mulTupleCoeff (mulTupleTarget u v) w =
      mulTupleCoeff v w * mulTupleCoeff u (mulTupleTarget v w) ∧
    (mulTupleCoeff u v * mulTupleCoeff (mulTupleTarget u v) w ≠ 0 →
      mulTupleTarget (mulTupleTarget u v) w = mulTupleTarget u (mulTupleTarget v w)) := by
  have hprod : (∏ a : Fin n, (CurveBasis.mulOne (u a) (v a)).1) *
        (∏ a : Fin n, (CurveBasis.mulOne (mulTupleTarget u v a) (w a)).1) =
      (∏ a : Fin n, (CurveBasis.mulOne (v a) (w a)).1) *
        (∏ a : Fin n, (CurveBasis.mulOne (u a) (mulTupleTarget v w a)).1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => (CurveBasis.mulOne_assoc (u a) (v a) (w a)).1
  by_cases h0 : (∏ a : Fin n, (CurveBasis.mulOne (u a) (v a)).1) *
      (∏ a : Fin n, (CurveBasis.mulOne (mulTupleTarget u v a) (w a)).1) = 0
  · have h0' : (∏ a : Fin n, (CurveBasis.mulOne (v a) (w a)).1) *
        (∏ a : Fin n, (CurveBasis.mulOne (u a) (mulTupleTarget v w a)).1) = 0 :=
      hprod.symm.trans h0
    have hl0 : mulTupleCoeff u v * mulTupleCoeff (mulTupleTarget u v) w = 0 := by
      unfold mulTupleCoeff
      calc
        _ = (koszulSign u v * koszulSign (mulTupleTarget u v) w) *
            ((∏ a, (CurveBasis.mulOne (u a) (v a)).1) *
              ∏ a, (CurveBasis.mulOne (mulTupleTarget u v a) (w a)).1) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hr0 : mulTupleCoeff v w * mulTupleCoeff u (mulTupleTarget v w) = 0 := by
      unfold mulTupleCoeff
      calc
        _ = (koszulSign v w * koszulSign u (mulTupleTarget v w)) *
            ((∏ a, (CurveBasis.mulOne (v a) (w a)).1) *
              ∏ a, (CurveBasis.mulOne (u a) (mulTupleTarget v w a)).1) := by ring
        _ = 0 := by rw [h0', mul_zero]
    exact ⟨hl0.trans hr0.symm, fun hne => (hne hl0).elim⟩
  · have h0' : (∏ a : Fin n, (CurveBasis.mulOne (v a) (w a)).1) *
        (∏ a : Fin n, (CurveBasis.mulOne (u a) (mulTupleTarget v w a)).1) ≠ 0 := by
      rwa [← hprod]
    have huv : ∀ a : Fin n, (CurveBasis.mulOne (u a) (v a)).1 ≠ 0 := fun a =>
      (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h0)) a (Finset.mem_univ a)
    have hvw : ∀ a : Fin n, (CurveBasis.mulOne (v a) (w a)).1 ≠ 0 := fun a =>
      (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h0')) a (Finset.mem_univ a)
    have hsign : koszulSign u v * koszulSign (mulTupleTarget u v) w =
        koszulSign v w * koszulSign u (mulTupleTarget v w) := by
      unfold koszulSign
      rw [← pow_add, ← pow_add]
      apply neg_one_pow_eq_of_mod_two
      have h1 : ∀ a, (mulTupleTarget u v a).isOdd = xor (u a).isOdd (v a).isOdd :=
        fun a => CurveBasis.mulOne_isOdd (u a) (v a) (huv a)
      have h2 : ∀ a, (mulTupleTarget v w a).isOdd = xor (v a).isOdd (w a).isOdd :=
        fun a => CurveBasis.mulOne_isOdd (v a) (w a) (hvw a)
      have hl : (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 < p.2 ∧ (mulTupleTarget u v p.2).isOdd ∧ (w p.1).isOdd).card % 2 =
          ((Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 < p.2 ∧ (u p.2).isOdd ∧ (w p.1).isOdd).card +
           (Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 < p.2 ∧ (v p.2).isOdd ∧ (w p.1).isOdd).card) % 2 := by
        simp_rw [h1]
        exact card_filter_xor_left_mod_two (fun a => (u a).isOdd)
          (fun a => (v a).isOdd) (fun a => (w a).isOdd)
      have hr : (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 < p.2 ∧ (u p.2).isOdd ∧ (mulTupleTarget v w p.1).isOdd).card % 2 =
          ((Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 < p.2 ∧ (u p.2).isOdd ∧ (v p.1).isOdd).card +
           (Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 < p.2 ∧ (u p.2).isOdd ∧ (w p.1).isOdd).card) % 2 := by
        simp_rw [h2]
        exact card_filter_xor_right_mod_two (fun a => (u a).isOdd)
          (fun a => (v a).isOdd) (fun a => (w a).isOdd)
      omega
    refine ⟨?_, fun _ => ?_⟩
    · unfold mulTupleCoeff
      calc
        _ = (koszulSign u v * koszulSign (mulTupleTarget u v) w) *
            ((∏ a, (CurveBasis.mulOne (u a) (v a)).1) *
              ∏ a, (CurveBasis.mulOne (mulTupleTarget u v a) (w a)).1) := by ring
        _ = (koszulSign v w * koszulSign u (mulTupleTarget v w)) *
            ((∏ a, (CurveBasis.mulOne (v a) (w a)).1) *
              ∏ a, (CurveBasis.mulOne (u a) (mulTupleTarget v w a)).1) := by rw [hsign, hprod]
        _ = _ := by ring
    · funext a
      have h2 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h0)) a (Finset.mem_univ a)
      exact (CurveBasis.mulOne_assoc (u a) (v a) (w a)).2 (mul_ne_zero (huv a) h2)

lemma mulTuple_comm_sign {g n : ℕ} (u v : BasisTuple g n) :
    mulTupleCoeff u v = (-1 : ℚ) ^ (oddCount u * oddCount v) * mulTupleCoeff v u ∧
    (mulTupleCoeff u v ≠ 0 → mulTupleTarget u v = mulTupleTarget v u) := by
  have hprod : ∏ a : Fin n, (CurveBasis.mulOne (u a) (v a)).1 =
      ((-1 : ℚ) ^ (Finset.univ.filter fun a : Fin n => (u a).isOdd ∧ (v a).isOdd).card) *
        ∏ a : Fin n, (CurveBasis.mulOne (v a) (u a)).1 := by
    have hpt : ∀ a : Fin n, (CurveBasis.mulOne (u a) (v a)).1 =
        (if (u a).isOdd && (v a).isOdd then (-1 : ℚ) else 1) *
          (CurveBasis.mulOne (v a) (u a)).1 :=
      fun a => (CurveBasis.mulOne_comm (u a) (v a)).1
    simp_rw [hpt, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2
  have hcount :
      (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ (u p.2).isOdd ∧ (v p.1).isOdd).card +
      (Finset.univ.filter fun a : Fin n => (u a).isOdd ∧ (v a).isOdd).card +
      (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ (v p.2).isOdd ∧ (u p.1).isOdd).card =
      oddCount u * oddCount v := by
    unfold oddCount
    rw [← Finset.card_product]
    let S1 := Finset.univ.filter fun p : Fin n × Fin n =>
      p.2 < p.1 ∧ (u p.1).isOdd ∧ (v p.2).isOdd
    let S2 := Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 = p.2 ∧ (u p.1).isOdd ∧ (v p.2).isOdd
    let S3 := Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (u p.1).isOdd ∧ (v p.2).isOdd
    have hd1 : Disjoint S1 S2 := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact (ne_of_lt h1.1) h2.1.symm
    have hd2 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp1 with h1 | h1
      · exact lt_asymm h1.1 hp2.1
      · exact (ne_of_lt hp2.1) h1.1
    have hunion : S1 ∪ S2 ∪ S3 =
        (Finset.univ.filter fun a : Fin n => (u a).isOdd) ×ˢ
        (Finset.univ.filter fun a : Fin n => (v a).isOdd) := by
      ext ⟨a, b⟩
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      constructor
      · rintro ((⟨_, hu, hv⟩ | ⟨_, hu, hv⟩) | ⟨_, hu, hv⟩) <;> exact ⟨hu, hv⟩
      · rintro ⟨hu, hv⟩
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exact Or.inr ⟨hlt, hu, hv⟩
        · exact Or.inl (Or.inr ⟨heq, hu, hv⟩)
        · exact Or.inl (Or.inl ⟨hgt, hu, hv⟩)
    have hc1 : (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ (u p.2).isOdd ∧ (v p.1).isOdd).card = S1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    have hc2 : (Finset.univ.filter fun a : Fin n =>
        (u a).isOdd ∧ (v a).isOdd).card = S2.card := by
      refine Finset.card_bij (fun a _ => (a, a)) ?_ ?_ ?_
      · intro a ha
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
      · intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
      · intro p hp
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨p.1, ?_, Prod.ext rfl hp.1⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.2.1, hp.1 ▸ hp.2.2⟩
    have hc3 : (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ (v p.2).isOdd ∧ (u p.1).isOdd).card = S3.card := by
      congr 1; ext p; simp [S3, and_comm]
    rw [hc1, hc2, hc3, ← Finset.card_union_of_disjoint hd1,
      ← Finset.card_union_of_disjoint hd2, hunion]
  refine ⟨?_, fun hne => ?_⟩
  · unfold mulTupleCoeff koszulSign
    rw [hprod]
    set c1 := (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (u p.2).isOdd ∧ (v p.1).isOdd).card
    set c2 := (Finset.univ.filter fun a : Fin n => (u a).isOdd ∧ (v a).isOdd).card
    set c3 := (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (v p.2).isOdd ∧ (u p.1).isOdd).card
    have hs : (-1 : ℚ) ^ c1 * (-1 : ℚ) ^ c2 =
        (-1 : ℚ) ^ (oddCount u * oddCount v) * (-1 : ℚ) ^ c3 := by
      rw [← pow_add, ← pow_add]
      apply neg_one_pow_eq_of_mod_two
      omega
    calc
      (-1 : ℚ) ^ c1 * ((-1 : ℚ) ^ c2 * ∏ a, (CurveBasis.mulOne (v a) (u a)).1)
        = ((-1 : ℚ) ^ c1 * (-1 : ℚ) ^ c2) * ∏ a, (CurveBasis.mulOne (v a) (u a)).1 := by ring
      _ = ((-1 : ℚ) ^ (oddCount u * oddCount v) * (-1 : ℚ) ^ c3) *
            ∏ a, (CurveBasis.mulOne (v a) (u a)).1 := by rw [hs]
      _ = _ := by ring
  · funext a
    exact (CurveBasis.mulOne_comm (u a) (v a)).2 ((mulTupleCoeff_ne_zero_iff u v).mp hne a)

/-! ### 3. The `ℚ`-Algebra `CurveCohomAlg g n` -/

/-- The cohomology algebra `H^*(C, ℚ)^{\otimes n}` represented on `BasisTuple g n`. -/
structure CurveCohomAlg (g n : ℕ) : Type where
  /-- Rational coefficient of each basis tuple `u : BasisTuple g n`. -/
  coeff : BasisTuple g n → ℚ

namespace CurveCohomAlg

variable {g n : ℕ}

@[ext]
lemma ext {x y : CurveCohomAlg g n} (h : ∀ u, x.coeff u = y.coeff u) : x = y := by
  cases x; cases y; congr; exact funext h

/-- Basis vector corresponding to `u : BasisTuple g n`. -/
def basis (u : BasisTuple g n) : CurveCohomAlg g n :=
  ⟨fun w => if w = u then 1 else 0⟩

instance : Zero (CurveCohomAlg g n) := ⟨⟨fun _ => 0⟩⟩
instance : One (CurveCohomAlg g n) := ⟨basis (oneTuple g n)⟩
instance : Add (CurveCohomAlg g n) := ⟨fun x y => ⟨fun u => x.coeff u + y.coeff u⟩⟩
instance : Neg (CurveCohomAlg g n) := ⟨fun x => ⟨fun u => -x.coeff u⟩⟩
instance : Sub (CurveCohomAlg g n) := ⟨fun x y => ⟨fun u => x.coeff u - y.coeff u⟩⟩
instance : SMul ℚ (CurveCohomAlg g n) := ⟨fun c x => ⟨fun u => c * x.coeff u⟩⟩
instance : SMul ℕ (CurveCohomAlg g n) := ⟨fun k x => ⟨fun u => (k : ℚ) * x.coeff u⟩⟩
instance : SMul ℤ (CurveCohomAlg g n) := ⟨fun k x => ⟨fun u => (k : ℚ) * x.coeff u⟩⟩

/-- Graded tensor product multiplication on `CurveCohomAlg g n`. -/
def mul (x y : CurveCohomAlg g n) : CurveCohomAlg g n :=
  ⟨fun w => ∑ u : BasisTuple g n, ∑ v : BasisTuple g n,
    if mulTupleTarget u v = w then x.coeff u * y.coeff v * mulTupleCoeff u v else 0⟩

instance : Mul (CurveCohomAlg g n) := ⟨mul⟩

@[simp] lemma zero_coeff (u : BasisTuple g n) : (0 : CurveCohomAlg g n).coeff u = 0 := rfl
@[simp] lemma add_coeff (x y : CurveCohomAlg g n) (u : BasisTuple g n) :
    (x + y).coeff u = x.coeff u + y.coeff u := rfl
@[simp] lemma neg_coeff (x : CurveCohomAlg g n) (u : BasisTuple g n) :
    (-x).coeff u = -x.coeff u := rfl
@[simp] lemma sub_coeff (x y : CurveCohomAlg g n) (u : BasisTuple g n) :
    (x - y).coeff u = x.coeff u - y.coeff u := rfl
@[simp] lemma smul_coeff (c : ℚ) (x : CurveCohomAlg g n) (u : BasisTuple g n) :
    (c • x).coeff u = c * x.coeff u := rfl
@[simp] lemma basis_coeff (u w : BasisTuple g n) :
    (basis u).coeff w = if w = u then 1 else 0 := rfl
lemma one_coeff (w : BasisTuple g n) :
    (1 : CurveCohomAlg g n).coeff w = if w = oneTuple g n then 1 else 0 := rfl
lemma mul_coeff (x y : CurveCohomAlg g n) (w : BasisTuple g n) :
    (x * y).coeff w = ∑ u : BasisTuple g n, ∑ v : BasisTuple g n,
      if mulTupleTarget u v = w then x.coeff u * y.coeff v * mulTupleCoeff u v else 0 := rfl

lemma basis_mul_basis (u v : BasisTuple g n) :
    basis u * basis v = mulTupleCoeff u v • basis (mulTupleTarget u v) := by
  ext w
  rw [mul_coeff, smul_coeff, basis_coeff]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp only [basis_coeff, ↓reduceIte, one_mul, eq_comm]
      split_ifs <;> ring
    · intro b _ hb; simp [hb]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _; simp [ha]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

private lemma sum_collapse_left (x y z : CurveCohomAlg g n) (w : BasisTuple g n) :
    ∑ a : BasisTuple g n, ∑ c : BasisTuple g n,
      (if mulTupleTarget a c = w then
        (∑ u : BasisTuple g n, ∑ v : BasisTuple g n,
          if mulTupleTarget u v = a then
            x.coeff u * y.coeff v * mulTupleCoeff u v else 0) *
          z.coeff c * mulTupleCoeff a c else 0) =
    ∑ u : BasisTuple g n, ∑ v : BasisTuple g n, ∑ c : BasisTuple g n,
      if mulTupleTarget (mulTupleTarget u v) c = w then
        x.coeff u * y.coeff v * z.coeff c *
          (mulTupleCoeff u v * mulTupleCoeff (mulTupleTarget u v) c) else 0 := by
  trans ∑ a : BasisTuple g n, ∑ c : BasisTuple g n,
      ∑ u : BasisTuple g n, ∑ v : BasisTuple g n,
        if mulTupleTarget u v = a ∧ mulTupleTarget a c = w then
          x.coeff u * y.coeff v * z.coeff c *
            (mulTupleCoeff u v * mulTupleCoeff a c) else 0
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases hac : mulTupleTarget a c = w
    · simp only [hac, ↓reduceIte, and_true]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    · simp [hac]
  · rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext c
      rw [Finset.sum_comm]
      arg 2; ext u
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext u
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (mulTupleTarget u v)]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sum_collapse_right (x y z : CurveCohomAlg g n) (w : BasisTuple g n) :
    ∑ u : BasisTuple g n, ∑ b : BasisTuple g n,
      (if mulTupleTarget u b = w then
        x.coeff u *
          (∑ v : BasisTuple g n, ∑ c : BasisTuple g n,
            if mulTupleTarget v c = b then
              y.coeff v * z.coeff c * mulTupleCoeff v c else 0) *
          mulTupleCoeff u b else 0) =
    ∑ u : BasisTuple g n, ∑ v : BasisTuple g n, ∑ c : BasisTuple g n,
      if mulTupleTarget u (mulTupleTarget v c) = w then
        x.coeff u * y.coeff v * z.coeff c *
          (mulTupleCoeff v c * mulTupleCoeff u (mulTupleTarget v c)) else 0 := by
  trans ∑ u : BasisTuple g n, ∑ b : BasisTuple g n,
      ∑ v : BasisTuple g n, ∑ c : BasisTuple g n,
        if mulTupleTarget v c = b ∧ mulTupleTarget u b = w then
          x.coeff u * y.coeff v * z.coeff c *
            (mulTupleCoeff v c * mulTupleCoeff u b) else 0
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hub : mulTupleTarget u b = w
    · simp only [hub, ↓reduceIte, and_true]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    · simp [hub]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext v
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (mulTupleTarget v c)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim

instance : Ring (CurveCohomAlg g n) where
  add_assoc x y z := by ext u; exact add_assoc _ _ _
  zero_add x := by ext u; exact zero_add _
  add_zero x := by ext u; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero x := by ext u; change (0 : ℚ) * x.coeff u = 0; simp
  nsmul_succ k x := by
    ext u
    change ((k + 1 : ℕ) : ℚ) * x.coeff u = (k : ℚ) * x.coeff u + x.coeff u
    push_cast; ring
  zsmul := (· • ·)
  zsmul_zero' x := by ext u; change (0 : ℚ) * x.coeff u = 0; simp
  zsmul_succ' k x := by
    ext u
    change ((k.succ : ℤ) : ℚ) * x.coeff u = ((k : ℤ) : ℚ) * x.coeff u + x.coeff u
    push_cast; ring
  zsmul_neg' k x := by
    ext u
    change ((Int.negSucc k : ℤ) : ℚ) * x.coeff u = -(((k + 1 : ℕ) : ℚ) * x.coeff u)
    simp [Int.negSucc_eq]; ring
  sub_eq_add_neg x y := by ext u; exact sub_eq_add_neg _ _
  neg_add_cancel x := by ext u; exact neg_add_cancel _
  add_comm x y := by ext u; exact add_comm _ _
  left_distrib x y z := by
    ext w
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  right_distrib x y z := by
    ext w
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  zero_mul x := by ext w; simp [mul_coeff]
  mul_zero x := by ext w; simp [mul_coeff]
  one_mul x := by
    ext w
    rw [mul_coeff, Finset.sum_eq_single (oneTuple g n)]
    · rw [Finset.sum_eq_single w]
      · simp [one_coeff, mulTupleTarget_one_left, mulTupleCoeff_one_left]
      · intro v _ hv; simp [mulTupleTarget_one_left, hv]
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    · intro u _ hu; apply Finset.sum_eq_zero; intro v _; simp [one_coeff, hu]
    · intro h1; exact (h1 (Finset.mem_univ _)).elim
  mul_one x := by
    ext w
    rw [mul_coeff, Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single (oneTuple g n)]
      · simp [one_coeff, mulTupleTarget_one_right, mulTupleCoeff_one_right]
      · intro v _ hv; simp [one_coeff, hv]
      · intro h1; exact (h1 (Finset.mem_univ _)).elim
    · intro u _ hu
      apply Finset.sum_eq_zero; intro v _
      by_cases hv : v = oneTuple g n
      · subst hv; simp [mulTupleTarget_one_right, hu]
      · simp [one_coeff, hv]
    · intro hw; exact (hw (Finset.mem_univ w)).elim
  mul_assoc x y z := by
    ext w
    simp only [mul_coeff]
    rw [sum_collapse_left, sum_collapse_right]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨hc, ht⟩ := mulTuple_assoc u v c
    by_cases hzero : mulTupleCoeff u v * mulTupleCoeff (mulTupleTarget u v) c = 0
    · have hzero' : mulTupleCoeff v c * mulTupleCoeff u (mulTupleTarget v c) = 0 :=
        hc.symm.trans hzero
      simp [hzero, hzero']
    · rw [hc, ht hzero]

private lemma smul_mul_left (c : ℚ) (x y : CurveCohomAlg g n) :
    (c • x) * y = c • (x * y) := by
  ext w
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

private lemma mul_smul_right (c : ℚ) (x y : CurveCohomAlg g n) :
    x * (c • y) = c • (x * y) := by
  ext w
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

instance : Algebra ℚ (CurveCohomAlg g n) where
  algebraMap :=
    { toFun := fun c => c • (1 : CurveCohomAlg g n)
      map_one' := by ext u; simp [smul_coeff]
      map_mul' := fun a b => by
        rw [smul_mul_left, one_mul]
        ext u; simp [smul_coeff, mul_assoc]
      map_zero' := by ext u; simp [smul_coeff]
      map_add' := fun a b => by ext u; simp [smul_coeff, add_mul] }
  commutes' c x := by
    change (c • (1 : CurveCohomAlg g n)) * x = x * (c • (1 : CurveCohomAlg g n))
    rw [smul_mul_left, mul_smul_right, one_mul, mul_one]
  smul_def' c x := by
    change c • x = (c • (1 : CurveCohomAlg g n)) * x
    rw [smul_mul_left, one_mul]

lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → CurveCohomAlg g n) (u : BasisTuple g n) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Top-degree integral `∫_{C^n} x`, extracting the coefficient of `(pt, ..., pt)`. -/
def integral (x : CurveCohomAlg g n) : ℚ :=
  x.coeff (ptTuple g n)

@[simp] lemma integral_zero : integral (0 : CurveCohomAlg g n) = 0 := rfl
@[simp] lemma integral_add (x y : CurveCohomAlg g n) :
    integral (x + y) = integral x + integral y := rfl
@[simp] lemma integral_sub (x y : CurveCohomAlg g n) :
    integral (x - y) = integral x - integral y := rfl
@[simp] lemma integral_neg (x : CurveCohomAlg g n) :
    integral (-x) = -integral x := rfl
@[simp] lemma integral_smul (c : ℚ) (x : CurveCohomAlg g n) :
    integral (c • x) = c * integral x := rfl

lemma integral_sum {ι : Type*} (s : Finset ι) (f : ι → CurveCohomAlg g n) :
    integral (∑ i ∈ s, f i) = ∑ i ∈ s, integral (f i) :=
  sum_coeff s f (ptTuple g n)

/-! ### 4. Even Subalgebra and Minimum Degree -/

/-- Predicate that `x` is supported on basis tuples with an even number of odd entries. -/
def IsEven (x : CurveCohomAlg g n) : Prop :=
  ∀ u : BasisTuple g n, x.coeff u ≠ 0 → Even (oddCount u)

lemma IsEven.mul_comm {x : CurveCohomAlg g n} (hx : x.IsEven) (y : CurveCohomAlg g n) :
    x * y = y * x := by
  ext w
  rw [mul_coeff, mul_coeff]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hxu : x.coeff u = 0
  · simp only [hxu, zero_mul, mul_zero, ite_self]
  · obtain ⟨hc, ht⟩ := mulTuple_comm_sign u v
    rw [(hx u hxu).mul_right (oddCount v) |>.neg_one_pow, one_mul] at hc
    by_cases hmc : mulTupleCoeff u v = 0
    · have hmc' : mulTupleCoeff v u = 0 := hc.symm.trans hmc
      simp [hmc, hmc']
    · rw [hc, ht hmc]
      split_ifs <;> ring

lemma IsEven.zero : (0 : CurveCohomAlg g n).IsEven := fun _ h => (h rfl).elim

lemma IsEven.one : (1 : CurveCohomAlg g n).IsEven := by
  intro u hu
  have : u = oneTuple g n := by
    by_contra h; exact hu (by simp [one_coeff, h])
  subst this
  simp [oddCount, oneTuple, CurveBasis.isOdd]

lemma IsEven.add {x y : CurveCohomAlg g n} (hx : x.IsEven) (hy : y.IsEven) :
    (x + y).IsEven := by
  intro u hu
  rw [add_coeff] at hu
  by_cases h : x.coeff u = 0
  · rw [h, zero_add] at hu; exact hy u hu
  · exact hx u h

lemma IsEven.neg {x : CurveCohomAlg g n} (hx : x.IsEven) : (-x).IsEven := by
  intro u hu; rw [neg_coeff, neg_ne_zero] at hu; exact hx u hu

lemma IsEven.sub {x y : CurveCohomAlg g n} (hx : x.IsEven) (hy : y.IsEven) :
    (x - y).IsEven := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma IsEven.smul (c : ℚ) {x : CurveCohomAlg g n} (hx : x.IsEven) :
    (c • x).IsEven := by
  intro u hu; rw [smul_coeff] at hu; exact hx u (right_ne_zero_of_mul hu)

lemma IsEven.mul {x y : CurveCohomAlg g n} (hx : x.IsEven) (hy : y.IsEven) :
    (x * y).IsEven := by
  intro w hw
  rw [mul_coeff] at hw
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  split_ifs at hv with htw
  · have hxu : x.coeff u ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
    have hyv : y.coeff v ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
    have ha := (mulTupleCoeff_ne_zero_iff u v).mp (right_ne_zero_of_mul hv)
    rw [← htw]
    have h1 : ∀ a : Fin n, (mulTupleTarget u v a).isOdd = xor (u a).isOdd (v a).isOdd :=
      fun a => CurveBasis.mulOne_isOdd (u a) (v a) (ha a)
    have hparity : oddCount (mulTupleTarget u v) % 2 = (oddCount u + oddCount v) % 2 := by
      unfold oddCount
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      have hsum : ∀ s : Finset (Fin n),
          (∑ a ∈ s, if (mulTupleTarget u v a).isOdd then 1 else 0) % 2 =
          (∑ a ∈ s, ((if (u a).isOdd then 1 else 0) + (if (v a).isOdd then 1 else 0))) % 2 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, h1 a]
          have : (if xor (u a).isOdd (v a).isOdd then 1 else 0) % 2 =
              ((if (u a).isOdd then 1 else 0) + (if (v a).isOdd then 1 else 0)) % 2 := by
            cases (u a).isOdd <;> cases (v a).isOdd <;> decide
          omega
      exact hsum Finset.univ
    obtain ⟨ku, hku⟩ := hx u hxu
    obtain ⟨kv, hkv⟩ := hy v hyv
    rw [Nat.even_iff]
    omega
  · exact (hv rfl).elim

lemma IsEven.sum {ι : Type*} {s : Finset ι} {f : ι → CurveCohomAlg g n}
    (hf : ∀ i ∈ s, (f i).IsEven) : (∑ i ∈ s, f i).IsEven := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsEven.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsEven.pow {x : CurveCohomAlg g n} (hx : x.IsEven) (k : ℕ) : (x ^ k).IsEven := by
  induction k with
  | zero => simpa using IsEven.one
  | succ k ih => rw [pow_succ]; exact ih.mul hx

/-- Predicate that `x` is supported on basis tuples of cohomological degree `≥ d`. -/
def HasMinDeg (d : ℕ) (x : CurveCohomAlg g n) : Prop :=
  ∀ u : BasisTuple g n, x.coeff u ≠ 0 → d ≤ tupleDeg u

lemma HasMinDeg.zero (d : ℕ) : (0 : CurveCohomAlg g n).HasMinDeg d := fun _ h => (h rfl).elim

lemma HasMinDeg.add {d : ℕ} {x y : CurveCohomAlg g n}
    (hx : x.HasMinDeg d) (hy : y.HasMinDeg d) : (x + y).HasMinDeg d := by
  intro u hu
  rw [add_coeff] at hu
  by_cases h : x.coeff u = 0
  · rw [h, zero_add] at hu; exact hy u hu
  · exact hx u h

lemma HasMinDeg.neg {d : ℕ} {x : CurveCohomAlg g n} (hx : x.HasMinDeg d) : (-x).HasMinDeg d := by
  intro u hu; rw [neg_coeff, neg_ne_zero] at hu; exact hx u hu

lemma HasMinDeg.sub {d : ℕ} {x y : CurveCohomAlg g n}
    (hx : x.HasMinDeg d) (hy : y.HasMinDeg d) : (x - y).HasMinDeg d := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma HasMinDeg.smul {d : ℕ} (c : ℚ) {x : CurveCohomAlg g n} (hx : x.HasMinDeg d) :
    (c • x).HasMinDeg d := by
  intro u hu; rw [smul_coeff] at hu; exact hx u (right_ne_zero_of_mul hu)

lemma HasMinDeg.sum {ι : Type*} {d : ℕ} {s : Finset ι} {f : ι → CurveCohomAlg g n}
    (hf : ∀ i ∈ s, (f i).HasMinDeg d) : (∑ i ∈ s, f i).HasMinDeg d := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasMinDeg.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma HasMinDeg.mul {d₁ d₂ : ℕ} {x y : CurveCohomAlg g n}
    (hx : x.HasMinDeg d₁) (hy : y.HasMinDeg d₂) :
    (x * y).HasMinDeg (d₁ + d₂) := by
  intro w hw
  rw [mul_coeff] at hw
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  split_ifs at hv with htw
  · rw [← htw, mulTupleTarget_deg u v (right_ne_zero_of_mul hv)]
    exact Nat.add_le_add (hx u (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
      (hy v (right_ne_zero_of_mul (left_ne_zero_of_mul hv)))
  · exact (hv rfl).elim

lemma HasMinDeg.pow {d : ℕ} {x : CurveCohomAlg g n} (hx : x.HasMinDeg d) (k : ℕ) :
    (x ^ k).HasMinDeg (k * d) := by
  induction k with
  | zero => intro u _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

lemma tupleDeg_le (u : BasisTuple g n) : tupleDeg u ≤ 2 * n := by
  unfold tupleDeg
  calc
    ∑ a : Fin n, (u a).deg ≤ ∑ _ : Fin n, 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      cases u a <;> simp [CurveBasis.deg]
    _ = 2 * n := by simp [mul_comm]

lemma eq_zero_of_hasMinDeg_gt {x : CurveCohomAlg g n} {d : ℕ} (hd : 2 * n < d)
    (hx : x.HasMinDeg d) : x = 0 := by
  ext u
  by_contra hne
  have h1 := hx u hne
  have h2 := tupleDeg_le u
  omega

/-! ### 5. Geometric Classes: `pt`, `gamma`, `delta`, `sumPt`, `theta` -/

/-- Single-factor basis tuple with `b` at `a` and `one` elsewhere. -/
def insTuple (a : Fin n) (b : CurveBasis g) : BasisTuple g n :=
  Function.update (oneTuple g n) a b

/-- Single-factor element in `CurveCohomAlg g n`. -/
def single (a : Fin n) (b : CurveBasis g) : CurveCohomAlg g n :=
  basis (insTuple a b)

/-- Point class `pt_a`. -/
def pt (a : Fin n) : CurveCohomAlg g n :=
  single a .pt

/-- Künneth off-diagonal class `γ_{a, b}`. -/
def gamma (a b : Fin n) : CurveCohomAlg g n :=
  ∑ i : Fin g, (single a (.beta i) * single b (.alpha i) -
    single a (.alpha i) * single b (.beta i))

/-- Diagonal class `Δ_{a, b} = pt_a + pt_b + γ_{a, b}`. -/
def delta (a b : Fin n) : CurveCohomAlg g n :=
  pt a + pt b + gamma a b

/-- Symmetric point sum `X = ∑_a pt_a`. -/
def sumPt (g n : ℕ) : CurveCohomAlg g n :=
  ∑ a : Fin n, pt a

/-- Individual theta component `θ_i = (∑_a α_{i, a})(∑_b β_{i, b})`. -/
def thetaComp (i : Fin g) : CurveCohomAlg g n :=
  (∑ a : Fin n, single a (.alpha i)) * (∑ b : Fin n, single b (.beta i))

/-- Theta class `θ = ∑_i θ_i`. -/
def theta (g n : ℕ) : CurveCohomAlg g n :=
  ∑ i : Fin g, thetaComp i

lemma single_mul_single_same (a : Fin n) (x y : CurveBasis g) :
    single a x * single a y = (CurveBasis.mulOne x y).1 • single a (CurveBasis.mulOne x y).2 := by
  unfold single
  rw [basis_mul_basis]
  have hks : koszulSign (insTuple a x) (insTuple a y) = 1 := by
    unfold koszulSign
    have hempty : (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ (insTuple a x p.2).isOdd ∧ (insTuple a y p.1).isOdd) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ h
      have h2 : p.2 = a := by
        by_contra hne
        simp [insTuple, Function.update_of_ne hne, oneTuple, CurveBasis.isOdd] at h
      have h1 : p.1 = a := by
        by_contra hne
        simp [insTuple, Function.update_of_ne hne, oneTuple, CurveBasis.isOdd] at h
      exact (ne_of_lt h.1) (h1.trans h2.symm)
    rw [hempty, Finset.card_empty, pow_zero]
  have hmc : mulTupleCoeff (insTuple a x) (insTuple a y) = (CurveBasis.mulOne x y).1 := by
    unfold mulTupleCoeff
    rw [hks, one_mul, Finset.prod_eq_single a]
    · simp [insTuple]
    · intro c _ hc; simp [insTuple, Function.update_of_ne hc, oneTuple, CurveBasis.mulOne]
    · intro h; exact (h (Finset.mem_univ a)).elim
  rw [hmc]
  by_cases h0 : (CurveBasis.mulOne x y).1 = 0
  · simp [h0]
  · congr 1
    ext w
    have ht : mulTupleTarget (insTuple a x) (insTuple a y) =
        insTuple a (CurveBasis.mulOne x y).2 := by
      funext c
      by_cases hc : c = a
      · subst hc; simp [mulTupleTarget, insTuple]
      · simp [mulTupleTarget, insTuple, Function.update_of_ne hc, oneTuple, CurveBasis.mulOne]
    rw [ht]

lemma single_mul_single_ne {a b : Fin n} (hab : a ≠ b) (x y : CurveBasis g) :
    single a x * single b y =
      (if b < a ∧ x.isOdd ∧ y.isOdd then (-1 : ℚ) else 1) •
        basis (Function.update (insTuple a x) b y) := by
  unfold single
  rw [basis_mul_basis]
  have hks : koszulSign (insTuple a x) (insTuple b y) =
      if b < a ∧ x.isOdd ∧ y.isOdd then (-1 : ℚ) else 1 := by
    unfold koszulSign
    by_cases hcond : b < a ∧ x.isOdd ∧ y.isOdd
    · have hsing : (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ (insTuple a x p.2).isOdd ∧ (insTuple b y p.1).isOdd) = {(b, a)} := by
        ext ⟨p1, p2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, hp2, hp1⟩
          have h2 : p2 = a := by
            by_contra hne
            simp [insTuple, Function.update_of_ne hne, oneTuple, CurveBasis.isOdd] at hp2
          have h1 : p1 = b := by
            by_contra hne
            simp [insTuple, Function.update_of_ne hne, oneTuple, CurveBasis.isOdd] at hp1
          exact ⟨h1, h2⟩
        · rintro ⟨rfl, rfl⟩; simpa [insTuple] using hcond
      rw [hsing, Finset.card_singleton, pow_one]
      simp [hcond]
    · have hempty : (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ (insTuple a x p.2).isOdd ∧ (insTuple b y p.1).isOdd) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨p1, p2⟩ _ ⟨hlt, hp2, hp1⟩
        have h2 : p2 = a := by
          by_contra hne
          simp [insTuple, Function.update_of_ne hne, oneTuple, CurveBasis.isOdd] at hp2
        have h1 : p1 = b := by
          by_contra hne
          simp [insTuple, Function.update_of_ne hne, oneTuple, CurveBasis.isOdd] at hp1
        subst h1; subst h2
        simp only [insTuple, Function.update_self] at hp1 hp2
        exact hcond ⟨hlt, hp2, hp1⟩
      rw [hempty, Finset.card_empty, pow_zero]
      simp [hcond]
  have hprod : ∏ c : Fin n, (CurveBasis.mulOne (insTuple a x c) (insTuple b y c)).1 = 1 := by
    apply Finset.prod_eq_one
    intro c _
    by_cases hca : c = a
    · subst hca
      simp [insTuple, Function.update_of_ne hab, oneTuple, CurveBasis.mulOne_one_right]
    · by_cases hcb : c = b
      · subst hcb
        simp [insTuple, Function.update_of_ne hca, oneTuple, CurveBasis.mulOne_one_left]
      · simp [insTuple, Function.update_of_ne hca, Function.update_of_ne hcb, oneTuple,
          CurveBasis.mulOne]
  have ht : mulTupleTarget (insTuple a x) (insTuple b y) =
      Function.update (insTuple a x) b y := by
    funext c
    by_cases hcb : c = b
    · subst hcb
      simp [mulTupleTarget, insTuple, Function.update_of_ne hab.symm, oneTuple,
        CurveBasis.mulOne_one_left]
    · by_cases hca : c = a
      · subst hca
        simp [mulTupleTarget, insTuple, Function.update_of_ne hcb, oneTuple,
          CurveBasis.mulOne_one_right]
      · simp [mulTupleTarget, insTuple, Function.update_of_ne hca, Function.update_of_ne hcb,
          oneTuple, CurveBasis.mulOne]
  rw [mulTupleCoeff, hks, hprod, mul_one, ht]

lemma single_comm_ne {a b : Fin n} (hab : a ≠ b) (x y : CurveBasis g) :
    single a x * single b y =
      (if x.isOdd ∧ y.isOdd then (-1 : ℚ) else 1) • (single b y * single a x) := by
  rw [single_mul_single_ne hab, single_mul_single_ne hab.symm]
  have hupd : Function.update (insTuple a x) b y = Function.update (insTuple b y) a x := by
    funext c
    by_cases hcb : c = b
    · subst hcb; simp [Function.update_of_ne hab.symm, insTuple]
    · by_cases hca : c = a
      · subst hca; simp [Function.update_of_ne hcb, insTuple]
      · simp [Function.update_of_ne hcb, Function.update_of_ne hca, insTuple]
  rw [hupd, smul_smul]
  congr 1
  by_cases ho : x.isOdd ∧ y.isOdd
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · simp [ho, hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [ho, hgt, not_lt.mpr (le_of_lt hgt)]
  · have h2 : ¬(a < b ∧ y.isOdd ∧ x.isOdd) := fun h => ho ⟨h.2.2, h.2.1⟩
    simp [ho, h2]

lemma isEven_pt (a : Fin n) : (pt (g := g) a).IsEven := by
  intro u hu
  have : u = insTuple a .pt := by
    by_contra h; exact hu (by simp [pt, single, basis_coeff, h])
  subst this
  have : oddCount (g := g) (insTuple a .pt) = 0 := by
    unfold oddCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _
    by_cases hc : c = a
    · subst hc; simp [insTuple, CurveBasis.isOdd]
    · simp [insTuple, Function.update_of_ne hc, oneTuple, CurveBasis.isOdd]
  rw [this]; exact ⟨0, rfl⟩

lemma isEven_single_pair (a b : Fin n) (x y : CurveBasis g) (hx : x.isOdd) (hy : y.isOdd) :
    (single a x * single b y).IsEven := by
  by_cases hab : a = b
  · subst hab
    rw [single_mul_single_same]
    intro u hu
    rw [smul_coeff] at hu
    have h1 := left_ne_zero_of_mul hu
    have h2 : u = insTuple a (CurveBasis.mulOne x y).2 := by
      by_contra h; exact right_ne_zero_of_mul hu (by simp [single, basis_coeff, h])
    subst h2
    have hodd : (CurveBasis.mulOne x y).2.isOdd = false := by
      rw [CurveBasis.mulOne_isOdd x y h1, hx, hy]; rfl
    have : oddCount (insTuple a (CurveBasis.mulOne x y).2) = 0 := by
      unfold oddCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      by_cases hc : c = a
      · subst hc; simp [insTuple, hodd]
      · simp [insTuple, Function.update_of_ne hc, oneTuple, CurveBasis.isOdd]
    rw [this]; exact ⟨0, rfl⟩
  · rw [single_mul_single_ne hab]
    intro u hu
    rw [smul_coeff] at hu
    have h2 : u = Function.update (insTuple a x) b y := by
      by_contra h; exact right_ne_zero_of_mul hu (by simp [basis_coeff, h])
    subst h2
    have hset : (Finset.univ.filter fun c : Fin n =>
        (Function.update (insTuple a x) b y c).isOdd) = {a, b} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hcb : c = b
      · subst hcb; simp [hy]
      · by_cases hca : c = a
        · subst hca; simp [Function.update_of_ne hcb, insTuple, hx]
        · simp [insTuple, oneTuple, CurveBasis.isOdd, hca, hcb]
    unfold oddCount
    rw [hset, Finset.card_pair hab]
    exact even_two

lemma isEven_gamma (a b : Fin n) : (gamma (g := g) a b).IsEven :=
  IsEven.sum fun i _ =>
    (isEven_single_pair a b (.beta i) (.alpha i) rfl rfl).sub
      (isEven_single_pair a b (.alpha i) (.beta i) rfl rfl)

lemma isEven_delta (a b : Fin n) : (delta (g := g) a b).IsEven :=
  ((isEven_pt a).add (isEven_pt b)).add (isEven_gamma a b)

lemma isEven_sumPt : (sumPt g n).IsEven := IsEven.sum fun a _ => isEven_pt a

lemma isEven_thetaComp (i : Fin g) : (thetaComp (n := n) i).IsEven := by
  unfold thetaComp
  rw [Finset.sum_mul]
  refine IsEven.sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact IsEven.sum fun b _ => isEven_single_pair a b (.alpha i) (.beta i) rfl rfl

lemma isEven_theta : (theta g n).IsEven := IsEven.sum fun i _ => isEven_thetaComp i

lemma hasMinDeg_single (a : Fin n) (x : CurveBasis g) : (single a x).HasMinDeg x.deg := by
  intro u hu
  have : u = insTuple a x := by
    by_contra h; exact hu (by simp [single, basis_coeff, h])
  subst this
  unfold tupleDeg
  rw [Finset.sum_eq_single a]
  · simp [insTuple]
  · intro c _ hc; simp [insTuple, Function.update_of_ne hc, oneTuple, CurveBasis.deg]
  · intro h; exact (h (Finset.mem_univ a)).elim

lemma hasMinDeg_pt (a : Fin n) : (pt (g := g) a).HasMinDeg 2 := hasMinDeg_single a .pt

lemma hasMinDeg_gamma (a b : Fin n) : (gamma (g := g) a b).HasMinDeg 2 :=
  HasMinDeg.sum fun i _ =>
    ((hasMinDeg_single a (.beta i)).mul (hasMinDeg_single b (.alpha i))).sub
      ((hasMinDeg_single a (.alpha i)).mul (hasMinDeg_single b (.beta i)))

lemma hasMinDeg_delta (a b : Fin n) : (delta (g := g) a b).HasMinDeg 2 :=
  ((hasMinDeg_pt a).add (hasMinDeg_pt b)).add (hasMinDeg_gamma a b)

lemma hasMinDeg_sumPt : (sumPt g n).HasMinDeg 2 := HasMinDeg.sum fun a _ => hasMinDeg_pt a

lemma hasMinDeg_thetaComp (i : Fin g) : (thetaComp (n := n) i).HasMinDeg 2 := by
  unfold thetaComp
  rw [Finset.sum_mul]
  refine HasMinDeg.sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact HasMinDeg.sum fun b _ => (hasMinDeg_single a (.alpha i)).mul (hasMinDeg_single b (.beta i))

lemma hasMinDeg_theta : (theta g n).HasMinDeg 2 := HasMinDeg.sum fun i _ => hasMinDeg_thetaComp i

lemma pt_mul_pt_self (a : Fin n) : pt (g := g) a * pt a = 0 := by
  unfold pt; rw [single_mul_single_same]; simp [CurveBasis.mulOne]

lemma single_mul_pt_self (a : Fin n) (x : CurveBasis g) (hx : x.isOdd) :
    single a x * pt a = 0 := by
  unfold pt; rw [single_mul_single_same]
  cases x <;> simp [CurveBasis.isOdd, CurveBasis.mulOne] at hx ⊢

lemma gamma_symm {a b : Fin n} (hab : a ≠ b) : gamma (g := g) a b = gamma b a := by
  unfold gamma
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_comm_ne hab (.beta i) (.alpha i), single_comm_ne hab (.alpha i) (.beta i)]
  simp [CurveBasis.isOdd, sub_eq_add_neg, add_comm]

lemma delta_symm {a b : Fin n} (hab : a ≠ b) : delta (g := g) a b = delta b a := by
  unfold delta
  rw [gamma_symm hab, add_comm (pt a) (pt b)]

lemma gamma_mul_pt_left (a b : Fin n) : gamma (g := g) a b * pt a = 0 := by
  unfold gamma
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero; intro i _
  rw [sub_mul]
  have h1 : single a (.beta i) * single b (.alpha i) * pt a = 0 := by
    rw [mul_assoc, (isEven_pt a).mul_comm (single b (.alpha i)) |>.symm, ← mul_assoc,
      single_mul_pt_self a (.beta i) rfl, zero_mul]
  have h2 : single a (.alpha i) * single b (.beta i) * pt a = 0 := by
    rw [mul_assoc, (isEven_pt a).mul_comm (single b (.beta i)) |>.symm, ← mul_assoc,
      single_mul_pt_self a (.alpha i) rfl, zero_mul]
  rw [h1, h2, sub_self]

lemma gamma_mul_pt_right {a b : Fin n} (hab : a ≠ b) : gamma (g := g) a b * pt b = 0 := by
  rw [gamma_symm hab]; exact gamma_mul_pt_left b a

lemma delta_mul_pt_left {a b : Fin n} :
    delta (g := g) a b * pt a = pt a * pt b := by
  unfold delta
  rw [add_mul, add_mul, pt_mul_pt_self, zero_add, gamma_mul_pt_left a b, add_zero,
    (isEven_pt a).mul_comm (pt b)]

lemma delta_mul_pt_right {a b : Fin n} (hab : a ≠ b) :
    delta (g := g) a b * pt b = pt a * pt b := by
  rw [delta_symm hab, delta_mul_pt_left, (isEven_pt a).mul_comm (pt b)]

private lemma single_pair_mul_single_pair {a b : Fin n} (hab : a ≠ b)
    (x₁ x₂ y₁ y₂ : CurveBasis g) (hx₂ : x₂.isOdd) (hy₁ : y₁.isOdd) :
    (single a x₁ * single b x₂) * (single a y₁ * single b y₂) =
      (-1 : ℚ) • ((single a x₁ * single a y₁) * (single b x₂ * single b y₂)) := by
  calc
    _ = single a x₁ * (single b x₂ * single a y₁) * single b y₂ := by simp only [mul_assoc]
    _ = single a x₁ * ((-1 : ℚ) • (single a y₁ * single b x₂)) * single b y₂ := by
      rw [single_comm_ne hab.symm x₂ y₁]; simp [hx₂, hy₁]
    _ = (-1 : ℚ) • ((single a x₁ * single a y₁) * (single b x₂ * single b y₂)) := by
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

lemma gamma_mul_gamma_self {a b : Fin n} (hab : a ≠ b) :
    gamma (g := g) a b * gamma a b = (-2 * (g : ℚ)) • (pt a * pt b) := by
  unfold gamma
  rw [Finset.sum_mul]
  have hinner : ∀ i : Fin g,
      (single a (.beta i) * single b (.alpha i) - single a (.alpha i) * single b (.beta i)) *
        ∑ j : Fin g, (single a (.beta j) * single b (.alpha j) -
          single a (.alpha j) * single b (.beta j)) =
      (-2 : ℚ) • (pt a * pt b) := by
    intro i
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [sub_mul, mul_sub, mul_sub,
        single_pair_mul_single_pair hab _ _ _ _ rfl rfl,
        single_pair_mul_single_pair hab _ _ _ _ rfl rfl,
        single_pair_mul_single_pair hab _ _ _ _ rfl rfl,
        single_pair_mul_single_pair hab _ _ _ _ rfl rfl]
      simp only [single_mul_single_same, CurveBasis.mulOne, ↓reduceIte, zero_smul, zero_mul,
        smul_zero, one_smul, neg_smul, pt]
      ext u; simp; ring
    · intro j _ hji
      have hne : i ≠ j := hji.symm
      rw [sub_mul, mul_sub, mul_sub,
        single_pair_mul_single_pair hab _ _ _ _ rfl rfl,
        single_pair_mul_single_pair hab _ _ _ _ rfl rfl,
        single_pair_mul_single_pair hab _ _ _ _ rfl rfl,
        single_pair_mul_single_pair hab _ _ _ _ rfl rfl]
      simp [single_mul_single_same, CurveBasis.mulOne, hne]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1; ring

lemma delta_mul_delta_self {a b : Fin n} (hab : a ≠ b) :
    delta (g := g) a b * delta a b = (2 - 2 * (g : ℚ)) • (pt a * pt b) := by
  have h1 : (pt (g := g) a + pt b) * (pt a + pt b) = (2 : ℚ) • (pt a * pt b) := by
    rw [add_mul, mul_add, mul_add, pt_mul_pt_self, pt_mul_pt_self, zero_add, add_zero,
      (isEven_pt b).mul_comm (pt a)]
    ext u; simp; ring
  have h2 : (pt (g := g) a + pt b) * gamma a b = 0 := by
    rw [← (isEven_gamma a b).mul_comm, mul_add, gamma_mul_pt_left a b, gamma_mul_pt_right hab,
      add_zero]
  have h3 : gamma (g := g) a b * (pt a + pt b) = 0 := by
    rw [mul_add, gamma_mul_pt_left a b, gamma_mul_pt_right hab, add_zero]
  unfold delta
  rw [add_mul, mul_add, h1, h2, mul_add, h3, gamma_mul_gamma_self hab]
  ext u; simp; ring

lemma gamma_mul_gamma_chain (a b c : Fin n) :
    gamma (g := g) a b * gamma b c = pt b * gamma a c := by
  unfold gamma
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · have haux : ∀ (x y z w : CurveBasis g),
        (single a x * single b y) * (single b z * single c w) =
          (CurveBasis.mulOne y z).1 • (single a x * single b (CurveBasis.mulOne y z).2 *
            single c w) := by
      intro x y z w
      calc
        _ = single a x * (single b y * single b z) * single c w := by simp only [mul_assoc]
        _ = single a x * ((CurveBasis.mulOne y z).1 • single b (CurveBasis.mulOne y z).2) *
              single c w := by rw [single_mul_single_same]
        _ = _ := by simp only [mul_smul_comm, smul_mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, haux, haux, haux, haux]
    simp only [CurveBasis.mulOne, ↓reduceIte, zero_smul, one_smul, neg_smul, sub_zero, zero_sub]
    have hp1 : single a (.beta i) * single b .pt * single c (.alpha i) =
        pt b * (single a (.beta i) * single c (.alpha i)) := by
      change single a (.beta i) * pt b * single c (.alpha i) = _
      rw [← (isEven_pt b).mul_comm (single a (.beta i)), mul_assoc]
    have hp2 : single a (.alpha i) * single b .pt * single c (.beta i) =
        pt b * (single a (.alpha i) * single c (.beta i)) := by
      change single a (.alpha i) * pt b * single c (.beta i) = _
      rw [← (isEven_pt b).mul_comm (single a (.alpha i)), mul_assoc]
    rw [hp1, hp2, mul_sub]
    abel
  · intro j _ hji
    have hne : i ≠ j := hji.symm
    have hkill : ∀ (x y z w : CurveBasis g), single b y * single b z = 0 →
        (single a x * single b y) * (single b z * single c w) = 0 := by
      intro x y z w hz
      calc
        _ = single a x * (single b y * single b z) * single c w := by simp only [mul_assoc]
        _ = 0 := by rw [hz, mul_zero, zero_mul]
    rw [sub_mul, mul_sub, mul_sub,
      hkill _ _ _ _ (by rw [single_mul_single_same]; simp [CurveBasis.mulOne, hne]),
      hkill _ _ _ _ (by rw [single_mul_single_same]; simp [CurveBasis.mulOne]),
      hkill _ _ _ _ (by rw [single_mul_single_same]; simp [CurveBasis.mulOne]),
      hkill _ _ _ _ (by rw [single_mul_single_same]; simp [CurveBasis.mulOne, hne])]
    simp
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma theta_eq_sumPt_sub_gamma :
    theta g n = (g : ℚ) • sumPt g n -
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), gamma p.1 p.2 := by
  unfold theta thetaComp sumPt gamma
  have hcomp : ∀ i : Fin g,
      (∑ a : Fin n, single a (.alpha i)) * (∑ b : Fin n, single b (.beta i)) =
      ∑ a : Fin n, pt a -
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (single p.1 (.beta i) * single p.2 (.alpha i) -
            single p.1 (.alpha i) * single p.2 (.beta i)) := by
    intro i
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let S0 := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
    let S1 := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
    let S2 := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)) = S0 ∪ S1 ∪ S2 := by
      ext ⟨a, b⟩
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        true_iff]
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl (Or.inr hlt)
      · exact Or.inl (Or.inl heq)
      · exact Or.inr hgt
    have hd1 : Disjoint S0 S1 := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact (ne_of_lt h2) h1
    have hd2 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp1 with h1 | h1
      · exact (ne_of_lt hp2) h1.symm
      · exact lt_asymm h1 hp2
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hdiag : ∑ p ∈ S0, single p.1 (.alpha i) * single p.2 (.beta i) = ∑ a : Fin n, pt a := by
      refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (by rw [← hp₁, ← hp₂, h])
      · intro a _; exact ⟨(a, a), by simp [S0], rfl⟩
      · intro p hp
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp, single_mul_single_same]; simp [CurveBasis.mulOne, pt]
    have hgt : ∑ p ∈ S2, single p.1 (.alpha i) * single p.2 (.beta i) =
        ∑ p ∈ S1, -(single p.1 (.beta i) * single p.2 (.alpha i)) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p hp
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [single_comm_ne (ne_of_gt hp) (.alpha i) (.beta i)]
        simp [CurveBasis.isOdd]
    rw [hdiag, hgt, add_assoc, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by abel
  simp_rw [hcomp]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℚ]
  congr 1
  exact Finset.sum_comm

lemma thetaComp_sq (i : Fin g) : thetaComp (n := n) i * thetaComp i = 0 := by
  unfold thetaComp
  have ha_sq : (∑ a : Fin n, single a (.alpha i)) * (∑ a : Fin n, single a (.alpha i)) = 0 := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hneg : ∑ a : Fin n, ∑ b : Fin n, single a (.alpha i) * single b (.alpha i) =
        -(∑ a : Fin n, ∑ b : Fin n, single a (.alpha i) * single b (.alpha i)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; rw [single_mul_single_same]; simp [CurveBasis.mulOne]
      · rw [single_comm_ne (Ne.symm hab) (.alpha i) (.alpha i)]; simp [CurveBasis.isOdd]
    ext u
    have hc := congrArg (fun x => x.coeff u) hneg
    simp only [neg_coeff] at hc
    rw [zero_coeff]
    linarith
  have hba : (∑ b : Fin n, single b (.beta i)) * (∑ a : Fin n, single a (.alpha i)) =
      -((∑ a : Fin n, single a (.alpha i)) * (∑ b : Fin n, single b (.beta i))) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      rw [single_mul_single_same, single_mul_single_same]; simp [CurveBasis.mulOne]
    · rw [single_comm_ne (Ne.symm hab) (.beta i) (.alpha i)]; simp [CurveBasis.isOdd]
  calc
    _ = (∑ a : Fin n, single a (.alpha i)) *
          ((∑ b : Fin n, single b (.beta i)) * (∑ a : Fin n, single a (.alpha i))) *
          (∑ b : Fin n, single b (.beta i)) := by simp only [mul_assoc]
    _ = (∑ a : Fin n, single a (.alpha i)) *
          (-((∑ a : Fin n, single a (.alpha i)) * (∑ b : Fin n, single b (.beta i)))) *
          (∑ b : Fin n, single b (.beta i)) := by rw [hba]
    _ = -(((∑ a : Fin n, single a (.alpha i)) * (∑ a : Fin n, single a (.alpha i))) *
          ((∑ b : Fin n, single b (.beta i)) * (∑ b : Fin n, single b (.beta i)))) := by
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by rw [ha_sq, zero_mul, neg_zero]

/-! ### 6. Rewriting API for Downstream Modules -/

lemma sumPt_eq : sumPt g n = ∑ a : Fin n, pt a := rfl
lemma theta_eq : theta g n = ∑ i : Fin g, thetaComp i := rfl
lemma thetaComp_eq (i : Fin g) :
    thetaComp (n := n) i = (∑ a : Fin n, single a (.alpha i)) * (∑ b : Fin n, single b (.beta i)) :=
  rfl
lemma pt_eq (a : Fin n) : pt (g := g) a = single a .pt := rfl
lemma single_eq (a : Fin n) (b : CurveBasis g) : single a b = basis (insTuple a b) := rfl
lemma insTuple_eq (a : Fin n) (b : CurveBasis g) :
    insTuple a b = Function.update (oneTuple g n) a b := rfl
lemma gamma_eq (a b : Fin n) :
    gamma (g := g) a b = ∑ i : Fin g, (single a (.beta i) * single b (.alpha i) -
      single a (.alpha i) * single b (.beta i)) := rfl
lemma delta_eq (a b : Fin n) : delta (g := g) a b = pt a + pt b + gamma a b := rfl
lemma integral_eq (x : CurveCohomAlg g n) : x.integral = x.coeff (ptTuple g n) := rfl

end CurveCohomAlg

@[simp] lemma CurveBasis.isOdd_one {g : ℕ} : (CurveBasis.one (g := g)).isOdd = false := rfl
@[simp] lemma CurveBasis.isOdd_pt {g : ℕ} : (CurveBasis.pt (g := g)).isOdd = false := rfl
@[simp] lemma CurveBasis.isOdd_alpha {g : ℕ} (i : Fin g) : (CurveBasis.alpha i).isOdd = true := rfl
@[simp] lemma CurveBasis.isOdd_beta {g : ℕ} (i : Fin g) : (CurveBasis.beta i).isOdd = true := rfl

@[simp] lemma CurveBasis.deg_one {g : ℕ} : (CurveBasis.one (g := g)).deg = 0 := rfl
@[simp] lemma CurveBasis.deg_pt {g : ℕ} : (CurveBasis.pt (g := g)).deg = 2 := rfl
@[simp] lemma CurveBasis.deg_alpha {g : ℕ} (i : Fin g) : (CurveBasis.alpha i).deg = 1 := rfl
@[simp] lemma CurveBasis.deg_beta {g : ℕ} (i : Fin g) : (CurveBasis.beta i).deg = 1 := rfl

@[simp] lemma CurveBasis.mulOne_one_left_simp {g : ℕ} (y : CurveBasis g) :
    CurveBasis.mulOne .one y = (1, y) := rfl
@[simp] lemma CurveBasis.mulOne_one_right_simp {g : ℕ} (x : CurveBasis g) :
    CurveBasis.mulOne x .one = (1, x) := mulOne_one_right x
@[simp] lemma CurveBasis.mulOne_alpha_beta {g : ℕ} (i j : Fin g) :
    CurveBasis.mulOne (.alpha i) (.beta j) = if i = j then (1, .pt) else (0, .one) := rfl
@[simp] lemma CurveBasis.mulOne_beta_alpha {g : ℕ} (i j : Fin g) :
    CurveBasis.mulOne (.beta i) (.alpha j) = if i = j then (-1, .pt) else (0, .one) := rfl
@[simp] lemma CurveBasis.mulOne_alpha_alpha {g : ℕ} (i j : Fin g) :
    CurveBasis.mulOne (.alpha i) (.alpha j) = (0, .one) := rfl
@[simp] lemma CurveBasis.mulOne_beta_beta {g : ℕ} (i j : Fin g) :
    CurveBasis.mulOne (.beta i) (.beta j) = (0, .one) := rfl
@[simp] lemma CurveBasis.mulOne_pt_pt {g : ℕ} :
    CurveBasis.mulOne (CurveBasis.pt (g := g)) .pt = (0, .one) := rfl
@[simp] lemma CurveBasis.mulOne_pt_alpha {g : ℕ} (i : Fin g) :
    CurveBasis.mulOne .pt (.alpha i) = (0, .one) := rfl
@[simp] lemma CurveBasis.mulOne_pt_beta {g : ℕ} (i : Fin g) :
    CurveBasis.mulOne .pt (.beta i) = (0, .one) := rfl
@[simp] lemma CurveBasis.mulOne_alpha_pt {g : ℕ} (i : Fin g) :
    CurveBasis.mulOne (.alpha i) .pt = (0, .one) := rfl
@[simp] lemma CurveBasis.mulOne_beta_pt {g : ℕ} (i : Fin g) :
    CurveBasis.mulOne (.beta i) .pt = (0, .one) := rfl

@[simp] lemma oneTuple_apply (g n : ℕ) (a : Fin n) : oneTuple g n a = .one := rfl
@[simp] lemma ptTuple_apply (g n : ℕ) (a : Fin n) : ptTuple g n a = .pt := rfl

lemma oddCount_eq {g n : ℕ} (u : BasisTuple g n) :
    oddCount u = (Finset.univ.filter fun a : Fin n => (u a).isOdd).card := rfl
lemma tupleDeg_eq {g n : ℕ} (u : BasisTuple g n) :
    tupleDeg u = ∑ a : Fin n, (u a).deg := rfl
lemma koszulSign_eq {g n : ℕ} (u v : BasisTuple g n) :
    koszulSign u v = (-1 : ℚ) ^ (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (u p.2).isOdd ∧ (v p.1).isOdd).card := rfl
lemma mulTupleCoeff_eq {g n : ℕ} (u v : BasisTuple g n) :
    mulTupleCoeff u v = koszulSign u v * ∏ a : Fin n, (CurveBasis.mulOne (u a) (v a)).1 := rfl
@[simp] lemma mulTupleTarget_apply {g n : ℕ} (u v : BasisTuple g n) (a : Fin n) :
    mulTupleTarget u v a = (CurveBasis.mulOne (u a) (v a)).2 := rfl

end AlgebraicGeometry.BrillNoetherFormula

