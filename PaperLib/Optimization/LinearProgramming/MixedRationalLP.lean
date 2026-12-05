module

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Strict and Non-Strict Rational Linear Programming

This module formalizes rational linear programs combining strict inequalities (`<`, `>`), weak
inequalities (`≤`, `≥`), and equalities (`=`), proves the polynomial bit-size bound on rational
solutions of feasible mixed linear programs via homogenization and basic solutions under standard
Lean axioms, and establishes that mixed rational linear-programming feasibility lies in `NP`.

## Main definitions

* `PaperLib.MixedRationalLP.Rel`: comparison relations `<`, `≤`, `=`, `≥`, `>` on `ℚ`.
* `PaperLib.MixedRationalLP.Constraint`: a rational linear constraint with coefficient list,
  comparison relation, and right-hand side bound.
* `PaperLib.MixedRationalLP.encConstraint`, `PaperLib.MixedRationalLP.encMixedLP`: binary encodings
  of constraints and mixed linear programs.
* `PaperLib.MixedRationalLP.MixedLPFeasibility`: the decision problem of feasibility of a finite
  system of mixed rational linear constraints.
* `PaperLib.MixedRationalLP.ratListSum`: exact polynomial-time summation of rational lists via
  common denominators.

## Main results

* `PaperLib.MixedRationalLP.computableInPolyTime_ratListSum`: summing a list of encoded rationals
  is computable in polynomial time.
* `PaperLib.MixedRationalLP.exists_poly_size_solution`: every feasible mixed rational linear
  program admits a rational solution vector whose binary representation size is bounded by a fixed
  polynomial in the encoded size of the program.
* `PaperLib.MixedRationalLP.mem_NP`: `MixedLPFeasibility` belongs to `NP`.

## References

* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 6th ed., Springer,
  2018, Chapter 4 (ISBN 978-3-662-56038-9, doi:10.1007/978-3-662-56039-6).
* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Section 10.1
  (ISBN 0-471-90854-1).
-/

public section

open scoped Nat

namespace PaperLib

namespace MixedRationalLP

open Finset Matrix Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-- Comparison relations allowed in a mixed linear constraint (`<`, `≤`, `=`, `≥`, `>`). -/
inductive Rel where
  | lt
  | le
  | eq
  | ge
  | gt
  deriving DecidableEq, Repr, Inhabited

/-- Constructive enumeration of the five linear-constraint relations. -/
instance instFinEnumRel : FinEnum Rel :=
  FinEnum.ofList [.lt, .le, .eq, .ge, .gt] (by intro r; cases r <;> decide)

/-- Semantics of a comparison relation `Rel` on two rational numbers. -/
@[expose] def Rel.eval : Rel → ℚ → ℚ → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .eq, a, b => a = b
  | .ge, a, b => b ≤ a
  | .gt, a, b => b < a

@[simp] theorem Rel.eval_lt (a b : ℚ) : Rel.lt.eval a b ↔ a < b := Iff.rfl

@[simp] theorem Rel.eval_le (a b : ℚ) : Rel.le.eval a b ↔ a ≤ b := Iff.rfl

@[simp] theorem Rel.eval_eq (a b : ℚ) : Rel.eq.eval a b ↔ a = b := Iff.rfl

@[simp] theorem Rel.eval_ge (a b : ℚ) : Rel.ge.eval a b ↔ b ≤ a := Iff.rfl

@[simp] theorem Rel.eval_gt (a b : ℚ) : Rel.gt.eval a b ↔ b < a := Iff.rfl

instance instDecidableRelEval (r : Rel) (a b : ℚ) : Decidable (r.eval a b) := by
  cases r <;> unfold Rel.eval <;> infer_instance

/-- Boolean decision procedure for `Rel.eval`. -/
@[expose] def Rel.decideEval (r : Rel) (a b : ℚ) : Bool :=
  decide (r.eval a b)

@[simp]
theorem Rel.decideEval_eq_true_iff (r : Rel) (a b : ℚ) :
    r.decideEval a b = true ↔ r.eval a b :=
  decide_eq_true_iff

/-- Evaluating `Rel.decideEval` on computed tag and rational operands is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_relDecideEval {α : Type} {input : α ↪ List Bool}
    {r : α → Rel} {a b : α → ℚ}
    (hr : ComputableInPolyTime r input (encFinEnum Rel))
    (ha : ComputableInPolyTime a input encRat)
    (hb : ComputableInPolyTime b input encRat) :
    ComputableInPolyTime (fun x ↦ (r x).decideEval (a x) (b x)) input encBool := by
  refine finite_cases (branch := fun choice x ↦ choice.decideEval (a x) (b x)) hr fun choice ↦ ?_
  cases choice <;> simp only [Rel.decideEval, Rel.eval]
  · exact rat_lt' ha hb
  · exact rat_le' ha hb
  · exact rat_eq' ha hb
  · exact rat_le' hb ha
  · exact rat_lt' hb ha

/-- A rational linear constraint `∑ j < coeffs.length, coeffs[j] * x j ⋈ bound`, where missing
coefficients are treated as zero. -/
@[ext]
structure Constraint where
  /-- Rational coefficients of the linear form. -/
  coeffs : List ℚ
  /-- Comparison relation (`<`, `≤`, `=`, `≥`, `>`). -/
  rel : Rel
  /-- Rational right-hand side constant. -/
  bound : ℚ
  deriving DecidableEq, Inhabited

/-- Binary encoding of a mixed rational `Constraint`. -/
enc_structure encConstraint : Constraint where
  coeffs : (encList encRat),
  rel : (encFinEnum Rel),
  bound : encRat

/-- Binary encoding of a finite list of mixed rational linear constraints. -/
abbrev encMixedLP : List Constraint ↪ List Bool :=
  encList encConstraint

theorem encMixedLP_eq : encMixedLP = encList encConstraint := rfl

/-- Satisfaction of a `Constraint` by a rational assignment `x : ℕ → ℚ`. -/
@[expose] def Constraint.eval (c : Constraint) (x : ℕ → ℚ) : Prop :=
  c.rel.eval (∑ j ∈ range c.coeffs.length, c.coeffs.getD j 0 * x j) c.bound

theorem Constraint.eval_iff (c : Constraint) (x : ℕ → ℚ) :
    c.eval x ↔ c.rel.eval (∑ j ∈ range c.coeffs.length, c.coeffs.getD j 0 * x j) c.bound :=
  Iff.rfl

/-- **Mixed rational linear-programming feasibility**: the finite lists of mixed rational linear
constraints admitting a solution `x : ℕ → ℚ`. -/
@[expose] def MixedLPFeasibility : Set (List Constraint) :=
  {C | ∃ x : ℕ → ℚ, ∀ c ∈ C, c.eval x}

/-! ### Polynomial-time rational list summation -/

/-- Sum a list of rationals via the product of their denominators, avoiding iterative gcd
re-normalization intermediate blowups during complexity analysis. -/
@[expose] def ratListSum (qs : List ℚ) : ℚ :=
  let D : ℤ := (qs.map fun q ↦ (q.den : ℤ)).prod
  Rat.divInt ((qs.map fun q ↦ q.num * ((D.toNat / q.den : ℕ) : ℤ)).sum) D

private lemma dvd_prod_den {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) :
    q.den ∣ (qs.map Rat.den).prod :=
  List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)

private lemma int_prod_den_eq (qs : List ℚ) :
    (qs.map fun q ↦ (q.den : ℤ)).prod = ((qs.map Rat.den).prod : ℤ) := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp [ih]

private lemma prod_den_pos (qs : List ℚ) : 0 < (qs.map Rat.den).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih => exact Nat.mul_pos q.pos ih

/-- `ratListSum qs` equals the exact algebraic sum `qs.sum`. -/
theorem ratListSum_eq_sum (qs : List ℚ) : ratListSum qs = qs.sum := by
  set Dnat : ℕ := (qs.map Rat.den).prod
  have hDpos : 0 < Dnat := prod_den_pos qs
  have hDeq : (qs.map fun q ↦ (q.den : ℤ)).prod = (Dnat : ℤ) := int_prod_den_eq qs
  change Rat.divInt
      ((qs.map fun q ↦
        q.num * ((((qs.map fun r ↦ (r.den : ℤ)).prod).toNat / q.den : ℕ) : ℤ)).sum)
      ((qs.map fun q ↦ (q.den : ℤ)).prod) = qs.sum
  rw [hDeq, Int.toNat_natCast, Rat.divInt_eq_div]
  have hDne : ((Dnat : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  rw [div_eq_iff hDne]
  have hterm : ∀ q ∈ qs, ((q.num * ((Dnat / q.den : ℕ) : ℤ) : ℤ) : ℚ) = q * (Dnat : ℚ) := by
    intro q hq
    have hdvd : q.den ∣ Dnat := dvd_prod_den hq
    have hmul : q.den * (Dnat / q.den) = Dnat := Nat.mul_div_cancel' hdvd
    calc ((q.num * ((Dnat / q.den : ℕ) : ℤ) : ℤ) : ℚ)
        = (q.num : ℚ) * ((Dnat / q.den : ℕ) : ℚ) := by push_cast; rfl
      _ = (q * (q.den : ℚ)) * ((Dnat / q.den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = q * (((q.den * (Dnat / q.den) : ℕ) : ℚ)) := by push_cast; ring
      _ = q * (Dnat : ℚ) := by rw [hmul]
  have hsum : ((qs.map fun q ↦ q.num * ((Dnat / q.den : ℕ) : ℤ)).sum : ℚ) =
      (qs.map fun q ↦ q * (Dnat : ℚ)).sum := by
    rw [Int.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun q hq ↦ hterm q hq)
  rw [hsum, Int.cast_natCast]
  clear hterm hsum hDeq hDne hDpos
  clear_value Dnat
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Summing an encoded list of rationals is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ratListSum :
    ComputableInPolyTime List.sum (encList encRat) encRat := by
  have hD : ComputableInPolyTime
      (fun qs : List ℚ ↦ (qs.map fun q ↦ (q.den : ℤ)).prod) (encList encRat) encIntBin :=
    intBin_prod.comp (map (intBin_natCast.comp rat_den))
  have hnum : ComputableInPolyTime
      (fun qs : List ℚ ↦
        (qs.map fun q ↦
          q.num * ((((qs.map fun r ↦ (r.den : ℤ)).prod).toNat / q.den : ℕ) : ℤ)).sum)
      (encList encRat) encIntBin := by
    refine intBin_sum.comp (mapWithInput id' ?_)
    have hq : ComputableInPolyTime (fun p : List ℚ × ℚ ↦ p.2)
        (encPair (encList encRat) encRat) encRat := snd _ _
    have hDp : ComputableInPolyTime
        (fun p : List ℚ × ℚ ↦ (p.1.map fun r ↦ (r.den : ℤ)).prod)
        (encPair (encList encRat) encRat) encIntBin := hD.comp (fst _ _)
    have hdiv_nat : ComputableInPolyTime
        (fun p : List ℚ × ℚ ↦ ((p.1.map fun r ↦ (r.den : ℤ)).prod).toNat / p.2.den)
        (encPair (encList encRat) encRat) encNat :=
      binary_div' (intBin_toNat.comp hDp) (rat_den.comp hq)
    exact intBin_mul' (rat_num.comp hq) (intBin_natCast.comp hdiv_nat)
  have hdiv : ComputableInPolyTime ratListSum (encList encRat) encRat :=
    rat_divInt' hnum hD
  convert hdiv using 1
  funext qs
  exact (ratListSum_eq_sum qs).symm

/-! ### Homogenization and polynomial solution-size bound -/

/-- A normalized halfspace row: `∑ j, coeffs[j] * x j < bound` when `strict = true`, and
`∑ j, coeffs[j] * x j ≤ bound` when `strict = false`. -/
private structure Halfspace where
  coeffs : List ℚ
  bound : ℚ
  strict : Bool

private def Constraint.toHalfspaces (c : Constraint) : List Halfspace :=
  match c.rel with
  | .lt => [⟨c.coeffs, c.bound, true⟩]
  | .le => [⟨c.coeffs, c.bound, false⟩]
  | .eq => [⟨c.coeffs, c.bound, false⟩, ⟨c.coeffs.map (-·), -c.bound, false⟩]
  | .ge => [⟨c.coeffs.map (-·), -c.bound, false⟩]
  | .gt => [⟨c.coeffs.map (-·), -c.bound, true⟩]

private def Halfspace.eval (h : Halfspace) (x : ℕ → ℚ) : Prop :=
  let lhs := ∑ j ∈ range h.coeffs.length, h.coeffs.getD j 0 * x j
  if h.strict then lhs < h.bound else lhs ≤ h.bound

private lemma sum_neg_coeffs (a : List ℚ) (x : ℕ → ℚ) :
    (∑ j ∈ range (a.map (-·)).length, (a.map (-·)).getD j 0 * x j) =
      -(∑ j ∈ range a.length, a.getD j 0 * x j) := by
  rw [List.length_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < a.length := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map, List.getD_eq_getElem _ _ hj',
    neg_mul]

private lemma eval_iff_forall_toHalfspaces (c : Constraint) (x : ℕ → ℚ) :
    c.eval x ↔ ∀ h ∈ c.toHalfspaces, h.eval x := by
  rcases c with ⟨a, r, b⟩
  cases r <;> simp only [Constraint.eval, Rel.eval, Constraint.toHalfspaces, Halfspace.eval,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ↓reduceIte,
    Bool.false_eq_true, sum_neg_coeffs]
  · constructor
    · rintro rfl; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h₁, h₂⟩; linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

private lemma length_toHalfspaces_le (c : Constraint) : c.toHalfspaces.length ≤ 2 := by
  rcases c with ⟨a, r, b⟩
  cases r <;> simp [Constraint.toHalfspaces]

private lemma halfspace_entry_bounds {C : List Constraint} {c : Constraint} (hc : c ∈ C)
    {h : Halfspace} (hh : h ∈ c.toHalfspaces) :
    h.coeffs.length ≤ (encMixedLP C).length ∧
      h.bound.num.natAbs ≤ 2 ^ (encMixedLP C).length ∧
      h.bound.den ≤ 2 ^ (encMixedLP C).length ∧
      ∀ q ∈ h.coeffs, q.num.natAbs ≤ 2 ^ (encMixedLP C).length ∧
        q.den ≤ 2 ^ (encMixedLP C).length := by
  set L := (encMixedLP C).length
  have hcL : (encConstraint c).length ≤ L := length_le_encList_of_mem _ hc
  have hcoeffsL : (encList encRat c.coeffs).length ≤ L :=
    (encConstraint_coeffs_length_le c).trans hcL
  have hboundL : (encRat c.bound).length ≤ L :=
    (encConstraint_bound_length_le c).trans hcL
  have hlen : c.coeffs.length ≤ L := (length_le_length_encList _ _).trans hcoeffsL
  have hb_num : c.bound.num.natAbs ≤ 2 ^ L :=
    (natAbs_num_lt_two_pow_length_encRat c.bound).le.trans
      (Nat.pow_le_pow_right (by omega) hboundL)
  have hb_den : c.bound.den ≤ 2 ^ L :=
    (den_lt_two_pow_length_encRat c.bound).le.trans
      (Nat.pow_le_pow_right (by omega) hboundL)
  have hq_orig : ∀ q ∈ c.coeffs, q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L := by
    intro q hq
    have hqL : (encRat q).length ≤ L := (length_le_encList_of_mem _ hq).trans hcoeffsL
    exact ⟨(natAbs_num_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) hqL),
      (den_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) hqL)⟩
  rcases c with ⟨a, r, b⟩
  cases r <;> simp only [Constraint.toHalfspaces, List.mem_cons, List.not_mem_nil, or_false] at hh
  · subst hh; exact ⟨hlen, hb_num, hb_den, hq_orig⟩
  · subst hh; exact ⟨hlen, hb_num, hb_den, hq_orig⟩
  · rcases hh with rfl | rfl
    · exact ⟨hlen, hb_num, hb_den, hq_orig⟩
    · refine ⟨by simpa using hlen, by simpa [Rat.num_neg_eq_neg_num] using hb_num,
        by simpa [Rat.den_neg_eq_den] using hb_den, fun q hq ↦ ?_⟩
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      simpa [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den] using hq_orig q₀ hq₀
  · subst hh
    refine ⟨by simpa using hlen, by simpa [Rat.num_neg_eq_neg_num] using hb_num,
      by simpa [Rat.den_neg_eq_den] using hb_den, fun q hq ↦ ?_⟩
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    simpa [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den] using hq_orig q₀ hq₀
  · subst hh
    refine ⟨by simpa using hlen, by simpa [Rat.num_neg_eq_neg_num] using hb_num,
      by simpa [Rat.den_neg_eq_den] using hb_den, fun q hq ↦ ?_⟩
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    simpa [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den] using hq_orig q₀ hq₀

private def intScale (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D / q.den : ℕ) : ℤ)

private lemma cast_intScale {D : ℕ} {q : ℚ} (hd : q.den ∣ D) :
    (intScale D q : ℚ) = q * (D : ℚ) := by
  unfold intScale
  have hmul : q.den * (D / q.den) = D := Nat.mul_div_cancel' hd
  calc ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ)
      = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by push_cast; rfl
    _ = (q * (q.den : ℚ)) * ((D / q.den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = q * (((q.den * (D / q.den) : ℕ) : ℚ)) := by push_cast; ring
    _ = q * (D : ℚ) := by rw [hmul]

private lemma abs_intScale_le (D : ℕ) (q : ℚ) :
    |intScale D q| ≤ (q.num.natAbs * D : ℕ) := by
  unfold intScale
  rw [abs_mul, Int.abs_eq_natAbs, Int.abs_natCast]
  have hdiv : D / q.den ≤ D := Nat.div_le_self D q.den
  exact_mod_cast Nat.mul_le_mul_left q.num.natAbs hdiv

private lemma list_prod_le_pow {l : List ℕ} {B : ℕ} (hl : ∀ x ∈ l, x ≤ B) :
    l.prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hl x List.mem_cons_self) (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

private lemma factorial_mul_pow_le_two_pow {k m E : ℕ} :
    k ! * (m * (2 ^ E + 1) ^ 2 + 1) ^ k ≤ 2 ^ (k * (k + m + 2 * E + 5)) := by
  have hk2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hm2 : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
  have hB : (2 ^ E + 1) ^ 2 ≤ 2 ^ (2 * E + 2) := by
    have h1 : 2 ^ E + 1 ≤ 2 ^ (E + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := E)
      omega
    calc (2 ^ E + 1) ^ 2 ≤ (2 ^ (E + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * E + 2) := by rw [← pow_mul]; ring_nf
  have hbase : m * (2 ^ E + 1) ^ 2 + 1 ≤ 2 ^ (m + 2 * E + 5) := by
    have hpos : 1 ≤ (2 ^ E + 1) ^ 2 := Nat.one_le_pow _ _ (by positivity)
    calc m * (2 ^ E + 1) ^ 2 + 1
        ≤ (m + 1) * (2 ^ E + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ (m + 1) * 2 ^ (2 * E + 2) := Nat.mul_le_mul hm2 hB
      _ = 2 ^ (m + 2 * E + 3) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (m + 2 * E + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc k ! * (m * (2 ^ E + 1) ^ 2 + 1) ^ k
      ≤ (k ^ k) * (2 ^ (m + 2 * E + 5)) ^ k :=
        Nat.mul_le_mul (Nat.factorial_le_pow k) (Nat.pow_le_pow_left hbase k)
    _ ≤ (2 ^ k) ^ k * (2 ^ (m + 2 * E + 5)) ^ k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk2 k)
    _ = 2 ^ (k * (k + m + 2 * E + 5)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        ring_nf

/-- Explicit polynomial bounding the binary encoding length `(encList encRat xs).length` of a
small rational witness `xs` for a feasible mixed linear program of encoded length `L`. -/
noncomputable def solutionSizePoly : Polynomial ℕ :=
  let K : Polynomial ℕ := 4 * Polynomial.X + 3
  let M : Polynomial ℕ := 2 * Polynomial.X + 1
  let E : Polynomial ℕ := (Polynomial.X + 2) * (Polynomial.X + 1)
  let Exp : Polynomial ℕ := K * (K + M + 2 * E + 5)
  (Polynomial.X + 1) * (2 * (3 * Exp + 7) + 1)

theorem eval_solutionSizePoly (L : ℕ) :
    solutionSizePoly.eval L =
      (L + 1) *
        (2 * (3 * ((4 * L + 3) * ((4 * L + 3) + (2 * L + 1) + 2 * ((L + 2) * (L + 1)) + 5)) + 7) +
          1) := by
  simp [solutionSizePoly]

private lemma length_encIntBin_le_of_abs {z : ℤ} {E : ℕ} (hz : |z| ≤ ((2 ^ E : ℕ) : ℤ)) :
    (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ 2 ^ E := by
    rw [Int.abs_eq_natAbs] at hz
    exact_mod_cast hz
  have hsz : z.natAbs.size ≤ E + 1 :=
    Nat.size_le.2 (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

/-- Core basic-solution extraction over an abstract dimension bound `L : ℕ` (avoiding kernel `whnf`
expansion of `(encMixedLP C).length` inside `Fin L`). -/
private lemma exists_poly_size_solution_aux (rows : List Halfspace) (L : ℕ)
    (hrows_len : rows.length ≤ 2 * L)
    (hrow_bounds : ∀ r ∈ rows,
      r.coeffs.length ≤ L ∧ r.bound.num.natAbs ≤ 2 ^ L ∧ r.bound.den ≤ 2 ^ L ∧
      ∀ q ∈ r.coeffs, q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L)
    (x₀ : ℕ → ℚ) (hrow_sat : ∀ i : Fin rows.length, rows[i.1].eval x₀) :
    ∃ xs : List ℚ,
      (∀ r ∈ rows, r.eval fun j ↦ xs.getD j 0) ∧
        (encList encRat xs).length ≤ solutionSizePoly.eval L := by
  classical
  -- Step 1: Homogenize `(x₀, 1)` by choosing scaling `t ≥ 1` clearing all strict slacks.
  let slack (i : Fin rows.length) : ℚ :=
    rows[i.1].bound - ∑ j ∈ range rows[i.1].coeffs.length, rows[i.1].coeffs.getD j 0 * x₀ j
  let slackTerm (k : Fin rows.length) : ℚ :=
    if rows[k.1].strict then (slack k)⁻¹ else 0
  let tScale : ℚ := 1 + ∑ k : Fin rows.length, slackTerm k
  have hslack_pos : ∀ i : Fin rows.length, rows[i.1].strict = true → 0 < slack i := fun i hs ↦ by
    have hi := hrow_sat i
    simp only [Halfspace.eval, hs, ↓reduceIte] at hi
    dsimp only [slack]
    linarith
  have hslackTerm_nonneg : ∀ k : Fin rows.length, 0 ≤ slackTerm k := fun k ↦ by
    dsimp only [slackTerm]
    split_ifs with hk
    · exact inv_nonneg.mpr (hslack_pos k hk).le
    · rfl
  have ht_ge_one : 1 ≤ tScale := by
    have hsum_nonneg : 0 ≤ ∑ k : Fin rows.length, slackTerm k :=
      Finset.sum_nonneg fun k _ ↦ hslackTerm_nonneg k
    dsimp only [tScale]
    linarith
  have ht_strict : ∀ i : Fin rows.length, rows[i.1].strict = true → 1 ≤ tScale * slack i := by
    intro i hs
    have hpos := hslack_pos i hs
    have hle : (slack i)⁻¹ ≤ tScale := by
      have hterm : slackTerm i ≤ ∑ k : Fin rows.length, slackTerm k :=
        Finset.single_le_sum (f := slackTerm) (fun k _ ↦ hslackTerm_nonneg k) (Finset.mem_univ i)
      have hi_eq : slackTerm i = (slack i)⁻¹ := by simp [slackTerm, hs]
      rw [hi_eq] at hterm
      dsimp only [tScale]
      linarith
    calc (1 : ℚ) = (slack i)⁻¹ * slack i := (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ tScale * slack i := mul_le_mul_of_nonneg_right hle hpos.le
  -- Step 2: Assemble integer matrix `A : Matrix (Fin rows.length ⊕ Unit) (Fin L ⊕ Unit) ℤ`.
  let rowDen (i : Fin rows.length) : ℕ :=
    rows[i.1].bound.den * (rows[i.1].coeffs.map Rat.den).prod
  have hrowDen_pos : ∀ i : Fin rows.length, 0 < rowDen i := fun i ↦
    Nat.mul_pos rows[i.1].bound.pos (prod_den_pos rows[i.1].coeffs)
  let A : Matrix (Fin rows.length ⊕ Unit) (Fin L ⊕ Unit) ℤ :=
    Matrix.of fun r col ↦
      match r, col with
      | .inl i, .inl j => intScale (rowDen i) (rows[i.1].coeffs.getD j.1 0)
      | .inl i, .inr () => -intScale (rowDen i) rows[i.1].bound
      | .inr (), .inl _ => 0
      | .inr (), .inr () => -1
  let rhs : Fin rows.length ⊕ Unit → ℤ :=
    Sum.elim (fun i ↦ if rows[i.1].strict then -(rowDen i : ℤ) else 0) (fun _ ↦ -1)
  -- Step 3: Bound integer entries of `A` and `rhs` by `2 ^ ((L + 2) * (L + 1))`.
  let E_in : ℕ := (L + 2) * (L + 1)
  have hrowDen_le : ∀ i : Fin rows.length, rowDen i ≤ 2 ^ ((L + 1) * L) := fun i ↦ by
    obtain ⟨hlen, -, hb_den, hq⟩ := hrow_bounds rows[i.1] (List.getElem_mem i.2)
    have hprod : (rows[i.1].coeffs.map Rat.den).prod ≤
      (2 ^ L) ^ (rows[i.1].coeffs.map Rat.den).length := by
      refine list_prod_le_pow (B := 2 ^ L) fun d hd ↦ ?_
      obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hd
      exact (hq q hq_mem).2
    rw [List.length_map] at hprod
    calc rowDen i = rows[i.1].bound.den * (rows[i.1].coeffs.map Rat.den).prod := rfl
      _ ≤ 2 ^ L * (2 ^ L) ^ rows[i.1].coeffs.length := Nat.mul_le_mul hb_den hprod
      _ ≤ 2 ^ L * (2 ^ L) ^ L :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hlen)
      _ = 2 ^ ((L + 1) * L) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hL_exp : L + (L + 1) * L ≤ E_in := by dsimp only [E_in]; nlinarith
  have hA_bound : ∀ r col, |A r col| ≤ (2 ^ E_in : ℕ) := by
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · simp only [A, of_apply]
      obtain ⟨-, -, -, hq⟩ := hrow_bounds rows[i.1] (List.getElem_mem i.2)
      have hnum : (rows[i.1].coeffs.getD j.1 0).num.natAbs ≤ 2 ^ L := by
        by_cases hj : j.1 < rows[i.1].coeffs.length
        · exact (hq _ (List.getD_mem 0 hj)).1
        · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp
      have hmul : (rows[i.1].coeffs.getD j.1 0).num.natAbs * rowDen i ≤ 2 ^ E_in :=
        calc (rows[i.1].coeffs.getD j.1 0).num.natAbs * rowDen i
            ≤ 2 ^ L * 2 ^ ((L + 1) * L) := Nat.mul_le_mul hnum (hrowDen_le i)
          _ = 2 ^ (L + (L + 1) * L) := (pow_add 2 L _).symm
          _ ≤ 2 ^ E_in := Nat.pow_le_pow_right (by norm_num) hL_exp
      exact (abs_intScale_le _ _).trans (by exact_mod_cast hmul)
    · simp only [A, of_apply, abs_neg]
      obtain ⟨-, hb_num, -, -⟩ := hrow_bounds rows[i.1] (List.getElem_mem i.2)
      have hmul : rows[i.1].bound.num.natAbs * rowDen i ≤ 2 ^ E_in :=
        calc rows[i.1].bound.num.natAbs * rowDen i
            ≤ 2 ^ L * 2 ^ ((L + 1) * L) := Nat.mul_le_mul hb_num (hrowDen_le i)
          _ = 2 ^ (L + (L + 1) * L) := (pow_add 2 L _).symm
          _ ≤ 2 ^ E_in := Nat.pow_le_pow_right (by norm_num) hL_exp
      exact (abs_intScale_le _ _).trans (by exact_mod_cast hmul)
    · simp [A]
    · simp only [A, of_apply, abs_neg, abs_one]
      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ E_in)
  have hrhs_bound : ∀ r, |rhs r| ≤ (2 ^ E_in : ℕ) := by
    rintro (i | ⟨⟩)
    · simp only [rhs, Sum.elim_inl]
      split_ifs
      · rw [abs_neg, Int.abs_natCast]
        have hle : rowDen i ≤ 2 ^ E_in :=
          (hrowDen_le i).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast hle
      · simp
    · simp only [rhs, Sum.elim_inr, abs_neg, abs_one]
      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ E_in)
  -- Step 4: Verify `(tScale * x₀, tScale)` satisfies `A *ᵥ y ≤ rhs`.
  let ySol : Fin L ⊕ Unit → ℚ := Sum.elim (fun j ↦ tScale * x₀ j.1) (fun _ ↦ tScale)
  have hAy : A.map (Int.cast : ℤ → ℚ) *ᵥ ySol ≤ fun r ↦ (rhs r : ℚ) := by
    rintro (i | ⟨⟩)
    · obtain ⟨hlen, -, -, -⟩ := hrow_bounds rows[i.1] (List.getElem_mem i.2)
      have hcast_coeff : ∀ j : Fin L,
          (intScale (rowDen i) (rows[i.1].coeffs.getD j.1 0) : ℚ) =
            rows[i.1].coeffs.getD j.1 0 * (rowDen i : ℚ) := fun j ↦ by
        apply cast_intScale
        by_cases hj : j.1 < rows[i.1].coeffs.length
        · exact dvd_mul_of_dvd_right (dvd_prod_den (List.getD_mem 0 hj)) _
        · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp
      have hcast_bound : (intScale (rowDen i) rows[i.1].bound : ℚ) =
          rows[i.1].bound * (rowDen i : ℚ) :=
        cast_intScale (dvd_mul_right _ _)
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, map_apply,
        of_apply, ySol, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, hcast_coeff, hcast_bound, rhs]
      have hsum_eq : (∑ x : Fin L, rows[i.1].coeffs.getD x.1 0 * (rowDen i : ℚ) *
            (tScale * x₀ x.1)) =
          (rowDen i : ℚ) * tScale *
            (∑ j ∈ range rows[i.1].coeffs.length, rows[i.1].coeffs.getD j 0 * x₀ j) := by
        rw [Fin.sum_eq_sum_range_of_eq_zero hlen
          (fun j ↦ rows[i.1].coeffs.getD j 0 * (rowDen i : ℚ) * (tScale * x₀ j))
          (fun j hj ↦ by rw [List.getD_eq_default _ _ hj]; ring)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_eq]
      have hDposQ : (0 : ℚ) < (rowDen i : ℚ) := by exact_mod_cast hrowDen_pos i
      split_ifs with hs
      · have hst := ht_strict i hs
        dsimp only [slack] at hst
        push_cast
        nlinarith
      · have hwk := hrow_sat i
        simp only [Halfspace.eval, hs, Bool.false_eq_true, ↓reduceIte] at hwk
        push_cast
        have hprod_nonneg : 0 ≤ (rowDen i : ℚ) * tScale := by positivity
        have hmul_wk := mul_le_mul_of_nonneg_left hwk hprod_nonneg
        linarith
    · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, map_apply,
        of_apply, ySol, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, zero_mul, Finset.sum_const_zero,
        zero_add, Int.cast_neg, Int.cast_one, rhs]
      linarith
  -- Step 5: Apply `Matrix.exists_int_mulVec_le` and extract `xs[j] = p_y j / p_t`.
  obtain ⟨d, p, hd, hAp, -, hpN⟩ := exists_int_mulVec_le hA_bound hrhs_bound hAy
  have hpt_ge_d : d ≤ p (.inr ()) := by
    have hlast := hAp (.inr ())
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, of_apply,
      zero_mul, Finset.sum_const_zero, zero_add, rhs, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul] at hlast
    linarith
  have hpt_pos : 0 < p (.inr ()) := lt_of_lt_of_le hd hpt_ge_d
  let xs : List ℚ := List.ofFn fun j : Fin L ↦ Rat.divInt (p (.inl j)) (p (.inr ()))
  refine ⟨xs, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
    obtain ⟨hlen, -, -, -⟩ := hrow_bounds r hr
    have hrow_ineq := hAp (.inl ⟨i, hi⟩)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, of_apply,
      rhs, Sum.elim_inl, Pi.smul_apply, smul_eq_mul] at hrow_ineq
    have hrow_Q : ((∑ x : Fin L, intScale (rowDen ⟨i, hi⟩) (rows[i].coeffs.getD x.1 0) *
          p (.inl x) + -intScale (rowDen ⟨i, hi⟩) rows[i].bound * p (.inr ()) : ℤ) : ℚ) ≤
        ((d * if rows[i].strict then -(rowDen ⟨i, hi⟩ : ℤ) else 0 : ℤ) : ℚ) := by
      exact_mod_cast hrow_ineq
    have hcast_coeff : ∀ j : Fin L,
        (intScale (rowDen ⟨i, hi⟩) (rows[i].coeffs.getD j.1 0) : ℚ) =
          rows[i].coeffs.getD j.1 0 * (rowDen ⟨i, hi⟩ : ℚ) := fun j ↦ by
      apply cast_intScale
      by_cases hj : j.1 < rows[i].coeffs.length
      · exact dvd_mul_of_dvd_right (dvd_prod_den (List.getD_mem 0 hj)) _
      · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp
    have hcast_bound : (intScale (rowDen ⟨i, hi⟩) rows[i].bound : ℚ) =
        rows[i].bound * (rowDen ⟨i, hi⟩ : ℚ) :=
      cast_intScale (dvd_mul_right _ _)
    push_cast at hrow_Q
    simp only [hcast_coeff, hcast_bound] at hrow_Q
    have hptQ_pos : (0 : ℚ) < (p (.inr ()) : ℚ) := by exact_mod_cast hpt_pos
    have hD_posQ : (0 : ℚ) < (rowDen ⟨i, hi⟩ : ℚ) := by exact_mod_cast hrowDen_pos ⟨i, hi⟩
    have hdQ_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    subst hri
    have hxs_sum : (∑ j ∈ range rows[i].coeffs.length, rows[i].coeffs.getD j 0 * xs.getD j 0) *
          (p (.inr ()) : ℚ) * (rowDen ⟨i, hi⟩ : ℚ) =
        ∑ x : Fin L, rows[i].coeffs.getD x.1 0 * (rowDen ⟨i, hi⟩ : ℚ) * (p (.inl x) : ℚ) := by
      have hfin_eq := Fin.sum_eq_sum_range_of_eq_zero hlen
        (fun j ↦ rows[i].coeffs.getD j 0 * (rowDen ⟨i, hi⟩ : ℚ) *
          (if h : j < L then (p (.inl ⟨j, h⟩) : ℚ) else 0))
        (fun j hj ↦ by rw [List.getD_eq_default _ _ hj]; ring)
      have hfin_lhs : (∑ x : Fin L, rows[i].coeffs.getD x.1 0 * (rowDen ⟨i, hi⟩ : ℚ) *
            (if h : x.1 < L then (p (.inl ⟨x.1, h⟩) : ℚ) else 0)) =
          ∑ x : Fin L, rows[i].coeffs.getD x.1 0 * (rowDen ⟨i, hi⟩ : ℚ) * (p (.inl x) : ℚ) :=
        Finset.sum_congr rfl fun x _ ↦ by simp [x.isLt]
      rw [hfin_lhs] at hfin_eq
      rw [hfin_eq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjL : j < L := (Finset.mem_range.mp hj).trans_le hlen
      have hxs_j : xs.getD j 0 = Rat.divInt (p (.inl ⟨j, hjL⟩)) (p (.inr ())) := by
        rw [List.getD_eq_getElem xs 0 (by simp [xs, hjL]), List.getElem_ofFn]
      rw [hxs_j]
      simp only [hjL, ↓reduceDIte, Rat.divInt_eq_div]
      have hne : (p (.inr ()) : ℚ) ≠ 0 := hptQ_pos.ne'
      field_simp [hne]
    unfold Halfspace.eval
    split_ifs with hs
    · simp only [hs, ↓reduceIte] at hrow_Q
      have hprod_pos : 0 < (p (.inr ()) : ℚ) * (rowDen ⟨i, hi⟩ : ℚ) := mul_pos hptQ_pos hD_posQ
      have hstrict_mul :
          (∑ j ∈ range rows[i].coeffs.length, rows[i].coeffs.getD j 0 * xs.getD j 0) *
            ((p (.inr ()) : ℚ) * (rowDen ⟨i, hi⟩ : ℚ)) <
          rows[i].bound * ((p (.inr ()) : ℚ) * (rowDen ⟨i, hi⟩ : ℚ)) := by
        have hneg : (d : ℚ) * -(rowDen ⟨i, hi⟩ : ℚ) < 0 := by nlinarith
        nlinarith [hxs_sum, hrow_Q, hneg]
      exact lt_of_mul_lt_mul_right hstrict_mul hprod_pos.le
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, mul_zero] at hrow_Q
      have hprod_pos : 0 < (p (.inr ()) : ℚ) * (rowDen ⟨i, hi⟩ : ℚ) := mul_pos hptQ_pos hD_posQ
      have hweak_mul :
          (∑ j ∈ range rows[i].coeffs.length, rows[i].coeffs.getD j 0 * xs.getD j 0) *
            ((p (.inr ()) : ℚ) * (rowDen ⟨i, hi⟩ : ℚ)) ≤
          rows[i].bound * ((p (.inr ()) : ℚ) * (rowDen ⟨i, hi⟩ : ℚ)) := by
        nlinarith [hxs_sum, hrow_Q]
      exact le_of_mul_le_mul_right hweak_mul hprod_pos
  · -- Step 6: Bound `(encList encRat xs).length` by `solutionSizePoly.eval L`.
    rw [eval_solutionSizePoly]
    let kCard : ℕ := 2 * Fintype.card (Fin L ⊕ Unit) + Fintype.card (Fin rows.length ⊕ Unit)
    let mCard : ℕ := Fintype.card (Fin rows.length ⊕ Unit)
    have hk_le : kCard ≤ 4 * L + 3 := by
      simp only [kCard, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    have hm_le : mCard ≤ 2 * L + 1 := by
      simp only [mCard, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    let Exp : ℕ := (4 * L + 3) * ((4 * L + 3) + (2 * L + 1) + 2 * E_in + 5)
    have hfact_mono : kCard ! ≤ (4 * L + 3)! := Nat.factorial_le hk_le
    have hN_le : kCard ! * (mCard * (2 ^ E_in + 1) ^ 2 + 1) ^ kCard ≤ 2 ^ Exp := by
      calc kCard ! * (mCard * (2 ^ E_in + 1) ^ 2 + 1) ^ kCard
          ≤ kCard ! * ((2 * L + 1) * (2 ^ E_in + 1) ^ 2 + 1) ^ kCard :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) kCard)
        _ ≤ (4 * L + 3)! * ((2 * L + 1) * (2 ^ E_in + 1) ^ 2 + 1) ^ (4 * L + 3) :=
            Nat.mul_le_mul hfact_mono
              (Nat.pow_le_pow_right (by positivity) hk_le)
        _ ≤ 2 ^ Exp := factorial_mul_pow_le_two_pow
    have hp_abs : ∀ col : Fin L ⊕ Unit, |p col| ≤ ((2 ^ Exp : ℕ) : ℤ) := fun col ↦
      (hpN col).trans (by exact_mod_cast hN_le)
    have hpt_enc : (encIntBin (p (.inr ()))).length ≤ Exp + 2 :=
      length_encIntBin_le_of_abs (hp_abs (.inr ()))
    have hentry_enc : ∀ q ∈ xs, (encRat q).length ≤ 3 * Exp + 7 := by
      intro q hq
      obtain ⟨j, hqj⟩ := (List.mem_ofFn' _ _).mp hq
      dsimp only at hqj
      subst hqj
      have hpj_enc : (encIntBin (p (.inl j))).length ≤ Exp + 2 :=
        length_encIntBin_le_of_abs (hp_abs (.inl j))
      have hdiv := length_encRat_divInt_le (p (.inl j)) (p (.inr ()))
      omega
    have hlist := length_encList_le encRat xs (b := 3 * Exp + 7) hentry_enc
    rw [List.length_ofFn] at hlist
    exact hlist.trans (Nat.mul_le_mul_right _ (by omega))

/-- **Polynomial solution-size bound for mixed rational linear programs**
(Korte–Vygen 2018, Theorem 4.4; Schrijver 1986, Section 10.1): every feasible system `C` of strict
and non-strict rational linear constraints admits a solution vector `xs : List ℚ` whose encoded bit
length `(encList encRat xs).length` is bounded by `solutionSizePoly.eval (encMixedLP C).length`. -/
theorem exists_poly_size_solution {C : List Constraint} (hC : C ∈ MixedLPFeasibility) :
    ∃ xs : List ℚ,
      (∀ c ∈ C, c.eval fun j ↦ xs.getD j 0) ∧
        (encList encRat xs).length ≤ solutionSizePoly.eval (encMixedLP C).length := by
  obtain ⟨x₀, hx₀⟩ := hC
  let rows : List Halfspace := C.flatMap Constraint.toHalfspaces
  have hrows_mem : ∀ r ∈ rows, ∃ c ∈ C, r ∈ c.toHalfspaces := fun r hr ↦ by
    simpa [rows] using List.mem_flatMap.mp hr
  have hrows_len : rows.length ≤ 2 * (encMixedLP C).length := by
    have hCL : C.length ≤ (encMixedLP C).length := length_le_length_encList _ _
    have hflat : rows.length ≤ 2 * C.length := by
      unfold rows
      clear hrows_mem hCL hx₀
      induction C with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := length_toHalfspaces_le c
        omega
    omega
  have hrow_bounds : ∀ r ∈ rows,
      r.coeffs.length ≤ (encMixedLP C).length ∧
      r.bound.num.natAbs ≤ 2 ^ (encMixedLP C).length ∧
      r.bound.den ≤ 2 ^ (encMixedLP C).length ∧
      ∀ q ∈ r.coeffs, q.num.natAbs ≤ 2 ^ (encMixedLP C).length ∧
        q.den ≤ 2 ^ (encMixedLP C).length := fun r hr ↦ by
    obtain ⟨c, hc, hrc⟩ := hrows_mem r hr
    exact halfspace_entry_bounds hc hrc
  have hrow_sat : ∀ i : Fin rows.length, rows[i.1].eval x₀ := fun i ↦ by
    obtain ⟨c, hc, hrc⟩ := hrows_mem rows[i.1] (List.getElem_mem i.2)
    exact (eval_iff_forall_toHalfspaces c x₀).mp (hx₀ c hc) _ hrc
  obtain ⟨xs, hxs, hlen⟩ := exists_poly_size_solution_aux rows (encMixedLP C).length
    hrows_len hrow_bounds x₀ hrow_sat
  refine ⟨xs, fun c hc ↦ (eval_iff_forall_toHalfspaces c _).mpr fun r hr ↦
    hxs r (List.mem_flatMap.mpr ⟨c, hc, hr⟩), hlen⟩

/-! ### Polynomial-time verification and `NP` membership -/

/-- Boolean check that candidate rational vector `xs` satisfies constraint `c`. -/
@[expose] def checkConstraint (c : Constraint) (xs : List ℚ) : Bool :=
  c.rel.decideEval
    (((List.range c.coeffs.length).map fun j ↦ c.coeffs.getD j 0 * xs.getD j 0).sum)
    c.bound

/-- Boolean verifier for `MixedLPFeasibility`: every constraint in `C` is satisfied by `xs`. -/
@[expose] def check (p : List Constraint × List ℚ) : Bool :=
  p.1.all fun c ↦ checkConstraint c p.2

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Equivalence between `check (C, xs) = true` and satisfaction of every constraint `c ∈ C`. -/
theorem check_eq_true_iff (C : List Constraint) (xs : List ℚ) :
    check (C, xs) = true ↔ ∀ c ∈ C, c.eval fun j ↦ xs.getD j 0 := by
  simp only [check, List.all_eq_true, checkConstraint, Rel.decideEval_eq_true_iff,
    Constraint.eval, list_sum_map_range]

/-- Soundness of `check`: if `check (C, xs) = true`, then `C ∈ MixedLPFeasibility`. -/
theorem mem_of_check {C : List Constraint} {xs : List ℚ} (h : check (C, xs) = true) :
    C ∈ MixedLPFeasibility :=
  ⟨fun j ↦ xs.getD j 0, (check_eq_true_iff C xs).mp h⟩

/-- Checking a mixed rational LP solution is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_check :
    ComputableInPolyTime check (encPair encMixedLP (encList encRat)) encBool := by
  unfold check
  apply allWithInput (by fun_prop)
  unfold checkConstraint
  refine computableInPolyTime_relDecideEval (by fun_prop) ?_ (by fun_prop)
  refine computableInPolyTime_ratListSum.comp ?_
  apply mapWithInput (by fun_prop)
  fun_prop

private lemma encList_rat_pairs (xs : List ℚ) :
    encList (encPair encIntBin encNat) (xs.map fun q ↦ (q.num, q.den)) = encList encRat xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, encList_cons, ih]
    rfl

/-- **Mixed rational LP feasibility lies in `NP`.** -/
theorem mem_NP : MixedLPFeasibility ∈ NP encMixedLP := by
  let checkPairs : List Constraint × List (ℤ × ℕ) → Bool :=
    fun p ↦ check (p.1, p.2.map fun nd ↦ Rat.divInt nd.1 (nd.2 : ℤ))
  have hcheckPairs :
      ComputableInPolyTime checkPairs
        (encPair encMixedLP (encList (encPair encIntBin encNat))) encBool := by
    refine computableInPolyTime_check.comp ((fst _ _).prod ?_)
    exact (map (rat_divInt' (fst _ _) (intBin_natCast.comp (snd _ _)))).comp (snd _ _)
  refine mem_NP_of_check (p := solutionSizePoly) (.list (.pair .intBin .nat)) hcheckPairs
    (fun C ps h ↦ mem_of_check h) (fun C hC ↦ ?_)
  obtain ⟨xs, hxs, hlen⟩ := exists_poly_size_solution hC
  refine ⟨xs.map fun q ↦ (q.num, q.den), ?_, ?_⟩
  · have hmap : (xs.map fun q ↦ Rat.divInt q.num (q.den : ℤ)) = xs := by
      simp
    change check (C, (xs.map fun q ↦ (q.num, q.den)).map fun nd ↦ Rat.divInt nd.1 (nd.2 : ℤ)) =
      true
    rw [List.map_map, Function.comp_def, hmap, check_eq_true_iff]
    exact hxs
  · rwa [encList_rat_pairs]

-- Non-vacuity witness: strict, weak, and equality constraints jointly satisfied over `ℚ`.
example :
    [⟨[1], .gt, 0⟩, ⟨[1, 1], .lt, 1⟩, ⟨[0, 1], .eq, 1 / 3⟩] ∈ MixedLPFeasibility := by
  refine ⟨fun | 0 => 1 / 4 | 1 => 1 / 3 | _ => 0, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    (simp only [Constraint.eval, Rel.eval, Finset.sum_range_succ, Finset.sum_range_zero,
      List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ]; norm_num)

end MixedRationalLP

end PaperLib
