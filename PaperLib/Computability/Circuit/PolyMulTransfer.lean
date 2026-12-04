/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.Computability.Circuit.ArithmeticCircuitComplexity

import CslibFrontier.Computability.Circuit.Arithmetic.Power
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Multiplication Circuit Transfer and Straight-Line Composition

This module develops the core algebraic-complexity transfer lemmas for univariate polynomial
multiplication `PaperLib.Computability.polyMulComplexity` over fields of characteristic zero and
sets up straight-line polynomial lists (`PaperLib.Computability.IsArithSLPFrom`) bridging
`Cslib.Circuits.Arithmetic.ComputedWithin` and multi-output arithmetic circuits.

## Main definitions

* `PaperLib.Computability.IsArithSLPFrom`: straight-line list of multivariate polynomials starting
  from `n` input variables.

## Main results

* `PaperLib.Computability.two_mul_add_one_le_polyMulComplexity`: linear lower bound
  $2m + 1 \le M(m)$ over any nontrivial commutative semiring.
* `PaperLib.Computability.exists_circuit_polyMulTarget_algebra`: algebra transfer of optimal
  degree-$m$ multiplication circuits over a characteristic-zero field $F$ to every commutative
  $F$-algebra.
* `PaperLib.Computability.IsArithSLPFrom.extend_circuit`,
  `PaperLib.Computability.IsArithSLPFrom.toCircuit`,
  `PaperLib.Computability.IsArithSLPFrom.extend_aeval_computedWithin`: prefix-preserving circuit
  composition and affine-evaluation transfer for straight-line polynomial lists.
* `PaperLib.Computability.polyMulComplexity_le_add_one`,
  `PaperLib.Computability.polyMulComplexity_two_mul_add_one`,
  `PaperLib.Computability.polyMulComplexity_two_mul`: monotonicity and doubling bounds
  $M(m_1) \le M(m_2) + 1$, $M(2m + 1) \le 6 M(m)$, and $M(2m) \le 7 M(m)$.

## References

* E. Kaltofen (1987), *Single-factor Hensel lifting and its application to the straight-line
  complexity of certain polynomials*, in Proceedings of the Nineteenth Annual ACM Symposium on
  Theory of Computing (STOC '87), pp. 443–452, `doi:10.1145/28395.28443`.
* P. Bürgisser (2000), *Completeness and Reduction in Algebraic Complexity Theory*, Algorithms and
  Computation in Mathematics, vol. 7, Springer, Section 7.2, `doi:10.1007/978-3-662-04179-6`.
-/

public section

namespace PaperLib.Computability

open Cslib.Circuits
open scoped BigOperators

/-! ### Linear lower bound and algebra transfer for `polyMulComplexity` -/

private lemma circuit_eval_eq {σ : Signature} {n q : ℕ} {U : Type*}
    (c : Circuit σ n q) (i : Interpretation σ U) (x : Fin n → U) (k : Fin q) :
    c.eval i x k = c.program.trace i x (c.outputs k) := rfl

/-- `polyMulTarget A m ab k` is the `k`-th coefficient of the product of the two degree-`≤ m`
polynomials encoded by `ab`. -/
theorem polyMulTarget_eq_coeff_mul {A : Type*} [CommSemiring A] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → A) (k : Fin (2 * m + 1)) :
    polyMulTarget A m ab k =
      ((∑ i : Fin (m + 1), Polynomial.monomial i.val (ab ⟨i.val, by omega⟩)) *
       (∑ j : Fin (m + 1), Polynomial.monomial j.val (ab ⟨m + 1 + j.val, by omega⟩))).coeff
         k.val := by
  classical
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Polynomial.monomial_mul_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [← Finset.sum_product']
  rw [polyMulTarget_eq_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.1.val + p.2.val = k.val <;> simp [h]

private lemma exists_polyMulTarget_min (F : Type*) [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧
      c.size = polyMulComplexity F m := by
  classical
  have hne : {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}.Nonempty := by
    have hex : ∀ k : Fin (2 * m + 1),
        ∃ ck : Circuit (arithSignature F) (2 * (m + 1)) 1,
          ∀ ab, ck.eval (arithInterpretation F) ab 0 = polyMulTarget F m ab k := by
      intro k
      let S : Finset (Fin (m + 1) × Fin (m + 1)) :=
        Finset.univ.filter fun p ↦ p.1.val + p.2.val = k.val
      have hlist : ∀ l : List (Fin (m + 1) × Fin (m + 1)),
          ∃ cl : Circuit (arithSignature F) (2 * (m + 1)) 1,
            ∀ ab, cl.eval (arithInterpretation F) ab 0 =
              (l.map fun p ↦ ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩).sum := by
        intro l
        induction l with
        | nil =>
          exact ⟨Circuit.oneGate (σ := arithSignature F) (.const 0) Fin.elim0,
            fun ab ↦ by simp [Circuit.eval_oneGate, arithInterpretation]⟩
        | cons p ps ih =>
          obtain ⟨cps, hcps⟩ := ih
          let cmul : Circuit (arithSignature F) (2 * (m + 1)) 1 :=
            Circuit.oneGate (σ := arithSignature F) .mul
              ![⟨p.1.val, by omega⟩, ⟨m + 1 + p.2.val, by omega⟩]
          let cadd := (Circuit.oneGate (σ := arithSignature F) .add _root_.id).comp
            (cmul.append cps)
          refine ⟨cadd, fun ab ↦ ?_⟩
          rw [List.map_cons, List.sum_cons, ← hcps ab]
          rw [show cadd.eval (arithInterpretation F) ab 0 =
              cmul.eval (arithInterpretation F) ab 0 + cps.eval (arithInterpretation F) ab 0 by
            rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append]; rfl]
          simp [cmul, Circuit.eval_oneGate, arithInterpretation]
      obtain ⟨cl, hcl⟩ := hlist S.toList
      exact ⟨cl, fun ab ↦ by rw [hcl ab, Finset.sum_map_toList]; rfl⟩
    choose cs hcs using hex
    have hpi : ∀ r (hr : r ≤ 2 * m + 1),
        ∃ cr : Circuit (arithSignature F) (2 * (m + 1)) r,
          ∀ ab (j : Fin r), cr.eval (arithInterpretation F) ab j =
            polyMulTarget F m ab ⟨j.val, by omega⟩ := by
      intro r
      induction r with
      | zero => intro _; exact ⟨Circuit.wiring _ Fin.elim0, fun _ j ↦ j.elim0⟩
      | succ r ih =>
        intro hr
        obtain ⟨cr, hcr⟩ := ih (by omega)
        refine ⟨cr.append (cs ⟨r, hr⟩), fun ab j ↦ ?_⟩
        rw [Circuit.eval_append]
        refine Fin.addCases (fun i ↦ by simp [hcr ab i]) (fun i ↦ ?_) j
        fin_cases i; simpa using hcs ⟨r, hr⟩ ab
    obtain ⟨c, hc⟩ := hpi (2 * m + 1) le_rfl
    exact ⟨c.size, c, fun ab ↦ funext fun j ↦ hc ab j, rfl⟩
  exact Nat.sInf_mem hne

/-- Over any nontrivial commutative semiring `F`, multiplying two degree-`m` polynomials requires at
least `2 * m + 1` arithmetic gates (`2 * m + 1 ≤ polyMulComplexity F m`). -/
theorem two_mul_add_one_le_polyMulComplexity (F : Type*) [CommSemiring F] [Nontrivial F] (m : ℕ) :
    2 * m + 1 ≤ polyMulComplexity F m := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m
  rw [← hsize]
  have hgate : ∀ k : Fin (2 * m + 1), ∃ j : Fin c.size, c.outputs k = .gate j := by
    intro k
    rcases hout : c.outputs k with r | j
    · exfalso
      by_cases hr : r.val < m + 1
      · let ab : Fin (2 * (m + 1)) → F := fun i ↦ if i.val < m + 1 then 1 else 0
        have hev := congrFun (hc ab) k
        have h1 : c.eval (arithInterpretation F) ab k = 1 := by
          rw [circuit_eval_eq, hout, Program.trace_input]
          simp only [ab, hr, ↓reduceIte]
        have h0 : polyMulTarget F m ab k = 0 := by
          rw [polyMulTarget_eq_sum]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hge : ¬ m + 1 + p.2.val < m + 1 := by omega
          simp only [ab, hge, ↓reduceIte, mul_zero]
        rw [h1, h0] at hev
        exact one_ne_zero hev
      · let ab : Fin (2 * (m + 1)) → F := fun i ↦ if i.val < m + 1 then 0 else 1
        have hev := congrFun (hc ab) k
        have h1 : c.eval (arithInterpretation F) ab k = 1 := by
          rw [circuit_eval_eq, hout, Program.trace_input]
          simp only [ab, hr, ↓reduceIte]
        have h0 : polyMulTarget F m ab k = 0 := by
          rw [polyMulTarget_eq_sum]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp only [ab, p.1.isLt, ↓reduceIte, zero_mul]
        rw [h1, h0] at hev
        exact one_ne_zero hev
    · exact ⟨j, rfl⟩
  choose f hf using hgate
  have hinj : Function.Injective f := by
    intro k₁ k₂ hEq
    by_contra hne
    have hout_eq : c.outputs k₁ = c.outputs k₂ := by rw [hf k₁, hf k₂, hEq]
    let aIdx : ℕ := min k₁.val m
    let bIdx : ℕ := k₁.val - aIdx
    let ab : Fin (2 * (m + 1)) → F := fun i ↦
      if i.val = aIdx ∨ i.val = m + 1 + bIdx then 1 else 0
    have heq_val : polyMulTarget F m ab k₁ = polyMulTarget F m ab k₂ := by
      rw [← congrFun (hc ab) k₁, ← congrFun (hc ab) k₂, circuit_eval_eq, circuit_eval_eq, hout_eq]
    have hk1_val : polyMulTarget F m ab k₁ = 1 := by
      rw [polyMulTarget_eq_sum]
      rw [Finset.sum_eq_single (⟨aIdx, by omega⟩, ⟨bIdx, by omega⟩)]
      · simp [ab]
      · intro p hp hne_p
        have hsum := (Finset.mem_filter.mp hp).2
        have hp1 : p.1.val ≠ aIdx ∨ p.2.val ≠ bIdx := by
          by_contra h; push Not at h; apply hne_p
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        have h1 : p.1.val ≠ m + 1 + bIdx := by omega
        have h2 : m + 1 + p.2.val ≠ aIdx := by omega
        rcases hp1 with h | h
        · simp only [ab, h, h1, or_self, ↓reduceIte, zero_mul]
        · have h3 : m + 1 + p.2.val ≠ m + 1 + bIdx := by omega
          simp only [ab, h2, h3, or_self, ↓reduceIte, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩) hnot
    have hk2_val : polyMulTarget F m ab k₂ = 0 := by
      rw [polyMulTarget_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hsum := (Finset.mem_filter.mp hp).2
      have hne_pair : p.1.val ≠ aIdx ∨ p.2.val ≠ bIdx := by
        by_contra h; push Not at h; apply hne; exact Fin.ext (by omega)
      have h1 : p.1.val ≠ m + 1 + bIdx := by omega
      have h2 : m + 1 + p.2.val ≠ aIdx := by omega
      rcases hne_pair with h | h
      · simp only [ab, h, h1, or_self, ↓reduceIte, zero_mul]
      · have h3 : m + 1 + p.2.val ≠ m + 1 + bIdx := by omega
        simp only [ab, h2, h3, or_self, ↓reduceIte, mul_zero]
    rw [hk1_val, hk2_val] at heq_val
    exact one_ne_zero heq_val
  simpa using Fintype.card_le_of_injective f hinj

/-- Over a field `F` of characteristic zero, an optimal degree-`m` polynomial multiplication circuit
computes formal polynomial multiplication over every commutative `F`-algebra `A`. -/
theorem exists_circuit_polyMulTarget_algebra (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.size = polyMulComplexity F m ∧
      ∀ {A : Type*} [CommSemiring A] [Algebra F A] (ab : Fin (2 * (m + 1)) → A),
        c.eval (arithInterpretationWith F (algebraMap F A)) ab = polyMulTarget A m ab := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m
  have hpoly : ∀ k : Fin (2 * m + 1),
      c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X k =
        polyMulTarget (MvPolynomial (Fin (2 * (m + 1))) F) m MvPolynomial.X k := by
    intro k
    let P := c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X k
    let Q := polyMulTarget (MvPolynomial (Fin (2 * (m + 1))) F) m MvPolynomial.X k
    suffices h : P - Q = 0 from sub_eq_zero.mp h
    by_contra hne
    let S : Finset F := (Finset.range ((P - Q).totalDegree + 1)).image (Nat.cast : ℕ → F)
    have hcard : (P - Q).totalDegree < S.card := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_self _
    obtain ⟨ab, _, hab⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hne hcard
    apply hab
    rw [map_sub, sub_eq_zero]
    have hP : MvPolynomial.eval ab P = c.eval (arithInterpretation F) ab k := by
      simpa [P, arithInterpretation] using
        c.eval_arithInterpretationWith_mvPolynomial id ab k
    have hQ : MvPolynomial.eval ab Q = polyMulTarget F m ab k := by
      simp only [Q, polyMulTarget_eq_sum, map_sum, map_mul, MvPolynomial.eval_X]
    rw [hP, hQ, congrFun (hc ab) k]
  refine ⟨c, hsize, fun {A} _ _ ab ↦ funext fun k ↦ ?_⟩
  have hmap := c.map_eval_arith (MvPolynomial.aeval ab).toRingHom MvPolynomial.C MvPolynomial.X k
  have hcompC : ((MvPolynomial.aeval ab).toRingHom ∘
      (MvPolynomial.C : F → MvPolynomial (Fin (2 * (m + 1))) F)) = algebraMap F A := by
    funext a; simp
  have hcompX : ((MvPolynomial.aeval ab).toRingHom ∘
      (MvPolynomial.X : Fin (2 * (m + 1)) → MvPolynomial (Fin (2 * (m + 1))) F)) = ab := by
    funext i; simp
  rw [hcompC, hcompX] at hmap
  rw [← hmap, hpoly k]
  simp only [polyMulTarget_eq_sum, map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X]

/-! ### Straight-line polynomial list builder (`IsArithSLPFrom`) -/

/-- `IsArithSLPFrom n x L` asserts that `L` is a straight-line list of polynomials in
`MvPolynomial σ F` whose first `n` entries are the input variables `X (x i)` and every subsequent
entry is a constant, sum, or product of two earlier entries. -/
@[expose] def IsArithSLPFrom {F : Type*} [CommSemiring F] {σ : Type*}
    (n : ℕ) (x : Fin n → σ) (L : List (MvPolynomial σ F)) : Prop :=
  n ≤ L.length ∧
  (∀ (i : Fin n) (hi : i.val < L.length), L[i.val] = MvPolynomial.X (x i)) ∧
  ∀ k (hk : k < L.length), n ≤ k →
    (∃ a : F, L[k] = MvPolynomial.C a) ∨
    (∃ i : ℕ, ∃ hi : i < k, ∃ j : ℕ, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) + L[j]'(hj.trans hk)) ∨
    (∃ i : ℕ, ∃ hi : i < k, ∃ j : ℕ, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) * L[j]'(hj.trans hk))

/-- Every prefix of input variables `(List.finRange n).map (fun i ↦ X (x i))` is a valid
`IsArithSLPFrom n x` of length `n`. -/
theorem isArithSLPFrom_inputs {F : Type*} [CommSemiring F] {σ : Type*}
    (n : ℕ) (x : Fin n → σ) :
    IsArithSLPFrom n x
      ((List.finRange n).map fun i ↦ (MvPolynomial.X (x i) : MvPolynomial σ F)) := by
  refine ⟨by simp, fun i _ ↦ by simp, fun k hk hge ↦ ?_⟩
  simp only [List.length_map, List.length_finRange] at hk; omega

/-- Every variable `X (x i)` belongs to any `IsArithSLPFrom n x L`. -/
theorem mem_of_isArithSLPFrom_input {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (i : Fin n) :
    MvPolynomial.X (x i) ∈ L := by
  have hi : i.val < L.length := lt_of_lt_of_le i.isLt hL.1
  rw [← hL.2.1 i hi]
  exact List.getElem_mem hi

private lemma isArithSLPFrom_append_singleton {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (P : MvPolynomial σ F)
    (hP : (∃ a : F, P = MvPolynomial.C a) ∨
      (∃ i : ℕ, ∃ hi : i < L.length, ∃ j : ℕ, ∃ hj : j < L.length, P = L[i] + L[j]) ∨
      (∃ i : ℕ, ∃ hi : i < L.length, ∃ j : ℕ, ∃ hj : j < L.length, P = L[i] * L[j])) :
    IsArithSLPFrom n x (L ++ [P]) := by
  have hlen := hL.1
  refine ⟨by simp; omega, fun i _ ↦ ?_, fun k hk hge ↦ ?_⟩
  · have hi : i.val < L.length := lt_of_lt_of_le i.isLt hlen
    rw [List.getElem_append_left hi]
    exact hL.2.1 i hi
  · simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [List.getElem_append_left hlt]
      rcases hL.2.2 k hlt hge with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨a, ha⟩
      · refine Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]
        exact hij
      · refine Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]
        exact hij
    · rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rcases hP with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨a, ha⟩
      · refine Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left hi, List.getElem_append_left hj]; exact hij
      · refine Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left hi, List.getElem_append_left hj]; exact hij

/-- Append a constant `C a` to an `IsArithSLPFrom`. -/
theorem IsArithSLPFrom.extend_const {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (a : F) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧
      MvPolynomial.C a ∈ L' :=
  ⟨L ++ [MvPolynomial.C a], isArithSLPFrom_append_singleton hL _ (Or.inl ⟨a, rfl⟩),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the sum `P + Q` of two elements already in `L`. -/
theorem IsArithSLPFrom.extend_add {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧ P + Q ∈ L' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
  exact ⟨L ++ [L[i] + L[j]],
    isArithSLPFrom_append_singleton hL _ (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the product `P * Q` of two elements already in `L`. -/
theorem IsArithSLPFrom.extend_mul {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧ P * Q ∈ L' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
  exact ⟨L ++ [L[i] * L[j]],
    isArithSLPFrom_append_singleton hL _ (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the difference `P - Q` of two elements already in `L` (`3` gates over a ring). -/
theorem IsArithSLPFrom.extend_sub {F : Type*} [CommRing F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 3 ∧ P - Q ∈ L' := by
  obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := hL.extend_const (-1 : F)
  obtain ⟨L₂, hL₂, hp₂, hl₂, hneg⟩ := hL₁.extend_mul hm₁ (hp₁.subset hQ)
  obtain ⟨L₃, hL₃, hp₃, hl₃, hsum⟩ := hL₂.extend_add (hp₂.subset (hp₁.subset hP)) hneg
  have heq : P + MvPolynomial.C (-1 : F) * Q = P - Q := by simp [sub_eq_add_neg]
  exact ⟨L₃, hL₃, hp₁.trans (hp₂.trans hp₃), by omega, heq ▸ hsum⟩

/-- Execute an arbitrary arithmetic circuit `c : Circuit (arithSignature F) p q` on inputs
`inp : Fin p → MvPolynomial σ F` already present in `L`, appending exactly `c.size` entries. -/
theorem IsArithSLPFrom.extend_circuit {F : Type*} [CommSemiring F] {σ : Type*}
    {n p q : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (c : Circuit (arithSignature F) p q) (inp : Fin p → MvPolynomial σ F)
    (hinp : ∀ i, inp i ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + c.size ∧
      ∀ j : Fin q, c.eval (arithInterpretationWith F MvPolynomial.C) inp j ∈ L' := by
  have hprog : ∀ {g : ℕ} (prog : Program (arithSignature F) p g),
      ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + g ∧
        ∀ w : Wire p g, prog.trace (arithInterpretationWith F MvPolynomial.C) inp w ∈ L' := by
    intro g prog
    induction prog with
    | empty =>
      refine ⟨L, hL, List.prefix_refl L, by simp, fun w ↦ ?_⟩
      cases w with
      | input i => simpa using hinp i
      | gate j => exact j.elim0
    | @gate g prog line ih =>
      obtain ⟨L₁, hL₁, hp₁, hl₁, htr₁⟩ := ih
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun w ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' => rw [Program.trace_gate_castSucc]; exact hp₂.subset (htr₁ w')
        | last =>
          rw [Program.trace_gate_last]
          simpa [arithInterpretationWith] using hca
      | add =>
        obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := hL₁.extend_add (htr₁ (wires 0)) (htr₁ (wires 1))
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun w ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' => rw [Program.trace_gate_castSucc]; exact hp₂.subset (htr₁ w')
        | last =>
          rw [Program.trace_gate_last]
          simpa [arithInterpretationWith] using hadd
      | mul =>
        obtain ⟨L₂, hL₂, hp₂, hl₂, hmul⟩ := hL₁.extend_mul (htr₁ (wires 0)) (htr₁ (wires 1))
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun w ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' => rw [Program.trace_gate_castSucc]; exact hp₂.subset (htr₁ w')
        | last =>
          rw [Program.trace_gate_last]
          simpa [arithInterpretationWith] using hmul
  obtain ⟨L', hL', hp, hl, htr⟩ := hprog c.program
  exact ⟨L', hL', hp, hl, fun j ↦ htr (c.outputs j)⟩

/-- Convert an `IsArithSLPFrom n x L` into a multi-output `Circuit (arithSignature F) n q` of
exact gate count `L.length - n` computing any `q` target polynomials in `L`. -/
theorem IsArithSLPFrom.toCircuit {F : Type*} [CommSemiring F] {σ : Type*}
    {n q : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (out : Fin q → MvPolynomial σ F) (hout : ∀ j, out j ∈ L) :
    ∃ c : Circuit (arithSignature F) n q,
      c.size = L.length - n ∧
      ∀ j : Fin q, MvPolynomial.rename x (c.polynomial j) = out j := by
  classical
  have hL_len := hL.1
  have hbuild : ∀ (g : ℕ) (hg : n + g ≤ L.length),
      ∃ prog : Program (arithSignature F) n g,
        ∀ k (hk : k < n + g),
          let w : Wire n g := if h : k < n then .input ⟨k, h⟩ else .gate ⟨k - n, by omega⟩
          MvPolynomial.rename x
            (prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X w) =
            L[k]'(lt_of_lt_of_le hk hg) := by
    intro g
    induction g with
    | zero =>
      intro hg
      refine ⟨.empty, fun k hk ↦ ?_⟩
      simp only [Nat.add_zero] at hk
      simp only [hk, ↓reduceDIte, Program.trace_input, MvPolynomial.rename_X]
      exact (hL.2.1 ⟨k, hk⟩ (lt_of_lt_of_le hk hL_len)).symm
    | succ g ih =>
      intro hg
      obtain ⟨prog, htr⟩ := ih (by omega)
      have hkn : n ≤ n + g := by omega
      have hlt : n + g < L.length := by omega
      let hwire (idx : ℕ) (hidx : idx < n + g) : Wire n g :=
        if h : idx < n then .input ⟨idx, h⟩ else .gate ⟨idx - n, by omega⟩
      have hline : ∃ line : Line (arithSignature F) n g,
          MvPolynomial.rename x
            (arithInterpretationWith F MvPolynomial.C line.op
              fun a ↦ prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X
                (line.wires a)) =
            L[n + g]'hlt := by
        rcases hL.2.2 (n + g) hlt hkn with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
        · refine ⟨⟨.const a, Fin.elim0⟩, ?_⟩
          simp [arithInterpretationWith, ha]
        · refine ⟨⟨.add, ![hwire i hi, hwire j hj]⟩, ?_⟩
          simp only [arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, map_add, hij, hwire]
          rw [htr i hi, htr j hj]
        · refine ⟨⟨.mul, ![hwire i hi, hwire j hj]⟩, ?_⟩
          simp only [arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, map_mul, hij, hwire]
          rw [htr i hi, htr j hj]
      obtain ⟨line, hline_eq⟩ := hline
      refine ⟨prog.gate line, fun k hk ↦ ?_⟩
      have hk' : k < n + g + 1 := hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt' | rfl
      · by_cases hkn' : k < n
        · simp only [hkn', ↓reduceDIte, Program.trace_input, MvPolynomial.rename_X]
          exact (hL.2.1 ⟨k, hkn'⟩ (lt_of_lt_of_le hkn' hL_len)).symm
        · have hkn_lt : k - n < g := by omega
          have hcast : (Wire.gate (⟨k - n, by omega⟩ : Fin (g + 1)) : Wire n (g + 1)) =
              Wire.castSucc (Wire.gate ⟨k - n, hkn_lt⟩) := rfl
          simp only [hkn', ↓reduceDIte, hcast, Program.trace_gate_castSucc]
          simpa [hkn'] using htr k hlt'
      · have hnot : ¬ n + g < n := by omega
        have hlast : (⟨n + g - n, by omega⟩ : Fin (g + 1)) = Fin.last g := Fin.ext (by simp)
        change MvPolynomial.rename x
          ((prog.gate line).trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X
            (if h : n + g < n then .input ⟨n + g, h⟩ else .gate ⟨n + g - n, by omega⟩)) =
          L[n + g]'hlt
        simp only [hnot, ↓reduceDIte, hlast, Program.trace_gate_last]
        exact hline_eq
  obtain ⟨prog, htr⟩ := hbuild (L.length - n) (by omega)
  have hidx : ∀ j : Fin q, ∃ k : ℕ, ∃ hk : k < L.length, L[k]'hk = out j := fun j ↦
    List.getElem_of_mem (hout j)
  choose idx hidx_lt hidx_eq using hidx
  let outWire : Fin q → Wire n (L.length - n) := fun j ↦
    if h : idx j < n then .input ⟨idx j, h⟩ else .gate ⟨idx j - n, by have := hidx_lt j; omega⟩
  refine ⟨⟨prog, outWire⟩, rfl, fun j ↦ ?_⟩
  have hlt' : idx j < n + (L.length - n) := by have := hidx_lt j; omega
  simpa [outWire, Circuit.polynomial, circuit_eval_eq, hidx_eq j] using htr (idx j) hlt'

/-- Every polynomial `P ∈ L` in an `IsArithSLPFrom n x L` satisfies `ComputedWithin P L.length`
and hence `arithCircuitSize P ≤ L.length`. -/
theorem IsArithSLPFrom.computedWithin {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P : MvPolynomial σ F} (hP : P ∈ L) :
    Arithmetic.ComputedWithin P L.length := by
  obtain ⟨c, hsz, hc⟩ := hL.toCircuit (fun _ : Fin 1 ↦ P) (fun _ ↦ hP)
  exact ⟨n, x, c, by have := hL.1; omega, hc 0⟩

/-- Substituting any `n` polynomials already present in `L` into a `ComputedWithin P s` polynomial
on `Fin n` appends at most `s` entries to `L`. -/
theorem IsArithSLPFrom.extend_aeval_computedWithin {F : Type*} [CommSemiring F] {σ : Type*}
    {n m : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P : MvPolynomial (Fin m) F} {s : ℕ} (hP : Arithmetic.ComputedWithin P s)
    (sub : Fin m → MvPolynomial σ F) (hsub : ∀ j, sub j ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + s ∧
      MvPolynomial.aeval sub P ∈ L' := by
  obtain ⟨l, hl_steps, k₀, hk₀, hlk₀⟩ := hP.exists_steps
  have hrec : ∀ t ≤ s, ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + t ∧
      ∀ k < t, MvPolynomial.aeval sub (l k) ∈ L' := by
    intro t
    induction t with
    | zero => exact fun _ ↦ ⟨L, hL, List.prefix_refl L, le_rfl, fun _ h ↦ by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨L₁, hL₁, hp₁, hl₁, hmem₁⟩ := ih (by omega)
      have hnew : ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧ L₂.length ≤ L₁.length + 1 ∧
          MvPolynomial.aeval sub (l t) ∈ L₂ := by
        rcases hl_steps t (by omega) with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ |
            ⟨i, hi, j, hj, hij⟩
        · exact ⟨L₁, hL₁, List.prefix_refl L₁, by omega,
            by rw [hi, MvPolynomial.aeval_X]; exact hp₁.subset (hsub i)⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [ha, MvPolynomial.aeval_C]; exact hca⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := hL₁.extend_add (hmem₁ i hi) (hmem₁ j hj)
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [hij, map_add]; exact hadd⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hmul⟩ := hL₁.extend_mul (hmem₁ i hi) (hmem₁ j hj)
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [hij, map_mul]; exact hmul⟩
      obtain ⟨L₂, hL₂, hp₂, hl₂, hmt⟩ := hnew
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hp₂.subset (hmem₁ k hlt)
      · exact hmt
  obtain ⟨L', hL', hp', hl', hmem'⟩ := hrec s le_rfl
  exact ⟨L', hL', hp', hl', hlk₀ ▸ hmem' k₀ hk₀⟩

/-! ### Monotonicity and doubling bounds for `polyMulComplexity` -/

/-- Monotonicity of `polyMulComplexity` up to one constant-zero gate:
`polyMulComplexity F m₁ ≤ polyMulComplexity F m₂ + 1` whenever `m₁ ≤ m₂`. -/
theorem polyMulComplexity_le_add_one (F : Type*) [CommSemiring F] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    polyMulComplexity F m₁ ≤ polyMulComplexity F m₂ + 1 := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m₂
  let g0 : Circuit (arithSignature F) (2 * (m₁ + 1)) 1 :=
    Circuit.oneGate (σ := arithSignature F) (.const 0) Fin.elim0
  let pad : Circuit (arithSignature F) (2 * (m₁ + 1)) (2 * (m₂ + 1)) :=
    { program := g0.program
      outputs := fun i ↦
        if h1 : i.val < m₁ + 1 then .input ⟨i.val, by omega⟩
        else if h2 : m₂ + 1 ≤ i.val ∧ i.val < m₂ + 1 + (m₁ + 1) then
          .input ⟨m₁ + 1 + (i.val - (m₂ + 1)), by omega⟩
        else .gate ⟨0, by simp [g0]⟩ }
  let proj : Circuit (arithSignature F) (2 * m₂ + 1) (2 * m₁ + 1) :=
    Circuit.wiring (σ := arithSignature F)
      (fun k : Fin (2 * m₁ + 1) ↦ (⟨k.val, by omega⟩ : Fin (2 * m₂ + 1)))
  let c₁ : Circuit (arithSignature F) (2 * (m₁ + 1)) (2 * m₁ + 1) := (proj.comp c).comp pad
  have hcomp : c₁.Computes (arithInterpretation F) (polyMulTarget F m₁) := by
    intro ab
    funext k
    simp only [c₁, Circuit.eval_comp, proj, Circuit.eval_wiring, Function.comp_apply]
    rw [congrFun (hc (pad.eval (arithInterpretation F) ab)) ⟨k.val, by omega⟩]
    have hpad : ∀ i : Fin (2 * (m₂ + 1)),
        pad.eval (arithInterpretation F) ab i =
          if h1 : i.val < m₁ + 1 then ab ⟨i.val, by omega⟩
          else if h2 : m₂ + 1 ≤ i.val ∧ i.val < m₂ + 1 + (m₁ + 1) then
            ab ⟨m₁ + 1 + (i.val - (m₂ + 1)), by omega⟩
          else 0 := by
      intro i
      rw [circuit_eval_eq]
      dsimp only [pad]
      split_ifs
      · simp
      · simp
      · change g0.eval (arithInterpretation F) ab 0 = 0
        simp [g0, Circuit.eval_oneGate, arithInterpretation, arithInterpretationWith]
    rw [polyMulTarget_eq_coeff_mul, polyMulTarget_eq_coeff_mul]
    have hA : (∑ i : Fin (m₂ + 1),
          Polynomial.monomial i.val (pad.eval (arithInterpretation F) ab ⟨i.val, by omega⟩)) =
        ∑ i : Fin (m₁ + 1), Polynomial.monomial i.val (ab ⟨i.val, by omega⟩) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
      change (∑ i : Fin (m₂ + 1), Polynomial.monomial i.val
          (pad.eval (arithInterpretation F) ab ⟨i.val, by omega⟩)).coeff d =
        (∑ i : Fin (m₁ + 1), Polynomial.monomial i.val (ab ⟨i.val, by omega⟩)).coeff d
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, hpad]
      by_cases hd : d < m₁ + 1
      · rw [Finset.sum_eq_single ⟨d, by omega⟩, Finset.sum_eq_single ⟨d, hd⟩]
        · simp [hd]
        · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro b _; simp [show b.val ≠ d by omega]
        · intro b _
          by_cases hbd : b.val = d
          · have hnot1 : ¬ d < m₁ + 1 := hd
            have hnot2 : ¬ m₂ < d := by omega
            simp [hbd, hnot1, hnot2]
          · simp [hbd]
    have hB : (∑ j : Fin (m₂ + 1), Polynomial.monomial j.val
          (pad.eval (arithInterpretation F) ab ⟨m₂ + 1 + j.val, by omega⟩)) =
        ∑ j : Fin (m₁ + 1), Polynomial.monomial j.val (ab ⟨m₁ + 1 + j.val, by omega⟩) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
      change (∑ j : Fin (m₂ + 1), Polynomial.monomial j.val
          (pad.eval (arithInterpretation F) ab ⟨m₂ + 1 + j.val, by omega⟩)).coeff d =
        (∑ j : Fin (m₁ + 1), Polynomial.monomial j.val (ab ⟨m₁ + 1 + j.val, by omega⟩)).coeff d
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, hpad]
      by_cases hd : d < m₁ + 1
      · rw [Finset.sum_eq_single ⟨d, by omega⟩, Finset.sum_eq_single ⟨d, hd⟩]
        · have hnot1 : ¬ m₂ + 1 + d < m₁ + 1 := by omega
          have h2 : m₂ + 1 ≤ m₂ + 1 + d ∧ m₂ + 1 + d < m₂ + 1 + (m₁ + 1) := by omega
          simp [hnot1, h2]
        · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro b _; simp [show b.val ≠ d by omega]
        · intro b _
          by_cases hbd : b.val = d
          · have hnot1 : ¬ m₂ + 1 + d < m₁ + 1 := by omega
            have hnot2 : ¬ m₂ + 1 + d < m₂ + 1 + (m₁ + 1) := by omega
            simp [hbd, hnot1, hnot2]
          · simp [hbd]
    rw [hA, hB]
  exact Nat.sInf_le ⟨c₁, hcomp, by
    simp only [c₁, Circuit.size_comp, proj, Circuit.size_wiring, hsize, pad, g0,
      Circuit.size_oneGate]; omega⟩

/-- Monotonicity of `polyMulComplexity`: `M(m₁) ≤ 2 * M(m₂)` whenever `m₁ ≤ m₂` over a nontrivial
semiring. -/
theorem polyMulComplexity_le_two_mul (F : Type*) [CommSemiring F] [Nontrivial F]
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    polyMulComplexity F m₁ ≤ 2 * polyMulComplexity F m₂ := by
  have h1 := polyMulComplexity_le_add_one F h
  have h2 := one_le_polyMulComplexity F m₂
  omega

/-- Doubling bound for polynomial multiplication over a characteristic-zero field:
`polyMulComplexity F (2 * m + 1) ≤ 6 * polyMulComplexity F m`. -/
theorem polyMulComplexity_two_mul_add_one (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    polyMulComplexity F (2 * m + 1) ≤ 6 * polyMulComplexity F m := by
  classical
  obtain ⟨c, hc_sz, hc_alg⟩ := exists_circuit_polyMulTarget_algebra F m
  let N := 2 * (2 * m + 2)
  let R := MvPolynomial (Fin N) F
  let L₀ : List R := (List.finRange N).map fun i ↦ MvPolynomial.X i
  have hL₀ : IsArithSLPFrom N id L₀ := isArithSLPFrom_inputs N id
  have hmemX (i : Fin N) : (MvPolynomial.X i : R) ∈ L₀ := mem_of_isArithSLPFrom_input hL₀ i
  let inp00 : Fin (2 * (m + 1)) → R := fun i ↦
    if i.val < m + 1 then MvPolynomial.X ⟨i.val, by omega⟩
    else MvPolynomial.X ⟨2 * m + 2 + (i.val - (m + 1)), by omega⟩
  let inp01 : Fin (2 * (m + 1)) → R := fun i ↦
    if i.val < m + 1 then MvPolynomial.X ⟨i.val, by omega⟩
    else MvPolynomial.X ⟨3 * m + 3 + (i.val - (m + 1)), by omega⟩
  let inp10 : Fin (2 * (m + 1)) → R := fun i ↦
    if i.val < m + 1 then MvPolynomial.X ⟨m + 1 + i.val, by omega⟩
    else MvPolynomial.X ⟨2 * m + 2 + (i.val - (m + 1)), by omega⟩
  let inp11 : Fin (2 * (m + 1)) → R := fun i ↦
    if i.val < m + 1 then MvPolynomial.X ⟨m + 1 + i.val, by omega⟩
    else MvPolynomial.X ⟨3 * m + 3 + (i.val - (m + 1)), by omega⟩
  have hinp00 : ∀ i, inp00 i ∈ L₀ := fun i ↦ by dsimp only [inp00]; split_ifs <;> exact hmemX _
  have hinp01 : ∀ i, inp01 i ∈ L₀ := fun i ↦ by dsimp only [inp01]; split_ifs <;> exact hmemX _
  have hinp10 : ∀ i, inp10 i ∈ L₀ := fun i ↦ by dsimp only [inp10]; split_ifs <;> exact hmemX _
  have hinp11 : ∀ i, inp11 i ∈ L₀ := fun i ↦ by dsimp only [inp11]; split_ifs <;> exact hmemX _
  obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := hL₀.extend_circuit c inp00 hinp00
  obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ := hL₁.extend_circuit c inp01 (fun i ↦ hp₁.subset (hinp01 i))
  obtain ⟨L₃, hL₃, hp₃, hl₃, hm₃⟩ :=
    hL₂.extend_circuit c inp10 (fun i ↦ hp₂.subset (hp₁.subset (hinp10 i)))
  obtain ⟨L₄, hL₄, hp₄, hl₄, hm₄⟩ :=
    hL₃.extend_circuit c inp11 (fun i ↦ hp₃.subset (hp₂.subset (hp₁.subset (hinp11 i))))
  let P00 := polyMulTarget R m inp00
  let P01 := polyMulTarget R m inp01
  let P10 := polyMulTarget R m inp10
  let P11 := polyMulTarget R m inp11
  have hP00 (j : Fin (2 * m + 1)) : P00 j ∈ L₄ := by
    have h1 : c.eval (arithInterpretationWith F (algebraMap F R)) inp00 j ∈ L₁ := hm₁ j
    rw [hc_alg] at h1
    exact hp₄.subset (hp₃.subset (hp₂.subset h1))
  have hP01 (j : Fin (2 * m + 1)) : P01 j ∈ L₄ := by
    have h1 : c.eval (arithInterpretationWith F (algebraMap F R)) inp01 j ∈ L₂ := hm₂ j
    rw [hc_alg] at h1
    exact hp₄.subset (hp₃.subset h1)
  have hP10 (j : Fin (2 * m + 1)) : P10 j ∈ L₄ := by
    have h1 : c.eval (arithInterpretationWith F (algebraMap F R)) inp10 j ∈ L₃ := hm₃ j
    rw [hc_alg] at h1
    exact hp₄.subset h1
  have hP11 (j : Fin (2 * m + 1)) : P11 j ∈ L₄ := by
    have h1 : c.eval (arithInterpretationWith F (algebraMap F R)) inp11 j ∈ L₄ := hm₄ j
    rw [hc_alg] at h1
    exact h1
  -- Combine `P00, P01, P10, P11` into the `4 * m + 3` output coefficients in at most `2 * (2m+1)`
  -- additions (actually `4 * m + 1` additions).
  let target : Fin (4 * m + 3) → R := fun k ↦
    if h1 : k.val ≤ m then P00 ⟨k.val, by omega⟩
    else if h2 : k.val ≤ 2 * m then
      P00 ⟨k.val, by omega⟩ + (P01 ⟨k.val - (m + 1), by omega⟩ + P10 ⟨k.val - (m + 1), by omega⟩)
    else if h3 : k.val = 2 * m + 1 then P01 ⟨m, by omega⟩ + P10 ⟨m, by omega⟩
    else if h4 : k.val ≤ 3 * m + 1 then
      (P01 ⟨k.val - (m + 1), by omega⟩ + P10 ⟨k.val - (m + 1), by omega⟩) +
        P11 ⟨k.val - (2 * m + 2), by omega⟩
    else P11 ⟨k.val - (2 * m + 2), by omega⟩
  have hcomb : ∀ (r : ℕ) (hr : r ≤ 4 * m + 3),
      ∃ L', IsArithSLPFrom N id L' ∧ L₄ <+: L' ∧
        L'.length ≤ L₄.length + 2 * (min r (3 * m + 2) - min r (m + 1)) ∧
        ∀ j : Fin r, target ⟨j.val, by omega⟩ ∈ L' := by
    intro r
    induction r with
    | zero => intro _; exact ⟨L₄, hL₄, List.prefix_refl L₄, by simp, fun j ↦ j.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (by omega)
      have hstep : ∃ Lb, IsArithSLPFrom N id Lb ∧ La <+: Lb ∧
          Lb.length ≤ La.length + (if m + 1 ≤ r ∧ r ≤ 3 * m + 1 then 2 else 0) ∧
          target ⟨r, hr⟩ ∈ Lb := by
        dsimp only [target]
        by_cases h1 : r ≤ m
        · exact ⟨La, hLa, List.prefix_refl La, by omega, by
            simp only [h1, ↓reduceDIte]; exact hpa.subset (hP00 _)⟩
        · by_cases h2 : r ≤ 2 * m
          · have hin : m + 1 ≤ r ∧ r ≤ 3 * m + 1 := by omega
            obtain ⟨L', hL', hp', hl', hm'⟩ :=
              hLa.extend_add (hpa.subset (hP01 ⟨r - (m + 1), by omega⟩))
                (hpa.subset (hP10 ⟨r - (m + 1), by omega⟩))
            obtain ⟨L'', hL'', hp'', hl'', hm''⟩ :=
              hL'.extend_add (hp'.subset (hpa.subset (hP00 ⟨r, by omega⟩))) hm'
            refine ⟨L'', hL'', hp'.trans hp'', by simp [hin]; omega, ?_⟩
            simp only [h1, h2, ↓reduceDIte]; exact hm''
          · by_cases h3 : r = 2 * m + 1
            · have hin : m + 1 ≤ r ∧ r ≤ 3 * m + 1 := by omega
              obtain ⟨L', hL', hp', hl', hm'⟩ :=
                hLa.extend_add (hpa.subset (hP01 ⟨m, by omega⟩)) (hpa.subset (hP10 ⟨m, by omega⟩))
              refine ⟨L', hL', hp', by simp [hin]; omega, ?_⟩
              have heq : (if h₁ : r ≤ m then P00 ⟨r, by omega⟩
                else if h₂ : r ≤ 2 * m then
                  P00 ⟨r, by omega⟩ + (P01 ⟨r - (m + 1), by omega⟩ + P10 ⟨r - (m + 1), by omega⟩)
                else if h₃ : r = 2 * m + 1 then P01 ⟨m, by omega⟩ + P10 ⟨m, by omega⟩
                else if h₄ : r ≤ 3 * m + 1 then
                  (P01 ⟨r - (m + 1), by omega⟩ + P10 ⟨r - (m + 1), by omega⟩) +
                    P11 ⟨r - (2 * m + 2), by omega⟩
                else P11 ⟨r - (2 * m + 2), by omega⟩) = P01 ⟨m, by omega⟩ + P10 ⟨m, by omega⟩ := by
                rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
              exact heq.symm ▸ hm'
            · by_cases h4 : r ≤ 3 * m + 1
              · have hin : m + 1 ≤ r ∧ r ≤ 3 * m + 1 := by omega
                obtain ⟨L', hL', hp', hl', hm'⟩ :=
                  hLa.extend_add (hpa.subset (hP01 ⟨r - (m + 1), by omega⟩))
                    (hpa.subset (hP10 ⟨r - (m + 1), by omega⟩))
                obtain ⟨L'', hL'', hp'', hl'', hm''⟩ :=
                  hL'.extend_add hm' (hp'.subset (hpa.subset (hP11 ⟨r - (2 * m + 2), by omega⟩)))
                refine ⟨L'', hL'', hp'.trans hp'', by simp [hin]; omega, ?_⟩
                simp only [h1, h2, h3, h4, ↓reduceDIte]; exact hm''
              · refine ⟨La, hLa, List.prefix_refl La, by omega, ?_⟩
                simp only [h1, h2, h3, h4, ↓reduceDIte]
                exact hpa.subset (hP11 _)
      obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ := hstep
      refine ⟨Lb, hLb, hpa.trans hpb, ?_, fun j ↦ ?_⟩
      · split_ifs at hlb <;> omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hlt | hEq
        · exact hpb.subset (hma ⟨j.val, hlt⟩)
        · exact (Fin.ext hEq : (⟨j.val, by omega⟩ : Fin (4 * m + 3)) = ⟨r, hr⟩) ▸ hmb
  obtain ⟨L₅, hL₅, hp₅, hl₅, hm₅⟩ := hcomb (4 * m + 3) le_rfl
  -- Verify `target k = polyMulTarget R (2 * m + 1) MvPolynomial.X k`
  have htarget_eq : ∀ k : Fin (4 * m + 3),
      target k = polyMulTarget R (2 * m + 1) MvPolynomial.X ⟨k.val, by omega⟩ := by
    let Alo : Polynomial R :=
      ∑ i : Fin (m + 1), Polynomial.monomial i.val (MvPolynomial.X ⟨i.val, by omega⟩)
    let Ahi : Polynomial R :=
      ∑ i : Fin (m + 1), Polynomial.monomial i.val (MvPolynomial.X ⟨m + 1 + i.val, by omega⟩)
    let Blo : Polynomial R :=
      ∑ j : Fin (m + 1), Polynomial.monomial j.val (MvPolynomial.X ⟨2 * m + 2 + j.val, by omega⟩)
    let Bhi : Polynomial R :=
      ∑ j : Fin (m + 1), Polynomial.monomial j.val (MvPolynomial.X ⟨3 * m + 3 + j.val, by omega⟩)
    have hA_split : (∑ i : Fin (2 * m + 2),
          Polynomial.monomial i.val (MvPolynomial.X ⟨i.val, by omega⟩ : R)) =
        Alo + Polynomial.X ^ (m + 1) * Ahi := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
      change (∑ i : Fin (2 * m + 2),
          Polynomial.monomial i.val (MvPolynomial.X ⟨i.val, by omega⟩ : R)).coeff d =
        (Alo + Polynomial.X ^ (m + 1) * Ahi).coeff d
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
        Polynomial.coeff_monomial, Finsupp.single_apply, Alo, Ahi]
      by_cases hd : d < 2 * m + 2
      · rw [Finset.sum_eq_single ⟨d, hd⟩]
        · by_cases hdm : d < m + 1
          · have hnot : ¬ m + 1 ≤ d := by omega
            simp only [hnot, ↓reduceIte, add_zero]
            rw [Finset.sum_eq_single ⟨d, hdm⟩]
            · simp
            · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hge : m + 1 ≤ d := by omega
            have h0 : (∑ x : Fin (m + 1), if x.val = d then
                (MvPolynomial.X ⟨x.val, by omega⟩ : R) else 0) = 0 :=
              Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]
            simp only [h0, zero_add, hge, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨d - (m + 1), by omega⟩]
            · simp [show m + 1 + (d - (m + 1)) = d by omega]
            · intro b _ hbd; simp [show b.val ≠ d - (m + 1) from fun he ↦ hbd (Fin.ext he)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have h0 : (∑ x : Fin (2 * m + 2), if x.val = d then
            (MvPolynomial.X ⟨x.val, by omega⟩ : R) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]
        have h1 : (∑ x : Fin (m + 1), if x.val = d then
            (MvPolynomial.X ⟨x.val, by omega⟩ : R) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]
        have h2 : (∑ x : Fin (m + 1), if x.val = d - (m + 1) then
            (MvPolynomial.X ⟨m + 1 + x.val, by omega⟩ : R) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d - (m + 1) by omega]
        rw [h0, h1, h2]; simp
    have hB_split : (∑ j : Fin (2 * m + 2),
          Polynomial.monomial j.val (MvPolynomial.X ⟨2 * m + 2 + j.val, by omega⟩ : R)) =
        Blo + Polynomial.X ^ (m + 1) * Bhi := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
      change (∑ j : Fin (2 * m + 2),
          Polynomial.monomial j.val (MvPolynomial.X ⟨2 * m + 2 + j.val, by omega⟩ : R)).coeff d =
        (Blo + Polynomial.X ^ (m + 1) * Bhi).coeff d
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
        Polynomial.coeff_monomial, Finsupp.single_apply, Blo, Bhi]
      by_cases hd : d < 2 * m + 2
      · rw [Finset.sum_eq_single ⟨d, hd⟩]
        · by_cases hdm : d < m + 1
          · have hnot : ¬ m + 1 ≤ d := by omega
            simp only [hnot, ↓reduceIte, add_zero]
            rw [Finset.sum_eq_single ⟨d, hdm⟩]
            · simp
            · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hge : m + 1 ≤ d := by omega
            have h0 : (∑ x : Fin (m + 1), if x.val = d then
                (MvPolynomial.X ⟨2 * m + 2 + x.val, by omega⟩ : R) else 0) = 0 :=
              Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]
            simp only [h0, zero_add, hge, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨d - (m + 1), by omega⟩]
            · simp [show 3 * m + 3 + (d - (m + 1)) = 2 * m + 2 + d by omega]
            · intro b _ hbd; simp [show b.val ≠ d - (m + 1) from fun he ↦ hbd (Fin.ext he)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have h0 : (∑ x : Fin (2 * m + 2), if x.val = d then
            (MvPolynomial.X ⟨2 * m + 2 + x.val, by omega⟩ : R) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]
        have h1 : (∑ x : Fin (m + 1), if x.val = d then
            (MvPolynomial.X ⟨2 * m + 2 + x.val, by omega⟩ : R) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]
        have h2 : (∑ x : Fin (m + 1), if x.val = d - (m + 1) then
            (MvPolynomial.X ⟨3 * m + 3 + x.val, by omega⟩ : R) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d - (m + 1) by omega]
        rw [h0, h1, h2]; simp
    have hcoeff00 (j : Fin (2 * m + 1)) : P00 j = (Alo * Blo).coeff j.val := by
      dsimp only [P00]; rw [polyMulTarget_eq_coeff_mul]
      refine congrArg (fun p : Polynomial R ↦ p.coeff j.val) (congrArg₂ (· * ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [inp00]; rw [ite_eq_left i.isLt]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [inp00]; rw [ite_eq_right (show ¬ m + 1 + i.val < m + 1 by omega)]
        congr 2; ext; dsimp; omega
    have hcoeff01 (j : Fin (2 * m + 1)) : P01 j = (Alo * Bhi).coeff j.val := by
      dsimp only [P01]; rw [polyMulTarget_eq_coeff_mul]
      refine congrArg (fun p : Polynomial R ↦ p.coeff j.val) (congrArg₂ (· * ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [inp01]; rw [ite_eq_left i.isLt]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [inp01]; rw [ite_eq_right (show ¬ m + 1 + i.val < m + 1 by omega)]
        congr 2; ext; dsimp; omega
    have hcoeff10 (j : Fin (2 * m + 1)) : P10 j = (Ahi * Blo).coeff j.val := by
      dsimp only [P10]; rw [polyMulTarget_eq_coeff_mul]
      refine congrArg (fun p : Polynomial R ↦ p.coeff j.val) (congrArg₂ (· * ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [inp10]; rw [ite_eq_left i.isLt]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [inp10]; rw [ite_eq_right (show ¬ m + 1 + i.val < m + 1 by omega)]
        congr 2; ext; dsimp; omega
    have hcoeff11 (j : Fin (2 * m + 1)) : P11 j = (Ahi * Bhi).coeff j.val := by
      dsimp only [P11]; rw [polyMulTarget_eq_coeff_mul]
      refine congrArg (fun p : Polynomial R ↦ p.coeff j.val) (congrArg₂ (· * ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [inp11]; rw [ite_eq_left i.isLt]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [inp11]; rw [ite_eq_right (show ¬ m + 1 + i.val < m + 1 by omega)]
        congr 2; ext; dsimp; omega
    have hdeg_le (P Q : Polynomial R) (hP : ∀ d > m, P.coeff d = 0) (hQ : ∀ d > m, Q.coeff d = 0)
        (d : ℕ) (hd : 2 * m < d) : (P * Q).coeff d = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hs := Finset.mem_antidiagonal.mp hp
      by_cases h1 : m < p.1
      · rw [hP p.1 h1, zero_mul]
      · rw [hQ p.2 (by omega), mul_zero]
    have hAlo_deg : ∀ d > m, Alo.coeff d = 0 := fun d hd ↦ by
      simp only [Alo, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.val ≠ d by omega]
    have hAhi_deg : ∀ d > m, Ahi.coeff d = 0 := fun d hd ↦ by
      simp only [Ahi, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.val ≠ d by omega]
    have hBlo_deg : ∀ d > m, Blo.coeff d = 0 := fun d hd ↦ by
      simp only [Blo, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.val ≠ d by omega]
    have hBhi_deg : ∀ d > m, Bhi.coeff d = 0 := fun d hd ↦ by
      simp only [Bhi, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.val ≠ d by omega]
    intro k
    rw [polyMulTarget_eq_coeff_mul, hA_split, hB_split]
    have hexpand : (Alo + Polynomial.X ^ (m + 1) * Ahi) * (Blo + Polynomial.X ^ (m + 1) * Bhi) =
        Alo * Blo + Polynomial.X ^ (m + 1) * (Alo * Bhi + Ahi * Blo) +
          Polynomial.X ^ (2 * m + 2) * (Ahi * Bhi) := by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add]; ring
    rw [hexpand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', target]
    by_cases h1 : k.val ≤ m
    · have ha : ¬ m + 1 ≤ k.val := by omega
      have hb : ¬ 2 * m + 2 ≤ k.val := by omega
      simp [h1, ha, hb, hcoeff00]
    · by_cases h2 : k.val ≤ 2 * m
      · have ha : m + 1 ≤ k.val := by omega
        have hb : ¬ 2 * m + 2 ≤ k.val := by omega
        simp [h1, h2, ha, hb, hcoeff00, hcoeff01, hcoeff10]
      · by_cases h3 : k.val = 2 * m + 1
        · have ha : m + 1 ≤ k.val := by omega
          have hb : ¬ 2 * m + 2 ≤ k.val := by omega
          have h0 : (Alo * Blo).coeff k.val = 0 := hdeg_le _ _ hAlo_deg hBlo_deg _ (by omega)
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, h0, ite_eq_left ha,
            ite_eq_right hb, zero_add, add_zero, hcoeff01, hcoeff10]
          rw [show k.val - (m + 1) = m by omega]
        · by_cases h4 : k.val ≤ 3 * m + 1
          · have ha : m + 1 ≤ k.val := by omega
            have hb : 2 * m + 2 ≤ k.val := by omega
            have h0 : (Alo * Blo).coeff k.val = 0 := hdeg_le _ _ hAlo_deg hBlo_deg _ (by omega)
            simp [h1, h2, h3, h4, ha, hb, h0, hcoeff01, hcoeff10, hcoeff11]
          · have ha : m + 1 ≤ k.val := by omega
            have hb : 2 * m + 2 ≤ k.val := by omega
            have h0 : (Alo * Blo).coeff k.val = 0 := hdeg_le _ _ hAlo_deg hBlo_deg _ (by omega)
            have h01 : (Alo * Bhi).coeff (k.val - (m + 1)) = 0 :=
              hdeg_le _ _ hAlo_deg hBhi_deg _ (by omega)
            have h10 : (Ahi * Blo).coeff (k.val - (m + 1)) = 0 :=
              hdeg_le _ _ hAhi_deg hBlo_deg _ (by omega)
            simp [h1, h2, h3, h4, ha, hb, h0, h01, h10, hcoeff11]
  let out : Fin (2 * (2 * m + 1) + 1) → R := fun k ↦ target ⟨k.val, by omega⟩
  obtain ⟨cBig, hcBig_sz, hcBig_poly⟩ := hL₅.toCircuit out (fun k ↦ hm₅ ⟨k.val, by omega⟩)
  have hcomp : cBig.Computes (arithInterpretation F) (polyMulTarget F (2 * m + 1)) := by
    intro ab
    funext k
    have hp := hcBig_poly k
    simp only [MvPolynomial.rename_id, AlgHom.id_apply] at hp
    have hev := cBig.eval_arithInterpretationWith_mvPolynomial id ab k
    change MvPolynomial.eval ab (cBig.polynomial k) = cBig.eval (arithInterpretation F) ab k at hev
    rw [← hev, hp]
    dsimp only [out]
    rw [htarget_eq ⟨k.val, by omega⟩]
    simp only [polyMulTarget_eq_sum, map_sum, map_mul, MvPolynomial.eval_X]
  have hsz_le : cBig.size ≤ 6 * polyMulComplexity F m := by
    have hL₀_len : L₀.length = N := by simp [L₀]
    have h2m : 2 * m + 1 ≤ polyMulComplexity F m := two_mul_add_one_le_polyMulComplexity F m
    have hmin : min (4 * m + 3) (3 * m + 2) - min (4 * m + 3) (m + 1) = 2 * m + 1 := by omega
    rw [hmin] at hl₅
    omega
  exact (Nat.sInf_le (s := {s | ∃ c : Circuit (arithSignature F) (2 * (2 * m + 1 + 1))
      (2 * (2 * m + 1) + 1), c.Computes (arithInterpretation F) (polyMulTarget F (2 * m + 1)) ∧
      c.size = s}) ⟨cBig, hcomp, rfl⟩).trans hsz_le

/-- Doubling bound for polynomial multiplication over a characteristic-zero field:
`polyMulComplexity F (2 * m) ≤ 7 * polyMulComplexity F m`. -/
theorem polyMulComplexity_two_mul (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    polyMulComplexity F (2 * m) ≤ 7 * polyMulComplexity F m := by
  have h1 := polyMulComplexity_le_add_one F (show 2 * m ≤ 2 * m + 1 by omega)
  have h2 := polyMulComplexity_two_mul_add_one F m
  have h3 := one_le_polyMulComplexity F m
  omega

end PaperLib.Computability
