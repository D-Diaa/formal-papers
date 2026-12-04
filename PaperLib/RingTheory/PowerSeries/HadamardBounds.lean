/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# P-Recursive Sequences and Quantitative Hadamard Product Bounds

This module defines polynomially recursive (`Sequence.IsPRecursive`) sequences over a field `k`,
bridges them to D-finite formal power series (`PowerSeries.isDFinite_iff_pRecursive_seq`), and
proves explicit order and polynomial-coefficient degree bounds for the Hadamard (termwise) product
of two P-recursive sequences (`Sequence.IsPRecursive.mul_bounds`).

## Main declarations

* `Sequence.IsPRecursive`, `Sequence.isPRecursive_def`, `Sequence.isPRecursive_iff`:
  polynomially recursive sequences over a field `k`.
* `PowerSeries.isDFinite_iff_pRecursive_seq`: equivalence between D-finiteness of a formal power
  series in `k⟦X⟧` and polynomial recursiveness of its coefficient sequence.
* `Sequence.IsPRecursive.mul_bounds`: if `a, b : ℕ → k` satisfy polynomial recurrences of
  positive orders `r₁, r₂ ≥ 1` and coefficient degrees at most `d₁, d₂` with nonzero leading
  coefficients, then `n ↦ a n * b n` satisfies a polynomial recurrence of order `r ≤ r₁ * r₂` with
  nonzero leading coefficient and coefficient degrees at most `2 * max d₁ d₂ * r₁ ^ 2 * r₂ ^ 2`.

## References

* M. Kauers and P. Paule, *The Concrete Tetrahedron*, Texts & Monographs in Symbolic Computation,
  Springer, 2011, Section 7.2, p. 149.
* M. Kauers, *Bounds for D-finite closure properties*, Proceedings of ISSAC 2014, ACM, 2014,
  Theorem 8.
-/

public section

open Polynomial

/-! ### Part 1: P-recursive sequences -/

namespace Sequence

variable (k : Type*) [Field k]

/-- A sequence `a : ℕ → k` is *P-recursive* (or *polynomially recursive*) over `k` if there exist
an order `r : ℕ` and polynomial coefficients `q₀, …, qᵣ ∈ k[X]` with `qᵣ ≠ 0` such that
`∑ i ≤ r, qᵢ(n) a_{n + i} = 0` for all `n : ℕ`. -/
def IsPRecursive (a : ℕ → k) : Prop :=
  ∃ (r : ℕ) (q : Fin (r + 1) → k[X]), q (Fin.last r) ≠ 0 ∧
    ∀ n : ℕ, ∑ i, (q i).eval (n : k) • a (n + i) = 0

/-- Definitional unfolding lemma for `Sequence.IsPRecursive`. -/
theorem isPRecursive_def {a : ℕ → k} :
    IsPRecursive k a ↔ ∃ (r : ℕ) (q : Fin (r + 1) → k[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (q i).eval (n : k) • a (n + i) = 0 :=
  Iff.rfl

/-- Characterization of `Sequence.IsPRecursive` using multiplication in `k`. -/
theorem isPRecursive_iff {a : ℕ → k} :
    IsPRecursive k a ↔ ∃ (r : ℕ) (q : Fin (r + 1) → k[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (q i).eval (n : k) * a (n + i) = 0 :=
  Iff.rfl

end Sequence

namespace PowerSeries

open scoped PowerSeries

/-- A formal power series over `k` is D-finite if and only if its sequence of coefficients is
P-recursive over `k`. -/
theorem isDFinite_iff_pRecursive_seq {k : Type*} [Field k] {f : k⟦X⟧} :
    IsDFinite k f ↔ Sequence.IsPRecursive k (fun n ↦ coeff n f) :=
  isDFinite_iff_pRecursive

end PowerSeries

/-! ### Part 2: Quantitative Hadamard product degree and order bounds -/

namespace Sequence

section Hadamard

variable {k : Type*} [Field k]

private noncomputable def shiftLeadProd (P : k[X]) (r u : ℕ) : k[X] :=
  ∏ t ∈ Finset.range (u + 1 - r), P.comp (Polynomial.X + Polynomial.C (t : k))

private noncomputable def shiftLeadInterval (P : k[X]) (r s u : ℕ) : k[X] :=
  ∏ t ∈ Finset.Ico (s + 1 - r) (u + 1 - r), P.comp (Polynomial.X + Polynomial.C (t : k))

private theorem shiftLeadProd_ne_zero {P : k[X]} (hP : P ≠ 0) (r u : ℕ) :
    shiftLeadProd P r u ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun t _ h0 ↦ ?_
  rcases Polynomial.comp_eq_zero_iff.mp h0 with rfl | ⟨_, hq⟩
  · exact hP rfl
  · have hdeg : (Polynomial.X + Polynomial.C (t : k)).natDegree = 1 := by
      rw [add_comm, Polynomial.natDegree_C_add, Polynomial.natDegree_X]
    rw [hq, Polynomial.natDegree_C] at hdeg
    exact absurd hdeg.symm one_ne_zero

private theorem shiftLeadProd_natDegree {P : k[X]} {d : ℕ} (hP : P.natDegree ≤ d) (r u : ℕ) :
    (shiftLeadProd P r u).natDegree ≤ (u + 1 - r) * d := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ t ∈ Finset.range (u + 1 - r), (P.comp (Polynomial.X + Polynomial.C (t : k))).natDegree
      ≤ ∑ _t ∈ Finset.range (u + 1 - r), d := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [Polynomial.natDegree_comp, add_comm, Polynomial.natDegree_C_add, Polynomial.natDegree_X,
          mul_one]
        exact hP
    _ = (u + 1 - r) * d := by simp

private theorem shiftLeadInterval_natDegree {P : k[X]} {d : ℕ} (hP : P.natDegree ≤ d)
    (r s u : ℕ) :
    (shiftLeadInterval P r s u).natDegree ≤ ((u + 1 - r) - (s + 1 - r)) * d := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ t ∈ Finset.Ico (s + 1 - r) (u + 1 - r),
          (P.comp (Polynomial.X + Polynomial.C (t : k))).natDegree
      ≤ ∑ _t ∈ Finset.Ico (s + 1 - r) (u + 1 - r), d := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [Polynomial.natDegree_comp, add_comm, Polynomial.natDegree_C_add, Polynomial.natDegree_X,
          mul_one]
        exact hP
    _ = ((u + 1 - r) - (s + 1 - r)) * d := by simp

private theorem shiftLeadProd_eq_mul_interval (P : k[X]) (r : ℕ) {s u : ℕ} (hsu : s ≤ u) :
    shiftLeadProd P r u = shiftLeadProd P r s * shiftLeadInterval P r s u := by
  have hle : s + 1 - r ≤ u + 1 - r := by omega
  simpa [shiftLeadProd, shiftLeadInterval] using
    (Finset.prod_range_mul_prod_Ico (fun t ↦ P.comp (Polynomial.X + Polynomial.C (t : k))) hle).symm

private theorem shiftLeadProd_succ_of_ge (P : k[X]) {r u : ℕ} (hr : 1 ≤ r) (hu : r ≤ u) :
    shiftLeadProd P r u =
      shiftLeadProd P r (u - 1) * P.comp (Polynomial.X + Polynomial.C ((u - r : ℕ) : k)) := by
  have h1 : u + 1 - r = (u - r) + 1 := by omega
  have h2 : (u - 1) + 1 - r = u - r := by omega
  rw [shiftLeadProd, shiftLeadProd, h1, h2, Finset.prod_range_succ]

private theorem exists_shift_reduction {a : ℕ → k} {r d : ℕ} (hr : 1 ≤ r)
    {q : Fin (r + 1) → k[X]} (hq_deg : ∀ i, (q i).natDegree ≤ d)
    (hq_rec : ∀ n : ℕ, ∑ i, (q i).eval (n : k) * a (n + i) = 0) (u : ℕ) :
    ∃ P : Fin r → k[X],
      (∀ i, (P i).natDegree ≤ (u + 1 - r) * d) ∧
      ∀ n : ℕ, (shiftLeadProd (q (Fin.last r)) r u).eval (n : k) * a (n + u) =
        ∑ i : Fin r, (P i).eval (n : k) * a (n + i) := by
  classical
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu : u < r
    · refine ⟨fun i ↦ if (i : ℕ) = u then 1 else 0,
        fun i ↦ by dsimp only; split_ifs <;> simp, fun (n : ℕ) ↦ ?_⟩
      have hprod : shiftLeadProd (q (Fin.last r)) r u = 1 := by
        simp [shiftLeadProd, show u + 1 - r = 0 by omega]
      rw [hprod, Polynomial.eval_one, one_mul,
        Finset.sum_eq_single ⟨u, hu⟩ (fun i _ hi ↦ by
          simp [show (i : ℕ) ≠ u from fun h ↦ hi (Fin.ext h)]) (by simp)]
      simp
    · push Not at hu
      set m := u - r
      have hmu : m + r = u := by omega
      obtain ⟨Psub, hPsub_deg, hPsub_eq⟩ : ∃ Psub : Fin r → Fin r → k[X],
          (∀ j i, (Psub j i).natDegree ≤ ((u - 1) + 1 - r) * d) ∧
          (∀ j : Fin r, ∀ n : ℕ,
            (shiftLeadProd (q (Fin.last r)) r (u - 1)).eval (n : k) * a (n + (m + j)) =
              ∑ i : Fin r, (Psub j i).eval (n : k) * a (n + i)) := by
        have hex : ∀ j : Fin r, ∃ Pj : Fin r → k[X],
            (∀ i, (Pj i).natDegree ≤ ((u - 1) + 1 - r) * d) ∧
            ∀ n : ℕ, (shiftLeadProd (q (Fin.last r)) r (u - 1)).eval (n : k) * a (n + (m + j)) =
              ∑ i : Fin r, (Pj i).eval (n : k) * a (n + i) := by
          intro j
          have hlt : m + (j : ℕ) < u := by have := j.isLt; omega
          have hle : m + (j : ℕ) ≤ u - 1 := by omega
          obtain ⟨Pj, hPj_deg, hPj_eq⟩ := ih (m + j) hlt
          refine ⟨fun i ↦ shiftLeadInterval (q (Fin.last r)) r (m + j) (u - 1) * Pj i,
            fun i ↦ ?_, fun (n : ℕ) ↦ ?_⟩
          · dsimp only
            refine Polynomial.natDegree_mul_le.trans ?_
            have h1 := shiftLeadInterval_natDegree (hq_deg (Fin.last r)) r (m + j) (u - 1)
            have h2 := hPj_deg i
            have := j.isLt
            have hsub : (((u - 1) + 1 - r) - (m + (j : ℕ) + 1 - r)) * d +
                (m + (j : ℕ) + 1 - r) * d = ((u - 1) + 1 - r) * d := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            omega
          · dsimp only
            rw [shiftLeadProd_eq_mul_interval (q (Fin.last r)) r hle, Polynomial.eval_mul,
              mul_right_comm, hPj_eq n, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Polynomial.eval_mul]
            ring
        choose Psub hPsub_deg hPsub_eq using hex
        exact ⟨Psub, hPsub_deg, hPsub_eq⟩
      let Qshift : Fin r → k[X] := fun j ↦
        (q j.castSucc).comp (Polynomial.X + Polynomial.C (m : k))
      have hQshift_deg : ∀ j, (Qshift j).natDegree ≤ d := fun j ↦ by
        rw [Polynomial.natDegree_comp, add_comm, Polynomial.natDegree_C_add, Polynomial.natDegree_X,
          mul_one]
        exact hq_deg j.castSucc
      refine ⟨fun i ↦ -∑ j : Fin r, Qshift j * Psub j i, fun i ↦ ?_, fun (n : ℕ) ↦ ?_⟩
      · dsimp only
        rw [Polynomial.natDegree_neg]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        have hd1 := hQshift_deg j
        have hd2 := hPsub_deg j i
        have hsub : d + ((u - 1) + 1 - r) * d = (u + 1 - r) * d := by
          conv_lhs => lhs; rw [← one_mul d]
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      · dsimp only
        rw [shiftLeadProd_succ_of_ge (q (Fin.last r)) hr hu, Polynomial.eval_mul, mul_assoc]
        have hstep : ((q (Fin.last r)).comp (Polynomial.X + Polynomial.C (m : k))).eval (n : k) *
            a (n + u) =
            -∑ j : Fin r, (Qshift j).eval (n : k) * a (n + (m + j)) := by
          have hrec := hq_rec (n + m)
          rw [Fin.sum_univ_castSucc] at hrec
          have hlast_eq : (q (Fin.last r)).eval ((n + m : ℕ) : k) * a (n + m + r) =
              -∑ j : Fin r, (q j.castSucc).eval ((n + m : ℕ) : k) * a (n + m + j) :=
            eq_neg_of_add_eq_zero_right hrec
          have hidx : n + m + r = n + u := by omega
          rw [hidx] at hlast_eq
          convert hlast_eq using 2
          · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C, Nat.cast_add]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Qshift, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C, Nat.cast_add, add_assoc]
        rw [hstep, mul_neg, Finset.mul_sum]
        have hrearr : ∑ j : Fin r, (shiftLeadProd (q (Fin.last r)) r (u - 1)).eval (n : k) *
            ((Qshift j).eval (n : k) * a (n + (m + j))) =
            ∑ i : Fin r, ∑ j : Fin r,
              ((Qshift j).eval (n : k) * (Psub j i).eval (n : k)) * a (n + i) := by
          calc _ = ∑ j : Fin r, (Qshift j).eval (n : k) *
                ((shiftLeadProd (q (Fin.last r)) r (u - 1)).eval (n : k) * a (n + (m + j))) := by
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ∑ j : Fin r, ∑ i : Fin r,
                  ((Qshift j).eval (n : k) * (Psub j i).eval (n : k)) * a (n + i) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hPsub_eq j n, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = _ := Finset.sum_comm
        rw [hrearr]
        simp only [Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul, neg_mul,
          Finset.sum_mul, Finset.sum_neg_distrib]

private theorem exists_matrix_minor_relation {K : Type*} [Field K] {α : Type*} [Fintype α]
    [Nonempty α] {R : ℕ} (hR : Fintype.card α = R) (w : Fin (R + 1) → α → K)
    (hw0 : w 0 ≠ 0) :
    ∃ (r : ℕ) (c : Fin (r + 1) → α → K) (hrR : r ≤ R),
      1 ≤ r ∧
      c (Fin.last r) (Classical.arbitrary α) ≠ 0 ∧
      (∀ (l : Fin (r + 1)) (β : α), c l β = c l (Classical.arbitrary α)) ∧
      (∃ (σ : Fin r ↪ α) (N : Fin (r + 1) → Matrix (Fin r) (Fin r) K),
        ∀ l : Fin (r + 1),
          c l (Classical.arbitrary α) = (-1 : K) ^ (r + (l : ℕ)) * (N l).det ∧
          ∀ a b : Fin r, N l a b = w ⟨(l.succAbove b : ℕ), by omega⟩ (σ a)) ∧
      ∀ β : α, ∑ l : Fin (r + 1), c l (Classical.arbitrary α) * w ⟨l, by omega⟩ β = 0 := by
  classical
  have hnot_li : ¬ LinearIndependent K w := by
    intro hli
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    simp [Fintype.card_fin, hR] at hcard
  have hex_dep : ∃ s : ℕ, ∃ hs : s ≤ R,
      ¬ LinearIndependent K (fun i : Fin (s + 1) ↦ w ⟨i, by have := i.isLt; omega⟩) :=
    ⟨R, le_rfl, by convert hnot_li using 2⟩
  obtain ⟨r, ⟨hrR, hr_not_li⟩, hr_min⟩ : ∃ r : ℕ, (∃ hrR : r ≤ R,
      ¬ LinearIndependent K (fun i : Fin (r + 1) ↦ w ⟨i, by have := i.isLt; omega⟩)) ∧
      ∀ s < r, ∀ hs : s ≤ R,
        LinearIndependent K (fun i : Fin (s + 1) ↦ w ⟨i, by have := i.isLt; omega⟩) := by
    refine ⟨Nat.find hex_dep, Nat.find_spec hex_dep, fun s hs hle ↦ ?_⟩
    have hnot := Nat.find_min hex_dep hs
    push Not at hnot
    exact hnot hle
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    subst hr0'
    apply hr_not_li
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    rcases i with ⟨_ | _, hi⟩
    · rw [Fin.sum_univ_one] at hg
      exact (smul_eq_zero.mp hg).resolve_right hw0
    · omega
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
  have hr_li : LinearIndependent K (fun i : Fin (r' + 1) ↦ w ⟨i, by have := i.isLt; omega⟩) :=
    hr_min r' (Nat.lt_succ_self r') (by omega)
  obtain ⟨σ, hσ⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hr_li
  let M : α → Matrix (Fin (r' + 1 + 1)) (Fin (r' + 1 + 1)) K := fun β ↦
    Matrix.of fun i l ↦ Fin.lastCases (w ⟨l, by have := l.isLt; omega⟩ β)
      (fun i' ↦ w ⟨l, by have := l.isLt; omega⟩ (σ i')) i
  let c : Fin (r' + 1 + 1) → α → K := fun l β ↦
    (-1 : K) ^ (r' + 1 + (l : ℕ)) * ((M β).submatrix (Fin.last (r' + 1)).succAbove l.succAbove).det
  have hsub_indep : ∀ (l : Fin (r' + 1 + 1)) (β : α),
      (M β).submatrix (Fin.last (r' + 1)).succAbove l.succAbove =
        Matrix.of fun a b : Fin (r' + 1) ↦
          w ⟨(l.succAbove b : ℕ), by have := (l.succAbove b).isLt; omega⟩ (σ a) := by
    intro l β
    ext a b
    simp [M, Fin.succAbove_last]
  refine ⟨r' + 1, c, hrR, hr1, ?_, ?_, ?_, ?_⟩
  · have hlast_mat : Matrix.transpose ((M (Classical.arbitrary α)).submatrix
        (Fin.last (r' + 1)).succAbove (Fin.last (r' + 1)).succAbove) =
        Matrix.submatrix (fun i : Fin (r' + 1) ↦ w ⟨i, by have := i.isLt; omega⟩) id σ := by
      rw [hsub_indep]
      ext a b
      simp [Matrix.submatrix, Fin.succAbove_last]
    simp only [c, Fin.val_last, mul_ne_zero_iff]
    refine ⟨pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), ?_⟩
    rw [← Matrix.det_transpose, hlast_mat]
    exact hσ
  · intro l β
    simp only [c, hsub_indep]
  · refine ⟨σ, fun l ↦ Matrix.of fun a b : Fin (r' + 1) ↦
        w ⟨(l.succAbove b : ℕ), by have := (l.succAbove b).isLt; omega⟩ (σ a), ?_⟩
    intro l
    refine ⟨?_, fun a b ↦ rfl⟩
    simp only [c, hsub_indep]
  · intro β
    have hM_not_li : ¬ LinearIndependent K (Matrix.transpose (M β)) := by
      intro hli
      apply hr_not_li
      refine Fintype.linearIndependent_iff.mpr fun g hg l ↦ ?_
      have hrow : ∑ j : Fin (r' + 1 + 1), g j • Matrix.transpose (M β) j = 0 := by
        ext i
        induction i using Fin.lastCases with
        | last =>
          have h1 := congrFun hg β
          simpa [M, Function.swap] using h1
        | cast i' =>
          have h1 := congrFun hg (σ i')
          simpa [M, Function.swap] using h1
      exact Fintype.linearIndependent_iff.mp hli g hrow l
    have hM_det : (M β).det = 0 := by
      rw [← Matrix.det_transpose]
      by_contra hne
      apply hM_not_li
      refine Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr
        ⟨Function.Embedding.refl _, ?_⟩
      convert hne
      ext a b
      rfl
    have hlap := Matrix.det_succ_row (M β) (Fin.last (r' + 1))
    rw [hM_det] at hlap
    have hlap' : ∑ j : Fin (r' + 1 + 1), c j β * w ⟨j, by have := j.isLt; omega⟩ β = 0 := by
      rw [hlap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c, M]
      simp only [Matrix.of_apply, Fin.lastCases_last, Fin.succAbove_last, Fin.val_last]
      ring
    have hc_eq : ∀ j : Fin (r' + 1 + 1), c j β = c j (Classical.arbitrary α) := fun j ↦ by
      simp only [c, hsub_indep]
    simpa [hc_eq] using hlap'

/-- **Quantitative Hadamard product bound.** If `a, b : ℕ → k` satisfy polynomial recurrences of
positive orders `r₁, r₂ ≥ 1` and polynomial degrees at most `d₁, d₂` with nonzero leading
coefficients, then their Hadamard product `n ↦ a n * b n` satisfies a polynomial recurrence of order
`r ≤ r₁ * r₂` with nonzero leading coefficient and polynomial coefficient degrees at most
`2 * max d₁ d₂ * r₁ ^ 2 * r₂ ^ 2`. -/
theorem IsPRecursive.mul_bounds
    {a b : ℕ → k} {r₁ r₂ d₁ d₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {q₁ : Fin (r₁ + 1) → k[X]} {q₂ : Fin (r₂ + 1) → k[X]}
    (hq₁_last : q₁ (Fin.last r₁) ≠ 0) (hq₁_deg : ∀ i, (q₁ i).natDegree ≤ d₁)
    (hq₁_rec : ∀ n : ℕ, ∑ i, (q₁ i).eval (n : k) * a (n + i) = 0)
    (hq₂_last : q₂ (Fin.last r₂) ≠ 0) (hq₂_deg : ∀ j, (q₂ j).natDegree ≤ d₂)
    (hq₂_rec : ∀ n : ℕ, ∑ j, (q₂ j).eval (n : k) * b (n + j) = 0) :
    ∃ (r : ℕ) (q : Fin (r + 1) → k[X]),
      r ≤ r₁ * r₂ ∧ q (Fin.last r) ≠ 0 ∧
      (∀ l, (q l).natDegree ≤ 2 * max d₁ d₂ * r₁ ^ 2 * r₂ ^ 2) ∧
      ∀ n : ℕ, ∑ l, (q l).eval (n : k) * (a (n + l) * b (n + l)) = 0 := by
  classical
  set R := r₁ * r₂
  have hR1 : 1 ≤ R := Nat.mul_pos hr₁ hr₂
  have hr₁_le_R : r₁ ≤ R := Nat.le_mul_of_pos_right r₁ hr₂
  have hr₂_le_R : r₂ ≤ R := Nat.le_mul_of_pos_left r₂ hr₁
  choose P₁ hP₁_deg hP₁_eq using exists_shift_reduction hr₁ hq₁_deg hq₁_rec
  choose P₂ hP₂_deg hP₂_eq using exists_shift_reduction hr₂ hq₂_deg hq₂_rec
  let D₁ := shiftLeadProd (q₁ (Fin.last r₁)) r₁ R
  let D₂ := shiftLeadProd (q₂ (Fin.last r₂)) r₂ R
  let D : k[X] := D₁ * D₂
  have hD_ne : D ≠ 0 := mul_ne_zero (shiftLeadProd_ne_zero hq₁_last r₁ R)
    (shiftLeadProd_ne_zero hq₂_last r₂ R)
  let V : Fin (R + 1) → (Fin r₁ × Fin r₂) → k[X] := fun u β ↦
    if (u : ℕ) = 0 then
      (if β = (⟨0, hr₁⟩, ⟨0, hr₂⟩) then 1 else 0)
    else
      (shiftLeadInterval (q₁ (Fin.last r₁)) r₁ u R * P₁ u β.1) *
        (shiftLeadInterval (q₂ (Fin.last r₂)) r₂ u R * P₂ u β.2)
  have hV_deg_bound : ∀ (u : Fin (R + 1)) (β : Fin r₁ × Fin r₂),
      (V u β).natDegree ≤ (R + 1 - r₁) * d₁ + (R + 1 - r₂) * d₂ := by
    intro u β
    dsimp only [V]
    split_ifs with hu0 hβ
    · simp
    · simp
    · have hu_le : (u : ℕ) ≤ R := Nat.lt_succ_iff.mp u.isLt
      have hd1 : (shiftLeadInterval (q₁ (Fin.last r₁)) r₁ u R * P₁ u β.1).natDegree ≤
          (R + 1 - r₁) * d₁ :=
        Polynomial.natDegree_mul_le.trans (by
          have h1 := shiftLeadInterval_natDegree (hq₁_deg (Fin.last r₁)) r₁ u R
          have h2 := hP₁_deg u β.1
          have hsub : ((R + 1 - r₁) - ((u : ℕ) + 1 - r₁)) * d₁ + ((u : ℕ) + 1 - r₁) * d₁ =
              (R + 1 - r₁) * d₁ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega)
      have hd2 : (shiftLeadInterval (q₂ (Fin.last r₂)) r₂ u R * P₂ u β.2).natDegree ≤
          (R + 1 - r₂) * d₂ :=
        Polynomial.natDegree_mul_le.trans (by
          have h1 := shiftLeadInterval_natDegree (hq₂_deg (Fin.last r₂)) r₂ u R
          have h2 := hP₂_deg u β.2
          have hsub : ((R + 1 - r₂) - ((u : ℕ) + 1 - r₂)) * d₂ + ((u : ℕ) + 1 - r₂) * d₂ =
              (R + 1 - r₂) * d₂ := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega)
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd1 hd2)
  have hD_deg_bound : D.natDegree ≤ (R + 1 - r₁) * d₁ + (R + 1 - r₂) * d₂ :=
    Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (shiftLeadProd_natDegree (hq₁_deg (Fin.last r₁)) r₁ R)
        (shiftLeadProd_natDegree (hq₂_deg (Fin.last r₂)) r₂ R))
  have hV_eval : ∀ (u : Fin (R + 1)) (n : ℕ),
      (if (u : ℕ) = 0 then (1 : k) else D.eval (n : k)) * (a (n + u) * b (n + u)) =
        ∑ β : Fin r₁ × Fin r₂, (V u β).eval (n : k) * (a (n + β.1) * b (n + β.2)) := by
    intro u n
    dsimp only [V]
    split_ifs with hu0
    · rw [hu0, add_zero, one_mul, Finset.sum_eq_single (⟨0, hr₁⟩, ⟨0, hr₂⟩)
        (fun β _ hβ ↦ by simp [hβ]) (by simp)]
      simp
    · have hu_le : (u : ℕ) ≤ R := Nat.lt_succ_iff.mp u.isLt
      have hD₁_eq : D₁ = shiftLeadProd (q₁ (Fin.last r₁)) r₁ u *
          shiftLeadInterval (q₁ (Fin.last r₁)) r₁ u R :=
        shiftLeadProd_eq_mul_interval (q₁ (Fin.last r₁)) r₁ hu_le
      have hD₂_eq : D₂ = shiftLeadProd (q₂ (Fin.last r₂)) r₂ u *
          shiftLeadInterval (q₂ (Fin.last r₂)) r₂ u R :=
        shiftLeadProd_eq_mul_interval (q₂ (Fin.last r₂)) r₂ hu_le
      calc D.eval (n : k) * (a (n + u) * b (n + u))
          = ((shiftLeadInterval (q₁ (Fin.last r₁)) r₁ u R).eval (n : k) *
              ((shiftLeadProd (q₁ (Fin.last r₁)) r₁ u).eval (n : k) * a (n + u))) *
            ((shiftLeadInterval (q₂ (Fin.last r₂)) r₂ u R).eval (n : k) *
              ((shiftLeadProd (q₂ (Fin.last r₂)) r₂ u).eval (n : k) * b (n + u))) := by
            simp only [D, hD₁_eq, hD₂_eq, Polynomial.eval_mul]
            ring
        _ = (∑ i : Fin r₁, ((shiftLeadInterval (q₁ (Fin.last r₁)) r₁ u R * P₁ u i).eval (n : k)) *
              a (n + i)) *
            (∑ j : Fin r₂, ((shiftLeadInterval (q₂ (Fin.last r₂)) r₂ u R * P₂ u j).eval (n : k)) *
              b (n + j)) := by
            rw [hP₁_eq u n, hP₂_eq u n, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by
              simp only [Polynomial.eval_mul, mul_assoc]
        _ = ∑ β : Fin r₁ × Fin r₂,
              ((shiftLeadInterval (q₁ (Fin.last r₁)) r₁ u R * P₁ u β.1) *
                (shiftLeadInterval (q₂ (Fin.last r₂)) r₂ u R * P₂ u β.2)).eval (n : k) *
                (a (n + β.1) * b (n + β.2)) := by
            rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Polynomial.eval_mul]
            ring
  let ι : k[X] →+* RatFunc k := algebraMap k[X] (RatFunc k)
  have hinj : Function.Injective ι := IsFractionRing.injective k[X] (RatFunc k)
  let w : Fin (R + 1) → (Fin r₁ × Fin r₂) → RatFunc k := fun u β ↦ ι (V u β)
  have hw0 : w 0 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (⟨0, hr₁⟩, ⟨0, hr₂⟩)
    simp [w, V] at h1
  have hcard : Fintype.card (Fin r₁ × Fin r₂) = R := by simp [R]
  have : Nonempty (Fin r₁ × Fin r₂) := ⟨(⟨0, hr₁⟩, ⟨0, hr₂⟩)⟩
  obtain ⟨r, c, hrR, hr1_r, hc_last, hc_const, ⟨τ, N, hN_spec⟩, hc_rel⟩ :=
    exists_matrix_minor_relation hcard w hw0
  let β₀ : Fin r₁ × Fin r₂ := (⟨0, hr₁⟩, ⟨0, hr₂⟩)
  let Npoly : Fin (r + 1) → Matrix (Fin r) (Fin r) k[X] := fun l ↦
    Matrix.of fun a b ↦ V ⟨(l.succAbove b : ℕ), by omega⟩ (τ a)
  have hNpoly_map : ∀ l, (Npoly l).map ι = N l := fun l ↦ by
    ext a b
    exact ((hN_spec l).2 a b).symm
  let Mpoly : Fin (r + 1) → k[X] := fun l ↦
    (-1 : k[X]) ^ (r + (l : ℕ)) * (Npoly l).det
  have hMpoly_map : ∀ l, ι (Mpoly l) = c l β₀ := fun l ↦
    calc ι (Mpoly l)
        = (-1 : RatFunc k) ^ (r + (l : ℕ)) * ((Npoly l).map ι).det := by
          simp [Mpoly, RingHom.map_det]
      _ = (-1 : RatFunc k) ^ (r + (l : ℕ)) * (N l).det := by rw [hNpoly_map]
      _ = c l (Classical.arbitrary _) := ((hN_spec l).1).symm
      _ = c l β₀ := (hc_const l β₀).symm
  let q : Fin (r + 1) → k[X] := fun l ↦
    if (l : ℕ) = 0 then Mpoly l else D * Mpoly l
  have hMpoly_last_ne : Mpoly (Fin.last r) ≠ 0 := by
    intro h0
    have hc0 : c (Fin.last r) β₀ = 0 := by rw [← hMpoly_map, h0, map_zero]
    rw [hc_const] at hc0
    exact hc_last hc0
  have hdeg_step : ∀ (u : Fin (R + 1)) (β : Fin r₁ × Fin r₂),
      (V u β).natDegree ≤ 2 * R * max d₁ d₂ := by
    intro u β
    have hsum_le : (R + 1 - r₁) + (R + 1 - r₂) ≤ 2 * R := by omega
    refine (hV_deg_bound u β).trans ?_
    calc (R + 1 - r₁) * d₁ + (R + 1 - r₂) * d₂
        ≤ (R + 1 - r₁) * max d₁ d₂ + (R + 1 - r₂) * max d₁ d₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
            (Nat.mul_le_mul_left _ (le_max_right _ _))
      _ = ((R + 1 - r₁) + (R + 1 - r₂)) * max d₁ d₂ := (Nat.add_mul _ _ _).symm
      _ ≤ 2 * R * max d₁ d₂ := Nat.mul_le_mul_right _ hsum_le
  have hD_deg_step : D.natDegree ≤ 2 * R * max d₁ d₂ := by
    have hsum_le : (R + 1 - r₁) + (R + 1 - r₂) ≤ 2 * R := by omega
    refine hD_deg_bound.trans ?_
    calc (R + 1 - r₁) * d₁ + (R + 1 - r₂) * d₂
        ≤ (R + 1 - r₁) * max d₁ d₂ + (R + 1 - r₂) * max d₁ d₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
            (Nat.mul_le_mul_left _ (le_max_right _ _))
      _ = ((R + 1 - r₁) + (R + 1 - r₂)) * max d₁ d₂ := (Nat.add_mul _ _ _).symm
      _ ≤ 2 * R * max d₁ d₂ := Nat.mul_le_mul_right _ hsum_le
  refine ⟨r, q, hrR, ?_, ?_, ?_⟩
  · have hlast_ne0 : (Fin.last r : ℕ) ≠ 0 := by simp; omega
    dsimp only [q]
    rw [ite_eq_right hlast_ne0]
    exact mul_ne_zero hD_ne hMpoly_last_ne
  · intro l
    set S := 2 * R * max d₁ d₂
    have hM_deg : (Mpoly l).natDegree ≤
        (if (l : ℕ) = 0 then r else r - 1) * S := by
      have hsign : ((-1 : k[X]) ^ (r + (l : ℕ))).natDegree = 0 := by
        rcases neg_one_pow_eq_or k[X] (r + (l : ℕ)) with h | h <;> simp [h]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [hsign, zero_add, Matrix.det_apply]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      have hunit : ((Equiv.Perm.sign σ : ℤ) : k[X]).natDegree = 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [hunit, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      by_cases hl0 : (l : ℕ) = 0
      · rw [ite_eq_left hl0]
        calc ∑ a : Fin r, (Npoly l (σ a) a).natDegree
            ≤ ∑ _a : Fin r, S := Finset.sum_le_sum fun a _ ↦ hdeg_step _ _
          _ = r * S := by simp
      · rw [ite_eq_right hl0]
        have hl_ne0 : l ≠ ⟨0, Nat.succ_pos r⟩ := fun h ↦ hl0 (congrArg Fin.val h)
        obtain ⟨b₀, hb₀⟩ := Fin.exists_succAbove_eq hl_ne0.symm
        have hb₀_val : (l.succAbove b₀ : ℕ) = 0 := congrArg Fin.val hb₀
        have h0_deg : (Npoly l (σ b₀) b₀).natDegree = 0 := by
          dsimp only [Npoly, Matrix.of_apply, V]
          rw [ite_eq_left hb₀_val]
          split_ifs <;> simp
        have hsum_split : ∑ a : Fin r, (Npoly l (σ a) a).natDegree =
            (Npoly l (σ b₀) b₀).natDegree +
              ∑ a ∈ Finset.univ.erase b₀, (Npoly l (σ a) a).natDegree :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)).symm
        rw [hsum_split, h0_deg, zero_add]
        calc ∑ a ∈ Finset.univ.erase b₀, (Npoly l (σ a) a).natDegree
            ≤ ∑ _a ∈ Finset.univ.erase b₀, S := Finset.sum_le_sum fun a _ ↦ hdeg_step _ _
          _ = (r - 1) * S := by simp
    have hq_le_rS : (q l).natDegree ≤ r * S := by
      dsimp only [q]
      split_ifs with hl0
      · simpa [hl0] using hM_deg
      · rw [ite_eq_right hl0] at hM_deg
        refine Polynomial.natDegree_mul_le.trans ?_
        calc D.natDegree + (Mpoly l).natDegree
            ≤ S + (r - 1) * S := Nat.add_le_add hD_deg_step hM_deg
          _ = 1 * S + (r - 1) * S := by rw [one_mul]
          _ = (1 + (r - 1)) * S := (Nat.add_mul 1 (r - 1) S).symm
          _ = r * S := by rw [Nat.add_sub_of_le hr1_r]
    calc (q l).natDegree
        ≤ r * S := hq_le_rS
      _ ≤ R * S := Nat.mul_le_mul_right S hrR
      _ = 2 * max d₁ d₂ * r₁ ^ 2 * r₂ ^ 2 := by
          dsimp only [S, R]; ring
  · intro (n : ℕ)
    have hpoly_rel : ∀ β : Fin r₁ × Fin r₂,
        ∑ l : Fin (r + 1), Mpoly l * V ⟨l, by omega⟩ β = 0 := by
      intro β
      apply hinj
      rw [map_sum, map_zero]
      have hmap : ∑ l : Fin (r + 1), ι (Mpoly l * V ⟨l, by omega⟩ β) =
          ∑ l : Fin (r + 1), c l (Classical.arbitrary _) * w ⟨l, by omega⟩ β := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, hMpoly_map, hc_const]
      exact hmap.trans (hc_rel β)
    calc ∑ l : Fin (r + 1), (q l).eval (n : k) * (a (n + l) * b (n + l))
        = ∑ l : Fin (r + 1), (Mpoly l).eval (n : k) *
            ((if (l : ℕ) = 0 then (1 : k) else D.eval (n : k)) *
              (a (n + l) * b (n + l))) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp only [q]
          split_ifs with hl0
          · ring
          · rw [Polynomial.eval_mul]; ring
      _ = ∑ l : Fin (r + 1), (Mpoly l).eval (n : k) *
            ∑ β : Fin r₁ × Fin r₂, (V ⟨l, by omega⟩ β).eval (n : k) *
              (a (n + β.1) * b (n + β.2)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1
          exact hV_eval ⟨l, by omega⟩ n
      _ = ∑ β : Fin r₁ × Fin r₂,
            (∑ l : Fin (r + 1), Mpoly l * V ⟨l, by omega⟩ β).eval (n : k) *
              (a (n + β.1) * b (n + β.2)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Polynomial.eval_finsetSum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Polynomial.eval_mul]
          ring
      _ = 0 := by
          simp_rw [hpoly_rel, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero]

end Hadamard

end Sequence
