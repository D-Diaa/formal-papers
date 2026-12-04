/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Zero-Patterns, `(n, k, s)`-Matrices, and Diagonal-Rank Density Bounds

This module formalizes the Rónyai–Babai–Ganapathy bound on the number of distinct zero-patterns of
multivariate polynomials (2001), the `(n, k, s)`-matrix zero-pattern bound of
Alon–Balla–Gishboliner–Mond–Mousset (2020), and the Caro–Wei diagonal-rank density lower bound for
matrices with nonzero diagonal entries over arbitrary fields under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.Coding.matrixSupport`: set of nonzero coordinates
  `{(i, j) | M i j ≠ 0}` of a matrix `M`.
* `PaperLib.InformationTheory.Coding.IsNKSMatrix`: `(n, k, s)`-matrix of rank `k` with `s` nonzero
  entries and a row basis and column basis containing at most `4 * k * s / n` nonzeros in total.

## Main results

* `PaperLib.InformationTheory.Coding.card_zeroPatterns_mvPolynomial_le`: Rónyai–Babai–Ganapathy
  bound `|pts| ≤ (N * d + m).choose m` on distinct zero-patterns of `N` polynomials of degree `≤ d`
  in `m` variables over any field.
* `PaperLib.InformationTheory.Coding.ncard_nks_zeroPatterns_le`: the number of zero-patterns of
  `(n, k, s)`-matrices over any field is at most `(n.choose k) ^ 2 * n ^ (20 * k * s / n)`.
* `PaperLib.InformationTheory.Coding.low_rank_diag_nonzero_entries_ge`: any `n × n` matrix of rank
  `k` with nonzero diagonal has `n ^ 2 ≤ 4 * k * (matrixSupport M).ncard`.

## References

* [L. Rónyai, L. Babai, and M. K. Ganapathy, *On the number of zero-patterns of a sequence of
  polynomials*][ronyai2001] (2001), J. Amer. Math. Soc. **14**(3), 717–735,
  doi:10.1090/S0894-0347-01-00367-8.
* [N. Alon, I. Balla, L. Gishboliner, A. Mond, and F. Mousset, *The minrank of random
  graphs over arbitrary fields*][abgmm2020] (2020), Israel J. Math. **235**, 63–77,
  doi:10.1007/s11856-019-1948-5.

## Tags

zero-pattern, multivariate polynomial, matrix rank, matrix sparsity, Caro-Wei inequality
-/

public section

namespace PaperLib.InformationTheory.Coding

open Finset
open scoped Matrix

/-! ### 1. Rónyai–Babai–Ganapathy Polynomial Zero-Pattern Bound -/

private lemma sum_range_add_choose (m D : ℕ) :
    (∑ r ∈ Finset.range (D + 1), (r + m).choose m) = (D + m + 1).choose (m + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : D + 1 + m = D + m + 1 := by omega
    rw [h1, add_comm]
    exact Nat.choose_succ_succ (D + m + 1) m

private def boundedExps (m D : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (D + 1)).filter fun e ↦ ∑ i : Fin m, e i ≤ D

private lemma card_boundedExps (m D : ℕ) :
    (boundedExps m D).card = (D + m).choose m := by
  induction m generalizing D with
  | zero =>
    have heq : boundedExps 0 D = {Fin.elim0} := by
      ext e
      simp only [boundedExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.univ_eq_empty, Finset.sum_empty, zero_le, and_true, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
    simp [heq]
  | succ m ih =>
    let part : Fin (D + 1) → Finset (Fin (m + 1) → ℕ) := fun r ↦
      (boundedExps m (D - r.1)).map
        ⟨fun e' ↦ Fin.cons r.1 e', fun a b h ↦ funext fun i ↦ by
          simpa using congrFun h i.succ⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (D + 1)))) part := by
      intro r₁ _ r₂ _ hr
      change Disjoint (part r₁) (part r₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨a₁, -, rfl⟩ := Finset.mem_map.mp he₁
      obtain ⟨a₂, -, hEq⟩ := Finset.mem_map.mp he₂
      exact hr (Fin.ext (congrFun hEq.symm 0))
    have hunion : boundedExps (m + 1) D = Finset.univ.biUnion part := by
      ext e
      simp only [boundedExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_map]
      constructor
      · intro ⟨hbd, hsum⟩
        rw [Fin.sum_univ_succ] at hsum
        have he0 : e 0 < D + 1 := hbd 0
        refine ⟨⟨e 0, he0⟩, fun i ↦ e i.succ, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
        · have hi : e i.succ ≤ ∑ j : Fin m, e j.succ :=
            Finset.single_le_sum (f := fun j : Fin m ↦ e j.succ)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          dsimp only
          omega
        · dsimp only
          omega
        · ext j; cases j using Fin.cases <;> rfl
      · rintro ⟨r, e', ⟨hbd', hsum'⟩, rfl⟩
        have hr_le : r.1 ≤ D := Nat.lt_succ_iff.mp r.2
        refine ⟨fun j ↦ ?_, ?_⟩
        · cases j using Fin.cases with
          | zero => exact r.2
          | succ i =>
            change e' i < D + 1
            have hi := hbd' i
            omega
        · rw [Fin.sum_univ_succ]
          change r.1 + ∑ i : Fin m, e' i ≤ D
          omega
    rw [hunion, Finset.card_biUnion hdisj]
    have hpart_card : ∀ r : Fin (D + 1), (part r).card = (D - r.1 + m).choose m := fun r ↦ by
      rw [Finset.card_map, ih (D - r.1)]
    calc ∑ r : Fin (D + 1), (part r).card
        = ∑ r : Fin (D + 1), (D - r.1 + m).choose m :=
          Finset.sum_congr rfl fun r _ ↦ hpart_card r
      _ = ∑ r ∈ Finset.range (D + 1), (D - r + m).choose m :=
          Fin.sum_univ_eq_sum_range (fun k ↦ (D - k + m).choose m) (D + 1)
      _ = ∑ r ∈ Finset.range (D + 1), (r + m).choose m := by
          simpa using Finset.sum_range_reflect (fun r ↦ (r + m).choose m) (D + 1)
      _ = (D + (m + 1)).choose (m + 1) := by
          rw [← add_assoc]; exact sum_range_add_choose m D

private lemma totalDegree_finset_prod_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- **Rónyai–Babai–Ganapathy Zero-Pattern Theorem** (Rónyai–Babai–Ganapathy 2001, Theorem 1.1):
given `N` polynomials `f : Fin N → MvPolynomial (Fin m) F` over any field `F`, each of total degree
at most `d`, any finite set of points `pts : Finset (Fin m → F)` realizing pairwise distinct
zero-patterns on `f` has cardinality at most `(N * d + m).choose m`. -/
theorem card_zeroPatterns_mvPolynomial_le {F : Type*} [Field F] {N m d : ℕ}
    (f : Fin N → MvPolynomial (Fin m) F) (hf : ∀ u : Fin N, (f u).totalDegree ≤ d)
    (pts : Finset (Fin m → F))
    (h_inj : ∀ a ∈ pts, ∀ b ∈ pts,
      (∀ u : Fin N, (MvPolynomial.eval a (f u) = 0 ↔ MvPolynomial.eval b (f u) = 0)) → a = b) :
    pts.card ≤ (N * d + m).choose m := by
  classical
  set D := N * d
  let monoms : Finset (MvPolynomial (Fin m) F) :=
    (boundedExps m D).image fun e ↦ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (1 : F)
  let V : Submodule F (MvPolynomial (Fin m) F) := Submodule.span F (↑monoms : Set _)
  have hV_dim : Module.finrank F V ≤ (D + m).choose m := by
    calc Module.finrank F V
        ≤ monoms.card := finrank_span_finset_le_card monoms
      _ ≤ (boundedExps m D).card := Finset.card_image_le
      _ = (D + m).choose m := card_boundedExps m D
  have hmem_V : ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ D → P ∈ V := by
    intro P hP
    rw [MvPolynomial.as_sum P]
    refine Submodule.sum_mem V fun s hs ↦ ?_
    have hs_deg : (s.sum fun _ k ↦ k) ≤ D := (MvPolynomial.le_totalDegree hs).trans hP
    let e : Fin m → ℕ := Finsupp.equivFunOnFinite s
    have he_mem : e ∈ boundedExps m D := by
      simp only [boundedExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      have hsum_eq : (∑ i : Fin m, e i) = (s.sum fun _ k ↦ k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        rfl
      refine ⟨fun i ↦ ?_, by omega⟩
      have hi : e i ≤ ∑ j : Fin m, e j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hmon_eq : MvPolynomial.monomial s (P.coeff s) =
        P.coeff s • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (1 : F) := by
      simp [e, MvPolynomial.smul_monomial]
    rw [hmon_eq]
    exact V.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ he_mem)))
  let Z : pts → Finset (Fin N) := fun a ↦
    Finset.univ.filter fun u : Fin N ↦ MvPolynomial.eval a.1 (f u) ≠ 0
  have hZ_inj : Function.Injective Z := by
    intro a b hEq
    refine Subtype.ext (h_inj a.1 a.2 b.1 b.2 fun u ↦ ?_)
    have hmem : u ∈ Z a ↔ u ∈ Z b := by rw [hEq]
    simpa [Z, not_iff_not] using hmem
  let Q : pts → V := fun a ↦
    ⟨∏ u ∈ Z a, f u, hmem_V _ <| (totalDegree_finset_prod_le (Z a) f).trans <| by
      calc ∑ u ∈ Z a, (f u).totalDegree
          ≤ ∑ _u ∈ Z a, d := Finset.sum_le_sum fun u _ ↦ hf u
        _ = (Z a).card * d := by simp
        _ ≤ N * d := Nat.mul_le_mul_right d ((Z a).card_le_univ.trans_eq (Fintype.card_fin N))⟩
  have hQ_li : LinearIndependent F Q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    obtain ⟨a₁, ha₁⟩ := hnot
    let S_ne : Finset pts := Finset.univ.filter fun a ↦ c a ≠ 0
    have hS_ne : S_ne.Nonempty := ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ha₁⟩⟩
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := S_ne.exists_min_image (fun a ↦ (Z a).card) hS_ne
    have hsum_val : (∑ a : pts, c a • (Q a).1) = 0 := by
      have hsub : V.subtype (∑ a : pts, c a • Q a) = 0 := by rw [hc, map_zero]
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using hsub
    have heval0 : MvPolynomial.eval a₀.1 (∑ a : pts, c a • (Q a).1) = 0 := by
      rw [hsum_val, map_zero]
    rw [map_sum] at heval0
    have hsmul_ev : ∀ (r : F) (P : MvPolynomial (Fin m) F),
        MvPolynomial.eval a₀.1 (r • P) = r * MvPolynomial.eval a₀.1 P := fun r P ↦ by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    have heval_split : (∑ a : pts, MvPolynomial.eval a₀.1 (c a • (Q a).1)) =
        c a₀ * MvPolynomial.eval a₀.1 (Q a₀).1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
      have hrest : ∑ a ∈ Finset.univ.erase a₀, MvPolynomial.eval a₀.1 (c a • (Q a).1) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        rw [hsmul_ev]
        by_cases hca : c a = 0
        · simp [hca]
        · have ha_Sne : a ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩
          have hcard_le : (Z a₀).card ≤ (Z a).card := ha₀_min a ha_Sne
          have hne_a : a ≠ a₀ := Finset.ne_of_mem_erase ha
          have hnot_sub : ¬ (Z a ⊆ Z a₀) := fun hsub ↦
            hne_a (hZ_inj (Finset.eq_of_subset_of_card_le hsub hcard_le))
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨u₀, hu₀_in, hu₀_out⟩ := hnot_sub
          have hu₀_zero : MvPolynomial.eval a₀.1 (f u₀) = 0 := by
            simpa [Z] using hu₀_out
          have hQ_zero : MvPolynomial.eval a₀.1 (Q a).1 = 0 := by
            dsimp only [Q]
            rw [map_prod]
            exact Finset.prod_eq_zero hu₀_in hu₀_zero
          simp [hQ_zero]
      rw [hrest, add_zero, hsmul_ev]
    rw [heval_split] at heval0
    have hca₀_ne : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
    have hQa₀_ne : MvPolynomial.eval a₀.1 (Q a₀).1 ≠ 0 := by
      dsimp only [Q]
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro u hu
      exact (Finset.mem_filter.mp hu).2
    exact mul_ne_zero hca₀_ne hQa₀_ne heval0
  calc pts.card
      = Fintype.card pts := (Fintype.card_coe pts).symm
    _ ≤ Module.finrank F V := hQ_li.fintype_card_le_finrank
    _ ≤ (D + m).choose m := hV_dim

/-! ### 2. `(n, k, s)`-Matrices and Zero-Pattern Count -/

/-- Set of nonzero coordinates `{(i, j) | M i j ≠ 0}` of a matrix `M`. -/
@[expose]
def matrixSupport {ι κ F : Type*} [Zero F] (M : Matrix ι κ F) : Set (ι × κ) :=
  {p | M p.1 p.2 ≠ 0}

/-- Membership in `PaperLib.InformationTheory.Coding.matrixSupport`. -/
@[simp]
theorem mem_matrixSupport {ι κ F : Type*} [Zero F] {M : Matrix ι κ F} {p : ι × κ} :
    p ∈ matrixSupport M ↔ M p.1 p.2 ≠ 0 :=
  Iff.rfl

/-- Transposing a matrix swaps the coordinates of `matrixSupport` and preserves its cardinality. -/
theorem ncard_matrixSupport_transpose {ι κ F : Type*} [Zero F]
    (M : Matrix ι κ F) :
    (matrixSupport Mᵀ).ncard = (matrixSupport M).ncard := by
  have heq : matrixSupport Mᵀ = Prod.swap '' matrixSupport M := by
    ext ⟨j, i⟩
    simp [matrixSupport, eq_comm]
  rw [heq]
  exact Set.ncard_image_of_injective _ Prod.swap_injective

/-- An `(n, k, s)`-matrix over a field `F` (Alon–Balla–Gishboliner–Mond–Mousset 2020,
Definition 2.1): an `n × n` matrix `M` of rank `k` with `s` nonzero entries admitting a `k`-row
basis `I` and `k`-column basis `J` with at most `4 * k * s / n` nonzero entries in total. -/
@[expose]
def IsNKSMatrix {F : Type*} [Field F] (n k s : ℕ) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  M.rank = k ∧
  (matrixSupport M).ncard = s ∧
  ∃ (I J : Finset (Fin n)),
    I.card = k ∧
    J.card = k ∧
    LinearIndependent F (fun i : I ↦ M i.1) ∧
    LinearIndependent F (fun j : J ↦ Mᵀ j.1) ∧
    (∑ i ∈ I, {j : Fin n | M i j ≠ 0}.ncard) +
      (∑ j ∈ J, {i : Fin n | M i j ≠ 0}.ncard) ≤ 4 * k * s / n

private lemma pow_le_factorial_mul_exp (m : ℕ) :
    (m : ℝ) ^ m ≤ (m.factorial : ℝ) * Real.exp m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ', Nat.cast_add, Nat.cast_one]
      have h1 : ((m : ℝ) + 1) ^ m = ((1 + 1 / (m : ℝ)) ^ m) * (m : ℝ) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [h1]
      have hexp1 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        calc (1 + 1 / (m : ℝ)) ^ m
            ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul]
              congr 1
              field_simp
      have hexp_succ : Real.exp ((m : ℝ) + 1) = Real.exp 1 * Real.exp (m : ℝ) := by
        rw [add_comm, Real.exp_add]
      rw [hexp_succ]
      calc ((m : ℝ) + 1) * ((1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m)
          ≤ ((m : ℝ) + 1) * (Real.exp 1 * ((m.factorial : ℝ) * Real.exp (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hexp1 ih (by positivity) (by positivity)
        _ = ((m : ℝ) + 1) * (m.factorial : ℝ) * (Real.exp 1 * Real.exp (m : ℝ)) := by ring

private lemma choose_le_exp_mul_div_pow (A m : ℕ) (hm : 1 ≤ m) :
    (A.choose m : ℝ) ≤ (Real.exp 1 * (A : ℝ) / (m : ℝ)) ^ m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hch : A.choose m * m.factorial ≤ A ^ m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow A m
  have hchR : (A.choose m : ℝ) * (m.factorial : ℝ) ≤ (A : ℝ) ^ m := by exact_mod_cast hch
  have hpow := pow_le_factorial_mul_exp m
  have hexp_pow : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, mul_pow, hexp_pow, le_div_iff₀ (pow_pos hmR m)]
  calc (A.choose m : ℝ) * (m : ℝ) ^ m
      ≤ (A.choose m : ℝ) * ((m.factorial : ℝ) * Real.exp (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = ((A.choose m : ℝ) * (m.factorial : ℝ)) * Real.exp (m : ℝ) := by ring
    _ ≤ (A : ℝ) ^ m * Real.exp (m : ℝ) :=
        mul_le_mul_of_nonneg_right hchR (Real.exp_pos _).le
    _ = Real.exp (m : ℝ) * (A : ℝ) ^ m := mul_comm _ _

/-- Elementary bound `Real.exp 1 < 3` proved via `(1 - 1 / 6) ≤ exp (-1 / 6)`. -/
theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have h6 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have hp6 : Real.exp (1 / 6 : ℝ) * Real.exp (-1 / 6 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hu6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    nlinarith [Real.exp_pos (1 / 6 : ℝ)]
  have hexp6 : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow6 : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hu6 6
  linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]

private lemma nks_layer_term_le {n k m' N_act : ℕ} (hn9 : 9 ≤ n) (hk2 : 2 ≤ k)
    (hm'_ge2k : 2 * k ≤ m') (hN_le : N_act ≤ min (n * n) (m' * m' / 4)) :
    (((2 * k * n).choose m' : ℝ) * ((N_act * (k + 1) + m').choose m' : ℝ)) ≤
      ((1 / 4 : ℝ) * (n : ℝ) ^ 5) ^ m' := by
  have hm'4 : 4 ≤ m' := by omega
  have hm'1 : 1 ≤ m' := by omega
  have hexp_lt3 : Real.exp 1 < 3 := exp_one_lt_three
  have hch1 : ((2 * k * n).choose m' : ℝ) ≤ (3 * (n : ℝ)) ^ m' := by
    refine (choose_le_exp_mul_div_pow (2 * k * n) m' hm'1).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ m'
    have hm'R : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'1
    rw [div_le_iff₀ hm'R]
    have h2kR : (2 * (k : ℝ)) ≤ (m' : ℝ) := by exact_mod_cast hm'_ge2k
    have hnR0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    calc Real.exp 1 * (2 * (k : ℝ) * (n : ℝ))
        ≤ 3 * ((m' : ℝ) * (n : ℝ)) :=
          mul_le_mul hexp_lt3.le (mul_le_mul_of_nonneg_right h2kR hnR0)
            (by positivity) (by norm_num)
      _ = 3 * (n : ℝ) * (m' : ℝ) := by ring
  have hNd_le : ((N_act * (k + 1) + m' : ℕ) : ℝ) / (m' : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 3 := by
    have hm'R : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'1
    have hk1_le : ((k : ℝ) + 1) ≤ (3 / 4 : ℝ) * (m' : ℝ) := by
      have h2kR : (2 * (k : ℝ)) ≤ (m' : ℝ) := by exact_mod_cast hm'_ge2k
      have hm'4R : (4 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'4
      linarith
    have hn9R : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
    have hn2_ge : (81 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    by_cases hm'_sq : (m' : ℝ) ^ 2 ≤ (n : ℝ) ^ 3
    · have hN_m : (N_act : ℝ) ≤ (m' : ℝ) ^ 2 / 4 := by
        have h1 : N_act ≤ m' * m' / 4 := hN_le.trans (min_le_right _ _)
        have h2 : 4 * N_act ≤ m' * m' := by omega
        have h2R : 4 * (N_act : ℝ) ≤ (m' : ℝ) ^ 2 := by
          simpa [sq] using (Nat.cast_le.mpr h2 : ((4 * N_act : ℕ) : ℝ) ≤ ((m' * m' : ℕ) : ℝ))
        linarith
      rw [div_le_iff₀ hm'R]
      push_cast
      have hmul_Nk : (N_act : ℝ) * ((k : ℝ) + 1) ≤
          ((m' : ℝ) ^ 2 / 4) * ((3 / 4 : ℝ) * (m' : ℝ)) :=
        mul_le_mul hN_m hk1_le (by positivity) (by positivity)
      have h1 : ((m' : ℝ) ^ 2 / 4) * ((3 / 4 : ℝ) * (m' : ℝ)) =
          (3 / 16 : ℝ) * (m' : ℝ) ^ 2 * (m' : ℝ) := by ring
      have h2 : (3 / 16 : ℝ) * (m' : ℝ) ^ 2 * (m' : ℝ) ≤
          (3 / 16 : ℝ) * (n : ℝ) ^ 3 * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm'_sq (by norm_num)) hm'R.le
      have h3 : (1 : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ 3 := by
        have hn3 : (729 : ℝ) ≤ (n : ℝ) ^ 3 := by
          calc (729 : ℝ) = 81 * 9 := by norm_num
            _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul hn2_ge hn9R (by norm_num) (by positivity)
            _ = (n : ℝ) ^ 3 := by ring
        linarith
      have h4 : (m' : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ 3 * (m' : ℝ) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right h3 hm'R.le
      linarith
    · push Not at hm'_sq
      have hN_n2 : (N_act : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : N_act ≤ n * n := hN_le.trans (min_le_left _ _)
        simpa [sq] using (Nat.cast_le.mpr h1 : (N_act : ℝ) ≤ ((n * n : ℕ) : ℝ))
      rw [div_le_iff₀ hm'R]
      push_cast
      have hmul_Nk : (N_act : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) ^ 2 * ((3 / 4 : ℝ) * (m' : ℝ)) :=
        mul_le_mul hN_n2 hk1_le (by positivity) (by positivity)
      have hn3_diff : (3 / 4 : ℝ) * (n : ℝ) ^ 2 + 1 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 3 := by
        have hprod : (n : ℝ) ^ 2 * ((n : ℝ) - 3) = (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 := by ring
        have hge : 81 * 6 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 3) :=
          mul_le_mul hn2_ge (by linarith) (by norm_num) (by positivity)
        linarith
      have hmul_m : ((3 / 4 : ℝ) * (n : ℝ) ^ 2 + 1) * (m' : ℝ) ≤
          ((1 / 4 : ℝ) * (n : ℝ) ^ 3) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right hn3_diff hm'R.le
      linarith
  have hch2 : ((N_act * (k + 1) + m').choose m' : ℝ) ≤
      ((3 / 4 : ℝ) * (n : ℝ) ^ 3) ^ m' := by
    refine (choose_le_exp_mul_div_pow (N_act * (k + 1) + m') m' hm'1).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ m'
    rw [mul_div_assoc]
    calc Real.exp 1 * (((N_act * (k + 1) + m' : ℕ) : ℝ) / (m' : ℝ))
        ≤ 3 * ((1 / 4 : ℝ) * (n : ℝ) ^ 3) :=
          mul_le_mul hexp_lt3.le hNd_le (by positivity) (by norm_num)
      _ = (3 / 4 : ℝ) * (n : ℝ) ^ 3 := by ring
  calc ((2 * k * n).choose m' : ℝ) * ((N_act * (k + 1) + m').choose m' : ℝ)
      ≤ (3 * (n : ℝ)) ^ m' * ((3 / 4 : ℝ) * (n : ℝ) ^ 3) ^ m' :=
        mul_le_mul hch1 hch2 (by positivity) (by positivity)
    _ = ((9 / 4 : ℝ) * (n : ℝ) ^ 4) ^ m' := by rw [← mul_pow]; ring_nf
    _ ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ 5) ^ m' := by
        refine pow_le_pow_left₀ (by positivity) ?_ m'
        have hn9R : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
        have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
        have hmul4 : (9 : ℝ) * (n : ℝ) ^ 4 ≤ (n : ℝ) * (n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hn9R hn4_pos.le
        have hpow5 : (n : ℝ) * (n : ℝ) ^ 4 = (n : ℝ) ^ 5 := by ring
        linarith

private lemma nks_layers_sum_le {n k t_nnz : ℕ} (hn9 : 9 ≤ n) (hk2 : 2 ≤ k) :
    (∑ m' ∈ Finset.Icc (2 * k) t_nnz,
      ((2 * k * n).choose m' : ℝ) *
        ((min (n * n) (m' * m' / 4) * (k + 1) + m').choose m' : ℝ)) ≤
      (n : ℝ) ^ (5 * t_nnz) := by
  have hbase_ge1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 5 := by
    have hn9R : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
    have h9 : (9 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hn9R 5
    linarith [show (4 : ℝ) ≤ (9 : ℝ) ^ 5 by norm_num]
  have hcard_Icc : ((Finset.Icc (2 * k) t_nnz).card : ℝ) * (1 / 4 : ℝ) ^ t_nnz ≤ 1 := by
    have hle_t1 : (Finset.Icc (2 * k) t_nnz).card ≤ t_nnz + 1 := by
      rw [Nat.card_Icc]; omega
    have ht_pow4 : t_nnz + 1 ≤ 4 ^ t_nnz := by
      have h1 : ∀ r : ℕ, r + 1 ≤ 4 ^ r := fun r ↦ by
        induction r with
        | zero => norm_num
        | succ r ih => rw [pow_succ]; omega
      exact h1 t_nnz
    have hR : ((Finset.Icc (2 * k) t_nnz).card : ℝ) ≤ (4 : ℝ) ^ t_nnz := by
      exact_mod_cast hle_t1.trans ht_pow4
    calc ((Finset.Icc (2 * k) t_nnz).card : ℝ) * (1 / 4 : ℝ) ^ t_nnz
        ≤ (4 : ℝ) ^ t_nnz * (1 / 4 : ℝ) ^ t_nnz :=
          mul_le_mul_of_nonneg_right hR (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  calc ∑ m' ∈ Finset.Icc (2 * k) t_nnz,
        ((2 * k * n).choose m' : ℝ) *
          ((min (n * n) (m' * m' / 4) * (k + 1) + m').choose m' : ℝ)
      ≤ ∑ m' ∈ Finset.Icc (2 * k) t_nnz, ((1 / 4 : ℝ) * (n : ℝ) ^ 5) ^ m' :=
        Finset.sum_le_sum fun m' hm' ↦
          nks_layer_term_le hn9 hk2 (Finset.mem_Icc.mp hm').1 le_rfl
    _ ≤ ∑ _m' ∈ Finset.Icc (2 * k) t_nnz, ((1 / 4 : ℝ) * (n : ℝ) ^ 5) ^ t_nnz :=
        Finset.sum_le_sum fun m' hm' ↦
          pow_le_pow_right₀ hbase_ge1 (Finset.mem_Icc.mp hm').2
    _ = (((Finset.Icc (2 * k) t_nnz).card : ℝ) * (1 / 4 : ℝ) ^ t_nnz) *
          (n : ℝ) ^ (5 * t_nnz) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_pow, ← pow_mul]
        ring
    _ ≤ 1 * (n : ℝ) ^ (5 * t_nnz) :=
        mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
    _ = (n : ℝ) ^ (5 * t_nnz) := one_mul _

/-- **Zero-Patterns of `(n, k, s)`-Matrices** (Alon–Balla–Gishboliner–Mond–Mousset 2020,
Lemma 2.4): for any field `F` and integers `n, k, s : ℕ`, the number of zero-patterns of
`(n, k, s)`-matrices over `F` is at most `(n.choose k) ^ 2 * n ^ (20 * k * s / n)`. -/
theorem ncard_nks_zeroPatterns_le {F : Type*} [Field F] (n k s : ℕ) :
    {Z : Set (Fin n × Fin n) |
      ∃ M : Matrix (Fin n) (Fin n) F, IsNKSMatrix n k s M ∧ matrixSupport M = Z}.ncard ≤
      (n.choose k) ^ 2 * n ^ (20 * k * s / n) := by
  classical
  set Pats : Set (Set (Fin n × Fin n)) :=
    {Z | ∃ M : Matrix (Fin n) (Fin n) F, IsNKSMatrix n k s M ∧ matrixSupport M = Z}
  by_cases hPats_empty : Pats = ∅
  · rw [hPats_empty, Set.ncard_empty]; exact Nat.zero_le _
  obtain ⟨Z₀, M₀, hM₀, -⟩ := Set.nonempty_iff_ne_empty.mpr hPats_empty
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hk0 : k = 0 := by
      have h := hM₀.1.symm.trans_le (Matrix.rank_le_width M₀)
      omega
    subst hk0
    have hsub : Pats ⊆ {∅} := by
      rintro Z ⟨M, -, rfl⟩
      rw [Set.mem_singleton_iff]
      ext ⟨i, _⟩; exact Fin.elim0 i
    exact (Set.ncard_le_ncard hsub).trans (by simp)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsub : Pats ⊆ {∅} := by
      rintro Z ⟨M, ⟨hr0, -, -⟩, rfl⟩
      rw [Set.mem_singleton_iff]
      ext ⟨i, j⟩
      simp only [matrixSupport, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hrange : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hmem : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (Fin n → F)) :=
        hrange ▸ ⟨Pi.single j 1, rfl⟩
      have hcol : M.mulVecLin (Pi.single j 1) = 0 := (Submodule.mem_bot F).mp hmem
      have hi := congrFun hcol i
      change (M *ᵥ Pi.single j 1) i = 0 at hi
      rw [Matrix.mulVec_single_one] at hi
      exact hi
    calc Pats.ncard
        ≤ ({∅} : Set (Set (Fin n × Fin n))).ncard := Set.ncard_le_ncard hsub
      _ = 1 := Set.ncard_singleton ∅
      _ ≤ (n.choose 0) ^ 2 * n ^ (20 * 0 * s / n) := by simp
  have hk_le_n : k ≤ n := hM₀.1 ▸ Matrix.rank_le_width M₀
  have h2k_le_t : ∀ M : Matrix (Fin n) (Fin n) F, IsNKSMatrix n k s M →
      2 * k ≤ 4 * k * s / n := by
    intro M ⟨_, _, I, J, hI, hJ, hI_li, hJ_li, hbd⟩
    have hrow_pos : ∀ i ∈ I, 1 ≤ {j : Fin n | M i j ≠ 0}.ncard := by
      intro i hi
      by_contra h0
      have hempty : {j : Fin n | M i j ≠ 0} = ∅ :=
        (Set.ncard_eq_zero (s := {j : Fin n | M i j ≠ 0})).mp (by omega)
      have hMi0 : M i = 0 := by
        ext j
        have hj : j ∉ {j' : Fin n | M i j' ≠ 0} := by simp [hempty]
        simpa using hj
      exact hI_li.ne_zero ⟨i, hi⟩ hMi0
    have hcol_pos : ∀ j ∈ J, 1 ≤ {i : Fin n | M i j ≠ 0}.ncard := by
      intro j hj
      by_contra h0
      have hempty : {i : Fin n | M i j ≠ 0} = ∅ :=
        (Set.ncard_eq_zero (s := {i : Fin n | M i j ≠ 0})).mp (by omega)
      have hMj0 : Mᵀ j = 0 := by
        ext i
        have hi : i ∉ {i' : Fin n | M i' j ≠ 0} := by simp [hempty]
        simpa using hi
      exact hJ_li.ne_zero ⟨j, hj⟩ hMj0
    have hsumI : k ≤ ∑ i ∈ I, {j : Fin n | M i j ≠ 0}.ncard := by
      calc k = ∑ _i ∈ I, 1 := by simp [hI]
        _ ≤ ∑ i ∈ I, {j : Fin n | M i j ≠ 0}.ncard := Finset.sum_le_sum hrow_pos
    have hsumJ : k ≤ ∑ j ∈ J, {i : Fin n | M i j ≠ 0}.ncard := by
      calc k = ∑ _j ∈ J, 1 := by simp [hJ]
        _ ≤ ∑ j ∈ J, {i : Fin n | M i j ≠ 0}.ncard := Finset.sum_le_sum hcol_pos
    omega
  have ht_ge_2k : 2 * k ≤ 4 * k * s / n := h2k_le_t M₀ hM₀
  by_cases hk1 : k = 1
  · subst hk1
    set t₁ := 4 * 1 * s / n
    have ht₁_ge2 : 2 ≤ t₁ := ht_ge_2k
    let Φ : Fin n × Fin n × (Fin t₁ → Fin n) × (Fin t₁ → Fin n) → Set (Fin n × Fin n) :=
      fun ⟨_, _, fC, fR⟩ ↦ (Set.range fC) ×ˢ (Set.range fR)
    have hsub_Φ : Pats ⊆ Set.range Φ := by
      rintro Z ⟨M, ⟨hr1, _, I, J, hI, hJ, hI_li, hJ_li, hbd⟩, rfl⟩
      obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hI
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hJ
      subst hr₀ hc₀
      have hMr₀_ne : M r₀ ≠ 0 := hI_li.ne_zero ⟨r₀, Finset.mem_singleton_self r₀⟩
      have hMc₀_ne : Mᵀ c₀ ≠ 0 := hJ_li.ne_zero ⟨c₀, Finset.mem_singleton_self c₀⟩
      have hspan_col : LinearMap.range M.mulVecLin = (F ∙ Mᵀ c₀) := by
        refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
        · rw [Submodule.span_singleton_le_iff_mem]
          refine ⟨Pi.single c₀ 1, ?_⟩
          ext i
          change (M *ᵥ Pi.single c₀ 1) i = M i c₀
          rw [Matrix.mulVec_single_one]
          rfl
        · rw [finrank_span_singleton hMc₀_ne]
          exact hr1.symm
      have hfactor : ∀ j : Fin n, ∃ α : F, ∀ i : Fin n, M i j = α * M i c₀ := by
        intro j
        have hmem : M.mulVecLin (Pi.single j 1) ∈ (F ∙ Mᵀ c₀) :=
          hspan_col ▸ ⟨Pi.single j 1, rfl⟩
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨α, hα⟩ := hmem
        refine ⟨α, fun i ↦ ?_⟩
        have hi := (congrFun hα i).symm
        change (M *ᵥ Pi.single j 1) i = α * M i c₀ at hi
        rw [Matrix.mulVec_single_one] at hi
        exact hi
      choose α hα using hfactor
      have hMr₀c₀_ne : M r₀ c₀ ≠ 0 := by
        intro h0
        apply hMr₀_ne
        ext j
        rw [hα j r₀, h0, mul_zero]; rfl
      have hZ_prod : matrixSupport M = {i : Fin n | M i c₀ ≠ 0} ×ˢ {j : Fin n | M r₀ j ≠ 0} := by
        ext ⟨i, j⟩
        simp only [matrixSupport, Set.mem_ofPred_eq, Set.mem_prod]
        rw [hα j i, hα j r₀]
        refine ⟨fun hne ↦ ⟨right_ne_zero_of_mul hne, mul_ne_zero (left_ne_zero_of_mul hne)
          hMr₀c₀_ne⟩, fun ⟨hic, hrj⟩ ↦ mul_ne_zero (left_ne_zero_of_mul hrj) hic⟩
      let SR : Finset (Fin n) := Finset.univ.filter fun j ↦ M r₀ j ≠ 0
      let SC : Finset (Fin n) := Finset.univ.filter fun i ↦ M i c₀ ≠ 0
      have hSR_ne : SR.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMr₀c₀_ne⟩⟩
      have hSC_ne : SC.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMr₀c₀_ne⟩⟩
      have hSR_le : SR.card ≤ t₁ := by
        have h1 : SR.card = {j : Fin n | M r₀ j ≠ 0}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact congrArg Set.ncard (by ext j; simp [SR])
        simp only [Finset.sum_singleton] at hbd
        omega
      have hSC_le : SC.card ≤ t₁ := by
        have h1 : SC.card = {i : Fin n | M i c₀ ≠ 0}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact congrArg Set.ncard (by ext i; simp [SC])
        simp only [Finset.sum_singleton] at hbd
        omega
      let eSC := SC.orderIsoOfFin rfl
      let fC : Fin t₁ → Fin n := fun idx ↦
        if h : idx.1 < SC.card then (eSC ⟨idx.1, h⟩).1 else hSC_ne.choose
      have hfC_range : Set.range fC = {i : Fin n | M i c₀ ≠ 0} := by
        ext i
        simp only [Set.mem_range, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨idx, rfl⟩
          dsimp only [fC]
          split_ifs with h
          · exact (Finset.mem_filter.mp (eSC ⟨idx.1, h⟩).2).2
          · exact (Finset.mem_filter.mp hSC_ne.choose_spec).2
        · intro hi
          have hi_SC : i ∈ SC := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          let pos := eSC.symm ⟨i, hi_SC⟩
          refine ⟨⟨pos.1, pos.2.trans_le hSC_le⟩, ?_⟩
          dsimp only [fC]
          simp only [pos.2, ↓reduceDIte]
          exact congrArg Subtype.val (eSC.apply_symm_apply ⟨i, hi_SC⟩)
      let eSR := SR.orderIsoOfFin rfl
      let fR : Fin t₁ → Fin n := fun idx ↦
        if h : idx.1 < SR.card then (eSR ⟨idx.1, h⟩).1 else hSR_ne.choose
      have hfR_range : Set.range fR = {j : Fin n | M r₀ j ≠ 0} := by
        ext j
        simp only [Set.mem_range, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨idx, rfl⟩
          dsimp only [fR]
          split_ifs with h
          · exact (Finset.mem_filter.mp (eSR ⟨idx.1, h⟩).2).2
          · exact (Finset.mem_filter.mp hSR_ne.choose_spec).2
        · intro hj
          have hj_SR : j ∈ SR := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          let pos := eSR.symm ⟨j, hj_SR⟩
          refine ⟨⟨pos.1, pos.2.trans_le hSR_le⟩, ?_⟩
          dsimp only [fR]
          simp only [pos.2, ↓reduceDIte]
          exact congrArg Subtype.val (eSR.apply_symm_apply ⟨j, hj_SR⟩)
      exact ⟨(r₀, c₀, fC, fR), by rw [hZ_prod, ← hfC_range, ← hfR_range]⟩
    have hrange_eq : Set.range Φ = Φ '' (Set.univ : Set _) := Set.image_univ.symm
    calc Pats.ncard
        ≤ (Set.range Φ).ncard := Set.ncard_le_ncard hsub_Φ
      _ ≤ (Set.univ : Set (Fin n × Fin n × (Fin t₁ → Fin n) × (Fin t₁ → Fin n))).ncard := by
          rw [hrange_eq]; exact Set.ncard_image_le (Set.toFinite _)
      _ = n * n * (n ^ t₁ * n ^ t₁) := by
          rw [Set.ncard_univ]; simp [Nat.card_eq_fintype_card, mul_assoc]
      _ = (n.choose 1) ^ 2 * n ^ (2 * t₁) := by
          rw [Nat.choose_one_right, sq, two_mul, pow_add]
      _ ≤ (n.choose 1) ^ 2 * n ^ (20 * 1 * s / n) := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos ?_)
          have h5 : 5 * (4 * 1 * s / n) ≤ 20 * 1 * s / n := by
            have hmul : 5 * (4 * 1 * s) = 20 * 1 * s := by ring
            rw [← hmul]
            exact Nat.mul_div_le_mul_div_assoc 5 (4 * 1 * s) n
          omega
  have hk2 : 2 ≤ k := by omega
  set t_nnz := 4 * k * s / n
  have ht_ge4 : 4 ≤ t_nnz := by omega
  have h20_ge : 5 * t_nnz ≤ 20 * k * s / n := by
    have hmul : 5 * (4 * k * s) = 20 * k * s := by ring
    rw [← hmul]
    exact Nat.mul_div_le_mul_div_assoc 5 (4 * k * s) n
  by_cases hn8 : n ≤ 8
  · have hall_sub : Pats.ncard ≤ 2 ^ (n * n) := by
      calc Pats.ncard
          ≤ (Set.univ : Set (Set (Fin n × Fin n))).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _)
        _ = 2 ^ (n * n) := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set,
              Fintype.card_prod, Fintype.card_fin]
    refine hall_sub.trans ?_
    have h20_20 : 20 ≤ 20 * k * s / n := by omega
    have hch_pos : 1 ≤ n.choose k := Nat.choose_pos hk_le_n
    interval_cases n
    · omega
    · calc 2 ^ (2 * 2) ≤ 1 * 2 ^ 20 := by norm_num
        _ ≤ (Nat.choose 2 k) ^ 2 * 2 ^ (20 * k * s / 2) :=
            Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega) h20_20)
    · calc 2 ^ (3 * 3) ≤ 1 * 3 ^ 20 := by norm_num
        _ ≤ (Nat.choose 3 k) ^ 2 * 3 ^ (20 * k * s / 3) :=
            Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega) h20_20)
    · calc 2 ^ (4 * 4) ≤ 1 * 4 ^ 20 := by norm_num
        _ ≤ (Nat.choose 4 k) ^ 2 * 4 ^ (20 * k * s / 4) :=
            Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega) h20_20)
    · calc 2 ^ (5 * 5) ≤ 1 * 5 ^ 20 := by norm_num
        _ ≤ (Nat.choose 5 k) ^ 2 * 5 ^ (20 * k * s / 5) :=
            Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega) h20_20)
    · calc 2 ^ (6 * 6) ≤ 1 * 6 ^ 20 := by norm_num
        _ ≤ (Nat.choose 6 k) ^ 2 * 6 ^ (20 * k * s / 6) :=
            Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega) h20_20)
    · calc 2 ^ (7 * 7) ≤ 1 * 7 ^ 20 := by norm_num
        _ ≤ (Nat.choose 7 k) ^ 2 * 7 ^ (20 * k * s / 7) :=
            Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega) h20_20)
    · interval_cases k
      · calc 2 ^ (8 * 8) ≤ (28 : ℕ) ^ 2 * 8 ^ 20 := by norm_num
          _ = (Nat.choose 8 2) ^ 2 * 8 ^ 20 := by decide
          _ ≤ (Nat.choose 8 2) ^ 2 * 8 ^ (20 * 2 * s / 8) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h20_20)
      · calc 2 ^ (8 * 8) ≤ (56 : ℕ) ^ 2 * 8 ^ 20 := by norm_num
          _ = (Nat.choose 8 3) ^ 2 * 8 ^ 20 := by decide
          _ ≤ (Nat.choose 8 3) ^ 2 * 8 ^ (20 * 3 * s / 8) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h20_20)
      · calc 2 ^ (8 * 8) ≤ (70 : ℕ) ^ 2 * 8 ^ 20 := by norm_num
          _ = (Nat.choose 8 4) ^ 2 * 8 ^ 20 := by decide
          _ ≤ (Nat.choose 8 4) ^ 2 * 8 ^ (20 * 4 * s / 8) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h20_20)
      · calc 2 ^ (8 * 8) ≤ (56 : ℕ) ^ 2 * 8 ^ 20 := by norm_num
          _ = (Nat.choose 8 5) ^ 2 * 8 ^ 20 := by decide
          _ ≤ (Nat.choose 8 5) ^ 2 * 8 ^ (20 * 5 * s / 8) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h20_20)
      · calc 2 ^ (8 * 8) ≤ (28 : ℕ) ^ 2 * 8 ^ 20 := by norm_num
          _ = (Nat.choose 8 6) ^ 2 * 8 ^ 20 := by decide
          _ ≤ (Nat.choose 8 6) ^ 2 * 8 ^ (20 * 6 * s / 8) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h20_20)
      · calc 2 ^ (8 * 8) ≤ (8 : ℕ) ^ 2 * 8 ^ 20 := by norm_num
          _ = (Nat.choose 8 7) ^ 2 * 8 ^ 20 := by decide
          _ ≤ (Nat.choose 8 7) ^ 2 * 8 ^ (20 * 7 * s / 8) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h20_20)
      · have h80 : 80 ≤ 20 * 8 * s / 8 := by omega
        calc 2 ^ (8 * 8) ≤ 1 * 8 ^ 80 := by norm_num
          _ = (Nat.choose 8 8) ^ 2 * 8 ^ 80 := by decide
          _ ≤ (Nat.choose 8 8) ^ 2 * 8 ^ (20 * 8 * s / 8) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h80)
  have hn9 : 9 ≤ n := by omega
  let PatsFin : Finset (Finset (Fin n × Fin n)) :=
    Finset.univ.filter fun Zf ↦ (↑Zf : Set (Fin n × Fin n)) ∈ Pats
  have hPats_eq_fin : Pats.ncard = PatsFin.card := by
    let f_coe : PatsFin → Pats := fun Zf ↦ ⟨↑Zf.1, (Finset.mem_filter.mp Zf.2).2⟩
    have hbij : Function.Bijective f_coe := by
      refine ⟨fun a b h ↦ Subtype.ext (Finset.coe_inj.mp (congrArg Subtype.val h)),
        fun ⟨Z, hZ⟩ ↦ ?_⟩
      refine ⟨⟨Z.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hZ⟩⟩, ?_⟩
      ext p; simp [f_coe]
    rw [← Nat.card_coe_set_eq Pats, ← Nat.card_eq_of_bijective f_coe hbij,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hPats_eq_fin]
  let PairsIJ : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ.powersetCard k) ×ˢ (Finset.univ.powersetCard k)
  have hPairsIJ_card : PairsIJ.card = (n.choose k) ^ 2 := by
    simp [PairsIJ, sq]
  let PatsForIJ : Finset (Fin n) × Finset (Fin n) → Finset (Finset (Fin n × Fin n)) :=
    fun ⟨I, J⟩ ↦ Finset.univ.filter fun Zf ↦
      ∃ M : Matrix (Fin n) (Fin n) F,
        M.rank = k ∧
        LinearIndependent F (fun i : I ↦ M i.1) ∧
        LinearIndependent F (fun j : J ↦ Mᵀ j.1) ∧
        (∑ i ∈ I, {j : Fin n | M i j ≠ 0}.ncard) +
          (∑ j ∈ J, {i : Fin n | M i j ≠ 0}.ncard) ≤ t_nnz ∧
        (↑Zf : Set (Fin n × Fin n)) = matrixSupport M
  have hcover_IJ : PatsFin ⊆ PairsIJ.biUnion PatsForIJ := by
    intro Zf hZf
    obtain ⟨M, ⟨hrk, _, I, J, hI, hJ, hI_li, hJ_li, hbd⟩, hMZ⟩ := (Finset.mem_filter.mp hZf).2
    refine Finset.mem_biUnion.mpr ⟨(I, J), ?_, ?_⟩
    · simp [PairsIJ, Finset.mem_powersetCard, hI, hJ]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M, hrk, hI_li, hJ_li, hbd, hMZ.symm⟩
  suffices hper_IJ : ∀ p ∈ PairsIJ, (PatsForIJ p).card ≤ n ^ (20 * k * s / n) by
    calc PatsFin.card
        ≤ (PairsIJ.biUnion PatsForIJ).card := Finset.card_le_card hcover_IJ
      _ ≤ ∑ p ∈ PairsIJ, (PatsForIJ p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ PairsIJ, n ^ (20 * k * s / n) := Finset.sum_le_sum hper_IJ
      _ = (n.choose k) ^ 2 * n ^ (20 * k * s / n) := by simp [hPairsIJ_card]
  rintro ⟨I, J⟩ hpIJ
  have hI_card : I.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpIJ).1).2
  have hJ_card : J.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpIJ).2).2
  let eI : Fin k ≃ I := (I.orderIsoOfFin hI_card).toEquiv
  let eJ : Fin k ≃ J := (J.orderIsoOfFin hJ_card).toEquiv
  let Carrier : Type := (I × Fin n) ⊕ (Fin n × J)
  have hCarrier_card : Fintype.card Carrier = 2 * k * n := by
    simp only [Carrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      hI_card, hJ_card]
    ring
  let ValidW : Finset (Finset Carrier) :=
    Finset.univ.filter fun W ↦ 2 * k ≤ W.card ∧ W.card ≤ t_nnz
  let PatsForW : Finset Carrier → Finset (Finset (Fin n × Fin n)) := fun W ↦
    (PatsForIJ (I, J)).filter fun Zf ↦
      (∀ i : I, ∀ j : Fin n, Sum.inl (i, j) ∈ W ↔ (i.1, j) ∈ Zf) ∧
      (∀ i : Fin n, ∀ j : J, Sum.inr (i, j) ∈ W ↔ (i, j.1) ∈ Zf)
  have hcover_W : PatsForIJ (I, J) ⊆ ValidW.biUnion PatsForW := by
    intro Zf hZf
    obtain ⟨M, hrk, hI_li, hJ_li, hbd, hMZ⟩ := (Finset.mem_filter.mp hZf).2
    let W : Finset Carrier := Finset.univ.filter fun c ↦
      match c with
      | Sum.inl (i, j) => (i.1, j) ∈ Zf
      | Sum.inr (i, j) => (i, j.1) ∈ Zf
    have hW_card_eq : W.card =
        (∑ i ∈ I, {j : Fin n | M i j ≠ 0}.ncard) +
        (∑ j ∈ J, {i : Fin n | M i j ≠ 0}.ncard) := by
      have hmem_Z : ∀ a b, (a, b) ∈ Zf ↔ M a b ≠ 0 := fun a b ↦ by
        have h := Set.ext_iff.mp hMZ (a, b)
        simpa [matrixSupport] using h
      have h1 : W.card =
          (Finset.univ.filter fun p : I × Fin n ↦ M p.1.1 p.2 ≠ 0).card +
          (Finset.univ.filter fun p : Fin n × J ↦ M p.1 p.2.1 ≠ 0).card := by
        rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]
        congr 1
        · refine Finset.sum_congr rfl fun p _ ↦ by simp [hmem_Z]
        · refine Finset.sum_congr rfl fun p _ ↦ by simp [hmem_Z]
      rw [h1]
      congr 1
      · rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product,
          ← Finset.sum_coe_sort I]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.card_filter, ← Set.ncard_coe_finset]
        exact congrArg Set.ncard (by ext j; simp)
      · rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product_right,
          ← Finset.sum_coe_sort J]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.card_filter, ← Set.ncard_coe_finset]
        exact congrArg Set.ncard (by ext i; simp)
    have hW_ge2k : 2 * k ≤ W.card := by
      rw [hW_card_eq]
      have hrow1 : ∀ i ∈ I, 1 ≤ {j : Fin n | M i j ≠ 0}.ncard := fun i hi ↦ by
        by_contra h0
        have hempty : {j : Fin n | M i j ≠ 0} = ∅ :=
          (Set.ncard_eq_zero (s := {j : Fin n | M i j ≠ 0})).mp (by omega)
        exact hI_li.ne_zero ⟨i, hi⟩ (funext fun j ↦ by
          have hj : j ∉ {j' : Fin n | M i j' ≠ 0} := by simp [hempty]
          simpa using hj)
      have hcol1 : ∀ j ∈ J, 1 ≤ {i : Fin n | M i j ≠ 0}.ncard := fun j hj ↦ by
        by_contra h0
        have hempty : {i : Fin n | M i j ≠ 0} = ∅ :=
          (Set.ncard_eq_zero (s := {i : Fin n | M i j ≠ 0})).mp (by omega)
        exact hJ_li.ne_zero ⟨j, hj⟩ (funext fun i ↦ by
          have hi : i ∉ {i' : Fin n | M i' j ≠ 0} := by simp [hempty]
          simpa using hi)
      have hsI : k ≤ ∑ i ∈ I, {j : Fin n | M i j ≠ 0}.ncard := by
        calc k = ∑ _i ∈ I, 1 := by simp [hI_card]
          _ ≤ _ := Finset.sum_le_sum hrow1
      have hsJ : k ≤ ∑ j ∈ J, {i : Fin n | M i j ≠ 0}.ncard := by
        calc k = ∑ _j ∈ J, 1 := by simp [hJ_card]
          _ ≤ _ := Finset.sum_le_sum hcol1
      omega
    refine Finset.mem_biUnion.mpr ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ W, hW_ge2k,
      hW_card_eq.trans_le hbd⟩, Finset.mem_filter.mpr ⟨hZf, ?_, ?_⟩⟩
    · intro i j; simp [W]
    · intro i j; simp [W]
  have hPatsForW_le : ∀ W ∈ ValidW,
      ∃ N_act ≤ min (n * n) (W.card * W.card / 4),
        (PatsForW W).card ≤ (N_act * (k + 1) + W.card).choose W.card := by
    intro W hW
    set m' := W.card
    let eW : Fin m' ≃ W :=
      (finCongr (Fintype.card_coe W).symm).trans (Fintype.equivFin W).symm
    let ActiveRows : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦ ∃ j : J, Sum.inr (i, j) ∈ W
    let ActiveCols : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ ∃ i : I, Sum.inl (i, j) ∈ W
    let Active : Finset (Fin n × Fin n) := ActiveRows ×ˢ ActiveCols
    set N_act := Active.card
    have hN_le : N_act ≤ min (n * n) (m' * m' / 4) := by
      refine le_min ?_ ?_
      · calc Active.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
          _ = n * n := by simp
      · let WR : Finset (I × Fin n) := Finset.univ.filter fun p ↦ Sum.inl p ∈ W
        let WC : Finset (Fin n × J) := Finset.univ.filter fun p ↦ Sum.inr p ∈ W
        have hW_split : WR.card + WC.card = m' := by
          have h1 : W.card =
              (Finset.univ.filter fun c : Carrier ↦ c ∈ W).card := by simp
          rw [show m' = W.card from rfl, h1, Finset.card_filter, Finset.card_filter,
            Finset.card_filter, Fintype.sum_sum_type]
        have hAR_le : ActiveRows.card ≤ WC.card := by
          have hsub : ActiveRows ⊆ WC.image Prod.fst := by
            intro i hi
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
            exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hAC_le : ActiveCols.card ≤ WR.card := by
          have hsub : ActiveCols ⊆ WR.image Prod.snd := by
            intro j hj
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
            exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hprod_eq : N_act = ActiveRows.card * ActiveCols.card := Finset.card_product _ _
        rw [hprod_eq, Nat.le_div_iff_mul_le (by omega : 0 < 4)]
        have hamgm : 4 * (WC.card * WR.card) ≤ (WR.card + WC.card) * (WR.card + WC.card) := by
          zify; nlinarith [sq_nonneg ((WR.card : ℤ) - (WC.card : ℤ))]
        have hmul_le : ActiveRows.card * ActiveCols.card ≤ WC.card * WR.card :=
          Nat.mul_le_mul hAR_le hAC_le
        rw [← hW_split]
        nlinarith
    refine ⟨N_act, hN_le, ?_⟩
    let eAct : Fin N_act ≃ Active :=
      (finCongr (Fintype.card_coe Active).symm).trans (Fintype.equivFin Active).symm
    let varR : I → Fin n → MvPolynomial (Fin m') F := fun i j ↦
      if h : Sum.inl (i, j) ∈ W then MvPolynomial.X (eW.symm ⟨Sum.inl (i, j), h⟩) else 0
    let varC : Fin n → J → MvPolynomial (Fin m') F := fun i j ↦
      if h : Sum.inr (i, j) ∈ W then MvPolynomial.X (eW.symm ⟨Sum.inr (i, j), h⟩) else 0
    let B_poly : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m') F) :=
      Matrix.of fun r c ↦ varR (eI r) (eJ c).1
    let f_poly : Fin N_act → MvPolynomial (Fin m') F := fun u ↦
      ∑ c : Fin k, ∑ r : Fin k,
        varC (eAct u).1.1 (eJ c) * B_poly.adjugate c r * varR (eI r) (eAct u).1.2
    have hvarR_deg : ∀ i j, (varR i j).totalDegree ≤ 1 := fun i j ↦ by
      dsimp only [varR]; split_ifs <;> simp [MvPolynomial.totalDegree_X]
    have hvarC_deg : ∀ i j, (varC i j).totalDegree ≤ 1 := fun i j ↦ by
      dsimp only [varC]; split_ifs <;> simp [MvPolynomial.totalDegree_X]
    have hadj_deg : ∀ c r : Fin k, (B_poly.adjugate c r).totalDegree ≤ k - 1 := by
      intro c r
      rw [Matrix.adjugate_apply, Matrix.det_apply']
      have hsum_deg : ∀ (S : Finset (Equiv.Perm (Fin k)))
          (g : Equiv.Perm (Fin k) → MvPolynomial (Fin m') F),
          (∀ σ ∈ S, (g σ).totalDegree ≤ k - 1) → (∑ σ ∈ S, g σ).totalDegree ≤ k - 1 := by
        intro S g hg
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (hg a (Finset.mem_insert_self a S))
              (ih fun σ hσ ↦ hg σ (Finset.mem_insert_of_mem hσ)))
      refine hsum_deg Finset.univ _ fun σ _ ↦ ?_
      set P_prod : MvPolynomial (Fin m') F :=
        ∏ j : Fin k, (B_poly.updateRow r (Pi.single c 1)) (σ j) j
      have hsign_deg : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m') F) *
          P_prod).totalDegree ≤ P_prod.totalDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
        · simp [hs]
        · have hc : (((-1 : ℤˣ) : ℤ) : MvPolynomial (Fin m') F) = MvPolynomial.C (-1 : F) := by
            simp
          rw [hs, hc]
          exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add])
      refine hsign_deg.trans ((totalDegree_finset_prod_le Finset.univ _).trans ?_)
      let j₀ : Fin k := σ.symm r
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj₀_deg : ((B_poly.updateRow r (Pi.single c 1)) (σ j₀) j₀).totalDegree = 0 := by
        have hσj₀ : σ j₀ = r := σ.apply_symm_apply r
        rw [hσj₀, Matrix.updateRow_self]
        by_cases hcj : j₀ = c <;> simp [hcj]
      rw [hj₀_deg, zero_add]
      calc ∑ j ∈ Finset.univ.erase j₀,
            ((B_poly.updateRow r (Pi.single c 1)) (σ j) j).totalDegree
          ≤ ∑ _j ∈ Finset.univ.erase j₀, 1 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hne : σ j ≠ r := fun hEq ↦
              Finset.ne_of_mem_erase hj (σ.injective (hEq.trans (σ.apply_symm_apply r).symm))
            rw [Matrix.updateRow_ne hne]
            exact hvarR_deg _ _
        _ = k - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
    have hf_deg : ∀ u : Fin N_act, (f_poly u).totalDegree ≤ k + 1 := by
      intro u
      have hsum_k : ∀ (S : Finset (Fin k)) (g : Fin k → MvPolynomial (Fin m') F),
          (∀ x ∈ S, (g x).totalDegree ≤ k + 1) → (∑ x ∈ S, g x).totalDegree ≤ k + 1 := by
        intro S g hg
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (hg a (Finset.mem_insert_self a S))
              (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)))
      have hterm_le : ∀ c r : Fin k,
          (varC (eAct u).1.1 (eJ c) * B_poly.adjugate c r *
            varR (eI r) (eAct u).1.2).totalDegree ≤ k + 1 := fun c r ↦ by
        calc (varC (eAct u).1.1 (eJ c) * B_poly.adjugate c r *
              varR (eI r) (eAct u).1.2).totalDegree
            ≤ (varC (eAct u).1.1 (eJ c) * B_poly.adjugate c r).totalDegree +
                (varR (eI r) (eAct u).1.2).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ (varC (eAct u).1.1 (eJ c)).totalDegree + (B_poly.adjugate c r).totalDegree +
                (varR (eI r) (eAct u).1.2).totalDegree :=
              Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
          _ ≤ 1 + (k - 1) + 1 :=
              Nat.add_le_add (Nat.add_le_add (hvarC_deg _ _) (hadj_deg c r)) (hvarR_deg _ _)
          _ = k + 1 := by omega
      exact hsum_k Finset.univ _ fun c _ ↦ hsum_k Finset.univ _ fun r _ ↦ hterm_le c r
    have hex_pt : ∀ Zf ∈ PatsForW W, ∃ a : Fin m' → F,
        (∀ p ∉ Active, p ∉ Zf) ∧
        (∀ u : Fin N_act, (eAct u).1 ∈ Zf ↔ MvPolynomial.eval a (f_poly u) ≠ 0) := by
      intro Zf hZf
      obtain ⟨hZf_IJ, hW_inl, hW_inr⟩ := Finset.mem_filter.mp hZf
      obtain ⟨M, hrk, hI_li, hJ_li, -, hMZ⟩ := (Finset.mem_filter.mp hZf_IJ).2
      have hmem_Z : ∀ a' b' : Fin n, (a', b') ∈ Zf ↔ M a' b' ≠ 0 := fun a' b' ↦ by
        have h := Set.ext_iff.mp hMZ (a', b')
        simpa [matrixSupport] using h
      let a : Fin m' → F := fun idx ↦
        match (eW idx).1 with
        | Sum.inl (i, j) => M i.1 j
        | Sum.inr (i, j) => M i j.1
      have heval_R : ∀ i : I, ∀ j : Fin n, MvPolynomial.eval a (varR i j) = M i.1 j := by
        intro i j
        dsimp only [varR]
        split_ifs with h
        · rw [MvPolynomial.eval_X]
          dsimp only [a]
          rw [Equiv.apply_symm_apply]
        · have hnot : (i.1, j) ∉ Zf := fun hz ↦ h ((hW_inl i j).mpr hz)
          have h0 : M i.1 j = 0 := not_ne_iff.mp ((not_iff_not.mpr (hmem_Z i.1 j)).mp hnot)
          exact h0.symm
      have heval_C : ∀ i : Fin n, ∀ j : J, MvPolynomial.eval a (varC i j) = M i j.1 := by
        intro i j
        dsimp only [varC]
        split_ifs with h
        · rw [MvPolynomial.eval_X]
          dsimp only [a]
          rw [Equiv.apply_symm_apply]
        · have hnot : (i, j.1) ∉ Zf := fun hz ↦ h ((hW_inr i j).mpr hz)
          have h0 : M i j.1 = 0 := not_ne_iff.mp ((not_iff_not.mpr (hmem_Z i j.1)).mp hnot)
          exact h0.symm
      let B : Matrix (Fin k) (Fin k) F := Matrix.of fun r c ↦ M (eI r).1 (eJ c).1
      have hcol_span : LinearMap.range M.mulVecLin =
          Submodule.span F (Set.range fun j : J ↦ Mᵀ j.1) := by
        refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          refine ⟨Pi.single j.1 1, ?_⟩
          ext i
          change (M *ᵥ Pi.single j.1 1) i = M i j.1
          rw [Matrix.mulVec_single_one]
          rfl
        · rw [finrank_span_eq_card hJ_li, Fintype.card_coe, hJ_card]
          exact hrk.symm
      have hα_col : ∀ j : Fin n, ∃ α : Fin k → F, ∀ i : Fin n,
          M i j = ∑ c : Fin k, α c * M i (eJ c).1 := by
        intro j
        have hmem : M.mulVecLin (Pi.single j 1) ∈
            Submodule.span F (Set.range fun j' : J ↦ Mᵀ j'.1) :=
          hcol_span ▸ ⟨Pi.single j 1, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨β, hβ⟩ := hmem
        refine ⟨fun c ↦ β (eJ c), fun i ↦ ?_⟩
        have hi := (congrFun hβ i).symm
        change (M *ᵥ Pi.single j 1) i = (∑ j' : J, β j' • Mᵀ j'.1) i at hi
        rw [Matrix.mulVec_single_one] at hi
        change M i j = (∑ j' : J, β j' • Mᵀ j'.1) i at hi
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply,
          ← Equiv.sum_comp eJ] using hi
      choose α hα using hα_col
      have hB_det_ne : B.det ≠ 0 := by
        intro hdet0
        have hdet_tr : Bᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
        obtain ⟨γ, hγ_ne, hγ0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_tr
        have hrow_dep : ∑ r : Fin k, γ r • M (eI r).1 = 0 := by
          ext j
          rw [Finset.sum_apply, Pi.zero_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          conv_lhs =>
            arg 2; ext r
            rw [hα j (eI r).1, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hc0 := congrFun hγ0 c
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply,
            Pi.zero_apply] at hc0
          have hfactor_c : (∑ r : Fin k, γ r * (α j c * M (eI r).1 (eJ c).1)) =
              α j c * ∑ r : Fin k, M (eI r).1 (eJ c).1 * γ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [hfactor_c, hc0, mul_zero]
        have hγ_zero : γ = 0 := by
          have hli_eI : LinearIndependent F (fun r : Fin k ↦ M (eI r).1) :=
            hI_li.comp eI eI.injective
          exact funext (Fintype.linearIndependent_iff.mp hli_eI γ hrow_dep)
        exact hγ_ne hγ_zero
      have hschur : ∀ i j : Fin n,
          B.det * M i j =
            ∑ c : Fin k, ∑ r : Fin k, M i (eJ c).1 * B.adjugate c r * M (eI r).1 j := by
        intro i j
        have hBα : B *ᵥ α j = fun r ↦ M (eI r).1 j := by
          ext r
          rw [hα j (eI r).1]
          simp [Matrix.mulVec, dotProduct, B, mul_comm]
        have hadj_Bα : B.adjugate *ᵥ (fun r ↦ M (eI r).1 j) = B.det • α j := by
          rw [← hBα, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        rw [hα j i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hc := congrFun hadj_Bα c
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hc
        calc B.det * (α j c * M i (eJ c).1)
            = M i (eJ c).1 * (B.det * α j c) := by ring
          _ = M i (eJ c).1 * ∑ r : Fin k, B.adjugate c r * M (eI r).1 j := by rw [← hc]
          _ = ∑ r : Fin k, M i (eJ c).1 * B.adjugate c r * M (eI r).1 j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
      have heval_B : (MvPolynomial.eval a).mapMatrix B_poly = B := by
        ext r c
        simpa [B_poly, B] using heval_R (eI r) (eJ c).1
      have heval_adj : ∀ c r : Fin k,
          MvPolynomial.eval a (B_poly.adjugate c r) = B.adjugate c r := by
        intro c r
        have h := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval a) B_poly) c) r
        rw [heval_B] at h
        exact h
      refine ⟨a, ?_, ?_⟩
      · intro ⟨i, j⟩ hp_not hp_in
        have hMij_ne : M i j ≠ 0 := (hmem_Z i j).mp hp_in
        have hprod_ne : B.det * M i j ≠ 0 := mul_ne_zero hB_det_ne hMij_ne
        rw [hschur i j] at hprod_ne
        simp only [Active, Finset.mem_product, not_and_or, ActiveRows, ActiveCols,
          Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hp_not
        apply hprod_ne
        rcases hp_not with hno_row | hno_col
        · refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
          have hnot_Z : (i, (eJ c).1) ∉ Zf := fun hz ↦ hno_row (eJ c) ((hW_inr i (eJ c)).mpr hz)
          have h0 : M i (eJ c).1 = 0 :=
            not_ne_iff.mp ((not_iff_not.mpr (hmem_Z i (eJ c).1)).mp hnot_Z)
          simp [h0]
        · refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
          have hnot_Z : ((eI r).1, j) ∉ Zf := fun hz ↦ hno_col (eI r) ((hW_inl (eI r) j).mpr hz)
          have h0 : M (eI r).1 j = 0 :=
            not_ne_iff.mp ((not_iff_not.mpr (hmem_Z (eI r).1 j)).mp hnot_Z)
          simp [h0]
      · intro u
        rw [hmem_Z (eAct u).1.1 (eAct u).1.2]
        have heval_fu : MvPolynomial.eval a (f_poly u) =
            B.det * M (eAct u).1.1 (eAct u).1.2 := by
          rw [hschur (eAct u).1.1 (eAct u).1.2]
          dsimp only [f_poly]
          simp only [map_sum, map_mul, heval_C, heval_adj, heval_R]
        rw [heval_fu]
        exact ⟨fun hne ↦ mul_ne_zero hB_det_ne hne, fun hne ↦ right_ne_zero_of_mul hne⟩
    choose pt_of hpt_off hpt_act using fun Zf : PatsForW W ↦ hex_pt Zf.1 Zf.2
    have hpt_inj : Function.Injective pt_of := by
      intro Z₁ Z₂ hEq
      refine Subtype.ext (Finset.ext fun p ↦ ?_)
      by_cases hp : p ∈ Active
      · let u : Fin N_act := eAct.symm ⟨p, hp⟩
        have hu : (eAct u).1 = p := congrArg Subtype.val (eAct.apply_symm_apply ⟨p, hp⟩)
        rw [← hu, hpt_act Z₁ u, hpt_act Z₂ u, hEq]
      · exact ⟨fun h1 ↦ (hpt_off Z₁ p hp h1).elim, fun h2 ↦ (hpt_off Z₂ p hp h2).elim⟩
    let pts : Finset (Fin m' → F) := Finset.univ.image pt_of
    have hpts_card : pts.card = (PatsForW W).card := by
      rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_coe]
    rw [← hpts_card]
    refine card_zeroPatterns_mvPolynomial_le f_poly hf_deg pts fun a ha b hb hsame ↦ ?_
    obtain ⟨Z₁, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Z₂, -, rfl⟩ := Finset.mem_image.mp hb
    congr 1
    refine Subtype.ext (Finset.ext fun p ↦ ?_)
    by_cases hp : p ∈ Active
    · let u : Fin N_act := eAct.symm ⟨p, hp⟩
      have hu : (eAct u).1 = p := congrArg Subtype.val (eAct.apply_symm_apply ⟨p, hp⟩)
      rw [← hu, hpt_act Z₁ u, hpt_act Z₂ u, not_iff_not]
      exact hsame u
    · exact ⟨fun h1 ↦ (hpt_off Z₁ p hp h1).elim, fun h2 ↦ (hpt_off Z₂ p hp h2).elim⟩
  choose N_of hN_of hcard_W using fun W : ValidW ↦ hPatsForW_le W.1 W.2
  have hreal_bound : ((PatsForIJ (I, J)).card : ℝ) ≤ ((n ^ (20 * k * s / n) : ℕ) : ℝ) := by
    have hbi : (PatsForIJ (I, J)).card ≤ ∑ W : ValidW, (PatsForW W.1).card := by
      calc (PatsForIJ (I, J)).card
          ≤ (ValidW.biUnion PatsForW).card := Finset.card_le_card hcover_W
        _ ≤ ∑ W ∈ ValidW, (PatsForW W).card := Finset.card_biUnion_le
        _ = ∑ W : ValidW, (PatsForW W.1).card := (Finset.sum_coe_sort ValidW _).symm
    calc ((PatsForIJ (I, J)).card : ℝ)
        ≤ ∑ W : ValidW, ((PatsForW W.1).card : ℝ) := by exact_mod_cast hbi
      _ ≤ ∑ W : ValidW,
            ((min (n * n) (W.1.card * W.1.card / 4) * (k + 1) + W.1.card).choose W.1.card : ℝ) := by
          refine Finset.sum_le_sum fun W _ ↦ ?_
          exact_mod_cast (hcard_W W).trans (Nat.choose_le_choose _
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hN_of W)) _))
      _ = ∑ m' ∈ Finset.Icc (2 * k) t_nnz,
            ∑ _W ∈ Finset.univ.powersetCard m' (α := Carrier),
              ((min (n * n) (m' * m' / 4) * (k + 1) + m').choose m' : ℝ) := by
          rw [Finset.sum_coe_sort ValidW (fun W ↦
            ((min (n * n) (W.card * W.card / 4) * (k + 1) + W.card).choose W.card : ℝ))]
          have hValid_eq : ValidW = (Finset.Icc (2 * k) t_nnz).biUnion
              (fun m' ↦ (Finset.univ : Finset Carrier).powersetCard m') := by
            ext W
            simp [ValidW, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
          rw [hValid_eq, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun W hW ↦ ?_
            rw [(Finset.mem_powersetCard.mp hW).2]
          · intro m₁ _ m₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro W h1 h2
            exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans
              (Finset.mem_powersetCard.mp h2).2)
      _ = ∑ m' ∈ Finset.Icc (2 * k) t_nnz,
            ((2 * k * n).choose m' : ℝ) *
              ((min (n * n) (m' * m' / 4) * (k + 1) + m').choose m' : ℝ) := by
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          simp [hCarrier_card]
      _ ≤ (n : ℝ) ^ (5 * t_nnz) := nks_layers_sum_le hn9 hk2
      _ ≤ ((n ^ (20 * k * s / n) : ℕ) : ℝ) := by
          push_cast
          exact pow_le_pow_right₀ (by exact_mod_cast hn_pos) h20_ge
  exact_mod_cast hreal_bound

/-! ### 3. Caro–Wei Diagonal-Rank Density Lower Bound -/

/-- Deterministic minimum-degree Caro–Wei independent set bound: every simple graph `G` on a finite
vertex set `V` contains an independent set `I` with `(I.card : ℝ) ≥ ∑ v : V, 1 / (deg(v) + 1)`. -/
private lemma exists_indepSet_card_ge_caroWei {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧
      (∑ v : V, 1 / (((G.neighborFinset v).card : ℝ) + 1)) ≤ (I.card : ℝ) := by
  classical
  suffices hind : ∀ S : Finset V, ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (↑I : Set V) ∧
      (∑ v ∈ S, 1 / (((S.filter (G.Adj v)).card : ℝ) + 1)) ≤ (I.card : ℝ) by
    obtain ⟨I, -, hInd, hbd⟩ := hind Finset.univ
    refine ⟨I, hInd, ?_⟩
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans_le hbd
    have hcard : (G.neighborFinset v).card = (Finset.univ.filter (G.Adj v)).card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext u; simp)
    rw [hcard]
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        S.exists_min_image (fun v ↦ (S.filter (G.Adj v)).card) hS
      let B : Finset V := insert v₀ (S.filter (G.Adj v₀))
      have hB_sub : B ⊆ S := Finset.insert_subset hv₀_mem (Finset.filter_subset _ S)
      have hv₀_not_filt : v₀ ∉ S.filter (G.Adj v₀) := by simp
      have hB_card : B.card = (S.filter (G.Adj v₀)).card + 1 :=
        Finset.card_insert_of_notMem hv₀_not_filt
      let S' : Finset V := S \ B
      have hS'_ssub : S' ⊂ S :=
        (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨v₀, hv₀_mem, fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)⟩
      obtain ⟨I', hI'_sub, hI'_ind, hI'_bd⟩ := ih S' hS'_ssub
      let I : Finset V := insert v₀ I'
      have hv₀_not_I' : v₀ ∉ I' := fun h ↦
        (Finset.mem_sdiff.mp (hI'_sub h)).2 (Finset.mem_insert_self _ _)
      have hI_sub : I ⊆ S := Finset.insert_subset hv₀_mem (hI'_sub.trans Finset.sdiff_subset)
      have hI_ind : G.IsIndepSet (↑I : Set V) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · have hbS' := Finset.mem_sdiff.mp (hI'_sub hb')
          exact fun hadj ↦ hbS'.2 (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hbS'.1, hadj⟩))
        · have haS' := Finset.mem_sdiff.mp (hI'_sub ha')
          exact fun hadj ↦ haS'.2 (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨haS'.1, hadj.symm⟩))
        · exact hI'_ind ha' hb' hab
      refine ⟨I, hI_sub, hI_ind, ?_⟩
      rw [Finset.card_insert_of_notMem hv₀_not_I', Nat.cast_add, Nat.cast_one]
      have hsplit : (∑ v ∈ S, 1 / (((S.filter (G.Adj v)).card : ℝ) + 1)) =
          (∑ v ∈ B, 1 / (((S.filter (G.Adj v)).card : ℝ) + 1)) +
          (∑ v ∈ S', 1 / (((S.filter (G.Adj v)).card : ℝ) + 1)) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB_sub]
      rw [hsplit, add_comm (I'.card : ℝ) 1]
      refine add_le_add ?_ ?_
      · calc ∑ v ∈ B, 1 / (((S.filter (G.Adj v)).card : ℝ) + 1)
            ≤ ∑ _v ∈ B, 1 / (((S.filter (G.Adj v₀)).card : ℝ) + 1) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hdeg_le : (S.filter (G.Adj v₀)).card ≤ (S.filter (G.Adj v)).card :=
                hv₀_min v (hB_sub hv)
              exact one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hdeg_le 1)
          _ = 1 := by
              rw [Finset.sum_const, nsmul_eq_mul, hB_card, Nat.cast_add, Nat.cast_one,
                mul_one_div_cancel (by positivity)]
      · refine (Finset.sum_le_sum fun v _ ↦ ?_).trans hI'_bd
        have hsub_deg : (S'.filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hsub_deg 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩

/-- **Low-Rank Nonzero-Diagonal Density Lower Bound**
(Alon–Balla–Gishboliner–Mond–Mousset 2020, Lemma 2.5): any `n × n` matrix `M` over a field `F`
with nonzero diagonal entries satisfies `n ^ 2 ≤ 4 * M.rank * (matrixSupport M).ncard`. -/
theorem low_rank_diag_nonzero_entries_ge {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (hdiag : ∀ i : Fin n, M i i ≠ 0) :
    n ^ 2 ≤ 4 * M.rank * (matrixSupport M).ncard := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  set k := M.rank
  set s := (matrixSupport M).ncard
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i ≠ j ∧ (M i j ≠ 0 ∨ M j i ≠ 0)
      symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  obtain ⟨I, hI_ind, hI_cw⟩ := exists_indepSet_card_ge_caroWei G
  have hI_le_k : I.card ≤ k := by
    let MI : Matrix I I F := M.submatrix Subtype.val Subtype.val
    have hMI_diag : MI = Matrix.diagonal fun i : I ↦ M i.1 i.1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      by_cases hij : i = j
      · subst hij; simp [MI]
      · have hnot_adj : ¬ G.Adj i j := hI_ind hi hj hij
        have hMij0 : M i j = 0 := by
          by_contra hne
          exact hnot_adj ⟨hij, Or.inl hne⟩
        have hne_sub : (⟨i, hi⟩ : I) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
        simp [MI, hMij0, Matrix.diagonal_apply_ne _ hne_sub]
    have hMI_det : MI.det ≠ 0 := by
      rw [hMI_diag, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      intro i _; exact hdiag i.1
    have hMI_rank : MI.rank = I.card := by
      rw [Matrix.rank_of_det_ne_zero hMI_det, Fintype.card_coe]
    rw [← hMI_rank]
    exact Matrix.rank_submatrix_le M Subtype.val Subtype.val
  have hsum_deg : (∑ i : Fin n, (((G.neighborFinset i).card : ℝ) + 1)) ≤ 4 * (s : ℝ) := by
    have hs_eq : s = (Finset.univ.filter fun p : Fin n × Fin n ↦ M p.1 p.2 ≠ 0).card := by
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext p; simp [matrixSupport])
    have hdeg_le : ∀ i : Fin n,
        (G.neighborFinset i).card + 1 ≤
          (Finset.univ.filter fun j : Fin n ↦ M i j ≠ 0).card +
          (Finset.univ.filter fun j : Fin n ↦ M j i ≠ 0).card := by
      intro i
      have hsub_nbhd : G.neighborFinset i ⊆
          ((Finset.univ.filter fun j ↦ M i j ≠ 0).erase i) ∪
          ((Finset.univ.filter fun j ↦ M j i ≠ 0).erase i) := by
        intro j hj
        have hj' : G.Adj i j := by simpa [SimpleGraph.neighborFinset_eq_filter] using hj
        obtain ⟨hne, h1 | h2⟩ := hj'
        · exact Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩⟩)
      have hi_in : i ∈ Finset.univ.filter fun j : Fin n ↦ M i j ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdiag i⟩
      have h1 := (Finset.card_le_card hsub_nbhd).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_erase_of_mem hi_in
      have h4 : ((Finset.univ.filter fun j ↦ M j i ≠ 0).erase i).card ≤
          (Finset.univ.filter fun j ↦ M j i ≠ 0).card := Finset.card_erase_le
      have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n ↦ M i j ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, hi_in⟩
      omega
    have hsum_nat : (∑ i : Fin n, ((G.neighborFinset i).card + 1)) ≤ 2 * s := by
      calc ∑ i : Fin n, ((G.neighborFinset i).card + 1)
          ≤ ∑ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ M i j ≠ 0).card +
              (Finset.univ.filter fun j : Fin n ↦ M j i ≠ 0).card) :=
            Finset.sum_le_sum fun i _ ↦ hdeg_le i
        _ = s + s := by
            rw [Finset.sum_add_distrib, hs_eq, ← Finset.univ_product_univ, Finset.card_filter]
            congr 1
            · rw [Finset.sum_product]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _
            · rw [Finset.sum_product_right]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _
        _ = 2 * s := (two_mul s).symm
    have hsumR : (∑ i : Fin n, (((G.neighborFinset i).card : ℝ) + 1)) ≤ 2 * (s : ℝ) := by
      exact_mod_cast hsum_nat
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  have hcs : ((n : ℝ) ^ 2) ≤
      (∑ i : Fin n, 1 / (((G.neighborFinset i).card : ℝ) + 1)) *
      (∑ i : Fin n, (((G.neighborFinset i).card : ℝ) + 1)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ 1 / Real.sqrt (((G.neighborFinset i).card : ℝ) + 1))
      (fun i ↦ Real.sqrt (((G.neighborFinset i).card : ℝ) + 1))
    have hlhs : (∑ i : Fin n,
        (1 / Real.sqrt (((G.neighborFinset i).card : ℝ) + 1)) *
          Real.sqrt (((G.neighborFinset i).card : ℝ) + 1)) = (n : ℝ) := by
      calc _ = ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpos : 0 < Real.sqrt (((G.neighborFinset i).card : ℝ) + 1) :=
              Real.sqrt_pos.mpr (by positivity)
            exact one_div_mul_cancel hpos.ne'
        _ = (n : ℝ) := by simp
    rw [hlhs] at h
    refine h.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    · refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (by positivity)
  have hfinalR : ((n : ℝ) ^ 2) ≤ 4 * (k : ℝ) * (s : ℝ) := by
    calc (n : ℝ) ^ 2
        ≤ (∑ i : Fin n, 1 / (((G.neighborFinset i).card : ℝ) + 1)) *
            (∑ i : Fin n, (((G.neighborFinset i).card : ℝ) + 1)) := hcs
      _ ≤ (I.card : ℝ) * (4 * (s : ℝ)) :=
          mul_le_mul hI_cw hsum_deg
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _)
      _ ≤ (k : ℝ) * (4 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI_le_k) (by positivity)
      _ = 4 * (k : ℝ) * (s : ℝ) := by ring
  exact_mod_cast hfinalR

/-! ### 4. Internal Non-Vacuity Check -/

private example :
    let M : Matrix (Fin 2) (Fin 2) ℚ := 1
    2 ^ 2 ≤ 4 * M.rank * (matrixSupport M).ncard := by
  intro M
  exact low_rank_diag_nonzero_entries_ge M fun i ↦ by fin_cases i <;> norm_num [M]

end PaperLib.InformationTheory.Coding
