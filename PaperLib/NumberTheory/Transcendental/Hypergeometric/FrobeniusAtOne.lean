/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Transcendental.Hypergeometric.FrobeniusOperator

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local Frobenius Solutions at `z = 1`

Constructs `m` local Frobenius solutions of the generalized hypergeometric ODE at `z = 1` in
`w = 1 - z` for `D : InterlacingPair` under standard Lean axioms: `m - 1` holomorphic solutions
`frobOneHoloFun D j` on `ball 1 r₁` and one `(1 - z)^{-1/2}`-branching solution `frobOneSingFun D`
on `ball 1 r₁ \ [1, ∞)` with continuation `frobOneSingContFun D` on `ball 1 r₁ \ (-∞, 1]`.

## Main definitions

* `PaperLib.Hypergeometric.oneQ`, `PaperLib.Hypergeometric.oneR`: shifted recurrence polynomials.
* `PaperLib.Hypergeometric.oneRatioBound`, `PaperLib.Hypergeometric.frobOneConst`,
  `PaperLib.Hypergeometric.frobOneRadius`: ratio bound `B₁`, growth base `K₁`, and radius `r₁`.
* `PaperLib.Hypergeometric.frobOneHoloCoeff`, `PaperLib.Hypergeometric.frobOneSingCoeff`: series
  recurrence coefficients at `z = 1`.
* `PaperLib.Hypergeometric.frobOneHoloFun`, `PaperLib.Hypergeometric.frobOneSingFun`,
  `PaperLib.Hypergeometric.frobOneSingContFun`: holomorphic and singular solution branches.

## Main results

* `PaperLib.Hypergeometric.oneR_zero_eq`: closed formula for the indicial polynomial `R_0`.
* `PaperLib.Hypergeometric.frobOneHoloFun_ode`, `PaperLib.Hypergeometric.frobOneSingFun_ode`,
  `PaperLib.Hypergeometric.frobOneSingContFun_ode`: ODE satisfaction on slit and punctured domains.
* `PaperLib.Hypergeometric.frobOneSingContFun_eq_of_im_pos`,
  `PaperLib.Hypergeometric.frobOneSingContFun_eq_of_im_neg`: `H_±` continuation signs (`±1`).
* `PaperLib.Hypergeometric.frobOneHoloFun_bddOn_half`,
  `PaperLib.Hypergeometric.frobOneSingFun_bound_half`: bounds on `‖1 - z‖ ≤ r₁ / 2`.
* `PaperLib.Hypergeometric.frobOneFun_linearIndependent`: `ℂ`-linear independence on
  `ball 1 r₁ \ [1, ∞)`.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354. DOI: 10.1007/BF01393900.
* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw-Hill,
  New York, 1955, Chapter 4.

## Tags

hypergeometric ODE, Frobenius method, regular singular point, local solution basis
-/

public section

open Filter Finset Metric Polynomial Set Topology
open scoped Nat Polynomial

namespace PaperLib.Hypergeometric

section FrobeniusAtOne

/-- Polynomial coefficient `Q_r(W)` of `w^r g^{(r)}(w)` in `w^{m-1} (L_D f)(1 - w)` where
`f(z) = g(1 - z)` and `w = 1 - z`. -/
noncomputable def oneQ (D : InterlacingPair) (r : ℕ) : ℂ[X] :=
  if r = D.m then
    Polynomial.C ((-1 : ℂ) ^ D.m) * (1 - Polynomial.X) ^ D.m
  else if r < D.m then
    Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ (D.m - 1 - r) *
      (Polynomial.C (diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r) -
        (1 - Polynomial.X) *
          Polynomial.C (diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r)) *
      (1 - Polynomial.X) ^ r
  else 0

/-- Polynomial `R_s(X) = ∑_{r=0}^m Q_r.coeff s * descPochhammer ℂ r` in the recurrence at
`w = 0`. -/
noncomputable def oneR (D : InterlacingPair) (s : ℕ) : ℂ[X] :=
  ∑ r ∈ Finset.range (D.m + 1), Polynomial.C ((oneQ D r).coeff s) * descPochhammer ℂ r

private lemma natDegree_one_sub_X_pow (k : ℕ) :
    ((1 - Polynomial.X : ℂ[X]) ^ k).natDegree ≤ k := by
  refine (Polynomial.natDegree_pow_le).trans ?_
  have h1 : (1 - Polynomial.X : ℂ[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  nlinarith

lemma oneQ_natDegree_le (D : InterlacingPair) (r : ℕ) : (oneQ D r).natDegree ≤ D.m := by
  dsimp only [oneQ]
  split_ifs with h1 h2
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simpa using natDegree_one_sub_X_pow D.m
  · have hdeg1 : (Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ (D.m - 1 - r)).natDegree ≤
        D.m - 1 - r :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have hdeg2 :
        (Polynomial.C (diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r) -
          (1 - Polynomial.X) *
            Polynomial.C (diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r)).natDegree ≤
          1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_C, add_zero]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hdeg3 : ((1 - Polynomial.X : ℂ[X]) ^ r).natDegree ≤ r := natDegree_one_sub_X_pow r
    have h12 := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg1 hdeg2)
    have h123 := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h12 hdeg3)
    omega
  · simp

lemma oneQ_coeff_zero_of_lt (D : InterlacingPair) {r : ℕ} (hr : r < D.m - 1) :
    (oneQ D r).coeff 0 = 0 := by
  have hne : r ≠ D.m := by omega
  have hlt : r < D.m := by omega
  have hpos : 0 < D.m - 1 - r := by omega
  dsimp only [oneQ]
  simp only [hne, hlt, ↓reduceIte]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [zero_pow (ne_of_gt hpos)]

lemma oneQ_coeff_eq_zero_of_lt_sub (D : InterlacingPair) {r s : ℕ} (hr : r < D.m)
    (hs : s < D.m - 1 - r) : (oneQ D r).coeff s = 0 := by
  have hne : r ≠ D.m := ne_of_lt hr
  dsimp only [oneQ]
  simp only [hne, hr, ↓reduceIte]
  have hmul : Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ (D.m - 1 - r) *
      (Polynomial.C (diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r) -
        (1 - Polynomial.X) *
          Polynomial.C (diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r)) *
      (1 - Polynomial.X) ^ r =
      Polynomial.X ^ (D.m - 1 - r) *
        (Polynomial.C ((-1 : ℂ) ^ r) *
          (Polynomial.C (diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r) -
            (1 - Polynomial.X) *
              Polynomial.C (diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r)) *
          (1 - Polynomial.X) ^ r) := by
    ring
  rw [hmul, Polynomial.coeff_X_pow_mul']
  simp [not_le.mpr hs]

lemma oneR_zero_eq (D : InterlacingPair) :
    oneR D 0 = Polynomial.C ((-1 : ℂ) ^ D.m) *
      (descPochhammer ℂ (D.m - 1) * (Polynomial.X + Polynomial.C (1 / 2 : ℂ))) := by
  dsimp only [oneR]
  have hm1 : D.m - 1 + 1 = D.m := Nat.sub_add_cancel D.hm
  rw [Finset.sum_range_succ]
  conv_lhs => arg 1; rw [← hm1]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [zero_add]
    have hQm : (oneQ D D.m).coeff 0 = (-1 : ℂ) ^ D.m := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [oneQ]
    have hQpred : (oneQ D (D.m - 1)).coeff 0 =
        (-1 : ℂ) ^ (D.m - 1) * ((1 / 2 : ℂ) - (D.m : ℂ)) := by
      have hne : D.m - 1 ≠ D.m := by have := D.hm; omega
      have hlt : D.m - 1 < D.m := by have := D.hm; omega
      rw [Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [oneQ]
      simp only [hne, hlt, ↓reduceIte, Nat.sub_self, pow_zero, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, sub_zero, one_pow, mul_one, one_mul]
      rw [D.diffPolyCoeff_B_sub_A_pred]
    rw [hQm, hQpred]
    have hdp : descPochhammer ℂ D.m =
        descPochhammer ℂ (D.m - 1) * (Polynomial.X - Polynomial.C ((D.m - 1 : ℕ) : ℂ)) := by
      conv_lhs => rw [← hm1]
      rw [descPochhammer_succ_right]
      simp
    rw [hdp]
    have hneg1 : (-1 : ℂ) ^ (D.m - 1) = -((-1 : ℂ) ^ D.m) := by
      have hpow : (-1 : ℂ) ^ D.m = (-1 : ℂ) ^ (D.m - 1) * (-1 : ℂ) := by
        conv_lhs => rw [← hm1, pow_succ]
      linear_combination hpow
    have hcast : ((D.m - 1 : ℕ) : ℂ) = (D.m : ℂ) - 1 := by
      rw [Nat.cast_sub D.hm, Nat.cast_one]
    rw [hneg1, hcast]
    have hC : Polynomial.C (-((-1 : ℂ) ^ D.m) * ((1 / 2 : ℂ) - (D.m : ℂ))) =
        Polynomial.C ((-1 : ℂ) ^ D.m) * Polynomial.C ((D.m : ℂ) - (1 / 2 : ℂ)) := by
      rw [← map_mul]; congr 1; ring
    rw [hC]
    have hdiff : Polynomial.C ((D.m : ℂ) - (1 / 2 : ℂ)) - Polynomial.C ((D.m : ℂ) - 1) =
        Polynomial.C (1 / 2 : ℂ) := by
      rw [← map_sub]; congr 1; ring
    linear_combination Polynomial.C ((-1 : ℂ) ^ D.m) * descPochhammer ℂ (D.m - 1) * hdiff
  · intro r hr
    rw [oneQ_coeff_zero_of_lt D (Finset.mem_range.mp hr), map_zero, zero_mul]

private lemma descPochhammer_eval_eq_prod' (k : ℕ) (x : ℂ) :
    (descPochhammer ℂ k).eval x = ∏ i ∈ Finset.range k, (x - (i : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Finset.prod_range_succ]

lemma oneR_eval_eq_zero_of_lt (D : InterlacingPair) {N s : ℕ} (hN : N < D.m - 1) (hs : s ≤ N) :
    (oneR D s).eval (((N - s : ℕ) : ℂ)) = 0 := by
  dsimp only [oneR]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  by_cases hle : r ≤ N - s
  · have hr_lt : r < D.m := by omega
    have hs_lt : s < D.m - 1 - r := by omega
    rw [oneQ_coeff_eq_zero_of_lt_sub D hr_lt hs_lt, zero_mul]
  · have hlt : N - s < r := by omega
    rw [descPochhammer_eval_eq_prod']
    have hzero : ∏ i ∈ Finset.range r, (((N - s : ℕ) : ℂ) - (i : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp)
    rw [hzero, mul_zero]

lemma oneR_natDegree_le (D : InterlacingPair) (s : ℕ) : (oneR D s).natDegree ≤ D.m := by
  dsimp only [oneR]
  have hterm : ∀ r ∈ Finset.range (D.m + 1),
      (Polynomial.C ((oneQ D r).coeff s) * descPochhammer ℂ r).natDegree ≤ D.m := by
    intro r hr
    have hr_le : r ≤ D.m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    have hdp : ∀ k : ℕ, (descPochhammer ℂ k).natDegree ≤ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right]
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (Polynomial.X - (k : ℂ[X])).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        exact Nat.add_le_add ih h1
    exact (hdp r).trans hr_le
  have hsum : ∀ t : Finset ℕ, (∀ r ∈ t,
      (Polynomial.C ((oneQ D r).coeff s) * descPochhammer ℂ r).natDegree ≤ D.m) →
      (∑ r ∈ t, Polynomial.C ((oneQ D r).coeff s) * descPochhammer ℂ r).natDegree ≤ D.m := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (h a (Finset.mem_insert_self a t))
          (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr)))
  exact hsum _ hterm

lemma oneR_zero_eval_sing_ne_zero (D : InterlacingPair) {N : ℕ} (hN : 1 ≤ N) :
    (oneR D 0).eval (-(1 / 2 : ℂ) + (N : ℂ)) ≠ 0 := by
  rw [oneR_zero_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_prod', Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero ?_ ?_)
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hcast : -(1 / 2 : ℂ) + (N : ℂ) - (i : ℂ) =
        ((-(1 / 2 : ℝ) + (N : ℝ) - (i : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    refine Complex.ofReal_ne_zero.mpr fun h0 ↦ ?_
    have h2 : (2 * (N : ℤ) - 2 * (i : ℤ) : ℝ) = 1 := by push_cast; linarith
    have hint : (2 * (N : ℤ) - 2 * (i : ℤ)) = 1 := by exact_mod_cast h2
    omega
  · have hcast : -(1 / 2 : ℂ) + (N : ℂ) + (1 / 2 : ℂ) = (N : ℂ) := by ring
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (by omega)

lemma oneR_zero_eval_holo_ne_zero (D : InterlacingPair) {N : ℕ} (hN : D.m - 1 ≤ N) :
    (oneR D 0).eval (N : ℂ) ≠ 0 := by
  rw [oneR_zero_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_prod', Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero ?_ ?_)
  · refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi_lt : i < D.m - 1 := Finset.mem_range.mp hi
    have hpos : (0 : ℝ) < (N : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hi_lt hN)
      linarith
    have hcast : (N : ℂ) - (i : ℂ) = (((N : ℝ) - (i : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  · have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
    have hcast : (N : ℂ) + (1 / 2 : ℂ) = (((N : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

private lemma norm_poly_eval_le_const_mul_pow (P : ℂ[X]) {d : ℕ} (hdeg : P.natDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ C * ‖z‖ ^ d := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z hz ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [norm_mul, norm_pow]
  have hk_le : k ≤ d := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hdeg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hk_le) (norm_nonneg _)

lemma exists_oneRatioBound (D : InterlacingPair) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ N : ℕ, 1 ≤ N → ∀ s ∈ Finset.range (D.m + 1), s ≤ N →
        ‖(oneR D s).eval (-(1 / 2 : ℂ) + ((N - s : ℕ) : ℂ)) /
          (oneR D 0).eval (-(1 / 2 : ℂ) + (N : ℂ))‖ ≤ B) ∧
      (∀ N : ℕ, D.m - 1 ≤ N → ∀ s ∈ Finset.range (D.m + 1), s ≤ N →
        ‖(oneR D s).eval ((N - s : ℕ) : ℂ) / (oneR D 0).eval (N : ℂ)‖ ≤ B) := by
  have hC : ∀ s : Fin (D.m + 1), ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ → ‖(oneR D s.1).eval z‖ ≤ C * ‖z‖ ^ D.m := fun s ↦
    norm_poly_eval_le_const_mul_pow (oneR D s.1) (oneR_natDegree_le D s.1)
  choose C hC0 hC using hC
  let Cmax : ℝ := ∑ s : Fin (D.m + 1), C s
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun i _ ↦ hC0 i
  have hCmax : ∀ s ∈ Finset.range (D.m + 1), ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖(oneR D s).eval z‖ ≤ Cmax * ‖z‖ ^ D.m := by
    intro s hs z hz
    have hle := hC ⟨s, Finset.mem_range.mp hs⟩ z hz
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact Finset.single_le_sum (f := C) (fun i _ ↦ hC0 i)
      (Finset.mem_univ (⟨s, Finset.mem_range.mp hs⟩ : Fin (D.m + 1)))
  let N₀ : ℕ := 2 * D.m + 3
  have htail_bound : ∀ (ρ : ℝ), -(1 / 2 : ℝ) ≤ ρ → ρ ≤ 0 →
      ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Finset.range (D.m + 1), s ≤ N →
        ‖(oneR D s).eval ((ρ : ℂ) + ((N - s : ℕ) : ℂ)) /
          (oneR D 0).eval ((ρ : ℂ) + (N : ℂ))‖ ≤ Cmax * (3 : ℝ) ^ D.m := by
    intro ρ hρ1 hρ2 N hN s hs hsN
    have hs_le : s ≤ D.m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hnum_arg : 1 ≤ ‖(ρ : ℂ) + ((N - s : ℕ) : ℂ)‖ := by
      have hcast : (ρ : ℂ) + ((N - s : ℕ) : ℂ) = (((ρ + ((N - s : ℕ) : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hge : (2 : ℝ) ≤ ((N - s : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N - s by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hnum_le : ‖(oneR D s).eval ((ρ : ℂ) + ((N - s : ℕ) : ℂ))‖ ≤
        Cmax * ((N : ℝ) + 1) ^ D.m := by
      refine (hCmax s hs _ hnum_arg).trans ?_
      have harg_le : ‖(ρ : ℂ) + ((N - s : ℕ) : ℂ)‖ ≤ (N : ℝ) + 1 := by
        have hcast : (ρ : ℂ) + ((N - s : ℕ) : ℂ) = (((ρ + ((N - s : ℕ) : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
        have hle_ns : ((N - s : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N s
        have hge : (2 : ℝ) ≤ ((N - s : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N - s by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) harg_le D.m) hCmax0
    have hden_ge : (((N : ℝ) + 1) / 3) ^ D.m ≤ ‖(oneR D 0).eval ((ρ : ℂ) + (N : ℂ))‖ := by
      rw [oneR_zero_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        descPochhammer_eval_eq_prod', Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
      have hm1 : D.m - 1 + 1 = D.m := Nat.sub_add_cancel D.hm
      conv_lhs => rw [← hm1, pow_succ]
      have hprod_ge : (((N : ℝ) + 1) / 3) ^ (D.m - 1) ≤
          ∏ i ∈ Finset.range (D.m - 1), ‖(ρ : ℂ) + (N : ℂ) - (i : ℂ)‖ := by
        have hcard : (((N : ℝ) + 1) / 3) ^ (D.m - 1) =
            ∏ _i ∈ Finset.range (D.m - 1), (((N : ℝ) + 1) / 3) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hcard]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have hi_lt : i < D.m - 1 := Finset.mem_range.mp hi
        have hcast : (ρ : ℂ) + (N : ℂ) - (i : ℂ) = (((ρ + (N : ℝ) - (i : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
        have hN_ge : (2 * (D.m : ℝ) + 3) ≤ (N : ℝ) := by exact_mod_cast hN
        have hi_le : (i : ℝ) ≤ (D.m : ℝ) := by exact_mod_cast (by omega : i ≤ D.m)
        have hval : ((N : ℝ) + 1) / 3 ≤ ρ + (N : ℝ) - (i : ℝ) := by linarith
        rw [abs_of_nonneg (by linarith)]
        exact hval
      have hlast_ge : ((N : ℝ) + 1) / 3 ≤ ‖(ρ : ℂ) + (N : ℂ) + (1 / 2 : ℂ)‖ := by
        have hcast : (ρ : ℂ) + (N : ℂ) + (1 / 2 : ℂ) = (((ρ + (N : ℝ) + 1 / 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
        have hN_ge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact mul_le_mul hprod_ge hlast_ge (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    rw [norm_div]
    have hden_pos : 0 < (((N : ℝ) + 1) / 3) ^ D.m := by positivity
    refine (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge).trans_eq ?_
    rw [div_pow]
    have hpow_ne : ((N : ℝ) + 1) ^ D.m ≠ 0 := by positivity
    field_simp [hpow_ne]
  let S_sing : ℝ := ∑ N ∈ Finset.range N₀, ∑ s ∈ Finset.range (D.m + 1),
    ‖(oneR D s).eval (-(1 / 2 : ℂ) + ((N - s : ℕ) : ℂ)) /
      (oneR D 0).eval (-(1 / 2 : ℂ) + (N : ℂ))‖
  let S_holo : ℝ := ∑ N ∈ Finset.range N₀, ∑ s ∈ Finset.range (D.m + 1),
    ‖(oneR D s).eval ((N - s : ℕ) : ℂ) / (oneR D 0).eval (N : ℂ)‖
  refine ⟨max 1 (max (Cmax * (3 : ℝ) ^ D.m) (max S_sing S_holo)), le_max_left _ _, ?_, ?_⟩
  · intro N hN s hs hsN
    by_cases hbig : N₀ ≤ N
    · refine (le_trans ?_ (le_max_left _ _)).trans (le_max_right _ _)
      have h := htail_bound (-(1 / 2 : ℝ)) le_rfl (by norm_num) N hbig s hs hsN
      simpa using h
    · have hlt : N < N₀ := not_le.mp hbig
      have hinner : ‖(oneR D s).eval (-(1 / 2 : ℂ) + ((N - s : ℕ) : ℂ)) /
            (oneR D 0).eval (-(1 / 2 : ℂ) + (N : ℂ))‖ ≤
          ∑ s' ∈ Finset.range (D.m + 1),
            ‖(oneR D s').eval (-(1 / 2 : ℂ) + ((N - s' : ℕ) : ℂ)) /
              (oneR D 0).eval (-(1 / 2 : ℂ) + (N : ℂ))‖ :=
        Finset.single_le_sum (f := fun s' ↦
          ‖(oneR D s').eval (-(1 / 2 : ℂ) + ((N - s' : ℕ) : ℂ)) /
            (oneR D 0).eval (-(1 / 2 : ℂ) + (N : ℂ))‖) (fun _ _ ↦ norm_nonneg _) hs
      have houter : (∑ s' ∈ Finset.range (D.m + 1),
            ‖(oneR D s').eval (-(1 / 2 : ℂ) + ((N - s' : ℕ) : ℂ)) /
              (oneR D 0).eval (-(1 / 2 : ℂ) + (N : ℂ))‖) ≤ S_sing :=
        Finset.single_le_sum (f := fun N' ↦ ∑ s' ∈ Finset.range (D.m + 1),
          ‖(oneR D s').eval (-(1 / 2 : ℂ) + ((N' - s' : ℕ) : ℂ)) /
            (oneR D 0).eval (-(1 / 2 : ℂ) + (N' : ℂ))‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hlt)
      exact ((hinner.trans houter).trans (le_max_left _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · intro N hN s hs hsN
    by_cases hbig : N₀ ≤ N
    · refine (le_trans ?_ (le_max_left _ _)).trans (le_max_right _ _)
      have h := htail_bound (0 : ℝ) (by norm_num) le_rfl N hbig s hs hsN
      simpa using h
    · have hlt : N < N₀ := not_le.mp hbig
      have hinner : ‖(oneR D s).eval ((N - s : ℕ) : ℂ) / (oneR D 0).eval (N : ℂ)‖ ≤
          ∑ s' ∈ Finset.range (D.m + 1),
            ‖(oneR D s').eval ((N - s' : ℕ) : ℂ) / (oneR D 0).eval (N : ℂ)‖ :=
        Finset.single_le_sum (f := fun s' ↦
          ‖(oneR D s').eval ((N - s' : ℕ) : ℂ) / (oneR D 0).eval (N : ℂ)‖)
          (fun _ _ ↦ norm_nonneg _) hs
      have houter : (∑ s' ∈ Finset.range (D.m + 1),
            ‖(oneR D s').eval ((N - s' : ℕ) : ℂ) / (oneR D 0).eval (N : ℂ)‖) ≤ S_holo :=
        Finset.single_le_sum (f := fun N' ↦ ∑ s' ∈ Finset.range (D.m + 1),
          ‖(oneR D s').eval ((N' - s' : ℕ) : ℂ) / (oneR D 0).eval (N' : ℂ)‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hlt)
      exact ((hinner.trans houter).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

/-- Chosen uniform ratio bound `B ≥ 1` for the recurrences at `z = 1`. -/
noncomputable def oneRatioBound (D : InterlacingPair) : ℝ :=
  (exists_oneRatioBound D).choose

lemma oneRatioBound_ge_one (D : InterlacingPair) : 1 ≤ oneRatioBound D :=
  (exists_oneRatioBound D).choose_spec.1

lemma oneRatioBound_sing (D : InterlacingPair) {N : ℕ} (hN : 1 ≤ N)
    {s : ℕ} (hs : s ∈ Finset.range (D.m + 1)) (hsN : s ≤ N) :
    ‖(oneR D s).eval (-(1 / 2 : ℂ) + ((N - s : ℕ) : ℂ)) /
      (oneR D 0).eval (-(1 / 2 : ℂ) + (N : ℂ))‖ ≤ oneRatioBound D :=
  (exists_oneRatioBound D).choose_spec.2.1 N hN s hs hsN

lemma oneRatioBound_holo (D : InterlacingPair) {N : ℕ} (hN : D.m - 1 ≤ N)
    {s : ℕ} (hs : s ∈ Finset.range (D.m + 1)) (hsN : s ≤ N) :
    ‖(oneR D s).eval ((N - s : ℕ) : ℂ) / (oneR D 0).eval (N : ℂ)‖ ≤ oneRatioBound D :=
  (exists_oneRatioBound D).choose_spec.2.2 N hN s hs hsN

/-- Geometric growth base `K₁ ≥ 1` for all Frobenius series at `z = 1`. -/
noncomputable def frobOneConst (D : InterlacingPair) : ℝ :=
  (D.m : ℝ) * oneRatioBound D + 1

lemma frobOneConst_ge_one (D : InterlacingPair) : 1 ≤ frobOneConst D := by
  dsimp only [frobOneConst]
  have hB := oneRatioBound_ge_one D
  have hm : (0 : ℝ) ≤ (D.m : ℝ) := Nat.cast_nonneg D.m
  nlinarith

lemma frobOneConst_pos (D : InterlacingPair) : 0 < frobOneConst D :=
  lt_of_lt_of_le zero_lt_one (frobOneConst_ge_one D)

/-- Convergence radius `r₁ ∈ (0, 1 / 2)` for all `m` local solutions at `z = 1`. -/
noncomputable def frobOneRadius (D : InterlacingPair) : ℝ :=
  min (1 / 4) (1 / (2 * frobOneConst D))

lemma frobOneRadius_pos (D : InterlacingPair) : 0 < frobOneRadius D := by
  dsimp only [frobOneRadius]
  have hK := frobOneConst_pos D
  positivity

lemma frobOneRadius_lt_half (D : InterlacingPair) : frobOneRadius D < 1 / 2 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

lemma frobOneRadius_le_inv_const (D : InterlacingPair) :
    frobOneRadius D ≤ 1 / frobOneConst D := by
  have hK := frobOneConst_pos D
  refine (min_le_right _ _).trans ?_
  exact one_div_le_one_div_of_le hK (by linarith)

/-- Recurrence coefficients of the `(1 - z)^{-1/2}`-branching solution at `z = 1`. -/
noncomputable def frobOneSingCoeff (D : InterlacingPair) : ℕ → ℂ
  | 0 => 1
  | N + 1 =>
    -(∑ s ∈ ((Finset.range (D.m + 1)).erase 0).attach,
        if s.1 ≤ N + 1 then
          (oneR D s.1).eval (-(1 / 2 : ℂ) + ((N + 1 - s.1 : ℕ) : ℂ)) *
            frobOneSingCoeff D (N + 1 - s.1)
        else 0) /
      (oneR D 0).eval (-(1 / 2 : ℂ) + ((N + 1 : ℕ) : ℂ))
termination_by N => N
decreasing_by
  have hs0 : s.1 ≠ 0 := (Finset.mem_erase.mp s.2).1
  omega

/-- Recurrence coefficients of the `j`-th holomorphic solution at `z = 1` (`j < D.m - 1`). -/
noncomputable def frobOneHoloCoeff (D : InterlacingPair) (j : Fin (D.m - 1)) : ℕ → ℂ
  | N =>
    if N < D.m - 1 then
      if N = j.1 then 1 else 0
    else
      -(∑ s ∈ ((Finset.range (D.m + 1)).erase 0).attach,
          if _hs : s.1 ≤ N then
            (oneR D s.1).eval ((N - s.1 : ℕ) : ℂ) * frobOneHoloCoeff D j (N - s.1)
          else 0) /
        (oneR D 0).eval (N : ℂ)
termination_by N => N
decreasing_by
  have hs0 : s.1 ≠ 0 := (Finset.mem_erase.mp s.2).1
  omega

@[simp]
lemma frobOneSingCoeff_zero (D : InterlacingPair) : frobOneSingCoeff D 0 = 1 := by
  rw [frobOneSingCoeff]

lemma frobOneSingCoeff_rec (D : InterlacingPair) (N : ℕ) :
    ∑ s ∈ Finset.range (D.m + 1),
      (if s ≤ N then
        (oneR D s).eval (-(1 / 2 : ℂ) + ((N - s : ℕ) : ℂ)) * frobOneSingCoeff D (N - s)
      else 0) = 0 := by
  cases N with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp [oneR_zero_eq]
    · intro s _ hs0
      have hnot : ¬ s ≤ 0 := by omega
      simp [hnot]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  | succ N =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos D.m))]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hne := oneR_zero_eval_sing_ne_zero D (Nat.succ_le_succ (Nat.zero_le N))
    rw [frobOneSingCoeff]
    have hmul : (oneR D 0).eval (-(1 / 2 : ℂ) + ((N + 1 : ℕ) : ℂ)) *
        (-(∑ s ∈ ((Finset.range (D.m + 1)).erase 0).attach,
            if s.1 ≤ N + 1 then
              (oneR D s.1).eval (-(1 / 2 : ℂ) + ((N + 1 - s.1 : ℕ) : ℂ)) *
                frobOneSingCoeff D (N + 1 - s.1)
            else 0) /
          (oneR D 0).eval (-(1 / 2 : ℂ) + ((N + 1 : ℕ) : ℂ))) =
        -(∑ s ∈ (Finset.range (D.m + 1)).erase 0,
            if s ≤ N + 1 then
              (oneR D s).eval (-(1 / 2 : ℂ) + ((N + 1 - s : ℕ) : ℂ)) *
                frobOneSingCoeff D (N + 1 - s)
            else 0) := by
      rw [mul_div_cancel₀ _ hne]
      congr 1
      exact Finset.sum_attach ((Finset.range (D.m + 1)).erase 0) fun s ↦
        if s ≤ N + 1 then
          (oneR D s).eval (-(1 / 2 : ℂ) + ((N + 1 - s : ℕ) : ℂ)) *
            frobOneSingCoeff D (N + 1 - s)
        else 0
    rw [hmul, neg_add_cancel]

lemma frobOneHoloCoeff_lt (D : InterlacingPair) (j : Fin (D.m - 1)) {N : ℕ} (hN : N < D.m - 1) :
    frobOneHoloCoeff D j N = if N = j.1 then 1 else 0 := by
  rw [frobOneHoloCoeff]
  simp only [hN, ↓reduceIte]

lemma frobOneHoloCoeff_rec (D : InterlacingPair) (j : Fin (D.m - 1)) (N : ℕ) :
    ∑ s ∈ Finset.range (D.m + 1),
      (if s ≤ N then
        (oneR D s).eval ((N - s : ℕ) : ℂ) * frobOneHoloCoeff D j (N - s)
      else 0) = 0 := by
  by_cases hN : N < D.m - 1
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hs
    · rw [oneR_eval_eq_zero_of_lt D hN hs, zero_mul]
    · rfl
  · have hge : D.m - 1 ≤ N := not_lt.mp hN
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos D.m))]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hne := oneR_zero_eval_holo_ne_zero D hge
    rw [frobOneHoloCoeff]
    simp only [hN, ↓reduceIte]
    have hmul : (oneR D 0).eval (N : ℂ) *
        (-(∑ s ∈ ((Finset.range (D.m + 1)).erase 0).attach,
            if hs : s.1 ≤ N then
              (oneR D s.1).eval ((N - s.1 : ℕ) : ℂ) * frobOneHoloCoeff D j (N - s.1)
            else 0) /
          (oneR D 0).eval (N : ℂ)) =
        -(∑ s ∈ (Finset.range (D.m + 1)).erase 0,
            if s ≤ N then
              (oneR D s).eval ((N - s : ℕ) : ℂ) * frobOneHoloCoeff D j (N - s)
            else 0) := by
      rw [mul_div_cancel₀ _ hne]
      simp only [dite_eq_ite]
      congr 1
      exact Finset.sum_attach ((Finset.range (D.m + 1)).erase 0) fun s ↦
        if s ≤ N then
          (oneR D s).eval ((N - s : ℕ) : ℂ) * frobOneHoloCoeff D j (N - s)
        else 0
    rw [hmul, neg_add_cancel]

lemma frobOneSingCoeff_norm_le (D : InterlacingPair) (N : ℕ) :
    ‖frobOneSingCoeff D N‖ ≤ (frobOneConst D) ^ N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => simp
    | succ N =>
      rw [frobOneSingCoeff, neg_div, norm_neg]
      rw [Finset.sum_attach ((Finset.range (D.m + 1)).erase 0) fun s ↦
        if s ≤ N + 1 then
          (oneR D s).eval (-(1 / 2 : ℂ) + ((N + 1 - s : ℕ) : ℂ)) *
            frobOneSingCoeff D (N + 1 - s)
        else 0]
      rw [Finset.sum_div]
      refine (norm_sum_le _ _).trans ?_
      have hK1 : 1 ≤ frobOneConst D := frobOneConst_ge_one D
      have hterm : ∀ s ∈ (Finset.range (D.m + 1)).erase 0,
          ‖(if s ≤ N + 1 then
              (oneR D s).eval (-(1 / 2 : ℂ) + ((N + 1 - s : ℕ) : ℂ)) *
                frobOneSingCoeff D (N + 1 - s)
            else 0) /
            (oneR D 0).eval (-(1 / 2 : ℂ) + ((N + 1 : ℕ) : ℂ))‖ ≤
          oneRatioBound D * (frobOneConst D) ^ N := by
        intro s hs
        have hs_mem : s ∈ Finset.range (D.m + 1) := (Finset.mem_erase.mp hs).2
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        split_ifs with hsN
        · rw [mul_div_right_comm, norm_mul]
          have h1 := oneRatioBound_sing D (Nat.succ_le_succ (Nat.zero_le N)) hs_mem hsN
          have h2 : ‖frobOneSingCoeff D (N + 1 - s)‖ ≤ (frobOneConst D) ^ N := by
            refine (ih (N + 1 - s) (by omega)).trans ?_
            exact pow_le_pow_right₀ hK1 (by omega)
          exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans zero_le_one (oneRatioBound_ge_one D))
        · simp only [zero_div, norm_zero]
          have hB := oneRatioBound_ge_one D
          have hK := frobOneConst_pos D
          positivity
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos D.m)),
        Finset.card_range, Nat.succ_sub_one, nsmul_eq_mul, pow_succ']
      dsimp only [frobOneConst]
      have hpow0 : 0 ≤ ((D.m : ℝ) * oneRatioBound D + 1) ^ N :=
        pow_nonneg (frobOneConst_pos D).le N
      nlinarith

lemma frobOneHoloCoeff_norm_le (D : InterlacingPair) (j : Fin (D.m - 1)) (N : ℕ) :
    ‖frobOneHoloCoeff D j N‖ ≤ (frobOneConst D) ^ N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hK1 : 1 ≤ frobOneConst D := frobOneConst_ge_one D
    by_cases hN : N < D.m - 1
    · rw [frobOneHoloCoeff_lt D j hN]
      split_ifs
      · rw [norm_one]; exact one_le_pow₀ hK1
      · rw [norm_zero]; exact pow_nonneg (frobOneConst_pos D).le N
    · have hge : D.m - 1 ≤ N := not_lt.mp hN
      rw [frobOneHoloCoeff]
      simp only [hN, ↓reduceIte, neg_div, norm_neg, dite_eq_ite]
      rw [Finset.sum_attach ((Finset.range (D.m + 1)).erase 0) fun s ↦
        if s ≤ N then
          (oneR D s).eval ((N - s : ℕ) : ℂ) * frobOneHoloCoeff D j (N - s)
        else 0]
      rw [Finset.sum_div]
      refine (norm_sum_le _ _).trans ?_
      cases N with
      | zero =>
        refine (Finset.sum_eq_zero fun s hs ↦ ?_).le.trans (by simp)
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        have hnot : ¬ s ≤ 0 := by omega
        simp [hnot]
      | succ N =>
        have hterm : ∀ s ∈ (Finset.range (D.m + 1)).erase 0,
            ‖(if s ≤ N + 1 then
                (oneR D s).eval ((N + 1 - s : ℕ) : ℂ) * frobOneHoloCoeff D j (N + 1 - s)
              else 0) /
              (oneR D 0).eval ((N + 1 : ℕ) : ℂ)‖ ≤
            oneRatioBound D * (frobOneConst D) ^ N := by
          intro s hs
          have hs_mem : s ∈ Finset.range (D.m + 1) := (Finset.mem_erase.mp hs).2
          have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
          split_ifs with hsN
          · rw [mul_div_right_comm, norm_mul]
            have h1 := oneRatioBound_holo D hge hs_mem hsN
            have h2 : ‖frobOneHoloCoeff D j (N + 1 - s)‖ ≤ (frobOneConst D) ^ N := by
              refine (ih (N + 1 - s) (by omega)).trans ?_
              exact pow_le_pow_right₀ hK1 (by omega)
            exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans zero_le_one (oneRatioBound_ge_one D))
          · simp only [zero_div, norm_zero]
            have hB := oneRatioBound_ge_one D
            have hK := frobOneConst_pos D
            positivity
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos D.m)),
          Finset.card_range, Nat.succ_sub_one, nsmul_eq_mul, pow_succ']
        dsimp only [frobOneConst]
        have hpow0 : 0 ≤ ((D.m : ℝ) * oneRatioBound D + 1) ^ N :=
          pow_nonneg (frobOneConst_pos D).le N
        nlinarith

lemma frobOneSingCoeff_hasRadius (D : InterlacingPair) :
    HasRadius (frobOneSingCoeff D) (frobOneRadius D) :=
  HasRadius.of_bound (M := 1) (K := frobOneConst D) (frobOneConst_pos D)
    (frobOneRadius_le_inv_const D) fun n ↦ by
      simpa using frobOneSingCoeff_norm_le D n

lemma frobOneHoloCoeff_hasRadius (D : InterlacingPair) (j : Fin (D.m - 1)) :
    HasRadius (frobOneHoloCoeff D j) (frobOneRadius D) :=
  HasRadius.of_bound (M := 1) (K := frobOneConst D) (frobOneConst_pos D)
    (frobOneRadius_le_inv_const D) fun n ↦ by
      simpa using frobOneHoloCoeff_norm_le D j n

private lemma iteratedDeriv_comp_one_sub {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) :
    ∀ k : ℕ, ∀ z : ℂ, 1 - z ∈ U →
      iteratedDeriv k (fun u : ℂ ↦ g (1 - u)) z = (-1 : ℂ) ^ k * iteratedDeriv k g (1 - z) := by
  have han : AnalyticOnNhd ℂ g U := (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hg
  have hiter : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k g) U := fun k ↦ by
    induction k with
    | zero => simpa [iteratedDeriv_zero] using han
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
  intro k
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hV_open : IsOpen {u : ℂ | 1 - u ∈ U} := hU.preimage (continuous_const.sub continuous_id)
    have hev : iteratedDeriv k (fun u : ℂ ↦ g (1 - u)) =ᶠ[nhds z]
        fun u : ℂ ↦ (-1 : ℂ) ^ k * iteratedDeriv k g (1 - u) :=
      Filter.eventually_of_mem (hV_open.mem_nhds hz) fun u hu ↦ ih u hu
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
    have h2 : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (1 - z)) (1 - z) := by
      rw [iteratedDeriv_succ]
      exact ((hiter k).differentiableOn.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have h3 : HasDerivAt (fun u : ℂ ↦ (-1 : ℂ) ^ k * iteratedDeriv k g (1 - u))
        ((-1 : ℂ) ^ k * (iteratedDeriv (k + 1) g (1 - z) * (-1))) z :=
      (h2.comp z h1).const_mul ((-1 : ℂ) ^ k)
    rw [h3.deriv, pow_succ]
    ring

private lemma HasRadius.hypergeom_one_ode {D : InterlacingPair} {c : ℕ → ℂ} {ρ : ℂ}
    (hc : HasRadius c (frobOneRadius D))
    (hrec : ∀ N : ℕ, ∑ s ∈ Finset.range (D.m + 1),
      (if s ≤ N then (oneR D s).eval (ρ + ((N - s : ℕ) : ℂ)) * c (N - s) else 0) = 0)
    {z : ℂ} (hzR : 1 - z ∈ ball (0 : ℂ) (frobOneRadius D)) (hzs : 1 - z ∈ Complex.slitPlane) :
    let f : ℂ → ℂ := fun u ↦
      Complex.exp (ρ * Complex.log (1 - u)) * ∑' n : ℕ, c n * (1 - u) ^ n
    iteratedDeriv D.m f z =
      ∑ r : Fin D.m,
        hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r z *
          iteratedDeriv r.1 f z := by
  intro f
  let g : ℂ → ℂ := fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, c n * w ^ n
  let U : Set ℂ := ball (0 : ℂ) (frobOneRadius D) ∩ Complex.slitPlane
  have hU_open : IsOpen U := isOpen_ball.inter Complex.isOpen_slitPlane
  let V : Set ℂ := {u : ℂ | 1 - u ∈ U}
  have hV_open : IsOpen V := hU_open.preimage (continuous_const.sub continuous_id)
  have hg_diff : DifferentiableOn ℂ g U := by
    refine DifferentiableOn.mul ?_ (hc.differentiableOn.mono Set.inter_subset_left)
    intro w hw
    exact (((Complex.hasDerivAt_log hw.2).const_mul ρ).cexp).differentiableAt.differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ f V := by
    refine hg_diff.comp (differentiableOn_const (1 : ℂ) |>.sub differentiableOn_id) ?_
    intro u hu; exact hu
  have hw0 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hzs
  have hz1 : z ≠ 1 := fun h ↦ hw0 (by simp [h])
  have hz0 : z ≠ 0 := by
    intro h0
    have hlt := mem_ball_zero_iff.mp hzR
    rw [h0, sub_zero, norm_one] at hlt
    linarith [frobOneRadius_lt_half D]
  rw [hypergeomODE_iff_polyThetaOp (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
    hV_open hf_diff ⟨hzR, hzs⟩ hz0 hz1]
  let w : ℂ := 1 - z
  have hw_ne : w ^ (D.m - 1) ≠ 0 := pow_ne_zero (D.m - 1) hw0
  refine mul_left_cancel₀ hw_ne ?_
  rw [mul_zero]
  rw [polyThetaOp_eq_sum_iteratedDeriv hV_open hf_diff
      (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) ⟨hzR, hzs⟩,
    polyThetaOp_eq_sum_iteratedDeriv hV_open hf_diff
      (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) ⟨hzR, hzs⟩,
    hypergeomPolyB_natDegree, hypergeomPolyA_natDegree,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hBm : diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) D.m = 1 := by
    simpa [hypergeomPolyB_natDegree] using
      diffPolyCoeff_self_of_monic (hypergeomPolyB_monic (fun j ↦ (D.β j : ℂ)))
  have hAm : diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) D.m = 1 := by
    simpa [hypergeomPolyA_natDegree] using
      diffPolyCoeff_self_of_monic (hypergeomPolyA_monic (fun i ↦ (D.α i : ℂ)))
  rw [hBm, hAm, one_mul]
  have hstep1 : w ^ (D.m - 1) *
      ((∑ r ∈ Finset.range D.m,
          diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r * z ^ r *
            iteratedDeriv r f z +
          z ^ D.m * iteratedDeriv D.m f z) -
        z * (∑ r ∈ Finset.range D.m,
          diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r * z ^ r *
            iteratedDeriv r f z + z ^ D.m * iteratedDeriv D.m f z)) =
      ∑ r ∈ Finset.range (D.m + 1), (oneQ D r).eval w * (w ^ r * iteratedDeriv r g w) := by
    rw [Finset.sum_range_succ]
    have hiter_f : ∀ r : ℕ, iteratedDeriv r f z = (-1 : ℂ) ^ r * iteratedDeriv r g w := fun r ↦
      iteratedDeriv_comp_one_sub hU_open hg_diff r z ⟨hzR, hzs⟩
    have hz_eq : z = 1 - w := by dsimp [w]; ring
    have htop : w ^ (D.m - 1) * ((1 - z) * z ^ D.m * iteratedDeriv D.m f z) =
        (oneQ D D.m).eval w * (w ^ D.m * iteratedDeriv D.m g w) := by
      rw [hiter_f D.m]
      dsimp only [oneQ]
      simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      have h1z : 1 - z = w := rfl
      have hwm : w ^ (D.m - 1) * w = w ^ D.m := by
        have hm1 : D.m - 1 + 1 = D.m := Nat.sub_add_cancel D.hm
        conv_rhs => rw [← hm1, pow_succ]
      rw [h1z, hz_eq]
      linear_combination ((-1 : ℂ) ^ D.m * (1 - w) ^ D.m * iteratedDeriv D.m g w) * hwm
    have hlow : w ^ (D.m - 1) *
        (∑ r ∈ Finset.range D.m,
          (diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r -
              z * diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r) *
            z ^ r * iteratedDeriv r f z) =
        ∑ r ∈ Finset.range D.m, (oneQ D r).eval w * (w ^ r * iteratedDeriv r g w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < D.m := Finset.mem_range.mp hr
      have hr_ne : r ≠ D.m := ne_of_lt hr_lt
      rw [hiter_f r]
      dsimp only [oneQ]
      simp only [hr_ne, hr_lt, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      have hpow : w ^ (D.m - 1 - r) * w ^ r = w ^ (D.m - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hz_eq]
      linear_combination
        -(((-1 : ℂ) ^ r * (diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r -
          (1 - w) * diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r) * (1 - w) ^ r *
          iteratedDeriv r g w) * hpow)
    have hcomb :
        (∑ r ∈ Finset.range D.m,
            diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r * z ^ r *
              iteratedDeriv r f z +
            z ^ D.m * iteratedDeriv D.m f z) -
          z * (∑ r ∈ Finset.range D.m,
            diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r * z ^ r *
              iteratedDeriv r f z + z ^ D.m * iteratedDeriv D.m f z) =
        (∑ r ∈ Finset.range D.m,
          (diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r -
              z * diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r) *
            z ^ r * iteratedDeriv r f z) +
          (1 - z) * z ^ D.m * iteratedDeriv D.m f z := by
      rw [mul_add, Finset.mul_sum]
      have hsum : (∑ r ∈ Finset.range D.m,
            diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r * z ^ r *
              iteratedDeriv r f z) -
          (∑ r ∈ Finset.range D.m,
            z * (diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r * z ^ r *
              iteratedDeriv r f z)) =
          ∑ r ∈ Finset.range D.m,
            (diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) r -
                z * diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) r) *
              z ^ r * iteratedDeriv r f z := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      linear_combination hsum
    rw [hcomb, mul_add, hlow, htop]
  rw [hstep1]
  have hstep2 : ∑ r ∈ Finset.range (D.m + 1), (oneQ D r).eval w * (w ^ r * iteratedDeriv r g w) =
      Complex.exp (ρ * Complex.log w) *
        ∑ s ∈ Finset.range (D.m + 1),
          ∑' N : ℕ, (if s ≤ N then (oneR D s).eval (ρ + ((N - s : ℕ) : ℂ)) * c (N - s) else 0) *
            w ^ N := by
    have hQ_eval : ∀ r ∈ Finset.range (D.m + 1),
        (oneQ D r).eval w = ∑ s ∈ Finset.range (D.m + 1), (oneQ D r).coeff s * w ^ s := fun r _ ↦
      Polynomial.eval_eq_sum_range'
        (lt_of_le_of_lt (oneQ_natDegree_le D r) (Nat.lt_succ_self D.m)) w
    have h1 : ∑ r ∈ Finset.range (D.m + 1), (oneQ D r).eval w * (w ^ r * iteratedDeriv r g w) =
        Complex.exp (ρ * Complex.log w) *
          ∑ s ∈ Finset.range (D.m + 1),
            w ^ s * ∑' n : ℕ, ((oneR D s).eval (ρ + (n : ℂ)) * c n) * w ^ n := by
      have haux : ∑ r ∈ Finset.range (D.m + 1), (oneQ D r).eval w * (w ^ r * iteratedDeriv r g w) =
          Complex.exp (ρ * Complex.log w) *
            ∑ r ∈ Finset.range (D.m + 1), ∑ s ∈ Finset.range (D.m + 1),
              w ^ s * ∑' n : ℕ,
                ((oneQ D r).coeff s * (descPochhammer ℂ r).eval (ρ + (n : ℂ)) * c n) * w ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hc.pow_mul_iteratedDeriv_exp_log_mul ρ r hzR hzs, hQ_eval r hr, mul_left_comm,
          Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mul_comm ((oneQ D r).coeff s), mul_assoc, ← tsum_mul_left]
        congr 1
        exact tsum_congr fun n ↦ by ring
      rw [haux]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      have hsum_r : ∀ r ∈ Finset.range (D.m + 1),
          Summable (fun n : ℕ ↦
            ((oneQ D r).coeff s * (descPochhammer ℂ r).eval (ρ + (n : ℂ)) * c n) * w ^ n) := by
        intro r _
        have hrad := (hc.mul_poly_add (descPochhammer ℂ r) ρ).mul_const ((oneQ D r).coeff s)
        simpa [mul_assoc] using hrad.summable_apply (mem_ball_zero_iff.mp hzR)
      rw [← Summable.tsum_finsetSum hsum_r]
      refine tsum_congr fun n ↦ ?_
      dsimp only [oneR]
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hrad_s : HasRadius (fun n ↦ (oneR D s).eval (ρ + (n : ℂ)) * c n) (frobOneRadius D) :=
      hc.mul_poly_add (oneR D s) ρ
    have hsum_s : Summable (fun n : ℕ ↦ ((oneR D s).eval (ρ + (n : ℂ)) * c n) * w ^ n) :=
      hrad_s.summable_apply (mem_ball_zero_iff.mp hzR)
    rw [← tsum_mul_left]
    have hshift :
        (∑' N : ℕ, (if s ≤ N then (oneR D s).eval (ρ + ((N - s : ℕ) : ℂ)) * c (N - s) else 0) *
          w ^ N) =
        ∑' n : ℕ, w ^ s * (((oneR D s).eval (ρ + (n : ℂ)) * c n) * w ^ n) := by
      have hsum_N : Summable (fun N : ℕ ↦
          (if s ≤ N then (oneR D s).eval (ρ + ((N - s : ℕ) : ℂ)) * c (N - s) else 0) * w ^ N) := by
        have hcomp := (hsum_s.mul_left (w ^ s)).comp_injective (add_left_injective s)
        rw [← summable_nat_add_iff s]
        refine (hsum_s.mul_left (w ^ s)).congr fun n ↦ ?_
        have hle : s ≤ n + s := Nat.le_add_left s n
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel, pow_add]
        ring
      rw [← hsum_N.sum_add_tsum_nat_add s]
      have hfirst : ∑ N ∈ Finset.range s,
          (if s ≤ N then (oneR D s).eval (ρ + ((N - s : ℕ) : ℂ)) * c (N - s) else 0) *
            w ^ N = 0 :=
        Finset.sum_eq_zero fun N hN ↦ by
          have hnot : ¬ s ≤ N := not_le.mpr (Finset.mem_range.mp hN)
          simp [hnot]
      rw [hfirst, zero_add]
      refine tsum_congr fun n ↦ ?_
      have hle : s ≤ n + s := Nat.le_add_left s n
      simp only [hle, ↓reduceIte, Nat.add_sub_cancel, pow_add]
      ring
    exact hshift.symm
  rw [hstep2]
  have hsum_s : ∀ s ∈ Finset.range (D.m + 1),
      Summable (fun N : ℕ ↦
        (if s ≤ N then (oneR D s).eval (ρ + ((N - s : ℕ) : ℂ)) * c (N - s) else 0) * w ^ N) := by
    intro s _
    have hrad_s := hc.mul_poly_add (oneR D s) ρ
    have hsum := hrad_s.summable_apply (mem_ball_zero_iff.mp hzR)
    rw [← summable_nat_add_iff s]
    refine (hsum.mul_left (w ^ s)).congr fun n ↦ ?_
    have hle : s ≤ n + s := Nat.le_add_left s n
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  rw [← Summable.tsum_finsetSum hsum_s]
  have hzero : ∀ N : ℕ,
      (∑ s ∈ Finset.range (D.m + 1),
        (if s ≤ N then (oneR D s).eval (ρ + ((N - s : ℕ) : ℂ)) * c (N - s) else 0) * w ^ N) =
      0 := fun N ↦ by
    rw [← Finset.sum_mul, hrec N, zero_mul]
  simp_rw [hzero]
  simp

/-- The `j`-th holomorphic solution at `z = 1` (`j < D.m - 1`), defined on `ball 1 r₁`. -/
noncomputable def frobOneHoloFun (D : InterlacingPair) (j : Fin (D.m - 1)) (z : ℂ) : ℂ :=
  ∑' n : ℕ, frobOneHoloCoeff D j n * (1 - z) ^ n

/-- The `(1 - z)^{-1/2}`-branching solution at `z = 1`, defined on `ball 1 r₁ \ [1, ∞)`. -/
noncomputable def frobOneSingFun (D : InterlacingPair) (z : ℂ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - z)) *
    ∑' n : ℕ, frobOneSingCoeff D n * (1 - z) ^ n

/-- Analytic continuation of `frobOneSingFun D` across `(1, 1 + r₁)` from `H_+`, defined on
`ball 1 r₁ \ (-∞, 1]`. -/
noncomputable def frobOneSingContFun (D : InterlacingPair) (z : ℂ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * (Complex.log (z - 1) - Complex.I * Real.pi)) *
    ∑' n : ℕ, frobOneSingCoeff D n * (1 - z) ^ n

lemma frobOneHoloFun_diffOn (D : InterlacingPair) (j : Fin (D.m - 1)) :
    DifferentiableOn ℂ (frobOneHoloFun D j) (ball 1 (frobOneRadius D)) := by
  refine (frobOneHoloCoeff_hasRadius D j).differentiableOn.comp
    ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) ?_
  intro z hz
  rw [mem_ball_zero_iff]
  simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz

lemma frobOneSingFun_diffOn (D : InterlacingPair) :
    DifferentiableOn ℂ (frobOneSingFun D)
      (ball 1 (frobOneRadius D) ∩ {z : ℂ | 1 - z ∈ Complex.slitPlane}) := by
  refine DifferentiableOn.mul ?_ ?_
  · intro z hz
    have h1 : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
    have h2 : HasDerivAt (fun u : ℂ ↦ Complex.log (1 - u)) ((1 - z)⁻¹ * (-1)) z :=
      (Complex.hasDerivAt_log hz.2).comp z h1
    exact ((h2.const_mul _).cexp).differentiableAt.differentiableWithinAt
  · refine ((frobOneSingCoeff_hasRadius D).differentiableOn.comp
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) ?_).mono Set.inter_subset_left
    intro z hz
    rw [mem_ball_zero_iff]
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz

lemma frobOneSingContFun_diffOn (D : InterlacingPair) :
    DifferentiableOn ℂ (frobOneSingContFun D)
      (ball 1 (frobOneRadius D) ∩ {z : ℂ | z - 1 ∈ Complex.slitPlane}) := by
  refine DifferentiableOn.mul ?_ ?_
  · intro z hz
    have h1 : HasDerivAt (fun u : ℂ ↦ u - 1) 1 z := by
      simpa using (hasDerivAt_id z).fun_sub (hasDerivAt_const z (1 : ℂ))
    have h2 : HasDerivAt (fun u : ℂ ↦ Complex.log (u - 1)) ((z - 1)⁻¹ * 1) z := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_log hz.2).comp z h1
    exact (((h2.sub_const _).const_mul _).cexp).differentiableAt.differentiableWithinAt
  · refine ((frobOneSingCoeff_hasRadius D).differentiableOn.comp
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) ?_).mono Set.inter_subset_left
    intro z hz
    rw [mem_ball_zero_iff]
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz

lemma frobOneSingFun_ode (D : InterlacingPair) {z : ℂ}
    (hzR : z ∈ ball 1 (frobOneRadius D)) (hzs : 1 - z ∈ Complex.slitPlane) :
    iteratedDeriv D.m (frobOneSingFun D) z =
      ∑ r : Fin D.m,
        hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r z *
          iteratedDeriv r.1 (frobOneSingFun D) z := by
  have hwR : 1 - z ∈ ball (0 : ℂ) (frobOneRadius D) := by
    rw [mem_ball_zero_iff]
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hzR
  exact (frobOneSingCoeff_hasRadius D).hypergeom_one_ode (frobOneSingCoeff_rec D) hwR hzs

private lemma isStarShapedAt_ball_sub_one_slit {r : ℝ} (hr : 0 < r) :
    IsStarShapedAt (ball (1 : ℂ) r ∩ {w : ℂ | w - 1 ∈ Complex.slitPlane})
      (1 + ((r / 2 : ℝ) : ℂ)) := by
  let p : ℂ := 1 + ((r / 2 : ℝ) : ℂ)
  have hp : p ∈ ball (1 : ℂ) r ∩ {w : ℂ | w - 1 ∈ Complex.slitPlane} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have h1 : p - 1 = ((r / 2 : ℝ) : ℂ) := by dsimp [p]; ring
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · change p - 1 ∈ Complex.slitPlane
      have h1 : p - 1 = ((r / 2 : ℝ) : ℂ) := by dsimp [p]; ring
      rw [h1, Complex.mem_slitPlane_iff]
      left; simp [hr]
  refine ⟨hp, fun w hw t ht0 ht1 ↦ ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hwR : ‖w - 1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
    have hpR : ‖p - 1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
    have hsub : p + (t : ℂ) * (w - p) - 1 =
        ((1 - t : ℝ) : ℂ) * (p - 1) + (t : ℂ) * (w - 1) := by
      push_cast; ring
    rw [hsub]
    calc
      ‖((1 - t : ℝ) : ℂ) * (p - 1) + (t : ℂ) * (w - 1)‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (p - 1)‖ + ‖(t : ℂ) * (w - 1)‖ := norm_add_le _ _
      _ = (1 - t) * ‖p - 1‖ + t * ‖w - 1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ < (1 - t) * r + t * r := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp [hpR]
        · have h1 := mul_le_mul_of_nonneg_left hpR.le (show (0 : ℝ) ≤ 1 - t by linarith)
          have h2 := mul_lt_mul_of_pos_left hwR ht_pos
          linarith
      _ = r := by ring
  · change p + (t : ℂ) * (w - p) - 1 ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    have hre : (p + (t : ℂ) * (w - p) - 1).re = (1 - t) * (r / 2) + t * (w - 1).re := by
      simp [p]; ring
    have him : (p + (t : ℂ) * (w - p) - 1).im = t * (w - 1).im := by
      simp [p]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · left; rw [hre]; linarith
    · rcases Complex.mem_slitPlane_iff.mp hw.2 with hre_w | him_w
      · left; rw [hre]
        have h1 : 0 ≤ (1 - t) * (r / 2) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 < t * (w - 1).re := mul_pos ht_pos hre_w
        linarith
      · right; rw [him]; exact mul_ne_zero (ne_of_gt ht_pos) him_w

private lemma isStarShapedAt_ball_one_sub_slit {r : ℝ} (hr : 0 < r) :
    IsStarShapedAt (ball (1 : ℂ) r ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane})
      (1 - ((r / 2 : ℝ) : ℂ)) := by
  let p : ℂ := 1 - ((r / 2 : ℝ) : ℂ)
  have hp : p ∈ ball (1 : ℂ) r ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have h1 : p - 1 = -((r / 2 : ℝ) : ℂ) := by dsimp [p]; ring
      rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · change 1 - p ∈ Complex.slitPlane
      have h1 : 1 - p = ((r / 2 : ℝ) : ℂ) := by dsimp [p]; ring
      rw [h1, Complex.mem_slitPlane_iff]
      left; simp [hr]
  refine ⟨hp, fun w hw t ht0 ht1 ↦ ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hwR : ‖w - 1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
    have hpR : ‖p - 1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
    have hsub : p + (t : ℂ) * (w - p) - 1 =
        ((1 - t : ℝ) : ℂ) * (p - 1) + (t : ℂ) * (w - 1) := by
      push_cast; ring
    rw [hsub]
    calc
      ‖((1 - t : ℝ) : ℂ) * (p - 1) + (t : ℂ) * (w - 1)‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (p - 1)‖ + ‖(t : ℂ) * (w - 1)‖ := norm_add_le _ _
      _ = (1 - t) * ‖p - 1‖ + t * ‖w - 1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ < (1 - t) * r + t * r := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp [hpR]
        · have h1 := mul_le_mul_of_nonneg_left hpR.le (show (0 : ℝ) ≤ 1 - t by linarith)
          have h2 := mul_lt_mul_of_pos_left hwR ht_pos
          linarith
      _ = r := by ring
  · change 1 - (p + (t : ℂ) * (w - p)) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    have hre : (1 - (p + (t : ℂ) * (w - p))).re = (1 - t) * (r / 2) + t * (1 - w).re := by
      simp [p]; ring
    have him : (1 - (p + (t : ℂ) * (w - p))).im = t * (1 - w).im := by
      simp [p]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · left; rw [hre]; linarith
    · rcases Complex.mem_slitPlane_iff.mp hw.2 with hre_w | him_w
      · left; rw [hre]
        have h1 : 0 ≤ (1 - t) * (r / 2) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 < t * (1 - w).re := mul_pos ht_pos hre_w
        linarith
      · right; rw [him]; exact mul_ne_zero (ne_of_gt ht_pos) him_w

lemma frobOneHoloFun_ode (D : InterlacingPair) (j : Fin (D.m - 1)) {z : ℂ}
    (hzR : z ∈ ball 1 (frobOneRadius D)) (hz1 : z ≠ 1) :
    iteratedDeriv D.m (frobOneHoloFun D j) z =
      ∑ r : Fin D.m,
        hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r z *
          iteratedDeriv r.1 (frobOneHoloFun D j) z := by
  let U : Set ℂ := ball 1 (frobOneRadius D) \ {1}
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hU_sub : U ⊆ ({0, 1}ᶜ : Set ℂ) := by
    intro w hw h01
    rcases h01 with rfl | rfl
    · have hlt : ‖(0 : ℂ) - 1‖ < frobOneRadius D := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw.1
      simp only [zero_sub, norm_neg, norm_one] at hlt
      linarith [frobOneRadius_lt_half D]
    · exact hw.2 rfl
  have hU_conn : IsPreconnected U := by
    have hunion : (ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane}) ∪
        (ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | w - 1 ∈ Complex.slitPlane}) = U := by
      ext w
      constructor
      · rintro (⟨hB, hS⟩ | ⟨hB, hS⟩)
        · refine ⟨hB, fun h1 ↦ ?_⟩
          rw [Set.mem_singleton_iff] at h1
          simp [h1] at hS
        · refine ⟨hB, fun h1 ↦ ?_⟩
          rw [Set.mem_singleton_iff] at h1
          simp [h1] at hS
      · rintro ⟨hB, hne⟩
        by_cases him : (w - 1).im = 0
        · have hre_ne : (w - 1).re ≠ 0 := by
            intro hre0
            apply hne
            rw [Set.mem_singleton_iff]
            have : w - 1 = 0 := Complex.ext hre0 him
            linear_combination this
          rcases lt_or_gt_of_ne hre_ne with hlt | hgt
          · left
            refine ⟨hB, Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
            simp only [Complex.sub_re, Complex.one_re] at hlt ⊢; linarith
          · right
            exact ⟨hB, Complex.mem_slitPlane_iff.mpr (Or.inl hgt)⟩
        · right
          exact ⟨hB, Complex.mem_slitPlane_iff.mpr (Or.inr him)⟩
    rw [← hunion]
    refine (isStarShapedAt_ball_one_sub_slit (frobOneRadius_pos D)).isPreconnected.union
      (1 + ((frobOneRadius D / 2 : ℝ) : ℂ) * Complex.I) ?_ ?_
      (isStarShapedAt_ball_sub_one_slit (frobOneRadius_pos D)).isPreconnected
    · refine ⟨?_, Complex.mem_slitPlane_iff.mpr (Or.inr ?_)⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have h1 : (1 + ((frobOneRadius D / 2 : ℝ) : ℂ) * Complex.I) - 1 =
            ((frobOneRadius D / 2 : ℝ) : ℂ) * Complex.I := by ring
        rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [frobOneRadius_pos D])]
        linarith [frobOneRadius_pos D]
      · simp [ne_of_gt (frobOneRadius_pos D)]
    · refine ⟨?_, Complex.mem_slitPlane_iff.mpr (Or.inr ?_)⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have h1 : (1 + ((frobOneRadius D / 2 : ℝ) : ℂ) * Complex.I) - 1 =
            ((frobOneRadius D / 2 : ℝ) : ℂ) * Complex.I := by ring
        rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [frobOneRadius_pos D])]
        linarith [frobOneRadius_pos D]
      · simp [ne_of_gt (frobOneRadius_pos D)]
  let z₀ : ℂ := 1 - ((frobOneRadius D / 2 : ℝ) : ℂ)
  have hz₀_U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : z₀ - 1 = -((frobOneRadius D / 2 : ℝ) : ℂ) := by dsimp [z₀]; ring
      rw [this, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [frobOneRadius_pos D])]
      linarith [frobOneRadius_pos D]
    · intro h1
      rw [Set.mem_singleton_iff] at h1
      have : ((frobOneRadius D / 2 : ℝ) : ℂ) = 0 := by linear_combination -h1
      have : frobOneRadius D / 2 = 0 := Complex.ofReal_eq_zero.mp this
      linarith [frobOneRadius_pos D]
  have hev_ode : ∀ᶠ w in nhds z₀,
      iteratedDeriv D.m (frobOneHoloFun D j) w =
        ∑ r : Fin D.m,
          hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r w *
            iteratedDeriv r.1 (frobOneHoloFun D j) w := by
    have hV_open : IsOpen (ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane}) :=
      isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
    have hz₀_V : z₀ ∈ ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
      refine ⟨hz₀_U.1, ?_⟩
      change 1 - z₀ ∈ Complex.slitPlane
      have h1z : 1 - z₀ = ((frobOneRadius D / 2 : ℝ) : ℂ) := by dsimp [z₀]; ring
      rw [h1z, Complex.mem_slitPlane_iff]
      left; simp [frobOneRadius_pos D]
    filter_upwards [hV_open.mem_nhds hz₀_V] with w hw
    have hwR : 1 - w ∈ ball (0 : ℂ) (frobOneRadius D) := by
      rw [mem_ball_zero_iff]
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw.1
    have hrec0 : ∀ N : ℕ, ∑ s ∈ Finset.range (D.m + 1),
        (if s ≤ N then (oneR D s).eval ((0 : ℂ) + ((N - s : ℕ) : ℂ)) *
          frobOneHoloCoeff D j (N - s) else 0) = 0 := fun N ↦ by
      simpa using frobOneHoloCoeff_rec D j N
    have hode := (frobOneHoloCoeff_hasRadius D j).hypergeom_one_ode hrec0 hwR hw.2
    have hfun : (fun u : ℂ ↦ Complex.exp ((0 : ℂ) * Complex.log (1 - u)) *
        ∑' n : ℕ, frobOneHoloCoeff D j n * (1 - u) ^ n) = frobOneHoloFun D j := by
      ext u; simp [frobOneHoloFun]
    rw [hfun] at hode
    exact hode
  exact hypergeomODE_of_preconnected (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
    hU_open hU_sub hU_conn ((frobOneHoloFun_diffOn D j).mono fun _ hw ↦ hw.1)
    hz₀_U hev_ode ⟨hzR, hz1⟩

lemma frobOneSingContFun_eq_of_im_pos (D : InterlacingPair) {z : ℂ} (hz : 0 < z.im) :
    frobOneSingContFun D z = frobOneSingFun D z := by
  dsimp only [frobOneSingContFun, frobOneSingFun]
  rw [log_sub_one_sub_I_pi_of_im_pos hz]

lemma frobOneSingContFun_eq_of_im_neg (D : InterlacingPair) {z : ℂ} (hz : z.im < 0) :
    frobOneSingContFun D z = -frobOneSingFun D z := by
  dsimp only [frobOneSingContFun, frobOneSingFun]
  rw [log_sub_one_sub_I_pi_of_im_neg hz, mul_sub, Complex.exp_sub]
  have hpi : Complex.exp (-(1 / 2 : ℂ) * (2 * Real.pi * Complex.I)) = -1 := by
    have heq : -(1 / 2 : ℂ) * (2 * Real.pi * Complex.I) = -(Real.pi * Complex.I) := by ring
    rw [heq, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hpi, div_neg, div_one, neg_mul]

lemma frobOneSingContFun_ode (D : InterlacingPair) {z : ℂ}
    (hzR : z ∈ ball 1 (frobOneRadius D)) (hzs : z - 1 ∈ Complex.slitPlane) :
    iteratedDeriv D.m (frobOneSingContFun D) z =
      ∑ r : Fin D.m,
        hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r z *
          iteratedDeriv r.1 (frobOneSingContFun D) z := by
  let U : Set ℂ := ball 1 (frobOneRadius D) ∩ {w : ℂ | w - 1 ∈ Complex.slitPlane}
  have hU_open : IsOpen U :=
    isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))
  have hU_sub : U ⊆ ({0, 1}ᶜ : Set ℂ) := by
    intro w hw h01
    rcases h01 with rfl | rfl
    · have hlt : ‖(0 : ℂ) - 1‖ < frobOneRadius D := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw.1
      simp only [zero_sub, norm_neg, norm_one] at hlt
      linarith [frobOneRadius_lt_half D]
    · have : (0 : ℂ) ∈ Complex.slitPlane := by simpa using hw.2
      exact Complex.slitPlane_ne_zero this rfl
  have hU_conn : IsPreconnected U :=
    (isStarShapedAt_ball_sub_one_slit (frobOneRadius_pos D)).isPreconnected
  let z₀ : ℂ := 1 + ((frobOneRadius D / 2 : ℝ) : ℂ) * Complex.I
  have hz₀_U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : z₀ - 1 = ((frobOneRadius D / 2 : ℝ) : ℂ) * Complex.I := by dsimp [z₀]; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [frobOneRadius_pos D])]
      linarith [frobOneRadius_pos D]
    · change z₀ - 1 ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff]
      right; simp [z₀, ne_of_gt (frobOneRadius_pos D)]
  have hev_ode : ∀ᶠ w in nhds z₀,
      iteratedDeriv D.m (frobOneSingContFun D) w =
        ∑ r : Fin D.m,
          hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r w *
            iteratedDeriv r.1 (frobOneSingContFun D) w := by
    have hV_open : IsOpen (U ∩ {w : ℂ | 0 < w.im}) :=
      hU_open.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hz₀_V : z₀ ∈ U ∩ {w : ℂ | 0 < w.im} :=
      ⟨hz₀_U, by simp [z₀, frobOneRadius_pos D]⟩
    filter_upwards [hV_open.mem_nhds hz₀_V] with w hw
    have hw_im : 0 < w.im := hw.2
    have hev : frobOneSingContFun D =ᶠ[nhds w] frobOneSingFun D :=
      Filter.eventually_of_mem (hV_open.mem_nhds hw) fun u hu ↦
        frobOneSingContFun_eq_of_im_pos D hu.2
    have hws : 1 - w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_gt hw_im]))
    have hiter_eq : ∀ k : ℕ,
        iteratedDeriv k (frobOneSingContFun D) w = iteratedDeriv k (frobOneSingFun D) w :=
      fun k ↦ (hev.iteratedDeriv k).eq_of_nhds
    simp_rw [hiter_eq]
    exact frobOneSingFun_ode D hw.1.1 hws
  exact hypergeomODE_of_preconnected (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
    hU_open hU_sub hU_conn (frobOneSingContFun_diffOn D) hz₀_U hev_ode ⟨hzR, hzs⟩

lemma frobOneHoloFun_bddOn_half (D : InterlacingPair) (j : Fin (D.m - 1)) :
    ∃ C : ℝ, ∀ z : ℂ, ‖1 - z‖ ≤ frobOneRadius D / 2 → ‖frobOneHoloFun D j z‖ ≤ C := by
  have hr := frobOneRadius_pos D
  obtain ⟨M, hM⟩ := (frobOneHoloCoeff_hasRadius D j).bddOn_closedBall (r := frobOneRadius D / 2)
    (by linarith) (by linarith)
  exact ⟨M, fun z hz ↦ hM (1 - z) hz⟩

lemma frobOneSingFun_bound_half (D : InterlacingPair) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖1 - z‖ ≤ frobOneRadius D / 2 → z ≠ 1 →
      ‖frobOneSingFun D z‖ ≤ C * ‖1 - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖frobOneSingContFun D z‖ ≤ C * ‖1 - z‖ ^ (-(1 / 2 : ℝ)) := by
  have hr := frobOneRadius_pos D
  obtain ⟨M, hM⟩ := (frobOneSingCoeff_hasRadius D).bddOn_closedBall (r := frobOneRadius D / 2)
    (by linarith) (by linarith)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp only [norm_zero]; linarith))
  refine ⟨M, hM0, fun z hz hz1 ↦ ?_⟩
  have hw0 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hcast : (-(1 / 2 : ℂ)) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · dsimp only [frobOneSingFun]
    rw [norm_mul, hcast, norm_exp_mul_log_eq_rpow _ hw0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM (1 - z) hz) (by positivity)
  · dsimp only [frobOneSingContFun]
    rw [norm_mul, mul_sub, Complex.exp_sub, norm_div, hcast,
      norm_exp_mul_log_eq_rpow _ (sub_ne_zero.mpr hz1), norm_sub_rev]
    have hphase : ‖Complex.exp ((((-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Complex.I * Real.pi))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : ((((-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Complex.I * Real.pi)).re = 0 := by simp
      rw [hre, Real.exp_zero]
    rw [hphase, div_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM (1 - z) hz) (by positivity)

lemma frobOneFun_linearIndependent (D : InterlacingPair)
    (c : Fin (D.m - 1) → ℂ) (cSing : ℂ)
    (hc : ∀ z ∈ ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane},
      (∑ j : Fin (D.m - 1), c j * frobOneHoloFun D j z) + cSing * frobOneSingFun D z = 0) :
    (∀ j : Fin (D.m - 1), c j = 0) ∧ cSing = 0 := by
  have hcSing : cSing = 0 := by
    have htend_holo : ∀ j : Fin (D.m - 1),
        Tendsto (fun t : ℝ ↦ ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (c j * frobOneHoloFun D j (1 - t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      intro j
      have hcont : ContinuousAt (fun t : ℝ ↦ frobOneHoloFun D j (1 - (t : ℂ))) 0 := by
        have hf : ContinuousAt (frobOneHoloFun D j) ((1 : ℂ) - ((0 : ℝ) : ℂ)) := by
          simpa using ((frobOneHoloFun_diffOn D j).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self (frobOneRadius_pos D)))).continuousAt
        have harg : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) 0 :=
          continuousAt_const.sub Complex.continuous_ofReal.continuousAt
        exact hf.comp (f := fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) harg
      have hrpow : Tendsto (fun t : ℝ ↦ ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 := tendsto_rpow_zero_right (by norm_num : (0 : ℝ) < 1 / 2)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
      have h2 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using hrpow.mul (h2.const_mul (c j))
    have htend_sing :
        Tendsto (fun t : ℝ ↦ ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (cSing * frobOneSingFun D (1 - t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds cSing) := by
      have hcont : ContinuousAt (fun w : ℂ ↦ ∑' n : ℕ, frobOneSingCoeff D n * w ^ n)
          ((0 : ℝ) : ℂ) := by
        simpa using ((frobOneSingCoeff_hasRadius D).differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self (frobOneRadius_pos D)))).continuousAt
      have hval : (∑' n : ℕ, frobOneSingCoeff D n * ((0 : ℝ) : ℂ) ^ n) = 1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro n hn; simp [zero_pow hn]
      have htend_s : Tendsto (fun t : ℝ ↦ ∑' n : ℕ, frobOneSingCoeff D n * (t : ℂ) ^ n)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        rw [← hval]
        exact (hcont.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      have hev : (fun t : ℝ ↦ ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (cSing * frobOneSingFun D (1 - t)))
          =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun t : ℝ ↦ cSing * ∑' n : ℕ, frobOneSingCoeff D n * (t : ℂ) ^ n := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : (0 : ℝ) < t := ht
        dsimp only [frobOneSingFun]
        have h1sub : (1 : ℂ) - (1 - (t : ℂ)) = (t : ℂ) := by ring
        rw [h1sub, ← Complex.ofReal_log htpos.le]
        have hexp : Complex.exp (-(1 / 2 : ℂ) * (Real.log t : ℂ)) =
            ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          have hcast : -(1 / 2 : ℂ) * (Real.log t : ℂ) =
              (((Real.log t * -(1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, ← Complex.ofReal_exp, Real.rpow_def_of_pos htpos]
        rw [hexp]
        calc
          ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (cSing * (((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ∑' n : ℕ, frobOneSingCoeff D n * (t : ℂ) ^ n))
              = cSing * ((((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
                  ∑' n : ℕ, frobOneSingCoeff D n * (t : ℂ) ^ n) := by ring
          _ = cSing * ∑' n : ℕ, frobOneSingCoeff D n * (t : ℂ) ^ n := by
            rw [← Complex.ofReal_mul, ← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero,
              Complex.ofReal_one, one_mul]
      refine Tendsto.congr' hev.symm ?_
      simpa using htend_s.const_mul cSing
    have hsum_tend : Tendsto (fun t : ℝ ↦
        (∑ j : Fin (D.m - 1), ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (c j * frobOneHoloFun D j (1 - t))) +
          ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (cSing * frobOneSingFun D (1 - t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds cSing) := by
      have h1 := tendsto_finsetSum Finset.univ fun j _ ↦ htend_holo j
      simpa using h1.add htend_sing
    have hsum_zero : (fun t : ℝ ↦
        (∑ j : Fin (D.m - 1), ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (c j * frobOneHoloFun D j (1 - t))) +
          ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (cSing * frobOneSingFun D (1 - t)))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)] 0 := by
      filter_upwards [Ioo_mem_nhdsGT (frobOneRadius_pos D)] with t ht
      rw [← Finset.mul_sum, ← mul_add]
      have hball : (1 : ℂ) - (t : ℂ) ∈ ball (1 : ℂ) (frobOneRadius D) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : (1 : ℂ) - (t : ℂ) - 1 = -(t : ℂ) := by ring
        rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        exact ht.2
      have hslit : (1 : ℂ) - ((1 : ℂ) - (t : ℂ)) ∈ Complex.slitPlane := by
        have : (1 : ℂ) - ((1 : ℂ) - (t : ℂ)) = (t : ℂ) := by ring
        rw [this, Complex.mem_slitPlane_iff]
        left; simp [ht.1]
      rw [hc _ ⟨hball, hslit⟩, mul_zero]; rfl
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds cSing) :=
      hsum_tend.congr' hsum_zero
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  refine ⟨fun k ↦ ?_, hcSing⟩
  have hholo_zero : ∀ w ∈ ball (0 : ℂ) (frobOneRadius D),
      ∑ j : Fin (D.m - 1), c j * ∑' n : ℕ, frobOneHoloCoeff D j n * w ^ n = 0 := by
    let F : ℂ → ℂ := fun w ↦ ∑ j : Fin (D.m - 1), c j * ∑' n : ℕ, frobOneHoloCoeff D j n * w ^ n
    have hF_an : AnalyticOnNhd ℂ F (ball 0 (frobOneRadius D)) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr
        (DifferentiableOn.fun_sum fun j _ ↦
          (differentiableOn_const _).mul (frobOneHoloCoeff_hasRadius D j).differentiableOn)
    let w₀ : ℂ := ((frobOneRadius D / 2 : ℝ) : ℂ)
    have hw₀ : w₀ ∈ ball (0 : ℂ) (frobOneRadius D) := by
      rw [mem_ball_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [frobOneRadius_pos D])]
      linarith [frobOneRadius_pos D]
    have hF_ev : F =ᶠ[nhds w₀] 0 := by
      have hopen : IsOpen (ball (0 : ℂ) (frobOneRadius D) ∩ Complex.slitPlane) :=
        isOpen_ball.inter Complex.isOpen_slitPlane
      have hw₀_mem : w₀ ∈ ball (0 : ℂ) (frobOneRadius D) ∩ Complex.slitPlane :=
        ⟨hw₀, Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [w₀, frobOneRadius_pos D]))⟩
      filter_upwards [hopen.mem_nhds hw₀_mem] with w hw
      have h1w : 1 - w ∈ ball (1 : ℂ) (frobOneRadius D) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : 1 - w - 1 = -w := by ring
        rw [this, norm_neg]; exact mem_ball_zero_iff.mp hw.1
      have h11w : 1 - (1 - w) ∈ Complex.slitPlane := by simpa using hw.2
      have h0 := hc (1 - w) ⟨h1w, h11w⟩
      rw [hcSing, zero_mul, add_zero] at h0
      simpa [F, frobOneHoloFun] using h0
    exact fun w hw ↦ hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) (frobOneRadius D)).isPreconnected hw₀ hF_ev hw
  have htsum_eq : ∀ w ∈ ball (0 : ℂ) (frobOneRadius D),
      ∑' n : ℕ, (∑ j : Fin (D.m - 1), c j * frobOneHoloCoeff D j n) * w ^ n = 0 := by
    intro w hw
    have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin (D.m - 1))),
        Summable (fun n : ℕ ↦ (c j * frobOneHoloCoeff D j n) * w ^ n) := fun j _ ↦
      ((frobOneHoloCoeff_hasRadius D j).mul_const (c j)).summable_apply (mem_ball_zero_iff.mp hw)
    have h1 : (∑' n : ℕ, (∑ j : Fin (D.m - 1), c j * frobOneHoloCoeff D j n) * w ^ n) =
        ∑' n : ℕ, ∑ j : Fin (D.m - 1), (c j * frobOneHoloCoeff D j n) * w ^ n :=
      tsum_congr fun n ↦ Finset.sum_mul _ _ _
    rw [h1, Summable.tsum_finsetSum hsum_j]
    have h2 : (∑ j : Fin (D.m - 1), ∑' n : ℕ, (c j * frobOneHoloCoeff D j n) * w ^ n) =
        ∑ j : Fin (D.m - 1), c j * ∑' n : ℕ, frobOneHoloCoeff D j n * w ^ n := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
    rw [h2]
    exact hholo_zero w hw
  have hrad_comb : HasRadius (fun n : ℕ ↦ ∑ j : Fin (D.m - 1), c j * frobOneHoloCoeff D j n)
      (frobOneRadius D) := by
    intro r hr hrR
    have hsum_j : ∀ j : Fin (D.m - 1),
        Summable (fun n : ℕ ↦ ‖c j * frobOneHoloCoeff D j n‖ * r ^ n) := fun j ↦
      ((frobOneHoloCoeff_hasRadius D j).mul_const (c j)) r hr hrR
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (summable_sum (s := Finset.univ) fun j _ ↦ hsum_j j)
    calc
      ‖∑ j : Fin (D.m - 1), c j * frobOneHoloCoeff D j n‖ * r ^ n
          ≤ (∑ j : Fin (D.m - 1), ‖c j * frobOneHoloCoeff D j n‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
      _ = ∑ j : Fin (D.m - 1), ‖c j * frobOneHoloCoeff D j n‖ * r ^ n := Finset.sum_mul _ _ _
  have hiter0 := hrad_comb.iteratedDeriv_zero (frobOneRadius_pos D) k.1
  have hev0 : (fun w ↦ ∑' n : ℕ, (∑ j : Fin (D.m - 1), c j * frobOneHoloCoeff D j n) * w ^ n)
      =ᶠ[nhds (0 : ℂ)] 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (frobOneRadius_pos D)))
      fun w hw ↦ htsum_eq w hw
  have hderiv0 : iteratedDeriv k.1
      (fun w ↦ ∑' n : ℕ, (∑ j : Fin (D.m - 1), c j * frobOneHoloCoeff D j n) * w ^ n) 0 = 0 := by
    rw [(hev0.iteratedDeriv k.1).eq_of_nhds, iteratedDeriv_const_zero]
  rw [hderiv0] at hiter0
  have hcoeff0 : ∑ j : Fin (D.m - 1), c j * frobOneHoloCoeff D j k.1 = 0 := by
    have hfac : ((k.1.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
    exact (mul_eq_zero.mp hiter0.symm).resolve_left hfac
  have hck : ∑ j : Fin (D.m - 1), c j * frobOneHoloCoeff D j k.1 = c k := by
    rw [Finset.sum_eq_single k]
    · rw [frobOneHoloCoeff_lt D k k.2]; simp
    · intro j _ hjk
      rw [frobOneHoloCoeff_lt D j k.2]
      have hne : k.1 ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  rwa [hck] at hcoeff0

end FrobeniusAtOne

end PaperLib.Hypergeometric
