/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Transcendental.Hypergeometric.FrobeniusOperator

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local Frobenius Solutions at `z = 0` and `z = ∞`

This module constructs explicit convergent Frobenius solution bases for the generalized
hypergeometric ODE at the regular singular points `z = 0` and `z = ∞`, together with their
analytic continuations across `(-∞, 0)`, local boundedness, and linear independence.

## Main definitions and results

* `PaperLib.Hypergeometric.frobZeroFun`, `frobZeroContFun`: local Frobenius basis at `z = 0`,
  matching `hypergeomSeries D.α D.β` for the last index `j = m - 1`, with diagonal monodromy
  `exp (-2 π i β_j)` across `(-∞, 0)`.
* `PaperLib.Hypergeometric.frobInfFun`, `frobInfContFun`: local Frobenius basis at `z = ∞`, with
  diagonal monodromy `exp (-2 π i α_k)` across `(-∞, 0)`.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Inventiones Mathematicae 95 (1989), 325–354.
* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw-Hill,
  New York, 1955, Chapter 4.
-/

public section

open Filter Finset Metric Polynomial Set Topology
open scoped Nat Polynomial

namespace PaperLib.Hypergeometric

section FrobeniusAtZero

/-- Explicit geometric growth constant for the Frobenius series at `z = 0`. -/
noncomputable def frobZeroConst (D : InterlacingPair) : ℝ :=
  (max 3 (2 / (D.β ⟨0, D.hm⟩ : ℝ))) ^ D.m

lemma frobZeroConst_pos (D : InterlacingPair) : 0 < frobZeroConst D := by
  dsimp only [frobZeroConst]
  positivity

/-- Explicit convergence radius `r₀ ∈ (0, 1 / 2)` for all `m` Frobenius solutions at `z = 0`. -/
noncomputable def frobZeroRadius (D : InterlacingPair) : ℝ :=
  min (1 / 4) (1 / (2 * frobZeroConst D))

lemma frobZeroRadius_pos (D : InterlacingPair) : 0 < frobZeroRadius D := by
  dsimp only [frobZeroRadius]
  have hK := frobZeroConst_pos D
  positivity

lemma frobZeroRadius_lt_half (D : InterlacingPair) : frobZeroRadius D < 1 / 2 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

lemma frobZeroRadius_le_inv_const (D : InterlacingPair) :
    frobZeroRadius D ≤ 1 / frobZeroConst D := by
  have hK := frobZeroConst_pos D
  refine (min_le_right _ _).trans ?_
  have h1 : frobZeroConst D ≤ 2 * frobZeroConst D := by linarith
  exact one_div_le_one_div_of_le hK h1

/-- Recurrence coefficients `a_{j, n}` of the `j`-th Frobenius solution at `z = 0`. -/
noncomputable def frobZeroCoeff (D : InterlacingPair) (j : Fin D.m) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    frobZeroCoeff D j n *
      (hypergeomPolyA (fun i ↦ (D.α i : ℂ))).eval (1 - (D.β j : ℂ) + (n : ℂ)) /
      (hypergeomPolyB (fun j ↦ (D.β j : ℂ))).eval (1 - (D.β j : ℂ) + ((n + 1 : ℕ) : ℂ))

@[simp]
lemma frobZeroCoeff_zero (D : InterlacingPair) (j : Fin D.m) : frobZeroCoeff D j 0 = 1 := by
  rw [frobZeroCoeff]

lemma hypergeomPolyB_eval_frobZero_ne_zero (D : InterlacingPair) (j : Fin D.m) (n : ℕ) :
    (hypergeomPolyB (fun j ↦ (D.β j : ℂ))).eval (1 - (D.β j : ℂ) + ((n + 1 : ℕ) : ℂ)) ≠ 0 := by
  rw [hypergeomPolyB_eval]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 + (D.β i : ℝ) - (D.β j : ℝ) := by
    have hbi : (0 : ℝ) < D.β i := by exact_mod_cast D.β_pos i
    have hbj : (D.β j : ℝ) ≤ 1 := by exact_mod_cast D.β_le_one j
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcast : (1 : ℂ) - (D.β j : ℂ) + ((n + 1 : ℕ) : ℂ) + ((D.β i : ℂ) - 1) =
      (((n : ℝ) + 1 + (D.β i : ℝ) - (D.β j : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

lemma frobZeroCoeff_norm_le (D : InterlacingPair) (j : Fin D.m) (n : ℕ) :
    ‖frobZeroCoeff D j n‖ ≤ (frobZeroConst D) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [frobZeroCoeff, mul_div_assoc, norm_mul, pow_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _) (pow_nonneg (frobZeroConst_pos D).le n)
    dsimp only [frobZeroConst]
    rw [hypergeomPolyA_eval, hypergeomPolyB_eval, ← Finset.prod_div_distrib, norm_prod]
    have hcard : (max (3 : ℝ) (2 / (D.β ⟨0, D.hm⟩ : ℝ))) ^ D.m =
        ∏ _i : Fin D.m, max (3 : ℝ) (2 / (D.β ⟨0, D.hm⟩ : ℝ)) := by
      simp
    rw [hcard]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hnum_eq : (1 : ℂ) - (D.β j : ℂ) + (n : ℂ) + (D.α i : ℂ) =
        (((n : ℝ) + 1 + (D.α i : ℝ) - (D.β j : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have hden_eq : (1 : ℂ) - (D.β j : ℂ) + ((n + 1 : ℕ) : ℂ) + ((D.β i : ℂ) - 1) =
        (((n : ℝ) + 1 + (D.β i : ℝ) - (D.β j : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum_eq, hden_eq, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    have hα0 : (0 : ℝ) < D.α i := by exact_mod_cast D.α_pos i
    have hα1 : (D.α i : ℝ) < 1 := by exact_mod_cast D.α_lt_one i
    have hβ0 : (0 : ℝ) < D.β ⟨0, D.hm⟩ := by exact_mod_cast D.β_pos ⟨0, D.hm⟩
    have hβi_ge : (D.β ⟨0, D.hm⟩ : ℝ) ≤ D.β i := by
      exact_mod_cast D.β_strictMono.monotone (show (⟨0, D.hm⟩ : Fin D.m) ≤ i from Nat.zero_le i.1)
    have hβj_pos : (0 : ℝ) < D.β j := by exact_mod_cast D.β_pos j
    have hβj_le : (D.β j : ℝ) ≤ 1 := by exact_mod_cast D.β_le_one j
    have hnum_pos : (0 : ℝ) < (n : ℝ) + 1 + (D.α i : ℝ) - (D.β j : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 + (D.β i : ℝ) - (D.β j : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine le_trans ?_ (le_max_right 3 _)
      rw [div_le_div_iff₀ hden_pos hβ0]
      simp only [Nat.cast_zero, zero_add]
      nlinarith
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_iff₀ hden_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith

lemma frobZeroCoeff_hasRadius (D : InterlacingPair) (j : Fin D.m) :
    HasRadius (frobZeroCoeff D j) (frobZeroRadius D) :=
  HasRadius.of_bound (M := 1) (K := frobZeroConst D) (frobZeroConst_pos D)
    (frobZeroRadius_le_inv_const D) fun n ↦ by
      simpa using frobZeroCoeff_norm_le D j n

/-- For the last index `j = m - 1` (where `β_{m-1} = 1`), `frobZeroCoeff` coincides with the
generalized hypergeometric coefficient `hypergeomCoeff D.α D.β`. -/
lemma frobZeroCoeff_last_eq (D : InterlacingPair) (n : ℕ) :
    frobZeroCoeff D ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩ n =
      (hypergeomCoeff D.α D.β n : ℂ) := by
  let last : Fin D.m := ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩
  induction n with
  | zero =>
    simp [hypergeomCoeff_def]
  | succ n ih =>
    rw [frobZeroCoeff, ih]
    have hβ_last : (D.β ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩ : ℂ) = 1 := by
      exact_mod_cast D.β_last
    simp only [hβ_last, sub_self, zero_add]
    have hA_eval : (hypergeomPolyA (fun i ↦ (D.α i : ℂ))).eval (n : ℂ) =
        ∏ i : Fin D.m, ((D.α i : ℂ) + (n : ℂ)) := by
      rw [hypergeomPolyA_eval]
      refine Finset.prod_congr rfl fun i _ ↦ add_comm _ _
    have hB_eval : (hypergeomPolyB (fun j ↦ (D.β j : ℂ))).eval ((n + 1 : ℕ) : ℂ) =
        ∏ j : Fin D.m, ((D.β j : ℂ) + (n : ℂ)) := by
      rw [hypergeomPolyB_eval]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [hA_eval, hB_eval]
    rw [hypergeomCoeff_def, hypergeomCoeff_def]
    push_cast
    have hprodA : ∏ i : Fin D.m, (((ascPochhammer ℚ (n + 1)).eval (D.α i) : ℚ) : ℂ) =
        (∏ i : Fin D.m, (((ascPochhammer ℚ n).eval (D.α i) : ℚ) : ℂ)) *
          ∏ i : Fin D.m, ((D.α i : ℂ) + (n : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ascPochhammer_succ_eval]
      push_cast; ring
    have hprodB : ∏ j : Fin D.m, (((ascPochhammer ℚ (n + 1)).eval (D.β j) : ℚ) : ℂ) =
        (∏ j : Fin D.m, (((ascPochhammer ℚ n).eval (D.β j) : ℚ) : ℂ)) *
          ∏ j : Fin D.m, ((D.β j : ℂ) + (n : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [ascPochhammer_succ_eval]
      push_cast; ring
    rw [hprodA, hprodB]
    have hBne : (∏ j : Fin D.m, ((D.β j : ℂ) + (n : ℂ))) ≠ 0 := by
      rw [← hB_eval]
      have := hypergeomPolyB_eval_frobZero_ne_zero D last n
      rwa [hβ_last, sub_self, zero_add] at this
    have hPn_ne : (∏ j : Fin D.m, (((ascPochhammer ℚ n).eval (D.β j) : ℚ) : ℂ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      have hpos : ∀ k : ℕ, (0 : ℚ) < (ascPochhammer ℚ k).eval (D.β j) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [ascPochhammer_succ_eval]
          exact mul_pos ihk (by linarith [D.β_pos j, Nat.cast_nonneg (α := ℚ) k])
      exact Rat.cast_ne_zero.mpr (ne_of_gt (hpos n))
    field_simp [hBne, hPn_ne]

/-- The `j`-th local Frobenius solution at `z = 0`, holomorphic on `ball 0 r₀ \ (-∞, 0]`. -/
noncomputable def frobZeroFun (D : InterlacingPair) (j : Fin D.m) (z : ℂ) : ℂ :=
  Complex.exp ((1 - (D.β j : ℂ)) * Complex.log z) *
    ∑' n : ℕ, frobZeroCoeff D j n * z ^ n

/-- Analytic continuation of `frobZeroFun D j` across `(-r₀, 0)` from `H_+`, holomorphic on
`ball 0 r₀ \ [0, ∞)`. -/
noncomputable def frobZeroContFun (D : InterlacingPair) (j : Fin D.m) (z : ℂ) : ℂ :=
  Complex.exp ((1 - (D.β j : ℂ)) * (Complex.log (-z) + Complex.I * Real.pi)) *
    ∑' n : ℕ, frobZeroCoeff D j n * z ^ n

lemma frobZeroFun_last_eq_tsum (D : InterlacingPair) (z : ℂ) :
    frobZeroFun D ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩ z =
      ∑' n : ℕ, (hypergeomCoeff D.α D.β n : ℂ) * z ^ n := by
  dsimp only [frobZeroFun]
  have hβ : (D.β ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩ : ℂ) = 1 := by
    exact_mod_cast D.β_last
  rw [hβ, sub_self, zero_mul, Complex.exp_zero, one_mul]
  exact tsum_congr fun n ↦ by rw [frobZeroCoeff_last_eq]

lemma frobZeroFun_diffOn (D : InterlacingPair) (j : Fin D.m) :
    DifferentiableOn ℂ (frobZeroFun D j) (ball 0 (frobZeroRadius D) ∩ Complex.slitPlane) := by
  refine DifferentiableOn.mul ?_ ((frobZeroCoeff_hasRadius D j).differentiableOn.mono
    Set.inter_subset_left)
  intro z hz
  exact (((Complex.hasDerivAt_log hz.2).const_mul _).cexp).differentiableAt.differentiableWithinAt

lemma frobZeroContFun_diffOn (D : InterlacingPair) (j : Fin D.m) :
    DifferentiableOn ℂ (frobZeroContFun D j)
      (ball 0 (frobZeroRadius D) ∩ {z : ℂ | -z ∈ Complex.slitPlane}) := by
  refine DifferentiableOn.mul ?_ ((frobZeroCoeff_hasRadius D j).differentiableOn.mono
    Set.inter_subset_left)
  intro z hz
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.log (-w)) ((-z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hz.2).comp z (hasDerivAt_neg z)
  exact (((h1.add_const _).const_mul _).cexp).differentiableAt.differentiableWithinAt

lemma frobZeroFun_ode (D : InterlacingPair) (j : Fin D.m) {z : ℂ}
    (hzR : z ∈ ball 0 (frobZeroRadius D)) (hzs : z ∈ Complex.slitPlane) :
    iteratedDeriv D.m (frobZeroFun D j) z =
      ∑ r : Fin D.m,
        hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r z *
          iteratedDeriv r.1 (frobZeroFun D j) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hzs
  have hz1 : z ≠ 1 := by
    intro h1
    have hlt := mem_ball_zero_iff.mp hzR
    rw [h1, norm_one] at hlt
    linarith [frobZeroRadius_lt_half D]
  have hopen : IsOpen (ball (0 : ℂ) (frobZeroRadius D) ∩ Complex.slitPlane) :=
    isOpen_ball.inter Complex.isOpen_slitPlane
  rw [hypergeomODE_iff_polyThetaOp (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) hopen
    (frobZeroFun_diffOn D j) ⟨hzR, hzs⟩ hz0 hz1]
  have hrad := frobZeroCoeff_hasRadius D j
  have hf : frobZeroFun D j = fun w ↦
      Complex.exp ((1 - (D.β j : ℂ)) * Complex.log w) * ∑' n : ℕ, frobZeroCoeff D j n * w ^ n :=
    rfl
  rw [hf,
    hrad.polyThetaOp_exp_log_mul (1 - (D.β j : ℂ)) (hypergeomPolyB (fun j ↦ (D.β j : ℂ)))
      hzR hzs,
    hrad.polyThetaOp_exp_log_mul (1 - (D.β j : ℂ)) (hypergeomPolyA (fun i ↦ (D.α i : ℂ)))
      hzR hzs]
  rw [mul_left_comm, ← mul_sub]
  convert mul_zero (Complex.exp ((1 - (D.β j : ℂ)) * Complex.log z)) using 2
  have hsB := (hrad.mul_poly_add (hypergeomPolyB (fun j ↦ (D.β j : ℂ)))
    (1 - (D.β j : ℂ))).summable_apply (mem_ball_zero_iff.mp hzR)
  rw [hsB.tsum_eq_zero_add]
  have h0 :
      (hypergeomPolyB (fun j ↦ (D.β j : ℂ))).eval (1 - (D.β j : ℂ) + (0 : ℕ)) = 0 := by
    rw [hypergeomPolyB_eval]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp
  rw [h0, zero_mul, zero_mul, zero_add, ← tsum_mul_left]
  refine sub_eq_zero.mpr (tsum_congr fun n ↦ ?_)
  rw [frobZeroCoeff]
  have hne := hypergeomPolyB_eval_frobZero_ne_zero D j n
  rw [pow_succ']
  field_simp [hne]

lemma frobZeroContFun_eq_of_im_pos (D : InterlacingPair) (j : Fin D.m) {z : ℂ} (hz : 0 < z.im) :
    frobZeroContFun D j z = frobZeroFun D j z := by
  dsimp only [frobZeroContFun, frobZeroFun]
  rw [log_neg_add_I_pi_of_im_pos hz]

lemma frobZeroContFun_eq_of_im_neg (D : InterlacingPair) (j : Fin D.m) {z : ℂ} (hz : z.im < 0) :
    frobZeroContFun D j z =
      Complex.exp (-2 * Real.pi * Complex.I * (D.β j : ℂ)) * frobZeroFun D j z := by
  dsimp only [frobZeroContFun, frobZeroFun]
  have h2pi : Complex.exp ((1 - (D.β j : ℂ)) * (2 * Real.pi * Complex.I)) =
      Complex.exp (-2 * Real.pi * Complex.I * (D.β j : ℂ)) := by
    have hsplit : (1 - (D.β j : ℂ)) * (2 * Real.pi * Complex.I) =
        2 * Real.pi * Complex.I + (-2 * Real.pi * Complex.I * (D.β j : ℂ)) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [log_neg_add_I_pi_of_im_neg hz, mul_add, Complex.exp_add, h2pi]
  ring

lemma frobZeroContFun_ode (D : InterlacingPair) (j : Fin D.m) {z : ℂ}
    (hzR : z ∈ ball 0 (frobZeroRadius D)) (hzs : -z ∈ Complex.slitPlane) :
    iteratedDeriv D.m (frobZeroContFun D j) z =
      ∑ r : Fin D.m,
        hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r z *
          iteratedDeriv r.1 (frobZeroContFun D j) z := by
  let U : Set ℂ := ball 0 (frobZeroRadius D) ∩ {w : ℂ | -w ∈ Complex.slitPlane}
  have hU_open : IsOpen U :=
    isOpen_ball.inter (Complex.isOpen_slitPlane.preimage continuous_neg)
  have hU_sub : U ⊆ ({0, 1}ᶜ : Set ℂ) := by
    intro w hw h01
    rcases h01 with rfl | rfl
    · have : (0 : ℂ) ∈ Complex.slitPlane := by simpa using hw.2
      exact Complex.slitPlane_ne_zero this rfl
    · have hlt := mem_ball_zero_iff.mp hw.1
      rw [norm_one] at hlt
      linarith [frobZeroRadius_lt_half D]
  have hU_conn : IsPreconnected U := by
    let p : ℂ := -((frobZeroRadius D / 2 : ℝ) : ℂ)
    have hp : p ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by
          linarith [frobZeroRadius_pos D])]
        linarith [frobZeroRadius_pos D]
      · change -p ∈ Complex.slitPlane
        rw [neg_neg, Complex.mem_slitPlane_iff]
        left; simp [frobZeroRadius_pos D]
    have hstar : IsStarShapedAt U p := by
      refine ⟨hp, fun w hw t ht0 ht1 ↦ ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff]
        have hwR : ‖w‖ < frobZeroRadius D := mem_ball_zero_iff.mp hw.1
        have hpR : ‖p‖ < frobZeroRadius D := mem_ball_zero_iff.mp hp.1
        have hcomb : p + (t : ℂ) * (w - p) = ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * w := by
          push_cast; ring
        rw [hcomb]
        calc
          ‖((1 - t : ℝ) : ℂ) * p + (t : ℂ) * w‖
              ≤ ‖((1 - t : ℝ) : ℂ) * p‖ + ‖(t : ℂ) * w‖ := norm_add_le _ _
          _ = (1 - t) * ‖p‖ + t * ‖w‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - t) * frobZeroRadius D + t * frobZeroRadius D := by
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simp [hpR]
            · have h1 : (1 - t) * ‖p‖ ≤ (1 - t) * frobZeroRadius D :=
                mul_le_mul_of_nonneg_left hpR.le (by linarith)
              have h2 : t * ‖w‖ < t * frobZeroRadius D := mul_lt_mul_of_pos_left hwR ht_pos
              linarith
          _ = frobZeroRadius D := by ring
      · change -(p + (t : ℂ) * (w - p)) ∈ Complex.slitPlane
        rw [Complex.mem_slitPlane_iff]
        have hre : (-(p + (t : ℂ) * (w - p))).re =
            (1 - t) * (frobZeroRadius D / 2) + t * (-w).re := by
          simp [p]; ring
        have him : (-(p + (t : ℂ) * (w - p))).im = t * (-w).im := by
          simp [p]
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · left; rw [hre]; linarith [frobZeroRadius_pos D]
        · rcases Complex.mem_slitPlane_iff.mp hw.2 with hre_w | him_w
          · left; rw [hre]
            have h1 : 0 ≤ (1 - t) * (frobZeroRadius D / 2) :=
              mul_nonneg (by linarith) (by linarith [frobZeroRadius_pos D])
            have h2 : 0 < t * (-w).re := mul_pos ht_pos hre_w
            linarith
          · right; rw [him]; exact mul_ne_zero (ne_of_gt ht_pos) him_w
    exact hstar.isPreconnected
  let z₀ : ℂ := ((frobZeroRadius D / 2 : ℝ) : ℂ) * Complex.I
  have hz₀_U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [frobZeroRadius_pos D])]
      linarith [frobZeroRadius_pos D]
    · change -z₀ ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff]
      right; simp [z₀, ne_of_gt (frobZeroRadius_pos D)]
  have hev_ode : ∀ᶠ w in nhds z₀,
      iteratedDeriv D.m (frobZeroContFun D j) w =
        ∑ r : Fin D.m,
          hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r w *
            iteratedDeriv r.1 (frobZeroContFun D j) w := by
    have hV_open : IsOpen (U ∩ {w : ℂ | 0 < w.im}) :=
      hU_open.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hz₀_V : z₀ ∈ U ∩ {w : ℂ | 0 < w.im} :=
      ⟨hz₀_U, by simp [z₀, frobZeroRadius_pos D]⟩
    filter_upwards [hV_open.mem_nhds hz₀_V] with w hw
    have hev : frobZeroContFun D j =ᶠ[nhds w] frobZeroFun D j :=
      Filter.eventually_of_mem (hV_open.mem_nhds hw) fun u hu ↦
        frobZeroContFun_eq_of_im_pos D j hu.2
    have hws : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hw.2))
    have hiter_eq : ∀ k : ℕ,
        iteratedDeriv k (frobZeroContFun D j) w = iteratedDeriv k (frobZeroFun D j) w :=
      fun k ↦ (hev.iteratedDeriv k).eq_of_nhds
    simp_rw [hiter_eq]
    exact frobZeroFun_ode D j hw.1.1 hws
  exact hypergeomODE_of_preconnected (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
    hU_open hU_sub hU_conn (frobZeroContFun_diffOn D j) hz₀_U hev_ode ⟨hzR, hzs⟩

lemma frobZeroFun_bddOn_half (D : InterlacingPair) (j : Fin D.m) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ frobZeroRadius D / 2 → z ≠ 0 →
      ‖frobZeroFun D j z‖ ≤ C ∧ ‖frobZeroContFun D j z‖ ≤ C := by
  have hr_pos : 0 < frobZeroRadius D := frobZeroRadius_pos D
  obtain ⟨M, hM⟩ := (frobZeroCoeff_hasRadius D j).bddOn_closedBall (r := frobZeroRadius D / 2)
    (by linarith) (by linarith)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp only [norm_zero]; linarith))
  have hβ_le : (0 : ℝ) ≤ 1 - (D.β j : ℝ) := by
    have : (D.β j : ℝ) ≤ 1 := by exact_mod_cast D.β_le_one j
    linarith
  have hrad_le1 : frobZeroRadius D / 2 ≤ 1 := by linarith [frobZeroRadius_lt_half D]
  refine ⟨M * Real.exp (2 * Real.pi), fun z hz hz0 ↦ ⟨?_, ?_⟩⟩
  · dsimp only [frobZeroFun]
    rw [norm_mul]
    have hcast : (1 - (D.β j : ℂ)) = (((1 - (D.β j : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_exp_mul_log_eq_rpow _ hz0]
    have hpow : ‖z‖ ^ (1 - (D.β j : ℝ)) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg z) (hz.trans hrad_le1) hβ_le
    have hexp : (1 : ℝ) ≤ Real.exp (2 * Real.pi) :=
      Real.one_le_exp (by positivity)
    calc
      ‖z‖ ^ (1 - (D.β j : ℝ)) * ‖∑' n : ℕ, frobZeroCoeff D j n * z ^ n‖
          ≤ 1 * M := mul_le_mul hpow (hM z hz) (norm_nonneg _) zero_le_one
      _ = M * 1 := by ring
      _ ≤ M * Real.exp (2 * Real.pi) := mul_le_mul_of_nonneg_left hexp hM0
  · dsimp only [frobZeroContFun]
    rw [norm_mul, mul_add, Complex.exp_add, norm_mul]
    have hcast : (1 - (D.β j : ℂ)) = (((1 - (D.β j : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_exp_mul_log_eq_rpow _ (neg_ne_zero.mpr hz0), norm_neg]
    have hpow : ‖z‖ ^ (1 - (D.β j : ℝ)) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg z) (hz.trans hrad_le1) hβ_le
    have hphase : ‖Complex.exp ((((1 - (D.β j : ℝ)) : ℝ) : ℂ) * (Complex.I * Real.pi))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : ((((1 - (D.β j : ℝ)) : ℝ) : ℂ) * (Complex.I * Real.pi)).re = 0 := by simp
      rw [hre, Real.exp_zero]
    rw [hphase, mul_one]
    have hexp : (1 : ℝ) ≤ Real.exp (2 * Real.pi) := Real.one_le_exp (by positivity)
    calc
      ‖z‖ ^ (1 - (D.β j : ℝ)) * ‖∑' n : ℕ, frobZeroCoeff D j n * z ^ n‖
          ≤ 1 * M := mul_le_mul hpow (hM z hz) (norm_nonneg _) zero_le_one
      _ = M * 1 := by ring
      _ ≤ M * Real.exp (2 * Real.pi) := mul_le_mul_of_nonneg_left hexp hM0

lemma frobZeroFun_linearIndependent (D : InterlacingPair) (c : Fin D.m → ℂ)
    (hc : ∀ z ∈ ball (0 : ℂ) (frobZeroRadius D) ∩ Complex.slitPlane,
      ∑ j : Fin D.m, c j * frobZeroFun D j z = 0) : ∀ j : Fin D.m, c j = 0 := by
  have hdesc : ∀ d : ℕ, ∀ j : Fin D.m, D.m - 1 - j.1 = d → c j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk
      have hzero_gt : ∀ j : Fin D.m, k < j → c j = 0 := fun j hkj ↦
        ih (D.m - 1 - j.1) (by omega) j rfl
      have htend_g : ∀ j : Fin D.m,
          Tendsto (fun x : ℝ ↦ ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        intro j
        have hcont : ContinuousAt (fun z : ℂ ↦ ∑' n : ℕ, frobZeroCoeff D j n * z ^ n)
            ((0 : ℝ) : ℂ) := by
          simpa using ((frobZeroCoeff_hasRadius D j).differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self (frobZeroRadius_pos D)))).continuousAt
        have hval : (∑' n : ℕ, frobZeroCoeff D j n * ((0 : ℝ) : ℂ) ^ n) = 1 := by
          rw [tsum_eq_single 0]
          · simp [frobZeroCoeff]
          · intro n hn; simp [zero_pow hn]
        rw [← hval]
        exact (hcont.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      have hterm_tend : ∀ j : Fin D.m,
          Tendsto (fun x : ℝ ↦
              ((x ^ (-((1 : ℝ) - (D.β k : ℝ))) : ℝ) : ℂ) * (c j * frobZeroFun D j (x : ℂ)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (if j = k then c k else 0)) := by
        intro j
        by_cases hkj : k < j
        · have hne : j ≠ k := ne_of_gt hkj
          simp only [hzero_gt j hkj, zero_mul, mul_zero, hne, ↓reduceIte]
          exact tendsto_const_nhds
        · by_cases hjk : j = k
          · subst hjk
            simp only [↓reduceIte]
            have hev : (fun x : ℝ ↦
                ((x ^ (-((1 : ℝ) - (D.β j : ℝ))) : ℝ) : ℂ) * (c j * frobZeroFun D j (x : ℂ)))
                =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
                fun x : ℝ ↦ c j * ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n := by
              filter_upwards [self_mem_nhdsWithin] with x hx
              have hxpos : (0 : ℝ) < x := hx
              dsimp only [frobZeroFun]
              have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
                (Complex.ofReal_log hxpos.le).symm
              rw [hlog]
              have hexp : Complex.exp ((1 - (D.β j : ℂ)) * (Real.log x : ℂ)) =
                  ((x ^ ((1 : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ) := by
                have hcast : (1 - (D.β j : ℂ)) * (Real.log x : ℂ) =
                    (((Real.log x * (1 - (D.β j : ℝ))) : ℝ) : ℂ) := by push_cast; ring
                rw [hcast, ← Complex.ofReal_exp, Real.rpow_def_of_pos hxpos]
              rw [hexp]
              calc
                ((x ^ (-((1 : ℝ) - (D.β j : ℝ))) : ℝ) : ℂ) *
                    (c j * (((x ^ ((1 : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ) *
                      ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n))
                    = c j * ((((x ^ (-((1 : ℝ) - (D.β j : ℝ))) : ℝ) : ℂ) *
                        ((x ^ ((1 : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ)) *
                        ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n) := by ring
                _ = c j * ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n := by
                  rw [← Complex.ofReal_mul, ← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero,
                    Complex.ofReal_one, one_mul]
            refine Tendsto.congr' hev.symm ?_
            simpa using (htend_g j).const_mul (c j)
          · have hlt : j < k := lt_of_le_of_ne (not_lt.mp hkj) hjk
            simp only [hjk, ↓reduceIte]
            have hdiff_pos : (0 : ℝ) < (D.β k : ℝ) - (D.β j : ℝ) := by
              have : D.β j < D.β k := D.β_strictMono hlt
              exact_mod_cast sub_pos.mpr this
            have hev : (fun x : ℝ ↦
                ((x ^ (-((1 : ℝ) - (D.β k : ℝ))) : ℝ) : ℂ) * (c j * frobZeroFun D j (x : ℂ)))
                =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
                fun x : ℝ ↦ c j * (((x ^ ((D.β k : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ) *
                  ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n) := by
              filter_upwards [self_mem_nhdsWithin] with x hx
              have hxpos : (0 : ℝ) < x := hx
              dsimp only [frobZeroFun]
              have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
                (Complex.ofReal_log hxpos.le).symm
              rw [hlog]
              have hexp : Complex.exp ((1 - (D.β j : ℂ)) * (Real.log x : ℂ)) =
                  ((x ^ ((1 : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ) := by
                have hcast : (1 - (D.β j : ℂ)) * (Real.log x : ℂ) =
                    (((Real.log x * (1 - (D.β j : ℝ))) : ℝ) : ℂ) := by push_cast; ring
                rw [hcast, ← Complex.ofReal_exp, Real.rpow_def_of_pos hxpos]
              rw [hexp]
              have hexp_eq : -((1 : ℝ) - (D.β k : ℝ)) + ((1 : ℝ) - (D.β j : ℝ)) =
                  (D.β k : ℝ) - (D.β j : ℝ) := by ring
              calc
                ((x ^ (-((1 : ℝ) - (D.β k : ℝ))) : ℝ) : ℂ) *
                    (c j * (((x ^ ((1 : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ) *
                      ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n))
                    = c j * ((((x ^ (-((1 : ℝ) - (D.β k : ℝ))) : ℝ) : ℂ) *
                        ((x ^ ((1 : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ)) *
                        ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n) := by ring
                _ = c j * (((x ^ ((D.β k : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ) *
                      ∑' n : ℕ, frobZeroCoeff D j n * (x : ℂ) ^ n) := by
                  rw [← Complex.ofReal_mul, ← Real.rpow_add hxpos, hexp_eq]
            refine Tendsto.congr' hev.symm ?_
            have hrpow : Tendsto (fun x : ℝ ↦ ((x ^ ((D.β k : ℝ) - (D.β j : ℝ)) : ℝ) : ℂ))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have h1 := tendsto_rpow_zero_right hdiff_pos
              simpa [Function.comp_def] using
                (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
            simpa using ((hrpow.mul (htend_g j)).const_mul (c j))
      have hsum_tend : Tendsto (fun x : ℝ ↦
          ∑ j : Fin D.m, ((x ^ (-((1 : ℝ) - (D.β k : ℝ))) : ℝ) : ℂ) *
            (c j * frobZeroFun D j (x : ℂ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (c k)) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm_tend j
      have hsum_zero : (fun x : ℝ ↦
          ∑ j : Fin D.m, ((x ^ (-((1 : ℝ) - (D.β k : ℝ))) : ℝ) : ℂ) *
            (c j * frobZeroFun D j (x : ℂ)))
          =ᶠ[nhdsWithin 0 (Set.Ioi 0)] 0 := by
        have hmem : Set.Ioo (0 : ℝ) (frobZeroRadius D) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Ioo_mem_nhdsGT (frobZeroRadius_pos D)
        filter_upwards [hmem] with x hx
        rw [← Finset.mul_sum]
        have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) (frobZeroRadius D) := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
          exact hx.2
        have hx_slit : (x : ℂ) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hx.1]))
        rw [hc (x : ℂ) ⟨hx_ball, hx_slit⟩, mul_zero]
        rfl
      have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (c k)) :=
        hsum_tend.congr' hsum_zero
      exact tendsto_nhds_unique h0 tendsto_const_nhds
  exact fun j ↦ hdesc (D.m - 1 - j.1) j rfl

end FrobeniusAtZero

section FrobeniusAtInf

/-- Explicit geometric growth constant for the Frobenius series at `z = ∞`. -/
noncomputable def frobInfConst (D : InterlacingPair) : ℝ :=
  (max 3 (2 / (D.α ⟨0, D.hm⟩ : ℝ))) ^ D.m

lemma frobInfConst_pos (D : InterlacingPair) : 0 < frobInfConst D := by
  dsimp only [frobInfConst]
  positivity

/-- Explicit outer convergence radius `R > 2` for all `m` Frobenius solutions at `z = ∞`. -/
noncomputable def frobInfRadius (D : InterlacingPair) : ℝ :=
  max 3 (2 * frobInfConst D)

lemma frobInfRadius_gt_two (D : InterlacingPair) : 2 < frobInfRadius D :=
  lt_of_lt_of_le (by norm_num) (le_max_left 3 _)

lemma frobInfRadius_pos (D : InterlacingPair) : 0 < frobInfRadius D :=
  lt_trans (by norm_num) (frobInfRadius_gt_two D)

lemma inv_frobInfRadius_le_inv_const (D : InterlacingPair) :
    1 / frobInfRadius D ≤ 1 / frobInfConst D := by
  have hK := frobInfConst_pos D
  have hle : frobInfConst D ≤ frobInfRadius D :=
    le_trans (by linarith) (le_max_right 3 _)
  exact one_div_le_one_div_of_le hK hle

/-- Recurrence coefficients `ã_{k, n}` of the `k`-th Frobenius solution at `z = ∞`. -/
noncomputable def frobInfCoeff (D : InterlacingPair) (k : Fin D.m) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    frobInfCoeff D k n *
      (hypergeomPolyB (fun j ↦ (D.β j : ℂ))).eval (-(D.α k : ℂ) - (n : ℂ)) /
      (hypergeomPolyA (fun i ↦ (D.α i : ℂ))).eval (-(D.α k : ℂ) - ((n + 1 : ℕ) : ℂ))

@[simp]
lemma frobInfCoeff_zero (D : InterlacingPair) (k : Fin D.m) : frobInfCoeff D k 0 = 1 := by
  rw [frobInfCoeff]

lemma hypergeomPolyA_eval_frobInf_ne_zero (D : InterlacingPair) (k : Fin D.m) (n : ℕ) :
    (hypergeomPolyA (fun i ↦ (D.α i : ℂ))).eval (-(D.α k : ℂ) - ((n + 1 : ℕ) : ℂ)) ≠ 0 := by
  rw [hypergeomPolyA_eval]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 + (D.α k : ℝ) - (D.α i : ℝ) := by
    have hαk : (0 : ℝ) < D.α k := by exact_mod_cast D.α_pos k
    have hαi : (D.α i : ℝ) < 1 := by exact_mod_cast D.α_lt_one i
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcast : -(D.α k : ℂ) - ((n + 1 : ℕ) : ℂ) + (D.α i : ℂ) =
      -((((n : ℝ) + 1 + (D.α k : ℝ) - (D.α i : ℝ) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hcast]
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))

lemma frobInfCoeff_norm_le (D : InterlacingPair) (k : Fin D.m) (n : ℕ) :
    ‖frobInfCoeff D k n‖ ≤ (frobInfConst D) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [frobInfCoeff, mul_div_assoc, norm_mul, pow_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _) (pow_nonneg (frobInfConst_pos D).le n)
    dsimp only [frobInfConst]
    rw [hypergeomPolyB_eval, hypergeomPolyA_eval, ← Finset.prod_div_distrib, norm_prod]
    have hcard : (max (3 : ℝ) (2 / (D.α ⟨0, D.hm⟩ : ℝ))) ^ D.m =
        ∏ _i : Fin D.m, max (3 : ℝ) (2 / (D.α ⟨0, D.hm⟩ : ℝ)) := by
      simp
    rw [hcard]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hnum_eq : -(D.α k : ℂ) - (n : ℂ) + ((D.β i : ℂ) - 1) =
        -((((n : ℝ) + 1 + (D.α k : ℝ) - (D.β i : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    have hden_eq : -(D.α k : ℂ) - ((n + 1 : ℕ) : ℂ) + (D.α i : ℂ) =
        -((((n : ℝ) + 1 + (D.α k : ℝ) - (D.α i : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hnum_eq, hden_eq, neg_div_neg_eq, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs]
    have hα0 : (0 : ℝ) < D.α ⟨0, D.hm⟩ := by exact_mod_cast D.α_pos ⟨0, D.hm⟩
    have hαk_ge : (D.α ⟨0, D.hm⟩ : ℝ) ≤ D.α k := by
      exact_mod_cast D.α_strictMono.monotone (show (⟨0, D.hm⟩ : Fin D.m) ≤ k from Nat.zero_le k.1)
    have hαk_lt : (D.α k : ℝ) < 1 := by exact_mod_cast D.α_lt_one k
    have hαi_lt : (D.α i : ℝ) < 1 := by exact_mod_cast D.α_lt_one i
    have hβi_pos : (0 : ℝ) < D.β i := by exact_mod_cast D.β_pos i
    have hβi_le : (D.β i : ℝ) ≤ 1 := by exact_mod_cast D.β_le_one i
    have hnum_pos : (0 : ℝ) < (n : ℝ) + 1 + (D.α k : ℝ) - (D.β i : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 + (D.α k : ℝ) - (D.α i : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine le_trans ?_ (le_max_right 3 _)
      rw [div_le_div_iff₀ hden_pos hα0]
      simp only [Nat.cast_zero, zero_add]
      nlinarith
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_iff₀ hden_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith

lemma frobInfCoeff_hasRadius (D : InterlacingPair) (k : Fin D.m) :
    HasRadius (frobInfCoeff D k) (1 / frobInfRadius D) :=
  HasRadius.of_bound (M := 1) (K := frobInfConst D) (frobInfConst_pos D)
    (inv_frobInfRadius_le_inv_const D) fun n ↦ by
      simpa using frobInfCoeff_norm_le D k n

/-- The `k`-th local Frobenius solution at `z = ∞`, holomorphic on `{‖z‖ > R} \ (-∞, 0]`. -/
noncomputable def frobInfFun (D : InterlacingPair) (k : Fin D.m) (z : ℂ) : ℂ :=
  Complex.exp (-(D.α k : ℂ) * Complex.log z) *
    ∑' n : ℕ, frobInfCoeff D k n * (z⁻¹) ^ n

/-- Analytic continuation of `frobInfFun D k` across `(-∞, -R)` from `H_+`, holomorphic on
`{‖z‖ > R} \ [0, ∞)`. -/
noncomputable def frobInfContFun (D : InterlacingPair) (k : Fin D.m) (z : ℂ) : ℂ :=
  Complex.exp (-(D.α k : ℂ) * (Complex.log (-z) + Complex.I * Real.pi)) *
    ∑' n : ℕ, frobInfCoeff D k n * (z⁻¹) ^ n

private lemma norm_inv_lt_of_frobInfRadius_lt (D : InterlacingPair) {z : ℂ}
    (hz : frobInfRadius D < ‖z‖) : ‖z⁻¹‖ < 1 / frobInfRadius D := by
  rw [norm_inv, one_div]
  exact inv_strictAnti₀ (frobInfRadius_pos D) hz

lemma frobInfFun_diffOn (D : InterlacingPair) (k : Fin D.m) :
    DifferentiableOn ℂ (frobInfFun D k) ({z : ℂ | frobInfRadius D < ‖z‖} ∩ Complex.slitPlane) := by
  refine DifferentiableOn.mul ?_ ?_
  · intro z hz
    exact (((Complex.hasDerivAt_log hz.2).const_mul _).cexp).differentiableAt.differentiableWithinAt
  · intro z hz
    have hinv_lt : ‖z⁻¹‖ < 1 / frobInfRadius D := norm_inv_lt_of_frobInfRadius_lt D hz.1
    have hinv_mem : z⁻¹ ∈ ball (0 : ℂ) (1 / frobInfRadius D) := by
      simpa [mem_ball_zero_iff] using hinv_lt
    have hg : DifferentiableAt ℂ (fun w ↦ ∑' n : ℕ, frobInfCoeff D k n * w ^ n) z⁻¹ :=
      (frobInfCoeff_hasRadius D k).differentiableOn.differentiableAt (isOpen_ball.mem_nhds hinv_mem)
    have hinv_d : DifferentiableAt ℂ (fun w : ℂ ↦ w⁻¹) z :=
      (hasDerivAt_inv (Complex.slitPlane_ne_zero hz.2)).differentiableAt
    exact (hg.comp z hinv_d).differentiableWithinAt

lemma frobInfContFun_diffOn (D : InterlacingPair) (k : Fin D.m) :
    DifferentiableOn ℂ (frobInfContFun D k)
      ({z : ℂ | frobInfRadius D < ‖z‖} ∩ {z : ℂ | -z ∈ Complex.slitPlane}) := by
  refine DifferentiableOn.mul ?_ ?_
  · intro z hz
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.log (-w)) ((-z)⁻¹ * (-1)) z :=
      (Complex.hasDerivAt_log hz.2).comp z (hasDerivAt_neg z)
    exact (((h1.add_const _).const_mul _).cexp).differentiableAt.differentiableWithinAt
  · intro z hz
    have hinv_lt : ‖z⁻¹‖ < 1 / frobInfRadius D := norm_inv_lt_of_frobInfRadius_lt D hz.1
    have hinv_mem : z⁻¹ ∈ ball (0 : ℂ) (1 / frobInfRadius D) := by
      simpa [mem_ball_zero_iff] using hinv_lt
    have hg : DifferentiableAt ℂ (fun w ↦ ∑' n : ℕ, frobInfCoeff D k n * w ^ n) z⁻¹ :=
      (frobInfCoeff_hasRadius D k).differentiableOn.differentiableAt (isOpen_ball.mem_nhds hinv_mem)
    have hz0 : z ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hz.2)
    have hinv_d : DifferentiableAt ℂ (fun w : ℂ ↦ w⁻¹) z := (hasDerivAt_inv hz0).differentiableAt
    exact (hg.comp z hinv_d).differentiableWithinAt

lemma frobInfFun_ode (D : InterlacingPair) (k : Fin D.m) {z : ℂ}
    (hzR : frobInfRadius D < ‖z‖) (hzs : z ∈ Complex.slitPlane) :
    iteratedDeriv D.m (frobInfFun D k) z =
      ∑ r : Fin D.m,
        hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r z *
          iteratedDeriv r.1 (frobInfFun D k) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hzs
  have hz1 : z ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hzR
    linarith [frobInfRadius_gt_two D]
  have hopen : IsOpen ({w : ℂ | frobInfRadius D < ‖w‖} ∩ Complex.slitPlane) :=
    (isOpen_lt continuous_const continuous_norm).inter Complex.isOpen_slitPlane
  rw [hypergeomODE_iff_polyThetaOp (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) hopen
    (frobInfFun_diffOn D k) ⟨hzR, hzs⟩ hz0 hz1]
  have hrad := frobInfCoeff_hasRadius D k
  have hinv_lt := norm_inv_lt_of_frobInfRadius_lt D hzR
  have hf : frobInfFun D k = fun w ↦
      Complex.exp (-(D.α k : ℂ) * Complex.log w) * ∑' n : ℕ, frobInfCoeff D k n * (w⁻¹) ^ n :=
    rfl
  rw [hf,
    hrad.polyThetaOp_exp_log_inv_mul (-(D.α k : ℂ)) (hypergeomPolyB (fun j ↦ (D.β j : ℂ)))
      hinv_lt hzs,
    hrad.polyThetaOp_exp_log_inv_mul (-(D.α k : ℂ)) (hypergeomPolyA (fun i ↦ (D.α i : ℂ)))
      hinv_lt hzs]
  rw [mul_left_comm, ← mul_sub]
  convert mul_zero (Complex.exp (-(D.α k : ℂ) * Complex.log z)) using 2
  have hsA := (hrad.mul_poly_sub (hypergeomPolyA (fun i ↦ (D.α i : ℂ)))
    (-(D.α k : ℂ))).summable_apply hinv_lt
  rw [hsA.tsum_eq_zero_add]
  have h0 : (hypergeomPolyA (fun i ↦ (D.α i : ℂ))).eval (-(D.α k : ℂ) - (0 : ℕ)) = 0 := by
    rw [hypergeomPolyA_eval]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp
  rw [h0, zero_mul, zero_mul, zero_add, ← tsum_mul_left]
  refine sub_eq_zero.mpr (tsum_congr fun n ↦ ?_)
  rw [frobInfCoeff]
  have hne := hypergeomPolyA_eval_frobInf_ne_zero D k n
  rw [pow_succ']
  field_simp [hne, hz0]

lemma frobInfContFun_eq_of_im_pos (D : InterlacingPair) (k : Fin D.m) {z : ℂ} (hz : 0 < z.im) :
    frobInfContFun D k z = frobInfFun D k z := by
  dsimp only [frobInfContFun, frobInfFun]
  rw [log_neg_add_I_pi_of_im_pos hz]

lemma frobInfContFun_eq_of_im_neg (D : InterlacingPair) (k : Fin D.m) {z : ℂ} (hz : z.im < 0) :
    frobInfContFun D k z =
      Complex.exp (-2 * Real.pi * Complex.I * (D.α k : ℂ)) * frobInfFun D k z := by
  dsimp only [frobInfContFun, frobInfFun]
  have h2pi : -(D.α k : ℂ) * (2 * Real.pi * Complex.I) =
      -2 * Real.pi * Complex.I * (D.α k : ℂ) := by ring
  rw [log_neg_add_I_pi_of_im_neg hz, mul_add, Complex.exp_add, h2pi]
  ring

lemma frobInfContFun_ode (D : InterlacingPair) (k : Fin D.m) {z : ℂ}
    (hzR : frobInfRadius D < ‖z‖) (hzs : -z ∈ Complex.slitPlane) :
    iteratedDeriv D.m (frobInfContFun D k) z =
      ∑ r : Fin D.m,
        hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r z *
          iteratedDeriv r.1 (frobInfContFun D k) z := by
  let U : Set ℂ := {w : ℂ | frobInfRadius D < ‖w‖} ∩ {w : ℂ | -w ∈ Complex.slitPlane}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (Complex.isOpen_slitPlane.preimage continuous_neg)
  have hU_sub : U ⊆ ({0, 1}ᶜ : Set ℂ) := by
    intro w hw h01
    have hlt : frobInfRadius D < ‖w‖ := hw.1
    rcases h01 with rfl | rfl
    · rw [norm_zero] at hlt; linarith [frobInfRadius_pos D]
    · rw [norm_one] at hlt; linarith [frobInfRadius_gt_two D]
  have hU_conn : IsPreconnected U := by
    let p : ℂ := -((1 / (2 * frobInfRadius D) : ℝ) : ℂ)
    have hV_star : IsStarShapedAt (ball (0 : ℂ) (1 / frobInfRadius D) ∩
        {u : ℂ | -u ∈ Complex.slitPlane}) p := by
      have hR := frobInfRadius_pos D
      refine ⟨⟨?_, ?_⟩, fun w hw t ht0 ht1 ↦ ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        field_simp [ne_of_gt hR]; linarith
      · change -p ∈ Complex.slitPlane
        rw [neg_neg, Complex.mem_slitPlane_iff]
        left; simp [hR]
      · rw [mem_ball_zero_iff]
        have hwR : ‖w‖ < 1 / frobInfRadius D := mem_ball_zero_iff.mp hw.1
        have hpR : ‖p‖ < 1 / frobInfRadius D := by
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          field_simp [ne_of_gt hR]; linarith
        have hcomb : p + (t : ℂ) * (w - p) = ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * w := by
          push_cast; ring
        rw [hcomb]
        calc
          ‖((1 - t : ℝ) : ℂ) * p + (t : ℂ) * w‖
              ≤ ‖((1 - t : ℝ) : ℂ) * p‖ + ‖(t : ℂ) * w‖ := norm_add_le _ _
          _ = (1 - t) * ‖p‖ + t * ‖w‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - t) * (1 / frobInfRadius D) + t * (1 / frobInfRadius D) := by
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simpa [one_div] using hpR
            · have h1 := mul_le_mul_of_nonneg_left hpR.le (show (0 : ℝ) ≤ 1 - t by linarith)
              have h2 := mul_lt_mul_of_pos_left hwR ht_pos
              linarith
          _ = 1 / frobInfRadius D := by ring
      · change -(p + (t : ℂ) * (w - p)) ∈ Complex.slitPlane
        rw [Complex.mem_slitPlane_iff]
        have hre : (-(p + (t : ℂ) * (w - p))).re =
            (1 - t) * (1 / (2 * frobInfRadius D)) + t * (-w).re := by
          simp [p]; ring
        have him : (-(p + (t : ℂ) * (w - p))).im = t * (-w).im := by
          simp [p]
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · left; rw [hre]; simp only [sub_zero, one_mul, zero_mul, add_zero]; positivity
        · rcases Complex.mem_slitPlane_iff.mp hw.2 with hre_w | him_w
          · left; rw [hre]
            have h1 : 0 ≤ (1 - t) * (1 / (2 * frobInfRadius D)) :=
              mul_nonneg (by linarith) (by positivity)
            have h2 : 0 < t * (-w).re := mul_pos ht_pos hre_w
            linarith
          · right; rw [him]; exact mul_ne_zero (ne_of_gt ht_pos) him_w
    have himg : (fun u : ℂ ↦ u⁻¹) ''
        (ball (0 : ℂ) (1 / frobInfRadius D) ∩ {u : ℂ | -u ∈ Complex.slitPlane}) = U := by
      ext w
      constructor
      · rintro ⟨u, ⟨huB, huS⟩, rfl⟩
        have hu0 : u ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero huS)
        refine ⟨?_, ?_⟩
        · change frobInfRadius D < ‖u⁻¹‖
          have hu_lt : ‖u‖ < 1 / frobInfRadius D := mem_ball_zero_iff.mp huB
          rw [norm_inv]
          have h1 := inv_strictAnti₀ (norm_pos_iff.mpr hu0) hu_lt
          simpa [one_div] using h1
        · change -(u⁻¹) ∈ Complex.slitPlane
          change -u ∈ Complex.slitPlane at huS
          rw [Complex.mem_slitPlane_iff] at huS ⊢
          have hre : (-(u⁻¹)).re = (-u).re / Complex.normSq u := by
            simp only [Complex.neg_re, Complex.inv_re, neg_div]
          have him : (-(u⁻¹)).im = -((-u).im) / Complex.normSq u := by
            simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
          have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu0
          rcases huS with hre_u | him_u
          · left; rw [hre]; exact div_pos hre_u hns
          · right; rw [him]; exact div_ne_zero (neg_ne_zero.mpr him_u) (ne_of_gt hns)
      · intro hw
        have hwS : -w ∈ Complex.slitPlane := hw.2
        have hw0 : w ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hwS)
        refine ⟨w⁻¹, ⟨?_, ?_⟩, inv_inv w⟩
        · exact mem_ball_zero_iff.mpr (norm_inv_lt_of_frobInfRadius_lt D hw.1)
        · change -(w⁻¹) ∈ Complex.slitPlane
          rw [Complex.mem_slitPlane_iff] at hwS ⊢
          have hre : (-(w⁻¹)).re = (-w).re / Complex.normSq w := by
            simp only [Complex.neg_re, Complex.inv_re, neg_div]
          have him : (-(w⁻¹)).im = -((-w).im) / Complex.normSq w := by
            simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
          have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
          rcases hwS with hre_w | him_w
          · left; rw [hre]; exact div_pos hre_w hns
          · right; rw [him]; exact div_ne_zero (neg_ne_zero.mpr him_w) (ne_of_gt hns)
    rw [← himg]
    refine hV_star.isPreconnected.image (fun u : ℂ ↦ u⁻¹) ?_
    refine continuousOn_inv₀.mono fun u hu ↦ neg_ne_zero.mp (Complex.slitPlane_ne_zero hu.2)
  let z₀ : ℂ := ((2 * frobInfRadius D : ℝ) : ℂ) * Complex.I
  have hz₀_U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · change frobInfRadius D < ‖z₀‖
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [frobInfRadius_pos D])]
      linarith [frobInfRadius_pos D]
    · change -z₀ ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff]
      right; simp [z₀, ne_of_gt (frobInfRadius_pos D)]
  have hev_ode : ∀ᶠ w in nhds z₀,
      iteratedDeriv D.m (frobInfContFun D k) w =
        ∑ r : Fin D.m,
          hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) r w *
            iteratedDeriv r.1 (frobInfContFun D k) w := by
    have hV_open : IsOpen (U ∩ {w : ℂ | 0 < w.im}) :=
      hU_open.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hz₀_V : z₀ ∈ U ∩ {w : ℂ | 0 < w.im} :=
      ⟨hz₀_U, by simp [z₀, frobInfRadius_pos D]⟩
    filter_upwards [hV_open.mem_nhds hz₀_V] with w hw
    have hev : frobInfContFun D k =ᶠ[nhds w] frobInfFun D k :=
      Filter.eventually_of_mem (hV_open.mem_nhds hw) fun u hu ↦
        frobInfContFun_eq_of_im_pos D k hu.2
    have hws : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hw.2))
    have hiter_eq : ∀ j : ℕ,
        iteratedDeriv j (frobInfContFun D k) w = iteratedDeriv j (frobInfFun D k) w :=
      fun j ↦ (hev.iteratedDeriv j).eq_of_nhds
    simp_rw [hiter_eq]
    exact frobInfFun_ode D k hw.1.1 hws
  exact hypergeomODE_of_preconnected (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
    hU_open hU_sub hU_conn (frobInfContFun_diffOn D k) hz₀_U hev_ode ⟨hzR, hzs⟩

lemma frobInfFun_bddOn_outer (D : InterlacingPair) (k : Fin D.m) :
    ∃ C : ℝ, ∀ z : ℂ, 2 * frobInfRadius D ≤ ‖z‖ →
      ‖frobInfFun D k z‖ ≤ C ∧ ‖frobInfContFun D k z‖ ≤ C := by
  have hR := frobInfRadius_pos D
  obtain ⟨M, hM⟩ := (frobInfCoeff_hasRadius D k).bddOn_closedBall (r := 1 / (2 * frobInfRadius D))
    (by positivity) (by field_simp [ne_of_gt hR]; linarith)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp only [norm_zero]; positivity))
  have hα_pos : (0 : ℝ) < D.α k := by exact_mod_cast D.α_pos k
  refine ⟨M, fun z hz ↦ ?_⟩
  have hz1 : (1 : ℝ) ≤ ‖z‖ := by linarith [frobInfRadius_gt_two D]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv_le : ‖z⁻¹‖ ≤ 1 / (2 * frobInfRadius D) := by
    rw [norm_inv, one_div]
    exact inv_anti₀ (by positivity) hz
  have hpow : ‖z‖ ^ (-(D.α k : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (norm_nonneg z)]
    have hge : (1 : ℝ) ≤ ‖z‖ ^ (D.α k : ℝ) := Real.one_le_rpow hz1 hα_pos.le
    exact inv_le_one_of_one_le₀ hge
  refine ⟨?_, ?_⟩
  · dsimp only [frobInfFun]
    rw [norm_mul]
    have hcast : -(D.α k : ℂ) = (((-(D.α k : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_exp_mul_log_eq_rpow _ hz0]
    calc
      ‖z‖ ^ (-(D.α k : ℝ)) * ‖∑' n : ℕ, frobInfCoeff D k n * (z⁻¹) ^ n‖
          ≤ 1 * M := mul_le_mul hpow (hM z⁻¹ hinv_le) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  · dsimp only [frobInfContFun]
    rw [norm_mul, mul_add, Complex.exp_add, norm_mul]
    have hcast : -(D.α k : ℂ) = (((-(D.α k : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_exp_mul_log_eq_rpow _ (neg_ne_zero.mpr hz0), norm_neg]
    have hphase : ‖Complex.exp ((((-(D.α k : ℝ)) : ℝ) : ℂ) * (Complex.I * Real.pi))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : ((((-(D.α k : ℝ)) : ℝ) : ℂ) * (Complex.I * Real.pi)).re = 0 := by simp
      rw [hre, Real.exp_zero]
    rw [hphase, mul_one]
    calc
      ‖z‖ ^ (-(D.α k : ℝ)) * ‖∑' n : ℕ, frobInfCoeff D k n * (z⁻¹) ^ n‖
          ≤ 1 * M := mul_le_mul hpow (hM z⁻¹ hinv_le) (norm_nonneg _) zero_le_one
      _ = M := one_mul M

lemma frobInfFun_linearIndependent (D : InterlacingPair) (c : Fin D.m → ℂ)
    (hc : ∀ z ∈ {w : ℂ | frobInfRadius D < ‖w‖} ∩ Complex.slitPlane,
      ∑ k : Fin D.m, c k * frobInfFun D k z = 0) : ∀ k : Fin D.m, c k = 0 := by
  have hasc : ∀ d : ℕ, ∀ k : Fin D.m, k.1 = d → c k = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk
      have hzero_lt : ∀ j : Fin D.m, j < k → c j = 0 := fun j hjk ↦
        ih j.1 (by omega) j rfl
      have htend_h : ∀ j : Fin D.m,
          Tendsto (fun x : ℝ ↦ ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n)
            atTop (nhds 1) := by
        intro j
        have hcont : ContinuousAt (fun w : ℂ ↦ ∑' n : ℕ, frobInfCoeff D j n * w ^ n) 0 :=
          ((frobInfCoeff_hasRadius D j).differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds
              (mem_ball_self (div_pos one_pos (frobInfRadius_pos D))))).continuousAt
        have hval : (∑' n : ℕ, frobInfCoeff D j n * (0 : ℂ) ^ n) = 1 := by
          rw [tsum_eq_single 0]
          · simp [frobInfCoeff]
          · intro n hn; simp [zero_pow hn]
        rw [← hval]
        have hinv_tend : Tendsto (fun x : ℝ ↦ ((x : ℂ)⁻¹)) atTop (nhds 0) := by
          have h1 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero
          simpa [Function.comp_def, Complex.ofReal_inv] using
            (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
        exact hcont.tendsto.comp hinv_tend
      have hterm_tend : ∀ j : Fin D.m,
          Tendsto (fun x : ℝ ↦
              ((x ^ (D.α k : ℝ) : ℝ) : ℂ) * (c j * frobInfFun D j (x : ℂ)))
            atTop (nhds (if j = k then c k else 0)) := by
        intro j
        by_cases hjk_lt : j < k
        · have hne : j ≠ k := ne_of_lt hjk_lt
          simp only [hne, ↓reduceIte, hzero_lt j hjk_lt, zero_mul, mul_zero]
          exact tendsto_const_nhds
        · by_cases hjk : j = k
          · subst hjk
            simp only [↓reduceIte]
            have hev : (fun x : ℝ ↦
                ((x ^ (D.α j : ℝ) : ℝ) : ℂ) * (c j * frobInfFun D j (x : ℂ)))
                =ᶠ[atTop]
                fun x : ℝ ↦ c j * ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
              dsimp only [frobInfFun]
              have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
              rw [hlog]
              have hexp : Complex.exp (-(D.α j : ℂ) * (Real.log x : ℂ)) =
                  ((x ^ (-(D.α j : ℝ)) : ℝ) : ℂ) := by
                have hcast : -(D.α j : ℂ) * (Real.log x : ℂ) =
                    (((Real.log x * -(D.α j : ℝ)) : ℝ) : ℂ) := by push_cast; ring
                rw [hcast, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx]
              rw [hexp]
              calc
                ((x ^ (D.α j : ℝ) : ℝ) : ℂ) *
                    (c j * (((x ^ (-(D.α j : ℝ)) : ℝ) : ℂ) *
                      ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n))
                    = c j * ((((x ^ (D.α j : ℝ) : ℝ) : ℂ) * ((x ^ (-(D.α j : ℝ)) : ℝ) : ℂ)) *
                        ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n) := by ring
                _ = c j * ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n := by
                  rw [← Complex.ofReal_mul, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero,
                    Complex.ofReal_one, one_mul]
            refine Tendsto.congr' hev.symm ?_
            simpa using (htend_h j).const_mul (c j)
          · have hkj : k < j := lt_of_le_of_ne (not_lt.mp hjk_lt) (Ne.symm hjk)
            simp only [hjk, ↓reduceIte]
            have hdiff_neg : (D.α k : ℝ) - (D.α j : ℝ) < 0 := by
              have : D.α k < D.α j := D.α_strictMono hkj
              exact_mod_cast sub_neg.mpr this
            have hev : (fun x : ℝ ↦
                ((x ^ (D.α k : ℝ) : ℝ) : ℂ) * (c j * frobInfFun D j (x : ℂ)))
                =ᶠ[atTop]
                fun x : ℝ ↦ c j * (((x ^ ((D.α k : ℝ) - (D.α j : ℝ)) : ℝ) : ℂ) *
                  ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n) := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
              dsimp only [frobInfFun]
              have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
              rw [hlog]
              have hexp : Complex.exp (-(D.α j : ℂ) * (Real.log x : ℂ)) =
                  ((x ^ (-(D.α j : ℝ)) : ℝ) : ℂ) := by
                have hcast : -(D.α j : ℂ) * (Real.log x : ℂ) =
                    (((Real.log x * -(D.α j : ℝ)) : ℝ) : ℂ) := by push_cast; ring
                rw [hcast, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx]
              rw [hexp]
              have hexp_eq : (D.α k : ℝ) + -(D.α j : ℝ) = (D.α k : ℝ) - (D.α j : ℝ) := by ring
              calc
                ((x ^ (D.α k : ℝ) : ℝ) : ℂ) *
                    (c j * (((x ^ (-(D.α j : ℝ)) : ℝ) : ℂ) *
                      ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n))
                    = c j * ((((x ^ (D.α k : ℝ) : ℝ) : ℂ) * ((x ^ (-(D.α j : ℝ)) : ℝ) : ℂ)) *
                        ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n) := by ring
                _ = c j * (((x ^ ((D.α k : ℝ) - (D.α j : ℝ)) : ℝ) : ℂ) *
                      ∑' n : ℕ, frobInfCoeff D j n * ((x : ℂ)⁻¹) ^ n) := by
                  rw [← Complex.ofReal_mul, ← Real.rpow_add hx, hexp_eq]
            refine Tendsto.congr' hev.symm ?_
            have hrpow : Tendsto (fun x : ℝ ↦ ((x ^ ((D.α k : ℝ) - (D.α j : ℝ)) : ℝ) : ℂ))
                atTop (nhds 0) := by
              have h1 := tendsto_rpow_neg_atTop (neg_pos.mpr hdiff_neg)
              have h2 : Tendsto (fun x : ℝ ↦ x ^ ((D.α k : ℝ) - (D.α j : ℝ))) atTop (nhds 0) := by
                simpa using h1
              simpa [Function.comp_def] using
                (Complex.continuous_ofReal.continuousAt.tendsto.comp h2)
            simpa using ((hrpow.mul (htend_h j)).const_mul (c j))
      have hsum_tend : Tendsto (fun x : ℝ ↦
          ∑ j : Fin D.m, ((x ^ (D.α k : ℝ) : ℝ) : ℂ) * (c j * frobInfFun D j (x : ℂ)))
          atTop (nhds (c k)) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm_tend j
      have hsum_zero : (fun x : ℝ ↦
          ∑ j : Fin D.m, ((x ^ (D.α k : ℝ) : ℝ) : ℂ) * (c j * frobInfFun D j (x : ℂ)))
          =ᶠ[atTop] 0 := by
        filter_upwards [eventually_gt_atTop (frobInfRadius D)] with x hx
        rw [← Finset.mul_sum]
        have hxpos : 0 < x := lt_trans (frobInfRadius_pos D) hx
        have hx_out : frobInfRadius D < ‖(x : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hxpos.le]; exact hx
        have hx_slit : (x : ℂ) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hxpos]))
        rw [hc (x : ℂ) ⟨hx_out, hx_slit⟩, mul_zero]
        rfl
      have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) atTop (nhds (c k)) :=
        hsum_tend.congr' hsum_zero
      exact tendsto_nhds_unique h0 tendsto_const_nhds
  exact fun k ↦ hasc k.1 k rfl

end FrobeniusAtInf

end PaperLib.Hypergeometric
