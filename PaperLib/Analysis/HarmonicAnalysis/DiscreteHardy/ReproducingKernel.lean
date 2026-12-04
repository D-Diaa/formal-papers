/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.CubePolyProj

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polynomial Reproducing Kernels on Discrete Cubes

This module constructs polynomial reproducing kernels on discrete cubes $Q \subset \mathbb{Z}^N$
of sufficiently large side length $L \ge L_0(N, s)$ via Gram--Schmidt orthonormal polynomials on
$[0, 1]$ and diagonally dominant Gram matrix inversion, together with the moment-uniqueness
criterion for `discreteMomentProj`, proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.DiscreteHardy.exists_poly_reproducing_kernel`: existence of a degree-$s$ polynomial
  reproducing kernel on any discrete cube $Q$ with $Q.\mathrm{side} \ge L_0(N, s)$ satisfying the
  polynomial-growth bound $C_{N,s} |Q|^{-1} (1 + \|y - Q.\mathrm{corner}\|_\infty / L)^s$.
* `PaperLib.DiscreteHardy.discreteMomentProj_eq_of_moments_eq`: equality of
  `discreteMomentProj Q s` for functions sharing all degree-$\le s$ moments on $Q$.

## References

* [S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31--50]
* [R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*,
  Bull. Amer. Math. Soc. **83** (1977), 569--645]

## Tags

discrete Hardy space, polynomial reproducing kernel, discrete cube, vanishing moments
-/

public section

open Filter MeasureTheory Finset

namespace PaperLib.DiscreteHardy

/-! ### Polynomial reproducing kernels on large discrete cubes -/

private lemma mvTotalDegree_sum_le {σ : Type*} {R : Type*} [CommSemiring R]
    {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i ∈ S, (f i).totalDegree ≤ d) :
    (∑ i ∈ S, f i).totalDegree ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a S))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma mvTotalDegree_prod_le {σ : Type*} {R : Type*} [CommSemiring R]
    {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ S, f i).totalDegree ≤ ∑ i ∈ S, (f i).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma poly_eval_growth_bound (p : Polynomial ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, |p.eval t| ≤ K * (1 + |t|) ^ p.natDegree := by
  let K : ℝ := 1 + ∑ d ∈ p.support, |p.coeff d|
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨K, hK, fun t => ?_⟩
  rw [Polynomial.eval_eq_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have ht1 : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hsum : ∑ d ∈ p.support, |p.coeff d * t ^ d| ≤
      (∑ d ∈ p.support, |p.coeff d|) * (1 + |t|) ^ p.natDegree := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [abs_mul, abs_pow]
    have hd_le : d ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp d hd
    have hpow1 : |t| ^ d ≤ (1 + |t|) ^ d :=
      pow_le_pow_left₀ (abs_nonneg t) (le_add_of_nonneg_left zero_le_one) d
    have hpow2 : (1 + |t|) ^ d ≤ (1 + |t|) ^ p.natDegree :=
      pow_le_pow_right₀ ht1 hd_le
    exact mul_le_mul_of_nonneg_left (le_trans hpow1 hpow2) (abs_nonneg _)
  refine le_trans hsum ?_
  have hpow_ge1 : (1 : ℝ) ≤ (1 + |t|) ^ p.natDegree := one_le_pow₀ ht1
  nlinarith

private lemma exists_poly_reproducing_kernel_std (N s : ℕ) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < L₀ ∧ 0 < C ∧
      ∀ (L : ℕ) (hL : 0 < L), L₀ ≤ L → ∀ (y : Fin N → ℤ),
        ∃ W : (Fin N → ℤ) → ℝ,
          (∀ k ∉ (DiscreteCube.std N L hL).toFinset, W k = 0) ∧
          (∀ P ∈ polyDegreeLE N s,
            ∑ k ∈ (DiscreteCube.std N L hL).toFinset, W k * discretePolyEval P k =
              discretePolyEval P y) ∧
          ∀ k ∈ (DiscreteCube.std N L hL).toFinset,
            |W k| ≤ C * ((DiscreteCube.std N L hL).card : ℝ)⁻¹ *
              (1 + (ellInfDist y 0 : ℝ) / (L : ℝ)) ^ s := by
  let idx : Finset (Fin N → Fin (s + 1)) :=
    Finset.univ.filter fun α => ∑ i : Fin N, (α i).1 ≤ s
  have hgs_bound : ∃ B : ℝ, 0 < B ∧ ∀ a : Fin (s + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(unitIntervalOrthoPoly a.1).eval t| ≤ B := by
    let B₀ : ℝ := 1 + ∑ a : Fin (s + 1), ∑ d ∈ (unitIntervalOrthoPoly a.1).support,
      |(unitIntervalOrthoPoly a.1).coeff d|
    refine ⟨B₀, add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _), fun a t ht => ?_⟩
    rw [Polynomial.eval_eq_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have ha_le :
        ∑ d ∈ (unitIntervalOrthoPoly a.1).support,
            |(unitIntervalOrthoPoly a.1).coeff d * t ^ d| ≤
          ∑ d ∈ (unitIntervalOrthoPoly a.1).support, |(unitIntervalOrthoPoly a.1).coeff d| := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
    have hsum_le :
        ∑ d ∈ (unitIntervalOrthoPoly a.1).support, |(unitIntervalOrthoPoly a.1).coeff d| ≤
          ∑ b : Fin (s + 1), ∑ d ∈ (unitIntervalOrthoPoly b.1).support,
            |(unitIntervalOrthoPoly b.1).coeff d| :=
      Finset.single_le_sum
        (f := fun b : Fin (s + 1) =>
          ∑ d ∈ (unitIntervalOrthoPoly b.1).support, |(unitIntervalOrthoPoly b.1).coeff d|)
        (fun b _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    linarith [ha_le, hsum_le]
  rcases hgs_bound with ⟨B, hB, hB_bound⟩
  have h1d_err : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (a b : Fin (s + 1)) (L : ℕ), 0 < L →
      |(L : ℝ)⁻¹ * ∑ j ∈ Finset.range L,
          (unitIntervalOrthoPoly a.1).eval (((j : ℝ) + 2⁻¹) / L) *
            (unitIntervalOrthoPoly b.1).eval (((j : ℝ) + 2⁻¹) / L) -
        (if a = b then 1 else 0)| ≤ C₁ / L := by
    choose C_ab hC_ab_nn hC_ab using fun p : Fin (s + 1) × Fin (s + 1) =>
      riemann_midpoint_error (unitIntervalOrthoPoly p.1.1 * unitIntervalOrthoPoly p.2.1)
    refine ⟨∑ p : Fin (s + 1) × Fin (s + 1), C_ab p,
      Finset.sum_nonneg fun p _ => hC_ab_nn p, fun a b L hL => ?_⟩
    have h_or := unitIntervalOrthoPoly_orthonormal a.1 b.1
    have hif : (if a.1 = b.1 then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
      simp [Fin.ext_iff]
    rw [hif] at h_or
    have hp := hC_ab (a, b) L hL
    simp only [Polynomial.eval_mul] at hp
    rw [h_or] at hp
    refine le_trans hp ?_
    gcongr
    exact Finset.single_le_sum (fun q _ => hC_ab_nn q) (Finset.mem_univ (a, b))
  rcases h1d_err with ⟨C₁, hC₁, h1d_bound⟩
  have hgrowth_all : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ a : Fin (s + 1), ∀ t : ℝ,
      |(unitIntervalOrthoPoly a.1).eval t| ≤ K₀ * (1 + |t|) ^ a.1 := by
    choose K_a hK_a_pos hK_a using fun a : Fin (s + 1) =>
      poly_eval_growth_bound (unitIntervalOrthoPoly a.1)
    refine ⟨1 + ∑ a : Fin (s + 1), K_a a,
      add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun a _ => le_of_lt (hK_a_pos a)),
      fun a t => ?_⟩
    have h1 := hK_a a t
    rw [unitIntervalOrthoPoly_natDegree] at h1
    have hK_le : K_a a ≤ 1 + ∑ b : Fin (s + 1), K_a b :=
      le_trans (Finset.single_le_sum (fun b _ => le_of_lt (hK_a_pos b)) (Finset.mem_univ a))
        (le_add_of_nonneg_left zero_le_one)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hK_le (by positivity))
  rcases hgrowth_all with ⟨K₀, hK₀, hgrowth⟩
  let d : ℕ := idx.card
  let M_prod : ℝ := (N : ℝ) * (1 + C₁) ^ N * C₁
  let L₀ : ℕ := Nat.ceil (2 * (d : ℝ) * M_prod) + 1
  let C_out : ℝ := 2 * (d : ℝ) ^ 2 * B ^ N * K₀ ^ N * (2 : ℝ) ^ s
  have hL₀_pos : 0 < L₀ := Nat.succ_pos _
  have hd_pos : 0 < d := Finset.card_pos.mpr ⟨fun _ => ⟨0, Nat.zero_lt_succ s⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hC_out_pos : 0 < C_out := by positivity
  refine ⟨L₀, C_out, hL₀_pos, hC_out_pos, fun L hL hL_ge y => ?_⟩
  let Q := DiscreteCube.std N L hL
  let coordVal : (Fin N → ℤ) → Fin N → ℝ := fun m i => ((m i : ℝ) + 2⁻¹) / L
  let E : (Fin N → Fin (s + 1)) → (Fin N → ℤ) → ℝ :=
    fun α m => ∏ i : Fin N, (unitIntervalOrthoPoly (α i).1).eval (coordVal m i)
  have hcoord_mem : ∀ m ∈ Q.toFinset, ∀ i : Fin N, coordVal m i ∈ Set.Icc (0 : ℝ) 1 := by
    intro m hm i
    have hi := (DiscreteCube.mem_std_iff.mp hm) i
    dsimp [coordVal]
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    constructor
    · have : (0 : ℝ) ≤ m i := by exact_mod_cast hi.1
      positivity
    · rw [div_le_one hL_pos]
      have : (m i : ℝ) + 1 ≤ L := by exact_mod_cast hi.2
      linarith
  have hE_bound : ∀ α : Fin N → Fin (s + 1), ∀ m ∈ Q.toFinset, |E α m| ≤ B ^ N := by
    intro α m hm
    dsimp [E]
    rw [Finset.abs_prod]
    calc
      ∏ i : Fin N, |(unitIntervalOrthoPoly (α i).1).eval (coordVal m i)|
        ≤ ∏ _i : Fin N, B := by
          gcongr with i _
          exact hB_bound (α i) (coordVal m i) (hcoord_mem m hm i)
      _ = B ^ N := by simp
  have hE_y_bound : ∀ α ∈ idx,
      |E α y| ≤ K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / (L : ℝ)) ^ s := by
    intro α hα
    have hdeg_le : ∑ i : Fin N, (α i).1 ≤ s := (Finset.mem_filter.mp hα).2
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hbase : ∀ i : Fin N,
        1 + |coordVal y i| ≤ 2 * (1 + (ellInfDist y 0 : ℝ) / (L : ℝ)) := by
      intro i
      have hi_le : |(y i : ℝ)| ≤ (ellInfDist y 0 : ℝ) := by
        have h1 : (y i).natAbs ≤ ellInfDist y 0 := by
          simpa using natAbs_sub_le_ellInfDist y 0 i
        have h2 : |(y i : ℝ)| = ((y i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h2]
        exact_mod_cast h1
      have hcoord : |coordVal y i| ≤ (ellInfDist y 0 : ℝ) / L + (L : ℝ)⁻¹ := by
        dsimp [coordVal]
        rw [abs_div, abs_of_pos hL_pos]
        calc
          |(y i : ℝ) + 2⁻¹| / L ≤ (|(y i : ℝ)| + |(2⁻¹ : ℝ)|) / L := by
            gcongr
            exact abs_add_le _ _
          _ ≤ ((ellInfDist y 0 : ℝ) + 1) / L := by
            gcongr
            norm_num
          _ = (ellInfDist y 0 : ℝ) / L + (L : ℝ)⁻¹ := by ring
      have hLinv : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL)
      have hnn : (0 : ℝ) ≤ (ellInfDist y 0 : ℝ) / L := by positivity
      linarith
    dsimp [E]
    rw [Finset.abs_prod]
    calc
      ∏ i : Fin N, |(unitIntervalOrthoPoly (α i).1).eval (coordVal y i)|
        ≤ ∏ i : Fin N, (K₀ * (1 + |coordVal y i|) ^ (α i).1) := by
          gcongr with i _
          exact hgrowth (α i) (coordVal y i)
      _ ≤ ∏ i : Fin N, (K₀ * (2 * (1 + (ellInfDist y 0 : ℝ) / L)) ^ (α i).1) := by
          gcongr with i _
          exact hbase i
      _ = (∏ _i : Fin N, K₀) * ∏ i : Fin N, (2 * (1 + (ellInfDist y 0 : ℝ) / L)) ^ (α i).1 :=
          Finset.prod_mul_distrib
      _ = K₀ ^ N * (2 * (1 + (ellInfDist y 0 : ℝ) / L)) ^ (∑ i : Fin N, (α i).1) := by
          simp [Finset.prod_pow_eq_pow_sum]
      _ ≤ K₀ ^ N * (2 * (1 + (ellInfDist y 0 : ℝ) / L)) ^ s := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_right₀ (by
            have : (0 : ℝ) ≤ (ellInfDist y 0 : ℝ) / L := by positivity
            linarith) hdeg_le
      _ = K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s := by
          rw [mul_pow]; ring
  have hE_poly : ∀ α ∈ idx, ∃ P ∈ polyDegreeLE N s, ∀ m : Fin N → ℤ,
      E α m = discretePolyEval P m := by
    intro α hα
    let P_i : Fin N → MvPolynomial (Fin N) ℝ := fun i =>
      (unitIntervalOrthoPoly (α i).1).eval₂ MvPolynomial.C
        (((L : ℝ)⁻¹ : ℝ) • (MvPolynomial.X i + MvPolynomial.C (2⁻¹ : ℝ)))
    refine ⟨∏ i : Fin N, P_i i, ?_, ?_⟩
    · have hdeg : ∀ i : Fin N, (P_i i).totalDegree ≤ (α i).1 := by
        intro i
        dsimp [P_i]
        rw [Polynomial.eval₂_eq_sum_range]
        refine mvTotalDegree_sum_le
          (Finset.range ((unitIntervalOrthoPoly (α i).1).natDegree + 1)) _ _ fun j hj => ?_
        have hj_le : j ≤ (α i).1 :=
          le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            (unitIntervalOrthoPoly_natDegree _).le
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
        have hdeg_lin :
            ((((L : ℝ)⁻¹ : ℝ) • (MvPolynomial.X i + MvPolynomial.C (2⁻¹ : ℝ))) :
              MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 := by
          refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
          refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
          simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
        exact le_trans (Nat.mul_le_mul_left j hdeg_lin) (by simpa using hj_le)
      refine le_trans (mvTotalDegree_prod_le _ _) ?_
      refine le_trans (Finset.sum_le_sum fun i _ => hdeg i) ?_
      exact (Finset.mem_filter.mp hα).2
    · intro m
      simp only [discretePolyEval_apply, map_prod, E]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [P_i, coordVal]
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.smul_eval,
        MvPolynomial.eval_add, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      ring_nf
  have hP_in_E : ∀ P ∈ polyDegreeLE N s,
      ∃ a : (Fin N → Fin (s + 1)) → ℝ, ∀ m : Fin N → ℤ,
        discretePolyEval P m = ∑ α ∈ idx, a α * E α m := by
    intro P hP
    let Q_poly : MvPolynomial (Fin N) ℝ :=
      MvPolynomial.aeval (fun i => (L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ)) P
    have hQ_deg : Q_poly.totalDegree ≤ s := by
      dsimp [Q_poly]
      conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum]
      refine mvTotalDegree_sum_le P.support _ s fun e he => ?_
      have hmon_eq :
          MvPolynomial.aeval (fun i => (L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ))
              (MvPolynomial.monomial e (P.coeff e)) =
            MvPolynomial.C (P.coeff e) *
              ∏ i : Fin N, ((L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ)) ^ e i := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
        simp [map_prod, map_pow]
      rw [hmon_eq]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (mvTotalDegree_prod_le _ _) ?_
      refine le_trans (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _) ?_
      have h1 : ∀ i : Fin N,
          ((L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ) :
            MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 := by
        intro i
        refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
        exact max_le
          (le_trans (MvPolynomial.totalDegree_smul_le _ _) (by simp [MvPolynomial.totalDegree_X]))
          (le_trans (MvPolynomial.totalDegree_C (-2⁻¹ : ℝ)).le (Nat.zero_le 1))
      calc
        ∑ i : Fin N,
            e i * ((L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ)).totalDegree
          ≤ ∑ i : Fin N, e i * 1 := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h1 i)
        _ = e.sum (fun _ v => v) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
        _ ≤ P.totalDegree := MvPolynomial.le_totalDegree he
        _ ≤ s := hP
    have hQ_eval : ∀ m : Fin N → ℤ,
        discretePolyEval P m = MvPolynomial.eval (coordVal m) Q_poly := by
      intro m
      rw [discretePolyEval_apply]
      dsimp [Q_poly]
      have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
      have haeval : ∀ R : MvPolynomial (Fin N) ℝ,
          MvPolynomial.eval (coordVal m)
            (MvPolynomial.aeval
              (fun i => (L : ℝ) • MvPolynomial.X i + MvPolynomial.C (-2⁻¹ : ℝ)) R) =
          MvPolynomial.eval (fun i => (m i : ℝ)) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, hp,
            MvPolynomial.aeval_X, MvPolynomial.eval_add, MvPolynomial.smul_eval,
            MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_C]
          congr 1
          dsimp [coordVal]
          field_simp [hL_ne]
          ring
      exact (haeval P).symm
    have hmon_span :
        ∀ e : Fin N →₀ ℕ, e.sum (fun _ v => v) ≤ s →
          ∃ c_e : (Fin N → Fin (s + 1)) → ℝ,
            ∀ x : Fin N → ℝ,
              (∏ i : Fin N, x i ^ e i) =
                ∑ α ∈ idx, c_e α * ∏ i : Fin N, (unitIntervalOrthoPoly (α i).1).eval (x i) := by
      intro e he
      have he_i : ∀ i : Fin N, e i ≤ s := fun i => by
        have : e i ≤ e.sum (fun _ v => v) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact le_trans this he
      have h1d : ∀ i : Fin N, ∃ a_i : Fin (s + 1) → ℝ,
          (∀ j : Fin (s + 1), e i < j.1 → a_i j = 0) ∧
          (Polynomial.X : Polynomial ℝ) ^ e i =
            ∑ j : Fin (s + 1), a_i j • unitIntervalOrthoPoly j.1 := by
        intro i
        have hmem_sp := X_pow_mem_span_unitIntervalOrthoPoly (e i)
        rw [Submodule.mem_span_set] at hmem_sp
        rcases hmem_sp with ⟨μ, hμ_supp, hμ_sum⟩
        let a_i : Fin (s + 1) → ℝ :=
          fun j => if j.1 ≤ e i then μ (unitIntervalOrthoPoly j.1) else 0
        refine ⟨a_i, fun j hj => by simp [a_i, Nat.not_le_of_gt hj], ?_⟩
        have hgs_inj : Set.InjOn unitIntervalOrthoPoly {j | j ≤ e i} := by
          intro j₁ _ j₂ _ hEq
          have := congrArg Polynomial.natDegree hEq
          simpa [unitIntervalOrthoPoly_natDegree] using this
        rw [← hμ_sum, Finsupp.sum]
        have hsub_supp : ↑μ.support ⊆ unitIntervalOrthoPoly '' {j | j ≤ e i} := hμ_supp
        symm
        calc
          ∑ j : Fin (s + 1), a_i j • unitIntervalOrthoPoly j.1
            = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) => j.1 ≤ e i),
                μ (unitIntervalOrthoPoly j.1) • unitIntervalOrthoPoly j.1 := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun j : Fin (s + 1) => j.1 ≤ e i)]
                have hzero :
                    ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) => ¬ j.1 ≤ e i),
                      a_i j • unitIntervalOrthoPoly j.1 = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    have hnot := (Finset.mem_filter.mp hj).2
                    simp [a_i, hnot]
                rw [hzero, add_zero]
                refine Finset.sum_congr rfl fun j hj => ?_
                simp [a_i, (Finset.mem_filter.mp hj).2]
          _ = ∑ r ∈ Finset.range (e i + 1),
                μ (unitIntervalOrthoPoly r) • unitIntervalOrthoPoly r := by
                refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
                · intro j hj
                  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
                · intro j₁ _ j₂ _ h; exact Fin.ext h
                · intro r hr
                  have hr' : r ≤ e i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                  exact ⟨⟨r, Nat.lt_succ_of_le (le_trans hr' (he_i i))⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
                · intro j _; rfl
          _ = ∑ p ∈ (Finset.range (e i + 1)).image unitIntervalOrthoPoly, μ p • p := by
                rw [Finset.sum_image]
                intro r₁ hr₁ r₂ hr₂ hEq
                exact hgs_inj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁))
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)) hEq
          _ = ∑ p ∈ μ.support, μ p • p := by
                symm
                refine Finset.sum_subset ?_ fun p _ hp_nmem => by
                  simp [Finsupp.notMem_support_iff.mp hp_nmem]
                intro p hp
                rcases hsub_supp (Finset.mem_coe.mpr hp) with ⟨r, hr, rfl⟩
                exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩
      choose a ha_zero ha_eq using h1d
      refine ⟨fun α => ∏ i : Fin N, a i (α i), fun x => ?_⟩
      have hprod_eq :
          ∏ i : Fin N, x i ^ e i =
            ∏ i : Fin N, ∑ j : Fin (s + 1), a i j * (unitIntervalOrthoPoly j.1).eval (x i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hsum_ev :
            (∑ j : Fin (s + 1), a i j • unitIntervalOrthoPoly j.1).eval (x i) =
              ∑ j : Fin (s + 1), a i j * (unitIntervalOrthoPoly j.1).eval (x i) := by
          change (Polynomial.evalRingHom (x i))
            (∑ j : Fin (s + 1), a i j • unitIntervalOrthoPoly j.1) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Polynomial.eval_smul]
        have h1 := congrArg (Polynomial.eval (x i)) (ha_eq i)
        simpa [hsum_ev] using h1
      rw [hprod_eq, Fintype.prod_sum]
      symm
      change ∑ α ∈ idx, (∏ i : Fin N, a i (α i)) *
          ∏ i : Fin N, (unitIntervalOrthoPoly (α i).1).eval (x i) =
        ∑ α ∈ (Finset.univ : Finset (Fin N → Fin (s + 1))),
          ∏ i : Fin N, a i (α i) * (unitIntervalOrthoPoly (α i).1).eval (x i)
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.sum_subset (Finset.subset_univ idx) fun α _ hα_nmem => ?_
      have hnot : ¬ (∑ i : Fin N, (α i).1 ≤ s) := by
        intro hle; exact hα_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hex : ∃ i : Fin N, e i < (α i).1 := by
        by_contra hall
        push Not at hall
        apply hnot
        refine le_trans (Finset.sum_le_sum fun i _ => hall i) ?_
        simpa [Finsupp.sum_fintype] using he
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ha_zero i₀ (α i₀) hi₀])
    choose c_e hc_e using fun (e : {e : Fin N →₀ ℕ // e.sum (fun _ v => v) ≤ s}) =>
      hmon_span e.1 e.2
    let suppQ := Q_poly.support.attach
    refine ⟨fun α => ∑ e ∈ suppQ, Q_poly.coeff e.1 *
      c_e ⟨e.1, le_trans (MvPolynomial.le_totalDegree e.2) hQ_deg⟩ α, fun m => ?_⟩
    rw [hQ_eval m]
    conv_lhs => rw [MvPolynomial.as_sum (p := Q_poly)]
    simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
    have hfp : ∀ e : Fin N →₀ ℕ,
        (e.prod fun n k => coordVal m n ^ k) = ∏ i : Fin N, coordVal m i ^ e i :=
      fun e => Finsupp.prod_fintype e _ (fun _ => by simp)
    simp_rw [hfp]
    have h_attach :
        ∑ e ∈ Q_poly.support, Q_poly.coeff e * ∏ i : Fin N, coordVal m i ^ e i =
          ∑ e ∈ suppQ, Q_poly.coeff e.1 *
            ∑ α ∈ idx,
              c_e ⟨e.1, le_trans (MvPolynomial.le_totalDegree e.2) hQ_deg⟩ α * E α m := by
      rw [← Finset.sum_attach Q_poly.support]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      exact hc_e ⟨e.1, le_trans (MvPolynomial.le_totalDegree e.2) hQ_deg⟩ (coordVal m)
    rw [h_attach]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hGram_err :
      ∀ α β : Fin N → Fin (s + 1),
        |((Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m) -
          (if α = β then 1 else 0)| ≤ M_prod / L := by
    intro α β
    have hfactor :
        (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m =
          ∏ i : Fin N, ((L : ℝ)⁻¹ * ∑ j ∈ Finset.range L,
            (unitIntervalOrthoPoly (α i).1).eval (((j : ℝ) + 2⁻¹) / L) *
              (unitIntervalOrthoPoly (β i).1).eval (((j : ℝ) + 2⁻¹) / L)) := by
      have hcard_eq : (Q.card : ℝ) = (L : ℝ) ^ N := by
        rw [DiscreteCube.card_eq_side_pow, DiscreteCube.std_side]
        push_cast; rfl
      rw [hcard_eq, ← inv_pow]
      have hsum_prod :
          ∑ m ∈ Q.toFinset, E α m * E β m =
            ∏ i : Fin N, ∑ j ∈ Finset.range L,
              (unitIntervalOrthoPoly (α i).1).eval (((j : ℝ) + 2⁻¹) / L) *
                (unitIntervalOrthoPoly (β i).1).eval (((j : ℝ) + 2⁻¹) / L) := by
        have hbij :
            ∑ m ∈ Q.toFinset, E α m * E β m =
              ∑ g : Fin N → Fin L,
                ∏ i : Fin N,
                  (unitIntervalOrthoPoly (α i).1).eval (((g i).1 + 2⁻¹ : ℝ) / L) *
                    (unitIntervalOrthoPoly (β i).1).eval (((g i).1 + 2⁻¹ : ℝ) / L) := by
          symm
          refine Finset.sum_bij (fun (g : Fin N → Fin L) _ i => ((g i).1 : ℤ)) ?_ ?_ ?_ ?_
          · intro g _
            dsimp [Q]
            rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_std_iff]
            intro i
            exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (g i).2⟩
          · intro g₁ _ g₂ _ h
            ext i
            exact Int.ofNat.inj (congrFun h i)
          · intro m hm
            dsimp [Q] at hm
            rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_std_iff] at hm
            refine ⟨fun i => ⟨(m i).toNat, (Int.toNat_lt (hm i).1).mpr (hm i).2⟩,
              Finset.mem_univ _, ?_⟩
            ext i
            exact Int.toNat_of_nonneg (hm i).1
          · intro g _
            dsimp [E, coordVal]
            simp only [Int.cast_natCast, Finset.prod_mul_distrib]
        rw [hbij]
        have hps := Fintype.prod_sum (fun (i : Fin N) (j : Fin L) =>
          (unitIntervalOrthoPoly (α i).1).eval (((j.1 : ℝ) + 2⁻¹) / L) *
            (unitIntervalOrthoPoly (β i).1).eval (((j.1 : ℝ) + 2⁻¹) / L))
        rw [← hps]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact Fin.sum_univ_eq_sum_range
          (fun j : ℕ =>
            (unitIntervalOrthoPoly (α i).1).eval (((j : ℝ) + 2⁻¹) / L) *
              (unitIntervalOrthoPoly (β i).1).eval (((j : ℝ) + 2⁻¹) / L)) L
      rw [hsum_prod, show (L : ℝ)⁻¹ ^ N = ∏ _i : Fin N, (L : ℝ)⁻¹ by simp,
        ← Finset.prod_mul_distrib]
    have hif_prod :
        (if α = β then (1 : ℝ) else 0) =
          ∏ i : Fin N, if α i = β i then (1 : ℝ) else 0 := by
      by_cases h : α = β
      · subst h; simp
      · have hex : ∃ i : Fin N, α i ≠ β i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        simp only [h, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hfactor, hif_prod]
    let u : Fin N → ℝ := fun i =>
      (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L,
        (unitIntervalOrthoPoly (α i).1).eval (((j : ℝ) + 2⁻¹) / L) *
          (unitIntervalOrthoPoly (β i).1).eval (((j : ℝ) + 2⁻¹) / L)
    let v : Fin N → ℝ := fun i => if α i = β i then 1 else 0
    change |∏ i : Fin N, u i - ∏ i : Fin N, v i| ≤ M_prod / L
    have huv_diff : ∀ i : Fin N, |u i - v i| ≤ C₁ / L := fun i =>
      h1d_bound (α i) (β i) L hL
    have hu_bnd : ∀ i : Fin N, |u i| ≤ 1 + C₁ := by
      intro i
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hC1_le : C₁ / L ≤ C₁ := div_le_self hC₁ hL1
      have huv_1d : |u i| ≤ |v i| + C₁ / L := by
        have := abs_sub_abs_le_abs_sub (u i) (v i)
        linarith [huv_diff i]
      have hv_le : |v i| ≤ 1 := by dsimp [v]; split_ifs <;> norm_num
      linarith
    have hM_ge1 : (1 : ℝ) ≤ 1 + C₁ := le_add_of_nonneg_right hC₁
    have hprod_diff : ∀ S : Finset (Fin N),
        |∏ i ∈ S, u i - ∏ i ∈ S, v i| ≤
          (S.card : ℝ) * (1 + C₁) ^ N * (C₁ / L) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S' ha ihS =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hid : u a * ∏ i ∈ S', u i - v a * ∏ i ∈ S', v i =
            (u a - v a) * ∏ i ∈ S', u i + v a * (∏ i ∈ S', u i - ∏ i ∈ S', v i) := by ring
        rw [hid]
        have hS'_le : S'.card ≤ N := by
          simpa using Finset.card_le_univ S'
        have hpu : |∏ i ∈ S', u i| ≤ (1 + C₁) ^ N := by
          rw [Finset.abs_prod]
          calc
            ∏ i ∈ S', |u i| ≤ ∏ _i ∈ S', (1 + C₁) := by
              gcongr with i _
              exact hu_bnd i
            _ = (1 + C₁) ^ S'.card := by simp
            _ ≤ (1 + C₁) ^ N := pow_le_pow_right₀ hM_ge1 hS'_le
        have hS'1 : |∏ i ∈ S', u i - ∏ i ∈ S', v i| ≤
            (S'.card : ℝ) * (1 + C₁) ^ N * (C₁ / L) := ihS
        have hva1 : |v a| ≤ 1 := by dsimp [v]; split_ifs <;> norm_num
        calc
          |(u a - v a) * ∏ i ∈ S', u i + v a * (∏ i ∈ S', u i - ∏ i ∈ S', v i)|
            ≤ |(u a - v a) * ∏ i ∈ S', u i| + |v a * (∏ i ∈ S', u i - ∏ i ∈ S', v i)| :=
              abs_add_le _ _
          _ = |u a - v a| * |∏ i ∈ S', u i| + |v a| * |∏ i ∈ S', u i - ∏ i ∈ S', v i| := by
              simp [abs_mul]
          _ ≤ (C₁ / L) * (1 + C₁) ^ N +
                1 * ((S'.card : ℝ) * (1 + C₁) ^ N * (C₁ / L)) :=
              add_le_add
                (mul_le_mul (huv_diff a) hpu (abs_nonneg _) (by positivity))
                (mul_le_mul hva1 hS'1 (abs_nonneg _) zero_le_one)
          _ = ((S'.card + 1 : ℕ) : ℝ) * (1 + C₁) ^ N * (C₁ / L) := by
              push_cast; ring
    have hfinal := hprod_diff Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hfinal
    simpa [M_prod, mul_div_assoc'] using hfinal
  have hdd : ∀ α β : Fin N → Fin (s + 1),
      |((Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m) -
        (if α = β then 1 else 0)| * (d : ℝ) ≤ 2⁻¹ := by
    intro α β
    have h1 := hGram_err α β
    have hL₀_ge : 2 * (d : ℝ) * M_prod ≤ L := by
      have hceil : 2 * (d : ℝ) * M_prod ≤ (Nat.ceil (2 * (d : ℝ) * M_prod) : ℝ) :=
        Nat.le_ceil _
      have : Nat.ceil (2 * (d : ℝ) * M_prod) ≤ L := le_trans (Nat.le_succ _) hL_ge
      exact le_trans hceil (by exact_mod_cast this)
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hM_nn : 0 ≤ M_prod := by positivity
    calc
      |((Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α m * E β m) - (if α = β then 1 else 0)| * (d : ℝ)
        ≤ (M_prod / L) * (d : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg d)
      _ = (M_prod * (d : ℝ)) / L := div_mul_eq_mul_div _ _ _
      _ ≤ 2⁻¹ := by rw [div_le_iff₀ hL_pos]; linarith
  let G_mat : ↥idx → ↥idx → ℝ := fun α β =>
    (Q.card : ℝ)⁻¹ * ∑ m ∈ Q.toFinset, E α.1 m * E β.1 m
  let G_lin : (↥idx → ℝ) →ₗ[ℝ] (↥idx → ℝ) :=
    { toFun := fun c β => ∑ α : ↥idx, c α * G_mat α β
      map_add' := fun c₁ c₂ => by
        ext β; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext β; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  have hG_dom : ∀ c : ↥idx → ℝ, ∃ α₀ : ↥idx,
      (∀ α : ↥idx, |c α| ≤ |c α₀|) ∧ |c α₀| * 2⁻¹ ≤ |G_lin c α₀| := by
    intro c
    have hidx_ne : (Finset.univ : Finset ↥idx).Nonempty := by
      let α_z : Fin N → Fin (s + 1) := fun _ => ⟨0, Nat.zero_lt_succ s⟩
      exact ⟨⟨α_z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [α_z]⟩⟩, Finset.mem_univ _⟩
    rcases Finset.exists_max_image (Finset.univ : Finset ↥idx) (fun α => |c α|) hidx_ne with
      ⟨α₀, _, hα₀_max⟩
    refine ⟨α₀, fun α => hα₀_max α (Finset.mem_univ _), ?_⟩
    have hsplit_c : c α₀ = ∑ α : ↥idx, c α * (if α = α₀ then (1 : ℝ) else 0) := by
      rw [Finset.sum_eq_single α₀]
      · simp
      · intro α _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiff : |c α₀| - |G_lin c α₀| ≤ |c α₀ - G_lin c α₀| := abs_sub_abs_le_abs_sub _ _
    have hG_eq : G_lin c α₀ = ∑ α : ↥idx, c α * G_mat α α₀ := rfl
    have herr : |c α₀ - G_lin c α₀| ≤ |c α₀| * 2⁻¹ := by
      rw [hG_eq]
      nth_rw 1 [hsplit_c]
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ α : ↥idx, |c α * (if α = α₀ then (1 : ℝ) else 0) - c α * G_mat α α₀|
          = ∑ α : ↥idx, |c α| * |G_mat α α₀ - (if α = α₀ then 1 else 0)| := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← mul_sub, abs_mul, abs_sub_comm]
        _ ≤ ∑ α : ↥idx, |c α₀| * |G_mat α α₀ - (if α = α₀ then 1 else 0)| :=
            Finset.sum_le_sum fun α _ =>
              mul_le_mul_of_nonneg_right (hα₀_max α (Finset.mem_univ _)) (abs_nonneg _)
        _ ≤ ∑ _α : ↥idx, |c α₀| * (2⁻¹ / (d : ℝ)) := by
            refine Finset.sum_le_sum fun α _ =>
              mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
            have h1 := hdd α.1 α₀.1
            have hif : (if α = α₀ then (1 : ℝ) else 0) = if α.1 = α₀.1 then 1 else 0 := by
              simp only [Subtype.ext_iff]
            dsimp [G_mat]
            rwa [hif]
        _ = |c α₀| * 2⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            change (d : ℝ) * (|c α₀| * (2⁻¹ / (d : ℝ))) = |c α₀| * 2⁻¹
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
            field_simp [hd_ne]
    linarith
  have hG_inj : Function.Injective G_lin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rcases hG_dom c with ⟨α₀, hmax, hdom⟩
    have hc0 : G_lin c α₀ = 0 := congrFun hc α₀
    rw [hc0, abs_zero] at hdom
    have hα₀0 : |c α₀| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    ext α
    exact abs_eq_zero.mp (le_antisymm (le_trans (hmax α) hα₀0.le) (abs_nonneg _))
  have hG_surj : Function.Surjective G_lin := LinearMap.surjective_of_injective hG_inj
  rcases hG_surj (fun β => E β.1 y) with ⟨c, hc_eq⟩
  let W : (Fin N → ℤ) → ℝ := fun k =>
    if k ∈ Q.toFinset then (Q.card : ℝ)⁻¹ * ∑ α : ↥idx, c α * E α.1 k else 0
  have hc_bound : ∀ α : ↥idx,
      |c α| ≤ 2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s := by
    rcases hG_dom c with ⟨α₀, hmax, hdom⟩
    have hc_rhs : |G_lin c α₀| = |E α₀.1 y| := by
      have := congrFun hc_eq α₀
      rw [this]
    rw [hc_rhs] at hdom
    have hα₀_le := le_trans hdom (hE_y_bound α₀.1 α₀.2)
    intro α
    calc
      |c α| ≤ |c α₀| := hmax α
      _ = 2 * (|c α₀| * 2⁻¹) := by ring
      _ ≤ 2 * (K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s) := by gcongr
      _ = 2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s := by ring
  refine ⟨W, fun k hk => by simp [W, Q, hk], fun P hP => ?_, fun k hk => ?_⟩
  · rcases hP_in_E P hP with ⟨a_coeff, ha_eval⟩
    have hE_rep : ∀ β : ↥idx, ∑ k ∈ Q.toFinset, W k * E β.1 k = E β.1 y := by
      intro β
      have hsum :
          ∑ k ∈ Q.toFinset, W k * E β.1 k = ∑ α : ↥idx, c α * G_mat α β := by
        have h1 :
            ∑ k ∈ Q.toFinset, W k * E β.1 k =
              (Q.card : ℝ)⁻¹ * ∑ k ∈ Q.toFinset, (∑ α : ↥idx, c α * E α.1 k) * E β.1 k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          dsimp [W]
          simp [hk]
          ring
        rw [h1]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp [G_mat]
        rw [Finset.mul_sum, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      exact congrFun hc_eq β
    have heq_sum :
        ∑ k ∈ Q.toFinset, W k * discretePolyEval P k =
          ∑ α : ↥idx, a_coeff α.1 * ∑ k ∈ Q.toFinset, W k * E α.1 k := by
      have h1 :
          ∑ k ∈ Q.toFinset, W k * discretePolyEval P k =
            ∑ k ∈ Q.toFinset, W k * ∑ α : ↥idx, a_coeff α.1 * E α.1 k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ha_eval k, ← Finset.sum_coe_sort idx]
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq_sum]
    simp_rw [hE_rep]
    rw [Finset.sum_coe_sort idx (fun α => a_coeff α * E α y)]
    exact (ha_eval y).symm
  · change k ∈ Q.toFinset at hk
    dsimp [W]
    have hcard_nn : (0 : ℝ) ≤ (Q.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg Q.card)
    simp only [hk, ↓reduceIte, abs_mul, abs_of_nonneg hcard_nn]
    have hsum_c :
        |∑ α : ↥idx, c α * E α.1 k| ≤
          (d : ℝ) * (2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s * B ^ N) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ α : ↥idx, |c α * E α.1 k|
          = ∑ α : ↥idx, |c α| * |E α.1 k| := by simp [abs_mul]
        _ ≤ ∑ _α : ↥idx,
              (2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s) * B ^ N :=
            Finset.sum_le_sum fun α _ =>
              mul_le_mul (hc_bound α) (hE_bound α.1 k hk) (abs_nonneg _) (by positivity)
        _ = (d : ℝ) *
              (2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s * B ^ N) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    calc
      (Q.card : ℝ)⁻¹ * |∑ α : ↥idx, c α * E α.1 k|
        ≤ (Q.card : ℝ)⁻¹ *
            ((d : ℝ) * (2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s * B ^ N)) :=
          mul_le_mul_of_nonneg_left hsum_c (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ C_out * (Q.card : ℝ)⁻¹ * (1 + (ellInfDist y 0 : ℝ) / L) ^ s := by
          dsimp [C_out]
          have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
            nlinarith
          have hrest_nn :
              0 ≤ (Q.card : ℝ)⁻¹ *
                (2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s * B ^ N) := by
            positivity
          calc
            (Q.card : ℝ)⁻¹ *
                ((d : ℝ) * (2 * K₀ ^ N * (2 : ℝ) ^ s *
                  (1 + (ellInfDist y 0 : ℝ) / L) ^ s * B ^ N))
              = (d : ℝ) * ((Q.card : ℝ)⁻¹ *
                  (2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s * B ^ N)) := by
                ring
            _ ≤ (d : ℝ) ^ 2 * ((Q.card : ℝ)⁻¹ *
                  (2 * K₀ ^ N * (2 : ℝ) ^ s * (1 + (ellInfDist y 0 : ℝ) / L) ^ s * B ^ N)) :=
                mul_le_mul_of_nonneg_right hd_le hrest_nn
            _ = (2 * (d : ℝ) ^ 2 * B ^ N * K₀ ^ N * (2 : ℝ) ^ s) * (Q.card : ℝ)⁻¹ *
                  (1 + (ellInfDist y 0 : ℝ) / L) ^ s := by ring

/-- Existence of a polynomial reproducing kernel of total degree at most `s` on every discrete
cube `Q` of side length at least `L₀(N, s)`, with uniform polynomial growth away from `Q`. -/
theorem exists_poly_reproducing_kernel (N s : ℕ) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < L₀ ∧ 0 < C ∧
      ∀ (Q : DiscreteCube N), L₀ ≤ Q.side → ∀ (y : Fin N → ℤ),
        ∃ W : (Fin N → ℤ) → ℝ,
          (∀ k ∉ Q.toFinset, W k = 0) ∧
          (∀ P ∈ polyDegreeLE N s,
            ∑ k ∈ Q.toFinset, W k * discretePolyEval P k = discretePolyEval P y) ∧
          ∀ k ∈ Q.toFinset,
            |W k| ≤ C * (Q.card : ℝ)⁻¹ *
              (1 + (ellInfDist y Q.corner : ℝ) / (Q.side : ℝ)) ^ s := by
  rcases exists_poly_reproducing_kernel_std N s with ⟨L₀, C, hL₀, hC, hstd⟩
  refine ⟨L₀, C, hL₀, hC, fun Q hQ_side y => ?_⟩
  rcases hstd Q.side Q.side_pos hQ_side (y - Q.corner) with ⟨W₀, hW₀_supp, hW₀_rep, hW₀_bnd⟩
  let W : (Fin N → ℤ) → ℝ := fun k => W₀ (k - Q.corner)
  have hQ_eq : Q = (DiscreteCube.std N Q.side Q.side_pos).translate Q.corner := by
    ext i <;> simp
  have hcard : Q.card = (DiscreteCube.std N Q.side Q.side_pos).card := by
    simp [DiscreteCube.card_eq_side_pow]
  refine ⟨W, fun k hk => ?_, fun P hP => ?_, fun k hk => ?_⟩
  · have hk' : k - Q.corner ∉ (DiscreteCube.std N Q.side Q.side_pos).toFinset := by
      intro hmem
      exact hk (by rw [hQ_eq]; exact (DiscreteCube.mem_translate_iff).mpr hmem)
    exact hW₀_supp (k - Q.corner) hk'
  · let P_sh : MvPolynomial (Fin N) ℝ :=
      MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (Q.corner i : ℝ)) P
    have hP_sh_deg : P_sh ∈ polyDegreeLE N s := by
      change P_sh.totalDegree ≤ s
      dsimp [P_sh]
      conv_lhs => rw [MvPolynomial.as_sum (p := P)]
      rw [map_sum]
      refine mvTotalDegree_sum_le P.support _ s fun e he => ?_
      have hmon :
          MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (Q.corner i : ℝ))
              (MvPolynomial.monomial e (P.coeff e)) =
            MvPolynomial.C (P.coeff e) *
              ∏ i : Fin N, (MvPolynomial.X i + MvPolynomial.C (Q.corner i : ℝ)) ^ e i := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
        simp [map_prod, map_pow]
      rw [hmon]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (mvTotalDegree_prod_le _ _) ?_
      refine le_trans (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _) ?_
      have h1 : ∀ i : Fin N,
          (MvPolynomial.X i + MvPolynomial.C (Q.corner i : ℝ) :
            MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 := fun i =>
        le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (MvPolynomial.totalDegree_X i).le
            ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le 1)))
      calc
        ∑ i : Fin N, e i * (MvPolynomial.X i + MvPolynomial.C (Q.corner i : ℝ)).totalDegree
          ≤ ∑ i : Fin N, e i * 1 := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h1 i)
        _ = e.sum (fun _ v => v) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
        _ ≤ P.totalDegree := MvPolynomial.le_totalDegree he
        _ ≤ s := hP
    have hev_all : ∀ (R : MvPolynomial (Fin N) ℝ) (z : Fin N → ℤ),
        discretePolyEval
            (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (Q.corner i : ℝ)) R)
            z =
          discretePolyEval R (z + Q.corner) := by
      intro R z
      simp only [discretePolyEval_apply]
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_add, MvPolynomial.eval_X,
          MvPolynomial.eval_C, hp, Pi.add_apply, Int.cast_add]
    have hev : ∀ z : Fin N → ℤ,
        discretePolyEval P_sh z = discretePolyEval P (z + Q.corner) := fun z => hev_all P z
    have hsum_bij :
        ∑ k ∈ Q.toFinset, W k * discretePolyEval P k =
          ∑ z ∈ (DiscreteCube.std N Q.side Q.side_pos).toFinset,
            W₀ z * discretePolyEval P_sh z := by
      refine Finset.sum_bij (fun k _ => k - Q.corner) ?_ ?_ ?_ ?_
      · intro k hk'
        rw [hQ_eq] at hk'
        exact (DiscreteCube.mem_translate_iff).mp hk'
      · intro k₁ _ k₂ _ h; exact sub_left_inj.mp h
      · intro z hz
        refine ⟨z + Q.corner, ?_, by simp⟩
        rw [DiscreteCube.mem_toFinset]
        conv_lhs => rw [hQ_eq]
        exact (DiscreteCube.mem_translate_iff).mpr (by simpa using hz)
      · intro k _
        simp only [W, hev, sub_add_cancel]
    rw [hsum_bij, hW₀_rep P_sh hP_sh_deg, hev, sub_add_cancel]
  · have hk' : k - Q.corner ∈ (DiscreteCube.std N Q.side Q.side_pos).toFinset := by
      rw [hQ_eq] at hk
      exact (DiscreteCube.mem_translate_iff).mp hk
    have hdist : ellInfDist (y - Q.corner) 0 = ellInfDist y Q.corner :=
      ellInfDist_sub_zero y Q.corner
    rw [hcard, ← hdist]
    exact hW₀_bnd (k - Q.corner) hk'

/-- Two lattice functions with identical moments of total degree at most `s` on `Q` have
identical `discreteMomentProj Q s`. -/
lemma discreteMomentProj_eq_of_moments_eq {N : ℕ} (Q : DiscreteCube N) (s : ℕ)
    (u v : (Fin N → ℤ) → ℝ)
    (hmom : ∀ P ∈ polyDegreeLE N s,
      ∑ k ∈ Q.toFinset, u k * discretePolyEval P k =
        ∑ k ∈ Q.toFinset, v k * discretePolyEval P k) :
    ∀ k, discreteMomentProj Q s u k = discreteMomentProj Q s v k := by
  intro k
  by_cases hk : k ∈ Q.toFinset
  · rcases discreteMomentProj_mem_poly Q s (u - v) with ⟨P, hP, hPeq⟩
    have horth := discreteMomentProj_orthogonal Q s (u - v) hP
    have hzero : ∑ m ∈ Q.toFinset, (u m - v m) * discretePolyEval P m = 0 := by
      have hsub :
          ∑ m ∈ Q.toFinset, (u m - v m) * discretePolyEval P m =
            ∑ m ∈ Q.toFinset, u m * discretePolyEval P m -
              ∑ m ∈ Q.toFinset, v m * discretePolyEval P m := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsub, hmom P hP, sub_self]
    have hsum_sq : ∑ m ∈ Q.toFinset, (discreteMomentProj Q s (u - v) m) ^ 2 = 0 := by
      have h1 :
          ∑ m ∈ Q.toFinset, (discreteMomentProj Q s (u - v) m) ^ 2 =
            ∑ m ∈ Q.toFinset,
              ((u - v) m - ((u - v) m - discreteMomentProj Q s (u - v) m)) *
                discretePolyEval P m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hPeq m hm]
        ring
      rw [h1]
      have h2 :
          ∑ m ∈ Q.toFinset,
              ((u - v) m - ((u - v) m - discreteMomentProj Q s (u - v) m)) *
                discretePolyEval P m =
            ∑ m ∈ Q.toFinset, (u m - v m) * discretePolyEval P m -
              ∑ m ∈ Q.toFinset,
                ((u - v) m - discreteMomentProj Q s (u - v) m) * discretePolyEval P m := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by simp [Pi.sub_apply]; ring
      rw [h2, hzero, horth, sub_zero]
    have hk_sq : (discreteMomentProj Q s (u - v) k) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hsum_sq k hk
    have hk_sub : discreteMomentProj Q s (u - v) k = 0 := sq_eq_zero_iff.mp hk_sq
    have hlin : discreteMomentProj Q s (u - v) k =
        discreteMomentProj Q s u k - discreteMomentProj Q s v k := by
      rw [sub_eq_add_neg, discreteMomentProj_add, show -v = (-1 : ℝ) • v by ext x; simp,
        discreteMomentProj_smul]
      ring
    linarith
  · rw [discreteMomentProj_eq_zero_of_notMem hk, discreteMomentProj_eq_zero_of_notMem hk]

end PaperLib.DiscreteHardy
