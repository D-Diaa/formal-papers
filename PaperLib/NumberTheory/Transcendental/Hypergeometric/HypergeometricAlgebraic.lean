/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.Interlacing

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import PaperLib.NumberTheory.Transcendental.Hypergeometric.FrobeniusAtOne
import PaperLib.NumberTheory.Transcendental.Hypergeometric.FrobeniusOperator
import PaperLib.NumberTheory.Transcendental.Hypergeometric.FrobeniusSolutions
import PaperLib.NumberTheory.Transcendental.Hypergeometric.HypergeometricMonodromy
import PaperLib.NumberTheory.Transcendental.Hypergeometric.StarLinearODE

/-!
# Algebraicity of Interlacing Hypergeometric Series via Finite Monodromy

This module combines the finite monodromy group constructed in `HypergeometricMonodromy` with
removable-singularity and Liouville polynomiality arguments to prove that for every interlacing
parameter datum `D`, the formal generalized hypergeometric series
$$
  {}_m F_{m - 1}(\boldsymbol{\alpha}; \boldsymbol{\beta}; X)
  = \sum_{n = 0}^\infty \frac{\prod_i (\alpha_i)_n}{\prod_j (\beta_j)_n} X^n
  \in \mathbb{Q}\llbracket X \rrbracket
$$
is algebraic over $\mathbb{Q}[X]$.

## Architecture

1. **Finite monodromy orbit**: by `monodromyGroup_finite`, the monodromy orbit $\mathcal{F}$ of
   the hypergeometric solution $f_0$ is finite.
2. **Global meromorphic symmetric functions**: the elementary symmetric coefficients of
   $\prod_{y \in \mathcal{F}} (Y - y(z))$ are monodromy-invariant, hence single-valued holomorphic
   on $\mathbb{C} \setminus \{0, 1\}$.
3. **Removable singularities and Liouville polynomiality**: clearing the at-most-$O(|1 - z|^{-1})$
   singularities at $z = 1$ by $(1 - z)^{\#\mathcal{F}}$ yields entire functions of polynomial
   growth $O(|z|^{\#\mathcal{F}})$, which by Liouville's theorem are polynomials in $\mathbb{C}[X]$.
4. **Descent to $\mathbb{Q}[X]$**: equating power-series coefficients near $0$ gives a nonzero
   annihilator $P \in \mathbb{C}[X][Y]$ of `hypergeomSeries D.α D.β`, and projecting via a
   $\mathbb{Q}$-linear functional $\psi : \mathbb{C} \to_{\mathbb{Q}} \mathbb{Q}$ yields a nonzero
   annihilator in $\mathbb{Q}[X][Y]$.

## Main results

* `PaperLib.Hypergeometric.isAlgebraic_hypergeomSeries`: for every `D : InterlacingPair`,
  `IsAlgebraic ℚ[X] (hypergeomSeries D.α D.β)`.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354. DOI: 10.1007/BF01393900.
* F. Rodriguez-Villegas, *Integral ratios of factorials and algebraic hypergeometric functions*,
  Oberwolfach Reports 2 (2005), 1814–1816; arXiv:math/0701362.

## Tags

hypergeometric differential equation, monodromy group, finite monodromy, algebraic power series
-/

public section

open Filter Metric Topology
open scoped Polynomial PowerSeries

namespace PaperLib.Hypergeometric

section OrbitAndPolynomials

/-! ### Finite monodromy orbit, symmetric coefficients, removable singularities, and Liouville -/

/-- The distinguished hypergeometric solution `f₀ ∈ HyperSol D` (`j = m - 1`, `β_{m-1} = 1`). -/
private noncomputable def hypergeomSol (D : InterlacingPair) : HyperSol D :=
  frobZeroSol D ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩

private lemma hypergeomSol_toScalar (D : InterlacingPair) {z : ℂ}
    (hzR : z ∈ ball (0 : ℂ) (frobZeroRadius D)) (hzs : z ∈ Complex.slitPlane) :
    (hypergeomSol D).toScalar D.hm z =
      ∑' n : ℕ, (hypergeomCoeff D.α D.β n : ℂ) * z ^ n := by
  rw [hypergeomSol, frobZeroSol_toScalar D _ hzR hzs, frobZeroFun_last_eq_tsum]

/-- Polynomial product `∏ y ∈ S, (Y - C (f y z))` has differentiable coefficients in `z`. -/
private lemma differentiableOn_prod_X_sub_C_coeff {ι : Type*}
    (S : Finset ι) {U : Set ℂ} {f : ι → ℂ → ℂ} (hf : ∀ y ∈ S, DifferentiableOn ℂ (f y) U)
    (k : ℕ) :
    DifferentiableOn ℂ
      (fun z ↦ (∏ y ∈ S, (Polynomial.X - Polynomial.C (f y z))).coeff k) U := by
  induction S using Finset.cons_induction generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableOn_const ((1 : ℂ[X]).coeff k)
  | cons a t ha ih =>
    have hcoeff : ∀ z : ℂ,
        (∏ y ∈ Finset.cons a t ha, (Polynomial.X - Polynomial.C (f y z))).coeff k =
          (if k = 0 then 0 else (∏ y ∈ t, (Polynomial.X - Polynomial.C (f y z))).coeff (k - 1)) -
            f a z * (∏ y ∈ t, (Polynomial.X - Polynomial.C (f y z))).coeff k := by
      intro z
      rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      congr 1
      cases k with
      | zero => simp
      | succ k => simp
    simp_rw [hcoeff]
    have h1 : DifferentiableOn ℂ
        (fun z ↦ if k = 0 then (0 : ℂ)
          else (∏ y ∈ t, (Polynomial.X - Polynomial.C (f y z))).coeff (k - 1)) U := by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact differentiableOn_const 0
      · simp only [hk, ↓reduceIte]
        exact ih (fun y hy ↦ hf y (Finset.mem_cons_of_mem hy)) (k - 1)
    exact h1.sub ((hf a (Finset.mem_cons_self a t)).mul
      (ih (fun y hy ↦ hf y (Finset.mem_cons_of_mem hy)) k))

/-- Elementary norm bound on the coefficients of `∏ y ∈ S, (Y - C (v y))`. -/
private lemma norm_prod_X_sub_C_coeff_le {ι : Type*}
    (S : Finset ι) {v : ι → ℂ} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ y ∈ S, ‖v y‖ ≤ B) (k : ℕ) :
    ‖(∏ y ∈ S, (Polynomial.X - Polynomial.C (v y))).coeff k‖ ≤ (1 + B) ^ S.card := by
  induction S using Finset.cons_induction generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have ht := fun m ↦ ih (fun y hy ↦ hv y (Finset.mem_cons_of_mem hy)) m
    have h1 : ‖(Polynomial.X * ∏ y ∈ t, (Polynomial.X - Polynomial.C (v y))).coeff k‖ ≤
        (1 + B) ^ t.card := by
      cases k with
      | zero =>
        simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, norm_zero]
        positivity
      | succ k => simpa using ht k
    have h2 : ‖v a * (∏ y ∈ t, (Polynomial.X - Polynomial.C (v y))).coeff k‖ ≤
        B * (1 + B) ^ t.card := by
      rw [norm_mul]
      exact mul_le_mul (hv a (Finset.mem_cons_self a t)) (ht k) (norm_nonneg _) hB
    calc
      ‖(Polynomial.X * ∏ y ∈ t, (Polynomial.X - Polynomial.C (v y))).coeff k -
            v a * (∏ y ∈ t, (Polynomial.X - Polynomial.C (v y))).coeff k‖
          ≤ ‖(Polynomial.X * ∏ y ∈ t, (Polynomial.X - Polynomial.C (v y))).coeff k‖ +
            ‖v a * (∏ y ∈ t, (Polynomial.X - Polynomial.C (v y))).coeff k‖ := norm_sub_le _ _
      _ ≤ (1 + B) ^ t.card + B * (1 + B) ^ t.card := add_le_add h1 h2
      _ = (1 + B) ^ t.card * (1 + B) := by ring

/-- Monicity of `∏ y ∈ S, (Y - C (v y))` of degree `S.card`. -/
private lemma prod_X_sub_C_coeff_card {ι : Type*} (S : Finset ι) (v : ι → ℂ) :
    (∏ y ∈ S, (Polynomial.X - Polynomial.C (v y))).coeff S.card = 1 := by
  have hmon : (∏ y ∈ S, (Polynomial.X - Polynomial.C (v y))).Monic :=
    Polynomial.monic_prod_of_monic S _ fun y _ ↦ Polynomial.monic_X_sub_C (v y)
  have hdeg : (∏ y ∈ S, (Polynomial.X - Polynomial.C (v y))).natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic S _ fun y _ ↦ Polynomial.monic_X_sub_C (v y)]
    simp
  rw [← hdeg]
  exact hmon.leadingCoeff

/-- Degree bound for `∏ y ∈ S, (Y - C (v y))`. -/
private lemma prod_X_sub_C_natDegree {ι : Type*} (S : Finset ι) (v : ι → ℂ) :
    (∏ y ∈ S, (Polynomial.X - Polynomial.C (v y))).natDegree = S.card := by
  rw [Polynomial.natDegree_prod_of_monic S _ fun y _ ↦ Polynomial.monic_X_sub_C (v y)]
  simp

/-- Uniform bound on all solutions in a finite set `S ⊆ HyperSol D` near `0`, `∞`, and `1`. -/
private lemma exists_orbit_bounds (D : InterlacingPair) (S : Finset (HyperSol D)) :
    (∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ y ∈ S, ∀ z : ℂ, ‖z‖ ≤ frobZeroRadius D / 2 → z ≠ 0 →
      (z ∈ Complex.slitPlane → ‖y.toScalar D.hm z‖ ≤ B₀) ∧
      (-z ∈ Complex.slitPlane → ‖(extNeg D y).toScalar D.hm z‖ ≤ B₀)) ∧
    (∃ Binf : ℝ, 0 ≤ Binf ∧ ∀ y ∈ S, ∀ z : ℂ, 2 * frobInfRadius D ≤ ‖z‖ →
      (z ∈ Complex.slitPlane → ‖(extInf D y).toScalar D.hm z‖ ≤ Binf) ∧
      (-z ∈ Complex.slitPlane → ‖(extNeg D y).toScalar D.hm z‖ ≤ Binf)) ∧
    (∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ y ∈ S, ∀ z : ℂ, ‖1 - z‖ ≤ frobOneRadius D / 2 → z ≠ 1 →
      (1 - z ∈ Complex.slitPlane → ‖y.toScalar D.hm z‖ ≤ B₁ * ‖1 - z‖⁻¹) ∧
      (z - 1 ∈ Complex.slitPlane → ‖(extInf D y).toScalar D.hm z‖ ≤ B₁ * ‖1 - z‖⁻¹)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Near z = 0
    have hC : ∀ j : Fin D.m, ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ frobZeroRadius D / 2 → z ≠ 0 →
        ‖frobZeroFun D j z‖ ≤ C ∧ ‖frobZeroContFun D j z‖ ≤ C := frobZeroFun_bddOn_half D
    choose C₀ hC₀ using hC
    let M₀ : ℝ := ∑ j : Fin D.m, max 0 (C₀ j)
    let K₀ : ℝ := ∑ y ∈ S, ∑ j : Fin D.m, ‖(basisZero D).repr y j‖
    refine ⟨K₀ * M₀, by positivity, fun y hy z hz hz0 ↦ ?_⟩
    have hcoeff_le : ∀ j : Fin D.m, ‖(basisZero D).repr y j‖ ≤ K₀ := fun j ↦
      (Finset.single_le_sum (f := fun i : Fin D.m ↦ ‖(basisZero D).repr y i‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun w ↦ ∑ i : Fin D.m, ‖(basisZero D).repr w i‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hy)
    have hy_eq : y = ∑ j : Fin D.m, ((basisZero D).repr y j) • frobZeroSol D j := by
      conv_lhs => rw [← (basisZero D).sum_repr y]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [basisZero_apply]
    have hzR : z ∈ ball (0 : ℂ) (frobZeroRadius D) := by
      rw [mem_ball_zero_iff]; linarith [frobZeroRadius_pos D]
    refine ⟨fun hzs ↦ ?_, fun hzs ↦ ?_⟩
    · have hsc : y.toScalar D.hm z =
          ∑ j : Fin D.m, (basisZero D).repr y j * frobZeroFun D j z := by
        conv_lhs => rw [hy_eq]
        rw [sum_smul_toScalar]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [frobZeroSol_toScalar D j hzR hzs]
      rw [hsc]
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j : Fin D.m, ‖(basisZero D).repr y j * frobZeroFun D j z‖
            ≤ ∑ j : Fin D.m, K₀ * max 0 (C₀ j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (hcoeff_le j) ((hC₀ j z hz hz0).1.trans (le_max_right _ _))
                (norm_nonneg _) (by positivity)
        _ = K₀ * M₀ := (Finset.mul_sum _ _ _).symm
    · have hsc : (extNeg D y).toScalar D.hm z =
          ∑ j : Fin D.m, (basisZero D).repr y j * frobZeroContFun D j z := by
        conv_lhs => rw [hy_eq]
        rw [map_sum]
        simp only [map_smul]
        rw [sum_smul_toScalar]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [extNeg_frobZeroSol_toScalar D j hzR hzs]
      rw [hsc]
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j : Fin D.m, ‖(basisZero D).repr y j * frobZeroContFun D j z‖
            ≤ ∑ j : Fin D.m, K₀ * max 0 (C₀ j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (hcoeff_le j) ((hC₀ j z hz hz0).2.trans (le_max_right _ _))
                (norm_nonneg _) (by positivity)
        _ = K₀ * M₀ := (Finset.mul_sum _ _ _).symm
  · -- Near z = ∞
    choose Cinf hCinf using frobInfFun_bddOn_outer D
    let Minf : ℝ := ∑ k : Fin D.m, max 0 (Cinf k)
    let Kinf : ℝ := ∑ y ∈ S, ∑ k : Fin D.m, ‖(basisInf D).repr y k‖
    refine ⟨Kinf * Minf, by positivity, fun y hy z hz ↦ ?_⟩
    have hcoeff_le : ∀ k : Fin D.m, ‖(basisInf D).repr y k‖ ≤ Kinf := fun k ↦
      (Finset.single_le_sum (f := fun i : Fin D.m ↦ ‖(basisInf D).repr y i‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun w ↦ ∑ i : Fin D.m, ‖(basisInf D).repr w i‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hy)
    have hy_eq : y = ∑ k : Fin D.m, ((basisInf D).repr y k) • frobInfSol D k := by
      conv_lhs => rw [← (basisInf D).sum_repr y]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [basisInf_apply]
    have hzR : frobInfRadius D < ‖z‖ := by linarith [frobInfRadius_pos D]
    refine ⟨fun hzs ↦ ?_, fun hzs ↦ ?_⟩
    · have hsc : (extInf D y).toScalar D.hm z =
          ∑ k : Fin D.m, (basisInf D).repr y k * frobInfFun D k z := by
        conv_lhs => rw [hy_eq]
        rw [map_sum]
        simp only [map_smul]
        rw [sum_smul_toScalar]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [extInf_frobInfSol_toScalar D k hzR hzs]
      rw [hsc]
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ k : Fin D.m, ‖(basisInf D).repr y k * frobInfFun D k z‖
            ≤ ∑ k : Fin D.m, Kinf * max 0 (Cinf k) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (hcoeff_le k) ((hCinf k z hz).1.trans (le_max_right _ _))
                (norm_nonneg _) (by positivity)
        _ = Kinf * Minf := (Finset.mul_sum _ _ _).symm
    · have hsc : (extNeg D y).toScalar D.hm z =
          ∑ k : Fin D.m, (basisInf D).repr y k * frobInfContFun D k z := by
        conv_lhs => rw [hy_eq]
        rw [map_sum]
        simp only [map_smul]
        rw [sum_smul_toScalar]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [extNeg_frobInfSol_toScalar D k hzR hzs]
      rw [hsc]
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ k : Fin D.m, ‖(basisInf D).repr y k * frobInfContFun D k z‖
            ≤ ∑ k : Fin D.m, Kinf * max 0 (Cinf k) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (hcoeff_le k) ((hCinf k z hz).2.trans (le_max_right _ _))
                (norm_nonneg _) (by positivity)
        _ = Kinf * Minf := (Finset.mul_sum _ _ _).symm
  · -- Near z = 1
    choose Cholo hCholo using frobOneHoloFun_bddOn_half D
    obtain ⟨Csing, hCsing0, hCsing⟩ := frobOneSingFun_bound_half D
    let M₁ : ℝ := (∑ j : Fin (D.m - 1), max 0 (Cholo j)) + Csing
    let K₁ : ℝ := ∑ y ∈ S, ∑ i : Fin D.m, ‖(basisOne D).repr y i‖
    refine ⟨K₁ * M₁, by positivity, fun y hy z hz hz1 ↦ ?_⟩
    have hcoeff_le : ∀ i : Fin D.m, ‖(basisOne D).repr y i‖ ≤ K₁ := fun i ↦
      (Finset.single_le_sum (f := fun k : Fin D.m ↦ ‖(basisOne D).repr y k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun w ↦ ∑ k : Fin D.m, ‖(basisOne D).repr w k‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hy)
    have hy_eq : y = ∑ i : Fin D.m, ((basisOne D).repr y i) • frobOneSol D i := by
      conv_lhs => rw [← (basisOne D).sum_repr y]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [basisOne_apply]
    have hzR : z ∈ ball (1 : ℂ) (frobOneRadius D) := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; linarith [frobOneRadius_pos D]
    have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
    have hle1 : ‖1 - z‖ ≤ 1 := by linarith [frobOneRadius_lt_half D]
    have hone_le_inv : (1 : ℝ) ≤ ‖1 - z‖⁻¹ := one_le_inv₀ hpos |>.mpr hle1
    have hrpow_le_inv : ‖1 - z‖ ^ (-(1 / 2 : ℝ)) ≤ ‖1 - z‖⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by norm_num)
    let fbound : Fin D.m → ℝ := fun i ↦
      if hi : i.1 < D.m - 1 then max 0 (Cholo ⟨i.1, hi⟩) else Csing
    have hfbound_sum : ∑ i : Fin D.m, fbound i = M₁ := by
      let last : Fin D.m := ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
      have hlast : fbound last = Csing := by simp [fbound, last]
      rw [hlast]
      congr 1
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
          have hne : i ≠ last := (Finset.mem_erase.mp hi).1
          have : i.1 ≠ D.m - 1 := fun h ↦ hne (Fin.ext h)
          omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (D.m - 1) → ℕ) h)
      · intro j _
        refine ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, rfl⟩
        have : j.1 = D.m - 1 := congrArg Fin.val h
        omega
      · intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hlt : i.1 < D.m - 1 := by
          have : i.1 ≠ D.m - 1 := fun h ↦ hne (Fin.ext h)
          omega
        simp [fbound, hlt]
    refine ⟨fun hzs ↦ ?_, fun hzs ↦ ?_⟩
    · have hsc : y.toScalar D.hm z =
          ∑ i : Fin D.m, (basisOne D).repr y i * (frobOneSol D i).toScalar D.hm z := by
        conv_lhs => rw [hy_eq]
        exact sum_smul_toScalar Finset.univ _ _ z
      rw [hsc]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin D.m,
          ‖(basisOne D).repr y i * (frobOneSol D i).toScalar D.hm z‖ ≤
            K₁ * fbound i * ‖1 - z‖⁻¹ := by
        intro i
        rw [norm_mul, mul_assoc]
        refine mul_le_mul (hcoeff_le i) ?_ (norm_nonneg _) (by positivity)
        dsimp only [fbound]
        split_ifs with hi
        · rw [frobOneSol_toScalar_of_lt D hi hzR hzs]
          calc
            ‖frobOneHoloFun D ⟨i.1, hi⟩ z‖
                ≤ max 0 (Cholo ⟨i.1, hi⟩) := (hCholo ⟨i.1, hi⟩ z hz).trans (le_max_right _ _)
            _ = max 0 (Cholo ⟨i.1, hi⟩) * 1 := (mul_one _).symm
            _ ≤ max 0 (Cholo ⟨i.1, hi⟩) * ‖1 - z‖⁻¹ :=
              mul_le_mul_of_nonneg_left hone_le_inv (le_max_left _ _)
        · rw [frobOneSol_toScalar_of_not_lt D hi hzR hzs]
          exact (hCsing z hz hz1).1.trans (mul_le_mul_of_nonneg_left hrpow_le_inv hCsing0)
      calc
        ∑ i : Fin D.m, ‖(basisOne D).repr y i * (frobOneSol D i).toScalar D.hm z‖
            ≤ ∑ i : Fin D.m, K₁ * fbound i * ‖1 - z‖⁻¹ := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = K₁ * (∑ i : Fin D.m, fbound i) * ‖1 - z‖⁻¹ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = K₁ * M₁ * ‖1 - z‖⁻¹ := by rw [hfbound_sum]
    · have hsc : (extInf D y).toScalar D.hm z =
          ∑ i : Fin D.m, (basisOne D).repr y i * (extInf D (frobOneSol D i)).toScalar D.hm z := by
        conv_lhs => rw [hy_eq]
        rw [map_sum]
        simp only [map_smul]
        exact sum_smul_toScalar Finset.univ _ _ z
      rw [hsc]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin D.m,
          ‖(basisOne D).repr y i * (extInf D (frobOneSol D i)).toScalar D.hm z‖ ≤
            K₁ * fbound i * ‖1 - z‖⁻¹ := by
        intro i
        rw [norm_mul, mul_assoc]
        refine mul_le_mul (hcoeff_le i) ?_ (norm_nonneg _) (by positivity)
        dsimp only [fbound]
        split_ifs with hi
        · rw [extInf_frobOneSol_toScalar_of_lt D hi hzR hzs]
          calc
            ‖frobOneHoloFun D ⟨i.1, hi⟩ z‖
                ≤ max 0 (Cholo ⟨i.1, hi⟩) := (hCholo ⟨i.1, hi⟩ z hz).trans (le_max_right _ _)
            _ = max 0 (Cholo ⟨i.1, hi⟩) * 1 := (mul_one _).symm
            _ ≤ max 0 (Cholo ⟨i.1, hi⟩) * ‖1 - z‖⁻¹ :=
              mul_le_mul_of_nonneg_left hone_le_inv (le_max_left _ _)
        · rw [extInf_frobOneSol_toScalar_of_not_lt D hi hzR hzs]
          exact (hCsing z hz hz1).2.trans (mul_le_mul_of_nonneg_left hrpow_le_inv hCsing0)
      calc
        ∑ i : Fin D.m, ‖(basisOne D).repr y i * (extInf D (frobOneSol D i)).toScalar D.hm z‖
            ≤ ∑ i : Fin D.m, K₁ * fbound i * ‖1 - z‖⁻¹ := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = K₁ * (∑ i : Fin D.m, fbound i) * ‖1 - z‖⁻¹ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = K₁ * M₁ * ‖1 - z‖⁻¹ := by rw [hfbound_sum]

/-- If `w ≠ 0` and `w ∉ slitPlane`, then `-w ∈ slitPlane`. -/
private lemma neg_mem_slitPlane_of_not_mem {w : ℂ} (hw0 : w ≠ 0) (hws : w ∉ Complex.slitPlane) :
    -w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hws ⊢
  have hnot : w.re ≤ 0 ∧ w.im = 0 := by
    by_contra h
    apply hws
    by_cases him : w.im = 0
    · left
      by_contra hle
      exact h ⟨not_lt.mp hle, him⟩
    · right; exact him
  left
  have hre_ne : w.re ≠ 0 := fun h0 ↦ hw0 (Complex.ext h0 hnot.2)
  simp; linarith [lt_of_le_of_ne hnot.1 hre_ne]

/-- Existence of a nonzero polynomial `P ∈ ℂ[X][X]` vanishing identically on `hypergeomSol D`
over `ball 0 r₀ ∩ slitPlane`. -/
private lemma exists_complex_annihilator_analytic (D : InterlacingPair) :
    ∃ (N : ℕ) (P : Fin (N + 1) → ℂ[X]),
      P ⟨N, Nat.lt_succ_self N⟩ ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) (frobZeroRadius D) ∩ Complex.slitPlane,
        ∑ k : Fin (N + 1), (P k).eval z * ((hypergeomSol D).toScalar D.hm z) ^ k.1 = 0 := by
  classical
  let G := Subgroup.closure ({toGL D (monoZero D), toGL D (monoOne D)} :
    Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ))
  have hG_fin : (G : Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)).Finite :=
    monodromyGroup_finite D
  let orbitSet : Set (HyperSol D) :=
    (fun g : Matrix.GeneralLinearGroup (Fin D.m) ℂ ↦ actGL D g (hypergeomSol D)) '' (G : Set _)
  have horb_fin : orbitSet.Finite := hG_fin.image _
  let S : Finset (HyperSol D) := horb_fin.toFinset
  have hf₀_mem : hypergeomSol D ∈ S := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨1, G.one_mem, actGL_one D _⟩
  have hM0_mem : toGL D (monoZero D) ∈ G :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hM1_mem : toGL D (monoOne D) ∈ G :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hS_monoZero : ∀ y ∈ S, monoZero D y ∈ S := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨toGL D (monoZero D) * g, G.mul_mem hM0_mem hg, ?_⟩
    dsimp only
    rw [actGL_mul, actGL_toGL]
  have hS_monoOne : ∀ y ∈ S, monoOne D y ∈ S := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨toGL D (monoOne D) * g, G.mul_mem hM1_mem hg, ?_⟩
    dsimp only
    rw [actGL_mul, actGL_toGL]
  let cMain : ℕ → ℂ → ℂ := fun k z ↦
    (∏ y ∈ S, (Polynomial.X - Polynomial.C (y.toScalar D.hm z))).coeff k
  let cNeg : ℕ → ℂ → ℂ := fun k z ↦
    (∏ y ∈ S, (Polynomial.X - Polynomial.C ((extNeg D y).toScalar D.hm z))).coeff k
  let cInf : ℕ → ℂ → ℂ := fun k z ↦
    (∏ y ∈ S, (Polynomial.X - Polynomial.C ((extInf D y).toScalar D.hm z))).coeff k
  have hS_bij_zero : ∀ k z, (∏ y ∈ S, (Polynomial.X -
        Polynomial.C ((monoZero D y).toScalar D.hm z))).coeff k = cMain k z := by
    intro k z
    refine congrArg (fun p : ℂ[X] ↦ p.coeff k) ?_
    refine Finset.prod_bij (fun y _ ↦ monoZero D y) hS_monoZero
      (fun y₁ _ y₂ _ h ↦ (monoZero D).injective h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    rw [Set.Finite.mem_toFinset] at hy
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨actGL D ((toGL D (monoZero D))⁻¹ * g) (hypergeomSol D), ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact ⟨(toGL D (monoZero D))⁻¹ * g, G.mul_mem (G.inv_mem hM0_mem) hg, rfl⟩
    · rw [← actGL_toGL, ← actGL_mul, mul_inv_cancel_left]
  have hS_bij_one : ∀ k z, (∏ y ∈ S, (Polynomial.X -
        Polynomial.C ((monoOne D y).toScalar D.hm z))).coeff k = cMain k z := by
    intro k z
    refine congrArg (fun p : ℂ[X] ↦ p.coeff k) ?_
    refine Finset.prod_bij (fun y _ ↦ monoOne D y) hS_monoOne
      (fun y₁ _ y₂ _ h ↦ (monoOne D).injective h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    rw [Set.Finite.mem_toFinset] at hy
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨actGL D ((toGL D (monoOne D))⁻¹ * g) (hypergeomSol D), ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact ⟨(toGL D (monoOne D))⁻¹ * g, G.mul_mem (G.inv_mem hM1_mem) hg, rfl⟩
    · rw [← actGL_toGL, ← actGL_mul, mul_inv_cancel_left]
  have hMain_eq_Neg : ∀ k {z : ℂ}, z.im ≠ 0 → cMain k z = cNeg k z := by
    intro k z him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · rw [← hS_bij_zero k z]
      refine congrArg (fun p : ℂ[X] ↦ p.coeff k) (Finset.prod_congr rfl fun y _ ↦ ?_)
      simp only [LinearODESol.toScalar_apply, monoZero_apply_of_im_neg D y hneg]
    · refine congrArg (fun p : ℂ[X] ↦ p.coeff k) (Finset.prod_congr rfl fun y _ ↦ ?_)
      simp only [LinearODESol.toScalar_apply, extNeg_apply_of_im_pos D y hpos]
  have hMain_eq_Inf : ∀ k {z : ℂ}, z.im ≠ 0 → cMain k z = cInf k z := by
    intro k z him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · rw [← hS_bij_one k z]
      refine congrArg (fun p : ℂ[X] ↦ p.coeff k) (Finset.prod_congr rfl fun y _ ↦ ?_)
      simp only [LinearODESol.toScalar_apply, monoOne_apply_of_im_neg D y hneg]
    · refine congrArg (fun p : ℂ[X] ↦ p.coeff k) (Finset.prod_congr rfl fun y _ ↦ ?_)
      simp only [LinearODESol.toScalar_apply, extInf_apply_of_im_pos D y hpos]
  let F : ℕ → ℂ → ℂ := fun k z ↦
    if z ∈ domMain then cMain k z else if z ∈ domNeg then cNeg k z else cInf k z
  have hF_main : ∀ k {z : ℂ}, z ∈ domMain → F k z = cMain k z := fun k _ hz ↦ by
    simp [F, hz]
  have hF_neg : ∀ k {z : ℂ}, z ∈ domNeg → F k z = cNeg k z := fun k z hz ↦ by
    dsimp only [F]
    by_cases hm : z ∈ domMain
    · simp only [hm, ↓reduceIte]
      exact hMain_eq_Neg k (im_ne_zero_of_mem_domMain_domNeg hm hz)
    · simp [hm, hz]
  have hF_inf : ∀ k {z : ℂ}, z ∈ domInf → F k z = cInf k z := fun k z hz ↦ by
    dsimp only [F]
    by_cases hm : z ∈ domMain
    · simp only [hm, ↓reduceIte]
      exact hMain_eq_Inf k (im_ne_zero_of_mem_domMain_domInf hm hz)
    · by_cases hn : z ∈ domNeg
      · simp only [hm, hn, ↓reduceIte]
        have him := im_ne_zero_of_mem_domNeg_domInf hn hz
        rw [← hMain_eq_Neg k him, hMain_eq_Inf k him]
      · simp [hm, hn]
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) ({0, 1}ᶜ : Set ℂ) := by
    intro k z hz
    have hz0 : z ≠ 0 := fun h ↦ hz (Or.inl h)
    have hz1 : z ≠ 1 := fun h ↦ hz (Or.inr h)
    have hdM : DifferentiableOn ℂ (cMain k) domMain :=
      differentiableOn_prod_X_sub_C_coeff S (fun y _ ↦ y.toScalar_diff D.hm) k
    have hdN : DifferentiableOn ℂ (cNeg k) domNeg :=
      differentiableOn_prod_X_sub_C_coeff S (fun y _ ↦ (extNeg D y).toScalar_diff D.hm) k
    have hdI : DifferentiableOn ℂ (cInf k) domInf :=
      differentiableOn_prod_X_sub_C_coeff S (fun y _ ↦ (extInf D y).toScalar_diff D.hm) k
    rcases mem_domMain_or_domNeg_or_domInf hz0 hz1 with hm | hn | hi
    · have hev : F k =ᶠ[nhds z] cMain k :=
        Filter.eventually_of_mem (domMain.isOpen.mem_nhds hm) fun _ hw ↦ hF_main k hw
      exact ((hdM.differentiableAt (domMain.isOpen.mem_nhds hm)).congr_of_eventuallyEq hev)
        |>.differentiableWithinAt
    · have hev : F k =ᶠ[nhds z] cNeg k :=
        Filter.eventually_of_mem (domNeg.isOpen.mem_nhds hn) fun _ hw ↦ hF_neg k hw
      exact ((hdN.differentiableAt (domNeg.isOpen.mem_nhds hn)).congr_of_eventuallyEq hev)
        |>.differentiableWithinAt
    · have hev : F k =ᶠ[nhds z] cInf k :=
        Filter.eventually_of_mem (domInf.isOpen.mem_nhds hi) fun _ hw ↦ hF_inf k hw
      exact ((hdI.differentiableAt (domInf.isOpen.mem_nhds hi)).congr_of_eventuallyEq hev)
        |>.differentiableWithinAt
  obtain ⟨⟨B₀, hB₀, hbd0⟩, ⟨Binf, hBinf, hbdInf⟩, ⟨B₁, hB₁, hbd1⟩⟩ := exists_orbit_bounds D S
  let N := S.card
  let g : ℕ → ℂ → ℂ := fun k z ↦ (1 - z) ^ N * F k z
  have hg_diff : ∀ k : ℕ, DifferentiableOn ℂ (g k) ({0, 1}ᶜ : Set ℂ) := fun k ↦
    (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).pow N).mul (hF_diff k)
  have hpoly : ∀ k : ℕ, ∃ p : ℂ[X], ∀ z : ℂ, z ≠ 0 → z ≠ 1 → p.eval z = g k z := by
    intro k
    let G₁ : ℂ → ℂ := Function.update (g k) 0 (limUnder (𝓝[≠] (0 : ℂ)) (g k))
    let G₂ : ℂ → ℂ := Function.update G₁ 1 (limUnder (𝓝[≠] (1 : ℂ)) (g k))
    have hG₂_eq : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → G₂ z = g k z := fun z hz0 hz1 ↦ by
      simp [G₂, G₁, hz0, hz1]
    have hG₂_diff : Differentiable ℂ G₂ := by
      intro z
      by_cases hz0 : z = 0
      · subst hz0
        have hnhds0 : ball (0 : ℂ) (frobZeroRadius D / 2) ∈ nhds (0 : ℂ) :=
          isOpen_ball.mem_nhds (mem_ball_self (half_pos (frobZeroRadius_pos D)))
        have hball_sub : ball (0 : ℂ) (frobZeroRadius D / 2) \ {0} ⊆ ({0, 1}ᶜ : Set ℂ) := by
          intro w ⟨hwB, hw0⟩ h01
          rcases h01 with rfl | rfl
          · exact hw0 rfl
          · have hlt := mem_ball_zero_iff.mp hwB
            rw [norm_one] at hlt
            linarith [frobZeroRadius_lt_half D]
        have hbdd0 : BddAbove (norm ∘ g k '' (ball (0 : ℂ) (frobZeroRadius D / 2) \ {0})) := by
          refine ⟨2 ^ N * (1 + B₀) ^ N, ?_⟩
          rintro _ ⟨w, ⟨hwB, hw0⟩, rfl⟩
          have hw_le : ‖w‖ ≤ frobZeroRadius D / 2 := (mem_ball_zero_iff.mp hwB).le
          have hw_ne0 : w ≠ 0 := hw0
          have h1w : ‖1 - w‖ ≤ 2 := by
            calc
              ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le 1 w
              _ ≤ 1 + frobZeroRadius D / 2 := by rw [norm_one]; linarith
              _ ≤ 2 := by linarith [frobZeroRadius_lt_half D]
          have hFw : ‖F k w‖ ≤ (1 + B₀) ^ N := by
            by_cases hws : w ∈ Complex.slitPlane
            · have hwM : w ∈ domMain := domZeroLocal_subset_domMain D
                ⟨mem_ball_zero_iff.mpr (by linarith [frobZeroRadius_pos D]), hws⟩
              rw [hF_main k hwM]
              exact norm_prod_X_sub_C_coeff_le S hB₀ (fun y hy ↦ (hbd0 y hy w hw_le hw_ne0).1 hws) k
            · have hws' : -w ∈ Complex.slitPlane := neg_mem_slitPlane_of_not_mem hw_ne0 hws
              rw [hF_neg k (mem_domNeg_of_slit hws')]
              exact norm_prod_X_sub_C_coeff_le S hB₀
                (fun y hy ↦ (hbd0 y hy w hw_le hw_ne0).2 hws') k
          change ‖(1 - w) ^ N * F k w‖ ≤ _
          rw [norm_mul, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1w N) hFw (norm_nonneg _)
            (by positivity)
        have hrem0 := Complex.differentiableOn_update_limUnder_of_bddAbove
          hnhds0 ((hg_diff k).mono hball_sub) hbdd0
        have hev : G₂ =ᶠ[nhds (0 : ℂ)] G₁ := by
          filter_upwards [hnhds0] with w hw
          have hw1 : w ≠ 1 := by
            intro h1
            have hlt := mem_ball_zero_iff.mp hw
            rw [h1, norm_one] at hlt
            linarith [frobZeroRadius_lt_half D]
          simp [G₂, hw1]
        exact (hrem0.differentiableAt hnhds0).congr_of_eventuallyEq hev
      · by_cases hz1 : z = 1
        · subst hz1
          have hnhds1 : ball (1 : ℂ) (frobOneRadius D / 2) ∈ nhds (1 : ℂ) :=
            isOpen_ball.mem_nhds (mem_ball_self (half_pos (frobOneRadius_pos D)))
          have hball_sub : ball (1 : ℂ) (frobOneRadius D / 2) \ {1} ⊆ ({0, 1}ᶜ : Set ℂ) := by
            intro w ⟨hwB, hw1⟩ h01
            rcases h01 with rfl | rfl
            · have hlt : ‖(0 : ℂ) - 1‖ < frobOneRadius D / 2 := by
                simpa [Metric.mem_ball, dist_eq_norm] using hwB
              simp only [zero_sub, norm_neg, norm_one] at hlt
              linarith [frobOneRadius_lt_half D]
            · exact hw1 rfl
          have hbdd1 : BddAbove (norm ∘ g k '' (ball (1 : ℂ) (frobOneRadius D / 2) \ {1})) := by
            refine ⟨(1 + B₁) ^ N, ?_⟩
            rintro _ ⟨w, ⟨hwB, hw1⟩, rfl⟩
            have hw_le : ‖1 - w‖ ≤ frobOneRadius D / 2 := by
              rw [norm_sub_rev]
              exact (by simpa [Metric.mem_ball, dist_eq_norm] using hwB : ‖w - 1‖ < _).le
            have hw_ne1 : w ≠ 1 := hw1
            have hpos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw_ne1))
            have hle1 : ‖1 - w‖ ≤ 1 := by linarith [frobOneRadius_lt_half D]
            have hFw : ‖F k w‖ ≤ (1 + B₁ * ‖1 - w‖⁻¹) ^ N := by
              by_cases hws : 1 - w ∈ Complex.slitPlane
              · have hwM : w ∈ domMain := domOneLeft_subset_domMain D
                  ⟨by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
                      linarith [frobOneRadius_pos D], hws⟩
                rw [hF_main k hwM]
                exact norm_prod_X_sub_C_coeff_le S (by positivity)
                  (fun y hy ↦ (hbd1 y hy w hw_le hw_ne1).1 hws) k
              · have hws' : w - 1 ∈ Complex.slitPlane := by
                  have h := neg_mem_slitPlane_of_not_mem (sub_ne_zero.mpr (Ne.symm hw_ne1)) hws
                  rwa [neg_sub] at h
                rw [hF_inf k (mem_domInf_of_slit hws')]
                exact norm_prod_X_sub_C_coeff_le S (by positivity)
                  (fun y hy ↦ (hbd1 y hy w hw_le hw_ne1).2 hws') k
            change ‖(1 - w) ^ N * F k w‖ ≤ _
            rw [norm_mul, norm_pow]
            calc
              ‖1 - w‖ ^ N * ‖F k w‖
                  ≤ ‖1 - w‖ ^ N * (1 + B₁ * ‖1 - w‖⁻¹) ^ N :=
                    mul_le_mul_of_nonneg_left hFw (by positivity)
              _ = (‖1 - w‖ * (1 + B₁ * ‖1 - w‖⁻¹)) ^ N := (mul_pow _ _ _).symm
              _ = (‖1 - w‖ + B₁) ^ N := by
                    congr 1; field_simp [ne_of_gt hpos]
              _ ≤ (1 + B₁) ^ N :=
                    pow_le_pow_left₀ (by positivity) (by linarith) N
          have hrem1 := Complex.differentiableOn_update_limUnder_of_bddAbove
            hnhds1 ((hg_diff k).mono hball_sub) hbdd1
          have hev : G₂ =ᶠ[nhds (1 : ℂ)]
              Function.update (g k) 1 (limUnder (𝓝[≠] (1 : ℂ)) (g k)) := by
            filter_upwards [hnhds1] with w hw
            by_cases hw1 : w = 1
            · subst hw1; simp [G₂]
            · have hw0 : w ≠ 0 := by
                intro h0
                have hlt : ‖(0 : ℂ) - 1‖ < frobOneRadius D / 2 := by
                  simpa [h0, Metric.mem_ball, dist_eq_norm] using hw
                simp only [zero_sub, norm_neg, norm_one] at hlt
                linarith [frobOneRadius_lt_half D]
              simp [G₂, G₁, hw0, hw1]
          exact (hrem1.differentiableAt hnhds1).congr_of_eventuallyEq hev
        · have hzU : z ∈ ({0, 1}ᶜ : Set ℂ) := by
            rintro (rfl | rfl)
            · exact hz0 rfl
            · exact hz1 rfl
          have hopen : IsOpen ({0, 1}ᶜ : Set ℂ) :=
            (isClosed_singleton.union isClosed_singleton).isOpen_compl
          have hev : G₂ =ᶠ[nhds z] g k :=
            Filter.eventually_of_mem (hopen.mem_nhds hzU) fun w hw ↦
              hG₂_eq w (fun h ↦ hw (Or.inl h)) (fun h ↦ hw (Or.inr h))
          exact ((hg_diff k).differentiableAt (hopen.mem_nhds hzU)).congr_of_eventuallyEq hev
    have hbigO : G₂ =O[Bornology.cobounded ℂ] (· ^ N) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2 ^ N * (1 + Binf) ^ N, ?_⟩
      filter_upwards [eventually_cobounded_le_norm (2 * frobInfRadius D)] with z hz
      have hz_gt2 : 2 < ‖z‖ := by linarith [frobInfRadius_gt_two D]
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz_gt2; linarith
      rw [hG₂_eq z hz0 hz1]
      have h1z : ‖1 - z‖ ≤ 2 * ‖z‖ := by
        calc
          ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
          _ = 1 + ‖z‖ := by rw [norm_one]
          _ ≤ 2 * ‖z‖ := by linarith
      have hFz : ‖F k z‖ ≤ (1 + Binf) ^ N := by
        by_cases hzs : z ∈ Complex.slitPlane
        · have hzI : z ∈ domInf := domInfSlit_subset_domInf D
            ⟨show frobInfRadius D < ‖z‖ by linarith [frobInfRadius_pos D], hzs⟩
          rw [hF_inf k hzI]
          exact norm_prod_X_sub_C_coeff_le S hBinf (fun y hy ↦ (hbdInf y hy z hz).1 hzs) k
        · have hzs' : -z ∈ Complex.slitPlane := neg_mem_slitPlane_of_not_mem hz0 hzs
          rw [hF_neg k (mem_domNeg_of_slit hzs')]
          exact norm_prod_X_sub_C_coeff_le S hBinf (fun y hy ↦ (hbdInf y hy z hz).2 hzs') k
      change ‖(1 - z) ^ N * F k z‖ ≤ _
      rw [norm_mul, norm_pow, norm_pow]
      calc
        ‖1 - z‖ ^ N * ‖F k z‖
            ≤ (2 * ‖z‖) ^ N * (1 + Binf) ^ N :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1z N) hFz (norm_nonneg _)
                (by positivity)
        _ = 2 ^ N * (1 + Binf) ^ N * ‖z‖ ^ N := by rw [mul_pow]; ring
    obtain ⟨p, _, hp⟩ := hG₂_diff.exists_eq_polynomial_eval_of_isBigO_pow hbigO
    exact ⟨p, fun z hz0 hz1 ↦ by rw [← congrFun hp z, hG₂_eq z hz0 hz1]⟩
  choose P hP using hpoly
  refine ⟨N, fun k ↦ P k.1, ?_, ?_⟩
  · intro hzero
    dsimp only at hzero
    have h2 := hP N 2 (by norm_num) (by norm_num)
    rw [hzero, Polynomial.eval_zero] at h2
    have hFN : F N 2 = 1 := by
      rw [hF_inf N two_mem_domInf]
      exact prod_X_sub_C_coeff_card S _
    have hval : (0 : ℂ) = (-1 : ℂ) ^ N := by
      simpa [g, hFN, show (1 : ℂ) - 2 = -1 by norm_num] using h2
    exact pow_ne_zero N (by norm_num : (-1 : ℂ) ≠ 0) hval.symm
  · intro z hz
    have hzM : z ∈ domMain := domZeroLocal_subset_domMain D hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz.2
    have hz1 : z ≠ 1 := fun h1 ↦ by
      have hlt := mem_ball_zero_iff.mp hz.1
      rw [h1, norm_one] at hlt
      linarith [frobZeroRadius_lt_half D]
    let Qz : ℂ[X] := ∏ y ∈ S, (Polynomial.X - Polynomial.C (y.toScalar D.hm z))
    have hQ_eval : Qz.eval ((hypergeomSol D).toScalar D.hm z) = 0 := by
      dsimp only [Qz]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hf₀_mem (by simp)
    have hQ_deg : Qz.natDegree = N := prod_X_sub_C_natDegree S _
    have hsum_eval : ∑ k : Fin (N + 1), (P k.1).eval z * ((hypergeomSol D).toScalar D.hm z) ^ k.1 =
        (1 - z) ^ N * Qz.eval ((hypergeomSol D).toScalar D.hm z) := by
      rw [Polynomial.eval_eq_sum_range, hQ_deg, Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ (P k).eval z * ((hypergeomSol D).toScalar D.hm z) ^ k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hP k z hz0 hz1]
      dsimp only [g]
      rw [hF_main k hzM]
      dsimp only [cMain, Qz]
      ring
    rw [hsum_eval, hQ_eval, mul_zero]

end OrbitAndPolynomials

section PowerSeriesDescent

/-! ### Formal power-series Cauchy product and descent from `ℂ[X][Y]` to `ℚ[X][Y]` -/

private lemma HasRadius.mul_powerSeries {a b : ℕ → ℂ} {R : ℝ}
    (ha : HasRadius a R) (hb : HasRadius b R) :
    HasRadius (fun n ↦ PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b)) R ∧
    ∀ z : ℂ, ‖z‖ < R →
      ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) * z ^ n =
        (∑' n : ℕ, a n * z ^ n) * (∑' n : ℕ, b n * z ^ n) := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) =
      ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := fun n ↦ by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun kl _ ↦ by simp
  refine ⟨?_, ?_⟩
  · intro r hr hrR
    have hfa : Summable (fun n : ℕ ↦ ‖a n * (r : ℂ) ^ n‖) := by
      refine (ha r hr hrR).congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
    have hfb : Summable (fun n : ℕ ↦ ‖b n * (r : ℂ) ^ n‖) := by
      refine (hb r hr hrR).congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
    have hanti := summable_norm_sum_mul_antidiagonal_of_summable_norm hfa hfb
    refine hanti.congr fun n ↦ ?_
    dsimp only
    rw [hcoeff n]
    have h1 : (∑ kl ∈ Finset.antidiagonal n, a kl.1 * (r : ℂ) ^ kl.1 * (b kl.2 * (r : ℂ) ^ kl.2)) =
        (∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2) * (r : ℂ) ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
      rw [← hadd, pow_add]; ring
    rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  · intro z hz
    have hfa : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
      refine (ha ‖z‖ (norm_nonneg z) hz).congr fun n ↦ ?_
      rw [norm_mul, norm_pow]
    have hfb : Summable (fun n : ℕ ↦ ‖b n * z ^ n‖) := by
      refine (hb ‖z‖ (norm_nonneg z) hz).congr fun n ↦ ?_
      rw [norm_mul, norm_pow]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfa hfb]
    refine tsum_congr fun n ↦ ?_
    rw [hcoeff n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [← hadd, pow_add]; ring

private lemma HasRadius.pow_powerSeries {a : ℕ → ℂ} {R : ℝ} (ha : HasRadius a R) :
    ∀ k : ℕ,
      HasRadius (fun n ↦ PowerSeries.coeff n ((PowerSeries.mk a) ^ k)) R ∧
      ∀ z : ℂ, ‖z‖ < R →
        ∑' n : ℕ, PowerSeries.coeff n ((PowerSeries.mk a) ^ k) * z ^ n =
          (∑' n : ℕ, a n * z ^ n) ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro r _ _
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [PowerSeries.coeff_one, hn0]
    · intro z _
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [PowerSeries.coeff_one, hn]
  | succ k ih =>
    rw [pow_succ]
    have hmk : (PowerSeries.mk a) ^ k =
        PowerSeries.mk (fun n ↦ PowerSeries.coeff n ((PowerSeries.mk a) ^ k)) := by
      ext n; simp
    rw [hmk]
    have hmul := ih.1.mul_powerSeries ha
    refine ⟨hmul.1, fun z hz ↦ ?_⟩
    rw [hmul.2 z hz, ih.2 z hz, pow_succ]

private lemma HasRadius.poly_coeff (p : ℂ[X]) (R : ℝ) :
    HasRadius (fun n ↦ PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ p)) R ∧
    ∀ z : ℂ, ∑' n : ℕ, PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ p) * z ^ n = p.eval z := by
  have hcoe : ∀ n : ℕ, PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ p) = p.coeff n := fun n ↦ by
    change PowerSeries.coeff n (p : ℂ⟦X⟧) = p.coeff n
    exact Polynomial.coeff_coe p n
  refine ⟨?_, ?_⟩
  · intro r _ _
    refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun n hn ↦ ?_
    have hgt : p.natDegree < n := by
      simp only [Finset.mem_range, not_lt] at hn; omega
    dsimp only
    rw [hcoe n, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, norm_zero, zero_mul]
  · intro z
    rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
    · rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [hcoe n]
    · intro n hn
      have hgt : p.natDegree < n := by
        simp only [Finset.mem_range, not_lt] at hn; omega
      rw [hcoe n, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

private lemma HasRadius.poly_mul_pow {a : ℕ → ℂ} {R : ℝ} (ha : HasRadius a R)
    (p : ℂ[X]) (k : ℕ) :
    HasRadius (fun n ↦ PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ p * (PowerSeries.mk a) ^ k)) R ∧
    ∀ z : ℂ, ‖z‖ < R →
      ∑' n : ℕ, PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ p * (PowerSeries.mk a) ^ k) * z ^ n =
        p.eval z * (∑' n : ℕ, a n * z ^ n) ^ k := by
  have hp := HasRadius.poly_coeff p R
  have hk := ha.pow_powerSeries k
  have hmk1 : algebraMap ℂ[X] ℂ⟦X⟧ p =
      PowerSeries.mk (fun n ↦ PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ p)) := by ext n; simp
  have hmk2 : (PowerSeries.mk a) ^ k =
      PowerSeries.mk (fun n ↦ PowerSeries.coeff n ((PowerSeries.mk a) ^ k)) := by ext n; simp
  rw [hmk1, hmk2]
  have hmul := hp.1.mul_powerSeries hk.1
  refine ⟨hmul.1, fun z hz ↦ ?_⟩
  rw [hmul.2 z hz, hp.2 z, hk.2 z hz]

/-- Apply a `ℚ`-linear functional `ψ : ℂ →ₗ[ℚ] ℚ` coefficientwise to a polynomial `p : ℂ[X]`. -/
private noncomputable def mapPolyRat (ψ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (ψ (p.coeff j))

private lemma coeff_mapPolyRat (ψ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) (j : ℕ) :
    (mapPolyRat ψ p).coeff j = ψ (p.coeff j) := by
  dsimp only [mapPolyRat]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hj : j < p.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero]
    · have hgt : p.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    · intro i hi
      have hne : i ≠ j := by
        have := Finset.mem_range.mp hi; omega
      simp [Polynomial.coeff_monomial, hne]

private lemma coeff_poly_mul_map_rat (ψ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) (g : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (algebraMap ℚ[X] ℚ⟦X⟧ (mapPolyRat ψ p) * g) =
      ψ (PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ p * g.map (algebraMap ℚ ℂ))) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  have h1 : PowerSeries.coeff kl.1 (algebraMap ℚ[X] ℚ⟦X⟧ (mapPolyRat ψ p)) =
      ψ (p.coeff kl.1) := by
    change PowerSeries.coeff kl.1 (mapPolyRat ψ p : ℚ⟦X⟧) = _
    rw [Polynomial.coeff_coe, coeff_mapPolyRat]
  have h2 : PowerSeries.coeff kl.1 (algebraMap ℂ[X] ℂ⟦X⟧ p) = p.coeff kl.1 := by
    change PowerSeries.coeff kl.1 (p : ℂ⟦X⟧) = _
    exact Polynomial.coeff_coe p kl.1
  have h3 : PowerSeries.coeff kl.2 (g.map (algebraMap ℚ ℂ)) =
      (algebraMap ℚ ℂ) (PowerSeries.coeff kl.2 g) :=
    PowerSeries.coeff_map (algebraMap ℚ ℂ) kl.2 g
  rw [h1, h2, h3]
  have hsmul : p.coeff kl.1 * (algebraMap ℚ ℂ) (PowerSeries.coeff kl.2 g) =
      (PowerSeries.coeff kl.2 g) • p.coeff kl.1 := by
    rw [Algebra.smul_def, mul_comm]
  rw [hsmul, ψ.map_smul, smul_eq_mul, mul_comm]

/-- **Main algebraicity theorem**: for every interlacing parameter datum `D`, the formal
generalized hypergeometric series `hypergeomSeries D.α D.β ∈ ℚ⟦X⟧` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_hypergeomSeries (D : InterlacingPair) :
    IsAlgebraic ℚ[X] (hypergeomSeries D.α D.β) := by
  obtain ⟨N, P, hPN, hP_vanish⟩ := exists_complex_annihilator_analytic D
  let a : ℕ → ℂ := fun n ↦ (hypergeomCoeff D.α D.β n : ℂ)
  have ha_rad : HasRadius a (frobZeroRadius D) := by
    have h := frobZeroCoeff_hasRadius D ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩
    have ha_eq : a = frobZeroCoeff D ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩ :=
      funext fun n ↦ (frobZeroCoeff_last_eq D n).symm
    rwa [ha_eq]
  let fC : ℂ⟦X⟧ := (hypergeomSeries D.α D.β).map (algebraMap ℚ ℂ)
  have hfC_mk : fC = PowerSeries.mk a := by
    ext n; simp [fC, a, PowerSeries.coeff_map]
  let S_C : ℂ⟦X⟧ := ∑ k : Fin (N + 1), algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1
  have hSC_rad : HasRadius (fun n ↦ PowerSeries.coeff n S_C) (frobZeroRadius D) ∧
      ∀ z : ℂ, ‖z‖ < frobZeroRadius D →
        ∑' n : ℕ, PowerSeries.coeff n S_C * z ^ n =
          ∑ k : Fin (N + 1), (P k).eval z * (∑' n : ℕ, a n * z ^ n) ^ k.1 := by
    have hterm : ∀ k : Fin (N + 1),
        HasRadius (fun n ↦ PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1))
          (frobZeroRadius D) ∧
        ∀ z : ℂ, ‖z‖ < frobZeroRadius D →
          ∑' n : ℕ, PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1) * z ^ n =
            (P k).eval z * (∑' n : ℕ, a n * z ^ n) ^ k.1 := fun k ↦ by
      rw [hfC_mk]
      exact ha_rad.poly_mul_pow (P k) k.1
    refine ⟨?_, ?_⟩
    · intro r hr hrR
      have hsum : Summable (fun n : ℕ ↦ ∑ k : Fin (N + 1),
          ‖PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1)‖ * r ^ n) :=
        summable_sum (s := Finset.univ) fun k _ ↦ (hterm k).1 r hr hrR
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
      have hc : PowerSeries.coeff n S_C =
          ∑ k : Fin (N + 1), PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1) := by
        simp [S_C, map_sum]
      dsimp only
      rw [hc]
      calc
        ‖∑ k : Fin (N + 1), PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1)‖ * r ^ n
            ≤ (∑ k : Fin (N + 1),
                ‖PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1)‖) * r ^ n :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
        _ = ∑ k : Fin (N + 1),
              ‖PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1)‖ * r ^ n :=
            Finset.sum_mul _ _ _
    · intro z hz
      have hsum_k : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))),
          Summable (fun n : ℕ ↦
            PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1) * z ^ n) := fun k _ ↦
        (hterm k).1.summable_apply hz
      have h1 : (∑' n : ℕ, PowerSeries.coeff n S_C * z ^ n) =
          ∑' n : ℕ, ∑ k : Fin (N + 1),
            PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1) * z ^ n :=
        tsum_congr fun n ↦ by simp [S_C, map_sum, Finset.sum_mul]
      rw [h1, Summable.tsum_finsetSum hsum_k]
      exact Finset.sum_congr rfl fun k _ ↦ (hterm k).2 z hz
  have hSC_zero_ball : ∀ z ∈ ball (0 : ℂ) (frobZeroRadius D),
      ∑' n : ℕ, PowerSeries.coeff n S_C * z ^ n = 0 := by
    have han : AnalyticOnNhd ℂ (fun z ↦ ∑' n : ℕ, PowerSeries.coeff n S_C * z ^ n)
        (ball 0 (frobZeroRadius D)) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hSC_rad.1.differentiableOn
    let z₀ : ℂ := ((frobZeroRadius D / 2 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ ball (0 : ℂ) (frobZeroRadius D) := by
      rw [mem_ball_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [frobZeroRadius_pos D])]
      linarith [frobZeroRadius_pos D]
    have hev : (fun z ↦ ∑' n : ℕ, PowerSeries.coeff n S_C * z ^ n) =ᶠ[nhds z₀] 0 := by
      have hopen : IsOpen (ball (0 : ℂ) (frobZeroRadius D) ∩ Complex.slitPlane) :=
        isOpen_ball.inter Complex.isOpen_slitPlane
      have hz₀_mem : z₀ ∈ ball (0 : ℂ) (frobZeroRadius D) ∩ Complex.slitPlane :=
        ⟨hz₀, Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z₀, frobZeroRadius_pos D]))⟩
      filter_upwards [hopen.mem_nhds hz₀_mem] with w hw
      rw [hSC_rad.2 w (mem_ball_zero_iff.mp hw.1)]
      have hsol := hP_vanish w hw
      simp_rw [hypergeomSol_toScalar D hw.1 hw.2] at hsol
      exact hsol
    exact fun z hz ↦ han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) (frobZeroRadius D)).isPreconnected hz₀ hev hz
  have hSC_coeff_zero : ∀ n : ℕ, PowerSeries.coeff n S_C = 0 := by
    intro n
    have hiter := hSC_rad.1.iteratedDeriv_zero (frobZeroRadius_pos D) n
    have hev : (fun z ↦ ∑' m : ℕ, PowerSeries.coeff m S_C * z ^ m) =ᶠ[nhds (0 : ℂ)] 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (frobZeroRadius_pos D)))
        hSC_zero_ball
    have hd0 : iteratedDeriv n (fun z ↦ ∑' m : ℕ, PowerSeries.coeff m S_C * z ^ m) 0 = 0 := by
      rw [(hev.iteratedDeriv n).eq_of_nhds, iteratedDeriv_const_zero]
    rw [hd0] at hiter
    exact (mul_eq_zero.mp hiter.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  -- Descent from `ℂ[X][Y]` to `ℚ[X][Y]` via a `ℚ`-linear functional `ψ : ℂ →ₗ[ℚ] ℚ`
  have hex_j : ∃ j : ℕ, (P ⟨N, Nat.lt_succ_self N⟩).coeff j ≠ 0 := by
    by_contra h
    apply hPN
    ext j
    by_contra hne
    exact h ⟨j, hne⟩
  obtain ⟨j₀, hj₀⟩ := hex_j
  let c₀ : ℂ := (P ⟨N, Nat.lt_succ_self N⟩).coeff j₀
  have hψ : ∃ ψ : ℂ →ₗ[ℚ] ℚ, ψ c₀ = 1 := by
    let b := Module.Basis.ofVectorSpace ℚ ℂ
    have hne : b.repr c₀ ≠ 0 := fun h ↦ hj₀ (b.repr.injective (by simpa using h))
    have hex_i : ∃ i, b.repr c₀ i ≠ 0 := by
      by_contra h
      apply hne
      ext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hex_i
    refine ⟨(b.repr c₀ i₀)⁻¹ • b.coord i₀, ?_⟩
    simp [inv_mul_cancel₀ hi₀]
  obtain ⟨ψ, hψ_c₀⟩ := hψ
  let Q : (ℚ[X])[X] := ∑ k : Fin (N + 1), Polynomial.monomial k.1 (mapPolyRat ψ (P k))
  refine ⟨Q, ?_, ?_⟩
  · intro hQ0
    have hcoeffN : Q.coeff N = mapPolyRat ψ (P ⟨N, Nat.lt_succ_self N⟩) := by
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single ⟨N, Nat.lt_succ_self N⟩]
      · simp
      · intro k _ hk
        have hne : k.1 ≠ N := fun h ↦ hk (Fin.ext h)
        simp [Polynomial.coeff_monomial, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hj : (Q.coeff N).coeff j₀ = 1 := by
      rw [hcoeffN, coeff_mapPolyRat]
      exact hψ_c₀
    rw [hQ0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hj
    exact zero_ne_one hj
  · ext n
    rw [map_zero]
    have haeval : Polynomial.aeval (hypergeomSeries D.α D.β) Q =
        ∑ k : Fin (N + 1),
          algebraMap ℚ[X] ℚ⟦X⟧ (mapPolyRat ψ (P k)) * (hypergeomSeries D.α D.β) ^ k.1 := by
      dsimp only [Q]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Polynomial.aeval_monomial _
    rw [haeval, map_sum]
    have hsum_eq : ∑ k : Fin (N + 1),
          PowerSeries.coeff n (algebraMap ℚ[X] ℚ⟦X⟧ (mapPolyRat ψ (P k)) *
            (hypergeomSeries D.α D.β) ^ k.1) =
        ψ (PowerSeries.coeff n S_C) := by
      have hSC_n : PowerSeries.coeff n S_C =
          ∑ k : Fin (N + 1), PowerSeries.coeff n (algebraMap ℂ[X] ℂ⟦X⟧ (P k) * fC ^ k.1) := by
        simp [S_C, map_sum]
      rw [hSC_n, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : fC ^ k.1 = ((hypergeomSeries D.α D.β) ^ k.1).map (algebraMap ℚ ℂ) := by
        simp [fC, map_pow]
      rw [hpow]
      exact coeff_poly_mul_map_rat ψ (P k) ((hypergeomSeries D.α D.β) ^ k.1) n
    rw [hsum_eq, hSC_coeff_zero n, map_zero]

end PowerSeriesDescent

end PaperLib.Hypergeometric
