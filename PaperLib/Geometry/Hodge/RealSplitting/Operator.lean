/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Hodge.Mixed.Bigrading

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Deligne's Real-Splitting Operator and Nilpotent Logarithm Calculus

This module constructs the canonical direct-sum projections `deligneProj`, the swapped
conjugation involution `swappedConj`, the unipotent discrepancy operator
`realSplittingUnipotent = latticeConj ∘ swappedConj`, its nilpotent logarithm
`realSplittingLog = log u`, the one-parameter exponential flow `realSplittingFlow t = exp(t δ)`,
and Deligne's real-splitting automorphism `realSplittingMod = exp(δ / 2)` for an arbitrary mixed
Hodge structure (without any finite-dimensionality hypothesis).

The nilpotent exponential and logarithm identities are proved algebraically via truncated
polynomials in `ℚ[X]` modulo `X^K`, avoiding formal power-series convergence or combinatorial
expansions.

## Main declarations

- `TauCeti.Hodge.MixedHodgeStructure.deligneEquiv`,
  `TauCeti.Hodge.MixedHodgeStructure.deligneProj`: canonical direct-sum equivalence and bidegree
  projections for Deligne's bigrading.
- `TauCeti.Hodge.MixedHodgeStructure.swappedConj`,
  `TauCeti.Hodge.MixedHodgeStructure.realSplittingUnipotent`: the swapped conjugate-linear
  involution `c₀` and the unipotent automorphism `u = c ∘ c₀`.
- `TauCeti.Hodge.MixedHodgeStructure.realSplittingLog`,
  `TauCeti.Hodge.MixedHodgeStructure.realSplittingFlow`,
  `TauCeti.Hodge.MixedHodgeStructure.realSplittingMod`: the nilpotent logarithm `δ = log u`, the
  one-parameter flow `exp(t δ)`, and Deligne's real-splitting automorphism `g = exp(δ / 2)`.
-/

public section

namespace TauCeti.Hodge

open scoped DirectSum Polynomial

universe u v w

/-! ### 1. Truncated polynomial exponential and logarithm calculus for nilpotent endomorphisms -/

section NilpotentExpLog

open Polynomial

private noncomputable def truncExpPoly (K : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range K, C ((m.factorial : ℚ)⁻¹) * X ^ m

private noncomputable def truncLogPoly (K : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (K - 1), C (((-1 : ℚ) ^ j) / ((j + 1 : ℕ) : ℚ)) * X ^ (j + 1)

private theorem truncExpPoly_coeff (K n : ℕ) :
    (truncExpPoly K).coeff n = if n < K then (n.factorial : ℚ)⁻¹ else 0 := by
  simp only [truncExpPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range K) n]
  simp

private theorem truncExpPoly_coeff_zero {K : ℕ} (hK : 1 ≤ K) :
    (truncExpPoly K).coeff 0 = 1 := by
  rw [truncExpPoly_coeff, ite_eq_left (by omega)]
  simp

private theorem truncLogPoly_coeff_zero (K : ℕ) : (truncLogPoly K).coeff 0 = 0 := by
  simp [truncLogPoly]

private theorem X_dvd_truncLogPoly (K : ℕ) : X ∣ truncLogPoly K :=
  X_dvd_iff.2 (truncLogPoly_coeff_zero K)

private theorem X_dvd_truncExpPoly_sub_one {K : ℕ} (hK : 1 ≤ K) :
    X ∣ truncExpPoly K - 1 := by
  rw [X_dvd_iff, coeff_sub, truncExpPoly_coeff_zero hK, AddMonoidAlgebra.coeff_one_zero, sub_self]

private theorem derivative_truncExpPoly {K : ℕ} (hK : 1 ≤ K) :
    derivative (truncExpPoly K) = truncExpPoly (K - 1) := by
  ext n
  rw [coeff_derivative, truncExpPoly_coeff, truncExpPoly_coeff]
  by_cases hn : n < K - 1
  · have hn' : n + 1 < K := by omega
    rw [ite_eq_left hn', ite_eq_left hn, Nat.factorial_succ]
    push_cast
    have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · have hn' : ¬ n + 1 < K := by omega
    rw [ite_eq_right hn', ite_eq_right hn, zero_mul]

private theorem X_pow_dvd_truncExpPoly_sub_derivative {K : ℕ} (hK : 1 ≤ K) :
    X ^ (K - 1) ∣ truncExpPoly K - derivative (truncExpPoly K) := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, derivative_truncExpPoly hK, truncExpPoly_coeff, truncExpPoly_coeff,
    ite_eq_left (by omega), ite_eq_left hd, sub_self]

private theorem derivative_truncLogPoly (K : ℕ) :
    derivative (truncLogPoly K) = ∑ j ∈ Finset.range (K - 1), (-X) ^ j := by
  unfold truncLogPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [derivative_C_mul_X_pow]
  have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hj, Nat.add_sub_cancel, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]

private theorem one_add_X_mul_derivative_truncLogPoly (K : ℕ) :
    (1 + X) * derivative (truncLogPoly K) = 1 - (-X) ^ (K - 1) := by
  rw [derivative_truncLogPoly]
  have hgeom : (-X - 1 : ℚ[X]) * ∑ j ∈ Finset.range (K - 1), (-X : ℚ[X]) ^ j =
      (-X : ℚ[X]) ^ (K - 1) - 1 :=
    mul_geom_sum (-X : ℚ[X]) (K - 1)
  calc
    (1 + X : ℚ[X]) * ∑ j ∈ Finset.range (K - 1), (-X : ℚ[X]) ^ j
        = -((-X - 1 : ℚ[X]) * ∑ j ∈ Finset.range (K - 1), (-X : ℚ[X]) ^ j) := by ring
    _ = -((-X : ℚ[X]) ^ (K - 1) - 1) := by rw [hgeom]
    _ = 1 - (-X : ℚ[X]) ^ (K - 1) := by ring

private theorem X_pow_dvd_comp_of_X_dvd {m : ℕ} {P Q : ℚ[X]}
    (hQ : X ^ m ∣ Q) (hP : X ∣ P) : X ^ m ∣ Q.comp P := by
  rcases hQ with ⟨R, rfl⟩
  rw [mul_comp, pow_comp, X_comp]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hP m) _

private theorem X_pow_dvd_sub_of_derivative {K : ℕ} (hK : 1 ≤ K) {P Q : ℚ[X]}
    (h0 : P.coeff 0 = Q.coeff 0) (hd : X ^ (K - 1) ∣ derivative P - derivative Q) :
    X ^ K ∣ P - Q := by
  rw [X_pow_dvd_iff] at hd ⊢
  intro n hn
  cases n with
  | zero => simp [h0]
  | succ k =>
    have hk := hd k (by omega)
    rw [coeff_sub, coeff_derivative, coeff_derivative] at hk
    have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [coeff_sub]
    have : (P.coeff (k + 1) - Q.coeff (k + 1)) * ((k + 1 : ℕ) : ℚ) = 0 := by
      push_cast at hk ⊢; linarith
    exact (mul_eq_zero.1 this).resolve_right hpos

private theorem X_pow_dvd_truncExpPoly_comp_truncLogPoly {K : ℕ} (hK : 1 ≤ K) :
    X ^ K ∣ (truncExpPoly K).comp (truncLogPoly K) - (1 + X) := by
  set E := truncExpPoly K
  set L := truncLogPoly K
  set F := E.comp L
  have hL0 : L.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero]; exact truncLogPoly_coeff_zero K
  have hF0 : F.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_comp, hL0, ← coeff_zero_eq_eval_zero,
      truncExpPoly_coeff_zero hK]
  have h1 : X ^ (K - 1) ∣ F - (derivative E).comp L := by
    rw [show F - (derivative E).comp L = (E - derivative E).comp L by rw [sub_comp]]
    exact X_pow_dvd_comp_of_X_dvd (X_pow_dvd_truncExpPoly_sub_derivative hK) (X_dvd_truncLogPoly K)
  have h2 : X ^ (K - 1) ∣ (1 + X) * derivative L - 1 := by
    rw [one_add_X_mul_derivative_truncLogPoly]
    have : 1 - (-X) ^ (K - 1) - 1 = -((-1 : ℚ[X]) ^ (K - 1) * X ^ (K - 1)) := by
      rw [neg_pow, mul_comm]; ring
    rw [this]
    exact dvd_neg.2 (dvd_mul_left _ _)
  have hdiff : X ^ (K - 1) ∣ (1 + X) * derivative F - F := by
    have heq : (1 + X) * derivative F - F =
        -((1 + X) * derivative L) * (F - (derivative E).comp L) +
          F * ((1 + X) * derivative L - 1) := by
      rw [derivative_comp]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  rw [X_pow_dvd_iff] at hdiff ⊢
  intro n hn
  induction n with
  | zero => simp [hF0]
  | succ k ih =>
    have hdk := hdiff k (by omega)
    rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_derivative] at hdk
    cases k with
    | zero =>
      simp only [coeff_X_mul_zero, add_zero, Nat.cast_zero, zero_add, mul_one, hF0] at hdk
      rw [coeff_sub, coeff_add, coeff_one, coeff_X]
      simp [sub_eq_zero.1 hdk]
    | succ m =>
      rw [coeff_X_mul, coeff_derivative] at hdk
      have hm1 : F.coeff (m + 1) = (1 + X).coeff (m + 1) := by
        have hprev := ih (by omega)
        rw [coeff_sub] at hprev
        exact sub_eq_zero.1 hprev
      have hvan : F.coeff (m + 2) = 0 := by
        cases m with
        | zero =>
          simp only [zero_add, coeff_add, coeff_one, coeff_X, one_ne_zero, ↓reduceIte] at hm1
          have : F.coeff 2 * 2 = 0 := by
            push_cast at hdk; linarith
          exact (mul_eq_zero.1 this).resolve_right (by norm_num)
        | succ m' =>
          have hm1' : F.coeff (m' + 2) = 0 := by
            rw [hm1, coeff_add, coeff_one, coeff_X]; simp
          rw [hm1', zero_mul, add_zero, sub_zero] at hdk
          have hpos' : ((m' + 3 : ℕ) : ℚ) ≠ 0 := by positivity
          have : F.coeff (m' + 3) * ((m' + 3 : ℕ) : ℚ) = 0 := by
            push_cast at hdk ⊢; linarith
          exact (mul_eq_zero.1 this).resolve_right hpos'
      rw [coeff_sub, hvan, coeff_add, coeff_one, coeff_X]
      simp

private theorem X_pow_dvd_truncLogPoly_comp_truncExpPoly_sub_one {K : ℕ} (hK : 1 ≤ K) :
    X ^ K ∣ (truncLogPoly K).comp (truncExpPoly K - 1) - X := by
  set E := truncExpPoly K
  set L := truncLogPoly K
  set H := L.comp (E - 1)
  have hE1 : X ∣ E - 1 := X_dvd_truncExpPoly_sub_one hK
  have hH0 : H.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_sub, ← coeff_zero_eq_eval_zero,
      truncExpPoly_coeff_zero hK, eval_one, sub_self, ← coeff_zero_eq_eval_zero,
      truncLogPoly_coeff_zero K]
  refine X_pow_dvd_sub_of_derivative hK (by simp [hH0]) ?_
  rw [derivative_X]
  have h1 : derivative H = (derivative L).comp (E - 1) * derivative E := by
    rw [derivative_comp, derivative_sub, derivative_one, sub_zero, mul_comm]
  have h2 : E * (derivative L).comp (E - 1) = 1 - (-(E - 1)) ^ (K - 1) := by
    have hcomp := congrArg (fun p : ℚ[X] ↦ p.comp (E - 1))
      (one_add_X_mul_derivative_truncLogPoly K)
    have h1e : (1 + X).comp (E - 1) = E := by simp [add_comp]
    rw [mul_comp, h1e, sub_comp, one_comp, pow_comp, neg_comp, X_comp] at hcomp
    exact hcomp
  have h3 : X ^ (K - 1) ∣ (-(E - 1)) ^ (K - 1) := by
    rw [neg_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hE1 (K - 1)) _
  have h4 : derivative H - 1 =
      -((derivative L).comp (E - 1)) * (E - derivative E) - (-(E - 1)) ^ (K - 1) := by
    rw [h1]
    have h2' : (derivative L).comp (E - 1) * E = 1 - (-(E - 1)) ^ (K - 1) := by
      rw [mul_comm]; exact h2
    calc
      (derivative L).comp (E - 1) * derivative E - 1
          = (derivative L).comp (E - 1) * E - 1 -
              (derivative L).comp (E - 1) * (E - derivative E) := by ring
      _ = -((derivative L).comp (E - 1)) * (E - derivative E) - (-(E - 1)) ^ (K - 1) := by
            rw [h2']; ring
  rw [h4]
  exact dvd_sub (dvd_mul_of_dvd_right (X_pow_dvd_truncExpPoly_sub_derivative hK) _) h3

private noncomputable def nilpExp {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K : ℕ) (a : Module.End ℂ W) : Module.End ℂ W :=
  ∑ m ∈ Finset.range K, ((m.factorial : ℂ)⁻¹) • a ^ m

private noncomputable def nilpLog {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K : ℕ) (a : Module.End ℂ W) : Module.End ℂ W :=
  ∑ j ∈ Finset.range (K - 1), (((-1 : ℂ) ^ j) / ((j + 1 : ℕ) : ℂ)) • a ^ (j + 1)

private theorem nilpExp_eq_aeval {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K : ℕ) (a : Module.End ℂ W) :
    nilpExp K a = aeval a ((truncExpPoly K).map (algebraMap ℚ ℂ)) := by
  simp only [nilpExp, truncExpPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul, aeval_C, map_pow, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1; simp

private theorem nilpLog_eq_aeval {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K : ℕ) (a : Module.End ℂ W) :
    nilpLog K a = aeval a ((truncLogPoly K).map (algebraMap ℚ ℂ)) := by
  simp only [nilpLog, truncLogPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul, aeval_C, map_pow, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; simp

private theorem aeval_map_eq_zero_of_X_pow_dvd {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K : ℕ} {a : Module.End ℂ W} (ha : a ^ K = 0) {P : ℚ[X]} (hP : X ^ K ∣ P) :
    aeval a (P.map (algebraMap ℚ ℂ)) = 0 := by
  rcases hP with ⟨R, rfl⟩
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, aeval_X, ha,
    zero_mul]

private theorem nilpExp_congr_order {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K₁ K₂ : ℕ} {a : Module.End ℂ W} (h₁ : a ^ K₁ = 0) (h₂ : a ^ K₂ = 0) :
    nilpExp K₁ a = nilpExp K₂ a := by
  have hle : ∀ {M N : ℕ}, M ≤ N → a ^ M = 0 → nilpExp M a = nilpExp N a := by
    intro M N hMN hM
    refine Finset.sum_subset (Finset.range_mono hMN) fun m _ hm ↦ ?_
    have hMm : M ≤ m := Nat.not_lt.1 (by simpa using hm)
    rw [← Nat.add_sub_of_le hMm, pow_add, hM, zero_mul, smul_zero]
  rcases le_total K₁ K₂ with h | h
  · exact hle h h₁
  · exact (hle h h₂).symm

private theorem nilpLog_congr_order {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K₁ K₂ : ℕ} {a : Module.End ℂ W} (h₁ : a ^ K₁ = 0) (h₂ : a ^ K₂ = 0) :
    nilpLog K₁ a = nilpLog K₂ a := by
  have hle : ∀ {M N : ℕ}, M ≤ N → a ^ M = 0 → nilpLog M a = nilpLog N a := by
    intro M N hMN hM
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hMN 1)) fun j _ hj ↦ ?_
    have hnot : ¬ j < M - 1 := by simpa using hj
    have hMj : M ≤ j + 1 := by omega
    rw [← Nat.add_sub_of_le hMj, pow_add, hM, zero_mul, smul_zero]
  rcases le_total K₁ K₂ with h | h
  · exact hle h h₁
  · exact (hle h h₂).symm

private theorem nilpLog_pow_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K : ℕ} {a : Module.End ℂ W} (ha : a ^ K = 0) : (nilpLog K a) ^ K = 0 := by
  rw [nilpLog_eq_aeval, ← map_pow, ← Polynomial.map_pow]
  exact aeval_map_eq_zero_of_X_pow_dvd ha (pow_dvd_pow_of_dvd (X_dvd_truncLogPoly K) K)

private theorem nilpExp_nilpLog {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K : ℕ} (hK : 1 ≤ K) {a : Module.End ℂ W} (ha : a ^ K = 0) :
    nilpExp K (nilpLog K a) = 1 + a := by
  rw [nilpExp_eq_aeval, nilpLog_eq_aeval, ← aeval_comp, ← Polynomial.map_comp]
  have h0 := aeval_map_eq_zero_of_X_pow_dvd ha (X_pow_dvd_truncExpPoly_comp_truncLogPoly hK)
  rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, map_sub,
    map_add, map_one, aeval_X, sub_eq_zero] at h0
  exact h0

private theorem nilpLog_nilpExp_sub_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K : ℕ} (hK : 1 ≤ K) {a : Module.End ℂ W} (ha : a ^ K = 0) :
    nilpLog K (nilpExp K a - 1) = a := by
  rw [nilpLog_eq_aeval, nilpExp_eq_aeval]
  have h1 : aeval a ((truncExpPoly K).map (algebraMap ℚ ℂ)) - 1 =
      aeval a ((truncExpPoly K - 1).map (algebraMap ℚ ℂ)) := by simp
  rw [h1, ← aeval_comp, ← Polynomial.map_comp]
  have h0 := aeval_map_eq_zero_of_X_pow_dvd ha
    (X_pow_dvd_truncLogPoly_comp_truncExpPoly_sub_one hK)
  rw [Polynomial.map_sub, Polynomial.map_X, map_sub, aeval_X, sub_eq_zero] at h0
  exact h0

private theorem nilpExp_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K : ℕ} (hK : 1 ≤ K) : nilpExp K (0 : Module.End ℂ W) = 1 := by
  unfold nilpExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; rw [zero_pow hm, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0

private theorem nilpExp_smul_mul {W : Type*} [AddCommGroup W] [Module ℂ W]
    {K : ℕ} {a : Module.End ℂ W} (ha : a ^ K = 0) (s t : ℂ) :
    nilpExp K (s • a) * nilpExp K (t • a) = nilpExp K ((s + t) • a) := by
  let Es : ℂ[X] := ∑ m ∈ Finset.range K, C (s ^ m / (m.factorial : ℂ)) * X ^ m
  let Et : ℂ[X] := ∑ m ∈ Finset.range K, C (t ^ m / (m.factorial : ℂ)) * X ^ m
  let Est : ℂ[X] := ∑ m ∈ Finset.range K, C ((s + t) ^ m / (m.factorial : ℂ)) * X ^ m
  have heval : ∀ z : ℂ, nilpExp K (z • a) =
      aeval a (∑ m ∈ Finset.range K, C (z ^ m / (m.factorial : ℂ)) * X ^ m) := by
    intro z
    simp only [nilpExp, map_sum, map_mul, aeval_C, map_pow, aeval_X, smul_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [div_eq_inv_mul]
  have hcoeff : ∀ (z : ℂ) (n : ℕ),
      (∑ m ∈ Finset.range K, C (z ^ m / (m.factorial : ℂ)) * X ^ m).coeff n =
        if n < K then z ^ n / (n.factorial : ℂ) else 0 := by
    intro z n
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range K) n]
    simp
  have hdvd : X ^ K ∣ Es * Et - Est := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [coeff_sub, coeff_mul, hcoeff (s + t) n, ite_eq_left hn,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Es.coeff i * Et.coeff j)]
    have hsum : ∑ i ∈ Finset.range (n + 1), Es.coeff i * Et.coeff (n - i) =
        (∑ i ∈ Finset.range (n + 1), s ^ i * t ^ (n - i) * (n.choose i : ℂ)) /
          (n.factorial : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [hcoeff s i, hcoeff t (n - i), ite_eq_left (by omega), ite_eq_left (by omega)]
      have hfac : (n.factorial : ℂ) =
          (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hin).symm
      have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
      have hni0 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - i))
      have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      field_simp [hi0, hni0, hn0]
      rw [hfac]; ring
    rw [hsum, ← add_pow, sub_self]
  rw [heval s, heval t, heval (s + t), ← map_mul]
  rcases hdvd with ⟨R, hR⟩
  have hzero : aeval a (Es * Et - Est) = 0 := by
    rw [hR, map_mul, map_pow, aeval_X, ha, zero_mul]
  exact sub_eq_zero.1 (by rwa [map_sub] at hzero)

end NilpotentExpLog

/-! ### 2. Direct-sum projections for Deligne's bigrading -/

namespace MixedHodgeStructure

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

section Projections

variable (mhs : MixedHodgeStructure hℚ hℂ)

/-- The canonical `ℂ`-linear equivalence identifying the external direct sum of Deligne's bigrading
pieces `I^{p,q}` with the ambient complex space `Vℂ`. -/
noncomputable def deligneEquiv :
    (⨁ pq : ℤ × ℤ, mhs.deligneSplittingFamily pq) ≃ₗ[ℂ] Vℂ :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap mhs.deligneSplittingFamily)
    mhs.isInternal_deligneSplittingFamily

/-- Evaluating `deligneEquiv` on a single direct-sum summand returns its ambient vector. -/
@[simp]
theorem deligneEquiv_of (pq : ℤ × ℤ) (x : mhs.deligneSplittingFamily pq) :
    mhs.deligneEquiv (DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) pq x) = (x : Vℂ) :=
  DirectSum.coeLinearMap_of mhs.deligneSplittingFamily pq x

/-- The inverse of `deligneEquiv` sends a vector in `I^{p,q}` to the single summand at `(p, q)`. -/
theorem deligneEquiv_symm_of_mem {pq : ℤ × ℤ} {x : Vℂ} (hx : x ∈ mhs.deligneSplittingFamily pq) :
    mhs.deligneEquiv.symm x =
      DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) pq ⟨x, hx⟩ := by
  apply mhs.deligneEquiv.injective
  simp

/-- The `(p, q)`-th projection `Vℂ →ₗ[ℂ] Vℂ` onto Deligne's bigrading piece `I^{p,q}` along the
remaining pieces of Deligne's internal direct sum. -/
noncomputable def deligneProj (p q : ℤ) : Vℂ →ₗ[ℂ] Vℂ :=
  (mhs.deligneSplittingFamily (p, q)).subtype ∘ₗ
    DirectSum.component ℂ (ℤ × ℤ) (fun pq ↦ mhs.deligneSplittingFamily pq) (p, q) ∘ₗ
    mhs.deligneEquiv.symm.toLinearMap

/-- Unfolding formula for `deligneProj`. -/
theorem deligneProj_def (p q : ℤ) :
    mhs.deligneProj p q =
      (mhs.deligneSplittingFamily (p, q)).subtype ∘ₗ
        DirectSum.component ℂ (ℤ × ℤ) (fun pq ↦ mhs.deligneSplittingFamily pq) (p, q) ∘ₗ
        mhs.deligneEquiv.symm.toLinearMap := by
  rw [deligneProj]

/-- Every vector projected by `deligneProj p q` lies in `I^{p,q}`. -/
theorem deligneProj_mem (p q : ℤ) (x : Vℂ) :
    mhs.deligneProj p q x ∈ mhs.deligneSplitting p q := by
  rw [← mhs.deligneSplittingFamily_apply (p, q)]
  exact (DirectSum.component ℂ (ℤ × ℤ) (fun pq ↦ mhs.deligneSplittingFamily pq) (p, q)
    (mhs.deligneEquiv.symm x)).2

/-- `deligneProj p q` acts as the identity on `I^{p,q}`. -/
@[simp]
theorem deligneProj_of_mem {p q : ℤ} {x : Vℂ} (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.deligneProj p q x = x := by
  have hx' : x ∈ mhs.deligneSplittingFamily (p, q) := by simpa using hx
  rw [deligneProj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    mhs.deligneEquiv_symm_of_mem hx', DirectSum.component, LinearMap.coe_mk, AddHom.coe_mk]
  change ((DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) (p, q) ⟨x, hx'⟩) (p, q) : Vℂ) = x
  rw [DirectSum.of_eq_same]

/-- `deligneProj p q` annihilates every distinct Deligne piece `I^{r,s}` with `(r, s) ≠ (p, q)`. -/
theorem deligneProj_of_mem_ne {p q r s : ℤ} (h : (r, s) ≠ (p, q)) {x : Vℂ}
    (hx : x ∈ mhs.deligneSplitting r s) : mhs.deligneProj p q x = 0 := by
  have hx' : x ∈ mhs.deligneSplittingFamily (r, s) := by simpa using hx
  rw [deligneProj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    mhs.deligneEquiv_symm_of_mem hx', DirectSum.component, LinearMap.coe_mk, AddHom.coe_mk]
  change ((DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) (r, s) ⟨x, hx'⟩) (p, q) : Vℂ) = 0
  rw [DirectSum.of_eq_of_ne _ _ _ h.symm]
  rfl

/-- `deligneProj p q` annihilates the lower-bidegree sum `deligneSplittingBelow p q`. -/
theorem deligneProj_of_mem_below {p q : ℤ} {x : Vℂ} (hx : x ∈ mhs.deligneSplittingBelow p q) :
    mhs.deligneProj p q x = 0 := by
  have hle : mhs.deligneSplittingBelow p q ≤ LinearMap.ker (mhs.deligneProj p q) := by
    refine mhs.deligneSplittingBelow_le_iff.2 fun r hr s hs y hy ↦ ?_
    exact mhs.deligneProj_of_mem_ne (by intro h; injection h with h1 _; omega) hy
  exact hle hx

/-- `deligneProj p q` is idempotent. -/
@[simp]
theorem deligneProj_idem (p q : ℤ) (x : Vℂ) :
    mhs.deligneProj p q (mhs.deligneProj p q x) = mhs.deligneProj p q x :=
  mhs.deligneProj_of_mem (mhs.deligneProj_mem p q x)

/-- Composition of `deligneProj p q` with itself is `deligneProj p q`. -/
@[simp]
theorem deligneProj_comp_self (p q : ℤ) :
    mhs.deligneProj p q ∘ₗ mhs.deligneProj p q = mhs.deligneProj p q :=
  LinearMap.ext (mhs.deligneProj_idem p q)

/-- Distinct Deligne projections compose to zero. -/
theorem deligneProj_comp_ne {p q r s : ℤ} (h : (r, s) ≠ (p, q)) :
    mhs.deligneProj p q ∘ₗ mhs.deligneProj r s = 0 :=
  LinearMap.ext fun x ↦ mhs.deligneProj_of_mem_ne h (mhs.deligneProj_mem r s x)

/-- Every vector is a finite sum of its Deligne bigrading projections. -/
theorem exists_finset_sum_deligneProj (x : Vℂ) :
    ∃ s : Finset (ℤ × ℤ), ∑ pq ∈ s, mhs.deligneProj pq.1 pq.2 x = x := by
  classical
  refine ⟨(mhs.deligneEquiv.symm x).support, ?_⟩
  have hsum : ∑ pq ∈ (mhs.deligneEquiv.symm x).support,
      DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) pq (mhs.deligneEquiv.symm x pq) =
      mhs.deligneEquiv.symm x :=
    DFinsupp.sum_single (f := mhs.deligneEquiv.symm x)
  have happ : ∑ pq ∈ (mhs.deligneEquiv.symm x).support,
      mhs.deligneEquiv
        (DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) pq (mhs.deligneEquiv.symm x pq)) =
      x := by
    simpa [map_sum] using congrArg mhs.deligneEquiv hsum
  conv_rhs => rw [← happ]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [deligneProj_def, mhs.deligneEquiv_of pq]
  rfl

/-- Two semilinear maps out of `Vℂ` agree as soon as they agree on every Deligne piece `I^{p,q}`. -/
theorem ext_of_deligneSplitting {M : Type*} [AddCommGroup M] [Module ℂ M] {σ : ℂ →+* ℂ}
    {f g : Vℂ →ₛₗ[σ] M} (h : ∀ p q, ∀ x ∈ mhs.deligneSplitting p q, f x = g x) : f = g := by
  ext x
  obtain ⟨s, hs⟩ := mhs.exists_finset_sum_deligneProj x
  rw [← hs, map_sum, map_sum]
  exact Finset.sum_congr rfl fun pq _ ↦ h pq.1 pq.2 _ (mhs.deligneProj_mem pq.1 pq.2 x)

end Projections

/-! ### 3. Swapped conjugation involution and unipotent discrepancy -/

section SwappedConj

variable (mhs : MixedHodgeStructure hℚ hℂ)

private noncomputable def swappedConjAddHom :
    (⨁ pq : ℤ × ℤ, mhs.deligneSplittingFamily pq) →+ Vℂ :=
  DirectSum.toAddMonoid fun pq ↦
    ((mhs.deligneProj pq.2 pq.1).comp
      ((latticeConj hℂ).comp (mhs.deligneSplittingFamily pq).subtype)).toAddMonoidHom

private noncomputable def swappedConjOnSum :
    (⨁ pq : ℤ × ℤ, mhs.deligneSplittingFamily pq) →ₛₗ[starRingEnd ℂ] Vℂ where
  toAddHom := mhs.swappedConjAddHom.toAddHom
  map_smul' z d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of pq x =>
      change mhs.swappedConjAddHom
          (z • DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) pq x) =
        (starRingEnd ℂ z) • mhs.swappedConjAddHom
          (DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) pq x)
      rw [← DirectSum.of_smul]
      simp [swappedConjAddHom]
    | add x y hx hy =>
      change mhs.swappedConjAddHom (z • (x + y)) =
        (starRingEnd ℂ z) • mhs.swappedConjAddHom (x + y)
      rw [smul_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) hx hy

/-- The swapped conjugate-linear involution `c₀` attached to Deligne's bigrading: on each piece
`I^{p,q}`, it sends `x` to the `(q, p)`-component of `latticeConj hℂ x`. -/
noncomputable def swappedConj : Vℂ →ₛₗ[starRingEnd ℂ] Vℂ :=
  mhs.swappedConjOnSum.comp mhs.deligneEquiv.symm.toLinearMap

/-- On a Deligne piece `I^{p,q}`, `swappedConj` is the `(q, p)`-projection of `latticeConj`. -/
theorem swappedConj_of_mem {p q : ℤ} {x : Vℂ} (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.swappedConj x = mhs.deligneProj q p (latticeConj hℂ x) := by
  have hx' : x ∈ mhs.deligneSplittingFamily (p, q) := by simpa using hx
  rw [swappedConj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    mhs.deligneEquiv_symm_of_mem hx']
  change mhs.swappedConjAddHom (DirectSum.of (fun ij ↦ mhs.deligneSplittingFamily ij) (p, q)
    ⟨x, hx'⟩) = _
  simp [swappedConjAddHom]

/-- `swappedConj` maps `I^{p,q}` into `I^{q,p}`. -/
theorem swappedConj_mem {p q : ℤ} {x : Vℂ} (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.swappedConj x ∈ mhs.deligneSplitting q p := by
  rw [mhs.swappedConj_of_mem hx]
  exact mhs.deligneProj_mem q p _

/-- For `x ∈ I^{p,q}`, the discrepancy `latticeConj hℂ x - swappedConj x` lies in
`deligneSplittingBelow q p`. -/
theorem latticeConj_sub_swappedConj_mem_below {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.deligneSplitting p q) :
    latticeConj hℂ x - mhs.swappedConj x ∈ mhs.deligneSplittingBelow q p := by
  obtain ⟨y, hy, hmod⟩ := mhs.exists_mem_deligneSplitting_smodEq_latticeConj_below p q hx
  have hdiff : latticeConj hℂ x - y ∈ mhs.deligneSplittingBelow q p := SModEq.sub_mem.1 hmod
  have hproj : mhs.swappedConj x = y := by
    rw [mhs.swappedConj_of_mem hx]
    have hsplit : latticeConj hℂ x = y + (latticeConj hℂ x - y) := by abel
    rw [hsplit, map_add, mhs.deligneProj_of_mem hy, mhs.deligneProj_of_mem_below hdiff, add_zero]
  rwa [hproj]

/-- `swappedConj` is involutive: `swappedConj (swappedConj x) = x`. -/
theorem swappedConj_involutive : Function.Involutive mhs.swappedConj := by
  have hcomp : mhs.swappedConj.comp mhs.swappedConj = (LinearMap.id : Vℂ →ₗ[ℂ] Vℂ) := by
    refine mhs.ext_of_deligneSplitting fun p q x hx ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    set y := mhs.swappedConj x
    have hy : y ∈ mhs.deligneSplitting q p := mhs.swappedConj_mem hx
    have hdiff : latticeConj hℂ x - y ∈ mhs.deligneSplittingBelow q p :=
      mhs.latticeConj_sub_swappedConj_mem_below hx
    have hconj : x - latticeConj hℂ y ∈ mhs.deligneSplittingBelow p q := by
      have hmem : latticeConj hℂ (latticeConj hℂ x - y) ∈
          (mhs.deligneSplittingBelow q p).map (latticeConj hℂ) :=
        Submodule.mem_map_of_mem hdiff
      rw [mhs.map_deligneSplittingBelow q p, map_sub, latticeConj_apply_apply] at hmem
      exact hmem
    rw [mhs.swappedConj_of_mem hy]
    have hzero := mhs.deligneProj_of_mem_below hconj
    rw [map_sub, mhs.deligneProj_of_mem hx, sub_eq_zero] at hzero
    exact hzero.symm
  exact fun x ↦ LinearMap.congr_fun hcomp x

/-- Applying `swappedConj` twice returns the original vector. -/
@[simp]
theorem swappedConj_apply_apply (x : Vℂ) : mhs.swappedConj (mhs.swappedConj x) = x :=
  mhs.swappedConj_involutive x

/-- `swappedConj` maps `I^{p,q}` onto `I^{q,p}`. -/
@[simp]
theorem map_swappedConj_deligneSplitting (p q : ℤ) :
    (mhs.deligneSplitting p q).map mhs.swappedConj = mhs.deligneSplitting q p := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mhs.swappedConj_mem hx
  · intro y hy
    exact ⟨mhs.swappedConj y, mhs.swappedConj_mem hy, mhs.swappedConj_apply_apply y⟩

/-- Deligne's unipotent discrepancy operator `u = latticeConj ∘ swappedConj : Module.End ℂ Vℂ`. -/
noncomputable def realSplittingUnipotent : Module.End ℂ Vℂ :=
  (latticeConj hℂ).comp mhs.swappedConj

/-- Pointwise evaluation of `realSplittingUnipotent`. -/
@[simp]
theorem realSplittingUnipotent_apply (x : Vℂ) :
    mhs.realSplittingUnipotent x = latticeConj hℂ (mhs.swappedConj x) := by
  rw [realSplittingUnipotent, LinearMap.comp_apply]

/-- Right inverse of `realSplittingUnipotent` is `swappedConj ∘ latticeConj`. -/
theorem realSplittingUnipotent_mul_inv :
    mhs.realSplittingUnipotent * (mhs.swappedConj.comp (latticeConj hℂ)) = 1 := by
  ext x; simp

/-- Left inverse of `realSplittingUnipotent` is `swappedConj ∘ latticeConj`. -/
theorem inv_mul_realSplittingUnipotent :
    (mhs.swappedConj.comp (latticeConj hℂ)) * mhs.realSplittingUnipotent = 1 := by
  ext x; simp

/-- On `I^{p,q}`, `(u - 1) x` lies in `deligneSplittingBelow p q`. -/
theorem realSplittingUnipotent_sub_self_mem_below {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.realSplittingUnipotent x - x ∈ mhs.deligneSplittingBelow p q := by
  have hy : mhs.swappedConj x ∈ mhs.deligneSplitting q p := mhs.swappedConj_mem hx
  simpa [realSplittingUnipotent_apply] using mhs.latticeConj_sub_swappedConj_mem_below hy

/-- `u - 1` maps `I^{p,q}` into `deligneSplittingBelow p q`. -/
theorem realSplittingUnipotent_sub_one_map_deligneSplitting_le (p q : ℤ) :
    (mhs.deligneSplitting p q).map (mhs.realSplittingUnipotent - 1) ≤
      mhs.deligneSplittingBelow p q := by
  rintro _ ⟨x, hx, rfl⟩
  exact mhs.realSplittingUnipotent_sub_self_mem_below hx

/-- `u - 1` maps `deligneSplittingBelow p q` into itself. -/
theorem realSplittingUnipotent_sub_one_map_below_le (p q : ℤ) :
    (mhs.deligneSplittingBelow p q).map (mhs.realSplittingUnipotent - 1) ≤
      mhs.deligneSplittingBelow p q := by
  rw [Submodule.map_le_iff_le_comap]
  refine mhs.deligneSplittingBelow_le_iff.2 fun r hr s hs ↦ ?_
  rw [← Submodule.map_le_iff_le_comap]
  exact (mhs.realSplittingUnipotent_sub_one_map_deligneSplitting_le r s).trans
    (mhs.deligneSplittingBelow_mono hr.le hs.le)

/-- Every positive power `(u - 1)^(j+1)` maps `I^{p,q}` into `deligneSplittingBelow p q`. -/
theorem realSplittingUnipotent_sub_one_pow_succ_map_deligneSplitting_le (j : ℕ) (p q : ℤ) :
    (mhs.deligneSplitting p q).map ((mhs.realSplittingUnipotent - 1) ^ (j + 1)) ≤
      mhs.deligneSplittingBelow p q := by
  induction j with
  | zero => simpa using mhs.realSplittingUnipotent_sub_one_map_deligneSplitting_le p q
  | succ j ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
    exact (Submodule.map_mono ih).trans (mhs.realSplittingUnipotent_sub_one_map_below_le p q)

/-- `u - 1` drops the complexified weight filtration by at least two steps. -/
theorem realSplittingUnipotent_sub_one_map_WC_le (k : ℤ) :
    (mhs.WC k).map (mhs.realSplittingUnipotent - 1) ≤ mhs.WC (k - 2) := by
  rw [mhs.WC_eq_iSup_deligneSplitting k, Submodule.map_iSup]
  refine iSup_le fun pq ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hpq ↦ ?_
  exact (mhs.realSplittingUnipotent_sub_one_map_deligneSplitting_le pq.1 pq.2).trans
    ((mhs.deligneSplittingBelow_le_WC pq.1 pq.2).trans (mhs.WC_monotone (by omega)))

/-- Iterating `u - 1` `n` times drops the complexified weight filtration by at least `2n` steps. -/
theorem realSplittingUnipotent_sub_one_pow_map_WC_le (n : ℕ) (k : ℤ) :
    (mhs.WC k).map ((mhs.realSplittingUnipotent - 1) ^ n) ≤ mhs.WC (k - 2 * (n : ℤ)) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
    refine (Submodule.map_mono ih).trans ?_
    refine (mhs.realSplittingUnipotent_sub_one_map_WC_le (k - 2 * (n : ℤ))).trans ?_
    exact mhs.WC_monotone (by push_cast; omega)

/-- `u - 1` is globally nilpotent on `Vℂ` (with no finite-dimensionality assumption). -/
theorem isNilpotent_realSplittingUnipotent_sub_one :
    IsNilpotent (mhs.realSplittingUnipotent - 1) := by
  obtain ⟨k₀, hk₀⟩ := mhs.WC_bot
  obtain ⟨k₁, hk₁⟩ := mhs.WC_top
  refine ⟨(k₁ - k₀).toNat + 1, ?_⟩
  ext x
  have hmem : ((mhs.realSplittingUnipotent - 1) ^ ((k₁ - k₀).toNat + 1)) x ∈
      (mhs.WC k₁).map ((mhs.realSplittingUnipotent - 1) ^ ((k₁ - k₀).toNat + 1)) :=
    Submodule.mem_map_of_mem (hk₁ ▸ Submodule.mem_top)
  have hbot := (mhs.realSplittingUnipotent_sub_one_pow_map_WC_le _ k₁).trans
    ((mhs.WC_monotone (by omega : k₁ - 2 * (((k₁ - k₀).toNat + 1 : ℕ) : ℤ) ≤ k₀)).trans_eq hk₀)
  exact (Submodule.mem_bot ℂ).1 (hbot hmem)

end SwappedConj

/-! ### 4. Nilpotent logarithm, exponential flow, and Deligne's real-splitting automorphism -/

section RealSplittingMod

variable (mhs : MixedHodgeStructure hℚ hℂ)

private noncomputable def nilpOrder : ℕ :=
  Classical.choose mhs.isNilpotent_realSplittingUnipotent_sub_one + 1

private theorem nilpOrder_pos : 1 ≤ mhs.nilpOrder := Nat.succ_le_succ (Nat.zero_le _)

private theorem realSplittingUnipotent_sub_one_pow_nilpOrder :
    (mhs.realSplittingUnipotent - 1) ^ mhs.nilpOrder = 0 := by
  rw [nilpOrder, pow_succ, Classical.choose_spec mhs.isNilpotent_realSplittingUnipotent_sub_one,
    zero_mul]

/-- The nilpotent logarithm `δ = log(u) = ∑_{j ≥ 0} ((-1)^j / (j+1)) (u - 1)^{j+1}` of Deligne's
unipotent operator `u = latticeConj ∘ swappedConj`. -/
noncomputable def realSplittingLog : Module.End ℂ Vℂ :=
  nilpLog mhs.nilpOrder (mhs.realSplittingUnipotent - 1)

/-- Closed finite-sum formula for `realSplittingLog` using any nilpotency bound `K` for `u - 1`. -/
theorem realSplittingLog_eq_sum {K : ℕ} (hK : (mhs.realSplittingUnipotent - 1) ^ K = 0) :
    mhs.realSplittingLog =
      ∑ j ∈ Finset.range (K - 1),
        (((-1 : ℂ) ^ j) / ((j + 1 : ℕ) : ℂ)) • (mhs.realSplittingUnipotent - 1) ^ (j + 1) :=
  nilpLog_congr_order mhs.realSplittingUnipotent_sub_one_pow_nilpOrder hK

/-- Any nilpotency exponent for `u - 1` is also a nilpotency exponent for `δ = log u`. -/
theorem realSplittingLog_pow_eq_zero {K : ℕ} (hK : (mhs.realSplittingUnipotent - 1) ^ K = 0) :
    mhs.realSplittingLog ^ K = 0 := by
  rw [realSplittingLog, nilpLog_congr_order mhs.realSplittingUnipotent_sub_one_pow_nilpOrder hK]
  exact nilpLog_pow_eq_zero hK

/-- `realSplittingLog` is nilpotent. -/
theorem isNilpotent_realSplittingLog : IsNilpotent mhs.realSplittingLog :=
  ⟨mhs.nilpOrder, mhs.realSplittingLog_pow_eq_zero mhs.realSplittingUnipotent_sub_one_pow_nilpOrder⟩

/-- `δ = realSplittingLog` maps `I^{p,q}` into `deligneSplittingBelow p q`. -/
theorem realSplittingLog_map_deligneSplitting_le_below (p q : ℤ) :
    (mhs.deligneSplitting p q).map mhs.realSplittingLog ≤ mhs.deligneSplittingBelow p q := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mhs.realSplittingLog_eq_sum mhs.realSplittingUnipotent_sub_one_pow_nilpOrder,
    LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _
    (mhs.realSplittingUnipotent_sub_one_pow_succ_map_deligneSplitting_le j p q
      (Submodule.mem_map_of_mem hx))

/-- `δ = realSplittingLog` maps `deligneSplittingBelow p q` into itself. -/
theorem realSplittingLog_map_below_le (p q : ℤ) :
    (mhs.deligneSplittingBelow p q).map mhs.realSplittingLog ≤ mhs.deligneSplittingBelow p q := by
  rw [Submodule.map_le_iff_le_comap]
  refine mhs.deligneSplittingBelow_le_iff.2 fun r hr s hs ↦ ?_
  rw [← Submodule.map_le_iff_le_comap]
  exact (mhs.realSplittingLog_map_deligneSplitting_le_below r s).trans
    (mhs.deligneSplittingBelow_mono hr.le hs.le)

/-- `δ = realSplittingLog` drops the complexified weight filtration by at least two steps. -/
theorem realSplittingLog_map_WC_le (k : ℤ) :
    (mhs.WC k).map mhs.realSplittingLog ≤ mhs.WC (k - 2) := by
  rw [mhs.WC_eq_iSup_deligneSplitting k, Submodule.map_iSup]
  refine iSup_le fun pq ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hpq ↦ ?_
  exact (mhs.realSplittingLog_map_deligneSplitting_le_below pq.1 pq.2).trans
    ((mhs.deligneSplittingBelow_le_WC pq.1 pq.2).trans (mhs.WC_monotone (by omega)))

private noncomputable def conjEnd (a : Module.End ℂ Vℂ) : Module.End ℂ Vℂ :=
  ((latticeConj hℂ).comp a).comp (latticeConj hℂ)

private theorem conjEnd_apply (a : Module.End ℂ Vℂ) (x : Vℂ) :
    conjEnd (hℂ := hℂ) a x = latticeConj hℂ (a (latticeConj hℂ x)) := rfl

private theorem conjEnd_mul (a b : Module.End ℂ Vℂ) :
    conjEnd (hℂ := hℂ) (a * b) = conjEnd (hℂ := hℂ) a * conjEnd (hℂ := hℂ) b := by
  ext x; simp [conjEnd_apply]

private theorem conjEnd_pow (a : Module.End ℂ Vℂ) (n : ℕ) :
    conjEnd (hℂ := hℂ) (a ^ n) = (conjEnd (hℂ := hℂ) a) ^ n := by
  induction n with
  | zero => ext x; simp [conjEnd_apply]
  | succ n ih => rw [pow_succ, pow_succ, conjEnd_mul, ih]

private theorem conjEnd_nilpExp (K : ℕ) (a : Module.End ℂ Vℂ) :
    conjEnd (hℂ := hℂ) (nilpExp K a) = nilpExp K (conjEnd (hℂ := hℂ) a) := by
  ext x
  simp only [conjEnd_apply, nilpExp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smulₛₗ, map_inv₀, map_natCast]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← conjEnd_apply, conjEnd_pow]

/-- Conjugating `δ = realSplittingLog` by `latticeConj hℂ` negates `δ`:
`c (δ (c x)) = -δ x`. -/
theorem latticeConj_realSplittingLog_latticeConj (x : Vℂ) :
    latticeConj hℂ (mhs.realSplittingLog (latticeConj hℂ x)) = -mhs.realSplittingLog x := by
  suffices h : conjEnd (hℂ := hℂ) mhs.realSplittingLog = -mhs.realSplittingLog from
    LinearMap.congr_fun h x
  set K := mhs.nilpOrder
  have hK : 1 ≤ K := mhs.nilpOrder_pos
  have hN : (mhs.realSplittingUnipotent - 1) ^ K = 0 :=
    mhs.realSplittingUnipotent_sub_one_pow_nilpOrder
  have hδ : mhs.realSplittingLog ^ K = 0 := mhs.realSplittingLog_pow_eq_zero hN
  have hexp : nilpExp K mhs.realSplittingLog = mhs.realSplittingUnipotent := by
    simpa [realSplittingLog] using nilpExp_nilpLog hK hN
  have hconj_u : conjEnd (hℂ := hℂ) mhs.realSplittingUnipotent =
      mhs.swappedConj.comp (latticeConj hℂ) := by
    ext y; simp [conjEnd_apply]
  have hneg_exp : nilpExp K (-mhs.realSplittingLog) =
      mhs.swappedConj.comp (latticeConj hℂ) := by
    have hmul : nilpExp K (-mhs.realSplittingLog) * mhs.realSplittingUnipotent = 1 := by
      rw [← hexp]
      simpa [nilpExp_zero hK] using nilpExp_smul_mul hδ (-1 : ℂ) (1 : ℂ)
    calc
      nilpExp K (-mhs.realSplittingLog)
          = nilpExp K (-mhs.realSplittingLog) *
              (mhs.realSplittingUnipotent * (mhs.swappedConj.comp (latticeConj hℂ))) := by
              rw [mhs.realSplittingUnipotent_mul_inv, mul_one]
      _ = (nilpExp K (-mhs.realSplittingLog) * mhs.realSplittingUnipotent) *
            (mhs.swappedConj.comp (latticeConj hℂ)) := by rw [mul_assoc]
      _ = mhs.swappedConj.comp (latticeConj hℂ) := by rw [hmul, one_mul]
  have hconj_exp : nilpExp K (conjEnd (hℂ := hℂ) mhs.realSplittingLog) =
      nilpExp K (-mhs.realSplittingLog) := by
    rw [← conjEnd_nilpExp, hexp, hconj_u, hneg_exp]
  have hpow1 : (conjEnd (hℂ := hℂ) mhs.realSplittingLog) ^ K = 0 := by
    rw [← conjEnd_pow, hδ]; ext y; simp [conjEnd_apply]
  have hpow2 : (-mhs.realSplittingLog) ^ K = 0 := by rw [neg_pow, hδ, mul_zero]
  rw [← nilpLog_nilpExp_sub_one hK hpow1, hconj_exp, nilpLog_nilpExp_sub_one hK hpow2]

/-- The one-parameter exponential flow `exp(t • δ)` associated with Deligne's real splitting. -/
noncomputable def realSplittingFlow (t : ℂ) : Module.End ℂ Vℂ :=
  nilpExp mhs.nilpOrder (t • mhs.realSplittingLog)

/-- Finite-sum expansion of `realSplittingFlow t` for any nilpotency exponent `K` of `δ`. -/
theorem realSplittingFlow_eq_sum {K : ℕ} (hK : mhs.realSplittingLog ^ K = 0) (t : ℂ) :
    mhs.realSplittingFlow t =
      ∑ m ∈ Finset.range K, (t ^ m / (m.factorial : ℂ)) • mhs.realSplittingLog ^ m := by
  have h1 : (t • mhs.realSplittingLog) ^ mhs.nilpOrder = 0 := by
    rw [smul_pow, mhs.realSplittingLog_pow_eq_zero mhs.realSplittingUnipotent_sub_one_pow_nilpOrder,
      smul_zero]
  have h2 : (t • mhs.realSplittingLog) ^ K = 0 := by rw [smul_pow, hK, smul_zero]
  rw [realSplittingFlow, nilpExp_congr_order h1 h2]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_pow, smul_smul, div_eq_inv_mul]

/-- At `t = 0`, the real-splitting flow is the identity. -/
@[simp]
theorem realSplittingFlow_zero : mhs.realSplittingFlow 0 = 1 := by
  rw [realSplittingFlow, zero_smul, nilpExp_zero mhs.nilpOrder_pos]

/-- Additivity law for the one-parameter flow: `exp((s + t) δ) = exp(s δ) * exp(t δ)`. -/
theorem realSplittingFlow_add (s t : ℂ) :
    mhs.realSplittingFlow (s + t) = mhs.realSplittingFlow s * mhs.realSplittingFlow t :=
  (nilpExp_smul_mul
    (mhs.realSplittingLog_pow_eq_zero mhs.realSplittingUnipotent_sub_one_pow_nilpOrder) s t).symm

/-- At `t = 1`, the real-splitting flow recovers `u = latticeConj ∘ swappedConj`. -/
@[simp]
theorem realSplittingFlow_one : mhs.realSplittingFlow 1 = mhs.realSplittingUnipotent := by
  rw [realSplittingFlow, one_smul, realSplittingLog]
  simpa using nilpExp_nilpLog mhs.nilpOrder_pos mhs.realSplittingUnipotent_sub_one_pow_nilpOrder

/-- At every natural number `n`, the flow equals `u^n`. -/
theorem realSplittingFlow_natCast (n : ℕ) :
    mhs.realSplittingFlow (n : ℂ) = mhs.realSplittingUnipotent ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mhs.realSplittingFlow_add, ih, mhs.realSplittingFlow_one, pow_succ]

/-- Conjugation intertwines `realSplittingFlow t` with `realSplittingFlow (-(star t))`. -/
theorem latticeConj_realSplittingFlow (t : ℂ) (x : Vℂ) :
    latticeConj hℂ (mhs.realSplittingFlow t x) =
      mhs.realSplittingFlow (-(starRingEnd ℂ t)) (latticeConj hℂ x) := by
  have hconj : conjEnd (hℂ := hℂ) (mhs.realSplittingFlow t) =
      mhs.realSplittingFlow (-(starRingEnd ℂ t)) := by
    rw [realSplittingFlow, conjEnd_nilpExp]
    have hsmul : conjEnd (hℂ := hℂ) (t • mhs.realSplittingLog) =
        (-(starRingEnd ℂ t)) • mhs.realSplittingLog := by
      ext y
      simp only [conjEnd_apply, LinearMap.smul_apply, map_smulₛₗ,
        mhs.latticeConj_realSplittingLog_latticeConj, smul_neg, neg_smul, LinearMap.neg_apply]
    rw [hsmul]; rfl
  simpa [conjEnd_apply] using LinearMap.congr_fun hconj (latticeConj hℂ x)

/-- Deligne's real-splitting automorphism `g = exp((1/2) • δ) : Vℂ ≃ₗ[ℂ] Vℂ`, with explicit
inverse `exp((-1/2) • δ)`. -/
noncomputable def realSplittingMod : Vℂ ≃ₗ[ℂ] Vℂ :=
  LinearEquiv.ofLinearMap (f := mhs.realSplittingFlow (1 / 2 : ℂ))
    (g := mhs.realSplittingFlow (-1 / 2 : ℂ))
    (by
      rw [← Module.End.mul_eq_comp, ← mhs.realSplittingFlow_add]
      have h : (1 / 2 : ℂ) + (-1 / 2 : ℂ) = 0 := by norm_num
      rw [h, mhs.realSplittingFlow_zero, Module.End.one_eq_id])
    (by
      rw [← Module.End.mul_eq_comp, ← mhs.realSplittingFlow_add]
      have h : (-1 / 2 : ℂ) + (1 / 2 : ℂ) = 0 := by norm_num
      rw [h, mhs.realSplittingFlow_zero, Module.End.one_eq_id])

/-- The underlying linear map of `realSplittingMod` is `realSplittingFlow (1 / 2)`. -/
theorem realSplittingMod_toLinearMap :
    mhs.realSplittingMod.toLinearMap = mhs.realSplittingFlow (1 / 2 : ℂ) := by
  ext x; rfl

/-- The underlying linear map of `realSplittingMod.symm` is `realSplittingFlow (-1 / 2)`. -/
theorem realSplittingMod_symm_toLinearMap :
    mhs.realSplittingMod.symm.toLinearMap = mhs.realSplittingFlow (-1 / 2 : ℂ) := by
  ext x; rfl

/-- Pointwise evaluation of `realSplittingMod`. -/
theorem realSplittingMod_apply (x : Vℂ) :
    mhs.realSplittingMod x = mhs.realSplittingFlow (1 / 2 : ℂ) x := by
  rw [← mhs.realSplittingMod_toLinearMap]; rfl

/-- Pointwise evaluation of `realSplittingMod.symm`. -/
theorem realSplittingMod_symm_apply (x : Vℂ) :
    mhs.realSplittingMod.symm x = mhs.realSplittingFlow (-1 / 2 : ℂ) x := by
  rw [← mhs.realSplittingMod_symm_toLinearMap]; rfl

/-- **Conjugation intertwining of Deligne's real-splitting automorphism**:
`latticeConj (g x) = g (swappedConj x)` for every `x : Vℂ`. -/
theorem latticeConj_realSplittingMod (x : Vℂ) :
    latticeConj hℂ (mhs.realSplittingMod x) = mhs.realSplittingMod (mhs.swappedConj x) := by
  rw [realSplittingMod_apply, mhs.latticeConj_realSplittingFlow]
  have hstar : -(starRingEnd ℂ (1 / 2 : ℂ)) = (-1 / 2 : ℂ) := by
    rw [map_div₀, map_one, map_ofNat]
    ring
  rw [hstar]
  have hc : latticeConj hℂ x = mhs.realSplittingUnipotent (mhs.swappedConj x) := by simp
  rw [hc, ← mhs.realSplittingFlow_one, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
    ← mhs.realSplittingFlow_add]
  have hhalf : (-1 / 2 : ℂ) + 1 = 1 / 2 := by norm_num
  rw [hhalf, mhs.realSplittingMod_apply]

/-- For every `x ∈ I^{p,q}`, the difference `realSplittingFlow t x - x` lies in
`deligneSplittingBelow p q`. -/
theorem realSplittingFlow_sub_self_mem_below (t : ℂ) {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.realSplittingFlow t x - x ∈ mhs.deligneSplittingBelow p q := by
  have hpow : ∀ m : ℕ, (mhs.realSplittingLog ^ (m + 1)) x ∈ mhs.deligneSplittingBelow p q := by
    intro m
    induction m with
    | zero =>
      simpa using mhs.realSplittingLog_map_deligneSplitting_le_below p q
        (Submodule.mem_map_of_mem hx)
    | succ m ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      exact mhs.realSplittingLog_map_below_le p q (Submodule.mem_map_of_mem ih)
  have hK : mhs.realSplittingLog ^ mhs.nilpOrder = 0 :=
    mhs.realSplittingLog_pow_eq_zero mhs.realSplittingUnipotent_sub_one_pow_nilpOrder
  rw [mhs.realSplittingFlow_eq_sum hK t, LinearMap.sum_apply]
  obtain ⟨K', hK'⟩ : ∃ K', mhs.nilpOrder = K' + 1 := ⟨mhs.nilpOrder - 1, by
    have := mhs.nilpOrder_pos; omega⟩
  rw [hK', Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_apply_eq_self,
    add_sub_cancel_right]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (hpow m)

/-- For every `x ∈ I^{p,q}`, `g x - x` lies in `deligneSplittingBelow p q`. -/
theorem realSplittingMod_sub_self_mem_below {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.realSplittingMod x - x ∈ mhs.deligneSplittingBelow p q :=
  mhs.realSplittingFlow_sub_self_mem_below (1 / 2 : ℂ) hx

/-- For every `x ∈ I^{p,q}`, `g x - x` lies two steps down in the weight filtration
(`W_{p+q-2}`). -/
theorem realSplittingMod_sub_self_mem_WC {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.realSplittingMod x - x ∈ mhs.WC (p + q - 2) :=
  mhs.deligneSplittingBelow_le_WC p q (mhs.realSplittingMod_sub_self_mem_below hx)

/-- Every `realSplittingFlow t` preserves each complexified weight filtration step `W_k`. -/
theorem map_realSplittingFlow_WC_le (t : ℂ) (k : ℤ) :
    (mhs.WC k).map (mhs.realSplittingFlow t) ≤ mhs.WC k := by
  have hle : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 ≤ k), mhs.deligneSplitting pq.1 pq.2).map
      (mhs.realSplittingFlow t) ≤ mhs.WC k := by
    rw [Submodule.map_iSup]
    refine iSup_le fun pq ↦ ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hpq ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : x ∈ mhs.WC k := mhs.WC_monotone hpq (mhs.deligneSplitting_le_WC pq.1 pq.2 hx)
    have h2 : mhs.realSplittingFlow t x - x ∈ mhs.WC k :=
      mhs.WC_monotone (by omega : pq.1 + pq.2 - 2 ≤ k)
        (mhs.deligneSplittingBelow_le_WC pq.1 pq.2 (mhs.realSplittingFlow_sub_self_mem_below t hx))
    simpa only [sub_add_cancel] using Submodule.add_mem _ h2 h1
  rwa [← mhs.WC_eq_iSup_deligneSplitting k] at hle

/-- Deligne's real-splitting automorphism preserves every complexified weight step `W_k`
exactly. -/
@[simp]
theorem map_realSplittingMod_WC (k : ℤ) :
    (mhs.WC k).map mhs.realSplittingMod.toLinearMap = mhs.WC k := by
  refine le_antisymm (mhs.map_realSplittingFlow_WC_le (1 / 2 : ℂ) k) fun x hx ↦ ?_
  refine ⟨mhs.realSplittingMod.symm x, ?_, mhs.realSplittingMod.apply_symm_apply x⟩
  exact mhs.map_realSplittingFlow_WC_le (-1 / 2 : ℂ) k (Submodule.mem_map_of_mem hx)

end RealSplittingMod

end MixedHodgeStructure

end TauCeti.Hodge
