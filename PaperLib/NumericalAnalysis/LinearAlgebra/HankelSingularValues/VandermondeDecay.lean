module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelSingularValues.SkewShift

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Exponential Singular-Value Decay for Unit-Interval Weighted Vandermonde Matrices

This module proves exponential singular-value decay for real weighted Vandermonde matrices
`V = Matrix.weightedVandermonde n u t : Matrix (Fin m) (Fin n) ℝ` with unit-interval nodes
`t l ∈ [0, 1]` and column count `2 ≤ n`:

1. **Pure-`ℝ` matrix polynomial displacement rank telescoping** (`Matrix.vandermondeAdiPolyP`,
   `Matrix.vandermondeAdiPolyQ`, `Matrix.rank_vandermondeAdiPoly_displacement_le`): composing `q`
   repetitions of the `p = Matrix.vandermondeAdiSteps n` ADI shifts produces real matrix polynomials
   `P` and `Q` satisfying
   `(P(diagonal t) * V * Q(skewShift n) - Q(diagonal t) * V * P(skewShift n)).rank ≤ 2 * q * p`.
2. **Real operator-norm contraction via complex unitary lifting and Eckart–Young bound**
   (`Matrix.singularValues_weightedVandermonde_le`): inverting `Q(diagonal t)` (positive diagonal)
   and `P(skewShift n)` (nonvanishing complex spectrum on `Matrix.skewShiftRoot n`) yields
   `‖toEuclideanCLM (Q(diagonal t)⁻¹ * P(diagonal t))‖ ≤ (1 / 3) ^ q` and
   `‖toEuclideanCLM (Q(skewShift n) * P(skewShift n)⁻¹)‖ ≤ (1 / 3) ^ q`, whence
   `(toEuclideanLin (weightedVandermonde n u t)).singularValues (2 * q * p) ≤
   (1 / 9) ^ q * (toEuclideanLin (weightedVandermonde n u t)).singularValues 0`.

## Main declarations

- `Matrix.vandermondeAdiPolyP`, `Matrix.vandermondeAdiPolyQ`,
  `Matrix.rank_vandermondeAdiPoly_displacement_le`,
  `Matrix.singularValues_weightedVandermonde_le`.
-/

open scoped Matrix Polynomial

namespace Matrix

section VandermondeDecay

/-- Composite ADI numerator polynomial `P(X) = ∏ r : Fin p, (P₀(X) - β_r Q₀(X)) ^ q`. -/
@[expose] public noncomputable def vandermondeAdiPolyP (n q : ℕ) : ℝ[X] :=
  ∏ r : Fin (vandermondeAdiSteps n),
    (vandermondeQuadP₀ n - Polynomial.C (vandermondeAdiShift n r) * vandermondeQuadQ₀) ^ q

/-- Definitional formula for `Matrix.vandermondeAdiPolyP`. -/
public theorem vandermondeAdiPolyP_def (n q : ℕ) :
    vandermondeAdiPolyP n q =
      ∏ r : Fin (vandermondeAdiSteps n),
        (vandermondeQuadP₀ n - Polynomial.C (vandermondeAdiShift n r) * vandermondeQuadQ₀) ^ q :=
  rfl

/-- Composite ADI denominator polynomial `Q(X) = ∏ r : Fin p, (P₀(X) + β_r Q₀(X)) ^ q`. -/
@[expose] public noncomputable def vandermondeAdiPolyQ (n q : ℕ) : ℝ[X] :=
  ∏ r : Fin (vandermondeAdiSteps n),
    (vandermondeQuadP₀ n + Polynomial.C (vandermondeAdiShift n r) * vandermondeQuadQ₀) ^ q

/-- Definitional formula for `Matrix.vandermondeAdiPolyQ`. -/
public theorem vandermondeAdiPolyQ_def (n q : ℕ) :
    vandermondeAdiPolyQ n q =
      ∏ r : Fin (vandermondeAdiSteps n),
        (vandermondeQuadP₀ n + Polynomial.C (vandermondeAdiShift n r) * vandermondeQuadQ₀) ^ q :=
  rfl

private lemma rank_add_le_aux {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hcard : ((A + B).rank : Cardinal) ≤ (A.rank : Cardinal) + (B.rank : Cardinal) := by
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Module.finrank_eq_rank, Module.finrank_eq_rank,
      Module.finrank_eq_rank, mulVecLin_add]
    exact LinearMap.rank_add_le A.mulVecLin B.mulVecLin
  exact_mod_cast hcard

private lemma rank_sub_le_aux {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  have hneg : (-B).rank ≤ B.rank := by
    have heq : -B = (-1 : Matrix (Fin m) (Fin m) ℝ) * B := by simp
    rw [heq]
    exact rank_mul_le_right _ _
  exact (rank_add_le_aux A (-B)).trans (Nat.add_le_add_left hneg A.rank)

private lemma rank_smul_le_aux {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).rank ≤ A.rank := by
  have heq : c • A = (c • (1 : Matrix (Fin m) (Fin m) ℝ)) * A := by simp
  rw [heq]
  exact rank_mul_le_right _ _

private lemma rank_single_adi_shift_le {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : (T * V - V * S).rank ≤ 1) (n₀ : ℕ) (β : ℝ) :
    let p_β := vandermondeQuadP₀ n₀ - Polynomial.C β * vandermondeQuadQ₀
    let q_β := vandermondeQuadP₀ n₀ + Polynomial.C β * vandermondeQuadQ₀
    (Polynomial.aeval T p_β * V * Polynomial.aeval S q_β -
      Polynomial.aeval T q_β * V * Polynomial.aeval S p_β).rank ≤ 2 := by
  intro p_β q_β
  let Δ := T * V - V * S
  let c : ℝ := 8 * β * (2 + 1 / (2 * (n₀ : ℝ) ^ 2))
  have hid : Polynomial.aeval T p_β * V * Polynomial.aeval S q_β -
      Polynomial.aeval T q_β * V * Polynomial.aeval S p_β = c • (T * Δ * S - Δ) := by
    dsimp only [p_β, q_β, Δ, c]
    rw [vandermondeQuadP₀_def, vandermondeQuadQ₀_def]
    simp only [map_sub, map_add, map_mul, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, sq]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub,
      smul_smul, Matrix.mul_assoc]
    ext l k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hid]
  refine (rank_smul_le_aux c _).trans ?_
  have h1 : (T * Δ * S).rank ≤ 1 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hV)
  exact (rank_sub_le_aux _ _).trans (add_le_add h1 hV)

private lemma rank_aeval_mul_displacement_le {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin n) ℝ)
    {f₁ g₁ f₂ g₂ : ℝ[X]} {r₁ r₂ : ℕ}
    (h₁ : (Polynomial.aeval T f₁ * V * Polynomial.aeval S g₁ -
      Polynomial.aeval T g₁ * V * Polynomial.aeval S f₁).rank ≤ r₁)
    (h₂ : (Polynomial.aeval T f₂ * V * Polynomial.aeval S g₂ -
      Polynomial.aeval T g₂ * V * Polynomial.aeval S f₂).rank ≤ r₂) :
    (Polynomial.aeval T (f₁ * f₂) * V * Polynomial.aeval S (g₁ * g₂) -
      Polynomial.aeval T (g₁ * g₂) * V * Polynomial.aeval S (f₁ * f₂)).rank ≤ r₁ + r₂ := by
  have hcomm_T : ∀ a b : ℝ[X], Polynomial.aeval T a * Polynomial.aeval T b =
      Polynomial.aeval T b * Polynomial.aeval T a := fun a b ↦ by
    rw [← map_mul, mul_comm, map_mul]
  have hcomm_S : ∀ a b : ℝ[X], Polynomial.aeval S a * Polynomial.aeval S b =
      Polynomial.aeval S b * Polynomial.aeval S a := fun a b ↦ by
    rw [← map_mul, mul_comm, map_mul]
  let A₁ := Polynomial.aeval T f₁
  let B₁ := Polynomial.aeval T g₁
  let A₂ := Polynomial.aeval T f₂
  let B₂ := Polynomial.aeval T g₂
  let C₁ := Polynomial.aeval S f₁
  let D₁ := Polynomial.aeval S g₁
  let C₂ := Polynomial.aeval S f₂
  let D₂ := Polynomial.aeval S g₂
  have hsplit : (A₁ * A₂) * V * (D₁ * D₂) - (B₁ * B₂) * V * (C₁ * C₂) =
      A₂ * (A₁ * V * D₁ - B₁ * V * C₁) * D₂ + B₁ * (A₂ * V * D₂ - B₂ * V * C₂) * C₁ := by
    have hA : A₂ * A₁ = A₁ * A₂ := hcomm_T f₂ f₁
    have hAB : A₂ * B₁ = B₁ * A₂ := hcomm_T f₂ g₁
    have hCD : C₁ * D₂ = D₂ * C₁ := hcomm_S f₁ g₂
    have hC : C₂ * C₁ = C₁ * C₂ := hcomm_S f₂ f₁
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A₂ A₁, hA, ← Matrix.mul_assoc A₂ B₁, hAB,
      ← Matrix.mul_assoc B₁ A₂, ← Matrix.mul_assoc B₁ B₂]
    simp only [Matrix.mul_assoc]
    rw [hCD, hC]
    abel
  simp only [map_mul]
  change ((A₁ * A₂) * V * (D₁ * D₂) - (B₁ * B₂) * V * (C₁ * C₂)).rank ≤ r₁ + r₂
  rw [hsplit]
  have hr₁' : (A₂ * (A₁ * V * D₁ - B₁ * V * C₁) * D₂).rank ≤ r₁ :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h₁)
  have hr₂' : (B₁ * (A₂ * V * D₂ - B₂ * V * C₂) * C₁).rank ≤ r₂ :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h₂)
  exact (rank_add_le_aux _ _).trans (add_le_add hr₁' hr₂')

private lemma rank_aeval_pow_displacement_le {m n : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) {f g : ℝ[X]} {r₀ : ℕ}
    (h : (Polynomial.aeval T f * V * Polynomial.aeval S g -
      Polynomial.aeval T g * V * Polynomial.aeval S f).rank ≤ r₀) (q : ℕ) :
    (Polynomial.aeval T (f ^ q) * V * Polynomial.aeval S (g ^ q) -
      Polynomial.aeval T (g ^ q) * V * Polynomial.aeval S (f ^ q)).rank ≤ q * r₀ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact rank_aeval_mul_displacement_le T S V ih h

/-- **Polynomial Displacement Rank Bound.** For `1 ≤ n` and any cycle count `q : ℕ`, the matrix
polynomial displacement of `V = weightedVandermonde n u t` under `(vandermondeAdiPolyP n q,
vandermondeAdiPolyQ n q)` has rank at most `2 * q * vandermondeAdiSteps n`. -/
public theorem rank_vandermondeAdiPoly_displacement_le {m n : ℕ} (hn : 1 ≤ n) (u t : Fin m → ℝ)
    (q : ℕ) :
    let V := weightedVandermonde n u t
    let P_T := Polynomial.aeval (diagonal t) (vandermondeAdiPolyP n q)
    let Q_T := Polynomial.aeval (diagonal t) (vandermondeAdiPolyQ n q)
    let P_S := Polynomial.aeval (skewShift n) (vandermondeAdiPolyP n q)
    let Q_S := Polynomial.aeval (skewShift n) (vandermondeAdiPolyQ n q)
    (P_T * V * Q_S - Q_T * V * P_S).rank ≤ 2 * q * vandermondeAdiSteps n := by
  intro V P_T Q_T P_S Q_S
  have hV := rank_diagonal_mul_weightedVandermonde_sub_mul_skewShift_le hn u t
  let fp : Fin (vandermondeAdiSteps n) → ℝ[X] := fun r ↦
    (vandermondeQuadP₀ n - Polynomial.C (vandermondeAdiShift n r) * vandermondeQuadQ₀) ^ q
  let fq : Fin (vandermondeAdiSteps n) → ℝ[X] := fun r ↦
    (vandermondeQuadP₀ n + Polynomial.C (vandermondeAdiShift n r) * vandermondeQuadQ₀) ^ q
  suffices hfin : ∀ s : Finset (Fin (vandermondeAdiSteps n)),
      (Polynomial.aeval (diagonal t) (∏ r ∈ s, fp r) * V *
          Polynomial.aeval (skewShift n) (∏ r ∈ s, fq r) -
        Polynomial.aeval (diagonal t) (∏ r ∈ s, fq r) * V *
          Polynomial.aeval (skewShift n) (∏ r ∈ s, fp r)).rank ≤ s.card * (2 * q) by
    have huniv := hfin Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, mul_comm] at huniv
    exact huniv
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons r s hrs ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm (s.card * _)]
    have hr_one := rank_single_adi_shift_le (diagonal t) (skewShift n) V hV n
      (vandermondeAdiShift n r)
    have hr_q : (Polynomial.aeval (diagonal t) (fp r) * V * Polynomial.aeval (skewShift n) (fq r) -
        Polynomial.aeval (diagonal t) (fq r) * V * Polynomial.aeval (skewShift n) (fp r)).rank ≤
        2 * q := by
      rw [mul_comm 2 q]
      exact rank_aeval_pow_displacement_le (diagonal t) (skewShift n) V hr_one q
    exact rank_aeval_mul_displacement_le (diagonal t) (skewShift n) V hr_q ih

private lemma aeval_diagonal {m : ℕ} (d : Fin m → ℝ) (f : ℝ[X]) :
    Polynomial.aeval (diagonal d) f = diagonal (fun l ↦ Polynomial.eval (d l) f) := by
  induction f using Polynomial.induction_on with
  | C a =>
    ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, diagonal, h]
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq]
    ext i j
    by_cases h : i = j <;> simp [h]
  | monomial k a _ =>
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, diagonal_pow,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    by_cases h : i = j <;> simp [h]

private lemma map_aeval_skewShift_mul_unitary (n : ℕ) (f : ℝ[X]) :
    ((Polynomial.aeval (skewShift n) f).map Complex.ofRealHom) * skewShiftUnitary n =
      skewShiftUnitary n * diagonal (fun r ↦ Polynomial.aeval (skewShiftRoot n r) f) := by
  have hpow : ∀ k : ℕ, (((skewShift n) ^ k).map Complex.ofRealHom) * skewShiftUnitary n =
      skewShiftUnitary n * diagonal (fun r ↦ (skewShiftRoot n r) ^ k) := by
    intro k
    induction k with
    | zero => simp [diagonal_one]
    | succ k ih =>
      have hmap_mul : (((skewShift n) ^ k * skewShift n).map Complex.ofRealHom) =
          (((skewShift n) ^ k).map Complex.ofRealHom) *
            ((skewShift n).map Complex.ofRealHom) := by simp
      rw [pow_succ, hmap_mul, Matrix.mul_assoc, map_skewShift_mul_skewShiftUnitary,
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc, diagonal_mul_diagonal]
      congr 2
  induction f using Polynomial.induction_on with
  | C a =>
    have hsm : ((a • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofRealHom) = (a : ℂ) • 1 := by
      ext u v; by_cases huv : u = v <;> simp [huv]
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hsm, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp [mul_diagonal, Complex.coe_algebraMap, mul_comm]
  | add p q ihp ihq =>
    have hmap_add : ((Polynomial.aeval (skewShift n) p +
        Polynomial.aeval (skewShift n) q).map Complex.ofRealHom) =
        ((Polynomial.aeval (skewShift n) p).map Complex.ofRealHom) +
          ((Polynomial.aeval (skewShift n) q).map Complex.ofRealHom) := by
      ext i j; simp
    rw [map_add, hmap_add, Matrix.add_mul, ihp, ihq, ← Matrix.mul_add]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h]
  | monomial k a _ =>
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
    have hsmul : ((a • (skewShift n) ^ (k + 1)).map Complex.ofRealHom) =
        (a : ℂ) • (((skewShift n) ^ (k + 1)).map Complex.ofRealHom) := by
      ext i j; simp
    rw [hsmul, Matrix.smul_mul, hpow (k + 1), ← Matrix.mul_smul]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, RCLike.algebraMap_eq_ofReal]

private lemma norm_toEuclideanCLM_diagonal_real_le {m : ℕ} (d : Fin m → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ l : Fin m, |d l| ≤ B) :
    ‖toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (diagonal d)‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hsq : ‖toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (diagonal d) v‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    simp only [toEuclideanCLM_apply, toLpLin_apply, mulVec_diagonal, Real.norm_eq_abs]
    calc
      |d l * v.ofLp l| ^ 2 = |d l| ^ 2 * |v.ofLp l| ^ 2 := by rw [abs_mul, mul_pow]
      _ ≤ B ^ 2 * |v.ofLp l| ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd l) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (diagonal d) v),
    mul_nonneg hB (norm_nonneg v)]

private lemma norm_toEuclideanCLM_diagonal_complex_le {n : ℕ} (d : Fin n → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ r : Fin n, ‖d r‖ ≤ B) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal d)‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hsq : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal d) v‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    simp only [toEuclideanCLM_apply, toLpLin_apply, mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd r) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal d) v),
    mul_nonneg hB (norm_nonneg v)]

private lemma norm_toEuclideanCLM_of_complex_unitary_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (U : unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hM : M.map Complex.ofRealHom =
      (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * (star U : unitaryGroup (Fin n) ℂ))
    (hd : ∀ r : Fin n, ‖d r‖ ≤ B) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  let xC : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ (x.ofLp j : ℂ))
  have hxC_norm : ‖xC‖ = ‖x‖ := by
    have hsq : ‖xC‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [xC]
    nlinarith [norm_nonneg xC, norm_nonneg x]
  have hMx_norm : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x‖ =
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofRealHom) xC‖ := by
    have hsq : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x‖ ^ 2 =
        ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofRealHom) xC‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofRealHom) xC).ofLp i) =
          ((toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x).ofLp i : ℂ) := by
        simp [toEuclideanCLM_apply, toLpLin_apply, mulVec, dotProduct, xC]
      rw [hcoord, Complex.norm_real]
    nlinarith [norm_nonneg (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x),
      norm_nonneg (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M.map Complex.ofRealHom) xC)]
  rw [hMx_norm, hM, map_mul, map_mul]
  have hU_mem := Unitary.map_mem (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) U.2
  have hUs_mem := Unitary.map_mem (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (star U).2
  change ‖(toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ))
      ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal d))
        ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) xC))‖ ≤ B * ‖x‖
  rw [ContinuousLinearMap.norm_map_of_mem_unitary hU_mem]
  have hdiag := norm_toEuclideanCLM_diagonal_complex_le d hB hd
  let yC := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
    ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) xC
  have hyC_norm : ‖yC‖ = ‖x‖ := by
    dsimp only [yC]
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hUs_mem, hxC_norm]
  calc
    ‖(toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal d)) yC‖ ≤
        ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (diagonal d)‖ * ‖yC‖ :=
      ContinuousLinearMap.le_opNorm _ yC
    _ ≤ B * ‖yC‖ := mul_le_mul_of_nonneg_right hdiag (norm_nonneg yC)
    _ = B * ‖x‖ := by rw [hyC_norm]

private lemma inv_QT_mul_PT_norm_le {m n : ℕ} (hn : 2 ≤ n) {t : Fin m → ℝ}
    (ht : ∀ l : Fin m, 0 ≤ t l ∧ t l ≤ 1) (q : ℕ) :
    ∃ Q_T_inv : Matrix (Fin m) (Fin m) ℝ,
      Q_T_inv * Polynomial.aeval (diagonal t) (vandermondeAdiPolyQ n q) = 1 ∧
      ‖toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (Q_T_inv * Polynomial.aeval (diagonal t) (vandermondeAdiPolyP n q))‖ ≤
        (1 / 3 : ℝ) ^ q := by
  let dP : Fin m → ℝ := fun l ↦ Polynomial.eval (t l) (vandermondeAdiPolyP n q)
  let dQ : Fin m → ℝ := fun l ↦ Polynomial.eval (t l) (vandermondeAdiPolyQ n q)
  have hdQ_pos : ∀ l : Fin m, 0 < dQ l := fun l ↦ by
    change 0 < (Polynomial.evalRingHom (t l)) (vandermondeAdiPolyQ n q)
    rw [vandermondeAdiPolyQ_def, map_prod]
    refine Finset.prod_pos fun r _ ↦ ?_
    rw [map_pow]
    refine pow_pos ?_ q
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    have hq0 := one_le_eval_vandermondeQuadQ₀ (ht l).1
    have hdiv := (eval_vandermondeQuadP₀_div_mem_Icc hn (ht l).1 (ht l).2).1
    have hq_pos : 0 < Polynomial.eval (t l) vandermondeQuadQ₀ := by linarith
    have hp_pos : 0 < Polynomial.eval (t l) (vandermondeQuadP₀ n) := by
      have ha : 0 < 1 / (16 * (n : ℝ) ^ 2) := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      exact (mul_pos ha hq_pos).trans_le ((le_div_iff₀ hq_pos).mp hdiv)
    have hβ := vandermondeAdiShift_pos hn r
    nlinarith
  refine ⟨diagonal (fun l ↦ (dQ l)⁻¹), ?_, ?_⟩
  · rw [aeval_diagonal, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (hdQ_pos i).ne'
    · simp [hij]
  · rw [aeval_diagonal, diagonal_mul_diagonal]
    refine norm_toEuclideanCLM_diagonal_real_le _ (by positivity) fun l ↦ ?_
    have hq_pos : 0 < Polynomial.eval (t l) vandermondeQuadQ₀ :=
      lt_of_lt_of_le zero_lt_one (one_le_eval_vandermondeQuadQ₀ (ht l).1)
    let lam : ℝ :=
      Polynomial.eval (t l) (vandermondeQuadP₀ n) / Polynomial.eval (t l) vandermondeQuadQ₀
    have hlam_mem := eval_vandermondeQuadP₀_div_mem_Icc hn (ht l).1 (ht l).2
    have hratio : (dQ l)⁻¹ * dP l =
        (∏ r : Fin (vandermondeAdiSteps n),
          (lam - vandermondeAdiShift n r) / (lam + vandermondeAdiShift n r)) ^ q := by
      have hP_eval : dP l = ∏ r : Fin (vandermondeAdiSteps n),
          (Polynomial.eval (t l) (vandermondeQuadP₀ n) -
            vandermondeAdiShift n r * Polynomial.eval (t l) vandermondeQuadQ₀) ^ q := by
        change (Polynomial.evalRingHom (t l)) (vandermondeAdiPolyP n q) = _
        rw [vandermondeAdiPolyP_def, map_prod]
        simp
      have hQ_eval : dQ l = ∏ r : Fin (vandermondeAdiSteps n),
          (Polynomial.eval (t l) (vandermondeQuadP₀ n) +
            vandermondeAdiShift n r * Polynomial.eval (t l) vandermondeQuadQ₀) ^ q := by
        change (Polynomial.evalRingHom (t l)) (vandermondeAdiPolyQ n q) = _
        rw [vandermondeAdiPolyQ_def, map_prod]
        simp
      rw [hP_eval, hQ_eval, inv_mul_eq_div, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← div_pow]
      congr 1
      dsimp only [lam]
      have hβ_pos := vandermondeAdiShift_pos hn r
      have hden_pos : 0 < Polynomial.eval (t l) (vandermondeQuadP₀ n) +
          vandermondeAdiShift n r * Polynomial.eval (t l) vandermondeQuadQ₀ := by
        have hp_nn : 0 ≤ Polynomial.eval (t l) (vandermondeQuadP₀ n) := by
          have ha : 0 ≤ 1 / (16 * (n : ℝ) ^ 2) := by positivity
          exact (mul_nonneg ha hq_pos.le).trans ((le_div_iff₀ hq_pos).mp hlam_mem.1)
        nlinarith
      field_simp [hq_pos.ne', hden_pos.ne']
    rw [hratio, abs_pow, Finset.abs_prod]
    have habs_prod : (∏ r : Fin (vandermondeAdiSteps n),
          |(lam - vandermondeAdiShift n r) / (lam + vandermondeAdiShift n r)|) =
        ∏ r : Fin (vandermondeAdiSteps n),
          |lam - vandermondeAdiShift n r| / (lam + vandermondeAdiShift n r) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hlam_pos : 0 < lam := by
        have ha : 0 < 1 / (16 * (n : ℝ) ^ 2) := by
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          positivity
        exact ha.trans_le hlam_mem.1
      rw [abs_div, abs_of_pos (add_pos hlam_pos (vandermondeAdiShift_pos hn r))]
    rw [habs_prod]
    exact pow_le_pow_left₀
      (Finset.prod_nonneg fun r _ ↦ div_nonneg (abs_nonneg _)
        (add_pos (lt_of_lt_of_le (by
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          positivity) hlam_mem.1) (vandermondeAdiShift_pos hn r)).le)
      (prod_abs_sub_div_add_vandermondeAdiShift_le hn hlam_mem) q

private lemma QS_mul_inv_PS_norm_le {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    let P_S := Polynomial.aeval (skewShift n) (vandermondeAdiPolyP n q)
    let Q_S := Polynomial.aeval (skewShift n) (vandermondeAdiPolyQ n q)
    P_S * P_S⁻¹ = 1 ∧
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q_S * P_S⁻¹)‖ ≤ (1 / 3 : ℝ) ^ q := by
  intro P_S Q_S
  let U_u : unitaryGroup (Fin n) ℂ := ⟨skewShiftUnitary n, skewShiftUnitary_mem_unitaryGroup n⟩
  let U : Matrix (Fin n) (Fin n) ℂ := skewShiftUnitary n
  have hUUh : U * Uᴴ = 1 := by
    simpa only [U, U_u, star_eq_conjTranspose] using Unitary.mul_star_self_of_mem U_u.2
  have hUhU : Uᴴ * U = 1 := by
    simpa only [U, U_u, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U_u.2
  let dP : Fin n → ℂ := fun r ↦ Polynomial.aeval (skewShiftRoot n r) (vandermondeAdiPolyP n q)
  let dQ : Fin n → ℂ := fun r ↦ Polynomial.aeval (skewShiftRoot n r) (vandermondeAdiPolyQ n q)
  have hPS_diag : P_S.map Complex.ofRealHom = U * diagonal dP * Uᴴ := by
    have hm := map_aeval_skewShift_mul_unitary n (vandermondeAdiPolyP n q)
    calc
      P_S.map Complex.ofRealHom = (P_S.map Complex.ofRealHom * U) * Uᴴ := by
        rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
      _ = U * diagonal dP * Uᴴ := by rw [hm]
  have hQS_diag : Q_S.map Complex.ofRealHom = U * diagonal dQ * Uᴴ := by
    have hm := map_aeval_skewShift_mul_unitary n (vandermondeAdiPolyQ n q)
    calc
      Q_S.map Complex.ofRealHom = (Q_S.map Complex.ofRealHom * U) * Uᴴ := by
        rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
      _ = U * diagonal dQ * Uᴴ := by rw [hm]
  have hdP_ne_and_bound : ∀ r : Fin n, dP r ≠ 0 ∧ ‖dQ r / dP r‖ ≤ (1 / 3 : ℝ) ^ q := by
    intro r
    obtain ⟨μ, hμ_mem, hPQ_root⟩ := exists_skewShiftRoot_quad_ratio_mem_Icc hn r
    have hq0_ne := aeval_skewShiftRoot_vandermondeQuadQ₀_ne_zero n r
    have hμ_pos : 0 < μ := by
      have ha : 0 < 1 / (16 * (n : ℝ) ^ 2) := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      exact ha.trans_le hμ_mem.1
    have hdP_val : dP r = ∏ s : Fin (vandermondeAdiSteps n),
        ((-(μ + vandermondeAdiShift n s) : ℝ) : ℂ) ^ q *
          (Polynomial.aeval (skewShiftRoot n r) vandermondeQuadQ₀) ^ q := by
      dsimp only [dP]
      rw [vandermondeAdiPolyP_def, map_prod]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [map_pow, map_sub, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap, hPQ_root,
        ← mul_pow]
      congr 1
      push_cast
      ring
    have hdQ_val : dQ r = ∏ s : Fin (vandermondeAdiSteps n),
        ((-μ + vandermondeAdiShift n s : ℝ) : ℂ) ^ q *
          (Polynomial.aeval (skewShiftRoot n r) vandermondeQuadQ₀) ^ q := by
      dsimp only [dQ]
      rw [vandermondeAdiPolyQ_def, map_prod]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [map_pow, map_add, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap, hPQ_root,
        ← mul_pow]
      congr 1
      push_cast
      ring
    have hdP_ne : dP r ≠ 0 := by
      rw [hdP_val]
      refine Finset.prod_ne_zero_iff.mpr fun s _ ↦ mul_ne_zero (pow_ne_zero q ?_)
        (pow_ne_zero q hq0_ne)
      exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (add_pos hμ_pos
        (vandermondeAdiShift_pos hn s)).ne')
    refine ⟨hdP_ne, ?_⟩
    have hdiv_val : dQ r / dP r =
        (((∏ s : Fin (vandermondeAdiSteps n),
          (μ - vandermondeAdiShift n s) / (μ + vandermondeAdiShift n s)) ^ q : ℝ) : ℂ) := by
      rw [hdQ_val, hdP_val, ← Finset.prod_div_distrib]
      push_cast
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hq_pow_ne : (Polynomial.aeval (skewShiftRoot n r) vandermondeQuadQ₀) ^ q ≠ 0 :=
        pow_ne_zero q hq0_ne
      have hsum_ne : ((μ : ℂ) + (vandermondeAdiShift n s : ℂ)) ≠ 0 := by
        exact_mod_cast (add_pos hμ_pos (vandermondeAdiShift_pos hn s)).ne'
      rw [mul_div_mul_right _ _ hq_pow_ne, ← div_pow]
      congr 1
      field_simp [hsum_ne]
      ring
    rw [hdiv_val, Complex.norm_real, Real.norm_eq_abs, abs_pow, Finset.abs_prod]
    have habs_eq : (∏ s : Fin (vandermondeAdiSteps n),
          |(μ - vandermondeAdiShift n s) / (μ + vandermondeAdiShift n s)|) =
        ∏ s : Fin (vandermondeAdiSteps n),
          |μ - vandermondeAdiShift n s| / (μ + vandermondeAdiShift n s) := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [abs_div, abs_of_pos (add_pos hμ_pos (vandermondeAdiShift_pos hn s))]
    rw [habs_eq]
    exact pow_le_pow_left₀
      (Finset.prod_nonneg fun s _ ↦ div_nonneg (abs_nonneg _)
        (add_pos hμ_pos (vandermondeAdiShift_pos hn s)).le)
      (prod_abs_sub_div_add_vandermondeAdiShift_le hn hμ_mem) q
  have hdet_ne : P_S.det ≠ 0 := by
    intro h0
    have hdet_C : (P_S.map Complex.ofRealHom).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    rw [hPS_diag, det_mul, det_mul, det_diagonal] at hdet_C
    have hUUh_det : U.det * Uᴴ.det = 1 := by rw [← det_mul, hUUh, det_one]
    have hprod_zero : (∏ r : Fin n, dP r) = 0 := by
      calc
        (∏ r : Fin n, dP r) = (U.det * Uᴴ.det) * ∏ r : Fin n, dP r := by rw [hUUh_det, one_mul]
        _ = U.det * (∏ r : Fin n, dP r) * Uᴴ.det := by ring
        _ = 0 := hdet_C
    exact Finset.prod_ne_zero_iff.mpr (fun r _ ↦ (hdP_ne_and_bound r).1) hprod_zero
  have hPS_inv : P_S * P_S⁻¹ = 1 := mul_nonsing_inv P_S (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hPS_inv, ?_⟩
  have hPS_inv_C : (P_S⁻¹).map Complex.ofRealHom = U * diagonal (fun r ↦ (dP r)⁻¹) * Uᴴ := by
    have hprod1 : (P_S.map Complex.ofRealHom) * (P_S⁻¹.map Complex.ofRealHom) = 1 := by
      have hm : (P_S.map Complex.ofRealHom) * (P_S⁻¹.map Complex.ofRealHom) =
          (P_S * P_S⁻¹).map Complex.ofRealHom := by simp
      rw [hm, hPS_inv]
      ext i j; simp [Matrix.one_apply]
    have hprod2 : (U * diagonal (fun r ↦ (dP r)⁻¹) * Uᴴ) * (P_S.map Complex.ofRealHom) = 1 := by
      rw [hPS_diag]
      calc
        (U * diagonal (fun r ↦ (dP r)⁻¹) * Uᴴ) * (U * diagonal dP * Uᴴ) =
            U * (diagonal (fun r ↦ (dP r)⁻¹) * (Uᴴ * U) * diagonal dP) * Uᴴ := by
          simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun r ↦ (dP r)⁻¹ * dP r) * Uᴴ := by
          rw [hUhU, Matrix.mul_one, diagonal_mul_diagonal]
        _ = 1 := by
          have h1 : (fun r ↦ (dP r)⁻¹ * dP r) = fun _ ↦ (1 : ℂ) := by
            ext r; exact inv_mul_cancel₀ (hdP_ne_and_bound r).1
          rw [h1, diagonal_one, Matrix.mul_one, hUUh]
    calc
      (P_S⁻¹).map Complex.ofRealHom =
          ((U * diagonal (fun r ↦ (dP r)⁻¹) * Uᴴ) * (P_S.map Complex.ofRealHom)) *
            (P_S⁻¹.map Complex.ofRealHom) := by rw [hprod2, Matrix.one_mul]
      _ = U * diagonal (fun r ↦ (dP r)⁻¹) * Uᴴ := by
        rw [Matrix.mul_assoc, hprod1, Matrix.mul_one]
  have hQP_diag : (Q_S * P_S⁻¹).map Complex.ofRealHom =
      (U_u : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun r ↦ dQ r / dP r) *
        (star U_u : unitaryGroup (Fin n) ℂ) := by
    have hmul_C : (Q_S * P_S⁻¹).map Complex.ofRealHom =
        (Q_S.map Complex.ofRealHom) * (P_S⁻¹.map Complex.ofRealHom) := by simp
    rw [hmul_C, hQS_diag, hPS_inv_C]
    calc
      (U * diagonal dQ * Uᴴ) * (U * diagonal (fun r ↦ (dP r)⁻¹) * Uᴴ) =
          U * (diagonal dQ * (Uᴴ * U) * diagonal (fun r ↦ (dP r)⁻¹)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = (U_u : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun r ↦ dQ r / dP r) *
            (star U_u : unitaryGroup (Fin n) ℂ) := by
        rw [hUhU, Matrix.mul_one, diagonal_mul_diagonal]
        simp only [U, U_u, Unitary.coe_star, star_eq_conjTranspose, div_eq_mul_inv]
  exact norm_toEuclideanCLM_of_complex_unitary_diag (Q_S * P_S⁻¹) U_u (fun r ↦ dQ r / dP r)
    (by positivity) hQP_diag (fun r ↦ (hdP_ne_and_bound r).2)

/-- **Exponential Singular-Value Decay for Unit-Interval Weighted Vandermonde Matrices.**
For `2 ≤ n`, any weight vector `u : Fin m → ℝ`, any node vector `t : Fin m → ℝ` in `[0, 1]`, and
every cycle count `q : ℕ`,
`(toEuclideanLin (weightedVandermonde n u t)).singularValues (2 * q * vandermondeAdiSteps n) ≤
(1 / 9 : ℝ) ^ q * (toEuclideanLin (weightedVandermonde n u t)).singularValues 0`. -/
public theorem singularValues_weightedVandermonde_le {m n : ℕ} (hn : 2 ≤ n) (u : Fin m → ℝ)
    {t : Fin m → ℝ} (ht : ∀ l : Fin m, 0 ≤ t l ∧ t l ≤ 1) (q : ℕ) :
    (toEuclideanLin (weightedVandermonde n u t)).singularValues
        (2 * q * vandermondeAdiSteps n) ≤
      (1 / 9 : ℝ) ^ q * (toEuclideanLin (weightedVandermonde n u t)).singularValues 0 := by
  let V := weightedVandermonde n u t
  let P_T := Polynomial.aeval (diagonal t) (vandermondeAdiPolyP n q)
  let Q_T := Polynomial.aeval (diagonal t) (vandermondeAdiPolyQ n q)
  let P_S := Polynomial.aeval (skewShift n) (vandermondeAdiPolyP n q)
  let Q_S := Polynomial.aeval (skewShift n) (vandermondeAdiPolyQ n q)
  obtain ⟨Q_T_inv, hQT_inv, hL_norm⟩ := inv_QT_mul_PT_norm_le hn ht q
  obtain ⟨hPS_inv, hR_norm⟩ := QS_mul_inv_PS_norm_le hn q
  let Δ := P_T * V * Q_S - Q_T * V * P_S
  have hΔ_rank : Δ.rank ≤ 2 * q * vandermondeAdiSteps n :=
    rank_vandermondeAdiPoly_displacement_le (by omega) u t q
  let R_mat : Matrix (Fin m) (Fin n) ℝ := -(Q_T_inv * Δ * P_S⁻¹)
  have hR_rank : R_mat.rank ≤ 2 * q * vandermondeAdiSteps n := by
    have hneg : R_mat = (-Q_T_inv) * Δ * P_S⁻¹ := by simp [R_mat]
    rw [hneg]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hΔ_rank)
  have hdiff : V - R_mat = (Q_T_inv * P_T) * V * (Q_S * P_S⁻¹) := by
    dsimp only [R_mat, Δ]
    rw [sub_neg_eq_add]
    calc
      V + Q_T_inv * (P_T * V * Q_S - Q_T * V * P_S) * P_S⁻¹ =
          V + ((Q_T_inv * P_T) * V * (Q_S * P_S⁻¹) -
            (Q_T_inv * Q_T) * V * (P_S * P_S⁻¹)) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Q_T_inv * P_T) * V * (Q_S * P_S⁻¹) := by
        rw [hQT_inv, hPS_inv, Matrix.one_mul, Matrix.mul_one, add_sub_cancel]
  let TV := LinearMap.toContinuousLinearMap (toEuclideanLin V)
  let TR := LinearMap.toContinuousLinearMap (toEuclideanLin R_mat)
  have hTR_rank : LinearMap.rank (TR : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≤
      ((2 * q * vandermondeAdiSteps n : ℕ) : Cardinal) := by
    change LinearMap.rank (toEuclideanLin R_mat) ≤ _
    rw [LinearMap.rank, ← Module.finrank_eq_rank, ← rank_eq_finrank_range_toEuclideanLin]
    exact_mod_cast hR_rank
  have hsv_le : (toEuclideanLin V).singularValues (2 * q * vandermondeAdiSteps n) ≤ ‖TV - TR‖ := by
    have hnn := NNReal.coe_le_coe.mpr (TV.singularValue_le_nnnorm_sub hTR_rank)
    rwa [TV.singularValue_eq_linearMap_singularValues, coe_nnNorm] at hnn
  have hcomp_eq : TV - TR =
      (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (Q_T_inv * P_T)).comp
        (TV.comp (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q_S * P_S⁻¹))) := by
    ext x l
    simp only [TV, TR, sub_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', toEuclideanCLM_apply]
    have hsub : toEuclideanLin V x - toEuclideanLin R_mat x = toEuclideanLin (V - R_mat) x := by
      rw [map_sub, LinearMap.sub_apply]
    change (toEuclideanLin V x - toEuclideanLin R_mat x).ofLp l = _
    rw [hsub, hdiff]
    simp only [toLpLin_apply]
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hnorm_le : ‖TV - TR‖ ≤ (1 / 9 : ℝ) ^ q * ‖TV‖ := by
    rw [hcomp_eq]
    let CL := toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (Q_T_inv * P_T)
    let CR := toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q_S * P_S⁻¹)
    calc
      ‖CL.comp (TV.comp CR)‖ ≤ ‖CL‖ * ‖TV.comp CR‖ := ContinuousLinearMap.opNorm_comp_le CL _
      _ ≤ ‖CL‖ * (‖TV‖ * ‖CR‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le TV CR) (norm_nonneg CL)
      _ ≤ (1 / 3 : ℝ) ^ q * (‖TV‖ * (1 / 3 : ℝ) ^ q) := by
        gcongr
      _ = ((1 / 3 : ℝ) ^ q * (1 / 3 : ℝ) ^ q) * ‖TV‖ := by ring
      _ = (1 / 9 : ℝ) ^ q * ‖TV‖ := by rw [← mul_pow]; norm_num
  have hTV_sv0 : ‖TV‖ = (toEuclideanLin V).singularValues 0 :=
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin V)
  rw [hTV_sv0] at hnorm_le
  exact hsv_le.trans hnorm_le

end VandermondeDecay

end Matrix
