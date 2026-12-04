module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Real Negative-Argument Resolvent and Isotropic Necessity for Marchenko-Pastur

This module develops real negative-argument (`z = -t`, `t > 0`) resolvent bounds,
real Sherman-Morrison rank-one perturbation identities, the leave-one-out resolvent identity
for real sample covariance matrices, real Marchenko-Pastur resolvent equations, and
Yaskov's necessary condition for the Marchenko-Pastur law under isotropic columns.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.Matrix.PosSemidef.posDef_add_smul_one_of_pos`,
  `PaperLib.Matrix.PosSemidef.quadForm_inv_add_smul_one_nonneg`,
  `PaperLib.Matrix.PosSemidef.mul_quadForm_inv_add_smul_one_le`,
  `PaperLib.Matrix.PosSemidef.trace_inv_add_smul_one_eq_integral`: real positive-definite resolvent
  `(S + t • 1)⁻¹` bounds and trace-integral identity.
* `PaperLib.Matrix.PosDef.inv_add_smul_vecMulVec`,
  `PaperLib.Matrix.PosDef.mul_quadForm_inv_add_smul_vecMulVec`,
  `PaperLib.Matrix.PosSemidef.trace_inv_add_smul_one_sub_rankOne_nonneg`,
  `PaperLib.Matrix.PosSemidef.trace_inv_add_smul_one_sub_rankOne_le`,
  `PaperLib.Matrix.sampleCovariance_leaveOneOut_resolvent_eq`: real Sherman–Morrison rank-one
  perturbation identities and the leave-one-out resolvent identity for sample covariance matrices.
* `PaperLib.ProbabilityTheory.marchenkoPastur_realResolvent_eq`,
  `PaperLib.ProbabilityTheory.tendsto_mul_realResolvent_marchenkoPastur_atTop`: real
  negative-argument Marchenko–Pastur resolvent equation and large-`t` limit.
* `PaperLib.ProbabilityTheory.integral_quadForm_of_isotropic`,
  `PaperLib.ProbabilityTheory.normSq_tendstoInMeasure_of_marchenkoPastur`: isotropic quadratic-form
  expectation and Yaskov's necessary condition for the Marchenko–Pastur law.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology Matrix BigOperators

/-! ## Section 1: Real Positive-Definite Resolvent and Sherman-Morrison Bounds -/

namespace PaperLib.Matrix

/-- Adding a positive scalar multiple of the identity to a real positive-semidefinite
matrix yields a positive-definite matrix. -/
theorem PosSemidef.posDef_add_smul_one_of_pos {n : Type*} [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (S + t • (1 : Matrix n n ℝ)).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul ht)

/-- The quadratic form of `(S + t • 1)⁻¹` is nonnegative for PSD `S` and `t > 0`. -/
theorem PosSemidef.quadForm_inv_add_smul_one_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) (u : n → ℝ) :
    0 ≤ u ⬝ᵥ ((S + t • (1 : Matrix n n ℝ))⁻¹ *ᵥ u) := by
  have hinv := (PosSemidef.posDef_add_smul_one_of_pos hS ht).inv.posSemidef
  simpa using hinv.dotProduct_mulVec_nonneg u

private lemma PosSemidef.mul_normSq_inv_mulVec_le_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) (u : n → ℝ) :
    let v := (S + t • (1 : Matrix n n ℝ))⁻¹ *ᵥ u
    t * (v ⬝ᵥ v) ≤ u ⬝ᵥ v := by
  intro v
  set A : Matrix n n ℝ := S + t • 1
  have hA : A.PosDef := PosSemidef.posDef_add_smul_one_of_pos hS ht
  have hAu : A *ᵥ v = u := by
    simp only [v, Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hSv : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by simpa using hS.dotProduct_mulVec_nonneg v
  have hAv : v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (S *ᵥ v) + t * (v ⬝ᵥ v) := by
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u v, ← hAu, hAv]
  linarith

/-- The quadratic form of `(S + t • 1)⁻¹` satisfies `t * (u ⬝ᵥ (S + t • 1)⁻¹ *ᵥ u) ≤ u ⬝ᵥ u`. -/
theorem PosSemidef.mul_quadForm_inv_add_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) (u : n → ℝ) :
    t * (u ⬝ᵥ ((S + t • (1 : Matrix n n ℝ))⁻¹ *ᵥ u)) ≤ u ⬝ᵥ u := by
  set v := (S + t • (1 : Matrix n n ℝ))⁻¹ *ᵥ u
  have hv_le : t * (v ⬝ᵥ v) ≤ u ⬝ᵥ v := PosSemidef.mul_normSq_inv_mulVec_le_quadForm hS ht u
  have hsq : 0 ≤ (u - t • v) ⬝ᵥ (u - t • v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hexp : (u - t • v) ⬝ᵥ (u - t • v) =
      u ⬝ᵥ u - 2 * t * (u ⬝ᵥ v) + t * (t * (v ⬝ᵥ v)) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v u]
    ring
  nlinarith

/-- The normalized trace of `(S + t • 1)⁻¹` equals the integral of `(x + t)⁻¹`
against the empirical spectral measure of `S`. -/
theorem PosSemidef.trace_inv_add_smul_one_eq_integral {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {S : Matrix n n ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ((Fintype.card n : ℝ)⁻¹) * (S + t • (1 : Matrix n n ℝ))⁻¹.trace =
      ∫ x, (x + t)⁻¹ ∂(S.spectralMeasure hS.isHermitian : Measure ℝ) := by
  have hunit : IsUnit (S + t • (1 : Matrix n n ℝ)) :=
    (PosSemidef.posDef_add_smul_one_of_pos hS ht).isUnit
  have hnotmem : (-t : ℝ) ∉ spectrum ℝ S := by
    rw [spectrum.mem_iff, not_not]
    have heq : algebraMap ℝ (Matrix n n ℝ) (-t) - S = -(S + t • (1 : Matrix n n ℝ)) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j
      simp [neg_smul]
      ring
    rw [heq]
    exact hunit.neg
  have htr := hS.isHermitian.trace_inv_sub_smul_one hnotmem
  have hadd : S + t • (1 : Matrix n n ℝ) = S - (-t) • (1 : Matrix n n ℝ) := by
    simp [sub_eq_add_neg, neg_smul]
  rw [hadd, htr, Matrix.integral_spectralMeasure]
  simp only [smul_eq_mul, sub_neg_eq_add, RCLike.ofReal_real_eq_id, id_eq]

/-- Real Sherman-Morrison formula for a positive-definite matrix perturbed by a
nonnegative rank-one outer product `c • vecMulVec u u`. -/
theorem PosDef.inv_add_smul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℝ) :
    (A + c • Matrix.vecMulVec u u)⁻¹ =
      A⁻¹ - (c / (1 + c * (u ⬝ᵥ (A⁻¹ *ᵥ u)))) •
        Matrix.vecMulVec (A⁻¹ *ᵥ u) (A⁻¹ *ᵥ u) := by
  set q : ℝ := u ⬝ᵥ (A⁻¹ *ᵥ u)
  set v : n → ℝ := A⁻¹ *ᵥ u
  have hq : 0 ≤ q := by simpa [q] using hA.inv.posSemidef.dotProduct_mulVec_nonneg u
  have hden : 0 < 1 + c * q := by positivity
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAv : A *ᵥ v = u := by simp only [v, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have huAinv : u ᵥ* A⁻¹ = v := by rw [← Matrix.mulVec_transpose, hAinv_symm]
  have hmul1 : A * Matrix.vecMulVec v v = Matrix.vecMulVec u v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k, A i k * (v k * v j)
        = (∑ k, A i k * v k) * v j := by rw [Finset.sum_mul]; simp_rw [mul_assoc]
      _ = u i * v j := by rw [← hAv]; rfl
  have hmul2 : Matrix.vecMulVec u u * A⁻¹ = Matrix.vecMulVec u v := by
    rw [Matrix.vecMulVec_mul, huAinv]
  have hmul3 : Matrix.vecMulVec u u * Matrix.vecMulVec v v = q • Matrix.vecMulVec u v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      q, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hright : (A + c • Matrix.vecMulVec u u) *
      (A⁻¹ - (c / (1 + c * q)) • Matrix.vecMulVec v v) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, hAAinv, hmul1, hmul2, hmul3, smul_smul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hcoeff : -(c / (1 + c * q)) + c - c * (c / (1 + c * q)) * q = 0 := by
      field_simp [hden.ne']; ring
    linear_combination Matrix.vecMulVec u v i j * hcoeff
  exact Matrix.inv_eq_right_inv hright

/-- Rank-one quadratic form identity for real Sherman-Morrison perturbation. -/
theorem PosDef.mul_quadForm_inv_add_smul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℝ) :
    c * (u ⬝ᵥ ((A + c • Matrix.vecMulVec u u)⁻¹ *ᵥ u)) =
      1 - (1 + c * (u ⬝ᵥ (A⁻¹ *ᵥ u)))⁻¹ := by
  set q : ℝ := u ⬝ᵥ (A⁻¹ *ᵥ u)
  set v : n → ℝ := A⁻¹ *ᵥ u
  have hq : 0 ≤ q := by simpa [q] using hA.inv.posSemidef.dotProduct_mulVec_nonneg u
  have hden : 0 < 1 + c * q := by positivity
  rw [PosDef.inv_add_smul_vecMulVec hA hc u]
  have hmv : Matrix.vecMulVec v v *ᵥ u = q • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ j, v i * v j * u j = (∑ j, u j * v j) * v i
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hmv, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change c * (q - c / (1 + c * q) * (q * q)) = 1 - (1 + c * q)⁻¹
  field_simp [hden.ne']
  ring

/-- Adding a nonnegative rank-one perturbation decreases the trace of `(S + t • 1)⁻¹`. -/
theorem PosSemidef.trace_inv_add_smul_one_sub_rankOne_nonneg {n : Type*} [Fintype n]
    [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) {t c : ℝ} (ht : 0 < t)
    (hc : 0 ≤ c) (u : n → ℝ) :
    0 ≤ (S + t • (1 : Matrix n n ℝ))⁻¹.trace -
      (S + c • Matrix.vecMulVec u u + t • (1 : Matrix n n ℝ))⁻¹.trace := by
  set A : Matrix n n ℝ := S + t • 1
  have hA : A.PosDef := PosSemidef.posDef_add_smul_one_of_pos hS ht
  have hrearr : S + c • Matrix.vecMulVec u u + t • (1 : Matrix n n ℝ) =
      A + c • Matrix.vecMulVec u u := by simp only [A]; abel
  rw [hrearr, PosDef.inv_add_smul_vecMulVec hA hc u, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul]
  have htr : (Matrix.vecMulVec (A⁻¹ *ᵥ u) (A⁻¹ *ᵥ u)).trace = (A⁻¹ *ᵥ u) ⬝ᵥ (A⁻¹ *ᵥ u) := by
    simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
  rw [htr, sub_sub_cancel]
  have hq : 0 ≤ u ⬝ᵥ (A⁻¹ *ᵥ u) := by simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg u
  have hv : 0 ≤ (A⁻¹ *ᵥ u) ⬝ᵥ (A⁻¹ *ᵥ u) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  positivity

/-- The trace drop of `(S + t • 1)⁻¹` under a nonnegative rank-one perturbation is
bounded above by `t⁻¹`. -/
theorem PosSemidef.trace_inv_add_smul_one_sub_rankOne_le {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (u : n → ℝ) :
    (S + t • (1 : Matrix n n ℝ))⁻¹.trace -
      (S + c • Matrix.vecMulVec u u + t • (1 : Matrix n n ℝ))⁻¹.trace ≤ t⁻¹ := by
  set A : Matrix n n ℝ := S + t • 1
  set v : n → ℝ := A⁻¹ *ᵥ u
  set q : ℝ := u ⬝ᵥ v
  have hA : A.PosDef := PosSemidef.posDef_add_smul_one_of_pos hS ht
  have hrearr : S + c • Matrix.vecMulVec u u + t • (1 : Matrix n n ℝ) =
      A + c • Matrix.vecMulVec u u := by simp only [A]; abel
  rw [hrearr, PosDef.inv_add_smul_vecMulVec hA hc u, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul]
  have htr : (Matrix.vecMulVec v v).trace = v ⬝ᵥ v := by
    simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
  rw [htr, sub_sub_cancel]
  have hq : 0 ≤ q := by simpa [q, v] using hA.inv.posSemidef.dotProduct_mulVec_nonneg u
  have hden : 0 < 1 + c * q := by positivity
  have hv_le : t * (v ⬝ᵥ v) ≤ q := PosSemidef.mul_normSq_inv_mulVec_le_quadForm hS ht u
  have hv_inv : v ⬝ᵥ v ≤ t⁻¹ * q := by
    rw [← mul_le_mul_iff_right₀ ht]
    calc t * (v ⬝ᵥ v) ≤ q := hv_le
      _ = t * (t⁻¹ * q) := by field_simp [ht.ne']
  have hfrac : c * q / (1 + c * q) ≤ 1 := (div_le_one hden).mpr (by linarith)
  calc c / (1 + c * q) * (v ⬝ᵥ v)
      ≤ c / (1 + c * q) * (t⁻¹ * q) := by gcongr
    _ = (c * q / (1 + c * q)) * t⁻¹ := by ring
    _ ≤ 1 * t⁻¹ := by gcongr
    _ = t⁻¹ := one_mul _

private lemma posSemidef_vecMulVec_self {n : Type*} [Finite n] (u : n → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j; simp [Matrix.conjTranspose, Matrix.vecMulVec_apply]
  · intro x
    have hval : star x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) * (u ⬝ᵥ x) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      calc ∑ i, x i * ∑ j, u i * u j * x j
          = ∑ i, (u i * x i) * ∑ j, u j * x j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i, u i * x i) * ∑ j, u j * x j := by rw [← Finset.sum_mul]
    rw [hval]
    exact mul_self_nonneg _

private lemma posSemidef_sum_vecMulVec {n ι : Type*} [Finite n] (s : Finset ι)
    (v : ι → n → ℝ) : (∑ j ∈ s, Matrix.vecMulVec (v j) (v j)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_vecMulVec_self (v a)).add ih

private lemma trace_vecMulVec_mul {n : Type*} [Fintype n] (u : n → ℝ) (B : Matrix n n ℝ) :
    (Matrix.vecMulVec u u * B).trace = u ⬝ᵥ (B *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  calc ∑ i, ∑ j, u i * u j * B j i
      = ∑ j, ∑ i, u i * u j * B j i := Finset.sum_comm
    _ = ∑ j, u j * ∑ i, B j i * u i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Real leave-one-out resolvent identity for `Matrix.sampleCovariance`. -/
theorem sampleCovariance_leaveOneOut_resolvent_eq
    {p N : ℕ} [Nonempty (Fin p)] (X : Matrix (Fin p) (Fin N) ℝ)
    (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    let S := Matrix.sampleCovariance X
    let S_k (k : Fin N) :=
      (1 / (N : ℝ)) • ∑ j ∈ Finset.univ.erase k,
        Matrix.vecMulVec (fun i ↦ X i j) (fun i ↦ X i j)
    1 - (p : ℝ) / (N : ℝ) +
      ((p : ℝ) / (N : ℝ)) * t * (((p : ℝ)⁻¹) * (S + t • 1)⁻¹.trace) =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (1 + (N : ℝ)⁻¹ *
          ((fun i ↦ X i k) ⬝ᵥ ((S_k k + t • 1)⁻¹ *ᵥ (fun i ↦ X i k))))⁻¹ := by
  intro S S_k
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hp_pos : 0 < (p : ℝ) := by
    have hcard : 0 < Fintype.card (Fin p) := Fintype.card_pos
    simpa [Fintype.card_fin] using (Nat.cast_pos (α := ℝ)).mpr hcard
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS_pd : (S + t • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    PosSemidef.posDef_add_smul_one_of_pos (Matrix.posSemidef_sampleCovariance X) ht
  set R : Matrix (Fin p) (Fin p) ℝ := (S + t • 1)⁻¹
  have hS_sum : S = (1 / (N : ℝ)) • ∑ k : Fin N,
      Matrix.vecMulVec (fun i ↦ X i k) (fun i ↦ X i k) := by
    ext i j
    simp only [S, Matrix.sampleCovariance_apply, Fintype.card_fin, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial]
  have hS_split : ∀ k : Fin N,
      S = S_k k + (N : ℝ)⁻¹ • Matrix.vecMulVec (fun i ↦ X i k) (fun i ↦ X i k) := by
    intro k
    rw [hS_sum]
    have hsum := Finset.add_sum_erase Finset.univ
      (fun j : Fin N ↦ Matrix.vecMulVec (fun i ↦ X i j) (fun i ↦ X i j)) (Finset.mem_univ k)
    rw [← hsum, smul_add, add_comm]
    simp only [S_k, one_div]
  have hSR : S * R = 1 - t • R := by
    have hmul : (S + t • (1 : Matrix (Fin p) (Fin p) ℝ)) * R = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit)
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hmul
    exact eq_sub_of_add_eq hmul
  have htr_lhs : (S * R).trace = (p : ℝ) - t * R.trace := by
    rw [hSR, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, Fintype.card_fin, smul_eq_mul]
  have htr_rhs : (S * R).trace = ∑ k : Fin N,
      (1 - (1 + (N : ℝ)⁻¹ *
        ((fun i ↦ X i k) ⬝ᵥ ((S_k k + t • 1)⁻¹ *ᵥ (fun i ↦ X i k))))⁻¹) := by
    rw [hS_sum, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_div, trace_vecMulVec_mul]
    have hSk_psd : (S_k k).PosSemidef := (posSemidef_sum_vecMulVec _ _).smul (by positivity)
    have hSk_pd : (S_k k + t • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
      PosSemidef.posDef_add_smul_one_of_pos hSk_psd ht
    have hR_eq : R = (S_k k + t • 1 + (N : ℝ)⁻¹ •
        Matrix.vecMulVec (fun i ↦ X i k) (fun i ↦ X i k))⁻¹ := by
      simp only [R]; congr 1; rw [hS_split k]; abel
    rw [hR_eq]
    exact PosDef.mul_quadForm_inv_add_smul_vecMulVec hSk_pd (inv_nonneg.mpr hN_pos.le) _
  have hcomb : (p : ℝ) - t * R.trace = (N : ℝ) - ∑ k : Fin N,
      (1 + (N : ℝ)⁻¹ *
        ((fun i ↦ X i k) ⬝ᵥ ((S_k k + t • 1)⁻¹ *ᵥ (fun i ↦ X i k))))⁻¹ := by
    rw [← htr_lhs, htr_rhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_eq : ∑ k : Fin N,
      (1 + (N : ℝ)⁻¹ *
        ((fun i ↦ X i k) ⬝ᵥ ((S_k k + t • 1)⁻¹ *ᵥ (fun i ↦ X i k))))⁻¹ =
      (N : ℝ) - (p : ℝ) + t * R.trace := by linarith
  rw [hsum_eq]
  field_simp [hp_pos.ne', hN_pos.ne']

end PaperLib.Matrix

/-! ## Section 2: Real Marchenko-Pastur Resolvent at Negative Arguments -/

namespace PaperLib.ProbabilityTheory

open PaperLib.Matrix

/-- Real negative-argument resolvent identity for the Marchenko-Pastur distribution:
for `y ≥ 0` and `t > 0`, `m(t) = ∫ (x + t)⁻¹ dμ_y(x)` satisfies
`1 - y + y * t * m(t) = (1 + y * m(t))⁻¹`. -/
theorem marchenkoPastur_realResolvent_eq (y : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    let m := ∫ x, (x + t)⁻¹ ∂(TauCeti.Probability.marchenkoPastur y)
    1 - (y : ℝ) + (y : ℝ) * t * m = (1 + (y : ℝ) * m)⁻¹ := by
  intro m
  set μ : Measure ℝ := TauCeti.Probability.marchenkoPastur y
  have hnotmem : ((-t : ℝ) : ℂ) ∉ ((↑) : ℝ → ℂ) '' μ.support := by
    rintro ⟨x, hx, hxeq⟩
    have hx_real : x = -t := Complex.ofReal_injective hxeq
    have hx_nonneg : 0 ≤ x := (TauCeti.Probability.support_marchenkoPastur_subset_Icc y hx).1
    linarith
  have hquad :=
    TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero (y := y) hnotmem
  have hres_eq : resolventTransform μ ((-t : ℝ) : ℂ) = (m : ℂ) := by
    rw [resolventTransform_apply]
    have hpt : ∀ x : ℝ, resolvent ((-t : ℝ) : ℂ) (x : ℝ) = (((x + t)⁻¹ : ℝ) : ℂ) := fun x ↦ by
      simp only [resolvent, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_neg,
        sub_neg_eq_add, Ring.inverse_eq_inv', Complex.coe_algebraMap]
    simp_rw [hpt]
    exact integral_ofReal
  rw [hres_eq] at hquad
  have hquad_real : (y : ℝ) * (-t) * (m * m) + (-t + (y : ℝ) - 1) * m + 1 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa [Complex.ofReal_neg] using hquad
  have hm_nonneg : 0 ≤ m := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [TauCeti.Probability.ae_nonneg_marchenkoPastur y] with x hx
    positivity
  have hden : 0 < 1 + (y : ℝ) * m := by positivity
  have hprod : (1 - (y : ℝ) + (y : ℝ) * t * m) * (1 + (y : ℝ) * m) - 1 =
      -(y : ℝ) * ((y : ℝ) * (-t) * (m * m) + (-t + (y : ℝ) - 1) * m + 1) := by ring
  rw [hquad_real, mul_zero] at hprod
  field_simp [hden.ne']
  linarith

/-- As `t → ∞`, `t * ∫ (x + t)⁻¹ dμ_y(x) → 1` for the Marchenko-Pastur distribution `μ_y`. -/
theorem tendsto_mul_realResolvent_marchenkoPastur_atTop (y : ℝ≥0) :
    Tendsto (fun t : ℝ ↦ t * ∫ x, (x + t)⁻¹ ∂(TauCeti.Probability.marchenkoPastur y))
      atTop (𝓝 1) := by
  set μ : Measure ℝ := TauCeti.Probability.marchenkoPastur y
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_marchenkoPastur y
  have hrew : (fun t : ℝ ↦ t * ∫ x, (x + t)⁻¹ ∂μ) = fun t : ℝ ↦ ∫ x, t * (x + t)⁻¹ ∂μ := by
    ext t; rw [integral_const_mul]
  rw [hrew, show (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂μ by simp [integral_const, probReal_univ]]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const (1 : ℝ)) ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun t _ ↦
      (Measurable.const_mul (measurable_id.add_const t).inv t).aestronglyMeasurable⟩
  · refine Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    filter_upwards [TauCeti.Probability.ae_nonneg_marchenkoPastur y] with x hx
    have hpos : 0 < x + t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one hpos]
    linarith
  · filter_upwards [TauCeti.Probability.ae_nonneg_marchenkoPastur y] with x hx
    have hdiv : Tendsto (fun t : ℝ ↦ (x / t + 1)⁻¹) atTop (𝓝 ((0 + 1)⁻¹ : ℝ)) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).inv₀ (by norm_num)
    simp only [zero_add, inv_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hxt : x + t ≠ 0 := by linarith
    field_simp [ht.ne', hxt]

/-! ## Section 3: Isotropic Quadratic Forms and Necessity for Marchenko-Pastur -/

/-- For an isotropic random vector `x` (square-integrable coordinates with `E[x_i x_j] = δ_{ij}`),
the quadratic form `x ⬝ᵥ (A *ᵥ x)` is integrable and has expectation `A.trace`. -/
theorem integral_quadForm_of_isotropic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {x : Ω → Fin p → ℝ}
    (hx_meas : Measurable x)
    (hx_sq_int : ∀ i, Integrable (fun ω ↦ x ω i ^ 2) P)
    (hx_cov : ∀ i j, ∫ ω, x ω i * x ω j ∂P = if i = j then 1 else 0)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    Integrable (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) P ∧
      ∫ ω, x ω ⬝ᵥ (A *ᵥ x ω) ∂P = A.trace := by
  have hpair_int : ∀ i j : Fin p, Integrable (fun ω ↦ x ω i * x ω j) P := by
    intro i j
    refine (((hx_sq_int i).add (hx_sq_int j)).div_const 2).mono'
      (((measurable_pi_apply i).comp hx_meas).mul
        ((measurable_pi_apply j).comp hx_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (x ω i - x ω j), sq_nonneg (x ω i + x ω j)]
  have hexp : (fun ω ↦ x ω ⬝ᵥ (A *ᵥ x ω)) =
      fun ω ↦ ∑ i : Fin p, ∑ j : Fin p, A i j * (x ω i * x ω j) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  refine ⟨integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hpair_int i j).const_mul (A i j), ?_⟩
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hpair_int i j).const_mul (A i j)]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hpair_int _ j).const_mul _,
    integral_const_mul, hx_cov]
  simp [Matrix.trace, Matrix.diag]

private lemma cast_pos_of_nonempty_fin {p : ℕ} [Nonempty (Fin p)] : 0 < (p : ℝ) := by
  have hcard : 0 < Fintype.card (Fin p) := Fintype.card_pos
  simpa [Fintype.card_fin] using (Nat.cast_pos (α := ℝ)).mpr hcard

private noncomputable def colLeaveOneOut {p N : ℕ} (M : Fin N → Fin p → ℝ) (k : Fin N) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 / (N : ℝ)) • ∑ j ∈ Finset.univ.erase k, Matrix.vecMulVec (M j) (M j)

private lemma posSemidef_colLeaveOneOut {p N : ℕ} (M : Fin N → Fin p → ℝ) (k : Fin N) :
    (colLeaveOneOut M k).PosSemidef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact (Matrix.posSemidef_sum_vecMulVec _ _).smul (by positivity)

private lemma sampleCovariance_split_col {p N : ℕ} (X : Matrix (Fin p) (Fin N) ℝ) (k : Fin N) :
    Matrix.sampleCovariance X =
      colLeaveOneOut (fun j i ↦ X i j) k +
        (N : ℝ)⁻¹ • Matrix.vecMulVec (fun i ↦ X i k) (fun i ↦ X i k) := by
  ext r c
  simp only [Matrix.sampleCovariance_apply, Fintype.card_fin, colLeaveOneOut,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, star_trivial, one_div]
  rw [← mul_add, add_comm]
  congr 1
  exact (Finset.add_sum_erase Finset.univ
    (fun j : Fin N ↦ X r j * X c j) (Finset.mem_univ k)).symm

private lemma measurable_matrix_entry {p q : ℕ} (i : Fin p) (j : Fin q) :
    Measurable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) :=
  (measurable_pi_apply j).comp
    (measurable_pi_apply i : Measurable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i))

private lemma measurable_matrix_det {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.det) := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul
    (Finset.measurable_prod _ fun i _ ↦ measurable_matrix_entry (σ i) i) _

private lemma measurable_matrix_inv {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) := by
  have hadj : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.adjugate) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      have hupd : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦
          Matrix.updateRow A j (Pi.single i 1)) :=
        measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ by
          by_cases hr : r = j
          · subst hr; simp only [Matrix.updateRow_self]; exact measurable_const
          · simp only [Matrix.updateRow_ne hr]; exact measurable_matrix_entry r c
      simpa [Matrix.adjugate_apply, Function.comp_def] using measurable_matrix_det.comp hupd
  have hinv_eq : (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) =
      fun A ↦ A.det⁻¹ • A.adjugate := by
    ext A; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_matrix_det.inv.mul ((measurable_matrix_entry i j).comp hadj)

private lemma measurable_add_smul_one {p : ℕ} (t : ℝ) :
    Measurable (fun S : Matrix (Fin p) (Fin p) ℝ ↦
      S + t • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_matrix_entry i j).add_const _

private lemma measurable_colLeaveOneOut {p N : ℕ} (k : Fin N) :
    Measurable (fun M : Fin N → Fin p → ℝ ↦ colLeaveOneOut M k) :=
  measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ by
    simp only [colLeaveOneOut, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    refine Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦ ?_) _
    have hj : Measurable (fun M : Fin N → Fin p → ℝ ↦ M j) := measurable_pi_apply j
    exact ((measurable_pi_apply r).comp hj).mul ((measurable_pi_apply c).comp hj)

private lemma measurable_sampleCovariance {p N : ℕ} :
    Measurable (fun M : Matrix (Fin p) (Fin N) ℝ ↦ Matrix.sampleCovariance M) :=
  measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ by
    simp only [Matrix.sampleCovariance_apply, Fintype.card_fin, smul_eq_mul, star_trivial]
    exact Measurable.const_mul
      (Finset.measurable_sum _ fun k _ ↦
        (measurable_matrix_entry r k).mul (measurable_matrix_entry c k)) _

private lemma measurable_trace_inv_add_smul_one {p : ℕ} (t : ℝ) :
    Measurable (fun S : Matrix (Fin p) (Fin p) ℝ ↦
      (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.trace) :=
  Finset.measurable_sum _ fun i _ ↦
    (measurable_matrix_entry i i).comp (measurable_matrix_inv.comp (measurable_add_smul_one t))

private lemma measurable_quadForm_inv_add_smul_one {p : ℕ} (t : ℝ) :
    Measurable (fun P : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
      P.2 ⬝ᵥ ((P.1 + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ P.2)) := by
  have hR : Measurable (fun P : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
      (P.1 + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹) :=
    measurable_matrix_inv.comp ((measurable_add_smul_one t).comp measurable_fst)
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_snd).mul
      (Finset.measurable_sum _ fun j _ ↦
        ((measurable_matrix_entry i j).comp hR).mul
          ((measurable_pi_apply j).comp measurable_snd))

private lemma aemeasurable_matrix_of_cols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p N : ℕ} {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX : ∀ k : Fin N, AEMeasurable (fun ω i ↦ X ω i k) P) : AEMeasurable X P :=
  AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun k ↦
    (measurable_pi_apply i).comp_aemeasurable (hX k)

private lemma integrable_inv_one_add_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_ae : AEMeasurable f P) (hf_nn : ∀ ω, 0 ≤ f ω) :
    Integrable (fun ω ↦ (1 + f ω)⁻¹) P :=
  (integrable_const (1 : ℝ)).mono' ((aemeasurable_const.add hf_ae).inv).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hf_nn ω])]
      exact inv_le_one_of_one_le₀ (by linarith [hf_nn ω]))

private lemma measure_ge_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    {a b : ℝ} (ha : 0 < a) (hint : ∫ ω, f ω ∂P ≤ a * b) :
    P {ω | a ≤ f ω} ≤ ENNReal.ofReal b := by
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hf_nn) hf_int a
  have hreal : P.real {ω | a ≤ f ω} ≤ b := le_of_mul_le_mul_left (hmark.trans hint) ha
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma abs_inv_add_smul_one_entry_le {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) (i j : Fin p) :
    |(S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ i j| ≤ t⁻¹ := by
  set R : Matrix (Fin p) (Fin p) ℝ := (S + t • 1)⁻¹
  have hR_symm : R i j = R j i := by
    have hH := (PosSemidef.posDef_add_smul_one_of_pos hS ht).inv.isHermitian
    simpa [Matrix.conjTranspose] using congr_fun (congr_fun hH.eq j) i
  have hq_single : ∀ r s : Fin p,
      Pi.single r (1 : ℝ) ⬝ᵥ (R *ᵥ Pi.single s 1) = R r s := fun r s ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdiag : ∀ r : Fin p, R r r ≤ t⁻¹ := by
    intro r
    have hle := PosSemidef.mul_quadForm_inv_add_smul_one_le hS ht (Pi.single r 1)
    have hu : Pi.single r (1 : ℝ) ⬝ᵥ Pi.single r 1 = 1 := by simp [dotProduct, Pi.single_apply]
    rw [hq_single r r, hu] at hle
    rw [← mul_le_mul_iff_right₀ ht]
    calc t * R r r ≤ 1 := hle
      _ = t * t⁻¹ := (mul_inv_cancel₀ ht.ne').symm
  have hsub := PosSemidef.quadForm_inv_add_smul_one_nonneg hS ht (Pi.single i 1 - Pi.single j 1)
  have hadd := PosSemidef.quadForm_inv_add_smul_one_nonneg hS ht (Pi.single i 1 + Pi.single j 1)
  have hsub_val : (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
      (R *ᵥ (Pi.single i 1 - Pi.single j 1)) = R i i - 2 * R i j + R j j := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hq_single, hq_single, hq_single, hq_single, hR_symm]; ring
  have hadd_val : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
      (R *ᵥ (Pi.single i 1 + Pi.single j 1)) = R i i + 2 * R i j + R j j := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hq_single, hq_single, hq_single, hq_single, hR_symm]; ring
  rw [hsub_val] at hsub
  rw [hadd_val] at hadd
  rw [abs_le]
  constructor <;> linarith [hdiag i, hdiag j]

private lemma trace_inv_add_smul_one_bounds {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) :
    0 ≤ (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.trace ∧
      (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.trace ≤ (p : ℝ) * t⁻¹ := by
  set R : Matrix (Fin p) (Fin p) ℝ := (S + t • 1)⁻¹
  constructor
  · simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have h := PosSemidef.quadForm_inv_add_smul_one_nonneg hS ht (Pi.single i 1)
    have hq : Pi.single i (1 : ℝ) ⬝ᵥ (R *ᵥ Pi.single i 1) = R i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [← hq]
  · calc ∑ i : Fin p, R i i
        ≤ ∑ _i : Fin p, t⁻¹ := Finset.sum_le_sum fun i _ ↦
          (le_abs_self _).trans (abs_inv_add_smul_one_entry_le hS ht i i)
      _ = (p : ℝ) * t⁻¹ := by simp

private lemma inv_card_mul_trace_bounds {p : ℕ} [Nonempty (Fin p)]
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) :
    0 ≤ (p : ℝ)⁻¹ * (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.trace ∧
      (p : ℝ)⁻¹ * (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.trace ≤ t⁻¹ := by
  have hp : 0 < (p : ℝ) := cast_pos_of_nonempty_fin
  have hb := trace_inv_add_smul_one_bounds hS ht
  refine ⟨mul_nonneg (inv_nonneg.mpr hp.le) hb.1, ?_⟩
  calc (p : ℝ)⁻¹ * _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) * t⁻¹) :=
        mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr hp.le)
    _ = t⁻¹ := by field_simp [hp.ne']

private lemma trace_leaveOneOut_sub_sampleCov_bounds {p N : ℕ} (X : Matrix (Fin p) (Fin N) ℝ)
    (k : Fin N) {t : ℝ} (ht : 0 < t) :
    0 ≤ (colLeaveOneOut (fun j i ↦ X i j) k + t • 1)⁻¹.trace -
        (Matrix.sampleCovariance X + t • 1)⁻¹.trace ∧
      (colLeaveOneOut (fun j i ↦ X i j) k + t • 1)⁻¹.trace -
        (Matrix.sampleCovariance X + t • 1)⁻¹.trace ≤ t⁻¹ := by
  rw [sampleCovariance_split_col X k]
  have hS := posSemidef_colLeaveOneOut (fun j i ↦ X i j) k
  exact ⟨PosSemidef.trace_inv_add_smul_one_sub_rankOne_nonneg hS ht
      (inv_nonneg.mpr (Nat.cast_nonneg N)) _,
    PosSemidef.trace_inv_add_smul_one_sub_rankOne_le hS ht
      (inv_nonneg.mpr (Nat.cast_nonneg N)) _⟩

private lemma algebraic_resolvent_diff_identity {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + u)⁻¹ - (1 + v)⁻¹ + (u - v) / (1 + v) ^ 2 =
      (u - v) ^ 2 / ((1 + u) * (1 + v) ^ 2) := by
  have hu1 : (1 + u) ≠ 0 := by linarith
  have hv1 : (1 + v) ≠ 0 := by linarith
  field_simp [hu1, hv1]; ring

private lemma quad_diff_div_ge {u v C ε : ℝ} (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvC : v ≤ C)
    (hε : 0 < ε) (hge : ε ≤ |u - v|) :
    ε ^ 2 / ((1 + C + ε) * (1 + C) ^ 2) ≤ (u - v) ^ 2 / ((1 + u) * (1 + v) ^ 2) := by
  have h1u : 0 < 1 + u := by linarith
  have h1v : 0 < 1 + v := by linarith
  have h1C : 0 < 1 + C := by linarith
  have hstep1 : ε ^ 2 / (1 + v + ε) ≤ (u - v) ^ 2 / (1 + u) := by
    have h1ve : 0 < 1 + v + ε := by linarith
    rw [div_le_div_iff₀ h1ve h1u]
    by_cases huv : u ≤ v
    · have habs : ε ≤ v - u := by rw [abs_of_nonpos (sub_nonpos.mpr huv)] at hge; linarith
      have hsq : ε ^ 2 ≤ (u - v) ^ 2 := by nlinarith
      nlinarith
    · push Not at huv
      have hd : ε ≤ u - v := by rw [abs_of_pos (sub_pos.mpr huv)] at hge; exact hge
      have hnn : 0 ≤ ((u - v) - ε) * (((u - v) + ε) * (1 + v) + (u - v) * ε) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith [show (u - v) ^ 2 * (1 + v + ε) - ε ^ 2 * (1 + u) =
        ((u - v) - ε) * (((u - v) + ε) * (1 + v) + (u - v) * ε) by ring]
  have hstep2 : ε ^ 2 / (1 + C + ε) ≤ ε ^ 2 / (1 + v + ε) := by gcongr
  have hmain : ε ^ 2 / (1 + C + ε) / (1 + C) ^ 2 ≤ (u - v) ^ 2 / (1 + u) / (1 + v) ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1v) (by nlinarith)).trans
      (div_le_div_of_nonneg_right (hstep2.trans hstep1) (sq_nonneg _))
  simpa only [div_div] using hmain

private noncomputable def realResolventBCF (t : ℝ) (ht : 0 < t) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ (max x 0 + t)⁻¹,
      Continuous.inv₀ ((continuous_id.max continuous_const).add continuous_const)
        fun x ↦ by linarith [le_max_right x 0]⟩
    t⁻¹
    fun x y ↦ by
      have hx0 : 0 ≤ (max x 0 + t)⁻¹ := by have := le_max_right x 0; positivity
      have hy0 : 0 ≤ (max y 0 + t)⁻¹ := by have := le_max_right y 0; positivity
      have hx1 : (max x 0 + t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith [le_max_right x 0])
      have hy1 : (max y 0 + t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith [le_max_right y 0])
      change dist (max x 0 + t)⁻¹ (max y 0 + t)⁻¹ ≤ t⁻¹
      rw [Real.dist_eq, abs_le]; constructor <;> linarith

private lemma integral_realResolventBCF_spectralMeasure {p : ℕ} [Nonempty (Fin p)]
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ∫ x, realResolventBCF t ht x ∂(S.spectralMeasure hS.isHermitian : Measure ℝ) =
      ((p : ℝ)⁻¹) * (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.trace := by
  have hcongr : ∫ x, realResolventBCF t ht x ∂(S.spectralMeasure hS.isHermitian : Measure ℝ) =
      ∫ x, (x + t)⁻¹ ∂(S.spectralMeasure hS.isHermitian : Measure ℝ) :=
    integral_congr_ae (hS.ae_mem_Ici_spectralMeasure.mono fun x hx ↦ by
      change (max x 0 + t)⁻¹ = (x + t)⁻¹; rw [max_eq_left hx])
  rw [hcongr, ← PosSemidef.trace_inv_add_smul_one_eq_integral hS ht]; simp [Fintype.card_fin]

private lemma integral_realResolventBCF_marchenkoPastur (y : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    ∫ x, realResolventBCF t ht x ∂(TauCeti.Probability.marchenkoPastur y) =
      ∫ x, (x + t)⁻¹ ∂(TauCeti.Probability.marchenkoPastur y) :=
  integral_congr_ae ((TauCeti.Probability.ae_nonneg_marchenkoPastur y).mono fun x hx ↦ by
    change (max x 0 + t)⁻¹ = (x + t)⁻¹; rw [max_eq_left hx])

private lemma indepFun_col_leaveOneOut {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p N : ℕ} {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX_indep : iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin p) ↦ X ω i k) P)
    (hX_aemeas : ∀ k : Fin N, AEMeasurable (fun (ω : Ω) (i : Fin p) ↦ X ω i k) P)
    (k : Fin N) :
    IndepFun (fun ω ↦ colLeaveOneOut (fun j i ↦ X ω i j) k) (fun ω i ↦ X ω i k) P := by
  let s : Finset (Fin N) := Finset.univ.erase k
  let s' : Finset (Fin N) := {k}
  let f : (s → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ :=
    fun M ↦ (1 / (N : ℝ)) • ∑ j : s, Matrix.vecMulVec (M j) (M j)
  let g : (s' → Fin p → ℝ) → Fin p → ℝ := fun M ↦ M ⟨k, Finset.mem_singleton_self k⟩
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ by
      simp only [f, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      refine Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦ ?_) _
      have hj : Measurable (fun M : s → Fin p → ℝ ↦ M j) := measurable_pi_apply j
      exact ((measurable_pi_apply r).comp hj).mul ((measurable_pi_apply c).comp hj)
  have hcomp := (hX_indep.indepFun_finset₀ s s' (by simp [s, s']) hX_aemeas).comp hf_meas
    (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : s') : Measurable g)
  have hfeq : (f ∘ fun ω (j : s) ↦ fun i ↦ X ω i j.1) =
      fun ω ↦ colLeaveOneOut (fun j i ↦ X ω i j) k := by
    ext ω r c
    simp only [Function.comp_apply, f, colLeaveOneOut, s, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    congr 1; exact Finset.sum_coe_sort (Finset.univ.erase k) (fun j ↦ X ω r j * X ω c j)
  rwa [hfeq] at hcomp

private lemma integral_col_pair_of_ident {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {x y : Ω → Fin p → ℝ} (hx_meas : Measurable x)
    (hx_sq_int : ∀ i, Integrable (fun ω ↦ x ω i ^ 2) P)
    (hx_cov : ∀ i j, ∫ ω, x ω i * x ω j ∂P = if i = j then 1 else 0)
    (hident : IdentDistrib y x P P) (i j : Fin p) :
    Integrable (fun ω ↦ y ω i * y ω j) P ∧
      ∫ ω, y ω i * y ω j ∂P = if i = j then 1 else 0 := by
  have hφ : Measurable (fun v : Fin p → ℝ ↦ v i * v j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hident' := hident.comp hφ
  have hx_int : Integrable (fun ω ↦ x ω i * x ω j) P :=
    (((hx_sq_int i).add (hx_sq_int j)).div_const 2).mono' (hφ.comp hx_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
        constructor <;> nlinarith [sq_nonneg (x ω i - x ω j), sq_nonneg (x ω i + x ω j)])
  exact ⟨hident'.integrable_iff.mpr hx_int, hident'.integral_eq.trans (hx_cov i j)⟩

private lemma integral_leaveOneOut_weighted_quadForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p N : ℕ} {x : Ω → Fin p → ℝ}
    (hx_meas : Measurable x) (hx_sq_int : ∀ i, Integrable (fun ω ↦ x ω i ^ 2) P)
    (hx_cov : ∀ i j, ∫ ω, x ω i * x ω j ∂P = if i = j then 1 else 0)
    {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX_indep : iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin p) ↦ X ω i k) P)
    (hX_ident : ∀ k : Fin N, IdentDistrib (fun (ω : Ω) (i : Fin p) ↦ X ω i k) x P P)
    (k : Fin N) {t : ℝ} (ht : 0 < t)
    (w : Matrix (Fin p) (Fin p) ℝ → ℝ) (hw_meas : Measurable w)
    (hw_bdd : ∃ C : ℝ, ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosSemidef → |w S| ≤ C) :
    Integrable (fun ω ↦ w (colLeaveOneOut (fun j i ↦ X ω i j) k) *
        ((fun i ↦ X ω i k) ⬝ᵥ
          ((colLeaveOneOut (fun j i ↦ X ω i j) k + t • 1)⁻¹ *ᵥ (fun i ↦ X ω i k)))) P ∧
      ∫ ω, w (colLeaveOneOut (fun j i ↦ X ω i j) k) *
        ((fun i ↦ X ω i k) ⬝ᵥ
          ((colLeaveOneOut (fun j i ↦ X ω i j) k + t • 1)⁻¹ *ᵥ (fun i ↦ X ω i k))) ∂P =
        ∫ ω, w (colLeaveOneOut (fun j i ↦ X ω i j) k) *
          (colLeaveOneOut (fun j i ↦ X ω i j) k + t • 1)⁻¹.trace ∂P := by
  set S_k : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω ↦ colLeaveOneOut (fun j i ↦ X ω i j) k
  set R_k : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω ↦ (S_k ω + t • 1)⁻¹
  have hX_ae : ∀ j : Fin N, AEMeasurable (fun ω i ↦ X ω i j) P :=
    fun j ↦ (hX_ident j).aemeasurable_fst
  have hSk_ae := (measurable_colLeaveOneOut k).comp_aemeasurable (AEMeasurable.of_eval hX_ae)
  have hind := indepFun_col_leaveOneOut hX_indep hX_ae k
  rcases hw_bdd with ⟨C, hC⟩
  have hf1_meas : ∀ i j : Fin p, Measurable (fun S : Matrix (Fin p) (Fin p) ℝ ↦
      w S * (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ i j) := fun i j ↦
    hw_meas.mul ((measurable_matrix_entry i j).comp
      (measurable_matrix_inv.comp (measurable_add_smul_one t)))
  have hterm_indep : ∀ i j : Fin p,
      IndepFun (fun ω ↦ w (S_k ω) * R_k ω i j) (fun ω ↦ X ω i k * X ω j k) P := fun i j ↦
    hind.comp (hf1_meas i j) ((measurable_pi_apply i).mul (measurable_pi_apply j))
  have hterm_ae1 : ∀ i j : Fin p, AEMeasurable (fun ω ↦ w (S_k ω) * R_k ω i j) P :=
    fun i j ↦ (hf1_meas i j).comp_aemeasurable hSk_ae
  have hterm_bdd1 : ∀ i j : Fin p, ∀ ω, |w (S_k ω) * R_k ω i j| ≤ |C| * t⁻¹ := fun i j ω ↦ by
    have hpsd : (S_k ω).PosSemidef := posSemidef_colLeaveOneOut _ k
    rw [abs_mul]
    exact mul_le_mul ((hC (S_k ω) hpsd).trans (le_abs_self C))
      (abs_inv_add_smul_one_entry_le hpsd ht i j) (abs_nonneg _) (abs_nonneg _)
  have hterm_int1 : ∀ i j : Fin p, Integrable (fun ω ↦ w (S_k ω) * R_k ω i j) P := fun i j ↦
    (integrable_const (|C| * t⁻¹)).mono' (hterm_ae1 i j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hterm_bdd1 i j ω)
  have hpair := fun i j ↦ integral_col_pair_of_ident hx_meas hx_sq_int hx_cov (hX_ident k) i j
  have hprod_int : ∀ i j : Fin p,
      Integrable (fun ω ↦ (w (S_k ω) * R_k ω i j) * (X ω i k * X ω j k)) P := fun i j ↦
    ((hpair i j).1.norm.const_mul (|C| * t⁻¹)).mono'
      ((hterm_ae1 i j).aestronglyMeasurable.mul (hpair i j).1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hterm_bdd1 i j ω) (abs_nonneg _))
  have hexp : (fun ω ↦ w (S_k ω) *
      ((fun i ↦ X ω i k) ⬝ᵥ (R_k ω *ᵥ (fun i ↦ X ω i k)))) =
      fun ω ↦ ∑ i : Fin p, ∑ j : Fin p, (w (S_k ω) * R_k ω i j) * (X ω i k * X ω j k) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  have hinner : ∀ i : Fin p,
      ∫ ω, (∑ j : Fin p, (w (S_k ω) * R_k ω i j) * (X ω i k * X ω j k)) ∂P =
        ∫ ω, w (S_k ω) * R_k ω i i ∂P := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hprod_int i j]
    simp_rw [fun j ↦ (hterm_indep i j).integral_fun_mul_eq_mul_integral
      (hterm_ae1 i j).aestronglyMeasurable (hpair i j).1.aestronglyMeasurable,
      fun j ↦ (hpair i j).2]
    simp
  simp_rw [hinner]
  rw [← integral_finsetSum _ fun i _ ↦ hterm_int1 i i]
  congr 1; ext ω; simp [Matrix.trace, Matrix.diag, Finset.mul_sum, S_k, R_k]

private noncomputable def quadErrorOfCols {p N : ℕ} (t : ℝ) (k : Fin N)
    (M : Fin N → Fin p → ℝ) : ℝ :=
  let R := (colLeaveOneOut M k + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹
  let u := (N : ℝ)⁻¹ * (M k ⬝ᵥ (R *ᵥ M k))
  let v := (N : ℝ)⁻¹ * R.trace
  (u - v) ^ 2 / ((1 + u) * (1 + v) ^ 2)

private lemma measurable_quadErrorOfCols {p N : ℕ} (t : ℝ) (k : Fin N) :
    Measurable (quadErrorOfCols (p := p) (N := N) t k) := by
  unfold quadErrorOfCols
  have hu : Measurable (fun M : Fin N → Fin p → ℝ ↦
      (N : ℝ)⁻¹ * (M k ⬝ᵥ ((colLeaveOneOut M k + t • 1)⁻¹ *ᵥ M k))) :=
    Measurable.const_mul ((measurable_quadForm_inv_add_smul_one t).comp
      ((measurable_colLeaveOneOut k).prodMk (measurable_pi_apply k))) _
  have hv : Measurable (fun M : Fin N → Fin p → ℝ ↦
      (N : ℝ)⁻¹ * (colLeaveOneOut M k + t • 1)⁻¹.trace) :=
    Measurable.const_mul
      ((measurable_trace_inv_add_smul_one t).comp (measurable_colLeaveOneOut k)) _
  exact ((hu.sub hv).pow_const 2).div
    ((measurable_const.add hu).mul ((measurable_const.add hv).pow_const 2))

private lemma integral_quadError_perm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p N : ℕ} {x : Ω → Fin p → ℝ}
    {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX_indep : iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin p) ↦ X ω i k) P)
    (hX_ident : ∀ k : Fin N, IdentDistrib (fun (ω : Ω) (i : Fin p) ↦ X ω i k) x P P)
    (t : ℝ) (k₀ k : Fin N) :
    ∫ ω, quadErrorOfCols t k (fun j i ↦ X ω i j) ∂P =
      ∫ ω, quadErrorOfCols t k₀ (fun j i ↦ X ω i j) ∂P := by
  let Y : Ω → Fin N → Fin p → ℝ := fun ω j i ↦ X ω i j
  have hX_ae : ∀ j : Fin N, AEMeasurable (fun ω i ↦ X ω i j) P :=
    fun j ↦ (hX_ident j).aemeasurable_fst
  have hY_ae : AEMeasurable Y P := AEMeasurable.of_eval hX_ae
  have hmap : P.map Y = Measure.pi (fun _ : Fin N ↦ P.map x) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hX_ae).mp hX_indep]
    congr 1; funext j; exact (hX_ident j).map_eq
  let σ : Fin N ≃ Fin N := Equiv.swap k₀ k
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ Fin p → ℝ) σ
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ P.map x) σ
  have hcomp_eq : ∀ M : Fin N → Fin p → ℝ, quadErrorOfCols t k (e M) = quadErrorOfCols t k₀ M := by
    intro M
    have he_apply : ∀ j : Fin N, e M j = M (σ.symm j) := fun j ↦ by
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hSk_eq : colLeaveOneOut (e M) k = colLeaveOneOut M k₀ := by
      unfold colLeaveOneOut; congr 1
      refine Finset.sum_bij (fun j _ ↦ σ.symm j) ?_ (fun _ _ _ _ h ↦ σ.symm.injective h) ?_
        (fun j _ ↦ by rw [he_apply])
      · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        intro h; apply hj; simpa [σ] using congrArg σ h
      · intro j hj; refine ⟨σ j, ?_, by simp⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        intro h; apply hj; simpa [σ] using congrArg σ.symm h
    have hek : e M k = M k₀ := by rw [he_apply]; simp [σ]
    simp only [quadErrorOfCols, hSk_eq, hek]
  calc ∫ ω, quadErrorOfCols t k (Y ω) ∂P
      = ∫ M, quadErrorOfCols t k M ∂(P.map Y) :=
        (integral_map hY_ae (measurable_quadErrorOfCols t k).aestronglyMeasurable).symm
    _ = ∫ M, quadErrorOfCols t k (e M) ∂(Measure.pi (fun _ : Fin N ↦ P.map x)) := by
        rw [hmap, ← hmp.integral_comp' (g := quadErrorOfCols t k)]
    _ = ∫ M, quadErrorOfCols t k₀ M ∂(P.map Y) := by simp_rw [hcomp_eq, hmap]
    _ = ∫ ω, quadErrorOfCols t k₀ (Y ω) ∂P :=
        integral_map hY_ae (measurable_quadErrorOfCols t k₀).aestronglyMeasurable

private lemma integral_quadError_eq_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p N : ℕ} {x : Ω → Fin p → ℝ}
    (hx_meas : Measurable x) (hx_sq_int : ∀ i, Integrable (fun ω ↦ x ω i ^ 2) P)
    (hx_cov : ∀ i j, ∫ ω, x ω i * x ω j ∂P = if i = j then 1 else 0)
    {X : Ω → Matrix (Fin p) (Fin N) ℝ}
    (hX_indep : iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin p) ↦ X ω i k) P)
    (hX_ident : ∀ k : Fin N, IdentDistrib (fun (ω : Ω) (i : Fin p) ↦ X ω i k) x P P)
    {t : ℝ} (ht : 0 < t) (k : Fin N) :
    ∫ ω, quadErrorOfCols t k (fun j i ↦ X ω i j) ∂P =
      ∫ ω, ((1 + (N : ℝ)⁻¹ * ((fun i ↦ X ω i k) ⬝ᵥ
          ((colLeaveOneOut (fun j i ↦ X ω i j) k + t • 1)⁻¹ *ᵥ (fun i ↦ X ω i k))))⁻¹ -
        (1 + (N : ℝ)⁻¹ *
          (colLeaveOneOut (fun j i ↦ X ω i j) k + t • 1)⁻¹.trace)⁻¹) ∂P := by
  set S_k : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω ↦ colLeaveOneOut (fun j i ↦ X ω i j) k
  set R_k : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω ↦ (S_k ω + t • 1)⁻¹
  set u : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ((fun i ↦ X ω i k) ⬝ᵥ (R_k ω *ᵥ (fun i ↦ X ω i k)))
  set v : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * (R_k ω).trace
  have hX_ae : ∀ j : Fin N, AEMeasurable (fun ω i ↦ X ω i j) P :=
    fun j ↦ (hX_ident j).aemeasurable_fst
  have hSk_ae := (measurable_colLeaveOneOut k).comp_aemeasurable (AEMeasurable.of_eval hX_ae)
  have hu_nn : ∀ ω, 0 ≤ u ω := fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (PosSemidef.quadForm_inv_add_smul_one_nonneg (posSemidef_colLeaveOneOut _ k) ht _)
  have hv_nn : ∀ ω, 0 ≤ v ω := fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (trace_inv_add_smul_one_bounds (posSemidef_colLeaveOneOut _ k) ht).1
  have hu_ae := ((measurable_quadForm_inv_add_smul_one t).comp_aemeasurable
    (hSk_ae.prodMk (hX_ae k))).const_mul (N : ℝ)⁻¹
  have hv_ae := ((measurable_trace_inv_add_smul_one t).comp_aemeasurable hSk_ae).const_mul (N : ℝ)⁻¹
  have hdiff_int : Integrable (fun ω ↦ (1 + u ω)⁻¹ - (1 + v ω)⁻¹) P :=
    (integrable_inv_one_add_of_nonneg hu_ae hu_nn).sub
      (integrable_inv_one_add_of_nonneg hv_ae hv_nn)
  let w : Matrix (Fin p) (Fin p) ℝ → ℝ :=
    fun S ↦ (N : ℝ)⁻¹ / (1 + (N : ℝ)⁻¹ * (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.trace) ^ 2
  have hw_res := integral_leaveOneOut_weighted_quadForm
    hx_meas hx_sq_int hx_cov hX_indep hX_ident k ht w
    (measurable_const.div ((measurable_const.add
      ((measurable_trace_inv_add_smul_one t).const_mul _)).pow_const 2))
    ⟨(N : ℝ)⁻¹, fun S hS ↦ by
      have htr := (trace_inv_add_smul_one_bounds hS ht).1
      have hnn : 0 ≤ (N : ℝ)⁻¹ * (S + t • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.trace := by positivity
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self (inv_nonneg.mpr (Nat.cast_nonneg N)) (by nlinarith)⟩
  have hv_lin_int : Integrable (fun ω ↦ v ω / (1 + v ω) ^ 2) P :=
    (integrable_const (1 : ℝ)).mono'
      (hv_ae.div ((aemeasurable_const.add hv_ae).pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hv_nn ω]),
          div_le_one (by positivity [hv_nn ω])]
        nlinarith [hv_nn ω])
  have hu_lin_eq : (fun ω ↦ u ω / (1 + v ω) ^ 2) =
      fun ω ↦ w (S_k ω) * ((fun i ↦ X ω i k) ⬝ᵥ (R_k ω *ᵥ (fun i ↦ X ω i k))) := by
    ext ω; simp only [u, v, w, S_k, R_k]; ring
  have hv_lin_eq : (fun ω ↦ v ω / (1 + v ω) ^ 2) = fun ω ↦ w (S_k ω) * (R_k ω).trace := by
    ext ω; simp only [v, w, S_k, R_k]; ring
  have hu_lin_int : Integrable (fun ω ↦ u ω / (1 + v ω) ^ 2) P := by rw [hu_lin_eq]; exact hw_res.1
  have hsub : (fun ω ↦ (u ω - v ω) / (1 + v ω) ^ 2) =
      fun ω ↦ u ω / (1 + v ω) ^ 2 - v ω / (1 + v ω) ^ 2 := by ext ω; ring
  have hlin_zero : ∫ ω, (u ω - v ω) / (1 + v ω) ^ 2 ∂P = 0 := by
    rw [hsub, integral_sub hu_lin_int hv_lin_int, hu_lin_eq, hw_res.2, ← hv_lin_eq, sub_self]
  have hpt : (fun ω ↦ quadErrorOfCols t k (fun j i ↦ X ω i j)) =
      fun ω ↦ ((1 + u ω)⁻¹ - (1 + v ω)⁻¹) + (u ω - v ω) / (1 + v ω) ^ 2 := by
    ext ω; exact (algebraic_resolvent_diff_identity (hu_nn ω) (hv_nn ω)).symm
  rw [hpt, integral_add hdiff_int (by rw [hsub]; exact hu_lin_int.sub hv_lin_int),
    hlin_zero, add_zero]

private lemma tendsto_integral_realResolvent_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ → ℕ} [∀ N, Nonempty (Fin (p N))]
    {ρ : ℝ} (hρ : 0 < ρ) (hlim : Tendsto (fun N ↦ (p N : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {x : ∀ N, Ω → Fin (p N) → ℝ} {X : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ}
    (hX_ident : ∀ N (k : Fin N),
      IdentDistrib (fun (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) (x N) P P)
    (hmp : ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ (Matrix.sampleCovariance (X N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X N ω)))
      atTop (𝓝 ⟨TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩,
        TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _⟩)) {t : ℝ} (ht : 0 < t) :
    let m_N (N : ℕ) (ω : Ω) : ℝ :=
      ((p N : ℝ)⁻¹) * (Matrix.sampleCovariance (X N ω) + t • 1)⁻¹.trace
    let m_ρ : ℝ := ∫ s, (s + t)⁻¹ ∂(TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩)
    (∀ᵐ ω ∂P, Tendsto (fun N ↦ m_N N ω) atTop (𝓝 m_ρ)) ∧
      Tendsto (fun N ↦ ∫ ω, m_N N ω ∂P) atTop (𝓝 m_ρ) ∧
      Tendsto (fun N ↦ ∫ ω, (1 + ((p N : ℝ) / (N : ℝ)) * m_N N ω)⁻¹ ∂P)
        atTop (𝓝 (1 + ρ * m_ρ)⁻¹) := by
  intro m_N m_ρ
  have hmN_ae : ∀ N, AEMeasurable (m_N N) P := fun N ↦
    (((measurable_trace_inv_add_smul_one t).comp measurable_sampleCovariance).comp_aemeasurable
      (aemeasurable_matrix_of_cols fun k ↦ (hX_ident N k).aemeasurable_fst)).const_mul _
  have hmN_bdd :=
    fun N ω ↦ inv_card_mul_trace_bounds (Matrix.posSemidef_sampleCovariance (X N ω)) ht
  have hae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ m_N N ω) atTop (𝓝 m_ρ) := by
    filter_upwards [hmp] with ω hω
    have htest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω)
      (realResolventBCF t ht)
    change Tendsto (fun N ↦ ∫ s, realResolventBCF t ht s ∂
        ((Matrix.sampleCovariance (X N ω)).spectralMeasure _ : Measure ℝ))
      atTop (𝓝 (∫ s, realResolventBCF t ht s ∂TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩))
      at htest
    rw [integral_realResolventBCF_marchenkoPastur ⟨ρ, hρ.le⟩ ht] at htest
    exact htest.congr fun N ↦ integral_realResolventBCF_spectralMeasure
      (Matrix.posSemidef_sampleCovariance (X N ω)) ht
  refine ⟨hae, ?_, ?_⟩
  · rw [show m_ρ = ∫ _ : Ω, m_ρ ∂P by simp [integral_const, probReal_univ]]
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ t⁻¹)
      (fun N ↦ (hmN_ae N).aestronglyMeasurable) (integrable_const t⁻¹)
      (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmN_bdd N ω).1]; exact (hmN_bdd N ω).2) hae
  · rw [show (1 + ρ * m_ρ)⁻¹ = ∫ _ : Ω, (1 + ρ * m_ρ)⁻¹ ∂P by simp [integral_const, probReal_univ]]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ ((aemeasurable_const.add ((hmN_ae N).const_mul _)).inv).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ ((p N : ℝ) / (N : ℝ)) * m_N N ω :=
          mul_nonneg (by positivity) (hmN_bdd N ω).1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith)) ?_
    filter_upwards [hae] with ω hω
    have hmρ_nn : 0 ≤ m_ρ := integral_nonneg_of_ae <|
      (TauCeti.Probability.ae_nonneg_marchenkoPastur ⟨ρ, hρ.le⟩).mono fun s hs ↦ by positivity
    exact (tendsto_const_nhds.add (hlim.mul hω)).inv₀ (by positivity)

private lemma tendsto_integral_quadError_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → ℕ} [∀ N, Nonempty (Fin (p N))] {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ (p N : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {x : ∀ N, Ω → Fin (p N) → ℝ} (hx_meas : ∀ N, Measurable (x N))
    (hx_sq_int : ∀ N i, Integrable (fun ω ↦ x N ω i ^ 2) P)
    (hx_cov : ∀ N i j, ∫ ω, x N ω i * x N ω j ∂P = if i = j then 1 else 0)
    {X : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ}
    (hX_indep : ∀ N, iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) P)
    (hX_ident : ∀ N (k : Fin N),
      IdentDistrib (fun (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) (x N) P P)
    (hmp : ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ (Matrix.sampleCovariance (X N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X N ω)))
      atTop (𝓝 ⟨TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩,
        TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _⟩)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N ↦ if hN : 0 < N then
        ∫ ω, quadErrorOfCols t ⟨0, hN⟩ (fun j i ↦ X N ω i j) ∂P else 0) atTop (𝓝 0) := by
  set m_N : ∀ N, Ω → ℝ :=
    fun N ω ↦ ((p N : ℝ)⁻¹) * (Matrix.sampleCovariance (X N ω) + t • 1)⁻¹.trace
  set m_ρ : ℝ := ∫ s, (s + t)⁻¹ ∂(TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩)
  have hres := tendsto_integral_realResolvent_of_ae hρ hlim hX_ident hmp ht
  have hlhs_t : Tendsto
      (fun N ↦ 1 - (p N : ℝ) / (N : ℝ) + ((p N : ℝ) / (N : ℝ)) * t * ∫ ω, m_N N ω ∂P)
      atTop (𝓝 (1 - ρ + ρ * t * m_ρ)) :=
    (tendsto_const_nhds.sub hlim).add ((hlim.mul tendsto_const_nhds).mul hres.2.1)
  have hdiff_t : Tendsto (fun N ↦
      (1 - (p N : ℝ) / (N : ℝ) + ((p N : ℝ) / (N : ℝ)) * t * ∫ ω, m_N N ω ∂P) -
        ∫ ω, (1 + ((p N : ℝ) / (N : ℝ)) * m_N N ω)⁻¹ ∂P) atTop (𝓝 0) := by
    have hmp_eq : 1 - ρ + ρ * t * m_ρ = (1 + ρ * m_ρ)⁻¹ :=
      marchenkoPastur_realResolvent_eq ⟨ρ, hρ.le⟩ ht
    simpa only [m_ρ, hmp_eq, sub_self] using hlhs_t.sub hres.2.2
  have hinv_t : Tendsto (fun N : ℕ ↦ ((N : ℝ) * t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const ht tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ (by simpa [Real.norm_eq_abs] using hdiff_t.norm.add hinv_t)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1
  have hN : 0 < N := hN1
  simp only [hN, ↓reduceDIte]
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : 0 < (p N : ℝ) := cast_pos_of_nonempty_fin
  let k₀ : Fin N := ⟨0, hN⟩
  have havg : ∫ ω, quadErrorOfCols t k₀ (fun j i ↦ X N ω i j) ∂P =
      (N : ℝ)⁻¹ * ∑ k : Fin N, ∫ ω, quadErrorOfCols t k (fun j i ↦ X N ω i j) ∂P := by
    simp_rw [fun k ↦ integral_quadError_perm_eq (hX_indep N) (hX_ident N) t k₀ k,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hX_ae : ∀ k : Fin N, AEMeasurable (fun ω i ↦ X N ω i k) P :=
    fun k ↦ (hX_ident N k).aemeasurable_fst
  have hm_ae : AEMeasurable (m_N N) P :=
    (((measurable_trace_inv_add_smul_one t).comp measurable_sampleCovariance).comp_aemeasurable
      (aemeasurable_matrix_of_cols hX_ae)).const_mul _
  have hu_int : ∀ k : Fin N, Integrable (fun ω ↦ (1 + (N : ℝ)⁻¹ * ((fun i ↦ X N ω i k) ⬝ᵥ
        ((colLeaveOneOut (fun j i ↦ X N ω i j) k + t • 1)⁻¹ *ᵥ (fun i ↦ X N ω i k))))⁻¹) P :=
    fun k ↦ integrable_inv_one_add_of_nonneg
      (((measurable_quadForm_inv_add_smul_one t).comp_aemeasurable
        (((measurable_colLeaveOneOut k).comp_aemeasurable (AEMeasurable.of_eval hX_ae)).prodMk
          (hX_ae k))).const_mul _)
      fun ω ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (PosSemidef.quadForm_inv_add_smul_one_nonneg (posSemidef_colLeaveOneOut _ k) ht _)
  have hv_int : ∀ k : Fin N, Integrable
      (fun ω ↦ (1 + (N : ℝ)⁻¹ * (colLeaveOneOut (fun j i ↦ X N ω i j) k + t • 1)⁻¹.trace)⁻¹) P :=
    fun k ↦ integrable_inv_one_add_of_nonneg
      (((measurable_trace_inv_add_smul_one t).comp_aemeasurable
        ((measurable_colLeaveOneOut k).comp_aemeasurable (AEMeasurable.of_eval hX_ae))).const_mul _)
      fun ω ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (trace_inv_add_smul_one_bounds (posSemidef_colLeaveOneOut _ k) ht).1
  have hmN_int : Integrable (m_N N) P :=
    (integrable_const t⁻¹).mono' hm_ae.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      have hb := inv_card_mul_trace_bounds (Matrix.posSemidef_sampleCovariance (X N ω)) ht
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  have hvm_int : Integrable (fun ω ↦ (1 + ((p N : ℝ) / (N : ℝ)) * m_N N ω)⁻¹) P :=
    integrable_inv_one_add_of_nonneg (hm_ae.const_mul _) fun ω ↦ mul_nonneg (by positivity)
      (inv_card_mul_trace_bounds (Matrix.posSemidef_sampleCovariance (X N ω)) ht).1
  have hmain_eq : (N : ℝ)⁻¹ * ∑ k : Fin N, ∫ ω, quadErrorOfCols t k (fun j i ↦ X N ω i j) ∂P =
      (1 - (p N : ℝ) / (N : ℝ) + ((p N : ℝ) / (N : ℝ)) * t * ∫ ω, m_N N ω ∂P) -
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        ∫ ω, (1 + (N : ℝ)⁻¹ * (colLeaveOneOut (fun j i ↦ X N ω i j) k + t • 1)⁻¹.trace)⁻¹ ∂P := by
    simp_rw [fun k ↦ integral_quadError_eq_diff (hx_meas N) (hx_sq_int N) (hx_cov N)
        (hX_indep N) (hX_ident N) ht k,
      fun k ↦ integral_sub (hu_int k) (hv_int k), Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [← integral_finsetSum _ fun k _ ↦ hu_int k, ← integral_const_mul]
    have hloo : (fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, (1 + (N : ℝ)⁻¹ * ((fun i ↦ X N ω i k) ⬝ᵥ
          ((colLeaveOneOut (fun j i ↦ X N ω i j) k + t • 1)⁻¹ *ᵥ (fun i ↦ X N ω i k))))⁻¹) =
        fun ω ↦ 1 - (p N : ℝ) / (N : ℝ) + ((p N : ℝ) / (N : ℝ)) * t * m_N N ω := by
      ext ω; exact (PaperLib.Matrix.sampleCovariance_leaveOneOut_resolvent_eq (X N ω) hN ht).symm
    rw [hloo, integral_add (integrable_const _) (hmN_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hpert : ∀ k : Fin N,
      |∫ ω, (1 + (N : ℝ)⁻¹ * (colLeaveOneOut (fun j i ↦ X N ω i j) k + t • 1)⁻¹.trace)⁻¹ ∂P -
        ∫ ω, (1 + ((p N : ℝ) / (N : ℝ)) * m_N N ω)⁻¹ ∂P| ≤ ((N : ℝ) * t)⁻¹ := fun k ↦ by
    rw [← integral_sub (hv_int k) hvm_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ ω, |(1 + (N : ℝ)⁻¹ *
          (colLeaveOneOut (fun j i ↦ X N ω i j) k + t • 1)⁻¹.trace)⁻¹ -
        (1 + ((p N : ℝ) / (N : ℝ)) * m_N N ω)⁻¹| ≤ ((N : ℝ) * t)⁻¹ := fun ω ↦ by
      set a := (N : ℝ)⁻¹ * (colLeaveOneOut (fun j i ↦ X N ω i j) k + t • 1)⁻¹.trace
      set b := ((p N : ℝ) / (N : ℝ)) * m_N N ω
      have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (trace_inv_add_smul_one_bounds (posSemidef_colLeaveOneOut _ k) ht).1
      have hb : 0 ≤ b := mul_nonneg (by positivity)
        (inv_card_mul_trace_bounds (Matrix.posSemidef_sampleCovariance (X N ω)) ht).1
      have hb_eq : b = (N : ℝ)⁻¹ * (Matrix.sampleCovariance (X N ω) + t • 1)⁻¹.trace := by
        simp only [b, m_N]; field_simp [hp_pos.ne', hN_pos.ne']
      have htb := trace_leaveOneOut_sub_sampleCov_bounds (X N ω) k ht
      have hab_nn : 0 ≤ a - b := by
        rw [hb_eq, ← mul_sub]; exact mul_nonneg (inv_nonneg.mpr hN_pos.le) htb.1
      have hab_le : a - b ≤ ((N : ℝ) * t)⁻¹ := by
        rw [hb_eq, ← mul_sub, mul_inv]
        exact mul_le_mul_of_nonneg_left htb.2 (inv_nonneg.mpr hN_pos.le)
      have h1a : 0 < 1 + a := by linarith
      have h1b : 0 < 1 + b := by linarith
      have heq : (1 + a)⁻¹ - (1 + b)⁻¹ = -(a - b) / ((1 + a) * (1 + b)) := by
        field_simp [h1a.ne', h1b.ne']; ring
      rw [heq, abs_div, abs_neg, abs_of_nonneg hab_nn, abs_of_pos (mul_pos h1a h1b)]
      exact (div_le_self hab_nn (by nlinarith)).trans hab_le
    calc ∫ ω, _ ∂P ≤ ∫ _ : Ω, ((N : ℝ) * t)⁻¹ ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = ((N : ℝ) * t)⁻¹ := by simp [integral_const, probReal_univ]
  have havg_pert :
      |(N : ℝ)⁻¹ * ∑ k : Fin N,
          ∫ ω, (1 + (N : ℝ)⁻¹ * (colLeaveOneOut (fun j i ↦ X N ω i j) k + t • 1)⁻¹.trace)⁻¹ ∂P -
        ∫ ω, (1 + ((p N : ℝ) / (N : ℝ)) * m_N N ω)⁻¹ ∂P| ≤ ((N : ℝ) * t)⁻¹ := by
    have hconst : ∫ ω, (1 + ((p N : ℝ) / (N : ℝ)) * m_N N ω)⁻¹ ∂P =
        (N : ℝ)⁻¹ * ∑ _k : Fin N, ∫ ω, (1 + ((p N : ℝ) / (N : ℝ)) * m_N N ω)⁻¹ ∂P := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * |∑ k : Fin N, _|
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, ((N : ℝ) * t)⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpert k)
            (inv_nonneg.mpr hN_pos.le)
      _ = ((N : ℝ) * t)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  rw [havg, hmain_eq, Real.norm_eq_abs]
  have htri : ∀ a b c : ℝ, |a - b| ≤ |a - c| + |b - c| := fun a b c ↦ by
    simpa [sub_sub_sub_cancel_right] using abs_sub (a - c) (b - c)
  exact (htri _ _ _).trans (add_le_add le_rfl (by simpa [mul_inv_rev] using havg_pert))

/-- **Yaskov's necessary condition for the Marchenko-Pastur law**:
if the empirical spectral measures of the sample covariance matrices of i.i.d. isotropic
columns `X N` converge almost surely to the Marchenko-Pastur law `μ_ρ` (`ρ > 0`) as
`p N / N → ρ`, then the normalized squared Euclidean norms `(∑ i, x N ω i ^ 2) / p N`
converge in probability to `1`. -/
theorem normSq_tendstoInMeasure_of_marchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → ℕ} [∀ N, Nonempty (Fin (p N))] {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ (p N : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {x : ∀ N, Ω → Fin (p N) → ℝ}
    (hx_meas : ∀ N, Measurable (x N))
    (hx_sq_int : ∀ N i, Integrable (fun ω ↦ x N ω i ^ 2) P)
    (hx_cov : ∀ N i j, ∫ ω, x N ω i * x N ω j ∂P = if i = j then 1 else 0)
    {X : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ}
    (hX_indep : ∀ N, iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) P)
    (hX_ident : ∀ N (k : Fin N),
      IdentDistrib (fun (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) (x N) P P)
    (hmp : ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ (Matrix.sampleCovariance (X N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X N ω)))
      atTop
      (𝓝 ⟨TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩,
        TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _⟩)) :
    TendstoInMeasure P (fun N ω ↦ (∑ i, x N ω i ^ 2) / (p N : ℝ)) atTop 1 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨δ', hδ'_pos, hδ'_le⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
    by_cases htop : δ = ⊤
    · exact ⟨1, one_pos, by simp [htop]⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  have hmin_pos : 0 < min (ε / 4) ((ε / 4) * (δ' / 4)) := lt_min (by positivity) (by positivity)
  have hmt_ev : ∀ᶠ t : ℝ in atTop,
      |t * (∫ s, (s + t)⁻¹ ∂TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩) - 1| <
        min (ε / 4) ((ε / 4) * (δ' / 4)) := by
    filter_upwards [(tendsto_mul_realResolvent_marchenkoPastur_atTop ⟨ρ, hρ.le⟩).eventually
      (Metric.ball_mem_nhds 1 hmin_pos)] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  obtain ⟨t, ht_pos, ht_close⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and hmt_ev).exists
  set m_ρ : ℝ := ∫ s, (s + t)⁻¹ ∂TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩
  have htm_eps : |t * m_ρ - 1| < ε / 4 := lt_of_lt_of_le ht_close (min_le_left _ _)
  have htm_gap : 1 - t * m_ρ < (ε / 4) * (δ' / 4) := by
    have h := lt_of_lt_of_le ht_close (min_le_right _ _); rw [abs_lt] at h; linarith
  have hquad_zero := tendsto_integral_quadError_zero hρ hlim hx_meas hx_sq_int hx_cov
    hX_indep hX_ident hmp ht_pos
  have hres := tendsto_integral_realResolvent_of_ae hρ hlim hX_ident hmp ht_pos
  have hratio_ev : ∀ᶠ N in atTop, ρ / 2 ≤ (p N : ℝ) / (N : ℝ) ∧ (p N : ℝ) / (N : ℝ) ≤ ρ + 1 := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds (by linarith : ρ / 2 < ρ)),
      hlim.eventually (Iio_mem_nhds (by linarith : ρ < ρ + 1))] with N h1 h2
    exact ⟨h1.le, h2.le⟩
  have hp_atTop : Tendsto (fun N ↦ (p N : ℝ)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop hρ hlim tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hpt_inv_zero : Tendsto (fun N ↦ ((p N : ℝ) * t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const ht_pos hp_atTop)
  set m_N : ∀ N, Ω → ℝ :=
    fun N ω ↦ ((p N : ℝ)⁻¹) * (Matrix.sampleCovariance (X N ω) + t • 1)⁻¹.trace
  set m_N0 : ∀ N, Ω → ℝ := fun N ω ↦
    if hN : 0 < N then
      ((p N : ℝ)⁻¹) * (colLeaveOneOut (fun j i ↦ X N ω i j) ⟨0, hN⟩ + t • 1)⁻¹.trace
    else 0
  have hmN0_diff : ∀ N (hN : 0 < N) ω,
      0 ≤ m_N0 N ω - m_N N ω ∧ m_N0 N ω - m_N N ω ≤ ((p N : ℝ) * t)⁻¹ := fun N hN ω ↦ by
    have hp_pos : 0 < (p N : ℝ) := cast_pos_of_nonempty_fin
    have htb := trace_leaveOneOut_sub_sampleCov_bounds (X N ω) ⟨0, hN⟩ ht_pos
    simp only [m_N0, m_N, hN, ↓reduceDIte, ← mul_sub]
    exact ⟨mul_nonneg (inv_nonneg.mpr hp_pos.le) htb.1,
      by rw [mul_inv]; exact mul_le_mul_of_nonneg_left htb.2 (inv_nonneg.mpr hp_pos.le)⟩
  have hmN0_ae : ∀ N, AEMeasurable (m_N0 N) P := fun N ↦ by
    by_cases hN : 0 < N
    · simp only [m_N0, hN, ↓reduceDIte]
      exact ((measurable_trace_inv_add_smul_one t).comp_aemeasurable
        ((measurable_colLeaveOneOut ⟨0, hN⟩).comp_aemeasurable
          (AEMeasurable.of_eval fun j ↦ (hX_ident N j).aemeasurable_fst))).const_mul _
    · simp only [m_N0, hN, ↓reduceDIte]; exact aemeasurable_const
  have hmN0_bdd : ∀ N ω, 0 ≤ m_N0 N ω ∧ m_N0 N ω ≤ t⁻¹ := fun N ω ↦ by
    by_cases hN : 0 < N
    · simp only [m_N0, hN, ↓reduceDIte]
      exact inv_card_mul_trace_bounds
        (posSemidef_colLeaveOneOut (fun j i ↦ X N ω i j) ⟨0, hN⟩) ht_pos
    · simp only [m_N0, hN, ↓reduceDIte]; exact ⟨le_rfl, inv_nonneg.mpr ht_pos.le⟩
  have hmN0_as : ∀ᵐ ω ∂P, Tendsto (fun N ↦ m_N0 N ω) atTop (𝓝 m_ρ) := by
    filter_upwards [hres.1] with ω hω
    have hdiff_zero : Tendsto (fun N ↦ m_N0 N ω - m_N N ω) atTop (𝓝 0) :=
      squeeze_zero_norm' (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
        rw [Real.norm_eq_abs, abs_of_nonneg (hmN0_diff N hN ω).1]; exact (hmN0_diff N hN ω).2)
        hpt_inv_zero
    simpa [add_sub_cancel] using hω.add hdiff_zero
  have htmN0_unit : ∀ N ω, 0 ≤ t * m_N0 N ω ∧ t * m_N0 N ω ≤ 1 := fun N ω ↦
    ⟨mul_nonneg ht_pos.le (hmN0_bdd N ω).1,
      (mul_le_mul_of_nonneg_left (hmN0_bdd N ω).2 ht_pos.le).trans_eq (mul_inv_cancel₀ ht_pos.ne')⟩
  have htmN0_abs_bdd : ∀ N ω, |t * m_N0 N ω - t * m_ρ| ≤ 1 + |t * m_ρ| := fun N ω ↦
    (abs_sub _ _).trans (by rw [abs_of_nonneg (htmN0_unit N ω).1]; linarith [(htmN0_unit N ω).2])
  have hmN0_L1 : Tendsto (fun N ↦ ∫ ω, |t * m_N0 N ω - t * m_ρ| ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 1 + |t * m_ρ|)
      (fun N ↦ (continuous_abs.measurable.comp_aemeasurable
        (((hmN0_ae N).const_mul t).sub aemeasurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact htmN0_abs_bdd N ω) ?_
    filter_upwards [hmN0_as] with ω hω
    simpa [sub_self] using ((hω.const_mul t).sub (tendsto_const_nhds (x := t * m_ρ))).abs
  have htmN0_int : Tendsto (fun N ↦ ∫ ω, t * m_N0 N ω ∂P) atTop (𝓝 (t * m_ρ)) := by
    rw [show t * m_ρ = ∫ _ : Ω, t * m_ρ ∂P by simp [integral_const, probReal_univ]]
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ ((hmN0_ae N).const_mul t).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (htmN0_unit N ω).1]; exact (htmN0_unit N ω).2)
      (hmN0_as.mono fun ω hω ↦ hω.const_mul t)
  set C : ℝ := (ρ + 1) / t
  set η : ℝ := (ε * ρ) / (8 * t)
  have hη_pos : 0 < η := by positivity
  set c_markov : ℝ := η ^ 2 / ((1 + C + η) * (1 + C) ^ 2)
  have hc_pos : 0 < c_markov := by positivity
  have hall := (Filter.eventually_ge_atTop (1 : ℕ)).and (hratio_ev.and
    (((tendsto_const_nhds.sub htmN0_int).eventually (Iio_mem_nhds htm_gap)).and
      ((hquad_zero.eventually (Iio_mem_nhds (by positivity : 0 < c_markov * (δ' / 4)))).and
        (hmN0_L1.eventually (Iio_mem_nhds (by positivity : 0 < (ε / 4) * (δ' / 4)))))))
  rcases Filter.eventually_atTop.mp hall with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hNN₀ ↦ ?_⟩
  rcases hN₀ N hNN₀ with ⟨hN1, ⟨hrat_lo, hrat_hi⟩, hE1, hE2, hE3⟩
  have hN : 0 < N := hN1
  have hp_pos : 0 < (p N : ℝ) := cast_pos_of_nonempty_fin
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let k₀ : Fin N := ⟨0, hN⟩
  have hW_ident : IdentDistrib (fun ω ↦ (∑ i, X N ω i k₀ ^ 2) / (p N : ℝ))
      (fun ω ↦ (∑ i, x N ω i ^ 2) / (p N : ℝ)) P P :=
    (hX_ident N k₀).comp
      ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).div_const _)
  have hmeas_eq :
      P {ω | ε ≤ ‖(∑ i, x N ω i ^ 2) / (p N : ℝ) - (1 : Ω → ℝ) ω‖} =
      P {ω | ε ≤ |(∑ i, X N ω i k₀ ^ 2) / (p N : ℝ) - 1|} := by
    have hs : MeasurableSet {r : ℝ | ε ≤ |r - 1|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const 1))
    have hpre1 : {ω | ε ≤ ‖(∑ i, x N ω i ^ 2) / (p N : ℝ) - (1 : Ω → ℝ) ω‖} =
        (fun ω ↦ (∑ i, x N ω i ^ 2) / (p N : ℝ)) ⁻¹' {r : ℝ | ε ≤ |r - 1|} := by
      ext ω; simp [Real.norm_eq_abs]
    rw [hpre1]; exact (hW_ident.measure_mem_eq hs).symm
  rw [hmeas_eq]
  let S0 : Ω → Matrix (Fin (p N)) (Fin (p N)) ℝ :=
    fun ω ↦ colLeaveOneOut (fun j i ↦ X N ω i j) k₀
  let R0 : Ω → Matrix (Fin (p N)) (Fin (p N)) ℝ := fun ω ↦ (S0 ω + t • 1)⁻¹
  let W : Ω → ℝ := fun ω ↦ (∑ i, X N ω i k₀ ^ 2) / (p N : ℝ)
  let Z : Ω → ℝ := fun ω ↦
    (t / (p N : ℝ)) * ((fun i ↦ X N ω i k₀) ⬝ᵥ (R0 ω *ᵥ (fun i ↦ X N ω i k₀)))
  let u : Ω → ℝ := fun ω ↦
    (N : ℝ)⁻¹ * ((fun i ↦ X N ω i k₀) ⬝ᵥ (R0 ω *ᵥ (fun i ↦ X N ω i k₀)))
  let v : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * (R0 ω).trace
  have hZ_le_W : ∀ ω, Z ω ≤ W ω := fun ω ↦ by
    have hq := PosSemidef.mul_quadForm_inv_add_smul_one_le
      (posSemidef_colLeaveOneOut (fun j i ↦ X N ω i j) k₀) ht_pos (fun i ↦ X N ω i k₀)
    have hdot : (fun i ↦ X N ω i k₀) ⬝ᵥ (fun i ↦ X N ω i k₀) = ∑ i, X N ω i k₀ ^ 2 := by
      simp [dotProduct, sq]
    rw [hdot] at hq
    change (t / (p N : ℝ)) * _ ≤ (∑ i, X N ω i k₀ ^ 2) / (p N : ℝ)
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hq hp_pos.le
  have hsub_union : {ω | ε ≤ |W ω - 1|} ⊆
      {ω | ε / 4 ≤ W ω - Z ω} ∪
      ({ω | η ≤ |u ω - v ω|} ∪ {ω | ε / 4 ≤ |t * m_N0 N ω - t * m_ρ|}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3⟩
    have hZ_tm : Z ω - t * m_N0 N ω = (t * (N : ℝ) / (p N : ℝ)) * (u ω - v ω) := by
      simp only [Z, u, v, m_N0, hN, ↓reduceDIte, S0, R0, k₀]; field_simp [hp_pos.ne', hN_pos.ne']
    have hscale : t * (N : ℝ) / (p N : ℝ) ≤ 2 * t / ρ := by
      have hdiv : (N : ℝ) / (p N : ℝ) ≤ 2 / ρ := by
        rw [div_le_div_iff₀ hp_pos hρ]
        have hmul := mul_le_mul_of_nonneg_right hrat_lo hN_pos.le
        rw [div_mul_cancel₀ _ hN_pos.ne'] at hmul; linarith
      calc t * (N : ℝ) / (p N : ℝ) = t * ((N : ℝ) / (p N : ℝ)) := by ring
        _ ≤ t * (2 / ρ) := mul_le_mul_of_nonneg_left hdiv ht_pos.le
        _ = 2 * t / ρ := by ring
    have h2' : |Z ω - t * m_N0 N ω| < ε / 4 := by
      rw [hZ_tm, abs_mul, abs_of_pos (by positivity)]
      calc t * (N : ℝ) / (p N : ℝ) * |u ω - v ω|
          < t * (N : ℝ) / (p N : ℝ) * η := mul_lt_mul_of_pos_left h2 (by positivity)
        _ ≤ (2 * t / ρ) * η := mul_le_mul_of_nonneg_right hscale hη_pos.le
        _ = ε / 4 := by simp only [η]; field_simp [hρ.ne', ht_pos.ne']; ring
    have hWZ : 0 ≤ W ω - Z ω := sub_nonneg.mpr (hZ_le_W ω)
    have htri : |W ω - 1| ≤ (W ω - Z ω) + |Z ω - t * m_N0 N ω| +
        |t * m_N0 N ω - t * m_ρ| + |t * m_ρ - 1| := by
      rw [show W ω - 1 = (W ω - Z ω) + (Z ω - t * m_N0 N ω) +
        (t * m_N0 N ω - t * m_ρ) + (t * m_ρ - 1) by ring]
      have a1 := abs_add_le
        ((W ω - Z ω) + (Z ω - t * m_N0 N ω) + (t * m_N0 N ω - t * m_ρ)) (t * m_ρ - 1)
      have a2 := abs_add_le ((W ω - Z ω) + (Z ω - t * m_N0 N ω)) (t * m_N0 N ω - t * m_ρ)
      have a3 := abs_add_le (W ω - Z ω) (Z ω - t * m_N0 N ω)
      rw [abs_of_nonneg hWZ] at a3; linarith
    linarith [hω, h1, h2', h3, htm_eps, htri]
  have hW_sq : ∀ i : Fin (p N), Integrable (fun ω ↦ X N ω i k₀ ^ 2) P := fun i ↦ by
    simpa [sq] using (integral_col_pair_of_ident (hx_meas N) (hx_sq_int N) (hx_cov N)
      (hX_ident N k₀) i i).1
  have hW_int : Integrable W P := (integrable_finsetSum _ fun i _ ↦ hW_sq i).div_const _
  have hP1 : P {ω | ε / 4 ≤ W ω - Z ω} ≤ ENNReal.ofReal (δ' / 4) := by
    have hW_eq : ∫ ω, W ω ∂P = 1 := by
      simp only [W, integral_div, integral_finsetSum _ fun i _ ↦ hW_sq i]
      have hsq_eq : ∀ i : Fin (p N), ∫ ω, X N ω i k₀ ^ 2 ∂P = 1 := fun i ↦ by
        simpa [sq] using (integral_col_pair_of_ident (hx_meas N) (hx_sq_int N) (hx_cov N)
          (hX_ident N k₀) i i).2
      simp_rw [hsq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact div_self hp_pos.ne'
    have hZ_res := integral_leaveOneOut_weighted_quadForm
      (hx_meas N) (hx_sq_int N) (hx_cov N) (hX_indep N) (hX_ident N) k₀ ht_pos
      (fun _ ↦ t / (p N : ℝ)) measurable_const
      ⟨t / (p N : ℝ), fun _ _ ↦ by rw [abs_of_nonneg (by positivity)]⟩
    have hZ_eq : ∫ ω, Z ω ∂P = ∫ ω, t * m_N0 N ω ∂P := by
      rw [hZ_res.2]; congr 1; ext ω; simp only [m_N0, hN, ↓reduceDIte, k₀]; ring
    refine measure_ge_le_of_integral_le (fun ω ↦ sub_nonneg.mpr (hZ_le_W ω))
      (hW_int.sub hZ_res.1) (by positivity) ?_
    rw [integral_sub hW_int hZ_res.1, hW_eq, hZ_eq]; exact hE1.le
  have hP2 : P {ω | η ≤ |u ω - v ω|} ≤ ENNReal.ofReal (δ' / 4) := by
    have huv_bounds : ∀ ω, 0 ≤ u ω ∧ 0 ≤ v ω ∧ v ω ≤ C := fun ω ↦ by
      have hu0 : 0 ≤ u ω := mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (PosSemidef.quadForm_inv_add_smul_one_nonneg
          (posSemidef_colLeaveOneOut (fun j i ↦ X N ω i j) k₀) ht_pos _)
      have htr := trace_inv_add_smul_one_bounds
        (posSemidef_colLeaveOneOut (fun j i ↦ X N ω i j) k₀) ht_pos
      refine ⟨hu0, mul_nonneg (inv_nonneg.mpr hN_pos.le) htr.1, ?_⟩
      calc v ω ≤ (N : ℝ)⁻¹ * ((p N : ℝ) * t⁻¹) :=
            mul_le_mul_of_nonneg_left htr.2 (inv_nonneg.mpr hN_pos.le)
        _ = ((p N : ℝ) / (N : ℝ)) / t := by ring
        _ ≤ (ρ + 1) / t := div_le_div_of_nonneg_right hrat_hi ht_pos.le
    have hsub_ev : {ω | η ≤ |u ω - v ω|} ⊆
        {ω | c_markov ≤ quadErrorOfCols t k₀ (fun j i ↦ X N ω i j)} := fun ω hω ↦
      quad_diff_div_ge (huv_bounds ω).1 (huv_bounds ω).2.1 (huv_bounds ω).2.2 hη_pos hω
    have hquad_int : Integrable (fun ω ↦ quadErrorOfCols t k₀ (fun j i ↦ X N ω i j)) P := by
      have hq_ae := (measurable_quadErrorOfCols t k₀).comp_aemeasurable
        (AEMeasurable.of_eval fun j ↦ (hX_ident N j).aemeasurable_fst)
      refine ((hW_int.const_mul ((p N : ℝ) / ((N : ℝ) * t))).add
        (integrable_const (2 + C))).mono' hq_ae.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rcases huv_bounds ω with ⟨hu0, hv0, hvC⟩
      have hu_le : u ω ≤ ((p N : ℝ) / ((N : ℝ) * t)) * W ω := by
        rw [show u ω = ((p N : ℝ) / ((N : ℝ) * t)) * Z ω by
          simp only [u, Z]; field_simp [hp_pos.ne', hN_pos.ne', ht_pos.ne']]
        exact mul_le_mul_of_nonneg_left (hZ_le_W ω) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
        (mul_nonneg (by linarith) (sq_nonneg _)))]
      simp only [Pi.add_apply]
      change (u ω - v ω) ^ 2 / ((1 + u ω) * (1 + v ω) ^ 2) ≤ _
      rw [← algebraic_resolvent_diff_identity hu0 hv0]
      have h1 : (1 + u ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ (1 + v ω)⁻¹ := by positivity
      have h3 : (u ω - v ω) / (1 + v ω) ^ 2 ≤ u ω :=
        (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          (div_le_self hu0 (by nlinarith))
      linarith
    simp only [hN, ↓reduceDIte] at hE2
    exact (measure_mono hsub_ev).trans (measure_ge_le_of_integral_le
      (fun ω ↦ div_nonneg (sq_nonneg _) (mul_nonneg (by linarith [(huv_bounds ω).1]) (sq_nonneg _)))
      hquad_int hc_pos hE2.le)
  have hP3 : P {ω | ε / 4 ≤ |t * m_N0 N ω - t * m_ρ|} ≤ ENNReal.ofReal (δ' / 4) :=
    measure_ge_le_of_integral_le (fun _ ↦ abs_nonneg _)
      ((integrable_const (1 + |t * m_ρ|)).mono'
        (continuous_abs.measurable.comp_aemeasurable
          (((hmN0_ae N).const_mul t).sub aemeasurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact htmN0_abs_bdd N ω))
      (by positivity) hE3.le
  calc P {ω | ε ≤ |W ω - 1|}
      ≤ P ({ω | ε / 4 ≤ W ω - Z ω} ∪
          ({ω | η ≤ |u ω - v ω|} ∪ {ω | ε / 4 ≤ |t * m_N0 N ω - t * m_ρ|})) :=
        measure_mono hsub_union
    _ ≤ P {ω | ε / 4 ≤ W ω - Z ω} +
        (P {ω | η ≤ |u ω - v ω|} + P {ω | ε / 4 ≤ |t * m_N0 N ω - t * m_ρ|}) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (δ' / 4) + (ENNReal.ofReal (δ' / 4) + ENNReal.ofReal (δ' / 4)) :=
      add_le_add hP1 (add_le_add hP2 hP3)
    _ = ENNReal.ofReal (3 * δ' / 4) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal δ' := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ δ := hδ'_le

end PaperLib.ProbabilityTheory

end
