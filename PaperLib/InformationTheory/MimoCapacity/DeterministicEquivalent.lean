module

public import PaperLib.InformationTheory.MimoCapacity.CdsFixedPoint
public import PaperLib.InformationTheory.MimoCapacity.ResolventConcentration
public import PaperLib.InformationTheory.MimoCapacity.Weichselberger

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Couillet–Debbah–Silverstein Deterministic Equivalents and Non-Asymptotic Error Bounds

This module defines the Couillet–Debbah–Silverstein (CDS) deterministic equivalent ergodic sum-rate
functionals for multi-user Weichselberger MIMO multiple-access channels under both joint decoding
and independent decoding, proves nonnegativity and exact diagonal specialization, establishes a
non-asymptotic fixed-point resolvent trace concentration error bound by combining rank-1 resolvent
concentration with Yates weighted $\ell^1$ contraction, and provides concrete `Fin 2` numerical
witnesses and a dependent-entry counterexample under standard Lean axioms.

## Main declarations

* **General-PSD and diagonalized joint deterministic equivalents**:
  `InformationTheory.cdsJointDE`, `InformationTheory.cdsJointDE_def`,
  `InformationTheory.cdsJointDE_zero_cov`, `InformationTheory.cdsJointDE_nonneg`,
  `InformationTheory.cdsJointDiagDE`, `InformationTheory.cdsJointDiagDE_def`,
  `InformationTheory.cdsJointDiagDE_zero_power`, `InformationTheory.cdsJointDE_eq_diag`, and
  `InformationTheory.cdsJointDiagDE_nonneg`.
* **Independent-decoding deterministic equivalents**:
  `InformationTheory.cdsIndepUserDE`, `InformationTheory.cdsIndepUserDE_def`,
  `InformationTheory.cdsIndepUserDE_zero_cov`, `InformationTheory.cdsIndepSumDE`,
  `InformationTheory.cdsIndepSumDE_def`, `InformationTheory.cdsIndepSumDE_zero_cov`, and
  `InformationTheory.cdsIndepSumDE_eq_expanded`.
* **Non-asymptotic fixed-point resolvent trace concentration error bound**:
  `InformationTheory.abs_re_trace_mul_rank1Psi_inv_sub_rank1Resolvent_fixedPoint_le`.
* **Concrete `Fin 2` witness and dependent-entry counterexample**:
  `InformationTheory.exists_deterministicEquivalent_witness` and
  `InformationTheory.exists_dependent_entry_de_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace InformationTheory

/-! ### 1. Private log-determinant, trace, and resolvent perturbation helpers -/

private lemma posLogDet_mul_posSemidef_nonneg {m : ℕ} {Ξ Q : Matrix (Fin m) (Fin m) ℂ}
    (hΞ : Ξ.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ Matrix.posLogDet (Ξ * Q) := by
  set S : Matrix (Fin m) (Fin m) ℂ := CFC.sqrt Q
  have hsq : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).1.eq
  have hSΞS : (S * Ξ * S).PosSemidef := by
    simpa only [hS] using hΞ.mul_mul_conjTranspose_same S
  have hdet : (1 + Ξ * Q).det = (1 + S * Ξ * S).det := by
    calc (1 + Ξ * Q).det
        = (1 + (Ξ * S) * S).det := by rw [← hsq, Matrix.mul_assoc]
      _ = (1 + S * (Ξ * S)).det := Matrix.det_one_add_mul_comm (Ξ * S) S
      _ = (1 + S * Ξ * S).det := by simp only [Matrix.mul_assoc]
  rw [Matrix.posLogDet_def, hdet]
  exact hSΞS.posLogDet_nonneg

private lemma posLogDet_unitary_conj {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.posLogDet (U * M * Uᴴ) = Matrix.posLogDet M := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hU
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) + U * M * Uᴴ = U * (1 + M) * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU]
  have hdet : (U * (1 + M) * Uᴴ).det = (1 + M).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
      Matrix.det_one, one_mul]
  rw [Matrix.posLogDet_def, h1, hdet, ← Matrix.posLogDet_def]

private lemma cdsPsiGeneral_apply_zero_cov {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (γ : Fin K → Fin N → ℝ) (k : Fin K) (hQk : Q k = 0) (m : Fin (n k)) :
    cdsPsiGeneral UT Ω Q γ k m = 0 := by
  rw [cdsPsiGeneral_def]
  dsimp only
  have hS0 : CFC.sqrt (Q k) = 0 := by rw [hQk, CFC.sqrt_zero]
  simp [hS0]

private lemma cdsPsiGeneral_zero_cov {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (γ : Fin K → Fin N → ℝ) :
    cdsPsiGeneral UT Ω (0 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) γ = 0 := by
  ext k m
  exact cdsPsiGeneral_apply_zero_cov UT Ω 0 γ k rfl m

private lemma re_trace_rank1Cov_mul {L N : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (ω : Fin N → ℝ) (B : Matrix (Fin L) (Fin L) ℂ) :
    (rank1Cov FR ω * B).trace.re =
      ∑ i : Fin N, ω i * (star (FR.col i) ⬝ᵥ (B *ᵥ FR.col i)).re := by
  have htr : (rank1Cov FR ω * B).trace =
      ∑ i : Fin N, (ω i : ℂ) * (star (FR.col i) ⬝ᵥ (B *ᵥ FR.col i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rank1Cov_apply, dotProduct,
      Matrix.mulVec, Matrix.col_apply, Pi.star_apply, Complex.star_def, Finset.sum_mul,
      Finset.mul_sum]
    refine (Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
    ring
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_ofReal_mul]

private lemma posLogDet_sub_re_trace_inv_mul_nonneg {L : ℕ} {R : Matrix (Fin L) (Fin L) ℂ}
    (hR : R.PosSemidef) : ((1 + R)⁻¹ * R).trace.re ≤ Matrix.posLogDet R := by
  have hineq := hR.one_add_posDef.log_re_det_le_add_re_trace Matrix.PosDef.one
  have hlog1 : Real.log (1 : Matrix (Fin L) (Fin L) ℂ).det.re = 0 := by simp
  have hsub : (1 : Matrix (Fin L) (Fin L) ℂ) - (1 + R) = -R := by abel
  rw [hlog1, hsub, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, ← Matrix.posLogDet_def]
    at hineq
  linarith

private lemma re_trace_cdsRMat_mul_inv_eq {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    let γ := cdsGammaFixedPoint F UT Ω σsq Q
    let ψ := cdsPsiFixedPoint F UT Ω σsq Q
    let R := cdsRMat F Ω σsq ψ
    ((1 + R)⁻¹ * R).trace.re =
      ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), γ k i * Ω k i m * ψ k m := by
  intro γ ψ R
  have hcomm : ((1 + R)⁻¹ * R).trace.re = (R * (1 + R)⁻¹).trace.re := by
    rw [Matrix.trace_mul_comm]
  rw [hcomm]
  have hR_eq : R * (1 + R)⁻¹ =
      ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K,
        rank1Cov (F k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m) * (1 + R)⁻¹ := by
    rw [show R = cdsRMat F Ω σsq ψ from rfl, cdsRMat_def, Matrix.smul_mul, Finset.sum_mul]
  rw [hR_eq, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_sum,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [re_trace_rank1Cov_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfp := cdsGammaFixedPoint_eq F UT hΩ hσ Q k i
  change γ k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ ((1 + R)⁻¹ *ᵥ (F k).col i)).re at hfp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc σsq⁻¹ * (Ω k i m * ψ k m * (star ((F k).col i) ⬝ᵥ ((1 + R)⁻¹ *ᵥ (F k).col i)).re)
      = (σsq⁻¹ * (star ((F k).col i) ⬝ᵥ ((1 + R)⁻¹ *ᵥ (F k).col i)).re) *
          Ω k i m * ψ k m := by ring
    _ = γ k i * Ω k i m * ψ k m := by rw [← hfp]

/-! ### 2. General-PSD Couillet–Debbah–Silverstein deterministic equivalent -/

/-- General-PSD Couillet–Debbah–Silverstein (CDS) deterministic equivalent joint sum-rate
for a `K`-user Weichselberger MIMO multiple-access channel with receive eigenbases `F`,
transmit eigenbases `UT`, variance coupling profiles `Ω`, noise variance `σsq`, and transmit
covariances `Q`. -/
@[expose] def cdsJointDE {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) : ℝ :=
  ∑ k : Fin K,
    Matrix.posLogDet (cdsXiGeneral UT Ω (cdsGammaFixedPoint F UT Ω σsq Q) k * Q k) +
    Matrix.posLogDet (cdsRMat F Ω σsq (cdsPsiFixedPoint F UT Ω σsq Q)) -
    ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
      cdsGammaFixedPoint F UT Ω σsq Q k i * Ω k i m * cdsPsiFixedPoint F UT Ω σsq Q k m

/-- Definitional unfolding lemma for `InformationTheory.cdsJointDE`. -/
theorem cdsJointDE_def {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    cdsJointDE F UT Ω σsq Q =
      ∑ k : Fin K,
        Matrix.posLogDet (cdsXiGeneral UT Ω (cdsGammaFixedPoint F UT Ω σsq Q) k * Q k) +
        Matrix.posLogDet (cdsRMat F Ω σsq (cdsPsiFixedPoint F UT Ω σsq Q)) -
        ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
          cdsGammaFixedPoint F UT Ω σsq Q k i * Ω k i m *
            cdsPsiFixedPoint F UT Ω σsq Q k m := rfl

/-- Vanishing of `InformationTheory.cdsJointDE` at zero transmit covariances `Q = 0`. -/
@[simp]
theorem cdsJointDE_zero_cov {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) :
    cdsJointDE F UT Ω σsq 0 = 0 := by
  have hpsi : cdsPsiFixedPoint F UT Ω σsq (0 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) = 0 := by
    rw [cdsPsiFixedPoint_def, cdsPsiGeneral_zero_cov]
  simp [cdsJointDE_def, hpsi]

/-- **Nonnegativity of the CDS deterministic equivalent sum-rate**: whenever `0 < σsq`, `0 ≤ Ω`,
and each transmit covariance `Q k` is positive semidefinite, `0 ≤ cdsJointDE F UT Ω σsq Q`. -/
theorem cdsJointDE_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    0 ≤ cdsJointDE F UT Ω σsq Q := by
  rw [cdsJointDE_def]
  have hγ_nn := cdsGammaFixedPoint_nonneg F UT hΩ hσ Q
  have hψ_nn := cdsPsiFixedPoint_nonneg F UT hΩ hσ Q
  have hsum1 : 0 ≤ ∑ k : Fin K,
      Matrix.posLogDet (cdsXiGeneral UT Ω (cdsGammaFixedPoint F UT Ω σsq Q) k * Q k) :=
    Finset.sum_nonneg fun k _ ↦
      posLogDet_mul_posSemidef_nonneg (cdsXiGeneral_posSemidef UT hΩ hγ_nn k) (hQ k)
  have hR_psd := cdsRMat_posSemidef F hΩ hσ.le hψ_nn
  have hR_bound := posLogDet_sub_re_trace_inv_mul_nonneg hR_psd
  have htr_eq := re_trace_cdsRMat_mul_inv_eq F UT hΩ hσ Q
  dsimp only at htr_eq
  linarith

/-! ### 3. Diagonalized CDS deterministic equivalent and specialization -/

/-- Diagonalized Couillet–Debbah–Silverstein (CDS) deterministic equivalent joint sum-rate
for nonnegative transmit eigenmode power allocations `p : ∀ k, Fin (n k) → ℝ`. -/
@[expose] def cdsJointDiagDE {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (p : ∀ k, Fin (n k) → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin (n k),
    Real.log (1 + cdsGain Ω (cdsDiagFixedPoint F Ω σsq p) k m * p k m) +
    Matrix.posLogDet (cdsRMat F Ω σsq (cdsDiagPsiFixedPoint F Ω σsq p)) -
    ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
      cdsDiagFixedPoint F Ω σsq p k i * Ω k i m * cdsDiagPsiFixedPoint F Ω σsq p k m

/-- Definitional unfolding lemma for `InformationTheory.cdsJointDiagDE`. -/
theorem cdsJointDiagDE_def {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (p : ∀ k, Fin (n k) → ℝ) :
    cdsJointDiagDE F Ω σsq p =
      ∑ k : Fin K, ∑ m : Fin (n k),
        Real.log (1 + cdsGain Ω (cdsDiagFixedPoint F Ω σsq p) k m * p k m) +
        Matrix.posLogDet (cdsRMat F Ω σsq (cdsDiagPsiFixedPoint F Ω σsq p)) -
        ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
          cdsDiagFixedPoint F Ω σsq p k i * Ω k i m *
            cdsDiagPsiFixedPoint F Ω σsq p k m := rfl

/-- Vanishing of `InformationTheory.cdsJointDiagDE` at zero transmit powers `p = 0`. -/
@[simp]
theorem cdsJointDiagDE_zero_power {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) :
    cdsJointDiagDE F Ω σsq 0 = 0 := by
  have hpsi : cdsDiagPsiFixedPoint F Ω σsq (0 : ∀ k, Fin (n k) → ℝ) = 0 := by
    ext k m
    simp [cdsDiagPsiFixedPoint_def, cdsDiagPsi_def]
  simp [cdsJointDiagDE_def, hpsi]

/-- **Exact diagonal specialization of `cdsJointDE`**: when each transmit covariance diagonalizes
as `Q k = UT k * diagonal (p k) * (UT k)ᴴ` in the unitary eigenbasis `UT k` with `0 ≤ p k m`,
`cdsJointDE` coincides with `cdsJointDiagDE`. -/
theorem cdsJointDE_eq_diag {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {p : ∀ k, Fin (n k) → ℝ} (hp : ∀ k m, 0 ≤ p k m) :
    cdsJointDE F UT Ω σsq
        (fun k ↦ UT k * Matrix.diagonal (fun m ↦ (p k m : ℂ)) * (UT k)ᴴ) =
      cdsJointDiagDE F Ω σsq p := by
  rw [cdsJointDE_def, cdsJointDiagDE_def,
    cdsGammaFixedPoint_eq_of_diagonal F hUT hΩ hσ hp,
    cdsPsiFixedPoint_eq_of_diagonal F hUT hΩ hσ hp]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hUU : (UT k)ᴴ * UT k = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (hUT k)
  have hprod :
      cdsXiGeneral UT Ω (cdsDiagFixedPoint F Ω σsq p) k *
          (UT k * Matrix.diagonal (fun m ↦ (p k m : ℂ)) * (UT k)ᴴ) =
        UT k * Matrix.diagonal (fun m ↦
          ((cdsGain Ω (cdsDiagFixedPoint F Ω σsq p) k m * p k m : ℝ) : ℂ)) * (UT k)ᴴ := by
    rw [cdsXiGeneral_def]
    have hdiag :
        Matrix.diagonal (fun m ↦ (cdsGain Ω (cdsDiagFixedPoint F Ω σsq p) k m : ℂ)) *
            Matrix.diagonal (fun m ↦ (p k m : ℂ)) =
          Matrix.diagonal (fun m ↦
            ((cdsGain Ω (cdsDiagFixedPoint F Ω σsq p) k m * p k m : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext m; rw [Complex.ofReal_mul]
    calc (UT k * Matrix.diagonal (fun m ↦ (cdsGain Ω (cdsDiagFixedPoint F Ω σsq p) k m : ℂ)) *
            (UT k)ᴴ) * (UT k * Matrix.diagonal (fun m ↦ (p k m : ℂ)) * (UT k)ᴴ)
        = UT k * (Matrix.diagonal (fun m ↦ (cdsGain Ω (cdsDiagFixedPoint F Ω σsq p) k m : ℂ)) *
            ((UT k)ᴴ * UT k) * Matrix.diagonal (fun m ↦ (p k m : ℂ))) * (UT k)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = UT k * Matrix.diagonal (fun m ↦
            ((cdsGain Ω (cdsDiagFixedPoint F Ω σsq p) k m * p k m : ℝ) : ℂ)) * (UT k)ᴴ := by
          rw [hUU, Matrix.mul_one, hdiag]
  rw [hprod, posLogDet_unitary_conj (hUT k)]
  exact Matrix.posLogDet_diagonal fun m ↦ mul_nonneg
    (cdsGain_nonneg hΩ (cdsDiagFixedPoint_nonneg F hΩ hσ hp) k m) (hp k m)

/-- **Nonnegativity of the diagonalized CDS deterministic equivalent sum-rate**: whenever
`0 < σsq`, `0 ≤ Ω`, and `0 ≤ p`, `0 ≤ cdsJointDiagDE F Ω σsq p`. -/
theorem cdsJointDiagDE_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {p : ∀ k, Fin (n k) → ℝ} (hp : ∀ k m, 0 ≤ p k m) :
    0 ≤ cdsJointDiagDE F Ω σsq p := by
  have hU1 : ∀ k, (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) ∈ Matrix.unitaryGroup (Fin (n k)) ℂ :=
    fun _ ↦ one_mem _
  have hQ_psd : ∀ k,
      ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) * Matrix.diagonal (fun m ↦ (p k m : ℂ)) *
        (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)ᴴ).PosSemidef := fun k ↦
    (Matrix.posSemidef_diagonal_iff.2 fun m ↦
      RCLike.ofReal_nonneg.2 (hp k m)).mul_mul_conjTranspose_same 1
  rw [← cdsJointDE_eq_diag F hU1 hΩ hσ hp]
  exact cdsJointDE_nonneg F (fun _ ↦ 1) hΩ hσ hQ_psd

/-! ### 4. Independent-decoding CDS deterministic equivalents -/

/-- Single-user deterministic equivalent rate for user `k` under independent decoding (treating
other users as interference), defined as the marginal gain
`cdsJointDE F UT Ω σsq Q - cdsJointDE F UT Ω σsq (Function.update Q k 0)`. -/
@[expose] def cdsIndepUserDE {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) : ℝ :=
  cdsJointDE F UT Ω σsq Q - cdsJointDE F UT Ω σsq (Function.update Q k 0)

/-- Definitional unfolding lemma for `InformationTheory.cdsIndepUserDE`. -/
theorem cdsIndepUserDE_def {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) :
    cdsIndepUserDE F UT Ω σsq Q k =
      cdsJointDE F UT Ω σsq Q - cdsJointDE F UT Ω σsq (Function.update Q k 0) := rfl

/-- Vanishing of `InformationTheory.cdsIndepUserDE` at zero transmit covariances `Q = 0`. -/
@[simp]
theorem cdsIndepUserDE_zero_cov {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (k : Fin K) :
    cdsIndepUserDE F UT Ω σsq 0 k = 0 := by
  have hupd : Function.update (0 : ∀ k', Matrix (Fin (n k')) (Fin (n k')) ℂ) k 0 = 0 := by
    ext k' i j; by_cases hk : k' = k <;> simp [hk]
  simp [cdsIndepUserDE_def, hupd]

/-- Total deterministic equivalent sum-rate across all `K` users under independent decoding. -/
@[expose] def cdsIndepSumDE {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) : ℝ :=
  ∑ k : Fin K, cdsIndepUserDE F UT Ω σsq Q k

/-- Definitional unfolding lemma for `InformationTheory.cdsIndepSumDE`. -/
theorem cdsIndepSumDE_def {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    cdsIndepSumDE F UT Ω σsq Q = ∑ k : Fin K, cdsIndepUserDE F UT Ω σsq Q k := rfl

/-- Vanishing of `InformationTheory.cdsIndepSumDE` at zero transmit covariances `Q = 0`. -/
@[simp]
theorem cdsIndepSumDE_zero_cov {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) :
    cdsIndepSumDE F UT Ω σsq 0 = 0 := by
  simp [cdsIndepSumDE_def]

/-- **Expanded algebraic form of `cdsIndepSumDE`**: since setting `Q k = 0` in
`Function.update Q k 0` annihilates user `k`'s log-determinant and transmit auxiliary variables
`ψ_{k,m}`, `cdsIndepSumDE` decomposes cleanly into `K * cdsJointDE` minus the leave-one-user-out
receive log-determinants and residual user terms over `k' ∈ Finset.univ.erase k`. -/
theorem cdsIndepSumDE_eq_expanded {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    cdsIndepSumDE F UT Ω σsq Q =
      (K : ℝ) * cdsJointDE F UT Ω σsq Q -
        ∑ k : Fin K, Matrix.posLogDet (cdsRMat F Ω σsq
          (cdsPsiFixedPoint F UT Ω σsq (Function.update Q k 0))) -
        ∑ k : Fin K, ∑ k' ∈ Finset.univ.erase k,
          (Matrix.posLogDet (cdsXiGeneral UT Ω
              (cdsGammaFixedPoint F UT Ω σsq (Function.update Q k 0)) k' * Q k') -
            ∑ i : Fin N, ∑ m : Fin (n k'),
              cdsGammaFixedPoint F UT Ω σsq (Function.update Q k 0) k' i * Ω k' i m *
                cdsPsiFixedPoint F UT Ω σsq (Function.update Q k 0) k' m) := by
  rw [cdsIndepSumDE_def]
  simp_rw [cdsIndepUserDE_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hterm (k : Fin K) :
      cdsJointDE F UT Ω σsq (Function.update Q k 0) =
        Matrix.posLogDet (cdsRMat F Ω σsq
          (cdsPsiFixedPoint F UT Ω σsq (Function.update Q k 0))) +
        ∑ k' ∈ Finset.univ.erase k,
          (Matrix.posLogDet (cdsXiGeneral UT Ω
              (cdsGammaFixedPoint F UT Ω σsq (Function.update Q k 0)) k' * Q k') -
            ∑ i : Fin N, ∑ m : Fin (n k'),
              cdsGammaFixedPoint F UT Ω σsq (Function.update Q k 0) k' i * Ω k' i m *
                cdsPsiFixedPoint F UT Ω σsq (Function.update Q k 0) k' m) := by
    rw [cdsJointDE_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_log :
        Matrix.posLogDet (cdsXiGeneral UT Ω
          (cdsGammaFixedPoint F UT Ω σsq (Function.update Q k 0)) k *
          (Function.update Q k 0) k) = 0 := by
      simp
    have hk_psi :
        ∑ i : Fin N, ∑ m : Fin (n k),
          cdsGammaFixedPoint F UT Ω σsq (Function.update Q k 0) k i * Ω k i m *
            cdsPsiFixedPoint F UT Ω σsq (Function.update Q k 0) k m = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have h0 : cdsPsiFixedPoint F UT Ω σsq (Function.update Q k 0) k m = 0 := by
        rw [cdsPsiFixedPoint_def]
        exact cdsPsiGeneral_apply_zero_cov UT Ω (Function.update Q k 0) _ k
          (Function.update_self k 0 Q) m
      rw [h0, mul_zero]
    rw [hk_log, zero_add, hk_psi, zero_add, Finset.sum_sub_distrib]
    have hlog_eq :
        ∑ k' ∈ Finset.univ.erase k,
          Matrix.posLogDet (cdsXiGeneral UT Ω
            (cdsGammaFixedPoint F UT Ω σsq (Function.update Q k 0)) k' *
            (Function.update Q k 0) k') =
        ∑ k' ∈ Finset.univ.erase k,
          Matrix.posLogDet (cdsXiGeneral UT Ω
            (cdsGammaFixedPoint F UT Ω σsq (Function.update Q k 0)) k' * Q k') :=
      Finset.sum_congr rfl fun k' hk' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
    rw [hlog_eq]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-! ### 5. Non-asymptotic fixed-point resolvent trace concentration error bound -/

private lemma vecMulVec_col_eq_mul_conjTranspose {K L N : ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (a : CdsActiveCol F) :
    let A : Matrix (Fin L) (Fin 1) ℂ := Matrix.of fun l _ ↦ (F a.1.1) l a.1.2
    Matrix.vecMulVec ((F a.1.1).col a.1.2) (star ((F a.1.1).col a.1.2)) = A * Aᴴ := by
  intro A
  ext l₁ l₂
  simp [A, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.col_apply, Pi.star_apply]

private lemma rank1Psi_activeCol_eq {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (p : Fin K → Fin N → ℝ) (x : CdsActiveCol F → ℝ) :
    let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
    let R : CdsActiveCol F → Matrix (Fin L) (Fin L) ℂ :=
      fun a ↦ Matrix.vecMulVec ((F a.1.1).col a.1.2) (star ((F a.1.1).col a.1.2))
    let pAct : CdsActiveCol F → ℝ := fun a ↦ p a.1.1 a.1.2
    rank1Psi σsq R pAct x =
      (σsq : ℂ) • cdsPsiMat F (fun _ ↦ 1) σsq
        (cdsDiagPsi p (fun _ ↦ 1) (cdsExtendActive F x)) := by
  intro instF R pAct
  let _ : Fintype (CdsActiveCol F) := instF
  have hgain (k : Fin K) (i : Fin N) :
      cdsGain (fun _ : Fin K ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) (cdsExtendActive F x) k i =
        cdsExtendActive F x k i := by
    rw [cdsGain_def]
    simp [Matrix.one_apply]
  have hsum_active :
      (∑ k : Fin K, rank1Cov (F k) (fun i ↦ ∑ m : Fin N,
          (1 : Matrix (Fin N) (Fin N) ℝ) i m *
            cdsDiagPsi p (fun _ : Fin K ↦ 1) (cdsExtendActive F x) k m)) =
        ∑ a : CdsActiveCol F, ((pAct a / (1 + pAct a * x a) : ℝ) : ℂ) • R a := by
    have h1 :
        (∑ k : Fin K, rank1Cov (F k) (fun i ↦ ∑ m : Fin N,
            (1 : Matrix (Fin N) (Fin N) ℝ) i m *
              cdsDiagPsi p (fun _ : Fin K ↦ 1) (cdsExtendActive F x) k m)) =
          ∑ ki : (_ : Fin K) × Fin N,
            ((cdsDiagPsi p (fun _ : Fin K ↦ 1) (cdsExtendActive F x) ki.1 ki.2 : ℝ) : ℂ) •
              Matrix.vecMulVec ((F ki.1).col ki.2) (star ((F ki.1).col ki.2)) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext l₁ l₂
      simp only [rank1Cov_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Matrix.col_apply, Pi.star_apply, smul_eq_mul, Matrix.one_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_i :
          (∑ m : Fin N, (if i = m then (1 : ℝ) else 0) *
            cdsDiagPsi p (fun _ : Fin K ↦ 1) (cdsExtendActive F x) k m) =
          cdsDiagPsi p (fun _ : Fin K ↦ 1) (cdsExtendActive F x) k i := by
        simp
      rw [hsum_i, Complex.star_def, mul_assoc]
    rw [h1]
    have hfilt :
        (∑ a : CdsActiveCol F, ((pAct a / (1 + pAct a * x a) : ℝ) : ℂ) • R a) =
          ∑ ki ∈ Finset.univ.filter (fun ki : (_ : Fin K) × Fin N ↦ (F ki.1).col ki.2 ≠ 0),
            ((cdsDiagPsi p (fun _ : Fin K ↦ 1) (cdsExtendActive F x) ki.1 ki.2 : ℝ) : ℂ) •
              Matrix.vecMulVec ((F ki.1).col ki.2) (star ((F ki.1).col ki.2)) := by
      have heq_sub :
          (∑ a : CdsActiveCol F, ((pAct a / (1 + pAct a * x a) : ℝ) : ℂ) • R a) =
            ∑ a : CdsActiveCol F,
              ((cdsDiagPsi p (fun _ : Fin K ↦ 1) (cdsExtendActive F x) a.1.1 a.1.2 : ℝ) : ℂ) •
                Matrix.vecMulVec ((F a.1.1).col a.1.2) (star ((F a.1.1).col a.1.2)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [cdsDiagPsi_def, hgain, cdsExtendActive_def, dite_eq_left a.2]
      rw [heq_sub]
      exact (Finset.sum_subtype
        (p := fun ki : (_ : Fin K) × Fin N ↦ (F ki.1).col ki.2 ≠ 0)
        (Finset.univ.filter fun ki : (_ : Fin K) × Fin N ↦ (F ki.1).col ki.2 ≠ 0)
        (fun _ ↦ by simp)
        (fun ki ↦ ((cdsDiagPsi p (fun _ : Fin K ↦ 1) (cdsExtendActive F x) ki.1 ki.2 : ℝ) : ℂ) •
          Matrix.vecMulVec ((F ki.1).col ki.2) (star ((F ki.1).col ki.2)))).symm
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ki _ ↦ ?_
    by_cases hcol : (F ki.1).col ki.2 = 0 <;> simp [hcol]
  simp only [rank1Psi_def, cdsPsiMat_def, cdsRMat_def]
  rw [smul_add, smul_smul, Complex.ofReal_inv, hsum_active,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hσ.ne'), one_smul]

private lemma rank1Psi_activeCol_inv_eq {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (p : Fin K → Fin N → ℝ) (x : CdsActiveCol F → ℝ) :
    let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
    let R : CdsActiveCol F → Matrix (Fin L) (Fin L) ℂ :=
      fun a ↦ Matrix.vecMulVec ((F a.1.1).col a.1.2) (star ((F a.1.1).col a.1.2))
    let pAct : CdsActiveCol F → ℝ := fun a ↦ p a.1.1 a.1.2
    (rank1Psi σsq R pAct x)⁻¹ =
      ((σsq⁻¹ : ℝ) : ℂ) • (cdsPsiMat F (fun _ ↦ 1) σsq
        (cdsDiagPsi p (fun _ ↦ 1) (cdsExtendActive F x)))⁻¹ := by
  intro instF R pAct
  let _ : Fintype (CdsActiveCol F) := instF
  have hpsi := rank1Psi_activeCol_eq F hσ p x
  dsimp only at hpsi
  rw [hpsi]
  have hσ_ne : (σsq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  have : Invertible (σsq : ℂ) := invertibleOfNonzero hσ_ne
  set M := cdsPsiMat F (fun _ ↦ 1) σsq (cdsDiagPsi p (fun _ ↦ 1) (cdsExtendActive F x))
  by_cases hdet : IsUnit M.det
  · rw [Matrix.inv_smul M (σsq : ℂ) hdet, invOf_eq_inv, Complex.ofReal_inv]
  · have hM0 : M.det = 0 := by
      by_contra h
      exact hdet (isUnit_iff_ne_zero.2 h)
    have hdet_smul : ¬IsUnit (((σsq : ℂ) • M).det) := by
      rw [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
      simp [hM0]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet_smul,
      Matrix.nonsing_inv_apply_not_isUnit M hdet, smul_zero]

private lemma posSemidef_conjTranspose_mulVec_norm_sq_le {L : ℕ}
    {W : Matrix (Fin L) (Fin L) ℂ} {cW : ℝ}
    (hW : (((cW ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Wᴴ * W).PosSemidef)
    (w : Fin L → ℂ) :
    (star (W *ᵥ w) ⬝ᵥ (W *ᵥ w)).re ≤ cW ^ 2 * (star w ⬝ᵥ w).re := by
  have hq := hW.re_dotProduct_nonneg w
  have hdot : star (W *ᵥ w) ⬝ᵥ (W *ᵥ w) = star w ⬝ᵥ ((Wᴴ * W) *ᵥ w) := by
    rw [Matrix.star_mulVec W w, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
    ← hdot] at hq
  linarith

private lemma posSemidef_inv_mulVec_norm_sq_le {L : ℕ}
    {P : Matrix (Fin L) (Fin L) ℂ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (hP_le : (((c : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - P⁻¹).PosSemidef)
    (w : Fin L → ℂ) :
    (star (P⁻¹ *ᵥ w) ⬝ᵥ (P⁻¹ *ᵥ w)).re ≤ c ^ 2 * (star w ⬝ᵥ w).re := by
  have hP_inv_psd : P⁻¹.PosSemidef := hP.inv.posSemidef
  have hsq : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - P⁻¹ᴴ * P⁻¹).PosSemidef := by
    rw [hP_inv_psd.isHermitian.eq]
    exact posSemidef_mul_self_le hP_inv_psd hc hP_le
  exact posSemidef_conjTranspose_mulVec_norm_sq_le hsq w

private lemma posSemidef_self_mulVec_norm_sq_le {L : ℕ}
    {P : Matrix (Fin L) (Fin L) ℂ} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hP_le : (((c : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - P).PosSemidef)
    (w : Fin L → ℂ) :
    (star (P *ᵥ w) ⬝ᵥ (P *ᵥ w)).re ≤ c ^ 2 * (star w ⬝ᵥ w).re := by
  have hsq : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Pᴴ * P).PosSemidef := by
    rw [hP.isHermitian.eq]
    exact posSemidef_mul_self_le hP hc hP_le
  exact posSemidef_conjTranspose_mulVec_norm_sq_le hsq w

private lemma norm_trace_mul_rank1Psi_inv_sub_inv_le {L : ℕ} {α : Type*} [Fintype α]
    {σsq : ℝ} (hσ : 0 < σsq) {R : α → Matrix (Fin L) (Fin L) ℂ} (hR : ∀ a, (R a).PosSemidef)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    {x y : α → ℝ} (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (M : Matrix (Fin L) (Fin L) ℂ) {cM : ℝ} (hcM : 0 ≤ cM)
    (hM_le : ((cM ^ 2 : ℝ) : ℂ) • 1 - Mᴴ * M |>.PosSemidef) :
    ‖(M * ((rank1Psi σsq R p x)⁻¹ - (rank1Psi σsq R p y)⁻¹)).trace‖ ≤
      (σsq⁻¹ ^ 2 * cM) * ∑ b : α, (p b ^ 2 * (R b).trace.re) * |x b - y b| := by
  set U := rank1Psi σsq R p x
  set V := rank1Psi σsq R p y
  have hU_pd : U.PosDef := rank1Psi_posDef hσ hR hp hx
  have hV_pd : V.PosDef := rank1Psi_posDef hσ hR hp hy
  have hU_le := rank1Psi_inv_le_smul_one hσ hR hp hx
  have hV_le := rank1Psi_inv_le_smul_one hσ hR hp hy
  have hres : U⁻¹ - V⁻¹ = U⁻¹ * (V - U) * V⁻¹ := by
    have hU1 : U⁻¹ * U = 1 :=
      Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU_pd.isUnit)
    have hV1 : V * V⁻¹ = 1 :=
      Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV_pd.isUnit)
    calc U⁻¹ - V⁻¹
        = U⁻¹ * (V * V⁻¹) - (U⁻¹ * U) * V⁻¹ := by rw [hV1, hU1, Matrix.mul_one, Matrix.one_mul]
      _ = U⁻¹ * (V - U) * V⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
  have hVU : V - U =
      ∑ b : α, ((p b / (1 + p b * y b) - p b / (1 + p b * x b) : ℝ) : ℂ) • R b := by
    simp only [V, U, rank1Psi_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← sub_smul, Complex.ofReal_sub]
  have htr_sum : (M * (U⁻¹ - V⁻¹)).trace =
      ∑ b : α, ((p b / (1 + p b * y b) - p b / (1 + p b * x b) : ℝ) : ℂ) *
        ((V⁻¹ * M * U⁻¹) * R b).trace := by
    rw [hres, hVU]
    have hmul_sum : M * U⁻¹ *
        (∑ b : α, ((p b / (1 + p b * y b) - p b / (1 + p b * x b) : ℝ) : ℂ) • R b) * V⁻¹ =
        ∑ b : α, ((p b / (1 + p b * y b) - p b / (1 + p b * x b) : ℝ) : ℂ) •
          (M * U⁻¹ * R b * V⁻¹) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc] at hmul_sum ⊢
    rw [hmul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hassoc : M * (U⁻¹ * (R b * V⁻¹)) = (M * (U⁻¹ * R b)) * V⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
  have hX_vec : ∀ z : Fin L → ℂ,
      (star ((V⁻¹ * M * U⁻¹) *ᵥ z) ⬝ᵥ ((V⁻¹ * M * U⁻¹) *ᵥ z)).re ≤
        (σsq⁻¹ ^ 2 * cM) ^ 2 * (star z ⬝ᵥ z).re := by
    intro z
    have hV_vec := posSemidef_inv_mulVec_norm_sq_le hV_pd (inv_nonneg.2 hσ.le) hV_le
    have hM_vec := posSemidef_conjTranspose_mulVec_norm_sq_le hM_le
    have hU_vec := posSemidef_inv_mulVec_norm_sq_le hU_pd (inv_nonneg.2 hσ.le) hU_le
    calc (star ((V⁻¹ * M * U⁻¹) *ᵥ z) ⬝ᵥ ((V⁻¹ * M * U⁻¹) *ᵥ z)).re
        = (star (V⁻¹ *ᵥ (M *ᵥ (U⁻¹ *ᵥ z))) ⬝ᵥ (V⁻¹ *ᵥ (M *ᵥ (U⁻¹ *ᵥ z)))).re := by
            simp only [← Matrix.mulVec_mulVec]
      _ ≤ σsq⁻¹ ^ 2 * (star (M *ᵥ (U⁻¹ *ᵥ z)) ⬝ᵥ (M *ᵥ (U⁻¹ *ᵥ z))).re := hV_vec _
      _ ≤ σsq⁻¹ ^ 2 * (cM ^ 2 * (star (U⁻¹ *ᵥ z) ⬝ᵥ (U⁻¹ *ᵥ z)).re) :=
          mul_le_mul_of_nonneg_left (hM_vec _) (sq_nonneg _)
      _ ≤ σsq⁻¹ ^ 2 * (cM ^ 2 * (σsq⁻¹ ^ 2 * (star z ⬝ᵥ z).re)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hU_vec z) (sq_nonneg _)) (sq_nonneg _)
      _ = (σsq⁻¹ ^ 2 * cM) ^ 2 * (star z ⬝ᵥ z).re := by ring
  rw [htr_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hden_y : 0 < 1 + p b * y b := by linarith [mul_nonneg (hp b) (hy b)]
  have hden_x : 0 < 1 + p b * x b := by linarith [mul_nonneg (hp b) (hx b)]
  have hge_y : 1 ≤ 1 + p b * y b := le_add_of_nonneg_right (mul_nonneg (hp b) (hy b))
  have hge_x : 1 ≤ 1 + p b * x b := le_add_of_nonneg_right (mul_nonneg (hp b) (hx b))
  have hdiff_le : |p b / (1 + p b * y b) - p b / (1 + p b * x b)| ≤ p b ^ 2 * |x b - y b| := by
    have hsub : p b / (1 + p b * y b) - p b / (1 + p b * x b) =
        p b ^ 2 * (x b - y b) / ((1 + p b * y b) * (1 + p b * x b)) := by
      rw [div_sub_div _ _ hden_y.ne' hden_x.ne']
      ring
    rw [hsub, abs_div, abs_mul, abs_pow, abs_of_nonneg (hp b),
      abs_of_pos (mul_pos hden_y hden_x)]
    exact div_le_self (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (one_le_mul_of_one_le_of_one_le hge_y hge_x)
  have htr_le : ‖((V⁻¹ * M * U⁻¹) * R b).trace‖ ≤ (σsq⁻¹ ^ 2 * cM) * (R b).trace.re :=
    norm_trace_mul_posSemidef_le (by positivity) (hR b) hX_vec
  calc |p b / (1 + p b * y b) - p b / (1 + p b * x b)| * ‖((V⁻¹ * M * U⁻¹) * R b).trace‖
      ≤ (p b ^ 2 * |x b - y b|) * ((σsq⁻¹ ^ 2 * cM) * (R b).trace.re) :=
        mul_le_mul hdiff_le htr_le (norm_nonneg _) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    _ = (σsq⁻¹ ^ 2 * cM) * ((p b ^ 2 * (R b).trace.re) * |x b - y b|) := by ring

/-- **Non-asymptotic fixed-point resolvent trace concentration error bound**: combines the
single-step leave-one-out resolvent concentration bound
`norm_integral_trace_mul_rank1Psi_inv_sub_rank1Resolvent_le` with Yates weighted $\ell^1$
contraction `weighted_l1_contraction_bound` on the active-column CDS system `CdsActiveCol F`
whenever the contraction parameter
`θ = σsq⁻¹ ^ 2 * ∑ a : CdsActiveCol F, p a.1.1 a.1.2 ^ 2 * (R a).trace.re ^ 2` satisfies `θ < 1`. -/
theorem abs_re_trace_mul_rank1Psi_inv_sub_rank1Resolvent_fixedPoint_le
    {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) {p : Fin K → Fin N → ℝ} (hp : ∀ k i, 0 ≤ p k i)
    {cR : ℝ} (hcR : 0 ≤ cR)
    (hR_le : ∀ a : CdsActiveCol F,
      ((cR : ℂ) • 1 - Matrix.vecMulVec ((F a.1.1).col a.1.2)
        (star ((F a.1.1).col a.1.2))).PosSemidef)
    (hθ : σsq⁻¹ ^ 2 * ∑ a : CdsActiveCol F,
      p a.1.1 a.1.2 ^ 2 *
        (Matrix.vecMulVec ((F a.1.1).col a.1.2)
          (star ((F a.1.1).col a.1.2))).trace.re ^ 2 < 1)
    (M : Matrix (Fin L) (Fin L) ℂ) {cM : ℝ} (hcM : 0 ≤ cM)
    (hM_le : ((cM ^ 2 : ℝ) : ℂ) • 1 - Mᴴ * M |>.PosSemidef) :
    let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
    let μ_h := Measure.pi fun _ : CdsActiveCol F ↦
      ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin 1)
    let A : CdsActiveCol F → Matrix (Fin L) (Fin 1) ℂ :=
      fun a ↦ Matrix.of fun l _ ↦ (F a.1.1) l a.1.2
    let R : CdsActiveCol F → Matrix (Fin L) (Fin L) ℂ :=
      fun a ↦ Matrix.vecMulVec ((F a.1.1).col a.1.2) (star ((F a.1.1).col a.1.2))
    let pAct : CdsActiveCol F → ℝ := fun a ↦ p a.1.1 a.1.2
    let xStar : CdsActiveCol F → ℝ :=
      yatesFixedPoint (cdsInterference F (fun _ ↦ 1) σsq p)
    let eTilde : CdsActiveCol F → ℝ :=
      fun b ↦ ∫ h', (R b * rank1Resolvent σsq A pAct h').trace.re ∂μ_h
    let C_q : CdsActiveCol F → ℝ := fun b ↦
      Real.sqrt (3 * (σsq⁻¹ ^ 2 * (R b * R b).trace.re + (σsq⁻¹ * cR) ^ 2 +
        2 * σsq⁻¹ ^ 4 * cR ^ 2 * ∑ b' : CdsActiveCol F, pAct b' ^ 2 * (R b').trace.re ^ 2))
    let errOneStep : ℝ → ℝ := fun cMat ↦
      ∑ b : CdsActiveCol F, pAct b * (
        (pAct b / (1 + pAct b * eTilde b)) * C_q b *
          (σsq⁻¹ ^ 2 * cMat * Real.sqrt (cR * (R b).trace.re)) +
        (pAct b / (1 + pAct b * eTilde b)) * C_q b * (σsq⁻¹ ^ 2 * cMat * (R b).trace.re) +
        (1 + pAct b * eTilde b)⁻¹ * (σsq⁻¹ ^ 2 * cMat * cR))
    let θ : ℝ := σsq⁻¹ ^ 2 * ∑ a : CdsActiveCol F, pAct a ^ 2 * (R a).trace.re ^ 2
    |∫ h, (M * ((rank1Psi σsq R pAct xStar)⁻¹ -
        rank1Resolvent σsq A pAct h)).trace.re ∂μ_h| ≤
      (σsq⁻¹ ^ 2 * cM) * (1 - θ)⁻¹ *
        (∑ a : CdsActiveCol F, (pAct a ^ 2 * (R a).trace.re) * errOneStep (R a).trace.re) +
      errOneStep cM := by
  intro instF μ_h A R pAct xStar eTilde C_q errOneStep θ
  let _ : Fintype (CdsActiveCol F) := instF
  have hΩ1 : ∀ (_ : Fin K) (i m : Fin N), 0 ≤ (1 : Matrix (Fin N) (Fin N) ℝ) i m :=
    fun _ i m ↦ by simp only [Matrix.one_apply]; split_ifs <;> norm_num
  have hRA : ∀ a, R a = A a * (A a)ᴴ := fun a ↦ vecMulVec_col_eq_mul_conjTranspose F a
  have hR_psd : ∀ a, (R a).PosSemidef := fun a ↦ Matrix.posSemidef_vecMulVec_self_star _
  have hpAct : ∀ a, 0 ≤ pAct a := fun a ↦ hp a.1.1 a.1.2
  have hxStar_nn : ∀ a, 0 ≤ xStar a := fun a ↦
    ((isYates_cdsInterference F hΩ1 hσ hp).yatesFixedPoint_pos a).le
  have heT_nn : ∀ a, 0 ≤ eTilde a := fun a ↦
    integral_nonneg fun h' ↦
      (posSemidef_trace_mul_nonneg (hR_psd a) (rank1Resolvent_posDef hσ A hpAct h').posSemidef).1
  have hxStar_fp (a : CdsActiveCol F) :
      xStar a = (R a * (rank1Psi σsq R pAct xStar)⁻¹).trace.re := by
    have hfp := cdsDiagFixedPoint_eq F hΩ1 hσ hp a.1.1 a.1.2
    rw [cdsDiagFixedPoint_def, cdsExtendActive_def, dite_eq_left a.2] at hfp
    have hinv := rank1Psi_activeCol_inv_eq F hσ p xStar
    dsimp only at hinv
    rw [hinv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have htr_R : (R a * (cdsPsiMat F (fun _ ↦ 1) σsq
        (cdsDiagPsi p (fun _ ↦ 1) (cdsExtendActive F xStar)))⁻¹).trace =
        star ((F a.1.1).col a.1.2) ⬝ᵥ
          ((cdsPsiMat F (fun _ ↦ 1) σsq
            (cdsDiagPsi p (fun _ ↦ 1) (cdsExtendActive F xStar)))⁻¹ *ᵥ (F a.1.1).col a.1.2) := by
      rw [Matrix.trace_mul_comm]
      exact trace_mul_vecMulVec_eq _ _ _
    rw [htr_R]
    exact hfp
  have hdiff_bound (Mat : Matrix (Fin L) (Fin L) ℂ) {cMat : ℝ} (hcMat : 0 ≤ cMat)
      (hMat_le : ((cMat ^ 2 : ℝ) : ℂ) • 1 - Matᴴ * Mat |>.PosSemidef)
      (h : CdsActiveCol F → Fin 1 → ℂ) :
      ‖(Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ -
        rank1Resolvent σsq A pAct h)).trace‖ ≤ 2 * (σsq⁻¹ * cMat * (L : ℝ)) := by
    set D := (rank1Psi σsq R pAct eTilde)⁻¹ - rank1Resolvent σsq A pAct h
    rw [← Matrix.mul_one (Mat * D)]
    refine (norm_trace_mul_posSemidef_le (cX := 2 * (σsq⁻¹ * cMat)) (by positivity)
      Matrix.PosSemidef.one fun y ↦ ?_).trans_eq (by simp [Matrix.trace_one]; ring)
    have hU_v := posSemidef_inv_mulVec_norm_sq_le (rank1Psi_posDef hσ hR_psd hpAct heT_nn)
      (inv_nonneg.2 hσ.le) (rank1Psi_inv_le_smul_one hσ hR_psd hpAct heT_nn) y
    have hB_v := posSemidef_self_mulVec_norm_sq_le
      (rank1Resolvent_posDef hσ A hpAct h).posSemidef (inv_nonneg.2 hσ.le)
      (rank1Resolvent_le_smul_one hσ A hpAct h) y
    set u : Fin L → ℂ := (rank1Psi σsq R pAct eTilde)⁻¹ *ᵥ y
    set v : Fin L → ℂ := rank1Resolvent σsq A pAct h *ᵥ y
    have hD_vec : (star (D *ᵥ y) ⬝ᵥ (D *ᵥ y)).re ≤ (2 * σsq⁻¹) ^ 2 * (star y ⬝ᵥ y).re := by
      have hsub : D *ᵥ y = u - v := Matrix.sub_mulVec _ _ y
      have hpar : (star (u - v) ⬝ᵥ (u - v)).re + (star (u + v) ⬝ᵥ (u + v)).re =
          2 * (star u ⬝ᵥ u).re + 2 * (star v ⬝ᵥ v).re := by
        simp only [star_sub, star_add, sub_dotProduct, add_dotProduct, dotProduct_sub,
          dotProduct_add, Complex.sub_re, Complex.add_re]
        ring
      have huv_nn : 0 ≤ (star (u + v) ⬝ᵥ (u + v)).re := by
        simpa only [Matrix.one_mulVec, RCLike.re_to_complex] using
          Matrix.PosSemidef.one.re_dotProduct_nonneg (u + v)
      rw [hsub]
      linarith
    calc (star ((Mat * D) *ᵥ y) ⬝ᵥ ((Mat * D) *ᵥ y)).re
        = (star (Mat *ᵥ (D *ᵥ y)) ⬝ᵥ (Mat *ᵥ (D *ᵥ y))).re := by
            simp only [← Matrix.mulVec_mulVec]
      _ ≤ cMat ^ 2 * (star (D *ᵥ y) ⬝ᵥ (D *ᵥ y)).re :=
          posSemidef_conjTranspose_mulVec_norm_sq_le hMat_le _
      _ ≤ cMat ^ 2 * ((2 * σsq⁻¹) ^ 2 * (star y ⬝ᵥ y).re) :=
          mul_le_mul_of_nonneg_left hD_vec (sq_nonneg _)
      _ = (2 * (σsq⁻¹ * cMat)) ^ 2 * (star y ⬝ᵥ y).re := by ring
  have hint_trace (Mat : Matrix (Fin L) (Fin L) ℂ) {cMat : ℝ} (hcMat : 0 ≤ cMat)
      (hMat_le : ((cMat ^ 2 : ℝ) : ℂ) • 1 - Matᴴ * Mat |>.PosSemidef) :
      Integrable (fun h ↦
        (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ - rank1Resolvent σsq A pAct h)).trace) μ_h := by
    have hcont : Continuous (fun h ↦
        (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ - rank1Resolvent σsq A pAct h)).trace) := by
      have hB := continuous_rank1Resolvent hσ A hpAct
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
      fun_prop
    exact (integrable_const (2 * (σsq⁻¹ * cMat * (L : ℝ)))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ (hdiff_bound Mat hcMat hMat_le))
  have hconc (Mat : Matrix (Fin L) (Fin L) ℂ) {cMat : ℝ} (hcMat : 0 ≤ cMat)
      (hMat_le : ((cMat ^ 2 : ℝ) : ℂ) • 1 - Matᴴ * Mat |>.PosSemidef) :
      |∫ h, (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ -
          rank1Resolvent σsq A pAct h)).trace.re ∂μ_h| ≤ errOneStep cMat := by
    have hnorm := norm_integral_trace_mul_rank1Psi_inv_sub_rank1Resolvent_le hσ A hRA hpAct
      hcR hR_le Mat hcMat hMat_le
    dsimp only at hnorm
    have hre_comm :
        ∫ h, (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ -
            rank1Resolvent σsq A pAct h)).trace.re ∂μ_h =
          (∫ h, (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ -
            rank1Resolvent σsq A pAct h)).trace ∂μ_h).re := by
      have h := (Complex.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm (hint_trace Mat hcMat hMat_le)
      simpa only [Complex.reCLM_apply] using h
    rw [hre_comm]
    exact (Complex.abs_re_le_norm _).trans hnorm
  have hsplit (Mat : Matrix (Fin L) (Fin L) ℂ) {cMat : ℝ} (hcMat : 0 ≤ cMat)
      (hMat_le : ((cMat ^ 2 : ℝ) : ℂ) • 1 - Matᴴ * Mat |>.PosSemidef) :
      |∫ h, (Mat * ((rank1Psi σsq R pAct xStar)⁻¹ -
          rank1Resolvent σsq A pAct h)).trace.re ∂μ_h| ≤
        (σsq⁻¹ ^ 2 * cMat) *
          (∑ b : CdsActiveCol F, (pAct b ^ 2 * (R b).trace.re) * |xStar b - eTilde b|) +
        errOneStep cMat := by
    set c₀ : ℝ := (Mat * ((rank1Psi σsq R pAct xStar)⁻¹ -
      (rank1Psi σsq R pAct eTilde)⁻¹)).trace.re
    have hpt (h : CdsActiveCol F → Fin 1 → ℂ) :
        (Mat * ((rank1Psi σsq R pAct xStar)⁻¹ -
          rank1Resolvent σsq A pAct h)).trace.re =
        c₀ + (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ -
          rank1Resolvent σsq A pAct h)).trace.re := by
      dsimp only [c₀]
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, sub_add_sub_cancel]
    have hint_re : Integrable (fun h ↦
        (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ - rank1Resolvent σsq A pAct h)).trace.re) μ_h := by
      simpa only [RCLike.re_to_complex] using (hint_trace Mat hcMat hMat_le).re
    simp_rw [hpt]
    rw [integral_add (integrable_const c₀) hint_re, integral_const, probReal_univ, one_smul]
    calc |c₀ + ∫ h, (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ -
            rank1Resolvent σsq A pAct h)).trace.re ∂μ_h|
        ≤ |c₀| + |∫ h, (Mat * ((rank1Psi σsq R pAct eTilde)⁻¹ -
            rank1Resolvent σsq A pAct h)).trace.re ∂μ_h| := abs_add_le _ _
      _ ≤ ‖(Mat * ((rank1Psi σsq R pAct xStar)⁻¹ -
            (rank1Psi σsq R pAct eTilde)⁻¹)).trace‖ + errOneStep cMat :=
          add_le_add (Complex.abs_re_le_norm _) (hconc Mat hcMat hMat_le)
      _ ≤ (σsq⁻¹ ^ 2 * cMat) *
            (∑ b : CdsActiveCol F, (pAct b ^ 2 * (R b).trace.re) * |xStar b - eTilde b|) +
          errOneStep cMat :=
          add_le_add_left (norm_trace_mul_rank1Psi_inv_sub_inv_le hσ hR_psd hpAct
            hxStar_nn heT_nn Mat hcMat hMat_le) _
  let w : CdsActiveCol F → ℝ := fun a ↦ pAct a ^ 2 * (R a).trace.re
  let J : CdsActiveCol F → CdsActiveCol F → ℝ :=
    fun a b ↦ σsq⁻¹ ^ 2 * (R a).trace.re * (R b).trace.re * pAct b ^ 2
  have hw : ∀ a, 0 ≤ w a := fun a ↦
    mul_nonneg (sq_nonneg _) (re_trace_nonneg_of_posSemidef (hR_psd a)).1
  have hJ_nn : ∀ a b, 0 ≤ J a b := fun a b ↦
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (re_trace_nonneg_of_posSemidef (hR_psd a)).1)
      (re_trace_nonneg_of_posSemidef (hR_psd b)).1) (sq_nonneg _)
  have hθ_nn : 0 ≤ θ :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hJ_col (b : CdsActiveCol F) : ∑ a : CdsActiveCol F, w a * J a b ≤ θ * w b := by
    refine le_of_eq ?_
    dsimp only [w, J, θ]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have herr_nn (a : CdsActiveCol F) : 0 ≤ errOneStep (R a).trace.re := by
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (hpAct b) ?_
    have hden_b : 0 < 1 + pAct b * eTilde b := by linarith [mul_nonneg (hpAct b) (heT_nn b)]
    have hRa_nn : 0 ≤ (R a).trace.re := (re_trace_nonneg_of_posSemidef (hR_psd a)).1
    have hRb_nn : 0 ≤ (R b).trace.re := (re_trace_nonneg_of_posSemidef (hR_psd b)).1
    have hCq_nn : 0 ≤ C_q b := Real.sqrt_nonneg _
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (mul_nonneg (div_nonneg (hpAct b) hden_b.le) hCq_nn)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hRa_nn) (Real.sqrt_nonneg _))
    · exact mul_nonneg (mul_nonneg (div_nonneg (hpAct b) hden_b.le) hCq_nn)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hRa_nn) hRb_nn)
    · exact mul_nonneg (inv_nonneg.2 hden_b.le)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hRa_nn) hcR)
  have hΔ (a : CdsActiveCol F) :
      |xStar a - eTilde a| ≤
        ∑ b : CdsActiveCol F, J a b * |xStar b - eTilde b| + |errOneStep (R a).trace.re| := by
    rw [abs_of_nonneg (herr_nn a)]
    have hdiff_eq : xStar a - eTilde a =
        ∫ h', (R a * ((rank1Psi σsq R pAct xStar)⁻¹ -
          rank1Resolvent σsq A pAct h')).trace.re ∂μ_h := by
      rw [hxStar_fp a]
      have hsub : ∀ h',
          (R a * (rank1Psi σsq R pAct xStar)⁻¹).trace.re -
            (R a * rank1Resolvent σsq A pAct h').trace.re =
          (R a * ((rank1Psi σsq R pAct xStar)⁻¹ -
            rank1Resolvent σsq A pAct h')).trace.re := fun h' ↦ by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have hcont_b : Continuous (fun h' ↦ (R a * rank1Resolvent σsq A pAct h').trace.re) := by
        have hB := continuous_rank1Resolvent hσ A hpAct
        refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        fun_prop
      have hint_b : Integrable (fun h' ↦ (R a * rank1Resolvent σsq A pAct h').trace.re) μ_h := by
        refine (integrable_const (σsq⁻¹ * (R a).trace.re)).mono'
          hcont_b.aestronglyMeasurable (ae_of_all _ fun h' ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (posSemidef_trace_mul_nonneg (hR_psd a)
          (rank1Resolvent_posDef hσ A hpAct h').posSemidef).1]
        exact re_trace_mul_le_smul_of_posSemidef_le (rank1Resolvent_le_smul_one hσ A hpAct h')
          (hR_psd a)
      dsimp only [eTilde]
      have hc_int :
          (∫ _ : CdsActiveCol F → Fin 1 → ℂ,
            (R a * (rank1Psi σsq R pAct xStar)⁻¹).trace.re ∂μ_h) =
          (R a * (rank1Psi σsq R pAct xStar)⁻¹).trace.re := by simp
      rw [← hc_int, ← integral_sub (integrable_const _) hint_b]
      simp_rw [hsub]
    rw [hdiff_eq]
    have hRa_nn : 0 ≤ (R a).trace.re := (re_trace_nonneg_of_posSemidef (hR_psd a)).1
    have hRa_le : ((((R a).trace.re ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
        (R a)ᴴ * R a).PosSemidef := by
      rw [(hR_psd a).isHermitian.eq]
      exact posSemidef_mul_self_le (hR_psd a) hRa_nn (posSemidef_le_trace_smul_one (hR_psd a))
    refine (hsplit (R a) hRa_nn hRa_le).trans_eq ?_
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [J]
    ring
  have hθ' : θ < 1 := by
    dsimp only [θ, pAct, R]
    convert hθ
  have hcontr := (weighted_l1_contraction_bound hw hJ_nn hθ_nn hθ' hJ_col hΔ).2
  have herr_abs (a : CdsActiveCol F) : |errOneStep (R a).trace.re| = errOneStep (R a).trace.re :=
    abs_of_nonneg (herr_nn a)
  simp_rw [herr_abs] at hcontr
  refine (hsplit M hcM hM_le).trans ?_
  refine add_le_add_left ?_ _
  have hpref_nn : 0 ≤ σsq⁻¹ ^ 2 * cM := by positivity
  calc (σsq⁻¹ ^ 2 * cM) *
        (∑ b : CdsActiveCol F, (pAct b ^ 2 * (R b).trace.re) * |xStar b - eTilde b|)
      ≤ (σsq⁻¹ ^ 2 * cM) *
          ((1 - θ)⁻¹ * ∑ a : CdsActiveCol F, w a * errOneStep (R a).trace.re) :=
        mul_le_mul_of_nonneg_left hcontr hpref_nn
    _ = (σsq⁻¹ ^ 2 * cM) * (1 - θ)⁻¹ *
          (∑ a : CdsActiveCol F, (pAct a ^ 2 * (R a).trace.re) * errOneStep (R a).trace.re) := by
        dsimp only [w]; ring

/-! ### 6. Concrete `Fin 2` witness and dependent-entry counterexample -/

/-- **Concrete `Fin 2` deterministic-equivalent witness**: on a `K = 2, L = 2, N = 2` system with
Hadamard unitary transmit eigenbases `UT`, evaluates exact closed-form values of `cdsJointDiagDE`,
`cdsJointDE`, `cdsIndepUserDE`, and `cdsIndepSumDE` for both a symmetric two-active-user allocation
(`p = 2 / 3`, giving `4 * Real.log (4 / 3) + 2 * Real.log 2 - 1`) and a single-active-user
allocation (`p₀ = 2, p₁ = 0`, giving `4 * Real.log 2 - 1` and `0`). -/
theorem exists_deterministicEquivalent_witness :
    Nontrivial (Fin 2) ∧
      let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let Ω : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
      let U : Matrix (Fin 2) (Fin 2) ℂ :=
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
      let UT : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ U
      let pSym : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ _ ↦ 2 / 3
      let QSym : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((2 / 3 : ℝ) : ℂ) • 1
      let pOne : Fin 2 → Fin 2 → ℝ := ![ ![2, 2], ![0, 0] ]
      let QOne : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ (2 : ℂ) • 1, 0 ]
      0 ≤ cdsJointDE F UT Ω 1 QSym ∧
        cdsJointDE F UT Ω 1 QSym = cdsJointDiagDE F Ω 1 pSym ∧
        cdsJointDiagDE F Ω 1 pSym = 4 * Real.log (4 / 3) + 2 * Real.log 2 - 1 ∧
        cdsJointDE F UT Ω 1 QOne = cdsJointDiagDE F Ω 1 pOne ∧
        cdsJointDiagDE F Ω 1 pOne = 4 * Real.log 2 - 1 ∧
        cdsIndepUserDE F UT Ω 1 QOne 0 = 4 * Real.log 2 - 1 ∧
        cdsIndepUserDE F UT Ω 1 QOne 1 = 0 ∧
        cdsIndepSumDE F UT Ω 1 QOne = 4 * Real.log 2 - 1 := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  set Ω : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
  set U : Matrix (Fin 2) (Fin 2) ℂ :=
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
  set UT : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ U
  set pSym : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ _ ↦ 2 / 3
  set QSym : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((2 / 3 : ℝ) : ℂ) • 1
  set pOne : Fin 2 → Fin 2 → ℝ := ![ ![2, 2], ![0, 0] ]
  set QOne : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ (2 : ℂ) • 1, 0 ]
  have hΩ : ∀ k i m, 0 ≤ Ω k i m := fun k i m ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases m <;> norm_num [Ω]
  have hpSym : ∀ k m, 0 ≤ pSym k m := fun _ _ ↦ by norm_num [pSym]
  have hpOne : ∀ k m, 0 ≤ pOne k m := fun k m ↦ by
    fin_cases k <;> fin_cases m <;> norm_num [pOne]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2⁻¹ : ℂ) := by rw [sq, mul_inv_rev, hsq]
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      ring_nf <;> norm_num [hsq2]
  have hUT_mem : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ hU_mem
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hU_mem
  have hQSym_diag :
      (fun k ↦ UT k * Matrix.diagonal (fun m ↦ (pSym k m : ℂ)) * (UT k)ᴴ) = QSym := by
    ext k i j
    have hD : Matrix.diagonal (fun m : Fin 2 ↦ (pSym k m : ℂ)) = ((2 / 3 : ℝ) : ℂ) • 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pSym]
    change (U * Matrix.diagonal (fun m ↦ (pSym k m : ℂ)) * Uᴴ) i j = QSym k i j
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hQOne_diag :
      (fun k ↦ UT k * Matrix.diagonal (fun m ↦ (pOne k m : ℂ)) * (UT k)ᴴ) = QOne := by
    ext k i j
    fin_cases k
    · have hD : Matrix.diagonal (fun m : Fin 2 ↦ (pOne 0 m : ℂ)) = (2 : ℂ) • 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pOne]
      change (U * Matrix.diagonal (fun m ↦ (pOne 0 m : ℂ)) * Uᴴ) i j = QOne 0 i j
      rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      rfl
    · have hD : Matrix.diagonal (fun m : Fin 2 ↦ (pOne 1 m : ℂ)) = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pOne]
      change (U * Matrix.diagonal (fun m ↦ (pOne 1 m : ℂ)) * Uᴴ) i j = QOne 1 i j
      rw [hD, Matrix.mul_zero, Matrix.zero_mul]
      rfl
  have hR_eval (ψ : Fin 2 → Fin 2 → ℝ) :
      cdsRMat F Ω 1 ψ = Matrix.diagonal fun i : Fin 2 ↦ ((ψ 0 i + ψ 1 i : ℝ) : ℂ) := by
    rw [cdsRMat_def, Fin.sum_univ_two]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [rank1Cov_apply, Ω, F, Fin.sum_univ_two]
  have hfp_half (p : Fin 2 → Fin 2 → ℝ) (hp : ∀ k m, 0 ≤ p k m)
      (hR1 : cdsRMat F Ω 1 (cdsDiagPsi p Ω (fun _ _ ↦ 1 / 2)) = 1) :
      cdsDiagFixedPoint F Ω 1 p = fun _ _ ↦ 1 / 2 := by
    have hcand : (∀ (k i : Fin 2), 0 ≤ (1 / 2 : ℝ)) ∧
        ∀ (k i : Fin 2), (1 / 2 : ℝ) = (1 : ℝ)⁻¹ * (star ((F k).col i) ⬝ᵥ
          ((cdsPsiMat F Ω 1 (cdsDiagPsi p Ω (fun _ _ ↦ 1 / 2)))⁻¹ *ᵥ (F k).col i)).re := by
      refine ⟨fun _ _ ↦ by norm_num, fun k i ↦ ?_⟩
      have hPsi_inv : (cdsPsiMat F Ω 1 (cdsDiagPsi p Ω (fun _ _ ↦ 1 / 2)))⁻¹ =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [cdsPsiMat_def, hR1]
        apply Matrix.inv_eq_right_inv
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [hPsi_inv]
      fin_cases k <;> fin_cases i <;>
        simp [F, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    exact (existsUnique_cdsDiagFixedPoint F hΩ zero_lt_one hp).unique
      ⟨cdsDiagFixedPoint_nonneg F hΩ zero_lt_one hp,
        cdsDiagFixedPoint_eq F hΩ zero_lt_one hp⟩ hcand
  have hfp_sym : cdsDiagFixedPoint F Ω 1 pSym = fun _ _ ↦ 1 / 2 :=
    hfp_half pSym hpSym (by
      rw [hR_eval]
      ext a b; fin_cases a <;> fin_cases b <;>
        norm_num [cdsDiagPsi_def, cdsGain_def, Ω, pSym, Fin.sum_univ_two])
  have hval_sym : cdsJointDiagDE F Ω 1 pSym = 4 * Real.log (4 / 3) + 2 * Real.log 2 - 1 := by
    have hpsi : cdsDiagPsiFixedPoint F Ω 1 pSym = fun _ _ ↦ 1 / 2 := by
      ext k m
      rw [cdsDiagPsiFixedPoint_def, hfp_sym]
      fin_cases k <;> fin_cases m <;>
        norm_num [cdsDiagPsi_def, cdsGain_def, Ω, pSym, Fin.sum_univ_two]
    have hR : cdsRMat F Ω 1 (cdsDiagPsiFixedPoint F Ω 1 pSym) =
        Matrix.diagonal fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ) := by
      rw [hpsi, hR_eval]
      congr 1; funext i; norm_num
    rw [cdsJointDiagDE_def, hR,
      Matrix.posLogDet_diagonal (n := Fin 2) (d := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one),
      hfp_sym, hpsi]
    simp [Ω, pSym, Fin.sum_univ_two]
    norm_num
    ring
  have hfp_one : cdsDiagFixedPoint F Ω 1 pOne = fun _ _ ↦ 1 / 2 :=
    hfp_half pOne hpOne (by
      rw [hR_eval]
      ext a b; fin_cases a <;> fin_cases b <;>
        norm_num [cdsDiagPsi_def, cdsGain_def, Ω, pOne, Fin.sum_univ_two])
  have hval_one : cdsJointDiagDE F Ω 1 pOne = 4 * Real.log 2 - 1 := by
    have hpsi : cdsDiagPsiFixedPoint F Ω 1 pOne = ![ ![1, 1], ![0, 0] ] := by
      ext k m
      rw [cdsDiagPsiFixedPoint_def, hfp_one]
      fin_cases k <;> fin_cases m <;>
        norm_num [cdsDiagPsi_def, cdsGain_def, Ω, pOne, Fin.sum_univ_two]
    have hR : cdsRMat F Ω 1 (cdsDiagPsiFixedPoint F Ω 1 pOne) =
        Matrix.diagonal fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ) := by
      rw [hpsi, hR_eval]
      congr 1; funext i; fin_cases i <;> norm_num
    rw [cdsJointDiagDE_def, hR,
      Matrix.posLogDet_diagonal (n := Fin 2) (d := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one),
      hfp_one, hpsi]
    simp [Ω, pOne, Fin.sum_univ_two]
    norm_num
    ring
  have hde_sym : cdsJointDE F UT Ω 1 QSym = cdsJointDiagDE F Ω 1 pSym := by
    rw [← hQSym_diag]; exact cdsJointDE_eq_diag F hUT_mem hΩ zero_lt_one hpSym
  have hde_one : cdsJointDE F UT Ω 1 QOne = cdsJointDiagDE F Ω 1 pOne := by
    rw [← hQOne_diag]; exact cdsJointDE_eq_diag F hUT_mem hΩ zero_lt_one hpOne
  have hupd0 : Function.update QOne 0 0 = 0 := by
    ext k i j; fin_cases k <;> simp [QOne]
  have hupd1 : Function.update QOne 1 0 = QOne := by
    ext k i j; fin_cases k <;> simp [QOne]
  have hindep0 : cdsIndepUserDE F UT Ω 1 QOne 0 = 4 * Real.log 2 - 1 := by
    rw [cdsIndepUserDE_def, hupd0, cdsJointDE_zero_cov, sub_zero, hde_one, hval_one]
  have hindep1 : cdsIndepUserDE F UT Ω 1 QOne 1 = 0 := by
    rw [cdsIndepUserDE_def, hupd1, sub_self]
  have hindepSum : cdsIndepSumDE F UT Ω 1 QOne = 4 * Real.log 2 - 1 := by
    rw [cdsIndepSumDE_def, Fin.sum_univ_two, hindep0, hindep1, add_zero]
  exact ⟨hde_sym ▸ cdsJointDiagDE_nonneg F hΩ zero_lt_one hpSym,
    hde_sym, hval_sym, hde_one, hval_one, hindep0, hindep1, hindepSum⟩

/-- **Dependent-entry counterexample to the i.i.d. deterministic equivalent**: on a `2 × 2`
single-user Weichselberger channel (`FR = 1`, `UT = 1`, `Ωtilde_{i,j} = 1 / √2`, `Ω_{i,j} = 1 / 2`,
`σsq = 1`, `Q = (3 / 4) • 1`), a rank-1 correlated channel matrix `Htilde(z)_{i,j} = z_0` driven by
a single standard proper complex Gaussian scalar `z_0` has the exact same entrywise mean `0`,
second moment `1`, and marginal distribution as an i.i.d. standard complex Gaussian matrix, yet its
expected mutual information is strictly smaller than
`cdsJointDE = cdsJointDiagDE = 4 * log(3/2) - 2/3`. -/
theorem exists_dependent_entry_de_counterexample :
    ∃ (μ : Measure (Fin 1 → ℂ)) (Htilde : (Fin 1 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ),
      IsProbabilityMeasure μ ∧
      let FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let UT : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ :=
        fun _ ↦ Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹
      let Ω : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ :=
        fun _ ↦ Matrix.of fun _ _ ↦ 2⁻¹
      let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((3 / 4 : ℝ) : ℂ) • 1
      let p : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ _ ↦ 3 / 4
      (∀ i j,
        HasLaw (fun z ↦ Htilde z i j)
          ((ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin 1)).map (fun w ↦ w 0)) μ ∧
        ∫ z, Htilde z i j ∂μ = 0 ∧
        ∫ z, ‖Htilde z i j‖ ^ 2 ∂μ = 1) ∧
      (∫ z, Matrix.posLogDet ((1⁻¹ : ℂ) •
        (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z) * Q 0 *
          (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z))ᴴ)) ∂μ) <
        cdsJointDE FR UT Ω 1 Q ∧
      cdsJointDE FR UT Ω 1 Q = cdsJointDiagDE FR Ω 1 p ∧
      cdsJointDiagDE FR Ω 1 p = 4 * Real.log (3 / 2) - 2 / 3 := by
  let μ := ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin 1)
  let Htilde : (Fin 1 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ Matrix.of fun _ _ ↦ z 0
  refine ⟨μ, Htilde, inferInstance, ?_⟩
  dsimp only
  set FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  set UT : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  set Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹
  set Ω : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun _ _ ↦ 2⁻¹
  set Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((3 / 4 : ℝ) : ℂ) • 1
  set p : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ _ ↦ 3 / 4
  have hnorm_sq : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) μ ∧
      ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂μ = 1 := by
    let E : Matrix (Fin 1) (Fin 1) ℂ := 1
    have hint : Integrable (fun z : Fin 1 → ℂ ↦ (star z ⬝ᵥ E *ᵥ z).re) μ := by
      simpa only [RCLike.re_to_complex] using
        (ProbabilityTheory.integrable_dotProduct_mulVec_standardComplexGaussianVector E).re
    have heq (z : Fin 1 → ℂ) : (star z ⬝ᵥ E *ᵥ z).re = ‖z 0‖ ^ 2 := by
      have hdot : star z ⬝ᵥ E *ᵥ z = star (z 0) * z 0 := by simp [E, dotProduct]
      rw [hdot, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    simp_rw [heq] at hint
    refine ⟨hint, ?_⟩
    simp_rw [← heq]
    have hre := (Complex.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm
      (ProbabilityTheory.integrable_dotProduct_mulVec_standardComplexGaussianVector E)
    simp only [Complex.reCLM_apply] at hre
    rw [hre, ProbabilityTheory.integral_dotProduct_mulVec_standardComplexGaussianVector E]
    simp [E]
  have hint_id : Integrable (fun z : Fin 1 → ℂ ↦ z) μ :=
    ((integrable_const (1 : ℝ)).add hnorm_sq.1).mono' continuous_id.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        dsimp only [Pi.add_apply]
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; fin_cases i
        change ‖z 0‖ ≤ 1 + ‖z 0‖ ^ 2
        nlinarith [sq_nonneg (‖z 0‖ - 1)])
  have hmarg : ∀ i j,
      HasLaw (fun z ↦ Htilde z i j) (μ.map (fun w ↦ w 0)) μ ∧
      ∫ z, Htilde z i j ∂μ = 0 ∧
      ∫ z, ‖Htilde z i j‖ ^ 2 ∂μ = 1 := by
    intro i j
    have hev : (fun z : Fin 1 → ℂ ↦ Htilde z i j) = fun z ↦ z 0 := rfl
    rw [hev]
    refine ⟨⟨(continuous_apply (0 : Fin 1)).aemeasurable, rfl⟩, ?_, hnorm_sq.2⟩
    have hid : ∫ z : Fin 1 → ℂ, z ∂μ = 0 :=
      ProbabilityTheory.integral_id_standardComplexGaussianVectorMeasure (Fin 1)
    have hcomm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ)
      (0 : Fin 1)).integral_comp_comm hint_id
    change ∫ z : Fin 1 → ℂ, z 0 ∂μ =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1))
        (∫ z : Fin 1 → ℂ, z ∂μ) at hcomm
    rw [hcomm, hid, map_zero]
  have hpt_det (z : Fin 1 → ℂ) :
      Matrix.posLogDet ((1⁻¹ : ℂ) •
        (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z) * Q 0 *
          (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z))ᴴ)) =
      Real.log (1 + (3 / 2 : ℝ) * ‖z 0‖ ^ 2) := by
    have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    have hsq2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2⁻¹ : ℂ) := by rw [sq, hsq]
    have hmul_z : z 0 * star (z 0) = ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    let W₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)],
                  ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]]
    have hW : weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z) = (z 0) • W₀ := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [FR, UT, Ωtilde, Htilde, W₀] <;> ring
    have hWQW : W₀ * Q 0 * W₀ᴴ =
        Matrix.of ![![((3 / 4 : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)],
                    ![((3 / 4 : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)]] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [W₀, Q, Matrix.mul_apply, Complex.conj_ofReal] <;>
        ring_nf <;> norm_num [hsq2]
    have hmat :
        (1⁻¹ : ℂ) • (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z) * Q 0 *
          (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z))ᴴ) =
        Matrix.of ![![(((3 / 4 : ℝ) * ‖z 0‖ ^ 2 : ℝ) : ℂ),
                      (((3 / 4 : ℝ) * ‖z 0‖ ^ 2 : ℝ) : ℂ)],
                    ![(((3 / 4 : ℝ) * ‖z 0‖ ^ 2 : ℝ) : ℂ),
                      (((3 / 4 : ℝ) * ‖z 0‖ ^ 2 : ℝ) : ℂ)]] := by
      rw [hW, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, inv_one, one_mul, hmul_z, hWQW]
      ext a b
      fin_cases a <;> fin_cases b <;> simp <;> ring
    have hdet :
        (1 + (1⁻¹ : ℂ) • (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z) * Q 0 *
          (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z))ᴴ)).det =
        ((1 + (3 / 2 : ℝ) * ‖z 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [hmat, Matrix.det_fin_two]
      simp [Matrix.add_apply]
      ring
    rw [Matrix.posLogDet_def, hdet, Complex.ofReal_re]
  have hjensen_pt (z : Fin 1 → ℂ) :
      Real.log (1 + (3 / 2 : ℝ) * ‖z 0‖ ^ 2) ≤
        Real.log (5 / 2) + (3 / 5 : ℝ) * (‖z 0‖ ^ 2 - 1) := by
    have hpos : 0 < (1 + (3 / 2 : ℝ) * ‖z 0‖ ^ 2) / (5 / 2 : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    linarith
  have hint_log : Integrable (fun z : Fin 1 → ℂ ↦ Real.log (1 + (3 / 2 : ℝ) * ‖z 0‖ ^ 2)) μ := by
    have hcont : Continuous (fun z : Fin 1 → ℂ ↦ Real.log (1 + (3 / 2 : ℝ) * ‖z 0‖ ^ 2)) :=
      Continuous.log (by fun_prop) (fun z ↦ by positivity)
    refine (hnorm_sq.1.const_mul (3 / 2 : ℝ)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hnn : 0 ≤ Real.log (1 + (3 / 2 : ℝ) * ‖z 0‖ ^ 2) :=
      Real.log_nonneg (by linarith [sq_nonneg ‖z 0‖])
    rw [Real.norm_of_nonneg hnn]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hint_rhs : Integrable (fun z : Fin 1 → ℂ ↦
      Real.log (5 / 2) + (3 / 5 : ℝ) * (‖z 0‖ ^ 2 - 1)) μ :=
    (integrable_const _).add ((hnorm_sq.1.sub (integrable_const 1)).const_mul _)
  have hint_le :
      (∫ z, Matrix.posLogDet ((1⁻¹ : ℂ) •
        (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z) * Q 0 *
          (weichselbergerChannel (FR 0) (UT 0) (Ωtilde 0) (Htilde z))ᴴ)) ∂μ) ≤
        Real.log (5 / 2) := by
    simp_rw [hpt_det]
    refine (integral_mono hint_log hint_rhs hjensen_pt).trans_eq ?_
    have hlin :
        ∫ z : Fin 1 → ℂ, (Real.log (5 / 2) + (3 / 5 : ℝ) * (‖z 0‖ ^ 2 - 1)) ∂μ =
          (∫ _ : Fin 1 → ℂ, Real.log (5 / 2) ∂μ) +
            ∫ z : Fin 1 → ℂ, (3 / 5 : ℝ) * (‖z 0‖ ^ 2 - 1) ∂μ :=
      integral_add (integrable_const _) ((hnorm_sq.1.sub (integrable_const 1)).const_mul _)
    rw [hlin, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hnorm_sq.1 (integrable_const 1), hnorm_sq.2, integral_const,
      probReal_univ, one_smul]
    ring
  have hΩ : ∀ k i m, 0 ≤ Ω k i m := fun k i m ↦ by
    fin_cases k; fin_cases i <;> fin_cases m <;> norm_num [Ω]
  have hp : ∀ k m, 0 ≤ p k m := fun _ _ ↦ by norm_num [p]
  have hfp : cdsDiagFixedPoint FR Ω 1 p = fun _ _ ↦ 2 / 3 := by
    have hcand : (∀ (_ : Fin 1) (_ : Fin 2), 0 ≤ (2 / 3 : ℝ)) ∧
        ∀ (k : Fin 1) (i : Fin 2), (2 / 3 : ℝ) = (1 : ℝ)⁻¹ * (star ((FR k).col i) ⬝ᵥ
          ((cdsPsiMat FR Ω 1 (cdsDiagPsi p Ω (fun _ _ ↦ 2 / 3)))⁻¹ *ᵥ (FR k).col i)).re := by
      refine ⟨fun _ _ ↦ by norm_num, fun k i ↦ ?_⟩
      have hR : cdsRMat FR Ω 1 (cdsDiagPsi p Ω (fun _ _ ↦ 2 / 3)) =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [cdsRMat_def, rank1Cov_apply, cdsDiagPsi_def, Ω, p, FR,
            Fin.sum_univ_two] <;> norm_num
      have hPsi_inv : (cdsPsiMat FR Ω 1 (cdsDiagPsi p Ω (fun _ _ ↦ 2 / 3)))⁻¹ =
          ((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [cdsPsiMat_def, hR]
        apply Matrix.inv_eq_right_inv
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [hPsi_inv]
      fin_cases k; fin_cases i <;>
        simp [FR, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    exact (existsUnique_cdsDiagFixedPoint FR hΩ zero_lt_one hp).unique
      ⟨cdsDiagFixedPoint_nonneg FR hΩ zero_lt_one hp,
        cdsDiagFixedPoint_eq FR hΩ zero_lt_one hp⟩ hcand
  have hval_diag : cdsJointDiagDE FR Ω 1 p = 4 * Real.log (3 / 2) - 2 / 3 := by
    have hpsi : cdsDiagPsiFixedPoint FR Ω 1 p = fun _ _ ↦ 1 / 2 := by
      ext k m
      rw [cdsDiagPsiFixedPoint_def, hfp]
      fin_cases k; fin_cases m <;>
        norm_num [cdsDiagPsi_def, cdsGain_def, Ω, p, Fin.sum_univ_two]
    have hR : cdsRMat FR Ω 1 (cdsDiagPsiFixedPoint FR Ω 1 p) =
        Matrix.diagonal fun _ : Fin 2 ↦ ((1 / 2 : ℝ) : ℂ) := by
      rw [hpsi]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [cdsRMat_def, Ω, FR, Fin.sum_univ_two]
    rw [cdsJointDiagDE_def, hR,
      Matrix.posLogDet_diagonal (n := Fin 2) (d := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num),
      hfp, hpsi]
    simp [Ω, p]
    norm_num
    ring
  have hQ_diag :
      (fun k ↦ UT k * Matrix.diagonal (fun m ↦ (p k m : ℂ)) * (UT k)ᴴ) = Q := by
    ext k i j
    fin_cases k; fin_cases i <;> fin_cases j <;> simp [UT, Q, p]
  have hde_eq : cdsJointDE FR UT Ω 1 Q = cdsJointDiagDE FR Ω 1 p := by
    rw [← hQ_diag]
    exact cdsJointDE_eq_diag FR (fun _ ↦ one_mem _) hΩ zero_lt_one hp
  have hstrict : Real.log (5 / 2) < 4 * Real.log (3 / 2) - 2 / 3 := by
    have hexp_pow : (Real.exp (2 / 3 : ℝ)) ^ 3 < (81 / 40 : ℝ) ^ 3 := by
      have h1 : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [h1]
      have h2 := Real.exp_one_lt_d9
      have h3 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    have hexp_lt : Real.exp (2 / 3 : ℝ) < 81 / 40 :=
      (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide)).1 hexp_pow
    have hlog_gt : (2 / 3 : ℝ) < Real.log (81 / 40) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp_lt
    have hlog_id : Real.log (81 / 40 : ℝ) = 4 * Real.log (3 / 2) - Real.log (5 / 2) := by
      have h1 : (81 / 40 : ℝ) = (3 / 2 : ℝ) ^ 4 / (5 / 2 : ℝ) := by norm_num
      rw [h1, Real.log_div (by positivity) (by norm_num), Real.log_pow]
      ring
    linarith
  refine ⟨hmarg, ?_, hde_eq, hval_diag⟩
  rw [hde_eq, hval_diag]
  exact lt_of_le_of_lt hint_le hstrict

end InformationTheory
