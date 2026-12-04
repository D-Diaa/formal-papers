/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeResolvent
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Bai–Silverstein `O(n⁻¹)` Edge Correction and Spectral Matrix Identities

This file defines the holomorphic `O(n⁻¹)` Bai–Silverstein edge correction `edgeCorrection` and its
constituent spectral traces/diagonals, proves its holomorphicity, realness on `[a₀, b₀]`, and
dimension-independent norm bound on an edge window `U`, and proves the spectral diagonalization,
uniform operator-norm bound, trace, and diagonal matrix identities for
`D = (b • ofRealMat A - z • 1)⁻¹` and `CFC.sqrt A`.

## Main definitions

* `ProbabilityTheory.edgeDetBeta`, `ProbabilityTheory.edgeDetResolvent`: deterministic edge
  parameter `b₀(z) = -z m₀(z)` and edge resolvent `D₀(z) = (b₀(z) • ofRealMat A - z • 1)⁻¹`.
* `ProbabilityTheory.edgeJ`, `ProbabilityTheory.edgeT1`, `ProbabilityTheory.edgeT2`: deterministic
  spectral traces entering the `O(n⁻¹)` expansion.
* `ProbabilityTheory.edgeDiagA`, `ProbabilityTheory.edgeDiagAC`, `ProbabilityTheory.edgeK`,
  `ProbabilityTheory.edgeK0`: excess-kurtosis diagonal sums.
* `ProbabilityTheory.edgeE`, `ProbabilityTheory.edgeCorrection`: full `O(n⁻¹)` Bai–Silverstein
  correction `g_k(z)`.

## Main results

* `ProbabilityTheory.edgeCorrection_regularity_and_bound`: holomorphicity on `U`, realness on
  `[a₀, b₀]`, and dimension-independent bound `M_g`.
* `ProbabilityTheory.inv_smul_ofRealMat_sub_smul_one_eq_spectral`: exact spectral decomposition of
  `(b • ofRealMat A - z • 1)⁻¹` whenever `∀ i, b λ_i - z ≠ 0`.
* `ProbabilityTheory.l2_opNorm_inv_smul_ofRealMat_sub_smul_one_le`: uniform operator-norm bound
  `‖(b • ofRealMat A - z • 1)⁻¹‖ ≤ ρ⁻¹` down to the real axis.
* `ProbabilityTheory.cfc_sqrt_eq_spectral`: spectral decomposition of `CFC.sqrt A`.
* `ProbabilityTheory.trace_ofRealMat_pow_mul_inv_pow` and
  `ProbabilityTheory.diag_sqrt_mul_ofRealMat_pow_mul_inv_pow_mul_sqrt`: exact matrix-to-sum
  identifications matching `edgeJ`, `edgeT1`, `edgeT2`, `edgeDiagA`, and `edgeDiagAC`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix ComplexConjugate BigOperators MatrixOrder
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Bai–Silverstein `O(n⁻¹)` edge correction definitions -/

section EdgeCorrectionDefs

/-- Deterministic edge parameter `b₀(z) = -z * companionStieltjesExt c H z`. -/
def edgeDetBeta (c : ℝ) (H : Measure ℝ) (z : ℂ) : ℂ :=
  -z * companionStieltjesExt c H z

/-- Definitional formula for `edgeDetBeta`. -/
theorem edgeDetBeta_def (c : ℝ) (H : Measure ℝ) (z : ℂ) :
    edgeDetBeta c H z = -z * companionStieltjesExt c H z := rfl

/-- `edgeDetBeta` vanishes at `z = 0`. -/
@[simp] theorem edgeDetBeta_zero (c : ℝ) (H : Measure ℝ) :
    edgeDetBeta c H 0 = 0 := by simp [edgeDetBeta]

/-- Deterministic edge resolvent `D₀(z) = (edgeDetBeta c H z • ofRealMat A - z • 1)⁻¹`. -/
def edgeDetResolvent {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) (H : Measure ℝ) (z : ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (edgeDetBeta c H z • ofRealMat A - z • 1)⁻¹

/-- Definitional formula for `edgeDetResolvent`. -/
theorem edgeDetResolvent_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) (H : Measure ℝ)
    (z : ℂ) :
    edgeDetResolvent A c H z = (edgeDetBeta c H z • ofRealMat A - z • 1)⁻¹ := rfl

/-- Spectral contraction factor `J₀ = b₀² * n⁻¹ ∑_i (λ_i / (b₀ λ_i - z))²` at `b₀ = -z m`. -/
def edgeJ {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ) : ℂ :=
  (-z * m) ^ 2 * ((n : ℂ)⁻¹ * ∑ i : Fin p,
    ((hA.isHermitian.eigenvalues i : ℂ) / ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)) ^ 2)

/-- Definitional formula for `edgeJ`. -/
theorem edgeJ_def {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ) :
    edgeJ n hA m z = (-z * m) ^ 2 * ((n : ℂ)⁻¹ * ∑ i : Fin p,
      ((hA.isHermitian.eigenvalues i : ℂ) /
        ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)) ^ 2) := rfl

/-- `edgeJ` vanishes for `n = 0`. -/
@[simp] theorem edgeJ_zero {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ) :
    edgeJ 0 hA m z = 0 := by simp [edgeJ]

/-- Spectral trace `t₀(A^{powC}, z) = n⁻¹ ∑_i λ_i^{powC + 1} (b₀ λ_i - z)⁻²`. -/
def edgeT1 {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (powC : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i : Fin p,
    (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) *
      ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2

/-- Definitional formula for `edgeT1`. -/
theorem edgeT1_def {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (powC : ℕ) :
    edgeT1 n hA m z powC = (n : ℂ)⁻¹ * ∑ i : Fin p,
      (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) *
        ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2 := rfl

/-- `edgeT1` vanishes for `n = 0`. -/
@[simp] theorem edgeT1_zero {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (powC : ℕ) :
    edgeT1 0 hA m z powC = 0 := by simp [edgeT1]

/-- Two-resolvent deterministic trace `T₂(A^{powC}, z)`. -/
def edgeT2 {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (powC : ℕ) : ℂ :=
  (1 - edgeJ n hA m z)⁻¹ * ((n : ℂ)⁻¹ * ∑ i : Fin p,
    (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 2) *
      ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 3)

/-- Definitional formula for `edgeT2`. -/
theorem edgeT2_def {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (powC : ℕ) :
    edgeT2 n hA m z powC = (1 - edgeJ n hA m z)⁻¹ * ((n : ℂ)⁻¹ * ∑ i : Fin p,
      (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 2) *
        ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 3) := rfl

/-- `edgeT2` vanishes for `n = 0`. -/
@[simp] theorem edgeT2_zero {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (powC : ℕ) :
    edgeT2 0 hA m z powC = 0 := by simp [edgeT2]

/-- Diagonal entry `(A^{1/2} D₀ A^{1/2})_{aa}` in the eigenbasis of `A`. -/
def edgeDiagA {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (a : Fin p) : ℂ :=
  ∑ i : Fin p,
    (((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i : ℝ) : ℂ) ^ 2 *
      (hA.isHermitian.eigenvalues i : ℂ) *
      ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹

/-- Definitional formula for `edgeDiagA`. -/
theorem edgeDiagA_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (a : Fin p) :
    edgeDiagA hA m z a = ∑ i : Fin p,
      (((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i : ℝ) : ℂ) ^ 2 *
        (hA.isHermitian.eigenvalues i : ℂ) *
        ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ := rfl

/-- Diagonal entry `(A^{1/2} D₀ A^{powC} D₀ A^{1/2})_{aa}` in the eigenbasis of `A`. -/
def edgeDiagAC {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (powC : ℕ) (a : Fin p) : ℂ :=
  ∑ i : Fin p,
    (((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i : ℝ) : ℂ) ^ 2 *
      (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) *
      ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2

/-- Definitional formula for `edgeDiagAC`. -/
theorem edgeDiagAC_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (m z : ℂ)
    (powC : ℕ) (a : Fin p) :
    edgeDiagAC hA m z powC a = ∑ i : Fin p,
      (((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i : ℝ) : ℂ) ^ 2 *
        (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) *
        ((-z * m) * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ 2 := rfl

/-- Excess-kurtosis correction `K(A^{powC}, z)`. -/
def edgeK {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (κBar : Fin p → ℝ) (m z : ℂ) (powC : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ a : Fin p, (κBar a : ℂ) * edgeDiagA hA m z a * edgeDiagAC hA m z powC a

/-- Definitional formula for `edgeK`. -/
theorem edgeK_def {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (κBar : Fin p → ℝ) (m z : ℂ) (powC : ℕ) :
    edgeK n hA κBar m z powC =
      (n : ℂ)⁻¹ * ∑ a : Fin p, (κBar a : ℂ) * edgeDiagA hA m z a * edgeDiagAC hA m z powC a := rfl

/-- Excess-kurtosis correction `K₀(z)`. -/
def edgeK0 {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (κBar : Fin p → ℝ) (m z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ a : Fin p, (κBar a : ℂ) * (edgeDiagA hA m z a) ^ 2

/-- Definitional formula for `edgeK0`. -/
theorem edgeK0_def {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (κBar : Fin p → ℝ) (m z : ℂ) :
    edgeK0 n hA κBar m z = (n : ℂ)⁻¹ * ∑ a : Fin p, (κBar a : ℂ) * (edgeDiagA hA m z a) ^ 2 := rfl

/-- Leading `O(1)` deterministic equivalent of `𝔼[tr(A^{powC} (R - D))]`. -/
def edgeE {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (κBar : Fin p → ℝ) (m z : ℂ) (powC : ℕ) : ℂ :=
  (-z * m) ^ 2 * edgeT2 n hA m z powC -
    (-z * m) ^ 3 * edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1) +
    (-z * m) ^ 2 * edgeK n hA κBar m z powC -
    (-z * m) ^ 3 * edgeT1 n hA m z powC * edgeK0 n hA κBar m z

/-- Definitional formula for `edgeE`. -/
theorem edgeE_def {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (κBar : Fin p → ℝ) (m z : ℂ) (powC : ℕ) :
    edgeE n hA κBar m z powC =
      (-z * m) ^ 2 * edgeT2 n hA m z powC -
        (-z * m) ^ 3 * edgeT1 n hA m z powC * ((1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 1) +
        (-z * m) ^ 2 * edgeK n hA κBar m z powC -
        (-z * m) ^ 3 * edgeT1 n hA m z powC * edgeK0 n hA κBar m z := rfl

/-- Full `O(n⁻¹)` Bai–Silverstein edge correction `g_k(z)` for
`n * (𝔼[companionStieltjes] - m_k^0(z))`. -/
def edgeCorrection {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (κBar : Fin p → ℝ) (m z : ℂ) : ℂ :=
  edgeE n hA κBar m z 0 +
    (-z * m) ^ 2 * (1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 0 * edgeE n hA κBar m z 1

/-- Definitional formula for `edgeCorrection`. -/
theorem edgeCorrection_def {p : ℕ} (n : ℕ) {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (κBar : Fin p → ℝ) (m z : ℂ) :
    edgeCorrection n hA κBar m z =
      edgeE n hA κBar m z 0 +
        (-z * m) ^ 2 * (1 - edgeJ n hA m z)⁻¹ * edgeT1 n hA m z 0 *
          edgeE n hA κBar m z 1 := rfl

end EdgeCorrectionDefs

/-! ### Regularity and uniform bounds for `edgeCorrection` -/

section EdgeCorrectionRegularity

/-- `edgeJ n hA m z` coincides with `silversteinJ (p / n) (A.spectralMeasure hA.isHermitian) m`
whenever `0 < n`, `z ≠ 0`, and `1 + λ_i m ≠ 0`. -/
theorem edgeJ_eq_silversteinJ {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {m z : ℂ} (hz : z ≠ 0)
    (hden : ∀ i : Fin p, 1 + (hA.isHermitian.eigenvalues i : ℂ) * m ≠ 0) :
    edgeJ n hA m z =
      silversteinJ ((p : ℝ) / (n : ℝ)) (A.spectralMeasure hA.isHermitian : Measure ℝ) m := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [edgeJ_def, silversteinJ_def, Matrix.integral_spectralMeasure, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hpref : ((p : ℂ) / (n : ℂ)) * (p : ℂ)⁻¹ = (n : ℂ)⁻¹ := by field_simp [hp_ne, hn_ne]
  rw [← mul_assoc ((p : ℂ) / (n : ℂ)), hpref, mul_left_comm ((-z * m) ^ 2) ((n : ℂ)⁻¹),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set t : ℂ := (hA.isHermitian.eigenvalues i : ℂ)
  have h1 : (-z * m) * t - z = -z * (1 + t * m) := by ring
  rw [h1]
  have hne : -z * (1 + t * m) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hz) (hden i)
  field_simp [hne, hden i, hz]

/-- Each eigenvalue of a PSD matrix `A` is bounded by `‖A‖`. -/
theorem eigenvalues_le_l2_opNorm_of_posSemidef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (i : Fin p) :
    hA.isHermitian.eigenvalues i ≤ ‖A‖ := by
  have h1 := norm_le_pi_norm hA.isHermitian.eigenvalues i
  rw [← hA.isHermitian.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs,
    abs_of_nonneg (hA.eigenvalues_nonneg i)] at h1
  exact h1

/-- Every eigenvalue of a PSD matrix `A` lies in `[0, ‖A‖]`, and its spectral measure has
`upperSupportEdge ≤ ‖A‖`. -/
theorem upperSupportEdge_spectralMeasure_le_l2_opNorm {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    upperSupportEdge (A.spectralMeasure hA.isHermitian : Measure ℝ) ≤ ‖A‖ := by
  have hH := isCompactNonnegProbMeasure_spectralMeasure hA
  rw [upperSupportEdge_def]
  refine csSup_le hH.support_nonempty fun x hx ↦ ?_
  let S : Set ℝ := (Finset.univ.image hA.isHermitian.eigenvalues : Set ℝ)
  have hxS : x ∈ S := by
    by_contra hxS
    have hopen : IsOpen Sᶜ := (Finset.finite_toSet _).isClosed.isOpen_compl
    have h0 : (A.spectralMeasure hA.isHermitian : Measure ℝ) Sᶜ = 0 := by
      rw [Matrix.spectralMeasure_apply A hA.isHermitian hopen.measurableSet]
      have hsum : ∑ i : Fin p, Sᶜ.indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem : hA.isHermitian.eigenvalues i ∈ S :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      rw [hsum, mul_zero]
    exact ((Measure.mem_support_iff_forall x).mp hx Sᶜ (hopen.mem_nhds hxS)).ne' h0
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hxS) with ⟨i, _, rfl⟩
  exact eigenvalues_le_l2_opNorm_of_posSemidef hA i

private lemma sum_sq_eigenvectorUnitary_eq_one {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (a : Fin p) :
    ∑ i : Fin p, ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i) ^ 2 = 1 := by
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  have hmul : Uℝ * Uℝᵀ = 1 := by
    simpa [Uℝ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have h := congrFun (congrFun hmul a) a
  simpa [Uℝ, Matrix.mul_apply, Matrix.transpose_apply, sq] using h

private lemma im_zero_of_im_zero_inv {w : ℂ} (hw : w.im = 0) : (w⁻¹).im = 0 := by
  rw [Complex.inv_im, hw, neg_zero, zero_div]

private lemma im_zero_of_im_zero_mul {w₁ w₂ : ℂ} (h₁ : w₁.im = 0) (h₂ : w₂.im = 0) :
    (w₁ * w₂).im = 0 := by
  simp [Complex.mul_im, h₁, h₂]

private lemma im_zero_of_im_zero_pow {w : ℂ} (hw : w.im = 0) (k : ℕ) : (w ^ k).im = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact im_zero_of_im_zero_mul ih hw

/-- **Holomorphicity, realness, and dimension-independent bound for `edgeCorrection`**. -/
theorem edgeCorrection_regularity_and_bound
    {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {κBar : Fin p → ℝ} {m : ℂ → ℂ} {U : Set ℂ}
    {a₀ b₀ η₀ u cMax K4 δ₀ c₁ M₀ : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀) (hu : 0 ≤ u) (hcMax : 0 ≤ cMax) (hK4 : 0 ≤ K4)
    (hδ₀ : 0 < δ₀) (hc₁ : 0 < c₁) (hM₀ : 0 < M₀) (hη₀ : 0 < η₀)
    (hA_norm : ‖A‖ ≤ u) (hpn : (p : ℝ) / (n : ℝ) ≤ cMax)
    (hκ : ∀ a : Fin p, |κBar a| ≤ K4)
    (hm_hol : DifferentiableOn ℂ m U)
    (hm_real : ∀ x ∈ Icc a₀ b₀, (m (x : ℂ)).im = 0)
    (hU_re : ∀ z ∈ U, a₀ / 2 ≤ z.re ∧ ‖z‖ ≤ b₀ + η₀ + 1)
    (hm_bd : ∀ z ∈ U, ‖m z‖ ≤ M₀)
    (hden : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) u, δ₀ ≤ ‖1 + (t : ℂ) * m z‖)
    (hJ_bd : ∀ z ∈ U, c₁ ≤ ‖1 - silversteinJ ((p : ℝ) / (n : ℝ))
      (A.spectralMeasure hA.isHermitian : Measure ℝ) (m z)‖) :
    let Zmax : ℝ := b₀ + η₀ + 1
    let Bmax : ℝ := Zmax * M₀
    let ρ : ℝ := (a₀ / 2) * δ₀
    let Dmax : ℝ := ρ⁻¹
    let E0max : ℝ := Bmax ^ 2 * (c₁⁻¹ * (cMax * u ^ 2 * Dmax ^ 3)) +
      Bmax ^ 3 * (cMax * u * Dmax ^ 2) * (c₁⁻¹ * (cMax * u ^ 2 * Dmax ^ 2)) +
      Bmax ^ 2 * (cMax * K4 * (u * Dmax) * (u * Dmax ^ 2)) +
      Bmax ^ 3 * (cMax * u * Dmax ^ 2) * (cMax * K4 * (u * Dmax) ^ 2)
    let E1max : ℝ := Bmax ^ 2 * (c₁⁻¹ * (cMax * u ^ 3 * Dmax ^ 3)) +
      Bmax ^ 3 * (cMax * u ^ 2 * Dmax ^ 2) * (c₁⁻¹ * (cMax * u ^ 2 * Dmax ^ 2)) +
      Bmax ^ 2 * (cMax * K4 * (u * Dmax) * (u ^ 2 * Dmax ^ 2)) +
      Bmax ^ 3 * (cMax * u ^ 2 * Dmax ^ 2) * (cMax * K4 * (u * Dmax) ^ 2)
    let M_g : ℝ := E0max + Bmax ^ 2 * c₁⁻¹ * (cMax * u * Dmax ^ 2) * E1max
    0 ≤ M_g ∧
      DifferentiableOn ℂ (fun z ↦ edgeCorrection n hA κBar (m z) z) U ∧
      (∀ x ∈ Icc a₀ b₀, (edgeCorrection n hA κBar (m (x : ℂ)) (x : ℂ)).im = 0) ∧
      (∀ z ∈ U, ‖edgeCorrection n hA κBar (m z) z‖ ≤ M_g) := by
  intro Zmax Bmax ρ Dmax E0max E1max M_g
  have hZmax : 0 < Zmax := by dsimp only [Zmax]; linarith
  have hBmax : 0 ≤ Bmax := by positivity
  have hρ : 0 < ρ := by positivity
  have hDmax : 0 ≤ Dmax := by positivity
  have hMg_nn : 0 ≤ M_g := by positivity
  have hlam : ∀ i : Fin p, hA.isHermitian.eigenvalues i ∈ Icc (0 : ℝ) u := fun i ↦
    ⟨hA.eigenvalues_nonneg i, (eigenvalues_le_l2_opNorm_of_posSemidef hA i).trans hA_norm⟩
  have hlam_norm : ∀ i : Fin p, ‖(hA.isHermitian.eigenvalues i : ℂ)‖ ≤ u := fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam i).1]; exact (hlam i).2
  let den : Fin p → ℂ → ℂ := fun i z ↦
    (-z * m z) * (hA.isHermitian.eigenvalues i : ℂ) - z
  have hz_norm_ge : ∀ z ∈ U, a₀ / 2 ≤ ‖z‖ := fun z hz ↦ by
    have h1 := (hU_re z hz).1
    exact h1.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  have hz_ne : ∀ z ∈ U, z ≠ 0 := fun z hz h ↦ by
    have h1 := hz_norm_ge z hz; rw [h, norm_zero] at h1; linarith
  have hden_ge : ∀ z ∈ U, ∀ i : Fin p, ρ ≤ ‖den i z‖ := fun z hz i ↦ by
    have hfac : den i z = -z * (1 + (hA.isHermitian.eigenvalues i : ℂ) * m z) := by
      dsimp only [den]; ring
    rw [hfac, norm_mul, norm_neg]
    exact mul_le_mul (hz_norm_ge z hz) (hden z hz _ (hlam i)) hδ₀.le (norm_nonneg z)
  have hden_ne : ∀ z ∈ U, ∀ i : Fin p, den i z ≠ 0 := fun z hz i h ↦ by
    have h1 := hden_ge z hz i; rw [h, norm_zero] at h1; linarith
  have hden_inv : ∀ z ∈ U, ∀ i : Fin p, ‖(den i z)⁻¹‖ ≤ Dmax := fun z hz i ↦ by
    rw [norm_inv]; exact inv_anti₀ hρ (hden_ge z hz i)
  have hJ_eq : ∀ z ∈ U, edgeJ n hA (m z) z =
      silversteinJ ((p : ℝ) / (n : ℝ)) (A.spectralMeasure hA.isHermitian : Measure ℝ) (m z) :=
    fun z hz ↦ edgeJ_eq_silversteinJ hn hA (hz_ne z hz) fun i h ↦ by
      have h1 := hden z hz _ (hlam i); rw [h, norm_zero] at h1; linarith
  have hJ_ge : ∀ z ∈ U, c₁ ≤ ‖1 - edgeJ n hA (m z) z‖ := fun z hz ↦ by
    rw [hJ_eq z hz]; exact hJ_bd z hz
  have hJ_ne : ∀ z ∈ U, 1 - edgeJ n hA (m z) z ≠ 0 := fun z hz h ↦ by
    have h1 := hJ_ge z hz; rw [h, norm_zero] at h1; linarith
  have hJ_inv : ∀ z ∈ U, ‖(1 - edgeJ n hA (m z) z)⁻¹‖ ≤ c₁⁻¹ := fun z hz ↦ by
    rw [norm_inv]; exact inv_anti₀ hc₁ (hJ_ge z hz)
  have hb_hol : DifferentiableOn ℂ (fun z ↦ -z * m z) U :=
    differentiableOn_id.neg.mul hm_hol
  have hden_hol : ∀ i : Fin p, DifferentiableOn ℂ (den i) U := fun i ↦
    (hb_hol.mul (differentiableOn_const _)).sub differentiableOn_id
  have hJ_hol : DifferentiableOn ℂ (fun z ↦ edgeJ n hA (m z) z) U := by
    refine (hb_hol.pow 2).mul
      ((differentiableOn_const _).mul (DifferentiableOn.fun_sum fun i _ ↦ ?_))
    exact ((differentiableOn_const _).div (hden_hol i) fun z hz ↦ hden_ne z hz i).pow 2
  have hT1_hol : ∀ powC : ℕ, DifferentiableOn ℂ (fun z ↦ edgeT1 n hA (m z) z powC) U := fun powC ↦
    (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun i _ ↦
      (differentiableOn_const _).mul (((hden_hol i).inv fun z hz ↦ hden_ne z hz i).pow 2))
  have hT2_hol : ∀ powC : ℕ, DifferentiableOn ℂ (fun z ↦ edgeT2 n hA (m z) z powC) U := fun powC ↦
    (((differentiableOn_const 1).sub hJ_hol).inv fun z hz ↦ hJ_ne z hz).mul
      ((differentiableOn_const _).mul (DifferentiableOn.fun_sum fun i _ ↦
        (differentiableOn_const _).mul (((hden_hol i).inv fun z hz ↦ hden_ne z hz i).pow 3)))
  have hDA_hol : ∀ a : Fin p, DifferentiableOn ℂ (fun z ↦ edgeDiagA hA (m z) z a) U := fun a ↦
    DifferentiableOn.fun_sum fun i _ ↦
      (differentiableOn_const _).mul ((hden_hol i).inv fun z hz ↦ hden_ne z hz i)
  have hDAC_hol : ∀ powC : ℕ, ∀ a : Fin p,
      DifferentiableOn ℂ (fun z ↦ edgeDiagAC hA (m z) z powC a) U := fun powC a ↦
    DifferentiableOn.fun_sum fun i _ ↦
      (differentiableOn_const _).mul (((hden_hol i).inv fun z hz ↦ hden_ne z hz i).pow 2)
  have hK_hol : ∀ powC : ℕ, DifferentiableOn ℂ (fun z ↦ edgeK n hA κBar (m z) z powC) U :=
    fun powC ↦ (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun a _ ↦
      ((differentiableOn_const _).mul (hDA_hol a)).mul (hDAC_hol powC a))
  have hK0_hol : DifferentiableOn ℂ (fun z ↦ edgeK0 n hA κBar (m z) z) U :=
    (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun a _ ↦
      (differentiableOn_const _).mul ((hDA_hol a).pow 2))
  have hE_hol : ∀ powC : ℕ, DifferentiableOn ℂ (fun z ↦ edgeE n hA κBar (m z) z powC) U :=
    fun powC ↦ ((((hb_hol.pow 2).mul (hT2_hol powC)).sub
      (((hb_hol.pow 3).mul (hT1_hol powC)).mul
        ((((differentiableOn_const 1).sub hJ_hol).inv fun z hz ↦ hJ_ne z hz).mul
          (hT1_hol 1)))).add
      ((hb_hol.pow 2).mul (hK_hol powC))).sub
      (((hb_hol.pow 3).mul (hT1_hol powC)).mul hK0_hol)
  have hcorr_hol : DifferentiableOn ℂ (fun z ↦ edgeCorrection n hA κBar (m z) z) U :=
    (hE_hol 0).add (((((hb_hol.pow 2).mul
      (((differentiableOn_const 1).sub hJ_hol).inv fun z hz ↦ hJ_ne z hz)).mul (hT1_hol 0)).mul
      (hE_hol 1)))
  -- Realness on `Icc a₀ b₀`
  have hcorr_real : ∀ x ∈ Icc a₀ b₀, (edgeCorrection n hA κBar (m (x : ℂ)) (x : ℂ)).im = 0 := by
    intro x hx
    have hmx : (m (x : ℂ)).im = 0 := hm_real x hx
    have hbx : (-(x : ℂ) * m (x : ℂ)).im = 0 :=
      im_zero_of_im_zero_mul (by simp) hmx
    have hdx : ∀ i : Fin p, (den i (x : ℂ)).im = 0 := fun i ↦ by
      dsimp only [den]
      rw [Complex.sub_im, im_zero_of_im_zero_mul hbx (Complex.ofReal_im _),
        Complex.ofReal_im, sub_self]
    have hnin : (((n : ℂ)⁻¹)).im = 0 := im_zero_of_im_zero_inv (by simp)
    have hJx : (edgeJ n hA (m (x : ℂ)) (x : ℂ)).im = 0 := by
      rw [edgeJ_def]
      refine im_zero_of_im_zero_mul (im_zero_of_im_zero_pow hbx 2) (im_zero_of_im_zero_mul hnin ?_)
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ im_zero_of_im_zero_pow ?_ 2
      rw [div_eq_mul_inv]
      exact im_zero_of_im_zero_mul (Complex.ofReal_im _) (im_zero_of_im_zero_inv (hdx i))
    have h1Jx : ((1 - edgeJ n hA (m (x : ℂ)) (x : ℂ))⁻¹).im = 0 :=
      im_zero_of_im_zero_inv (by simp [Complex.sub_im, hJx])
    have hT1x : ∀ powC, (edgeT1 n hA (m (x : ℂ)) (x : ℂ) powC).im = 0 := fun powC ↦ by
      rw [edgeT1_def]
      refine im_zero_of_im_zero_mul hnin ?_
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ ↦ im_zero_of_im_zero_mul
        (im_zero_of_im_zero_pow (Complex.ofReal_im _) _)
        (im_zero_of_im_zero_pow (im_zero_of_im_zero_inv (hdx i)) 2)
    have hT2x : ∀ powC, (edgeT2 n hA (m (x : ℂ)) (x : ℂ) powC).im = 0 := fun powC ↦ by
      rw [edgeT2_def]
      refine im_zero_of_im_zero_mul h1Jx (im_zero_of_im_zero_mul hnin ?_)
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ ↦ im_zero_of_im_zero_mul
        (im_zero_of_im_zero_pow (Complex.ofReal_im _) _)
        (im_zero_of_im_zero_pow (im_zero_of_im_zero_inv (hdx i)) 3)
    have hDAx : ∀ a, (edgeDiagA hA (m (x : ℂ)) (x : ℂ) a).im = 0 := fun a ↦ by
      rw [edgeDiagA_def, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ ↦ im_zero_of_im_zero_mul
        (im_zero_of_im_zero_mul (im_zero_of_im_zero_pow (Complex.ofReal_im _) 2)
          (Complex.ofReal_im _))
        (im_zero_of_im_zero_inv (hdx i))
    have hDACx : ∀ powC a, (edgeDiagAC hA (m (x : ℂ)) (x : ℂ) powC a).im = 0 := fun powC a ↦ by
      rw [edgeDiagAC_def, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ ↦ im_zero_of_im_zero_mul
        (im_zero_of_im_zero_mul (im_zero_of_im_zero_pow (Complex.ofReal_im _) 2)
          (im_zero_of_im_zero_pow (Complex.ofReal_im _) _))
        (im_zero_of_im_zero_pow (im_zero_of_im_zero_inv (hdx i)) 2)
    have hKx : ∀ powC, (edgeK n hA κBar (m (x : ℂ)) (x : ℂ) powC).im = 0 := fun powC ↦ by
      rw [edgeK_def]
      refine im_zero_of_im_zero_mul hnin ?_
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun a _ ↦ im_zero_of_im_zero_mul
        (im_zero_of_im_zero_mul (Complex.ofReal_im _) (hDAx a)) (hDACx powC a)
    have hK0x : (edgeK0 n hA κBar (m (x : ℂ)) (x : ℂ)).im = 0 := by
      rw [edgeK0_def]
      refine im_zero_of_im_zero_mul hnin ?_
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun a _ ↦ im_zero_of_im_zero_mul (Complex.ofReal_im _)
        (im_zero_of_im_zero_pow (hDAx a) 2)
    have hEx : ∀ powC, (edgeE n hA κBar (m (x : ℂ)) (x : ℂ) powC).im = 0 := fun powC ↦ by
      rw [edgeE_def, Complex.sub_im, Complex.add_im, Complex.sub_im,
        im_zero_of_im_zero_mul (im_zero_of_im_zero_pow hbx 2) (hT2x powC),
        im_zero_of_im_zero_mul (im_zero_of_im_zero_mul (im_zero_of_im_zero_pow hbx 3) (hT1x powC))
          (im_zero_of_im_zero_mul h1Jx (hT1x 1)),
        im_zero_of_im_zero_mul (im_zero_of_im_zero_pow hbx 2) (hKx powC),
        im_zero_of_im_zero_mul (im_zero_of_im_zero_mul (im_zero_of_im_zero_pow hbx 3) (hT1x powC))
          hK0x]
      ring
    rw [edgeCorrection_def, Complex.add_im, hEx 0,
      im_zero_of_im_zero_mul
        (im_zero_of_im_zero_mul (im_zero_of_im_zero_mul (im_zero_of_im_zero_pow hbx 2) h1Jx)
          (hT1x 0))
        (hEx 1),
      add_zero]
  -- Uniform norm bound on `U`
  have hcorr_bd : ∀ z ∈ U, ‖edgeCorrection n hA κBar (m z) z‖ ≤ M_g := by
    intro z hz
    have hb_le : ‖-z * m z‖ ≤ Bmax := by
      rw [norm_mul, norm_neg]
      exact mul_le_mul (hU_re z hz).2 (hm_bd z hz) (norm_nonneg _) hZmax.le
    have hinv_n : ‖(n : ℂ)⁻¹‖ * (p : ℝ) ≤ cMax := by
      rw [norm_inv, Complex.norm_natCast, inv_mul_eq_div]; exact hpn
    have hT1_le : ∀ powC : ℕ, ‖edgeT1 n hA (m z) z powC‖ ≤ cMax * u ^ (powC + 1) * Dmax ^ 2 :=
      fun powC ↦ by
        rw [edgeT1_def, norm_mul]
        have hsum : ‖∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) *
            (den i z)⁻¹ ^ 2‖ ≤ (p : ℝ) * (u ^ (powC + 1) * Dmax ^ 2) := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ i : Fin p, ‖(hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) *
              (den i z)⁻¹ ^ 2‖ ≤ u ^ (powC + 1) * Dmax ^ 2 := fun i ↦ by
            rw [norm_mul, norm_pow, norm_pow]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hlam_norm i) _)
              (pow_le_pow_left₀ (norm_nonneg _) (hden_inv z hz i) _) (by positivity) (by positivity)
          have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
          simpa using hle
        calc ‖(n : ℂ)⁻¹‖ * ‖∑ i : Fin p, _‖
            ≤ ‖(n : ℂ)⁻¹‖ * ((p : ℝ) * (u ^ (powC + 1) * Dmax ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
          _ = (‖(n : ℂ)⁻¹‖ * (p : ℝ)) * (u ^ (powC + 1) * Dmax ^ 2) := by ring
          _ ≤ cMax * (u ^ (powC + 1) * Dmax ^ 2) :=
              mul_le_mul_of_nonneg_right hinv_n (by positivity)
          _ = cMax * u ^ (powC + 1) * Dmax ^ 2 := by ring
    have hT2_le : ∀ powC : ℕ, ‖edgeT2 n hA (m z) z powC‖ ≤
        c₁⁻¹ * (cMax * u ^ (powC + 2) * Dmax ^ 3) := fun powC ↦ by
      rw [edgeT2_def, norm_mul, norm_mul]
      have hsum : ‖∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 2) *
          (den i z)⁻¹ ^ 3‖ ≤ (p : ℝ) * (u ^ (powC + 2) * Dmax ^ 3) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ i : Fin p, ‖(hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 2) *
            (den i z)⁻¹ ^ 3‖ ≤ u ^ (powC + 2) * Dmax ^ 3 := fun i ↦ by
          rw [norm_mul, norm_pow, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hlam_norm i) _)
            (pow_le_pow_left₀ (norm_nonneg _) (hden_inv z hz i) _) (by positivity) (by positivity)
        have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
        simpa using hle
      have hfac : ‖(n : ℂ)⁻¹‖ * ‖∑ i : Fin p,
          (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 2) * (den i z)⁻¹ ^ 3‖ ≤
          cMax * u ^ (powC + 2) * Dmax ^ 3 := by
        calc ‖(n : ℂ)⁻¹‖ * ‖∑ i : Fin p,
                (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 2) * (den i z)⁻¹ ^ 3‖
            ≤ (‖(n : ℂ)⁻¹‖ * (p : ℝ)) * (u ^ (powC + 2) * Dmax ^ 3) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
          _ ≤ cMax * u ^ (powC + 2) * Dmax ^ 3 := by
              rw [mul_assoc cMax]; exact mul_le_mul_of_nonneg_right hinv_n (by positivity)
      exact mul_le_mul (hJ_inv z hz) hfac (by positivity) (by positivity)
    have hDA_le : ∀ a : Fin p, ‖edgeDiagA hA (m z) z a‖ ≤ u * Dmax := fun a ↦ by
      rw [edgeDiagA_def]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin p, ‖(((hA.isHermitian.eigenvectorUnitary :
          Matrix (Fin p) (Fin p) ℝ) a i : ℝ) : ℂ) ^ 2 * (hA.isHermitian.eigenvalues i : ℂ) *
          (den i z)⁻¹‖ ≤
          ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i) ^ 2 *
            (u * Dmax) := fun i ↦ by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hlam_norm i) (hden_inv z hz i) (norm_nonneg _) hu) (sq_nonneg _)
      exact (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i).trans <| by
        rw [← Finset.sum_mul, sum_sq_eigenvectorUnitary_eq_one hA a, one_mul]
    have hDAC_le : ∀ powC a, ‖edgeDiagAC hA (m z) z powC a‖ ≤ u ^ (powC + 1) * Dmax ^ 2 :=
      fun powC a ↦ by
        rw [edgeDiagAC_def]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ i : Fin p, ‖(((hA.isHermitian.eigenvectorUnitary :
            Matrix (Fin p) (Fin p) ℝ) a i : ℝ) : ℂ) ^ 2 *
            (hA.isHermitian.eigenvalues i : ℂ) ^ (powC + 1) * (den i z)⁻¹ ^ 2‖ ≤
            ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i) ^ 2 *
              (u ^ (powC + 1) * Dmax ^ 2) := fun i ↦ by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hlam_norm i) _)
              (pow_le_pow_left₀ (norm_nonneg _) (hden_inv z hz i) _)
              (by positivity) (by positivity))
            (sq_nonneg _)
        exact (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i).trans <| by
          rw [← Finset.sum_mul, sum_sq_eigenvectorUnitary_eq_one hA a, one_mul]
    have hK_le : ∀ powC, ‖edgeK n hA κBar (m z) z powC‖ ≤
        cMax * K4 * (u * Dmax) * (u ^ (powC + 1) * Dmax ^ 2) := fun powC ↦ by
      rw [edgeK_def, norm_mul]
      have hsum : ‖∑ a : Fin p, (κBar a : ℂ) * edgeDiagA hA (m z) z a *
          edgeDiagAC hA (m z) z powC a‖ ≤
          (p : ℝ) * (K4 * (u * Dmax) * (u ^ (powC + 1) * Dmax ^ 2)) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ a : Fin p, ‖(κBar a : ℂ) * edgeDiagA hA (m z) z a *
            edgeDiagAC hA (m z) z powC a‖ ≤ K4 * (u * Dmax) * (u ^ (powC + 1) * Dmax ^ 2) :=
          fun a ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (mul_le_mul (hκ a) (hDA_le a) (norm_nonneg _) hK4) (hDAC_le powC a)
              (norm_nonneg _) (by positivity)
        have hle := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ hterm a
        simpa using hle
      calc ‖(n : ℂ)⁻¹‖ * ‖∑ a : Fin p, _‖
          ≤ (‖(n : ℂ)⁻¹‖ * (p : ℝ)) * (K4 * (u * Dmax) * (u ^ (powC + 1) * Dmax ^ 2)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
        _ ≤ cMax * (K4 * (u * Dmax) * (u ^ (powC + 1) * Dmax ^ 2)) :=
            mul_le_mul_of_nonneg_right hinv_n (by positivity)
        _ = cMax * K4 * (u * Dmax) * (u ^ (powC + 1) * Dmax ^ 2) := by ring
    have hK0_le : ‖edgeK0 n hA κBar (m z) z‖ ≤ cMax * K4 * (u * Dmax) ^ 2 := by
      rw [edgeK0_def, norm_mul]
      have hsum : ‖∑ a : Fin p, (κBar a : ℂ) * (edgeDiagA hA (m z) z a) ^ 2‖ ≤
          (p : ℝ) * (K4 * (u * Dmax) ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ a : Fin p, ‖(κBar a : ℂ) * (edgeDiagA hA (m z) z a) ^ 2‖ ≤
            K4 * (u * Dmax) ^ 2 := fun a ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hκ a) (pow_le_pow_left₀ (norm_nonneg _) (hDA_le a) 2)
            (by positivity) hK4
        have hle := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ hterm a
        simpa using hle
      calc ‖(n : ℂ)⁻¹‖ * ‖∑ a : Fin p, _‖
          ≤ (‖(n : ℂ)⁻¹‖ * (p : ℝ)) * (K4 * (u * Dmax) ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
        _ ≤ cMax * (K4 * (u * Dmax) ^ 2) := mul_le_mul_of_nonneg_right hinv_n (by positivity)
        _ = cMax * K4 * (u * Dmax) ^ 2 := by ring
    have hE_le : ∀ powC, ‖edgeE n hA κBar (m z) z powC‖ ≤
        Bmax ^ 2 * (c₁⁻¹ * (cMax * u ^ (powC + 2) * Dmax ^ 3)) +
        Bmax ^ 3 * (cMax * u ^ (powC + 1) * Dmax ^ 2) * (c₁⁻¹ * (cMax * u ^ 2 * Dmax ^ 2)) +
        Bmax ^ 2 * (cMax * K4 * (u * Dmax) * (u ^ (powC + 1) * Dmax ^ 2)) +
        Bmax ^ 3 * (cMax * u ^ (powC + 1) * Dmax ^ 2) * (cMax * K4 * (u * Dmax) ^ 2) :=
      fun powC ↦ by
        rw [edgeE_def]
        have h1 : ‖(-z * m z) ^ 2 * edgeT2 n hA (m z) z powC‖ ≤
            Bmax ^ 2 * (c₁⁻¹ * (cMax * u ^ (powC + 2) * Dmax ^ 3)) := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_le 2) (hT2_le powC)
            (norm_nonneg _) (by positivity)
        have h2 : ‖(-z * m z) ^ 3 * edgeT1 n hA (m z) z powC *
            ((1 - edgeJ n hA (m z) z)⁻¹ * edgeT1 n hA (m z) z 1)‖ ≤
            Bmax ^ 3 * (cMax * u ^ (powC + 1) * Dmax ^ 2) *
              (c₁⁻¹ * (cMax * u ^ 2 * Dmax ^ 2)) := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow]
          refine mul_le_mul
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_le 3) (hT1_le powC)
              (norm_nonneg _) (by positivity))
            (mul_le_mul (hJ_inv z hz) (hT1_le 1) (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
        have h3 : ‖(-z * m z) ^ 2 * edgeK n hA κBar (m z) z powC‖ ≤
            Bmax ^ 2 * (cMax * K4 * (u * Dmax) * (u ^ (powC + 1) * Dmax ^ 2)) := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_le 2) (hK_le powC)
            (norm_nonneg _) (by positivity)
        have h4 : ‖(-z * m z) ^ 3 * edgeT1 n hA (m z) z powC * edgeK0 n hA κBar (m z) z‖ ≤
            Bmax ^ 3 * (cMax * u ^ (powC + 1) * Dmax ^ 2) * (cMax * K4 * (u * Dmax) ^ 2) := by
          rw [norm_mul, norm_mul, norm_pow]
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_le 3) (hT1_le powC)
            (norm_nonneg _) (by positivity)) hK0_le (norm_nonneg _) (by positivity)
        refine (norm_sub_le _ _).trans (add_le_add ?_ h4)
        refine (norm_add_le _ _).trans (add_le_add ?_ h3)
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hE0 : ‖edgeE n hA κBar (m z) z 0‖ ≤ E0max := by simpa [E0max] using hE_le 0
    have hE1 : ‖edgeE n hA κBar (m z) z 1‖ ≤ E1max := by simpa [E1max] using hE_le 1
    rw [edgeCorrection_def]
    refine (norm_add_le _ _).trans (add_le_add hE0 ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have hT1_0 : ‖edgeT1 n hA (m z) z 0‖ ≤ cMax * u * Dmax ^ 2 := by simpa using hT1_le 0
    exact mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_le 2)
      (hJ_inv z hz) (norm_nonneg _) (by positivity)) hT1_0 (norm_nonneg _) (by positivity))
      hE1 (norm_nonneg _) (by positivity)
  exact ⟨hMg_nn, hcorr_hol, hcorr_real, hcorr_bd⟩

end EdgeCorrectionRegularity

/-! ### Spectral diagonalization and matrix trace / diagonal identities -/

section SpectralMatrixIdentities

/-- Spectral decomposition of `A` in `ℝ`: `A = Uℝ * diagonal eigenvalues * Uℝᵀ`. -/
theorem eq_eigenvectorUnitary_mul_diagonal_mul_transpose {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
    A = Uℝ * Matrix.diagonal hA.isHermitian.eigenvalues * Uℝᵀ := by
  intro Uℝ
  have hspec := hA.isHermitian.spectral_theorem
  simpa [Uℝ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def,
    Matrix.mul_assoc] using hspec

/-- Spectral decomposition of `CFC.sqrt A`:
`CFC.sqrt A = Uℝ * diagonal (fun i ↦ √(eigenvalues i)) * Uℝᵀ`. -/
theorem cfc_sqrt_eq_spectral {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
    CFC.sqrt A = Uℝ * Matrix.diagonal (fun i ↦ √(hA.isHermitian.eigenvalues i)) * Uℝᵀ := by
  intro Uℝ
  set D_s : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun i ↦ √(hA.isHermitian.eigenvalues i))
  set S : Matrix (Fin p) (Fin p) ℝ := Uℝ * D_s * Uℝᵀ
  have hU_mul : Uℝᵀ * Uℝ = 1 := by
    simpa [Uℝ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hDs_psd : D_s.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg _
  have hS_psd : S.PosSemidef := by
    have h1 := hDs_psd.mul_mul_conjTranspose_same Uℝ
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  rw [CFC.sqrt_eq_iff A S hA.nonneg hS_psd.nonneg]
  have hDs_sq : D_s * D_s = Matrix.diagonal hA.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hA.eigenvalues_nonneg i))
  calc S * S
      = Uℝ * D_s * (Uℝᵀ * Uℝ) * D_s * Uℝᵀ := by simp only [S, Matrix.mul_assoc]
    _ = Uℝ * (D_s * D_s) * Uℝᵀ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uℝ * Matrix.diagonal hA.isHermitian.eigenvalues * Uℝᵀ := by rw [hDs_sq]
    _ = A := (eq_eigenvectorUnitary_mul_diagonal_mul_transpose hA).symm

/-- `ofRealMat (CFC.sqrt A) * ofRealMat (CFC.sqrt A) = ofRealMat A`. -/
theorem ofRealMat_cfc_sqrt_mul_self {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    ofRealMat (CFC.sqrt A) * ofRealMat (CFC.sqrt A) = ofRealMat A := by
  rw [← ofRealMat_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]

private lemma eigenvectorUnitaryℂ_mul_transpose {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) :
    let Uℂ : Matrix (Fin p) (Fin p) ℂ :=
      ofRealMat (hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    Uℂ * Uℂᵀ = 1 := by
  intro Uℂ
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  have hU_mul_R : Uℝ * Uℝᵀ = 1 := by
    simpa [Uℝ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  rw [show Uℂᵀ = ofRealMat Uℝᵀ from (ofRealMat_transpose Uℝ).symm, ← ofRealMat_mul, hU_mul_R,
    ofRealMat_one]

private lemma eigenvectorUnitaryℂ_transpose_mul {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) :
    let Uℂ : Matrix (Fin p) (Fin p) ℂ :=
      ofRealMat (hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    Uℂᵀ * Uℂ = 1 := by
  intro Uℂ
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  have hU_star_R : Uℝᵀ * Uℝ = 1 := by
    simpa [Uℝ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  rw [show Uℂᵀ = ofRealMat Uℝᵀ from (ofRealMat_transpose Uℝ).symm, ← ofRealMat_mul, hU_star_R,
    ofRealMat_one]

private lemma ofRealMat_eq_spectral {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    let Uℂ : Matrix (Fin p) (Fin p) ℂ :=
      ofRealMat (hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    ofRealMat A =
      Uℂ * Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uℂᵀ := by
  intro Uℂ
  have h1 := congrArg ofRealMat (eq_eigenvectorUnitary_mul_diagonal_mul_transpose hA)
  simpa [Uℂ, ofRealMat_mul, ofRealMat_diagonal, ofRealMat_transpose] using h1

/-- Exact spectral decomposition of `(b • ofRealMat A - z • 1)⁻¹` for any `b, z : ℂ` with
`∀ i, b * λ_i - z ≠ 0`. -/
theorem inv_smul_ofRealMat_sub_smul_one_eq_spectral {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {b z : ℂ}
    (hne : ∀ i : Fin p, b * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0) :
    let Uℂ : Matrix (Fin p) (Fin p) ℂ :=
      ofRealMat (hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    (b • ofRealMat A - z • 1)⁻¹ =
      Uℂ * Matrix.diagonal (fun i : Fin p ↦ (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹) *
        Uℂᵀ := by
  intro Uℂ
  have hU_mul : Uℂ * Uℂᵀ = 1 := eigenvectorUnitaryℂ_mul_transpose hA
  have hU_star : Uℂᵀ * Uℂ = 1 := eigenvectorUnitaryℂ_transpose_mul hA
  have hA_eq := ofRealMat_eq_spectral hA
  set M : Matrix (Fin p) (Fin p) ℂ := b • ofRealMat A - z • 1
  set D_M : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal (fun i : Fin p ↦ b * (hA.isHermitian.eigenvalues i : ℂ) - z)
  set D_inv : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal (fun i : Fin p ↦ (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹)
  have hM_eq : M = Uℂ * D_M * Uℂᵀ := by
    have h1 : b • ofRealMat A - z • (1 : Matrix (Fin p) (Fin p) ℂ) =
        Uℂ * (b • Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ)) -
          z • (1 : Matrix (Fin p) (Fin p) ℂ)) * Uℂᵀ := by
      rw [hA_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    dsimp only [M]
    rw [h1]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D_M]
    · simp [D_M, hij]
  have hmul : M * (Uℂ * D_inv * Uℂᵀ) = 1 := by
    rw [hM_eq]
    calc Uℂ * D_M * Uℂᵀ * (Uℂ * D_inv * Uℂᵀ)
        = Uℂ * D_M * (Uℂᵀ * Uℂ) * D_inv * Uℂᵀ := by simp only [Matrix.mul_assoc]
      _ = Uℂ * (D_M * D_inv) * Uℂᵀ := by rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uℂ * 1 * Uℂᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hne i)]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  exact Matrix.inv_eq_right_inv hmul

/-- Symmetry `(b • ofRealMat A - z • 1)⁻¹ᵀ = (b • ofRealMat A - z • 1)⁻¹`. -/
theorem transpose_inv_smul_ofRealMat_sub_smul_one {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {b z : ℂ}
    (hne : ∀ i : Fin p, b * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0) :
    ((b • ofRealMat A - z • 1)⁻¹)ᵀ = (b • ofRealMat A - z • 1)⁻¹ := by
  rw [inv_smul_ofRealMat_sub_smul_one_eq_spectral hA hne]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Commutation `ofRealMat A * D = D * ofRealMat A` for `D = (b • ofRealMat A - z • 1)⁻¹`. -/
theorem ofRealMat_mul_inv_smul_comm {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {b z : ℂ} (hne : ∀ i : Fin p, b * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0) :
    ofRealMat A * (b • ofRealMat A - z • 1)⁻¹ = (b • ofRealMat A - z • 1)⁻¹ * ofRealMat A := by
  let Uℂ : Matrix (Fin p) (Fin p) ℂ :=
    ofRealMat (hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hU_star : Uℂᵀ * Uℂ = 1 := eigenvectorUnitaryℂ_transpose_mul hA
  have hA_eq := ofRealMat_eq_spectral hA
  rw [inv_smul_ofRealMat_sub_smul_one_eq_spectral hA hne, hA_eq]
  set D_A := Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ))
  set D_i := Matrix.diagonal (fun i : Fin p ↦ (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹)
  calc Uℂ * D_A * Uℂᵀ * (Uℂ * D_i * Uℂᵀ)
      = Uℂ * D_A * (Uℂᵀ * Uℂ) * D_i * Uℂᵀ := by simp only [Matrix.mul_assoc]
    _ = Uℂ * (D_A * D_i) * Uℂᵀ := by rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uℂ * (D_i * D_A) * Uℂᵀ := by
        congr 2; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
    _ = Uℂ * D_i * (Uℂᵀ * Uℂ) * D_A * Uℂᵀ := by
        rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uℂ * D_i * Uℂᵀ * (Uℂ * D_A * Uℂᵀ) := by simp only [Matrix.mul_assoc]

/-- **Uniform operator-norm bound** `‖(b • ofRealMat A - z • 1)⁻¹‖ ≤ ρ⁻¹` whenever
`∀ i, ρ ≤ ‖b * λ_i - z‖` (`0 < ρ`), valid all the way down to the real axis. -/
theorem l2_opNorm_inv_smul_ofRealMat_sub_smul_one_le {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {b z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hge : ∀ i : Fin p, ρ ≤ ‖b * (hA.isHermitian.eigenvalues i : ℂ) - z‖) :
    ‖(b • ofRealMat A - z • 1)⁻¹‖ ≤ ρ⁻¹ := by
  have hne : ∀ i : Fin p, b * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0 := fun i h ↦ by
    have h1 := hge i; rw [h, norm_zero] at h1; linarith
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  let Uℂ : Matrix (Fin p) (Fin p) ℂ := ofRealMat Uℝ
  have hU_mul_R : Uℝ * Uℝᵀ = 1 := by
    simpa [Uℝ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU_star_R : Uℝᵀ * Uℝ = 1 := by
    simpa [Uℝ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU_norm : ‖Uℂ‖ ≤ 1 := by
    refine (l2_opNorm_ofRealMat_le Uℝ).trans ?_
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    change ‖Uℝ.toEuclideanLin v‖ ≤ ‖v‖
    have h1 : ‖Uℝ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hdot : (Uℝ *ᵥ WithLp.ofLp v) ⬝ᵥ (Uℝ *ᵥ WithLp.ofLp v) =
          WithLp.ofLp v ⬝ᵥ WithLp.ofLp v := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU_star_R, Matrix.vecMul_one]
      simpa [dotProduct, sq] using hdot
    nlinarith [norm_nonneg (Uℝ.toEuclideanLin v), norm_nonneg v]
  have hUT_norm : ‖Uℂᵀ‖ ≤ 1 := by
    rw [show Uℂᵀ = ofRealMat Uℝᵀ from (ofRealMat_transpose Uℝ).symm]
    refine (l2_opNorm_ofRealMat_le Uℝᵀ).trans ?_
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    change ‖Uℝᵀ.toEuclideanLin v‖ ≤ ‖v‖
    have h1 : ‖Uℝᵀ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hdot : (Uℝᵀ *ᵥ WithLp.ofLp v) ⬝ᵥ (Uℝᵀ *ᵥ WithLp.ofLp v) =
          WithLp.ofLp v ⬝ᵥ WithLp.ofLp v := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.transpose_transpose, hU_mul_R,
          Matrix.vecMul_one]
      simpa [dotProduct, sq] using hdot
    nlinarith [norm_nonneg (Uℝᵀ.toEuclideanLin v), norm_nonneg v]
  set D_i : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal (fun i : Fin p ↦ (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹)
  have hDi_norm : ‖D_i‖ ≤ ρ⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hρ.le)]
    intro i
    rw [norm_inv]
    exact inv_anti₀ hρ (hge i)
  rw [inv_smul_ofRealMat_sub_smul_one_eq_spectral hA hne]
  calc ‖Uℂ * D_i * Uℂᵀ‖
      ≤ ‖Uℂ * D_i‖ * ‖Uℂᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Uℂ‖ * ‖D_i‖) * ‖Uℂᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ρ⁻¹) * 1 := by
        exact mul_le_mul (mul_le_mul hU_norm hDi_norm (norm_nonneg _) zero_le_one) hUT_norm
          (norm_nonneg _) (by positivity)
    _ = ρ⁻¹ := by ring

private lemma spectral_power_mul {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (d : Fin p → ℂ) (k : ℕ) :
    let Uℂ : Matrix (Fin p) (Fin p) ℂ :=
      ofRealMat (hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    (Uℂ * Matrix.diagonal d * Uℂᵀ) ^ k = Uℂ * Matrix.diagonal (fun i ↦ d i ^ k) * Uℂᵀ := by
  intro Uℂ
  have hU_mul : Uℂ * Uℂᵀ = 1 := eigenvectorUnitaryℂ_mul_transpose hA
  have hU_star : Uℂᵀ * Uℂ = 1 := eigenvectorUnitaryℂ_transpose_mul hA
  induction k with
  | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU_mul]
  | succ k ih =>
      rw [pow_succ, ih]
      calc Uℂ * Matrix.diagonal (fun i ↦ d i ^ k) * Uℂᵀ * (Uℂ * Matrix.diagonal d * Uℂᵀ)
          = Uℂ * Matrix.diagonal (fun i ↦ d i ^ k) * (Uℂᵀ * Uℂ) * Matrix.diagonal d * Uℂᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Uℂ * (Matrix.diagonal (fun i ↦ d i ^ k) * Matrix.diagonal d) * Uℂᵀ := by
            rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uℂ * Matrix.diagonal (fun i ↦ d i ^ (k + 1)) * Uℂᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            rfl

/-- **Exact trace identity**: `tr((ofRealMat A)^k * D^m) = ∑_i λ_i^k * (b λ_i - z)⁻¹^m`
for `D = (b • ofRealMat A - z • 1)⁻¹`. -/
theorem trace_ofRealMat_pow_mul_inv_pow {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {b z : ℂ} (hne : ∀ i : Fin p, b * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0) (k m : ℕ) :
    ((ofRealMat A) ^ k * ((b • ofRealMat A - z • 1)⁻¹) ^ m).trace =
      ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) ^ k *
        (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m := by
  let Uℂ : Matrix (Fin p) (Fin p) ℂ :=
    ofRealMat (hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hU_star : Uℂᵀ * Uℂ = 1 := eigenvectorUnitaryℂ_transpose_mul hA
  have hA_eq := ofRealMat_eq_spectral hA
  rw [inv_smul_ofRealMat_sub_smul_one_eq_spectral hA hne, hA_eq,
    spectral_power_mul hA _ k, spectral_power_mul hA _ m]
  have hprod :
      Uℂ * Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ) ^ k) * Uℂᵀ *
        (Uℂ * Matrix.diagonal (fun i : Fin p ↦
          (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m) * Uℂᵀ) =
      Uℂ * Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ) ^ k *
        (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m) * Uℂᵀ := by
    calc _ = Uℂ * Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ) ^ k) *
              (Uℂᵀ * Uℂ) *
              Matrix.diagonal (fun i : Fin p ↦
                (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m) * Uℂᵀ := by
              simp only [Matrix.mul_assoc]
      _ = Uℂ * (Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ) ^ k) *
              Matrix.diagonal (fun i : Fin p ↦
                (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m)) * Uℂᵀ := by
              rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_star, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- **Exact diagonal entry identity**:
`(A^{1/2} * A^k * D^m * A^{1/2})_{aa} = ∑_i (U_{ai})² * λ_i^{k+1} * (b λ_i - z)⁻¹^m`
for `D = (b • ofRealMat A - z • 1)⁻¹`. -/
theorem diag_sqrt_mul_ofRealMat_pow_mul_inv_pow_mul_sqrt {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {b z : ℂ}
    (hne : ∀ i : Fin p, b * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0)
    (k m : ℕ) (a : Fin p) :
    (ofRealMat (CFC.sqrt A) * ((ofRealMat A) ^ k * ((b • ofRealMat A - z • 1)⁻¹) ^ m) *
      ofRealMat (CFC.sqrt A)) a a =
      ∑ i : Fin p,
        (((hA.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) a i : ℝ) : ℂ) ^ 2 *
          (hA.isHermitian.eigenvalues i : ℂ) ^ (k + 1) *
          (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m := by
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  let Uℂ : Matrix (Fin p) (Fin p) ℂ := ofRealMat Uℝ
  have hU_star : Uℂᵀ * Uℂ = 1 := eigenvectorUnitaryℂ_transpose_mul hA
  have hA_eq := ofRealMat_eq_spectral hA
  have hS_eq : ofRealMat (CFC.sqrt A) =
      Uℂ * Matrix.diagonal (fun i : Fin p ↦ ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uℂᵀ := by
    have h1 := congrArg ofRealMat (cfc_sqrt_eq_spectral hA)
    simpa [Uℂ, Uℝ, ofRealMat_mul, ofRealMat_diagonal, ofRealMat_transpose] using h1
  set Ds := Matrix.diagonal (fun i : Fin p ↦ ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ))
  set Dk := Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ) ^ k)
  set Dm := Matrix.diagonal (fun i : Fin p ↦ (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m)
  have hmat :
      ofRealMat (CFC.sqrt A) * ((ofRealMat A) ^ k * ((b • ofRealMat A - z • 1)⁻¹) ^ m) *
        ofRealMat (CFC.sqrt A) =
      Uℂ * Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ) ^ (k + 1) *
        (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m) * Uℂᵀ := by
    rw [hS_eq, inv_smul_ofRealMat_sub_smul_one_eq_spectral hA hne, hA_eq,
      spectral_power_mul hA _ k, spectral_power_mul hA _ m]
    calc Uℂ * Ds * Uℂᵀ * (Uℂ * Dk * Uℂᵀ * (Uℂ * Dm * Uℂᵀ)) * (Uℂ * Ds * Uℂᵀ)
        = Uℂ * Ds * (Uℂᵀ * Uℂ) * Dk * (Uℂᵀ * Uℂ) * Dm * (Uℂᵀ * Uℂ) * Ds * Uℂᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Uℂ * (Ds * Dk * Dm * Ds) * Uℂᵀ := by
            rw [hU_star, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Uℂ * Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ) ^ (k + 1) *
            (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m) * Uℂᵀ := by
            congr 2
            simp only [Ds, Dk, Dm, Matrix.diagonal_mul_diagonal]
            congr 1; ext i
            have hsq : ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ) *
                ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ) =
                (hA.isHermitian.eigenvalues i : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
            calc ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ) *
                  (hA.isHermitian.eigenvalues i : ℂ) ^ k *
                  (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m *
                  ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ)
                = ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ) *
                  ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ) *
                  (hA.isHermitian.eigenvalues i : ℂ) ^ k *
                  (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m := by ring
              _ = (hA.isHermitian.eigenvalues i : ℂ) ^ (k + 1) *
                  (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ^ m := by
                  rw [hsq, pow_succ']
  rw [hmat, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Uℂ, Uℝ, ofRealMat_apply, sq]
  ring

end SpectralMatrixIdentities

end ProbabilityTheory
