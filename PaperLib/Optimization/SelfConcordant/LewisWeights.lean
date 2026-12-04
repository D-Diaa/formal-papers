module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multiplicative Approximation and $\ell_p$ Lewis Weights

This module develops the reusable foundation for two-sided multiplicative approximation and
$\ell_p$ Lewis weights of full-column-rank real matrices across the entire exponent range
$p \in (0, \infty)$ under standard Lean axioms:

1. **Multiplicative approximation**: `Optimization.ApproxMul` together with reflexivity,
   tolerance monotonicity, approximate symmetry (`Optimization.ApproxMul.symm_of_le_half`), and
   fractional-power preservation (`Optimization.ApproxMul.rpow_of_pos`,
   `Optimization.ApproxMul.rpow_of_mul_le_half`).
2. **$\ell_p$ Lewis weights and projection identities**: `Optimization.IsLpLewisWeight`, the exact
   dimension-sum identity `Optimization.IsLpLewisWeight.sum_eq`, and the coordinatewise upper
   bound `Optimization.IsLpLewisWeight.le_one`.
3. **Log-metric contraction for $0 < p < 4$**: the log-coordinate operator
   `Optimization.lewisLogMap`, its global $\ell_\infty$ Lipschitz bound
   `Optimization.norm_lewisLogMap_sub_le` (`Optimization.lipschitzWith_lewisLogMap`), and strict
   Banach contraction `Optimization.contractingWith_lewisLogMap` with factor $|p / 2 - 1| < 1$
   (Cohen and Peng, 2015).
4. **Existence, uniqueness, and canonical $\ell_p$ Lewis weights for all $0 < p$**: combining
   Banach contraction on $(0, 4)$ with strictly convex log-determinant minimization on
   $(2, \infty)$ yields `Optimization.existsUnique_isLpLewisWeight` and the canonical weight
   vector `Optimization.lpLewisWeight` (Lewis, 1978), together with concrete non-vacuity and
   zero-row sharpness witnesses (`Optimization.lpLewisWeight_one_finTwo`,
   `Optimization.not_exists_isLpLewisWeight_of_zero_row_finThree`).

## Main declarations

* `Optimization.ApproxMul`, `Optimization.approxMul_def`, `Optimization.approxMul_iff`,
  `Optimization.ApproxMul.refl`, `Optimization.ApproxMul.mono`,
  `Optimization.ApproxMul.symm_of_le_half`, `Optimization.ApproxMul.rpow_of_pos`,
  `Optimization.ApproxMul.rpow_of_mul_le_half`.
* `Optimization.IsLpLewisWeight`, `Optimization.isLpLewisWeight_def`,
  `Optimization.isLpLewisWeight_iff`, `Optimization.IsLpLewisWeight.pos`,
  `Optimization.IsLpLewisWeight.eq_apply`, `Optimization.IsLpLewisWeight.sum_eq`,
  `Optimization.IsLpLewisWeight.le_one`.
* `Optimization.lewisLogMap`, `Optimization.lewisLogMap_def`, `Optimization.lewisLogMap_apply`,
  `Optimization.isLpLewisWeight_exp_iff_lewisLogMap_eq`, `Optimization.norm_lewisLogMap_sub_le`,
  `Optimization.lipschitzWith_lewisLogMap`, `Optimization.contractingWith_lewisLogMap`.
* `Optimization.existsUnique_isLpLewisWeight`, `Optimization.lpLewisWeight`,
  `Optimization.lpLewisWeight_def`, `Optimization.isLpLewisWeight_lpLewisWeight`,
  `Optimization.lpLewisWeight_pos`, `Optimization.lpLewisWeight_le_one`,
  `Optimization.sum_lpLewisWeight`, `Optimization.eq_lpLewisWeight_of_isLpLewisWeight`.
* `Optimization.lpLewisWeight_one_finTwo`,
  `Optimization.not_exists_isLpLewisWeight_of_zero_row_finThree`.
-/

public section

open Filter Set Topology
open scoped Matrix MatrixOrder

namespace Optimization

/-! ### Multiplicative Approximation -/

section ApproxMul

/-- Two-sided multiplicative `(1 ± ε)`-approximation: `(1 - ε) * a ≤ b ∧ b ≤ (1 + ε) * a`. -/
def ApproxMul (ε a b : ℝ) : Prop :=
  (1 - ε) * a ≤ b ∧ b ≤ (1 + ε) * a

theorem approxMul_def (ε a b : ℝ) :
    ApproxMul ε a b = ((1 - ε) * a ≤ b ∧ b ≤ (1 + ε) * a) := by rfl

@[simp, grind =] theorem approxMul_iff {ε a b : ℝ} :
    ApproxMul ε a b ↔ (1 - ε) * a ≤ b ∧ b ≤ (1 + ε) * a := by rfl

/-- Reflexivity of `ApproxMul` for `0 ≤ ε` and `0 ≤ a`. -/
theorem ApproxMul.refl {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) : ApproxMul ε a a := by
  rw [approxMul_iff]
  have hεa : 0 ≤ ε * a := mul_nonneg hε ha
  constructor <;> linarith

/-- Monotonicity of `ApproxMul` in the tolerance `ε` when `0 ≤ a`. -/
theorem ApproxMul.mono {ε₁ ε₂ a b : ℝ} (h : ApproxMul ε₁ a b) (hε : ε₁ ≤ ε₂) (ha : 0 ≤ a) :
    ApproxMul ε₂ a b := by
  rw [approxMul_iff] at h ⊢
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) ha).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (by linarith) ha)⟩

/-- Approximate symmetry of `ApproxMul` with doubled tolerance `2 * ε` when `0 ≤ ε ≤ 1 / 2` and
`0 < a`. -/
theorem ApproxMul.symm_of_le_half {ε a b : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 < a)
    (h : ApproxMul ε a b) : ApproxMul (2 * ε) b a := by
  rw [approxMul_iff] at h ⊢
  obtain ⟨hlo, hhi⟩ := h
  have h1 : (1 - 2 * ε) * b ≤ (1 - 2 * ε) * ((1 + ε) * a) :=
    mul_le_mul_of_nonneg_left hhi (by linarith)
  have h2 : (1 + 2 * ε) * ((1 - ε) * a) ≤ (1 + 2 * ε) * b :=
    mul_le_mul_of_nonneg_left hlo (by linarith)
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  exact ⟨h1.trans (by nlinarith [show (1 - 2 * ε) * (1 + ε) ≤ 1 by nlinarith]),
    (by nlinarith [show 1 ≤ (1 + 2 * ε) * (1 - ε) by nlinarith] : a ≤ _).trans h2⟩

private lemma approxMul_rpow_of_factor_bounds {ε a b q c : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (ha : 0 < a) (hq₀ : 0 ≤ q) (h : ApproxMul ε a b)
    (hc_lo : 1 - c ≤ (1 - ε) ^ q) (hc_hi : (1 + ε) ^ q ≤ 1 + c) :
    ApproxMul c (a ^ q) (b ^ q) := by
  rw [approxMul_iff] at h ⊢
  obtain ⟨hlo, hhi⟩ := h
  have h1m : 0 ≤ 1 - ε := by linarith
  have hlow_nonneg : 0 ≤ (1 - ε) * a := mul_nonneg h1m ha.le
  have haq : 0 ≤ a ^ q := Real.rpow_nonneg ha.le q
  have hpow_lo : ((1 - ε) * a) ^ q ≤ b ^ q := Real.rpow_le_rpow hlow_nonneg hlo hq₀
  have hpow_hi : b ^ q ≤ ((1 + ε) * a) ^ q :=
    Real.rpow_le_rpow (hlow_nonneg.trans hlo) hhi hq₀
  rw [Real.mul_rpow h1m ha.le] at hpow_lo
  rw [Real.mul_rpow (by linarith : 0 ≤ 1 + ε) ha.le] at hpow_hi
  exact ⟨(mul_le_mul_of_nonneg_right hc_lo haq).trans hpow_lo,
    hpow_hi.trans (mul_le_mul_of_nonneg_right hc_hi haq)⟩

/-- Fractional power preservation of `ApproxMul` for `0 < a` and `0 ≤ q ≤ 1`: if `0 ≤ ε ≤ 1`,
`0 < a`, `0 ≤ q ≤ 1`, and `ApproxMul ε a b`, then `ApproxMul ε (a ^ q) (b ^ q)`. -/
theorem ApproxMul.rpow_of_pos {ε a b q : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (ha : 0 < a)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (h : ApproxMul ε a b) : ApproxMul ε (a ^ q) (b ^ q) :=
  approxMul_rpow_of_factor_bounds hε₀ hε₁ ha hq₀ h
    (Real.self_le_rpow_of_le_one (by linarith) (by linarith) hq₁)
    (Real.rpow_le_self_of_one_le (by linarith) hq₁)

/-- Positive power scaling of `ApproxMul` with tolerance `2 * q * ε`: if `0 ≤ ε ≤ 1 / 2`, `0 < a`,
`0 ≤ q`, `q * ε ≤ 1 / 2`, and `ApproxMul ε a b`, then `ApproxMul (2 * q * ε) (a ^ q) (b ^ q)`. -/
theorem ApproxMul.rpow_of_mul_le_half {ε a b q : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) (ha : 0 < a)
    (hq₀ : 0 ≤ q) (hqε : q * ε ≤ 1 / 2) (h : ApproxMul ε a b) :
    ApproxMul (2 * q * ε) (a ^ q) (b ^ q) := by
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  have hlog_lo : -(2 * ε) ≤ Real.log (1 - ε) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
    rw [Real.log_inv] at hinv
    have hsub : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by
      rw [inv_eq_one_div, div_sub_one h1m_pos.ne']; ring
    have hfrac : (1 - ε)⁻¹ - 1 ≤ 2 * ε := by rw [hsub, div_le_iff₀ h1m_pos]; nlinarith
    linarith
  have h1m_le : 1 - 2 * q * ε ≤ (1 - ε) ^ q := by
    rw [Real.rpow_def_of_pos h1m_pos, mul_comm (Real.log (1 - ε)) q]
    have hmul : -(2 * q * ε) ≤ q * Real.log (1 - ε) := by
      calc -(2 * q * ε) = q * -(2 * ε) := by ring
        _ ≤ q * Real.log (1 - ε) := mul_le_mul_of_nonneg_left hlog_lo hq₀
    linarith [Real.add_one_le_exp (q * Real.log (1 - ε))]
  have h1p_le : (1 + ε) ^ q ≤ 1 + 2 * q * ε := by
    rw [Real.rpow_def_of_pos h1p_pos, mul_comm (Real.log (1 + ε)) q]
    have hlog_hi : Real.log (1 + ε) ≤ ε := by linarith [Real.log_le_sub_one_of_pos h1p_pos]
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_hi hq₀)
    have h1x_pos : 0 < 1 - q * ε := by linarith
    have hexp_inv : Real.exp (q * ε) ≤ (1 - q * ε)⁻¹ := by
      have hneg : 1 - q * ε ≤ (Real.exp (q * ε))⁻¹ := by
        simpa [sub_eq_add_neg, add_comm, Real.exp_neg] using Real.add_one_le_exp (-(q * ε))
      exact (le_inv_comm₀ h1x_pos (Real.exp_pos (q * ε))).mp hneg
    have hinv_le : (1 - q * ε)⁻¹ ≤ 1 + 2 * q * ε := by
      rw [inv_eq_one_div, div_le_iff₀ h1x_pos]
      have hqx_nonneg : 0 ≤ q * ε := mul_nonneg hq₀ hε₀
      nlinarith
    exact hexp_le.trans (hexp_inv.trans hinv_le)
  exact approxMul_rpow_of_factor_bounds hε₀ (by linarith) ha hq₀ h h1m_le h1p_le

end ApproxMul

/-! ### Private Weighted Gram, Projection, and Leverage-Score Infrastructure -/

section PrivateMatrixHelpers

private def weightGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * Matrix.diagonal w * A

private lemma weightGram_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    weightGram A w = Aᵀ * Matrix.diagonal w * A := rfl

private lemma weightGram_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (j k : Fin n) :
    weightGram A w j k = ∑ i, w i * A i j * A i k := by
  simp only [weightGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma weightGram_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (weightGram A w)ᵀ = weightGram A w := by
  simp [weightGram, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma weightGram_eq_sum_vecMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) :
    weightGram A w = ∑ i, w i • Matrix.vecMulVec (A i) (A i) := by
  ext j k
  simp only [weightGram_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma weightGram_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (w : Fin m → ℝ) :
    weightGram A (s • w) = s • weightGram A w := by
  ext j k
  simp only [weightGram_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma posSemidef_weightGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (weightGram A w).PosSemidef := by
  simpa only [weightGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same A

private lemma posDef_weightGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) : (weightGram A w).PosDef := by
  simpa only [weightGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hA

private lemma posDef_smul_inv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {s : ℝ} (hs : 0 < s) :
    (s • G)⁻¹ = s⁻¹ • G⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hs.ne', one_smul]
  exact Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')

private lemma weightGram_le_weightGram_of_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {w₁ w₂ : Fin m → ℝ} (hle : ∀ i, w₁ i ≤ w₂ i) :
    weightGram A w₁ ≤ weightGram A w₂ := by
  rw [Matrix.le_iff, show weightGram A w₂ - weightGram A w₁ = weightGram A (w₂ - w₁) by
    ext j k
    simp only [Matrix.sub_apply, weightGram_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring]
  exact posSemidef_weightGram A fun i ↦ sub_nonneg.mpr (hle i)

private lemma row_inv_weightGram_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {w₁ w₂ : Fin m → ℝ} (hA : Function.Injective A.mulVec) (hw₁ : ∀ i, 0 < w₁ i)
    (hle : ∀ i, w₁ i ≤ w₂ i) (i : Fin m) :
    A i ⬝ᵥ ((weightGram A w₂)⁻¹ *ᵥ A i) ≤ A i ⬝ᵥ ((weightGram A w₁)⁻¹ *ᵥ A i) := by
  have hinv_le : (weightGram A w₂)⁻¹ ≤ (weightGram A w₁)⁻¹ :=
    (posDef_weightGram A hA hw₁).inv_le_inv (weightGram_le_weightGram_of_le A hle)
  have hquad := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg (A i)
  rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hquad

private lemma row_inv_weightGram_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {w : Fin m → ℝ} (hA : Function.Injective A.mulVec) (hw : ∀ j, 0 < w j)
    {s : ℝ} (hs : 0 < s) (i : Fin m) :
    A i ⬝ᵥ ((weightGram A (s • w))⁻¹ *ᵥ A i) =
      s⁻¹ * (A i ⬝ᵥ ((weightGram A w)⁻¹ *ᵥ A i)) := by
  rw [weightGram_smul, posDef_smul_inv (posDef_weightGram A hA hw) hs,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private noncomputable def projMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A * (weightGram A w)⁻¹ * Aᵀ *
    Matrix.diagonal (fun i ↦ Real.sqrt (w i))

private noncomputable def sigmaVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  w i * (A i ⬝ᵥ ((weightGram A w)⁻¹ *ᵥ A i))

private lemma sigmaVec_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin m) : 0 ≤ sigmaVec A w i :=
  mul_nonneg (hw i) (by simpa only [star_trivial] using
    (posSemidef_weightGram A hw).inv.dotProduct_mulVec_nonneg (A i))

private lemma projMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (i j : Fin m) :
    projMat A w i j =
      Real.sqrt (w i) * Real.sqrt (w j) * (A i ⬝ᵥ ((weightGram A w)⁻¹ *ᵥ A j)) := by
  have hmid : (A * (weightGram A w)⁻¹ * Aᵀ) i j = A i ⬝ᵥ ((weightGram A w)⁻¹ *ᵥ A j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [show projMat A w = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
      (A * (weightGram A w)⁻¹ * Aᵀ) * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) by
      simp only [projMat, Matrix.mul_assoc],
    show ∀ (d : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
      (Matrix.diagonal d * M * Matrix.diagonal d) i j = d i * M i j * d j by
      intro d M; simp [Matrix.mul_apply, Matrix.diagonal_apply], hmid]
  ring

private lemma projMat_isSymm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (projMat A w).IsSymm := by
  rw [Matrix.IsSymm, projMat]
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, weightGram_transpose, Matrix.mul_assoc]

private lemma sqrt_diag_mul_self {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) = Matrix.diagonal w := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Real.mul_self_sqrt (hw i)]
  · simp [hij]

private lemma projMat_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    projMat A w * projMat A w = projMat A w := by
  have hinv : (weightGram A w)⁻¹ * weightGram A w = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_weightGram A hA hw).det_pos.ne')
  rw [show projMat A w * projMat A w =
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A * ((weightGram A w)⁻¹ *
        (Aᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (w i))) * A)) *
        (weightGram A w)⁻¹ * Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) by
      simp only [projMat, Matrix.mul_assoc],
    sqrt_diag_mul_self (fun i ↦ (hw i).le), ← weightGram_def, hinv, Matrix.mul_one]
  rfl

private lemma projMat_diag_eq_sigmaVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin m) : projMat A w i i = sigmaVec A w i := by
  rw [projMat_apply, sigmaVec, Real.mul_self_sqrt (hw i)]

private lemma sigmaVec_eq_sum_col_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) (a : Fin m) :
    sigmaVec A w a = ∑ k, (projMat A w k a) ^ 2 := by
  have hsymm : ∀ x y, projMat A w x y = projMat A w y x := fun x y ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (projMat_isSymm A w) y) x
  have h := congrFun (congrFun (projMat_mul_self A hA hw) a) a
  rw [Matrix.mul_apply, projMat_diag_eq_sigmaVec A (fun i ↦ (hw i).le) a] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hsymm a k, sq]

private lemma sigmaVec_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) (i : Fin m) :
    sigmaVec A w i ≤ 1 := by
  have hterm : (projMat A w i i) ^ 2 ≤ ∑ k, (projMat A w k i) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (projMat A w k i)) (Finset.mem_univ i)
  rw [projMat_diag_eq_sigmaVec A (fun j ↦ (hw j).le) i,
    ← sigmaVec_eq_sum_col_sq A hA hw i] at hterm
  nlinarith [sigmaVec_nonneg A (fun j ↦ (hw j).le) i]

private lemma sum_sigmaVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    ∑ i, sigmaVec A w i = (n : ℝ) := by
  have hinv : (weightGram A w)⁻¹ * weightGram A w = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_weightGram A hA hw).det_pos.ne')
  rw [show ∑ i, sigmaVec A w i = (projMat A w).trace by
      rw [Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦
        (projMat_diag_eq_sigmaVec A (fun j ↦ (hw j).le) i).symm,
    show (projMat A w).trace =
        ((weightGram A w)⁻¹ * (Aᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (w i))) * A)).trace by
      rw [projMat]; simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
        (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A)
        ((weightGram A w)⁻¹ * Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i))),
    sqrt_diag_mul_self (fun j ↦ (hw j).le), ← weightGram_def, hinv]
  simp

end PrivateMatrixHelpers

/-! ### $\ell_p$ Lewis Weights and Projection Bounds -/

section IsLpLewisWeight

/-- A weight vector `u : Fin m → ℝ` is an `ℓ_p` Lewis weight of `A : Matrix (Fin m) (Fin n) ℝ`
if `0 < u i` for all `i` and `u i ^ (2 / p) = a_iᵀ (Aᵀ diag(u ^ (1 - 2 / p)) A)⁻¹ a_i` for every
row `a_i = A i`. -/
def IsLpLewisWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) (u : Fin m → ℝ) : Prop :=
  (∀ i, 0 < u i) ∧
    ∀ i, u i ^ (2 / p) =
      A i ⬝ᵥ ((Aᵀ * Matrix.diagonal (fun j ↦ u j ^ (1 - 2 / p)) * A)⁻¹ *ᵥ A i)

theorem isLpLewisWeight_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) (u : Fin m → ℝ) :
    IsLpLewisWeight A p u =
      ((∀ i, 0 < u i) ∧
        ∀ i, u i ^ (2 / p) =
          A i ⬝ᵥ ((Aᵀ * Matrix.diagonal (fun j ↦ u j ^ (1 - 2 / p)) * A)⁻¹ *ᵥ A i)) := by rfl

@[simp, grind =] theorem isLpLewisWeight_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    {u : Fin m → ℝ} :
    IsLpLewisWeight A p u ↔
      (∀ i, 0 < u i) ∧
        ∀ i, u i ^ (2 / p) =
          A i ⬝ᵥ ((Aᵀ * Matrix.diagonal (fun j ↦ u j ^ (1 - 2 / p)) * A)⁻¹ *ᵥ A i) := by rfl

/-- Coordinate positivity extracted from `IsLpLewisWeight`. -/
theorem IsLpLewisWeight.pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ} {u : Fin m → ℝ}
    (hu : IsLpLewisWeight A p u) (i : Fin m) : 0 < u i := hu.1 i

/-- Coordinate fixed-point identity extracted from `IsLpLewisWeight`. -/
theorem IsLpLewisWeight.eq_apply {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ} {u : Fin m → ℝ}
    (hu : IsLpLewisWeight A p u) (i : Fin m) :
    u i ^ (2 / p) =
      A i ⬝ᵥ ((Aᵀ * Matrix.diagonal (fun j ↦ u j ^ (1 - 2 / p)) * A)⁻¹ *ᵥ A i) := hu.2 i

private lemma isLpLewisWeight_eq_sigmaVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    {u : Fin m → ℝ} (hp : 0 < p) (hu : IsLpLewisWeight A p u) (i : Fin m) :
    u i = sigmaVec A (fun j ↦ u j ^ (1 - 2 / p)) i := by
  have hexp : (1 - 2 / p) + 2 / p = 1 := by
    rw [one_sub_div hp.ne', ← add_div, sub_add_cancel, div_self hp.ne']
  rw [sigmaVec, weightGram_def, ← hu.eq_apply i, ← Real.rpow_add (hu.pos i), hexp, Real.rpow_one]

/-- For a full-column-rank matrix `A` and `0 < p`, the coordinates of any `ℓ_p` Lewis weight `u`
sum to the column dimension `n`. -/
theorem IsLpLewisWeight.sum_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ} {u : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hp : 0 < p) (hu : IsLpLewisWeight A p u) :
    ∑ i, u i = (n : ℝ) := by
  rw [Finset.sum_congr rfl fun i _ ↦ isLpLewisWeight_eq_sigmaVec hp hu i]
  exact sum_sigmaVec_eq A hA fun j ↦ Real.rpow_pos_of_pos (hu.pos j) _

/-- For a full-column-rank matrix `A` and `0 < p`, every coordinate of an `ℓ_p` Lewis weight `u`
satisfies `u i ≤ 1`. -/
theorem IsLpLewisWeight.le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ} {u : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hp : 0 < p) (hu : IsLpLewisWeight A p u) (i : Fin m) :
    u i ≤ 1 := by
  rw [isLpLewisWeight_eq_sigmaVec hp hu i]
  exact sigmaVec_le_one A hA (fun j ↦ Real.rpow_pos_of_pos (hu.pos j) _) i

end IsLpLewisWeight

/-! ### Log-Coordinate Banach Contraction for $0 < p < 4$ -/

section LogContraction

/-- Log-coordinate fixed-point operator for `ℓ_p` Lewis weights (`u_i = exp (y_i)`):
`lewisLogMap A p y i = (p / 2) * log (a_iᵀ (Aᵀ diag(exp((1 - 2 / p) y)) A)⁻¹ a_i)`. -/
noncomputable def lewisLogMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ)
    (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  (p / 2) * Real.log
    (A i ⬝ᵥ ((Aᵀ * Matrix.diagonal (fun j ↦ Real.exp ((1 - 2 / p) * y j)) * A)⁻¹ *ᵥ A i))

theorem lewisLogMap_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) :
    lewisLogMap A p = fun y i ↦ (p / 2) * Real.log
      (A i ⬝ᵥ ((Aᵀ * Matrix.diagonal (fun j ↦ Real.exp ((1 - 2 / p) * y j)) * A)⁻¹ *ᵥ A i)) := by
  rfl

@[simp, grind =] theorem lewisLogMap_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ)
    (y : Fin m → ℝ) (i : Fin m) :
    lewisLogMap A p y i = (p / 2) * Real.log
      (A i ⬝ᵥ ((Aᵀ * Matrix.diagonal (fun j ↦ Real.exp ((1 - 2 / p) * y j)) * A)⁻¹ *ᵥ A i)) := by
  rfl

/-- Bijection between fixed points of `lewisLogMap A p` in log-coordinates and `IsLpLewisWeight`:
for full-column-rank `A` with nonzero rows and `0 < p`, `fun i ↦ exp (y i)` is an `ℓ_p` Lewis
weight of `A` if and only if `lewisLogMap A p y = y`. -/
theorem isLpLewisWeight_exp_iff_lewisLogMap_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) (y : Fin m → ℝ) :
    IsLpLewisWeight A p (fun i ↦ Real.exp (y i)) ↔ lewisLogMap A p y = y := by
  have hexp_diag : (fun j ↦ Real.exp (y j) ^ (1 - 2 / p)) =
      fun j ↦ Real.exp ((1 - 2 / p) * y j) := by
    ext j; rw [← Real.exp_mul, mul_comm]
  refine ⟨fun hu ↦ ?_, fun hy ↦ ⟨fun i ↦ Real.exp_pos (y i), fun i ↦ ?_⟩⟩
  · ext i
    have hi := hu.eq_apply i
    rw [hexp_diag, ← Real.exp_mul] at hi
    rw [lewisLogMap_apply, ← hi, Real.log_exp]
    have hp0 : p ≠ 0 := hp.ne'
    field_simp
  · have hq_pos : 0 < A i ⬝ᵥ
        ((Aᵀ * Matrix.diagonal (fun j ↦ Real.exp ((1 - 2 / p) * y j)) * A)⁻¹ *ᵥ A i) := by
      simpa only [weightGram, star_trivial] using
        (posDef_weightGram A hA fun j ↦ Real.exp_pos _).inv.dotProduct_mulVec_pos (hrows i)
    have hyi := congrFun hy i
    rw [lewisLogMap_apply] at hyi
    have hlog : Real.log
        (A i ⬝ᵥ ((Aᵀ * Matrix.diagonal (fun j ↦ Real.exp ((1 - 2 / p) * y j)) * A)⁻¹ *ᵥ A i)) =
        (2 / p) * y i := by
      have hp0 : p ≠ 0 := hp.ne'
      rw [← hyi]
      field_simp
    rw [hexp_diag, ← Real.exp_log hq_pos, hlog, ← Real.exp_mul, mul_comm]

/-- Global `ℓ_∞` Lipschitz estimate for `lewisLogMap`: for full-column-rank `A` with nonzero rows
and `0 < p`, `‖lewisLogMap A p y - lewisLogMap A p z‖ ≤ |p / 2 - 1| * ‖y - z‖` for all
`y, z : Fin m → ℝ`. -/
theorem norm_lewisLogMap_sub_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p)
    (y z : Fin m → ℝ) :
    ‖lewisLogMap A p y - lewisLogMap A p z‖ ≤ |p / 2 - 1| * ‖y - z‖ := by
  let β : ℝ := 1 - 2 / p
  let d : ℝ := ‖y - z‖
  let wy : Fin m → ℝ := fun j ↦ Real.exp (β * y j)
  let wz : Fin m → ℝ := fun j ↦ Real.exp (β * z j)
  let c : ℝ := Real.exp (|β| * d)
  have hc : 0 < c := Real.exp_pos _
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hwy : ∀ j, 0 < wy j := fun _ ↦ Real.exp_pos _
  have hwz : ∀ j, 0 < wz j := fun _ ↦ Real.exp_pos _
  have hcwz : ∀ j, 0 < (c⁻¹ • wz) j := fun j ↦ mul_pos hcinv (hwz j)
  have hwy_le_cwz : ∀ j, wy j ≤ (c • wz) j := fun j ↦ by
    have hj : |β * y j - β * z j| ≤ |β| * d := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - z) j) (abs_nonneg β)
    have hle : β * y j ≤ |β| * d + β * z j := by linarith [(abs_sub_le_iff.mp hj).1]
    simpa only [wy, wz, c, Pi.smul_apply, smul_eq_mul, ← Real.exp_add] using
      Real.exp_le_exp.mpr hle
  have hcwz_le_wy : ∀ j, (c⁻¹ • wz) j ≤ wy j := fun j ↦ by
    have hj : |β * y j - β * z j| ≤ |β| * d := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - z) j) (abs_nonneg β)
    have hle : -(|β| * d) + β * z j ≤ β * y j := by linarith [(abs_sub_le_iff.mp hj).2]
    simpa only [wy, wz, c, Pi.smul_apply, smul_eq_mul, ← Real.exp_neg, ← Real.exp_add] using
      Real.exp_le_exp.mpr hle
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (abs_nonneg (p / 2 - 1)) (norm_nonneg (y - z)))).mpr fun i ↦ ?_
  let qy : ℝ := A i ⬝ᵥ ((weightGram A wy)⁻¹ *ᵥ A i)
  let qz : ℝ := A i ⬝ᵥ ((weightGram A wz)⁻¹ *ᵥ A i)
  have hqy_pos : 0 < qy := by
    simpa only [qy, star_trivial] using
      (posDef_weightGram A hA hwy).inv.dotProduct_mulVec_pos (hrows i)
  have hqz_pos : 0 < qz := by
    simpa only [qz, star_trivial] using
      (posDef_weightGram A hA hwz).inv.dotProduct_mulVec_pos (hrows i)
  have hlo : c⁻¹ * qz ≤ qy := by
    have h := row_inv_weightGram_antitone A hA hwy hwy_le_cwz i
    rwa [row_inv_weightGram_smul A hA hwz hc i] at h
  have hhi : qy ≤ c * qz := by
    have h := row_inv_weightGram_antitone A hA hcwz hcwz_le_wy i
    rwa [row_inv_weightGram_smul A hA hwz hcinv i, inv_inv] at h
  have hlog_lo : -(|β| * d) + Real.log qz ≤ Real.log qy := by
    have h := Real.log_le_log (mul_pos hcinv hqz_pos) hlo
    rwa [Real.log_mul hcinv.ne' hqz_pos.ne', Real.log_inv, Real.log_exp] at h
  have hlog_hi : Real.log qy ≤ |β| * d + Real.log qz := by
    have h := Real.log_le_log hqy_pos hhi
    rwa [Real.log_mul hc.ne' hqz_pos.ne', Real.log_exp] at h
  have hlog_abs : |Real.log qy - Real.log qz| ≤ |β| * d :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hcoeff : (p / 2) * |β| = |p / 2 - 1| := by
    have hp2 : 0 < p / 2 := half_pos hp
    calc (p / 2) * |β| = |p / 2| * |β| := by rw [abs_of_pos hp2]
      _ = |(p / 2) * β| := (abs_mul _ _).symm
      _ = |p / 2 - 1| := by
        congr 1
        have hp0 : p ≠ 0 := hp.ne'
        dsimp only [β]
        field_simp
  change |(p / 2) * Real.log qy - (p / 2) * Real.log qz| ≤ |p / 2 - 1| * d
  rw [← mul_sub, abs_mul, abs_of_pos (half_pos hp)]
  calc (p / 2) * |Real.log qy - Real.log qz|
      ≤ (p / 2) * (|β| * d) := mul_le_mul_of_nonneg_left hlog_abs (half_pos hp).le
    _ = ((p / 2) * |β|) * d := (mul_assoc _ _ _).symm
    _ = |p / 2 - 1| * d := by rw [hcoeff]

/-- For full-column-rank `A` with nonzero rows and `0 < p`, `lewisLogMap A p` is Lipschitz with
constant `Real.toNNReal |p / 2 - 1|` on `Fin m → ℝ`. -/
theorem lipschitzWith_lewisLogMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) :
    LipschitzWith (Real.toNNReal |p / 2 - 1|) (lewisLogMap A p) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro y z
  rw [Real.coe_toNNReal |p / 2 - 1| (abs_nonneg _)]
  exact norm_lewisLogMap_sub_le A hA hrows hp y z

/-- Log-metric contraction for `0 < p < 4`: for full-column-rank `A` with nonzero rows and
`0 < p < 4`, `lewisLogMap A p` is a strict Banach contraction on `Fin m → ℝ` with contraction
constant `Real.toNNReal |p / 2 - 1| < 1`. -/
theorem contractingWith_lewisLogMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) (hp4 : p < 4) :
    ContractingWith (Real.toNNReal |p / 2 - 1|) (lewisLogMap A p) := by
  refine ⟨?_, lipschitzWith_lewisLogMap A hA hrows hp⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (abs_nonneg _), abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma existsUnique_isLpLewisWeight_of_lt_four {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) (hp4 : p < 4) :
    ∃! u, IsLpLewisWeight A p u := by
  have hcontr := contractingWith_lewisLogMap A hA hrows hp hp4
  let y₀ := ContractingWith.fixedPoint (lewisLogMap A p) hcontr
  have hy₀ : lewisLogMap A p y₀ = y₀ := hcontr.fixedPoint_isFixedPt
  refine ⟨fun i ↦ Real.exp (y₀ i),
    (isLpLewisWeight_exp_iff_lewisLogMap_eq A hA hrows hp y₀).mpr hy₀, fun u hu ↦ ?_⟩
  have hexp : (fun i ↦ Real.exp (Real.log (u i))) = u :=
    funext fun i ↦ Real.exp_log (hu.pos i)
  have hlog_fp : lewisLogMap A p (fun i ↦ Real.log (u i)) = fun i ↦ Real.log (u i) :=
    (isLpLewisWeight_exp_iff_lewisLogMap_eq A hA hrows hp _).mp (hexp.symm ▸ hu)
  have hlog_eq : (fun i ↦ Real.log (u i)) = y₀ :=
    ContractingWith.fixedPoint_unique hcontr hlog_fp
  ext i
  rw [← Real.exp_log (hu.pos i), congrFun hlog_eq i]

end LogContraction

/-! ### Private Convex Log-Determinant Minimization for $p > 2$ -/

section PrivateConvexLogDet

private noncomputable def lewisObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (w : Fin m → ℝ) : ℝ :=
  -Real.log (weightGram A w).det + (1 / (1 + α)) * ∑ i, w i ^ (1 + α)

private lemma convex_posOrthant {m : ℕ} : Convex ℝ {w : Fin m → ℝ | ∀ i, 0 < w i} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simpa using hw₂ i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hw₁ i)) (mul_nonneg hb (hw₂ i).le)

private lemma strictConvexOn_lewisObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {α : ℝ}
    (hA : Function.Injective A.mulVec) (hα : 0 < α) :
    StrictConvexOn ℝ {w : Fin m → ℝ | ∀ i, 0 < w i} (lewisObj A α) := by
  refine ⟨convex_posOrthant, fun w₁ hw₁ w₂ hw₂ hne a b ha hb hab ↦ ?_⟩
  have hsc := strictConvexOn_rpow (by linarith : 1 < 1 + α)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hsum_lt : ∑ i, (a * w₁ i + b * w₂ i) ^ (1 + α) <
      a * (∑ i, w₁ i ^ (1 + α)) + b * (∑ i, w₂ i ^ (1 + α)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum
      (fun i _ ↦ by simpa [smul_eq_mul] using
        hsc.convexOn.2 (hw₁ i).le (hw₂ i).le ha.le hb.le hab)
      ⟨i₀, Finset.mem_univ i₀, by
        simpa [smul_eq_mul] using hsc.2 (hw₁ i₀).le (hw₂ i₀).le hi₀ ha hb hab⟩
  have hG_comb : weightGram A (a • w₁ + b • w₂) = a • weightGram A w₁ + b • weightGram A w₂ := by
    ext j k
    simp only [weightGram_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlog := Matrix.neg_log_det_convex_combination_le
    (posDef_weightGram A hA hw₁) (posDef_weightGram A hA hw₂) ha.le hb.le hab
  simp only [lewisObj, hG_comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_lt_mul_of_pos_left hsum_lt (div_pos zero_lt_one (by linarith) : 0 < 1 / (1 + α))]

private lemma hasDerivAt_reg_update {m : ℕ} {α : ℝ} (hα : 0 < α) (w : Fin m → ℝ) (i : Fin m)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / (1 + α)) * ∑ k, (Function.update w i t k) ^ (1 + α))
      (x ^ α) x := by
  have hsum : (fun t : ℝ ↦ (1 / (1 + α)) * ∑ k, (Function.update w i t k) ^ (1 + α)) =
      fun t : ℝ ↦ (1 / (1 + α)) *
        (t ^ (1 + α) + ∑ k ∈ Finset.univ.erase i, w k ^ (1 + α)) := by
    funext t; congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
    · simp
    · exact Finset.sum_congr rfl fun k hk ↦
        by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum]
  refine (((Real.hasDerivAt_rpow_const (Or.inr (by linarith) : x ≠ 0 ∨ 1 ≤ 1 + α)).add_const
    _).const_mul (1 / (1 + α))).congr_deriv ?_
  have h1α : 1 + α ≠ 0 := by linarith
  rw [show (1 + α) - 1 = α by ring]
  field_simp

private lemma hasDerivAt_neg_log_det_weightGram_update {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) (i : Fin m) (x : ℝ)
    (hpd : (weightGram A (Function.update w i x)).PosDef) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (weightGram A (Function.update w i t)).det)
      (-(A i ⬝ᵥ (weightGram A (Function.update w i x))⁻¹.mulVec (A i))) x := by
  have hmat : 0 + ∑ k, Function.update w i x k • Matrix.vecMulVec (A k) (A k) =
      weightGram A (Function.update w i x) := by rw [zero_add, weightGram_eq_sum_vecMulVec]
  have hd := Matrix.hasDerivAt_log_det_add_sum_vecMulVec_update 0 (fun k ↦ A k)
    (Function.update w i x) i (by rwa [hmat])
  rw [Function.update_self, hmat] at hd
  have hfun : (fun t : ℝ ↦ -Real.log (weightGram A (Function.update w i t)).det) =
      fun t : ℝ ↦ -(Real.log (0 + ∑ k, Function.update (Function.update w i x) i t k •
        Matrix.vecMulVec (A k) (A k)).det) := by
    funext t; congr 3; rw [zero_add, weightGram_eq_sum_vecMulVec]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk]
  rw [hfun]
  exact hd.neg

private lemma rpow_tangent_ineq {α u w : ℝ} (hα : 0 < α) (hu : 0 < u) (hw : 0 < w) :
    w ^ α * (u - w) ≤ (1 / (1 + α)) * u ^ (1 + α) - (1 / (1 + α)) * w ^ (1 + α) := by
  have h1α : 0 < 1 + α := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one h1α.le)
    (div_nonneg hα.le h1α.le) (Real.rpow_nonneg hu.le (1 + α)) (Real.rpow_nonneg hw.le (1 + α))
    (by field_simp : 1 / (1 + α) + α / (1 + α) = 1)
  rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hw.le, mul_one_div_cancel h1α.ne', Real.rpow_one,
    show (1 + α) * (α / (1 + α)) = α by field_simp] at hamgm
  have hpow : w ^ (1 + α) = w * w ^ α := by rw [Real.rpow_add hw 1 α, Real.rpow_one]
  have hcoeff : 1 - 1 / (1 + α) = α / (1 + α) := by field_simp; ring
  have hsplit : (1 / (1 + α)) * u ^ (1 + α) - (1 / (1 + α)) * w ^ (1 + α) - w ^ α * (u - w) =
      (1 / (1 + α)) * u ^ (1 + α) + (α / (1 + α)) * w ^ (1 + α) - u * w ^ α := by
    rw [← hcoeff, hpow]; ring
  linarith

private lemma isMinOn_lewisObj_iff_sigmaVec_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {α : ℝ} {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hα : 0 < α) (hw : ∀ i, 0 < w i) :
    IsMinOn (lewisObj A α) {u | ∀ i, 0 < u i} w ↔
      ∀ i, sigmaVec A w i = w i ^ (1 + α) := by
  refine ⟨fun hmin i ↦ ?_, fun hopt u hu ↦ ?_⟩
  · have hd_tot : HasDerivAt (fun t : ℝ ↦ lewisObj A α (Function.update w i t))
        (-(A i ⬝ᵥ (weightGram A w)⁻¹.mulVec (A i)) + w i ^ α) (w i) := by
      simpa only [lewisObj, Function.update_eq_self] using
        (hasDerivAt_neg_log_det_weightGram_update A w i (w i)
          (by simpa only [Function.update_eq_self] using posDef_weightGram A hA hw)).fun_add
          (hasDerivAt_reg_update hα w i (w i))
    have hloc : IsLocalMin (fun t : ℝ ↦ lewisObj A α (Function.update w i t)) (w i) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (hw i)) fun t (ht : 0 < t) ↦ by
        have hupd : ∀ j, 0 < Function.update w i t j := fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa using ht
          · simpa [hj] using hw j
        have hle : lewisObj A α w ≤ lewisObj A α (Function.update w i t) := hmin hupd
        simpa only [Function.update_eq_self] using hle
    have hquad : A i ⬝ᵥ (weightGram A w)⁻¹.mulVec (A i) = w i ^ α := by
      linarith [hloc.hasDerivAt_eq_zero hd_tot]
    rw [sigmaVec, hquad, Real.rpow_add (hw i) 1 α, Real.rpow_one]
  · have hlog := Matrix.log_det_le_add_trace_mul_sub
      (posDef_weightGram A hA hw) (posDef_weightGram A hA hu)
    have htr : ((weightGram A w)⁻¹ * (weightGram A u - weightGram A w)).trace =
        ∑ i, (u i - w i) * (A i ⬝ᵥ (weightGram A w)⁻¹ *ᵥ A i) := by
      rw [show weightGram A u - weightGram A w =
          ∑ i, (u i - w i) • Matrix.vecMulVec (A i) (A i) by
        rw [weightGram_eq_sum_vecMulVec, weightGram_eq_sum_vecMulVec, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm,
        Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Matrix.mul_vecMulVec,
        Matrix.trace_vecMulVec, dotProduct_comm]
    rw [htr] at hlog
    have hreg_sum : ∑ i, (u i - w i) * (A i ⬝ᵥ (weightGram A w)⁻¹ *ᵥ A i) ≤
        (1 / (1 + α)) * ∑ i, u i ^ (1 + α) - (1 / (1 + α)) * ∑ i, w i ^ (1 + α) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hopt i
      rw [sigmaVec, Real.rpow_add (hw i) 1 α, Real.rpow_one] at hi
      rw [mul_left_cancel₀ (hw i).ne' hi]
      linarith [rpow_tangent_ineq hα (hu i) (hw i)]
    change lewisObj A α w ≤ lewisObj A α u
    rw [lewisObj, lewisObj]
    linarith

private lemma eq_of_sigmaVec_eq_rpow {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {α : ℝ} {w₁ w₂ : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hα : 0 < α)
    (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    (h₁ : ∀ i, sigmaVec A w₁ i = w₁ i ^ (1 + α))
    (h₂ : ∀ i, sigmaVec A w₂ i = w₂ i ^ (1 + α)) :
    w₁ = w₂ := by
  by_contra hne
  have hmin₁ := (isMinOn_lewisObj_iff_sigmaVec_eq hA hα hw₁).mpr h₁
  have hmin₂ := (isMinOn_lewisObj_iff_sigmaVec_eq hA hα hw₂).mpr h₂
  have hlt := (strictConvexOn_lewisObj A hA hα).2 hw₁ hw₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have h1 : lewisObj A α w₁ ≤ lewisObj A α ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) :=
    hmin₁ (convex_posOrthant hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num))
  have h2 : lewisObj A α w₂ ≤ lewisObj A α w₁ := hmin₂ hw₁
  have h3 : lewisObj A α w₁ ≤ lewisObj A α w₂ := hmin₁ hw₂
  linarith

private lemma lewisObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (w : Fin m → ℝ) :
    lewisObj A α w = -Real.log (weightGram A w).det + (1 / (1 + α)) * ∑ i, w i ^ (1 + α) := rfl

private lemma exists_upper_bound_sublevel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {α : ℝ}
    (hA : Function.Injective A.mulVec) (hα : 0 < α) (hm : 0 < m) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ w : Fin m → ℝ, (∀ i, 0 < w i) →
      lewisObj A α w ≤ lewisObj A α 1 → ∀ i, w i ≤ R := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let B := 1 + ∑ i : Fin m, ∑ k : Fin n, (A i k) ^ 2
  have hB1 : 1 ≤ B := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  let C₀ := lewisObj A α 1
  refine ⟨max 1 (max (2 * n * (1 + α) / α)
    (2 * (1 + α) * (C₀ + n * Real.log B) + 1)), le_max_left 1 _, fun w hw hle i ↦ ?_⟩
  let M := Finset.univ.sup' Finset.univ_nonempty w
  have hiM : w i ≤ M := Finset.le_sup' w (Finset.mem_univ i)
  by_cases hM1 : M ≤ 1
  · exact hiM.trans (hM1.trans (le_max_left 1 _))
  · push Not at hM1
    have hMpos : 0 < M := zero_lt_one.trans hM1
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    have hG_pos := posDef_weightGram A hA hw
    have hlog_det : Real.log (weightGram A w).det ≤ n * Real.log M + n * Real.log B := by
      have hdet_le : (weightGram A w).det ≤ (M * B) ^ n := by
        refine (Matrix.PosSemidef.det_le_prod_diag hG_pos.posSemidef).trans
          ((Finset.prod_le_prod₀ (fun _ _ ↦ hG_pos.posSemidef.diag_nonneg) fun k _ ↦ ?_).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]))
        rw [weightGram_apply]
        have hk' : ∑ j, (A j k) ^ 2 ≤ ∑ j, ∑ l : Fin n, (A j l) ^ 2 := Finset.sum_le_sum
          fun j _ ↦ Finset.single_le_sum (fun l _ ↦ sq_nonneg (A j l)) (Finset.mem_univ k)
        calc ∑ j, w j * A j k * A j k ≤ ∑ j, M * (A j k) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [mul_assoc, ← sq]
              exact mul_le_mul_of_nonneg_right
                (Finset.le_sup' w (Finset.mem_univ j)) (sq_nonneg _)
          _ = M * ∑ j, (A j k) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ M * B := mul_le_mul_of_nonneg_left (by linarith) hMpos.le
      have h1 := Real.log_le_log hG_pos.det_pos hdet_le
      rwa [Real.log_pow, Real.log_mul hMpos.ne' (zero_lt_one.trans_le hB1).ne', mul_add] at h1
    have hreg_ge : M ^ (1 + α) ≤ ∑ j, w j ^ (1 + α) := by
      change (Finset.univ.sup' Finset.univ_nonempty w) ^ (1 + α) ≤ _
      rw [hi₀]
      exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hw j).le _) (Finset.mem_univ i₀)
    by_cases hM_thresh : M ≤ 2 * n * (1 + α) / α
    · exact hiM.trans (hM_thresh.trans ((le_max_left _ _).trans (le_max_right 1 _)))
    · push Not at hM_thresh
      have h1α : 0 < 1 + α := by linarith
      have h1 : (n : ℝ) * Real.log M ≤ (M / (2 * (1 + α))) * M ^ α := by
        have hlogM : Real.log M ≤ α⁻¹ * M ^ α := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMpos α)
          rw [Real.log_rpow hMpos] at h
          exact (le_inv_mul_iff₀ hα).mpr (by linarith)
        have hlin : (n : ℝ) * α⁻¹ ≤ M / (2 * (1 + α)) := by
          have := div_le_div_of_nonneg_right hM_thresh.le (by positivity : (0 : ℝ) ≤ 2 * (1 + α))
          have hs : (2 * n * (1 + α) / α) / (2 * (1 + α)) = (n : ℝ) * α⁻¹ := by field_simp
          linarith
        exact ((mul_le_mul_of_nonneg_left hlogM (Nat.cast_nonneg n)).trans_eq
          (mul_assoc _ _ _).symm).trans
          (mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg hMpos.le α))
      have h2 : (1 / (1 + α)) * M ^ (1 + α) = 2 * (M / (2 * (1 + α))) * M ^ α := by
        rw [Real.rpow_add hMpos 1 α, Real.rpow_one]; field_simp
      have h3 : M / (2 * (1 + α)) ≤ (M / (2 * (1 + α))) * M ^ α := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow hM1.le hα.le) (by positivity : 0 ≤ M / (2 * (1 + α)))
      have hM_ub : M ≤ 2 * (1 + α) * (C₀ + n * Real.log B) := by
        have hobj_lb : M / (2 * (1 + α)) ≤ C₀ + n * Real.log B := by
          change lewisObj A α w ≤ C₀ at hle
          rw [lewisObj_def] at hle
          linarith [mul_le_mul_of_nonneg_left hreg_ge (div_nonneg zero_le_one h1α.le)]
        have := mul_le_mul_of_nonneg_left hobj_lb (by positivity : 0 ≤ 2 * (1 + α))
        have hs : 2 * (1 + α) * (M / (2 * (1 + α))) = M := by field_simp
        linarith
      exact hiM.trans (hM_ub.trans ((by linarith : _ ≤ _).trans
        ((le_max_right _ _).trans (le_max_right 1 _))))

private lemma exists_isMinOn_lewisObj_of_pos {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {α : ℝ} (hA : Function.Injective A.mulVec)
    (hrows : ∀ i, A i ≠ 0) (hα : 0 < α) :
    ∃ w, (∀ i, 0 < w i) ∧ IsMinOn (lewisObj A α) {u | ∀ i, 0 < u i} w := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun i ↦ Fin.elim0 i, fun u _ ↦ (Subsingleton.elim u 0).symm ▸ le_rfl⟩
  · obtain ⟨R, hR1, hR_bound⟩ := exists_upper_bound_sublevel A hA hα hm
    let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) R
    have h1_mem : (1 : Fin m → ℝ) ∈ K := fun _ _ ↦ ⟨zero_le_one, hR1⟩
    let reg : (Fin m → ℝ) → ℝ := fun w ↦ (1 / (1 + α)) * ∑ i, (max 0 (w i)) ^ (1 + α)
    let g : (Fin m → ℝ) → EReal :=
      fun w ↦ Matrix.negLogDetEReal (weightGram A w) + (reg w : EReal)
    have hg_lsc : LowerSemicontinuous g :=
      (Matrix.lowerSemicontinuous_negLogDetEReal.comp (continuous_matrix fun j k ↦ by
        simp_rw [weightGram_apply]
        exact continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_apply i).mul continuous_const).mul continuous_const)).add'
        (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_finsetSum Finset.univ
          fun i _ ↦ (continuous_const.max (continuous_apply i)).rpow_const
            fun _ ↦ Or.inr (by linarith)))).lowerSemicontinuous fun _ ↦
          EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
            (.inl (Matrix.negLogDetEReal_ne_bot _))
    have hg_coe : ∀ u ∈ K, (weightGram A u).PosDef →
        g u = (lewisObj A α u : EReal) := fun u huK hu_pd ↦ by
      dsimp only [g, reg]
      rw [Matrix.negLogDetEReal_of_posDef hu_pd, show ∑ i, (max 0 (u i)) ^ (1 + α) =
        ∑ i, u i ^ (1 + α) from Finset.sum_congr rfl fun i _ ↦ by
        rw [max_eq_right (huK i (Set.mem_univ i)).1], ← EReal.coe_add, lewisObj]
    obtain ⟨w, hwK, hw_min⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨1, h1_mem⟩
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) (hg_lsc.lowerSemicontinuousOn K)
    have hg1 : g 1 = (lewisObj A α 1 : EReal) :=
      hg_coe 1 h1_mem (posDef_weightGram A hA fun _ ↦ zero_lt_one)
    have hgw_le1 : g w ≤ g 1 := hw_min h1_mem
    have hw_pd : (weightGram A w).PosDef := by
      rw [← Matrix.negLogDetEReal_lt_top_iff]; by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [show g w = ⊤ by dsimp only [g]; rw [htop, EReal.top_add_coe], hg1] at hgw_le1
      exact not_le_of_gt (EReal.coe_lt_top _) hgw_le1
    have hw_pos : ∀ i, 0 < w i := fun i₀ ↦ by
      rcases eq_or_lt_of_le (hwK i₀ (Set.mem_univ i₀)).1 with hw0 | hw_gt
      · exfalso
        have hupd_eq0 : Function.update w i₀ 0 = w := Function.update_eq_self_iff.mpr hw0
        have hupd_pd : ∀ t : ℝ, 0 ≤ t → (weightGram A (Function.update w i₀ t)).PosDef :=
          fun t ht ↦ by
            rw [show weightGram A (Function.update w i₀ t) =
                weightGram A w + t • Matrix.vecMulVec (A i₀) (A i₀) by
              ext j k
              simp only [weightGram_apply, Matrix.add_apply, Matrix.smul_apply,
                Matrix.vecMulVec_apply, smul_eq_mul]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                ← Finset.add_sum_erase _ (fun i ↦ w i * A i j * A i k) (Finset.mem_univ i₀),
                Finset.sum_congr rfl fun i hi ↦ by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
                Function.update_self, ← hw0]
              ring]
            exact hw_pd.add_posSemidef (by simpa only [star_trivial] using
              (Matrix.posSemidef_vecMulVec_self_star (A i₀)).smul ht)
        let φ : ℝ → ℝ := fun t ↦ -Real.log (weightGram A (Function.update w i₀ t)).det +
          (1 / (1 + α)) * ∑ k, (Function.update w i₀ t k) ^ (1 + α)
        have hd_φ : HasDerivAt φ
            (-(A i₀ ⬝ᵥ (weightGram A (Function.update w i₀ 0))⁻¹.mulVec (A i₀))) 0 := by
          simpa only [φ, Real.zero_rpow hα.ne', add_zero] using
            (hasDerivAt_neg_log_det_weightGram_update A w i₀ 0 (hupd_pd 0 le_rfl)).fun_add
              (hasDerivAt_reg_update hα w i₀ 0)
        have hd_neg : -(A i₀ ⬝ᵥ (weightGram A (Function.update w i₀ 0))⁻¹.mulVec (A i₀)) < 0 := by
          rw [neg_lt_zero]
          simpa only [star_trivial] using (hupd_pd 0 le_rfl).inv.dotProduct_mulVec_pos (hrows i₀)
        obtain ⟨t, ht_neg, ht_Ioo⟩ := (((by simpa [slope_def_field] using
          hd_φ.tendsto_slope_zero_right : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] 0) _
          ).eventually (Iio_mem_nhds hd_neg)).and
          (Ioo_mem_nhdsGT (lt_of_lt_of_le zero_lt_one hR1))).exists
        have htK : Function.update w i₀ t ∈ K := fun j _ ↦ by
          by_cases hj : j = i₀
          · subst hj; simpa using ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
          · simpa [hj] using hwK j (Set.mem_univ j)
        have hle_t : φ 0 ≤ φ t := by
          have h1 : g w ≤ g (Function.update w i₀ t) := hw_min htK
          have h0 : g w = (φ 0 : EReal) := by
            rw [← hupd_eq0]; exact hg_coe _ (hupd_eq0.symm ▸ hwK) (hupd_pd 0 le_rfl)
          rwa [h0, hg_coe _ htK (hupd_pd t ht_Ioo.1.le), EReal.coe_le_coe_iff] at h1
        have htinv : 0 < t⁻¹ := inv_pos.mpr ht_Ioo.1
        nlinarith
      · exact hw_gt
    have hgw_real : g w = (lewisObj A α w : EReal) := hg_coe w hwK hw_pd
    have hw_le1 : lewisObj A α w ≤ lewisObj A α 1 := by
      rwa [hgw_real, hg1, EReal.coe_le_coe_iff] at hgw_le1
    refine ⟨w, hw_pos, fun u hu ↦ ?_⟩
    by_cases huR : ∀ i, u i ≤ R
    · have hle_ereal : g w ≤ g u := hw_min fun i _ ↦ ⟨(hu i).le, huR i⟩
      rwa [hgw_real, hg_coe u (fun i _ ↦ ⟨(hu i).le, huR i⟩) (posDef_weightGram A hA hu),
        EReal.coe_le_coe_iff] at hle_ereal
    · push Not at huR; obtain ⟨i₁, hi₁⟩ := huR
      exact hw_le1.trans (lt_of_not_ge fun hle_u ↦ (hR_bound u hu hle_u i₁).not_gt hi₁).le

private lemma existsUnique_isLpLewisWeight_of_two_lt {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 2 < p) :
    ∃! u, IsLpLewisWeight A p u := by
  let α : ℝ := 2 / (p - 2)
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp)
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have hp0 : p ≠ 0 := by linarith
  have hexp1 : (1 + α) * (1 - 2 / p) = 1 := by dsimp only [α]; field_simp; ring
  have hexp2 : (1 + α) * (2 / p) = α := by dsimp only [α]; field_simp; ring
  have hexp3 : (1 - 2 / p) * α = 2 / p := by dsimp only [α]; field_simp
  have hexp4 : (1 - 2 / p) * (1 + α) = 1 := by dsimp only [α]; field_simp; ring
  obtain ⟨w, hw_pos, hw_min⟩ := exists_isMinOn_lewisObj_of_pos A hA hrows hα
  have hw_opt : ∀ i, sigmaVec A w i = w i ^ (1 + α) :=
    (isMinOn_lewisObj_iff_sigmaVec_eq hA hα hw_pos).mp hw_min
  refine ⟨fun i ↦ w i ^ (1 + α), ⟨fun i ↦ Real.rpow_pos_of_pos (hw_pos i) _, fun i ↦ ?_⟩,
    fun u hu ↦ ?_⟩
  · have hdiag : Aᵀ * Matrix.diagonal (fun j ↦ (w j ^ (1 + α)) ^ (1 - 2 / p)) * A =
        weightGram A w := by
      rw [weightGram]; congr 2; ext j k; by_cases hjk : j = k
      · subst hjk; simp [← Real.rpow_mul (hw_pos j).le, hexp1]
      · simp [hjk]
    rw [hdiag, ← Real.rpow_mul (hw_pos i).le, hexp2]
    have hi := hw_opt i
    rw [sigmaVec, Real.rpow_add (hw_pos i) 1 α, Real.rpow_one] at hi
    exact (mul_left_cancel₀ (hw_pos i).ne' hi.symm)
  · have huw_pos : ∀ i, 0 < u i ^ (1 - 2 / p) := fun i ↦ Real.rpow_pos_of_pos (hu.pos i) _
    have huw_opt : ∀ i, sigmaVec A (fun j ↦ u j ^ (1 - 2 / p)) i =
        (u i ^ (1 - 2 / p)) ^ (1 + α) := fun i ↦ by
      rw [sigmaVec, weightGram, ← hu.eq_apply i,
        Real.rpow_add (huw_pos i) 1 α, Real.rpow_one, ← Real.rpow_mul (hu.pos i).le, hexp3]
    have heq := eq_of_sigmaVec_eq_rpow hA hα huw_pos hw_pos huw_opt hw_opt
    ext i
    rw [← congrFun heq i, ← Real.rpow_mul (hu.pos i).le, hexp4, Real.rpow_one]

end PrivateConvexLogDet

/-! ### Existence, Uniqueness, and Canonical $\ell_p$ Lewis Weights for All $0 < p$ -/

section CanonicalLpLewisWeight

/-- Existence and uniqueness of `ℓ_p` Lewis weights for all `0 < p`: for any full-column-rank
real matrix `A` with nonzero rows and any `0 < p`, there exists a unique vector `u : Fin m → ℝ`
satisfying `IsLpLewisWeight A p u`. -/
theorem existsUnique_isLpLewisWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ)
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) :
    ∃! u, IsLpLewisWeight A p u := by
  by_cases hp3 : p ≤ 3
  · exact existsUnique_isLpLewisWeight_of_lt_four A hA hrows hp (by linarith)
  · exact existsUnique_isLpLewisWeight_of_two_lt A hA hrows (by linarith)

/-- Canonical `ℓ_p` Lewis weight vector of `A : Matrix (Fin m) (Fin n) ℝ` for `0 < p` when `A`
has full column rank and nonzero rows (defaulting to `1` outside that domain). -/
noncomputable def lpLewisWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) : Fin m → ℝ := by
  classical
  exact if h : Function.Injective A.mulVec ∧ (∀ i, A i ≠ 0) ∧ 0 < p then
    Classical.choose (existsUnique_isLpLewisWeight A p h.1 h.2.1 h.2.2).exists
  else
    1

theorem lpLewisWeight_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ)
    [Decidable (Function.Injective A.mulVec ∧ (∀ i, A i ≠ 0) ∧ 0 < p)] :
    lpLewisWeight A p =
      if h : Function.Injective A.mulVec ∧ (∀ i, A i ≠ 0) ∧ 0 < p then
        Classical.choose (existsUnique_isLpLewisWeight A p h.1 h.2.1 h.2.2).exists
      else
        1 := by
  dsimp [lpLewisWeight]
  congr!

/-- For full-column-rank `A` with nonzero rows and `0 < p`, `lpLewisWeight A p` satisfies
`IsLpLewisWeight A p (lpLewisWeight A p)`. -/
theorem isLpLewisWeight_lpLewisWeight {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) :
    IsLpLewisWeight A p (lpLewisWeight A p) := by
  classical
  have hcond : Function.Injective A.mulVec ∧ (∀ i, A i ≠ 0) ∧ 0 < p := ⟨hA, hrows, hp⟩
  have heq : lpLewisWeight A p =
      Classical.choose (existsUnique_isLpLewisWeight A p hA hrows hp).exists := by
    rw [lpLewisWeight_def, dite_eq_left]
    exact hcond
  rw [heq]
  exact Classical.choose_spec (existsUnique_isLpLewisWeight A p hA hrows hp).exists

/-- Every coordinate of `lpLewisWeight A p` is strictly positive when `A` has full column rank
and nonzero rows and `0 < p`. -/
theorem lpLewisWeight_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) (i : Fin m) :
    0 < lpLewisWeight A p i :=
  (isLpLewisWeight_lpLewisWeight hA hrows hp).pos i

/-- Every coordinate of `lpLewisWeight A p` is at most `1` when `A` has full column rank and
nonzero rows and `0 < p`. -/
theorem lpLewisWeight_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) (i : Fin m) :
    lpLewisWeight A p i ≤ 1 :=
  (isLpLewisWeight_lpLewisWeight hA hrows hp).le_one hA hp i

/-- The coordinates of `lpLewisWeight A p` sum to `n` when `A` has full column rank and nonzero
rows and `0 < p`. -/
theorem sum_lpLewisWeight {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p) :
    ∑ i, lpLewisWeight A p i = (n : ℝ) :=
  (isLpLewisWeight_lpLewisWeight hA hrows hp).sum_eq hA hp

/-- Uniqueness characterization of `lpLewisWeight A p`: any vector `u` satisfying
`IsLpLewisWeight A p u` equals `lpLewisWeight A p`. -/
theorem eq_lpLewisWeight_of_isLpLewisWeight {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    {u : Fin m → ℝ} (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) (hp : 0 < p)
    (hu : IsLpLewisWeight A p u) :
    u = lpLewisWeight A p :=
  (existsUnique_isLpLewisWeight A p hA hrows hp).unique hu
    (isLpLewisWeight_lpLewisWeight hA hrows hp)

end CanonicalLpLewisWeight

/-! ### Non-Vacuity and Zero-Row Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2 × Fin 2` witness: for the identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ` and
every `0 < p`, the canonical `ℓ_p` Lewis weight vector equals `1`. -/
theorem lpLewisWeight_one_finTwo {p : ℝ} (hp : 0 < p) :
    lpLewisWeight (1 : Matrix (Fin 2) (Fin 2) ℝ) p = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : Function.Injective A.mulVec := fun x y hxy ↦ by simpa [A] using hxy
  have hrows : ∀ i : Fin 2, A i ≠ 0 := fun i hi ↦ by
    have := congrFun hi i
    simp [A] at this
  have h1 : IsLpLewisWeight A p 1 := by
    refine ⟨fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
    have hG : Aᵀ * Matrix.diagonal (fun j : Fin 2 ↦ (1 : Fin 2 → ℝ) j ^ (1 - 2 / p)) * A = 1 := by
      simp [A]
    rw [Pi.one_apply, Real.one_rpow, hG, inv_one, Matrix.one_mulVec]
    fin_cases i <;> simp [A, dotProduct]
  exact (eq_lpLewisWeight_of_isLpLewisWeight hA hrows hp h1).symm

/-- Sharpness witness for the nonzero-row hypothesis `∀ i, A i ≠ 0`: on `Fin 3 × Fin 2`, the
full-column-rank matrix `Matrix.of ![![1, 0], ![0, 1], ![0, 0]]` has `Function.Injective A.mulVec`
yet admits no `ℓ_p` Lewis weight vector `u : Fin 3 → ℝ` for any `p : ℝ`. -/
theorem not_exists_isLpLewisWeight_of_zero_row_finThree :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    Function.Injective A.mulVec ∧
      ∀ p : ℝ, ¬ ∃ u : Fin 3 → ℝ, IsLpLewisWeight A p u := by
  intro A
  refine ⟨fun x y hxy ↦ ?_, fun p ⟨u, hu⟩ ↦ ?_⟩
  · ext j
    fin_cases j
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 0
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 1
  · have h2 := hu.eq_apply 2
    rw [show A 2 = 0 by ext j; fin_cases j <;> simp [A], zero_dotProduct] at h2
    exact (Real.rpow_pos_of_pos (hu.pos 2) _).ne' h2

end Witnesses

end Optimization
