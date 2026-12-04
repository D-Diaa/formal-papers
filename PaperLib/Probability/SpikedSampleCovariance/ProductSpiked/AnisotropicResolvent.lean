/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedNormBound
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.Resolvent.RankOne

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Deterministic anisotropic sample-covariance resolvents and leave-one-out algebra

This module develops the deterministic complexified resolvent algebra for anisotropic sample
covariance matrices `A^{1/2} (n⁻¹ W Wᵀ) A^{1/2}`:
* complexification `ofRealMat` and operator/Frobenius norm comparisons;
* leave-one-out column deletion `zeroColP`, Sherman–Morrison rank-one updates, and the companion
  Stieltjes identity `-z * companionStieltjes A W z = n⁻¹ ∑ j, anisotropicBeta A W j z`;
* Nevanlinna imaginary-part bounds, the Bai–Silverstein rank-one trace bound
  `‖(B * (R - R_{(j)})).trace‖ ≤ ‖B‖ / z.im`, and spectral diagonalization of the deterministic
  equivalent `(b • ofRealMat A - z • 1)⁻¹`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### Complexification of real matrices -/

section Complexification

variable {m k : Type*}

/-- Complexification of a real matrix `M : Matrix m k ℝ` via `Complex.ofRealHom`. -/
@[expose] def ofRealMat (M : Matrix m k ℝ) : Matrix m k ℂ :=
  M.map Complex.ofRealHom

lemma ofRealMat_def (M : Matrix m k ℝ) : ofRealMat M = M.map Complex.ofRealHom := rfl

@[simp]
lemma ofRealMat_apply (M : Matrix m k ℝ) (i : m) (j : k) :
    ofRealMat M i j = (M i j : ℂ) := rfl

@[simp]
lemma ofRealMat_zero : ofRealMat (0 : Matrix m k ℝ) = 0 := by
  ext i j; simp

@[simp]
lemma ofRealMat_add (A B : Matrix m k ℝ) :
    ofRealMat (A + B) = ofRealMat A + ofRealMat B := by
  ext i j; simp

@[simp]
lemma ofRealMat_sub (A B : Matrix m k ℝ) :
    ofRealMat (A - B) = ofRealMat A - ofRealMat B := by
  ext i j; simp

@[simp]
lemma ofRealMat_smul (c : ℝ) (A : Matrix m k ℝ) :
    ofRealMat (c • A) = (c : ℂ) • ofRealMat A := by
  ext i j; simp

@[simp]
lemma ofRealMat_one [DecidableEq m] : ofRealMat (1 : Matrix m m ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
lemma ofRealMat_mul {l : Type*} [Fintype k] (A : Matrix m k ℝ) (B : Matrix k l ℝ) :
    ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
  ext i j; simp [ofRealMat, Matrix.mul_apply]

@[simp]
lemma ofRealMat_transpose (A : Matrix m k ℝ) :
    ofRealMat Aᵀ = (ofRealMat A)ᵀ := by
  ext i j; simp

lemma ofRealMat_conjTranspose (A : Matrix m k ℝ) :
    ofRealMat Aᵀ = (ofRealMat A)ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

@[simp]
lemma ofRealMat_trace [Fintype m] (A : Matrix m m ℝ) :
    (ofRealMat A).trace = (A.trace : ℂ) := by
  simp [Matrix.trace]

@[simp]
lemma ofRealMat_diagonal [DecidableEq m] (d : m → ℝ) :
    ofRealMat (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [h]

lemma ofRealMat_vecMulVec (u : m → ℝ) (v : k → ℝ) :
    ofRealMat (Matrix.vecMulVec u v) =
      Matrix.vecMulVec (fun i ↦ (u i : ℂ)) (fun j ↦ (v j : ℂ)) := by
  ext i j; simp [Matrix.vecMulVec_apply]

lemma ofRealMat_mulVec [Fintype k] (A : Matrix m k ℝ) (v : k → ℝ) :
    ofRealMat A *ᵥ (fun j ↦ (v j : ℂ)) = fun i ↦ ((A *ᵥ v) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

lemma isHermitian_ofRealMat {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    (ofRealMat A).IsHermitian := by
  rw [Matrix.IsHermitian, ← ofRealMat_conjTranspose]
  exact congrArg ofRealMat (by simpa [Matrix.IsHermitian] using hA)

lemma posSemidef_ofRealMat {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : (ofRealMat A).PosSemidef := by
  have hsqrt_t : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa [Matrix.IsHermitian] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsq : ofRealMat A = (ofRealMat (CFC.sqrt A))ᴴ * ofRealMat (CFC.sqrt A) := by
    rw [← ofRealMat_conjTranspose, ← ofRealMat_mul, hsqrt_t, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma measurable_ofRealMat : Measurable (ofRealMat (m := m) (k := k)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  change Measurable (Complex.ofReal ∘ fun M : Matrix m k ℝ ↦ M i j)
  exact Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply

lemma vecMulVec_mulVec [Fintype k] {R : Type*} [CommSemiring R]
    (u : m → R) (w v : k → R) :
    Matrix.vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma vecMul_vecMulVec [Fintype m] {R : Type*} [CommSemiring R]
    (v u : m → R) (w : k → R) :
    v ᵥ* Matrix.vecMulVec u w = (v ⬝ᵥ u) • w := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

lemma vecMulVec_zero_left' {R : Type*} [MulZeroClass R] (v : k → R) :
    Matrix.vecMulVec (0 : m → R) v = 0 := by
  ext i j; simp [Matrix.vecMulVec_apply]

section L2OpNormHelpers

open scoped Matrix.Norms.L2Operator

/-- Complexifying a real matrix does not increase its `L²` operator norm. -/
lemma l2_opNorm_ofRealMat_le [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m k ℝ) : ‖ofRealMat A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let xr : EuclideanSpace ℝ k := WithLp.toLp 2 (fun j ↦ (x j).re)
  let xi : EuclideanSpace ℝ k := WithLp.toLp 2 (fun j ↦ (x j).im)
  have hmul_re (i : m) : ((ofRealMat A).toEuclideanLin x i).re = (A.toEuclideanLin xr) i := by
    change ((ofRealMat A *ᵥ x.ofLp) i).re = (A *ᵥ xr.ofLp) i
    simp [Matrix.mulVec, dotProduct, xr]
  have hmul_im (i : m) : ((ofRealMat A).toEuclideanLin x i).im = (A.toEuclideanLin xi) i := by
    change ((ofRealMat A *ᵥ x.ofLp) i).im = (A *ᵥ xi.ofLp) i
    simp [Matrix.mulVec, dotProduct, xi]
  have hsq : ‖(ofRealMat A).toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    calc ‖(ofRealMat A).toEuclideanLin x‖ ^ 2
        = ∑ i : m, ‖(ofRealMat A).toEuclideanLin x i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ = ∑ i : m, (((A.toEuclideanLin xr) i) ^ 2 + ((A.toEuclideanLin xi) i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hmul_re, hmul_im, sq, sq]
      _ = ‖A.toEuclideanLin xr‖ ^ 2 + ‖A.toEuclideanLin xi‖ ^ 2 := by
          rw [Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs]
      _ ≤ (‖A‖ * ‖xr‖) ^ 2 + (‖A‖ * ‖xi‖) ^ 2 := add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec xr) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec xi) 2)
      _ = ‖A‖ ^ 2 * (‖xr‖ ^ 2 + ‖xi‖ ^ 2) := by ring
      _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
          congr 1
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [xr, xi, Real.norm_eq_abs, sq]
      _ = (‖A‖ * ‖x‖) ^ 2 := by ring
  change ‖(ofRealMat A).toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖
  nlinarith [norm_nonneg ((ofRealMat A).toEuclideanLin x),
    mul_nonneg (norm_nonneg A) (norm_nonneg x)]

/-- For `A ≥ 0`, `‖ofRealMat (CFC.sqrt A)‖ ^ 2 ≤ ‖A‖`. -/
lemma l2_opNorm_ofRealMat_sqrt_sq_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : ‖ofRealMat (CFC.sqrt A)‖ ^ 2 ≤ ‖A‖ :=
  (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_ofRealMat_le (CFC.sqrt A)) 2).trans_eq
    hA.l2_opNorm_sqrt_sq

/-- Squared Frobenius sum of a complex matrix is at most `card ι` times its squared `L²` operator
norm. -/
lemma sum_norm_sq_le_card_mul_l2_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    (∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2) ≤ (Fintype.card ι : ℝ) * ‖M‖ ^ 2 := by
  calc ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2
      = ∑ j : ι, ∑ i : ι, ‖M i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : ι, ‖M‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        let ej : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
        have hcol : ∑ i : ι, ‖M i j‖ ^ 2 = ‖M.toEuclideanLin ej‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 2
          change M i j = (M *ᵥ ej.ofLp) i
          simp [Matrix.mulVec, dotProduct, ej]
        rw [hcol]
        have hej : ‖ej‖ = 1 := by simp [ej]
        have hle := M.l2_opNorm_mulVec ej
        rw [hej, mul_one] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (Fintype.card ι : ℝ) * ‖M‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Norm of a complex matrix-vector product `M *ᵥ v` in terms of `L²` operator norm. -/
lemma sum_norm_mulVec_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (v : κ → ℂ) :
    ∑ i : ι, ‖(M *ᵥ v) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j : κ, ‖v j‖ ^ 2 := by
  let vE : EuclideanSpace ℂ κ := WithLp.toLp 2 v
  have hv : ‖vE‖ ^ 2 = ∑ j : κ, ‖v j‖ ^ 2 := EuclideanSpace.norm_sq_eq vE
  have hMv : ‖M.toEuclideanLin vE‖ ^ 2 = ∑ i : ι, ‖(M *ᵥ v) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [← hMv, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec vE) 2

end L2OpNormHelpers

end Complexification

/-! ### Anisotropic resolvents, leave-one-out updates, and Nevanlinna bounds -/

section DeterministicResolvent

variable {p n : ℕ}

/-- Matrix obtained from `W` by zeroing out column `j`. -/
@[expose] def zeroColP (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) : Matrix (Fin p) (Fin n) ℝ :=
  fun i k ↦ if k = j then 0 else W i k

lemma zeroColP_eq (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    zeroColP W j = fun i k ↦ if k = j then 0 else W i k := rfl

@[simp]
lemma zeroCol_apply_self (W : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin n) :
    zeroColP W j i j = 0 := by simp [zeroColP]

@[simp]
lemma zeroColP_applyNe (W : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) {j k : Fin n} (h : k ≠ j) :
    zeroColP W j i k = W i k := by simp [zeroColP, h]

/-- Build a `p × n` matrix from its family of `n` column vectors. -/
@[expose] def ofCols (X : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  fun i j ↦ X j i

lemma ofCols_def (X : Fin n → Fin p → ℝ) : ofCols X = fun i j ↦ X j i := rfl

@[simp]
lemma ofCols_apply (X : Fin n → Fin p → ℝ) (i : Fin p) (j : Fin n) :
    ofCols X i j = X j i := rfl

@[simp]
lemma zeroCol_ofCols_update (X : Fin n → Fin p → ℝ) (j : Fin n) (y : Fin p → ℝ) :
    zeroColP (ofCols (Function.update X j y)) j = zeroColP (ofCols X) j := by
  ext i k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

lemma measurable_zeroCol (j : Fin n) :
    Measurable (fun W : Matrix (Fin p) (Fin n) ℝ ↦ zeroColP W j) := by
  refine Measurable.of_eval_matrix _ fun i k ↦ ?_
  by_cases h : k = j
  · subst h; simp only [zeroCol_apply_self]; exact measurable_const
  · simp only [zeroColP_applyNe _ _ h]; exact Matrix.measurable_apply

lemma measurable_ofCols : Measurable (ofCols (p := p) (n := n)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  exact (measurable_pi_apply i).comp (measurable_pi_apply j)

/-- Colored real column vector `A^{1/2} w_j` for column `j` of `W`. -/
@[expose] def anisotropicColVecReal (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) : Fin p → ℝ :=
  CFC.sqrt A *ᵥ fun i ↦ W i j

lemma anisotropicColVecReal_def (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    anisotropicColVecReal A W j = CFC.sqrt A *ᵥ fun i ↦ W i j := rfl

/-- Complexified colored column vector `A^{1/2} w_j`. -/
@[expose] def anisotropicColVec (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) : Fin p → ℂ :=
  fun i ↦ (anisotropicColVecReal A W j i : ℂ)

lemma anisotropicColVec_def (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    anisotropicColVec A W j = fun i ↦ (anisotropicColVecReal A W j i : ℂ) := rfl

lemma anisotropicColVec_eq_mulVec (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    anisotropicColVec A W j = ofRealMat (CFC.sqrt A) *ᵥ fun i ↦ (W i j : ℂ) := by
  rw [anisotropicColVec_def, anisotropicColVecReal_def, ofRealMat_mulVec]

@[simp]
lemma star_anisotropicColVec (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    star (anisotropicColVec A W j) = anisotropicColVec A W j := by
  ext i; simp [anisotropicColVec]

/-- Resolvent `(A^{1/2} (n⁻¹ W Wᵀ) A^{1/2} - z I)⁻¹` of an anisotropic sample covariance matrix. -/
@[expose] def anisotropicResolvent (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (ofRealMat (anisotropicSampleCovariance A W) - z • 1)⁻¹

lemma anisotropicResolvent_def (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    anisotropicResolvent A W z = (ofRealMat (anisotropicSampleCovariance A W) - z • 1)⁻¹ := rfl

/-- Leave-one-out resolvent obtained by deleting column `j` of `W`. -/
@[expose] def anisotropicLeaveOneOutResolvent (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  anisotropicResolvent A (zeroColP W j) z

lemma anisotropicLeaveOneOutResolvent_def (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) :
    anisotropicLeaveOneOutResolvent A W j z = anisotropicResolvent A (zeroColP W j) z := rfl

/-- Normalized leave-one-out quadratic form `n⁻¹ v_jᴴ R_{(j)} v_j`. -/
@[expose] def anisotropicQuadForm (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) : ℂ :=
  ((n : ℂ)⁻¹) *
    (star (anisotropicColVec A W j) ⬝ᵥ
      (anisotropicLeaveOneOutResolvent A W j z *ᵥ anisotropicColVec A W j))

lemma anisotropicQuadForm_def (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) :
    anisotropicQuadForm A W j z =
      ((n : ℂ)⁻¹) *
        (star (anisotropicColVec A W j) ⬝ᵥ
          (anisotropicLeaveOneOutResolvent A W j z *ᵥ anisotropicColVec A W j)) := rfl

/-- Leave-one-out Sherman–Morrison factor `β_j = (1 + n⁻¹ v_jᴴ R_{(j)} v_j)⁻¹`. -/
@[expose] def anisotropicBeta (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) : ℂ :=
  (1 + anisotropicQuadForm A W j z)⁻¹

lemma anisotropicBeta_def (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) :
    anisotropicBeta A W j z = (1 + anisotropicQuadForm A W j z)⁻¹ := rfl

/-- Empirical companion Stieltjes transform `n⁻¹ tr(R(z)) + (p/n - 1) / z`. -/
@[expose] def companionStieltjes (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) : ℂ :=
  ((n : ℂ)⁻¹) * (anisotropicResolvent A W z).trace + (((p : ℂ) / (n : ℂ) - 1) / z)

lemma companionStieltjes_def (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    companionStieltjes A W z =
      ((n : ℂ)⁻¹) * (anisotropicResolvent A W z).trace + (((p : ℂ) / (n : ℂ) - 1) / z) := rfl

lemma measurable_anisotropicResolvent (A : Matrix (Fin p) (Fin p) ℝ) (z : ℂ) :
    Measurable (fun W : Matrix (Fin p) (Fin n) ℝ ↦ anisotropicResolvent A W z) := by
  unfold anisotropicResolvent
  refine TauCeti.measurable_matrix_inv.comp ?_
  have h1 : Measurable (fun W : Matrix (Fin p) (Fin n) ℝ ↦
      ofRealMat (anisotropicSampleCovariance A W)) :=
    measurable_ofRealMat.comp (measurable_anisotropicSampleCovariance A)
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.sub_apply]
  exact (Matrix.measurable_apply.comp h1).sub measurable_const

lemma measurable_anisotropicLeaveOneOutResolvent (A : Matrix (Fin p) (Fin p) ℝ) (j : Fin n)
    (z : ℂ) :
    Measurable (fun W : Matrix (Fin p) (Fin n) ℝ ↦ anisotropicLeaveOneOutResolvent A W j z) :=
  (measurable_anisotropicResolvent A z).comp (measurable_zeroCol j)

lemma measurable_companionStieltjes (A : Matrix (Fin p) (Fin p) ℝ) (z : ℂ) :
    Measurable (fun W : Matrix (Fin p) (Fin n) ℝ ↦ companionStieltjes A W z) := by
  unfold companionStieltjes
  have htr : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
    Finset.measurable_sum _ fun i _ ↦ Matrix.measurable_apply
  exact (measurable_const.mul (htr.comp (measurable_anisotropicResolvent A z))).add measurable_const

/-- Column-sum decomposition of `anisotropicSampleCovariance`:
`A^{1/2} (n⁻¹ W Wᵀ) A^{1/2} = n⁻¹ ∑_k v_k v_kᵀ`. -/
lemma anisotropicSampleCovariance_eq_sum_vecMulVec (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) :
    anisotropicSampleCovariance A W =
      ((n : ℝ)⁻¹) • ∑ k : Fin n,
        Matrix.vecMulVec (anisotropicColVecReal A W k) (anisotropicColVecReal A W k) := by
  ext i l
  rw [anisotropicSampleCovariance_def]
  have hsc : ∀ y x : Fin p, W.sampleCovariance y x =
      (n : ℝ)⁻¹ * ∑ k : Fin n, W y k * W x k := fun y x ↦ by
    simp [Matrix.sampleCovariance_apply, Fintype.card_fin]
  simp only [Matrix.smul_apply, Matrix.mul_apply, hsc, Matrix.sum_apply, Matrix.vecMulVec_apply,
    anisotropicColVecReal_def, Matrix.mulVec, dotProduct, smul_eq_mul]
  have hsym : ∀ x : Fin p, CFC.sqrt A x l = CFC.sqrt A l x := fun x ↦ by
    have hH := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH l) x
  simp_rw [hsym, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Rank-one column split: `M = M_{(j)} + n⁻¹ v_j v_jᵀ`. -/
lemma anisotropicSampleCovariance_eq_zeroCol_add (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    anisotropicSampleCovariance A W =
      anisotropicSampleCovariance A (zeroColP W j) +
        ((n : ℝ)⁻¹) • Matrix.vecMulVec
          (anisotropicColVecReal A W j) (anisotropicColVecReal A W j) := by
  rw [anisotropicSampleCovariance_eq_sum_vecMulVec A W,
    anisotropicSampleCovariance_eq_sum_vecMulVec A (zeroColP W j), ← smul_add]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hzero : anisotropicColVecReal A (zeroColP W j) j = 0 := by
    ext i; simp [anisotropicColVecReal, Matrix.mulVec, dotProduct]
  have hother : ∀ k ∈ Finset.univ.erase j,
      anisotropicColVecReal A (zeroColP W j) k = anisotropicColVecReal A W k := fun k hk ↦ by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    ext i; simp [anisotropicColVecReal, Matrix.mulVec, dotProduct, hkj]
  rw [hzero, vecMulVec_zero_left', zero_add, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hother k hk]

/-- Complexified rank-one column split. -/
lemma ofRealMat_anisotropicSampleCovariance_eq_zeroCol_add (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    ofRealMat (anisotropicSampleCovariance A W) =
      ofRealMat (anisotropicSampleCovariance A (zeroColP W j)) +
        (((n : ℝ)⁻¹ : ℝ) : ℂ) •
          Matrix.vecMulVec (anisotropicColVec A W j) (star (anisotropicColVec A W j)) := by
  rw [anisotropicSampleCovariance_eq_zeroCol_add A W j, ofRealMat_add, ofRealMat_smul,
    ofRealMat_vecMulVec, star_anisotropicColVec]
  rfl

/-- Sherman–Morrison rank-one resolvent update for anisotropic sample covariance matrices. -/
lemma anisotropicResolvent_eq_leaveOneOut_sub (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    anisotropicResolvent A W z =
      anisotropicLeaveOneOutResolvent A W j z -
        (((n : ℂ)⁻¹) * anisotropicBeta A W j z) •
          Matrix.vecMulVec
            (anisotropicLeaveOneOutResolvent A W j z *ᵥ anisotropicColVec A W j)
            (star (anisotropicColVec A W j) ᵥ* anisotropicLeaveOneOutResolvent A W j z) := by
  have hH : (ofRealMat (anisotropicSampleCovariance A (zeroColP W j))).IsHermitian :=
    isHermitian_ofRealMat (isHermitian_anisotropicSampleCovariance A (zeroColP W j))
  have hupd := hH.inv_add_smul_vecMulVec_sub_smul_one ((n : ℝ)⁻¹)
    (anisotropicColVec A W j) (z := z) (by simpa using hz)
  rw [anisotropicResolvent_def, ofRealMat_anisotropicSampleCovariance_eq_zeroCol_add A W j]
  refine hupd.trans ?_
  rw [anisotropicLeaveOneOutResolvent_def, anisotropicResolvent_def, anisotropicBeta_def,
    anisotropicQuadForm_def, anisotropicLeaveOneOutResolvent_def, anisotropicResolvent_def]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv]

/-- Nonvanishing of the Sherman–Morrison denominator `1 + n⁻¹ v_jᴴ R_{(j)} v_j`. -/
lemma one_add_anisotropicQuadForm_ne_zero (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    1 + anisotropicQuadForm A W j z ≠ 0 := by
  have hH : (ofRealMat (anisotropicSampleCovariance A (zeroColP W j))).IsHermitian :=
    isHermitian_ofRealMat (isHermitian_anisotropicSampleCovariance A (zeroColP W j))
  simpa [anisotropicQuadForm_def, anisotropicLeaveOneOutResolvent_def, anisotropicResolvent_def]
    using hH.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero ((n : ℝ)⁻¹)
      (anisotropicColVec A W j) (z := z) (by simpa using hz)

/-- Sherman–Morrison column absorption: `R *ᵥ v_j = β_j • (R_{(j)} *ᵥ v_j)`. -/
lemma anisotropicResolvent_mulVec_colVec (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    anisotropicResolvent A W z *ᵥ anisotropicColVec A W j =
      anisotropicBeta A W j z •
        (anisotropicLeaveOneOutResolvent A W j z *ᵥ anisotropicColVec A W j) := by
  set Rj := anisotropicLeaveOneOutResolvent A W j z
  set v := anisotropicColVec A W j
  set q := anisotropicQuadForm A W j z
  have hden : 1 + q ≠ 0 := one_add_anisotropicQuadForm_ne_zero A W j hz
  rw [anisotropicResolvent_eq_leaveOneOut_sub A W j hz, sub_mulVec, smul_mulVec,
    vecMulVec_mulVec,
    show (((n : ℂ)⁻¹) * anisotropicBeta A W j z) • ((star v ᵥ* Rj ⬝ᵥ v) • (Rj *ᵥ v)) =
        (anisotropicBeta A W j z * q) • (Rj *ᵥ v) by
      rw [smul_smul, show q = ((n : ℂ)⁻¹) * (star v ⬝ᵥ (Rj *ᵥ v)) from rfl,
        ← Matrix.dotProduct_mulVec]
      congr 1; ring]
  rw [show Rj *ᵥ v - (anisotropicBeta A W j z * q) • (Rj *ᵥ v) =
      (1 - anisotropicBeta A W j z * q) • (Rj *ᵥ v) by rw [sub_smul, one_smul]]
  congr 1
  change 1 - (1 + q)⁻¹ * q = (1 + q)⁻¹
  field_simp [hden]
  ring

/-- Left Sherman–Morrison column absorption: `v_jᴴ ᵥ* R = β_j • (v_jᴴ ᵥ* R_{(j)})`. -/
lemma star_colVec_vecMul_anisotropicResolvent (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    star (anisotropicColVec A W j) ᵥ* anisotropicResolvent A W z =
      anisotropicBeta A W j z •
        (star (anisotropicColVec A W j) ᵥ* anisotropicLeaveOneOutResolvent A W j z) := by
  set Rj := anisotropicLeaveOneOutResolvent A W j z
  set v := anisotropicColVec A W j
  set q := anisotropicQuadForm A W j z
  have hden : 1 + q ≠ 0 := one_add_anisotropicQuadForm_ne_zero A W j hz
  rw [anisotropicResolvent_eq_leaveOneOut_sub A W j hz, vecMul_sub, vecMul_smul,
    vecMul_vecMulVec,
    show (((n : ℂ)⁻¹) * anisotropicBeta A W j z) • ((star v ⬝ᵥ (Rj *ᵥ v)) • (star v ᵥ* Rj)) =
        (anisotropicBeta A W j z * q) • (star v ᵥ* Rj) by
      rw [smul_smul, show q = ((n : ℂ)⁻¹) * (star v ⬝ᵥ (Rj *ᵥ v)) from rfl]
      congr 1; ring]
  rw [show star v ᵥ* Rj - (anisotropicBeta A W j z * q) • (star v ᵥ* Rj) =
      (1 - anisotropicBeta A W j z * q) • (star v ᵥ* Rj) by rw [sub_smul, one_smul]]
  congr 1
  change 1 - (1 + q)⁻¹ * q = (1 + q)⁻¹
  field_simp [hden]
  ring

/-- Weighted trace rank-one update:
`tr(C R) - tr(C R_{(j)}) = -n⁻¹ β_j (v_jᴴ R_{(j)} C R_{(j)} v_j)`. -/
lemma trace_mul_anisotropicResolvent_sub_leaveOneOut (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (C : Matrix (Fin p) (Fin p) ℂ) (j : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    (C * anisotropicResolvent A W z).trace -
        (C * anisotropicLeaveOneOutResolvent A W j z).trace =
      -((n : ℂ)⁻¹) * anisotropicBeta A W j z *
        (star (anisotropicColVec A W j) ⬝ᵥ
          ((anisotropicLeaveOneOutResolvent A W j z * C *
              anisotropicLeaveOneOutResolvent A W j z) *ᵥ anisotropicColVec A W j)) := by
  set Rj := anisotropicLeaveOneOutResolvent A W j z
  set v := anisotropicColVec A W j
  rw [anisotropicResolvent_eq_leaveOneOut_sub A W j hz, mul_sub, Matrix.trace_sub,
    sub_sub_cancel_left, mul_smul_comm, Matrix.trace_smul,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm (C *ᵥ (Rj *ᵥ v)) (star v ᵥ* Rj),
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, smul_eq_mul]
  ring

/-- Fundamental identity relating the companion Stieltjes transform to the average of `β_j`:
`-z * companionStieltjes A W z = n⁻¹ ∑ j, anisotropicBeta A W j z`. -/
lemma neg_mul_companionStieltjes_eq_avg_beta (hn : 0 < n) (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    -z * companionStieltjes A W z = ((n : ℂ)⁻¹) * ∑ j : Fin n, anisotropicBeta A W j z := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set M := ofRealMat (anisotropicSampleCovariance A W)
  set R := anisotropicResolvent A W z
  have hH : M.IsHermitian := isHermitian_ofRealMat (isHermitian_anisotropicSampleCovariance A W)
  have hunit : IsUnit (M - z • 1) := hH.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)
  have hMR : M * R = 1 + z • R := by
    have h1 : (M - z • 1) * R = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    rw [sub_mul, smul_mul, one_mul] at h1
    exact eq_add_of_sub_eq h1
  have htr_lhs : (M * R).trace = (p : ℂ) + z * R.trace := by
    rw [hMR, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]
  have hM_sum : M = ((n : ℂ)⁻¹) • ∑ j : Fin n,
      Matrix.vecMulVec (anisotropicColVec A W j) (star (anisotropicColVec A W j)) := by
    change ofRealMat (anisotropicSampleCovariance A W) = _
    rw [anisotropicSampleCovariance_eq_sum_vecMulVec A W, ofRealMat_smul]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    ext i l
    simp only [ofRealMat_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, star_anisotropicColVec]
    rfl
  have htr_rhs : (M * R).trace = (n : ℂ) - ∑ j : Fin n, anisotropicBeta A W j z := by
    rw [hM_sum, smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      Finset.mul_sum]
    have hterm : ∀ j : Fin n,
        ((n : ℂ)⁻¹) *
          (Matrix.vecMulVec (anisotropicColVec A W j) (star (anisotropicColVec A W j)) * R).trace =
        1 - anisotropicBeta A W j z := fun j ↦ by
      rw [Matrix.vecMulVec_mul, star_colVec_vecMul_anisotropicResolvent A W j hz,
        Matrix.vecMulVec_smul, Matrix.trace_smul, Matrix.trace_vecMulVec,
        dotProduct_comm, ← Matrix.dotProduct_mulVec, smul_eq_mul]
      have hden := one_add_anisotropicQuadForm_ne_zero A W j hz
      rw [show (n : ℂ)⁻¹ * (anisotropicBeta A W j z *
            (star (anisotropicColVec A W j) ⬝ᵥ
              (anisotropicLeaveOneOutResolvent A W j z *ᵥ anisotropicColVec A W j))) =
          anisotropicBeta A W j z * anisotropicQuadForm A W j z by
        rw [anisotropicQuadForm_def]; ring]
      rw [anisotropicBeta_def]
      field_simp [hden]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have heq : (p : ℂ) + z * R.trace = (n : ℂ) - ∑ j : Fin n, anisotropicBeta A W j z :=
    htr_lhs.symm.trans htr_rhs
  rw [companionStieltjes_def]
  field_simp [hn0, hz0]
  linear_combination -heq

/-! #### Imaginary-part, Ward, and Nevanlinna bounds for PSD resolvents -/

/-- Spectral quadratic form identity for Hermitian resolvents. -/
private lemma star_dotProduct_inv_sub_smul_one_eq_sum {H : Matrix (Fin p) (Fin p) ℂ}
    (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (u : Fin p → ℂ) :
    let U : Matrix (Fin p) (Fin p) ℂ := hH.eigenvectorUnitary
    star u ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ u) =
      ∑ i : Fin p, ((‖(Uᴴ *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) * ((hH.eigenvalues i : ℂ) - z)⁻¹ := by
  intro U
  have hnot : z ∉ spectrum ℂ H := hH.notMem_spectrum_of_im_ne_zero (by simpa using hz)
  rw [hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hnot]
  simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,
    show star u ᵥ* U = star (Uᴴ *ᵥ u) by
      simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change star ((Uᴴ *ᵥ u) i) * (((hH.eigenvalues i : ℂ) - z)⁻¹ * (Uᴴ *ᵥ u) i) = _
  rw [show star ((Uᴴ *ᵥ u) i) * (((hH.eigenvalues i : ℂ) - z)⁻¹ * (Uᴴ *ᵥ u) i) =
      (star ((Uᴴ *ᵥ u) i) * (Uᴴ *ᵥ u) i) * ((hH.eigenvalues i : ℂ) - z)⁻¹ by ring,
    RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Ward vector identity for Hermitian resolvents:
`z.im * ∑ i, ‖((H - z • 1)⁻¹ *ᵥ u) i‖² = (star u ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ u)).im`,
and `∑ i, ‖((H - z • 1)⁻¹ᴴ *ᵥ u) i‖² = ∑ i, ‖((H - z • 1)⁻¹ *ᵥ u) i‖²`. -/
lemma sum_norm_inv_sub_smul_one_mulVec_sq {H : Matrix (Fin p) (Fin p) ℂ}
    (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (u : Fin p → ℂ) :
    z.im * ∑ i : Fin p, ‖((H - z • 1)⁻¹ *ᵥ u) i‖ ^ 2 =
      (star u ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ u)).im ∧
    ∑ i : Fin p, ‖((H - z • 1)⁻¹ᴴ *ᵥ u) i‖ ^ 2 =
      ∑ i : Fin p, ‖((H - z • 1)⁻¹ *ᵥ u) i‖ ^ 2 := by
  let Uu : Matrix.unitaryGroup (Fin p) ℂ := hH.eigenvectorUnitary
  let U : Matrix (Fin p) (Fin p) ℂ := Uu
  let w : Fin p → ℂ := Uᴴ *ᵥ u
  have hnot : z ∉ spectrum ℂ H := hH.notMem_spectrum_of_im_ne_zero (by simpa using hz)
  have hnot_c : conj z ∉ spectrum ℂ H := hH.notMem_spectrum_of_im_ne_zero (by simpa using hz)
  have hU_norm : ∀ x : Fin p → ℂ, ∑ i : Fin p, ‖(U *ᵥ x) i‖ ^ 2 = ∑ i : Fin p, ‖x i‖ ^ 2 :=
    fun x ↦ by
      have h1 : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          show Uᴴ * U = 1 from Unitary.coe_star_mul_self Uu, Matrix.one_mulVec]
      have h2 : ∀ y : Fin p → ℂ, (star y ⬝ᵥ y).re = ∑ i : Fin p, ‖y i‖ ^ 2 := fun y ↦ by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← h2 (U *ᵥ x), ← h2 x, h1]
  have hR_norm : ∑ i : Fin p, ‖((H - z • 1)⁻¹ *ᵥ u) i‖ ^ 2 =
      ∑ i : Fin p, ‖w i‖ ^ 2 / Complex.normSq ((hH.eigenvalues i : ℂ) - z) := by
    rw [hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hnot]
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_norm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec_diagonal, norm_mul, norm_inv, mul_pow, inv_pow,
      Complex.normSq_eq_norm_sq, div_eq_mul_inv, RCLike.ofReal_eq_complex_ofReal, w, U, Uu]
    exact mul_comm _ _
  have hRh_norm : ∑ i : Fin p, ‖((H - z • 1)⁻¹ᴴ *ᵥ u) i‖ ^ 2 =
      ∑ i : Fin p, ‖w i‖ ^ 2 / Complex.normSq ((hH.eigenvalues i : ℂ) - z) := by
    rw [hH.conjTranspose_inv_sub_smul_one,
      hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hnot_c]
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_norm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec_diagonal, norm_mul, norm_inv, mul_pow, inv_pow,
      Complex.normSq_eq_norm_sq, div_eq_mul_inv, RCLike.ofReal_eq_complex_ofReal, w, U, Uu]
    have hconj_norm : ‖(hH.eigenvalues i : ℂ) - conj z‖ = ‖(hH.eigenvalues i : ℂ) - z‖ := by
      rw [← Complex.norm_conj, map_sub, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [hconj_norm, mul_comm]
  refine ⟨?_, hRh_norm.trans hR_norm.symm⟩
  rw [hR_norm, star_dotProduct_inv_sub_smul_one_eq_sum hH hz u, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
  have him : (((hH.eigenvalues i : ℂ) - z).im) = -z.im := by simp
  rw [him, neg_neg]; ring

/-- For a PSD complex matrix `H` and `0 < z.im`, `0 ≤ (uᴴ (H - z I)⁻¹ u).im`. -/
lemma im_star_dotProduct_inv_sub_smul_one_nonneg {H : Matrix (Fin p) (Fin p) ℂ}
    (hH : H.PosSemidef) {z : ℂ} (hz : 0 < z.im) (u : Fin p → ℂ) :
    0 ≤ (star u ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ u)).im := by
  rw [← (sum_norm_inv_sub_smul_one_mulVec_sq hH.isHermitian hz.ne' u).1]
  exact mul_nonneg hz.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a PSD complex matrix `H` and `0 < z.im`, `0 ≤ (z * (uᴴ (H - z I)⁻¹ u)).im`. -/
lemma im_mul_star_dotProduct_inv_sub_smul_one_nonneg {H : Matrix (Fin p) (Fin p) ℂ}
    (hH : H.PosSemidef) {z : ℂ} (hz : 0 < z.im) (u : Fin p → ℂ) :
    0 ≤ (z * (star u ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ u))).im := by
  rw [star_dotProduct_inv_sub_smul_one_eq_sum hH.isHermitian hz.ne' u,
    Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  set lam : ℝ := hH.isHermitian.eigenvalues i
  have hlam : 0 ≤ lam := hH.eigenvalues_nonneg i
  rw [show z * (((‖((hH.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ)ᴴ *ᵥ u) i‖ ^ 2 :
        ℝ) : ℂ) * ((lam : ℂ) - z)⁻¹) =
      ((‖((hH.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ)ᴴ *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) *
        (z * ((lam : ℂ) - z)⁻¹) by ring,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  refine mul_nonneg (sq_nonneg _) ?_
  rw [Complex.mul_im, Complex.inv_re, Complex.inv_im]
  have hre : ((lam : ℂ) - z).re = lam - z.re := by simp
  have him : ((lam : ℂ) - z).im = -z.im := by simp
  rw [hre, him, neg_neg]
  have hcalc : z.re * (z.im / Complex.normSq ((lam : ℂ) - z)) +
      z.im * ((lam - z.re) / Complex.normSq ((lam : ℂ) - z)) =
      z.im * lam / Complex.normSq ((lam : ℂ) - z) := by ring
  rw [hcalc]
  exact div_nonneg (mul_nonneg hz.le hlam) (Complex.normSq_nonneg _)

/-- For PSD complex matrices `B, H` and `0 < z.im`, both `(tr(B (H - z I)⁻¹)).im ≥ 0` and
`(z * tr(B (H - z I)⁻¹)).im ≥ 0`. -/
lemma im_trace_posSemidef_mul_inv_sub_smul_one_nonneg {B H : Matrix (Fin p) (Fin p) ℂ}
    (hB : B.PosSemidef) (hH : H.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (B * (H - z • 1)⁻¹).trace.im ∧ 0 ≤ (z * (B * (H - z • 1)⁻¹).trace).im := by
  let S : Matrix (Fin p) (Fin p) ℂ := CFC.sqrt B
  have hS_herm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hBS : B = Sᴴ * S := by
    rw [hS_herm, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have htr : (B * (H - z • 1)⁻¹).trace =
      ∑ k : Fin p, star (fun i ↦ Sᴴ i k) ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ (fun i ↦ Sᴴ i k)) := by
    rw [hBS, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
      Matrix.conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr]
  refine ⟨?_, ?_⟩
  · rw [Complex.im_sum]
    exact Finset.sum_nonneg fun k _ ↦ im_star_dotProduct_inv_sub_smul_one_nonneg hH hz _
  · rw [Finset.mul_sum, Complex.im_sum]
    exact Finset.sum_nonneg fun k _ ↦ im_mul_star_dotProduct_inv_sub_smul_one_nonneg hH hz _

/-- Nevanlinna inverse bound: if `0 < z.im`, `0 ≤ t.im`, and `0 ≤ (z * t).im`, then `1 + t ≠ 0`,
`‖(1 + t)⁻¹‖ ≤ ‖z‖ / z.im`, `((1 + t)⁻¹).im ≤ 0`, and `0 < (-(1 + t)⁻¹ / z).im`. -/
lemma inv_one_add_spec {z t : ℂ} (hz : 0 < z.im) (ht : 0 ≤ t.im) (hzt : 0 ≤ (z * t).im) :
    1 + t ≠ 0 ∧ ‖(1 + t)⁻¹‖ ≤ ‖z‖ / z.im ∧ ((1 + t)⁻¹).im ≤ 0 ∧
      0 < (-(1 + t)⁻¹ / z).im := by
  have him_prod : z.im ≤ (z * (1 + t)).im := by
    rw [mul_add, mul_one, Complex.add_im]; linarith
  have hnorm_prod : z.im ≤ ‖z * (1 + t)‖ :=
    him_prod.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hprod_ne : z * (1 + t) ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm_prod; linarith
  have h1t_ne : 1 + t ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hnorm_inv : ‖(1 + t)⁻¹‖ ≤ ‖z‖ / z.im := by
    rw [norm_inv, le_div_iff₀ hz]
    have hmul : ‖1 + t‖⁻¹ * z.im ≤ ‖1 + t‖⁻¹ * (‖z‖ * ‖1 + t‖) :=
      mul_le_mul_of_nonneg_left (hnorm_prod.trans_eq (norm_mul z (1 + t)))
        (inv_nonneg.mpr (norm_nonneg _))
    have hpos : 0 < ‖1 + t‖ := norm_pos_iff.mpr h1t_ne
    have hsimp : ‖1 + t‖⁻¹ * (‖z‖ * ‖1 + t‖) = ‖z‖ := by field_simp [hpos.ne']
    linarith
  have him_inv : ((1 + t)⁻¹).im ≤ 0 := by
    rw [Complex.inv_im]
    have h1t_im : (1 + t).im = t.im := by simp
    rw [h1t_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (Complex.normSq_nonneg _)
  have him_neg_div : 0 < (-(1 + t)⁻¹ / z).im := by
    rw [show -(1 + t)⁻¹ / z = -(z * (1 + t))⁻¹ by
      rw [div_eq_mul_inv, mul_inv]; ring,
      Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos (lt_of_lt_of_le hz him_prod) (Complex.normSq_pos.mpr hprod_ne)
  exact ⟨h1t_ne, hnorm_inv, him_inv, him_neg_div⟩

/-- Deterministic bound on `β_j`: `‖β_j‖ ≤ ‖z‖ / z.im` and `β_j.im ≤ 0`. -/
lemma norm_anisotropicBeta_le_and_im_nonpos (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ‖anisotropicBeta A W j z‖ ≤ ‖z‖ / z.im ∧ (anisotropicBeta A W j z).im ≤ 0 := by
  have hH : (ofRealMat (anisotropicSampleCovariance A (zeroColP W j))).PosSemidef :=
    posSemidef_ofRealMat (posSemidef_anisotropicSampleCovariance A (zeroColP W j))
  set quad : ℂ := star (anisotropicColVec A W j) ⬝ᵥ
    (anisotropicLeaveOneOutResolvent A W j z *ᵥ anisotropicColVec A W j)
  have ht : 0 ≤ (anisotropicQuadForm A W j z).im := by
    rw [anisotropicQuadForm_def, show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (im_star_dotProduct_inv_sub_smul_one_nonneg hH hz _)
  have hzt : 0 ≤ (z * anisotropicQuadForm A W j z).im := by
    have hq_eq : z * anisotropicQuadForm A W j z = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (z * quad) := by
      rw [anisotropicQuadForm_def]; simp only [Complex.ofReal_inv, Complex.ofReal_natCast]; ring
    rw [hq_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (im_mul_star_dotProduct_inv_sub_smul_one_nonneg hH hz _)
  obtain ⟨_, hnorm, him, _⟩ := inv_one_add_spec hz ht hzt
  exact ⟨hnorm, him⟩

/-- **Bai–Silverstein rank-one trace bound**: for any deterministic `B : Matrix (Fin p) (Fin p) ℂ`
and `0 < z.im`, `‖(B * (R - R_{(j)})).trace‖ ≤ ‖B‖ / z.im` pointwise for every `W`. -/
lemma norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin p) ℂ) (j : Fin n)
    {z : ℂ} (hz : 0 < z.im) :
    ‖(B * (anisotropicResolvent A W z - anisotropicLeaveOneOutResolvent A W j z)).trace‖ ≤
      (by open scoped Matrix.Norms.L2Operator in exact ‖B‖) / z.im := by
  open scoped Matrix.Norms.L2Operator in
  rw [mul_sub, Matrix.trace_sub, trace_mul_anisotropicResolvent_sub_leaveOneOut A W B j hz.ne']
  set H := ofRealMat (anisotropicSampleCovariance A (zeroColP W j))
  have hH : H.PosSemidef :=
    posSemidef_ofRealMat (posSemidef_anisotropicSampleCovariance A (zeroColP W j))
  set Rj := anisotropicLeaveOneOutResolvent A W j z
  set v := anisotropicColVec A W j
  let xE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (Rjᴴ *ᵥ v)
  let yE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (Rj *ᵥ v)
  have hinner : star v ⬝ᵥ ((Rj * B * Rj) *ᵥ v) = ⟪xE, B.toEuclideanLin yE⟫_ℂ := by
    have h1 : star v ⬝ᵥ ((Rj * B * Rj) *ᵥ v) = star (Rjᴴ *ᵥ v) ⬝ᵥ (B *ᵥ (Rj *ᵥ v)) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    simp [xE, yE, PiLp.inner_apply, dotProduct, RCLike.star_def, mul_comm]
  have hward := sum_norm_inv_sub_smul_one_mulVec_sq hH.isHermitian hz.ne' v
  have hxE_sq : ‖xE‖ ^ 2 = ‖yE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hward.2
  have hyE_sq : z.im * ‖yE‖ ^ 2 = (star v ⬝ᵥ (Rj *ᵥ v)).im := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hward.1
  have hquad_le : ‖star v ⬝ᵥ ((Rj * B * Rj) *ᵥ v)‖ ≤
      ‖B‖ * ((star v ⬝ᵥ (Rj *ᵥ v)).im / z.im) := by
    have hxnorm : ‖xE‖ = ‖yE‖ := by
      nlinarith [norm_nonneg xE, norm_nonneg yE, hxE_sq]
    calc ‖star v ⬝ᵥ ((Rj * B * Rj) *ᵥ v)‖
        = ‖⟪xE, B.toEuclideanLin yE⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖xE‖ * ‖B.toEuclideanLin yE‖ := norm_inner_le_norm _ _
      _ ≤ ‖xE‖ * (‖B‖ * ‖yE‖) := by gcongr; exact B.l2_opNorm_mulVec yE
      _ = ‖B‖ * ‖yE‖ ^ 2 := by rw [hxnorm]; ring
      _ = ‖B‖ * ((star v ⬝ᵥ (Rj *ᵥ v)).im / z.im) := by
          congr 1; rw [eq_div_iff hz.ne', mul_comm, hyE_sq]
  have hq_im : (anisotropicQuadForm A W j z).im = (n : ℝ)⁻¹ * (star v ⬝ᵥ (Rj *ᵥ v)).im := by
    rw [anisotropicQuadForm_def, show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hq_im_nn : 0 ≤ (anisotropicQuadForm A W j z).im := by
    rw [hq_im]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (im_star_dotProduct_inv_sub_smul_one_nonneg hH hz v)
  have hβ_im : ‖anisotropicBeta A W j z‖ * (anisotropicQuadForm A W j z).im ≤ 1 := by
    rw [anisotropicBeta_def, norm_inv]
    have hden := one_add_anisotropicQuadForm_ne_zero A W j hz.ne'
    have hle : (anisotropicQuadForm A W j z).im ≤ ‖1 + anisotropicQuadForm A W j z‖ := by
      have : (1 + anisotropicQuadForm A W j z).im = (anisotropicQuadForm A W j z).im := by simp
      rw [← this]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have hpos : 0 < ‖1 + anisotropicQuadForm A W j z‖ := norm_pos_iff.mpr hden
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hle
  rw [norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖anisotropicBeta A W j z‖ * ‖star v ⬝ᵥ ((Rj * B * Rj) *ᵥ v)‖
      ≤ (n : ℝ)⁻¹ * ‖anisotropicBeta A W j z‖ *
          (‖B‖ * ((star v ⬝ᵥ (Rj *ᵥ v)).im / z.im)) := by gcongr
    _ = (‖anisotropicBeta A W j z‖ * (anisotropicQuadForm A W j z).im) * (‖B‖ / z.im) := by
        rw [hq_im]; ring
    _ ≤ 1 * (‖B‖ / z.im) := by gcongr
    _ = ‖B‖ / z.im := one_mul _

section SpectralDet

open scoped Matrix.Norms.L2Operator

/-- For PSD `A`, `0 < z.im`, and `b.im ≤ 0`, `b • ofRealMat A - z • 1` is invertible with
`L²` operator norm of its inverse at most `z.im⁻¹`, and explicit spectral trace formulas. -/
lemma inv_smul_ofRealMat_sub_smul_one_spec {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {z b : ℂ} (hz : 0 < z.im) (hb : b.im ≤ 0) :
    IsUnit (b • ofRealMat A - z • 1) ∧
      ‖(b • ofRealMat A - z • 1)⁻¹‖ ≤ z.im⁻¹ ∧
      ((b • ofRealMat A - z • 1)⁻¹).trace =
        ∑ i : Fin p, (b * (hA.isHermitian.eigenvalues i : ℂ) - z)⁻¹ ∧
      (ofRealMat A * (b • ofRealMat A - z • 1)⁻¹).trace =
        ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) /
          (b * (hA.isHermitian.eigenvalues i : ℂ) - z) := by
  let Uℝ : Matrix (Fin p) (Fin p) ℝ := hA.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin p) (Fin p) ℂ := ofRealMat Uℝ
  have hU_mul_star : U * Uᴴ = 1 := by
    rw [← ofRealMat_conjTranspose, ← ofRealMat_mul]
    have h := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    simpa [Uℝ, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrArg ofRealMat h
  have hU_star_mul : Uᴴ * U = 1 := by
    rw [← ofRealMat_conjTranspose, ← ofRealMat_mul]
    have h := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    simpa [Uℝ, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrArg ofRealMat h
  let Uu : Matrix.unitaryGroup (Fin p) ℂ := ⟨U, hU_star_mul, hU_mul_star⟩
  have hA_diag : ofRealMat A =
      U * Matrix.diagonal (fun i : Fin p ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have hspec := hA.isHermitian.spectral_theorem
    have hreal : A = Uℝ * Matrix.diagonal hA.isHermitian.eigenvalues * Uℝᵀ := by
      have h1 : A = Uℝ * (Matrix.diagonal hA.isHermitian.eigenvalues * star Uℝ) := by
        simpa [Uℝ, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hspec
      exact h1.trans (by
        rw [← Matrix.mul_assoc, star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial])
    have hmap := congrArg ofRealMat hreal
    simpa only [ofRealMat_mul, ofRealMat_diagonal, ofRealMat_conjTranspose] using hmap
  set d : Fin p → ℂ := fun i ↦ b * (hA.isHermitian.eigenvalues i : ℂ) - z
  have hd_norm : ∀ i : Fin p, z.im ≤ ‖d i‖ := fun i ↦ by
    have hlam : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
    have him : (d i).im = b.im * hA.isHermitian.eigenvalues i - z.im := by
      simp [d, Complex.mul_im]
    have hneg : z.im ≤ -(d i).im := by rw [him]; nlinarith
    exact hneg.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
  have hd_ne : ∀ i : Fin p, d i ≠ 0 := fun i h ↦ by
    have := hd_norm i; rw [h, norm_zero] at this; linarith
  have hM_diag : b • ofRealMat A - z • 1 = U * Matrix.diagonal d * Uᴴ := by
    calc b • ofRealMat A - z • 1
        = b • (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) -
            z • (U * 1 * Uᴴ) := by rw [hA_diag, mul_one, hU_mul_star]
      _ = U * (b • Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) - z • 1) * Uᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * Matrix.diagonal d * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [d, h]
  have hinv_diag : (b • ofRealMat A - z • 1)⁻¹ = U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ := by
    have hmul : (U * Matrix.diagonal d * Uᴴ) *
        (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ) = 1 := by
      calc (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ)
          = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᴴ := by
            rw [hU_star_mul, mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, hd_ne]
        _ = 1 := by rw [mul_one, hU_mul_star]
    rw [hM_diag]
    exact Matrix.inv_eq_right_inv hmul
  have hunit : IsUnit (b • ofRealMat A - z • 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, hM_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hUdet : IsUnit U.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b := Uᴴ.det)
      (by rw [← Matrix.det_mul, hU_mul_star, Matrix.det_one]))
    have hUhdet : IsUnit Uᴴ.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b := U.det)
      (by rw [← Matrix.det_mul, hU_star_mul, Matrix.det_one]))
    exact (hUdet.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i))).mul
      hUhdet
  have hnorm : ‖(b • ofRealMat A - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
    rw [hinv_diag]
    have h1 : ‖(Uu : Matrix (Fin p) (Fin p) ℂ) * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
        ((star Uu : Matrix.unitaryGroup (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ)‖ =
        ‖Matrix.diagonal (fun i ↦ (d i)⁻¹)‖ := by
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    change ‖(Uu : Matrix (Fin p) (Fin p) ℂ) * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
        ((star Uu : Matrix.unitaryGroup (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ)‖ ≤ z.im⁻¹
    rw [h1, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hz.le)]
    intro i
    rw [norm_inv]
    exact inv_anti₀ hz (hd_norm i)
  have htr1 : ((b • ofRealMat A - z • 1)⁻¹).trace = ∑ i : Fin p, (d i)⁻¹ := by
    rw [hinv_diag, Matrix.trace_mul_cycle, hU_star_mul, one_mul, Matrix.trace_diagonal]
  have htr2 : (ofRealMat A * (b • ofRealMat A - z • 1)⁻¹).trace =
      ∑ i : Fin p, (hA.isHermitian.eigenvalues i : ℂ) / d i := by
    rw [hinv_diag, hA_diag]
    have hprod : (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ) =
        U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ) / d i) * Uᴴ := by
      calc (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ)
          = U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᴴ := by
            rw [hU_star_mul, mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ) / d i) * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            congr 1
    rw [hprod, Matrix.trace_mul_cycle, hU_star_mul, one_mul, Matrix.trace_diagonal]
  exact ⟨hunit, hnorm, htr1, htr2⟩

/-- `L²` operator norm bound `‖anisotropicResolvent A W z‖ ≤ z.im⁻¹`. -/
lemma l2_opNorm_anisotropicResolvent_le (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖anisotropicResolvent A W z‖ ≤ z.im⁻¹ := by
  have hH : (ofRealMat (anisotropicSampleCovariance A W)).IsHermitian :=
    isHermitian_ofRealMat (isHermitian_anisotropicSampleCovariance A W)
  simpa [anisotropicResolvent_def, abs_of_pos hz] using
    hH.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')

end SpectralDet

/-- Fundamental resolvent comparison identity against `D = (b • ofRealMat A - z • 1)⁻¹`:
`R - D = b • (D * Aℂ * R) - n⁻¹ ∑_j β_j (D * v_j v_jᴴ * R_{(j)})`. -/
lemma anisotropicResolvent_sub_det {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (W : Matrix (Fin p) (Fin n) ℝ) {z b : ℂ} (hz : 0 < z.im) (hb : b.im ≤ 0) :
    let D := (b • ofRealMat A - z • 1)⁻¹
    anisotropicResolvent A W z - D =
      b • (D * ofRealMat A * anisotropicResolvent A W z) -
        ((n : ℂ)⁻¹) • ∑ j : Fin n,
          anisotropicBeta A W j z •
            (D * Matrix.vecMulVec (anisotropicColVec A W j) (star (anisotropicColVec A W j)) *
              anisotropicLeaveOneOutResolvent A W j z) := by
  intro D
  set M := ofRealMat (anisotropicSampleCovariance A W)
  set R := anisotropicResolvent A W z
  have hD_unit : IsUnit (b • ofRealMat A - z • 1) :=
    (inv_smul_ofRealMat_sub_smul_one_spec hA hz hb).1
  have hM_herm : M.IsHermitian :=
    isHermitian_ofRealMat (isHermitian_anisotropicSampleCovariance A W)
  have hM_unit : IsUnit (M - z • 1) :=
    hM_herm.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne')
  have hRD : R - D = D * (b • ofRealMat A - M) * R := by
    have h1 : D * (b • ofRealMat A - z • 1) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD_unit)
    have h2 : (M - z • 1) * R = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_unit)
    calc R - D = 1 * R - D * 1 := by simp
      _ = (D * (b • ofRealMat A - z • 1)) * R - D * ((M - z • 1) * R) := by rw [h1, h2]
      _ = D * ((b • ofRealMat A - z • 1) - (M - z • 1)) * R := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = D * (b • ofRealMat A - M) * R := by congr 2; abel
  have hM_sum : M = ((n : ℂ)⁻¹) • ∑ j : Fin n,
      Matrix.vecMulVec (anisotropicColVec A W j) (star (anisotropicColVec A W j)) := by
    change ofRealMat (anisotropicSampleCovariance A W) = _
    rw [anisotropicSampleCovariance_eq_sum_vecMulVec A W, ofRealMat_smul]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1; ext i l
    simp only [ofRealMat_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, star_anisotropicColVec]
    rfl
  rw [hRD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [hM_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_assoc D, Matrix.vecMulVec_mul,
    star_colVec_vecMul_anisotropicResolvent A W j hz.ne',
    Matrix.vecMulVec_smul, ← Matrix.vecMulVec_mul, Matrix.mul_smul, ← Matrix.mul_assoc]

end DeterministicResolvent

end ProbabilityTheory
