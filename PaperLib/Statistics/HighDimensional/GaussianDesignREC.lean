/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.RandomMatrix.GaussianNormMoments
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import PaperLib.Probability.Concentration.GaussianPeeling
import PaperLib.Probability.RandomMatrix.GordonAnisotropic
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Restricted Eigenvalue Conditions for Correlated Gaussian Design Matrices

Non-asymptotic Gaussian width bounds, anisotropic Gordon escape and Slepian upper-tail
concentration via continuous range peeling, quadratic design-seminorm lower bounds, and
high-probability restricted eigenvalue guarantees for `R * X` with `X ~ matrixNormalMeasure 0 1 V`.

## Main declarations

* `ProbabilityTheory.gaussianWidthSet_image_sqrt_l1_le`
* `ProbabilityTheory.measureReal_matrixNormal_norm_mul_lt_le`,
  `measureReal_matrixNormal_norm_mul_ge_sub_l1`,
  `measureReal_matrixNormal_norm_mul_ge_sub_l1_two_mul`
* `ProbabilityTheory.measureReal_matrixNormal_inv_mul_norm_mul_sq_ge_sub_l1`,
  `measureReal_matrixNormal_norm_mul_sq_ge_sub_l1`,
  `measureReal_matrixNormal_norm_mul_sq_ge_sub_l1_frobenius`,
  `measureReal_matrixNormal_norm_mul_sq_ge_sub_l1_frobenius_log`
* `ProbabilityTheory.measureReal_matrixNormal_norm_mul_gt_le`,
  `measureReal_matrixNormal_norm_mul_le_add_l1`,
  `measureReal_matrixNormal_norm_mul_le_add_l1_two_mul`,
  `measureReal_matrixNormal_norm_le_add_l1_two_mul`
* `ProbabilityTheory.measureReal_matrixNormal_hasRestrictedEigenvalue`,
  `measureReal_matrixNormal_hasRestrictedEigenvalue_frobenius`,
  `measureReal_matrixNormal_hasRestrictedEigenvalue_frobenius_log`
* `ProbabilityTheory.gaussianDesignREC_finTwo_witness`,
  `gaussianDesignREC_anisotropic_witness`, `gaussianDesignREC_frobenius_witness`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Matrix MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Private structural, algebraic, and peeling helpers -/

private lemma cfc_sqrt_transpose {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt V)ᵀ = CFC.sqrt V := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg V)).isHermitian.eq]

private lemma matrixNormalMeasure_eq_map_mul_sqrt {n p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) :
    matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V =
      (stdGaussianMatrix n p).map (fun W ↦ W * CFC.sqrt V) := by
  have hsq : (CFC.sqrt V)ᵀ * CFC.sqrt V = V := by
    simpa [cfc_sqrt_transpose V] using hV.sqrt_mul_transpose_sqrt
  rw [show (fun W : Matrix (Fin n) (Fin p) ℝ ↦ W * CFC.sqrt V) =
      fun W ↦ (1 : Matrix (Fin n) (Fin n) ℝ) * W * CFC.sqrt V + 0 from funext fun _ ↦ by simp,
    stdGaussianMatrix_def, map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one
      Matrix.PosSemidef.one 1 (CFC.sqrt V) 0]
  simp [hsq]

private lemma mul_toEuclideanLin_eq {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma continuous_mul_toEuclideanLin_norm {m n p : ℕ}
    (R : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ) :
    Continuous fun X : Matrix (Fin n) (Fin p) ℝ ↦
      ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ := by
  have heq : (fun X : Matrix (Fin n) (Fin p) ℝ ↦
      ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖) = fun X ↦ ‖WithLp.toLp 2 fun i : Fin m ↦
      ∑ j : Fin p, (∑ k : Fin n, R i k * X k j) * θ j‖ := by
    funext X; apply congrArg norm; ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [heq]; fun_prop

private lemma measurableSet_exists_of_isClosed {n p : ℕ}
    {P : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ → Prop}
    (hP : ∀ θ, IsClosed {X | ¬P θ X}) :
    MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ | ∃ θ : Fin p → ℝ, P θ X} := by
  convert (isClosed_iInter hP).isOpen_compl.measurableSet using 1; ext X; simp

private lemma measurableSet_exists_norm_mul_lt {m n p : ℕ}
    (R : Matrix (Fin m) (Fin n) ℝ) (f : (Fin p → ℝ) → ℝ) :
    MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ |
      ∃ θ : Fin p → ℝ, ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ < f θ} :=
  measurableSet_exists_of_isClosed fun θ ↦ by
    convert (isClosed_Ici (a := f θ)).preimage (continuous_mul_toEuclideanLin_norm R θ) using 1
    ext X; simp [not_lt]

private lemma measurableSet_exists_lt_norm_mul {m n p : ℕ}
    (R : Matrix (Fin m) (Fin n) ℝ) (f : (Fin p → ℝ) → ℝ) :
    MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ |
      ∃ θ : Fin p → ℝ, f θ < ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖} :=
  measurableSet_exists_of_isClosed fun θ ↦ by
    convert (isClosed_Iic (a := f θ)).preimage (continuous_mul_toEuclideanLin_norm R θ) using 1
    ext X; simp [not_lt]

private lemma one_sub_le_measureReal_compl {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) {b : ℝ}
    (hle : μ.real s ≤ b) : 1 - b ≤ μ.real sᶜ := by
  rw [measureReal_compl hs, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith

private lemma le_two_mul_of_div_one_sub_exp {y : ℝ} (hy : Real.log 2 ≤ y) :
    Real.exp (-y) / (1 - Real.exp (-y)) ≤ 2 * Real.exp (-y) := by
  have hexp : Real.exp (-y) ≤ 1 / 2 := by
    simpa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      Real.exp_le_exp.mpr (neg_le_neg hy)
  have hinv : (1 - Real.exp (-y))⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le

private lemma log_two_mul_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ Real.log (2 * (p : ℝ)) := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  exact Real.log_nonneg (by linarith)

private lemma log_two_mul_le_two_mul_log {p : ℕ} (hp : 2 ≤ p) :
    Real.log (2 * (p : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2p]

private lemma spectralNorm_pos_of_ne_zero {m n : ℕ} {R : Matrix (Fin m) (Fin n) ℝ}
    (hR : R ≠ 0) : 0 < Matrix.spectralNorm R :=
  (Matrix.spectralNorm_nonneg R).lt_of_ne' (mt (Matrix.spectralNorm_eq_zero_iff R).mp hR)

private lemma spectralNorm_one {n : ℕ} (hn : 1 ≤ n) :
    Matrix.spectralNorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  refine le_antisymm ((Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_) ?_
  · have hx : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by ext i; simp
    rw [hx, one_mul]
  · simpa using Matrix.norm_toEuclideanLin_le_spectralNorm
      (1 : Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))

private lemma sqrt_two_mul_log_two_mul_pos {p : ℕ} (hp : 1 ≤ p) :
    0 < Real.sqrt (2 * Real.log (2 * p)) := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  exact Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos (by linarith)))

private def sqrtL1Slice {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  (fun θ : Fin p → ℝ ↦ (CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)) ''
    {θ : Fin p → ℝ | ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ = 1 ∧
      PaperLib.Matrix.vecL1Norm θ ≤ r}

private lemma sqrtL1Slice_subset_sphere {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (r : ℝ) :
    sqrtL1Slice V r ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
  rintro _ ⟨θ, ⟨hθ, _⟩, rfl⟩; simpa [Metric.mem_sphere] using hθ

private lemma rescale_sqrt_unit {m n p : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin p) ℝ) (A : Matrix (Fin p) (Fin p) ℝ) {θ : Fin p → ℝ}
    (hc : 0 < ‖A.toEuclideanLin (WithLp.toLp 2 θ)‖) :
    let c := ‖A.toEuclideanLin (WithLp.toLp 2 θ)‖; let v := c⁻¹ • θ
    ‖A.toEuclideanLin (WithLp.toLp 2 v)‖ = 1 ∧
      ‖(R * W).toEuclideanLin (A.toEuclideanLin (WithLp.toLp 2 v))‖ =
        c⁻¹ * ‖(R * (W * A)).toEuclideanLin (WithLp.toLp 2 θ)‖ ∧
      PaperLib.Matrix.vecL1Norm v = c⁻¹ * PaperLib.Matrix.vecL1Norm θ :=
  ⟨by rw [WithLp.toLp_smul, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne'],
   by rw [WithLp.toLp_smul, map_smul, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← mul_toEuclideanLin_eq, Matrix.mul_assoc],
   by rw [PaperLib.Matrix.vecL1Norm_smul, abs_of_nonneg (inv_nonneg.mpr hc.le)]⟩

private lemma norm_toEuclideanLin_mul_eq_zero_of_sqrt {m n p : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin p) ℝ) (A : Matrix (Fin p) (Fin p) ℝ) {θ : Fin p → ℝ}
    (hz : A.toEuclideanLin (WithLp.toLp 2 θ) = 0) :
    ‖(R * (W * A)).toEuclideanLin (WithLp.toLp 2 θ)‖ = 0 := by
  rw [mul_toEuclideanLin_eq, mul_toEuclideanLin_eq, hz, map_zero, map_zero, norm_zero]

private lemma exp_neg_sq_div_le {s a d : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (had : a ≤ d) :
    Real.exp (-d ^ 2 / (2 * s ^ 2)) ≤ Real.exp (-(a ^ 2 / (2 * s ^ 2))) := by
  apply Real.exp_le_exp.mpr; rw [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) (by positivity))

private lemma measureReal_matrixNormal_peel_sqrt {n p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {E : Set (Matrix (Fin n) (Fin p) ℝ)} (hE : MeasurableSet E)
    {f : {v : Fin p → ℝ // ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 v)‖ = 1} →
      Matrix (Fin n) (Fin p) ℝ → ℝ}
    {μ₀ c a : ℝ} (hμ₀ : 0 < μ₀) (hc : 0 < c) (ha : 0 < a)
    (hpre : (fun W : Matrix (Fin n) (Fin p) ℝ ↦ W * CFC.sqrt V) ⁻¹' E ⊆
      {W | ∃ v, 2 * (μ₀ + c * PaperLib.Matrix.vecL1Norm v.1) < f v W})
    (htail : ∀ r : ℝ, 0 ≤ r → (sqrtL1Slice V r).Nonempty →
      (stdGaussianMatrix n p).real {W | ∃ v, PaperLib.Matrix.vecL1Norm v.1 ≤ r ∧
        μ₀ + c * r < f v W} ≤
        Real.exp (-a * (μ₀ + c * r) ^ 2)) :
    (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real E ≤
      Real.exp (-4 * a * μ₀ ^ 2) / (1 - Real.exp (-4 * a * μ₀ ^ 2)) := by
  have hmap : (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real E =
      (stdGaussianMatrix n p).real ((fun W ↦ W * CFC.sqrt V) ⁻¹' E) := by
    have hm : Measurable (fun W : Matrix (Fin n) (Fin p) ℝ ↦ W * CFC.sqrt V) :=
      (continuous_id.matrix_mul continuous_const).measurable
    rw [matrixNormalMeasure_eq_map_mul_sqrt hV, measureReal_def, Measure.map_apply hm hE,
      measureReal_def]
  have hpeel := measureReal_peeling_affine_range_lt_le (P := stdGaussianMatrix n p)
    (f := f) (q := fun v ↦ PaperLib.Matrix.vecL1Norm v.1)
      (fun v ↦ PaperLib.Matrix.vecL1Norm_nonneg v.1)
    hμ₀ hc zero_le_one ha fun r hr ↦ by
      rw [one_mul]; by_cases hSr : (sqrtL1Slice V r).Nonempty
      · exact htail r hr hSr
      · rw [show {W : Matrix (Fin n) (Fin p) ℝ |
            ∃ v, PaperLib.Matrix.vecL1Norm v.1 ≤ r ∧ μ₀ + c * r < f v W} = ∅ by
          ext W; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
          exact fun v hv _ ↦ hSr ⟨_, v.1, ⟨v.2, hv⟩, rfl⟩,
          measureReal_empty]; positivity
  rw [one_mul] at hpeel; exact hmap.trans_le ((measureReal_mono hpre).trans hpeel)

private lemma hasRestrictedEigenvalue_of_quad_sub_l1 {n p : ℕ} {M : Matrix (Fin n) (Fin p) ℝ}
    {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hM : ∀ θ : Fin p →
      ℝ, c₁ * PaperLib.Matrix.vecL2NormSq θ - c₂ * PaperLib.Matrix.vecL1Norm θ ^ 2 ≤
      PaperLib.Matrix.designNormSq M θ)
    {S : Finset (Fin p)} {α κ : ℝ} (hκ : c₂ * (1 + α) ^ 2 * (S.card : ℝ) ≤ c₁ - κ) :
    PaperLib.Matrix.HasRestrictedEigenvalue M S α κ := fun Δ hΔ ↦ by
  have hsq := pow_le_pow_left₀ (PaperLib.Matrix.vecL1Norm_nonneg Δ)
    (PaperLib.Matrix.vecL1Norm_le_of_mem_compatibilityCone hΔ) 2
  have hl1 : PaperLib.Matrix.vecL1Norm Δ ^ 2 ≤
    (1 + α) ^ 2 * (S.card : ℝ) * PaperLib.Matrix.vecL2NormSq Δ := by
    nlinarith [PaperLib.Matrix.sq_vecL1NormOn_le_card_mul_vecL2NormSq S Δ,
      sq_nonneg (1 + α), mul_pow (1 + α) (PaperLib.Matrix.vecL1NormOn S Δ) 2]
  have hpen := mul_le_mul_of_nonneg_left hl1 hc₂
  have hlow := mul_le_mul_of_nonneg_right (by linarith : κ ≤ c₁ - c₂ * (1 + α) ^ 2 * (S.card : ℝ))
    (PaperLib.Matrix.vecL2NormSq_nonneg Δ)
  nlinarith [hM Δ, show c₂ * ((1 + α) ^ 2 * (S.card : ℝ) * PaperLib.Matrix.vecL2NormSq Δ) =
    c₂ * (1 + α) ^ 2 * (S.card : ℝ) * PaperLib.Matrix.vecL2NormSq Δ from by ring]

/-! ### 2. Gaussian width bound on the `V^{1/2}` image of an `ℓ₁`-bounded unit sphere -/

/-- **Gaussian width bound on the `V^{1/2}` image of an `ℓ₁`-bounded unit sphere:**
`gaussianWidthSet S ≤ r * (σmax * Real.sqrt (2 * Real.log (2 * p)))`. -/
theorem gaussianWidthSet_image_sqrt_l1_le {p : ℕ} (hp : 1 ≤ p)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef)
    {σmax r : ℝ} (hσ : 0 ≤ σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2) (hr : 0 ≤ r)
    (hSne : ((fun θ : Fin p → ℝ ↦ (CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)) ''
      {θ : Fin p → ℝ | ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ = 1 ∧
        PaperLib.Matrix.vecL1Norm θ ≤ r}).Nonempty) :
    gaussianWidthSet ((fun θ : Fin p → ℝ ↦ (CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)) ''
      {θ : Fin p → ℝ | ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ = 1 ∧
        PaperLib.Matrix.vecL1Norm θ ≤ r}) ≤ r * (σmax * Real.sqrt (2 * Real.log (2 * p))) := by
  let A := CFC.sqrt V; let S := sqrtL1Slice V r; let cσ : ℝ≥0 := ⟨σmax, hσ⟩
  let Z : Fin p → EuclideanSpace ℝ (Fin p) → ℝ := fun j g ↦ ⟪WithLp.toLp 2 (Aᵀ j), g⟫
  have hZ_norm (j : Fin p) : ‖WithLp.toLp 2 (Aᵀ j)‖ ≤ σmax := by
    have hsq : ‖WithLp.toLp 2 (Aᵀ j)‖ ^ 2 ≤ σmax ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum : ∑ i : Fin p, (WithLp.toLp 2 (Aᵀ j) i) ^ 2 = (A * Aᵀ) j j := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : Aᵀ j i = A j i := by rw [cfc_sqrt_transpose V]
        change Aᵀ j i ^ 2 = A j i * Aᵀ i j; rw [h1, Matrix.transpose_apply, sq]
      rw [hsum, hV.sqrt_mul_transpose_sqrt]; exact hdiag j
    have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hσ] at h
  have hZ_lip (j : Fin p) : LipschitzWith cσ (Z j) :=
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      calc |Z j g₁ - Z j g₂| = |⟪WithLp.toLp 2 (Aᵀ j), g₁ - g₂⟫| := by simp [Z, inner_sub_right]
        _ ≤ ‖WithLp.toLp 2 (Aᵀ j)‖ * ‖g₁ - g₂‖ := abs_real_inner_le_norm _ _
        _ ≤ σmax * ‖g₁ - g₂‖ := mul_le_mul_of_nonneg_right (hZ_norm j) (norm_nonneg _)
  have hZ_subG (j : Fin p) :
      HasSubgaussianMGF (Z j) (cσ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have hm : ∫ y, Z j y ∂stdGaussian (EuclideanSpace ℝ (Fin p)) = 0 := by
      simpa [Z, innerSL_apply_apply] using
        integral_strongDual_stdGaussian (innerSL ℝ (WithLp.toLp 2 (Aᵀ j)))
    simpa only [hm, sub_zero] using
      hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith (hZ_lip j)
  have huniv : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hinner_eq (g : EuclideanSpace ℝ (Fin p)) (θ : Fin p → ℝ) :
      ⟪g, A.toEuclideanLin (WithLp.toLp 2 θ)⟫ = ∑ j : Fin p, θ j * Z j g := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Z, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.transpose_apply,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpt (g : EuclideanSpace ℝ (Fin p)) :
      sSup ((fun u ↦ ⟪g, u⟫) '' S) ≤ r * Finset.univ.sup' huniv fun j ↦ |Z j g| := by
    refine csSup_le (hSne.image _) ?_; rintro _ ⟨_, ⟨θ, ⟨_, hθ_l1⟩, rfl⟩, rfl⟩
    dsimp only; change ⟪g, A.toEuclideanLin (WithLp.toLp 2 θ)⟫ ≤ _; rw [hinner_eq]
    have hsup_nn : 0 ≤ Finset.univ.sup' huniv fun j ↦ |Z j g| :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |Z j g|) (Finset.mem_univ ⟨0, hp⟩))
    calc ∑ j : Fin p, θ j * Z j g
        ≤ ∑ j : Fin p, |θ j * Z j g| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ ≤ ∑ j : Fin p, |θ j| * (Finset.univ.sup' huniv fun k ↦ |Z k g|) := Finset.sum_le_sum
          fun j _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.le_sup'
            (fun k ↦ |Z k g|) (Finset.mem_univ j)) (abs_nonneg _)
      _ = PaperLib.Matrix.vecL1Norm θ * Finset.univ.sup' huniv fun j ↦ |Z j g| := by
          rw [← Finset.sum_mul, PaperLib.Matrix.vecL1Norm_def]
      _ ≤ r * Finset.univ.sup' huniv fun j ↦ |Z j g| := mul_le_mul_of_nonneg_right hθ_l1 hsup_nn
  have hsqrt_eq : √(2 * ↑(cσ ^ 2) * Real.log (2 * ↑(Finset.univ : Finset (Fin p)).card)) =
      σmax * Real.sqrt (2 * Real.log (2 * p)) := by
    rw [show (↑(cσ ^ 2) : ℝ) = σmax ^ 2 by rw [NNReal.coe_pow]; rfl, Finset.card_univ,
      Fintype.card_fin, show 2 * σmax ^ 2 * Real.log (2 * p) =
        σmax ^ 2 * (2 * Real.log (2 * p)) by ring, Real.sqrt_mul (sq_nonneg σmax), Real.sqrt_sq hσ]
  calc gaussianWidthSet S
      = ∫ g, sSup ((fun u ↦ ⟪g, u⟫) '' S) ∂stdGaussian _ := gaussianWidthSet_def S
    _ ≤ ∫ g, r * Finset.univ.sup' huniv (fun j ↦ |Z j g|) ∂stdGaussian _ := integral_mono
        (integrable_sSup_inner_stdGaussian (Metric.isBounded_sphere.subset
          (sqrtL1Slice_subset_sphere V r)))
        ((integrable_sup'_abs_of_hasSubgaussianMGF huniv fun j _ ↦ hZ_subG j).const_mul r) hpt
    _ = r * ∫ g, Finset.univ.sup' huniv (fun j ↦ |Z j g|) ∂stdGaussian _ := integral_const_mul r _
    _ ≤ r * √(2 * ↑(cσ ^ 2) * Real.log (2 * ↑(Finset.univ : Finset (Fin p)).card)) :=
        mul_le_mul_of_nonneg_left (integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF huniv
          fun j _ ↦ hZ_subG j) hr
    _ = r * (σmax * Real.sqrt (2 * Real.log (2 * p))) := by rw [hsqrt_eq]

/-! ### 3. Anisotropic lower-bound concentration via range peeling -/

/-- **Anisotropic lower-bound deviation tail under matrix normal design:**
failure probability of `‖(R * X) θ‖ ≥ (μ_R / 4) * ‖V^{1/2} θ‖ - 6 * ‖R‖₂ * w_p * ‖θ‖₁`. -/
theorem measureReal_matrixNormal_norm_mul_lt_le {m n p : ℕ} (hp : 1 ≤ p)
    {R : Matrix (Fin m) (Fin n) ℝ} (hR : R ≠ 0) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2) :
    (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∃ θ : Fin p → ℝ,
      ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ <
        ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) / 4) *
          ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ -
          6 * Matrix.spectralNorm R * (σmax * Real.sqrt (2 * Real.log (2 * p))) *
            PaperLib.Matrix.vecL1Norm θ} ≤
      Real.exp (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        (8 * Matrix.spectralNorm R ^ 2))) / (1 - Real.exp
          (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
            (8 * Matrix.spectralNorm R ^ 2)))) := by
  let A := CFC.sqrt V
  let μR : ℝ := ∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _
  let wp : ℝ := σmax * Real.sqrt (2 * Real.log (2 * p))
  have hμR_pos : 0 < μR := integral_norm_toEuclideanLin_pos_of_ne_zero hR
  have hRnorm_pos : 0 < Matrix.spectralNorm R := spectralNorm_pos_of_ne_zero hR
  have hwp_pos : 0 < wp := mul_pos hσ (sqrt_two_mul_log_two_mul_pos hp)
  let U := {v : Fin p → ℝ // ‖A.toEuclideanLin (WithLp.toLp 2 v)‖ = 1}
  let f : U → Matrix (Fin n) (Fin p) ℝ → ℝ := fun v W ↦
    μR - ‖(R * W).toEuclideanLin (A.toEuclideanLin (WithLp.toLp 2 v.1))‖
  have hpre : (fun W : Matrix (Fin n) (Fin p) ℝ ↦ W * A) ⁻¹' {X | ∃ θ : Fin p → ℝ,
      ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ < (μR / 4) *
        ‖A.toEuclideanLin (WithLp.toLp 2 θ)‖ - 6 * Matrix.spectralNorm R * wp *
          PaperLib.Matrix.vecL1Norm θ} ⊆
      {W | ∃ v : U, 2 * ((3 / 8 : ℝ) * μR + 3 * Matrix.spectralNorm R * wp *
        PaperLib.Matrix.vecL1Norm v.1) < f v W} := by
    intro W ⟨θ, hθ⟩
    have hc : 0 < ‖A.toEuclideanLin (WithLp.toLp 2 θ)‖ := by
      by_contra! hle; have hz := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [hz, norm_zero, mul_zero] at hθ
      linarith [norm_toEuclideanLin_mul_eq_zero_of_sqrt R W A hz, mul_nonneg
        (by positivity : 0 ≤ 6 * Matrix.spectralNorm R * wp) (PaperLib.Matrix.vecL1Norm_nonneg θ)]
    obtain ⟨hv_norm, hmul_v, hl1_v⟩ := rescale_sqrt_unit R W A hc
    let c := ‖A.toEuclideanLin (WithLp.toLp 2 θ)‖; have hc_ne : c ≠ 0 := hc.ne'
    have hlt := mul_lt_mul_of_pos_left hθ (inv_pos.mpr hc)
    have hmul' : c⁻¹ * ((μR / 4) * c -
      6 * Matrix.spectralNorm R * wp * PaperLib.Matrix.vecL1Norm θ) =
        μR / 4 - 6 * Matrix.spectralNorm R * wp * (c⁻¹ * PaperLib.Matrix.vecL1Norm θ) := by
      field_simp [hc_ne]
    exact ⟨⟨c⁻¹ • θ, hv_norm⟩, by dsimp only [f]; rw [hmul_v, hl1_v]; linarith⟩
  have htail : ∀ r : ℝ, 0 ≤ r → (sqrtL1Slice V r).Nonempty →
      (stdGaussianMatrix n p).real {W | ∃ v : U, PaperLib.Matrix.vecL1Norm v.1 ≤ r ∧
          (3 / 8 : ℝ) * μR + 3 * Matrix.spectralNorm R * wp * r < f v W} ≤
        Real.exp (-(2 / (9 * Matrix.spectralNorm R ^ 2)) *
          ((3 / 8 : ℝ) * μR + 3 * Matrix.spectralNorm R * wp * r) ^ 2) := by
    intro r hr hSr
    have h1 : Matrix.spectralNorm R * gaussianWidthSet (sqrtL1Slice V r) ≤
        Matrix.spectralNorm R * wp * r := (mul_le_mul_of_nonneg_left
      (gaussianWidthSet_image_sqrt_l1_le hp hV hσ.le hdiag hr hSr) hRnorm_pos.le).trans_eq (by ring)
    have hgt := anisotropic_gordon_escape_tail (N := p)
      (t := μR - ((3 / 8 : ℝ) * μR + 3 * Matrix.spectralNorm R * wp * r)) hR hSr
      (sqrtL1Slice_subset_sphere V r)
      (by linarith [mul_nonneg (mul_nonneg hRnorm_pos.le hwp_pos.le) hr])
    have hevent : {W : Matrix (Fin n) (Fin p) ℝ | ∃ v : U, PaperLib.Matrix.vecL1Norm v.1 ≤ r ∧
          (3 / 8 : ℝ) * μR + 3 * Matrix.spectralNorm R * wp * r < f v W} ⊆
        {W | ∃ u ∈ sqrtL1Slice V r, ‖(R * W).toEuclideanLin u‖ ≤
          μR - ((3 / 8 : ℝ) * μR + 3 * Matrix.spectralNorm R * wp * r)} := by
      rintro W ⟨v, hqv, hfv⟩; exact ⟨_, ⟨v.1, ⟨v.2, hqv⟩, rfl⟩, by dsimp only [f] at hfv; linarith⟩
    have heq : ((2 / 3 : ℝ) * ((3 / 8 : ℝ) * μR + 3 * Matrix.spectralNorm R * wp * r)) ^ 2 /
          (2 * Matrix.spectralNorm R ^ 2) = 2 / (9 * Matrix.spectralNorm R ^ 2) *
        ((3 / 8 : ℝ) * μR + 3 * Matrix.spectralNorm R * wp * r) ^ 2 := by
      field_simp [hRnorm_pos.ne']; ring
    refine (measureReal_mono hevent).trans (hgt.trans ?_); rw [neg_mul, ← heq]
    exact exp_neg_sq_div_le hRnorm_pos (by positivity)
      (by linarith [mul_nonneg (mul_nonneg hRnorm_pos.le hwp_pos.le) hr])
  have h4 : -4 * (2 / (9 * Matrix.spectralNorm R ^ 2)) * ((3 / 8 : ℝ) * μR) ^ 2 =
      -(μR ^ 2 / (8 * Matrix.spectralNorm R ^ 2)) := by field_simp [hRnorm_pos.ne']; ring
  have hres := measureReal_matrixNormal_peel_sqrt hV (measurableSet_exists_norm_mul_lt R _)
    (by positivity) (by positivity) (by positivity) hpre htail
  rwa [h4] at hres

/-- **Anisotropic lower-bound deviation event (high-probability form):**
`(μ_R / 4) * ‖V^{1/2} θ‖ - 6 * ‖R‖₂ * w_p * ‖θ‖₁ ≤ ‖(R * X) θ‖` uniformly over `θ`. -/
theorem measureReal_matrixNormal_norm_mul_ge_sub_l1 {m n p : ℕ} (hp : 1 ≤ p)
    {R : Matrix (Fin m) (Fin n) ℝ} (hR : R ≠ 0) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2) :
    1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        (8 * Matrix.spectralNorm R ^ 2))) / (1 - Real.exp
          (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
            (8 * Matrix.spectralNorm R ^ 2)))) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) / 4) *
          ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ -
          6 * Matrix.spectralNorm R * (σmax * Real.sqrt (2 * Real.log (2 * p))) *
            PaperLib.Matrix.vecL1Norm θ ≤ ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖} := by
  have h1 := one_sub_le_measureReal_compl (measurableSet_exists_norm_mul_lt R _)
    (measureReal_matrixNormal_norm_mul_lt_le hp hR hV hσ hdiag)
  convert h1 using 2; ext X; simp [not_exists, not_lt]

/-- **Simplified `1 - 2 * exp (-μ_R^2 / (8 * ‖R‖₂^2))` lower-bound deviation event** when
`Real.log 2 ≤ μ_R^2 / (8 * ‖R‖₂^2)`. -/
theorem measureReal_matrixNormal_norm_mul_ge_sub_l1_two_mul {m n p : ℕ} (hp : 1 ≤ p)
    {R : Matrix (Fin m) (Fin n) ℝ} (hR : R ≠ 0) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2)
    (hlog : Real.log 2 ≤ (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
      (8 * Matrix.spectralNorm R ^ 2)) :
    1 - 2 * Real.exp
        (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
          (8 * Matrix.spectralNorm R ^ 2))) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) / 4) *
          ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ -
          6 * Matrix.spectralNorm R * (σmax * Real.sqrt (2 * Real.log (2 * p))) *
            PaperLib.Matrix.vecL1Norm θ ≤ ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖} := by
  have h1 := measureReal_matrixNormal_norm_mul_ge_sub_l1 hp hR hV hσ hdiag
  linarith [le_two_mul_of_div_one_sub_exp hlog]

/-! ### 4. Quadratic `designNormSq` and Frobenius lower bounds -/

/-- **Quadratic anisotropic lower bound (rectangular `R`):**
`(1 / 32) * (μ_R^2 / n) * ‖V^{1/2} θ‖^2 - 72 * ‖R‖₂^2 * σmax^2 * (log (2p) / n) * ‖θ‖₁^2
≤ n⁻¹ * ‖(R * X) θ‖^2`. -/
theorem measureReal_matrixNormal_inv_mul_norm_mul_sq_ge_sub_l1 {m n p : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) {R : Matrix (Fin m) (Fin n) ℝ} (hR : R ≠ 0)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax)
    (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2) :
    1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        (8 * Matrix.spectralNorm R ^ 2))) / (1 - Real.exp
          (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
            (8 * Matrix.spectralNorm R ^ 2)))) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        (1 / 32 : ℝ) *
            ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 / n) *
            ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ ^ 2 -
          72 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (Real.log (2 * p) / n) *
            PaperLib.Matrix.vecL1Norm θ ^ 2 ≤
          (n : ℝ)⁻¹ * ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ ^ 2} := by
  refine (measureReal_matrixNormal_norm_mul_ge_sub_l1 hp hR hV hσ hdiag).trans
    (measureReal_mono fun X hX θ ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a := (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) / 4 *
    ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖
  let b := 6 * Matrix.spectralNorm R * (σmax * Real.sqrt (2 * Real.log (2 * p))) *
    PaperLib.Matrix.vecL1Norm θ
  have ha : 0 ≤ a := mul_nonneg (div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (by norm_num)) (norm_nonneg _)
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (Matrix.spectralNorm_nonneg R)) (mul_nonneg hσ.le (Real.sqrt_nonneg _)))
    (PaperLib.Matrix.vecL1Norm_nonneg θ)
  have hsq : a ^ 2 / 2 - b ^ 2 ≤ ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ ^ 2 := by
    have h1 : a ≤ ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ + b := by
      dsimp only [a, b]; linarith [hX θ]
    have h2 : a ^ 2 ≤ (‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ + b) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ - b)]
  have hsqrt_sq : (Real.sqrt (2 * Real.log (2 * (p : ℝ)))) ^ 2 = 2 * Real.log (2 * p) :=
    Real.sq_sqrt (mul_nonneg zero_le_two (log_two_mul_nonneg hp))
  have hlhs : (1 / 32 : ℝ) * ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖
      ∂stdGaussian _) ^ 2 / n) * ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ ^ 2 -
      72 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (Real.log (2 * p) / n) *
        PaperLib.Matrix.vecL1Norm θ ^ 2 =
      (a ^ 2 / 2 - b ^ 2) / n := by
    dsimp only [a, b]; rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsqrt_sq]; ring
  rw [hlhs, ← div_eq_inv_mul]; exact div_le_div_of_nonneg_right hsq hn_pos.le

/-- **Quadratic `designNormSq` and singular-value lower bound (square `R`):**
`(1 / 32) * (μ_R^2 / n) * σ_min(V^{1/2})^2 * ‖θ‖₂^2 -
72 * ‖R‖₂^2 * σmax^2 * (log (2p) / n) * ‖θ‖₁^2 ≤ PaperLib.Matrix.designNormSq (R * X) θ`. -/
theorem measureReal_matrixNormal_norm_mul_sq_ge_sub_l1 {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ≠ 0) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2) :
    1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        (8 * Matrix.spectralNorm R ^ 2))) / (1 - Real.exp
          (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
            (8 * Matrix.spectralNorm R ^ 2)))) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        (1 / 32 : ℝ) *
            ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 / n) *
            (CFC.sqrt V).singularValue (p - 1) ^ 2 * PaperLib.Matrix.vecL2NormSq θ -
          72 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (Real.log (2 * p) / n) *
            PaperLib.Matrix.vecL1Norm θ ^ 2 ≤ PaperLib.Matrix.designNormSq (R * X) θ} := by
  refine (measureReal_matrixNormal_inv_mul_norm_mul_sq_ge_sub_l1 hn hp hR hV hσ hdiag).trans
    (measureReal_mono fun X hX θ ↦ ?_)
  have hsv : (CFC.sqrt V).singularValue (p - 1) ^ 2 * PaperLib.Matrix.vecL2NormSq θ ≤
      ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (norm_nonneg _))
      (Matrix.singularValue_min_mul_norm_le_norm_apply hp (CFC.sqrt V) (WithLp.toLp 2 θ)) 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq] at hsq
    simpa only [PaperLib.Matrix.vecL2NormSq_def, WithLp.ofLp_toLp] using hsq
  have h1 := mul_le_mul_of_nonneg_left hsv (by positivity : 0 ≤ (1 / 32 : ℝ) *
    ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 / n))
  have hdn : PaperLib.Matrix.designNormSq (R * X) θ =
      (n : ℝ)⁻¹ * ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ ^ 2 := by
    rw [PaperLib.Matrix.designNormSq_def, Fintype.card_fin, one_div, EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.toLpLin_apply]
  linarith [hX θ]

/-- **Explicit Frobenius quadratic `designNormSq` lower bound:**
when `2 * ‖R‖₂ ^ 2 ≤ ‖R‖_F ^ 2` and `16 * log 2 * ‖R‖₂ ^ 2 ≤ ‖R‖_F ^ 2`, probability is at least
`1 - 2 * exp (-‖R‖_F ^ 2 / (16 * ‖R‖₂ ^ 2))`. -/
theorem measureReal_matrixNormal_norm_mul_sq_ge_sub_l1_frobenius {n p : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ≠ 0)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax)
    (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2)
    (hfrob : 2 * Matrix.spectralNorm R ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2)
    (hlog : 16 * Real.log 2 * Matrix.spectralNorm R ^ 2 ≤
      ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) :
    1 - 2 * Real.exp (-(∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2)) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        (1 / 64 : ℝ) * ((∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / n) *
            (CFC.sqrt V).singularValue (p - 1) ^ 2 * PaperLib.Matrix.vecL2NormSq θ -
          72 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (Real.log (2 * p) / n) *
            PaperLib.Matrix.vecL1Norm θ ^ 2 ≤ PaperLib.Matrix.designNormSq (R * X) θ} := by
  have hRnorm_pos : 0 < Matrix.spectralNorm R := spectralNorm_pos_of_ne_zero hR
  have hF_nn : 0 ≤ ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hμ_sq_ge : (∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / 2 ≤
      (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 := by
    have h2 := (Real.sqrt_le_sqrt (by linarith : (∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / 2 ≤
      (∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) - Matrix.spectralNorm R ^ 2)).trans
      (sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin R)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt (div_nonneg hF_nn zero_le_two)] at hsq
  have hdiv_ge : (∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2) ≤
      (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        (8 * Matrix.spectralNorm R ^ 2) := by
    rw [show (16 * Matrix.spectralNorm R ^ 2 : ℝ) = 2 * (8 * Matrix.spectralNorm R ^ 2) by ring,
      ← div_div]; exact div_le_div_of_nonneg_right hμ_sq_ge (by positivity)
  have hlog' : Real.log 2 ≤ (∫ g : EuclideanSpace ℝ (Fin n),
      ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 / (8 * Matrix.spectralNorm R ^ 2) :=
    ((le_div_iff₀ (by positivity : 0 < 16 * Matrix.spectralNorm R ^ 2)).mpr
      (by linarith)).trans hdiv_ge
  have hexp_le : 1 - 2 * Real.exp (-(∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) /
      (16 * Matrix.spectralNorm R ^ 2)) ≤ 1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin n),
        ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 / (8 * Matrix.spectralNorm R ^ 2))) /
        (1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
          (8 * Matrix.spectralNorm R ^ 2)))) := by
    have h1 : 2 * Real.exp (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖
        ∂stdGaussian _) ^ 2 / (8 * Matrix.spectralNorm R ^ 2))) ≤ 2 * Real.exp
        (-(∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2)) := by
      gcongr; rw [neg_div]; exact neg_le_neg hdiv_ge
    linarith [le_two_mul_of_div_one_sub_exp hlog']
  refine hexp_le.trans ((measureReal_matrixNormal_norm_mul_sq_ge_sub_l1 hn hp hR hV hσ
    hdiag).trans (measureReal_mono fun X hX θ ↦ le_trans ?_ (hX θ)))
  have hdiv : ((∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / n) / 2 ≤
      (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 / n := by
    rw [div_right_comm]; exact div_le_div_of_nonneg_right hμ_sq_ge (Nat.cast_nonneg n)
  have hnn : 0 ≤ (CFC.sqrt V).singularValue (p - 1) ^ 2 * PaperLib.Matrix.vecL2NormSq θ :=
    mul_nonneg (sq_nonneg _) (PaperLib.Matrix.vecL2NormSq_nonneg θ)
  linarith [mul_le_mul_of_nonneg_right (by linarith :
    (1 / 64 : ℝ) * ((∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / n) ≤ (1 / 32 : ℝ) *
      ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 / n)) hnn]

/-- **Explicit Frobenius quadratic `designNormSq` lower bound (`log p` form for `2 ≤ p`):**
replacing `72 * ... * (log (2p) / n)` by `144 * ... * (log p / n)`. -/
theorem measureReal_matrixNormal_norm_mul_sq_ge_sub_l1_frobenius_log {n p : ℕ}
    (hn : 1 ≤ n) (hp : 2 ≤ p) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ≠ 0)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax)
    (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2)
    (hfrob : 2 * Matrix.spectralNorm R ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2)
    (hlog : 16 * Real.log 2 * Matrix.spectralNorm R ^ 2 ≤
      ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) :
    1 - 2 * Real.exp (-(∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2)) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        (1 / 64 : ℝ) * ((∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / n) *
            (CFC.sqrt V).singularValue (p - 1) ^ 2 * PaperLib.Matrix.vecL2NormSq θ -
          144 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (Real.log p / n) *
            PaperLib.Matrix.vecL1Norm θ ^ 2 ≤ PaperLib.Matrix.designNormSq (R * X) θ} := by
  refine (measureReal_matrixNormal_norm_mul_sq_ge_sub_l1_frobenius hn (by omega) hR hV hσ hdiag
    hfrob hlog).trans (measureReal_mono fun X hX θ ↦ le_trans ?_ (hX θ))
  have hlogp : Real.log (2 * (p : ℝ)) / n ≤ 2 * (Real.log (p : ℝ) / n) := by
    rw [show 2 * (Real.log (p : ℝ) / n) = (2 * Real.log (p : ℝ)) / n by ring]
    exact div_le_div_of_nonneg_right (log_two_mul_le_two_mul_log hp) (Nat.cast_nonneg n)
  linarith [mul_le_mul_of_nonneg_left hlogp
    (by positivity : 0 ≤
      72 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * PaperLib.Matrix.vecL1Norm θ ^ 2)]

/-! ### 5. Anisotropic Slepian upper-bound concentration -/

/-- **Anisotropic Slepian upper-bound deviation tail under matrix normal design:**
failure probability of `‖(R * X) θ‖ ≤ 4 * μ_R * ‖V^{1/2} θ‖ + 4 * ‖R‖₂ * w_p * ‖θ‖₁`. -/
theorem measureReal_matrixNormal_norm_mul_gt_le {m n p : ℕ} (hp : 1 ≤ p)
    {R : Matrix (Fin m) (Fin n) ℝ} (hR : R ≠ 0) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2) :
    (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∃ θ : Fin p → ℝ,
      4 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) *
          ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ +
        4 * Matrix.spectralNorm R * (σmax * Real.sqrt (2 * Real.log (2 * p))) *
          PaperLib.Matrix.vecL1Norm θ < ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖} ≤
      Real.exp (-(2 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        Matrix.spectralNorm R ^ 2)) / (1 - Real.exp
          (-(2 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
            Matrix.spectralNorm R ^ 2))) := by
  let A := CFC.sqrt V
  let μR : ℝ := ∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _
  let wp : ℝ := σmax * Real.sqrt (2 * Real.log (2 * p))
  have hμR_pos : 0 < μR := integral_norm_toEuclideanLin_pos_of_ne_zero hR
  have hRnorm_pos : 0 < Matrix.spectralNorm R := spectralNorm_pos_of_ne_zero hR
  have hwp_pos : 0 < wp := mul_pos hσ (sqrt_two_mul_log_two_mul_pos hp)
  let U := {v : Fin p → ℝ // ‖A.toEuclideanLin (WithLp.toLp 2 v)‖ = 1}
  let f : U → Matrix (Fin n) (Fin p) ℝ → ℝ := fun v W ↦
    ‖(R * W).toEuclideanLin (A.toEuclideanLin (WithLp.toLp 2 v.1))‖
  have hpre : (fun W : Matrix (Fin n) (Fin p) ℝ ↦ W * A) ⁻¹' {X | ∃ θ : Fin p → ℝ,
      4 * μR * ‖A.toEuclideanLin (WithLp.toLp 2 θ)‖ + 4 * Matrix.spectralNorm R * wp *
        PaperLib.Matrix.vecL1Norm θ < ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖} ⊆
      {W | ∃ v : U, 2 * (2 * μR + 2 * Matrix.spectralNorm R * wp * PaperLib.Matrix.vecL1Norm v.1) <
        f v W} := by
    intro W ⟨θ, hθ⟩
    have hc : 0 < ‖A.toEuclideanLin (WithLp.toLp 2 θ)‖ := by
      by_contra! hle; have hz := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [hz, norm_zero, mul_zero] at hθ
      linarith [norm_toEuclideanLin_mul_eq_zero_of_sqrt R W A hz, mul_nonneg
        (by positivity : 0 ≤ 4 * Matrix.spectralNorm R * wp) (PaperLib.Matrix.vecL1Norm_nonneg θ)]
    obtain ⟨hv_norm, hmul_v, hl1_v⟩ := rescale_sqrt_unit R W A hc
    let c := ‖A.toEuclideanLin (WithLp.toLp 2 θ)‖; have hc_ne : c ≠ 0 := hc.ne'
    have hlt := mul_lt_mul_of_pos_left hθ (inv_pos.mpr hc)
    have hmul' : c⁻¹ * (4 * μR * c + 4 * Matrix.spectralNorm R * wp * PaperLib.Matrix.vecL1Norm θ) =
        4 * μR + 4 * Matrix.spectralNorm R * wp * (c⁻¹ * PaperLib.Matrix.vecL1Norm θ) := by
      field_simp [hc_ne]
    exact ⟨⟨c⁻¹ • θ, hv_norm⟩, by dsimp only [f]; rw [hmul_v, hl1_v]; linarith⟩
  have htail : ∀ r : ℝ, 0 ≤ r → (sqrtL1Slice V r).Nonempty →
      (stdGaussianMatrix n p).real {W | ∃ v : U, PaperLib.Matrix.vecL1Norm v.1 ≤ r ∧
          2 * μR + 2 * Matrix.spectralNorm R * wp * r < f v W} ≤
        Real.exp (-(1 / (8 * Matrix.spectralNorm R ^ 2)) *
          (2 * μR + 2 * Matrix.spectralNorm R * wp * r) ^ 2) := by
    intro r hr hSr
    have hSr_sph := sqrtL1Slice_subset_sphere V r
    have h1 : Matrix.spectralNorm R * gaussianWidthSet (sqrtL1Slice V r) ≤
        Matrix.spectralNorm R * wp * r := (mul_le_mul_of_nonneg_left
      (gaussianWidthSet_image_sqrt_l1_le hp hV hσ.le hdiag hr hSr) hRnorm_pos.le).trans_eq (by ring)
    have hgt := anisotropic_slepian_norm_upper_tail (N := p)
      (t := 2 * μR + 2 * Matrix.spectralNorm R * wp * r) hR hSr hSr_sph
      (by linarith [mul_nonneg (mul_nonneg hRnorm_pos.le hwp_pos.le) hr])
    have hevent : {W : Matrix (Fin n) (Fin p) ℝ | ∃ v : U, PaperLib.Matrix.vecL1Norm v.1 ≤ r ∧
          2 * μR + 2 * Matrix.spectralNorm R * wp * r < f v W} ⊆
        {W | 2 * μR + 2 * Matrix.spectralNorm R * wp * r ≤
          sSup ((fun u ↦ ‖(R * W).toEuclideanLin u‖) '' sqrtL1Slice V r)} := by
      rintro W ⟨v, hqv, hfv⟩
      have hbdd : BddAbove ((fun u ↦ ‖(R * W).toEuclideanLin u‖) '' sqrtL1Slice V r) := by
        refine ⟨Matrix.spectralNorm (R * W), ?_⟩; rintro _ ⟨u, hu, rfl⟩
        have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hSr_sph hu
        simpa [hu1] using Matrix.norm_toEuclideanLin_le_spectralNorm (R * W) u
      exact hfv.le.trans (le_csSup hbdd ⟨_, ⟨v.1, ⟨v.2, hqv⟩, rfl⟩, rfl⟩)
    have heq : ((1 / 2 : ℝ) * (2 * μR + 2 * Matrix.spectralNorm R * wp * r)) ^ 2 /
          (2 * Matrix.spectralNorm R ^ 2) = 1 / (8 * Matrix.spectralNorm R ^ 2) *
        (2 * μR + 2 * Matrix.spectralNorm R * wp * r) ^ 2 := by
      field_simp [hRnorm_pos.ne']; ring
    refine (measureReal_mono hevent).trans (hgt.trans ?_); rw [neg_mul, ← heq]
    exact exp_neg_sq_div_le hRnorm_pos (by positivity)
      (by linarith [mul_nonneg (mul_nonneg hRnorm_pos.le hwp_pos.le) hr])
  have h4 : -4 * (1 / (8 * Matrix.spectralNorm R ^ 2)) * (2 * μR) ^ 2 =
      -(2 * μR ^ 2 / Matrix.spectralNorm R ^ 2) := by field_simp [hRnorm_pos.ne']; ring
  have hres := measureReal_matrixNormal_peel_sqrt hV (measurableSet_exists_lt_norm_mul R _)
    (by positivity) (by positivity) (by positivity) hpre htail
  rwa [h4] at hres

/-- **Anisotropic Slepian upper-bound deviation event (high-probability form):**
`‖(R * X) θ‖ ≤ 4 * μ_R * ‖V^{1/2} θ‖ + 4 * ‖R‖₂ * w_p * ‖θ‖₁` uniformly over `θ`. -/
theorem measureReal_matrixNormal_norm_mul_le_add_l1 {m n p : ℕ} (hp : 1 ≤ p)
    {R : Matrix (Fin m) (Fin n) ℝ} (hR : R ≠ 0) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2) :
    1 - Real.exp (-(2 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        Matrix.spectralNorm R ^ 2)) / (1 - Real.exp
          (-(2 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
            Matrix.spectralNorm R ^ 2))) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ ≤
          4 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) *
            ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ +
            4 * Matrix.spectralNorm R * (σmax * Real.sqrt (2 * Real.log (2 * p))) *
              PaperLib.Matrix.vecL1Norm θ} := by
  have h1 := one_sub_le_measureReal_compl (measurableSet_exists_lt_norm_mul R _)
    (measureReal_matrixNormal_norm_mul_gt_le hp hR hV hσ hdiag)
  convert h1 using 2; ext X; simp [not_exists, not_lt]

/-- **Simplified `1 - 2 * exp (-2 * μ_R^2 / ‖R‖₂^2)` Slepian upper-bound event** when
`Real.log 2 ≤ 2 * μ_R^2 / ‖R‖₂^2`. -/
theorem measureReal_matrixNormal_norm_mul_le_add_l1_two_mul {m n p : ℕ} (hp : 1 ≤ p)
    {R : Matrix (Fin m) (Fin n) ℝ} (hR : R ≠ 0) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2)
    (hlog : Real.log 2 ≤
      2 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        Matrix.spectralNorm R ^ 2) :
    1 - 2 * Real.exp
        (-(2 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
          Matrix.spectralNorm R ^ 2)) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        ‖(R * X).toEuclideanLin (WithLp.toLp 2 θ)‖ ≤
          4 * (∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) *
            ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ +
            4 * Matrix.spectralNorm R * (σmax * Real.sqrt (2 * Real.log (2 * p))) *
              PaperLib.Matrix.vecL1Norm θ} := by
  have h1 := measureReal_matrixNormal_norm_mul_le_add_l1 hp hR hV hσ hdiag
  linarith [le_two_mul_of_div_one_sub_exp hlog]

/-- **Isotropic `R = 1` Slepian upper-bound specialization:** for `2 ≤ n`, `1 ≤ p`,
`‖X θ‖ ≤ 4 * √n * ‖V^{1/2} θ‖ + 4 * w_p * ‖θ‖₁` with probability `≥ 1 - 2 * exp (-2 * (n - 1))`. -/
theorem measureReal_matrixNormal_norm_le_add_l1_two_mul {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef)
    {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2) :
    1 - 2 * Real.exp (-2 * ((n : ℝ) - 1)) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real {X | ∀ θ : Fin p → ℝ,
        ‖X.toEuclideanLin (WithLp.toLp 2 θ)‖ ≤
          4 * Real.sqrt n * ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ +
            4 * (σmax * Real.sqrt (2 * Real.log (2 * p))) * PaperLib.Matrix.vecL1Norm θ} := by
  have h1_ne : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨0, by omega⟩; simp at h
  have hspec := spectralNorm_one (n := n) (by omega)
  have hfrob : ∑ i : Fin n, ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i k ^ 2 = (n : ℝ) := by
    simp [Matrix.one_apply]
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hμ_ge : ((n : ℝ) - 1) ≤ (∫ g : EuclideanSpace ℝ (Fin n),
      ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin g‖ ∂stdGaussian _) ^ 2 := by
    have h1 := sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin
      (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [hfrob, hspec, one_pow] at h1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2; rwa [Real.sq_sqrt (by linarith)] at hsq
  have hμ_le : (∫ g : EuclideanSpace ℝ (Fin n),
      ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin g‖ ∂stdGaussian _) ≤ Real.sqrt n := by
    have h1 := integral_norm_toEuclideanLin_le_sqrt_frobenius_sq (1 : Matrix (Fin n) (Fin n) ℝ)
    rwa [hfrob] at h1
  have hlog : Real.log 2 ≤ 2 * (∫ g : EuclideanSpace ℝ (Fin n),
      ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
      Matrix.spectralNorm (1 : Matrix (Fin n) (Fin n) ℝ) ^ 2 := by
    rw [hspec, one_pow, div_one]; linarith [Real.log_two_lt_d9]
  have hexp_mul : 1 - 2 * Real.exp (-2 * ((n : ℝ) - 1)) ≤ 1 - 2 * Real.exp (-(2 *
      (∫ g : EuclideanSpace ℝ (Fin n), ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin g‖
        ∂stdGaussian _) ^ 2 / Matrix.spectralNorm (1 : Matrix (Fin n) (Fin n) ℝ) ^ 2)) := by
    gcongr; rw [hspec, one_pow, div_one]; linarith
  refine hexp_mul.trans ((measureReal_matrixNormal_norm_mul_le_add_l1_two_mul hp h1_ne hV hσ
    hdiag hlog).trans (measureReal_mono fun X hX θ ↦ ?_))
  have hθ := hX θ; rw [Matrix.one_mul, hspec, mul_one] at hθ; exact hθ.trans (by gcongr)

/-! ### 6. Restricted eigenvalue corollaries -/

/-- **High-probability restricted eigenvalue condition for correlated Gaussian designs:**
`PaperLib.Matrix.HasRestrictedEigenvalue (R * X) S α κ` whenever
`72 * ‖R‖₂^2 * σmax^2 * (1 + α)^2 * |S| * (log (2p) / n)
≤ (1 / 32) * (μ_R^2 / n) * σ_min(V^{1/2})^2 - κ`. -/
theorem measureReal_matrixNormal_hasRestrictedEigenvalue {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ≠ 0) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax) (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2)
    (S : Finset (Fin p)) (α κ : ℝ)
    (hκ : 72 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (1 + α) ^ 2 * (S.card : ℝ) *
        (Real.log (2 * p) / n) ≤
      (1 / 32 : ℝ) *
        ((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 / n) *
        (CFC.sqrt V).singularValue (p - 1) ^ 2 - κ) :
    1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        (8 * Matrix.spectralNorm R ^ 2))) / (1 - Real.exp
          (-((∫ g : EuclideanSpace ℝ (Fin n), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
            (8 * Matrix.spectralNorm R ^ 2)))) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real
        {X | PaperLib.Matrix.HasRestrictedEigenvalue (R * X) S α κ} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (measureReal_matrixNormal_norm_mul_sq_ge_sub_l1 hn hp hR hV hσ hdiag).trans
    (measureReal_mono fun _ hX ↦ hasRestrictedEigenvalue_of_quad_sub_l1
      (mul_nonneg (by positivity) (div_nonneg (log_two_mul_nonneg hp) hn_pos.le)) hX
      (by linarith))

/-- **Explicit Frobenius restricted eigenvalue bound** with
`1 - 2 * exp (-‖R‖_F^2 / (16 * ‖R‖₂^2))`. -/
theorem measureReal_matrixNormal_hasRestrictedEigenvalue_frobenius {n p : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ≠ 0)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax)
    (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2)
    (hfrob : 2 * Matrix.spectralNorm R ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2)
    (hlog : 16 * Real.log 2 * Matrix.spectralNorm R ^ 2 ≤
      ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2)
    (S : Finset (Fin p)) (α κ : ℝ)
    (hκ : 72 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (1 + α) ^ 2 * (S.card : ℝ) *
        (Real.log (2 * p) / n) ≤
      (1 / 64 : ℝ) * ((∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / n) *
        (CFC.sqrt V).singularValue (p - 1) ^ 2 - κ) :
    1 - 2 * Real.exp (-(∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2)) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real
        {X | PaperLib.Matrix.HasRestrictedEigenvalue (R * X) S α κ} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (measureReal_matrixNormal_norm_mul_sq_ge_sub_l1_frobenius hn hp hR hV hσ hdiag hfrob hlog
    ).trans (measureReal_mono fun _ hX ↦ hasRestrictedEigenvalue_of_quad_sub_l1
      (mul_nonneg (by positivity) (div_nonneg (log_two_mul_nonneg hp) hn_pos.le)) hX
      (by linarith))

/-- **Explicit Frobenius restricted eigenvalue bound (`log p` form for `2 ≤ p`):**
replacing `72 * ... * (log (2p) / n)` by `144 * ... * (log p / n)`. -/
theorem measureReal_matrixNormal_hasRestrictedEigenvalue_frobenius_log {n p : ℕ}
    (hn : 1 ≤ n) (hp : 2 ≤ p) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ≠ 0)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef) {σmax : ℝ} (hσ : 0 < σmax)
    (hdiag : ∀ j : Fin p, V j j ≤ σmax ^ 2)
    (hfrob : 2 * Matrix.spectralNorm R ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2)
    (hlog : 16 * Real.log 2 * Matrix.spectralNorm R ^ 2 ≤
      ∑ i : Fin n, ∑ k : Fin n, R i k ^ 2)
    (S : Finset (Fin p)) (α κ : ℝ)
    (hκ : 144 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (1 + α) ^ 2 * (S.card : ℝ) *
        (Real.log p / n) ≤
      (1 / 64 : ℝ) * ((∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / n) *
        (CFC.sqrt V).singularValue (p - 1) ^ 2 - κ) :
    1 - 2 * Real.exp (-(∑ i : Fin n, ∑ k : Fin n, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2)) ≤
      (matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 V).real
        {X | PaperLib.Matrix.HasRestrictedEigenvalue (R * X) S α κ} := by
  have hlogp : Real.log (2 * (p : ℝ)) / n ≤ 2 * (Real.log (p : ℝ) / n) := by
    rw [show 2 * (Real.log (p : ℝ) / n) = (2 * Real.log (p : ℝ)) / n by ring]
    exact div_le_div_of_nonneg_right (log_two_mul_le_two_mul_log hp) (Nat.cast_nonneg n)
  have hmul := mul_le_mul_of_nonneg_left hlogp (by positivity :
    0 ≤ 72 * Matrix.spectralNorm R ^ 2 * σmax ^ 2 * (1 + α) ^ 2 * (S.card : ℝ))
  exact measureReal_matrixNormal_hasRestrictedEigenvalue_frobenius hn (by omega) hR hV hσ hdiag
    hfrob hlog S α κ (by linarith)

/-! ### 7. Concrete non-vacuity and anisotropic witnesses -/

private lemma singularValue_diagonal_fin_two (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).singularValue 0 = max (d 0) (d 1) ∧
      (Matrix.diagonal d).singularValue 1 = min (d 0) (d 1) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsv (σ : Fin 2 ≃ Fin 2) (hanti : Antitone fun k : Fin 2 ↦ d (σ k)) (k : Fin 2) :
      (Matrix.diagonal d).singularValue k = d (σ k) := by
    simpa only [Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Real.norm_eq_abs, abs_of_nonneg (hd _)] using Matrix.singularValues_toLin_diagonal e d σ
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hd _)] using hanti) k
  rcases le_total (d 1) (d 0) with hle | hle
  · refine ⟨(hsv (Equiv.refl _) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 0
      ).trans (max_eq_left hle).symm, (hsv (Equiv.refl _) (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all) 1).trans (min_eq_right hle).symm⟩
  · let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    have hanti : Antitone fun k : Fin 2 ↦ d (sw k) :=
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sw]
    exact ⟨(hsv sw hanti 0).trans (by simp [sw, max_eq_right hle]),
      (hsv sw hanti 1).trans (by simp [sw, min_eq_left hle])⟩

private lemma cfc_sqrt_diag_four_one :
    CFC.sqrt (Matrix.diagonal (![4, 1] : Fin 2 → ℝ)) = Matrix.diagonal ![2, 1] := by
  refine CFC.sqrt_unique (hb := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num)) ?_
  rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

private lemma singularValue_one_cfc_sqrt_diag_four_one :
    (CFC.sqrt (Matrix.diagonal (![4, 1] : Fin 2 → ℝ))).singularValue 1 ^ 2 = 1 := by
  rw [cfc_sqrt_diag_four_one]
  have h1 := (singularValue_diagonal_fin_two (![2, 1] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)).2
  norm_num at h1; rw [h1]; norm_num

private lemma one_sub_two_mul_exp_neg_pos {x : ℝ} (hx : 1 ≤ x) : 0 < 1 - 2 * Real.exp (-x) := by
  have hexp : Real.exp (-x) ≤ (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hmul : 2 * (Real.exp 1)⁻¹ < 1 := calc
    2 * (Real.exp 1)⁻¹ < 2 * (2 : ℝ)⁻¹ := by gcongr; linarith
    _ = 1 := by norm_num
  linarith

/-- **Isotropic `n = 2, p = 1` non-vacuity witness** (`R = 1`, `V = 1`, `σmax = 1`). -/
theorem gaussianDesignREC_finTwo_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1; let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    R ≠ 0 ∧ Matrix.spectralNorm R = 1 ∧ (∑ i : Fin 2, ∑ k : Fin 2, R i k ^ 2) = 2 ∧
      V.PosSemidef ∧ (∀ j : Fin 1, V j j ≤ (1 : ℝ) ^ 2) ∧
      (CFC.sqrt V).singularValue 0 ^ 2 = 1 ∧ 0 < 1 - 2 * Real.exp (-2 * ((2 : ℝ) - 1)) ∧
      1 - 2 * Real.exp (-2 * ((2 : ℝ) - 1)) ≤
        (matrixNormalMeasure (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 V).real {X | ∀ θ : Fin 1 → ℝ,
          ‖X.toEuclideanLin (WithLp.toLp 2 θ)‖ ≤
            4 * Real.sqrt 2 * ‖(CFC.sqrt V).toEuclideanLin (WithLp.toLp 2 θ)‖ +
              4 * (1 * Real.sqrt (2 * Real.log (2 * (1 : ℕ)))) * PaperLib.Matrix.vecL1Norm θ} ∧
      1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
          (8 * Matrix.spectralNorm R ^ 2))) / (1 - Real.exp
            (-((∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
              (8 * Matrix.spectralNorm R ^ 2)))) ≤
        (matrixNormalMeasure (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 V).real
          {X | PaperLib.Matrix.HasRestrictedEigenvalue (R * X) ∅ 1 (1 / 64)} := by
  intro R V
  have hspec : Matrix.spectralNorm R = 1 := spectralNorm_one (n := 2) (by omega)
  have hfrob : ∑ i : Fin 2, ∑ k : Fin 2, R i k ^ 2 = 2 := by simp [R, Fin.sum_univ_two]; norm_num
  have hdiag : ∀ j : Fin 1, V j j ≤ (1 : ℝ) ^ 2 := fun j ↦ by simp [V]
  have hsv : (CFC.sqrt V).singularValue 0 ^ 2 = 1 := by
    rw [show CFC.sqrt V = 1 from CFC.sqrt_one, Matrix.singularValue_zero_eq_spectralNorm,
      spectralNorm_one (n := 1) le_rfl, one_pow]
  have hμ_ge : (1 : ℝ) ≤ (∫ g : EuclideanSpace ℝ (Fin 2),
      ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 := by
    have h1 := sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin R
    rw [hfrob, hspec, show (2 - 1 ^ 2 : ℝ) = 1 by norm_num, Real.sqrt_one] at h1; nlinarith
  have hκ : 72 * Matrix.spectralNorm R ^ 2 * (1 : ℝ) ^ 2 * (1 + 1) ^ 2 *
      ((∅ : Finset (Fin 1)).card : ℝ) * (Real.log (2 * (1 : ℕ)) / (2 : ℕ)) ≤
      (1 / 32 : ℝ) * ((∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        (2 : ℕ)) * (CFC.sqrt V).singularValue (1 - 1) ^ 2 - (1 / 64 : ℝ) := by
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, Nat.sub_self, hsv, mul_one,
      show ((2 : ℕ) : ℝ) = 2 by norm_num]; linarith
  have hpos : 0 < 1 - 2 * Real.exp (-2 * ((2 : ℝ) - 1)) := by
    simpa [show -2 * ((2 : ℝ) - 1) = -2 by norm_num] using one_sub_two_mul_exp_neg_pos (by norm_num)
  exact ⟨one_ne_zero, hspec, hfrob, Matrix.PosSemidef.one, hdiag, hsv, hpos,
    measureReal_matrixNormal_norm_le_add_l1_two_mul (n := 2) (p := 1) le_rfl le_rfl
      Matrix.PosSemidef.one zero_lt_one hdiag,
    measureReal_matrixNormal_hasRestrictedEigenvalue (n := 2) (p := 1) (by omega) le_rfl
      one_ne_zero Matrix.PosSemidef.one zero_lt_one hdiag ∅ 1 (1 / 64) hκ⟩

/-- **Anisotropic non-identity witness (`n = 2, p = 2`):**
`R = Matrix.diagonal ![3, 2]`, `V = Matrix.diagonal ![4, 1]`, `σmax = 2`. -/
theorem gaussianDesignREC_anisotropic_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    R ≠ 0 ∧ Matrix.spectralNorm R = 3 ∧ (∑ i : Fin 2, ∑ k : Fin 2, R i k ^ 2) = 13 ∧
      2 ≤ (∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ∧
      (∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ≤ √13 ∧
      V.PosSemidef ∧ (∀ j : Fin 2, V j j ≤ (2 : ℝ) ^ 2) ∧
      CFC.sqrt V = Matrix.diagonal ![2, 1] ∧ (CFC.sqrt V).singularValue 1 ^ 2 = 1 ∧
      1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
          (8 * Matrix.spectralNorm R ^ 2))) / (1 - Real.exp
            (-((∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
              (8 * Matrix.spectralNorm R ^ 2)))) ≤
        (matrixNormalMeasure (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 V).real
          {X | PaperLib.Matrix.HasRestrictedEigenvalue (R * X) ∅ 1 (1 / 16)} := by
  intro R V
  have hR_ne : R ≠ 0 := fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [R] at h0
  have hspec : Matrix.spectralNorm R = 3 := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm]
    have h0 := (singularValue_diagonal_fin_two (![3, 2] : Fin 2 → ℝ)
      (fun i ↦ by fin_cases i <;> norm_num)).1; norm_num at h0; exact h0
  have hfrob : ∑ i : Fin 2, ∑ k : Fin 2, R i k ^ 2 = 13 := by simp [R, Fin.sum_univ_two]; norm_num
  have hμ_ge : 2 ≤ ∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _ := by
    have h1 := sqrt_frobenius_sq_sub_spectralNorm_sq_le_integral_norm_toEuclideanLin R
    rw [hfrob, hspec, show (13 - 3 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h1
    exact h1
  have hμ_le : ∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _ ≤ √13 := by
    have h1 := integral_norm_toEuclideanLin_le_sqrt_frobenius_sq R; rwa [hfrob] at h1
  have hV : V.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdiag : ∀ j : Fin 2, V j j ≤ (2 : ℝ) ^ 2 := fun j ↦ by fin_cases j <;> norm_num [V]
  have hμ_sq : (4 : ℝ) ≤ (∫ g : EuclideanSpace ℝ (Fin 2),
      ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 := by nlinarith
  have hκ : 72 * Matrix.spectralNorm R ^ 2 * (2 : ℝ) ^ 2 * (1 + 1) ^ 2 *
      ((∅ : Finset (Fin 2)).card : ℝ) * (Real.log (2 * (2 : ℕ)) / (2 : ℕ)) ≤
      (1 / 32 : ℝ) * ((∫ g : EuclideanSpace ℝ (Fin 2), ‖R.toEuclideanLin g‖ ∂stdGaussian _) ^ 2 /
        (2 : ℕ)) * (CFC.sqrt V).singularValue (2 - 1) ^ 2 - (1 / 16 : ℝ) := by
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, Nat.add_one_sub_one,
      singularValue_one_cfc_sqrt_diag_four_one, mul_one, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    linarith
  exact ⟨hR_ne, hspec, hfrob, hμ_ge, hμ_le, hV, hdiag, cfc_sqrt_diag_four_one,
    singularValue_one_cfc_sqrt_diag_four_one,
    measureReal_matrixNormal_hasRestrictedEigenvalue (n := 2) (p := 2)
      (by omega) (by omega) hR_ne hV zero_lt_two hdiag ∅ 1 (1 / 16) hκ⟩

/-- **Strictly positive Frobenius witness (`n = 16, p = 2`):**
`R = 1`, `V = Matrix.diagonal ![4, 1]`, `σmax = 2`. -/
theorem gaussianDesignREC_frobenius_witness :
    let R : Matrix (Fin 16) (Fin 16) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    0 < 1 - 2 * Real.exp
        (-(∑ i : Fin 16, ∑ k : Fin 16, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2)) ∧
      1 - 2 * Real.exp
          (-(∑ i : Fin 16, ∑ k : Fin 16, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2)) ≤
        (matrixNormalMeasure (0 : Matrix (Fin 16) (Fin 2) ℝ) 1 V).real
          {X | PaperLib.Matrix.HasRestrictedEigenvalue (R * X) ∅ 1 (1 / 64)} := by
  intro R V
  have hspec : Matrix.spectralNorm R = 1 := spectralNorm_one (n := 16) (by omega)
  have hfrob_eq : ∑ i : Fin 16, ∑ k : Fin 16, R i k ^ 2 = 16 := by simp [R, Matrix.one_apply]
  have hV : V.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdiag : ∀ j : Fin 2, V j j ≤ (2 : ℝ) ^ 2 := fun j ↦ by fin_cases j <;> norm_num [V]
  have hκ : 144 * Matrix.spectralNorm R ^ 2 * (2 : ℝ) ^ 2 * (1 + 1) ^ 2 *
      ((∅ : Finset (Fin 2)).card : ℝ) * (Real.log (2 : ℕ) / (16 : ℕ)) ≤
      (1 / 64 : ℝ) * ((∑ i : Fin 16, ∑ k : Fin 16, R i k ^ 2) / (16 : ℕ)) *
        (CFC.sqrt V).singularValue (2 - 1) ^ 2 - (1 / 64 : ℝ) := by
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, Nat.add_one_sub_one,
      singularValue_one_cfc_sqrt_diag_four_one, hfrob_eq, mul_one]; norm_num
  have hpos : 0 < 1 - 2 * Real.exp
      (-(∑ i : Fin 16, ∑ k : Fin 16, R i k ^ 2) / (16 * Matrix.spectralNorm R ^ 2)) := by
    rw [hfrob_eq, hspec]
    simpa [show (-(16 : ℝ) / (16 * 1 ^ 2) : ℝ) = -1 by norm_num] using
      one_sub_two_mul_exp_neg_pos le_rfl
  exact ⟨hpos, measureReal_matrixNormal_hasRestrictedEigenvalue_frobenius_log (n := 16) (p := 2)
    (by omega) le_rfl one_ne_zero hV zero_lt_two hdiag (by rw [hfrob_eq, hspec]; norm_num)
    (by rw [hfrob_eq, hspec]; linarith [Real.log_two_lt_d9]) ∅ 1 (1 / 64) hκ⟩

end ProbabilityTheory
