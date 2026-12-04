/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.ResolventQuadMoments

/-!
# Finite-Sample Two-Resolvent Trace Equation

This file proves the finite-sample two-resolvent trace equation needed for the Bai–Silverstein
`O(n⁻¹)` edge expansion:

* `ProbabilityTheory.twoResErr`: explicit `O(n⁻¹/²)` error bound independent of the entry
  truncation ceiling `K`.
* `ProbabilityTheory.norm_integral_twoResolventTrace_sub_le`:
  `‖(1 - J_b) * (n⁻¹ 𝔼[tr(A R M₂ R)]) - n⁻¹ tr(A D M₂ D)‖ ≤ twoResErr p n M₄ ‖A‖ ‖M₂‖ z`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix ComplexConjugate BigOperators MatrixOrder
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ProbabilityTheory

/-! ### Finite-sample two-resolvent trace equation -/

section TwoResolventTraceEquation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Explicit `O(n⁻¹/²)` error bound for the finite-sample two-resolvent trace equation
`(1 - J_b) * n⁻¹ 𝔼[tr(A R M₂ R)] = n⁻¹ tr(A D M₂ D) + O(n⁻¹/²)` (independent of `K`). -/
def twoResErr (p n : ℕ) (M₄ aNorm m2Norm : ℝ) (z : ℂ) : ℝ :=
  -- E₁: `n⁻¹ 𝔼[tr((A D M₂) (R - D))]`
  ((‖z‖ / z.im) * aNorm * (aNorm * m2Norm / z.im) / ((n : ℝ) * z.im ^ 2) +
    √(betaErrSq p n M₄ aNorm z) *
      √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm * m2Norm / z.im) ^ 2 /
          ((n : ℝ) * z.im ^ 4) +
        2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm * m2Norm / z.im) / z.im ^ 2) ^ 2)) +
  -- E₂: leave-one-out cancellation `n⁻¹ b 𝔼[tr(A D A (R M₂ R - R_j M₂ R_j))]`
  2 * (‖z‖ / z.im) * aNorm ^ 2 * m2Norm / ((n : ℝ) * z.im ^ 3) +
  -- E₃: `-(β_j - b) Z_j`
  √(betaErrSq p n M₄ aNorm z) *
    √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (aNorm * (m2Norm * aNorm / z.im ^ 3)) ^ 2) /
    (n : ℝ) +
  -- E₄: `(β_j X_j) β_j (Y_j - y_det)`
  (m2Norm / z.im) * (‖z‖ / z.im) * √(quadTraceErrSq p n M₄ aNorm (aNorm / z.im) z) +
  -- E₅: `(β_j X_j) (β_j - b) y_det`
  (m2Norm / z.im) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / z.im ^ 2) * √(betaErrSq p n M₄ aNorm z) +
  -- E₆: `b (β_j - b) X_j y_det`
  (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / z.im ^ 2) * √(betaErrSq p n M₄ aNorm z) *
    √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (aNorm * (m2Norm / z.im ^ 2)) ^ 2) / (n : ℝ) +
  -- E₇: `J_b * n⁻¹ 𝔼[tr(A (R M₂ R - R_j M₂ R_j))]`
  2 * (‖z‖ / z.im) ^ 2 * ((p : ℝ) / (n : ℝ)) * aNorm ^ 3 * m2Norm / ((n : ℝ) * z.im ^ 4)

/-- Definitional formula for `twoResErr`. -/
theorem twoResErr_def (p n : ℕ) (M₄ aNorm m2Norm : ℝ) (z : ℂ) :
    twoResErr p n M₄ aNorm m2Norm z =
      ((‖z‖ / z.im) * aNorm * (aNorm * m2Norm / z.im) / ((n : ℝ) * z.im ^ 2) +
        √(betaErrSq p n M₄ aNorm z) *
          √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (aNorm * m2Norm / z.im) ^ 2 /
              ((n : ℝ) * z.im ^ 4) +
            2 * (((p : ℝ) / (n : ℝ)) * aNorm * (aNorm * m2Norm / z.im) / z.im ^ 2) ^ 2)) +
      2 * (‖z‖ / z.im) * aNorm ^ 2 * m2Norm / ((n : ℝ) * z.im ^ 3) +
      √(betaErrSq p n M₄ aNorm z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (aNorm * (m2Norm * aNorm / z.im ^ 3)) ^ 2) /
        (n : ℝ) +
      (m2Norm / z.im) * (‖z‖ / z.im) * √(quadTraceErrSq p n M₄ aNorm (aNorm / z.im) z) +
      (m2Norm / z.im) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / z.im ^ 2) *
        √(betaErrSq p n M₄ aNorm z) +
      (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * aNorm ^ 2 / z.im ^ 2) * √(betaErrSq p n M₄ aNorm z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (aNorm * (m2Norm / z.im ^ 2)) ^ 2) / (n : ℝ) +
      2 * (‖z‖ / z.im) ^ 2 * ((p : ℝ) / (n : ℝ)) * aNorm ^ 3 * m2Norm / ((n : ℝ) * z.im ^ 4) := rfl

/-- `twoResErr` vanishes when `m2Norm = 0`. -/
@[simp] theorem twoResErr_zero_m2Norm (p n : ℕ) (M₄ aNorm : ℝ) (z : ℂ) :
    twoResErr p n M₄ aNorm 0 z = 0 := by
  simp [twoResErr]

private lemma integral_norm_le_sqrt_integral_sq {f : Ω → ℂ} (hf : AEMeasurable f P)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) :
    ∫ ω, ‖f ω‖ ∂P ≤ √(∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have h1 : MemLp (fun ω ↦ ‖f ω‖) 2 P :=
    (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).2 hf_sq
  have h2 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have hcs := integral_mul_le_sqrt_mul_sqrt h1 h2 (fun ω ↦ norm_nonneg (f ω)) (fun _ ↦ zero_le_one)
  simpa [probReal_univ] using hcs

omit [IsProbabilityMeasure P] in
private lemma norm_integral_mul_le_sqrt_mul_sqrt {f g : Ω → ℂ}
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) :
    ‖∫ ω, f ω * g ω ∂P‖ ≤ √(∫ ω, ‖f ω‖ ^ 2 ∂P) * √(∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have h1 : MemLp (fun ω ↦ ‖f ω‖) 2 P :=
    (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).2 hf_sq
  have h2 : MemLp (fun ω ↦ ‖g ω‖) 2 P :=
    (memLp_two_iff_integrable_sq hg.norm.aestronglyMeasurable).2 hg_sq
  have hcs := integral_mul_le_sqrt_mul_sqrt h1 h2 (fun ω ↦ norm_nonneg (f ω))
    (fun ω ↦ norm_nonneg (g ω))
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul] using hcs

omit [IsProbabilityMeasure P] in
/-- Measurability and pointwise bound for a scaled leave-one-out column quadratic form
`n⁻¹ * v_jᴴ F(W_{-j}) v_j`. -/
theorem aemeasurable_colVec_quadForm_and_bound {p n : ℕ} {K M₄ C_F : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ}
    (hFm : Measurable F) (hFb : ∀ M, ‖F M‖ ≤ C_F) (j : Fin n) :
    AEMeasurable (fun ω ↦ ((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j))) P ∧
      ∀ ω, ‖((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
          (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j))‖ ≤
        ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * C_F) := by
  let S := ofRealMat (CFC.sqrt A)
  have hS_herm : Sᴴ = S := by
    rw [← ofRealMat_conjTranspose]
    exact congrArg ofRealMat (by
      simpa [Matrix.IsHermitian] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
  have hMfn : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ S * F M * S) :=
    measurable_matMul.comp
      ((measurable_matMul.comp (measurable_const.prodMk hFm)).prodMk measurable_const)
  have hM : AEMeasurable (fun ω ↦ S * F (zeroColP (W ω) j) * S) P :=
    hMfn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  refine ⟨?_, fun ω ↦ ?_⟩
  · have hrew : (fun ω ↦ ((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j))) =
        fun ω ↦ ((n : ℂ)⁻¹) * ∑ i : Fin p, ∑ k : Fin p,
          (W ω i j : ℂ) * ((S * F (zeroColP (W ω) j) * S) i k * (W ω k j : ℂ)) := funext fun ω ↦ by
      congr 1
      have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ (W ω i j : ℂ) :=
        anisotropicColVec_eq_mulVec A (W ω) j
      rw [hv, Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hrew]
    refine measurable_const.aemeasurable.mul <|
      Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (hW.1.aemeasurable_entry i j)).mul
      (((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hM).mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry k j)))
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hq := norm_colVec_quadForm_le hA (W ω) (F (zeroColP (W ω) j)) j
      (fun i ↦ hW.2 ω i j) (hFb (zeroColP (W ω) j))
    calc (n : ℝ)⁻¹ * ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
          (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * K ^ 2 * (‖A‖ * C_F)) := by gcongr
      _ = ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * C_F) := by ring

omit [IsProbabilityMeasure P] in
/-- Measurability of `anisotropicBeta A (W ω) j z` for a bounded standardized array `W`. -/
theorem aemeasurable_anisotropicBeta {p n : ℕ} {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    AEMeasurable (fun ω ↦ anisotropicBeta A (W ω) j z) P := by
  have hq : AEMeasurable (fun ω ↦ anisotropicQuadForm A (W ω) j z) P := by
    simpa only [anisotropicQuadForm_def, anisotropicLeaveOneOutResolvent_def] using
      (aemeasurable_colVec_quadForm_and_bound hA hW (measurable_anisotropicResolvent A z)
        (fun M ↦ l2_opNorm_anisotropicResolvent_le A M hz) j).1
  exact (aemeasurable_const.add hq).inv

private lemma twoResolventTrace_split {p n : ℕ} (hn : 0 < n) (hp : p ≠ 0) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (M₂ : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    let b := detBeta P A W z
    let D := detResolvent P A W z
    let y_det : ℂ := ((n : ℂ)⁻¹) * (ofRealMat A * D * ofRealMat A * D).trace
    let J_b := b ^ 2 * y_det
    let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
    let Rj : Fin n → Ω → Matrix (Fin p) (Fin p) ℂ := fun j ω ↦
      anisotropicLeaveOneOutResolvent A (W ω) j z
    let v : Fin n → Ω → Fin p → ℂ := fun j ω ↦ anisotropicColVec A (W ω) j
    let β : Fin n → Ω → ℂ := fun j ω ↦ anisotropicBeta A (W ω) j z
    let Xj : Fin n → Ω → ℂ := fun j ω ↦
      ((n : ℂ)⁻¹) * (star (v j ω) ⬝ᵥ ((Rj j ω * M₂ * Rj j ω) *ᵥ v j ω))
    let Yj : Fin n → Ω → ℂ := fun j ω ↦
      ((n : ℂ)⁻¹) * (star (v j ω) ⬝ᵥ ((Rj j ω * (ofRealMat A * D)) *ᵥ v j ω))
    let Zj : Fin n → Ω → ℂ := fun j ω ↦
      ((n : ℂ)⁻¹) * (star (v j ω) ⬝ᵥ ((Rj j ω * M₂ * Rj j ω * ofRealMat A * D) *ᵥ v j ω))
    (1 - J_b) * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * R ω * M₂ * R ω).trace ∂P) -
        ((n : ℂ)⁻¹) * (ofRealMat A * D * M₂ * D).trace =
      ((n : ℂ)⁻¹) * ∫ ω, ((ofRealMat A * D * M₂) * (R ω - D)).trace ∂P +
      ((n : ℂ)⁻¹) * ∑ j : Fin n,
        (((n : ℂ)⁻¹) * b * ∫ ω, (ofRealMat A * D * ofRealMat A *
            (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P -
          ∫ ω, (β j ω - b) * Zj j ω ∂P +
          ∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P +
          ∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P +
          ∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P -
          J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
            (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P)) := by
  intro b D y_det J_b R Rj v β Xj Yj Zj
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨hM4_nn, hK⟩ := m4_and_K_nonneg hW hp ⟨0, hn⟩
  have hb_spec := detBeta_spec hA hW.1.aemeasurable hz
  have hb_norm : ‖b‖ ≤ ‖z‖ / z.im := hb_spec.2.1
  have hb_im : b.im ≤ 0 := hb_spec.2.2.1
  have hD_norm : ‖D‖ ≤ z.im⁻¹ := l2_opNorm_detResolvent_le hA hW.1.aemeasurable hz
  have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
  -- Pointwise algebraic identity for `(ofRealMat A * (R ω - D) * M₂ * R ω).trace`
  have hpt_alg : ∀ ω, (ofRealMat A * (R ω - D) * M₂ * R ω).trace =
      b * (ofRealMat A * D * ofRealMat A * R ω * M₂ * R ω).trace -
        ∑ j : Fin n, β j ω * Zj j ω +
        ∑ j : Fin n, β j ω * Xj j ω * (β j ω * Yj j ω) := fun ω ↦ by
    have hsub := anisotropicResolvent_sub_det hA (W ω) hz hb_im
    have h1 : ofRealMat A * (R ω - D) * M₂ * R ω =
        b • (ofRealMat A * D * ofRealMat A * R ω * M₂ * R ω) -
        ((n : ℂ)⁻¹) • ∑ j : Fin n, β j ω •
          (ofRealMat A * D * Matrix.vecMulVec (v j ω) (star (v j ω)) * Rj j ω * M₂ * R ω) := by
      dsimp only [R, Rj, v, β, D, b]
      rw [detResolvent_def, hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
      congr 1
      · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]; rfl
      · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul,
          Matrix.mul_assoc]; rfl
    rw [h1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      smul_eq_mul, Finset.mul_sum]
    have hterm : ∀ j : Fin n, ((n : ℂ)⁻¹) *
        (β j ω • (ofRealMat A * D * Matrix.vecMulVec (v j ω) (star (v j ω)) *
          Rj j ω * M₂ * R ω)).trace =
        β j ω * Zj j ω - β j ω * Xj j ω * (β j ω * Yj j ω) := fun j ↦ by
      rw [Matrix.trace_smul, smul_eq_mul]
      have htr_v : (ofRealMat A * D * Matrix.vecMulVec (v j ω) (star (v j ω)) *
          Rj j ω * M₂ * R ω).trace =
          star (v j ω) ⬝ᵥ ((Rj j ω * M₂ * R ω * ofRealMat A * D) *ᵥ v j ω) := by
        calc (ofRealMat A * D * Matrix.vecMulVec (v j ω) (star (v j ω)) *
              Rj j ω * M₂ * R ω).trace
            = (Matrix.vecMulVec (v j ω) (star (v j ω)) *
                (Rj j ω * M₂ * R ω * ofRealMat A * D)).trace := by
                rw [show ofRealMat A * D * Matrix.vecMulVec (v j ω) (star (v j ω)) *
                      Rj j ω * M₂ * R ω =
                    (ofRealMat A * D) * (Matrix.vecMulVec (v j ω) (star (v j ω)) *
                      (Rj j ω * M₂ * R ω)) by simp only [Matrix.mul_assoc],
                  Matrix.trace_mul_comm]
                simp only [Matrix.mul_assoc]
          _ = star (v j ω) ⬝ᵥ ((Rj j ω * M₂ * R ω * ofRealMat A * D) *ᵥ v j ω) := by
                rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
                  dotProduct_comm (v j ω), ← Matrix.dotProduct_mulVec]
      rw [htr_v]
      have hupd := anisotropicResolvent_eq_leaveOneOut_sub A (W ω) j hz.ne'
      have hR_exp : Rj j ω * M₂ * R ω * ofRealMat A * D =
          Rj j ω * M₂ * Rj j ω * ofRealMat A * D -
          (((n : ℂ)⁻¹) * β j ω) •
            (Rj j ω * M₂ * Matrix.vecMulVec (Rj j ω *ᵥ v j ω) (star (v j ω) ᵥ* Rj j ω) *
              ofRealMat A * D) := by
        change Rj j ω * M₂ * anisotropicResolvent A (W ω) z * ofRealMat A * D = _
        rw [hupd]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        rfl
      rw [hR_exp, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      have hrank1 : star (v j ω) ⬝ᵥ
          ((Rj j ω * M₂ * Matrix.vecMulVec (Rj j ω *ᵥ v j ω) (star (v j ω) ᵥ* Rj j ω) *
            ofRealMat A * D) *ᵥ v j ω) =
          (star (v j ω) ⬝ᵥ ((Rj j ω * M₂ * Rj j ω) *ᵥ v j ω)) *
            (star (v j ω) ⬝ᵥ ((Rj j ω * (ofRealMat A * D)) *ᵥ v j ω)) := by
        calc star (v j ω) ⬝ᵥ
              ((Rj j ω * M₂ * Matrix.vecMulVec (Rj j ω *ᵥ v j ω) (star (v j ω) ᵥ* Rj j ω) *
                ofRealMat A * D) *ᵥ v j ω)
            = star (v j ω) ⬝ᵥ ((Rj j ω * M₂) *ᵥ
                (Matrix.vecMulVec (Rj j ω *ᵥ v j ω) (star (v j ω) ᵥ* Rj j ω) *ᵥ
                  ((ofRealMat A * D) *ᵥ v j ω))) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = star (v j ω) ⬝ᵥ ((Rj j ω * M₂) *ᵥ
                (((star (v j ω) ᵥ* Rj j ω) ⬝ᵥ ((ofRealMat A * D) *ᵥ v j ω)) •
                  (Rj j ω *ᵥ v j ω))) := by rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
          _ = ((star (v j ω) ᵥ* Rj j ω) ⬝ᵥ ((ofRealMat A * D) *ᵥ v j ω)) *
                (star (v j ω) ⬝ᵥ ((Rj j ω * M₂ * Rj j ω) *ᵥ v j ω)) := by
                rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec]
          _ = _ := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_comm]
      rw [hrank1]
      dsimp only [Xj, Yj, Zj]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    ring
  -- Measurability & boundedness helpers for integrability of `tr(A R M₂ R)`, `β_j`, `X_j`, `Y_j`
  have htr_meas_gen : ∀ L : Matrix (Fin p) (Fin p) ℂ,
      AEMeasurable (fun ω ↦ (L * R ω * M₂ * R ω).trace) P := fun L ↦ by
    have h1 : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        (L * anisotropicResolvent A M z * M₂ * anisotropicResolvent A M z).trace) :=
      Finset.measurable_sum _ fun i _ ↦ Matrix.measurable_apply.comp <|
        measurable_matMul.comp
          ((measurable_matMul.comp
            ((measurable_matMul.comp
              (measurable_const.prodMk (measurable_anisotropicResolvent A z))).prodMk
              measurable_const)).prodMk
            (measurable_anisotropicResolvent A z))
    exact h1.comp_aemeasurable hW.1.aemeasurable
  have htr_bdd_gen : ∀ (L : Matrix (Fin p) (Fin p) ℂ) ω,
      ‖(L * R ω * M₂ * R ω).trace‖ ≤ (p : ℝ) * (‖L‖ * ‖M₂‖ / z.im ^ 2) := fun L ω ↦ by
    have hop : ‖L * R ω * M₂ * R ω‖ ≤ ‖L‖ * ‖M₂‖ / z.im ^ 2 := by
      have hR := l2_opNorm_anisotropicResolvent_le A (W ω) hz
      have h1 : ‖L * R ω * M₂ * R ω‖ ≤ ‖L‖ * ‖R ω‖ * ‖M₂‖ * ‖R ω‖ :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans <|
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      calc ‖L * R ω * M₂ * R ω‖ ≤ ‖L‖ * z.im⁻¹ * ‖M₂‖ * z.im⁻¹ := h1.trans (by gcongr)
        _ = ‖L‖ * ‖M₂‖ / z.im ^ 2 := by ring
    exact (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
  have htr_int_gen : ∀ L : Matrix (Fin p) (Fin p) ℂ,
      Integrable (fun ω ↦ (L * R ω * M₂ * R ω).trace) P := fun L ↦
    Integrable.of_bound (htr_meas_gen L).aestronglyMeasurable
      ((p : ℝ) * (‖L‖ * ‖M₂‖ / z.im ^ 2)) (.of_forall (htr_bdd_gen L))
  have hβ_meas : ∀ j : Fin n, AEMeasurable (β j) P := fun j ↦
    aemeasurable_anisotropicBeta hA hW j hz
  have hquad_meas_bdd : ∀ {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ} {C_F : ℝ},
      Measurable F → 0 ≤ C_F → (∀ M, ‖F M‖ ≤ C_F) → ∀ j : Fin n,
      AEMeasurable (fun ω ↦ ((n : ℂ)⁻¹) * (star (v j ω) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ v j ω))) P ∧
      ∀ ω, ‖((n : ℂ)⁻¹) * (star (v j ω) ⬝ᵥ (F (zeroColP (W ω) j) *ᵥ v j ω))‖ ≤
        ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * C_F) := fun hFm _ hFb j ↦
    aemeasurable_colVec_quadForm_and_bound hA hW hFm hFb j
  -- Measurable functions for `X_j`, `Y_j`, `Z_j`
  let FX : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
    anisotropicResolvent A M z * M₂ * anisotropicResolvent A M z
  have hFX_m : Measurable FX := measurable_matMul.comp
    ((measurable_matMul.comp ((measurable_anisotropicResolvent A z).prodMk measurable_const)).prodMk
      (measurable_anisotropicResolvent A z))
  have hFX_bd : ∀ M, ‖FX M‖ ≤ ‖M₂‖ / z.im ^ 2 := fun M ↦ by
    have hR := l2_opNorm_anisotropicResolvent_le A M hz
    have h1 : ‖FX M‖ ≤ ‖anisotropicResolvent A M z‖ * ‖M₂‖ * ‖anisotropicResolvent A M z‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    calc ‖FX M‖ ≤ z.im⁻¹ * ‖M₂‖ * z.im⁻¹ := h1.trans (by gcongr)
      _ = ‖M₂‖ / z.im ^ 2 := by ring
  let FY : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
    anisotropicResolvent A M z * (ofRealMat A * D)
  have hFY_m : Measurable FY :=
    measurable_matMul.comp ((measurable_anisotropicResolvent A z).prodMk measurable_const)
  have hFY_bd : ∀ M, ‖FY M‖ ≤ ‖A‖ / z.im ^ 2 := fun M ↦ by
    have hR := l2_opNorm_anisotropicResolvent_le A M hz
    have hAD : ‖ofRealMat A * D‖ ≤ ‖A‖ / z.im := by
      have h1 := (Matrix.l2_opNorm_mul (ofRealMat A) D).trans
        (mul_le_mul hA_op hD_norm (norm_nonneg _) (norm_nonneg _))
      simpa [div_eq_mul_inv] using h1
    have h1 := (Matrix.l2_opNorm_mul (anisotropicResolvent A M z) (ofRealMat A * D)).trans
      (mul_le_mul hR hAD (norm_nonneg _) (by positivity))
    calc ‖FY M‖ ≤ z.im⁻¹ * (‖A‖ / z.im) := h1
      _ = ‖A‖ / z.im ^ 2 := by ring
  let FZ : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
    anisotropicResolvent A M z * M₂ * anisotropicResolvent A M z * ofRealMat A * D
  have hFZ_m : Measurable FZ := measurable_matMul.comp
    ((measurable_matMul.comp (hFX_m.prodMk measurable_const)).prodMk measurable_const)
  have hFZ_bd : ∀ M, ‖FZ M‖ ≤ ‖M₂‖ * ‖A‖ / z.im ^ 3 := fun M ↦ by
    have h1 : ‖FZ M‖ ≤ ‖FX M‖ * ‖ofRealMat A‖ * ‖D‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    calc ‖FZ M‖ ≤ (‖M₂‖ / z.im ^ 2) * ‖A‖ * z.im⁻¹ := h1.trans (by have := hFX_bd M; gcongr)
      _ = ‖M₂‖ * ‖A‖ / z.im ^ 3 := by ring
  have hXj_mb : ∀ j, AEMeasurable (Xj j) P ∧
      ∀ ω, ‖Xj j ω‖ ≤ ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖M₂‖ / z.im ^ 2)) :=
    fun j ↦ hquad_meas_bdd hFX_m (by positivity) hFX_bd j
  have hYj_mb : ∀ j, AEMeasurable (Yj j) P ∧
      ∀ ω, ‖Yj j ω‖ ≤ ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖A‖ / z.im ^ 2)) :=
    fun j ↦ hquad_meas_bdd hFY_m (by positivity) hFY_bd j
  have hZj_mb : ∀ j, AEMeasurable (Zj j) P ∧
      ∀ ω, ‖Zj j ω‖ ≤ ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3)) :=
    fun j ↦ hquad_meas_bdd hFZ_m (by positivity) hFZ_bd j
  -- Integrability of `β_j * Z_j` and `β_j * X_j * (β_j * Y_j)`
  have hβZ_int : ∀ j : Fin n, Integrable (fun ω ↦ β j ω * Zj j ω) P := fun j ↦
    Integrable.of_bound ((hβ_meas j).mul (hZj_mb j).1).aestronglyMeasurable
      ((‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3))))
      (.of_forall fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
          ((hZj_mb j).2 ω) (norm_nonneg _) (by positivity))
  have hβXβY_int : ∀ j : Fin n, Integrable (fun ω ↦ β j ω * Xj j ω * (β j ω * Yj j ω)) P :=
    fun j ↦ Integrable.of_bound
      ((((hβ_meas j).mul (hXj_mb j).1).mul ((hβ_meas j).mul (hYj_mb j).1))).aestronglyMeasurable
      ((‖M₂‖ / z.im) * ((‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * K ^ 2 *
        (‖A‖ * (‖A‖ / z.im ^ 2)))))
      (.of_forall fun ω ↦ by
        rw [norm_mul (β j ω * Xj j ω), norm_mul (β j ω) (Yj j ω)]
        have hβX : ‖β j ω * Xj j ω‖ ≤ ‖M₂‖ / z.im := by
          have h1 := norm_anisotropicBeta_mul_colVec_quadForm_le A (W ω) M₂ j hz
          dsimp only [β, Xj, v, Rj]
          simpa only [mul_comm (anisotropicBeta A (W ω) j z), mul_assoc] using h1
        exact mul_le_mul hβX
          (mul_le_mul (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
            ((hYj_mb j).2 ω) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity))
  -- Split LHS into `E₁` + `n⁻¹ ∑_j (j-th discrepancy)`
  have hE1_int : Integrable (fun ω ↦ (ofRealMat A * D * M₂ * R ω).trace) P :=
    integrable_trace_mul_anisotropicResolvent A hW.1.aemeasurable (ofRealMat A * D * M₂) hz
  have hRD_int : Integrable (fun ω ↦ (ofRealMat A * (R ω - D) * M₂ * R ω).trace) P := by
    have hrew : (fun ω ↦ (ofRealMat A * (R ω - D) * M₂ * R ω).trace) =
        fun ω ↦ (ofRealMat A * R ω * M₂ * R ω).trace - (ofRealMat A * D * M₂ * R ω).trace :=
      funext fun ω ↦ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub]
    rw [hrew]
    exact (htr_int_gen (ofRealMat A)).sub hE1_int
  have hmain_split :
      (1 - J_b) * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * R ω * M₂ * R ω).trace ∂P) -
        ((n : ℂ)⁻¹) * (ofRealMat A * D * M₂ * D).trace =
      ((n : ℂ)⁻¹) * ∫ ω, ((ofRealMat A * D * M₂) * (R ω - D)).trace ∂P +
      ((n : ℂ)⁻¹) * ∑ j : Fin n,
        (((n : ℂ)⁻¹) * b * ∫ ω, (ofRealMat A * D * ofRealMat A *
            (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P -
          ∫ ω, (β j ω - b) * Zj j ω ∂P +
          ∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P +
          ∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P +
          ∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P -
          J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
            (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P)) := by
    -- Express `𝔼[tr(A (R - D) M₂ R)]` via `hpt_alg`
    have hRD_eq : ∫ ω, (ofRealMat A * (R ω - D) * M₂ * R ω).trace ∂P =
        b * (∫ ω, (ofRealMat A * D * ofRealMat A * R ω * M₂ * R ω).trace ∂P) -
          ∑ j : Fin n, (∫ ω, β j ω * Zj j ω ∂P) +
          ∑ j : Fin n, (∫ ω, β j ω * Xj j ω * (β j ω * Yj j ω) ∂P) := by
      simp_rw [hpt_alg]
      have h1 : Integrable (fun ω ↦ b * (ofRealMat A * D * ofRealMat A * R ω * M₂ * R ω).trace) P :=
        (htr_int_gen (ofRealMat A * D * ofRealMat A)).const_mul b
      have h2 : Integrable (fun ω ↦ ∑ j : Fin n, β j ω * Zj j ω) P :=
        integrable_finsetSum Finset.univ fun j _ ↦ hβZ_int j
      have h3 : Integrable (fun ω ↦ ∑ j : Fin n, β j ω * Xj j ω * (β j ω * Yj j ω)) P :=
        integrable_finsetSum Finset.univ fun j _ ↦ hβXβY_int j
      have h12 : Integrable (fun ω ↦ b * (ofRealMat A * D * ofRealMat A * R ω * M₂ * R ω).trace -
          ∑ j : Fin n, β j ω * Zj j ω) P := h1.sub h2
      rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
        integral_finsetSum _ fun j _ ↦ hβZ_int j,
        integral_finsetSum _ fun j _ ↦ hβXβY_int j]
    -- Relate `𝔼[Z_j]` and `𝔼[X_j]` to leave-one-out traces
    have hEZ : ∀ j : Fin n, ∫ ω, Zj j ω ∂P =
        ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * D * ofRealMat A * Rj j ω * M₂ * Rj j ω).trace ∂P :=
      fun j ↦ by
        dsimp only [Zj]
        rw [integral_const_mul]
        congr 1
        have h1 := integral_colVec_quadForm_eq_integral_trace hA hW j hFZ_m hFZ_bd
        refine h1.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
        change (ofRealMat A * (Rj j ω * M₂ * Rj j ω * ofRealMat A * D)).trace = _
        rw [show ofRealMat A * (Rj j ω * M₂ * Rj j ω * ofRealMat A * D) =
            (ofRealMat A * Rj j ω * M₂ * Rj j ω) * (ofRealMat A * D) by
              simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    have hEX : ∀ j : Fin n, ∫ ω, Xj j ω ∂P =
        ((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * Rj j ω * M₂ * Rj j ω).trace ∂P := fun j ↦ by
      dsimp only [Xj]
      rw [integral_const_mul]
      congr 1
      have h1 := integral_colVec_quadForm_eq_integral_trace hA hW j hFX_m hFX_bd
      refine h1.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
      change (ofRealMat A * (Rj j ω * M₂ * Rj j ω)).trace = _
      simp only [Matrix.mul_assoc]
    -- Per-`j` identity
    have hj_id : ∀ j : Fin n,
        ((n : ℂ)⁻¹) * b * (∫ ω, (ofRealMat A * D * ofRealMat A * R ω * M₂ * R ω).trace ∂P) -
          (∫ ω, β j ω * Zj j ω ∂P) +
          (∫ ω, β j ω * Xj j ω * (β j ω * Yj j ω) ∂P) -
          J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * R ω * M₂ * R ω).trace ∂P) =
        ((n : ℂ)⁻¹) * b * ∫ ω, (ofRealMat A * D * ofRealMat A *
            (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P -
          ∫ ω, (β j ω - b) * Zj j ω ∂P +
          ∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P +
          ∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P +
          ∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P -
          J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
            (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P) := fun j ↦ by
      have hZj_int : Integrable (Zj j) P :=
        Integrable.of_bound (hZj_mb j).1.aestronglyMeasurable _ (.of_forall (hZj_mb j).2)
      have hXj_int : Integrable (Xj j) P :=
        Integrable.of_bound (hXj_mb j).1.aestronglyMeasurable _ (.of_forall (hXj_mb j).2)
      have hβX_int : Integrable (fun ω ↦ β j ω * Xj j ω) P :=
        Integrable.of_bound ((hβ_meas j).mul (hXj_mb j).1).aestronglyMeasurable (‖M₂‖ / z.im)
          (.of_forall fun ω ↦ by
            have h1 := norm_anisotropicBeta_mul_colVec_quadForm_le A (W ω) M₂ j hz
            dsimp only [β, Xj, v, Rj]
            simpa only [mul_comm (anisotropicBeta A (W ω) j z), mul_assoc] using h1)
      have hβXβ_int : Integrable (fun ω ↦ β j ω * Xj j ω * β j ω) P :=
        Integrable.of_bound
          (((hβ_meas j).mul (hXj_mb j).1).mul (hβ_meas j)).aestronglyMeasurable
          ((‖M₂‖ / z.im) * (‖z‖ / z.im)) (.of_forall fun ω ↦ by
            rw [norm_mul]
            have h1 := norm_anisotropicBeta_mul_colVec_quadForm_le A (W ω) M₂ j hz
            have hβX : ‖β j ω * Xj j ω‖ ≤ ‖M₂‖ / z.im := by
              dsimp only [β, Xj, v, Rj]
              simpa only [mul_comm (anisotropicBeta A (W ω) j z), mul_assoc] using h1
            exact mul_le_mul hβX (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
              (norm_nonneg _) (by positivity))
      have hRj_tr_int : ∀ L : Matrix (Fin p) (Fin p) ℂ,
          Integrable (fun ω ↦ (L * Rj j ω * M₂ * Rj j ω).trace) P := fun L ↦ by
        have hm : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
            (L * anisotropicResolvent A M z * M₂ * anisotropicResolvent A M z).trace) :=
          Finset.measurable_sum _ fun i _ ↦ Matrix.measurable_apply.comp <|
            measurable_matMul.comp
              ((measurable_matMul.comp
                ((measurable_matMul.comp
                  (measurable_const.prodMk (measurable_anisotropicResolvent A z))).prodMk
                  measurable_const)).prodMk
                (measurable_anisotropicResolvent A z))
        refine Integrable.of_bound
          (hm.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable
            hW.1.aemeasurable)).aestronglyMeasurable
          ((p : ℝ) * (‖L‖ * ‖M₂‖ / z.im ^ 2)) (.of_forall fun ω ↦ ?_)
        have hop : ‖L * Rj j ω * M₂ * Rj j ω‖ ≤ ‖L‖ * ‖M₂‖ / z.im ^ 2 := by
          have hRj_op : ‖Rj j ω‖ ≤ z.im⁻¹ :=
            l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz
          have h1 : ‖L * Rj j ω * M₂ * Rj j ω‖ ≤ ‖L‖ * ‖Rj j ω‖ * ‖M₂‖ * ‖Rj j ω‖ :=
            (Matrix.l2_opNorm_mul _ _).trans <|
              mul_le_mul_of_nonneg_right
                ((Matrix.l2_opNorm_mul _ _).trans <|
                  mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
                (norm_nonneg _)
          calc ‖L * Rj j ω * M₂ * Rj j ω‖ ≤ ‖L‖ * z.im⁻¹ * ‖M₂‖ * z.im⁻¹ := h1.trans (by gcongr)
            _ = ‖L‖ * ‖M₂‖ / z.im ^ 2 := by ring
        exact (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
      have hZ_split : ∫ ω, β j ω * Zj j ω ∂P =
          b * (∫ ω, Zj j ω ∂P) + ∫ ω, (β j ω - b) * Zj j ω ∂P := by
        have h1 : (fun ω ↦ β j ω * Zj j ω) = fun ω ↦ b * Zj j ω + (β j ω - b) * Zj j ω :=
          funext fun ω ↦ by ring
        have hZ1 : Integrable (fun ω ↦ b * Zj j ω) P := hZj_int.const_mul b
        have hZ2 : Integrable (fun ω ↦ (β j ω - b) * Zj j ω) P :=
          ((hβZ_int j).sub hZ1).congr (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring)
        rw [h1, integral_add hZ1 hZ2, integral_const_mul]
      have hXY_split : ∫ ω, β j ω * Xj j ω * (β j ω * Yj j ω) ∂P =
          (∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P) +
          (∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P) +
          (∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P) +
          J_b * ∫ ω, Xj j ω ∂P := by
        have h1 : Integrable (fun ω ↦ (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det)) P :=
          ((hβXβY_int j).sub (hβXβ_int.mul_const y_det)).congr
            (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring)
        have h2 : Integrable (fun ω ↦ (β j ω * Xj j ω) * (β j ω - b) * y_det) P :=
          ((hβXβ_int.sub (hβX_int.mul_const b)).mul_const y_det).congr
            (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring)
        have h3 : Integrable (fun ω ↦ b * (β j ω - b) * Xj j ω * y_det) P :=
          (((hβX_int.const_mul b).sub ((hXj_int.const_mul b).const_mul b)).mul_const y_det).congr
            (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring)
        have h4 : Integrable (fun ω ↦ J_b * Xj j ω) P := hXj_int.const_mul J_b
        have h12 : Integrable (fun ω ↦ (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) +
            (β j ω * Xj j ω) * (β j ω - b) * y_det) P := h1.add h2
        have h123 : Integrable (fun ω ↦ (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) +
            (β j ω * Xj j ω) * (β j ω - b) * y_det + b * (β j ω - b) * Xj j ω * y_det) P :=
          h12.add h3
        have hpt : (fun ω ↦ β j ω * Xj j ω * (β j ω * Yj j ω)) = fun ω ↦
            ((β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) +
              (β j ω * Xj j ω) * (β j ω - b) * y_det +
              b * (β j ω - b) * Xj j ω * y_det) + J_b * Xj j ω := funext fun ω ↦ by
          dsimp only [J_b, y_det]; ring
        rw [hpt, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2, integral_const_mul]
      have hdiff1 : ∫ ω, (ofRealMat A * D * ofRealMat A *
            (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P =
          (∫ ω, (ofRealMat A * D * ofRealMat A * R ω * M₂ * R ω).trace ∂P) -
          ∫ ω, (ofRealMat A * D * ofRealMat A * Rj j ω * M₂ * Rj j ω).trace ∂P := by
        have hrew : (fun ω ↦ (ofRealMat A * D * ofRealMat A *
              (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace) =
            fun ω ↦ (ofRealMat A * D * ofRealMat A * R ω * M₂ * R ω).trace -
              (ofRealMat A * D * ofRealMat A * Rj j ω * M₂ * Rj j ω).trace := funext fun ω ↦ by
          rw [Matrix.mul_sub, Matrix.trace_sub]; simp only [Matrix.mul_assoc]
        rw [hrew, integral_sub (htr_int_gen (ofRealMat A * D * ofRealMat A))
          (hRj_tr_int (ofRealMat A * D * ofRealMat A))]
      have hdiff2 : ∫ ω, (ofRealMat A * (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P =
          (∫ ω, (ofRealMat A * R ω * M₂ * R ω).trace ∂P) -
          ∫ ω, (ofRealMat A * Rj j ω * M₂ * Rj j ω).trace ∂P := by
        have hrew : (fun ω ↦ (ofRealMat A * (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace) =
            fun ω ↦ (ofRealMat A * R ω * M₂ * R ω).trace -
              (ofRealMat A * Rj j ω * M₂ * Rj j ω).trace := funext fun ω ↦ by
          rw [Matrix.mul_sub, Matrix.trace_sub]; simp only [Matrix.mul_assoc]
        rw [hrew, integral_sub (htr_int_gen (ofRealMat A)) (hRj_tr_int (ofRealMat A))]
      rw [hZ_split, hEZ j, hXY_split, hEX j, hdiff1, hdiff2]
      ring
    -- Sum `hj_id` over `j : Fin n`
    have hsum_eq :
        ((n : ℂ)⁻¹) * (∫ ω, (ofRealMat A * (R ω - D) * M₂ * R ω).trace ∂P) -
          J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A * R ω * M₂ * R ω).trace ∂P) =
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
          (((n : ℂ)⁻¹) * b * ∫ ω, (ofRealMat A * D * ofRealMat A *
              (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P -
            ∫ ω, (β j ω - b) * Zj j ω ∂P +
            ∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P +
            ∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P +
            ∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P -
            J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
              (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P)) := by
      simp_rw [← hj_id]
      rw [hRD_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul]
      field_simp [hn_ne]
    -- Combine with `tr(A R M₂ R) = tr(A D M₂ R) + tr(A (R - D) M₂ R)`
    have hE1_eq : ((n : ℂ)⁻¹) * ∫ ω, ((ofRealMat A * D * M₂) * (R ω - D)).trace ∂P =
        ((n : ℂ)⁻¹) * (∫ ω, (ofRealMat A * D * M₂ * R ω).trace ∂P) -
          ((n : ℂ)⁻¹) * (ofRealMat A * D * M₂ * D).trace := by
      have hrew : (fun ω ↦ ((ofRealMat A * D * M₂) * (R ω - D)).trace) =
          fun ω ↦ (ofRealMat A * D * M₂ * R ω).trace - (ofRealMat A * D * M₂ * D).trace :=
        funext fun ω ↦ by rw [Matrix.mul_sub, Matrix.trace_sub]
      rw [hrew, integral_sub hE1_int (integrable_const _), integral_const, probReal_univ, one_smul]
      ring
    have hsplit_R : ∫ ω, (ofRealMat A * R ω * M₂ * R ω).trace ∂P =
        (∫ ω, (ofRealMat A * D * M₂ * R ω).trace ∂P) +
          ∫ ω, (ofRealMat A * (R ω - D) * M₂ * R ω).trace ∂P := by
      have hrew : (fun ω ↦ (ofRealMat A * R ω * M₂ * R ω).trace) =
          fun ω ↦ (ofRealMat A * D * M₂ * R ω).trace +
            (ofRealMat A * (R ω - D) * M₂ * R ω).trace := funext fun ω ↦ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub]; ring
      rw [hrew, integral_add hE1_int hRD_int]
    rw [← hsum_eq, hE1_eq, hsplit_R]
    ring
  exact hmain_split

/-- **Finite-sample two-resolvent trace equation**: for PSD `A`, bounded standardized array `W`,
deterministic `M₂`, and `0 < z.im`,
`‖(1 - J_b) * (n⁻¹ 𝔼[tr(A R M₂ R)]) - n⁻¹ tr(A D M₂ D)‖ ≤ twoResErr p n M₄ ‖A‖ ‖M₂‖ z`,
where `b = detBeta P A W z`, `D = detResolvent P A W z`, and
`J_b = b² * (n⁻¹ * tr(A D A D))`. -/
theorem norm_integral_twoResolventTrace_sub_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (M₂ : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    let b := detBeta P A W z
    let D := detResolvent P A W z
    let J_b := b ^ 2 * (((n : ℂ)⁻¹) * (ofRealMat A * D * ofRealMat A * D).trace)
    ‖(1 - J_b) * (((n : ℂ)⁻¹) *
        ∫ ω, (ofRealMat A * anisotropicResolvent A (W ω) z * M₂ *
          anisotropicResolvent A (W ω) z).trace ∂P) -
      ((n : ℂ)⁻¹) * (ofRealMat A * D * M₂ * D).trace‖ ≤
      twoResErr p n M₄ ‖A‖ ‖M₂‖ z := by
  intro b D J_b
  by_cases hp : p = 0
  · subst hp
    have hM2 : ‖M₂‖ = 0 := by rw [Subsingleton.elim M₂ 0, norm_zero]
    rw [hM2, twoResErr_zero_m2Norm]
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hM4_nn, hK⟩ := m4_and_K_nonneg hW hp ⟨0, hn⟩
  have hb_spec := detBeta_spec hA hW.1.aemeasurable hz
  have hb_norm : ‖b‖ ≤ ‖z‖ / z.im := hb_spec.2.1
  have hD_norm : ‖D‖ ≤ z.im⁻¹ := l2_opNorm_detResolvent_le hA hW.1.aemeasurable hz
  have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
  let y_det : ℂ := ((n : ℂ)⁻¹) * (ofRealMat A * D * ofRealMat A * D).trace
  have hy_det_norm : ‖y_det‖ ≤ ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2 := by
    dsimp only [y_det]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hop : ‖ofRealMat A * D * ofRealMat A * D‖ ≤ ‖A‖ ^ 2 / z.im ^ 2 := by
      have h1 : ‖ofRealMat A * D‖ ≤ ‖A‖ * z.im⁻¹ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hA_op hD_norm (norm_nonneg _) (norm_nonneg _))
      have h2 : ‖ofRealMat A * D * ofRealMat A * D‖ = ‖(ofRealMat A * D) * (ofRealMat A * D)‖ := by
        simp only [Matrix.mul_assoc]
      rw [h2]
      calc ‖(ofRealMat A * D) * (ofRealMat A * D)‖
          ≤ ‖ofRealMat A * D‖ * ‖ofRealMat A * D‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖A‖ * z.im⁻¹) * (‖A‖ * z.im⁻¹) := mul_le_mul h1 h1 (norm_nonneg _) (by positivity)
        _ = ‖A‖ ^ 2 / z.im ^ 2 := by ring
    have htr : ‖(ofRealMat A * D * ofRealMat A * D).trace‖ ≤ (p : ℝ) * (‖A‖ ^ 2 / z.im ^ 2) :=
      (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
    calc (n : ℝ)⁻¹ * ‖(ofRealMat A * D * ofRealMat A * D).trace‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖A‖ ^ 2 / z.im ^ 2)) := by gcongr
      _ = ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2 := by ring
  have hJb_norm : ‖J_b‖ ≤ (‖z‖ / z.im) ^ 2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) := by
    change ‖b ^ 2 * y_det‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb_norm 2) hy_det_norm (norm_nonneg _)
      (by positivity)
  let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
  let Rj : Fin n → Ω → Matrix (Fin p) (Fin p) ℂ := fun j ω ↦
    anisotropicLeaveOneOutResolvent A (W ω) j z
  let v : Fin n → Ω → Fin p → ℂ := fun j ω ↦ anisotropicColVec A (W ω) j
  let β : Fin n → Ω → ℂ := fun j ω ↦ anisotropicBeta A (W ω) j z
  let Xj : Fin n → Ω → ℂ := fun j ω ↦
    ((n : ℂ)⁻¹) * (star (v j ω) ⬝ᵥ ((Rj j ω * M₂ * Rj j ω) *ᵥ v j ω))
  let Yj : Fin n → Ω → ℂ := fun j ω ↦
    ((n : ℂ)⁻¹) * (star (v j ω) ⬝ᵥ ((Rj j ω * (ofRealMat A * D)) *ᵥ v j ω))
  let Zj : Fin n → Ω → ℂ := fun j ω ↦
    ((n : ℂ)⁻¹) * (star (v j ω) ⬝ᵥ ((Rj j ω * M₂ * Rj j ω * ofRealMat A * D) *ᵥ v j ω))
  have hβ_meas : ∀ j : Fin n, AEMeasurable (β j) P := fun j ↦
    aemeasurable_anisotropicBeta hA hW j hz
  let FX : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
    anisotropicResolvent A M z * M₂ * anisotropicResolvent A M z
  have hFX_m : Measurable FX := measurable_matMul.comp
    ((measurable_matMul.comp ((measurable_anisotropicResolvent A z).prodMk measurable_const)).prodMk
      (measurable_anisotropicResolvent A z))
  have hFX_bd : ∀ M, ‖FX M‖ ≤ ‖M₂‖ / z.im ^ 2 := fun M ↦ by
    have hR := l2_opNorm_anisotropicResolvent_le A M hz
    have h1 : ‖FX M‖ ≤ ‖anisotropicResolvent A M z‖ * ‖M₂‖ * ‖anisotropicResolvent A M z‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    calc ‖FX M‖ ≤ z.im⁻¹ * ‖M₂‖ * z.im⁻¹ := h1.trans (by gcongr)
      _ = ‖M₂‖ / z.im ^ 2 := by ring
  let FY : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
    anisotropicResolvent A M z * (ofRealMat A * D)
  have hFY_m : Measurable FY :=
    measurable_matMul.comp ((measurable_anisotropicResolvent A z).prodMk measurable_const)
  have hFY_bd : ∀ M, ‖FY M‖ ≤ ‖A‖ / z.im ^ 2 := fun M ↦ by
    have hR := l2_opNorm_anisotropicResolvent_le A M hz
    have hAD : ‖ofRealMat A * D‖ ≤ ‖A‖ / z.im := by
      have h1 := (Matrix.l2_opNorm_mul (ofRealMat A) D).trans
        (mul_le_mul hA_op hD_norm (norm_nonneg _) (norm_nonneg _))
      simpa [div_eq_mul_inv] using h1
    have h1 := (Matrix.l2_opNorm_mul (anisotropicResolvent A M z) (ofRealMat A * D)).trans
      (mul_le_mul hR hAD (norm_nonneg _) (by positivity))
    calc ‖FY M‖ ≤ z.im⁻¹ * (‖A‖ / z.im) := h1
      _ = ‖A‖ / z.im ^ 2 := by ring
  let FZ : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
    anisotropicResolvent A M z * M₂ * anisotropicResolvent A M z * ofRealMat A * D
  have hFZ_m : Measurable FZ := measurable_matMul.comp
    ((measurable_matMul.comp (hFX_m.prodMk measurable_const)).prodMk measurable_const)
  have hFZ_bd : ∀ M, ‖FZ M‖ ≤ ‖M₂‖ * ‖A‖ / z.im ^ 3 := fun M ↦ by
    have h1 : ‖FZ M‖ ≤ ‖FX M‖ * ‖ofRealMat A‖ * ‖D‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    calc ‖FZ M‖ ≤ (‖M₂‖ / z.im ^ 2) * ‖A‖ * z.im⁻¹ := h1.trans (by have := hFX_bd M; gcongr)
      _ = ‖M₂‖ * ‖A‖ / z.im ^ 3 := by ring
  have hXj_mb : ∀ j, AEMeasurable (Xj j) P ∧
      ∀ ω, ‖Xj j ω‖ ≤ ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖M₂‖ / z.im ^ 2)) :=
    fun j ↦ aemeasurable_colVec_quadForm_and_bound hA hW hFX_m hFX_bd j
  have hYj_mb : ∀ j, AEMeasurable (Yj j) P ∧
      ∀ ω, ‖Yj j ω‖ ≤ ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖A‖ / z.im ^ 2)) :=
    fun j ↦ aemeasurable_colVec_quadForm_and_bound hA hW hFY_m hFY_bd j
  have hZj_mb : ∀ j, AEMeasurable (Zj j) P ∧
      ∀ ω, ‖Zj j ω‖ ≤ ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3)) :=
    fun j ↦ aemeasurable_colVec_quadForm_and_bound hA hW hFZ_m hFZ_bd j
  have hmain_split := twoResolventTrace_split hn hp hA hW M₂ hz
  -- Bound E₁ and each of the 6 per-`j` pieces
  have hE1_bd : ‖((n : ℂ)⁻¹) * ∫ ω, ((ofRealMat A * D * M₂) * (R ω - D)).trace ∂P‖ ≤
      (‖z‖ / z.im) * ‖A‖ * (‖A‖ * ‖M₂‖ / z.im) / ((n : ℝ) * z.im ^ 2) +
        √(betaErrSq p n M₄ ‖A‖ z) *
          √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * (‖A‖ * ‖M₂‖ / z.im) ^ 2 /
              ((n : ℝ) * z.im ^ 4) +
            2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * (‖A‖ * ‖M₂‖ / z.im) / z.im ^ 2) ^ 2) := by
    have hbias := norm_integral_trace_mul_sub_detResolvent_le hn hA hW (ofRealMat A * D * M₂) hz
    have hop : ‖ofRealMat A * D * M₂‖ ≤ ‖A‖ * ‖M₂‖ / z.im := by
      have h1 : ‖ofRealMat A * D * M₂‖ ≤ ‖ofRealMat A‖ * ‖D‖ * ‖M₂‖ :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      calc ‖ofRealMat A * D * M₂‖ ≤ ‖A‖ * z.im⁻¹ * ‖M₂‖ := h1.trans (by gcongr)
        _ = ‖A‖ * ‖M₂‖ / z.im := by ring
    have hβ_nn : 0 ≤ betaErrSq p n M₄ ‖A‖ z := betaErrSq_nonneg hM4_nn hz
    exact hbias.trans (by gcongr)
  have hj_bd : ∀ j : Fin n,
      ‖((n : ℂ)⁻¹) * b * ∫ ω, (ofRealMat A * D * ofRealMat A *
          (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P -
        ∫ ω, (β j ω - b) * Zj j ω ∂P +
        ∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P +
        ∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P +
        ∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P -
        J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
          (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P)‖ ≤
      2 * (‖z‖ / z.im) * ‖A‖ ^ 2 * ‖M₂‖ / ((n : ℝ) * z.im ^ 3) +
      √(betaErrSq p n M₄ ‖A‖ z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3)) ^ 2) / (n : ℝ) +
      (‖M₂‖ / z.im) * (‖z‖ / z.im) * √(quadTraceErrSq p n M₄ ‖A‖ (‖A‖ / z.im) z) +
      (‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) * √(betaErrSq p n M₄ ‖A‖ z) +
      (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) * √(betaErrSq p n M₄ ‖A‖ z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ / z.im ^ 2)) ^ 2) / (n : ℝ) +
      2 * (‖z‖ / z.im) ^ 2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 3 * ‖M₂‖ / ((n : ℝ) * z.im ^ 4) := by
    intro j
    have hβ_sq_int : Integrable (fun ω ↦ ‖β j ω - b‖ ^ 2) P :=
      Integrable.of_bound
        (((hβ_meas j).sub measurable_const.aemeasurable).norm.pow_const 2).aestronglyMeasurable
        ((2 * (‖z‖ / z.im)) ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans
              (by linarith [(norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1, hb_norm])) 2)
    have hβ_sq_bd : ∫ ω, ‖β j ω - b‖ ^ 2 ∂P ≤ betaErrSq p n M₄ ‖A‖ z :=
      integral_norm_anisotropicBeta_sub_detBeta_sq_le hn hA hW j hz
    -- E₂
    have hE2 : ‖((n : ℂ)⁻¹) * b * ∫ ω, (ofRealMat A * D * ofRealMat A *
        (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P‖ ≤
        2 * (‖z‖ / z.im) * ‖A‖ ^ 2 * ‖M₂‖ / ((n : ℝ) * z.im ^ 3) := by
      have hop : ‖ofRealMat A * D * ofRealMat A‖ ≤ ‖A‖ ^ 2 / z.im := by
        have h1 : ‖ofRealMat A * D * ofRealMat A‖ ≤ ‖ofRealMat A‖ * ‖D‖ * ‖ofRealMat A‖ :=
          (Matrix.l2_opNorm_mul _ _).trans <|
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        calc ‖ofRealMat A * D * ofRealMat A‖ ≤ ‖A‖ * z.im⁻¹ * ‖A‖ := h1.trans (by gcongr)
          _ = ‖A‖ ^ 2 / z.im := by ring
      have hint_le : ‖∫ ω, (ofRealMat A * D * ofRealMat A *
          (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P‖ ≤
          2 * (‖A‖ ^ 2 / z.im) * ‖M₂‖ / z.im ^ 2 := by
        simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall fun ω ↦
          (norm_trace_mul_resolvent_mul_resolvent_sub_leaveOneOut_le A (W ω)
            (ofRealMat A * D * ofRealMat A) M₂ j hz).trans (by gcongr))
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      calc (n : ℝ)⁻¹ * ‖b‖ * ‖∫ ω, _ ∂P‖
          ≤ (n : ℝ)⁻¹ * (‖z‖ / z.im) * (2 * (‖A‖ ^ 2 / z.im) * ‖M₂‖ / z.im ^ 2) := by
            gcongr
        _ = 2 * (‖z‖ / z.im) * ‖A‖ ^ 2 * ‖M₂‖ / ((n : ℝ) * z.im ^ 3) := by
            field_simp [hn_pos.ne', hz.ne']
    -- E₃
    have hE3 : ‖∫ ω, (β j ω - b) * Zj j ω ∂P‖ ≤
        √(betaErrSq p n M₄ ‖A‖ z) *
          √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3)) ^ 2) /
          (n : ℝ) := by
      have hZ_sq_int : Integrable (fun ω ↦ ‖Zj j ω‖ ^ 2) P :=
        Integrable.of_bound ((hZj_mb j).1.norm.pow_const 2).aestronglyMeasurable
          ((((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3))) ^ 2)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hZj_mb j).2 ω) 2)
      have hZ_sq_bd : ∫ ω, ‖Zj j ω‖ ^ 2 ∂P ≤
          2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3)) ^ 2 /
            (n : ℝ) ^ 2 := by
        have h1 := integral_norm_colVec_quadForm_sq_le hA hW j hFZ_m (by positivity) hFZ_bd
        have hrew : ∀ ω, ‖Zj j ω‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ *
            ‖star (v j ω) ⬝ᵥ (FZ (zeroColP (W ω) j) *ᵥ v j ω)‖ ^ 2 := fun ω ↦ by
          dsimp only [Zj, FZ, Rj, v]
          rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]; rfl
        simp_rw [hrew]
        rw [integral_const_mul, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have hcs := norm_integral_mul_le_sqrt_mul_sqrt
        ((hβ_meas j).sub measurable_const.aemeasurable) (hZj_mb j).1 hβ_sq_int hZ_sq_int
      calc ‖∫ ω, (β j ω - b) * Zj j ω ∂P‖
          ≤ √(∫ ω, ‖β j ω - b‖ ^ 2 ∂P) * √(∫ ω, ‖Zj j ω‖ ^ 2 ∂P) := hcs
        _ ≤ √(betaErrSq p n M₄ ‖A‖ z) *
              √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3)) ^ 2 /
                (n : ℝ) ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hβ_sq_bd) (Real.sqrt_le_sqrt hZ_sq_bd)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]; ring
    -- E₄
    have hE4 : ‖∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P‖ ≤
        (‖M₂‖ / z.im) * (‖z‖ / z.im) * √(quadTraceErrSq p n M₄ ‖A‖ (‖A‖ / z.im) z) := by
      have hY_sq_int : Integrable (fun ω ↦ ‖Yj j ω - y_det‖ ^ 2) P :=
        Integrable.of_bound
          (((hYj_mb j).1.sub measurable_const.aemeasurable).norm.pow_const 2).aestronglyMeasurable
          ((((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖A‖ / z.im ^ 2)) + ‖y_det‖) ^ 2)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le _ _).trans (add_le_add ((hYj_mb j).2 ω) le_rfl)) 2)
      have hY_sq_bd : ∫ ω, ‖Yj j ω - y_det‖ ^ 2 ∂P ≤
          quadTraceErrSq p n M₄ ‖A‖ (‖A‖ / z.im) z := by
        have h1 := integral_norm_colVec_quadForm_sub_detTrace_sq_le hn hA hW (ofRealMat A * D) j hz
        have hAD_op : ‖ofRealMat A * D‖ ≤ ‖A‖ / z.im := by
          have h2 := (Matrix.l2_opNorm_mul (ofRealMat A) D).trans
            (mul_le_mul hA_op hD_norm (norm_nonneg _) (norm_nonneg _))
          simpa [div_eq_mul_inv] using h2
        have h1' : ∫ ω, ‖Yj j ω - y_det‖ ^ 2 ∂P ≤
            quadTraceErrSq p n M₄ ‖A‖ ‖ofRealMat A * D‖ z := by
          simpa only [Yj, y_det, Rj, v, D, Matrix.mul_assoc] using h1
        refine h1'.trans ?_
        rw [quadTraceErrSq_def, quadTraceErrSq_def]
        have hβ_nn : 0 ≤ betaErrSq p n M₄ ‖A‖ z := betaErrSq_nonneg hM4_nn hz
        gcongr
      have hpt : ∀ ω, ‖(β j ω * Xj j ω) * β j ω * (Yj j ω - y_det)‖ ≤
          ((‖M₂‖ / z.im) * (‖z‖ / z.im)) * ‖Yj j ω - y_det‖ := fun ω ↦ by
        rw [norm_mul, norm_mul]
        have hβX : ‖β j ω * Xj j ω‖ ≤ ‖M₂‖ / z.im := by
          have h1 := norm_anisotropicBeta_mul_colVec_quadForm_le A (W ω) M₂ j hz
          dsimp only [β, Xj, v, Rj]
          simpa only [mul_comm (anisotropicBeta A (W ω) j z), mul_assoc] using h1
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hβX (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
            (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      have hnorm_int : Integrable (fun ω ↦ ‖(β j ω * Xj j ω) * β j ω * (Yj j ω - y_det)‖) P :=
        Integrable.of_bound
          ((((hβ_meas j).mul (hXj_mb j).1).mul (hβ_meas j)).mul
            ((hYj_mb j).1.sub measurable_const.aemeasurable)).norm.aestronglyMeasurable
          (((‖M₂‖ / z.im) * (‖z‖ / z.im)) *
            (((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖A‖ / z.im ^ 2)) + ‖y_det‖))
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (hpt ω).trans (mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (add_le_add ((hYj_mb j).2 ω) le_rfl)) (by positivity)))
      have hY_n_int : Integrable (fun ω ↦ ‖Yj j ω - y_det‖) P :=
        Integrable.of_bound
          ((hYj_mb j).1.sub measurable_const.aemeasurable).norm.aestronglyMeasurable
          (((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖A‖ / z.im ^ 2)) + ‖y_det‖)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (norm_sub_le _ _).trans (add_le_add ((hYj_mb j).2 ω) le_rfl))
      calc ‖∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P‖
          ≤ ∫ ω, ‖(β j ω * Xj j ω) * β j ω * (Yj j ω - y_det)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ((‖M₂‖ / z.im) * (‖z‖ / z.im)) * ‖Yj j ω - y_det‖ ∂P :=
            integral_mono hnorm_int (hY_n_int.const_mul _) hpt
        _ = ((‖M₂‖ / z.im) * (‖z‖ / z.im)) * ∫ ω, ‖Yj j ω - y_det‖ ∂P := integral_const_mul _ _
        _ ≤ ((‖M₂‖ / z.im) * (‖z‖ / z.im)) * √(∫ ω, ‖Yj j ω - y_det‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left
              (integral_norm_le_sqrt_integral_sq ((hYj_mb j).1.sub measurable_const.aemeasurable)
                hY_sq_int)
              (by positivity)
        _ ≤ (‖M₂‖ / z.im) * (‖z‖ / z.im) * √(quadTraceErrSq p n M₄ ‖A‖ (‖A‖ / z.im) z) := by
            gcongr
    -- E₅
    have hE5 : ‖∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P‖ ≤
        (‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) *
          √(betaErrSq p n M₄ ‖A‖ z) := by
      have hpt : ∀ ω, ‖(β j ω * Xj j ω) * (β j ω - b) * y_det‖ ≤
          ((‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2)) * ‖β j ω - b‖ := fun ω ↦ by
        rw [norm_mul, norm_mul]
        have hβX : ‖β j ω * Xj j ω‖ ≤ ‖M₂‖ / z.im := by
          have h1 := norm_anisotropicBeta_mul_colVec_quadForm_le A (W ω) M₂ j hz
          dsimp only [β, Xj, v, Rj]
          simpa only [mul_comm (anisotropicBeta A (W ω) j z), mul_assoc] using h1
        calc ‖β j ω * Xj j ω‖ * ‖β j ω - b‖ * ‖y_det‖
            = ‖β j ω * Xj j ω‖ * ‖y_det‖ * ‖β j ω - b‖ := by ring
          _ ≤ (‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) * ‖β j ω - b‖ := by
              gcongr
      have hnorm_int : Integrable (fun ω ↦ ‖(β j ω * Xj j ω) * (β j ω - b) * y_det‖) P :=
        Integrable.of_bound
          ((((hβ_meas j).mul (hXj_mb j).1).mul
            ((hβ_meas j).sub measurable_const.aemeasurable)).mul_const
              y_det).norm.aestronglyMeasurable
          (((‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2)) * (2 * (‖z‖ / z.im)))
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (hpt ω).trans (mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (by
                linarith [(norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1, hb_norm]))
              (by positivity)))
      have hβ_n_int : Integrable (fun ω ↦ ‖β j ω - b‖) P :=
        Integrable.of_bound
          ((hβ_meas j).sub measurable_const.aemeasurable).norm.aestronglyMeasurable
          (2 * (‖z‖ / z.im)) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (norm_sub_le _ _).trans (by
              linarith [(norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1, hb_norm]))
      calc ‖∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P‖
          ≤ ∫ ω, ‖(β j ω * Xj j ω) * (β j ω - b) * y_det‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ((‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2)) *
              ‖β j ω - b‖ ∂P := integral_mono hnorm_int (hβ_n_int.const_mul _) hpt
        _ = ((‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2)) *
              ∫ ω, ‖β j ω - b‖ ∂P := integral_const_mul _ _
        _ ≤ ((‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2)) *
              √(∫ ω, ‖β j ω - b‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left
              (integral_norm_le_sqrt_integral_sq ((hβ_meas j).sub measurable_const.aemeasurable)
                hβ_sq_int)
              (by positivity)
        _ ≤ (‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) *
              √(betaErrSq p n M₄ ‖A‖ z) := by gcongr
    -- E₆
    have hE6 : ‖∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P‖ ≤
        (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) * √(betaErrSq p n M₄ ‖A‖ z) *
          √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ / z.im ^ 2)) ^ 2) / (n : ℝ) := by
      have hX_sq_int : Integrable (fun ω ↦ ‖Xj j ω‖ ^ 2) P :=
        Integrable.of_bound ((hXj_mb j).1.norm.pow_const 2).aestronglyMeasurable
          ((((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * (‖M₂‖ / z.im ^ 2))) ^ 2)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hXj_mb j).2 ω) 2)
      have hX_sq_bd : ∫ ω, ‖Xj j ω‖ ^ 2 ∂P ≤
          2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ / z.im ^ 2)) ^ 2 / (n : ℝ) ^ 2 := by
        have h1 := integral_norm_colVec_quadForm_sq_le hA hW j hFX_m (by positivity) hFX_bd
        have hrew : ∀ ω, ‖Xj j ω‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ *
            ‖star (v j ω) ⬝ᵥ (FX (zeroColP (W ω) j) *ᵥ v j ω)‖ ^ 2 := fun ω ↦ by
          dsimp only [Xj, FX, Rj, v]
          rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]; rfl
        simp_rw [hrew]
        rw [integral_const_mul, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have hfac : ∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P =
          (b * y_det) * ∫ ω, (β j ω - b) * Xj j ω ∂P := by
        have hrew : (fun ω ↦ b * (β j ω - b) * Xj j ω * y_det) =
            fun ω ↦ (b * y_det) * ((β j ω - b) * Xj j ω) := funext fun ω ↦ by ring
        rw [hrew, integral_const_mul]
      rw [hfac, norm_mul, norm_mul]
      have hcs := norm_integral_mul_le_sqrt_mul_sqrt
        ((hβ_meas j).sub measurable_const.aemeasurable) (hXj_mb j).1 hβ_sq_int hX_sq_int
      calc ‖b‖ * ‖y_det‖ * ‖∫ ω, (β j ω - b) * Xj j ω ∂P‖
          ≤ (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) *
              (√(∫ ω, ‖β j ω - b‖ ^ 2 ∂P) * √(∫ ω, ‖Xj j ω‖ ^ 2 ∂P)) :=
            mul_le_mul (mul_le_mul hb_norm hy_det_norm (norm_nonneg _) (by positivity)) hcs
              (norm_nonneg _) (by positivity)
        _ ≤ (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) *
              (√(betaErrSq p n M₄ ‖A‖ z) *
                √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ / z.im ^ 2)) ^ 2 /
                  (n : ℝ) ^ 2)) := by
            gcongr
        _ = _ := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]; ring
    -- E₇
    have hE7 : ‖J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
        (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P)‖ ≤
        2 * (‖z‖ / z.im) ^ 2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 3 * ‖M₂‖ / ((n : ℝ) * z.im ^ 4) := by
      have hint_le : ‖∫ ω, (ofRealMat A *
          (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P‖ ≤ 2 * ‖A‖ * ‖M₂‖ / z.im ^ 2 := by
        simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall fun ω ↦
          (norm_trace_mul_resolvent_mul_resolvent_sub_leaveOneOut_le A (W ω) (ofRealMat A) M₂ j
            hz).trans (by gcongr))
      rw [norm_mul J_b, norm_mul ((n : ℂ)⁻¹), norm_inv, Complex.norm_natCast]
      calc ‖J_b‖ * ((n : ℝ)⁻¹ * ‖∫ ω, _ ∂P‖)
          ≤ ((‖z‖ / z.im) ^ 2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2)) *
              ((n : ℝ)⁻¹ * (2 * ‖A‖ * ‖M₂‖ / z.im ^ 2)) :=
            mul_le_mul hJb_norm (mul_le_mul_of_nonneg_left hint_le (by positivity))
              (by positivity) (by positivity)
        _ = 2 * (‖z‖ / z.im) ^ 2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 3 * ‖M₂‖ /
              ((n : ℝ) * z.im ^ 4) := by field_simp [hn_pos.ne', hz.ne']
    -- Triangle inequality for the 6 pieces
    calc ‖_‖
        ≤ ‖((n : ℂ)⁻¹) * b * ∫ ω, (ofRealMat A * D * ofRealMat A *
              (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P‖ +
          ‖∫ ω, (β j ω - b) * Zj j ω ∂P‖ +
          ‖∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P‖ +
          ‖∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P‖ +
          ‖∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P‖ +
          ‖J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
              (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P)‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact norm_sub_le _ _
      _ ≤ _ := by linarith [hE2, hE3, hE4, hE5, hE6, hE7]
  -- Assemble the full bound
  rw [hmain_split]
  refine (norm_add_le _ _).trans ?_
  have hsum_bd : ‖((n : ℂ)⁻¹) * ∑ j : Fin n,
      (((n : ℂ)⁻¹) * b * ∫ ω, (ofRealMat A * D * ofRealMat A *
          (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P -
        ∫ ω, (β j ω - b) * Zj j ω ∂P +
        ∫ ω, (β j ω * Xj j ω) * β j ω * (Yj j ω - y_det) ∂P +
        ∫ ω, (β j ω * Xj j ω) * (β j ω - b) * y_det ∂P +
        ∫ ω, b * (β j ω - b) * Xj j ω * y_det ∂P -
        J_b * (((n : ℂ)⁻¹) * ∫ ω, (ofRealMat A *
          (R ω * M₂ * R ω - Rj j ω * M₂ * Rj j ω)).trace ∂P))‖ ≤
      2 * (‖z‖ / z.im) * ‖A‖ ^ 2 * ‖M₂‖ / ((n : ℝ) * z.im ^ 3) +
      √(betaErrSq p n M₄ ‖A‖ z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ * ‖A‖ / z.im ^ 3)) ^ 2) / (n : ℝ) +
      (‖M₂‖ / z.im) * (‖z‖ / z.im) * √(quadTraceErrSq p n M₄ ‖A‖ (‖A‖ / z.im) z) +
      (‖M₂‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) * √(betaErrSq p n M₄ ‖A‖ z) +
      (‖z‖ / z.im) * (((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 / z.im ^ 2) * √(betaErrSq p n M₄ ‖A‖ z) *
        √(2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * (‖M₂‖ / z.im ^ 2)) ^ 2) / (n : ℝ) +
      2 * (‖z‖ / z.im) ^ 2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 3 * ‖M₂‖ / ((n : ℝ) * z.im ^ 4) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      hj_bd j)) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  rw [twoResErr_def]
  linarith [hE1_bd, hsum_bd]

end TwoResolventTraceEquation

end ProbabilityTheory
