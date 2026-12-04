/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeCorrection
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.BilinearResolvent
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.QuadFormMoments

/-!
# Leave-One-Out Resolvent Quadratic-Form Moments and `δ_j` Concentration

This file establishes the deterministic leave-one-out Ward bounds and the reusable quadratic-form
`L²` and `L⁴` moment estimates needed for the finite-sample two-resolvent trace equation and the
Bai–Silverstein `O(n⁻¹)` edge expansion:

* `ProbabilityTheory.norm_anisotropicBeta_mul_colVec_quadForm_le`: deterministic Ward bound
  `‖n⁻¹ β_j (v_jᴴ R_{(j)} B R_{(j)} v_j)‖ ≤ ‖B‖ / z.im`.
* `ProbabilityTheory.norm_trace_mul_resolvent_mul_resolvent_sub_leaveOneOut_le`: deterministic
  leave-one-out bound `‖tr(L (R M₂ R - R_{(j)} M₂ R_{(j)}))‖ ≤ 2 ‖L‖ ‖M₂‖ / z.im²`.
* `ProbabilityTheory.integral_colVec_quadForm_eq_integral_trace`,
  `ProbabilityTheory.integral_norm_colVec_quadForm_sub_trace_sq_le`,
  `ProbabilityTheory.integral_norm_colVec_quadForm_sq_le`, and
  `ProbabilityTheory.integral_norm_colVec_quadForm_sub_trace_pow_four_le`: reusable expectation,
  variance, second-moment, and fourth-moment bounds for leave-one-out quadratic forms
  `v_jᴴ F(W_{-j}) v_j`.
* `ProbabilityTheory.integral_norm_colVec_quadForm_sub_detTrace_sq_le`: `L²` concentration of
  `n⁻¹ v_jᴴ R_{(j)} C v_j` around `n⁻¹ tr(A D C)`.
* `ProbabilityTheory.integral_norm_anisotropicDelta_pow_four_le`: `L⁴` moment bound for
  `δ_j = γ_j - n⁻¹ 𝔼[tr(A R)]`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix ComplexConjugate BigOperators MatrixOrder
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ProbabilityTheory

/-! ### Deterministic leave-one-out quadratic-form and two-resolvent bounds -/

section DeterministicLeaveOneOut

variable {p n : ℕ}

/-- Deterministic Ward-identity bound for the leave-one-out quadratic form weighted by `β_j`:
`‖n⁻¹ β_j (v_jᴴ R_{(j)} B R_{(j)} v_j)‖ ≤ ‖B‖ / z.im`. -/
theorem norm_anisotropicBeta_mul_colVec_quadForm_le (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin p) ℂ) (j : Fin n)
    {z : ℂ} (hz : 0 < z.im) :
    ‖((n : ℂ)⁻¹) * anisotropicBeta A W j z *
        (star (anisotropicColVec A W j) ⬝ᵥ
          ((anisotropicLeaveOneOutResolvent A W j z * B *
              anisotropicLeaveOneOutResolvent A W j z) *ᵥ anisotropicColVec A W j))‖ ≤
      ‖B‖ / z.im := by
  have h1 := norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A W B j hz
  rw [mul_sub, Matrix.trace_sub,
    trace_mul_anisotropicResolvent_sub_leaveOneOut A W B j hz.ne'] at h1
  simpa [neg_mul] using h1

/-- Deterministic leave-one-out perturbation bound for a two-resolvent trace:
`‖tr(L (R M₂ R - R_{(j)} M₂ R_{(j)}))‖ ≤ 2 ‖L‖ ‖M₂‖ / z.im²`. -/
theorem norm_trace_mul_resolvent_mul_resolvent_sub_leaveOneOut_le (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (L M₂ : Matrix (Fin p) (Fin p) ℂ) (j : Fin n)
    {z : ℂ} (hz : 0 < z.im) :
    ‖(L * (anisotropicResolvent A W z * M₂ * anisotropicResolvent A W z -
        anisotropicLeaveOneOutResolvent A W j z * M₂ *
          anisotropicLeaveOneOutResolvent A W j z)).trace‖ ≤
      2 * ‖L‖ * ‖M₂‖ / z.im ^ 2 := by
  set R := anisotropicResolvent A W z
  set Rj := anisotropicLeaveOneOutResolvent A W j z
  have hdiff : R * M₂ * R - Rj * M₂ * Rj = (R - Rj) * (M₂ * R) + (Rj * M₂) * (R - Rj) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [hdiff, Matrix.mul_add, Matrix.trace_add]
  have h1 : (L * ((R - Rj) * (M₂ * R))).trace = (M₂ * R * L * (R - Rj)).trace := by
    rw [← Matrix.mul_assoc L, Matrix.trace_mul_comm, ← Matrix.mul_assoc (M₂ * R) L (R - Rj)]
  have h2 : (L * ((Rj * M₂) * (R - Rj))).trace = (L * Rj * M₂ * (R - Rj)).trace := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2]
  have hR_op : ‖R‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A W hz
  have hRj_op : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP W j) hz
  have hb1 : ‖(M₂ * R * L * (R - Rj)).trace‖ ≤ ‖L‖ * ‖M₂‖ / z.im ^ 2 := by
    refine (norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A W (M₂ * R * L) j hz).trans ?_
    have hop : ‖M₂ * R * L‖ ≤ ‖M₂‖ * z.im⁻¹ * ‖L‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hR_op (norm_nonneg M₂)))
          (norm_nonneg L)
    calc ‖M₂ * R * L‖ / z.im ≤ (‖M₂‖ * z.im⁻¹ * ‖L‖) / z.im := by gcongr
      _ = ‖L‖ * ‖M₂‖ / z.im ^ 2 := by field_simp [hz.ne']
  have hb2 : ‖(L * Rj * M₂ * (R - Rj)).trace‖ ≤ ‖L‖ * ‖M₂‖ / z.im ^ 2 := by
    refine (norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A W (L * Rj * M₂) j hz).trans ?_
    have hop : ‖L * Rj * M₂‖ ≤ ‖L‖ * z.im⁻¹ * ‖M₂‖ :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hRj_op (norm_nonneg L)))
          (norm_nonneg M₂)
    calc ‖L * Rj * M₂‖ / z.im ≤ (‖L‖ * z.im⁻¹ * ‖M₂‖) / z.im := by gcongr
      _ = ‖L‖ * ‖M₂‖ / z.im ^ 2 := by field_simp [hz.ne']
  calc ‖(M₂ * R * L * (R - Rj)).trace + (L * Rj * M₂ * (R - Rj)).trace‖
      ≤ ‖(M₂ * R * L * (R - Rj)).trace‖ + ‖(L * Rj * M₂ * (R - Rj)).trace‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖M₂‖ / z.im ^ 2 + ‖L‖ * ‖M₂‖ / z.im ^ 2 := add_le_add hb1 hb2
    _ = 2 * ‖L‖ * ‖M₂‖ / z.im ^ 2 := by ring

end DeterministicLeaveOneOut

/-! ### Reusable leave-one-out quadratic-form moment lemmas -/

section QuadFormFrobeniusHelper

open scoped Matrix.Norms.Frobenius

private lemma quadform_sub_trace_sq_le_of_sum_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {M₄ C : ℝ}
    {X : Fin p → Ω → ℂ} {M : Ω → Matrix (Fin p) (Fin p) ℂ}
    (hM_meas : AEMeasurable M P) (hMX : IndepFun M (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = 1) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M₄)
    (hM4 : 0 ≤ M₄) (hC : 0 ≤ C) (hsum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖M ω i k‖ ^ 2 ≤ C) :
    Integrable (fun ω ↦
        ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (1 : ℝ) * (M ω).trace‖ ^ 2) P ∧
      ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (1 : ℝ) * (M ω).trace‖ ^ 2 ∂P ≤
        2 * M₄ * C := by
  have hfrob : ∀ᵐ ω ∂P, ‖M ω‖ ^ 2 ≤ C := .of_forall fun ω ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp_rw [Complex.normSq_eq_norm_sq]
    exact hsum ω
  exact ⟨integrable_norm_star_dotProduct_mulVec_sub_trace_sq_of_indepFun
      hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hfrob,
    integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun
      hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hfrob⟩

end QuadFormFrobeniusHelper

section LeaveOneOutQuadForms

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Matrix multiplication on `p × p` complex matrices is measurable. -/
theorem measurable_matMul {p : ℕ} :
    Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × Matrix (Fin p) (Fin p) ℂ ↦ q.1 * q.2) := by
  refine Measurable.of_eval_matrix _ fun i k ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun l _ ↦
    (Matrix.measurable_apply.comp measurable_fst).mul
      (Matrix.measurable_apply.comp measurable_snd)

private lemma col_complex_props {p n : ℕ} {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄) (j : Fin n) :
    let Xj : Fin p → Ω → ℂ := fun i ω ↦ (W ω i j : ℂ)
    iIndepFun Xj P ∧
      (∀ i, MemLp (Xj i) 4 P) ∧
      (∀ i, ∫ ω, Xj i ω ∂P = 0) ∧
      (∀ i, ∫ ω, ‖Xj i ω‖ ^ 2 ∂P = 1) ∧
      (∀ i, ∫ ω, ‖Xj i ω‖ ^ 4 ∂P ≤ M₄) := by
  intro Xj
  refine ⟨iIndepFun_col_complex hW.1 j, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hm : AEMeasurable (Xj i) P :=
      Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry i j)
    refine MemLp.of_bound hm.aestronglyMeasurable K (.of_forall fun ω ↦ ?_)
    simpa [Xj, Complex.norm_real, Real.norm_eq_abs] using hW.2 ω i j
  · have hint : Integrable (fun ω ↦ W ω i j) P :=
      Integrable.of_bound (hW.1.aemeasurable_entry i j).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hW.2 ω i j)
    simpa [Xj, hW.1.integral_entry i j] using Complex.ofRealCLM.integral_comp_comm hint
  · simpa [Xj, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hW.1.integral_sq_entry i j
  · have hpow : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    simpa [Xj, Complex.norm_real, Real.norm_eq_abs, hpow] using
      hW.1.integral_pow_four_entry_le i j

omit [IsProbabilityMeasure P] in
private lemma col_real_iIndepFun {p n : ℕ} {M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsStandardizedFourthMomentMatrix W P M₄) (j : Fin n) :
    iIndepFun (fun (i : Fin p) ω ↦ W ω i j) P :=
  hW.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)

private lemma ofRealMat_cfc_sqrt_conjTranspose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (ofRealMat (CFC.sqrt A))ᴴ = ofRealMat (CFC.sqrt A) := by
  rw [← ofRealMat_conjTranspose]
  exact congrArg ofRealMat (by
    simpa [Matrix.IsHermitian] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)

private lemma l2_opNorm_sqrt_mul_mul_sqrt_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) {B : Matrix (Fin p) (Fin p) ℂ} {C_F : ℝ}
    (hB : ‖B‖ ≤ C_F) :
    ‖ofRealMat (CFC.sqrt A) * B * ofRealMat (CFC.sqrt A)‖ ≤ ‖A‖ * C_F := by
  let S := ofRealMat (CFC.sqrt A)
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  have h1 : ‖S * B * S‖ ≤ ‖S‖ * ‖B‖ * ‖S‖ :=
    (Matrix.l2_opNorm_mul _ _).trans <|
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
  calc ‖S * B * S‖ ≤ ‖S‖ * ‖B‖ * ‖S‖ := h1
    _ ≤ ‖S‖ * C_F * ‖S‖ := by gcongr
    _ = ‖S‖ ^ 2 * C_F := by ring
    _ ≤ ‖A‖ * C_F := mul_le_mul_of_nonneg_right hS_sq_le ((norm_nonneg B).trans hB)

/-- Deterministic quadratic-form bound `‖v_jᴴ B v_j‖ ≤ p K² (‖A‖ C_F)` when `|W_{ij}| ≤ K`
and `‖B‖ ≤ C_F`. -/
theorem norm_colVec_quadForm_le {p n : ℕ} {K C_F : ℝ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (W : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin p) ℂ)
    (j : Fin n) (hW : ∀ i : Fin p, |W i j| ≤ K) (hB : ‖B‖ ≤ C_F) :
    ‖star (anisotropicColVec A W j) ⬝ᵥ (B *ᵥ anisotropicColVec A W j)‖ ≤
      (p : ℝ) * K ^ 2 * (‖A‖ * C_F) := by
  let S := ofRealMat (CFC.sqrt A)
  have hv : anisotropicColVec A W j = S *ᵥ fun i ↦ (W i j : ℂ) :=
    anisotropicColVec_eq_mulVec A W j
  have hop : ‖S * B * S‖ ≤ ‖A‖ * C_F := l2_opNorm_sqrt_mul_mul_sqrt_le hA hB
  let xE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 fun i ↦ (W i j : ℂ)
  have hxE_sq : ‖xE‖ ^ 2 ≤ (p : ℝ) * K ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin p, ‖(W i j : ℂ)‖ ^ 2
        ≤ ∑ _i : Fin p, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa [Complex.norm_real, Real.norm_eq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (hW i) 2
      _ = (p : ℝ) * K ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hinner : star (anisotropicColVec A W j) ⬝ᵥ (B *ᵥ anisotropicColVec A W j) =
      ⟪xE, (S * B * S).toEuclideanLin xE⟫_ℂ := by
    rw [hv, Matrix.star_mulVec, ofRealMat_cfc_sqrt_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp [S, xE, PiLp.inner_apply, dotProduct, RCLike.star_def, mul_comm, Matrix.mul_assoc]
  calc ‖star (anisotropicColVec A W j) ⬝ᵥ (B *ᵥ anisotropicColVec A W j)‖
      = ‖⟪xE, (S * B * S).toEuclideanLin xE⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖xE‖ * ‖(S * B * S).toEuclideanLin xE‖ := norm_inner_le_norm _ _
    _ ≤ ‖xE‖ * (‖S * B * S‖ * ‖xE‖) := by gcongr; exact (S * B * S).l2_opNorm_mulVec xE
    _ = ‖xE‖ ^ 2 * ‖S * B * S‖ := by ring
    _ ≤ ((p : ℝ) * K ^ 2) * (‖A‖ * C_F) :=
        mul_le_mul hxE_sq hop (norm_nonneg _) (by positivity)

private lemma measurable_sqrt_mul_mul_sqrt {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ} (hF_meas : Measurable F) :
    Measurable (fun M ↦ ofRealMat (CFC.sqrt A) * F M * ofRealMat (CFC.sqrt A)) :=
  measurable_matMul.comp
    ((measurable_matMul.comp (measurable_const.prodMk hF_meas)).prodMk measurable_const)

/-- Expectation identity `𝔼[v_jᴴ F(W_{-j}) v_j] = 𝔼[tr(Aℂ F(W_{-j}))]` for a measurable
operator-norm-bounded leave-one-out matrix `F`. -/
theorem integral_colVec_quadForm_eq_integral_trace {p n : ℕ} {K M₄ C_F : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n) {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ}
    (hF_meas : Measurable F) (hF_bdd : ∀ M, ‖F M‖ ≤ C_F) :
    ∫ ω, star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) ∂P =
      ∫ ω, (ofRealMat A * F (zeroColP (W ω) j)).trace ∂P := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  let S := ofRealMat (CFC.sqrt A)
  let Mfn : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦ S * F M * S
  have hMfn_meas : Measurable Mfn := measurable_sqrt_mul_mul_sqrt A hF_meas
  let M : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ Mfn (zeroColP (W ω) j)
  have hM_meas : AEMeasurable M P :=
    hMfn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hMX : IndepFun M (fun ω i ↦ W ω i j) P :=
    (indepFun_zeroCol_col hW.1 j).comp hMfn_meas measurable_id
  have hM_entry : ∀ ω i k, ‖M ω i k‖ ≤ ‖A‖ * C_F := fun ω i k ↦
    (norm_entry_le_l2_opNorm (M ω) i k).trans
      (l2_opNorm_sqrt_mul_mul_sqrt_le hA (hF_bdd (zeroColP (W ω) j)))
  have hEq := integral_star_dotProduct_mulVec_eq_integral_trace
    (col_real_iIndepFun hW.1 j) (fun i ↦ hW.1.aemeasurable_entry i j)
    (fun ω i ↦ hW.2 ω i j) (fun i ↦ hW.1.integral_entry i j)
    (fun i ↦ hW.1.integral_sq_entry i j) hM_meas hMX hM_entry
  have hlhs : ∀ ω, star (anisotropicColVec A (W ω) j) ⬝ᵥ
      (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) =
      star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (W ω i j : ℂ)) := fun ω ↦ by
    have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ (W ω i j : ℂ) :=
      anisotropicColVec_eq_mulVec A (W ω) j
    rw [hv, Matrix.star_mulVec, ofRealMat_cfc_sqrt_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hrhs : ∀ ω, (M ω).trace = (ofRealMat A * F (zeroColP (W ω) j)).trace := fun ω ↦ by
    dsimp only [M, Mfn]; rw [Matrix.trace_mul_cycle, ofRealMat_cfc_sqrt_mul_self hA]
  simpa only [hlhs, hrhs] using hEq

/-- `L²` centering bound for a leave-one-out quadratic form `v_jᴴ F(W_{-j}) v_j`:
`𝔼[‖v_jᴴ F(W_{-j}) v_j - tr(Aℂ F(W_{-j}))‖²] ≤ 2 M₄ p (‖A‖ C_F)²`. -/
theorem integral_norm_colVec_quadForm_sub_trace_sq_le {p n : ℕ} {K M₄ C_F : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n) {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ}
    (hF_meas : Measurable F) (_hCF : 0 ≤ C_F) (hF_bdd : ∀ M, ‖F M‖ ≤ C_F) :
    ∫ ω, ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
          (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) -
        (ofRealMat A * F (zeroColP (W ω) j)).trace‖ ^ 2 ∂P ≤
      2 * M₄ * (p : ℝ) * (‖A‖ * C_F) ^ 2 := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ j)
  let Mfn : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ :=
    fun M ↦ ofRealMat (CFC.sqrt A) * F M * ofRealMat (CFC.sqrt A)
  have hMfn_meas : Measurable Mfn := measurable_sqrt_mul_mul_sqrt A hF_meas
  let M : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ Mfn (zeroColP (W ω) j)
  have hM_meas : AEMeasurable M P :=
    hMfn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hofRealVec_meas : Measurable (fun v : Fin p → ℝ ↦ fun i : Fin p ↦ (v i : ℂ)) :=
    measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
  have hMX : IndepFun M (fun ω i ↦ (W ω i j : ℂ)) P :=
    (indepFun_zeroCol_col hW.1 j).comp hMfn_meas hofRealVec_meas
  have hM_sum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖M ω i k‖ ^ 2 ≤ (p : ℝ) * (‖A‖ * C_F) ^ 2 :=
    fun ω ↦ by
      have hop : ‖M ω‖ ≤ ‖A‖ * C_F :=
        l2_opNorm_sqrt_mul_mul_sqrt_le hA (hF_bdd (zeroColP (W ω) j))
      refine (sum_norm_sq_le_card_mul_l2_opNorm_sq (M ω)).trans ?_
      simpa [Fintype.card_fin] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop 2) (Nat.cast_nonneg p)
  obtain ⟨hX_indep, hX_mem, hX_mean, hX_var, hX_m4⟩ := col_complex_props hW j
  obtain ⟨_, hbd⟩ := quadform_sub_trace_sq_le_of_sum_norm hM_meas hMX hX_indep hX_mem
    hX_mean hX_var hX_m4 hM4_nn (by positivity) hM_sum
  have hrew : ∀ ω, star (anisotropicColVec A (W ω) j) ⬝ᵥ
      (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) -
      (ofRealMat A * F (zeroColP (W ω) j)).trace =
      star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (W ω i j : ℂ)) -
        (1 : ℝ) * (M ω).trace := fun ω ↦ by
    have hv := anisotropicColVec_eq_mulVec A (W ω) j
    have htr : (M ω).trace = (ofRealMat A * F (zeroColP (W ω) j)).trace := by
      dsimp only [M, Mfn]; rw [Matrix.trace_mul_cycle, ofRealMat_cfc_sqrt_mul_self hA]
    rw [hv, Matrix.star_mulVec, ofRealMat_cfc_sqrt_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, htr, Complex.ofReal_one, one_mul]
  simpa only [hrew, mul_assoc] using hbd

/-- For a bounded standardized array on a probability space with `p ≠ 0`, both `M₄` and `K` are
nonnegative. -/
theorem m4_and_K_nonneg {p n : ℕ} {K M₄ : ℝ} {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW : IsBoundedStandardizedArray W P K M₄) (hp : p ≠ 0) (j : Fin n) :
    0 ≤ M₄ ∧ 0 ≤ K := by
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : P Set.univ = 1 := measure_univ
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀, _⟩ := hne
  exact ⟨(integral_nonneg fun _ ↦ by positivity).trans
      (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ j),
    (abs_nonneg (W ω₀ ⟨0, Nat.pos_of_ne_zero hp⟩ j)).trans (hW.2 ω₀ _ _)⟩

/-- Second-moment bound for an uncentered leave-one-out quadratic form `v_jᴴ F(W_{-j}) v_j` with
no `K` dependence: `𝔼[‖v_jᴴ F(W_{-j}) v_j‖²] ≤ 2 (2 M₄ p + p²) (‖A‖ C_F)²`. -/
theorem integral_norm_colVec_quadForm_sq_le {p n : ℕ} {K M₄ C_F : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n) {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ}
    (hF_meas : Measurable F) (hCF : 0 ≤ C_F) (hF_bdd : ∀ M, ‖F M‖ ≤ C_F) :
    ∫ ω, ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)‖ ^ 2 ∂P ≤
      2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * C_F) ^ 2 := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct]
  obtain ⟨hM4_nn, hK⟩ := m4_and_K_nonneg hW hp j
  let qf : Ω → ℂ := fun ω ↦ star (anisotropicColVec A (W ω) j) ⬝ᵥ
    (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)
  let tr : Ω → ℂ := fun ω ↦ (ofRealMat A * F (zeroColP (W ω) j)).trace
  have htr_le : ∀ ω, ‖tr ω‖ ≤ (p : ℝ) * (‖A‖ * C_F) := fun ω ↦ by
    have hop : ‖ofRealMat A * F (zeroColP (W ω) j)‖ ≤ ‖A‖ * C_F :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul (l2_opNorm_ofRealMat_le A) (hF_bdd _) (norm_nonneg _) (norm_nonneg A)
    calc ‖(ofRealMat A * F (zeroColP (W ω) j)).trace‖
        ≤ ∑ i : Fin p, ‖(ofRealMat A * F (zeroColP (W ω) j)) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin p, ‖A‖ * C_F := Finset.sum_le_sum fun i _ ↦
          (norm_entry_le_l2_opNorm _ i i).trans hop
      _ = (p : ℝ) * (‖A‖ * C_F) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hqf_meas : AEMeasurable qf P := by
    let S := ofRealMat (CFC.sqrt A)
    have hM : AEMeasurable (fun ω ↦ S * F (zeroColP (W ω) j) * S) P :=
      (measurable_sqrt_mul_mul_sqrt A hF_meas).comp_aemeasurable
        ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hrew : qf = fun ω ↦ ∑ i : Fin p, ∑ k : Fin p,
        (W ω i j : ℂ) * ((S * F (zeroColP (W ω) j) * S) i k * (W ω k j : ℂ)) := funext fun ω ↦ by
      dsimp only [qf]
      have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ (W ω i j : ℂ) :=
        anisotropicColVec_eq_mulVec A (W ω) j
      rw [hv, Matrix.star_mulVec, ofRealMat_cfc_sqrt_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp [S, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hrew]
    refine Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry i j)).mul
      (((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hM).mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry k j)))
  have htr_meas : AEMeasurable tr P := by
    have h1 : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ (ofRealMat A * F M).trace) :=
      Finset.measurable_sum _ fun i _ ↦
        Matrix.measurable_apply.comp
          (measurable_matMul.comp (measurable_const.prodMk hF_meas))
    exact h1.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hqf_bdd : ∀ ω, ‖qf ω‖ ≤ (p : ℝ) * K ^ 2 * (‖A‖ * C_F) := fun ω ↦
    norm_colVec_quadForm_le hA (W ω) (F (zeroColP (W ω) j)) j (fun i ↦ hW.2 ω i j)
      (hF_bdd (zeroColP (W ω) j))
  have hqf_int : Integrable (fun ω ↦ ‖qf ω‖ ^ 2) P :=
    Integrable.of_bound (hqf_meas.norm.pow_const 2).aestronglyMeasurable
      (((p : ℝ) * K ^ 2 * (‖A‖ * C_F)) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hqf_bdd ω) 2)
  have hdiff_int : Integrable (fun ω ↦ ‖qf ω - tr ω‖ ^ 2) P :=
    Integrable.of_bound ((hqf_meas.sub htr_meas).norm.pow_const 2).aestronglyMeasurable
      (((p : ℝ) * K ^ 2 * (‖A‖ * C_F) + (p : ℝ) * (‖A‖ * C_F)) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hqf_bdd ω) (htr_le ω))) 2)
  have hpt : ∀ ω, ‖qf ω‖ ^ 2 ≤ 2 * ‖qf ω - tr ω‖ ^ 2 + 2 * ((p : ℝ) * (‖A‖ * C_F)) ^ 2 :=
    fun ω ↦ by
      have htri : ‖qf ω‖ ≤ ‖qf ω - tr ω‖ + ‖tr ω‖ := by
        simpa [sub_add_cancel] using norm_add_le (qf ω - tr ω) (tr ω)
      have h1 : ‖qf ω‖ ^ 2 ≤ 2 * ‖qf ω - tr ω‖ ^ 2 + 2 * ‖tr ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖qf ω - tr ω‖ - ‖tr ω‖), norm_nonneg (qf ω)]
      have h2 : ‖tr ω‖ ^ 2 ≤ ((p : ℝ) * (‖A‖ * C_F)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (htr_le ω) 2
      linarith
  have hvar := integral_norm_colVec_quadForm_sub_trace_sq_le hA hW j hF_meas hCF hF_bdd
  calc ∫ ω, ‖qf ω‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * ‖qf ω - tr ω‖ ^ 2 + 2 * ((p : ℝ) * (‖A‖ * C_F)) ^ 2) ∂P :=
        integral_mono hqf_int ((hdiff_int.const_mul 2).add (integrable_const _)) hpt
    _ = 2 * (∫ ω, ‖qf ω - tr ω‖ ^ 2 ∂P) + 2 * ((p : ℝ) * (‖A‖ * C_F)) ^ 2 := by
        rw [integral_add (hdiff_int.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (2 * M₄ * (p : ℝ) * (‖A‖ * C_F) ^ 2) + 2 * ((p : ℝ) * (‖A‖ * C_F)) ^ 2 := by
        gcongr
    _ = 2 * (2 * M₄ * (p : ℝ) + (p : ℝ) ^ 2) * (‖A‖ * C_F) ^ 2 := by ring

/-- Fourth-moment bound for a centered leave-one-out quadratic form `v_jᴴ F(W_{-j}) v_j`. -/
theorem integral_norm_colVec_quadForm_sub_trace_pow_four_le {p n : ℕ} {K M₄ C_F : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n) {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ}
    (hF_meas : Measurable F) (hCF : 0 ≤ C_F) (hF_bdd : ∀ M, ‖F M‖ ≤ C_F) :
    ∫ ω, ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
          (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) -
        (ofRealMat A * F (zeroColP (W ω) j)).trace‖ ^ 4 ∂P ≤
      8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) +
        (3 * M₄ ^ 2 + 4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3))) *
          (p : ℝ) ^ 2) * (‖A‖ * C_F) ^ 4 := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ j)
  let Mfn : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ :=
    fun M ↦ ofRealMat (CFC.sqrt A) * F M * ofRealMat (CFC.sqrt A)
  have hMfn_meas : Measurable Mfn := measurable_sqrt_mul_mul_sqrt A hF_meas
  let M : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ Mfn (zeroColP (W ω) j)
  have hM_meas : AEMeasurable M P :=
    hMfn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hMX : IndepFun M (fun ω i ↦ W ω i j) P :=
    (indepFun_zeroCol_col hW.1 j).comp hMfn_meas measurable_id
  have hM_bdd : ∀ ω, ‖M ω‖ ≤ ‖A‖ * C_F := fun ω ↦
    l2_opNorm_sqrt_mul_mul_sqrt_le hA (hF_bdd (zeroColP (W ω) j))
  have h4 := integral_norm_quadForm_sub_trace_pow_four_le_of_indepFun
    (col_real_iIndepFun hW.1 j) (fun i ↦ hW.1.aemeasurable_entry i j)
    (fun ω i ↦ hW.2 ω i j) (fun i ↦ hW.1.integral_entry i j)
    (fun i ↦ hW.1.integral_sq_entry i j) (fun i ↦ hW.1.integral_pow_four_entry_le i j)
    hM4_nn hM_meas hMX (mul_nonneg (norm_nonneg A) hCF) hM_bdd
  have hrew : ∀ ω, star (anisotropicColVec A (W ω) j) ⬝ᵥ
      (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) -
      (ofRealMat A * F (zeroColP (W ω) j)).trace =
      (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (M ω).trace := fun ω ↦ by
    have hv := anisotropicColVec_eq_mulVec A (W ω) j
    have hstar : star (fun i : Fin p ↦ (W ω i j : ℂ)) = fun i ↦ (W ω i j : ℂ) := by
      ext i; simp [RCLike.star_def]
    have htr : (M ω).trace = (ofRealMat A * F (zeroColP (W ω) j)).trace := by
      dsimp only [M, Mfn]; rw [Matrix.trace_mul_cycle, ofRealMat_cfc_sqrt_mul_self hA]
    rw [hv, Matrix.star_mulVec, ofRealMat_cfc_sqrt_conjTranspose, hstar, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, htr]
  simpa only [hrew] using h4

end LeaveOneOutQuadForms

/-! ### `L²` concentration of `n⁻¹ v_jᴴ R_{(j)} C v_j` and `L⁴` bound for `δ_j` -/

section QuadTraceAndDelta

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Explicit `O(n⁻¹)` `L²`-error bound for `n⁻¹ v_jᴴ R_{(j)} C v_j - n⁻¹ tr(A D C)`. -/
def quadTraceErrSq (p n : ℕ) (M₄ aNorm cNorm : ℝ) (z : ℂ) : ℝ :=
  4 * (2 * M₄ * (p : ℝ) * (aNorm * (cNorm / z.im)) ^ 2 / (n : ℝ) ^ 2 +
    (cNorm * aNorm / ((n : ℝ) * z.im)) ^ 2 +
    4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 * (‖z‖ / z.im) ^ 2 *
      (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
      ((n : ℝ) ^ 2 * z.im ^ 4) +
    ((‖z‖ / z.im) * aNorm * (cNorm * aNorm) / ((n : ℝ) * z.im ^ 2) +
      √(betaErrSq p n M₄ aNorm z) *
        √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 /
            ((n : ℝ) * z.im ^ 4) +
          2 * (((p : ℝ) / (n : ℝ)) * aNorm * (cNorm * aNorm) / z.im ^ 2) ^ 2)) ^ 2)

/-- Definitional formula for `quadTraceErrSq`. -/
theorem quadTraceErrSq_def (p n : ℕ) (M₄ aNorm cNorm : ℝ) (z : ℂ) :
    quadTraceErrSq p n M₄ aNorm cNorm z =
      4 * (2 * M₄ * (p : ℝ) * (aNorm * (cNorm / z.im)) ^ 2 / (n : ℝ) ^ 2 +
        (cNorm * aNorm / ((n : ℝ) * z.im)) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n : ℝ) ^ 2 * z.im ^ 4) +
        ((‖z‖ / z.im) * aNorm * (cNorm * aNorm) / ((n : ℝ) * z.im ^ 2) +
          √(betaErrSq p n M₄ aNorm z) *
            √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 2 * (cNorm * aNorm) ^ 2 /
                ((n : ℝ) * z.im ^ 4) +
              2 * (((p : ℝ) / (n : ℝ)) * aNorm * (cNorm * aNorm) / z.im ^ 2) ^ 2)) ^ 2) := rfl

/-- `quadTraceErrSq` vanishes when `cNorm = 0`. -/
@[simp] theorem quadTraceErrSq_zero_cNorm (p n : ℕ) (M₄ aNorm : ℝ) (z : ℂ) :
    quadTraceErrSq p n M₄ aNorm 0 z = 0 := by
  simp [quadTraceErrSq]

/-- Nonnegativity of `quadTraceErrSq`. -/
theorem quadTraceErrSq_nonneg {p n : ℕ} {M₄ aNorm cNorm : ℝ} (hM4 : 0 ≤ M₄)
    {z : ℂ} (hz : 0 < z.im) : 0 ≤ quadTraceErrSq p n M₄ aNorm cNorm z := by
  rw [quadTraceErrSq_def]; positivity

/-- **`L²` concentration of `n⁻¹ v_jᴴ R_{(j)} C v_j` around `n⁻¹ tr(A D C)`** with no `K`
dependence. -/
theorem integral_norm_colVec_quadForm_sub_detTrace_sq_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (C : Matrix (Fin p) (Fin p) ℂ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j)) -
          ((n : ℂ)⁻¹) * (ofRealMat A * detResolvent P A W z * C).trace‖ ^ 2 ∂P ≤
      quadTraceErrSq p n M₄ ‖A‖ ‖C‖ z := by
  by_cases hp : p = 0
  · subst hp
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, Matrix.trace_eq_zero_of_isEmpty,
      mul_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    rw [quadTraceErrSq_def]
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, zero_add, add_zero]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hM4_nn, hK⟩ := m4_and_K_nonneg hW hp j
  set D := detResolvent P A W z
  let F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
    anisotropicResolvent A M z * C
  have hF_meas : Measurable F :=
    measurable_matMul.comp ((measurable_anisotropicResolvent A z).prodMk measurable_const)
  have hF_bdd : ∀ M, ‖F M‖ ≤ ‖C‖ / z.im := fun M ↦ by
    have h1 := (Matrix.l2_opNorm_mul (anisotropicResolvent A M z) C).trans <|
      mul_le_mul_of_nonneg_right (l2_opNorm_anisotropicResolvent_le A M hz) (norm_nonneg C)
    simpa [div_eq_mul_inv, mul_comm] using h1
  let B : Matrix (Fin p) (Fin p) ℂ := C * ofRealMat A
  have hB_norm : ‖B‖ ≤ ‖C‖ * ‖A‖ :=
    (Matrix.l2_opNorm_mul C (ofRealMat A)).trans <|
      mul_le_mul_of_nonneg_left (l2_opNorm_ofRealMat_le A) (norm_nonneg C)
  let t₁ : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) *
    (star (anisotropicColVec A (W ω) j) ⬝ᵥ
      ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j) -
      (ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z * C)).trace)
  let t₂ : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) *
    (B * (anisotropicLeaveOneOutResolvent A (W ω) j z - anisotropicResolvent A (W ω) z)).trace
  let t₃ : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (B * anisotropicResolvent A (W ω) z).trace -
    ∫ ω', ((n : ℂ)⁻¹) * (B * anisotropicResolvent A (W ω') z).trace ∂P
  let t₄ : ℂ := ((n : ℂ)⁻¹) * ∫ ω', (B * (anisotropicResolvent A (W ω') z - D)).trace ∂P
  have hsplit : ∀ ω, ((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
        ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j)) -
      ((n : ℂ)⁻¹) * (ofRealMat A * D * C).trace = t₁ ω + t₂ ω + t₃ ω + t₄ := fun ω ↦ by
    have htr1 : (ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z * C)).trace =
        (B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace := by
      dsimp only [B]; rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have htr2 : (ofRealMat A * D * C).trace = (B * D).trace := by
      dsimp only [B]; rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hint_BR : Integrable (fun ω' ↦ (B * anisotropicResolvent A (W ω') z).trace) P :=
      integrable_trace_mul_anisotropicResolvent A hW.1.aemeasurable B hz
    have ht4_eq : t₄ = (∫ ω', ((n : ℂ)⁻¹) * (B * anisotropicResolvent A (W ω') z).trace ∂P) -
        ((n : ℂ)⁻¹) * (B * D).trace := by
      have hrew : (fun ω' ↦ (B * (anisotropicResolvent A (W ω') z - D)).trace) =
          fun ω' ↦ (B * anisotropicResolvent A (W ω') z).trace - (B * D).trace :=
        funext fun ω' ↦ by rw [Matrix.mul_sub, Matrix.trace_sub]
      dsimp only [t₄]
      rw [hrew, integral_sub hint_BR (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_const_mul]
      ring
    dsimp only [t₁, t₂, t₃]
    rw [htr1, htr2, ht4_eq, Matrix.mul_sub, Matrix.trace_sub]
    ring
  have h4sq : ∀ a b c d : ℂ,
      ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := fun a b c d ↦ by
    have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
      linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
    have h2 : (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
        sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have ht₁_bd : ∫ ω, ‖t₁ ω‖ ^ 2 ∂P ≤
      2 * M₄ * (p : ℝ) * (‖A‖ * (‖C‖ / z.im)) ^ 2 / (n : ℝ) ^ 2 := by
    have hvar :=
      integral_norm_colVec_quadForm_sub_trace_sq_le hA hW j hF_meas (by positivity) hF_bdd
    have hnorm : ∀ ω, ‖t₁ ω‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ *
        ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
          ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j) -
          (ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z * C)).trace‖ ^ 2 :=
      fun ω ↦ by
        dsimp only [t₁]
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [hnorm]
    rw [integral_const_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hvar (by positivity)
  have ht₂_pt : ∀ ω, ‖t₂ ω‖ ^ 2 ≤ (‖C‖ * ‖A‖ / ((n : ℝ) * z.im)) ^ 2 := fun ω ↦ by
    have h1 := norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A (W ω) B j hz
    have h2 : ‖t₂ ω‖ ≤ ‖C‖ * ‖A‖ / ((n : ℝ) * z.im) := by
      dsimp only [t₂]
      rw [norm_mul, norm_inv, Complex.norm_natCast,
        show (B * (anisotropicLeaveOneOutResolvent A (W ω) j z -
            anisotropicResolvent A (W ω) z)).trace =
          -(B * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)).trace by
          rw [← Matrix.trace_neg, ← Matrix.mul_neg, neg_sub],
        norm_neg]
      calc (n : ℝ)⁻¹ * ‖(B * (anisotropicResolvent A (W ω) z -
              anisotropicLeaveOneOutResolvent A (W ω) j z)).trace‖
          ≤ (n : ℝ)⁻¹ * (‖B‖ / z.im) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (n : ℝ)⁻¹ * (‖C‖ * ‖A‖ / z.im) := by gcongr
        _ = ‖C‖ * ‖A‖ / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have ht₃_bd : ∫ ω, ‖t₃ ω‖ ^ 2 ∂P ≤
      4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * (‖C‖ * ‖A‖) ^ 2 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        ((n : ℝ) ^ 2 * z.im ^ 4) := by
    have hvar := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le hn hA hW B hz
    exact hvar.trans (by gcongr)
  have ht₄_bd : ‖t₄‖ ^ 2 ≤ ((‖z‖ / z.im) * ‖A‖ * (‖C‖ * ‖A‖) / ((n : ℝ) * z.im ^ 2) +
      √(betaErrSq p n M₄ ‖A‖ z) *
        √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * (‖C‖ * ‖A‖) ^ 2 / ((n : ℝ) * z.im ^ 4) +
          2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * (‖C‖ * ‖A‖) / z.im ^ 2) ^ 2)) ^ 2 := by
    have hbias := norm_integral_trace_mul_sub_detResolvent_le hn hA hW B hz
    have hle : ‖t₄‖ ≤ (‖z‖ / z.im) * ‖A‖ * (‖C‖ * ‖A‖) / ((n : ℝ) * z.im ^ 2) +
        √(betaErrSq p n M₄ ‖A‖ z) *
          √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * (‖C‖ * ‖A‖) ^ 2 / ((n : ℝ) * z.im ^ 4) +
            2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * (‖C‖ * ‖A‖) / z.im ^ 2) ^ 2) := by
      refine hbias.trans ?_
      have hβ_nn : 0 ≤ betaErrSq p n M₄ ‖A‖ z := betaErrSq_nonneg hM4_nn hz
      gcongr
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have ht₁_int : Integrable (fun ω ↦ ‖t₁ ω‖ ^ 2) P := by
    let S := ofRealMat (CFC.sqrt A)
    have hS_herm : Sᴴ = S := by
      rw [← ofRealMat_conjTranspose]
      exact congrArg ofRealMat (by
        simpa [Matrix.IsHermitian] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
    have hS_sq : S * S = ofRealMat A := ofRealMat_cfc_sqrt_mul_self hA
    have hMfn : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ S * F M * S) :=
      measurable_matMul.comp
        ((measurable_matMul.comp (measurable_const.prodMk hF_meas)).prodMk measurable_const)
    have hM_meas : AEMeasurable (fun ω ↦ S * F (zeroColP (W ω) j) * S) P :=
      hMfn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
    have hM_sum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖(S * F (zeroColP (W ω) j) * S) i k‖ ^ 2 ≤
        (p : ℝ) * (‖A‖ * (‖C‖ / z.im)) ^ 2 := fun ω ↦ by
      have hop : ‖S * F (zeroColP (W ω) j) * S‖ ≤ ‖A‖ * (‖C‖ / z.im) :=
        l2_opNorm_sqrt_mul_mul_sqrt_le hA (hF_bdd (zeroColP (W ω) j))
      refine (sum_norm_sq_le_card_mul_l2_opNorm_sq _).trans ?_
      simpa [Fintype.card_fin] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop 2) (Nat.cast_nonneg p)
    have hofRealVec_meas : Measurable (fun v : Fin p → ℝ ↦ fun i : Fin p ↦ (v i : ℂ)) :=
      measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
    have hMX : IndepFun (fun ω ↦ S * F (zeroColP (W ω) j) * S) (fun ω i ↦ (W ω i j : ℂ)) P :=
      (indepFun_zeroCol_col hW.1 j).comp hMfn hofRealVec_meas
    obtain ⟨hX_indep, hX_mem, hX_mean, hX_var, hX_m4⟩ := col_complex_props hW j
    obtain ⟨hint, _⟩ := quadform_sub_trace_sq_le_of_sum_norm hM_meas hMX hX_indep hX_mem
      hX_mean hX_var hX_m4 hM4_nn (by positivity) hM_sum
    have hrew : (fun ω ↦ ‖t₁ ω‖ ^ 2) = fun ω ↦ ((n : ℝ) ^ 2)⁻¹ *
        ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ
          ((S * F (zeroColP (W ω) j) * S) *ᵥ fun i ↦ (W ω i j : ℂ)) -
          (1 : ℝ) * (S * F (zeroColP (W ω) j) * S).trace‖ ^ 2 := funext fun ω ↦ by
      dsimp only [t₁]
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      congr 2
      have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ (W ω i j : ℂ) :=
        anisotropicColVec_eq_mulVec A (W ω) j
      have htr : (S * F (zeroColP (W ω) j) * S).trace =
          (ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z * C)).trace := by
        rw [Matrix.trace_mul_cycle, hS_sq]; rfl
      rw [hv, Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, htr, Complex.ofReal_one, one_mul]
      rfl
    rw [hrew]
    exact hint.const_mul _
  have ht₃_int : Integrable (fun ω ↦ ‖t₃ ω‖ ^ 2) P := by
    have htr_m : AEMeasurable (fun ω ↦ (B * anisotropicResolvent A (W ω) z).trace) P := by
      have h1 : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
          (B * anisotropicResolvent A M z).trace) :=
        Finset.measurable_sum _ fun i _ ↦
          Matrix.measurable_apply.comp
            (measurable_matMul.comp (measurable_const.prodMk (measurable_anisotropicResolvent A z)))
      exact h1.comp_aemeasurable hW.1.aemeasurable
    have hbd : ∀ ω, ‖((n : ℂ)⁻¹) * (B * anisotropicResolvent A (W ω) z).trace‖ ≤
        ((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) := fun ω ↦ by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have htr_le : ‖(B * anisotropicResolvent A (W ω) z).trace‖ ≤ (p : ℝ) * (‖B‖ / z.im) := by
        have hop : ‖B * anisotropicResolvent A (W ω) z‖ ≤ ‖B‖ / z.im := by
          have h1 := (Matrix.l2_opNorm_mul B (anisotropicResolvent A (W ω) z)).trans <|
            mul_le_mul_of_nonneg_left (l2_opNorm_anisotropicResolvent_le A (W ω) hz) (norm_nonneg B)
          simpa [div_eq_mul_inv] using h1
        calc ‖(B * anisotropicResolvent A (W ω) z).trace‖
            ≤ ∑ i : Fin p, ‖(B * anisotropicResolvent A (W ω) z) i i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin p, ‖B‖ / z.im := Finset.sum_le_sum fun i _ ↦
              (norm_entry_le_l2_opNorm _ i i).trans hop
          _ = (p : ℝ) * (‖B‖ / z.im) := by simp [Finset.sum_const, nsmul_eq_mul]
      calc (n : ℝ)⁻¹ * ‖(B * anisotropicResolvent A (W ω) z).trace‖
          ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖B‖ / z.im)) := by gcongr
        _ = ((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) := by ring
    refine Integrable.of_bound
      (((measurable_const.mul (measurable_id)).comp_aemeasurable htr_m |>.sub
        measurable_const.aemeasurable).norm.pow_const 2).aestronglyMeasurable
      ((2 * (((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im))) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hexp_le : ‖∫ ω', ((n : ℂ)⁻¹) * (B * anisotropicResolvent A (W ω') z).trace ∂P‖ ≤
        ((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) := by
      simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hbd)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by linarith [hbd ω, hexp_le])) 2
  have hlhs_int : Integrable (fun ω ↦
      ‖((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
          ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j)) -
        ((n : ℂ)⁻¹) * (ofRealMat A * D * C).trace‖ ^ 2) P := by
    let S := ofRealMat (CFC.sqrt A)
    have hS_herm : Sᴴ = S := by
      rw [← ofRealMat_conjTranspose]
      exact congrArg ofRealMat (by
        simpa [Matrix.IsHermitian] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
    have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
    have hMfn : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ S * F M * S) :=
      measurable_matMul.comp
        ((measurable_matMul.comp (measurable_const.prodMk hF_meas)).prodMk measurable_const)
    have hM_meas : AEMeasurable (fun ω ↦ S * F (zeroColP (W ω) j) * S) P :=
      hMfn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hqf_m : AEMeasurable (fun ω ↦ star (anisotropicColVec A (W ω) j) ⬝ᵥ
        ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j)) P := by
      have hrew : (fun ω ↦ star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j)) =
          fun ω ↦ ∑ i : Fin p, ∑ k : Fin p,
            (W ω i j : ℂ) * ((S * F (zeroColP (W ω) j) * S) i k * (W ω k j : ℂ)) :=
        funext fun ω ↦ by
        have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ (W ω i j : ℂ) :=
          anisotropicColVec_eq_mulVec A (W ω) j
        rw [hv, Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
        simp [F, anisotropicLeaveOneOutResolvent_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hrew]
      refine Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
      exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
        (hW.1.aemeasurable_entry i j)).mul
        (((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hM_meas).mul
          (Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry k j)))
    have hqf_bd : ∀ ω, ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
        ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j)‖ ≤
        (p : ℝ) * K ^ 2 * (‖A‖ * (‖C‖ / z.im)) := fun ω ↦
      norm_colVec_quadForm_le hA (W ω) (F (zeroColP (W ω) j)) j (fun i ↦ hW.2 ω i j)
        (hF_bdd (zeroColP (W ω) j))
    refine Integrable.of_bound
      ((((measurable_const.mul measurable_id).comp_aemeasurable hqf_m).sub
        measurable_const.aemeasurable).norm.pow_const 2).aestronglyMeasurable
      (((n : ℝ)⁻¹ * ((p : ℝ) * K ^ 2 * (‖A‖ * (‖C‖ / z.im))) +
        ‖((n : ℂ)⁻¹) * (ofRealMat A * D * C).trace‖) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) 2
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hqf_bd ω) (by positivity)
  have hrhs_int : Integrable (fun ω ↦ 4 * (‖t₁ ω‖ ^ 2 + (‖C‖ * ‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
      ‖t₃ ω‖ ^ 2 + ‖t₄‖ ^ 2)) P :=
    (((ht₁_int.add (integrable_const _)).add ht₃_int).add (integrable_const _)).const_mul 4
  have hpt : ∀ ω, ‖((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
        ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j)) -
      ((n : ℂ)⁻¹) * (ofRealMat A * D * C).trace‖ ^ 2 ≤
      4 * (‖t₁ ω‖ ^ 2 + (‖C‖ * ‖A‖ / ((n : ℝ) * z.im)) ^ 2 + ‖t₃ ω‖ ^ 2 + ‖t₄‖ ^ 2) := fun ω ↦ by
    rw [hsplit ω]
    exact (h4sq (t₁ ω) (t₂ ω) (t₃ ω) t₄).trans (by linarith [ht₂_pt ω])
  calc ∫ ω, ‖((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            ((anisotropicLeaveOneOutResolvent A (W ω) j z * C) *ᵥ anisotropicColVec A (W ω) j)) -
          ((n : ℂ)⁻¹) * (ofRealMat A * D * C).trace‖ ^ 2 ∂P
      ≤ ∫ ω, 4 * (‖t₁ ω‖ ^ 2 + (‖C‖ * ‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
          ‖t₃ ω‖ ^ 2 + ‖t₄‖ ^ 2) ∂P := integral_mono hlhs_int hrhs_int hpt
    _ = 4 * ((∫ ω, ‖t₁ ω‖ ^ 2 ∂P) + (‖C‖ * ‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
          (∫ ω, ‖t₃ ω‖ ^ 2 ∂P) + ‖t₄‖ ^ 2) := by
        rw [integral_const_mul]; congr 1
        have h12 : Integrable (fun ω ↦ ‖t₁ ω‖ ^ 2 + (‖C‖ * ‖A‖ / ((n : ℝ) * z.im)) ^ 2) P :=
          ht₁_int.add (integrable_const _)
        have h123 : Integrable (fun ω ↦ ‖t₁ ω‖ ^ 2 + (‖C‖ * ‖A‖ / ((n : ℝ) * z.im)) ^ 2 +
            ‖t₃ ω‖ ^ 2) P := h12.add ht₃_int
        rw [integral_add h123 (integrable_const _), integral_add h12 ht₃_int,
          integral_add ht₁_int (integrable_const _), integral_const, integral_const,
          probReal_univ, one_smul, one_smul]
    _ ≤ quadTraceErrSq p n M₄ ‖A‖ ‖C‖ z := by
        rw [quadTraceErrSq_def]; linarith [ht₁_bd, ht₃_bd, ht₄_bd]

/-- Explicit `O(((K² + 1)² / n³ + 1 / n²))` fourth-moment bound for
`δ_j = γ_j - n⁻¹ 𝔼[tr(A R)]`. -/
def deltaFourthErr (p n : ℕ) (K M₄ aNorm : ℝ) (z : ℂ) : ℝ :=
  27 * (8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) +
      (3 * M₄ ^ 2 + 4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3))) *
        (p : ℝ) ^ 2) * (aNorm / z.im) ^ 4 / (n : ℝ) ^ 4 +
    (aNorm / ((n : ℝ) * z.im)) ^ 4 +
    (2 * ((p : ℝ) / (n : ℝ)) * aNorm / z.im) ^ 2 *
      (4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        ((n : ℝ) ^ 2 * z.im ^ 4)))

/-- Definitional formula for `deltaFourthErr`. -/
theorem deltaFourthErr_def (p n : ℕ) (K M₄ aNorm : ℝ) (z : ℂ) :
    deltaFourthErr p n K M₄ aNorm z =
      27 * (8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) +
          (3 * M₄ ^ 2 + 4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3))) *
            (p : ℝ) ^ 2) * (aNorm / z.im) ^ 4 / (n : ℝ) ^ 4 +
        (aNorm / ((n : ℝ) * z.im)) ^ 4 +
        (2 * ((p : ℝ) / (n : ℝ)) * aNorm / z.im) ^ 2 *
          (4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            ((n : ℝ) ^ 2 * z.im ^ 4))) := rfl

/-- `deltaFourthErr` vanishes when `aNorm = 0`. -/
@[simp] theorem deltaFourthErr_zero_aNorm (p n : ℕ) (K M₄ : ℝ) (z : ℂ) :
    deltaFourthErr p n K M₄ 0 z = 0 := by
  simp [deltaFourthErr]

/-- Nonnegativity of `deltaFourthErr`. -/
theorem deltaFourthErr_nonneg {p n : ℕ} {K M₄ aNorm : ℝ} (hM4 : 0 ≤ M₄)
    {z : ℂ} (hz : 0 < z.im) : 0 ≤ deltaFourthErr p n K M₄ aNorm z := by
  rw [deltaFourthErr_def]; positivity

/-- **Fourth-moment bound for `δ_j = γ_j - n⁻¹ 𝔼[tr(A R)]`**: combines the quadratic-form
fourth-moment estimate with the `O(n⁻²)` trace variance and deterministic `O(1/y)` trace bound. -/
theorem integral_norm_anisotropicDelta_pow_four_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖anisotropicQuadForm A (W ω) j z -
        ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 4 ∂P ≤
      deltaFourthErr p n K M₄ ‖A‖ z := by
  by_cases hp : p = 0
  · subst hp
    have hA0 : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    rw [hA0, deltaFourthErr_zero_aNorm]
    simp [anisotropicQuadForm_def, dotProduct]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hM4_nn, hK⟩ := m4_and_K_nonneg hW hp j
  let ε : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) *
    (star (anisotropicColVec A (W ω) j) ⬝ᵥ
      (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ anisotropicColVec A (W ω) j) -
      (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace)
  let r₁ : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) *
    (ofRealMat A *
      (anisotropicLeaveOneOutResolvent A (W ω) j z - anisotropicResolvent A (W ω) z)).trace
  let r₂ : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace -
    ∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P
  have hsplit : ∀ ω, anisotropicQuadForm A (W ω) j z -
      ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P =
      ε ω + r₁ ω + r₂ ω := fun ω ↦ by
    dsimp only [ε, r₁, r₂]
    rw [anisotropicQuadForm_def, Matrix.mul_sub, Matrix.trace_sub, integral_const_mul]
    ring
  have h3pow4 : ∀ a b c : ℂ, ‖a + b + c‖ ^ 4 ≤ 27 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) := fun a b c ↦ by
    have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
      linarith [norm_add_le (a + b) c, norm_add_le a b]
    have h2 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
    have h3 : (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) ^ 2 ≤ 3 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) := by
      nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), sq_nonneg (‖b‖ ^ 2 - ‖c‖ ^ 2),
        sq_nonneg (‖c‖ ^ 2 - ‖a‖ ^ 2)]
    calc ‖a + b + c‖ ^ 4 = (‖a + b + c‖ ^ 2) ^ 2 := by ring
      _ ≤ ((‖a‖ + ‖b‖ + ‖c‖) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h1 2) 2
      _ ≤ (3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ = 9 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) ^ 2 := by ring
      _ ≤ 9 * (3 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4)) := by linarith
      _ = 27 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) := by ring
  have hε_bd : ∫ ω, ‖ε ω‖ ^ 4 ∂P ≤
      8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) +
        (3 * M₄ ^ 2 + 4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3))) *
          (p : ℝ) ^ 2) * (‖A‖ / z.im) ^ 4 / (n : ℝ) ^ 4 := by
    have h4 := integral_norm_colVec_quadForm_sub_trace_pow_four_le hA hW j
      (F := fun M ↦ anisotropicResolvent A M z) (measurable_anisotropicResolvent A z)
      (inv_nonneg.mpr hz.le) (fun M ↦ l2_opNorm_anisotropicResolvent_le A M hz)
    have hnorm : ∀ ω, ‖ε ω‖ ^ 4 = ((n : ℝ) ^ 4)⁻¹ *
        ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
          (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ anisotropicColVec A (W ω) j) -
          (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖ ^ 4 := fun ω ↦ by
      dsimp only [ε]
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [hnorm]
    rw [integral_const_mul, ← div_eq_inv_mul]
    simpa [div_eq_mul_inv, anisotropicLeaveOneOutResolvent_def] using
      div_le_div_of_nonneg_right h4 (by positivity)
  have hr₁_pt : ∀ ω, ‖r₁ ω‖ ^ 4 ≤ (‖A‖ / ((n : ℝ) * z.im)) ^ 4 := fun ω ↦ by
    have h1 := norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A (W ω) (ofRealMat A) j hz
    have h2 : ‖r₁ ω‖ ≤ ‖A‖ / ((n : ℝ) * z.im) := by
      dsimp only [r₁]
      rw [norm_mul, norm_inv, Complex.norm_natCast,
        show (ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z -
            anisotropicResolvent A (W ω) z)).trace =
          -(ofRealMat A * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)).trace by
          rw [← Matrix.trace_neg, ← Matrix.mul_neg, neg_sub],
        norm_neg]
      calc (n : ℝ)⁻¹ * ‖(ofRealMat A * (anisotropicResolvent A (W ω) z -
              anisotropicLeaveOneOutResolvent A (W ω) j z)).trace‖
          ≤ (n : ℝ)⁻¹ * (‖ofRealMat A‖ / z.im) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (n : ℝ)⁻¹ * (‖A‖ / z.im) := by
            have := l2_opNorm_ofRealMat_le A; gcongr
        _ = ‖A‖ / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) h2 4
  have hr₂_pt : ∀ ω, ‖r₂ ω‖ ≤ 2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := fun ω ↦ by
    have htr_le : ∀ ω', ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace‖ ≤
        ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := fun ω' ↦ by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hop : ‖ofRealMat A * anisotropicResolvent A (W ω') z‖ ≤ ‖A‖ / z.im := by
        have h1 := (Matrix.l2_opNorm_mul (ofRealMat A) (anisotropicResolvent A (W ω') z)).trans <|
          mul_le_mul (l2_opNorm_ofRealMat_le A) (l2_opNorm_anisotropicResolvent_le A (W ω') hz)
            (norm_nonneg _) (norm_nonneg A)
        simpa [div_eq_mul_inv] using h1
      have hsum : ‖(ofRealMat A * anisotropicResolvent A (W ω') z).trace‖ ≤
          (p : ℝ) * (‖A‖ / z.im) :=
        (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
      calc (n : ℝ)⁻¹ * ‖(ofRealMat A * anisotropicResolvent A (W ω') z).trace‖
          ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖A‖ / z.im)) := by gcongr
        _ = ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := by ring
    have hexp_le : ‖∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ≤
        ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := by
      simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall htr_le)
    refine (norm_sub_le _ _).trans ?_
    calc ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace‖ +
          ‖∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖
        ≤ ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im + ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im :=
          add_le_add (htr_le ω) hexp_le
      _ = 2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := by ring
  have hr₂_sq_bd : ∫ ω, ‖r₂ ω‖ ^ 2 ∂P ≤
      4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 4 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        ((n : ℝ) ^ 2 * z.im ^ 4) := by
    have hvar := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le hn hA hW
      (ofRealMat A) hz
    have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
    refine hvar.trans ?_
    calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n : ℝ) ^ 2 * z.im ^ 4)
        ≤ 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n : ℝ) ^ 2 * z.im ^ 4) := by gcongr
      _ = _ := by ring
  -- Integrability of `‖ε‖⁴`, `‖r₂‖²`, and LHS
  have htr_m : AEMeasurable (fun ω ↦ (ofRealMat A * anisotropicResolvent A (W ω) z).trace) P := by
    have h1 : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        (ofRealMat A * anisotropicResolvent A M z).trace) :=
      Finset.measurable_sum _ fun i _ ↦
        Matrix.measurable_apply.comp
          (measurable_matMul.comp (measurable_const.prodMk (measurable_anisotropicResolvent A z)))
    exact h1.comp_aemeasurable hW.1.aemeasurable
  have hr₂_sq_int : Integrable (fun ω ↦ ‖r₂ ω‖ ^ 2) P :=
    Integrable.of_bound
      ((((measurable_const.mul measurable_id).comp_aemeasurable htr_m).sub
        measurable_const.aemeasurable).norm.pow_const 2).aestronglyMeasurable
      ((2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hr₂_pt ω) 2)
  have hqf_m : AEMeasurable (fun ω ↦ anisotropicQuadForm A (W ω) j z) P := by
    let S := ofRealMat (CFC.sqrt A)
    have hS_herm : Sᴴ = S := by
      rw [← ofRealMat_conjTranspose]
      exact congrArg ofRealMat (by
        simpa [Matrix.IsHermitian] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
    have hMfn : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        S * anisotropicResolvent A M z * S) :=
      measurable_matMul.comp
        ((measurable_matMul.comp
          (measurable_const.prodMk (measurable_anisotropicResolvent A z))).prodMk measurable_const)
    have hM_meas : AEMeasurable (fun ω ↦ S * anisotropicLeaveOneOutResolvent A (W ω) j z * S) P :=
      hMfn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hrew : (fun ω ↦ anisotropicQuadForm A (W ω) j z) = fun ω ↦ ((n : ℂ)⁻¹) *
        ∑ i : Fin p, ∑ k : Fin p,
          (W ω i j : ℂ) * ((S * anisotropicLeaveOneOutResolvent A (W ω) j z * S) i k *
            (W ω k j : ℂ)) := funext fun ω ↦ by
      rw [anisotropicQuadForm_def]; congr 1
      have hv : anisotropicColVec A (W ω) j = S *ᵥ fun i ↦ (W ω i j : ℂ) :=
        anisotropicColVec_eq_mulVec A (W ω) j
      rw [hv, Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      simp [S, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hrew]
    refine measurable_const.aemeasurable.mul <|
      Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry i j)).mul
      (((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hM_meas).mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry k j)))
  have hqf_bd : ∀ ω, ‖anisotropicQuadForm A (W ω) j z‖ ≤
      ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ / z.im) := fun ω ↦ by
    let S := ofRealMat (CFC.sqrt A)
    have hS_herm : Sᴴ = S := by
      rw [← ofRealMat_conjTranspose]
      exact congrArg ofRealMat (by
        simpa [Matrix.IsHermitian] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
    have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
    rw [anisotropicQuadForm_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hq := norm_colVec_quadForm_le hA (W ω) (anisotropicLeaveOneOutResolvent A (W ω) j z) j
      (fun i ↦ hW.2 ω i j) (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz)
    calc (n : ℝ)⁻¹ * ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
            (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ anisotropicColVec A (W ω) j)‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * K ^ 2 * (‖A‖ * z.im⁻¹)) := by gcongr
      _ = ((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ / z.im) := by rw [div_eq_mul_inv]; ring
  have hε_int : Integrable (fun ω ↦ ‖ε ω‖ ^ 4) P := by
    have htrj_m : AEMeasurable (fun ω ↦
        (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace) P := by
      have h1 : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
          (ofRealMat A * anisotropicResolvent A M z).trace) :=
        Finset.measurable_sum _ fun i _ ↦
          Matrix.measurable_apply.comp
            (measurable_matMul.comp
              (measurable_const.prodMk (measurable_anisotropicResolvent A z)))
      exact h1.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hε_m : AEMeasurable ε P := by
      have hrew : ε = fun ω ↦ anisotropicQuadForm A (W ω) j z -
          ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace :=
        funext fun ω ↦ by dsimp only [ε]; rw [anisotropicQuadForm_def]; ring
      rw [hrew]; exact hqf_m.sub (measurable_const.aemeasurable.mul htrj_m)
    refine Integrable.of_bound (hε_m.norm.pow_const 4).aestronglyMeasurable
      ((((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ / z.im) + ((p : ℝ) / (n : ℝ)) * (‖A‖ / z.im)) ^ 4)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have htrj_bd : ‖((n : ℂ)⁻¹) * (ofRealMat A *
        anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖ ≤
          ((p : ℝ) / (n : ℝ)) * (‖A‖ / z.im) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hop : ‖ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z‖ ≤ ‖A‖ / z.im := by
        have h1 := (Matrix.l2_opNorm_mul (ofRealMat A)
          (anisotropicLeaveOneOutResolvent A (W ω) j z)).trans <|
          mul_le_mul (l2_opNorm_ofRealMat_le A)
            (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz)
            (norm_nonneg _) (norm_nonneg A)
        simpa [div_eq_mul_inv] using h1
      have hsum : ‖(ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖ ≤
          (p : ℝ) * (‖A‖ / z.im) :=
        (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
      calc (n : ℝ)⁻¹ * ‖(ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖
          ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖A‖ / z.im)) := by gcongr
        _ = ((p : ℝ) / (n : ℝ)) * (‖A‖ / z.im) := by ring
    have hε_eq : ε ω = anisotropicQuadForm A (W ω) j z -
        ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace := by
      dsimp only [ε]; rw [anisotropicQuadForm_def]; ring
    rw [hε_eq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hqf_bd ω) htrj_bd)) 4
  have hlhs_int : Integrable (fun ω ↦ ‖anisotropicQuadForm A (W ω) j z -
      ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 4) P :=
    Integrable.of_bound
      ((hqf_m.sub measurable_const.aemeasurable).norm.pow_const 4).aestronglyMeasurable
      ((((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ / z.im) +
        ‖((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖) ^ 4)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hqf_bd ω) le_rfl)) 4)
  have hpt : ∀ ω, ‖anisotropicQuadForm A (W ω) j z -
      ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 4 ≤
      27 * (‖ε ω‖ ^ 4 + (‖A‖ / ((n : ℝ) * z.im)) ^ 4 +
        (2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2 * ‖r₂ ω‖ ^ 2) := fun ω ↦ by
    rw [hsplit ω]
    have hr2_4 : ‖r₂ ω‖ ^ 4 ≤ (2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2 * ‖r₂ ω‖ ^ 2 := by
      have hsq : ‖r₂ ω‖ ^ 2 ≤ (2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hr₂_pt ω) 2
      calc ‖r₂ ω‖ ^ 4 = ‖r₂ ω‖ ^ 2 * ‖r₂ ω‖ ^ 2 := by ring
        _ ≤ (2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2 * ‖r₂ ω‖ ^ 2 := by gcongr
    exact (h3pow4 (ε ω) (r₁ ω) (r₂ ω)).trans (by linarith [hr₁_pt ω, hr2_4])
  have hrhs_int : Integrable (fun ω ↦ 27 * (‖ε ω‖ ^ 4 + (‖A‖ / ((n : ℝ) * z.im)) ^ 4 +
      (2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2 * ‖r₂ ω‖ ^ 2)) P :=
    ((hε_int.add (integrable_const _)).add (hr₂_sq_int.const_mul _)).const_mul 27
  calc ∫ ω, ‖anisotropicQuadForm A (W ω) j z -
          ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 4 ∂P
      ≤ ∫ ω, 27 * (‖ε ω‖ ^ 4 + (‖A‖ / ((n : ℝ) * z.im)) ^ 4 +
          (2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2 * ‖r₂ ω‖ ^ 2) ∂P :=
        integral_mono hlhs_int hrhs_int hpt
    _ = 27 * ((∫ ω, ‖ε ω‖ ^ 4 ∂P) + (‖A‖ / ((n : ℝ) * z.im)) ^ 4 +
          (2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2 * ∫ ω, ‖r₂ ω‖ ^ 2 ∂P) := by
        rw [integral_const_mul]; congr 1
        have h12 : Integrable (fun ω ↦ ‖ε ω‖ ^ 4 + (‖A‖ / ((n : ℝ) * z.im)) ^ 4) P :=
          hε_int.add (integrable_const _)
        rw [integral_add h12 (hr₂_sq_int.const_mul _),
          integral_add hε_int (integrable_const _), integral_const, integral_const_mul,
          probReal_univ, one_smul]
    _ ≤ deltaFourthErr p n K M₄ ‖A‖ z := by
        rw [deltaFourthErr_def]
        have hfac_nn : 0 ≤ (2 * ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hr₂_sq_bd hfac_nn
        linarith [hε_bd, hmul]

end QuadTraceAndDelta

end ProbabilityTheory
