module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.TwoResolventTrace
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeCorrection
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.BilinearResolvent

/-!
# Edge Kurtosis Replacement, Diagonal Ward Bounds, and Leave-One-Out `L²` Helpers

This file establishes the deterministic transpose and diagonal Ward bounds, leave-one-out
cross-term vanishing, exact quadratic-form covariance, `O(n⁻¹/²)` excess-kurtosis replacement
bounds against `edgeK` and `edgeK0`, and `L²` concentration bounds for `δ_j = γ_j - g` and
leave-one-out traces needed for the `O(1)` Bai–Silverstein edge trace expansion.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology BigOperators Complex
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace ProbabilityTheory

/-! ### Deterministic transpose, commutation, and diagonal Ward bounds -/

section DeterministicHelpers

/-- `anisotropicResolvent A W z` is complex-symmetric (`Rᵀ = R`). -/
theorem transpose_anisotropicResolvent {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    (anisotropicResolvent A W z)ᵀ = anisotropicResolvent A W z := by
  have hM_sym : (Matrix.anisotropicSampleCovariance A W)ᵀ =
      Matrix.anisotropicSampleCovariance A W := by
    simpa [Matrix.IsHermitian] using (Matrix.isHermitian_anisotropicSampleCovariance A W).eq
  have hsym : (ofRealMat (Matrix.anisotropicSampleCovariance A W) - z • 1)ᵀ =
      ofRealMat (Matrix.anisotropicSampleCovariance A W) - z • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      ← ofRealMat_transpose, hM_sym]
  rw [anisotropicResolvent_def, Matrix.transpose_nonsing_inv, hsym]

/-- `detResolvent P A W z` is complex-symmetric (`Dᵀ = D`) for PSD `A`. -/
theorem transpose_detResolvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    (detResolvent P A W z)ᵀ = detResolvent P A W z := by
  have hA_sym : (ofRealMat A)ᵀ = ofRealMat A := by
    rw [← ofRealMat_transpose]
    exact congrArg ofRealMat (by simpa [Matrix.IsHermitian] using hA.isHermitian.eq)
  have hsym : (detBeta P A W z • ofRealMat A - z • (1 : Matrix (Fin p) (Fin p) ℂ))ᵀ =
      detBeta P A W z • ofRealMat A - z • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
      hA_sym]
  rw [detResolvent_def, Matrix.transpose_nonsing_inv, hsym]

private lemma transpose_ofRealMat_cfc_sqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (ofRealMat (CFC.sqrt A))ᵀ = ofRealMat (CFC.sqrt A) := by
  rw [← ofRealMat_transpose]
  exact congrArg ofRealMat (by
    simpa [Matrix.IsHermitian] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)

private lemma conjTranspose_ofRealMat_cfc_sqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (ofRealMat (CFC.sqrt A))ᴴ = ofRealMat (CFC.sqrt A) := by
  rw [← ofRealMat_conjTranspose]
  exact congrArg ofRealMat (by
    simpa [Matrix.IsHermitian] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)

private lemma norm_entry_sqrt_mul_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (B : Matrix (Fin p) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) (hB : ‖B‖ ≤ z.im⁻¹) (i k : Fin p) :
    ‖(ofRealMat (CFC.sqrt A) * B * ofRealMat (CFC.sqrt A)) i k‖ ≤ ‖A‖ / z.im := by
  set S := ofRealMat (CFC.sqrt A)
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  refine (norm_entry_le_l2_opNorm (S * B * S) i k).trans ?_
  have h1 : ‖S * B * S‖ ≤ ‖S‖ * ‖B‖ * ‖S‖ :=
    (Matrix.l2_opNorm_mul _ _).trans <|
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
  calc ‖S * B * S‖ ≤ ‖S‖ * z.im⁻¹ * ‖S‖ := h1.trans (by gcongr)
    _ = ‖S‖ ^ 2 / z.im := by ring
    _ ≤ ‖A‖ / z.im := by gcongr

private lemma norm_entry_sqrt_mul_mul_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (M B : Matrix (Fin p) (Fin p) ℂ) {mNorm : ℝ} (hM : ‖M‖ ≤ mNorm)
    {z : ℂ} (hz : 0 < z.im) (hB : ‖B‖ ≤ z.im⁻¹) (i k : Fin p) :
    ‖(ofRealMat (CFC.sqrt A) * M * B * ofRealMat (CFC.sqrt A)) i k‖ ≤ ‖A‖ * mNorm / z.im := by
  set S := ofRealMat (CFC.sqrt A)
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  have hm_nn : 0 ≤ mNorm := (norm_nonneg M).trans hM
  refine (norm_entry_le_l2_opNorm (S * M * B * S) i k).trans ?_
  have h1 : ‖S * M * B * S‖ ≤ ‖S‖ * ‖M‖ * ‖B‖ * ‖S‖ :=
    (Matrix.l2_opNorm_mul _ _).trans <|
      mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_mul _ _).trans <|
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        (norm_nonneg _)
  calc ‖S * M * B * S‖ ≤ ‖S‖ * mNorm * z.im⁻¹ * ‖S‖ := h1.trans (by gcongr)
    _ = ‖S‖ ^ 2 * mNorm / z.im := by ring
    _ ≤ ‖A‖ * mNorm / z.im := by gcongr

/-- `L²` operator norm bound for powers of `ofRealMat A`. -/
theorem l2_opNorm_ofRealMat_pow_le {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    ‖(ofRealMat A) ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [Matrix.toEuclideanLin]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul ih (l2_opNorm_ofRealMat_le A) (norm_nonneg _) (by positivity))

/-- `ofRealMat A ^ k` commutes with `detResolvent P A W z` for PSD `A`. -/
theorem ofRealMat_pow_mul_detResolvent_comm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (z : ℂ) (k : ℕ) :
    (ofRealMat A) ^ k * detResolvent P A W z = detResolvent P A W z * (ofRealMat A) ^ k := by
  set M : Matrix (Fin p) (Fin p) ℂ := detBeta P A W z • ofRealMat A - z • 1
  have hcomm1 : ofRealMat A * detResolvent P A W z = detResolvent P A W z * ofRealMat A := by
    rw [detResolvent_def]
    by_cases hdet : IsUnit M.det
    · have hMA : ofRealMat A * M = M * ofRealMat A := by
        dsimp only [M]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      calc ofRealMat A * M⁻¹
          = (M⁻¹ * M) * ofRealMat A * M⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = M⁻¹ * (M * ofRealMat A) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * (ofRealMat A * M) * M⁻¹ := by rw [hMA]
        _ = M⁻¹ * ofRealMat A * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * ofRealMat A := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    · rw [Matrix.nonsing_inv_apply_not_isUnit M hdet, Matrix.mul_zero, Matrix.zero_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, hcomm1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- **Deterministic diagonal Ward bound**: for any deterministic `L M : Matrix (Fin p) (Fin p) ℂ`,
`∑ a, ‖(L * (R - R_{(j)}) * M) a a‖ ≤ ‖L‖ * ‖Mᵀ‖ / z.im`. -/
theorem sum_norm_diag_mul_resolvent_sub_leaveOneOut_mul_le {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin p) (Fin n) ℝ)
    (L M : Matrix (Fin p) (Fin p) ℂ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ∑ a : Fin p,
        ‖(L * (anisotropicResolvent A W z - anisotropicLeaveOneOutResolvent A W j z) * M) a a‖ ≤
      ‖L‖ * ‖Mᵀ‖ / z.im := by
  set Rj := anisotropicLeaveOneOutResolvent A W j z
  set v := anisotropicColVec A W j
  set β := anisotropicBeta A W j z
  set H := ofRealMat (Matrix.anisotropicSampleCovariance A (zeroColP W j))
  have hH : H.IsHermitian :=
    isHermitian_ofRealMat (Matrix.isHermitian_anisotropicSampleCovariance A (zeroColP W j))
  have hR_sub : anisotropicResolvent A W z - Rj =
      -(((n : ℂ)⁻¹) * β) • Matrix.vecMulVec (Rj *ᵥ v) (star v ᵥ* Rj) := by
    rw [anisotropicResolvent_eq_leaveOneOut_sub A W j hz.ne', sub_sub_cancel_left, neg_smul]
  have hmat : L * (anisotropicResolvent A W z - Rj) * M =
      -(((n : ℂ)⁻¹) * β) •
        Matrix.vecMulVec (L *ᵥ (Rj *ᵥ v)) ((star v ᵥ* Rj) ᵥ* M) := by
    rw [hR_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  let x : Fin p → ℂ := L *ᵥ (Rj *ᵥ v)
  let y : Fin p → ℂ := Mᵀ *ᵥ (Rjᵀ *ᵥ star v)
  have hy_eq : (star v ᵥ* Rj) ᵥ* M = y := by
    ext a
    simp only [y, Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
  have hdiag : ∀ a : Fin p,
      ‖(L * (anisotropicResolvent A W z - Rj) * M) a a‖ =
        (n : ℝ)⁻¹ * ‖β‖ * (‖x a‖ * ‖y a‖) := fun a ↦ by
    rw [hmat, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hy_eq]
    rw [norm_mul, norm_neg, norm_mul, norm_inv, Complex.norm_natCast, norm_mul]
  simp_rw [hdiag, ← Finset.mul_sum]
  have hcs : ∑ a : Fin p, ‖x a‖ * ‖y a‖ ≤
      √(∑ a : Fin p, ‖x a‖ ^ 2) * √(∑ a : Fin p, ‖y a‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Fin p ↦ ‖x a‖)
      (fun a : Fin p ↦ ‖y a‖)
    have h1 : √((∑ a : Fin p, ‖x a‖ * ‖y a‖) ^ 2) ≤
        √((∑ a : Fin p, ‖x a‖ ^ 2) * (∑ a : Fin p, ‖y a‖ ^ 2)) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun a _ ↦ by positivity),
      Real.sqrt_mul (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)] at h1
  have hward := sum_norm_inv_sub_smul_one_mulVec_sq hH hz.ne' v
  have hsum_y_base : ∑ i : Fin p, ‖(Rjᵀ *ᵥ star v) i‖ ^ 2 = ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2 := by
    have hstar : ∀ i : Fin p, (Rjᵀ *ᵥ star v) i = star ((Rjᴴ *ᵥ v) i) := fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    calc ∑ i : Fin p, ‖(Rjᵀ *ᵥ star v) i‖ ^ 2
        = ∑ i : Fin p, ‖(Rjᴴ *ᵥ v) i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hstar i, norm_star]
      _ = ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2 := hward.2
  have hx_sq : ∑ a : Fin p, ‖x a‖ ^ 2 ≤ ‖L‖ ^ 2 * ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2 :=
    sum_norm_mulVec_sq_le L (Rj *ᵥ v)
  have hy_sq : ∑ a : Fin p, ‖y a‖ ^ 2 ≤ ‖Mᵀ‖ ^ 2 * ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2 := by
    rw [← hsum_y_base]; exact sum_norm_mulVec_sq_le Mᵀ (Rjᵀ *ᵥ star v)
  have hprod_le : ∑ a : Fin p, ‖x a‖ * ‖y a‖ ≤
      ‖L‖ * ‖Mᵀ‖ * ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2 := by
    have hS_nn : 0 ≤ ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ a : Fin p, ‖x a‖ * ‖y a‖
        ≤ √(∑ a : Fin p, ‖x a‖ ^ 2) * √(∑ a : Fin p, ‖y a‖ ^ 2) := hcs
      _ ≤ √(‖L‖ ^ 2 * ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2) *
            √(‖Mᵀ‖ ^ 2 * ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hx_sq) (Real.sqrt_le_sqrt hy_sq)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (‖L‖ * √(∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2)) *
            (‖Mᵀ‖ * √(∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg L),
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg Mᵀ)]
      _ = ‖L‖ * ‖Mᵀ‖ * (√(∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2)) ^ 2 := by ring
      _ = ‖L‖ * ‖Mᵀ‖ * ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2 := by rw [Real.sq_sqrt hS_nn]
  have hq_im : (anisotropicQuadForm A W j z).im = (n : ℝ)⁻¹ * (star v ⬝ᵥ (Rj *ᵥ v)).im := by
    rw [anisotropicQuadForm_def, show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hβ_im : ‖β‖ * (anisotropicQuadForm A W j z).im ≤ 1 := by
    rw [show β = (1 + anisotropicQuadForm A W j z)⁻¹ from rfl, norm_inv]
    have hden := one_add_anisotropicQuadForm_ne_zero A W j hz.ne'
    have hle : (anisotropicQuadForm A W j z).im ≤ ‖1 + anisotropicQuadForm A W j z‖ := by
      have : (1 + anisotropicQuadForm A W j z).im = (anisotropicQuadForm A W j z).im := by simp
      rw [← this]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hden), mul_one]
    exact hle
  have hsum_eq : ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ (Rj *ᵥ v)).im / z.im := by
    rw [eq_div_iff hz.ne', mul_comm]; exact hward.1
  calc (n : ℝ)⁻¹ * ‖β‖ * ∑ a : Fin p, ‖x a‖ * ‖y a‖
      ≤ (n : ℝ)⁻¹ * ‖β‖ * (‖L‖ * ‖Mᵀ‖ * ∑ i : Fin p, ‖(Rj *ᵥ v) i‖ ^ 2) := by gcongr
    _ = (‖β‖ * (anisotropicQuadForm A W j z).im) * (‖L‖ * ‖Mᵀ‖ / z.im) := by
        rw [hsum_eq, hq_im]; ring
    _ ≤ 1 * (‖L‖ * ‖Mᵀ‖ / z.im) := by gcongr
    _ = ‖L‖ * ‖Mᵀ‖ / z.im := one_mul _

end DeterministicHelpers

/-! ### Leave-one-out orthogonality and quadratic-form covariance -/

section LeaveOneOutExpectations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Leave-one-out cross-term vanishing**: for any measurable bounded `F` and `φ` depending only
on `zeroColP (W ω) j`, `𝔼[(v_jᴴ F(W_{-j}) v_j - tr(Aℂ F(W_{-j}))) * φ(W_{-j})] = 0`. -/
theorem integral_colVec_quadForm_sub_trace_mul_leaveOneOut_eq_zero {p n : ℕ} {K M₄ C_F C_φ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n)
    {F : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ}
    (hF_meas : Measurable F) (hF_bdd : ∀ M, ‖F M‖ ≤ C_F)
    {φ : Matrix (Fin p) (Fin n) ℝ → ℂ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ M, ‖φ M‖ ≤ C_φ) :
    ∫ ω, (star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) -
        (ofRealMat A * F (zeroColP (W ω) j)).trace) * φ (zeroColP (W ω) j) ∂P = 0 := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  obtain ⟨_, hK⟩ := m4_and_K_nonneg hW hp j
  have hCF : 0 ≤ C_F := (norm_nonneg _).trans (hF_bdd 0)
  have hCφ : 0 ≤ C_φ := (norm_nonneg _).trans (hφ_bdd 0)
  let G : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun M ↦ φ M • F M
  have hG_meas : Measurable G := hφ_meas.smul hF_meas
  have hG_bdd : ∀ M, ‖G M‖ ≤ C_φ * C_F := fun M ↦ by
    dsimp only [G]
    rw [norm_smul]
    exact mul_le_mul (hφ_bdd M) (hF_bdd M) (norm_nonneg _) hCφ
  have hEq := integral_colVec_quadForm_eq_integral_trace hA hW j hG_meas hG_bdd
  have hq_int : Integrable (fun ω ↦
      star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (G (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)) P := by
    have hmb := aemeasurable_colVec_quadForm_and_bound hA hW hG_meas hG_bdd j
    have hmeas : AEMeasurable (fun ω ↦ star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (G (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)) P := by
      have hn_pos : 0 < n := Fin.pos j
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hrew : (fun ω ↦ star (anisotropicColVec A (W ω) j) ⬝ᵥ
            (G (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j)) =
          fun ω ↦ (n : ℂ) * (((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
            (G (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j))) := funext fun ω ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
      rw [hrew]; exact aemeasurable_const.mul hmb.1
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((p : ℝ) * K ^ 2 * (‖A‖ * (C_φ * C_F))) (.of_forall fun ω ↦ ?_)
    exact norm_colVec_quadForm_le hA (W ω) (G (zeroColP (W ω) j)) j
      (fun i ↦ hW.2 ω i j) (hG_bdd (zeroColP (W ω) j))
  have htr_int : Integrable (fun ω ↦ (ofRealMat A * G (zeroColP (W ω) j)).trace) P := by
    have hmeas : AEMeasurable (fun ω ↦ (ofRealMat A * G (zeroColP (W ω) j)).trace) P :=
      ((Finset.measurable_fun_sum Finset.univ fun i _ ↦ Matrix.measurable_apply (i := i)
        (j := i)).comp (measurable_matMul.comp (measurable_const.prodMk hG_meas))).comp_aemeasurable
        ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((p : ℝ) * (‖A‖ * (C_φ * C_F))) (.of_forall fun ω ↦ ?_)
    have hop : ‖ofRealMat A * G (zeroColP (W ω) j)‖ ≤ ‖A‖ * (C_φ * C_F) :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul (l2_opNorm_ofRealMat_le A) (hG_bdd (zeroColP (W ω) j)) (norm_nonneg _)
          (norm_nonneg A)
    exact (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
  have hrew : (fun ω ↦ (star (anisotropicColVec A (W ω) j) ⬝ᵥ
      (F (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) -
      (ofRealMat A * F (zeroColP (W ω) j)).trace) * φ (zeroColP (W ω) j)) =
      fun ω ↦ star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (G (zeroColP (W ω) j) *ᵥ anisotropicColVec A (W ω) j) -
        (ofRealMat A * G (zeroColP (W ω) j)).trace := funext fun ω ↦ by
    dsimp only [G]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    ring
  rw [hrew, integral_sub hq_int htr_int, hEq, sub_self]

/-- **Exact quadratic-form covariance for leave-one-out resolvents**:
`𝔼[(v_jᴴ R_j v_j - tr(A R_j)) (v_jᴴ M R_j v_j - tr(A M R_j))]` equals
`2 𝔼[tr(A R_j A M R_j)] + ∑_a (𝔼[W_{aj}⁴] - 3) 𝔼[(S R_j S)_{aa} (S M R_j S)_{aa}]`. -/
theorem integral_colVec_quadForm_cov_eq {p n : ℕ} {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (M : Matrix (Fin p) (Fin p) ℂ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    let S := ofRealMat (CFC.sqrt A)
    let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
      anisotropicLeaveOneOutResolvent A (W ω) j z
    let v : Ω → Fin p → ℂ := fun ω ↦ anisotropicColVec A (W ω) j
    ∫ ω, (star (v ω) ⬝ᵥ (Rj ω *ᵥ v ω) - (ofRealMat A * Rj ω).trace) *
        (star (v ω) ⬝ᵥ ((M * Rj ω) *ᵥ v ω) - (ofRealMat A * M * Rj ω).trace) ∂P =
      2 * (∫ ω, (ofRealMat A * Rj ω * ofRealMat A * M * Rj ω).trace ∂P) +
        ∑ a : Fin p, (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          ∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P := by
  intro S Rj v
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  have hS_sq : S * S = ofRealMat A := ofRealMat_cfc_sqrt_mul_self hA
  have hS_sym : Sᵀ = S := transpose_ofRealMat_cfc_sqrt A
  have hS_herm : Sᴴ = S := conjTranspose_ofRealMat_cfc_sqrt A
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  let Bfn : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun N ↦
    S * anisotropicResolvent A N z * S
  let Cfn : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ := fun N ↦
    S * M * anisotropicResolvent A N z * S
  have hBfn_m : Measurable Bfn := measurable_matMul.comp
    ((measurable_matMul.comp
      (measurable_const.prodMk (measurable_anisotropicResolvent A z))).prodMk measurable_const)
  have hCfn_m : Measurable Cfn := measurable_matMul.comp
    ((measurable_matMul.comp
      (measurable_const.prodMk (measurable_anisotropicResolvent A z))).prodMk measurable_const)
  let B : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ Bfn (zeroColP (W ω) j)
  let C : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ Cfn (zeroColP (W ω) j)
  have hB_m : AEMeasurable B P :=
    hBfn_m.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hC_m : AEMeasurable C P :=
    hCfn_m.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hindep : IndepFun (fun ω ↦ (B ω, C ω)) (fun ω i ↦ W ω i j) P :=
    (indepFun_zeroCol_col hW.1 j).comp (hBfn_m.prodMk hCfn_m) measurable_id
  have hB_sym : ∀ ω, (B ω)ᵀ = B ω := fun ω ↦ by
    dsimp only [B, Bfn]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_sym, transpose_anisotropicResolvent,
      Matrix.mul_assoc]
  have hB_bdd : ∀ ω i k, ‖B ω i k‖ ≤ ‖A‖ / z.im := fun ω i k ↦
    norm_entry_sqrt_mul_le hA _ hz (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz) i k
  have hC_bdd : ∀ ω i k, ‖C ω i k‖ ≤ ‖A‖ * ‖M‖ / z.im := fun ω i k ↦
    norm_entry_sqrt_mul_mul_le hA M _ le_rfl hz
      (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz) i k
  have hcol_ind : iIndepFun (fun (i : Fin p) ω ↦ W ω i j) P :=
    hW.1.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hcov := integral_quadForm_sub_trace_mul_of_indepFun (X := fun i ω ↦ W ω i j)
    hcol_ind (fun i ↦ hW.1.aemeasurable_entry i j)
    (fun ω i ↦ hW.2 ω i j) (fun i ↦ hW.1.integral_entry i j)
    (fun i ↦ hW.1.integral_sq_entry i j) hB_m hC_m hindep hB_sym hB_bdd hC_bdd
  have hquad1 : ∀ ω, star (v ω) ⬝ᵥ (Rj ω *ᵥ v ω) =
      (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (B ω *ᵥ fun i ↦ (W ω i j : ℂ)) := fun ω ↦ by
    have hv : v ω = S *ᵥ fun i ↦ (W ω i j : ℂ) := anisotropicColVec_eq_mulVec A (W ω) j
    have hstar_x : star (fun i : Fin p ↦ (W ω i j : ℂ)) = fun i : Fin p ↦ (W ω i j : ℂ) := by
      ext i; simp
    rw [hv, Matrix.star_mulVec, hS_herm, hstar_x, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rfl
  have hquad2 : ∀ ω, star (v ω) ⬝ᵥ ((M * Rj ω) *ᵥ v ω) =
      (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (C ω *ᵥ fun i ↦ (W ω i j : ℂ)) := fun ω ↦ by
    have hv : v ω = S *ᵥ fun i ↦ (W ω i j : ℂ) := anisotropicColVec_eq_mulVec A (W ω) j
    have hstar_x : star (fun i : Fin p ↦ (W ω i j : ℂ)) = fun i : Fin p ↦ (W ω i j : ℂ) := by
      ext i; simp
    rw [hv, Matrix.star_mulVec, hS_herm, hstar_x, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [C, Cfn, Rj, anisotropicLeaveOneOutResolvent_def, Matrix.mul_assoc]
  have htr1 : ∀ ω, (ofRealMat A * Rj ω).trace = (B ω).trace := fun ω ↦ by
    dsimp only [B, Bfn, Rj, anisotropicLeaveOneOutResolvent_def]
    rw [Matrix.trace_mul_cycle, hS_sq]
  have htr2 : ∀ ω, (ofRealMat A * M * Rj ω).trace = (C ω).trace := fun ω ↦ by
    dsimp only [C, Cfn, Rj, anisotropicLeaveOneOutResolvent_def]
    rw [Matrix.trace_mul_comm (S * M * anisotropicResolvent A (zeroColP (W ω) j) z) S,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS_sq]
  have htrBC : ∀ ω, (B ω * C ω).trace =
      (ofRealMat A * Rj ω * ofRealMat A * M * Rj ω).trace := fun ω ↦ by
    dsimp only [B, C, Bfn, Cfn, Rj, anisotropicLeaveOneOutResolvent_def]
    rw [show S * anisotropicResolvent A (zeroColP (W ω) j) z * S *
          (S * M * anisotropicResolvent A (zeroColP (W ω) j) z * S) =
        (S * anisotropicResolvent A (zeroColP (W ω) j) z * (S * S) * M *
          anisotropicResolvent A (zeroColP (W ω) j) z) * S by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, hS_sq]
    rw [show S * (S * anisotropicResolvent A (zeroColP (W ω) j) z * ofRealMat A * M *
          anisotropicResolvent A (zeroColP (W ω) j) z) =
        (S * S) * anisotropicResolvent A (zeroColP (W ω) j) z * ofRealMat A * M *
          anisotropicResolvent A (zeroColP (W ω) j) z by simp only [Matrix.mul_assoc], hS_sq]
  have hdiagBC : ∀ (a : Fin p) (ω : Ω),
      B ω a a * C ω a a = (S * Rj ω * S) a a * (S * M * Rj ω * S) a a := fun _ _ ↦ rfl
  simpa only [hquad1, hquad2, htr1, htr2, htrBC, hdiagBC] using hcov

end LeaveOneOutExpectations

/-! ### Excess-kurtosis replacement against `edgeK` and `edgeK0` -/

section KurtosisReplacement

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Explicit `O(n⁻¹/²)` error bound for replacing
`n⁻¹ ∑_a κ_{a,j} 𝔼[(S R_j S)_{aa} (S M R_j S)_{aa}]` by its deterministic equivalent
`n⁻¹ ∑_a κ_{a,j} (S D S)_{aa} (S M D S)_{aa}` (zero `K` dependence). -/
def kurtosisErr (p n : ℕ) (M₄ aNorm mNorm : ℝ) (z : ℂ) : ℝ :=
  (M₄ + 3) * (2 * aNorm ^ 2 * mNorm / ((n : ℝ) * z.im ^ 2) +
    ((p : ℝ) / (n : ℝ)) * (
      (2 * (M₄ + 3) * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) +
        2 * ((‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2) ^ 2) *
        aNorm ^ 2 * mNorm +
      2 * (aNorm * mNorm / z.im) *
        ((‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2) * aNorm))

/-- Definitional formula for `kurtosisErr`. -/
theorem kurtosisErr_def (p n : ℕ) (M₄ aNorm mNorm : ℝ) (z : ℂ) :
    kurtosisErr p n M₄ aNorm mNorm z =
      (M₄ + 3) * (2 * aNorm ^ 2 * mNorm / ((n : ℝ) * z.im ^ 2) +
        ((p : ℝ) / (n : ℝ)) * (
          (2 * (M₄ + 3) * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) +
            2 * ((‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
              √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2) ^ 2) *
            aNorm ^ 2 * mNorm +
          2 * (aNorm * mNorm / z.im) *
            ((‖z‖ / z.im) ^ 2 * aNorm ^ 2 / ((n : ℝ) * z.im ^ 3) +
              √(betaErrSq p n M₄ aNorm z) * √(M₄ + 3) * aNorm / z.im ^ 2) * aNorm)) := rfl

/-- `kurtosisErr` vanishes when `aNorm = 0`. -/
@[simp] theorem kurtosisErr_zero_aNorm (p n : ℕ) (M₄ mNorm : ℝ) (z : ℂ) :
    kurtosisErr p n M₄ 0 mNorm z = 0 := by
  simp [kurtosisErr]

/-- Nonnegativity of `kurtosisErr`. -/
theorem kurtosisErr_nonneg {p n : ℕ} {M₄ aNorm mNorm : ℝ} (hM4 : 0 ≤ M₄) (ha : 0 ≤ aNorm)
    (hm : 0 ≤ mNorm) {z : ℂ} (hz : 0 < z.im) : 0 ≤ kurtosisErr p n M₄ aNorm mNorm z := by
  rw [kurtosisErr_def]; positivity

private lemma norm_integral_diag_mul_sub_det_le {p n : ℕ} (hn : 0 < n) {K M₄ mNorm : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (M : Matrix (Fin p) (Fin p) ℂ) (hm_nn : 0 ≤ mNorm) (hM_op : ‖M‖ ≤ mNorm)
    (hMt_op : ‖Mᵀ‖ ≤ mNorm) {z : ℂ} (hz : 0 < z.im) (a : Fin p) :
    let S := ofRealMat (CFC.sqrt A)
    let D := detResolvent P A W z
    let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
    ‖(∫ ω, (S * R ω * S) a a * (S * M * R ω * S) a a ∂P) -
        (S * D * S) a a * (S * M * D * S) a a‖ ≤
      (2 * (M₄ + 3) * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) +
        2 * ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) ^ 2) *
        ‖A‖ ^ 2 * mNorm +
      2 * (‖A‖ * mNorm / z.im) *
        ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) * ‖A‖ := by
  intro S D R
  by_cases hp : p = 0
  · exact Fin.elim0 (hp ▸ a)
  obtain ⟨hM4_nn, _⟩ := m4_and_K_nonneg hW hp ⟨0, hn⟩
  have hS_sym : Sᵀ = S := transpose_ofRealMat_cfc_sqrt A
  have hS_herm : Sᴴ = S := conjTranspose_ofRealMat_cfc_sqrt A
  have hS_sq : S * S = ofRealMat A := ofRealMat_cfc_sqrt_mul_self hA
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  have hD_norm : ‖D‖ ≤ z.im⁻¹ := l2_opNorm_detResolvent_le hA hW.1.aemeasurable hz
  let e_a : Fin p → ℂ := Pi.single a 1
  let u : Fin p → ℂ := S *ᵥ e_a
  let w : Fin p → ℂ := star (Mᵀ *ᵥ u)
  have hstar_u : star u = u := by
    ext i
    simp [u, S, e_a, ofRealMat_apply]
  have hu_sq : ∑ i : Fin p, ‖u i‖ ^ 2 ≤ ‖A‖ := by
    have he_sq : ∑ i : Fin p, ‖e_a i‖ ^ 2 = 1 := by
      simp [e_a, Pi.single_apply, apply_ite norm]
    calc ∑ i : Fin p, ‖u i‖ ^ 2 ≤ ‖S‖ ^ 2 * ∑ i : Fin p, ‖e_a i‖ ^ 2 := sum_norm_mulVec_sq_le S e_a
      _ = ‖S‖ ^ 2 := by rw [he_sq, mul_one]
      _ ≤ ‖A‖ := hS_sq_le
  have hw_sq : ∑ i : Fin p, ‖w i‖ ^ 2 ≤ mNorm ^ 2 * ‖A‖ := by
    calc ∑ i : Fin p, ‖w i‖ ^ 2
        = ∑ i : Fin p, ‖(Mᵀ *ᵥ u) i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp [w]
      _ ≤ ‖Mᵀ‖ ^ 2 * ∑ i : Fin p, ‖u i‖ ^ 2 := sum_norm_mulVec_sq_le Mᵀ u
      _ ≤ mNorm ^ 2 * ‖A‖ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hMt_op 2) hu_sq
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hdiag1 : ∀ B : Matrix (Fin p) (Fin p) ℂ, (S * B * S) a a = star u ⬝ᵥ (B *ᵥ u) := fun B ↦ by
    have h1 : (S * B * S) a a = star e_a ⬝ᵥ ((S * B * S) *ᵥ e_a) := by
      simp [e_a, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h1, show star e_a ⬝ᵥ ((S * B * S) *ᵥ e_a) = star (S *ᵥ e_a) ⬝ᵥ (B *ᵥ (S *ᵥ e_a)) by
      rw [Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]]
  have hdiag2 : ∀ B : Matrix (Fin p) (Fin p) ℂ,
      (S * M * B * S) a a = star w ⬝ᵥ (B *ᵥ u) := fun B ↦ by
    have h1 : (S * M * B * S) a a = (Mᵀ *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
      have hrow : ∀ k : Fin p, (S * M) a k = (Mᵀ *ᵥ u) k := fun k ↦ by
        simp only [u, e_a, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hSl : S a l = S l a := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hS_sym l) a
        rw [hSl, mul_comm]
      have hcol : ∀ k : Fin p, (B * S) k a = (B *ᵥ u) k := fun k ↦ by
        simp [u, e_a, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [show S * M * B * S = (S * M) * (B * S) by simp only [Matrix.mul_assoc], Matrix.mul_apply]
      simp_rw [hrow, hcol]
      rfl
    simpa [w] using h1
  let X : Ω → ℂ := fun ω ↦ (S * R ω * S) a a
  let Y : Ω → ℂ := fun ω ↦ (S * M * R ω * S) a a
  let Xd : ℂ := (S * D * S) a a
  let Yd : ℂ := (S * M * D * S) a a
  have hXd_bd : ‖Xd‖ ≤ ‖A‖ / z.im := norm_entry_sqrt_mul_le hA D hz hD_norm a a
  have hYd_bd : ‖Yd‖ ≤ ‖A‖ * mNorm / z.im :=
    norm_entry_sqrt_mul_mul_le hA M D hM_op hz hD_norm a a
  have hX_meas : AEMeasurable X P :=
    ((Matrix.measurable_apply (i := a) (j := a)).comp
      (measurable_matMul.comp ((measurable_matMul.comp
        (measurable_const.prodMk (measurable_anisotropicResolvent A z))).prodMk
          measurable_const))).comp_aemeasurable hW.1.aemeasurable
  have hY_meas : AEMeasurable Y P :=
    ((Matrix.measurable_apply (i := a) (j := a)).comp
      (measurable_matMul.comp ((measurable_matMul.comp
        (measurable_const.prodMk (measurable_anisotropicResolvent A z))).prodMk
          measurable_const))).comp_aemeasurable hW.1.aemeasurable
  have hX_bd : ∀ ω, ‖X ω‖ ≤ ‖A‖ / z.im := fun ω ↦
    norm_entry_sqrt_mul_le hA (R ω) hz (l2_opNorm_anisotropicResolvent_le A (W ω) hz) a a
  have hY_bd : ∀ ω, ‖Y ω‖ ≤ ‖A‖ * mNorm / z.im := fun ω ↦
    norm_entry_sqrt_mul_mul_le hA M (R ω) hM_op hz
      (l2_opNorm_anisotropicResolvent_le A (W ω) hz) a a
  have hXsub_int : Integrable (fun ω ↦ X ω - Xd) P :=
    Integrable.of_bound (hX_meas.sub aemeasurable_const).aestronglyMeasurable
      (2 * (‖A‖ / z.im))
      (.of_forall fun ω ↦ (norm_sub_le _ _).trans (by linarith [hX_bd ω, hXd_bd]))
  have hYsub_int : Integrable (fun ω ↦ Y ω - Yd) P :=
    Integrable.of_bound (hY_meas.sub aemeasurable_const).aestronglyMeasurable
      (2 * (‖A‖ * mNorm / z.im))
      (.of_forall fun ω ↦ (norm_sub_le _ _).trans (by linarith [hY_bd ω, hYd_bd]))
  have hXYsub_int : Integrable (fun ω ↦ (X ω - Xd) * (Y ω - Yd)) P :=
    Integrable.of_bound ((hX_meas.sub aemeasurable_const).mul
      (hY_meas.sub aemeasurable_const)).aestronglyMeasurable
      ((2 * (‖A‖ / z.im)) * (2 * (‖A‖ * mNorm / z.im))) (.of_forall fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul ((norm_sub_le _ _).trans (by linarith [hX_bd ω, hXd_bd]))
          ((norm_sub_le _ _).trans (by linarith [hY_bd ω, hYd_bd])) (norm_nonneg _) (by positivity))
  have hsplit : (∫ ω, X ω * Y ω ∂P) - Xd * Yd =
      (∫ ω, (X ω - Xd) * (Y ω - Yd) ∂P) + (∫ ω, (X ω - Xd) ∂P) * Yd +
        Xd * (∫ ω, (Y ω - Yd) ∂P) := by
    have hpt : (fun ω ↦ X ω * Y ω) = fun ω ↦
        ((X ω - Xd) * (Y ω - Yd) + (X ω - Xd) * Yd + Xd * (Y ω - Yd)) + Xd * Yd :=
      funext fun ω ↦ by ring
    have h12 : Integrable (fun ω ↦ (X ω - Xd) * (Y ω - Yd) + (X ω - Xd) * Yd) P :=
      hXYsub_int.add (hXsub_int.mul_const Yd)
    have h123 : Integrable (fun ω ↦ (X ω - Xd) * (Y ω - Yd) + (X ω - Xd) * Yd +
        Xd * (Y ω - Yd)) P := h12.add (hYsub_int.const_mul Xd)
    rw [hpt, integral_add h123 (integrable_const _), integral_add h12 (hYsub_int.const_mul Xd),
      integral_add hXYsub_int (hXsub_int.mul_const Yd), integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  change ‖(∫ ω, X ω * Y ω ∂P) - Xd * Yd‖ ≤ _
  rw [hsplit]
  have hXsub_eq : ∀ ω, X ω - Xd = star u ⬝ᵥ ((R ω - D) *ᵥ u) := fun ω ↦ by
    dsimp only [X, Xd]; rw [hdiag1, hdiag1, Matrix.sub_mulVec, dotProduct_sub]
  have hYsub_eq : ∀ ω, Y ω - Yd = star w ⬝ᵥ ((R ω - D) *ᵥ u) := fun ω ↦ by
    dsimp only [Y, Yd]; rw [hdiag2, hdiag2, Matrix.sub_mulVec, dotProduct_sub]
  set C_sq : ℝ := 2 * (M₄ + 3) * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) +
    2 * ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
      √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) ^ 2
  set C_bias : ℝ := (‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
    √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2
  have hCsq_nn : 0 ≤ C_sq := by positivity
  have hCbias_nn : 0 ≤ C_bias := by positivity
  have hX_sq_bd : ∫ ω, ‖X ω - Xd‖ ^ 2 ∂P ≤ C_sq * ‖A‖ * ‖A‖ := by
    simp_rw [hXsub_eq]
    exact (integral_norm_bilinear_sub_detResolvent_sq_le hn hA hW u u hz).trans <| by gcongr
  have hY_sq_bd : ∫ ω, ‖Y ω - Yd‖ ^ 2 ∂P ≤ C_sq * (mNorm ^ 2 * ‖A‖) * ‖A‖ := by
    simp_rw [hYsub_eq]
    exact (integral_norm_bilinear_sub_detResolvent_sq_le hn hA hW w u hz).trans <| by gcongr
  have hX_sq_int : Integrable (fun ω ↦ ‖X ω - Xd‖ ^ 2) P :=
    Integrable.of_bound ((hX_meas.sub aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
      ((2 * (‖A‖ / z.im)) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hX_bd ω, hXd_bd])) 2)
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω - Yd‖ ^ 2) P :=
    Integrable.of_bound ((hY_meas.sub aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
      ((2 * (‖A‖ * mNorm / z.im)) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hY_bd ω, hYd_bd])) 2)
  have hterm1 : ‖∫ ω, (X ω - Xd) * (Y ω - Yd) ∂P‖ ≤ C_sq * ‖A‖ ^ 2 * mNorm := by
    have h1 : MemLp (fun ω ↦ ‖X ω - Xd‖) 2 P :=
      (memLp_two_iff_integrable_sq (hX_meas.sub aemeasurable_const).norm.aestronglyMeasurable).2
        hX_sq_int
    have h2 : MemLp (fun ω ↦ ‖Y ω - Yd‖) 2 P :=
      (memLp_two_iff_integrable_sq (hY_meas.sub aemeasurable_const).norm.aestronglyMeasurable).2
        hY_sq_int
    have hcs := integral_mul_le_sqrt_mul_sqrt h1 h2 (fun ω ↦ norm_nonneg _) (fun ω ↦ norm_nonneg _)
    calc ‖∫ ω, (X ω - Xd) * (Y ω - Yd) ∂P‖
        ≤ ∫ ω, ‖X ω - Xd‖ * ‖Y ω - Yd‖ ∂P := by
          simpa only [norm_mul] using
            norm_integral_le_integral_norm (fun ω ↦ (X ω - Xd) * (Y ω - Yd))
      _ ≤ √(∫ ω, ‖X ω - Xd‖ ^ 2 ∂P) * √(∫ ω, ‖Y ω - Yd‖ ^ 2 ∂P) := hcs
      _ ≤ √(C_sq * ‖A‖ * ‖A‖) * √(C_sq * (mNorm ^ 2 * ‖A‖) * ‖A‖) :=
          mul_le_mul (Real.sqrt_le_sqrt hX_sq_bd) (Real.sqrt_le_sqrt hY_sq_bd)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = C_sq * ‖A‖ ^ 2 * mNorm := by
          rw [show C_sq * ‖A‖ * ‖A‖ = C_sq * ‖A‖ ^ 2 by ring,
            show C_sq * (mNorm ^ 2 * ‖A‖) * ‖A‖ = (C_sq * ‖A‖ ^ 2) * mNorm ^ 2 by ring,
            Real.sqrt_mul (by positivity : 0 ≤ C_sq * ‖A‖ ^ 2) (mNorm ^ 2), Real.sqrt_sq hm_nn,
            ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  have hterm2 : ‖(∫ ω, (X ω - Xd) ∂P) * Yd‖ ≤ (‖A‖ * mNorm / z.im) * C_bias * ‖A‖ := by
    rw [norm_mul]
    have hb1 : ‖∫ ω, (X ω - Xd) ∂P‖ ≤ C_bias * ‖A‖ := by
      simp_rw [hXsub_eq]
      calc _ ≤ C_bias * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖u i‖ ^ 2) :=
            norm_integral_bilinear_sub_detResolvent_le hn hA hW u u hz
        _ ≤ C_bias * √‖A‖ * √‖A‖ := by gcongr
        _ = C_bias * ‖A‖ := by rw [mul_assoc, Real.mul_self_sqrt (norm_nonneg A)]
    calc ‖∫ ω, (X ω - Xd) ∂P‖ * ‖Yd‖
        ≤ (C_bias * ‖A‖) * (‖A‖ * mNorm / z.im) :=
          mul_le_mul hb1 hYd_bd (norm_nonneg _) (by positivity)
      _ = (‖A‖ * mNorm / z.im) * C_bias * ‖A‖ := by ring
  have hterm3 : ‖Xd * (∫ ω, (Y ω - Yd) ∂P)‖ ≤ (‖A‖ * mNorm / z.im) * C_bias * ‖A‖ := by
    rw [norm_mul]
    have hb2 : ‖∫ ω, (Y ω - Yd) ∂P‖ ≤ C_bias * mNorm * ‖A‖ := by
      simp_rw [hYsub_eq]
      calc _ ≤ C_bias * √(∑ i : Fin p, ‖w i‖ ^ 2) * √(∑ i : Fin p, ‖u i‖ ^ 2) :=
            norm_integral_bilinear_sub_detResolvent_le hn hA hW w u hz
        _ ≤ C_bias * √(mNorm ^ 2 * ‖A‖) * √‖A‖ := by gcongr
        _ = C_bias * (mNorm * √‖A‖) * √‖A‖ := by
            rw [Real.sqrt_mul (sq_nonneg mNorm), Real.sqrt_sq hm_nn]
        _ = C_bias * mNorm * (√‖A‖ * √‖A‖) := by ring
        _ = C_bias * mNorm * ‖A‖ := by rw [Real.mul_self_sqrt (norm_nonneg A)]
    calc ‖Xd‖ * ‖∫ ω, (Y ω - Yd) ∂P‖
        ≤ (‖A‖ / z.im) * (C_bias * mNorm * ‖A‖) :=
          mul_le_mul hXd_bd hb2 (norm_nonneg _) (by positivity)
      _ = (‖A‖ * mNorm / z.im) * C_bias * ‖A‖ := by ring
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith [hterm1, hterm2, hterm3]

/-- **Unified `O(n⁻¹/²)` excess-kurtosis replacement bound** for any deterministic matrix `M`
with `‖M‖ ≤ mNorm` and `‖Mᵀ‖ ≤ mNorm` (zero `K` dependence). -/
theorem norm_sum_kurtosis_diag_mul_diag_sub_det_le {p n : ℕ} (hn : 0 < n) {K M₄ mNorm : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (M : Matrix (Fin p) (Fin p) ℂ) (hm_nn : 0 ≤ mNorm) (hM_op : ‖M‖ ≤ mNorm)
    (hMt_op : ‖Mᵀ‖ ≤ mNorm) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    let S := ofRealMat (CFC.sqrt A)
    let D := detResolvent P A W z
    let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
      anisotropicLeaveOneOutResolvent A (W ω) j z
    ‖((n : ℂ)⁻¹) * ∑ a : Fin p, (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
        ((∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
          (S * D * S) a a * (S * M * D * S) a a)‖ ≤
      kurtosisErr p n M₄ ‖A‖ mNorm z := by
  intro S D Rj
  by_cases hp : p = 0
  · subst hp
    have hA0 : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    rw [hA0, kurtosisErr_zero_aNorm]; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hM4_nn, _⟩ := m4_and_K_nonneg hW hp j
  let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ anisotropicResolvent A (W ω) z
  have hS_sym : Sᵀ = S := transpose_ofRealMat_cfc_sqrt A
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  have hκ_bd : ∀ a : Fin p, |((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ)| ≤ M₄ + 3 := fun a ↦ by
    have h4_nn : 0 ≤ ∫ ω, W ω a j ^ 4 ∂P := integral_nonneg fun ω ↦ by positivity
    have h4_le : ∫ ω, W ω a j ^ 4 ∂P ≤ M₄ := hW.1.integral_pow_four_entry_le a j
    rw [abs_le]; constructor <;> linarith
  have hmeas_diag : ∀ (f : Ω → Matrix (Fin p) (Fin p) ℂ) (L : Matrix (Fin p) (Fin p) ℂ)
      (a : Fin p), AEMeasurable f P →
      AEMeasurable (fun ω ↦ (L * f ω * S) a a) P := fun f L a hf ↦
    ((Matrix.measurable_apply (i := a) (j := a)).comp
      (measurable_matMul.comp
        ((measurable_matMul.comp (measurable_const.prodMk measurable_id)).prodMk
          measurable_const))).comp_aemeasurable hf
  have hR_m : AEMeasurable R P :=
    (measurable_anisotropicResolvent A z).comp_aemeasurable hW.1.aemeasurable
  have hRj_m : AEMeasurable Rj P :=
    (measurable_anisotropicResolvent A z).comp_aemeasurable
      ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hdiag_bd : ∀ (B : Matrix (Fin p) (Fin p) ℂ), ‖B‖ ≤ z.im⁻¹ →
      (∀ a, ‖(S * B * S) a a‖ ≤ ‖A‖ / z.im) ∧
      (∀ a, ‖(S * M * B * S) a a‖ ≤ ‖A‖ * mNorm / z.im) := fun B hB ↦
    ⟨fun a ↦ norm_entry_sqrt_mul_le hA B hz hB a a,
      fun a ↦ norm_entry_sqrt_mul_mul_le hA M B hM_op hz hB a a⟩
  have hint_prod : ∀ (f : Ω → Matrix (Fin p) (Fin p) ℂ), AEMeasurable f P →
      (∀ ω, ‖f ω‖ ≤ z.im⁻¹) → ∀ a : Fin p,
      Integrable (fun ω ↦ (S * f ω * S) a a * (S * M * f ω * S) a a) P := fun f hf hfb a ↦
    Integrable.of_bound ((hmeas_diag f S a hf).mul (hmeas_diag f (S * M) a hf)).aestronglyMeasurable
      ((‖A‖ / z.im) * (‖A‖ * mNorm / z.im)) (.of_forall fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hdiag_bd (f ω) (hfb ω)).1 a) ((hdiag_bd (f ω) (hfb ω)).2 a)
          (norm_nonneg _) (by positivity))
  -- Split `Rj` vs `R`, and `R` vs `D`
  have hsum_loo : ∑ a : Fin p,
      ‖(∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
        ∫ ω, (S * R ω * S) a a * (S * M * R ω * S) a a ∂P‖ ≤
      2 * ‖A‖ ^ 2 * mNorm / z.im ^ 2 := by
    have hle_int : ∀ a : Fin p,
        ‖(∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
          ∫ ω, (S * R ω * S) a a * (S * M * R ω * S) a a ∂P‖ ≤
        ∫ ω, ‖(S * Rj ω * S) a a * (S * M * Rj ω * S) a a -
          (S * R ω * S) a a * (S * M * R ω * S) a a‖ ∂P := fun a ↦ by
      rw [← integral_sub
        (hint_prod Rj hRj_m (fun ω ↦ l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz) a)
        (hint_prod R hR_m (fun ω ↦ l2_opNorm_anisotropicResolvent_le A (W ω) hz) a)]
      exact norm_integral_le_integral_norm _
    refine (Finset.sum_le_sum fun a _ ↦ hle_int a).trans ?_
    have hsub_int : ∀ a : Fin p, Integrable (fun ω ↦
        ‖(S * Rj ω * S) a a * (S * M * Rj ω * S) a a -
          (S * R ω * S) a a * (S * M * R ω * S) a a‖) P := fun a ↦
      ((hint_prod Rj hRj_m (fun ω ↦ l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz)
        a).sub (hint_prod R hR_m (fun ω ↦ l2_opNorm_anisotropicResolvent_le A (W ω) hz) a)).norm
    rw [← integral_finsetSum Finset.univ fun a _ ↦ hsub_int a]
    have hpt_sum : ∀ ω, ∑ a : Fin p,
        ‖(S * Rj ω * S) a a * (S * M * Rj ω * S) a a -
          (S * R ω * S) a a * (S * M * R ω * S) a a‖ ≤
        2 * ‖A‖ ^ 2 * mNorm / z.im ^ 2 := fun ω ↦ by
      have hterm : ∀ a : Fin p,
          ‖(S * Rj ω * S) a a * (S * M * Rj ω * S) a a -
            (S * R ω * S) a a * (S * M * R ω * S) a a‖ ≤
          ‖(S * (R ω - Rj ω) * S) a a‖ * (‖A‖ * mNorm / z.im) +
          (‖A‖ / z.im) * ‖((S * M) * (R ω - Rj ω) * S) a a‖ := fun a ↦ by
        have hid : (S * Rj ω * S) a a * (S * M * Rj ω * S) a a -
            (S * R ω * S) a a * (S * M * R ω * S) a a =
            -((S * (R ω - Rj ω) * S) a a) * (S * M * Rj ω * S) a a +
            (S * R ω * S) a a * (-(((S * M) * (R ω - Rj ω) * S) a a)) := by
          have h1 : (S * (R ω - Rj ω) * S) a a = (S * R ω * S) a a - (S * Rj ω * S) a a := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
          have h2 : ((S * M) * (R ω - Rj ω) * S) a a =
              (S * M * R ω * S) a a - (S * M * Rj ω * S) a a := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
          rw [h1, h2]; ring
        rw [hid]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_neg]
          exact mul_le_mul_of_nonneg_left
            ((hdiag_bd (Rj ω) (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz)).2 a)
            (norm_nonneg _)
        · rw [norm_mul, norm_neg]
          exact mul_le_mul_of_nonneg_right
            ((hdiag_bd (R ω) (l2_opNorm_anisotropicResolvent_le A (W ω) hz)).1 a)
            (norm_nonneg _)
      have hw1 : ∑ a : Fin p, ‖(S * (R ω - Rj ω) * S) a a‖ ≤ ‖A‖ / z.im := by
        calc ∑ a : Fin p, ‖(S * (R ω - Rj ω) * S) a a‖
            ≤ ‖S‖ * ‖Sᵀ‖ / z.im :=
              sum_norm_diag_mul_resolvent_sub_leaveOneOut_mul_le A (W ω) S S j hz
          _ = ‖S‖ ^ 2 / z.im := by rw [hS_sym, sq]
          _ ≤ ‖A‖ / z.im := by gcongr
      have hw2 : ∑ a : Fin p, ‖((S * M) * (R ω - Rj ω) * S) a a‖ ≤ ‖A‖ * mNorm / z.im := by
        have hSM : ‖S * M‖ ≤ ‖S‖ * mNorm :=
          (Matrix.l2_opNorm_mul S M).trans (mul_le_mul_of_nonneg_left hM_op (norm_nonneg _))
        calc ∑ a : Fin p, ‖((S * M) * (R ω - Rj ω) * S) a a‖
            ≤ ‖S * M‖ * ‖Sᵀ‖ / z.im :=
              sum_norm_diag_mul_resolvent_sub_leaveOneOut_mul_le A (W ω) (S * M) S j hz
          _ ≤ (‖S‖ * mNorm) * ‖S‖ / z.im := by rw [hS_sym]; gcongr
          _ = ‖S‖ ^ 2 * mNorm / z.im := by ring
          _ ≤ ‖A‖ * mNorm / z.im := by gcongr
      calc ∑ a : Fin p, _
          ≤ ∑ a : Fin p, (‖(S * (R ω - Rj ω) * S) a a‖ * (‖A‖ * mNorm / z.im) +
              (‖A‖ / z.im) * ‖((S * M) * (R ω - Rj ω) * S) a a‖) :=
            Finset.sum_le_sum fun a _ ↦ hterm a
        _ = (∑ a : Fin p, ‖(S * (R ω - Rj ω) * S) a a‖) * (‖A‖ * mNorm / z.im) +
            (‖A‖ / z.im) * (∑ a : Fin p, ‖((S * M) * (R ω - Rj ω) * S) a a‖) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (‖A‖ / z.im) * (‖A‖ * mNorm / z.im) +
            (‖A‖ / z.im) * (‖A‖ * mNorm / z.im) := by gcongr
        _ = 2 * ‖A‖ ^ 2 * mNorm / z.im ^ 2 := by ring
    exact (integral_mono_of_nonneg (.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (integrable_const _) (.of_forall hpt_sum)).trans_eq (by simp [probReal_univ])
  rw [norm_mul, norm_inv, Complex.norm_natCast, kurtosisErr_def]
  set E_det : ℝ :=
    (2 * (M₄ + 3) * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) +
      2 * ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
        √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) ^ 2) *
      ‖A‖ ^ 2 * mNorm +
    2 * (‖A‖ * mNorm / z.im) *
      ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
        √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) * ‖A‖
  have hsum_bd : ‖∑ a : Fin p, (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
      ((∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
        (S * D * S) a a * (S * M * D * S) a a)‖ ≤
      (M₄ + 3) * (2 * ‖A‖ ^ 2 * mNorm / z.im ^ 2 + (p : ℝ) * E_det) := by
    calc ‖∑ a : Fin p, _‖
        ≤ ∑ a : Fin p, ‖(((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
            ((∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
              (S * D * S) a a * (S * M * D * S) a a)‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin p, (M₄ + 3) *
            (‖(∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
                ∫ ω, (S * R ω * S) a a * (S * M * R ω * S) a a ∂P‖ + E_det) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hdet := norm_integral_diag_mul_sub_det_le hn hA hW M hm_nn hM_op hMt_op hz a
            have htri : ‖(∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
                  (S * D * S) a a * (S * M * D * S) a a‖ ≤
                ‖(∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
                  ∫ ω, (S * R ω * S) a a * (S * M * R ω * S) a a ∂P‖ + E_det :=
              (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl hdet)
            exact mul_le_mul (hκ_bd a) htri (norm_nonneg _) (by positivity)
      _ = (M₄ + 3) * ((∑ a : Fin p,
            ‖(∫ ω, (S * Rj ω * S) a a * (S * M * Rj ω * S) a a ∂P) -
              ∫ ω, (S * R ω * S) a a * (S * M * R ω * S) a a ∂P‖) + (p : ℝ) * E_det) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (M₄ + 3) * (2 * ‖A‖ ^ 2 * mNorm / z.im ^ 2 + (p : ℝ) * E_det) := by gcongr
  calc (n : ℝ)⁻¹ * ‖∑ a : Fin p, _‖
      ≤ (n : ℝ)⁻¹ * ((M₄ + 3) * (2 * ‖A‖ ^ 2 * mNorm / z.im ^ 2 + (p : ℝ) * E_det)) := by gcongr
    _ = (M₄ + 3) * (2 * ‖A‖ ^ 2 * mNorm / ((n : ℝ) * z.im ^ 2) +
          ((p : ℝ) / (n : ℝ)) * E_det) := by ring

/-- Excess-kurtosis replacement against `edgeK`: averages the per-column diagonal kurtosis sums
over `j : Fin n` and compares with `edgeK n hA κBar (-detBeta / z) z powC`. -/
theorem norm_avg_kurtosis_sub_edgeK_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (powC : ℕ) {z : ℂ} (hz : 0 < z.im) :
    let S := ofRealMat (CFC.sqrt A)
    let D := detResolvent P A W z
    let C := (ofRealMat A) ^ powC
    let κBar : Fin p → ℝ := fun a ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)
    ‖((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) * ∑ a : Fin p,
        (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          (∫ ω, (S * anisotropicLeaveOneOutResolvent A (W ω) j z * S) a a *
            (S * (D * C) * anisotropicLeaveOneOutResolvent A (W ω) j z * S) a a ∂P) -
      edgeK n hA κBar (-detBeta P A W z / z) z powC‖ ≤
      kurtosisErr p n M₄ ‖A‖ (‖A‖ ^ powC / z.im) z := by
  intro S D C κBar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hb_spec := detBeta_spec hA hW.1.aemeasurable hz
  have hb_im : (detBeta P A W z).im ≤ 0 := hb_spec.2.2.1
  have hD_norm : ‖D‖ ≤ z.im⁻¹ := l2_opNorm_detResolvent_le hA hW.1.aemeasurable hz
  have hzm : -z * (-detBeta P A W z / z) = detBeta P A W z := by field_simp [hz_ne]
  have hne : ∀ i : Fin p, detBeta P A W z * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0 :=
    fun i h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Complex.zero_im] at him
      have hle : (detBeta P A W z).im * hA.isHermitian.eigenvalues i ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hb_im (hA.eigenvalues_nonneg i)
      linarith
  have hdiagA : ∀ a : Fin p, (S * D * S) a a = edgeDiagA hA (-detBeta P A W z / z) z a := fun a ↦ by
    have h1 := diag_sqrt_mul_ofRealMat_pow_mul_inv_pow_mul_sqrt hA hne 0 1 a
    simp only [pow_zero, one_mul, pow_one, zero_add] at h1
    rw [edgeDiagA_def]; simp_rw [hzm]
    simpa [S, D, detResolvent_def, mul_assoc] using h1
  have hdiagAC : ∀ a : Fin p,
      (S * (D * C) * D * S) a a = edgeDiagAC hA (-detBeta P A W z / z) z powC a := fun a ↦ by
    have h1 := diag_sqrt_mul_ofRealMat_pow_mul_inv_pow_mul_sqrt hA hne powC 2 a
    have hcomm : S * (D * C) * D * S = S * (C * D ^ 2) * S := by
      have hDCD : D * C * D = C * D ^ 2 := by
        rw [← ofRealMat_pow_mul_detResolvent_comm W z powC, sq, Matrix.mul_assoc]
      calc S * (D * C) * D * S = S * (D * C * D) * S := by simp only [Matrix.mul_assoc]
        _ = S * (C * D ^ 2) * S := by rw [hDCD]
    rw [hcomm, edgeDiagAC_def]
    simp_rw [hzm]
    exact h1
  have hedgeK_eq : edgeK n hA κBar (-detBeta P A W z / z) z powC =
      ((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) * ∑ a : Fin p,
        (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          ((S * D * S) a a * (S * (D * C) * D * S) a a) := by
    rw [edgeK_def]
    simp_rw [← hdiagA, ← hdiagAC, κBar, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hedgeK_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  have hDC_op : ‖D * C‖ ≤ ‖A‖ ^ powC / z.im := by
    calc ‖D * C‖ ≤ ‖D‖ * ‖C‖ := Matrix.l2_opNorm_mul D C
      _ ≤ z.im⁻¹ * ‖A‖ ^ powC :=
          mul_le_mul hD_norm (l2_opNorm_ofRealMat_pow_le A powC) (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ powC / z.im := by ring
  have hDC_sym : (D * C)ᵀ = D * C := by
    have hA_sym : (ofRealMat A)ᵀ = ofRealMat A := by
      rw [← ofRealMat_transpose]
      exact congrArg ofRealMat (by simpa [Matrix.IsHermitian] using hA.isHermitian.eq)
    have hC_sym : Cᵀ = C := by
      dsimp only [C]; rw [Matrix.transpose_pow, hA_sym]
    rw [Matrix.transpose_mul, hC_sym, transpose_detResolvent hA W z,
      ofRealMat_pow_mul_detResolvent_comm W z powC]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
    norm_sum_kurtosis_diag_mul_diag_sub_det_le hn hA hW (D * C) (by positivity) hDC_op
      (by rwa [hDC_sym]) j hz) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Excess-kurtosis replacement against `edgeK0`: averages the per-column diagonal kurtosis sums
over `j : Fin n` and compares with `edgeK0 n hA κBar (-detBeta / z) z`. -/
theorem norm_avg_kurtosis_sub_edgeK0_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {z : ℂ} (hz : 0 < z.im) :
    let S := ofRealMat (CFC.sqrt A)
    let κBar : Fin p → ℝ := fun a ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)
    ‖((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) * ∑ a : Fin p,
        (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          (∫ ω, (S * anisotropicLeaveOneOutResolvent A (W ω) j z * S) a a *
            (S * anisotropicLeaveOneOutResolvent A (W ω) j z * S) a a ∂P) -
      edgeK0 n hA κBar (-detBeta P A W z / z) z‖ ≤
      kurtosisErr p n M₄ ‖A‖ 1 z := by
  intro S κBar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hb_im : (detBeta P A W z).im ≤ 0 := (detBeta_spec hA hW.1.aemeasurable hz).2.2.1
  have hzm : -z * (-detBeta P A W z / z) = detBeta P A W z := by field_simp [hz_ne]
  have hne : ∀ i : Fin p, detBeta P A W z * (hA.isHermitian.eigenvalues i : ℂ) - z ≠ 0 :=
    fun i h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Complex.zero_im] at him
      have hle : (detBeta P A W z).im * hA.isHermitian.eigenvalues i ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hb_im (hA.eigenvalues_nonneg i)
      linarith
  set D := detResolvent P A W z
  have hdiagA : ∀ a : Fin p, (S * D * S) a a = edgeDiagA hA (-detBeta P A W z / z) z a := fun a ↦ by
    have h1 := diag_sqrt_mul_ofRealMat_pow_mul_inv_pow_mul_sqrt hA hne 0 1 a
    simp only [pow_zero, one_mul, pow_one, zero_add] at h1
    rw [edgeDiagA_def]; simp_rw [hzm]
    simpa [S, D, detResolvent_def, mul_assoc] using h1
  have hedgeK0_eq : edgeK0 n hA κBar (-detBeta P A W z / z) z =
      ((n : ℂ)⁻¹) * ∑ j : Fin n, ((n : ℂ)⁻¹) * ∑ a : Fin p,
        (((∫ ω, W ω a j ^ 4 ∂P) - 3 : ℝ) : ℂ) *
          ((S * D * S) a a * (S * (1 : Matrix (Fin p) (Fin p) ℂ) * D * S) a a) := by
    rw [edgeK0_def]
    simp_rw [← hdiagA, sq, Matrix.mul_one, κBar, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have h1_op : ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ ≤ 1 := by
    simpa using l2_opNorm_ofRealMat_pow_le A 0
  rw [hedgeK0_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
    have hstep := norm_sum_kurtosis_diag_mul_diag_sub_det_le hn hA hW (1 : Matrix (Fin p) (Fin p) ℂ)
      zero_le_one h1_op (by simpa [Matrix.transpose_one] using h1_op) j hz
    simpa only [Matrix.mul_one] using hstep) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

end KurtosisReplacement

/-! ### `L²` concentration helpers for `δ_j` and leave-one-out traces -/

section LeaveOneOutConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Explicit `O(n⁻¹)` `L²`-bound for `δ_j = γ_j - n⁻¹ 𝔼[tr(A R)]` (zero `K` dependence). -/
def deltaSqErr (p n : ℕ) (M₄ aNorm : ℝ) (z : ℂ) : ℝ :=
  3 * (2 * M₄ * (p : ℝ) * (aNorm / z.im) ^ 2 / (n : ℝ) ^ 2 +
    (aNorm / ((n : ℝ) * z.im)) ^ 2 +
    4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
      (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
      ((n : ℝ) ^ 2 * z.im ^ 4))

/-- Definitional formula for `deltaSqErr`. -/
theorem deltaSqErr_def (p n : ℕ) (M₄ aNorm : ℝ) (z : ℂ) :
    deltaSqErr p n M₄ aNorm z =
      3 * (2 * M₄ * (p : ℝ) * (aNorm / z.im) ^ 2 / (n : ℝ) ^ 2 +
        (aNorm / ((n : ℝ) * z.im)) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * aNorm ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * aNorm ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n : ℝ) ^ 2 * z.im ^ 4)) := rfl

/-- `deltaSqErr` vanishes when `aNorm = 0`. -/
@[simp] theorem deltaSqErr_zero_aNorm (p n : ℕ) (M₄ : ℝ) (z : ℂ) :
    deltaSqErr p n M₄ 0 z = 0 := by
  simp [deltaSqErr]

/-- Nonnegativity of `deltaSqErr`. -/
theorem deltaSqErr_nonneg {p n : ℕ} {M₄ aNorm : ℝ} (hM4 : 0 ≤ M₄) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ deltaSqErr p n M₄ aNorm z := by
  rw [deltaSqErr_def]; positivity

/-- **`L²` concentration of `δ_j = γ_j - n⁻¹ 𝔼[tr(A R)]`** (zero `K` dependence). -/
theorem integral_norm_anisotropicDelta_sq_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖anisotropicQuadForm A (W ω) j z -
        ((n : ℂ)⁻¹) * ∫ ω', (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2 ∂P ≤
      deltaSqErr p n M₄ ‖A‖ z := by
  by_cases hp : p = 0
  · subst hp
    have hA0 : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    rw [hA0, deltaSqErr_zero_aNorm]; simp [anisotropicQuadForm_def, dotProduct]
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
    rw [anisotropicQuadForm_def, Matrix.mul_sub, Matrix.trace_sub, integral_const_mul]; ring
  have h3sq : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := fun a b c ↦ by
    have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_add_le (a + b) c, norm_add_le a b]
    have h2 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hε_int : Integrable (fun ω ↦ ‖ε ω‖ ^ 2) P := by
    have hmb := aemeasurable_colVec_quadForm_and_bound hA hW (measurable_anisotropicResolvent A z)
      (fun M ↦ l2_opNorm_anisotropicResolvent_le A M hz) j
    have htr_m : AEMeasurable (fun ω ↦
        ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace) P :=
      aemeasurable_const.mul (((Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Matrix.measurable_apply (i := i) (j := i)).comp
        (measurable_matMul.comp (measurable_const.prodMk
          (measurable_anisotropicResolvent A z)))).comp_aemeasurable
        ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
    have hε_m : AEMeasurable ε P := by
      have hrew : ε = fun ω ↦ ((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
          (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ anisotropicColVec A (W ω) j)) -
          ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace :=
        funext fun ω ↦ by dsimp only [ε]; ring
      rw [hrew]; exact hmb.1.sub htr_m
    refine Integrable.of_bound (hε_m.norm.pow_const 2).aestronglyMeasurable
      ((((p : ℝ) / (n : ℝ)) * K ^ 2 * (‖A‖ * z.im⁻¹) + ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im) ^ 2)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have htr_bd : ‖((n : ℂ)⁻¹) *
        (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖ ≤
        ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hop : ‖ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z‖ ≤ ‖A‖ * z.im⁻¹ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (l2_opNorm_ofRealMat_le A)
          (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz) (norm_nonneg _)
          (norm_nonneg A))
      have htr : ‖(ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖ ≤
          (p : ℝ) * (‖A‖ * z.im⁻¹) :=
        (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
      calc (n : ℝ)⁻¹ * ‖_‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖A‖ * z.im⁻¹)) := by gcongr
        _ = ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := by ring
    have hrew : ε ω = ((n : ℂ)⁻¹) * (star (anisotropicColVec A (W ω) j) ⬝ᵥ
        (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ anisotropicColVec A (W ω) j)) -
        ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace := by
      dsimp only [ε]; ring
    rw [hrew]; exact (norm_sub_le _ _).trans (add_le_add (hmb.2 ω) htr_bd)
  have hr₁_bd : ∀ ω, ‖r₁ ω‖ ≤ ‖A‖ / ((n : ℝ) * z.im) := fun ω ↦ by
    dsimp only [r₁]
    rw [norm_mul, norm_inv, Complex.norm_natCast,
      show ofRealMat A * (anisotropicLeaveOneOutResolvent A (W ω) j z -
        anisotropicResolvent A (W ω) z) =
        -(ofRealMat A * (anisotropicResolvent A (W ω) z -
          anisotropicLeaveOneOutResolvent A (W ω) j z)) by noncomm_ring,
      Matrix.trace_neg, norm_neg]
    have h1 := norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A (W ω) (ofRealMat A) j hz
    calc (n : ℝ)⁻¹ * ‖_‖ ≤ (n : ℝ)⁻¹ * (‖ofRealMat A‖ / z.im) := by gcongr
      _ ≤ (n : ℝ)⁻¹ * (‖A‖ / z.im) := by gcongr; exact l2_opNorm_ofRealMat_le A
      _ = ‖A‖ / ((n : ℝ) * z.im) := by ring
  have hr₁_int : Integrable (fun ω ↦ ‖r₁ ω‖ ^ 2) P := by
    have hr₁_m : AEMeasurable r₁ P :=
      aemeasurable_const.mul (((Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Matrix.measurable_apply (i := i) (j := i)).comp
        (measurable_matMul.comp (measurable_const.prodMk
          (((measurable_anisotropicResolvent A z).comp (measurable_zeroCol j)).sub
            (measurable_anisotropicResolvent A z))))).comp_aemeasurable hW.1.aemeasurable)
    exact Integrable.of_bound (hr₁_m.norm.pow_const 2).aestronglyMeasurable
      ((‖A‖ / ((n : ℝ) * z.im)) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hr₁_bd ω) 2)
  have hr₂_int : Integrable (fun ω ↦ ‖r₂ ω‖ ^ 2) P := by
    have htr_m : AEMeasurable (fun ω ↦
        ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace) P :=
      aemeasurable_const.mul (((Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Matrix.measurable_apply (i := i) (j := i)).comp
        (measurable_matMul.comp (measurable_const.prodMk
          (measurable_anisotropicResolvent A z)))).comp_aemeasurable hW.1.aemeasurable)
    have htr_bd : ∀ ω, ‖((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω) z).trace‖ ≤
        ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := fun ω ↦ by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hop : ‖ofRealMat A * anisotropicResolvent A (W ω) z‖ ≤ ‖A‖ * z.im⁻¹ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (l2_opNorm_ofRealMat_le A)
          (l2_opNorm_anisotropicResolvent_le A (W ω) hz) (norm_nonneg _) (norm_nonneg A))
      have htr : ‖(ofRealMat A * anisotropicResolvent A (W ω) z).trace‖ ≤
          (p : ℝ) * (‖A‖ * z.im⁻¹) :=
        (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
      calc (n : ℝ)⁻¹ * ‖_‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖A‖ * z.im⁻¹)) := by gcongr
        _ = ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := by ring
    exact Integrable.of_bound ((htr_m.sub aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
      ((2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im)) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hμ : ‖∫ ω', ((n : ℂ)⁻¹) * (ofRealMat A * anisotropicResolvent A (W ω') z).trace ∂P‖ ≤
            ((p : ℝ) / (n : ℝ)) * ‖A‖ / z.im := by
          simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P)
            (.of_forall htr_bd)
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [htr_bd ω, hμ])) 2)
  have hε_bd : ∫ ω, ‖ε ω‖ ^ 2 ∂P ≤ 2 * M₄ * (p : ℝ) * (‖A‖ / z.im) ^ 2 / (n : ℝ) ^ 2 := by
    have h1 := integral_norm_colVec_quadForm_sub_trace_sq_le hA hW j
      (measurable_anisotropicResolvent A z) (by positivity)
      (fun M ↦ l2_opNorm_anisotropicResolvent_le A M hz)
    have hrew : ∀ ω, ‖ε ω‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ *
        ‖star (anisotropicColVec A (W ω) j) ⬝ᵥ
          (anisotropicLeaveOneOutResolvent A (W ω) j z *ᵥ anisotropicColVec A (W ω) j) -
          (ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖ ^ 2 := fun ω ↦ by
      dsimp only [ε]; rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [hrew]
    rw [integral_const_mul, ← div_eq_inv_mul]
    calc _ ≤ (2 * M₄ * (p : ℝ) * (‖A‖ * z.im⁻¹) ^ 2) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 2 * M₄ * (p : ℝ) * (‖A‖ / z.im) ^ 2 / (n : ℝ) ^ 2 := by ring
  have hr₁_sq_bd : ∫ ω, ‖r₁ ω‖ ^ 2 ∂P ≤ (‖A‖ / ((n : ℝ) * z.im)) ^ 2 :=
    (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
      (.of_forall fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hr₁_bd ω) 2)).trans_eq
      (by simp [probReal_univ])
  have hr₂_sq_bd : ∫ ω, ‖r₂ ω‖ ^ 2 ∂P ≤
      4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 4 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
        ((n : ℝ) ^ 2 * z.im ^ 4) := by
    have h1 := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le hn hA hW
      (ofRealMat A) hz
    have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
    refine h1.trans ?_
    calc 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖ofRealMat A‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            ((n : ℝ) ^ 2 * z.im ^ 4)
        ≤ 4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            ((n : ℝ) ^ 2 * z.im ^ 4) := by gcongr
      _ = _ := by ring
  have hsum_int : Integrable (fun ω ↦ 3 * (‖ε ω‖ ^ 2 + ‖r₁ ω‖ ^ 2 + ‖r₂ ω‖ ^ 2)) P :=
    ((hε_int.add hr₁_int).add hr₂_int).const_mul 3
  simp_rw [hsplit]
  calc ∫ ω, ‖ε ω + r₁ ω + r₂ ω‖ ^ 2 ∂P
      ≤ ∫ ω, 3 * (‖ε ω‖ ^ 2 + ‖r₁ ω‖ ^ 2 + ‖r₂ ω‖ ^ 2) ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hsum_int
          (.of_forall fun ω ↦ h3sq (ε ω) (r₁ ω) (r₂ ω))
    _ = 3 * ((∫ ω, ‖ε ω‖ ^ 2 ∂P) + (∫ ω, ‖r₁ ω‖ ^ 2 ∂P) + ∫ ω, ‖r₂ ω‖ ^ 2 ∂P) := by
        have h12 : Integrable (fun ω ↦ ‖ε ω‖ ^ 2 + ‖r₁ ω‖ ^ 2) P := hε_int.add hr₁_int
        rw [integral_const_mul, integral_add h12 hr₂_int, integral_add hε_int hr₁_int]
    _ ≤ deltaSqErr p n M₄ ‖A‖ z := by
        rw [deltaSqErr_def]; linarith [hε_bd, hr₁_sq_bd, hr₂_sq_bd]

/-- **`L²` concentration of `tr(B R_j)` around `𝔼[tr(B R)]`** (order `O(1)`, zero `K`
dependence). -/
theorem integral_norm_leaveOneOutTrace_sub_integral_sq_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (B : Matrix (Fin p) (Fin p) ℂ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖(B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace -
        ∫ ω', (B * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2 ∂P ≤
      2 * ((‖B‖ / z.im) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4) := by
  by_cases hp : p = 0
  · subst hp
    have hB0 : ‖B‖ = 0 := by rw [Subsingleton.elim B 0, norm_zero]
    simp [hB0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let d₁ : Ω → ℂ := fun ω ↦
    (B * (anisotropicLeaveOneOutResolvent A (W ω) j z - anisotropicResolvent A (W ω) z)).trace
  let d₂ : Ω → ℂ := fun ω ↦
    (B * anisotropicResolvent A (W ω) z).trace -
      ∫ ω', (B * anisotropicResolvent A (W ω') z).trace ∂P
  have hsplit : ∀ ω, (B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace -
      ∫ ω', (B * anisotropicResolvent A (W ω') z).trace ∂P = d₁ ω + d₂ ω := fun ω ↦ by
    dsimp only [d₁, d₂]; rw [Matrix.mul_sub, Matrix.trace_sub]; ring
  have hd₁_bd : ∀ ω, ‖d₁ ω‖ ≤ ‖B‖ / z.im := fun ω ↦ by
    dsimp only [d₁]
    rw [show B * (anisotropicLeaveOneOutResolvent A (W ω) j z - anisotropicResolvent A (W ω) z) =
        -(B * (anisotropicResolvent A (W ω) z - anisotropicLeaveOneOutResolvent A (W ω) j z)) by
          noncomm_ring,
      Matrix.trace_neg, norm_neg]
    exact norm_trace_mul_anisotropicResolvent_sub_leaveOneOut_le A (W ω) B j hz
  have hd₁_int : Integrable (fun ω ↦ ‖d₁ ω‖ ^ 2) P := by
    have hm : AEMeasurable d₁ P :=
      ((Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Matrix.measurable_apply (i := i) (j := i)).comp
        (measurable_matMul.comp (measurable_const.prodMk
          (((measurable_anisotropicResolvent A z).comp (measurable_zeroCol j)).sub
            (measurable_anisotropicResolvent A z))))).comp_aemeasurable hW.1.aemeasurable
    exact Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable ((‖B‖ / z.im) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd₁_bd ω) 2)
  have hd₂_int : Integrable (fun ω ↦ ‖d₂ ω‖ ^ 2) P := by
    have hm : AEMeasurable (fun ω ↦ (B * anisotropicResolvent A (W ω) z).trace) P :=
      ((Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Matrix.measurable_apply (i := i) (j := i)).comp
        (measurable_matMul.comp (measurable_const.prodMk
          (measurable_anisotropicResolvent A z)))).comp_aemeasurable hW.1.aemeasurable
    have hbd : ∀ ω, ‖(B * anisotropicResolvent A (W ω) z).trace‖ ≤ (p : ℝ) * (‖B‖ / z.im) :=
      fun ω ↦ by
        have hop : ‖B * anisotropicResolvent A (W ω) z‖ ≤ ‖B‖ / z.im := by
          calc ‖B * anisotropicResolvent A (W ω) z‖
              ≤ ‖B‖ * z.im⁻¹ := (Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_left (l2_opNorm_anisotropicResolvent_le A (W ω) hz)
                  (norm_nonneg _))
            _ = ‖B‖ / z.im := by ring
        exact (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
    exact Integrable.of_bound ((hm.sub aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
      ((2 * ((p : ℝ) * (‖B‖ / z.im))) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hμ : ‖∫ ω', (B * anisotropicResolvent A (W ω') z).trace ∂P‖ ≤
            (p : ℝ) * (‖B‖ / z.im) := by
          simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hbd)
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hbd ω, hμ])) 2)
  have hd₁_sq : ∫ ω, ‖d₁ ω‖ ^ 2 ∂P ≤ (‖B‖ / z.im) ^ 2 :=
    (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
      (.of_forall fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hd₁_bd ω) 2)).trans_eq
      (by simp [probReal_univ])
  have hd₂_sq : ∫ ω, ‖d₂ ω‖ ^ 2 ∂P ≤
      4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
        (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4 := by
    have hvar := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le hn hA hW B hz
    have hrew : ∀ ω, ‖d₂ ω‖ ^ 2 = (n : ℝ) ^ 2 *
        ‖((n : ℂ)⁻¹) * (B * anisotropicResolvent A (W ω) z).trace -
          ∫ ω', ((n : ℂ)⁻¹) * (B * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2 := fun ω ↦ by
      dsimp only [d₂]
      rw [integral_const_mul, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
        inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn_pos.ne'), one_mul]
    simp_rw [hrew]
    rw [integral_const_mul]
    calc (n : ℝ) ^ 2 * _ ≤ (n : ℝ) ^ 2 * (4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 *
          (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          ((n : ℝ) ^ 2 * z.im ^ 4)) := mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
      _ = _ := by field_simp [hn_pos.ne', hz.ne']
  have h2sq : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b ↦ by
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  simp_rw [hsplit]
  calc ∫ ω, ‖d₁ ω + d₂ ω‖ ^ 2 ∂P
      ≤ ∫ ω, 2 * (‖d₁ ω‖ ^ 2 + ‖d₂ ω‖ ^ 2) ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) ((hd₁_int.add hd₂_int).const_mul 2)
          (.of_forall fun ω ↦ h2sq (d₁ ω) (d₂ ω))
    _ = 2 * ((∫ ω, ‖d₁ ω‖ ^ 2 ∂P) + ∫ ω, ‖d₂ ω‖ ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add hd₁_int hd₂_int]
    _ ≤ _ := by linarith [hd₁_sq, hd₂_sq]

/-- **`L²` concentration of `n⁻¹ tr(B R_j)` around `n⁻¹ tr(B D)`** (order `O(n⁻¹)`, zero `K`
dependence). -/
theorem integral_norm_leaveOneOutTrace_sub_det_sq_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (B : Matrix (Fin p) (Fin p) ℂ) (j : Fin n) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖((n : ℂ)⁻¹) * (B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace -
        ((n : ℂ)⁻¹) * (B * detResolvent P A W z).trace‖ ^ 2 ∂P ≤
      2 * (2 * ((‖B‖ / z.im) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4) /
        (n : ℝ) ^ 2 +
      ((‖z‖ / z.im) * ‖A‖ * ‖B‖ / ((n : ℝ) * z.im ^ 2) +
        √(betaErrSq p n M₄ ‖A‖ z) *
          √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 / ((n : ℝ) * z.im ^ 4) +
            2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖B‖ / z.im ^ 2) ^ 2)) ^ 2) := by
  by_cases hp : p = 0
  · subst hp
    have hB0 : ‖B‖ = 0 := by rw [Subsingleton.elim B 0, norm_zero]
    simp [hB0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set D := detResolvent P A W z
  set μ := ((n : ℂ)⁻¹) * ∫ ω', (B * anisotropicResolvent A (W ω') z).trace ∂P
  let u₁ : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace - μ
  let c₂ : ℂ := μ - ((n : ℂ)⁻¹) * (B * D).trace
  have hsplit : ∀ ω, ((n : ℂ)⁻¹) * (B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace -
      ((n : ℂ)⁻¹) * (B * D).trace = u₁ ω + c₂ := fun ω ↦ by dsimp only [u₁, c₂]; ring
  have h2sq : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b ↦ by
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hu₁_int : Integrable (fun ω ↦ ‖u₁ ω‖ ^ 2) P := by
    have hm : AEMeasurable u₁ P :=
      (aemeasurable_const.mul (((Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Matrix.measurable_apply (i := i) (j := i)).comp
        (measurable_matMul.comp (measurable_const.prodMk
          (measurable_anisotropicResolvent A z)))).comp_aemeasurable
        ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))).sub aemeasurable_const
    refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable
      ((((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) + ‖μ‖) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) 2
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hop : ‖B * anisotropicLeaveOneOutResolvent A (W ω) j z‖ ≤ ‖B‖ / z.im := by
      calc _ ≤ ‖B‖ * z.im⁻¹ := (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_left
              (l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz) (norm_nonneg _))
        _ = ‖B‖ / z.im := by ring
    have htr : ‖(B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace‖ ≤
        (p : ℝ) * (‖B‖ / z.im) :=
      (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ (norm_entry_le_l2_opNorm _ i i).trans hop).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
    calc (n : ℝ)⁻¹ * ‖_‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖B‖ / z.im)) := by gcongr
      _ = ((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) := by ring
  have hu₁_bd : ∫ ω, ‖u₁ ω‖ ^ 2 ∂P ≤
      2 * ((‖B‖ / z.im) ^ 2 +
        4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p : ℝ) / (n : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) / z.im ^ 4) /
        (n : ℝ) ^ 2 := by
    have h1 := integral_norm_leaveOneOutTrace_sub_integral_sq_le hn hA hW B j hz
    have hrew : ∀ ω, ‖u₁ ω‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ *
        ‖(B * anisotropicLeaveOneOutResolvent A (W ω) j z).trace -
          ∫ ω', (B * anisotropicResolvent A (W ω') z).trace ∂P‖ ^ 2 := fun ω ↦ by
      dsimp only [u₁, μ]; rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [hrew]
    rw [integral_const_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hc₂_bd : ‖c₂‖ ^ 2 ≤
      ((‖z‖ / z.im) * ‖A‖ * ‖B‖ / ((n : ℝ) * z.im ^ 2) +
        √(betaErrSq p n M₄ ‖A‖ z) *
          √(4 * M₄ * ((p : ℝ) / (n : ℝ)) * ‖A‖ ^ 2 * ‖B‖ ^ 2 / ((n : ℝ) * z.im ^ 4) +
            2 * (((p : ℝ) / (n : ℝ)) * ‖A‖ * ‖B‖ / z.im ^ 2) ^ 2)) ^ 2 := by
    have hbias := norm_integral_trace_mul_sub_detResolvent_le hn hA hW B hz
    have hc2_eq : c₂ = ((n : ℂ)⁻¹) * ∫ ω, (B * (anisotropicResolvent A (W ω) z - D)).trace ∂P := by
      dsimp only [c₂, μ]
      have hrew : (fun ω ↦ (B * (anisotropicResolvent A (W ω) z - D)).trace) =
          fun ω ↦ (B * anisotropicResolvent A (W ω) z).trace - (B * D).trace :=
        funext fun ω ↦ by rw [Matrix.mul_sub, Matrix.trace_sub]
      rw [hrew, integral_sub (integrable_trace_mul_anisotropicResolvent A hW.1.aemeasurable B hz)
        (integrable_const _), integral_const, probReal_univ, one_smul]
      ring
    rw [hc2_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hbias 2
  simp_rw [hsplit]
  calc ∫ ω, ‖u₁ ω + c₂‖ ^ 2 ∂P
      ≤ ∫ ω, 2 * (‖u₁ ω‖ ^ 2 + ‖c₂‖ ^ 2) ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          ((hu₁_int.add (integrable_const _)).const_mul 2)
          (.of_forall fun ω ↦ h2sq (u₁ ω) c₂)
    _ = 2 * ((∫ ω, ‖u₁ ω‖ ^ 2 ∂P) + ‖c₂‖ ^ 2) := by
        rw [integral_const_mul, integral_add hu₁_int (integrable_const _), integral_const,
          probReal_univ, one_smul]
    _ ≤ _ := by linarith [hu₁_bd, hc₂_bd]

end LeaveOneOutConcentration

end ProbabilityTheory
