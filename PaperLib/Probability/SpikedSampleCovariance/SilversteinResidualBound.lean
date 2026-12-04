module

public import PaperLib.Probability.SpikedSampleCovariance.SilversteinFixedPop

import PaperLib.Probability.RandomMatrix.QuadraticForm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.RankOne
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Quantitative Fixed-Population Silverstein Residual Bound

This module establishes the explicit `O(n⁻¹/² + p⁻¹/²)` fixed-population Silverstein equation
residual bound `ProbabilityTheory.norm_silverstein_residual_fixedPop_le` for any deterministic
positive-semidefinite population matrix `A` with `‖A‖_op ≤ M` and standardized fourth-moment data
matrix `Z`, via Sherman–Morrison leave-one-out decoupling and `L²` resolvent quadratic-form
concentration.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix MatrixOrder

namespace ProbabilityTheory

section SilversteinResidualHelpers

variable {p n : ℕ}

private lemma pos_of_nonempty_fin {m : ℕ} [Nonempty (Fin m)] : 0 < m := by
  simpa using (Fintype.card_pos (α := Fin m))

private lemma frobenius_sq_sandwich_le
    (S M0 R : Matrix (Fin p) (Fin p) ℂ) {ms mm : ℝ} (hms : 0 ≤ ms) (_hmm : 0 ≤ mm)
    (hS : open scoped Matrix.Norms.L2Operator in ‖S‖ ^ 2 ≤ ms)
    (hM0 : open scoped Matrix.Norms.L2Operator in ‖M0‖ ≤ mm)
    {cR : ℝ} (hR : open scoped Matrix.Norms.Frobenius in ‖R‖ ^ 2 ≤ cR) :
    open scoped Matrix.Norms.Frobenius in
    ‖S * M0 * R * S‖ ^ 2 ≤ ms ^ 2 * mm ^ 2 * cR := by
  have h1 :
      ∑ i : Fin p, ∑ j : Fin p, ‖(S * M0 * R * S) i j‖ ^ 2 ≤
        ms ^ 2 * mm ^ 2 * (∑ i : Fin p, ∑ j : Fin p, ‖R i j‖ ^ 2) := by
    open scoped Matrix.Norms.L2Operator in
    have hstep1 := sum_norm_sq_mul_le_l2_opNorm_right (S * M0 * R) S
    have hstep2 := sum_norm_sq_mul_le_l2_opNorm_left S (M0 * R)
    have hstep3 := sum_norm_sq_mul_le_l2_opNorm_left M0 R
    have hsumR_nn : 0 ≤ ∑ i : Fin p, ∑ j : Fin p, ‖R i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Matrix.mul_assoc S M0 R] at hstep1
    have hcomb : ∑ i : Fin p, ∑ j : Fin p, ‖(S * (M0 * R) * S) i j‖ ^ 2 ≤
        (‖S‖ ^ 2 * (‖M0‖ ^ 2 * ∑ i : Fin p, ∑ j : Fin p, ‖R i j‖ ^ 2)) * ‖S‖ ^ 2 :=
      hstep1.trans (mul_le_mul_of_nonneg_right
        (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (sq_nonneg _))) (sq_nonneg _))
    rw [← Matrix.mul_assoc S M0 R] at hcomb
    have hM0_sq : ‖M0‖ ^ 2 ≤ mm ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM0 2
    calc
      ∑ i : Fin p, ∑ j : Fin p, ‖(S * M0 * R * S) i j‖ ^ 2
        ≤ (‖S‖ ^ 2 * ‖S‖ ^ 2) * ‖M0‖ ^ 2 * (∑ i : Fin p, ∑ j : Fin p, ‖R i j‖ ^ 2) := by
          linarith
      _ ≤ (ms * ms) * mm ^ 2 * (∑ i : Fin p, ∑ j : Fin p, ‖R i j‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hsumR_nn
          exact mul_le_mul (mul_le_mul hS hS (sq_nonneg _) hms) hM0_sq (sq_nonneg _) (by positivity)
      _ = ms ^ 2 * mm ^ 2 * (∑ i : Fin p, ∑ j : Fin p, ‖R i j‖ ^ 2) := by ring
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_eq_sum_norm_sq] at hR ⊢
  exact h1.trans (mul_le_mul_of_nonneg_left hR (by positivity))

private lemma frobenius_sq_sqrt_resolvent_sqrt_le
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 ≤ M) (hAM : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M)
    {B : Matrix (Fin p) (Fin p) ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    open scoped Matrix.Norms.Frobenius in
    ‖(CFC.sqrt A).map Complex.ofReal * (B - z • 1)⁻¹ * (CFC.sqrt A).map Complex.ofReal‖ ^ 2 ≤
      M ^ 2 * (p : ℝ) / z.im ^ 2 := by
  have h1 := frobenius_sq_sandwich_le
    ((CFC.sqrt A).map Complex.ofReal) (1 : Matrix (Fin p) (Fin p) ℂ) (B - z • 1)⁻¹
    hM zero_le_one (l2_opNorm_sqrt_sq_le hA hAM)
    (by open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_one_le)
    (by
      open scoped Matrix.Norms.Frobenius in
      simpa only [Fintype.card_fin] using hB.frobenius_norm_inv_sub_smul_one_sq_le hz.ne')
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.mul_one] at h1
  exact h1.trans_eq (by ring)

private lemma deterministic_proxy_spec [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {z w : ℂ}
    (hz : 0 < z.im) (hzw : 0 ≤ (z * w).im) :
    let γ : ℂ := -z * w
    let Ac : Matrix (Fin p) (Fin p) ℂ := A.map Complex.ofReal
    let D : Matrix (Fin p) (Fin p) ℂ := γ • Ac - z • 1
    let M0 : Matrix (Fin p) (Fin p) ℂ := D⁻¹
    D * M0 = 1 ∧ M0 * D = 1 ∧
      (open scoped Matrix.Norms.L2Operator in ‖M0‖ ≤ z.im⁻¹) ∧
      ((p : ℂ)⁻¹) * M0.trace =
        -z⁻¹ * ∫ t : ℝ, (1 + (t : ℂ) * w)⁻¹ ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) := by
  intro γ Ac D M0
  have hAc_h : Ac.IsHermitian := isHermitian_map_ofReal hA.isHermitian
  have hAc_psd : Ac.PosSemidef := posSemidef_map_ofReal hA
  set U := hAc_h.eigenvectorUnitary
  set d : Fin p → ℂ := fun i ↦ γ * (hAc_h.eigenvalues i : ℂ) - z
  have hd_im (i : Fin p) : (d i).im ≤ -z.im := by
    dsimp only [d, γ]
    have hlam : 0 ≤ hAc_h.eigenvalues i := hAc_psd.eigenvalues_nonneg i
    rw [neg_mul, neg_mul, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_add]
    nlinarith
  have hd_norm (i : Fin p) : z.im ≤ ‖d i‖ := by
    have h1 : z.im ≤ |(d i).im| := by
      rw [abs_of_nonpos (by linarith [hd_im i])]
      linarith [hd_im i]
    exact h1.trans (Complex.abs_im_le_norm (d i))
  have hd_ne (i : Fin p) : d i ≠ 0 := fun h ↦ by
    have := hd_norm i
    rw [h, norm_zero] at this
    linarith
  have hD_eq : D = Unitary.conjStarAlgAut ℂ (Matrix (Fin p) (Fin p) ℂ) U (Matrix.diagonal d) := by
    have hspec := hAc_h.spectral_theorem
    have h1 : Ac = Unitary.conjStarAlgAut ℂ (Matrix (Fin p) (Fin p) ℂ) U
        (Matrix.diagonal (fun i ↦ (hAc_h.eigenvalues i : ℂ))) := by
      simpa [Function.comp_def] using hspec
    dsimp only [D]
    rw [h1, ← map_one (Unitary.conjStarAlgAut ℂ (Matrix (Fin p) (Fin p) ℂ) U),
      ← map_smul, ← map_smul, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [d, hij]
  let N : Matrix (Fin p) (Fin p) ℂ :=
    Unitary.conjStarAlgAut ℂ (Matrix (Fin p) (Fin p) ℂ) U (Matrix.diagonal fun i ↦ (d i)⁻¹)
  have hDN : D * N = 1 := by
    rw [hD_eq]
    dsimp only [N]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hd_ne i]
      · simp [hij]
    rw [hdiag, map_one]
  have hND : N * D = 1 := by
    rw [hD_eq]
    dsimp only [N]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hd_ne i]
      · simp [hij]
    rw [hdiag, map_one]
  have hM0_eq : M0 = N := by
    dsimp only [M0]
    have hdet : IsUnit D.det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact ⟨⟨D, N, hDN, hND⟩, rfl⟩
    have hinv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hdet
    calc
      D⁻¹ = D⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = D⁻¹ * (D * N) := by rw [hDN]
      _ = (D⁻¹ * D) * N := (Matrix.mul_assoc _ _ _).symm
      _ = N := by rw [hinv, Matrix.one_mul]
  have hM0_op : open scoped Matrix.Norms.L2Operator in ‖M0‖ ≤ z.im⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    rw [hM0_eq]
    dsimp only [N]
    have hst : star (U : Matrix (Fin p) (Fin p) ℂ) = ↑(star U) := rfl
    rw [Unitary.conjStarAlgAut_apply, hst, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [norm_inv]
    exact inv_anti₀ hz (hd_norm i)
  have hM0_tr : ((p : ℂ)⁻¹) * M0.trace =
      -z⁻¹ * ∫ t : ℝ, (1 + (t : ℂ) * w)⁻¹ ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) := by
    rw [← spectralMeasure_map_ofReal_psd hA.isHermitian, Matrix.integral_spectralMeasure,
      Fintype.card_fin, Complex.real_smul, hM0_eq]
    dsimp only [N]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
    rw [show -z⁻¹ * ((((p : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin p, (1 + (hAc_h.eigenvalues i : ℂ) * w)⁻¹) =
        ((p : ℂ)⁻¹) * ∑ i : Fin p, -z⁻¹ * (1 + (hAc_h.eigenvalues i : ℂ) * w)⁻¹ by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi : d i = (-z) * (1 + (hAc_h.eigenvalues i : ℂ) * w) := by
      dsimp only [d, γ]; ring
    rw [hdi, mul_inv, neg_inv, mul_comm]
  exact ⟨hM0_eq ▸ hDN, hM0_eq ▸ hND, hM0_op, hM0_tr⟩

private lemma sherman_morrison_mulVec
    {B0 : Matrix (Fin p) (Fin p) ℂ} (hB0 : B0.IsHermitian)
    (a : ℝ) (v : Fin p → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    let R := (B0 + (a : ℂ) • vecMulVec v (star v) - z • 1)⁻¹
    let R0 := (B0 - z • 1)⁻¹
    let β := (1 + (a : ℂ) * (star v ⬝ᵥ (R0 *ᵥ v)))⁻¹
    R *ᵥ v = β • (R0 *ᵥ v) := by
  intro R R0 β
  have hden : 1 + (a : ℂ) * (star v ⬝ᵥ (R0 *ᵥ v)) ≠ 0 :=
    hB0.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero a v hz
  have hsm := hB0.inv_add_smul_vecMulVec_sub_smul_one a v hz
  change R = R0 - ((a : ℂ) / (1 + (a : ℂ) * (star v ⬝ᵥ (R0 *ᵥ v)))) •
    vecMulVec (R0 *ᵥ v) (star v ᵥ* R0) at hsm
  rw [hsm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    ← dotProduct_mulVec, op_smul_eq_smul, smul_smul]
  have hcoef : (1 : ℂ) - ((a : ℂ) / (1 + (a : ℂ) * (star v ⬝ᵥ (R0 *ᵥ v)))) *
      (star v ⬝ᵥ (R0 *ᵥ v)) = β := by
    dsimp only [β]
    field_simp [hden]
    ring
  rw [← hcoef, sub_smul, one_smul]

private lemma companion_eq_avg_beta_deterministic [Nonempty (Fin p)] [Nonempty (Fin n)]
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : 0 < z.im) :
    let Bc := (Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal
    let R := (Bc - z • 1)⁻¹
    let mtilde := ((p : ℂ) / (n : ℂ)) * (((p : ℂ)⁻¹) * R.trace) +
      (((p : ℂ) / (n : ℂ)) - 1) / z
    let β : Fin n → ℂ := fun j ↦
      (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        (star (coloredVec A Z j) ⬝ᵥ
          (((Matrix.anisotropicSampleCovariance A (eraseCol j Z)).map Complex.ofReal - z • 1)⁻¹ *ᵥ
            coloredVec A Z j)))⁻¹;
    -z * mtilde = ((n : ℂ)⁻¹) * ∑ j : Fin n, β j := by
  intro Bc R mtilde β
  have hBc_h : Bc.IsHermitian :=
    isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A Z)
  have hdet : IsUnit (Bc - z • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hBc_h.isUnit_sub_smul_one_of_im_ne_zero hz.ne')
  have hR_id : R * (Bc - z • 1) = 1 := Matrix.nonsing_inv_mul _ hdet
  have htr_id : (R * Bc).trace - z * R.trace = (p : ℂ) := by
    have h1 := congrArg Matrix.trace hR_id
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at h1
    exact h1
  have hRB_tr : (R * Bc).trace = (n : ℂ) - ∑ j : Fin n, β j := by
    have hBc_sum := anisotropicComplex_eq_sum_vecMulVec A Z
    change Bc = ∑ j : Fin n, (((n : ℝ)⁻¹ : ℝ) : ℂ) •
      vecMulVec (coloredVec A Z j) (star (coloredVec A Z j)) at hBc_sum
    conv_lhs => rw [hBc_sum]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have heach (j : Fin n) :
        (R * ((((n : ℝ)⁻¹ : ℝ) : ℂ) •
          vecMulVec (coloredVec A Z j) (star (coloredVec A Z j)))).trace = 1 - β j := by
      let B0 := (Matrix.anisotropicSampleCovariance A (eraseCol j Z)).map Complex.ofReal
      let R0 := (B0 - z • 1)⁻¹
      let v := coloredVec A Z j
      have hB0_h : B0.IsHermitian :=
        isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A (eraseCol j Z))
      have hden : 1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ (R0 *ᵥ v)) ≠ 0 :=
        hB0_h.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero ((n : ℝ)⁻¹) v hz.ne'
      have hR_eq : R = (B0 + (((n : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec v (star v) - z • 1)⁻¹ := by
        dsimp only [R, Bc, B0, v]
        rw [anisotropicComplex_sub_eraseCol A Z j]
      have hRv : R *ᵥ v = β j • (R0 *ᵥ v) := by
        rw [hR_eq]
        exact sherman_morrison_mulVec hB0_h ((n : ℝ)⁻¹) v hz.ne'
      have hmul_vmv : R * vecMulVec v (star v) = vecMulVec (R *ᵥ v) (star v) := by
        ext a b
        simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
          mul_assoc]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hmul_vmv, Matrix.trace_vecMulVec,
        dotProduct_comm (R *ᵥ v) (star v), hRv, dotProduct_smul, smul_eq_mul]
      set x : ℂ := (((n : ℝ)⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ (R0 *ᵥ v))
      have hβx : β j = (1 + x)⁻¹ := rfl
      have hlhs : (((n : ℝ)⁻¹ : ℝ) : ℂ) * (β j * (star v ⬝ᵥ (R0 *ᵥ v))) = (1 + x)⁻¹ * x := by
        rw [hβx]; dsimp only [x]; ring
      rw [hlhs, hβx]
      apply mul_left_cancel₀ hden
      rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hden, one_mul]
      ring
    simp_rw [heach, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_nonempty_fin (m := p)).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_nonempty_fin (m := n)).ne'
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hz; exact lt_irrefl _ hz
  have hsum_beta : ∑ j : Fin n, β j = (n : ℂ) - (p : ℂ) - z * R.trace := by
    linear_combination hRB_tr - htr_id
  rw [hsum_beta]
  dsimp only [mtilde]
  field_simp [hp_ne, hn_ne, hz0]
  ring

private lemma coloredVec_eq_mulVec (A : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    coloredVec A Z j = (CFC.sqrt A).map Complex.ofReal *ᵥ colVec Z j := by
  ext i
  simp [coloredVec_apply, colVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma quad_color_eq (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ)
    (j : Fin n) (Kmat : Matrix (Fin p) (Fin p) ℂ) :
    star (coloredVec A Z j) ⬝ᵥ (Kmat *ᵥ coloredVec A Z j) =
      star (colVec Z j) ⬝ᵥ
        (((CFC.sqrt A).map Complex.ofReal * Kmat * (CFC.sqrt A).map Complex.ofReal) *ᵥ
          colVec Z j) := by
  set SA : Matrix (Fin p) (Fin p) ℂ := (CFC.sqrt A).map Complex.ofReal
  have hSA_h : SA.IsHermitian := isHermitian_sqrtComplex A
  rw [coloredVec_eq_mulVec A Z j]
  rw [Matrix.mul_assoc SA Kmat SA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hki : star (SA i k) = SA k i := by
    simpa [conjTranspose_apply] using congrFun (congrFun hSA_h.eq k) i
  rw [hki]; ring

private lemma measurable_beta_fn (A : Matrix (Fin p) (Fin p) ℝ) (j : Fin n) (z : ℂ) :
    Measurable (fun Z0 : Matrix (Fin p) (Fin n) ℝ ↦
      (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        (star (coloredVec A Z0 j) ⬝ᵥ
          (((Matrix.anisotropicSampleCovariance A (eraseCol j Z0)).map Complex.ofReal - z • 1)⁻¹ *ᵥ
            coloredVec A Z0 j)))⁻¹) := by
  have hcol_m : Measurable (fun Z0 : Matrix (Fin p) (Fin n) ℝ ↦ coloredVec A Z0 j) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [coloredVec_eq_mulVec, Matrix.mulVec, dotProduct, colVec_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply j).comp (measurable_pi_apply k))).const_mul _
  have hR0_m : Measurable (fun Z0 : Matrix (Fin p) (Fin n) ℝ ↦
      ((Matrix.anisotropicSampleCovariance A (eraseCol j Z0)).map Complex.ofReal - z • 1)⁻¹) :=
    (measurable_resolvent_complex z).comp ((measurable_anisotropicComplex A).comp
      (measurable_eraseCol j))
  have hquad_m : Measurable (fun Z0 : Matrix (Fin p) (Fin n) ℝ ↦
      star (coloredVec A Z0 j) ⬝ᵥ
        (((Matrix.anisotropicSampleCovariance A (eraseCol j Z0)).map Complex.ofReal - z • 1)⁻¹ *ᵥ
          coloredVec A Z0 j)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      (continuous_star.measurable.comp ((measurable_pi_apply a).comp hcol_m)).mul
        (Finset.measurable_sum Finset.univ fun b _ ↦
          (((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hR0_m))).mul
            ((measurable_pi_apply b).comp hcol_m))
  exact ((hquad_m.const_mul _).const_add 1).inv

end SilversteinResidualHelpers

/-! ### Stage 1: Leave-one-out `β_j` concentration around `γ = -z * E[m̃]` -/

section BetaConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]

private lemma beta_l2_concentration
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 ≤ M) (hAM : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ} (hM₄ : 0 < M₄)
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) :
    let mtilde : Ω → ℂ := fun ω ↦
      ((p : ℂ) / (n : ℂ)) *
        resolventTransform
          ((Matrix.anisotropicSampleCovariance A (Z ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A (Z ω)) : Measure ℝ) z +
        (((p : ℂ) / (n : ℂ)) - 1) / z
    let γ : ℂ := -z * ∫ ω, mtilde ω ∂P
    let β : Fin n → Ω → ℂ := fun j ω ↦
      let B0 := (Matrix.anisotropicSampleCovariance A (eraseCol j (Z ω))).map Complex.ofReal
      let R0 := (B0 - z • 1)⁻¹
      (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * (star (coloredVec A (Z ω) j) ⬝ᵥ (R0 *ᵥ coloredVec A (Z ω) j)))⁻¹
    let r : ℝ := (p : ℝ) / (n : ℝ)
    let Eβ : ℝ := (‖z‖ / z.im) ^ 4 * (3 * M ^ 2 * (2 * M₄ * r + 3) / ((n : ℝ) * z.im ^ 2))
    (∀ j, MemLp (β j) 2 P) ∧ (∀ j, ∫ ω, ‖γ - β j ω‖ ^ 2 ∂P ≤ 4 * Eβ) := by
  intro mtilde γ β r Eβ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr pos_of_nonempty_fin
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_nonempty_fin (m := n)).ne'
  let Ac : Matrix (Fin p) (Fin p) ℂ := A.map Complex.ofReal
  let SA : Matrix (Fin p) (Fin p) ℂ := (CFC.sqrt A).map Complex.ofReal
  have hAc_psd : Ac.PosSemidef := posSemidef_map_ofReal hA
  have hAc_op : open scoped Matrix.Norms.L2Operator in ‖Ac‖ ≤ M := by
    open scoped Matrix.Norms.L2Operator in
    rw [l2_opNorm_map_ofReal hA.isHermitian]; exact hAM
  have hSA_sq : SA * SA = Ac := sqrtComplex_mul_sqrtComplex hA
  let Bc (ω : Ω) : Matrix (Fin p) (Fin p) ℂ :=
    (Matrix.anisotropicSampleCovariance A (Z ω)).map Complex.ofReal
  let R (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := (Bc ω - z • 1)⁻¹
  let B0 (j : Fin n) (ω : Ω) : Matrix (Fin p) (Fin p) ℂ :=
    (Matrix.anisotropicSampleCovariance A (eraseCol j (Z ω))).map Complex.ofReal
  let R0 (j : Fin n) (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := (B0 j ω - z • 1)⁻¹
  have hBc_psd (ω : Ω) : (Bc ω).PosSemidef :=
    posSemidef_map_ofReal (Matrix.posSemidef_anisotropicSampleCovariance A (Z ω))
  have hB0_psd (j : Fin n) (ω : Ω) : (B0 j ω).PosSemidef :=
    posSemidef_map_ofReal (Matrix.posSemidef_anisotropicSampleCovariance A (eraseCol j (Z ω)))
  let v (j : Fin n) (ω : Ω) : Fin p → ℂ := coloredVec A (Z ω) j
  let q (j : Fin n) (ω : Ω) : ℂ := (((n : ℝ)⁻¹ : ℝ) : ℂ) * (star (v j ω) ⬝ᵥ (R0 j ω *ᵥ v j ω))
  have hβ_bd (j : Fin n) (ω : Ω) : ‖β j ω‖ ≤ ‖z‖ / z.im :=
    norm_inv_one_add_mul_dotProduct_inv_sub_smul_one_le (hB0_psd j ω) hz (by positivity) (v j ω)
  have hβ_mem (j : Fin n) : MemLp (β j) 2 P :=
    MemLp.of_bound
      ((measurable_beta_fn A j z).comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
      (‖z‖ / z.im) (ae_of_all _ (hβ_bd j))
  let tAll (ω : Ω) : ℂ := ((n : ℂ)⁻¹) * (Ac * R ω).trace
  let t0 : ℂ := ∫ ω, tAll ω ∂P
  let β0 : ℂ := (1 + t0)⁻¹
  have htAll_meas : Measurable (fun Z0 : Matrix (Fin p) (Fin n) ℝ ↦
      ((n : ℂ)⁻¹) *
        (Ac * ((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹).trace) :=
    (measurable_trace_matrix.comp ((measurable_mul_left_matrix Ac).comp
      ((measurable_resolvent_complex z).comp (measurable_anisotropicComplex A)))).const_mul _
  have htAll_bd (Z0 : Matrix (Fin p) (Fin n) ℝ) :
      ‖((n : ℂ)⁻¹) *
        (Ac * ((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹).trace‖ ≤
        (p : ℝ) * M / ((n : ℝ) * z.im) := by
    open scoped Matrix.Norms.L2Operator in
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hBh := isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A Z0)
    have htr := Matrix.norm_trace_le_card_mul_l2_opNorm
      (Ac * ((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹)
    simp only [Fintype.card_fin] at htr
    have hmul : ‖Ac * ((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹‖ ≤
        M * z.im⁻¹ := (norm_mul_le _ _).trans (mul_le_mul hAc_op
          (by simpa only [RCLike.im_to_complex, abs_of_pos hz] using
            hBh.l2_opNorm_inv_sub_smul_one_le hz.ne')
          (norm_nonneg _) hM)
    exact (mul_le_mul_of_nonneg_left
      (htr.trans (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _))) (by positivity)).trans_eq
      (by ring)
  have htAll_mem : MemLp tAll 2 P := memLp_two_bounded_diff_complex hZ htAll_meas htAll_bd
  have htAll_int : Integrable tAll P := htAll_mem.integrable one_le_two
  have hzt0 : 0 ≤ (z * t0).im := by
    have hswap : (z * t0).im = ∫ ω, (z * tAll ω).im ∂P := by
      dsimp only [t0]
      rw [← integral_const_mul]
      simpa using (Complex.imCLM.integral_comp_comm (htAll_int.const_mul z)).symm
    rw [hswap]
    refine integral_nonneg fun ω ↦ ?_
    dsimp only [tAll]
    rw [← mul_assoc, mul_comm z ((n : ℂ)⁻¹), mul_assoc,
      show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.im_ofReal_mul]
    exact mul_nonneg (by positivity)
      (im_mul_trace_mul_inv_sub_smul_one_nonneg hAc_psd (hBc_psd ω) hz)
  have h1t0_im : z.im ≤ (z * (1 + t0)).im := by
    rw [mul_add, mul_one, Complex.add_im]; linarith
  have h1t0_ne : 1 + t0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, Complex.zero_im] at h1t0_im; linarith
  have hβ0_bd : ‖β0‖ ≤ ‖z‖ / z.im := by
    have hnorm_ge : z.im ≤ ‖z‖ * ‖1 + t0‖ := by
      rw [← norm_mul]
      exact h1t0_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have h1t0_pos : 0 < ‖1 + t0‖ := norm_pos_iff.mpr h1t0_ne
    dsimp only [β0]
    rw [norm_inv, le_div_iff₀ hz, inv_mul_le_iff₀ h1t0_pos]
    linarith
  have hβ_sub_β0_sq (j : Fin n) : ∫ ω, ‖β j ω - β0‖ ^ 2 ∂P ≤ Eβ := by
    let M1 (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := SA * R0 j ω * SA
    have hM1_meas : AEMeasurable M1 P :=
      ((measurable_mul_right_matrix SA).comp ((measurable_mul_left_matrix SA).comp
        ((measurable_resolvent_complex z).comp ((measurable_anisotropicComplex A).comp
          (measurable_eraseCol j))))).comp_aemeasurable hZ.aemeasurable
    have hM1_ind : IndepFun M1 (fun ω i ↦ (Z ω i j : ℂ)) P :=
      (indepFun_eraseCol_colVec hZ j).comp
        ((measurable_mul_right_matrix SA).comp ((measurable_mul_left_matrix SA).comp
          ((measurable_resolvent_complex z).comp (measurable_anisotropicComplex A)))) measurable_id
    have hM1_frob : ∀ᵐ ω ∂P, open scoped Matrix.Norms.Frobenius in
        ‖M1 ω‖ ^ 2 ≤ M ^ 2 * (p : ℝ) / z.im ^ 2 :=
      ae_of_all _ fun ω ↦ frobenius_sq_sqrt_resolvent_sqrt_le hA hM hAM (hB0_psd j ω).isHermitian hz
    have hmean_c (i : Fin p) : ∫ ω, (Z ω i j : ℂ) ∂P = 0 := by
      rw [integral_complex_ofReal, hZ.integral_entry i j, Complex.ofReal_zero]
    have hvar_c (i : Fin p) : ∫ ω, ‖(Z ω i j : ℂ)‖ ^ 2 ∂P = 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hZ.integral_sq_entry i j
    have hm4_c (i : Fin p) : ∫ ω, ‖(Z ω i j : ℂ)‖ ^ 4 ∂P ≤ M₄ := by
      have heq (ω : Ω) : ‖(Z ω i j : ℂ)‖ ^ 4 = (Z ω i j) ^ 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          show |Z ω i j| ^ 4 = (|Z ω i j| ^ 2) ^ 2 by ring, sq_abs]; ring
      simpa only [heq] using hZ.integral_pow_four_entry_le i j
    have hqf_L2 : MemLp (fun ω ↦ star (colVec (Z ω) j) ⬝ᵥ (M1 ω *ᵥ colVec (Z ω) j) -
        ((1 : ℝ) : ℂ) * (M1 ω).trace) 2 P :=
      memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun hM1_meas hM1_ind
        (iIndepFun_colVec hZ j) (fun i ↦ memLp_four_ofReal_entry_psd hZ i j)
        hmean_c hvar_c hm4_c hM₄.le (by positivity) hM1_frob
    have hqf_bd : ∫ ω, ‖star (colVec (Z ω) j) ⬝ᵥ (M1 ω *ᵥ colVec (Z ω) j) -
        ((1 : ℝ) : ℂ) * (M1 ω).trace‖ ^ 2 ∂P ≤ 2 * M₄ * (M ^ 2 * (p : ℝ) / z.im ^ 2) :=
      integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun hM1_meas hM1_ind
        (iIndepFun_colVec hZ j) (fun i ↦ memLp_four_ofReal_entry_psd hZ i j)
        hmean_c hvar_c hm4_c hM₄.le (by positivity) hM1_frob
    let t_j (ω : Ω) : ℂ := ((n : ℂ)⁻¹) * (Ac * R0 j ω).trace
    have hM1_tr (ω : Ω) : (M1 ω).trace = (Ac * R0 j ω).trace := by
      dsimp only [M1]
      rw [Matrix.trace_mul_cycle, hSA_sq]
    have h1_eq (ω : Ω) : q j ω - t_j ω =
        ((n : ℂ)⁻¹) * (star (colVec (Z ω) j) ⬝ᵥ (M1 ω *ᵥ colVec (Z ω) j) -
          ((1 : ℝ) : ℂ) * (M1 ω).trace) := by
      dsimp only [q, t_j]
      rw [quad_color_eq A (Z ω) j (R0 j ω), hM1_tr ω, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_one, one_mul, mul_sub]
    have h1_int : Integrable (fun ω ↦ ‖q j ω - t_j ω‖ ^ 2) P := by
      have hL2 := hqf_L2.const_mul ((n : ℂ)⁻¹)
      exact ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2).congr
        (ae_of_all _ fun ω ↦ by dsimp only; rw [h1_eq ω])
    have h1_bd : ∫ ω, ‖q j ω - t_j ω‖ ^ 2 ∂P ≤ 2 * M₄ * M ^ 2 * r / ((n : ℝ) * z.im ^ 2) := by
      have hrew (ω : Ω) : ‖q j ω - t_j ω‖ ^ 2 =
          ((n : ℝ) ^ 2)⁻¹ * ‖star (colVec (Z ω) j) ⬝ᵥ (M1 ω *ᵥ colVec (Z ω) j) -
            ((1 : ℝ) : ℂ) * (M1 ω).trace‖ ^ 2 := by
        rw [h1_eq ω, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      rw [integral_congr_ae (ae_of_all _ hrew), integral_const_mul]
      calc
        ((n : ℝ) ^ 2)⁻¹ * ∫ ω, ‖_‖ ^ 2 ∂P
          ≤ ((n : ℝ) ^ 2)⁻¹ * (2 * M₄ * (M ^ 2 * (p : ℝ) / z.im ^ 2)) :=
            mul_le_mul_of_nonneg_left hqf_bd (by positivity)
        _ = 2 * M₄ * M ^ 2 * r / ((n : ℝ) * z.im ^ 2) := by
            dsimp only [r]; field_simp [hn_pos.ne', hz.ne']
    have h2_pt (ω : Ω) : ‖t_j ω - tAll ω‖ ≤ M / ((n : ℝ) * z.im) := by
      open scoped Matrix.Norms.L2Operator in
      have hsub : t_j ω - tAll ω = ((n : ℂ)⁻¹) * (Ac * (R0 j ω - R ω)).trace := by
        dsimp only [t_j, tAll]; rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.mul_sub]
      rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
      have hbd := norm_trace_mul_inv_sub_smul_one_sub_le_psd (D := Ac)
        (hB0_psd j ω).isHermitian (hBc_psd ω).isHermitian hz.ne'
      rw [abs_of_pos hz] at hbd
      have hr1 : ((B0 j ω - Bc ω).rank : ℝ) ≤ 1 := by
        have hneg : B0 j ω - Bc ω = -(Bc ω - B0 j ω) := by abel
        rw [hneg, Matrix.rank_neg]
        exact_mod_cast rank_anisotropicComplex_sub_eraseCol_le_one A (Z ω) j
      calc
        (n : ℝ)⁻¹ * ‖_‖ ≤ (n : ℝ)⁻¹ * (1 * M / z.im) := by
          refine mul_le_mul_of_nonneg_left (hbd.trans ?_) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul hr1 hAc_op (norm_nonneg _) zero_le_one) hz.le
        _ = M / ((n : ℝ) * z.im) := by ring
    have h2_int : Integrable (fun ω ↦ ‖t_j ω - tAll ω‖ ^ 2) P := by
      have ht_j_m : AEMeasurable t_j P :=
        ((measurable_trace_matrix.comp ((measurable_mul_left_matrix Ac).comp
          ((measurable_resolvent_complex z).comp ((measurable_anisotropicComplex A).comp
            (measurable_eraseCol j))))).const_mul _).comp_aemeasurable hZ.aemeasurable
      have hmem : MemLp (fun ω ↦ t_j ω - tAll ω) 2 P :=
        MemLp.of_bound
          (ht_j_m.sub (htAll_meas.comp_aemeasurable hZ.aemeasurable)).aestronglyMeasurable
          (M / ((n : ℝ) * z.im)) (ae_of_all _ h2_pt)
      exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
    have h2_bd : ∫ ω, ‖t_j ω - tAll ω‖ ^ 2 ∂P ≤ M ^ 2 / ((n : ℝ) * z.im ^ 2) := by
      have h1 : ∫ ω, ‖t_j ω - tAll ω‖ ^ 2 ∂P ≤ (M / ((n : ℝ) * z.im)) ^ 2 :=
        (integral_mono h2_int (integrable_const _) (fun ω ↦
          pow_le_pow_left₀ (norm_nonneg _) (h2_pt ω) 2)).trans_eq (by simp)
      refine h1.trans ?_
      rw [div_pow, mul_pow]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (pos_of_nonempty_fin (m := n))
      have hle : (n : ℝ) * z.im ^ 2 ≤ (n : ℝ) ^ 2 * z.im ^ 2 := by
        rw [sq (n : ℝ)]
        have hn_sq : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
          (one_mul (n : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_right hn1 hn_pos.le)
        exact mul_le_mul_of_nonneg_right hn_sq (sq_nonneg _)
      exact div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) hle
    have h3_int : Integrable (fun ω ↦ ‖tAll ω - t0‖ ^ 2) P := by
      have hmem := htAll_mem.sub (memLp_const t0)
      exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
    have h3_bd : ∫ ω, ‖tAll ω - t0‖ ^ 2 ∂P ≤ 2 * M ^ 2 / ((n : ℝ) * z.im ^ 2) :=
      integral_norm_trace_mul_resolvent_sub_mean_sq_le hA hM hAM hZ hz
    have hβ_pt (ω : Ω) : ‖β j ω - β0‖ ^ 2 ≤
        (‖z‖ / z.im) ^ 4 * (3 * (‖q j ω - t_j ω‖ ^ 2 + ‖t_j ω - tAll ω‖ ^ 2 +
          ‖tAll ω - t0‖ ^ 2)) := by
      have h1q_ne : 1 + q j ω ≠ 0 :=
        (hB0_psd j ω).isHermitian.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero
          ((n : ℝ)⁻¹) (v j ω) hz.ne'
      have hdiff_β : β j ω - β0 = -β j ω * β0 * (q j ω - t0) := by
        have hβ_eq : β j ω = (1 + q j ω)⁻¹ := rfl
        rw [hβ_eq]
        dsimp only [β0]
        field_simp [h1q_ne, h1t0_ne]
        ring
      have hq_tri : ‖q j ω - t0‖ ≤
          ‖q j ω - t_j ω‖ + ‖t_j ω - tAll ω‖ + ‖tAll ω - t0‖ := by
        have hsp : q j ω - t0 = (q j ω - t_j ω) + (t_j ω - tAll ω) + (tAll ω - t0) := by ring
        rw [hsp]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hq_sq : ‖q j ω - t0‖ ^ 2 ≤
          3 * (‖q j ω - t_j ω‖ ^ 2 + ‖t_j ω - tAll ω‖ ^ 2 + ‖tAll ω - t0‖ ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hq_tri 2
        nlinarith [sq_nonneg (‖q j ω - t_j ω‖ - ‖t_j ω - tAll ω‖),
          sq_nonneg (‖q j ω - t_j ω‖ - ‖tAll ω - t0‖),
          sq_nonneg (‖t_j ω - tAll ω‖ - ‖tAll ω - t0‖)]
      have hβ_le : ‖β j ω - β0‖ ≤ (‖z‖ / z.im) ^ 2 * ‖q j ω - t0‖ := by
        rw [hdiff_β, norm_mul, norm_mul, norm_neg, sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hβ_bd j ω) hβ0_bd (norm_nonneg _) (by positivity)) (norm_nonneg _)
      calc
        ‖β j ω - β0‖ ^ 2 ≤ ((‖z‖ / z.im) ^ 2 * ‖q j ω - t0‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hβ_le 2
        _ = (‖z‖ / z.im) ^ 4 * ‖q j ω - t0‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq_sq (by positivity)
    have hβ_sub_int : Integrable (fun ω ↦ ‖β j ω - β0‖ ^ 2) P := by
      have hm := (hβ_mem j).sub (memLp_const β0)
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    have h12_int : Integrable (fun ω ↦ ‖q j ω - t_j ω‖ ^ 2 + ‖t_j ω - tAll ω‖ ^ 2) P :=
      h1_int.add h2_int
    have h123_int : Integrable (fun ω ↦
        ‖q j ω - t_j ω‖ ^ 2 + ‖t_j ω - tAll ω‖ ^ 2 + ‖tAll ω - t0‖ ^ 2) P :=
      h12_int.add h3_int
    refine (integral_mono hβ_sub_int ((h123_int.const_mul 3).const_mul _) hβ_pt).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_add h12_int h3_int,
      integral_add h1_int h2_int]
    have hsum_le :
        (∫ ω, ‖q j ω - t_j ω‖ ^ 2 ∂P) + (∫ ω, ‖t_j ω - tAll ω‖ ^ 2 ∂P) +
            (∫ ω, ‖tAll ω - t0‖ ^ 2 ∂P) ≤
          M ^ 2 * (2 * M₄ * r + 3) / ((n : ℝ) * z.im ^ 2) :=
      (add_le_add (add_le_add h1_bd h2_bd) h3_bd).trans_eq (by ring)
    calc
      (‖z‖ / z.im) ^ 4 * (3 * _) ≤
          (‖z‖ / z.im) ^ 4 * (3 * (M ^ 2 * (2 * M₄ * r + 3) / ((n : ℝ) * z.im ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) (by positivity)
      _ = Eβ := by dsimp only [Eβ]; ring
  have hγ_eq_avg : γ = ((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, β j ω ∂P := by
    have hpt_eq (ω : Ω) : -z * mtilde ω = ((n : ℂ)⁻¹) * ∑ j : Fin n, β j ω := by
      dsimp only [mtilde, β]
      rw [resolventTransform_anisotropic_eq_inv_card_trace A (Z ω) hz.ne']
      exact companion_eq_avg_beta_deterministic A (Z ω) hz
    dsimp only [γ]
    rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hpt_eq), integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (hβ_mem j).integrable one_le_two]
  have hγ_sub_β0 : ‖γ - β0‖ ≤ Real.sqrt Eβ := by
    have hdiff : γ - β0 = ((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, (β j ω - β0) ∂P := by
      rw [hγ_eq_avg]
      have h1 : β0 = ((n : ℂ)⁻¹) * ∑ _j : Fin n, ∫ _ω, β0 ∂P := by simp [hn_ne]
      conv_lhs => rw [h1]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_sub ((hβ_mem j).integrable one_le_two) (integrable_const β0)]
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ j : Fin n, ∫ ω, (β j ω - β0) ∂P‖ ≤ (n : ℝ) * Real.sqrt Eβ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j : Fin n, ‖∫ ω, (β j ω - β0) ∂P‖ ≤ ∑ _j : Fin n, Real.sqrt Eβ :=
          Finset.sum_le_sum fun j _ ↦
            (norm_integral_le_sqrt_integral_norm_sq ((hβ_mem j).sub (memLp_const β0))).trans
              (Real.sqrt_le_sqrt (hβ_sub_β0_sq j))
        _ = (n : ℝ) * Real.sqrt Eβ := by simp
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  refine ⟨hβ_mem, fun j ↦ ?_⟩
  have hpt (ω : Ω) : ‖γ - β j ω‖ ^ 2 ≤ 2 * ‖γ - β0‖ ^ 2 + 2 * ‖β j ω - β0‖ ^ 2 := by
    have htri : ‖γ - β j ω‖ ≤ ‖γ - β0‖ + ‖β j ω - β0‖ := by
      have : γ - β j ω = (γ - β0) - (β j ω - β0) := by ring
      rw [this]; exact norm_sub_le _ _
    have := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖γ - β0‖ - ‖β j ω - β0‖)]
  have hL2_l : Integrable (fun ω ↦ ‖γ - β j ω‖ ^ 2) P := by
    have hm := (memLp_const γ).sub (hβ_mem j)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hL2_β : Integrable (fun ω ↦ ‖β j ω - β0‖ ^ 2) P := by
    have hm := (hβ_mem j).sub (memLp_const β0)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hr_int : Integrable (fun ω ↦ 2 * ‖γ - β0‖ ^ 2 + 2 * ‖β j ω - β0‖ ^ 2) P :=
    (integrable_const _).add (hL2_β.const_mul 2)
  refine (integral_mono hL2_l hr_int hpt).trans ?_
  rw [integral_add (integrable_const _) (hL2_β.const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have hEβ_nn : 0 ≤ Eβ := by dsimp only [Eβ]; positivity
  have hsq : ‖γ - β0‖ ^ 2 ≤ Eβ :=
    (pow_le_pow_left₀ (norm_nonneg _) hγ_sub_β0 2).trans_eq (Real.sq_sqrt hEβ_nn)
  linarith [hβ_sub_β0_sq j]

end BetaConcentration

/-! ### Stage 2: Master resolvent comparison and Silverstein residual bound -/

section MasterSilversteinBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]

/-- Quantitative fixed-population Silverstein equation residual bound (uniform in all PSD `A` with
`‖A‖_op ≤ M`), decaying at the explicit rate `O(n⁻¹/² + p⁻¹/²)`. -/
theorem norm_silverstein_residual_fixedPop_le
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 ≤ M) (hAM : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ} (hM₄ : 0 < M₄)
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) :
    let mtilde : Ω → ℂ := fun ω ↦
      ((p : ℂ) / (n : ℂ)) *
        resolventTransform
          ((Matrix.anisotropicSampleCovariance A (Z ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A (Z ω)) : Measure ℝ) z +
        (((p : ℂ) / (n : ℂ)) - 1) / z
    let w : ℂ := ∫ ω, mtilde ω ∂P
    let r : ℝ := (p : ℝ) / (n : ℝ)
    let c₀ : ℝ := z.im / ((2 * r * M + 1 + |z.re|) ^ 2 + z.im ^ 2)
    let Eβ : ℝ := (‖z‖ / z.im) ^ 4 * (3 * M ^ 2 * (2 * M₄ * r + 3) / ((n : ℝ) * z.im ^ 2))
    let Δ : ℝ :=
      2 * Real.sqrt Eβ * (Real.sqrt (4 * M₄ + 2) * M / z.im ^ 2) +
        (‖z‖ / z.im) * (Real.sqrt (2 * M₄) * M / (Real.sqrt (p : ℝ) * z.im ^ 2)) +
        (‖z‖ / z.im) * (M / ((p : ℝ) * z.im ^ 2))
    ‖(z - ((p : ℂ) / (n : ℂ)) *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)) -
        (-w⁻¹)‖ ≤ r * ‖z‖ * (2 / c₀) * Δ := by
  intro mtilde w r c₀ Eβ Δ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr pos_of_nonempty_fin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr pos_of_nonempty_fin
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_nonempty_fin (m := p)).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_nonempty_fin (m := n)).ne'
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hz; exact lt_irrefl _ hz
  have hspec_w := mean_companion_spec hA hM hAM hZ hz
  have hw_im : 0 < w.im := hspec_w.1
  have hzw_im : 0 ≤ (z * w).im := hspec_w.2.1
  have hw_lower : c₀ / 2 ≤ w.im := hspec_w.2.2.2.1
  have hw_norm_le : ‖w‖ ≤ z.im⁻¹ := hspec_w.2.2.2.2
  have hc₀_pos : 0 < c₀ := div_pos hz (by positivity)
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hw_im; exact lt_irrefl _ hw_im
  have hw_norm_ge : c₀ / 2 ≤ ‖w‖ :=
    hw_lower.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  let Ac : Matrix (Fin p) (Fin p) ℂ := A.map Complex.ofReal
  let SA : Matrix (Fin p) (Fin p) ℂ := (CFC.sqrt A).map Complex.ofReal
  have hAc_op : open scoped Matrix.Norms.L2Operator in ‖Ac‖ ≤ M := by
    open scoped Matrix.Norms.L2Operator in
    rw [l2_opNorm_map_ofReal hA.isHermitian]; exact hAM
  have hSA_sq : SA * SA = Ac := sqrtComplex_mul_sqrtComplex hA
  have hSA_op_sq : open scoped Matrix.Norms.L2Operator in ‖SA‖ ^ 2 ≤ M :=
    l2_opNorm_sqrt_sq_le hA hAM
  let γ : ℂ := -z * w
  have hγ_norm : ‖γ‖ ≤ ‖z‖ / z.im := by
    dsimp only [γ]
    rw [norm_mul, norm_neg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hw_norm_le (norm_nonneg _)
  let D : Matrix (Fin p) (Fin p) ℂ := γ • Ac - z • 1
  let M0 : Matrix (Fin p) (Fin p) ℂ := D⁻¹
  have hM0_spec := deterministic_proxy_spec hA hz hzw_im
  have hDM0 : D * M0 = 1 := hM0_spec.1
  have hM0_op : open scoped Matrix.Norms.L2Operator in ‖M0‖ ≤ z.im⁻¹ := hM0_spec.2.2.1
  have hM0_tr : ((p : ℂ)⁻¹) * M0.trace =
      -z⁻¹ * ∫ t : ℝ, (1 + (t : ℂ) * w)⁻¹ ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) :=
    hM0_spec.2.2.2
  let Bc (ω : Ω) : Matrix (Fin p) (Fin p) ℂ :=
    (Matrix.anisotropicSampleCovariance A (Z ω)).map Complex.ofReal
  let R (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := (Bc ω - z • 1)⁻¹
  let B0 (j : Fin n) (ω : Ω) : Matrix (Fin p) (Fin p) ℂ :=
    (Matrix.anisotropicSampleCovariance A (eraseCol j (Z ω))).map Complex.ofReal
  let R0 (j : Fin n) (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := (B0 j ω - z • 1)⁻¹
  have hBc_psd (ω : Ω) : (Bc ω).PosSemidef :=
    posSemidef_map_ofReal (Matrix.posSemidef_anisotropicSampleCovariance A (Z ω))
  have hB0_psd (j : Fin n) (ω : Ω) : (B0 j ω).PosSemidef :=
    posSemidef_map_ofReal (Matrix.posSemidef_anisotropicSampleCovariance A (eraseCol j (Z ω)))
  let v (j : Fin n) (ω : Ω) : Fin p → ℂ := coloredVec A (Z ω) j
  let β (j : Fin n) (ω : Ω) : ℂ :=
    (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * (star (v j ω) ⬝ᵥ (R0 j ω *ᵥ v j ω)))⁻¹
  have hβ_conc := beta_l2_concentration hA hM hAM hM₄ hZ hz
  have hβ_mem : ∀ j, MemLp (β j) 2 P := hβ_conc.1
  have hγ_sub_β_sq : ∀ j, ∫ ω, ‖γ - β j ω‖ ^ 2 ∂P ≤ 4 * Eβ := hβ_conc.2
  let mEmp (ω : Ω) : ℂ := ((p : ℂ)⁻¹) * (R ω).trace
  have hmEmp_int : Integrable mEmp P := by
    have hm_meas : Measurable (fun Z0 : Matrix (Fin p) (Fin n) ℝ ↦
        ((p : ℂ)⁻¹) *
          (((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹).trace) :=
      (measurable_trace_matrix.comp
        ((measurable_resolvent_complex z).comp (measurable_anisotropicComplex A))).const_mul _
    have hm_bd (Z0 : Matrix (Fin p) (Fin n) ℝ) :
        ‖((p : ℂ)⁻¹) *
          (((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹).trace‖ ≤
          z.im⁻¹ := by
      rw [← resolventTransform_anisotropic_eq_inv_card_trace A Z0 hz.ne']
      refine (norm_resolventTransform_le hz.ne').trans_eq ?_
      simp [abs_of_pos hz, probReal_univ]
    exact (memLp_two_bounded_diff_complex hZ hm_meas hm_bd).integrable one_le_two
  -- Master resolvent comparison ‖E[m] - p⁻¹ M0.trace‖ ≤ Δ
  have hmEmp_mean_diff : ‖(∫ ω, mEmp ω ∂P) - ((p : ℂ)⁻¹) * M0.trace‖ ≤ Δ := by
    let Q (j : Fin n) (ω : Ω) : ℂ :=
      star (colVec (Z ω) j) ⬝ᵥ ((SA * M0 * R0 j ω * SA) *ᵥ colVec (Z ω) j)
    let T (ω : Ω) : ℂ := (R ω * Ac * M0).trace
    let Tj (j : Fin n) (ω : Ω) : ℂ := (R0 j ω * Ac * M0).trace
    have hQ_trace (j : Fin n) (ω : Ω) : (SA * M0 * R0 j ω * SA).trace = Tj j ω := by
      dsimp only [Tj]
      calc
        (SA * M0 * R0 j ω * SA).trace = (SA * (SA * M0 * R0 j ω)).trace :=
          Matrix.trace_mul_comm _ _
        _ = (Ac * M0 * R0 j ω).trace := by
          rw [← Matrix.mul_assoc SA (SA * M0) (R0 j ω), ← Matrix.mul_assoc SA SA M0, hSA_sq]
        _ = (R0 j ω * Ac * M0).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hpt_decomp (ω : Ω) : mEmp ω - ((p : ℂ)⁻¹) * M0.trace =
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
          ((γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω) -
            γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω)) +
            γ * (((p : ℂ)⁻¹) * (T ω - Tj j ω))) := by
      have hdetR : IsUnit (Bc ω - z • 1).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          ((hBc_psd ω).isHermitian.isUnit_sub_smul_one_of_im_ne_zero hz.ne')
      have hR_mul : R ω * (Bc ω - z • 1) = 1 := Matrix.nonsing_inv_mul _ hdetR
      have hR_sub_M0 : R ω - M0 = R ω * (γ • Ac - Bc ω) * M0 := by
        have h1 : R ω * (γ • Ac - z • 1) * M0 = R ω := by
          rw [Matrix.mul_assoc, hDM0, Matrix.mul_one]
        have h2 : R ω * (Bc ω - z • 1) * M0 = M0 := by
          rw [hR_mul, Matrix.one_mul]
        calc
          R ω - M0 = R ω * (γ • Ac - z • 1) * M0 - R ω * (Bc ω - z • 1) * M0 := by
            rw [h1, h2]
          _ = R ω * ((γ • Ac - z • 1) - (Bc ω - z • 1)) * M0 := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          _ = R ω * (γ • Ac - Bc ω) * M0 := by congr 2; abel
      have htr_sub : (R ω).trace - M0.trace = γ * T ω - (R ω * Bc ω * M0).trace := by
        rw [← Matrix.trace_sub, hR_sub_M0, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have htr_RBM : (R ω * Bc ω * M0).trace = ((n : ℂ)⁻¹) * ∑ j : Fin n, β j ω * Q j ω := by
        have hBc_sum := anisotropicComplex_eq_sum_vecMulVec A (Z ω)
        change Bc ω = ∑ j : Fin n, (((n : ℝ)⁻¹ : ℝ) : ℂ) •
          vecMulVec (v j ω) (star (v j ω)) at hBc_sum
        conv_lhs => rw [hBc_sum]
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hR_eq : R ω =
            (B0 j ω + (((n : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec (v j ω) (star (v j ω)) - z • 1)⁻¹ := by
          dsimp only [R, Bc, B0, v]
          rw [anisotropicComplex_sub_eraseCol A (Z ω) j]
        have hRv : R ω *ᵥ v j ω = β j ω • (R0 j ω *ᵥ v j ω) := by
          rw [hR_eq]
          exact sherman_morrison_mulVec (hB0_psd j ω).isHermitian ((n : ℝ)⁻¹) (v j ω) hz.ne'
        have hmul_vmv : R ω * vecMulVec (v j ω) (star (v j ω)) =
            vecMulVec (R ω *ᵥ v j ω) (star (v j ω)) := by
          ext a b
          simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
            mul_assoc]
        have hM0_vmv (u w' : Fin p → ℂ) : (vecMulVec u w' * M0).trace = w' ⬝ᵥ (M0 *ᵥ u) := by
          rw [Matrix.trace_mul_comm]
          have h1 : M0 * vecMulVec u w' = vecMulVec (M0 *ᵥ u) w' := by
            ext a b
            simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
              mul_assoc]
          rw [h1, Matrix.trace_vecMulVec, dotProduct_comm]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.ofReal_inv, Complex.ofReal_natCast, hmul_vmv, hM0_vmv, hRv,
          Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec,
          quad_color_eq A (Z ω) j (M0 * R0 j ω), ← Matrix.mul_assoc SA M0 (R0 j ω)]
      have hγT : γ * T ω = ((n : ℂ)⁻¹) * ∑ _j : Fin n, γ * T ω := by simp [hn_ne]
      have hfull : (R ω).trace - M0.trace =
          ((n : ℂ)⁻¹) * ∑ j : Fin n, (γ * T ω - β j ω * Q j ω) := by
        rw [htr_sub, htr_RBM]
        conv_lhs => rw [hγT]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      dsimp only [mEmp]
      rw [← mul_sub, hfull, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hj_bound (j : Fin n) :
        Integrable (fun ω ↦ (γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω) -
            γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω)) +
            γ * (((p : ℂ)⁻¹) * (T ω - Tj j ω))) P ∧
          ‖∫ ω, ((γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω) -
            γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω)) +
            γ * (((p : ℂ)⁻¹) * (T ω - Tj j ω))) ∂P‖ ≤ Δ := by
      let M2 (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := SA * M0 * R0 j ω * SA
      have hM2_meas : AEMeasurable M2 P :=
        ((measurable_mul_right_matrix SA).comp ((measurable_mul_left_matrix (SA * M0)).comp
          ((measurable_resolvent_complex z).comp ((measurable_anisotropicComplex A).comp
            (measurable_eraseCol j))))).comp_aemeasurable hZ.aemeasurable
      have hM2_ind : IndepFun M2 (fun ω i ↦ (Z ω i j : ℂ)) P :=
        (indepFun_eraseCol_colVec hZ j).comp
          ((measurable_mul_right_matrix SA).comp ((measurable_mul_left_matrix (SA * M0)).comp
            ((measurable_resolvent_complex z).comp (measurable_anisotropicComplex A))))
          measurable_id
      have hM2_frob : ∀ᵐ ω ∂P, open scoped Matrix.Norms.Frobenius in
          ‖M2 ω‖ ^ 2 ≤ M ^ 2 * (p : ℝ) / z.im ^ 4 := ae_of_all _ fun ω ↦ by
        have h1 := frobenius_sq_sandwich_le SA M0 (R0 j ω) hM (inv_nonneg.mpr hz.le)
          hSA_op_sq hM0_op
          (by
            open scoped Matrix.Norms.Frobenius in
            simpa only [Fintype.card_fin] using
              (hB0_psd j ω).isHermitian.frobenius_norm_inv_sub_smul_one_sq_le hz.ne')
        open scoped Matrix.Norms.Frobenius in
        exact h1.trans_eq (by ring)
      have hmean_c (i : Fin p) : ∫ ω, (Z ω i j : ℂ) ∂P = 0 := by
        rw [integral_complex_ofReal, hZ.integral_entry i j, Complex.ofReal_zero]
      have hvar_c (i : Fin p) : ∫ ω, ‖(Z ω i j : ℂ)‖ ^ 2 ∂P = 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hZ.integral_sq_entry i j
      have hm4_c (i : Fin p) : ∫ ω, ‖(Z ω i j : ℂ)‖ ^ 4 ∂P ≤ M₄ := by
        have heq (ω : Ω) : ‖(Z ω i j : ℂ)‖ ^ 4 = (Z ω i j) ^ 4 := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            show |Z ω i j| ^ 4 = (|Z ω i j| ^ 2) ^ 2 by ring, sq_abs]; ring
        simpa only [heq] using hZ.integral_pow_four_entry_le i j
      have hQT_L2 : MemLp (fun ω ↦ Q j ω - Tj j ω) 2 P :=
        (memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun hM2_meas hM2_ind
          (iIndepFun_colVec hZ j) (fun i ↦ memLp_four_ofReal_entry_psd hZ i j)
          hmean_c hvar_c hm4_c hM₄.le (by positivity) hM2_frob).ae_eq
          (ae_of_all _ fun ω ↦ by
            simp only [Q, M2, Complex.ofReal_one, one_mul, hQ_trace j ω]; rfl)
      have hQT_sq : ∫ ω, ‖Q j ω - Tj j ω‖ ^ 2 ∂P ≤ 2 * M₄ * (M ^ 2 * (p : ℝ) / z.im ^ 4) := by
        have h1 := integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun hM2_meas hM2_ind
          (iIndepFun_colVec hZ j) (fun i ↦ memLp_four_ofReal_entry_psd hZ i j)
          hmean_c hvar_c hm4_c hM₄.le (by positivity) hM2_frob
        refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans_le h1
        simp only [Q, M2, Complex.ofReal_one, one_mul, hQ_trace j ω]; rfl
      have hTj_bd (ω : Ω) : ‖Tj j ω‖ ≤ (p : ℝ) * M / z.im ^ 2 := by
        open scoped Matrix.Norms.L2Operator in
        dsimp only [Tj]
        have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (R0 j ω * Ac * M0)
        simp only [Fintype.card_fin] at htr
        have hR0_op : ‖R0 j ω‖ ≤ z.im⁻¹ := by
          simpa only [RCLike.im_to_complex, abs_of_pos hz] using
            (hB0_psd j ω).isHermitian.l2_opNorm_inv_sub_smul_one_le hz.ne'
        have hprod : ‖R0 j ω * Ac * M0‖ ≤ M / z.im ^ 2 := by
          calc
            ‖R0 j ω * Ac * M0‖ ≤ ‖R0 j ω * Ac‖ * ‖M0‖ := norm_mul_le _ _
            _ ≤ (‖R0 j ω‖ * ‖Ac‖) * ‖M0‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ (z.im⁻¹ * M) * z.im⁻¹ :=
              mul_le_mul (mul_le_mul hR0_op hAc_op (norm_nonneg _) (by positivity))
                hM0_op (norm_nonneg _) (by positivity)
            _ = M / z.im ^ 2 := by ring
        exact (htr.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _))).trans_eq (by ring)
      have hTj_mem : MemLp (Tj j) 2 P := by
        have hm : AEMeasurable (Tj j) P :=
          (measurable_trace_matrix.comp ((measurable_mul_right_matrix M0).comp
            ((measurable_mul_right_matrix Ac).comp ((measurable_resolvent_complex z).comp
              ((measurable_anisotropicComplex A).comp (measurable_eraseCol j)))))).comp_aemeasurable
            hZ.aemeasurable
        exact MemLp.of_bound hm.aestronglyMeasurable ((p : ℝ) * M / z.im ^ 2) (ae_of_all _ hTj_bd)
      have hQ_mem : MemLp (Q j) 2 P := by
        have heq : Q j = fun ω ↦ (Q j ω - Tj j ω) + Tj j ω := funext fun ω ↦ by ring
        rw [heq]; exact hQT_L2.add hTj_mem
      have hpQ_mem : MemLp (fun ω ↦ ((p : ℂ)⁻¹) * Q j ω) 2 P := hQ_mem.const_mul ((p : ℂ)⁻¹)
      have hpQ_sq : ∫ ω, ‖((p : ℂ)⁻¹) * Q j ω‖ ^ 2 ∂P ≤ (4 * M₄ + 2) * M ^ 2 / z.im ^ 4 := by
        have hpt (ω : Ω) : ‖((p : ℂ)⁻¹) * Q j ω‖ ^ 2 ≤
            2 * ((p : ℝ) ^ 2)⁻¹ * ‖Q j ω - Tj j ω‖ ^ 2 + 2 * (M / z.im ^ 2) ^ 2 := by
          have htri : ‖Q j ω‖ ≤ ‖Q j ω - Tj j ω‖ + ‖Tj j ω‖ := by
            have hsp : Q j ω = (Q j ω - Tj j ω) + Tj j ω := by ring
            conv_lhs => rw [hsp]
            exact norm_add_le _ _
          have hsq : ‖Q j ω‖ ^ 2 ≤ 2 * ‖Q j ω - Tj j ω‖ ^ 2 + 2 * ‖Tj j ω‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (‖Q j ω - Tj j ω‖ - ‖Tj j ω‖)]
          rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
          have hTj_sq : ((p : ℝ) ^ 2)⁻¹ * ‖Tj j ω‖ ^ 2 ≤ (M / z.im ^ 2) ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hTj_bd ω) 2
            calc
              ((p : ℝ) ^ 2)⁻¹ * ‖Tj j ω‖ ^ 2 ≤ ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) * M / z.im ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left this (by positivity)
              _ = (M / z.im ^ 2) ^ 2 := by field_simp [hp_pos.ne']
          have h1 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ by positivity)
          linarith
        have hl_int : Integrable (fun ω ↦ ‖((p : ℂ)⁻¹) * Q j ω‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm hpQ_mem.aestronglyMeasurable).1 hpQ_mem
        have hqt_int : Integrable (fun ω ↦ ‖Q j ω - Tj j ω‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm hQT_L2.aestronglyMeasurable).1 hQT_L2
        have hr_int : Integrable
            (fun ω ↦ 2 * ((p : ℝ) ^ 2)⁻¹ * ‖Q j ω - Tj j ω‖ ^ 2 + 2 * (M / z.im ^ 2) ^ 2) P :=
          (hqt_int.const_mul (2 * ((p : ℝ) ^ 2)⁻¹)).add (integrable_const _)
        refine (integral_mono hl_int hr_int hpt).trans ?_
        rw [integral_add (hqt_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (pos_of_nonempty_fin (m := p))
        have hterm1 : 2 * ((p : ℝ) ^ 2)⁻¹ * ∫ ω, ‖Q j ω - Tj j ω‖ ^ 2 ∂P ≤
            4 * M₄ * M ^ 2 / z.im ^ 4 := by
          calc
            2 * ((p : ℝ) ^ 2)⁻¹ * ∫ ω, ‖Q j ω - Tj j ω‖ ^ 2 ∂P
              ≤ 2 * ((p : ℝ) ^ 2)⁻¹ * (2 * M₄ * (M ^ 2 * (p : ℝ) / z.im ^ 4)) :=
                mul_le_mul_of_nonneg_left hQT_sq (by positivity)
            _ = (4 * M₄ * M ^ 2 / z.im ^ 4) / (p : ℝ) := by field_simp [hp_pos.ne', hz.ne']; ring
            _ ≤ 4 * M₄ * M ^ 2 / z.im ^ 4 := div_le_self (by positivity) hp1
        have hterm2 : 2 * (M / z.im ^ 2) ^ 2 = 2 * M ^ 2 / z.im ^ 4 := by ring
        have hsum_eq : 4 * M₄ * M ^ 2 / z.im ^ 4 + 2 * M ^ 2 / z.im ^ 4 =
            (4 * M₄ + 2) * M ^ 2 / z.im ^ 4 := by ring
        linarith
      have hterm1_int : Integrable (fun ω ↦ (γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω)) P :=
        ((memLp_const γ).sub (hβ_mem j)).integrable_mul hpQ_mem
      have hterm1_bd : ‖∫ ω, (γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω) ∂P‖ ≤
          2 * Real.sqrt Eβ * (Real.sqrt (4 * M₄ + 2) * M / z.im ^ 2) := by
        have hcs := norm_integral_mul_le_sqrt_mul_sqrt ((memLp_const γ).sub (hβ_mem j)) hpQ_mem
        have hsq1 : Real.sqrt (∫ ω, ‖γ - β j ω‖ ^ 2 ∂P) ≤ 2 * Real.sqrt Eβ := by
          refine (Real.sqrt_le_sqrt (hγ_sub_β_sq j)).trans_eq ?_
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hsq2 : Real.sqrt (∫ ω, ‖((p : ℂ)⁻¹) * Q j ω‖ ^ 2 ∂P) ≤
            Real.sqrt (4 * M₄ + 2) * M / z.im ^ 2 := by
          refine (Real.sqrt_le_sqrt hpQ_sq).trans_eq ?_
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq hM, show z.im ^ 4 = (z.im ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
        exact hcs.trans (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity))
      have hterm2_int : Integrable (fun ω ↦ γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω))) P :=
        ((hQT_L2.integrable one_le_two).const_mul ((p : ℂ)⁻¹)).const_mul γ
      have hterm2_bd : ‖∫ ω, γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω)) ∂P‖ ≤
          (‖z‖ / z.im) * (Real.sqrt (2 * M₄) * M / (Real.sqrt (p : ℝ) * z.im ^ 2)) := by
        rw [integral_const_mul, integral_const_mul, norm_mul γ, norm_mul ((p : ℂ)⁻¹), norm_inv,
          Complex.norm_natCast]
        have hcs := (norm_integral_le_sqrt_integral_norm_sq hQT_L2).trans (Real.sqrt_le_sqrt hQT_sq)
        have hsq_eq : Real.sqrt (2 * M₄ * (M ^ 2 * (p : ℝ) / z.im ^ 4)) =
            Real.sqrt (2 * M₄) * M * Real.sqrt (p : ℝ) / z.im ^ 2 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
            Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM,
            show z.im ^ 4 = (z.im ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
          ring
        rw [hsq_eq] at hcs
        have hp_sqrt : (p : ℝ)⁻¹ * (Real.sqrt (2 * M₄) * M * Real.sqrt (p : ℝ) / z.im ^ 2) =
            Real.sqrt (2 * M₄) * M / (Real.sqrt (p : ℝ) * z.im ^ 2) := by
          have hps : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp [hp_pos.ne', hps, hz.ne']
          rw [Real.sq_sqrt hp_pos.le, mul_comm]
        exact mul_le_mul hγ_norm
          ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq hp_sqrt)
          (by positivity) (by positivity)
      have hT_sub_Tj_pt (ω : Ω) : ‖T ω - Tj j ω‖ ≤ M / z.im ^ 2 := by
        open scoped Matrix.Norms.L2Operator in
        have hsub : T ω - Tj j ω = ((Ac * M0) * (R ω - R0 j ω)).trace := by
          dsimp only [T, Tj]
          rw [← Matrix.trace_sub, Matrix.mul_assoc (R ω) Ac M0, Matrix.mul_assoc (R0 j ω) Ac M0,
            ← Matrix.sub_mul, Matrix.trace_mul_comm]
        rw [hsub]
        have hbd := norm_trace_mul_inv_sub_smul_one_sub_le_psd (D := Ac * M0)
          (hBc_psd ω).isHermitian (hB0_psd j ω).isHermitian hz.ne'
        rw [abs_of_pos hz] at hbd
        have hr1 : ((Bc ω - B0 j ω).rank : ℝ) ≤ 1 := by
          exact_mod_cast rank_anisotropicComplex_sub_eraseCol_le_one A (Z ω) j
        have hAM0 : ‖Ac * M0‖ ≤ M / z.im := by
          calc
            ‖Ac * M0‖ ≤ ‖Ac‖ * ‖M0‖ := norm_mul_le _ _
            _ ≤ M * z.im⁻¹ := mul_le_mul hAc_op hM0_op (norm_nonneg _) hM
            _ = M / z.im := by ring
        calc
          ‖_‖ ≤ 1 * (M / z.im) / z.im := hbd.trans (div_le_div_of_nonneg_right
            (mul_le_mul hr1 hAM0 (norm_nonneg _) zero_le_one) hz.le)
          _ = M / z.im ^ 2 := by ring
      have hT_mem : AEMeasurable T P :=
        (measurable_trace_matrix.comp ((measurable_mul_right_matrix M0).comp
          ((measurable_mul_right_matrix Ac).comp ((measurable_resolvent_complex z).comp
            (measurable_anisotropicComplex A))))).comp_aemeasurable hZ.aemeasurable
      have hterm3_int : Integrable (fun ω ↦ γ * (((p : ℂ)⁻¹) * (T ω - Tj j ω))) P := by
        have hTj_m : AEMeasurable (Tj j) P :=
          (measurable_trace_matrix.comp ((measurable_mul_right_matrix M0).comp
            ((measurable_mul_right_matrix Ac).comp ((measurable_resolvent_complex z).comp
              ((measurable_anisotropicComplex A).comp (measurable_eraseCol j)))))).comp_aemeasurable
            hZ.aemeasurable
        exact Integrable.of_bound
          (((hT_mem.sub hTj_m).const_mul ((p : ℂ)⁻¹)).const_mul γ).aestronglyMeasurable
          ((‖z‖ / z.im) * (M / ((p : ℝ) * z.im ^ 2)))
          (ae_of_all _ fun ω ↦ by
            rw [norm_mul γ, norm_mul ((p : ℂ)⁻¹), norm_inv, Complex.norm_natCast]
            exact mul_le_mul hγ_norm
              ((mul_le_mul_of_nonneg_left (hT_sub_Tj_pt ω) (by positivity)).trans_eq (by ring))
              (by positivity) (by positivity))
      have hterm3_bd : ‖∫ ω, γ * (((p : ℂ)⁻¹) * (T ω - Tj j ω)) ∂P‖ ≤
          (‖z‖ / z.im) * (M / ((p : ℝ) * z.im ^ 2)) := by
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ ?_)).trans_eq
          (by rw [probReal_univ, mul_one])
        rw [norm_mul γ, norm_mul ((p : ℂ)⁻¹), norm_inv, Complex.norm_natCast]
        exact mul_le_mul hγ_norm
          ((mul_le_mul_of_nonneg_left (hT_sub_Tj_pt ω) (by positivity)).trans_eq (by ring))
          (by positivity) (by positivity)
      have h12_sub_int : Integrable (fun ω ↦
          (γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω) -
            γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω))) P :=
        hterm1_int.sub hterm2_int
      refine ⟨h12_sub_int.add hterm3_int, ?_⟩
      rw [integral_add h12_sub_int hterm3_int, integral_sub hterm1_int hterm2_int]
      calc
        ‖_‖ ≤ ‖∫ ω, (γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω) ∂P‖ +
            ‖∫ ω, γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω)) ∂P‖ +
            ‖∫ ω, γ * (((p : ℂ)⁻¹) * (T ω - Tj j ω)) ∂P‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ Δ := add_le_add (add_le_add hterm1_bd hterm2_bd) hterm3_bd
    have hdiff_int : (∫ ω, mEmp ω ∂P) - ((p : ℂ)⁻¹) * M0.trace =
        ((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, ((γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω) -
          γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω)) +
          γ * (((p : ℂ)⁻¹) * (T ω - Tj j ω))) ∂P := by
      rw [show ((p : ℂ)⁻¹) * M0.trace = ∫ _ω, ((p : ℂ)⁻¹) * M0.trace ∂P by simp,
        ← integral_sub hmEmp_int (integrable_const _),
        integral_congr_ae (ae_of_all _ hpt_decomp), integral_const_mul,
        integral_finsetSum _ fun j _ ↦ (hj_bound j).1]
    rw [hdiff_int, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ j : Fin n, ∫ ω, ((γ - β j ω) * (((p : ℂ)⁻¹) * Q j ω) -
        γ * (((p : ℂ)⁻¹) * (Q j ω - Tj j ω)) +
        γ * (((p : ℂ)⁻¹) * (T ω - Tj j ω))) ∂P‖ ≤ (n : ℝ) * Δ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j : Fin n, ‖_‖ ≤ ∑ _j : Fin n, Δ := Finset.sum_le_sum fun j _ ↦ (hj_bound j).2
        _ = (n : ℝ) * Δ := by simp
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  -- Algebraic transfer from ‖E[m] - p⁻¹ M0.trace‖ ≤ Δ to the Silverstein residual
  have hmt_eq_mEmp (ω : Ω) :
      mtilde ω = ((p : ℂ) / (n : ℂ)) * mEmp ω + (((p : ℂ) / (n : ℂ)) - 1) / z := by
    dsimp only [mtilde, mEmp]
    rw [resolventTransform_anisotropic_eq_inv_card_trace A (Z ω) hz.ne']
  have hw_eq : w = ((p : ℂ) / (n : ℂ)) * (∫ ω, mEmp ω ∂P) + (((p : ℂ) / (n : ℂ)) - 1) / z := by
    dsimp only [w]
    rw [integral_congr_ae (ae_of_all _ hmt_eq_mEmp),
      integral_add (hmEmp_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have h1_int_eq :
      ∫ t : ℝ, (1 + (t : ℂ) * w)⁻¹ ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) =
        1 - w *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) := by
    rw [Matrix.integral_spectralMeasure, Matrix.integral_spectralMeasure, Fintype.card_fin,
      Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hpt_id (i : Fin p) :
        (1 + (hA.isHermitian.eigenvalues i : ℂ) * w)⁻¹ =
          1 - w * ((hA.isHermitian.eigenvalues i : ℂ) /
            (1 + (hA.isHermitian.eigenvalues i : ℂ) * w)) := by
      have hne : 1 + (hA.isHermitian.eigenvalues i : ℂ) * w ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul,
          Complex.zero_im] at him
        have hlam := hA.eigenvalues_nonneg i
        have hlam0 : hA.isHermitian.eigenvalues i = 0 := by nlinarith
        rw [hlam0, Complex.ofReal_zero, zero_mul, add_zero] at h0
        exact one_ne_zero h0
      field_simp [hne]
      ring
    simp_rw [hpt_id, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    field_simp [hp_ne]
  have hres_id :
      (z - ((p : ℂ) / (n : ℂ)) *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)) -
          (-w⁻¹) =
        ((p : ℂ) / (n : ℂ)) * (z / w) * ((∫ ω, mEmp ω ∂P) - ((p : ℂ)⁻¹) * M0.trace) := by
    have hzm0 : z * (((p : ℂ)⁻¹) * M0.trace) =
        -1 + w *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) := by
      rw [hM0_tr, h1_int_eq]
      field_simp [hz0]
      ring
    have hzw_id : z * w = ((p : ℂ) / (n : ℂ)) * z * ((∫ ω, mEmp ω ∂P) - ((p : ℂ)⁻¹) * M0.trace) +
        ((p : ℂ) / (n : ℂ)) * w *
          (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)) -
          1 := by
      have h1 : z * w = ((p : ℂ) / (n : ℂ)) * (z * (∫ ω, mEmp ω ∂P)) +
          (((p : ℂ) / (n : ℂ)) - 1) := by
        rw [hw_eq]; field_simp [hz0]
      linear_combination h1 + ((p : ℂ) / (n : ℂ)) * hzm0
    have hmul_w :
        ((z - ((p : ℂ) / (n : ℂ)) *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)) -
          (-w⁻¹)) * w =
          ((p : ℂ) / (n : ℂ)) * z * ((∫ ω, mEmp ω ∂P) - ((p : ℂ)⁻¹) * M0.trace) := by
      rw [sub_mul, sub_mul, neg_mul, inv_mul_cancel₀ hw_ne]
      linear_combination hzw_id
    calc
      _ = (((z - ((p : ℂ) / (n : ℂ)) *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)) -
          (-w⁻¹)) * w) / w := (mul_div_cancel_right₀ _ hw_ne).symm
      _ = (((p : ℂ) / (n : ℂ)) * z * ((∫ ω, mEmp ω ∂P) - ((p : ℂ)⁻¹) * M0.trace)) / w := by
        rw [hmul_w]
      _ = ((p : ℂ) / (n : ℂ)) * (z / w) * ((∫ ω, mEmp ω ∂P) - ((p : ℂ)⁻¹) * M0.trace) := by ring
  rw [hres_id, norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hinv_w : ‖z‖ / ‖w‖ ≤ ‖z‖ * (2 / c₀) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [show 2 / c₀ = (c₀ / 2)⁻¹ by field_simp [hc₀_pos.ne']]
    exact inv_anti₀ (half_pos hc₀_pos) hw_norm_ge
  calc
    (p : ℝ) / (n : ℝ) * (‖z‖ / ‖w‖) * ‖(∫ ω, mEmp ω ∂P) - ((p : ℂ)⁻¹) * M0.trace‖
      ≤ r * (‖z‖ * (2 / c₀)) * Δ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv_w (by positivity))
          hmEmp_mean_diff (norm_nonneg _) (by positivity)
    _ = r * ‖z‖ * (2 / c₀) * Δ := by ring

end MasterSilversteinBound

end ProbabilityTheory
