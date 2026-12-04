module

public import PaperLib.Probability.SpikedSampleCovariance.StieltjesConcentration
public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge

import PaperLib.Probability.RandomMatrix.QuadraticForm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Silverstein Resolvent Proof of the Anisotropic Marchenko–Pastur Bulk Law

This module completes the Silverstein leave-one-column-out resolvent proof of the anisotropic
Marchenko–Pastur bulk law without truncation, building on `ResolventAlgebra` and
`StieltjesConcentration`:

1. **Finite-sample Silverstein estimates**: using complex `L²` Hanson–Wright quadratic concentration
   (`ProbabilityTheory.integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun`), rank-one
   Woodbury identities, and the deterministic resolvent `Q = (β • A_ℂ - z • 1)⁻¹`, we control
   `‖m̃_bar - w‖` and `‖m_bar - p⁻¹ tr Q‖` explicitly in terms of `(p, n, C, M₄, z)`.
2. **Compactness and unique Silverstein fixed point**: bounded continuous Silverstein kernels
   transfer weak convergence of `A_k`'s spectral measure to `H`, showing every cluster point of
   `w_k` solves Silverstein's equation on `ℂ⁺`; uniqueness yields `m_bar k → m_{GMP}(z)` even over
   varying probability spaces `(Ω k, P k)` with growing fourth-moment bounds `M₄ k / n k → 0`
   (`tendsto_integral_resolventTransform_anisotropicSampleCovariance_of_varying`), and almost-sure
   weak convergence follows from `ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform`.
-/

public section

open Complex Filter Function MeasureTheory Matrix Set Topology
open scoped ComplexOrder ENNReal MatrixOrder

namespace ProbabilityTheory

/-! ### Finite-sample Silverstein estimates -/

section FiniteSampleSilverstein

private lemma measurable_matrix_trace {p : ℕ} :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply

private lemma measurable_resolvent_shift {p : ℕ} (z : ℂ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ (M - z • 1)⁻¹) :=
  TauCeti.measurable_matrix_inv.comp <| Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.sub_apply]; exact Matrix.measurable_apply.sub measurable_const

private noncomputable def gammaParam {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (Z : Ω → Matrix (Fin p) (Fin n) ℝ) (z : ℂ) : ℂ :=
  ∫ ω, weightedTraceOfCols ((CFC.sqrt A).map Complex.ofReal) (A.map Complex.ofReal) z
    (fun j i ↦ Z ω i j) ∂P

private lemma gammaParam_positivity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) :
    let γ := gammaParam P A Z z
    0 ≤ γ.im ∧ 0 ≤ (z * γ).im := by
  set B := (CFC.sqrt A).map Complex.ofReal
  set Aℂ := A.map Complex.ofReal
  obtain ⟨hBh, hBB⟩ := sqrt_map_ofReal_props hA
  let g : Ω → ℂ := fun ω ↦ weightedTraceOfCols B Aℂ z (fun j i ↦ Z ω i j)
  have hg_meas : AEStronglyMeasurable g P :=
    ((measurable_weightedTraceOfCols B Aℂ z).comp_aemeasurable
      (aemeasurable_cols hZ)).aestronglyMeasurable
  have hAℂ_norm : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ ≤
      ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ := le_rfl
  have hg_int : Integrable g P :=
    (integrable_const (((p : ℝ) / (n : ℝ)) *
      (‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ / z.im))).mono' hg_meas
      (.of_forall fun ω ↦ norm_weightedTraceOfCols_le B Aℂ hz (norm_nonneg _) hAℂ_norm _)
  have him_eq : (gammaParam P A Z z).im = ∫ ω, (g ω).im ∂P := by
    simpa [gammaParam, g] using (Complex.imCLM.integral_comp_comm hg_int).symm
  have hzim_eq : (z * gammaParam P A Z z).im = ∫ ω, (z * g ω).im ∂P := by
    have hmul : z * gammaParam P A Z z = ∫ ω, z * g ω ∂P :=
      (integral_const_mul z g).symm
    rw [hmul]
    simpa using (Complex.imCLM.integral_comp_comm (hg_int.const_mul z)).symm
  refine ⟨?_, ?_⟩
  · rw [him_eq]
    refine integral_nonneg fun ω ↦ ?_
    dsimp only [g]
    rw [weightedTraceOfCols_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    dsimp only [Aℂ]
    rw [← hBB]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (im_trace_mul_self_inv_sub_smul_one_nonneg hBh
        (posSemidef_anisoColSum B n _).isHermitian hz)
  · rw [hzim_eq]
    refine integral_nonneg fun ω ↦ ?_
    dsimp only [g]
    rw [weightedTraceOfCols_def, ← mul_assoc, mul_comm z, mul_assoc, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    dsimp only [Aℂ]
    rw [← hBB]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (im_mul_trace_mul_self_inv_sub_smul_one_nonneg hBh (posSemidef_anisoColSum B n _) hz)

open scoped Matrix.Norms.L2Operator in
private lemma gammaParam_norm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {z : ℂ} (hz : 0 < z.im) {C : ℝ} (hC : 0 ≤ C)
    (hAC : ‖A‖ ≤ C) :
    ‖gammaParam P A Z z‖ ≤ ((p : ℝ) / (n : ℝ)) * (C / z.im) := by
  have hAℂ : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (A.map Complex.ofReal)‖ ≤ C :=
    norm_toEuclideanCLM_map_ofReal_le hAC
  simpa only [gammaParam, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P) (C := ((p : ℝ) / (n : ℝ)) * (C / z.im))
      (.of_forall fun ω ↦ norm_weightedTraceOfCols_le _ _ hz hC hAℂ _)

private lemma beta_w_bounds {γ z : ℂ} (hz : 0 < z.im) (hγ_im : 0 ≤ γ.im) (hzy_im : 0 ≤ (z * γ).im)
    {M : ℝ} (hγ_norm : ‖γ‖ ≤ M) :
    let β := (1 + γ)⁻¹
    let w := -z⁻¹ * β
    1 + γ ≠ 0 ∧ ‖β‖ ≤ ‖z‖ / z.im ∧ β.im ≤ 0 ∧ ‖w‖ ≤ z.im⁻¹ ∧
      z.im / (‖z‖ * (1 + M)) ^ 2 ≤ w.im := by
  intro β w
  have hu_im : z.im ≤ (z * (1 + γ)).im := by
    have : z * (1 + γ) = z + z * γ := by ring
    rw [this, Complex.add_im]
    linarith
  have hu_norm : z.im ≤ ‖z * (1 + γ)‖ :=
    hu_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have h1γ_ne : 1 + γ ≠ 0 := by
    intro h; rw [h, mul_zero, norm_zero] at hu_norm; linarith
  have hβ_norm : ‖β‖ ≤ ‖z‖ / z.im := by
    have hpos : 0 < ‖1 + γ‖ := norm_pos_iff.mpr h1γ_ne
    rw [norm_mul] at hu_norm
    dsimp only [β]
    rw [norm_inv, inv_le_iff_one_le_mul₀' hpos, ← mul_div_assoc, one_le_div hz, mul_comm]
    exact hu_norm
  have hβ_im : β.im ≤ 0 := by
    dsimp only [β]
    rw [Complex.inv_im, Complex.add_im, Complex.one_im, zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_im) (Complex.normSq_nonneg _)
  have hw_eq : w = -(z * (1 + γ))⁻¹ := by
    dsimp only [w, β]; rw [mul_inv, mul_comm]; ring
  have hw_norm : ‖w‖ ≤ z.im⁻¹ := by
    rw [hw_eq, norm_neg, norm_inv]
    exact inv_anti₀ hz hu_norm
  have hw_im : z.im / (‖z‖ * (1 + M)) ^ 2 ≤ w.im := by
    rw [hw_eq, Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq]
    have hu_le : ‖z * (1 + γ)‖ ≤ ‖z‖ * (1 + M) := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
      exact (norm_add_le 1 γ).trans (by rw [norm_one]; linarith)
    have hu_pos : 0 < ‖z * (1 + γ)‖ := hz.trans_le hu_norm
    calc
      z.im / (‖z‖ * (1 + M)) ^ 2
          ≤ z.im / ‖z * (1 + γ)‖ ^ 2 :=
            div_le_div_of_nonneg_left hz.le (sq_pos_of_pos hu_pos)
              (pow_le_pow_left₀ hu_pos.le hu_le 2)
      _ ≤ (z * (1 + γ)).im / ‖z * (1 + γ)‖ ^ 2 :=
            div_le_div_of_nonneg_right hu_im (sq_nonneg _)
  exact ⟨h1γ_ne, hβ_norm, hβ_im, hw_norm, hw_im⟩

open scoped Matrix.Norms.L2Operator in
private lemma finite_sample_silverstein_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ C : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (hM₄ : 0 < M₄)
    (hC : 0 ≤ C) (hAC : ‖A‖ ≤ C) {z : ℂ} (hz : 0 < z.im) :
    let B := (CFC.sqrt A).map Complex.ofReal
    let Aℂ := A.map Complex.ofReal
    let γ := gammaParam P A Z z
    let β := (1 + γ)⁻¹
    let w := -z⁻¹ * β
    let Q := (β • Aℂ - z • 1)⁻¹
    let m_bar := ∫ ω, stieltjesOfCols B z (fun j i ↦ Z ω i j) ∂P
    let m_tilde_bar := ((p : ℂ) / (n : ℂ)) * m_bar + ((p : ℂ) / (n : ℂ) - 1) / z
    let Eq := 3 * C ^ 2 / z.im ^ 2 *
      (2 * M₄ * (p : ℝ) / (n : ℝ) ^ 2 + ((n : ℝ) ^ 2)⁻¹ + 2 * (n : ℝ)⁻¹)
    let Er := 2 * M₄ * C ^ 2 * (p : ℝ) / ((n : ℝ) ^ 2 * z.im ^ 4)
    let Btr := ((p : ℝ) / (n : ℝ)) * C / z.im ^ 2
    ‖m_tilde_bar - w‖ ≤ (‖z‖ / z.im ^ 2) * Real.sqrt Eq ∧
      ‖m_bar - ((p : ℂ)⁻¹) * Q.trace‖ ≤
        ‖z‖ * C / ((p : ℝ) * z.im ^ 3) +
          ((n : ℝ) / (p : ℝ)) * (‖z‖ / z.im) * Real.sqrt Er +
          ((n : ℝ) / (p : ℝ)) * ((‖z‖ / z.im) ^ 2 * Real.sqrt Eq) *
            Real.sqrt (2 * (Er + Btr ^ 2)) := by
  intro B Aℂ γ β w Q m_bar m_tilde_bar Eq Er Btr
  obtain ⟨hBh, hBB⟩ := sqrt_map_ofReal_props hA
  have hAℂ_psd : Aℂ.PosSemidef := hA.map_ofReal
  have hB_op_sq : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ ^ 2 ≤ C :=
    norm_toEuclideanCLM_sqrt_map_ofReal_sq_le hA hAC
  have hAℂ_op : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ ≤ C :=
    norm_toEuclideanCLM_map_ofReal_le hAC
  obtain ⟨hγ_im, hzy_im⟩ := gammaParam_positivity hA hZ hz
  have hγ_norm := gammaParam_norm_le (P := P) (Z := Z) hz hC hAC
  obtain ⟨h1γ_ne, hβ_norm, hβ_im, _, _⟩ := beta_w_bounds hz hγ_im hzy_im hγ_norm
  have hQ_op : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Q‖ ≤ z.im⁻¹ :=
    hAℂ_psd.norm_toEuclideanCLM_inv_smul_sub_smul_one_le hβ_im hz
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; rw [h] at hz; simp at hz)
  have hEq_nn : 0 ≤ Eq := by dsimp only [Eq]; positivity
  have hEr_nn : 0 ≤ Er := by dsimp only [Er]; positivity
  let cols (ω : Ω) : Fin n → Fin p → ℝ := fun j i ↦ Z ω i j
  let x (j : Fin n) (ω : Ω) : Fin p → ℂ := fun i ↦ (Z ω i j : ℂ)
  let u (j : Fin n) (ω : Ω) : Fin p → ℂ := B *ᵥ x j ω
  let R (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := (anisoColSum B n (cols ω) - z • 1)⁻¹
  let Rj (j : Fin n) (ω : Ω) : Matrix (Fin p) (Fin p) ℂ :=
    (anisoColSumErase B n (cols ω) j - z • 1)⁻¹
  let qj (j : Fin n) (ω : Ω) : ℂ :=
    (Complex.ofReal (n : ℝ)⁻¹) * (star (u j ω) ⬝ᵥ (Rj j ω *ᵥ u j ω))
  let d (j : Fin n) (ω : Ω) : ℂ := (1 + qj j ω)⁻¹
  let r (j : Fin n) (ω : Ω) : ℂ :=
    (Complex.ofReal (n : ℝ)⁻¹) * (star (u j ω) ⬝ᵥ ((Rj j ω * Q) *ᵥ u j ω))
  let Δr (j : Fin n) (ω : Ω) : ℂ :=
    r j ω - (Complex.ofReal (n : ℝ)⁻¹) * (Q * Aℂ * Rj j ω).trace
  let g (ω : Ω) : ℂ := weightedTraceOfCols B Aℂ z (cols ω)
  have hcols_meas : AEMeasurable cols P := aemeasurable_cols hZ
  have hRj_meas (j : Fin n) : AEMeasurable (Rj j) P :=
    ((measurable_resolvent_shift z).comp (measurable_anisoColSumErase B j)).comp_aemeasurable
      hcols_meas
  have hx_meas (j : Fin n) : AEMeasurable (x j) P :=
    aemeasurable_pi_iff.2 fun i ↦
      Complex.continuous_ofReal.measurable.comp_aemeasurable (hZ.aemeasurable_entry i j)
  have hu_meas (j : Fin n) : AEMeasurable (u j) P := by
    have hmul : Measurable (fun v : Fin p → ℂ ↦ B *ᵥ v) :=
      measurable_pi_iff.2 fun i ↦ Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_pi_apply k)
    exact hmul.comp_aemeasurable (hx_meas j)
  have hquad_meas : Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℂ) ↦
      star q.2 ⬝ᵥ (q.1 *ᵥ q.2)) := by
    have h : (fun q : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℂ) ↦ star q.2 ⬝ᵥ (q.1 *ᵥ q.2)) =
        fun q ↦ ∑ i : Fin p, ∑ k : Fin p, star (q.2 i) * (q.1 i k * q.2 k) := by
      funext ⟨M, v⟩
      simp [dotProduct, mulVec, Finset.mul_sum]
    rw [h]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
    have h1 : Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℂ) ↦ star (q.2 i)) :=
      continuous_star.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
    have h2 : Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℂ) ↦ q.1 i k) :=
      Matrix.measurable_apply.comp measurable_fst
    have h3 : Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℂ) ↦ q.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    exact h1.mul (h2.mul h3)
  have hqj_meas (j : Fin n) : AEMeasurable (qj j) P :=
    (hquad_meas.comp_aemeasurable ((hRj_meas j).prodMk (hu_meas j))).const_mul _
  have hd_meas (j : Fin n) : AEMeasurable (d j) P :=
    measurable_inv.comp_aemeasurable
      ((measurable_const.add measurable_id).comp_aemeasurable (hqj_meas j))
  have hr_meas (j : Fin n) : AEMeasurable (r j) P :=
    (hquad_meas.comp_aemeasurable
      (((measurable_matrix_mul_const_right Q).comp_aemeasurable (hRj_meas j)).prodMk
        (hu_meas j))).const_mul _
  have hg_meas : AEStronglyMeasurable g P :=
    ((measurable_weightedTraceOfCols B Aℂ z).comp_aemeasurable hcols_meas).aestronglyMeasurable
  have hg_mem : MemLp g 2 P :=
    MemLp.of_bound hg_meas (((p : ℝ) / (n : ℝ)) * (C / z.im))
      (.of_forall fun ω ↦ norm_weightedTraceOfCols_le B Aℂ hz hC hAℂ_op _)
  -- Entry moment properties for complexified column `x j`
  have hx_indep (j : Fin n) : iIndepFun (fun (i : Fin p) ω ↦ x j ω i) P :=
    iIndepFun_column_complex hZ j
  have hx_mem4 (j : Fin n) (i : Fin p) : MemLp (fun ω ↦ x j ω i) 4 P :=
    memLp_four_ofReal_entry hZ i j
  have hx_mean (j : Fin n) (i : Fin p) : ∫ ω, x j ω i ∂P = 0 := by
    rw [show (fun ω ↦ x j ω i) = fun ω ↦ ((Z ω i j : ℝ) : ℂ) from rfl,
      integral_complex_ofReal, hZ.integral_entry i j, Complex.ofReal_zero]
  have hx_var (j : Fin n) (i : Fin p) : ∫ ω, ‖x j ω i‖ ^ 2 ∂P = 1 := by
    simp_rw [x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hZ.integral_sq_entry i j
  have hx_m4 (j : Fin n) (i : Fin p) : ∫ ω, ‖x j ω i‖ ^ 4 ∂P ≤ M₄ := by
    have h4 (t : ℝ) : |t| ^ 4 = t ^ 4 := by
      have : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    simp_rw [x, Complex.norm_real, Real.norm_eq_abs, h4]
    exact hZ.integral_pow_four_entry_le i j
  -- Step A: `L²` bound on `d j - β`
  have hd_sub_β (j : Fin n) :
      MemLp (fun ω ↦ d j ω - β) 2 P ∧
        ∫ ω, ‖d j ω - β‖ ^ 2 ∂P ≤ (‖z‖ / z.im) ^ 4 * Eq := by
    let T1 (ω : Ω) : ℂ := qj j ω - (Complex.ofReal (n : ℝ)⁻¹) * (Aℂ * Rj j ω).trace
    let T2 (ω : Ω) : ℂ := (Complex.ofReal (n : ℝ)⁻¹) * (Aℂ * Rj j ω).trace - g ω
    let T3 (ω : Ω) : ℂ := g ω - γ
    have hT1_eq : T1 = fun ω ↦ (Complex.ofReal (n : ℝ)⁻¹) *
        (star (x j ω) ⬝ᵥ ((B * Rj j ω * B) *ᵥ x j ω) - (1 : ℂ) * (B * Rj j ω * B).trace) := by
      funext ω
      dsimp only [T1, qj, u]
      rw [star_mulVec_dotProduct_mulVec_mulVec hBh (x j ω), trace_mul_mul_eq_of_mul_self hBB]
      ring
    let M (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := B * Rj j ω * B
    have hΦM : Measurable (fun X : Matrix (Fin p) (Fin p) ℂ ↦ B * (X - z • 1)⁻¹ * B) :=
      (measurable_matrix_mul_const_right B).comp <|
        (measurable_matrix_mul_const_left B).comp (measurable_resolvent_shift z)
    have hM_meas : AEMeasurable M P :=
      hΦM.comp_aemeasurable ((measurable_anisoColSumErase B j).comp_aemeasurable hcols_meas)
    have hM_indep : IndepFun M (x j) P :=
      (indepFun_anisoColSumErase_column hZ B j).comp hΦM measurable_id
    have hM_frob : ∀ᵐ ω ∂P, open scoped Matrix.Norms.Frobenius in
        ‖M ω‖ ^ 2 ≤ C ^ 2 * ((p : ℝ) / z.im ^ 2) := .of_forall fun ω ↦ by
      open scoped Matrix.Norms.Frobenius in
      have hSj := (posSemidef_anisoColSumErase B n (cols ω) j).isHermitian
      have hRj_frob : ‖Rj j ω‖ ^ 2 ≤ (p : ℝ) / z.im ^ 2 := by
        simpa [Fintype.card_fin] using hSj.frobenius_norm_inv_sub_smul_one_sq_le hz.ne'
      calc
        ‖B * Rj j ω * B‖ ^ 2
            ≤ ‖B * Rj j ω‖ ^ 2 * ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ ^ 2 :=
              frobenius_norm_mul_sq_le_mul_toEuclideanCLM_sq _ _
        _ ≤ (‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ ^ 2 * ‖Rj j ω‖ ^ 2) *
              ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (frobenius_norm_mul_sq_le_toEuclideanCLM_sq_mul _ _) (sq_nonneg _)
        _ ≤ (C * ((p : ℝ) / z.im ^ 2)) * C :=
              mul_le_mul (mul_le_mul hB_op_sq hRj_frob (sq_nonneg _) hC) hB_op_sq (sq_nonneg _)
                (by positivity)
        _ = C ^ 2 * ((p : ℝ) / z.im ^ 2) := by ring
    have hQ1_mem := open scoped Matrix.Norms.Frobenius in
      memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun (M := M) (s := 1) (M4 := M₄)
        (C := C ^ 2 * ((p : ℝ) / z.im ^ 2)) hM_meas hM_indep (hx_indep j) (hx_mem4 j)
        (hx_mean j) (hx_var j) (hx_m4 j) hM₄.le (by positivity) hM_frob
    have hQ1_int := open scoped Matrix.Norms.Frobenius in
      integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun (M := M) (s := 1) (M4 := M₄)
        (C := C ^ 2 * ((p : ℝ) / z.im ^ 2)) hM_meas hM_indep (hx_indep j) (hx_mem4 j)
        (hx_mean j) (hx_var j) (hx_m4 j) hM₄.le (by positivity) hM_frob
    have hT1_mem : MemLp T1 2 P := by rw [hT1_eq]; exact hQ1_mem.const_mul _
    have hT1_sq : ∫ ω, ‖T1 ω‖ ^ 2 ∂P ≤ 2 * M₄ * C ^ 2 * (p : ℝ) / ((n : ℝ) ^ 2 * z.im ^ 2) := by
      have hpoint : (fun ω ↦ ‖T1 ω‖ ^ 2) = fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
          ‖star (x j ω) ⬝ᵥ (M ω *ᵥ x j ω) - (1 : ℂ) * (M ω).trace‖ ^ 2 := by
        funext ω
        rw [hT1_eq]
        dsimp only [M]
        rw [norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      rw [hpoint, integral_const_mul]
      calc
        (n : ℝ)⁻¹ ^ 2 * ∫ ω, ‖star (x j ω) ⬝ᵥ (M ω *ᵥ x j ω) - (1 : ℂ) * (M ω).trace‖ ^ 2 ∂P
            ≤ (n : ℝ)⁻¹ ^ 2 * (2 * M₄ * (C ^ 2 * ((p : ℝ) / z.im ^ 2))) :=
              mul_le_mul_of_nonneg_left hQ1_int (by positivity)
        _ = 2 * M₄ * C ^ 2 * (p : ℝ) / ((n : ℝ) ^ 2 * z.im ^ 2) := by ring
    have hT2_bound (ω : Ω) : ‖T2 ω‖ ≤ C / ((n : ℝ) * z.im) := by
      dsimp only [T2, g]
      rw [weightedTraceOfCols_def, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_sub_rev]
      have htr := norm_trace_mul_inv_sub_smul_one_sub_le Aℂ
        (posSemidef_anisoColSum B n (cols ω)).isHermitian
        (posSemidef_anisoColSumErase B n (cols ω) j).isHermitian hz.ne'
      rw [abs_of_pos hz] at htr
      have hrank : ((anisoColSum B n (cols ω) - anisoColSumErase B n (cols ω) j).rank : ℝ) ≤ 1 := by
        simpa using Nat.cast_le (α := ℝ).mpr (rank_anisoColSum_sub_erase_le_one B n (cols ω) j)
      calc
        (n : ℝ)⁻¹ * ‖(Aℂ * R ω).trace - (Aℂ * Rj j ω).trace‖
            ≤ (n : ℝ)⁻¹ * (1 * (C / z.im)) :=
              mul_le_mul_of_nonneg_left
                (htr.trans (mul_le_mul hrank (div_le_div_of_nonneg_right hAℂ_op hz.le)
                  (div_nonneg (norm_nonneg _) hz.le) zero_le_one))
                (by positivity)
        _ = C / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']
    have hT2_meas : AEStronglyMeasurable T2 P :=
      ((measurable_const.mul (measurable_matrix_trace.comp
        (measurable_matrix_mul_const_left Aℂ))).comp_aemeasurable
          (hRj_meas j)).aestronglyMeasurable.sub hg_meas
    have hT2_mem : MemLp T2 2 P :=
      MemLp.of_bound hT2_meas (C / ((n : ℝ) * z.im)) (.of_forall hT2_bound)
    have hT2_sq : ∫ ω, ‖T2 ω‖ ^ 2 ∂P ≤ C ^ 2 / ((n : ℝ) ^ 2 * z.im ^ 2) := by
      have h1 : Integrable (fun ω ↦ ‖T2 ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hT2_mem.aestronglyMeasurable).1 hT2_mem
      refine (integral_mono h1 (integrable_const (C ^ 2 / ((n : ℝ) ^ 2 * z.im ^ 2))) fun ω ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hT2_bound ω) 2).trans_eq (by ring)).trans_eq ?_
      simp
    have hT3_mem : MemLp T3 2 P := hg_mem.sub (memLp_const γ)
    have hT3_sq : ∫ ω, ‖T3 ω‖ ^ 2 ∂P ≤ 2 * C ^ 2 / ((n : ℝ) * z.im ^ 2) :=
      integral_norm_weightedTraceOfCols_sub_mean_sq_le hn B Aℂ hZ hz hC hAℂ_op
    have hq_split (ω : Ω) : qj j ω - γ = T1 ω + T2 ω + T3 ω := by dsimp only [T1, T2, T3]; ring
    have hq_mem : MemLp (fun ω ↦ qj j ω - γ) 2 P := by
      rw [show (fun ω ↦ qj j ω - γ) = fun ω ↦ T1 ω + T2 ω + T3 ω from funext hq_split]
      exact (hT1_mem.add hT2_mem).add hT3_mem
    have hq_sq : ∫ ω, ‖qj j ω - γ‖ ^ 2 ∂P ≤ Eq := by
      have hi1 := (memLp_two_iff_integrable_sq_norm hT1_mem.aestronglyMeasurable).1 hT1_mem
      have hi2 := (memLp_two_iff_integrable_sq_norm hT2_mem.aestronglyMeasurable).1 hT2_mem
      have hi3 := (memLp_two_iff_integrable_sq_norm hT3_mem.aestronglyMeasurable).1 hT3_mem
      have hiq := (memLp_two_iff_integrable_sq_norm hq_mem.aestronglyMeasurable).1 hq_mem
      have hi12 : Integrable (fun ω ↦ ‖T1 ω‖ ^ 2 + ‖T2 ω‖ ^ 2) P := hi1.add hi2
      have h3int : Integrable (fun ω ↦ 3 * (‖T1 ω‖ ^ 2 + ‖T2 ω‖ ^ 2 + ‖T3 ω‖ ^ 2)) P :=
        (hi12.add hi3).const_mul 3
      have hle := integral_mono hiq h3int fun ω ↦ by
        rw [hq_split ω]; exact norm_add_add_sq_le
      have hsum_eq : ∫ ω, 3 * (‖T1 ω‖ ^ 2 + ‖T2 ω‖ ^ 2 + ‖T3 ω‖ ^ 2) ∂P =
          3 * ((∫ ω, ‖T1 ω‖ ^ 2 ∂P) + (∫ ω, ‖T2 ω‖ ^ 2 ∂P) + ∫ ω, ‖T3 ω‖ ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2]
      rw [hsum_eq] at hle
      refine hle.trans <| (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT1_sq hT2_sq) hT3_sq)
        (by norm_num)).trans_eq ?_
      dsimp only [Eq]; field_simp [hn_pos.ne', hz.ne']
    have hd_bound (ω : Ω) : ‖d j ω - β‖ ≤ (‖z‖ / z.im) ^ 2 * ‖qj j ω - γ‖ := by
      have hSj := posSemidef_anisoColSumErase B n (cols ω) j
      have hden_ne : 1 + qj j ω ≠ 0 :=
        hSj.isHermitian.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero (n : ℝ)⁻¹ (u j ω) hz.ne'
      have hd_le : ‖d j ω‖ ≤ ‖z‖ / z.im :=
        hSj.norm_inv_one_add_mul_dotProduct_inv_sub_smul_one_le
          (inv_nonneg.mpr (Nat.cast_nonneg n)) (u j ω) hz
      have hdiff : d j ω - β = -(d j ω * β * (qj j ω - γ)) := by
        have h1γ : 1 + γ ≠ 0 := h1γ_ne
        dsimp only [d, β]; field_simp [hden_ne, h1γ]; ring
      rw [hdiff, norm_neg, norm_mul, norm_mul]
      calc
        ‖d j ω‖ * ‖β‖ * ‖qj j ω - γ‖
            ≤ ((‖z‖ / z.im) * (‖z‖ / z.im)) * ‖qj j ω - γ‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hd_le hβ_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = (‖z‖ / z.im) ^ 2 * ‖qj j ω - γ‖ := by ring
    have hd_mem : MemLp (fun ω ↦ d j ω - β) 2 P :=
      (hq_mem.norm.const_mul ((‖z‖ / z.im) ^ 2)).mono'
        ((hd_meas j).sub aemeasurable_const).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          simpa only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))] using
            hd_bound ω)
    refine ⟨hd_mem, ?_⟩
    have hid := (memLp_two_iff_integrable_sq_norm hd_mem.aestronglyMeasurable).1 hd_mem
    have hiq := (memLp_two_iff_integrable_sq_norm hq_mem.aestronglyMeasurable).1 hq_mem
    calc
      ∫ ω, ‖d j ω - β‖ ^ 2 ∂P
          ≤ ∫ ω, (‖z‖ / z.im) ^ 4 * ‖qj j ω - γ‖ ^ 2 ∂P :=
            integral_mono hid (hiq.const_mul _) fun ω ↦
              (pow_le_pow_left₀ (norm_nonneg _) (hd_bound ω) 2).trans_eq (by ring)
      _ = (‖z‖ / z.im) ^ 4 * ∫ ω, ‖qj j ω - γ‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (‖z‖ / z.im) ^ 4 * Eq := mul_le_mul_of_nonneg_left hq_sq (by positivity)
  -- Step B: Bound `‖m_tilde_bar - w‖`
  have hm_meas : AEStronglyMeasurable (fun ω ↦ stieltjesOfCols B z (cols ω)) P :=
    ((measurable_stieltjesOfCols B z).comp_aemeasurable hcols_meas).aestronglyMeasurable
  have hm_int : Integrable (fun ω ↦ stieltjesOfCols B z (cols ω)) P :=
    (integrable_const z.im⁻¹).mono' hm_meas (.of_forall fun ω ↦ norm_stieltjesOfCols_le B hz _)
  have hbound_tilde : ‖m_tilde_bar - w‖ ≤ (‖z‖ / z.im ^ 2) * Real.sqrt Eq := by
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hdiff_eq (ω : Ω) :
        (((p : ℂ) / (n : ℂ)) * stieltjesOfCols B z (cols ω) +
            ((p : ℂ) / (n : ℂ) - 1) / z) - w =
          -((n : ℂ) * z)⁻¹ * ∑ j : Fin n, (d j ω - β) := by
      have hcomp := companion_stieltjes_eq_neg_avg_inv_one_add B hp hn (cols ω) hz.ne'
      have hw_sum : w = -((n : ℂ) * z)⁻¹ * ∑ _j : Fin n, β := by
        dsimp only [w]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn0, hz0]
      rw [stieltjesOfCols_def, hcomp, hw_sum, Finset.sum_sub_distrib, mul_sub]
    have hmean_eq : m_tilde_bar - w =
        ∫ ω, ((((p : ℂ) / (n : ℂ)) * stieltjesOfCols B z (cols ω) +
          ((p : ℂ) / (n : ℂ) - 1) / z) - w) ∂P := by
      have h1 : Integrable (fun ω ↦ ((p : ℂ) / (n : ℂ)) * stieltjesOfCols B z (cols ω)) P :=
        hm_int.const_mul _
      have h2 : Integrable (fun ω ↦ ((p : ℂ) / (n : ℂ)) * stieltjesOfCols B z (cols ω) +
          ((p : ℂ) / (n : ℂ) - 1) / z) P :=
        h1.add (integrable_const _)
      rw [integral_sub h2 (integrable_const _), integral_add h1 (integrable_const _),
        integral_const_mul, integral_const, integral_const]
      simp [m_tilde_bar, m_bar, cols]
    rw [hmean_eq]
    have hsum_norm_int : Integrable (fun ω ↦ ∑ j : Fin n, ‖d j ω - β‖) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ ((hd_sub_β j).1.integrable one_le_two).norm
    have hnorm_sum_int : Integrable (fun ω ↦ ‖∑ j : Fin n, (d j ω - β)‖) P :=
      (integrable_finsetSum Finset.univ fun j _ ↦ (hd_sub_β j).1.integrable one_le_two).norm
    calc
      ‖∫ ω, ((((p : ℂ) / (n : ℂ)) * stieltjesOfCols B z (cols ω) +
            ((p : ℂ) / (n : ℂ) - 1) / z) - w) ∂P‖
          ≤ ∫ ω, ‖((((p : ℂ) / (n : ℂ)) * stieltjesOfCols B z (cols ω) +
              ((p : ℂ) / (n : ℂ) - 1) / z) - w)‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ ω, ((n : ℝ) * ‖z‖)⁻¹ * ‖∑ j : Fin n, (d j ω - β)‖ ∂P := by
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            dsimp only
            rw [hdiff_eq ω, norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_natCast]
      _ ≤ ∫ ω, ((n : ℝ) * ‖z‖)⁻¹ * ∑ j : Fin n, ‖d j ω - β‖ ∂P :=
            integral_mono (hnorm_sum_int.const_mul _) (hsum_norm_int.const_mul _) fun ω ↦
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((n : ℝ) * ‖z‖)⁻¹ * ∑ j : Fin n, ∫ ω, ‖d j ω - β‖ ∂P := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
              ((hd_sub_β j).1.integrable one_le_two).norm]
      _ ≤ ((n : ℝ) * ‖z‖)⁻¹ * ∑ _j : Fin n, ((‖z‖ / z.im) ^ 2 * Real.sqrt Eq) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
            exact (integral_norm_le_sqrt_integral_norm_sq (hd_sub_β j).1).trans <|
              (Real.sqrt_le_sqrt (hd_sub_β j).2).trans_eq <| by
                rw [Real.sqrt_mul (by positivity),
                  show (‖z‖ / z.im) ^ 4 = ((‖z‖ / z.im) ^ 2) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)]
      _ = (‖z‖ / z.im ^ 2) * Real.sqrt Eq := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne', hz_pos.ne', hz.ne']
  -- Step C: `L²` bounds on `Δr j` and `r j`, and bound on `‖m_bar - p⁻¹ * Q.trace‖`
  have hr_bounds (j : Fin n) :
      MemLp (Δr j) 2 P ∧ ∫ ω, ‖Δr j ω‖ ^ 2 ∂P ≤ Er ∧
        MemLp (r j) 2 P ∧ ∫ ω, ‖r j ω‖ ^ 2 ∂P ≤ 2 * (Er + Btr ^ 2) := by
    have hΔr_eq : Δr j = fun ω ↦ (Complex.ofReal (n : ℝ)⁻¹) *
        (star (x j ω) ⬝ᵥ ((B * Rj j ω * Q * B) *ᵥ x j ω) -
          (1 : ℂ) * (B * Rj j ω * Q * B).trace) := by
      funext ω
      dsimp only [Δr, r, u]
      rw [star_mulVec_dotProduct_mulVec_mulVec hBh (x j ω),
        trace_mul_mul_mul_eq_of_mul_self hBB, Matrix.mul_assoc B (Rj j ω) Q]
      ring
    let N (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := B * Rj j ω * Q * B
    have hΦN : Measurable (fun X : Matrix (Fin p) (Fin p) ℂ ↦ B * (X - z • 1)⁻¹ * Q * B) :=
      (measurable_matrix_mul_const_right B).comp <|
        (measurable_matrix_mul_const_right Q).comp <|
          (measurable_matrix_mul_const_left B).comp (measurable_resolvent_shift z)
    have hN_meas : AEMeasurable N P :=
      hΦN.comp_aemeasurable ((measurable_anisoColSumErase B j).comp_aemeasurable hcols_meas)
    have hN_indep : IndepFun N (x j) P :=
      (indepFun_anisoColSumErase_column hZ B j).comp hΦN measurable_id
    have hN_frob : ∀ᵐ ω ∂P, open scoped Matrix.Norms.Frobenius in
        ‖N ω‖ ^ 2 ≤ C ^ 2 * (p : ℝ) / z.im ^ 4 := .of_forall fun ω ↦ by
      open scoped Matrix.Norms.Frobenius in
      have hSj := (posSemidef_anisoColSumErase B n (cols ω) j).isHermitian
      have hRj_frob : ‖Rj j ω‖ ^ 2 ≤ (p : ℝ) / z.im ^ 2 := by
        simpa [Fintype.card_fin] using hSj.frobenius_norm_inv_sub_smul_one_sq_le hz.ne'
      have hQ_sq : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Q‖ ^ 2 ≤ (z.im⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hQ_op 2
      calc
        ‖B * Rj j ω * Q * B‖ ^ 2
            ≤ ‖B * Rj j ω * Q‖ ^ 2 * ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ ^ 2 :=
              frobenius_norm_mul_sq_le_mul_toEuclideanCLM_sq _ _
        _ ≤ (‖B * Rj j ω‖ ^ 2 * ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Q‖ ^ 2) *
              ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (frobenius_norm_mul_sq_le_mul_toEuclideanCLM_sq _ _) (sq_nonneg _)
        _ ≤ ((‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ ^ 2 * ‖Rj j ω‖ ^ 2) *
              ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Q‖ ^ 2) *
              ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) B‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (frobenius_norm_mul_sq_le_toEuclideanCLM_sq_mul _ _) (sq_nonneg _))
                (sq_nonneg _)
        _ ≤ ((C * ((p : ℝ) / z.im ^ 2)) * (z.im⁻¹) ^ 2) * C :=
              mul_le_mul
                (mul_le_mul (mul_le_mul hB_op_sq hRj_frob (sq_nonneg _) hC) hQ_sq
                  (sq_nonneg _) (by positivity))
                hB_op_sq (sq_nonneg _) (by positivity)
        _ = C ^ 2 * (p : ℝ) / z.im ^ 4 := by field_simp [hz.ne']
    have hQ2_mem := open scoped Matrix.Norms.Frobenius in
      memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun (M := N) (s := 1) (M4 := M₄)
        (C := C ^ 2 * (p : ℝ) / z.im ^ 4) hN_meas hN_indep (hx_indep j) (hx_mem4 j)
        (hx_mean j) (hx_var j) (hx_m4 j) hM₄.le (by positivity) hN_frob
    have hQ2_int := open scoped Matrix.Norms.Frobenius in
      integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun (M := N) (s := 1) (M4 := M₄)
        (C := C ^ 2 * (p : ℝ) / z.im ^ 4) hN_meas hN_indep (hx_indep j) (hx_mem4 j)
        (hx_mean j) (hx_var j) (hx_m4 j) hM₄.le (by positivity) hN_frob
    have hΔr_mem : MemLp (Δr j) 2 P := by rw [hΔr_eq]; exact hQ2_mem.const_mul _
    have hΔr_sq : ∫ ω, ‖Δr j ω‖ ^ 2 ∂P ≤ Er := by
      have hpoint : (fun ω ↦ ‖Δr j ω‖ ^ 2) = fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
          ‖star (x j ω) ⬝ᵥ (N ω *ᵥ x j ω) - (1 : ℂ) * (N ω).trace‖ ^ 2 := by
        funext ω
        rw [hΔr_eq]
        dsimp only [N]
        rw [norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      rw [hpoint, integral_const_mul]
      calc
        (n : ℝ)⁻¹ ^ 2 * ∫ ω, ‖star (x j ω) ⬝ᵥ (N ω *ᵥ x j ω) - (1 : ℂ) * (N ω).trace‖ ^ 2 ∂P
            ≤ (n : ℝ)⁻¹ ^ 2 * (2 * M₄ * (C ^ 2 * (p : ℝ) / z.im ^ 4)) :=
              mul_le_mul_of_nonneg_left hQ2_int (by positivity)
        _ = Er := by dsimp only [Er]; ring
    let trTerm (ω : Ω) : ℂ := (Complex.ofReal (n : ℝ)⁻¹) * (Q * Aℂ * Rj j ω).trace
    have htr_bound (ω : Ω) : ‖trTerm ω‖ ≤ Btr := by
      dsimp only [trTerm, Btr]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hSj := (posSemidef_anisoColSumErase B n (cols ω) j).isHermitian
      have hQA : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (Q * Aℂ)‖ ≤ z.im⁻¹ * C :=
        (norm_toEuclideanCLM_mul_le Q Aℂ).trans
          (mul_le_mul hQ_op hAℂ_op (norm_nonneg _) (by positivity))
      have hop : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (Q * Aℂ * Rj j ω)‖ ≤
          C / z.im ^ 2 :=
        ((norm_toEuclideanCLM_mul_le (Q * Aℂ) (Rj j ω)).trans
          (mul_le_mul hQA (norm_toEuclideanCLM_inv_sub_smul_one_le hSj hz)
            (norm_nonneg _) (by positivity))).trans_eq (by ring)
      calc
        (n : ℝ)⁻¹ * ‖(Q * Aℂ * Rj j ω).trace‖
            ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (C / z.im ^ 2)) :=
              mul_le_mul_of_nonneg_left
                ((norm_trace_le_card_mul_toEuclideanCLM _).trans
                  (mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg p)))
                (by positivity)
        _ = ((p : ℝ) / (n : ℝ)) * C / z.im ^ 2 := by ring
    have htr_meas : AEStronglyMeasurable trTerm P :=
      ((measurable_const.mul (measurable_matrix_trace.comp
        (measurable_matrix_mul_const_left (Q * Aℂ)))).comp_aemeasurable
        (hRj_meas j)).aestronglyMeasurable
    have htr_mem : MemLp trTerm 2 P := MemLp.of_bound htr_meas Btr (.of_forall htr_bound)
    have hr_split (ω : Ω) : r j ω = Δr j ω + trTerm ω := by dsimp only [Δr, trTerm]; ring
    have hr_mem : MemLp (r j) 2 P := by
      rw [show r j = fun ω ↦ Δr j ω + trTerm ω from funext hr_split]
      exact hΔr_mem.add htr_mem
    have hr_sq : ∫ ω, ‖r j ω‖ ^ 2 ∂P ≤ 2 * (Er + Btr ^ 2) := by
      have hi1 := (memLp_two_iff_integrable_sq_norm hΔr_mem.aestronglyMeasurable).1 hΔr_mem
      have hi2 := (memLp_two_iff_integrable_sq_norm htr_mem.aestronglyMeasurable).1 htr_mem
      have hir := (memLp_two_iff_integrable_sq_norm hr_mem.aestronglyMeasurable).1 hr_mem
      have htr_sq : ∫ ω, ‖trTerm ω‖ ^ 2 ∂P ≤ Btr ^ 2 := by
        refine (integral_mono hi2 (integrable_const _) fun ω ↦
          pow_le_pow_left₀ (norm_nonneg _) (htr_bound ω) 2).trans_eq ?_
        simp
      have h2int : Integrable (fun ω ↦ 2 * (‖Δr j ω‖ ^ 2 + ‖trTerm ω‖ ^ 2)) P :=
        (hi1.add hi2).const_mul 2
      have hle := integral_mono hir h2int fun ω ↦ by
        rw [hr_split ω]; exact norm_add_sq_le
      have hsum_eq : ∫ ω, 2 * (‖Δr j ω‖ ^ 2 + ‖trTerm ω‖ ^ 2) ∂P =
          2 * ((∫ ω, ‖Δr j ω‖ ^ 2 ∂P) + ∫ ω, ‖trTerm ω‖ ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add hi1 hi2]
      rw [hsum_eq] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (add_le_add hΔr_sq htr_sq) zero_le_two)
    exact ⟨hΔr_mem, hΔr_sq, hr_mem, hr_sq⟩
  have hbound_Q :
      ‖m_bar - ((p : ℂ)⁻¹) * Q.trace‖ ≤
        ‖z‖ * C / ((p : ℝ) * z.im ^ 3) +
          ((n : ℝ) / (p : ℝ)) * (‖z‖ / z.im) * Real.sqrt Er +
          ((n : ℝ) / (p : ℝ)) * ((‖z‖ / z.im) ^ 2 * Real.sqrt Eq) *
            Real.sqrt (2 * (Er + Btr ^ 2)) := by
    let T1 (j : Fin n) (ω : Ω) : ℂ :=
      (Complex.ofReal (n : ℝ)⁻¹) * β * ((Q * Aℂ * R ω).trace - (Q * Aℂ * Rj j ω).trace)
    let T2 (j : Fin n) (ω : Ω) : ℂ := β * Δr j ω
    let T3 (j : Fin n) (ω : Ω) : ℂ := (d j ω - β) * r j ω
    have hT1_bound (j : Fin n) (ω : Ω) : ‖T1 j ω‖ ≤ ‖z‖ * C / ((n : ℝ) * z.im ^ 3) := by
      dsimp only [T1]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htr := norm_trace_mul_inv_sub_smul_one_sub_le (Q * Aℂ)
        (posSemidef_anisoColSum B n (cols ω)).isHermitian
        (posSemidef_anisoColSumErase B n (cols ω) j).isHermitian hz.ne'
      rw [abs_of_pos hz] at htr
      have hrank : ((anisoColSum B n (cols ω) - anisoColSumErase B n (cols ω) j).rank : ℝ) ≤ 1 := by
        simpa using Nat.cast_le (α := ℝ).mpr (rank_anisoColSum_sub_erase_le_one B n (cols ω) j)
      have hQA : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) (Q * Aℂ)‖ ≤ z.im⁻¹ * C :=
        (norm_toEuclideanCLM_mul_le Q Aℂ).trans
          (mul_le_mul hQ_op hAℂ_op (norm_nonneg _) (by positivity))
      have htr_le : ‖(Q * Aℂ * R ω).trace - (Q * Aℂ * Rj j ω).trace‖ ≤ C / z.im ^ 2 :=
        (htr.trans (mul_le_mul hrank (div_le_div_of_nonneg_right hQA hz.le)
          (div_nonneg (norm_nonneg _) hz.le) zero_le_one)).trans_eq (by field_simp [hz.ne'])
      calc
        (n : ℝ)⁻¹ * ‖β‖ * ‖(Q * Aℂ * R ω).trace - (Q * Aℂ * Rj j ω).trace‖
            ≤ (n : ℝ)⁻¹ * (‖z‖ / z.im) * (C / z.im ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hβ_norm (by positivity)) htr_le
                (norm_nonneg _) (by positivity)
        _ = ‖z‖ * C / ((n : ℝ) * z.im ^ 3) := by field_simp [hn_pos.ne', hz.ne']
    have hR_meas : AEMeasurable R P :=
      ((measurable_resolvent_shift z).comp (measurable_anisoColSum B)).comp_aemeasurable hcols_meas
    have hT1_int (j : Fin n) : Integrable (T1 j) P := by
      have hm1 : AEStronglyMeasurable (T1 j) P := by
        have h1 : Measurable (fun X : Matrix (Fin p) (Fin p) ℂ ↦ (Q * Aℂ * X).trace) :=
          measurable_matrix_trace.comp (measurable_matrix_mul_const_left (Q * Aℂ))
        exact (((h1.comp_aemeasurable hR_meas).sub
          (h1.comp_aemeasurable (hRj_meas j))).const_mul _).aestronglyMeasurable
      exact (integrable_const (‖z‖ * C / ((n : ℝ) * z.im ^ 3))).mono' hm1
        (.of_forall (hT1_bound j))
    have hT2_int (j : Fin n) : Integrable (T2 j) P :=
      ((hr_bounds j).1.integrable one_le_two).const_mul β
    have hT3_int (j : Fin n) : Integrable (T3 j) P :=
      (hd_sub_β j).1.integrable_mul (hr_bounds j).2.2.1
    have hT1_norm_le (j : Fin n) : ∫ ω, ‖T1 j ω‖ ∂P ≤ ‖z‖ * C / ((n : ℝ) * z.im ^ 3) := by
      refine (integral_mono (hT1_int j).norm (integrable_const _) (hT1_bound j)).trans_eq ?_
      simp
    have hT2_norm_le (j : Fin n) : ∫ ω, ‖T2 j ω‖ ∂P ≤ (‖z‖ / z.im) * Real.sqrt Er := by
      have h1 : (fun ω ↦ ‖T2 j ω‖) = fun ω ↦ ‖β‖ * ‖Δr j ω‖ := funext fun ω ↦ norm_mul β _
      rw [h1, integral_const_mul]
      exact mul_le_mul hβ_norm
        ((integral_norm_le_sqrt_integral_norm_sq (hr_bounds j).1).trans
          (Real.sqrt_le_sqrt (hr_bounds j).2.1))
        (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    have hT3_norm_le (j : Fin n) :
        ∫ ω, ‖T3 j ω‖ ∂P ≤ ((‖z‖ / z.im) ^ 2 * Real.sqrt Eq) * Real.sqrt (2 * (Er + Btr ^ 2)) := by
      refine (integral_norm_mul_le_sqrt_mul_sqrt (hd_sub_β j).1 (hr_bounds j).2.2.1).trans ?_
      have hL : Real.sqrt (∫ ω, ‖d j ω - β‖ ^ 2 ∂P) ≤ (‖z‖ / z.im) ^ 2 * Real.sqrt Eq :=
        (Real.sqrt_le_sqrt (hd_sub_β j).2).trans_eq <| by
          rw [Real.sqrt_mul (by positivity),
            show (‖z‖ / z.im) ^ 4 = ((‖z‖ / z.im) ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
      have hR : Real.sqrt (∫ ω, ‖r j ω‖ ^ 2 ∂P) ≤ Real.sqrt (2 * (Er + Btr ^ 2)) :=
        Real.sqrt_le_sqrt (hr_bounds j).2.2.2
      exact mul_le_mul hL hR (Real.sqrt_nonneg _) (by positivity)
    have hT_sub_int (j : Fin n) : Integrable (fun ω ↦ T1 j ω - T2 j ω - T3 j ω) P :=
      ((hT1_int j).sub (hT2_int j)).sub (hT3_int j)
    have hmean_diff : m_bar - ((p : ℂ)⁻¹) * Q.trace =
        ((p : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, (T1 j ω - T2 j ω - T3 j ω) ∂P := by
      have hpoint (ω : Ω) :
          stieltjesOfCols B z (cols ω) - ((p : ℂ)⁻¹) * Q.trace =
            ((p : ℂ)⁻¹) * ∑ j : Fin n, (T1 j ω - T2 j ω - T3 j ω) := by
        rw [stieltjesOfCols_def, ← mul_sub]
        congr 1
        exact trace_resolvent_sub_silversteinQ B hAℂ_psd hn (cols ω) hβ_im hz
      calc
        m_bar - ((p : ℂ)⁻¹) * Q.trace
            = ∫ ω, (stieltjesOfCols B z (cols ω) - ((p : ℂ)⁻¹) * Q.trace) ∂P := by
              rw [integral_sub hm_int (integrable_const _), integral_const]; simp [m_bar, cols]
        _ = ∫ ω, ((p : ℂ)⁻¹) * ∑ j : Fin n, (T1 j ω - T2 j ω - T3 j ω) ∂P :=
              integral_congr_ae (.of_forall hpoint)
        _ = ((p : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, (T1 j ω - T2 j ω - T3 j ω) ∂P := by
              rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hT_sub_int j]
    rw [hmean_diff, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm_le (j : Fin n) :
        ‖∫ ω, (T1 j ω - T2 j ω - T3 j ω) ∂P‖ ≤
          ‖z‖ * C / ((n : ℝ) * z.im ^ 3) +
            (‖z‖ / z.im) * Real.sqrt Er +
            ((‖z‖ / z.im) ^ 2 * Real.sqrt Eq) * Real.sqrt (2 * (Er + Btr ^ 2)) := by
      have h12 : Integrable (fun ω ↦ ‖T1 j ω‖ + ‖T2 j ω‖) P :=
        (hT1_int j).norm.add (hT2_int j).norm
      have hsum_int : Integrable (fun ω ↦ ‖T1 j ω‖ + ‖T2 j ω‖ + ‖T3 j ω‖) P :=
        h12.add (hT3_int j).norm
      calc
        ‖∫ ω, (T1 j ω - T2 j ω - T3 j ω) ∂P‖
            ≤ ∫ ω, ‖T1 j ω - T2 j ω - T3 j ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (‖T1 j ω‖ + ‖T2 j ω‖ + ‖T3 j ω‖) ∂P := by
              refine integral_mono (hT_sub_int j).norm hsum_int fun ω ↦ ?_
              exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ = (∫ ω, ‖T1 j ω‖ ∂P) + (∫ ω, ‖T2 j ω‖ ∂P) + ∫ ω, ‖T3 j ω‖ ∂P := by
              rw [integral_add h12 (hT3_int j).norm,
                integral_add (hT1_int j).norm (hT2_int j).norm]
        _ ≤ _ := add_le_add (add_le_add (hT1_norm_le j) (hT2_norm_le j)) (hT3_norm_le j)
    calc
      (p : ℝ)⁻¹ * ‖∑ j : Fin n, ∫ ω, (T1 j ω - T2 j ω - T3 j ω) ∂P‖
          ≤ (p : ℝ)⁻¹ * ∑ j : Fin n, ‖∫ ω, (T1 j ω - T2 j ω - T3 j ω) ∂P‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _j : Fin n,
            (‖z‖ * C / ((n : ℝ) * z.im ^ 3) +
              (‖z‖ / z.im) * Real.sqrt Er +
              ((‖z‖ / z.im) ^ 2 * Real.sqrt Eq) * Real.sqrt (2 * (Er + Btr ^ 2))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_le j) (by positivity)
      _ = ‖z‖ * C / ((p : ℝ) * z.im ^ 3) +
            ((n : ℝ) / (p : ℝ)) * (‖z‖ / z.im) * Real.sqrt Er +
            ((n : ℝ) / (p : ℝ)) * ((‖z‖ / z.im) ^ 2 * Real.sqrt Eq) *
              Real.sqrt (2 * (Er + Btr ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hp_pos.ne', hn_pos.ne', hz.ne']
  exact ⟨hbound_tilde, hbound_Q⟩

end FiniteSampleSilverstein

/-! ### Bounded continuous Silverstein kernel, fixed-point limit, and main bulk law -/

section SilversteinLimit

private lemma one_add_max_mul_ne_zero (t : ℝ) {w : ℂ} (hw : 0 < w.im) :
    1 + ((max t 0 : ℝ) : ℂ) * w ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
  have hmax : max t 0 = 0 := (mul_eq_zero.mp him).resolve_right hw.ne'
  rw [hmax, Complex.ofReal_zero, zero_mul, add_zero] at h
  exact one_ne_zero h

private lemma norm_silversteinKernel_le (t : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ‖((max t 0 : ℝ) : ℂ) / (1 + ((max t 0 : ℝ) : ℂ) * w)‖ ≤ w.im⁻¹ := by
  set s : ℝ := max t 0
  have hs : 0 ≤ s := le_max_right t 0
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · rw [← hs0]; simp [hw.le]
  have him : s * w.im ≤ ‖1 + (s : ℂ) * w‖ := by
    have h1 : (1 + (s : ℂ) * w).im = s * w.im := by simp
    calc
      s * w.im = (1 + (s : ℂ) * w).im := h1.symm
      _ ≤ |(1 + (s : ℂ) * w).im| := le_abs_self _
      _ ≤ ‖1 + (s : ℂ) * w‖ := Complex.abs_im_le_norm _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs]
  calc
    s / ‖1 + (s : ℂ) * w‖ ≤ s / (s * w.im) :=
      div_le_div_of_nonneg_left hs (mul_pos hs_pos hw) him
    _ = w.im⁻¹ := by field_simp [hs_pos.ne', hw.ne']

private noncomputable def silversteinKernelBCF (w : ℂ) (hw : 0 < w.im) :
    BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ ((max t 0 : ℝ) : ℂ) / (1 + ((max t 0 : ℝ) : ℂ) * w))
    (by
      have hmax : Continuous (fun t : ℝ ↦ ((max t 0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_id.max continuous_const)
      exact hmax.div (continuous_const.add (hmax.mul continuous_const))
        fun t ↦ one_add_max_mul_ne_zero t hw)
    w.im⁻¹ (fun t ↦ norm_silversteinKernel_le t hw)

private lemma norm_silversteinKernel_sub_le (t : ℝ) {w₁ w₂ : ℂ}
    (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) :
    ‖silversteinKernelBCF w₁ hw₁ t - silversteinKernelBCF w₂ hw₂ t‖ ≤
      w₁.im⁻¹ * w₂.im⁻¹ * ‖w₁ - w₂‖ := by
  change ‖((max t 0 : ℝ) : ℂ) / (1 + ((max t 0 : ℝ) : ℂ) * w₁) -
      ((max t 0 : ℝ) : ℂ) / (1 + ((max t 0 : ℝ) : ℂ) * w₂)‖ ≤ _
  set s : ℂ := ((max t 0 : ℝ) : ℂ)
  have h1 := one_add_max_mul_ne_zero t hw₁
  have h2 := one_add_max_mul_ne_zero t hw₂
  have hdiff : s / (1 + s * w₁) - s / (1 + s * w₂) =
      (s / (1 + s * w₁)) * (s / (1 + s * w₂)) * (w₂ - w₁) := by
    rw [div_sub_div _ _ h1 h2, div_mul_div_comm, div_mul_eq_mul_div]
    congr 1; ring
  rw [hdiff, norm_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (norm_silversteinKernel_le t hw₁) (norm_silversteinKernel_le t hw₂)
      (norm_nonneg _) (by positivity))
    (norm_nonneg _)

private lemma integral_silversteinKernel_eq_of_ae_nonneg {μ : Measure ℝ}
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {w : ℂ} (hw : 0 < w.im) :
    ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂μ = ∫ t : ℝ, silversteinKernelBCF w hw t ∂μ := by
  refine integral_congr_ae (hμ.mono fun t ht ↦ ?_)
  change (t : ℂ) / (1 + (t : ℂ) * w) = ((max t 0 : ℝ) : ℂ) / (1 + ((max t 0 : ℝ) : ℂ) * w)
  rw [max_eq_left ht]

/-- **Joint expected weighted-trace and Stieltjes transform convergence** for anisotropic sample
covariance matrices over varying probability spaces `(Ω k, P k)` and fourth-moment bounds `M₄ k`
with `M₄ k / n k → 0`: at every `z ∈ ℂ⁺`, both
`𝔼_{P k}[n_k⁻¹ tr(A_k (S_k - z I)⁻¹)] → -(z * v_{c,H}(z))⁻¹ - 1` and
`𝔼_{P k}[m_k(z)] → resolventTransform (generalizedMarchenkoPasturMeasure c H) z`. -/
theorem tendsto_integral_weightedTraceOfCols_and_resolventTransform_of_varying
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c : ℝ} {M₄ : ℕ → ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : ∀ k, 0 < M₄ k)
    (hM₄_div : Tendsto (fun k ↦ M₄ k / (n k : ℝ)) atTop (𝓝 0))
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H)
    {C : ℝ} (hC : 0 ≤ C) (hAnorm : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖A k‖ ≤ C)
    (hpsd : ∀ k, (A k).PosSemidef)
    (hspec : Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) (P k) (M₄ k))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun k ↦ ∫ ω,
        weightedTraceOfCols ((CFC.sqrt (A k)).map Complex.ofReal) ((A k).map Complex.ofReal) z
          (fun j i ↦ Z k ω i j) ∂P k)
      atTop (𝓝 (-(z * generalizedCompanionMPStieltjes c H z)⁻¹ - 1)) ∧
    Tendsto
      (fun k ↦ ∫ ω,
        resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z ∂P k)
      atTop (𝓝 (resolventTransform (generalizedMarchenkoPasturMeasure c H) z)) := by
  let B (k : ℕ) := (CFC.sqrt (A k)).map Complex.ofReal
  let Aℂ (k : ℕ) := (A k).map Complex.ofReal
  let γ (k : ℕ) : ℂ := gammaParam (P k) (A k) (Z k) z
  let β (k : ℕ) : ℂ := (1 + γ k)⁻¹
  let w (k : ℕ) : ℂ := -z⁻¹ * β k
  let Q (k : ℕ) := (β k • Aℂ k - z • 1)⁻¹
  let m_bar (k : ℕ) : ℂ := ∫ ω, stieltjesOfCols (B k) z (fun j i ↦ Z k ω i j) ∂P k
  let m_tilde_bar (k : ℕ) : ℂ :=
    ((p k : ℂ) / (n k : ℂ)) * m_bar k + ((p k : ℂ) / (n k : ℂ) - 1) / z
  let I (k : ℕ) : ℂ :=
    ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w k)
      ∂((A k).spectralMeasure (hpsd k).isHermitian : Measure ℝ)
  have hm_eq (k : ℕ) :
      (∫ ω, resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z ∂P k) =
        m_bar k := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact resolventTransform_anisotropicSampleCovariance_eq_stieltjesOfCols (A k) (Z k ω) hz.ne'
  simp_rw [hm_eq]
  have hc_pos : 0 < c := hS.aspectRatio_pos
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; rw [h] at hz; simp at hz)
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  -- Auxiliary asymptotic limits
  have hrat : Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c) := hS.tendsto_aspectRatio
  have hrat_C : Tendsto (fun k ↦ (p k : ℂ) / (n k : ℂ)) atTop (𝓝 (c : ℂ)) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hrat
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using h1
  have hinv_n : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hinv_p : Tendsto (fun k ↦ ((p k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_featureDim_atTop)
  have hinv_n2 : Tendsto (fun k ↦ ((n k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow two_ne_zero] using hinv_n.pow 2
  have hM₄_p_div_n2 : Tendsto (fun k ↦ M₄ k * (p k : ℝ) / (n k : ℝ) ^ 2) atTop (𝓝 0) := by
    have h : (fun k ↦ M₄ k * (p k : ℝ) / (n k : ℝ) ^ 2) =
        fun k ↦ (M₄ k / (n k : ℝ)) * ((p k : ℝ) / (n k : ℝ)) := funext fun k ↦ by ring
    rw [h]
    simpa only [zero_mul] using hM₄_div.mul hrat
  have hn_div_p : Tendsto (fun k ↦ (n k : ℝ) / (p k : ℝ)) atTop (𝓝 c⁻¹) := by
    have h : (fun k ↦ (n k : ℝ) / (p k : ℝ)) = fun k ↦ ((p k : ℝ) / (n k : ℝ))⁻¹ :=
      funext fun k ↦ by rw [inv_div]
    rw [h]
    exact hrat.inv₀ hc_pos.ne'
  let Eq (k : ℕ) : ℝ := 3 * C ^ 2 / z.im ^ 2 *
    (2 * M₄ k * (p k : ℝ) / (n k : ℝ) ^ 2 + ((n k : ℝ) ^ 2)⁻¹ + 2 * (n k : ℝ)⁻¹)
  let Er (k : ℕ) : ℝ := 2 * M₄ k * C ^ 2 * (p k : ℝ) / ((n k : ℝ) ^ 2 * z.im ^ 4)
  let Btr (k : ℕ) : ℝ := ((p k : ℝ) / (n k : ℝ)) * C / z.im ^ 2
  have hEq_zero : Tendsto Eq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 2 * M₄ k * (p k : ℝ) / (n k : ℝ) ^ 2) atTop (𝓝 0) := by
      have heq : (fun k ↦ 2 * M₄ k * (p k : ℝ) / (n k : ℝ) ^ 2) =
          fun k ↦ 2 * (M₄ k * (p k : ℝ) / (n k : ℝ) ^ 2) := funext fun k ↦ by ring
      rw [heq]; simpa only [mul_zero] using hM₄_p_div_n2.const_mul 2
    have h2 : Tendsto (fun k ↦ 2 * (n k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv_n.const_mul 2
    simpa only [add_zero, mul_zero] using
      ((h1.add hinv_n2).add h2).const_mul (3 * C ^ 2 / z.im ^ 2)
  have hEr_zero : Tendsto Er atTop (𝓝 0) := by
    have heq : Er = fun k ↦ (2 * C ^ 2 / z.im ^ 4) * (M₄ k * (p k : ℝ) / (n k : ℝ) ^ 2) :=
      funext fun k ↦ by dsimp only [Er]; ring
    rw [heq]; simpa only [mul_zero] using hM₄_p_div_n2.const_mul _
  have hBtr_lim : Tendsto Btr atTop (𝓝 (c * C / z.im ^ 2)) :=
    (hrat.mul_const C).div_const (z.im ^ 2)
  -- Error sequences tend to `0`
  have hm_tilde_sub_w : Tendsto (fun k ↦ m_tilde_bar k - w k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hEq_zero).const_mul (‖z‖ / z.im ^ 2))
    filter_upwards [hAnorm] with k hk
    exact (finite_sample_silverstein_bounds (hS.featureDim_pos k) (hS.sampleSize_pos k)
      (hpsd k) (hZ k) (hM₄ k) hC hk hz).1
  have hm_bar_sub_Q : Tendsto (fun k ↦ m_bar k - ((p k : ℂ)⁻¹) * (Q k).trace) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim1 : Tendsto (fun k ↦ ‖z‖ * C / ((p k : ℝ) * z.im ^ 3)) atTop (𝓝 0) := by
      have heq : (fun k ↦ ‖z‖ * C / ((p k : ℝ) * z.im ^ 3)) =
          fun k ↦ (‖z‖ * C / z.im ^ 3) * (p k : ℝ)⁻¹ := funext fun k ↦ by ring
      rw [heq]; simpa only [mul_zero] using hinv_p.const_mul _
    have hlim2 : Tendsto (fun k ↦ ((n k : ℝ) / (p k : ℝ)) * (‖z‖ / z.im) * Real.sqrt (Er k))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        (hn_div_p.mul_const (‖z‖ / z.im)).mul
          (Real.continuous_sqrt.continuousAt.tendsto.comp hEr_zero)
    have hlim3 : Tendsto (fun k ↦ ((n k : ℝ) / (p k : ℝ)) *
        ((‖z‖ / z.im) ^ 2 * Real.sqrt (Eq k)) * Real.sqrt (2 * (Er k + Btr k ^ 2)))
        atTop (𝓝 0) := by
      have hA_zero : Tendsto (fun k ↦ ((n k : ℝ) / (p k : ℝ)) *
          ((‖z‖ / z.im) ^ 2 * Real.sqrt (Eq k))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
          hn_div_p.mul
            ((Real.continuous_sqrt.continuousAt.tendsto.comp hEq_zero).const_mul ((‖z‖ / z.im) ^ 2))
      have hB_lim : Tendsto (fun k ↦ Real.sqrt (2 * (Er k + Btr k ^ 2))) atTop
          (𝓝 (Real.sqrt (2 * (0 + (c * C / z.im ^ 2) ^ 2)))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp
          ((hEr_zero.add (hBtr_lim.pow 2)).const_mul 2)
      simpa only [zero_mul] using hA_zero.mul hB_lim
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [add_zero] using (hlim1.add hlim2).add hlim3)
    filter_upwards [hAnorm] with k hk
    exact (finite_sample_silverstein_bounds (hS.featureDim_pos k) (hS.sampleSize_pos k)
      (hpsd k) (hZ k) (hM₄ k) hC hk hz).2
  -- Approximate Silverstein equation tends to `0`
  have happrox_zero :
      Tendsto (fun k ↦ 1 + z * w k - ((p k : ℂ) / (n k : ℂ)) * w k * I k) atTop (𝓝 0) := by
    have hid (k : ℕ) : 1 + z * w k - ((p k : ℂ) / (n k : ℂ)) * w k * I k =
        z * (w k - m_tilde_bar k) +
          ((p k : ℂ) / (n k : ℂ)) * z * (m_bar k - ((p k : ℂ)⁻¹) * (Q k).trace) := by
      obtain ⟨hγ_im, hzy_im⟩ := gammaParam_positivity (hpsd k) (hZ k) hz
      obtain ⟨_, _, hβ_im, _, _⟩ := beta_w_bounds hz hγ_im hzy_im (M := ‖γ k‖) le_rfl
      have hQ_id := (hpsd k).map_ofReal.one_add_mul_normalized_trace_inv_smul_sub_smul_one hβ_im hz
      rw [Fintype.card_fin, Matrix.spectralMeasure_map_ofReal] at hQ_id
      have hmt : 1 + z * m_tilde_bar k = ((p k : ℂ) / (n k : ℂ)) * (1 + z * m_bar k) := by
        dsimp only [m_tilde_bar]; field_simp [hz0]; ring
      have hQ_eq : 1 + z * (((p k : ℂ)⁻¹) * (Q k).trace) = w k * I k := hQ_id
      linear_combination hmt + ((p k : ℂ) / (n k : ℂ)) * hQ_eq
    simp_rw [hid]
    have h1 : Tendsto (fun k ↦ z * (w k - m_tilde_bar k)) atTop (𝓝 0) := by
      have hneg := hm_tilde_sub_w.neg
      simp only [neg_sub, neg_zero] at hneg
      simpa only [mul_zero] using hneg.const_mul z
    have h2 : Tendsto (fun k ↦ ((p k : ℂ) / (n k : ℂ)) * z *
        (m_bar k - ((p k : ℂ)⁻¹) * (Q k).trace)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hrat_C.mul_const z).mul hm_bar_sub_Q
    simpa only [add_zero] using h1.add h2
  -- Compactness of `w k` in `K ⊂ ℂ⁺`
  let δ₀ : ℝ := z.im / (‖z‖ * (1 + (c + 1) * (C / z.im))) ^ 2
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  let K : Set ℂ := {u : ℂ | δ₀ ≤ u.im ∧ ‖u‖ ≤ z.im⁻¹}
  have hK_compact : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := z.im⁻¹)).subset fun u hu ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
  have hw_mem_K : ∀ᶠ k in atTop, w k ∈ K := by
    have hrat_le : ∀ᶠ k in atTop, (p k : ℝ) / (n k : ℝ) ≤ c + 1 :=
      hrat.eventually (Iic_mem_nhds (lt_add_one c))
    filter_upwards [hAnorm, hrat_le] with k hk hkr
    obtain ⟨hγ_im, hzy_im⟩ := gammaParam_positivity (hpsd k) (hZ k) hz
    have hγ_le : ‖γ k‖ ≤ (c + 1) * (C / z.im) :=
      (gammaParam_norm_le (P := P k) (Z := Z k) hz hC hk).trans
        (mul_le_mul_of_nonneg_right hkr (by positivity))
    obtain ⟨_, _, _, hw_norm, hw_im⟩ := beta_w_bounds hz hγ_im hzy_im hγ_le
    exact ⟨hw_im, hw_norm⟩
  -- Every ultrafilter cluster point of `w k` is `generalizedCompanionMPStieltjes c H z`
  have hw_tend : Tendsto w atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
    have hUK : (U.map w : Filter ℂ) ≤ 𝓟 K :=
      Filter.le_principal_iff.2 (hU hw_mem_K)
    obtain ⟨w₀, hw₀K, hw₀_tend⟩ := hK_compact.ultrafilter_le_nhds (U.map w) hUK
    have hw₀_tend : Tendsto w U (𝓝 w₀) := hw₀_tend
    have hw₀_im : 0 < w₀.im := hδ₀.trans_le hw₀K.1
    have hw₀_ne : w₀ ≠ 0 := by intro h; rw [h] at hw₀_im; simp at hw₀_im
    have hI_tend : Tendsto I U (𝓝 (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w₀) ∂H)) := by
      let J (k : ℕ) : ℂ :=
        ∫ t : ℝ, silversteinKernelBCF w₀ hw₀_im t
          ∂((A k).spectralMeasure (hpsd k).isHermitian : Measure ℝ)
      have hJ_tend : Tendsto J atTop (𝓝 (∫ t : ℝ, silversteinKernelBCF w₀ hw₀_im t ∂H)) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hspec
          (silversteinKernelBCF w₀ hw₀_im)
      have hH_eq : ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w₀) ∂H =
          ∫ t : ℝ, silversteinKernelBCF w₀ hw₀_im t ∂H :=
        integral_silversteinKernel_eq_of_ae_nonneg
          (hH.ae_mem_Icc_upperSupportEdge.mono fun _ ht ↦ ht.1) hw₀_im
      have hIJ_zero : Tendsto (fun k ↦ I k - J k) U (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun k ↦ δ₀⁻¹ * δ₀⁻¹ * ‖w k - w₀‖) U (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp hw₀_tend).const_mul (δ₀⁻¹ * δ₀⁻¹)
        refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
        filter_upwards [hU hw_mem_K] with k hk
        have hwk_im : 0 < (w k).im := hδ₀.trans_le hk.1
        have hIk_eq : I k = ∫ t : ℝ, silversteinKernelBCF (w k) hwk_im t
            ∂((A k).spectralMeasure (hpsd k).isHermitian : Measure ℝ) := by
          dsimp only [I]
          rw [Matrix.integral_spectralMeasure, Matrix.integral_spectralMeasure]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change _ = ((max ((hpsd k).isHermitian.eigenvalues i) 0 : ℝ) : ℂ) /
            (1 + ((max ((hpsd k).isHermitian.eigenvalues i) 0 : ℝ) : ℂ) * w k)
          rw [max_eq_left ((hpsd k).eigenvalues_nonneg i)]
        rw [hIk_eq]
        have hint1 : Integrable (silversteinKernelBCF (w k) hwk_im)
            ((A k).spectralMeasure (hpsd k).isHermitian : Measure ℝ) :=
          (silversteinKernelBCF (w k) hwk_im).integrable _
        have hint2 : Integrable (silversteinKernelBCF w₀ hw₀_im)
            ((A k).spectralMeasure (hpsd k).isHermitian : Measure ℝ) :=
          (silversteinKernelBCF w₀ hw₀_im).integrable _
        rw [← integral_sub hint1 hint2]
        refine (norm_integral_le_of_norm_le_const (C := δ₀⁻¹ * δ₀⁻¹ * ‖w k - w₀‖)
          (.of_forall fun t ↦ ?_)).trans_eq (by simp)
        exact (norm_silversteinKernel_sub_le t hwk_im hw₀_im).trans <|
          mul_le_mul_of_nonneg_right
            (mul_le_mul (inv_anti₀ hδ₀ hk.1) (inv_anti₀ hδ₀ hw₀K.1) (by positivity) (by positivity))
            (norm_nonneg _)
      rw [hH_eq]
      have hsum_eq : I = fun k ↦ (I k - J k) + J k := funext fun k ↦ by ring
      rw [hsum_eq]
      simpa only [Function.comp_def, zero_add] using hIJ_zero.add (hJ_tend.comp hU)
    have hlim_U :
        Tendsto (fun k ↦ 1 + z * w k - ((p k : ℂ) / (n k : ℂ)) * w k * I k) U
          (𝓝 (1 + z * w₀ - (c : ℂ) * w₀ * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w₀) ∂H)) :=
      (tendsto_const_nhds.add (hw₀_tend.const_mul z)).sub
        (((hrat_C.comp hU).mul hw₀_tend).mul hI_tend)
    have hzero_eq :
        1 + z * w₀ - (c : ℂ) * w₀ * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w₀) ∂H = 0 :=
      tendsto_nhds_unique hlim_U (happrox_zero.comp hU)
    have hfix : -w₀⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w₀) ∂H := by
      have hmul : w₀ * (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w₀) ∂H) = -1 := by
        linear_combination hzero_eq
      calc
        -w₀⁻¹ = w₀⁻¹ * (-1) := by ring
        _ = w₀⁻¹ * (w₀ * (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w₀) ∂H)) := by
              rw [hmul]
        _ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w₀) ∂H := by
              rw [← mul_assoc, inv_mul_cancel₀ hw₀_ne, one_mul]
    have hw₀_eq : w₀ = generalizedCompanionMPStieltjes c H z :=
      eq_generalizedCompanionMPStieltjes_of_fixedPoint hc_pos.le hH hz hw₀_im hfix
    rwa [hw₀_eq] at hw₀_tend
  -- Recover both `γ k → -(z * v(z))⁻¹ - 1` and `m_bar k → resolventTransform ... z`
  refine ⟨?_, ?_⟩
  · have hv_ne : generalizedCompanionMPStieltjes c H z ≠ 0 := by
      intro h0
      have him := im_generalizedCompanionMPStieltjes_pos hc_pos.le hH hz
      rw [h0, Complex.zero_im] at him
      exact lt_irrefl 0 him
    have hγ_eq (k : ℕ) : γ k = -(z * w k)⁻¹ - 1 := by
      obtain ⟨hγ_im, hzy_im⟩ := gammaParam_positivity (hpsd k) (hZ k) hz
      obtain ⟨h1γ_ne, _, _, _, _⟩ := beta_w_bounds hz hγ_im hzy_im (M := ‖γ k‖) le_rfl
      have hzw : z * w k = -(1 + γ k)⁻¹ := by
        dsimp only [w, β]; field_simp [hz0, h1γ_ne]
      rw [hzw, inv_neg, inv_inv, neg_neg, add_sub_cancel_left]
    change Tendsto γ atTop (𝓝 (-(z * generalizedCompanionMPStieltjes c H z)⁻¹ - 1))
    exact ((((hw_tend.const_mul z).inv₀ (mul_ne_zero hz0 hv_ne)).neg).sub_const 1).congr
      fun k ↦ (hγ_eq k).symm
  · have hm_tilde_tend : Tendsto m_tilde_bar atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
      have hsplit : m_tilde_bar = fun k ↦ (m_tilde_bar k - w k) + w k := funext fun k ↦ by ring
      rw [hsplit]
      simpa only [zero_add] using hm_tilde_sub_w.add hw_tend
    have hcomp_rel : generalizedCompanionMPStieltjes c H z =
        (c : ℂ) * resolventTransform (generalizedMarchenkoPasturMeasure c H) z +
          ((c : ℂ) - 1) / z := by
      rw [← resolventTransform_generalizedCompanionMPMeasure hc_pos.le hH hz]
      exact resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc_pos hH hz
    have hm_bar_eq (k : ℕ) :
        m_bar k = ((p k : ℂ) / (n k : ℂ))⁻¹ *
          (m_tilde_bar k - ((p k : ℂ) / (n k : ℂ) - 1) / z) := by
      have hp0 : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
      have hn0 : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
      dsimp only [m_tilde_bar]
      field_simp [hp0, hn0, hz0]
      ring
    simp_rw [hm_bar_eq]
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hval : (c : ℂ)⁻¹ * (generalizedCompanionMPStieltjes c H z - ((c : ℂ) - 1) / z) =
        resolventTransform (generalizedMarchenkoPasturMeasure c H) z := by
      rw [hcomp_rel]
      field_simp [hc0, hz0]
      ring
    rw [← hval]
    exact (hrat_C.inv₀ hc0).mul
      (hm_tilde_tend.sub ((hrat_C.sub tendsto_const_nhds).div_const z))

/-- **Expected Stieltjes transform convergence** for anisotropic sample covariance matrices over
varying probability spaces `(Ω k, P k)` and fourth-moment bounds `M₄ k` with `M₄ k / n k → 0`:
at every `z ∈ ℂ⁺`,
`𝔼_{P k}[m_k(z)] → resolventTransform (generalizedMarchenkoPasturMeasure c H) z`. -/
theorem tendsto_integral_resolventTransform_anisotropicSampleCovariance_of_varying
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c : ℝ} {M₄ : ℕ → ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : ∀ k, 0 < M₄ k)
    (hM₄_div : Tendsto (fun k ↦ M₄ k / (n k : ℝ)) atTop (𝓝 0))
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H)
    {C : ℝ} (hC : 0 ≤ C) (hAnorm : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖A k‖ ≤ C)
    (hpsd : ∀ k, (A k).PosSemidef)
    (hspec : Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) (P k) (M₄ k))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun k ↦ ∫ ω,
        resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z ∂P k)
      atTop (𝓝 (resolventTransform (generalizedMarchenkoPasturMeasure c H) z)) :=
  (tendsto_integral_weightedTraceOfCols_and_resolventTransform_of_varying
    hS hM₄ hM₄_div hH hC hAnorm hpsd hspec hZ hz).2

/-- **Expected weighted resolvent-trace convergence** for anisotropic sample covariance matrices:
at every `z ∈ ℂ⁺`, `𝔼[n_k⁻¹ tr(A_k (S_k - z I)⁻¹)] → -(z * v_{c,H}(z))⁻¹ - 1`. -/
theorem tendsto_integral_weightedTraceOfCols_anisotropicSampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 < M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H)
    {C : ℝ} (hC : 0 ≤ C) (hAnorm : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖A k‖ ≤ C)
    (hpsd : ∀ k, (A k).PosSemidef)
    (hspec : Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun k ↦ ∫ ω,
        weightedTraceOfCols ((CFC.sqrt (A k)).map Complex.ofReal) ((A k).map Complex.ofReal) z
          (fun j i ↦ Z k ω i j) ∂P)
      atTop (𝓝 (-(z * generalizedCompanionMPStieltjes c H z)⁻¹ - 1)) :=
  (tendsto_integral_weightedTraceOfCols_and_resolventTransform_of_varying
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) (M₄ := fun _ ↦ M₄) hS (fun _ ↦ hM₄)
    (by
      have hinv : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul M₄)
    hH hC hAnorm hpsd hspec hZ hz).1

/-- **Expected Stieltjes transform convergence** for anisotropic sample covariance matrices:
at every `z ∈ ℂ⁺`, `𝔼[m_k(z)] → resolventTransform (generalizedMarchenkoPasturMeasure c H) z`. -/
theorem tendsto_integral_resolventTransform_anisotropicSampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 < M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H)
    {C : ℝ} (hC : 0 ≤ C) (hAnorm : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖A k‖ ≤ C)
    (hpsd : ∀ k, (A k).PosSemidef)
    (hspec : Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun k ↦ ∫ ω,
        resolventTransform ((Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) : Measure ℝ) z ∂P)
      atTop (𝓝 (resolventTransform (generalizedMarchenkoPasturMeasure c H) z)) :=
  tendsto_integral_resolventTransform_anisotropicSampleCovariance_of_varying
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) (M₄ := fun _ ↦ M₄) hS (fun _ ↦ hM₄)
    (by
      have hinv : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul M₄)
    hH hC hAnorm hpsd hspec hZ hz

/-- **Anisotropic Marchenko–Pastur bulk law** (unpacked population hypotheses): almost-sure weak
convergence of the empirical spectral measure of `Matrix.anisotropicSampleCovariance (A k) (Z k ω)`
to `generalizedMarchenkoPasturMeasure c H`. -/
theorem anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H)
    {C : ℝ} (hC : 0 ≤ C) (hAnorm : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖A k‖ ≤ C)
    (hpsd : ∀ k, (A k).PosSemidef)
    (hspec : Tendsto (fun k ↦ (A k).spectralMeasure (hpsd k).isHermitian)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)))
      atTop
      (𝓝 ⟨generalizedMarchenkoPasturMeasure c H,
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          hS.aspectRatio_pos hH).isProbabilityMeasure⟩) := by
  refine ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform fun z hz ↦ ?_
  have hconc := ae_tendsto_resolventTransform_anisotropicSampleCovariance_sub_mean
    hS hsum A hZ hz
  have hmean := tendsto_integral_resolventTransform_anisotropicSampleCovariance
    hS hM₄ hH hC hAnorm hpsd hspec hZ hz
  filter_upwards [hconc] with ω hω
  simpa only [ProbabilityMeasure.coe_mk, sub_add_cancel, zero_add] using hω.add hmean

end SilversteinLimit

end ProbabilityTheory
