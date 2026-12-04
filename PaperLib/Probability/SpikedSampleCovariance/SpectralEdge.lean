module

public import PaperLib.Probability.SpikedSampleCovariance.EdgeStageTwo
public import PaperLib.Probability.SpikedSampleCovariance.SecularLimits

/-!
# Spectral Edge & Assembly of the Generalized BBP Phase Transition

This module completes the proof of the generalized Baik–Ben Arous–Péché (BBP) eigenvalue phase
transition for spiked sample covariance matrices:

1. `ProbabilityTheory.ae_upper_stdTrunc`: combines the Stage-2 uniform edge Stieltjes tail bound
   (`stage2_uniform_stieltjes_tail_bound`) on a spectral grid at height `v_k = (n k)^(-1/12)` with
   the sixth-order difference-kernel zero-eigenvalue elimination lemma
   (`nthEigenvalue_zero_le_of_grid_stieltjes_err`), the operator-norm tail bound
   (`eventually_measure_l2_opNorm_stdTruncMatrix_gt_le`), and Borel–Cantelli to prove almost-sure
   absence of eigenvalues of the standardized truncated bulk companion matrix above any rational
   `q > generalizedMPBulkEdge c H`.
2. `ProbabilityTheory.spiked_sampleCovariance_bbp_phaseTransition_ae_proof`: assembles
   `exists_spiked_decomp_seq`, `ae_upper_stdTrunc`, `ae_upper_of_ae_upper_stdTrunc`,
   `ae_eventually_nthEigenvalue_bulk_lower`, `ae_tendsto_secular_of_ae_upper`, and
   `bbp_phaseTransition_of_deterministic_limits` into the full proof under standard Lean axioms of
   the generalized
   BBP phase transition.
-/

open scoped Matrix ComplexOrder NNReal ENNReal Topology ProbabilityTheory Matrix.Norms.L2Operator
open MeasureTheory Filter Set Complex

namespace ProbabilityTheory

public section

/-- **Almost-sure upper bulk-edge bound for the standardized truncated ensemble**:
for every rational `q > generalizedMPBulkEdge c H`, almost surely the top eigenvalue of
`companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)` is eventually strictly
below `q`. -/
theorem ae_upper_stdTrunc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hB_norm_lim : Tendsto (fun k ↦ ‖B k‖) atTop (𝓝 (upperSupportEdge H)))
    (hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
          (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue 0 < q := by
  intro q hq
  set b : ℝ := generalizedMPBulkEdge c H
  set ε : ℝ := (q : ℝ) - b
  have hε : 0 < ε := sub_pos.mpr hq
  set a₀ : ℝ := b + ε / 4
  set a : ℝ := b + ε / 2
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have ha₀δ : a₀ + δ = a := by dsimp only [a₀, δ, a]; ring
  have ha_lt_q : a < (q : ℝ) := by dsimp only [a, ε]; linarith
  have hb_nn : 0 ≤ b := generalizedMPBulkEdge_nonneg hH hS.aspectRatio_pos.le
  set U : ℝ := upperSupportEdge H + 1
  have hU_pos : 0 < U := by linarith [hH.upperSupportEdge_nonneg]
  set K_ceil : ℕ := Nat.ceil c + 1
  set K : ℝ := max (b + ε + 1) (32 * (K_ceil : ℝ) * U + 1)
  have hK_ge1 : b + ε + 1 ≤ K := le_max_left _ _
  have hK_ge2 : 32 * (K_ceil : ℝ) * U + 1 ≤ K := le_max_right _ _
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha_lt_K : a < K := by dsimp only [a]; linarith
  obtain ⟨C_tail, hC_tail, hev_stage2⟩ :=
    stage2_uniform_stieltjes_tail_bound hS hM₄ hB_psd hH hB_norm_lim hB_spec hX hε
  have hev_op := eventually_measure_l2_opNorm_stdTruncMatrix_gt_le hS hX 2
  have hev_B : ∀ᶠ k in atTop, ‖B k‖ ≤ U :=
    (hB_norm_lim.eventually (Iio_mem_nhds (by dsimp only [U]; linarith))).mono fun _ h ↦ h.le
  have hev_small : ∀ᶠ k in atTop,
      (56 * (Nat.factorial 6 : ℝ) / δ ^ 14) * (n k : ℝ) ^ (-(1 : ℝ) / 6) < 1 / 2 := by
    set C_s : ℝ := 56 * (Nat.factorial 6 : ℝ) / δ ^ 14
    have hpos : C_s * 0 < (1 / 2 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hS.tendsto_sampleSize_atTop
      (show (0 : ℝ) < 1 / 6 by norm_num)).const_mul C_s).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring]; exact hk
  let E : ℕ → Set Ω := fun k ↦
    {ω | (q : ℝ) ≤ (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
      (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue 0}
  set C_tot : ℝ := 2 * (K_ceil : ℝ) + 7 * (K + 1) * C_tail
  have hev_P : ∀ᶠ k in atTop, P (E k) ≤ ENNReal.ofReal (C_tot * ((n k : ℝ) ^ 2)⁻¹) := by
    filter_upwards [hev_stage2, hev_op, hev_B, hev_small] with k hst2_k hop_k hBk_U hsm_k
    rcases hst2_k with ⟨hsupp_k, htail_k⟩
    have hn_posN : 0 < n k := hS.sampleSize_pos k
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_posN
    have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast hn_posN
    have hc_k_nn : 0 ≤ (p k : ℝ) / (n k : ℝ) := by positivity
    have hHk_cnp := isCompactNonnegProbMeasure_spectralMeasure_posSemidef (hB_psd k)
    set v : ℝ := (n k : ℝ) ^ (-(1 : ℝ) / 12)
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hn_pos _
    have hv_le1 : v ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show -(1 : ℝ) / 12 ≤ 0 by norm_num)
    set M_k : ℕ := Nat.ceil ((K - a) / (2 * v))
    have hcover : K ≤ a + 2 * (M_k : ℝ) * v := by
      have hceil : (K - a) / (2 * v) ≤ (M_k : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * v)).mp hceil
      linarith
    have hMk_le : (M_k : ℝ) ≤ (K + 1) * (n k : ℝ) ^ ((1 : ℝ) / 12) := by
      have hlt : (M_k : ℝ) < (K - a) / (2 * v) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hv_inv : v⁻¹ = (n k : ℝ) ^ ((1 : ℝ) / 12) := by
        dsimp only [v]; rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      have hn12 : (1 : ℝ) ≤ (n k : ℝ) ^ ((1 : ℝ) / 12) := Real.one_le_rpow hn1 (by norm_num)
      have hKa : (K - a) / 2 ≤ K := by linarith
      calc (M_k : ℝ) ≤ (K - a) / (2 * v) + 1 := hlt.le
        _ = ((K - a) / 2) * v⁻¹ + 1 := by rw [div_mul_eq_div_div, div_eq_mul_inv]
        _ = ((K - a) / 2) * (n k : ℝ) ^ ((1 : ℝ) / 12) + 1 := by rw [hv_inv]
        _ ≤ K * (n k : ℝ) ^ ((1 : ℝ) / 12) + 1 * (n k : ℝ) ^ ((1 : ℝ) / 12) :=
            add_le_add (mul_le_mul_of_nonneg_right hKa (by positivity)) (by linarith)
        _ = (K + 1) * (n k : ℝ) ^ ((1 : ℝ) / 12) := by ring
    let Zk := stdTruncMatrix X P (p k) (n k)
    let c_k : ℝ := (p k : ℝ) / (n k : ℝ)
    let H_k : Measure ℝ := ((B k).spectralMeasure (hB_psd k).isHermitian : Measure ℝ)
    let u_grid : ℕ → ℝ := fun l ↦ a + (2 * (l : ℝ) + 1) * v
    let v_grid : ℕ → ℝ := fun j ↦ Real.sqrt ((j : ℝ) + 1) * v
    let z_grid : ℕ → ℕ → ℂ := fun l j ↦ (u_grid l : ℂ) + (v_grid j : ℂ) * I
    let E_op : Set Ω :=
      {ω | 32 * (K_ceil : ℝ) < ‖((n k : ℝ)⁻¹) • (Zk ω * (Zk ω)ᵀ)‖}
    let E_st : ℕ → ℕ → Set Ω := fun l j ↦
      {ω | (10000 * (n k : ℝ) * v_grid j)⁻¹ <
        ‖resolventTransform
            ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
              (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ)
            (z_grid l j) -
          generalizedCompanionMPStieltjes c_k H_k (z_grid l j)‖}
    have hsub_bad : E k ⊆ E_op ∪ ⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 7, E_st l j := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
      rcases hnot with ⟨hnot_op, hnot_st⟩
      have hop_le : ‖((n k : ℝ)⁻¹) • (Zk ω * (Zk ω)ᵀ)‖ ≤ 32 * (K_ceil : ℝ) := not_lt.mp hnot_op
      have hcomp_op : ‖Matrix.companionSampleCovariance (B k) (Zk ω)‖ ≤ K := by
        rw [l2_opNorm_companionSampleCovariance_eq_anisotropic (hB_psd k)]
        calc ‖Matrix.anisotropicSampleCovariance (B k) (Zk ω)‖
            ≤ ‖B k‖ * ‖((n k : ℝ)⁻¹) • (Zk ω * (Zk ω)ᵀ)‖ :=
              l2_opNorm_anisotropicSampleCovariance_le_mul (hB_psd k) (Zk ω)
          _ ≤ U * (32 * (K_ceil : ℝ)) :=
              mul_le_mul hBk_U hop_le (norm_nonneg _) hU_pos.le
          _ ≤ K := by linarith
      have herr_all : ∀ l ∈ Finset.range M_k, ∀ j ∈ Finset.range (6 + 1),
          let u := a + (2 * (l : ℝ) + 1) * v
          ‖resolventTransform
              ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
                (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ)
              ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I) -
            resolventTransform (generalizedCompanionMPMeasure c_k H_k)
              ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)‖ ≤
            (10000 * (n k : ℝ) * v)⁻¹ := by
        intro l hl j hj u
        have hst_le : ‖resolventTransform
              ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
                (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ)
              (z_grid l j) -
            generalizedCompanionMPStieltjes c_k H_k (z_grid l j)‖ ≤
            (10000 * (n k : ℝ) * v_grid j)⁻¹ :=
          not_lt.mp (hnot_st l hl j hj)
        have hsq1 : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
          Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have hvj_ge : v ≤ v_grid j := by
          dsimp only [v_grid]; simpa using mul_le_mul_of_nonneg_right hsq1 hv_pos.le
        have hz_im_pos : 0 < (z_grid l j).im := by
          simp only [z_grid, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
          exact lt_of_lt_of_le hv_pos hvj_ge
        have hres_eq : resolventTransform (generalizedCompanionMPMeasure c_k H_k) (z_grid l j) =
            generalizedCompanionMPStieltjes c_k H_k (z_grid l j) :=
          resolventTransform_generalizedCompanionMPMeasure hc_k_nn hHk_cnp hz_im_pos
        change ‖resolventTransform _ (z_grid l j) -
          resolventTransform (generalizedCompanionMPMeasure c_k H_k) (z_grid l j)‖ ≤ _
        rw [hres_eq]
        refine hst_le.trans (inv_anti₀ (by positivity) ?_)
        exact mul_le_mul_of_nonneg_left hvj_ge (by positivity)
      have hsmall_k : ((6 + 1 : ℝ) * (6 + 2 : ℝ)) * (n k : ℝ) * v *
          ((2 : ℝ) ^ 6 * (10000 * (n k : ℝ) * v)⁻¹ +
            (Nat.factorial 6 : ℝ) * v ^ (2 * 6 + 1) / δ ^ (2 * 6 + 2)) < 1 := by
        have hv14 : (n k : ℝ) * v ^ 14 = (n k : ℝ) ^ (-(1 : ℝ) / 6) := by
          dsimp only [v]
          rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 12)) 14, ← Real.rpow_mul hn_pos.le]
          calc (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 12 * (14 : ℕ))
              = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 12 * (14 : ℕ)) := by
                  rw [Real.rpow_one]
            _ = (n k : ℝ) ^ (-(1 : ℝ) / 6) := by
                rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        have hexpand : ((6 + 1 : ℝ) * (6 + 2 : ℝ)) * (n k : ℝ) * v *
            ((2 : ℝ) ^ 6 * (10000 * (n k : ℝ) * v)⁻¹ +
              (Nat.factorial 6 : ℝ) * v ^ (2 * 6 + 1) / δ ^ (2 * 6 + 2)) =
            3584 / 10000 + (56 * (Nat.factorial 6 : ℝ) / δ ^ 14) * ((n k : ℝ) * v ^ 14) := by
          rw [show (2 * 6 + 1 : ℕ) = 13 by norm_num, show (2 * 6 + 2 : ℕ) = 14 by norm_num]
          field_simp [hn_pos.ne', hv_pos.ne', hδ.ne']; ring
        rw [hexpand, hv14]
        linarith [hsm_k]
      have hsupp_ae : ∀ᵐ s ∂generalizedCompanionMPMeasure c_k H_k, s ≤ a₀ :=
        ae_le_of_support_subset_Icc hsupp_k
      have := isProbabilityMeasure_generalizedCompanionMPMeasure hc_k_nn hHk_cnp
      have hle_a := nthEigenvalue_zero_le_of_grid_stieltjes_err
        (Matrix.posSemidef_companionSampleCovariance (hB_psd k) (Zk ω)) hcomp_op 6 M_k
        hsupp_ae hδ hv_pos ha₀δ.le hcover herr_all hsmall_k
      have hge_q : (q : ℝ) ≤ (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
          (Zk ω)).nthEigenvalue 0 := hω
      linarith
    have hP_st (l : ℕ) (hl : l ∈ Finset.range M_k) (j : ℕ) (hj : j ∈ Finset.range 7) :
        P (E_st l j) ≤ ENNReal.ofReal (C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3)) := by
      have hu_mem : u_grid l ∈ Icc (b + ε / 2) (K + 1) := by
        refine ⟨?_, ?_⟩
        · dsimp only [u_grid, a]
          have : 0 ≤ (2 * (l : ℝ) + 1) * v := by positivity
          linarith
        · have hl_lt : (l : ℝ) < (K - a) / (2 * v) := Nat.lt_ceil.mp (Finset.mem_range.mp hl)
          have h2lv : 2 * (l : ℝ) * v < K - a := by
            have := (lt_div_iff₀ (by positivity : 0 < 2 * v)).mp hl_lt
            linarith
          dsimp only [u_grid]; linarith [hv_le1]
      have hv_mem : v_grid j ∈ Icc ((n k : ℝ) ^ (-(1 : ℝ) / 12))
          (Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12)) := by
        refine ⟨?_, ?_⟩
        · have hsq1 : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
            Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
          dsimp only [v_grid, v]; simpa using mul_le_mul_of_nonneg_right hsq1 hv_pos.le
        · have hj7 : (j : ℝ) + 1 ≤ 7 := by
            have : j + 1 ≤ 7 := Finset.mem_range.mp hj
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hj7) hv_pos.le
      exact htail_k (u_grid l) hu_mem (v_grid j) hv_mem
    have hP_union :
        P (⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 7, E_st l j) ≤
          ENNReal.ofReal (7 * (K + 1) * C_tail * ((n k : ℝ) ^ 2)⁻¹) := by
      set p_one : ℝ := C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3)
      calc P (⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 7, E_st l j)
          ≤ ∑ l ∈ Finset.range M_k, P (⋃ j ∈ Finset.range 7, E_st l j) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ l ∈ Finset.range M_k, ∑ j ∈ Finset.range 7, P (E_st l j) :=
            Finset.sum_le_sum fun l _ ↦ measure_biUnion_finset_le _ _
        _ ≤ ∑ _l ∈ Finset.range M_k, ∑ _j ∈ Finset.range 7, ENNReal.ofReal p_one :=
            Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun j hj ↦ hP_st l hl j hj
        _ = ENNReal.ofReal ((M_k : ℝ) * (7 * p_one)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
            rw [← ENNReal.ofReal_natCast M_k, ← ENNReal.ofReal_ofNat 7,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg M_k)]
        _ ≤ ENNReal.ofReal (7 * (K + 1) * C_tail * ((n k : ℝ) ^ 2)⁻¹) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hp_nn : 0 ≤ 7 * p_one := by positivity
            calc (M_k : ℝ) * (7 * p_one)
                ≤ ((K + 1) * (n k : ℝ) ^ ((1 : ℝ) / 12)) * (7 * p_one) :=
                  mul_le_mul_of_nonneg_right hMk_le hp_nn
              _ = (7 * (K + 1) * C_tail) *
                    ((n k : ℝ) ^ ((1 : ℝ) / 12) * (n k : ℝ) ^ (-(8 : ℝ) / 3)) := by
                  dsimp only [p_one]; ring
              _ = (7 * (K + 1) * C_tail) * (n k : ℝ) ^ (-(31 : ℝ) / 12) := by
                  rw [← Real.rpow_add hn_pos]; congr 2; norm_num
              _ ≤ (7 * (K + 1) * C_tail) * (n k : ℝ) ^ (-(2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity)
              _ = 7 * (K + 1) * C_tail * ((n k : ℝ) ^ 2)⁻¹ := by
                  rw [Real.rpow_neg hn_pos.le, Real.rpow_two]
    calc P (E k)
        ≤ P (E_op ∪ ⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 7, E_st l j) :=
          measure_mono hsub_bad
      _ ≤ P E_op + P (⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 7, E_st l j) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * (K_ceil : ℝ) * ((n k : ℝ) ^ 2)⁻¹) +
            ENNReal.ofReal (7 * (K + 1) * C_tail * ((n k : ℝ) ^ 2)⁻¹) :=
          add_le_add hop_k hP_union
      _ = ENNReal.ofReal (C_tot * ((n k : ℝ) ^ 2)⁻¹) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [C_tot]; ring
  have htsum : (∑' k, P (E k)) ≠ ⊤ :=
    tsum_ennreal_ne_top_of_eventually_le_ofReal (fun k ↦ measure_ne_top P (E k))
      (fun k ↦ by positivity)
      ((summable_inv_sq_of_strictMono hS.sampleSize_pos hn_mono).mul_left C_tot) hev_P
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  exact hω.mono fun k hk ↦ not_le.mp hk

/-- **Pure-proof under standard Lean axioms of the generalized BBP phase transition** (unpacked
population hypotheses,
wired directly into `spiked_sampleCovariance_bbp_phaseTransition_ae` in
`AsymptoticLimits.lean`). -/
theorem spiked_sampleCovariance_bbp_phaseTransition_ae_proof
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {r : ℕ} {α : Fin r → ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) (hα_anti : Antitone α)
    (hα_gt : ∀ i : Fin r, upperSupportEdge H < α i)
    (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_spec : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    (hA_top : ∀ᶠ k : ℕ in atTop,
      r < p k ∧ ∀ i : Fin r, (hA_psd k).isHermitian.nthEigenvalue i.val = α i)
    (hA_bulk : Tendsto (fun k ↦ (hA_psd k).isHermitian.nthEigenvalue r)
      atTop (𝓝 (upperSupportEdge H)))
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    (∀ i : Fin r, silversteinSpikeThreshold c H < α i →
      ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
        atTop (𝓝 (silversteinPsi c H (α i)))) ∧
    (∀ i : Fin r, α i ≤ silversteinSpikeThreshold c H →
      ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
        atTop (𝓝 (generalizedMPBulkEdge c H))) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r)
      atTop (𝓝 (generalizedMPBulkEdge c H))) := by
  have : ∀ k, Nonempty (Fin (n k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hS.sampleSize_pos k)
  have hα_pos : ∀ i : Fin r, 0 < α i := fun i ↦
    lt_of_le_of_lt hH.upperSupportEdge_nonneg (hα_gt i)
  obtain ⟨U₁, B, hB_psd, hU₁_ortho, _, hTU₁, hdecomp, _, hB_norm_lim, hB_spec⟩ :=
    exists_spiked_decomp_seq hS.tendsto_featureDim_atTop hH hA_psd hA_spec hA_top hA_bulk
  set U : ℝ := upperSupportEdge H + 1
  have hU_nn : 0 ≤ U := by linarith [hH.upperSupportEdge_nonneg]
  have hB_norm : ∀ᶠ k in atTop, ‖B k‖ ≤ U :=
    (hB_norm_lim.eventually (Iio_mem_nhds (lt_add_one (upperSupportEdge H)))).mono fun _ h ↦ h.le
  have hupper_tr := ae_upper_stdTrunc hS hn_mono hM₄ hB_psd hH hB_norm_lim hB_spec hX
  have hupper_raw :=
    ae_upper_of_ae_upper_stdTrunc hS hn_mono hM₄ hB_psd hU_nn hB_norm hX hupper_tr
  have hae_upper : ∀ᵐ ω ∂P, ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      ∀ᶠ k in atTop,
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue 0 < q :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : generalizedMPBulkEdge c H < (q : ℝ)
      · filter_upwards [hupper_raw q hq] with ω hω _; exact hω
      · exact ae_of_all _ fun _ h ↦ absurd h hq
  have hae_lower := ae_eventually_nthEigenvalue_bulk_lower hS hn_mono hM₄ hA_psd hα_pos
    hB_psd hdecomp hH hU_nn hB_norm hB_spec hX
  have hae_sec := ae_tendsto_secular_of_ae_upper hS hn_mono hM₄ hB_psd hH hU_nn hB_norm hB_spec
    hU₁_ortho hTU₁ hX hupper_tr
  have hall : ∀ᵐ ω ∂P,
      (∀ i : Fin r, silversteinSpikeThreshold c H < α i →
        Tendsto
          (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
            (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
          atTop (𝓝 (silversteinPsi c H (α i)))) ∧
      (∀ i : Fin r, α i ≤ silversteinSpikeThreshold c H →
        Tendsto
          (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
            (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue i.val)
          atTop (𝓝 (generalizedMPBulkEdge c H))) ∧
      Tendsto
        (fun k ↦ (Matrix.isHermitian_anisotropicSampleCovariance (A k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r)
        atTop (𝓝 (generalizedMPBulkEdge c H)) := by
    filter_upwards [hae_upper, hae_lower, hae_sec] with ω hup hlo hsec
    exact bbp_phaseTransition_of_deterministic_limits hS.tendsto_sampleSize_atTop
      hS.aspectRatio_pos hH hα_anti hα_pos hA_psd hB_psd hdecomp hup hlo hsec
  exact ⟨fun i hi ↦ hall.mono fun _ h ↦ h.1 i hi,
    fun i hi ↦ hall.mono fun _ h ↦ h.2.1 i hi,
    hall.mono fun _ h ↦ h.2.2⟩

end

end ProbabilityTheory
