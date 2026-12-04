module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeWindow
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeExpansion
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpectralTestStatistic
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.HelfferSjostrand
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeCorrection
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedTruncation
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedNormBound
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinLaw
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinStability
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinApprox
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.ResolventVariance

/-!
# Uniform-in-Population Bulk Edge Exclusion and Lifted LSD

This module combines the finite-BCF edge-window regularity (`EdgeWindow`), the quantitative
Bai–Silverstein edge expansion (`EdgeExpansion`), the Helffer–Sjöstrand linear spectral test
statistic (`SpectralTestStatistic`, `HelfferSjostrand`), and Bai–Yin truncation (`SpikedTruncation`)
to establish:

* `ProbabilityTheory.exists_bcf_nhds_anisotropicSampleCovariance_norm_le_bounded`: uniform-in-`A`
  spectral exclusion above `silversteinPsi c₀ H₀ x_a` for `4 n^{1/3}`-bounded standardized arrays.
* `ProbabilityTheory.exists_bcf_nhds_anisotropicSampleCovariance_norm_le`: uniform-in-`A` operator
  norm upper bound for unbounded standardized fourth-moment arrays with uniform fourth-moment
  integrability.
* `ProbabilityTheory.exists_bcf_nhds_detBeta_and_companionStieltjes_sub_lt` and
  `ProbabilityTheory.exists_bcf_nhds_resolventTransform_sub_le`: uniform-in-`A` fixed-`z ∈ ℂ⁺`
  convergence of `detBeta`, `𝔼[companionStieltjes]`, and the empirical resolvent transform.
* `ProbabilityTheory.hasLimitingSpectralDistributionInProb_anisotropic_of_indepFun`: proved under
  standard Lean axioms, lifted LSD for independent random PSD products with tight operator norm.
* `ProbabilityTheory.tendsto_measure_nthEigenvalue_le_sub_of_lsd`: fixed-index lower bound
  `P {λ_j(A_k) ≤ b - ε} → 0` from LSD with upper support edge `b`.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology ProbabilityTheory ENNReal
  BoundedContinuousFunction
open MeasureTheory Filter Set Complex Matrix

namespace ProbabilityTheory

public section

section UniformTruncTransfer

/-- **Deterministic truncation perturbation bound**: if `A` is PSD with `‖A‖ ≤ C_A`,
`‖sampleCovariance W‖ ≤ 32 (2 + c)`, and `‖(√n)⁻¹ • (Z - W)‖ < min 1 (ε / (2 (C_A + 1) K₀))`
where `K₀ = 2 √(32 (2 + c)) + 1`, then
`‖anisotropicSampleCovariance A Z - anisotropicSampleCovariance A W‖ < ε`. -/
theorem l2_opNorm_anisotropicSampleCovariance_sub_lt_of_bounds
    {p n : ℕ} (hn : 0 < n) {c C_A ε : ℝ} (hc : 0 < c) (hCA : 0 ≤ C_A) (hε : 0 < ε)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hA_norm : ‖A‖ ≤ C_A)
    {Z W : Matrix (Fin p) (Fin n) ℝ}
    (hW_le : ‖Matrix.sampleCovariance W‖ ≤ 32 * (2 + c))
    (hD_lt : ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ <
      min 1 (ε / (2 * (C_A + 1) * (2 * √(32 * (2 + c)) + 1)))) :
    ‖Matrix.anisotropicSampleCovariance A Z - Matrix.anisotropicSampleCovariance A W‖ < ε := by
  set K₀ : ℝ := 2 * √(32 * (2 + c)) + 1
  have hK₀ : 0 < K₀ := by positivity
  have hY_sq : ‖((Real.sqrt n : ℝ)⁻¹ • W)‖ ^ 2 = ‖Matrix.sampleCovariance W‖ :=
    Matrix.l2_opNorm_inv_sqrt_smul_sq hn W
  have hY_le : ‖((Real.sqrt n : ℝ)⁻¹ • W)‖ ≤ √(32 * (2 + c)) :=
    Real.le_sqrt_of_sq_le (hY_sq.le.trans hW_le)
  have hD_le1 : ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ ≤ 1 :=
    (hD_lt.trans_le (min_le_left _ _)).le
  have hD_lt_div : ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ < ε / (2 * (C_A + 1) * K₀) :=
    hD_lt.trans_le (min_le_right _ _)
  have hsub := Matrix.l2_opNorm_anisoSampleCov_sub_le hn hA Z W
  have hsum_le : 2 * ‖((Real.sqrt n : ℝ)⁻¹ • W)‖ + ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ ≤ K₀ := by
    dsimp only [K₀]; linarith
  have hstep1 : ‖A‖ * ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ *
      (2 * ‖((Real.sqrt n : ℝ)⁻¹ • W)‖ + ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖) ≤
      (C_A + 1) * ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ * K₀ := by
    have h1 : ‖A‖ ≤ C_A + 1 := by linarith
    have h2 : 0 ≤ ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ := norm_nonneg _
    have h3 : 0 ≤ 2 * ‖((Real.sqrt n : ℝ)⁻¹ • W)‖ + ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ := by
      positivity
    calc ‖A‖ * ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ *
          (2 * ‖((Real.sqrt n : ℝ)⁻¹ • W)‖ + ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖)
        ≤ (C_A + 1) * ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ *
            (2 * ‖((Real.sqrt n : ℝ)⁻¹ • W)‖ + ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖) := by gcongr
      _ ≤ (C_A + 1) * ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ * K₀ := by gcongr
  have hstep2 : (C_A + 1) * ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ * K₀ < ε / 2 := by
    have hpos : 0 < (C_A + 1) * K₀ := by positivity
    calc (C_A + 1) * ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ * K₀
        = ((C_A + 1) * K₀) * ‖((Real.sqrt n : ℝ)⁻¹ • (Z - W))‖ := by ring
      _ < ((C_A + 1) * K₀) * (ε / (2 * (C_A + 1) * K₀)) :=
          mul_lt_mul_of_pos_left hD_lt_div hpos
      _ = ε / 2 := by field_simp [hpos.ne']
  exact hsub.trans_lt (hstep1.trans_lt (hstep2.trans (half_lt_self hε)))

/-- **Uniform-in-`A` truncation bad-set bound**: for any PSD `A` with `‖A‖ ≤ C_A`, the probability
that `‖anisotropicSampleCovariance A (Z ω) - anisotropicSampleCovariance A (W ω)‖ ≥ ε` is bounded
by an `A`-independent sum of the bounded-array norm tail and the truncation residual tail. -/
theorem measure_anisotropicSampleCovariance_sub_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} (hn : 0 < n) {c C_A ε : ℝ} (hc : 0 < c) (hCA : 0 ≤ C_A) (hε : 0 < ε)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hA_norm : ‖A‖ ≤ C_A)
    (Z W : Ω → Matrix (Fin p) (Fin n) ℝ) :
    P {ω | ε ≤ ‖Matrix.anisotropicSampleCovariance A (Z ω) -
        Matrix.anisotropicSampleCovariance A (W ω)‖} ≤
      P {ω | 32 * (2 + c) < ‖Matrix.sampleCovariance (W ω)‖} +
      P {ω | min 1 (ε / (2 * (C_A + 1) * (2 * √(32 * (2 + c)) + 1))) ≤
        ‖((Real.sqrt n : ℝ)⁻¹ • (Z ω - W ω))‖} := by
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot hω
  have hlt := l2_opNorm_anisotropicSampleCovariance_sub_lt_of_bounds
    hn hc hCA hε hA hA_norm hnot.1 hnot.2
  linarith

end UniformTruncTransfer

section BoundedAndUnboundedEdgeExclusion

private lemma abs_kappaBar_le_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄) (a : Fin p) :
    |(n : ℝ)⁻¹ * ∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)| ≤ M₄ + 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ j : Fin n, |(∫ ω, W ω a j ^ 4 ∂P) - 3| ≤ M₄ + 3 := fun j ↦ by
    have hnn : 0 ≤ ∫ ω, W ω a j ^ 4 ∂P := integral_nonneg fun ω ↦ by positivity
    have hle : ∫ ω, W ω a j ^ 4 ∂P ≤ M₄ := hW.1.integral_pow_four_entry_le a j
    rw [abs_le]; constructor <;> linarith
  calc |(n : ℝ)⁻¹ * ∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)|
      = (n : ℝ)⁻¹ * |∑ j : Fin n, ((∫ ω, W ω a j ^ 4 ∂P) - 3)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, |(∫ ω, W ω a j ^ 4 ∂P) - 3| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (M₄ + 3) := by
        gcongr with j; exact hterm j
    _ = M₄ + 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private lemma tendsto_nat_rpow_neg_zero {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k ↦ (n k : ℝ) ^ (-r)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hr).comp (tendsto_natCast_atTop_atTop.comp hn)

/-- **Uniform-in-`A` bounded-array bulk edge exclusion**: for a Marchenko–Pastur schedule
`(p, n, c₀)`, a compactly supported nonnegative probability measure `H₀` with
`upperSupportEdge H₀ ≤ u`, any `x_a > max u (silversteinSpikeThreshold c₀ H₀)`, and any
eventually `4 (n k)^(1/3)`-bounded standardized array sequence `W k`, there exists a finite-BCF
neighborhood `(Φ, ε_Φ)` of `H₀` and `δ k → 0` such that uniformly over all PSD `A` with
`‖A‖ ≤ u` in that BCF neighborhood,
`P {∃ i, silversteinPsi c₀ H₀ x_a + ε ≤ λ_i(M(A, W k)) ≤ b_top} ≤ δ k`. -/
theorem exists_bcf_nhds_anisotropicSampleCovariance_norm_le_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c₀ M₄ u x_a ε b_top : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c₀)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hu : upperSupportEdge H₀ ≤ u)
    (hx_a : max u (silversteinSpikeThreshold c₀ H₀) < x_a)
    (hε : 0 < ε) (hb_top : silversteinPsi c₀ H₀ x_a + ε ≤ b_top)
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hW : ∀ᶠ k in atTop,
      IsBoundedStandardizedArray (W k) P (4 * (n k : ℝ) ^ ((1 : ℝ) / 3)) M₄) :
    ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_Φ : ℝ) (δ : ℕ → ℝ≥0∞),
      0 < ε_Φ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop,
        ∀ {A : Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : A.PosSemidef),
          ‖A‖ ≤ u →
          (∀ f ∈ Φ, |∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
          P {ω | ∃ i : Fin (p k),
              silversteinPsi c₀ H₀ x_a + ε ≤
                (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ∧
              (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ≤
                b_top} ≤ δ k := by
  have hc₀_pos : 0 < c₀ := hS.aspectRatio_pos
  have hu_nn : 0 ≤ u := hH₀.upperSupportEdge_nonneg.trans hu
  have hx_a_st : silversteinSpikeThreshold c₀ H₀ < x_a := (le_max_right _ _).trans_lt hx_a
  set a₀ : ℝ := silversteinPsi c₀ H₀ x_a
  have ha₀_pos : 0 < a₀ := silversteinPsi_pos_of_gt_spikeThreshold hH₀ hc₀_pos.le hx_a_st
  set b₀ : ℝ := b_top + 1
  have hab : a₀ ≤ b₀ := by dsimp only [b₀]; linarith
  have hM4_nn : 0 ≤ M₄ := by
    obtain ⟨k₀, hk₀⟩ := hW.exists
    exact (integral_nonneg fun ω ↦ by positivity).trans
      (hk₀.1.integral_pow_four_entry_le ⟨0, hS.featureDim_pos k₀⟩ ⟨0, hS.sampleSize_pos k₀⟩)
  obtain ⟨η₀, δ₀, c₁, M₀, U, Φ, ε_c, ε_Φ, hη₀, hδ₀, hc₁, hM₀, hεc, hεΦ, hU_open,
      hrect, hU_re, hwin⟩ :=
    exists_edge_window_bcf_bounds hc₀_pos hH₀ hu hx_a hab
  obtain ⟨f, χ, hf_sm, hf_nn, hf_le1, hf_one, hf_supp,
      hχ_sm, _hχ_nn, _hχ_le1, hχ_one, hχ_supp⟩ :=
    exists_smooth_plateau_cutoff (A := a₀) (a := a₀ + ε) (b := b_top) (B := b₀) (η₀ := η₀)
      (by linarith) hb_top (by dsimp only [b₀]; linarith) hη₀
  have hχη₀ : χ η₀ = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hχ_supp h).2.ne rfl
  obtain ⟨C₁, C₂, hC₁, hC₂, hdbar_small, hdbar_all⟩ :=
    norm_dbarAlmostAnalyticExt_le hab hη₀ hf_sm hχ_sm hχ_one 109
  set cMax : ℝ := c₀ + ε_c
  have hcMax_nn : 0 ≤ cMax := by dsimp only [cMax]; linarith
  set K4 : ℝ := M₄ + 3
  have hK4_nn : 0 ≤ K4 := by dsimp only [K4]; linarith
  set Zmax : ℝ := b₀ + η₀ + 1
  set Bmax : ℝ := Zmax * M₀
  set ρ : ℝ := (a₀ / 2) * δ₀
  set Dmax : ℝ := ρ⁻¹
  set E0max : ℝ := Bmax ^ 2 * (c₁⁻¹ * (cMax * u ^ 2 * Dmax ^ 3)) +
    Bmax ^ 3 * (cMax * u * Dmax ^ 2) * (c₁⁻¹ * (cMax * u ^ 2 * Dmax ^ 2)) +
    Bmax ^ 2 * (cMax * K4 * (u * Dmax) * (u * Dmax ^ 2)) +
    Bmax ^ 3 * (cMax * u * Dmax ^ 2) * (cMax * K4 * (u * Dmax) ^ 2)
  set E1max : ℝ := Bmax ^ 2 * (c₁⁻¹ * (cMax * u ^ 3 * Dmax ^ 3)) +
    Bmax ^ 3 * (cMax * u ^ 2 * Dmax ^ 2) * (c₁⁻¹ * (cMax * u ^ 2 * Dmax ^ 2)) +
    Bmax ^ 2 * (cMax * K4 * (u * Dmax) * (u ^ 2 * Dmax ^ 2)) +
    Bmax ^ 3 * (cMax * u ^ 2 * Dmax ^ 2) * (cMax * K4 * (u * Dmax) ^ 2)
  set M_g : ℝ := E0max + Bmax ^ 2 * c₁⁻¹ * (cMax * u * Dmax ^ 2) * E1max
  obtain ⟨C_exp, hC_exp_nn, hexp⟩ :=
    exists_edge_expansion_bound ha₀_pos hab hη₀ hu_nn hcMax_nn hM4_nn (by norm_num : (0 : ℝ) ≤ 4)
      hδ₀ hc₁ hM₀
  let η_n : ℕ → ℝ := fun k ↦ (n k : ℝ) ^ (-(1 : ℝ) / 108)
  let E_hi : ℕ → ℝ := fun k ↦ C_exp * (n k : ℝ) ^ (-(1 : ℝ) / 3) * (η_n k)⁻¹ ^ 35
  let B_hs : ℕ → ℝ := fun k ↦
    Real.pi⁻¹ * (b₀ - a₀) *
      (C₁ * ((p k : ℝ) * (η_n k) ^ 109 +
          ((p k : ℝ) + (n k : ℝ)) * a₀⁻¹ * (η_n k) ^ 110 +
          ((n k : ℝ) * M₀ + M_g) * (η_n k) ^ 110) +
        C₂ * η₀ * E_hi k)
  have hη_n_lim : Tendsto η_n atTop (𝓝 0) := by
    simpa [η_n, neg_div] using
      tendsto_nat_rpow_neg_zero hS.tendsto_sampleSize_atTop (by norm_num : (0 : ℝ) < 1 / 108)
  have hE_hi_lim : Tendsto E_hi atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ C_exp * (n k : ℝ) ^ (-(1 : ℝ) / 108)) atTop (𝓝 0) := by
      simpa [neg_div] using
        (tendsto_nat_rpow_neg_zero hS.tendsto_sampleSize_atTop
          (by norm_num : (0 : ℝ) < 1 / 108)).const_mul C_exp
    refine h0.congr fun k ↦ ?_
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
    dsimp only [E_hi, η_n]
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      mul_assoc, ← Real.rpow_add hn_pos]
    congr 2; norm_num
  have hB_hs_lim : Tendsto B_hs atTop (𝓝 0) := by
    have hr1 : Tendsto (fun k ↦ (n k : ℝ) ^ (-(1 : ℝ) / 108)) atTop (𝓝 0) := by
      simpa [neg_div] using
        tendsto_nat_rpow_neg_zero hS.tendsto_sampleSize_atTop (by norm_num : (0 : ℝ) < 1 / 108)
    have hr2 : Tendsto (fun k ↦ (n k : ℝ) ^ (-(2 : ℝ) / 108)) atTop (𝓝 0) := by
      simpa [neg_div] using
        tendsto_nat_rpow_neg_zero hS.tendsto_sampleSize_atTop (by norm_num : (0 : ℝ) < 2 / 108)
    have hr3 : Tendsto (fun k ↦ (n k : ℝ) ^ (-(110 : ℝ) / 108)) atTop (𝓝 0) := by
      simpa [neg_div] using
        tendsto_nat_rpow_neg_zero hS.tendsto_sampleSize_atTop (by norm_num : (0 : ℝ) < 110 / 108)
    have ht1 : Tendsto (fun k ↦ (p k : ℝ) * (η_n k) ^ 109) atTop (𝓝 0) := by
      have h := hS.tendsto_aspectRatio.mul hr1
      rw [mul_zero] at h
      refine h.congr fun k ↦ ?_
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      dsimp only [η_n]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have heq : (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (109 : ℕ)) =
          (n k : ℝ) ^ (-(1 : ℝ) / 108) := by
        calc (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (109 : ℕ))
            = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (109 : ℕ)) := by
              rw [Real.rpow_one]
          _ = (n k : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 108 * (109 : ℕ)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n k : ℝ) ^ (-(1 : ℝ) / 108) := by congr 1; norm_num
      calc ((p k : ℝ) / (n k : ℝ)) * (n k : ℝ) ^ (-(1 : ℝ) / 108)
          = ((p k : ℝ) / (n k : ℝ)) *
              ((n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (109 : ℕ))) := by rw [heq]
        _ = (p k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (109 : ℕ)) := by
            field_simp [hn_pos.ne']
    have ht2 : Tendsto (fun k ↦ ((p k : ℝ) + (n k : ℝ)) * a₀⁻¹ * (η_n k) ^ 110) atTop (𝓝 0) := by
      have h := (((hS.tendsto_aspectRatio.add (tendsto_const_nhds (x := (1 : ℝ)))).mul_const
        a₀⁻¹).mul hr2)
      rw [mul_zero] at h
      refine h.congr fun k ↦ ?_
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      dsimp only [η_n]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have heq : (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ)) =
          (n k : ℝ) ^ (-(2 : ℝ) / 108) := by
        calc (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ))
            = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ)) := by
              rw [Real.rpow_one]
          _ = (n k : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 108 * (110 : ℕ)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n k : ℝ) ^ (-(2 : ℝ) / 108) := by congr 1; norm_num
      calc ((p k : ℝ) / (n k : ℝ) + 1) * a₀⁻¹ * (n k : ℝ) ^ (-(2 : ℝ) / 108)
          = ((p k : ℝ) / (n k : ℝ) + 1) * a₀⁻¹ *
              ((n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ))) := by rw [heq]
        _ = ((p k : ℝ) + (n k : ℝ)) * a₀⁻¹ * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ)) := by
            field_simp [hn_pos.ne']
    have ht3 : Tendsto (fun k ↦ ((n k : ℝ) * M₀ + M_g) * (η_n k) ^ 110) atTop (𝓝 0) := by
      have h := (hr2.const_mul M₀).add (hr3.const_mul M_g)
      rw [mul_zero, mul_zero, add_zero] at h
      refine h.congr fun k ↦ ?_
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      dsimp only [η_n]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have heq1 : (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ)) =
          (n k : ℝ) ^ (-(2 : ℝ) / 108) := by
        calc (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ))
            = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ)) := by
              rw [Real.rpow_one]
          _ = (n k : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 108 * (110 : ℕ)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n k : ℝ) ^ (-(2 : ℝ) / 108) := by congr 1; norm_num
      have heq2 : (-(1 : ℝ) / 108 * (110 : ℕ)) = -(110 : ℝ) / 108 := by norm_num
      calc M₀ * (n k : ℝ) ^ (-(2 : ℝ) / 108) + M_g * (n k : ℝ) ^ (-(110 : ℝ) / 108)
          = M₀ * ((n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ))) +
              M_g * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ)) := by rw [heq1, heq2]
        _ = ((n k : ℝ) * M₀ + M_g) * (n k : ℝ) ^ (-(1 : ℝ) / 108 * (110 : ℕ)) := by ring
    have hall : Tendsto B_hs atTop
        (𝓝 (Real.pi⁻¹ * (b₀ - a₀) * (C₁ * (0 + 0 + 0) + C₂ * η₀ * 0))) :=
      ((((ht1.add ht2).add ht3).const_mul C₁).add (hE_hi_lim.const_mul (C₂ * η₀))).const_mul _
    simpa [B_hs] using hall
  let δ : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (B_hs k)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB_hs_lim
  refine ⟨Φ, ε_Φ, δ, hεΦ, hδ_lim, ?_⟩
  have hck_close : ∀ᶠ k in atTop, |(p k : ℝ) / (n k : ℝ) - c₀| < ε_c := by
    filter_upwards [Metric.tendsto_nhds.mp hS.tendsto_aspectRatio ε_c hεc] with k hk
    simpa [Real.dist_eq] using hk
  have hη_small : ∀ᶠ k in atTop, η_n k ≤ η₀ / 2 := by
    filter_upwards [hη_n_lim.eventually (gt_mem_nhds (half_pos hη₀))] with k hk
    exact hk.le
  filter_upwards [hW, hck_close, hη_small] with k hWk hck hη_le
  intro A hA hAu hAΦ
  have hn_pos_nat : 0 < n k := hS.sampleSize_pos k
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hη_pos : 0 < η_n k := Real.rpow_pos_of_pos hn_pos _
  have hck_nn : 0 ≤ (p k : ℝ) / (n k : ℝ) := by positivity
  have hck_le : (p k : ℝ) / (n k : ℝ) ≤ cMax := by
    have := (abs_lt.mp hck).2; dsimp only [cMax]; linarith
  have hH_A : IsCompactNonnegProbMeasure (A.spectralMeasure hA.isHermitian : Measure ℝ) :=
    isCompactNonnegProbMeasure_spectralMeasure hA
  have hH_A_edge : upperSupportEdge (A.spectralMeasure hA.isHermitian : Measure ℝ) ≤ u :=
    (upperSupportEdge_spectralMeasure_le_l2_opNorm hA).trans hAu
  obtain ⟨hm_hol, hm_real, hm_bd, hden, hJ_bd⟩ :=
    hwin hck_nn hH_A hH_A_edge hck hAΦ
  let κBar : Fin (p k) → ℝ := fun a ↦
    (n k : ℝ)⁻¹ * ∑ j : Fin (n k), ((∫ ω, W k ω a j ^ 4 ∂P) - 3)
  have hκ : ∀ a : Fin (p k), |κBar a| ≤ K4 := fun a ↦
    abs_kappaBar_le_of_bounded hn_pos_nat hWk a
  obtain ⟨hMg_nn, hg_hol, hg_real, hg_bd⟩ :=
    edgeCorrection_regularity_and_bound hn_pos_nat hA ha₀_pos hab hu_nn hcMax_nn hK4_nn
      hδ₀ hc₁ hM₀ hη₀ hAu hck_le hκ hm_hol hm_real hU_re hm_bd hden hJ_bd
  have hE_hi_nn : 0 ≤ E_hi k := by dsimp only [E_hi]; positivity
  have hE_bd : ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc (η_n k) η₀,
      ‖(n k : ℂ) * ((∫ v, companionStieltjes A (W k v) ((x : ℂ) + (y : ℂ) * I) ∂P) -
          companionStieltjesExt ((p k : ℝ) / (n k : ℝ))
            (A.spectralMeasure hA.isHermitian : Measure ℝ) ((x : ℂ) + (y : ℂ) * I)) -
        edgeCorrection (n k) hA κBar
          (companionStieltjesExt ((p k : ℝ) / (n k : ℝ))
            (A.spectralMeasure hA.isHermitian : Measure ℝ) ((x : ℂ) + (y : ℂ) * I))
          ((x : ℂ) + (y : ℂ) * I)‖ ≤ E_hi k := fun x hx y hy ↦ by
    set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hy_pos : 0 < y := hη_pos.trans_le hy.1
    have hz_im : 0 < z.im := by simp [z, hy_pos]
    have hz_U : z ∈ U := hrect x hx y ⟨hy_pos.le, hy.2⟩
    have hz_re : a₀ / 2 ≤ z.re := (hU_re z hz_U).1
    have hz_hi : ‖z‖ ≤ b₀ + η₀ + 1 := (hU_re z hz_U).2
    have hz_lo : a₀ / 2 ≤ ‖z‖ := by
      have h1 := Complex.abs_re_le_norm z
      have h2 : 0 ≤ z.re := by linarith
      rw [abs_of_nonneg h2] at h1
      linarith
    have hm_eq : companionStieltjesExt ((p k : ℝ) / (n k : ℝ))
        (A.spectralMeasure hA.isHermitian : Measure ℝ) z =
        generalizedCompanionMPStieltjes ((p k : ℝ) / (n k : ℝ))
          (A.spectralMeasure hA.isHermitian : Measure ℝ) z :=
      companionStieltjesExt_eq_of_im_pos hck_nn hH_A hz_im
    rw [hm_eq]
    have hK_nn : 0 ≤ 4 * (n k : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hbound := hexp hn_pos_nat hK_nn le_rfl hA hAu hck_le hWk hz_im hz_lo hz_hi
      (hm_eq ▸ hm_bd z hz_U) (hm_eq ▸ hden z hz_U) (hm_eq ▸ hJ_bd z hz_U)
    refine hbound.trans ?_
    have him_eq : z.im = y := by simp [z]
    rw [him_eq]
    dsimp only [E_hi]
    have hinv : y⁻¹ ≤ (η_n k)⁻¹ := inv_anti₀ hη_pos hy.1
    gcongr
  have hhs := helfferSjostrand_expectation_split_bound hn_pos_nat A hWk.1.aemeasurable
    ha₀_pos hab hη₀ hη_pos hη_le hf_sm hf_supp hχ_sm hχ_one hχη₀ (by omega : 1 ≤ 109)
    hU_open hm_hol hg_hol hrect hm_real hg_real hC₁ hC₂ hdbar_small hdbar_all hM₀.le hMg_nn
    hE_hi_nn (fun x hx y hy ↦ hm_bd _ (hrect x hx y hy))
    (fun x hx y hy ↦ hg_bd _ (hrect x hx y hy)) hE_bd
  let f_bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf_sm.continuous 1
    fun t ↦ by rw [Real.norm_of_nonneg (hf_nn t)]; exact hf_le1 t
  let S : Ω → ℝ := fun ω ↦
    ∑ i : Fin (p k), f ((Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i)
  have hS_eq : S = fun ω ↦
      (p k : ℝ) * spectralIntegral f_bcf (Matrix.anisotropicSampleCovariance A (W k ω)) := by
    ext ω
    have hM := Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)
    rw [spectralIntegral_def, dite_eq_left hM, Matrix.integral_spectralMeasure, Fintype.card_fin,
      smul_eq_mul]
    have hp_ne : (p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
    have hfev : ∀ t : ℝ, f_bcf t = f t := fun _ ↦ rfl
    simp only [S, hfev]
    field_simp [hp_ne]
  have hS_meas : AEMeasurable S P := by
    rw [hS_eq]
    exact ((measurable_spectralIntegral f_bcf).comp
      (Matrix.measurable_anisotropicSampleCovariance A)).comp_aemeasurable
      hWk.1.aemeasurable |>.const_mul _
  have hS_int : Integrable S P := by
    refine Integrable.of_bound hS_meas.aestronglyMeasurable (p k : ℝ) (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ S ω := Finset.sum_nonneg fun _ _ ↦ hf_nn _
    rw [Real.norm_of_nonneg hnn]
    calc S ω ≤ ∑ _i : Fin (p k), (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hf_le1 _
      _ = (p k : ℝ) := by simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _) hS_int 1
  rw [one_mul, Measure.real] at hmarkov
  have hsub : {ω | ∃ i : Fin (p k),
      a₀ + ε ≤ (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ∧
      (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ≤ b_top} ⊆
      {ω | 1 ≤ S ω} := by
    rintro ω ⟨i, hi_lo, hi_hi⟩
    dsimp only [Set.mem_ofPred_eq, S]
    calc (1 : ℝ) = f ((Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i) :=
          (hf_one _ ⟨hi_lo, hi_hi⟩).symm
      _ ≤ ∑ j : Fin (p k),
            f ((Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues j) :=
          Finset.single_le_sum (fun j _ ↦ hf_nn _) (Finset.mem_univ i)
  calc P {ω | ∃ i : Fin (p k),
        a₀ + ε ≤ (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ∧
        (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ≤ b_top}
      ≤ P {ω | 1 ≤ S ω} := measure_mono hsub
    _ = ENNReal.ofReal (P {ω | 1 ≤ S ω}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal (B_hs k) := ENNReal.ofReal_le_ofReal (hmarkov.trans hhs)

/-- **Uniform-in-`A` unbounded bulk edge exclusion**: for a Marchenko–Pastur schedule `(p, n, c₀)`,
standardized fourth-moment arrays `Z k` with uniform fourth-moment integrability, a compactly
supported nonnegative probability measure `H₀` with `upperSupportEdge H₀ ≤ u`, and any
`x_a > max u (silversteinSpikeThreshold c₀ H₀)`, there exists a finite-BCF neighborhood `(Φ, ε_Φ)`
of `H₀` and `δ k → 0` such that uniformly over all PSD `A` with `‖A‖ ≤ u` in that BCF neighborhood,
`P {silversteinPsi c₀ H₀ x_a + ε ≤ ‖anisotropicSampleCovariance A (Z k)‖} ≤ δ k`. -/
theorem exists_bcf_nhds_anisotropicSampleCovariance_norm_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c₀ M₄ u x_a ε : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c₀)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hu : upperSupportEdge H₀ ≤ u)
    (hx_a : max u (silversteinSpikeThreshold c₀ H₀) < x_a)
    (hε : 0 < ε) :
    ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_Φ : ℝ) (δ : ℕ → ℝ≥0∞),
      0 < ε_Φ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop,
        ∀ {A : Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : A.PosSemidef),
          ‖A‖ ≤ u →
          (∀ f ∈ Φ, |∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
          P {ω | silversteinPsi c₀ H₀ x_a + ε ≤
              ‖Matrix.anisotropicSampleCovariance A (Z k ω)‖} ≤ δ k := by
  have hc₀_pos : 0 < c₀ := hS.aspectRatio_pos
  have hu_nn : 0 ≤ u := hH₀.upperSupportEdge_nonneg.trans hu
  obtain ⟨φ, _hφ_meas, hW_bdd, hdiff⟩ := exists_truncRescale_approximation hS hZ hUI
  let W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := fun k ω ↦ φ k (Z k ω)
  set a₀ : ℝ := silversteinPsi c₀ H₀ x_a
  set b_top : ℝ := u * (32 * (2 + c₀)) + a₀ + ε / 2 + 1
  have hb_top : a₀ + ε / 2 ≤ b_top := by
    have h1 : 0 ≤ u * (32 * (2 + c₀)) := by positivity
    dsimp only [b_top]; linarith
  obtain ⟨Φ, ε_Φ, δ₁, hεΦ, hδ₁_lim, hδ₁⟩ :=
    exists_bcf_nhds_anisotropicSampleCovariance_norm_le_bounded hS hH₀ hu hx_a (half_pos hε) hb_top
      (W := W) hW_bdd
  have hW_op := tendsto_measure_l2_opNorm_sampleCovariance_gt_eventually hS (W := W) hW_bdd
  set δ_tr : ℝ := min 1 ((ε / 2) / (2 * (u + 1) * (2 * √(32 * (2 + c₀)) + 1)))
  have hδ_tr_pos : 0 < δ_tr := lt_min zero_lt_one (by positivity)
  have hdiff_lim : Tendsto (fun k ↦
      P {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖}) atTop (𝓝 0) := by
    have h := tendstoInMeasure_iff_norm.mp hdiff δ_tr hδ_tr_pos
    simpa [W] using h
  let δ : ℕ → ℝ≥0∞ := fun k ↦
    δ₁ k + P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} +
      P {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖}
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (hδ₁_lim.add hW_op).add hdiff_lim
  refine ⟨Φ, ε_Φ, δ, hεΦ, hδ_lim, ?_⟩
  filter_upwards [hδ₁] with k hk
  intro A hA hAu hAΦ
  have hsub :
      {ω | a₀ + ε ≤ ‖Matrix.anisotropicSampleCovariance A (Z k ω)‖} ⊆
      ({ω | ∃ i : Fin (p k),
          a₀ + ε / 2 ≤ (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ∧
          (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ≤ b_top} ∪
        {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖}) ∪
      {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot hω
    rcases hnot with ⟨⟨hno_eig, hW_le⟩, hD_lt⟩
    have hpert := l2_opNorm_anisotropicSampleCovariance_sub_lt_of_bounds
      (hS.sampleSize_pos k) hc₀_pos hu_nn (half_pos hε) hA hAu hW_le hD_lt
    have hW_gt : a₀ + ε / 2 < ‖Matrix.anisotropicSampleCovariance A (W k ω)‖ := by
      have htri := norm_le_norm_sub_add
        (Matrix.anisotropicSampleCovariance A (Z k ω))
        (Matrix.anisotropicSampleCovariance A (W k ω))
      linarith
    have hW_norm_le : ‖Matrix.anisotropicSampleCovariance A (W k ω)‖ ≤ b_top := by
      have h1 := Matrix.l2_opNorm_anisotropicSampleCovariance_le hA (W k ω)
      have h2 : ‖A‖ * ‖Matrix.sampleCovariance (W k ω)‖ ≤ u * (32 * (2 + c₀)) :=
        mul_le_mul hAu hW_le (norm_nonneg _) hu_nn
      have ha₀_pos : 0 < a₀ :=
        silversteinPsi_pos_of_gt_spikeThreshold hH₀ hc₀_pos.le ((le_max_right _ _).trans_lt hx_a)
      dsimp only [b_top]; linarith
    have hM_psd := Matrix.posSemidef_anisotropicSampleCovariance A (W k ω)
    have hM := hM_psd.isHermitian
    have hp_card : 0 < Fintype.card (Fin (p k)) := by simpa using hS.featureDim_pos k
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (p k))))
    have heig0 : hM.eigenvalues (e ⟨0, hp_card⟩) =
        ‖Matrix.anisotropicSampleCovariance A (W k ω)‖ := by
      rw [hM.eigenvalues_apply_equivOfCardEq, ← hM.nthEigenvalue_of_lt hp_card,
        ← hM_psd.l2_opNorm_eq_nthEigenvalue_zero]
    exact hno_eig ⟨e ⟨0, hp_card⟩, by rw [heig0]; exact hW_gt.le, by rw [heig0]; exact hW_norm_le⟩
  calc P {ω | a₀ + ε ≤ ‖Matrix.anisotropicSampleCovariance A (Z k ω)‖}
      ≤ P (({ω | ∃ i : Fin (p k),
          a₀ + ε / 2 ≤ (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ∧
          (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ≤ b_top} ∪
        {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖}) ∪
      {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖}) := measure_mono hsub
    _ ≤ P ({ω | ∃ i : Fin (p k),
          a₀ + ε / 2 ≤ (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ∧
          (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ≤ b_top} ∪
        {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖}) +
        P {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖} := measure_union_le _ _
    _ ≤ (P {ω | ∃ i : Fin (p k),
          a₀ + ε / 2 ≤ (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ∧
          (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)).eigenvalues i ≤ b_top} +
        P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖}) +
        P {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖} :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ δ k := by
        dsimp only [δ]
        exact add_le_add (add_le_add (hk hA hAu hAΦ) le_rfl) le_rfl

end BoundedAndUnboundedEdgeExclusion

section UniformFixedZResolvent

private lemma betaErrSq_mono_aNorm {p n : ℕ} {M₄ a₁ a₂ : ℝ} {z : ℂ}
    (hM4 : 0 ≤ M₄) (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    betaErrSq p n M₄ a₁ z ≤ betaErrSq p n M₄ a₂ z := by
  simp only [betaErrSq_def]
  gcongr

private lemma tendsto_betaErrSq_const_zero {p n : ℕ → ℕ} {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ betaErrSq (p k) (n k) M₄ C_A z) atTop (𝓝 0) := by
  have hinv_n : Tendsto (fun k ↦ ((n k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hpn : Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c) := hS.tendsto_aspectRatio
  let U : ℕ → ℝ := fun k ↦
    3 * (‖z‖ / z.im) ^ 4 *
      (2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2 * (n k : ℝ)⁻¹ +
       C_A ^ 2 / z.im ^ 2 * ((n k : ℝ)⁻¹) ^ 2 +
       4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
         (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
         z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2)
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦
        2 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2 * (n k : ℝ)⁻¹) atTop (𝓝 0) := by
      have h := (((hpn.const_mul (2 * M₄)).mul_const (C_A ^ 2)).div_const (z.im ^ 2)).mul hinv_n
      simpa using h
    have ht2 : Tendsto (fun k ↦ C_A ^ 2 / z.im ^ 2 * ((n k : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (hinv_n.pow 2).const_mul (C_A ^ 2 / z.im ^ 2)
    have hinner : Tendsto (fun k ↦
        1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) atTop (𝓝 _) :=
      ((((hpn.pow 2).mul_const (C_A ^ 2)).mul_const ((‖z‖ / z.im) ^ 2)).div_const
        (z.im ^ 2)).const_add 1
    have ht3 : Tendsto (fun k ↦
        4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      have h := ((((((hpn.const_mul (4 * M₄)).mul_const (C_A ^ 4)).mul_const
        ((‖z‖ / z.im) ^ 2)).mul hinner).div_const (z.im ^ 4)).mul (hinv_n.pow 2))
      simpa using h
    simpa [U] using ((ht1.add ht2).add ht3).const_mul (3 * (‖z‖ / z.im) ^ 4)
  refine hU_lim.congr fun k ↦ ?_
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  rw [betaErrSq_def]
  dsimp only [U]
  field_simp [hn_pos.ne', hz.ne']

private lemma exists_uniform_trace_sub_detResolvent_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} {c₀ M₄ C_A C_B : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c₀) (hM4 : 0 ≤ M₄) (hCA : 0 ≤ C_A)
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ} {K : ℕ → ℝ}
    (hW : ∀ᶠ k in atTop, IsBoundedStandardizedArray (W k) P (K k) M₄)
    {z : ℂ} (hz : 0 < z.im) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 0) ∧
      ∀ᶠ k in atTop,
        ∀ {A : Matrix (Fin (p k)) (Fin (p k)) ℝ}, A.PosSemidef →
          ‖A‖ ≤ C_A →
          ∀ (C : Matrix (Fin (p k)) (Fin (p k)) ℂ), ‖C‖ ≤ C_B →
            ‖((n k : ℂ)⁻¹) *
                ∫ ω, (C * (anisotropicResolvent A (W k ω) z -
                  detResolvent P A (W k) z)).trace ∂P‖ ≤ U k := by
  have hβ0 := tendsto_betaErrSq_const_zero (C_A := C_A) (M₄ := M₄) hS hz
  have hinv_n : Tendsto (fun k ↦ ((n k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hpn : Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c₀) := hS.tendsto_aspectRatio
  let U : ℕ → ℝ := fun k ↦
    ((‖z‖ / z.im) * C_A * C_B / z.im ^ 2) * (n k : ℝ)⁻¹ +
      √(betaErrSq (p k) (n k) M₄ C_A z) *
        √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * C_B ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
          2 * (((p k : ℝ) / (n k : ℝ)) * C_A * C_B / z.im ^ 2) ^ 2)
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ((‖z‖ / z.im) * C_A * C_B / z.im ^ 2) * (n k : ℝ)⁻¹)
        atTop (𝓝 0) := by simpa using hinv_n.const_mul _
    have h2 : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) M₄ C_A z)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hβ0
    have h3 : Tendsto (fun k ↦
        √(4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * C_B ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ +
          2 * (((p k : ℝ) / (n k : ℝ)) * C_A * C_B / z.im ^ 2) ^ 2)) atTop (𝓝 _) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp <|
        ((((((hpn.const_mul (4 * M₄)).mul_const (C_A ^ 2)).mul_const (C_B ^ 2)).div_const
          (z.im ^ 4)).mul hinv_n).add
            (((((hpn.mul_const C_A).mul_const C_B).div_const (z.im ^ 2)).pow 2).const_mul 2))
    simpa [U] using h1.add (by simpa using h2.mul h3)
  refine ⟨U, hU_lim, ?_⟩
  filter_upwards [hW] with k hWk
  intro A hA hAu C hCu
  have hbd := norm_integral_trace_mul_sub_detResolvent_le (hS.sampleSize_pos k) hA hWk C hz
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  refine hbd.trans ?_
  have hrew1 : (‖z‖ / z.im) * ‖A‖ * ‖C‖ / ((n k : ℝ) * z.im ^ 2) =
      ((‖z‖ / z.im) * ‖A‖ * ‖C‖ / z.im ^ 2) * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  have hrew2 : 4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / ((n k : ℝ) * z.im ^ 4) =
      4 * M₄ * ((p k : ℝ) / (n k : ℝ)) * ‖A‖ ^ 2 * ‖C‖ ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹ := by
    field_simp [hn_pos.ne', hz.ne']
  rw [hrew1, hrew2]
  have hβ_le := betaErrSq_mono_aNorm (p := p k) (n := n k) (z := z) hM4 (norm_nonneg A) hAu
  dsimp only [U]
  gcongr

/-- **Uniform-in-`A` fixed-`z` convergence of `detBeta` and `𝔼[companionStieltjes]`**:
for fixed `z ∈ ℂ⁺`, bounded standardized arrays `W k`, and norm cap `C_A ≥ 0`, there is a
finite-BCF neighborhood `(Φ, ε_Φ)` of `H₀` such that eventually for ALL PSD `A` with `‖A‖ ≤ C_A`
in that BCF neighborhood, both `detBeta P A (W k) z` and `𝔼[companionStieltjes A (W k) z]` are
within `ε` of `-z * m₀(c₀, H₀, z)` and `m₀(c₀, H₀, z)` respectively. -/
theorem exists_bcf_nhds_detBeta_and_companionStieltjes_sub_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c₀ M₄ C_A ε : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c₀) (hM4 : 0 ≤ M₄) (hCA : 0 ≤ C_A)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    {W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ} {K : ℕ → ℝ}
    (hW : ∀ᶠ k in atTop, IsBoundedStandardizedArray (W k) P (K k) M₄)
    {z : ℂ} (hz : 0 < z.im) (hε : 0 < ε) :
    ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_Φ : ℝ), 0 < ε_Φ ∧
      ∀ᶠ k in atTop,
        ∀ {A : Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : A.PosSemidef),
          ‖A‖ ≤ C_A →
          (∀ f ∈ Φ, |∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
          ‖detBeta P A (W k) z - (-z * generalizedCompanionMPStieltjes c₀ H₀ z)‖ < ε ∧
          ‖(∫ ω, companionStieltjes A (W k ω) z ∂P) -
              generalizedCompanionMPStieltjes c₀ H₀ z‖ < ε := by
  have hz_pos_norm : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  set m₀ : ℂ := generalizedCompanionMPStieltjes c₀ H₀ z
  set η : ℝ := min (ε / (4 * (‖z‖ + 1))) (ε / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨Φ, ε_c, ε_Φ, hεc, hεΦ, hbcf⟩ :=
    exists_bcf_nhds_generalizedCompanionMPStieltjes hS.aspectRatio_pos.le hH₀ hz (half_pos hη)
  obtain ⟨U₁, hU₁_lim, hU₁⟩ :=
    exists_uniform_trace_sub_detResolvent_bound (C_B := C_A) hS hM4 hCA hW hz
  obtain ⟨U₀, hU₀_lim, hU₀⟩ :=
    exists_uniform_trace_sub_detResolvent_bound (C_B := 1) hS hM4 hCA hW hz
  have hck_close : ∀ᶠ k in atTop, |(p k : ℝ) / (n k : ℝ) - c₀| < ε_c := by
    filter_upwards [Metric.tendsto_nhds.mp hS.tendsto_aspectRatio ε_c hεc] with k hk
    simpa [Real.dist_eq] using hk
  set t₁ : ℝ := min (z.im / (2 * (‖z‖ + 1)))
    (min (η * z.im ^ 2 / (8 * (‖z‖ + 1))) (ε / (4 * (‖m₀‖ + η + 1))))
  have ht₁ : 0 < t₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hU₁_small : ∀ᶠ k in atTop, U₁ k < t₁ := hU₁_lim.eventually (gt_mem_nhds ht₁)
  have hU₀_small : ∀ᶠ k in atTop, U₀ k < ε / 4 := hU₀_lim.eventually (gt_mem_nhds (by positivity))
  refine ⟨Φ, ε_Φ, hεΦ, ?_⟩
  filter_upwards [hW, hck_close, hU₁, hU₀, hU₁_small, hU₀_small] with k hWk hck hU₁k hU₀k hU₁s hU₀s
  intro A hA hAu hAΦ
  set Δ₁ : ℂ := ((n k : ℂ)⁻¹) *
    ∫ ω, (ofRealMat A * (anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z)).trace ∂P
  set Δ₀ : ℂ := ((n k : ℂ)⁻¹) *
    ∫ ω, ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) *
      (anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z)).trace ∂P
  have hΔ₁_lt : ‖Δ₁‖ < t₁ :=
    (hU₁k hA hAu (ofRealMat A) ((l2_opNorm_ofRealMat_le A).trans hAu)).trans_lt hU₁s
  have hΔ₀_lt : ‖Δ₀‖ < ε / 4 :=
    (hU₀k hA hAu 1 (by simp)).trans_lt hU₀s
  have hzΔ_le : ‖z * Δ₁‖ ≤ z.im / 2 := by
    rw [norm_mul]
    have ht1a : t₁ ≤ z.im / (2 * (‖z‖ + 1)) := min_le_left _ _
    calc ‖z‖ * ‖Δ₁‖ ≤ (‖z‖ + 1) * (z.im / (2 * (‖z‖ + 1))) :=
          mul_le_mul (by linarith) (hΔ₁_lt.le.trans ht1a) (norm_nonneg _) (by positivity)
      _ = z.im / 2 := by field_simp [show (‖z‖ + 1 : ℝ) ≠ 0 by positivity]
  have hex := detBeta_and_companionStieltjes_exact (hS.sampleSize_pos k) hA hWk.1.aemeasurable hz
  set m_n : ℂ := generalizedCompanionMPStieltjes ((p k : ℝ) / (n k : ℝ))
    (A.spectralMeasure hA.isHermitian : Measure ℝ) z
  set m_hat : ℂ := -detBeta P A (W k) z / z
  have hm_n_close : ‖m_n - m₀‖ < η / 2 :=
    hbcf (by positivity) (isCompactNonnegProbMeasure_spectralMeasure hA) hck hAΦ
  have hmhat_mn : ‖m_hat - m_n‖ < η / 2 := by
    have hstab := norm_sub_genCompanionMPStieltjes_le (by positivity)
      (isCompactNonnegProbMeasure_spectralMeasure hA) hz hex.1 hzΔ_le hex.2.2.1
    have ht1b : t₁ ≤ η * z.im ^ 2 / (8 * (‖z‖ + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h1 : 4 / z.im ^ 2 * ‖z * Δ₁‖ < η / 2 := by
      rw [norm_mul]
      have hprod : ‖z‖ * ‖Δ₁‖ < (‖z‖ + 1) * (η * z.im ^ 2 / (8 * (‖z‖ + 1))) :=
        calc ‖z‖ * ‖Δ₁‖ ≤ ‖z‖ * (η * z.im ^ 2 / (8 * (‖z‖ + 1))) :=
              mul_le_mul_of_nonneg_left (hΔ₁_lt.le.trans ht1b) (norm_nonneg _)
          _ < (‖z‖ + 1) * (η * z.im ^ 2 / (8 * (‖z‖ + 1))) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
      calc 4 / z.im ^ 2 * (‖z‖ * ‖Δ₁‖)
          < 4 / z.im ^ 2 * ((‖z‖ + 1) * (η * z.im ^ 2 / (8 * (‖z‖ + 1)))) :=
            mul_lt_mul_of_pos_left hprod (by positivity)
        _ = η / 2 := by field_simp [hz.ne', show (‖z‖ + 1 : ℝ) ≠ 0 by positivity]; ring
    exact hstab.trans_lt h1
  have hmhat_m0 : ‖m_hat - m₀‖ < η := by
    calc ‖m_hat - m₀‖ = ‖(m_hat - m_n) + (m_n - m₀)‖ := by ring_nf
      _ ≤ ‖m_hat - m_n‖ + ‖m_n - m₀‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add hmhat_mn hm_n_close
      _ = η := add_halves η
  have hdet_lt : ‖detBeta P A (W k) z - (-z * m₀)‖ < ε := by
    have heq : detBeta P A (W k) z - (-z * m₀) = -z * (m_hat - m₀) := by
      dsimp only [m_hat]; field_simp [hz_ne]; ring
    rw [heq, norm_mul, norm_neg]
    have hηa : η ≤ ε / (4 * (‖z‖ + 1)) := min_le_left _ _
    calc ‖z‖ * ‖m_hat - m₀‖
        ≤ ‖z‖ * (ε / (4 * (‖z‖ + 1))) :=
          mul_le_mul_of_nonneg_left (hmhat_m0.le.trans hηa) (norm_nonneg _)
      _ < (‖z‖ + 1) * (ε / (4 * (‖z‖ + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp [show (‖z‖ + 1 : ℝ) ≠ 0 by positivity]
      _ < ε := by linarith
  have hcomp_lt : ‖(∫ ω, companionStieltjes A (W k ω) z ∂P) - m₀‖ < ε := by
    have heq : (∫ ω, companionStieltjes A (W k ω) z ∂P) - m₀ =
        (m_hat - m₀) + m_hat * Δ₁ + Δ₀ := by
      have h := hex.2.2.2
      dsimp only [m_hat, Δ₁, Δ₀] at h ⊢
      simp only [Matrix.one_mul]
      rw [h]; ring
    rw [heq]
    have hmhat_norm : ‖m_hat‖ ≤ ‖m₀‖ + η := by
      calc ‖m_hat‖ = ‖(m_hat - m₀) + m₀‖ := by ring_nf
        _ ≤ ‖m_hat - m₀‖ + ‖m₀‖ := norm_add_le _ _
        _ ≤ η + ‖m₀‖ := add_le_add hmhat_m0.le le_rfl
        _ = ‖m₀‖ + η := add_comm _ _
    have ht1c : t₁ ≤ ε / (4 * (‖m₀‖ + η + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hterm2 : ‖m_hat * Δ₁‖ < ε / 4 := by
      rw [norm_mul]
      calc ‖m_hat‖ * ‖Δ₁‖
          ≤ ‖m_hat‖ * (ε / (4 * (‖m₀‖ + η + 1))) :=
            mul_le_mul_of_nonneg_left (hΔ₁_lt.le.trans ht1c) (norm_nonneg _)
        _ < (‖m₀‖ + η + 1) * (ε / (4 * (‖m₀‖ + η + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [show (‖m₀‖ + η + 1 : ℝ) ≠ 0 by positivity]
    have hηb : η ≤ ε / 4 := min_le_right _ _
    calc ‖(m_hat - m₀) + m_hat * Δ₁ + Δ₀‖
        ≤ ‖m_hat - m₀‖ + ‖m_hat * Δ₁‖ + ‖Δ₀‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 4 + ε / 4 + ε / 4 := add_lt_add (add_lt_add (hmhat_m0.trans_le hηb) hterm2) hΔ₀_lt
      _ < ε := by linarith
  exact ⟨hdet_lt, hcomp_lt⟩

/-- **Uniform-in-`A` fixed-`z` empirical resolvent transform concentration** for unbounded
standardized fourth-moment arrays with uniform fourth-moment integrability. -/
theorem exists_bcf_nhds_resolventTransform_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c₀ M₄ C_A ε : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c₀) (hCA : 0 ≤ C_A)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    {z : ℂ} (hz : 0 < z.im) (hε : 0 < ε) :
    ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_Φ : ℝ) (δ : ℕ → ℝ≥0∞),
      0 < ε_Φ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop,
        ∀ {A : Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : A.PosSemidef),
          ‖A‖ ≤ C_A →
          (∀ f ∈ Φ, |∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
          P {ω | ε ≤ ‖resolventTransform
              ((Matrix.anisotropicSampleCovariance A (Z k ω)).spectralMeasure
                (Matrix.isHermitian_anisotropicSampleCovariance A (Z k ω)) : Measure ℝ) z -
              resolventTransform (generalizedMarchenkoPasturMeasure c₀ H₀) z‖} ≤ δ k := by
  have hc₀_pos : 0 < c₀ := hS.aspectRatio_pos
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      ((hZ 0).integral_pow_four_entry_le ⟨0, hS.featureDim_pos 0⟩ ⟨0, hS.sampleSize_pos 0⟩)
  obtain ⟨φ, _hφ_meas, hW_bdd, hdiff⟩ := exists_truncRescale_approximation hS hZ hUI
  let W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := fun k ω ↦ φ k (Z k ω)
  set m₀ : ℂ := generalizedCompanionMPStieltjes c₀ H₀ z
  set m_g : ℂ := resolventTransform (generalizedMarchenkoPasturMeasure c₀ H₀) z
  have hrel_lim : m₀ = (c₀ : ℂ) * m_g + ((c₀ : ℂ) - 1) / z := by
    rw [show m₀ = resolventTransform (generalizedCompanionMPMeasure c₀ H₀) z from
      (resolventTransform_generalizedCompanionMPMeasure hc₀_pos.le hH₀ hz).symm]
    exact resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc₀_pos hH₀ hz
  set η_c : ℝ := (c₀ / 8) * ε
  have hη_c : 0 < η_c := by positivity
  obtain ⟨Φ, ε_Φ, hεΦ, hdet_comp⟩ :=
    exists_bcf_nhds_detBeta_and_companionStieltjes_sub_lt hS (by positivity : 0 ≤ 2 * M₄) hCA hH₀
      (W := W) hW_bdd hz (half_pos hη_c)
  let V : ℕ → ℝ := fun k ↦
    4 * (2 * M₄) * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 *
      (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
      z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun k ↦ ((n k : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
    have hpn := hS.tendsto_aspectRatio
    have hinner : Tendsto (fun k ↦
        1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) atTop (𝓝 _) :=
      ((((hpn.pow 2).mul_const (C_A ^ 2)).mul_const ((‖z‖ / z.im) ^ 2)).div_const
        (z.im ^ 2)).const_add 1
    have h1 : Tendsto (fun k ↦
        4 * (2 * M₄) * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 *
          (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
          z.im ^ 4) atTop (𝓝 _) :=
      (((((hpn.const_mul (4 * (2 * M₄))).mul_const (C_A ^ 2)).mul_const
        ((‖z‖ / z.im) ^ 2)).mul hinner).div_const (z.im ^ 4))
    simpa [V] using h1.mul (hinv_n.pow 2)
  have hW_op := tendsto_measure_l2_opNorm_sampleCovariance_gt_eventually hS (W := W) hW_bdd
  set ε_op : ℝ := (ε / 2) * z.im ^ 2
  have hε_op : 0 < ε_op := by positivity
  set δ_tr : ℝ := min 1 (ε_op / (2 * (C_A + 1) * (2 * √(32 * (2 + c₀)) + 1)))
  have hδ_tr : 0 < δ_tr := lt_min zero_lt_one (by positivity)
  have hdiff_lim : Tendsto (fun k ↦
      P {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖}) atTop (𝓝 0) := by
    simpa [W] using tendstoInMeasure_iff_norm.mp hdiff δ_tr hδ_tr
  let δ : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (V k / (η_c / 2) ^ 2) +
      P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} +
      P {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖}
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hV0 : Tendsto (fun k ↦ V k / (η_c / 2) ^ 2) atTop (𝓝 0) := by
      simpa using hV_lim.div_const ((η_c / 2) ^ 2)
    have hV_div : Tendsto (fun k ↦ ENNReal.ofReal (V k / (η_c / 2) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hV0
    simpa [δ] using (hV_div.add hW_op).add hdiff_lim
  refine ⟨Φ, ε_Φ, δ, hεΦ, hδ_lim, ?_⟩
  let err_c : ℕ → ℝ := fun k ↦ |(p k : ℝ) / (n k : ℝ) - c₀| * (‖m_g‖ + ‖z‖⁻¹)
  have herr_c_lim : Tendsto err_c atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ |(p k : ℝ) / (n k : ℝ) - c₀|) atTop (𝓝 0) := by
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hS.tendsto_aspectRatio
    simpa [err_c] using h1.mul_const (‖m_g‖ + ‖z‖⁻¹)
  have hck_ge : ∀ᶠ k in atTop, c₀ / 2 ≤ (p k : ℝ) / (n k : ℝ) :=
    (hS.tendsto_aspectRatio.eventually (lt_mem_nhds (half_lt_self hc₀_pos))).mono fun _ h ↦ h.le
  have herr_small : ∀ᶠ k in atTop, err_c k ≤ η_c :=
    (herr_c_lim.eventually (gt_mem_nhds hη_c)).mono fun _ h ↦ h.le
  filter_upwards [hW_bdd, hdet_comp, hck_ge, herr_small] with k hWk hdetk hck herr
  intro A hA hAu hAΦ
  have hcomp_exp : ‖(∫ ω, companionStieltjes A (W k ω) z ∂P) - m₀‖ < η_c / 2 :=
    (hdetk hA hAu hAΦ).2
  set μk : ℂ := ∫ ω, companionStieltjes A (W k ω) z ∂P
  have hsub_main :
      {ω | ε ≤ ‖resolventTransform
          ((Matrix.anisotropicSampleCovariance A (Z k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A (Z k ω)) : Measure ℝ) z - m_g‖} ⊆
      {ω | η_c / 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖} ∪
      {ω | ε_op ≤ ‖Matrix.anisotropicSampleCovariance A (Z k ω) -
          Matrix.anisotropicSampleCovariance A (W k ω)‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
    rcases hnot with ⟨hvar_lt, hop_lt⟩
    set sZ := resolventTransform
      ((Matrix.anisotropicSampleCovariance A (Z k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance A (Z k ω)) : Measure ℝ) z
    set sW := resolventTransform
      ((Matrix.anisotropicSampleCovariance A (W k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)) : Measure ℝ) z
    have hs_diff : ‖sZ - sW‖ < ε / 2 := by
      have h1 := norm_resolventTransform_spectralMeasure_real_sub_le
        (Matrix.isHermitian_anisotropicSampleCovariance A (Z k ω))
        (Matrix.isHermitian_anisotropicSampleCovariance A (W k ω)) hz
      have hrew : z.im⁻¹ * ‖Matrix.anisotropicSampleCovariance A (Z k ω) -
            Matrix.anisotropicSampleCovariance A (W k ω)‖ * z.im⁻¹ =
          ‖Matrix.anisotropicSampleCovariance A (Z k ω) -
            Matrix.anisotropicSampleCovariance A (W k ω)‖ / z.im ^ 2 := by
        field_simp [hz.ne']
      rw [hrew] at h1
      calc ‖sZ - sW‖ ≤ ‖Matrix.anisotropicSampleCovariance A (Z k ω) -
              Matrix.anisotropicSampleCovariance A (W k ω)‖ / z.im ^ 2 := h1
        _ < ε_op / z.im ^ 2 := div_lt_div_of_pos_right hop_lt (sq_pos_of_pos hz)
        _ = ε / 2 := by dsimp only [ε_op]; field_simp [hz.ne']
    have hcomp_close : ‖companionStieltjes A (W k ω) z - m₀‖ < η_c := by
      calc ‖companionStieltjes A (W k ω) z - m₀‖
          = ‖(companionStieltjes A (W k ω) z - μk) + (μk - m₀)‖ := by ring_nf
        _ ≤ ‖companionStieltjes A (W k ω) z - μk‖ + ‖μk - m₀‖ := norm_add_le _ _
        _ < η_c / 2 + η_c / 2 := add_lt_add hvar_lt hcomp_exp
        _ = η_c := add_halves η_c
    set ck : ℝ := (p k : ℝ) / (n k : ℝ)
    have hck_pos : 0 < ck := lt_of_lt_of_le (half_pos hc₀_pos) hck
    have hcomp_k := companionStieltjes_eq_resolventTransform (hS.sampleSize_pos k) A (W k ω) hz.ne'
    have hdiff_id : (ck : ℂ) * (sW - m_g) =
        (companionStieltjes A (W k ω) z - m₀) - ((ck - c₀ : ℝ) : ℂ) * (m_g + z⁻¹) := by
      rw [hcomp_k, hrel_lim]; dsimp only [ck, sW]; push_cast; field_simp [hz_ne]; ring
    have hsW_lt : ‖sW - m_g‖ < ε / 2 := by
      have h1 : (c₀ / 2) * ‖sW - m_g‖ ≤ ‖(ck : ℂ) * (sW - m_g)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hck_pos.le]
        exact mul_le_mul_of_nonneg_right hck (norm_nonneg _)
      have h2 : ‖(ck : ℂ) * (sW - m_g)‖ < 2 * η_c := by
        rw [hdiff_id]
        have h3 : ‖((ck - c₀ : ℝ) : ℂ) * (m_g + z⁻¹)‖ ≤ err_c k := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (by rw [norm_inv])) (abs_nonneg _)
        have htri := (norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le hcomp_close h3)
        linarith
      have h3 : (c₀ / 2) * ‖sW - m_g‖ < (c₀ / 2) * (ε / 2) := by
        calc (c₀ / 2) * ‖sW - m_g‖ < 2 * η_c := h1.trans_lt h2
          _ = (c₀ / 2) * (ε / 2) := by dsimp only [η_c]; ring
      exact lt_of_mul_lt_mul_left h3 (by positivity)
    have htri : ‖sZ - m_g‖ ≤ ‖sZ - sW‖ + ‖sW - m_g‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (sZ - sW) (sW - m_g)
    linarith
  have hvar_bd : P {ω | η_c / 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖} ≤
      ENNReal.ofReal (V k / (η_c / 2) ^ 2) := by
    have hm_tr : AEMeasurable (fun ω ↦ (anisotropicResolvent A (W k ω) z).trace) P := by
      simpa using
        (integrable_trace_mul_anisotropicResolvent A hWk.1.aemeasurable 1 hz).aemeasurable
    have hm_comp : AEMeasurable (fun ω ↦ companionStieltjes A (W k ω) z) P :=
      (aemeasurable_const.mul hm_tr).add aemeasurable_const
    have hint_sq : Integrable (fun ω ↦ ‖companionStieltjes A (W k ω) z - μk‖ ^ 2) P := by
      refine Integrable.of_bound
        (((hm_comp.sub aemeasurable_const).norm).pow_const 2).aestronglyMeasurable
        (((n k : ℝ)⁻¹ * ((p k : ℝ) * z.im⁻¹) +
          ‖(((p k : ℂ) / (n k : ℂ)) - 1) / z‖ + ‖μk‖) ^ 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have htr : ‖((n k : ℂ)⁻¹) * (anisotropicResolvent A (W k ω) z).trace‖ ≤
          (n k : ℝ)⁻¹ * ((p k : ℝ) * z.im⁻¹) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (anisotropicResolvent A (W k ω) z)
        simp only [Fintype.card_fin] at h1
        have h2 := l2_opNorm_anisotropicResolvent_le A (W k ω) hz
        gcongr; exact h1.trans (by gcongr)
      rw [companionStieltjes_def]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add htr le_rfl))
        le_rfl)
    have hdiff_eq : ∀ ω, companionStieltjes A (W k ω) z - μk =
        ((n k : ℂ)⁻¹) * ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) *
          anisotropicResolvent A (W k ω) z).trace -
        ∫ ω', ((n k : ℂ)⁻¹) * ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) *
          anisotropicResolvent A (W k ω') z).trace ∂P := fun ω ↦ by
      have hint_R : Integrable (fun ω' ↦ (anisotropicResolvent A (W k ω') z).trace) P := by
        simpa using integrable_trace_mul_anisotropicResolvent A hWk.1.aemeasurable 1 hz
      have hrew : (fun ω' ↦ companionStieltjes A (W k ω') z) =
          fun ω' ↦ ((n k : ℂ)⁻¹) * (anisotropicResolvent A (W k ω') z).trace +
            (((p k : ℂ) / (n k : ℂ)) - 1) / z :=
        funext fun ω' ↦ companionStieltjes_def A (W k ω') z
      dsimp only [μk]
      rw [hrew, integral_add (hint_R.const_mul _) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      simp [companionStieltjes_def]
    have hvar_int : ∫ ω, ‖companionStieltjes A (W k ω) z - μk‖ ^ 2 ∂P ≤ V k := by
      simp_rw [hdiff_eq]
      have hvar := integral_norm_trace_mul_anisotropicResolvent_sub_integral_sq_le
        (hS.sampleSize_pos k) hA hWk (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) hz
      rw [show ‖(1 : Matrix (Fin (p k)) (Fin (p k)) ℂ)‖ = 1 by simp] at hvar
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      refine hvar.trans ?_
      have hrew :
          4 * (2 * M₄) * ((p k : ℝ) / (n k : ℝ)) * ‖A‖ ^ 2 * 1 ^ 2 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            ((n k : ℝ) ^ 2 * z.im ^ 4) =
          4 * (2 * M₄) * ((p k : ℝ) / (n k : ℝ)) * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 *
            (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
            z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2 := by
        field_simp [hn_pos.ne', hz.ne']
      rw [hrew]
      dsimp only [V]
      gcongr
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ sq_nonneg ‖companionStieltjes A (W k ω) z - μk‖) hint_sq ((η_c / 2) ^ 2)
    rw [Measure.real] at hmarkov
    have hset_eq : {ω | η_c / 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖} ⊆
        {ω | (η_c / 2) ^ 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖ ^ 2} := fun ω hω ↦
      pow_le_pow_left₀ (half_pos hη_c).le hω 2
    have hreal_le : (P {ω | (η_c / 2) ^ 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖ ^ 2}).toReal ≤
        V k / (η_c / 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (half_pos hη_c))]
      linarith
    calc P {ω | η_c / 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖}
        ≤ P {ω | (η_c / 2) ^ 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖ ^ 2} :=
          measure_mono hset_eq
      _ = ENNReal.ofReal
            (P {ω | (η_c / 2) ^ 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖ ^ 2}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal (V k / (η_c / 2) ^ 2) := ENNReal.ofReal_le_ofReal hreal_le
  have hop_bd := measure_anisotropicSampleCovariance_sub_ge_le (P := P)
    (hS.sampleSize_pos k) hc₀_pos hCA hε_op hA hAu (Z k) (W k)
  calc P {ω | ε ≤ ‖resolventTransform
          ((Matrix.anisotropicSampleCovariance A (Z k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A (Z k ω)) : Measure ℝ) z - m_g‖}
      ≤ P {ω | η_c / 2 ≤ ‖companionStieltjes A (W k ω) z - μk‖} +
          P {ω | ε_op ≤ ‖Matrix.anisotropicSampleCovariance A (Z k ω) -
            Matrix.anisotropicSampleCovariance A (W k ω)‖} :=
        (measure_mono hsub_main).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (V k / (η_c / 2) ^ 2) +
          (P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} +
            P {ω | δ_tr ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω))‖}) :=
        add_le_add hvar_bd hop_bd
    _ = δ k := by dsimp only [δ]; rw [add_assoc]

end UniformFixedZResolvent

section LiftedLSDAndLowerBound

/-- The set of real positive semidefinite `p × p` matrices is closed. -/
theorem isClosed_posSemidef (p : ℕ) :
    IsClosed {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} := by
  have heq : {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} =
      {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} ∩
        ⋂ x : Fin p → ℝ, {A : Matrix (Fin p) (Fin p) ℝ | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [heq]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x ↦ ?_)
  refine isClosed_le continuous_const ?_
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

/-- The set of real positive semidefinite `p × p` matrices is Borel measurable. -/
theorem measurableSet_posSemidef (p : ℕ) :
    MeasurableSet {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} :=
  (isClosed_posSemidef p).measurableSet

/-- **Under standard Lean axioms, lifted LSD for independent PSD products with tight operator
norm**:
if `(T k, Z k)` are independent, `T k` are PSD with LSD `H₀` and `P {C_A < ‖T k‖} → 0`, and `Z k`
are standardized fourth-moment arrays with uniform fourth-moment integrability along a
Marchenko–Pastur schedule `(p, n, c₀)`, then `Matrix.anisotropicSampleCovariance (T k) (Z k)` has
limiting spectral distribution `generalizedMarchenkoPasturMeasure c₀ H₀` in probability. -/
theorem hasLimitingSpectralDistributionInProb_anisotropic_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c₀ M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c₀) (hCA : 0 ≤ C_A)
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hT_psd : ∀ k ω, (T k ω).PosSemidef)
    (hT_meas : ∀ k, AEMeasurable (T k) P)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    (hInd : ∀ k, IndepFun (T k) (Z k) P)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hT_lsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT_psd k ω).isHermitian) H₀)
    (hT_norm : Tendsto (fun k ↦ P {ω | C_A < ‖T k ω‖}) atTop (𝓝 0)) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω))
      (generalizedMarchenkoPasturMeasure c₀ H₀) := by
  have hμ_prob : IsProbabilityMeasure (generalizedMarchenkoPasturMeasure c₀ H₀) :=
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hS.aspectRatio_pos
      hH₀).isProbabilityMeasure
  have hMeas_entry : ∀ k i j,
      AEStronglyMeasurable (fun ω ↦ Matrix.anisotropicSampleCovariance (T k ω) (Z k ω) i j) P :=
    fun k i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp
        measurable_anisotropicSampleCovariance_prod).comp_aemeasurable
        ((hT_meas k).prodMk (hZ k).aemeasurable) |>.aestronglyMeasurable
  refine hasLimitingSpectralDistributionInProb_of_tendstoInMeasure_resolventTransform
    (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω))
    hMeas_entry hμ_prob fun z hz ↦ ?_
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨Φ, ε_Φ, δ, hεΦ, hδ_lim, hδ⟩ :=
    exists_bcf_nhds_resolventTransform_sub_le hS hCA hZ hUI hH₀ hz hε
  have hbcf_lim : ∀ f ∈ Φ,
      Tendsto (fun k ↦ P {ω | ε_Φ ≤
        |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
          ∫ t : ℝ, f t ∂H₀|}) atTop (𝓝 0) := fun f _ ↦ by
    have h := tendstoInMeasure_integral_bcf_of_hasLimitingSpectralDistributionInProb
      (fun k ω ↦ (hT_psd k ω).isHermitian) hT_meas hT_lsd f
    simpa [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp h ε_Φ hεΦ
  have hsum_lim : Tendsto (fun k ↦
      P {ω | C_A < ‖T k ω‖} +
        (∑ f ∈ Φ, P {ω | ε_Φ ≤
          |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H₀|}) + δ k) atTop (𝓝 0) := by
    have hfin_aux : ∀ s : Finset (ℝ →ᵇ ℝ),
        (∀ f ∈ s, Tendsto (fun k ↦ P {ω | ε_Φ ≤
          |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H₀|}) atTop (𝓝 0)) →
        Tendsto (fun k ↦ ∑ f ∈ s, P {ω | ε_Φ ≤
          |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H₀|}) atTop (𝓝 0) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        have h1 := hs a (Finset.mem_insert_self a s)
        have h2 := ih fun f hf ↦ hs f (Finset.mem_insert_of_mem hf)
        simpa [Finset.sum_insert ha] using h1.add h2
    have hfin := hfin_aux Φ hbcf_lim
    simpa using (hT_norm.add hfin).add hδ_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hδ] with k hk
  let Bad : Set (Matrix (Fin (p k)) (Fin (p k)) ℝ × Matrix (Fin (p k)) (Fin (n k)) ℝ) :=
    {x | ε ≤ ‖resolventTransform
        ((Matrix.anisotropicSampleCovariance x.1 x.2).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2) : Measure ℝ) z -
        resolventTransform (generalizedMarchenkoPasturMeasure c₀ H₀) z‖}
  have hBad_meas : MeasurableSet Bad := by
    have hm : Measurable (fun x :
        Matrix (Fin (p k)) (Fin (p k)) ℝ × Matrix (Fin (p k)) (Fin (n k)) ℝ ↦
        ‖resolventTransform
          ((Matrix.anisotropicSampleCovariance x.1 x.2).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2) : Measure ℝ) z -
          resolventTransform (generalizedMarchenkoPasturMeasure c₀ H₀) z‖) :=
      ((measurable_resolventTransform_anisotropicSampleCovariance_prod hz.ne').sub
        measurable_const).norm
    exact measurableSet_le measurable_const hm
  let G : Set (Matrix (Fin (p k)) (Fin (p k)) ℝ) :=
    {A | A.PosSemidef ∧ ‖A‖ ≤ C_A ∧
      ∀ f ∈ Φ, |spectralIntegral f A - ∫ t : ℝ, f t ∂H₀| < ε_Φ}
  have hG_meas : MeasurableSet G := by
    have heq : G = {A : Matrix (Fin (p k)) (Fin (p k)) ℝ | A.PosSemidef} ∩
        ({A : Matrix (Fin (p k)) (Fin (p k)) ℝ | ‖A‖ ≤ C_A} ∩
          ⋂ f ∈ Φ, {A : Matrix (Fin (p k)) (Fin (p k)) ℝ |
            |spectralIntegral f A - ∫ t : ℝ, f t ∂H₀| < ε_Φ}) := by
      ext A; simp [G]
    rw [heq]
    refine (measurableSet_posSemidef (p k)).inter
      ((isClosed_le continuous_norm continuous_const).measurableSet.inter
        (Finset.measurableSet_biInter Φ fun f _ ↦ ?_))
    have hm : Measurable (fun A : Matrix (Fin (p k)) (Fin (p k)) ℝ ↦
        |spectralIntegral f A - ∫ t : ℝ, f t ∂H₀|) :=
      continuous_abs.measurable.comp ((measurable_spectralIntegral f).sub measurable_const)
    exact measurableSet_lt hm measurable_const
  have hcond := measure_bad_le_of_indepFun (hT_meas k) (hZ k).aemeasurable (hInd k)
    hBad_meas hG_meas (δ := δ k) fun A hAG ↦ by
      rcases hAG with ⟨hA_psd, hA_norm, hA_bcf⟩
      refine hk hA_psd hA_norm fun f hf ↦ ?_
      have h1 := hA_bcf f hf
      rwa [spectralIntegral_def, dite_eq_left hA_psd.isHermitian] at h1
  have hGc_le : P {ω | T k ω ∉ G} ≤
      P {ω | C_A < ‖T k ω‖} +
        ∑ f ∈ Φ, P {ω | ε_Φ ≤
          |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H₀|} := by
    have hsub : {ω | T k ω ∉ G} ⊆
        {ω | C_A < ‖T k ω‖} ∪
          ⋃ f ∈ Φ, {ω | ε_Φ ≤
            |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H₀|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, G, not_and, not_forall, not_lt] at hω
      by_cases hnorm : C_A < ‖T k ω‖
      · exact Set.mem_union_left _ hnorm
      · right
        obtain ⟨f, hf, hge⟩ := hω (hT_psd k ω) (not_lt.mp hnorm)
        rw [spectralIntegral_def, dite_eq_left (hT_psd k ω).isHermitian] at hge
        exact Set.mem_biUnion hf hge
    calc P {ω | T k ω ∉ G}
        ≤ P ({ω | C_A < ‖T k ω‖} ∪
            ⋃ f ∈ Φ, {ω | ε_Φ ≤
              |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
                ∫ t : ℝ, f t ∂H₀|}) := measure_mono hsub
      _ ≤ P {ω | C_A < ‖T k ω‖} +
            P (⋃ f ∈ Φ, {ω | ε_Φ ≤
              |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
                ∫ t : ℝ, f t ∂H₀|}) := measure_union_le _ _
      _ ≤ P {ω | C_A < ‖T k ω‖} +
            ∑ f ∈ Φ, P {ω | ε_Φ ≤
              |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
                ∫ t : ℝ, f t ∂H₀|} :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
  exact hcond.trans (add_le_add hGc_le le_rfl)

private lemma exists_atom_free_in_Ioo' (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Ioo a b, μ {t} = 0 := by
  have hcount : Set.Countable {t : ℝ | 0 < μ {t}} := by
    simpa [Set.ofPred_eq_eq_singleton] using
      Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  have hunc : ¬ (Ioo a b).Countable := fun hc ↦
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' <| by
      simpa [Real.volume_Ioo] using hc.measure_zero (μ := volume)
  obtain ⟨t, ht, ht0⟩ := Set.not_subset.mp (fun hsub ↦ hunc (hcount.mono hsub))
  exact ⟨t, ht, nonpos_iff_eq_zero.mp (le_of_not_gt ht0)⟩

private lemma one_sub_div_le_cdf_spectralMeasure_of_nthEigenvalue_le'
    {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q] {W : Matrix q q ℝ}
    (hW : W.IsHermitian) {j : ℕ} (hj : j < Fintype.card q) {t : ℝ}
    (hjt : hW.nthEigenvalue j ≤ t) :
    1 - (j : ℝ) / (Fintype.card q : ℝ) ≤ cdf (W.spectralMeasure hW : Measure ℝ) t := by
  classical
  rw [hW.nthEigenvalue_of_lt hj] at hjt
  have hcard_le : Fintype.card q - j ≤
      (Finset.univ.filter fun m : Fin (Fintype.card q) ↦ hW.eigenvalues₀ m ≤ t).card :=
    (Fin.card_Ici (⟨j, hj⟩ : Fin (Fintype.card q))).symm.trans_le <| Finset.card_le_card
      fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hW.eigenvalues₀_antitone (Finset.mem_Ici.mp hm)).trans hjt⟩
  have hpos : (0 : ℝ) < Fintype.card q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  rw [cdf_eq_real, hW.spectralMeasure_real_Iic t]
  calc 1 - (j : ℝ) / (Fintype.card q : ℝ)
      = ((Fintype.card q : ℝ) - (j : ℝ)) / (Fintype.card q : ℝ) := by field_simp [hpos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
        (by rw [← Nat.cast_sub hj.le]; exact Nat.cast_le.mpr hcard_le) hpos.le

private lemma pos_Ioc_upperSupportEdge' {F : Measure ℝ} (hF : IsCompactNonnegProbMeasure F)
    {ε : ℝ} (hε : 0 < ε) :
    0 < F (Ioc (upperSupportEdge F - ε) (upperSupportEdge F)) := by
  have := hF.isProbabilityMeasure
  let u := upperSupportEdge F
  have hIoi : F (Ioi u) = 0 :=
    measure_mono_null (show Ioi u ⊆ (Icc 0 u)ᶜ from fun _ hx hmem ↦ not_lt_of_ge hmem.2 hx)
      (ae_iff.mp hF.ae_mem_Icc_upperSupportEdge)
  have hpos_open : 0 < F (Ioo (u - ε) (u + ε)) :=
    (Measure.mem_support_iff_forall u).mp hF.mem_support_upperSupportEdge _
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hle := (measure_mono (μ := F) (show Ioo (u - ε) (u + ε) ⊆ Ioc (u - ε) u ∪ Ioi u from
    fun x ⟨hx1, _⟩ ↦ le_or_gt x u |>.imp (fun hle ↦ ⟨hx1, hle⟩) id)).trans (measure_union_le _ _)
  rw [hIoi, add_zero] at hle
  exact hpos_open.trans_le hle

/-- **Fixed-index bulk eigenvalue lower bound from LSD**: if Hermitian matrices `A k` have limiting
spectral distribution `F` with `upperSupportEdge F = b` and `p k → ∞`, then for every fixed index
`j : ℕ` and `ε > 0`, `P {(hA k ω).nthEigenvalue j ≤ b - ε} → 0`. -/
theorem tendsto_measure_nthEigenvalue_le_sub_of_lsd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ} {hA : ∀ k ω, (A k ω).IsHermitian}
    {F : Measure ℝ} (hF : IsCompactNonnegProbMeasure F)
    (hLSD : HasLimitingSpectralDistributionInProb P hA F)
    {b : ℝ} (hb : upperSupportEdge F = b) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | (hA k ω).nthEigenvalue j ≤ b - ε}) atTop (𝓝 0) := by
  have := hF.isProbabilityMeasure
  obtain ⟨t, ht_mem, ht_zero⟩ := exists_atom_free_in_Ioo' F (a := b - ε) (b := b - ε / 2)
    (by linarith)
  set δ : ℝ := (F (Ioc (b - ε / 2) b)).toReal
  have hδ_pos : 0 < δ := ENNReal.toReal_pos
    (hb ▸ pos_Ioc_upperSupportEdge' hF (half_pos hε)).ne' (measure_ne_top F _)
  have hFt_le : cdf F t ≤ 1 - δ := by
    rw [cdf_eq_real, Measure.real]
    have hdisj : Disjoint (Iic t) (Ioc (b - ε / 2) b) :=
      Set.disjoint_left.mpr fun _ (hx1 : _ ≤ t) hx2 ↦ by linarith [ht_mem.2, hx2.1]
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top <|
      (measure_union hdisj measurableSet_Ioc (μ := F)).symm.trans_le
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    rw [ENNReal.toReal_add (measure_ne_top F _) (measure_ne_top F _), ENNReal.toReal_one] at hreal
    linarith
  have hcdf_lim := tendstoInMeasure_iff_norm.mp
    (((hasLimitingSpectralDistributionInProb_iff ..).mp hLSD).2 t ht_zero) (δ / 3) (by positivity)
  have hdiv_small : ∀ᶠ k in atTop, (j : ℝ) / (p k : ℝ) < δ / 2 := by
    have h0 : Tendsto (fun k ↦ (j : ℝ) / (p k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
    filter_upwards [Metric.tendsto_nhds.mp h0 (δ / 2) (half_pos hδ_pos)] with k hk
    rw [Real.dist_eq, sub_zero] at hk; exact (le_abs_self _).trans_lt hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcdf_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hp.eventually_gt_atTop j, hdiv_small] with k hjp hdiv
  have hjp_card : j < Fintype.card (Fin (p k)) := by simpa using hjp
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have hcdf_ge := one_sub_div_le_cdf_spectralMeasure_of_nthEigenvalue_le' (hA k ω) hjp_card
    (t := t) (hω.trans ht_mem.1.le)
  rw [Fintype.card_fin] at hcdf_ge
  exact (show δ / 3 ≤ cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) t - cdf F t by
    linarith).trans (le_abs_self _)

end LiftedLSDAndLowerBound

end

end ProbabilityTheory
