module

public import PaperLib.Probability.RandomMatrixUniversality.DeformedGueBootstrap
public import PaperLib.Probability.RandomMatrixUniversality.GlobalWasserstein

/-!
# Deformed GUE Coarse Bulk Rigidity and Local Law

This module combines the uniform short-time Stieltjes comparison
(`deformed_gue_stieltjes_uniform`) with the two-measure Helffer--Sjöstrand comparison
(`hs_diff_le_of_stieltjes`) and classical semicircle CDF comparison
(`abs_classical_cdf_sub_semicircle_le`) to prove `deformed_gue_local_law_and_rigidity`:

For every `κ' ∈ (0, 1 / 2)` and `D > 0`, there exist `N₀ ≥ 1` and `C_b ≥ 2` such that for all
`N ≥ N₀`, every monotone bounded bulk-rigid vector `d : Fin N → ℝ` (rigidity `N ^ (-1 + 1 / 200)`
on `[κ'/4 · N, (1 - κ'/4) · N]`), and every `u ∈ [0, N ^ (-1 + 1 / 80)]`, the deformed GUE
matrix `M(g) = matrixOUMix u (diagReal d) g` simultaneously satisfies:
1. Spectral radius bound `|eigAsc M i| ≤ 7 / 2` for all `i : Fin N`;
2. Coarse bulk rigidity `|eigAsc M i - semicircleClassicalLocation N i.rev| ≤ N ^ (-1 + 1 / 45)`
   for all `i` with `(κ' / 2) N ≤ i + 1 ≤ (1 - κ' / 2) N`;
3. Uniform bulk Stieltjes bound `‖m_M(z)‖ ≤ C_b` on `|z.re| ≤ -semicircleQuantile (5 * κ' / 16)`
   and `N ^ (-1 + 1 / 50) ≤ z.im ≤ 1`,
outside an event of probability at most `N ^ (-D)`.
-/

open Complex Filter Function MeasureTheory Matrix PaperLib.Probability ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Topology

public section

noncomputable section

namespace ProbabilityTheory

private lemma exists_nat_rpow_le_dgr {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

private lemma exists_nat_log_le_rpow_dgr {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Real.log (N : ℝ) ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_nat_rpow_le_dgr (C := (2 / δ) ^ 2) (δ := δ) (by positivity) hδ
  refine ⟨N₀, hN₀1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hN₀1.trans hN)
  have hlog_le : Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (δ / 2))
    rw [Real.log_rpow hN_pos] at h1
    have h2 : (δ / 2) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / δ)
    have hl : (2 / δ) * ((δ / 2) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
      field_simp [hδ.ne']
    linarith
  have hC : 2 / δ ≤ (N : ℝ) ^ (δ / 2) := by
    have hsq := hN₀ N hN
    have hpow : ((N : ℝ) ^ (δ / 2)) ^ 2 = (N : ℝ) ^ δ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
    rw [← hpow] at hsq
    nlinarith [Real.rpow_pos_of_pos hN_pos (δ / 2)]
  calc Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := hlog_le
    _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (N : ℝ) ^ δ := by rw [← Real.rpow_add hN_pos]; congr 1; ring

private lemma cdf_semicircle_sub_ge_of_Icc_dgr {κ a b : ℝ}
    (ha : -2 + κ ≤ a) (hb : b ≤ 2 - κ) (hab : a ≤ b) :
    stdSemicircleDensity (2 - κ) * (b - a) ≤
      cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x :=
    fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_stdSemicircleDensity.intervalIntegrable a b)]
  calc stdSemicircleDensity (2 - κ) * (b - a)
      = ∫ _x in a..b, stdSemicircleDensity (2 - κ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in a..b, stdSemicircleDensity x := by
          refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (continuous_stdSemicircleDensity.intervalIntegrable a b) fun x hx ↦ ?_
          rw [stdSemicircleDensity_def, stdSemicircleDensity_def]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
          have h1 : |x| ≤ 2 - κ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have h2 : |x| ^ 2 ≤ (2 - κ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2; linarith

private lemma cdf_semicircle_sub_le_dgr {a b : ℝ} (hab : a ≤ b) :
    cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a ≤ (b - a) / Real.pi := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x :=
    fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_stdSemicircleDensity.intervalIntegrable a b)]
  calc ∫ x in a..b, stdSemicircleDensity x
      ≤ ∫ _x in a..b, Real.pi⁻¹ :=
        intervalIntegral.integral_mono_on hab
          (continuous_stdSemicircleDensity.intervalIntegrable a b) intervalIntegrable_const
          fun x _ ↦ stdSemicircleDensity_le_inv_pi x
    _ = (b - a) / Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

private lemma integral_hsTest_spectralMeasure {N : ℕ} [Nonempty (Fin N)]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (E η : ℝ) :
    ∫ lam, hsTest E η lam ∂(A.spectralMeasure hA : Measure ℝ) =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, hsTest E η (eigAsc A hA i) := by
  rw [Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀, smul_eq_mul]
  have hcard : ((Fintype.card (Fin N) : ℕ) : ℝ) = (N : ℝ) := by simp
  rw [hcard]
  congr 1
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
  exact (Fintype.sum_equiv e (fun i ↦ hsTest E η (eigAsc A hA i))
    (fun j ↦ hsTest E η (hA.eigenvalues₀ j)) fun _ ↦ rfl).symm

/-- Deterministic sandwich bounding `|F_A(E) - F_sc(E)|` on `[q_lo, -q_lo]` from a two-measure
Stieltjes comparison against `diagReal d_u`. -/
private lemma bulk_counting_error_of_deformed_stieltjes {N : ℕ} [Nonempty (Fin N)] (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {d_u : Fin N → ℝ} (hdu_mono : Monotone d_u)
    {κ' q_in' q_mid q_lo r₀ t₁ δ_u C_κ C_st : ℝ}
    (hκ'_pos : 0 < κ') (hκ'_half : κ' < 1 / 2)
    (hq_in' : q_in' = semicircleQuantile (9 * κ' / 32))
    (hq_mid : q_mid = semicircleQuantile (5 * κ' / 16))
    (hq_lo : q_lo = semicircleQuantile (3 * κ' / 8))
    (hr₀_pos : 0 < r₀) (hr₀_quarter : r₀ ≤ 1 / 4)
    (ht₁_pos : 0 < t₁) (hδu_pos : 0 < δ_u)
    (hCκ_nn : 0 ≤ C_κ) (hCst_nn : 0 ≤ C_st)
    (h64κ : 64 / κ' ≤ (N : ℝ))
    (hr₀_gap : r₀ ≤ q_lo - q_mid)
    (hδr_gap : δ_u + r₀ < q_lo - q_in')
    (hA_rad : ∀ i : Fin N, |eigAsc A hA i| ≤ 7 / 2)
    (hdu_rad : ∀ i : Fin N, |d_u i| ≤ 7 / 2)
    (hdu_rig : ∀ i : Fin N, (κ' / 4) * (N : ℝ) ≤ (i.val : ℝ) + 1 →
      (i.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |d_u i - semicircleClassicalLocation N i.rev| ≤ δ_u)
    (hloc : ∀ z : ℂ, |z.re| ≤ 4 → r₀ ≤ z.im → z.im ≤ 1 →
      ((z.re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ z.im) ∨ |z.re| ≤ -q_mid) →
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i - diagStieltjes d_u z‖ ≤ C_st * t₁ / z.im ∧
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i‖ ≤ 2 * C_κ)
    (hdu_st : ∀ z : ℂ, r₀ ≤ z.im → z.im ≤ 1 →
      ((z.re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ z.im) ∨ |z.re| ≤ -q_mid) →
      ‖diagStieltjes d_u z‖ ≤ 2 * C_κ) :
    ∀ E ∈ Icc q_lo (-q_lo),
      |((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) / (N : ℝ) -
        cdf (semicircleReal 0 1) E| ≤
        (90 * C_κ * r₀ + 2 * C_st * t₁ + 2 * C_st * t₁ * Real.log (r₀⁻¹) + 32 * C_st * t₁) /
          Real.pi + (r₀ + δ_u) / Real.pi + 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu_in' : 9 * κ' / 32 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_mid : 5 * κ' / 16 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_lo : 3 * κ' / 8 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq_half : semicircleQuantile (1 / 2) = 0 := by
    have h := semicircleQuantile_one_sub hu_half; norm_num at h; linarith
  have hq_in'_lt_mid : q_in' < q_mid := by
    rw [hq_in', hq_mid]; exact strictMonoOn_semicircleQuantile hu_in' hu_mid (by linarith)
  have hq_mid_lt_lo : q_mid < q_lo := by
    rw [hq_mid, hq_lo]; exact strictMonoOn_semicircleQuantile hu_mid hu_lo (by linarith)
  have hq_lo_neg : q_lo < 0 := by
    rw [hq_lo, ← hq_half]; exact strictMonoOn_semicircleQuantile hu_lo hu_half (by linarith)
  have hq_mid_mem : q_mid ∈ Ioo (-2 : ℝ) 2 := by
    rw [hq_mid]; exact semicircleQuantile_mem_Ioo hu_mid
  let μ : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
  let ν : Measure ℝ := ((diagReal d_u).spectralMeasure (isHermitian_diagReal d_u) : Measure ℝ)
  let γ : Fin N → ℝ := fun i ↦ semicircleClassicalLocation N i.rev
  let err_hs : ℝ :=
    (90 * C_κ * r₀ + 2 * C_st * t₁ + 2 * C_st * t₁ * Real.log (r₀⁻¹) + 32 * C_st * t₁) / Real.pi
  have hmμ_eq (z : ℂ) (hz : 0 < z.im) :
      resolventTransform μ z = ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i := by
    have hspec : z ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (show RCLike.im z ≠ 0 from hz.ne')
    rw [Matrix.resolventTransform_spectralMeasure A hA hspec, Fintype.card_fin, Matrix.trace]; rfl
  have hmν_eq (z : ℂ) (hz : 0 < z.im) :
      resolventTransform ν z = diagStieltjes d_u z :=
    resolventTransform_spectralMeasure_diagReal d_u hz
  -- Step 1: Two-measure Helffer--Sjöstrand comparison for `E' ∈ [q_lo - r₀, -q_lo]`.
  have hhs (E' : ℝ) (hE'1 : q_lo - r₀ ≤ E') (hE'2 : E' ≤ -q_lo) :
      |∫ lam, hsTest E' r₀ lam ∂μ - ∫ lam, hsTest E' r₀ lam ∂ν| ≤ err_hs := by
    have hE'lo : -2 ≤ E' := by linarith [hq_mid_mem.1]
    have hE'hi : E' ≤ 2 := by linarith [hq_mid_mem.1, hq_mid_lt_lo]
    have hreg_x : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + r₀) →
        |x| ≤ 4 ∧ ((x ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ |x| ≤ -q_mid) := fun x hx ↦ by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, Or.inl ⟨h1.le, h2.le⟩⟩
      · have hx_mid : |x| ≤ -q_mid := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨abs_le.mpr ⟨by linarith [hq_mid_mem.1], by linarith [hq_mid_mem.1]⟩, Or.inr hx_mid⟩
    have hμ_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + r₀) →
        (resolventTransform μ (⟨x, r₀⟩ : ℂ)).im ≤ 2 * C_κ := fun x hx ↦ by
      rw [hmμ_eq _ hr₀_pos]
      have hr := hreg_x x hx
      have hreg : ((⟨x, r₀⟩ : ℂ).re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ (⟨x, r₀⟩ : ℂ).im) ∨
          |(⟨x, r₀⟩ : ℂ).re| ≤ -q_mid := by
        rcases hr.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      have hbd := (hloc (⟨x, r₀⟩ : ℂ) hr.1 le_rfl (hr₀_quarter.trans (by norm_num)) hreg).2
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hbd
    have hν_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + r₀) →
        (resolventTransform ν (⟨x, r₀⟩ : ℂ)).im ≤ 2 * C_κ := fun x hx ↦ by
      rw [hmν_eq _ hr₀_pos]
      have hr := hreg_x x hx
      have hreg : ((⟨x, r₀⟩ : ℂ).re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ (⟨x, r₀⟩ : ℂ).im) ∨
          |(⟨x, r₀⟩ : ℂ).re| ≤ -q_mid := by
        rcases hr.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      have hbd := hdu_st (⟨x, r₀⟩ : ℂ) le_rfl (hr₀_quarter.trans (by norm_num)) hreg
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hbd
    have hΔ₀ : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + r₀) →
        ‖resolventTransform μ (⟨x, r₀⟩ : ℂ) - resolventTransform ν (⟨x, r₀⟩ : ℂ)‖ ≤
          C_st * t₁ / r₀ := fun x hx ↦ by
      rw [hmμ_eq _ hr₀_pos, hmν_eq _ hr₀_pos]
      have hr := hreg_x x hx
      have hreg : ((⟨x, r₀⟩ : ℂ).re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ (⟨x, r₀⟩ : ℂ).im) ∨
          |(⟨x, r₀⟩ : ℂ).re| ≤ -q_mid := by
        rcases hr.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      exact (hloc (⟨x, r₀⟩ : ℂ) hr.1 le_rfl (hr₀_quarter.trans (by norm_num)) hreg).1
    have hΔ₁ : ∀ x y, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + r₀) → r₀ ≤ y → y ≤ 1 →
        ‖resolventTransform μ (⟨x, y⟩ : ℂ) - resolventTransform ν (⟨x, y⟩ : ℂ)‖ ≤
          C_st * t₁ / y := fun x y hx hy1 hy2 ↦ by
      have hy_pos : 0 < y := lt_of_lt_of_le hr₀_pos hy1
      rw [hmμ_eq _ hy_pos, hmν_eq _ hy_pos]
      have hr := hreg_x x hx
      have hreg : ((⟨x, y⟩ : ℂ).re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ (⟨x, y⟩ : ℂ).im) ∨
          |(⟨x, y⟩ : ℂ).re| ≤ -q_mid := by
        rcases hr.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      exact (hloc (⟨x, y⟩ : ℂ) hr.1 hy1 hy2 hreg).1
    have hΔ_mac : ∀ x y, |x| ≤ 4 → (1 / 2 : ℝ) ≤ y → y ≤ 1 →
        ‖resolventTransform μ (⟨x, y⟩ : ℂ) - resolventTransform ν (⟨x, y⟩ : ℂ)‖ ≤
          2 * C_st * t₁ := fun x y hx hy1 hy2 ↦ by
      have hy_pos : 0 < y := by linarith
      rw [hmμ_eq _ hy_pos, hmν_eq _ hy_pos]
      have h1 := (hloc (⟨x, y⟩ : ℂ) hx (hr₀_quarter.trans (by linarith)) hy2
        (Or.inr (Or.inl hy1))).1
      refine h1.trans ?_
      rw [div_le_iff₀ hy_pos]
      have hnn : 0 ≤ C_st * t₁ := mul_nonneg hCst_nn ht₁_pos.le
      nlinarith only [hy1, hnn]
    have hres := hs_diff_le_of_stieltjes hE'lo hE'hi hr₀_pos hr₀_quarter
      (by positivity : 0 ≤ 2 * C_κ) (by positivity : 0 ≤ C_st * t₁ / r₀)
      (by positivity : 0 ≤ C_st * t₁) (by positivity : 0 ≤ 2 * C_st * t₁)
      hμ_im hν_im hΔ₀ hΔ₁ hΔ_mac
    refine hres.trans_eq ?_
    dsimp only [err_hs]
    congr 1
    have h1 : 2 * r₀ * (C_st * t₁ / r₀) = 2 * C_st * t₁ := by field_simp [hr₀_pos.ne']
    linarith [h1]
  -- Step 2: Counting-function comparison `F_{d_u}(E')` vs `F_sc(E')` on `[q_lo - r₀, -q_lo + r₀]`.
  have hκN : (64 : ℝ) ≤ κ' * (N : ℝ) := by
    have := (div_le_iff₀ hκ'_pos).mp h64κ; linarith
  have hlo_lt : Nat.ceil ((κ' / 4) * (N : ℝ)) - 1 < N := by
    have h1 : (κ' / 4) * (N : ℝ) ≤ (N : ℝ) / 2 := by nlinarith only [hκ'_half, hN_pos]
    have h2 : Nat.ceil ((κ' / 4) * (N : ℝ)) ≤ N := Nat.ceil_le.mpr (by linarith only [h1, hN_pos])
    omega
  let i_lo : Fin N := ⟨Nat.ceil ((κ' / 4) * (N : ℝ)) - 1, hlo_lt⟩
  have hi_lo_val : (i_lo.val : ℝ) + 1 = (Nat.ceil ((κ' / 4) * (N : ℝ)) : ℝ) := by
    have hpos : 1 ≤ Nat.ceil ((κ' / 4) * (N : ℝ)) :=
      Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    dsimp only [i_lo]; rw [Nat.cast_sub hpos]; simp
  have hi_lo_bulk : (κ' / 4) * (N : ℝ) ≤ (i_lo.val : ℝ) + 1 ∧
      (i_lo.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) := by
    rw [hi_lo_val]
    have hlt : (Nat.ceil ((κ' / 4) * (N : ℝ)) : ℝ) < (κ' / 4) * (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    exact ⟨Nat.le_ceil _, by nlinarith only [hlt, hκN, hκ'_half, hN_pos]⟩
  have hγ_lo_le : γ i_lo ≤ q_in' := by
    have hrev_val : (i_lo.rev.val : ℝ) = (N : ℝ) - 1 - (i_lo.val : ℝ) := by
      rw [Fin.val_rev, Nat.cast_sub i_lo.isLt, Nat.cast_succ]; ring
    have hγ_eq : γ i_lo = semicircleQuantile (((i_lo.val : ℝ) + 1 / 2) / (N : ℝ)) := by
      dsimp only [γ]; rw [semicircleClassicalLocation_def, hrev_val]
      congr 1; field_simp [hN_pos.ne']; ring
    rw [hγ_eq, hq_in']
    have hlt : (Nat.ceil ((κ' / 4) * (N : ℝ)) : ℝ) < (κ' / 4) * (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hu_le : ((i_lo.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 9 * κ' / 32 := by
      rw [div_le_iff₀ hN_pos]; linarith only [hi_lo_val, hlt, hκN]
    have hu_mem : ((i_lo.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, lt_of_le_of_lt hu_le hu_in'.2⟩
    exact strictMonoOn_semicircleQuantile.monotoneOn hu_mem hu_in' hu_le
  have hhi_lt : Nat.floor ((1 - κ' / 4) * (N : ℝ)) - 1 < N := by
    have h1 : Nat.floor ((1 - κ' / 4) * (N : ℝ)) ≤ N :=
      Nat.floor_le_of_le (by nlinarith only [hκ'_pos, hN_pos])
    have hpos : 1 ≤ Nat.floor ((1 - κ' / 4) * (N : ℝ)) :=
      Nat.le_floor (by push_cast; nlinarith only [hκN, hκ'_half, hN_pos])
    omega
  let i_hi : Fin N := ⟨Nat.floor ((1 - κ' / 4) * (N : ℝ)) - 1, hhi_lt⟩
  have hi_hi_val : (i_hi.val : ℝ) + 1 = (Nat.floor ((1 - κ' / 4) * (N : ℝ)) : ℝ) := by
    have hpos : 1 ≤ Nat.floor ((1 - κ' / 4) * (N : ℝ)) :=
      Nat.le_floor (by push_cast; nlinarith only [hκN, hκ'_half, hN_pos])
    dsimp only [i_hi]; rw [Nat.cast_sub hpos]; simp
  have hi_hi_bulk : (κ' / 4) * (N : ℝ) ≤ (i_hi.val : ℝ) + 1 ∧
      (i_hi.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) := by
    rw [hi_hi_val]
    have hfl1 : (1 - κ' / 4) * (N : ℝ) - 1 < (Nat.floor ((1 - κ' / 4) * (N : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - κ' / 4) * (N : ℝ))]
    exact ⟨by nlinarith only [hfl1, hκN, hκ'_half, hN_pos],
      Nat.floor_le (by nlinarith only [hκN, hκ'_half, hN_pos])⟩
  have hγ_hi_ge : -q_in' ≤ γ i_hi := by
    have hrev_val : (i_hi.rev.val : ℝ) = (N : ℝ) - 1 - (i_hi.val : ℝ) := by
      rw [Fin.val_rev, Nat.cast_sub i_hi.isLt, Nat.cast_succ]; ring
    have hγ_eq : γ i_hi = semicircleQuantile (((i_hi.val : ℝ) + 1 / 2) / (N : ℝ)) := by
      dsimp only [γ]; rw [semicircleClassicalLocation_def, hrev_val]
      congr 1; field_simp [hN_pos.ne']; ring
    rw [hγ_eq, hq_in', ← semicircleQuantile_one_sub hu_in']
    have hfl1 : (1 - κ' / 4) * (N : ℝ) - 1 < (Nat.floor ((1 - κ' / 4) * (N : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - κ' / 4) * (N : ℝ))]
    have hu_ge : 1 - 9 * κ' / 32 ≤ ((i_hi.val : ℝ) + 1 / 2) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; linarith only [hi_hi_val, hfl1, hκN]
    have hu_mem : ((i_hi.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by linarith only [hκ'_half]) hu_ge,
        (div_lt_one hN_pos).mpr (by
          have hlt_i : (i_hi.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i_hi.isLt
          linarith only [hlt_i])⟩
    exact strictMonoOn_semicircleQuantile.monotoneOn
      ⟨by linarith only [hκ'_half], by linarith only [hκ'_pos]⟩ hu_mem hu_ge
  have hdu_lo_le : d_u i_lo ≤ q_in' + δ_u := by
    have h1 := (abs_le.mp (hdu_rig i_lo hi_lo_bulk.1 hi_lo_bulk.2)).2
    linarith only [h1, hγ_lo_le]
  have hdu_hi_ge : -q_in' - δ_u ≤ d_u i_hi := by
    have h1 := (abs_le.mp (hdu_rig i_hi hi_hi_bulk.1 hi_hi_bulk.2)).1
    linarith only [h1, hγ_hi_ge]
  have hdu_cdf_up (E' : ℝ) (hE'1 : q_lo - r₀ ≤ E') (hE'2 : E' ≤ -q_lo + r₀) :
      ((Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E').card : ℝ) / (N : ℝ) ≤
        cdf (semicircleReal 0 1) (E' + δ_u) + 1 / (N : ℝ) := by
    have hsub : (Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E') ⊆
        (Finset.univ.filter fun i : Fin N ↦ γ i ≤ E' + δ_u) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h1 : (i.val : ℝ) + 1 < (κ' / 4) * (N : ℝ)
      · have hi_le : i ≤ i_lo := by
          have hlt : (i.val : ℝ) ≤ (i_lo.val : ℝ) := by linarith only [h1, hi_lo_bulk.1]
          exact Fin.le_def.mpr ((Nat.cast_le (α := ℝ)).mp hlt)
        have hγ_le : γ i ≤ q_in' :=
          ((strictAnti_semicircleClassicalLocation N).antitone
            (Fin.rev_le_rev.mpr hi_le)).trans hγ_lo_le
        linarith only [hγ_le, hδr_gap, hE'1, hδu_pos]
      · push Not at h1
        by_cases h2 : (i.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ)
        · have hr := (abs_le.mp (hdu_rig i h1 h2)).1
          linarith only [hi, hr]
        · push Not at h2
          have hi_ge : i_hi ≤ i := by
            have hlt : (i_hi.val : ℝ) ≤ (i.val : ℝ) := by linarith only [h2, hi_hi_bulk.2]
            exact Fin.le_def.mpr ((Nat.cast_le (α := ℝ)).mp hlt)
          have hdu_ge : -q_in' - δ_u ≤ d_u i := hdu_hi_ge.trans (hdu_mono hi_ge)
          linarith only [hi, hdu_ge, hE'2, hδr_gap]
    have hcard_le : ((Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E').card : ℝ) / (N : ℝ) ≤
        ((Finset.univ.filter fun i : Fin N ↦ γ i ≤ E' + δ_u).card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hN_pos.le
    have hcl := (abs_le.mp (abs_classical_cdf_sub_semicircle_le hN (E' + δ_u))).2
    linarith only [hcard_le, hcl]
  have hdu_cdf_lo (E' : ℝ) (hE'1 : q_lo - r₀ ≤ E') (hE'2 : E' ≤ -q_lo + r₀) :
      cdf (semicircleReal 0 1) (E' - δ_u) - 1 / (N : ℝ) ≤
        ((Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E').card : ℝ) / (N : ℝ) := by
    have hsub : (Finset.univ.filter fun i : Fin N ↦ γ i ≤ E' - δ_u) ⊆
        (Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E') := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h1 : (i.val : ℝ) + 1 < (κ' / 4) * (N : ℝ)
      · have hi_le : i ≤ i_lo := by
          have hlt : (i.val : ℝ) ≤ (i_lo.val : ℝ) := by linarith only [h1, hi_lo_bulk.1]
          exact Fin.le_def.mpr ((Nat.cast_le (α := ℝ)).mp hlt)
        have hdu_le : d_u i ≤ q_in' + δ_u := (hdu_mono hi_le).trans hdu_lo_le
        linarith only [hdu_le, hδr_gap, hE'1]
      · push Not at h1
        by_cases h2 : (i.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ)
        · have hr := (abs_le.mp (hdu_rig i h1 h2)).2
          linarith only [hi, hr]
        · push Not at h2
          have hi_ge : i_hi ≤ i := by
            have hlt : (i_hi.val : ℝ) ≤ (i.val : ℝ) := by linarith only [h2, hi_hi_bulk.2]
            exact Fin.le_def.mpr ((Nat.cast_le (α := ℝ)).mp hlt)
          have hγ_ge : -q_in' ≤ γ i :=
            hγ_hi_ge.trans
              ((strictAnti_semicircleClassicalLocation N).antitone (Fin.rev_le_rev.mpr hi_ge))
          linarith only [hi, hγ_ge, hE'2, hδr_gap, hδu_pos]
    have hcard_le : ((Finset.univ.filter fun i : Fin N ↦ γ i ≤ E' - δ_u).card : ℝ) / (N : ℝ) ≤
        ((Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E').card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hN_pos.le
    have hcl := (abs_le.mp (abs_classical_cdf_sub_semicircle_le hN (E' - δ_u))).1
    linarith only [hcard_le, hcl]
  -- Step 3: Sandwich `F_A(E)` via `hsTest` against `ν` and then against `F_{d_u}`.
  intro E ⟨hE1, hE2⟩
  have hElo : -2 ≤ E := by linarith [hq_mid_mem.1, hq_mid_lt_lo]
  have hEmr : -2 ≤ E - r₀ := by linarith [hq_mid_mem.1]
  have hFA_le_hs : ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) / (N : ℝ) ≤
      ∫ lam, hsTest E r₀ lam ∂μ := by
    rw [integral_hsTest_spectralMeasure hA, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ eigAsc A hA i ≤ E), (1 : ℝ) := by simp
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ eigAsc A hA i ≤ E),
            hsTest E r₀ (eigAsc A hA i) :=
          Finset.sum_congr rfl fun i hi ↦
            (hsTest_of_mem_Icc hr₀_pos (by linarith [(abs_le.mp (hA_rad i)).1])
              (Finset.mem_filter.mp hi).2).symm
      _ ≤ ∑ i : Fin N, hsTest E r₀ (eigAsc A hA i) :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hsTest_mem_Icc hElo hr₀_pos).1
  have hhs_le_FA : ∫ lam, hsTest (E - r₀) r₀ lam ∂μ ≤
      ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) / (N : ℝ) := by
    rw [integral_hsTest_spectralMeasure hA, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum : ∑ i : Fin N, hsTest (E - r₀) r₀ (eigAsc A hA i) ≤
        ∑ i : Fin N, if eigAsc A hA i ≤ E then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs with hle
        · exact (hsTest_mem_Icc hEmr hr₀_pos).2
        · push Not at hle; rw [hsTest_of_add_le hEmr hr₀_pos (by linarith)]
    simpa only [Finset.sum_boole] using hsum
  have hν_int (E' : ℝ) :
      ∫ lam, hsTest E' r₀ lam ∂ν = ((N : ℝ)⁻¹) * ∑ i : Fin N, hsTest E' r₀ (d_u i) := by
    rw [integral_hsTest_spectralMeasure (isHermitian_diagReal d_u)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eigAsc_diagReal_of_monotone hdu_mono]
  have hν_le_du : ∫ lam, hsTest E r₀ lam ∂ν ≤
      ((Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E + r₀).card : ℝ) / (N : ℝ) := by
    rw [hν_int, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum : ∑ i : Fin N, hsTest E r₀ (d_u i) ≤
        ∑ i : Fin N, if d_u i ≤ E + r₀ then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs with hle
        · exact (hsTest_mem_Icc hElo hr₀_pos).2
        · push Not at hle; rw [hsTest_of_add_le hElo hr₀_pos (by linarith)]
    simpa only [Finset.sum_boole] using hsum
  have hdu_le_ν : ((Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E - r₀).card : ℝ) / (N : ℝ) ≤
      ∫ lam, hsTest (E - r₀) r₀ lam ∂ν := by
    rw [hν_int, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((Finset.univ.filter fun i : Fin N ↦ d_u i ≤ E - r₀).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ d_u i ≤ E - r₀), (1 : ℝ) := by simp
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ d_u i ≤ E - r₀),
            hsTest (E - r₀) r₀ (d_u i) :=
          Finset.sum_congr rfl fun i hi ↦
            (hsTest_of_mem_Icc hr₀_pos (by linarith [(abs_le.mp (hdu_rad i)).1])
              (Finset.mem_filter.mp hi).2).symm
      _ ≤ ∑ i : Fin N, hsTest (E - r₀) r₀ (d_u i) :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hsTest_mem_Icc hEmr hr₀_pos).1
  have hhs_up := (abs_le.mp (hhs E (by linarith) hE2)).2
  have hhs_lo := (abs_le.mp (hhs (E - r₀) (by linarith) (by linarith))).1
  have hdu_up := hdu_cdf_up (E + r₀) (by linarith) (by linarith)
  have hdu_lo := hdu_cdf_lo (E - r₀) (by linarith) (by linarith)
  have hlip_up : cdf (semicircleReal 0 1) (E + r₀ + δ_u) - cdf (semicircleReal 0 1) E ≤
      (r₀ + δ_u) / Real.pi := by
    simpa [add_assoc] using cdf_semicircle_sub_le_dgr (a := E) (b := E + (r₀ + δ_u)) (by linarith)
  have hlip_lo : cdf (semicircleReal 0 1) E - cdf (semicircleReal 0 1) (E - r₀ - δ_u) ≤
      (r₀ + δ_u) / Real.pi := by
    have h := cdf_semicircle_sub_le_dgr (a := E - r₀ - δ_u) (b := E) (by linarith)
    rwa [show E - (E - r₀ - δ_u) = r₀ + δ_u by ring] at h
  exact abs_le.mpr ⟨by linarith only [hhs_le_FA, hhs_lo, hdu_le_ν, hdu_lo, hlip_lo],
    by linarith only [hFA_le_hs, hhs_up, hν_le_du, hdu_up, hlip_up]⟩

/-- Deduce bulk eigenvalue rigidity from uniform counting-function bounds on `[q_lo, -q_lo]`. -/
private lemma deformed_rigidity_of_counting {N : ℕ} (hN_ge1 : 1 ≤ N) {κ' r₀ δ_r C_cnt : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hr₀_pos : 0 < r₀) (hδr_pos : 0 < δ_r)
    (hCcnt_pos : 0 < C_cnt) (hκN : 64 ≤ κ' * (N : ℝ))
    (hδr_le_gap : δ_r ≤ semicircleQuantile (7 * κ' / 16) - semicircleQuantile (3 * κ' / 8))
    (hcρ_δr : 2 * C_cnt * r₀ + 1 / (N : ℝ) <
      stdSemicircleDensity (-semicircleQuantile (3 * κ' / 8)) * δ_r)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (hcnt_all : ∀ E ∈ Icc (semicircleQuantile (3 * κ' / 8)) (-semicircleQuantile (3 * κ' / 8)),
      |((Finset.univ.filter fun i : Fin N ↦ eigAsc M hM i ≤ E).card : ℝ) / (N : ℝ) -
        cdf (semicircleReal 0 1) E| ≤ C_cnt * r₀)
    (i : Fin N) (hi_lo : (κ' / 2) * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi_hi : (i.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)) :
    |eigAsc M hM i - semicircleClassicalLocation N i.rev| ≤ δ_r := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ'_half : κ' < 1 / 2 := hκ'.2
  set q_lo : ℝ := semicircleQuantile (3 * κ' / 8)
  set q_in2 : ℝ := semicircleQuantile (7 * κ' / 16)
  have hu_lo : 3 * κ' / 8 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_in2 : 7 * κ' / 16 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq_half : semicircleQuantile (1 / 2) = 0 := by
    have h := semicircleQuantile_one_sub hu_half; norm_num at h; linarith
  have hq_lo_lt_in2 : q_lo < q_in2 := strictMonoOn_semicircleQuantile hu_lo hu_in2 (by linarith)
  have hq_in2_neg : q_in2 < 0 := by
    rw [← hq_half]; exact strictMonoOn_semicircleQuantile hu_in2 hu_half (by linarith)
  have hq_lo_mem : q_lo ∈ Ioo (-2 : ℝ) 2 := semicircleQuantile_mem_Ioo hu_lo
  set κ_sc : ℝ := 2 + q_lo
  have h2_sub_κ : 2 - κ_sc = -q_lo := by dsimp only [κ_sc]; ring
  set γ : ℝ := semicircleClassicalLocation N i.rev
  have hrev_val : (i.rev.val : ℝ) = (N : ℝ) - 1 - (i.val : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub i.isLt, Nat.cast_succ]; ring
  set qidx : ℝ := ((i.val : ℝ) + 1 / 2) / (N : ℝ)
  have hγ_eq : γ = semicircleQuantile qidx := by
    dsimp only [γ, qidx]; rw [semicircleClassicalLocation_def, hrev_val]
    congr 1; field_simp [hN_pos.ne']; ring
  have hu_lo_i : 7 * κ' / 16 ≤ qidx := by
    dsimp only [qidx]; rw [le_div_iff₀ hN_pos]; linarith only [hi_lo, hκN]
  have hu_hi_i : qidx ≤ 1 - 7 * κ' / 16 := by
    dsimp only [qidx]; rw [div_le_iff₀ hN_pos]; linarith only [hi_hi, hκN]
  have hu_mem : qidx ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hγ_lo : q_in2 ≤ γ := by
    rw [hγ_eq]; exact strictMonoOn_semicircleQuantile.monotoneOn hu_in2 hu_mem hu_lo_i
  have hγ_hi : γ ≤ -q_in2 := by
    rw [hγ_eq, ← semicircleQuantile_one_sub hu_in2]
    exact strictMonoOn_semicircleQuantile.monotoneOn hu_mem ⟨by linarith, by linarith⟩ hu_hi_i
  have hcdf_γ : cdf (semicircleReal 0 1) γ = qidx := by
    rw [hγ_eq, cdf_semicircleQuantile hu_mem]
  set E_up : ℝ := γ + δ_r
  set E_lo : ℝ := γ - δ_r
  have hE_up_mem : E_up ∈ Icc q_lo (-q_lo) :=
    ⟨by linarith [hq_lo_lt_in2, hδr_pos], by linarith [hδr_le_gap]⟩
  have hE_lo_mem : E_lo ∈ Icc q_lo (-q_lo) :=
    ⟨by linarith [hδr_le_gap], by linarith [hq_lo_lt_in2, hδr_pos]⟩
  have hhalf : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by ring
  have hcdf_up : qidx + C_cnt * r₀ + 1 / (2 * (N : ℝ)) < cdf (semicircleReal 0 1) E_up := by
    have h1 := cdf_semicircle_sub_ge_of_Icc_dgr (κ := κ_sc)
      (by linarith [hE_up_mem.1, h2_sub_κ]) (by linarith [hE_up_mem.2, h2_sub_κ])
      (by linarith : γ ≤ E_up)
    have hsub : E_up - γ = δ_r := by dsimp only [E_up]; ring
    rw [hsub, hcdf_γ, h2_sub_κ] at h1
    linarith only [h1, hcρ_δr, hhalf, show (0 : ℝ) < C_cnt * r₀ by positivity,
      show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  have hcdf_lo : cdf (semicircleReal 0 1) E_lo < qidx - C_cnt * r₀ - 1 / (2 * (N : ℝ)) := by
    have h1 := cdf_semicircle_sub_ge_of_Icc_dgr (κ := κ_sc)
      (by linarith [hE_lo_mem.1, h2_sub_κ]) (by linarith [hE_lo_mem.2, h2_sub_κ])
      (by linarith : E_lo ≤ γ)
    have hsub : γ - E_lo = δ_r := by dsimp only [E_lo]; ring
    rw [hsub, hcdf_γ, h2_sub_κ] at h1
    linarith only [h1, hcρ_δr, hhalf, show (0 : ℝ) < C_cnt * r₀ by positivity,
      show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  have hlam_le_up : eigAsc M hM i ≤ E_up := by
    by_contra hgt; push Not at hgt
    have hsub : (Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_up) ⊆ Finset.Iio i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hk ⊢
      by_contra hge; push Not at hge
      exact (hgt.trans_le (monotone_eigAsc M hM hge)).not_ge hk
    have hcard_lt : ((Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_up).card : ℝ) ≤
        (i.val : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hdiv : ((Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_up).card : ℝ) / (N : ℝ) ≤
        (i.val : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hcard_lt hN_pos.le
    have hu_sub : qidx - (i.val : ℝ) / (N : ℝ) = 1 / (2 * (N : ℝ)) := by
      dsimp only [qidx]; field_simp [hN_pos.ne']; ring
    have herr : -(C_cnt * r₀) ≤
        ((Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_up).card : ℝ) / (N : ℝ) -
          cdf (semicircleReal 0 1) E_up := (abs_le.mp (hcnt_all E_up hE_up_mem)).1
    linarith only [hdiv, hu_sub, herr, hcdf_up, show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  have hlo_le_lam : E_lo ≤ eigAsc M hM i := by
    by_contra hlt; push Not at hlt
    have hsup : Finset.Iic i ⊆ (Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_lo) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hk ⊢
      exact (monotone_eigAsc M hM hk).trans hlt.le
    have hcard_ge : ((i.val : ℝ) + 1) ≤
        ((Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_lo).card : ℝ) := by
      have hc : i.val + 1 ≤ (Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_lo).card :=
        (by simp : (Finset.Iic i).card = i.val + 1) ▸ Finset.card_le_card hsup
      exact_mod_cast hc
    have hdiv : ((i.val : ℝ) + 1) / (N : ℝ) ≤
        ((Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_lo).card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcard_ge hN_pos.le
    have hu_add : ((i.val : ℝ) + 1) / (N : ℝ) - qidx = 1 / (2 * (N : ℝ)) := by
      dsimp only [qidx]; field_simp [hN_pos.ne']; ring
    have herr : ((Finset.univ.filter fun j : Fin N ↦ eigAsc M hM j ≤ E_lo).card : ℝ) / (N : ℝ) -
          cdf (semicircleReal 0 1) E_lo ≤ C_cnt * r₀ := (abs_le.mp (hcnt_all E_lo hE_lo_mem)).2
    linarith only [hdiv, hu_add, herr, hcdf_lo, show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  exact abs_le.mpr ⟨by linarith only [hlo_le_lam], by linarith only [hlam_le_up]⟩

/-- **Deformed GUE local law and coarse bulk rigidity**:
for every `κ' ∈ (0, 1 / 2)` and `D > 0`, there exist `N₀ ≥ 1` and `C_b ≥ 2` such that for all
`N ≥ N₀`, every monotone bounded bulk-rigid vector `d : Fin N → ℝ` (rigidity `N ^ (-1 + 1 / 200)`
on `[κ'/4 · N, (1 - κ'/4) · N]`), and every `u ∈ [0, N ^ (-1 + 1 / 80)]`, the deformed GUE
matrix `M(g) = matrixOUMix u (diagReal d) g` simultaneously satisfies spectral radius bound
`≤ 7 / 2`, bulk rigidity `|eigAsc M i - semicircleClassicalLocation N i.rev| ≤ N ^ (-1 + 1 / 45)`
for `(κ' / 2) N ≤ i + 1 ≤ (1 - κ' / 2) N`, and uniform bulk Stieltjes bound `‖m_M(z)‖ ≤ C_b` down
to `z.im = N ^ (-1 + 1 / 50)` outside probability `≤ N ^ (-D)`. -/
theorem deformed_gue_local_law_and_rigidity {κ' D : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∃ C_b : ℝ, 1 ≤ N₀ ∧ 2 ≤ C_b ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (d : Fin N → ℝ), Monotone d → (∀ i : Fin N, |d i| ≤ 3) →
        (∀ i : Fin N, (κ' / 4) * (N : ℝ) ≤ (i.val : ℝ) + 1 →
          (i.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
          |d i - semicircleClassicalLocation N i.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) →
        ∀ (u : ℝ), 0 ≤ u → u ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) →
          (gaussianMatrixMeasure N).real {g | ¬ (
            (∀ i : Fin N,
              |eigAsc (matrixOUMix u (diagReal d) g)
                (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) i| ≤ 7 / 2) ∧
            (∀ i : Fin N,
              (κ' / 2) * (N : ℝ) ≤ (i.val : ℝ) + 1 →
              (i.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
              |eigAsc (matrixOUMix u (diagReal d) g)
                (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) i -
                semicircleClassicalLocation N i.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 45)) ∧
            (∀ z : ℂ, |z.re| ≤ -semicircleQuantile (5 * κ' / 16) →
              (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) ≤ z.im → z.im ≤ 1 →
              ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (matrixOUMix u (diagReal d) g - z • 1)⁻¹ i i‖ ≤
                C_b))} ≤ (N : ℝ) ^ (-D) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ'_half : κ' < 1 / 2 := hκ'.2
  set q_in' : ℝ := semicircleQuantile (9 * κ' / 32)
  set q_mid : ℝ := semicircleQuantile (5 * κ' / 16)
  set q_lo : ℝ := semicircleQuantile (3 * κ' / 8)
  set q_in2 : ℝ := semicircleQuantile (7 * κ' / 16)
  have hu_in' : 9 * κ' / 32 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_mid : 5 * κ' / 16 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_lo : 3 * κ' / 8 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_in2 : 7 * κ' / 16 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq_half : semicircleQuantile (1 / 2) = 0 := by
    have h := semicircleQuantile_one_sub hu_half; norm_num at h; linarith
  have hq_in'_lt_mid : q_in' < q_mid := strictMonoOn_semicircleQuantile hu_in' hu_mid (by linarith)
  have hq_mid_lt_lo : q_mid < q_lo := strictMonoOn_semicircleQuantile hu_mid hu_lo (by linarith)
  have hq_lo_lt_in2 : q_lo < q_in2 := strictMonoOn_semicircleQuantile hu_lo hu_in2 (by linarith)
  have hq_in2_neg : q_in2 < 0 := by
    rw [← hq_half]; exact strictMonoOn_semicircleQuantile hu_in2 hu_half (by linarith)
  have hq_lo_mem : q_lo ∈ Ioo (-2 : ℝ) 2 := semicircleQuantile_mem_Ioo hu_lo
  set κ_sc : ℝ := 2 + q_lo
  have hκ_sc_pos : 0 < κ_sc := by dsimp only [κ_sc]; linarith [hq_lo_mem.1]
  have hκ_sc_lt2 : κ_sc < 2 := by dsimp only [κ_sc]; linarith [hq_lo_lt_in2, hq_in2_neg]
  set cρ : ℝ := stdSemicircleDensity (2 - κ_sc)
  have hcρ_pos : 0 < cρ := stdSemicircleDensity_pos_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨N1, C_κ1, C_st, hN1_ge1, hCκ1_ge2, hCst_pos, hN1⟩ :=
    deformed_gue_stieltjes_uniform hκ' hD
  obtain ⟨N2a, _hN2a_ge1, hN2a⟩ := exists_nat_rpow_le_dgr (C := 36) (δ := 3 / 400)
    (by norm_num) (by norm_num)
  obtain ⟨N2b, _hN2b_ge1, hN2b⟩ := exists_nat_rpow_le_dgr (C := 8 / (q_mid - q_in')) (δ := 79 / 80)
    (by positivity) (by norm_num)
  let N2 : ℕ := max N2a N2b
  set C_κ : ℝ := max C_κ1 (6 + 3 / (q_mid - q_in'))
  have hCκ_ge2 : 2 ≤ C_κ := hCκ1_ge2.trans (le_max_left _ _)
  set C_b : ℝ := 2 * C_κ
  have hCb_ge2 : 2 ≤ C_b := by dsimp only [C_b]; linarith
  set C_cnt : ℝ := (90 * C_κ + 40 * C_st + 6) / Real.pi + 1
  have hCcnt_pos : 0 < C_cnt := by positivity
  obtain ⟨N3, hN3_ge1, hN3⟩ := exists_nat_rpow_le_dgr (C := 64 / κ') (δ := 1)
    (by positivity) zero_lt_one
  obtain ⟨N4, hN4_ge1, hN4⟩ := exists_nat_rpow_le_dgr
    (C := max 4 (max (1 / (q_lo - q_mid)) (6 / (q_lo - q_in')))) (δ := 49 / 50)
    (by positivity) (by norm_num)
  obtain ⟨N5, hN5_ge1, hN5⟩ := exists_nat_rpow_le_dgr (C := 1 / (q_in2 - q_lo)) (δ := 44 / 45)
    (by positivity) (by norm_num)
  obtain ⟨N6, hN6_ge1, hN6⟩ := exists_nat_log_le_rpow_dgr (δ := 3 / 400) (by norm_num)
  obtain ⟨N7, hN7_ge1, hN7⟩ := exists_nat_rpow_le_dgr (C := 4 * C_cnt / cρ) (δ := 1 / 450)
    (by positivity) (by norm_num)
  refine ⟨max N1 (max N2 (max N3 (max N4 (max N5 (max N6 N7))))), C_b,
    hN1_ge1.trans (le_max_left _ _), hCb_ge2,
    fun N hN d hd_mono hd_bd hd_rig u hu0 hu1 ↦ ?_⟩
  have hg1 : N1 ≤ N := (le_max_left _ _).trans hN
  have hg2 : N2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hg3 : N3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hg4 : N4 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hg5 : N5 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hg6 : N6 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans hN
  have hg7 : N7 ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans hN
  have hN_ge1 : 1 ≤ N := hN1_ge1.trans hg1
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  set r₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 50)
  set t₁ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 80)
  set δ_u : ℝ := 4 * t₁
  set δ_r : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 45)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hN_pos _
  have ht₁_pos : 0 < t₁ := Real.rpow_pos_of_pos hN_pos _
  have hδu_pos : 0 < δ_u := by positivity
  have hδr_pos : 0 < δ_r := Real.rpow_pos_of_pos hN_pos _
  have ht₁_le_r₀ : t₁ ≤ r₀ := Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
  have hinv_r₀ : r₀⁻¹ = (N : ℝ) ^ ((49 : ℝ) / 50) := by
    dsimp only [r₀]
    rw [show (-(1 : ℝ) + 1 / 50 : ℝ) = -((49 : ℝ) / 50) by norm_num, Real.rpow_neg hN_pos.le,
      inv_inv]
  have hN4_bd := hN4 N hg4
  have hr₀_le_inv (c : ℝ) (hc_pos : 0 < c) (hc_le : c ≤ (N : ℝ) ^ ((49 : ℝ) / 50)) :
      r₀ ≤ c⁻¹ := by
    have h1 := inv_anti₀ hc_pos hc_le
    rwa [← hinv_r₀, inv_inv] at h1
  have hr₀_quarter : r₀ ≤ 1 / 4 := by
    simpa [one_div] using hr₀_le_inv 4 (by norm_num) ((le_max_left _ _).trans hN4_bd)
  have hr₀_gap : r₀ ≤ q_lo - q_mid := by
    have h1 := hr₀_le_inv (1 / (q_lo - q_mid)) (by positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hN4_bd)
    simpa [one_div] using h1
  have hδr_gap : δ_u + r₀ < q_lo - q_in' := by
    have hpos : 0 < q_lo - q_in' := by linarith [hq_in'_lt_mid, hq_mid_lt_lo]
    have h1 := hr₀_le_inv (6 / (q_lo - q_in')) (div_pos (by norm_num) hpos)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hN4_bd)
    have h2 : 6 * r₀ ≤ q_lo - q_in' := by
      rw [inv_div] at h1
      linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mp h1]
    dsimp only [δ_u]
    linarith [ht₁_le_r₀, hr₀_pos]
  have hδr_le_gap : δ_r ≤ q_in2 - q_lo := by
    have h1 := hN5 N hg5
    have hinv : δ_r = ((N : ℝ) ^ ((44 : ℝ) / 45))⁻¹ := by
      dsimp only [δ_r]
      rw [show (-(1 : ℝ) + 1 / 45 : ℝ) = -((44 : ℝ) / 45) by norm_num, Real.rpow_neg hN_pos.le]
    rw [hinv]
    have h2 := inv_anti₀ (by positivity : 0 < 1 / (q_in2 - q_lo)) h1
    simpa [one_div] using h2
  have hlog_t₁_le_r₀ : t₁ * Real.log (r₀⁻¹) ≤ r₀ := by
    rw [hinv_r₀, Real.log_rpow hN_pos]
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_real
    have h1 : (49 : ℝ) / 50 * Real.log (N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 400) := by
      linarith [hN6 N hg6]
    calc t₁ * ((49 : ℝ) / 50 * Real.log (N : ℝ))
        ≤ t₁ * (N : ℝ) ^ ((3 : ℝ) / 400) := mul_le_mul_of_nonneg_left h1 ht₁_pos.le
      _ = r₀ := by
          dsimp only [t₁, r₀]; rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have h1N_le_r₀ : 1 / (N : ℝ) ≤ r₀ := by
    rw [one_div, ← Real.rpow_neg_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
  have h64κ : 64 / κ' ≤ (N : ℝ) := by simpa only [Real.rpow_one] using hN3 N hg3
  have hκN : (64 : ℝ) ≤ κ' * (N : ℝ) := by
    have := (div_le_iff₀ hκ'_pos).mp h64κ; linarith
  have hu_le1 : u ≤ 1 := hu1.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1_real (by norm_num))
  have hsqrt_le1 : Real.sqrt (1 - u) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have h1sub : 1 - Real.sqrt (1 - u) ≤ u := by
    have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (1 - u), hsqrt_le1]
  set d_u : Fin N → ℝ := fun i ↦ Real.sqrt (1 - u) * d i
  have hdu_mono : Monotone d_u := fun a b hab ↦
    mul_le_mul_of_nonneg_left (hd_mono hab) (Real.sqrt_nonneg _)
  have hdu_rad : ∀ i : Fin N, |d_u i| ≤ 7 / 2 := fun i ↦ by
    dsimp only [d_u]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := (mul_le_of_le_one_left (abs_nonneg _) hsqrt_le1).trans (hd_bd i)
    linarith
  have hdu_rig : ∀ i : Fin N, (κ' / 4) * (N : ℝ) ≤ (i.val : ℝ) + 1 →
      (i.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |d_u i - semicircleClassicalLocation N i.rev| ≤ δ_u := fun i hlo hhi ↦ by
    have h1 : |d i - semicircleClassicalLocation N i.rev| ≤ t₁ :=
      (hd_rig i hlo hhi).trans (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num))
    have h2 : |d_u i - d i| ≤ 3 * t₁ := by
      have heq : d_u i - d i = -(1 - Real.sqrt (1 - u)) * d i := by dsimp only [d_u]; ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
      exact mul_le_mul (h1sub.trans hu1) (hd_bd i) (abs_nonneg _) ht₁_pos.le |>.trans_eq (by ring)
    have htri := abs_sub_le (d_u i) (d i) (semicircleClassicalLocation N i.rev)
    dsimp only [δ_u]; linarith
  have hdu_st : ∀ z : ℂ, r₀ ≤ z.im → z.im ≤ 1 →
      ((z.re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ z.im) ∨ |z.re| ≤ -q_mid) →
      ‖diagStieltjes d_u z‖ ≤ 2 * C_κ := by
    intro z hz1 _hz2 hreg
    have hδq_pos : 0 < q_mid - q_in' := sub_pos.mpr hq_in'_lt_mid
    have hN_α : 1 ≤ (κ' / 4) * (N : ℝ) := by linarith only [hκN]
    have hN_bulk : 1 ≤ (1 - 2 * (κ' / 4)) * (N : ℝ) := by
      have hN_gt : (128 : ℝ) < (N : ℝ) := by nlinarith only [hκ'_half, hκ'_pos, hκN]
      nlinarith only [hκ'_half, hN_gt]
    have hN_in : 3 / (2 * (N : ℝ)) ≤ 9 * κ' / 32 - κ' / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hκN]
    have hNr₀ : 1 ≤ (N : ℝ) * r₀ := by
      have := mul_le_mul_of_nonneg_left h1N_le_r₀ hN_pos.le
      rw [mul_one_div_cancel hN_pos.ne'] at this
      exact this
    have hδrig_le : (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) ≤ t₁ :=
      Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
    have hδu_r₀ : 8 * (3 * u + (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) ≤ r₀ := by
      have h36 := hN2a N ((le_max_left _ _).trans hg2)
      have hmul := mul_le_mul_of_nonneg_left h36 ht₁_pos.le
      have heq : t₁ * (N : ℝ) ^ ((3 : ℝ) / 400) = r₀ := by
        dsimp only [t₁, r₀]; rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      linarith only [hu1, hδrig_le, hmul, heq, ht₁_pos]
    have hδu_δq : 3 * u + (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) ≤ (q_mid - q_in') / 2 := by
      have hinv : t₁ = ((N : ℝ) ^ ((79 : ℝ) / 80))⁻¹ := by
        dsimp only [t₁]
        rw [show (-(1 : ℝ) + 1 / 80 : ℝ) = -((79 : ℝ) / 80) by norm_num, Real.rpow_neg hN_pos.le]
      have h4t : 4 * t₁ ≤ (q_mid - q_in') / 2 := by
        rw [hinv]
        have hle := inv_anti₀ (by positivity : 0 < 8 / (q_mid - q_in'))
          (hN2b N ((le_max_right _ _).trans hg2))
        calc 4 * ((N : ℝ) ^ ((79 : ℝ) / 80))⁻¹ ≤ 4 * (8 / (q_mid - q_in'))⁻¹ :=
              mul_le_mul_of_nonneg_left hle (by norm_num)
          _ = (q_mid - q_in') / 2 := by field_simp [hδq_pos.ne']; ring
      linarith only [hu1, hδrig_le, h4t]
    have hreg' : (3 + 1 / 2 ≤ |z.re|) ∨ (1 / 2 ≤ z.im) ∨
        (|z.re| ≤ -semicircleQuantile (5 * κ' / 16)) := by
      rcases hreg with ⟨_, hx2⟩ | h2 | h3
      · exact Or.inl (le_abs.mpr (Or.inr (by linarith only [hx2])))
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have h1 := norm_diagStieltjes_deformed_le hN_ge1 hd_mono (by norm_num) hd_bd
      (by linarith only [hκ'_pos] : (0 : ℝ) < κ' / 4)
      (by linarith only [hκ'_pos] : κ' / 4 < 9 * κ' / 32)
      (by linarith only [hκ'_pos] : 9 * κ' / 32 < 5 * κ' / 16)
      (by linarith only [hκ'_half] : 5 * κ' / 16 < 1 / 2)
      (by positivity) hd_rig hu0 hu_le1
      hr₀_pos (by norm_num) (by norm_num) hδq_pos le_rfl hN_α hN_bulk hN_in hNr₀
      hδu_r₀ hδu_δq hz1 hreg'
    have hmax : max (1 / 2 : ℝ)⁻¹ (max (1 / 2 : ℝ)⁻¹ (6 + 3 / (q_mid - q_in'))) =
        6 + 3 / (q_mid - q_in') := by
      have h2le : (1 / 2 : ℝ)⁻¹ ≤ 6 + 3 / (q_mid - q_in') := by
        have : (0 : ℝ) < 3 / (q_mid - q_in') := by positivity
        norm_num; linarith only [this]
      rw [max_eq_right h2le, max_eq_right h2le]
    have h2 : 6 + 3 / (q_mid - q_in') ≤ C_κ := le_max_right _ _
    linarith [h1.trans_eq hmax]
  -- Transfer from the Stieltjes-good event of `deformed_gue_stieltjes_uniform`.
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hN1 N hg1 d hd_mono hd_bd hd_rig u hu0 hu1)
  intro g hg ⟨hA_rad, hloc_raw⟩
  apply hg
  set M := matrixOUMix u (diagReal d) g
  have hM : M.IsHermitian := isHermitian_matrixOUMix u (isHermitian_diagReal d) g
  have hloc : ∀ z : ℂ, |z.re| ≤ 4 → r₀ ≤ z.im → z.im ≤ 1 →
      ((z.re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ z.im) ∨ |z.re| ≤ -q_mid) →
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i - diagStieltjes d_u z‖ ≤ C_st * t₁ / z.im ∧
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i‖ ≤ 2 * C_κ := fun z hx hy1 hy2 hreg ↦ by
    have h1 := hloc_raw z hx hy1 hy2 hreg
    exact ⟨h1.1, h1.2.trans (by linarith [le_max_left C_κ1 (6 + 3 / (q_mid - q_in'))])⟩
  have hcnt_all : ∀ E ∈ Icc q_lo (-q_lo),
      |((Finset.univ.filter fun i : Fin N ↦ eigAsc M hM i ≤ E).card : ℝ) / (N : ℝ) -
        cdf (semicircleReal 0 1) E| ≤ C_cnt * r₀ := fun E hE ↦ by
    have h1 := bulk_counting_error_of_deformed_stieltjes hN_ge1 hM hdu_mono hκ'_pos hκ'_half
      rfl rfl rfl hr₀_pos hr₀_quarter ht₁_pos hδu_pos (by linarith) hCst_pos.le h64κ
      hr₀_gap hδr_gap hA_rad hdu_rad hdu_rig hloc hdu_st E hE
    refine h1.trans ?_
    have hnum : (90 * C_κ * r₀ + 2 * C_st * t₁ + 2 * C_st * t₁ * Real.log (r₀⁻¹) +
        32 * C_st * t₁) + (r₀ + δ_u) ≤ (90 * C_κ + 40 * C_st + 6) * r₀ := by
      have h3 : 2 * C_st * t₁ * Real.log (r₀⁻¹) ≤ 2 * C_st * r₀ := by
        have := mul_le_mul_of_nonneg_left hlog_t₁_le_r₀ (by positivity : 0 ≤ 2 * C_st)
        linarith
      have h4 : 34 * C_st * t₁ ≤ 34 * C_st * r₀ :=
        mul_le_mul_of_nonneg_left ht₁_le_r₀ (by positivity)
      dsimp only [δ_u]
      nlinarith only [h3, h4, ht₁_le_r₀, hr₀_pos, hCst_pos]
    have hdiv : ((90 * C_κ * r₀ + 2 * C_st * t₁ + 2 * C_st * t₁ * Real.log (r₀⁻¹) +
        32 * C_st * t₁) + (r₀ + δ_u)) / Real.pi ≤
        ((90 * C_κ + 40 * C_st + 6) / Real.pi) * r₀ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum Real.pi_pos.le
    dsimp only [C_cnt]
    have hadd : (90 * C_κ * r₀ + 2 * C_st * t₁ + 2 * C_st * t₁ * Real.log (r₀⁻¹) +
        32 * C_st * t₁) / Real.pi + (r₀ + δ_u) / Real.pi =
        ((90 * C_κ * r₀ + 2 * C_st * t₁ + 2 * C_st * t₁ * Real.log (r₀⁻¹) +
        32 * C_st * t₁) + (r₀ + δ_u)) / Real.pi := (add_div _ _ _).symm
    linarith [hadd, hdiv, h1N_le_r₀]
  have hcρ_δr : 2 * C_cnt * r₀ + 1 / (N : ℝ) <
      stdSemicircleDensity (-q_lo) * δ_r := by
    have h2_sub_κ : 2 - κ_sc = -q_lo := by dsimp only [κ_sc]; ring
    have hcρ_eq : cρ = stdSemicircleDensity (-q_lo) := by rw [← h2_sub_κ]
    rw [← hcρ_eq]
    have h4 : 4 * C_cnt / cρ ≤ (N : ℝ) ^ ((1 : ℝ) / 450) := hN7 N hg7
    have hmul : r₀ * (N : ℝ) ^ ((1 : ℝ) / 450) = δ_r := by
      dsimp only [r₀, δ_r]; rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hstep : 4 * C_cnt * r₀ ≤ cρ * δ_r := by
      have h1 := (div_le_iff₀ hcρ_pos).mp h4
      have h2 := mul_le_mul_of_nonneg_left h1 hr₀_pos.le
      have h3 : r₀ * ((N : ℝ) ^ ((1 : ℝ) / 450) * cρ) = cρ * δ_r := by
        rw [← mul_assoc, hmul, mul_comm]
      linarith only [h2, h3]
    have h1N_lt : 1 / (N : ℝ) < 2 * C_cnt * r₀ := by
      have hC1 : (1 : ℝ) ≤ C_cnt := by
        dsimp only [C_cnt]
        linarith [show (0 : ℝ) ≤ (90 * C_κ + 40 * C_st + 6) / Real.pi by positivity]
      nlinarith only [h1N_le_r₀, hC1, hr₀_pos]
    linarith only [hstep, h1N_lt]
  refine ⟨hA_rad, fun i hi_lo hi_hi ↦
    deformed_rigidity_of_counting hN_ge1 hκ' hr₀_pos hδr_pos hCcnt_pos hκN hδr_le_gap hcρ_δr
      hM hcnt_all i hi_lo hi_hi, fun z hz_re hy1 hy2 ↦ ?_⟩
  have hq_mid_mem : q_mid ∈ Ioo (-2 : ℝ) 2 := semicircleQuantile_mem_Ioo hu_mid
  have hz_re4 : |z.re| ≤ 4 := hz_re.trans (by linarith [hq_mid_mem.1])
  exact (hloc z hz_re4 hy1 hy2 (Or.inr (Or.inr hz_re))).2

end ProbabilityTheory

end
