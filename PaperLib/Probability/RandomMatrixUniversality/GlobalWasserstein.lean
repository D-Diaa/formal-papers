module

public import PaperLib.Probability.RandomMatrixUniversality.BeyRigidity
public import PaperLib.Probability.RandomMatrixUniversality.MesoscopicLocalLaw
public import PaperLib.Probability.RandomMatrixUniversality.UnitaryInvariance

/-!
# Two-Measure Helffer--Sjöstrand Comparison and Global Wasserstein-1 Bound

This module establishes:

1. **Generic two-measure Helffer--Sjöstrand comparison** (`hs_diff_le_of_stieltjes`): bounds
   `|∫ hsTest E η dμ - ∫ hsTest E η dν|` for any two finite measures `μ, ν` on `ℝ` in terms of
   Stieltjes transform bounds (reused in `DeformedGueLocalLaw`).
2. **Exact 1D Wasserstein-1 identity and global `W₁` bound**
   (`wasserstein1_eq_integral_cdf_diff`, `abs_classical_cdf_sub_semicircle_le`,
   `wasserstein1_le_of_counting_error`, `global_wasserstein1_uniform`, `global_wasserstein1_gue`):
   proves `(N : ℝ)⁻¹ * ∑ i, |eigAsc H i - semicircleClassicalLocation N i.rev| ≤ N ^ (-1 / 12)`
   uniformly across generalized Wigner ensembles (and `GUE(N)`) outside probability `N ^ (-D)`.
-/

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Topology

public section

noncomputable section

namespace ProbabilityTheory


private lemma exists_nat_rpow_le_gw {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

private lemma exists_nat_log_le_rpow_gw {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Real.log (N : ℝ) ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_nat_rpow_le_gw (C := (2 / δ) ^ 2) (δ := δ) (by positivity) hδ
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

/-! ### Section 1: Universal generalized-Wigner Schur contraction and mesoscopic local law -/



section TwoMeasureHelfferSjostrand

/-- **Generic two-measure Helffer--Sjöstrand bound**: for any two finite measures `μ, ν` on `ℝ`,
`-2 ≤ E ≤ 2`, and `0 < η ≤ 1 / 4`, given upper bounds `M_im` on `Im m_μ, Im m_ν` at height `η`,
`B₀` on `‖m_μ - m_ν‖` at height `η`, `B₁ / y` on `‖m_μ - m_ν‖` for `y ∈ [η, 1]` on the derivative
support `(-4, -7/2) ∪ (E, E + η)`, and `B_mac` on `[-4, 4] × [1/2, 1]`, we have
`|∫ hsTest E η dμ - ∫ hsTest E η dν| ≤ (45 M_im η + 2 η B₀ + 2 B₁ log(η⁻¹) + 16 B_mac) / π`. -/
theorem hs_diff_le_of_stieltjes {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E η M_im B₀ B₁ B_mac : ℝ}
    (hE1 : -2 ≤ E) (hE2 : E ≤ 2) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (hM_im : 0 ≤ M_im) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (_hB_mac : 0 ≤ B_mac)
    (hμ_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η) →
      (resolventTransform μ (⟨x, η⟩ : ℂ)).im ≤ M_im)
    (hν_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η) →
      (resolventTransform ν (⟨x, η⟩ : ℂ)).im ≤ M_im)
    (hΔ₀ : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η) →
      ‖resolventTransform μ (⟨x, η⟩ : ℂ) - resolventTransform ν (⟨x, η⟩ : ℂ)‖ ≤ B₀)
    (hΔ₁ : ∀ x y, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η) → η ≤ y → y ≤ 1 →
      ‖resolventTransform μ (⟨x, y⟩ : ℂ) - resolventTransform ν (⟨x, y⟩ : ℂ)‖ ≤ B₁ / y)
    (hΔ_mac : ∀ x y, |x| ≤ 4 → (1 / 2 : ℝ) ≤ y → y ≤ 1 →
      ‖resolventTransform μ (⟨x, y⟩ : ℂ) - resolventTransform ν (⟨x, y⟩ : ℂ)‖ ≤ B_mac) :
    |∫ lam, hsTest E η lam ∂μ - ∫ lam, hsTest E η lam ∂ν| ≤
      (45 * M_im * η + 2 * η * B₀ + 2 * B₁ * Real.log (η⁻¹) + 16 * B_mac) / Real.pi := by
  have hη_half : η ≤ 1 / 2 := hη_le.trans (by norm_num)
  let zC (x y : ℝ) : ℂ := ⟨x, y⟩
  have hcont_m {ρ : Measure ℝ} [IsFiniteMeasure ρ] {c d : ℝ} (hc : 0 < c) :
      ContinuousOn (fun p : ℝ × ℝ ↦ resolventTransform ρ (zC p.1 p.2)) (Icc (-4) 4 ×ˢ Icc c d) := by
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    let M : ℝ := ρ.real Set.univ + 1
    refine ⟨min (c / 2) (δ * (c ^ 2 / 2) / M), by positivity, fun q hq hdist ↦ ?_⟩
    have hp2 : c ≤ p.2 := hp.2.1
    have hq2 : c ≤ q.2 := hq.2.1
    have h1 := norm_resolventTransform_sub_le (μ := ρ)
      (z := ⟨q.1, q.2⟩) (w := ⟨p.1, p.2⟩) (by linarith) (by linarith)
    have hnorm_sub : ‖(⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩‖ ≤ Real.sqrt 2 * dist q p := by
      have hre : |q.1 - p.1| ≤ dist q p := le_max_left _ _
      have him : |q.2 - p.2| ≤ dist q p := le_max_right _ _
      rw [Complex.norm_def, Complex.normSq_apply]
      have hsq : (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) ≤ 2 * dist q p ^ 2 := by
        have hr2 : (q.1 - p.1) ^ 2 ≤ dist q p ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
        have hi2 : (q.2 - p.2) ^ 2 ≤ dist q p ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
        nlinarith
      calc Real.sqrt (((⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩).re * ((⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩).re +
            ((⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩).im * ((⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩).im)
          ≤ Real.sqrt (2 * dist q p ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * dist q p := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq dist_nonneg]
    rw [dist_eq_norm]
    have hlt : dist q p < δ * (c ^ 2 / 2) / M := lt_of_lt_of_le hdist (min_le_right _ _)
    have hden : c ^ 2 ≤ |q.2| * |p.2| := by
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; nlinarith
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc ‖resolventTransform ρ (zC q.1 q.2) - resolventTransform ρ (zC p.1 p.2)‖
        ≤ ‖(⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩‖ / (|q.2| * |p.2|) * ρ.real Set.univ := h1
      _ ≤ (2 * dist q p) / (c ^ 2) * M := by
          refine mul_le_mul ?_ (by dsimp only [M]; linarith) measureReal_nonneg (by positivity)
          have hdist_le : ‖(⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩‖ ≤ 2 * dist q p :=
            hnorm_sub.trans (by nlinarith [dist_nonneg (x := q) (y := p)])
          exact div_le_div₀ (by positivity) hdist_le (by positivity) hden
      _ < (2 * (δ * (c ^ 2 / 2) / M)) / (c ^ 2) * M := by
          have hpos : 0 < 2 / c ^ 2 * M := by positivity
          have h1' : (2 * dist q p) / c ^ 2 * M = (2 / c ^ 2 * M) * dist q p := by ring
          have h2' : (2 * (δ * (c ^ 2 / 2) / M)) / c ^ 2 * M =
              (2 / c ^ 2 * M) * (δ * (c ^ 2 / 2) / M) := by ring
          rw [h1', h2']; exact mul_lt_mul_of_pos_left hlt hpos
      _ = δ := by field_simp [(by positivity : c ≠ 0), (by positivity : M ≠ 0)]
  have hcont_re {ρ : Measure ℝ} [IsFiniteMeasure ρ] {c d : ℝ} (hc : 0 < c) :
      ContinuousOn (fun p : ℝ × ℝ ↦ (resolventTransform ρ (zC p.1 p.2)).re)
        (Icc (-4) 4 ×ˢ Icc c d) :=
    Complex.continuous_re.comp_continuousOn (hcont_m hc)
  have hcont_im {ρ : Measure ℝ} [IsFiniteMeasure ρ] {c d : ℝ} (hc : 0 < c) :
      ContinuousOn (fun p : ℝ × ℝ ↦ (resolventTransform ρ (zC p.1 p.2)).im)
        (Icc (-4) 4 ×ˢ Icc c d) :=
    Complex.continuous_im.comp_continuousOn (hcont_m hc)
  have hHS_μ := helffer_sjostrand_measure (μ := μ) hE1 hE2 hη_pos hη_half
  have hHS_ν := helffer_sjostrand_measure (μ := ν) hE1 hE2 hη_pos hη_half
  have hdiff : Real.pi * (∫ lam, hsTest E η lam ∂μ - ∫ lam, hsTest E η lam ∂ν) =
      ((∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
          (-y) * hsTestDeriv2 E η x * (resolventTransform μ (zC x y)).im) -
        (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
          (-y) * hsTestDeriv2 E η x * (resolventTransform ν (zC x y)).im)) +
      η * ((∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform μ (zC x η)).re) -
        (∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform ν (zC x η)).re)) +
      ((∫ y in η..1, ∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform μ (zC x y)).re) -
        (∫ y in η..1, ∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform ν (zC x y)).re)) -
      ((∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform μ (zC x y)).im) -
        (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform ν (zC x y)).im)) := by linarith
  have hf_cont : Continuous (hsTest E η) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTest E η x).continuousAt
  have hf'_cont : Continuous (hsTestDeriv E η) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTestDeriv E η x).continuousAt
  have hf''_cont : Continuous (hsTestDeriv2 E η) := continuous_hsTestDeriv2 E η
  have hcut_cont : Continuous hsCutoff :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_hsCutoff y).continuousAt
  have hT1_each {ρ : Measure ℝ} [IsFiniteMeasure ρ]
      (hρ_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η) →
        (resolventTransform ρ (zC x η)).im ≤ M_im) :
      |∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * (resolventTransform ρ (zC x y)).im| ≤ (45 / 2) * M_im * η := by
    have hinner (y : ℝ) (hy : y ∈ uIoc (0 : ℝ) η) :
        |∫ x in (-4 : ℝ)..4, (-y) * hsTestDeriv2 E η x * (resolventTransform ρ (zC x y)).im| ≤
          (45 / 2) * M_im := by
      rw [uIoc_of_le hη_pos.le] at hy
      have hy_pos : 0 < y := hy.1
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by norm_num : (-4 : ℝ) ≤ 4)
        (f := fun x ↦ (-y) * hsTestDeriv2 E η x * (resolventTransform ρ (zC x y)).im)
      have hc_im_x : ContinuousOn (fun x : ℝ ↦ (resolventTransform ρ (zC x y)).im) (Icc (-4) 4) :=
        (hcont_im (ρ := ρ) (c := y) (d := y) hy_pos).comp
          (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩
      have h2 : (∫ x in (-4 : ℝ)..4,
          |(-y) * hsTestDeriv2 E η x * (resolventTransform ρ (zC x y)).im|) ≤
          (M_im * η) * ∫ x in (-4 : ℝ)..4, |hsTestDeriv2 E η x| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((continuousOn_const.mul hf''_cont.continuousOn |>.mul hc_im_x).abs.mono
            (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
          ((continuous_const.mul hf''_cont.abs).intervalIntegrable _ _) fun x _ ↦ ?_
        by_cases hx : x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η)
        · have him_nn : 0 ≤ (resolventTransform ρ (zC x y)).im := by
            rw [MeasureTheory.im_resolventTransform]; exact integral_nonneg fun _ ↦ by positivity
          have hbd : y * (resolventTransform ρ (zC x y)).im ≤ M_im * η :=
            (mul_im_resolventTransform_mono (μ := ρ) x hy_pos hy.2).trans
              (by nlinarith [hρ_im x hx])
          rw [show (-y) * hsTestDeriv2 E η x * (resolventTransform ρ (zC x y)).im =
              -(hsTestDeriv2 E η x * (y * (resolventTransform ρ (zC x y)).im)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hy_pos.le him_nn), mul_comm (M_im * η)]
          exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        · simp [hsTestDeriv2_eq_zero_of_outside hη_pos hx]
      have h3 := integral_abs_hsTestDeriv2_le hE1 hE2 hη_pos hη_half
      have h4 : (M_im * η) * (30 + 15 / η) ≤ (45 / 2) * M_im := by
        have hrew : (M_im * η) * (30 + 15 / η) = M_im * (30 * η + 15) := by
          field_simp [hη_pos.ne']
        rw [hrew]; nlinarith
      exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (45 / 2) * M_im)
      (a := (0 : ℝ)) (b := η) fun y hy ↦ by rw [Real.norm_eq_abs]; exact hinner y hy
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hη_pos] at hnorm; linarith
  have hT1 : |(∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * (resolventTransform μ (zC x y)).im) -
      (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * (resolventTransform ν (zC x y)).im)| ≤ 45 * M_im * η :=
    (abs_sub _ _).trans (by linarith [hT1_each hμ_im, hT1_each hν_im])
  have hT2 : |η * ((∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform μ (zC x η)).re) -
      (∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform ν (zC x η)).re))| ≤
      2 * η * B₀ := by
    have hc_re (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        ContinuousOn (fun x : ℝ ↦ hsTestDeriv E η x * (resolventTransform ρ (zC x η)).re)
          (Icc (-4) 4) :=
      hf'_cont.continuousOn.mul ((hcont_re (ρ := ρ) (c := η) (d := η) hη_pos).comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩)
    rw [← intervalIntegral.integral_sub
      ((hc_re μ).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
      ((hc_re ν).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable,
      abs_mul, abs_of_pos hη_pos]
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (by norm_num : (-4 : ℝ) ≤ 4)
      (f := fun x ↦ hsTestDeriv E η x * (resolventTransform μ (zC x η)).re -
        hsTestDeriv E η x * (resolventTransform ν (zC x η)).re)
    have h2 : (∫ x in (-4 : ℝ)..4, |hsTestDeriv E η x * (resolventTransform μ (zC x η)).re -
          hsTestDeriv E η x * (resolventTransform ν (zC x η)).re|) ≤
        B₀ * ∫ x in (-4 : ℝ)..4, |hsTestDeriv E η x| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((hc_re μ).sub (hc_re ν)).abs.mono
          (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
        ((continuous_const.mul hf'_cont.abs).intervalIntegrable _ _) fun x _ ↦ ?_
      by_cases hx : x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η)
      · rw [← mul_sub, abs_mul]
        have hre_bd : |(resolventTransform μ (zC x η)).re - (resolventTransform ν (zC x η)).re| ≤
            B₀ := (Complex.abs_re_le_norm (resolventTransform μ (zC x η) -
              resolventTransform ν (zC x η))).trans (hΔ₀ x hx)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hre_bd (abs_nonneg _)
      · simp [hsTestDeriv_eq_zero_of_outside hη_pos hx]
    have h3 := integral_abs_hsTestDeriv_le hE1 hE2 hη_pos hη_half
    calc η * |∫ x in (-4 : ℝ)..4, (hsTestDeriv E η x * (resolventTransform μ (zC x η)).re -
            hsTestDeriv E η x * (resolventTransform ν (zC x η)).re)|
        ≤ η * (B₀ * 2) := mul_le_mul_of_nonneg_left
          (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hB₀))) hη_pos.le
      _ = 2 * η * B₀ := by ring
  have hT3 : |(∫ y in η..1, ∫ x in (-4 : ℝ)..4,
        hsCutoff y * hsTestDeriv E η x * (resolventTransform μ (zC x y)).re) -
      (∫ y in η..1, ∫ x in (-4 : ℝ)..4,
        hsCutoff y * hsTestDeriv E η x * (resolventTransform ν (zC x y)).re)| ≤
      2 * B₁ * Real.log (η⁻¹) := by
    have hI (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        IntervalIntegrable (fun y : ℝ ↦ ∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform ρ (zC x y)).re) volume η 1 := by
      have h2d : ContinuousOn (fun p : ℝ × ℝ ↦
          hsCutoff p.2 * hsTestDeriv E η p.1 * (resolventTransform ρ (zC p.1 p.2)).re)
          (Icc (-4) 4 ×ˢ Icc η 1) :=
        ((hcut_cont.comp continuous_snd).continuousOn.mul
          (hf'_cont.comp continuous_fst).continuousOn).mul (hcont_re hη_pos)
      have hint : IntegrableOn (fun p : ℝ × ℝ ↦
          hsCutoff p.2 * hsTestDeriv E η p.1 * (resolventTransform ρ (zC p.1 p.2)).re)
          (Ioc (-4) 4 ×ˢ Ioc η 1) (volume.prod volume) :=
        (h2d.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at hint
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith), IntegrableOn]
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
      convert hint.integral_prod_right
    rw [← intervalIntegral.integral_sub (hI μ) (hI ν)]
    have hpt_y : ∀ y ∈ Icc η 1,
        |(∫ x in (-4 : ℝ)..4,
            hsCutoff y * hsTestDeriv E η x * (resolventTransform μ (zC x y)).re) -
          (∫ x in (-4 : ℝ)..4,
            hsCutoff y * hsTestDeriv E η x * (resolventTransform ν (zC x y)).re)| ≤
        (2 * B₁) * y⁻¹ := fun y hy ↦ by
      have hy_pos : 0 < y := lt_of_lt_of_le hη_pos hy.1
      have hc (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
          ContinuousOn (fun x : ℝ ↦
            hsCutoff y * hsTestDeriv E η x * (resolventTransform ρ (zC x y)).re) (Icc (-4) 4) :=
        (continuousOn_const.mul hf'_cont.continuousOn).mul
          ((hcont_re (ρ := ρ) (c := y) (d := y) hy_pos).comp
            (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩)
      rw [← intervalIntegral.integral_sub
        ((hc μ).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
        ((hc ν).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable]
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by norm_num : (-4 : ℝ) ≤ 4)
        (f := fun x ↦ hsCutoff y * hsTestDeriv E η x * (resolventTransform μ (zC x y)).re -
          hsCutoff y * hsTestDeriv E η x * (resolventTransform ν (zC x y)).re)
      have h2 : (∫ x in (-4 : ℝ)..4,
            |hsCutoff y * hsTestDeriv E η x * (resolventTransform μ (zC x y)).re -
              hsCutoff y * hsTestDeriv E η x * (resolventTransform ν (zC x y)).re|) ≤
          (B₁ / y) * ∫ x in (-4 : ℝ)..4, |hsTestDeriv E η x| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((hc μ).sub (hc ν)).abs.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
          ((continuous_const.mul hf'_cont.abs).intervalIntegrable _ _) fun x _ ↦ ?_
        by_cases hx : x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η)
        · rw [← mul_sub, abs_mul, abs_mul]
          have hcut1 : |hsCutoff y| ≤ 1 := by
            rw [abs_of_nonneg (hsCutoff_mem_Icc y).1]; exact (hsCutoff_mem_Icc y).2
          have hre_bd :
                |(resolventTransform μ (zC x y)).re - (resolventTransform ν (zC x y)).re| ≤
              B₁ / y :=
            (Complex.abs_re_le_norm (resolventTransform μ (zC x y) -
              resolventTransform ν (zC x y))).trans (hΔ₁ x y hx hy.1 hy.2)
          calc |hsCutoff y| * |hsTestDeriv E η x| *
                |(resolventTransform μ (zC x y)).re - (resolventTransform ν (zC x y)).re|
              ≤ 1 * |hsTestDeriv E η x| * (B₁ / y) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hcut1 (abs_nonneg _)) hre_bd
                  (abs_nonneg _) (by positivity)
            _ = (B₁ / y) * |hsTestDeriv E η x| := by ring
        · simp [hsTestDeriv_eq_zero_of_outside hη_pos hx]
      have h3 := integral_abs_hsTestDeriv_le hE1 hE2 hη_pos hη_half
      calc _ ≤ (B₁ / y) * 2 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
        _ = (2 * B₁) * y⁻¹ := by ring
    have hlog_int : ∫ y in η..1, (2 * B₁) * y⁻¹ = 2 * B₁ * Real.log (η⁻¹) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hη_pos zero_lt_one, one_div]
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (by linarith : η ≤ 1)
      (f := fun y ↦ (∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform μ (zC x y)).re) -
        (∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform ν (zC x y)).re))
    have hinv_int : IntervalIntegrable (fun y : ℝ ↦ (2 * B₁) * y⁻¹) volume η 1 :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy
        exact (lt_of_lt_of_le hη_pos hy.1).ne')).intervalIntegrable
    calc _ ≤ ∫ y in η..1, (2 * B₁) * y⁻¹ :=
          habs.trans (intervalIntegral.integral_mono_on (by linarith)
            ((hI μ).sub (hI ν)).abs hinv_int hpt_y)
      _ = 2 * B₁ * Real.log (η⁻¹) := hlog_int
  have hT4 : |(∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
        hsCutoffDeriv y * hsTest E η x * (resolventTransform μ (zC x y)).im) -
      (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
        hsCutoffDeriv y * hsTest E η x * (resolventTransform ν (zC x y)).im)| ≤ 16 * B_mac := by
    have hI (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        IntervalIntegrable (fun y : ℝ ↦ ∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform ρ (zC x y)).im)
            volume (1 / 2) 1 := by
      have h2d : ContinuousOn (fun p : ℝ × ℝ ↦
          hsCutoffDeriv p.2 * hsTest E η p.1 * (resolventTransform ρ (zC p.1 p.2)).im)
          (Icc (-4) 4 ×ˢ Icc (1 / 2) 1) :=
        ((continuous_hsCutoffDeriv.comp continuous_snd).continuousOn.mul
          (hf_cont.comp continuous_fst).continuousOn).mul (hcont_im (by norm_num))
      have hint : IntegrableOn (fun p : ℝ × ℝ ↦
          hsCutoffDeriv p.2 * hsTest E η p.1 * (resolventTransform ρ (zC p.1 p.2)).im)
          (Ioc (-4) 4 ×ˢ Ioc (1 / 2) 1) (volume.prod volume) :=
        (h2d.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at hint
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num), IntegrableOn]
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
      convert hint.integral_prod_right
    rw [← intervalIntegral.integral_sub (hI μ) (hI ν)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y ↦ (∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform μ (zC x y)).im) -
        (∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform ν (zC x y)).im))
      (C := 32 * B_mac) (a := (1 / 2 : ℝ)) (b := 1) fun y hy ↦ by
        rw [uIoc_of_le (by norm_num)] at hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have hc (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
            ContinuousOn (fun x : ℝ ↦
              hsCutoffDeriv y * hsTest E η x * (resolventTransform ρ (zC x y)).im) (Icc (-4) 4) :=
          (continuousOn_const.mul hf_cont.continuousOn).mul
            ((hcont_im (ρ := ρ) (c := y) (d := y) hy_pos).comp
              (continuous_id.prodMk continuous_const).continuousOn
              fun x hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩)
        rw [← intervalIntegral.integral_sub
          ((hc μ).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
          ((hc ν).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable]
        have hnx := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x ↦ hsCutoffDeriv y * hsTest E η x * (resolventTransform μ (zC x y)).im -
            hsCutoffDeriv y * hsTest E η x * (resolventTransform ν (zC x y)).im)
          (C := 4 * B_mac) (a := (-4 : ℝ)) (b := 4) fun x hx ↦ by
            rw [uIoc_of_le (by norm_num)] at hx
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
            have hf1 : |hsTest E η x| ≤ 1 := by
              rw [abs_of_nonneg (hsTest_mem_Icc hE1 hη_pos).1]; exact (hsTest_mem_Icc hE1 hη_pos).2
            have him_bd :
                |(resolventTransform μ (zC x y)).im - (resolventTransform ν (zC x y)).im| ≤
                B_mac :=
              (Complex.abs_im_le_norm (resolventTransform μ (zC x y) -
                resolventTransform ν (zC x y))).trans
                (hΔ_mac x y (abs_le.mpr ⟨hx.1.le, hx.2⟩) hy.1.le hy.2)
            calc |hsCutoffDeriv y| * |hsTest E η x| *
                  |(resolventTransform μ (zC x y)).im - (resolventTransform ν (zC x y)).im|
                ≤ 4 * 1 * B_mac :=
                  mul_le_mul (mul_le_mul (abs_hsCutoffDeriv_le y) hf1 (abs_nonneg _) (by norm_num))
                    him_bd (abs_nonneg _) (by positivity)
              _ = 4 * B_mac := by ring
        calc _ ≤ 4 * B_mac * |(4 : ℝ) - -4| := hnx
          _ = 32 * B_mac := by rw [show |(4 : ℝ) - -4| = 8 by norm_num]; ring
    rw [Real.norm_eq_abs, show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at hnorm; linarith
  rw [le_div_iff₀ Real.pi_pos, mul_comm, ← abs_of_pos Real.pi_pos, ← abs_mul, hdiff]
  have htri : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_sub (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  exact ((htri _ _ _ _).trans (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4)).trans
    (by linarith)

end TwoMeasureHelfferSjostrand

/-! ### Section 3: Exact 1D Wasserstein-1 identity and global `W₁` bound -/

section WassersteinOne

/-- **Exact 1D Wasserstein-1 identity** for two monotone sequences `x, y : Fin N → ℝ` supported
inside `[-R, R]`: `(N : ℝ)⁻¹ ∑ i, |x i - y i| = ∫_{-R}^R |F_x(t) - F_y(t)| dt`. -/
theorem wasserstein1_eq_integral_cdf_diff {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    {x y : Fin N → ℝ} (hx : Monotone x) (hy : Monotone y)
    (hxR : ∀ i, |x i| ≤ R) (hyR : ∀ i, |y i| ≤ R) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, |x i - y i| =
      ∫ t in (-R)..R,
        |((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ) -
          ((Finset.univ.filter fun i : Fin N ↦ y i ≤ t).card : ℝ) / (N : ℝ)| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let indX (i : Fin N) (t : ℝ) : ℝ := (Ici (x i)).indicator (fun _ ↦ (1 : ℝ)) t
  let indY (i : Fin N) (t : ℝ) : ℝ := (Ici (y i)).indicator (fun _ ↦ (1 : ℝ)) t
  have hind_int (i : Fin N) :
      ∫ t in (-R)..R, |indX i t - indY i t| = |x i - y i| := by
    let a : ℝ := min (x i) (y i)
    let b : ℝ := max (x i) (y i)
    have hab : a ≤ b := min_le_max
    have haR : -R ≤ a := le_min (abs_le.mp (hxR i)).1 (abs_le.mp (hyR i)).1
    have hbR : b ≤ R := max_le (abs_le.mp (hxR i)).2 (abs_le.mp (hyR i)).2
    have hpt : ∀ t : ℝ, |indX i t - indY i t| =
        (Ico a b).indicator (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
      dsimp only [indX, indY]
      by_cases hxt : x i ≤ t <;> by_cases hyt : y i ≤ t
      · have hbt : b ≤ t := max_le hxt hyt
        simp [Set.mem_Ici, hxt, hyt, Set.mem_Ico, not_lt.mpr hbt]
      · have hlt : t < y i := not_le.mp hyt
        have hat : a ≤ t := (min_le_left _ _).trans hxt
        have htb : t < b := lt_of_lt_of_le hlt (le_max_right _ _)
        simp [Set.mem_Ici, hxt, hyt, Set.mem_Ico, hat, htb]
      · have hlt : t < x i := not_le.mp hxt
        have hat : a ≤ t := (min_le_right _ _).trans hyt
        have htb : t < b := lt_of_lt_of_le hlt (le_max_left _ _)
        simp [Set.mem_Ici, hxt, hyt, Set.mem_Ico, hat, htb]
      · have hlt1 : t < x i := not_le.mp hxt
        have hlt2 : t < y i := not_le.mp hyt
        have hta : t < a := lt_min hlt1 hlt2
        simp [Set.mem_Ici, hxt, hyt, Set.mem_Ico, not_le.mpr hta]
    simp_rw [hpt]
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
    have hinter : Ioc (-R) R ∩ Ico a b = Ioo a b ∪ (if -R < a ∧ a < b then {a} else ∅) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_union, Set.mem_Ioo]
      split_ifs with h
      · simp only [Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨hat, htb⟩⟩
          rcases eq_or_lt_of_le hat with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hlt, htb⟩
        · rintro (⟨hat, htb⟩ | rfl)
          · exact ⟨⟨by linarith, by linarith⟩, ⟨hat.le, htb⟩⟩
          · exact ⟨⟨h.1, by linarith⟩, ⟨le_rfl, h.2⟩⟩
      · simp only [Set.mem_empty_iff_false, or_false]
        constructor
        · rintro ⟨⟨h1, _⟩, ⟨hat, htb⟩⟩
          refine ⟨lt_of_le_of_ne hat ?_, htb⟩
          rintro rfl; exact h ⟨h1, htb⟩
        · rintro ⟨hat, htb⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨hat.le, htb⟩⟩
    have hvol : volume.real (Ioc (-R) R ∩ Ico a b) = b - a := by
      have hsub1 : Ioo a b ⊆ Ioc (-R) R ∩ Ico a b := fun t ⟨h1, h2⟩ ↦
        ⟨⟨by linarith, by linarith⟩, ⟨h1.le, h2⟩⟩
      have hsub2 : Ioc (-R) R ∩ Ico a b ⊆ Icc a b := fun t ⟨_, h1, h2⟩ ↦ ⟨h1, h2.le⟩
      have hlo : b - a ≤ volume.real (Ioc (-R) R ∩ Ico a b) := by
        rw [← Real.volume_real_Ioo_of_le hab]
        exact measureReal_mono hsub1 (measure_Icc_lt_top.trans_le' (measure_mono hsub2) |>.ne)
      have hhi : volume.real (Ioc (-R) R ∩ Ico a b) ≤ b - a := by
        rw [← Real.volume_real_Icc_of_le hab]
        exact measureReal_mono hsub2 measure_Icc_lt_top.ne
      linarith
    rw [hvol]
    dsimp only [a, b]
    rcases le_total (x i) (y i) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
  have hsum_pt : ∀ t : ℝ,
      ∑ i : Fin N, |indX i t - indY i t| =
        |((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) -
          ((Finset.univ.filter fun i : Fin N ↦ y i ≤ t).card : ℝ)| := fun t ↦ by
    let sx := Finset.univ.filter fun i : Fin N ↦ x i ≤ t
    let sy := Finset.univ.filter fun i : Fin N ↦ y i ≤ t
    have hcardX : ∑ i : Fin N, indX i t = (sx.card : ℝ) := by
      dsimp only [indX, sx]
      simp only [Finset.sum_boole, Set.indicator_apply, Set.mem_Ici]
    have hcardY : ∑ i : Fin N, indY i t = (sy.card : ℝ) := by
      dsimp only [indY, sy]
      simp only [Finset.sum_boole, Set.indicator_apply, Set.mem_Ici]
    have hmono_sub : ∀ {u v : Fin N → ℝ} (hu : Monotone u) (hv : Monotone v),
        (Finset.univ.filter fun i : Fin N ↦ u i ≤ t).card ≤
          (Finset.univ.filter fun i : Fin N ↦ v i ≤ t).card →
        ∀ i : Fin N, u i ≤ t → v i ≤ t := by
      intro u v hu hv hle i hui
      by_contra hvi; push Not at hvi
      have h1 : i.val + 1 ≤ (Finset.univ.filter fun j : Fin N ↦ u j ≤ t).card := by
        have hsub : (Finset.univ.filter fun j : Fin N ↦ j ≤ i) ⊆
            (Finset.univ.filter fun j : Fin N ↦ u j ≤ t) := fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact (hu hj).trans hui
        have hcard : (Finset.univ.filter fun j : Fin N ↦ j ≤ i).card = i.val + 1 := by
          have : (Finset.univ.filter fun j : Fin N ↦ j ≤ i) = Finset.Iic i := by
            ext j; simp
          rw [this, Fin.card_Iic]
        exact hcard ▸ Finset.card_le_card hsub
      have h2 : (Finset.univ.filter fun j : Fin N ↦ v j ≤ t).card ≤ i.val := by
        have hsub : (Finset.univ.filter fun j : Fin N ↦ v j ≤ t) ⊆
            (Finset.univ.filter fun j : Fin N ↦ j < i) := fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hge; push Not at hge
          linarith [hv hge]
        have hcard : (Finset.univ.filter fun j : Fin N ↦ j < i).card = i.val := by
          have : (Finset.univ.filter fun j : Fin N ↦ j < i) = Finset.Iio i := by
            ext j; simp
          rw [this, Fin.card_Iio]
        exact (Finset.card_le_card hsub).trans_eq hcard
      omega
    rcases le_total sx.card sy.card with hle | hle
    · have hsub := hmono_sub hx hy hle
      have hle_pt : ∀ i : Fin N, indX i t ≤ indY i t := fun i ↦ by
        dsimp only [indX, indY]
        by_cases hxi : x i ≤ t
        · simp [Set.mem_Ici, hxi, hsub i hxi]
        · by_cases hyi : y i ≤ t <;> simp [Set.mem_Ici, hxi, hyi]
      have hsum : ∑ i : Fin N, |indX i t - indY i t| = ∑ i : Fin N, (indY i t - indX i t) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonpos (sub_nonpos.mpr (hle_pt i)), neg_sub]
      rw [hsum, Finset.sum_sub_distrib, hcardX, hcardY,
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle)), neg_sub]
    · have hsub := hmono_sub hy hx hle
      have hle_pt : ∀ i : Fin N, indY i t ≤ indX i t := fun i ↦ by
        dsimp only [indX, indY]
        by_cases hyi : y i ≤ t
        · simp [Set.mem_Ici, hyi, hsub i hyi]
        · by_cases hxi : x i ≤ t <;> simp [Set.mem_Ici, hxi, hyi]
      have hsum : ∑ i : Fin N, |indX i t - indY i t| = ∑ i : Fin N, (indX i t - indY i t) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr (hle_pt i))]
      rw [hsum, Finset.sum_sub_distrib, hcardX, hcardY,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
  have hint_each : ∀ i : Fin N, IntervalIntegrable (fun t ↦ |indX i t - indY i t|) volume (-R) R :=
    fun i ↦ by
      have h1 : IntervalIntegrable (indX i) volume (-R) R :=
        ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ici,
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ici⟩
      have h2 : IntervalIntegrable (indY i) volume (-R) R :=
        ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ici,
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ici⟩
      exact (h1.sub h2).abs
  have hsum_int : ∀ s : Finset (Fin N),
      IntervalIntegrable (fun t ↦ ∑ i ∈ s, |indX i t - indY i t|) volume (-R) R ∧
      ∑ i ∈ s, ∫ t in (-R)..R, |indX i t - indY i t| =
        ∫ t in (-R)..R, ∑ i ∈ s, |indX i t - indY i t| := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      exact ⟨intervalIntegrable_const, by simp⟩
    | cons a s ha ih =>
      refine ⟨?_, ?_⟩
      · simpa only [Finset.sum_cons] using (hint_each a).add ih.1
      · rw [Finset.sum_cons, ih.2, ← intervalIntegral.integral_add (hint_each a) ih.1]
        exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Finset.sum_cons]
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, |x i - y i|
      = (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (-R)..R, |indX i t - indY i t| := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hind_int i).symm
    _ = (N : ℝ)⁻¹ * ∫ t in (-R)..R, ∑ i : Fin N, |indX i t - indY i t| := by
        rw [(hsum_int Finset.univ).2]
    _ = ∫ t in (-R)..R, (N : ℝ)⁻¹ * ∑ i : Fin N, |indX i t - indY i t| := by
        rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in (-R)..R,
          |((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ) -
            ((Finset.univ.filter fun i : Fin N ↦ y i ≤ t).card : ℝ) / (N : ℝ)| := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [hsum_pt t, ← abs_of_pos (inv_pos.mpr hN_pos), ← abs_mul, mul_sub]
        ring_nf

/-- Empirical CDF of the sorted classical semicircle locations `γ_{N, i.rev}` differs from
`cdf (semicircleReal 0 1) t` by at most `1 / N` for every `t ∈ ℝ`. -/
theorem abs_classical_cdf_sub_semicircle_le {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    |((Finset.univ.filter fun i : Fin N ↦ semicircleClassicalLocation N i.rev ≤ t).card : ℝ) /
        (N : ℝ) - cdf (semicircleReal 0 1) t| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let γ : Fin N → ℝ := fun i ↦ semicircleClassicalLocation N i.rev
  have hγ_mono : StrictMono γ := fun a b hab ↦
    strictAnti_semicircleClassicalLocation N (Fin.rev_lt_rev.mpr hab)
  have hcdf_γ : ∀ i : Fin N, cdf (semicircleReal 0 1) (γ i) = ((i.val : ℝ) + 1 / 2) / (N : ℝ) :=
    fun i ↦ by
      dsimp only [γ]; rw [semicircleClassicalLocation_def]
      have hrev : ((N : ℝ) - (i.rev.val : ℝ) - 1 / 2) / (N : ℝ) =
          ((i.val : ℝ) + 1 / 2) / (N : ℝ) := by
        rw [Fin.val_rev, Nat.cast_sub i.isLt, Nat.cast_succ]; ring
      rw [hrev]
      refine cdf_semicircleQuantile ⟨by positivity, ?_⟩
      rw [div_lt_one hN_pos]
      have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
      linarith
  let s := Finset.univ.filter fun i : Fin N ↦ γ i ≤ t
  have hcard_le : s.card ≤ N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ s
  have hcdf_nn : 0 ≤ cdf (semicircleReal 0 1) t := cdf_nonneg _ _
  have hcdf_le1 : cdf (semicircleReal 0 1) t ≤ 1 := cdf_le_one _ _
  have hmono_cdf : Monotone (cdf (semicircleReal 0 1)) := monotone_cdf _
  have hmem_iff : ∀ i : Fin N, i ∈ s ↔ i.val < s.card := fun i ↦ by
    constructor
    · intro hi
      have hsub : Finset.Iic i ⊆ s := fun j hj ↦ by
        simp only [Finset.mem_Iic] at hj
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hγ_mono.monotone hj).trans hi
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hle; omega
    · intro hlt
      by_contra hnot
      have hgt : t < γ i := by
        simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hnot
      have hsub : s ⊆ Finset.Iio i := fun j hj ↦ by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Iio]
        by_contra hge; push Not at hge
        linarith [hγ_mono.monotone hge]
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hle; omega
  have hlo : (s.card : ℝ) / (N : ℝ) - 1 / (N : ℝ) ≤ cdf (semicircleReal 0 1) t := by
    by_cases h0 : s.card = 0
    · rw [h0, Nat.cast_zero, zero_div]; linarith [div_pos one_pos hN_pos]
    · have hpos : 0 < s.card := Nat.pos_of_ne_zero h0
      let i0 : Fin N := ⟨s.card - 1, by omega⟩
      have hi0 : γ i0 ≤ t := by
        have hm := (hmem_iff i0).mpr (by dsimp only [i0]; omega)
        exact (Finset.mem_filter.mp hm).2
      have h1 := hmono_cdf hi0
      rw [hcdf_γ i0] at h1
      have hval : (i0.val : ℝ) = (s.card : ℝ) - 1 := by
        dsimp only [i0]; rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hval] at h1
      have h2 : (s.card : ℝ) / (N : ℝ) - 1 / (N : ℝ) ≤ ((s.card : ℝ) - 1 + 1 / 2) / (N : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
      exact h2.trans h1
  have hhi : cdf (semicircleReal 0 1) t ≤ (s.card : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
    by_cases hfull : s.card = N
    · rw [hfull, div_self hN_pos.ne']; linarith [div_pos one_pos hN_pos]
    · have hlt : s.card < N := lt_of_le_of_ne hcard_le hfull
      let i1 : Fin N := ⟨s.card, hlt⟩
      have hi1 : t < γ i1 := by
        have hnot : i1 ∉ s := fun hm ↦ by
          have := (hmem_iff i1).mp hm; dsimp only [i1] at this; omega
        simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hnot
      have h1 := hmono_cdf hi1.le
      rw [hcdf_γ i1] at h1
      have h2 : ((i1.val : ℝ) + 1 / 2) / (N : ℝ) ≤ (s.card : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
        dsimp only [i1]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
      exact h1.trans h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Global counting error to Wasserstein-1 transfer**: if a monotone sequence `x : Fin N → ℝ`
lies in `[-3, 3]` and its empirical CDF matches `cdf (semicircleReal 0 1)` to accuracy `δ` on
`[-2, 2]`, then `(N : ℝ)⁻¹ ∑ i, |x i - semicircleClassicalLocation N i.rev| ≤ 6 * (δ + 1 / N)`. -/
theorem wasserstein1_le_of_counting_error {N : ℕ} (hN : 1 ≤ N)
    {x : Fin N → ℝ} (hx : Monotone x) (hx3 : ∀ i, |x i| ≤ 3)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcnt : ∀ E ∈ Icc (-2 : ℝ) 2,
      |((Finset.univ.filter fun i : Fin N ↦ x i ≤ E).card : ℝ) / (N : ℝ) -
        cdf (semicircleReal 0 1) E| ≤ δ) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, |x i - semicircleClassicalLocation N i.rev| ≤
      6 * (δ + 1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let γ : Fin N → ℝ := fun i ↦ semicircleClassicalLocation N i.rev
  have hγ_mono : Monotone γ := fun a b hab ↦
    (strictAnti_semicircleClassicalLocation N).antitone (Fin.rev_le_rev.mpr hab)
  have hγ3 : ∀ i : Fin N, |γ i| ≤ 3 := fun i ↦ by
    have hmem := semicircleClassicalLocation_mem_Ioo N i.rev
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [wasserstein1_eq_integral_cdf_diff hN (by norm_num : (0 : ℝ) ≤ 3) hx hγ_mono hx3 hγ3]
  have hpt : ∀ t ∈ Icc (-3 : ℝ) 3,
      |((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ) -
        ((Finset.univ.filter fun i : Fin N ↦ γ i ≤ t).card : ℝ) / (N : ℝ)| ≤
        δ + 1 / (N : ℝ) := fun t ht ↦ by
    have hFx_cdf : |((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ) -
        cdf (semicircleReal 0 1) t| ≤ δ := by
      by_cases hlo : t ≤ -2
      · rw [cdf_semicircleReal_zero_one_of_le_neg_two hlo, sub_zero,
          abs_of_nonneg (by positivity)]
        have hmono : ((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ) ≤
            ((Finset.univ.filter fun i : Fin N ↦ x i ≤ -2).card : ℝ) / (N : ℝ) := by
          refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) hN_pos.le
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans hlo
        have h2 := hcnt (-2) ⟨le_rfl, by norm_num⟩
        rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero,
          abs_of_nonneg (by positivity)] at h2
        exact hmono.trans h2
      · by_cases hhi : 2 ≤ t
        · rw [cdf_semicircleReal_zero_one_of_two_le hhi]
          have hle1 : ((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ) ≤ 1 := by
            rw [div_le_one hN_pos]
            simpa only [Finset.card_univ, Fintype.card_fin] using
              (Nat.cast_le (α := ℝ)).mpr
                (Finset.card_le_univ (Finset.univ.filter fun i : Fin N ↦ x i ≤ t))
          have hmono : ((Finset.univ.filter fun i : Fin N ↦ x i ≤ 2).card : ℝ) / (N : ℝ) ≤
              ((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ) := by
            refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) hN_pos.le
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans hhi
          have h2 := hcnt 2 ⟨by norm_num, le_rfl⟩
          rw [cdf_semicircleReal_zero_one_of_two_le le_rfl] at h2
          exact abs_le.mpr ⟨by linarith [(abs_le.mp h2).1], by linarith⟩
        · exact hcnt t ⟨by linarith, by linarith⟩
    have hγ_cdf := abs_classical_cdf_sub_semicircle_le hN t
    have htri := abs_sub_le
      (((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ))
      (cdf (semicircleReal 0 1) t)
      (((Finset.univ.filter fun i : Fin N ↦ γ i ≤ t).card : ℝ) / (N : ℝ))
    rw [abs_sub_comm (cdf (semicircleReal 0 1) t)] at htri
    linarith
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-3 : ℝ)) (b := 3)
    (C := δ + 1 / (N : ℝ)) fun t ht ↦ by
      rw [uIoc_of_le (by norm_num)] at ht
      rw [Real.norm_eq_abs, abs_abs]
      exact hpt t ⟨ht.1.le, ht.2⟩
  have hnn : 0 ≤ ∫ t in (-3 : ℝ)..3,
      |((Finset.univ.filter fun i : Fin N ↦ x i ≤ t).card : ℝ) / (N : ℝ) -
        ((Finset.univ.filter fun i : Fin N ↦ γ i ≤ t).card : ℝ) / (N : ℝ)| :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, show |(3 : ℝ) - -3| = 6 by norm_num] at hnorm
  linarith

private lemma global_counting_error_of_mesoscopic {N : ℕ} [Nonempty (Fin N)] (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {η B : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hno_out : ∀ i : Fin N, |eigAsc A hA i| ≤ 3)
    (hloc : ∀ z : ℂ, |z.re| ≤ 4 → η ≤ z.im → z.im ≤ 1 →
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ B) :
    ∀ E ∈ Icc (-2 : ℝ) 2,
      |((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) / (N : ℝ) -
        cdf (semicircleReal 0 1) E| ≤
        (90 * η + 2 * η * B + 2 * B * Real.log (η⁻¹) + 16 * B) / Real.pi + 2 * η / Real.pi := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let err : ℝ := (90 * η + 2 * η * B + 2 * B * Real.log (η⁻¹) + 16 * B) / Real.pi
  let μN : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
  let μsc : Measure ℝ := semicircleReal 0 1
  have hΔ_eq (z : ℂ) (hz : 0 < z.im) :
      resolventTransform μN z = ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i := by
    have hspec : z ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (show RCLike.im z ≠ 0 from hz.ne')
    rw [Matrix.resolventTransform_spectralMeasure A hA hspec, Fintype.card_fin, Matrix.trace]; rfl
  have hhs : ∀ E' : ℝ, -2 ≤ E' → E' ≤ 2 →
      |∫ lam, hsTest E' η lam ∂μN - ∫ lam, hsTest E' η lam ∂μsc| ≤ err := fun E' hE1 hE2 ↦ by
    have hsc_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + η) →
        (resolventTransform μsc (⟨x, η⟩ : ℂ)).im ≤ 2 := fun x _ ↦
      (im_resolventTransform_semicircleReal_zero_one_le_one (z := (⟨x, η⟩ : ℂ)) hη_pos).trans
        (by norm_num)
    have hx4 : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + η) → |x| ≤ 4 := fun x hx ↦ by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hΔ0 : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + η) →
        ‖resolventTransform μN (⟨x, η⟩ : ℂ) - resolventTransform μsc (⟨x, η⟩ : ℂ)‖ ≤ B :=
      fun x hx ↦ by
        rw [hΔ_eq (⟨x, η⟩ : ℂ) hη_pos]
        exact hloc (⟨x, η⟩ : ℂ) (hx4 x hx) le_rfl (hη_le.trans (by norm_num))
    have hN_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + η) →
        (resolventTransform μN (⟨x, η⟩ : ℂ)).im ≤ 2 := fun x hx ↦ by
      have h1 := im_resolventTransform_semicircleReal_zero_one_le_one (z := (⟨x, η⟩ : ℂ)) hη_pos
      have h2 : (resolventTransform μN (⟨x, η⟩ : ℂ)).im -
          (resolventTransform μsc (⟨x, η⟩ : ℂ)).im ≤
          ‖resolventTransform μN (⟨x, η⟩ : ℂ) - resolventTransform μsc (⟨x, η⟩ : ℂ)‖ := by
        rw [← Complex.sub_im]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      linarith [hΔ0 x hx]
    have hΔ1 : ∀ x y, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E' (E' + η) → η ≤ y → y ≤ 1 →
        ‖resolventTransform μN (⟨x, y⟩ : ℂ) - resolventTransform μsc (⟨x, y⟩ : ℂ)‖ ≤ B / y :=
      fun x y hx hy1 hy2 ↦ by
        have hy_pos : 0 < y := lt_of_lt_of_le hη_pos hy1
        rw [hΔ_eq (⟨x, y⟩ : ℂ) hy_pos]
        exact (hloc (⟨x, y⟩ : ℂ) (hx4 x hx) hy1 hy2).trans ((le_div_iff₀ hy_pos).mpr (by nlinarith))
    have hΔ_mac : ∀ x y, |x| ≤ 4 → (1 / 2 : ℝ) ≤ y → y ≤ 1 →
        ‖resolventTransform μN (⟨x, y⟩ : ℂ) - resolventTransform μsc (⟨x, y⟩ : ℂ)‖ ≤ B :=
      fun x y hx hy1 hy2 ↦ by
        rw [hΔ_eq (⟨x, y⟩ : ℂ) (by linarith)]
        exact hloc (⟨x, y⟩ : ℂ) hx (by linarith) hy2
    simpa [err, show (45 : ℝ) * 2 * η = 90 * η by ring] using
      hs_diff_le_of_stieltjes hE1 hE2 hη_pos hη_le (by norm_num : (0 : ℝ) ≤ 2) hB hB hB
        hN_im hsc_im hΔ0 hΔ1 hΔ_mac
  have hcdf_sub : ∀ {a b : ℝ}, a ≤ b →
      cdf μsc b - cdf μsc a ≤ (b - a) / Real.pi := fun {a b} hab ↦ by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf μsc) (stdSemicircleDensity x) x :=
      fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_stdSemicircleDensity.intervalIntegrable a b)]
    calc ∫ x in a..b, stdSemicircleDensity x
        ≤ ∫ _x in a..b, Real.pi⁻¹ :=
          intervalIntegral.integral_mono_on hab
            (continuous_stdSemicircleDensity.intervalIntegrable a b) intervalIntegrable_const
            fun x _ ↦ stdSemicircleDensity_le_inv_pi x
      _ = (b - a) / Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  have hcnt_main : ∀ E : ℝ, -2 + η ≤ E → E ≤ 2 →
      |((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) / (N : ℝ) -
        cdf μsc E| ≤ err + η / Real.pi := fun E hE1 hE2 ↦ by
    have hspec_int (E' : ℝ) :
        ∫ lam, hsTest E' η lam ∂μN = ((N : ℝ)⁻¹) * ∑ i : Fin N, hsTest E' η (eigAsc A hA i) := by
      rw [Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀, smul_eq_mul]
      have hcard : ((Fintype.card (Fin N) : ℕ) : ℝ) = (N : ℝ) := by simp
      rw [hcard]
      congr 1
      let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
        Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
      exact (Fintype.sum_equiv e (fun i ↦ hsTest E' η (eigAsc A hA i))
        (fun j ↦ hsTest E' η (hA.eigenvalues₀ j)) fun _ ↦ rfl).symm
    have hsc_le_cdf (E' : ℝ) (hE' : -2 ≤ E') :
        ∫ lam, hsTest E' η lam ∂μsc ≤ cdf μsc (E' + η) := by
      rw [ProbabilityTheory.cdf_eq_real]
      have hf_cont : Continuous (hsTest E' η) :=
        continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTest E' η x).continuousAt
      have hint_f : Integrable (hsTest E' η) μsc :=
        Integrable.of_bound hf_cont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hsTest_mem_Icc hE' hη_pos).1]
          exact (hsTest_mem_Icc hE' hη_pos).2)
      have hint_ind : Integrable ((Iic (E' + η)).indicator (fun _ ↦ (1 : ℝ))) μsc :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Iic
      have h1 : ∫ lam, hsTest E' η lam ∂μsc ≤
          ∫ lam, (Iic (E' + η)).indicator (fun _ ↦ (1 : ℝ)) lam ∂μsc :=
        integral_mono hint_f hint_ind fun x ↦ by
          by_cases hx : x ≤ E' + η
          · rw [Set.indicator_of_mem hx]; exact (hsTest_mem_Icc hE' hη_pos).2
          · rw [Set.indicator_of_notMem hx, hsTest_of_add_le hE' hη_pos (le_of_not_ge hx)]
      rwa [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at h1
    have hcdf_le_sc (E' : ℝ) (hE' : -2 ≤ E') :
        cdf μsc E' ≤ ∫ lam, hsTest E' η lam ∂μsc := by
      rw [ProbabilityTheory.cdf_eq_real]
      have hae : ∀ᵐ x ∂μsc, x ∈ Icc (-2 : ℝ) 2 := by
        simpa [μsc, Real.sqrt_one] using ae_mem_Icc_semicircleReal 0 1
      have hf_cont : Continuous (hsTest E' η) :=
        continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTest E' η x).continuousAt
      have hint_f : Integrable (hsTest E' η) μsc :=
        Integrable.of_bound hf_cont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hsTest_mem_Icc hE' hη_pos).1]
          exact (hsTest_mem_Icc hE' hη_pos).2)
      have hint_ind : Integrable ((Iic E').indicator (fun _ ↦ (1 : ℝ))) μsc :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Iic
      have h1 : ∫ lam, (Iic E').indicator (fun _ ↦ (1 : ℝ)) lam ∂μsc ≤
          ∫ lam, hsTest E' η lam ∂μsc :=
        integral_mono_ae hint_ind hint_f (by
          filter_upwards [hae] with x hx
          by_cases hle : x ≤ E'
          · rw [Set.indicator_of_mem hle, hsTest_of_mem_Icc hη_pos (by linarith [hx.1]) hle]
          · rw [Set.indicator_of_notMem hle]; exact (hsTest_mem_Icc hE' hη_pos).1)
      rwa [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at h1
    have hcnt_le : ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) / (N : ℝ) ≤
        ∫ lam, hsTest E η lam ∂μN := by
      rw [hspec_int, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ)
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ eigAsc A hA i ≤ E), (1 : ℝ) := by simp
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ eigAsc A hA i ≤ E),
              hsTest E η (eigAsc A hA i) :=
            Finset.sum_congr rfl fun i hi ↦
              (hsTest_of_mem_Icc hη_pos (by linarith [(abs_le.mp (hno_out i)).1])
                (Finset.mem_filter.mp hi).2).symm
        _ ≤ ∑ i : Fin N, hsTest E η (eigAsc A hA i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hsTest_mem_Icc (by linarith) hη_pos).1
    have hle_cnt : ∫ lam, hsTest (E - η) η lam ∂μN ≤
        ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) / (N : ℝ) := by
      rw [hspec_int, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum : ∑ i : Fin N, hsTest (E - η) η (eigAsc A hA i) ≤
          ∑ i : Fin N, if eigAsc A hA i ≤ E then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hle
          · exact (hsTest_mem_Icc (by linarith) hη_pos).2
          · push Not at hle; rw [hsTest_of_add_le (by linarith) hη_pos (by linarith)]
      simpa only [Finset.sum_boole] using hsum
    have hup := hcdf_sub (a := E) (b := E + η) (by linarith)
    have hlo := hcdf_sub (a := E - η) (b := E) (by linarith)
    rw [add_sub_cancel_left] at hup; rw [sub_sub_cancel] at hlo
    have hbu := (abs_le.mp (hhs E (by linarith) hE2)).2
    have hbl := (abs_le.mp (hhs (E - η) (by linarith) (by linarith))).1
    exact abs_le.mpr ⟨by linarith [hcdf_le_sc (E - η) (by linarith)],
      by linarith [hsc_le_cdf E (by linarith)]⟩
  have h2η : 2 * η / Real.pi = 2 * (η / Real.pi) := by ring
  intro E ⟨hE1, hE2⟩
  by_cases hEη : -2 + η ≤ E
  · exact (hcnt_main E hEη hE2).trans (by
      have : 0 ≤ η / Real.pi := div_nonneg hη_pos.le Real.pi_pos.le
      dsimp only [err] at *; linarith)
  · push Not at hEη
    have hmono_cnt : ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) / (N : ℝ) ≤
        ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ -2 + η).card : ℝ) / (N : ℝ) := by
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) hN_pos.le
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
    have hcdf_at := hcdf_sub (a := -2) (b := -2 + η) (by linarith)
    rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero, add_sub_cancel_left] at hcdf_at
    have hcdf_E : cdf μsc E ≤ η / Real.pi :=
      ((monotone_cdf μsc) hEη.le).trans hcdf_at
    have hcnt_at := (abs_le.mp (hcnt_main (-2 + η) le_rfl (by linarith))).2
    have hcnt_nn : 0 ≤ ((Finset.univ.filter fun i : Fin N ↦ eigAsc A hA i ≤ E).card : ℝ) /
        (N : ℝ) := by positivity
    have hcdf_nn : 0 ≤ cdf μsc E := cdf_nonneg _ _
    have herr_nn : 0 ≤ err := by
      dsimp only [err]
      have hlog : 0 ≤ Real.log (η⁻¹) :=
        Real.log_nonneg ((one_le_inv₀ hη_pos).mpr (hη_le.trans (by norm_num)))
      exact div_nonneg (by positivity) Real.pi_pos.le
    dsimp only [err, μsc] at *
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Global Wasserstein-1 concentration** for asymptotic generalized Wigner matrices with uniform
entry moments: for any `D > 0`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`,
`(N : ℝ)⁻¹ * ∑ i, |eigAsc (H ω) (hW.isHermitian ω) i - semicircleClassicalLocation N i.rev| ≤
N ^ (-1 / 12)` outside an event of probability at most `N ^ (-D)`. -/
theorem global_wasserstein1_uniform.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (μ_mom : ℕ → ℝ)
    {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ)
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ¬ ((N : ℝ)⁻¹ * ∑ i : Fin N,
            |eigAsc (H ω) (hW.isHermitian ω) i - semicircleClassicalLocation N i.rev| ≤
          (N : ℝ) ^ (-(1 / 12 : ℝ)))} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N1, hN1_ge1, hN1⟩ := mesoscopic_uniform_local_law.{u} hc₁ hc₂ hc₃ μ_mom (D := D + 1)
    (by linarith)
  obtain ⟨N2, hN2_ge1, hN2⟩ := prob_exists_eigenvalue_gt_three_le.{u} hc₁ hc₂ hc₃ μ_mom
    (D := D + 1) (by linarith)
  obtain ⟨N3, hN3_ge1, hN3⟩ := exists_nat_log_le_rpow_gw (δ := 1 / 10) (by norm_num)
  obtain ⟨N4, hN4_ge1, hN4⟩ := exists_nat_rpow_le_gw (C := 500) (δ := 1 / 60)
    (by norm_num) (by norm_num)
  let N₀ : ℕ := max (max N1 N2) (max (max N3 N4) 1048576)
  have hN₀1 : 1 ≤ N₀ := le_trans (by omega : 1 ≤ 1048576)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨N₀, hN₀1, fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := hN₀1.trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_R : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hN_big : (1048576 : ℝ) ≤ N :=
    Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  let η : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  let B : ℝ := (N : ℝ) ^ (-(1 / 5 : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hη_le4 : η ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
      have h4p : (4 : ℝ) ^ (10 : ℕ) ≤ N := by linarith
      have h2 := Real.rpow_le_rpow (by positivity) h4p (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have h3 : ((4 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hinv : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
    dsimp only [η]; rw [Real.rpow_neg hN_pos.le, ← hinv]
    exact inv_anti₀ (by norm_num) h1
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hN_pos _
  have hB_le1 : B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1_R (by norm_num)
  have hB_le_η : B ≤ η := Real.rpow_le_rpow_of_exponent_le hN1_R (by norm_num)
  have hinv_le_η : 1 / (N : ℝ) ≤ η := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1_R (by norm_num)
  let E_loc : Set Ω := {ω : Ω | ¬ ∀ z : ℂ, |z.re| ≤ 4 → η ≤ z.im → z.im ≤ 1 →
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z‖ ≤ B}
  let E_out : Set Ω := {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
    3 < |(hW.isHermitian ω).eigenvalues₀ j|}
  have hsub : {ω : Ω | ¬ ((N : ℝ)⁻¹ * ∑ i : Fin N,
        |eigAsc (H ω) (hW.isHermitian ω) i - semicircleClassicalLocation N i.rev| ≤
      (N : ℝ) ^ (-(1 / 12 : ℝ)))} ⊆ E_loc ∪ E_out := by
    intro ω hω
    by_contra hun; rw [Set.mem_union, not_or] at hun
    have hloc : ∀ z : ℂ, |z.re| ≤ 4 → η ≤ z.im → z.im ≤ 1 →
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z‖ ≤ B := by
      simpa only [E_loc, Set.mem_ofPred_eq, not_not] using hun.1
    have hno_out : ∀ i : Fin N, |eigAsc (H ω) (hW.isHermitian ω) i| ≤ 3 := fun i ↦ by
      by_contra hgt; push Not at hgt
      exact hun.2 ⟨i.rev.cast (Fintype.card_fin N).symm, hgt⟩
    have hcnt := @global_counting_error_of_mesoscopic N ⟨⟨0, by omega⟩⟩ hN_ge1 (H ω)
      (hW.isHermitian ω) η B hη_pos hη_le4 hB_pos.le hB_le1 hno_out hloc
    let δ : ℝ := (90 * η + 2 * η * B + 2 * B * Real.log (η⁻¹) + 16 * B) / Real.pi + 2 * η / Real.pi
    have hlog_bd : Real.log (η⁻¹) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : η⁻¹ = (N : ℝ) ^ (1 / 10 : ℝ) := by
        dsimp only [η]; rw [← Real.rpow_neg hN_pos.le, neg_neg]
      rw [h1, Real.log_rpow hN_pos]
      have h2 := hN3 N
        ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_R
      linarith
    have hBlog : B * Real.log (η⁻¹) ≤ η := by
      calc B * Real.log (η⁻¹) ≤ B * (N : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_bd hB_pos.le
        _ = η := by
            dsimp only [B, η]; rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hδ_le : δ ≤ 68 * η := by
      dsimp only [δ]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hnum : 90 * η + 2 * η * B + 2 * B * Real.log (η⁻¹) + 16 * B + 2 * η ≤ 135 * η := by
        have hηB : η * B ≤ η := mul_le_of_le_one_right hη_pos.le hB_le1
        linarith
      calc (90 * η + 2 * η * B + 2 * B * Real.log (η⁻¹) + 16 * B) / Real.pi + 2 * η / Real.pi
          = (90 * η + 2 * η * B + 2 * B * Real.log (η⁻¹) + 16 * B + 2 * η) / Real.pi := by ring
        _ ≤ (135 * η) / 2 := div_le_div₀ (by positivity) hnum (by norm_num) hpi
        _ ≤ 68 * η := by linarith
    have hδ_nn : 0 ≤ δ := by
      dsimp only [δ]
      have hlog_nn : 0 ≤ Real.log (η⁻¹) :=
        Real.log_nonneg ((one_le_inv₀ hη_pos).mpr (hη_le4.trans (by norm_num)))
      exact add_nonneg (div_nonneg (by positivity) Real.pi_pos.le) (by positivity)
    have hW1 := wasserstein1_le_of_counting_error hN_ge1
      (monotone_eigAsc (H ω) (hW.isHermitian ω)) hno_out hδ_nn hcnt
    have h500 : 6 * (δ + 1 / (N : ℝ)) ≤ (N : ℝ) ^ (-(1 / 12 : ℝ)) := by
      have h1 : (500 : ℝ) ≤ (N : ℝ) ^ (1 / 60 : ℝ) :=
        hN4 N ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
      have hmul := mul_le_mul_of_nonneg_right h1 hη_pos.le
      have hpow : (N : ℝ) ^ (1 / 60 : ℝ) * η = (N : ℝ) ^ (-(1 / 12 : ℝ)) := by
        dsimp only [η]; rw [← Real.rpow_add hN_pos]; congr 1; ring
      linarith
    exact hω (hW1.trans h500)
  have hP1 : P.real E_loc ≤ (N : ℝ) ^ (-(D + 1)) :=
    hN1 N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) P H hW hMom
  have hP2 : P.real E_out ≤ (N : ℝ) ^ (-(D + 1)) :=
    hN2 N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) P H hW hMom
  have hcomb : 2 * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    have hmul := mul_le_mul_of_nonneg_right h2N (Real.rpow_nonneg hN_pos.le (-(D + 1)))
    rw [← Real.rpow_add hN_pos, show (1 : ℝ) + -(D + 1) = -D by ring] at hmul
    exact hmul
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- **GUE (`β = 2`) global Wasserstein-1 concentration**: for any `D > 0`, there exists `N₀ ≥ 1`
such that for all `N ≥ N₀`,
`(N : ℝ)⁻¹ * ∑ i, |eigAsc (gaussianEnsemble 2 N g) _ i - semicircleClassicalLocation N i.rev| ≤
N ^ (-1 / 12)` outside an event of probability at most `N ^ (-D)`. -/
theorem global_wasserstein1_gue {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ) (hN1 : 1 ≤ N), N₀ ≤ N →
      (gaussianMatrixMeasure N).real {g | ¬ ((N : ℝ)⁻¹ * ∑ i : Fin N,
          |eigAsc (gaussianEnsemble 2 N g)
            ((isGeneralizedWignerMatrix_gaussianEnsemble_two N hN1).isHermitian g) i -
          semicircleClassicalLocation N i.rev| ≤ (N : ℝ) ^ (-(1 / 12 : ℝ)))} ≤ (N : ℝ) ^ (-D) := by
  have hM := (hasUniformMoments_def _ _ _).mp hasUniformMoments_gaussianEnsemble_two
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := global_wasserstein1_uniform.{0}
    (c₁ := 1) (c₂ := 1) (c₃ := 0) zero_lt_one le_rfl le_rfl
    (fun p ↦ 4 * Real.exp (1 / 2) * Real.Gamma ((p : ℝ) + 1)) hD
  refine ⟨N₀, hN₀_ge1, fun N hN1 hN ↦ ?_⟩
  exact hN₀ N hN (gaussianMatrixMeasure N) (gaussianEnsemble 2 N)
    (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN1).isAsymptoticWignerMatrix
    (fun p hp i j ↦ (hM p hp).2 N hN1 i j)

end WassersteinOne

end ProbabilityTheory

end
