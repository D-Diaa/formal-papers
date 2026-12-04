module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeSandwich

/-!
# End-to-End Tracy--Widom `TW₂` Edge Universality Bridge

Assembles the complete proof of `ProbabilityTheory.tracy_widom_gue_edge_universality` modulo the
two strong local law inputs (`strong_edge_local_law` and `edge_upper_rigidity`):

1. **Control-parameter and Poisson-tail transfer** (`edgeControl_le_of_re_sub_le`,
   `prob_poissonTail_E_and_G_le`): bounds `edgeControl N ε z` at the smoothing scale `η` and
   Poisson-tail scale `w`, and transfers the Poisson-tail event from `EdgeEnsembleHyp` to the full
   perturbed generalized Gaussian ensemble via `measureReal_fullGauss_bad_le`.
2. **Uniform-in-good-`(T, gB)` edge CDF sandwich** (`edge_cdf_uniform_good_bounds`): combines
   the lower/upper smoothed-count sandwiches, `abs_integral_edgeComparison_le`,
   `goodDetPerturbation_add_smallComplMeanMatrix`, and `GaussianEdgeLimit` to sandwich the
   conditioned Stage 2 top-eigenvalue CDF between `airyFredholmSeries (a ± 2 κ) ± η_err`.
3. **Final Tracy--Widom `TW₂` convergence** (`tracy_widom_gue_edge_universality_of_local_law`):
   integrates over Stage 2 mixtures (`abs_prob_centeredStage1_topEig_le_sub_le`), undoes Stage 1
   truncation and recentering (`prob_topEig_H_le_bounds_centeredStage1`), and squeezes `κ → 0` via
   `continuous_airyFredholmSeries`.
-/

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Matrix Complex Filter Topology
  TauCeti.Probability
open scoped BigOperators NNReal ENNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

/-! ### Section 1: Asymptotic Power Helpers and Poisson-Tail Transfer -/

private lemma eventually_mul_rpow_neg_le_bridge {α C B : ℝ} (hα : 0 < α) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (-α) ≤ B := by
  have ht : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-α)) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul C
  exact (ht.eventually (Iio_mem_nhds hB)).mono fun _ h ↦ h.le

private lemma norm_edge_point_sub_two_le (Ev y : ℝ) (hy : 0 < y) :
    ‖((Ev : ℂ) + (y : ℂ) * I) - 2‖ ≤ |Ev - 2| + y := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (((Ev : ℂ) + (y : ℂ) * I) - 2)
  have hre : (((Ev : ℂ) + (y : ℂ) * I) - 2).re = Ev - 2 := by simp
  have him : (((Ev : ℂ) + (y : ℂ) * I) - 2).im = y := by simp
  rw [hre, him, abs_of_pos hy] at h1
  exact h1

private lemma edgeControl_le_of_re_sub_le {N : ℕ} (hN : 0 < N) (ε : ℝ) {Ev y R : ℝ}
    (hy : 0 < y) (hR : |Ev - 2| + y ≤ R) :
    edgeControl N ε ((Ev : ℂ) + (y : ℂ) * I) ≤
      Real.sqrt (Real.sqrt R / ((N : ℝ) * y)) + 1 / ((N : ℝ) * y) +
        (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set z : ℂ := (Ev : ℂ) + (y : ℂ) * I
  have hzim : z.im = y := by simp [z]
  have hzpos : 0 < z.im := by rwa [hzim]
  rw [edgeControl_def, edgePsi_def, hzim]
  have him_le : (resolventTransform (semicircleReal 0 1) z).im ≤ Real.sqrt R :=
    (im_resolventTransform_semicircleReal_le_sqrt hzpos).trans
      (Real.sqrt_le_sqrt ((norm_edge_point_sub_two_le Ev y hy).trans hR))
  have hsq_le : Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * y)) ≤
      Real.sqrt (Real.sqrt R / ((N : ℝ) * y)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right him_le (by positivity))
  linarith

private lemma measure_pi_ne_top {N : ℕ} {ν : Fin N × Fin N → Measure ℝ}
    (hν : ∀ p, IsProbabilityMeasure (ν p)) (S : Set (Fin N × Fin N → ℝ)) :
    Measure.pi ν S ≠ ⊤ := by
  have hpi : IsProbabilityMeasure (Measure.pi ν) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ hν
  exact ne_top_of_le_ne_top (by rw [@measure_univ _ _ _ hpi]; exact ENNReal.one_ne_top)
    (measure_mono (Set.subset_univ S))

private lemma prob_poissonTail_E_and_G_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_symm : ∀ i j, s' i j = s' j i) (hs'_nn : ∀ i j, 0 ≤ s' i j)
    (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ)) (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (hB_shift : ‖E.B‖ + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 4)
    {E₁ w C_tail β_w p_bad : ℝ} (hw : 0 < w) (hCt_nn : 0 ≤ C_tail)
    (htail_le : C_tail * ((N : ℝ) *
      (4 * (resolventTransform (semicircleReal 0 1) ((E₁ : ℂ) + (w : ℂ) * I)).im +
        4 * w + β_w)) ≤ 1 / 3)
    (hLoc_E : ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
      (Measure.pi E.ν).real Ωᶜ ≤ p_bad ∧
      ∀ g ∈ Ω, ∀ i : Fin N,
        ‖E.res g ((E₁ : ℂ) + (w : ℂ) * I) i i -
          blockResolvent E.B ((E₁ : ℂ) + (w : ℂ) * I) i i‖ ≤ β_w)
    (hLoc_shift : ∀ (B_add : Matrix (Fin N) (Fin N) ℂ) (hBa_herm : B_add.IsHermitian)
      (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
      (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)),
      let E_s := edgeEnsembleHypBlockShift
        (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ)
        hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E_s.ν).real Ωᶜ ≤ p_bad ∧
        ∀ g ∈ Ω, ∀ i : Fin N,
          ‖E_s.res g ((E₁ : ℂ) + (w : ℂ) * I) i i -
            blockResolvent E_s.B ((E₁ : ℂ) + (w : ℂ) * I) i i‖ ≤ β_w) :
    let z := (E₁ : ℂ) + (w : ℂ) * I
    (Measure.pi E.ν).real {g | 1 / 3 < C_tail * (((E.mat g - z • 1)⁻¹).trace).im} ≤ p_bad ∧
    (gaussianMatrixMeasure N).real
        {g | 1 / 3 < C_tail *
          (((gaussianProfileMatrix s' g + (E.B + E.M₂) - z • 1)⁻¹).trace).im} ≤
      p_bad + 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by
  intro z
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hzim : z.im = w := by simp [z]
  have hzpos : 0 < z.im := by rwa [hzim]
  have hB_norm : ‖E.B‖ ≤ 1 / 4 := by
    have hnn : 0 ≤ 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
    linarith
  let Bad : Set (Matrix (Fin N) (Fin N) ℂ) :=
    {A | 1 / 3 < C_tail * (((A - z • 1)⁻¹).trace).im}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_lt measurable_const (measurable_const.mul (measurable_trace_inv_im z))
  constructor
  · obtain ⟨Ω, _, hΩ_prob, hΩ_loc⟩ := hLoc_E
    have hsub : {g | 1 / 3 < C_tail * (((E.mat g - z • 1)⁻¹).trace).im} ⊆ Ωᶜ := by
      intro g hg hgΩ
      have htr := im_trace_inv_le_of_entry_loc E.hB_herm hB_norm hzpos fun i ↦ by
        simpa only [EdgeEnsembleHyp.res_def] using hΩ_loc g hgΩ i
      rw [Fintype.card_fin, hzim] at htr
      have hmul := mul_le_mul_of_nonneg_left htr hCt_nn
      exact not_lt.mpr (hmul.trans htail_le) hg
    exact (measureReal_mono (μ := Measure.pi E.ν) hsub (measure_pi_ne_top E.hν_prob _)).trans
      hΩ_prob
  · refine measureReal_fullGauss_bad_le E hc' hs'_symm hs'_nn hs'_le hs'_off hNlarge hBad_meas
      fun B_add hBa_herm hBa_supp hBa_entry ↦ ?_
    let E_g := edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ
    let E_s := edgeEnsembleHypBlockShift E_g hBa_herm
      (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
    have hBa_op : ‖B_add‖ ≤ 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h := opNorm_le_three_mul_of_blockCoords_entry E.hT hBa_herm hBa_supp
        (by positivity) hBa_entry
      linarith
    have hEs_B_norm : ‖E_s.B‖ ≤ 1 / 4 := by
      have hEq : E_s.B = E.B + B_add := by
        simp only [E_s, E_g, edgeEnsembleHypBlockShift_B, edgeEnsembleHypHybrid_B]
      rw [hEq]; exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨Ω, _, hΩ_prob, hΩ_loc⟩ := hLoc_shift B_add hBa_herm hBa_supp hBa_entry
    have hsub : {g | E_s.mat g ∈ Bad} ⊆ Ωᶜ := by
      intro g hg hgΩ
      have htr := im_trace_inv_le_of_entry_loc E_s.hB_herm hEs_B_norm hzpos fun i ↦ by
        simpa only [EdgeEnsembleHyp.res_def] using hΩ_loc g hgΩ i
      rw [Fintype.card_fin, hzim] at htr
      have hmul := mul_le_mul_of_nonneg_left htr hCt_nn
      exact not_lt.mpr (hmul.trans htail_le) hg
    exact (measureReal_mono (μ := Measure.pi E_s.ν) hsub (measure_pi_ne_top E_s.hν_prob _)).trans
      hΩ_prob

/-! ### Section 2: Comparison-Step and Poisson-Tail Assembly for Abstract `EdgeEnsembleHyp` -/

private lemma topEig_sub_two_mul_rpow_le_iff {N : ℕ} (hN : 0 < N) (x u : ℝ) :
    (N : ℝ) ^ ((2 : ℝ) / 3) * (x - 2) ≤ u ↔ x ≤ 2 + u * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hNpos, neg_div, add_neg_cancel, Real.rpow_zero]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hNpos.le (-(2 : ℝ) / 3))
    have h2 : (N : ℝ) ^ (-(2 : ℝ) / 3) * ((N : ℝ) ^ ((2 : ℝ) / 3) * (x - 2)) = x - 2 := by
      rw [← mul_assoc, mul_comm ((N : ℝ) ^ (-(2 : ℝ) / 3)), hpow, one_mul]
    rw [h2, mul_comm ((N : ℝ) ^ (-(2 : ℝ) / 3)) u] at h1
    linarith
  · intro h
    have h1 := mul_le_mul_of_nonneg_left (show x - 2 ≤ u * (N : ℝ) ^ (-(2 : ℝ) / 3) by linarith)
      (Real.rpow_nonneg hNpos.le ((2 : ℝ) / 3))
    rw [mul_left_comm, hpow, mul_one] at h1; exact h1

private lemma edge_step_comparison
    {N : ℕ} {c₁ c₂ c₃ ε C_M C_v C_4 c' a κ η_err b : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε 20 C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ}
    (hε : 0 < ε) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4) (hc' : 0 < c')
    (hs'_symm : ∀ i j, s' i j = s' j i) (hs'_nn : ∀ i j, 0 ≤ s' i j)
    (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ)) (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNgauss : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (hB_shift : ‖E.B‖ + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    (hb : |b| ≤ |a| + κ)
    (ha_γ : (|a| + κ) * (N : ℝ) ^ (-(min ε 1 / 100)) ≤ 1 / 2)
    (hE2_200 : (N : ℝ) ^ (-(2 : ℝ) / 3 + min ε 1 / 100) ≤ 1 / 200)
    (hβ16 : (N : ℝ) ^ (-(1 : ℝ) / 3 + min ε 1 / 20) + 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 / 16)
    (hβ₀_le : 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + min ε 1 / 32 + min ε 1 / 200) ≤ 1 / 4)
    (hτ_off_le : Real.sqrt 2 * (2 * (N : ℝ) ^ (-stage2OffExp ε)) ≤ 1 / 16)
    (hτ_diag_le : 2 * (N : ℝ) ^ (-stage2DiagExp ε) ≤ 1 / 16)
    (hτ_blk_le : Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    (hr₀_le : 32 * (Real.sqrt 2 * Real.sqrt (8 * max C_v (2 * c' + 1) / (N : ℝ))) ≤ 1 / 4)
    (hβ_im_num : (10 + 64 * Real.sqrt 2 * Real.sqrt (8 * max C_v (2 * c' + 1))) *
      (N : ℝ) ^ (min ε 1 / 32 + min ε 1 / 200 - min ε 1 / 20) ≤ 1)
    (hcomp1_le : (2 * (1 + 2 * (max C_4 (6 * c' ^ 2 + 1) + max C_v (2 * c' + 1)) *
      (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2)) + 14) * (N : ℝ) ^ (-7 : ℝ) ≤ η_err / 8)
    (hcomp2_le : (4096 * edgeCutoffDerivMax * max C_v (2 * c' + 1) * 3 +
      4096 * edgeCutoffDerivMax * max C_v (2 * c' + 1) * 197 +
      80000000 * edgeCutoffDerivMax *
        (2 * max C_4 (6 * c' ^ 2 + 1) + max C_v (2 * c' + 1)) * (19001 + Real.sqrt C_M) +
      4000000000 * edgeCutoffDerivMax * max C_4 (6 * c' ^ 2 + 1) * 3 +
      2 * (max C_4 (6 * c' ^ 2 + 1) + max C_v (2 * c' + 1)) * (12 * edgeCutoffDerivMax) *
        (16 * Real.sqrt (20 * C_M) + 2 * C_M) +
      57344 * edgeCutoffDerivMax * c' +
      6 * gaussTailConst * c' ^ 12) * (N : ℝ) ^ (-min ε 1 / 20) ≤ η_err / 8)
    (hLocH : ∀ S : Finset (Fin N × Fin N),
      let E' := edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNgauss S
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E'.ν).real Ωᶜ ≤ (N : ℝ) ^ (-10 : ℝ) ∧
        ∀ g ∈ Ω,
          (∀ p ∉ blockCoords E'.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
          (∀ z : ℂ, 3 / 2 ≤ z.re → z.re ≤ 4 →
            (N : ℝ) ^ (-1 + (1 : ℝ) / 4) ≤ z.im → z.im ≤ 2 →
            (∀ i j : Fin N, twoStepAdj E'.T i j →
              ‖E'.res g z i j - blockResolvent E'.B z i j‖ ≤
                (N : ℝ) ^ (min ε 1 / 200) * edgeControl N ε z) ∧
            (∀ i j : Fin N, ¬ twoStepAdj E'.T i j →
              ‖E'.res g z i j - blockResolvent E'.B z i j‖ ≤
                (N : ℝ) ^ (min ε 1 / 200) * edgeControl N ε z +
                  16 * ∑ u ∈ comp E'.T i, ∑ v ∈ comp E'.T j, ‖hermOfCoord g u v‖)))
    (hLocS : ∀ (B_add : Matrix (Fin N) (Fin N) ℂ) (hBa_herm : B_add.IsHermitian)
      (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
      (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)),
      let E_s := edgeEnsembleHypBlockShift
        (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNgauss Finset.univ)
        hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E_s.ν).real Ωᶜ ≤ (N : ℝ) ^ (-10 : ℝ) ∧
        ∀ g ∈ Ω,
          (∀ p ∉ blockCoords E_s.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
          (∀ z : ℂ, 3 / 2 ≤ z.re → z.re ≤ 4 →
            (N : ℝ) ^ (-1 + (1 : ℝ) / 4) ≤ z.im → z.im ≤ 2 →
            (∀ i j : Fin N, twoStepAdj E_s.T i j →
              ‖E_s.res g z i j - blockResolvent E_s.B z i j‖ ≤
                (N : ℝ) ^ (min ε 1 / 200) * edgeControl N ε z) ∧
            (∀ i j : Fin N, ¬ twoStepAdj E_s.T i j →
              ‖E_s.res g z i j - blockResolvent E_s.B z i j‖ ≤
                (N : ℝ) ^ (min ε 1 / 200) * edgeControl N ε z +
                  16 * ∑ u ∈ comp E_s.T i, ∑ v ∈ comp E_s.T j, ‖hermOfCoord g u v‖))) :
    let e₀ := min ε 1
    let η : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - e₀ / 32)
    let E₂ : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + e₀ / 100)
    let E₁ : ℝ := 2 + b * (N : ℝ) ^ (-(2 : ℝ) / 3)
    E₁ ≤ E₂ ∧
    |∫ g, gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η) ∂(Measure.pi E.ν) -
        ∫ g, gueEdgeCut (smoothedCount (gaussianProfileMatrix s' g + (E.B + E.M₂)) E₁ E₂ η)
          ∂(gaussianMatrixMeasure N)| ≤ η_err / 4 := by
  intro e₀ η E₂ E₁
  have hN : 0 < N := E.hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have he₀ : 0 < e₀ := lt_min hε zero_lt_one
  have he₀_le : e₀ ≤ 1 := min_le_right ε 1
  set γ : ℝ := e₀ / 100
  set δ_η : ℝ := e₀ / 32
  set δ_loc : ℝ := e₀ / 200
  set α : ℝ := e₀ / 20
  set C_v' : ℝ := max C_v (2 * c' + 1)
  set β₀ : ℝ := 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc)
  set β : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3 + α)
  have hC_v' : 0 < C_v' := lt_max_of_lt_left hC_v
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hNpos _
  have hη_ge_loc : (N : ℝ) ^ (-1 + (1 : ℝ) / 4) ≤ η :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hη_le200 : η ≤ 1 / 200 :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_η, γ]; linarith)).trans hE2_200
  have hη_le2 : η ≤ 2 := hη_le200.trans (by norm_num)
  have hE2_200' : |E₂ - 2| ≤ 1 / 200 := by
    rw [show E₂ - 2 = (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) by ring,
      abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    exact hE2_200
  have hE1_abs : |E₁ - 2| ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
    rw [show E₁ - 2 = b * (N : ℝ) ^ (-(2 : ℝ) / 3) by ring,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    calc |b| * (N : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ (|a| + κ) * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ((|a| + κ) * (N : ℝ) ^ (-γ)) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) :=
          mul_le_mul_of_nonneg_right ha_γ (by positivity)
  have hE1_200 : |E₁ - 2| ≤ 1 / 200 := by linarith [hE1_abs, hE2_200]
  have hE1_le_E2 : E₁ ≤ E₂ := by
    have h1 := (abs_le.mp hE1_abs).2
    dsimp only [E₂]; linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + γ)]
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hEc_η (Ev : ℝ) (hEv : Ev ∈ ({E₁, E₂} : Finset ℝ)) :
      (N : ℝ) ^ δ_loc * edgeControl N ε ((Ev : ℂ) + (η : ℂ) * I) ≤ β₀ := by
    have hEv_abs : |Ev - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
      rcases hEv with rfl | rfl
      · linarith [hE1_abs, Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + γ)]
      · rw [show E₂ - 2 = (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) by ring,
          abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    have hη_le_γ : η ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_η, γ]; linarith)
    have hsum_le : |Ev - 2| + η ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by linarith
    have hc := edgeControl_le_of_re_sub_le hN ε hη_pos hsum_le
    have hRsq : Real.sqrt (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ)) ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ / 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
        show (-(2 : ℝ) / 3 + γ) * (1 / 2) = -(1 : ℝ) / 3 + γ / 2 by ring]
      exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    have hNη : (N : ℝ) * η = (N : ℝ) ^ ((1 : ℝ) / 3 - δ_η) := by
      dsimp only [η]
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hterm1 : Real.sqrt (Real.sqrt (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ)) / ((N : ℝ) * η)) ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η) := by
      calc _ ≤ Real.sqrt ((2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ / 2)) /
              (N : ℝ) ^ ((1 : ℝ) / 3 - δ_η)) :=
            Real.sqrt_le_sqrt (by rw [hNη]; exact div_le_div_of_nonneg_right hRsq (by positivity))
        _ = Real.sqrt (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ / 2 + δ_η)) := by
            congr 1; rw [mul_div_assoc, ← Real.rpow_sub hNpos]; congr 2; ring
        _ = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ / 4 + δ_η / 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ _),
              ← Real.rpow_mul hNpos.le]
            congr 2; ring
        _ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η) :=
            mul_le_mul hs2
              (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [γ, δ_η]; linarith))
              (by positivity) (by norm_num)
    have hterm2 : 1 / ((N : ℝ) * η) = (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η) := by
      rw [hNη, one_div, ← Real.rpow_neg hNpos.le]; congr 1; ring
    have hterm3 : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2Delta_def]; dsimp only [δ_η]; linarith)
    have hsum4 : edgeControl N ε ((Ev : ℂ) + (η : ℂ) * I) ≤
        4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η) := by linarith
    calc (N : ℝ) ^ δ_loc * edgeControl N ε ((Ev : ℂ) + (η : ℂ) * I)
        ≤ (N : ℝ) ^ δ_loc * (4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η)) :=
          mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = β₀ := by
          dsimp only [β₀]; rw [mul_left_comm, ← Real.rpow_add hNpos]; congr 2; ring
  have hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ +
        64 * (Real.sqrt 2 * Real.sqrt (8 * C_v' / (N : ℝ))) ≤ β := by
    intro Ev hEv
    have hEv_abs : |Ev - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
      rcases hEv with rfl | rfl
      · linarith [hE1_abs, Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + γ)]
      · rw [show E₂ - 2 = (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) by ring,
          abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    have hη_le_γ : η ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_η, γ]; linarith)
    have hsq_Ev : Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖ ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc) := by
      calc Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖
          ≤ Real.sqrt (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ)) :=
            Real.sqrt_le_sqrt ((norm_edge_point_sub_two_le Ev η hη_pos).trans (by linarith))
        _ = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ / 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ _),
              ← Real.rpow_mul hNpos.le]
            congr 2; ring
        _ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc) :=
            mul_le_mul hs2
              (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [γ, δ_η, δ_loc]; linarith))
              (by positivity) (by norm_num)
    have hη_le_base : η ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_η, δ_loc]; linarith)
    have hr0_le_base : 64 * (Real.sqrt 2 * Real.sqrt (8 * C_v' / (N : ℝ))) ≤
        64 * Real.sqrt 2 * Real.sqrt (8 * C_v') * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc) := by
      have hsq : Real.sqrt (8 * C_v' / (N : ℝ)) =
          Real.sqrt (8 * C_v') * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow (N : ℝ),
          ← Real.rpow_neg hNpos.le, neg_div]
      rw [hsq, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_η, δ_loc]; linarith))
        (by positivity)
    have hsum_le : 2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ +
          64 * (Real.sqrt 2 * Real.sqrt (8 * C_v' / (N : ℝ))) ≤
        (10 + 64 * Real.sqrt 2 * Real.sqrt (8 * C_v')) *
          (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc) := by
      dsimp only [β₀]; linarith
    calc _ ≤ (10 + 64 * Real.sqrt 2 * Real.sqrt (8 * C_v')) *
            (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc) := hsum_le
      _ = ((10 + 64 * Real.sqrt 2 * Real.sqrt (8 * C_v')) *
            (N : ℝ) ^ (δ_η + δ_loc - α)) * β := by
          dsimp only [β]
          rw [mul_assoc (10 + 64 * Real.sqrt 2 * Real.sqrt (8 * C_v')), ← Real.rpow_add hNpos]
          congr 2; ring
      _ ≤ 1 * β := mul_le_mul_of_nonneg_right hβ_im_num (by positivity)
      _ = β := one_mul _
  have hcomp := abs_integral_edgeComparison_le E hc' hs'_symm hs'_nn hs'_le hs'_off hNgauss
    hB_shift (E₁ := E₁) (E₂ := E₂) (η := η) (β₀ := β₀) (β := β) (p_bad := (N : ℝ) ^ (-10 : ℝ))
    hE1_200 hE2_200' hη_pos hη_le200 (by positivity) hβ16 (by positivity) hβ₀_le
    hτ_off_le hτ_diag_le hτ_blk_le hr₀_le hβ_im (by positivity)
    (fun S ↦ by
      obtain ⟨Ω, hΩm, hΩp, hΩl⟩ := hLocH S
      refine ⟨Ω, hΩm, hΩp, fun g hg ↦ ⟨(hΩl g hg).1, fun Ev hEv ↦ ?_⟩⟩
      have hEv_200 : |Ev - 2| ≤ 1 / 200 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
        rcases hEv with rfl | rfl <;> assumption
      have hre1 : 3 / 2 ≤ ((Ev : ℂ) + (η : ℂ) * I).re := by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]; linarith [(abs_le.mp hEv_200).1]
      have hre2 : ((Ev : ℂ) + (η : ℂ) * I).re ≤ 4 := by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]; linarith [(abs_le.mp hEv_200).2]
      have him : ((Ev : ℂ) + (η : ℂ) * I).im = η := by simp
      have hz := (hΩl g hg).2 ((Ev : ℂ) + (η : ℂ) * I) hre1 hre2 (by rwa [him]) (by rwa [him])
      exact ⟨fun i j h2 ↦ (hz.1 i j h2).trans (hEc_η Ev hEv),
        fun i j h2 ↦ by linarith [hz.2 i j h2, hEc_η Ev hEv]⟩)
    (fun B_add hBa_herm hBa_supp hBa_entry ↦ by
      obtain ⟨Ω, hΩm, hΩp, hΩl⟩ := hLocS B_add hBa_herm hBa_supp hBa_entry
      refine ⟨Ω, hΩm, hΩp, fun g hg Ev hEv i j h2 ↦ ?_⟩
      have hEv_200 : |Ev - 2| ≤ 1 / 200 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
        rcases hEv with rfl | rfl <;> assumption
      have hre1 : 3 / 2 ≤ ((Ev : ℂ) + (η : ℂ) * I).re := by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]; linarith [(abs_le.mp hEv_200).1]
      have hre2 : ((Ev : ℂ) + (η : ℂ) * I).re ≤ 4 := by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]; linarith [(abs_le.mp hEv_200).2]
      have him : ((Ev : ℂ) + (η : ℂ) * I).im = η := by simp
      exact (((hΩl g hg).2 ((Ev : ℂ) + (η : ℂ) * I) hre1 hre2 (by rwa [him])
        (by rwa [him])).1 i j h2).trans (hEc_η Ev hEv))
  exact ⟨hE1_le_E2, hcomp.trans (edge_comp_rhs_le hN hε hC_M hC_v hC_4 hc' hcomp1_le hcomp2_le)⟩

private lemma edge_step_poisson_tail
    {N : ℕ} {c₁ c₂ c₃ ε C_M C_v C_4 c' a κ b : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε 20 C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ}
    (hε : 0 < ε) (hc' : 0 < c') (hκ : 0 < κ)
    (hs'_symm : ∀ i j, s' i j = s' j i) (hs'_nn : ∀ i j, 0 ≤ s' i j)
    (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ)) (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNgauss : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (hB_shift : ‖E.B‖ + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    (hb : |b| ≤ |a| + κ)
    (ha_γ : (|a| + κ) * (N : ℝ) ^ (-(min ε 1 / 100)) ≤ 1 / 2)
    (ha_w : (|a| + κ) * (N : ℝ) ^ (-(min ε 1 / 80)) ≤ 1)
    (hE2_200 : (N : ℝ) ^ (-(2 : ℝ) / 3 + min ε 1 / 100) ≤ 1 / 200)
    (htail_num : (16 / κ + 32) * (N : ℝ) ^ (-min ε 1 / 80) ≤ 1 / 3)
    (hLocE : ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
      (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-10 : ℝ) ∧
      ∀ g ∈ Ω,
        (∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
        (∀ z : ℂ, 3 / 2 ≤ z.re → z.re ≤ 4 →
          (N : ℝ) ^ (-1 + (1 : ℝ) / 4) ≤ z.im → z.im ≤ 2 →
          (∀ i j : Fin N, twoStepAdj E.T i j →
            ‖E.res g z i j - blockResolvent E.B z i j‖ ≤
              (N : ℝ) ^ (min ε 1 / 200) * edgeControl N ε z) ∧
          (∀ i j : Fin N, ¬ twoStepAdj E.T i j →
            ‖E.res g z i j - blockResolvent E.B z i j‖ ≤
              (N : ℝ) ^ (min ε 1 / 200) * edgeControl N ε z +
                16 * ∑ u ∈ comp E.T i, ∑ v ∈ comp E.T j, ‖hermOfCoord g u v‖)))
    (hLocS : ∀ (B_add : Matrix (Fin N) (Fin N) ℂ) (hBa_herm : B_add.IsHermitian)
      (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
      (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)),
      let E_s := edgeEnsembleHypBlockShift
        (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNgauss Finset.univ)
        hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E_s.ν).real Ωᶜ ≤ (N : ℝ) ^ (-10 : ℝ) ∧
        ∀ g ∈ Ω,
          (∀ p ∉ blockCoords E_s.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
          (∀ z : ℂ, 3 / 2 ≤ z.re → z.re ≤ 4 →
            (N : ℝ) ^ (-1 + (1 : ℝ) / 4) ≤ z.im → z.im ≤ 2 →
            (∀ i j : Fin N, twoStepAdj E_s.T i j →
              ‖E_s.res g z i j - blockResolvent E_s.B z i j‖ ≤
                (N : ℝ) ^ (min ε 1 / 200) * edgeControl N ε z) ∧
            (∀ i j : Fin N, ¬ twoStepAdj E_s.T i j →
              ‖E_s.res g z i j - blockResolvent E_s.B z i j‖ ≤
                (N : ℝ) ^ (min ε 1 / 200) * edgeControl N ε z +
                  16 * ∑ u ∈ comp E_s.T i, ∑ v ∈ comp E_s.T j, ‖hermOfCoord g u v‖))) :
    let e₀ := min ε 1
    let l : ℝ := κ * (N : ℝ) ^ (-(2 : ℝ) / 3)
    let w : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + e₀ / 80)
    let η : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - e₀ / 32)
    let E₂ : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + e₀ / 100)
    let E₁ : ℝ := 2 + b * (N : ℝ) ^ (-(2 : ℝ) / 3)
    (Measure.pi E.ν).real {g | 1 / 3 < (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
      (((E.mat g - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹).trace).im} ≤ (N : ℝ) ^ (-10 : ℝ) ∧
    (gaussianMatrixMeasure N).real {g | 1 / 3 < (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
      (((gaussianProfileMatrix s' g + (E.B + E.M₂) -
        ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹).trace).im} ≤
      (N : ℝ) ^ (-10 : ℝ) + 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by
  intro e₀ l w η E₂ E₁
  have hN : 0 < N := E.hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have he₀ : 0 < e₀ := lt_min hε zero_lt_one
  have he₀_le : e₀ ≤ 1 := min_le_right ε 1
  set γ : ℝ := e₀ / 100
  set δ_w : ℝ := e₀ / 80
  set δ_η : ℝ := e₀ / 32
  set δ_loc : ℝ := e₀ / 200
  set β_w : ℝ := 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_loc)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hNpos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hNpos _
  have hw_ge_loc : (N : ℝ) ^ (-1 + (1 : ℝ) / 4) ≤ w :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hw_le2 : w ≤ 2 :=
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)).trans (by norm_num)
  have hE1_abs : |E₁ - 2| ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
    rw [show E₁ - 2 = b * (N : ℝ) ^ (-(2 : ℝ) / 3) by ring,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    calc |b| * (N : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ (|a| + κ) * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ((|a| + κ) * (N : ℝ) ^ (-γ)) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) :=
          mul_le_mul_of_nonneg_right ha_γ (by positivity)
  have hE1_w : |E₁ - 2| ≤ w := by
    rw [show E₁ - 2 = b * (N : ℝ) ^ (-(2 : ℝ) / 3) by ring,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    calc |b| * (N : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ (|a| + κ) * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ((|a| + κ) * (N : ℝ) ^ (-δ_w)) * w := by
          dsimp only [w]; rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right ha_w hw_pos.le
      _ = w := one_mul _
  have hE1_200 : |E₁ - 2| ≤ 1 / 200 := by linarith [hE1_abs, hE2_200]
  have hE1_le_E2 : E₁ ≤ E₂ := by
    have h1 := (abs_le.mp hE1_abs).2
    dsimp only [E₂]; linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + γ)]
  have hE_diff : E₂ - E₁ ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
    have h1 := (abs_le.mp hE1_abs).1
    dsimp only [E₂]; linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + γ)]
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hEc_w : (N : ℝ) ^ δ_loc * edgeControl N ε ((E₁ : ℂ) + (w : ℂ) * I) ≤ β_w := by
    have hsum_le : |E₁ - 2| + w ≤ 2 * w := by linarith
    have hc := edgeControl_le_of_re_sub_le hN ε hw_pos hsum_le
    have hRsq : Real.sqrt (2 * w) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2) := by
      dsimp only [w]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
        show (-(2 : ℝ) / 3 + δ_w) * (1 / 2) = -(1 : ℝ) / 3 + δ_w / 2 by ring]
      exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    have hNw : (N : ℝ) * w = (N : ℝ) ^ ((1 : ℝ) / 3 + δ_w) := by
      dsimp only [w]
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hterm1 : Real.sqrt (Real.sqrt (2 * w) / ((N : ℝ) * w)) ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      calc _ ≤ Real.sqrt ((2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2)) /
              (N : ℝ) ^ ((1 : ℝ) / 3 + δ_w)) :=
            Real.sqrt_le_sqrt (by rw [hNw]; exact div_le_div_of_nonneg_right hRsq (by positivity))
        _ = Real.sqrt (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_w / 2)) := by
            congr 1; rw [mul_div_assoc, ← Real.rpow_sub hNpos]; congr 2; ring
        _ = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - δ_w / 4) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ _),
              ← Real.rpow_mul hNpos.le]
            congr 2; ring
        _ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul hs2
              (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_w]; linarith))
              (by positivity) (by norm_num)
    have hterm2 : 1 / ((N : ℝ) * w) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [hNw, one_div, ← Real.rpow_neg hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_w]; linarith)
    have hterm3 : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2Delta_def]; linarith)
    have hsum4 : edgeControl N ε ((E₁ : ℂ) + (w : ℂ) * I) ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      linarith
    calc (N : ℝ) ^ δ_loc * edgeControl N ε ((E₁ : ℂ) + (w : ℂ) * I)
        ≤ (N : ℝ) ^ δ_loc * (4 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = β_w := by
          dsimp only [β_w]; rw [mul_left_comm, ← Real.rpow_add hNpos]; congr 2; ring
  have htail_det : (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
      ((N : ℝ) * (4 * (resolventTransform (semicircleReal 0 1) ((E₁ : ℂ) + (w : ℂ) * I)).im +
        4 * w + β_w)) ≤ 1 / 3 := by
    have him_w : (resolventTransform (semicircleReal 0 1) ((E₁ : ℂ) + (w : ℂ) * I)).im ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2) := by
      have h1 := im_resolventTransform_semicircleReal_le_sqrt (z := (E₁ : ℂ) + (w : ℂ) * I)
        (by simpa using hw_pos)
      have h2 : ‖((E₁ : ℂ) + (w : ℂ) * I) - 2‖ ≤ 2 * w :=
        (norm_edge_point_sub_two_le E₁ w hw_pos).trans (by linarith)
      calc _ ≤ Real.sqrt (2 * w) := h1.trans (Real.sqrt_le_sqrt h2)
        _ = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2) := by
            dsimp only [w]
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ _),
              ← Real.rpow_mul hNpos.le]
            congr 2; ring
        _ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2) :=
            mul_le_mul_of_nonneg_right hs2 (by positivity)
    have hw_le_im : w ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_w]; linarith)
    have hβw_le : β_w ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ_loc, δ_w]; linarith))
        (by norm_num)
    have htr_le : (N : ℝ) * (4 * (resolventTransform (semicircleReal 0 1)
          ((E₁ : ℂ) + (w : ℂ) * I)).im + 4 * w + β_w) ≤
        16 * (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2) := by
      have hsum : 4 * (resolventTransform (semicircleReal 0 1) ((E₁ : ℂ) + (w : ℂ) * I)).im +
          4 * w + β_w ≤ 16 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2) := by linarith
      calc _ ≤ (N : ℝ) * (16 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_w / 2)) :=
            mul_le_mul_of_nonneg_left hsum hNpos.le
        _ = 16 * (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2) := by
            rw [mul_left_comm]
            conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hNpos]; congr 2; ring
    have hpi_le : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    have hηw_l : η * w / l * (16 * (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2)) =
        (16 / κ) * (N : ℝ) ^ (-e₀ / 80) := by
      dsimp only [η, w, l, δ_w, δ_η]
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hNpos.le]
      have hpow : (N : ℝ) ^ (-(2 : ℝ) / 3 - e₀ / 32) * (N : ℝ) ^ (-(2 : ℝ) / 3 + e₀ / 80) *
          (N : ℝ) ^ (-(-(2 : ℝ) / 3)) * (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 80 / 2) =
          (N : ℝ) ^ (-e₀ / 80) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        congr 1; ring
      calc _ = (16 / κ) * ((N : ℝ) ^ (-(2 : ℝ) / 3 - e₀ / 32) *
            (N : ℝ) ^ (-(2 : ℝ) / 3 + e₀ / 80) * (N : ℝ) ^ (-(-(2 : ℝ) / 3)) *
            (N : ℝ) ^ ((2 : ℝ) / 3 + e₀ / 80 / 2)) := by rw [div_eq_mul_inv]; ring
        _ = (16 / κ) * (N : ℝ) ^ (-e₀ / 80) := by rw [hpow]
    have hηE_w : η * (E₂ - E₁) / w * (16 * (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2)) ≤
        32 * (N : ℝ) ^ (-e₀ / 80) := by
      have h1 : η * (E₂ - E₁) / w ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ - δ_w - δ_η) := by
        calc η * (E₂ - E₁) / w
            ≤ η * (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ)) / w :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hE_diff hη_pos.le) hw_pos.le
          _ = 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ - δ_w - δ_η) := by
              dsimp only [η, w]
              rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
              have hp : (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_η) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) *
                  (N : ℝ) ^ (-(-(2 : ℝ) / 3 + δ_w)) =
                  (N : ℝ) ^ (-(2 : ℝ) / 3 + γ - δ_w - δ_η) := by
                rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
              calc _ = 2 * ((N : ℝ) ^ (-(2 : ℝ) / 3 - δ_η) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) *
                    (N : ℝ) ^ (-(-(2 : ℝ) / 3 + δ_w))) := by ring
                _ = _ := by rw [hp]
      calc _ ≤ (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ - δ_w - δ_η)) *
              (16 * (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 32 * (N : ℝ) ^ (γ - δ_w / 2 - δ_η) := by
            have hp : (N : ℝ) ^ (-(2 : ℝ) / 3 + γ - δ_w - δ_η) *
                (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2) = (N : ℝ) ^ (γ - δ_w / 2 - δ_η) := by
              rw [← Real.rpow_add hNpos]; congr 1; ring
            calc _ = 32 * ((N : ℝ) ^ (-(2 : ℝ) / 3 + γ - δ_w - δ_η) *
                  (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2)) := by ring
              _ = _ := by rw [hp]
        _ ≤ 32 * (N : ℝ) ^ (-e₀ / 80) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [γ, δ_w, δ_η]; linarith))
              (by norm_num)
    have hfac_nn : 0 ≤ η * w / l + η * (E₂ - E₁) / w := by
      have : 0 ≤ E₂ - E₁ := sub_nonneg.mpr hE1_le_E2; positivity
    have hm_im_nn :
        0 ≤ (resolventTransform (semicircleReal 0 1) ((E₁ : ℂ) + (w : ℂ) * I)).im :=
      (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) (by simpa using hw_pos)).le
    calc (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
            ((N : ℝ) * (4 * (resolventTransform (semicircleReal 0 1)
              ((E₁ : ℂ) + (w : ℂ) * I)).im + 4 * w + β_w))
        ≤ 1 * ((η * w / l + η * (E₂ - E₁) / w) * (16 * (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2))) := by
          rw [mul_assoc]
          exact mul_le_mul hpi_le (mul_le_mul_of_nonneg_left htr_le hfac_nn)
            (by positivity) zero_le_one
      _ = η * w / l * (16 * (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2)) +
            η * (E₂ - E₁) / w * (16 * (N : ℝ) ^ ((2 : ℝ) / 3 + δ_w / 2)) := by ring
      _ ≤ (16 / κ) * (N : ℝ) ^ (-e₀ / 80) + 32 * (N : ℝ) ^ (-e₀ / 80) :=
          add_le_add hηw_l.le hηE_w
      _ = (16 / κ + 32) * (N : ℝ) ^ (-e₀ / 80) := by ring
      _ ≤ 1 / 3 := htail_num
  have hre_E1_1 : 3 / 2 ≤ ((E₁ : ℂ) + (w : ℂ) * I).re := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]; linarith [(abs_le.mp hE1_200).1]
  have hre_E1_2 : ((E₁ : ℂ) + (w : ℂ) * I).re ≤ 4 := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]; linarith [(abs_le.mp hE1_200).2]
  have him_w : ((E₁ : ℂ) + (w : ℂ) * I).im = w := by simp
  exact prob_poissonTail_E_and_G_le E hc' hs'_symm hs'_nn hs'_le hs'_off hNgauss
    (by linarith : ‖E.B‖ + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 4)
    hw_pos (by have : 0 ≤ E₂ - E₁ := sub_nonneg.mpr hE1_le_E2; positivity) htail_det
    (by
      obtain ⟨Ω, hΩm, hΩp, hΩl⟩ := hLocE
      exact ⟨Ω, hΩm, hΩp, fun g hg i ↦
        (((hΩl g hg).2 _ hre_E1_1 hre_E1_2 (by rwa [him_w]) (by rwa [him_w])).1 i i
          ((twoStepAdj_def _ _ _).mpr (Or.inl rfl))).trans hEc_w⟩)
    (fun B_add hBa_herm hBa_supp hBa_entry ↦ by
      obtain ⟨Ω, hΩm, hΩp, hΩl⟩ := hLocS B_add hBa_herm hBa_supp hBa_entry
      exact ⟨Ω, hΩm, hΩp, fun g hg i ↦
        (((hΩl g hg).2 _ hre_E1_1 hre_E1_2 (by rwa [him_w]) (by rwa [him_w])).1 i i
          ((twoStepAdj_def _ _ _).mpr (Or.inl rfl))).trans hEc_w⟩)

/-! ### Section 3: Uniform-in-Good-`(T, gB)` Edge CDF Sandwich -/

private lemma edge_cdf_eventually_bounds
    {ε M ε_D c' C_M C_v' C_4' a κ η_err : ℝ}
    (hε : 0 < ε) (hε_D : 0 < ε_D) (hC_v' : 0 < C_v') (hη_err : 0 < η_err) :
    let e₀ : ℝ := min ε 1
    let γ : ℝ := e₀ / 100
    let δ_w : ℝ := e₀ / 80
    let δ_η : ℝ := e₀ / 32
    let δ_loc : ℝ := e₀ / 200
    let α : ℝ := e₀ / 20
    let K_comp1 : ℝ :=
      2 * (1 + 2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax * (5 + C_M) ^ 2)) + 14
    let K_comp2 : ℝ := 4096 * edgeCutoffDerivMax * C_v' * 3 +
      4096 * edgeCutoffDerivMax * C_v' * 197 +
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') * (19001 + Real.sqrt C_M) +
      4000000000 * edgeCutoffDerivMax * C_4' * 3 +
      2 * (C_4' + C_v') * (12 * edgeCutoffDerivMax) * (16 * Real.sqrt (20 * C_M) + 2 * C_M) +
      57344 * edgeCutoffDerivMax * c' +
      6 * gaussTailConst * c' ^ 12
    ∃ N_ev : ℕ, ∀ N ≥ N_ev,
      (2 ≤ N ∧
        4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ) ∧
        20 * (N : ℝ) ^ (-stage1OffExp ε) + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16 ∧
        12 * (N : ℝ) ^ (-stage1OffExp ε) + 192 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ ε_D ∧
        (|a| + κ) * (N : ℝ) ^ (-γ) ≤ 1 / 2 ∧
        (|a| + κ) * (N : ℝ) ^ (-δ_w) ≤ 1 ∧
        (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) ≤ 1 / 200 ∧
        κ * (N : ℝ) ^ (-γ / 2) ≤ 1 / 2 ∧
        (N : ℝ) ^ (-γ / 2) ≤ 1 / 2) ∧
      ((N : ℝ) ^ (-(1 : ℝ) / 3 + α) + 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 / 16 ∧
        4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc) ≤ 1 / 4 ∧
        Real.sqrt 2 * (2 * (N : ℝ) ^ (-stage2OffExp ε)) ≤ 1 / 16 ∧
        2 * (N : ℝ) ^ (-stage2DiagExp ε) ≤ 1 / 16 ∧
        Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16 ∧
        32 * (Real.sqrt 2 * Real.sqrt (8 * C_v' / (N : ℝ))) ≤ 1 / 4 ∧
        (10 + 64 * Real.sqrt 2 * Real.sqrt (8 * C_v')) * (N : ℝ) ^ (δ_η + δ_loc - α) ≤ 1 ∧
        (2 / Real.pi) * (κ⁻¹ * (N : ℝ) ^ (-δ_η)) ≤ 1 / 3 ∧
        (16 / κ + 32) * (N : ℝ) ^ (-e₀ / 80) ≤ 1 / 3) ∧
      (K_comp1 * (N : ℝ) ^ (-7 : ℝ) ≤ η_err / 8 ∧
        K_comp2 * (N : ℝ) ^ (-e₀ / 20) ≤ η_err / 8 ∧
        (N : ℝ) ^ (-10 : ℝ) + 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) ≤ η_err / 4 ∧
        (N : ℝ) ^ (-10 : ℝ) ≤ η_err / 4) := by
  intro e₀ γ δ_w δ_η δ_loc α K_comp1 K_comp2
  have he₀ : 0 < e₀ := lt_min hε zero_lt_one
  have he₀_le : e₀ ≤ 1 := min_le_right ε 1
  have hγ : 0 < γ := by positivity
  have hgt : 0 ≤ gaussTailConst := gaussTailConst_pos.le
  have hEvA : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧
      4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ) ∧
      20 * (N : ℝ) ^ (-stage1OffExp ε) + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16 ∧
      12 * (N : ℝ) ^ (-stage1OffExp ε) + 192 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ ε_D ∧
      (|a| + κ) * (N : ℝ) ^ (-γ) ≤ 1 / 2 ∧
      (|a| + κ) * (N : ℝ) ^ (-δ_w) ≤ 1 ∧
      (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) ≤ 1 / 200 ∧
      κ * (N : ℝ) ^ (-γ / 2) ≤ 1 / 2 ∧
      (N : ℝ) ^ (-γ / 2) ≤ 1 / 2 := by
    have hso : 0 < stage1OffExp ε := by rw [stage1OffExp_def]; positivity
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le_bridge (α := 2) (C := 4 * gaussTailConst * (c' + 1) ^ 13)
        (B := 1) (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le_bridge (α := stage1OffExp ε) (C := 20) (B := 1 / 32)
        hso (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := 1 / 3) (C := 6) (B := 1 / 32)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := stage1OffExp ε) (C := 12) (B := ε_D / 2)
        hso (by positivity),
      eventually_mul_rpow_neg_le_bridge (α := 1 / 2) (C := 192 * (M + 1)) (B := ε_D / 2)
        (by norm_num) (by positivity),
      eventually_mul_rpow_neg_le_bridge (α := γ) (C := |a| + κ) (B := 1 / 2)
        hγ (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := δ_w) (C := |a| + κ) (B := 1)
        (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le_bridge (α := (2 : ℝ) / 3 - γ) (C := 1) (B := 1 / 200)
        (by dsimp only [γ]; linarith) (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := γ / 2) (C := max κ 1) (B := 1 / 2)
        (by positivity) (by norm_num)] with N hN2 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [← neg_div] at h3 h5 h9
    refine ⟨hN2, ?_, by linarith, by linarith, h6, h7, ?_, ?_, ?_⟩
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h1; linarith
    · simpa only [one_mul, show -((2 : ℝ) / 3 - γ) = -(2 : ℝ) / 3 + γ by ring] using h8
    · exact (mul_le_mul_of_nonneg_right (le_max_left κ 1) (by positivity)).trans h9
    · simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (le_max_right κ 1) (by positivity)).trans h9
  have hEvB : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(1 : ℝ) / 3 + α) + 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 / 16 ∧
      4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + δ_η + δ_loc) ≤ 1 / 4 ∧
      Real.sqrt 2 * (2 * (N : ℝ) ^ (-stage2OffExp ε)) ≤ 1 / 16 ∧
      2 * (N : ℝ) ^ (-stage2DiagExp ε) ≤ 1 / 16 ∧
      Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16 ∧
      32 * (Real.sqrt 2 * Real.sqrt (8 * C_v' / (N : ℝ))) ≤ 1 / 4 ∧
      (10 + 64 * Real.sqrt 2 * Real.sqrt (8 * C_v')) * (N : ℝ) ^ (δ_η + δ_loc - α) ≤ 1 ∧
      (2 / Real.pi) * (κ⁻¹ * (N : ℝ) ^ (-δ_η)) ≤ 1 / 3 ∧
      (16 / κ + 32) * (N : ℝ) ^ (-e₀ / 80) ≤ 1 / 3 := by
    have hs2o : 0 < stage2OffExp ε := by rw [stage2OffExp_def, stage2Delta_def]; positivity
    have hs2d : 0 < stage2DiagExp ε := by rw [stage2DiagExp_def, stage2Delta_def]; positivity
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le_bridge (α := (1 : ℝ) / 3 - α) (C := 1) (B := 1 / 32)
        (by dsimp only [α]; linarith) (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := stage2OffExp ε) (C := 576) (B := 1 / 32)
        hs2o (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := (1 : ℝ) / 3 - δ_η - δ_loc) (C := 4) (B := 1 / 4)
        (by dsimp only [δ_η, δ_loc]; linarith) (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := stage2OffExp ε) (C := 2 * Real.sqrt 2) (B := 1 / 16)
        hs2o (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := stage2DiagExp ε) (C := 2) (B := 1 / 16)
        hs2d (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := (1 : ℝ) / 3) (C := Real.sqrt 2) (B := 1 / 16)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := (1 : ℝ) / 2)
        (C := 32 * Real.sqrt 2 * Real.sqrt (8 * C_v')) (B := 1 / 4)
        (by norm_num) (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := α - δ_η - δ_loc)
        (C := 10 + 64 * Real.sqrt 2 * Real.sqrt (8 * C_v')) (B := 1)
        (by dsimp only [α, δ_η, δ_loc]; linarith) zero_lt_one,
      eventually_mul_rpow_neg_le_bridge (α := δ_η) (C := (2 / Real.pi) * κ⁻¹) (B := 1 / 3)
        (by positivity) (by norm_num),
      eventually_mul_rpow_neg_le_bridge (α := e₀ / 80) (C := 16 / κ + 32) (B := 1 / 3)
        (by positivity) (by norm_num)] with N hN2 h1 h1b h2 h3 h4 h5 h6 h7 h8 h9
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [← neg_div] at h5 h6
    refine ⟨?_, ?_, ?_, h4, h5, ?_, ?_, ?_, ?_⟩
    · have h1' : (N : ℝ) ^ (-(1 : ℝ) / 3 + α) ≤ 1 / 32 := by
        simpa only [one_mul, show -((1 : ℝ) / 3 - α) = -(1 : ℝ) / 3 + α by ring] using h1
      linarith
    · simpa only [show -((1 : ℝ) / 3 - δ_η - δ_loc) = -(1 : ℝ) / 3 + δ_η + δ_loc by ring] using h2
    · linarith [show Real.sqrt 2 * (2 * (N : ℝ) ^ (-stage2OffExp ε)) =
        2 * Real.sqrt 2 * (N : ℝ) ^ (-stage2OffExp ε) by ring]
    · have hsq : Real.sqrt (8 * C_v' / (N : ℝ)) =
          Real.sqrt (8 * C_v') * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow (N : ℝ),
          ← Real.rpow_neg hNpos.le, neg_div]
      rw [hsq]
      linarith [show 32 * (Real.sqrt 2 * (Real.sqrt (8 * C_v') * (N : ℝ) ^ (-(1 : ℝ) / 2))) =
        32 * Real.sqrt 2 * Real.sqrt (8 * C_v') * (N : ℝ) ^ (-(1 : ℝ) / 2) by ring]
    · simpa only [show -(α - δ_η - δ_loc) = δ_η + δ_loc - α by ring] using h7
    · linarith [show (2 / Real.pi) * (κ⁻¹ * (N : ℝ) ^ (-δ_η)) =
        (2 / Real.pi) * κ⁻¹ * (N : ℝ) ^ (-δ_η) by ring]
    · simpa only [neg_div] using h9
  have hEvC : ∀ᶠ N : ℕ in atTop,
      K_comp1 * (N : ℝ) ^ (-7 : ℝ) ≤ η_err / 8 ∧
      K_comp2 * (N : ℝ) ^ (-e₀ / 20) ≤ η_err / 8 ∧
      (N : ℝ) ^ (-10 : ℝ) + 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) ≤ η_err / 4 ∧
      (N : ℝ) ^ (-10 : ℝ) ≤ η_err / 4 := by
    filter_upwards [
      eventually_mul_rpow_neg_le_bridge (α := 7) (C := K_comp1) (B := η_err / 8)
        (by norm_num) (by positivity),
      eventually_mul_rpow_neg_le_bridge (α := e₀ / 20) (C := K_comp2) (B := η_err / 8)
        (by positivity) (by positivity),
      eventually_mul_rpow_neg_le_bridge (α := 2) (C := 1 + 6 * gaussTailConst * c' ^ 12)
        (B := η_err / 4) (by norm_num) (by positivity),
      Filter.eventually_ge_atTop 2] with N h1 h2 h3 hN2
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h10_2 : (N : ℝ) ^ (-10 : ℝ) ≤ (N : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    refine ⟨h1, by simpa only [neg_div] using h2, ?_, ?_⟩
    · linarith [show (1 + 6 * gaussTailConst * c' ^ 12) * (N : ℝ) ^ (-2 : ℝ) =
        (N : ℝ) ^ (-2 : ℝ) + 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) by ring]
    · have hnn : 0 ≤ 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by positivity
      linarith [show (1 + 6 * gaussTailConst * c' ^ 12) * (N : ℝ) ^ (-2 : ℝ) =
        (N : ℝ) ^ (-2 : ℝ) + 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) by ring]
  exact Filter.eventually_atTop.mp (hEvA.and (hEvB.and hEvC))

private lemma edge_cdf_uniform_good_bounds
    (hStrong : ∀ {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ δ D : ℝ},
      0 < c₁ → c₁ ≤ c₂ → 0 ≤ c₃ → 0 < ε →
      0 < C_B → 0 < C_M → 0 < C_v → 0 < C_4 →
      0 < γ → γ < 1 → 0 < δ → 0 < D →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
        ∃ Ω : Set (Fin N × Fin N → ℝ),
          MeasurableSet Ω ∧
          (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ g ∈ Ω,
            (∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
            (∀ z : ℂ, 3 / 2 ≤ z.re → z.re ≤ 4 →
              (N : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ 2 →
              (∀ i j : Fin N, twoStepAdj E.T i j →
                ‖E.res g z i j - blockResolvent E.B z i j‖ ≤
                  (N : ℝ) ^ δ * edgeControl N ε z) ∧
              (∀ i j : Fin N, ¬ twoStepAdj E.T i j →
                ‖E.res g z i j - blockResolvent E.B z i j‖ ≤
                  (N : ℝ) ^ δ * edgeControl N ε z +
                    16 * ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖)))
    (hRig : ∀ {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ D : ℝ},
      0 < c₁ → c₁ ≤ c₂ → 0 ≤ c₃ → 0 < ε →
      0 < C_B → 0 < C_M → 0 < C_v → 0 < C_4 →
      0 < γ → γ < stage2Delta ε → 0 < D →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
        (Measure.pi E.ν).real {g | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) <
          (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using E.hN⟩} ≤ (N : ℝ) ^ (-D))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hsym : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M)
    (a : ℝ) {κ η_err : ℝ} (hκ : 0 < κ) (hη_err : 0 < η_err) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (hN : 0 < N) (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
      (T : Finset (Fin N × Fin N)) (hG : GoodGraph N ε T)
      (gB : Fin N × Fin N → ℝ) (hBN : GoodBlockNorms N ε T gB)
      (hB0 : ∀ p ∉ blockCoords T, gB p = 0),
      let E := edgeEnsembleHypSmallComplCentered hN hε hM (hW N hN) (hsym N hN)
        (hmem N hN) (hmom N hN) hNlarge hG hBN hB0
      airyFredholmSeries (a - 2 * κ) - η_err ≤
        (Measure.pi E.ν).real {g | (E.isHermitian_mat g).eigenvalues₀
          ⟨0, by simpa using hN⟩ ≤ 2 + a * (N : ℝ) ^ (-(2 : ℝ) / 3)} ∧
      (Measure.pi E.ν).real {g | (E.isHermitian_mat g).eigenvalues₀
          ⟨0, by simpa using hN⟩ ≤ 2 + a * (N : ℝ) ^ (-(2 : ℝ) / 3)} ≤
        airyFredholmSeries (a + 2 * κ) + η_err := by
  have hW1 := (isAsymptoticWignerMatrix_def (H 1) (P 1) c₁ c₂ c₃).mp (hW 1 zero_lt_one)
  have hc₁ : 0 < c₁ := hW1.1
  have hc₁₂ : c₁ ≤ c₂ := hW1.2.1
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂
  have hc₃ : 0 ≤ c₃ := hW1.2.2.1
  set e₀ : ℝ := min ε 1
  have he₀ : 0 < e₀ := lt_min hε zero_lt_one
  have he₀_le : e₀ ≤ 1 := min_le_right ε 1
  set t : ℝ := min (c₁ / 2) (1 / 8)
  have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
  have ht_c₁ : t ≤ c₁ / 2 := min_le_left _ _
  have ht1 : t ≤ 1 / 8 := min_le_right _ _
  set c' : ℝ := c₂ + t
  have hc' : 0 < c' := by linarith
  set γ : ℝ := e₀ / 100
  set δ_w : ℝ := e₀ / 80
  set δ_η : ℝ := e₀ / 32
  set δ_loc : ℝ := e₀ / 200
  set α : ℝ := e₀ / 20
  have hγ : 0 < γ := by positivity
  have hγ_half_lt : γ / 2 < stage2Delta ε := by
    rw [stage2Delta_def]; dsimp only [γ, e₀]; linarith
  set C_M : ℝ := 16384 * (M + 1) ^ 2
  set C_v : ℝ := 7000 * (M + 1) ^ 2
  set C_4 : ℝ := 1024 * (M + 1)
  set C_v' : ℝ := max C_v (2 * c' + 1)
  set C_4' : ℝ := max C_4 (6 * c' ^ 2 + 1)
  set C_D : ℝ := max (40 + 40960 * (M + 1) ^ 2) (3 + 64 * (M + 1))
  set δ_D : ℝ := e₀ / 24
  have hC_M : 0 < C_M := by positivity
  have hC_v : 0 < C_v := by positivity
  have hC_4 : 0 < C_4 := by positivity
  have hC_v' : 0 < C_v' := lt_max_of_lt_left hC_v
  have hC_4' : 0 < C_4' := lt_max_of_lt_left hC_4
  have hC_D : 0 < C_D := lt_max_of_lt_left (by positivity)
  have hδ_D : 0 < δ_D := by positivity
  let s_prof : (N : ℕ) → Fin N → Fin N → ℝ := fun N i j ↦
    if hN : 0 < N then ∫ ω, ‖H N ω i j‖ ^ 2 ∂(P N) else 0
  have hs_symm : ∀ (N : ℕ) u v, s_prof N u v = s_prof N v u := fun N u v ↦ by
    by_cases hN : 0 < N
    · simp only [s_prof, dite_eq_left hN]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      have hh := congrFun (congrFun ((hW N hN).isHermitian ω).eq u) v
      simp only [Matrix.conjTranspose_apply] at hh; rw [← hh, norm_star]
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ u)
  have hs_nn : ∀ (N : ℕ) u v, 0 ≤ s_prof N u v := fun N u v ↦ by
    by_cases hN : 0 < N
    · simp only [s_prof, dite_eq_left hN]; exact integral_nonneg fun _ ↦ sq_nonneg _
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ u)
  have hs_le : ∀ (N : ℕ) u v, s_prof N u v ≤ c₂ / (N : ℝ) := fun N u v ↦ by
    by_cases hN : 0 < N
    · simp only [s_prof, dite_eq_left hN]
      exact ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.2.2.2.2.2.2 u v
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ u)
  have hs_ge : ∀ (N : ℕ) u v, u ≠ v → c₁ / (N : ℝ) ≤ s_prof N u v := fun N u v huv ↦ by
    by_cases hN : 0 < N
    · simp only [s_prof, dite_eq_left hN]
      exact ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.2.2.2.2.2.1 u v huv
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ u)
  have hs_row : ∀ (N : ℕ) i, |∑ j : Fin N, s_prof N i j - 1| ≤ c₃ / (N : ℝ) := fun N i ↦ by
    by_cases hN : 0 < N
    · simp only [s_prof, dite_eq_left hN]
      exact ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.2.2.2.2.1 i
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ i)
  let s' : (N : ℕ) → Fin N → Fin N → ℝ := fun N i j ↦
    if i = j then s_prof N i i + t / (N : ℝ) else s_prof N i j
  have hs'_symm_all : ∀ N u v, s' N u v = s' N v u := fun N u v ↦ by
    dsimp only [s']
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv, hs_symm N u v]
  have hs'_le_all : ∀ N u v, s' N u v ≤ (c₂ + t) / (N : ℝ) := fun N u v ↦ by
    by_cases hN : 0 < N
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [s']
      split_ifs
      · rw [add_div]
        exact add_le_add (hs_le N u u) le_rfl
      · exact (hs_le N u v).trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ u)
  have hs'_ge_all : ∀ (N : ℕ) u v, t / (N : ℝ) ≤ s' N u v := fun N u v ↦ by
    by_cases hN : 0 < N
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [s']
      split_ifs with huv
      · linarith [hs_nn N u u]
      · exact (div_le_div_of_nonneg_right (by linarith) hNpos.le).trans (hs_ge N u v huv)
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ u)
  have hs'_row_all : ∀ N i, |∑ j : Fin N, s' N i j - 1| ≤ (c₃ + t) / (N : ℝ) := fun N i ↦ by
    by_cases hN : 0 < N
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hsum : ∑ j : Fin N, s' N i j = (∑ j : Fin N, s_prof N i j) + t / (N : ℝ) := by
        have hsplit : ∀ j : Fin N, s' N i j =
            s_prof N i j + (if j = i then t / (N : ℝ) else 0) := fun j ↦ by
          dsimp only [s']
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
      rw [hsum, show (∑ j : Fin N, s_prof N i j) + t / (N : ℝ) - 1 =
          (∑ j : Fin N, s_prof N i j - 1) + t / (N : ℝ) by ring]
      calc |(∑ j : Fin N, s_prof N i j - 1) + t / (N : ℝ)|
          ≤ |∑ j : Fin N, s_prof N i j - 1| + |t / (N : ℝ)| := abs_add_le _ _
        _ ≤ c₃ / (N : ℝ) + t / (N : ℝ) := by
            gcongr
            · exact hs_row N i
            · rw [abs_of_nonneg (div_nonneg ht0.le hNpos.le)]
        _ = (c₃ + t) / (N : ℝ) := by rw [add_div]
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ i)
  obtain ⟨N_locE, hLocE_all⟩ := hStrong (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (ε := ε)
    (C_B := 20) (C_M := C_M) (C_v := C_v) (C_4 := C_4)
    (γ := 1 / 4) (δ := δ_loc) (D := 10)
    hc₁ hc₁₂ hc₃ hε (by norm_num) hC_M hC_v hC_4 (by norm_num) (by norm_num) (by positivity)
    (by norm_num)
  obtain ⟨N_locH, hLocH_all⟩ := hStrong (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (ε := ε)
    (C_B := 20) (C_M := C_M) (C_v := C_v') (C_4 := C_4')
    (γ := 1 / 4) (δ := δ_loc) (D := 10)
    hc₁ hc₁₂ hc₃ hε (by norm_num) hC_M hC_v' hC_4' (by norm_num) (by norm_num) (by positivity)
    (by norm_num)
  obtain ⟨N_locS, hLocS_all⟩ := hStrong (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (ε := ε)
    (C_B := 2 * 20 + 56) (C_M := C_M) (C_v := C_v') (C_4 := C_4')
    (γ := 1 / 4) (δ := δ_loc) (D := 10)
    hc₁ hc₁₂ hc₃ hε (by norm_num) hC_M hC_v' hC_4' (by norm_num) (by norm_num) (by positivity)
    (by norm_num)
  obtain ⟨N_rigE, hRigE_all⟩ := hRig (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (ε := ε)
    (C_B := 20) (C_M := C_M) (C_v := C_v) (C_4 := C_4)
    (γ := γ / 2) (D := 10)
    hc₁ hc₁₂ hc₃ hε (by norm_num) hC_M hC_v hC_4 (by positivity) hγ_half_lt (by norm_num)
  obtain ⟨ε_cdfU, hε_cdfU, N_cdfU, hCdfU_all⟩ :=
    exists_uniform_perturbed_generalized_gaussian_edge_cdf_close ht0
      (by positivity : 0 ≤ c₂ + t) (by positivity : 0 ≤ c₃ + t) hC_D hδ_D
      s' hs'_symm_all hs'_le_all hs'_ge_all hs'_row_all (a + 2 * κ)
      (show 0 < η_err / 4 by positivity)
  obtain ⟨ε_cdfL, hε_cdfL, N_cdfL, hCdfL_all⟩ :=
    exists_uniform_perturbed_generalized_gaussian_edge_cdf_close ht0
      (by positivity : 0 ≤ c₂ + t) (by positivity : 0 ≤ c₃ + t) hC_D hδ_D
      s' hs'_symm_all hs'_le_all hs'_ge_all hs'_row_all (a - 2 * κ)
      (show 0 < η_err / 4 by positivity)
  obtain ⟨ε_rigG, hε_rigG, N_rigG, hRigG_all⟩ :=
    exists_uniform_perturbed_generalized_gaussian_upper_tail_lt ht0
      (by positivity : 0 ≤ c₂ + t) (by positivity : 0 ≤ c₃ + t) hC_D hδ_D
      s' hs'_symm_all hs'_le_all hs'_ge_all hs'_row_all
      (show 0 < γ / 2 by positivity) (show 0 < η_err / 4 by positivity)
  set ε_D : ℝ := min ε_cdfU (min ε_cdfL ε_rigG)
  have hε_D : 0 < ε_D := lt_min hε_cdfU (lt_min hε_cdfL hε_rigG)
  obtain ⟨N_ev, hEv⟩ := edge_cdf_eventually_bounds (M := M) (c' := c') (C_M := C_M)
    (C_4' := C_4') (a := a) (κ := κ) hε hε_D hC_v' hη_err
  refine ⟨max N_ev (max N_locE (max N_locH (max N_locS
      (max N_rigE (max N_cdfU (max N_cdfL N_rigG)))))),
    fun N hNge hN hNlarge T hG gB hBN hB0 ↦ ?_⟩
  intro E
  have hN_ev : N_ev ≤ N := (le_max_left _ _).trans hNge
  have hN_locE : N_locE ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hNge
  have hN_locH : N_locH ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNge
  have hN_locS : N_locS ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hNge
  have hN_rigE : N_rigE ≤ N :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hNge
  have hN_cdfU : N_cdfU ≤ N :=
    ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNge
  have hN_cdfL : N_cdfL ≤ N :=
    (((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hNge
  have hN_rigG : N_rigG ≤ N :=
    (((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hNge
  obtain ⟨⟨hN2, hNgauss, hB_shift_num, hD_op_num, ha_γ, ha_w, hE2_200, hκ_γ2, hγ2_half⟩,
    ⟨hβ16, hβ₀_le, hτ_off_le, hτ_diag_le, hτ_blk_le, hr₀_le, hβ_im_num, hscale_num, htail_num⟩,
    ⟨hcomp1_le, hcomp2_le, htailG_le, hrigE_err⟩⟩ := hEv N hN_ev
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hs'_symm : ∀ i j, s' N i j = s' N j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [s', ite_eq_right hij, ite_eq_right (Ne.symm hij), hs_symm N i j]
  have hs'_nn : ∀ i j, 0 ≤ s' N i j := fun i j ↦ by
    dsimp only [s']; split_ifs
    · exact add_nonneg (hs_nn N i i) (by positivity)
    · exact hs_nn N i j
  have hs'_le : ∀ i j, s' N i j ≤ c' / (N : ℝ) := fun i j ↦ by
    dsimp only [s']; split_ifs
    · rw [add_div]; exact add_le_add (hs_le N i i) le_rfl
    · exact (hs_le N i j).trans (div_le_div_of_nonneg_right (by linarith : c₂ ≤ c') hNpos.le)
  have hs'_off : ∀ i j, i ≠ j → s' N i j = E.s i j := fun i j hij ↦ by
    simp only [s', ite_eq_right hij, s_prof, dite_eq_left hN, E,
      edgeEnsembleHypSmallComplCentered_s]
  have hB_shift : ‖E.B‖ + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16 := by
    have hBo := E.hB_op; linarith
  set l : ℝ := κ * (N : ℝ) ^ (-(2 : ℝ) / 3)
  set w : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + δ_w)
  set η : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_η)
  set E₂ : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ)
  have hl_pos : 0 < l := by positivity
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hNpos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hNpos _
  have hlw : l ≤ w := by
    have h1 : κ * (N : ℝ) ^ (-δ_w) ≤ 1 := by
      have : κ ≤ |a| + κ := by linarith [abs_nonneg a]
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans ha_w
    calc l = (κ * (N : ℝ) ^ (-δ_w)) * w := by
          dsimp only [l, w]; rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right h1 hw_pos.le
      _ = w := one_mul _
  have hscale : (2 / Real.pi) * (η / l) ≤ 1 / 3 := by
    have heq : η / l = κ⁻¹ * (N : ℝ) ^ (-δ_η) := by
      dsimp only [η, l]
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hNpos.le,
        mul_left_comm, ← Real.rpow_add hNpos]
      congr 2; ring
    rwa [heq]
  have hE2_sub_l : 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ / 2) ≤ E₂ - l := by
    have hl_le : l ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
      calc l = (κ * (N : ℝ) ^ (-γ / 2)) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ / 2) := by
            dsimp only [l]; rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ / 2) :=
            mul_le_mul_of_nonneg_right hκ_γ2 (by positivity)
        _ ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by norm_num)
    have hhalf_le : (N : ℝ) ^ (-(2 : ℝ) / 3 + γ / 2) ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
      calc (N : ℝ) ^ (-(2 : ℝ) / 3 + γ / 2)
          = (N : ℝ) ^ (-γ / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
        _ ≤ (1 / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) :=
            mul_le_mul_of_nonneg_right hγ2_half (by positivity)
    dsimp only [E₂]; linarith
  obtain ⟨hD_herm, hD_op, hD_frob, hD_diag⟩ :=
    goodDetPerturbation_add_smallComplMeanMatrix hN hε hM (hW N hN) (hmem N hN) (hmom N hN)
      hNlarge hG hBN hB0
  have hD_eq : hermOfCoord gB +
      smallComplMeanMatrix (coordLawStage1 ε (P N) (H N)) (stage2Cutoff N ε) T = E.B + E.M₂ := by
    dsimp only [E]
    rw [edgeEnsembleHypSmallComplCentered_B, edgeEnsembleHypSmallComplCentered_M₂]
  rw [hD_eq] at hD_herm hD_op hD_frob hD_diag
  have hD_norm : ‖E.B + E.M₂‖ ≤ ε_D := hD_op.trans hD_op_num
  have hD_diag' : (∑ i : Fin N, ‖(E.B + E.M₂) i i‖) / (N : ℝ) ≤
      C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) :=
    hD_diag.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hD_frob' : (∑ i : Fin N, ∑ j : Fin N, ‖(E.B + E.M₂) i j‖ ^ 2) / (N : ℝ) ≤
      C_D * (N : ℝ) ^ (-(2 : ℝ) / 3 - δ_D) :=
    hD_frob.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hmeas_E : Measurable (E.mat) := by
    have hc : Continuous fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g + (E.B + E.M₂) :=
      (continuous_hermOfCoord N).add continuous_const
    have heq : E.mat = fun g ↦ hermOfCoord g + (E.B + E.M₂) :=
      funext fun g ↦ EdgeEnsembleHyp.mat_def E g
    rw [heq]; exact hc.measurable
  have hmeas_G : Measurable (fun g : Fin N × Fin N → ℝ ↦
      gaussianProfileMatrix (s' N) g + (E.B + E.M₂)) :=
    ((continuous_gaussianProfileMatrix (s' N)).add continuous_const).measurable
  have hpiE : IsProbabilityMeasure (Measure.pi E.ν) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ E.hν_prob
  have hCompStep (b : ℝ) (hb : |b| ≤ |a| + κ) :=
    edge_step_comparison E hε hC_M hC_v hC_4 hc' hs'_symm hs'_nn hs'_le hs'_off
      hNgauss hB_shift hb ha_γ hE2_200 hβ16 hβ₀_le hτ_off_le hτ_diag_le hτ_blk_le hr₀_le
      hβ_im_num hcomp1_le hcomp2_le
      (fun S ↦ hLocH_all N hN_locH (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNgauss S))
      (fun B_add hBa_herm hBa_supp hBa_entry ↦ hLocS_all N hN_locS
        (edgeEnsembleHypBlockShift
          (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNgauss Finset.univ)
          hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij))
          hBa_entry))
  have hTailStep (b : ℝ) (hb : |b| ≤ |a| + κ) :=
    edge_step_poisson_tail E hε hc' hκ hs'_symm hs'_nn hs'_le hs'_off
      hNgauss hB_shift hb ha_γ ha_w hE2_200 htail_num (hLocE_all N hN_locE E)
      (fun B_add hBa_herm hBa_supp hBa_entry ↦ hLocS_all N hN_locS
        (edgeEnsembleHypBlockShift
          (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNgauss Finset.univ)
          hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij))
          hBa_entry))
  -- Assemble the lower and upper bounds via the two-sided sandwich!
  have hcdf_eq (u : ℝ) :
      {g : Fin N × Fin N → ℝ |
          ((isHermitian_gaussianProfileMatrix (s' N) g).add hD_herm).eigenvalues₀
            ⟨0, by simpa using hN⟩ ≤ 2 + u * (N : ℝ) ^ (-(2 : ℝ) / 3)} =
      {g : Fin N × Fin N → ℝ | (N : ℝ) ^ ((2 : ℝ) / 3) *
          (((isHermitian_gaussianProfileMatrix (s' N) g).add hD_herm).eigenvalues₀
            ⟨0, by simpa using hN⟩ - 2) ≤ u} := by
    ext g; exact (topEig_sub_two_mul_rpow_le_iff hN _ u).symm
  have hrigE : (Measure.pi E.ν).real {g | E₂ - l < (E.isHermitian_mat g).eigenvalues₀
        ⟨0, by simpa using hN⟩} ≤ (N : ℝ) ^ (-10 : ℝ) :=
    (measureReal_mono (μ := Measure.pi E.ν) (fun g hg ↦ lt_of_le_of_lt hE2_sub_l hg)
      (measure_pi_ne_top E.hν_prob _)).trans (hRigE_all N hN_rigE E)
  have hrigG : (gaussianMatrixMeasure N).real
      {g | E₂ - l < ((isHermitian_gaussianProfileMatrix (s' N) g).add hD_herm).eigenvalues₀
        ⟨0, by simpa using hN⟩} < η_err / 4 :=
    (measureReal_mono fun g hg ↦ lt_of_le_of_lt hE2_sub_l hg).trans_lt
      (hRigG_all hN hN_rigG (E.B + E.M₂) hD_herm
        (hD_norm.trans ((min_le_right _ _).trans (min_le_right _ _))) hD_diag' hD_frob')
  have hcdfU := hCdfU_all hN hN_cdfU (E.B + E.M₂) hD_herm
    (hD_norm.trans (min_le_left _ _)) hD_diag' hD_frob'
  have hcdfL := hCdfL_all hN hN_cdfL (E.B + E.M₂) hD_herm
    (hD_norm.trans ((min_le_right _ _).trans (min_le_left _ _))) hD_diag' hD_frob'
  constructor
  · -- Lower bound: shift `E₁ = 2 + (a - κ) N^{-2/3}` so `E₁ + l = 2 + a N^{-2/3}`
    have hb_lo : |a - κ| ≤ |a| + κ := by have := abs_sub a κ; linarith [abs_of_pos hκ]
    obtain ⟨hE1_le0, hcomp_lo0⟩ := hCompStep (a - κ) hb_lo
    obtain ⟨_, htailG0⟩ := hTailStep (a - κ) hb_lo
    set E₁ := 2 + (a - κ) * (N : ℝ) ^ (-(2 : ℝ) / 3)
    have hE1_le : E₁ ≤ E₂ := hE1_le0
    have hcomp_lo :
        |∫ g, gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η) ∂(Measure.pi E.ν) -
            ∫ g, gueEdgeCut (smoothedCount (gaussianProfileMatrix (s' N) g + (E.B + E.M₂))
              E₁ E₂ η) ∂(gaussianMatrixMeasure N)| ≤ η_err / 4 := hcomp_lo0
    have htailG : (gaussianMatrixMeasure N).real
        {x | 1 / 3 < (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
          (((gaussianProfileMatrix (s' N) x + (E.B + E.M₂) -
            ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹).trace).im} ≤
        (N : ℝ) ^ (-10 : ℝ) + 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := htailG0
    have hlo_G := prob_topEig_le_sub_le_integral_edgeCutoff (μ := gaussianMatrixMeasure N)
      hN hmeas_G (fun g ↦ (isHermitian_gaussianProfileMatrix (s' N) g).add hD_herm)
      hE1_le hη_pos hl_pos hlw
    have hup_E := @integral_edgeCutoff_le_prob_topEig_le_add _ _ (Measure.pi E.ν) hpiE N hN
      E.mat hmeas_E E.isHermitian_mat E₁ E₂ η l hη_pos hl_pos hscale
    have hE1_sub : E₁ - l = 2 + (a - 2 * κ) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      dsimp only [E₁, l]; ring
    have hE1_add : E₁ + l = 2 + a * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      dsimp only [E₁, l]; ring
    rw [hE1_sub, hcdf_eq (a - 2 * κ)] at hlo_G
    rw [hE1_add] at hup_E
    linarith [(abs_le.mp hcdfL.le).1, (abs_le.mp hcomp_lo).1, hlo_G, hup_E, htailG, htailG_le,
      hrigE, hrigE_err]
  · -- Upper bound: shift `E₁ = 2 + (a + κ) N^{-2/3}` so `E₁ - l = 2 + a N^{-2/3}`
    have hb_up : |a + κ| ≤ |a| + κ := by have := abs_add_le a κ; linarith [abs_of_pos hκ]
    obtain ⟨hE1_le0, hcomp_up0⟩ := hCompStep (a + κ) hb_up
    obtain ⟨htailE0, _⟩ := hTailStep (a + κ) hb_up
    set E₁ := 2 + (a + κ) * (N : ℝ) ^ (-(2 : ℝ) / 3)
    have hE1_le : E₁ ≤ E₂ := hE1_le0
    have hcomp_up :
        |∫ g, gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η) ∂(Measure.pi E.ν) -
            ∫ g, gueEdgeCut (smoothedCount (gaussianProfileMatrix (s' N) g + (E.B + E.M₂))
              E₁ E₂ η) ∂(gaussianMatrixMeasure N)| ≤ η_err / 4 := hcomp_up0
    have htailE : (Measure.pi E.ν).real
        {x | 1 / 3 < (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
          (((E.mat x - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹).trace).im} ≤ (N : ℝ) ^ (-10 : ℝ) := htailE0
    have hlo_E := @prob_topEig_le_sub_le_integral_edgeCutoff _ _ (Measure.pi E.ν) hpiE N hN
      E.mat hmeas_E E.isHermitian_mat E₁ E₂ η l w hE1_le hη_pos hl_pos hlw
    have hup_G := integral_edgeCutoff_le_prob_topEig_le_add (μ := gaussianMatrixMeasure N)
      hN hmeas_G (fun g ↦ (isHermitian_gaussianProfileMatrix (s' N) g).add hD_herm)
      hη_pos hl_pos hscale (E₁ := E₁) (E₂ := E₂)
    have hE1_sub : E₁ - l = 2 + a * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      dsimp only [E₁, l]; ring
    have hE1_add : E₁ + l = 2 + (a + 2 * κ) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      dsimp only [E₁, l]; ring
    rw [hE1_sub] at hlo_E
    rw [hE1_add, hcdf_eq (a + 2 * κ)] at hup_G
    linarith [(abs_le.mp hcdfU.le).2, (abs_le.mp hcomp_up).2, hlo_E, hup_G, htailE, hrigE_err,
      hrigG]

/-! ### Section 4: Final Tracy--Widom `TW₂` Edge Universality Assembly -/

/-- End-to-end Tracy--Widom `TW₂` edge universality theorem, parameterized by the strong edge
local semicircle law and edge upper rigidity theorems. -/
theorem tracy_widom_gue_edge_universality_of_local_law
    (hStrong : ∀ {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ δ D : ℝ},
      0 < c₁ → c₁ ≤ c₂ → 0 ≤ c₃ → 0 < ε →
      0 < C_B → 0 < C_M → 0 < C_v → 0 < C_4 →
      0 < γ → γ < 1 → 0 < δ → 0 < D →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
        ∃ Ω : Set (Fin N × Fin N → ℝ),
          MeasurableSet Ω ∧
          (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ g ∈ Ω,
            (∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
            (∀ z : ℂ, 3 / 2 ≤ z.re → z.re ≤ 4 →
              (N : ℝ) ^ (-1 + γ) ≤ z.im → z.im ≤ 2 →
              (∀ i j : Fin N, twoStepAdj E.T i j →
                ‖E.res g z i j - blockResolvent E.B z i j‖ ≤
                  (N : ℝ) ^ δ * edgeControl N ε z) ∧
              (∀ i j : Fin N, ¬ twoStepAdj E.T i j →
                ‖E.res g z i j - blockResolvent E.B z i j‖ ≤
                  (N : ℝ) ^ δ * edgeControl N ε z +
                    16 * ∑ a ∈ comp E.T i, ∑ b ∈ comp E.T j, ‖hermOfCoord g a b‖)))
    (hRig : ∀ {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ D : ℝ},
      0 < c₁ → c₁ ≤ c₂ → 0 ≤ c₃ → 0 < ε →
      0 < C_B → 0 < C_M → 0 < C_v → 0 < C_4 →
      0 < γ → γ < stage2Delta ε → 0 < D →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
        (Measure.pi E.ν).real {g | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ) <
          (E.isHermitian_mat g).eigenvalues₀ ⟨0, by simpa using E.hN⟩} ≤ (N : ℝ) ^ (-D))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hsym : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) (s : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      Filter.atTop (nhds (airyFredholmSeries s)) := by
  rw [Metric.tendsto_atTop]
  intro δ_tgt hδ_tgt
  obtain ⟨r_c, hr_c_pos, hr_c⟩ := Metric.continuousAt_iff.mp
    continuous_airyFredholmSeries.continuousAt (δ_tgt / 4) (by positivity)
  set κ : ℝ := r_c / 4
  have hκ : 0 < κ := by positivity
  have hAiry_close (u : ℝ) (hu : |u - s| ≤ 3 * κ) :
      |airyFredholmSeries u - airyFredholmSeries s| < δ_tgt / 4 := by
    have hd : dist u s < r_c := by rw [Real.dist_eq]; dsimp only [κ] at hu ⊢; linarith
    simpa only [Real.dist_eq] using hr_c hd
  obtain ⟨N_up, hUp⟩ := edge_cdf_uniform_good_bounds hStrong hRig P H hε hM hW hsym hmem hmom
    (s + κ) hκ (show 0 < δ_tgt / 4 by positivity)
  obtain ⟨N_lo, hLo⟩ := edge_cdf_uniform_good_bounds hStrong hRig P H hε hM hW hsym hmem hmom
    (s - κ) hκ (show 0 < δ_tgt / 4 by positivity)
  set e₀ : ℝ := min ε 1
  have he₀ : 0 < e₀ := lt_min hε zero_lt_one
  have hEv : ∀ᶠ N : ℕ in atTop,
      64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) ∧
      2 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4 - e₀ / 8) ≤ κ * (N : ℝ) ^ (-(2 : ℝ) / 3) ∧
      2 * (M + 1) * (N : ℝ) ^ (-e₀ / 8) ≤ δ_tgt / 8 ∧
      2 * (1 + |airyFredholmSeries s|) * (600100 * (M + 1) ^ 3 * (N : ℝ) ^ (-e₀ / 24)) ≤
        δ_tgt / 8 := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le_bridge (α := (2 : ℝ) / 3) (C := 64 * (M + 1)) (B := 1)
        (by norm_num) zero_lt_one,
      eventually_mul_rpow_neg_le_bridge (α := (1 : ℝ) / 12 + e₀ / 8) (C := 2 * (M + 1)) (B := κ)
        (by positivity) hκ,
      eventually_mul_rpow_neg_le_bridge (α := e₀ / 8) (C := 2 * (M + 1)) (B := δ_tgt / 8)
        (by positivity) (by positivity),
      eventually_mul_rpow_neg_le_bridge (α := e₀ / 24)
        (C := 2 * (1 + |airyFredholmSeries s|) * (600100 * (M + 1) ^ 3)) (B := δ_tgt / 8)
        (by positivity) (by positivity)] with N hN2 h1 h2 h3 h4
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨?_, ?_, by simpa only [neg_div] using h3, ?_⟩
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h1; linarith
    · have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le (-(2 : ℝ) / 3))
      rw [mul_assoc, ← Real.rpow_add hNpos] at hm
      simpa only [show -((1 : ℝ) / 12 + e₀ / 8) + -(2 : ℝ) / 3 = -(3 : ℝ) / 4 - e₀ / 8 by ring]
        using hm
    · rw [← mul_assoc] at h4; simpa only [mul_assoc, neg_div] using h4
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨max N_ev (max N_up N_lo), fun n hn ↦ ?_⟩
  set N : ℕ := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge_ev : N_ev ≤ N := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
  have hNge_up : N_up ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
  have hNge_lo : N_lo ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
  obtain ⟨hNlarge, hΔ_le, htr_le, hmix_le⟩ := hN_ev N hNge_ev
  set r : ℝ := 2 + s * (N : ℝ) ^ (-(2 : ℝ) / 3)
  set r_up : ℝ := 2 + (s + κ) * (N : ℝ) ^ (-(2 : ℝ) / 3)
  set r_lo : ℝ := 2 + (s - κ) * (N : ℝ) ^ (-(2 : ℝ) / 3)
  have hGood_up := abs_prob_centeredStage1_topEig_le_sub_le hN hε hM (hW N hN) (hsym N hN)
    (hmem N hN) (hmom N hN) hNlarge (r := r_up) (L := airyFredholmSeries s) (η_err := δ_tgt / 2)
    (by positivity) fun T hG gB hBN hB0 ↦ by
      have ⟨hL, hU⟩ := hUp N hNge_up hN hNlarge T hG gB hBN hB0
      have hc1 := hAiry_close (s + κ + 2 * κ) (by
        rw [show s + κ + 2 * κ - s = 3 * κ by ring, abs_of_pos (by positivity)])
      have hc2 := hAiry_close (s + κ - 2 * κ) (by
        rw [show s + κ - 2 * κ - s = -κ by ring, abs_neg, abs_of_pos hκ]; linarith)
      dsimp only [r_up]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hc2.le).1], by linarith [(abs_le.mp hc1.le).2]⟩
  have hGood_lo := abs_prob_centeredStage1_topEig_le_sub_le hN hε hM (hW N hN) (hsym N hN)
    (hmem N hN) (hmom N hN) hNlarge (r := r_lo) (L := airyFredholmSeries s) (η_err := δ_tgt / 2)
    (by positivity) fun T hG gB hBN hB0 ↦ by
      have ⟨hL, hU⟩ := hLo N hNge_lo hN hNlarge T hG gB hBN hB0
      have hc1 := hAiry_close (s - κ + 2 * κ) (by
        rw [show s - κ + 2 * κ - s = κ by ring, abs_of_pos hκ]; linarith)
      have hc2 := hAiry_close (s - κ - 2 * κ) (by
        rw [show s - κ - 2 * κ - s = -(3 * κ) by ring, abs_neg, abs_of_pos (by positivity)])
      dsimp only [r_lo]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hc2.le).1], by linarith [(abs_le.mp hc1.le).2]⟩
  have ⟨hSt1_lo, hSt1_up⟩ := prob_topEig_H_le_bounds_centeredStage1 hN hε hM (hW N hN)
    (hmem N hN) (hmom N hN) r
  have hr_up : r + 2 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4 - e₀ / 8) ≤ r_up := by
    dsimp only [r, r_up]; rw [add_mul]; linarith
  have hr_lo : r_lo ≤ r - 2 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4 - e₀ / 8) := by
    dsimp only [r, r_lo]; rw [sub_mul]; linarith
  have hmono_up : (P N).real {ω | (isHermitian_centeredStage1 ε (P N) (H N) ω).eigenvalues₀
        ⟨0, by simpa using hN⟩ ≤ r + 2 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4 - e₀ / 8)} ≤
      (P N).real {ω | (isHermitian_centeredStage1 ε (P N) (H N) ω).eigenvalues₀
        ⟨0, by simpa using hN⟩ ≤ r_up} :=
    measureReal_mono fun ω hω ↦ le_trans hω hr_up
  have hmono_lo : (P N).real {ω | (isHermitian_centeredStage1 ε (P N) (H N) ω).eigenvalues₀
        ⟨0, by simpa using hN⟩ ≤ r_lo} ≤
      (P N).real {ω | (isHermitian_centeredStage1 ε (P N) (H N) ω).eigenvalues₀
        ⟨0, by simpa using hN⟩ ≤ r - 2 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 4 - e₀ / 8)} :=
    measureReal_mono fun ω hω ↦ le_trans hω hr_lo
  have hset_eq : {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s} =
      {ω | ((hW N hN).isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} := by
    ext ω
    have hcast : ((n + 1 : ℝ)) = (N : ℝ) := by simp [N]
    have heig : ((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ =
        ((hW N hN).isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ := rfl
    change ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s ↔
      ((hW N hN).isHermitian ω).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r
    rw [hcast, heig]
    exact topEig_sub_two_mul_rpow_le_iff hN _ s
  rw [Real.dist_eq, hset_eq]
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hGood_lo).1, hSt1_lo, hmono_lo, htr_le, hmix_le],
    by linarith [(abs_le.mp hGood_up).2, hSt1_up, hmono_up, htr_le, hmix_le]⟩

end

end

end ProbabilityTheory
