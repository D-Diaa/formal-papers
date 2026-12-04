module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.CauchyApprox
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.TimeModHelpers

import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Cauchy Existence for the DiPerna–Lions Continuity Equation

Completes Step 2 of Cauchy existence for the DiPerna–Lions continuity equation
$\partial_t u + \mathrm{div}_x(b u) = 0$ on $(0, T) \times \mathbb{R}^d$ for general initial data
$u_0 \in L^{p'}(\mathbb{R}^d)$ across the full range $1 \le p' \le \infty$, building on the
initial-data approximation and endpoint $p' = \infty$ weak-star compactness from `CauchyApprox`:

1. **Finite exponent $1 \le p' < \infty$** (`exists_cauchy_locCont_of_lp_lt_top`): approximates
   $u_0 \in L^{p'}(\mathbb{R}^d)$ in $L^{p'}(\mathbb{R}^d)$ by smooth compactly supported
   $u_{0, m} \in C_c^\infty(\mathbb{R}^d)$, extracts uniform-in-time Cauchy convergence via the
   $L^{p'}$ stability bound and completeness of $L^{p'}(\mathbb{R}^d)$, upgrades to a jointly
   measurable representative via `exists_jointlyMeasurable_ae_eq_of_tendsto_eLpNorm_one`, and
   passes $m \to \infty$ in the weak continuity equation and local $L^q_{\mathrm{loc}}$ continuity.
2. **Unified Cauchy existence** (`exists_cauchy_locCont_solution`): combines the finite-exponent
   $L^{p'}$ Cauchy completeness engine with the endpoint $p' = \infty$ Gaussian-weighted
   weak-star compactness engine (`exists_cauchy_weak_of_top`) and time modification (`h_mod`) to
   construct a locally time-continuous weak solution $u$ with $u(0) = u_0$ a.e. for all
   $1 \le p' \le \infty$.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.exists_cauchy_locCont_of_lp_lt_top`: Cauchy existence of
  a locally time-continuous weak solution for $1 \le p' < \infty$ from smooth-datum solutions and
  uniform $L^{p'}$ stability.
- `MeasureTheory.ContinuityTransportProof.exists_cauchy_locCont_solution`: unified Cauchy
  existence of a locally time-continuous weak solution for all $1 \le p' \le \infty$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff InnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Cauchy Existence for Finite Exponent $1 \le p' < \infty$ -/

section CauchyFiniteExponent

private lemma eLpNorm_compact_le_of_le {d : ℕ} {q p' : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hqp' : q ≤ p') {K : Set (EuclideanSpace ℝ (Fin d))}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm f q (volume.restrict K) ≤
      eLpNorm f p' (volume.restrict K) * (volume K) ^ (1 / q.toReal - 1 / p'.toReal) := by
  simpa only [Measure.restrict_apply_univ] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f) (μ := volume.restrict K)
      hqp' (zero_lt_one.trans_le hq1)

private lemma tendsto_eLpNorm_compact_of_tendsto_eLpNorm {d : ℕ} {T : ℝ} {q p' : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hqp' : q ≤ p') (hq_top : q ≠ ⊤)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : ℝ}
    (hu_cont : Tendsto (fun t ↦ eLpNorm (u t - u t₀) p' (volume.restrict K))
      (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) :
    Tendsto (fun t ↦ eLpNorm (u t - u t₀) q (volume.restrict K))
      (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0) := by
  have hnonneg : 0 ≤ 1 / q.toReal - 1 / p'.toReal := by
    by_cases hp'_top : p' = ⊤
    · subst hp'_top; simp [ENNReal.toReal_nonneg]
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos (ENNReal.toReal_mono hp'_top hqp'))
  set C : ℝ≥0∞ := (volume K) ^ (1 / q.toReal - 1 / p'.toReal)
  have hC_top : C ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hnonneg hK.measure_lt_top.ne).ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ bot_le) (fun t ↦ eLpNorm_compact_le_of_le hq1 hqp' (u t - u t₀))
  simpa only [zero_mul] using ENNReal.Tendsto.mul_const hu_cont (Or.inr hC_top)

private lemma weakTransport_of_unif_eLpNorm_tendsto {d : ℕ} {T : ℝ}
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {v : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_meas : ∀ m : ℕ, Measurable (Function.uncurry (v m)))
    (hv_weak : ∀ m : ℕ, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        v m q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v m q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (v m q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v m q.1 q.2 • b q.1 q.2)) = 0)
    {uMod uRaw : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huMod_meas : Measurable (Function.uncurry uMod))
    (huMod_ae : ∀ t ∈ Set.Icc 0 T, uMod t =ᵐ[volume] uRaw t)
    (hM_Ioo : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (uMod t) p' volume ≤ ENNReal.ofReal M)
    (huRaw_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ t ∈ Set.Icc 0 T,
      eLpNorm (v m t - uRaw t) p' volume ≤ ENNReal.ofReal ε) :
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2)) = 0 := by
  intro φ hφ
  have hint_uMod := integrableOn_weakIntegrand_of_ae_eLpNorm_le hpp' hb_meas hb_lp
    huMod_meas hM_Ioo hφ
  refine ⟨hint_uMod, ?_⟩
  set K : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport.isCompact.image continuous_snd
  obtain ⟨hc1, hc2, hzero, Cφ, hCφ0, hCφ1, hCφ2⟩ := testFunction_deriv_t_fderiv_x_props hφ
  have : Fact (1 ≤ p) := ⟨hpp'.one_le⟩
  let C1 : ℝ≥0∞ := eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K)
  have hC1_fin : C1 < ⊤ := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (memLp_const (1 : ℝ) (μ := volume.restrict K) (p := p)).eLpNorm_lt_top
  have hvol_Ioo : (volume : Measure ℝ) (Set.Ioo 0 T) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  let C_b : ℝ≥0∞ := ENNReal.ofReal Cφ *
    (C1 * volume (Set.Ioo 0 T) + ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K))
  have hC_b_top : C_b < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC1_fin hvol_Ioo, hb_lp K hK⟩)
  have hbound : ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      (∀ t ∈ Set.Icc 0 T, eLpNorm (v m t - uRaw t) p' volume ≤ ENNReal.ofReal ε) →
      ‖∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))‖ₑ ≤
        ENNReal.ofReal ε * C_b := by
    intro m ε hε hmε
    let D : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2)) -
        (v m q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v m q.1 q.2 • b q.1 q.2))
    rw [show (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))) =
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ, D q by
      rw [integral_sub hint_uMod (hv_weak m φ hφ).1, (hv_weak m φ hφ).2, sub_zero]]
    have hm_term : ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, Measurable (Function.uncurry u) →
        Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)) := fun u hu ↦
      (hu.mul hc1.measurable).add ((continuous_fst.clm_apply continuous_snd).measurable.comp
        (hc2.measurable.prodMk (hu.smul hb_meas)))
    have hD_meas : Measurable D := (hm_term uMod huMod_meas).sub (hm_term (v m) (hv_meas m))
    have hD_zero_off_K : ∀ q ∈ Set.Ioo 0 T ×ˢ Set.univ, q ∉ Set.Ioo 0 T ×ˢ K → ‖D q‖ₑ = 0 := by
      intro q hq hnot
      obtain ⟨hz1, hz2⟩ := hzero q fun h ↦ hnot ⟨hq.1, ⟨q, h, rfl⟩⟩
      simp [D, hz1, hz2]
    have hD_pt : ∀ q ∈ Set.Ioo 0 T ×ˢ K,
        ‖D q‖ₑ ≤ ENNReal.ofReal Cφ * (‖uMod q.1 q.2 - v m q.1 q.2‖ₑ * (1 : ℝ≥0∞) +
          ‖uMod q.1 q.2 - v m q.1 q.2‖ₑ * ‖b q.1 q.2‖ₑ) := fun q _ ↦ by
      rw [show D q = (uMod q.1 q.2 - v m q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          (uMod q.1 q.2 - v m q.1 q.2) * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (b q.1 q.2) by
        simp only [D, map_smul, smul_eq_mul]; ring]
      have hn1 : ‖(uMod q.1 q.2 - v m q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1‖ₑ ≤
          ENNReal.ofReal Cφ * (‖uMod q.1 q.2 - v m q.1 q.2‖ₑ * 1) := by
        rw [eNorm_mul, mul_one, mul_comm (ENNReal.ofReal Cφ)]
        refine mul_le_mul_right ?_ _
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hCφ0]
        exact hCφ1 q
      have hn2 : ‖(uMod q.1 q.2 - v m q.1 q.2) *
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (b q.1 q.2)‖ₑ ≤
          ENNReal.ofReal Cφ * (‖uMod q.1 q.2 - v m q.1 q.2‖ₑ * ‖b q.1 q.2‖ₑ) := by
        rw [eNorm_mul, mul_left_comm]
        refine mul_le_mul_right ?_ _
        calc ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (b q.1 q.2)‖ₑ
            = ENNReal.ofReal ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (b q.1 q.2)‖ :=
              (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (Cφ * ‖b q.1 q.2‖) := ENNReal.ofReal_le_ofReal
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hCφ2 q) (norm_nonneg _)))
          _ = ENNReal.ofReal Cφ * ‖b q.1 q.2‖ₑ := by rw [ENNReal.ofReal_mul hCφ0, ofReal_norm]
      calc _ ≤ ENNReal.ofReal Cφ * (‖uMod q.1 q.2 - v m q.1 q.2‖ₑ * 1) +
            ENNReal.ofReal Cφ * (‖uMod q.1 q.2 - v m q.1 q.2‖ₑ * ‖b q.1 q.2‖ₑ) :=
          (eNorm_add_le _ _).trans (add_le_add hn1 hn2)
        _ = ENNReal.ofReal Cφ * (‖uMod q.1 q.2 - v m q.1 q.2‖ₑ * 1 +
            ‖uMod q.1 q.2 - v m q.1 q.2‖ₑ * ‖b q.1 q.2‖ₑ) := by ring
    have hslice_le : ∀ t ∈ Set.Ioo 0 T,
        ∫⁻ x in K, ‖D (t, x)‖ₑ ≤
          ENNReal.ofReal Cφ * (ENNReal.ofReal ε * C1 +
            ENNReal.ofReal ε * eLpNorm (b t) p (volume.restrict K)) := fun t ht ↦ by
      have ht_cc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hdiff_meas : Measurable (fun x ↦ uMod t x - v m t x) :=
        (huMod_meas.comp measurable_prodMk_left).sub ((hv_meas m).comp measurable_prodMk_left)
      have hdiff_m : AEStronglyMeasurable (fun x ↦ uMod t x - v m t x) (volume.restrict K) :=
        hdiff_meas.aestronglyMeasurable
      have heLp_diff : eLpNorm (fun x ↦ uMod t x - v m t x) p' (volume.restrict K) ≤
          ENNReal.ofReal ε := by
        have hae_d : (fun x ↦ uMod t x - v m t x) =ᵐ[volume.restrict K] -(v m t - uRaw t) :=
          ae_restrict_of_ae ((huMod_ae t ht_cc).mono fun x hx ↦ by simp [hx])
        rw [eLpNorm_congr_ae hae_d, eLpNorm_neg]
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hmε t ht_cc)
      have h_one : ∫⁻ x in K, ‖uMod t x - v m t x‖ₑ * 1 ≤ ENNReal.ofReal ε * C1 := by
        have hH := lintegral_enorm_mul_le_eLpNorm hpp' hdiff_m
          (aestronglyMeasurable_const : AEStronglyMeasurable
            (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (volume.restrict K))
        simp only [eNorm_one] at hH
        exact hH.trans (mul_le_mul_left heLp_diff C1)
      have hbt_m : AEStronglyMeasurable (b t) (volume.restrict K) :=
        (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable
      have h_b : ∫⁻ x in K, ‖uMod t x - v m t x‖ₑ * ‖b t x‖ₑ ≤
          ENNReal.ofReal ε * eLpNorm (b t) p (volume.restrict K) :=
        (lintegral_enorm_mul_le_eLpNorm hpp' hdiff_m hbt_m).trans (mul_le_mul_left heLp_diff _)
      calc ∫⁻ x in K, ‖D (t, x)‖ₑ
          ≤ ∫⁻ x in K, ENNReal.ofReal Cφ * (‖uMod t x - v m t x‖ₑ * 1 +
              ‖uMod t x - v m t x‖ₑ * ‖b t x‖ₑ) :=
            setLIntegral_mono' hK.measurableSet fun x hx ↦ hD_pt (t, x) ⟨ht, hx⟩
        _ = ENNReal.ofReal Cφ * ∫⁻ x in K, (‖uMod t x - v m t x‖ₑ * 1 +
              ‖uMod t x - v m t x‖ₑ * ‖b t x‖ₑ) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal Cφ * ((∫⁻ x in K, ‖uMod t x - v m t x‖ₑ * 1) +
              (∫⁻ x in K, ‖uMod t x - v m t x‖ₑ * ‖b t x‖ₑ)) := by
            congr 1
            exact lintegral_add_left (hdiff_meas.eNorm.mul measurable_const) _
        _ ≤ ENNReal.ofReal Cφ * (ENNReal.ofReal ε * C1 +
              ENNReal.ofReal ε * eLpNorm (b t) p (volume.restrict K)) := by gcongr
    calc ‖∫ q in Set.Ioo 0 T ×ˢ Set.univ, D q‖ₑ
        ≤ ∫⁻ q in Set.Ioo 0 T ×ˢ Set.univ, ‖D q‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ q in Set.Ioo 0 T ×ˢ K, ‖D q‖ₑ := by
          rw [← lintegral_indicator (measurableSet_Ioo.prod hK.measurableSet),
            ← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
          refine lintegral_congr fun q ↦ ?_
          by_cases hqU : q ∈ Set.Ioo 0 T ×ˢ Set.univ
          · by_cases hqK : q ∈ Set.Ioo 0 T ×ˢ K
            · simp [hqU, hqK]
            · simp [hqU, hqK, hD_zero_off_K q hqU hqK]
          · have hqK : q ∉ Set.Ioo 0 T ×ˢ K := fun hk ↦ hqU ⟨hk.1, trivial⟩
            simp [hqU, hqK]
      _ = ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖D (t, x)‖ₑ := by
          rw [volume_prod_restrict_Ioo_compact, lintegral_prod _ hD_meas.eNorm.aemeasurable]
      _ ≤ ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal Cφ * (ENNReal.ofReal ε * C1 +
            ENNReal.ofReal ε * eLpNorm (b t) p (volume.restrict K)) :=
          setLIntegral_mono' measurableSet_Ioo hslice_le
      _ = ENNReal.ofReal Cφ * (ENNReal.ofReal ε * C1 * volume (Set.Ioo 0 T) +
            ENNReal.ofReal ε * ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left measurable_const _, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal ε * C_b := by simp only [C_b]; ring
  have henorm0 : ‖∫ q in Set.Ioo 0 T ×ˢ Set.univ,
      (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))‖ₑ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
    rw [zero_add]
    set ε : ℝ := (δ : ℝ) / (C_b.toReal + 1)
    have hε : 0 < ε := div_pos (NNReal.coe_pos.mpr hδ) (by positivity)
    obtain ⟨m, hm⟩ := huRaw_unif ε hε
    calc _ ≤ ENNReal.ofReal ε * C_b := hbound m ε hε (hm m le_rfl)
      _ = ENNReal.ofReal (ε * C_b.toReal) := by
          rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hC_b_top.ne]
      _ ≤ ENNReal.ofReal (ε * (C_b.toReal + 1)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hε.le)
      _ = (δ : ℝ≥0∞) := by
          rw [div_mul_cancel₀ _ (by positivity : C_b.toReal + 1 ≠ 0), ENNReal.ofReal_coe_nnreal]
  exact eNorm_eq_zero.mp henorm0

private lemma exists_locCont_of_cauchy_seq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u₀_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_tendsto : Tendsto (fun m : ℕ ↦ eLpNorm (u₀_seq m - u₀) p' volume) atTop (𝓝 0))
    {v : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_meas : ∀ m : ℕ, Measurable (Function.uncurry (v m)))
    (hv_weak : ∀ m : ℕ, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        v m q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v m q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (v m q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v m q.1 q.2 • b q.1 q.2)) = 0)
    (hv_mem : ∀ m : ℕ, ∀ t ∈ Set.Icc 0 T, MemLp (v m t) p' volume)
    (hv_bdd : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Set.Icc 0 T, eLpNorm (v m t) p' volume ≤ ENNReal.ofReal M)
    (hv_cont : ∀ m : ℕ, ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∀ t₀ ∈ Set.Icc 0 T, Tendsto (fun t ↦ eLpNorm (v m t - v m t₀) p' (volume.restrict K))
        (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0))
    (hv_init : ∀ m : ℕ, v m 0 =ᵐ[volume] u₀_seq m)
    {C_stab : ℝ} (hC_stab : 0 ≤ C_stab)
    (hv_stab : ∀ m n : ℕ, ∀ t ∈ Set.Icc 0 T,
      eLpNorm (v m t - v n t) p' volume ≤
        ENNReal.ofReal C_stab * eLpNorm (v m 0 - v n 0) p' volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry u) ∧
      LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (u t) p' volume) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (u t - u t₀) q (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
      u 0 =ᵐ[volume] u₀ := by
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  have : Fact (1 ≤ p') := ⟨hp'1⟩
  have hv_cauchy_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T,
      eLpNorm (v m t - v n t) p' volume ≤ ENNReal.ofReal ε := by
    intro ε hε
    have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (2 * (C_stab + 1))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := (hu₀_tendsto.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
    have hseq : eLpNorm (u₀_seq m - u₀_seq n) p' volume ≤ ENNReal.ofReal (ε / (C_stab + 1)) := by
      calc eLpNorm (u₀_seq m - u₀_seq n) p' volume
          = eLpNorm ((u₀_seq m - u₀) + (u₀ - u₀_seq n)) p' volume := by congr 1; ring
        _ ≤ eLpNorm (u₀_seq m - u₀) p' volume + eLpNorm (u₀ - u₀_seq n) p' volume :=
            eLpNorm_add_le hp'1
        _ = eLpNorm (u₀_seq m - u₀) p' volume + eLpNorm (u₀_seq n - u₀) p' volume := by
            rw [← neg_sub (u₀_seq n) u₀, eLpNorm_neg]
        _ ≤ ENNReal.ofReal (ε / (2 * (C_stab + 1))) +
              ENNReal.ofReal (ε / (2 * (C_stab + 1))) := add_le_add (hN m hm).le (hN n hn).le
        _ = ENNReal.ofReal (ε / (C_stab + 1)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; field_simp; ring
    calc eLpNorm (v m t - v n t) p' volume
        ≤ ENNReal.ofReal C_stab * eLpNorm (v m 0 - v n 0) p' volume := hv_stab m n t ht
      _ = ENNReal.ofReal C_stab * eLpNorm (u₀_seq m - u₀_seq n) p' volume := by
          rw [eLpNorm_congr_ae ((hv_init m).sub (hv_init n))]
      _ ≤ ENNReal.ofReal C_stab * ENNReal.ofReal (ε / (C_stab + 1)) := by gcongr
      _ = ENNReal.ofReal (C_stab * (ε / (C_stab + 1))) := (ENNReal.ofReal_mul hC_stab).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  have hv_lp_cauchy : ∀ t : ℝ, (ht : t ∈ Set.Icc 0 T) →
      CauchySeq (fun m : ℕ ↦ (hv_mem m t ht).toLp (v m t)) := fun t ht ↦ by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hv_cauchy_unif (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN m hm n hn t ht)).trans_lt
      ((ENNReal.toReal_ofReal (half_pos hε).le).trans_lt (half_lt_self hε))
  let L : ∀ t : ℝ, t ∈ Set.Icc 0 T → Lp ℝ p' (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun t ht ↦ limUnder atTop (fun m : ℕ ↦ (hv_mem m t ht).toLp (v m t))
  have hL_tendsto : ∀ t (ht : t ∈ Set.Icc 0 T),
      Tendsto (fun m : ℕ ↦ (hv_mem m t ht).toLp (v m t)) atTop (𝓝 (L t ht)) := fun t ht ↦
    (hv_lp_cauchy t ht).tendsto_limUnder
  let uRaw : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    if ht : t ∈ Set.Icc 0 T then (L t ht : EuclideanSpace ℝ (Fin d) → ℝ) x else 0
  have huRaw_eq : ∀ t (ht : t ∈ Set.Icc 0 T),
      uRaw t = (L t ht : EuclideanSpace ℝ (Fin d) → ℝ) := fun t ht ↦
    funext fun _ ↦ dite_eq_left_of_eq_true (eq_true ht)
  have huRaw_mem : ∀ t ∈ Set.Icc 0 T, MemLp (uRaw t) p' volume := fun t ht ↦ by
    rw [huRaw_eq t ht]; exact Lp.memLp (L t ht)
  have huRaw_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ t ∈ Set.Icc 0 T,
      eLpNorm (v m t - uRaw t) p' volume ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hv_cauchy_unif ε hε
    refine ⟨N, fun m hm t ht ↦ ?_⟩
    have heq_mn : ∀ n : ℕ, eLpNorm (v m t - v n t) p' volume =
        ENNReal.ofReal ‖(hv_mem m t ht).toLp (v m t) - (hv_mem n t ht).toLp (v n t)‖ := fun n ↦ by
      have hae : v m t - v n t =ᵐ[volume]
          (((hv_mem m t ht).toLp (v m t) - (hv_mem n t ht).toLp (v n t) :
            Lp ℝ p' volume) : EuclideanSpace ℝ (Fin d) → ℝ) := by
        filter_upwards [(hv_mem m t ht).coeFn_toLp, (hv_mem n t ht).coeFn_toLp,
          Lp.coeFn_sub ((hv_mem m t ht).toLp (v m t)) ((hv_mem n t ht).toLp (v n t))]
          with x h1 h2 h3
        rw [Pi.sub_apply, h3, Pi.sub_apply, h1, h2]
      rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, ofReal_norm]
    have heq_mL : eLpNorm (v m t - uRaw t) p' volume =
        ENNReal.ofReal ‖(hv_mem m t ht).toLp (v m t) - L t ht‖ := by
      have hae : v m t - uRaw t =ᵐ[volume]
          (((hv_mem m t ht).toLp (v m t) - L t ht : Lp ℝ p' volume) :
            EuclideanSpace ℝ (Fin d) → ℝ) := by
        filter_upwards [(hv_mem m t ht).coeFn_toLp,
          Lp.coeFn_sub ((hv_mem m t ht).toLp (v m t)) (L t ht)] with x h1 h2
        rw [Pi.sub_apply, huRaw_eq t ht, h2, Pi.sub_apply, h1]
      rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, ofReal_norm]
    have hlim' : Tendsto (fun n : ℕ ↦ eLpNorm (v m t - v n t) p' volume) atTop
        (𝓝 (eLpNorm (v m t - uRaw t) p' volume)) := by
      simp_rw [heq_mn, heq_mL]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hL_tendsto t ht)).norm
    exact le_of_tendsto hlim' (eventually_atTop.mpr ⟨N, fun n hn ↦ hN m hm n hn t ht⟩)
  have huRaw_bdd : ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Set.Icc 0 T, eLpNorm (uRaw t) p' volume ≤ ENNReal.ofReal M := by
    obtain ⟨N₁, hN₁⟩ := huRaw_unif 1 zero_lt_one
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := hv_bdd N₁
    refine ⟨M₁ + 1, by linarith, fun t ht ↦ ?_⟩
    calc eLpNorm (uRaw t) p' volume
        = eLpNorm (v N₁ t - (v N₁ t - uRaw t)) p' volume := by congr 1; ring
      _ ≤ eLpNorm (v N₁ t) p' volume + eLpNorm (v N₁ t - uRaw t) p' volume := eLpNorm_sub_le hp'1
      _ ≤ ENNReal.ofReal M₁ + ENNReal.ofReal 1 := add_le_add (hM₁ t ht) (hN₁ N₁ le_rfl t ht)
      _ = ENNReal.ofReal (M₁ + 1) := (ENNReal.ofReal_add hM₁_nn zero_le_one).symm
  have huRaw_init : uRaw 0 =ᵐ[volume] u₀ := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have heLp0 : eLpNorm (uRaw 0 - u₀) p' volume = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      rw [zero_add]
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      obtain ⟨N₁, hN₁⟩ := huRaw_unif ((ε : ℝ) / 2) (half_pos hε_pos)
      obtain ⟨N₂, hN₂⟩ := (hu₀_tendsto.eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε_pos)))).exists_forall_of_atTop
      set m : ℕ := max N₁ N₂
      calc eLpNorm (uRaw 0 - u₀) p' volume
          = eLpNorm ((uRaw 0 - v m 0) + ((v m 0 - u₀_seq m) + (u₀_seq m - u₀))) p' volume := by
            congr 1; ring
        _ ≤ eLpNorm (uRaw 0 - v m 0) p' volume +
              (eLpNorm (v m 0 - u₀_seq m) p' volume + eLpNorm (u₀_seq m - u₀) p' volume) :=
            (eLpNorm_add_le hp'1).trans (add_le_add le_rfl (eLpNorm_add_le hp'1))
        _ = eLpNorm (v m 0 - uRaw 0) p' volume +
              (eLpNorm (v m 0 - u₀_seq m) p' volume + eLpNorm (u₀_seq m - u₀) p' volume) := by
            rw [← neg_sub (v m 0) (uRaw 0), eLpNorm_neg]
        _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) + (0 + ENNReal.ofReal ((ε : ℝ) / 2)) := by
            refine add_le_add (hN₁ m (le_max_left _ _) 0 h0_mem)
              (add_le_add ?_ (hN₂ m (le_max_right _ _)).le)
            rw [(eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp'1).ne').mpr]
            exact (hv_init m).mono fun x hx ↦ by simp [hx]
        _ = (ε : ℝ≥0∞) := by
            rw [zero_add, ← ENNReal.ofReal_add (half_pos hε_pos).le (half_pos hε_pos).le,
              add_halves, ENNReal.ofReal_coe_nnreal]
    exact ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp'1).ne').mp heLp0).mono fun _ hx ↦
      sub_eq_zero.mp hx
  have huRaw_cont_p' : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t ↦ eLpNorm (uRaw t - uRaw t₀) p' (volume.restrict K))
        (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0) := by
    intro K hK t₀ ht₀
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact Eventually.of_forall fun _ ↦ le_top
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨m, hm⟩ := huRaw_unif (ε.toReal / 3) (by positivity)
    have hm_loc := (hv_cont m K hK t₀ ht₀).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε.toReal / 3)))
    filter_upwards [hm_loc, self_mem_nhdsWithin] with t ht_loc ht_mem
    have h1 : eLpNorm (uRaw t - v m t) p' (volume.restrict K) ≤ ENNReal.ofReal (ε.toReal / 3) := by
      rw [← neg_sub (v m t) (uRaw t), eLpNorm_neg]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hm m le_rfl t ht_mem)
    have h3 : eLpNorm (v m t₀ - uRaw t₀) p' (volume.restrict K) ≤
        ENNReal.ofReal (ε.toReal / 3) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hm m le_rfl t₀ ht₀)
    calc eLpNorm (uRaw t - uRaw t₀) p' (volume.restrict K)
        = eLpNorm ((uRaw t - v m t) + ((v m t - v m t₀) + (v m t₀ - uRaw t₀))) p'
            (volume.restrict K) := by congr 1; ring
      _ ≤ eLpNorm (uRaw t - v m t) p' (volume.restrict K) +
            (eLpNorm (v m t - v m t₀) p' (volume.restrict K) +
              eLpNorm (v m t₀ - uRaw t₀) p' (volume.restrict K)) :=
          (eLpNorm_add_le hp'1).trans (add_le_add le_rfl (eLpNorm_add_le hp'1))
      _ ≤ ENNReal.ofReal (ε.toReal / 3) +
            (ENNReal.ofReal (ε.toReal / 3) + ENNReal.ofReal (ε.toReal / 3)) :=
          add_le_add h1 (add_le_add ht_loc.le h3)
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            show ε.toReal / 3 + (ε.toReal / 3 + ε.toReal / 3) = ε.toReal by ring,
            ENNReal.ofReal_toReal hε_top]
  have huRaw_cont_one : ∀ N : ℕ, ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t ↦ eLpNorm (uRaw t - uRaw t₀) 1
          (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) N)))
        (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0) := fun N t₀ ht₀ ↦
    tendsto_eLpNorm_compact_of_tendsto_eLpNorm le_rfl hp'1 ENNReal.one_ne_top
      (isCompact_closedBall 0 N) (huRaw_cont_p' _ (isCompact_closedBall 0 N) t₀ ht₀)
  obtain ⟨uMod, huMod_meas, huMod_ae⟩ :=
    exists_jointlyMeasurable_ae_eq_of_tendsto_eLpNorm_one hT huRaw_mem huRaw_cont_one
  obtain ⟨M, hM0, hM⟩ := huRaw_bdd
  have hM_Ioo : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (uMod t) p' volume ≤ ENNReal.ofReal M :=
    ⟨M, hM0, Filter.Eventually.mono (self_mem_ae_restrict measurableSet_Ioo) fun t ht ↦
      (eLpNorm_congr_ae (huMod_ae t ⟨ht.1.le, ht.2.le⟩)).le.trans (hM t ⟨ht.1.le, ht.2.le⟩)⟩
  refine ⟨uMod, huMod_meas,
    locallyIntegrableOn_Ioo_univ_of_integrableOn_compact fun K hK ↦
      integrableOn_Ioo_prod_compact_of_ae_eLpNorm_le hpp' huMod_meas hM_Ioo hK,
    locallyIntegrableOn_Ioo_univ_of_integrableOn_compact fun K hK ↦
      integrableOn_smul_Ioo_prod_compact_of_ae_eLpNorm_le hpp' hb_meas hb_lp huMod_meas hM_Ioo hK,
    weakTransport_of_unif_eLpNorm_tendsto hpp' hb_meas hb_lp hv_meas hv_weak huMod_meas huMod_ae
      hM_Ioo huRaw_unif,
    fun t ht ↦ (huRaw_mem t ht).ae_eq (huMod_ae t ht).symm,
    ⟨M, hM0, fun t ht ↦ (eLpNorm_congr_ae (huMod_ae t ht)).le.trans (hM t ht)⟩,
    fun q hq1 hqp' hq_top K hK t₀ ht₀ ↦ ?_, (huMod_ae 0 ⟨le_rfl, hT.le⟩).trans huRaw_init⟩
  refine tendsto_eLpNorm_compact_of_tendsto_eLpNorm hq1 hqp' hq_top hK
    ((huRaw_cont_p' K hK t₀ ht₀).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (eLpNorm_congr_ae (ae_restrict_of_ae ((huMod_ae t ht).sub (huMod_ae t₀ ht₀)))).symm

/-- **Cauchy existence for finite exponent $1 \le p' < \infty$**: constructs a locally
time-continuous weak solution $u$ with $u(0) = u_0$ a.e. by $L^{p'}$ initial-data approximation
from smooth compactly supported Cauchy solutions and uniform $L^{p'}$ stability. -/
theorem exists_cauchy_locCont_of_lp_lt_top {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p') (hp'_top : p' ≠ ⊤)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ p' volume)
    (h_smooth_cont : ∀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) v₀ → HasCompactSupport v₀ →
      ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable (Function.uncurry v) ∧
        LocallyIntegrableOn (Function.uncurry v) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2 • b q.1 q.2)
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
          IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))
            (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2)) = 0) ∧
        (∀ t ∈ Set.Icc 0 T, MemLp (v t) p' volume) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (v t) p' volume ≤ ENNReal.ofReal M) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (v t - v t₀) p' (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
        v 0 =ᵐ[volume] v₀)
    (h_stab : ∃ C_stab : ℝ, 0 ≤ C_stab ∧
      ∀ v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        (Measurable (Function.uncurry v₁) ∧
          LocallyIntegrableOn (Function.uncurry v₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v₁ q.1 q.2 • b q.1 q.2)
            (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
            IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
            IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              v₁ q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v₁ q.1 q.2 • b q.1 q.2))
              (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
            ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              (v₁ q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v₁ q.1 q.2 • b q.1 q.2)) = 0) ∧
          (∀ t ∈ Set.Icc 0 T, MemLp (v₁ t) p' volume) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (v₁ t) p' volume ≤ ENNReal.ofReal M) ∧
          (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
            Tendsto (fun t ↦ eLpNorm (v₁ t - v₁ t₀) p' (volume.restrict K))
              (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0))) →
        (Measurable (Function.uncurry v₂) ∧
          LocallyIntegrableOn (Function.uncurry v₂) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v₂ q.1 q.2 • b q.1 q.2)
            (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
            IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
            IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              v₂ q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v₂ q.1 q.2 • b q.1 q.2))
              (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
            ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              (v₂ q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v₂ q.1 q.2 • b q.1 q.2)) = 0) ∧
          (∀ t ∈ Set.Icc 0 T, MemLp (v₂ t) p' volume) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (v₂ t) p' volume ≤ ENNReal.ofReal M) ∧
          (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
            Tendsto (fun t ↦ eLpNorm (v₂ t - v₂ t₀) p' (volume.restrict K))
              (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0))) →
        ∀ t ∈ Set.Icc 0 T, eLpNorm (v₁ t - v₂ t) p' volume ≤
          ENNReal.ofReal C_stab * eLpNorm (v₁ 0 - v₂ 0) p' volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry u) ∧
      LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (u t) p' volume) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (u t - u t₀) q (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
      u 0 =ᵐ[volume] u₀ := by
  obtain ⟨u₀_seq, hu₀_reg, hu₀_tendsto⟩ :=
    exists_smooth_compact_approx_memLp hpp'.symm.one_le hp'_top hu₀
  choose v hv_meas hv_loc hv_loc_b hv_weak hv_mem hv_bdd hv_cont hv_init using
    fun m : ℕ ↦ h_smooth_cont (u₀_seq m) (hu₀_reg m).1 (hu₀_reg m).2
  obtain ⟨C_stab, hC_stab, hstab⟩ := h_stab
  exact exists_locCont_of_cauchy_seq hT hpp' hb_meas hb_lp hu₀_tendsto hv_meas hv_weak hv_mem
    hv_bdd hv_cont hv_init hC_stab fun m n t ht ↦ hstab (v m) (v n)
      ⟨hv_meas m, hv_loc m, hv_loc_b m, hv_weak m, hv_mem m, hv_bdd m, hv_cont m⟩
      ⟨hv_meas n, hv_loc n, hv_loc_b n, hv_weak n, hv_mem n, hv_bdd n, hv_cont n⟩ t ht

end CauchyFiniteExponent

/-! ### Section 2: Unified Cauchy Existence for All $1 \le p' \le \infty$ -/

section UnifiedCauchyExistence

/-- **Unified Cauchy existence for the DiPerna–Lions continuity equation** across all exponents
$1 \le p' \le \infty$: given smooth-datum weak Cauchy solutions with uniform $L^q$ exponential
growth (`h_smooth_init`), time modification upgrading weak Cauchy solutions to locally
time-continuous weak solutions preserving the initial trace (`h_mod`), and uniform $L^{p'}$
stability for finite $p' < \infty$ (`h_stab`), constructs a locally time-continuous weak solution
$u \in L^\infty([0, T]; L^{p'}(\mathbb{R}^d)) \cap \bigcap_{1 \le q \le p',\, q < \infty}
C([0, T]; L^q_{\mathrm{loc}}(\mathbb{R}^d))$ with $u(0) = u_0$ a.e. -/
theorem exists_cauchy_locCont_solution {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ p' volume)
    (h_smooth_init : ∃ C_exp : ℝ, 0 ≤ C_exp ∧
      ∀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) v₀ → HasCompactSupport v₀ →
        ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable (Function.uncurry v) ∧
          (∀ q : ℝ≥0∞, 1 ≤ q → ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
            eLpNorm (v t) q volume ≤ ENNReal.ofReal C_exp * eLpNorm v₀ q volume) ∧
          ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
            IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
            IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))
              (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
            Integrable (fun x ↦ v₀ x * φ (0, x)) volume ∧
            (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              (v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))) +
              ∫ x, v₀ x * φ (0, x) = 0)
    (h_mod : ∀ (w₀ : EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp w₀ p' volume → Measurable (Function.uncurry w) →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (w t) p' volume ≤ ENNReal.ofReal M) →
      LocallyIntegrableOn (Function.uncurry w) (Set.Ioo 0 T ×ˢ Set.univ) volume →
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume →
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        Integrable (fun x ↦ w₀ x * φ (0, x)) volume ∧
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))) +
          ∫ x, w₀ x * φ (0, x) = 0) →
      ∃ wMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable (Function.uncurry wMod) ∧
        LocallyIntegrableOn (Function.uncurry wMod) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ wMod q.1 q.2 • b q.1 q.2)
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
          IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            wMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (wMod q.1 q.2 • b q.1 q.2))
            (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (wMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (wMod q.1 q.2 • b q.1 q.2)) = 0) ∧
        (∀ t ∈ Set.Icc 0 T, MemLp (wMod t) p' volume) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (wMod t) p' volume ≤ ENNReal.ofReal M) ∧
        (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
          ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
            Tendsto (fun t ↦ eLpNorm (wMod t - wMod t₀) q (volume.restrict K))
              (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
        wMod 0 =ᵐ[volume] w₀)
    (h_stab : p' ≠ ⊤ → ∃ C_stab : ℝ, 0 ≤ C_stab ∧
      ∀ v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        (Measurable (Function.uncurry v₁) ∧
          LocallyIntegrableOn (Function.uncurry v₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v₁ q.1 q.2 • b q.1 q.2)
            (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
            IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
            IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              v₁ q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v₁ q.1 q.2 • b q.1 q.2))
              (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
            ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              (v₁ q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v₁ q.1 q.2 • b q.1 q.2)) = 0) ∧
          (∀ t ∈ Set.Icc 0 T, MemLp (v₁ t) p' volume) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (v₁ t) p' volume ≤ ENNReal.ofReal M) ∧
          (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
            Tendsto (fun t ↦ eLpNorm (v₁ t - v₁ t₀) p' (volume.restrict K))
              (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0))) →
        (Measurable (Function.uncurry v₂) ∧
          LocallyIntegrableOn (Function.uncurry v₂) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v₂ q.1 q.2 • b q.1 q.2)
            (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
            IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
            IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              v₂ q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v₂ q.1 q.2 • b q.1 q.2))
              (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
            ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              (v₂ q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v₂ q.1 q.2 • b q.1 q.2)) = 0) ∧
          (∀ t ∈ Set.Icc 0 T, MemLp (v₂ t) p' volume) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (v₂ t) p' volume ≤ ENNReal.ofReal M) ∧
          (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
            Tendsto (fun t ↦ eLpNorm (v₂ t - v₂ t₀) p' (volume.restrict K))
              (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0))) →
        ∀ t ∈ Set.Icc 0 T, eLpNorm (v₁ t - v₂ t) p' volume ≤
          ENNReal.ofReal C_stab * eLpNorm (v₁ 0 - v₂ 0) p' volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry u) ∧
      LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (u t) p' volume) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (u t - u t₀) q (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
      u 0 =ᵐ[volume] u₀ := by
  by_cases hp'_top : p' = ⊤
  · subst hp'_top
    have hp1 : p = 1 := by
      have h := hpp'.inv_add_inv_eq_one
      simp only [ENNReal.inv_top, add_zero] at h
      exact ENNReal.inv_eq_one.mp h
    subst hp1
    obtain ⟨C_exp, hC_exp, h_smooth⟩ := h_smooth_init
    obtain ⟨w, hw_meas, hw_M, hw_loc, hw_loc_b, hw_cauchy⟩ :=
      exists_cauchy_weak_of_top hT hb_meas hb_lp hu₀
        ⟨C_exp, hC_exp, fun v₀ hv₀_cd hv₀_supp ↦ by
          obtain ⟨v, hv_meas, hv_eLp, hv_cauchy⟩ := h_smooth v₀ hv₀_cd hv₀_supp
          exact ⟨v, hv_meas, hv_eLp ⊤ le_top, hv_cauchy⟩⟩
    exact h_mod u₀ w hu₀ hw_meas hw_M hw_loc hw_loc_b hw_cauchy
  · obtain ⟨C_exp, hC_exp, h_smooth⟩ := h_smooth_init
    refine exists_cauchy_locCont_of_lp_lt_top hT hpp' hp'_top hb_meas hb_lp hu₀ ?_ (h_stab hp'_top)
    intro v₀ hv₀_cd hv₀_supp
    obtain ⟨v, hv_meas, hv_eLp, hv_cauchy⟩ := h_smooth v₀ hv₀_cd hv₀_supp
    have hv₀_mem : MemLp v₀ p' volume := hv₀_cd.continuous.memLp_of_hasCompactSupport hv₀_supp
    set M_v : ℝ := C_exp * (eLpNorm v₀ p' volume).toReal
    have hv_M : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (v t) p' volume ≤ ENNReal.ofReal M := by
      refine ⟨M_v, mul_nonneg hC_exp ENNReal.toReal_nonneg, (hv_eLp p' hpp'.symm.one_le).mono
        fun t ht ↦ ht.trans_eq ?_⟩
      rw [ENNReal.ofReal_mul hC_exp, ENNReal.ofReal_toReal hv₀_mem.eLpNorm_ne_top]
    have hv_loc := locallyIntegrableOn_Ioo_univ_of_integrableOn_compact fun K hK ↦
      integrableOn_Ioo_prod_compact_of_ae_eLpNorm_le hpp' hv_meas hv_M hK
    have hv_loc_b := locallyIntegrableOn_Ioo_univ_of_integrableOn_compact fun K hK ↦
      integrableOn_smul_Ioo_prod_compact_of_ae_eLpNorm_le hpp' hb_meas hb_lp hv_meas hv_M hK
    obtain ⟨wMod, hw_meas, hw_loc, hw_loc_b, hw_weak, hw_mem, hw_bdd, hw_cont, hw_init⟩ :=
      h_mod v₀ v hv₀_mem hv_meas hv_M hv_loc hv_loc_b hv_cauchy
    exact ⟨wMod, hw_meas, hw_loc, hw_loc_b, hw_weak, hw_mem, hw_bdd,
      hw_cont p' hpp'.symm.one_le le_rfl hp'_top, hw_init⟩

end UnifiedCauchyExistence

end MeasureTheory.ContinuityTransportProof
