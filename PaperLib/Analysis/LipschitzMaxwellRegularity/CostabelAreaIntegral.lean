module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelLocalGreen
import PaperLib.Analysis.HarmonicAnalysis.NontangentialMaximal
import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelDahlberg
import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelGoodLambda
import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelHemisphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# Dahlberg Area-Integral Inequality and Weighted Hessian Estimate

This module combines the Dahlberg good-$\lambda$ inequality (`CostabelGoodLambda`) with the
layer-cake formula and Dahlberg's $L^2$ nontangential maximal bound to prove:

1. **`exists_weighted_grad_le_boundary_l2`**: for any `SmoothStarDomain` `D` with parameters
   `(rMin, rMax, M)` and harmonic `u` on `D` with `u, ∇u` continuous up to `closure D`,
   $$\int_D \delta_D(y) \|\nabla u(y)\|^2\,dy \le
     C_{\mathrm{wg}} \int_{\partial D} |u|^2\,d\sigma_D.$$
2. **`exists_weighted_hessian_le_tangential_grad`**: applying (1) to each harmonic partial
   derivative `∂_j ψ` on uniformly scaled subdomains `D_t ↑ D` combined with Rellich's global
   normal-by-tangential inequality yields
   $$\int_D \delta_D(y) \|D(\nabla \psi)(y)\|^2\,dy \le
     C_{\mathrm{wh}} \int_{\partial D} \|\nabla_T \psi\|^2\,d\sigma_D.$$
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib.Analysis.HarmonicAnalysis
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

/-! ### Part 4: Weighted Gradient and Weighted Hessian Estimates -/

public section

/-- **Dahlberg weighted gradient estimate**: for any `SmoothStarDomain` `D` with parameters
`(rMin, rMax, M)` and any harmonic function `u` on `D` with `u, ∇u` continuous up to `closure D`,
$$\int_D \delta_D(y) \|\nabla u(y)\|^2\,dy \le
  C_{\mathrm{wg}} \int_{\partial D} |u(Q)|^2\,d\sigma_D(Q).$$ -/
theorem exists_weighted_grad_le_boundary_l2 {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_wg > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {u : Euclid3 → ℝ} {H : Euclid3 → Euclid3},
        HarmonicOnNhd u D.openSet →
        ContinuousOn u (closure D.openSet) →
        ContinuousOn H (closure D.openSet) →
        EqOn (gradReal u) H D.openSet →
        ∫⁻ y in D.openSet, ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H y‖ ^ 2) ≤
          ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (u Q ^ 2) ∂D.surfaceMeasure := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨α, hα, C_gl, hCgl, γ_ai, hγai, hgl⟩ := exists_good_lambda_area_ntMax hrMin hrMinMax hM
  obtain ⟨C_dahl, hCdahl, hdahl⟩ :=
    PaperLib.MeasureTheory.exists_dahlberg_ntMax_l2_bound hrMin hrMinMax hM hα
  have hslo := surfaceLowerConst_pos hrMin hrMax hM
  have hshi := surfaceUpperConst_pos (M := M) hrMin hrMax
  set C_ap : ℝ := 25 * surfaceUpperConst rMin rMax M / surfaceLowerConst rMin rMax M
  have hCap_pos : 0 < C_ap := by positivity
  set γ : ℝ := min 1 ((1 / (8 * C_gl * C_ap + 1)) ^ (1 / (2 * γ_ai)))
  have hγ_pos : 0 < γ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  have hγ_small : C_gl * γ ^ (2 * γ_ai) ≤ 1 / (8 * C_ap) := by
    have h1 : γ ≤ (1 / (8 * C_gl * C_ap + 1)) ^ (1 / (2 * γ_ai)) := min_le_right _ _
    have h2 : γ ^ (2 * γ_ai) ≤ 1 / (8 * C_gl * C_ap + 1) := by
      calc γ ^ (2 * γ_ai)
          ≤ ((1 / (8 * C_gl * C_ap + 1)) ^ (1 / (2 * γ_ai))) ^ (2 * γ_ai) :=
            Real.rpow_le_rpow hγ_pos.le h1 (by positivity)
        _ = (1 / (8 * C_gl * C_ap + 1)) ^ ((1 / (2 * γ_ai)) * (2 * γ_ai)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / (8 * C_gl * C_ap + 1) := by
            rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    have h3 : C_gl * (1 / (8 * C_gl * C_ap + 1)) ≤ 1 / (8 * C_ap) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hCgl, hCap_pos]
    exact (mul_le_mul_of_nonneg_left h2 hCgl.le).trans h3
  set C_wg : ℝ := 8 * γ⁻¹ ^ 2 * C_dahl / surfaceLowerConst rMin rMax M
  have hCwg_pos : 0 < C_wg := by positivity
  refine ⟨C_wg, hCwg_pos, fun D hDmin hDmax hDM {u H} hu hu_c hH_c hH_eq ↦ ?_⟩
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  -- Replace `H` by a globally measurable version `H' = (closure D.openSet).indicator H`
  let H' : Euclid3 → Euclid3 := (closure D.openSet).indicator H
  have hH'_m : Measurable H' :=
    measurable_indicator_of_continuousOn isClosed_closure.measurableSet hH_c
  have hH'_c : ContinuousOn H' (closure D.openSet) :=
    hH_c.congr fun y hy ↦ indicator_of_mem hy H
  have hH'_eq : EqOn (gradReal u) H' D.openSet := fun y hy ↦ by
    rw [hH_eq hy]; exact (indicator_of_mem (subset_closure hy) H).symm
  -- Uniform finiteness of `ntMax D.openSet α u`
  obtain ⟨M_u, hMu⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn hu_c
  have hntMax_ne_top : ∀ Q : Euclid3, ntMax D.openSet α u Q ≠ ⊤ := fun Q ↦
    ne_of_lt ((ntMax_le fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [Real.norm_eq_abs] using
          hMu x (subset_closure ((mem_ntCone_iff_norm D.openSet _ _ _).mp hx).1))).trans_lt
      ENNReal.ofReal_lt_top)
  -- Truncated estimate at every height `s > 0` via Layer Cake + absorption
  have htrunc : ∀ {s : ℝ}, 0 < s →
      ∫⁻ y in D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ},
        ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H' y‖ ^ 2) ≤
      ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (u Q ^ 2) ∂D.surfaceMeasure := fun {s} hs ↦ by
    let g : ℝ → ℝ := fun t ↦ 8 * t
    have hg_int : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t _ ↦
      (continuous_const.mul continuous_id).intervalIntegrable 0 t
    have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ g t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        dsimp only [g]; linarith only [mem_Ioi.mp ht]
    have hg_eval : ∀ a : ℝ, ∫ t in (0 : ℝ)..a, g t = 4 * a ^ 2 := fun a ↦ by
      dsimp only [g]; rw [intervalIntegral.integral_const_mul, integral_id]; ring
    let f₁ : Euclid3 → ℝ := fun Q ↦ (1 / 2) * truncArea D 2 s H' Q
    let f₂ : Euclid3 → ℝ := fun Q ↦ truncArea D 4 s H' Q
    let f₃ : Euclid3 → ℝ := fun Q ↦ γ⁻¹ * (ntMax D.openSet α u Q).toReal
    have hf₁_m : Measurable f₁ :=
      measurable_const.mul (measurable_truncArea D (by norm_num) hs hH'_m)
    have hf₂_m : Measurable f₂ := measurable_truncArea D (by norm_num) hs hH'_m
    have hf₃_m : Measurable f₃ :=
      measurable_const.mul (ENNReal.measurable_toReal.comp (measurable_ntMax D.openSet α u))
    have hlc₁ := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul D.surfaceMeasure
      (ae_of_all _ fun Q ↦ mul_nonneg (by norm_num) (truncArea_nonneg ..))
      hf₁_m.aemeasurable hg_int hg_nn
    have hlc₂ := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul D.surfaceMeasure
      (ae_of_all _ fun Q ↦ truncArea_nonneg ..)
      hf₂_m.aemeasurable hg_int hg_nn
    have hlc₃ := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul D.surfaceMeasure
      (ae_of_all _ fun Q ↦ mul_nonneg (inv_nonneg.mpr hγ_pos.le) ENNReal.toReal_nonneg)
      hf₃_m.aemeasurable hg_int hg_nn
    simp_rw [hg_eval] at hlc₁ hlc₂ hlc₃
    have hI₁_eq : ∫⁻ Q, ENNReal.ofReal (4 * f₁ Q ^ 2) ∂D.surfaceMeasure =
        ∫⁻ Q, truncAreaSq D 2 s H' Q ∂D.surfaceMeasure :=
      lintegral_congr fun Q ↦ by
        rw [show 4 * f₁ Q ^ 2 = truncArea D 2 s H' Q ^ 2 by dsimp only [f₁]; ring,
          ofReal_truncArea_sq D hs hH'_c Q]
    have hI₂_eq : ∫⁻ Q, ENNReal.ofReal (4 * f₂ Q ^ 2) ∂D.surfaceMeasure =
        ENNReal.ofReal 4 * ∫⁻ Q, truncAreaSq D 4 s H' Q ∂D.surfaceMeasure := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun Q ↦ by
        rw [ENNReal.ofReal_mul (by norm_num), ofReal_truncArea_sq D hs hH'_c Q]
    have hI₃_eq : ∫⁻ Q, ENNReal.ofReal (4 * f₃ Q ^ 2) ∂D.surfaceMeasure =
        ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
          ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun Q ↦ ?_
      have hsq :
          4 * f₃ Q ^ 2 = (4 * γ⁻¹ ^ 2) * (ntMax D.openSet α u Q).toReal ^ (2 : ℝ) := by
        dsimp only [f₃]; rw [Real.rpow_two]; ring
      rw [hsq, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_toReal (hntMax_ne_top Q)]
    -- Pointwise tail inequality for every `t > 0`
    have htail : ∀ t ∈ Ioi (0 : ℝ),
        D.surfaceMeasure {Q | t < f₁ Q} ≤
          ENNReal.ofReal (1 / (8 * C_ap)) * D.surfaceMeasure {Q | t < f₂ Q} +
            D.surfaceMeasure {Q | t < f₃ Q} := fun t ht ↦ by
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hset₁ : {Q | t < f₁ Q} ∩ frontier D.openSet ⊆
          {Q ∈ frontier D.openSet |
            2 * t < truncArea D 2 s H' Q ∧ (ntMax D.openSet α u Q).toReal ≤ γ * t} ∪
          {Q | t < f₃ Q} := by
        rintro Q ⟨hQ1, hQfr⟩
        by_cases hN : (ntMax D.openSet α u Q).toReal ≤ γ * t
        · rw [mem_ofPred_eq] at hQ1
          exact Or.inl ⟨hQfr, by dsimp only [f₁] at hQ1; linarith only [hQ1], hN⟩
        · push Not at hN
          refine Or.inr ?_
          dsimp only [f₃]
          rw [mem_ofPred_eq, lt_inv_mul_iff₀ hγ_pos]
          linarith only [hN]
      have hset₂ : {Q ∈ frontier D.openSet | t < truncArea D 4 s H' Q} ⊆ {Q | t < f₂ Q} :=
        fun _ h ↦ h.2
      have h1m : MeasurableSet {Q | t < f₁ Q} := hf₁_m measurableSet_Ioi
      calc D.surfaceMeasure {Q | t < f₁ Q}
          = D.surfaceMeasure ({Q | t < f₁ Q} ∩ frontier D.openSet) :=
            (surfaceMeasure_inter_frontier D h1m).symm
        _ ≤ D.surfaceMeasure
              ({Q ∈ frontier D.openSet |
                2 * t < truncArea D 2 s H' Q ∧ (ntMax D.openSet α u Q).toReal ≤ γ * t} ∪
              {Q | t < f₃ Q}) := measure_mono hset₁
        _ ≤ D.surfaceMeasure
              {Q ∈ frontier D.openSet |
                2 * t < truncArea D 2 s H' Q ∧ (ntMax D.openSet α u Q).toReal ≤ γ * t} +
            D.surfaceMeasure {Q | t < f₃ Q} := measure_union_le ..
        _ ≤ ENNReal.ofReal (C_gl * γ ^ (2 * γ_ai)) *
              D.surfaceMeasure {Q ∈ frontier D.openSet | t < truncArea D 4 s H' Q} +
            D.surfaceMeasure {Q | t < f₃ Q} :=
            add_le_add_left
              (hgl D hDmin hDmax hDM hu hu_c hH'_c hH'_eq hH'_m hs hγ_pos hγ_le1 ht_pos) _
        _ ≤ ENNReal.ofReal (1 / (8 * C_ap)) * D.surfaceMeasure {Q | t < f₂ Q} +
            D.surfaceMeasure {Q | t < f₃ Q} :=
            add_le_add_left (mul_le_mul' (ENNReal.ofReal_le_ofReal hγ_small) (measure_mono hset₂)) _
    -- Integrate tail inequality against `g t = 8 * t` over `Ioi 0`
    let I₁ : ℝ≥0∞ := ∫⁻ Q, truncAreaSq D 2 s H' Q ∂D.surfaceMeasure
    let I₄ : ℝ≥0∞ := ∫⁻ Q, truncAreaSq D 4 s H' Q ∂D.surfaceMeasure
    have hI₁_lt : I₁ < ⊤ := lintegral_truncAreaSq_lt_top D hs hH'_c
    have hmeas_int_le :
        I₁ ≤ ENNReal.ofReal (1 / (8 * C_ap)) * (ENNReal.ofReal 4 * I₄) +
          ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
            ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure := by
      rw [show I₁ = ∫⁻ Q, ENNReal.ofReal (4 * f₁ Q ^ 2) ∂D.surfaceMeasure from hI₁_eq.symm,
        ← hI₂_eq, ← hI₃_eq, hlc₁, hlc₂, hlc₃,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left']
      · refine setLIntegral_mono_ae' measurableSet_Ioi ?_
        filter_upwards with t ht
        calc D.surfaceMeasure {Q | t < f₁ Q} * ENNReal.ofReal (g t)
            ≤ (ENNReal.ofReal (1 / (8 * C_ap)) * D.surfaceMeasure {Q | t < f₂ Q} +
                D.surfaceMeasure {Q | t < f₃ Q}) * ENNReal.ofReal (g t) :=
              mul_le_mul_of_nonneg_right (htail t ht) zero_le
          _ = ENNReal.ofReal (1 / (8 * C_ap)) *
                (D.surfaceMeasure {Q | t < f₂ Q} * ENNReal.ofReal (g t)) +
              D.surfaceMeasure {Q | t < f₃ Q} * ENNReal.ofReal (g t) := by ring
      · have hmeas_tail : Measurable (fun t : ℝ ↦ D.surfaceMeasure {a | t < f₂ a}) := by
          have h1 : Measurable (fun t : ℝ ↦ ∫⁻ Q, ({q : ℝ × Euclid3 | q.1 < f₂ q.2}).indicator 1
              (t, Q) ∂D.surfaceMeasure) :=
            Measurable.lintegral_prod_right'
              (measurable_const.indicator
                (measurableSet_lt measurable_fst (hf₂_m.comp measurable_snd)))
          convert h1 using 1
          ext t
          rw [show {a | t < f₂ a} = f₂ ⁻¹' Ioi t from rfl,
            ← lintegral_indicator_one (hf₂_m measurableSet_Ioi)]
          refine lintegral_congr fun Q ↦ ?_
          by_cases h : t < f₂ Q <;> simp [h]
        exact (hmeas_tail.mul
          (continuous_const.mul continuous_id).measurable.ennreal_ofReal).aemeasurable.const_mul _
    -- Absorb `(1 / 2) * I₁` using aperture comparison `I₄ ≤ C_ap * I₁` and `I₁ < ⊤`
    have hI₄_le : I₄ ≤ ENNReal.ofReal C_ap * I₁ := by
      have h := lintegral_truncAreaSq_four_le_two D hs.le hH'_m
      rwa [hDmin, hDmax, hDM] at h
    have hhalf_eq : ENNReal.ofReal (1 / (8 * C_ap)) * (ENNReal.ofReal 4 * ENNReal.ofReal C_ap) =
        ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hCap_pos.ne']; ring
    have hI₁_abs : I₁ ≤ ENNReal.ofReal (1 / 2) * I₁ +
        ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
          ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure := by
      calc I₁ ≤ ENNReal.ofReal (1 / (8 * C_ap)) * (ENNReal.ofReal 4 * (ENNReal.ofReal C_ap * I₁)) +
              ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
                ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure :=
            hmeas_int_le.trans (add_le_add_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI₄_le zero_le) zero_le) _)
        _ = ENNReal.ofReal (1 / 2) * I₁ +
              ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
                ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure := by
            rw [← mul_assoc (ENNReal.ofReal 4), ← mul_assoc (ENNReal.ofReal (1 / (8 * C_ap))),
              hhalf_eq]
    have hI₁_bound : I₁ ≤
        ENNReal.ofReal (8 * γ⁻¹ ^ 2 * C_dahl) *
          ∫⁻ Q, ENNReal.ofReal (u Q ^ 2) ∂D.surfaceMeasure := by
      have hhalf_lt : ENNReal.ofReal (1 / 2) * I₁ ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₁_lt).ne
      have hsub : ENNReal.ofReal (1 / 2) * I₁ ≤
          ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
            ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure := by
        have hsplit : ENNReal.ofReal (1 / 2) * I₁ + ENNReal.ofReal (1 / 2) * I₁ = I₁ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        have hI₁_abs' : ENNReal.ofReal (1 / 2) * I₁ + ENNReal.ofReal (1 / 2) * I₁ ≤
            ENNReal.ofReal (1 / 2) * I₁ +
              ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
                ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure :=
          hsplit.le.trans hI₁_abs
        exact (ENNReal.add_le_add_iff_left hhalf_lt).mp hI₁_abs'
      have hd1 := hdahl D hDmin hDmax hDM hu hu_c
      have hu_sq : ∫⁻ Q, ENNReal.ofReal |u Q| ^ (2 : ℝ) ∂D.surfaceMeasure =
          ∫⁻ Q, ENNReal.ofReal (u Q ^ 2) ∂D.surfaceMeasure :=
        lintegral_congr fun Q ↦ by
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
      rw [hu_sq] at hd1
      calc I₁ = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * I₁) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
              ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure) :=
            mul_le_mul_of_nonneg_left hsub zero_le
        _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (4 * γ⁻¹ ^ 2) *
              (ENNReal.ofReal C_dahl * ∫⁻ Q, ENNReal.ofReal (u Q ^ 2) ∂D.surfaceMeasure)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd1 zero_le) zero_le
        _ = ENNReal.ofReal (8 * γ⁻¹ ^ 2 * C_dahl) *
              ∫⁻ Q, ENNReal.ofReal (u Q ^ 2) ∂D.surfaceMeasure := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    -- Divide by `surfaceLowerConst` using Tonelli lower bound
    have hlo := weightedGrad_le_lintegral_truncAreaSq D le_rfl hs.le hH'_m
    rw [hDmin, hDmax, hDM] at hlo
    have hinv_eq : ENNReal.ofReal (surfaceLowerConst rMin rMax M)⁻¹ *
        ENNReal.ofReal (8 * γ⁻¹ ^ 2 * C_dahl) = ENNReal.ofReal C_wg := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hslo.le)]
      congr 1; dsimp only [C_wg]; ring
    calc ∫⁻ y in D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ},
            ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H' y‖ ^ 2)
        = ENNReal.ofReal (surfaceLowerConst rMin rMax M)⁻¹ *
            (ENNReal.ofReal (surfaceLowerConst rMin rMax M) *
              ∫⁻ y in D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ},
                ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H' y‖ ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hslo.le),
            inv_mul_cancel₀ hslo.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (surfaceLowerConst rMin rMax M)⁻¹ * I₁ :=
          mul_le_mul_of_nonneg_left hlo zero_le
      _ ≤ ENNReal.ofReal (surfaceLowerConst rMin rMax M)⁻¹ *
            (ENNReal.ofReal (8 * γ⁻¹ ^ 2 * C_dahl) *
              ∫⁻ Q, ENNReal.ofReal (u Q ^ 2) ∂D.surfaceMeasure) :=
          mul_le_mul_of_nonneg_left hI₁_bound zero_le
      _ = ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (u Q ^ 2) ∂D.surfaceMeasure := by
          rw [← mul_assoc, hinv_eq]
  -- Pass `s_n = 1 / (n + 1) ↓ 0` via monotone convergence (`lintegral_iSup`)
  let A : ℕ → Set Euclid3 := fun n ↦
    D.openSet ∩ {y | (1 : ℝ) / ((n : ℝ) + 1) < Metric.infDist y D.openSetᶜ}
  have hA_m : ∀ n, MeasurableSet (A n) := fun n ↦
    (D.isOpen_openSet.inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt D.openSetᶜ))).measurableSet
  have hA_mono : Monotone A := fun m n hmn y hy ↦ ⟨hy.1, lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) hy.2⟩
  have hA_union : (⋃ n : ℕ, A n) = D.openSet := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, A]
    constructor
    · rintro ⟨_, hy, _⟩; exact hy
    · intro hy
      have hδ_pos : 0 < Metric.infDist y D.openSetᶜ :=
        lt_of_lt_of_le (div_pos (by linarith only [D.mem_openSet_iff.mp hy]) D.gaugeLipConst_pos)
          (D.infDist_compl_ge y)
      obtain ⟨n, hn⟩ := exists_nat_gt (Metric.infDist y D.openSetᶜ)⁻¹
      refine ⟨n, hy, ?_⟩
      rw [one_div, inv_lt_iff_one_lt_mul₀ (by positivity)]
      have h1 : 1 < (n : ℝ) * Metric.infDist y D.openSetᶜ := (inv_lt_iff_one_lt_mul₀ hδ_pos).mp hn
      nlinarith only [h1, hδ_pos]
  let w : Euclid3 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H' y‖ ^ 2)
  have hw_m : Measurable w :=
    ((Metric.continuous_infDist_pt D.openSetᶜ).measurable.mul
      (hH'_m.norm.pow_const 2)).ennreal_ofReal
  have heq_H : ∫⁻ y in D.openSet, ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H y‖ ^ 2) =
      ∫⁻ y in D.openSet, w y :=
    setLIntegral_congr_fun D.isOpen_openSet.measurableSet fun y hy ↦ by
      dsimp only [w, H']; rw [indicator_of_mem (subset_closure hy)]
  rw [heq_H, ← hA_union, ← lintegral_indicator (MeasurableSet.iUnion hA_m)]
  have hfun : (⋃ n : ℕ, A n).indicator w = fun y ↦ ⨆ n : ℕ, (A n).indicator w y := by
    ext y
    by_cases hy : y ∈ ⋃ n : ℕ, A n
    · rw [indicator_of_mem hy]
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
      exact le_antisymm (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀]))
        (iSup_le fun _ ↦ indicator_le_self' (fun _ _ ↦ zero_le) y)
    · rw [indicator_of_notMem hy]
      have h0 : ∀ n, (A n).indicator w y = 0 := fun n ↦
        indicator_of_notMem (fun h ↦ hy (mem_iUnion.mpr ⟨n, h⟩)) _
      simp [h0]
  rw [hfun, lintegral_iSup (fun n ↦ hw_m.indicator (hA_m n))
    (fun m n hmn y ↦ indicator_le_indicator_of_subset (hA_mono hmn) (fun _ ↦ zero_le) y)]
  exact iSup_le fun n ↦ by
    rw [lintegral_indicator (hA_m n)]
    exact htrunc (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))

end

/-! ### Part 5: Weighted Hessian Bound by Tangential Boundary Gradient -/

/-- Scaled smooth star domain `t • D` for `t ∈ [1/2, 1)` packaged with fixed uniform parameters
`(D.rMin / 2, D.rMax, D.M)`. -/
private def uniformScale (D : SmoothStarDomain) {t : ℝ} (ht_lo : 1 / 2 ≤ t) (ht_hi : t < 1) :
    SmoothStarDomain where
  ρ := fun x ↦ t * D.ρ x
  rMin := D.rMin / 2
  rMax := D.rMax
  M := D.M
  hrMin_pos := by linarith only [D.hrMin_pos]
  hrMin_le_rMax := by linarith only [D.hrMin_pos, D.hrMin_le_rMax]
  hM_nonneg := D.hM_nonneg
  hρ_contDiffOn := contDiffOn_const.mul D.hρ_contDiffOn
  hρ_hom := fun s hs x hx ↦ by rw [D.hρ_hom s hs x hx]
  hρ_lo := fun x hx ↦ by nlinarith only [D.hρ_lo x hx, ht_lo, D.hrMin_pos]
  hρ_hi := fun x hx ↦ by nlinarith only [D.hρ_hi x hx, D.ρ_pos hx, ht_hi, D.rMax_pos]
  hρ_fderiv := fun θ hθ ↦ by
    have hθ0 : θ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hθ; norm_num at hθ
    have hpos : 0 < t := by linarith only [ht_lo]
    have hfd : fderiv ℝ (fun x ↦ t * D.ρ x) θ = t • fderiv ℝ D.ρ θ :=
      fderiv_const_mul (D.differentiableAt_ρ hθ0) t
    rw [hfd, norm_smul, Real.norm_of_nonneg hpos.le]
    nlinarith only [D.hρ_fderiv θ hθ, norm_nonneg (fderiv ℝ D.ρ θ), ht_hi, D.hM_nonneg]

private lemma uniformScale_gauge_eq (D : SmoothStarDomain) {t : ℝ} (ht_lo : 1 / 2 ≤ t)
    (ht_hi : t < 1) (x : Euclid3) :
    (uniformScale D ht_lo ht_hi).gauge x = t⁻¹ * D.gauge x := by
  rw [(uniformScale D ht_lo ht_hi).gauge_apply, D.gauge_apply]
  change ‖x‖ / (t * D.ρ x) = t⁻¹ * (‖x‖ / D.ρ x)
  rw [div_mul_eq_div_div, div_eq_inv_mul]; ring

private lemma uniformScale_openSet_eq (D : SmoothStarDomain) {t : ℝ} (ht_lo : 1 / 2 ≤ t)
    (ht_hi : t < 1) :
    (uniformScale D ht_lo ht_hi).openSet = {x : Euclid3 | D.gauge x < t} := by
  have ht_pos : 0 < t := by linarith only [ht_lo]
  ext x
  rw [(uniformScale D ht_lo ht_hi).mem_openSet_iff, uniformScale_gauge_eq, mem_ofPred_eq,
    inv_mul_lt_iff₀ ht_pos, mul_one]

private lemma uniformScale_closure_subset_openSet (D : SmoothStarDomain) {t : ℝ}
    (ht_lo : 1 / 2 ≤ t) (ht_hi : t < 1) :
    closure (uniformScale D ht_lo ht_hi).openSet ⊆ D.openSet := by
  have ht_pos : 0 < t := by linarith only [ht_lo]
  intro x hx
  rw [(uniformScale D ht_lo ht_hi).closure_openSet_eq, mem_ofPred_eq, uniformScale_gauge_eq,
    inv_mul_le_iff₀ ht_pos, mul_one] at hx
  exact D.mem_openSet_iff.mpr (hx.trans_lt ht_hi)

private lemma uniformScale_bdryMap_eq (D : SmoothStarDomain) {t : ℝ} (ht_lo : 1 / 2 ≤ t)
    (ht_hi : t < 1) (θ : sphere (0 : Euclid3) 1) :
    (uniformScale D ht_lo ht_hi).bdryMap θ = t • D.bdryMap θ := by
  rw [(uniformScale D ht_lo ht_hi).bdryMap_apply, D.bdryMap_apply, smul_smul]
  rfl

private lemma uniformScale_surfaceJacobian_eq (D : SmoothStarDomain) {t : ℝ} (ht_lo : 1 / 2 ≤ t)
    (ht_hi : t < 1) (θ : sphere (0 : Euclid3) 1) :
    (uniformScale D ht_lo ht_hi).surfaceJacobian θ = t ^ 2 * D.surfaceJacobian θ := by
  have ht_pos : 0 < t := by linarith only [ht_lo]
  have hθ0 : (θ : Euclid3) ≠ 0 := SmoothStarDomain.sphere_ne_zero θ
  have hgrad : gradReal (uniformScale D ht_lo ht_hi).gauge θ = t⁻¹ • gradReal D.gauge θ := by
    have hfun : (uniformScale D ht_lo ht_hi).gauge = fun x ↦ t⁻¹ * D.gauge x :=
      funext (uniformScale_gauge_eq D ht_lo ht_hi)
    rw [hfun]
    ext j
    simp only [gradReal_apply, partialDerivReal_apply, PiLp.smul_apply, smul_eq_mul]
    rw [fderiv_const_mul (D.differentiableAt_gauge hθ0) t⁻¹, smul_apply, smul_eq_mul]
  rw [(uniformScale D ht_lo ht_hi).surfaceJacobian_apply, D.surfaceJacobian_apply, hgrad,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
  change (t * D.ρ θ) ^ 3 * (t⁻¹ * ‖gradReal D.gauge θ‖) =
    t ^ 2 * (D.ρ θ ^ 3 * ‖gradReal D.gauge θ‖)
  field_simp [ht_pos.ne']

private lemma norm_fderiv_gradReal_sq_le_sum {ψ : Euclid3 → ℝ} {y : Euclid3}
    (hψ : ContDiffAt ℝ 2 ψ y) :
    ‖fderiv ℝ (gradReal ψ) y‖ ^ 2 ≤ ∑ j : Fin 3, ‖gradReal (partialDerivReal j ψ) y‖ ^ 2 := by
  have hgrad_d : DifferentiableAt ℝ (gradReal ψ) y := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) y := hψ.fderiv_right (by norm_num)
    have hpi : DifferentiableAt ℝ (fun z (j : Fin 3) ↦ gradReal ψ z j) y := by
      refine differentiableAt_pi.mpr fun j ↦ ?_
      have hfun : (fun z ↦ gradReal ψ z j) =
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ ψ := by
        ext z; simp [gradReal_apply, partialDerivReal_apply]
      rw [hfun]
      exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp y
        (h1.differentiableAt one_ne_zero)
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp y hpi
  have hcoord : ∀ (j : Fin 3) (v : Euclid3),
      (fderiv ℝ (gradReal ψ) y v) j = ⟪gradReal (partialDerivReal j ψ) y, v⟫_ℝ := fun j v ↦ by
    have hproj := (EuclideanSpace.proj j).hasFDerivAt.comp y hgrad_d.hasFDerivAt
    have hfun : ((EuclideanSpace.proj j) ∘ gradReal ψ) = partialDerivReal j ψ := by
      ext z; simp [gradReal_apply]
    rw [hfun] at hproj
    have h1 : fderiv ℝ (partialDerivReal j ψ) y v = (fderiv ℝ (gradReal ψ) y v) j := by
      rw [hproj.fderiv]; rfl
    rw [← h1, inner_gradReal_eq_fderiv]
  have hop : ‖fderiv ℝ (gradReal ψ) y‖ ≤
      Real.sqrt (∑ j : Fin 3, ‖gradReal (partialDerivReal j ψ) y‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq : ‖fderiv ℝ (gradReal ψ) y v‖ ^ 2 ≤
        (∑ j : Fin 3, ‖gradReal (partialDerivReal j ψ) y‖ ^ 2) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, hcoord j v]
      have hcs := abs_real_inner_le_norm (gradReal (partialDerivReal j ψ) y) v
      calc ⟪gradReal (partialDerivReal j ψ) y, v⟫_ℝ ^ 2
          = |⟪gradReal (partialDerivReal j ψ) y, v⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖gradReal (partialDerivReal j ψ) y‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖gradReal (partialDerivReal j ψ) y‖ ^ 2 * ‖v‖ ^ 2 := mul_pow ..
    calc ‖fderiv ℝ (gradReal ψ) y v‖
        = Real.sqrt (‖fderiv ℝ (gradReal ψ) y v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((∑ j : Fin 3, ‖gradReal (partialDerivReal j ψ) y‖ ^ 2) * ‖v‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ j : Fin 3, ‖gradReal (partialDerivReal j ψ) y‖ ^ 2) * ‖v‖ := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc ‖fderiv ℝ (gradReal ψ) y‖ ^ 2
      ≤ (Real.sqrt (∑ j : Fin 3, ‖gradReal (partialDerivReal j ψ) y‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = ∑ j : Fin 3, ‖gradReal (partialDerivReal j ψ) y‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

public section

/-- **Weighted Hessian estimate by tangential boundary gradient**: for every `SmoothStarDomain`
`D` with parameters `(rMin, rMax, M)` and every harmonic function `ψ` on `D` whose gradient
extends continuously to `H` on `closure D`,
$$\int_D \delta_D(y) \|D(\nabla \psi)(y)\|^2\,dy \le
  C_{\mathrm{wh}} \int_{\partial D} \|H_T(Q)\|^2\,d\sigma_D(Q),$$
where $H_T(Q) = H(Q) - \langle H(Q), \nu_D(Q) \rangle \nu_D(Q)$. -/
theorem exists_weighted_hessian_le_tangential_grad {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_wh > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {ψ : Euclid3 → ℝ} {H : Euclid3 → Euclid3},
        HarmonicOnNhd ψ D.openSet →
        ContinuousOn H (closure D.openSet) →
        EqOn (gradReal ψ) H D.openSet →
        ∫⁻ y in D.openSet,
          ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) ≤
          ENNReal.ofReal C_wh *
            ∫⁻ Q, ENNReal.ofReal
              (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) ∂D.surfaceMeasure := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_wg, hCwg, hwg⟩ := exists_weighted_grad_le_boundary_l2 (rMin := rMin / 2) (rMax := rMax)
    (by linarith only [hrMin]) (by linarith only [hrMin, hrMinMax]) hM
  set C_rel : ℝ := rellichGlobalConst rMin rMax M
  have hCrel_pos : 0 < C_rel := rellichGlobalConst_pos hrMin hrMax
  set C_wh : ℝ := C_wg * C_rel
  have hCwh_pos : 0 < C_wh := mul_pos hCwg hCrel_pos
  refine ⟨C_wh, hCwh_pos, fun D hDmin hDmax hDM {ψ H} hψ hH_c hH_eq ↦ ?_⟩
  have : IsFiniteMeasure (volume : Measure Euclid3).toSphere :=
    SmoothStarDomain.isFiniteMeasure_toSphere3
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  -- Smoothness of `ψ` on `D.openSet` (via real analyticity of harmonic functions)
  have hψ_smooth : ContDiffOn ℝ ∞ ψ D.openSet := fun y hy ↦
    ((hψ y hy).analyticAt.contDiffAt).contDiffWithinAt
  have hpart_harm : ∀ j : Fin 3, HarmonicOnNhd (partialDerivReal j ψ) D.openSet := fun j ↦ by
    have hfun : partialDerivReal j ψ = fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ)) := by
      ext y; simp [partialDerivReal_apply]
    rw [hfun]
    exact hψ.fderiv_apply (EuclideanSpace.single j (1 : ℝ))
  have hpart_smooth : ∀ j : Fin 3, ContDiffOn ℝ ∞ (partialDerivReal j ψ) D.openSet := fun j ↦ by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ ψ) D.openSet :=
      (hψ_smooth.fderivWithin D.isOpen_openSet.uniqueDiffOn (by simp)).congr
        fun y hy ↦ (fderivWithin_of_isOpen D.isOpen_openSet hy).symm
    have hfun : partialDerivReal j ψ =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ ψ := by
      ext y; simp [partialDerivReal_apply]
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp_contDiffOn hfd
  -- Exhaustion `t_n = 1 - 1 / (n + 3) ↑ 1` with fixed parameters `(rMin / 2, rMax, M)`
  let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have ht_lo : ∀ n : ℕ, (1 / 2 : ℝ) ≤ t n := fun n ↦ by
    dsimp only [t]
    have h1 : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    linarith only [h1]
  have ht_hi : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp only [t]; linarith only [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by linarith only [ht_lo n]
  have ht_lim : Tendsto t atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
      refine hcomp.congr fun n ↦ ?_
      simp only [Nat.cast_add, Nat.cast_ofNat]
      ring_nf
    simpa [t] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  let D_n : ℕ → SmoothStarDomain := fun n ↦ uniformScale D (ht_lo n) (ht_hi n)
  have hcl_sub : ∀ n, closure (D_n n).openSet ⊆ D.openSet := fun n ↦
    uniformScale_closure_subset_openSet D (ht_lo n) (ht_hi n)
  -- Per-`n` weighted Hessian estimate on `D_n`
  have hstep : ∀ n : ℕ,
      ∫⁻ y in (D_n n).openSet,
        ENNReal.ofReal (Metric.infDist y (D_n n).openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) ≤
      ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂(D_n n).surfaceMeasure := fun n ↦ by
    have hopen_sub : (D_n n).openSet ⊆ D.openSet := subset_closure.trans (hcl_sub n)
    have hDn_min : (D_n n).rMin = rMin / 2 := by dsimp only [D_n, uniformScale]; rw [hDmin]
    have hDn_max : (D_n n).rMax = rMax := by dsimp only [D_n, uniformScale]; exact hDmax
    have hDn_M : (D_n n).M = M := by dsimp only [D_n, uniformScale]; exact hDM
    have hj_bnd : ∀ j : Fin 3,
        ∫⁻ y in (D_n n).openSet,
          ENNReal.ofReal (Metric.infDist y (D_n n).openSetᶜ *
            ‖gradReal (partialDerivReal j ψ) y‖ ^ 2) ≤
        ENNReal.ofReal C_wg *
          ∫⁻ Q, ENNReal.ofReal (partialDerivReal j ψ Q ^ 2) ∂(D_n n).surfaceMeasure := fun j ↦ by
      have hcd_grad : ContDiffOn ℝ ∞ (gradReal (partialDerivReal j ψ)) D.openSet :=
        contDiffOn_gradReal D.isOpen_openSet (hpart_smooth j) (by simp)
      exact hwg (D_n n) hDn_min hDn_max hDn_M ((hpart_harm j).mono hopen_sub)
        ((hpart_smooth j).continuousOn.mono (hcl_sub n))
        (hcd_grad.continuousOn.mono (hcl_sub n)) (fun _ _ ↦ rfl)
    have hsum_lhs :
        ∫⁻ y in (D_n n).openSet,
          ENNReal.ofReal (Metric.infDist y (D_n n).openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) ≤
        ∑ j : Fin 3, ∫⁻ y in (D_n n).openSet,
          ENNReal.ofReal (Metric.infDist y (D_n n).openSetᶜ *
            ‖gradReal (partialDerivReal j ψ) y‖ ^ 2) := by
      rw [← lintegral_finsetSum' Finset.univ fun j _ ↦ by
        have hcd_j : ContDiffOn ℝ ∞ (gradReal (partialDerivReal j ψ)) D.openSet :=
          contDiffOn_gradReal D.isOpen_openSet (hpart_smooth j) (by simp)
        have hcont : ContinuousOn (fun y ↦ Metric.infDist y (D_n n).openSetᶜ *
            ‖gradReal (partialDerivReal j ψ) y‖ ^ 2) (D_n n).openSet :=
          (Metric.continuous_infDist_pt (D_n n).openSetᶜ).continuousOn.mul
            ((hcd_j.continuousOn.mono hopen_sub).norm.pow 2)
        exact (hcont.aemeasurable (D_n n).isOpen_openSet.measurableSet).ennreal_ofReal]
      refine setLIntegral_mono_ae' (D_n n).isOpen_openSet.measurableSet ?_
      filter_upwards with y hy
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg Metric.infDist_nonneg (sq_nonneg _)),
        ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (norm_fderiv_gradReal_sq_le_sum ((hψ_smooth y (hopen_sub hy)).contDiffAt
          (D.isOpen_openSet.mem_nhds (hopen_sub hy)) |>.of_le (by simp)))
        Metric.infDist_nonneg)
    have hsum_rhs :
        ∑ j : Fin 3, ∫⁻ Q, ENNReal.ofReal (partialDerivReal j ψ Q ^ 2) ∂(D_n n).surfaceMeasure =
        ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂(D_n n).surfaceMeasure := by
      have hae_j : ∀ j : Fin 3,
          AEMeasurable (fun Q ↦ ENNReal.ofReal (partialDerivReal j ψ Q ^ 2))
            (D_n n).surfaceMeasure := fun j ↦ by
        have hcont : ContinuousOn (fun Q ↦ partialDerivReal j ψ Q ^ 2) (frontier (D_n n).openSet) :=
          ((hpart_smooth j).continuousOn.mono (frontier_subset_closure.trans (hcl_sub n))).pow 2
        exact ((D_n n).integrable_surfaceMeasure_of_continuousOn hcont).aemeasurable.ennreal_ofReal
      rw [← lintegral_finsetSum' Finset.univ (fun j _ ↦ hae_j j)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.mpr (D_n n).surfaceMeasure_compl_frontier] with Q hQ
      have hQfr : Q ∈ frontier (D_n n).openSet := by simpa using hQ
      have hQD : Q ∈ D.openSet := hcl_sub n (frontier_subset_closure hQfr)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ← hH_eq hQD,
        EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [gradReal_apply, Real.norm_eq_abs, sq_abs]
    calc ∫⁻ y in (D_n n).openSet,
            ENNReal.ofReal (Metric.infDist y (D_n n).openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2)
        ≤ ∑ j : Fin 3, ∫⁻ y in (D_n n).openSet,
            ENNReal.ofReal (Metric.infDist y (D_n n).openSetᶜ *
              ‖gradReal (partialDerivReal j ψ) y‖ ^ 2) := hsum_lhs
      _ ≤ ∑ j : Fin 3, (ENNReal.ofReal C_wg *
            ∫⁻ Q, ENNReal.ofReal (partialDerivReal j ψ Q ^ 2) ∂(D_n n).surfaceMeasure) :=
          Finset.sum_le_sum fun j _ ↦ hj_bnd j
      _ = ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂(D_n n).surfaceMeasure := by
          rw [← Finset.mul_sum, hsum_rhs]
  -- RHS limit as `n → ∞` via Dominated Convergence on `S²`
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂(D_n n).surfaceMeasure) atTop
        (𝓝 (∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure)) := by
    obtain ⟨M_H, hMH⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn hH_c
    have hMH_nn : 0 ≤ M_H := (norm_nonneg (H 0)).trans (hMH 0 (subset_closure D.zero_mem_openSet))
    let g_n : ℕ → sphere (0 : Euclid3) 1 → ℝ := fun n θ ↦
      ‖H (t n • D.bdryMap θ)‖ ^ 2 * (t n ^ 2 * D.surfaceJacobian θ)
    let g_lim : sphere (0 : Euclid3) 1 → ℝ := fun θ ↦ ‖H (D.bdryMap θ)‖ ^ 2 * D.surfaceJacobian θ
    have hscale_mem : ∀ (n : ℕ) (θ : sphere (0 : Euclid3) 1),
        t n • D.bdryMap θ ∈ closure D.openSet := fun n θ ↦ by
      rw [← uniformScale_bdryMap_eq D (ht_lo n) (ht_hi n) θ]
      exact subset_closure (hcl_sub n (frontier_subset_closure ((D_n n).bdryMap_mem_frontier θ)))
    have hgn_eq : ∀ n : ℕ,
        ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂(D_n n).surfaceMeasure =
          ENNReal.ofReal (∫ θ, g_n n θ ∂(volume : Measure Euclid3).toSphere) := fun n ↦ by
      have hH_cl : ContinuousOn (fun Q ↦ ‖H Q‖ ^ 2) (frontier (D_n n).openSet) :=
        (hH_c.mono (frontier_subset_closure.trans ((hcl_sub n).trans subset_closure))).norm.pow 2
      have hcont_g : Continuous (g_n n) := by
        have hbm : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ t n • D.bdryMap θ :=
          D.continuous_bdryMap.const_smul (t n)
        exact ((hH_c.comp_continuous hbm (hscale_mem n)).norm.pow 2).mul
          (D.continuous_surfaceJacobian.const_mul (t n ^ 2))
      have hint_g : Integrable (g_n n) (volume : Measure Euclid3).toSphere :=
        hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [ofReal_integral_eq_lintegral_ofReal hint_g
        (ae_of_all _ fun θ ↦ mul_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (D.surfaceJacobian_pos θ).le))]
      have hfn_m :
          Measurable ((frontier (D_n n).openSet).indicator fun Q ↦ ENNReal.ofReal (‖H Q‖ ^ 2)) := by
        convert (measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
          hH_cl).ennreal_ofReal using 1
        ext Q; by_cases hQ : Q ∈ frontier (D_n n).openSet <;> simp [hQ]
      calc ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂(D_n n).surfaceMeasure
          = ∫⁻ Q, (frontier (D_n n).openSet).indicator (fun Q ↦ ENNReal.ofReal (‖H Q‖ ^ 2)) Q
              ∂(D_n n).surfaceMeasure := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_iff.mpr (D_n n).surfaceMeasure_compl_frontier] with Q hQ
            rw [indicator_of_mem (by simpa using hQ)]
        _ = ∫⁻ θ, ENNReal.ofReal ((D_n n).surfaceJacobian θ) *
              (frontier (D_n n).openSet).indicator (fun Q ↦ ENNReal.ofReal (‖H Q‖ ^ 2))
                ((D_n n).bdryMap θ)
              ∂(volume : Measure Euclid3).toSphere := (D_n n).lintegral_surfaceMeasure hfn_m
        _ = ∫⁻ θ, ENNReal.ofReal (g_n n θ) ∂(volume : Measure Euclid3).toSphere := by
            refine lintegral_congr fun θ ↦ ?_
            rw [indicator_of_mem ((D_n n).bdryMap_mem_frontier θ),
              uniformScale_bdryMap_eq D (ht_lo n) (ht_hi n) θ,
              uniformScale_surfaceJacobian_eq D (ht_lo n) (ht_hi n) θ,
              mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hglim_eq :
        ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure =
          ENNReal.ofReal (∫ θ, g_lim θ ∂(volume : Measure Euclid3).toSphere) := by
      have hcont_g : Continuous g_lim :=
        ((hH_c.comp_continuous D.continuous_bdryMap fun θ ↦
          frontier_subset_closure (D.bdryMap_mem_frontier θ)).norm.pow 2).mul
          D.continuous_surfaceJacobian
      have hint_g : Integrable g_lim (volume : Measure Euclid3).toSphere :=
        hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [ofReal_integral_eq_lintegral_ofReal hint_g
        (ae_of_all _ fun θ ↦ mul_nonneg (sq_nonneg _) (D.surfaceJacobian_pos θ).le)]
      have hfn_m :
          Measurable ((frontier D.openSet).indicator fun Q ↦ ENNReal.ofReal (‖H Q‖ ^ 2)) := by
        convert (measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
          ((hH_c.mono frontier_subset_closure).norm.pow 2)).ennreal_ofReal using 1
        ext Q; by_cases hQ : Q ∈ frontier D.openSet <;> simp [hQ]
      calc ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure
          = ∫⁻ Q, (frontier D.openSet).indicator (fun Q ↦ ENNReal.ofReal (‖H Q‖ ^ 2)) Q
              ∂D.surfaceMeasure := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with Q hQ
            rw [indicator_of_mem (by simpa using hQ)]
        _ = ∫⁻ θ, ENNReal.ofReal (D.surfaceJacobian θ) *
              (frontier D.openSet).indicator (fun Q ↦ ENNReal.ofReal (‖H Q‖ ^ 2))
                (D.bdryMap θ)
              ∂(volume : Measure Euclid3).toSphere := D.lintegral_surfaceMeasure hfn_m
        _ = ∫⁻ θ, ENNReal.ofReal (g_lim θ) ∂(volume : Measure Euclid3).toSphere := by
            refine lintegral_congr fun θ ↦ ?_
            rw [indicator_of_mem (D.bdryMap_mem_frontier θ), mul_comm,
              ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hdct : Tendsto (fun n : ℕ ↦ ∫ θ, g_n n θ ∂(volume : Measure Euclid3).toSphere) atTop
        (𝓝 (∫ θ, g_lim θ ∂(volume : Measure Euclid3).toSphere)) := by
      let bound : sphere (0 : Euclid3) 1 → ℝ := fun θ ↦ M_H ^ 2 * D.surfaceJacobian θ
      have hbound_int : Integrable bound (volume : Measure Euclid3).toSphere :=
        (D.continuous_surfaceJacobian.const_mul (M_H ^ 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
      · intro n
        have hbm : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ t n • D.bdryMap θ :=
          D.continuous_bdryMap.const_smul (t n)
        exact (((hH_c.comp_continuous hbm (hscale_mem n)).norm.pow 2).mul
          (D.continuous_surfaceJacobian.const_mul (t n ^ 2))).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun θ ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (D.surfaceJacobian_pos θ).le))]
        have ht2 : t n ^ 2 ≤ 1 := by nlinarith only [ht_lo n, ht_hi n]
        have hHle : ‖H (t n • D.bdryMap θ)‖ ^ 2 ≤ M_H ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hMH _ (hscale_mem n θ)) 2
        calc ‖H (t n • D.bdryMap θ)‖ ^ 2 * (t n ^ 2 * D.surfaceJacobian θ)
            ≤ M_H ^ 2 * (1 * D.surfaceJacobian θ) :=
              mul_le_mul hHle (mul_le_mul_of_nonneg_right ht2 (D.surfaceJacobian_pos θ).le)
                (mul_nonneg (sq_nonneg _) (D.surfaceJacobian_pos θ).le) (sq_nonneg _)
          _ = bound θ := by dsimp only [bound]; ring
      · refine ae_of_all _ fun θ ↦ ?_
        have hseq : Tendsto (fun n : ℕ ↦ t n • D.bdryMap θ) atTop (𝓝 (D.bdryMap θ)) := by
          simpa using ht_lim.smul_const (D.bdryMap θ)
        have hHlim : Tendsto (fun n ↦ ‖H (t n • D.bdryMap θ)‖ ^ 2) atTop
            (𝓝 (‖H (D.bdryMap θ)‖ ^ 2)) :=
          ((hH_c (D.bdryMap θ) (frontier_subset_closure (D.bdryMap_mem_frontier θ))).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
              (Eventually.of_forall fun n ↦ hscale_mem n θ))).norm.pow 2
        have hjlim : Tendsto (fun n ↦ t n ^ 2 * D.surfaceJacobian θ) atTop
            (𝓝 (D.surfaceJacobian θ)) := by
          simpa using (ht_lim.pow 2).mul_const (D.surfaceJacobian θ)
        exact hHlim.mul hjlim
    simp_rw [hgn_eq, hglim_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdct
  -- Pass LHS to the limit via Fatou's lemma
  let F_n : ℕ → Euclid3 → ℝ≥0∞ := fun n ↦
    (D_n n).openSet.indicator fun y ↦
      ENNReal.ofReal (Metric.infDist y (D_n n).openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2)
  have hFn_m : ∀ n, Measurable (F_n n) := fun n ↦ by
    have hcont : ContinuousOn (fun y ↦ Metric.infDist y (D_n n).openSetᶜ *
        ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) (D_n n).openSet := by
      have hgrad_sm : ContDiffOn ℝ ∞ (gradReal ψ) D.openSet :=
        contDiffOn_gradReal D.isOpen_openSet hψ_smooth (by simp)
      have hfd_c : ContinuousOn (fderiv ℝ (gradReal ψ)) D.openSet :=
        hgrad_sm.continuousOn_fderiv_of_isOpen D.isOpen_openSet (by simp)
      have hfd_sub : ContinuousOn (fun y ↦ ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) (D_n n).openSet :=
        (hfd_c.mono (subset_closure.trans (hcl_sub n))).norm.pow 2
      exact (Metric.continuous_infDist_pt (D_n n).openSetᶜ).continuousOn.mul hfd_sub
    have h1 := measurable_indicator_of_continuousOn (D_n n).isOpen_openSet.measurableSet hcont
    convert h1.ennreal_ofReal using 1
    ext y; by_cases hy : y ∈ (D_n n).openSet <;> simp [F_n, hy]
  have hliminf_ge : ∀ y ∈ D.openSet,
      ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) ≤
        liminf (fun n ↦ F_n n y) atTop := fun y hy ↦ by
    have hgt : D.gauge y < 1 := D.mem_openSet_iff.mp hy
    have hdist_lim : ∀ n : ℕ,
        Metric.infDist y D.openSetᶜ - (1 - t n) * D.rMax ≤ Metric.infDist y (D_n n).openSetᶜ :=
      fun n ↦ by
        have hcompl_ne : (D_n n).openSetᶜ.Nonempty := by
          have hθ0 : (EuclideanSpace.single 0 (1 : ℝ) : Euclid3) ∈ sphere (0 : Euclid3) 1 := by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp
          exact ⟨(D_n n).bdryMap ⟨EuclideanSpace.single 0 1, hθ0⟩,
            ((D_n n).isOpen_openSet.frontier_eq ▸ (D_n n).bdryMap_mem_frontier _).2⟩
        refine (Metric.le_infDist hcompl_ne).mpr fun w hw ↦ ?_
        by_cases hwD : w ∈ D.openSet
        · have hgw_ge : t n ≤ D.gauge w := by
            have h1 : ¬ D.gauge w < t n := fun hlt ↦ hw (by
              rw [show (D_n n).openSet = {x : Euclid3 | D.gauge x < t n} from
                uniformScale_openSet_eq D (ht_lo n) (ht_hi n)]
              exact hlt)
            exact not_lt.mp h1
          have hgw_pos : 0 < D.gauge w := (ht_pos n).trans_le hgw_ge
          have hw0 : w ≠ 0 := fun h0 ↦ by
            rw [h0, D.gauge_apply, norm_zero, zero_div] at hgw_pos
            exact lt_irrefl 0 hgw_pos
          let w' : Euclid3 := (D.gauge w)⁻¹ • w
          have hw'_compl : w' ∈ D.openSetᶜ := by
            rw [mem_compl_iff, D.mem_openSet_iff, not_lt]
            change 1 ≤ D.gauge ((D.gauge w)⁻¹ • w)
            rw [D.gauge_smul (inv_pos.mpr hgw_pos), inv_mul_cancel₀ hgw_pos.ne']
          have hdist_ww' : dist w w' ≤ (1 - t n) * D.rMax := by
            have h1mg_pos : 0 < 1 - D.gauge w := by linarith only [D.mem_openSet_iff.mp hwD]
            have hsub : w - w' = (-(1 - D.gauge w) / D.gauge w) • w := by
              dsimp only [w']
              rw [show w - (D.gauge w)⁻¹ • w = (1 - (D.gauge w)⁻¹) • w by rw [sub_smul, one_smul]]
              congr 1; field_simp [hgw_pos.ne']; ring
            have hwn : ‖w‖ = D.gauge w * D.ρ w := by
              rw [D.gauge_apply, div_mul_cancel₀ _ (D.ρ_ne_zero hw0)]
            rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, neg_div, abs_neg,
              abs_of_nonneg (div_nonneg h1mg_pos.le hgw_pos.le), hwn, ← mul_assoc,
              div_mul_cancel₀ _ hgw_pos.ne']
            nlinarith only [hgw_ge, D.hρ_hi w hw0, D.ρ_pos hw0, h1mg_pos]
          have htri : Metric.infDist y D.openSetᶜ ≤ dist y w + dist w w' :=
            (Metric.infDist_le_dist_of_mem hw'_compl).trans (dist_triangle y w w')
          linarith only [htri, hdist_ww']
        · have h1 : Metric.infDist y D.openSetᶜ ≤ dist y w := Metric.infDist_le_dist_of_mem hwD
          have h2 : 0 ≤ (1 - t n) * D.rMax := mul_nonneg (by linarith only [ht_hi n]) D.rMax_pos.le
          linarith only [h1, h2]
    have hlow_ev : ∀ᶠ n in atTop,
        ENNReal.ofReal ((Metric.infDist y D.openSetᶜ - (1 - t n) * D.rMax) *
          ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) ≤ F_n n y := by
      filter_upwards [ht_lim.eventually (Ioi_mem_nhds hgt)] with n hn
      have hyDn : y ∈ (D_n n).openSet := by
        rw [show (D_n n).openSet = {x : Euclid3 | D.gauge x < t n} from
          uniformScale_openSet_eq D (ht_lo n) (ht_hi n)]
        exact hn
      dsimp only [F_n]
      rw [indicator_of_mem hyDn]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hdist_lim n) (sq_nonneg _))
    have hlow_lim :
        Tendsto (fun n ↦ ENNReal.ofReal ((Metric.infDist y D.openSetᶜ - (1 - t n) * D.rMax) *
          ‖fderiv ℝ (gradReal ψ) y‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun n ↦ Metric.infDist y D.openSetᶜ - (1 - t n) * D.rMax) atTop
          (𝓝 (Metric.infDist y D.openSetᶜ)) := by
        have hsub : Tendsto (fun n ↦ (1 : ℝ) - t n) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim
        simpa using (tendsto_const_nhds (x := Metric.infDist y D.openSetᶜ)).sub
          (hsub.mul_const D.rMax)
      exact h1.mul_const _
    rw [← hlow_lim.liminf_eq]
    exact liminf_le_liminf hlow_ev
  have hhess_le_H :
      ∫⁻ y in D.openSet,
        ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) ≤
      ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure := by
    have hfatou : ∫⁻ y in D.openSet, liminf (fun n ↦ F_n n y) atTop ≤
        liminf (fun n ↦ ∫⁻ y in D.openSet, F_n n y) atTop :=
      MeasureTheory.lintegral_liminf_le hFn_m
    have hlim_rhs : Tendsto (fun n ↦ ENNReal.ofReal C_wg *
        ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂(D_n n).surfaceMeasure) atTop
        (𝓝 (ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure)) :=
      (ENNReal.Tendsto.const_mul hrhs_tendsto (Or.inr ENNReal.ofReal_ne_top))
    have hliminf_le :
        liminf (fun n ↦ ∫⁻ y in D.openSet, F_n n y) atTop ≤
          ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure := by
      rw [← hlim_rhs.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      have hsub_n : (D_n n).openSet ⊆ D.openSet := subset_closure.trans (hcl_sub n)
      have heq_n : ∫⁻ y in D.openSet, F_n n y =
          ∫⁻ y in (D_n n).openSet,
            ENNReal.ofReal (Metric.infDist y (D_n n).openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2) := by
        rw [setLIntegral_indicator (D_n n).isOpen_openSet.measurableSet,
          inter_eq_left.mpr hsub_n]
      rw [heq_n]
      exact hstep n
    calc ∫⁻ y in D.openSet,
            ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2)
        ≤ ∫⁻ y in D.openSet, liminf (fun n ↦ F_n n y) atTop :=
          setLIntegral_mono_ae' D.isOpen_openSet.measurableSet (ae_of_all _ hliminf_ge)
      _ ≤ liminf (fun n ↦ ∫⁻ y in D.openSet, F_n n y) atTop := hfatou
      _ ≤ ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure := hliminf_le
  -- Combine with Rellich's global normal-by-tangential estimate
  have hrel := D.rellich_global_normal_le_tangential hψ hH_c hH_eq
  rw [hDmin, hDmax, hDM] at hrel
  have hH_int : Integrable (fun Q ↦ ‖H Q‖ ^ 2) D.surfaceMeasure :=
    D.integrable_surfaceMeasure_of_continuousOn ((hH_c.mono frontier_subset_closure).norm.pow 2)
  have hHT_int : Integrable
      (fun Q ↦ ‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) D.surfaceMeasure := by
    have hν_c : ContinuousOn D.outwardNormal (frontier D.openSet) :=
      D.contDiffOn_outwardNormal.continuousOn.mono D.frontier_subset_compl_zero
    have hH_fr : ContinuousOn H (frontier D.openSet) := hH_c.mono frontier_subset_closure
    have hinner : ContinuousOn (fun Q ↦ ⟪H Q, D.outwardNormal Q⟫_ℝ) (frontier D.openSet) :=
      hH_fr.inner hν_c
    have hproj : ContinuousOn (fun Q ↦ ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q)
        (frontier D.openSet) := hinner.smul hν_c
    have hsub : ContinuousOn (fun Q ↦ H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q)
        (frontier D.openSet) := hH_fr.sub hproj
    exact D.integrable_surfaceMeasure_of_continuousOn (hsub.norm.pow 2)
  have hrel_lint :
      ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure ≤
        ENNReal.ofReal C_rel *
          ∫⁻ Q, ENNReal.ofReal
            (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) ∂D.surfaceMeasure := by
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hHT_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul hCrel_pos.le]
    exact ENNReal.ofReal_le_ofReal hrel
  calc ∫⁻ y in D.openSet,
          ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖fderiv ℝ (gradReal ψ) y‖ ^ 2)
      ≤ ENNReal.ofReal C_wg * ∫⁻ Q, ENNReal.ofReal (‖H Q‖ ^ 2) ∂D.surfaceMeasure := hhess_le_H
    _ ≤ ENNReal.ofReal C_wg *
          (ENNReal.ofReal C_rel *
            ∫⁻ Q, ENNReal.ofReal
              (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) ∂D.surfaceMeasure) :=
        mul_le_mul_of_nonneg_left hrel_lint zero_le
    _ = ENNReal.ofReal C_wh *
          ∫⁻ Q, ENNReal.ofReal
            (‖H Q - ⟪H Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q‖ ^ 2) ∂D.surfaceMeasure := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCwg.le]

end

end MeasureTheory
