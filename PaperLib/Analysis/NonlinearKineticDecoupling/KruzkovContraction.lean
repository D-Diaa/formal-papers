module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kružkov Kato Cone Contraction, $L^\infty$ Maximum Principle, and Uniqueness

Establishes finite-speed Kato cone contraction, the $L^\infty$ maximum principle bootstrap,
and $L^1_{\mathrm{loc}}$ uniqueness for Kružkov entropy solutions of multidimensional
scalar conservation laws.

## Main declarations

- `kruzkov_cone_contraction_of_ae_bound`: finite-speed cone contraction given an a.e.
  space-time $L^\infty$ bound $B$.
- `kruzkov_kato_cone_contraction_proof`: unconditional `KruzkovScalarKatoConeContraction`
  with exact characteristic speed `kruzkovScalarMaxSpeed`.
- `kruzkov_uniqueness_ae_proof`: uniqueness of Kružkov entropy solutions for $L^\infty$ data.
-/

@[expose] public section

open scoped ContDiff ENNReal RealInnerProductSpace

namespace MeasureTheory

section KatoConeContraction

variable {d : ℕ}

private lemma cone_integral_continuous {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F v₀ v)
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    {R_supp : ℝ} (hψ_supp : ∀ t ≥ 0, ∀ x, R_supp < ‖x‖ → ψ (t, x) = 0) :
    ContinuousOn
      (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin d), max (u t x - v t x) 0 * ψ (t, x))
      (Set.Ici 0) := by
  intro t₀ ht₀
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (max R_supp 0)
  have hK_comp : IsCompact K := ProperSpace.isCompact_closedBall _ _
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hψ_out : ∀ t ≥ 0, ∀ x ∉ K, max (u t x - v t x) 0 * ψ (t, x) = 0 := fun t ht x hx ↦ by
    have hgt : R_supp < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      linarith [le_max_left R_supp 0]
    simp [hψ_supp t ht x hgt]
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨Mψ, hMψ⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := t₀ + 1)).prod hK_comp).exists_bound_of_continuousOn
      hψ_cont.continuousOn
  let Cψ : ℝ := max Mψ 0 + 1
  have hCψ_pos : 0 < Cψ := by positivity
  have huc :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := t₀ + 1)).prod hK_comp).uniformContinuousOn_of_continuous
      hψ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hi_u0 := (hu.locallyIntegrable ht₀).integrableOn_isCompact hK_comp
  have hi_v0 := (hv.locallyIntegrable ht₀).integrableOn_isCompact hK_comp
  have hi_uv0 : IntegrableOn (fun x ↦ max (u t₀ x - v t₀ x) 0) K volume :=
    Integrable.sup (hi_u0.sub hi_v0) (integrableOn_const hK_comp.measure_lt_top.ne)
  let I₀ : ℝ := (∫ x in K, max (u t₀ x - v t₀ x) 0) + 1
  have hI₀_pos : 0 < I₀ :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ le_max_right _ _) zero_lt_one
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := huc (ε / (3 * I₀)) (div_pos hε (by positivity))
  have htu := hu.tendsto_l1 hK_comp ht₀
  have htv := hv.tendsto_l1 hK_comp ht₀
  have hε3_pos : 0 < ε / (3 * Cψ) := div_pos hε (by positivity)
  have hε3 : ENNReal.ofReal (ε / (3 * Cψ)) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, hε3_pos]
  have hmem_u : {t | eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) <
      ENNReal.ofReal (ε / (3 * Cψ))} ∈ nhdsWithin t₀ (Set.Ici 0) :=
    htu.eventually (Iio_mem_nhds (pos_iff_ne_zero.mpr hε3))
  have hmem_v : {t | eLpNorm (fun x ↦ v t x - v t₀ x) 1 (volume.restrict K) <
      ENNReal.ofReal (ε / (3 * Cψ))} ∈ nhdsWithin t₀ (Set.Ici 0) :=
    htv.eventually (Iio_mem_nhds (pos_iff_ne_zero.mpr hε3))
  rw [Metric.mem_nhdsWithin_iff] at hmem_u hmem_v
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := hmem_u
  obtain ⟨δ_v, hδ_v_pos, hδ_v⟩ := hmem_v
  refine ⟨min (min δ_u δ_v) (min δ_ψ 1),
    lt_min (lt_min hδ_u_pos hδ_v_pos) (lt_min hδ_ψ_pos zero_lt_one),
    fun t ht hdist ↦ ?_⟩
  have htu' : eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) <
      ENNReal.ofReal (ε / (3 * Cψ)) :=
    hδ_u ⟨Metric.mem_ball.mpr (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))), ht⟩
  have htv' : eLpNorm (fun x ↦ v t x - v t₀ x) 1 (volume.restrict K) <
      ENNReal.ofReal (ε / (3 * Cψ)) :=
    hδ_v ⟨Metric.mem_ball.mpr (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))), ht⟩
  have ht_le : t ≤ t₀ + 1 := by
    have h1 : |t - t₀| < 1 := by
      simpa [Real.dist_eq] using hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp h1).2]
  have ht_ψ : dist t t₀ < δ_ψ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  rw [Real.dist_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (hψ_out t ht),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hψ_out t₀ ht₀)]
  have hi_ut := (hu.locallyIntegrable ht).integrableOn_isCompact hK_comp
  have hi_vt := (hv.locallyIntegrable ht).integrableOn_isCompact hK_comp
  have hi_uvt : IntegrableOn (fun x ↦ max (u t x - v t x) 0) K volume :=
    Integrable.sup (hi_ut.sub hi_vt) (integrableOn_const hK_comp.measure_lt_top.ne)
  have hi_prod : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ + 1),
      IntegrableOn (fun x ↦ max (u s x - v s x) 0) K volume →
      IntegrableOn (fun x ↦ max (u s x - v s x) 0 * ψ (s, x)) K volume := fun s hs hi ↦
    Integrable.mono (hi.norm.const_mul Cψ) (hi.aestronglyMeasurable.mul
      ((hψ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      ((ae_restrict_mem hK_meas).mono fun x hx ↦ by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hCψ_pos.le (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hMψ (s, x) ⟨hs, hx⟩).trans (by dsimp only [Cψ]; linarith [le_max_left Mψ 0]))
          (norm_nonneg _))
  have hi_t := hi_prod t ⟨ht, ht_le⟩ hi_uvt
  have hi_0 := hi_prod t₀ ⟨ht₀, by linarith⟩ hi_uv0
  have hi_u_diff : IntegrableOn (fun x ↦ |u t x - u t₀ x|) K volume := (hi_ut.sub hi_u0).norm
  have hi_v_diff : IntegrableOn (fun x ↦ |v t x - v t₀ x|) K volume := (hi_vt.sub hi_v0).norm
  have h1_u : ∫ x in K, |u t x - u t₀ x| < ε / (3 * Cψ) := by
    have hu_sub : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume := hi_ut.sub hi_u0
    have h_eq : ENNReal.ofReal (∫ x in K, ‖u t x - u t₀ x‖) =
        eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hu_sub.aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm hu_sub]
    rw [← h_eq] at htu'
    simpa [Real.norm_eq_abs] using
      (ENNReal.ofReal_lt_ofReal_iff (div_pos hε (by positivity))).mp htu'
  have h1_v : ∫ x in K, |v t x - v t₀ x| < ε / (3 * Cψ) := by
    have hv_sub : IntegrableOn (fun x ↦ v t x - v t₀ x) K volume := hi_vt.sub hi_v0
    have h_eq : ENNReal.ofReal (∫ x in K, ‖v t x - v t₀ x‖) =
        eLpNorm (fun x ↦ v t x - v t₀ x) 1 (volume.restrict K) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hv_sub.aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm hv_sub]
    rw [← h_eq] at htv'
    simpa [Real.norm_eq_abs] using
      (ENNReal.ofReal_lt_ofReal_iff (div_pos hε (by positivity))).mp htv'
  rw [← integral_sub hi_t hi_0, ← Real.norm_eq_abs]
  have hpt : ∀ x ∈ K,
      ‖max (u t x - v t x) 0 * ψ (t, x) - max (u t₀ x - v t₀ x) 0 * ψ (t₀, x)‖ ≤
        Cψ * |u t x - u t₀ x| + Cψ * |v t x - v t₀ x| +
          (ε / (3 * I₀)) * max (u t₀ x - v t₀ x) 0 := fun x hx ↦ by
    have hmax_lip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_left hb]
    have hψt : |ψ (t, x)| ≤ Cψ :=
      (hMψ (t, x) ⟨⟨ht, ht_le⟩, hx⟩).trans (by dsimp only [Cψ]; linarith [le_max_left Mψ 0])
    have hψd : |ψ (t, x) - ψ (t₀, x)| ≤ ε / (3 * I₀) := by
      have hd := hδ_ψ (t, x) ⟨⟨ht, ht_le⟩, hx⟩ (t₀, x) ⟨⟨ht₀, by linarith⟩, hx⟩ (by
        rw [Prod.dist_eq, dist_self]; exact max_lt ht_ψ hδ_ψ_pos)
      rw [Real.dist_eq] at hd; exact hd.le
    have hrew : max (u t x - v t x) 0 * ψ (t, x) - max (u t₀ x - v t₀ x) 0 * ψ (t₀, x) =
        (max (u t x - v t x) 0 - max (u t₀ x - v t₀ x) 0) * ψ (t, x) +
        max (u t₀ x - v t₀ x) 0 * (ψ (t, x) - ψ (t₀, x)) := by ring
    rw [hrew, Real.norm_eq_abs]
    have hA : |(max (u t x - v t x) 0 - max (u t₀ x - v t₀ x) 0) * ψ (t, x)| ≤
        Cψ * (|u t x - u t₀ x| + |v t x - v t₀ x|) := by
      rw [abs_mul, mul_comm]
      refine mul_le_mul hψt ?_ (abs_nonneg _) hCψ_pos.le
      calc |max (u t x - v t x) 0 - max (u t₀ x - v t₀ x) 0|
          ≤ |(u t x - v t x) - (u t₀ x - v t₀ x)| := hmax_lip _ _
        _ = |(u t x - u t₀ x) - (v t x - v t₀ x)| := by ring_nf
        _ ≤ |u t x - u t₀ x| + |v t x - v t₀ x| := abs_sub _ _
    have hB : |max (u t₀ x - v t₀ x) 0 * (ψ (t, x) - ψ (t₀, x))| ≤
        (ε / (3 * I₀)) * max (u t₀ x - v t₀ x) 0 := by
      rw [abs_mul, abs_of_nonneg (le_max_right _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right hψd (le_max_right _ _)
    exact (abs_add_le _ _).trans (by linarith)
  have hi_uv_sum : IntegrableOn (fun x ↦ Cψ * |u t x - u t₀ x| + Cψ * |v t x - v t₀ x|)
      K volume := (hi_u_diff.const_mul Cψ).add (hi_v_diff.const_mul Cψ)
  have hbound : ∫ x in K, ‖max (u t x - v t x) 0 * ψ (t, x) -
        max (u t₀ x - v t₀ x) 0 * ψ (t₀, x)‖ ≤
      Cψ * (∫ x in K, |u t x - u t₀ x|) + Cψ * (∫ x in K, |v t x - v t₀ x|) +
        (ε / (3 * I₀)) * ∫ x in K, max (u t₀ x - v t₀ x) 0 := by
    calc ∫ x in K, ‖_‖
        ≤ ∫ x in K, (Cψ * |u t x - u t₀ x| + Cψ * |v t x - v t₀ x| +
            (ε / (3 * I₀)) * max (u t₀ x - v t₀ x) 0) :=
          setIntegral_mono_on (hi_t.sub hi_0).norm
            (hi_uv_sum.add (hi_uv0.const_mul (ε / (3 * I₀)))) hK_meas hpt
      _ = _ := by
          rw [integral_add hi_uv_sum (hi_uv0.const_mul (ε / (3 * I₀))),
            integral_add (hi_u_diff.const_mul Cψ) (hi_v_diff.const_mul Cψ),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have h1 : Cψ * (∫ x in K, |u t x - u t₀ x|) < ε / 3 := by
    calc Cψ * (∫ x in K, |u t x - u t₀ x|) < Cψ * (ε / (3 * Cψ)) :=
          mul_lt_mul_of_pos_left h1_u hCψ_pos
      _ = ε / 3 := by field_simp
  have h2 : Cψ * (∫ x in K, |v t x - v t₀ x|) < ε / 3 := by
    calc Cψ * (∫ x in K, |v t x - v t₀ x|) < Cψ * (ε / (3 * Cψ)) :=
          mul_lt_mul_of_pos_left h1_v hCψ_pos
      _ = ε / 3 := by field_simp
  have h3 : (ε / (3 * I₀)) * ∫ x in K, max (u t₀ x - v t₀ x) 0 < ε / 3 := by
    have hlt : ∫ x in K, max (u t₀ x - v t₀ x) 0 < I₀ := by dsimp only [I₀]; linarith
    calc (ε / (3 * I₀)) * ∫ x in K, max (u t₀ x - v t₀ x) 0
        < (ε / (3 * I₀)) * I₀ := mul_lt_mul_of_pos_left hlt (div_pos hε (by positivity))
      _ = ε / 3 := by field_simp
  exact (norm_integral_le_integral_norm _).trans_lt (by linarith)

private lemma integral_scaled_ramp_deriv {α : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Set.Ioo (0 : ℝ) 1) {a h : ℝ} (hh : 0 < h) :
    ∫ t : ℝ, h⁻¹ * deriv α ((t - a) / h) = 1 := by
  have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
  have hd_cont : Continuous (deriv α) := hα1_cd.continuous_deriv le_rfl
  have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ α ((s - a) / h))
      (h⁻¹ * deriv α ((t - a) / h)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (s - a) / h) (1 / h) t :=
      ((hasDerivAt_id t).sub_const a).div_const h
    simpa only [Function.comp_def, one_div, mul_comm] using
      (hα1_cd.differentiable one_ne_zero ((t - a) / h)).hasDerivAt.comp t h1
  have hout : ∀ t ∉ Set.Ioc a (a + h), h⁻¹ * deriv α ((t - a) / h) = 0 := fun t ht ↦ by
    have hnot : (t - a) / h ∉ tsupport (deriv α) := fun hm ↦ by
      have hoo := hα_ts hm
      rw [Set.mem_Ioo, lt_div_iff₀ hh, div_lt_iff₀ hh] at hoo
      exact ht ⟨by linarith, by linarith⟩
    simp [eq_zero_of_notMem_tsupport hnot]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + h),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t)
      (Continuous.intervalIntegrable (by fun_prop) a (a + h))]
  have h1 : (a + h - a) / h = 1 := by field_simp; ring
  have h0 : (a - a) / h = 0 := by simp
  rw [h1, h0, hα1 1 le_rfl, hα0 0 le_rfl, sub_zero]

/-- Finite-speed Kato cone contraction for a $C^1$ flux $F$ given an explicit space-time a.e.
$L^\infty$ bound $B \ge 0$ on entropy solutions $u$ and $v$, with speed
$M = \sup_{|s| \le B} \|F'(s)\|$. -/
theorem kruzkov_cone_contraction_of_ae_bound {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F v₀ v)
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p.1 p.2| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p.1 p.2| ≤ B)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) :
    ∫ x in Metric.ball x₀ R, max (u T x - v T x) 0 ≤
      ∫ x in Metric.ball x₀ (R + sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B) * T),
        max (u₀ x - v₀ x) 0 := by
  let M := sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B)
  have hM_nn : 0 ≤ M := by
    have hbdd := (isCompact_Icc (a := -B) (b := B)).bddAbove_image
      (hF.continuous_deriv le_rfl).norm.continuousOn
    exact (norm_nonneg (deriv F 0)).trans (le_csSup hbdd ⟨0, ⟨by linarith, hB⟩, rfl⟩)
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp only [mul_zero, add_zero]
    refine (integral_congr_ae ?_).le
    filter_upwards [ae_restrict_of_ae hu.ae_eq_zero, ae_restrict_of_ae hv.ae_eq_zero] with x hx1 hx2
    rw [hx1, hx2]
  have hsub_ball : ∀ R' : ℝ, 0 < R' → R' < R →
      ∫ x in Metric.ball x₀ R', max (u T x - v T x) 0 ≤
        ∫ x in Metric.ball x₀ (R + M * T), max (u₀ x - v₀ x) 0 := by
    intro R' hR'_pos hR'_lt
    obtain ⟨α, hα_cd, hα_d_nn, hα0, hα1, hα_01, hα_ts⟩ := exists_smooth_ramp
    have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
    have hα_mono : Monotone α :=
      monotone_of_deriv_nonneg (hα1_cd.differentiable one_ne_zero) hα_d_nn
    let β : ℝ → ℝ := fun r ↦ 1 - α r
    have hβ_cd : ContDiff ℝ ∞ β := contDiff_const.sub hα_cd
    have hβ1_cd : ContDiff ℝ 1 β := hβ_cd.of_le (by simp)
    let δ : ℝ := (R - R') / 3
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    let R_p : ℝ := R' + δ
    let rε : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ √(‖x - x₀‖ ^ 2 + δ ^ 2)
    have hrε_pos : ∀ x, 0 < ‖x - x₀‖ ^ 2 + δ ^ 2 := fun x ↦ by positivity
    have hrε_cd : ContDiff ℝ ∞ rε :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ |>.add contDiff_const).sqrt
        fun x ↦ (hrε_pos x).ne'
    have hrε_fderiv : ∀ x w, |fderiv ℝ rε x w| ≤ ‖w‖ := fun x w ↦ by
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ 2 + δ ^ 2)
          ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
        have hi := ((hasFDerivAt_id x).sub_const x₀).inner ℝ ((hasFDerivAt_id x).sub_const x₀)
        have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ 2 + δ ^ 2) =
            fun y ↦ ⟪y - x₀, y - x₀⟫ + δ ^ 2 := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
        rw [hcongr]
        have hder : fderivInnerCLM ℝ (id x - x₀, id x - x₀) ∘L
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) =
            (2 : ℝ) • innerSL ℝ (x - x₀) := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
            innerSL_apply_apply, smul_eq_mul, id_eq, real_inner_comm v, two_mul]
        have h1 := hi.add_const (δ ^ 2)
        rw [hder] at h1
        exact h1
      have hsqrt := (Real.hasDerivAt_sqrt (hrε_pos x).ne').comp_hasFDerivAt x hsq
      have hrε_eq : rε = (fun s ↦ √s) ∘ fun y ↦ ‖y - x₀‖ ^ 2 + δ ^ 2 := rfl
      rw [hrε_eq, hsqrt.fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      have hdiv : 1 / (2 * √(‖x - x₀‖ ^ 2 + δ ^ 2)) * (2 * ⟪x - x₀, w⟫) =
          ⟪x - x₀, w⟫ / √(‖x - x₀‖ ^ 2 + δ ^ 2) := by
        have hrt : √(‖x - x₀‖ ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hrε_pos x)).ne'
        field_simp
      rw [hdiv, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hrε_pos x))]
      have hcs : |⟪x - x₀, w⟫| ≤ ‖x - x₀‖ * ‖w‖ := abs_real_inner_le_norm (x - x₀) w
      have hle : ‖x - x₀‖ ≤ √(‖x - x₀‖ ^ 2 + δ ^ 2) :=
        calc ‖x - x₀‖ = √(‖x - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (x - x₀))).symm
          _ ≤ √(‖x - x₀‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (hrε_pos x))]
      exact hcs.trans ((mul_le_mul_of_nonneg_right hle (norm_nonneg w)).trans_eq (mul_comm _ _))
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ β ((rε p.2 - (R_p + M * (T - p.1))) / δ)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      hβ_cd.comp (((hrε_cd.comp contDiff_snd).sub
        (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_fst)))).div_const δ)
    have hψ1_cd : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
    have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ by
      dsimp only [ψ, β]; linarith [(hα_01 ((rε p.2 - (R_p + M * (T - p.1))) / δ)).2]
    have hψ_le1 : ∀ p, ψ p ≤ 1 := fun p ↦ by
      dsimp only [ψ, β]; linarith [(hα_01 ((rε p.2 - (R_p + M * (T - p.1))) / δ)).1]
    let R_supp : ℝ := ‖x₀‖ + (R_p + M * T + δ)
    have hψ_supp : ∀ t ≥ 0, ∀ x, R_supp < ‖x‖ → ψ (t, x) = 0 := fun t ht x hx ↦ by
      have hnx : R_p + M * T + δ < ‖x - x₀‖ := by
        have htri2 := norm_add_le (x - x₀) x₀
        rw [sub_add_cancel] at htri2
        dsimp only [R_supp] at hx; linarith
      have hr : R_p + M * (T - t) + δ ≤ rε x := by
        have h1 : ‖x - x₀‖ ≤ rε x := by
          rw [← Real.sqrt_sq (norm_nonneg (x - x₀))]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have h2 : M * (T - t) ≤ M * T := mul_le_mul_of_nonneg_left (by linarith) hM_nn
        linarith
      have hge1 : 1 ≤ (rε x - (R_p + M * (T - t))) / δ := by
        rw [le_div_iff₀ hδ_pos]; linarith
      simp [ψ, β, hα1 _ hge1]
    have hcone_nonpos : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
        max (u p.1 p.2 - v p.1 p.2) 0 * deriv (fun t ↦ ψ (t, p.2)) p.1 +
          fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)) ≤ 0 := by
      filter_upwards [hub, hvb] with p hp hq
      let s : ℝ := (rε p.2 - (R_p + M * (T - p.1))) / δ
      have hβd : deriv β s = -deriv α s :=
        ((hα1_cd.differentiable one_ne_zero s).hasDerivAt.const_sub 1).deriv
      have hdt : deriv (fun t ↦ ψ (t, p.2)) p.1 = deriv β s * (M / δ) := by
        have hd_in : HasDerivAt (fun t ↦ (rε p.2 - (R_p + M * (T - t))) / δ) (M / δ) p.1 := by
          have h1 : HasDerivAt (fun t ↦ T - t) (-1) p.1 := (hasDerivAt_id p.1).const_sub T
          have h2 := ((h1.const_mul M).const_add R_p).const_sub (rε p.2) |>.div_const δ
          convert h2 using 1; ring
        exact ((hβ1_cd.differentiable one_ne_zero s).hasDerivAt.comp p.1 hd_in).deriv
      have hdx : fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)) =
          deriv β s * (fderiv ℝ rε p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)) / δ) := by
        have hf_in : HasFDerivAt (fun x ↦ (rε x - (R_p + M * (T - p.1))) / δ)
            ((1 / δ) • fderiv ℝ rε p.2) p.2 := by
          have h1 := ((hrε_cd.of_le (by simp)).differentiable one_ne_zero p.2).hasFDerivAt.sub_const
            (R_p + M * (T - p.1))
          have hdiv := ((hasDerivAt_id
            (rε p.2 - (R_p + M * (T - p.1)))).div_const δ).comp_hasFDerivAt p.2 h1
          simpa only [Function.comp_def, id_eq] using hdiv
        have hcomp := (hβ1_cd.differentiable one_ne_zero s).hasDerivAt.comp_hasFDerivAt p.2 hf_in
        have hψ_eq : (fun x ↦ ψ (p.1, x)) = β ∘ fun x ↦ (rε x - (R_p + M * (T - p.1))) / δ := rfl
        rw [hψ_eq, hcomp.fderiv]; simp [div_eq_inv_mul]
      rw [hdt, hdx, hβd]
      have hsum : max (u p.1 p.2 - v p.1 p.2) 0 * (-deriv α s * (M / δ)) +
          -deriv α s * (fderiv ℝ rε p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)) / δ) =
          -(deriv α s / δ) * (M * max (u p.1 p.2 - v p.1 p.2) 0 +
            fderiv ℝ rε p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2))) := by ring
      rw [hsum]
      have hcoeff : 0 ≤ deriv α s / δ := div_nonneg (hα_d_nn s) hδ_pos.le
      have hinner : 0 ≤ M * max (u p.1 p.2 - v p.1 p.2) 0 +
          fderiv ℝ rε p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)) := by
        have h1 := hrε_fderiv p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2))
        have h2 := norm_kruzkovPosFlux_le hF hp hq
        linarith [(abs_le.mp h1).1]
      nlinarith
    let G : ℝ → ℝ := fun t ↦ ∫ x : EuclideanSpace ℝ (Fin d), max (u t x - v t x) 0 * ψ (t, x)
    have hG_cont : ContinuousOn G (Set.Ici 0) :=
      cone_integral_continuous hu hv hψ_cd.continuous hψ_supp
    have hG_le : ∀ t₁ : ℝ, 0 < t₁ → t₁ < T → G T ≤ G t₁ := by
      intro t₁ ht₁_pos ht₁_lt
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hct₁ := hG_cont t₁ ht₁_pos.le
      have hcT := hG_cont T hT_pos.le
      rw [Metric.continuousWithinAt_iff] at hct₁ hcT
      obtain ⟨h₁, hh₁_pos, hh₁⟩ := hct₁ (ε / 2) (by positivity)
      obtain ⟨h₂, hh₂_pos, hh₂⟩ := hcT (ε / 2) (by positivity)
      let h : ℝ := min (min (h₁ / 2) (h₂ / 2)) (min (t₁ / 2) ((T - t₁) / 2))
      have hh_pos : 0 < h :=
        lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by linarith))
      have hh_lt_h₁ : h < h₁ :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
      have hh_lt_h₂ : h < h₂ :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
      let χ : ℝ → ℝ := fun t ↦ α ((t - t₁) / h) - α ((t - T) / h)
      have hχ_cd : ContDiff ℝ ∞ χ :=
        (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const h)).sub
          (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const h))
      have hχ1_cd : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp)
      have hχ_nn : ∀ t, 0 ≤ χ t := fun t ↦
        sub_nonneg.mpr (hα_mono (div_le_div_of_nonneg_right (by linarith) hh_pos.le))
      have hχ_zero : ∀ t ∉ Set.Icc t₁ (T + h), χ t = 0 := fun t ht ↦ by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with hlt | hgt
        · have h1 : (t - t₁) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le
          have h2 : (t - T) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le
          simp [χ, hα0 _ h1, hα0 _ h2]
        · have h1 : 1 ≤ (t - t₁) / h := (one_le_div hh_pos).mpr (by linarith)
          have h2 : 1 ≤ (t - T) / h := (one_le_div hh_pos).mpr (by linarith)
          simp [χ, hα1 _ h1, hα1 _ h2]
      have hχ_deriv : ∀ t, deriv χ t =
          h⁻¹ * deriv α ((t - t₁) / h) - h⁻¹ * deriv α ((t - T) / h) := fun t ↦ by
        have hd1 : HasDerivAt (fun s ↦ α ((s - t₁) / h)) (h⁻¹ * deriv α ((t - t₁) / h)) t := by
          simpa only [Function.comp_def, id_eq, one_div, mul_comm] using
            (hα1_cd.differentiable one_ne_zero ((t - t₁) / h)).hasDerivAt.comp t
              (((hasDerivAt_id t).sub_const t₁).div_const h)
        have hd2 : HasDerivAt (fun s ↦ α ((s - T) / h)) (h⁻¹ * deriv α ((t - T) / h)) t := by
          simpa only [Function.comp_def, id_eq, one_div, mul_comm] using
            (hα1_cd.differentiable one_ne_zero ((t - T) / h)).hasDerivAt.comp t
              (((hasDerivAt_id t).sub_const T).div_const h)
        exact (hd1.sub hd2).deriv
      let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ χ p.1 * ψ p
      let D : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
      let Kφ : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
        Set.Icc t₁ (T + h) ×ˢ Metric.closedBall 0 (max R_supp 0)
      have hKφ_comp : IsCompact Kφ :=
        isCompact_Icc.prod (ProperSpace.isCompact_closedBall _ _)
      have hφ_supp : tsupport φ ⊆ Kφ :=
        closure_minimal (fun p hp ↦ by
          refine ⟨Classical.byContradiction fun hnt ↦
            Function.mem_support.mp hp (by simp [φ, hχ_zero p.1 hnt]), ?_⟩
          have ht_pos : 0 ≤ p.1 := by
            have hmem : p.1 ∈ Set.Icc t₁ (T + h) :=
              Classical.byContradiction fun hnt ↦
                Function.mem_support.mp hp (by simp [φ, hχ_zero p.1 hnt])
            linarith [hmem.1]
          refine Classical.byContradiction fun hnx ↦ Function.mem_support.mp hp ?_
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnx
          simp [φ, hψ_supp p.1 ht_pos p.2 (by linarith [le_max_left R_supp 0])]) hKφ_comp.isClosed
      have hφ_test : IsNonnegSmoothCompactTestOn D φ :=
        ⟨⟨(hχ_cd.comp contDiff_fst).mul hψ_cd,
          HasCompactSupport.of_support_subset_isCompact hKφ_comp
            (subset_tsupport φ |>.trans hφ_supp),
          fun p hp ↦ ⟨Set.mem_Ioi.mpr (lt_of_lt_of_le ht₁_pos (hφ_supp hp).1.1), trivial⟩⟩,
          fun p ↦ mul_nonneg (hχ_nn p.1) (hψ_nn p)⟩
      have hdoub := kruzkov_doubling_pos_ineq hF hu.satisfiesKruzkovEntropyOn
        hv.satisfiesKruzkovEntropyOn hB hub hvb hφ_test
      have hdt_φ : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
          deriv (fun t ↦ φ (t, p.2)) p.1 =
            deriv χ p.1 * ψ p + χ p.1 * deriv (fun t ↦ ψ (t, p.2)) p.1 := fun p ↦ by
        have hd1 : HasDerivAt χ (deriv χ p.1) p.1 :=
          (hχ1_cd.differentiable one_ne_zero p.1).hasDerivAt
        have hd2 : HasDerivAt (fun t ↦ ψ (t, p.2)) (deriv (fun t ↦ ψ (t, p.2)) p.1) p.1 :=
          ((hψ1_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable
            one_ne_zero p.1).hasDerivAt
        exact (hd1.mul hd2).deriv
      have hdx_φ : ∀ (p : ℝ × EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)),
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 w =
            χ p.1 * fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 w := fun p w ↦ by
        have hf : HasFDerivAt (fun x ↦ ψ (p.1, x)) (fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2) p.2 :=
          ((hψ1_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
            one_ne_zero p.2).hasFDerivAt
        have heq := DFunLike.congr_fun (hf.const_mul (χ p.1)).fderiv w
        simpa [φ, smul_apply, smul_eq_mul] using heq
      have hle_ae : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            max (u p.1 p.2 - v p.1 p.2) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)))
          ≤ᵐ[volume.restrict D] fun p ↦
            deriv χ p.1 * (max (u p.1 p.2 - v p.1 p.2) 0 * ψ p) := by
        filter_upwards [hcone_nonpos] with p hp
        rw [hdt_φ p, hdx_φ p]
        have hrew : max (u p.1 p.2 - v p.1 p.2) 0 *
              (deriv χ p.1 * ψ p + χ p.1 * deriv (fun t ↦ ψ (t, p.2)) p.1) +
            χ p.1 * fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)) =
            deriv χ p.1 * (max (u p.1 p.2 - v p.1 p.2) 0 * ψ p) +
              χ p.1 * (max (u p.1 p.2 - v p.1 p.2) 0 * deriv (fun t ↦ ψ (t, p.2)) p.1 +
                fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2))) := by
          ring
        rw [hrew]; nlinarith [hχ_nn p.1]
      have hKφ_fin : volume Kφ ≠ (∞ : ℝ≥0∞) := hKφ_comp.measure_lt_top.ne
      have hχd_cs : HasCompactSupport (deriv χ) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t₁) (b := T + h))
          fun t ht ↦ Classical.byContradiction fun hnt ↦ Function.mem_support.mp ht (by
            have hnot : t ∉ tsupport χ := fun hm ↦
              hnt (closure_minimal (fun s hs ↦ Classical.byContradiction fun hns ↦
                Function.mem_support.mp hs (hχ_zero s hns)) isClosed_Icc hm)
            exact deriv_eq_zero_of_notMem_tsupport hnot)
      obtain ⟨Cχd, hCχd⟩ := hχd_cs.exists_bound_of_continuous (hχ1_cd.continuous_deriv le_rfl)
      have hdom_rhs : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv χ p.1 * (max (u p.1 p.2 - v p.1 p.2) 0 * ψ p)) D volume := by
        have hm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            deriv χ p.1 * (max (u p.1 p.2 - v p.1 p.2) 0 * ψ p)) (volume.restrict D) :=
          ((hχ1_cd.continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable.mul
            ((((hu.memLp_top.aestronglyMeasurable.sub
              hv.memLp_top.aestronglyMeasurable).sup aestronglyMeasurable_const).mul
              hψ_cd.continuous.aestronglyMeasurable))
        have hdom_rhs_nn : 0 ≤ max Cχd 0 * (2 * B) :=
          mul_nonneg (le_max_right _ _) (by linarith)
        refine Integrable.mono (((integrableOn_const (C := max Cχd 0 * (2 * B))
            hKφ_fin).integrable_indicator hKφ_comp.measurableSet).integrableOn) hm ?_
        filter_upwards [hub, hvb] with p hp hq
        by_cases hmem : p ∈ Kφ
        · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hdom_rhs_nn, norm_mul, norm_mul,
            Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (hψ_nn p)]
          have h1 : ‖deriv χ p.1‖ ≤ max Cχd 0 := (hCχd p.1).trans (le_max_left _ _)
          have h2 : max (u p.1 p.2 - v p.1 p.2) 0 * ψ p ≤ 2 * B :=
            (mul_le_of_le_one_right (le_max_right _ _) (hψ_le1 p)).trans
              (max_le (by linarith [(abs_le.mp hp).2, (abs_le.mp hq).1]) (by linarith))
          exact mul_le_mul h1 h2 (mul_nonneg (le_max_right _ _) (hψ_nn p)) (le_max_right _ _)
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          have hzero : deriv χ p.1 = 0 ∨ ψ p = 0 := by
            by_cases ht : p.1 ∈ Set.Icc t₁ (T + h)
            · right
              have hnx : p.2 ∉ Metric.closedBall 0 (max R_supp 0) := fun hx ↦ hmem ⟨ht, hx⟩
              rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnx
              exact hψ_supp p.1 (by linarith [ht.1]) p.2 (by linarith [le_max_left R_supp 0])
            · left
              exact deriv_eq_zero_of_notMem_tsupport fun hm ↦ ht
                (closure_minimal (fun s hs ↦ Classical.byContradiction fun hns ↦
                  Function.mem_support.mp hs (hχ_zero s hns)) isClosed_Icc hm)
          rcases hzero with h0 | h0 <;> simp [h0]
      have hdom_lhs : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            max (u p.1 p.2 - v p.1 p.2) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)))
          D volume := by
        have hφ1 : ContDiff ℝ 1 φ := hφ_test.isSmoothCompactTestOn.contDiff.of_le (by simp)
        have hdt_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            deriv (fun t ↦ φ (t, p.2)) p.1) := by
          have : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun t ↦ φ (t, p.2)) p.1) =
              fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv hφ1)
          rw [this]; fun_prop
        have hdx_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
          (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
            (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
            |>.continuous.comp (hφ1.continuous_fderiv one_ne_zero)
        have hdx_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 =
              (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
          fun p ↦ by
            have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (p.1, x))
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) p.2 :=
              hasFDerivAt_prodMk_right p.1 p.2
            exact ((hφ1.differentiable one_ne_zero p).hasFDerivAt.comp p.2 h1).fderiv
        obtain ⟨Cdt, hCdt⟩ := hKφ_comp.exists_bound_of_continuousOn hdt_c.continuousOn
        obtain ⟨Cdx, hCdx⟩ := hKφ_comp.exists_bound_of_continuousOn hdx_c.continuousOn
        obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
          hF.continuous.continuousOn
        have hu_m := hu.memLp_top.aestronglyMeasurable
        have hv_m := hv.memLp_top.aestronglyMeasurable
        have hpos_m : AEStronglyMeasurable
            (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2))
            (volume.restrict D) :=
          ((hF.continuous.comp (continuous_fst.max continuous_snd)).sub
            (hF.continuous.comp continuous_snd)).comp_aestronglyMeasurable (hu_m.prodMk hv_m)
        have hm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            max (u p.1 p.2 - v p.1 p.2) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)))
            (volume.restrict D) := by
          simp_rw [hdx_eq]
          exact (((hu_m.sub hv_m).sup aestronglyMeasurable_const).mul
            hdt_c.aestronglyMeasurable).add
            ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
              (hdx_c.aestronglyMeasurable.prodMk hpos_m))
        have hdom_lhs_nn : 0 ≤ 2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0 :=
          add_nonneg (mul_nonneg (by linarith) (le_max_right _ _))
            (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (le_max_right _ _))
        refine Integrable.mono (((integrableOn_const
            (C := 2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0) hKφ_fin).integrable_indicator
            hKφ_comp.measurableSet).integrableOn) hm ?_
        filter_upwards [hub, hvb] with p hp hq
        by_cases hmem : p ∈ Kφ
        · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hdom_lhs_nn]
          have h1 : ‖max (u p.1 p.2 - v p.1 p.2) 0 * deriv (fun t ↦ φ (t, p.2)) p.1‖ ≤
              2 * B * max Cdt 0 := by
            rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
            exact mul_le_mul (max_le (by linarith [(abs_le.mp hp).2, (abs_le.mp hq).1])
              (by linarith)) ((hCdt p hmem).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
          have hmax : |max (u p.1 p.2) (v p.1 p.2)| ≤ B := by
            rw [abs_le] at hp hq ⊢; exact ⟨le_max_of_le_left hp.1, max_le hp.2 hq.2⟩
          have hpf : ‖kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)‖ ≤ 2 * max CF 0 := by
            rw [kruzkovPosFlux_apply]
            exact (norm_sub_le _ _).trans ((add_le_add ((hCF _ (abs_le.mp hmax)).trans
              (le_max_left _ _)) ((hCF _ (abs_le.mp hq)).trans (le_max_left _ _))).trans_eq
              (two_mul _).symm)
          have h2 : ‖fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
              (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2))‖ ≤ 2 * max CF 0 * max Cdx 0 := by
            rw [hdx_eq p]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              ((mul_le_mul ((hCdx p hmem).trans (le_max_left _ _)) hpf (norm_nonneg _)
                (le_max_right _ _)).trans_eq (mul_comm _ _))
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          have hnot : p ∉ tsupport φ := fun hm ↦ hmem (hφ_supp hm)
          have hfd0 := fderiv_eq_zero_of_notMem_tsupport hnot
          have hdt0 : deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
            rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
          have hdx0 : fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
              (kruzkovPosFlux F (u p.1 p.2) (v p.1 p.2)) = 0 := by
            rw [hdx_eq p, hfd0]; simp
          simp only [hdt0, hdx0, mul_zero, add_zero, norm_zero, le_rfl]
      have hstep : 0 ≤ ∫ p in D, deriv χ p.1 * (max (u p.1 p.2 - v p.1 p.2) 0 * ψ p) :=
        hdoub.trans (integral_mono_ae hdom_lhs hdom_rhs hle_ae)
      have hfub : ∫ p in D, deriv χ p.1 * (max (u p.1 p.2 - v p.1 p.2) 0 * ψ p) =
          ∫ t in Set.Ioi (0 : ℝ), deriv χ t * G t := by
        have hmeas_prod : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict D =
            (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
          rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
        rw [hmeas_prod, integral_prod _ (hmeas_prod ▸ hdom_rhs)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        exact integral_const_mul (deriv χ t) _
      rw [hfub] at hstep
      have hfub_full : ∫ t in Set.Ioi (0 : ℝ), deriv χ t * G t = ∫ t : ℝ, deriv χ t * G t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          have hnt : t ∉ Set.Icc t₁ (T + h) := fun hm ↦ ht (lt_of_lt_of_le ht₁_pos hm.1)
          have h0 : deriv χ t = 0 := deriv_eq_zero_of_notMem_tsupport fun hm ↦ hnt
            (closure_minimal (fun s hs ↦ Classical.byContradiction fun hns ↦
              Function.mem_support.mp hs (hχ_zero s hns)) isClosed_Icc hm)
          simp [h0]
      rw [hfub_full] at hstep
      let g₁ : ℝ → ℝ := fun t ↦ h⁻¹ * deriv α ((t - t₁) / h)
      let g₂ : ℝ → ℝ := fun t ↦ h⁻¹ * deriv α ((t - T) / h)
      have hg₁_nn : ∀ t, 0 ≤ g₁ t := fun t ↦ mul_nonneg (inv_nonneg.mpr hh_pos.le) (hα_d_nn _)
      have hg₂_nn : ∀ t, 0 ≤ g₂ t := fun t ↦ mul_nonneg (inv_nonneg.mpr hh_pos.le) (hα_d_nn _)
      have hg₁_cs : HasCompactSupport g₁ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t₁) (b := t₁ + h))
          fun t ht ↦ by
            have hmem : (t - t₁) / h ∈ Function.support (deriv α) := fun h0 ↦
              Function.mem_support.mp ht (by simp [g₁, h0])
            have hm := hα_ts (subset_tsupport (deriv α) hmem)
            rw [Set.mem_Ioo, lt_div_iff₀ hh_pos, div_lt_iff₀ hh_pos] at hm
            exact ⟨by linarith, by linarith⟩
      have hg₂_cs : HasCompactSupport g₂ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := T) (b := T + h))
          fun t ht ↦ by
            have hmem : (t - T) / h ∈ Function.support (deriv α) := fun h0 ↦
              Function.mem_support.mp ht (by simp [g₂, h0])
            have hm := hα_ts (subset_tsupport (deriv α) hmem)
            rw [Set.mem_Ioo, lt_div_iff₀ hh_pos, div_lt_iff₀ hh_pos] at hm
            exact ⟨by linarith, by linarith⟩
      have hg₁_cont : Continuous g₁ :=
        continuous_const.mul ((hα1_cd.continuous_deriv le_rfl).comp
          ((continuous_id.sub continuous_const).div_const h))
      have hg₂_cont : Continuous g₂ :=
        continuous_const.mul ((hα1_cd.continuous_deriv le_rfl).comp
          ((continuous_id.sub continuous_const).div_const h))
      have hg₁_int : Integrable g₁ volume := hg₁_cont.integrable_of_hasCompactSupport hg₁_cs
      have hg₂_int : Integrable g₂ volume := hg₂_cont.integrable_of_hasCompactSupport hg₂_cs
      have hg₁_one : ∫ t : ℝ, g₁ t = 1 :=
        integral_scaled_ramp_deriv hα_cd hα0 hα1 hα_ts hh_pos
      have hg₂_one : ∫ t : ℝ, g₂ t = 1 :=
        integral_scaled_ramp_deriv hα_cd hα0 hα1 hα_ts hh_pos
      have hg₁G_int : Integrable (fun t ↦ g₁ t * G t) volume := by
        have hcont_on : ContinuousOn (fun t ↦ g₁ t * G t) (Set.Icc t₁ (t₁ + h)) :=
          hg₁_cont.continuousOn.mul (hG_cont.mono fun t ht ↦ Set.mem_Ici.mpr (by linarith [ht.1]))
        have hio : IntegrableOn (fun t ↦ g₁ t * G t) (Set.Icc t₁ (t₁ + h)) volume :=
          hcont_on.integrableOn_compact isCompact_Icc
        rw [← integrable_indicator_iff measurableSet_Icc] at hio
        refine hio.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Set.Icc t₁ (t₁ + h)
        · simp [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          have h0 : g₁ t = 0 := Classical.byContradiction fun hne ↦ ht (by
            have hmem : (t - t₁) / h ∈ Function.support (deriv α) :=
              fun hz ↦ hne (by simp [g₁, hz])
            have hm := hα_ts (subset_tsupport (deriv α) hmem)
            rw [Set.mem_Ioo, lt_div_iff₀ hh_pos, div_lt_iff₀ hh_pos] at hm
            exact ⟨by linarith, by linarith⟩)
          simp [h0]
      have hg₂G_int : Integrable (fun t ↦ g₂ t * G t) volume := by
        have hcont_on : ContinuousOn (fun t ↦ g₂ t * G t) (Set.Icc T (T + h)) :=
          hg₂_cont.continuousOn.mul (hG_cont.mono fun t ht ↦ Set.mem_Ici.mpr (by linarith [ht.1]))
        have hio : IntegrableOn (fun t ↦ g₂ t * G t) (Set.Icc T (T + h)) volume :=
          hcont_on.integrableOn_compact isCompact_Icc
        rw [← integrable_indicator_iff measurableSet_Icc] at hio
        refine hio.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Set.Icc T (T + h)
        · simp [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          have h0 : g₂ t = 0 := Classical.byContradiction fun hne ↦ ht (by
            have hmem : (t - T) / h ∈ Function.support (deriv α) := fun hz ↦ hne (by simp [g₂, hz])
            have hm := hα_ts (subset_tsupport (deriv α) hmem)
            rw [Set.mem_Ioo, lt_div_iff₀ hh_pos, div_lt_iff₀ hh_pos] at hm
            exact ⟨by linarith, by linarith⟩)
          simp [h0]
      have hsplit : ∫ t : ℝ, deriv χ t * G t =
          (∫ t : ℝ, g₁ t * G t) - ∫ t : ℝ, g₂ t * G t := by
        have hfn : (fun t ↦ deriv χ t * G t) = fun t ↦ g₁ t * G t - g₂ t * G t :=
          funext fun t ↦ by rw [hχ_deriv t]; dsimp only [g₁, g₂]; ring
        rw [hfn, integral_sub hg₁G_int hg₂G_int]
      have hub₁ : ∫ t : ℝ, g₁ t * G t ≤ G t₁ + ε / 2 := by
        have hle : ∀ t : ℝ, g₁ t * G t ≤ g₁ t * (G t₁ + ε / 2) := fun t ↦ by
          by_cases h0 : g₁ t = 0
          · simp [h0]
          · have hmem : (t - t₁) / h ∈ Function.support (deriv α) :=
              fun hz ↦ h0 (by simp [g₁, hz])
            have hm := hα_ts (subset_tsupport (deriv α) hmem)
            rw [Set.mem_Ioo, lt_div_iff₀ hh_pos, div_lt_iff₀ hh_pos] at hm
            have hd := hh₁ (x := t) (Set.mem_Ici.mpr (by linarith)) (by
              rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
            rw [Real.dist_eq] at hd
            exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hd).2]) (hg₁_nn t)
        calc ∫ t : ℝ, g₁ t * G t ≤ ∫ t : ℝ, g₁ t * (G t₁ + ε / 2) :=
              integral_mono hg₁G_int (hg₁_int.mul_const _) hle
          _ = G t₁ + ε / 2 := by rw [integral_mul_const, hg₁_one, one_mul]
      have hlb₂ : G T - ε / 2 ≤ ∫ t : ℝ, g₂ t * G t := by
        have hle : ∀ t : ℝ, g₂ t * (G T - ε / 2) ≤ g₂ t * G t := fun t ↦ by
          by_cases h0 : g₂ t = 0
          · simp [h0]
          · have hmem : (t - T) / h ∈ Function.support (deriv α) :=
              fun hz ↦ h0 (by simp [g₂, hz])
            have hm := hα_ts (subset_tsupport (deriv α) hmem)
            rw [Set.mem_Ioo, lt_div_iff₀ hh_pos, div_lt_iff₀ hh_pos] at hm
            have hd := hh₂ (x := t) (Set.mem_Ici.mpr (by linarith)) (by
              rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
            rw [Real.dist_eq] at hd
            exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hd).1]) (hg₂_nn t)
        calc G T - ε / 2 = ∫ t : ℝ, g₂ t * (G T - ε / 2) := by
              rw [integral_mul_const, hg₂_one, one_mul]
          _ ≤ ∫ t : ℝ, g₂ t * G t := integral_mono (hg₂_int.mul_const _) hg₂G_int hle
      linarith
    have hGT_le_G0 : G T ≤ G 0 := by
      have htend : Filter.Tendsto (fun n : ℕ ↦ G (T / (n + 2 : ℝ))) Filter.atTop (nhds (G 0)) := by
        have hlim : Filter.Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        have harg : Filter.Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) Filter.atTop
            (nhdsWithin (0 : ℝ) (Set.Ici 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
            (Filter.Eventually.of_forall fun n ↦ div_nonneg hT_pos.le (by positivity))
        exact (hG_cont 0 le_rfl).tendsto.comp harg
      exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
        hG_le (T / (n + 2 : ℝ)) (div_pos hT_pos (by positivity))
          (div_lt_self hT_pos (by linarith)))
    have hball_le_GT : ∫ x in Metric.ball x₀ R', max (u T x - v T x) 0 ≤ G T := by
      have hψT_one : ∀ x ∈ Metric.ball x₀ R', ψ (T, x) = 1 := fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hr_le : rε x ≤ R_p := by
          have hsq : ‖x - x₀‖ ^ 2 + δ ^ 2 ≤ (‖x - x₀‖ + δ) ^ 2 := by
            nlinarith [norm_nonneg (x - x₀), hδ_pos]
          have h1 : √(‖x - x₀‖ ^ 2 + δ ^ 2) ≤ ‖x - x₀‖ + δ :=
            (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          dsimp only [rε, R_p]; linarith
        have hle0 : (rε x - (R_p + M * (T - T))) / δ ≤ 0 := by
          rw [sub_self, mul_zero, add_zero]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
        dsimp only [ψ, β]
        rw [hα0 _ hle0, sub_zero]
      have hGT_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          max (u T x - v T x) 0 * ψ (T, x)) volume := by
        let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R_supp 0)
        have hK_comp : IsCompact K := ProperSpace.isCompact_closedBall _ _
        have hi := ((hu.locallyIntegrable hT_pos.le).integrableOn_isCompact hK_comp).sub
          ((hv.locallyIntegrable hT_pos.le).integrableOn_isCompact hK_comp)
        have hi_pos : IntegrableOn (fun x ↦ max (u T x - v T x) 0) K volume :=
          Integrable.sup hi (integrableOn_const (C := (0 : ℝ)) hK_comp.measure_lt_top.ne)
        have hi_ind : Integrable (Set.indicator K (fun x ↦ max (u T x - v T x) 0)) volume :=
          hi_pos.integrable_indicator measurableSet_closedBall
        refine hi_ind.mono (hi_ind.aestronglyMeasurable.mul
          (hψ_cd.continuous.comp
            ((continuous_const (y := T)).prodMk continuous_id)).aestronglyMeasurable
          |>.congr (Filter.Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ K
            · simp [Set.indicator_of_mem hx]
            · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
              simp [hψ_supp T hT_pos.le x (by linarith [le_max_left R_supp 0])]))
          (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _)
            (hψ_nn (T, x))), Real.norm_of_nonneg (le_max_right _ _)]
          exact mul_le_of_le_one_right (le_max_right _ _) (hψ_le1 (T, x))
        · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          simp [hψ_supp T hT_pos.le x (by linarith [le_max_left R_supp 0])]
      calc ∫ x in Metric.ball x₀ R', max (u T x - v T x) 0
          = ∫ x in Metric.ball x₀ R', max (u T x - v T x) 0 * ψ (T, x) :=
            setIntegral_congr_fun measurableSet_ball fun x hx ↦ by rw [hψT_one x hx, mul_one]
        _ ≤ ∫ x : EuclideanSpace ℝ (Fin d), max (u T x - v T x) 0 * ψ (T, x) :=
            setIntegral_le_integral hGT_int
              (Filter.Eventually.of_forall fun x ↦ mul_nonneg (le_max_right _ _) (hψ_nn (T, x)))
    have hG0_le_ball : G 0 ≤ ∫ x in Metric.ball x₀ (R + M * T), max (u₀ x - v₀ x) 0 := by
      have hψ0_out : ∀ x ∉ Metric.ball x₀ (R + M * T), max (u 0 x - v 0 x) 0 * ψ (0, x) = 0 :=
        fun x hx ↦ by
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
          have hr : ‖x - x₀‖ ≤ rε x := by
            rw [← Real.sqrt_sq (norm_nonneg (x - x₀))]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
          have hge1 : 1 ≤ (rε x - (R_p + M * (T - 0))) / δ := by
            rw [sub_zero, one_le_div hδ_pos]; dsimp only [R_p, δ] at *; linarith
          dsimp only [ψ, β]
          rw [hα1 _ hge1, sub_self, mul_zero]
      have hi_u0 := (hu.locallyIntegrable le_rfl).integrableOn_isCompact
        (ProperSpace.isCompact_closedBall x₀ (R + M * T))
      have hi_v0 := (hv.locallyIntegrable le_rfl).integrableOn_isCompact
        (ProperSpace.isCompact_closedBall x₀ (R + M * T))
      have hi_pos_cl : IntegrableOn (fun x ↦ max (u 0 x - v 0 x) 0)
          (Metric.closedBall x₀ (R + M * T)) volume :=
        Integrable.sup (hi_u0.sub hi_v0)
          (integrableOn_const (C := (0 : ℝ)) measure_closedBall_lt_top.ne)
      have hi_pos : IntegrableOn (fun x ↦ max (u 0 x - v 0 x) 0)
          (Metric.ball x₀ (R + M * T)) volume :=
        hi_pos_cl.mono_set Metric.ball_subset_closedBall
      have hi_lhs : IntegrableOn (fun x ↦ max (u 0 x - v 0 x) 0 * ψ (0, x))
          (Metric.ball x₀ (R + M * T)) volume :=
        Integrable.mono hi_pos (hi_pos.aestronglyMeasurable.mul
          (hψ_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hψ_nn (0, x))),
              Real.norm_of_nonneg (le_max_right _ _)]
            exact mul_le_of_le_one_right (le_max_right _ _) (hψ_le1 (0, x)))
      dsimp only [G]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hψ0_out]
      calc ∫ x in Metric.ball x₀ (R + M * T), max (u 0 x - v 0 x) 0 * ψ (0, x)
          ≤ ∫ x in Metric.ball x₀ (R + M * T), max (u 0 x - v 0 x) 0 :=
            integral_mono hi_lhs hi_pos fun x ↦
              mul_le_of_le_one_right (le_max_right _ _) (hψ_le1 (0, x))
        _ = ∫ x in Metric.ball x₀ (R + M * T), max (u₀ x - v₀ x) 0 :=
            integral_congr_ae (by
              filter_upwards [ae_restrict_of_ae hu.ae_eq_zero,
                ae_restrict_of_ae hv.ae_eq_zero] with x hx1 hx2
              rw [hx1, hx2])
    linarith
  -- Pass R' ↑ R by Dominated Convergence Theorem
  let Rn : ℕ → ℝ := fun n ↦ R * (n + 1 : ℝ) / (n + 2 : ℝ)
  have hRn_pos : ∀ n, 0 < Rn n := fun n ↦ div_pos (mul_pos hR (by positivity)) (by positivity)
  have hRn_lt : ∀ n, Rn n < R := fun n ↦ by
    dsimp only [Rn]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]; nlinarith
  have hRn_tend : Filter.Tendsto Rn Filter.atTop (nhds R) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / (n + 2 : ℝ)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Rn = fun n : ℕ ↦ R * (1 - 1 / (n + 2 : ℝ)) := funext fun n ↦ by
      dsimp only [Rn]; field_simp; ring
    rw [h2]
    simpa [sub_zero, mul_one] using h1.const_mul R
  have hi_ball_cl : IntegrableOn (fun x ↦ max (u T x - v T x) 0) (Metric.closedBall x₀ R) volume :=
    Integrable.sup (((hu.locallyIntegrable hT_pos.le).integrableOn_isCompact
        (ProperSpace.isCompact_closedBall x₀ R)).sub
      ((hv.locallyIntegrable hT_pos.le).integrableOn_isCompact
        (ProperSpace.isCompact_closedBall x₀ R)))
      (integrableOn_const (C := (0 : ℝ)) measure_closedBall_lt_top.ne)
  have hi_ball : IntegrableOn (fun x ↦ max (u T x - v T x) 0) (Metric.ball x₀ R) volume :=
    hi_ball_cl.mono_set Metric.ball_subset_closedBall
  have hbound_int : Integrable (Set.indicator (Metric.ball x₀ R)
      (fun x ↦ max (u T x - v T x) 0)) volume :=
    hi_ball.integrable_indicator measurableSet_ball
  have htend_int : Filter.Tendsto
      (fun n : ℕ ↦ ∫ x in Metric.ball x₀ (Rn n), max (u T x - v T x) 0)
      Filter.atTop (nhds (∫ x in Metric.ball x₀ R, max (u T x - v T x) 0)) := by
    simp_rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence
      (Set.indicator (Metric.ball x₀ R) (fun x ↦ max (u T x - v T x) 0))
      (fun n ↦ (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
        (hi_ball.aestronglyMeasurable.mono_set (Metric.ball_subset_ball (hRn_lt n).le)))
      hbound_int
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ Metric.ball x₀ (Rn n)
      · have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball (hRn_lt n).le hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxR,
          Real.norm_of_nonneg (le_max_right _ _)]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) x
    · by_cases hx : x ∈ Metric.ball x₀ R
      · have hev : ∀ᶠ n in Filter.atTop, x ∈ Metric.ball x₀ (Rn n) :=
          (hRn_tend.eventually (Ioi_mem_nhds (Metric.mem_ball.mp hx))).mono fun n hn ↦
            Metric.mem_ball.mpr hn
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem hn, Set.indicator_of_mem hx]
      · have hnot : ∀ n, x ∉ Metric.ball x₀ (Rn n) := fun n hn ↦
          hx (Metric.ball_subset_ball (hRn_lt n).le hn)
        simp [Set.indicator_of_notMem hx, hnot]
  exact le_of_tendsto htend_int (Filter.Eventually.of_forall fun n ↦
    hsub_ball (Rn n) (hRn_pos n) (hRn_lt n))

private lemma ae_abs_le_toReal_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f (∞ : ℝ≥0∞) μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f (∞ : ℝ≥0∞) μ).toReal := by
  have hfin : eLpNormEssSup f μ ≠ (∞ : ℝ≥0∞) := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← Real.norm_eq_abs, eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (by rw [ofReal_norm]; exact hx)

private lemma ae_nonpos_of_ball_pos_integral_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrable f volume)
    (h0 : ∀ R : ℝ, 0 < R → ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, max (f x) 0 ≤ 0) :
    ∀ᵐ x ∂volume, f x ≤ 0 := by
  have hball : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)), f x ≤ 0 := fun n ↦ by
    have hi_cl : IntegrableOn (fun x ↦ max (f x) 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)) volume :=
      Integrable.sup (hf.integrableOn_isCompact (ProperSpace.isCompact_closedBall 0 (n + 1 : ℝ)))
        (integrableOn_const (C := (0 : ℝ)) measure_closedBall_lt_top.ne)
    have hi : IntegrableOn (fun x ↦ max (f x) 0)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)) volume :=
      hi_cl.mono_set Metric.ball_subset_closedBall
    have heq0 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ), max (f x) 0 = 0 :=
      le_antisymm (h0 (n + 1 : ℝ) (by positivity)) (integral_nonneg fun _ ↦ le_max_right _ _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      le_max_right _ _) hi).mp heq0
    exact hae0.mono fun x hx ↦ by
      have hmax0 : max (f x) 0 = 0 := hx
      exact (le_max_left (f x) 0).trans_eq hmax0
  have hunion : (⋃ n : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by linarith⟩
  rw [ae_iff]
  have hsub : {x : EuclideanSpace ℝ (Fin d) | ¬ f x ≤ 0} =
      ⋃ n : ℕ, ({x | ¬ f x ≤ 0} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)) := by
    rw [← Set.inter_iUnion, hunion, Set.inter_univ]
  rw [hsub, measure_iUnion_null_iff]
  intro n
  rw [← Measure.restrict_apply' measurableSet_ball]
  exact ae_iff.mp (hball n)

/-- $L^\infty$ maximum principle bootstrap: every Kružkov entropy solution with $u_0 \in L^\infty$
satisfies $|u(t, x)| \le \|u_0\|_{L^\infty}$ a.e. on $(0, \infty) \times \mathbb{R}^d$. -/
private lemma ae_abs_le_eLpNorm_of_entropySolution {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ (∞ : ℝ≥0∞) volume)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsKruzkovEntropySolution F u₀ u) :
    ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      |u p.1 p.2| ≤ (eLpNorm u₀ (∞ : ℝ≥0∞) volume).toReal := by
  let D : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let C₀ : ℝ := (eLpNorm u₀ (∞ : ℝ≥0∞) volume).toReal
  have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
  have hu₀_b : ∀ᵐ x ∂volume, |u₀ x| ≤ C₀ := ae_abs_le_toReal_eLpNorm hu₀
  let B : ℝ := max (eLpNorm (Function.uncurry u) (∞ : ℝ≥0∞) (volume.restrict D)).toReal C₀
  have hB_nn : 0 ≤ B := hC₀_nn.trans (le_max_right _ _)
  have hub : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ B :=
    (ae_abs_le_toReal_eLpNorm hu.memLp_top).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  have hslice : ∀ t ≥ 0, ∀ᵐ x ∂volume, |u t x| ≤ C₀ := fun t ht ↦ by
    have hupper : ∀ᵐ x ∂volume, u t x - C₀ ≤ 0 := by
      refine ae_nonpos_of_ball_pos_integral_eq_zero
        ((hu.locallyIntegrable ht).sub (locallyIntegrable_const C₀)) fun R hR ↦ ?_
      have hc := kruzkov_cone_contraction_of_ae_bound hF hu (isKruzkovEntropySolution_const F C₀)
        hB_nn hub (Filter.Eventually.of_forall fun _ ↦ by
          rw [abs_of_nonneg hC₀_nn]; exact le_max_right _ _) 0 hR ht
      refine hc.trans_eq ?_
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hu₀_b] with x hx
      exact max_eq_right (by linarith [(abs_le.mp hx).2])
    have hlower : ∀ᵐ x ∂volume, -C₀ - u t x ≤ 0 := by
      refine ae_nonpos_of_ball_pos_integral_eq_zero
        ((locallyIntegrable_const (-C₀)).sub (hu.locallyIntegrable ht)) fun R hR ↦ ?_
      have hc := kruzkov_cone_contraction_of_ae_bound hF (isKruzkovEntropySolution_const F (-C₀)) hu
        hB_nn (Filter.Eventually.of_forall fun _ ↦ by
          rw [abs_neg, abs_of_nonneg hC₀_nn]; exact le_max_right _ _) hub 0 hR ht
      refine hc.trans_eq ?_
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hu₀_b] with x hx
      exact max_eq_right (by linarith [(abs_le.mp hx).1])
    filter_upwards [hupper, hlower] with x h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Lift slicewise a.e. bound to space-time product measure using a measurable representative
  let g := hu.memLp_top.aestronglyMeasurable.mk (Function.uncurry u)
  have hg_meas : Measurable g := hu.memLp_top.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgu : Function.uncurry u =ᵐ[volume.restrict D] g :=
    hu.memLp_top.aestronglyMeasurable.ae_eq_mk
  have hprod_eq : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict D =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hgu_slice : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ᵐ x ∂volume, u t x = g (t, x) := by
    rw [hprod_eq] at hgu
    exact Measure.ae_ae_of_ae_prod hgu
  have hg_b : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod volume, |g p| ≤ C₀ := by
    change ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod volume, (abs ∘ g) p ≤ C₀
    rw [Measure.ae_prod_iff_ae_ae
      (measurableSet_le (continuous_abs.measurable.comp hg_meas) measurable_const)]
    filter_upwards [hgu_slice, ae_restrict_mem measurableSet_Ioi] with t htx ht
    filter_upwards [htx, hslice t (Set.mem_Ioi.mp ht).le] with x hx1 hx2
    change |g (t, x)| ≤ C₀
    rwa [← hx1]
  rw [← hprod_eq] at hg_b
  filter_upwards [hgu, hg_b] with p h1 h2
  change |Function.uncurry u p| ≤ C₀
  rwa [h1]

/-- Unconditional Kato cone contraction for two Kružkov entropy solutions with $C^1$ flux $F$ and
$L^\infty$ initial data $u_0, v_0$, at exact characteristic speed
`kruzkovScalarMaxSpeed F u₀ v₀`. -/
theorem kruzkov_kato_cone_contraction_proof {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : MemLp u₀ (∞ : ℝ≥0∞) volume) (hv₀ : MemLp v₀ (∞ : ℝ≥0∞) volume)
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F v₀ v) :
    KruzkovScalarKatoConeContraction F u₀ v₀ u v := by
  let B := max (eLpNorm u₀ (∞ : ℝ≥0∞) volume).toReal (eLpNorm v₀ (∞ : ℝ≥0∞) volume).toReal
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p.1 p.2| ≤ B :=
    (ae_abs_le_eLpNorm_of_entropySolution hF hu₀ hu).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  have hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p.1 p.2| ≤ B :=
    (ae_abs_le_eLpNorm_of_entropySolution hF hv₀ hv).mono fun _ hp ↦ hp.trans (le_max_right _ _)
  intro x₀ R t hR ht
  exact kruzkov_cone_contraction_of_ae_bound hF hu hv hB_nn hub hvb x₀ hR ht

/-- Almost-everywhere uniqueness at every time $t \ge 0$ of Kružkov entropy solutions with $C^1$
flux $F$ and $L^\infty$ initial datum $u_0$. -/
theorem kruzkov_uniqueness_ae_proof {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ (∞ : ℝ≥0∞) volume)
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsKruzkovEntropySolution F u₀ u) (hw : IsKruzkovEntropySolution F u₀ w)
    {t : ℝ} (ht : 0 ≤ t) : w t =ᵐ[volume] u t := by
  have hwu : ∀ᵐ x ∂volume, w t x - u t x ≤ 0 := by
    refine ae_nonpos_of_ball_pos_integral_eq_zero
      ((hw.locallyIntegrable ht).sub (hu.locallyIntegrable ht)) fun R hR ↦ ?_
    have hc := kruzkov_kato_cone_contraction_proof hF hu₀ hu₀ hw hu 0 R t hR ht
    simpa [sub_self] using hc
  have huw : ∀ᵐ x ∂volume, u t x - w t x ≤ 0 := by
    refine ae_nonpos_of_ball_pos_integral_eq_zero
      ((hu.locallyIntegrable ht).sub (hw.locallyIntegrable ht)) fun R hR ↦ ?_
    have hc := kruzkov_kato_cone_contraction_proof hF hu₀ hu₀ hu hw 0 R t hR ht
    simpa [sub_self] using hc
  filter_upwards [hwu, huw] with x h1 h2
  linarith

end KatoConeContraction

end MeasureTheory
