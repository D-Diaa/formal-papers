module

public import PaperLib.Analysis.Complex.BekolleBonami.Basic

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Regularization of Bounded Hyperbolic Oscillation and Converse $B_p$ Factorization

This module establishes two foundational results for continuous Békollé–Bonami weights:

1. **A.e.-to-pointwise BHO regularization**: any `diskArea`-a.e. measurable weight on
   `Metric.ball (0 : ℂ) 1` with `HasAEBddHypOscOnWith (ball 0 1) L w` agrees `diskArea`-a.e.
   with a `Measurable` weight `w₀` satisfying pointwise `HasBddHypOscOnWith (ball 0 1) L w₀`.
2. **Converse factorization and sharp $B_1$ characteristic bounds**: finiteness and
   characterization of `bekolleBonamiB1Char Ω w`, the sharp eigen-inequality
   `bekolleBonamiMaximal Ω w ≤ bekolleBonamiB1Char Ω w * w` a.e., the quantitative estimate
   `bekolleBonamiChar Ω p (w₁ * w₂ ^ (1 - p)) ≤ [w₁]_{B₁,Ω} * [w₂]_{B₁,Ω} ^ (p - 1)`, and
   `isBekolleBonamiBp_of_factorization` for `1 < p`.

## Main declarations

* `Complex.exists_measurable_hasBddHypOscOnWith_ae_eq`
* `Complex.IsBekolleBonamiB1.bekolleBonamiB1Char_lt_top`
* `Complex.bekolleBonamiB1Char_le_iff`
* `Complex.IsBekolleBonamiB1.ae_bekolleBonamiMaximal_le`
* `Complex.bekolleBonamiChar_mul_rpow_one_sub_le`
* `Complex.isBekolleBonamiBp_of_factorization`
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. A.e.-to-pointwise BHO regularization on `ball 0 1` -/

private lemma diskArea_restrict_ball_eq : diskArea.restrict (ball (0 : ℂ) 1) = diskArea := by
  rw [diskArea_def, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]

private lemma diskArea_ae_iff_volume_ball {P : ℂ → Prop} :
    (∀ᵐ z ∂diskArea, P z) ↔ ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), P z := by
  have hpi : (ENNReal.ofReal Real.pi⁻¹ : ℝ≥0∞) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  rw [ae_iff, ae_iff, diskArea_def, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hpi]

private lemma diskArea_ae_ball_mem : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 :=
  diskArea_ae_iff_volume_ball.mpr (ae_restrict_mem isOpen_ball.measurableSet)

private lemma closedBall_subset_ball_zero {c : ℂ} {r : ℝ} (hcr : r < 1 - ‖c‖) :
    closedBall c r ⊆ ball (0 : ℂ) 1 := fun u hu ↦ by
  rw [mem_ball_zero_iff]
  have h1 : ‖u‖ ≤ ‖c‖ + ‖u - c‖ := by simpa using norm_add_le c (u - c)
  have h2 : ‖u - c‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hu
  linarith

private lemma continuousAt_hyperbolicDist_left {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1)
    (hy : y ∈ ball (0 : ℂ) 1) : ContinuousAt (fun u ↦ TauCeti.hyperbolicDist u y) x := by
  rw [Metric.continuousAt_iff]; intro ε hε
  have hxn : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let r : ℝ := (1 - ‖x‖) / 2
  let D : ℝ := Real.sqrt ((1 - ((1 + ‖x‖) / 2) ^ 2) * (1 - ‖x‖ ^ 2))
  have hD : 0 < D := Real.sqrt_pos.mpr
    (mul_pos (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg x]))
  refine ⟨min r (ε * D), lt_min (by positivity) (mul_pos hε hD), fun {u} hu ↦ ?_⟩
  have hux : ‖u - x‖ < r := by simpa [dist_eq_norm] using hu.trans_le (min_le_left _ _)
  have hun_le : ‖u‖ ≤ (1 + ‖x‖) / 2 := by
    have h1 : ‖u‖ ≤ ‖x‖ + ‖u - x‖ := by simpa using norm_add_le x (u - x)
    dsimp [r] at hux; linarith
  have hub : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have htri1 := TauCeti.hyperbolicDist_triangle hub hy hx
  have htri2 := TauCeti.hyperbolicDist_triangle hx hy hub
  rw [TauCeti.hyperbolicDist_comm x u] at htri2
  have habs : |TauCeti.hyperbolicDist u y - TauCeti.hyperbolicDist x y| ≤
      TauCeti.hyperbolicDist u x := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hden : D ≤ Real.sqrt ((1 - ‖u‖ ^ 2) * (1 - ‖x‖ ^ 2)) := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg x]))
  have hle_M := (TauCeti.hyperbolicDist_le_div_sqrt (mem_ball_zero_iff.mp hub) hxn).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) hD hden)
  have huε : ‖u - x‖ < ε * D := by rw [← dist_eq_norm]; exact hu.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  exact habs.trans_lt (hle_M.trans_lt
    ((div_lt_div_of_pos_right huε hD).trans_eq (mul_div_cancel_right₀ _ hD.ne')))

private lemma abs_sub_le_of_tendsto_average {f : ℂ → ℝ} {L : ℝ} {x y : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1)
    (hx_leb : Tendsto (fun r ↦ ⨍ u in closedBall x r, f u ∂volume) (𝓝[>] 0) (𝓝 (f x)))
    (hf_int : ∀ r, 0 < r → r < 1 - ‖x‖ → IntegrableOn f (closedBall x r) volume)
    (hae : ∀ᵐ u ∂volume.restrict (ball (0 : ℂ) 1),
      |f u - f y| ≤ L * (1 + TauCeti.hyperbolicDist u y)) :
    |f x - f y| ≤ L * (1 + TauCeti.hyperbolicDist x y) := by
  have hxn : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hcont : ContinuousAt (fun u ↦ L * (1 + TauCeti.hyperbolicDist u y)) x :=
    ContinuousAt.mul continuousAt_const
      (ContinuousAt.add continuousAt_const (continuousAt_hyperbolicDist_left hx hy))
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  have h_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), |(⨍ u in closedBall x r, f u ∂volume) - f y| ≤
      L * (1 + TauCeti.hyperbolicDist x y) + ε / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ0 (sub_pos.mpr hxn))] with r ⟨hr0, hr_lt⟩
    have hrcb := closedBall_subset_ball_zero (hr_lt.trans_le (min_le_right _ _))
    have hvp : 0 < volume (closedBall x r) := (isOpen_ball.measure_pos volume
      ⟨x, mem_ball_self hr0⟩).trans_le (measure_mono ball_subset_closedBall)
    have hvt : volume (closedBall x r) ≠ ∞ := (isCompact_closedBall x r).measure_lt_top.ne
    have hint := hf_int r hr0 (hr_lt.trans_le (min_le_right _ _))
    have hae_cb : ∀ᵐ u ∂volume.restrict (closedBall x r),
        |f u - f y| ≤ L * (1 + TauCeti.hyperbolicDist x y) + ε / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_mono (Measure.restrict_mono hrcb le_rfl) hae] with u hu _
      have hdist : |L * (1 + TauCeti.hyperbolicDist u y) -
          L * (1 + TauCeti.hyperbolicDist x y)| < ε / 2 := by
        simpa [Real.dist_eq] using
          hδ ((mem_closedBall.mp hu).trans_lt (hr_lt.trans_le (min_le_left _ _)))
      linarith [(abs_sub_lt_iff.mp hdist).1]
    have havg_eq : (⨍ u in closedBall x r, f u ∂volume) - f y =
        ⨍ u in closedBall x r, (f u - f y) ∂volume := by
      nth_rw 1 [← setAverage_const (μ := volume) (s := closedBall x r) hvp.ne' hvt (f y)]
      simp_rw [setAverage_eq']
      rw [integral_sub ((integrable_inv_smul_measure hvp.ne' hvt).2 hint)
        ((integrable_inv_smul_measure hvp.ne' hvt).2 (integrableOn_const hvt))]
    have hle_avg : |⨍ u in closedBall x r, (f u - f y) ∂volume| ≤
        ⨍ u in closedBall x r, |f u - f y| ∂volume := by
      rw [setAverage_eq', setAverage_eq']
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦ f u - f y)
    have havg_le : ⨍ u in closedBall x r, |f u - f y| ∂volume ≤
        L * (1 + TauCeti.hyperbolicDist x y) + ε / 2 := by
      rw [← setAverage_const (μ := volume) (s := closedBall x r) hvp.ne' hvt
        (L * (1 + TauCeti.hyperbolicDist x y) + ε / 2), setAverage_eq', setAverage_eq']
      exact integral_mono_ae
        ((integrable_inv_smul_measure hvp.ne' hvt).2 (hint.sub (integrableOn_const hvt)).abs)
        ((integrable_inv_smul_measure hvp.ne' hvt).2 (integrableOn_const hvt))
        (Measure.ae_smul_measure hae_cb _)
    rw [havg_eq]; exact hle_avg.trans havg_le
  linarith [le_of_tendsto ((hx_leb.sub_const (f y)).abs) h_ev]

/-- **A.e.-to-pointwise BHO regularization on `ball 0 1`**: any `diskArea`-a.e. measurable weight
with `HasAEBddHypOscOnWith (ball 0 1) L w` agrees `diskArea`-a.e. with a `Measurable` weight
`w₀` satisfying pointwise `HasBddHypOscOnWith (ball 0 1) L w₀`. -/
theorem exists_measurable_hasBddHypOscOnWith_ae_eq {L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : HasAEBddHypOscOnWith (ball (0 : ℂ) 1) L w) :
    ∃ w₀ : ℂ → ℝ≥0∞, Measurable w₀ ∧
      HasBddHypOscOnWith (ball (0 : ℂ) 1) L w₀ ∧ w₀ =ᵐ[diskArea] w := by
  obtain ⟨hL0, hw_fin, hw_osc⟩ := hasAEBddHypOscOnWith_iff.mp hw
  rw [diskArea_restrict_ball_eq] at hw_fin hw_osc
  let w' : ℂ → ℝ≥0∞ := hw_meas.mk w; have hw_eq_w' : w =ᵐ[diskArea] w' := hw_meas.ae_eq_mk
  let f : ℂ → ℝ := fun z ↦ Real.log (w' z).toReal
  have hf_meas : Measurable f :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp hw_meas.measurable_mk)
  have hw'_fin : ∀ᵐ z ∂diskArea, 0 < w' z ∧ w' z < ∞ :=
    hw_fin.mp (hw_eq_w'.mono fun z hzw hfz ↦ hzw ▸ hfz)
  have hw'_osc : ∀ᵐ z ∂diskArea, ∀ᵐ ζ ∂diskArea,
      |f z - f ζ| ≤ L * (1 + TauCeti.hyperbolicDist z ζ) := by
    filter_upwards [hw_osc, hw_eq_w'] with z hzd hzw
    filter_upwards [hzd, hw_eq_w'] with ζ hbd hζw; simpa only [f, hzw, hζw] using hbd
  have hball_ne : diskArea (ball (0 : ℂ) 1) ≠ 0 := by
    rw [← carlesonSquare_len_one 0]; exact (diskArea_carlesonSquare_pos zero_lt_one le_rfl).ne'
  obtain ⟨z₀, hz₀b, _, hz₀_osc⟩ :
      ∃ z₀ ∈ ball (0 : ℂ) 1, (0 < w' z₀ ∧ w' z₀ < ∞) ∧
        ∀ᵐ ζ ∂diskArea, |f z₀ - f ζ| ≤ L * (1 + TauCeti.hyperbolicDist z₀ ζ) := by
    by_contra hno
    have hae_false : ∀ᵐ _ ∂diskArea, False := by
      filter_upwards [diskArea_ae_ball_mem, hw'_fin, hw'_osc] with z hzb hf ho
      exact hno ⟨z, hzb, hf, ho⟩
    exact hball_ne (by simpa [diskArea_restrict_ball_eq] using ae_iff.mp hae_false)
  have hz₀_vol := diskArea_ae_iff_volume_ball.mp hz₀_osc
  have hf_int_cb : ∀ {r : ℝ}, 0 < r → ∀ c ∈ ball (0 : ℂ) 1, r < 1 - ‖c‖ →
      IntegrableOn f (closedBall c r) volume := fun {r} _ c hc hr ↦ by
    have hrcb := closedBall_subset_ball_zero hr
    let C₀ : ℝ := |f z₀| + L * (1 + TauCeti.hyperbolicDist z₀ 0 + Real.artanh (‖c‖ + r))
    have hbound : ∀ᵐ u ∂volume.restrict (closedBall c r), ‖f u‖ ≤ C₀ := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_mono (Measure.restrict_mono hrcb le_rfl) hz₀_vol] with u hu hbd
      have hub := hrcb hu; have hun : ‖u‖ < 1 := mem_ball_zero_iff.mp hub
      have huc : ‖u‖ ≤ ‖c‖ + r := by
        have h1 : ‖u‖ ≤ ‖c‖ + ‖u - c‖ := by simpa using norm_add_le c (u - c)
        have h2 : ‖u - c‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hu
        linarith
      have htri := TauCeti.hyperbolicDist_triangle hz₀b hub (mem_ball_self one_pos)
      rw [TauCeti.hyperbolicDist_comm 0 u, TauCeti.hyperbolicDist_zero_right u] at htri
      have hartanh : Real.artanh ‖u‖ ≤ Real.artanh (‖c‖ + r) := by
        rw [Real.artanh_eq_half_log ⟨by linarith [norm_nonneg u], hun.le⟩,
          Real.artanh_eq_half_log ⟨by linarith [norm_nonneg c], by linarith⟩]
        have hdiv_pos : 0 < (1 + ‖u‖) / (1 - ‖u‖) :=
          div_pos (by linarith [norm_nonneg u]) (by linarith)
        have hdiv_le : (1 + ‖u‖) / (1 - ‖u‖) ≤ (1 + (‖c‖ + r)) / (1 - (‖c‖ + r)) :=
          div_le_div₀ (by linarith [norm_nonneg u]) (by linarith) (by linarith) (by linarith)
        linarith [Real.log_le_log hdiv_pos hdiv_le]
      rw [Real.norm_eq_abs]
      have hsub : |f u| - |f z₀| ≤ |f z₀ - f u| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (f u) (f z₀)
      nlinarith [hL0]
    exact (integrableOn_const (C := C₀) (isCompact_closedBall c r).measure_lt_top.ne).mono'
      hf_meas.aestronglyMeasurable hbound
  have hleb : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun r ↦ ⨍ u in closedBall z r, f u ∂volume) (𝓝[>] 0) (𝓝 (f z)) := by
    let R : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hg_tend : ∀ n : ℕ, ∀ᵐ z ∂volume,
        Tendsto (fun r ↦ ⨍ u in closedBall z r,
          ((closedBall (0 : ℂ) (R n)).indicator f) u ∂volume) (𝓝[>] 0)
          (𝓝 (((closedBall (0 : ℂ) (R n)).indicator f) z)) := fun n ↦ by
      have hRn : 0 < R n := by
        dsimp [R]; rw [sub_pos, div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hint_g : Integrable ((closedBall (0 : ℂ) (R n)).indicator f) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (hf_int_cb hRn 0 (mem_ball_self one_pos) (by
            dsimp [R]; simpa using sub_lt_self (1 : ℝ) (by positivity : (0 : ℝ) < 1 / (n + 2))))
      filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average
        hint_g.locallyIntegrable] with z hz
      exact hz.comp (Besicovitch.tendsto_filterAt volume z)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_mono Measure.restrict_le_self (ae_all_iff.mpr hg_tend)] with z hzb hz_all
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hzb))
    have hz_in : ‖z‖ < R n := by
      dsimp [R]; linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)]
    have h_ev : (fun r ↦ ⨍ u in closedBall z r,
          ((closedBall (0 : ℂ) (R n)).indicator f) u ∂volume) =ᶠ[𝓝[>] 0]
        (fun r ↦ ⨍ u in closedBall z r, f u ∂volume) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz_in)] with r ⟨_, hr_lt⟩
      refine setAverage_congr_fun measurableSet_closedBall (ae_of_all _ fun u hu ↦ ?_)
      have hu_cb : u ∈ closedBall (0 : ℂ) (R n) := by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by simpa using norm_add_le z (u - z)
        have h2 : ‖u - z‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hu
        linarith
      rw [Set.indicator_of_mem hu_cb]
    have hfz : ((closedBall (0 : ℂ) (R n)).indicator f) z = f z :=
      Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hz_in.le) f
    exact (hfz ▸ hz_all n).congr' h_ev
  let T : Set ℂ := {z ∈ ball (0 : ℂ) 1 | (0 < w' z ∧ w' z < ∞) ∧
    Tendsto (fun r ↦ ⨍ u in closedBall z r, f u ∂volume) (𝓝[>] 0) (𝓝 (f z))}
  have hT_ae : ∀ᵐ z ∂diskArea, z ∈ T :=
    diskArea_ae_ball_mem.and (hw'_fin.and (diskArea_ae_iff_volume_ball.mpr hleb))
  let N : Set ℂ := toMeasurable diskArea (ball (0 : ℂ) 1 \ T); let S : Set ℂ := ball (0 : ℂ) 1 \ N
  have hS_meas : MeasurableSet S := isOpen_ball.measurableSet.diff (measurableSet_toMeasurable _ _)
  have hS_sub_ball : S ⊆ ball (0 : ℂ) 1 := Set.sdiff_subset
  have hS_sub_T : S ⊆ T := fun z ⟨hzb, hzN⟩ ↦
    by_contra fun hzT ↦ hzN (subset_toMeasurable _ _ ⟨hzb, hzT⟩)
  have hS_ae : ∀ᵐ z ∂diskArea, z ∈ S := by
    have hN0 : diskArea N = 0 := by
      rw [measure_toMeasurable]
      have h0 : ∀ᵐ z ∂diskArea, z ∉ ball (0 : ℂ) 1 \ T := hT_ae.mono fun z hz ⟨_, hno⟩ ↦ hno hz
      rw [ae_iff] at h0; simpa only [not_not, Set.ofPred_mem_eq] using h0
    exact diskArea_ae_ball_mem.and
      (by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hN0)
  have hS_nonempty : S.Nonempty := by
    by_contra hno; rw [Set.not_nonempty_iff_eq_empty.mp hno] at hS_ae
    exact hball_ne (by simpa [diskArea_restrict_ball_eq] using ae_iff.mp hS_ae)
  have hS_osc : ∀ z ∈ S, ∀ ζ ∈ S, |f z - f ζ| ≤ L * (1 + TauCeti.hyperbolicDist z ζ) :=
    fun z hz ζ hζ ↦ by
      have hzT := hS_sub_T hz; have hζT := hS_sub_T hζ
      have hae_u : ∀ᵐ u ∂volume.restrict (ball (0 : ℂ) 1),
          |f u - f ζ| ≤ L * (1 + TauCeti.hyperbolicDist u ζ) := by
        filter_upwards [diskArea_ae_iff_volume_ball.mp diskArea_ae_ball_mem,
          diskArea_ae_iff_volume_ball.mp hw'_osc] with u hub hu_osc
        have hres := abs_sub_le_of_tendsto_average hζT.1 hub hζT.2.2
          (fun r hr0 hr1 ↦ hf_int_cb hr0 ζ hζT.1 hr1)
          ((diskArea_ae_iff_volume_ball.mp hu_osc).mono fun v hv ↦ by
            rwa [abs_sub_comm, TauCeti.hyperbolicDist_comm])
        rwa [abs_sub_comm, TauCeti.hyperbolicDist_comm] at hres
      exact abs_sub_le_of_tendsto_average hzT.1 hζT.1 hzT.2.2
        (fun r hr0 hr1 ↦ hf_int_cb hr0 z hzT.1 hr1) hae_u
  let h : ℂ → ℝ := fun z ↦ sInf ((fun ζ ↦ f ζ + L * (1 + TauCeti.hyperbolicDist z ζ)) '' S)
  obtain ⟨s₀, hs₀⟩ := hS_nonempty
  have hA_ne :
      ∀ z : ℂ, ((fun ζ ↦ f ζ + L * (1 + TauCeti.hyperbolicDist z ζ)) '' S).Nonempty :=
    fun z ↦ ⟨_, ⟨s₀, hs₀, rfl⟩⟩
  have hA_bdd : ∀ z ∈ ball (0 : ℂ) 1,
      BddBelow ((fun ζ ↦ f ζ + L * (1 + TauCeti.hyperbolicDist z ζ)) '' S) := fun z hz ↦ by
    refine ⟨f s₀ - L * (1 + TauCeti.hyperbolicDist z s₀), ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    have htri := TauCeti.hyperbolicDist_triangle (hS_sub_ball hs₀) (hS_sub_ball hζ) hz
    rw [TauCeti.hyperbolicDist_comm s₀ z] at htri
    have h1 := (le_abs_self (f s₀ - f ζ)).trans (hS_osc s₀ hs₀ ζ hζ); nlinarith [hL0]
  have hh_lip : ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
      |h z₁ - h z₂| ≤ L * TauCeti.hyperbolicDist z₁ z₂ := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hstep : ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
        h u ≤ h v + L * TauCeti.hyperbolicDist u v := fun u hu v hv ↦ by
      refine sub_le_iff_le_add.mp (le_csInf (hA_ne v) ?_)
      rintro _ ⟨ζ, hζ, rfl⟩
      have htri := TauCeti.hyperbolicDist_triangle hu (hS_sub_ball hζ) hv
      have hinf := csInf_le (hA_bdd u hu) ⟨ζ, hζ, rfl⟩; nlinarith [hL0]
    have h1 := hstep z₁ hz₁ z₂ hz₂; have h2 := hstep z₂ hz₂ z₁ hz₁
    rw [TauCeti.hyperbolicDist_comm z₂ z₁] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hh_cont : ContinuousOn h (ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    rcases eq_or_lt_of_le hL0 with rfl | hL_pos
    · refine ⟨1, one_pos, fun {u} hu _ ↦ ?_⟩
      have h0 := hh_lip u hu x hx; rw [zero_mul] at h0; rw [Real.dist_eq]
      linarith [abs_nonneg (h u - h x)]
    · obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
        (continuousAt_hyperbolicDist_left hx hx) (ε / L) (div_pos hε hL_pos)
      refine ⟨δ, hδ0, fun {u} hu hdu ↦ ?_⟩
      have hdx : TauCeti.hyperbolicDist u x < ε / L := by
        simpa [TauCeti.hyperbolicDist_self, Real.dist_eq,
          abs_of_nonneg (TauCeti.hyperbolicDist_nonneg u x)] using hδ hdu
      rw [Real.dist_eq]
      exact (hh_lip u hu x hx).trans_lt ((mul_lt_mul_of_pos_left hdx hL_pos).trans_eq
        (mul_div_cancel₀ _ hL_pos.ne'))
  classical
  have hh_meas : Measurable ((ball (0 : ℂ) 1).indicator h) := by
    have hpw : (ball (0 : ℂ) 1).indicator h = (ball (0 : ℂ) 1).piecewise h 0 := by
      ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [Set.piecewise, hz]
    rw [hpw]
    exact ContinuousOn.measurable_piecewise hh_cont continuousOn_const isOpen_ball.measurableSet
  let f₀ : ℂ → ℝ := fun z ↦ if z ∈ S then f z else (ball (0 : ℂ) 1).indicator h z
  let w₀ : ℂ → ℝ≥0∞ :=
    fun z ↦ if z ∈ ball (0 : ℂ) 1 then ENNReal.ofReal (Real.exp (f₀ z)) else 1
  have hw₀_meas : Measurable w₀ := Measurable.ite isOpen_ball.measurableSet
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (Measurable.ite hS_meas hf_meas hh_meas))) measurable_const
  have hw₀_fin : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball (0 : ℂ) 1, 0 < w₀ z ∧ w₀ z < ∞ := fun z hz ↦ by
    simp only [w₀, hz.1, ↓reduceIte]
    exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  have h_mix : ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ ∈ S,
      |h z - f ζ| ≤ L * (1 + TauCeti.hyperbolicDist z ζ) := fun z hz ζ hζ ↦ by
    have h_hi := csInf_le (hA_bdd z hz) ⟨ζ, hζ, rfl⟩
    have h_lo : f ζ - L * (1 + TauCeti.hyperbolicDist z ζ) ≤ h z := by
      refine le_csInf (hA_ne z) ?_
      rintro _ ⟨η, hη, rfl⟩
      have htri := TauCeti.hyperbolicDist_triangle (hS_sub_ball hζ) (hS_sub_ball hη) hz
      rw [TauCeti.hyperbolicDist_comm ζ z] at htri
      have h1 := (le_abs_self (f ζ - f η)).trans (hS_osc ζ hζ η hη); nlinarith [hL0]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hw₀_osc : HasBddHypOscOnWith (ball (0 : ℂ) 1) L w₀ := by
    refine hasBddHypOscOnWith_iff.mpr ⟨hL0, hw₀_fin, fun z hz ζ hζ ↦ ?_⟩
    have hlog : ∀ u ∈ ball (0 : ℂ) 1, Real.log (w₀ u).toReal = f₀ u := fun u hu ↦ by
      simp only [w₀, hu, ↓reduceIte, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    rw [hlog z hz.1, hlog ζ hζ.1]
    by_cases hzS : z ∈ S <;> by_cases hζS : ζ ∈ S
    · simp only [f₀, hzS, hζS, ↓reduceIte]; exact hS_osc z hzS ζ hζS
    · simp only [f₀, hzS, hζS, ↓reduceIte, Set.indicator_of_mem hζ.1]
      rw [abs_sub_comm, TauCeti.hyperbolicDist_comm]; exact h_mix ζ hζ.1 z hzS
    · simp only [f₀, hzS, hζS, ↓reduceIte, Set.indicator_of_mem hz.1]; exact h_mix z hz.1 ζ hζS
    · simp only [f₀, hzS, hζS, ↓reduceIte, Set.indicator_of_mem hz.1, Set.indicator_of_mem hζ.1]
      exact (hh_lip z hz.1 ζ hζ.1).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hL0)
  have hw₀_ae : w₀ =ᵐ[diskArea] w := by
    filter_upwards [hS_ae, hw_eq_w'] with z hzS hzw
    have hzT := hS_sub_T hzS; simp only [w₀, f₀, f, hS_sub_ball hzS, hzS, ↓reduceIte]
    rw [Real.exp_log (ENNReal.toReal_pos hzT.2.1.1.ne' hzT.2.1.2.ne),
      ENNReal.ofReal_toReal hzT.2.1.2.ne, hzw]
  exact ⟨w₀, hw₀_meas, hw₀_osc, hw₀_ae⟩

/-! ### 2. Converse factorization (`w₁ * w₂ ^ (1 - p) ∈ B_p`) -/

/-- Every `IsBekolleBonamiB1 Ω w` weight has finite continuous `B₁` characteristic. -/
theorem IsBekolleBonamiB1.bekolleBonamiB1Char_lt_top {Ω : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hw : IsBekolleBonamiB1 Ω w) : bekolleBonamiB1Char Ω w < ∞ := by
  obtain ⟨_, _, C, hC⟩ := isBekolleBonamiB1_iff.mp hw
  rw [bekolleBonamiB1Char_def]; exact lt_of_le_of_lt (sInf_le hC) ENNReal.coe_lt_top

/-- Equivalence characterizing `bekolleBonamiB1Char Ω w ≤ C`. -/
theorem bekolleBonamiB1Char_le_iff {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} {C : ℝ≥0∞}
    (hw_pos : ∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) :
    bekolleBonamiB1Char Ω w ≤ C ↔
      ∀ᵐ z ∂diskArea.restrict Ω, bekolleBonamiMaximal Ω w z ≤ C * w z := by
  refine ⟨fun hle ↦ ?_, fun hC ↦ by rw [bekolleBonamiB1Char_def]; exact sInf_le hC⟩
  rcases eq_or_ne C ∞ with rfl | hC_top
  · filter_upwards [hw_pos] with z hz; simp [ENNReal.top_mul hz.1.ne']
  have hB_lt := hle.trans_lt hC_top.lt_top; set B := bekolleBonamiB1Char Ω w
  have hex : ∀ j : ℕ, ∃ C' : ℝ≥0∞,
      (∀ᵐ z ∂diskArea.restrict Ω, bekolleBonamiMaximal Ω w z ≤ C' * w z) ∧
        C' < B + ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun j ↦ by
    have hltj :=
      ENNReal.lt_add_right hB_lt.ne (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (j + 1)))
    rwa [show B = bekolleBonamiB1Char Ω w from rfl, bekolleBonamiB1Char_def, sInf_lt_iff] at hltj
  choose C' hC'_ae hC'_lt using hex
  filter_upwards [ae_all_iff.mpr hC'_ae, hw_pos] with z hz hz_pos
  have htend : Tendsto (fun j : ℕ ↦ B + ((j + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 B) := by
    simpa only [add_zero, Function.comp_def] using Tendsto.const_add B
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
  exact (ge_of_tendsto (ENNReal.Tendsto.mul_const htend (.inr hz_pos.2.ne))
    (.of_forall fun j ↦ (hz j).trans (mul_le_mul_left (hC'_lt j).le (w z)))).trans
    (mul_le_mul_left hle (w z))

/-- Sharp continuous `B₁` eigen-inequality: `M_Ω w ≤ [w]_{B₁, Ω} * w` a.e. -/
theorem IsBekolleBonamiB1.ae_bekolleBonamiMaximal_le {Ω : Set ℂ} {w : ℂ → ℝ≥0∞}
    (hw : IsBekolleBonamiB1 Ω w) :
    ∀ᵐ z ∂diskArea.restrict Ω,
      bekolleBonamiMaximal Ω w z ≤ bekolleBonamiB1Char Ω w * w z :=
  (bekolleBonamiB1Char_le_iff (isBekolleBonamiB1_iff.mp hw).1).mp le_rfl

private lemma ennreal_rpow_le_mul_of_le_mul {A B w : ℝ≥0∞} {r : ℝ} (h : A ≤ B * w)
    (hB0 : B ≠ 0) (hB_top : B < ∞) (hw_top : w < ∞) (hr : r ≤ 0) :
    w ^ r ≤ B ^ (-r) * A ^ r := by
  have hle : (B * w) ^ r ≤ A ^ r := by
    rw [← neg_neg r, ENNReal.rpow_neg (B * w) (-r), ENNReal.rpow_neg A (-r)]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h (neg_nonneg.mpr hr))
  rw [ENNReal.mul_rpow_of_ne_top hB_top.ne hw_top.ne] at hle
  calc w ^ r = (B ^ (-r) * B ^ r) * w ^ r := by
        rw [← ENNReal.rpow_add _ _ hB0 hB_top.ne, neg_add_cancel, ENNReal.rpow_zero, one_mul]
    _ = B ^ (-r) * (B ^ r * w ^ r) := by ring
    _ ≤ B ^ (-r) * A ^ r := mul_le_mul_right hle _

private lemma setLIntegral_pos_of_ae_pos' {E : Set ℂ} (hE0 : diskArea E ≠ 0)
    {g : ℂ → ℝ≥0∞} (hg_meas : AEMeasurable g (diskArea.restrict E))
    (hg_pos : ∀ᵐ u ∂diskArea.restrict E, 0 < g u) : 0 < ∫⁻ u in E, g u ∂diskArea := by
  by_contra! hle
  have h0 := (lintegral_eq_zero_iff' hg_meas).mp (nonpos_iff_eq_zero.mp hle)
  have hf : ∀ᵐ _ ∂diskArea.restrict E, False := by
    filter_upwards [hg_pos, h0] with u hu hu0; simp [hu0] at hu
  exact hE0 (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hf)

private lemma carlesonSquare_factorization_avgs {Ω : Set ℂ} {p : ℝ} (hp : 1 < p)
    {w w₁ w₂ : ℂ → ℝ≥0∞} (hw₁ : IsBekolleBonamiB1 Ω w₁)
    (hw₂ : IsBekolleBonamiB1 Ω w₂)
    (hw₁_meas : AEMeasurable w₁ (diskArea.restrict Ω))
    (hw₂_meas : AEMeasurable w₂ (diskArea.restrict Ω))
    (hw : w =ᵐ[diskArea.restrict Ω] fun z ↦ w₁ z * w₂ z ^ (1 - p))
    {a len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1)
    (hE0 : diskArea (carlesonSquare a len ∩ Ω) ≠ 0) :
    let S := carlesonSquare a len; let E := S ∩ Ω
    ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) ≤
      bekolleBonamiB1Char Ω w₂ ^ (p - 1) *
        ((diskArea S)⁻¹ * ∫⁻ z in E, w₂ z ∂diskArea) ^ (1 - p) *
        ((diskArea S)⁻¹ * ∫⁻ z in E, w₁ z ∂diskArea) ∧
      ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
        ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
        bekolleBonamiB1Char Ω w₁ * bekolleBonamiB1Char Ω w₂ ^ (p - 1) := by
  intro S E; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set A₁ : ℝ≥0∞ := (diskArea S)⁻¹ * ∫⁻ u in E, w₁ u ∂diskArea
  set A₂ : ℝ≥0∞ := (diskArea S)⁻¹ * ∫⁻ u in E, w₂ u ∂diskArea
  set B₁ := bekolleBonamiB1Char Ω w₁; set B₂ := bekolleBonamiB1Char Ω w₂
  have hS0 : (diskArea S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top diskArea S)
  have hres : diskArea.restrict E ≤ diskArea.restrict Ω :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hae_E : ∀ᵐ u ∂diskArea.restrict E,
      (0 < w₁ u ∧ w₁ u < ∞) ∧ (0 < w₂ u ∧ w₂ u < ∞) ∧
      A₁ ≤ B₁ * w₁ u ∧ A₂ ≤ B₂ * w₂ u ∧ w u = w₁ u * w₂ u ^ (1 - p) := by
    filter_upwards [ae_mono hres (isBekolleBonamiB1_iff.mp hw₁).1,
      ae_mono hres (isBekolleBonamiB1_iff.mp hw₂).1,
      ae_mono hres hw₁.ae_bekolleBonamiMaximal_le,
      ae_mono hres hw₂.ae_bekolleBonamiMaximal_le, ae_mono hres hw,
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl)
        (ae_restrict_mem measurableSet_carlesonSquare)] with u h1 h2 hM1 hM2 huw huS
    have hle_max : ∀ g : ℂ → ℝ≥0∞,
        (diskArea S)⁻¹ * ∫⁻ x in E, g x ∂diskArea ≤
          bekolleBonamiMaximal Ω g u := fun g ↦ by
      rw [bekolleBonamiMaximal_def]
      exact le_iSup₂_of_le a len (le_iSup₂_of_le hlen0 hlen1 (le_iSup_of_le huS le_rfl))
    exact ⟨h1, h2, (hle_max w₁).trans hM1, (hle_max w₂).trans hM2, huw⟩
  have hA₁_pos := ENNReal.mul_pos hS0 (setLIntegral_pos_of_ae_pos' hE0
    (hw₁_meas.mono_measure hres) (hae_E.mono fun _ h ↦ h.1.1)).ne'
  have hA₂_pos := ENNReal.mul_pos hS0 (setLIntegral_pos_of_ae_pos' hE0
    (hw₂_meas.mono_measure hres) (hae_E.mono fun _ h ↦ h.2.1.1)).ne'
  have : NeBot (ae (diskArea.restrict E)) :=
    ae_neBot.mpr (by simpa [Measure.restrict_apply_univ] using hE0)
  obtain ⟨u₀, hu₀⟩ := hae_E.exists
  have hB₁_lt := hw₁.bekolleBonamiB1Char_lt_top
  have hB₂_lt := hw₂.bekolleBonamiB1Char_lt_top
  have hB₁_ne0 : B₁ ≠ 0 := fun hB₁ ↦ by
    rw [hB₁, zero_mul] at hu₀; exact hA₁_pos.not_ge hu₀.2.2.1
  have hB₂_ne0 : B₂ ≠ 0 := fun hB₂ ↦ by
    rw [hB₂, zero_mul] at hu₀; exact hA₂_pos.not_ge hu₀.2.2.2.1
  have hA₁_lt : A₁ < ∞ := hu₀.2.2.1.trans_lt (ENNReal.mul_lt_top hB₁_lt hu₀.1.2)
  have hA₂_lt : A₂ < ∞ := hu₀.2.2.2.1.trans_lt (ENNReal.mul_lt_top hB₂_lt hu₀.2.1.2)
  have hW_avg : (diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea ≤
      B₂ ^ (p - 1) * A₂ ^ (1 - p) * A₁ := by
    have hae_w : ∀ᵐ z ∂diskArea.restrict E,
        w z ≤ (B₂ ^ (p - 1) * A₂ ^ (1 - p)) * w₁ z := by
      filter_upwards [hae_E] with z hz
      have hpow := (ennreal_rpow_le_mul_of_le_mul hz.2.2.2.1 hB₂_ne0 hB₂_lt hz.2.1.2
        (by linarith : 1 - p ≤ 0)).trans_eq (by rw [neg_sub])
      rw [hz.2.2.2.2, mul_comm (B₂ ^ (p - 1) * A₂ ^ (1 - p))]; exact mul_le_mul_right hpow _
    exact (mul_le_mul_right (lintegral_mono_ae hae_w) _).trans_eq (by
      rw [lintegral_const_mul'' _ (hw₁_meas.mono_measure hres)]; ring)
  refine ⟨hW_avg, ?_⟩
  have hσ_avg :
      ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
        B₁ * A₁⁻¹ * A₂ ^ (p - 1) := by
    have hae_σ : ∀ᵐ ζ ∂diskArea.restrict E,
        w ζ ^ (-1 / (p - 1)) ≤ (B₁ ^ (1 / (p - 1)) * A₁ ^ (-1 / (p - 1))) * w₂ ζ := by
      filter_upwards [hae_E] with ζ hζ
      have hσ_eq : w ζ ^ (-1 / (p - 1)) = w₁ ζ ^ (-1 / (p - 1)) * w₂ ζ := by
        rw [hζ.2.2.2.2, ENNReal.mul_rpow_of_ne_zero hζ.1.1.ne'
            (ENNReal.rpow_pos hζ.2.1.1 hζ.2.1.2.ne).ne', ← ENNReal.rpow_mul,
          show (1 - p) * (-1 / (p - 1)) = 1 by field_simp; ring, ENNReal.rpow_one]
      have hpow₁ := (ennreal_rpow_le_mul_of_le_mul hζ.2.2.1 hB₁_ne0 hB₁_lt hζ.1.2
        (r := -1 / (p - 1)) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp1.le)).trans_eq
        (by rw [show -(-1 / (p - 1)) = 1 / (p - 1) by ring])
      rw [hσ_eq]; exact mul_le_mul_left hpow₁ _
    have hpow_le : (diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea ≤
        B₁ ^ (1 / (p - 1)) * A₁ ^ (-1 / (p - 1)) * A₂ :=
      (mul_le_mul_right (lintegral_mono_ae hae_σ) _).trans_eq (by
        rw [lintegral_const_mul'' _ (hw₂_meas.mono_measure hres)]; ring)
    exact (ENNReal.rpow_le_rpow hpow_le hp1.le).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne',
        show (-1 / (p - 1)) * (p - 1) = -1 by field_simp, ENNReal.rpow_one,
        ENNReal.rpow_neg_one])
  calc ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
          ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
      ≤ (B₂ ^ (p - 1) * A₂ ^ (1 - p) * A₁) * (B₁ * A₁⁻¹ * A₂ ^ (p - 1)) :=
        mul_le_mul' hW_avg hσ_avg
    _ = B₁ * B₂ ^ (p - 1) := by
        rw [show (B₂ ^ (p - 1) * A₂ ^ (1 - p) * A₁) * (B₁ * A₁⁻¹ * A₂ ^ (p - 1)) =
              (B₁ * B₂ ^ (p - 1)) * ((A₁ * A₁⁻¹) * (A₂ ^ (1 - p) * A₂ ^ (p - 1))) by ring,
          ENNReal.mul_inv_cancel hA₁_pos.ne' hA₁_lt.ne,
          ← ENNReal.rpow_add _ _ hA₂_pos.ne' hA₂_lt.ne,
          show (1 - p) + (p - 1) = 0 by ring, ENNReal.rpow_zero, mul_one, mul_one]

/-- Quantitative continuous $B_p$ characteristic estimate for a $B_1$-factorization
`w = w₁ * w₂ ^ (1 - p)` on an arbitrary subset `Ω ⊆ ℂ`. -/
theorem bekolleBonamiChar_mul_rpow_one_sub_le {Ω : Set ℂ} {p : ℝ} (hp : 1 < p)
    {w w₁ w₂ : ℂ → ℝ≥0∞} (hw₁ : IsBekolleBonamiB1 Ω w₁)
    (hw₂ : IsBekolleBonamiB1 Ω w₂)
    (hw₁_meas : AEMeasurable w₁ (diskArea.restrict Ω))
    (hw₂_meas : AEMeasurable w₂ (diskArea.restrict Ω))
    (hw : w =ᵐ[diskArea.restrict Ω] fun z ↦ w₁ z * w₂ z ^ (1 - p)) :
    bekolleBonamiChar Ω p w ≤
      bekolleBonamiB1Char Ω w₁ * bekolleBonamiB1Char Ω w₂ ^ (p - 1) := by
  rw [bekolleBonamiChar_def]
  refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ ?_
  rcases eq_or_ne (diskArea (carlesonSquare a len ∩ Ω)) 0 with hE0 | hE0
  · rw [Measure.restrict_eq_zero.mpr hE0]; simp
  · exact (carlesonSquare_factorization_avgs hp hw₁ hw₂
      hw₁_meas hw₂_meas hw hlen0 hlen1 hE0).2

/-- Converse factorization: for `1 < p`, if `w₁, w₂ ∈ IsBekolleBonamiB1 Ω` are
`(diskArea.restrict Ω)`-a.e. measurable and `w = w₁ * w₂ ^ (1 - p)` a.e. on `Ω`, then
`w ∈ IsBekolleBonamiBp Ω p`. -/
theorem isBekolleBonamiBp_of_factorization {Ω : Set ℂ} {p : ℝ} (hp : 1 < p)
    {w w₁ w₂ : ℂ → ℝ≥0∞} (hw₁ : IsBekolleBonamiB1 Ω w₁)
    (hw₂ : IsBekolleBonamiB1 Ω w₂)
    (hw₁_meas : AEMeasurable w₁ (diskArea.restrict Ω))
    (hw₂_meas : AEMeasurable w₂ (diskArea.restrict Ω))
    (hw : w =ᵐ[diskArea.restrict Ω] fun z ↦ w₁ z * w₂ z ^ (1 - p)) :
    IsBekolleBonamiBp Ω p w := by
  refine ⟨hp, ?_, ?_, ?_⟩
  · filter_upwards [(isBekolleBonamiB1_iff.mp hw₁).1,
      (isBekolleBonamiB1_iff.mp hw₂).1, hw] with z h1 h2 hzw
    rw [hzw]
    exact ⟨ENNReal.mul_pos h1.1.ne' (ENNReal.rpow_pos h2.1 h2.2.ne).ne',
      ENNReal.mul_lt_top h1.2 (ENNReal.rpow_ne_top_of_ne_zero h2.1.ne' h2.2.ne).lt_top⟩
  · have hres_eq : diskArea.restrict (carlesonSquare 0 1 ∩ Ω) = diskArea.restrict Ω := by
      rw [carlesonSquare_len_one, ← Measure.restrict_restrict isOpen_ball.measurableSet,
        Measure.restrict_eq_self_of_ae_mem (ae_mono Measure.restrict_le_self diskArea_ae_ball_mem)]
    rcases eq_or_ne (diskArea (carlesonSquare 0 1 ∩ Ω)) 0 with hE0 | hE0
    · rw [← hres_eq, Measure.restrict_eq_zero.mpr hE0]; simp
    · have havg := (carlesonSquare_factorization_avgs hp hw₁ hw₂ hw₁_meas hw₂_meas hw
        zero_lt_one le_rfl hE0).1
      have harea1 : diskArea (carlesonSquare 0 1) = 1 := by
        rw [diskArea_carlesonSquare zero_le_one le_rfl]; norm_num
      rw [harea1, inv_one, one_mul, one_mul, one_mul, hres_eq] at havg
      have hpos₂ := setLIntegral_pos_of_ae_pos' hE0
        (hw₂_meas.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
          ((isBekolleBonamiB1_iff.mp hw₂).1.mono fun _ h ↦ h.1))
      rw [hres_eq] at hpos₂
      exact havg.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hp).le hw₂.bekolleBonamiB1Char_lt_top.ne)
        (ENNReal.rpow_ne_top_of_ne_zero hpos₂.ne'
          (isBekolleBonamiB1_iff.mp hw₂).2.1.ne).lt_top) (isBekolleBonamiB1_iff.mp hw₁).2.1)
  · exact (bekolleBonamiChar_mul_rpow_one_sub_le hp hw₁ hw₂ hw₁_meas hw₂_meas hw).trans_lt
      (ENNReal.mul_lt_top hw₁.bekolleBonamiB1Char_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hp).le hw₂.bekolleBonamiB1Char_lt_top.ne))

end Complex
