module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Temporal Window Cutoffs on Bounded Time Intervals

Constructs smooth bump functions `slabWindow c t ε` supported in `(c, t)` and proves
integration-by-parts boundary convergence as `ε → 0⁺` for continuous functions on `[c, t]`.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

/-- Smooth temporal window supported strictly inside `(c, t)`, rising from `0` on `(-∞, c + ε]`
to `1` on `[c + 2ε, t - 2ε]` and falling to `0` on `[t - ε, ∞)`. -/
def slabWindow (c t ε s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (c + ε)) / ε) * Real.smoothTransition (((t - ε) - s) / ε)

lemma contDiff_slabWindow (c t ε : ℝ) : ContDiff ℝ ∞ (slabWindow c t ε) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))

lemma slabWindow_nonneg (c t ε s : ℝ) : 0 ≤ slabWindow c t ε s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma slabWindow_le_one (c t ε s : ℝ) : slabWindow c t ε s ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma slabWindow_eq_zero_left {c t ε s : ℝ} (hε : 0 < ε) (hs : s ≤ c + ε) :
    slabWindow c t ε s = 0 := by
  rw [slabWindow, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]

lemma slabWindow_eq_zero_right {c t ε s : ℝ} (hε : 0 < ε) (hs : t - ε ≤ s) :
    slabWindow c t ε s = 0 := by
  have h : Real.smoothTransition (((t - ε) - s) / ε) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  rw [slabWindow, h, mul_zero]

lemma slabWindow_eq_one_mid {c t ε s : ℝ} (hε : 0 < ε) (h1 : c + 2 * ε ≤ s)
    (h2 : s ≤ t - 2 * ε) : slabWindow c t ε s = 1 := by
  rw [slabWindow, Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith)), one_mul]

lemma tsupport_slabWindow_subset {c t ε : ℝ} (hε : 0 < ε) :
    tsupport (slabWindow c t ε) ⊆ Ioo c t := by
  have h1 : tsupport (slabWindow c t ε) ⊆ Icc (c + ε) (t - ε) :=
    closure_minimal (fun x hx ↦ by
      by_contra hnx
      rw [mem_Icc, not_and_or, not_le, not_le] at hnx
      rcases hnx with hx1 | hx2
      · exact hx (slabWindow_eq_zero_left hε hx1.le)
      · exact hx (slabWindow_eq_zero_right hε hx2.le)) isClosed_Icc
  exact h1.trans fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma hasCompactSupport_slabWindow {c t ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (slabWindow c t ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c) (b := t))
    ((subset_tsupport (slabWindow c t ε)).trans
      ((tsupport_slabWindow_subset hε).trans Ioo_subset_Icc_self))

lemma tendsto_slabWindow_Ioo {c t s : ℝ} (hs : s ∈ Ioo c t) :
    Tendsto (fun ε : ℝ ↦ slabWindow c t ε s) (𝓝[>] 0) (𝓝 1) := by
  let δ := min ((s - c) / 3) ((t - s) / 3)
  have hδ : 0 < δ := lt_min (by linarith [hs.1]) (by linarith [hs.2])
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε_pos hε_lt
  have hε : 0 < ε := hε_pos
  have hε_lt' : ε < δ := hε_lt
  have hε1 : ε < (s - c) / 3 := hε_lt'.trans_le (min_le_left _ _)
  have hε2 : ε < (t - s) / 3 := hε_lt'.trans_le (min_le_right _ _)
  exact (slabWindow_eq_one_mid hε (by linarith) (by linarith)).symm

private lemma deriv_slabWindow_left {c t ε s : ℝ} (hε : 0 < ε) (hε4 : ε < (t - c) / 4)
    (hs : s < (c + t) / 2) :
    0 ≤ deriv (slabWindow c t ε) s ∧
      (s ≤ c + ε → deriv (slabWindow c t ε) s = 0) ∧
      (c + 2 * ε ≤ s → deriv (slabWindow c t ε) s = 0) := by
  have heq : slabWindow c t ε =ᶠ[𝓝 s]
      fun s' ↦ Real.smoothTransition ((s' - (c + ε)) / ε) := by
    filter_upwards [Iio_mem_nhds hs] with s' hs'
    have h1 : 1 ≤ ((t - ε) - s') / ε := (one_le_div hε).2 (by linarith [mem_Iio.mp hs'])
    simp [slabWindow, Real.smoothTransition.one_of_one_le h1]
  rw [heq.deriv_eq]
  refine ⟨?_, fun hsl ↦ ?_, fun hsr ↦ ?_⟩
  · have hmono : Monotone (fun s' ↦ Real.smoothTransition ((s' - (c + ε)) / ε)) :=
      fun a b hab ↦
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)
    exact hmono.deriv_nonneg
  · by_cases hsl' : s < c + ε
    · have hz : (fun s' ↦ Real.smoothTransition ((s' - (c + ε)) / ε)) =ᶠ[𝓝 s]
          fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hsl'] with s' hs'
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iio.mp hs']) hε.le)
      simp [hz.deriv_eq]
    · have heq_c : s = c + ε := le_antisymm hsl (not_lt.mp hsl')
      subst heq_c
      have hz_l : ∀ s' ∈ Iic (c + ε),
          Real.smoothTransition ((s' - (c + ε)) / ε) = 0 := fun s' hs' ↦
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iic.mp hs']) hε.le)
      have hdiff : DifferentiableAt ℝ (fun s' ↦ Real.smoothTransition ((s' - (c + ε)) / ε))
          (c + ε) :=
        ((Real.smoothTransition.contDiff (n := 1)).comp
          ((contDiff_id.sub contDiff_const).div_const ε)).differentiable one_ne_zero _
      have hdw : HasDerivWithinAt (fun s' ↦ Real.smoothTransition ((s' - (c + ε)) / ε))
          0 (Iic (c + ε)) (c + ε) :=
        (hasDerivWithinAt_const (c + ε) (Iic (c + ε)) (0 : ℝ)).congr hz_l (hz_l _ le_rfl)
      rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
        hdw.derivWithin (uniqueDiffWithinAt_Iic _)]
  · by_cases hsr' : c + 2 * ε < s
    · have ho : (fun s' ↦ Real.smoothTransition ((s' - (c + ε)) / ε)) =ᶠ[𝓝 s]
          fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hsr'] with s' hs'
        exact Real.smoothTransition.one_of_one_le
          ((one_le_div hε).2 (by linarith [mem_Ioi.mp hs']))
      simp [ho.deriv_eq]
    · have heq_c : s = c + 2 * ε := le_antisymm (not_lt.mp hsr') hsr
      subst heq_c
      have hz_r : ∀ s' ∈ Ici (c + 2 * ε),
          Real.smoothTransition ((s' - (c + ε)) / ε) = 1 := fun s' hs' ↦
        Real.smoothTransition.one_of_one_le
          ((one_le_div hε).2 (by linarith [mem_Ici.mp hs']))
      have hdiff : DifferentiableAt ℝ (fun s' ↦ Real.smoothTransition ((s' - (c + ε)) / ε))
          (c + 2 * ε) :=
        ((Real.smoothTransition.contDiff (n := 1)).comp
          ((contDiff_id.sub contDiff_const).div_const ε)).differentiable one_ne_zero _
      have hdw : HasDerivWithinAt (fun s' ↦ Real.smoothTransition ((s' - (c + ε)) / ε))
          0 (Ici (c + 2 * ε)) (c + 2 * ε) :=
        (hasDerivWithinAt_const (c + 2 * ε) (Ici (c + 2 * ε)) (1 : ℝ)).congr
          hz_r (hz_r _ le_rfl)
      rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
        hdw.derivWithin (uniqueDiffWithinAt_Ici _)]

private lemma deriv_slabWindow_right {c t ε s : ℝ} (hε : 0 < ε) (hε4 : ε < (t - c) / 4)
    (hs : (c + t) / 2 < s) :
    deriv (slabWindow c t ε) s ≤ 0 ∧
      (s ≤ t - 2 * ε → deriv (slabWindow c t ε) s = 0) ∧
      (t - ε ≤ s → deriv (slabWindow c t ε) s = 0) := by
  have heq : slabWindow c t ε =ᶠ[𝓝 s]
      fun s' ↦ Real.smoothTransition (((t - ε) - s') / ε) := by
    filter_upwards [Ioi_mem_nhds hs] with s' hs'
    have h1 : 1 ≤ (s' - (c + ε)) / ε := (one_le_div hε).2 (by linarith [mem_Ioi.mp hs'])
    simp [slabWindow, Real.smoothTransition.one_of_one_le h1]
  rw [heq.deriv_eq]
  refine ⟨?_, fun hsl ↦ ?_, fun hsr ↦ ?_⟩
  · have hanti : Antitone (fun s' ↦ Real.smoothTransition (((t - ε) - s') / ε)) :=
      fun a b hab ↦
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)
    exact hanti.deriv_nonpos
  · by_cases hsl' : s < t - 2 * ε
    · have ho : (fun s' ↦ Real.smoothTransition (((t - ε) - s') / ε)) =ᶠ[𝓝 s]
          fun _ ↦ 1 := by
        filter_upwards [Iio_mem_nhds hsl'] with s' hs'
        exact Real.smoothTransition.one_of_one_le
          ((one_le_div hε).2 (by linarith [mem_Iio.mp hs']))
      simp [ho.deriv_eq]
    · have heq_c : s = t - 2 * ε := le_antisymm hsl (not_lt.mp hsl')
      subst heq_c
      have hz_l : ∀ s' ∈ Iic (t - 2 * ε),
          Real.smoothTransition (((t - ε) - s') / ε) = 1 := fun s' hs' ↦
        Real.smoothTransition.one_of_one_le
          ((one_le_div hε).2 (by linarith [mem_Iic.mp hs']))
      have hdiff : DifferentiableAt ℝ (fun s' ↦ Real.smoothTransition (((t - ε) - s') / ε))
          (t - 2 * ε) :=
        ((Real.smoothTransition.contDiff (n := 1)).comp
          ((contDiff_const.sub contDiff_id).div_const ε)).differentiable one_ne_zero _
      have hdw : HasDerivWithinAt (fun s' ↦ Real.smoothTransition (((t - ε) - s') / ε))
          0 (Iic (t - 2 * ε)) (t - 2 * ε) :=
        (hasDerivWithinAt_const (t - 2 * ε) (Iic (t - 2 * ε)) (1 : ℝ)).congr
          hz_l (hz_l _ le_rfl)
      rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
        hdw.derivWithin (uniqueDiffWithinAt_Iic _)]
  · by_cases hsr' : t - ε < s
    · have hz : (fun s' ↦ Real.smoothTransition (((t - ε) - s') / ε)) =ᶠ[𝓝 s]
          fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hsr'] with s' hs'
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ioi.mp hs']) hε.le)
      simp [hz.deriv_eq]
    · have heq_c : s = t - ε := le_antisymm (not_lt.mp hsr') hsr
      subst heq_c
      have hz_r : ∀ s' ∈ Ici (t - ε),
          Real.smoothTransition (((t - ε) - s') / ε) = 0 := fun s' hs' ↦
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ici.mp hs']) hε.le)
      have hdiff : DifferentiableAt ℝ (fun s' ↦ Real.smoothTransition (((t - ε) - s') / ε))
          (t - ε) :=
        ((Real.smoothTransition.contDiff (n := 1)).comp
          ((contDiff_const.sub contDiff_id).div_const ε)).differentiable one_ne_zero _
      have hdw : HasDerivWithinAt (fun s' ↦ Real.smoothTransition (((t - ε) - s') / ε))
          0 (Ici (t - ε)) (t - ε) :=
        (hasDerivWithinAt_const (t - ε) (Ici (t - ε)) (0 : ℝ)).congr hz_r (hz_r _ le_rfl)
      rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
        hdw.derivWithin (uniqueDiffWithinAt_Ici _)]

lemma tendsto_integral_deriv_slabWindow_mul {c t : ℝ} (hct : c < t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc c t)) :
    Tendsto (fun ε : ℝ ↦ ∫ s in Ioo c t, deriv (slabWindow c t ε) s * g s) (𝓝[>] 0)
      (𝓝 (g c - g t)) := by
  let mid : ℝ := (c + t) / 2
  have hc_mid : c < mid := by dsimp [mid]; linarith
  have hmid_t : mid < t := by dsimp [mid]; linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨δc, hδc, hδc_mem⟩ :=
    Metric.continuousWithinAt_iff.mp (hg c (left_mem_Icc.mpr hct.le)) (η / 3) hη3
  obtain ⟨δt, hδt, hδt_mem⟩ :=
    Metric.continuousWithinAt_iff.mp (hg t (right_mem_Icc.mpr hct.le)) (η / 3) hη3
  refine ⟨min ((t - c) / 4) (min (δc / 3) (δt / 3)), by positivity,
    fun {ε} hε0 hε_lt ↦ ?_⟩
  have hε : 0 < ε := hε0
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hε_lt
  have hε4 : ε < (t - c) / 4 := hε_lt.trans_le (min_le_left _ _)
  have h2ε_c : 2 * ε < δc := by
    have := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have h2ε_t : 2 * ε < δt := by
    have := hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hc_2ε_mid : c + 2 * ε < mid := by dsimp [mid]; linarith
  have hmid_t_2ε : mid < t - 2 * ε := by dsimp [mid]; linarith
  have hd_cont : ∀ ε' : ℝ, Continuous (deriv (slabWindow c t ε')) := fun ε' ↦
    ((contDiff_slabWindow c t ε').continuous_deriv (by simp))
  have hint_full : IntervalIntegrable (fun s ↦ deriv (slabWindow c t ε) s * g s) volume c t :=
    ((hd_cont ε).continuousOn.mul hg).intervalIntegrable_of_Icc hct.le
  have hint_l : IntervalIntegrable (fun s ↦ deriv (slabWindow c t ε) s * g s) volume c mid :=
    hint_full.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hc_mid.le, hmid_t.le⟩))
  have hint_r : IntervalIntegrable (fun s ↦ deriv (slabWindow c t ε) s * g s) volume mid t :=
    hint_full.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hc_mid.le, hmid_t.le⟩))
  have hsplit : ∫ s in Ioo c t, deriv (slabWindow c t ε) s * g s =
      (∫ s in c..mid, deriv (slabWindow c t ε) s * g s) +
        (∫ s in mid..t, deriv (slabWindow c t ε) s * g s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hct.le,
      ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have hid_l : ∫ s in c..mid, deriv (slabWindow c t ε) s = 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := mid)
      (fun s _ ↦ ((contDiff_slabWindow c t ε).differentiable (by simp) s).hasDerivAt)
      ((hd_cont ε).continuousOn.intervalIntegrable)
    rw [hftc, slabWindow_eq_one_mid hε hc_2ε_mid.le hmid_t_2ε.le,
      slabWindow_eq_zero_left hε (by linarith), sub_zero]
  have hid_r : ∫ s in mid..t, deriv (slabWindow c t ε) s = -1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := mid) (b := t)
      (fun s _ ↦ ((contDiff_slabWindow c t ε).differentiable (by simp) s).hasDerivAt)
      ((hd_cont ε).continuousOn.intervalIntegrable)
    rw [hftc, slabWindow_eq_zero_right hε (by linarith),
      slabWindow_eq_one_mid hε hc_2ε_mid.le hmid_t_2ε.le, zero_sub]
  have herr_l : |(∫ s in c..mid, deriv (slabWindow c t ε) s * g s) - g c| ≤ η / 3 := by
    have hdiff_eq : (∫ s in c..mid, deriv (slabWindow c t ε) s * g s) - g c =
        ∫ s in c..mid, deriv (slabWindow c t ε) s * (g s - g c) := by
      have hgc_int : IntervalIntegrable
          (fun s ↦ deriv (slabWindow c t ε) s * g c) volume c mid :=
        ((hd_cont ε).continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc hc_mid.le
      calc (∫ s in c..mid, deriv (slabWindow c t ε) s * g s) - g c
          = (∫ s in c..mid, deriv (slabWindow c t ε) s * g s) -
              (∫ s in c..mid, deriv (slabWindow c t ε) s * g c) := by
            rw [intervalIntegral.integral_mul_const, hid_l, one_mul]
        _ = ∫ s in c..mid, deriv (slabWindow c t ε) s * g s -
              deriv (slabWindow c t ε) s * g c :=
            (intervalIntegral.integral_sub hint_l hgc_int).symm
        _ = ∫ s in c..mid, deriv (slabWindow c t ε) s * (g s - g c) :=
            intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hdiff_eq]
    have hbd : ∀ s ∈ Icc c mid,
        ‖deriv (slabWindow c t ε) s * (g s - g c)‖ ≤
          deriv (slabWindow c t ε) s * (η / 3) := by
      intro s hs
      by_cases hsmid : s = mid
      · have hs' : c + 2 * ε ≤ s := hsmid ▸ hc_2ε_mid.le
        have hd0 : deriv (slabWindow c t ε) s = 0 := by
          have hnb : slabWindow c t ε =ᶠ[𝓝 s] 1 := by
            filter_upwards [Ioo_mem_nhds (by linarith : c + 2 * ε < s)
              (by linarith : s < t - 2 * ε)] with y hy
            exact slabWindow_eq_one_mid hε0 hy.1.le hy.2.le
          simp [hnb.deriv_eq]
        simp [hd0]
      · have hslt : s < mid := lt_of_le_of_ne hs.2 hsmid
        obtain ⟨hd_nn, _, hd_zero⟩ := deriv_slabWindow_left hε0 hε4 hslt
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn]
        by_cases hs_2ε : s < c + 2 * ε
        · have hs_dist : dist s c < δc := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith
          have hg_le : |g s - g c| ≤ η / 3 := by
            simpa [Real.dist_eq] using
              (hδc_mem ⟨hs.1, hs.2.trans hmid_t.le⟩ hs_dist).le
          exact mul_le_mul_of_nonneg_left hg_le hd_nn
        · push Not at hs_2ε
          simp [hd_zero hs_2ε]
    have hint_rhs : IntervalIntegrable (fun s ↦ deriv (slabWindow c t ε) s * (η / 3))
        volume c mid :=
      ((hd_cont ε).continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc hc_mid.le
    have hint_lhs : IntervalIntegrable (fun s ↦ ‖deriv (slabWindow c t ε) s * (g s - g c)‖)
        volume c mid :=
      (((hd_cont ε).continuousOn.mul
        ((hg.mono (Icc_subset_Icc le_rfl hmid_t.le)).sub
          continuousOn_const)).norm).intervalIntegrable_of_Icc hc_mid.le
    calc |∫ s in c..mid, deriv (slabWindow c t ε) s * (g s - g c)|
        = ‖∫ s in c..mid, deriv (slabWindow c t ε) s * (g s - g c)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in c..mid, ‖deriv (slabWindow c t ε) s * (g s - g c)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hc_mid.le
      _ ≤ ∫ s in c..mid, deriv (slabWindow c t ε) s * (η / 3) :=
          intervalIntegral.integral_mono_on hc_mid.le hint_lhs hint_rhs hbd
      _ = η / 3 := by rw [intervalIntegral.integral_mul_const, hid_l, one_mul]
  have herr_r : |(∫ s in mid..t, deriv (slabWindow c t ε) s * g s) + g t| ≤ η / 3 := by
    have hdiff_eq : (∫ s in mid..t, deriv (slabWindow c t ε) s * g s) + g t =
        ∫ s in mid..t, deriv (slabWindow c t ε) s * (g s - g t) := by
      have hgt_int : IntervalIntegrable
          (fun s ↦ deriv (slabWindow c t ε) s * g t) volume mid t :=
        ((hd_cont ε).continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc hmid_t.le
      calc (∫ s in mid..t, deriv (slabWindow c t ε) s * g s) + g t
          = (∫ s in mid..t, deriv (slabWindow c t ε) s * g s) -
              (∫ s in mid..t, deriv (slabWindow c t ε) s * g t) := by
            rw [intervalIntegral.integral_mul_const, hid_r]; ring
        _ = ∫ s in mid..t, deriv (slabWindow c t ε) s * g s -
              deriv (slabWindow c t ε) s * g t :=
            (intervalIntegral.integral_sub hint_r hgt_int).symm
        _ = ∫ s in mid..t, deriv (slabWindow c t ε) s * (g s - g t) :=
            intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hdiff_eq]
    have hbd : ∀ s ∈ Icc mid t,
        ‖deriv (slabWindow c t ε) s * (g s - g t)‖ ≤
          (-deriv (slabWindow c t ε) s) * (η / 3) := by
      intro s hs
      by_cases hsmid : s = mid
      · have hs' : s ≤ t - 2 * ε := hsmid ▸ hmid_t_2ε.le
        have hd0 : deriv (slabWindow c t ε) s = 0 := by
          have hnb : slabWindow c t ε =ᶠ[𝓝 s] 1 := by
            filter_upwards [Ioo_mem_nhds (by linarith : c + 2 * ε < s)
              (by linarith : s < t - 2 * ε)] with y hy
            exact slabWindow_eq_one_mid hε0 hy.1.le hy.2.le
          simp [hnb.deriv_eq]
        simp [hd0]
      · have hmids : mid < s := lt_of_le_of_ne hs.1 (Ne.symm hsmid)
        obtain ⟨hd_np, hd_zero, _⟩ := deriv_slabWindow_right hε0 hε4 hmids
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hd_np]
        by_cases hs_2ε : t - 2 * ε < s
        · have hs_dist : dist s t < δt := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith
          have hg_le : |g s - g t| ≤ η / 3 := by
            simpa [Real.dist_eq] using
              (hδt_mem ⟨hc_mid.le.trans hs.1, hs.2⟩ hs_dist).le
          exact mul_le_mul_of_nonneg_left hg_le (neg_nonneg.mpr hd_np)
        · push Not at hs_2ε
          simp [hd_zero hs_2ε]
    have hint_rhs : IntervalIntegrable (fun s ↦ (-deriv (slabWindow c t ε) s) * (η / 3))
        volume mid t :=
      (((hd_cont ε).neg.continuousOn).mul continuousOn_const).intervalIntegrable_of_Icc
        hmid_t.le
    have hint_lhs : IntervalIntegrable (fun s ↦ ‖deriv (slabWindow c t ε) s * (g s - g t)‖)
        volume mid t :=
      (((hd_cont ε).continuousOn.mul
        ((hg.mono (Icc_subset_Icc hc_mid.le le_rfl)).sub
          continuousOn_const)).norm).intervalIntegrable_of_Icc hmid_t.le
    calc |∫ s in mid..t, deriv (slabWindow c t ε) s * (g s - g t)|
        = ‖∫ s in mid..t, deriv (slabWindow c t ε) s * (g s - g t)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in mid..t, ‖deriv (slabWindow c t ε) s * (g s - g t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hmid_t.le
      _ ≤ ∫ s in mid..t, (-deriv (slabWindow c t ε) s) * (η / 3) :=
          intervalIntegral.integral_mono_on hmid_t.le hint_lhs hint_rhs hbd
      _ = η / 3 := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, hid_r]; ring
  rw [Real.dist_eq, hsplit]
  calc |((∫ s in c..mid, deriv (slabWindow c t ε) s * g s) +
          (∫ s in mid..t, deriv (slabWindow c t ε) s * g s)) - (g c - g t)|
      = |((∫ s in c..mid, deriv (slabWindow c t ε) s * g s) - g c) +
          ((∫ s in mid..t, deriv (slabWindow c t ε) s * g s) + g t)| := by congr 1; ring
    _ ≤ |(∫ s in c..mid, deriv (slabWindow c t ε) s * g s) - g c| +
          |(∫ s in mid..t, deriv (slabWindow c t ε) s * g s) + g t| := abs_add_le _ _
    _ ≤ η / 3 + η / 3 := add_le_add herr_l herr_r
    _ < η := by linarith

end IncompressibleNavierStokes
