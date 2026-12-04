module

public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import PaperLib.Topology.MetricSpace.Enlargement
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The $L_p$ Metric on Half-Line Skorokhod Paths

This module equips the half-line Skorokhod space $D([0, \infty), E)$
(`ProbabilityTheory.SkorokhodSpace`) with finite-horizon $L_p$ semimetrics (`lpDistOn`), the
discounted half-line $L_p$ metric (`lpHalfLineDist`), and the diamond-free Borel metric space
wrapper `ProbabilityTheory.SkorokhodLp`. It proves right-continuity rigidity of `lpDistOn`,
continuity of `ofSkorokhod : SkorokhodSpace E → SkorokhodLp p E` from the $J_1$ topology,
finite-horizon cutoff transfer of convergence in distribution, and local continuity of
occupation-time ratios away from boundary visits.

## Main declarations

- `ProbabilityTheory.SkorokhodSpace.cutoffZero` and its API (`isCadlag_cutoffZero`,
  `cutoffZero_def`, `cutoffZero_apply`, `cutoffZero_of_lt`, `cutoffZero_of_le`,
  `cutoffZero_zero`, `cutoffZero_cutoffZero`, `cutoffZero_zero_path`).
- `ProbabilityTheory.SkorokhodSpace.lpDistOn` and its API (`lpDistOn_def`, `lpDistOn_nonneg`,
  `lpDistOn_self`, `lpDistOn_symm`, `memLp_sub_Ioc`, `lpDistOn_lt_top`,
  `lpDistOn_eq_rpow_integral`, `lpDistOn_triangle`, `lpDistOn_mono`, `lpDistOn_eq_zero_iff`,
  `lpDistOn_cutoffZero_self`, `lpDistOn_cutoffZero_cutoffZero`).
- `ProbabilityTheory.SkorokhodSpace.lpHalfLineDist` and its API (`lpHalfLineDist_def`,
  `lpHalfLineDist_nonneg`, `lpHalfLineDist_self`, `lpHalfLineDist_symm`,
  `lpHalfLineDist_le_one`, `lpHalfLineDist_triangle`, `lpHalfLineDist_eq_zero_iff`,
  `lpHalfLineDist_cutoffZero_le`).
- `ProbabilityTheory.SkorokhodLp` (`ext`, `ofSkorokhod`, `cutoffZero`, `instMetricSpace`,
  `instMeasurableSpace`, `instBorelSpace`, `continuous_ofSkorokhod`, `measurable_ofSkorokhod`).
- `ProbabilityTheory.tendstoInDistribution_skorokhodLp_of_cutoffZero`,
  `ProbabilityTheory.SkorokhodLp.occupationRatio`, and
  `ProbabilityTheory.SkorokhodLp.continuousAt_occupationRatio` (with `_of_borel`, `_of_isOpen`,
  `_of_isClosed`).
- Step-path witnesses (`ProbabilityTheory.SkorokhodSpace.indicatorIciOne`,
  `lpDistOn_zero_indicatorIciOne_of_le_one`, `lpDistOn_zero_indicatorIciOne_of_one_le`,
  `lpHalfLineDist_zero_indicatorIciOne`, `lpHalfLineDist_cutoffZero_two_indicatorIciOne`,
  `ProbabilityTheory.SkorokhodLp.continuousAt_occupationRatio_zero_witness`).
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace SkorokhodSpace

/-! ### 1. Finite-horizon truncated càdlàg paths (`cutoffZero`) -/

section CutoffZero

variable {E : Type*} [TopologicalSpace E] [Zero E]

/-- Truncation of a càdlàg path `x` to `0` from time `T` onward preserves the càdlàg property. -/
lemma isCadlag_cutoffZero (T : ℝ≥0) (x : SkorokhodSpace E) :
    IsCadlag (fun t : ℝ≥0 ↦ if t < T then x t else 0) where
  isRightContinuous t := by
    by_cases ht : t < T
    · have hIio : Iio T ∈ 𝓝[>] t := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht)
      have hrc : Tendsto (fun s : ℝ≥0 ↦ if s < T then x s else 0) (𝓝[>] t) (𝓝 (x t)) :=
        (x.isRightContinuous t).congr' (Eventually.mono hIio fun s hs ↦
          (ite_eq_left_iff.mpr fun hge ↦ absurd (mem_Iio.mp hs) hge).symm)
      simpa [ContinuousWithinAt, ht] using hrc
    · have h0 : Tendsto (fun s : ℝ≥0 ↦ if s < T then x s else 0) (𝓝[>] t) (𝓝 (0 : E)) :=
        tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun s hs ↦
          (ite_eq_right_iff.mpr fun hlt ↦
            absurd hlt (not_lt.mpr ((not_lt.mp ht).trans (mem_Ioi.mp hs).le))).symm)
      simpa [ContinuousWithinAt, ht] using h0
  tendsto_nhdsLT t := by
    by_cases ht : t ≤ T
    · obtain ⟨l, hl⟩ := x.isCadlag.tendsto_nhdsLT t
      refine ⟨l, hl.congr' (Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_)⟩
      exact (ite_eq_left_iff.mpr fun hge ↦
        absurd (lt_of_lt_of_le (mem_Iio.mp hs) ht) hge).symm
    · have hIoi : Ioi T ∈ 𝓝[<] t := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (lt_of_not_ge ht))
      refine ⟨0, tendsto_const_nhds.congr' (Eventually.mono hIoi fun s hs ↦ ?_)⟩
      exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (mem_Ioi.mp hs).le)).symm

/-- Truncation of `x : SkorokhodSpace E` to `0` on `[T, ∞)`. -/
noncomputable def cutoffZero (T : ℝ≥0) (x : SkorokhodSpace E) : SkorokhodSpace E :=
  ⟨fun t : ℝ≥0 ↦ if t < T then x t else 0, isCadlag_cutoffZero T x⟩

theorem cutoffZero_def (T : ℝ≥0) (x : SkorokhodSpace E) :
    cutoffZero T x = ⟨fun t : ℝ≥0 ↦ if t < T then x t else 0, isCadlag_cutoffZero T x⟩ := by
  rfl

@[simp, grind =]
theorem cutoffZero_apply (T : ℝ≥0) (x : SkorokhodSpace E) (t : ℝ≥0) :
    cutoffZero T x t = if t < T then x t else 0 := by
  rfl

theorem cutoffZero_of_lt {T t : ℝ≥0} (x : SkorokhodSpace E) (ht : t < T) :
    cutoffZero T x t = x t := by
  simp [ht]

theorem cutoffZero_of_le {T t : ℝ≥0} (x : SkorokhodSpace E) (ht : T ≤ t) :
    cutoffZero T x t = 0 := by
  simp [not_lt.mpr ht]

@[simp]
theorem cutoffZero_zero (x : SkorokhodSpace E) : cutoffZero 0 x = 0 := by
  ext t; simp

theorem cutoffZero_cutoffZero (T₁ T₂ : ℝ≥0) (x : SkorokhodSpace E) :
    cutoffZero T₁ (cutoffZero T₂ x) = cutoffZero (min T₁ T₂) x := by
  ext t; by_cases h1 : t < T₁ <;> by_cases h2 : t < T₂ <;> simp [h1, h2]

@[simp]
theorem cutoffZero_zero_path (T : ℝ≥0) : cutoffZero T (0 : SkorokhodSpace E) = 0 := by
  ext t; simp

end CutoffZero

/-! ### 2. Finite-horizon $L_p$ semimetric (`lpDistOn`) -/

section LpDistOn

variable {E : Type*} [NormedAddCommGroup E]

/-- Finite-horizon $L_p$ distance between `x, y : SkorokhodSpace E` on `(0, T]`. -/
noncomputable def lpDistOn (p : ℝ) (T : ℝ≥0) (x y : SkorokhodSpace E) : ℝ :=
  (eLpNorm (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) (ENNReal.ofReal p)
    (volume.restrict (Ioc (0 : ℝ) T))).toReal

theorem lpDistOn_def (p : ℝ) (T : ℝ≥0) (x y : SkorokhodSpace E) :
    lpDistOn p T x y =
      (eLpNorm (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) (ENNReal.ofReal p)
        (volume.restrict (Ioc (0 : ℝ) T))).toReal := by
  rfl

theorem lpDistOn_nonneg (p : ℝ) (T : ℝ≥0) (x y : SkorokhodSpace E) : 0 ≤ lpDistOn p T x y :=
  ENNReal.toReal_nonneg

@[simp]
theorem lpDistOn_self (p : ℝ) (T : ℝ≥0) (x : SkorokhodSpace E) : lpDistOn p T x x = 0 := by
  simp [lpDistOn_def]

theorem lpDistOn_symm (p : ℝ) (T : ℝ≥0) (x y : SkorokhodSpace E) :
    lpDistOn p T x y = lpDistOn p T y x := by
  rw [lpDistOn_def, lpDistOn_def]
  have h1 : (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) =
      (fun t : ℝ ↦ x t.toNNReal) - (fun t : ℝ ↦ y t.toNNReal) := rfl
  have h2 : (fun t : ℝ ↦ y t.toNNReal - x t.toNNReal) =
      (fun t : ℝ ↦ y t.toNNReal) - (fun t : ℝ ↦ x t.toNNReal) := rfl
  rw [h1, h2, eLpNorm_sub_comm]

/-- On `(0, T]`, `t ↦ x t₊ - y t₊` belongs to `MemLp` for every exponent `q : ℝ≥0∞`. -/
theorem memLp_sub_Ioc (q : ℝ≥0∞) (T : ℝ≥0) (x y : SkorokhodSpace E) :
    MemLp (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) q (volume.restrict (Ioc (0 : ℝ) T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  obtain ⟨C, _, hC⟩ := (isBounded_image_Iic (x - y) T).exists_pos_norm_le
  refine MemLp.of_bound ?_ C (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  · exact ((stronglyMeasurable_of_isRightContinuous (x - y).isRightContinuous).comp_measurable
      continuous_real_toNNReal.measurable).aestronglyMeasurable.restrict
  · simpa [sub_apply] using hC ((x - y) t.toNNReal)
      ⟨t.toNNReal, Real.toNNReal_le_iff_le_coe.mpr ht.2, rfl⟩

theorem lpDistOn_lt_top (p : ℝ) (T : ℝ≥0) (x y : SkorokhodSpace E) :
    eLpNorm (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) (ENNReal.ofReal p)
      (volume.restrict (Ioc (0 : ℝ) T)) < ⊤ :=
  (memLp_sub_Ioc (ENNReal.ofReal p) T x y).eLpNorm_lt_top

/-- Explicit integral formula for `lpDistOn` when `0 < p`. -/
theorem lpDistOn_eq_rpow_integral {p : ℝ} (hp : 0 < p) (T : ℝ≥0) (x y : SkorokhodSpace E) :
    lpDistOn p T x y = (∫ t in (0 : ℝ)..(T : ℝ), ‖x t.toNNReal - y t.toNNReal‖ ^ p) ^ (1 / p) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  let f : ℝ → E := fun t ↦ x t.toNNReal - y t.toNNReal
  have hf_meas : AEStronglyMeasurable f μ :=
    (memLp_sub_Ioc (ENNReal.ofReal p) T x y).aestronglyMeasurable
  rw [lpDistOn_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
  congr 1
  have hcongr : (fun t : ℝ ↦ ‖f t‖ₑ ^ p) = fun t : ℝ ↦ ENNReal.ofReal (‖f t‖ ^ p) := by
    ext t; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hcongr]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun t ↦ Real.rpow_nonneg (norm_nonneg (f t)) p)
    (hf_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable).symm

/-- Triangle inequality for `lpDistOn` when `1 ≤ p`. -/
theorem lpDistOn_triangle {p : ℝ} (hp : 1 ≤ p) (T : ℝ≥0) (x y z : SkorokhodSpace E) :
    lpDistOn p T x z ≤ lpDistOn p T x y + lpDistOn p T y z := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  let fxy : ℝ → E := fun t ↦ x t.toNNReal - y t.toNNReal
  let fyz : ℝ → E := fun t ↦ y t.toNNReal - z t.toNNReal
  have hsplit : (fun t : ℝ ↦ x t.toNNReal - z t.toNNReal) = fxy + fyz := by
    ext t; simp [fxy, fyz, sub_add_sub_cancel]
  have hadd := eLpNorm_add_le (f := fxy) (g := fyz) (μ := μ) (ENNReal.one_le_ofReal.mpr hp)
  have hxy_ne : eLpNorm fxy (ENNReal.ofReal p) μ ≠ ⊤ := (lpDistOn_lt_top p T x y).ne
  have hyz_ne : eLpNorm fyz (ENNReal.ofReal p) μ ≠ ⊤ := (lpDistOn_lt_top p T y z).ne
  rw [lpDistOn_def, lpDistOn_def, lpDistOn_def, hsplit]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy_ne, hyz_ne⟩) hadd).trans_eq
    (ENNReal.toReal_add hxy_ne hyz_ne)

/-- Monotonicity of `lpDistOn` in the time horizon `T`. -/
theorem lpDistOn_mono (p : ℝ) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) (x y : SkorokhodSpace E) :
    lpDistOn p T₁ x y ≤ lpDistOn p T₂ x y := by
  rw [lpDistOn_def, lpDistOn_def]
  exact ENNReal.toReal_mono (lpDistOn_lt_top p T₂ x y).ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hT)) le_rfl))

private lemma lpDistOn_eq_zero_of_eq_on_Iio (p : ℝ) (T : ℝ≥0) {x y : SkorokhodSpace E}
    (hxy : ∀ t : ℝ≥0, t < T → x t = y t) : lpDistOn p T x y = 0 := by
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ (T : ℝ) := ae_iff.mpr (by simp)
  have hae : (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with t htIoc hne
    have hlt : t.toNNReal < T := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t htIoc.1.le]
      exact lt_of_le_of_ne htIoc.2 hne
    exact sub_eq_zero.mpr (hxy t.toNNReal hlt)
  rw [lpDistOn_def, eLpNorm_eq_zero_of_ae_zero hae, ENNReal.toReal_zero]

/-- **Right-continuity rigidity** of `lpDistOn`: for `0 < p`, two càdlàg paths have zero `L_p`
distance on `(0, T]` if and only if they agree everywhere on `[0, T)`. -/
theorem lpDistOn_eq_zero_iff {p : ℝ} (hp : 0 < p) (T : ℝ≥0) (x y : SkorokhodSpace E) :
    lpDistOn p T x y = 0 ↔ ∀ t : ℝ≥0, t < T → x t = y t := by
  refine ⟨fun h0 ↦ ?_, lpDistOn_eq_zero_of_eq_on_Iio p T⟩
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  have heLp : eLpNorm (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) (ENNReal.ofReal p) μ = 0 := by
    rw [lpDistOn_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (lpDistOn_lt_top p T x y).ne
  have hae : (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp heLp
  by_contra! hne
  obtain ⟨t, htT, hxy⟩ := hne
  have hd_pos : 0 < dist (x t) (y t) := dist_pos.mpr hxy
  obtain ⟨δ₁, hδ₁, hx_rc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (x.isRightContinuous t)
    (dist (x t) (y t) / 2) (half_pos hd_pos)
  obtain ⟨δ₂, hδ₂, hy_rc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (y.isRightContinuous t)
    (dist (x t) (y t) / 2) (half_pos hd_pos)
  have hTt : (0 : ℝ) < (T : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr htT)
  let η : ℝ := min (min δ₁ δ₂) ((T : ℝ) - (t : ℝ))
  have hη_pos : 0 < η := lt_min (lt_min hδ₁ hδ₂) hTt
  let I : Set ℝ := Ioo (t : ℝ) ((t : ℝ) + η)
  have hI_sub : I ⊆ Ioc (0 : ℝ) T := fun s hs ↦
    ⟨lt_of_le_of_lt (NNReal.coe_nonneg t) hs.1,
      hs.2.le.trans (by linarith [min_le_right (min δ₁ δ₂) ((T : ℝ) - (t : ℝ))])⟩
  have hI_diff : I ⊆ {s : ℝ | x s.toNNReal - y s.toNNReal ≠ 0} := fun s hs hzero ↦ by
    have hs_nn : 0 ≤ s := (lt_of_le_of_lt (NNReal.coe_nonneg t) hs.1).le
    have hts : t < s.toNNReal := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs_nn]; exact hs.1
    have hdist : dist s.toNNReal t < min δ₁ δ₂ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal s hs_nn, abs_of_pos (sub_pos.mpr hs.1)]
      exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le (min_le_left _ _)
    have hx_lt := hx_rc hts (hdist.trans_le (min_le_left _ _))
    have hy_lt := hy_rc hts (hdist.trans_le (min_le_right _ _))
    have heq := sub_eq_zero.mp hzero
    have htri := dist_triangle (x t) (x s.toNNReal) (y t)
    rw [dist_comm (x t) (x s.toNNReal)] at htri
    linarith [show dist (x s.toNNReal) (y t) = dist (y s.toNNReal) (y t) by rw [heq]]
  have hμI : μ I = 0 := measure_mono_null hI_diff (ae_iff.mp hae)
  rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_left.mpr hI_sub, Real.volume_Ioo,
    add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hμI
  exact hη_pos.not_ge hμI

@[simp]
theorem lpDistOn_cutoffZero_self (p : ℝ) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) (x : SkorokhodSpace E) :
    lpDistOn p T₁ (cutoffZero T₂ x) x = 0 :=
  lpDistOn_eq_zero_of_eq_on_Iio p T₁ fun _ ht ↦ cutoffZero_of_lt x (lt_of_lt_of_le ht hT)

@[simp]
theorem lpDistOn_cutoffZero_cutoffZero (p : ℝ) (T : ℝ≥0) (x y : SkorokhodSpace E) :
    lpDistOn p T (cutoffZero T x) (cutoffZero T y) = lpDistOn p T x y := by
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ (T : ℝ) := ae_iff.mpr (by simp)
  have hae : (fun t : ℝ ↦ cutoffZero T x t.toNNReal - cutoffZero T y t.toNNReal) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) T)] (fun t : ℝ ↦ x t.toNNReal - y t.toNNReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with t htIoc hne
    have hlt : t.toNNReal < T := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t htIoc.1.le]
      exact lt_of_le_of_ne htIoc.2 hne
    simp [cutoffZero_of_lt _ hlt]
  rw [lpDistOn_def, lpDistOn_def, eLpNorm_congr_ae hae]

end LpDistOn

/-! ### 3. Discounted half-line $L_p$ metric and `SkorokhodLp` wrapper -/

section LpHalfLineDist

variable {E : Type*} [NormedAddCommGroup E]

/-- Discounted half-line $L_p$ metric on `SkorokhodSpace E`:
`∑' k : ℕ, min 1 (lpDistOn p (k + 1) x y) / 2 ^ (k + 1)`. -/
noncomputable def lpHalfLineDist (p : ℝ) (x y : SkorokhodSpace E) : ℝ :=
  ∑' k : ℕ, min 1 (lpDistOn p ((k : ℝ≥0) + 1) x y) / (2 : ℝ) ^ (k + 1)

theorem lpHalfLineDist_def (p : ℝ) (x y : SkorokhodSpace E) :
    lpHalfLineDist p x y =
      ∑' k : ℕ, min 1 (lpDistOn p ((k : ℝ≥0) + 1) x y) / (2 : ℝ) ^ (k + 1) := by
  rfl

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  simpa only [pow_succ] using
    (summable_geometric_two : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k).mul_right (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  simpa only [div_eq_mul_inv, one_mul, pow_succ', inv_pow] using tsum_geometric_two' (1 : ℝ)

private lemma summable_lpHalfLineDist (p : ℝ) (x y : SkorokhodSpace E) :
    Summable (fun k : ℕ ↦ min 1 (lpDistOn p ((k : ℝ≥0) + 1) x y) / (2 : ℝ) ^ (k + 1)) :=
  Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (le_min zero_le_one (lpDistOn_nonneg _ _ _ _)) (by positivity))
    (fun k ↦ by
      rw [div_eq_mul_inv, ← inv_pow, ← one_div]
      exact mul_le_of_le_one_left (by positivity) (min_le_left _ _))
    summable_half_pow_succ

theorem lpHalfLineDist_nonneg (p : ℝ) (x y : SkorokhodSpace E) : 0 ≤ lpHalfLineDist p x y :=
  tsum_nonneg fun _ ↦ div_nonneg (le_min zero_le_one (lpDistOn_nonneg _ _ _ _)) (by positivity)

@[simp]
theorem lpHalfLineDist_self (p : ℝ) (x : SkorokhodSpace E) : lpHalfLineDist p x x = 0 := by
  simp [lpHalfLineDist_def]

theorem lpHalfLineDist_symm (p : ℝ) (x y : SkorokhodSpace E) :
    lpHalfLineDist p x y = lpHalfLineDist p y x := by
  simp only [lpHalfLineDist_def, lpDistOn_symm]

theorem lpHalfLineDist_le_one (p : ℝ) (x y : SkorokhodSpace E) : lpHalfLineDist p x y ≤ 1 := by
  calc lpHalfLineDist p x y
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := by
        rw [lpHalfLineDist_def]
        refine (summable_lpHalfLineDist p x y).tsum_le_tsum (fun k ↦ ?_) summable_half_pow_succ
        rw [div_eq_mul_inv, ← inv_pow, ← one_div]
        exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
    _ = 1 := tsum_half_pow_succ

/-- Triangle inequality for `lpHalfLineDist` when `1 ≤ p`. -/
theorem lpHalfLineDist_triangle {p : ℝ} (hp : 1 ≤ p) (x y z : SkorokhodSpace E) :
    lpHalfLineDist p x z ≤ lpHalfLineDist p x y + lpHalfLineDist p y z := by
  rw [lpHalfLineDist_def, lpHalfLineDist_def, lpHalfLineDist_def,
    ← (summable_lpHalfLineDist p x y).tsum_add (summable_lpHalfLineDist p y z)]
  refine (summable_lpHalfLineDist p x z).tsum_le_tsum (fun k ↦ ?_)
    ((summable_lpHalfLineDist p x y).add (summable_lpHalfLineDist p y z))
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have htri := lpDistOn_triangle hp ((k : ℝ≥0) + 1) x y z
  have h0xy := lpDistOn_nonneg p ((k : ℝ≥0) + 1) x y
  have h0yz := lpDistOn_nonneg p ((k : ℝ≥0) + 1) y z
  rcases le_total 1 (lpDistOn p ((k : ℝ≥0) + 1) x y) with h1 | h1 <;>
    rcases le_total 1 (lpDistOn p ((k : ℝ≥0) + 1) y z) with h2 | h2
  · simp [min_eq_left h1, min_eq_left h2]
  · simp only [min_eq_left h1, min_eq_right h2]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right h0yz)
  · simp only [min_eq_right h1, min_eq_left h2]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left h0xy)
  · simp only [min_eq_right h1, min_eq_right h2]
    exact (min_le_right _ _).trans htri

/-- Definiteness of `lpHalfLineDist` for `0 < p`: `lpHalfLineDist p x y = 0 ↔ x = y`. -/
theorem lpHalfLineDist_eq_zero_iff {p : ℝ} (hp : 0 < p) {x y : SkorokhodSpace E} :
    lpHalfLineDist p x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ lpHalfLineDist_self p x⟩
  rw [lpHalfLineDist_def] at h0
  ext t
  let k : ℕ := ⌊(t : ℝ)⌋₊
  have htk : t < (k : ℝ≥0) + 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact Nat.lt_floor_add_one (t : ℝ)
  have hterm0 : min 1 (lpDistOn p ((k : ℝ≥0) + 1) x y) / (2 : ℝ) ^ (k + 1) = 0 := by
    refine le_antisymm ?_
      (div_nonneg (le_min zero_le_one (lpDistOn_nonneg _ _ _ _)) (by positivity))
    exact ((summable_lpHalfLineDist p x y).le_tsum k fun _ _ ↦
      div_nonneg (le_min zero_le_one (lpDistOn_nonneg _ _ _ _)) (by positivity)).trans_eq h0
  have hk0 : min 1 (lpDistOn p ((k : ℝ≥0) + 1) x y) = 0 :=
    (div_eq_zero_iff.mp hterm0).resolve_right (by positivity)
  have hdist0 : lpDistOn p ((k : ℝ≥0) + 1) x y = 0 := by
    rcases min_cases 1 (lpDistOn p ((k : ℝ≥0) + 1) x y) with ⟨h, _⟩ | ⟨h, _⟩
    · exfalso; linarith
    · exact h.symm.trans hk0
  exact (lpDistOn_eq_zero_iff hp ((k : ℝ≥0) + 1) x y).mp hdist0 t htk

/-- Tail bound for `cutoffZero` under `lpHalfLineDist`. -/
theorem lpHalfLineDist_cutoffZero_le (p : ℝ) (N : ℕ) (x : SkorokhodSpace E) :
    lpHalfLineDist p (cutoffZero N x) x ≤ (1 / 2 : ℝ) ^ N := by
  let f : ℕ → ℝ := fun k ↦
    min 1 (lpDistOn p ((k : ℝ≥0) + 1) (cutoffZero N x) x) / (2 : ℝ) ^ (k + 1)
  have hf_sum : Summable f := summable_lpHalfLineDist p (cutoffZero N x) x
  have hhead : ∑ k ∈ Finset.range N, f k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hkN : (k : ℝ≥0) + 1 ≤ (N : ℝ≥0) := by exact_mod_cast Finset.mem_range.mp hk
    simp [f, lpDistOn_cutoffZero_self p hkN x]
  rw [lpHalfLineDist_def]
  change ∑' k, f k ≤ (1 / 2 : ℝ) ^ N
  rw [← hf_sum.sum_add_tsum_nat_add N, hhead, zero_add]
  have htail : ∀ i : ℕ, f (i + N) ≤ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
    have hpow : (2 : ℝ) ^ (i + N + 1) = (2 : ℝ) ^ N * (2 : ℝ) ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    calc f (i + N) ≤ 1 / (2 : ℝ) ^ (i + N + 1) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (i + 1) := by
          simp only [one_div, hpow, mul_inv, inv_pow]
  calc ∑' i : ℕ, f (i + N) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (i + 1) :=
        (hf_sum.comp_injective (add_left_injective N)).tsum_le_tsum htail
          (summable_half_pow_succ.mul_left _)
    _ = (1 / 2 : ℝ) ^ N := by rw [tsum_mul_left, tsum_half_pow_succ, mul_one]

end LpHalfLineDist

end SkorokhodSpace

/-- Diamond-free wrapper around `SkorokhodSpace E` carrying the half-line $L_p$ metric
`lpHalfLineDist p` and its Borel measurable space structure. -/
structure SkorokhodLp (p : ℝ) (E : Type*) [TopologicalSpace E] where
  /-- The underlying càdlàg path in `SkorokhodSpace E`. -/
  toSkorokhod : SkorokhodSpace E

namespace SkorokhodLp

section BasicWrapper

variable {p : ℝ} {E : Type*} [TopologicalSpace E]

@[ext]
theorem ext {x y : SkorokhodLp p E} (h : x.toSkorokhod = y.toSkorokhod) : x = y := by
  cases x; cases y; congr

/-- Canonical identity bijection `SkorokhodSpace E → SkorokhodLp p E`. -/
def ofSkorokhod (p : ℝ) (x : SkorokhodSpace E) : SkorokhodLp p E :=
  ⟨x⟩

/-- Horizon-`T` zero-cutoff path on `SkorokhodLp p E`. -/
noncomputable def cutoffZero [Zero E] (T : ℝ≥0) (x : SkorokhodLp p E) : SkorokhodLp p E :=
  ⟨SkorokhodSpace.cutoffZero T x.toSkorokhod⟩

@[simp]
theorem toSkorokhod_ofSkorokhod (p : ℝ) (x : SkorokhodSpace E) :
    (ofSkorokhod p x).toSkorokhod = x := by
  rfl

@[simp]
theorem ofSkorokhod_toSkorokhod (x : SkorokhodLp p E) :
    ofSkorokhod p x.toSkorokhod = x := by
  cases x; rfl

@[simp]
theorem toSkorokhod_cutoffZero [Zero E] (T : ℝ≥0) (x : SkorokhodLp p E) :
    (cutoffZero T x).toSkorokhod = SkorokhodSpace.cutoffZero T x.toSkorokhod := by
  rfl

theorem ofSkorokhod_injective : Function.Injective (ofSkorokhod p : SkorokhodSpace E → _) :=
  fun _ _ h ↦ congrArg toSkorokhod h

instance instInhabited [Inhabited E] : Inhabited (SkorokhodLp p E) :=
  ⟨ofSkorokhod p default⟩

instance instNontrivial [Nontrivial E] : Nontrivial (SkorokhodLp p E) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (SkorokhodSpace E)
  exact ⟨⟨ofSkorokhod p x, ofSkorokhod p y, fun h ↦ hxy (ofSkorokhod_injective h)⟩⟩

end BasicWrapper

section MetricBorel

variable {p : ℝ} {E : Type*} [NormedAddCommGroup E] [Fact (1 ≤ p)]

noncomputable instance instMetricSpace : MetricSpace (SkorokhodLp p E) where
  dist x y := SkorokhodSpace.lpHalfLineDist p x.toSkorokhod y.toSkorokhod
  dist_self x := SkorokhodSpace.lpHalfLineDist_self p x.toSkorokhod
  dist_comm x y := SkorokhodSpace.lpHalfLineDist_symm p x.toSkorokhod y.toSkorokhod
  dist_triangle x y z :=
    SkorokhodSpace.lpHalfLineDist_triangle Fact.out x.toSkorokhod y.toSkorokhod z.toSkorokhod
  eq_of_dist_eq_zero h :=
    SkorokhodLp.ext ((SkorokhodSpace.lpHalfLineDist_eq_zero_iff
      (zero_lt_one.trans_le Fact.out)).mp h)

theorem dist_def (x y : SkorokhodLp p E) :
    dist x y = SkorokhodSpace.lpHalfLineDist p x.toSkorokhod y.toSkorokhod := by
  rfl

@[simp]
theorem dist_eq (x y : SkorokhodLp p E) :
    dist x y = SkorokhodSpace.lpHalfLineDist p x.toSkorokhod y.toSkorokhod := by
  rfl

theorem dist_cutoffZero_self (N : ℕ) (x : SkorokhodLp p E) :
    dist (cutoffZero N x) x ≤ (1 / 2 : ℝ) ^ N := by
  rw [dist_def, toSkorokhod_cutoffZero]
  exact SkorokhodSpace.lpHalfLineDist_cutoffZero_le p N x.toSkorokhod

noncomputable instance instMeasurableSpace : MeasurableSpace (SkorokhodLp p E) :=
  borel (SkorokhodLp p E)

instance instBorelSpace : BorelSpace (SkorokhodLp p E) :=
  ⟨rfl⟩

end MetricBorel

/-! ### 4. Continuity of the $J_1 \to L_p$ embedding -/

section J1Bridge

private lemma continuousAt_eval_of_continuousAt {E : Type*} [PseudoMetricSpace E]
    {x : SkorokhodSpace E} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt (fun y : SkorokhodSpace E ↦ y t) x := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hxδ⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  filter_upwards [(SkorokhodSpace.nhds_hasBasis x).mem_of_mem (i := (t, min δ (ε / 2)))
    (lt_min hδ (half_pos hε))] with y ⟨γ, hγ⟩
  have hdt : dist (γ t) t < δ := by
    rw [NNReal.dist_eq]
    exact (((SkorokhodSpace.abs_coe_sub_le_timeDistortion γ le_rfl).trans
      (SkorokhodSpace.timeDistortion_le_skorokhodCostAt x y t γ)).trans_lt hγ).trans_le
      (min_le_left _ _)
  have h1 : dist (x (γ t)) (x t) < ε / 2 := hxδ hdt
  have h2 : dist (x (γ t)) (y t) < ε / 2 :=
    (((SkorokhodSpace.dist_le_distSupAt x y γ le_rfl).trans
      (SkorokhodSpace.distSupAt_le_skorokhodCostAt x y t γ)).trans_lt hγ).trans_le
      (min_le_right _ _)
  linarith [dist_triangle (y t) (x (γ t)) (x t), dist_comm (y t) (x (γ t))]

private lemma finite_jump_ge_on_Iic {E : Type*} [NormedAddCommGroup E]
    (x : SkorokhodSpace E) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {t : ℝ≥0 | 0 < t ∧ t ≤ T ∧ ε ≤ dist (x t) (Function.leftLim x t)}.Finite := by
  have hleft_le : ∀ {s : ℝ≥0} (hs0 : 0 < s) (c : E),
      (∀ᶠ w in 𝓝[<] s, dist (x w) c ≤ ε / 3) → dist (Function.leftLim x s) c ≤ ε / 3 := by
    intro s hs0 c h_ev
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    exact le_of_tendsto ((continuous_id.dist continuous_const).continuousAt.tendsto.comp
      (x.isCadlag.tendsto_nhdsLT_leftLim s)) h_ev
  have hloc : ∀ z : ℝ≥0, ∃ r > 0, ∀ s ∈ ball z r,
      0 < s → s ≠ z → dist (x s) (Function.leftLim x s) < ε := fun z ↦ by
    obtain ⟨r₁, hr₁, hright⟩ := Metric.tendsto_nhdsWithin_nhds.mp (x.isRightContinuous z)
      (ε / 3) (by positivity)
    obtain ⟨r₂, hr₂, hleft⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (x.isCadlag.tendsto_nhdsLT_leftLim z) (ε / 3) (by positivity)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s hs hs0 hne ↦ ?_⟩
    have hs_ball : dist s z < min r₁ r₂ := mem_ball.mp hs
    rcases lt_or_gt_of_ne hne with hsz | hzs
    · have h1 : dist (x s) (Function.leftLim x z) < ε / 3 :=
        hleft hsz (hs_ball.trans_le (min_le_right _ _))
      have h2 := hleft_le hs0 (Function.leftLim x z) <| Eventually.mono
        (inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsz))
          (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hs_ball.trans_le (min_le_right _ _)))))
        fun w hw ↦ (hleft hw.1 (mem_ball.mp hw.2)).le
      linarith [dist_triangle_right (x s) (Function.leftLim x s) (Function.leftLim x z)]
    · have h1 : dist (x s) (x z) < ε / 3 := hright hzs (hs_ball.trans_le (min_le_left _ _))
      have h2 := hleft_le hs0 (x z) <| Eventually.mono
        (inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hzs))
          (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hs_ball.trans_le (min_le_left _ _)))))
        fun w hw ↦ (hright hw.1 (mem_ball.mp hw.2)).le
      linarith [dist_triangle_right (x s) (Function.leftLim x s) (x z)]
  choose r hr_pos hr using hloc
  have hcomp : IsCompact (Iic T) := (show Iic T = Icc 0 T by ext t; simp) ▸ isCompact_Icc
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun z : ℝ≥0 ↦ ball z (r z))
    (fun _ ↦ isOpen_ball) (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_ball_self (hr_pos z)⟩)
  refine F.finite_toSet.subset fun s hs ↦ ?_
  obtain ⟨z, hzF, hsz⟩ := mem_iUnion₂.mp (hF hs.2.1)
  by_cases hne : s = z
  · exact hne ▸ hzF
  · exact False.elim ((hr z s hsz hs.1 hne).not_ge hs.2.2)

private lemma continuousAt_of_leftLim_eq {E : Type*} [NormedAddCommGroup E]
    {x : SkorokhodSpace E} {t : ℝ≥0} (h : t = 0 ∨ Function.leftLim x t = x t) :
    ContinuousAt x t := by
  rcases h with rfl | h_eq
  · have hrc := continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous 0)
    rwa [show Ici (0 : ℝ≥0) = univ by ext s; simp, continuousWithinAt_univ] at hrc
  · have hleft : ContinuousWithinAt x (Iio t) t := by
      rw [ContinuousWithinAt, ← h_eq]; exact x.isCadlag.tendsto_nhdsLT_leftLim t
    have hright := continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous t)
    simpa only [Iio_union_Ici, continuousWithinAt_univ] using hleft.union hright

private lemma countable_discontinuity_points {E : Type*} [NormedAddCommGroup E]
    (x : SkorokhodSpace E) : ({t : ℝ≥0 | ¬ ContinuousAt x t}).Countable := by
  have hsub : {t : ℝ≥0 | ¬ ContinuousAt x t} ⊆ ⋃ (m : ℕ) (n : ℕ),
      {t : ℝ≥0 | 0 < t ∧ t ≤ (m : ℝ≥0) ∧
        1 / ((n : ℝ) + 1) ≤ dist (x t) (Function.leftLim x t)} := by
    intro t ht
    have ht0 : 0 < t := pos_iff_ne_zero.mpr fun h0 ↦ ht (continuousAt_of_leftLim_eq (Or.inl h0))
    have hne : Function.leftLim x t ≠ x t := fun heq ↦ ht (continuousAt_of_leftLim_eq (Or.inr heq))
    obtain ⟨m, hm⟩ := exists_nat_ge t
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne.symm)
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨n, ht0, hm, hn.le⟩⟩
  refine (Set.countable_iUnion fun m : ℕ ↦ Set.countable_iUnion fun n : ℕ ↦ ?_).mono hsub
  exact (finite_jump_ge_on_Iic x m
    (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))).countable

/-- The identity bijection `ofSkorokhod p : SkorokhodSpace E → SkorokhodLp p E` is continuous from
the Skorokhod $J_1$ topology to the half-line $L_p$ metric topology. -/
theorem continuous_ofSkorokhod {p : ℝ} {E : Type*} [NormedAddCommGroup E] [Fact (1 ≤ p)] :
    Continuous (ofSkorokhod p : SkorokhodSpace E → SkorokhodLp p E) := by
  refine continuous_iff_seqContinuous.mpr fun u x hu ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 2 : ℝ) ^ K < ε / 2 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).eventually
      (gt_mem_nhds (half_pos hε))).exists
  have hK_tail : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K + 1) < ε / 2 := by
    have hsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K + 1) = (1 / 2 : ℝ) ^ K := by
      have hc : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + K + 1)) =
          fun k : ℕ ↦ (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ (k + 1) := by
        ext k; rw [← pow_add]; ring_nf
      rw [hc, tsum_mul_left, SkorokhodSpace.tsum_half_pow_succ, mul_one]
    linarith
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  have hT_tendsto : ∀ T : ℝ≥0,
      Tendsto (fun n ↦ SkorokhodSpace.lpDistOn p T (u n) x) atTop (𝓝 0) := fun T ↦ by
    obtain ⟨N₀, hN₀⟩ := ((SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hu)
      T 1 zero_lt_one).exists_forall_of_atTop
    obtain ⟨M₀, _, hM₀⟩ := (SkorokhodSpace.isBounded_image_Iic x (T + 1)).exists_pos_norm_le
    let b : ℕ → ℝ := fun n ↦
      (SkorokhodSpace.isBounded_image_Iic (u n) T).exists_pos_norm_le.choose
    have hb : ∀ n (t : ℝ≥0), t ≤ T → ‖u n t‖ ≤ b n := fun n t ht ↦
      (SkorokhodSpace.isBounded_image_Iic (u n) T).exists_pos_norm_le.choose_spec.2
        (u n t) ⟨t, ht, rfl⟩
    let M : ℝ := max (M₀ + 1) ((Finset.range (N₀ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ b)
    have hM_x : ∀ t ≤ T, ‖x t‖ ≤ M := fun t ht ↦
      (hM₀ (x t) ⟨t, ht.trans (le_add_right le_rfl), rfl⟩).trans
        (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _))
    have hM_u : ∀ n (t : ℝ≥0), t ≤ T → ‖u n t‖ ≤ M := fun n t ht ↦ by
      by_cases hn : n < N₀
      · exact (hb n t ht).trans (le_trans (Finset.le_sup' b
          (Finset.mem_range.mpr (hn.trans (Nat.lt_succ_self N₀)))) (le_max_right _ _))
      · obtain ⟨γ, hγ⟩ := hN₀ n (not_lt.mp hn)
        have htd : |(γ t : ℝ) - (t : ℝ)| < 1 :=
          (SkorokhodSpace.abs_coe_sub_le_timeDistortion γ ht).trans_lt
            ((SkorokhodSpace.timeDistortion_le_skorokhodCostAt x (u n) T γ).trans_lt hγ)
        have hγT : γ t ≤ T + 1 := by
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
          linarith [(abs_lt.mp htd).2, (NNReal.coe_le_coe.mpr ht : (t : ℝ) ≤ (T : ℝ))]
        have hdist : ‖x (γ t) - u n t‖ < 1 := by
          rw [← dist_eq_norm]
          exact (SkorokhodSpace.dist_le_distSupAt x (u n) γ ht).trans_lt
            ((SkorokhodSpace.distSupAt_le_skorokhodCostAt x (u n) T γ).trans_lt hγ)
        have hxγ : ‖x (γ t)‖ ≤ M₀ := hM₀ (x (γ t)) ⟨γ t, hγT, rfl⟩
        calc ‖u n t‖ = ‖x (γ t) - (x (γ t) - u n t)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x (γ t)‖ + ‖x (γ t) - u n t‖ := norm_sub_le _ _
          _ ≤ M := (by linarith : _ ≤ M₀ + 1).trans (le_max_left _ _)
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
    let F : ℕ → ℝ → ℝ := fun n t ↦ ‖u n t.toNNReal - x t.toNNReal‖ ^ p
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n ↦
      ((SkorokhodSpace.memLp_sub_Ioc (ENNReal.ofReal p) T (u n)
        x).aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    have hbound : ∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ (2 * M) ^ p := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htT : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
      have hnorm : ‖u n t.toNNReal - x t.toNNReal‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM_u n t.toNNReal htT, hM_x t.toNNReal htT])
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm hp_pos.le
    have hD_null : volume (((↑) : ℝ≥0 → ℝ) '' {t : ℝ≥0 | ¬ ContinuousAt x t}) = 0 :=
      ((countable_discontinuity_points x).image _).measure_zero volume
    have hae_notD :
        ∀ᵐ t : ℝ ∂volume, t ∉ ((↑) : ℝ≥0 → ℝ) '' {t : ℝ≥0 | ¬ ContinuousAt x t} := by
      rw [ae_iff]; simp only [not_not]; exact hD_null
    have hlim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hae_notD] with t htIoc htD
      have ht_cont : ContinuousAt x t.toNNReal := by
        by_contra hnc; exact htD ⟨t.toNNReal, hnc, Real.coe_toNNReal t htIoc.1.le⟩
      have hsub : Tendsto (fun n ↦ ‖u n t.toNNReal - x t.toNNReal‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp
          ((continuousAt_eval_of_continuousAt ht_cont).tendsto.comp hu)
      have hrpow := (continuousAt_id.rpow_const (Or.inr hp_pos.le)).tendsto.comp hsub
      simpa [F, Function.comp_def, Real.zero_rpow hp_pos.ne'] using hrpow
    have hint_tendsto : Tendsto (fun n ↦ ∫ t, F n t ∂μ) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ p) hF_meas
        (integrableOn_const measure_Ioc_lt_top.ne) hbound hlim
    simp only [integral_zero] at hint_tendsto
    have hlp_eq : (fun n ↦ SkorokhodSpace.lpDistOn p T (u n) x) =
        fun n ↦ (∫ t, F n t ∂μ) ^ (1 / p) := funext fun n ↦ by
      rw [SkorokhodSpace.lpDistOn_eq_rpow_integral hp_pos T (u n) x,
        intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
    rw [hlp_eq]
    have hrpow_inv :=
      (continuousAt_id.rpow_const (Or.inr (one_div_nonneg.mpr hp_pos.le))).tendsto.comp
        hint_tendsto
    have h0' : (0 : ℝ) ^ p⁻¹ = 0 := Real.zero_rpow (inv_ne_zero hp_pos.ne')
    simpa [Function.comp_def, one_div, h0'] using hrpow_inv
  have hhead_ev : ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range K, SkorokhodSpace.lpDistOn p ((k : ℝ≥0) + 1) (u n) x < ε / 2 :=
    (Finset.range K).eventually_all.mpr fun k _ ↦
      (hT_tendsto ((k : ℝ≥0) + 1)).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hhead_ev] with n hn
  change dist (ofSkorokhod p (u n)) (ofSkorokhod p x) < ε
  rw [dist_def, toSkorokhod_ofSkorokhod, toSkorokhod_ofSkorokhod, SkorokhodSpace.lpHalfLineDist_def]
  let f : ℕ → ℝ := fun k ↦
    min 1 (SkorokhodSpace.lpDistOn p ((k : ℝ≥0) + 1) (u n) x) / (2 : ℝ) ^ (k + 1)
  have hf_sum : Summable f := SkorokhodSpace.summable_lpHalfLineDist p (u n) x
  have hhead_le :
      ∑ k ∈ Finset.range K, f k ≤ (ε / 2) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h1 : min 1 (SkorokhodSpace.lpDistOn p ((k : ℝ≥0) + 1) (u n) x) ≤ ε / 2 :=
      (min_le_right _ _).trans (hn k hk).le
    calc f k
        = min 1 (SkorokhodSpace.lpDistOn p ((k : ℝ≥0) + 1) (u n) x) * (1 / 2 : ℝ) ^ (k + 1) := by
          simp [f, div_eq_mul_inv, inv_pow]
      _ ≤ (ε / 2) * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum_le : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 :=
    calc ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1)
        ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
          SkorokhodSpace.summable_half_pow_succ.sum_le_tsum (Finset.range K)
            (fun _ _ ↦ by positivity)
      _ = 1 := SkorokhodSpace.tsum_half_pow_succ
  have htail_le : ∑' k : ℕ, f (k + K) ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K + 1) := by
    refine (hf_sum.comp_injective (add_left_injective K)).tsum_le_tsum (fun k ↦ ?_)
      (SkorokhodSpace.summable_half_pow_succ.comp_injective (add_left_injective K))
    calc f (k + K) ≤ 1 / (2 : ℝ) ^ (k + K + 1) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + K + 1) := by simp [one_div, inv_pow]
  change ∑' k, f k < ε
  rw [← hf_sum.sum_add_tsum_nat_add K]
  linarith [hhead_le.trans (mul_le_of_le_one_right (half_pos hε).le hsum_le)]

@[fun_prop]
theorem measurable_ofSkorokhod {p : ℝ} {E : Type*} [NormedAddCommGroup E] [Fact (1 ≤ p)] :
    Measurable (ofSkorokhod p : SkorokhodSpace E → SkorokhodLp p E) :=
  continuous_ofSkorokhod.measurable

end J1Bridge

/-! ### 5. Occupation-time ratio continuity -/

section OccupationRatio

/-- Occupation-time ratio of `x : SkorokhodLp p E` in `U ⊆ E` over `[0, T]`. -/
noncomputable def occupationRatio {p : ℝ} {E : Type*} [TopologicalSpace E]
    (U : Set E) (T : ℝ) (x : SkorokhodLp p E) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, Set.indicator U (fun _ ↦ (1 : ℝ)) (x.toSkorokhod t.toNNReal)

theorem occupationRatio_def {p : ℝ} {E : Type*} [TopologicalSpace E]
    (U : Set E) (T : ℝ) (x : SkorokhodLp p E) :
    occupationRatio U T x =
      T⁻¹ * ∫ t in (0 : ℝ)..T, Set.indicator U (fun _ ↦ (1 : ℝ)) (x.toSkorokhod t.toNNReal) := by
  rfl

private lemma integrableOn_indicator_of_borel {p : ℝ} {E : Type*} [NormedAddCommGroup E]
    {U : Set E} (hUm : @MeasurableSet E (borel E) U) {T : ℝ} (z : SkorokhodLp p E) :
    IntegrableOn (fun t : ℝ ↦ U.indicator (fun _ ↦ (1 : ℝ)) (z.toSkorokhod t.toNNReal))
      (Ioc (0 : ℝ) T) := by
  let _mE : MeasurableSpace E := borel E
  have _hmE : BorelSpace E := ⟨rfl⟩
  have _hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hz_meas : Measurable (fun t : ℝ ↦ z.toSkorokhod t.toNNReal) :=
    (stronglyMeasurable_of_isRightContinuous z.toSkorokhod.isRightContinuous).measurable.comp
      continuous_real_toNNReal.measurable
  refine Integrable.of_bound
    ((measurable_const.indicator hUm).comp hz_meas).aestronglyMeasurable.restrict 1
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  by_cases hmem : z.toSkorokhod t.toNNReal ∈ U <;> simp [hmem]

/-- Local $L_p$-continuity of `occupationRatio U T` at `x` for any Borel set `U` when `x([0, T])`
stays uniformly bounded away from `∂U`. -/
theorem continuousAt_occupationRatio_of_borel {p : ℝ} {E : Type*} [NormedAddCommGroup E]
    [Fact (1 ≤ p)] {U : Set E} (hUm : @MeasurableSet E (borel E) U) {T : ℝ} (hT : 0 < T)
    {x : SkorokhodLp p E}
    (hU : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y : E,
      dist (x.toSkorokhod t.toNNReal) y < δ → (y ∈ U ↔ x.toSkorokhod t.toNNReal ∈ U)) :
    ContinuousAt (occupationRatio U T) x := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hU
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  obtain ⟨N, hN⟩ := exists_nat_ge T.toNNReal
  have hTN : T.toNNReal ≤ (N : ℝ≥0) + 1 := hN.trans (le_add_right le_rfl)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := T⁻¹ * (1 / δ ^ p)
  have hC_pos : 0 < C := by positivity
  let η : ℝ := min ((1 / 2 : ℝ) ^ (N + 2)) ((ε / (2 * C)) ^ (1 / p) / (2 : ℝ) ^ (N + 1))
  have hη_pos : 0 < η := by positivity
  filter_upwards [Metric.ball_mem_nhds x hη_pos] with y hy
  rw [Metric.mem_ball, dist_eq] at hy
  have hterm_le : min 1 (SkorokhodSpace.lpDistOn p ((N : ℝ≥0) + 1) y.toSkorokhod x.toSkorokhod) ≤
      SkorokhodSpace.lpHalfLineDist p y.toSkorokhod x.toSkorokhod * (2 : ℝ) ^ (N + 1) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (N + 1))).mp
      ((SkorokhodSpace.summable_lpHalfLineDist p y.toSkorokhod x.toSkorokhod).le_tsum N
        fun _ _ ↦ div_nonneg (le_min zero_le_one (SkorokhodSpace.lpDistOn_nonneg _ _ _ _))
          (by positivity))
  have hmin_lt : min 1 (SkorokhodSpace.lpDistOn p ((N : ℝ≥0) + 1) y.toSkorokhod x.toSkorokhod) <
      (2 : ℝ) ^ (N + 1) * η :=
    hterm_le.trans_lt (by rw [mul_comm]; exact mul_lt_mul_of_pos_left hy (by positivity))
  have h2pow : (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 2) = 1 / 2 := by
    rw [pow_succ (1 / 2 : ℝ) (N + 1), ← mul_assoc, ← mul_pow,
      mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), one_pow, one_mul]
  have hmin_lt_one :
      min 1 (SkorokhodSpace.lpDistOn p ((N : ℝ≥0) + 1) y.toSkorokhod x.toSkorokhod) < 1 :=
    hmin_lt.trans_le ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      (by linarith [h2pow]))
  have hlpN_lt : SkorokhodSpace.lpDistOn p ((N : ℝ≥0) + 1) y.toSkorokhod x.toSkorokhod <
      (2 : ℝ) ^ (N + 1) * η := by
    rcases le_or_gt 1 (SkorokhodSpace.lpDistOn p ((N : ℝ≥0) + 1) y.toSkorokhod x.toSkorokhod) with
      hle | hlt
    · exfalso; rw [min_eq_left hle] at hmin_lt_one; exact lt_irrefl _ hmin_lt_one
    · rwa [min_eq_right hlt.le] at hmin_lt
  have hlpT_le : SkorokhodSpace.lpDistOn p T.toNNReal y.toSkorokhod x.toSkorokhod ≤
      (ε / (2 * C)) ^ (1 / p) :=
    ((SkorokhodSpace.lpDistOn_mono p hTN y.toSkorokhod x.toSkorokhod).trans_lt hlpN_lt).le.trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
  let fx : ℝ → ℝ := fun t ↦ U.indicator (fun _ ↦ (1 : ℝ)) (x.toSkorokhod t.toNNReal)
  let fy : ℝ → ℝ := fun t ↦ U.indicator (fun _ ↦ (1 : ℝ)) (y.toSkorokhod t.toNNReal)
  have hfx_int : IntegrableOn fx (Ioc (0 : ℝ) T) :=
    integrableOn_indicator_of_borel hUm (T := T) x
  have hfy_int : IntegrableOn fy (Ioc (0 : ℝ) T) :=
    integrableOn_indicator_of_borel hUm (T := T) y
  have h_pt : ∀ t ∈ Ioc (0 : ℝ) T,
      |fy t - fx t| ≤ (1 / δ ^ p) * ‖y.toSkorokhod t.toNNReal - x.toSkorokhod t.toNNReal‖ ^ p := by
    intro t ht
    by_cases hnear : dist (x.toSkorokhod t.toNNReal) (y.toSkorokhod t.toNNReal) < δ
    · have hiff := hδ t (Ioc_subset_Icc_self ht) (y.toSkorokhod t.toNNReal) hnear
      have heq : fy t = fx t := by
        by_cases hxU : x.toSkorokhod t.toNNReal ∈ U
        · simp [fx, fy, hxU, hiff.mpr hxU]
        · simp [fx, fy, hxU, mt hiff.mp hxU]
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) p)
    · have hfar : δ ≤ ‖y.toSkorokhod t.toNNReal - x.toSkorokhod t.toNNReal‖ := by
        rw [← dist_eq_norm, dist_comm]; exact not_lt.mp hnear
      have hdiff_le : |fy t - fx t| ≤ 1 := by
        by_cases hxU : x.toSkorokhod t.toNNReal ∈ U <;>
          by_cases hyU : y.toSkorokhod t.toNNReal ∈ U <;> simp [fx, fy, hxU, hyU]
      calc |fy t - fx t| ≤ 1 := hdiff_le
        _ = (1 / δ ^ p) * δ ^ p := by field_simp
        _ ≤ (1 / δ ^ p) * ‖y.toSkorokhod t.toNNReal - x.toSkorokhod t.toNNReal‖ ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ_pos.le hfar hp_pos.le) (by positivity)
  have hrpow_int : IntegrableOn
      (fun t : ℝ ↦ (1 / δ ^ p) * ‖y.toSkorokhod t.toNNReal - x.toSkorokhod t.toNNReal‖ ^ p)
      (Ioc (0 : ℝ) T) := by
    have heq_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ ‖y.toSkorokhod t.toNNReal - x.toSkorokhod t.toNNReal‖ ^ p)
        (volume.restrict (Ioc (0 : ℝ) T)) := by
      rw [← heq_coe]
      exact ((SkorokhodSpace.memLp_sub_Ioc (ENNReal.ofReal p) T.toNNReal y.toSkorokhod
        x.toSkorokhod).aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    obtain ⟨B, _, hB⟩ := (SkorokhodSpace.isBounded_image_Iic
      (y.toSkorokhod - x.toSkorokhod) T.toNNReal).exists_pos_norm_le
    refine (Integrable.of_bound hmeas (B ^ p) (ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht ↦ ?_)).const_mul (1 / δ ^ p)
    have hnorm : ‖y.toSkorokhod t.toNNReal - x.toSkorokhod t.toNNReal‖ ≤ B := by
      simpa [SkorokhodSpace.sub_apply] using hB ((y.toSkorokhod - x.toSkorokhod) t.toNNReal)
        ⟨t.toNNReal, Real.toNNReal_mono ht.2, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm hp_pos.le
  have h_int_le : |(∫ t in (0 : ℝ)..T, fy t) - ∫ t in (0 : ℝ)..T, fx t| ≤
      (1 / δ ^ p) * (SkorokhodSpace.lpDistOn p T.toNNReal y.toSkorokhod x.toSkorokhod) ^ p := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    change |(∫ t in Ioc (0 : ℝ) T, fy t) - ∫ t in Ioc (0 : ℝ) T, fx t| ≤ _
    rw [← integral_sub hfy_int hfx_int]
    calc |∫ t in Ioc (0 : ℝ) T, (fy t - fx t)|
        ≤ ∫ t in Ioc (0 : ℝ) T, |fy t - fx t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioc (0 : ℝ) T,
            (1 / δ ^ p) * ‖y.toSkorokhod t.toNNReal - x.toSkorokhod t.toNNReal‖ ^ p :=
          integral_mono_ae (hfy_int.sub hfx_int).abs hrpow_int
            (ae_restrict_of_forall_mem measurableSet_Ioc h_pt)
      _ = (1 / δ ^ p) * (SkorokhodSpace.lpDistOn p T.toNNReal y.toSkorokhod x.toSkorokhod) ^ p := by
          rw [integral_const_mul]
          congr 1
          have heq_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
          rw [SkorokhodSpace.lpDistOn_eq_rpow_integral hp_pos T.toNNReal
              y.toSkorokhod x.toSkorokhod,
            heq_coe, intervalIntegral.integral_of_le hT.le, ← Real.rpow_mul
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rw [Real.dist_eq, occupationRatio_def, occupationRatio_def, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hT)]
  change T⁻¹ * |(∫ t in (0 : ℝ)..T, fy t) - ∫ t in (0 : ℝ)..T, fx t| < ε
  calc T⁻¹ * |(∫ t in (0 : ℝ)..T, fy t) - ∫ t in (0 : ℝ)..T, fx t|
      ≤ C * (SkorokhodSpace.lpDistOn p T.toNNReal y.toSkorokhod x.toSkorokhod) ^ p := by
        simpa [C, mul_assoc] using mul_le_mul_of_nonneg_left h_int_le (inv_pos.mpr hT).le
    _ ≤ C * ((ε / (2 * C)) ^ (1 / p)) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (SkorokhodSpace.lpDistOn_nonneg _ _ _ _) hlpT_le hp_pos.le) hC_pos.le
    _ = ε / 2 := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        field_simp
    _ < ε := half_lt_self hε

/-- Local $L_p$-continuity of `occupationRatio U T` at `x` for any measurable set `U` in a
normed Borel space when `x([0, T])` stays uniformly away from `∂U`. -/
theorem continuousAt_occupationRatio {p : ℝ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ p)] {U : Set E} (hUm : MeasurableSet U)
    {T : ℝ} (hT : 0 < T) {x : SkorokhodLp p E}
    (hU : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y : E,
      dist (x.toSkorokhod t.toNNReal) y < δ → (y ∈ U ↔ x.toSkorokhod t.toNNReal ∈ U)) :
    ContinuousAt (occupationRatio U T) x :=
  continuousAt_occupationRatio_of_borel (BorelSpace.measurable_eq (α := E) ▸ hUm) hT hU

/-- Local $L_p$-continuity of `occupationRatio U T` at `x` for any open set `U`. -/
theorem continuousAt_occupationRatio_of_isOpen {p : ℝ} {E : Type*} [NormedAddCommGroup E]
    [Fact (1 ≤ p)] {U : Set E} (hU_open : IsOpen U) {T : ℝ} (hT : 0 < T) {x : SkorokhodLp p E}
    (hU : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y : E,
      dist (x.toSkorokhod t.toNNReal) y < δ → (y ∈ U ↔ x.toSkorokhod t.toNNReal ∈ U)) :
    ContinuousAt (occupationRatio U T) x :=
  continuousAt_occupationRatio_of_borel (MeasurableSpace.measurableSet_generateFrom hU_open) hT hU

/-- Local $L_p$-continuity of `occupationRatio U T` at `x` for any closed set `U`. -/
theorem continuousAt_occupationRatio_of_isClosed {p : ℝ} {E : Type*} [NormedAddCommGroup E]
    [Fact (1 ≤ p)] {U : Set E} (hU_closed : IsClosed U) {T : ℝ} (hT : 0 < T) {x : SkorokhodLp p E}
    (hU : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y : E,
      dist (x.toSkorokhod t.toNNReal) y < δ → (y ∈ U ↔ x.toSkorokhod t.toNNReal ∈ U)) :
    ContinuousAt (occupationRatio U T) x :=
  continuousAt_occupationRatio_of_borel
    (compl_compl U ▸ (MeasurableSpace.measurableSet_generateFrom hU_closed.isOpen_compl).compl)
    hT hU

end OccupationRatio

end SkorokhodLp

/-! ### 6. Finite-horizon cutoff transfer of convergence in distribution -/

section WeakConvergenceTransfer

private lemma riemann_sum_approx_unit {R : Type*} [TopologicalSpace R] [MeasurableSpace R]
    [OpensMeasurableSpace R] {φ : R → ℝ} (hφ_cont : Continuous φ)
    (hφ_01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {m : ℕ} (hm_pos : (0 : ℝ) < m)
    (ν : Measure R) [IsProbabilityMeasure ν] :
    (∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * ν.real {x | (k : ℝ) / m ≤ φ x}) ≤ ∫ x, φ x ∂ν ∧
      ∫ x, φ x ∂ν ≤
        1 / (m : ℝ) + ∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * ν.real {x | (k : ℝ) / m ≤ φ x} := by
  let S : R → ℝ := fun x ↦
    ∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * ({y | (k : ℝ) / m ≤ φ y}).indicator (fun _ ↦ 1) x
  have hS_bd : ∀ x : R, S x ≤ φ x ∧ φ x ≤ 1 / (m : ℝ) + S x := fun x ↦ by
    let j : ℕ := ⌊(m : ℝ) * φ x⌋₊
    have hj_le : j ≤ m := Nat.floor_le_of_le
      ((mul_le_mul_of_nonneg_left (hφ_01 x).2 hm_pos.le).trans_eq (mul_one _))
    have hj1 : (j : ℝ) ≤ (m : ℝ) * φ x := Nat.floor_le (mul_nonneg hm_pos.le (hφ_01 x).1)
    have hj2 : (m : ℝ) * φ x < (j : ℝ) + 1 := Nat.lt_floor_add_one ((m : ℝ) * φ x)
    have hS_eq : S x = (j : ℝ) / (m : ℝ) := by
      have h_if : ∀ k ∈ Finset.Icc 1 m,
          ({y | (k : ℝ) / m ≤ φ y}).indicator (fun _ ↦ (1 : ℝ)) x =
            if k ≤ j then (1 : ℝ) else 0 := fun k _ ↦ by
        have hk_iff : (k : ℝ) / m ≤ φ x ↔ k ≤ j := by
          rw [div_le_iff₀ hm_pos, mul_comm (φ x) m]
          exact (Nat.le_floor_iff (mul_nonneg hm_pos.le (hφ_01 x).1)).symm
        by_cases hk : k ≤ j <;> simp [hk, hk_iff]
      have hfilt : (Finset.Icc 1 m).filter (· ≤ j) = Finset.Icc 1 j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      calc S x = (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 m,
            ({y | (k : ℝ) / m ≤ φ y}).indicator (fun _ ↦ (1 : ℝ)) x := by
            simp only [S, Finset.mul_sum]
        _ = (1 / (m : ℝ)) * (j : ℝ) := by
            rw [Finset.sum_congr rfl h_if, Finset.sum_boole, hfilt, Nat.card_Icc]; simp
        _ = (j : ℝ) / (m : ℝ) := by ring
    rw [hS_eq]
    exact ⟨(div_le_iff₀ hm_pos).mpr (by linarith),
      (add_div 1 (j : ℝ) (m : ℝ)) ▸ (le_div_iff₀ hm_pos).mpr (by linarith)⟩
  have hSk : ∀ k, Integrable
      (fun x ↦ (1 / (m : ℝ)) * ({y | (k : ℝ) / m ≤ φ y}).indicator (fun _ ↦ (1 : ℝ)) x) ν :=
    fun k ↦ ((integrable_const (1 : ℝ)).indicator
      (isClosed_le continuous_const hφ_cont).measurableSet).const_mul _
  have hS_int : Integrable S ν := integrable_finsetSum (Finset.Icc 1 m) fun k _ ↦ hSk k
  have hφ_int : Integrable φ ν := Integrable.of_bound hφ_cont.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hφ_01 x).1], (hφ_01 x).2⟩)
  have h_int_S : ∫ x, S x ∂ν =
      ∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * ν.real {x | (k : ℝ) / m ≤ φ x} := by
    simp only [S, integral_finsetSum (Finset.Icc 1 m) fun k _ ↦ hSk k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul,
      integral_indicator (isClosed_le continuous_const hφ_cont).measurableSet,
      setIntegral_const, smul_eq_mul, mul_one]
  rw [← h_int_S]
  refine ⟨integral_mono hS_int hφ_int fun x ↦ (hS_bd x).1, ?_⟩
  refine (integral_mono hφ_int ((integrable_const _).add hS_int) fun x ↦ (hS_bd x).2).trans_eq ?_
  have h_univ : ν.real Set.univ = 1 := by simp [measureReal_def, measure_univ]
  change ∫ x, (1 / (m : ℝ) + S x) ∂ν = 1 / (m : ℝ) + ∫ x, S x ∂ν
  rw [integral_add (integrable_const _) hS_int, integral_const, h_univ, smul_eq_mul, one_mul]

private lemma eventually_measureReal_le_of_limsup_le {ι R : Type*} [MeasurableSpace R]
    {l : Filter ι} {μs : ι → ProbabilityMeasure R} {μ : ProbabilityMeasure R}
    {K : Set R} (h_ls : l.limsup (fun i ↦ (μs i : Measure R) K) ≤ (μ : Measure R) K)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, (μs i : Measure R).real K ≤ (μ : Measure R).real K + r := by
  have hlt : l.limsup (fun i ↦ (μs i : Measure R) K) <
      (μ : Measure R) K + ENNReal.ofReal r :=
    h_ls.trans_lt (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hr).ne')
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hi.le
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le] at hle

private lemma tendsto_probabilityMeasure_of_forall_isClosed_limsup_le
    {ι R : Type*} [TopologicalSpace R] [MeasurableSpace R] [OpensMeasurableSpace R]
    {l : Filter ι} {μs : ι → ProbabilityMeasure R} {μ : ProbabilityMeasure R}
    (h : ∀ F : Set R, IsClosed F → l.limsup (fun i ↦ (μs i : Measure R) F) ≤ (μ : Measure R) F) :
    Tendsto μs l (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖g‖ + 1
  have hM_pos : 0 < M := by positivity
  have hg_le : ∀ x : R, |g x| ≤ M := fun x ↦ by
    have hn := g.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hn
    dsimp only [M]; linarith
  let hfun : R → ℝ := fun x ↦ (g x + M) / (2 * M)
  have hh_cont : Continuous hfun := (g.continuous.add continuous_const).div_const (2 * M)
  have hh1_cont : Continuous (fun x ↦ (1 : ℝ) - hfun x) := continuous_const.sub hh_cont
  have hh_01 : ∀ x : R, 0 ≤ hfun x ∧ hfun x ≤ 1 := fun x ↦ by
    have hbd := abs_le.mp (hg_le x)
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_lt : 1 / (m : ℝ) < δ / 3 := by simpa [m] using hn
  let F : ℕ → Set R := fun k ↦ {x : R | (k : ℝ) / m ≤ hfun x}
  let G : ℕ → Set R := fun k ↦ {x : R | (k : ℝ) / m ≤ 1 - hfun x}
  have hev_F : ∀ k ∈ Finset.Icc 1 m,
      ∀ᶠ i in l, (μs i : Measure R).real (F k) ≤ (μ : Measure R).real (F k) + δ / 3 := fun k _ ↦
    eventually_measureReal_le_of_limsup_le
      (h (F k) (isClosed_le continuous_const hh_cont)) (by positivity)
  have hev_G : ∀ k ∈ Finset.Icc 1 m,
      ∀ᶠ i in l, (μs i : Measure R).real (G k) ≤ (μ : Measure R).real (G k) + δ / 3 := fun k _ ↦
    eventually_measureReal_le_of_limsup_le
      (h (G k) (isClosed_le continuous_const hh1_cont)) (by positivity)
  filter_upwards [(Finset.Icc 1 m).eventually_all.mpr hev_F,
    (Finset.Icc 1 m).eventually_all.mpr hev_G] with i hiF hiG
  have h_sum_half : ∑ _k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * (δ / 3) = δ / 3 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hsum_step : ∀ (K : ℕ → Set R),
      (∀ k ∈ Finset.Icc 1 m,
        (μs i : Measure R).real (K k) ≤ (μ : Measure R).real (K k) + δ / 3) →
      (∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * (μs i : Measure R).real (K k)) ≤
        (∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * (μ : Measure R).real (K k)) + δ / 3 :=
      fun K hK ↦ by
    calc ∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * (μs i : Measure R).real (K k)
        ≤ ∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * ((μ : Measure R).real (K k) + δ / 3) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hK k hk) (by positivity)
      _ = (∑ k ∈ Finset.Icc 1 m, (1 / (m : ℝ)) * (μ : Measure R).real (K k)) + δ / 3 := by
          simp_rw [mul_add, Finset.sum_add_distrib, h_sum_half]
  have h1 := riemann_sum_approx_unit hh_cont hh_01 hm_pos (μs i : Measure R)
  have h2 := riemann_sum_approx_unit hh_cont hh_01 hm_pos (μ : Measure R)
  have h3 := riemann_sum_approx_unit hh1_cont
    (fun x ↦ ⟨by linarith [(hh_01 x).2], by linarith [(hh_01 x).1]⟩) hm_pos (μs i : Measure R)
  have h4 := riemann_sum_approx_unit hh1_cont
    (fun x ↦ ⟨by linarith [(hh_01 x).2], by linarith [(hh_01 x).1]⟩) hm_pos (μ : Measure R)
  have hh_int : ∀ ν : Measure R, [IsProbabilityMeasure ν] → Integrable hfun ν := fun ν _ ↦
    Integrable.of_bound hh_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hh_01 x).1], (hh_01 x).2⟩)
  have h_univ (ν : Measure R) [IsProbabilityMeasure ν] : ν.real Set.univ = 1 := by
    simp [measureReal_def, measure_univ]
  have h_compl (ν : Measure R) [IsProbabilityMeasure ν] :
      ∫ x, (1 - hfun x) ∂ν = 1 - ∫ x, hfun x ∂ν := by
    rw [integral_sub (integrable_const _) (hh_int ν), integral_const, h_univ ν,
      smul_eq_mul, mul_one]
  have h_upper : ∫ x, hfun x ∂(μs i : Measure R) < ∫ x, hfun x ∂(μ : Measure R) + δ := by
    linarith [h1.2, h2.1, hsum_step F hiF]
  have h_lower : ∫ x, hfun x ∂(μ : Measure R) - δ < ∫ x, hfun x ∂(μs i : Measure R) := by
    linarith [h3.2, h4.1, hsum_step G hiG, h_compl (μs i : Measure R), h_compl (μ : Measure R)]
  have h_dist_h : |∫ x, hfun x ∂(μs i : Measure R) - ∫ x, hfun x ∂(μ : Measure R)| < δ :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have h_rel (ν : Measure R) [IsProbabilityMeasure ν] :
      ∫ x, hfun x ∂ν = (∫ x, g x ∂ν + M) / (2 * M) := by
    simp only [hfun]
    rw [integral_div, integral_add (g.integrable ν) (integrable_const _), integral_const,
      h_univ ν, smul_eq_mul, one_mul]
  rw [h_rel (μs i : Measure R), h_rel (μ : Measure R)] at h_dist_h
  have h_eq : (∫ x, g x ∂(μs i : Measure R) + M) / (2 * M) -
      (∫ x, g x ∂(μ : Measure R) + M) / (2 * M) =
      (∫ x, g x ∂(μs i : Measure R) - ∫ x, g x ∂(μ : Measure R)) / (2 * M) := by ring
  rw [h_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * M),
    div_lt_iff₀ (by positivity)] at h_dist_h
  have h_cancel : δ * (2 * M) = ε := by dsimp only [δ]; field_simp
  rw [Real.dist_eq]; linarith

/-- **Finite-horizon cutoff transfer in `SkorokhodLp`**: if `cutoffZero N (X i)` converges in
distribution to `cutoffZero N Y` in `SkorokhodLp p E` for all `N ≥ 1`, then `X i` converges in
distribution to `Y` in `SkorokhodLp p E`. -/
theorem tendstoInDistribution_skorokhodLp_of_cutoffZero
    {p : ℝ} [Fact (1 ≤ p)] {E : Type*} [NormedAddCommGroup E]
    {ι Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {m' : MeasurableSpace Ω'} {l : Filter ι}
    {X : (i : ι) → Ω i → SkorokhodSpace E} {Y : Ω' → SkorokhodSpace E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : ∀ N : ℕ, 1 ≤ N →
      TendstoInDistribution
        (fun i ω ↦ SkorokhodLp.ofSkorokhod p (SkorokhodSpace.cutoffZero N (X i ω)))
        l (fun ω' ↦ SkorokhodLp.ofSkorokhod p (SkorokhodSpace.cutoffZero N (Y ω'))) μ μ') :
    TendstoInDistribution (fun i ω ↦ SkorokhodLp.ofSkorokhod p (X i ω)) l
      (fun ω' ↦ SkorokhodLp.ofSkorokhod p (Y ω')) μ μ' := by
  let Xlp : (i : ι) → Ω i → SkorokhodLp p E := fun i ω ↦ SkorokhodLp.ofSkorokhod p (X i ω)
  let Ylp : Ω' → SkorokhodLp p E := fun ω' ↦ SkorokhodLp.ofSkorokhod p (Y ω')
  let XN : ℕ → (i : ι) → Ω i → SkorokhodLp p E :=
    fun N i ω ↦ SkorokhodLp.ofSkorokhod p (SkorokhodSpace.cutoffZero N (X i ω))
  let YN : ℕ → Ω' → SkorokhodLp p E :=
    fun N ω' ↦ SkorokhodLp.ofSkorokhod p (SkorokhodSpace.cutoffZero N (Y ω'))
  have h_tend_half : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hX_ae : ∀ i, AEMeasurable (Xlp i) (μ i) := fun i ↦ by
    refine aemeasurable_of_tendsto_metrizable_ae'
      (fun N ↦ (h (N + 1) (Nat.succ_pos N)).forall_aemeasurable i) (Eventually.of_forall fun ω ↦ ?_)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_)
      h_tend_half)
    simpa [XN, Xlp] using SkorokhodSpace.lpHalfLineDist_cutoffZero_le p (N + 1) (X i ω)
  have hY_ae : AEMeasurable Ylp μ' := by
    refine aemeasurable_of_tendsto_metrizable_ae'
      (fun N ↦ (h (N + 1) (Nat.succ_pos N)).aemeasurable_limit) (Eventually.of_forall fun ω' ↦ ?_)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_)
      h_tend_half)
    simpa [YN, Ylp] using SkorokhodSpace.lpHalfLineDist_cutoffZero_le p (N + 1) (Y ω')
  refine ⟨hX_ae, hY_ae, ?_⟩
  let μs : ι → ProbabilityMeasure (SkorokhodLp p E) := fun i ↦
    ⟨(μ i).map (Xlp i),
      ⟨by rw [Measure.map_apply_of_aemeasurable (hX_ae i) MeasurableSet.univ]; simp⟩⟩
  let ν : ProbabilityMeasure (SkorokhodLp p E) :=
    ⟨μ'.map Ylp, ⟨by rw [Measure.map_apply_of_aemeasurable hY_ae MeasurableSet.univ]; simp⟩⟩
  change Tendsto μs l (𝓝 ν)
  refine tendsto_probabilityMeasure_of_forall_isClosed_limsup_le fun F hF ↦ ?_
  have hN_le : ∀ N : ℕ, 1 ≤ N →
      l.limsup (fun i ↦ (μs i : Measure (SkorokhodLp p E)) F) ≤
        (ν : Measure (SkorokhodLp p E)) (cthickening (2 * (1 / 2 : ℝ) ^ N) F) := fun N hN ↦ by
    let r : ℝ := (1 / 2 : ℝ) ^ N
    have hr_nonneg : 0 ≤ r := by positivity
    have h_ev_i : ∀ i, (μ i).map (Xlp i) F ≤ (μ i).map (XN N i) (cthickening r F) := fun i ↦ by
      rw [Measure.map_apply_of_aemeasurable (hX_ae i) hF.measurableSet,
        Measure.map_apply_of_aemeasurable ((h N hN).forall_aemeasurable i)
          isClosed_cthickening.measurableSet]
      refine measure_mono fun ω hω ↦ ?_
      have hdist : dist (XN N i ω) (Xlp i ω) ≤ r :=
        SkorokhodSpace.lpHalfLineDist_cutoffZero_le p N (X i ω)
      rw [mem_preimage, mem_cthickening_iff]
      exact (infEDist_le_edist_of_mem (mem_preimage.mp hω)).trans
        (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist)
    have h_port := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (h N hN).tendsto
      (isClosed_cthickening (α := SkorokhodLp p E) (δ := r) (E := F))
    have h_rhs : μ'.map (YN N) (cthickening r F) ≤
        (ν : Measure (SkorokhodLp p E)) (cthickening (2 * r) F) := by
      change μ'.map (YN N) (cthickening r F) ≤ μ'.map Ylp (cthickening (2 * r) F)
      rw [Measure.map_apply_of_aemeasurable (h N hN).aemeasurable_limit
          isClosed_cthickening.measurableSet,
        Measure.map_apply_of_aemeasurable hY_ae isClosed_cthickening.measurableSet]
      refine measure_mono fun ω' hω' ↦ ?_
      have hdist : dist (Ylp ω') (YN N ω') ≤ r := by
        rw [dist_comm]; exact SkorokhodSpace.lpHalfLineDist_cutoffZero_le p N (Y ω')
      rw [mem_preimage, mem_cthickening_iff] at hω' ⊢
      calc infEDist (Ylp ω') F ≤ edist (Ylp ω') (YN N ω') + infEDist (YN N ω') F :=
            infEDist_le_edist_add_infEDist
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
            gcongr; rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist
        _ = ENNReal.ofReal (2 * r) := by
            rw [← ENNReal.ofReal_add hr_nonneg hr_nonneg, two_mul]
    exact (limsup_le_limsup (Eventually.of_forall h_ev_i)).trans (h_port.trans h_rhs)
  have h_radius_tend : Tendsto (fun N : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul h_tend_half)
      (Eventually.of_forall fun N ↦ mem_Ioi.mpr (by positivity))
  have h_cthick_tend :
      Tendsto (fun N : ℕ ↦
          (ν : Measure (SkorokhodLp p E)) (cthickening (2 * (1 / 2 : ℝ) ^ (N + 1)) F))
        atTop (𝓝 ((ν : Measure (SkorokhodLp p E)) F)) := by
    simpa only [hF.closure_eq, Function.comp_def] using
      (tendsto_measure_cthickening_closure (ν : Measure (SkorokhodLp p E)) F).comp h_radius_tend
  exact ge_of_tendsto h_cthick_tend
    (Eventually.of_forall fun N ↦ hN_le (N + 1) (Nat.succ_pos N))

end WeakConvergenceTransfer

/-! ### 7. Non-vacuity witnesses on $\mathbb{R}$ -/

section Witnesses

namespace SkorokhodSpace

/-- The canonical step path $\mathbf{1}_{[1, \infty)}$ in `SkorokhodSpace ℝ`. -/
noncomputable def indicatorIciOne : SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, isCadlag_indicator_Ici_one⟩

@[simp]
theorem indicatorIciOne_apply (t : ℝ≥0) :
    indicatorIciOne t = if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0 := by
  rfl

private lemma lpDistOn_step_sub_rpow {p : ℝ} (hp : 0 < p) {T₀ T : ℝ≥0} (hT : T₀ ≤ T)
    {x y : SkorokhodSpace ℝ} (h0 : ∀ t < T₀, x t = y t)
    (h1 : ∀ t, T₀ ≤ t → ‖x t - y t‖ = 1) :
    lpDistOn p T x y = ((T : ℝ) - (T₀ : ℝ)) ^ (1 / p) := by
  rw [lpDistOn_eq_rpow_integral hp T x y]
  have hT_coe : (T₀ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hT
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ ‖x t.toNNReal - y t.toNNReal‖ ^ p) volume a b := fun a b ↦ by
    have h_on : ∀ c d : ℝ, IntegrableOn
        (fun t : ℝ ↦ ‖x t.toNNReal - y t.toNNReal‖ ^ p) (Ioc c d) := fun c d ↦ by
      have : IsFiniteMeasure (volume.restrict (Ioc c d)) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      obtain ⟨B, _, hB⟩ := (isBounded_image_Iic (x - y) d.toNNReal).exists_pos_norm_le
      refine Integrable.of_bound ((((stronglyMeasurable_of_isRightContinuous
        (x - y).isRightContinuous).comp_measurable continuous_real_toNNReal.measurable)
        |>.aestronglyMeasurable.restrict.norm.aemeasurable.pow_const p).aestronglyMeasurable)
        (B ^ p) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      have hnorm : ‖x t.toNNReal - y t.toNNReal‖ ≤ B := by
        simpa [sub_apply] using hB ((x - y) t.toNNReal) ⟨t.toNNReal, Real.toNNReal_mono ht.2, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm hp.le
    exact ⟨h_on a b, h_on b a⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 T₀) (hint (T₀ : ℝ) (T : ℝ))
  have ha : ∫ t in (0 : ℝ)..(T₀ : ℝ), ‖x t.toNNReal - y t.toNNReal‖ ^ p = 0 := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T₀)]
    have hae : (fun t : ℝ ↦ ‖x t.toNNReal - y t.toNNReal‖ ^ p)
        =ᵐ[volume.restrict (Ioc (0 : ℝ) T₀)] fun _ ↦ (0 : ℝ) := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (T₀ : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hne_t
      have hlt : t.toNNReal < T₀ := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.1.le]; exact lt_of_le_of_ne ht.2 hne_t
      simp [h0 t.toNNReal hlt, Real.zero_rpow hp.ne']
    rw [integral_congr_ae hae, integral_zero]
  have hb : ∫ t in (T₀ : ℝ)..(T : ℝ), ‖x t.toNNReal - y t.toNNReal‖ ^ p = (T : ℝ) - T₀ := by
    rw [intervalIntegral.integral_of_le hT_coe]
    have hae : (fun t : ℝ ↦ ‖x t.toNNReal - y t.toNNReal‖ ^ p)
        =ᵐ[volume.restrict (Ioc (T₀ : ℝ) T)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hle : T₀ ≤ t.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ((NNReal.coe_nonneg T₀).trans ht.1.le)]
        exact ht.1.le
      simp [h1 t.toNNReal hle]
    rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioc_of_le hT_coe, smul_eq_mul,
      mul_one]
  congr 1; rw [← hsplit, ha, hb, zero_add]

/-- On `[0, T]` with `T ≤ 1`, `lpDistOn p T 0 indicatorIciOne = 0`. -/
theorem lpDistOn_zero_indicatorIciOne_of_le_one {p : ℝ} (hp : 0 < p) {T : ℝ≥0} (hT : T ≤ 1) :
    lpDistOn p T (0 : SkorokhodSpace ℝ) indicatorIciOne = 0 :=
  (lpDistOn_eq_zero_iff hp T 0 indicatorIciOne).mpr fun t ht ↦ by
    simp [not_le.mpr (lt_of_lt_of_le ht hT)]

/-- For `1 ≤ T` and `0 < p`, `lpDistOn p T 0 indicatorIciOne = (T - 1) ^ (1 / p)`. -/
theorem lpDistOn_zero_indicatorIciOne_of_one_le {p : ℝ} (hp : 0 < p) {T : ℝ≥0} (hT : 1 ≤ T) :
    lpDistOn p T (0 : SkorokhodSpace ℝ) indicatorIciOne = ((T : ℝ) - 1) ^ (1 / p) :=
  lpDistOn_step_sub_rpow hp hT
    (fun t ht ↦ by simp [not_le.mpr ht]) (fun t ht ↦ by simp [ht])

/-- For every `0 < p`, `lpHalfLineDist p 0 indicatorIciOne = 1 / 2`. -/
theorem lpHalfLineDist_zero_indicatorIciOne {p : ℝ} (hp : 0 < p) :
    lpHalfLineDist p (0 : SkorokhodSpace ℝ) indicatorIciOne = 1 / 2 := by
  rw [lpHalfLineDist_def]
  let f : ℕ → ℝ := fun k ↦
    min 1 (lpDistOn p ((k : ℝ≥0) + 1) (0 : SkorokhodSpace ℝ) indicatorIciOne) /
      (2 : ℝ) ^ (k + 1)
  have hf_sum : Summable f := summable_lpHalfLineDist p 0 indicatorIciOne
  have hf0 : f 0 = 0 := by simp [f, lpDistOn_zero_indicatorIciOne_of_le_one hp le_rfl]
  have htail : ∀ m : ℕ, f (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    have hk1 : (1 : ℝ≥0) ≤ ((m + 1 : ℕ) : ℝ≥0) + 1 := by exact_mod_cast (by omega : 1 ≤ m + 2)
    have hdist :
        lpDistOn p (((m + 1 : ℕ) : ℝ≥0) + 1) (0 : SkorokhodSpace ℝ) indicatorIciOne =
          ((m : ℝ) + 1) ^ (1 / p) := by
      rw [lpDistOn_zero_indicatorIciOne_of_one_le hp hk1]; congr 1; push_cast; ring
    have hge1 : 1 ≤ ((m : ℝ) + 1) ^ (1 / p) := Real.one_le_rpow (by linarith) (by positivity)
    calc f (m + 1) = min 1 (((m : ℝ) + 1) ^ (1 / p)) / (2 : ℝ) ^ (m + 2) := by
          simp only [f, hdist]
      _ = 1 / (2 : ℝ) ^ (m + 2) := by rw [min_eq_left hge1]
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
          rw [one_div, one_div, inv_pow, pow_succ']; ring
  change ∑' k, f k = 1 / 2
  rw [← hf_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hf0, zero_add]
  simp_rw [htail]; rw [tsum_mul_left, tsum_half_pow_succ, mul_one]

/-- Sharpness witness for `lpHalfLineDist_cutoffZero_le` at `N = 2`. -/
theorem lpHalfLineDist_cutoffZero_two_indicatorIciOne {p : ℝ} (hp : 0 < p) :
    lpHalfLineDist p (cutoffZero 2 indicatorIciOne) indicatorIciOne = (1 / 2 : ℝ) ^ 2 := by
  rw [lpHalfLineDist_def]
  let f : ℕ → ℝ := fun k ↦
    min 1 (lpDistOn p ((k : ℝ≥0) + 1) (cutoffZero 2 indicatorIciOne) indicatorIciOne) /
      (2 : ℝ) ^ (k + 1)
  have hf_sum : Summable f :=
    summable_lpHalfLineDist p (cutoffZero 2 indicatorIciOne) indicatorIciOne
  have hhead : ∑ k ∈ Finset.range 2, f k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hk2 : (k : ℝ≥0) + 1 ≤ 2 := by exact_mod_cast Finset.mem_range.mp hk
    simp [f, lpDistOn_cutoffZero_self p hk2 indicatorIciOne]
  have htail : ∀ m : ℕ, f (m + 2) = (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    have hT : (2 : ℝ≥0) ≤ ((m + 2 : ℕ) : ℝ≥0) + 1 := by exact_mod_cast (by omega : 2 ≤ m + 3)
    have hdist :
        lpDistOn p (((m + 2 : ℕ) : ℝ≥0) + 1) (cutoffZero 2 indicatorIciOne) indicatorIciOne =
          ((m : ℝ) + 1) ^ (1 / p) := by
      rw [lpDistOn_step_sub_rpow hp hT
        (fun t ht ↦ cutoffZero_of_lt indicatorIciOne ht)
        (fun t ht ↦ by
          have h1 : (1 : ℝ≥0) ≤ t := le_trans (by norm_num) ht
          simp [cutoffZero_of_le _ ht, h1])]
      congr 1; push_cast; ring
    have hge1 : 1 ≤ ((m : ℝ) + 1) ^ (1 / p) := Real.one_le_rpow (by linarith) (by positivity)
    calc f (m + 2) = min 1 (((m : ℝ) + 1) ^ (1 / p)) / (2 : ℝ) ^ (m + 3) := by
          simp only [f, hdist]
      _ = 1 / (2 : ℝ) ^ (m + 3) := by rw [min_eq_left hge1]
      _ = (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
          rw [one_div, one_div, inv_pow, inv_pow, ← mul_inv, ← pow_add, add_comm 2 (m + 1)]
  change ∑' k, f k = (1 / 2 : ℝ) ^ 2
  rw [← hf_sum.sum_add_tsum_nat_add 2, hhead, zero_add]
  simp_rw [htail]; rw [tsum_mul_left, tsum_half_pow_succ, mul_one]

end SkorokhodSpace

/-- Positive witness for `SkorokhodLp.continuousAt_occupationRatio` on `ℝ`: the occupation-time
ratio of `(-1, 1)` on `[0, 1]` is continuous at the zero path in `SkorokhodLp p ℝ` (`1 ≤ p`)
and equals `1`. -/
theorem SkorokhodLp.continuousAt_occupationRatio_zero_witness (p : ℝ) [Fact (1 ≤ p)] :
    ContinuousAt (SkorokhodLp.occupationRatio (Ioo (-1 : ℝ) 1) 1)
        (SkorokhodLp.ofSkorokhod p (0 : SkorokhodSpace ℝ)) ∧
      SkorokhodLp.occupationRatio (Ioo (-1 : ℝ) 1) 1
        (SkorokhodLp.ofSkorokhod p (0 : SkorokhodSpace ℝ)) = 1 := by
  refine ⟨?_, ?_⟩
  · refine SkorokhodLp.continuousAt_occupationRatio measurableSet_Ioo zero_lt_one ?_
    refine ⟨1, zero_lt_one, fun t _ y hy ↦ ?_⟩
    simp only [SkorokhodLp.toSkorokhod_ofSkorokhod, SkorokhodSpace.zero_apply] at hy ⊢
    rw [Real.dist_eq, zero_sub, abs_neg] at hy
    have hy_mem : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    simp [hy_mem, h0_mem]
  · rw [SkorokhodLp.occupationRatio_def]; simp

end Witnesses

end ProbabilityTheory
