/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# One-dimensional symmetric interval averages and Lebesgue differentiation

Symmetric interval averages `symmIntervalAvg f r x = (2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y`
on `ℝ` w.r.t. Lebesgue measure, their oscillation `symmIntervalOsc` as `r → 0⁺`, `L¹`
convergence, and the one-dimensional Lebesgue differentiation theorem.

## Main declarations

* `MeasureTheory.symmIntervalAvg`: symmetric interval average of `f : ℝ → E`, with bridges
  `symmIntervalAvg_eq_setAverage_closedBall`, `symmIntervalAvg_eq_setAverage_ball`, and
  `enorm_symmIntervalAvg_le_maximalFunction`.
* `ContinuousAt.tendsto_symmIntervalAvg_of_locallyIntegrable`,
  `Continuous.tendsto_symmIntervalAvg`: convergence as `r → 0⁺` under continuity.
* `MeasureTheory.symmIntervalOsc`: `ℝ≥0∞`-valued oscillation as `r → 0⁺`, bounded by
  `2 * TauCeti.maximalFunction volume f x`, characterizing Cauchyness / convergence along
  `𝓝[>] 0` (and `limsup = liminf` for bounded real averages), and vanishing a.e.
* `MeasureTheory.tendsto_lintegral_enorm_symmIntervalAvg_sub`,
  `MeasureTheory.tendsto_integral_norm_symmIntervalAvg_sub`: `L¹` convergence as `r → 0⁺`.
* `MeasureTheory.LocallyIntegrable.ae_tendsto_symmIntervalAvg_norm_sub`,
  `MeasureTheory.LocallyIntegrable.ae_tendsto_symmIntervalAvg`: 1D Lebesgue differentiation.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti
open scoped ENNReal Interval Topology

private lemma locallyIntegrable_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr <|
    (hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc

private lemma eventually_mem_closedBall_self (x : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), x ∈ Metric.closedBall x (1 * r) :=
  eventually_nhdsWithin_of_forall fun _ hr ↦ by simpa [Metric.mem_closedBall, dist_self] using hr.le

section SymmIntervalAvg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetric interval average `(2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y` around `x`. -/
def symmIntervalAvg (f : ℝ → E) (r x : ℝ) : E := (2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y

/-- Definitional equation for `MeasureTheory.symmIntervalAvg`. -/
theorem symmIntervalAvg_def (f : ℝ → E) (r x : ℝ) :
    symmIntervalAvg f r x = (2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y := by rw [symmIntervalAvg]

/-- Bridge between `symmIntervalAvg` and Mathlib's `⨍ y in (x - r)..(x + r), f y`. -/
theorem symmIntervalAvg_eq_intervalAverage (f : ℝ → E) (r x : ℝ) :
    symmIntervalAvg f r x = ⨍ y in (x - r)..(x + r), f y := by
  rw [symmIntervalAvg_def, interval_average_eq, add_sub_sub_cancel, two_mul]

/-- The symmetric interval average of the zero function is zero. -/
@[simp] theorem symmIntervalAvg_zero (r x : ℝ) : symmIntervalAvg (0 : ℝ → E) r x = 0 := by
  simp [symmIntervalAvg_def]

/-- The symmetric interval average at radius zero is zero. -/
@[simp] theorem symmIntervalAvg_zero_radius (f : ℝ → E) (x : ℝ) : symmIntervalAvg f 0 x = 0 := by
  simp [symmIntervalAvg_def]

/-- Negating the radius leaves the symmetric interval average unchanged. -/
theorem symmIntervalAvg_neg_radius (f : ℝ → E) (r x : ℝ) :
    symmIntervalAvg f (-r) x = symmIntervalAvg f r x := by
  simp only [symmIntervalAvg_def, sub_neg_eq_add, ← sub_eq_add_neg,
    intervalIntegral.integral_symm (x - r) (x + r), mul_neg, inv_neg, neg_smul, smul_neg, neg_neg]

/-- The symmetric interval average of a constant is that constant for `r ≠ 0`. -/
@[simp] theorem symmIntervalAvg_const [CompleteSpace E] {r : ℝ} (hr : r ≠ 0) (c : E) (x : ℝ) :
    symmIntervalAvg (fun _ ↦ c) r x = c := by
  rw [symmIntervalAvg_def, intervalIntegral.integral_const, add_sub_sub_cancel, ← two_mul,
    smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hr), one_smul]

/-- Additivity of `symmIntervalAvg` for interval-integrable functions. -/
theorem symmIntervalAvg_add {f g : ℝ → E} {r x : ℝ}
    (hf : IntervalIntegrable f volume (x - r) (x + r))
    (hg : IntervalIntegrable g volume (x - r) (x + r)) :
    symmIntervalAvg (f + g) r x = symmIntervalAvg f r x + symmIntervalAvg g r x := by
  simp [symmIntervalAvg_def, intervalIntegral.integral_add hf hg, smul_add]

/-- Subtractivity of `symmIntervalAvg` for interval-integrable functions. -/
theorem symmIntervalAvg_sub {f g : ℝ → E} {r x : ℝ}
    (hf : IntervalIntegrable f volume (x - r) (x + r))
    (hg : IntervalIntegrable g volume (x - r) (x + r)) :
    symmIntervalAvg (f - g) r x = symmIntervalAvg f r x - symmIntervalAvg g r x := by
  simp [symmIntervalAvg_def, intervalIntegral.integral_sub hf hg, smul_sub]

/-- Negation commutes with `symmIntervalAvg`. -/
@[simp] theorem symmIntervalAvg_neg (f : ℝ → E) (r x : ℝ) :
    symmIntervalAvg (-f) r x = -symmIntervalAvg f r x := by simp [symmIntervalAvg_def]

/-- Scalar multiplication commutes with `symmIntervalAvg`. -/
@[simp] theorem symmIntervalAvg_smul (c : ℝ) (f : ℝ → E) (r x : ℝ) :
    symmIntervalAvg (c • f) r x = c • symmIntervalAvg f r x := by
  simp [symmIntervalAvg_def, intervalIntegral.integral_smul, smul_comm c]

/-- Recentering `symmIntervalAvg f r x` at the origin via `y = x + t`. -/
theorem symmIntervalAvg_eq_shift (f : ℝ → E) (r x : ℝ) :
    symmIntervalAvg f r x = (2 * r)⁻¹ • ∫ t in (-r)..r, f (x + t) := by
  rw [symmIntervalAvg_def, intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg]

/-- Functions agreeing almost everywhere have equal symmetric interval averages. -/
theorem symmIntervalAvg_congr_ae {f g : ℝ → E} {r x : ℝ} (h : f =ᵐ[volume] g) :
    symmIntervalAvg f r x = symmIntervalAvg g r x := by
  rw [symmIntervalAvg_def, symmIntervalAvg_def,
    intervalIntegral.integral_congr_ae (h.mono fun _ hy _ ↦ hy)]

/-- For `r > 0`, `symmIntervalAvg f r x` equals the set average over `Metric.closedBall x r`. -/
theorem symmIntervalAvg_eq_setAverage_closedBall {f : ℝ → E} {r x : ℝ} (hr : 0 < r) :
    symmIntervalAvg f r x = ⨍ y in Metric.closedBall x r, f y ∂volume := by
  have hle : x - r ≤ x + r := by linarith
  rw [Real.closedBall_eq_Icc, setAverage_eq, Real.volume_real_Icc_of_le hle, add_sub_sub_cancel,
    ← two_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    symmIntervalAvg_def]

/-- For `r > 0`, `symmIntervalAvg f r x` equals the set average over `Metric.ball x r`. -/
theorem symmIntervalAvg_eq_setAverage_ball {f : ℝ → E} {r x : ℝ} (hr : 0 < r) :
    symmIntervalAvg f r x = ⨍ y in Metric.ball x r, f y ∂volume := by
  rw [symmIntervalAvg_eq_setAverage_closedBall hr, Real.ball_eq_Ioo, Real.closedBall_eq_Icc]
  exact (setAverage_congr Ioo_ae_eq_Icc).symm

/-- Every positive-radius symmetric interval average is bounded in extended norm by the centred
Hardy–Littlewood maximal function, with no integrability hypothesis. -/
theorem enorm_symmIntervalAvg_le_maximalFunction (f : ℝ → E) {r x : ℝ} (hr : 0 < r) :
    ‖symmIntervalAvg f r x‖ₑ ≤ maximalFunction volume f x := by
  rw [symmIntervalAvg_eq_setAverage_ball hr]
  exact (enorm_setAverage_le_setLAverage volume f (Metric.ball x r)).trans
    (setLAverage_le_maximalFunction volume f x hr)

private lemma symmIntervalAvg_eq_ballAverage {f : ℝ → E} {r : ℝ} (hr : 0 < r) (x : ℝ) :
    MeasureTheory.symmIntervalAvg f r x = ballAverage volume r f x := by
  rw [symmIntervalAvg_eq_setAverage_ball hr, ballAverage_apply]

namespace Integrable

/-- Symmetric interval averages preserve integrability on `ℝ`. -/
theorem symmIntervalAvg {f : ℝ → E} (hf : Integrable f volume)
    (r : ℝ) : Integrable (MeasureTheory.symmIntervalAvg f r) volume := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact (integrable_zero ℝ E volume).congr
      (.of_forall fun x ↦ (symmIntervalAvg_zero_radius f x).symm)
  have hmem := memLp_ballAverage (memLp_one_iff_integrable.mpr hf) le_rfl ENNReal.one_ne_top
    (r := |r|)
  refine (memLp_one_iff_integrable.mp hmem).congr (.of_forall fun x ↦ ?_)
  rcases hr.lt_or_gt with hlt | hgt
  · rw [abs_of_neg hlt, ← symmIntervalAvg_eq_ballAverage (neg_pos.mpr hlt),
      symmIntervalAvg_neg_radius]
  · rw [abs_of_pos hgt, symmIntervalAvg_eq_ballAverage hgt]

end Integrable

end SymmIntervalAvg

end MeasureTheory

section Continuous

open MeasureTheory Filter Metric Set TauCeti
open scoped ENNReal Interval Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace ContinuousAt

/-- Convergence of `symmIntervalAvg f r x` to `f x` as `r → 0⁺` for locally integrable `f`
continuous at `x`. -/
theorem tendsto_symmIntervalAvg_of_locallyIntegrable {f : ℝ → E} {x : ℝ}
    (hf : LocallyIntegrable f volume) (hfx : ContinuousAt f x) :
    Tendsto (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hfx (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  rw [dist_eq_norm, ← symmIntervalAvg_const hr.1.ne' (f x) x,
    ← symmIntervalAvg_sub (locallyIntegrable_intervalIntegrable hf _ _) intervalIntegrable_const,
    symmIntervalAvg_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (mul_pos two_pos hr.1)]
  have hr_pos : 0 < r := hr.1
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - r) (b := x + r)
    (f := fun y ↦ f y - f x) (C := ε / 2) fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      rw [← dist_eq_norm]
      exact (hball (show dist y x < δ by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.2])).le
  rw [add_sub_sub_cancel, ← two_mul, abs_of_pos (mul_pos two_pos hr_pos)] at hbound
  calc (2 * r)⁻¹ * ‖∫ y in (x - r)..(x + r), (f y - f x)‖
      ≤ (2 * r)⁻¹ * ((ε / 2) * (2 * r)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ < ε := by
        rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]; exact half_lt_self hε

end ContinuousAt

namespace Continuous

/-- For continuous `f : ℝ → E` into a Banach space, `symmIntervalAvg f r x → f x` as `r → 0⁺`. -/
theorem tendsto_symmIntervalAvg {f : ℝ → E} (hf : Continuous f) (x : ℝ) :
    Tendsto (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) (𝓝 (f x)) :=
  hf.continuousAt.tendsto_symmIntervalAvg_of_locallyIntegrable hf.locallyIntegrable

end Continuous

end Continuous

namespace MeasureTheory

open Filter Metric Set TauCeti
open scoped ENNReal Interval Topology

section Oscillation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Oscillation of symmetric interval averages of `f : ℝ → E` at `x` as `r → 0⁺`. -/
def symmIntervalOsc (f : ℝ → E) (x : ℝ) : ℝ≥0∞ :=
  ⨅ δ > 0, ⨆ r ∈ Set.Ioo 0 δ, ⨆ s ∈ Set.Ioo 0 δ,
    edist (symmIntervalAvg f r x) (symmIntervalAvg f s x)

/-- Definitional equation for `MeasureTheory.symmIntervalOsc`. -/
theorem symmIntervalOsc_def (f : ℝ → E) (x : ℝ) :
    symmIntervalOsc f x = ⨅ δ > 0, ⨆ r ∈ Set.Ioo 0 δ, ⨆ s ∈ Set.Ioo 0 δ,
      edist (symmIntervalAvg f r x) (symmIntervalAvg f s x) := by rw [symmIntervalOsc]

private lemma edist_symmIntervalAvg_le_biSup₂ (f : ℝ → E) (x : ℝ) {δ r s : ℝ}
    (hr : r ∈ Set.Ioo 0 δ) (hs : s ∈ Set.Ioo 0 δ) :
    edist (symmIntervalAvg f r x) (symmIntervalAvg f s x) ≤
      ⨆ r' ∈ Set.Ioo 0 δ, ⨆ s' ∈ Set.Ioo 0 δ,
        edist (symmIntervalAvg f r' x) (symmIntervalAvg f s' x) :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le s hs le_rfl)

private lemma symmIntervalOsc_le_of_forall {f : ℝ → E} {x : ℝ} {c : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ r ∈ Set.Ioo 0 δ, ∀ s ∈ Set.Ioo 0 δ,
      edist (symmIntervalAvg f r x) (symmIntervalAvg f s x) ≤ c) : symmIntervalOsc f x ≤ c := by
  rw [symmIntervalOsc_def]
  exact iInf₂_le_of_le δ hδ (iSup₂_le fun r hr ↦ iSup₂_le fun s hs ↦ h r hr s hs)

private lemma exists_lt_of_symmIntervalOsc_lt {f : ℝ → E} {x : ℝ} {c : ℝ≥0∞}
    (hc : symmIntervalOsc f x < c) :
    ∃ δ > 0, ∀ r ∈ Set.Ioo 0 δ, ∀ s ∈ Set.Ioo 0 δ,
      edist (symmIntervalAvg f r x) (symmIntervalAvg f s x) < c := by
  simp only [symmIntervalOsc_def, iInf_lt_iff, exists_prop] at hc
  obtain ⟨δ, hδ, hlt⟩ := hc
  exact ⟨δ, hδ, fun r hr s hs ↦ (edist_symmIntervalAvg_le_biSup₂ f x hr hs).trans_lt hlt⟩

private lemma symmIntervalOsc_le_of_eventuallyEq {f g : ℝ → E} {x : ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hfg : ∀ r ∈ Set.Ioo 0 δ₀, symmIntervalAvg f r x = symmIntervalAvg g r x) :
    symmIntervalOsc f x ≤ symmIntervalOsc g x := by
  rw [symmIntervalOsc_def]
  refine le_iInf₂ fun δ hδ ↦ symmIntervalOsc_le_of_forall (lt_min hδ hδ₀) fun r hr s hs ↦ ?_
  rw [hfg r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩,
    hfg s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩]
  exact edist_symmIntervalAvg_le_biSup₂ g x ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩

/-- The oscillation of the zero function is zero. -/
@[simp] theorem symmIntervalOsc_zero (x : ℝ) : symmIntervalOsc (0 : ℝ → E) x = 0 :=
  nonpos_iff_eq_zero.mp (symmIntervalOsc_le_of_forall one_pos (by simp))

/-- The oscillation of a constant function is zero. -/
@[simp] theorem symmIntervalOsc_const [CompleteSpace E] (c : E) (x : ℝ) :
    symmIntervalOsc (fun _ ↦ c) x = 0 := nonpos_iff_eq_zero.mp <|
  symmIntervalOsc_le_of_forall one_pos fun _ hr _ hs ↦ by simp [hr.1.ne', hs.1.ne']

/-- Negating a function leaves `symmIntervalOsc` unchanged. -/
@[simp] theorem symmIntervalOsc_neg (f : ℝ → E) (x : ℝ) :
    symmIntervalOsc (-f) x = symmIntervalOsc f x := by
  simp only [symmIntervalOsc_def, symmIntervalAvg_neg, edist_neg_neg]

/-- Subadditivity of `symmIntervalOsc` for locally integrable functions. -/
theorem symmIntervalOsc_add_le {f g : ℝ → E} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (x : ℝ) :
    symmIntervalOsc (f + g) x ≤ symmIntervalOsc f x + symmIntervalOsc g x := by
  rw [symmIntervalOsc_def, ← tsub_le_iff_right]
  refine le_iInf₂ fun δ₁ hδ₁ ↦ ?_; rw [tsub_le_iff_right, ← tsub_le_iff_left]
  refine le_iInf₂ fun δ₂ hδ₂ ↦ ?_; rw [tsub_le_iff_left]
  refine symmIntervalOsc_le_of_forall (lt_min hδ₁ hδ₂) fun r hr s hs ↦ ?_
  rw [symmIntervalAvg_add (locallyIntegrable_intervalIntegrable hf _ _)
        (locallyIntegrable_intervalIntegrable hg _ _),
      symmIntervalAvg_add (locallyIntegrable_intervalIntegrable hf _ _)
        (locallyIntegrable_intervalIntegrable hg _ _)]
  exact (edist_add_add_le _ _ _ _).trans <| add_le_add
    (edist_symmIntervalAvg_le_biSup₂ f x ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
      ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
    (edist_symmIntervalAvg_le_biSup₂ g x ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
      ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)

/-- Subadditivity of `symmIntervalOsc` for differences of locally integrable functions. -/
theorem symmIntervalOsc_sub_le {f g : ℝ → E} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (x : ℝ) :
    symmIntervalOsc (f - g) x ≤ symmIntervalOsc f x + symmIntervalOsc g x := by
  rw [sub_eq_add_neg, ← symmIntervalOsc_neg g x]; exact symmIntervalOsc_add_le hf hg.neg x

/-- If `symmIntervalAvg f r x` converges as `r → 0⁺`, then `symmIntervalOsc f x = 0`. -/
theorem symmIntervalOsc_eq_zero_of_tendsto {f : ℝ → E} {x : ℝ} {l : E}
    (ht : Tendsto (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) (𝓝 l)) :
    symmIntervalOsc f x = 0 := by
  refine nonpos_iff_eq_zero.mp (_root_.le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
    (tendsto_iff_edist_tendsto_0.mp ht) (Iio_mem_nhds (ENNReal.half_pos hε.ne'))
  rw [zero_add]
  refine symmIntervalOsc_le_of_forall hδ fun r hr s hs ↦
    (edist_triangle (symmIntervalAvg f r x) l (symmIntervalAvg f s x)).trans ?_
  rw [edist_comm l, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_lt (hball hr)) (le_of_lt (hball hs))

/-- If `φ` is locally integrable and continuous at `x`, then `symmIntervalOsc φ x = 0`. -/
theorem symmIntervalOsc_eq_zero_of_continuousAt [CompleteSpace E] {φ : ℝ → E} {x : ℝ}
    (hφ : LocallyIntegrable φ volume) (hφx : ContinuousAt φ x) : symmIntervalOsc φ x = 0 :=
  symmIntervalOsc_eq_zero_of_tendsto (hφx.tendsto_symmIntervalAvg_of_locallyIntegrable hφ)

/-- Subtracting a locally integrable function continuous at `x` preserves `symmIntervalOsc`. -/
theorem symmIntervalOsc_sub_eq_left [CompleteSpace E] {f φ : ℝ → E} {x : ℝ}
    (hf : LocallyIntegrable f volume) (hφ : LocallyIntegrable φ volume)
    (hφx : ContinuousAt φ x) : symmIntervalOsc (f - φ) x = symmIntervalOsc f x := by
  have hosc : symmIntervalOsc φ x = 0 := symmIntervalOsc_eq_zero_of_continuousAt hφ hφx
  exact le_antisymm (by simpa [hosc] using symmIntervalOsc_sub_le hf hφ x)
    (by simpa [sub_add_cancel, hosc] using symmIntervalOsc_add_le (hf.sub hφ) hφ x)

/-- Pointwise maximal bound on the oscillation: `symmIntervalOsc g x ≤ 2 * M g x`. -/
theorem symmIntervalOsc_le_two_mul_maximalFunction (g : ℝ → E) (x : ℝ) :
    symmIntervalOsc g x ≤ 2 * maximalFunction volume g x :=
  symmIntervalOsc_le_of_forall one_pos fun _ hr _ hs ↦ (edist_triangle _ 0 _).trans <| by
    rw [edist_zero_right, edist_comm 0, edist_zero_right, two_mul]
    exact add_le_add (enorm_symmIntervalAvg_le_maximalFunction g hr.1)
      (enorm_symmIntervalAvg_le_maximalFunction g hs.1)

/-- `symmIntervalOsc f x = 0` iff `r ↦ symmIntervalAvg f r x` is Cauchy along `𝓝[>] 0`. -/
theorem symmIntervalOsc_eq_zero_iff_cauchy (f : ℝ → E) (x : ℝ) :
    symmIntervalOsc f x = 0 ↔ Cauchy ((𝓝[>] (0 : ℝ)).map fun r ↦ symmIntervalAvg f r x) := by
  rw [EMetric.cauchy_iff]
  refine ⟨fun hosc ↦ ⟨Filter.map_neBot.ne, fun ε hε ↦ ?_⟩, fun ⟨_, hcauchy⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := exists_lt_of_symmIntervalOsc_lt (hosc.symm ▸ hε)
    refine ⟨(fun r ↦ symmIntervalAvg f r x) '' Set.Ioo 0 δ, image_mem_map (Ioo_mem_nhdsGT hδ), ?_⟩
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩; exact hbound r hr s hs
  · refine nonpos_iff_eq_zero.mp (_root_.le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨t, ht, hbound⟩ := hcauchy ε hε
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
    rw [zero_add]
    exact symmIntervalOsc_le_of_forall hδ fun r hr s hs ↦ (hbound _ (hsub hr) _ (hsub hs)).le

/-- In a Banach space, `symmIntervalOsc f x = 0` iff `symmIntervalAvg f r x` converges as
`r → 0⁺`. -/
theorem symmIntervalOsc_eq_zero_iff_exists_tendsto [CompleteSpace E] (f : ℝ → E) (x : ℝ) :
    symmIntervalOsc f x = 0 ↔
      ∃ l : E, Tendsto (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) (𝓝 l) :=
  (symmIntervalOsc_eq_zero_iff_cauchy f x).trans cauchy_map_iff_exists_tendsto

/-- For a real-valued function whose averages are bounded near `0⁺`,
`symmIntervalOsc f x = ENNReal.ofReal (limsup - liminf)` along `𝓝[>] 0`. -/
theorem ofReal_limsup_sub_liminf_eq_symmIntervalOsc {f : ℝ → ℝ} {x : ℝ}
    (hb_le : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) (fun r ↦ symmIntervalAvg f r x))
    (hb_ge : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) (fun r ↦ symmIntervalAvg f r x)) :
    ENNReal.ofReal (limsup (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) -
      liminf (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0)) = symmIntervalOsc f x := by
  let u : ℝ → ℝ := fun r ↦ symmIntervalAvg f r x
  let S : ℝ := limsup u (𝓝[>] 0); let I : ℝ := liminf u (𝓝[>] 0)
  refine le_antisymm ?_ (_root_.le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [symmIntervalOsc_def]; refine le_iInf₂ fun δ hδ ↦ ?_
    set D : ℝ≥0∞ := ⨆ r ∈ Set.Ioo 0 δ, ⨆ s ∈ Set.Ioo 0 δ, edist (u r) (u s)
    rcases eq_or_ne D ⊤ with htop | hne
    · exact htop ▸ le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hne]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r, hr_gt, hr_mem⟩ := ((frequently_lt_of_lt_limsup hb_ge.isCoboundedUnder_le
      (sub_lt_self S (half_pos hε))).and_eventually (Ioo_mem_nhdsGT hδ)).exists
    obtain ⟨s, hs_lt, hs_mem⟩ := ((frequently_lt_of_liminf_lt hb_le.isCoboundedUnder_ge
      (lt_add_of_pos_right I (half_pos hε))).and_eventually (Ioo_mem_nhdsGT hδ)).exists
    have hofReal : ENNReal.ofReal (S - I - ε) ≤ D :=
      (ENNReal.ofReal_le_ofReal ((by linarith : S - I - ε ≤ u r - u s).trans
        (le_abs_self _))).trans <| ((edist_dist (u r) (u s)).symm).le.trans
          (edist_symmIntervalAvg_le_biSup₂ f x hr_mem hs_mem)
    linarith [ENNReal.ofReal_le_iff_le_toReal hne |>.mp hofReal]
  · rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact le_top
    have hη : (0 : ℝ) < ε.toReal / 2 := half_pos (ENNReal.toReal_pos hε.ne' hε_top)
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
      eventually_lt_of_limsup_lt (lt_add_of_pos_right S hη) hb_le
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
      eventually_lt_of_lt_liminf (sub_lt_self I hη) hb_ge
    refine symmIntervalOsc_le_of_forall (lt_min hδ₁ hδ₂) fun r hr s hs ↦ ?_
    have hb {t : ℝ} (ht : t ∈ Set.Ioo 0 (min δ₁ δ₂)) :
        I - ε.toReal / 2 < u t ∧ u t < S + ε.toReal / 2 :=
      ⟨hsub₂ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩,
       hsub₁ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
    have hdist : dist (u r) (u s) ≤ (S - I) + ε.toReal := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hb hr).1, (hb hr).2, (hb hs).1, (hb hs).2]
    refine (edist_dist (u r) (u s)).trans_le <| (ENNReal.ofReal_le_ofReal hdist).trans
      (ENNReal.ofReal_add_le.trans (by rw [ENNReal.ofReal_toReal hε_top]))

/-- For a real-valued function whose symmetric interval averages are bounded near `0⁺`,
`symmIntervalOsc f x = 0` iff `limsup = liminf` along `𝓝[>] 0`. -/
theorem symmIntervalOsc_eq_zero_iff_limsup_eq_liminf {f : ℝ → ℝ} {x : ℝ}
    (hb_le : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) (fun r ↦ symmIntervalAvg f r x))
    (hb_ge : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) (fun r ↦ symmIntervalAvg f r x)) :
    symmIntervalOsc f x = 0 ↔
      limsup (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) =
        liminf (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) :=
  ⟨fun hosc ↦ let ⟨_, hl⟩ := (symmIntervalOsc_eq_zero_iff_exists_tendsto f x).mp hosc
    hl.limsup_eq.trans hl.liminf_eq.symm,
   fun heq ↦ symmIntervalOsc_eq_zero_of_tendsto
    (tendsto_of_liminf_eq_limsup heq.symm rfl hb_le hb_ge)⟩

namespace Integrable

/-- Almost-everywhere vanishing of `symmIntervalOsc` for an integrable function, via compactly
supported continuous approximation and the weak-type `(1, 1)` maximal inequality. -/
theorem ae_symmIntervalOsc_eq_zero [CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f volume) : ∀ᵐ x ∂volume, symmIntervalOsc f x = 0 := by
  have hsuper (t : ℝ≥0∞) (ht₀ : 0 < t) (ht_top : t ≠ ⊤) :
      volume {x | 2 * t < symmIntervalOsc f x} = 0 := by
    refine nonpos_iff_eq_zero.mp (_root_.le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact le_top
    obtain ⟨φ, _, happrox, hφ_cont, hφ_int⟩ := hf.exists_hasCompactSupport_lintegral_sub_le
      (ε := ε * t / 4) (by simp [hε.ne', ht₀.ne'])
    have hsub : {x | 2 * t < symmIntervalOsc f x} ⊆
        {x | t < maximalFunction volume (f - φ) x} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hosc := symmIntervalOsc_sub_eq_left hf.locallyIntegrable hφ_int.locallyIntegrable
        hφ_cont.continuousAt (x := x)
      by_contra! hle
      exact ((hosc.symm ▸ hx).trans_le
        (symmIntervalOsc_le_two_mul_maximalFunction (f - φ) x)).not_ge (mul_le_mul' le_rfl hle)
    calc volume {x | 2 * t < symmIntervalOsc f x}
        ≤ volume {x | t < maximalFunction volume (f - φ) x} := measure_mono hsub
      _ ≤ 4 ^ Module.finrank ℝ ℝ * (∫⁻ x, ‖(f - φ) x‖ₑ ∂volume) / t :=
          measure_lt_maximalFunction_le volume (f - φ) ht₀.ne'
      _ ≤ 4 * (ε * t / 4) / t := by simp only [Module.finrank_self, pow_one, Pi.sub_apply]; gcongr
      _ = ε := by rw [ENNReal.mul_div_cancel' (by norm_num) (by norm_num),
          ENNReal.mul_div_cancel_right ht₀.ne' ht_top]
  have hunion : {x | 0 < symmIntervalOsc f x} =
      ⋃ n : ℕ, {x | 2 * ((n : ℝ≥0∞) + 1)⁻¹ < symmIntervalOsc f x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hn⟩ ↦ lt_of_le_of_lt bot_le hn⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt
      (ENNReal.div_pos hx.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).ne'
    refine ⟨n, ?_⟩
    have hlt : ((n : ℝ≥0∞) + 1)⁻¹ < symmIntervalOsc f x / 2 :=
      (ENNReal.inv_le_inv.mpr (by simp)).trans_lt hn
    rwa [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have hzero : volume {x | 0 < symmIntervalOsc f x} = 0 := by
    rw [hunion]
    exact measure_iUnion_null fun n : ℕ ↦
      hsuper ((n : ℝ≥0∞) + 1)⁻¹
        (ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, by norm_num⟩))
        (ENNReal.inv_ne_top.mpr (by positivity))
  simpa [ae_iff, pos_iff_ne_zero] using hzero

end Integrable

namespace LocallyIntegrable

/-- Almost-everywhere vanishing of `symmIntervalOsc` for a locally integrable function. -/
theorem ae_symmIntervalOsc_eq_zero [CompleteSpace E] {f : ℝ → E}
    (hf : LocallyIntegrable f volume) : ∀ᵐ x ∂volume, symmIntervalOsc f x = 0 := by
  have hpiece (n : ℕ) : ∀ᵐ x ∂volume, x ∈ Set.Ioo (-(n + 1 : ℝ)) (n + 1) →
      symmIntervalOsc f x = 0 := by
    let R : ℝ := n + 1
    let fn : ℝ → E := (Set.Icc (-R) R).indicator f
    have hfn_int : Integrable fn volume :=
      (hf.integrableOn_isCompact isCompact_Icc).integrable_indicator measurableSet_Icc
    filter_upwards [hfn_int.ae_symmIntervalOsc_eq_zero] with x hx hxmem
    have hR : 0 < min (x - (-R)) (R - x) := lt_min (sub_pos.mpr hxmem.1) (sub_pos.mpr hxmem.2)
    have hosc : symmIntervalOsc f x ≤ symmIntervalOsc fn x :=
      symmIntervalOsc_le_of_eventuallyEq hR fun r hr ↦ by
        rw [symmIntervalAvg_def, symmIntervalAvg_def]
        refine congrArg ((2 * r)⁻¹ • · : E → E) (intervalIntegral.integral_congr fun y hy ↦ ?_)
        rw [uIcc_of_le (by linarith [hr.1])] at hy
        have hyIcc : y ∈ Set.Icc (-R) R :=
          ⟨by linarith [hy.1, hr.2.trans_le (min_le_left _ _)],
           by linarith [hy.2, hr.2.trans_le (min_le_right _ _)]⟩
        simp [fn, hyIcc]
    rwa [hx, nonpos_iff_eq_zero] at hosc
  filter_upwards [ae_all_iff.mpr hpiece] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact hx n ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

end LocallyIntegrable

end Oscillation

section L1Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `L¹` convergence (in `∫⁻` extended norm) of symmetric interval averages of an integrable
function as `r → 0⁺`. -/
theorem tendsto_lintegral_enorm_symmIntervalAvg_sub {f : ℝ → E} (hf : Integrable f volume) :
    Tendsto (fun r ↦ ∫⁻ x, ‖symmIntervalAvg f r x - f x‖ₑ ∂volume) (𝓝[>] 0) (𝓝 0) := by
  have hf1 : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((ENNReal.tendsto_nhds_zero.mp (hf1.tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top))
      ε hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hle := eLpNorm_ballAverage_sub_le le_rfl ENNReal.one_ne_top hf1 hr.1
    fun _ he ↦ hball (Metric.ball_subset_ball hr.2.le he)
  have hsub : MemLp (fun x ↦ ballAverage volume r f x - f x) 1 volume :=
    (memLp_ballAverage hf1 le_rfl ENNReal.one_ne_top).sub hf1
  rw [eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable] at hle
  simpa only [symmIntervalAvg_eq_ballAverage hr.1] using hle

/-- `L¹` convergence (in Bochner integral norm) of symmetric interval averages of an integrable
function as `r → 0⁺`. -/
theorem tendsto_integral_norm_symmIntervalAvg_sub {f : ℝ → E} (hf : Integrable f volume) :
    Tendsto (fun r ↦ ∫ x, ‖symmIntervalAvg f r x - f x‖ ∂volume) (𝓝[>] 0) (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_lintegral_enorm_symmIntervalAvg_sub hf)
  simp only [ENNReal.toReal_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  exact (integral_norm_eq_lintegral_eNorm ((hf.symmIntervalAvg r).sub hf).aestronglyMeasurable).symm

end L1Convergence

section LebesgueDifferentiation

namespace LocallyIntegrable

/-- **One-dimensional Lebesgue differentiation theorem (mean oscillation form)**: for locally
integrable `f : ℝ → E`, at almost every `x : ℝ`,
`(2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y - f x‖ → 0` as `r → 0⁺`. -/
theorem ae_tendsto_symmIntervalAvg_norm_sub {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun r ↦ (2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y - f x‖) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with x hx
  refine (hx (fun _ ↦ x) id tendsto_id (eventually_mem_closedBall_self x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [id_eq]
  rw [← symmIntervalAvg_eq_setAverage_closedBall hr, symmIntervalAvg_def, smul_eq_mul]

/-- **One-dimensional Lebesgue differentiation theorem**: for locally integrable `f : ℝ → E` into
a Banach space `E`, at almost every `x : ℝ`, `symmIntervalAvg f r x → f x` as `r → 0⁺`. -/
theorem ae_tendsto_symmIntervalAvg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf 1] with x hx
  refine (hx (fun _ ↦ x) id tendsto_id (eventually_mem_closedBall_self x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (symmIntervalAvg_eq_setAverage_closedBall hr).symm

end LocallyIntegrable

end LebesgueDifferentiation

end MeasureTheory

end
