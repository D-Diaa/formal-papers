/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial Volume Doubling, Bijective Ball Volume, and Gaussian Tail Integrals

Foundational metric-measure estimates for spaces of homogeneous type supporting semigroup
multiplier theory:

* `MeasureTheory.IsPolyDoublingMeasure`: polynomial volume doubling `(D)` with homogeneous
  dimension `d > 0` and constant `C > 0`, bridged in both directions with
  `MeasureTheory.IsDoublingMeasureWith` and quantitative relative ball-volume comparison across
  centers and scales.
* `MeasureTheory.HasBijectiveBallVolume`: condition `(Y)` asserting that `r ↦ μ(B(x, r))` is a
  bijection `(0, ∞) → (0, ∞)` in `ℝ≥0∞`, yielding `μ univ = ∞`, `NullSingletonClass μ`, and
  finite positive ball volumes.
* `MeasureTheory.poly_mul_exp_neg_sq_le`: universal bound `(1 + u)^α exp(-a u²) ≤ M`.
* `MeasureTheory.lintegral_poly_mul_exp_le`, `MeasureTheory.setLIntegral_compl_ball_exp_le`:
  dyadic-annuli Gaussian tail integrals and off-ball exponential decay.
* Concrete nontrivial witnesses and non-examples on `(ℝ, volume)` and `Measure.dirac 0`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Metric Set

namespace MeasureTheory

/-! ### 1. Polynomial Doubling Measures and Metric-Measure Bridges -/

private lemma exists_two_pow_le_lt {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ γ ∧ γ < (2 : ℝ) ^ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, γ < (2 : ℝ) ^ n := pow_unbounded_of_one_lt γ one_lt_two
  set m : ℕ := Nat.find hex
  have hm : γ < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero] at hm
    linarith
  refine ⟨m - 1, ?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
  exact not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))

section PolyDoubling

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y} {d C : ℝ}

/-- Polynomial volume doubling `(D)` with homogeneous dimension `d > 0` and constant `C > 0`:
`μ(B(x, γ r)) ≤ C γ^d μ(B(x, r))` for all `x : Y`, `r > 0`, and `γ ≥ 1`. -/
def IsPolyDoublingMeasure (μ : Measure Y) (d C : ℝ) : Prop :=
  0 < d ∧ 0 < C ∧ ∀ (x : Y), ∀ r > 0, ∀ γ ≥ 1,
    μ (ball x (γ * r)) ≤ ENNReal.ofReal (C * γ ^ d) * μ (ball x r)

/-- Definitional unfolding of `MeasureTheory.IsPolyDoublingMeasure`. -/
theorem isPolyDoublingMeasure_def (μ : Measure Y) (d C : ℝ) :
    IsPolyDoublingMeasure μ d C =
      (0 < d ∧ 0 < C ∧ ∀ (x : Y), ∀ r > 0, ∀ γ ≥ 1,
        μ (ball x (γ * r)) ≤ ENNReal.ofReal (C * γ ^ d) * μ (ball x r)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsPolyDoublingMeasure`. -/
@[grind =]
theorem isPolyDoublingMeasure_iff :
    IsPolyDoublingMeasure μ d C ↔
      0 < d ∧ 0 < C ∧ ∀ (x : Y), ∀ r > 0, ∀ γ ≥ 1,
        μ (ball x (γ * r)) ≤ ENNReal.ofReal (C * γ ^ d) * μ (ball x r) :=
  Iff.rfl

theorem IsPolyDoublingMeasure.dim_pos (h : IsPolyDoublingMeasure μ d C) : 0 < d := h.1

theorem IsPolyDoublingMeasure.const_pos (h : IsPolyDoublingMeasure μ d C) : 0 < C := h.2.1

theorem IsPolyDoublingMeasure.measure_ball_mul_le (h : IsPolyDoublingMeasure μ d C)
    (x : Y) {r γ : ℝ} (hr : 0 < r) (hγ : 1 ≤ γ) :
    μ (ball x (γ * r)) ≤ ENNReal.ofReal (C * γ ^ d) * μ (ball x r) :=
  h.2.2 x r hr γ hγ

/-- Form `(D)` for all positive dilation factors `γ > 0`:
`μ(B(x, γ r)) ≤ C (1 + γ)^d μ(B(x, r))`. -/
theorem IsPolyDoublingMeasure.measure_ball_le_one_add (h : IsPolyDoublingMeasure μ d C)
    (x : Y) {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) :
    μ (ball x (γ * r)) ≤ ENNReal.ofReal (C * (1 + γ) ^ d) * μ (ball x r) :=
  (measure_mono (ball_subset_ball (by nlinarith))).trans (h.measure_ball_mul_le x hr (by linarith))

/-- Relative ball-volume comparison across distinct centers:
`μ(B(x, r)) ≤ C (1 + dist x y / r)^d μ(B(y, r))`. -/
theorem IsPolyDoublingMeasure.measure_ball_le_mul (h : IsPolyDoublingMeasure μ d C)
    (x y : Y) {r : ℝ} (hr : 0 < r) :
    μ (ball x r) ≤ ENNReal.ofReal (C * (1 + dist x y / r) ^ d) * μ (ball y r) := by
  have hsub : ball x r ⊆ ball y ((1 + dist x y / r) * r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    rw [show (1 + dist x y / r) * r = r + dist x y by field_simp [hr.ne']]
    exact (dist_triangle z x y).trans_lt (by linarith)
  have hnn : 0 ≤ dist x y / r := div_nonneg dist_nonneg hr.le
  exact (measure_mono hsub).trans (h.measure_ball_mul_le y hr (by linarith))

/-- Cross-radius volume comparison:
`μ(B(x, r)) ≤ C (1 + (r + dist x y) / s)^d μ(B(y, s))`. -/
theorem IsPolyDoublingMeasure.measure_ball_le_mul_of_radius (h : IsPolyDoublingMeasure μ d C)
    (x y : Y) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    μ (ball x r) ≤ ENNReal.ofReal (C * (1 + (r + dist x y) / s) ^ d) * μ (ball y s) := by
  have hsub : ball x r ⊆ ball y ((1 + (r + dist x y) / s) * s) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    rw [show (1 + (r + dist x y) / s) * s = s + (r + dist x y) by field_simp [hs.ne']]
    linarith [dist_triangle z x y]
  have hnn : 0 ≤ (r + dist x y) / s := div_nonneg (add_nonneg hr.le dist_nonneg) hs.le
  exact (measure_mono hsub).trans (h.measure_ball_mul_le y hs (by linarith))

/-- Under polynomial doubling, vanishing of one positive-radius ball forces vanishing of all. -/
theorem IsPolyDoublingMeasure.measure_ball_eq_zero_iff (h : IsPolyDoublingMeasure μ d C)
    (x y : Y) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    μ (ball x r) = 0 ↔ μ (ball y s) = 0 := by
  constructor <;> intro hz
  · have hle := h.measure_ball_le_mul_of_radius y x hs hr
    rw [hz, mul_zero] at hle
    exact le_antisymm hle zero_le
  · have hle := h.measure_ball_le_mul_of_radius x y hr hs
    rw [hz, mul_zero] at hle
    exact le_antisymm hle zero_le

/-- Under polynomial doubling, infinitude of one positive-radius ball forces infinitude of all. -/
theorem IsPolyDoublingMeasure.measure_ball_eq_top_iff (h : IsPolyDoublingMeasure μ d C)
    (x y : Y) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    μ (ball x r) = ⊤ ↔ μ (ball y s) = ⊤ := by
  constructor <;> intro htop <;> by_contra hne
  · have hle := h.measure_ball_le_mul_of_radius x y hr hs
    rw [htop] at hle
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr hne))).ne rfl
  · have hle := h.measure_ball_le_mul_of_radius y x hs hr
    rw [htop] at hle
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr hne))).ne rfl

/-- Under polynomial doubling, if a single positive-radius ball has zero measure, `μ univ = 0`. -/
theorem IsPolyDoublingMeasure.measure_univ_eq_zero_of_ball_eq_zero
    (h : IsPolyDoublingMeasure μ d C) (x : Y) {r : ℝ} (hr : 0 < r)
    (hz : μ (ball x r) = 0) : μ univ = 0 := by
  have huniv : univ = ⋃ k : ℕ, ball x (((k : ℝ) + 1) * r) := by
    ext y
    simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
    obtain ⟨k, hk⟩ := exists_nat_gt (dist y x / r)
    exact ⟨k, by nlinarith [(div_lt_iff₀ hr).mp hk]⟩
  rw [huniv]
  refine measure_iUnion_null fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hle := h.measure_ball_mul_le x hr hk1
  rw [hz, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- Under polynomial doubling, a single finite positive-radius ball implies `SigmaFinite μ`. -/
theorem IsPolyDoublingMeasure.sigmaFinite_of_ball_ne_top (h : IsPolyDoublingMeasure μ d C)
    (x : Y) {r : ℝ} (hr : 0 < r) (hfin : μ (ball x r) ≠ ⊤) : SigmaFinite μ := by
  refine ⟨⟨⟨fun k : ℕ ↦ ball x (((k : ℝ) + 1) * r), fun _ ↦ mem_univ _, fun k ↦ ?_, ?_⟩⟩⟩
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (h.measure_ball_mul_le x hr hk1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin))
  · ext y
    simp only [mem_iUnion, mem_ball, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt (dist y x / r)
    exact ⟨k, by nlinarith [(div_lt_iff₀ hr).mp hk]⟩

/-- Real-valued relative ball-volume comparison when `μ(B(y, r)) < ∞`. -/
theorem IsPolyDoublingMeasure.toReal_ball_le_mul (h : IsPolyDoublingMeasure μ d C)
    (x y : Y) {r : ℝ} (hr : 0 < r) (hfin : μ (ball y r) ≠ ⊤) :
    (μ (ball x r)).toReal ≤ C * (1 + dist x y / r) ^ d * (μ (ball y r)).toReal := by
  have hnn : 0 ≤ C * (1 + dist x y / r) ^ d := by
    have := h.const_pos.le
    have : 0 ≤ 1 + dist x y / r := by positivity
    positivity
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (h.measure_ball_le_mul x y hr)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn] at this

/-- Inverse ball-volume comparison `(μ(B(y, r)))⁻¹ ≤ C (1 + dist x y / r)^d (μ(B(x, r)))⁻¹`,
holding unconditionally via the dichotomy for `0` and `⊤`. -/
theorem IsPolyDoublingMeasure.inv_toReal_ball_le_mul (h : IsPolyDoublingMeasure μ d C)
    (x y : Y) {r : ℝ} (hr : 0 < r) :
    (μ (ball y r)).toReal⁻¹ ≤ C * (1 + dist x y / r) ^ d * (μ (ball x r)).toReal⁻¹ := by
  rcases eq_or_ne (μ (ball x r)) 0 with hx0 | hx0
  · simp [hx0, (h.measure_ball_eq_zero_iff x y hr hr).mp hx0]
  rcases eq_or_ne (μ (ball x r)) ⊤ with hxt | hxt
  · simp [hxt, (h.measure_ball_eq_top_iff x y hr hr).mp hxt]
  have hy0 : μ (ball y r) ≠ 0 := mt (h.measure_ball_eq_zero_iff x y hr hr).mpr hx0
  have hyt : μ (ball y r) ≠ ⊤ := mt (h.measure_ball_eq_top_iff x y hr hr).mpr hxt
  have hx_pos : 0 < (μ (ball x r)).toReal := ENNReal.toReal_pos hx0 hxt
  have hy_pos : 0 < (μ (ball y r)).toReal := ENNReal.toReal_pos hy0 hyt
  have hcmp := h.toReal_ball_le_mul x y hr hyt
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hy_pos hx_pos, one_mul]
  simpa [mul_comm] using hcmp

/-- Bridge from `IsPolyDoublingMeasure` to `IsDoublingMeasureWith`. -/
theorem IsPolyDoublingMeasure.isDoublingMeasureWith (h : IsPolyDoublingMeasure μ d C) :
    IsDoublingMeasureWith ((Real.toNNReal (C * (2 : ℝ) ^ d)) ^ 2) μ := by
  refine isDoublingMeasureWith_of_ball_two_mul_le fun x r hr ↦ ?_
  have h2 := h.measure_ball_mul_le x hr (by norm_num : (1 : ℝ) ≤ 2)
  simpa only [ENNReal.ofReal] using h2

/-- Bridge from `IsPolyDoublingMeasure` to `IsDoublingMeasure`. -/
theorem IsPolyDoublingMeasure.isDoublingMeasure (h : IsPolyDoublingMeasure μ d C) :
    IsDoublingMeasure μ :=
  h.isDoublingMeasureWith.isDoublingMeasure

/-- Converse bridge: `IsDoublingMeasureWith K μ` (`0 < K`, `K^2 ≤ 2^d`, `0 < d`) yields
`IsPolyDoublingMeasure μ d (K^2)`. -/
theorem IsDoublingMeasureWith.isPolyDoublingMeasure {K : ℝ≥0} (h : IsDoublingMeasureWith K μ)
    (hK : 0 < K) {d : ℝ} (hd : 0 < d) (hKd : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ d) :
    IsPolyDoublingMeasure μ d ((K : ℝ) ^ 2) := by
  refine ⟨hd, by positivity, fun x r hr γ hγ ↦ ?_⟩
  obtain ⟨k, hk_lt, hk_le⟩ := exists_two_pow_le_lt hγ
  have hiter : ∀ n : ℕ, μ (ball x ((2 : ℝ) ^ n * r)) ≤
      ((K : ℝ≥0∞) ^ 2) ^ n * μ (ball x r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc μ (ball x ((2 : ℝ) ^ (n + 1) * r))
        _ = μ (ball x (2 * ((2 : ℝ) ^ n * r))) := by rw [pow_succ', mul_assoc]
        _ ≤ (K : ℝ≥0∞) ^ 2 * μ (ball x ((2 : ℝ) ^ n * r)) :=
          h.measure_ball_two_mul_le x (by positivity)
        _ ≤ (K : ℝ≥0∞) ^ 2 * (((K : ℝ≥0∞) ^ 2) ^ n * μ (ball x r)) := mul_le_mul_right ih _
        _ = ((K : ℝ≥0∞) ^ 2) ^ (n + 1) * μ (ball x r) := by ring
  have hpow_le : ((K : ℝ) ^ 2) ^ (k + 1) ≤ (K : ℝ) ^ 2 * γ ^ d := by
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((K : ℝ) ^ 2) ^ k
      _ ≤ ((2 : ℝ) ^ d) ^ k := pow_le_pow_left₀ (by positivity) hKd k
      _ = ((2 : ℝ) ^ k) ^ d := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ d), ← Real.rpow_mul two_pos.le,
          mul_comm d (k : ℝ), Real.rpow_mul two_pos.le, Real.rpow_natCast]
      _ ≤ γ ^ d := Real.rpow_le_rpow (by positivity) hk_lt hd.le
  calc μ (ball x (γ * r))
    _ ≤ μ (ball x ((2 : ℝ) ^ (k + 1) * r)) := measure_mono (ball_subset_ball (by nlinarith))
    _ ≤ ((K : ℝ≥0∞) ^ 2) ^ (k + 1) * μ (ball x r) := hiter (k + 1)
    _ ≤ ENNReal.ofReal ((K : ℝ) ^ 2 * γ ^ d) * μ (ball x r) := by
      refine mul_le_mul_left ?_ _
      rw [show ((K : ℝ≥0∞) ^ 2) ^ (k + 1) = ENNReal.ofReal (((K : ℝ) ^ 2) ^ (k + 1)) by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg K),
          ENNReal.ofReal_coe_nnreal]]
      exact ENNReal.ofReal_le_ofReal hpow_le

end PolyDoubling

/-! ### 2. Bijective Ball Volume Condition `(Y)` -/

section BijectiveBallVolume

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Condition `(Y)`: for every `x : Y`, the map `r ↦ μ(B(x, r))` is a bijection from `(0, ∞)`
in `ℝ` onto `(0, ∞)` in `ℝ≥0∞`. -/
def HasBijectiveBallVolume (μ : Measure Y) : Prop :=
  ∀ x : Y, BijOn (fun r : ℝ ↦ μ (ball x r)) (Ioi 0) (Ioo (0 : ℝ≥0∞) ⊤)

/-- Definitional unfolding of `MeasureTheory.HasBijectiveBallVolume`. -/
theorem hasBijectiveBallVolume_def (μ : Measure Y) :
    HasBijectiveBallVolume μ =
      (∀ x : Y, BijOn (fun r : ℝ ↦ μ (ball x r)) (Ioi 0) (Ioo (0 : ℝ≥0∞) ⊤)) :=
  rfl

/-- Logical characterization of `MeasureTheory.HasBijectiveBallVolume`. -/
@[grind =]
theorem hasBijectiveBallVolume_iff :
    HasBijectiveBallVolume μ ↔
      ∀ x : Y, BijOn (fun r : ℝ ↦ μ (ball x r)) (Ioi 0) (Ioo (0 : ℝ≥0∞) ⊤) :=
  Iff.rfl

theorem HasBijectiveBallVolume.measure_ball_pos (h : HasBijectiveBallVolume μ)
    (x : Y) {r : ℝ} (hr : 0 < r) : 0 < μ (ball x r) :=
  ((h x).mapsTo hr).1

theorem HasBijectiveBallVolume.measure_ball_lt_top (h : HasBijectiveBallVolume μ)
    (x : Y) {r : ℝ} (hr : 0 < r) : μ (ball x r) < ⊤ :=
  ((h x).mapsTo hr).2

theorem HasBijectiveBallVolume.measure_ball_ne_zero (h : HasBijectiveBallVolume μ)
    (x : Y) {r : ℝ} (hr : 0 < r) : μ (ball x r) ≠ 0 :=
  (h.measure_ball_pos x hr).ne'

theorem HasBijectiveBallVolume.measure_ball_ne_top (h : HasBijectiveBallVolume μ)
    (x : Y) {r : ℝ} (hr : 0 < r) : μ (ball x r) ≠ ⊤ :=
  (h.measure_ball_lt_top x hr).ne

/-- Condition `(Y)` implies `μ` is atomless (`NullSingletonClass μ`). -/
theorem HasBijectiveBallVolume.nullSingletonClass (h : HasBijectiveBallVolume μ) :
    NullSingletonClass μ := by
  refine ⟨fun x ↦ ?_⟩
  by_contra hne
  rcases eq_or_ne (μ {x}) ⊤ with htop | hfin
  · have := (measure_mono (singleton_subset_iff.mpr (mem_ball_self zero_lt_one))).trans_lt
      (h.measure_ball_lt_top x zero_lt_one)
    simp [htop] at this
  · set ε : ℝ≥0∞ := μ {x} / 2
    have hε0 : 0 < ε := ENNReal.div_pos_iff.mpr ⟨hne, ENNReal.ofNat_ne_top⟩
    have hεt : ε < ⊤ := ENNReal.div_lt_top hfin (by norm_num)
    obtain ⟨r, hr, hball⟩ := (h x).surjOn ⟨hε0, hεt⟩
    have hle : μ {x} ≤ ε :=
      (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans_eq hball
    exact absurd hle (not_le_of_gt (ENNReal.half_lt_self hne hfin))

/-- On a nonempty space, condition `(Y)` implies `μ univ = ⊤`. -/
theorem HasBijectiveBallVolume.measure_univ_eq_top [Nonempty Y]
    (h : HasBijectiveBallVolume μ) : μ univ = ⊤ := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  rw [eq_top_iff]
  by_contra hlt
  have hfin : μ univ < ⊤ := lt_of_not_ge hlt
  obtain ⟨r, _, hball⟩ := (h x).surjOn
    ⟨by simp, ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.one_lt_top⟩⟩
  have hle : μ univ + 1 ≤ μ univ := hball ▸ measure_mono (subset_univ (ball x r))
  exact absurd hle (not_le_of_gt (ENNReal.lt_add_right hfin.ne one_ne_zero))

/-- Combined consequences of condition `(Y)` on a nonempty space. -/
theorem HasBijectiveBallVolume.properties [Nonempty Y] (h : HasBijectiveBallVolume μ) :
    μ univ = ⊤ ∧ NullSingletonClass μ ∧
      ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤ :=
  ⟨h.measure_univ_eq_top, h.nullSingletonClass,
    fun x _ hr ↦ ⟨h.measure_ball_pos x hr, h.measure_ball_lt_top x hr⟩⟩

end BijectiveBallVolume

/-! ### 3. Polynomial-Times-Gaussian Bounds and Dyadic-Annuli Tail Integrals -/

section GaussianTail

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Universal polynomial-times-Gaussian bound `(1 + u)^α exp(-a u²) ≤ M` for any `α : ℝ` and
`a > 0`. -/
theorem poly_mul_exp_neg_sq_le (α : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ M > 0, ∀ u : ℝ, 0 ≤ u → (1 + u) ^ α * Real.exp (-(a * u ^ 2)) ≤ M := by
  set n : ℕ := Nat.ceil α
  refine ⟨2 ^ n * (2 + (Nat.factorial n : ℝ) / a ^ n), by positivity, fun u hu ↦ ?_⟩
  have h1 : (1 + u) ^ α ≤ (1 + u) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil α)
  have h2 : (1 + u) ^ n ≤ 2 ^ n * (1 + u ^ n) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · calc (1 + u) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ ≤ 2 ^ n * (1 + u ^ n) := by
          nlinarith [pow_nonneg hu n, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
    · calc (1 + u) ^ n ≤ (2 * u) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = 2 ^ n * u ^ n := mul_pow 2 u n
        _ ≤ 2 ^ n * (1 + u ^ n) := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
  have hpow_exp : u ^ (2 * n) * Real.exp (-(a * u ^ 2)) ≤ (Nat.factorial n : ℝ) / a ^ n := by
    have hsum := Real.pow_div_factorial_le_exp (a * u ^ 2) (by positivity) n
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ Nat.factorial n)
    rw [mul_div_cancel₀ _ (by positivity), mul_pow, ← pow_mul] at hmul
    nlinarith
  have hexp1 : Real.exp (-(a * u ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h3 : u ^ n * Real.exp (-(a * u ^ 2)) ≤ 1 + (Nat.factorial n : ℝ) / a ^ n := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have hun : u ^ n ≤ 1 := pow_le_one₀ hu hu1
      have hle : u ^ n * Real.exp (-(a * u ^ 2)) ≤ 1 * 1 :=
        mul_le_mul hun hexp1 (Real.exp_pos _).le zero_le_one
      linarith [show (0 : ℝ) ≤ (Nat.factorial n : ℝ) / a ^ n by positivity]
    · have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1.le (by omega : n ≤ 2 * n))
        (Real.exp_pos (-(a * u ^ 2))).le
      linarith
  calc (1 + u) ^ α * Real.exp (-(a * u ^ 2))
    _ ≤ (1 + u) ^ n * Real.exp (-(a * u ^ 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ 2 ^ n * (1 + u ^ n) * Real.exp (-(a * u ^ 2)) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 ^ n * (Real.exp (-(a * u ^ 2)) + u ^ n * Real.exp (-(a * u ^ 2))) := by ring
    _ ≤ 2 ^ n * (1 + (1 + (Nat.factorial n : ℝ) / a ^ n)) := by gcongr
    _ = 2 ^ n * (2 + (Nat.factorial n : ℝ) / a ^ n) := by ring

/-- Summability of dyadic Gaussian series `∑ 2^((k+1) β) exp(-a (2^k)²)`. -/
theorem summable_dyadic_gaussian {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) :
    Summable fun k : ℕ ↦
      (2 : ℝ) ^ (((k : ℝ) + 1) * β) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2)) := by
  obtain ⟨M, _, hM⟩ := poly_mul_exp_neg_sq_le (β + 1) ha
  have hgeom : Summable fun k : ℕ ↦ (M * (2 : ℝ) ^ β) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow : (2 : ℝ) ^ (((k : ℝ) + 1) * β) = (2 : ℝ) ^ β * ((2 : ℝ) ^ k) ^ β := by
    rw [show ((k : ℝ) + 1) * β = β + (k : ℝ) * β by ring, Real.rpow_add two_pos,
      Real.rpow_mul two_pos.le, Real.rpow_natCast]
  have hrpow : ((2 : ℝ) ^ k) ^ (β + 1) ≤ (1 + (2 : ℝ) ^ k) ^ (β + 1) :=
    Real.rpow_le_rpow h2k.le (by linarith) (by linarith)
  calc (2 : ℝ) ^ (((k : ℝ) + 1) * β) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2))
    _ = (2 : ℝ) ^ β * (((2 : ℝ) ^ k) ^ (β + 1) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2))) *
        ((1 / 2 : ℝ) ^ k) := by
      rw [hpow, Real.rpow_add h2k, Real.rpow_one, one_div, inv_pow]; field_simp [h2k.ne']
    _ ≤ (2 : ℝ) ^ β * ((1 + (2 : ℝ) ^ k) ^ (β + 1) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2))) *
        ((1 / 2 : ℝ) ^ k) := by gcongr
    _ ≤ (2 : ℝ) ^ β * M * ((1 / 2 : ℝ) ^ k) := by gcongr; exact hM ((2 : ℝ) ^ k) h2k.le
    _ = (M * (2 : ℝ) ^ β) * ((1 / 2 : ℝ) ^ k) := by ring

/-- Dyadic-annuli Gaussian tail integral: for `IsPolyDoublingMeasure μ d C_d`, `α ≥ 0`, and `c > 0`,
`∫⁻ y, (1 + d(x, y)/r)^α exp(-d(x, y)²/(c r²)) dμ(y) ≤ C' μ(B(x, r))`. -/
theorem lintegral_poly_mul_exp_le {d C_d α c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hα : 0 ≤ α) (hc : 0 < c) :
    ∃ C' > 0, ∀ (x : Y) {r : ℝ}, 0 < r →
      ∫⁻ y, ENNReal.ofReal ((1 + dist x y / r) ^ α *
        Real.exp (-(dist x y) ^ 2 / (c * r ^ 2))) ∂μ ≤
        ENNReal.ofReal C' * μ (ball x r) := by
  have hsum := summable_dyadic_gaussian (β := α + d) (a := c⁻¹)
    (add_nonneg hα hD.dim_pos.le) (inv_pos.mpr hc)
  set S : ℝ := ∑' k : ℕ, (2 : ℝ) ^ (((k : ℝ) + 1) * (α + d)) *
    Real.exp (-(c⁻¹ * ((2 : ℝ) ^ k) ^ 2))
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  set C' : ℝ := (2 : ℝ) ^ α + C_d * (2 : ℝ) ^ α * S
  have hC'_pos : 0 < C' := by
    have : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
    have : 0 ≤ C_d * (2 : ℝ) ^ α * S := by have := hD.const_pos.le; positivity
    linarith
  refine ⟨C', hC'_pos, fun x r hr ↦ ?_⟩
  let g : Y → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((1 + dist x y / r) ^ α * Real.exp (-(dist x y) ^ 2 / (c * r ^ 2)))
  let A : ℕ → Set Y := fun k ↦ ball x ((2 : ℝ) ^ (k + 1) * r) \ ball x ((2 : ℝ) ^ k * r)
  have hcover : (univ : Set Y) ⊆ ball x r ∪ ⋃ k : ℕ, A k := fun y _ ↦ by
    by_cases hy : dist y x < r
    · exact Or.inl hy
    · obtain ⟨k, hk1, hk2⟩ := exists_two_pow_le_lt ((one_le_div hr).mpr (not_lt.mp hy))
      exact Or.inr <| mem_iUnion.mpr
        ⟨k, (div_lt_iff₀ hr).mp hk2, by rw [mem_ball, not_lt]; exact (le_div_iff₀ hr).mp hk1⟩
  have hB0 : ∫⁻ y in ball x r, g y ∂μ ≤ ENNReal.ofReal ((2 : ℝ) ^ α) * μ (ball x r) := by
    calc ∫⁻ y in ball x r, g y ∂μ
      _ ≤ ∫⁻ _ in ball x r, ENNReal.ofReal ((2 : ℝ) ^ α) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
        have hd_lt : dist x y / r < 1 := by
          rw [dist_comm]; exact (div_lt_one hr).mpr (mem_ball.mp hy)
        have hexp : Real.exp (-(dist x y) ^ 2 / (c * r ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        calc (1 + dist x y / r) ^ α * Real.exp (-(dist x y) ^ 2 / (c * r ^ 2))
          _ ≤ (1 + dist x y / r) ^ α * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ (2 : ℝ) ^ α := by
            rw [mul_one]; exact Real.rpow_le_rpow (by positivity) (by linarith) hα
      _ = ENNReal.ofReal ((2 : ℝ) ^ α) * μ (ball x r) := by simp
  have hAk : ∀ k : ℕ, ∫⁻ y in A k, g y ∂μ ≤
      ENNReal.ofReal (C_d * (2 : ℝ) ^ α * ((2 : ℝ) ^ (((k : ℝ) + 1) * (α + d)) *
        Real.exp (-(c⁻¹ * ((2 : ℝ) ^ k) ^ 2)))) * μ (ball x r) := fun k ↦ by
    have hpt : ∀ y ∈ A k, g y ≤ ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ (((k : ℝ) + 1) * α) *
        Real.exp (-(c⁻¹ * ((2 : ℝ) ^ k) ^ 2))) := fun y hy ↦ by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
      · have hlt : dist x y / r < (2 : ℝ) ^ (k + 1) := by
          rw [dist_comm]; exact (div_lt_iff₀ hr).mpr (mem_ball.mp hy.1)
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
        calc (1 + dist x y / r) ^ α
          _ ≤ (2 * (2 : ℝ) ^ (k + 1)) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα
          _ = (2 : ℝ) ^ α * ((2 : ℝ) ^ (k + 1)) ^ α := Real.mul_rpow two_pos.le (by positivity)
          _ = (2 : ℝ) ^ α * (2 : ℝ) ^ (((k : ℝ) + 1) * α) := by
            rw [← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul two_pos.le,
              Nat.cast_add, Nat.cast_one]
      · refine Real.exp_le_exp.mpr ?_
        have hge : (2 : ℝ) ^ k ≤ dist x y / r := by
          rw [dist_comm]; exact (le_div_iff₀ hr).mpr (not_lt.mp (by simpa [mem_ball] using hy.2))
        have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ (dist x y / r) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
        rw [div_pow] at hsq
        rw [show -(dist x y) ^ 2 / (c * r ^ 2) = -(c⁻¹ * ((dist x y) ^ 2 / r ^ 2)) by
          field_simp [hc.ne', hr.ne']]
        nlinarith [inv_pos.mpr hc]
    have hvol : μ (A k) ≤ ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) * μ (ball x r) :=
      (measure_mono sdiff_subset).trans (hD.measure_ball_mul_le x hr (one_le_pow₀ one_le_two))
    calc ∫⁻ y in A k, g y ∂μ
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ (((k : ℝ) + 1) * α) *
          Real.exp (-(c⁻¹ * ((2 : ℝ) ^ k) ^ 2))) * μ (A k) := by
        simpa using setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ (((k : ℝ) + 1) * α) *
          Real.exp (-(c⁻¹ * ((2 : ℝ) ^ k) ^ 2))) *
          (ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) * μ (ball x r)) :=
        mul_le_mul_right hvol _
      _ = ENNReal.ofReal (C_d * (2 : ℝ) ^ α * ((2 : ℝ) ^ (((k : ℝ) + 1) * (α + d)) *
          Real.exp (-(c⁻¹ * ((2 : ℝ) ^ k) ^ 2)))) * μ (ball x r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hd : ((2 : ℝ) ^ (k + 1)) ^ d = (2 : ℝ) ^ (((k : ℝ) + 1) * d) := by
          rw [← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul two_pos.le, Nat.cast_add, Nat.cast_one]
        rw [hd, show ((k : ℝ) + 1) * (α + d) = ((k : ℝ) + 1) * α + ((k : ℝ) + 1) * d by ring,
          Real.rpow_add two_pos]; ring
  calc ∫⁻ y, g y ∂μ
    _ = ∫⁻ y in univ, g y ∂μ := (setLIntegral_univ g).symm
    _ ≤ ∫⁻ y in ball x r ∪ ⋃ k : ℕ, A k, g y ∂μ := lintegral_mono_set hcover
    _ ≤ ∫⁻ y in ball x r, g y ∂μ + ∑' k : ℕ, ∫⁻ y in A k, g y ∂μ :=
      (lintegral_union_le g _ _).trans (add_le_add_right (lintegral_iUnion_le A g) _)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α) * μ (ball x r) +
        ∑' k : ℕ, ENNReal.ofReal (C_d * (2 : ℝ) ^ α * ((2 : ℝ) ^ (((k : ℝ) + 1) * (α + d)) *
          Real.exp (-(c⁻¹ * ((2 : ℝ) ^ k) ^ 2)))) * μ (ball x r) :=
      add_le_add hB0 (tsum_le_tsum hAk)
    _ = ENNReal.ofReal C' * μ (ball x r) := by
      rw [ENNReal.tsum_mul_right, ← add_mul]
      congr 1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by have := hD.const_pos.le; positivity)
        (hsum.mul_left _), tsum_mul_left, ← ENNReal.ofReal_add (by positivity)
          (by have := hD.const_pos.le; positivity)]

/-- Off-ball Gaussian tail integral with exponential decay `exp(-ρ² / (2 c r²))`. -/
theorem setLIntegral_compl_ball_exp_le {d C_d c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hc : 0 < c) :
    ∃ C' > 0, ∀ (x : Y) {r ρ : ℝ}, 0 < r → 0 ≤ ρ →
      ∫⁻ y in (ball x ρ)ᶜ, ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (c * r ^ 2))) ∂μ ≤
        ENNReal.ofReal (C' * Real.exp (-ρ ^ 2 / (2 * c * r ^ 2))) * μ (ball x r) := by
  obtain ⟨C', hC', htail⟩ :=
    lintegral_poly_mul_exp_le hD (α := 0) (c := 2 * c) le_rfl (by positivity)
  refine ⟨C', hC', fun x r ρ hr hρ ↦ ?_⟩
  have hfac : ∀ y ∈ (ball x ρ)ᶜ,
      ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (c * r ^ 2))) ≤
        ENNReal.ofReal (Real.exp (-ρ ^ 2 / (2 * c * r ^ 2))) *
          ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (2 * c * r ^ 2))) := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball, not_lt, dist_comm] at hy
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsq : ρ ^ 2 ≤ (dist x y) ^ 2 := pow_le_pow_left₀ hρ hy 2
    rw [show -(dist x y) ^ 2 / (c * r ^ 2) =
      -(dist x y) ^ 2 / (2 * c * r ^ 2) + -(dist x y) ^ 2 / (2 * c * r ^ 2) by
        field_simp [hc.ne', hr.ne']; ring]
    gcongr
  calc ∫⁻ y in (ball x ρ)ᶜ, ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (c * r ^ 2))) ∂μ
    _ ≤ ∫⁻ y in (ball x ρ)ᶜ, ENNReal.ofReal (Real.exp (-ρ ^ 2 / (2 * c * r ^ 2))) *
        ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (2 * c * r ^ 2))) ∂μ :=
      setLIntegral_mono' measurableSet_ball.compl hfac
    _ ≤ ENNReal.ofReal (Real.exp (-ρ ^ 2 / (2 * c * r ^ 2))) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-(dist x y) ^ 2 / (2 * c * r ^ 2))) ∂μ :=
      (setLIntegral_le_lintegral _ _).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (Real.exp (-ρ ^ 2 / (2 * c * r ^ 2))) *
        (ENNReal.ofReal C' * μ (ball x r)) := by
      gcongr; simpa only [Real.rpow_zero, one_mul] using htail x hr
    _ = ENNReal.ofReal (C' * Real.exp (-ρ ^ 2 / (2 * c * r ^ 2))) * μ (ball x r) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm C']

end GaussianTail

/-! ### 4. Concrete Nontrivial Witnesses on `ℝ` -/

section RealWitnesses

/-- Lebesgue measure on `ℝ` satisfies polynomial volume doubling with `d = 1`, `C = 1`. -/
theorem isPolyDoublingMeasure_volume_real :
    IsPolyDoublingMeasure (volume : Measure ℝ) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun x r hr γ hγ ↦ ?_⟩
  rw [Real.volume_ball, Real.volume_ball, Real.rpow_one, one_mul,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- Lebesgue measure on `ℝ` satisfies the bijective ball volume condition `(Y)`. -/
theorem hasBijectiveBallVolume_volume_real : HasBijectiveBallVolume (volume : Measure ℝ) := by
  intro x
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ heq ↦ ?_, fun v hv ↦ ?_⟩
  · change volume (ball x r) ∈ Ioo 0 ⊤
    rw [Real.volume_ball]
    exact ⟨ENNReal.ofReal_pos.mpr (by linarith [mem_Ioi.mp hr]), ENNReal.ofReal_lt_top⟩
  · change volume (ball x r₁) = volume (ball x r₂) at heq
    rw [Real.volume_ball, Real.volume_ball] at heq
    linarith [(ENNReal.ofReal_eq_ofReal_iff (by linarith [mem_Ioi.mp hr₁])
      (by linarith [mem_Ioi.mp hr₂])).mp heq]
  · refine ⟨v.toReal / 2, half_pos (ENNReal.toReal_pos hv.1.ne' hv.2.ne), ?_⟩
    change volume (ball x (v.toReal / 2)) = v
    rw [Real.volume_ball, mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hv.2.ne]

/-- Negative witness: `Measure.dirac 0` on `ℝ` is not polynomially doubling. -/
theorem not_isPolyDoublingMeasure_dirac_real (d C : ℝ) :
    ¬ IsPolyDoublingMeasure (Measure.dirac (0 : ℝ)) d C := by
  intro h
  have h2 := h.measure_ball_mul_le (1 : ℝ) zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  have h01 : (0 : ℝ) ∉ ball (1 : ℝ) 1 := by simp [Real.dist_eq]
  have h02 : (0 : ℝ) ∈ ball (1 : ℝ) (2 * 1) := by norm_num [Real.dist_eq]
  rw [Measure.dirac_apply' _ measurableSet_ball, Measure.dirac_apply' _ measurableSet_ball,
    indicator_of_mem h02, indicator_of_notMem h01, mul_zero] at h2
  simp at h2

/-- Negative witness: `Measure.dirac 0` on `ℝ` does not satisfy `(Y)`. -/
theorem not_hasBijectiveBallVolume_dirac_real :
    ¬ HasBijectiveBallVolume (Measure.dirac (0 : ℝ)) := fun h ↦ by
  have := h.nullSingletonClass.measure_singleton (0 : ℝ); simp at this

end RealWitnesses

end MeasureTheory
