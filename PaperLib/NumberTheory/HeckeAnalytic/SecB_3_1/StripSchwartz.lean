/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Complex.VerticalStrip.Growth

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Vertical-Line Polynomial Growth and Holomorphic Uniformly Schwartz Strip Functions

This module supplies two reusable building blocks for contour analysis on open vertical strips
`Complex.HadamardThreeLines.verticalStrip a b`:

1. `Complex.HasPolynomialGrowthOnLine`: continuity and polynomial growth along a vertical line
   `σ + i ℝ`, its algebraic closure, a bridge from `TauCeti.HasVerticalStripGrowth`, and the
   fact that continuity along an interior vertical line precludes poles on that line.
2. `Complex.IsUniformSchwartzOnStrip`: holomorphic functions on `verticalStrip a b` whose
   iterated complex derivatives decay faster than every polynomial in `|Im s|` uniformly on
   every compact closed substrip `verticalClosedStrip a' b'`, together with the Cauchy-integral
   equivalence `Complex.isUniformSchwartzOnStrip_iff_rapidDecay`, algebraic/derivative closure,
   Gaussian examples, and vertical-line integrability against polynomially growing functions.

## Main declarations

- `Complex.HasPolynomialGrowthOnLine`, `Complex.hasPolynomialGrowthOnLine_def`,
  `Complex.hasPolynomialGrowthOnLine_iff_isBigO`, `Complex.hasPolynomialGrowthOnLine_const`,
  `Complex.HasPolynomialGrowthOnLine.of_hasVerticalStripGrowth`,
  `Complex.no_pole_on_verticalLine_of_continuous`.
- `Complex.IsUniformSchwartzOnStrip`, `Complex.isUniformSchwartzOnStrip_def`,
  `Complex.isUniformSchwartzOnStrip_iff_rapidDecay`,
  `Complex.IsUniformSchwartzOnStrip.exists_rapid_decay`,
  `Complex.IsUniformSchwartzOnStrip.exists_inv_pow_bound`,
  `Complex.IsUniformSchwartzOnStrip.exists_rpow_decay`,
  `Complex.isUniformSchwartzOnStrip_exp_mul_sq`, `Complex.isUniformSchwartzOnStrip_exp_sq`,
  `Complex.integrable_mul_of_hasPolynomialGrowthOnLine`.
-/

public section

open Complex.HadamardThreeLines Filter MeasureTheory Metric Set Topology
open scoped Asymptotics Real

namespace Complex

/-! ### 1. Vertical-Line Polynomial Growth and Pole-Free Vertical Lines -/

/-- A complex-valued function has polynomial growth along the vertical line `σ + i ℝ` if
`t ↦ f (σ + t * I)` is continuous and bounded by `C * (1 + |t|) ^ N` for some `C > 0` and
`N : ℕ`. -/
def HasPolynomialGrowthOnLine (f : ℂ → ℂ) (σ : ℝ) : Prop :=
  Continuous (fun t : ℝ ↦ f (σ + t * I)) ∧
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ C * (1 + |t|) ^ N

/-- Unfolding lemma for `HasPolynomialGrowthOnLine`. -/
theorem hasPolynomialGrowthOnLine_def {f : ℂ → ℂ} {σ : ℝ} :
    HasPolynomialGrowthOnLine f σ ↔
      Continuous (fun t : ℝ ↦ f (σ + t * I)) ∧
        ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ C * (1 + |t|) ^ N :=
  Iff.rfl

/-- Polynomial growth along a vertical line is equivalent to continuity together with an
asymptotic `O((1 + |t|) ^ β)` bound along `cocompact ℝ`. -/
theorem hasPolynomialGrowthOnLine_iff_isBigO {f : ℂ → ℂ} {σ : ℝ} :
    HasPolynomialGrowthOnLine f σ ↔
      Continuous (fun t : ℝ ↦ f (σ + t * I)) ∧
        ∃ β : ℝ, 0 ≤ β ∧
          (fun t : ℝ ↦ f (σ + t * I)) =O[cocompact ℝ] (fun t : ℝ ↦ (1 + |t|) ^ β) := by
  constructor
  · rintro ⟨hcont, C, N, hC, hbound⟩
    refine ⟨hcont, N, Nat.cast_nonneg N, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Eventually.of_forall fun t ↦ ?_⟩
    have h1 : 0 ≤ (1 + |t|) ^ (N : ℝ) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg h1, Real.rpow_natCast]
    exact hbound t
  · rintro ⟨hcont, β, _, hO⟩
    refine ⟨hcont, ?_⟩
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨C₁, hEv⟩ := hO
    obtain ⟨K, hKcomp, hK⟩ := Filter.mem_cocompact.mp hEv
    obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℝ)
    set M := max R 0
    have hcomp_cont : ContinuousOn (fun t : ℝ ↦ ‖f (σ + t * I)‖) (Icc (-M) M) :=
      hcont.norm.continuousOn
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcomp_cont).bddAbove
    set N : ℕ := Nat.ceil β
    set C : ℝ := max (max B 0) (max C₁ 0) + 1
    refine ⟨C, N, by positivity, fun t ↦ ?_⟩
    have hbase : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
    have hpow_ge : (1 : ℝ) ≤ (1 + |t|) ^ N := one_le_pow₀ hbase
    by_cases ht : t ∈ Icc (-M) M
    · have hfB : ‖f (σ + t * I)‖ ≤ B := hB ⟨t, ht, rfl⟩
      have hBC : B ≤ C := by
        dsimp only [C]
        linarith [le_max_left B 0, le_max_left (max B 0) (max C₁ 0)]
      calc
        ‖f (σ + t * I)‖ ≤ B := hfB
        _ ≤ C := hBC
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (1 + |t|) ^ N := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    · have htK : t ∈ Kᶜ := by
        intro hmem
        have hball : t ∈ closedBall (0 : ℝ) R := hR hmem
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hball
        exact ht ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
      have h1 : ‖f (σ + t * I)‖ ≤ C₁ * ‖(1 + |t|) ^ β‖ := hK htK
      have hrpow_nn : 0 ≤ (1 + |t|) ^ β := Real.rpow_nonneg (by positivity) β
      rw [Real.norm_of_nonneg hrpow_nn] at h1
      have hrpow_le : (1 + |t|) ^ β ≤ (1 + |t|) ^ N := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil β)
      have hC₁C : C₁ ≤ C := by
        dsimp only [C]
        linarith [le_max_left C₁ 0, le_max_right (max B 0) (max C₁ 0)]
      calc
        ‖f (σ + t * I)‖ ≤ C₁ * (1 + |t|) ^ β := h1
        _ ≤ C * (1 + |t|) ^ β := mul_le_mul_of_nonneg_right hC₁C hrpow_nn
        _ ≤ C * (1 + |t|) ^ N := mul_le_mul_of_nonneg_left hrpow_le (by positivity)

/-- Constant functions have polynomial growth along every vertical line. -/
@[simp]
theorem hasPolynomialGrowthOnLine_const (c : ℂ) (σ : ℝ) :
    HasPolynomialGrowthOnLine (fun _ ↦ c) σ :=
  ⟨continuous_const, ‖c‖ + 1, 0, by positivity, fun _ ↦ by simp⟩

namespace HasPolynomialGrowthOnLine

variable {f g : ℂ → ℂ} {σ : ℝ}

/-- Extract vertical continuity from `HasPolynomialGrowthOnLine`. -/
theorem continuous (hf : HasPolynomialGrowthOnLine f σ) :
    Continuous (fun t : ℝ ↦ f (σ + t * I)) :=
  hf.1

/-- Construct `HasPolynomialGrowthOnLine` from continuity and an explicit polynomial bound. -/
theorem of_bound (hc : Continuous (fun t : ℝ ↦ f (σ + t * I))) {C : ℝ} {N : ℕ} (hC : 0 < C)
    (hb : ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ C * (1 + |t|) ^ N) :
    HasPolynomialGrowthOnLine f σ :=
  ⟨hc, C, N, hC, hb⟩

/-- Construct `HasPolynomialGrowthOnLine` from continuity and a uniform bound along the line. -/
theorem of_bounded (hc : Continuous (fun t : ℝ ↦ f (σ + t * I))) {C : ℝ} (hC : 0 < C)
    (hb : ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ C) :
    HasPolynomialGrowthOnLine f σ :=
  ⟨hc, C, 0, hC, fun t ↦ by simpa only [pow_zero, mul_one] using hb t⟩

/-- Addition preserves vertical-line polynomial growth. -/
theorem add (hf : HasPolynomialGrowthOnLine f σ) (hg : HasPolynomialGrowthOnLine g σ) :
    HasPolynomialGrowthOnLine (fun s ↦ f s + g s) σ := by
  obtain ⟨hcf, Cf, Nf, hCf, hbf⟩ := hf
  obtain ⟨hcg, Cg, Ng, hCg, hbg⟩ := hg
  refine ⟨hcf.add hcg, Cf + Cg, max Nf Ng, add_pos hCf hCg, fun t ↦ ?_⟩
  have h1 : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  calc
    ‖f (σ + t * I) + g (σ + t * I)‖ ≤ ‖f (σ + t * I)‖ + ‖g (σ + t * I)‖ := norm_add_le _ _
    _ ≤ Cf * (1 + |t|) ^ Nf + Cg * (1 + |t|) ^ Ng := add_le_add (hbf t) (hbg t)
    _ ≤ Cf * (1 + |t|) ^ max Nf Ng + Cg * (1 + |t|) ^ max Nf Ng := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = (Cf + Cg) * (1 + |t|) ^ max Nf Ng := (add_mul _ _ _).symm

/-- Negation preserves vertical-line polynomial growth. -/
theorem neg (hf : HasPolynomialGrowthOnLine f σ) :
    HasPolynomialGrowthOnLine (fun s ↦ -f s) σ := by
  obtain ⟨hc, C, N, hC, hb⟩ := hf
  exact ⟨hc.neg, C, N, hC, fun t ↦ by simpa only [norm_neg] using hb t⟩

/-- Subtraction preserves vertical-line polynomial growth. -/
theorem sub (hf : HasPolynomialGrowthOnLine f σ) (hg : HasPolynomialGrowthOnLine g σ) :
    HasPolynomialGrowthOnLine (fun s ↦ f s - g s) σ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplication preserves vertical-line polynomial growth. -/
theorem mul (hf : HasPolynomialGrowthOnLine f σ) (hg : HasPolynomialGrowthOnLine g σ) :
    HasPolynomialGrowthOnLine (fun s ↦ f s * g s) σ := by
  obtain ⟨hcf, Cf, Nf, hCf, hbf⟩ := hf
  obtain ⟨hcg, Cg, Ng, hCg, hbg⟩ := hg
  refine ⟨hcf.mul hcg, Cf * Cg, Nf + Ng, mul_pos hCf hCg, fun t ↦ ?_⟩
  calc
    ‖f (σ + t * I) * g (σ + t * I)‖ = ‖f (σ + t * I)‖ * ‖g (σ + t * I)‖ := norm_mul _ _
    _ ≤ (Cf * (1 + |t|) ^ Nf) * (Cg * (1 + |t|) ^ Ng) :=
      mul_le_mul (hbf t) (hbg t) (norm_nonneg _) (by positivity)
    _ = (Cf * Cg) * (1 + |t|) ^ (Nf + Ng) := by rw [pow_add]; ring

/-- Scalar multiplication preserves vertical-line polynomial growth. -/
theorem const_mul (hf : HasPolynomialGrowthOnLine f σ) (c : ℂ) :
    HasPolynomialGrowthOnLine (fun s ↦ c * f s) σ :=
  (hasPolynomialGrowthOnLine_const c σ).mul hf

/-- Natural powers preserve vertical-line polynomial growth. -/
theorem pow (hf : HasPolynomialGrowthOnLine f σ) (n : ℕ) :
    HasPolynomialGrowthOnLine (fun s ↦ f s ^ n) σ := by
  induction n with
  | zero => simpa only [pow_zero] using hasPolynomialGrowthOnLine_const 1 σ
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- A function with global vertical-strip growth (`TauCeti.HasVerticalStripGrowth`) that is
continuous along `σ + i ℝ` has polynomial growth on that line. -/
theorem of_hasVerticalStripGrowth (hg : TauCeti.HasVerticalStripGrowth f)
    (hcont : Continuous (fun t : ℝ ↦ f (σ + t * I))) :
    HasPolynomialGrowthOnLine f σ := by
  rw [hasPolynomialGrowthOnLine_iff_isBigO]
  obtain ⟨C, _, A, hA, T₀, _, hbound⟩ := hg.exists_bound (le_refl σ)
  refine ⟨hcont, A, hA, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.mem_cocompact.mpr ⟨Icc (-T₀) T₀, isCompact_Icc, fun t ht ↦ ?_⟩⟩
  have hT₀ : T₀ ≤ |t| := by
    by_contra hlt
    push Not at hlt
    exact ht (abs_le.mp hlt.le)
  have hre : ((σ : ℂ) + (t : ℂ) * I).re ∈ Icc σ σ := by simp
  have him : T₀ ≤ |((σ : ℂ) + (t : ℂ) * I).im| := by simpa using hT₀
  have hval := hbound ((σ : ℂ) + (t : ℂ) * I) hre him
  have hrpow_nn : 0 ≤ (1 + |t|) ^ A := Real.rpow_nonneg (by positivity) A
  change ‖f ((σ : ℂ) + t * I)‖ ≤ C * ‖(1 + |t|) ^ A‖
  rw [Real.norm_of_nonneg hrpow_nn]
  simpa using hval

end HasPolynomialGrowthOnLine

/-- If `f` is continuous along the vertical line `σ + i ℝ` at `t₀`, then `f` cannot have a pole
(`meromorphicOrderAt < 0`) at `σ + t₀ * I`. -/
theorem meromorphicOrderAt_nonneg_of_continuousAt_vertical {f : ℂ → ℂ} {σ t₀ : ℝ}
    (hc : ContinuousAt (fun t : ℝ ↦ f (σ + t * I)) t₀) :
    0 ≤ meromorphicOrderAt f (σ + t₀ * I) := by
  by_contra hlt
  push Not at hlt
  have hcob := tendsto_cobounded_of_meromorphicOrderAt_neg hlt
  have hnorm_top : Tendsto (fun z : ℂ ↦ ‖f z‖) (𝓝[≠] ((σ : ℂ) + t₀ * I)) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr hcob
  have hline : Tendsto (fun t : ℝ ↦ (σ : ℂ) + t * I) (𝓝[≠] t₀) (𝓝[≠] ((σ : ℂ) + t₀ * I)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun t : ℝ ↦ (σ : ℂ) + t * I) :=
        continuous_const.add (continuous_ofReal.mul continuous_const)
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro heq
      apply ht
      have := congrArg Complex.im heq
      simpa using this
  have hdiv : Tendsto (fun t : ℝ ↦ ‖f (σ + t * I)‖) (𝓝[≠] t₀) atTop := hnorm_top.comp hline
  have hconv : Tendsto (fun t : ℝ ↦ ‖f (σ + t * I)‖) (𝓝[≠] t₀) (𝓝 ‖f (σ + t₀ * I)‖) :=
    hc.norm.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop hdiv _ hconv

/-- A function whose restriction to a vertical line `σ + i ℝ` is continuous has no poles on that
vertical line. -/
theorem no_pole_on_verticalLine_of_continuous {f : ℂ → ℂ} {σ : ℝ}
    (hc : Continuous (fun t : ℝ ↦ f (σ + t * I))) :
    ∀ t : ℝ, 0 ≤ meromorphicOrderAt f (σ + t * I) := fun _ ↦
  meromorphicOrderAt_nonneg_of_continuousAt_vertical hc.continuousAt

/-! ### 2. Holomorphic Uniformly Schwartz Functions on Vertical Strips -/

/-- A function `Φ : ℂ → ℂ` is holomorphic and uniformly Schwartz on the open vertical strip
`verticalStrip a b` if it is complex differentiable on `verticalStrip a b` and every iterated
complex derivative decays faster than every polynomial in `|Im s|` uniformly on every compact
closed substrip `verticalClosedStrip a' b'` with `a < a'` and `b' < b`. -/
def IsUniformSchwartzOnStrip (Φ : ℂ → ℂ) (a b : ℝ) : Prop :=
  DifferentiableOn ℂ Φ (verticalStrip a b) ∧
    ∀ a' b' : ℝ, a < a' → b' < b → ∀ m n : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ s ∈ verticalClosedStrip a' b', (1 + |s.im|) ^ n * ‖iteratedDeriv m Φ s‖ ≤ C

/-- Unfolding lemma for `IsUniformSchwartzOnStrip`. -/
theorem isUniformSchwartzOnStrip_def {Φ : ℂ → ℂ} {a b : ℝ} :
    IsUniformSchwartzOnStrip Φ a b ↔
      DifferentiableOn ℂ Φ (verticalStrip a b) ∧
        ∀ a' b' : ℝ, a < a' → b' < b → ∀ m n : ℕ,
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ s ∈ verticalClosedStrip a' b', (1 + |s.im|) ^ n * ‖iteratedDeriv m Φ s‖ ≤ C :=
  Iff.rfl

/-- Cauchy-integral equivalence: a holomorphic function on an open vertical strip is uniformly
Schwartz on the strip if and only if the function itself (`m = 0`) decays rapidly in `|Im s|`
uniformly on every compact closed substrip. -/
theorem isUniformSchwartzOnStrip_iff_rapidDecay {Φ : ℂ → ℂ} {a b : ℝ} :
    IsUniformSchwartzOnStrip Φ a b ↔
      DifferentiableOn ℂ Φ (verticalStrip a b) ∧
        ∀ a' b' : ℝ, a < a' → b' < b → ∀ n : ℕ,
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ s ∈ verticalClosedStrip a' b', (1 + |s.im|) ^ n * ‖Φ s‖ ≤ C := by
  constructor
  · rintro ⟨hd, hS⟩
    refine ⟨hd, fun a' b' ha' hb' n ↦ ?_⟩
    simpa only [iteratedDeriv_zero] using hS a' b' ha' hb' 0 n
  · rintro ⟨hd, hdec⟩
    refine ⟨hd, fun a' b' ha' hb' m n ↦ ?_⟩
    set r : ℝ := min (a' - a) (b - b') / 2
    have hr : 0 < r := half_pos (lt_min (sub_pos.mpr ha') (sub_pos.mpr hb'))
    have hr_le_a : 2 * r ≤ a' - a := by
      dsimp only [r]
      linarith [min_le_left (a' - a) (b - b')]
    have hr_le_b : 2 * r ≤ b - b' := by
      dsimp only [r]
      linarith [min_le_right (a' - a) (b - b')]
    have ha'' : a < a' - r := by linarith
    have hb'' : b' + r < b := by linarith
    obtain ⟨C, hC, hCbound⟩ := hdec (a' - r) (b' + r) ha'' hb'' n
    refine ⟨(1 + r) ^ n * (m.factorial : ℝ) / r ^ m * C, by positivity, fun s hs ↦ ?_⟩
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hs
    have hball_sub : closedBall s r ⊆ verticalStrip a b := by
      intro w hw
      rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
      have hdist : |w.re - s.re| ≤ r :=
        (Complex.abs_re_le_norm (w - s)).trans (by simpa [dist_eq_norm] using hw)
      rw [abs_le] at hdist
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdiff_ball : DifferentiableOn ℂ Φ (closedBall s r) := hd.mono hball_sub
    have hcauchy := hdiff_ball.circleIntegral_one_div_sub_center_pow_smul hr m
    have hnorm_lhs :
        ‖∮ z in C(s, r), (1 / (z - s) ^ (m + 1)) • Φ z‖ ≤
          2 * π * r * (C / (r ^ (m + 1) * (1 + |s.im|) ^ n) * (1 + r) ^ n) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr.le (fun z hz ↦ ?_)
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hzw_sub : z ∈ verticalClosedStrip (a' - r) (b' + r) := by
        rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
        have hre : |z.re - s.re| ≤ r :=
          (Complex.abs_re_le_norm (z - s)).trans hz.le
        rw [abs_le] at hre
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have him_diff : |s.im| ≤ |z.im| + r := by
        have him : |z.im - s.im| ≤ r :=
          (Complex.abs_im_le_norm (z - s)).trans hz.le
        have := abs_sub_abs_le_abs_sub s.im z.im
        rw [abs_sub_comm] at this
        linarith
      have him_scale : 1 + |s.im| ≤ (1 + r) * (1 + |z.im|) := by
        nlinarith [abs_nonneg z.im, hr]
      have hpow_scale : (1 + |s.im|) ^ n ≤ (1 + r) ^ n * (1 + |z.im|) ^ n := by
        calc
          (1 + |s.im|) ^ n ≤ ((1 + r) * (1 + |z.im|)) ^ n :=
            pow_le_pow_left₀ (by positivity) him_scale n
          _ = (1 + r) ^ n * (1 + |z.im|) ^ n := mul_pow _ _ _
      have hΦz' : ‖Φ z‖ ≤ C * (1 + r) ^ n / (1 + |s.im|) ^ n := by
        rw [le_div_iff₀ (by positivity)]
        calc
          ‖Φ z‖ * (1 + |s.im|) ^ n ≤ ‖Φ z‖ * ((1 + r) ^ n * (1 + |z.im|) ^ n) :=
            mul_le_mul_of_nonneg_left hpow_scale (norm_nonneg _)
          _ = (1 + r) ^ n * ((1 + |z.im|) ^ n * ‖Φ z‖) := by ring
          _ ≤ (1 + r) ^ n * C := mul_le_mul_of_nonneg_left (hCbound z hzw_sub) (by positivity)
          _ = C * (1 + r) ^ n := mul_comm _ _
      rw [norm_smul, one_div, norm_inv, norm_pow, hz]
      calc
        (r ^ (m + 1))⁻¹ * ‖Φ z‖ ≤ (r ^ (m + 1))⁻¹ * (C * (1 + r) ^ n / (1 + |s.im|) ^ n) :=
          mul_le_mul_of_nonneg_left hΦz' (by positivity)
        _ = C / (r ^ (m + 1) * (1 + |s.im|) ^ n) * (1 + r) ^ n := by ring
    have hnorm_rhs :
        ‖(2 * π * I / (m.factorial : ℂ)) • iteratedDeriv m Φ s‖ =
          2 * π / (m.factorial : ℝ) * ‖iteratedDeriv m Φ s‖ := by
      rw [norm_smul, norm_div, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, Complex.norm_natCast]
    rw [hcauchy, hnorm_rhs] at hnorm_lhs
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    have hstep :
        ‖iteratedDeriv m Φ s‖ ≤
          (1 + r) ^ n * (m.factorial : ℝ) / (r ^ m * (1 + |s.im|) ^ n) * C := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_lhs (show (0 : ℝ) ≤ m.factorial / (2 * π) by
        positivity)
      have hlhs : (m.factorial : ℝ) / (2 * π) * (2 * π / m.factorial * ‖iteratedDeriv m Φ s‖) =
          ‖iteratedDeriv m Φ s‖ := by
        field_simp [h2pi_pos.ne', hfac_pos.ne']
      have hrhs : (m.factorial : ℝ) / (2 * π) *
          (2 * π * r * (C / (r ^ (m + 1) * (1 + |s.im|) ^ n) * (1 + r) ^ n)) =
          (1 + r) ^ n * (m.factorial : ℝ) / (r ^ m * (1 + |s.im|) ^ n) * C := by
        rw [pow_succ]
        field_simp [h2pi_pos.ne', hfac_pos.ne', hr.ne']
      linarith
    calc
      (1 + |s.im|) ^ n * ‖iteratedDeriv m Φ s‖
          ≤ (1 + |s.im|) ^ n *
              ((1 + r) ^ n * (m.factorial : ℝ) / (r ^ m * (1 + |s.im|) ^ n) * C) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (1 + r) ^ n * (m.factorial : ℝ) / r ^ m * C := by
        have hpos : (1 + |s.im|) ^ n ≠ 0 := by positivity
        field_simp [hpos, hr.ne']

namespace IsUniformSchwartzOnStrip

variable {Φ Ψ : ℂ → ℂ} {a b : ℝ}

/-- Extract complex differentiability on `verticalStrip a b`. -/
theorem differentiableOn (hΦ : IsUniformSchwartzOnStrip Φ a b) :
    DifferentiableOn ℂ Φ (verticalStrip a b) :=
  hΦ.1

/-- A uniformly Schwartz function on an open vertical strip is analytic on the strip. -/
theorem analyticOnNhd (hΦ : IsUniformSchwartzOnStrip Φ a b) :
    AnalyticOnNhd ℂ Φ (verticalStrip a b) :=
  hΦ.1.analyticOnNhd (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b)

/-- A uniformly Schwartz function on an open vertical strip is continuous on the strip. -/
theorem continuousOn (hΦ : IsUniformSchwartzOnStrip Φ a b) :
    ContinuousOn Φ (verticalStrip a b) :=
  hΦ.1.continuousOn

/-- Shrinking the vertical strip preserves `IsUniformSchwartzOnStrip`. -/
theorem mono (hΦ : IsUniformSchwartzOnStrip Φ a b) {a₁ b₁ : ℝ} (ha : a ≤ a₁) (hb : b₁ ≤ b) :
    IsUniformSchwartzOnStrip Φ a₁ b₁ := by
  refine ⟨hΦ.1.mono fun z hz ↦ ?_, fun a' b' ha' hb' m n ↦
    hΦ.2 a' b' (ha.trans_lt ha') (hb'.trans_le hb) m n⟩
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] at hz ⊢
  exact ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩

/-- Uniform polynomial rapid decay of `Φ (σ + t * I)` on any compact closed substrip
`[a', b'] ⊂ (a, b)`. -/
theorem exists_rapid_decay (hΦ : IsUniformSchwartzOnStrip Φ a b)
    {a' b' : ℝ} (ha' : a < a') (hb' : b' < b) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a' b', ∀ t : ℝ, ‖Φ (σ + t * I)‖ * (1 + |t|) ^ N ≤ C := by
  obtain ⟨C₀, hC₀, hbound⟩ := hΦ.2 a' b' ha' hb' 0 N
  refine ⟨C₀ + 1, by linarith, fun σ hσ t ↦ ?_⟩
  have hmem : (σ : ℂ) + t * I ∈ verticalClosedStrip a' b' := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
    simpa using hσ
  have hval := hbound ((σ : ℂ) + t * I) hmem
  simp only [iteratedDeriv_zero, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
    I_re, mul_zero, add_zero, zero_add] at hval
  linarith

/-- Uniform `|t|⁻¹`-power decay of `Φ (σ + t * I)` on any compact closed substrip
`[a', b'] ⊂ (a, b)` for `t ≠ 0`. -/
theorem exists_inv_pow_bound (hΦ : IsUniformSchwartzOnStrip Φ a b)
    {a' b' : ℝ} (ha' : a < a') (hb' : b' < b) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a' b', ∀ t : ℝ, t ≠ 0 → ‖Φ (σ + t * I)‖ ≤ C / |t| ^ N := by
  obtain ⟨C, hC, hdec⟩ := hΦ.exists_rapid_decay ha' hb' N
  refine ⟨C, hC, fun σ hσ t ht ↦ ?_⟩
  have htpos : 0 < |t| := abs_pos.mpr ht
  rw [le_div_iff₀ (pow_pos htpos N)]
  have hpow : |t| ^ N ≤ (1 + |t|) ^ N := pow_le_pow_left₀ htpos.le (by linarith) N
  exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans (hdec σ hσ t)

/-- Uniform real-power decay `‖Φ (σ + t * I)‖ ≤ C * (1 + |t|) ^ (-r)` on any compact closed
substrip `[a', b'] ⊂ (a, b)`. -/
theorem exists_rpow_decay (hΦ : IsUniformSchwartzOnStrip Φ a b)
    {a' b' : ℝ} (ha' : a < a') (hb' : b' < b) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a' b', ∀ t : ℝ, ‖Φ (σ + t * I)‖ ≤ C * (1 + |t|) ^ (-r) := by
  set N : ℕ := Nat.ceil (max r 0)
  obtain ⟨C, hC, hdec⟩ := hΦ.exists_rapid_decay ha' hb' N
  refine ⟨C, hC, fun σ hσ t ↦ ?_⟩
  have h1 : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hpos : 0 < 1 + |t| := by positivity
  have hrN : r ≤ (N : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  have hrpow : (1 + |t|) ^ r ≤ (1 + |t|) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 hrN
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos r)]
  exact (mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)).trans (hdec σ hσ t)

/-- Addition preserves `IsUniformSchwartzOnStrip`. -/
theorem add (hΦ : IsUniformSchwartzOnStrip Φ a b) (hΨ : IsUniformSchwartzOnStrip Ψ a b) :
    IsUniformSchwartzOnStrip (fun s ↦ Φ s + Ψ s) a b := by
  rw [isUniformSchwartzOnStrip_iff_rapidDecay] at hΦ hΨ ⊢
  refine ⟨hΦ.1.add hΨ.1, fun a' b' ha' hb' n ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := hΦ.2 a' b' ha' hb' n
  obtain ⟨C₂, hC₂, hb₂⟩ := hΨ.2 a' b' ha' hb' n
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun s hs ↦ ?_⟩
  calc
    (1 + |s.im|) ^ n * ‖Φ s + Ψ s‖ ≤ (1 + |s.im|) ^ n * (‖Φ s‖ + ‖Ψ s‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1 + |s.im|) ^ n * ‖Φ s‖ + (1 + |s.im|) ^ n * ‖Ψ s‖ := mul_add _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hb₁ s hs) (hb₂ s hs)

/-- Negation preserves `IsUniformSchwartzOnStrip`. -/
theorem neg (hΦ : IsUniformSchwartzOnStrip Φ a b) :
    IsUniformSchwartzOnStrip (fun s ↦ -Φ s) a b := by
  rw [isUniformSchwartzOnStrip_iff_rapidDecay] at hΦ ⊢
  refine ⟨hΦ.1.neg, fun a' b' ha' hb' n ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hΦ.2 a' b' ha' hb' n
  exact ⟨C, hC, fun s hs ↦ by simpa only [norm_neg] using hb s hs⟩

/-- Subtraction preserves `IsUniformSchwartzOnStrip`. -/
theorem sub (hΦ : IsUniformSchwartzOnStrip Φ a b) (hΨ : IsUniformSchwartzOnStrip Ψ a b) :
    IsUniformSchwartzOnStrip (fun s ↦ Φ s - Ψ s) a b := by
  simpa only [sub_eq_add_neg] using hΦ.add hΨ.neg

/-- Constant scalar multiplication preserves `IsUniformSchwartzOnStrip`. -/
theorem const_mul (hΦ : IsUniformSchwartzOnStrip Φ a b) (c : ℂ) :
    IsUniformSchwartzOnStrip (fun s ↦ c * Φ s) a b := by
  rw [isUniformSchwartzOnStrip_iff_rapidDecay] at hΦ ⊢
  refine ⟨hΦ.1.const_mul c, fun a' b' ha' hb' n ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hΦ.2 a' b' ha' hb' n
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun s hs ↦ ?_⟩
  calc
    (1 + |s.im|) ^ n * ‖c * Φ s‖ = ‖c‖ * ((1 + |s.im|) ^ n * ‖Φ s‖) := by rw [norm_mul]; ring
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg c)

/-- Multiplication preserves `IsUniformSchwartzOnStrip`. -/
theorem mul (hΦ : IsUniformSchwartzOnStrip Φ a b) (hΨ : IsUniformSchwartzOnStrip Ψ a b) :
    IsUniformSchwartzOnStrip (fun s ↦ Φ s * Ψ s) a b := by
  rw [isUniformSchwartzOnStrip_iff_rapidDecay] at hΦ hΨ ⊢
  refine ⟨hΦ.1.mul hΨ.1, fun a' b' ha' hb' n ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := hΦ.2 a' b' ha' hb' n
  obtain ⟨C₂, hC₂, hb₂⟩ := hΨ.2 a' b' ha' hb' 0
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun s hs ↦ ?_⟩
  have h2 : ‖Ψ s‖ ≤ C₂ := by simpa only [pow_zero, one_mul] using hb₂ s hs
  calc
    (1 + |s.im|) ^ n * ‖Φ s * Ψ s‖ = ((1 + |s.im|) ^ n * ‖Φ s‖) * ‖Ψ s‖ := by rw [norm_mul]; ring
    _ ≤ C₁ * C₂ := mul_le_mul (hb₁ s hs) h2 (norm_nonneg _) hC₁

/-- Every iterated complex derivative of a uniformly Schwartz function on `verticalStrip a b` is
again uniformly Schwartz on `verticalStrip a b`. -/
theorem iteratedDeriv (hΦ : IsUniformSchwartzOnStrip Φ a b) (k : ℕ) :
    IsUniformSchwartzOnStrip (_root_.iteratedDeriv k Φ) a b := by
  have hopen := TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b
  have hcd : ContDiffOn ℂ (⊤ : ℕ∞) Φ (verticalStrip a b) := hΦ.1.contDiffOn hopen
  have hdiff_within :
      DifferentiableOn ℂ (iteratedDerivWithin k Φ (verticalStrip a b)) (verticalStrip a b) :=
    hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast WithTop.coe_lt_top k)
      hopen.uniqueDiffOn
  have hdiff : DifferentiableOn ℂ (_root_.iteratedDeriv k Φ) (verticalStrip a b) :=
    hdiff_within.congr fun z hz ↦
      (iteratedDerivWithin_eq_iteratedDeriv hopen.uniqueDiffOn
        ((hcd.contDiffAt (hopen.mem_nhds hz)).of_le (by exact_mod_cast le_top)) hz).symm
  rw [isUniformSchwartzOnStrip_iff_rapidDecay]
  exact ⟨hdiff, fun a' b' ha' hb' n ↦ hΦ.2 a' b' ha' hb' k n⟩

/-- Complex differentiation preserves `IsUniformSchwartzOnStrip`. -/
theorem deriv (hΦ : IsUniformSchwartzOnStrip Φ a b) :
    IsUniformSchwartzOnStrip (_root_.deriv Φ) a b := by
  simpa only [iteratedDeriv_one] using hΦ.iteratedDeriv 1

/-- Complex translation shifts the vertical strip of a uniformly Schwartz function by `-c.re`. -/
theorem comp_add_const (hΦ : IsUniformSchwartzOnStrip Φ a b) (c : ℂ) :
    IsUniformSchwartzOnStrip (fun s ↦ Φ (s + c)) (a - c.re) (b - c.re) := by
  rw [isUniformSchwartzOnStrip_iff_rapidDecay] at hΦ ⊢
  refine ⟨?_, fun a' b' ha' hb' n ↦ ?_⟩
  · refine hΦ.1.comp (differentiableOn_id.add (differentiableOn_const c)) fun z hz ↦ ?_
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] at hz ⊢
    exact ⟨by simp only [add_re]; linarith [hz.1], by simp only [add_re]; linarith [hz.2]⟩
  · obtain ⟨C, hC, hb⟩ := hΦ.2 (a' + c.re) (b' + c.re) (by linarith) (by linarith) n
    refine ⟨(1 + |c.im|) ^ n * C, by positivity, fun s hs ↦ ?_⟩
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hs
    have hmem : s + c ∈ verticalClosedStrip (a' + c.re) (b' + c.re) := by
      rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
      exact ⟨by simp only [add_re]; linarith [hs.1], by simp only [add_re]; linarith [hs.2]⟩
    have him : 1 + |s.im| ≤ (1 + |c.im|) * (1 + |(s + c).im|) := by
      have htri : |s.im| ≤ |(s + c).im| + |c.im| := by
        have h := abs_add_le (s.im + c.im) (-c.im)
        simpa only [add_neg_cancel_right, abs_neg, add_im] using h
      nlinarith [abs_nonneg c.im, abs_nonneg (s + c).im]
    calc
      (1 + |s.im|) ^ n * ‖Φ (s + c)‖
          ≤ ((1 + |c.im|) * (1 + |(s + c).im|)) ^ n * ‖Φ (s + c)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) him n) (norm_nonneg _)
      _ = (1 + |c.im|) ^ n * ((1 + |(s + c).im|) ^ n * ‖Φ (s + c)‖) := by rw [mul_pow]; ring
      _ ≤ (1 + |c.im|) ^ n * C := mul_le_mul_of_nonneg_left (hb (s + c) hmem) (by positivity)

end IsUniformSchwartzOnStrip

/-- For every `c > 0`, the entire Gaussian `s ↦ Complex.exp (c * s ^ 2)` is uniformly Schwartz on
every vertical strip `verticalStrip a b`. -/
theorem isUniformSchwartzOnStrip_exp_mul_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    IsUniformSchwartzOnStrip (fun s : ℂ ↦ Complex.exp (c * s ^ 2)) a b := by
  rw [isUniformSchwartzOnStrip_iff_rapidDecay]
  refine ⟨((differentiable_id.pow 2).const_mul (c : ℂ)).cexp.differentiableOn,
    fun a' b' _ _ n ↦ ?_⟩
  set M : ℝ := max |a'| |b'|
  set K : ℝ := Real.exp (c * M ^ 2) * (2 ^ n * (2 + (n.factorial : ℝ) / c ^ n))
  refine ⟨K, by positivity, fun s hs ↦ ?_⟩
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hs
  have hre : s.re ^ 2 ≤ M ^ 2 := by
    have habs : |s.re| ≤ M := abs_le_max_abs_abs hs.1 hs.2
    nlinarith [sq_abs s.re, abs_nonneg s.re]
  have hnorm_exp :
      ‖Complex.exp (c * s ^ 2)‖ ≤ Real.exp (c * M ^ 2) * Real.exp (-(c * s.im ^ 2)) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre_sq : ((c : ℂ) * s ^ 2).re = c * (s.re ^ 2 - s.im ^ 2) := by
      simp [sq, mul_re]
    rw [hre_sq]
    nlinarith
  have hfac : (c * s.im ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (c * s.im ^ 2) :=
    Real.pow_div_factorial_le_exp (c * s.im ^ 2) (by positivity) n
  have him_pow : s.im ^ (2 * n) * Real.exp (-(c * s.im ^ 2)) ≤ (n.factorial : ℝ) / c ^ n := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 : s.im ^ (2 * n) = (c * s.im ^ 2) ^ n / c ^ n := by
      rw [mul_pow, pow_mul]
      have hcn : c ^ n ≠ 0 := by positivity
      field_simp [hcn]
    rw [h1]
    have h2 : (c * s.im ^ 2) ^ n ≤ (n.factorial : ℝ) * Real.exp (c * s.im ^ 2) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hfac
      linarith
    calc
      (c * s.im ^ 2) ^ n / c ^ n ≤ (n.factorial : ℝ) * Real.exp (c * s.im ^ 2) / c ^ n :=
        div_le_div_of_nonneg_right h2 (by positivity)
      _ = (n.factorial : ℝ) / c ^ n * Real.exp (c * s.im ^ 2) := by ring
  have h1t : (1 + |s.im|) ^ n ≤ 2 ^ n * (2 + s.im ^ (2 * n)) := by
    have hmax : (1 + |s.im|) ^ n ≤ (2 * max 1 |s.im|) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 |s.im|, le_max_right 1 |s.im|]) n
    rw [mul_pow] at hmax
    have hmp : (max 1 |s.im|) ^ n ≤ 2 + s.im ^ (2 * n) := by
      rcases le_total 1 |s.im| with hge | hle
      · rw [max_eq_right hge]
        have hle_sq : |s.im| ≤ s.im ^ 2 := by nlinarith [sq_abs s.im]
        have hpow_le : |s.im| ^ n ≤ (s.im ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg _) hle_sq n
        rw [← pow_mul] at hpow_le
        linarith
      · rw [max_eq_left hle, one_pow]
        have hnn : 0 ≤ s.im ^ (2 * n) := by rw [pow_mul]; positivity
        linarith
    exact hmax.trans (mul_le_mul_of_nonneg_left hmp (by positivity))
  have hexp_le1 : Real.exp (-(c * s.im ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s.im])
  have h2n_nn : 0 ≤ 2 + s.im ^ (2 * n) := by
    have : 0 ≤ s.im ^ (2 * n) := by rw [pow_mul]; positivity
    linarith
  calc
    (1 + |s.im|) ^ n * ‖Complex.exp (c * s ^ 2)‖
        ≤ (2 ^ n * (2 + s.im ^ (2 * n))) *
            (Real.exp (c * M ^ 2) * Real.exp (-(c * s.im ^ 2))) :=
      mul_le_mul h1t hnorm_exp (norm_nonneg _) (mul_nonneg (by positivity) h2n_nn)
    _ = Real.exp (c * M ^ 2) *
          (2 ^ n * (2 * Real.exp (-(c * s.im ^ 2)) +
            s.im ^ (2 * n) * Real.exp (-(c * s.im ^ 2)))) :=
      by ring
    _ ≤ Real.exp (c * M ^ 2) * (2 ^ n * (2 * 1 + (n.factorial : ℝ) / c ^ n)) := by
      gcongr
    _ = K := by dsimp only [K]; ring

/-- The entire Gaussian `s ↦ Complex.exp (s ^ 2)` is uniformly Schwartz on every vertical strip. -/
theorem isUniformSchwartzOnStrip_exp_sq (a b : ℝ) :
    IsUniformSchwartzOnStrip (fun s : ℂ ↦ Complex.exp (s ^ 2)) a b := by
  simpa only [ofReal_one, one_mul] using isUniformSchwartzOnStrip_exp_mul_sq one_pos a b

/-- The product of a function with polynomial growth on `σ + i ℝ` and a uniformly Schwartz
function on `verticalStrip a b` (`a < σ < b`) is Lebesgue integrable along the vertical line. -/
theorem integrable_mul_of_hasPolynomialGrowthOnLine {f Φ : ℂ → ℂ} {a b σ : ℝ}
    (hσa : a < σ) (hσb : σ < b)
    (hf : HasPolynomialGrowthOnLine f σ) (hΦ : IsUniformSchwartzOnStrip Φ a b) :
    Integrable (fun t : ℝ ↦ f (σ + t * I) * Φ (σ + t * I)) := by
  obtain ⟨hcf, Cf, Nf, hCf, hbf⟩ := hf
  obtain ⟨CΦ, hCΦ, hdec⟩ := hΦ.exists_rapid_decay hσa hσb (Nf + 2)
  have hcontΦ : Continuous (fun t : ℝ ↦ Φ (σ + t * I)) := by
    have hline : Continuous (fun t : ℝ ↦ (σ : ℂ) + t * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact hΦ.continuousOn.comp_continuous hline fun t ↦ by
      rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
      simpa using And.intro hσa hσb
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (Cf * CΦ))
    (hcf.mul hcontΦ).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have h1 : 0 < 1 + |t| := by positivity
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    have : 1 + t ^ 2 = 1 + |t| ^ 2 := by rw [sq_abs]
    nlinarith [abs_nonneg t]
  have hΦ_bound : ‖Φ (σ + t * I)‖ ≤ CΦ / (1 + |t|) ^ (Nf + 2) := by
    rw [le_div_iff₀ (pow_pos h1 _)]
    exact hdec σ ⟨le_rfl, le_rfl⟩ t
  calc
    ‖f (σ + t * I) * Φ (σ + t * I)‖ = ‖f (σ + t * I)‖ * ‖Φ (σ + t * I)‖ := norm_mul _ _
    _ ≤ (Cf * (1 + |t|) ^ Nf) * (CΦ / (1 + |t|) ^ (Nf + 2)) :=
      mul_le_mul (hbf t) hΦ_bound (norm_nonneg _) (by positivity)
    _ = Cf * CΦ * ((1 + |t|) ^ 2)⁻¹ := by
      rw [pow_add]
      have hne : (1 + |t|) ^ Nf ≠ 0 := by positivity
      field_simp [hne]
    _ ≤ Cf * CΦ * (1 + t ^ 2)⁻¹ := by
      gcongr

end Complex
