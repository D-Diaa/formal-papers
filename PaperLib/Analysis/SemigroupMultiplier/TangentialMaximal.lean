/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HeatOp

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Tangential and Nontangential Heat Maximal Operators

Stage 1 of the (under standard Lean axioms) atomic decomposition of semigroup Hardy spaces `H¹(A)`
for symmetric
Markov heat kernels `P` satisfying polynomial volume doubling `(D)`, upper and lower Gaussian
bounds `(UG)` and `(LG)`, joint measurability, a.e. Chapman–Kolmogorov `HasChapmanKolmogorov`,
and positive finite ball volumes.

We establish:
1. The tangential (`tangentialMaximalOp`) and nontangential (`nontangentialMaximalOp`) maximal
   operators, their lower semicontinuity/measurability, and pointwise comparison.
2. Fefferman–Stein pointwise self-improvement:
   `tangentialMaximalOp μ P (2 * d) f x ≤ C * (M_HL((M f)^(1/2)) x)^2` for all `f ∈ L¹(μ)`.
3. The resulting `L¹` and `L²` domination of `nontangentialMaximalOp`.

## Main declarations

* `MeasureTheory.tangentialMaximalOp`, `MeasureTheory.nontangentialMaximalOp`,
  `MeasureTheory.nontangentialMaximalOp_le_tangentialMaximalOp`,
  `MeasureTheory.measurable_tangentialMaximalOp`,
  `MeasureTheory.isOpen_lt_nontangentialMaximalOp`,
  `MeasureTheory.measurable_nontangentialMaximalOp`.
* `MeasureTheory.tangentialMaximalOp_le_maximalFunction_of_markov`,
  `MeasureTheory.lintegral_nontangentialMaximalOp_le_of_markov`,
  `MeasureTheory.lintegral_sq_nontangentialMaximalOp_le_of_markov`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Metric Set PaperLib.MeasureTheory

namespace MeasureTheory

section StageOneDefs

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- Tangential maximal operator of order `lam > 0` associated to `P`:
`⨆ t > 0, ⨆ y : Y, ‖heatOp μ P t f y‖ₑ * (1 + dist x y / √t)^(-lam)`. -/
def tangentialMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (lam : ℝ) (f : Y → ℂ) (x : Y) :
    ℝ≥0∞ :=
  ⨆ t : Ioi (0 : ℝ), ⨆ y : Y,
    ‖heatOp μ P t.1 f y‖ₑ * ENNReal.ofReal ((1 + dist x y / Real.sqrt t.1) ^ (-lam))

/-- Definitional unfolding of `MeasureTheory.tangentialMaximalOp`. -/
theorem tangentialMaximalOp_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (lam : ℝ) (f : Y → ℂ)
    (x : Y) :
    tangentialMaximalOp μ P lam f x =
      ⨆ t : Ioi (0 : ℝ), ⨆ y : Y,
        ‖heatOp μ P t.1 f y‖ₑ * ENNReal.ofReal ((1 + dist x y / Real.sqrt t.1) ^ (-lam)) :=
  rfl

/-- Nontangential maximal operator associated to `P`:
`⨆ t > 0, ⨆ y ∈ ball x √t, ‖heatOp μ P t f y‖ₑ`. -/
def nontangentialMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) (x : Y) : ℝ≥0∞ :=
  ⨆ t : Ioi (0 : ℝ), ⨆ (y : Y) (_ : dist x y < Real.sqrt t.1), ‖heatOp μ P t.1 f y‖ₑ

/-- Definitional unfolding of `MeasureTheory.nontangentialMaximalOp`. -/
theorem nontangentialMaximalOp_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) (x : Y) :
    nontangentialMaximalOp μ P f x =
      ⨆ t : Ioi (0 : ℝ), ⨆ (y : Y) (_ : dist x y < Real.sqrt t.1), ‖heatOp μ P t.1 f y‖ₑ :=
  rfl

/-- Superlevel sets of `nontangentialMaximalOp` are open. -/
theorem isOpen_lt_nontangentialMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ)
    (b : ℝ≥0∞) :
    IsOpen {x : Y | b < nontangentialMaximalOp μ P f x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_ofPred_eq, nontangentialMaximalOp_def] at hx
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp hx
  obtain ⟨y, hy⟩ := lt_iSup_iff.mp ht
  obtain ⟨hdist, hval⟩ := lt_iSup_iff.mp hy
  filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball y (Real.sqrt t.1) by
    rw [mem_ball]; exact hdist)] with z hz
  simp only [nontangentialMaximalOp_def]
  exact hval.trans_le (le_iSup_of_le t (le_iSup_of_le y (le_iSup_of_le (mem_ball.mp hz) le_rfl)))

/-- Pointwise domination `nontangentialMaximalOp μ P f x ≤ 2^lam * tangentialMaximalOp μ P lam f x`
for `0 ≤ lam`. -/
theorem nontangentialMaximalOp_le_tangentialMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (f : Y → ℂ) (x : Y) :
    nontangentialMaximalOp μ P f x ≤
      ENNReal.ofReal ((2 : ℝ) ^ lam) * tangentialMaximalOp μ P lam f x := by
  rw [nontangentialMaximalOp_def]
  refine iSup_le fun t ↦ iSup_le fun y ↦ iSup_le fun hdist ↦ ?_
  have hrt : 0 < Real.sqrt t.1 := Real.sqrt_pos.mpr t.2
  have h1 : 1 + dist x y / Real.sqrt t.1 ≤ 2 := by
    have : dist x y / Real.sqrt t.1 < 1 := (div_lt_one hrt).mpr hdist
    linarith
  have h2 : (2 : ℝ) ^ (-lam) ≤ (1 + dist x y / Real.sqrt t.1) ^ (-lam) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr hlam)
  have hmul : (2 : ℝ) ^ lam * (2 : ℝ) ^ (-lam) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  calc ‖heatOp μ P t.1 f y‖ₑ
    _ = ENNReal.ofReal ((2 : ℝ) ^ lam) *
          (‖heatOp μ P t.1 f y‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ (-lam))) := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), hmul, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ lam) *
          (‖heatOp μ P t.1 f y‖ₑ * ENNReal.ofReal ((1 + dist x y / Real.sqrt t.1) ^ (-lam))) :=
      mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _) _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ lam) * tangentialMaximalOp μ P lam f x :=
      mul_le_mul_right (le_iSup_of_le t (le_iSup (fun w ↦
        ‖heatOp μ P t.1 f w‖ₑ * ENNReal.ofReal ((1 + dist x w / Real.sqrt t.1) ^ (-lam))) y)) _

end StageOneDefs

section StageOne

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Lower semicontinuity of `tangentialMaximalOp`, yielding measurability without separability. -/
theorem measurable_tangentialMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (lam : ℝ) (f : Y → ℂ) :
    Measurable (tangentialMaximalOp μ P lam f) := by
  refine LowerSemicontinuous.measurable ?_
  intro x b hb
  rw [tangentialMaximalOp_def] at hb
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp hb
  obtain ⟨y, hy⟩ := lt_iSup_iff.mp ht
  have hrt : 0 < Real.sqrt t.1 := Real.sqrt_pos.mpr t.2
  have hcont : Continuous (fun z : Y ↦
      ‖heatOp μ P t.1 f y‖ₑ * ENNReal.ofReal ((1 + dist z y / Real.sqrt t.1) ^ (-lam))) :=
    (ENNReal.continuous_const_mul eNorm_lt_top.ne).comp (ENNReal.continuous_ofReal.comp
      ((continuous_const.add ((continuous_id.dist continuous_const).div_const _)).rpow_const
        fun z ↦ Or.inl (by
          change 1 + dist z y / Real.sqrt t.1 ≠ 0
          linarith [div_nonneg (dist_nonneg (x := z) (y := y)) hrt.le])))
  filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hy] with z hz
  exact hz.trans_le (le_iSup_of_le t (le_iSup (fun w : Y ↦
    ‖heatOp μ P t.1 f w‖ₑ * ENNReal.ofReal ((1 + dist z w / Real.sqrt t.1) ^ (-lam))) y))

/-- Measurability of `nontangentialMaximalOp`. -/
theorem measurable_nontangentialMaximalOp (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) :
    Measurable (nontangentialMaximalOp μ P f) :=
  LowerSemicontinuous.measurable fun _ b hb ↦
    (isOpen_lt_nontangentialMaximalOp μ P f b).mem_nhds hb

/-- Helper: oscillation of `heatOp μ P t g` on `ball y (ε √t)` bounded by `C₃ ε^γ M^*_{2d} g x`. -/
private lemma enorm_heatOp_sub_mul_weight_le
    {P : ℝ → Y → Y → ℝ} {d C_d C₂ c₂ γ c_h C_h C_tail ε : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hγ : 0 < γ) (hC_h : 0 < C_h) (hC_tail : 0 < C_tail)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hhold : ∀ t : ℝ, 0 < t → ∀ y z w : Y, dist y z ≤ Real.sqrt t →
      |regKernel μ P t y w - regKernel μ P t z w| ≤
        C_h * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
          (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist y w) ^ 2 / (c_h * t)))
    (htail : ∀ (u : Y) {r : ℝ}, 0 < r →
      ∫⁻ w, ENNReal.ofReal ((1 + dist u w / r) ^ (2 * d) *
        Real.exp (-(dist u w) ^ 2 / (c_h * r ^ 2))) ∂μ ≤ ENNReal.ofReal C_tail * μ (ball u r))
    {g : Y → ℂ} (hg : Integrable g μ) {x y z : Y} {t : ℝ} (ht : 0 < t)
    (hfin : tangentialMaximalOp μ P (2 * d) g x ≠ ⊤)
    (hz : z ∈ ball y (ε * Real.sqrt t)) :
    ‖heatOp μ P t g y - heatOp μ P t g z‖ₑ *
        ENNReal.ofReal ((1 + dist x y / Real.sqrt t) ^ (-(2 * d))) ≤
      ENNReal.ofReal (C_h * (Real.sqrt 2) ^ (2 * d + γ) * C_tail * ε ^ γ) *
        tangentialMaximalOp μ P (2 * d) g x := by
  set s : ℝ := t / 2
  have hs : 0 < s := half_pos ht
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hrs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hrt_eq : Real.sqrt t = Real.sqrt 2 * Real.sqrt s := by
    rw [show t = 2 * s by dsimp [s]; ring, Real.sqrt_mul two_pos.le]
  set W : ℝ := (1 + dist x y / Real.sqrt t) ^ (-(2 * d))
  have hW_pos : 0 < W := Real.rpow_pos_of_pos (by positivity) _
  have hdyz : dist y z ≤ Real.sqrt s := by
    have h1 : dist y z < ε * Real.sqrt t := by rwa [mem_ball, dist_comm] at hz
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      rwa [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at this
    have h2 : ε * Real.sqrt t ≤ (1 / 2) * (Real.sqrt 2 * Real.sqrt s) := by rw [← hrt_eq]; gcongr
    nlinarith
  have hadd_u : ∀ u : Y, heatOp μ P t g u =
      ∫ w, (regKernel μ P s u w : ℂ) * heatOp μ P s g w ∂μ := fun u ↦ by
    have hss : s + s = t := add_halves t
    rw [← hss]
    exact heatOp_add hD hUG hSymm hMeas hCK hBall hs hs hg u
  have hint_u : ∀ u : Y, Integrable (fun w ↦ (regKernel μ P s u w : ℂ) * heatOp μ P s g w) μ :=
    fun u ↦ integrable_regKernel_mul hD hUG hSymm hMeas hBall hs
      (integrable_heatOp hD hUG hSymm hMeas hBall hs hg) u
  rw [hadd_u y, hadd_u z, ← integral_sub (hint_u y) (hint_u z)]
  have hsub_eq : (fun w ↦ (regKernel μ P s y w : ℂ) * heatOp μ P s g w -
      (regKernel μ P s z w : ℂ) * heatOp μ P s g w) =
      fun w ↦ ((regKernel μ P s y w - regKernel μ P s z w : ℝ) : ℂ) * heatOp μ P s g w := by
    ext w; push_cast; ring
  rw [hsub_eq]
  have hby_pos : 0 < (μ (ball y (Real.sqrt s))).toReal :=
    ENNReal.toReal_pos (hBall y _ hrs).1.ne' (hBall y _ hrs).2.ne
  have hvol_y : μ (ball y (Real.sqrt s)) = ENNReal.ofReal (μ (ball y (Real.sqrt s))).toReal :=
    (ENNReal.ofReal_toReal (hBall y _ hrs).2.ne).symm
  set M_tan : ℝ≥0∞ := tangentialMaximalOp μ P (2 * d) g x
  have hpt_w : ∀ w : Y,
      ‖((regKernel μ P s y w - regKernel μ P s z w : ℝ) : ℂ) * heatOp μ P s g w‖ₑ *
        ENNReal.ofReal W ≤
        ENNReal.ofReal (C_h * (Real.sqrt 2) ^ (2 * d + γ) * ε ^ γ *
          (μ (ball y (Real.sqrt s))).toReal⁻¹) *
        ENNReal.ofReal ((1 + dist y w / Real.sqrt s) ^ (2 * d) *
          Real.exp (-(dist y w) ^ 2 / (c_h * (Real.sqrt s) ^ 2))) * M_tan := fun w ↦ by
    have htan_w : ‖heatOp μ P s g w‖ₑ *
        ENNReal.ofReal ((1 + dist x w / Real.sqrt s) ^ (-(2 * d))) ≤ M_tan :=
      le_iSup_of_le ⟨s, hs⟩ (le_iSup (fun u ↦
        ‖heatOp μ P s g u‖ₑ * ENNReal.ofReal ((1 + dist x u / Real.sqrt s) ^ (-(2 * d)))) w)
    have hpeetre : 1 + dist x w / Real.sqrt s ≤
        Real.sqrt 2 * (1 + dist x y / Real.sqrt t) * (1 + dist y w / Real.sqrt s) := by
      have htri : dist x w / Real.sqrt s ≤ dist x y / Real.sqrt s + dist y w / Real.sqrt s := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle x y w) hrs.le
      have hdy : dist x y / Real.sqrt s = Real.sqrt 2 * (dist x y / Real.sqrt t) := by
        rw [hrt_eq]; field_simp [hrs.ne', (Real.sqrt_pos.mpr two_pos).ne']
      rw [hdy] at htri
      have hsq2 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hnn1 : 0 ≤ dist x y / Real.sqrt t := div_nonneg dist_nonneg hrt.le
      have hnn2 : 0 ≤ dist y w / Real.sqrt s := div_nonneg dist_nonneg hrs.le
      have hprod_nn : 0 ≤ Real.sqrt 2 * (dist x y / Real.sqrt t) * (dist y w / Real.sqrt s) := by
        positivity
      nlinarith
    have hW_rel : W ≤ (Real.sqrt 2) ^ (2 * d) * (1 + dist y w / Real.sqrt s) ^ (2 * d) *
        (1 + dist x w / Real.sqrt s) ^ (-(2 * d)) := by
      have h2d : 0 ≤ 2 * d := by have := hD.dim_pos.le; positivity
      have hp := Real.rpow_le_rpow (by positivity) hpeetre h2d
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.sqrt_nonneg 2) (by positivity)] at hp
      have hpos_xw : 0 < (1 + dist x w / Real.sqrt s) ^ (2 * d) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hpos_xy : 0 < (1 + dist x y / Real.sqrt t) ^ (2 * d) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hW_eq : W = ((1 + dist x y / Real.sqrt t) ^ (2 * d))⁻¹ := Real.rpow_neg (by positivity) _
      rw [hW_eq, Real.rpow_neg (by positivity), inv_eq_one_div, inv_eq_one_div,
        mul_one_div, div_le_div_iff₀ hpos_xy hpos_xw, one_mul]
      linarith
    have hdyz_le : (dist y z / Real.sqrt s) ^ γ ≤ (Real.sqrt 2) ^ γ * ε ^ γ := by
      have h1 : dist y z / Real.sqrt s ≤ Real.sqrt 2 * ε := by
        have hz' : dist y z < ε * Real.sqrt t := by rwa [mem_ball, dist_comm] at hz
        rw [hrt_eq] at hz'; rw [div_le_iff₀ hrs]; linarith
      exact (Real.rpow_le_rpow (div_nonneg dist_nonneg hrs.le) h1 hγ.le).trans_eq
        (Real.mul_rpow (Real.sqrt_nonneg 2) hε_pos.le)
    have hker' : |regKernel μ P s y w - regKernel μ P s z w| ≤
        C_h * (μ (ball y (Real.sqrt s))).toReal⁻¹ * ((Real.sqrt 2) ^ γ * ε ^ γ) *
          Real.exp (-(dist y w) ^ 2 / (c_h * s)) :=
      (hhold s hs y z w hdyz).trans (by gcongr)
    have hprod_le : |regKernel μ P s y w - regKernel μ P s z w| * W ≤
        (C_h * (Real.sqrt 2) ^ (2 * d + γ) * ε ^ γ * (μ (ball y (Real.sqrt s))).toReal⁻¹) *
        ((1 + dist y w / Real.sqrt s) ^ (2 * d) *
          Real.exp (-(dist y w) ^ 2 / (c_h * (Real.sqrt s) ^ 2))) *
        (1 + dist x w / Real.sqrt s) ^ (-(2 * d)) := by
      rw [Real.sq_sqrt hs.le, Real.rpow_add (Real.sqrt_pos.mpr two_pos)]
      calc |regKernel μ P s y w - regKernel μ P s z w| * W
        _ ≤ (C_h * (μ (ball y (Real.sqrt s))).toReal⁻¹ * ((Real.sqrt 2) ^ γ * ε ^ γ) *
              Real.exp (-(dist y w) ^ 2 / (c_h * s))) *
            ((Real.sqrt 2) ^ (2 * d) * (1 + dist y w / Real.sqrt s) ^ (2 * d) *
              (1 + dist x w / Real.sqrt s) ^ (-(2 * d))) :=
          mul_le_mul hker' hW_rel hW_pos.le (by positivity)
        _ = _ := by ring
    calc ‖((regKernel μ P s y w - regKernel μ P s z w : ℝ) : ℂ) * heatOp μ P s g w‖ₑ *
          ENNReal.ofReal W
      _ = ENNReal.ofReal (|regKernel μ P s y w - regKernel μ P s z w| * W) *
            ‖heatOp μ P s g w‖ₑ := by
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ENNReal.ofReal_mul (abs_nonneg _)]; ring
      _ ≤ (ENNReal.ofReal (C_h * (Real.sqrt 2) ^ (2 * d + γ) * ε ^ γ *
            (μ (ball y (Real.sqrt s))).toReal⁻¹) *
          ENNReal.ofReal ((1 + dist y w / Real.sqrt s) ^ (2 * d) *
            Real.exp (-(dist y w) ^ 2 / (c_h * (Real.sqrt s) ^ 2))) *
          ENNReal.ofReal ((1 + dist x w / Real.sqrt s) ^ (-(2 * d)))) *
          ‖heatOp μ P s g w‖ₑ := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hprod_le
      _ = ENNReal.ofReal (C_h * (Real.sqrt 2) ^ (2 * d + γ) * ε ^ γ *
            (μ (ball y (Real.sqrt s))).toReal⁻¹) *
          ENNReal.ofReal ((1 + dist y w / Real.sqrt s) ^ (2 * d) *
            Real.exp (-(dist y w) ^ 2 / (c_h * (Real.sqrt s) ^ 2))) *
          (‖heatOp μ P s g w‖ₑ * ENNReal.ofReal ((1 + dist x w / Real.sqrt s) ^ (-(2 * d)))) := by
        ring
      _ ≤ _ := by gcongr
  calc ‖∫ w, ((regKernel μ P s y w - regKernel μ P s z w : ℝ) : ℂ) *
          heatOp μ P s g w ∂μ‖ₑ * ENNReal.ofReal W
    _ ≤ (∫⁻ w, ‖((regKernel μ P s y w - regKernel μ P s z w : ℝ) : ℂ) *
          heatOp μ P s g w‖ₑ ∂μ) * ENNReal.ofReal W :=
      mul_le_mul_left (eNorm_integral_le_lintegral_eNorm _) _
    _ = ∫⁻ w, ‖((regKernel μ P s y w - regKernel μ P s z w : ℝ) : ℂ) *
          heatOp μ P s g w‖ₑ * ENNReal.ofReal W ∂μ :=
      (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ w, ENNReal.ofReal (C_h * (Real.sqrt 2) ^ (2 * d + γ) * ε ^ γ *
          (μ (ball y (Real.sqrt s))).toReal⁻¹) *
        ENNReal.ofReal ((1 + dist y w / Real.sqrt s) ^ (2 * d) *
          Real.exp (-(dist y w) ^ 2 / (c_h * (Real.sqrt s) ^ 2))) * M_tan ∂μ :=
      lintegral_mono hpt_w
    _ = ENNReal.ofReal (C_h * (Real.sqrt 2) ^ (2 * d + γ) * ε ^ γ *
          (μ (ball y (Real.sqrt s))).toReal⁻¹) *
        (∫⁻ w, ENNReal.ofReal ((1 + dist y w / Real.sqrt s) ^ (2 * d) *
          Real.exp (-(dist y w) ^ 2 / (c_h * (Real.sqrt s) ^ 2))) ∂μ) * M_tan := by
      rw [lintegral_mul_const' _ _ hfin, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (C_h * (Real.sqrt 2) ^ (2 * d + γ) * ε ^ γ *
          (μ (ball y (Real.sqrt s))).toReal⁻¹) *
        (ENNReal.ofReal C_tail * μ (ball y (Real.sqrt s))) * M_tan := by
      gcongr; exact htail y hrs
    _ = ENNReal.ofReal (C_h * (Real.sqrt 2) ^ (2 * d + γ) * C_tail * ε ^ γ) * M_tan := by
      congr 1
      nth_rw 2 [hvol_y]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hby_pos.ne']

/-- Self-improvement lemma on a function `g ∈ L¹(μ)` whose tangential maximal function is finite
at `x`: `(M^*_{2d} g x)^(1/2) ≤ C * M_HL((M g)^(1/2)) x`. -/
private lemma tangentialMaximalOp_rpow_half_le_of_ne_top
    {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1) :
    ∃ C > 0, ∀ {g : Y → ℂ}, Integrable g μ → ∀ x : Y,
      tangentialMaximalOp μ P (2 * d) g x ≠ ⊤ →
      tangentialMaximalOp μ P (2 * d) g x ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C *
          TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P g z ^ (1 / 2 : ℝ)) x := by
  obtain ⟨γ, c_h, C_h, hγ, hc_h, hC_h, hhold⟩ :=
    holder_regKernel_left_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
  obtain ⟨C_tail, hC_tail, htail⟩ :=
    lintegral_poly_mul_exp_le hD (α := 2 * d) (c := c_h) (by have := hD.dim_pos.le; positivity) hc_h
  set C₃ : ℝ := C_h * (Real.sqrt 2) ^ (2 * d + γ) * C_tail
  have hC₃_pos : 0 < C₃ := by
    have : 0 < (Real.sqrt 2) ^ (2 * d + γ) := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) _
    positivity
  set ε : ℝ := min (1 / 2) ((4 * C₃) ^ (-γ⁻¹))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_small : C₃ * ε ^ γ ≤ 1 / 4 := by
    have h1 : ε ^ γ ≤ ((4 * C₃) ^ (-γ⁻¹)) ^ γ :=
      Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hγ.le
    rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hγ.ne', Real.rpow_neg_one] at h1
    have := mul_le_mul_of_nonneg_left h1 hC₃_pos.le
    rwa [show C₃ * (4 * C₃)⁻¹ = 1 / 4 by field_simp [hC₃_pos.ne']] at this
  have hC_half : (C₃ * ε ^ γ) ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
    calc (C₃ * ε ^ γ) ^ (1 / 2 : ℝ)
      _ ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg hC₃_pos.le (Real.rpow_nonneg hε_pos.le γ))
          hε_small (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = 1 / 2 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq] <;> norm_num
  set C_avg : ℝ := C_d * (3 / ε) ^ d
  have hC_avg_pos : 0 < C_avg := by
    have := hD.const_pos
    have : 0 < (3 / ε) ^ d := Real.rpow_pos_of_pos (by positivity) d
    positivity
  refine ⟨2 * C_avg, by positivity, fun {g} hg x hfin ↦ ?_⟩
  set M_tan : ℝ≥0∞ := tangentialMaximalOp μ P (2 * d) g x
  set M_hl : ℝ≥0∞ := TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P g z ^ (1 / 2 : ℝ)) x
  have hstep : ∀ (t : ℝ), 0 < t → ∀ y : Y,
      (‖heatOp μ P t g y‖ₑ * ENNReal.ofReal ((1 + dist x y / Real.sqrt t) ^ (-(2 * d)))) ^
        (1 / 2 : ℝ) ≤
        ENNReal.ofReal C_avg * M_hl + (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) := fun t ht y ↦ by
    have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    set W : ℝ := (1 + dist x y / Real.sqrt t) ^ (-(2 * d))
    have hW_pos : 0 < W := Real.rpow_pos_of_pos (by positivity) _
    set r_ε : ℝ := ε * Real.sqrt t
    have hr_ε : 0 < r_ε := mul_pos hε_pos hrt
    have hbe0 : μ (ball y r_ε) ≠ 0 := (hBall y r_ε hr_ε).1.ne'
    have hbet : μ (ball y r_ε) ≠ ⊤ := (hBall y r_ε hr_ε).2.ne
    have hpt_half : ∀ z ∈ ball y r_ε,
        (‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W) ^ (1 / 2 : ℝ) ≤
          heatMaximalOp μ P g z ^ (1 / 2 : ℝ) * ENNReal.ofReal W ^ (1 / 2 : ℝ) +
            (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) := fun z hz ↦ by
      have hdiff := enorm_heatOp_sub_mul_weight_le hD hUG hSymm hMeas hCK hBall hγ hC_h
        hC_tail hε_pos hε_le hhold htail hg ht hfin hz
      have htri : ‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W ≤
          heatMaximalOp μ P g z * ENNReal.ofReal W + ENNReal.ofReal (C₃ * ε ^ γ) * M_tan := by
        have h1 : ‖heatOp μ P t g y‖ₑ ≤ ‖heatOp μ P t g z‖ₑ +
            ‖heatOp μ P t g y - heatOp μ P t g z‖ₑ := by
          simpa only [add_sub_cancel] using eNorm_add_le (heatOp μ P t g z)
            (heatOp μ P t g y - heatOp μ P t g z)
        calc ‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W
          _ ≤ (‖heatOp μ P t g z‖ₑ + ‖heatOp μ P t g y - heatOp μ P t g z‖ₑ) *
                ENNReal.ofReal W := mul_le_mul_left h1 _
          _ = ‖heatOp μ P t g z‖ₑ * ENNReal.ofReal W +
                ‖heatOp μ P t g y - heatOp μ P t g z‖ₑ * ENNReal.ofReal W := add_mul _ _ _
          _ ≤ heatMaximalOp μ P g z * ENNReal.ofReal W + ENNReal.ofReal (C₃ * ε ^ γ) * M_tan :=
            add_le_add (mul_le_mul_left (le_heatMaximalOp μ P g z ht) _) hdiff
      have hhalf_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, one_div]
      have hcoef_rpow : ENNReal.ofReal (C₃ * ε ^ γ) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((C₃ * ε ^ γ) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₃_pos.le (Real.rpow_nonneg hε_pos.le γ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc (‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W) ^ (1 / 2 : ℝ)
        _ ≤ (heatMaximalOp μ P g z * ENNReal.ofReal W +
              ENNReal.ofReal (C₃ * ε ^ γ) * M_tan) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow htri (by norm_num)
        _ ≤ (heatMaximalOp μ P g z * ENNReal.ofReal W) ^ (1 / 2 : ℝ) +
              (ENNReal.ofReal (C₃ * ε ^ γ) * M_tan) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
        _ = heatMaximalOp μ P g z ^ (1 / 2 : ℝ) * ENNReal.ofReal W ^ (1 / 2 : ℝ) +
              ENNReal.ofReal ((C₃ * ε ^ γ) ^ (1 / 2 : ℝ)) * M_tan ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hcoef_rpow]
        _ ≤ heatMaximalOp μ P g z ^ (1 / 2 : ℝ) * ENNReal.ofReal W ^ (1 / 2 : ℝ) +
              (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) := by
          gcongr; rw [← hhalf_eq]; exact ENNReal.ofReal_le_ofReal hC_half
    set R : ℝ := dist x y + Real.sqrt t
    have hR : 0 < R := by positivity
    have hsub_ball : ball y r_ε ⊆ ball x R := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      have : r_ε ≤ Real.sqrt t := by dsimp [r_ε]; nlinarith
      linarith [dist_triangle z y x, dist_comm y x]
    have hvol_W : (μ (ball y r_ε))⁻¹ * μ (ball x R) * ENNReal.ofReal W ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C_avg := by
      have hvol_cmp : μ (ball x R) ≤
          ENNReal.ofReal (C_avg * (1 + dist x y / Real.sqrt t) ^ d) * μ (ball y r_ε) := by
        refine (hD.measure_ball_le_mul_of_radius x y hR hr_ε).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have hfac : 1 + (R + dist x y) / r_ε ≤ (3 / ε) * (1 + dist x y / Real.sqrt t) := by
          dsimp [R, r_ε]
          rw [show (dist x y + Real.sqrt t + dist x y) / (ε * Real.sqrt t) =
              (1 / ε) * (1 + 2 * (dist x y / Real.sqrt t)) by
                field_simp [hε_pos.ne', hrt.ne']; ring]
          have h1e : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith)
          have hnn : 0 ≤ dist x y / Real.sqrt t := div_nonneg dist_nonneg hrt.le
          have h3e : 3 / ε = 3 * (1 / ε) := by ring
          rw [h3e]; nlinarith
        have hd_nn : 0 ≤ d := hD.dim_pos.le
        have hCd_nn : 0 ≤ C_d := hD.const_pos.le
        calc C_d * (1 + (R + dist x y) / r_ε) ^ d
          _ ≤ C_d * ((3 / ε) * (1 + dist x y / Real.sqrt t)) ^ d := by gcongr
          _ = C_avg * (1 + dist x y / Real.sqrt t) ^ d := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [C_avg]; ring
      have hrat : (μ (ball y r_ε))⁻¹ * μ (ball x R) ≤
          ENNReal.ofReal (C_avg * (1 + dist x y / Real.sqrt t) ^ d) := by
        calc (μ (ball y r_ε))⁻¹ * μ (ball x R)
          _ ≤ (μ (ball y r_ε))⁻¹ * (ENNReal.ofReal (C_avg * (1 + dist x y / Real.sqrt t) ^ d) *
                μ (ball y r_ε)) := mul_le_mul_right hvol_cmp _
          _ = ENNReal.ofReal (C_avg * (1 + dist x y / Real.sqrt t) ^ d) *
                ((μ (ball y r_ε))⁻¹ * μ (ball y r_ε)) := by ring
          _ = ENNReal.ofReal (C_avg * (1 + dist x y / Real.sqrt t) ^ d) := by
            rw [ENNReal.inv_mul_cancel hbe0 hbet, mul_one]
      have hW_half : ENNReal.ofReal W ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((1 + dist x y / Real.sqrt t) ^ (-d)) := by
        rw [ENNReal.ofReal_rpow_of_pos hW_pos, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      calc (μ (ball y r_ε))⁻¹ * μ (ball x R) * ENNReal.ofReal W ^ (1 / 2 : ℝ)
        _ ≤ ENNReal.ofReal (C_avg * (1 + dist x y / Real.sqrt t) ^ d) *
              ENNReal.ofReal ((1 + dist x y / Real.sqrt t) ^ (-d)) := by
          rw [hW_half]; exact mul_le_mul_left hrat _
        _ = ENNReal.ofReal C_avg := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc,
            ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
    have havg_R : ∫⁻ z in ball y r_ε, heatMaximalOp μ P g z ^ (1 / 2 : ℝ) ∂μ ≤
        μ (ball x R) * M_hl := by
      have hR0 : μ (ball x R) ≠ 0 := (hBall x R hR).1.ne'
      have hRt : μ (ball x R) ≠ ⊤ := (hBall x R hR).2.ne
      calc ∫⁻ z in ball y r_ε, heatMaximalOp μ P g z ^ (1 / 2 : ℝ) ∂μ
        _ ≤ ∫⁻ z in ball x R, heatMaximalOp μ P g z ^ (1 / 2 : ℝ) ∂μ := lintegral_mono_set hsub_ball
        _ = μ (ball x R) * ⨍⁻ z in ball x R, ‖heatMaximalOp μ P g z ^ (1 / 2 : ℝ)‖ₑ ∂μ := by
          simp only [eNorm_eq_self, setLAverage_eq]
          rw [mul_comm, ENNReal.div_mul_cancel hR0 hRt]
        _ ≤ μ (ball x R) * M_hl :=
          mul_le_mul_right (TauCeti.setLAverage_le_maximalFunction μ _ x hR) _
    have hint_le : (‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W) ^ (1 / 2 : ℝ) * μ (ball y r_ε) ≤
        (∫⁻ z in ball y r_ε, heatMaximalOp μ P g z ^ (1 / 2 : ℝ) ∂μ) *
            ENNReal.ofReal W ^ (1 / 2 : ℝ) +
          (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) * μ (ball y r_ε) := by
      calc (‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W) ^ (1 / 2 : ℝ) * μ (ball y r_ε)
        _ = ∫⁻ _ in ball y r_ε, (‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W) ^ (1 / 2 : ℝ) ∂μ := by
          simp
        _ ≤ ∫⁻ z in ball y r_ε,
              (heatMaximalOp μ P g z ^ (1 / 2 : ℝ) * ENNReal.ofReal W ^ (1 / 2 : ℝ) +
                (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ)) ∂μ :=
          setLIntegral_mono' measurableSet_ball hpt_half
        _ = (∫⁻ z in ball y r_ε,
              heatMaximalOp μ P g z ^ (1 / 2 : ℝ) * ENNReal.ofReal W ^ (1 / 2 : ℝ) ∂μ) +
            ∫⁻ _ in ball y r_ε, (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) ∂μ :=
          lintegral_add_right _ measurable_const
        _ = (∫⁻ z in ball y r_ε, heatMaximalOp μ P g z ^ (1 / 2 : ℝ) ∂μ) *
              ENNReal.ofReal W ^ (1 / 2 : ℝ) +
            (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) * μ (ball y r_ε) := by
          rw [lintegral_mul_const' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
            setLIntegral_const]
    have hmul_inv := mul_le_mul_right hint_le (μ (ball y r_ε))⁻¹
    rw [mul_add] at hmul_inv
    have hlhs : (μ (ball y r_ε))⁻¹ *
        ((‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W) ^ (1 / 2 : ℝ) * μ (ball y r_ε)) =
        (‖heatOp μ P t g y‖ₑ * ENNReal.ofReal W) ^ (1 / 2 : ℝ) := by
      rw [← mul_assoc, mul_comm (μ (ball y r_ε))⁻¹, mul_assoc,
        ENNReal.inv_mul_cancel hbe0 hbet, mul_one]
    have hrhs2 : (μ (ball y r_ε))⁻¹ * ((1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) * μ (ball y r_ε)) =
        (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) := by
      rw [← mul_assoc, mul_comm (μ (ball y r_ε))⁻¹, mul_assoc,
        ENNReal.inv_mul_cancel hbe0 hbet, mul_one]
    rw [hlhs, hrhs2] at hmul_inv
    refine hmul_inv.trans (add_le_add_left ?_ _)
    calc (μ (ball y r_ε))⁻¹ * ((∫⁻ z in ball y r_ε, heatMaximalOp μ P g z ^ (1 / 2 : ℝ) ∂μ) *
          ENNReal.ofReal W ^ (1 / 2 : ℝ))
      _ ≤ (μ (ball y r_ε))⁻¹ * (μ (ball x R) * M_hl * ENNReal.ofReal W ^ (1 / 2 : ℝ)) := by gcongr
      _ = ((μ (ball y r_ε))⁻¹ * μ (ball x R) * ENNReal.ofReal W ^ (1 / 2 : ℝ)) * M_hl := by ring
      _ ≤ ENNReal.ofReal C_avg * M_hl := mul_le_mul_left hvol_W _
  have hsup : M_tan ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal C_avg * M_hl + (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) := by
    have hle : M_tan ≤ (ENNReal.ofReal C_avg * M_hl + (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ)) ^
        (2 : ℝ) := by
      refine iSup_le fun t ↦ iSup_le fun y ↦ ?_
      have h1 := ENNReal.rpow_le_rpow (hstep t.1 t.2 y) (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h1
    have h2 := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h2
  have hfin_half : M_tan ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  have hhalf_ne : (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hfin_half
  have h2_le : (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C_avg * M_hl := by
    have hsup' : (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C_avg * M_hl + (1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ) := by
      rwa [← add_mul, ENNReal.add_halves, one_mul]
    exact ENNReal.le_of_add_le_add_right hhalf_ne hsup'
  have h2inv : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc M_tan ^ (1 / 2 : ℝ)
    _ = 2 * ((1 / 2 : ℝ≥0∞) * M_tan ^ (1 / 2 : ℝ)) := by rw [← mul_assoc, h2inv, one_mul]
    _ ≤ 2 * (ENNReal.ofReal C_avg * M_hl) := mul_le_mul_right h2_le _
    _ = ENNReal.ofReal (2 * C_avg) * M_hl := by
      rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- Stage 1 pointwise Fefferman–Stein self-improvement: for a symmetric Markov heat kernel
satisfying `(D)`, `(UG)`, `(LG)`, measurability, a.e. Chapman–Kolmogorov, and positive finite ball
volumes, `tangentialMaximalOp μ P (2 * d) f x ≤ C * (M_HL((M f)^(1/2)) x)^2` for EVERY
`f ∈ L¹(μ)` and EVERY `x : Y`. -/
theorem tangentialMaximalOp_le_maximalFunction_of_markov
    {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1) :
    ∃ C > 0, ∀ {f : Y → ℂ}, Integrable f μ → ∀ x : Y,
      tangentialMaximalOp μ P (2 * d) f x ≤
        ENNReal.ofReal C *
          TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^ (2 : ℝ) := by
  obtain ⟨C₀, hC₀, hself⟩ :=
    tangentialMaximalOp_rpow_half_le_of_ne_top hD hUG hLG hSymm hMeas hCK hBall hMarkov
  refine ⟨(2 : ℝ) ^ d * C₀ ^ 2, by positivity, fun {f} hf x ↦ ?_⟩
  refine iSup_le fun s ↦ iSup_le fun y ↦ ?_
  set δ : ℝ := s.1 / 2
  have hδ : 0 < δ := half_pos s.2
  set g : Y → ℂ := heatOp μ P δ f
  have hg : Integrable g μ := integrable_heatOp hD hUG hSymm hMeas hBall hδ hf
  have hadd_g : ∀ t : ℝ, 0 < t → ∀ w : Y, heatOp μ P t g w = heatOp μ P (t + δ) f w :=
    fun t ht w ↦ by
      rw [heatOp_add hD hUG hSymm hMeas hCK hBall ht hδ hf w]
      exact heatOp_eq_regKernel hSymm hCK ht g w
  have hg_fin : tangentialMaximalOp μ P (2 * d) g x ≠ ⊤ := by
    have hL1 : 0 ≤ ∫ u, ‖f u‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hbx : 0 < (μ (ball x (Real.sqrt δ))).toReal :=
      ENNReal.toReal_pos (hBall x _ (Real.sqrt_pos.mpr hδ)).1.ne'
        (hBall x _ (Real.sqrt_pos.mpr hδ)).2.ne
    have hle_bd : tangentialMaximalOp μ P (2 * d) g x ≤
        ENNReal.ofReal (C₂ * C_d * (μ (ball x (Real.sqrt δ))).toReal⁻¹ * ∫ u, ‖f u‖ ∂μ) := by
      refine iSup_le fun t ↦ iSup_le fun w ↦ ?_
      rw [hadd_g t.1 t.2 w]
      have ht_pos : 0 < t.1 := t.2
      have htd : 0 < t.1 + δ := add_pos ht_pos hδ
      have hrtd : 0 < Real.sqrt (t.1 + δ) := Real.sqrt_pos.mpr htd
      have hrt : 0 < Real.sqrt t.1 := Real.sqrt_pos.mpr ht_pos
      have h1 := norm_heatOp_le hUG hSymm htd hf w
      have hinv := hD.inv_toReal_ball_le_mul x w hrtd
      have hvol_mono : (μ (ball x (Real.sqrt (t.1 + δ)))).toReal⁻¹ ≤
          (μ (ball x (Real.sqrt δ))).toReal⁻¹ :=
        inv_anti₀ hbx (ENNReal.toReal_mono (hBall x _ hrtd).2.ne
          (measure_mono (ball_subset_ball (Real.sqrt_le_sqrt (by linarith)))))
      have hdist_mono : (1 + dist x w / Real.sqrt (t.1 + δ)) ^ d *
          (1 + dist x w / Real.sqrt t.1) ^ (-(2 * d)) ≤ 1 := by
        have hle1 : 1 + dist x w / Real.sqrt (t.1 + δ) ≤ 1 + dist x w / Real.sqrt t.1 :=
          add_le_add_right (div_le_div_of_nonneg_left dist_nonneg hrt
            (Real.sqrt_le_sqrt (by linarith))) 1
        have hp1 : (1 + dist x w / Real.sqrt (t.1 + δ)) ^ d ≤
            (1 + dist x w / Real.sqrt t.1) ^ d :=
          Real.rpow_le_rpow (by positivity) hle1 hD.dim_pos.le
        have hpos : 0 < (1 + dist x w / Real.sqrt t.1) ^ (-(2 * d)) :=
          Real.rpow_pos_of_pos (by positivity) _
        calc (1 + dist x w / Real.sqrt (t.1 + δ)) ^ d *
              (1 + dist x w / Real.sqrt t.1) ^ (-(2 * d))
          _ ≤ (1 + dist x w / Real.sqrt t.1) ^ d *
                (1 + dist x w / Real.sqrt t.1) ^ (-(2 * d)) := by gcongr
          _ = (1 + dist x w / Real.sqrt t.1) ^ (-d) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [div_nonneg (dist_nonneg (x := x) (y := w)) hrt.le])
            (neg_nonpos.mpr hD.dim_pos.le)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC2 : 0 < C₂ := hUG.1
      have hCd : 0 < C_d := hD.const_pos
      calc ‖heatOp μ P (t.1 + δ) f w‖ * (1 + dist x w / Real.sqrt t.1) ^ (-(2 * d))
        _ ≤ (C₂ * (μ (ball w (Real.sqrt (t.1 + δ)))).toReal⁻¹ * ∫ u, ‖f u‖ ∂μ) *
              (1 + dist x w / Real.sqrt t.1) ^ (-(2 * d)) := by gcongr
        _ ≤ (C₂ * (C_d * (1 + dist x w / Real.sqrt (t.1 + δ)) ^ d *
              (μ (ball x (Real.sqrt δ))).toReal⁻¹) * ∫ u, ‖f u‖ ∂μ) *
              (1 + dist x w / Real.sqrt t.1) ^ (-(2 * d)) := by
          gcongr; exact hinv.trans (by gcongr)
        _ = (C₂ * C_d * (μ (ball x (Real.sqrt δ))).toReal⁻¹ * ∫ u, ‖f u‖ ∂μ) *
              ((1 + dist x w / Real.sqrt (t.1 + δ)) ^ d *
                (1 + dist x w / Real.sqrt t.1) ^ (-(2 * d))) := by ring
        _ ≤ C₂ * C_d * (μ (ball x (Real.sqrt δ))).toReal⁻¹ * ∫ u, ‖f u‖ ∂μ := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC2.le hCd.le)
            (inv_nonneg.mpr hbx.le)) hL1]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_bd
  have hMg_le : ∀ z : Y, heatMaximalOp μ P g z ≤ heatMaximalOp μ P f z := fun z ↦
    heatMaximalOp_le fun t ht ↦ by
      rw [← heatOp_def, hadd_g t ht z]
      exact le_heatMaximalOp μ P f z (add_pos ht hδ)
  have hMhl_le : TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P g z ^ (1 / 2 : ℝ)) x ≤
      TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x :=
    TauCeti.maximalFunction_le fun r hr ↦ by
      refine le_trans ?_ (TauCeti.setLAverage_le_maximalFunction μ _ x hr)
      simp only [eNorm_eq_self, setLAverage_eq]
      gcongr with z
      exact hMg_le z
  have hself_g : tangentialMaximalOp μ P (2 * d) g x ≤
      ENNReal.ofReal (C₀ ^ 2) *
        TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^ (2 : ℝ) := by
    have h1 := ENNReal.rpow_le_rpow ((hself hg x hg_fin).trans (mul_le_mul_right hMhl_le _))
      (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_pos hC₀, Real.rpow_two] at h1
    exact h1
  have hscale : (1 + dist x y / Real.sqrt s.1) ^ (-(2 * d)) ≤
      (2 : ℝ) ^ d * (1 + dist x y / Real.sqrt δ) ^ (-(2 * d)) := by
    have hrδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hrt_eq : Real.sqrt s.1 = Real.sqrt 2 * Real.sqrt δ := by
      rw [show s.1 = 2 * δ by dsimp [δ]; ring, Real.sqrt_mul two_pos.le]
    have h1 : 1 + dist x y / Real.sqrt δ ≤ Real.sqrt 2 * (1 + dist x y / Real.sqrt s.1) := by
      have hdy : dist x y / Real.sqrt δ = Real.sqrt 2 * (dist x y / Real.sqrt s.1) := by
        rw [hrt_eq]; field_simp [hrδ.ne', (Real.sqrt_pos.mpr two_pos).ne']
      have hsq2 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have h2 : (Real.sqrt 2 * (1 + dist x y / Real.sqrt s.1)) ^ (-(2 * d)) ≤
        (1 + dist x y / Real.sqrt δ) ^ (-(2 * d)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by have := hD.dim_pos.le; linarith)
    rw [Real.mul_rpow (Real.sqrt_nonneg 2) (by positivity)] at h2
    have hsq2 : (2 : ℝ) ^ d * (Real.sqrt 2) ^ (-(2 * d)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      have : d + (1 / 2 : ℝ) * -(2 * d) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg two_pos.le d)
    rwa [← mul_assoc, hsq2, one_mul] at hmul
  have heval : ‖heatOp μ P s.1 f y‖ₑ * ENNReal.ofReal ((1 + dist x y / Real.sqrt δ) ^ (-(2 * d))) ≤
      tangentialMaximalOp μ P (2 * d) g x := by
    have hs_eq : heatOp μ P s.1 f y = heatOp μ P δ g y := by rw [hadd_g δ hδ y, add_halves]
    rw [hs_eq]
    exact le_iSup_of_le ⟨δ, hδ⟩ (le_iSup (fun w ↦
      ‖heatOp μ P δ g w‖ₑ * ENNReal.ofReal ((1 + dist x w / Real.sqrt δ) ^ (-(2 * d)))) y)
  calc ‖heatOp μ P s.1 f y‖ₑ * ENNReal.ofReal ((1 + dist x y / Real.sqrt s.1) ^ (-(2 * d)))
    _ ≤ ‖heatOp μ P s.1 f y‖ₑ *
          (ENNReal.ofReal ((2 : ℝ) ^ d) *
            ENNReal.ofReal ((1 + dist x y / Real.sqrt δ) ^ (-(2 * d)))) := by
      gcongr; rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le d)]
      exact ENNReal.ofReal_le_ofReal hscale
    _ = ENNReal.ofReal ((2 : ℝ) ^ d) *
          (‖heatOp μ P s.1 f y‖ₑ *
            ENNReal.ofReal ((1 + dist x y / Real.sqrt δ) ^ (-(2 * d)))) := by ring
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * tangentialMaximalOp μ P (2 * d) g x :=
      mul_le_mul_right heval _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * (ENNReal.ofReal (C₀ ^ 2) *
          TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^ (2 : ℝ)) :=
      mul_le_mul_right hself_g _
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * C₀ ^ 2) *
          TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^ (2 : ℝ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le d)]

/-- Stage 1 `L¹` bound for `nontangentialMaximalOp` of a Markov kernel. -/
theorem lintegral_nontangentialMaximalOp_le_of_markov
    {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1) :
    ∃ C > 0, ∀ {f : Y → ℂ}, Integrable f μ →
      ∫⁻ x, nontangentialMaximalOp μ P f x ∂μ ≤
        ENNReal.ofReal C * ∫⁻ x, heatMaximalOp μ P f x ∂μ := by
  have : IsDoublingMetricMeasure μ := hD.isDoublingMetricMeasure hBall
  have : TopologicalSpace.SeparableSpace Y := IsDoublingMetricMeasure.toSeparableSpace μ
  obtain ⟨C₁', hC₁', htan⟩ :=
    tangentialMaximalOp_le_maximalFunction_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
  set D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
  have hD₀_pos : 0 < (D₀ : ℝ) := by
    have h1 : 0 < C_d * (2 : ℝ) ^ d := by have := hD.const_pos; positivity
    change 0 < (max (C_d * (2 : ℝ) ^ d) 0) ^ 2
    rw [max_eq_left h1.le]; positivity
  set K : ℝ := (2 : ℝ) ^ (2 * d) * C₁' * (8 * (D₀ : ℝ) ^ 3)
  refine ⟨K, by positivity, fun {f} hf ↦ ?_⟩
  have hM_meas : AEMeasurable (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) μ :=
    (aemeasurable_heatMaximalOp_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov hf).pow_const _
  have hmax2 := hD.isDoublingMeasureWith.lintegral_rpow_maximalFunction_ennreal_le hM_meas
    (p := 2) one_lt_two
  have hconst_eq : ENNReal.ofReal ((2 : ℝ) * 2 ^ (2 : ℝ) / ((2 : ℝ) - 1)) * (D₀ : ℝ≥0∞) ^ 3 =
      ENNReal.ofReal (8 * (D₀ : ℝ) ^ 3) := by
    have h8 : (2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) / ((2 : ℝ) - 1) = 8 := by norm_num
    rw [h8, show (D₀ : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((D₀ : ℝ) ^ 3) by
      rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal],
      ← ENNReal.ofReal_mul (by norm_num)]
  calc ∫⁻ x, nontangentialMaximalOp μ P f x ∂μ
    _ ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * C₁') *
          TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^
            (2 : ℝ) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      calc nontangentialMaximalOp μ P f x
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * tangentialMaximalOp μ P (2 * d) f x :=
          nontangentialMaximalOp_le_tangentialMaximalOp μ P
            (by have := hD.dim_pos.le; positivity) f x
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (ENNReal.ofReal C₁' *
              TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^
                (2 : ℝ)) := mul_le_mul_right (htan hf x) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * C₁') *
              TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^
                (2 : ℝ) := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * C₁') *
          ∫⁻ x, TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^
            (2 : ℝ) ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * C₁') *
          (ENNReal.ofReal (8 * (D₀ : ℝ) ^ 3) *
            ∫⁻ x, (heatMaximalOp μ P f x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) := by
      rw [← hconst_eq]; exact mul_le_mul_right hmax2 _
    _ = ENNReal.ofReal K * ∫⁻ x, heatMaximalOp μ P f x ∂μ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

/-- Stage 1 `L²` bound for `nontangentialMaximalOp` of a Markov kernel. -/
theorem lintegral_sq_nontangentialMaximalOp_le_of_markov
    {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hMarkov : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y ∂μ = 1) :
    ∃ C > 0, ∀ {f : Y → ℂ}, Integrable f μ →
      ∫⁻ x, nontangentialMaximalOp μ P f x ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have : IsDoublingMetricMeasure μ := hD.isDoublingMetricMeasure hBall
  have : TopologicalSpace.SeparableSpace Y := IsDoublingMetricMeasure.toSeparableSpace μ
  obtain ⟨C₁', hC₁', htan⟩ :=
    tangentialMaximalOp_le_maximalFunction_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov
  obtain ⟨K_hm, hK_hm, hhm2⟩ := hUG.lintegral_rpow_heatMaximalOp_le hD (p := 2) one_lt_two
  set D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
  have hD₀_pos : 0 < (D₀ : ℝ) := by
    have h1 : 0 < C_d * (2 : ℝ) ^ d := by have := hD.const_pos; positivity
    change 0 < (max (C_d * (2 : ℝ) ^ d) 0) ^ 2
    rw [max_eq_left h1.le]; positivity
  set C_m4 : ℝ := (4 : ℝ) * (2 : ℝ) ^ (4 : ℝ) / ((4 : ℝ) - 1) * (D₀ : ℝ) ^ 3
  have hCm4 : 0 < C_m4 := by
    have h24 : (0 : ℝ) < (2 : ℝ) ^ (4 : ℝ) := Real.rpow_pos_of_pos two_pos _
    dsimp [C_m4]; positivity
  set K : ℝ := ((2 : ℝ) ^ (2 * d) * C₁') ^ 2 * C_m4 * K_hm
  refine ⟨K, by positivity, fun {f} hf ↦ ?_⟩
  have hM_meas : AEMeasurable (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) μ :=
    (aemeasurable_heatMaximalOp_of_markov hD hUG hLG hSymm hMeas hCK hBall hMarkov hf).pow_const _
  have hmax4 := hD.isDoublingMeasureWith.lintegral_rpow_maximalFunction_ennreal_le hM_meas
    (p := 4) (by norm_num)
  have hconst_eq : ENNReal.ofReal ((4 : ℝ) * 2 ^ (4 : ℝ) / ((4 : ℝ) - 1)) * (D₀ : ℝ≥0∞) ^ 3 =
      ENNReal.ofReal C_m4 := by
    rw [show (D₀ : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((D₀ : ℝ) ^ 3) by
      rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal],
      ← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ x, nontangentialMaximalOp μ P f x ^ (2 : ℝ) ∂μ
    _ ≤ ∫⁻ x, (ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * C₁') *
          TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^ (2 : ℝ)) ^
            (2 : ℝ) ∂μ := by
      refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
      calc nontangentialMaximalOp μ P f x
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * tangentialMaximalOp μ P (2 * d) f x :=
          nontangentialMaximalOp_le_tangentialMaximalOp μ P
            (by have := hD.dim_pos.le; positivity) f x
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (ENNReal.ofReal C₁' *
              TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^
                (2 : ℝ)) := mul_le_mul_right (htan hf x) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d) * C₁') *
              TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^
                (2 : ℝ) := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (((2 : ℝ) ^ (2 * d) * C₁') ^ 2) *
          ∫⁻ x, TauCeti.maximalFunction μ (fun z ↦ heatMaximalOp μ P f z ^ (1 / 2 : ℝ)) x ^
            (4 : ℝ) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_two,
        ← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (2 * d) * C₁') ^ 2) *
          (ENNReal.ofReal C_m4 * ∫⁻ x, (heatMaximalOp μ P f x ^ (1 / 2 : ℝ)) ^ (4 : ℝ) ∂μ) := by
      rw [← hconst_eq]; exact mul_le_mul_right hmax4 _
    _ = ENNReal.ofReal (((2 : ℝ) ^ (2 * d) * C₁') ^ 2 * C_m4) *
          ∫⁻ x, heatMaximalOp μ P f x ^ (2 : ℝ) ∂μ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 4 = 2 by norm_num]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (2 * d) * C₁') ^ 2 * C_m4) *
          (ENNReal.ofReal K_hm * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) :=
      mul_le_mul_right (hhm2 hf.aestronglyMeasurable.aemeasurable) _
    _ = ENNReal.ofReal K * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end StageOne

end MeasureTheory
