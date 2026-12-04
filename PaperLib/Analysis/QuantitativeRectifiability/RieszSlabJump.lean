/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszPotentialConvexity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Explicit Riesz Potential Bounds and Quantitative Slab Jump Rigidity

This module proves explicit uniform potential and gradient bounds for renormalized Newtonian
potentials of measures with `n`-dimensional upper growth in `ℝ^{n+1}`, together with quantitative
slab constancy, two-sided jump bounds, normal alignment, and hyperplane offset estimates for a
global `(n, C)`-ADR measure `μ` supported on a closed set `E ⊆ ℝ^{n+1}` (`0 ∈ E`) whose off-set
Riesz field gradient vanishes identically on `Eᶜ` and which lies inside a thin slab
`|⟪y, ν⟫| ≤ h` on `closedBall 0 R`.

## Main results

* `PaperLib.MeasureTheory.rieszPotentialBound`, `PaperLib.MeasureTheory.rieszPotentialBound_nonneg`,
  `PaperLib.MeasureTheory.abs_rieszPotential_le_rieszPotentialBound`: explicit uniform upper bound
  on `|rieszPotential n μ z₀ x|` for `‖x - z₀‖ ≤ R_z`.
* `PaperLib.MeasureTheory.rieszPotential_supporting_hyperplane`,
  `PaperLib.MeasureTheory.norm_rieszDiff_le_of_convexOn_explicit`: supporting-hyperplane inequality
  and explicit local uniform bound on `‖rieszDiff n μ x z₀‖` for convex `rieszPotential n μ z₀`.
* `PaperLib.MeasureTheory.slabJumpUpperBound`, `PaperLib.MeasureTheory.slabJumpLowerBound`,
  `PaperLib.MeasureTheory.slabHalfWidthBound`: parameterized upper/lower jump envelopes and slab
  half-width threshold.
* `PaperLib.MeasureTheory.slab_constancy_and_jump_bounds`: constancy of `rieszDiff n μ · (H • ν)`
  on the two half-balls `B_pos, B_neg` of `ball 0 R`, two-sided bounds on the jump vector
  `w = -v_neg`, normal alignment `‖‖w‖⁻¹ • w - ν‖ ≤ 2 * h / (R - h)`, and hyperplane offset
  estimate `|c_neg / ‖w‖| ≤ h / (1 - (2 * h / (R - h)) ^ 2 / 2)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

public section

variable {n : ℕ}

/-- Explicit upper bound on `|rieszPotential n μ z₀ x|` for `‖x - z₀‖ ≤ R_z`, given
`HasUpperGrowth n A μ` and `μ (Metric.ball z₀ δ) = 0`. -/
noncomputable def rieszPotentialBound (n : ℕ) (A δ R_z : ℝ) : ℝ :=
  let R : ℝ := max (2 * R_z + 2) (δ + 1)
  let R' : ℝ := R + R_z + 1
  let M₁ : ℝ := max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) +
    δ ^ (-(n : ℝ)) * R_z
  let M₂ : ℝ := max |Real.log R'| 1
  ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2 * (2 * (2 : ℝ) ^ n * A * R⁻¹) +
    (((2 : ℝ) ^ (2 * n) + 18) * A + M₂ * (A * R ^ n)) + M₁ * (A * R ^ n)

private lemma abs_newtonKernel_le_on_annulus' (hn : 1 ≤ n)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {δ R : ℝ} (hδ : 0 < δ)
    (hlo : δ ≤ ‖z‖) (hhi : ‖z‖ ≤ R) :
    |newtonKernel n z| ≤ max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [newtonKernel_one]
    refine le_trans ?_ (le_max_left _ _)
    have h1 : Real.log δ ≤ Real.log ‖z‖ := Real.log_le_log hδ hlo
    have h2 : Real.log ‖z‖ ≤ Real.log R := Real.log_le_log (hδ.trans_le hlo) hhi
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log δ), le_abs_self (Real.log R),
      abs_nonneg (Real.log δ), abs_nonneg (Real.log R)]
  · rw [newtonKernel_of_ne_one hn1]
    refine le_trans ?_ (le_max_right _ _)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hsub : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have hinv : ((n : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsub
    have hpow : ‖z‖ ^ (1 - (n : ℝ)) ≤ δ ^ (1 - (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδ hlo (by linarith)
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith)),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ((n : ℝ) - 1)⁻¹ * ‖z‖ ^ (1 - (n : ℝ))
        ≤ 1 * δ ^ (1 - (n : ℝ)) :=
          mul_le_mul hinv hpow (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
      _ = δ ^ (1 - (n : ℝ)) := one_mul _

lemma rieszPotentialBound_nonneg {A δ R_z : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hR_z : 0 ≤ R_z) :
    0 ≤ rieszPotentialBound n A δ R_z := by
  dsimp only [rieszPotentialBound]
  have hR : 0 < max (2 * R_z + 2) (δ + 1) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hM₁ : 0 ≤ max (|Real.log δ| + |Real.log (max (2 * R_z + 2) (δ + 1))|)
      (δ ^ (1 - (n : ℝ))) + δ ^ (-(n : ℝ)) * R_z := by
    have h1 : 0 ≤ max (|Real.log δ| + |Real.log (max (2 * R_z + 2) (δ + 1))|)
        (δ ^ (1 - (n : ℝ))) := le_trans (by positivity) (le_max_left _ _)
    have h2 : 0 ≤ δ ^ (-(n : ℝ)) * R_z := by positivity
    linarith
  have hM₂ : 0 ≤ max |Real.log (max (2 * R_z + 2) (δ + 1) + R_z + 1)| 1 :=
    le_trans zero_le_one (le_max_right _ _)
  positivity

/-- Explicit uniform upper bound on `|rieszPotential n μ z₀ x|` on `closedBall z₀ R_z`. -/
lemma abs_rieszPotential_le_rieszPotentialBound {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {z₀ x : EuclideanSpace ℝ (Fin (n + 1))} {δ R_z : ℝ} (hδ : 0 < δ)
    (hz₀ : μ (Metric.ball z₀ δ) = 0) (hR_z : 0 ≤ R_z) (hx : ‖x - z₀‖ ≤ R_z) :
    |rieszPotential n μ z₀ x| ≤ rieszPotentialBound n A δ R_z := by
  set R : ℝ := max (2 * R_z + 2) (δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR_ge : 2 * R_z + 2 ≤ R := le_max_left _ _
  have hR_ge_δ : δ ≤ R := (by linarith : δ ≤ δ + 1).trans (le_max_right _ _)
  set R' : ℝ := R + R_z + 1
  set M₁ : ℝ := max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) + δ ^ (-(n : ℝ)) * R_z
  set M₂ : ℝ := max |Real.log R'| 1
  have hA : 0 ≤ A := hμ.1.le
  have hM₁ : 0 ≤ M₁ := by
    have h1 : 0 ≤ max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) :=
      le_trans (by positivity) (le_max_left _ _)
    have h2 : 0 ≤ δ ^ (-(n : ℝ)) * R_z := by positivity
    linarith
  have hM₂ : 0 ≤ M₂ := le_trans zero_le_one (le_max_right _ _)
  have hfar : ∫⁻ y in (Metric.ball z₀ R)ᶜ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ ≤
      ENNReal.ofReal
        (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2 * (2 * (2 : ℝ) ^ n * A * R⁻¹)) := by
    have hpt : ∀ y ∈ (Metric.ball z₀ R)ᶜ,
        ‖rieszPotentialIntegrand n z₀ x y‖ₑ ≤
          ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2) *
            ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) := fun y hy ↦ by
      have hyR : R ≤ ‖z₀ - y‖ := by
        rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy; exact hy
      have hne : z₀ - y ≠ 0 := norm_pos_iff.mp (hR_pos.trans_le hyR)
      have h2 : 2 * ‖x - z₀‖ ≤ ‖z₀ - y‖ := by linarith
      have ht := abs_newtonKernel_sub_taylor_le hn (z := z₀ - y) (h := x - z₀) hne h2
      have hadd : (z₀ - y) + (x - z₀) = x - y := by abel
      rw [hadd] at ht
      have hsq : ‖x - z₀‖ ^ 2 ≤ R_z ^ 2 := by nlinarith [norm_nonneg (x - z₀)]
      have ht' : |newtonKernel n (x - y) - newtonKernel n (z₀ - y) -
            ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| ≤
          ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2 * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) :=
        ht.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.rpow_nonneg (norm_nonneg _) _))
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ht'
    calc ∫⁻ y in (Metric.ball z₀ R)ᶜ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ
        ≤ ∫⁻ y in (Metric.ball z₀ R)ᶜ,
            ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2) *
              ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          setLIntegral_mono' measurableSet_ball.compl hpt
      _ = ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2) *
            ∫⁻ y in (Metric.ball z₀ R)ᶜ, ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2) *
            ENNReal.ofReal (2 * (2 : ℝ) ^ n * A * R⁻¹) :=
          mul_le_mul_right (setLIntegral_rpow_neg_succ_le hμ z₀ hR_pos) _
      _ = ENNReal.ofReal
            (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2 * (2 * (2 : ℝ) ^ n * A * R⁻¹)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hnear : ∫⁻ y in Metric.ball z₀ R, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ ≤
      ENNReal.ofReal ((((2 : ℝ) ^ (2 * n) + 18) * A + M₂ * (A * R ^ n)) +
        M₁ * (A * R ^ n)) := by
    have hae : Metric.ball z₀ R =ᵐ[μ] Metric.ball z₀ R \ Metric.ball z₀ δ := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun y hy ↦ by
        have h1 : y ∈ Metric.ball z₀ R := hy.1
        have h2 : ¬ (y ∈ Metric.ball z₀ R ∧ y ∉ Metric.ball z₀ δ) := hy.2
        tauto) hz₀, by simp⟩
    rw [setLIntegral_congr hae]
    have hpt1 : ∀ y ∈ Metric.ball z₀ R \ Metric.ball z₀ δ,
        ‖rieszPotentialIntegrand n z₀ x y‖ₑ ≤
          ENNReal.ofReal |newtonKernel n (x - y)| + ENNReal.ofReal M₁ := fun y ⟨hyR, hyδ⟩ ↦ by
      have hlo : δ ≤ ‖z₀ - y‖ := by
        rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyδ; exact hyδ
      have hhi : ‖z₀ - y‖ ≤ R := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyR; exact hyR.le
      have hG := abs_newtonKernel_le_on_annulus' hn hδ hlo hhi
      have hK : |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| ≤ δ ^ (-(n : ℝ)) * R_z := by
        calc |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫|
            ≤ ‖rieszLayerKernel n (z₀ - y)‖ * ‖x - z₀‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖z₀ - y‖ ^ (-(n : ℝ)) * R_z :=
              mul_le_mul (norm_rieszLayerKernel_le _) hx (norm_nonneg _)
                (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ δ ^ (-(n : ℝ)) * R_z :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hδ hlo (neg_nonpos.mpr (Nat.cast_nonneg n))) hR_z
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add (abs_nonneg _) hM₁]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |rieszPotentialIntegrand n z₀ x y| ≤
          |newtonKernel n (x - y)| + |newtonKernel n (z₀ - y)| +
            |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := by
        calc |newtonKernel n (x - y) - newtonKernel n (z₀ - y) -
              ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫|
            ≤ |newtonKernel n (x - y) - newtonKernel n (z₀ - y)| +
                |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := abs_sub _ _
          _ ≤ |newtonKernel n (x - y)| + |newtonKernel n (z₀ - y)| +
                |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := by
              linarith [abs_sub (newtonKernel n (x - y)) (newtonKernel n (z₀ - y))]
      linarith
    have hG_le : ∫⁻ y in Metric.ball z₀ R, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ ≤
        ENNReal.ofReal (((2 : ℝ) ^ (2 * n) + 18) * A + M₂ * (A * R ^ n)) := by
      have hsplit : Metric.ball z₀ R ⊆ Metric.ball x 1 ∪ (Metric.ball z₀ R \ Metric.ball x 1) :=
        fun y hy ↦ by
          by_cases h1 : y ∈ Metric.ball x 1 <;> [exact Or.inl h1; exact Or.inr ⟨hy, h1⟩]
      refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      have hball1 : ∫⁻ y in Metric.ball x 1, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ ≤
          ENNReal.ofReal (((2 : ℝ) ^ (2 * n) + 18) * A) := by
        simpa [Real.sqrt_one, mul_one] using setLIntegral_abs_newtonKernel_ball_le hn hμ x one_pos
          le_rfl
      refine add_le_add hball1 ?_
      have hpt2 : ∀ y ∈ Metric.ball z₀ R \ Metric.ball x 1,
          ENNReal.ofReal |newtonKernel n (x - y)| ≤ ENNReal.ofReal M₂ := fun y ⟨hyR, hy1⟩ ↦ by
        have hlo : (1 : ℝ) ≤ ‖x - y‖ := by
          rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy1; exact hy1
        have hhi : ‖x - y‖ ≤ R' := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyR
          have htri : ‖x - y‖ ≤ ‖x - z₀‖ + ‖z₀ - y‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (x - z₀) (z₀ - y)
          linarith
        have hG2 := abs_newtonKernel_le_on_annulus' hn one_pos hlo hhi
        simp only [Real.log_one, abs_zero, zero_add, Real.one_rpow] at hG2
        exact ENNReal.ofReal_le_ofReal hG2
      calc ∫⁻ y in Metric.ball z₀ R \ Metric.ball x 1,
            ENNReal.ofReal |newtonKernel n (x - y)| ∂μ
          ≤ ∫⁻ _y in Metric.ball z₀ R \ Metric.ball x 1, ENNReal.ofReal M₂ ∂μ :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt2
        _ = ENNReal.ofReal M₂ * μ (Metric.ball z₀ R \ Metric.ball x 1) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal M₂ * μ (Metric.ball z₀ R) :=
            mul_le_mul_right (measure_mono sdiff_subset) _
        _ ≤ ENNReal.ofReal M₂ * ENNReal.ofReal (A * R ^ n) :=
            mul_le_mul_right (hμ.2 z₀ R hR_pos) _
        _ = ENNReal.ofReal (M₂ * (A * R ^ n)) := by rw [ENNReal.ofReal_mul hM₂]
    have hmeas_G : Measurable fun y ↦ ENNReal.ofReal |newtonKernel n (x - y)| :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          (measurable_newtonKernel.comp (measurable_const.sub measurable_id)))
    calc ∫⁻ y in Metric.ball z₀ R \ Metric.ball z₀ δ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ
        ≤ ∫⁻ y in Metric.ball z₀ R \ Metric.ball z₀ δ,
            (ENNReal.ofReal |newtonKernel n (x - y)| + ENNReal.ofReal M₁) ∂μ :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt1
      _ = ∫⁻ y in Metric.ball z₀ R \ Metric.ball z₀ δ,
            ENNReal.ofReal |newtonKernel n (x - y)| ∂μ +
            ENNReal.ofReal M₁ * μ (Metric.ball z₀ R \ Metric.ball z₀ δ) := by
          rw [lintegral_add_left hmeas_G, setLIntegral_const]
      _ ≤ ∫⁻ y in Metric.ball z₀ R, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ +
            ENNReal.ofReal M₁ * μ (Metric.ball z₀ R) :=
          add_le_add (lintegral_mono_set sdiff_subset)
            (mul_le_mul_right (measure_mono sdiff_subset) _)
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (2 * n) + 18) * A + M₂ * (A * R ^ n)) +
            ENNReal.ofReal M₁ * ENNReal.ofReal (A * R ^ n) :=
          add_le_add hG_le (mul_le_mul_right (hμ.2 z₀ R hR_pos) _)
      _ = ENNReal.ofReal ((((2 : ℝ) ^ (2 * n) + 18) * A + M₂ * (A * R ^ n)) +
            M₁ * (A * R ^ n)) := by
          rw [← ENNReal.ofReal_mul hM₁, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have htot : ∫⁻ y, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ ≤
      ENNReal.ofReal (rieszPotentialBound n A δ R_z) := by
    have hunion : (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        Metric.ball z₀ R ∪ (Metric.ball z₀ R)ᶜ := (Set.union_compl_self _).symm
    calc ∫⁻ y, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ
        = ∫⁻ y in (Metric.ball z₀ R ∪ (Metric.ball z₀ R)ᶜ),
            ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ := by rw [← hunion, Measure.restrict_univ]
      _ ≤ (∫⁻ y in Metric.ball z₀ R, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ) +
            (∫⁻ y in (Metric.ball z₀ R)ᶜ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ (2 * n) + 18) * A + M₂ * (A * R ^ n)) +
            M₁ * (A * R ^ n)) +
          ENNReal.ofReal
            (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * R_z ^ 2 * (2 * (2 : ℝ) ^ n * A * R⁻¹)) :=
          add_le_add hnear hfar
      _ = ENNReal.ofReal (rieszPotentialBound n A δ R_z) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [rieszPotentialBound]; ring
  have h1 : ENNReal.ofReal |rieszPotential n μ z₀ x| ≤
      ENNReal.ofReal (rieszPotentialBound n A δ R_z) := by
    calc ENNReal.ofReal |rieszPotential n μ z₀ x|
        = ‖∫ y, rieszPotentialIntegrand n z₀ x y ∂μ‖ₑ := by
          rw [← ofReal_norm, Real.norm_eq_abs]; rfl
      _ ≤ ∫⁻ y, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ENNReal.ofReal (rieszPotentialBound n A δ R_z) := htot
  exact (ENNReal.ofReal_le_ofReal_iff (rieszPotentialBound_nonneg hA hδ hR_z)).mp h1

/-- **Supporting-hyperplane inequality** for a convex `rieszPotential n μ z₀`: at any point
`x ∉ spt μ`, `Ψ(x) + ⟪rieszDiff n μ x z₀, y - x⟫ ≤ Ψ(y)` for every `y ∈ ℝ^{n+1}`. -/
lemma rieszPotential_supporting_hyperplane {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {z₀ x : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0) (hx : μ (Metric.ball x δ) = 0)
    (hΨ_conv : ConvexOn ℝ Set.univ (rieszPotential n μ z₀))
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszPotential n μ z₀ x + ⟪rieszDiff n μ x z₀, y - x⟫ ≤ rieszPotential n μ z₀ y := by
  set v := rieszDiff n μ x z₀
  set δ_m : ℝ := min δ δ₀
  have hδ_m : 0 < δ_m := lt_min hδ hδ₀
  have hfd := hasFDerivAt_rieszPotential hn hμ hδ_m
    (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hx)
    (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀)
  let f : ℝ → ℝ := fun t ↦ rieszPotential n μ z₀ (x + t • (y - x))
  have hf_d0 : HasDerivAt f ⟪v, y - x⟫ 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      rwa [one_smul] at h
    have hfd0 : HasFDerivAt (rieszPotential n μ z₀) (innerSL ℝ v) (x + (0 : ℝ) • (y - x)) := by
      simpa [v] using hfd
    have hc := hfd0.comp_hasDerivAt 0 hγ
    rw [innerSL_apply_apply] at hc
    exact hc
  have hslope_tend : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 ⟪v, y - x⟫) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hf_d0
    refine (h1.mono_left (nhdsWithin_mono 0
      (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht ↦ ne_of_gt ht))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ht : 0 < t)
    simp [slope_def_field, div_eq_inv_mul]
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t - f 0) / t ≤ f 1 - f 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hconv_t : f t ≤ (1 - t) * f 0 + t * f 1 := by
      have hc : rieszPotential n μ z₀ ((1 - t) • x + t • y) ≤
          (1 - t) • rieszPotential n μ z₀ x + t • rieszPotential n μ z₀ y :=
        hΨ_conv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith) ht0.le (by ring)
      have hf1 : f 1 = rieszPotential n μ z₀ y := by simp [f]
      have hf0 : f 0 = rieszPotential n μ z₀ x := by simp [f]
      simpa [f, hcomb, hf0, hf1] using hc
    rw [div_le_iff₀ ht0]
    linarith
  have hle : ⟪v, y - x⟫ ≤ f 1 - f 0 := le_of_tendsto hslope_tend hslope_le
  have hf1 : f 1 = rieszPotential n μ z₀ y := by simp [f]
  have hf0 : f 0 = rieszPotential n μ z₀ x := by simp [f]
  linarith

/-- Explicit uniform gradient bound from convexity of `rieszPotential n μ z₀`: for
`‖x - z₀‖ ≤ R_z` with `x ∉ spt μ`,
`‖rieszDiff n μ x z₀‖ ≤ 2 * rieszPotentialBound n A δ₀ (R_z + 1)`. -/
lemma norm_rieszDiff_le_of_convexOn_explicit {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {z₀ x : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ δ R_z : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0) (hx : μ (Metric.ball x δ) = 0)
    (hΨ_conv : ConvexOn ℝ Set.univ (rieszPotential n μ z₀))
    (hR_z : 0 ≤ R_z) (hxz : ‖x - z₀‖ ≤ R_z) :
    ‖rieszDiff n μ x z₀‖ ≤ 2 * rieszPotentialBound n A δ₀ (R_z + 1) := by
  set v := rieszDiff n μ x z₀
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg (by norm_num) (rieszPotentialBound_nonneg hμ.1.le hδ₀ (by linarith))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set e : EuclideanSpace ℝ (Fin (n + 1)) := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hsup := rieszPotential_supporting_hyperplane hn hμ hδ₀ hδ hz₀ hx hΨ_conv (x + e)
  have hsub : x + e - x = e := by abel
  rw [hsub] at hsup
  have hin : ⟪v, e⟫ = ‖v‖ := by
    dsimp only [e]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv_pos.ne']
  have h1 : |rieszPotential n μ z₀ x| ≤ rieszPotentialBound n A δ₀ (R_z + 1) :=
    abs_rieszPotential_le_rieszPotentialBound hn hμ hδ₀ hz₀ (by linarith) (by linarith)
  have h2 : |rieszPotential n μ z₀ (x + e)| ≤ rieszPotentialBound n A δ₀ (R_z + 1) := by
    refine abs_rieszPotential_le_rieszPotentialBound hn hμ hδ₀ hz₀ (by linarith) ?_
    have htri : ‖x + e - z₀‖ ≤ ‖x - z₀‖ + ‖e‖ := by
      have : x + e - z₀ = (x - z₀) + e := by abel
      rw [this]; exact norm_add_le _ _
    rw [he] at htri; linarith
  have h3 : ‖v‖ ≤ rieszPotential n μ z₀ (x + e) - rieszPotential n μ z₀ x := by
    change rieszPotential n μ z₀ x + ⟪v, e⟫ ≤ rieszPotential n μ z₀ (x + e) at hsup
    rw [hin] at hsup; linarith
  linarith [le_abs_self (rieszPotential n μ z₀ (x + e)), neg_abs_le (rieszPotential n μ z₀ x)]

private noncomputable def radialBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1, 4, zero_lt_one, by norm_num⟩

private lemma exists_radialBumpDerivBound :
    ∃ M > 0, ∀ t : ℝ, |deriv radialBump1D t| ≤ M := by
  have hcont : Continuous (deriv radialBump1D) :=
    (radialBump1D.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_deriv le_rfl
  have hcs : HasCompactSupport (deriv radialBump1D) := radialBump1D.hasCompactSupport.deriv
  obtain ⟨M₀, hM₀⟩ := hcont.norm.bounded_above_of_compact_support hcs.norm
  refine ⟨max M₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t ↦ ?_⟩
  exact (by simpa [Real.norm_eq_abs] using hM₀ t : |deriv radialBump1D t| ≤ M₀).trans
    (le_max_left _ _)

private noncomputable def radialBumpDerivBound : ℝ :=
  Classical.choose exists_radialBumpDerivBound

private lemma radialBumpDerivBound_pos : 0 < radialBumpDerivBound :=
  (Classical.choose_spec exists_radialBumpDerivBound).1

private lemma abs_deriv_radialBump1D_le (t : ℝ) : |deriv radialBump1D t| ≤ radialBumpDerivBound :=
  (Classical.choose_spec exists_radialBumpDerivBound).2 t

private lemma radialBump1D_of_le_one {t : ℝ} (ht : |t| ≤ 1) : radialBump1D t = 1 := by
  refine radialBump1D.one_of_mem_closedBall ?_
  simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialBump1D] using ht

private lemma radialBump1D_of_ge_four {t : ℝ} (ht : 4 ≤ |t|) : radialBump1D t = 0 := by
  refine radialBump1D.zero_of_le_dist ?_
  simpa [dist_zero_right, Real.norm_eq_abs, radialBump1D] using ht

private lemma deriv_radialBump1D_of_ge_four {t : ℝ} (ht : 4 ≤ t) :
    deriv radialBump1D t = 0 := by
  have hts_not : t ∉ Function.support (deriv radialBump1D) := fun hmem ↦ by
    have hmem2 : t ∈ Metric.closedBall (0 : ℝ) 4 :=
      radialBump1D.tsupport_eq ▸ tsupport_deriv_subset (subset_tsupport _ hmem)
    have hle4 : t ≤ 4 := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)] using hmem2
    have heq4 : t = 4 := le_antisymm hle4 ht
    rw [heq4] at hmem
    have hlim : Tendsto (deriv radialBump1D) (𝓝[>] (4 : ℝ)) (𝓝 (deriv radialBump1D 4)) :=
      ((radialBump1D.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_deriv
        le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : ∀ᶠ s in 𝓝[>] (4 : ℝ), deriv radialBump1D s = 0 := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 4 < s)
      have hev : radialBump1D =ᶠ[𝓝 s] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hs] with u (hu : 4 < u)
        exact radialBump1D_of_ge_four (by rw [abs_of_nonneg (by linarith)]; linarith)
      exact hev.deriv_eq.trans (by simp)
    exact hmem (tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      (hzero.mono fun s hs ↦ hs.symm)))
  exact Function.notMem_support.mp hts_not

/-- Explicit upper bound on the slab jump `‖w‖` for an `(n, C)`-ADR measure with basepoint height
`H`, basepoint null-ball radius `δ₀`, and radial test-function scale `ρ`. -/
noncomputable def slabJumpUpperBound (n : ℕ) (C δ₀ H ρ : ℝ) : ℝ :=
  2 * rieszPotentialBound n ((2 : ℝ) ^ n * C) δ₀ (H + 2 * ρ + 1)

/-- Explicit positive scale-invariant lower bound on the normal jump `⟪w, ν⟫` for an `(n, C)`-ADR
measure. -/
noncomputable def slabJumpLowerBound (n : ℕ) (C : ℝ) : ℝ :=
  divConst n * C⁻¹ / (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2))

/-- Explicit slab half-width threshold `h ≤ slabHalfWidthBound n C δ₀ H ρ` ensuring both `h ≤ ρ / 2`
and that the mid-slab contribution to the radial test integral is dominated by half of the
divergence lower bound. -/
noncomputable def slabHalfWidthBound (n : ℕ) (C δ₀ H ρ : ℝ) : ℝ :=
  ρ * min (1 / 2)
    (divConst n * C⁻¹ /
      (2 * (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ + 1) *
        (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) + 1)))

lemma slabJumpUpperBound_nonneg {C δ₀ H ρ : ℝ} (hC : 0 < C) (hδ₀ : 0 < δ₀)
    (hH : 0 ≤ H) (hρ : 0 ≤ ρ) :
    0 ≤ slabJumpUpperBound n C δ₀ H ρ :=
  mul_nonneg (by norm_num)
    (rieszPotentialBound_nonneg (by positivity) hδ₀ (by linarith))

lemma slabJumpLowerBound_pos {C : ℝ} (hC : 0 < C) : 0 < slabJumpLowerBound n C := by
  dsimp only [slabJumpLowerBound]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      (measure_ball_lt_top.ne)
  have hdc : 0 < divConst n := divConst_pos n
  positivity

lemma slabHalfWidthBound_pos {C δ₀ H ρ : ℝ} (hC : 0 < C) (hδ₀ : 0 < δ₀)
    (hH : 0 ≤ H) (hρ : 0 < ρ) :
    0 < slabHalfWidthBound n C δ₀ H ρ := by
  dsimp only [slabHalfWidthBound]
  refine mul_pos hρ (lt_min (by norm_num) ?_)
  have hdc : 0 < divConst n := divConst_pos n
  have hrb : 0 < radialBumpDerivBound := radialBumpDerivBound_pos
  have hup : 0 ≤ slabJumpUpperBound n C δ₀ H ρ := slabJumpUpperBound_nonneg hC hδ₀ hH hρ.le
  have hvr : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    ENNReal.toReal_nonneg
  positivity

lemma slabHalfWidthBound_le {C δ₀ H ρ : ℝ} (hρ : 0 ≤ ρ) :
    slabHalfWidthBound n C δ₀ H ρ ≤ ρ / 2 := by
  dsimp only [slabHalfWidthBound]
  calc ρ * min (1 / 2) _ ≤ ρ * (1 / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hρ
    _ = ρ / 2 := by ring

private lemma volume_real_ball_two_mul {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) =
      ρ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hb1 : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) (2 * ρ) = Set.univ := by
      ext x
      simp only [Metric.mem_ball, Set.mem_univ, iff_true]
      rw [Subsingleton.elim x 0, dist_self]
      positivity
    have hb2 : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 2 = Set.univ := by
      ext x
      simp only [Metric.mem_ball, Set.mem_univ, iff_true]
      rw [Subsingleton.elim x 0, dist_self]
      norm_num
    rw [hb1, hb2, pow_zero, one_mul]
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn0⟩ 1, 0, fun h ↦ by
        have h0 := congr_arg (fun f : EuclideanSpace ℝ (Fin n) ↦
          f ⟨0, Nat.pos_of_ne_zero hn0⟩) h
        simp at h0⟩⟩
    have h1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) =
        ENNReal.ofReal ((2 * ρ) ^ n) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.addHaar_ball (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (x := 0) (r := 2 * ρ) (by positivity)
    have h2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) =
        ENNReal.ofReal ((2 : ℝ) ^ n) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.addHaar_ball (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (x := 0) (r := 2) (by norm_num)
    have hpow : ENNReal.ofReal ((2 * ρ) ^ n) =
        ENNReal.ofReal (ρ ^ n) * ENNReal.ofReal ((2 : ℝ) ^ n) := by
      rw [mul_pow, mul_comm, ENNReal.ofReal_mul (pow_nonneg hρ.le n)]
    have heq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) =
        ENNReal.ofReal (ρ ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) := by
      rw [h1, hpow, mul_assoc, h2]
    simp only [Measure.real, heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le n)]

private lemma inner_lineSplit_eq_fst (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪lineSplit e he (t, y), e⟫ = t := by
  rw [lineSplit_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  have horth : ⟪((orthoComplBasis e he).repr.symm y : EuclideanSpace ℝ (Fin (n + 1))), e⟫ = 0 := by
    have hmem := ((orthoComplBasis e he).repr.symm y).2
    have he_mem : e ∈ Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Submodule.subset_span (Set.mem_singleton e)
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal he_mem hmem
  rw [horth]
  ring

private lemma lineSplit_neg_snd (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ⟪v, e⟫ = 0) :
    ⟪lineSplit e he (t, -y), v⟫ = -⟪lineSplit e he (t, y), v⟫ := by
  simp only [lineSplit_apply, map_neg, Submodule.coe_neg, inner_add_left, inner_neg_left,
    real_inner_smul_left]
  rw [real_inner_comm v e, hv]
  ring

private lemma hasFDerivAt_radialTest {ρ : ℝ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ radialBump1D (‖z‖ ^ 2 / ρ ^ 2))
      ((deriv radialBump1D (‖x‖ ^ 2 / ρ ^ 2) * (2 / ρ ^ 2)) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ 2 / ρ ^ 2)
      ((2 / ρ ^ 2 : ℝ) • innerSL ℝ x) x := by
    have h1 : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ 2 / ρ ^ 2) =
        fun z ↦ (ρ ^ 2)⁻¹ * ⟪z, z⟫ :=
      funext fun z ↦ by rw [real_inner_self_eq_norm_sq, div_eq_inv_mul]
    rw [h1]
    have h2 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (ρ ^ 2)⁻¹
    refine h2.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, real_inner_comm, two_mul, div_eq_mul_inv]
    ring
  have hdiff : DifferentiableAt ℝ radialBump1D (‖x‖ ^ 2 / ρ ^ 2) :=
    (radialBump1D.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero _
  have hc := hdiff.hasDerivAt.comp_hasFDerivAt x hsq
  refine hc.congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply]
  ring

private lemma contDiff_radialTest (ρ : ℝ) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ radialBump1D (‖z‖ ^ 2 / ρ ^ 2)) := by
  have hsq : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ 2 / ρ ^ 2) := by
    have h1 : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ 2 / ρ ^ 2) =
        fun z ↦ ⟪z, z⟫ / ρ ^ 2 :=
      funext fun z ↦ by rw [real_inner_self_eq_norm_sq]
    rw [h1]
    exact (contDiff_id.inner ℝ contDiff_id).div_const (ρ ^ 2)
  exact (radialBump1D.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp hsq

private lemma hasCompactSupport_radialTest {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ radialBump1D (‖z‖ ^ 2 / ρ ^ 2)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ)) fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have h4 : (4 : ℝ) ≤ |‖z‖ ^ 2 / ρ ^ 2| := by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  exact hz (radialBump1D_of_ge_four h4)

private lemma integral_radialTest_fderiv_halfSpace_eq
    {ν v_neg : EuclideanSpace ℝ (Fin (n + 1))} {ρ h : ℝ}
    (hν : ‖ν‖ = 1) (hρ : 0 < ρ) (hh_le : h ≤ 3 * ρ) :
    ∫ x in {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ < -h},
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ radialBump1D (‖z‖ ^ 2 / ρ ^ 2))
          x v_neg ∂volume =
      ⟪v_neg, ν⟫ *
        ∫ y : EuclideanSpace ℝ (Fin n), radialBump1D (((-h) ^ 2 + ‖y‖ ^ 2) / ρ ^ 2) ∂volume := by
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ radialBump1D (‖x‖ ^ 2 / ρ ^ 2)
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_radialTest ρ
  have hφ_cs : HasCompactSupport φ := hasCompactSupport_radialTest hρ
  have hF_fd : ∀ x v, fderiv ℝ φ x v =
      deriv radialBump1D (‖x‖ ^ 2 / ρ ^ 2) * ((2 / ρ ^ 2) * ⟪x, v⟫) := fun x v ↦ by
    rw [(hasFDerivAt_radialTest (ρ := ρ) x).fderiv]
    simp [innerSL_apply_apply]; ring
  let v_perp : EuclideanSpace ℝ (Fin (n + 1)) := v_neg - ⟪v_neg, ν⟫ • ν
  have hv_decomp : v_neg = ⟪v_neg, ν⟫ • ν + v_perp := by dsimp only [v_perp]; abel
  have hv_orth : ⟪v_perp, ν⟫ = 0 := by
    dsimp only [v_perp]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
  have hmp := measurePreserving_lineSplit ν hν
  have hme : MeasurableEmbedding (lineSplit ν hν) := by
    obtain ⟨Φ, hΦ⟩ := lineSplit_homeomorph ν hν
    rw [← hΦ]; exact Φ.measurableEmbedding
  have hmeas_H : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ < -h} :=
    measurableSet_lt (continuous_id.inner continuous_const).measurable measurable_const
  change ∫ x in {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ < -h},
      fderiv ℝ φ x v_neg ∂volume = _
  rw [← integral_indicator hmeas_H, ← hmp.integral_comp hme]
  have hpre : ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      Set.indicator {x | ⟪x, ν⟫ < -h} (fun x ↦ fderiv ℝ φ x v_neg) (lineSplit ν hν p) =
        (if p.1 < -h then ⟪v_neg, ν⟫ * fderiv ℝ φ (lineSplit ν hν p) ν else 0) +
        (if p.1 < -h then fderiv ℝ φ (lineSplit ν hν p) v_perp else 0) := by
    intro ⟨t, y⟩
    have hin : ⟪lineSplit ν hν (t, y), ν⟫ = t := inner_lineSplit_eq_fst ν hν t y
    by_cases ht : t < -h
    · have hmem : lineSplit ν hν (t, y) ∈ {x | ⟪x, ν⟫ < -h} := by
        change ⟪lineSplit ν hν (t, y), ν⟫ < -h; rw [hin]; exact ht
      rw [Set.indicator_of_mem hmem]
      simp only [ht, ↓reduceIte]
      conv_lhs => rw [hv_decomp]
      rw [map_add, map_smul, smul_eq_mul]
    · have hnot : lineSplit ν hν (t, y) ∉ {x | ⟪x, ν⟫ < -h} := by
        change ¬ (⟪lineSplit ν hν (t, y), ν⟫ < -h); rw [hin]; exact ht
      rw [Set.indicator_of_notMem hnot]
      simp only [ht, ↓reduceIte, add_zero]
  simp_rw [hpre]
  have hcont_fd : ∀ u : EuclideanSpace ℝ (Fin (n + 1)),
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        if p.1 < -h then fderiv ℝ φ (lineSplit ν hν p) u else 0)
        (volume.prod volume) := fun u ↦ by
    have hg_cs : HasCompactSupport (fun x ↦ fderiv ℝ φ x u) :=
      (hφ_cs.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦ L u) rfl
    have hg_int : Integrable (fun x ↦ fderiv ℝ φ x u) volume :=
      ((hφ_c1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport hg_cs
    have hcomp := (hmp.integrable_comp_emb hme).mpr hg_int
    let S_lt : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | p.1 < -h}
    have hS_lt : MeasurableSet S_lt := measurableSet_lt measurable_fst measurable_const
    refine (hcomp.indicator hS_lt).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.1 < -h
    · have hmem : p ∈ S_lt := hp
      simp [Set.indicator_of_mem hmem, hp]
    · have hnot : p ∉ S_lt := hp
      simp [Set.indicator_of_notMem hnot, hp]
  rw [integral_add ((hcont_fd ν).const_mul ⟪v_neg, ν⟫ |>.congr
    (Filter.Eventually.of_forall fun p ↦ by
      by_cases hp : p.1 < -h <;> simp [hp])) (hcont_fd v_perp)]
  have hperp_zero : ∫ p : ℝ × EuclideanSpace ℝ (Fin n),
      (if p.1 < -h then fderiv ℝ φ (lineSplit ν hν p) v_perp else 0)
      ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ (hcont_fd v_perp)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    simp only [Pi.zero_apply]
    by_cases ht : t < -h
    · have hif : (fun y : EuclideanSpace ℝ (Fin n) ↦
          if (t, y).1 < -h then fderiv ℝ φ (lineSplit ν hν (t, y)) v_perp else 0) =
          fun y ↦ fderiv ℝ φ (lineSplit ν hν (t, y)) v_perp := funext fun _ ↦ by simp [ht]
      rw [hif]
      have hodd : ∀ y : EuclideanSpace ℝ (Fin n),
          fderiv ℝ φ (lineSplit ν hν (t, -y)) v_perp =
            -fderiv ℝ φ (lineSplit ν hν (t, y)) v_perp := fun y ↦ by
        rw [hF_fd, hF_fd, norm_lineSplit_sq, norm_lineSplit_sq, norm_neg,
          lineSplit_neg_snd ν hν t y hv_orth]
        ring
      have hneg := integral_neg_eq_self (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ φ (lineSplit ν hν (t, y)) v_perp) volume
      simp_rw [hodd, integral_neg] at hneg
      linarith
    · have hif : (fun y : EuclideanSpace ℝ (Fin n) ↦
          if (t, y).1 < -h then fderiv ℝ φ (lineSplit ν hν (t, y)) v_perp else 0) =
          fun _ ↦ 0 := funext fun _ ↦ by simp [ht]
      rw [hif, integral_zero]
  rw [hperp_zero, add_zero]
  have hfactor : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      if p.1 < -h then ⟪v_neg, ν⟫ * fderiv ℝ φ (lineSplit ν hν p) ν else 0) =
      fun p ↦ ⟪v_neg, ν⟫ * (if p.1 < -h then fderiv ℝ φ (lineSplit ν hν p) ν else 0) :=
    funext fun p ↦ by by_cases hp : p.1 < -h <;> simp [hp]
  rw [hfactor, integral_const_mul]
  congr 1
  rw [integral_prod_symm _ (hcont_fd ν)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hle3 : -(3 * ρ) ≤ -h := by linarith
  have hzero_le3 : ∀ t : ℝ, t ≤ -(3 * ρ) → fderiv ℝ φ (lineSplit ν hν (t, y)) ν = 0 :=
    fun t ht ↦ by
      rw [hF_fd, deriv_radialBump1D_of_ge_four (by
        rw [norm_lineSplit_sq, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖y‖]), zero_mul]
  have hIoc : ∫ t : ℝ, (if t < -h then fderiv ℝ φ (lineSplit ν hν (t, y)) ν else 0) ∂volume =
      ∫ t in (-(3 * ρ))..(-h), fderiv ℝ φ (lineSplit ν hν (t, y)) ν := by
    rw [intervalIntegral.integral_of_le hle3, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -h := by rw [ae_iff]; simp
    filter_upwards [hne] with t htne
    by_cases hlt : t < -h
    · simp only [hlt, ↓reduceIte]
      by_cases hgt3 : -(3 * ρ) < t
      · rw [Set.indicator_of_mem (s := Set.Ioc (-(3 * ρ)) (-h)) ⟨hgt3, hlt.le⟩]
      · push Not at hgt3
        rw [Set.indicator_of_notMem (s := Set.Ioc (-(3 * ρ)) (-h))
          (fun hmem ↦ by linarith [hmem.1])]
        exact hzero_le3 t hgt3
    · simp only [hlt, ↓reduceIte]
      rw [Set.indicator_of_notMem (s := Set.Ioc (-(3 * ρ)) (-h))]
      intro hmem; exact hlt (lt_of_le_of_ne hmem.2 htne)
  change ∫ t : ℝ, (if t < -h then fderiv ℝ φ (lineSplit ν hν (t, y)) ν else 0) ∂volume = _
  rw [hIoc]
  have hderiv : ∀ t ∈ Set.uIcc (-(3 * ρ)) (-h),
      HasDerivAt (fun s : ℝ ↦ φ (lineSplit ν hν (s, y)))
        (fderiv ℝ φ (lineSplit ν hν (t, y)) ν) t := fun t _ ↦ by
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ (lineSplit ν hν (t, y))) (lineSplit ν hν (t, y)) :=
      (hφ_c1.differentiable one_ne_zero _).hasFDerivAt
    exact hfd_φ.comp_hasDerivAt t (hasDerivAt_lineSplit ν hν y t)
  have hcont_t : Continuous (fun t : ℝ ↦ fderiv ℝ φ (lineSplit ν hν (t, y)) ν) := by
    have h1 : Continuous (fun t : ℝ ↦ lineSplit ν hν (t, y)) := by
      obtain ⟨Φ, hΦ⟩ := lineSplit_homeomorph ν hν
      rw [show (fun t ↦ lineSplit ν hν (t, y)) = fun t ↦ Φ (t, y) by funext t; rw [hΦ]]
      exact Φ.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((hφ_c1.continuous_fderiv one_ne_zero).comp h1).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_t.intervalIntegrable _ _)]
  have hzero3 : φ (lineSplit ν hν (-(3 * ρ), y)) = 0 := by
    dsimp only [φ]
    refine radialBump1D_of_ge_four ?_
    rw [norm_lineSplit_sq, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖y‖]
  rw [hzero3, sub_zero]
  dsimp only [φ]
  rw [norm_lineSplit_sq]

private lemma slab_jump_lower_bound {C R H δ₀ ρ h : ℝ} (hC : 0 < C)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hADR : IsADRMeasureWith n C μ E)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    {ν v_neg : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (hδ₀ : 0 < δ₀) (hH : 0 ≤ H) (hρ : 0 < ρ) (hρR : 2 * ρ ≤ R)
    (hh_pos : 0 < h) (hh_le : h ≤ slabHalfWidthBound n C δ₀ H ρ)
    (hz₀_null : μ (Metric.ball (H • ν) δ₀) = 0)
    (hVpos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, h < ⟪x, ν⟫ →
      rieszDiff n μ x (H • ν) = 0)
    (hVneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, ⟪x, ν⟫ < -h →
      rieszDiff n μ x (H • ν) = v_neg)
    (hV_bd2 : ∀ x ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ),
      ‖rieszDiff n μ x (H • ν)‖ ≤ slabJumpUpperBound n C δ₀ H ρ) :
    slabJumpLowerBound n C ≤ ⟪-v_neg, ν⟫ := by
  set z₀ : EuclideanSpace ℝ (Fin (n + 1)) := H • ν
  have hh_half : h ≤ ρ / 2 := hh_le.trans (slabHalfWidthBound_le hρ.le)
  have hsf : SigmaFinite μ := hADR.sigmaFinite
  have hμ : HasUpperGrowth n ((2 : ℝ) ^ n * C) μ := hADR.hasUpperGrowth
  have hvolE : volume E = 0 := hADR.volume_eq_zero
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ radialBump1D (‖x‖ ^ 2 / ρ ^ 2)
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_radialTest ρ
  have hφ_cs : HasCompactSupport φ := hasCompactSupport_radialTest hρ
  have hdiv := integral_fderiv_rieszDiff_eq hμ hδ₀ hz₀_null hφ_c1 hφ_cs
  have hφ_int_ge : C⁻¹ * ρ ^ n ≤ ∫ y, φ y ∂μ := by
    let _ := hADR.isLocallyFiniteMeasure
    have hφ_int : Integrable φ μ :=
      (hφ_c1.continuous).integrable_of_hasCompactSupport hφ_cs
    have hind_int : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ).indicator
        (fun _ ↦ (1 : ℝ))) μ :=
      (integrableOn_const (hs := ((hADR.ball_le h0 hρ).trans_lt
        ENNReal.ofReal_lt_top).ne)).integrable_indicator measurableSet_ball
    have hle : (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ).indicator (fun _ ↦ (1 : ℝ)) ≤
        φ := fun y ↦ by
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ
      · rw [Set.indicator_of_mem hy]
        have h1 : |‖y‖ ^ 2 / ρ ^ 2| ≤ 1 := by
          rw [Metric.mem_ball, dist_zero_right] at hy
          rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
          nlinarith [norm_nonneg y]
        exact (radialBump1D_of_le_one h1).ge
      · rw [Set.indicator_of_notMem hy]
        exact radialBump1D.nonneg
    have hint_le := integral_mono hind_int hφ_int hle
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one] at hint_le
    have hball_ge : C⁻¹ * ρ ^ n ≤ μ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ) := by
      have h1 := hADR.le_ball h0 hρ
      have hne_top : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ) ≠ ⊤ :=
        ((hADR.ball_le h0 hρ).trans_lt ENNReal.ofReal_lt_top).ne
      have h2 := ENNReal.toReal_mono hne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    exact hball_ge.trans hint_le
  have hdiv_le : ∫ x, fderiv ℝ φ x (rieszDiff n μ x z₀) ∂volume ≤
      -(divConst n * C⁻¹ * ρ ^ n) := by
    rw [hdiv]; have hdc : 0 < divConst n := divConst_pos n; nlinarith
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ fderiv ℝ φ x (rieszDiff n μ x z₀)
  have hF_fd : ∀ x v, fderiv ℝ φ x v =
      deriv radialBump1D (‖x‖ ^ 2 / ρ ^ 2) * ((2 / ρ ^ 2) * ⟪x, v⟫) := fun x v ↦ by
    rw [(hasFDerivAt_radialTest (ρ := ρ) x).fderiv]
    simp [innerSL_apply_apply]; ring
  have hF_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ),
      F x = 0 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
    dsimp only [F]
    rw [hF_fd, deriv_radialBump1D_of_ge_four (by
      rw [le_div_iff₀ (by positivity)]; nlinarith), zero_mul]
  let S_pos : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.ball 0 (2 * ρ) ∩ {x | h < ⟪x, ν⟫}
  let S_neg : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.ball 0 (2 * ρ) ∩ {x | ⟪x, ν⟫ < -h}
  let S_mid : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.ball 0 (2 * ρ) ∩ {x | |⟪x, ν⟫| ≤ h}
  have hSpos_meas : MeasurableSet S_pos :=
    measurableSet_ball.inter (measurableSet_lt measurable_const
      (continuous_id.inner continuous_const).measurable)
  have hSneg_meas : MeasurableSet S_neg :=
    measurableSet_ball.inter (measurableSet_lt
      (continuous_id.inner continuous_const).measurable measurable_const)
  have hS0_meas : MeasurableSet S_mid :=
    measurableSet_ball.inter (measurableSet_le
      (continuous_abs.comp (continuous_id.inner continuous_const)).measurable measurable_const)
  have hF_int : Integrable F volume := by
    have hV_int : IntegrableOn (rieszDiff n μ · z₀) (Metric.ball 0 (2 * ρ)) volume := by
      have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ) ⊆
          Metric.ball z₀ (H + 2 * ρ + 1) := fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hx
        rw [Metric.mem_ball, dist_eq_norm]
        have hz0_n : ‖z₀‖ = H := by
          dsimp only [z₀]; rw [norm_smul, hν, Real.norm_of_nonneg hH]; ring
        calc ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := norm_sub_le x z₀
          _ < H + 2 * ρ + 1 := by linarith
      exact (integrableOn_rieszDiff_ball hμ hδ₀ hz₀_null z₀ (by linarith)).mono_set hsub
    have hF_on : IntegrableOn F (Metric.ball 0 (2 * ρ)) volume := by
      have hf'_cont : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv one_ne_zero
      refine Integrable.mono' (hV_int.norm.const_mul (radialBumpDerivBound * (4 / ρ))) ?_ ?_
      · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hf'_cont.aestronglyMeasurable.prodMk hV_int.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        dsimp only [F]; rw [hF_fd, Real.norm_eq_abs, abs_mul, abs_mul]
        rw [Metric.mem_ball, dist_zero_right] at hx
        have h1 : |deriv radialBump1D (‖x‖ ^ 2 / ρ ^ 2)| ≤ radialBumpDerivBound :=
          abs_deriv_radialBump1D_le _
        have h2 : |⟪x, rieszDiff n μ x z₀⟫| ≤ (2 * ρ) * ‖rieszDiff n μ x z₀‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))
        have hrb := radialBumpDerivBound_pos
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ρ ^ 2)]
        have h3 : (2 / ρ ^ 2) * ((2 * ρ) * ‖rieszDiff n μ x z₀‖) =
            (4 / ρ) * ‖rieszDiff n μ x z₀‖ := by field_simp [hρ.ne']; ring
        have h4 : (2 / ρ ^ 2) * |⟪x, rieszDiff n μ x z₀⟫| ≤
            (4 / ρ) * ‖rieszDiff n μ x z₀‖ := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        calc |deriv radialBump1D (‖x‖ ^ 2 / ρ ^ 2)| *
              ((2 / ρ ^ 2) * |⟪x, rieszDiff n μ x z₀⟫|)
            ≤ radialBumpDerivBound * ((4 / ρ) * ‖rieszDiff n μ x z₀‖) :=
              mul_le_mul h1 h4 (by positivity) hrb.le
          _ = radialBumpDerivBound * (4 / ρ) * ‖rieszDiff n μ x z₀‖ := by ring
    rw [← integrableOn_univ]
    have hsplit : (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        Metric.ball 0 (2 * ρ) ∪ (Metric.ball 0 (2 * ρ))ᶜ := (Set.union_compl_self _).symm
    rw [hsplit]
    refine integrableOn_union.mpr ⟨hF_on, ?_⟩
    exact integrableOn_zero.congr_fun (fun x hx ↦ (hF_zero_out x hx).symm)
      measurableSet_ball.compl
  have hF_split : ∫ x, F x ∂volume =
      (∫ x in S_pos, F x ∂volume) + (∫ x in S_neg, F x ∂volume) + (∫ x in S_mid, F x ∂volume) := by
    have hball_eq : ∫ x, F x ∂volume = ∫ x in Metric.ball 0 (2 * ρ), F x ∂volume := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ)
      · simp [hx]
      · simp [hx, hF_zero_out x hx]
    have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ) =
        (S_pos ∪ S_neg) ∪ S_mid := by
      ext x
      simp only [S_pos, S_neg, S_mid, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_le]
      constructor
      · intro hx
        by_cases h1 : h < ⟪x, ν⟫
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : ⟪x, ν⟫ < -h
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
          · exact Or.inr ⟨hx, by linarith, by linarith⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint S_pos S_neg := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have h1' : h < ⟪x, ν⟫ := h1.2
      have h2' : ⟪x, ν⟫ < -h := h2.2
      linarith
    have hd2 : Disjoint (S_pos ∪ S_neg) S_mid := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have h2' : |⟪x, ν⟫| ≤ h := h2.2
      rcases h1 with h1 | h1
      · have h1' : h < ⟪x, ν⟫ := h1.2; linarith [le_abs_self ⟪x, ν⟫]
      · have h1' : ⟪x, ν⟫ < -h := h1.2; linarith [neg_abs_le ⟪x, ν⟫]
    rw [hball_eq, hunion, setIntegral_union hd2 hS0_meas
        (hF_int.integrableOn) (hF_int.integrableOn),
      setIntegral_union hd1 hSneg_meas hF_int.integrableOn hF_int.integrableOn]
  have hInt_pos : ∫ x in S_pos, F x ∂volume = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    dsimp only [F]
    rw [hVpos x (Metric.ball_subset_ball hρR hx.1) hx.2, map_zero]
  have hvol_ball_scale :
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) =
        ρ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    volume_real_ball_two_mul hρ
  have hInt_slab : |∫ x in S_mid, F x ∂volume| ≤ (1 / 2) * (divConst n * C⁻¹ * ρ ^ n) := by
    have hvol_S0 : volume.real S_mid ≤
        2 * h * (ρ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) := by
      have hsub : S_mid ⊆ lineSplit ν hν ''
          (Set.Icc (-h) h ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) := by
        intro x ⟨hxB, hxabs⟩
        obtain ⟨Φ, hΦ⟩ := lineSplit_homeomorph ν hν
        refine ⟨Φ.symm x, ?_, by rw [← hΦ, Φ.apply_symm_apply]⟩
        rcases hpair : Φ.symm x with ⟨t, y⟩
        have hxeq : lineSplit ν hν (t, y) = x := by rw [← hΦ, ← hpair, Φ.apply_symm_apply]
        have ht : t = ⟪x, ν⟫ := by rw [← hxeq, inner_lineSplit_eq_fst]
        have hnorm : t ^ 2 + ‖y‖ ^ 2 < (2 * ρ) ^ 2 := by
          rw [← norm_lineSplit_sq ν hν, hxeq]
          rw [Metric.mem_ball, dist_zero_right] at hxB; nlinarith [norm_nonneg x]
        refine ⟨?_, ?_⟩
        · rw [Set.mem_Icc, ht]; exact abs_le.mp hxabs
        · rw [Metric.mem_ball, dist_zero_right]; nlinarith [sq_nonneg t, norm_nonneg y]
      have hmp := measurePreserving_lineSplit ν hν
      have hmeas_prod : MeasurableSet (Set.Icc (-h) h ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) :=
        measurableSet_Icc.prod measurableSet_ball
      have hme : MeasurableEmbedding (lineSplit ν hν) := by
        obtain ⟨Φ, hΦ⟩ := lineSplit_homeomorph ν hν
        rw [← hΦ]; exact Φ.measurableEmbedding
      have hvol_eq : volume (lineSplit ν hν ''
          (Set.Icc (-h) h ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))) =
          ENNReal.ofReal (2 * h) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) := by
        rw [← hmp.map_eq, Measure.map_apply hme.measurable (hme.measurableSet_image.mpr hmeas_prod),
          Set.preimage_image_eq _ hme.injective, Measure.prod_prod, Real.volume_Icc]
        congr 2; ring
      have hle_m : volume S_mid ≤ ENNReal.ofReal (2 * h) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) :=
        (measure_mono hsub).trans_eq hvol_eq
      have hne_top : ENNReal.ofReal (2 * h) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
      have htr := ENNReal.toReal_mono hne_top hle_m
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr.trans_eq (by rw [← hvol_ball_scale]; rfl)
    have hpt_bd : ∀ᵐ x ∂(volume.restrict S_mid),
        ‖F x‖ ≤ radialBumpDerivBound * (4 / ρ) * slabJumpUpperBound n C δ₀ H ρ := by
      have hae_compl : ∀ᵐ x ∂volume, x ∈ Eᶜ := by rw [ae_iff]; simpa using hvolE
      filter_upwards [ae_restrict_mem hS0_meas, ae_restrict_of_ae hae_compl] with x hxS0 hxEc
      dsimp only [F]; rw [hF_fd, Real.norm_eq_abs, abs_mul, abs_mul]
      have hx2 : ‖x‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hxS0.1
      have hV : ‖rieszDiff n μ x z₀‖ ≤ slabJumpUpperBound n C δ₀ H ρ := hV_bd2 x ⟨hxEc, hxS0.1⟩
      have h1 : |deriv radialBump1D (‖x‖ ^ 2 / ρ ^ 2)| ≤ radialBumpDerivBound :=
        abs_deriv_radialBump1D_le _
      have h2 : |⟪x, rieszDiff n μ x z₀⟫| ≤ (2 * ρ) * slabJumpUpperBound n C δ₀ H ρ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hx2.le hV (norm_nonneg _) (by positivity))
      have hrb := radialBumpDerivBound_pos
      have hup := slabJumpUpperBound_nonneg (n := n) hC hδ₀ hH hρ.le
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ρ ^ 2)]
      have h3 : (2 / ρ ^ 2) * ((2 * ρ) * slabJumpUpperBound n C δ₀ H ρ) =
          (4 / ρ) * slabJumpUpperBound n C δ₀ H ρ := by field_simp [hρ.ne']; ring
      have h4 : (2 / ρ ^ 2) * |⟪x, rieszDiff n μ x z₀⟫| ≤
          (4 / ρ) * slabJumpUpperBound n C δ₀ H ρ := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      calc |deriv radialBump1D (‖x‖ ^ 2 / ρ ^ 2)| *
            ((2 / ρ ^ 2) * |⟪x, rieszDiff n μ x z₀⟫|)
          ≤ radialBumpDerivBound * ((4 / ρ) * slabJumpUpperBound n C δ₀ H ρ) :=
            mul_le_mul h1 h4 (by positivity) hrb.le
        _ = radialBumpDerivBound * (4 / ρ) * slabJumpUpperBound n C δ₀ H ρ := by ring
    have hSmid_lt_top : volume S_mid < ⊤ :=
      (measure_mono
        (Set.inter_subset_left (s := Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ))))
        |>.trans_lt measure_ball_lt_top
    have hnorm_le := norm_setIntegral_le_of_norm_le_const_ae hSmid_lt_top hpt_bd
    rw [Real.norm_eq_abs] at hnorm_le
    have hrb := radialBumpDerivBound_pos
    have hup := slabJumpUpperBound_nonneg (n := n) hC hδ₀ hH hρ.le
    have hvr : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
      ENNReal.toReal_nonneg
    have hmul : radialBumpDerivBound * (4 / ρ) * slabJumpUpperBound n C δ₀ H ρ *
        volume.real S_mid ≤
        (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ + 1) *
          (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) + 1) *
          (h / ρ) * ρ ^ n := by
      have h1 : radialBumpDerivBound * (4 / ρ) * slabJumpUpperBound n C δ₀ H ρ *
          volume.real S_mid ≤
          radialBumpDerivBound * (4 / ρ) * slabJumpUpperBound n C δ₀ H ρ *
            (2 * h * (ρ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2))) :=
        mul_le_mul_of_nonneg_left hvol_S0 (by positivity)
      have h1_eq : radialBumpDerivBound * (4 / ρ) * slabJumpUpperBound n C δ₀ H ρ *
          (2 * h * (ρ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2))) =
          (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ) *
            (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) *
            (h / ρ) * ρ ^ n := by
        field_simp [hρ.ne']
      have h2 : (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ) *
          (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) ≤
          (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ + 1) *
            (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) + 1) := by nlinarith
      rw [h1_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (by positivity)) (pow_nonneg hρ.le n))
    have hh_div : h / ρ ≤ divConst n * C⁻¹ /
        (2 * (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ + 1) *
          (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) + 1)) := by
      rw [div_le_iff₀ hρ]
      calc h ≤ slabHalfWidthBound n C δ₀ H ρ := hh_le
        _ ≤ ρ * (divConst n * C⁻¹ /
            (2 * (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ + 1) *
              (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hρ.le
        _ = _ := mul_comm ρ _
    have hden_pos : 0 < 2 * (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ + 1) *
        (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) + 1) := by positivity
    rw [le_div_iff₀ hden_pos] at hh_div
    have hstep : (radialBumpDerivBound * 4 * slabJumpUpperBound n C δ₀ H ρ + 1) *
        (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) + 1) *
        (h / ρ) ≤ (1 / 2) * (divConst n * C⁻¹) := by linarith
    have hstep2 := mul_le_mul_of_nonneg_right hstep (pow_nonneg hρ.le n)
    linarith
  let I_slice : ℝ := ∫ y : EuclideanSpace ℝ (Fin n),
    radialBump1D (((-h) ^ 2 + ‖y‖ ^ 2) / ρ ^ 2) ∂volume
  have hInt_neg : ∫ x in S_neg, F x ∂volume = ⟪v_neg, ν⟫ * I_slice := by
    have hSneg_eq : ∫ x in S_neg, F x ∂volume =
        ∫ x in {x : EuclideanSpace ℝ (Fin (n + 1)) | ⟪x, ν⟫ < -h},
          fderiv ℝ φ x v_neg ∂volume := by
      let H_neg : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | ⟪x, ν⟫ < -h}
      have hmeas_H : MeasurableSet H_neg :=
        measurableSet_lt (continuous_id.inner continuous_const).measurable measurable_const
      rw [← integral_indicator hSneg_meas, ← integral_indicator hmeas_H]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hxH : ⟪x, ν⟫ < -h
      · have hxH_mem : x ∈ H_neg := hxH
        by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ)
        · have hxS : x ∈ S_neg := ⟨hxB, hxH⟩
          simp only [Set.indicator_of_mem hxS, Set.indicator_of_mem hxH_mem, F]
          rw [hVneg x (Metric.ball_subset_ball hρR hxB) hxH]
        · have hxS : x ∉ S_neg := fun hmem ↦ hxB hmem.1
          simp only [Set.indicator_of_notMem hxS, Set.indicator_of_mem hxH_mem]
          symm
          rw [hF_fd, deriv_radialBump1D_of_ge_four (by
            rw [Metric.mem_ball, dist_zero_right, not_lt] at hxB
            rw [le_div_iff₀ (by positivity)]; nlinarith), zero_mul]
      · have hxS : x ∉ S_neg := fun hmem ↦ hxH hmem.2
        have hxH_not : x ∉ H_neg := hxH
        simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxH_not]
    rw [hSneg_eq]
    exact integral_radialTest_fderiv_halfSpace_eq hν hρ (by linarith)
  have hI_nonneg : 0 ≤ I_slice := integral_nonneg fun _ ↦ radialBump1D.nonneg
  have hI_le : I_slice ≤ ρ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) := by
    rw [← hvol_ball_scale]
    have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
        radialBump1D (((-h) ^ 2 + ‖y‖ ^ 2) / ρ ^ 2) ≤
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)).indicator (fun _ ↦ (1 : ℝ)) y :=
      fun y ↦ by
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)
        · rw [Set.indicator_of_mem hy]; exact radialBump1D.le_one
        · rw [Set.indicator_of_notMem hy]
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
          exact (radialBump1D_of_ge_four (by
            rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
            nlinarith [sq_nonneg (-h)])).le
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        radialBump1D (((-h) ^ 2 + ‖y‖ ^ 2) / ρ ^ 2)) volume := by
      refine (radialBump1D.continuous.comp
        ((continuous_const.add (continuous_norm.pow 2)).div_const (ρ ^ 2)))
        |>.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) fun y hy ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      have h2 : 2 * ρ < ‖y‖ := not_le.mp hgt
      have h4 : (4 : ℝ) ≤ ((-h) ^ 2 + ‖y‖ ^ 2) / ρ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (-h)]
      exact hy (radialBump1D_of_ge_four (by
        rwa [abs_of_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]))
    have hint2 : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)).indicator
        (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hle := integral_mono hint1 hint2 hpt
    rwa [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one] at hle
  have hprod_ge : (1 / 2) * (divConst n * C⁻¹ * ρ ^ n) ≤ ⟪-v_neg, ν⟫ * I_slice := by
    rw [hF_split, hInt_pos, zero_add, hInt_neg] at hdiv_le
    rw [inner_neg_left]
    linarith [neg_abs_le (∫ x in S_mid, F x ∂volume), hInt_slab]
  have hhalf_pos : 0 < (1 / 2) * (divConst n * C⁻¹ * ρ ^ n) := by
    have hdc := divConst_pos n; positivity
  have hwnu_pos : 0 < ⟪-v_neg, ν⟫ := by
    by_contra hle; push Not at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hI_nonneg]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  dsimp only [slabJumpLowerBound]
  rw [div_le_iff₀ (by positivity)]
  have h1 : ⟪-v_neg, ν⟫ * I_slice ≤
      ⟪-v_neg, ν⟫ * (ρ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) :=
    mul_le_mul_of_nonneg_left hI_le hwnu_pos.le
  have h2 : (1 / 2) * (divConst n * C⁻¹) * ρ ^ n ≤
      (⟪-v_neg, ν⟫ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) * ρ ^ n := by
    linarith
  have h3 : (1 / 2) * (divConst n * C⁻¹) ≤
      ⟪-v_neg, ν⟫ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    le_of_mul_le_mul_right h2 (pow_pos hρ n)
  linarith

private lemma slab_normal_alignment_and_offset {A R H δ₀ ρ h : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0)
    {ν v_neg : EuclideanSpace ℝ (Fin (n + 1))} {c_neg : ℝ}
    (hν : ‖ν‖ = 1) (hδ₀ : 0 < δ₀) (hρ : 0 < ρ) (hρR : 2 * ρ ≤ R)
    (hh_pos : 0 < h) (hh_half : h ≤ ρ / 2)
    (hz₀_null : μ (Metric.ball (H • ν) δ₀) = 0)
    (hΨ_conv : ConvexOn ℝ Set.univ (rieszPotential n μ (H • ν)))
    (hBpos_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ {y | h < ⟪y, ν⟫} ⊆ Eᶜ)
    (hBneg_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ {y | ⟪y, ν⟫ < -h} ⊆ Eᶜ)
    (hVpos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ {y | h < ⟪y, ν⟫},
      rieszDiff n μ x (H • ν) = 0)
    (hΨpos : ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ {y | h < ⟪y, ν⟫}),
      rieszPotential n μ (H • ν) x = 0)
    (hVneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ {y | ⟪y, ν⟫ < -h},
      rieszDiff n μ x (H • ν) = v_neg)
    (hΨneg : ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ {y | ⟪y, ν⟫ < -h}),
      rieszPotential n μ (H • ν) x = c_neg + ⟪v_neg, x⟫)
    (hwnu_pos : 0 < ⟪-v_neg, ν⟫) :
    ‖‖-v_neg‖⁻¹ • (-v_neg) - ν‖ ≤ 2 * h / (R - h) ∧
      |c_neg / ‖-v_neg‖| ≤ h / (1 - (2 * h / (R - h)) ^ 2 / 2) := by
  set z₀ : EuclideanSpace ℝ (Fin (n + 1)) := H • ν
  set B_pos : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball 0 R ∩ {y | h < ⟪y, ν⟫}
  set B_neg : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball 0 R ∩ {y | ⟪y, ν⟫ < -h}
  set w : EuclideanSpace ℝ (Fin (n + 1)) := -v_neg
  have h4hR : 4 * h ≤ R := by linarith
  have hRh_pos : 0 < R - h := by linarith
  have hw_pos : 0 < ‖w‖ := by
    have hcs : ⟪w, ν⟫ ≤ ‖w‖ * ‖ν‖ := real_inner_le_norm w ν
    rw [hν, mul_one] at hcs; linarith
  have hw_perp : ∀ u : EuclideanSpace ℝ (Fin (n + 1)), ‖u‖ = 1 → ⟪u, ν⟫ = 0 →
      ⟪w, u⟫ ≤ (2 * h / (R - h)) * ⟪w, ν⟫ := fun u hu huν ↦ by
    have hstep : ∀ τ : ℝ, 0 < τ → 4 * τ < R - h →
        (R - h - 2 * τ) * ⟪w, u⟫ ≤ 2 * (h + τ) * ⟪w, ν⟫ := fun τ hτ hτR ↦ by
      set a : ℝ := h + τ
      set L : ℝ := R - h - 2 * τ
      have ha_pos : 0 < a := by dsimp only [a]; linarith
      have hL_pos : 0 < L := by dsimp only [L]; linarith
      set p : EuclideanSpace ℝ (Fin (n + 1)) := a • ν
      set z_neg : EuclideanSpace ℝ (Fin (n + 1)) := (-a) • ν + L • u
      have hp_Bpos : p ∈ B_pos := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]; dsimp only [p, a]
          rw [norm_smul, hν, Real.norm_of_nonneg ha_pos.le]; linarith
        · change h < ⟪p, ν⟫
          dsimp only [p, a]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; linarith
      have hz_Bneg : z_neg ∈ B_neg := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]; dsimp only [z_neg]
          calc ‖(-a) • ν + L • u‖
              ≤ ‖(-a) • ν‖ + ‖L • u‖ := norm_add_le _ _
            _ = a + L := by
                rw [norm_smul, norm_smul, hν, hu, Real.norm_eq_abs, abs_neg,
                  abs_of_nonneg ha_pos.le, Real.norm_of_nonneg hL_pos.le]; ring
            _ < R := by dsimp only [a, L]; linarith
        · change ⟪z_neg, ν⟫ < -h
          dsimp only [z_neg, a]
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hν, huν]; linarith
      obtain ⟨δp, hδp, hp_null⟩ := hμ_supp p (hBpos_sub hp_Bpos)
      obtain ⟨δz, hδz, hz_null⟩ := hμ_supp z_neg (hBneg_sub hz_Bneg)
      have hsup1 := rieszPotential_supporting_hyperplane hn hμ hδ₀ hδz hz₀_null hz_null hΨ_conv p
      have hsup2 := rieszPotential_supporting_hyperplane hn hμ hδ₀ hδp hz₀_null hp_null hΨ_conv
        z_neg
      rw [hVpos p hp_Bpos, inner_zero_left, add_zero] at hsup2
      rw [hVneg z_neg hz_Bneg] at hsup1
      have hdiff : p - z_neg = (2 * a) • ν - L • u := by dsimp only [p, z_neg]; module
      have hle0 : ⟪v_neg, p - z_neg⟫ ≤ 0 := by linarith
      rw [hdiff, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hle0
      have hw_eq : ⟪v_neg, ν⟫ = -⟪w, ν⟫ := by dsimp only [w]; rw [inner_neg_left, neg_neg]
      have hwu_eq : ⟪v_neg, u⟫ = -⟪w, u⟫ := by dsimp only [w]; rw [inner_neg_left, neg_neg]
      rw [hw_eq, hwu_eq] at hle0
      dsimp only [a, L] at hle0
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hRh_pos]
    by_contra hgt
    push Not at hgt
    set Δ : ℝ := ⟪w, u⟫ * (R - h) - 2 * h * ⟪w, ν⟫
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
    have hwu_pos : 0 < ⟪w, u⟫ := by nlinarith
    set τ : ℝ := min ((R - h) / 5) (Δ / (4 * (⟪w, u⟫ + ⟪w, ν⟫)))
    have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
    have hτ_R : 4 * τ < R - h := by
      have h1 : τ ≤ (R - h) / 5 := min_le_left _ _
      linarith
    have hτ_Δ : 2 * τ * (⟪w, u⟫ + ⟪w, ν⟫) ≤ Δ / 2 := by
      have h1 : τ ≤ Δ / (4 * (⟪w, u⟫ + ⟪w, ν⟫)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hbad := hstep τ hτ_pos hτ_R
    dsimp only [Δ] at hτ_Δ
    linarith
  set w_perp : EuclideanSpace ℝ (Fin (n + 1)) := w - ⟪w, ν⟫ • ν
  have hw_perp_norm : ‖w_perp‖ ≤ (2 * h / (R - h)) * ⟪w, ν⟫ := by
    by_cases hwp : w_perp = 0
    · rw [hwp, norm_zero]; positivity
    have hwp_pos : 0 < ‖w_perp‖ := norm_pos_iff.mpr hwp
    set u := ‖w_perp‖⁻¹ • w_perp
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwp_pos.le), inv_mul_cancel₀ hwp_pos.ne']
    have huν : ⟪u, ν⟫ = 0 := by
      dsimp only [u, w_perp]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν]; ring
    have h1 := hw_perp u hu huν
    have hin_eq : ⟪w, u⟫ = ‖w_perp‖ := by
      have hw_dec : w = w_perp + ⟪w, ν⟫ • ν := by dsimp only [w_perp]; abel
      conv_lhs => rw [hw_dec]
      rw [inner_add_left, real_inner_smul_left, real_inner_comm u ν, huν, mul_zero, add_zero]
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hwp_pos.ne']
    rwa [hin_eq] at h1
  set νstar : EuclideanSpace ℝ (Fin (n + 1)) := ‖w‖⁻¹ • w
  have hνstar : ‖νstar‖ = 1 := by
    dsimp only [νstar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have halign : ‖νstar - ν‖ ≤ 2 * h / (R - h) := by
    have hwn_ge : ⟪w, ν⟫ ≤ ‖w‖ := by
      have hcs := real_inner_le_norm w ν; rwa [hν, mul_one] at hcs
    have hpyth : ‖w‖ ^ 2 = ‖w_perp‖ ^ 2 + ⟪w, ν⟫ ^ 2 := by
      have hw_dec : w = w_perp + ⟪w, ν⟫ • ν := by dsimp only [w_perp]; abel
      have horth : ⟪w_perp, ν⟫ = 0 := by
        dsimp only [w_perp]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
      conv_lhs => rw [hw_dec]
      rw [norm_add_sq_real, real_inner_smul_right, horth, norm_smul, hν,
        Real.norm_of_nonneg hwnu_pos.le]
      ring
    have hdiff_sq : ‖νstar - ν‖ ^ 2 = 2 - 2 * (⟪w, ν⟫ / ‖w‖) := by
      rw [norm_sub_sq_real, hνstar, hν]
      have hin : ⟪νstar, ν⟫ = ⟪w, ν⟫ / ‖w‖ := by
        dsimp only [νstar]; rw [real_inner_smul_left, div_eq_inv_mul]
      rw [hin]; ring
    have hid : ‖νstar - ν‖ ^ 2 * (‖w‖ * (‖w‖ + ⟪w, ν⟫)) = 2 * ‖w_perp‖ ^ 2 := by
      have h1 : ‖νstar - ν‖ ^ 2 * (‖w‖ * (‖w‖ + ⟪w, ν⟫)) = 2 * (‖w‖ ^ 2 - ⟪w, ν⟫ ^ 2) := by
        rw [hdiff_sq]; field_simp [hw_pos.ne']; ring
      linarith
    have hden_ge : 2 * ⟪w, ν⟫ ^ 2 ≤ ‖w‖ * (‖w‖ + ⟪w, ν⟫) := by nlinarith
    have hsq_le : ‖νstar - ν‖ ^ 2 * (2 * ⟪w, ν⟫ ^ 2) ≤
        2 * ((2 * h / (R - h)) * ⟪w, ν⟫) ^ 2 := by
      have h1 : ‖νstar - ν‖ ^ 2 * (2 * ⟪w, ν⟫ ^ 2) ≤ 2 * ‖w_perp‖ ^ 2 := by
        rw [← hid]; exact mul_le_mul_of_nonneg_left hden_ge (sq_nonneg _)
      have h2 : ‖w_perp‖ ^ 2 ≤ ((2 * h / (R - h)) * ⟪w, ν⟫) ^ 2 := by
        nlinarith [norm_nonneg w_perp]
      linarith
    have hsq_le' : ‖νstar - ν‖ ^ 2 ≤ (2 * h / (R - h)) ^ 2 := by
      have hpos : 0 < 2 * ⟪w, ν⟫ ^ 2 := by positivity
      have hmul : ‖νstar - ν‖ ^ 2 * (2 * ⟪w, ν⟫ ^ 2) ≤
          (2 * h / (R - h)) ^ 2 * (2 * ⟪w, ν⟫ ^ 2) := by linarith
      exact le_of_mul_le_mul_right hmul hpos
    nlinarith [norm_nonneg (νstar - ν), show (0 : ℝ) ≤ 2 * h / (R - h) by positivity]
  have hoffset : |c_neg / ‖w‖| ≤ h / (1 - (2 * h / (R - h)) ^ 2 / 2) := by
    set α : ℝ := 2 * h / (R - h)
    have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
    have hα_le : α ≤ 2 / 3 := by
      dsimp only [α]; rw [div_le_iff₀ hRh_pos]; linarith
    have hcos_pos : (7 / 9 : ℝ) ≤ 1 - α ^ 2 / 2 := by nlinarith
    have hinner_ge : 1 - α ^ 2 / 2 ≤ ⟪νstar, ν⟫ := by
      have hsq : ‖νstar - ν‖ ^ 2 = 2 - 2 * ⟪νstar, ν⟫ := by
        rw [norm_sub_sq_real, hνstar, hν]; ring
      have hle : ‖νstar - ν‖ ^ 2 ≤ α ^ 2 := by nlinarith [norm_nonneg (νstar - ν)]
      linarith
    set t₀ : ℝ := h / (1 - α ^ 2 / 2)
    have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
    have ht₀_lt : t₀ < R := by
      dsimp only [t₀]; rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hneg_ρν_Bneg : (-(ρ • ν)) ∈ B_neg := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, hν,
          Real.norm_of_nonneg hρ.le]; linarith
      · change ⟪-(ρ • ν), ν⟫ < -h
        rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; linarith
    obtain ⟨δ1, hδ1, h1_null⟩ := hμ_supp (-(ρ • ν)) (hBneg_sub hneg_ρν_Bneg)
    have hLneg_le : ∀ y, c_neg + ⟪v_neg, y⟫ ≤ rieszPotential n μ z₀ y := fun y ↦ by
      have hsup := rieszPotential_supporting_hyperplane hn hμ hδ₀ hδ1 hz₀_null h1_null hΨ_conv y
      rw [hVneg (-(ρ • ν)) hneg_ρν_Bneg, hΨneg (-(ρ • ν)) (subset_closure hneg_ρν_Bneg)] at hsup
      have hadd : c_neg + ⟪v_neg, -(ρ • ν)⟫ + ⟪v_neg, y - -(ρ • ν)⟫ = c_neg + ⟪v_neg, y⟫ := by
        rw [sub_neg_eq_add, inner_add_right, inner_neg_right]; ring
      linarith
    have hLpos_le : ∀ y, (0 : ℝ) ≤ rieszPotential n μ z₀ y := fun y ↦ by
      have hsup := rieszPotential_supporting_hyperplane hn hμ hδ₀ hδ₀ hz₀_null hz₀_null hΨ_conv y
      rw [rieszPotential_self, rieszDiff_self, inner_zero_left, add_zero] at hsup
      exact hsup
    have hbound_t : ∀ t : ℝ, t₀ < t → t < R → |c_neg / ‖w‖| ≤ t := fun t ht_gt ht_lt ↦ by
      have ht_pos : 0 < t := ht₀_pos.trans ht_gt
      have hth : h < t * ⟪νstar, ν⟫ := by
        have h1 : t₀ * (1 - α ^ 2 / 2) = h := div_mul_cancel₀ h (by linarith)
        nlinarith
      have hypos_B : t • νstar ∈ B_pos := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_smul, hνstar,
            Real.norm_of_nonneg ht_pos.le]; linarith
        · change h < ⟪t • νstar, ν⟫
          rw [real_inner_smul_left]; exact hth
      have hyneg_B : (-t) • νstar ∈ B_neg := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_smul, hνstar, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg ht_pos.le]; linarith
        · change ⟪(-t) • νstar, ν⟫ < -h
          rw [real_inner_smul_left]; linarith
      have hup_c : c_neg ≤ t * ‖w‖ := by
        have h1 := hLneg_le (t • νstar)
        rw [hΨpos _ (subset_closure hypos_B)] at h1
        have hin : ⟪v_neg, t • νstar⟫ = -(t * ‖w‖) := by
          dsimp only [νstar]
          rw [real_inner_smul_right, real_inner_smul_right, show v_neg = -w by dsimp only [w]; abel,
            inner_neg_left, real_inner_self_eq_norm_sq]
          field_simp [hw_pos.ne']
        linarith
      have hlo_c : -(t * ‖w‖) ≤ c_neg := by
        have h1 := hLpos_le ((-t) • νstar)
        rw [hΨneg _ (subset_closure hyneg_B)] at h1
        have hin : ⟪v_neg, (-t) • νstar⟫ = t * ‖w‖ := by
          dsimp only [νstar]
          rw [real_inner_smul_right, real_inner_smul_right, show v_neg = -w by dsimp only [w]; abel,
            inner_neg_left, real_inner_self_eq_norm_sq]
          field_simp [hw_pos.ne']
        linarith
      rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos, abs_le]
      exact ⟨hlo_c, hup_c⟩
    by_contra hgt
    push Not at hgt
    set t : ℝ := (t₀ + min R |c_neg / ‖w‖|) / 2
    have hlt_min : t₀ < min R |c_neg / ‖w‖| := lt_min ht₀_lt hgt
    have ht_gt : t₀ < t := by dsimp only [t]; linarith
    have ht_ltR : t < R := by
      dsimp only [t]; linarith [min_le_left R |c_neg / ‖w‖|]
    have ht_ltc : t < |c_neg / ‖w‖| := by
      dsimp only [t]; linarith [min_le_right R |c_neg / ‖w‖|]
    linarith [hbound_t t ht_gt ht_ltR]
  exact ⟨halign, hoffset⟩

/-- **Slab constancy, jump bounds, normal alignment, and hyperplane offset**: if an `(n, C)`-ADR
measure `μ` supported on `E` (with `0 ∈ E`) has `rieszFieldGrad n μ = 0` on `Eᶜ` and lies inside
the slab `|⟪y, ν⟫| ≤ h` on `closedBall 0 R`, where `0 < δ₀`, `0 < ρ`, `2 * ρ ≤ R`, `h + δ₀ ≤ H`,
`H + δ₀ ≤ R`, and `0 < h ≤ slabHalfWidthBound n C δ₀ H ρ`, then with `z₀ = H • ν`,
`rieszDiff n μ · z₀` is `0` on `B_pos = ball 0 R ∩ {y | h < ⟪y, ν⟫}` and constant `v_neg` on
`B_neg = ball 0 R ∩ {y | ⟪y, ν⟫ < -h}`, with `w = -v_neg` satisfying:
- `slabJumpLowerBound n C ≤ ⟪w, ν⟫`,
- `‖w‖ ≤ slabJumpUpperBound n C δ₀ H ρ`,
- `‖‖w‖⁻¹ • w - ν‖ ≤ 2 * h / (R - h)`,
- `|c_neg / ‖w‖| ≤ h / (1 - (2 * h / (R - h)) ^ 2 / 2)`. -/
theorem slab_constancy_and_jump_bounds {C R H δ₀ ρ h : ℝ} (hn : 1 ≤ n) (hC : 0 < C)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hADR : IsADRMeasureWith n C μ E)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (hδ₀ : 0 < δ₀) (hρ : 0 < ρ) (hρR : 2 * ρ ≤ R)
    (hH_lo : h + δ₀ ≤ H) (hH_hi : H + δ₀ ≤ R)
    (hh_pos : 0 < h) (hh_le : h ≤ slabHalfWidthBound n C δ₀ H ρ)
    (hflat : ∀ y ∈ E ∩ Metric.closedBall 0 R, |⟪y, ν⟫| ≤ h) :
    let z₀ : EuclideanSpace ℝ (Fin (n + 1)) := H • ν
    let B_pos : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      Metric.ball 0 R ∩ {y | h < ⟪y, ν⟫}
    let B_neg : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      Metric.ball 0 R ∩ {y | ⟪y, ν⟫ < -h}
    ∃ (v_neg : EuclideanSpace ℝ (Fin (n + 1))) (c_neg : ℝ),
      (∀ x ∈ B_pos, rieszDiff n μ x z₀ = 0) ∧
      (∀ x ∈ closure B_pos, rieszPotential n μ z₀ x = 0) ∧
      (∀ x ∈ B_neg, rieszDiff n μ x z₀ = v_neg) ∧
      (∀ x ∈ closure B_neg, rieszPotential n μ z₀ x = c_neg + ⟪v_neg, x⟫) ∧
      slabJumpLowerBound n C ≤ ⟪-v_neg, ν⟫ ∧
      ‖-v_neg‖ ≤ slabJumpUpperBound n C δ₀ H ρ ∧
      ‖‖-v_neg‖⁻¹ • (-v_neg) - ν‖ ≤ 2 * h / (R - h) ∧
      |c_neg / ‖-v_neg‖| ≤ h / (1 - (2 * h / (R - h)) ^ 2 / 2) := by
  intro z₀ B_pos B_neg
  have hH_nn : 0 ≤ H := by linarith
  have hh_half : h ≤ ρ / 2 := hh_le.trans (slabHalfWidthBound_le hρ.le)
  have hsf : SigmaFinite μ := hADR.sigmaFinite
  have hμ : HasUpperGrowth n ((2 : ℝ) ^ n * C) μ := hADR.hasUpperGrowth
  have hE_closed : IsClosed E := hADR.isClosed
  have hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤ := fun r hr ↦
    (measure_mono (Set.inter_subset_inter_right E
      (Metric.closedBall_subset_ball (by linarith : r < r + 1)))).trans_lt
      ((hADR.hausdorffMeasure_inter_ball_le 0 (by positivity)).trans_lt ENNReal.ofReal_lt_top)
  have hμ_supp : ∀ w ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball w δ) = 0 := fun w hw ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl w hw
    exact ⟨δ, hδ, measure_mono_null hsub hADR.measure_compl⟩
  have hz₀_ball : Metric.ball z₀ δ₀ ⊆ Eᶜ := fun y hy hyE ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    by_cases hyR : ‖y‖ ≤ R
    · have hfl := hflat y ⟨hyE, by simpa [Metric.mem_closedBall, dist_zero_right] using hyR⟩
      have hcs : |⟪y - z₀, ν⟫| ≤ ‖y - z₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
      rw [hν, mul_one, inner_sub_left] at hcs
      have hz0_in : ⟪z₀, ν⟫ = H := by
        dsimp only [z₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
      rw [hz0_in] at hcs
      linarith [neg_abs_le (⟪y, ν⟫ - H), le_abs_self ⟪y, ν⟫]
    · push Not at hyR
      have hz0_n : ‖z₀‖ = H := by
        dsimp only [z₀]; rw [norm_smul, hν, Real.norm_of_nonneg hH_nn]; ring
      have htri : ‖y‖ ≤ ‖y - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - z₀) z₀
      linarith
  have hz₀_null : μ (Metric.ball z₀ δ₀) = 0 := measure_mono_null hz₀_ball hADR.measure_compl
  have hΨ_conv : ConvexOn ℝ Set.univ (rieszPotential n μ z₀) :=
    convexOn_rieszPotential hn hμ hE_closed hE_haus hμ_supp hδ₀ hz₀_null hH_zero
  have hBpos_sub : B_pos ⊆ Eᶜ := fun y ⟨hyB, hygt⟩ hyE ↦ by
    have hfl := hflat y ⟨hyE, Metric.ball_subset_closedBall hyB⟩
    change h < ⟪y, ν⟫ at hygt; linarith [le_abs_self ⟪y, ν⟫]
  have hBneg_sub : B_neg ⊆ Eᶜ := fun y ⟨hyB, hylt⟩ hyE ↦ by
    have hfl := hflat y ⟨hyE, Metric.ball_subset_closedBall hyB⟩
    change ⟪y, ν⟫ < -h at hylt; linarith [neg_abs_le ⟪y, ν⟫]
  have hBpos_open : IsOpen B_pos :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  have hBneg_open : IsOpen B_neg :=
    Metric.isOpen_ball.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  have hBpos_conv : Convex ℝ B_pos := by
    refine (convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).inter ?_
    intro x hx y hy a b ha hb hab
    change h < ⟪a • x + b • y, ν⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    change h < ⟪x, ν⟫ at hx; change h < ⟪y, ν⟫ at hy
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0); nlinarith
  have hBneg_conv : Convex ℝ B_neg := by
    refine (convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).inter ?_
    intro x hx y hy a b ha hb hab
    change ⟪a • x + b • y, ν⟫ < -h
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    change ⟪x, ν⟫ < -h at hx; change ⟪y, ν⟫ < -h at hy
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0); nlinarith
  have hz₀_mem_Bpos : z₀ ∈ B_pos := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      dsimp only [z₀]; rw [norm_smul, hν, Real.norm_of_nonneg hH_nn]; linarith
    · change h < ⟪z₀, ν⟫
      dsimp only [z₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; linarith
  have hneg_ρν_mem_Bneg : (-(ρ • ν)) ∈ B_neg := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, hν,
        Real.norm_of_nonneg hρ.le]; linarith
    · change ⟪-(ρ • ν), ν⟫ < -h
      rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; linarith
  obtain ⟨v_pos, c_pos, hVpos, hΨpos⟩ := rieszPotential_affine_on_component hn hμ hδ₀ hz₀_null
    hBpos_open hBpos_conv.isPreconnected ⟨z₀, hz₀_mem_Bpos⟩
    (fun x hx ↦ hμ_supp x (hBpos_sub hx)) (fun x hx ↦ hH_zero x (hBpos_sub hx))
  obtain ⟨v_neg, c_neg, hVneg, hΨneg⟩ := rieszPotential_affine_on_component hn hμ hδ₀ hz₀_null
    hBneg_open hBneg_conv.isPreconnected ⟨-(ρ • ν), hneg_ρν_mem_Bneg⟩
    (fun x hx ↦ hμ_supp x (hBneg_sub hx)) (fun x hx ↦ hH_zero x (hBneg_sub hx))
  have hvpos_eq : v_pos = 0 := by
    have h1 := hVpos z₀ hz₀_mem_Bpos; rw [rieszDiff_self] at h1; exact h1.symm
  have hcpos_eq : c_pos = 0 := by
    have h1 := hΨpos z₀ (subset_closure hz₀_mem_Bpos)
    rw [rieszPotential_self, hvpos_eq, inner_zero_left, add_zero] at h1; exact h1.symm
  have hVpos' : ∀ x ∈ B_pos, rieszDiff n μ x z₀ = 0 := fun x hx ↦ by rw [hVpos x hx, hvpos_eq]
  have hΨpos' : ∀ x ∈ closure B_pos, rieszPotential n μ z₀ x = 0 := fun x hx ↦ by
    rw [hΨpos x hx, hvpos_eq, hcpos_eq, inner_zero_left, add_zero]
  have hV_bd2 : ∀ x ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * ρ),
      ‖rieszDiff n μ x z₀‖ ≤ slabJumpUpperBound n C δ₀ H ρ := fun x ⟨hxE, hxB⟩ ↦ by
    obtain ⟨δ, hδ, hx_null⟩ := hμ_supp x hxE
    have hxz : ‖x - z₀‖ ≤ H + 2 * ρ := by
      rw [Metric.mem_ball, dist_zero_right] at hxB
      have hz0_n : ‖z₀‖ = H := by
        dsimp only [z₀]; rw [norm_smul, hν, Real.norm_of_nonneg hH_nn]; ring
      calc ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := norm_sub_le x z₀
        _ ≤ H + 2 * ρ := by linarith
    exact norm_rieszDiff_le_of_convexOn_explicit hn hμ hδ₀ hδ hz₀_null hx_null hΨ_conv
      (by linarith) hxz
  have hw_up : ‖-v_neg‖ ≤ slabJumpUpperBound n C δ₀ H ρ := by
    rw [norm_neg, ← hVneg (-(ρ • ν)) hneg_ρν_mem_Bneg]
    refine hV_bd2 (-(ρ • ν)) ⟨hBneg_sub hneg_ρν_mem_Bneg, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, hν, Real.norm_of_nonneg hρ.le]
    linarith
  have hjump_lo : slabJumpLowerBound n C ≤ ⟪-v_neg, ν⟫ :=
    slab_jump_lower_bound hC hADR h0 hν hδ₀ hH_nn hρ hρR hh_pos hh_le hz₀_null
      (fun x hxB hxgt ↦ hVpos' x ⟨hxB, hxgt⟩) (fun x hxB hxlt ↦ hVneg x ⟨hxB, hxlt⟩) hV_bd2
  have hwnu_pos : 0 < ⟪-v_neg, ν⟫ := (slabJumpLowerBound_pos hC).trans_le hjump_lo
  obtain ⟨halign, hoffset⟩ := slab_normal_alignment_and_offset hn hμ hμ_supp hν hδ₀ hρ hρR
    hh_pos hh_half hz₀_null hΨ_conv hBpos_sub hBneg_sub hVpos' hΨpos' hVneg hΨneg hwnu_pos
  exact ⟨v_neg, c_neg, hVpos', hΨpos', hVneg, hΨneg, hjump_lo, hw_up, halign, hoffset⟩

end

end PaperLib.MeasureTheory
