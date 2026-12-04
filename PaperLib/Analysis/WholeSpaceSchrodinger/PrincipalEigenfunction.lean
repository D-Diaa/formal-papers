/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.NLSSoliton
import PaperLib.Analysis.ODE.Sturm
import PaperLib.Analysis.Sobolev.RealLineElliptic
import PaperLib.Analysis.Spectral.BirmanSchwinger.Dichotomy
import PaperLib.Analysis.SturmLiouville.SchrodingerKernel
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-!
# Principal Eigenfunctions and Eigenvalues of One-Dimensional Whole-Line Schrödinger Operators

Existence, strict positivity, exponential tail decay, eigenvalue uniqueness, and variational
Rayleigh characterization for principal eigenpairs `(lam, φ)` of the one-dimensional whole-line
Schrödinger operator `φ ↦ φ'' + q φ` on `ℝ`:

1. **Principal eigenpair predicate & basic properties**: `IsPrincipalEigenpair1D`,
   `isPrincipalEigenpair1D_def`, `isPrincipalEigenpair1D_iff`,
   `IsPrincipalEigenpair1D.continuous`, `IsPrincipalEigenpair1D.bounded`,
   `IsPrincipalEigenpair1D.lt_of_le`, `IsPrincipalEigenpair1D.unique_eigenvalue`,
   `principalEigenvalue1D`, `principalEigenvalue1D_def`, and
   `IsPrincipalEigenpair1D.eq_principalEigenvalue1D`.
2. **Birman–Schwinger minimax & Perron–Frobenius existence**:
   `exists_pos_principalEigenpair1D_of_rayleigh` proves that if `q ∈ C(ℝ, ℝ)` tends to `q_inf` at
   `±∞` and admits a `C²` trial function `ψ ∈ H²(ℝ) \ {0}` with negative shifted Rayleigh energy
   `∫ (ψ'(x)² - (q(x) - q_inf) ψ(x)²) dx < 0`, then `principalEigenvalue1D q > q_inf` is attained
   by a normalized positive principal eigenfunction (`IsPrincipalEigenpair1D`).

## Main declarations

* `WholeSpaceSchrodinger.IsPrincipalEigenpair1D`,
  `WholeSpaceSchrodinger.isPrincipalEigenpair1D_def`,
  `WholeSpaceSchrodinger.isPrincipalEigenpair1D_iff`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.continuous`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.bounded`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.lt_of_le`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.unique_eigenvalue`,
  `WholeSpaceSchrodinger.principalEigenvalue1D`,
  `WholeSpaceSchrodinger.principalEigenvalue1D_def`,
  `WholeSpaceSchrodinger.IsPrincipalEigenpair1D.eq_principalEigenvalue1D`,
  `WholeSpaceSchrodinger.exists_pos_principalEigenpair1D_of_rayleigh`
-/

public section

noncomputable section

open ContinuousLinearMap Filter LinearPMap MeasureTheory ODE RealLineElliptic Set TauCeti
  TopologicalSpace intervalIntegral
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace WholeSpaceSchrodinger

/-! ### Section 1: Principal eigenpair structure and elementary spectral bounds -/

/-- A normalized positive principal eigenpair `(lam, φ)` of the 1D whole-line Schrödinger operator
`φ'' + (q - lam) φ = 0` (`φ'' + q φ = lam φ`): `φ` is strictly positive everywhere on `ℝ`,
Lebesgue integrable with unit integral, vanishes at `±∞`, and solves `φ'' + (q - lam) φ = 0`
classically on `ℝ`. -/
structure IsPrincipalEigenpair1D (q : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- Pointwise strict positivity `0 < φ x` for every `x : ℝ`. -/
  pos : ∀ x : ℝ, 0 < φ x
  /-- Lebesgue integrability of `φ` on `ℝ`. -/
  integrable : Integrable φ volume
  /-- Unit total mass normalization `∫ x : ℝ, φ x = 1`. -/
  integral_eq_one : ∫ x : ℝ, φ x = 1
  /-- Vanishing as `x → +∞`. -/
  tendsto_atTop : Tendsto φ atTop (𝓝 0)
  /-- Vanishing as `x → -∞`. -/
  tendsto_atBot : Tendsto φ atBot (𝓝 0)
  /-- Classical second-order ODE `φ''(x) = -φ(x) * (q(x) - lam)` everywhere on `ℝ`. -/
  ode : ∃ φ' : ℝ → ℝ, ∀ x : ℝ,
    HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x

/-- Definitional characterization of `IsPrincipalEigenpair1D`. -/
theorem isPrincipalEigenpair1D_def (q : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) :
    IsPrincipalEigenpair1D q lam φ ↔
      (∀ x : ℝ, 0 < φ x) ∧
      Integrable φ volume ∧
      (∫ x : ℝ, φ x = 1) ∧
      Tendsto φ atTop (𝓝 0) ∧
      Tendsto φ atBot (𝓝 0) ∧
      ∃ φ' : ℝ → ℝ, ∀ x : ℝ,
        HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x :=
  ⟨fun h ↦ ⟨h.pos, h.integrable, h.integral_eq_one, h.tendsto_atTop, h.tendsto_atBot, h.ode⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Componentwise equivalence for `IsPrincipalEigenpair1D`. -/
theorem isPrincipalEigenpair1D_iff (q : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) :
    IsPrincipalEigenpair1D q lam φ ↔
      (∀ x : ℝ, 0 < φ x) ∧
      Integrable φ volume ∧
      (∫ x : ℝ, φ x = 1) ∧
      Tendsto φ atTop (𝓝 0) ∧
      Tendsto φ atBot (𝓝 0) ∧
      ∃ φ' : ℝ → ℝ, ∀ x : ℝ,
        HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x :=
  isPrincipalEigenpair1D_def q lam φ

/-- Every principal eigenfunction `φ` is continuous on `ℝ`. -/
theorem IsPrincipalEigenpair1D.continuous {q : ℝ → ℝ} {lam : ℝ} {φ : ℝ → ℝ}
    (h : IsPrincipalEigenpair1D q lam φ) : Continuous φ := by
  obtain ⟨φ', hφ'⟩ := h.ode
  exact continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).1.differentiableAt.continuousAt

private lemma exists_abs_le_of_continuous_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let R : ℝ := max (max R₁ (-R₂)) 1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (-R) R))
  refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right M₀ 1), fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · simpa only [Real.norm_eq_abs] using (hM₀ x hx).trans (le_max_left M₀ 1)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · have hb := hR₂ x (by linarith [(le_max_right R₁ (-R₂)).trans (le_max_left _ 1)])
      rw [Real.dist_eq, sub_zero] at hb
      exact hb.le.trans (le_max_right M₀ 1)
    · have hb := hR₁ x (((le_max_left R₁ (-R₂)).trans (le_max_left _ 1)).trans hgt.le)
      rw [Real.dist_eq, sub_zero] at hb
      exact hb.le.trans (le_max_right M₀ 1)

/-- Every principal eigenfunction `φ` is uniformly bounded on `ℝ`. -/
theorem IsPrincipalEigenpair1D.bounded {q : ℝ → ℝ} {lam : ℝ} {φ : ℝ → ℝ}
    (h : IsPrincipalEigenpair1D q lam φ) : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M := by
  obtain ⟨M, _, hM⟩ :=
    exists_abs_le_of_continuous_tendsto_zero h.continuous h.tendsto_atTop h.tendsto_atBot
  exact ⟨M, hM⟩

private lemma deriv_eq_zero_of_monotone_tendsto_zero {f f' : ℝ → ℝ}
    (hf' : ∀ x : ℝ, HasDerivAt f (f' x) x) (hmono : Monotone f')
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0)) (x₀ : ℝ) :
    f' x₀ = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let c : ℝ := -f' x₀
    have hc : 0 < c := neg_pos.mpr hneg
    let x : ℝ := min R₂ (x₀ - (|f x₀| + 2) / c)
    have hx_le_x₀ : x ≤ x₀ := by
      have : 0 < (|f x₀| + 2) / c := div_pos (by positivity) hc
      linarith [min_le_right R₂ (x₀ - (|f x₀| + 2) / c)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := x₀)
      (fun t _ ↦ hf' t) (hmono.intervalIntegrable (a := x) (b := x₀))
    have hle_int := intervalIntegral.integral_mono_on (μ := volume) hx_le_x₀
      (hmono.intervalIntegrable (a := x) (b := x₀))
      (intervalIntegrable_const (a := x) (b := x₀)) fun t ht ↦ hmono ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle_int
    have hmul : |f x₀| + 2 ≤ f' x₀ * (x - x₀) := by
      have hsub := min_le_right R₂ (x₀ - (|f x₀| + 2) / c)
      have h1 : c * ((|f x₀| + 2) / c) ≤ (-f' x₀) * (-(x - x₀)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h1
      linarith
    have hb := hR₂ x (min_le_left _ _)
    rw [Real.dist_eq, sub_zero] at hb
    linarith [neg_abs_le (f x₀), le_abs_self (f x)]
  · obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let x : ℝ := max R₁ (x₀ + (|f x₀| + 2) / f' x₀)
    have hx₀_le_x : x₀ ≤ x := by
      have : 0 < (|f x₀| + 2) / f' x₀ := div_pos (by positivity) hpos
      linarith [le_max_right R₁ (x₀ + (|f x₀| + 2) / f' x₀)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₀) (b := x)
      (fun t _ ↦ hf' t) (hmono.intervalIntegrable (a := x₀) (b := x))
    have hge_int := intervalIntegral.integral_mono_on (μ := volume) hx₀_le_x
      (intervalIntegrable_const (a := x₀) (b := x))
      (hmono.intervalIntegrable (a := x₀) (b := x)) fun t ht ↦ hmono ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hge_int
    have hmul : |f x₀| + 2 ≤ f' x₀ * (x - x₀) := by
      have hsub := le_max_right R₁ (x₀ + (|f x₀| + 2) / f' x₀)
      have h1 : f' x₀ * ((|f x₀| + 2) / f' x₀) ≤ f' x₀ * (x - x₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at h1
    have hb := hR₁ x (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hb
    linarith [neg_abs_le (f x₀), le_abs_self (f x)]

/-- Strict upper bound `lam < q_max` whenever `q x ≤ q_max` everywhere on `ℝ`. -/
theorem IsPrincipalEigenpair1D.lt_of_le {q : ℝ → ℝ} {lam q_max : ℝ} {φ : ℝ → ℝ}
    (h : IsPrincipalEigenpair1D q lam φ) (hle : ∀ x : ℝ, q x ≤ q_max) : lam < q_max := by
  by_contra hge
  push Not at hge
  obtain ⟨φ', hφ'⟩ := h.ode
  have hmono : Monotone φ' := monotone_of_deriv_nonneg (fun x ↦ (hφ' x).2.differentiableAt)
    fun x ↦ by
      rw [(hφ' x).2.deriv]
      have hql : q x - lam ≤ 0 := by linarith [hle x]
      nlinarith [h.pos x]
  have hφ'0 : ∀ x : ℝ, φ' x = 0 :=
    deriv_eq_zero_of_monotone_tendsto_zero (fun x ↦ (hφ' x).1) hmono h.tendsto_atTop h.tendsto_atBot
  have hconst : ∀ x : ℝ, φ x = φ 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hφ' y).1.differentiableAt)
      (fun y ↦ by rw [(hφ' y).1.deriv, hφ'0 y]) x 0
  have h0 : φ 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (h.tendsto_atTop.congr fun x ↦ hconst x)
  linarith [h.pos 0]

private lemma tendsto_deriv_atTop_atBot_of_bdd {q : ℝ → ℝ} {lam : ℝ} {φ φ' : ℝ → ℝ}
    (hq_bdd : ∃ M : ℝ, ∀ x : ℝ, |q x| ≤ M)
    (h : IsPrincipalEigenpair1D q lam φ)
    (hφ' : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x) :
    Tendsto φ' atTop (𝓝 0) ∧ Tendsto φ' atBot (𝓝 0) := by
  obtain ⟨M, hM⟩ := hq_bdd
  let C : ℝ := |M| + |lam| + 1
  have hC : 0 < C := by positivity
  have hderiv2_le : ∀ t : ℝ, ‖deriv φ' t‖ ≤ C * |φ t| := fun t ↦ by
    rw [(hφ' t).2.deriv, Real.norm_eq_abs, abs_mul, abs_neg, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [abs_sub (q t) lam, (hM t).trans (le_abs_self M)]
  have hstep : ∀ x δ : ℝ, 0 ≤ δ → (∀ t ∈ Icc x (x + 1), |φ t| ≤ δ) →
      |φ' x| ≤ (2 + C) * δ := fun x δ hδ hbound ↦ by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : x < x + 1)
      (fun t _ ↦ (hφ' t).1.continuousAt.continuousWithinAt) (fun t _ ↦ (hφ' t).1)
    have hξ_val : φ' ξ = φ (x + 1) - φ x := by
      have : x + 1 - x = 1 := by ring
      rwa [this, div_one] at hξ_eq
    have hdiff_ξ : |φ' ξ - φ' x| ≤ C * δ := by
      have hmvt := (convex_Icc x ξ).norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hφ' t).2.differentiableAt)
        (fun t ht ↦ (hderiv2_le t).trans
          (mul_le_mul_of_nonneg_left (hbound t (Icc_subset_Icc_right hξ_mem.2.le ht)) hC.le))
        ⟨le_rfl, hξ_mem.1.le⟩ ⟨hξ_mem.1.le, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hξ_mem.1.le)] at hmvt
      exact hmvt.trans ((mul_le_mul_of_nonneg_left (by linarith [hξ_mem.2])
        (mul_nonneg hC.le hδ)).trans_eq (mul_one _))
    have h1 : |φ' ξ| ≤ 2 * δ := by
      rw [hξ_val]
      linarith [abs_sub (φ (x + 1)) (φ x),
        hbound (x + 1) ⟨by linarith, le_rfl⟩, hbound x ⟨le_rfl, by linarith⟩]
    have h2 : |φ' x| ≤ |φ' ξ| + |φ' ξ - φ' x| := by
      simpa only [sub_sub_cancel] using abs_sub (φ' ξ) (φ' ξ - φ' x)
    linarith
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · let δ : ℝ := ε / (2 + C + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (h.tendsto_atTop.eventually (Metric.ball_mem_nhds 0 hδ))
    refine eventually_atTop.mpr ⟨R, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hb : ∀ t ∈ Icc x (x + 1), |φ t| ≤ δ := fun t ht ↦ by
      have hrt := hR t (hx.trans ht.1); rw [Real.dist_eq, sub_zero] at hrt; exact hrt.le
    exact (hstep x δ hδ.le hb).trans_lt (by
      have : (2 + C) * δ < (2 + C + 1) * δ := by nlinarith
      rwa [mul_div_cancel₀ _ (by positivity : (2 + C + 1) ≠ 0)] at this)
  · let δ : ℝ := ε / (2 + C + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨R, hR⟩ := eventually_atBot.mp (h.tendsto_atBot.eventually (Metric.ball_mem_nhds 0 hδ))
    refine eventually_atBot.mpr ⟨R - 1, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hb : ∀ t ∈ Icc x (x + 1), |φ t| ≤ δ := fun t ht ↦ by
      have hrt := hR t (by linarith [ht.2]); rw [Real.dist_eq, sub_zero] at hrt; exact hrt.le
    exact (hstep x δ hδ.le hb).trans_lt (by
      have : (2 + C) * δ < (2 + C + 1) * δ := by nlinarith
      rwa [mul_div_cancel₀ _ (by positivity : (2 + C + 1) ≠ 0)] at this)

/-- Uniqueness of the principal eigenvalue for a bounded potential `q`. -/
theorem IsPrincipalEigenpair1D.unique_eigenvalue {q : ℝ → ℝ} {lam₁ lam₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hq_bdd : ∃ M : ℝ, ∀ x : ℝ, |q x| ≤ M)
    (h₁ : IsPrincipalEigenpair1D q lam₁ φ₁) (h₂ : IsPrincipalEigenpair1D q lam₂ φ₂) :
    lam₁ = lam₂ := by
  obtain ⟨φ₁', hφ₁'⟩ := h₁.ode
  obtain ⟨φ₂', hφ₂'⟩ := h₂.ode
  obtain ⟨hφ₁'_top, hφ₁'_bot⟩ := tendsto_deriv_atTop_atBot_of_bdd hq_bdd h₁ hφ₁'
  obtain ⟨hφ₂'_top, hφ₂'_bot⟩ := tendsto_deriv_atTop_atBot_of_bdd hq_bdd h₂ hφ₂'
  let W : ℝ → ℝ := fun x ↦ φ₁' x * φ₂ x - φ₁ x * φ₂' x
  have hW_deriv : ∀ x : ℝ, HasDerivAt W ((lam₁ - lam₂) * (φ₁ x * φ₂ x)) x := fun x ↦ by
    convert ((hφ₁' x).2.mul (hφ₂' x).1).sub ((hφ₁' x).1.mul (hφ₂' x).2) using 1
    ring
  obtain ⟨M₁, hM₁⟩ := h₁.bounded
  have hint_prod : Integrable (fun x : ℝ ↦ φ₁ x * φ₂ x) volume := by
    refine (h₂.integrable.norm.const_mul (max M₁ 0)).mono'
      (h₁.continuous.mul h₂.continuous).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hM₁ x).trans (le_max_left _ _)) (abs_nonneg _)
  have hW_top : Tendsto W atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (hφ₁'_top.mul h₂.tendsto_atTop).sub (h₁.tendsto_atTop.mul hφ₂'_top)
  have hW_bot : Tendsto W atBot (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (hφ₁'_bot.mul h₂.tendsto_atBot).sub (h₁.tendsto_atBot.mul hφ₂'_bot)
  have hint_zero : ∫ x : ℝ, (lam₁ - lam₂) * (φ₁ x * φ₂ x) = 0 := by
    have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hW_deriv
      (hint_prod.const_mul (lam₁ - lam₂)) hW_bot hW_top
    linarith
  rw [MeasureTheory.integral_const_mul, mul_eq_zero] at hint_zero
  rcases hint_zero with hlam | hpos_int
  · exact sub_eq_zero.mp hlam
  · exfalso
    have hpos := MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
      (h₁.continuous.mul h₂.continuous) hint_prod
      (fun x ↦ mul_nonneg (h₁.pos x).le (h₂.pos x).le)
      (mul_ne_zero (h₁.pos 0).ne' (h₂.pos 0).ne')
    change 0 < ∫ x : ℝ, φ₁ x * φ₂ x at hpos
    linarith

/-- The principal eigenvalue of the 1D whole-line Schrödinger operator `φ ↦ φ'' + q φ`, defined as
the supremum of all real numbers `lam` admitting a normalized positive principal eigenfunction. -/
@[expose] noncomputable def principalEigenvalue1D (q : ℝ → ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ φ : ℝ → ℝ, IsPrincipalEigenpair1D q lam φ}

/-- Definitional unfolding of `principalEigenvalue1D`. -/
theorem principalEigenvalue1D_def (q : ℝ → ℝ) :
    principalEigenvalue1D q = sSup {lam : ℝ | ∃ φ : ℝ → ℝ, IsPrincipalEigenpair1D q lam φ} :=
  (rfl)

/-- For a bounded potential `q`, any principal eigenpair `(lam, φ)` satisfies
`lam = principalEigenvalue1D q`. -/
theorem IsPrincipalEigenpair1D.eq_principalEigenvalue1D {q : ℝ → ℝ} {lam : ℝ} {φ : ℝ → ℝ}
    (hq_bdd : ∃ M : ℝ, ∀ x : ℝ, |q x| ≤ M) (h : IsPrincipalEigenpair1D q lam φ) :
    lam = principalEigenvalue1D q := by
  have hset : {mu : ℝ | ∃ ψ : ℝ → ℝ, IsPrincipalEigenpair1D q mu ψ} = {lam} := by
    ext mu
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨ψ, hψ⟩ ↦ hψ.unique_eigenvalue hq_bdd h, fun hmu ↦ ⟨φ, hmu ▸ h⟩⟩
  rw [principalEigenvalue1D_def, hset, csSup_singleton]

/-! ### Section 2: Birman–Schwinger pencil setup and compactness -/

private def bcfOfTendstoAtTopBot {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 c)) (hbot : Tendsto f atBot (𝓝 c)) : ℝ →ᵇ ℝ :=
  have hsub : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x - c| ≤ M :=
    exists_abs_le_of_continuous_tendsto_zero (hf.sub continuous_const)
      (by simpa only [sub_self] using htop.sub_const c)
      (by simpa only [sub_self] using hbot.sub_const c)
  BoundedContinuousFunction.ofNormedAddCommGroup f hf
    (Classical.choose hsub + |c|) fun x ↦ by
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (f x) c, (Classical.choose_spec hsub).2 x]

private lemma isSelfAdjoint_mulLpL2OfBoundedContinuous (a : ℝ →ᵇ ℝ) :
    IsSelfAdjoint (mulLpL2OfBoundedContinuous a) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulLpL2OfBoundedContinuous_ae a f, mulLpL2OfBoundedContinuous_ae a g] with x hf hg
  simp only [RCLike.inner_apply, conj_trivial]
  change (g : ℝ → ℝ) x * (mulLpL2OfBoundedContinuous a f : ℝ → ℝ) x =
    (mulLpL2OfBoundedContinuous a g : ℝ → ℝ) x * (f : ℝ → ℝ) x
  rw [hf, hg]
  ring

private def shiftedFreeOp (a : ℝ →ᵇ ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (mulLpL2OfBoundedContinuous a).toLinearMap +ᵥ realLineNegLaplacianPMap

private lemma isSelfAdjoint_shiftedFreeOp (a : ℝ →ᵇ ℝ) : IsSelfAdjoint (shiftedFreeOp a) :=
  LinearPMap.isSelfAdjoint_perturb_bounded isSelfAdjoint_realLineNegLaplacianPMap
    (isSelfAdjoint_mulLpL2OfBoundedContinuous a)

private lemma shiftedFreeOp_apply_h2ValueL (a : ℝ →ᵇ ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    shiftedFreeOp a ⟨h2ValueL u, h2ValueL_mem_domain_realLineNegLaplacianPMap u⟩ =
      mulLpL2OfBoundedContinuous a (h2ValueL u) + (-h2SecondDerivL u) := by
  change mulLpL2OfBoundedContinuous a (h2ValueL u) +
    realLineNegLaplacianPMap ⟨h2ValueL u, h2ValueL_mem_domain_realLineNegLaplacianPMap u⟩ = _
  rw [realLineNegLaplacianPMap_apply_h2ValueL u]

private lemma shiftedFreeOp_gap {a : ℝ →ᵇ ℝ} {δ : ℝ} (ha : ∀ s : ℝ, δ ≤ a s)
    (x : (shiftedFreeOp a).domain) :
    δ * ‖(x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 ≤
      ⟪(x : Lp ℝ 2 (volume : Measure ℝ)), shiftedFreeOp a x⟫_ℝ := by
  obtain ⟨u, hu⟩ := (mem_domain_realLineNegLaplacianPMap_iff).mp x.2
  have hx_sub : x = ⟨h2ValueL u, h2ValueL_mem_domain_realLineNegLaplacianPMap u⟩ :=
    Subtype.ext hu.symm
  rw [hx_sub, shiftedFreeOp_apply_h2ValueL]
  change δ * ‖h2ValueL u‖ ^ 2 ≤
    ⟪h2ValueL u, mulLpL2OfBoundedContinuous a (h2ValueL u) + (-h2SecondDerivL u)⟫_ℝ
  rw [inner_add_right, inner_neg_right, real_inner_comm (h2SecondDerivL u),
    inner_h2SecondDerivL_self, neg_neg]
  have hmul : δ * ‖h2ValueL u‖ ^ 2 ≤
      ⟪h2ValueL u, mulLpL2OfBoundedContinuous a (h2ValueL u)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
      ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae
      ((((Lp.memLp (h2ValueL u)).integrable_mul (Lp.memLp (h2ValueL u))).const_mul δ).congr
        (Eventually.of_forall fun t ↦ by
          simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial]))
      ((Lp.memLp (mulLpL2OfBoundedContinuous a (h2ValueL u))).integrable_mul
        (Lp.memLp (h2ValueL u))) ?_
    · filter_upwards [mulLpL2OfBoundedContinuous_ae a (h2ValueL u)] with t ht
      simp only [RCLike.inner_apply, conj_trivial, ht]
      nlinarith [ha t, sq_nonneg (h2ValueL u t)]
  linarith [sq_nonneg ‖h2DerivL u‖]

private def shiftedFreeInv (a : ℝ →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h2ValueL.comp (-(schrodingerOpCLE a hc htop hbot ha).symm.toContinuousLinearMap)

private lemma shiftedFreeInv_mem (a : ℝ →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s)
    (y : Lp ℝ 2 (volume : Measure ℝ)) :
    shiftedFreeInv a hc htop hbot ha y ∈ (shiftedFreeOp a).domain :=
  h2ValueL_mem_domain_realLineNegLaplacianPMap _

private lemma shiftedFreeInv_right (a : ℝ →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s)
    (y : Lp ℝ 2 (volume : Measure ℝ)) :
    shiftedFreeOp a ⟨shiftedFreeInv a hc htop hbot ha y, shiftedFreeInv_mem a hc htop hbot ha y⟩ =
      y := by
  let E := schrodingerOpCLE a hc htop hbot ha
  let u : Wkp (volume : Measure ℝ) ⊤ 2 2 := -(E.symm y)
  have hsub : (⟨shiftedFreeInv a hc htop hbot ha y, shiftedFreeInv_mem a hc htop hbot ha y⟩ :
      (shiftedFreeOp a).domain) =
      ⟨h2ValueL u, h2ValueL_mem_domain_realLineNegLaplacianPMap u⟩ := Subtype.ext rfl
  rw [hsub, shiftedFreeOp_apply_h2ValueL]
  have hEu : E u = -y := by simp [u]
  rw [schrodingerOpCLE_apply, schrodingerOpCLM_apply] at hEu
  calc mulLpL2OfBoundedContinuous a (h2ValueL u) + -h2SecondDerivL u
      = -(h2SecondDerivL u - mulLpL2OfBoundedContinuous a (h2ValueL u)) := by abel
    _ = -(-y) := by rw [hEu]
    _ = y := neg_neg y

private lemma shiftedFreeInv_left (a : ℝ →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s)
    (x : (shiftedFreeOp a).domain) :
    shiftedFreeInv a hc htop hbot ha (shiftedFreeOp a x) =
      (x : Lp ℝ 2 (volume : Measure ℝ)) := by
  obtain ⟨u, hu⟩ := (mem_domain_realLineNegLaplacianPMap_iff).mp x.2
  have hx_sub : x = ⟨h2ValueL u, h2ValueL_mem_domain_realLineNegLaplacianPMap u⟩ :=
    Subtype.ext hu.symm
  let E := schrodingerOpCLE a hc htop hbot ha
  have hAx : shiftedFreeOp a x = -(E u) := by
    rw [hx_sub, shiftedFreeOp_apply_h2ValueL, schrodingerOpCLE_apply, schrodingerOpCLM_apply]
    abel
  have hEE : E.symm (-E u) = -u := by
    rw [_root_.map_neg, ContinuousLinearEquiv.symm_apply_apply]
  change h2ValueL (-(E.symm (shiftedFreeOp a x))) = _
  rw [hAx, hEE, neg_neg, hu]

private lemma isCompactOperator_mul_comp_h2ValueL_of_tendsto_zero {s : ℝ → ℝ}
    (hs_cont : Continuous s) (hs_top : Tendsto s atTop (𝓝 0)) (hs_bot : Tendsto s atBot (𝓝 0)) :
    IsCompactOperator
      ((mulLpL2OfBoundedContinuous (bcfOfTendstoAtTopBot hs_cont hs_top hs_bot)).comp h2ValueL)
        := by
  let s_bcf := bcfOfTendstoAtTopBot hs_cont hs_top hs_bot
  change IsCompactOperator ((mulLpL2OfBoundedContinuous s_bcf).comp h2ValueL)
  let cutoff : ℕ → ℝ → ℝ := fun n x ↦ max 0 (min 1 ((n : ℝ) + 1 - |x|))
  have hcutoff_cont (n : ℕ) : Continuous (cutoff n) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hcutoff_Icc (n : ℕ) (x : ℝ) : cutoff n x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcutoff_one (n : ℕ) {x : ℝ} (hx : |x| ≤ (n : ℝ)) : cutoff n x = 1 := by
    dsimp only [cutoff]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 - |x| := by linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hcutoff_supp (n : ℕ) : HasCompactSupport (cutoff n) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [mem_Icc]
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    have habs_gt : (n : ℝ) + 1 < |x| := by
      rcases hnot with h1 | h2
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]
    have hlt0 : (n : ℝ) + 1 - |x| < 0 := sub_neg.mpr habs_gt
    have hmin_le : min (1 : ℝ) ((n : ℝ) + 1 - |x|) ≤ 0 :=
      (min_le_right _ _).trans hlt0.le
    apply hx
    dsimp only [cutoff]
    exact max_eq_left hmin_le
  let T : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := fun n ↦
    mulH2ToL2OfCompactSupport ((hcutoff_cont n).mul hs_cont) (hcutoff_supp n).mul_right
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun n : ℕ ↦
      (T n : Wkp (volume : Measure ℝ) ⊤ 2 2 →SL[RingHom.id ℝ] Lp ℝ 2 (volume : Measure ℝ)))
    ?_ (Eventually.of_forall fun n ↦ isCompactOperator_mulH2ToL2OfCompactSupport _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hs_top.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hs_bot.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max R₁ (-R₂)) 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hn_ge : max (max R₁ (-R₂)) 1 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have htail (x : ℝ) : |(1 - cutoff n x) * s x| ≤ ε / 2 := by
    have hχ_Icc : cutoff n x ∈ Icc (0 : ℝ) 1 := hcutoff_Icc n x
    by_cases hx : (n : ℝ) ≤ |x|
    · have h1χ : |1 - cutoff n x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hχ_Icc.2)]; linarith [hχ_Icc.1]
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _)).trans ?_
      rw [one_mul]
      rcases le_abs.mp hx with hpos | hneg
      · have h1 := hR₁ x (((le_max_left R₁ (-R₂)).trans (le_max_left _ 1)).trans (hn_ge.trans hpos))
        rw [Real.dist_eq, sub_zero] at h1; exact h1.le
      · have h2 := hR₂ x (by
          linarith [(le_max_right R₁ (-R₂)).trans (le_max_left (max R₁ (-R₂)) 1)])
        rw [Real.dist_eq, sub_zero] at h2; exact h2.le
    · have hχ1 : cutoff n x = 1 := hcutoff_one n (not_le.mp hx).le
      simp [hχ1, (half_pos hε).le]
  let rem_bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ (1 - cutoff n x) * s x)
    ((continuous_const.sub (hcutoff_cont n)).mul hs_cont)
    (ε / 2) fun x ↦ by rw [Real.norm_eq_abs]; exact htail x
  have hdiff : T n - (mulLpL2OfBoundedContinuous s_bcf).comp h2ValueL =
      -((mulLpL2OfBoundedContinuous rem_bcf).comp h2ValueL) := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (T n u) (mulLpL2OfBoundedContinuous s_bcf (h2ValueL u)),
      mulH2ToL2OfCompactSupport_ae ((hcutoff_cont n).mul hs_cont)
        (hcutoff_supp n).mul_right u,
      mulLpL2OfBoundedContinuous_ae s_bcf (h2ValueL u),
      Lp.coeFn_neg (mulLpL2OfBoundedContinuous rem_bcf (h2ValueL u)),
      mulLpL2OfBoundedContinuous_ae rem_bcf (h2ValueL u)] with x hsub hT hs_ae hneg hrem
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.neg_apply]
    rw [hsub, Pi.sub_apply, hT, hs_ae, hneg, Pi.neg_apply, hrem]
    change cutoff n x * s x * h2ValueL u x - s x * h2ValueL u x =
      -((1 - cutoff n x) * s x * h2ValueL u x)
    ring
  change ‖T n - (mulLpL2OfBoundedContinuous s_bcf).comp h2ValueL‖ < ε
  rw [hdiff, norm_neg]
  have h2le : ‖(h2ValueL : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun u ↦ by simpa only [one_mul] using norm_h2ValueL_le u
  have hrem_norm : ‖rem_bcf‖ ≤ ε / 2 :=
    (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x ↦ htail x
  exact ((opNorm_comp_le _ _).trans
    (mul_le_mul ((norm_mulLpL2OfBoundedContinuous_le _).trans hrem_norm) h2le
      (norm_nonneg _) (half_pos hε).le)).trans_lt (by linarith)

/-! ### Section 3: Perron–Frobenius positivity, regularity, and Rayleigh existence -/

private lemma hasDerivAt_const_mul_exp_neg {A κ : ℝ} (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ A * Real.exp (-κ * r)) (A * (-κ * Real.exp (-κ * s))) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ -κ * r) (-κ) s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-κ)
  have h2 := ((Real.hasDerivAt_exp (-κ * s)).comp s h1).const_mul A
  simpa only [Function.comp_def, mul_comm (Real.exp _)] using h2

private lemma hasDerivAt_const_mul_neg_mul_exp_neg {A κ : ℝ} (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ A * (-κ * Real.exp (-κ * r))) (A * (κ ^ 2 * Real.exp (-κ * s))) s := by
  have h1 := (hasDerivAt_const_mul_exp_neg (A := A) (κ := κ) s).const_mul (-κ)
  convert h1 using 1
  · ext r; ring
  · ring

private lemma nonneg_h2ContCLM_of_schrodingerOpCLE_eq_neg {a : ℝ →ᵇ ℝ} {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s)
    {f : Lp ℝ 2 (volume : Measure ℝ)} {f_cont : ℝ → ℝ}
    (hf_cont : Continuous f_cont) (hf_ae : (f : ℝ → ℝ) =ᵐ[volume] f_cont)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f_cont x) (x : ℝ) :
    0 ≤ h2ContCLM (-(schrodingerOpCLE a hc htop hbot ha).symm f) x := by
  let u : Wkp (volume : Measure ℝ) ⊤ 2 2 := -(schrodingerOpCLE a hc htop hbot ha).symm f
  have hEu : schrodingerOpCLE a hc htop hbot ha u = -f := by simp [u]
  rw [schrodingerOpCLE_apply, schrodingerOpCLM_apply] at hEu
  have h2eq : h2SecondDerivL u = mulLpL2OfBoundedContinuous a (h2ValueL u) - f := by
    calc h2SecondDerivL u
        = (h2SecondDerivL u - mulLpL2OfBoundedContinuous a (h2ValueL u)) +
            mulLpL2OfBoundedContinuous a (h2ValueL u) := by abel
      _ = -f + mulLpL2OfBoundedContinuous a (h2ValueL u) := by rw [hEu]
      _ = mulLpL2OfBoundedContinuous a (h2ValueL u) - f := by abel
  have h2_ae : (h2SecondDerivL u : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ a t * h2ContCLM u t - f_cont t := by
    filter_upwards [h2ContCLM_ae_eq u, mulLpL2OfBoundedContinuous_ae a (h2ValueL u),
      Lp.coeFn_sub (mulLpL2OfBoundedContinuous a (h2ValueL u)) f, hf_ae] with t hct hmul hsub_ae hfa
    rw [h2eq, hsub_ae, Pi.sub_apply, hmul, hfa, hct]
  have hrhs_cont : Continuous (fun t ↦ a t * h2ContCLM u t - f_cont t) :=
    (a.continuous.mul (h2ContCLM u).continuous).sub hf_cont
  have hc2 : ContDiff ℝ 2 (h2ContCLM u) := contDiff_two_h2ContCLM_of_ae_eq u hrhs_cont h2_ae
  have hode : ∀ t : ℝ, deriv (deriv (h2ContCLM u)) t = a t * h2ContCLM u t - f_cont t := by
    intro t
    have h2 := iteratedDeriv_two_h2ContCLM_of_ae_eq u hrhs_cont h2_ae
    have h2' : deriv (deriv (h2ContCLM u)) t = iteratedDeriv 2 (h2ContCLM u) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2', h2]
  let v : ℝ → ℝ := fun t ↦ -h2ContCLM u t
  have hv_c2 : ContDiff ℝ 2 v := hc2.neg
  have hv_top : Tendsto v atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_h2ContCLM_atTop u).neg
  have hv_bot : Tendsto v atBot (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_h2ContCLM_atBot u).neg
  have hv_ineq : ∀ t : ℝ, a t * v t ≤ deriv (deriv v) t := fun t ↦ by
    have hd1 : deriv v = fun s ↦ -deriv (h2ContCLM u) s := funext fun s ↦ by
      change deriv (fun r ↦ -h2ContCLM u r) s = _; simp
    have hd2 : deriv (deriv v) t = -deriv (deriv (h2ContCLM u)) t := by
      rw [hd1]; change deriv (fun r ↦ -deriv (h2ContCLM u) r) t = _; simp
    rw [hd2, hode t]
    dsimp only [v]
    linarith [hf_nonneg t]
  have hv_nonpos : v x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      (hv_top.eventually (Metric.ball_mem_nhds 0 (half_pos hpos)))
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp
      (hv_bot.eventually (Metric.ball_mem_nhds 0 (half_pos hpos)))
    let R : ℝ := max (max (max R₁ (-R₂)) (|x| + 1)) 1
    have hx_mem : x ∈ Icc (-R) R := abs_le.mp (by
      have := (le_max_right (max R₁ (-R₂)) (|x| + 1)).trans (le_max_left _ 1)
      linarith)
    let w : ℝ → ℝ := fun t ↦ v t - v x / 2
    have hw_bound := ODE.nonpos_of_second_deriv_ge_mul_on_Icc (a := -R) (b := R) (w := w) (c := a)
      (by linarith [show (1 : ℝ) ≤ R from le_max_right _ _])
      (hv_c2.sub contDiff_const).contDiffOn (fun t _ ↦ ha t)
      (fun t _ ↦ by
        have hd1 : deriv w = deriv v := by ext s; dsimp [w]; simp
        have hd2 : deriv (deriv w) t = deriv (deriv v) t := by rw [hd1]
        rw [hd2]
        have hpos_term : 0 ≤ a t * (v x / 2) := mul_nonneg (ha t).le (by linarith)
        dsimp only [w]
        linarith [hv_ineq t])
      (by
        have hR_bot : -R ≤ R₂ := by
          have := (le_max_right R₁ (-R₂)).trans ((le_max_left _ (|x| + 1)).trans (le_max_left _ 1))
          linarith
        have hb := hR₂ (-R) hR_bot
        rw [Real.dist_eq, sub_zero] at hb
        dsimp only [w]; linarith [le_abs_self (v (-R))])
      (by
        have hR_top : R₁ ≤ R :=
          (le_max_left R₁ (-R₂)).trans ((le_max_left _ (|x| + 1)).trans (le_max_left _ 1))
        have hb := hR₁ R hR_top
        rw [Real.dist_eq, sub_zero] at hb
        dsimp only [w]; linarith [le_abs_self (v R)])
      x hx_mem
    dsimp only [w] at hw_bound
    linarith
  dsimp only [v] at hv_nonpos
  linarith

private lemma abs_fixed_point_of_birmanSchwingerOp_contraction
    {Vmη_bcf sp_bcf : ℝ →ᵇ ℝ} {η : ℝ} (hη : 0 < η)
    (htop : Tendsto Vmη_bcf atTop (𝓝 η)) (hbot : Tendsto Vmη_bcf atBot (𝓝 η))
    (hpos : ∀ s, 0 < Vmη_bcf s) (hsp_nonneg : ∀ s, 0 ≤ sp_bcf s)
    {g₀ : Lp ℝ 2 (volume : Measure ℝ)} {γ₀ : ℝ → ℝ}
    (hγ₀_cont : Continuous γ₀) (hg₀_ae : (g₀ : ℝ → ℝ) =ᵐ[volume] γ₀)
    (hQ_norm : ‖birmanSchwingerOp (shiftedFreeInv Vmη_bcf hη htop hbot hpos)
      (mulLpL2OfBoundedContinuous sp_bcf)‖ ≤ 1)
    (hQ_fix : birmanSchwingerOp (shiftedFreeInv Vmη_bcf hη htop hbot hpos)
      (mulLpL2OfBoundedContinuous sp_bcf) g₀ = g₀) :
    ∃ abs_g₀ : Lp ℝ 2 (volume : Measure ℝ),
      (abs_g₀ : ℝ → ℝ) =ᵐ[volume] (fun x ↦ |γ₀ x|) ∧
      ‖abs_g₀‖ = ‖g₀‖ ∧
      birmanSchwingerOp (shiftedFreeInv Vmη_bcf hη htop hbot hpos)
        (mulLpL2OfBoundedContinuous sp_bcf) abs_g₀ = abs_g₀ := by
  let Q := birmanSchwingerOp (shiftedFreeInv Vmη_bcf hη htop hbot hpos)
    (mulLpL2OfBoundedContinuous sp_bcf)
  let S := mulLpL2OfBoundedContinuous sp_bcf
  have habs_mem : MemLp (fun x ↦ |γ₀ x|) 2 volume :=
    ((Lp.memLp g₀).ae_eq hg₀_ae).norm
  let abs_g₀ : Lp ℝ 2 (volume : Measure ℝ) := habs_mem.toLp (fun x ↦ |γ₀ x|)
  have habs_ae : (abs_g₀ : ℝ → ℝ) =ᵐ[volume] fun x ↦ |γ₀ x| := habs_mem.coeFn_toLp
  have hnorm_eq : ‖abs_g₀‖ = ‖g₀‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [habs_ae, hg₀_ae] with x ha hg
    simp only [RCLike.inner_apply, conj_trivial]
    change (abs_g₀ : ℝ → ℝ) x * (abs_g₀ : ℝ → ℝ) x = (g₀ : ℝ → ℝ) x * (g₀ : ℝ → ℝ) x
    rw [ha, hg, ← sq, ← sq, sq_abs]
  have hQ_pos_of_cont {f : Lp ℝ 2 (volume : Measure ℝ)} {fc : ℝ → ℝ}
      (hfc_cont : Continuous fc) (hf_ae : (f : ℝ → ℝ) =ᵐ[volume] fc)
      (hfc_nn : ∀ x, 0 ≤ fc x) : 0 ≤ᵐ[volume] Q f := by
    have hSf_ae : (S f : ℝ → ℝ) =ᵐ[volume] fun x ↦ sp_bcf x * fc x := by
      filter_upwards [mulLpL2OfBoundedContinuous_ae sp_bcf f, hf_ae] with x h1 h2
      rw [h1, h2]
    have hAinv_nn : ∀ x : ℝ, 0 ≤ h2ContCLM
        (-(schrodingerOpCLE Vmη_bcf hη htop hbot hpos).symm (S f)) x := fun x ↦
      nonneg_h2ContCLM_of_schrodingerOpCLE_eq_neg hη htop hbot hpos
        (sp_bcf.continuous.mul hfc_cont) hSf_ae
        (fun t ↦ mul_nonneg (hsp_nonneg t) (hfc_nn t)) x
    filter_upwards [mulLpL2OfBoundedContinuous_ae sp_bcf
        (shiftedFreeInv Vmη_bcf hη htop hbot hpos (S f)),
      h2ContCLM_ae_eq (-(schrodingerOpCLE Vmη_bcf hη htop hbot hpos).symm (S f))] with x h1 h2
    change 0 ≤ (S (shiftedFreeInv Vmη_bcf hη htop hbot hpos (S f)) : ℝ → ℝ) x
    rw [h1]
    have h3 : (shiftedFreeInv Vmη_bcf hη htop hbot hpos (S f) : ℝ → ℝ) x =
        h2ContCLM (-(schrodingerOpCLE Vmη_bcf hη htop hbot hpos).symm (S f)) x := h2.symm
    rw [h3]
    exact mul_nonneg (hsp_nonneg x) (hAinv_nn x)
  have hpos_sub : 0 ≤ᵐ[volume] Q (abs_g₀ - g₀) :=
    hQ_pos_of_cont (hγ₀_cont.abs.sub hγ₀_cont)
      (by filter_upwards [Lp.coeFn_sub abs_g₀ g₀, habs_ae, hg₀_ae] with x h1 h2 h3
          rw [h1]; change (abs_g₀ : ℝ → ℝ) x - (g₀ : ℝ → ℝ) x = |γ₀ x| - γ₀ x; rw [h2, h3])
      (fun x ↦ sub_nonneg.mpr (le_abs_self (γ₀ x)))
  have hpos_add : 0 ≤ᵐ[volume] Q (abs_g₀ + g₀) :=
    hQ_pos_of_cont (hγ₀_cont.abs.add hγ₀_cont)
      (by filter_upwards [Lp.coeFn_add abs_g₀ g₀, habs_ae, hg₀_ae] with x h1 h2 h3
          rw [h1]; change (abs_g₀ : ℝ → ℝ) x + (g₀ : ℝ → ℝ) x = |γ₀ x| + γ₀ x; rw [h2, h3])
      (fun x ↦ by change 0 ≤ |γ₀ x| + γ₀ x; linarith [neg_abs_le (γ₀ x)])
  have habs_le_Q : ∀ᵐ x ∂volume, |γ₀ x| ≤ (Q abs_g₀ : ℝ → ℝ) x := by
    have hQsub : Q (abs_g₀ - g₀) = Q abs_g₀ - g₀ := by rw [_root_.map_sub, hQ_fix]
    have hQadd : Q (abs_g₀ + g₀) = Q abs_g₀ + g₀ := by rw [_root_.map_add, hQ_fix]
    rw [hQsub] at hpos_sub
    rw [hQadd] at hpos_add
    filter_upwards [hpos_sub, hpos_add, Lp.coeFn_sub (Q abs_g₀) g₀,
      Lp.coeFn_add (Q abs_g₀) g₀, hg₀_ae] with x hs ha hsub_ae hadd_ae hg
    have hs0 : (0 : ℝ) ≤ (Q abs_g₀ - g₀ : Lp ℝ 2 (volume : Measure ℝ)) x := hs
    have ha0 : (0 : ℝ) ≤ (Q abs_g₀ + g₀ : Lp ℝ 2 (volume : Measure ℝ)) x := ha
    rw [hsub_ae, Pi.sub_apply, hg] at hs0
    rw [hadd_ae, Pi.add_apply, hg] at ha0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinner_ge : ‖abs_g₀‖ ^ 2 ≤ ⟪abs_g₀, Q abs_g₀⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_mono_of_nonneg (μ := volume) ?_ ?_ ?_
    · exact Eventually.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _
    · exact (Lp.memLp (Q abs_g₀)).integrable_mul (Lp.memLp abs_g₀)
    · filter_upwards [habs_ae, habs_le_Q] with x ha hle
      simp only [RCLike.inner_apply, conj_trivial, ha]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hinner_le : ⟪abs_g₀, Q abs_g₀⟫_ℝ ≤ ‖abs_g₀‖ ^ 2 := by
    calc ⟪abs_g₀, Q abs_g₀⟫_ℝ
        ≤ ‖abs_g₀‖ * ‖Q abs_g₀‖ := real_inner_le_norm _ _
      _ ≤ ‖abs_g₀‖ * (‖Q‖ * ‖abs_g₀‖) :=
          mul_le_mul_of_nonneg_left (le_opNorm Q abs_g₀) (norm_nonneg _)
      _ ≤ ‖abs_g₀‖ * (1 * ‖abs_g₀‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖abs_g₀‖ ^ 2 := by ring
  have hQ_norm_le : ‖Q abs_g₀‖ ≤ ‖abs_g₀‖ :=
    (le_opNorm Q abs_g₀).trans ((mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)).trans_eq
      (one_mul _))
  have hQ_sq : ‖Q abs_g₀‖ ^ 2 ≤ ‖abs_g₀‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)]; exact hQ_norm_le)
  have hdiff_sq : ‖Q abs_g₀ - abs_g₀‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm abs_g₀ (Q abs_g₀), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    linarith [hinner_ge, hinner_le, hQ_sq]
  have hQ_abs_fix : Q abs_g₀ = abs_g₀ :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hdiff_sq (sq_nonneg _))))
  exact ⟨abs_g₀, habs_ae, hnorm_eq, hQ_abs_fix⟩

private lemma integrable_of_pos_eigenfunction_tendsto_zero {q : ℝ → ℝ} {q_inf lam : ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    {φ φ' : ℝ → ℝ} (hφ_pos : ∀ x : ℝ, 0 < φ x)
    (hφ_top : Tendsto φ atTop (𝓝 0)) (hφ_bot : Tendsto φ atBot (𝓝 0))
    (hφ_ode : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-φ x * (q x - lam)) x) :
    Integrable φ volume := by
  let η : ℝ := lam - q_inf
  have hη : 0 < η := sub_pos.mpr hlam
  obtain ⟨R₁, hR₁⟩ :=
    eventually_atTop.mp (hq_top.eventually (Metric.ball_mem_nhds q_inf (half_pos hη)))
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atBot.mp (hq_bot.eventually (Metric.ball_mem_nhds q_inf (half_pos hη)))
  let R : ℝ := max (max R₁ (-R₂)) 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ 1)
  have hq_tail : ∀ x : ℝ, R ≤ |x| → η / 2 ≤ -(q x - lam) := fun x hx ↦ by
    rcases le_abs.mp hx with hpos | hneg
    · have hb := hR₁ x (((le_max_left R₁ (-R₂)).trans (le_max_left _ 1)).trans hpos)
      rw [Real.dist_eq] at hb; dsimp only [η]; linarith [le_abs_self (q x - q_inf)]
    · have hb := hR₂ x (by linarith [(le_max_right R₁ (-R₂)).trans (le_max_left (max R₁ (-R₂)) 1)])
      rw [Real.dist_eq] at hb; dsimp only [η]; linarith [le_abs_self (q x - q_inf)]
  let κ : ℝ := Real.sqrt (η / 2)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (half_pos hη)
  have hκ_sq : κ ^ 2 = η / 2 := Real.sq_sqrt (half_pos hη).le
  have hφ_c2 : ContDiff ℝ 2 φ := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hφ_ode x).1.differentiableAt, by simp, ?_⟩
    have hd1 : deriv φ = φ' := funext fun x ↦ (hφ_ode x).1.deriv
    rw [hd1, contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hφ_ode x).2.differentiableAt, ?_⟩
    have hd2 : deriv φ' = fun x ↦ -φ x * (q x - lam) := funext fun x ↦ (hφ_ode x).2.deriv
    rw [hd2]
    exact (continuous_iff_continuousAt.mpr fun x ↦
      (hφ_ode x).1.differentiableAt.continuousAt).neg.mul (hq_cont.sub continuous_const)
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-κ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  have hright_bound : ∀ t ∈ Ici (0 : ℝ), φ (R + t) ≤ φ R * Real.exp (-κ * t) := by
    let w : ℝ → ℝ := fun t ↦ φ (R + t) - φ R * Real.exp (-κ * t)
    have hw_c2 : ContDiff ℝ 2 w :=
      (hφ_c2.comp (contDiff_const.add contDiff_id)).sub
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    have hw_ineq : ∀ t ∈ Ioi (0 : ℝ), (η / 2) * w t ≤ deriv (deriv w) t := fun t ht ↦ by
      have hd1 : deriv w = fun s ↦ φ' (R + s) - φ R * (-κ * Real.exp (-κ * s)) := funext fun s ↦ by
        have h1 : HasDerivAt (fun r ↦ φ (R + r)) (φ' (R + s)) s := by
          simpa only [Function.comp_def, zero_add, mul_one] using
            (hφ_ode (R + s)).1.comp s ((hasDerivAt_id s).const_add R)
        exact (h1.sub (hasDerivAt_const_mul_exp_neg s)).deriv
      have hd2 : deriv (deriv w) t =
          -φ (R + t) * (q (R + t) - lam) - φ R * (κ ^ 2 * Real.exp (-κ * t)) := by
        rw [hd1]
        have h1 : HasDerivAt (fun s ↦ φ' (R + s)) (-φ (R + t) * (q (R + t) - lam)) t := by
          simpa only [Function.comp_def, zero_add, mul_one] using
            (hφ_ode (R + t)).2.comp t ((hasDerivAt_id t).const_add R)
        exact (h1.sub (hasDerivAt_const_mul_neg_mul_exp_neg t)).deriv
      rw [hd2, hκ_sq]
      have hq_ge : η / 2 ≤ -(q (R + t) - lam) :=
        hq_tail (R + t) ((le_abs_self (R + t)).trans' (by linarith [ht.out]))
      dsimp only [w]
      nlinarith [hφ_pos (R + t), sq_nonneg (Real.exp (-κ * t))]
    have hw_top : ∀ ε > 0, ∀ᶠ t in atTop, w t ≤ ε := fun ε hε ↦ by
      have h1 : Tendsto (fun t : ℝ ↦ φ (R + t)) atTop (𝓝 0) :=
        hφ_top.comp (tendsto_atTop_add_const_left atTop R tendsto_id)
      have h2 : Tendsto (fun t : ℝ ↦ φ R * Real.exp (-κ * t)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hexp_lim
      have hlim : Tendsto w atTop (𝓝 0) := by simpa only [sub_zero] using h1.sub h2
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hε)] with t ht
      rw [Real.dist_eq, sub_zero] at ht; exact (le_abs_self (w t)).trans ht.le
    have hle := ODE.nonpos_of_second_deriv_ge_mul_on_Ici hw_c2.contDiffOn
      (fun _ _ ↦ half_pos hη) hw_ineq (by dsimp [w]; simp) hw_top
    intro t ht; have := hle t ht; dsimp only [w] at this; linarith
  have hleft_bound : ∀ t ∈ Ici (0 : ℝ), φ (-R - t) ≤ φ (-R) * Real.exp (-κ * t) := by
    let w : ℝ → ℝ := fun t ↦ φ (-R - t) - φ (-R) * Real.exp (-κ * t)
    have hw_c2 : ContDiff ℝ 2 w :=
      (hφ_c2.comp (contDiff_const.sub contDiff_id)).sub
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    have hw_ineq : ∀ t ∈ Ioi (0 : ℝ), (η / 2) * w t ≤ deriv (deriv w) t := fun t ht ↦ by
      have hd1 : deriv w = fun s ↦ -φ' (-R - s) - φ (-R) * (-κ * Real.exp (-κ * s)) :=
        funext fun s ↦ by
          have h1 : HasDerivAt (fun r ↦ φ (-R - r)) (-φ' (-R - s)) s := by
            have h1a := (hφ_ode (-R - s)).1.comp s ((hasDerivAt_id s).const_sub (-R))
            simpa only [Function.comp_def, mul_neg_one] using h1a
          exact (h1.sub (hasDerivAt_const_mul_exp_neg s)).deriv
      have hd2 : deriv (deriv w) t =
          -φ (-R - t) * (q (-R - t) - lam) - φ (-R) * (κ ^ 2 * Real.exp (-κ * t)) := by
        rw [hd1]
        have h1 : HasDerivAt (fun s ↦ -φ' (-R - s)) (-φ (-R - t) * (q (-R - t) - lam)) t := by
          have h1a := ((hφ_ode (-R - t)).2.comp t ((hasDerivAt_id t).const_sub (-R))).neg
          convert h1a using 1
          · ext s; simp
          · ring
        exact (h1.sub (hasDerivAt_const_mul_neg_mul_exp_neg t)).deriv
      rw [hd2, hκ_sq]
      have hRt : R ≤ |-R - t| := by
        rw [abs_of_nonpos (by linarith [ht.out])]; linarith [ht.out]
      have hq_ge : η / 2 ≤ -(q (-R - t) - lam) := hq_tail (-R - t) hRt
      dsimp only [w]
      nlinarith [hφ_pos (-R - t), sq_nonneg (Real.exp (-κ * t))]
    have hw_top : ∀ ε > 0, ∀ᶠ t in atTop, w t ≤ ε := fun ε hε ↦ by
      have hsub_bot : Tendsto (fun t : ℝ ↦ -R - t) atTop atBot := by
        simpa only [sub_eq_add_neg] using
          tendsto_atBot_add_const_left atTop (-R) tendsto_neg_atTop_atBot
      have h1 : Tendsto (fun t : ℝ ↦ φ (-R - t)) atTop (𝓝 0) := hφ_bot.comp hsub_bot
      have h2 : Tendsto (fun t : ℝ ↦ φ (-R) * Real.exp (-κ * t)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hexp_lim
      have hlim : Tendsto w atTop (𝓝 0) := by simpa only [sub_zero] using h1.sub h2
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hε)] with t ht
      rw [Real.dist_eq, sub_zero] at ht; exact (le_abs_self (w t)).trans ht.le
    have hle := ODE.nonpos_of_second_deriv_ge_mul_on_Ici hw_c2.contDiffOn
      (fun _ _ ↦ half_pos hη) hw_ineq (by dsimp [w]; simp) hw_top
    intro t ht; have := hle t ht; dsimp only [w] at this; linarith
  obtain ⟨M_mid, hM_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hφ_c2.continuous).continuousOn (s := Icc (-R) R))
  let C : ℝ := max (max (φ R) (φ (-R))) (max M_mid 0) * Real.exp (κ * R)
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-κ * |x|)) volume :=
    memLp_one_iff_integrable.mp (MeasureTheory.memLp_exp_neg_mul_abs hκ le_rfl)
  refine (hexp_int.const_mul C).mono' (hφ_c2.continuous).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (hφ_pos x)]
  by_cases hxr : R ≤ x
  · have hb := hright_bound (x - R) (sub_nonneg.mpr hxr)
    have hrx : R + (x - R) = x := by ring
    have hexp_eq : Real.exp (-κ * (x - R)) = Real.exp (κ * R) * Real.exp (-κ * |x|) := by
      rw [abs_of_pos (hR_pos.trans_le hxr), ← Real.exp_add]; congr 1; ring
    rw [hrx, hexp_eq] at hb
    calc φ x ≤ (φ R * Real.exp (κ * R)) * Real.exp (-κ * |x|) := by linarith
      _ ≤ C * Real.exp (-κ * |x|) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
            (Real.exp_pos _).le) (Real.exp_pos _).le
  · push Not at hxr
    by_cases hxl : x ≤ -R
    · have hb := hleft_bound (-R - x) (sub_nonneg.mpr hxl)
      have hrx : -R - (-R - x) = x := by ring
      have hexp_eq : Real.exp (-κ * (-R - x)) = Real.exp (κ * R) * Real.exp (-κ * |x|) := by
        rw [abs_of_neg (by linarith), ← Real.exp_add]; congr 1; ring
      rw [hrx, hexp_eq] at hb
      calc φ x ≤ (φ (-R) * Real.exp (κ * R)) * Real.exp (-κ * |x|) := by linarith
        _ ≤ C * Real.exp (-κ * |x|) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
              (Real.exp_pos _).le) (Real.exp_pos _).le
    · have hx_mem : x ∈ Icc (-R) R := ⟨(not_le.mp hxl).le, hxr.le⟩
      have hm : φ x ≤ max M_mid 0 := by
        have := hM_mid x hx_mem; rw [Real.norm_eq_abs, abs_of_pos (hφ_pos x)] at this
        exact this.trans (le_max_left _ _)
      have hexp_ge : 1 ≤ Real.exp (κ * R) * Real.exp (-κ * |x|) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have : |x| ≤ R := abs_le.mpr hx_mem
        nlinarith
      calc φ x ≤ max M_mid 0 * 1 := by linarith
        _ ≤ (max M_mid 0 * Real.exp (κ * R)) * Real.exp (-κ * |x|) := by
            have := mul_le_mul_of_nonneg_left hexp_ge (le_max_right M_mid 0); linarith
        _ ≤ C * Real.exp (-κ * |x|) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
            (Real.exp_pos _).le

/-- **Existence of a principal eigenpair from a negative shifted Rayleigh quotient**: if
`q : ℝ → ℝ` is continuous and approaches `q_inf` at `±∞`, and some `C²` function `ψ ∈ H²(ℝ) \ {0}`
satisfies `∫ x, (ψ'(x)² - (q(x) - q_inf) ψ(x)²) < 0`, then `q_inf < principalEigenvalue1D q` and
`principalEigenvalue1D q` admits a normalized positive principal eigenfunction `φ`. -/
theorem exists_pos_principalEigenpair1D_of_rayleigh {q : ℝ → ℝ} {q_inf : ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf))
    (hray : ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ MemLp ψ 2 volume ∧ MemLp (deriv ψ) 2 volume ∧
      MemLp (deriv (deriv ψ)) 2 volume ∧ (∃ x : ℝ, ψ x ≠ 0) ∧
      (∫ x : ℝ, deriv ψ x ^ 2 - (q x - q_inf) * ψ x ^ 2) < 0) :
    ∃ φ : ℝ → ℝ, q_inf < principalEigenvalue1D q ∧
      IsPrincipalEigenpair1D q (principalEigenvalue1D q) φ := by
  obtain ⟨ψ, hψ_c2, hψ0, hψ1, hψ2, ⟨x_nz, hψ_nz⟩, hray_neg⟩ := hray
  let V : ℝ → ℝ := fun x ↦ q x - q_inf
  let Vp : ℝ → ℝ := fun x ↦ max (V x) 0
  let Vm : ℝ → ℝ := fun x ↦ max (-V x) 0
  let sp : ℝ → ℝ := fun x ↦ Real.sqrt (Vp x)
  have hV_cont : Continuous V := hq_cont.sub continuous_const
  have hV_top : Tendsto V atTop (𝓝 0) := by simpa only [sub_self] using hq_top.sub_const q_inf
  have hV_bot : Tendsto V atBot (𝓝 0) := by simpa only [sub_self] using hq_bot.sub_const q_inf
  have hVp_cont : Continuous Vp := hV_cont.max continuous_const
  have hVp_top : Tendsto Vp atTop (𝓝 0) := by
    simpa only [max_self] using hV_top.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hVp_bot : Tendsto Vp atBot (𝓝 0) := by
    simpa only [max_self] using hV_bot.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hVm_cont : Continuous Vm := hV_cont.neg.max continuous_const
  have hVm_top : Tendsto Vm atTop (𝓝 0) := by
    simpa only [neg_zero, max_self] using hV_top.neg.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hVm_bot : Tendsto Vm atBot (𝓝 0) := by
    simpa only [neg_zero, max_self] using hV_bot.neg.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hsp_cont : Continuous sp := hVp_cont.sqrt
  have hsp_top : Tendsto sp atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hVp_top
  have hsp_bot : Tendsto sp atBot (𝓝 0) := by
    simpa only [Function.comp_def,
      Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hVp_bot
  let u₀ : Wkp (volume : Measure ℝ) ⊤ 2 2 := h2OfContDiff hψ_c2 hψ0 hψ1 hψ2
  have hu₀_val_ae : (h2ValueL u₀ : ℝ → ℝ) =ᵐ[volume] ψ := h2ValueL_h2OfContDiff_ae hψ_c2 hψ0 hψ1 hψ2
  have hu₀_der_ae : (h2DerivL u₀ : ℝ → ℝ) =ᵐ[volume] deriv ψ :=
    h2DerivL_h2OfContDiff_ae hψ_c2 hψ0 hψ1 hψ2
  have hu₀_ne : h2ValueL u₀ ≠ 0 := by
    intro h0
    have hψ_ae0 : ψ =ᵐ[volume] (0 : ℝ → ℝ) := hu₀_val_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 volume)
    exact hψ_nz (congrFun ((Continuous.ae_eq_iff_eq volume hψ_c2.continuous continuous_const).mp
      hψ_ae0) x_nz)
  have hu₀_norm_pos : 0 < ‖h2ValueL u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
  let E₀ : ℝ := ∫ x : ℝ, deriv ψ x ^ 2 - V x * ψ x ^ 2
  have hE₀ : E₀ < 0 := hray_neg
  let δ : ℝ := -E₀ / (2 * ‖h2ValueL u₀‖ ^ 2)
  have hδ : 0 < δ := div_pos (neg_pos.mpr hE₀) (by positivity)
  have hVmd_top : Tendsto (fun x : ℝ ↦ Vm x + δ) atTop (𝓝 δ) := by
    simpa only [zero_add] using hVm_top.add_const δ
  have hVmd_bot : Tendsto (fun x : ℝ ↦ Vm x + δ) atBot (𝓝 δ) := by
    simpa only [zero_add] using hVm_bot.add_const δ
  let Vmd_bcf : ℝ →ᵇ ℝ := bcfOfTendstoAtTopBot (hVm_cont.add continuous_const) hVmd_top hVmd_bot
  let sp_bcf : ℝ →ᵇ ℝ := bcfOfTendstoAtTopBot hsp_cont hsp_top hsp_bot
  have hVmd_pos : ∀ s, 0 < Vmd_bcf s := fun s ↦ by
    change 0 < Vm s + δ; linarith [le_max_right (-V s) (0 : ℝ)]
  let A := shiftedFreeOp Vmd_bcf
  let Ainv := shiftedFreeInv Vmd_bcf hδ hVmd_top hVmd_bot hVmd_pos
  let S := mulLpL2OfBoundedContinuous sp_bcf
  have hA_sa : IsSelfAdjoint A := isSelfAdjoint_shiftedFreeOp Vmd_bcf
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_mulLpL2OfBoundedContinuous sp_bcf
  have hA_gap : ∀ x : A.domain, δ * ‖(x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 ≤
      ⟪(x : Lp ℝ 2 (volume : Measure ℝ)), A x⟫_ℝ :=
    shiftedFreeOp_gap fun s ↦ by change δ ≤ Vm s + δ; linarith [le_max_right (-V s) (0 : ℝ)]
  have hAinv_mem := shiftedFreeInv_mem Vmd_bcf hδ hVmd_top hVmd_bot hVmd_pos
  have hAinv_right := shiftedFreeInv_right Vmd_bcf hδ hVmd_top hVmd_bot hVmd_pos
  have hAinv_left := shiftedFreeInv_left Vmd_bcf hδ hVmd_top hVmd_bot hVmd_pos
  have hcomp : IsCompactOperator (S.comp Ainv) :=
    (isCompactOperator_mul_comp_h2ValueL_of_tendsto_zero hsp_cont hsp_top hsp_bot).comp_clm _
  have hμ_neg : pencilMinimax A S 0 1 < 0 := by
    rw [pencilMinimax_zero]
    let x₀ : (birmanSchwingerPencil A S 1).domain :=
      ⟨‖h2ValueL u₀‖⁻¹ • h2ValueL u₀,
        Submodule.smul_mem _ _ (h2ValueL_mem_domain_realLineNegLaplacianPMap u₀)⟩
    have hx₀_norm : ‖(x₀ : Lp ℝ 2 (volume : Measure ℝ))‖ = 1 := by
      change ‖‖h2ValueL u₀‖⁻¹ • h2ValueL u₀‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hu₀_ne),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
    have hray_x₀ : ⟪(x₀ : Lp ℝ 2 (volume : Measure ℝ)), birmanSchwingerPencil A S 1 x₀⟫_ℝ =
        ‖h2ValueL u₀‖⁻¹ ^ 2 * (E₀ / 2) := by
      have hAx₀ : A ⟨x₀.1, x₀.2⟩ =
          ‖h2ValueL u₀‖⁻¹ • (mulLpL2OfBoundedContinuous Vmd_bcf (h2ValueL u₀) +
            (-h2SecondDerivL u₀)) := by
        have hdom_eq : (⟨x₀.1, x₀.2⟩ : A.domain) =
            ‖h2ValueL u₀‖⁻¹ • ⟨h2ValueL u₀, h2ValueL_mem_domain_realLineNegLaplacianPMap u₀⟩ :=
          Subtype.ext rfl
        rw [hdom_eq, A.map_smul, shiftedFreeOp_apply_h2ValueL]
      rw [birmanSchwingerPencil_apply, inv_one, one_smul]
      change ⟪(x₀ : Lp ℝ 2 (volume : Measure ℝ)), A ⟨x₀.1, x₀.2⟩ - S (S (x₀ : _))⟫_ℝ = _
      rw [hAx₀]
      have hx₀_val : (x₀ : Lp ℝ 2 (volume : Measure ℝ)) = ‖h2ValueL u₀‖⁻¹ • h2ValueL u₀ := rfl
      rw [hx₀_val, S.map_smul, S.map_smul, ← smul_sub, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, ← mul_assoc, ← sq, inner_sub_right, inner_add_right, inner_neg_right,
        real_inner_comm (h2SecondDerivL u₀), inner_h2SecondDerivL_self, neg_neg]
      congr 1
      have hder_int : ‖h2DerivL u₀‖ ^ 2 = ∫ x : ℝ, deriv ψ x ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hu₀_der_ae] with x hx
        simp only [RCLike.inner_apply, conj_trivial, hx, sq]
      have hval_int : ‖h2ValueL u₀‖ ^ 2 = ∫ x : ℝ, ψ x ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hu₀_val_ae] with x hx
        simp only [RCLike.inner_apply, conj_trivial, hx, sq]
      have hpot_int : ⟪h2ValueL u₀, mulLpL2OfBoundedContinuous Vmd_bcf (h2ValueL u₀)⟫_ℝ -
          ⟪h2ValueL u₀, S (S (h2ValueL u₀))⟫_ℝ =
          ∫ x : ℝ, (δ - V x) * ψ x ^ 2 := by
        rw [L2.inner_def, L2.inner_def]
        simp only [RCLike.inner_apply, conj_trivial]
        rw [← integral_sub
          (f := fun x : ℝ ↦ (mulLpL2OfBoundedContinuous Vmd_bcf (h2ValueL u₀) : ℝ → ℝ) x *
            (h2ValueL u₀ : ℝ → ℝ) x)
          (g := fun x : ℝ ↦ (S (S (h2ValueL u₀)) : ℝ → ℝ) x * (h2ValueL u₀ : ℝ → ℝ) x)
          ((Lp.memLp (mulLpL2OfBoundedContinuous Vmd_bcf (h2ValueL u₀))).integrable_mul
            (Lp.memLp (h2ValueL u₀)))
          ((Lp.memLp (S (S (h2ValueL u₀)))).integrable_mul (Lp.memLp (h2ValueL u₀)))]
        refine integral_congr_ae ?_
        filter_upwards [hu₀_val_ae, mulLpL2OfBoundedContinuous_ae Vmd_bcf (h2ValueL u₀),
          mulLpL2OfBoundedContinuous_ae sp_bcf (S (h2ValueL u₀)),
          mulLpL2OfBoundedContinuous_ae sp_bcf (h2ValueL u₀)] with x hx hvmd hs1 hs2
        dsimp only [S]
        rw [hvmd, hs1, hs2, hx]
        have hsp_sq : sp_bcf x * (sp_bcf x * ψ x) = Vp x * ψ x := by
          change sp x * (sp x * ψ x) = Vp x * ψ x
          rw [← mul_assoc, Real.mul_self_sqrt (le_max_right (V x) 0)]
        have hV_decomp : Vm x - Vp x = -V x := by
          dsimp only [Vm, Vp]
          rcases le_total 0 (V x) with hVp | hVm
          · rw [max_eq_left hVp, max_eq_right (by linarith)]; ring
          · rw [max_eq_right hVm, max_eq_left (by linarith)]; ring
        have hvmd_val : Vmd_bcf x = Vm x + δ := rfl
        rw [hvmd_val, hsp_sq]
        calc (Vm x + δ) * ψ x * ψ x - Vp x * ψ x * ψ x
            = (Vm x - Vp x + δ) * ψ x ^ 2 := by ring
          _ = (δ - V x) * ψ x ^ 2 := by rw [hV_decomp]; ring
      have hψ_sq_int : Integrable (fun x : ℝ ↦ ψ x ^ 2) volume := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm hψ0.aestronglyMeasurable).mp hψ0
      have hVψ_int : Integrable (fun x : ℝ ↦ V x * ψ x ^ 2) volume := by
        obtain ⟨MV, _, hMV⟩ := exists_abs_le_of_continuous_tendsto_zero hV_cont hV_top hV_bot
        refine (hψ_sq_int.const_mul MV).mono'
          (hV_cont.mul (hψ_c2.continuous.pow 2)).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ψ x))]
        exact mul_le_mul_of_nonneg_right (hMV x) (sq_nonneg _)
      have hdψ_sq_int : Integrable (fun x : ℝ ↦ deriv ψ x ^ 2) volume := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm hψ1.aestronglyMeasurable).mp hψ1
      have hsum_int : (∫ x : ℝ, deriv ψ x ^ 2) + ∫ x : ℝ, (δ - V x) * ψ x ^ 2 =
          E₀ + δ * ∫ x : ℝ, ψ x ^ 2 := by
        have h1 : Integrable (fun x : ℝ ↦ (δ - V x) * ψ x ^ 2) volume := by
          refine ((hψ_sq_int.const_mul δ).sub hVψ_int).congr
            (Eventually.of_forall fun x ↦ ?_)
          simp only [Pi.sub_apply]; ring
        have h2 : Integrable (fun x : ℝ ↦ deriv ψ x ^ 2 - V x * ψ x ^ 2) volume :=
          hdψ_sq_int.sub hVψ_int
        dsimp only [E₀]
        rw [← MeasureTheory.integral_const_mul, ← integral_add hdψ_sq_int h1,
          ← integral_add h2 (hψ_sq_int.const_mul δ)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        ring
      rw [hder_int, add_sub_right_comm, hpot_int, add_comm, hsum_int, ← hval_int]
      dsimp only [δ]
      have hne0 : ‖h2ValueL u₀‖ ^ 2 ≠ 0 := hu₀_norm_pos.ne'
      field_simp [hne0]
      ring
    have hinf_le : pencilSubspaceRayleighInf (birmanSchwingerPencil A S 1) ⊤ ≤
        ⟪(x₀ : Lp ℝ 2 (volume : Measure ℝ)), birmanSchwingerPencil A S 1 x₀⟫_ℝ :=
      csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S 1 ⊤)
        ⟨x₀, Submodule.mem_top, hx₀_norm, rfl⟩
    have hneg_val : ‖h2ValueL u₀‖⁻¹ ^ 2 * (E₀ / 2) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu₀_ne)))
        (div_neg_of_neg_of_pos hE₀ two_pos)
    linarith
  obtain ⟨e, he_orth, he_eig⟩ := exists_orthonormal_eigenvectors_pencilMinimax hA_sa hδ hA_gap
    hAinv_mem hAinv_right hAinv_left hS_sa hcomp zero_lt_one hμ_neg (Or.inl le_rfl)
  let μ : ℝ := pencilMinimax A S 0 1
  let η : ℝ := δ - μ
  have hη : 0 < η := by dsimp [η, μ]; linarith
  let lam : ℝ := q_inf + η
  have hlam_gt : q_inf < lam := by dsimp [lam]; linarith
  have hVmη_top : Tendsto (fun x : ℝ ↦ Vm x + η) atTop (𝓝 η) := by
    simpa only [zero_add] using hVm_top.add_const η
  have hVmη_bot : Tendsto (fun x : ℝ ↦ Vm x + η) atBot (𝓝 η) := by
    simpa only [zero_add] using hVm_bot.add_const η
  let Vmη_bcf : ℝ →ᵇ ℝ := bcfOfTendstoAtTopBot (hVm_cont.add continuous_const) hVmη_top hVmη_bot
  have hVmη_pos : ∀ s, 0 < Vmη_bcf s := fun s ↦ by
    change 0 < Vm s + η; linarith [le_max_right (-V s) (0 : ℝ)]
  let Aη := shiftedFreeOp Vmη_bcf
  let Aη_inv := shiftedFreeInv Vmη_bcf hη hVmη_top hVmη_bot hVmη_pos
  have hAη_sa : IsSelfAdjoint Aη := isSelfAdjoint_shiftedFreeOp Vmη_bcf
  have hAη_gap : ∀ x : Aη.domain, η * ‖(x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 ≤
      ⟪(x : Lp ℝ 2 (volume : Measure ℝ)), Aη x⟫_ℝ :=
    shiftedFreeOp_gap fun s ↦ by change η ≤ Vm s + η; linarith [le_max_right (-V s) (0 : ℝ)]
  have hAη_inv_mem := shiftedFreeInv_mem Vmη_bcf hη hVmη_top hVmη_bot hVmη_pos
  have hAη_inv_right := shiftedFreeInv_right Vmη_bcf hη hVmη_top hVmη_bot hVmη_pos
  have hAη_inv_left := shiftedFreeInv_left Vmη_bcf hη hVmη_top hVmη_bot hVmη_pos
  have hcomp_η : IsCompactOperator (S.comp Aη_inv) :=
    (isCompactOperator_mul_comp_h2ValueL_of_tendsto_zero hsp_cont hsp_top hsp_bot).comp_clm _
  have hAη_rel : ∀ x : A.domain, birmanSchwingerPencil Aη S 1 ⟨x.1, x.2⟩ =
      birmanSchwingerPencil A S 1 x - μ • (x : Lp ℝ 2 (volume : Measure ℝ)) := fun x ↦ by
    have hpen1 : birmanSchwingerPencil Aη S 1 ⟨x.1, x.2⟩ =
        Aη ⟨x.1, x.2⟩ - S (S (x : Lp ℝ 2 (volume : Measure ℝ))) := by
      rw [birmanSchwingerPencil_apply, inv_one, one_smul]; rfl
    have hpen2 : birmanSchwingerPencil A S 1 x =
        A x - S (S (x : Lp ℝ 2 (volume : Measure ℝ))) := by
      have h := birmanSchwingerPencil_apply A S 1 ⟨x.1, x.2⟩
      rw [inv_one, one_smul] at h
      exact h
    rw [hpen1, hpen2]
    change mulLpL2OfBoundedContinuous Vmη_bcf (x : _) +
      realLineNegLaplacianPMap ⟨x.1, x.2⟩ - S (S (x : _)) =
      mulLpL2OfBoundedContinuous Vmd_bcf (x : _) +
      realLineNegLaplacianPMap ⟨x.1, x.2⟩ - S (S (x : _)) - μ • (x : _)
    have hVm_diff : mulLpL2OfBoundedContinuous Vmη_bcf (x : Lp ℝ 2 (volume : Measure ℝ)) -
        mulLpL2OfBoundedContinuous Vmd_bcf (x : Lp ℝ 2 (volume : Measure ℝ)) =
        -μ • (x : Lp ℝ 2 (volume : Measure ℝ)) := by
      refine Lp.ext ?_
      filter_upwards [mulLpL2OfBoundedContinuous_ae Vmη_bcf (x : _),
        mulLpL2OfBoundedContinuous_ae Vmd_bcf (x : _),
        Lp.coeFn_sub (mulLpL2OfBoundedContinuous Vmη_bcf (x : _))
          (mulLpL2OfBoundedContinuous Vmd_bcf (x : _)),
        Lp.coeFn_smul (-μ) (x : Lp ℝ 2 (volume : Measure ℝ))] with t h1 h2 h3 h4
      rw [h3, Pi.sub_apply, h1, h2, h4, Pi.smul_apply, smul_eq_mul]
      change (Vm t + η) * (x : ℝ → ℝ) t - (Vm t + δ) * (x : ℝ → ℝ) t = -μ * (x : ℝ → ℝ) t
      dsimp only [η, μ]; ring
    calc mulLpL2OfBoundedContinuous Vmη_bcf (x : _) +
          realLineNegLaplacianPMap ⟨x.1, x.2⟩ - S (S (x : _))
        = (mulLpL2OfBoundedContinuous Vmη_bcf (x : _) -
            mulLpL2OfBoundedContinuous Vmd_bcf (x : _)) +
          (mulLpL2OfBoundedContinuous Vmd_bcf (x : _) +
            realLineNegLaplacianPMap ⟨x.1, x.2⟩ - S (S (x : _))) := by abel
      _ = -μ • (x : _) + (mulLpL2OfBoundedContinuous Vmd_bcf (x : _) +
            realLineNegLaplacianPMap ⟨x.1, x.2⟩ - S (S (x : _))) := by rw [hVm_diff]
      _ = mulLpL2OfBoundedContinuous Vmd_bcf (x : _) +
            realLineNegLaplacianPMap ⟨x.1, x.2⟩ - S (S (x : _)) - μ • (x : _) := by
          rw [neg_smul]; abel
  have hQη_norm : ‖birmanSchwingerOp Aη_inv S‖ ≤ 1 := by
    have hnonneg_inf : 0 ≤ pencilMinimax Aη S 0 1 := by
      rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
      let e0_dom : (birmanSchwingerPencil Aη S 1).domain := ⟨(e 0 : _), (e 0).2⟩
      refine le_csInf
        ⟨⟪(e0_dom : Lp ℝ 2 (volume : Measure ℝ)), birmanSchwingerPencil Aη S 1 e0_dom⟫_ℝ,
          ⟨e0_dom, Submodule.mem_top, he_orth.1 0, rfl⟩⟩ ?_
      rintro r ⟨y, _, _, rfl⟩
      let yA : A.domain := ⟨y.1, y.2⟩
      have hmin_le : μ * ‖(y : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 ≤
          ⟪(yA : Lp ℝ 2 (volume : Measure ℝ)), birmanSchwingerPencil A S 1 yA⟫_ℝ := by
        by_cases hy0 : (y : Lp ℝ 2 (volume : Measure ℝ)) = 0
        · have hyA0 : yA = 0 := Subtype.ext hy0
          simp [hy0, hyA0]
        · let ry : ℝ := ‖(y : Lp ℝ 2 (volume : Measure ℝ))‖
          have hry : 0 < ry := norm_pos_iff.mpr hy0
          let y₀ : (birmanSchwingerPencil A S 1).domain :=
            ⟨ry⁻¹ • (y : Lp ℝ 2 (volume : Measure ℝ)), A.domain.smul_mem ry⁻¹ y.2⟩
          have hy₀_norm : ‖(y₀ : Lp ℝ 2 (volume : Measure ℝ))‖ = 1 := by
            change ‖ry⁻¹ • (y : Lp ℝ 2 (volume : Measure ℝ))‖ = 1
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hry)]
            exact inv_mul_cancel₀ hry.ne'
          have hμ_le : μ ≤ ⟪(y₀ : Lp ℝ 2 (volume : Measure ℝ)),
              birmanSchwingerPencil A S 1 y₀⟫_ℝ := by
            dsimp only [μ]
            rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
            exact csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S 1 ⊤)
              ⟨y₀, Submodule.mem_top, hy₀_norm, rfl⟩
          have hpen_y : birmanSchwingerPencil A S 1 y₀ =
              ry⁻¹ • birmanSchwingerPencil A S 1 yA := by
            have hp1 : birmanSchwingerPencil A S 1 y₀ =
                A y₀ - S (S (y₀ : Lp ℝ 2 (volume : Measure ℝ))) := by
              rw [birmanSchwingerPencil_apply, inv_one, one_smul]
            have hp2 : birmanSchwingerPencil A S 1 yA =
                A yA - S (S (yA : Lp ℝ 2 (volume : Measure ℝ))) := by
              have h := birmanSchwingerPencil_apply A S 1 ⟨yA.1, yA.2⟩
              rw [inv_one, one_smul] at h
              exact h
            rw [hp1, hp2]
            have hAy : A y₀ = ry⁻¹ • A yA := A.map_smul ry⁻¹ yA
            have hSy : S (S (ry⁻¹ • (y : Lp ℝ 2 (volume : Measure ℝ)))) =
                ry⁻¹ • S (S (yA : Lp ℝ 2 (volume : Measure ℝ))) := by
              rw [S.map_smul, S.map_smul]
            rw [hAy, hSy, smul_sub]
          rw [hpen_y] at hμ_le
          change μ ≤ ⟪ry⁻¹ • (y : Lp ℝ 2 (volume : Measure ℝ)),
            ry⁻¹ • birmanSchwingerPencil A S 1 yA⟫_ℝ at hμ_le
          rw [real_inner_smul_left, real_inner_smul_right] at hμ_le
          have hmul := mul_le_mul_of_nonneg_left hμ_le (sq_nonneg ry)
          have hcancel : ry ^ 2 * (ry⁻¹ * (ry⁻¹ *
              ⟪(y : Lp ℝ 2 (volume : Measure ℝ)), birmanSchwingerPencil A S 1 yA⟫_ℝ)) =
              ⟪(yA : Lp ℝ 2 (volume : Measure ℝ)), birmanSchwingerPencil A S 1 yA⟫_ℝ := by
            change ry ^ 2 * (ry⁻¹ * (ry⁻¹ *
              ⟪(yA : Lp ℝ 2 (volume : Measure ℝ)), birmanSchwingerPencil A S 1 yA⟫_ℝ)) = _
            field_simp [hry.ne']
          linarith
      have hrel := hAη_rel yA
      have hy_eq : (⟨yA.1, yA.2⟩ : (birmanSchwingerPencil Aη S 1).domain) = y := Subtype.ext rfl
      rw [hy_eq] at hrel
      rw [hrel, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
    have hS_quad : ∀ u : Aη.domain,
        ‖S (u : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 ≤
          ⟪(u : Lp ℝ 2 (volume : Measure ℝ)), Aη u⟫_ℝ := by
      intro u
      by_cases hu : (u : Lp ℝ 2 (volume : Measure ℝ)) = 0
      · simp [hu]
      · let r : ℝ := ‖(u : Lp ℝ 2 (volume : Measure ℝ))‖
        have hr : 0 < r := norm_pos_iff.mpr hu
        let u₀ : (birmanSchwingerPencil Aη S 1).domain :=
          ⟨r⁻¹ • (u : Lp ℝ 2 (volume : Measure ℝ)), Aη.domain.smul_mem r⁻¹ u.2⟩
        have hu₀_norm : ‖(u₀ : Lp ℝ 2 (volume : Measure ℝ))‖ = 1 := by
          change ‖r⁻¹ • (u : Lp ℝ 2 (volume : Measure ℝ))‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
          exact inv_mul_cancel₀ hr.ne'
        have hray_ge : 0 ≤ ⟪(u₀ : Lp ℝ 2 (volume : Measure ℝ)),
            birmanSchwingerPencil Aη S 1 u₀⟫_ℝ :=
          hnonneg_inf.trans (by
            rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
            exact csInf_le (bddBelow_pencilRayleighSet_of_gap hAη_gap S 1 ⊤)
              ⟨u₀, Submodule.mem_top, hu₀_norm, rfl⟩)
        have hpen : birmanSchwingerPencil Aη S 1 u₀ =
            r⁻¹ • (Aη u - S (S (u : Lp ℝ 2 (volume : Measure ℝ)))) := by
          rw [birmanSchwingerPencil_apply, inv_one, one_smul]
          have hA_smul : Aη u₀ = r⁻¹ • Aη u := Aη.map_smul r⁻¹ u
          have hS_smul : S (S (r⁻¹ • (u : Lp ℝ 2 (volume : Measure ℝ)))) =
              r⁻¹ • S (S (u : Lp ℝ 2 (volume : Measure ℝ))) := by
            rw [S.map_smul, S.map_smul]
          rw [hA_smul, hS_smul, smul_sub]
        rw [hpen] at hray_ge
        change 0 ≤ ⟪r⁻¹ • (u : Lp ℝ 2 (volume : Measure ℝ)),
          r⁻¹ • (Aη u - S (S (u : Lp ℝ 2 (volume : Measure ℝ))))⟫_ℝ at hray_ge
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right] at hray_ge
        have hdiff_nn : 0 ≤ ⟪(u : Lp ℝ 2 (volume : Measure ℝ)), Aη u⟫_ℝ -
            ⟪(u : Lp ℝ 2 (volume : Measure ℝ)),
              S (S (u : Lp ℝ 2 (volume : Measure ℝ)))⟫_ℝ := by
          by_contra hlt
          push Not at hlt
          have hneg : r⁻¹ * (r⁻¹ * (⟪(u : Lp ℝ 2 (volume : Measure ℝ)), Aη u⟫_ℝ -
              ⟪(u : Lp ℝ 2 (volume : Measure ℝ)),
                S (S (u : Lp ℝ 2 (volume : Measure ℝ)))⟫_ℝ)) < 0 :=
            mul_neg_of_pos_of_neg (inv_pos.mpr hr) (mul_neg_of_pos_of_neg (inv_pos.mpr hr) hlt)
          linarith
        have hS_inner : ⟪(u : Lp ℝ 2 (volume : Measure ℝ)),
            S (S (u : Lp ℝ 2 (volume : Measure ℝ)))⟫_ℝ =
            ‖S (u : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hS_sa.adjoint_eq,
            real_inner_self_eq_norm_sq]
        linarith
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, birmanSchwingerOp_apply]
    let u : Aη.domain := ⟨Aη_inv (S y), hAη_inv_mem (S y)⟩
    have hu_eq : (u : Lp ℝ 2 (volume : Measure ℝ)) = Aη_inv (S y) := rfl
    have hAu : Aη u = S y := hAη_inv_right (S y)
    have h1 := hS_quad u
    rw [hu_eq, hAu] at h1
    have h2 : ⟪Aη_inv (S y), S y⟫_ℝ = ⟪S (Aη_inv (S y)), y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hS_sa.adjoint_eq]
    have h3 : ⟪S (Aη_inv (S y)), y⟫_ℝ ≤ ‖S (Aη_inv (S y))‖ * ‖y‖ := real_inner_le_norm _ _
    have hsq : ‖S (Aη_inv (S y))‖ ^ 2 ≤ ‖S (Aη_inv (S y))‖ * ‖y‖ := by linarith
    rcases le_or_gt ‖S (Aη_inv (S y))‖ 0 with h0 | hpos
    · exact h0.trans (norm_nonneg y)
    · nlinarith
  let g₀ : Lp ℝ 2 (volume : Measure ℝ) := S (e 0 : Lp ℝ 2 (volume : Measure ℝ))
  have he0_eq : Aη ⟨(e 0 : Lp ℝ 2 (volume : Measure ℝ)), (e 0).2⟩ = S g₀ := by
    have h1 := he_eig 0
    have hrel := hAη_rel (e 0)
    rw [birmanSchwingerPencil_apply, inv_one, one_smul] at hrel
    rw [h1, Fin.val_zero] at hrel
    change Aη ⟨(e 0 : _), (e 0).2⟩ - S (S (e 0 : _)) =
      μ • (e 0 : _) - μ • (e 0 : _) at hrel
    rw [sub_self, sub_eq_zero] at hrel
    exact hrel
  have he0_inv : (e 0 : Lp ℝ 2 (volume : Measure ℝ)) = Aη_inv (S g₀) := by
    calc (e 0 : Lp ℝ 2 (volume : Measure ℝ))
        = Aη_inv (Aη ⟨(e 0 : _), (e 0).2⟩) := (hAη_inv_left ⟨(e 0 : _), (e 0).2⟩).symm
      _ = Aη_inv (S g₀) := by rw [he0_eq]
  have hQg₀_fix : birmanSchwingerOp Aη_inv S g₀ = g₀ := by
    rw [birmanSchwingerOp_apply, ← he0_inv]
  have hg₀_ne : g₀ ≠ 0 := by
    intro hg0
    have he0_zero : (e 0 : Lp ℝ 2 (volume : Measure ℝ)) = 0 := by
      rw [he0_inv, hg0, _root_.map_zero, _root_.map_zero]
    have hn1 := he_orth.1 0
    dsimp only at hn1
    rw [he0_zero, norm_zero] at hn1
    norm_num at hn1
  let w₀ : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
    -(schrodingerOpCLE Vmη_bcf hη hVmη_top hVmη_bot hVmη_pos).symm (S g₀)
  let γ₀ : ℝ → ℝ := fun x ↦ sp_bcf x * h2ContCLM w₀ x
  have hg₀_ae : (g₀ : ℝ → ℝ) =ᵐ[volume] γ₀ := by
    have he0_w₀ : (e 0 : Lp ℝ 2 (volume : Measure ℝ)) = h2ValueL w₀ := he0_inv
    filter_upwards [mulLpL2OfBoundedContinuous_ae sp_bcf (e 0 : _),
      h2ContCLM_ae_eq w₀] with x h1 h2
    change (S (e 0 : _) : ℝ → ℝ) x = sp_bcf x * h2ContCLM w₀ x
    rw [h1, he0_w₀, h2]
  obtain ⟨abs_g₀, habs_ae, habs_norm, hQ_abs_fix⟩ :=
    abs_fixed_point_of_birmanSchwingerOp_contraction hη hVmη_top hVmη_bot
      hVmη_pos (fun s ↦ Real.sqrt_nonneg _)
      (sp_bcf.continuous.mul (h2ContCLM w₀).continuous) hg₀_ae hQη_norm hQg₀_fix
  have habs_ne : abs_g₀ ≠ 0 := by
    intro h0
    apply hg₀_ne
    rw [← norm_eq_zero, ← habs_norm, h0, norm_zero]
  let φ_wkp : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
    -(schrodingerOpCLE Vmη_bcf hη hVmη_top hVmη_bot hVmη_pos).symm (S abs_g₀)
  let φ_raw : ℝ → ℝ := (h2ContCLM φ_wkp : ℝ → ℝ)
  let φ_raw' : ℝ → ℝ := (h2DerivContCLM φ_wkp : ℝ → ℝ)
  have hS_abs_ae : (S abs_g₀ : ℝ → ℝ) =ᵐ[volume] fun x ↦ sp_bcf x * |γ₀ x| := by
    filter_upwards [mulLpL2OfBoundedContinuous_ae sp_bcf abs_g₀, habs_ae] with x h1 h2
    rw [h1, h2]
    rfl
  have hφ_raw_nonneg : ∀ x : ℝ, 0 ≤ φ_raw x := fun x ↦
    nonneg_h2ContCLM_of_schrodingerOpCLE_eq_neg hη hVmη_top hVmη_bot hVmη_pos
      (sp_bcf.continuous.mul (sp_bcf.continuous.mul (h2ContCLM w₀).continuous).abs)
      hS_abs_ae (fun t ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) x
  have hS_φ_eq_abs : ∀ x : ℝ, sp_bcf x * φ_raw x = |γ₀ x| := by
    have hae : (fun x : ℝ ↦ sp_bcf x * φ_raw x) =ᵐ[volume] fun x : ℝ ↦ |γ₀ x| := by
      have hS_fix : S (h2ValueL φ_wkp) = abs_g₀ := hQ_abs_fix
      filter_upwards [mulLpL2OfBoundedContinuous_ae sp_bcf (h2ValueL φ_wkp),
        h2ContCLM_ae_eq φ_wkp, habs_ae] with x h1 h2 h3
      have h1' : (abs_g₀ : ℝ → ℝ) x = sp_bcf x * h2ValueL φ_wkp x := by rw [← hS_fix]; exact h1
      rw [h3, ← h2] at h1'
      exact h1'.symm
    exact fun x ↦ congrFun ((Continuous.ae_eq_iff_eq volume
      (sp_bcf.continuous.mul (h2ContCLM φ_wkp).continuous)
      (sp_bcf.continuous.mul (h2ContCLM w₀).continuous).abs).mp hae) x
  have hφ_raw_ode : ∀ x : ℝ,
      HasDerivAt φ_raw (φ_raw' x) x ∧ HasDerivAt φ_raw' (-φ_raw x * (q x - lam)) x := by
    have hEφ : schrodingerOpCLM Vmη_bcf φ_wkp = -(S abs_g₀) := by
      rw [← schrodingerOpCLE_apply Vmη_bcf hη hVmη_top hVmη_bot hVmη_pos]
      dsimp only [φ_wkp]
      rw [_root_.map_neg, ContinuousLinearEquiv.apply_symm_apply]
    rw [schrodingerOpCLM_apply] at hEφ
    have h2eq : h2SecondDerivL φ_wkp =
        mulLpL2OfBoundedContinuous Vmη_bcf (h2ValueL φ_wkp) - S abs_g₀ := by
      calc h2SecondDerivL φ_wkp
          = (h2SecondDerivL φ_wkp - mulLpL2OfBoundedContinuous Vmη_bcf (h2ValueL φ_wkp)) +
              mulLpL2OfBoundedContinuous Vmη_bcf (h2ValueL φ_wkp) := by abel
        _ = -(S abs_g₀) + mulLpL2OfBoundedContinuous Vmη_bcf (h2ValueL φ_wkp) := by rw [hEφ]
        _ = mulLpL2OfBoundedContinuous Vmη_bcf (h2ValueL φ_wkp) - S abs_g₀ := by abel
    have h2_ae : (h2SecondDerivL φ_wkp : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ -φ_raw t * (q t - lam) := by
      filter_upwards [h2ContCLM_ae_eq φ_wkp,
        mulLpL2OfBoundedContinuous_ae Vmη_bcf (h2ValueL φ_wkp),
        Lp.coeFn_sub (mulLpL2OfBoundedContinuous Vmη_bcf (h2ValueL φ_wkp)) (S abs_g₀),
        hS_abs_ae] with t hct hmul hsub_ae hSa
      rw [h2eq, hsub_ae, Pi.sub_apply, hmul, hSa, ← hct, ← hS_φ_eq_abs t]
      have hsp_sq : sp_bcf t * (sp_bcf t * φ_raw t) = Vp t * φ_raw t := by
        change sp t * (sp t * φ_raw t) = Vp t * φ_raw t
        rw [← mul_assoc, Real.mul_self_sqrt (le_max_right (V t) 0)]
      have hV_decomp : Vm t - Vp t = -V t := by
        dsimp only [Vm, Vp]
        rcases le_total 0 (V t) with hVp | hVm
        · rw [max_eq_left hVp, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hVm, max_eq_left (by linarith)]; ring
      have hvmη_val : Vmη_bcf t = Vm t + η := rfl
      rw [hvmη_val, hsp_sq]
      dsimp only [lam, V]
      calc (Vm t + η) * φ_raw t - Vp t * φ_raw t
          = (Vm t - Vp t + η) * φ_raw t := by ring
        _ = (-(q t - q_inf) + η) * φ_raw t := by rw [hV_decomp]
        _ = -φ_raw t * (q t - (q_inf + η)) := by ring
    have hrhs_cont : Continuous (fun t ↦ -φ_raw t * (q t - lam)) :=
      (h2ContCLM φ_wkp).continuous.neg.mul (hq_cont.sub continuous_const)
    exact fun x ↦ ⟨hasDerivAt_h2ContCLM φ_wkp x,
      hasDerivAt_h2DerivContCLM_of_ae_eq φ_wkp hrhs_cont h2_ae x⟩
  have hφ_raw_ex_pos : ∃ x₀ : ℝ, 0 < φ_raw x₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x : ℝ, φ_raw x = 0 := fun x ↦ le_antisymm (hall x) (hφ_raw_nonneg x)
    have hval0 : h2ValueL φ_wkp = 0 := by
      refine Lp.ext ?_
      filter_upwards [h2ContCLM_ae_eq φ_wkp, Lp.coeFn_zero ℝ 2 volume] with x h1 h2
      rw [← h1, h2]; exact hzero x
    have habs0 : abs_g₀ = 0 := by
      have hS_fix : S (h2ValueL φ_wkp) = abs_g₀ := hQ_abs_fix
      rw [← hS_fix, hval0, _root_.map_zero]
    exact habs_ne habs0
  obtain ⟨x₀, hx₀_pos⟩ := hφ_raw_ex_pos
  have hφ_raw_pos : ∀ x : ℝ, 0 < φ_raw x := by
    intro x₁
    by_contra hle0
    have hx₁_zero : φ_raw x₁ = 0 := le_antisymm (not_lt.mp hle0) (hφ_raw_nonneg x₁)
    have hmin : IsLocalMin φ_raw x₁ :=
      Filter.Eventually.of_forall fun y ↦ hx₁_zero.symm ▸ hφ_raw_nonneg y
    have hderiv0 : φ_raw' x₁ = 0 := by
      rw [← (hφ_raw_ode x₁).1.deriv]
      exact hmin.deriv_eq_zero
    let a : ℝ := min x₀ x₁ - 1
    let b : ℝ := max x₀ x₁ + 1
    have hsl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ q t -
      lam) φ_raw φ_raw' (Icc a b) := by
      rw [isSturmLiouvilleSolOn_def]
      intro t _
      refine ⟨zero_lt_one, ?_, ?_⟩
      · rw [div_one]; exact (hφ_raw_ode t).1.hasDerivWithinAt
      · convert (hφ_raw_ode t).2.hasDerivWithinAt using 1; ring
    have huniq := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
      (hq_cont.sub continuous_const).continuousOn hsl
      ⟨by linarith [min_le_right x₀ x₁], by linarith [le_max_right x₀ x₁]⟩
      hx₁_zero hderiv0 x₀
      ⟨by linarith [min_le_left x₀ x₁], by linarith [le_max_left x₀ x₁]⟩
    linarith [huniq.1]
  have hφ_raw_int : Integrable φ_raw volume :=
    integrable_of_pos_eigenfunction_tendsto_zero hq_cont hq_top hq_bot hlam_gt
      hφ_raw_pos (tendsto_h2ContCLM_atTop φ_wkp) (tendsto_h2ContCLM_atBot φ_wkp) hφ_raw_ode
  let Z : ℝ := ∫ x : ℝ, φ_raw x
  have hZ_pos : 0 < Z := MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    (h2ContCLM φ_wkp).continuous hφ_raw_int (fun x ↦ (hφ_raw_pos x).le) (hφ_raw_pos 0).ne'
  let φ : ℝ → ℝ := fun x ↦ Z⁻¹ * φ_raw x
  let φ' : ℝ → ℝ := fun x ↦ Z⁻¹ * φ_raw' x
  have hφ_pair : IsPrincipalEigenpair1D q lam φ :=
    { pos := fun x ↦ mul_pos (inv_pos.mpr hZ_pos) (hφ_raw_pos x)
      integrable := hφ_raw_int.const_mul Z⁻¹
      integral_eq_one := by
        change ∫ x : ℝ, Z⁻¹ * φ_raw x = 1
        rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
      tendsto_atTop := by
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_h2ContCLM_atTop φ_wkp)
      tendsto_atBot := by
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_h2ContCLM_atBot φ_wkp)
      ode := ⟨φ', fun x ↦ ⟨(hφ_raw_ode x).1.const_mul Z⁻¹, by
        have h2 := (hφ_raw_ode x).2.const_mul Z⁻¹
        convert h2 using 1
        dsimp only [φ]; ring⟩⟩ }
  obtain ⟨Mq, _, hMq⟩ := exists_abs_le_of_continuous_tendsto_zero hV_cont hV_top hV_bot
  have hq_bdd : ∃ M : ℝ, ∀ x : ℝ, |q x| ≤ M := ⟨Mq + |q_inf|, fun x ↦ by
    have : q x = (q x - q_inf) + q_inf := by ring
    rw [this]; linarith [abs_add_le (q x - q_inf) q_inf, hMq x]⟩
  have hlam_eq : lam = principalEigenvalue1D q := hφ_pair.eq_principalEigenvalue1D hq_bdd
  exact ⟨φ, hlam_eq ▸ hlam_gt, hlam_eq ▸ hφ_pair⟩

end WholeSpaceSchrodinger
