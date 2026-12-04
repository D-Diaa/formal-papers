/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Radial Ball and Annular Cutoffs

This module develops smooth radial cutoff functions on real inner product spaces from the
canonical smooth transition function `Real.smoothTransition`, together with uniform bounds on all
iterated derivatives of the transition profile, exact inverse-width first- and second-order
Fréchet derivative estimates for radial ball and annular cutoffs, and dyadic Littlewood--Paley
telescoping partitions of unity.

Using the quadratic radial argument `(R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)` avoids any
singularity at the origin and yields globally `C^∞` radial cutoffs with exact `(R₂ - R₁)⁻¹` and
`(R₂ - R₁)⁻²` scaling estimates valid for all `0 ≤ R₁ < R₂` and in arbitrary real inner product
spaces. All results are proved under standard Lean axioms.

## Main declarations

* `CutoffMollifier.smoothTransition`: canonical `C^∞` monotone transition from `0` on `(-∞, 0]`
  to `1` on `[1, ∞)`, with reflection symmetry `smoothTransition (1 - x) = 1 - smoothTransition x`.
* `CutoffMollifier.smoothTransitionDerivBound`: explicit uniform supremum bound on the `k`-th
  iterated derivative of `smoothTransition`.
* `CutoffMollifier.ballRadialCutoff`: globally `C^∞` radial cutoff equal to `1` on
  `Metric.closedBall 0 R₁`, supported in `Metric.ball 0 R₂`, invariant under linear isometries
  and dilations, with exact `O((R₂ - R₁)⁻¹)` gradient/Fréchet derivative and `O((R₂ - R₁)⁻²)`
  second Fréchet derivative bounds.
* `CutoffMollifier.annularRadialCutoff`: globally `C^∞` radial annular cutoff supported in
  `{x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂}` and equal to `1` on `{x | r₂ ≤ ‖x‖ ∧ ‖x‖ ≤ R₁}`, with sharp
  first- and second-order derivative scaling bounds.
* `CutoffMollifier.dyadic_ballRadialCutoff_add_sum_annular` and
  `CutoffMollifier.dyadic_sum_annular_Ico_eq_one`: inhomogeneous and homogeneous dyadic
  Littlewood--Paley telescoping partitions of unity.
-/

public section

namespace CutoffMollifier

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Canonical smooth transition function -/

/-- The canonical infinitely differentiable transition function on `ℝ`, equal to `0` on `(-∞, 0]`
and `1` on `[1, ∞)`. -/
noncomputable def smoothTransition : ℝ → ℝ :=
  Real.smoothTransition

/-- Unapplied definitional equation for `smoothTransition`. -/
theorem smoothTransition_def : smoothTransition = Real.smoothTransition := by
  rfl

/-- Pointwise evaluation of `smoothTransition`. -/
@[simp, grind =]
theorem smoothTransition_apply (x : ℝ) : smoothTransition x = Real.smoothTransition x := by
  rfl

/-- `smoothTransition` vanishes on `(-∞, 0]`. -/
theorem smoothTransition_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothTransition x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

/-- `smoothTransition` equals `1` on `[1, ∞)`. -/
theorem smoothTransition_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothTransition x = 1 :=
  Real.smoothTransition.one_of_one_le hx

/-- `smoothTransition` vanishes at `0`. -/
theorem smoothTransition_zero : smoothTransition 0 = 0 :=
  Real.smoothTransition.zero

/-- `smoothTransition` equals `1` at `1`. -/
theorem smoothTransition_one : smoothTransition 1 = 1 :=
  Real.smoothTransition.one

/-- `smoothTransition` takes values in `[0, 1]`. -/
theorem smoothTransition_mem_Icc (x : ℝ) : smoothTransition x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

/-- On `(0, 1)`, `smoothTransition` takes values strictly inside `(0, 1)`. -/
theorem smoothTransition_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    smoothTransition x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.pos_of_pos hx0, Real.smoothTransition.lt_one_of_lt_one hx1⟩

/-- Reflection symmetry of `smoothTransition` about `1 / 2`. -/
theorem smoothTransition_one_sub (x : ℝ) : smoothTransition (1 - x) = 1 - smoothTransition x := by
  simp only [smoothTransition_apply, Real.smoothTransition, sub_sub_cancel]
  have hpos : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := Real.smoothTransition.pos_denom x
  have hne : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 := hpos.ne'
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  field_simp [hne]
  ring

/-- `smoothTransition` is monotone nondecreasing on `ℝ`. -/
theorem monotone_smoothTransition : Monotone smoothTransition :=
  Real.smoothTransition.monotone

/-- `smoothTransition` is `C^n` for every smoothness order `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_smoothTransition {n : ℕ∞} : ContDiff ℝ n smoothTransition :=
  Real.smoothTransition.contDiff

/-- `smoothTransition` is `C^∞`. -/
theorem contDiff_top_smoothTransition : ContDiff ℝ (⊤ : ℕ∞) smoothTransition :=
  contDiff_smoothTransition

/-- Every positive-order iterated derivative of `smoothTransition` vanishes on `(-∞, 0)`. -/
theorem iteratedDeriv_smoothTransition_eq_zero_of_neg {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x < 0) :
    iteratedDeriv k smoothTransition x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDeriv_succ']
  have h : deriv smoothTransition =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
    eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ Real.smoothTransition.deriv_of_neg ht
  rw [h.iteratedDeriv_eq m]
  simp [iteratedDeriv_const_zero]

/-- Every positive-order iterated derivative of `smoothTransition` vanishes on `(1, ∞)`. -/
theorem iteratedDeriv_smoothTransition_eq_zero_of_one_lt {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : 1 < x) : iteratedDeriv k smoothTransition x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDeriv_succ']
  have h : deriv smoothTransition =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ Real.smoothTransition.deriv_of_one_lt ht
  rw [h.iteratedDeriv_eq m]
  simp [iteratedDeriv_const_zero]

/-- By continuity, every positive-order iterated derivative of `smoothTransition` vanishes on
`(-∞, 0]`. -/
theorem iteratedDeriv_smoothTransition_eq_zero_of_nonpos {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ≤ 0) : iteratedDeriv k smoothTransition x = 0 := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact iteratedDeriv_smoothTransition_eq_zero_of_neg hk hlt
  · have hmem : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
      rw [closure_Iio]
      exact le_rfl
    have hclosed : IsClosed {t : ℝ | iteratedDeriv k smoothTransition t = 0} :=
      isClosed_eq (contDiff_top_smoothTransition.continuous_iteratedDeriv k (by simp))
        continuous_const
    exact closure_minimal (fun t ht ↦ iteratedDeriv_smoothTransition_eq_zero_of_neg hk ht)
      hclosed hmem

/-- By continuity, every positive-order iterated derivative of `smoothTransition` vanishes on
`[1, ∞)`. -/
theorem iteratedDeriv_smoothTransition_eq_zero_of_one_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : 1 ≤ x) : iteratedDeriv k smoothTransition x = 0 := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact iteratedDeriv_smoothTransition_eq_zero_of_one_lt hk hlt
  · have hmem : (1 : ℝ) ∈ closure (Set.Ioi (1 : ℝ)) := by
      rw [closure_Ioi]
      exact le_rfl
    have hclosed : IsClosed {t : ℝ | iteratedDeriv k smoothTransition t = 0} :=
      isClosed_eq (contDiff_top_smoothTransition.continuous_iteratedDeriv k (by simp))
        continuous_const
    exact closure_minimal (fun t ht ↦ iteratedDeriv_smoothTransition_eq_zero_of_one_lt hk ht)
      hclosed hmem

/-- Every positive-order iterated derivative of `smoothTransition` has compact support contained
in `[0, 1]`. -/
theorem hasCompactSupport_iteratedDeriv_smoothTransition {k : ℕ} (hk : 1 ≤ k) :
    HasCompactSupport (iteratedDeriv k smoothTransition) :=
  HasCompactSupport.intro isCompact_Icc fun _ hx ↦ by
    rcases not_and_or.1 hx with h | h
    · exact iteratedDeriv_smoothTransition_eq_zero_of_neg hk (not_le.1 h)
    · exact iteratedDeriv_smoothTransition_eq_zero_of_one_lt hk (not_le.1 h)

/-- Every iterated derivative of `smoothTransition` (of any order `k : ℕ`) is uniformly bounded on
`ℝ`. -/
theorem exists_iteratedDeriv_smoothTransition_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖iteratedDeriv k smoothTransition x‖ ≤ C := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero, Real.norm_eq_abs]
    exact Real.smoothTransition.abs_le_one x
  | succ m =>
    have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    obtain ⟨C, hC⟩ :=
      (contDiff_top_smoothTransition.continuous_iteratedDeriv (m + 1)
        (by simp)).bounded_above_of_compact_support
        (hasCompactSupport_iteratedDeriv_smoothTransition hk)
    exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The sharp uniform supremum bound on the `k`-th iterated derivative of `smoothTransition`. -/
noncomputable def smoothTransitionDerivBound (k : ℕ) : ℝ :=
  ⨆ x : ℝ, ‖iteratedDeriv k smoothTransition x‖

/-- Definitional equation for `smoothTransitionDerivBound`. -/
theorem smoothTransitionDerivBound_def (k : ℕ) :
    smoothTransitionDerivBound k = ⨆ x : ℝ, ‖iteratedDeriv k smoothTransition x‖ := by
  rfl

/-- `smoothTransitionDerivBound k` is nonnegative for every `k : ℕ`. -/
theorem smoothTransitionDerivBound_nonneg (k : ℕ) : 0 ≤ smoothTransitionDerivBound k :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Uniform pointwise bound on `‖iteratedDeriv k smoothTransition x‖`. -/
theorem norm_iteratedDeriv_smoothTransition_le (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k smoothTransition x‖ ≤ smoothTransitionDerivBound k := by
  obtain ⟨C, _, hC⟩ := exists_iteratedDeriv_smoothTransition_bound k
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖iteratedDeriv k smoothTransition t‖) :=
    ⟨C, by rintro _ ⟨t, rfl⟩; exact hC t⟩
  exact le_ciSup hbdd x

/-- Uniform bound on the first derivative of `smoothTransition`. -/
theorem norm_deriv_smoothTransition_le (x : ℝ) :
    ‖deriv smoothTransition x‖ ≤ smoothTransitionDerivBound 1 := by
  simpa [iteratedDeriv_one] using norm_iteratedDeriv_smoothTransition_le 1 x

/-- Uniform bound on the second derivative of `smoothTransition`. -/
theorem norm_deriv_deriv_smoothTransition_le (x : ℝ) :
    ‖deriv (deriv smoothTransition) x‖ ≤ smoothTransitionDerivBound 2 := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    norm_iteratedDeriv_smoothTransition_le 2 x

/-! ### Rescaled radial ball cutoff -/

section BallCutoffBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- Globally smooth radial cutoff equal to `1` on `Metric.closedBall 0 R₁` and supported in
`Metric.ball 0 R₂` whenever `0 ≤ R₁ < R₂`, defined using the quadratic radial profile
`x ↦ (R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)`. -/
noncomputable def ballRadialCutoff (R₁ R₂ : ℝ) (x : E) : ℝ :=
  smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))

/-- Unapplied definitional equation for `ballRadialCutoff`. -/
theorem ballRadialCutoff_def (R₁ R₂ : ℝ) :
    ballRadialCutoff (E := E) R₁ R₂ =
      fun x ↦ smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) := by
  rfl

/-- Pointwise evaluation of `ballRadialCutoff`. -/
@[simp, grind =]
theorem ballRadialCutoff_apply (R₁ R₂ : ℝ) (x : E) :
    ballRadialCutoff R₁ R₂ x = smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) := by
  rfl

private lemma sq_sub_sq_pos {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    0 < R₂ ^ 2 - R₁ ^ 2 := by
  have h1 : 0 < R₂ - R₁ := sub_pos.2 hR
  have h2 : 0 < R₂ + R₁ := by linarith
  nlinarith

/-- `ballRadialCutoff` takes values in `[0, 1]`. -/
theorem ballRadialCutoff_mem_Icc (R₁ R₂ : ℝ) (x : E) :
    ballRadialCutoff R₁ R₂ x ∈ Set.Icc (0 : ℝ) 1 :=
  smoothTransition_mem_Icc _

/-- `ballRadialCutoff` is everywhere nonnegative. -/
theorem ballRadialCutoff_nonneg (R₁ R₂ : ℝ) (x : E) : 0 ≤ ballRadialCutoff R₁ R₂ x :=
  (ballRadialCutoff_mem_Icc R₁ R₂ x).1

/-- `ballRadialCutoff` is everywhere at most `1`. -/
theorem ballRadialCutoff_le_one (R₁ R₂ : ℝ) (x : E) : ballRadialCutoff R₁ R₂ x ≤ 1 :=
  (ballRadialCutoff_mem_Icc R₁ R₂ x).2

/-- `ballRadialCutoff R₁ R₂` equals `1` on the closed ball of radius `R₁`. -/
theorem ballRadialCutoff_eq_one_of_mem_closedBall {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₁) : ballRadialCutoff R₁ R₂ x = 1 := by
  rw [ballRadialCutoff_apply]
  apply smoothTransition_eq_one_of_one_le
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
  rw [one_le_div hden]
  have hnx : ‖x‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hsq : ‖x‖ ^ 2 ≤ R₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hnx
  linarith

/-- `ballRadialCutoff R₁ R₂` vanishes outside the open ball of radius `R₂`. -/
theorem ballRadialCutoff_eq_zero_of_not_mem_ball {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    {x : E} (hx : x ∉ Metric.ball (0 : E) R₂) : ballRadialCutoff R₁ R₂ x = 0 := by
  rw [ballRadialCutoff_apply]
  apply smoothTransition_eq_zero_of_nonpos
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
  rw [div_nonpos_iff]
  right
  have hnx : R₂ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hsq : R₂ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith) hnx
  exact ⟨by linarith, hden.le⟩

/-- `ballRadialCutoff R₁ R₂` is strictly positive on the open ball of radius `R₂`. -/
theorem ballRadialCutoff_pos_of_mem_ball {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    {x : E} (hx : x ∈ Metric.ball (0 : E) R₂) : 0 < ballRadialCutoff R₁ R₂ x := by
  rw [ballRadialCutoff_apply, smoothTransition_apply]
  apply Real.smoothTransition.pos_of_pos
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
  have hnx : ‖x‖ < R₂ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hsq : ‖x‖ ^ 2 < R₂ ^ 2 := by nlinarith [norm_nonneg x]
  exact div_pos (sub_pos.2 hsq) hden

/-- The open support of `ballRadialCutoff R₁ R₂` is precisely `Metric.ball 0 R₂`. -/
theorem support_ballRadialCutoff {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    Function.support (ballRadialCutoff (E := E) R₁ R₂) = Metric.ball (0 : E) R₂ := by
  ext x
  simp only [Function.mem_support]
  constructor
  · intro hx
    by_contra hnot
    exact hx (ballRadialCutoff_eq_zero_of_not_mem_ball hR₁ hR hnot)
  · intro hx
    exact (ballRadialCutoff_pos_of_mem_ball hR₁ hR hx).ne'

/-- The closed support of `ballRadialCutoff R₁ R₂` is contained in `Metric.closedBall 0 R₂`. -/
theorem tsupport_ballRadialCutoff_subset {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    tsupport (ballRadialCutoff (E := E) R₁ R₂) ⊆ Metric.closedBall (0 : E) R₂ := by
  rw [tsupport, support_ballRadialCutoff hR₁ hR]
  exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall

/-- In finite-dimensional real normed spaces, `ballRadialCutoff R₁ R₂` has compact support. -/
theorem hasCompactSupport_ballRadialCutoff [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    HasCompactSupport (ballRadialCutoff (E := E) R₁ R₂) :=
  (isCompact_closedBall (0 : E) R₂).of_isClosed_subset
    (isClosed_tsupport (ballRadialCutoff (E := E) R₁ R₂))
    (tsupport_ballRadialCutoff_subset hR₁ hR)

/-- `ballRadialCutoff` is even. -/
theorem ballRadialCutoff_neg (R₁ R₂ : ℝ) (x : E) :
    ballRadialCutoff R₁ R₂ (-x) = ballRadialCutoff R₁ R₂ x := by
  simp [ballRadialCutoff_apply]

/-- `ballRadialCutoff` is invariant under every linear isometry equivalence of `E`. -/
theorem ballRadialCutoff_comp_linearIsometryEquiv [NormedSpace ℝ E] (R₁ R₂ : ℝ)
    (O : E ≃ₗᵢ[ℝ] E) (x : E) :
    ballRadialCutoff R₁ R₂ (O x) = ballRadialCutoff R₁ R₂ x := by
  simp [ballRadialCutoff_apply]

/-- `ballRadialCutoff R₁ R₂` is radially nonincreasing whenever `0 ≤ R₁ < R₂`. -/
theorem ballRadialCutoff_antitone_norm {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    ballRadialCutoff R₁ R₂ y ≤ ballRadialCutoff R₁ R₂ x := by
  rw [ballRadialCutoff_apply, ballRadialCutoff_apply]
  apply monotone_smoothTransition
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
  have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hxy
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- `ballRadialCutoff` is invariant under simultaneous positive dilation of radii and argument. -/
theorem ballRadialCutoff_scale [NormedSpace ℝ E] {R₁ R₂ lam : ℝ} (hlam : 0 < lam) (x : E) :
    ballRadialCutoff (lam * R₁) (lam * R₂) (lam • x) = ballRadialCutoff R₁ R₂ x := by
  rw [ballRadialCutoff_apply, ballRadialCutoff_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hlam]
  congr 1
  have hsq : lam ^ 2 ≠ 0 := (pow_pos hlam 2).ne'
  have hnum : (lam * R₂) ^ 2 - (lam * ‖x‖) ^ 2 = lam ^ 2 * (R₂ ^ 2 - ‖x‖ ^ 2) := by ring
  have hden : (lam * R₂) ^ 2 - (lam * R₁) ^ 2 = lam ^ 2 * (R₂ ^ 2 - R₁ ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hsq]

end BallCutoffBasic

/-! #### Smoothness and Fréchet derivative bounds for `ballRadialCutoff` -/

section BallCutoffCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ballRadialCutoff R₁ R₂` is `C^n` on all of `E` for every `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_ballRadialCutoff {n : ℕ∞} (R₁ R₂ : ℝ) :
    ContDiff ℝ n (ballRadialCutoff (E := E) R₁ R₂) := by
  rw [ballRadialCutoff_def]
  exact contDiff_smoothTransition.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

private lemma hasFDerivAt_radialQuad (R₁ R₂ : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (R₂ ^ 2 - ‖y‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
      ((-2 / (R₂ ^ 2 - R₁ ^ 2)) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E ↦ R₂ ^ 2 - ‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
    h1.const_sub (R₂ ^ 2)
  have h3 := h2.mul_const (R₂ ^ 2 - R₁ ^ 2)⁻¹
  convert h3 using 1
  · ext y
    exact div_eq_mul_inv _ _
  · ext v
    simp [div_eq_mul_inv]
    ring

/-- Exact Fréchet derivative of `ballRadialCutoff R₁ R₂` at any `x : E`. -/
theorem hasFDerivAt_ballRadialCutoff (R₁ R₂ : ℝ) (x : E) :
    HasFDerivAt (ballRadialCutoff R₁ R₂)
      ((deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
        (-2 / (R₂ ^ 2 - R₁ ^ 2))) • innerSL ℝ x) x := by
  rw [ballRadialCutoff_def, smoothTransition_def]
  have hq := hasFDerivAt_radialQuad R₁ R₂ x
  have hcomp := hq.smoothTransition
  convert hcomp using 1
  rw [smul_smul]

/-- Explicit formula for `fderiv ℝ (ballRadialCutoff R₁ R₂) x`. -/
theorem fderiv_ballRadialCutoff_eq (R₁ R₂ : ℝ) (x : E) :
    fderiv ℝ (ballRadialCutoff R₁ R₂) x =
      (deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
        (-2 / (R₂ ^ 2 - R₁ ^ 2))) • innerSL ℝ x :=
  (hasFDerivAt_ballRadialCutoff R₁ R₂ x).fderiv

/-- The first Fréchet derivative of `ballRadialCutoff R₁ R₂` vanishes on `Metric.closedBall 0 R₁`.
-/
theorem fderiv_ballRadialCutoff_eq_zero_of_mem_closedBall {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₁) :
    fderiv ℝ (ballRadialCutoff R₁ R₂) x = 0 := by
  rw [fderiv_ballRadialCutoff_eq]
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
  have hnx : ‖x‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hsq : ‖x‖ ^ 2 ≤ R₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hnx
  have hq : 1 ≤ (R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) :=
    (one_le_div hden).2 (by linarith)
  have hd : deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) = 0 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_smoothTransition_eq_zero_of_one_le le_rfl hq
  simp [hd]

/-- The first Fréchet derivative of `ballRadialCutoff R₁ R₂` vanishes outside `Metric.ball 0 R₂`.
-/
theorem fderiv_ballRadialCutoff_eq_zero_of_not_mem_ball {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    {x : E} (hx : x ∉ Metric.ball (0 : E) R₂) :
    fderiv ℝ (ballRadialCutoff R₁ R₂) x = 0 := by
  rw [fderiv_ballRadialCutoff_eq]
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
  have hnx : R₂ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hsq : R₂ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith) hnx
  have hq : (R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hd : deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) = 0 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_smoothTransition_eq_zero_of_nonpos le_rfl hq
  simp [hd]

/-- Exact first-order Fréchet derivative scaling bound for `ballRadialCutoff R₁ R₂`, valid for all
`0 ≤ R₁ < R₂` and all `x : E`. -/
theorem norm_fderiv_ballRadialCutoff_le {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) (x : E) :
    ‖fderiv ℝ (ballRadialCutoff R₁ R₂) x‖ ≤
      (2 * smoothTransitionDerivBound 1) / (R₂ - R₁) := by
  have hM1 : 0 ≤ smoothTransitionDerivBound 1 := smoothTransitionDerivBound_nonneg 1
  have hsub : 0 < R₂ - R₁ := sub_pos.2 hR
  rcases le_or_gt R₂ ‖x‖ with hx | hx
  · have hnot : x ∉ Metric.ball (0 : E) R₂ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [fderiv_ballRadialCutoff_eq_zero_of_not_mem_ball hR₁ hR hnot, norm_zero]
    positivity
  · rw [fderiv_ballRadialCutoff_eq]
    set q := (R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)
    have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
    have hinner : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
      simpa [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm x v
    have hnorm : ‖(deriv smoothTransition q * (-2 / (R₂ ^ 2 - R₁ ^ 2))) • innerSL ℝ x‖ ≤
        smoothTransitionDerivBound 1 * (2 / (R₂ ^ 2 - R₁ ^ 2)) * ‖x‖ := by
      rw [norm_smul, norm_mul]
      have hconst : ‖(-2 : ℝ) / (R₂ ^ 2 - R₁ ^ 2)‖ = 2 / (R₂ ^ 2 - R₁ ^ 2) := by
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos two_pos, abs_of_pos hden]
      rw [hconst]
      have h1 : ‖deriv smoothTransition q‖ ≤ smoothTransitionDerivBound 1 :=
        norm_deriv_smoothTransition_le q
      have h2 : 0 ≤ 2 / (R₂ ^ 2 - R₁ ^ 2) := by positivity
      gcongr
    have hfac : (2 / (R₂ ^ 2 - R₁ ^ 2)) * ‖x‖ ≤ 2 / (R₂ - R₁) := by
      have hR2 : 0 < R₂ := by linarith
      have hprod : (R₂ - R₁) * R₂ ≤ R₂ ^ 2 - R₁ ^ 2 := by nlinarith
      have h1 : (2 / (R₂ ^ 2 - R₁ ^ 2)) * ‖x‖ ≤ 2 * R₂ / (R₂ ^ 2 - R₁ ^ 2) := by
        rw [div_mul_eq_mul_div]
        gcongr
      have h2 : 2 * R₂ / (R₂ ^ 2 - R₁ ^ 2) ≤ 2 * R₂ / ((R₂ - R₁) * R₂) := by gcongr
      have h3 : 2 * R₂ / ((R₂ - R₁) * R₂) = 2 / (R₂ - R₁) := by
        field_simp [hR2.ne', hsub.ne']
      linarith
    have hmul : smoothTransitionDerivBound 1 * ((2 / (R₂ ^ 2 - R₁ ^ 2)) * ‖x‖) ≤
        smoothTransitionDerivBound 1 * (2 / (R₂ - R₁)) := by gcongr
    have hring : smoothTransitionDerivBound 1 * (2 / (R₂ - R₁)) =
        (2 * smoothTransitionDerivBound 1) / (R₂ - R₁) := by ring
    linarith [hnorm, hmul, hring]

/-- Exact gradient of `ballRadialCutoff R₁ R₂` in a complete real inner product space. -/
theorem hasGradientAt_ballRadialCutoff [CompleteSpace E] (R₁ R₂ : ℝ) (x : E) :
    HasGradientAt (ballRadialCutoff R₁ R₂)
      ((deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
        (-2 / (R₂ ^ 2 - R₁ ^ 2))) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := hasFDerivAt_ballRadialCutoff R₁ R₂ x
  convert h using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Exact gradient norm scaling bound for `ballRadialCutoff R₁ R₂`. -/
theorem norm_gradient_ballRadialCutoff_le [CompleteSpace E] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) (x : E) :
    ‖gradient (ballRadialCutoff R₁ R₂) x‖ ≤
      (2 * smoothTransitionDerivBound 1) / (R₂ - R₁) := by
  have hgrad := (hasGradientAt_ballRadialCutoff R₁ R₂ x).gradient
  have hf := hasFDerivAt_ballRadialCutoff R₁ R₂ x
  have hnorm : ‖gradient (ballRadialCutoff R₁ R₂) x‖ = ‖fderiv ℝ (ballRadialCutoff R₁ R₂) x‖ := by
    rw [hf.fderiv, hgrad]
    have hdual : (InnerProductSpace.toDual ℝ E)
        ((deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
          (-2 / (R₂ ^ 2 - R₁ ^ 2))) • x) =
        (deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
          (-2 / (R₂ ^ 2 - R₁ ^ 2))) • innerSL ℝ x := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [← hdual, LinearIsometryEquiv.norm_map]
  rw [hnorm]
  exact norm_fderiv_ballRadialCutoff_le hR₁ hR x

private noncomputable def innerBL : E →L[ℝ] E →L[ℝ] ℝ where
  toFun x := innerSL ℝ x
  map_add' x y := map_add (innerSL ℝ) x y
  map_smul' c x := by
    ext v
    simp [innerSL_apply_apply]
  cont := (innerSL ℝ (E := E)).continuous

private lemma hasFDerivAt_fderiv_ballRadialCutoff (R₁ R₂ : ℝ) (x : E) :
    HasFDerivAt (fderiv ℝ (ballRadialCutoff R₁ R₂))
      ((((deriv (deriv smoothTransition) ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
            (4 / (R₂ ^ 2 - R₁ ^ 2) ^ 2)) • innerSL ℝ x).smulRight (innerSL ℝ x)) +
        (deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
          (-2 / (R₂ ^ 2 - R₁ ^ 2))) • (innerBL (E := E))) x := by
  have hfn : fderiv ℝ (ballRadialCutoff R₁ R₂) =
      fun y : E ↦ (deriv smoothTransition ((R₂ ^ 2 - ‖y‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
        (-2 / (R₂ ^ 2 - R₁ ^ 2))) • (innerBL (E := E) y) := by
    ext y v
    rw [fderiv_ballRadialCutoff_eq]
    rfl
  rw [hfn]
  have hq : HasFDerivAt (fun y : E ↦ (R₂ ^ 2 - ‖y‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
      ((-2 / (R₂ ^ 2 - R₁ ^ 2)) • innerSL ℝ x) x := hasFDerivAt_radialQuad R₁ R₂ x
  have hd_diff : DifferentiableAt ℝ (deriv smoothTransition)
      ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) :=
    ((contDiff_top_smoothTransition.iterate_deriv 1).differentiable (by simp)).differentiableAt
  have hd_comp : HasFDerivAt
      (fun y : E ↦ deriv smoothTransition ((R₂ ^ 2 - ‖y‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)))
      ((deriv (deriv smoothTransition) ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
        (-2 / (R₂ ^ 2 - R₁ ^ 2))) • innerSL ℝ x) x := by
    have hc := hd_diff.hasDerivAt.comp_hasFDerivAt x hq
    rw [smul_smul] at hc
    exact hc
  have ha : HasFDerivAt
      (fun y : E ↦ deriv smoothTransition ((R₂ ^ 2 - ‖y‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
        (-2 / (R₂ ^ 2 - R₁ ^ 2)))
      ((deriv (deriv smoothTransition) ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
        (4 / (R₂ ^ 2 - R₁ ^ 2) ^ 2)) • innerSL ℝ x) x := by
    have hm := hd_comp.mul_const (-2 / (R₂ ^ 2 - R₁ ^ 2))
    rw [smul_smul] at hm
    have h4 : (-2 / (R₂ ^ 2 - R₁ ^ 2)) *
        (deriv (deriv smoothTransition) ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
          (-2 / (R₂ ^ 2 - R₁ ^ 2))) =
        deriv (deriv smoothTransition) ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
          (4 / (R₂ ^ 2 - R₁ ^ 2) ^ 2) := by
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    rw [h4] at hm
    exact hm
  have hL : HasFDerivAt (fun y : E ↦ innerBL y) (innerBL (E := E)) x :=
    (innerBL (E := E)).hasFDerivAt
  have hsmul := ha.smul hL
  convert hsmul using 1
  rw [add_comm]
  rfl

/-- Explicit bilinear formula for the second Fréchet derivative of `ballRadialCutoff R₁ R₂`. -/
theorem iteratedFDeriv_two_ballRadialCutoff_apply (R₁ R₂ : ℝ) (x : E) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (ballRadialCutoff R₁ R₂) x m =
      deriv (deriv smoothTransition) ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
          (4 / (R₂ ^ 2 - R₁ ^ 2) ^ 2) * ⟪x, m 0⟫ * ⟪x, m 1⟫ +
        deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) *
          (-2 / (R₂ ^ 2 - R₁ ^ 2)) * ⟪m 0, m 1⟫ := by
  rw [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_ballRadialCutoff R₁ R₂ x).fderiv]
  simp [innerBL, innerSL_apply_apply]

/-- The second Fréchet derivative of `ballRadialCutoff R₁ R₂` vanishes on `Metric.closedBall 0 R₁`.
-/
theorem iteratedFDeriv_two_ballRadialCutoff_eq_zero_of_mem_closedBall {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) {x : E} (hx : x ∈ Metric.closedBall (0 : E) R₁) :
    iteratedFDeriv ℝ 2 (ballRadialCutoff R₁ R₂) x = 0 := by
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
  have hnx : ‖x‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hsq : ‖x‖ ^ 2 ≤ R₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hnx
  have hq : 1 ≤ (R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) :=
    (one_le_div hden).2 (by linarith)
  have hd1 : deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) = 0 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_smoothTransition_eq_zero_of_one_le le_rfl hq
  have hd2 : deriv (deriv smoothTransition) ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) = 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      iteratedDeriv_smoothTransition_eq_zero_of_one_le (by omega : 1 ≤ 2) hq
  ext m
  rw [iteratedFDeriv_two_ballRadialCutoff_apply]
  simp [hd1, hd2]

/-- The second Fréchet derivative of `ballRadialCutoff R₁ R₂` vanishes outside `Metric.ball 0 R₂`.
-/
theorem iteratedFDeriv_two_ballRadialCutoff_eq_zero_of_not_mem_ball {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) {x : E} (hx : x ∉ Metric.ball (0 : E) R₂) :
    iteratedFDeriv ℝ 2 (ballRadialCutoff R₁ R₂) x = 0 := by
  have hden : 0 < R₂ ^ 2 - R₁ ^ 2 := sq_sub_sq_pos hR₁ hR
  have hnx : R₂ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hsq : R₂ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith) hnx
  have hq : (R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hd1 : deriv smoothTransition ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) = 0 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_smoothTransition_eq_zero_of_nonpos le_rfl hq
  have hd2 : deriv (deriv smoothTransition) ((R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) = 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      iteratedDeriv_smoothTransition_eq_zero_of_nonpos (by omega : 1 ≤ 2) hq
  ext m
  rw [iteratedFDeriv_two_ballRadialCutoff_apply]
  simp [hd1, hd2]

/-- Exact second-order Fréchet derivative scaling bound for `ballRadialCutoff R₁ R₂`, valid for
all `0 ≤ R₁ < R₂` and all `x : E`. -/
theorem norm_iteratedFDeriv_two_ballRadialCutoff_le {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (x : E) :
    ‖iteratedFDeriv ℝ 2 (ballRadialCutoff R₁ R₂) x‖ ≤
      (4 * smoothTransitionDerivBound 2 + 2 * smoothTransitionDerivBound 1) / (R₂ - R₁) ^ 2 := by
  have hM1 : 0 ≤ smoothTransitionDerivBound 1 := smoothTransitionDerivBound_nonneg 1
  have hM2 : 0 ≤ smoothTransitionDerivBound 2 := smoothTransitionDerivBound_nonneg 2
  have hsub : 0 < R₂ - R₁ := sub_pos.2 hR
  have hC : 0 ≤ (4 * smoothTransitionDerivBound 2 + 2 * smoothTransitionDerivBound 1) /
      (R₂ - R₁) ^ 2 := by positivity
  rcases le_or_gt R₂ ‖x‖ with hx | hx
  · have hnot : x ∉ Metric.ball (0 : E) R₂ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [iteratedFDeriv_two_ballRadialCutoff_eq_zero_of_not_mem_ball hR₁ hR hnot, norm_zero]
    exact hC
  · refine ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_
    rw [iteratedFDeriv_two_ballRadialCutoff_apply]
    set q := (R₂ ^ 2 - ‖x‖ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)
    set d := R₂ ^ 2 - R₁ ^ 2
    have hden : 0 < d := sq_sub_sq_pos hR₁ hR
    have hprod : ∏ i : Fin 2, ‖m i‖ = ‖m 0‖ * ‖m 1‖ := by simp [Fin.prod_univ_two]
    rw [hprod]
    have htri : ‖deriv (deriv smoothTransition) q * (4 / d ^ 2) * ⟪x, m 0⟫ * ⟪x, m 1⟫ +
        deriv smoothTransition q * (-2 / d) * ⟪m 0, m 1⟫‖ ≤
        |deriv (deriv smoothTransition) q| * (4 / d ^ 2) * (‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖)) +
        |deriv smoothTransition q| * (2 / d) * (‖m 0‖ * ‖m 1‖) := by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (pow_pos hden 2)]
        have hcs0 : |⟪x, m 0⟫| ≤ ‖x‖ * ‖m 0‖ := abs_real_inner_le_norm x (m 0)
        have hcs1 : |⟪x, m 1⟫| ≤ ‖x‖ * ‖m 1‖ := abs_real_inner_le_norm x (m 1)
        have hcs : |⟪x, m 0⟫| * |⟪x, m 1⟫| ≤ ‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖) := by
          calc |⟪x, m 0⟫| * |⟪x, m 1⟫|
              ≤ (‖x‖ * ‖m 0‖) * (‖x‖ * ‖m 1‖) := by gcongr
            _ = ‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖) := by ring
        calc |deriv (deriv smoothTransition) q| * (4 / d ^ 2) * |⟪x, m 0⟫| * |⟪x, m 1⟫|
            = |deriv (deriv smoothTransition) q| * (4 / d ^ 2) *
                (|⟪x, m 0⟫| * |⟪x, m 1⟫|) := by ring
          _ ≤ |deriv (deriv smoothTransition) q| * (4 / d ^ 2) *
                (‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖)) := by gcongr
      · have h2d : |(-2 : ℝ) / d| = 2 / d := by
          rw [abs_div, abs_neg, abs_of_pos two_pos, abs_of_pos hden]
        rw [abs_mul, abs_mul, h2d]
        have hcs : |⟪m 0, m 1⟫| ≤ ‖m 0‖ * ‖m 1‖ := abs_real_inner_le_norm (m 0) (m 1)
        gcongr
    have hd1 : |deriv smoothTransition q| ≤ smoothTransitionDerivBound 1 := by
      simpa [Real.norm_eq_abs] using norm_deriv_smoothTransition_le q
    have hd2 : |deriv (deriv smoothTransition) q| ≤ smoothTransitionDerivBound 2 := by
      simpa [Real.norm_eq_abs] using norm_deriv_deriv_smoothTransition_le q
    have hR2 : 0 < R₂ := by linarith
    have hx_le : ‖x‖ ^ 2 / d ^ 2 ≤ 1 / (R₂ - R₁) ^ 2 := by
      have h1 : ‖x‖ / d ≤ 1 / (R₂ - R₁) := by
        have hpd : (R₂ - R₁) * R₂ ≤ d := by dsimp [d]; nlinarith
        calc ‖x‖ / d ≤ R₂ / d := by gcongr
          _ ≤ R₂ / ((R₂ - R₁) * R₂) := by gcongr
          _ = 1 / (R₂ - R₁) := by field_simp [hR2.ne', hsub.ne']
      have h2 : (‖x‖ / d) ^ 2 ≤ (1 / (R₂ - R₁)) ^ 2 :=
        sq_le_sq' (by linarith [div_nonneg (norm_nonneg x) hden.le, div_nonneg zero_le_one hsub.le])
          h1
      simpa [div_pow] using h2
    have hinv : 1 / d ≤ 1 / (R₂ - R₁) ^ 2 := by
      have hle : (R₂ - R₁) ^ 2 ≤ d := by dsimp [d]; nlinarith
      exact one_div_le_one_div_of_le (pow_pos hsub 2) hle
    have hterm1 : |deriv (deriv smoothTransition) q| * (4 / d ^ 2) *
        (‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖)) ≤
        (4 * smoothTransitionDerivBound 2 / (R₂ - R₁) ^ 2) * (‖m 0‖ * ‖m 1‖) := by
      have hmul : 4 * (‖x‖ ^ 2 / d ^ 2) ≤ 4 * (1 / (R₂ - R₁) ^ 2) := by gcongr
      calc |deriv (deriv smoothTransition) q| * (4 / d ^ 2) * (‖x‖ ^ 2 * (‖m 0‖ * ‖m 1‖))
          = |deriv (deriv smoothTransition) q| * (4 * (‖x‖ ^ 2 / d ^ 2)) *
              (‖m 0‖ * ‖m 1‖) := by ring
        _ ≤ smoothTransitionDerivBound 2 * (4 * (1 / (R₂ - R₁) ^ 2)) *
              (‖m 0‖ * ‖m 1‖) := by gcongr
        _ = (4 * smoothTransitionDerivBound 2 / (R₂ - R₁) ^ 2) * (‖m 0‖ * ‖m 1‖) := by ring
    have hterm2 : |deriv smoothTransition q| * (2 / d) * (‖m 0‖ * ‖m 1‖) ≤
        (2 * smoothTransitionDerivBound 1 / (R₂ - R₁) ^ 2) * (‖m 0‖ * ‖m 1‖) := by
      have hmul : 2 * (1 / d) ≤ 2 * (1 / (R₂ - R₁) ^ 2) := by gcongr
      calc |deriv smoothTransition q| * (2 / d) * (‖m 0‖ * ‖m 1‖)
          = |deriv smoothTransition q| * (2 * (1 / d)) * (‖m 0‖ * ‖m 1‖) := by ring
        _ ≤ smoothTransitionDerivBound 1 * (2 * (1 / (R₂ - R₁) ^ 2)) *
              (‖m 0‖ * ‖m 1‖) := by gcongr
        _ = (2 * smoothTransitionDerivBound 1 / (R₂ - R₁) ^ 2) * (‖m 0‖ * ‖m 1‖) := by ring
    calc ‖deriv (deriv smoothTransition) q * (4 / d ^ 2) * ⟪x, m 0⟫ * ⟪x, m 1⟫ +
            deriv smoothTransition q * (-2 / d) * ⟪m 0, m 1⟫‖
        ≤ (4 * smoothTransitionDerivBound 2 / (R₂ - R₁) ^ 2) * (‖m 0‖ * ‖m 1‖) +
            (2 * smoothTransitionDerivBound 1 / (R₂ - R₁) ^ 2) * (‖m 0‖ * ‖m 1‖) :=
          htri.trans (add_le_add hterm1 hterm2)
      _ = ((4 * smoothTransitionDerivBound 2 + 2 * smoothTransitionDerivBound 1) /
            (R₂ - R₁) ^ 2) * (‖m 0‖ * ‖m 1‖) := by ring

end BallCutoffCalculus

/-- Existence of a universal constant (independent of the inner product space `E`, radii `R₁, R₂`,
and point `x`) bounding `‖fderiv ℝ (ballRadialCutoff R₁ R₂) x‖` by `C / (R₂ - R₁)`. -/
theorem exists_fderiv_bound_ballRadialCutoff.{u} :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {R₁ R₂ : ℝ}, 0 ≤ R₁ → R₁ < R₂ → ∀ x : E,
          ‖fderiv ℝ (ballRadialCutoff R₁ R₂) x‖ ≤ C / (R₂ - R₁) :=
  ⟨2 * smoothTransitionDerivBound 1,
    mul_nonneg zero_le_two (smoothTransitionDerivBound_nonneg 1),
    fun hR₁ hR x ↦ norm_fderiv_ballRadialCutoff_le hR₁ hR x⟩

/-- Existence of a universal constant (independent of the inner product space `E`, radii `R₁, R₂`,
and point `x`) bounding `‖iteratedFDeriv ℝ 2 (ballRadialCutoff R₁ R₂) x‖` by `C / (R₂ - R₁) ^ 2`.
-/
theorem exists_iteratedFDeriv_two_bound_ballRadialCutoff.{u} :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {R₁ R₂ : ℝ}, 0 ≤ R₁ → R₁ < R₂ → ∀ x : E,
          ‖iteratedFDeriv ℝ 2 (ballRadialCutoff R₁ R₂) x‖ ≤ C / (R₂ - R₁) ^ 2 :=
  ⟨4 * smoothTransitionDerivBound 2 + 2 * smoothTransitionDerivBound 1,
    by positivity [smoothTransitionDerivBound_nonneg 1, smoothTransitionDerivBound_nonneg 2],
    fun hR₁ hR x ↦ norm_iteratedFDeriv_two_ballRadialCutoff_le hR₁ hR x⟩

/-! ### Annular radial cutoff and dyadic Littlewood--Paley partitions of unity -/

section AnnularCutoffBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- Globally smooth radial annular cutoff equal to `1` on `{x | r₂ ≤ ‖x‖ ∧ ‖x‖ ≤ R₁}` and
vanishing outside `{x | r₁ < ‖x‖ ∧ ‖x‖ < R₂}` whenever `0 ≤ r₁ < r₂ ≤ R₁ < R₂`. -/
noncomputable def annularRadialCutoff (r₁ r₂ R₁ R₂ : ℝ) (x : E) : ℝ :=
  ballRadialCutoff R₁ R₂ x - ballRadialCutoff r₁ r₂ x

/-- Unapplied definitional equation for `annularRadialCutoff`. -/
theorem annularRadialCutoff_def (r₁ r₂ R₁ R₂ : ℝ) :
    annularRadialCutoff (E := E) r₁ r₂ R₁ R₂ =
      fun x ↦ ballRadialCutoff R₁ R₂ x - ballRadialCutoff r₁ r₂ x := by
  rfl

/-- Pointwise evaluation of `annularRadialCutoff`. -/
@[simp, grind =]
theorem annularRadialCutoff_apply (r₁ r₂ R₁ R₂ : ℝ) (x : E) :
    annularRadialCutoff r₁ r₂ R₁ R₂ x =
      ballRadialCutoff R₁ R₂ x - ballRadialCutoff r₁ r₂ x := by
  rfl

/-- `annularRadialCutoff` is nonnegative whenever `0 ≤ r₁ < r₂ ≤ R₁ < R₂`. -/
theorem annularRadialCutoff_nonneg {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) (x : E) :
    0 ≤ annularRadialCutoff r₁ r₂ R₁ R₂ x := by
  rw [annularRadialCutoff_apply, sub_nonneg]
  rcases le_or_gt ‖x‖ R₁ with hx | hx
  · have hmem : x ∈ Metric.closedBall (0 : E) R₁ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [ballRadialCutoff_eq_one_of_mem_closedBall (by linarith) hR hmem]
    exact ballRadialCutoff_le_one r₁ r₂ x
  · have hnot : x ∉ Metric.ball (0 : E) r₂ := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt]
      linarith
    rw [ballRadialCutoff_eq_zero_of_not_mem_ball hr₁ hr hnot]
    exact ballRadialCutoff_nonneg R₁ R₂ x

/-- `annularRadialCutoff` is everywhere at most `1`. -/
theorem annularRadialCutoff_le_one (r₁ r₂ R₁ R₂ : ℝ) (x : E) :
    annularRadialCutoff r₁ r₂ R₁ R₂ x ≤ 1 := by
  rw [annularRadialCutoff_apply]
  linarith [ballRadialCutoff_le_one R₁ R₂ x, ballRadialCutoff_nonneg r₁ r₂ x]

/-- `annularRadialCutoff` takes values in `[0, 1]` whenever `0 ≤ r₁ < r₂ ≤ R₁ < R₂`. -/
theorem annularRadialCutoff_mem_Icc {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) (x : E) :
    annularRadialCutoff r₁ r₂ R₁ R₂ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨annularRadialCutoff_nonneg hr₁ hr hmid hR x, annularRadialCutoff_le_one r₁ r₂ R₁ R₂ x⟩

/-- `annularRadialCutoff` vanishes inside the inner closed ball `‖x‖ ≤ r₁`. -/
theorem annularRadialCutoff_eq_zero_of_le_norm_inner {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r₂) (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) {x : E} (hx : ‖x‖ ≤ r₁) :
    annularRadialCutoff r₁ r₂ R₁ R₂ x = 0 := by
  rw [annularRadialCutoff_apply]
  have h1 : x ∈ Metric.closedBall (0 : E) R₁ := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  have h2 : x ∈ Metric.closedBall (0 : E) r₁ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rw [ballRadialCutoff_eq_one_of_mem_closedBall (by linarith) hR h1,
    ballRadialCutoff_eq_one_of_mem_closedBall hr₁ hr h2, sub_self]

/-- `annularRadialCutoff` vanishes outside the outer open ball `R₂ ≤ ‖x‖`. -/
theorem annularRadialCutoff_eq_zero_of_outer_le_norm {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r₂) (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) {x : E} (hx : R₂ ≤ ‖x‖) :
    annularRadialCutoff r₁ r₂ R₁ R₂ x = 0 := by
  rw [annularRadialCutoff_apply]
  have h1 : x ∉ Metric.ball (0 : E) R₂ := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  have h2 : x ∉ Metric.ball (0 : E) r₂ := by
    simp only [Metric.mem_ball, dist_zero_right, not_lt]
    linarith
  rw [ballRadialCutoff_eq_zero_of_not_mem_ball (by linarith) hR h1,
    ballRadialCutoff_eq_zero_of_not_mem_ball hr₁ hr h2, sub_self]

/-- `annularRadialCutoff` equals `1` on the closed annulus `r₂ ≤ ‖x‖ ≤ R₁`. -/
theorem annularRadialCutoff_eq_one_of_mem_annulus {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r₂) (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) {x : E} (hx1 : r₂ ≤ ‖x‖) (hx2 : ‖x‖ ≤ R₁) :
    annularRadialCutoff r₁ r₂ R₁ R₂ x = 1 := by
  rw [annularRadialCutoff_apply]
  have h1 : x ∈ Metric.closedBall (0 : E) R₁ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx2
  have h2 : x ∉ Metric.ball (0 : E) r₂ := by
    simpa [Metric.mem_ball, dist_zero_right] using hx1
  rw [ballRadialCutoff_eq_one_of_mem_closedBall (by linarith) hR h1,
    ballRadialCutoff_eq_zero_of_not_mem_ball hr₁ hr h2, sub_zero]

/-- The closed support of `annularRadialCutoff` lies in `{x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂}`. -/
theorem tsupport_annularRadialCutoff_subset {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) :
    tsupport (annularRadialCutoff (E := E) r₁ r₂ R₁ R₂) ⊆ {x : E | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} := by
  have hsupp : Function.support (annularRadialCutoff (E := E) r₁ r₂ R₁ R₂) ⊆
      {x : E | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} := by
    intro x hx
    rw [Function.mem_support] at hx
    constructor
    · by_contra hlt
      exact hx (annularRadialCutoff_eq_zero_of_le_norm_inner hr₁ hr hmid hR (le_of_not_ge hlt))
    · by_contra hlt
      exact hx (annularRadialCutoff_eq_zero_of_outer_le_norm hr₁ hr hmid hR (le_of_not_ge hlt))
  have hclosed : IsClosed {x : E | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact closure_minimal hsupp hclosed

/-- In finite-dimensional real normed spaces, `annularRadialCutoff` has compact support. -/
theorem hasCompactSupport_annularRadialCutoff [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) :
    HasCompactSupport (annularRadialCutoff (E := E) r₁ r₂ R₁ R₂) := by
  rw [annularRadialCutoff_def]
  exact (hasCompactSupport_ballRadialCutoff (by linarith) hR).sub
    (hasCompactSupport_ballRadialCutoff hr₁ hr)

/-- `annularRadialCutoff` is invariant under every linear isometry equivalence of `E`. -/
theorem annularRadialCutoff_comp_linearIsometryEquiv [NormedSpace ℝ E] (r₁ r₂ R₁ R₂ : ℝ)
    (O : E ≃ₗᵢ[ℝ] E) (x : E) :
    annularRadialCutoff r₁ r₂ R₁ R₂ (O x) = annularRadialCutoff r₁ r₂ R₁ R₂ x := by
  simp only [annularRadialCutoff_apply, ballRadialCutoff_comp_linearIsometryEquiv]

/-- `annularRadialCutoff` is invariant under simultaneous positive dilation of radii and argument.
-/
theorem annularRadialCutoff_scale [NormedSpace ℝ E] {r₁ r₂ R₁ R₂ lam : ℝ} (hlam : 0 < lam)
    (x : E) :
    annularRadialCutoff (lam * r₁) (lam * r₂) (lam * R₁) (lam * R₂) (lam • x) =
      annularRadialCutoff r₁ r₂ R₁ R₂ x := by
  simp only [annularRadialCutoff_apply, ballRadialCutoff_scale hlam]

/-- Inhomogeneous dyadic Littlewood--Paley telescoping identity for a low-frequency ball cutoff
plus `N` consecutive dyadic annular cutoffs. -/
theorem dyadic_ballRadialCutoff_add_sum_annular (R : ℝ) (N : ℕ) (x : E) :
    ballRadialCutoff R (2 * R) x +
        ∑ j ∈ Finset.range N,
          annularRadialCutoff (2 ^ j * R) (2 ^ (j + 1) * R)
            (2 ^ (j + 1) * R) (2 ^ (j + 2) * R) x =
      ballRadialCutoff (2 ^ N * R) (2 ^ (N + 1) * R) x := by
  let f : ℕ → ℝ := fun j ↦ ballRadialCutoff (2 ^ j * R) (2 ^ (j + 1) * R) x
  have hsum :
      ∑ j ∈ Finset.range N,
          annularRadialCutoff (2 ^ j * R) (2 ^ (j + 1) * R)
            (2 ^ (j + 1) * R) (2 ^ (j + 2) * R) x =
        f N - f 0 := by
    have hterm : ∀ j,
        annularRadialCutoff (2 ^ j * R) (2 ^ (j + 1) * R)
          (2 ^ (j + 1) * R) (2 ^ (j + 2) * R) x = f (j + 1) - f j := fun _ ↦ by
      rw [annularRadialCutoff_apply]
    simp_rw [hterm]
    exact Finset.sum_range_sub f N
  rw [hsum]
  have hf0 : f 0 = ballRadialCutoff R (2 * R) x := by simp [f]
  linarith

/-- On the closed ball `‖x‖ ≤ 2 ^ N * R`, the inhomogeneous dyadic Littlewood--Paley sum equals
`1`. -/
theorem dyadic_ballRadialCutoff_add_sum_annular_eq_one {R : ℝ} (hR : 0 < R) (N : ℕ) {x : E}
    (hx : ‖x‖ ≤ 2 ^ N * R) :
    ballRadialCutoff R (2 * R) x +
        ∑ j ∈ Finset.range N,
          annularRadialCutoff (2 ^ j * R) (2 ^ (j + 1) * R)
            (2 ^ (j + 1) * R) (2 ^ (j + 2) * R) x = 1 := by
  rw [dyadic_ballRadialCutoff_add_sum_annular]
  have h1 : 0 ≤ (2 : ℝ) ^ N * R := by positivity
  have h2 : (2 : ℝ) ^ N * R < (2 : ℝ) ^ (N + 1) * R := by
    rw [pow_succ]
    have hpow : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith
  have hmem : x ∈ Metric.closedBall (0 : E) (2 ^ N * R) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  exact ballRadialCutoff_eq_one_of_mem_closedBall h1 h2 hmem

/-- Homogeneous dyadic Littlewood--Paley telescoping identity over an integer interval
`Finset.Ico a b`. -/
theorem dyadic_sum_annular_Ico {a b : ℤ} (hab : a ≤ b) (x : E) :
    ∑ j ∈ Finset.Ico a b,
        annularRadialCutoff ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))
          ((2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 2)) x =
      ballRadialCutoff ((2 : ℝ) ^ b) ((2 : ℝ) ^ (b + 1)) x -
        ballRadialCutoff ((2 : ℝ) ^ a) ((2 : ℝ) ^ (a + 1)) x := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le hab
  induction n with
  | zero => simp
  | succ k ih =>
    have hle : a ≤ a + (k : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg k)
    have hsucc : a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 := by push_cast; ring
    have hIco : Finset.Ico a ((a + (k : ℤ)) + 1) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + (k : ℤ) ∉ Finset.Ico a (a + (k : ℤ)) := by
      simp
    rw [hsucc, hIco, Finset.sum_insert hnotmem, ih hle]
    simp only [annularRadialCutoff_apply]
    have h2 : (a + (k : ℤ)) + 1 + 1 = (a + (k : ℤ)) + 2 := by ring
    rw [h2]
    ring

/-- On the closed annulus `2 ^ (-M + 1) ≤ ‖x‖ ≤ 2 ^ N`, the homogeneous dyadic Littlewood--Paley
sum over `Finset.Ico (-M : ℤ) N` equals `1`. -/
theorem dyadic_sum_annular_Ico_eq_one (M N : ℤ) {x : E}
    (hx_lo : (2 : ℝ) ^ (-M + 1 : ℤ) ≤ ‖x‖) (hx_hi : ‖x‖ ≤ (2 : ℝ) ^ N) :
    ∑ j ∈ Finset.Ico (-M : ℤ) N,
        annularRadialCutoff ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))
          ((2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 2)) x = 1 := by
  have hpow_le : (2 : ℝ) ^ (-M + 1 : ℤ) ≤ (2 : ℝ) ^ N := hx_lo.trans hx_hi
  have hMN1 : -M + 1 ≤ N := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hpow_le
  have hMN : -M ≤ N := by omega
  rw [dyadic_sum_annular_Ico hMN]
  have hN0 : 0 ≤ (2 : ℝ) ^ N := (zpow_pos (by norm_num : (0 : ℝ) < 2) N).le
  have hNlt : (2 : ℝ) ^ N < (2 : ℝ) ^ (N + 1) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hM0 : 0 ≤ (2 : ℝ) ^ (-M : ℤ) := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-M)).le
  have hMlt : (2 : ℝ) ^ (-M : ℤ) < (2 : ℝ) ^ (-M + 1 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hmem : x ∈ Metric.closedBall (0 : E) ((2 : ℝ) ^ N) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx_hi
  have hnot : x ∉ Metric.ball (0 : E) ((2 : ℝ) ^ (-M + 1 : ℤ)) := by
    simpa [Metric.mem_ball, dist_zero_right] using hx_lo
  rw [ballRadialCutoff_eq_one_of_mem_closedBall hN0 hNlt hmem,
    ballRadialCutoff_eq_zero_of_not_mem_ball hM0 hMlt hnot, sub_zero]

end AnnularCutoffBasic

/-! #### Smoothness and Fréchet derivative bounds for `annularRadialCutoff` -/

section AnnularCutoffCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `annularRadialCutoff` is `C^n` on all of `E` for every `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_annularRadialCutoff {n : ℕ∞} (r₁ r₂ R₁ R₂ : ℝ) :
    ContDiff ℝ n (annularRadialCutoff (E := E) r₁ r₂ R₁ R₂) := by
  rw [annularRadialCutoff_def]
  exact (contDiff_ballRadialCutoff R₁ R₂).sub (contDiff_ballRadialCutoff r₁ r₂)

/-- Sharp first-order Fréchet derivative scaling bound for `annularRadialCutoff`, taking advantage
of the disjoint transition zones of the inner and outer cutoffs. -/
theorem norm_fderiv_annularRadialCutoff_le {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) (x : E) :
    ‖fderiv ℝ (annularRadialCutoff r₁ r₂ R₁ R₂) x‖ ≤
      (2 * smoothTransitionDerivBound 1) / min (r₂ - r₁) (R₂ - R₁) := by
  have hfd : fderiv ℝ (annularRadialCutoff r₁ r₂ R₁ R₂) x =
      fderiv ℝ (ballRadialCutoff R₁ R₂) x - fderiv ℝ (ballRadialCutoff r₁ r₂) x := by
    have hfn : annularRadialCutoff (E := E) r₁ r₂ R₁ R₂ =
        ballRadialCutoff R₁ R₂ - ballRadialCutoff r₁ r₂ := by
      ext y
      exact annularRadialCutoff_apply r₁ r₂ R₁ R₂ y
    have h1 := hasFDerivAt_ballRadialCutoff R₁ R₂ x
    have h2 := hasFDerivAt_ballRadialCutoff r₁ r₂ x
    rw [hfn, (h1.sub h2).fderiv, h1.fderiv, h2.fderiv]
  rw [hfd]
  have hmin_pos : 0 < min (r₂ - r₁) (R₂ - R₁) := lt_min (sub_pos.2 hr) (sub_pos.2 hR)
  have hM1 : 0 ≤ smoothTransitionDerivBound 1 := smoothTransitionDerivBound_nonneg 1
  rcases le_or_gt ‖x‖ r₂ with hx | hx
  · have hmem : x ∈ Metric.closedBall (0 : E) R₁ := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith
    rw [fderiv_ballRadialCutoff_eq_zero_of_mem_closedBall (by linarith) hR hmem, zero_sub, norm_neg]
    exact (norm_fderiv_ballRadialCutoff_le hr₁ hr x).trans
      (div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_left _ _))
  · have hnot : x ∉ Metric.ball (0 : E) r₂ := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt]
      exact hx.le
    rw [fderiv_ballRadialCutoff_eq_zero_of_not_mem_ball hr₁ hr hnot, sub_zero]
    exact (norm_fderiv_ballRadialCutoff_le (by linarith) hR x).trans
      (div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_right _ _))

/-- Sharp second-order Fréchet derivative scaling bound for `annularRadialCutoff`. -/
theorem norm_iteratedFDeriv_two_annularRadialCutoff_le {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r₂) (hmid : r₂ ≤ R₁) (hR : R₁ < R₂) (x : E) :
    ‖iteratedFDeriv ℝ 2 (annularRadialCutoff r₁ r₂ R₁ R₂) x‖ ≤
      (4 * smoothTransitionDerivBound 2 + 2 * smoothTransitionDerivBound 1) /
        (min (r₂ - r₁) (R₂ - R₁)) ^ 2 := by
  have hfd_eq : fderiv ℝ (annularRadialCutoff (E := E) r₁ r₂ R₁ R₂) =
      fderiv ℝ (ballRadialCutoff R₁ R₂) - fderiv ℝ (ballRadialCutoff r₁ r₂) := by
    have hfn : annularRadialCutoff (E := E) r₁ r₂ R₁ R₂ =
        ballRadialCutoff R₁ R₂ - ballRadialCutoff r₁ r₂ := by
      ext y
      exact annularRadialCutoff_apply r₁ r₂ R₁ R₂ y
    ext y v
    have h1 := hasFDerivAt_ballRadialCutoff R₁ R₂ y
    have h2 := hasFDerivAt_ballRadialCutoff r₁ r₂ y
    simp only [Pi.sub_apply, hfn, (h1.sub h2).fderiv, h1.fderiv, h2.fderiv]
  have hsub2 : iteratedFDeriv ℝ 2 (annularRadialCutoff r₁ r₂ R₁ R₂) x =
      iteratedFDeriv ℝ 2 (ballRadialCutoff R₁ R₂) x -
        iteratedFDeriv ℝ 2 (ballRadialCutoff r₁ r₂) x := by
    ext m
    have h1 := hasFDerivAt_fderiv_ballRadialCutoff R₁ R₂ x
    have h2 := hasFDerivAt_fderiv_ballRadialCutoff r₁ r₂ x
    simp only [iteratedFDeriv_two_apply, hfd_eq, (h1.sub h2).fderiv, h1.fderiv, h2.fderiv,
      sub_apply]
  rw [hsub2]
  have hmin_pos : 0 < min (r₂ - r₁) (R₂ - R₁) := lt_min (sub_pos.2 hr) (sub_pos.2 hR)
  have hM1 : 0 ≤ smoothTransitionDerivBound 1 := smoothTransitionDerivBound_nonneg 1
  have hM2 : 0 ≤ smoothTransitionDerivBound 2 := smoothTransitionDerivBound_nonneg 2
  rcases le_or_gt ‖x‖ r₂ with hx | hx
  · have hmem : x ∈ Metric.closedBall (0 : E) R₁ := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith
    rw [iteratedFDeriv_two_ballRadialCutoff_eq_zero_of_mem_closedBall (by linarith) hR hmem,
      zero_sub, norm_neg]
    refine (norm_iteratedFDeriv_two_ballRadialCutoff_le hr₁ hr x).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hmin_pos 2)
      (pow_le_pow_left₀ hmin_pos.le (min_le_left _ _) 2)
  · have hnot : x ∉ Metric.ball (0 : E) r₂ := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt]
      exact hx.le
    rw [iteratedFDeriv_two_ballRadialCutoff_eq_zero_of_not_mem_ball hr₁ hr hnot, sub_zero]
    refine (norm_iteratedFDeriv_two_ballRadialCutoff_le (by linarith) hR x).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hmin_pos 2)
      (pow_le_pow_left₀ hmin_pos.le (min_le_right _ _) 2)

end AnnularCutoffCalculus

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` exhibiting interior value `1`, exterior value
`0`, strict interior positivity on the transition annulus, and both inhomogeneous and homogeneous
dyadic Littlewood--Paley partitions summing to `1`. -/
theorem ballRadialCutoff_euclidean_fin_two_witness :
    ballRadialCutoff 1 2 (0 : EuclideanSpace ℝ (Fin 2)) = 1 ∧
      ballRadialCutoff 1 2 (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) = 0 ∧
      0 < ballRadialCutoff 1 2 (EuclideanSpace.single (0 : Fin 2) (3 / 2 : ℝ)) ∧
      (ballRadialCutoff 1 2 (EuclideanSpace.single (0 : Fin 2) (3 : ℝ)) +
          ∑ j ∈ Finset.range 2,
            annularRadialCutoff (2 ^ j * 1) (2 ^ (j + 1) * 1)
              (2 ^ (j + 1) * 1) (2 ^ (j + 2) * 1)
              (EuclideanSpace.single (0 : Fin 2) (3 : ℝ)) = 1) ∧
      (∑ j ∈ Finset.Ico (-1 : ℤ) 2,
          annularRadialCutoff ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))
            ((2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 2))
            (EuclideanSpace.single (0 : Fin 2) (3 : ℝ)) = 1) := by
  have hnorm : ∀ a : ℝ, ‖EuclideanSpace.single (0 : Fin 2) a‖ = |a| := fun a ↦ by
    simp [Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ballRadialCutoff_eq_one_of_mem_closedBall zero_le_one one_lt_two
      (by simp [Metric.mem_closedBall])
  · exact ballRadialCutoff_eq_zero_of_not_mem_ball zero_le_one one_lt_two
      (by simp [Metric.mem_ball, dist_zero_right, hnorm])
  · exact ballRadialCutoff_pos_of_mem_ball zero_le_one one_lt_two
      (by norm_num [Metric.mem_ball, dist_zero_right, hnorm])
  · have h := dyadic_ballRadialCutoff_add_sum_annular_eq_one
        (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one 2
        (x := EuclideanSpace.single (0 : Fin 2) (3 : ℝ)) (by norm_num [hnorm])
    simpa only [mul_one] using h
  · exact dyadic_sum_annular_Ico_eq_one 1 2
      (by norm_num [hnorm])
      (by norm_num [hnorm])

end CutoffMollifier

end
