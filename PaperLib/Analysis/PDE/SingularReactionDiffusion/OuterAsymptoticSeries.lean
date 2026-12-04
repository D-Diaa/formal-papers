/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarPushforward

import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Outer WKB Asymptotic Series, Shifted Cauchy Bounds, and Residual Estimates

Constructs the outer WKB asymptotic expansion
$w_M(x) = \sum_{j = 0}^M \varepsilon^{2 j} w_j(x)$ on $\mathbb{R}^2$ for the singularly perturbed
planar reaction-diffusion problem $-\varepsilon^2 \Delta u + b u = f$ with real-analytic data
$(b, f)$ satisfying $b \ge c_b > 0$ on $\Omega$, and proves its smoothness, shifted Cauchy
factorial bounds, uniform truncated-series analyticity, exact telescoping residual identity,
$\varepsilon^{-1}$-loss-free derivative residual bounds, and real-analytic boundary trace
estimates:

1. **Closure extension and globally positive smooth reciprocal**: `outerSafeReaction` and
   `outerRecipReaction` regularize $b^{-1}$ outside $\overline{\Omega}$ so that
   $b_{\mathrm{safe}} \ge c_b / 2 > 0$ everywhere on $\mathbb{R}^2$, agree identically with $b$
   and $b^{-1}$ on an open neighborhood of $\overline{\Omega}$, and satisfy Cauchy factorial
   derivative bounds on $\overline{\Omega}$ (`exists_outerRecipReaction_factorial_bound`).
2. **Recursive outer WKB coefficients and shifted Cauchy bounds**: `outerTerm` and `outerSeries`
   are globally $C^\infty$ on $\mathbb{R}^2$, and each $w_j$ obeys
   $|\partial_x^{\alpha_1} \partial_y^{\alpha_2} w_j| \le
   C_w A_w^j B_w^{\alpha_1 + \alpha_2} (\alpha_1 + \alpha_2 + 2 j)!$ on $\overline{\Omega}$
   (`exists_outerTerm_factorial_bound`).
3. **Truncated series Cauchy bounds, telescoping PDE residual, and boundary traces**: uniform
   analyticity of $w_M$ when $\varepsilon (2 M + 2) < K_{3, w}$
   (`exists_outerSeries_cauchy_bound`), exact residual
   $(-\varepsilon^2 \Delta + b) w_M - f = -\varepsilon^{2 M + 2} \Delta w_M^{\mathrm{last}}$
   to all derivative orders on $\overline{\Omega}$ (`reactionDiffusionOp2D_outerSeries_sub_f`,
   `planarIteratedPartial_reactionDiffusionOp2D_outerSeries_sub_f`,
   `exists_outerSeries_residual_bound`), and $L$-periodic Cauchy bounds along the boundary collar
   curve $(X(\theta), Y(\theta))$ (`exists_outerTerm_boundary_trace_bound`,
   `exists_outerSeries_boundary_trace_bound`).

## Main declarations

* `PaperLib.SingularReactionDiffusion.outerSafeReaction`,
  `PaperLib.SingularReactionDiffusion.outerRecipReaction`,
  `PaperLib.SingularReactionDiffusion.exists_outerRecipReaction_factorial_bound`
* `PaperLib.SingularReactionDiffusion.outerTerm`,
  `PaperLib.SingularReactionDiffusion.outerSeries`,
  `PaperLib.SingularReactionDiffusion.contDiff_outerTerm`,
  `PaperLib.SingularReactionDiffusion.contDiff_outerSeries`
* `PaperLib.SingularReactionDiffusion.exists_outerTerm_factorial_bound`,
  `PaperLib.SingularReactionDiffusion.exists_outerSeries_cauchy_bound`
* `PaperLib.SingularReactionDiffusion.reactionDiffusionOp2D_outerSeries_sub_f`,
  `PaperLib.SingularReactionDiffusion.exists_outerSeries_residual_bound`,
  `PaperLib.SingularReactionDiffusion.planarIteratedPartial_reactionDiffusionOp2D_outerSeries_sub_f`
* `PaperLib.SingularReactionDiffusion.exists_outerTerm_boundary_trace_bound`,
  `PaperLib.SingularReactionDiffusion.exists_outerSeries_boundary_trace_bound`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter Topology
open scoped ContDiff

private lemma nat_le_top_enat_outer (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

/-! ### 1. Closure Extension and Globally Smooth Positive Reciprocal Reaction -/

section SafeReciprocalReaction

/-- Lower bounds $c_b \le b$ on $\Omega$ extend by continuity to $\overline{\Omega}$ for smooth
$b : \mathbb{R}^2 \to \mathbb{R}$. -/
theorem reaction_le_on_closure {Ω : Set (ℝ × ℝ)} {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {cb : ℝ} (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt)
    {pt : ℝ × ℝ} (hpt : pt ∈ closure Ω) : cb ≤ b pt :=
  closure_minimal (t := {q : ℝ × ℝ | cb ≤ b q}) (fun q hq ↦ show cb ≤ b q from hb_lo q hq)
    (isClosed_le continuous_const hb.continuous) hpt

/-- Pointwise bounds on `planarIteratedPartial α₁ α₂ g` over $\Omega$ extend by continuity to
$\overline{\Omega}$ for smooth $g : \mathbb{R}^2 \to \mathbb{R}$. -/
theorem abs_planarIteratedPartial_le_on_closure {Ω : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {C : ℝ} {α₁ α₂ : ℕ}
    (hbd : ∀ pt ∈ Ω, |planarIteratedPartial α₁ α₂ g pt.1 pt.2| ≤ C)
    {pt : ℝ × ℝ} (hpt : pt ∈ closure Ω) :
    |planarIteratedPartial α₁ α₂ g pt.1 pt.2| ≤ C :=
  closure_minimal (t := {q : ℝ × ℝ | |planarIteratedPartial α₁ α₂ g q.1 q.2| ≤ C})
    (fun q hq ↦ show |planarIteratedPartial α₁ α₂ g q.1 q.2| ≤ C from hbd q hq)
    (isClosed_le (continuous_abs.comp (contDiff_planarIteratedPartial hg α₁ α₂).continuous)
      continuous_const) hpt

private lemma planarIteratedPartial_congr_of_eventuallyEq {u v : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (h : u =ᶠ[𝓝 pt] v) (α₁ α₂ : ℕ) :
    planarIteratedPartial α₁ α₂ u pt.1 pt.2 = planarIteratedPartial α₁ α₂ v pt.1 pt.2 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  rw [planarIteratedPartial_def, planarIteratedPartial_def]
  have hy : ∀ s, |s - pt.1| < r / 2 →
      iteratedDeriv α₂ (fun t ↦ u (s, t)) pt.2 = iteratedDeriv α₂ (fun t ↦ v (s, t)) pt.2 :=
    fun s hs ↦ Filter.EventuallyEq.iteratedDeriv_eq α₂ <|
      Filter.eventually_of_mem (Metric.ball_mem_nhds pt.2 (half_pos hr)) fun t ht ↦
        hball (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          rw [Metric.mem_ball, Real.dist_eq] at ht
          exact (max_lt hs ht).trans_le (by linarith))
  exact Filter.EventuallyEq.iteratedDeriv_eq α₁ <|
    Filter.eventually_of_mem (Metric.ball_mem_nhds pt.1 (half_pos hr)) fun s hs ↦
      hy s (by rwa [Metric.mem_ball, Real.dist_eq] at hs)

/-- Globally positive smooth modification of the reaction coefficient $b$, equal to $b$ wherever
$b(x) \ge 3 c_b / 4$ and bounded below by $c_b / 2$ on all of $\mathbb{R}^2$. -/
def outerSafeReaction (cb : ℝ) (b : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) : ℝ :=
  cb / 2 + (b pt - cb / 2) * Real.smoothTransition ((b pt - cb / 2) / (cb / 4))

/-- Pointwise evaluation formula for `outerSafeReaction cb b`. -/
lemma outerSafeReaction_apply (cb : ℝ) (b : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    outerSafeReaction cb b pt =
      cb / 2 + (b pt - cb / 2) * Real.smoothTransition ((b pt - cb / 2) / (cb / 4)) := by
  rfl

/-- Globally smooth reciprocal $(b_{\mathrm{safe}}(x))^{-1}$ of the reaction coefficient, matching
$b(x)^{-1}$ on an open neighborhood of $\overline{\Omega}$. -/
def outerRecipReaction (cb : ℝ) (b : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) : ℝ :=
  (outerSafeReaction cb b pt)⁻¹

/-- Pointwise evaluation formula for `outerRecipReaction cb b`. -/
lemma outerRecipReaction_apply (cb : ℝ) (b : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    outerRecipReaction cb b pt = (outerSafeReaction cb b pt)⁻¹ := by
  rfl

/-- Global lower bound $c_b / 2 \le b_{\mathrm{safe}}(x)$ on all of $\mathbb{R}^2$ when
$c_b > 0$. -/
theorem half_le_outerSafeReaction {cb : ℝ} (hcb : 0 < cb) (b : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    cb / 2 ≤ outerSafeReaction cb b pt := by
  rw [outerSafeReaction_apply]
  rcases le_or_gt (b pt) (cb / 2) with hle | hgt
  · have hnp : (b pt - cb / 2) / (cb / 4) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos hnp, mul_zero, add_zero]
  · have hnn : 0 ≤ (b pt - cb / 2) * Real.smoothTransition ((b pt - cb / 2) / (cb / 4)) :=
      mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
    linarith

/-- Global strict positivity $0 < b_{\mathrm{safe}}(x)$ on all of $\mathbb{R}^2$ when
$c_b > 0$. -/
theorem outerSafeReaction_pos {cb : ℝ} (hcb : 0 < cb) (b : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    0 < outerSafeReaction cb b pt :=
  lt_of_lt_of_le (half_pos hcb) (half_le_outerSafeReaction hcb b pt)

/-- Wherever $b(x) \ge 3 c_b / 4$ ($c_b > 0$), `outerSafeReaction cb b` equals $b(x)$. -/
theorem outerSafeReaction_eq_of_le {cb : ℝ} (hcb : 0 < cb) {b : ℝ × ℝ → ℝ} {pt : ℝ × ℝ}
    (hpt : 3 * cb / 4 ≤ b pt) : outerSafeReaction cb b pt = b pt := by
  rw [outerSafeReaction_apply]
  have hone : 1 ≤ (b pt - cb / 2) / (cb / 4) :=
    (one_le_div (by positivity)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hone]
  ring

/-- Global $C^\infty$ smoothness of `outerSafeReaction cb b`. -/
@[fun_prop]
theorem contDiff_outerSafeReaction (cb : ℝ) {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (outerSafeReaction cb b) := by
  have heq : outerSafeReaction cb b = fun pt ↦
      cb / 2 + (b pt - cb / 2) * Real.smoothTransition ((b pt - cb / 2) / (cb / 4)) :=
    funext (outerSafeReaction_apply cb b)
  rw [heq]
  exact contDiff_const.add ((hb.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((hb.sub contDiff_const).div_const (cb / 4))))

/-- Global $C^\infty$ smoothness of `outerRecipReaction cb b` when $c_b > 0$. -/
@[fun_prop]
theorem contDiff_outerRecipReaction {cb : ℝ} (hcb : 0 < cb) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) : ContDiff ℝ (⊤ : ℕ∞) (outerRecipReaction cb b) := by
  have heq : outerRecipReaction cb b = fun pt ↦ (outerSafeReaction cb b pt)⁻¹ :=
    funext (outerRecipReaction_apply cb b)
  rw [heq]
  exact (contDiff_outerSafeReaction cb hb).inv fun pt ↦ (outerSafeReaction_pos hcb b pt).ne'

private lemma eventuallyEq_outerSafeReaction_of_mem_closure {Ω : Set (ℝ × ℝ)} {cb : ℝ}
    (hcb : 0 < cb) {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) {pt : ℝ × ℝ} (hpt : pt ∈ closure Ω) :
    outerSafeReaction cb b =ᶠ[𝓝 pt] b := by
  have hopen : IsOpen {q : ℝ × ℝ | 3 * cb / 4 < b q} :=
    isOpen_lt continuous_const hb.continuous
  have hmem : pt ∈ {q : ℝ × ℝ | 3 * cb / 4 < b q} := by
    have hlo := reaction_le_on_closure hb hb_lo hpt
    dsimp
    linarith
  exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun _ hq ↦
    outerSafeReaction_eq_of_le hcb (le_of_lt hq)

private lemma mul_outerRecipReaction_of_le {cb : ℝ} (hcb : 0 < cb) {b : ℝ × ℝ → ℝ}
    {pt : ℝ × ℝ} (hpt : 3 * cb / 4 ≤ b pt) :
    b pt * outerRecipReaction cb b pt = 1 := by
  rw [outerRecipReaction_apply, outerSafeReaction_eq_of_le hcb hpt]
  exact mul_inv_cancel₀ (by linarith)

private lemma iteratedDeriv_inv_real (l : ℕ) {y : ℝ} (hy : y ≠ 0) :
    iteratedDeriv l (fun t : ℝ ↦ t⁻¹) y =
      (-1 : ℝ) ^ l * (l.factorial : ℝ) * (y⁻¹) ^ (l + 1) := by
  induction l generalizing y with
  | zero => simp
  | succ l ih =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv l (fun t : ℝ ↦ t⁻¹) =ᶠ[𝓝 y]
          fun z : ℝ ↦ (-1 : ℝ) ^ l * (l.factorial : ℝ) * (z⁻¹) ^ (l + 1) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz ↦ ih hz
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun z : ℝ ↦ (-1 : ℝ) ^ l * (l.factorial : ℝ) * (z⁻¹) ^ (l + 1))
          ((-1 : ℝ) ^ l * (l.factorial : ℝ) *
            (((l + 1 : ℕ) : ℝ) * (y⁻¹) ^ l * (-(y ^ 2)⁻¹))) y :=
        (((hasDerivAt_inv hy).pow (l + 1)).const_mul ((-1 : ℝ) ^ l * (l.factorial : ℝ)))
      rw [hd.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ), inv_pow]
      ring

private lemma nat_succ_le_two_pow (s : ℕ) : ((s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s))

private lemma norm_iteratedFDeriv_le_of_planarIteratedPartial {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) (N s : ℕ)
    {pt : ℝ × ℝ}
    (hbd : ∀ j ∈ Finset.range (s + 1),
      |planarIteratedPartial j (s - j) g pt.1 pt.2| ≤
        C * γ ^ s * ((s + N).factorial : ℝ)) :
    ‖iteratedFDeriv ℝ s g pt‖ ≤ C * (4 * γ) ^ s * ((s + N).factorial : ℝ) := by
  calc ‖iteratedFDeriv ℝ s g pt‖
      ≤ (2 : ℝ) ^ s * ∑ j ∈ Finset.range (s + 1),
          |planarIteratedPartial j (s - j) g pt.1 pt.2| :=
        norm_iteratedFDeriv_le_sum_planarIteratedPartial hg s pt
    _ ≤ (2 : ℝ) ^ s * ∑ _j ∈ Finset.range (s + 1),
          (C * γ ^ s * ((s + N).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbd) (by positivity)
    _ = (2 : ℝ) ^ s * ((s + 1 : ℕ) : ℝ) * (C * γ ^ s * ((s + N).factorial : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ s * (C * γ ^ s * ((s + N).factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (nat_succ_le_two_pow s) (by positivity)) ?_
        exact mul_nonneg (mul_nonneg hC (pow_nonneg hγ s)) (Nat.cast_nonneg _)
    _ = C * (4 * γ) ^ s * ((s + N).factorial : ℝ) := by
        have h4 : (4 * γ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s * γ ^ s := by
          rw [show 4 * γ = 2 * 2 * γ by ring, mul_pow, mul_pow]
        rw [h4]; ring

/-- **Cauchy factorial derivative bound for `outerRecipReaction cb b` on $\overline{\Omega}$.** -/
theorem exists_outerRecipReaction_factorial_bound {Ω : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ Cq > 0, ∃ γq > 0, ∀ α₁ α₂ : ℕ, ∀ pt ∈ closure Ω,
      |planarIteratedPartial α₁ α₂ (outerRecipReaction cb b) pt.1 pt.2| ≤
        Cq * γq ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := by
  rcases hbf with ⟨_, _, _, _, Cb, hCb, γb, hγb, _, _, hb_cd, _, _, hb_bd, _⟩
  let Cq : ℝ := cb⁻¹
  let γq : ℝ := cb⁻¹ * Cb * (4 * γb) + 2 * (4 * γb)
  refine ⟨Cq, by positivity, γq, by positivity, fun α₁ α₂ pt hpt ↦ ?_⟩
  let m : ℕ := α₁ + α₂
  have hsafe_cd := contDiff_outerSafeReaction cb hb_cd
  have hrecip_cd := contDiff_outerRecipReaction hcb hb_cd
  have hb_pt : cb ≤ b pt := reaction_le_on_closure hb_cd hb_lo hpt
  have hsafe_pt : outerSafeReaction cb b pt = b pt :=
    outerSafeReaction_eq_of_le hcb (by linarith)
  have hy_pos : 0 < outerSafeReaction cb b pt := by linarith
  have hcomp : outerRecipReaction cb b = (fun y : ℝ ↦ y⁻¹) ∘ outerSafeReaction cb b :=
    funext (outerRecipReaction_apply cb b)
  have hg_cd : ContDiffAt ℝ m (fun y : ℝ ↦ y⁻¹) (outerSafeReaction cb b pt) :=
    contDiffAt_inv ℝ hy_pos.ne'
  have hf_cd : ContDiffAt ℝ m (outerSafeReaction cb b) pt :=
    (hsafe_cd.contDiffAt (x := pt)).of_le (nat_le_top_enat_outer m)
  have hg_bd : ∀ l : ℕ, l ≤ m →
      ‖iteratedFDeriv ℝ l (fun y : ℝ ↦ y⁻¹) (outerSafeReaction cb b pt)‖ ≤
        cb⁻¹ * (cb⁻¹) ^ l * ((l + 0).factorial : ℝ) := fun l _ ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      iteratedDeriv_inv_real l hy_pos.ne', abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast, abs_pow, abs_inv, abs_of_pos hy_pos, pow_succ',
      Nat.add_zero]
    have hinv_le : (outerSafeReaction cb b pt)⁻¹ ≤ cb⁻¹ :=
      inv_anti₀ hcb (by linarith)
    calc (l.factorial : ℝ) * ((outerSafeReaction cb b pt)⁻¹ *
            (outerSafeReaction cb b pt)⁻¹ ^ l)
        ≤ (l.factorial : ℝ) * (cb⁻¹ * (cb⁻¹) ^ l) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hinv_le l)
            (by positivity) (by positivity)
      _ = cb⁻¹ * (cb⁻¹) ^ l * (l.factorial : ℝ) := by ring
  have hev := eventuallyEq_outerSafeReaction_of_mem_closure hcb hb_cd hb_lo hpt
  have hf_bd : ∀ s : ℕ, 1 ≤ s → s ≤ m →
      ‖iteratedFDeriv ℝ s (outerSafeReaction cb b) pt‖ ≤
        Cb * (4 * γb) ^ s * (s.factorial : ℝ) := fun s _ _ ↦ by
    simpa only [Nat.add_zero] using norm_iteratedFDeriv_le_of_planarIteratedPartial
      hsafe_cd hCb.le hγb.le 0 s fun j hj ↦ by
        rw [planarIteratedPartial_congr_of_eventuallyEq hev j (s - j)]
        have hjs : j + (s - j) = s :=
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        simpa only [hjs, Nat.add_zero] using abs_planarIteratedPartial_le_on_closure hb_cd
          (fun q hq ↦ hb_bd j (s - j) q hq) hpt
  calc |planarIteratedPartial α₁ α₂ (outerRecipReaction cb b) pt.1 pt.2|
      ≤ ‖iteratedFDeriv ℝ m (outerRecipReaction cb b) pt‖ :=
        abs_planarIteratedPartial_le_norm_iteratedFDeriv hrecip_cd α₁ α₂ pt.1 pt.2
    _ = ‖iteratedFDeriv ℝ m ((fun y : ℝ ↦ y⁻¹) ∘ outerSafeReaction cb b) pt‖ := by rw [hcomp]
    _ ≤ Cq * γq ^ m * ((m + 0).factorial : ℝ) :=
        norm_iteratedFDeriv_comp_le_factorial hg_cd hf_cd (by positivity) (by positivity)
          hCb.le (by positivity) hg_bd hf_bd
    _ = Cq * γq ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := by simp [m]

end SafeReciprocalReaction

/-! ### 2. Recursive Outer WKB Terms, Truncated Series, and Shifted Factorial Bounds -/

section OuterTermsAndShiftedBounds

/-- Recursive $j$-th outer WKB coefficient $w_j : \mathbb{R}^2 \to \mathbb{R}$ defined globally on
$\mathbb{R}^2$ via `outerRecipReaction cb b`: $w_0 = f \cdot b_{\mathrm{safe}}^{-1}$ and
$w_{j + 1} = (\Delta w_j) \cdot b_{\mathrm{safe}}^{-1}$. -/
def outerTerm (cb : ℝ) (b f : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun pt ↦ f pt * outerRecipReaction cb b pt
  | j + 1 => fun pt ↦ planarLaplacian (outerTerm cb b f j) pt * outerRecipReaction cb b pt

@[simp]
lemma outerTerm_zero (cb : ℝ) (b f : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) :
    outerTerm cb b f 0 pt = f pt * outerRecipReaction cb b pt := by
  rfl

@[simp]
lemma outerTerm_succ (cb : ℝ) (b f : ℝ × ℝ → ℝ) (j : ℕ) (pt : ℝ × ℝ) :
    outerTerm cb b f (j + 1) pt =
      planarLaplacian (outerTerm cb b f j) pt * outerRecipReaction cb b pt := by
  rfl

/-- Truncated $M$-th order outer WKB asymptotic series
$w_M(x) = \sum_{j = 0}^M \varepsilon^{2 j} w_j(x)$. -/
def outerSeries (cb : ℝ) (b f : ℝ × ℝ → ℝ) (ε : ℝ) (M : ℕ) (pt : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), ε ^ (2 * j) * outerTerm cb b f j pt

/-- Pointwise evaluation formula for the truncated outer WKB series `outerSeries cb b f ε M`. -/
lemma outerSeries_apply (cb : ℝ) (b f : ℝ × ℝ → ℝ) (ε : ℝ) (M : ℕ) (pt : ℝ × ℝ) :
    outerSeries cb b f ε M pt =
      ∑ j ∈ Finset.range (M + 1), ε ^ (2 * j) * outerTerm cb b f j pt := by
  rfl

/-- The planar Laplacian of a $C^\infty$ planar function is $C^\infty$. -/
@[fun_prop]
theorem contDiff_planarLaplacian {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (planarLaplacian u) := by
  have heq : planarLaplacian u =
      fun pt ↦ planarIteratedPartial 2 0 u pt.1 pt.2 + planarIteratedPartial 0 2 u pt.1 pt.2 :=
    funext (planarLaplacian_def u)
  rw [heq]
  exact (contDiff_planarIteratedPartial hu 2 0).add (contDiff_planarIteratedPartial hu 0 2)

private lemma planarIteratedPartial_comp_planarIteratedPartial {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (α₁ α₂ β₁ β₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ planarIteratedPartial β₁ β₂ u p.1 p.2) x y =
      planarIteratedPartial (β₁ + α₁) (β₂ + α₂) u x y := by
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ planarIteratedPartial β₁ β₂ u p.1 p.2) :=
    contDiff_planarIteratedPartial hu β₁ β₂
  induction α₁ generalizing x y with
  | zero =>
      rw [Nat.add_zero]
      induction α₂ generalizing x y with
      | zero => simp
      | succ α₂ ih₂ =>
          have hfun : (fun p : ℝ × ℝ ↦ planarIteratedPartial 0 α₂
              (fun q ↦ planarIteratedPartial β₁ β₂ u q.1 q.2) p.1 p.2) =
              fun p ↦ planarIteratedPartial β₁ (β₂ + α₂) u p.1 p.2 :=
            funext fun p ↦ ih₂ p.1 p.2
          rw [planarIteratedPartial_succ_right hv 0 α₂ x y, hfun, ← Nat.add_assoc,
            ← planarIteratedPartial_succ_right hu β₁ (β₂ + α₂) x y]
  | succ α₁ ih₁ =>
      have hfun : (fun p : ℝ × ℝ ↦
          planarIteratedPartial α₁ α₂ (fun q ↦ planarIteratedPartial β₁ β₂ u q.1 q.2) p.1 p.2) =
          fun p ↦ planarIteratedPartial (β₁ + α₁) (β₂ + α₂) u p.1 p.2 :=
        funext fun p ↦ ih₁ p.1 p.2
      rw [planarIteratedPartial_succ_left hv α₁ α₂ x y, hfun, ← Nat.add_assoc,
        ← planarIteratedPartial_succ_left hu (β₁ + α₁) (β₂ + α₂) x y]

/-- Commutation of `planarIteratedPartial` with `planarLaplacian` on $C^\infty$ functions. -/
theorem planarIteratedPartial_planarLaplacian {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (planarLaplacian u) x y =
      planarIteratedPartial (α₁ + 2) α₂ u x y + planarIteratedPartial α₁ (α₂ + 2) u x y := by
  have heq : planarLaplacian u =
      fun pt ↦ planarIteratedPartial 2 0 u pt.1 pt.2 + planarIteratedPartial 0 2 u pt.1 pt.2 :=
    funext (planarLaplacian_def u)
  rw [heq, planarIteratedPartial_fun_add (contDiff_planarIteratedPartial hu 2 0)
    (contDiff_planarIteratedPartial hu 0 2) α₁ α₂ x y,
    planarIteratedPartial_comp_planarIteratedPartial hu α₁ α₂ 2 0 x y,
    planarIteratedPartial_comp_planarIteratedPartial hu α₁ α₂ 0 2 x y,
    Nat.add_comm 2 α₁, Nat.zero_add, Nat.zero_add, Nat.add_comm 2 α₂]

/-- Global $C^\infty$ smoothness of every outer WKB coefficient `outerTerm cb b f j`. -/
@[fun_prop]
theorem contDiff_outerTerm {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (outerTerm cb b f j) := by
  induction j with
  | zero =>
      have heq : outerTerm cb b f 0 = fun pt ↦ f pt * outerRecipReaction cb b pt :=
        funext (outerTerm_zero cb b f)
      rw [heq]
      exact hf.mul (contDiff_outerRecipReaction hcb hb)
  | succ j ih =>
      have heq : outerTerm cb b f (j + 1) =
          fun pt ↦ planarLaplacian (outerTerm cb b f j) pt * outerRecipReaction cb b pt :=
        funext (outerTerm_succ cb b f j)
      rw [heq]
      exact (contDiff_planarLaplacian ih).mul (contDiff_outerRecipReaction hcb hb)

/-- Global $C^\infty$ smoothness of the truncated outer WKB series `outerSeries cb b f ε M`. -/
@[fun_prop]
theorem contDiff_outerSeries {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ε : ℝ) (M : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (outerSeries cb b f ε M) := by
  have heq : outerSeries cb b f ε M =
      fun pt ↦ ∑ j ∈ Finset.range (M + 1), ε ^ (2 * j) * outerTerm cb b f j pt :=
    funext (outerSeries_apply cb b f ε M)
  rw [heq]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_outerTerm hcb hb hf j)

private lemma choose_mul_choose_le (α₁ α₂ β₁ β₂ : ℕ) :
    α₁.choose β₁ * α₂.choose β₂ ≤ (α₁ + α₂).choose (β₁ + β₂) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ α₁.choose ij.1 * α₂.choose ij.2)
    (a := (β₁, β₂)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_antidiagonal.mpr rfl)

private lemma choose_mul_factorial_shifted_le {n m : ℕ} (hm : m ≤ n) (N : ℕ) :
    n.choose m * m.factorial * (n - m + N).factorial ≤ (n + N).factorial := by
  have h1 : (n - m + N).choose N * N.factorial * (n - m).factorial = (n - m + N).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left N (n - m))
    rwa [Nat.add_sub_cancel_right] at h
  have h2 : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hm
  have h3 : (n + N).choose N * N.factorial * n.factorial = (n + N).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left N n)
    rwa [Nat.add_sub_cancel_right] at h
  have h4 : (n - m + N).choose N ≤ (n + N).choose N := Nat.choose_le_choose N (by omega)
  calc n.choose m * m.factorial * (n - m + N).factorial
      = n.choose m * m.factorial * ((n - m + N).choose N * N.factorial * (n - m).factorial) := by
        rw [h1]
    _ = (n - m + N).choose N * N.factorial * (n.choose m * m.factorial * (n - m).factorial) := by
        ring
    _ = (n - m + N).choose N * N.factorial * n.factorial := by rw [h2]
    _ ≤ (n + N).choose N * N.factorial * n.factorial :=
        Nat.mul_le_mul_right n.factorial (Nat.mul_le_mul_right N.factorial h4)
    _ = (n + N).factorial := h3

private lemma sum_quarter_pow_le (m : ℕ) :
    ∑ i ∈ Finset.range m, ((1 / 4 : ℝ)) ^ i ≤ 4 / 3 := by
  have hid : (3 / 4 : ℝ) * ∑ i ∈ Finset.range m, ((1 / 4 : ℝ)) ^ i =
      1 - ((1 / 4 : ℝ)) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hnn : 0 ≤ ((1 / 4 : ℝ)) ^ m := by positivity
  linarith

private lemma double_sum_quarter_pow_le (α₁ α₂ : ℕ) :
    ∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
      ((1 / 4 : ℝ)) ^ (β₁ + β₂) ≤ 2 := by
  have hprod : (∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
      ((1 / 4 : ℝ)) ^ (β₁ + β₂)) =
      (∑ β₁ ∈ Finset.range (α₁ + 1), ((1 / 4 : ℝ)) ^ β₁) *
        (∑ β₂ ∈ Finset.range (α₂ + 1), ((1 / 4 : ℝ)) ^ β₂) := by
    simp_rw [pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hprod]
  have h1 := sum_quarter_pow_le (α₁ + 1)
  have h2 := sum_quarter_pow_le (α₂ + 1)
  have hnn1 : 0 ≤ ∑ β₁ ∈ Finset.range (α₁ + 1), ((1 / 4 : ℝ)) ^ β₁ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  nlinarith

private lemma abs_planarIteratedPartial_mul_le_shifted {u q : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    {Cq γq Cu Bu : ℝ} (hCq : 0 ≤ Cq) (hγq : 0 ≤ γq) (hCu : 0 ≤ Cu) (hBu : 0 ≤ Bu)
    (hγB : 4 * γq ≤ Bu) (N α₁ α₂ : ℕ) {pt : ℝ × ℝ}
    (hq_bd : ∀ β₁ ≤ α₁, ∀ β₂ ≤ α₂,
      |planarIteratedPartial β₁ β₂ q pt.1 pt.2| ≤
        Cq * γq ^ (β₁ + β₂) * ((β₁ + β₂).factorial : ℝ))
    (hu_bd : ∀ δ₁ ≤ α₁, ∀ δ₂ ≤ α₂,
      |planarIteratedPartial δ₁ δ₂ u pt.1 pt.2| ≤
        Cu * Bu ^ (δ₁ + δ₂) * ((δ₁ + δ₂ + N).factorial : ℝ)) :
    |planarIteratedPartial α₁ α₂ (fun p ↦ u p * q p) pt.1 pt.2| ≤
      2 * Cq * Cu * Bu ^ (α₁ + α₂) * ((α₁ + α₂ + N).factorial : ℝ) := by
  have hcomm : (fun p ↦ u p * q p) = fun p ↦ q p * u p := funext fun p ↦ mul_comm _ _
  rw [hcomm, planarIteratedPartial_fun_mul hq hu α₁ α₂ pt.1 pt.2]
  let n : ℕ := α₁ + α₂
  let M_const : ℝ := Cq * Cu * Bu ^ n * ((n + N).factorial : ℝ)
  have hterm : ∀ β₁ ∈ Finset.range (α₁ + 1), ∀ β₂ ∈ Finset.range (α₂ + 1),
      |(α₁.choose β₁ : ℝ) * (α₂.choose β₂ : ℝ) *
          planarIteratedPartial β₁ β₂ q pt.1 pt.2 *
          planarIteratedPartial (α₁ - β₁) (α₂ - β₂) u pt.1 pt.2| ≤
        M_const * ((1 / 4 : ℝ)) ^ (β₁ + β₂) := fun β₁ hβ₁ β₂ hβ₂ ↦ by
    have hle₁ : β₁ ≤ α₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ₁)
    have hle₂ : β₂ ≤ α₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ₂)
    let m : ℕ := β₁ + β₂
    have hmn : m ≤ n := add_le_add hle₁ hle₂
    have hsub : (α₁ - β₁) + (α₂ - β₂) = n - m := by omega
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have hch : (α₁.choose β₁ : ℝ) * (α₂.choose β₂ : ℝ) ≤ (n.choose m : ℝ) := by
      exact_mod_cast choose_mul_choose_le α₁ α₂ β₁ β₂
    have hq_m : |planarIteratedPartial β₁ β₂ q pt.1 pt.2| ≤
        Cq * γq ^ m * (m.factorial : ℝ) := hq_bd β₁ hle₁ β₂ hle₂
    have hu_m : |planarIteratedPartial (α₁ - β₁) (α₂ - β₂) u pt.1 pt.2| ≤
        Cu * Bu ^ (n - m) * ((n - m + N).factorial : ℝ) := by
      simpa only [hsub] using hu_bd (α₁ - β₁) (Nat.sub_le _ _) (α₂ - β₂) (Nat.sub_le _ _)
    have hpow : γq ^ m * Bu ^ (n - m) ≤ ((1 / 4 : ℝ)) ^ m * Bu ^ n := by
      have hγ4 : γq ≤ (1 / 4 : ℝ) * Bu := by linarith
      calc γq ^ m * Bu ^ (n - m)
          ≤ ((1 / 4 : ℝ) * Bu) ^ m * Bu ^ (n - m) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγq hγ4 m) (pow_nonneg hBu _)
        _ = ((1 / 4 : ℝ)) ^ m * (Bu ^ m * Bu ^ (n - m)) := by rw [mul_pow, mul_assoc]
        _ = ((1 / 4 : ℝ)) ^ m * Bu ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
    have hfac : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m + N).factorial : ℝ) ≤
        ((n + N).factorial : ℝ) := by
      exact_mod_cast choose_mul_factorial_shifted_le hmn N
    have hprod_le : ((α₁.choose β₁ : ℝ) * (α₂.choose β₂ : ℝ)) *
          (|planarIteratedPartial β₁ β₂ q pt.1 pt.2| *
            |planarIteratedPartial (α₁ - β₁) (α₂ - β₂) u pt.1 pt.2|) ≤
        (n.choose m : ℝ) * ((Cq * γq ^ m * (m.factorial : ℝ)) *
          (Cu * Bu ^ (n - m) * ((n - m + N).factorial : ℝ))) := by
      refine mul_le_mul hch (mul_le_mul hq_m hu_m (abs_nonneg _) ?_)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg hCq (pow_nonneg hγq _)) (Nat.cast_nonneg _)
    calc (α₁.choose β₁ : ℝ) * (α₂.choose β₂ : ℝ) *
            |planarIteratedPartial β₁ β₂ q pt.1 pt.2| *
            |planarIteratedPartial (α₁ - β₁) (α₂ - β₂) u pt.1 pt.2|
        = ((α₁.choose β₁ : ℝ) * (α₂.choose β₂ : ℝ)) *
            (|planarIteratedPartial β₁ β₂ q pt.1 pt.2| *
              |planarIteratedPartial (α₁ - β₁) (α₂ - β₂) u pt.1 pt.2|) := by ring
      _ ≤ (n.choose m : ℝ) * ((Cq * γq ^ m * (m.factorial : ℝ)) *
            (Cu * Bu ^ (n - m) * ((n - m + N).factorial : ℝ))) := hprod_le
      _ = (Cq * Cu) * (γq ^ m * Bu ^ (n - m)) *
            ((n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m + N).factorial : ℝ)) := by ring
      _ ≤ (Cq * Cu) * (((1 / 4 : ℝ)) ^ m * Bu ^ n) * ((n + N).factorial : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCq hCu)) hfac ?_ ?_
          · positivity
          · exact mul_nonneg (mul_nonneg hCq hCu) (by positivity)
      _ = M_const * ((1 / 4 : ℝ)) ^ m := by dsimp [M_const]; ring
  calc |∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
          (α₁.choose β₁ : ℝ) * (α₂.choose β₂ : ℝ) *
            planarIteratedPartial β₁ β₂ q pt.1 pt.2 *
            planarIteratedPartial (α₁ - β₁) (α₂ - β₂) u pt.1 pt.2|
      ≤ ∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
          |(α₁.choose β₁ : ℝ) * (α₂.choose β₂ : ℝ) *
            planarIteratedPartial β₁ β₂ q pt.1 pt.2 *
            planarIteratedPartial (α₁ - β₁) (α₂ - β₂) u pt.1 pt.2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
          M_const * ((1 / 4 : ℝ)) ^ (β₁ + β₂) :=
        Finset.sum_le_sum fun β₁ hβ₁ ↦ Finset.sum_le_sum fun β₂ hβ₂ ↦ hterm β₁ hβ₁ β₂ hβ₂
    _ = M_const * ∑ β₁ ∈ Finset.range (α₁ + 1), ∑ β₂ ∈ Finset.range (α₂ + 1),
          ((1 / 4 : ℝ)) ^ (β₁ + β₂) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ M_const * 2 := by
        refine mul_le_mul_of_nonneg_left (double_sum_quarter_pow_le α₁ α₂) ?_
        dsimp [M_const]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCq hCu) (pow_nonneg hBu _)) (Nat.cast_nonneg _)
    _ = 2 * Cq * Cu * Bu ^ (α₁ + α₂) * ((α₁ + α₂ + N).factorial : ℝ) := by
        dsimp [M_const, n]; ring

private lemma abs_planarIteratedPartial_planarLaplacian_le {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (Cu Bu : ℝ) (N δ₁ δ₂ : ℕ) {pt : ℝ × ℝ}
    (h1 : |planarIteratedPartial (δ₁ + 2) δ₂ u pt.1 pt.2| ≤
      Cu * Bu ^ (δ₁ + 2 + δ₂) * ((δ₁ + 2 + δ₂ + N).factorial : ℝ))
    (h2 : |planarIteratedPartial δ₁ (δ₂ + 2) u pt.1 pt.2| ≤
      Cu * Bu ^ (δ₁ + (δ₂ + 2)) * ((δ₁ + (δ₂ + 2) + N).factorial : ℝ)) :
    |planarIteratedPartial δ₁ δ₂ (planarLaplacian u) pt.1 pt.2| ≤
      (2 * Cu * Bu ^ 2) * Bu ^ (δ₁ + δ₂) * ((δ₁ + δ₂ + (N + 2)).factorial : ℝ) := by
  rw [planarIteratedPartial_planarLaplacian hu δ₁ δ₂ pt.1 pt.2]
  have ha1 : δ₁ + 2 + δ₂ = δ₁ + δ₂ + 2 := by omega
  have ha2 : δ₁ + δ₂ + 2 + N = δ₁ + δ₂ + (N + 2) := by omega
  have hb1 : δ₁ + (δ₂ + 2) = δ₁ + δ₂ + 2 := by omega
  rw [ha1, ha2] at h1
  rw [hb1, ha2] at h2
  calc |planarIteratedPartial (δ₁ + 2) δ₂ u pt.1 pt.2 +
          planarIteratedPartial δ₁ (δ₂ + 2) u pt.1 pt.2|
      ≤ |planarIteratedPartial (δ₁ + 2) δ₂ u pt.1 pt.2| +
          |planarIteratedPartial δ₁ (δ₂ + 2) u pt.1 pt.2| := abs_add_le _ _
    _ ≤ Cu * Bu ^ (δ₁ + δ₂ + 2) * ((δ₁ + δ₂ + (N + 2)).factorial : ℝ) +
          Cu * Bu ^ (δ₁ + δ₂ + 2) * ((δ₁ + δ₂ + (N + 2)).factorial : ℝ) := add_le_add h1 h2
    _ = (2 * Cu * Bu ^ 2) * Bu ^ (δ₁ + δ₂) * ((δ₁ + δ₂ + (N + 2)).factorial : ℝ) := by
        rw [pow_add]; ring

/-- **Shifted Cauchy factorial bounds on all outer WKB coefficients `outerTerm cb b f j`.** -/
theorem exists_outerTerm_factorial_bound {Ω : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ Cw > 0, ∃ Aw > 0, ∃ Bw > 0, ∀ j α₁ α₂ : ℕ, ∀ pt ∈ closure Ω,
      |planarIteratedPartial α₁ α₂ (outerTerm cb b f j) pt.1 pt.2| ≤
        Cw * Aw ^ j * Bw ^ (α₁ + α₂) * ((α₁ + α₂ + 2 * j).factorial : ℝ) := by
  obtain ⟨Cq, hCq, γq, hγq, hq_bd⟩ := exists_outerRecipReaction_factorial_bound hbf hcb hb_lo
  rcases hbf with ⟨Cf, hCf, γf, hγf, _, _, _, _, _, _, hb_cd, hf_cd, hf_bd, _, _⟩
  let Bw : ℝ := max (4 * γq) γf
  have hBw_pos : 0 < Bw := lt_of_lt_of_le hγf (le_max_right _ _)
  let Cw : ℝ := 2 * Cq * Cf
  let Aw : ℝ := 4 * Cq * Bw ^ 2
  have hq_cd := contDiff_outerRecipReaction hcb hb_cd
  refine ⟨Cw, by positivity, Aw, by positivity, Bw, hBw_pos, fun j ↦ ?_⟩
  induction j with
  | zero =>
      intro α₁ α₂ pt hpt
      have heq : outerTerm cb b f 0 = fun p ↦ f p * outerRecipReaction cb b p :=
        funext (outerTerm_zero cb b f)
      rw [heq]
      have h0 := abs_planarIteratedPartial_mul_le_shifted hf_cd hq_cd hCq.le hγq.le hCf.le
        hBw_pos.le (le_max_left _ _) 0 α₁ α₂
        (fun β₁ _ β₂ _ ↦ hq_bd β₁ β₂ pt hpt)
        (fun δ₁ _ δ₂ _ ↦ by
          have hf_cl := abs_planarIteratedPartial_le_on_closure hf_cd
            (fun r hr ↦ hf_bd δ₁ δ₂ r hr) hpt
          have hpow : γf ^ (δ₁ + δ₂) ≤ Bw ^ (δ₁ + δ₂) :=
            pow_le_pow_left₀ hγf.le (le_max_right _ _) _
          simpa only [Nat.add_zero] using hf_cl.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCf.le)
              (Nat.cast_nonneg _)))
      simpa [Cw] using h0
  | succ j ih =>
      intro α₁ α₂ pt hpt
      have hwj_cd := contDiff_outerTerm hcb hb_cd hf_cd j
      have hlap_cd := contDiff_planarLaplacian hwj_cd
      have hlap_bd : ∀ δ₁ ≤ α₁, ∀ δ₂ ≤ α₂,
          |planarIteratedPartial δ₁ δ₂ (planarLaplacian (outerTerm cb b f j)) pt.1 pt.2| ≤
            (2 * (Cw * Aw ^ j) * Bw ^ 2) * Bw ^ (δ₁ + δ₂) *
              ((δ₁ + δ₂ + (2 * j + 2)).factorial : ℝ) := fun δ₁ _ δ₂ _ ↦
        abs_planarIteratedPartial_planarLaplacian_le hwj_cd (Cw * Aw ^ j) Bw (2 * j) δ₁ δ₂
          (ih (δ₁ + 2) δ₂ pt hpt) (ih δ₁ (δ₂ + 2) pt hpt)
      have heq : outerTerm cb b f (j + 1) =
          fun p ↦ planarLaplacian (outerTerm cb b f j) p * outerRecipReaction cb b p :=
        funext (outerTerm_succ cb b f j)
      rw [heq]
      have hstep := abs_planarIteratedPartial_mul_le_shifted hlap_cd hq_cd hCq.le hγq.le
        (by positivity) hBw_pos.le (le_max_left _ _) (2 * j + 2) α₁ α₂
        (fun β₁ _ β₂ _ ↦ hq_bd β₁ β₂ pt hpt) hlap_bd
      have hmul_eq : 2 * Cq * (2 * (Cw * Aw ^ j) * Bw ^ 2) = Cw * Aw ^ (j + 1) := by
        dsimp [Aw]; rw [pow_succ]; ring
      have hidx : α₁ + α₂ + (2 * j + 2) = α₁ + α₂ + 2 * (j + 1) := by omega
      rwa [hmul_eq, hidx] at hstep

end OuterTermsAndShiftedBounds

/-! ### 3. Telescoping PDE Residual, Series Cauchy Bound, and Residual Derivative Estimates -/

section SeriesCauchyAndResidual

private lemma planarLaplacian_outerSeries {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ε : ℝ) (M : ℕ) (pt : ℝ × ℝ) :
    planarLaplacian (outerSeries cb b f ε M) pt =
      ∑ j ∈ Finset.range (M + 1), ε ^ (2 * j) * planarLaplacian (outerTerm cb b f j) pt := by
  have hcd : ∀ j ∈ Finset.range (M + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ ε ^ (2 * j) * outerTerm cb b f j p) :=
    fun j _ ↦ contDiff_const.mul (contDiff_outerTerm hcb hb hf j)
  have heq : outerSeries cb b f ε M =
      fun p ↦ ∑ j ∈ Finset.range (M + 1), ε ^ (2 * j) * outerTerm cb b f j p :=
    funext (outerSeries_apply cb b f ε M)
  rw [planarLaplacian_def, heq,
    planarIteratedPartial_fun_sum _ hcd 2 0 pt.1 pt.2,
    planarIteratedPartial_fun_sum _ hcd 0 2 pt.1 pt.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [planarIteratedPartial_const_mul, planarIteratedPartial_const_mul, planarLaplacian_def]
  ring

private lemma reactionDiffusionOp2D_outerSeries_of_le {cb : ℝ} (hcb : 0 < cb)
    {b f : ℝ × ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ε : ℝ) (M : ℕ) {pt : ℝ × ℝ} (hpt : 3 * cb / 4 ≤ b pt) :
    reactionDiffusionOp2D ε b (outerSeries cb b f ε M) pt - f pt =
      -ε ^ (2 * M + 2) * planarLaplacian (outerTerm cb b f M) pt := by
  have hinv := mul_outerRecipReaction_of_le hcb hpt
  rw [reactionDiffusionOp2D_def, planarLaplacian_outerSeries hcb hb hf ε M pt, outerSeries_apply,
    Finset.sum_range_succ (fun j ↦ ε ^ (2 * j) * planarLaplacian (outerTerm cb b f j) pt) M,
    Finset.sum_range_succ' (fun j ↦ ε ^ (2 * j) * outerTerm cb b f j pt) M,
    mul_add (b pt), Finset.mul_sum]
  have h0 : b pt * (ε ^ (2 * 0) * outerTerm cb b f 0 pt) = f pt := by
    rw [Nat.mul_zero, pow_zero, one_mul, outerTerm_zero]
    calc b pt * (f pt * outerRecipReaction cb b pt)
        = f pt * (b pt * outerRecipReaction cb b pt) := by ring
      _ = f pt * 1 := by rw [hinv]
      _ = f pt := mul_one _
  have hsum_b : ∑ j ∈ Finset.range M, b pt * (ε ^ (2 * (j + 1)) * outerTerm cb b f (j + 1) pt) =
      ∑ j ∈ Finset.range M, ε ^ (2 * j + 2) * planarLaplacian (outerTerm cb b f j) pt := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [outerTerm_succ, show 2 * (j + 1) = 2 * j + 2 by omega]
    calc b pt * (ε ^ (2 * j + 2) *
            (planarLaplacian (outerTerm cb b f j) pt * outerRecipReaction cb b pt))
        = ε ^ (2 * j + 2) * planarLaplacian (outerTerm cb b f j) pt *
            (b pt * outerRecipReaction cb b pt) := by ring
      _ = ε ^ (2 * j + 2) * planarLaplacian (outerTerm cb b f j) pt * 1 := by rw [hinv]
      _ = ε ^ (2 * j + 2) * planarLaplacian (outerTerm cb b f j) pt := mul_one _
  have hsum_lap : -ε ^ 2 * ∑ j ∈ Finset.range M,
        ε ^ (2 * j) * planarLaplacian (outerTerm cb b f j) pt =
      -(∑ j ∈ Finset.range M, ε ^ (2 * j + 2) * planarLaplacian (outerTerm cb b f j) pt) := by
    rw [neg_mul, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [pow_add]
    ring
  rw [mul_add (-ε ^ 2), hsum_lap, h0, hsum_b]
  have hlast : -ε ^ 2 * (ε ^ (2 * M) * planarLaplacian (outerTerm cb b f M) pt) =
      -ε ^ (2 * M + 2) * planarLaplacian (outerTerm cb b f M) pt := by
    rw [pow_add]
    ring
  rw [hlast]
  ring

/-- **Exact telescoping PDE residual identity on $\overline{\Omega}$**:
$(-\varepsilon^2 \Delta + b) w_M - f = -\varepsilon^{2 M + 2} \Delta w_M^{\mathrm{last}}$ at every
point of $\overline{\Omega}$. -/
theorem reactionDiffusionOp2D_outerSeries_sub_f {Ω : Set (ℝ × ℝ)} {cb : ℝ} (hcb : 0 < cb)
    {b f : ℝ × ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) (ε : ℝ) (M : ℕ) {pt : ℝ × ℝ} (hpt : pt ∈ closure Ω) :
    reactionDiffusionOp2D ε b (outerSeries cb b f ε M) pt - f pt =
      -ε ^ (2 * M + 2) * planarLaplacian (outerTerm cb b f M) pt := by
  have hb_pt := reaction_le_on_closure hb hb_lo hpt
  exact reactionDiffusionOp2D_outerSeries_of_le hcb hb hf ε M (by linarith)

/-- **Exact iterated partial-derivative identity for the outer PDE residual on
$\overline{\Omega}$**: differentiating $(-\varepsilon^2 \Delta + b) w_M - f$ to any order
$(\beta_1, \beta_2)$ on $\overline{\Omega}$ yields
$-\varepsilon^{2 M + 2} \partial_x^{\beta_1} \partial_y^{\beta_2} \Delta w_M^{\mathrm{last}}$ with
zero $\varepsilon^{-1}$ loss. -/
theorem planarIteratedPartial_reactionDiffusionOp2D_outerSeries_sub_f {Ω : Set (ℝ × ℝ)}
    {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) (ε : ℝ) (M β₁ β₂ : ℕ)
    {pt : ℝ × ℝ} (hpt : pt ∈ closure Ω) :
    planarIteratedPartial β₁ β₂
        (fun x ↦ reactionDiffusionOp2D ε b (outerSeries cb b f ε M) x - f x) pt.1 pt.2 =
      -ε ^ (2 * M + 2) *
        planarIteratedPartial β₁ β₂ (planarLaplacian (outerTerm cb b f M)) pt.1 pt.2 := by
  have hopen : IsOpen {q : ℝ × ℝ | 3 * cb / 4 < b q} :=
    isOpen_lt continuous_const hb.continuous
  have hmem : pt ∈ {q : ℝ × ℝ | 3 * cb / 4 < b q} := by
    have hlo := reaction_le_on_closure hb hb_lo hpt
    dsimp
    linarith
  have hev : (fun x ↦ reactionDiffusionOp2D ε b (outerSeries cb b f ε M) x - f x) =ᶠ[𝓝 pt]
      fun x ↦ -ε ^ (2 * M + 2) * planarLaplacian (outerTerm cb b f M) x :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) fun _ hq ↦
      reactionDiffusionOp2D_outerSeries_of_le hcb hb hf ε M (le_of_lt hq)
  rw [planarIteratedPartial_congr_of_eventuallyEq hev β₁ β₂, planarIteratedPartial_const_mul]

private lemma add_factorial_le_two_pow_mul (a b : ℕ) :
    ((a + b).factorial : ℝ) ≤ (2 : ℝ) ^ (a + b) * (a.factorial : ℝ) * (b.factorial : ℝ) := by
  have hch : (a + b).choose a ≤ 2 ^ (a + b) := Nat.choose_le_two_pow (a + b) a
  have hid : (a + b).factorial = (a + b).choose a * (a.factorial * b.factorial) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    linarith
  have hle : (a + b).factorial ≤ 2 ^ (a + b) * (a.factorial * b.factorial) :=
    hid ▸ Nat.mul_le_mul_right _ hch
  have hcast : ((a + b).factorial : ℝ) ≤
      ((2 ^ (a + b) * (a.factorial * b.factorial) : ℕ) : ℝ) := by
    exact_mod_cast hle
  simpa [mul_assoc] using hcast

private lemma factorial_le_pow_of_le {k N : ℕ} (hk : k ≤ N) : k.factorial ≤ N ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))

private lemma sum_half_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 / 2 : ℝ)) ^ j ≤ 2 := by
  have hid : (1 / 2 : ℝ) * ∑ j ∈ Finset.range m, ((1 / 2 : ℝ)) ^ j =
      1 - ((1 / 2 : ℝ)) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hnn : 0 ≤ ((1 / 2 : ℝ)) ^ m := by positivity
  linarith

private lemma max_one_factorial_eq (n : ℕ) : (max n 1).factorial = n.factorial := by
  rcases n with _ | n <;> simp

/-- **Uniform Cauchy factorial bound on the truncated outer WKB series `outerSeries`**:
there exist $C_w, K_w, K_{3, w} > 0$ such that whenever $0 < \varepsilon$ and
$\varepsilon (2 M + 2) < K_{3, w}$, all mixed partials of $w_M$ on $\overline{\Omega}$ satisfy
$|\partial_x^{\alpha_1} \partial_y^{\alpha_2} w_M| \le
C_w K_w^{\alpha_1 + \alpha_2} (\alpha_1 + \alpha_2)!$. -/
theorem exists_outerSeries_cauchy_bound {Ω : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ Cw > 0, ∃ Kw > 0, ∃ K3w > 0,
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ε * ((2 * M + 2 : ℕ) : ℝ) < K3w →
        ∀ α₁ α₂ : ℕ, ∀ pt ∈ closure Ω,
          |planarIteratedPartial α₁ α₂ (outerSeries cb b f ε M) pt.1 pt.2| ≤
            Cw * Kw ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) ∧
          |planarIteratedPartial α₁ α₂ (outerSeries cb b f ε M) pt.1 pt.2| ≤
            Cw * Kw ^ (α₁ + α₂) * ((max (α₁ + α₂) 1).factorial : ℝ) := by
  obtain ⟨Cw0, hCw0, Aw, hAw, Bw, hBw, hw_bd⟩ := exists_outerTerm_factorial_bound hbf hcb hb_lo
  rcases hbf with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  let K3w : ℝ := (4 * (Aw + 1))⁻¹
  refine ⟨2 * Cw0, by positivity, 2 * Bw, by positivity, K3w, by positivity,
    fun ε hε M hM α₁ α₂ pt hpt ↦ ?_⟩
  suffices hmain : |planarIteratedPartial α₁ α₂ (outerSeries cb b f ε M) pt.1 pt.2| ≤
      2 * Cw0 * (2 * Bw) ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) by
    exact ⟨hmain, by rwa [max_one_factorial_eq]⟩
  let n : ℕ := α₁ + α₂
  have hcd : ∀ j ∈ Finset.range (M + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ ε ^ (2 * j) * outerTerm cb b f j p) :=
    fun j _ ↦ contDiff_const.mul (contDiff_outerTerm hcb hb_cd hf_cd j)
  have heq : outerSeries cb b f ε M =
      fun p ↦ ∑ j ∈ Finset.range (M + 1), ε ^ (2 * j) * outerTerm cb b f j p :=
    funext (outerSeries_apply cb b f ε M)
  rw [heq, planarIteratedPartial_fun_sum _ hcd α₁ α₂ pt.1 pt.2]
  have hratio : Aw * (2 * ε * ((2 * M + 2 : ℕ) : ℝ)) ^ 2 ≤ 1 / 2 := by
    have hprod_le : 2 * (Aw + 1) * ε * ((2 * M + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
      have h1 : 2 * (Aw + 1) * (ε * ((2 * M + 2 : ℕ) : ℝ)) ≤ 2 * (Aw + 1) * K3w :=
        mul_le_mul_of_nonneg_left hM.le (by positivity)
      have h2 : 2 * (Aw + 1) * K3w = 1 / 2 := by
        dsimp [K3w]
        have hne : Aw + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      linarith
    have hAw_le : Aw ≤ (Aw + 1) ^ 2 := by nlinarith
    have hsq_le : (2 * (Aw + 1) * ε * ((2 * M + 2 : ℕ) : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod_le 2
    calc Aw * (2 * ε * ((2 * M + 2 : ℕ) : ℝ)) ^ 2
        ≤ (Aw + 1) ^ 2 * (2 * ε * ((2 * M + 2 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hAw_le (by positivity)
      _ = (2 * (Aw + 1) * ε * ((2 * M + 2 : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) ^ 2 := hsq_le
      _ ≤ 1 / 2 := by norm_num
  have hterm : ∀ j ∈ Finset.range (M + 1),
      |planarIteratedPartial α₁ α₂ (fun p ↦ ε ^ (2 * j) * outerTerm cb b f j p) pt.1 pt.2| ≤
        Cw0 * (2 * Bw) ^ n * (n.factorial : ℝ) * ((1 / 2 : ℝ)) ^ j := fun j hj ↦ by
    have hjM : 2 * j ≤ 2 * M + 2 := by
      have := Finset.mem_range.mp hj
      omega
    rw [planarIteratedPartial_const_mul, abs_mul, abs_of_nonneg (pow_nonneg hε.le (2 * j))]
    have hj_bd := hw_bd j α₁ α₂ pt hpt
    have hfac1 := add_factorial_le_two_pow_mul n (2 * j)
    have hfac2 : ((2 * j).factorial : ℝ) ≤ ((2 * M + 2 : ℕ) : ℝ) ^ (2 * j) := by
      exact_mod_cast factorial_le_pow_of_le hjM
    have hfac_tot : ((n + 2 * j).factorial : ℝ) ≤
        (2 : ℝ) ^ n * (n.factorial : ℝ) * (2 * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * j) := by
      calc ((n + 2 * j).factorial : ℝ)
          ≤ (2 : ℝ) ^ (n + 2 * j) * (n.factorial : ℝ) * ((2 * j).factorial : ℝ) := hfac1
        _ ≤ (2 : ℝ) ^ (n + 2 * j) * (n.factorial : ℝ) * ((2 * M + 2 : ℕ) : ℝ) ^ (2 * j) :=
            mul_le_mul_of_nonneg_left hfac2 (by positivity)
        _ = (2 : ℝ) ^ n * (n.factorial : ℝ) * (2 * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * j) := by
            rw [pow_add, mul_pow]; ring
    have hpow_j : ε ^ (2 * j) * Aw ^ j * (2 * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * j) ≤
        ((1 / 2 : ℝ)) ^ j := by
      have heq_j : ε ^ (2 * j) * Aw ^ j * (2 * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * j) =
          (Aw * (2 * ε * ((2 * M + 2 : ℕ) : ℝ)) ^ 2) ^ j := by
        rw [pow_mul ε 2 j, pow_mul (2 * ((2 * M + 2 : ℕ) : ℝ)) 2 j, ← mul_pow, ← mul_pow]
        congr 1; ring
      rw [heq_j]
      exact pow_le_pow_left₀ (by positivity) hratio j
    calc ε ^ (2 * j) * |planarIteratedPartial α₁ α₂ (outerTerm cb b f j) pt.1 pt.2|
        ≤ ε ^ (2 * j) * (Cw0 * Aw ^ j * Bw ^ n * ((n + 2 * j).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hj_bd (by positivity)
      _ ≤ ε ^ (2 * j) * (Cw0 * Aw ^ j * Bw ^ n *
            ((2 : ℝ) ^ n * (n.factorial : ℝ) * (2 * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * j))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfac_tot (by positivity)) (by positivity)
      _ = Cw0 * (2 * Bw) ^ n * (n.factorial : ℝ) *
            (ε ^ (2 * j) * Aw ^ j * (2 * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * j)) := by
          rw [mul_pow]; ring
      _ ≤ Cw0 * (2 * Bw) ^ n * (n.factorial : ℝ) * ((1 / 2 : ℝ)) ^ j :=
          mul_le_mul_of_nonneg_left hpow_j (by positivity)
  calc |∑ j ∈ Finset.range (M + 1),
          planarIteratedPartial α₁ α₂ (fun p ↦ ε ^ (2 * j) * outerTerm cb b f j p) pt.1 pt.2|
      ≤ ∑ j ∈ Finset.range (M + 1),
          |planarIteratedPartial α₁ α₂ (fun p ↦ ε ^ (2 * j) * outerTerm cb b f j p) pt.1 pt.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (M + 1), Cw0 * (2 * Bw) ^ n * (n.factorial : ℝ) * ((1 / 2 : ℝ)) ^ j :=
        Finset.sum_le_sum hterm
    _ = Cw0 * (2 * Bw) ^ n * (n.factorial : ℝ) *
          ∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ)) ^ j := by rw [← Finset.mul_sum]
    _ ≤ Cw0 * (2 * Bw) ^ n * (n.factorial : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (sum_half_pow_le (M + 1)) (by positivity)
    _ = 2 * Cw0 * (2 * Bw) ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := by dsimp [n]; ring

/-- **Outer PDE residual derivative bound on $\overline{\Omega}$ without $\varepsilon^{-1}$
loss**: there exist $K_{\mathrm{res}} > 0$ (independent of $l, \varepsilon, M$) and
$C_{\mathrm{res}}(l) > 0$ (independent of $\varepsilon, M$) such that for all $\varepsilon > 0$,
$M \in \mathbb{N}$, $\beta_1 + \beta_2 \le l$, and $x \in \overline{\Omega}$,
$|\partial_x^{\beta_1} \partial_y^{\beta_2}((-\varepsilon^2 \Delta + b) w_M - f)(x)| \le
C_{\mathrm{res}}(l) (\varepsilon K_{\mathrm{res}} (2 M + 2))^{2 M + 2}$. -/
theorem exists_outerSeries_residual_bound {Ω : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ Kres > 0, ∃ Cres : ℕ → ℝ, (∀ l : ℕ, 0 < Cres l) ∧
      ∀ ε : ℝ, 0 < ε → ∀ M l β₁ β₂ : ℕ, β₁ + β₂ ≤ l → ∀ pt ∈ closure Ω,
        |planarIteratedPartial β₁ β₂
            (fun x ↦ reactionDiffusionOp2D ε b (outerSeries cb b f ε M) x - f x) pt.1 pt.2| ≤
          Cres l * (ε * Kres * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
  obtain ⟨Cw, hCw, Aw, hAw, Bw, hBw, hw_bd⟩ := exists_outerTerm_factorial_bound hbf hcb hb_lo
  rcases hbf with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  let Aw1 : ℝ := max Aw 1
  let Bw1 : ℝ := max Bw 1
  let Kres : ℝ := 2 * Aw1
  let Cres : ℕ → ℝ := fun l ↦ 2 * Cw * Bw1 ^ (l + 2) * (2 : ℝ) ^ l * (l.factorial : ℝ)
  refine ⟨Kres, by positivity, Cres, fun l ↦ by dsimp [Cres]; positivity,
    fun ε hε M l β₁ β₂ hβl pt hpt ↦ ?_⟩
  rw [planarIteratedPartial_reactionDiffusionOp2D_outerSeries_sub_f hcb hb_cd hf_cd hb_lo ε M
    β₁ β₂ hpt, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hε.le _)]
  have hwM_cd := contDiff_outerTerm hcb hb_cd hf_cd M
  have hlap_le := abs_planarIteratedPartial_planarLaplacian_le hwM_cd (Cw * Aw ^ M) Bw (2 * M)
    β₁ β₂ (hw_bd M (β₁ + 2) β₂ pt hpt) (hw_bd M β₁ (β₂ + 2) pt hpt)
  have hAw_pow : Aw ^ M ≤ Aw1 ^ (2 * M + 2) :=
    (pow_le_pow_left₀ hAw.le (le_max_left Aw 1) M).trans
      (pow_le_pow_right₀ (le_max_right Aw 1) (by omega))
  have hBw_pow : Bw ^ 2 * Bw ^ (β₁ + β₂) ≤ Bw1 ^ (l + 2) := by
    rw [← pow_add, Nat.add_comm 2]
    exact (pow_le_pow_left₀ hBw.le (le_max_left Bw 1) (β₁ + β₂ + 2)).trans
      (pow_le_pow_right₀ (le_max_right Bw 1) (by omega))
  have hfac_mono : ((β₁ + β₂ + (2 * M + 2)).factorial : ℝ) ≤
      ((l + (2 * M + 2)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfac_split : ((l + (2 * M + 2)).factorial : ℝ) ≤
      (2 : ℝ) ^ l * (l.factorial : ℝ) *
        ((2 : ℝ) ^ (2 * M + 2) * ((2 * M + 2 : ℕ) : ℝ) ^ (2 * M + 2)) := by
    have hf1 := add_factorial_le_two_pow_mul l (2 * M + 2)
    have hf2 : ((2 * M + 2).factorial : ℝ) ≤ ((2 * M + 2 : ℕ) : ℝ) ^ (2 * M + 2) := by
      exact_mod_cast factorial_le_pow_of_le le_rfl
    calc ((l + (2 * M + 2)).factorial : ℝ)
        ≤ (2 : ℝ) ^ (l + (2 * M + 2)) * (l.factorial : ℝ) * ((2 * M + 2).factorial : ℝ) := hf1
      _ ≤ (2 : ℝ) ^ (l + (2 * M + 2)) * (l.factorial : ℝ) *
            ((2 * M + 2 : ℕ) : ℝ) ^ (2 * M + 2) :=
          mul_le_mul_of_nonneg_left hf2 (by positivity)
      _ = (2 : ℝ) ^ l * (l.factorial : ℝ) *
            ((2 : ℝ) ^ (2 * M + 2) * ((2 * M + 2 : ℕ) : ℝ) ^ (2 * M + 2)) := by
          rw [pow_add]; ring
  calc ε ^ (2 * M + 2) *
        |planarIteratedPartial β₁ β₂ (planarLaplacian (outerTerm cb b f M)) pt.1 pt.2|
      ≤ ε ^ (2 * M + 2) *
          ((2 * (Cw * Aw ^ M) * Bw ^ 2) * Bw ^ (β₁ + β₂) *
            ((β₁ + β₂ + (2 * M + 2)).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hlap_le (by positivity)
    _ = ε ^ (2 * M + 2) *
          (2 * Cw * Aw ^ M * (Bw ^ 2 * Bw ^ (β₁ + β₂)) *
            ((β₁ + β₂ + (2 * M + 2)).factorial : ℝ)) := by ring
    _ ≤ ε ^ (2 * M + 2) *
          (2 * Cw * Aw1 ^ (2 * M + 2) * Bw1 ^ (l + 2) *
            ((l + (2 * M + 2)).factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hAw_pow (by positivity)) hBw_pow
            (by positivity) (by positivity))
          hfac_mono (Nat.cast_nonneg _) (by positivity)
    _ ≤ ε ^ (2 * M + 2) *
          (2 * Cw * Aw1 ^ (2 * M + 2) * Bw1 ^ (l + 2) *
            ((2 : ℝ) ^ l * (l.factorial : ℝ) *
              ((2 : ℝ) ^ (2 * M + 2) * ((2 * M + 2 : ℕ) : ℝ) ^ (2 * M + 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac_split (by positivity))
          (by positivity)
    _ = Cres l * (ε * Kres * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
        dsimp [Cres, Kres]
        rw [mul_pow, mul_pow, mul_pow]
        ring

end SeriesCauchyAndResidual

/-! ### 4. Boundary Trace Smoothness, Periodicity, and Cauchy Bounds Along Collar Curves -/

section BoundaryTraces

private lemma mod_period_mem_Ico {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    θ - ((⌊θ / L⌋ : ℤ) : ℝ) * L ∈ Ico 0 L := by
  have h1 := (le_div_iff₀ hL).mp (Int.floor_le (θ / L))
  have h2 := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (θ / L))
  exact ⟨by linarith, by linarith⟩

private lemma boundary_curve_mem_closure {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) (θ : ℝ) :
    (X θ, Y θ) ∈ closure Ω := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hX_per : Function.Periodic X L := hchart.2.2.2.2.2.2.2.1
  have hY_per : Function.Periodic Y L := hchart.2.2.2.2.2.2.2.2.1
  have himg : (fun s ↦ (X s, Y s)) '' Ico 0 L = frontier Ω := hchart.2.2.2.2.2.2.2.2.2.2.2.1
  let k : ℤ := ⌊θ / L⌋
  let θ' : ℝ := θ - (k : ℝ) * L
  have hX_eq : X θ' = X θ := by simpa [θ', sub_eq_add_neg, neg_mul] using hX_per.int_mul (-k) θ
  have hY_eq : Y θ' = Y θ := by simpa [θ', sub_eq_add_neg, neg_mul] using hY_per.int_mul (-k) θ
  have hfr : (X θ, Y θ) ∈ frontier Ω := by
    rw [← himg]
    exact ⟨θ', mod_period_mem_Ico hchart.1 θ, Prod.ext hX_eq hY_eq⟩
  exact frontier_subset_closure hfr

private lemma exists_periodic_curve_cauchy_bound {L : ℝ} (hL : 0 < L) {X Y : ℝ → ℝ}
    (hX_an : AnalyticOnNhd ℝ X univ) (hY_an : AnalyticOnNhd ℝ Y univ)
    (hX_per : Function.Periodic X L) (hY_per : Function.Periodic Y L) :
    ∃ Cγ > 0, ∃ Bγ > 0, ∀ s : ℕ, ∀ θ : ℝ,
      ‖iteratedFDeriv ℝ s (fun t ↦ (X t, Y t)) θ‖ ≤ Cγ * Bγ ^ s * (s.factorial : ℝ) := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ (X t, Y t)
  have hγ_an : ∀ p : Icc (0 : ℝ) L, AnalyticAt ℝ γ p.1 := fun p ↦
    AnalyticAt.prod (hX_an p.1 (mem_univ _)) (hY_an p.1 (mem_univ _))
  choose r hr C₀ hC₀ B₀ hB₀ hbd using fun p : Icc (0 : ℝ) L ↦
    _root_.TauCeti.PDE.exists_norm_iteratedFDeriv_le_factorial_of_analyticAt (hγ_an p)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover (fun p : Icc (0 : ℝ) L ↦ ball p.1 (r p))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  have ht_ne : t.Nonempty := by
    rcases mem_iUnion₂.mp (ht (left_mem_Icc.mpr hL.le)) with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  let Cγ : ℝ := t.sup' ht_ne (fun i ↦ C₀ i + 1)
  let Bγ : ℝ := t.sup' ht_ne B₀
  have hCγ_pos : 0 < Cγ := by
    rcases ht_ne with ⟨i, hi⟩
    exact lt_of_lt_of_le (by linarith [hC₀ i]) (Finset.le_sup' (fun j ↦ C₀ j + 1) hi)
  have hBγ_pos : 0 < Bγ := by
    rcases ht_ne with ⟨i, hi⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (hB₀ i)) (Finset.le_sup' B₀ hi)
  have hγ_per : Function.Periodic γ L := fun u ↦ Prod.ext (hX_per u) (hY_per u)
  refine ⟨Cγ, hCγ_pos, Bγ, hBγ_pos, fun s θ ↦ ?_⟩
  let k : ℤ := ⌊θ / L⌋
  let θ' : ℝ := θ - (k : ℝ) * L
  have hθ'_cc : θ' ∈ Icc (0 : ℝ) L := Ico_subset_Icc_self (mod_period_mem_Ico hL θ)
  have hper_eq : ‖iteratedFDeriv ℝ s γ θ‖ = ‖iteratedFDeriv ℝ s γ θ'‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hshift := (hγ_per.iteratedDeriv s).int_mul (-k) θ
    have hθ_eq : θ + (-k : ℤ) * L = θ' := by simp [θ', sub_eq_add_neg, neg_mul]
    rw [hθ_eq] at hshift
    rw [hshift]
  rw [hper_eq]
  rcases mem_iUnion₂.mp (ht hθ'_cc) with ⟨i, hi, hball⟩
  have hCi : C₀ i ≤ Cγ := (by linarith : C₀ i ≤ C₀ i + 1).trans
    (Finset.le_sup' (fun j ↦ C₀ j + 1) hi)
  have hBi : B₀ i ≤ Bγ := Finset.le_sup' B₀ hi
  calc ‖iteratedFDeriv ℝ s γ θ'‖
      ≤ C₀ i * B₀ i ^ s * (s.factorial : ℝ) := hbd i s θ' hball
    _ ≤ Cγ * Bγ ^ s * (s.factorial : ℝ) := by
        have := hC₀ i
        have : 0 ≤ B₀ i := by linarith [hB₀ i]
        gcongr

/-- Global $C^\infty$ smoothness of the boundary trace $s \mapsto w_j(X(s), Y(s))$. -/
@[fun_prop]
theorem contDiff_outerTerm_boundary_trace {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ outerTerm cb b f j (X s, Y s)) :=
  (contDiff_outerTerm hcb hb hf j).comp (hX.prodMk hY)

/-- $L$-periodicity of the boundary trace $s \mapsto w_j(X(s), Y(s))$. -/
theorem periodic_outerTerm_boundary_trace (cb : ℝ) (b f : ℝ × ℝ → ℝ) {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (j : ℕ) :
    Function.Periodic (fun s ↦ outerTerm cb b f j (X s, Y s)) L :=
  fun s ↦ by simp [hX s, hY s]

/-- Global $C^\infty$ smoothness of the truncated series boundary trace
$s \mapsto w_M(X(s), Y(s))$. -/
@[fun_prop]
theorem contDiff_outerSeries_boundary_trace {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (ε : ℝ) (M : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ outerSeries cb b f ε M (X s, Y s)) :=
  (contDiff_outerSeries hcb hb hf ε M).comp (hX.prodMk hY)

/-- $L$-periodicity of the truncated series boundary trace $s \mapsto w_M(X(s), Y(s))$. -/
theorem periodic_outerSeries_boundary_trace (cb : ℝ) (b f : ℝ × ℝ → ℝ) {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ε : ℝ) (M : ℕ) :
    Function.Periodic (fun s ↦ outerSeries cb b f ε M (X s, Y s)) L :=
  fun s ↦ by simp [hX s, hY s]

/-- **Shifted Cauchy factorial bounds for boundary traces of `outerTerm` along $(X, Y)$.** -/
theorem exists_outerTerm_boundary_trace_bound {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ Ctr > 0, ∃ Atr > 0, ∃ Btr > 0, ∀ j q : ℕ, ∀ θ : ℝ,
      |iteratedDeriv q (fun s ↦ outerTerm cb b f j (X s, Y s)) θ| ≤
        Ctr * Atr ^ j * Btr ^ q * ((q + 2 * j).factorial : ℝ) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  obtain ⟨Cγ, hCγ, Bγ, hBγ, hγ_bd⟩ := exists_periodic_curve_cauchy_bound hchart.1
    hchart.2.2.1 hchart.2.2.2.1 hchart.2.2.2.2.2.2.2.1 hchart.2.2.2.2.2.2.2.2.1
  obtain ⟨Cw, hCw, Aw, hAw, Bw, hBw, hw_bd⟩ := exists_outerTerm_factorial_bound hbf hcb hb_lo
  rcases hbf with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  let Btr : ℝ := (4 * Bw) * Cγ * Bγ + 2 * Bγ
  refine ⟨Cw, hCw, Aw, hAw, Btr, by positivity, fun j q θ ↦ ?_⟩
  let γ : ℝ → ℝ × ℝ := fun s ↦ (X s, Y s)
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := hchart.2.2.2.2.1.prodMk hchart.2.2.2.2.2.1
  have hwj_cd := contDiff_outerTerm hcb hb_cd hf_cd j
  have hpt_cl : γ θ ∈ closure Ω := boundary_curve_mem_closure hcol θ
  have hg_bd : ∀ l : ℕ, l ≤ q →
      ‖iteratedFDeriv ℝ l (outerTerm cb b f j) (γ θ)‖ ≤
        (Cw * Aw ^ j) * (4 * Bw) ^ l * ((l + 2 * j).factorial : ℝ) := fun l _ ↦
    norm_iteratedFDeriv_le_of_planarIteratedPartial hwj_cd (by positivity) hBw.le (2 * j) l
      fun i hi ↦ by
        have hil : i + (l - i) = l :=
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        simpa only [hil] using hw_bd j i (l - i) (γ θ) hpt_cl
  have hcomp : (fun s ↦ outerTerm cb b f j (X s, Y s)) = outerTerm cb b f j ∘ γ := rfl
  rw [hcomp, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact norm_iteratedFDeriv_comp_le_factorial
    ((hwj_cd.contDiffAt (x := γ θ)).of_le (nat_le_top_enat_outer q))
    ((hγ_cd.contDiffAt (x := θ)).of_le (nat_le_top_enat_outer q))
    (by positivity) (by positivity) hCγ.le hBγ.le hg_bd (fun s _ _ ↦ hγ_bd s θ)

/-- **Uniform Cauchy factorial bounds for boundary traces of `outerSeries` along $(X, Y)$.** -/
theorem exists_outerSeries_boundary_trace_bound {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ Ctr > 0, ∃ Ktr > 0, ∃ K3w > 0,
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ε * ((2 * M + 2 : ℕ) : ℝ) < K3w →
        ∀ q : ℕ, ∀ θ : ℝ,
          |iteratedDeriv q (fun s ↦ outerSeries cb b f ε M (X s, Y s)) θ| ≤
            Ctr * Ktr ^ q * (q.factorial : ℝ) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  obtain ⟨Cγ, hCγ, Bγ, hBγ, hγ_bd⟩ := exists_periodic_curve_cauchy_bound hchart.1
    hchart.2.2.1 hchart.2.2.2.1 hchart.2.2.2.2.2.2.2.1 hchart.2.2.2.2.2.2.2.2.1
  obtain ⟨Cw, hCw, Kw, hKw, K3w, hK3w, hw_bd⟩ := exists_outerSeries_cauchy_bound hbf hcb hb_lo
  rcases hbf with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  let Ktr : ℝ := (4 * Kw) * Cγ * Bγ + 2 * Bγ
  refine ⟨Cw, hCw, Ktr, by positivity, K3w, hK3w, fun ε hε M hM q θ ↦ ?_⟩
  let γ : ℝ → ℝ × ℝ := fun s ↦ (X s, Y s)
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := hchart.2.2.2.2.1.prodMk hchart.2.2.2.2.2.1
  have hwM_cd := contDiff_outerSeries hcb hb_cd hf_cd ε M
  have hpt_cl : γ θ ∈ closure Ω := boundary_curve_mem_closure hcol θ
  have hg_bd : ∀ l : ℕ, l ≤ q →
      ‖iteratedFDeriv ℝ l (outerSeries cb b f ε M) (γ θ)‖ ≤
        Cw * (4 * Kw) ^ l * ((l + 0).factorial : ℝ) := fun l _ ↦
    norm_iteratedFDeriv_le_of_planarIteratedPartial hwM_cd hCw.le hKw.le 0 l fun i hi ↦ by
      have hil : i + (l - i) = l :=
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa only [hil, Nat.add_zero] using (hw_bd ε hε M hM i (l - i) (γ θ) hpt_cl).1
  have hcomp : (fun s ↦ outerSeries cb b f ε M (X s, Y s)) = outerSeries cb b f ε M ∘ γ := rfl
  rw [hcomp, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simpa only [Nat.add_zero] using norm_iteratedFDeriv_comp_le_factorial
    ((hwM_cd.contDiffAt (x := γ θ)).of_le (nat_le_top_enat_outer q))
    ((hγ_cd.contDiffAt (x := θ)).of_le (nat_le_top_enat_outer q))
    hCw.le (by positivity) hCγ.le hBγ.le hg_bd (fun s _ _ ↦ hγ_bd s θ)

end BoundaryTraces

end PaperLib.SingularReactionDiffusion

end
