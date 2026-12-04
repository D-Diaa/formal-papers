/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CollinearGradientEstimate
public import PaperLib.Geometry.Riemannian.TashiroRigidity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Gradient and Scalar-Curvature Estimates for Complete Gradient Schouten Solitons

This module establishes the one-dimensional differential-inequality slope bounds underlying
Borges's gradient and scalar-curvature estimates on complete gradient Schouten solitons (Valter
Borges, *On complete gradient Schouten solitons*, Nonlinear Analysis 221 (2022), 112883), proves
the dimension-$2$ case unconditionally via Tashiro's Euclidean rigidity theorem, and verifies
Euclidean Gaussian witnesses together with completeness and $\lambda \ne 0$ sharpness
counterexamples.

On a smooth Riemannian manifold $(M^n, g)$ ($n \ge 2$), the gradient Schouten soliton equation with
soliton constant $\lambda \in \mathbb{R}$ and potential $f \in C^\infty(M)$ reads
$$
  \mathrm{Ric} + \mathrm{Hess}\,f = \left(\frac{R}{2(n - 1)} + \lambda\right) g.
$$
Along any normalized regular gradient flow line, $b(s) = \|\nabla f(\alpha(s))\|^2$ satisfies
$(b' - 2\lambda)(b' - 4\lambda) \le b\,b''$, forcing $2\lambda \le b' \le 4\lambda$ (for
$\lambda > 0$) by completeness. Combined with
`PaperLib.Geometry.Riemannian.CollinearGradientEstimate`, this yields global extremality,
unboundedness, scalar-curvature bounds, and two-sided quadratic gradient estimates.

## Main declarations

- `Manifold.schoutenODE_upper_slope_bound`, `Manifold.schoutenODE_lower_dichotomy`:
  one-dimensional exponential slope growth and lower dichotomy for positive solutions of
  $(b' - 2\lambda)(b' - 4\lambda) \le b\,b''$ ($\lambda > 0$).
- `Manifold.borgesGradientEstimate_of_finrank_eq_two`: unconditional dimension-$2$ gradient and
  scalar-curvature estimates via Tashiro's Euclidean rigidity theorem.
- `Manifold.borgesGradientEstimate_gaussian_euclideanSpace`: positive non-trivial witness on
  $\mathbb{R}^n$ ($n \ge 2$) for all $\lambda \ne 0$.
- `Manifold.borgesGradientEstimate_openUnitBall_sharpness`: completeness sharpness on the open
  Euclidean unit ball $B_1(0) \subset \mathbb{R}^n$ ($n \ge 2$, $\lambda > 0$).
- `Manifold.borgesGradientEstimate_linear_zero_lam_sharpness`: sharpness of $\lambda \ne 0$ for
  linear coordinate potentials on $\mathbb{R}^n$ ($n \ge 2$).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
  TopologicalSpace
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. One-dimensional differential inequality slope bounds -/

section SchoutenODE

private theorem le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hg_cont : ContinuousOn g (Icc a c))
    (hg_deriv : ∀ t ∈ Ioo a c, HasDerivAt g (g' t) t)
    (hg_nn : ∀ t ∈ Ioo a c, 0 ≤ g' t) : g a ≤ g c := by
  rcases hac.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_deriv
    have h0 := hg_nn ξ hξ
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at h0
    linarith

private theorem le_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hg_cont : ContinuousOn g (Icc a c))
    (hg_deriv : ∀ t ∈ Ioo a c, HasDerivAt g (g' t) t)
    (hg_np : ∀ t ∈ Ioo a c, g' t ≤ 0) : g c ≤ g a := by
  have h := le_of_hasDerivAt_nonneg (g := fun t ↦ -g t) hac hg_cont.neg
    (fun t ht ↦ (hg_deriv t ht).neg) (fun t ht ↦ neg_nonneg.mpr (hg_np t ht))
  linarith

private theorem hasDerivAt_schoutenQuotient {S : Set ℝ} (hS : IsOpen S) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 2 b S) (hdb_cd : ContDiffOn ℝ 1 (deriv b) S) (lam : ℝ)
    {t : ℝ} (ht : t ∈ S) (hbt : b t ≠ 0) (hb't : deriv b t ≠ 2 * lam) :
    HasDerivAt (fun s ↦ (deriv b s - 4 * lam) ^ 2 / (b s * (deriv b s - 2 * lam)))
      ((deriv b t - 4 * lam) * deriv b t *
        (b t * deriv (deriv b) t - (deriv b t - 2 * lam) * (deriv b t - 4 * lam)) /
        (b t * (deriv b t - 2 * lam)) ^ 2) t := by
  have hbs : ContDiffAt ℝ 2 b t := hb.contDiffAt (hS.mem_nhds ht)
  have hdb : HasDerivAt b (deriv b t) t := (hbs.differentiableAt (by simp)).hasDerivAt
  have hd2 : HasDerivAt (deriv b) (deriv (deriv b) t) t :=
    ((hdb_cd.contDiffAt (hS.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hnum : HasDerivAt (fun s ↦ (deriv b s - 4 * lam) ^ 2)
      (2 * (deriv b t - 4 * lam) ^ (2 - 1) * deriv (deriv b) t) t :=
    (hd2.sub_const (4 * lam)).pow 2
  have hden : HasDerivAt (fun s ↦ b s * (deriv b s - 2 * lam))
      (deriv b t * (deriv b t - 2 * lam) + b t * deriv (deriv b) t) t :=
    hdb.mul (hd2.sub_const (2 * lam))
  refine (hnum.div hden (mul_ne_zero hbt (sub_ne_zero.mpr hb't))).congr_deriv ?_
  congr 1
  norm_num
  ring

/-- **Super-critical upper slope growth**: if $b \in C^2(S)$ is positive on an open preconnected
interval $S \subseteq \mathbb{R}$, satisfies $(b' - 2\lambda)(b' - 4\lambda) \le b\,b''$ with
$\lambda > 0$, and $b'(s_0) > 4\lambda$ at $s_0 \in S$, then there exists $c > 0$ such that
$b(s) \ge b(s_0)$ and $b'(s) \ge c\,b(s)$ for all $s \in S$ with $s \ge s_0$. -/
theorem schoutenODE_upper_slope_bound {S : Set ℝ} (hS : IsOpen S) (hS_pre : IsPreconnected S)
    {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 2 b S)
    (hb_pos : ∀ s ∈ S, 0 < b s)
    (hode : ∀ s ∈ S, (deriv b s - 2 * lam) * (deriv b s - 4 * lam) ≤ b s * deriv (deriv b) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hb's₀ : 4 * lam < deriv b s₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ S, s₀ ≤ s → b s₀ ≤ b s ∧ c * b s ≤ deriv b s := by
  have hdb_cd : ContDiffOn ℝ 1 (deriv b) S :=
    ((contDiffOn_succ_iff_derivWithin (n := 1) hS.uniqueDiffOn).mp hb).2.2.congr
      fun t ht ↦ (derivWithin_of_isOpen hS ht).symm
  have hb'_gt : ∀ s ∈ S, s₀ ≤ s → 4 * lam < deriv b s := by
    intro s₁ hs₁ hs₀s₁
    by_contra! hle
    have hIcc : Icc s₀ s₁ ⊆ S := hS_pre.ordConnected.out hs₀ hs₁
    let K : Set ℝ := {t ∈ Icc s₀ s₁ | deriv b t ≤ 4 * lam}
    have hKne : K.Nonempty := ⟨s₁, ⟨hs₀s₁, le_rfl⟩, hle⟩
    have hKbdd : BddBelow K := ⟨s₀, fun t ht ↦ ht.1.1⟩
    set tstar := sInf K
    have ht0 : s₀ ≤ tstar := le_csInf hKne fun t ht ↦ ht.1.1
    have ht1 : tstar ≤ s₁ := csInf_le hKbdd ⟨⟨hs₀s₁, le_rfl⟩, hle⟩
    have htS : tstar ∈ S := hIcc ⟨ht0, ht1⟩
    have hbtstar_le : deriv b tstar ≤ 4 * lam := by
      by_contra! hgt
      have hcont : ContinuousAt (deriv b) tstar :=
        (hdb_cd.contDiffAt (hS.mem_nhds htS)).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (hcont.eventually (isOpen_Ioi.mem_nhds hgt))
      obtain ⟨u, huK, hut⟩ := (csInf_lt_iff hKbdd hKne).mp (lt_add_of_pos_right tstar hδ)
      have hut_ge : tstar ≤ u := csInf_le hKbdd huK
      have hdist : dist u tstar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hut_ge)]
        linarith
      exact not_lt_of_ge huK.2 (hball hdist)
    have hlt_tstar : s₀ < tstar := lt_of_le_of_ne ht0 fun h ↦ by linarith [h ▸ hb's₀]
    let g : ℝ → ℝ := fun t ↦ b t * (deriv b t - 4 * lam)
    have hIcc_t : Icc s₀ tstar ⊆ S := fun t ht ↦ hIcc ⟨ht.1, ht.2.trans ht1⟩
    have hg_cont : ContinuousOn g (Icc s₀ tstar) :=
      (hb.continuousOn.mul (hdb_cd.continuousOn.sub continuousOn_const)).mono hIcc_t
    have hg_le : g s₀ ≤ g tstar := le_of_hasDerivAt_nonneg (g := g) hlt_tstar.le hg_cont
      (fun t ht ↦ by
        have ht_mem : t ∈ S := hIcc_t ⟨ht.1.le, ht.2.le⟩
        have hdb : HasDerivAt b (deriv b t) t :=
          ((hb.contDiffAt (hS.mem_nhds ht_mem)).differentiableAt (by simp)).hasDerivAt
        have hd2 : HasDerivAt (deriv b) (deriv (deriv b) t) t :=
          ((hdb_cd.contDiffAt (hS.mem_nhds ht_mem)).differentiableAt one_ne_zero).hasDerivAt
        exact hdb.mul (hd2.sub_const (4 * lam)))
      (fun t ht ↦ by
        have ht_mem : t ∈ S := hIcc_t ⟨ht.1.le, ht.2.le⟩
        have ht_notK : t ∉ K := fun hK ↦ not_lt_of_ge (csInf_le hKbdd hK) ht.2
        have ht_gt : 4 * lam < deriv b t := by
          by_contra! hc
          exact ht_notK ⟨⟨ht.1.le, ht.2.le.trans ht1⟩, hc⟩
        have ho := hode t ht_mem
        nlinarith)
    have hgs₀_pos : 0 < g s₀ := mul_pos (hb_pos s₀ hs₀) (sub_pos.mpr hb's₀)
    have hgtstar_np : g tstar ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hb_pos tstar htS).le (sub_nonpos.mpr hbtstar_le)
    linarith
  let Q : ℝ → ℝ := fun t ↦ (deriv b t - 4 * lam) ^ 2 / (b t * (deriv b t - 2 * lam))
  have hc_pos : 0 < Q s₀ := div_pos (sq_pos_of_pos (sub_pos.mpr hb's₀))
    (mul_pos (hb_pos s₀ hs₀) (by linarith))
  refine ⟨Q s₀, hc_pos, fun s hs hs₀s ↦ ?_⟩
  have hIcc : Icc s₀ s ⊆ S := hS_pre.ordConnected.out hs₀ hs
  have hb_mono : b s₀ ≤ b s := le_of_hasDerivAt_nonneg hs₀s (hb.continuousOn.mono hIcc)
    (fun t ht ↦ ((hb.contDiffAt (hS.mem_nhds (hIcc ⟨ht.1.le, ht.2.le⟩))).differentiableAt
      (by simp)).hasDerivAt)
    (fun t ht ↦ by linarith [hb'_gt t (hIcc ⟨ht.1.le, ht.2.le⟩) ht.1.le])
  have hQ_cont : ContinuousOn Q (Icc s₀ s) := by
    refine (((hdb_cd.continuousOn.sub continuousOn_const).pow 2).mono hIcc).div
      ((hb.continuousOn.mul (hdb_cd.continuousOn.sub continuousOn_const)).mono hIcc)
      fun t ht ↦ mul_ne_zero (hb_pos t (hIcc ht)).ne' ?_
    have := hb'_gt t (hIcc ht) ht.1
    linarith
  have hQ_mono : Q s₀ ≤ Q s := le_of_hasDerivAt_nonneg (g := Q) hs₀s hQ_cont
    (fun t ht ↦ by
      have ht_mem : t ∈ S := hIcc ⟨ht.1.le, ht.2.le⟩
      have hgt := hb'_gt t ht_mem ht.1.le
      exact hasDerivAt_schoutenQuotient hS hb hdb_cd lam ht_mem (hb_pos t ht_mem).ne'
        (by linarith))
    (fun t ht ↦ by
      have ht_mem : t ∈ S := hIcc ⟨ht.1.le, ht.2.le⟩
      have hgt := hb'_gt t ht_mem ht.1.le
      have ho := hode t ht_mem
      have hnum_nn : 0 ≤ (deriv b t - 4 * lam) * deriv b t *
          (b t * deriv (deriv b) t - (deriv b t - 2 * lam) * (deriv b t - 4 * lam)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      exact div_nonneg hnum_nn (sq_nonneg _))
  have hbs_pos : 0 < b s := hb_pos s hs
  have hb's_gt : 4 * lam < deriv b s := hb'_gt s hs hs₀s
  have hden_pos : 0 < deriv b s - 2 * lam := by linarith
  have hprod : Q s₀ * b s ≤ (deriv b s - 4 * lam) ^ 2 / (deriv b s - 2 * lam) := by
    have hm := mul_le_mul_of_nonneg_right hQ_mono hbs_pos.le
    dsimp only [Q] at hm
    have heq : (deriv b s - 4 * lam) ^ 2 / (b s * (deriv b s - 2 * lam)) * b s =
        (deriv b s - 4 * lam) ^ 2 / (deriv b s - 2 * lam) := by
      field_simp [hbs_pos.ne', hden_pos.ne']
    rwa [heq] at hm
  have hquot_lt : (deriv b s - 4 * lam) ^ 2 / (deriv b s - 2 * lam) ≤ deriv b s := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  exact ⟨hb_mono, hprod.trans hquot_lt⟩

/-- **Sub-critical lower dichotomy**: if $b \in C^2(S)$ is positive on an open preconnected
interval $S \subseteq \mathbb{R}$, satisfies $(b' - 2\lambda)(b' - 4\lambda) \le b\,b''$ with
$\lambda > 0$, and $b'(s_0) < 2\lambda$ at $s_0 \in S$, then either $S \cap (-\infty, s_0]$ is
bounded below with $b$ uniformly bounded away from zero there, or there exist $s_1 \in S$
($s_1 \le s_0$) and $c > 0$ such that $b(s) \ge b(s_1)$ and $b'(s) \le -c\,b(s)$ for all
$s \in S$ with $s \le s_1$. -/
theorem schoutenODE_lower_dichotomy {S : Set ℝ} (hS : IsOpen S) (hS_pre : IsPreconnected S)
    {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 2 b S)
    (hb_pos : ∀ s ∈ S, 0 < b s)
    (hode : ∀ s ∈ S, (deriv b s - 2 * lam) * (deriv b s - 4 * lam) ≤ b s * deriv (deriv b) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) (hb's₀ : deriv b s₀ < 2 * lam) :
    (∃ B c_low : ℝ, 0 < c_low ∧ ∀ s ∈ S, s ≤ s₀ → B ≤ s ∧ c_low ≤ b s) ∨
      (∃ s₁ ∈ S, s₁ ≤ s₀ ∧ ∃ c : ℝ, 0 < c ∧
        ∀ s ∈ S, s ≤ s₁ → b s₁ ≤ b s ∧ deriv b s ≤ -c * b s) := by
  have hdb_cd : ContDiffOn ℝ 1 (deriv b) S :=
    ((contDiffOn_succ_iff_derivWithin (n := 1) hS.uniqueDiffOn).mp hb).2.2.congr
      fun t ht ↦ (derivWithin_of_isOpen hS ht).symm
  let u : ℝ → ℝ := fun t ↦ b t * (deriv b t - 2 * lam)
  have hu_cont : ContinuousOn u S :=
    hb.continuousOn.mul (hdb_cd.continuousOn.sub continuousOn_const)
  have hu_deriv : ∀ t ∈ S, HasDerivAt u
      (deriv b t * (deriv b t - 2 * lam) + b t * deriv (deriv b) t) t := fun t ht ↦ by
    have hdb : HasDerivAt b (deriv b t) t :=
      ((hb.contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (deriv b) (deriv (deriv b) t) t :=
      ((hdb_cd.contDiffAt (hS.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    exact hdb.mul (hd2.sub_const (2 * lam))
  have hu_deriv_ge : ∀ t ∈ S,
      2 * (deriv b t - 2 * lam) ^ 2 ≤
        deriv b t * (deriv b t - 2 * lam) + b t * deriv (deriv b) t := fun t ht ↦ by
    have ho := hode t ht
    nlinarith
  set A : ℝ := -u s₀
  have hA_pos : 0 < A := by
    dsimp only [A, u]
    have := hb_pos s₀ hs₀
    nlinarith
  have hu_le : ∀ s ∈ S, s ≤ s₀ → u s ≤ -A := fun s hs hss₀ ↦ by
    have hIcc : Icc s s₀ ⊆ S := hS_pre.ordConnected.out hs hs₀
    have hm := le_of_hasDerivAt_nonneg (g := u) hss₀ (hu_cont.mono hIcc)
      (fun t ht ↦ hu_deriv t (hIcc ⟨ht.1.le, ht.2.le⟩))
      (fun t ht ↦ le_trans (by positivity) (hu_deriv_ge t (hIcc ⟨ht.1.le, ht.2.le⟩)))
    dsimp only [A]
    linarith
  have hb'_lt : ∀ s ∈ S, s ≤ s₀ → deriv b s < 2 * lam := fun s hs hss₀ ↦ by
    have hus := hu_le s hs hss₀
    have hbs := hb_pos s hs
    dsimp only [u] at hus
    by_contra! hge
    have : 0 ≤ b s * (deriv b s - 2 * lam) := mul_nonneg hbs.le (sub_nonneg.mpr hge)
    linarith
  have hb'_mono : ∀ {r s : ℝ}, r ∈ S → s ∈ S → r ≤ s → s ≤ s₀ → deriv b r ≤ deriv b s := by
    intro r s hr hs hrs hss₀
    have hIcc : Icc r s ⊆ S := hS_pre.ordConnected.out hr hs
    exact le_of_hasDerivAt_nonneg hrs (hdb_cd.continuousOn.mono hIcc)
      (fun t ht ↦ ((hdb_cd.contDiffAt (hS.mem_nhds (hIcc ⟨ht.1.le, ht.2.le⟩))).differentiableAt
        one_ne_zero).hasDerivAt)
      (fun t ht ↦ by
        have htS : t ∈ S := hIcc ⟨ht.1.le, ht.2.le⟩
        have hlt2 := hb'_lt t htS (ht.2.le.trans hss₀)
        have hprod_pos : 0 < (deriv b t - 2 * lam) * (deriv b t - 4 * lam) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have ho := hode t htS
        have hbt := hb_pos t htS
        exact nonneg_of_mul_nonneg_right (le_trans hprod_pos.le ho) hbt)
  by_cases hall_nn : ∀ s ∈ S, s ≤ s₀ → 0 ≤ deriv b s
  · left
    refine ⟨s₀ - b s₀ ^ 2 / (2 * A), A / (2 * lam), div_pos hA_pos (by positivity),
      fun s hs hss₀ ↦ ?_⟩
    have hIcc : Icc s s₀ ⊆ S := hS_pre.ordConnected.out hs hs₀
    have hus := hu_le s hs hss₀
    have hbs_nn : 0 ≤ deriv b s := hall_nn s hs hss₀
    have hbs_pos : 0 < b s := hb_pos s hs
    have hlow_b : A / (2 * lam) ≤ b s := by
      rw [div_le_iff₀ (by positivity)]
      dsimp only [u] at hus
      have : 0 ≤ b s * deriv b s := mul_nonneg hbs_pos.le hbs_nn
      linarith
    have hb_le_s₀ : ∀ t ∈ Icc s s₀, b t ≤ b s₀ := fun t ht ↦
      le_of_hasDerivAt_nonneg ht.2 (hb.continuousOn.mono (fun r hr ↦ hIcc ⟨ht.1.trans hr.1, hr.2⟩))
        (fun r hr ↦ ((hb.contDiffAt (hS.mem_nhds (hIcc ⟨ht.1.trans hr.1.le, hr.2.le⟩))
          ).differentiableAt (by simp)).hasDerivAt)
        (fun r hr ↦ hall_nn r (hIcc ⟨ht.1.trans hr.1.le, hr.2.le⟩) hr.2.le)
    let φ : ℝ → ℝ := fun t ↦ -(u t)⁻¹ - (2 / b s₀ ^ 2) * t
    have hbs₀_pos : 0 < b s₀ := hb_pos s₀ hs₀
    have hφ_cont : ContinuousOn φ (Icc s s₀) := by
      refine (ContinuousOn.inv₀ (hu_cont.mono hIcc) fun t ht ↦ ?_).neg.sub
        (continuousOn_const.mul continuousOn_id)
      have := hu_le t (hIcc ht) ht.2
      linarith
    have hφ_le : φ s ≤ φ s₀ := le_of_hasDerivAt_nonneg (g := φ) hss₀ hφ_cont
      (fun t ht ↦ by
        have htS : t ∈ S := hIcc ⟨ht.1.le, ht.2.le⟩
        have hut : u t ≠ 0 := by linarith [hu_le t htS ht.2.le]
        have hd_inv := ((hu_deriv t htS).inv hut).neg
        have hd_lin : HasDerivAt (fun r ↦ (2 / b s₀ ^ 2) * r) (2 / b s₀ ^ 2) t :=
          ((hasDerivAt_id' t).const_mul (2 / b s₀ ^ 2)).congr_deriv (mul_one _)
        exact hd_inv.sub hd_lin)
      (fun t ht ↦ by
        have htS : t ∈ S := hIcc ⟨ht.1.le, ht.2.le⟩
        have hbt_pos : 0 < b t := hb_pos t htS
        have hbt_le : b t ≤ b s₀ := hb_le_s₀ t ⟨ht.1.le, ht.2.le⟩
        have hge := hu_deriv_ge t htS
        have h1 : 2 / b s₀ ^ 2 ≤ 2 / b t ^ 2 :=
          div_le_div_of_nonneg_left two_pos.le (sq_pos_of_pos hbt_pos)
            (pow_le_pow_left₀ hbt_pos.le hbt_le 2)
        have h2 : 2 / b t ^ 2 = 2 * (deriv b t - 2 * lam) ^ 2 / u t ^ 2 := by
          have hd_ne : deriv b t - 2 * lam ≠ 0 := sub_ne_zero.mpr (hb'_lt t htS ht.2.le).ne
          dsimp only [u]
          field_simp [hbt_pos.ne', hd_ne]
        have h3 : 2 * (deriv b t - 2 * lam) ^ 2 / u t ^ 2 ≤
            -(-(deriv b t * (deriv b t - 2 * lam) + b t * deriv (deriv b) t) / u t ^ 2) := by
          rw [neg_div, neg_neg]
          exact div_le_div_of_nonneg_right hge (sq_nonneg _)
        linarith)
    have hus_inv_pos : 0 < -(u s)⁻¹ := by
      have : u s < 0 := by linarith
      exact neg_pos.mpr (inv_lt_zero.mpr this)
    have hus₀_inv : -(u s₀)⁻¹ = A⁻¹ := by
      have hneg : u s₀ = -A := by dsimp [A]; ring
      rw [hneg, inv_neg, neg_neg]
    dsimp only [φ] at hφ_le
    rw [hus₀_inv] at hφ_le
    have hineq : (2 / b s₀ ^ 2) * (s₀ - s) ≤ A⁻¹ := by linarith
    have hs_ge : s₀ - b s₀ ^ 2 / (2 * A) ≤ s := by
      have hmul := mul_le_mul_of_nonneg_left hineq (div_nonneg (sq_nonneg (b s₀)) two_pos.le)
      have hL : b s₀ ^ 2 / 2 * (2 / b s₀ ^ 2 * (s₀ - s)) = s₀ - s := by
        field_simp [hbs₀_pos.ne']
      have hR : b s₀ ^ 2 / 2 * A⁻¹ = b s₀ ^ 2 / (2 * A) := by
        field_simp [hA_pos.ne']
      linarith
    exact ⟨hs_ge, hlow_b⟩
  · right
    push Not at hall_nn
    obtain ⟨s₁, hs₁, hs₁s₀, hb's₁_neg⟩ := hall_nn
    set c₁ : ℝ := -deriv b s₁
    have hc₁_pos : 0 < c₁ := neg_pos.mpr hb's₁_neg
    let R_Q : ℝ → ℝ := fun t ↦ (deriv b t - 4 * lam) ^ 2 / (b t * (2 * lam - deriv b t))
    have hc₂_pos : 0 < R_Q s₁ := div_pos
      (sq_pos_of_ne_zero (by linarith))
      (mul_pos (hb_pos s₁ hs₁) (by linarith))
    set fac : ℝ := (1 + 4 * lam / c₁) ^ 2
    have hfac_pos : 0 < fac := sq_pos_of_pos (by positivity)
    refine ⟨s₁, hs₁, hs₁s₀, R_Q s₁ / fac, div_pos hc₂_pos hfac_pos, fun s hs hss₁ ↦ ?_⟩
    have hIcc : Icc s s₁ ⊆ S := hS_pre.ordConnected.out hs hs₁
    have hb'_le_s₁ : ∀ t ∈ Icc s s₁, deriv b t ≤ -c₁ := fun t ht ↦ by
      have := hb'_mono (hIcc ht) hs₁ ht.2 hs₁s₀
      dsimp only [c₁]
      linarith
    have hb_ge : b s₁ ≤ b s := le_of_hasDerivAt_nonpos hss₁ (hb.continuousOn.mono hIcc)
      (fun t ht ↦ ((hb.contDiffAt (hS.mem_nhds (hIcc ⟨ht.1.le, ht.2.le⟩))).differentiableAt
        (by simp)).hasDerivAt)
      (fun t ht ↦ by linarith [hb'_le_s₁ t ⟨ht.1.le, ht.2.le⟩])
    have hRQ_eq : ∀ t, R_Q t = -((deriv b t - 4 * lam) ^ 2 / (b t * (deriv b t - 2 * lam))) := by
      intro t
      dsimp only [R_Q]
      rw [← div_neg, show -(b t * (deriv b t - 2 * lam)) = b t * (2 * lam - deriv b t) by ring]
    have hRQ_cont : ContinuousOn R_Q (Icc s s₁) := by
      refine (((hdb_cd.continuousOn.sub continuousOn_const).pow 2).mono hIcc).div
        ((hb.continuousOn.mul (continuousOn_const.sub hdb_cd.continuousOn)).mono hIcc)
        fun t ht ↦ mul_ne_zero (hb_pos t (hIcc ht)).ne' ?_
      have := hb'_le_s₁ t ht
      linarith
    have hRQ_ge : R_Q s₁ ≤ R_Q s := le_of_hasDerivAt_nonpos (g := R_Q) hss₁ hRQ_cont
      (fun t ht ↦ by
        have htS : t ∈ S := hIcc ⟨ht.1.le, ht.2.le⟩
        have hlt := hb'_le_s₁ t ⟨ht.1.le, ht.2.le⟩
        have hq := (hasDerivAt_schoutenQuotient hS hb hdb_cd lam htS (hb_pos t htS).ne'
          (by linarith)).neg
        exact hq.congr_of_eventuallyEq (Eventually.of_forall hRQ_eq))
      (fun t ht ↦ by
        have htS : t ∈ S := hIcc ⟨ht.1.le, ht.2.le⟩
        have hlt := hb'_le_s₁ t ⟨ht.1.le, ht.2.le⟩
        have ho := hode t htS
        have hnum_nn : 0 ≤ (deriv b t - 4 * lam) * deriv b t *
            (b t * deriv (deriv b) t - (deriv b t - 2 * lam) * (deriv b t - 4 * lam)) :=
          mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
        exact neg_nonpos.mpr (div_nonneg hnum_nn (sq_nonneg _)))
    have hbs_pos : 0 < b s := hb_pos s hs
    set v : ℝ := -deriv b s
    have hv_ge : c₁ ≤ v := by
      have := hb'_le_s₁ s ⟨le_rfl, hss₁⟩
      dsimp only [v]
      linarith
    have hv_pos : 0 < v := hc₁_pos.trans_le hv_ge
    have hprod : R_Q s₁ * b s ≤ (v + 4 * lam) ^ 2 / (v + 2 * lam) := by
      have hm := mul_le_mul_of_nonneg_right hRQ_ge hbs_pos.le
      dsimp only [R_Q] at hm
      have heq : (deriv b s - 4 * lam) ^ 2 / (b s * (2 * lam - deriv b s)) * b s =
          (v + 4 * lam) ^ 2 / (v + 2 * lam) := by
        have h1 : (deriv b s - 4 * lam) ^ 2 = (v + 4 * lam) ^ 2 := by dsimp [v]; ring
        have h2 : 2 * lam - deriv b s = v + 2 * lam := by dsimp [v]; ring
        rw [h1, h2]
        field_simp [hbs_pos.ne', (by linarith : v + 2 * lam ≠ 0)]
      rwa [heq] at hm
    have hv_lin : v + 4 * lam ≤ (1 + 4 * lam / c₁) * v := by
      have hdiv : 4 * lam / c₁ * c₁ = 4 * lam := div_mul_cancel₀ _ hc₁_pos.ne'
      have hm : 4 * lam / c₁ * c₁ ≤ 4 * lam / c₁ * v :=
        mul_le_mul_of_nonneg_left hv_ge (by positivity)
      linarith
    have hquot_le : (v + 4 * lam) ^ 2 / (v + 2 * lam) ≤ fac * v := by
      rw [div_le_iff₀ (by linarith : 0 < v + 2 * lam)]
      have hsq : (v + 4 * lam) ^ 2 ≤ ((1 + 4 * lam / c₁) * v) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hv_lin 2
      have hv2 : fac * v ^ 2 ≤ fac * v * (v + 2 * lam) := by
        have : v ^ 2 ≤ v * (v + 2 * lam) := by nlinarith
        nlinarith
      calc (v + 4 * lam) ^ 2 ≤ ((1 + 4 * lam / c₁) * v) ^ 2 := hsq
        _ = fac * v ^ 2 := by dsimp [fac]; ring
        _ ≤ fac * v * (v + 2 * lam) := hv2
    have hcomb : R_Q s₁ * b s ≤ fac * v := hprod.trans hquot_le
    have hdiv : R_Q s₁ / fac * b s ≤ v := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hfac_pos]
      linarith
    exact ⟨hb_ge, by dsimp [v] at hdiv; linarith⟩

end SchoutenODE

/-! ### 2. Unconditional dimension-2 Schouten soliton estimates -/

section DimensionTwo

/-- **Unconditional dimension-2 Schouten soliton estimates**: on any complete, connected,
boundaryless smooth Riemannian $2$-manifold $(M^2, g)$, every solution $f \in C^\infty(M)$ to the
gradient Schouten soliton equation with $\lambda \ne 0$ satisfies $\mathrm{Hess}\,f = \lambda g$,
forcing $(M^2, g)$ to be globally isometric to $\mathbb{R}^2$ (hence scalar-flat and noncompact)
and $f$ to be a radial quadratic potential satisfying all gradient, extremum, unboundedness, and
scalar-curvature estimates under standard Lean axioms. -/
theorem borgesGradientEstimate_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {f : M → ℝ} {lam : ℝ}
    (hdim : Module.finrank ℝ E = 2)
    (hlam : lam ≠ 0)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hpde : ∀ (x : M) (u v : TangentSpace I x),
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v + hessian I f x u v =
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x /
          (2 * ((Module.finrank ℝ E : ℝ) - 1)) + lam) * inner ℝ u v) :
    (0 < lam →
      (∃ x₀ : M, IsMinOn f Set.univ x₀) ∧
      (∀ C : ℝ, ∃ x : M, C < f x) ∧
      (∀ x : M, 0 ≤ lam * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x ∧
        lam * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x ≤
          2 * ((Module.finrank ℝ E : ℝ) - 1) * lam ^ 2) ∧
      (∀ x₀ : M, IsMinOn f Set.univ x₀ → ∀ x : M,
        2 * lam * (f x - f x₀) ≤ ‖mgradient I f x‖ ^ 2 ∧
          ‖mgradient I f x‖ ^ 2 ≤ 4 * lam * (f x - f x₀))) ∧
    (lam < 0 →
      (∃ x₀ : M, IsMaxOn f Set.univ x₀) ∧
      (∀ C : ℝ, ∃ x : M, f x < C) ∧
      (∀ x : M, 0 ≤ lam * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x ∧
        lam * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x ≤
          2 * ((Module.finrank ℝ E : ℝ) - 1) * lam ^ 2) ∧
      (∀ x₀ : M, IsMaxOn f Set.univ x₀ → ∀ x : M,
        2 * lam * (f x - f x₀) ≤ ‖mgradient I f x‖ ^ 2 ∧
          ‖mgradient I f x‖ ^ 2 ≤ 4 * lam * (f x - f x₀))) := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection
    (E := E) (H := H) (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero
    (E := E) (H := H) (M := M) I
  have hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v := by
    intro x u v
    have hx : Module.finrank ℝ (TangentSpace I x) = 2 :=
      (TauCeti.finrank_tangentSpace (I := I) x).trans hdim
    have hsec := cov.hasSectionalCurvatureAt_scalarCurvature_div_two hmc hx
    have hric_op := hsec.ricciTensor_eq ht
    have hric : cov.ricciTensor x u v = (cov.scalarCurvature x / 2) * inner ℝ u v := by
      have h1 := congrArg (fun B ↦ B u v) hric_op
      simp only [LinearMap.smul_apply, smul_eq_mul, hx, innerₗ_apply_apply] at h1
      linarith
    have hp : cov.ricciTensor x u v + hessian I f x u v =
        (cov.scalarCurvature x / 2 + lam) * inner ℝ u v := by
      have hp0 := hpde x u v
      rw [hdim] at hp0
      have htwo : (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
      change cov.ricciTensor x u v + hessian I f x u v =
        (cov.scalarCurvature x / (2 * (((2 : ℕ) : ℝ) - 1)) + lam) * inner ℝ u v at hp0
      rwa [htwo] at hp0
    linarith [hp, hric]
  obtain ⟨Φ, c, -, hc, hfΦ⟩ :=
    exists_riemannianIsometry_euclideanSpace_of_hessian_eq hdim hf hlam hhess
  have hR : ∀ x : M, cov.scalarCurvature x = 0 := fun x ↦ by
    have hmap := Φ.isLocalRiemannianIsometry.scalarCurvature_map (Φ.symm x)
    rw [Φ.apply_symm_apply x] at hmap
    rw [hmap]
    exact scalarCurvature_leviCivitaConnection_model_space (Φ.symm x)
  have hR_bds : ∀ x : M, 0 ≤ lam * cov.scalarCurvature x ∧
      lam * cov.scalarCurvature x ≤ 2 * ((Module.finrank ℝ E : ℝ) - 1) * lam ^ 2 := fun x ↦ by
    rw [hR x, mul_zero, hdim]
    exact ⟨le_rfl, by positivity⟩
  have hgrad_sq (x : M) : ‖mgradient I f x‖ ^ 2 = 2 * lam * (f x - f (Φ 0)) := by
    let v := Φ.symm x
    have hfv : Φ v = x := Φ.apply_symm_apply x
    have hcomp : f ∘ Φ = fun w : EuclideanSpace ℝ (Fin 2) ↦ (lam / 2) * ‖w‖ ^ 2 + c :=
      funext hfΦ
    have hmf := Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp (x := v)
      (hf.mdifferentiable (by simp) (Φ v))
    have hsq : ‖mgradient I f x‖ ^ 2 = lam ^ 2 * ‖v‖ ^ 2 := by
      rw [← hfv, ← hmf, Φ.norm_mfderiv v, ← real_inner_self_eq_norm_sq,
        inner_tangentSpace_vectorSpace, hcomp, mgradient_euclidean_quadratic]
      change inner ℝ (lam • v) (lam • v) = _
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hdiff : f x - f (Φ 0) = (lam / 2) * ‖v‖ ^ 2 := by
      rw [← hfv, hfΦ v, hc]
      ring
    rw [hsq, hdiff]
    ring
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨fun hlam_pos ↦ ?_, fun hlam_neg ↦ ?_⟩
  · have hmin0 : IsMinOn f Set.univ (Φ 0) := fun x _ ↦ by
      change f (Φ 0) ≤ f x
      have h1 := hfΦ (Φ.symm x)
      rw [Φ.apply_symm_apply x, hc] at h1
      have hnn : 0 ≤ (lam / 2) * ‖Φ.symm x‖ ^ 2 := by positivity
      linarith
    refine ⟨⟨Φ 0, hmin0⟩, fun C ↦ ?_, hR_bds, fun x₀ hx₀ x ↦ ?_⟩
    · let r : ℝ := max 1 (2 * (C - f (Φ 0) + 1) / lam)
      have hr1 : 1 ≤ r := le_max_left _ _
      have hr_nonneg : 0 ≤ r := zero_le_one.trans hr1
      have hr_bound : C - f (Φ 0) + 1 ≤ (lam / 2) * r ^ 2 := by
        have h1 : 2 * (C - f (Φ 0) + 1) / lam ≤ r := le_max_right _ _
        have h2 : C - f (Φ 0) + 1 ≤ (lam / 2) * r := by
          rw [div_le_iff₀ hlam_pos] at h1
          linarith
        have hrr : r ≤ r ^ 2 := by nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_left hrr (by positivity))
      refine ⟨Φ (r • e₀), ?_⟩
      rw [hfΦ, hc, norm_smul, Real.norm_of_nonneg hr_nonneg, he₀, mul_one]
      linarith
    · have hfx₀ : f x₀ = f (Φ 0) :=
        le_antisymm (hx₀ (Set.mem_univ (Φ 0))) (hmin0 (Set.mem_univ x₀))
      have hnn : 0 ≤ 2 * lam * (f x - f (Φ 0)) := by
        have : f (Φ 0) ≤ f x := hfx₀ ▸ hx₀ (Set.mem_univ x)
        nlinarith
      rw [hgrad_sq x, hfx₀]
      exact ⟨le_rfl, by linarith⟩
  · have hmax0 : IsMaxOn f Set.univ (Φ 0) := fun x _ ↦ by
      change f x ≤ f (Φ 0)
      have h1 := hfΦ (Φ.symm x)
      rw [Φ.apply_symm_apply x, hc] at h1
      have hnp : (lam / 2) * ‖Φ.symm x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖Φ.symm x‖]
      linarith
    refine ⟨⟨Φ 0, hmax0⟩, fun C ↦ ?_, hR_bds, fun x₀ hx₀ x ↦ ?_⟩
    · let r : ℝ := max 1 (2 * (f (Φ 0) - C + 1) / (-lam))
      have hr1 : 1 ≤ r := le_max_left _ _
      have hr_nonneg : 0 ≤ r := zero_le_one.trans hr1
      have hneg_pos : 0 < -lam := neg_pos.mpr hlam_neg
      have hr_bound : f (Φ 0) - C + 1 ≤ (-lam / 2) * r ^ 2 := by
        have h1 : 2 * (f (Φ 0) - C + 1) / (-lam) ≤ r := le_max_right _ _
        have h2 : f (Φ 0) - C + 1 ≤ (-lam / 2) * r := by
          rw [div_le_iff₀ hneg_pos] at h1
          linarith
        have hrr : r ≤ r ^ 2 := by nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_left hrr (by positivity))
      refine ⟨Φ (r • e₀), ?_⟩
      rw [hfΦ, hc, norm_smul, Real.norm_of_nonneg hr_nonneg, he₀, mul_one]
      linarith
    · have hfx₀ : f x₀ = f (Φ 0) :=
        le_antisymm (hmax0 (Set.mem_univ x₀)) (hx₀ (Set.mem_univ (Φ 0)))
      have hnn : 0 ≤ 2 * lam * (f x - f (Φ 0)) := by
        have : f x ≤ f (Φ 0) := hfx₀ ▸ hx₀ (Set.mem_univ x)
        nlinarith
      rw [hgrad_sq x, hfx₀]
      exact ⟨le_rfl, by linarith⟩

end DimensionTwo

/-! ### 3. Calibration and sharpness witnesses -/

section Witnesses

private theorem nontrivial_euclideanSpace_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, by omega⟩) h
    simp at this⟩⟩

/-- **Positive Gaussian witness on $\mathbb{R}^n$ ($n \ge 2$)**: the quadratic potential
$f(x) = \frac{\lambda}{2}\|x\|^2 + c$ ($\lambda \ne 0$) on Euclidean space satisfies all global
extremum, unboundedness, scalar-curvature, and gradient bounds under standard Lean axioms. -/
theorem borgesGradientEstimate_gaussian_euclideanSpace {n : ℕ} (hn : 2 ≤ n)
    {lam : ℝ} (hlam : lam ≠ 0) (c : ℝ) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (lam / 2) * ‖x‖ ^ 2 + c
    Nontrivial (EuclideanSpace ℝ (Fin n)) ∧ NoncompactSpace (EuclideanSpace ℝ (Fin n)) ∧
      2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ∧
      (∃ x y : EuclideanSpace ℝ (Fin n), f x ≠ f y) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) x),
        (CovariantDerivative.leviCivitaConnection (𝓡 n)
          (EuclideanSpace ℝ (Fin n))).ricciTensor x u v + hessian (𝓡 n) f x u v =
          ((CovariantDerivative.leviCivitaConnection (𝓡 n)
            (EuclideanSpace ℝ (Fin n))).scalarCurvature x /
              (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1)) + lam) *
            inner ℝ u v) ∧
      (0 < lam →
        (∃ x₀ : EuclideanSpace ℝ (Fin n), IsMinOn f Set.univ x₀) ∧
        (∀ C : ℝ, ∃ x : EuclideanSpace ℝ (Fin n), C < f x) ∧
        (∀ x : EuclideanSpace ℝ (Fin n),
          0 ≤ lam * (CovariantDerivative.leviCivitaConnection (𝓡 n)
            (EuclideanSpace ℝ (Fin n))).scalarCurvature x ∧
          lam * (CovariantDerivative.leviCivitaConnection (𝓡 n)
            (EuclideanSpace ℝ (Fin n))).scalarCurvature x ≤
            2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1) * lam ^ 2) ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin n), IsMinOn f Set.univ x₀ →
          ∀ x : EuclideanSpace ℝ (Fin n),
            2 * lam * (f x - f x₀) ≤ ‖mgradient (𝓡 n) f x‖ ^ 2 ∧
              ‖mgradient (𝓡 n) f x‖ ^ 2 ≤ 4 * lam * (f x - f x₀))) ∧
      (lam < 0 →
        (∃ x₀ : EuclideanSpace ℝ (Fin n), IsMaxOn f Set.univ x₀) ∧
        (∀ C : ℝ, ∃ x : EuclideanSpace ℝ (Fin n), f x < C) ∧
        (∀ x : EuclideanSpace ℝ (Fin n),
          0 ≤ lam * (CovariantDerivative.leviCivitaConnection (𝓡 n)
            (EuclideanSpace ℝ (Fin n))).scalarCurvature x ∧
          lam * (CovariantDerivative.leviCivitaConnection (𝓡 n)
            (EuclideanSpace ℝ (Fin n))).scalarCurvature x ≤
            2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1) * lam ^ 2) ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin n), IsMaxOn f Set.univ x₀ →
          ∀ x : EuclideanSpace ℝ (Fin n),
            2 * lam * (f x - f x₀) ≤ ‖mgradient (𝓡 n) f x‖ ^ 2 ∧
              ‖mgradient (𝓡 n) f x‖ ^ 2 ≤ 4 * lam * (f x - f x₀))) := by
  intro f
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_two_le hn
  have hnc_space : NoncompactSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnc : ∃ x y : EuclideanSpace ℝ (Fin n), f x ≠ f y := by
    refine ⟨e₀, 0, ?_⟩
    simp only [f, he₀, one_pow, mul_one, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    intro h
    exact hlam (by linarith)
  have hsmooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const).contMDiff
  have hpde : ∀ (x : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) x),
      (CovariantDerivative.leviCivitaConnection (𝓡 n)
        (EuclideanSpace ℝ (Fin n))).ricciTensor x u v + hessian (𝓡 n) f x u v =
        ((CovariantDerivative.leviCivitaConnection (𝓡 n)
          (EuclideanSpace ℝ (Fin n))).scalarCurvature x /
            (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1)) + lam) *
          inner ℝ u v := fun x u v ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x,
      scalarCurvature_leviCivitaConnection_model_space x]
    simp [f, hessian_euclidean_quadratic n lam c x u v]
  have hR_bds : ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ lam * (CovariantDerivative.leviCivitaConnection (𝓡 n)
        (EuclideanSpace ℝ (Fin n))).scalarCurvature x ∧
      lam * (CovariantDerivative.leviCivitaConnection (𝓡 n)
        (EuclideanSpace ℝ (Fin n))).scalarCurvature x ≤
        2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1) * lam ^ 2 := fun x ↦ by
    rw [scalarCurvature_leviCivitaConnection_model_space x, mul_zero, finrank_euclideanSpace_fin]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨le_rfl, by nlinarith [sq_nonneg lam]⟩
  have hgrad_sq (x : EuclideanSpace ℝ (Fin n)) :
      ‖mgradient (𝓡 n) f x‖ ^ 2 = 2 * lam * (f x - f 0) := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace,
      mgradient_euclidean_quadratic]
    change inner ℝ (lam • x) (lam • x) = _
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [f, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    ring
  refine ⟨hnt, hnc_space, hfin, hnc, hsmooth, hpde, fun hlam_pos ↦ ?_, fun hlam_neg ↦ ?_⟩
  · have hmin0 : IsMinOn f Set.univ 0 := fun x _ ↦ by
      change f 0 ≤ f x
      dsimp only [f]
      simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
      have hnn : 0 ≤ (lam / 2) * ‖x‖ ^ 2 := by positivity
      linarith
    refine ⟨⟨0, hmin0⟩, fun C ↦ ?_, hR_bds, fun x₀ hx₀ x ↦ ?_⟩
    · let r : ℝ := max 1 (2 * (C - f 0 + 1) / lam)
      have hr1 : 1 ≤ r := le_max_left _ _
      have hr_nonneg : 0 ≤ r := zero_le_one.trans hr1
      have hr_bound : C - f 0 + 1 ≤ (lam / 2) * r ^ 2 := by
        have h1 : 2 * (C - f 0 + 1) / lam ≤ r := le_max_right _ _
        have h2 : C - f 0 + 1 ≤ (lam / 2) * r := by
          rw [div_le_iff₀ hlam_pos] at h1
          linarith
        have hrr : r ≤ r ^ 2 := by nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_left hrr (by positivity))
      refine ⟨r • e₀, ?_⟩
      simp only [f, norm_smul, Real.norm_of_nonneg hr_nonneg, he₀, mul_one]
      simp only [f, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hr_bound ⊢
      linarith
    · have hfx₀ : f x₀ = f 0 :=
        le_antisymm (hx₀ (Set.mem_univ 0)) (hmin0 (Set.mem_univ x₀))
      have hnn : 0 ≤ 2 * lam * (f x - f 0) := by
        have : f 0 ≤ f x := hfx₀ ▸ hx₀ (Set.mem_univ x)
        nlinarith
      rw [hgrad_sq x, hfx₀]
      exact ⟨le_rfl, by linarith⟩
  · have hmax0 : IsMaxOn f Set.univ 0 := fun x _ ↦ by
      change f x ≤ f 0
      dsimp only [f]
      simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
      have hnp : (lam / 2) * ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖]
      linarith
    refine ⟨⟨0, hmax0⟩, fun C ↦ ?_, hR_bds, fun x₀ hx₀ x ↦ ?_⟩
    · let r : ℝ := max 1 (2 * (f 0 - C + 1) / (-lam))
      have hr1 : 1 ≤ r := le_max_left _ _
      have hr_nonneg : 0 ≤ r := zero_le_one.trans hr1
      have hneg_pos : 0 < -lam := neg_pos.mpr hlam_neg
      have hr_bound : f 0 - C + 1 ≤ (-lam / 2) * r ^ 2 := by
        have h1 : 2 * (f 0 - C + 1) / (-lam) ≤ r := le_max_right _ _
        have h2 : f 0 - C + 1 ≤ (-lam / 2) * r := by
          rw [div_le_iff₀ hneg_pos] at h1
          linarith
        have hrr : r ≤ r ^ 2 := by nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_left hrr (by positivity))
      refine ⟨r • e₀, ?_⟩
      simp only [f, norm_smul, Real.norm_of_nonneg hr_nonneg, he₀, mul_one]
      simp only [f, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hr_bound ⊢
      linarith
    · have hfx₀ : f x₀ = f 0 :=
        le_antisymm (hmax0 (Set.mem_univ x₀)) (hx₀ (Set.mem_univ 0))
      have hnn : 0 ≤ 2 * lam * (f x - f 0) := by
        have : f x ≤ f 0 := hfx₀ ▸ hx₀ (Set.mem_univ x)
        nlinarith
      rw [hgrad_sq x, hfx₀]
      exact ⟨le_rfl, by linarith⟩

/-- **Completeness sharpness on the open unit ball $B_1(0) \subset \mathbb{R}^n$ ($n \ge 2$)**:
$B_1(0)$ with the restricted Euclidean metric is connected and noncompact (and incomplete), and
$f(x) = \frac{\lambda}{2}\|x\|^2$ ($\lambda > 0$) is smooth, nonconstant, and solves the gradient
Schouten soliton equation, yet remains strictly bounded above by $\lambda / 2$. -/
theorem borgesGradientEstimate_openUnitBall_sharpness {n : ℕ} (hn : 2 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    let U := euclideanOpenUnitBall n
    let f : U → ℝ := fun x ↦ (lam / 2) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2
    IsRiemannianManifold (𝓡 n) U ∧ ConnectedSpace U ∧ NoncompactSpace U ∧ ¬CompleteSpace U ∧
      (∃ x y : U, f x ≠ f y) ∧ ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧
      (∀ (x : U) (u v : TangentSpace (𝓡 n) x),
        (CovariantDerivative.leviCivitaConnection (𝓡 n) U).ricciTensor x u v +
            hessian (𝓡 n) f x u v =
          ((CovariantDerivative.leviCivitaConnection (𝓡 n) U).scalarCurvature x /
            (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1)) + lam) *
            inner ℝ u v) ∧
      (∀ x : U, f x < lam / 2) ∧ ¬(∀ C : ℝ, ∃ x : U, C < f x) := by
  intro U f
  have hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin n))) := convex_ball 0 1
  have hriem : IsRiemannianManifold (𝓡 n) U := U.isRiemannianManifold_of_convex hconv
  have hconn : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    ⟨⟨0, zero_mem_euclideanOpenUnitBall n⟩, hconv.isPreconnected⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnot_closed : ¬IsClosed (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro hcl
    have hmem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, he₀]
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, hcl.closure_eq,
      Metric.mem_ball, dist_zero_right, he₀] at hmem
    linarith
  have hnoncomp : NoncompactSpace U := ⟨fun hcomp ↦ by
    have hc : IsCompact (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      have himg : (Subtype.val : U → EuclideanSpace ℝ (Fin n)) '' Set.univ =
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        ext y
        exact ⟨fun ⟨z, _, hzy⟩ ↦ hzy ▸ z.2, fun hy ↦ ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩⟩
      rw [← himg]
      exact hcomp.image continuous_subtype_val
    exact hnot_closed hc.isClosed⟩
  have hnot_comp : ¬CompleteSpace U := fun hcomp ↦ by
    have hcs : IsComplete (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      change IsComplete (U : Set (EuclideanSpace ℝ (Fin n)))
      exact completeSpace_coe_iff_isComplete.mp hcomp
    exact hnot_closed hcs.isClosed
  have hmem_half : (1 / 2 : ℝ) • e₀ ∈ U := by
    change (1 / 2 : ℝ) • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), he₀]
    norm_num
  have hnc : ∃ x y : U, f x ≠ f y := by
    refine ⟨⟨(1 / 2 : ℝ) • e₀, hmem_half⟩, ⟨0, zero_mem_euclideanOpenUnitBall n⟩, ?_⟩
    have hval1 : f ⟨(1 / 2 : ℝ) • e₀, hmem_half⟩ = lam / 8 := by
      simp only [f, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀, mul_one]
      ring
    have hval0 : f ⟨0, zero_mem_euclideanOpenUnitBall n⟩ = 0 := by
      simp [f]
    rw [hval1, hval0]
    exact div_ne_zero hlam.ne' (by norm_num)
  let F₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (lam / 2) * ‖y‖ ^ 2 + 0
  have hF₀_cd : ContDiff ℝ ∞ F₀ := (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const
  have hι : TauCeti.IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (Subtype.val : U → _) :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun x ↦ mfderiv_subtype_val (I := 𝓡 n) x ▸
        ⟨tangentSpaceOpenEquiv x, rfl⟩
      inner_mfderiv := fun x v w ↦ by rw [mfderiv_subtype_val, inner_tangentSpace_open]; rfl }
  have hf_eq : f = F₀ ∘ Subtype.val := by
    ext x
    simp [f, F₀]
  have hsmooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f := hf_eq ▸ hF₀_cd.contMDiff.comp hι.contMDiff
  have hpde : ∀ (x : U) (u v : TangentSpace (𝓡 n) x),
      (CovariantDerivative.leviCivitaConnection (𝓡 n) U).ricciTensor x u v +
          hessian (𝓡 n) f x u v =
        ((CovariantDerivative.leviCivitaConnection (𝓡 n) U).scalarCurvature x /
          (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1)) + lam) *
          inner ℝ u v := fun x u v ↦ by
    have hric : (CovariantDerivative.leviCivitaConnection (𝓡 n) U).ricciTensor x u v = 0 := by
      rw [← hι.ricciTensor_mfderiv x u v, ricciTensor_leviCivitaConnection_model_space]
      rfl
    have hscal : (CovariantDerivative.leviCivitaConnection (𝓡 n) U).scalarCurvature x = 0 := by
      rw [← hι.scalarCurvature_map x, scalarCurvature_leviCivitaConnection_model_space]
    have hhess : hessian (𝓡 n) f x u v = lam * inner ℝ u v := by
      rw [hf_eq]
      exact hessian_comp_isLocalRiemannianIsometry_eq_smul_inner hι
        (hF₀_cd.contMDiff.of_le (by simp)) (hessian_euclidean_quadratic n lam 0) x u v
    rw [hric, hscal, hhess]
    simp
  have hlt : ∀ x : U, f x < lam / 2 := fun x ↦ by
    have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1 := by
      have hx' : (x : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1 := x.2
      rwa [Metric.mem_ball, dist_zero_right] at hx'
    have hxsq : ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
    dsimp only [f]
    nlinarith
  have hbdd : ¬(∀ C : ℝ, ∃ x : U, C < f x) := fun h ↦ by
    obtain ⟨x, hx⟩ := h (lam / 2)
    exact (hlt x).not_ge hx.le
  exact ⟨hriem, hconn, hnoncomp, hnot_comp, hnc, hsmooth, hpde, hlt, hbdd⟩

/-- **Sharpness of $\lambda \ne 0$ for linear potentials on $\mathbb{R}^n$ ($n \ge 2$)**: the
linear coordinate function $f(x) = x_0$ on complete noncompact $\mathbb{R}^n$ is smooth and
nonconstant and solves the gradient Schouten soliton equation with $\lambda = 0$, yet admits
neither a global minimum nor a global maximum. -/
theorem borgesGradientEstimate_linear_zero_lam_sharpness {n : ℕ} (hn : 2 ≤ n) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ x.ofLp ⟨0, by omega⟩
    NoncompactSpace (EuclideanSpace ℝ (Fin n)) ∧
      (∃ x y : EuclideanSpace ℝ (Fin n), f x ≠ f y) ∧ ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) x),
        (CovariantDerivative.leviCivitaConnection (𝓡 n)
          (EuclideanSpace ℝ (Fin n))).ricciTensor x u v + hessian (𝓡 n) f x u v =
          ((CovariantDerivative.leviCivitaConnection (𝓡 n)
            (EuclideanSpace ℝ (Fin n))).scalarCurvature x /
              (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1)) + 0) *
            inner ℝ u v) ∧
      (¬∃ x₀ : EuclideanSpace ℝ (Fin n), IsMinOn f Set.univ x₀) ∧
      (¬∃ x₀ : EuclideanSpace ℝ (Fin n), IsMaxOn f Set.univ x₀) := by
  intro f
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_two_le hn
  have hnc_space : NoncompactSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
  have hf_eq : f = L := rfl
  have hsmooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f := hf_eq ▸ L.contDiff.contMDiff
  have hnc : ∃ x y : EuclideanSpace ℝ (Fin n), f x ≠ f y := by
    refine ⟨e₀, 0, ?_⟩
    simp [f, e₀]
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin n),
      mgradient (𝓡 n) f y = (e₀ : TangentSpace (𝓡 n) y) := fun y ↦ by
    apply (NormedSpace.fromTangentSpace y).injective
    apply ext_inner_right ℝ
    intro v
    conv_lhs =>
      rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply v,
        ← inner_tangentSpace_vectorSpace]
    rw [inner_mgradient, mvfderiv_eq_fderiv, hf_eq, L.fderiv]
    change L v = inner ℝ e₀ v
    rw [EuclideanSpace.inner_single_left]
    simp [L]
  have hpde : ∀ (x : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) x),
      (CovariantDerivative.leviCivitaConnection (𝓡 n)
        (EuclideanSpace ℝ (Fin n))).ricciTensor x u v + hessian (𝓡 n) f x u v =
        ((CovariantDerivative.leviCivitaConnection (𝓡 n)
          (EuclideanSpace ℝ (Fin n))).scalarCurvature x /
            (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1)) + 0) *
          inner ℝ u v := fun x u v ↦ by
    have hG : mgradient (𝓡 n) f = fun _ : EuclideanSpace ℝ (Fin n) ↦ e₀ :=
      funext hgrad
    have hcov : CovariantDerivative.leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (mgradient (𝓡 n) f) x u = 0 := by
      rw [hG]
      exact congrArg (fun T ↦ T u)
        (leviCivitaConnection_const_model_space (F := EuclideanSpace ℝ (Fin n)) e₀ x)
    have hhess : hessian (𝓡 n) f x u v = 0 := by
      rw [hessian_def, hcov, inner_zero_left]
    rw [ricciTensor_leviCivitaConnection_model_space x,
      scalarCurvature_leviCivitaConnection_model_space x, hhess]
    simp
  have hLe₀ : L e₀ = 1 := by simp [L, e₀, EuclideanSpace.single]
  have hno_min : ¬∃ x₀ : EuclideanSpace ℝ (Fin n), IsMinOn f Set.univ x₀ := by
    rintro ⟨x₀, hx₀⟩
    have hle : f x₀ ≤ f (x₀ - e₀) := hx₀ (Set.mem_univ (x₀ - e₀))
    rw [hf_eq, map_sub, hLe₀] at hle
    linarith
  have hno_max : ¬∃ x₀ : EuclideanSpace ℝ (Fin n), IsMaxOn f Set.univ x₀ := by
    rintro ⟨x₀, hx₀⟩
    have hle : f (x₀ + e₀) ≤ f x₀ := hx₀ (Set.mem_univ (x₀ + e₀))
    rw [hf_eq, map_add, hLe₀] at hle
    linarith
  exact ⟨hnc_space, hnc, hsmooth, hpde, hno_min, hno_max⟩

end Witnesses

end Manifold
