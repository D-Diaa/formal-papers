/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianApprox
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianTruncation
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential

import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMollify
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCompare
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianHarnack
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianMass
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianRadial

/-!
# Lower Wolff Potential Estimate for Continuous $k$-Hessian Dirichlet Solutions

Establishes the Trudinger–Wang lower truncated Wolff potential estimate controlling
$\mathcal{W}_{2k/(k+1),\, k+1,\, N}^{\bar{\nu}|_\Omega,\, R_0}(x_0)$ by the oscillation of a
locally continuous finite Dirichlet solution $\bar{v}$ on $B(x_0, 8 R_0) \Subset \Omega$, for
all integers $1 \le k \le N$:

1. **Scale-invariant smooth truncation** (`TauCeti.PDE.smoothTruncScaled`): $C^3(\mathbb{R})$
   convex nondecreasing truncation $\gamma_M^{\mathrm{sc}}(t) = (M/2)\gamma_2(2t/M)$ preserving
   $k$-admissibility and identity on $[-M/2, \infty)$.
2. **One-scale lower mass bound** (`TauCeti.PDE.integral_kHessianOp_ball_half_le`): for
   smooth $k$-admissible $h \in C^3(\mathbb{R}^{n+1})$, solving $F_k[w] \approx \eta F_k[h]$
   on $B(x_0, 4R)$, combining stability, Weak Harnack (`avg_neg_le_inf_of_isKAdmissible`), local
   maximum principle (`sup_neg_le_avg_of_almostKHarmonic`), rescaled smooth truncation, and
   iterated IBP (`integral_kHessianOp_ball_le_mul_avg`) yields
   $\int_{B(x_0, R/2)} F_k[h] \le C R^{N - 2k} (\sup_{B_{4R}} h - \sup_{B_R} h)^k$.
3. **Dyadic telescoping and passage to weak Dirichlet solutions**
   (`TauCeti.PDE.wolff_integral_le_ballOsc_of_dirichletSol`): separating even and odd dyadic
   annuli gives the full Wolff integral bound for smooth functions and, via global $C^2$
   approximation (`exists_c2_approx_of_continuousNearBoundaryZero`) and Fatou's lemma, for any
   continuous finite Dirichlet solution $\bar{v}$.

## Main declarations

* `TauCeti.PDE.collarBallSup`, `TauCeti.PDE.collarBallInf`, `TauCeti.PDE.collarBallOsc`.
* `TauCeti.PDE.smoothTruncScaled`, `TauCeti.PDE.integral_kHessianOp_ball_half_le`.
* `TauCeti.PDE.wolff_integral_le_ballOsc_smooth`,
  `TauCeti.PDE.wolff_integral_le_ballOsc_of_dirichletSol`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal Matrix.Norms.Operator NNReal RealInnerProductSpace

namespace TauCeti.PDE

section CollarWolffLower

open PaperLib.Analysis.NonlinearPotentialPDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Closed-Ball Supremum, Infimum, Oscillation, and Rescaled Smooth Truncation -/

/-- Supremum of a real function over the closed ball `closedBall x₀ r`. -/
@[expose] def collarBallSup {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ℝ :=
  sSup (g '' Metric.closedBall x₀ r)

@[simp] theorem collarBallSup_def {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    collarBallSup g x₀ r = sSup (g '' Metric.closedBall x₀ r) := rfl

/-- Infimum of a real function over the closed ball `closedBall x₀ r`. -/
@[expose] def collarBallInf {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ℝ :=
  sInf (g '' Metric.closedBall x₀ r)

@[simp] theorem collarBallInf_def {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    collarBallInf g x₀ r = sInf (g '' Metric.closedBall x₀ r) := rfl

/-- Oscillation of a real function over the closed ball `closedBall x₀ r`. -/
@[expose] def collarBallOsc {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ℝ :=
  collarBallSup g x₀ r - collarBallInf g x₀ r

@[simp] theorem collarBallOsc_def {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    collarBallOsc g x₀ r = collarBallSup g x₀ r - collarBallInf g x₀ r := rfl

theorem le_collarBallSup {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hx : x ∈ Metric.closedBall x₀ r) :
    g x ≤ collarBallSup g x₀ r :=
  le_csSup ((isCompact_closedBall x₀ r).image hg).bddAbove ⟨x, hx, rfl⟩

theorem collarBallSup_le {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ x ∈ Metric.closedBall x₀ r, g x ≤ c) :
    collarBallSup g x₀ r ≤ c :=
  csSup_le ((Metric.nonempty_closedBall.mpr hr).image g) (by
    rintro _ ⟨x, hx, rfl⟩; exact hc x hx)

theorem exists_eq_collarBallSup {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 ≤ r) :
    ∃ y ∈ Metric.closedBall x₀ r, g y = collarBallSup g x₀ r := by
  obtain ⟨y, hy, hymax⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr) hg.continuousOn
  exact ⟨y, hy, le_antisymm (le_collarBallSup hg hy) (collarBallSup_le hr fun z hz ↦ hymax hz)⟩

theorem collarBallInf_le {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hx : x ∈ Metric.closedBall x₀ r) :
    collarBallInf g x₀ r ≤ g x :=
  csInf_le ((isCompact_closedBall x₀ r).image hg).bddBelow ⟨x, hx, rfl⟩

theorem le_collarBallInf {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ x ∈ Metric.closedBall x₀ r, c ≤ g x) :
    c ≤ collarBallInf g x₀ r :=
  le_csInf ((Metric.nonempty_closedBall.mpr hr).image g) (by
    rintro _ ⟨x, hx, rfl⟩; exact hc x hx)

theorem collarBallSup_mono {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    collarBallSup g x₀ r₁ ≤ collarBallSup g x₀ r₂ :=
  collarBallSup_le hr₁ fun _ hx ↦ le_collarBallSup hg (Metric.closedBall_subset_closedBall h12 hx)

theorem collarBallInf_anti {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    collarBallInf g x₀ r₂ ≤ collarBallInf g x₀ r₁ :=
  le_collarBallInf hr₁ fun _ hx ↦ collarBallInf_le hg (Metric.closedBall_subset_closedBall h12 hx)

theorem collarBallOsc_nonneg {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ collarBallOsc g x₀ r := by
  have hx : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr
  exact sub_nonneg.mpr ((collarBallInf_le hg hx).trans (le_collarBallSup hg hx))

theorem collarBallOsc_mono {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    collarBallOsc g x₀ r₁ ≤ collarBallOsc g x₀ r₂ :=
  sub_le_sub (collarBallSup_mono hg hr₁ h12) (collarBallInf_anti hg hr₁ h12)

theorem collarBallOsc_le_add_sup {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (_hf : Continuous f) (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r ε : ℝ} (hr : 0 ≤ r)
    (hdiff : ∀ x ∈ Metric.closedBall x₀ r, |f x - g x| ≤ ε) :
    collarBallOsc f x₀ r ≤ collarBallOsc g x₀ r + 2 * ε := by
  have hf_sup : collarBallSup f x₀ r ≤ collarBallSup g x₀ r + ε :=
    collarBallSup_le hr fun x hx ↦ by
      have hx1 := (abs_le.mp (hdiff x hx)).2
      linarith [le_collarBallSup hg hx]
  have hf_inf : collarBallInf g x₀ r - ε ≤ collarBallInf f x₀ r :=
    le_collarBallInf hr fun x hx ↦ by
      have hx1 := (abs_le.mp (hdiff x hx)).1
      linarith [collarBallInf_le hg hx]
  dsimp only [collarBallOsc]
  linarith

/-- Scale-invariant $C^3(\mathbb{R})$ convex nondecreasing truncation
$\gamma_M^{\mathrm{sc}}(t) = (M / 2)\,\gamma_2((2 / M)\, t)$ agreeing with $t$ on
$[-M/2, \infty)$ and lying in $[-M, \infty)$. -/
@[expose] def smoothTruncScaled (M t : ℝ) : ℝ :=
  (M / 2) * smoothTrunc 2 ((2 / M) * t)

@[simp] theorem smoothTruncScaled_def (M t : ℝ) :
    smoothTruncScaled M t = (M / 2) * smoothTrunc 2 ((2 / M) * t) := rfl

theorem smoothTruncScaled_of_ge {M t : ℝ} (hM : 0 < M) (ht : -(M / 2) ≤ t) :
    smoothTruncScaled M t = t := by
  have hge : -(2 : ℝ) + 1 ≤ (2 / M) * t := by
    have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2 : ℝ) / M)
    have hmul : (2 / M) * -(M / 2) = -1 := by field_simp [hM.ne']
    linarith
  dsimp only [smoothTruncScaled]
  rw [smoothTrunc_of_ge hge]
  field_simp [hM.ne']

theorem smoothTruncScaled_props {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ 3 (smoothTruncScaled M) ∧
    (∀ t, 0 ≤ deriv (smoothTruncScaled M) t ∧ deriv (smoothTruncScaled M) t ≤ 1) ∧
    (∀ t, 0 ≤ deriv (deriv (smoothTruncScaled M)) t) ∧
    (∀ t, -M ≤ smoothTruncScaled M t ∧ t ≤ smoothTruncScaled M t) ∧
    (∀ t, t ≤ 0 → smoothTruncScaled M t ≤ 0) := by
  obtain ⟨hcd, hd1, hd2, hbnd, hneg⟩ := smoothTrunc_props (M := 2) le_rfl
  have hcd_sc : ContDiff ℝ 3 (smoothTruncScaled M) :=
    contDiff_const.mul (hcd.comp (contDiff_const.mul contDiff_id))
  have hd1_eq : ∀ t, deriv (smoothTruncScaled M) t = deriv (smoothTrunc 2) ((2 / M) * t) :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (2 / M) * s) (2 / M) t := by
        simpa using (hasDerivAt_id t).const_mul (2 / M)
      have houter : HasDerivAt (smoothTrunc 2)
          (deriv (smoothTrunc 2) ((2 / M) * t)) ((2 / M) * t) :=
        (hcd.differentiable (by norm_num) ((2 / M) * t)).hasDerivAt
      have hcomp := (houter.comp t hlin).const_mul (M / 2)
      have heq : (M / 2) * (deriv (smoothTrunc 2) ((2 / M) * t) * (2 / M)) =
          deriv (smoothTrunc 2) ((2 / M) * t) := by field_simp [hM.ne']
      rw [heq] at hcomp
      exact hcomp.deriv
  have hd2_eq : ∀ t, deriv (deriv (smoothTruncScaled M)) t =
      (2 / M) * deriv (deriv (smoothTrunc 2)) ((2 / M) * t) := fun t ↦ by
    rw [show deriv (smoothTruncScaled M) = fun s ↦ deriv (smoothTrunc 2) ((2 / M) * s) from
      funext hd1_eq]
    have hcd1 : ContDiff ℝ 1 (deriv (smoothTrunc 2)) :=
      (contDiff_succ_iff_deriv.mp
        (hcd.of_le (by norm_num : ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ 3))).2.2
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 / M) * s) (2 / M) t := by
      simpa using (hasDerivAt_id t).const_mul (2 / M)
    have houter : HasDerivAt (deriv (smoothTrunc 2))
        (deriv (deriv (smoothTrunc 2)) ((2 / M) * t)) ((2 / M) * t) :=
      (hcd1.differentiable one_ne_zero ((2 / M) * t)).hasDerivAt
    have hcomp := houter.comp t hlin
    rw [mul_comm] at hcomp
    exact hcomp.deriv
  refine ⟨hcd_sc, fun t ↦ by rw [hd1_eq]; exact hd1 _,
    fun t ↦ by rw [hd2_eq]; exact mul_nonneg (by positivity) (hd2 _),
    fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := hbnd ((2 / M) * t)
    have hM2 : 0 ≤ M / 2 := by positivity
    have hmul1 := mul_le_mul_of_nonneg_left h1.1 hM2
    have hmul2 := mul_le_mul_of_nonneg_left h1.2 hM2
    have hm_eq1 : (M / 2) * (-2 : ℝ) = -M := by ring
    have hm_eq2 : (M / 2) * ((2 / M) * t) = t := by field_simp [hM.ne']
    dsimp only [smoothTruncScaled]
    exact ⟨by linarith [hmul1, hm_eq1], by linarith [hmul2, hm_eq2]⟩
  · have h2le : (2 / M) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
    have hst : smoothTrunc 2 ((2 / M) * t) ≤ 0 := by
      rcases lt_or_eq_of_le h2le with hlt | heq
      · exact (hneg _ hlt).le
      · rw [heq, smoothTrunc_of_ge (by norm_num)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hst

/-! ### 2. Private Geometric and Integration Helpers -/

private lemma volume_real_ball_w (x₀ : E) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) = r ^ (n + 1) * volume.real (Metric.ball (0 : E) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

private lemma volume_real_ball_pos_w (x₀ : E) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x₀ r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne

private lemma avg_subball_le_w {x₀ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    {g : E → ℝ} (hg : Continuous g) (hnn : ∀ x ∈ Metric.ball x₀ r₂, 0 ≤ g x) :
    (⨍ x in Metric.ball x₀ r₁, g x) ≤ (r₂ / r₁) ^ (n + 1) * (⨍ x in Metric.ball x₀ r₂, g x) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le h12
  have hint₂ : IntegrableOn g (Metric.ball x₀ r₂) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r₂)).mono_set
      Metric.ball_subset_closedBall
  have hmono : (∫ x in Metric.ball x₀ r₁, g x) ≤ ∫ x in Metric.ball x₀ r₂, g x :=
    setIntegral_mono_set hint₂
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hnn))
      (Eventually.of_forall (Metric.ball_subset_ball h12))
  have hv₁_pos : 0 < volume.real (Metric.ball x₀ r₁) := volume_real_ball_pos_w x₀ hr₁
  have hv₂_pos : 0 < volume.real (Metric.ball x₀ r₂) := volume_real_ball_pos_w x₀ hr₂
  set ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos_w 0 one_pos
  have hv₁ : volume.real (Metric.ball x₀ r₁) = r₁ ^ (n + 1) * ω := volume_real_ball_w x₀ hr₁
  have hv₂ : volume.real (Metric.ball x₀ r₂) = r₂ ^ (n + 1) * ω := volume_real_ball_w x₀ hr₂
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hstep : (volume.real (Metric.ball x₀ r₁))⁻¹ * (∫ x in Metric.ball x₀ r₁, g x) ≤
      (volume.real (Metric.ball x₀ r₁))⁻¹ * (∫ x in Metric.ball x₀ r₂, g x) :=
    mul_le_mul_of_nonneg_left hmono (inv_pos.mpr hv₁_pos).le
  have hcoeff : (volume.real (Metric.ball x₀ r₁))⁻¹ =
      (r₂ / r₁) ^ (n + 1) * (volume.real (Metric.ball x₀ r₂))⁻¹ := by
    rw [hv₁, hv₂, div_pow]
    have hr₁N : r₁ ^ (n + 1) ≠ 0 := (pow_pos hr₁ (n + 1)).ne'
    have hr₂N : r₂ ^ (n + 1) ≠ 0 := (pow_pos hr₂ (n + 1)).ne'
    field_simp [hr₁N, hr₂N, hω_pos.ne']
  calc (volume.real (Metric.ball x₀ r₁))⁻¹ * (∫ x in Metric.ball x₀ r₁, g x)
      ≤ (volume.real (Metric.ball x₀ r₁))⁻¹ * (∫ x in Metric.ball x₀ r₂, g x) := hstep
    _ = (r₂ / r₁) ^ (n + 1) * ((volume.real (Metric.ball x₀ r₂))⁻¹ *
          (∫ x in Metric.ball x₀ r₂, g x)) := by rw [hcoeff, mul_assoc]

private lemma continuous_kHessianOp_w {j : ℕ} {v : E → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (fun x ↦ kHessianOp j v x) := by
  have heq : (fun x ↦ kHessianOp j v x) = fun x ↦ elemSymmMatrix j (euclidHessian v x) :=
    funext fun x ↦ kHessianOp_def j v x
  rw [heq]
  have hhess : Continuous (euclidHessian v) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hv.contDiffOn).continuousOn
  exact (contDiff_elemSymmMatrix (N := n + 1) (r := (0 : WithTop ℕ∞)) j).continuous.comp hhess

private lemma hessianMatrix_congr_eventuallyEq_w {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    euclidHessian f x = euclidHessian g x := by
  ext i j
  simp only [euclidHessian_apply]
  have hfd : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
  rw [hfd.fderiv_eq]

private lemma not_isStrictKAdmKW_sub_smul_of_lt {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {δ_h ε : ℝ} (hδh : 0 ≤ δ_h)
    (_hA_adm : IsKAdmissibleMatrix k A)
    (hε_eq : (Nat.choose (n + 1) k : ℝ) * δ_h ^ k = ε)
    (hS_lt : elemSymmMatrix k A < ε) :
    ¬ IsStrictKAdmKW k (A - δ_h • 1) := by
  intro hstrict
  have hsub_adm : IsKAdmissibleMatrix k (A - δ_h • 1) := hstrict.isKAdmissibleMatrix
  have hde : (A - δ_h • 1) + δ_h • 1 = A := sub_add_cancel A (δ_h • 1)
  have hge := elemSymmMatrix_add_smul_one_ge hk1 hkN hsub_adm hδh
  rw [hde] at hge
  have hpos_sub : 0 < elemSymmMatrix k (A - δ_h • 1) :=
    ((isStrictKAdmKW_iff k _).mp hstrict).2 k hk1 le_rfl
  linarith [hS_lt, hge, hpos_sub, hε_eq]

private lemma ioc_eq_iUnion_dyadic {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Set.Ioc 0 R₀ = ⋃ j : ℕ, Set.Ioc (R₀ / 2 ^ (j + 1)) (R₀ / 2 ^ j) := by
  ext t
  simp only [Set.mem_Ioc, Set.mem_iUnion]
  constructor
  · rintro ⟨ht0, htR⟩
    have hex : ∃ j : ℕ, R₀ / 2 ^ (j + 1) < t := by
      have htend : Tendsto (fun j : ℕ ↦ R₀ * (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 (R₀ * 0)) :=
        tendsto_const_nhds.mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1))
      rw [mul_zero] at htend
      obtain ⟨j, hj⟩ := (htend.eventually (isOpen_Iio.mem_nhds ht0)).exists
      refine ⟨j, ?_⟩
      simpa [div_eq_mul_inv, one_div, inv_pow] using hj
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases hj : Nat.find hex with _ | m
    · simpa using htR
    · exact not_lt.mp (Nat.find_min hex (hj ▸ Nat.lt_succ_self m))
  · rintro ⟨j, hlo, hhi⟩
    have hpos : 0 < R₀ / 2 ^ (j + 1) := by positivity
    have hpow : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    exact ⟨hpos.trans hlo, hhi.trans (div_le_self hR₀.le hpow)⟩

private lemma pairwiseDisjoint_dyadic_ioc (R₀ : ℝ) :
    Pairwise (fun j₁ j₂ ↦ Disjoint (Set.Ioc (R₀ / 2 ^ (j₁ + 1)) (R₀ / 2 ^ j₁))
      (Set.Ioc (R₀ / 2 ^ (j₂ + 1)) (R₀ / 2 ^ j₂))) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro t ht1 ht2
  by_cases hR : R₀ ≤ 0
  · have h1 : t ≤ R₀ / 2 ^ j₁ := ht1.2
    have h2 : R₀ / 2 ^ (j₁ + 1) < t := ht1.1
    have hle : R₀ / 2 ^ j₁ ≤ R₀ / 2 ^ (j₁ + 1) := by
      have : R₀ * (2 ^ (j₁ + 1) : ℝ)⁻¹ ≥ R₀ * (2 ^ j₁ : ℝ)⁻¹ :=
        mul_le_mul_of_nonpos_left
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j₁))) hR
      simpa [div_eq_mul_inv] using this
    linarith
  · push Not at hR
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : R₀ / 2 ^ j₂ ≤ R₀ / 2 ^ (j₁ + 1) :=
        div_le_div_of_nonneg_left hR.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith [ht1.1, ht2.2]
    · have hle : R₀ / 2 ^ j₁ ≤ R₀ / 2 ^ (j₂ + 1) :=
        div_le_div_of_nonneg_left hR.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith [ht2.1, ht1.2]

private lemma rpow_div_rpow_le_max {R t a : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hlo : R / 4 ≤ t) (hhi : t ≤ R / 2) :
    R ^ a / t ^ a ≤ (4 : ℝ) ^ |a| := by
  rw [← Real.div_rpow hR.le ht.le]
  have h1 : 2 ≤ R / t := (le_div_iff₀ ht).mpr (by linarith)
  have h2 : R / t ≤ 4 := (div_le_iff₀ ht).mpr (by linarith)
  rcases le_total 0 a with ha | ha
  · calc (R / t) ^ a ≤ (4 : ℝ) ^ a := Real.rpow_le_rpow (by positivity) h2 ha
      _ = (4 : ℝ) ^ |a| := by rw [abs_of_nonneg ha]
  · calc (R / t) ^ a ≤ (4 : ℝ) ^ 0 :=
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ha).trans (by norm_num)
      _ ≤ (4 : ℝ) ^ |a| := Real.rpow_le_rpow_of_exponent_le (by norm_num) (abs_nonneg a)

/-! ### 3. One-Scale Lower Mass Bound for Smooth $k$-Admissible Functions -/

/-- **One-scale lower mass bound**: for $1 \le k \le n + 1$, there exists a dimensional constant
$C_{\mathrm{one}}(n, k) > 0$ such that for every $x_0 \in \mathbb{R}^{n+1}$, $R > 0$, and
$h \in C^3(\mathbb{R}^{n+1})$ with $D^2 h \in \overline{\Gamma}_k$ on $B(x_0, 4R)$,
$$\int_{B(x_0, R/2)} S_k(D^2 h)\,dx
  \le C_{\mathrm{one}}(n, k)\, R^{(n + 1) - 2k}\,
      \Bigl(\sup_{\overline{B(x_0, 4R)}} h - \sup_{\overline{B(x_0, R)}} h\Bigr)^k.$$ -/
theorem integral_kHessianOp_ball_half_le (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) :
    ∃ C_one : ℝ, 0 < C_one ∧
      ∀ (x₀ : E) {R : ℝ}, 0 < R →
        ∀ {h : E → ℝ}, ContDiff ℝ 3 h →
          (∀ x ∈ Metric.ball x₀ (4 * R), IsKAdmissibleMatrix k (euclidHessian h x)) →
          (∫ x in Metric.ball x₀ (R / 2), kHessianOp k h x) ≤
            C_one * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
              (collarBallSup h x₀ (4 * R) - collarBallSup h x₀ R) ^ k := by
  obtain ⟨C_LMP, hLMP_pos, hLMP⟩ := sup_neg_le_avg_of_almostKHarmonic (n + 1) k hk1 hkN
  obtain ⟨C_ibp, hCibp_pos, hCibp⟩ :=
    integral_kHessianOp_ball_le_mul_avg (n + 1) k hk1 hkN
  set ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω := volume_real_ball_pos_w 0 one_pos
  set C_wh : ℝ := C_LMP * (16 : ℝ) ^ (n + 1) * (3 / 2 : ℝ) ^ (n + 1)
  have hCwh_pos : 0 < C_wh := by positivity
  set C_geo : ℝ := (4 / 3 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (n + 1) * ω * (3 / 2 : ℝ) ^ (n + 1)
  have hCgeo_pos : 0 < C_geo := by positivity
  set C_one : ℝ := C_ibp * C_geo * (2 * C_wh) ^ (k - 1)
  refine ⟨C_one, by positivity, ?_⟩
  intro x₀ R hR h hh_cd hh_adm
  classical
  let N : ℕ := n + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  set M₀ : ℝ := collarBallSup h x₀ (4 * R)
  set δ : ℝ := M₀ - collarBallSup h x₀ R
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (collarBallSup_mono hh_cd.continuous hR.le (by linarith))
  let h₀ : E → ℝ := fun x ↦ h x - M₀
  have hh₀_cd : ContDiff ℝ 3 h₀ := hh_cd.sub contDiff_const
  have hh₀_hess : ∀ x, euclidHessian h₀ x = euclidHessian h x := fun x ↦ by
    have heq : h₀ = fun y ↦ h y + (-M₀) := funext fun y ↦ by dsimp only [h₀]; ring
    rw [heq, euclidHessian_add_const]
  have hh₀_adm : ∀ x ∈ Metric.ball x₀ (4 * R), IsKAdmissibleMatrix k (euclidHessian h₀ x) :=
    fun x hx ↦ by rw [hh₀_hess x]; exact hh_adm x hx
  have hh₀_np : ∀ x ∈ Metric.closedBall x₀ (4 * R), h₀ x ≤ 0 := fun x hx ↦
    sub_nonpos.mpr (le_collarBallSup hh_cd.continuous hx)
  obtain ⟨y_max, hy_max_mem, hy_max_eq⟩ := exists_eq_collarBallSup hh_cd.continuous hR.le
  have hy_max_val : -h₀ y_max = δ := by dsimp only [h₀, δ]; linarith
  let η : E → ℝ := lpvRadCut x₀ (R / 2) (3 * R / 4)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := lpv_cd_radCut x₀ (R / 2) (3 * R / 4) ⊤
  have hSkh_cont : Continuous (fun x ↦ kHessianOp k h x) :=
    continuous_kHessianOp_w (hh_cd.of_le (by norm_num))
  have hSkh_nn : ∀ x ∈ Metric.ball x₀ (4 * R), 0 ≤ kHessianOp k h x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hh_adm x hx)).2 k hk1 le_rfl
  let f : E → ℝ := fun x ↦ η x * max (kHessianOp k h x) 0
  have hf_cont : Continuous f := hη_cd.continuous.mul (hSkh_cont.max continuous_const)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (lpvRadCut_nonneg x₀ (R / 2) (3 * R / 4) x) (le_max_right _ _)
  have hf_eq_ball : ∀ x ∈ Metric.ball x₀ (4 * R), f x = η x * kHessianOp k h x := fun x hx ↦ by
    dsimp only [f]; rw [max_eq_left (hSkh_nn x hx)]
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      let C_stab : ℝ := (1 / 2 : ℝ) * (ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k) * (4 * R) ^ 2
      let δ_h : ℝ := (ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k)
      let B₀ : ℝ := C_wh * (δ + C_stab) + 2 * (R / 16) ^ 2 * δ_h
      let M₁ : ℝ := 2 * (B₀ + ε)
      (∫ x in Metric.ball x₀ (R / 2), kHessianOp k h x) ≤
        C_ibp * C_geo * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
          M₁ ^ (k - 1) * (δ + C_stab) + ε * volume.real (Metric.ball x₀ (R / 2)) := by
    intro ε hε C_stab δ_h B₀ M₁
    have hCstab_nn : 0 ≤ C_stab := by positivity
    have hδh_nn : 0 ≤ δ_h := by positivity
    have hB₀_nn : 0 ≤ B₀ := by positivity
    have hM₁_pos : 0 < M₁ := by positivity
    obtain ⟨g, hg_cd, hg_app⟩ := exists_contDiff_pow_approx_compact hk1
      (isCompact_closedBall x₀ (4 * R)) hf_cont.continuousOn (fun x _ ↦ hf_nn x) hε
    obtain ⟨w, hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry⟩ :=
      exists_ball_kHessian_classical_sol_on (n := n) hk1 hkN (by positivity : 0 < 4 * R)
        (φ := fun _ ↦ (0 : ℝ)) (g := g) contDiff_const (hg_cd.of_le (by norm_cast))
        (fun x hx ↦ (hg_app x hx).1)
    have hcl4 : closure (Metric.ball x₀ (4 * R)) = Metric.closedBall x₀ (4 * R) :=
      closure_ball x₀ (by positivity)
    have hfr4 : frontier (Metric.ball x₀ (4 * R)) = Metric.sphere x₀ (4 * R) :=
      frontier_ball x₀ (by positivity)
    have hw_np : ∀ x ∈ Metric.closedBall x₀ (4 * R), w x ≤ 0 := fun x hx ↦ by
      have hst := kHessian_classical_stability (n := n) hk1 hkN (by positivity : 0 < 4 * R)
        Metric.isOpen_ball (by rw [hcl4])
        (hw_c4.of_le (by norm_num)) (by rwa [hcl4])
        (contDiffOn_const (c := (0 : ℝ))) (continuousOn_const)
        (fun y hy ↦ (hw_adm y hy).isKAdmissible)
        (fun y _ ↦ by rw [euclidHessian_const]; exact isKAdmissibleMatrix_zero k)
        (C := 0) (δ := 0) le_rfl
        (fun y hy ↦ by
          rw [kHessianOp_const hk1, hw_pde y hy]
          have hg_pow_nn : 0 ≤ (g y) ^ k :=
            pow_nonneg (hg_app y (Metric.ball_subset_closedBall hy)).1.le k
          linarith)
        (fun q hq ↦ by rw [hfr4] at hq; rw [hw_bdry q hq]; ring_nf; exact le_rfl)
        x (by rwa [hcl4])
      have h0 : ((0 : ℝ) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) = 0 := by
        rw [zero_div, Real.zero_rpow (one_div_ne_zero hk_pos.ne')]
      rw [h0] at hst
      linarith
    have hh₀_le_w : ∀ x ∈ Metric.closedBall x₀ (4 * R), h₀ x ≤ w x + C_stab := fun x hx ↦ by
      have hst := kHessian_classical_stability (n := n) hk1 hkN (by positivity : 0 < 4 * R)
        Metric.isOpen_ball (by rw [hcl4])
        ((hh₀_cd.of_le (by norm_num)).contDiffOn) (hh₀_cd.continuous.continuousOn)
        (hw_c4.of_le (by norm_num)) (by rwa [hcl4])
        hh₀_adm (fun y hy ↦ (hw_adm y hy).isKAdmissible)
        (C := 0) (δ := ε) hε.le
        (fun y hy ↦ by
          rw [hw_pde y hy]
          have h1 := (abs_lt.mp (hg_app y (Metric.ball_subset_closedBall hy)).2).2
          rw [hf_eq_ball y hy] at h1
          have hη_le1 : η y * kHessianOp k h y ≤ kHessianOp k h y := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (lpvRadCut_le_one x₀ (R / 2) (3 * R / 4) y) (hSkh_nn y hy)
          have h0_eq : kHessianOp k h₀ y = kHessianOp k h y := by
            rw [kHessianOp_def, kHessianOp_def, hh₀_hess y]
          linarith)
        (fun q hq ↦ by
          rw [hfr4] at hq
          rw [hw_bdry q hq, add_zero]
          exact hh₀_np q (Metric.sphere_subset_closedBall hq))
        x (by rwa [hcl4])
      simpa only [add_zero] using hst
    have hwy_max : -w y_max ≤ δ + C_stab := by
      have h1 := hh₀_le_w y_max (Metric.closedBall_subset_closedBall (by linarith) hy_max_mem)
      linarith only [h1, hy_max_val]
    have havg_w : (⨍ z in Metric.ball x₀ (2 * R), (-w z)) ≤
        (3 / 2 : ℝ) ^ (n + 1) * (δ + C_stab) := by
      have hwh := avg_neg_le_inf_of_isKAdmissible hk1 hkN hR
        ((hw_c4.of_le (by norm_num)).mono (Metric.ball_subset_ball le_rfl))
        (fun x hx ↦ (hw_adm x hx).isKAdmissible)
        (fun x hx ↦ hw_np x (Metric.ball_subset_closedBall hx))
        y_max hy_max_mem
      exact hwh.trans (mul_le_mul_of_nonneg_left hwy_max (by positivity))
    -- Smooth compact extension `w_ext` of `w` matching `w` on `ball x₀ (3 * R)`
    let χ : E → ℝ := lpvRadCut x₀ (3 * R) (7 * R / 2)
    have hχ_cd : ContDiff ℝ 3 χ := lpv_cd_radCut x₀ (3 * R) (7 * R / 2) 3
    have hχ_sub : tsupport χ ⊆ Metric.ball x₀ (4 * R) :=
      (tsupport_radialCutoff_subset_ball x₀ (by positivity) (by linarith)).trans
        (Metric.ball_subset_ball (by linarith))
    let w_ext : E → ℝ := fun x ↦ if x ∈ Metric.ball x₀ (4 * R) then χ x * w x else 0
    have hwext_supp : tsupport w_ext ⊆ tsupport χ := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport χ)
      by_contra hnot
      apply hx
      simp only [w_ext]
      split_ifs
      · rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      · rfl
    have hwext_cd : ContDiff ℝ 3 w_ext := by
      refine contDiff_indicator_of_tsupport_subset (n := 3) Metric.isOpen_ball ?_
        (hwext_supp.trans hχ_sub) (fun x hx ↦ by simp only [w_ext, hx, ↓reduceIte])
      exact ContDiffOn.congr (hχ_cd.contDiffOn.mul (hw_c4.of_le (by norm_num)))
        (fun x hx ↦ by simp only [w_ext, hx, ↓reduceIte])
    have hwext_eq3 : ∀ x ∈ Metric.ball x₀ (3 * R), w_ext =ᶠ[𝓝 x] w := fun x hx ↦ by
      have hsub3 : Metric.ball x₀ (3 * R) ⊆ Metric.ball x₀ (4 * R) :=
        Metric.ball_subset_ball (by linarith)
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      simp only [w_ext, hsub3 hz, ↓reduceIte]
      have hχ1 : χ z = 1 :=
        radialCutoff_eq_one_of_mem_closedBall x₀ (by positivity) (by linarith)
          (Metric.ball_subset_closedBall hz)
      rw [hχ1, one_mul]
    have hwext_np : ∀ x : E, w_ext x ≤ 0 := fun x ↦ by
      dsimp only [w_ext]
      split_ifs with hx
      · exact mul_nonpos_of_nonneg_of_nonpos (lpvRadCut_nonneg _ _ _ x)
          (hw_np x (Metric.ball_subset_closedBall hx))
      · exact le_rfl
    have hwext_adm : ∀ x ∈ Metric.ball x₀ (3 * R),
        IsKAdmissibleMatrix k (euclidHessian w_ext x) := fun x hx ↦ by
      rw [hessianMatrix_congr_eventuallyEq_w (hwext_eq3 x hx)]
      exact (hw_adm x (Metric.ball_subset_ball (by linarith) hx)).isKAdmissible
    have hwext_pde : ∀ x ∈ Metric.ball x₀ (3 * R), kHessianOp k w_ext x = (g x) ^ k :=
      fun x hx ↦ by
        rw [kHessianOp_def, hessianMatrix_congr_eventuallyEq_w (hwext_eq3 x hx),
          ← kHessianOp_def, hw_pde x (Metric.ball_subset_ball (by linarith) hx)]
    -- Annulus `L^∞` bound via `sup_neg_le_avg_of_almostKHarmonic`
    have hδh_pow : (Nat.choose N k : ℝ) * δ_h ^ k = ε := by
      dsimp only [δ_h]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hε.le hch_pos.le),
        one_div_mul_cancel hk_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hch_pos.ne']
    have hwext_ann : ∀ y ∈ Metric.closedBall x₀ (3 * R / 2) \ Metric.ball x₀ (7 * R / 8),
        -w_ext y ≤ B₀ := fun y hy ↦ by
      have hy_ub : dist y x₀ ≤ 3 * R / 2 := Metric.mem_closedBall.mp hy.1
      have hy_lb : 7 * R / 8 ≤ dist y x₀ := not_lt.mp (Metric.mem_ball.not.mp hy.2)
      have hsub_2R : Metric.ball y (R / 8) ⊆ Metric.ball x₀ (2 * R) := fun z hz ↦ by
        have hzy : dist z y < R / 8 := Metric.mem_ball.mp hz
        exact Metric.mem_ball.mpr (by linarith [dist_triangle z y x₀])
      have hsub_3R : Metric.ball y (R / 8) ⊆ Metric.ball x₀ (3 * R) :=
        hsub_2R.trans (Metric.ball_subset_ball (by linarith))
      have hdisj_34 : ∀ z ∈ Metric.ball y (R / 8),
          z ∉ Metric.ball x₀ (3 * R / 4) := fun z hz hmem ↦ by
        have hzy : dist z y < R / 8 := Metric.mem_ball.mp hz
        have hzx : dist z x₀ < 3 * R / 4 := Metric.mem_ball.mp hmem
        have htri : dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
        rw [dist_comm y z] at htri
        linarith
      have hnot_y : ∀ z ∈ Metric.ball y (2 * (R / 16)),
          ¬ IsStrictKAdmKW k (euclidHessian w_ext z - δ_h • 1) := fun z hz ↦ by
        have hz_b : z ∈ Metric.ball y (R / 8) := by
          have : 2 * (R / 16) = R / 8 := by ring
          rwa [← this]
        have hz_3R : z ∈ Metric.ball x₀ (3 * R) := hsub_3R hz_b
        have hz_4R : z ∈ Metric.closedBall x₀ (4 * R) :=
          Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz_3R)
        have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hdisj_34 z hz_b
            ((tsupport_radialCutoff_subset_ball x₀ (by positivity) (by linarith)) hmem)
        have hf0 : f z = 0 := by dsimp only [f]; rw [hη0, zero_mul]
        have hgk_lt : (g z) ^ k < ε := by
          have h1 := (abs_lt.mp (hg_app z hz_4R).2).2
          linarith [hf0]
        have hS_lt : elemSymmMatrix k (euclidHessian w_ext z) < ε := by
          rw [← kHessianOp_def, hwext_pde z hz_3R]; exact hgk_lt
        exact not_isStrictKAdmKW_sub_smul_of_lt hk1 hkN hδh_nn (hwext_adm z hz_3R) hδh_pow hS_lt
      have hlmp := hLMP y (r := R / 16) (δ_h := δ_h) (by positivity) hδh_nn hwext_cd
        (fun z hz ↦ hwext_adm z (hsub_3R (by
          have : 2 * (R / 16) = R / 8 := by ring
          rwa [← this])))
        hnot_y (fun z _ ↦ hwext_np z) y (Metric.mem_closedBall_self (by positivity))
      have havg_y : (⨍ z in Metric.ball y (2 * (R / 16)), (-w_ext z)) ≤
          (16 : ℝ) ^ (n + 1) * (⨍ z in Metric.ball x₀ (2 * R), (-w z)) := by
        have h216 : 2 * (R / 16) = R / 8 := by ring
        rw [h216]
        have hsub1 : (⨍ z in Metric.ball y (R / 8), (-w_ext z)) ≤
            ((2 * R) / (R / 8)) ^ (n + 1) * (⨍ z in Metric.ball x₀ (2 * R), (-w_ext z)) := by
          have hint2 : IntegrableOn (fun z ↦ -w_ext z) (Metric.ball x₀ (2 * R)) :=
            (hwext_cd.continuous.neg.continuousOn.integrableOn_compact
              (isCompact_closedBall x₀ (2 * R))).mono_set Metric.ball_subset_closedBall
          have hmono := setIntegral_mono_set hint2
            ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun z _ ↦
              neg_nonneg.mpr (hwext_np z)))
            (Eventually.of_forall hsub_2R)
          have hv1_pos : 0 < volume.real (Metric.ball y (R / 8)) :=
            volume_real_ball_pos_w y (by positivity)
          have hv2_pos : 0 < volume.real (Metric.ball x₀ (2 * R)) :=
            volume_real_ball_pos_w x₀ (by positivity)
          have hv1 : volume.real (Metric.ball y (R / 8)) = (R / 8) ^ (n + 1) * ω :=
            volume_real_ball_w y (by positivity)
          have hv2 : volume.real (Metric.ball x₀ (2 * R)) = (2 * R) ^ (n + 1) * ω :=
            volume_real_ball_w x₀ (by positivity)
          have hcoeff : (volume.real (Metric.ball y (R / 8)))⁻¹ =
              ((2 * R) / (R / 8)) ^ (n + 1) * (volume.real (Metric.ball x₀ (2 * R)))⁻¹ := by
            have hdiv : (2 * R) / (R / 8) * (R / 8) = 2 * R :=
              div_mul_cancel₀ _ (by positivity)
            rw [hv1, hv2, ← hdiv, mul_pow, mul_inv, mul_inv, mul_inv]
            have hnz1 : (((2 * R) / (R / 8)) ^ (n + 1)) ≠ 0 := by positivity
            have hnz2 : ((R / 8) ^ (n + 1)) ≠ 0 := by positivity
            field_simp [hnz1, hnz2, hω_pos.ne']
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
          calc (volume.real (Metric.ball y (R / 8)))⁻¹ * (∫ z in Metric.ball y (R / 8), (-w_ext z))
              ≤ (volume.real (Metric.ball y (R / 8)))⁻¹ *
                  (∫ z in Metric.ball x₀ (2 * R), (-w_ext z)) :=
                mul_le_mul_of_nonneg_left hmono (inv_pos.mpr hv1_pos).le
            _ = ((2 * R) / (R / 8)) ^ (n + 1) *
                  ((volume.real (Metric.ball x₀ (2 * R)))⁻¹ *
                    (∫ z in Metric.ball x₀ (2 * R), (-w_ext z))) := by
                rw [hcoeff, mul_assoc]
        have hratio : (2 * R) / (R / 8) = 16 := by field_simp [hR.ne']; norm_num
        have heq_w : (⨍ z in Metric.ball x₀ (2 * R), (-w_ext z)) =
            ⨍ z in Metric.ball x₀ (2 * R), (-w z) := by
          refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun z hz ↦ ?_)
          rw [(hwext_eq3 z (Metric.ball_subset_ball (by linarith) hz)).eq_of_nhds]
        rw [hratio, heq_w] at hsub1
        exact hsub1
      have h1 : (⨍ z in Metric.ball y (2 * (R / 16)), (-w_ext z)) ≤
          (16 : ℝ) ^ (n + 1) * ((3 / 2 : ℝ) ^ (n + 1) * (δ + C_stab)) :=
        havg_y.trans (mul_le_mul_of_nonneg_left havg_w (by positivity))
      have h2 := hlmp.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hLMP_pos.le) le_rfl)
      have heq_B : C_LMP * ((16 : ℝ) ^ (n + 1) * ((3 / 2 : ℝ) ^ (n + 1) * (δ + C_stab))) +
          2 * (R / 16) ^ 2 * δ_h = B₀ := by
        dsimp only [B₀, C_wh]; ring
      linarith only [h2, heq_B]
    -- Smooth rescaled truncation `w̃ = smoothTruncScaled M₁ ∘ w_ext`
    obtain ⟨hγ_cd, hγ_d1, hγ_d2, hγ_bnd, hγ_np⟩ := smoothTruncScaled_props hM₁_pos
    let wtilde : E → ℝ := smoothTruncScaled M₁ ∘ w_ext
    have hwtilde_cd : ContDiff ℝ 3 wtilde := hγ_cd.comp hwext_cd
    have hwtilde_adm : ∀ x ∈ Metric.ball x₀ (3 * R),
        IsKAdmissibleMatrix k (euclidHessian wtilde x) := fun x hx ↦
      isKAdmissibleMatrix_hessianMatrix_comp_real hk1 hkN (hγ_cd.of_le (by norm_num))
        (hγ_d1 _).1 (hγ_d2 _) ((hwext_cd.of_le (by norm_num)).contDiffAt) (hwext_adm x hx)
    have hwtilde_lo : ∀ x : E, -M₁ ≤ wtilde x := fun x ↦ (hγ_bnd (w_ext x)).1
    have hwtilde_np : ∀ x : E, wtilde x ≤ 0 := fun x ↦ hγ_np (w_ext x) (hwext_np x)
    have hw_le_wtilde : ∀ x : E, w_ext x ≤ wtilde x := fun x ↦ (hγ_bnd (w_ext x)).2
    have hwtilde_eq_ann : ∀ x ∈ Metric.ball x₀ (3 * R / 2) \ Metric.closedBall x₀ (7 * R / 8),
        wtilde =ᶠ[𝓝 x] w_ext := fun x hx ↦ by
      have hopen : IsOpen (Metric.ball x₀ (3 * R / 2) \ Metric.closedBall x₀ (7 * R / 8)) :=
        Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy_in : y ∈ Metric.closedBall x₀ (3 * R / 2) \ Metric.ball x₀ (7 * R / 8) :=
        ⟨Metric.ball_subset_closedBall hy.1, fun hmem ↦ hy.2 (Metric.ball_subset_closedBall hmem)⟩
      have hge : -(M₁ / 2) ≤ w_ext y := by
        have hbd := hwext_ann y hy_in
        dsimp only [M₁]; linarith
      exact smoothTruncScaled_of_ge hM₁_pos hge
    -- Second-order IBP matching `w_ext` and `wtilde` on `ball x₀ (3 * R / 2)`
    let η₁ : E → ℝ := lpvRadCut x₀ R (5 * R / 4)
    have hη₁_cd : ContDiff ℝ 2 η₁ := lpv_cd_radCut x₀ R (5 * R / 4) 2
    have hη₁_cs : HasCompactSupport η₁ := lpv_hcs_radCut x₀ hR (by linarith)
    have hη₁_sub : tsupport η₁ ⊆ Metric.ball x₀ (3 * R / 2) :=
      (tsupport_radialCutoff_subset_ball x₀ hR (by linarith)).trans
        (Metric.ball_subset_ball (by linarith))
    have hibp1 := mul_integral_mul_kHessianOp_eq_trace_hessian_cutoff Metric.isOpen_ball
      hwext_cd.contDiffOn hη₁_cd hη₁_cs hη₁_sub hk1
    have hibp2 := mul_integral_mul_kHessianOp_eq_trace_hessian_cutoff Metric.isOpen_ball
      hwtilde_cd.contDiffOn hη₁_cd hη₁_cs hη₁_sub hk1
    have hrhs_eq : (∫ x in Metric.ball x₀ (3 * R / 2),
          w_ext x * (kwNewtonTensor (k - 1) (euclidHessian w_ext x) * euclidHessian η₁ x).trace) =
        ∫ x in Metric.ball x₀ (3 * R / 2),
          wtilde x * (kwNewtonTensor (k - 1) (euclidHessian wtilde x) *
            euclidHessian η₁ x).trace := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      by_cases hxr : x ∈ Metric.ball x₀ R
      · have hev : η₁ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxr) fun z hz ↦
            radialCutoff_eq_one_of_mem_closedBall x₀ hR (by linarith)
              (Metric.ball_subset_closedBall hz)
        have hH0 : euclidHessian η₁ x = 0 := by
          rw [hessianMatrix_congr_eventuallyEq_w hev, euclidHessian_const]
        simp [hH0]
      · have hx_ann : x ∈ Metric.ball x₀ (3 * R / 2) \ Metric.closedBall x₀ (7 * R / 8) := by
          refine ⟨hx, fun hmem ↦ hxr ?_⟩
          exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hmem).trans_lt (by linarith))
        have heq_nhds := hwtilde_eq_ann x hx_ann
        rw [heq_nhds.eq_of_nhds, hessianMatrix_congr_eventuallyEq_w heq_nhds]
    have hmul_int_eq : (∫ x in Metric.ball x₀ (3 * R / 2), η₁ x * kHessianOp k w_ext x) =
        ∫ x in Metric.ball x₀ (3 * R / 2), η₁ x * kHessianOp k wtilde x := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hmul : (k : ℝ) * (∫ x in Metric.ball x₀ (3 * R / 2), η₁ x * kHessianOp k w_ext x) =
          (k : ℝ) * (∫ x in Metric.ball x₀ (3 * R / 2), η₁ x * kHessianOp k wtilde x) := by
        rw [hibp1, hibp2, hrhs_eq]
      exact mul_left_cancel₀ hk_ne hmul
    -- Compare `∫_{B_{R/2}} F_k[h]` via `∫_{B_{3R/2}} η₁ F_k[w_ext] = ∫_{B_{3R/2}} η₁ F_k[wtilde]`
    have hSk_ext_nn : ∀ x ∈ Metric.ball x₀ (3 * R / 2), 0 ≤ kHessianOp k w_ext x := fun x hx ↦ by
      rw [kHessianOp_def]
      exact ((isKAdmissibleMatrix_iff k _).mp
        (hwext_adm x (Metric.ball_subset_ball (by linarith) hx))).2 k hk1 le_rfl
    have hSk_wtilde_nn : ∀ x ∈ Metric.ball x₀ (3 * R / 2), 0 ≤ kHessianOp k wtilde x :=
      fun x hx ↦ by
        rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp
          (hwtilde_adm x (Metric.ball_subset_ball (by linarith) hx))).2 k hk1 le_rfl
    have hInt_ext : IntegrableOn (fun x ↦ η₁ x * kHessianOp k w_ext x)
        (Metric.ball x₀ (3 * R / 2)) :=
      (((hη₁_cd.continuous.mul (continuous_kHessianOp_w
        (hwext_cd.of_le (by norm_num)))).continuousOn).integrableOn_compact
          (isCompact_closedBall x₀ (3 * R / 2))).mono_set Metric.ball_subset_closedBall
    have hInt_wtilde : IntegrableOn (fun x ↦ kHessianOp k wtilde x)
        (Metric.ball x₀ (5 * R / 4)) :=
      (((continuous_kHessianOp_w
        (hwtilde_cd.of_le (by norm_num))).continuousOn).integrableOn_compact
          (isCompact_closedBall x₀ (5 * R / 4))).mono_set Metric.ball_subset_closedBall
    have hInt_h_half : IntegrableOn (fun x ↦ kHessianOp k h x) (Metric.ball x₀ (R / 2)) :=
      (hSkh_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ (R / 2))).mono_set Metric.ball_subset_closedBall
    have hInt_ext_half : IntegrableOn (fun x ↦ kHessianOp k w_ext x) (Metric.ball x₀ (R / 2)) :=
      ((continuous_kHessianOp_w (hwext_cd.of_le (by norm_num))).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ (R / 2))).mono_set Metric.ball_subset_closedBall
    have hh_le_ext : (∫ x in Metric.ball x₀ (R / 2), kHessianOp k h x) ≤
        (∫ x in Metric.ball x₀ (R / 2), kHessianOp k w_ext x) +
          ε * volume.real (Metric.ball x₀ (R / 2)) := by
      have hrhs_int : (∫ x in Metric.ball x₀ (R / 2), (kHessianOp k w_ext x + ε)) =
          (∫ x in Metric.ball x₀ (R / 2), kHessianOp k w_ext x) +
            ε * volume.real (Metric.ball x₀ (R / 2)) := by
        rw [integral_add hInt_ext_half (integrableOn_const (hs := measure_ball_lt_top.ne)),
          setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hrhs_int]
      refine setIntegral_mono_on hInt_h_half
        (hInt_ext_half.add (integrableOn_const (hs := measure_ball_lt_top.ne)))
        measurableSet_ball fun x hx ↦ ?_
      have hx_3R : x ∈ Metric.ball x₀ (3 * R) := Metric.ball_subset_ball (by linarith) hx
      have hx_4R : x ∈ Metric.closedBall x₀ (4 * R) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx)
      have hη_one : η x = 1 :=
        radialCutoff_eq_one_of_mem_closedBall x₀ (by positivity) (by linarith)
          (Metric.ball_subset_closedBall hx)
      have h1 := (abs_lt.mp (hg_app x hx_4R).2).1
      rw [hf_eq_ball x (Metric.ball_subset_ball (by linarith) hx), hη_one, one_mul,
        ← hwext_pde x hx_3R] at h1
      linarith
    have hext_half_le : (∫ x in Metric.ball x₀ (R / 2), kHessianOp k w_ext x) ≤
        ∫ x in Metric.ball x₀ (3 * R / 2), η₁ x * kHessianOp k w_ext x := by
      calc (∫ x in Metric.ball x₀ (R / 2), kHessianOp k w_ext x)
          = ∫ x in Metric.ball x₀ (R / 2), η₁ x * kHessianOp k w_ext x :=
            setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
              have h1 : η₁ x = 1 :=
                radialCutoff_eq_one_of_mem_closedBall x₀ hR (by linarith)
                  (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
              rw [h1, one_mul]
        _ ≤ ∫ x in Metric.ball x₀ (3 * R / 2), η₁ x * kHessianOp k w_ext x :=
            setIntegral_mono_set hInt_ext
              ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
                mul_nonneg (lpvRadCut_nonneg _ _ _ x) (hSk_ext_nn x hx)))
              (Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
    have hwtilde_le_54 : (∫ x in Metric.ball x₀ (3 * R / 2), η₁ x * kHessianOp k wtilde x) ≤
        ∫ x in Metric.ball x₀ (5 * R / 4), kHessianOp k wtilde x := by
      have hcongr : (∫ x in Metric.ball x₀ (3 * R / 2), η₁ x * kHessianOp k wtilde x) =
          ∫ x in Metric.ball x₀ (5 * R / 4), η₁ x * kHessianOp k wtilde x := by
        rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
        congr 1; ext x
        by_cases hx5 : x ∈ Metric.ball x₀ (5 * R / 4)
        · have hx3 : x ∈ Metric.ball x₀ (3 * R / 2) := Metric.ball_subset_ball (by linarith) hx5
          simp [hx3, hx5]
        · have hnot : x ∉ tsupport η₁ := fun hmem ↦
            hx5 ((tsupport_radialCutoff_subset_ball x₀ hR (by linarith)) hmem)
          rw [indicator_apply, indicator_apply]
          split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hcongr]
      have hInt_l : IntegrableOn (fun x ↦ η₁ x * kHessianOp k wtilde x)
          (Metric.ball x₀ (5 * R / 4)) :=
        (((hη₁_cd.continuous.mul (continuous_kHessianOp_w
          (hwtilde_cd.of_le (by norm_num)))).continuousOn).integrableOn_compact
            (isCompact_closedBall x₀ (5 * R / 4))).mono_set Metric.ball_subset_closedBall
      refine setIntegral_mono_on hInt_l hInt_wtilde measurableSet_ball fun x hx ↦ ?_
      have hx3 : x ∈ Metric.ball x₀ (3 * R / 2) := Metric.ball_subset_ball (by linarith) hx
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (lpvRadCut_le_one x₀ R (5 * R / 4) x) (hSk_wtilde_nn x hx3)
    -- Apply `integral_kHessianOp_ball_le_mul_avg` to `wtilde` on `B_{5R/4} ⊆ B_{2R}`
    have hibp_wt := hCibp (k := k) le_rfl hkN x₀ (r₁ := 5 * R / 4) (r₂ := 2 * R) (M := M₁)
      (by positivity) (by linarith) hwtilde_cd
      (fun x hx ↦ hwtilde_adm x (Metric.ball_subset_ball (by linarith) hx))
      (fun x _ ↦ hwtilde_np x) (fun x _ ↦ hwtilde_lo x)
    have hL1_wt : (∫ x in Metric.ball x₀ (2 * R), (-wtilde x)) ≤
        (2 * R) ^ (n + 1) * ω * (3 / 2 : ℝ) ^ (n + 1) * (δ + C_stab) := by
      have hInt_wt2 : IntegrableOn (fun x ↦ -wtilde x) (Metric.ball x₀ (2 * R)) :=
        (hwtilde_cd.continuous.neg.continuousOn.integrableOn_compact
          (isCompact_closedBall x₀ (2 * R))).mono_set Metric.ball_subset_closedBall
      have hInt_w2 : IntegrableOn (fun x ↦ -w x) (Metric.ball x₀ (2 * R)) :=
        ((hw_cont.mono (Metric.closedBall_subset_closedBall (by linarith))).neg.integrableOn_compact
          (isCompact_closedBall x₀ (2 * R))).mono_set Metric.ball_subset_closedBall
      have hmono_int : (∫ x in Metric.ball x₀ (2 * R), (-wtilde x)) ≤
          ∫ x in Metric.ball x₀ (2 * R), (-w x) := by
        refine setIntegral_mono_on hInt_wt2 hInt_w2 measurableSet_ball fun x hx ↦ ?_
        have h1 : w_ext x ≤ wtilde x := hw_le_wtilde x
        have heq : w_ext x = w x :=
          (hwext_eq3 x (Metric.ball_subset_ball (by linarith) hx)).eq_of_nhds
        linarith
      have havg_eq : (∫ x in Metric.ball x₀ (2 * R), (-w x)) =
          volume.real (Metric.ball x₀ (2 * R)) * (⨍ x in Metric.ball x₀ (2 * R), (-w x)) := by
        rw [setAverage_eq, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (volume_real_ball_pos_w x₀ (by positivity)).ne', one_mul]
      rw [havg_eq, volume_real_ball_w x₀ (by positivity)] at hmono_int
      exact hmono_int.trans
        ((mul_le_mul_of_nonneg_left havg_w
          (by positivity : 0 ≤ (2 * R) ^ (n + 1) * ω)).trans_eq (by ring))
    have hcoeff_wt : C_ibp * ((2 * R - 5 * R / 4) ^ (2 * k))⁻¹ * M₁ ^ (k - 1) *
          (∫ x in Metric.ball x₀ (2 * R), (-wtilde x)) ≤
        C_ibp * C_geo * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
          M₁ ^ (k - 1) * (δ + C_stab) := by
      have hpow_rw : ((2 * R - 5 * R / 4) ^ (2 * k))⁻¹ =
          (4 / 3 : ℝ) ^ (2 * k) * (R ^ (2 * k))⁻¹ := by
        have hd : 2 * R - 5 * R / 4 = (3 / 4 : ℝ) * R := by ring
        rw [hd, mul_pow, mul_inv, ← inv_pow]; ring_nf
      have hrpow_eq : (R ^ (2 * k))⁻¹ * R ^ (n + 1) =
          R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) := by
        rw [Real.rpow_sub hR, Real.rpow_natCast, Real.rpow_mul hR.le, Real.rpow_natCast]
        have : (R ^ (2 : ℕ)) ^ k = R ^ (2 * k) := by rw [← pow_mul]
        rw [show (2 : ℝ) = (2 : ℕ) from by norm_num, Real.rpow_natCast, this, div_eq_inv_mul]
      have hcoeff_nn : 0 ≤ C_ibp * ((2 * R - 5 * R / 4) ^ (2 * k))⁻¹ * M₁ ^ (k - 1) :=
        mul_nonneg (mul_nonneg hCibp_pos.le (inv_nonneg.mpr (pow_nonneg (by linarith) _)))
          (pow_nonneg hM₁_pos.le _)
      have hmul_wt := mul_le_mul_of_nonneg_left hL1_wt hcoeff_nn
      have hrhs_rew : C_ibp * ((2 * R - 5 * R / 4) ^ (2 * k))⁻¹ * M₁ ^ (k - 1) *
            ((2 * R) ^ (n + 1) * ω * (3 / 2 : ℝ) ^ (n + 1) * (δ + C_stab)) =
          C_ibp * C_geo * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * M₁ ^ (k - 1) *
            (δ + C_stab) := by
        rw [hpow_rw, mul_pow (2 : ℝ) R]
        calc C_ibp * ((4 / 3 : ℝ) ^ (2 * k) * (R ^ (2 * k))⁻¹) * M₁ ^ (k - 1) *
              (2 ^ (n + 1) * R ^ (n + 1) * ω * (3 / 2 : ℝ) ^ (n + 1) * (δ + C_stab))
            = C_ibp * ((4 / 3 : ℝ) ^ (2 * k) * 2 ^ (n + 1) * ω * (3 / 2 : ℝ) ^ (n + 1)) *
                ((R ^ (2 * k))⁻¹ * R ^ (n + 1)) * M₁ ^ (k - 1) * (δ + C_stab) := by ring
          _ = C_ibp * C_geo * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * M₁ ^ (k - 1) *
                (δ + C_stab) := by rw [hrpow_eq]
      exact hmul_wt.trans_eq hrhs_rew
    linarith [hh_le_ext, hext_half_le, hmul_int_eq, hwtilde_le_54, hibp_wt, hcoeff_wt]
  -- Pass `ε → 0⁺` in `hbound_eps`
  let rhs : ℝ → ℝ := fun ε ↦
    let δ_h : ℝ := (ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k)
    let C_stab : ℝ := (1 / 2 : ℝ) * δ_h * (4 * R) ^ 2
    let B₀ : ℝ := C_wh * (δ + C_stab) + 2 * (R / 16) ^ 2 * δ_h
    let M₁ : ℝ := 2 * (B₀ + ε)
    C_ibp * C_geo * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * M₁ ^ (k - 1) * (δ + C_stab) +
      ε * volume.real (Metric.ball x₀ (R / 2))
  have hδh_tend : Tendsto (fun ε : ℝ ↦ (ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ ((1 : ℝ) / k)) :=
      Real.continuous_rpow_const (by positivity)
    have ht0 : Tendsto (fun ε : ℝ ↦ (ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k)) (𝓝 0)
        (𝓝 ((0 / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k))) :=
      (hcont.continuousAt.tendsto).comp (tendsto_id.div_const _)
    rw [zero_div, Real.zero_rpow (by positivity)] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hCstab_tend : Tendsto (fun ε : ℝ ↦
      (1 / 2 : ℝ) * ((ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k)) * (4 * R) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hδh_tend).mul tendsto_const_nhds
  have hB₀_tend : Tendsto (fun ε : ℝ ↦
      C_wh * (δ + (1 / 2 : ℝ) * ((ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k)) * (4 * R) ^ 2) +
        2 * (R / 16) ^ 2 * ((ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k)))
      (𝓝[>] 0) (𝓝 (C_wh * δ)) := by
    simpa only [add_zero, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.add hCstab_tend)).add
        (tendsto_const_nhds.mul hδh_tend)
  have hM₁_tend : Tendsto (fun ε : ℝ ↦
      2 * (C_wh * (δ + (1 / 2 : ℝ) * ((ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k)) *
        (4 * R) ^ 2) + 2 * (R / 16) ^ 2 * ((ε / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k)) + ε))
      (𝓝[>] 0) (𝓝 (2 * (C_wh * δ))) := by
    simpa only [add_zero, id_eq] using
      tendsto_const_nhds.mul (hB₀_tend.add (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hrhs_tend : Tendsto rhs (𝓝[>] 0)
      (𝓝 (C_one * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * δ ^ k)) := by
    have hlim_eq : C_ibp * C_geo * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
          (2 * (C_wh * δ)) ^ (k - 1) * (δ + 0) +
          0 * volume.real (Metric.ball x₀ (R / 2)) =
        C_one * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * δ ^ k := by
      have hk_sub : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      calc C_ibp * C_geo * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
            (2 * (C_wh * δ)) ^ (k - 1) * (δ + 0) + 0 * volume.real (Metric.ball x₀ (R / 2))
          = C_ibp * C_geo * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
              ((2 * C_wh) ^ (k - 1) * (δ ^ (k - 1) * δ)) := by
            rw [add_zero, zero_mul, add_zero, ← mul_assoc (2 : ℝ) C_wh δ, mul_pow]; ring
        _ = C_one * R ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * δ ^ k := by
            rw [← pow_succ, hk_sub]; dsimp only [C_one]; ring
    rw [← hlim_eq]
    refine ((tendsto_const_nhds.mul (hM₁_tend.pow (k - 1))).mul
      (tendsto_const_nhds.add hCstab_tend)).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
  exact ge_of_tendsto hrhs_tend (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound_eps ε hε)

end CollarWolffLower

end TauCeti.PDE
