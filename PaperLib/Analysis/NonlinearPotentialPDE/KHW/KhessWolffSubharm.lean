/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianViscosity
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Viscosity $\Delta$-Subharmonicity, Mean-Value Inequality, and $L^1_{\mathrm{loc}}$

This module proves that every viscosity $\Delta$-subharmonic function $f \not\equiv -\infty$ on a
connected open set $U \subseteq \mathbb{R}^N$ ($N \ge 1$) obeys harmonic comparison on balls,
is finite a.e., is locally integrable on $U$, and satisfies the volume mean-value inequality
$f(x) \le \fint_{B_r(x)} (f(y)).\mathrm{toReal}\,dy$ on every closed ball
$\overline{B_r(x)} \subseteq U$.

## Main declarations

* `TauCeti.PDE.IsViscSubharmonicOn`
* `TauCeti.PDE.IsKSubharmonicOn.isViscSubharmonicOn`
* `TauCeti.PDE.isViscSubharmonicOn_le_harmonic`
* `TauCeti.PDE.exists_antitone_continuous_tendsto_of_upperSemicontinuousOn`
* `TauCeti.PDE.isViscSubharmonicOn_locallyIntegrableOn`
-/

public section

noncomputable section

open Bornology Filter Function Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

/-! ### 3. Viscosity $\Delta$-Subharmonicity, Mean-Value Inequality, and $L^1_{\mathrm{loc}}$ -/

section ViscSubharmonicMeanValue

variable {N : ℕ}

/-- Viscosity $\Delta$-subharmonicity on $U \subseteq \mathbb{R}^N$: $f < +\infty$ on $U$,
$f$ is upper semicontinuous on $U$, and every $C^2$ test function touching $f$ from above at
$x_0 \in U$ satisfies $\mathrm{tr}(D^2\varphi(x_0)) \ge 0$. -/
def IsViscSubharmonicOn (U : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → EReal) : Prop :=
  (∀ x ∈ U, f x < ⊤) ∧ UpperSemicontinuousOn f U ∧
    ∀ ⦃V : Set (EuclideanSpace ℝ (Fin N))⦄, IsOpen V → V ⊆ U →
      ∀ ⦃φ : EuclideanSpace ℝ (Fin N) → ℝ⦄, ContDiffOn ℝ 2 φ V →
        ∀ ⦃x₀ : EuclideanSpace ℝ (Fin N)⦄, x₀ ∈ V →
          f x₀ = (φ x₀ : EReal) → (∀ᶠ y in 𝓝 x₀, f y ≤ (φ y : EReal)) →
          0 ≤ (euclidHessian φ x₀).trace

theorem isViscSubharmonicOn_iff {U : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → EReal} :
    IsViscSubharmonicOn U f ↔
      (∀ x ∈ U, f x < ⊤) ∧ UpperSemicontinuousOn f U ∧
        ∀ ⦃V : Set (EuclideanSpace ℝ (Fin N))⦄, IsOpen V → V ⊆ U →
          ∀ ⦃φ : EuclideanSpace ℝ (Fin N) → ℝ⦄, ContDiffOn ℝ 2 φ V →
            ∀ ⦃x₀ : EuclideanSpace ℝ (Fin N)⦄, x₀ ∈ V →
              f x₀ = (φ x₀ : EReal) → (∀ᶠ y in 𝓝 x₀, f y ≤ (φ y : EReal)) →
              0 ≤ (euclidHessian φ x₀).trace := Iff.rfl

/-- Every viscosity $k$-subharmonic function ($1 \le k \le N$) on an open set $\Omega$ is
viscosity $\Delta$-subharmonic on $\Omega$. -/
theorem IsKSubharmonicOn.isViscSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {w : EuclideanSpace ℝ (Fin N) → EReal}
    (hw : IsKSubharmonicOn k Ω w) :
    IsViscSubharmonicOn Ω w := by
  have hw' := (isKSubharmonicOn_iff w).mp hw
  refine ⟨hw'.1, hw'.2.1, fun V hV hVΩ φ hφ x₀ hx₀ hw₀ htouch ↦ ?_⟩
  have hadm := isKAdmissibleMatrix_of_isKSubharmonicOn_touch_above hk1 hkN hV hVΩ hw hφ hx₀ hw₀
    htouch
  have hS1 := ((isKAdmissibleMatrix_iff k _).mp hadm).2 1 le_rfl hk1
  rwa [elemSymmMatrix_one (hk1.trans hkN)] at hS1

private lemma upperSemicontinuousOn_sub_coe_of_lt_top {X : Type*} [TopologicalSpace X] {K : Set X}
    {f : X → EReal} {ψ : X → ℝ} (hf_top : ∀ x ∈ K, f x < ⊤) (hf : UpperSemicontinuousOn f K)
    (hψ : ContinuousOn ψ K) :
    UpperSemicontinuousOn (fun y ↦ f y - (ψ y : EReal)) K := by
  intro x hx b hb
  cases b with
  | bot => exact absurd hb (not_lt_bot)
  | coe b =>
    have hlt : f x < ((b + ψ x : ℝ) : EReal) := by
      cases hfx : f x with
      | bot => exact EReal.bot_lt_coe _
      | top => exact absurd (hfx ▸ hf_top x hx) (lt_irrefl _)
      | coe a =>
        dsimp only at hb
        rw [hfx, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hb
        rw [EReal.coe_lt_coe_iff]; linarith
    obtain ⟨c, hfc, hc_lt⟩ : ∃ c : ℝ, f x < (c : EReal) ∧ c < b + ψ x := by
      cases hfx : f x with
      | bot => exact ⟨b + ψ x - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact absurd (hfx ▸ hf_top x hx) (lt_irrefl _)
      | coe a =>
        rw [hfx, EReal.coe_lt_coe_iff] at hlt
        exact ⟨(a + (b + ψ x)) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    set δ : ℝ := (b + ψ x - c) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hev_f : ∀ᶠ y in 𝓝[K] x, f y < (c : EReal) := hf x hx (c : EReal) hfc
    have hev_ψ : ∀ᶠ y in 𝓝[K] x, ψ x - δ < ψ y :=
      (hψ x hx).eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hev_f, hev_ψ] with y hyf hyψ
    cases hfy : f y with
    | bot => rw [EReal.bot_sub]; exact EReal.bot_lt_coe _
    | top => rw [hfy] at hyf; exact absurd hyf (not_lt_of_ge le_top)
    | coe a =>
      rw [hfy, EReal.coe_lt_coe_iff] at hyf
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
      dsimp only [δ] at hyψ
      linarith
  | top =>
    filter_upwards [self_mem_nhdsWithin] with y hy
    cases hfy : f y with
    | bot => rw [EReal.bot_sub]; exact bot_lt_top
    | top => exact absurd (hfy ▸ hf_top y hy) (lt_irrefl _)
    | coe a => rw [← EReal.coe_sub]; exact EReal.coe_lt_top _

/-- Comparison of a viscosity $\Delta$-subharmonic function against a harmonic function on a
ball. -/
theorem isViscSubharmonicOn_le_harmonic (hN : 1 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → EReal}
    (hf : IsViscSubharmonicOn U f) {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hcl : Metric.closedBall x₀ r ⊆ U) {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd h (Metric.ball x₀ r))
    (hh_cont : ContinuousOn h (Metric.closedBall x₀ r))
    (hbdry : ∀ y ∈ Metric.sphere x₀ r, f y ≤ (h y : EReal)) :
    ∀ x ∈ Metric.ball x₀ r, f x ≤ (h x : EReal) := by
  intro x₁ hx₁
  by_contra! hlt
  have hfx₁_ne_bot : f x₁ ≠ ⊥ := fun h0 ↦ by rw [h0] at hlt; exact not_lt_bot hlt
  have hfx₁_ne_top : f x₁ ≠ ⊤ := (hf.1 x₁ (hcl (Metric.ball_subset_closedBall hx₁))).ne
  have hfx₁_eq : f x₁ = ((f x₁).toReal : EReal) := (EReal.coe_toReal hfx₁_ne_top hfx₁_ne_bot).symm
  have hreal_lt : h x₁ < (f x₁).toReal := by rwa [hfx₁_eq, EReal.coe_lt_coe_iff] at hlt
  set ε : ℝ := ((f x₁).toReal - h x₁) / (2 * r ^ 2)
  have hε : 0 < ε := div_pos (sub_pos.mpr hreal_lt) (by positivity)
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ h y + ε * (r ^ 2 - ‖y - x₀‖ ^ 2)
  have hψ_cont : ContinuousOn ψ (Metric.closedBall x₀ r) :=
    hh_cont.add (continuousOn_const.mul
      (continuousOn_const.sub ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
        |>.continuousOn)))
  have husc_d : UpperSemicontinuousOn (fun y ↦ f y - (ψ y : EReal)) (Metric.closedBall x₀ r) :=
    upperSemicontinuousOn_sub_coe_of_lt_top (fun y hy ↦ hf.1 y (hcl hy)) (hf.2.1.mono hcl) hψ_cont
  obtain ⟨yStar, hyStar_cl, hmax⟩ := husc_d.exists_isMaxOn
    ⟨x₁, Metric.ball_subset_closedBall hx₁⟩ (isCompact_closedBall x₀ r)
  have hd_x₁ : (0 : EReal) < f x₁ - (ψ x₁ : EReal) := by
    rw [hfx₁_eq, ← EReal.coe_sub, EReal.coe_pos]
    have hsq_nn : 0 ≤ ‖x₁ - x₀‖ ^ 2 := sq_nonneg _
    have hψ_le : ψ x₁ ≤ h x₁ + ε * r ^ 2 := by dsimp only [ψ]; nlinarith
    have hεr : ε * r ^ 2 = ((f x₁).toReal - h x₁) / 2 := by
      dsimp only [ε]; field_simp [hr.ne']
    linarith
  have hd_pos : (0 : EReal) < f yStar - (ψ yStar : EReal) :=
    hd_x₁.trans_le (hmax (Metric.ball_subset_closedBall hx₁))
  have hyStar_ball : yStar ∈ Metric.ball x₀ r := by
    have hle : dist yStar x₀ ≤ r := Metric.mem_closedBall.mp hyStar_cl
    rcases eq_or_lt_of_le hle with heq | hlt_r
    · exfalso
      have hsph : yStar ∈ Metric.sphere x₀ r := Metric.mem_sphere.mpr heq
      have hψ_eq : ψ yStar = h yStar := by
        dsimp only [ψ]; rw [← dist_eq_norm, heq, sub_self, mul_zero, add_zero]
      have hfy_le : f yStar ≤ (ψ yStar : EReal) := hψ_eq ▸ hbdry yStar hsph
      have : f yStar - (ψ yStar : EReal) ≤ 0 := by
        cases hfy : f yStar with
        | bot => rw [EReal.bot_sub]; exact bot_le
        | top => exact absurd (hfy ▸ hf.1 yStar (hcl hyStar_cl)) (lt_irrefl _)
        | coe a =>
          rw [hfy, EReal.coe_le_coe_iff] at hfy_le
          rw [← EReal.coe_sub, EReal.coe_nonpos]; linarith
      exact not_lt_of_ge this hd_pos
    · exact Metric.mem_ball.mpr hlt_r
  have hfy_ne_bot : f yStar ≠ ⊥ := fun h0 ↦ by
    rw [h0, EReal.bot_sub] at hd_pos; exact not_lt_bot hd_pos
  have hfy_ne_top : f yStar ≠ ⊤ := (hf.1 yStar (hcl hyStar_cl)).ne
  have hfy_eq : f yStar = ((f yStar).toReal : EReal) :=
    (EReal.coe_toReal hfy_ne_top hfy_ne_bot).symm
  set c : ℝ := (f yStar).toReal - ψ yStar
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ y + c
  have hφ_cd : ContDiffOn ℝ 2 φ (Metric.ball x₀ r) := by
    have h1 : ContDiffOn ℝ 2 h (Metric.ball x₀ r) := hh.contDiffOn
    have h2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦
        ε * (r ^ 2 - ‖y - x₀‖ ^ 2) + c) :=
      (contDiff_const.mul (contDiff_const.sub
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).add contDiff_const
    have hfun : φ = fun y ↦ h y + (ε * (r ^ 2 - ‖y - x₀‖ ^ 2) + c) := funext fun y ↦ by
      dsimp only [φ, ψ]; ring
    rw [hfun]; exact h1.add h2.contDiffOn
  have htouch : ∀ᶠ y in 𝓝 yStar, f y ≤ (φ y : EReal) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hyStar_ball] with y hy
    have hle : f y - (ψ y : EReal) ≤ f yStar - (ψ yStar : EReal) :=
      hmax (Metric.ball_subset_closedBall hy)
    cases hfy' : f y with
    | bot => exact bot_le
    | top => exact absurd (hfy' ▸ hf.1 y (hcl (Metric.ball_subset_closedBall hy))) (lt_irrefl _)
    | coe a =>
      rw [hfy', hfy_eq, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [EReal.coe_le_coe_iff]; dsimp only [φ, c]; linarith
  have htr_nn := hf.2.2 Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hcl) hφ_cd
    hyStar_ball (by rw [hfy_eq]; congr 1; dsimp only [φ, c]; ring) htouch
  have hh_at : ContDiffAt ℝ 2 h yStar := (hh yStar hyStar_ball).1
  have hq_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ ε * (r ^ 2 - ‖y - x₀‖ ^ 2) + c) =
      fun y ↦ (-2 * ε) * ((1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) + (ε * r ^ 2 + c) :=
    funext fun y ↦ by ring
  have hnorm_hess : euclidHessian (fun y : EuclideanSpace ℝ (Fin N) ↦
      (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) yStar = 1 := by
    have h1 := hessianMatrix_quadForm (Matrix.isHermitian_one (n := Fin N) (α := ℝ)) 0 0 x₀
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) =
        fun y ↦ 0 + (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (y - x₀) +
          (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ (y - x₀).ofLp)) :=
      funext fun y ↦ by
        simp only [zero_add, zero_apply, Matrix.one_mulVec, dotProduct_ofLp_self_eq_norm_sq]
    rw [heq]; exact h1.2.2 yStar
  have hq_hess : euclidHessian (fun y : EuclideanSpace ℝ (Fin N) ↦
      ε * (r ^ 2 - ‖y - x₀‖ ^ 2) + c) yStar = (-2 * ε) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    have hcd_norm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦
        (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) yStar :=
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).contDiffAt
    rw [hq_eq, euclidHessian_add_const,
      hessianMatrix_const_mul_of_contDiffAt (u := fun y ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2)
        (-2 * ε) hcd_norm, hnorm_hess]
  have hφ_hess : euclidHessian φ yStar =
      euclidHessian h yStar + (-2 * ε) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    have hfun : φ = fun y ↦ h y + (ε * (r ^ 2 - ‖y - x₀‖ ^ 2) + c) := funext fun y ↦ by
      dsimp only [φ, ψ]; ring
    have hcd_q : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦
        ε * (r ^ 2 - ‖y - x₀‖ ^ 2) + c) yStar :=
      ((contDiff_const.mul (contDiff_const.sub
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).add contDiff_const
        |>.contDiffAt)
    rw [hfun,
      hessianMatrix_add_of_contDiffAt (u := h)
        (v := fun y ↦ ε * (r ^ 2 - ‖y - x₀‖ ^ 2) + c) hh_at hcd_q, hq_hess]
  have hlap_h : (euclidHessian h yStar).trace = 0 := by
    rw [← kw_laplacian_eq_trace_hess hh_at]
    exact (hh yStar hyStar_ball).2.self_of_nhds
  rw [hφ_hess, Matrix.trace_add, hlap_h, zero_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at htr_nn
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-- **Baire–Lipschitz approximation**: on any nonempty set $K \subseteq \mathbb{R}^N$,
every upper semicontinuous function $f : \mathbb{R}^N \to [-\infty, +\infty)$ bounded above by $M$
is the pointwise limit in $\mathrm{EReal}$ of an antitone sequence of continuous functions
$g_n \le M$ on $\mathbb{R}^N$. -/
theorem exists_antitone_continuous_tendsto_of_upperSemicontinuousOn
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKne : K.Nonempty)
    {f : EuclideanSpace ℝ (Fin N) → EReal} (hf_usc : UpperSemicontinuousOn f K)
    {M : ℝ} (hM : ∀ x ∈ K, f x ≤ (M : EReal)) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ n, Continuous (g n)) ∧
      (∀ m n, m ≤ n → ∀ x, g n x ≤ g m x) ∧
      (∀ n, ∀ x ∈ K, f x ≤ (g n x : EReal) ∧ g n x ≤ M) ∧
      (∀ x ∈ K, Tendsto (fun n ↦ (g n x : EReal)) atTop (𝓝 (f x))) := by
  let _ : Nonempty K := hKne.to_subtype
  let fT : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n z ↦
    (max (f z) ((-(n : ℝ) : ℝ) : EReal)).toReal
  have hfT_le : ∀ n, ∀ z : K, fT n z.1 ≤ max M 0 := fun n z ↦ by
    dsimp only [fT]
    have hle : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≤ ((max M 0 : ℝ) : EReal) :=
      max_le ((hM z.1 z.2).trans (EReal.coe_le_coe_iff.mpr (le_max_left M 0)))
        (EReal.coe_le_coe_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n, le_max_right M 0]))
    have hntop : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≠ ⊤ :=
      (hle.trans_lt (EReal.coe_lt_top _)).ne
    have hnbot : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≠ ⊥ :=
      ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)).ne'
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hntop hnbot]
  have hfT_ge : ∀ n, ∀ z : K, f z.1 ≤ (fT n z.1 : EReal) := fun n z ↦ by
    dsimp only [fT]
    have hntop : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≠ ⊤ :=
      ((max_le ((hM z.1 z.2).trans (EReal.coe_le_coe_iff.mpr (le_max_left M 0)))
        (EReal.coe_le_coe_iff.mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) n, le_max_right M 0]))).trans_lt
            (EReal.coe_lt_top _)).ne
    have hnbot : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≠ ⊥ :=
      ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)).ne'
    rw [EReal.coe_toReal hntop hnbot]
    exact le_max_left _ _
  have hfT_anti : ∀ m n, m ≤ n → ∀ z : K, fT n z.1 ≤ fT m z.1 := fun m n hmn z ↦ by
    dsimp only [fT]
    have hle : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≤ max (f z.1) ((-(m : ℝ) : ℝ) : EReal) :=
      max_le_max_left _ (EReal.coe_le_coe_iff.mpr (by simp [Nat.cast_le.mpr hmn]))
    have hm_ntop : max (f z.1) ((-(m : ℝ) : ℝ) : EReal) ≠ ⊤ :=
      ((max_le ((hM z.1 z.2).trans (EReal.coe_le_coe_iff.mpr (le_max_left M 0)))
        (EReal.coe_le_coe_iff.mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) m, le_max_right M 0]))).trans_lt
            (EReal.coe_lt_top _)).ne
    have hn_nbot : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≠ ⊥ :=
      ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)).ne'
    have hm_nbot : max (f z.1) ((-(m : ℝ) : ℝ) : EReal) ≠ ⊥ :=
      ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)).ne'
    have hn_ntop : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≠ ⊤ :=
      (hle.trans_lt (lt_top_iff_ne_top.mpr hm_ntop)).ne
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hn_ntop hn_nbot,
      EReal.coe_toReal hm_ntop hm_nbot]
  let gRaw : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    ⨆ z : K, (fT n z.1 - (n : ℝ) * dist x z.1)
  have hbdd : ∀ n x, BddAbove (Set.range fun z : K ↦ fT n z.1 - (n : ℝ) * dist x z.1) :=
    fun n x ↦ ⟨max M 0, by
      rintro _ ⟨z, rfl⟩
      have hd : 0 ≤ (n : ℝ) * dist x z.1 := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
      linarith [hfT_le n z]⟩
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ min (gRaw n x) M
  have hgRaw_lip : ∀ n x y, |gRaw n x - gRaw n y| ≤ (n : ℝ) * dist x y := fun n x y ↦ by
    have hstep : ∀ a b, gRaw n a - gRaw n b ≤ (n : ℝ) * dist a b := fun a b ↦ by
      rw [sub_le_iff_le_add]
      refine ciSup_le fun z ↦ ?_
      have htri : dist b z.1 ≤ dist b a + dist a z.1 := dist_triangle b a z.1
      have hcomm : dist b a = dist a b := dist_comm b a
      have hle_sup : fT n z.1 - (n : ℝ) * dist b z.1 ≤ gRaw n b :=
        le_ciSup (hbdd n b) z
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact abs_sub_le_iff.mpr ⟨hstep x y, by rw [dist_comm]; exact hstep y x⟩
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦ by
    have hcontRaw : Continuous (gRaw n) := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := hgRaw_lip n y x
      have h2 : (n : ℝ) * dist y x < (n : ℝ) * (ε / ((n : ℝ) + 1)) ∨ n = 0 := by
        by_cases hn0 : n = 0
        · exact Or.inr hn0
        · exact Or.inl (mul_lt_mul_of_pos_left hy (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)))
      rcases h2 with hlt | rfl
      · have h3 : (n : ℝ) * (ε / ((n : ℝ) + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        linarith
      · have h0 : |gRaw 0 y - gRaw 0 x| ≤ 0 := by simpa using h1
        linarith
    exact hcontRaw.min continuous_const
  have hg_anti : ∀ m n, m ≤ n → ∀ x, g n x ≤ g m x := fun m n hmn x ↦ by
    refine min_le_min_right M ?_
    refine ciSup_le fun z ↦ ?_
    refine le_trans ?_ (le_ciSup (hbdd m x) z)
    have h1 := hfT_anti m n hmn z
    have h2 : (m : ℝ) * dist x z.1 ≤ (n : ℝ) * dist x z.1 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) dist_nonneg
    linarith
  have hg_bounds : ∀ n, ∀ x ∈ K, f x ≤ (g n x : EReal) ∧ g n x ≤ M := fun n x hx ↦ by
    refine ⟨?_, min_le_right _ _⟩
    have hraw : f x ≤ (gRaw n x : EReal) := by
      have h1 : fT n x ≤ gRaw n x := by
        simpa [dist_self] using le_ciSup (hbdd n x) ⟨x, hx⟩
      exact (hfT_ge n ⟨x, hx⟩).trans (EReal.coe_le_coe_iff.mpr h1)
    by_cases hmin : gRaw n x ≤ M
    · simpa [g, min_eq_left hmin] using hraw
    · push Not at hmin
      simpa [g, min_eq_right hmin.le] using hM x hx
  refine ⟨g, hg_cont, hg_anti, hg_bounds, fun x hx ↦ ?_⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hg_bounds n x hx).1, fun b hb ↦ ?_⟩
  cases b with
  | bot => exact absurd hb not_lt_bot
  | coe b =>
    obtain ⟨b', hfb', hb'_lt⟩ : ∃ b' : ℝ, f x < (b' : EReal) ∧ b' < b := by
      cases hfx : f x with
      | bot => exact ⟨b - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact absurd (hfx ▸ (hM x hx).trans_lt (EReal.coe_lt_top M)) (lt_irrefl _)
      | coe a =>
        rw [gt_iff_lt, hfx, EReal.coe_lt_coe_iff] at hb
        exact ⟨(a + b) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    have hev := hf_usc x hx (b' : EReal) hfb'
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (-b')
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((max M 0 - b') / δ)
    refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hgn_le : g n x ≤ b' := by
      refine (min_le_left _ _).trans (ciSup_le fun z ↦ ?_)
      by_cases hdist : dist z.1 x < δ
      · have hfz : f z.1 < (b' : EReal) := hball ⟨Metric.mem_ball.mpr hdist, z.2⟩
        have hneg : ((-(n : ℝ) : ℝ) : EReal) ≤ (b' : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have h1 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
          linarith
        have hmax_le : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≤ (b' : EReal) :=
          max_le hfz.le hneg
        have hntop : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≠ ⊤ :=
          (hmax_le.trans_lt (EReal.coe_lt_top _)).ne
        have hnbot : max (f z.1) ((-(n : ℝ) : ℝ) : EReal) ≠ ⊥ :=
          ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)).ne'
        have hfT_b' : fT n z.1 ≤ b' := by
          dsimp only [fT]
          rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hntop hnbot]
        have hnn : 0 ≤ (n : ℝ) * dist x z.1 := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
        linarith
      · push Not at hdist
        have h2 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
        have h3 : (max M 0 - b') / δ < (n : ℝ) := hN₂.trans_le h2
        have h4 : max M 0 - b' < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp h3
        have h5 : (n : ℝ) * δ ≤ (n : ℝ) * dist x z.1 :=
          mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (Nat.cast_nonneg n)
        linarith [hfT_le n z]
    exact EReal.coe_lt_coe_iff.mpr (hgn_le.trans_lt hb'_lt)
  | top => exact Eventually.of_forall fun n ↦ EReal.coe_lt_top _

private lemma isViscSubharmonicOn_ball_integral_le_continuous (hN : 1 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → EReal}
    (hf : IsViscSubharmonicOn U f) {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hcl : Metric.closedBall x₀ r ⊆ U) (hfx₀ : f x₀ ≠ ⊥)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    (hfg : ∀ y ∈ Metric.closedBall x₀ r, f y ≤ (g y : EReal)) :
    volume.real (Metric.ball x₀ r) * (f x₀).toReal ≤ ∫ x in Metric.ball x₀ r, g x := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hfx₀_top : f x₀ ≠ ⊤ := (hf.1 x₀ (hcl (Metric.mem_closedBall_self hr.le))).ne
  have hfx₀_eq : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal hfx₀_top hfx₀).symm
  have hsphere_le : ∀ s ∈ Ioo (0 : ℝ) r,
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ * (f x₀).toReal ≤
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          g (x₀ + s • (θ : EuclideanSpace ℝ (Fin N)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
    intro s hs
    obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := x₀) (r := s)
        (hg.continuousOn (s := Metric.sphere x₀ s))
    have hcl_s : Metric.closedBall x₀ s ⊆ U :=
      (Metric.closedBall_subset_closedBall hs.2.le).trans hcl
    have hle_h := isViscSubharmonicOn_le_harmonic hN hf hs.1 hcl_s hh_harm hh_cont
      (fun y hy ↦ by rw [hh_eq hy]; exact hfg y (Metric.closedBall_subset_closedBall hs.2.le
        (Metric.sphere_subset_closedBall hy)))
      x₀ (Metric.mem_ball_self hs.1)
    rw [hfx₀_eq, EReal.coe_le_coe_iff] at hle_h
    have hh_shift_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ h (x₀ + y))
        (Metric.closedBall 0 s) :=
      hh_cont.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hΦ_cont : ContinuousOn
        (fun t : ℝ ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          h (x₀ + t • (θ : EuclideanSpace ℝ (Fin N)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) (Icc 0 s) :=
      hh_shift_cont.integral_toSphere_smul
    let tSeq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * s
    have ht_pos : ∀ n, 0 < tSeq n := fun n ↦ by
      have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      exact mul_pos h1 hs.1
    have ht_lt : ∀ n, tSeq n < s := fun n ↦ by
      have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        rw [sub_lt_self_iff]; positivity
      nlinarith [hs.1]
    have ht_tend : Tendsto tSeq atTop (𝓝[Icc 0 s] s) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ⟨(ht_pos n).le, (ht_lt n).le⟩⟩
      have h2 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h3 : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) = fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) :=
        funext fun n ↦ by push_cast; ring
      have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * s) atTop (𝓝 ((1 - 0) * s)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (h3 ▸ h2)).mul_const s
      simpa only [sub_zero, one_mul] using h1
    have hconst_int : ∀ n,
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          h (x₀ + tSeq n • (θ : EuclideanSpace ℝ (Fin N)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ * h x₀ := fun n ↦ by
      have hh_sub : InnerProductSpace.HarmonicOnNhd h (Metric.closedBall x₀ (tSeq n)) :=
        hh_harm.mono (Metric.closedBall_subset_ball (ht_lt n))
      simpa [smul_eq_mul] using hh_sub.integral_toSphere_eq (μ := volume) (ht_pos n).le
    have hlim_int := (hΦ_cont s ⟨hs.1.le, le_rfl⟩).tendsto.comp ht_tend
    have heq_h : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        h (x₀ + s • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ * h x₀ :=
      tendsto_nhds_unique hlim_int (by simpa only [Function.comp_def, hconst_int] using
        tendsto_const_nhds)
    have hcongr_gh : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        g (x₀ + s • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere =
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          h (x₀ + s • (θ : EuclideanSpace ℝ (Fin N)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
      integral_congr_ae (Eventually.of_forall fun θ ↦ by
        have hmem_s : x₀ + s • (θ : EuclideanSpace ℝ (Fin N)) ∈ Metric.sphere x₀ s := by
          rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hs.1, norm_eq_of_mem_sphere θ, mul_one]
        exact (hh_eq hmem_s).symm)
    rw [hcongr_gh, heq_h]
    exact mul_le_mul_of_nonneg_left hle_h measureReal_nonneg
  have hg_shift_int :
      IntegrableOn (fun y ↦ g (x₀ + y)) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) volume :=
    ((hg.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
  have hshift_eq : ∫ x in Metric.ball x₀ r, g x =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r, g (x₀ + y) := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun z ↦ (Metric.ball x₀ r).indicator g z) x₀]
    congr 1; ext y
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r
    · have hy' : x₀ + y ∈ Metric.ball x₀ r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      simp [hy, hy']
    · have hy' : x₀ + y ∉ Metric.ball x₀ r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      simp [hy, hy']
  rw [hshift_eq, setIntegral_ball_zero_eq_integral_Ioo hg_shift_int]
  have hpow_int : IntegrableOn
      (fun s : ℝ ↦ s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) *
        ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ * (f x₀).toReal))
      (Ioo 0 r) volume :=
    ((continuous_pow _).mul continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hcont_s : ContinuousOn
      (fun s : ℝ ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        g (x₀ + s • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) (Icc 0 r) :=
    (hg.comp (continuous_const.add continuous_id)).continuousOn.integral_toSphere_smul
  have hrhs_int : IntegrableOn
      (fun s : ℝ ↦ s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) •
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          g (x₀ + s • (θ : EuclideanSpace ℝ (Fin N)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
      (Ioo 0 r) volume :=
    (((continuous_pow _).continuousOn.smul hcont_s).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmono := setIntegral_mono_on hpow_int hrhs_int measurableSet_Ioo fun s hs ↦ by
    rw [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hsphere_le s hs) (pow_nonneg hs.1.le _)
  have hlhs_eval : ∫ s in Ioo (0 : ℝ) r,
      s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) *
        ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ * (f x₀).toReal) =
      volume.real (Metric.ball x₀ r) * (f x₀).toReal := by
    rw [integral_mul_const, ← mul_assoc, integral_Ioo_pow_mul_toSphere_real_univ (μ := volume),
      Measure.addHaar_real_ball_center volume x₀ r]
  exact hlhs_eval ▸ hmono

private lemma tendsto_real_of_coe_ereal {seq : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n ↦ (seq n : EReal)) atTop (𝓝 (a : EReal))) :
    Tendsto seq atTop (𝓝 a) := by
  rw [tendsto_order] at h ⊢
  exact ⟨fun r hr ↦ (h.1 (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)).mono fun _ hn ↦
      EReal.coe_lt_coe_iff.mp hn,
    fun r hr ↦ (h.2 (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)).mono fun _ hn ↦
      EReal.coe_lt_coe_iff.mp hn⟩

private def gapEReal (M : ℝ) (v : EReal) : ℝ≥0∞ :=
  if v = ⊥ then ⊤ else ENNReal.ofReal (M - v.toReal)

private lemma iSup_ofReal_sub_eq_gapEReal {M : ℝ} {v : EReal} (hv : v ≤ (M : EReal))
    {seq : ℕ → ℝ} (hanti : Antitone seq)
    (htend : Tendsto (fun n ↦ (seq n : EReal)) atTop (𝓝 v)) :
    (⨆ n, ENNReal.ofReal (M - seq n)) = gapEReal M v := by
  dsimp only [gapEReal]
  by_cases hv_bot : v = ⊥
  · simp only [hv_bot, ↓reduceIte, eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hc with ⟨r, _, hc_lt, _⟩
    have hev := (tendsto_order.mp (hv_bot ▸ htend)).2 ((M - r - 1 : ℝ) : EReal)
      (EReal.bot_lt_coe _)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hev
    have hlt : seq n < M - r - 1 := EReal.coe_lt_coe_iff.mp (hn n le_rfl)
    have hle : ENNReal.ofReal r ≤ ENNReal.ofReal (M - seq n) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact hc_lt.trans_le (hle.trans (le_iSup (fun m ↦ ENNReal.ofReal (M - seq m)) n))
  · simp only [hv_bot, ↓reduceIte]
    have hv_top : v ≠ ⊤ := (hv.trans_lt (EReal.coe_lt_top M)).ne
    have hv_eq : v = (v.toReal : EReal) := (EReal.coe_toReal hv_top hv_bot).symm
    have htend_real : Tendsto seq atTop (𝓝 v.toReal) :=
      tendsto_real_of_coe_ereal (hv_eq ▸ htend)
    have hmono : Monotone fun n ↦ ENNReal.ofReal (M - seq n) := fun m n hmn ↦
      ENNReal.ofReal_le_ofReal (by linarith [hanti hmn])
    have htend_enn : Tendsto (fun n ↦ ENNReal.ofReal (M - seq n)) atTop
        (𝓝 (ENNReal.ofReal (M - v.toReal))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub htend_real)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) htend_enn

private lemma isViscSubharmonicOn_ball_integrable_and_mean (hN : 1 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → EReal}
    (hf : IsViscSubharmonicOn U f) {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hcl : Metric.closedBall x₀ r ⊆ U) (hfx₀ : f x₀ ≠ ⊥) :
    (∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)), f y ≠ ⊥) ∧
    IntegrableOn (fun y ↦ (f y).toReal) (Metric.ball x₀ r) volume ∧
    f x₀ ≤ (((⨍ y in Metric.ball x₀ r, (f y).toReal : ℝ) : EReal)) := by
  have hK : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hKne : (Metric.closedBall x₀ r).Nonempty := ⟨x₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨yMax, hyMax_cl, hyMax⟩ := (hf.2.1.mono hcl).exists_isMaxOn hKne hK
  set M : ℝ := (f yMax).toReal
  have hM : ∀ y ∈ Metric.closedBall x₀ r, f y ≤ (M : EReal) := fun y hy ↦
    (hyMax hy).trans (EReal.le_coe_toReal (hf.1 yMax (hcl hyMax_cl)).ne)
  obtain ⟨g, hg_cont, hg_anti, hg_bd, hg_tend⟩ :=
    exists_antitone_continuous_tendsto_of_upperSemicontinuousOn hKne (hf.2.1.mono hcl) hM
  have hfx₀_top : f x₀ ≠ ⊤ := (hf.1 x₀ (hcl (Metric.mem_closedBall_self hr.le))).ne
  have hfx₀_le_M : (f x₀).toReal ≤ M := by
    have h1 := hM x₀ (Metric.mem_closedBall_self hr.le)
    rwa [← EReal.coe_toReal hfx₀_top hfx₀, EReal.coe_le_coe_iff] at h1
  have hlint_n : ∀ n, ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (M - g n y) ≤
      volume (Metric.ball x₀ r) * ENNReal.ofReal (M - (f x₀).toReal) := fun n ↦ by
    have hmean := isViscSubharmonicOn_ball_integral_le_continuous hN hf hr hcl hfx₀
      (hg_cont n) (fun y hy ↦ (hg_bd n y hy).1)
    have hsub_int : IntegrableOn (fun y ↦ M - g n y) (Metric.ball x₀ r) volume :=
      ((continuous_const.sub (hg_cont n)).continuousOn.integrableOn_compact hK).mono_set
        Metric.ball_subset_closedBall
    have hsub_nn : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)), 0 ≤ M - g n y :=
      (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun y hy ↦
        sub_nonneg.mpr (hg_bd n y (Metric.ball_subset_closedBall hy)).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn]
    have hsub_le : ∫ y in Metric.ball x₀ r, (M - g n y) ≤
        volume.real (Metric.ball x₀ r) * (M - (f x₀).toReal) := by
      have hg_int : IntegrableOn (g n) (Metric.ball x₀ r) volume :=
        ((hg_cont n).continuousOn.integrableOn_compact hK).mono_set Metric.ball_subset_closedBall
      rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hg_int, setIntegral_const,
        smul_eq_mul]
      linarith
    have hvol_eq : ENNReal.ofReal (volume.real (Metric.ball x₀ r) * (M - (f x₀).toReal)) =
        volume (Metric.ball x₀ r) * ENNReal.ofReal (M - (f x₀).toReal) := by
      rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact (ENNReal.ofReal_le_ofReal hsub_le).trans_eq hvol_eq
  have hgap_eq : ∀ y ∈ Metric.ball x₀ r,
      gapEReal M (f y) = ⨆ n, ENNReal.ofReal (M - g n y) := fun y hy ↦
    (iSup_ofReal_sub_eq_gapEReal (hM y (Metric.ball_subset_closedBall hy))
      (fun m n hmn ↦ hg_anti m n hmn y)
      (hg_tend y (Metric.ball_subset_closedBall hy))).symm
  have hlint_gap : ∫⁻ y in Metric.ball x₀ r, gapEReal M (f y) ≤
      volume (Metric.ball x₀ r) * ENNReal.ofReal (M - (f x₀).toReal) := by
    have hcongr : ∫⁻ y in Metric.ball x₀ r, gapEReal M (f y) =
        ∫⁻ y in Metric.ball x₀ r, ⨆ n, ENNReal.ofReal (M - g n y) :=
      setLIntegral_congr_fun measurableSet_ball fun y hy ↦ hgap_eq y hy
    rw [hcongr, lintegral_iSup (f := fun n y ↦ ENNReal.ofReal (M - g n y))
      (fun n ↦ (ENNReal.continuous_ofReal.comp (continuous_const.sub (hg_cont n))).measurable)
      (fun m n hmn y ↦ ENNReal.ofReal_le_ofReal (by linarith [hg_anti m n hmn y]))]
    exact iSup_le hlint_n
  have hlint_fin : ∫⁻ y in Metric.ball x₀ r, gapEReal M (f y) < ⊤ :=
    hlint_gap.trans_lt (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)
  have hae_ne_top : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)), gapEReal M (f y) ≠ ⊤ :=
    ae_lt_top' (AEMeasurable.congr
      ((Measurable.iSup fun n ↦
        (ENNReal.continuous_ofReal.comp
          (continuous_const.sub (hg_cont n))).measurable).aemeasurable)
      ((ae_restrict_iff' measurableSet_ball).mpr
        (Eventually.of_forall fun y hy ↦ (hgap_eq y hy).symm))) hlint_fin.ne |>.mono fun _ h ↦ h.ne
  have hae_ne_bot : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)), f y ≠ ⊥ :=
    hae_ne_top.mono fun y hy hbot ↦ hy (by simp [gapEReal, hbot])
  have hae_toReal_eq : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)),
      Tendsto (fun n ↦ g n y) atTop (𝓝 (f y).toReal) := by
    filter_upwards [hae_ne_bot,
      (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun _ hy ↦ hy)] with y hyb hy
    have htop : f y ≠ ⊤ := (hf.1 y (hcl (Metric.ball_subset_closedBall hy))).ne
    have h1 := hg_tend y (Metric.ball_subset_closedBall hy)
    rw [← EReal.coe_toReal htop hyb] at h1
    exact tendsto_real_of_coe_ereal h1
  have hmeas_real : AEStronglyMeasurable (fun y ↦ (f y).toReal)
      (volume.restrict (Metric.ball x₀ r)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hg_cont n).aestronglyMeasurable)
      hae_toReal_eq
  have hint_real : IntegrableOn (fun y ↦ (f y).toReal) (Metric.ball x₀ r) volume := by
    refine ⟨hmeas_real, ?_⟩
    have hdom : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)),
        ‖(f y).toReal‖ₑ ≤ ENNReal.ofReal |M| + gapEReal M (f y) := by
      filter_upwards [hae_ne_bot,
        (ae_restrict_iff' measurableSet_ball).mpr
          (Eventually.of_forall fun _ hy ↦ hy)] with y hyb hy
      have htop : f y ≠ ⊤ := (hf.1 y (hcl (Metric.ball_subset_closedBall hy))).ne
      have hleM : (f y).toReal ≤ M := by
        have h1 := hM y (Metric.ball_subset_closedBall hy)
        rwa [← EReal.coe_toReal htop hyb, EReal.coe_le_coe_iff] at h1
      simp only [Real.eNorm_eq_ofReal_abs, gapEReal, hyb, ↓reduceIte]
      rw [← ENNReal.ofReal_add (abs_nonneg M) (sub_nonneg.mpr hleM)]
      exact ENNReal.ofReal_le_ofReal (by cases abs_cases M <;> cases abs_cases (f y).toReal <;>
        linarith)
    refine (lintegral_mono_ae hdom).trans_lt ?_
    rw [lintegral_add_left measurable_const]
    refine ENNReal.add_lt_top.mpr ⟨?_, hlint_fin⟩
    simp only [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hmean_ereal : f x₀ ≤ (((⨍ y in Metric.ball x₀ r, (f y).toReal : ℝ) : EReal)) := by
    rw [← EReal.coe_toReal hfx₀_top hfx₀, EReal.coe_le_coe_iff]
    have hsub_int : IntegrableOn (fun y ↦ M - (f y).toReal) (Metric.ball x₀ r) volume :=
      (integrableOn_const measure_ball_lt_top.ne).sub hint_real
    have hsub_nn : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)), 0 ≤ M - (f y).toReal := by
      filter_upwards [hae_ne_bot,
        (ae_restrict_iff' measurableSet_ball).mpr
          (Eventually.of_forall fun _ hy ↦ hy)] with y hyb hy
      have htop : f y ≠ ⊤ := (hf.1 y (hcl (Metric.ball_subset_closedBall hy))).ne
      have h1 := hM y (Metric.ball_subset_closedBall hy)
      rw [← EReal.coe_toReal htop hyb, EReal.coe_le_coe_iff] at h1
      linarith
    have hlint_eq : ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (M - (f y).toReal) =
        ∫⁻ y in Metric.ball x₀ r, gapEReal M (f y) :=
      lintegral_congr_ae (hae_ne_bot.mono fun y hyb ↦ by simp [gapEReal, hyb])
    have hreal_le : ∫ y in Metric.ball x₀ r, (M - (f y).toReal) ≤
        volume.real (Metric.ball x₀ r) * (M - (f x₀).toReal) := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn
      rw [hlint_eq] at h1
      have h2 := h1.symm ▸ hlint_gap
      have hvol_eq : volume (Metric.ball x₀ r) * ENNReal.ofReal (M - (f x₀).toReal) =
          ENNReal.ofReal (volume.real (Metric.ball x₀ r) * (M - (f x₀).toReal)) := by
        rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      rw [hvol_eq, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg measureReal_nonneg (sub_nonneg.mpr hfx₀_le_M))] at h2
      exact h2
    rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hint_real, setIntegral_const,
      smul_eq_mul] at hreal_le
    have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hvol_pos]
    linarith
  exact ⟨hae_ne_bot, hint_real, hmean_ereal⟩

/-- **Local integrability and volume mean-value inequality**: if $f \not\equiv -\infty$ is
viscosity $\Delta$-subharmonic on a connected open set $U \subseteq \mathbb{R}^N$ ($N \ge 1$),
then $f > -\infty$ a.e. on $U$, $(f(\cdot)).\mathrm{toReal}$ is locally integrable on $U$, and
$f(x) \le \fint_{B_r(x)} (f(y)).\mathrm{toReal}\,dy$ (in $\mathrm{EReal}$) for every
$\overline{B_r(x)} \subseteq U$ ($r > 0$). -/
theorem isViscSubharmonicOn_locallyIntegrableOn (hN : 1 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hUc : IsConnected U)
    {f : EuclideanSpace ℝ (Fin N) → EReal} (hf : IsViscSubharmonicOn U f)
    (hne : ∃ x₀ ∈ U, f x₀ ≠ ⊥) :
    (∀ᵐ x ∂(volume.restrict U), f x ≠ ⊥) ∧
    LocallyIntegrableOn (fun x ↦ (f x).toReal) U volume ∧
    ∀ ⦃x : EuclideanSpace ℝ (Fin N)⦄ ⦃r : ℝ⦄, 0 < r → Metric.closedBall x r ⊆ U →
      f x ≤ (((⨍ y in Metric.ball x r, (f y).toReal : ℝ) : EReal)) := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ U | ∃ r > 0, Metric.closedBall x r ⊆ U ∧
    IntegrableOn (fun y ↦ (f y).toReal) (Metric.ball x r) volume ∧
    (∀ᵐ y ∂(volume.restrict (Metric.ball x r)), f y ≠ ⊥)}
  have hS_sub : S ⊆ U := fun _ hx ↦ hx.1
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀U, hx₀_ne⟩ := hne
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀U
    have hcl : Metric.closedBall x₀ (r₀ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
    obtain ⟨hae, hint, _⟩ := isViscSubharmonicOn_ball_integrable_and_mean hN hf (half_pos hr₀) hcl
      hx₀_ne
    exact ⟨x₀, hx₀U, r₀ / 2, half_pos hr₀, hcl, hint, hae⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x ⟨_, r, hr, hcl, hint, hae⟩
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    have hyU : y ∈ U := hcl (Metric.ball_subset_closedBall hy)
    have hy_lt : dist y x < r := Metric.mem_ball.mp hy
    set s : ℝ := (r - dist y x) / 2
    have hs : 0 < s := half_pos (sub_pos.mpr hy_lt)
    have hsub_ball : Metric.closedBall y s ⊆ Metric.ball x r := fun z hz ↦ by
      rw [Metric.mem_ball]
      have h1 : dist z y ≤ s := Metric.mem_closedBall.mp hz
      have h2 := dist_triangle z y x
      dsimp only [s] at h1; linarith
    refine ⟨hyU, s, hs, hsub_ball.trans (Metric.ball_subset_closedBall.trans hcl),
      hint.mono_set (Metric.ball_subset_closedBall.trans hsub_ball), ?_⟩
    exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono
      (Metric.ball_subset_closedBall.trans hsub_ball) le_rfl)).ae_le hae
  have hcompl_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxU, hxS⟩
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hUo x hxU
    set r : ℝ := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hcl_r : Metric.closedBall x r ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
    refine ⟨r / 2, half_pos hr, fun y hy ↦ ⟨hcl_r (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_le_self hr.le) hy)), fun hyS ↦ hxS ?_⟩⟩
    obtain ⟨_, δ, hδ, _, _, hae_y⟩ := hyS
    set ρ : ℝ := min δ (r / 2 - dist y x)
    have hρ : 0 < ρ := lt_min hδ (sub_pos.mpr (Metric.mem_ball.mp hy))
    have hball_ρ_sub_δ : Metric.ball y ρ ⊆ Metric.ball y δ :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hball_ρ_sub_x : Metric.ball y ρ ⊆ Metric.ball x (r / 2) := fun z hz ↦ by
      rw [Metric.mem_ball]
      have h1 : dist z y < ρ := Metric.mem_ball.mp hz
      have h2 : ρ ≤ r / 2 - dist y x := min_le_right _ _
      linarith [dist_triangle z y x]
    have hae_ρ : ∀ᵐ z ∂(volume.restrict (Metric.ball y ρ)), f z ≠ ⊥ :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hball_ρ_sub_δ le_rfl)).ae_le hae_y
    have hpos_ρ : volume (Metric.ball y ρ) ≠ 0 := (Metric.measure_ball_pos volume y hρ).ne'
    have hex_z : ∃ z ∈ Metric.ball y ρ, f z ≠ ⊥ := by
      by_contra hall
      push Not at hall
      have hzero : volume.restrict (Metric.ball y ρ) {z | f z ≠ ⊥}ᶜ = 0 := by
        rwa [ae_iff] at hae_ρ
      have hsub_u : Metric.ball y ρ ⊆ {z | f z ≠ ⊥}ᶜ := fun z hz ↦ by
        simp [hall z hz]
      have hle : volume (Metric.ball y ρ) ≤ 0 := by
        calc volume (Metric.ball y ρ)
            = volume.restrict (Metric.ball y ρ) (Metric.ball y ρ) :=
              (Measure.restrict_apply_self volume (Metric.ball y ρ)).symm
          _ ≤ volume.restrict (Metric.ball y ρ) {z | f z ≠ ⊥}ᶜ := measure_mono hsub_u
          _ = 0 := hzero
      exact hpos_ρ (le_antisymm hle bot_le)
    obtain ⟨z, hzρ, hfz_ne⟩ := hex_z
    have hz_half : dist z x < r / 2 := Metric.mem_ball.mp (hball_ρ_sub_x hzρ)
    have hcl_z : Metric.closedBall z (r / 2) ⊆ U := fun w hw ↦ by
      refine hcl_r (Metric.mem_closedBall.mpr ?_)
      have h1 : dist w z ≤ r / 2 := Metric.mem_closedBall.mp hw
      linarith [dist_triangle w z x]
    obtain ⟨hae_z, hint_z, _⟩ := isViscSubharmonicOn_ball_integrable_and_mean hN hf (half_pos hr)
      hcl_z hfz_ne
    set s : ℝ := (r / 2 - dist z x) / 2
    have hs : 0 < s := half_pos (sub_pos.mpr hz_half)
    have hcl_s_sub : Metric.closedBall x s ⊆ Metric.ball z (r / 2) := fun w hw ↦ by
      rw [Metric.mem_ball]
      have h1 : dist w x ≤ s := Metric.mem_closedBall.mp hw
      have h2 := dist_triangle w x z
      rw [dist_comm x z] at h2
      dsimp only [s] at h1; linarith
    exact ⟨hxU, s, hs, hcl_s_sub.trans (Metric.ball_subset_closedBall.trans hcl_z),
      hint_z.mono_set (Metric.ball_subset_closedBall.trans hcl_s_sub),
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono
        (Metric.ball_subset_closedBall.trans hcl_s_sub) le_rfl)).ae_le hae_z⟩
  have hSU : U ⊆ S := by
    refine hUc.isPreconnected.subset_left_of_subset_union hS_open hcompl_open
      (Set.disjoint_iff_inter_eq_empty.mpr (by ext x; simp))
      (fun x hx ↦ by
        by_cases hxS : x ∈ S
        · exact Or.inl hxS
        · exact Or.inr ⟨hx, hxS⟩)
      (hS_ne.imp fun x hx ↦ ⟨hS_sub hx, hx⟩)
  have hloc : LocallyIntegrableOn (fun x ↦ (f x).toReal) U volume := fun x hx ↦ by
    obtain ⟨_, r, hr, _, hint, _⟩ := hSU hx
    exact ⟨Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), hint⟩
  have hae_U : ∀ᵐ x ∂(volume.restrict U), f x ≠ ⊥ := by
    let rOf : U → ℝ := fun x ↦ Classical.choose (hSU x.2).2
    have hrOf : ∀ x : U, 0 < rOf x ∧ Metric.closedBall x.1 (rOf x) ⊆ U ∧
        IntegrableOn (fun y ↦ (f y).toReal) (Metric.ball x.1 (rOf x)) volume ∧
        ∀ᵐ y ∂(volume.restrict (Metric.ball x.1 (rOf x))), f y ≠ ⊥ := fun x ↦
      Classical.choose_spec (hSU x.2).2
    have hU_sub : U ⊆ ⋃ x : U, Metric.ball x.1 (rOf x) := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hrOf ⟨y, hy⟩).1⟩
    obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : U ↦ Metric.ball x.1 (rOf x)) (fun _ ↦ Metric.isOpen_ball)
    have hU_sub_t : U ⊆ ⋃ x ∈ t, Metric.ball x.1 (rOf x) := ht_cov.symm ▸ hU_sub
    have hae_t : ∀ᵐ x ∂(volume.restrict (⋃ i ∈ t, Metric.ball i.1 (rOf i))), f x ≠ ⊥ :=
      (ae_restrict_biUnion_iff (fun i : U ↦ Metric.ball i.1 (rOf i)) ht_cnt
        (fun x ↦ f x ≠ ⊥)).mpr fun i _ ↦ (hrOf i).2.2.2
    exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hU_sub_t le_rfl)).ae_le hae_t
  refine ⟨hae_U, hloc, fun x r hr hcl ↦ ?_⟩
  by_cases hfx : f x = ⊥
  · rw [hfx]; exact bot_le
  · exact (isViscSubharmonicOn_ball_integrable_and_mean hN hf hr hcl hfx).2.2

end ViscSubharmonicMeanValue

end TauCeti.PDE
