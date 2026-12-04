/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Euclidean.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.Normed.Module.Ball.Touching
import TauCeti.Topology.Connected.Basic

/-!
# Strong Maximum and Minimum Principles for Non-Divergence Parabolic Equations

Establishes Nirenberg's strong maximum and minimum principles for second-order uniformly parabolic
operators in non-divergence form
`P u = ∂ₜ u - ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ u - bⁱ ∂ᵢ u - c u`
on connected open sets `U ⊆ EuclideanSpace ℝ ι` over `[0, T]` (`T > 0`):

1. **Horizontal slice propagation** (`PDE.parabolic_slice_const_of_isMaxOn`): if `P u ≤ 0` on
   `(0, T] × U` with `c ≤ 0`, `u ≤ M` on `[0, T] × U` with `0 ≤ M`, and `u t₁ x₀ = M` at some
   `(t₁, x₀) ∈ (0, T] × U`, then `u t₁ ≡ M` on `U` via Nirenberg's backward-paraboloid barrier and
   touching-ball argument.
2. **Parabolic strong maximum and minimum principles**
   (`PDE.parabolic_strong_maximum_principle`,
   `PDE.parabolic_strong_maximum_principle_zero_order_zero`,
   `PDE.parabolic_strong_minimum_principle`,
   `PDE.parabolic_strong_minimum_principle_zero_order_zero`): backward propagation in time via
   radial quartic bump barriers forces `u ≡ M` on `[0, t₀] × U`.
3. **Witnesses** (`PDE.piecewise_cubic_strong_max_witness`,
   `PDE.sin_exp_antidamping_strong_max_counterexample`): positive and sharpness witnesses showing
   the necessity of `c ≤ 0` and `0 ≤ M`.

## Main declarations

* `PDE.parabolic_slice_const_of_isMaxOn`
* `PDE.parabolic_strong_maximum_principle`
* `PDE.parabolic_strong_maximum_principle_zero_order_zero`
* `PDE.parabolic_strong_minimum_principle`
* `PDE.parabolic_strong_minimum_principle_zero_order_zero`
* `PDE.piecewise_cubic_strong_max_witness`
* `PDE.sin_exp_antidamping_strong_max_counterexample`
-/

public section

noncomputable section

namespace PDE

open Filter Function Matrix Metric Set TauCeti TauCeti.PDE Topology
open scoped ContDiff RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Section 1: Backward-paraboloid barrier and horizontal slice propagation -/

section BackwardParaboloid

/-- Pointwise evaluation of `∂ₜ w - ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ w - ∂_v w - c w` on Nirenberg's backward
paraboloid barrier `w(t, x) = exp (-α (‖x - y'‖² + κ (t₁ - t))) - exp (-α r²)`. -/
private lemma deriv_sub_op_nirenberg_barrier_le
    {A : Matrix ι ι ℝ} {y' x v : EuclideanSpace ℝ ι}
    {t₁ t r ρ κ α c lam Λ β γ : ℝ}
    (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (htr : A.trace ≤ Λ) (hv : ‖v‖ ≤ β) (hc : c ≤ 0) (hc_low : -γ ≤ c)
    (hρ : 0 ≤ ρ) (hρx : ρ ≤ ‖x - y'‖) (hxr : ‖x - y'‖ ≤ r)
    (hα : 1 ≤ α) (hαbig : κ + 2 * |Λ| + 2 * r * |β| + |γ| ≤ 4 * lam * ρ ^ 2 * α) :
    let w : ℝ → EuclideanSpace ℝ ι → ℝ := fun s z ↦
      Real.exp (-α * (‖z - y'‖ ^ 2 + κ * (t₁ - s))) - Real.exp (-α * r ^ 2)
    deriv (fun s ↦ w s x) t -
      (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (w t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (w t) x v + c * w t x) ≤ 0 := by
  intro w
  set e_t : ℝ := Real.exp (-α * κ * (t₁ - t))
  set e_x : ℝ := Real.exp (-α * ‖x - y'‖ ^ 2)
  set g : ℝ := Real.exp (-α * (‖x - y'‖ ^ 2 + κ * (t₁ - t)))
  have hg_eq : e_t * e_x = g := by
    dsimp only [e_t, e_x, g]
    rw [← Real.exp_add]
    congr 1; ring
  have hg_pos : 0 < g := Real.exp_pos _
  have hwt_fun : w t = fun z ↦ e_t * Real.exp (-α * ‖z - y'‖ ^ 2) - Real.exp (-α * r ^ 2) := by
    ext z; dsimp only [w, e_t]; rw [← Real.exp_add]; ring_nf
  have hw_dt : HasDerivAt (fun s ↦ w s x) (α * κ * g) t := by
    have hlin : HasDerivAt (fun s ↦ -α * (‖x - y'‖ ^ 2 + κ * (t₁ - s))) (α * κ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ t₁ - s) (-1) t :=
        ((hasDerivAt_const t t₁).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact (((h1.const_mul κ).const_add (‖x - y'‖ ^ 2)).const_mul (-α)).congr_deriv (by ring)
    exact ((hlin.exp).sub_const _).congr_deriv (by dsimp only [g]; ring)
  have hwt_fderiv : fderiv ℝ (w t) =
      fun z ↦ e_t • fderiv ℝ (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2)) z := by
    ext z u
    have hcd : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖y - y'‖ ^ 2)) z :=
      ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp.contDiffAt
        |>.differentiableAt two_ne_zero)
    have heq : w t = (fun y ↦ e_t * Real.exp (-α * ‖y - y'‖ ^ 2) + -Real.exp (-α * r ^ 2)) := by
      rw [hwt_fun]; ext y; ring
    rw [heq, fderiv_add_const]
    have hsm : (fun y ↦ e_t * Real.exp (-α * ‖y - y'‖ ^ 2)) =
        e_t • fun y : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖y - y'‖ ^ 2) := rfl
    rw [hsm, fderiv_const_smul hcd]
  have hwt_fderiv2 : fderiv ℝ (fderiv ℝ (w t)) x =
      e_t • fderiv ℝ (fderiv ℝ (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2))) x := by
    have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖y - y'‖ ^ 2)) x :=
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp.contDiffAt
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2))) x :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [hwt_fderiv]
    exact fderiv_const_smul hfd_diff e_t
  have hspatial :
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (w t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (w t) x v =
      (4 * α ^ 2 * A.toQuadraticForm' (x - y') - 2 * α * A.trace - 2 * α * ⟪x - y', v⟫) * g := by
    rw [hwt_fderiv2, hwt_fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hsum : ∑ i, ∑ j, A i j * (e_t * fderiv ℝ (fderiv ℝ
          (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2))) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) +
        e_t * fderiv ℝ (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2)) x v =
        e_t * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2)) x v) := by
      have hm : ∀ i j, A i j * (e_t * fderiv ℝ (fderiv ℝ (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          e_t * (A i j * fderiv ℝ (fderiv ℝ (fun y ↦ Real.exp (-α * ‖y - y'‖ ^ 2))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun _ _ ↦ by ring
      simp_rw [hm, ← Finset.mul_sum, mul_add]
    rw [hsum, sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq, ← hg_eq]
    ring
  have hQ : lam * ρ ^ 2 ≤ A.toQuadraticForm' (x - y') :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρx 2) hlam.le).trans (hA (x - y'))
  have hr0 : 0 ≤ r := hρ.trans (hρx.trans hxr)
  have hinner : ⟪x - y', v⟫ ≤ r * |β| :=
    (real_inner_le_norm _ _).trans (mul_le_mul hxr (hv.trans (le_abs_self β)) (norm_nonneg _) hr0)
  have hcw : -γ * g ≤ c * w t x := by
    have hw_le_g : w t x ≤ g := by
      dsimp only [w, g]; linarith [Real.exp_pos (-α * r ^ 2)]
    exact (mul_le_mul_of_nonneg_right hc_low hg_pos.le).trans (mul_le_mul_of_nonpos_left hw_le_g hc)
  have hneg_cw : -c * w t x ≤ |γ| * g :=
    (show -c * w t x ≤ γ * g by linarith).trans
      (mul_le_mul_of_nonneg_right (le_abs_self γ) hg_pos.le)
  rw [hw_dt.deriv, hspatial]
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hpoly : α * κ - (4 * α ^ 2 * A.toQuadraticForm' (x - y') -
      2 * α * A.trace - 2 * α * ⟪x - y', v⟫) + |γ| ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α ^ 2),
      mul_le_mul_of_nonneg_left hαbig hα0, mul_le_mul_of_nonneg_left (le_abs_self Λ) hα0,
      mul_le_mul_of_nonneg_left hinner hα0, mul_le_mul_of_nonneg_right hα (abs_nonneg γ),
      htr]
  have hmul := mul_nonpos_of_nonpos_of_nonneg hpoly hg_pos.le
  linarith

/-- Comparison against Nirenberg's backward-paraboloid barrier on the compact parabolic lens
`{‖x - y'‖² + κ (t₁ - t) ≤ r², ‖x - x₀‖ ≤ ρ, t_bot ≤ t ≤ t₁}`. -/
private lemma exists_le_paraboloid_cap_barrier
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {y' x₀ : EuclideanSpace ℝ ι} {t₁ r ρ κ η lam Λ β γ M : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ) (hη : 0 < η)
    (hlam : 0 < lam)
    (ha : ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ closedBall y' r,
      ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ closedBall y' r, (a t x).trace ≤ Λ)
    (hb : ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ closedBall y' r, ‖b t x‖ ≤ β)
    (hc : ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ closedBall y' r, c t x ≤ 0)
    (hc_low : ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ closedBall y' r, -γ ≤ c t x)
    (hcont : ContinuousOn (uncurry u) (Icc (t₁ - r ^ 2 / κ) t₁ ×ˢ closedBall y' r))
    (hcd : ∀ t ∈ Ioc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ ball y' r, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ t ∈ Ioc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ ball y' r,
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ t ∈ Ioc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ ball y' r,
      deriv (fun s ↦ u s x) t ≤
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hM_nn : 0 ≤ M)
    (hle : ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ closedBall y' r, u t x ≤ M)
    (hlat : ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ x ∈ closedBall y' r ∩ sphere x₀ ρ,
      u t x ≤ M - η)
    (hdist_min : ∀ t x, t ∈ Icc (t₁ - r ^ 2 / κ) t₁ →
      ‖x - y'‖ ^ 2 + κ * (t₁ - t) ≤ r ^ 2 → ‖x - x₀‖ ≤ ρ → ρ ≤ ‖x - y'‖) :
    ∃ α > 0, ∃ δ > 0, ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ x,
      ‖x - y'‖ ^ 2 + κ * (t₁ - t) ≤ r ^ 2 → ‖x - x₀‖ ≤ ρ →
        u t x - M + δ * (Real.exp (-α * (‖x - y'‖ ^ 2 + κ * (t₁ - t))) -
          Real.exp (-α * r ^ 2)) ≤ 0 := by
  let t_bot : ℝ := t₁ - r ^ 2 / κ
  let α : ℝ := 1 + (κ + 2 * |Λ| + 2 * r * |β| + |γ|) / (4 * lam * ρ ^ 2)
  have hα1 : 1 ≤ α := by
    have hnn : 0 ≤ (κ + 2 * |Λ| + 2 * r * |β| + |γ|) / (4 * lam * ρ ^ 2) := by positivity
    linarith
  have hα_pos : 0 < α := zero_lt_one.trans_le hα1
  have hα_big : κ + 2 * |Λ| + 2 * r * |β| + |γ| ≤ 4 * lam * ρ ^ 2 * α := by
    have hden : 0 < 4 * lam * ρ ^ 2 := by positivity
    dsimp only [α]; rw [mul_add, mul_one, mul_div_cancel₀ _ hden.ne']; linarith
  let δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  refine ⟨α, hα_pos, δ, hδ, ?_⟩
  let w : ℝ → EuclideanSpace ℝ ι → ℝ := fun s z ↦
    Real.exp (-α * (‖z - y'‖ ^ 2 + κ * (t₁ - s))) - Real.exp (-α * r ^ 2)
  let P_cl : Set (ℝ × EuclideanSpace ℝ ι) :=
    {p | p.1 ∈ Icc t_bot t₁ ∧ ‖p.2 - y'‖ ^ 2 + κ * (t₁ - p.1) ≤ r ^ 2 ∧ ‖p.2 - x₀‖ ≤ ρ}
  have hP_sub : P_cl ⊆ Icc t_bot t₁ ×ˢ closedBall y' r := fun p hp ↦ by
    refine ⟨hp.1, mem_closedBall.mpr ?_⟩
    have hsq : ‖p.2 - y'‖ ^ 2 ≤ r ^ 2 := by nlinarith [hp.2.1, hp.1.2, hκ.le]
    rw [dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp hsq
  have hP_closed : IsClosed P_cl := by
    have h1 : IsClosed {p : ℝ × EuclideanSpace ℝ ι | p.1 ∈ Icc t_bot t₁} :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × EuclideanSpace ℝ ι | ‖p.2 - y'‖ ^ 2 + κ * (t₁ - p.1) ≤ r ^ 2} :=
      isClosed_le (((continuous_snd.sub continuous_const).norm.pow 2).add
        (continuous_const.mul (continuous_const.sub continuous_fst))) continuous_const
    have h3 : IsClosed {p : ℝ × EuclideanSpace ℝ ι | ‖p.2 - x₀‖ ≤ ρ} :=
      isClosed_le (continuous_snd.sub continuous_const).norm continuous_const
    exact h1.inter (h2.inter h3)
  have hP_cpt : IsCompact P_cl :=
    (isCompact_Icc.prod (isCompact_closedBall y' r)).of_isClosed_subset hP_closed hP_sub
  have hw_cont : Continuous (uncurry w) := by
    change Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
      Real.exp (-α * (‖p.2 - y'‖ ^ 2 + κ * (t₁ - p.1))) - Real.exp (-α * r ^ 2)
    fun_prop
  have hw_c2 : ∀ s : ℝ, ContDiff ℝ 2 (w s) := fun s ↦
    ((contDiff_const.mul (((contDiff_id.sub contDiff_const).norm_sq ℝ).add
      contDiff_const)).exp).sub contDiff_const
  have hw_dt : ∀ (s : ℝ) (z : EuclideanSpace ℝ ι),
      DifferentiableAt ℝ (fun τ ↦ w τ z) s := fun s z ↦ by
    change DifferentiableAt ℝ (fun τ : ℝ ↦
      Real.exp (-α * (‖z - y'‖ ^ 2 + κ * (t₁ - τ))) - Real.exp (-α * r ^ 2)) s
    fun_prop
  have hε_le : ∀ ε > 0, ∀ p ∈ P_cl,
      u p.1 p.2 - M + δ * w p.1 p.2 - ε * (p.1 - t_bot) ≤ 0 := by
    intro ε hε p hp
    let v : ℝ → EuclideanSpace ℝ ι → ℝ := fun s z ↦
      u s z - M + δ * w s z - ε * (s - t_bot)
    have hv_cont : ContinuousOn (uncurry v) P_cl := by
      have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ u q.1 q.2 - M) P_cl :=
        (hcont.mono hP_sub).sub continuousOn_const
      have h2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦
          δ * w q.1 q.2 - ε * (q.1 - t_bot)) P_cl :=
        ((continuous_const.mul hw_cont).sub
          (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn
      exact ContinuousOn.congr (h1.add h2) fun q _ ↦ by
        rw [Pi.add_apply]; dsimp only [v, uncurry_def]; ring
    obtain ⟨p_max, hp_mem, hp_max⟩ := hP_cpt.exists_isMaxOn ⟨p, hp⟩ hv_cont
    refine (isMaxOn_iff.mp hp_max p hp).trans ?_
    by_contra! hv_pos
    rcases p_max with ⟨t_s, x_s⟩
    have hts_mem : t_s ∈ Icc t_bot t₁ := hp_mem.1
    have hpar_le : ‖x_s - y'‖ ^ 2 + κ * (t₁ - t_s) ≤ r ^ 2 := hp_mem.2.1
    have hx₀_le : ‖x_s - x₀‖ ≤ ρ := hp_mem.2.2
    have hxs_cb : x_s ∈ closedBall y' r := (hP_sub hp_mem).2
    have hpar_lt : ‖x_s - y'‖ ^ 2 + κ * (t₁ - t_s) < r ^ 2 := by
      refine lt_of_le_of_ne hpar_le fun heq ↦ ?_
      have hw0 : w t_s x_s = 0 := by dsimp only [w]; rw [heq, sub_self]
      have huM : u t_s x_s ≤ M := hle t_s hts_mem x_s hxs_cb
      have heps : 0 ≤ ε * (t_s - t_bot) := mul_nonneg hε.le (sub_nonneg.mpr hts_mem.1)
      have hv_eq : u t_s x_s - M + δ * w t_s x_s - ε * (t_s - t_bot) > 0 := hv_pos
      rw [hw0, mul_zero, add_zero] at hv_eq
      linarith
    have hts_gt : t_bot < t_s := by
      by_contra! hle_bot
      have hts_eq : t_s = t_bot := le_antisymm hle_bot hts_mem.1
      have hk_eq : κ * (t₁ - t_s) = r ^ 2 := by
        rw [hts_eq]; dsimp only [t_bot]; field_simp [hκ.ne']; ring
      linarith [sq_nonneg ‖x_s - y'‖]
    have hxs_ball : x_s ∈ ball y' r := by
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖x_s - y'‖ ^ 2 < r ^ 2 := by nlinarith [hts_mem.2, hκ.le]
      exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hsq
    have hx₀_lt : ‖x_s - x₀‖ < ρ := by
      refine lt_of_le_of_ne hx₀_le fun heq ↦ ?_
      have hxs_sph : x_s ∈ closedBall y' r ∩ sphere x₀ ρ :=
        ⟨hxs_cb, by rwa [mem_sphere, dist_eq_norm]⟩
      have hu_lat := hlat t_s hts_mem x_s hxs_sph
      have hw_le1 : w t_s x_s ≤ 1 := by
        have harg : -α * (‖x_s - y'‖ ^ 2 + κ * (t₁ - t_s)) ≤ 0 := by
          have : 0 ≤ ‖x_s - y'‖ ^ 2 + κ * (t₁ - t_s) := by
            nlinarith [sq_nonneg ‖x_s - y'‖, hts_mem.2]
          nlinarith
        linarith [Real.exp_le_one_iff.mpr harg, Real.exp_pos (-α * r ^ 2)]
      have heps : 0 ≤ ε * (t_s - t_bot) := mul_nonneg hε.le (sub_nonneg.mpr hts_mem.1)
      have hv_eq : u t_s x_s - M + (η / 2) * w t_s x_s - ε * (t_s - t_bot) > 0 := hv_pos
      nlinarith
    have hts_ioc : t_s ∈ Ioc t_bot t₁ := ⟨hts_gt, hts_mem.2⟩
    have hx_open : ∃ r₁ > 0, ∀ z ∈ ball x_s r₁, (t_s, z) ∈ P_cl := by
      have hO : IsOpen {z : EuclideanSpace ℝ ι |
          ‖z - y'‖ ^ 2 + κ * (t₁ - t_s) < r ^ 2 ∧ ‖z - x₀‖ < ρ} :=
        (isOpen_lt (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
          continuous_const).inter
          (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hO x_s ⟨hpar_lt, hx₀_lt⟩
      refine ⟨r₁, hr₁, fun z hz ↦ ⟨hts_mem, (hr₁_sub hz).1.le, (hr₁_sub hz).2.le⟩⟩
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hx_open
    have hloc_max : IsLocalMax (v t_s) x_s :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds x_s hr₁_pos) fun z hz ↦
        isMaxOn_iff.mp hp_max (t_s, z) (hr₁_sub z hz)
    let gap : ℝ := r ^ 2 - (‖x_s - y'‖ ^ 2 + κ * (t₁ - t_s))
    have hgap_pos : 0 < gap := sub_pos.mpr hpar_lt
    let s_low : ℝ := max t_bot (t_s - gap / κ)
    have hs_low_lt : s_low < t_s := max_lt hts_gt (by linarith [div_pos hgap_pos hκ])
    have hleft_t : IsLocalMaxOn (fun s ↦ v s x_s) (Iic t_s) t_s := by
      refine Filter.eventually_of_mem (Icc_mem_nhdsLE hs_low_lt) fun s hs ↦ ?_
      apply isMaxOn_iff.mp hp_max (s, x_s)
      have hs_bot : t_bot ≤ s := (le_max_left _ _).trans hs.1
      have hs_gap : t_s - gap / κ ≤ s := (le_max_right _ _).trans hs.1
      have hpar_s : ‖x_s - y'‖ ^ 2 + κ * (t₁ - s) ≤ r ^ 2 := by
        have h1 : κ * (t_s - s) ≤ gap := (le_div_iff₀' hκ).mp (by linarith)
        dsimp only [gap] at h1
        linarith
      exact ⟨⟨hs_bot, hs.2.trans hts_mem.2⟩, hpar_s, hx₀_le⟩
    have hv_dt : HasDerivAt (fun s ↦ v s x_s)
        (deriv (fun s ↦ u s x_s) t_s + δ * deriv (fun s ↦ w s x_s) t_s - ε) t_s := by
      have h1 := (hdiff t_s hts_ioc x_s hxs_ball).hasDerivAt.sub_const M
      have h2 := (hw_dt t_s x_s).hasDerivAt.const_mul δ
      have h3 := ((hasDerivAt_id t_s).sub_const t_bot).const_mul ε
      exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by ring)
    have hv_dt_nn : 0 ≤ deriv (fun s ↦ u s x_s) t_s + δ * deriv (fun s ↦ w s x_s) t_s - ε := by
      rw [← hv_dt.deriv]
      exact hleft_t.hasDerivWithinAt_Iic_nonneg (hv_dt.deriv ▸ hv_dt.hasDerivWithinAt)
    have hvt_fun : v t_s = fun z ↦ (u t_s + δ • w t_s) z + -(M + ε * (t_s - t_bot)) := by
      ext z; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hvt_cd : ContDiffAt ℝ 2 (v t_s) x_s :=
      (((hcd t_s hts_ioc x_s hxs_ball).sub contDiffAt_const).add
        ((hw_c2 t_s).contDiffAt.const_smul δ)).sub contDiffAt_const
    have hgrad_v : fderiv ℝ (v t_s) x_s (b t_s x_s) = 0 := by
      rw [hloc_max.fderiv_eq_zero, _root_.zero_apply]
    have hhess_v : ∑ i, ∑ j, a t_s x_s i j * fderiv ℝ (fderiv ℝ (v t_s)) x_s
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 :=
      sum_mul_fderiv_fderiv_nonpos_of_isLocalMax
        (fun ξ ↦ (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)).trans (ha t_s hts_mem x_s hxs_cb ξ))
        hvt_cd hloc_max
    have hvt_spatial :
        ∑ i, ∑ j, a t_s x_s i j * fderiv ℝ (fderiv ℝ (v t_s)) x_s
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (v t_s) x_s (b t_s x_s) =
        (∑ i, ∑ j, a t_s x_s i j * fderiv ℝ (fderiv ℝ (u t_s)) x_s
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (u t_s) x_s (b t_s x_s)) +
        δ * (∑ i, ∑ j, a t_s x_s i j * fderiv ℝ (fderiv ℝ (w t_s)) x_s
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (w t_s) x_s (b t_s x_s)) := by
      have hfd_eq : fderiv ℝ (v t_s) = fderiv ℝ (u t_s + δ • w t_s) := by
        ext z u'
        rw [hvt_fun, fderiv_add_const]
      have hfd2_eq :
          fderiv ℝ (fderiv ℝ (v t_s)) x_s = fderiv ℝ (fderiv ℝ (u t_s + δ • w t_s)) x_s := by
        rw [hfd_eq]
      rw [hfd2_eq, hfd_eq]
      exact sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a t_s x_s)
        (hcd t_s hts_ioc x_s hxs_ball) (hw_c2 t_s).contDiffAt δ (b t_s x_s)
    have hrho_le : ρ ≤ ‖x_s - y'‖ := hdist_min t_s x_s hts_mem hpar_le hx₀_le
    have hnorm_xs_le : ‖x_s - y'‖ ≤ r := by
      have h1 : dist x_s y' ≤ r := mem_closedBall.mp hxs_cb
      rwa [dist_eq_norm] at h1
    have hw_ineq := deriv_sub_op_nirenberg_barrier_le (A := a t_s x_s) (v := b t_s x_s)
      (c := c t_s x_s) (t₁ := t₁) (t := t_s) (r := r) (ρ := ρ) (κ := κ) (α := α)
      hlam (ha t_s hts_mem x_s hxs_cb) (htr t_s hts_mem x_s hxs_cb)
      (hb t_s hts_mem x_s hxs_cb) (hc t_s hts_mem x_s hxs_cb) (hc_low t_s hts_mem x_s hxs_cb)
      hρ.le hrho_le hnorm_xs_le hα1 hα_big
    have hu_ineq := hsub t_s hts_ioc x_s hxs_ball
    have hc_mul_M : c t_s x_s * M ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hc t_s hts_mem x_s hxs_cb) hM_nn
    have hc_mul_v : c t_s x_s * v t_s x_s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hc t_s hts_mem x_s hxs_cb) hv_pos.le
    have hc_eps : 0 ≤ (-c t_s x_s) * (ε * (t_s - t_bot)) :=
      mul_nonneg (neg_nonneg.mpr (hc t_s hts_mem x_s hxs_cb))
        (mul_nonneg hε.le (sub_nonneg.mpr hts_mem.1))
    dsimp only at hvt_spatial hw_ineq
    have hv_eq : v t_s x_s = u t_s x_s - M + δ * w t_s x_s - ε * (t_s - t_bot) := rfl
    nlinarith [mul_le_mul_of_nonneg_left hw_ineq hδ.le]
  intro t ht x hpar hx₀
  have hp : (t, x) ∈ P_cl := ⟨ht, hpar, hx₀⟩
  have ht_sub : 0 ≤ r ^ 2 / κ := div_nonneg (sq_nonneg r) hκ.le
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have h1 := hε_le (ε / (r ^ 2 / κ + 1)) (div_pos hε (by positivity)) (t, x) hp
  have hbound : (ε / (r ^ 2 / κ + 1)) * (t - t_bot) < ε := by
    have hle_len : t - t_bot ≤ r ^ 2 / κ := by dsimp only [t_bot]; linarith [ht.2]
    have h1' : (t - t_bot) / (r ^ 2 / κ + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc (ε / (r ^ 2 / κ + 1)) * (t - t_bot)
        = ε * ((t - t_bot) / (r ^ 2 / κ + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left h1' hε
      _ = ε := mul_one ε
  linarith

/-- **Horizontal slice propagation for parabolic subsolutions.** If `u` is continuous on
`[0, T] × U`, `C²` in space and differentiable in time on `(0, T] × U`, satisfies
`∂ₜ u ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ u + bⁱ ∂ᵢ u + c u` on `(0, T] × U` with locally uniformly elliptic `a`,
locally bounded `tr a`, `‖b‖`, and `-γ ≤ c ≤ 0`, and `u ≤ M` (`0 ≤ M`) on `[0, T] × U` with
`u t₁ x₀ = M` for some `t₁ ∈ (0, T]` and `x₀ ∈ U`, then `u t₁ ≡ M` on `U`. -/
theorem parabolic_slice_const_of_isMaxOn
    {U : Set (EuclideanSpace ℝ ι)} {T M t₁ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hU : IsOpen U) (hUconn : IsPreconnected U)
    (ht₁ : t₁ ∈ Ioc 0 T) (hx₀ : x₀ ∈ U)
    (hloc : ∀ (K : Set (EuclideanSpace ℝ ι)) (a₀ b₀ : ℝ),
      IsCompact K → K ⊆ U → 0 < a₀ → a₀ ≤ b₀ → b₀ ≤ T →
      ∃ lam Lam β γ, 0 < lam ∧ ∀ t ∈ Icc a₀ b₀, ∀ x ∈ K,
        (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ) ∧
          (a t x).trace ≤ Lam ∧ ‖b t x‖ ≤ β ∧ c t x ≤ 0 ∧ -γ ≤ c t x)
    (hcont : ContinuousOn (uncurry u) (Icc 0 T ×ˢ U))
    (hcd : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      deriv (fun s ↦ u s x) t ≤
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hM_nn : 0 ≤ M)
    (hle : ∀ t ∈ Icc 0 T, ∀ x ∈ U, u t x ≤ M)
    (heq : u t₁ x₀ = M) :
    EqOn (u t₁) (Function.const _ M) U := by
  have hu_cont_slice : ∀ x ∈ U, ContinuousAt (u t₁) x := fun x hx ↦
    (hcd t₁ ht₁ x hx).continuousAt
  rw [← heq]
  refine hUconn.eqOn_const_of_eventually_eq hx₀ hu_cont_slice fun x hx hxu ↦ ?_
  have hxu_eq : u t₁ x = M := hxu.trans heq
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hU x hx
  let R₁ : ℝ := R₀ / 2
  have hR₁_pos : 0 < R₁ := half_pos hR₀_pos
  have hR₁_sub : closedBall x R₁ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR₀_pos)).trans hR₀_sub
  let t_low : ℝ := t₁ / 2
  have ht_low_pos : 0 < t_low := half_pos ht₁.1
  have ht_low_le : t_low ≤ t₁ := half_le_self ht₁.1.le
  obtain ⟨lam, Lam, β, γ, hlam, hcoeff⟩ :=
    hloc (closedBall x R₁) t_low t₁ (isCompact_closedBall x R₁) hR₁_sub ht_low_pos ht_low_le ht₁.2
  have hmax_x : IsLocalMax (u t₁) x :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x hR₀_pos) fun z hz ↦
      hxu_eq.symm ▸ hle t₁ (Ioc_subset_Icc_self ht₁) z (hR₀_sub hz)
  have hxt_ev : ∀ᶠ z in 𝓝 x, u t₁ z = u t₁ x := by
    refine eventually_eq_of_isLocalMax_of_forall_not_lt_ball
      (closedBall_mem_nhds x hR₁_pos)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x hR₀_pos) fun z hz ↦
        (hcd t₁ ht₁ z (hR₀_sub hz)).continuousAt)
      hmax_x
      fun y e R hR he hball hxt_max hxt_eq hlt ↦ ?_
    set x_t : EuclideanSpace ℝ ι := y + R • e
    have hxt_sph : x_t ∈ sphere y R := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_of_nonneg hR.le]
    have hxt_cb : x_t ∈ closedBall x R₁ := hball (sphere_subset_closedBall hxt_sph)
    have hxt_U : x_t ∈ U := hR₁_sub hxt_cb
    have hxt_M : u t₁ x_t = M := hxt_eq.trans hxu_eq
    set y' : EuclideanSpace ℝ ι := midpoint ℝ y x_t
    set r : ℝ := R / 2
    set ρ : ℝ := R / 4
    have hr_pos : 0 < r := half_pos hR
    have hρ_pos : 0 < ρ := by positivity
    have hxt_y' : dist x_t y' = r := by
      rw [dist_comm, dist_midpoint_right, Real.norm_two, dist_comm,
        mem_sphere.mp hxt_sph]; ring
    have hball_y' : ∀ z, dist z y' ≤ r → z ≠ x_t → z ∈ ball y R := fun z hz hzx ↦ by
      have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
        z y x_t
      have hyx : dist y x_t = R := by rw [dist_comm]; exact mem_sphere.mp hxt_sph
      rw [hyx] at h
      have hpos : 0 < dist z x_t := dist_pos.mpr hzx
      dsimp only [y', r] at hz ⊢
      rw [mem_ball]
      nlinarith [dist_nonneg (x := z) (y := y), dist_nonneg (x := z) (y := midpoint ℝ y x_t)]
    have hcb_y'_sub : closedBall y' r ⊆ closedBall x R₁ := fun z hz ↦ by
      by_cases hzx : z = x_t
      · exact hzx ▸ hxt_cb
      · exact hball (ball_subset_closedBall (hball_y' z (mem_closedBall.mp hz) hzx))
    let K₁ : Set (EuclideanSpace ℝ ι) := closedBall y' r ∩ sphere x_t ρ
    have hK₁_cpt : IsCompact K₁ := (isCompact_closedBall y' r).inter (isCompact_sphere x_t ρ)
    have hK₁_ne : K₁.Nonempty := by
      refine ⟨x_t - ρ • e, mem_closedBall.mpr ?_, ?_⟩
      · have hdiff_pt : x_t - ρ • e - y' = (r - ρ) • e := by
          dsimp only [y', x_t]; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
        have hrρ : ρ ≤ r := by dsimp only [r, ρ]; linarith
        rw [dist_eq_norm, hdiff_pt, norm_smul, he, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
          Real.norm_of_nonneg hρ_pos.le]
    have hK₁_ball : ∀ z ∈ K₁, z ∈ ball y R := fun z hz ↦
      hball_y' z (mem_closedBall.mp hz.1) fun hzx ↦ by
        have hsph := mem_sphere.mp hz.2
        rw [hzx, dist_self] at hsph
        exact hρ_pos.ne hsph
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hK₁_cpt.exists_isMaxOn hK₁_ne
      (fun z hz ↦ (hcd t₁ ht₁ z (hR₁_sub (hcb_y'_sub hz.1))).continuousAt.continuousWithinAt)
    set η : ℝ := M - u t₁ z₀
    have hη_pos : 0 < η := sub_pos.mpr (hxt_M ▸ hlt z₀ (hK₁_ball z₀ hz₀_mem))
    have hK₁_sub_U : Icc t_low t₁ ×ˢ K₁ ⊆ Icc 0 T ×ˢ U :=
      prod_mono (Icc_subset_Icc ht_low_pos.le ht₁.2) fun z hz ↦ hR₁_sub (hcb_y'_sub hz.1)
    have huc : UniformContinuousOn (uncurry u) (Icc t_low t₁ ×ˢ K₁) :=
      (isCompact_Icc.prod hK₁_cpt).uniformContinuousOn_of_continuous (hcont.mono hK₁_sub_U)
    obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη_pos)
    let δ_gap : ℝ := min (t₁ - t_low) δ_uc
    have hδ_gap_pos : 0 < δ_gap := lt_min (by dsimp only [t_low]; linarith [ht₁.1]) hδ_uc_pos
    let κ : ℝ := max (2 * r ^ 2 / δ_gap) 1
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hrκ_le : r ^ 2 / κ ≤ δ_gap / 2 := by
      have h1 : 2 * r ^ 2 / δ_gap ≤ κ := le_max_left _ _
      rw [div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : 2 * r ^ 2 ≤ κ * δ_gap := (div_le_iff₀ hδ_gap_pos).mp h1
      linarith
    have ht_bot_gt : t_low < t₁ - r ^ 2 / κ := by
      have h1 : δ_gap / 2 < t₁ - t_low := by
        have : δ_gap ≤ t₁ - t_low := min_le_left _ _
        linarith
      linarith
    have hrκ_lt_uc : r ^ 2 / κ < δ_uc := by
      have h1 : δ_gap / 2 < δ_uc := by
        have : δ_gap ≤ δ_uc := min_le_right _ _
        linarith
      linarith
    have hIcc_sub : Icc (t₁ - r ^ 2 / κ) t₁ ⊆ Icc t_low t₁ :=
      Icc_subset_Icc_left ht_bot_gt.le
    have hIoc_sub : Ioc (t₁ - r ^ 2 / κ) t₁ ⊆ Ioc 0 T := fun t ht ↦
      ⟨lt_of_lt_of_le ht_low_pos (hIcc_sub (Ioc_subset_Icc_self ht)).1, ht.2.trans ht₁.2⟩
    have hlat_η : ∀ t ∈ Icc (t₁ - r ^ 2 / κ) t₁, ∀ z ∈ closedBall y' r ∩ sphere x_t ρ,
        u t z ≤ M - η / 2 := by
      intro t ht z hz
      have hp_mem : (t, z) ∈ Icc t_low t₁ ×ˢ K₁ := ⟨hIcc_sub ht, hz⟩
      have hq_mem : (t₁, z) ∈ Icc t_low t₁ ×ˢ K₁ := ⟨⟨ht_low_le, le_rfl⟩, hz⟩
      have hdist_pq : dist (t, z) (t₁, z) < δ_uc := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
        linarith [ht.1]
      have hdiff_u := hδ_uc (t, z) hp_mem (t₁, z) hq_mem hdist_pq
      have hle_z₀ : u t₁ z ≤ u t₁ z₀ := hz₀_max hz
      have huz_le : u t₁ z ≤ M - η := by
        dsimp only [η]
        linarith
      have h1 : u t z - u t₁ z < η / 2 := (abs_lt.mp hdiff_u).2
      linarith
    have hdist_min : ∀ t z, t ∈ Icc (t₁ - r ^ 2 / κ) t₁ →
        ‖z - y'‖ ^ 2 + κ * (t₁ - t) ≤ r ^ 2 → ‖z - x_t‖ ≤ ρ → ρ ≤ ‖z - y'‖ := by
      intro t z _ _ hzx
      have htri := norm_sub_le_norm_sub_add_norm_sub x_t z y'
      rw [← dist_eq_norm x_t y', hxt_y', norm_sub_rev x_t z] at htri
      dsimp only [r, ρ] at htri hzx ⊢
      linarith
    obtain ⟨α, hα_pos, δ, hδ_pos, hbar⟩ := exists_le_paraboloid_cap_barrier
      (a := a) (b := b) (c := c) (u := u) (y' := y') (x₀ := x_t) (t₁ := t₁)
      (r := r) (ρ := ρ) (κ := κ) (η := η / 2) (lam := lam) (Λ := Lam) (β := β) (γ := γ) (M := M)
      hr_pos hρ_pos hκ_pos (half_pos hη_pos) hlam
      (fun t ht z hz ξ ↦ (hcoeff t (hIcc_sub ht) z (hcb_y'_sub hz)).1 ξ)
      (fun t ht z hz ↦ (hcoeff t (hIcc_sub ht) z (hcb_y'_sub hz)).2.1)
      (fun t ht z hz ↦ (hcoeff t (hIcc_sub ht) z (hcb_y'_sub hz)).2.2.1)
      (fun t ht z hz ↦ (hcoeff t (hIcc_sub ht) z (hcb_y'_sub hz)).2.2.2.1)
      (fun t ht z hz ↦ (hcoeff t (hIcc_sub ht) z (hcb_y'_sub hz)).2.2.2.2)
      (hcont.mono (prod_mono (fun t ht ↦ ⟨(hIcc_sub ht).1.trans' ht_low_pos.le,
        (hIcc_sub ht).2.trans ht₁.2⟩) fun z hz ↦ hR₁_sub (hcb_y'_sub hz)))
      (fun t ht z hz ↦ hcd t (hIoc_sub ht) z (hR₁_sub (hcb_y'_sub (ball_subset_closedBall hz))))
      (fun t ht z hz ↦ hdiff t (hIoc_sub ht) z (hR₁_sub (hcb_y'_sub (ball_subset_closedBall hz))))
      (fun t ht z hz ↦ hsub t (hIoc_sub ht) z (hR₁_sub (hcb_y'_sub (ball_subset_closedBall hz))))
      hM_nn
      (fun t ht z hz ↦ hle t ⟨(hIcc_sub ht).1.trans' ht_low_pos.le,
        (hIcc_sub ht).2.trans ht₁.2⟩ z (hR₁_sub (hcb_y'_sub hz)))
      hlat_η
      hdist_min
    have hray_pos : ∀ s ∈ Ioo 0 ρ,
        δ * (α * r * Real.exp (-α * r ^ 2) * s) ≤ u t₁ x_t - u t₁ (x_t - s • e) := by
      intro s hs
      have hsr : s < r := by
        have hlt := hs.2
        dsimp only [r, ρ] at hlt ⊢
        linarith
      have hnorm_s : ‖(x_t - s • e) - y'‖ = r - s := by
        have h1 : (x_t - s • e) - y' = (r - s) • e := by
          dsimp only [y', x_t, r]; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
        rw [h1, norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
      have hpar_s : ‖(x_t - s • e) - y'‖ ^ 2 + κ * (t₁ - t₁) ≤ r ^ 2 := by
        rw [hnorm_s, sub_self, mul_zero, add_zero]
        exact pow_le_pow_left₀ (by linarith) (by linarith [hs.1]) 2
      have hx₀_s : ‖(x_t - s • e) - x_t‖ ≤ ρ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg hs.1.le]
        exact hs.2.le
      have hbar_s := hbar t₁ ⟨by linarith [div_nonneg (sq_nonneg r) hκ_pos.le], le_rfl⟩
        (x_t - s • e) hpar_s hx₀_s
      rw [sub_self, mul_zero, add_zero, hnorm_s] at hbar_s
      have hexp_s : α * r * Real.exp (-α * r ^ 2) * s ≤
          Real.exp (-α * (r - s) ^ 2) - Real.exp (-α * r ^ 2) := by
        have hexp_eq : Real.exp (-α * (r - s) ^ 2) =
            Real.exp (-α * r ^ 2) * Real.exp (α * (r ^ 2 - (r - s) ^ 2)) := by
          rw [← Real.exp_add]; ring_nf
        have h1 := Real.add_one_le_exp (α * (r ^ 2 - (r - s) ^ 2))
        have h2 : r * s ≤ r ^ 2 - (r - s) ^ 2 := by nlinarith [hs.1]
        have h3 : α * r * s ≤ α * (r ^ 2 - (r - s) ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 hα_pos.le
        rw [hexp_eq]
        nlinarith [Real.exp_pos (-α * r ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_left hexp_s hδ_pos.le]
    have hline : HasDerivAt (fun s : ℝ ↦ x_t - s • e) (-e) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const e
      exact ((hasDerivAt_const (0 : ℝ) x_t).fun_sub h1).congr_deriv (by simp)
    have hderiv : HasDerivAt (fun s : ℝ ↦ u t₁ (x_t - s • e))
        (fderiv ℝ (u t₁) x_t (-e)) 0 :=
      ((hcd t₁ ht₁ x_t hxt_U).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline (by simp)
    have hgrad0 : fderiv ℝ (u t₁) x_t (-e) = 0 := by
      rw [hxt_max.fderiv_eq_zero, _root_.zero_apply]
    rw [hgrad0] at hderiv
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv.hasDerivWithinAt (s := Ici 0))
    have hIci_diff : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext z; simp [lt_iff_le_and_ne, ne_comm]
    rw [hIci_diff] at hslope
    have hpos_slope : 0 < δ * (α * r * Real.exp (-α * r ^ 2)) := by positivity
    have hle_slope : 0 ≤ -(δ * (α * r * Real.exp (-α * r ^ 2))) := by
      refine le_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT hρ_pos] with s hs
      have h1 := hray_pos s hs
      rw [slope_def_field, zero_smul, sub_zero, sub_zero, div_le_iff₀ hs.1]
      linarith
    linarith
  exact hxt_ev.mono fun z hz ↦ hz.trans hxu

end BackwardParaboloid

/-! ### Section 2: Quartic bump barrier and backward propagation in time -/

section BackwardPropagation

/-- Pointwise evaluation of the elliptic operator on the quartic ball bump
`φ(x) = (r² - ‖x - x₀‖²)²`. -/
private lemma sum_mul_fderiv_fderiv_add_fderiv_quartic_bump
    (A : Matrix ι ι ℝ) (x₀ x v : EuclideanSpace ℝ ι) (r : ℝ) :
    let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ (r ^ 2 - ‖y - x₀‖ ^ 2) ^ 2
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ φ x v =
      8 * A.toQuadraticForm' (x - x₀) -
        4 * (r ^ 2 - ‖x - x₀‖ ^ 2) * (A.trace + ⟪x - x₀, v⟫) := by
  intro φ
  let q : EuclideanSpace ℝ ι → ℝ := fun y ↦ r ^ 2 - ‖y - x₀‖ ^ 2
  have hq_cd : ContDiffAt ℝ 2 q x :=
    contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hq_has : ∀ y, HasFDerivAt q ((-2 : ℝ) • innerSL ℝ (y - x₀)) y := fun y ↦ by
    have hsq := ((hasFDerivAt_id y).sub_const x₀).norm_sq
    have h0 := hsq.const_sub (r ^ 2)
    refine h0.congr_fderiv ?_
    ext w
    simp [smul_eq_mul]
  have hq_d1 : ∀ w, fderiv ℝ q x w = -2 * ⟪x - x₀, w⟫ := fun w ↦ by
    rw [(hq_has x).fderiv, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hq_d2 : ∀ w₁ w₂, fderiv ℝ (fderiv ℝ q) x w₁ w₂ = -2 * ⟪w₁, w₂⟫ := fun w₁ w₂ ↦ by
    have hfd : fderiv ℝ q = fun y ↦ (-2 : ℝ) • innerSL ℝ (y - x₀) :=
      funext fun y ↦ (hq_has y).fderiv
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (-2 : ℝ) • innerSL ℝ (y - x₀))
        ((-2 : ℝ) • innerSL ℝ) x := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ innerSL ℝ (y - x₀)) (innerSL ℝ) x := by
        simpa only [map_sub] using
          ((innerSL ℝ (E := EuclideanSpace ℝ ι)).hasFDerivAt (x := x)).sub_const (innerSL ℝ x₀)
      exact hlin.const_smul (-2 : ℝ)
    rw [hfd, h2.fderiv, smul_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hφ_cd : φ = (fun s : ℝ ↦ s ^ 2) ∘ q := rfl
  have hpow_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ 2) (q x) := contDiffAt_id.pow 2
  have hpow1 : deriv (fun s : ℝ ↦ s ^ 2) (q x) = 2 * q x := by
    simp [pow_one]
  have hpow2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) (q x) = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hder : deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s :=
      funext fun s ↦ by simp [pow_one]
    rw [hder]
    exact ((hasDerivAt_id (q x)).const_mul 2).congr_deriv (by simp) |>.deriv
  have hφ_d1 : fderiv ℝ φ x v = -4 * q x * ⟪x - x₀, v⟫ := by
    have hc := (hasDerivAt_pow 2 (q x)).comp_hasFDerivAt x (hq_has x)
    rw [show (fun s : ℝ ↦ s ^ 2) ∘ q = φ from rfl] at hc
    rw [hc.fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, innerSL_apply_apply,
      pow_one]
    ring
  have hφ_d2 (i j : ι) :
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        8 * (x - x₀) i * (x - x₀) j -
          4 * q x * (if i = j then 1 else 0) := by
    rw [hφ_cd, fderiv_fderiv_scalar_comp_apply hpow_cd hq_cd, hq_d1, hq_d1, hq_d2, hpow1, hpow2]
    have hi : ⟪x - x₀, EuclideanSpace.single i (1 : ℝ)⟫ = (x - x₀) i := by
      simp [EuclideanSpace.inner_single_right]
    have hj : ⟪x - x₀, EuclideanSpace.single j (1 : ℝ)⟫ = (x - x₀) j := by
      simp [EuclideanSpace.inner_single_right]
    have hij : ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι),
        EuclideanSpace.single j 1⟫ = if i = j then 1 else 0 := by
      simp [EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm]
    rw [hi, hj, hij]; ring
  simp_rw [hφ_d2]
  have hQ : ∑ i, ∑ j, A i j * (8 * (x - x₀) i * (x - x₀) j) =
      8 * A.toQuadraticForm' (x - x₀) := by
    simp only [toQuadraticForm'_apply, dotProduct, mulVec, WithLp.ofLp_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htr : ∑ i, ∑ j, A i j * (4 * q x * if i = j then 1 else 0) = 4 * q x * A.trace := by
    simp only [Matrix.trace, Matrix.diag, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsplit : ∑ i, ∑ j, A i j *
      (8 * (x - x₀) i * (x - x₀) j - 4 * q x * if i = j then 1 else 0) =
      (∑ i, ∑ j, A i j * (8 * (x - x₀) i * (x - x₀) j)) -
        (∑ i, ∑ j, A i j * (4 * q x * if i = j then 1 else 0)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hQ, htr, hφ_d1]
  dsimp only [q]; ring

/-- Pure scalar quadratic inequality showing the quartic bump `φ(x) = q^2` satisfies the
subsolution barrier inequality `-μ q^2 - (8 a(x-x₀) - 4 q (tr a + ⟪x-x₀, b⟫) + c q^2) ≤ 0`. -/
private lemma quartic_bump_barrier_scalar_ineq
    {r lam Λ β γ μ q : ℝ}
    (hquad_const : (4 * (|Λ| + r * |β|) + 8 * lam) ^ 2 ≤ 4 * (μ - |γ|) * (8 * lam * r ^ 2))
    (hμ_gt : 0 < μ - |γ|) :
    -(μ - |γ|) * q ^ 2 + (4 * (|Λ| + r * |β|) + 8 * lam) * q - 8 * lam * r ^ 2 ≤ 0 := by
  let B : ℝ := 4 * (|Λ| + r * |β|) + 8 * lam
  let C₀ : ℝ := 8 * lam * r ^ 2
  have hmul4 : 4 * (μ - |γ|) * (-(μ - |γ|) * q ^ 2 + B * q - C₀) ≤ 0 := by
    have hsq : 0 ≤ (2 * (μ - |γ|) * q - B) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

/-- On `[s₀, t_*] × closedBall x₀ r`, if `u ≤ M` everywhere, `u s₀ < M` on `closedBall x₀ r`,
and `M ≥ 0` (when `c ≤ 0`), then `u t_* x₀ < M` by comparison against the quartic bump barrier. -/
private lemma lt_max_top_center_of_lt_bottom_ball
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {s₀ t_star r lam Λ β γ M : ℝ}
    (hs : s₀ < t_star) (hr : 0 < r) (hlam : 0 < lam)
    (ha : ∀ t ∈ Ioo s₀ t_star, ∀ x ∈ ball x₀ r,
      ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ t ∈ Ioo s₀ t_star, ∀ x ∈ ball x₀ r, (a t x).trace ≤ Λ)
    (hb : ∀ t ∈ Ioo s₀ t_star, ∀ x ∈ ball x₀ r, ‖b t x‖ ≤ β)
    (hc : ∀ t ∈ Ioo s₀ t_star, ∀ x ∈ ball x₀ r, c t x ≤ 0)
    (hc_low : ∀ t ∈ Ioo s₀ t_star, ∀ x ∈ ball x₀ r, -γ ≤ c t x)
    (hcont : ContinuousOn (uncurry u) (Icc s₀ t_star ×ˢ closedBall x₀ r))
    (hcd : ∀ t ∈ Ioo s₀ t_star, ∀ x ∈ ball x₀ r, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ t ∈ Ioo s₀ t_star, ∀ x ∈ ball x₀ r, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ t ∈ Ioo s₀ t_star, ∀ x ∈ ball x₀ r,
      deriv (fun s ↦ u s x) t ≤
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hM_nn : 0 ≤ M)
    (hle : ∀ t ∈ Icc s₀ t_star, ∀ x ∈ closedBall x₀ r, u t x ≤ M)
    (hbot_lt : ∀ x ∈ closedBall x₀ r, u s₀ x < M) :
    u t_star x₀ < M := by
  let T' : ℝ := t_star - s₀
  have hT' : 0 < T' := sub_pos.mpr hs
  have hcont_bot : ContinuousOn (u s₀) (closedBall x₀ r) := by
    have hmap : MapsTo (fun x ↦ (s₀, x)) (closedBall x₀ r) (Icc s₀ t_star ×ˢ closedBall x₀ r) :=
      fun x hx ↦ ⟨⟨le_rfl, hs.le⟩, hx⟩
    exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  obtain ⟨x_max, hx_mem, hx_max⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
    ⟨x₀, mem_closedBall_self hr.le⟩ hcont_bot
  let η : ℝ := M - u s₀ x_max
  have hη : 0 < η := sub_pos.mpr (hbot_lt x_max hx_mem)
  let B : ℝ := 4 * (|Λ| + r * |β|) + 8 * lam
  let C₀ : ℝ := 8 * lam * r ^ 2
  have hC₀ : 0 < C₀ := by positivity
  let μ : ℝ := |γ| + B ^ 2 / (4 * C₀) + 1
  have hμ_gt : 0 < μ - |γ| := by
    have hnn : 0 ≤ B ^ 2 / (4 * C₀) := by positivity
    dsimp only [μ]; linarith
  have hquad_const : B ^ 2 ≤ 4 * (μ - |γ|) * C₀ := by
    have h1 : B ^ 2 / (4 * C₀) ≤ μ - |γ| := by dsimp only [μ]; linarith
    have h2 : B ^ 2 ≤ (μ - |γ|) * (4 * C₀) := (div_le_iff₀ (by positivity)).mp h1
    linarith
  let ε : ℝ := η / r ^ 4
  have hε : 0 < ε := div_pos hη (pow_pos hr 4)
  let φ : EuclideanSpace ℝ ι → ℝ := fun x ↦ (r ^ 2 - ‖x - x₀‖ ^ 2) ^ 2
  let v : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ x ↦
    u (s₀ + τ) x - M + ε * Real.exp (-μ * τ) * φ x
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).pow 2
  have hK_cpt : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  have hint_ball : ∀ ⦃x⦄, x ∈ interior (closedBall x₀ r) → x ∈ ball x₀ r := by
    intro x hx; rwa [interior_closedBall x₀ hr.ne'] at hx
  have hv_cont : ContinuousOn (uncurry v) (Icc 0 T' ×ˢ closedBall x₀ r) := by
    have hmap : MapsTo (fun p : ℝ × EuclideanSpace ℝ ι ↦ (s₀ + p.1, p.2))
        (Icc 0 T' ×ˢ closedBall x₀ r) (Icc s₀ t_star ×ˢ closedBall x₀ r) := by
      rintro ⟨τ, x⟩ ⟨⟨hτ0, hτT⟩, hx⟩
      exact ⟨⟨by linarith, by dsimp only [T'] at hτT; linarith⟩, hx⟩
    have hu_shift : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ u (s₀ + p.1) p.2)
        (Icc 0 T' ×ˢ closedBall x₀ r) :=
      hcont.comp (continuous_const.add continuous_fst |>.prodMk continuous_snd).continuousOn hmap
    have hbar_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦
        -M + ε * Real.exp (-μ * p.1) * φ p.2) := by
      have hφ_cont : Continuous φ := hφ_cd.continuous
      fun_prop
    refine ContinuousOn.congr (hu_shift.add hbar_cont.continuousOn) fun p _ ↦ ?_
    change u (s₀ + p.1) p.2 - M + ε * Real.exp (-μ * p.1) * φ p.2 =
      u (s₀ + p.1) p.2 + (-M + ε * Real.exp (-μ * p.1) * φ p.2)
    ring
  have hv_le : ∀ ⦃τ⦄, τ ∈ Icc 0 T' → ∀ ⦃x⦄, x ∈ closedBall x₀ r → v τ x ≤ 0 := by
    refine le_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_parabolicBoundary
      (a := fun τ x ↦ a (s₀ + τ) x) (b := fun τ x ↦ b (s₀ + τ) x)
      (c := fun τ x ↦ c (s₀ + τ) x) (u := v) (T := T') hK_cpt
      (fun τ hτ x hx ξ ↦
        (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)).trans
          (ha (s₀ + τ) ⟨by linarith [hτ.1], by dsimp only [T'] at hτ; linarith [hτ.2]⟩
            x (hint_ball hx) ξ))
      (fun τ hτ x hx ↦
        hc (s₀ + τ) ⟨by linarith [hτ.1], by dsimp only [T'] at hτ; linarith [hτ.2]⟩
          x (hint_ball hx))
      le_rfl hv_cont
      (fun τ hτ x hx ↦ by
        have hτ' : s₀ + τ ∈ Ioo s₀ t_star :=
          ⟨by linarith [hτ.1], by dsimp only [T'] at hτ; linarith [hτ.2]⟩
        have h1 : ContDiffAt ℝ 2 (u (s₀ + τ)) x := hcd (s₀ + τ) hτ' x (hint_ball hx)
        have h2 : ContDiffAt ℝ 2 (fun y ↦ -M + (ε * Real.exp (-μ * τ)) • φ y) x :=
          contDiffAt_const.add (hφ_cd.contDiffAt.const_smul (ε * Real.exp (-μ * τ)))
        exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
          simp only [v, smul_eq_mul]; ring))
      (fun τ hτ x hx ↦ by
        have hτ' : s₀ + τ ∈ Ioo s₀ t_star :=
          ⟨by linarith [hτ.1], by dsimp only [T'] at hτ; linarith [hτ.2]⟩
        have hu_d : DifferentiableAt ℝ (fun σ ↦ u (s₀ + σ) x) τ := by
          have hcomp : DifferentiableAt ℝ ((fun s ↦ u s x) ∘ fun σ ↦ s₀ + σ) τ :=
            (hdiff (s₀ + τ) hτ' x (hint_ball hx)).comp τ
              ((hasDerivAt_id τ).const_add s₀).differentiableAt
          exact hcomp
        have he_d : DifferentiableAt ℝ (fun σ ↦ -M + ε * Real.exp (-μ * σ) * φ x) τ := by
          fun_prop
        exact (hu_d.add he_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ ↦ by
          simp only [v, Pi.add_apply]; ring))
      (fun τ hτ x hx ↦ ?_)
      (fun x hx ↦ ?_)
      (fun τ hτ x hx ↦ ?_)
    · have hτ' : s₀ + τ ∈ Ioo s₀ t_star :=
        ⟨by linarith [hτ.1], by dsimp only [T'] at hτ; linarith [hτ.2]⟩
      have hx' : x ∈ ball x₀ r := hint_ball hx
      let e : ℝ := ε * Real.exp (-μ * τ)
      have he_pos : 0 < e := mul_pos hε (Real.exp_pos _)
      have hv_dt : HasDerivAt (fun σ ↦ v σ x)
          (deriv (fun s ↦ u s x) (s₀ + τ) - μ * e * φ x) τ := by
        have hu_s := (hdiff (s₀ + τ) hτ' x hx').hasDerivAt
        have hshift : HasDerivAt (fun σ ↦ s₀ + σ) 1 τ :=
          ((hasDerivAt_const τ s₀).add (hasDerivAt_id τ)).congr_deriv (by ring)
        have hu_τ : HasDerivAt (fun σ ↦ u (s₀ + σ) x) (deriv (fun s ↦ u s x) (s₀ + τ)) τ := by
          have hcomp := hu_s.comp τ hshift
          exact hcomp.congr_deriv (by ring)
        have hexp : HasDerivAt (fun σ ↦ ε * Real.exp (-μ * σ) * φ x) (-μ * e * φ x) τ := by
          have h1 := ((hasDerivAt_id τ).const_mul (-μ)).exp.const_mul ε |>.mul_const (φ x)
          exact h1.congr_deriv (by dsimp only [e, id_eq]; ring)
        exact ((hu_τ.sub_const M).add hexp).congr_deriv (by ring)
      have hv_eq_fun : v τ = fun y ↦ (u (s₀ + τ) + e • φ) y + -M := funext fun y ↦ by
        simp only [v, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hfd_eq : fderiv ℝ (v τ) = fderiv ℝ (u (s₀ + τ) + e • φ) := by
        ext y w
        rw [hv_eq_fun, fderiv_add_const]
      have hfd2_eq : fderiv ℝ (fderiv ℝ (v τ)) x =
          fderiv ℝ (fderiv ℝ (u (s₀ + τ) + e • φ)) x := by
        rw [hfd_eq]
      have hv_spatial :
          ∑ i, ∑ j, a (s₀ + τ) x i j * fderiv ℝ (fderiv ℝ (v τ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (v τ) x (b (s₀ + τ) x) =
          (∑ i, ∑ j, a (s₀ + τ) x i j * fderiv ℝ (fderiv ℝ (u (s₀ + τ))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (u (s₀ + τ)) x (b (s₀ + τ) x)) +
          e * (∑ i, ∑ j, a (s₀ + τ) x i j * fderiv ℝ (fderiv ℝ φ) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ φ x (b (s₀ + τ) x)) := by
        rw [hfd2_eq, hfd_eq]
        exact sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a (s₀ + τ) x)
          (hcd (s₀ + τ) hτ' x hx') hφ_cd.contDiffAt e (b (s₀ + τ) x)
      have hbump := sum_mul_fderiv_fderiv_add_fderiv_quartic_bump
        (a (s₀ + τ) x) x₀ x (b (s₀ + τ) x) r
      dsimp only at hbump
      set q : ℝ := r ^ 2 - ‖x - x₀‖ ^ 2
      have hq_nn : 0 ≤ q := by
        have hlt : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx'
        nlinarith [norm_nonneg (x - x₀)]
      have hxr : ‖x - x₀‖ ≤ r := by
        simpa [mem_ball, dist_eq_norm] using (hx' : x ∈ ball x₀ r) |>.le
      have hQ : lam * (r ^ 2 - q) ≤ (a (s₀ + τ) x).toQuadraticForm' (x - x₀) := by
        have hq_eq : ‖x - x₀‖ ^ 2 = r ^ 2 - q := by dsimp only [q]; ring
        rw [← hq_eq]
        exact ha (s₀ + τ) hτ' x hx' (x - x₀)
      have hinner : ⟪x - x₀, b (s₀ + τ) x⟫ ≤ r * |β| :=
        (real_inner_le_norm _ _).trans (mul_le_mul hxr ((hb (s₀ + τ) hτ' x hx').trans
          (le_abs_self β)) (norm_nonneg _) hr.le)
      have htr_le : (a (s₀ + τ) x).trace ≤ |Λ| :=
        (htr (s₀ + τ) hτ' x hx').trans (le_abs_self Λ)
      have hc_le : c (s₀ + τ) x ≤ 0 := hc (s₀ + τ) hτ' x hx'
      have hc_low' : -c (s₀ + τ) x ≤ |γ| := by
        have h1 := hc_low (s₀ + τ) hτ' x hx'
        linarith [le_abs_self γ]
      have hcφ : -(c (s₀ + τ) x * φ x) ≤ |γ| * q ^ 2 := by
        change -(c (s₀ + τ) x * q ^ 2) ≤ |γ| * q ^ 2
        calc -(c (s₀ + τ) x * q ^ 2) = (-c (s₀ + τ) x) * q ^ 2 := by ring
          _ ≤ |γ| * q ^ 2 := mul_le_mul_of_nonneg_right hc_low' (sq_nonneg q)
      have hquad := quartic_bump_barrier_scalar_ineq (q := q) hquad_const hμ_gt
      have hbump_ineq : -μ * φ x -
          (∑ i, ∑ j, a (s₀ + τ) x i j * fderiv ℝ (fderiv ℝ φ) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ φ x (b (s₀ + τ) x) + c (s₀ + τ) x * φ x) ≤ 0 := by
        rw [hbump]
        have h_tr_in : (a (s₀ + τ) x).trace + ⟪x - x₀, b (s₀ + τ) x⟫ ≤ |Λ| + r * |β| := by linarith
        have h4q : 4 * q * ((a (s₀ + τ) x).trace + ⟪x - x₀, b (s₀ + τ) x⟫) ≤
            4 * q * (|Λ| + r * |β|) := mul_le_mul_of_nonneg_left h_tr_in (by linarith)
        have hφ_eq : φ x = q ^ 2 := rfl
        rw [hφ_eq] at hcφ ⊢
        linarith
      have hu_ineq := hsub (s₀ + τ) hτ' x hx'
      have hcM : c (s₀ + τ) x * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_le hM_nn
      rw [hv_dt.deriv, hv_spatial]
      have hv_eq : v τ x = u (s₀ + τ) x - M + e * φ x := rfl
      have hmul_e : e * (-μ * φ x -
          (∑ i, ∑ j, a (s₀ + τ) x i j * fderiv ℝ (fderiv ℝ φ) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ φ x (b (s₀ + τ) x) + c (s₀ + τ) x * φ x)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos he_pos.le hbump_ineq
      linarith
    · have hle_bot : u s₀ x - M ≤ -η := by
        have h1 : u s₀ x ≤ u s₀ x_max := hx_max hx
        dsimp only [η]
        linarith
      have hq_nn : 0 ≤ r ^ 2 - ‖x - x₀‖ ^ 2 := by
        have hnorm : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
        nlinarith [norm_nonneg (x - x₀)]
      have hq_le : r ^ 2 - ‖x - x₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg ‖x - x₀‖]
      have hφ_le : φ x ≤ r ^ 4 := by
        dsimp only [φ]
        calc (r ^ 2 - ‖x - x₀‖ ^ 2) ^ 2 ≤ (r ^ 2) ^ 2 := pow_le_pow_left₀ hq_nn hq_le 2
          _ = r ^ 4 := by ring
      have hε_le : ε * φ x ≤ η := by
        dsimp only [ε]
        calc (η / r ^ 4) * φ x ≤ (η / r ^ 4) * r ^ 4 :=
              mul_le_mul_of_nonneg_left hφ_le (div_nonneg hη.le (pow_nonneg hr.le 4))
          _ = η := div_mul_cancel₀ η (pow_pos hr 4).ne'
      simp only [v, add_zero, mul_zero, Real.exp_zero, mul_one]
      linarith
    · have hsph : x ∈ sphere x₀ r := frontier_closedBall_subset_sphere hx
      have hnorm : ‖x - x₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hsph
      have hφ0 : φ x = 0 := by dsimp only [φ]; rw [hnorm, sub_self, sq]; norm_num
      have ht_mem : s₀ + τ ∈ Icc s₀ t_star :=
        ⟨by linarith [hτ.1], by dsimp only [T'] at hτ; linarith [hτ.2]⟩
      have hu_le : u (s₀ + τ) x ≤ M :=
        hle (s₀ + τ) ht_mem x (isClosed_closedBall.frontier_subset hx)
      simp only [v, hφ0, mul_zero, add_zero]
      linarith
  have htop := hv_le ⟨hT'.le, le_rfl⟩ (mem_closedBall_self hr.le)
  have hφ_x₀ : φ x₀ = r ^ 4 := by dsimp only [φ]; simp; ring
  have hpos_term : 0 < ε * Real.exp (-μ * T') * φ x₀ := by
    rw [hφ_x₀]
    positivity
  have hst : s₀ + T' = t_star := by dsimp only [T']; ring
  simp only [v, hst] at htop
  linarith

/-- **Parabolic strong maximum principle (with `c ≤ 0` and `0 ≤ M`).** If `u` is continuous on
`[0, T] × U`, `C²` in space and differentiable in time on `(0, T] × U`, satisfies
`∂ₜ u ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ u + bⁱ ∂ᵢ u + c u` on `(0, T] × U` with locally uniformly elliptic `a`,
locally bounded `tr a`, `‖b‖`, and `-γ ≤ c ≤ 0`, and attains a nonnegative maximum `M ≥ 0` over
`[0, T] × U` at `(t₀, x₀) ∈ (0, T] × U`, then `u ≡ M` on `[0, t₀] × U`. -/
theorem parabolic_strong_maximum_principle
    {U : Set (EuclideanSpace ℝ ι)} {T M t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hT : 0 < T)
    (ht₀ : t₀ ∈ Ioc 0 T) (hx₀ : x₀ ∈ U)
    (hloc : ∀ (K : Set (EuclideanSpace ℝ ι)) (a₀ b₀ : ℝ),
      IsCompact K → K ⊆ U → 0 < a₀ → a₀ ≤ b₀ → b₀ ≤ T →
      ∃ lam Lam β γ, 0 < lam ∧ ∀ t ∈ Icc a₀ b₀, ∀ x ∈ K,
        (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ) ∧
          (a t x).trace ≤ Lam ∧ ‖b t x‖ ≤ β ∧ c t x ≤ 0 ∧ -γ ≤ c t x)
    (hcont : ContinuousOn (uncurry u) (Icc 0 T ×ˢ U))
    (hcd : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      deriv (fun s ↦ u s x) t ≤
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hM_nn : 0 ≤ M)
    (hle : ∀ t ∈ Icc 0 T, ∀ x ∈ U, u t x ≤ M)
    (heq : u t₀ x₀ = M) :
    ∀ t ∈ Icc 0 t₀, ∀ x ∈ U, u t x = M := by
  have hslice_eq : ∀ t ∈ Ioc 0 T, ∀ z ∈ U, u t z = M → ∀ y ∈ U, u t y = M := by
    intro t ht z hz heqz y hy
    exact parabolic_slice_const_of_isMaxOn hU hUconn ht hz hloc hcont hcd hdiff hsub
      hM_nn hle heqz hy
  by_contra! hnot
  obtain ⟨s, hs, y, hy, hne⟩ := hnot
  have hlt_sy : u s y < M := lt_of_le_of_ne (hle s ⟨hs.1, hs.2.trans ht₀.2⟩ y hy) hne
  have hs_lt : s < t₀ := by
    refine lt_of_le_of_ne hs.2 fun heqs ↦ ?_
    subst heqs
    exact hlt_sy.ne (hslice_eq s ht₀ x₀ hx₀ heq y hy)
  have hcont_y : ContinuousOn (fun t ↦ u t y) (Icc 0 T) :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, hy⟩
  have hex_pos : ∃ s₁ ∈ Ioo 0 t₀, u s₁ y < M := by
    by_cases hs0 : 0 < s
    · exact ⟨s, ⟨hs0, hs_lt⟩, hlt_sy⟩
    · have hse : s = 0 := le_antisymm (not_lt.mp hs0) hs.1
      rw [hse] at hlt_sy
      have hlim : Tendsto (fun t ↦ u t y) (𝓝[Icc 0 T] 0) (𝓝 (u 0 y)) :=
        hcont_y 0 ⟨le_rfl, hT.le⟩
      have hev : ∀ᶠ t in 𝓝[Icc 0 T] 0, u t y < M := hlim.eventually (Iio_mem_nhds hlt_sy)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hev
      let s₁ : ℝ := min (t₀ / 2) (δ / 2)
      have hs₁_pos : 0 < s₁ := lt_min (half_pos ht₀.1) (half_pos hδ)
      have hs₁_lt_t₀ : s₁ < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀.1)
      have hs₁_dist : dist s₁ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      refine ⟨s₁, ⟨hs₁_pos, hs₁_lt_t₀⟩, hδ_lt hs₁_dist ⟨hs₁_pos.le, hs₁_lt_t₀.le.trans ht₀.2⟩⟩
  obtain ⟨s₁, hs₁, hlt_s₁y⟩ := hex_pos
  have hs₁_ioc : s₁ ∈ Ioc 0 T := ⟨hs₁.1, hs₁.2.le.trans ht₀.2⟩
  have hbot_lt_U : ∀ z ∈ U, u s₁ z < M := by
    intro z hz
    refine lt_of_le_of_ne (hle s₁ ⟨hs₁.1.le, hs₁.2.le.trans ht₀.2⟩ z hz) fun heqz ↦ ?_
    exact hlt_s₁y.ne (hslice_eq s₁ hs₁_ioc z hz heqz y hy)
  let E : Set ℝ := {t ∈ Icc s₁ t₀ | u t x₀ = M}
  have ht₀_E : t₀ ∈ E := ⟨⟨hs₁.2.le, le_rfl⟩, heq⟩
  have hE_ne : E.Nonempty := ⟨t₀, ht₀_E⟩
  have hE_bdd : BddBelow E := ⟨s₁, fun _ ht ↦ ht.1.1⟩
  have hcont_x₀ : ContinuousOn (fun t ↦ u t x₀) (Icc s₁ t₀) :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨⟨hs₁.1.le.trans ht.1, ht.2.trans ht₀.2⟩, hx₀⟩
  have hE_closed : IsClosed E := by
    change IsClosed (Icc s₁ t₀ ∩ (fun t ↦ u t x₀) ⁻¹' {M})
    exact hcont_x₀.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t_star : ℝ := sInf E
  have ht_star_mem : t_star ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  have hs₁_lt_star : s₁ < t_star := by
    refine lt_of_le_of_ne ht_star_mem.1.1 fun heqs ↦ ?_
    have h1 : u s₁ x₀ = M := heqs ▸ ht_star_mem.2
    exact (hbot_lt_U x₀ hx₀).ne h1
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hr_sub : closedBall x₀ r ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hR_sub
  obtain ⟨lam, Lam, β, γ, hlam, hcoeff⟩ :=
    hloc (closedBall x₀ r) s₁ t_star (isCompact_closedBall x₀ r) hr_sub
      hs₁.1 hs₁_lt_star.le (ht_star_mem.1.2.trans ht₀.2)
  have hIoo_sub : ∀ t ∈ Ioo s₁ t_star, t ∈ Ioc 0 T := fun t ht ↦
    ⟨hs₁.1.trans ht.1, ht.2.le.trans (ht_star_mem.1.2.trans ht₀.2)⟩
  have hIcc_sub : ∀ t ∈ Icc s₁ t_star, t ∈ Icc 0 T := fun t ht ↦
    ⟨hs₁.1.le.trans ht.1, ht.2.trans (ht_star_mem.1.2.trans ht₀.2)⟩
  have hlt_top := lt_max_top_center_of_lt_bottom_ball
    (a := a) (b := b) (c := c) (u := u) (x₀ := x₀) (s₀ := s₁) (t_star := t_star)
    (r := r) (lam := lam) (Λ := Lam) (β := β) (γ := γ) (M := M)
    hs₁_lt_star hr hlam
    (fun t ht x hx ξ ↦ (hcoeff t (Ioo_subset_Icc_self ht) x (ball_subset_closedBall hx)).1 ξ)
    (fun t ht x hx ↦ (hcoeff t (Ioo_subset_Icc_self ht) x (ball_subset_closedBall hx)).2.1)
    (fun t ht x hx ↦ (hcoeff t (Ioo_subset_Icc_self ht) x (ball_subset_closedBall hx)).2.2.1)
    (fun t ht x hx ↦ (hcoeff t (Ioo_subset_Icc_self ht) x (ball_subset_closedBall hx)).2.2.2.1)
    (fun t ht x hx ↦ (hcoeff t (Ioo_subset_Icc_self ht) x (ball_subset_closedBall hx)).2.2.2.2)
    (hcont.mono (prod_mono hIcc_sub hr_sub))
    (fun t ht x hx ↦ hcd t (hIoo_sub t ht) x (hr_sub (ball_subset_closedBall hx)))
    (fun t ht x hx ↦ hdiff t (hIoo_sub t ht) x (hr_sub (ball_subset_closedBall hx)))
    (fun t ht x hx ↦ hsub t (hIoo_sub t ht) x (hr_sub (ball_subset_closedBall hx)))
    hM_nn
    (fun t ht x hx ↦ hle t (hIcc_sub t ht) x (hr_sub hx))
    (fun x hx ↦ hbot_lt_U x (hr_sub hx))
  exact hlt_top.ne ht_star_mem.2

/-- **Parabolic strong maximum principle without a zeroth-order term.** When `c = 0`, no sign
condition on the maximum `M` is required. -/
theorem parabolic_strong_maximum_principle_zero_order_zero
    {U : Set (EuclideanSpace ℝ ι)} {T M t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hT : 0 < T)
    (ht₀ : t₀ ∈ Ioc 0 T) (hx₀ : x₀ ∈ U)
    (hloc : ∀ (K : Set (EuclideanSpace ℝ ι)) (a₀ b₀ : ℝ),
      IsCompact K → K ⊆ U → 0 < a₀ → a₀ ≤ b₀ → b₀ ≤ T →
      ∃ lam Lam β, 0 < lam ∧ ∀ t ∈ Icc a₀ b₀, ∀ x ∈ K,
        (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ) ∧
          (a t x).trace ≤ Lam ∧ ‖b t x‖ ≤ β)
    (hcont : ContinuousOn (uncurry u) (Icc 0 T ×ˢ U))
    (hcd : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      deriv (fun s ↦ u s x) t ≤
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x))
    (hle : ∀ t ∈ Icc 0 T, ∀ x ∈ U, u t x ≤ M)
    (heq : u t₀ x₀ = M) :
    ∀ t ∈ Icc 0 t₀, ∀ x ∈ U, u t x = M := by
  let v : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ u t x - M
  have hv_cont : ContinuousOn (uncurry v) (Icc 0 T ×ˢ U) :=
    hcont.sub continuousOn_const
  have hv_eq : ∀ t ∈ Icc 0 t₀, ∀ x ∈ U, v t x = 0 :=
    parabolic_strong_maximum_principle
      (a := a) (b := b) (c := fun _ _ ↦ (0 : ℝ)) (u := v)
      hU hUconn hT ht₀ hx₀
      (fun K a₀ b₀ hK hKU ha₀ hab hbT ↦ by
        obtain ⟨lam, Lam, β, hlam, hc⟩ := hloc K a₀ b₀ hK hKU ha₀ hab hbT
        exact ⟨lam, Lam, β, (0 : ℝ), hlam, fun t ht x hx ↦
          ⟨(hc t ht x hx).1, (hc t ht x hx).2.1, (hc t ht x hx).2.2,
            le_rfl, by norm_num⟩⟩)
      hv_cont
      (fun t ht x hx ↦ (hcd t ht x hx).sub contDiffAt_const)
      (fun t ht x hx ↦ (hdiff t ht x hx).sub_const M)
      (fun t ht x hx ↦ by
        have hvt : v t = fun y ↦ u t y - M := rfl
        have hfd : fderiv ℝ (v t) = fderiv ℝ (u t) := by
          ext y w; rw [hvt, fderiv_sub_const]
        have hfd2 : fderiv ℝ (fderiv ℝ (v t)) x = fderiv ℝ (fderiv ℝ (u t)) x := by
          rw [hfd]
        have hdt : deriv (fun s ↦ v s x) t = deriv (fun s ↦ u s x) t := by
          exact ((hdiff t ht x hx).hasDerivAt.sub_const M).deriv
        rw [hdt, hfd2, hfd, zero_mul, add_zero]
        exact hsub t ht x hx)
      le_rfl
      (fun t ht x hx ↦ sub_nonpos.mpr (hle t ht x hx))
      (sub_eq_zero.mpr heq)
  intro t ht x hx
  exact sub_eq_zero.mp (hv_eq t ht x hx)

/-- **Parabolic strong minimum principle (with `c ≤ 0` and `m ≤ 0`).** If `u` is a supersolution
`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ u + bⁱ ∂ᵢ u + c u ≤ ∂ₜ u` on `(0, T] × U` with `c ≤ 0` and attains a nonpositive
minimum `m ≤ 0` over `[0, T] × U` at `(t₀, x₀) ∈ (0, T] × U`, then `u ≡ m` on `[0, t₀] × U`. -/
theorem parabolic_strong_minimum_principle
    {U : Set (EuclideanSpace ℝ ι)} {T m t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hT : 0 < T)
    (ht₀ : t₀ ∈ Ioc 0 T) (hx₀ : x₀ ∈ U)
    (hloc : ∀ (K : Set (EuclideanSpace ℝ ι)) (a₀ b₀ : ℝ),
      IsCompact K → K ⊆ U → 0 < a₀ → a₀ ≤ b₀ → b₀ ≤ T →
      ∃ lam Lam β γ, 0 < lam ∧ ∀ t ∈ Icc a₀ b₀, ∀ x ∈ K,
        (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ) ∧
          (a t x).trace ≤ Lam ∧ ‖b t x‖ ≤ β ∧ c t x ≤ 0 ∧ -γ ≤ c t x)
    (hcont : ContinuousOn (uncurry u) (Icc 0 T ×ˢ U))
    (hcd : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsuper : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x ≤
        deriv (fun s ↦ u s x) t)
    (hm_np : m ≤ 0)
    (hge : ∀ t ∈ Icc 0 T, ∀ x ∈ U, m ≤ u t x)
    (heq : u t₀ x₀ = m) :
    ∀ t ∈ Icc 0 t₀, ∀ x ∈ U, u t x = m := by
  have hneg := parabolic_strong_maximum_principle
    (u := -u) (M := -m) hU hUconn hT ht₀ hx₀ hloc
    (hcont.neg.congr fun _ _ ↦ by simp [uncurry_def])
    (fun t ht x hx ↦ (hcd t ht x hx).neg)
    (fun t ht x hx ↦ (hdiff t ht x hx).neg)
    (fun t ht x hx ↦ by
      simp only [Pi.neg_apply, deriv.fun_neg]
      rw [sum_mul_fderiv_fderiv_add_fderiv_neg]
      linarith [hsuper t ht x hx])
    (neg_nonneg.mpr hm_np)
    (fun t ht x hx ↦ by simp only [Pi.neg_apply]; linarith [hge t ht x hx])
    (by simp only [Pi.neg_apply, heq])
  intro t ht x hx
  have := hneg t ht x hx
  simp only [Pi.neg_apply] at this
  linarith

/-- **Parabolic strong minimum principle without a zeroth-order term.** When `c = 0`, no sign
condition on the minimum `m` is required. -/
theorem parabolic_strong_minimum_principle_zero_order_zero
    {U : Set (EuclideanSpace ℝ ι)} {T m t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hT : 0 < T)
    (ht₀ : t₀ ∈ Ioc 0 T) (hx₀ : x₀ ∈ U)
    (hloc : ∀ (K : Set (EuclideanSpace ℝ ι)) (a₀ b₀ : ℝ),
      IsCompact K → K ⊆ U → 0 < a₀ → a₀ ≤ b₀ → b₀ ≤ T →
      ∃ lam Lam β, 0 < lam ∧ ∀ t ∈ Icc a₀ b₀, ∀ x ∈ K,
        (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a t x).toQuadraticForm' ξ) ∧
          (a t x).trace ≤ Lam ∧ ‖b t x‖ ≤ β)
    (hcont : ContinuousOn (uncurry u) (Icc 0 T ×ˢ U))
    (hcd : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsuper : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) ≤
        deriv (fun s ↦ u s x) t)
    (hge : ∀ t ∈ Icc 0 T, ∀ x ∈ U, m ≤ u t x)
    (heq : u t₀ x₀ = m) :
    ∀ t ∈ Icc 0 t₀, ∀ x ∈ U, u t x = m := by
  have hneg := parabolic_strong_maximum_principle_zero_order_zero
    (u := -u) (M := -m) hU hUconn hT ht₀ hx₀ hloc
    (hcont.neg.congr fun _ _ ↦ by simp [uncurry_def])
    (fun t ht x hx ↦ (hcd t ht x hx).neg)
    (fun t ht x hx ↦ (hdiff t ht x hx).neg)
    (fun t ht x hx ↦ by
      simp only [Pi.neg_apply, deriv.fun_neg]
      rw [sum_mul_fderiv_fderiv_add_fderiv_neg]
      linarith [hsuper t ht x hx])
    (fun t ht x hx ↦ by simp only [Pi.neg_apply]; linarith [hge t ht x hx])
    (by simp only [Pi.neg_apply, heq])
  intro t ht x hx
  have := hneg t ht x hx
  simp only [Pi.neg_apply] at this
  linarith

end BackwardPropagation

/-! ### Section 3: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness for `PDE.parabolic_strong_maximum_principle`.** The `C^{2,1}`
subsolution `u(t, x) = 1 - (max (t - 1) 0)^3` on `[0, 2] × ball 0 1` attains its maximum `1` at
`(1, 0)`, forcing `u ≡ 1` on `[0, 1] × ball 0 1` while `u(2, 0) = 0 < 1`, illustrating backward
propagation in time only. -/
theorem piecewise_cubic_strong_max_witness :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ 1 - (max (t - 1) 0) ^ 3
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, u t x = 1) ∧ u 2 0 = 0 := by
  intro U u
  have hU_open : IsOpen U := isOpen_ball
  have hU_conn : IsPreconnected U := (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected
  have hu_deriv : ∀ t x,
      HasDerivAt (fun s ↦ u s x) (-3 * (max (t - 1) 0) ^ 2) t := by
    intro t x
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hmax : max (t - 1) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, sq, mul_zero, mul_zero]
      change HasDerivAt (fun s ↦ u s x) 0 t
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have hs' : s < 1 := mem_Iio.mp hs
      dsimp only [u]; rw [max_eq_right (by linarith [hs', hlt])]; norm_num
    · have hleft : HasDerivWithinAt (fun s ↦ u s x) 0 (Iic (1 : ℝ)) 1 := by
        have hc : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Iic (1 : ℝ)) 1 :=
          hasDerivWithinAt_const (x := (1 : ℝ)) (c := (1 : ℝ)) (s := Iic (1 : ℝ))
        refine hc.congr (fun s hs ↦ ?_) (by dsimp only [u]; norm_num)
        dsimp only [u]; rw [max_eq_right (by linarith [mem_Iic.mp hs])]; norm_num
      have hright : HasDerivWithinAt (fun s ↦ u s x) 0 (Ici (1 : ℝ)) 1 := by
        have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - (s - 1) ^ 3) 0 1 := by
          have h1 := ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).pow 3
          have h2 := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub h1
          exact h2.congr_deriv (by norm_num)
        refine hpoly.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by dsimp only [u]; norm_num)
        dsimp only [u]; rw [max_eq_left (by linarith [mem_Ici.mp hs])]
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa using hunion
    · have hmax : max (t - 1) 0 = t - 1 := max_eq_left (by linarith)
      rw [hmax]
      have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - (s - 1) ^ 3) (-3 * (t - 1) ^ 2) t := by
        have h1 := ((hasDerivAt_id t).sub_const (1 : ℝ)).pow 3
        have h2 := (hasDerivAt_const t (1 : ℝ)).sub h1
        refine h2.congr_deriv ?_
        dsimp only [id_eq]; ring
      refine hpoly.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      dsimp only [u]; rw [max_eq_left (by linarith [mem_Ioi.mp hs])]
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, u t x = 1 := by
    refine parabolic_strong_maximum_principle
      (a := fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (b := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (c := fun _ _ ↦ (0 : ℝ))
      (u := u) (T := 2) (M := 1) (t₀ := 1) (x₀ := 0)
      hU_open hU_conn (by norm_num) ⟨zero_lt_one, by norm_num⟩ (mem_ball_self zero_lt_one)
      (fun _ _ _ _ _ _ _ _ ↦ ⟨1, 1, 0, (0 : ℝ), zero_lt_one, fun _ _ _ _ ↦
        ⟨fun ξ ↦ by
          have hnorm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hnorm]
          simp [toQuadraticForm'_apply, dotProduct, mulVec, sq],
         by simp, by simp, le_rfl, by norm_num⟩⟩)
      ?_ ?_ ?_ ?_ zero_le_one ?_ ?_
    · refine Continuous.continuousOn ?_
      change Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - (max (p.1 - 1) 0) ^ 3
      fun_prop
    · intro t _ x _; exact contDiffAt_const
    · intro t _ x _; exact (hu_deriv t x).differentiableAt
    · intro t _ x _
      rw [(hu_deriv t x).deriv]
      have hconst_u : u t = Function.const (EuclideanSpace ℝ (Fin 1)) (1 - (max (t - 1) 0) ^ 3) :=
        rfl
      have hfd : fderiv ℝ (u t) x = 0 := by
        rw [hconst_u, fderiv_const]
        rfl
      have hfd2 : fderiv ℝ (fderiv ℝ (u t)) x = 0 := by
        have hfun : fderiv ℝ (u t) = Function.const (EuclideanSpace ℝ (Fin 1))
            (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
          ext y v; rw [hconst_u, fderiv_const]; rfl
        rw [hfun, fderiv_const]; rfl
      rw [hfd2, hfd]
      simp only [_root_.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      nlinarith [sq_nonneg (max (t - 1) 0)]
    · intro t _ x _; dsimp only [u]
      have : 0 ≤ max (t - 1) 0 ^ 3 := pow_nonneg (le_max_right _ _) 3
      linarith
    · dsimp only [u]; norm_num
  refine ⟨hconst, ?_⟩
  dsimp only [u]; norm_num

/-- **Sharpness witness for the sign condition `c ≤ 0`.** On `[0, 1] × (0, π)`, the positive
solution `u(t, x) = exp t * sin(x 0)` of `∂ₜ u = Δ u + 2 u` (`c = 2 > 0`) attains its global
maximum `exp 1` at `(1, π / 2)` without being constant on `[0, 1] × (0, π)`. -/
theorem sin_exp_antidamping_strong_max_counterexample :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < Real.pi}
    let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ Real.exp t * Real.sin (x 0)
    (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ U,
      deriv (fun s ↦ u s x) t =
        ∑ i, ∑ j, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
          fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          2 * u t x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, u t x ≤ Real.exp 1) ∧
      u 1 (WithLp.toLp 2 ![Real.pi / 2]) = Real.exp 1 ∧
      u 0 (WithLp.toLp 2 ![Real.pi / 2]) < Real.exp 1 := by
  intro U u
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin 1), L y = y 0 := fun _ ↦ rfl
  have hfd1 : ∀ t y, HasFDerivAt (u t) ((Real.exp t * Real.cos (y 0)) • L) y := by
    intro t y
    have hs : HasDerivAt (fun r : ℝ ↦ Real.exp t * Real.sin r)
        (Real.exp t * Real.cos (L y)) (L y) :=
      (Real.hasDerivAt_sin (L y)).const_mul (Real.exp t)
    have hcomp := hs.comp_hasFDerivAt y L.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v; simp [smul_eq_mul, hL_apply]
  have hfd2 : ∀ t x,
      HasFDerivAt (fderiv ℝ (u t))
        (((-Real.exp t * Real.sin (x 0)) • L).smulRight L) x := by
    intro t x
    have hfun : fderiv ℝ (u t) = fun y ↦ (Real.exp t * Real.cos (y 0)) • L :=
      funext fun y ↦ (hfd1 t y).fderiv
    rw [hfun]
    have hsc : HasDerivAt (fun r : ℝ ↦ Real.exp t * Real.cos r)
        (-Real.exp t * Real.sin (L x)) (L x) := by
      have h1 := (Real.hasDerivAt_cos (L x)).const_mul (Real.exp t)
      exact h1.congr_deriv (by ring)
    have hsc_x : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp t * Real.cos (y 0))
        ((-Real.exp t * Real.sin (x 0)) • L) x := by
      change HasFDerivAt ((fun r ↦ Real.exp t * Real.cos r) ∘ L)
        ((-Real.exp t * Real.sin (x 0)) • L) x
      exact (hsc.comp_hasFDerivAt x L.hasFDerivAt).congr_fderiv (by
        ext v; simp [smul_eq_mul, hL_apply])
    exact hsc_x.smul_const L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _ x _
    have hdt : HasDerivAt (fun s ↦ u s x) (Real.exp t * Real.sin (x 0)) t :=
      (Real.hasDerivAt_exp t).mul_const _
    rw [hdt.deriv, (hfd2 t x).fderiv]
    simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      hL_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one]
    dsimp only [u]; ring
  · intro t ht x hx
    dsimp only [u]
    have hexp : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
    have hsin_nn : 0 ≤ Real.sin (x 0) :=
      Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2.le⟩
    have hsin_le : Real.sin (x 0) ≤ 1 := Real.sin_le_one (x 0)
    calc Real.exp t * Real.sin (x 0) ≤ Real.exp 1 * 1 :=
          mul_le_mul hexp hsin_le hsin_nn (Real.exp_pos 1).le
      _ = Real.exp 1 := mul_one _
  · dsimp only [u]
    change Real.exp 1 * Real.sin (Real.pi / 2) = Real.exp 1
    rw [Real.sin_pi_div_two, mul_one]
  · dsimp only [u]
    change Real.exp 0 * Real.sin (Real.pi / 2) < Real.exp 1
    rw [Real.exp_zero, Real.sin_pi_div_two, mul_one]
    exact Real.one_lt_exp_iff.mpr zero_lt_one

end Witnesses

end PDE

end

