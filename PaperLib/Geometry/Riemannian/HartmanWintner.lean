/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.RectGreen

import PaperLib.Geometry.Riemannian.FlowCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Hartman–Wintner Pfaffian Exactness and Level-Curve Angle Derivative on `ℝ²`

This module establishes the global Hartman–Wintner Pfaffian exactness and level-curve
angle-derivative theorem on `ℝ²` under standard Lean axioms.

Given continuous functions `p, q, θ, g : ℝ × ℝ → ℝ` with `(p z, q z) ≠ (0, 0)` everywhere and
rectangular integral Pfaffian curl relations
`rectCirc (fun z ↦ p z * cos (θ z)) (fun z ↦ q z * cos (θ z)) a b c d = -∬ g sin θ` and
`rectCirc (fun z ↦ p z * sin (θ z)) (fun z ↦ q z * sin (θ z)) a b c d = ∬ g cos θ`,
there exists a global `C¹` potential `s : ℝ × ℝ → ℝ` with `ds = p dx + q dy` such that along
any level curve `γ` of `s` with `γ'(r₀) = (-l q (γ r₀), l p (γ r₀))`, the composite `θ ∘ γ`
is differentiable at `r₀` with derivative `-l g (γ r₀)`.

## Main results

* `PaperLib.Geometry.Riemannian.exists_contDiff_one_potential_and_angle_deriv`: global `C¹`
  potential construction and level-curve angle-derivative theorem for continuous Pfaffian systems
  on `ℝ²`.

## References

* P. Hartman and A. Wintner, *On the Fundamental Equations of Differential Geometry*,
  Amer. J. Math. **72** (1950), 757–774, DOI: `10.2307/2372293`.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, Boston, 1992,
  DOI: `10.1007/978-1-4757-2201-7`.
* I. Chavel, *Riemannian Geometry*, 2nd ed., Cambridge University Press, 2006,
  DOI: `10.1017/cbo9780511616822`.
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Topology

noncomputable section

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Linear equivalence helper and local Hartman–Wintner lemma -/

private lemma uIcc_subset_Ioo' {a b c d : ℝ} (ha : a ∈ Ioo c d) (hb : b ∈ Ioo c d) :
    uIcc a b ⊆ Ioo c d := fun _ hx ↦
  ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hx.1, lt_of_le_of_lt hx.2 (max_lt ha.2 hb.2)⟩

/-- Upper-triangular continuous linear equivalence `(dx, dy) ↦ (α dx + β dy, dy)` on `ℝ × ℝ`. -/
private def triEquiv (α β : ℝ) (hα : α ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun v ↦ (α * v.1 + β * v.2, v.2)
      map_add' := fun u v ↦ by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c v ↦ by
        ext
        · dsimp; ring
        · rfl
      invFun := fun v ↦ (α⁻¹ * (v.1 - β * v.2), v.2)
      left_inv := fun v ↦ by
        ext
        · dsimp; field_simp [hα]; ring
        · rfl
      right_inv := fun v ↦ by
        ext
        · dsimp; field_simp [hα]; ring
        · rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma triEquiv_symm_apply (α β : ℝ) (hα : α ≠ 0) (v : ℝ × ℝ) :
    (triEquiv α β hα).symm v = (α⁻¹ * (v.1 - β * v.2), v.2) := rfl

/-- ODE flow, conservation of `J² + K²`, and vertical angle derivative `∂₂(θ_uy(φ, y)) = -G(φ, y)`
in local `(u, y)` coordinates. -/
private lemma hartman_wintner_flow_step
    {W_uy : Set (ℝ × ℝ)} {y₀ δ_uy : ℝ}
    {aT bT θ_uy G V : ℝ × ℝ → ℝ}
    (hδ_uy : 0 < δ_uy)
    (hK_sub : Icc (-δ_uy) δ_uy ×ˢ Icc (y₀ - δ_uy) (y₀ + δ_uy) ⊆ W_uy)
    (hθ_bound : ∀ w ∈ W_uy, |θ_uy w| < Real.pi / 4)
    (haT_cont : ContinuousOn aT W_uy) (hbT_cont : ContinuousOn bT W_uy)
    (hθ_cont : ContinuousOn θ_uy W_uy) (hG_cont : ContinuousOn G W_uy)
    (haT₁ : ∀ w ∈ W_uy, HasDerivAt (fun s ↦ aT (s, w.2)) (-(G w * Real.tan (θ_uy w))) w.1)
    (hbT₁ : ∀ w ∈ W_uy, HasDerivAt (fun s ↦ bT (s, w.2)) (G w) w.1)
    (hV_fderiv : ∀ w ∈ W_uy, HasFDerivAt V
      (Real.tan (θ_uy w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.tan (θ_uy w) * aT w - bT w) • ContinuousLinearMap.snd ℝ ℝ ℝ) w) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∃ φ : ℝ × ℝ → ℝ,
      let U_φ : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (y₀ - ε) (y₀ + ε)
      let J : ℝ × ℝ → ℝ := fun w ↦
        Real.exp (∫ t in y₀..w.2, G (φ (w.1, t), t) * Real.tan (θ_uy (φ (w.1, t), t)))
      let ρ : ℝ → ℝ := fun u₀ ↦ (Real.cos (θ_uy (u₀, y₀)))⁻¹
      ContDiffOn ℝ 1 φ U_φ ∧
      (∀ u₀ ∈ Ioo (-r) r, φ (u₀, y₀) = u₀) ∧
      (∀ w ∈ U_φ, (φ w, w.2) ∈ W_uy) ∧
      (∀ w ∈ U_φ, HasDerivAt (fun t ↦ φ (w.1, t)) (-aT (φ w, w.2)) w.2) ∧
      (∀ w ∈ U_φ, HasDerivAt (fun s ↦ φ (s, w.2)) (J w) w.1) ∧
      ContinuousOn J U_φ ∧
      ContinuousOn ρ (Ioo (-r) r) ∧
      (∀ u₀ ∈ Ioo (-r) r, 0 < ρ u₀) ∧
      (∀ w ∈ U_φ, J w = ρ w.1 * Real.cos (θ_uy (φ w, w.2))) ∧
      (∀ w ∈ U_φ, HasDerivAt (fun t ↦ θ_uy (φ (w.1, t), t)) (-G (φ w, w.2)) w.2) := by
  let K_uy : Set (ℝ × ℝ) := Icc (-δ_uy) δ_uy ×ˢ Icc (y₀ - δ_uy) (y₀ + δ_uy)
  let F : ℝ × ℝ → ℝ := fun w ↦ Real.tan (θ_uy w)
  have hW_cos_pos : ∀ w ∈ W_uy, 0 < Real.cos (θ_uy w) := fun w hw ↦ by
    have habs := abs_lt.mp (hθ_bound w hw)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hF_cont : ContinuousOn F W_uy := fun w hw ↦
    (Real.continuousAt_tan.mpr (hW_cos_pos w hw).ne').continuousWithinAt.comp
      (hθ_cont w hw) (mapsTo_univ _ _)
  have hf_cont : ContinuousOn (fun w ↦ -aT w)
      (Icc (0 - δ_uy) (0 + δ_uy) ×ˢ Icc (y₀ - δ_uy) (y₀ + δ_uy)) := by
    rw [zero_sub, zero_add]
    exact (haT_cont.mono hK_sub).neg
  have hf1_cont : ContinuousOn (fun w ↦ G w * F w)
      (Icc (0 - δ_uy) (0 + δ_uy) ×ˢ Icc (y₀ - δ_uy) (y₀ + δ_uy)) := by
    rw [zero_sub, zero_add]
    exact (hG_cont.mono hK_sub).mul (hF_cont.mono hK_sub)
  obtain ⟨r, ε, hr_pos, hε_pos, hr_lt, hε_lt, φ, hφ_c1, hφ_init, hφ_props⟩ :=
    exists_c1_ode_flow_one_dim (f := fun w ↦ -aT w) (f₁ := fun w ↦ G w * F w)
      (u₀ := 0) (y₀ := y₀) (δ := δ_uy) hδ_uy hf_cont hf1_cont
      (fun s hs y hy ↦ by
        have hm : (s, y) ∈ W_uy := hK_sub ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hy⟩
        have h1 := (haT₁ (s, y) hm).neg
        rwa [neg_neg] at h1)
  let U_φ : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (y₀ - ε) (y₀ + ε)
  have hU_φ_eq : Ioo (0 - r) (0 + r) ×ˢ Ioo (y₀ - ε) (y₀ + ε) = U_φ := by
    simp [U_φ]
  rw [hU_φ_eq] at hφ_c1
  have hU_φ_open : IsOpen U_φ := isOpen_Ioo.prod isOpen_Ioo
  have hφ_in_K : ∀ w ∈ U_φ, (φ w, w.2) ∈ K_uy := fun w hw ↦ by
    have hm := (hφ_props w.1 (by simpa using hw.1) w.2 hw.2).1
    exact ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hφ_in_W : ∀ w ∈ U_φ, (φ w, w.2) ∈ W_uy := fun w hw ↦ hK_sub (hφ_in_K w hw)
  have hφ_cont : ContinuousOn φ U_φ := hφ_c1.continuousOn
  let J : ℝ × ℝ → ℝ := fun w ↦
    Real.exp (∫ t in y₀..w.2, G (φ (w.1, t), t) * F (φ (w.1, t), t))
  let K : ℝ × ℝ → ℝ := fun w ↦ F (φ w, w.2) * J w
  let W_fn : ℝ × ℝ → ℝ := fun w ↦ V (φ w, w.2)
  let θT : ℝ × ℝ → ℝ := fun w ↦ θ_uy (φ w, w.2)
  let ρ : ℝ → ℝ := fun u₀ ↦ (Real.cos (θ_uy (u₀, y₀)))⁻¹
  have hφ_dy : ∀ w ∈ U_φ, HasDerivAt (fun t ↦ φ (w.1, t)) (-aT (φ w, w.2)) w.2 := fun w hw ↦
    (hφ_props w.1 (by simpa using hw.1) w.2 hw.2).2.1
  have hφ_du : ∀ w ∈ U_φ, HasDerivAt (fun s ↦ φ (s, w.2)) (J w) w.1 := fun w hw ↦
    (hφ_props w.1 (by simpa using hw.1) w.2 hw.2).2.2
  have hJ_pos : ∀ w, 0 < J w := fun _ ↦ Real.exp_pos _
  have hJ_dy : ∀ w ∈ U_φ, HasDerivAt (fun t ↦ J (w.1, t)) (G (φ w, w.2) * K w) w.2 := fun w hw ↦ by
    have hcont_t : ContinuousOn (fun t ↦ G (φ (w.1, t), t) * F (φ (w.1, t), t))
        (Ioo (y₀ - ε) (y₀ + ε)) :=
      ((hG_cont.mul hF_cont).comp
        ((hφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hw.1, ht⟩).prodMk continuousOn_id)
        fun t ht ↦ hφ_in_W (w.1, t) ⟨hw.1, ht⟩)
    have hint : IntervalIntegrable (fun t ↦ G (φ (w.1, t), t) * F (φ (w.1, t), t))
        volume y₀ w.2 :=
      (hcont_t.mono (uIcc_subset_Ioo' ⟨by linarith, by linarith⟩ hw.2)).intervalIntegrable
    have hdi := intervalIntegral.integral_hasDerivAt_right hint
      (hcont_t.stronglyMeasurableAtFilter isOpen_Ioo w.2 hw.2)
      (hcont_t.continuousAt (isOpen_Ioo.mem_nhds hw.2))
    have hexp := hdi.exp
    convert hexp using 1
    dsimp only [K, J]; ring
  have hW_du : ∀ w ∈ U_φ, HasDerivAt (fun s ↦ W_fn (s, w.2)) (K w) w.1 := fun w hw ↦ by
    have hpair : HasDerivAt (fun s ↦ (φ (s, w.2), w.2)) (J w, 0) w.1 :=
      (hφ_du w hw).prodMk (hasDerivAt_const w.1 w.2)
    have hcomp := (hV_fderiv (φ (w.1, w.2), w.2) (hφ_in_W w hw)).comp_hasDerivAt w.1 hpair
    simpa [W_fn, K, F, Function.comp_def, mul_comm] using hcomp
  have hW_dy : ∀ w ∈ U_φ, HasDerivAt (fun t ↦ W_fn (w.1, t)) (-bT (φ w, w.2)) w.2 := fun w hw ↦ by
    have hpair : HasDerivAt (fun t ↦ (φ (w.1, t), t)) (-aT (φ w, w.2), 1) w.2 :=
      (hφ_dy w hw).prodMk (hasDerivAt_id w.2)
    have hcomp := (hV_fderiv (φ (w.1, w.2), w.2) (hφ_in_W w hw)).comp_hasDerivAt
      (f := fun t ↦ (φ (w.1, t), t)) w.2 hpair
    have hval : (Real.tan (θ_uy (φ w, w.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.tan (θ_uy (φ w, w.2)) * aT (φ w, w.2) - bT (φ w, w.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (-aT (φ w, w.2), 1) = -bT (φ w, w.2) := by
      simp [smul_eq_mul]; ring
    simpa only [W_fn, Function.comp_def, hval] using hcomp
  have hW2_du : ∀ w ∈ U_φ,
      HasDerivAt (fun s ↦ -bT (φ (s, w.2), w.2)) (-(G (φ w, w.2) * J w)) w.1 := fun w hw ↦ by
    have h := ((hbT₁ (φ (w.1, w.2), w.2) (hφ_in_W w hw)).comp w.1 (hφ_du w hw)).fun_neg
    simpa [Function.comp_def] using h
  have hJ_cont : ContinuousOn J U_φ := by
    have hd_cont : ContinuousOn (fun w ↦ fderivWithin ℝ φ U_φ w (1, 0)) U_φ :=
      ((hφ_c1.continuousOn_fderivWithin hU_φ_open.uniqueDiffOn le_rfl).clm_apply
        continuousOn_const)
    refine hd_cont.congr fun w hw ↦ ?_
    have hfd : HasFDerivAt φ (fderivWithin ℝ φ U_φ w) w := by
      have hd := (hφ_c1.differentiableOn one_ne_zero w hw).differentiableAt
        (hU_φ_open.mem_nhds hw)
      rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hU_φ_open.uniqueDiffWithinAt hw)]
      exact hd.hasFDerivAt
    have h1 := hfd.comp_hasDerivAt w.1 ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
    exact (hφ_du w hw).unique (by simpa [Function.comp_def] using h1)
  have hK_dy : ∀ w ∈ U_φ,
      HasDerivAt (fun t ↦ K (w.1, t)) (-(G (φ w, w.2) * J w)) w.2 := fun w hw ↦
    hasDerivAt_partial_snd_of_partial_fst (W := W_fn) (W₁ := K)
      (W₂ := fun w ↦ -bT (φ w, w.2)) (H := fun w ↦ -(G (φ w, w.2) * J w))
      ((hbT_cont.comp (hφ_cont.prodMk continuousOn_snd) hφ_in_W).neg)
      (((hG_cont.comp (hφ_cont.prodMk continuousOn_snd) hφ_in_W).mul hJ_cont).neg)
      hW_du hW_dy hW2_du hw.1 hw.2
  have hsub0 : ∀ u₀ ∈ Ioo (-r) r, (u₀, y₀) ∈ W_uy := fun u₀ hu₀ ↦ by
    have h1 := hφ_in_W (u₀, y₀) ⟨hu₀, ⟨by linarith, by linarith⟩⟩
    rwa [hφ_init u₀ (by simpa using hu₀)] at h1
  have hρ_pos : ∀ u₀ ∈ Ioo (-r) r, 0 < ρ u₀ := fun u₀ hu₀ ↦
    inv_pos.mpr (hW_cos_pos (u₀, y₀) (hsub0 u₀ hu₀))
  have hρ_cont : ContinuousOn ρ (Ioo (-r) r) :=
    ContinuousOn.inv₀
      (Real.continuous_cos.comp_continuousOn
        (hθ_cont.comp (continuous_id.prodMk continuous_const).continuousOn hsub0))
      fun u₀ hu₀ ↦ (hW_cos_pos (u₀, y₀) (hsub0 u₀ hu₀)).ne'
  have hJ_eq : ∀ w ∈ U_φ, J w = ρ w.1 * Real.cos (θT w) := fun w hw ↦ by
    have hconst : (J w) ^ 2 + (K w) ^ 2 = (J (w.1, y₀)) ^ 2 + (K (w.1, y₀)) ^ 2 := by
      have hdiff : ∀ t ∈ Ioo (y₀ - ε) (y₀ + ε),
          HasDerivAt (fun τ ↦ (J (w.1, τ)) ^ 2 + (K (w.1, τ)) ^ 2) 0 t := fun t ht ↦ by
        have h1 := ((hJ_dy (w.1, t) ⟨hw.1, ht⟩).pow 2).add ((hK_dy (w.1, t) ⟨hw.1, ht⟩).pow 2)
        convert h1 using 1; ring
      exact (convex_Ioo (y₀ - ε) (y₀ + ε)).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hdiff t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (isOpen_Ioo.uniqueDiffWithinAt ht)]
          ext; simp)
        hw.2 ⟨by linarith, by linarith⟩
    have hJ0 : J (w.1, y₀) = 1 := by simp [J]
    have hφ0 : φ (w.1, y₀) = w.1 := hφ_init w.1 (by simpa using hw.1)
    have hcos_pos : 0 < Real.cos (θT w) := hW_cos_pos (φ w, w.2) (hφ_in_W w hw)
    have hcos0_pos : 0 < Real.cos (θ_uy (w.1, y₀)) := hW_cos_pos (w.1, y₀) (hsub0 w.1 hw.1)
    have hlhs : (J w) ^ 2 + (K w) ^ 2 = (J w / Real.cos (θT w)) ^ 2 := by
      dsimp only [K, F, θT]
      rw [Real.tan_eq_sin_div_cos]
      have hsc := Real.sin_sq_add_cos_sq (θ_uy (φ w, w.2))
      have hc : Real.cos (θ_uy (φ w, w.2)) ≠ 0 := hcos_pos.ne'
      field_simp [hc]
      nlinarith [hsc]
    have hrhs : (J (w.1, y₀)) ^ 2 + (K (w.1, y₀)) ^ 2 = (ρ w.1) ^ 2 := by
      dsimp only [K, F, ρ]
      rw [hJ0, hφ0, mul_one, Real.tan_eq_sin_div_cos]
      have hsc := Real.sin_sq_add_cos_sq (θ_uy (w.1, y₀))
      have hc : Real.cos (θ_uy (w.1, y₀)) ≠ 0 := hcos0_pos.ne'
      field_simp [hc]
      nlinarith [hsc]
    rw [hlhs, hrhs] at hconst
    have hsq : J w / Real.cos (θT w) = ρ w.1 :=
      (sq_eq_sq₀ (div_pos (hJ_pos w) hcos_pos).le (hρ_pos w.1 hw.1).le).mp hconst
    exact (div_eq_iff hcos_pos.ne').mp hsq
  have hK_eq : ∀ w ∈ U_φ, K w = ρ w.1 * Real.sin (θT w) := fun w hw ↦ by
    dsimp only [K, F, θT]
    rw [hJ_eq w hw, Real.tan_eq_sin_div_cos]
    have hc := (hW_cos_pos (φ w, w.2) (hφ_in_W w hw)).ne'
    dsimp only [θT]
    field_simp [hc]
  have hθT_dy : ∀ w ∈ U_φ, HasDerivAt (fun t ↦ θT (w.1, t)) (-G (φ w, w.2)) w.2 := fun w hw ↦ by
    have hsin_dy : HasDerivAt (fun t ↦ Real.sin (θT (w.1, t)))
        (-(G (φ w, w.2) * Real.cos (θT w))) w.2 := by
      have h1 := (hK_dy w hw).div_const (ρ w.1)
      have hev : (fun t ↦ Real.sin (θT (w.1, t))) =ᶠ[𝓝 w.2] (fun t ↦ K (w.1, t) / ρ w.1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hw.2] with t ht
        rw [hK_eq (w.1, t) ⟨hw.1, ht⟩, mul_div_cancel_left₀ _ (hρ_pos w.1 hw.1).ne']
      have hval : -(G (φ w, w.2) * J w) / ρ w.1 = -(G (φ w, w.2) * Real.cos (θT w)) := by
        rw [hJ_eq w hw]
        have hρn := (hρ_pos w.1 hw.1).ne'
        field_simp [hρn]
      rw [hval] at h1
      exact h1.congr_of_eventuallyEq hev
    have hcos_pos : 0 < Real.cos (θT w) := hW_cos_pos (φ w, w.2) (hφ_in_W w hw)
    have hsin_ne1 : Real.sin (θT w) ≠ 1 := fun h1 ↦ by
      have hsq := Real.sin_sq_add_cos_sq (θT w); rw [h1] at hsq; nlinarith
    have hsin_nem1 : Real.sin (θT w) ≠ -1 := fun h1 ↦ by
      have hsq := Real.sin_sq_add_cos_sq (θT w); rw [h1] at hsq; nlinarith
    have harcsin := (Real.hasDerivAt_arcsin hsin_nem1 hsin_ne1).comp w.2 hsin_dy
    have hsqrt : Real.sqrt (1 - Real.sin (θT w) ^ 2) = Real.cos (θT w) := by
      rw [show 1 - Real.sin (θT w) ^ 2 = Real.cos (θT w) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (θT w)], Real.sqrt_sq hcos_pos.le]
    have hval : 1 / Real.sqrt (1 - Real.sin (θT w) ^ 2) *
        (-(G (φ w, w.2) * Real.cos (θT w))) = -G (φ w, w.2) := by
      rw [hsqrt]; field_simp [hcos_pos.ne']
    rw [hval] at harcsin
    have hev : (fun t ↦ θT (w.1, t)) =ᶠ[𝓝 w.2]
        (fun t ↦ Real.arcsin (Real.sin (θT (w.1, t)))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hw.2] with t ht
      have habs := abs_lt.mp (hθ_bound _ (hφ_in_W (w.1, t) ⟨hw.1, ht⟩))
      exact (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
    exact harcsin.congr_of_eventuallyEq hev
  exact ⟨r, ε, hr_pos, hε_pos, φ, hφ_c1, fun u₀ hu₀ ↦ hφ_init u₀ (by simpa using hu₀),
    hφ_in_W, hφ_dy, hφ_du, hJ_cont, hρ_cont, hρ_pos, hJ_eq, hθT_dy⟩

/-- Local Hartman–Wintner theorem near `z₀` in the normalized case `θ z₀ = 0` and `p z₀ ≠ 0`. -/
private lemma hartman_wintner_local_std
    {p q θ g : ℝ × ℝ → ℝ} {z₀ : ℝ × ℝ}
    (hp : Continuous p) (hq : Continuous q) (hθ : Continuous θ) (hg : Continuous g)
    (hθ0 : θ z₀ = 0) (hp0 : p z₀ ≠ 0)
    (hcos : ∀ a b c d,
      rectCirc (fun z ↦ p z * Real.cos (θ z)) (fun z ↦ q z * Real.cos (θ z)) a b c d =
        -∫ x in a..b, ∫ y in c..d, g (x, y) * Real.sin (θ (x, y)))
    (hsin : ∀ a b c d,
      rectCirc (fun z ↦ p z * Real.sin (θ z)) (fun z ↦ q z * Real.sin (θ z)) a b c d =
        ∫ x in a..b, ∫ y in c..d, g (x, y) * Real.cos (θ (x, y))) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧
      ∃ s_loc : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 s_loc U ∧
        (∀ z ∈ U, HasFDerivAt s_loc
          (p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z) ∧
        (∀ (γ : ℝ → ℝ × ℝ) (r₀ l : ℝ), γ r₀ ∈ U →
          HasDerivAt γ (-l * q (γ r₀), l * p (γ r₀)) r₀ →
          (∀ᶠ r in 𝓝 r₀, s_loc (γ r) = s_loc (γ r₀)) →
          HasDerivAt (θ ∘ γ) (-l * g (γ r₀)) r₀) := by
  let x₀ : ℝ := z₀.1
  let y₀ : ℝ := z₀.2
  have hpc_cont : Continuous (fun z ↦ p z * Real.cos (θ z)) := hp.mul (Real.continuous_cos.comp hθ)
  have hqc_cont : Continuous (fun z ↦ q z * Real.cos (θ z)) := hq.mul (Real.continuous_cos.comp hθ)
  have hps_cont : Continuous (fun z ↦ p z * Real.sin (θ z)) := hp.mul (Real.continuous_sin.comp hθ)
  have hqs_cont : Continuous (fun z ↦ q z * Real.sin (θ z)) := hq.mul (Real.continuous_sin.comp hθ)
  have hgs_cont : Continuous (fun z ↦ g z * Real.sin (θ z)) := hg.mul (Real.continuous_sin.comp hθ)
  have hgc_cont : Continuous (fun z ↦ g z * Real.cos (θ z)) := hg.mul (Real.continuous_cos.comp hθ)
  -- Step 1: Auxiliary integrals A, B_fn, u, v and their partial derivatives.
  let A : ℝ × ℝ → ℝ := fun z ↦ -∫ s in x₀..z.1, g (s, z.2) * Real.sin (θ (s, z.2))
  let B_fn : ℝ × ℝ → ℝ := fun z ↦ ∫ s in x₀..z.1, g (s, z.2) * Real.cos (θ (s, z.2))
  let u : ℝ × ℝ → ℝ := fun z ↦
    (∫ s in x₀..z.1, p (s, z.2) * Real.cos (θ (s, z.2))) +
      (∫ t in y₀..z.2, q (x₀, t) * Real.cos (θ (x₀, t)))
  let v : ℝ × ℝ → ℝ := fun z ↦
    (∫ s in x₀..z.1, p (s, z.2) * Real.sin (θ (s, z.2))) +
      (∫ t in y₀..z.2, q (x₀, t) * Real.sin (θ (x₀, t)))
  have hA_cont : Continuous A := by
    have h1 : Continuous (fun z : ℝ × ℝ ↦ ∫ s in x₀..z.1, g (s, z.2) * Real.sin (θ (s, z.2))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun z : ℝ × ℝ ↦ fun s ↦ g (s, z.2) * Real.sin (θ (s, z.2)))
        (hgs_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
        continuous_fst
    exact h1.neg
  have hB_cont : Continuous B_fn :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z : ℝ × ℝ ↦ fun s ↦ g (s, z.2) * Real.cos (θ (s, z.2)))
      (hgc_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      continuous_fst
  have hA₁ : ∀ z : ℝ × ℝ, HasDerivAt (fun s ↦ A (s, z.2)) (-(g z * Real.sin (θ z))) z.1 :=
    fun z ↦ by
      have hc : Continuous (fun s : ℝ ↦ g (s, z.2) * Real.sin (θ (s, z.2))) :=
        hgs_cont.comp (continuous_id.prodMk continuous_const)
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x₀ z.1)
        (hc.stronglyMeasurableAtFilter volume (𝓝 z.1)) hc.continuousAt).neg
  have hB₁ : ∀ z : ℝ × ℝ, HasDerivAt (fun s ↦ B_fn (s, z.2)) (g z * Real.cos (θ z)) z.1 :=
    fun z ↦ by
      have hc : Continuous (fun s : ℝ ↦ g (s, z.2) * Real.cos (θ (s, z.2))) :=
        hgc_cont.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x₀ z.1)
        (hc.stronglyMeasurableAtFilter volume (𝓝 z.1)) hc.continuousAt
  have hu₁ : ∀ z : ℝ × ℝ, HasDerivAt (fun s ↦ u (s, z.2)) (p z * Real.cos (θ z)) z.1 :=
    fun z ↦ by
      have hc : Continuous (fun s : ℝ ↦ p (s, z.2) * Real.cos (θ (s, z.2))) :=
        hpc_cont.comp (continuous_id.prodMk continuous_const)
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x₀ z.1)
        (hc.stronglyMeasurableAtFilter volume (𝓝 z.1)) hc.continuousAt).add_const
        (∫ t in y₀..z.2, q (x₀, t) * Real.cos (θ (x₀, t)))
  have hv₁ : ∀ z : ℝ × ℝ, HasDerivAt (fun s ↦ v (s, z.2)) (p z * Real.sin (θ z)) z.1 :=
    fun z ↦ by
      have hc : Continuous (fun s : ℝ ↦ p (s, z.2) * Real.sin (θ (s, z.2))) :=
        hps_cont.comp (continuous_id.prodMk continuous_const)
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x₀ z.1)
        (hc.stronglyMeasurableAtFilter volume (𝓝 z.1)) hc.continuousAt).add_const
        (∫ t in y₀..z.2, q (x₀, t) * Real.sin (θ (x₀, t)))
  have hu₂ : ∀ z : ℝ × ℝ, HasDerivAt (fun t ↦ u (z.1, t)) (q z * Real.cos (θ z) - A z) z.2 :=
    fun z ↦ by
      have heq : ∀ t : ℝ, u (z.1, t) =
          (∫ s in x₀..z.1, p (s, y₀) * Real.cos (θ (s, y₀))) +
            ∫ τ in y₀..t, (q (z.1, τ) * Real.cos (θ (z.1, τ)) - A (z.1, τ)) := fun t ↦ by
        have hc := hcos x₀ z.1 y₀ t
        rw [rectCirc_def, intervalIntegral_swap_continuous hgs_cont x₀ z.1 y₀ t] at hc
        have hneg : -(∫ τ in y₀..t, ∫ s in x₀..z.1, g (s, τ) * Real.sin (θ (s, τ))) =
            ∫ τ in y₀..t, A (z.1, τ) := by
          rw [← intervalIntegral.integral_neg]
        rw [hneg] at hc
        have hsub : (∫ τ in y₀..t, (q (z.1, τ) * Real.cos (θ (z.1, τ)) - A (z.1, τ))) =
            (∫ τ in y₀..t, q (z.1, τ) * Real.cos (θ (z.1, τ))) - ∫ τ in y₀..t, A (z.1, τ) :=
          intervalIntegral.integral_sub
            ((hqc_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₀ t)
            ((hA_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₀ t)
        rw [hsub]; dsimp only [u]; linarith
      have hcont_t : Continuous (fun τ ↦ q (z.1, τ) * Real.cos (θ (z.1, τ)) - A (z.1, τ)) :=
        (hqc_cont.comp (continuous_const.prodMk continuous_id)).sub
          (hA_cont.comp (continuous_const.prodMk continuous_id))
      have hd := (intervalIntegral.integral_hasDerivAt_right
        (hcont_t.intervalIntegrable y₀ z.2)
        (hcont_t.stronglyMeasurableAtFilter volume (𝓝 z.2)) hcont_t.continuousAt).const_add
        (∫ s in x₀..z.1, p (s, y₀) * Real.cos (θ (s, y₀)))
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  have hv₂ : ∀ z : ℝ × ℝ, HasDerivAt (fun t ↦ v (z.1, t)) (q z * Real.sin (θ z) - B_fn z) z.2 :=
    fun z ↦ by
      have heq : ∀ t : ℝ, v (z.1, t) =
          (∫ s in x₀..z.1, p (s, y₀) * Real.sin (θ (s, y₀))) +
            ∫ τ in y₀..t, (q (z.1, τ) * Real.sin (θ (z.1, τ)) - B_fn (z.1, τ)) := fun t ↦ by
        have hs := hsin x₀ z.1 y₀ t
        rw [rectCirc_def, intervalIntegral_swap_continuous hgc_cont x₀ z.1 y₀ t] at hs
        have hsub : (∫ τ in y₀..t, (q (z.1, τ) * Real.sin (θ (z.1, τ)) - B_fn (z.1, τ))) =
            (∫ τ in y₀..t, q (z.1, τ) * Real.sin (θ (z.1, τ))) - ∫ τ in y₀..t, B_fn (z.1, τ) :=
          intervalIntegral.integral_sub
            ((hqs_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₀ t)
            ((hB_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₀ t)
        rw [hsub]; dsimp only [v, B_fn] at hs ⊢; linarith
      have hcont_t : Continuous (fun τ ↦ q (z.1, τ) * Real.sin (θ (z.1, τ)) - B_fn (z.1, τ)) :=
        (hqs_cont.comp (continuous_const.prodMk continuous_id)).sub
          (hB_cont.comp (continuous_const.prodMk continuous_id))
      have hd := (intervalIntegral.integral_hasDerivAt_right
        (hcont_t.intervalIntegrable y₀ z.2)
        (hcont_t.stronglyMeasurableAtFilter volume (𝓝 z.2)) hcont_t.continuousAt).const_add
        (∫ s in x₀..z.1, p (s, y₀) * Real.sin (θ (s, y₀)))
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  have hu_fderiv : ∀ z : ℝ × ℝ, HasFDerivAt u
      ((p z * Real.cos (θ z)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q z * Real.cos (θ z) - A z) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := fun z ↦
    hasFDerivAt_of_continuous_partials isOpen_univ hpc_cont.continuousOn
      (hqc_cont.sub hA_cont).continuousOn (fun w _ ↦ hu₁ w) (fun w _ ↦ hu₂ w) (mem_univ z)
  have hv_fderiv : ∀ z : ℝ × ℝ, HasFDerivAt v
      ((p z * Real.sin (θ z)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q z * Real.sin (θ z) - B_fn z) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := fun z ↦
    hasFDerivAt_of_continuous_partials isOpen_univ hps_cont.continuousOn
      (hqs_cont.sub hB_cont).continuousOn (fun w _ ↦ hv₁ w) (fun w _ ↦ hv₂ w) (mem_univ z)
  have hu_c1 : ContDiff ℝ 1 u := contDiffOn_univ.mp
    (contDiffOn_one_of_continuous_partials isOpen_univ hpc_cont.continuousOn
      (hqc_cont.sub hA_cont).continuousOn (fun w _ ↦ hu₁ w) (fun w _ ↦ hu₂ w))
  -- Step 2: Invert Ψ(x, y) = (u(x, y), y) near z₀.
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (u z, z.2)
  have hΨ_c1 : ContDiff ℝ 1 Ψ := hu_c1.prodMk contDiff_snd
  have hΨ_z0 : Ψ z₀ = (0, y₀) := by simp [Ψ, u, x₀, y₀]
  have hΨ_deriv_tri : ∀ z : ℝ × ℝ, ∀ hnz : p z * Real.cos (θ z) ≠ 0,
      HasFDerivAt Ψ (triEquiv (p z * Real.cos (θ z)) (q z * Real.cos (θ z) - A z) hnz :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := fun z hnz ↦ by
    have hpair := (hu_fderiv z).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    convert hpair using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    apply Prod.ext <;> simp [triEquiv]
  have hpc0 : p z₀ * Real.cos (θ z₀) ≠ 0 := by simp [hθ0, hp0]
  let e := hΨ_c1.contDiffAt.toOpenPartialHomeomorph Ψ (hΨ_deriv_tri z₀ hpc0) one_ne_zero
  have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = Ψ := rfl
  have hz0_src : z₀ ∈ e.source :=
    hΨ_c1.contDiffAt.mem_toOpenPartialHomeomorph_source (hΨ_deriv_tri z₀ hpc0) one_ne_zero
  have h0y0_tgt : (0, y₀) ∈ e.target := by
    rw [← hΨ_z0]
    exact hΨ_c1.contDiffAt.image_mem_toOpenPartialHomeomorph_target
      (hΨ_deriv_tri z₀ hpc0) one_ne_zero
  let X : ℝ × ℝ → ℝ := fun w ↦ (e.symm w).1
  have he_symm_snd : ∀ w ∈ e.target, (e.symm w).2 = w.2 := fun w hw ↦ by
    have h := congrArg Prod.snd (e.right_inv hw)
    simpa [he_coe, Ψ] using h
  have he_symm_eq : ∀ w ∈ e.target, e.symm w = (X w, w.2) := fun w hw ↦
    Prod.ext rfl (he_symm_snd w hw)
  let W_uy : Set (ℝ × ℝ) := e.target ∩
    { w | p (e.symm w) ≠ 0 ∧ |θ (e.symm w)| < Real.pi / 4 }
  have hW_open : IsOpen W_uy := by
    have h1 : IsOpen (e.target ∩ { w | p (e.symm w) ≠ 0 }) :=
      (hp.continuousOn.comp e.continuousOn_symm (mapsTo_univ _ _)).isOpen_inter_preimage
        e.open_target isOpen_ne
    have h2 : IsOpen (e.target ∩ { w | |θ (e.symm w)| < Real.pi / 4 }) :=
      ((hθ.continuousOn.comp e.continuousOn_symm (mapsTo_univ _ _)).abs).isOpen_inter_preimage
        e.open_target isOpen_Iio
    have heq : W_uy = (e.target ∩ { w | p (e.symm w) ≠ 0 }) ∩
        (e.target ∩ { w | |θ (e.symm w)| < Real.pi / 4 }) := by
      ext w; simp [W_uy]; tauto
    rw [heq]; exact h1.inter h2
  have h0y0_W : (0, y₀) ∈ W_uy := by
    have hsym : e.symm (0, y₀) = z₀ := by rw [← hΨ_z0]; exact e.left_inv hz0_src
    refine ⟨h0y0_tgt, ?_, ?_⟩
    · rw [hsym]; exact hp0
    · rw [hsym, hθ0, abs_zero]; positivity
  obtain ⟨δ_raw, hδ_raw, hball_W⟩ := Metric.isOpen_iff.mp hW_open (0, y₀) h0y0_W
  let δ_uy : ℝ := δ_raw / 2
  have hδ_uy : 0 < δ_uy := half_pos hδ_raw
  let K_uy : Set (ℝ × ℝ) := Icc (-δ_uy) δ_uy ×ˢ Icc (y₀ - δ_uy) (y₀ + δ_uy)
  have hK_uy_sub : K_uy ⊆ W_uy := fun w hw ↦ hball_W (by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    dsimp only [K_uy, δ_uy] at hw
    exact max_lt (abs_lt.mpr ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩)
      (abs_lt.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩))
  have hW_cos_pos : ∀ w ∈ W_uy, 0 < Real.cos (θ (e.symm w)) := fun w hw ↦ by
    have habs := abs_lt.mp hw.2.2
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hW_pc_ne : ∀ w ∈ W_uy, p (e.symm w) * Real.cos (θ (e.symm w)) ≠ 0 := fun w hw ↦
    mul_ne_zero hw.2.1 (hW_cos_pos w hw).ne'
  have hX_fderiv : ∀ (w : ℝ × ℝ) (hw : w ∈ W_uy), HasFDerivAt e.symm
      ((triEquiv (p (e.symm w) * Real.cos (θ (e.symm w)))
        (q (e.symm w) * Real.cos (θ (e.symm w)) - A (e.symm w)) (hW_pc_ne w hw)).symm :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) w := fun w hw ↦
    e.hasFDerivAt_symm hw.1 (hΨ_deriv_tri (e.symm w) (hW_pc_ne w hw))
  have hX₁ : ∀ w ∈ W_uy,
      HasDerivAt (fun s ↦ X (s, w.2)) ((p (e.symm w) * Real.cos (θ (e.symm w)))⁻¹) w.1 :=
    fun w hw ↦ by
      have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := e.symm w)).comp w
        (hX_fderiv w hw)).comp_hasDerivAt w.1
        ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
      simpa [X, Function.comp_def, triEquiv_symm_apply] using h1
  -- Step 3: Functions aT, bT, θ_uy, G, V in (u, y) coordinates.
  let aT : ℝ × ℝ → ℝ := fun w ↦ A (e.symm w)
  let bT : ℝ × ℝ → ℝ := fun w ↦ B_fn (e.symm w)
  let θ_uy : ℝ × ℝ → ℝ := fun w ↦ θ (e.symm w)
  let G : ℝ × ℝ → ℝ := fun w ↦ g (e.symm w) / p (e.symm w)
  let V : ℝ × ℝ → ℝ := fun w ↦ v (e.symm w)
  have he_symm_cont : ContinuousOn e.symm W_uy := e.continuousOn_symm.mono fun _ hw ↦ hw.1
  have haT_cont : ContinuousOn aT W_uy := hA_cont.continuousOn.comp he_symm_cont (mapsTo_univ _ _)
  have hbT_cont : ContinuousOn bT W_uy := hB_cont.continuousOn.comp he_symm_cont (mapsTo_univ _ _)
  have hθ_uy_cont : ContinuousOn θ_uy W_uy :=
    hθ.continuousOn.comp he_symm_cont (mapsTo_univ _ _)
  have hG_cont : ContinuousOn G W_uy :=
    (hg.continuousOn.comp he_symm_cont (mapsTo_univ _ _)).div
      (hp.continuousOn.comp he_symm_cont (mapsTo_univ _ _)) (fun _ hw ↦ hw.2.1)
  have haT₁ : ∀ w ∈ W_uy, HasDerivAt (fun s ↦ aT (s, w.2))
      (-(G w * Real.tan (θ_uy w))) w.1 := fun w hw ↦ by
    have hcomp := (hA₁ (e.symm w)).comp w.1 (hX₁ w hw)
    have hev : (fun s ↦ aT (s, w.2)) =ᶠ[𝓝 w.1] (fun s ↦ A (X (s, w.2), (e.symm w).2)) := by
      filter_upwards [(hW_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hw]
        with s hs
      dsimp only [aT]
      rw [he_symm_eq (s, w.2) hs.1, he_symm_snd w hw.1]
    have hval : -(g (e.symm w) * Real.sin (θ (e.symm w))) *
        (p (e.symm w) * Real.cos (θ (e.symm w)))⁻¹ = -(G w * Real.tan (θ_uy w)) := by
      dsimp only [G, θ_uy]; rw [Real.tan_eq_sin_div_cos]
      have hp_ne := hw.2.1; have hc_ne := (hW_cos_pos w hw).ne'
      field_simp [hp_ne, hc_ne]
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  have hbT₁ : ∀ w ∈ W_uy, HasDerivAt (fun s ↦ bT (s, w.2)) (G w) w.1 := fun w hw ↦ by
    have hcomp := (hB₁ (e.symm w)).comp w.1 (hX₁ w hw)
    have hev : (fun s ↦ bT (s, w.2)) =ᶠ[𝓝 w.1] (fun s ↦ B_fn (X (s, w.2), (e.symm w).2)) := by
      filter_upwards [(hW_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hw]
        with s hs
      dsimp only [bT]
      rw [he_symm_eq (s, w.2) hs.1, he_symm_snd w hw.1]
    have hval : g (e.symm w) * Real.cos (θ (e.symm w)) *
        (p (e.symm w) * Real.cos (θ (e.symm w)))⁻¹ = G w := by
      dsimp only [G]
      have hp_ne := hw.2.1; have hc_ne := (hW_cos_pos w hw).ne'
      field_simp [hp_ne, hc_ne]
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  have hV_fderiv : ∀ w ∈ W_uy, HasFDerivAt V
      (Real.tan (θ_uy w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.tan (θ_uy w) * aT w - bT w) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := fun w hw ↦ by
    have hcomp := (hv_fderiv (e.symm w)).comp w (hX_fderiv w hw)
    have hfun : v ∘ e.symm = V := rfl
    rw [hfun] at hcomp
    convert hcomp using 1
    apply ContinuousLinearMap.ext; rintro ⟨du, dy⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, triEquiv_symm_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, θ_uy, aT, bT]
    rw [Real.tan_eq_sin_div_cos]
    have hp_ne := hw.2.1; have hc_ne := (hW_cos_pos w hw).ne'
    field_simp [hp_ne, hc_ne]
    ring
  -- Steps 4–6: Apply ODE flow & conservation helper.
  obtain ⟨r, ε, hr_pos, hε_pos, φ, hφ_c1, hφ_init, hφ_in_W, hφ_dy, hφ_du,
      hJ_cont, hρ_cont, hρ_pos, hJ_eq, hθT_dy⟩ :=
    hartman_wintner_flow_step hδ_uy hK_uy_sub (fun _ hw ↦ hw.2.2)
      haT_cont hbT_cont hθ_uy_cont hG_cont haT₁ hbT₁ hV_fderiv
  let U_φ : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (y₀ - ε) (y₀ + ε)
  let J : ℝ × ℝ → ℝ := fun w ↦
    Real.exp (∫ t in y₀..w.2, G (φ (w.1, t), t) * Real.tan (θ_uy (φ (w.1, t), t)))
  let ρ : ℝ → ℝ := fun u₀ ↦ (Real.cos (θ_uy (u₀, y₀)))⁻¹
  have hU_φ_open : IsOpen U_φ := isOpen_Ioo.prod isOpen_Ioo
  have hφ_cont : ContinuousOn φ U_φ := hφ_c1.continuousOn
  have hJ_pos : ∀ w, 0 < J w := fun _ ↦ Real.exp_pos _
  -- Step 7: Invert Φ_φ(u₀, y) = (φ(u₀, y), y) near (0, y₀) to build s_loc.
  let Φ_φ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (φ w, w.2)
  have hΦ_φ_c1 : ContDiffOn ℝ 1 Φ_φ U_φ := hφ_c1.prodMk contDiffOn_snd
  have h0y0_Uφ : (0, y₀) ∈ U_φ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hΦ_φ_deriv : ∀ w ∈ U_φ, HasFDerivAt Φ_φ
      (triEquiv (J w) (-aT (φ w, w.2)) (hJ_pos w).ne' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) w := fun w hw ↦ by
    have hφ_fd : HasFDerivAt φ
        (J w • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-aT (φ w, w.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      hasFDerivAt_of_continuous_partials hU_φ_open hJ_cont
        ((haT_cont.comp (hφ_cont.prodMk continuousOn_snd) hφ_in_W).neg) hφ_du hφ_dy hw
    have hpair := hφ_fd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
    convert hpair using 1
    apply ContinuousLinearMap.ext; rintro ⟨du, dy⟩
    apply Prod.ext <;> simp [triEquiv]
  let e_φ := (hΦ_φ_c1.contDiffAt (hU_φ_open.mem_nhds h0y0_Uφ)).toOpenPartialHomeomorph Φ_φ
    (hΦ_φ_deriv (0, y₀) h0y0_Uφ) one_ne_zero
  have he_φ_coe : (e_φ : ℝ × ℝ → ℝ × ℝ) = Φ_φ := rfl
  have h0y0_src_φ : (0, y₀) ∈ e_φ.source :=
    (hΦ_φ_c1.contDiffAt (hU_φ_open.mem_nhds h0y0_Uφ)).mem_toOpenPartialHomeomorph_source
      (hΦ_φ_deriv (0, y₀) h0y0_Uφ) one_ne_zero
  have hΦ_φ_0 : Φ_φ (0, y₀) = (0, y₀) := by
    simp [Φ_φ, hφ_init 0 ⟨by linarith, by linarith⟩]
  have h0y0_tgt_φ : (0, y₀) ∈ e_φ.target := by
    rw [← hΦ_φ_0]
    exact (hΦ_φ_c1.contDiffAt (hU_φ_open.mem_nhds h0y0_Uφ)).image_mem_toOpenPartialHomeomorph_target
      (hΦ_φ_deriv (0, y₀) h0y0_Uφ) one_ne_zero
  let V_uy : Set (ℝ × ℝ) := W_uy ∩ (e_φ.target ∩ e_φ.symm ⁻¹' U_φ)
  have hV_uy_open : IsOpen V_uy :=
    hW_open.inter (e_φ.continuousOn_symm.isOpen_inter_preimage e_φ.open_target hU_φ_open)
  have h0y0_V : (0, y₀) ∈ V_uy := by
    refine ⟨h0y0_W, h0y0_tgt_φ, ?_⟩
    change e_φ.symm (0, y₀) ∈ U_φ
    rw [← hΦ_φ_0, ← he_φ_coe, e_φ.left_inv h0y0_src_φ]
    exact h0y0_Uφ
  let U : Set (ℝ × ℝ) := e.source ∩ Ψ ⁻¹' V_uy
  have hU_open : IsOpen U := e.open_source.inter (hV_uy_open.preimage hΨ_c1.continuous)
  have hz0_U : z₀ ∈ U := ⟨hz0_src, by change Ψ z₀ ∈ V_uy; rw [hΨ_z0]; exact h0y0_V⟩
  let U₀ : ℝ × ℝ → ℝ := fun z ↦ (e_φ.symm (Ψ z)).1
  let s_loc : ℝ × ℝ → ℝ := fun z ↦ ∫ t in (0 : ℝ)..U₀ z, ρ t
  have hU₀_mem : ∀ z ∈ U, e_φ.symm (Ψ z) ∈ U_φ := fun z hz ↦ hz.2.2.2
  have hU₀_snd : ∀ z ∈ U, (e_φ.symm (Ψ z)).2 = z.2 := fun z hz ↦ by
    have h := congrArg Prod.snd (e_φ.right_inv hz.2.2.1)
    simpa [he_φ_coe, Φ_φ, Ψ] using h
  have hU₀_φ : ∀ z ∈ U, φ (e_φ.symm (Ψ z)) = u z := fun z hz ↦ by
    have h := congrArg Prod.fst (e_φ.right_inv hz.2.2.1)
    simpa [he_φ_coe, Φ_φ, Ψ] using h
  have hU₀_fderiv : ∀ z ∈ U, HasFDerivAt U₀
      ((p z / ρ (U₀ z)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q z / ρ (U₀ z)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := fun z hz ↦ by
    have hw_Uφ : e_φ.symm (Ψ z) ∈ U_φ := hU₀_mem z hz
    have hsymm_fd : HasFDerivAt e_φ.symm
        ((triEquiv (J (e_φ.symm (Ψ z))) (-aT (φ (e_φ.symm (Ψ z)), (e_φ.symm (Ψ z)).2))
          (hJ_pos _).ne').symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (Ψ z) :=
      e_φ.hasFDerivAt_symm hz.2.2.1 (hΦ_φ_deriv _ hw_Uφ)
    have hcomp := ((hasFDerivAt_fst (𝕜 := ℝ) (p := e_φ.symm (Ψ z))).comp (Ψ z)
      hsymm_fd).comp z ((hu_fderiv z).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
    have hfun : (Prod.fst ∘ e_φ.symm) ∘ Ψ = U₀ := rfl
    rw [hfun] at hcomp
    have hφ_eq_Ψ : (φ (e_φ.symm (Ψ z)), (e_φ.symm (Ψ z)).2) = Ψ z :=
      Prod.ext (hU₀_φ z hz) (hU₀_snd z hz)
    have haT_eq : aT (φ (e_φ.symm (Ψ z)), (e_φ.symm (Ψ z)).2) = A z := by
      rw [hφ_eq_Ψ]; dsimp only [aT]; rw [← he_coe, e.left_inv hz.1]
    have hθ_eq : θ_uy (φ (e_φ.symm (Ψ z)), (e_φ.symm (Ψ z)).2) = θ z := by
      dsimp only [θ_uy]; rw [hφ_eq_Ψ, ← he_coe, e.left_inv hz.1]
    have hJ_val : J (e_φ.symm (Ψ z)) = ρ (U₀ z) * Real.cos (θ z) := by
      have h1 := hJ_eq (e_φ.symm (Ψ z)) hw_Uφ
      dsimp only [J, ρ, U₀, θ_uy] at hθ_eq h1 ⊢
      rw [h1, hθ_eq]
    have hcos_z : 0 < Real.cos (θ z) := by
      have h1 := hW_cos_pos (Ψ z) hz.2.1
      rwa [← he_coe, e.left_inv hz.1] at h1
    have hρ_z : 0 < ρ (U₀ z) := hρ_pos (U₀ z) hw_Uφ.1
    convert hcomp using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearEquiv.coe_coe, triEquiv_symm_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [haT_eq, hJ_val]
    have hcn := hcos_z.ne'; have hρn := hρ_z.ne'
    field_simp [hcn, hρn]
    ring
  have hs_loc_fderiv : ∀ z ∈ U, HasFDerivAt s_loc
      (p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    fun z hz ↦ by
      have hU0_Ioo : U₀ z ∈ Ioo (-r) r := (hU₀_mem z hz).1
      have hint : IntervalIntegrable ρ volume 0 (U₀ z) :=
        (hρ_cont.mono (uIcc_subset_Ioo' ⟨by linarith, by linarith⟩ hU0_Ioo)).intervalIntegrable
      have hint_deriv : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, ρ τ) (ρ (U₀ z)) (U₀ z) :=
        intervalIntegral.integral_hasDerivAt_right hint
          (hρ_cont.stronglyMeasurableAtFilter isOpen_Ioo (U₀ z) hU0_Ioo)
          (hρ_cont.continuousAt (isOpen_Ioo.mem_nhds hU0_Ioo))
      have hcomp := hint_deriv.comp_hasFDerivAt z (hU₀_fderiv z hz)
      have hfun : (fun t ↦ ∫ τ in (0 : ℝ)..t, ρ τ) ∘ U₀ = s_loc := rfl
      rw [hfun] at hcomp
      have hρ_ne : ρ (U₀ z) ≠ 0 := (hρ_pos (U₀ z) hU0_Ioo).ne'
      convert hcomp using 1
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp [smul_eq_mul]
      field_simp [hρ_ne]
  have hs_loc_c1 : ContDiffOn ℝ 1 s_loc U :=
    contDiffOn_one_of_continuous_partials hU_open hp.continuousOn hq.continuousOn
      (fun z hz ↦ by
        have h := (hs_loc_fderiv z hz).comp_hasDerivAt z.1
          ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
        simpa [Function.comp_def] using h)
      (fun z hz ↦ by
        have h := (hs_loc_fderiv z hz).comp_hasDerivAt z.2
          ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
        simpa [Function.comp_def] using h)
  -- Step 8: Angle derivative along level curves of s_loc.
  refine ⟨U, hU_open, hz0_U, s_loc, hs_loc_c1, hs_loc_fderiv, ?_⟩
  intro γ r₀ l hγ_U hγ_deriv hγ_const
  have hI_inj : Set.InjOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, ρ τ) (Ioo (-r) r) := by
    have hstrict : StrictMonoOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, ρ τ) (Ioo (-r) r) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-r) r) ?_ ?_
      · intro t ht
        have hint : IntervalIntegrable ρ volume 0 t :=
          (hρ_cont.mono (uIcc_subset_Ioo' ⟨by linarith, by linarith⟩ ht)).intervalIntegrable
        exact (intervalIntegral.integral_hasDerivAt_right hint
          (hρ_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hρ_cont.continuousAt (isOpen_Ioo.mem_nhds ht))).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        have hint : IntervalIntegrable ρ volume 0 t :=
          (hρ_cont.mono (uIcc_subset_Ioo' ⟨by linarith, by linarith⟩ ht)).intervalIntegrable
        rw [(intervalIntegral.integral_hasDerivAt_right hint
          (hρ_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hρ_cont.continuousAt (isOpen_Ioo.mem_nhds ht))).deriv]
        exact hρ_pos t ht
    exact hstrict.injOn
  have hγ_ev_U : ∀ᶠ r in 𝓝 r₀, γ r ∈ U :=
    hγ_deriv.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hγ_U)
  let u₀_star : ℝ := U₀ (γ r₀)
  have hu₀_star_mem : (u₀_star, (γ r₀).2) ∈ U_φ := by
    have h1 := hU₀_mem (γ r₀) hγ_U
    have hpair : e_φ.symm (Ψ (γ r₀)) = (u₀_star, (γ r₀).2) :=
      Prod.ext rfl (hU₀_snd (γ r₀) hγ_U)
    rwa [hpair] at h1
  have hθ_ev : (θ ∘ γ) =ᶠ[𝓝 r₀] (fun r ↦ θ_uy (φ (u₀_star, (γ r).2), (γ r).2)) := by
    filter_upwards [hγ_ev_U, hγ_const] with r hrU hreq
    have hU0_eq : U₀ (γ r) = u₀_star :=
      hI_inj (hU₀_mem (γ r) hrU).1 (hU₀_mem (γ r₀) hγ_U).1 hreq
    have hpair_eq : e_φ.symm (Ψ (γ r)) = (u₀_star, (γ r).2) :=
      Prod.ext hU0_eq (hU₀_snd (γ r) hrU)
    have hφ_eq : (φ (u₀_star, (γ r).2), (γ r).2) = Ψ (γ r) := by
      rw [← hpair_eq]
      exact Prod.ext (hU₀_φ (γ r) hrU) rfl
    dsimp only [Function.comp_apply, θ_uy]
    rw [hφ_eq, ← he_coe, e.left_inv hrU.1]
  have hγ2_deriv : HasDerivAt (fun r ↦ (γ r).2) (l * p (γ r₀)) r₀ :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ r₀)).comp_hasDerivAt r₀ hγ_deriv
  have hchain := (hθT_dy (u₀_star, (γ r₀).2) hu₀_star_mem).comp r₀ hγ2_deriv
  have hpair0 : (φ (u₀_star, (γ r₀).2), (γ r₀).2) = Ψ (γ r₀) := by
    have h1 : e_φ.symm (Ψ (γ r₀)) = (u₀_star, (γ r₀).2) :=
      Prod.ext rfl (hU₀_snd (γ r₀) hγ_U)
    rw [← h1]
    exact Prod.ext (hU₀_φ (γ r₀) hγ_U) rfl
  have hG0 : G (φ (u₀_star, (γ r₀).2), (γ r₀).2) = g (γ r₀) / p (γ r₀) := by
    rw [hpair0]; dsimp only [G]; rw [← he_coe, e.left_inv hγ_U.1]
  have hp_ne : p (γ r₀) ≠ 0 := by
    have h1 := hγ_U.2.1.2.1
    rwa [← he_coe, e.left_inv hγ_U.1] at h1
  have hval : -G (φ (u₀_star, (γ r₀).2), (γ r₀).2) * (l * p (γ r₀)) = -l * g (γ r₀) := by
    rw [hG0]; field_simp [hp_ne]
  rw [hval] at hchain
  exact hchain.congr_of_eventuallyEq hθ_ev

/-- General local Hartman–Wintner theorem around any `z₀` where `p z₀ ≠ 0 ∨ q z₀ ≠ 0`. -/
private lemma hartman_wintner_local
    {p q θ g : ℝ × ℝ → ℝ} {z₀ : ℝ × ℝ}
    (hp : Continuous p) (hq : Continuous q) (hθ : Continuous θ) (hg : Continuous g)
    (hne : p z₀ ≠ 0 ∨ q z₀ ≠ 0)
    (hcos : ∀ a b c d,
      rectCirc (fun z ↦ p z * Real.cos (θ z)) (fun z ↦ q z * Real.cos (θ z)) a b c d =
        -∫ x in a..b, ∫ y in c..d, g (x, y) * Real.sin (θ (x, y)))
    (hsin : ∀ a b c d,
      rectCirc (fun z ↦ p z * Real.sin (θ z)) (fun z ↦ q z * Real.sin (θ z)) a b c d =
        ∫ x in a..b, ∫ y in c..d, g (x, y) * Real.cos (θ (x, y))) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧
      ∃ s_loc : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 s_loc U ∧
        (∀ z ∈ U, HasFDerivAt s_loc
          (p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z) ∧
        (∀ (γ : ℝ → ℝ × ℝ) (r₀ l : ℝ), γ r₀ ∈ U →
          HasDerivAt γ (-l * q (γ r₀), l * p (γ r₀)) r₀ →
          (∀ᶠ r in 𝓝 r₀, s_loc (γ r) = s_loc (γ r₀)) →
          HasDerivAt (θ ∘ γ) (-l * g (γ r₀)) r₀) := by
  -- Shift θ by θ₀ := θ z₀ so the shifted angle vanishes at z₀.
  let θ₀ : ℝ := θ z₀
  let θs : ℝ × ℝ → ℝ := fun z ↦ θ z - θ₀
  have hθs : Continuous θs := hθ.sub continuous_const
  have hθs0 : θs z₀ = 0 := sub_self _
  have hpc_cont : Continuous (fun z ↦ p z * Real.cos (θ z)) := hp.mul (Real.continuous_cos.comp hθ)
  have hqc_cont : Continuous (fun z ↦ q z * Real.cos (θ z)) := hq.mul (Real.continuous_cos.comp hθ)
  have hps_cont : Continuous (fun z ↦ p z * Real.sin (θ z)) := hp.mul (Real.continuous_sin.comp hθ)
  have hqs_cont : Continuous (fun z ↦ q z * Real.sin (θ z)) := hq.mul (Real.continuous_sin.comp hθ)
  have hgs_cont : Continuous (fun z ↦ g z * Real.sin (θ z)) := hg.mul (Real.continuous_sin.comp hθ)
  have hgc_cont : Continuous (fun z ↦ g z * Real.cos (θ z)) := hg.mul (Real.continuous_cos.comp hθ)
  have hcos_s : ∀ a b c d,
      rectCirc (fun z ↦ p z * Real.cos (θs z)) (fun z ↦ q z * Real.cos (θs z)) a b c d =
        -∫ x in a..b, ∫ y in c..d, g (x, y) * Real.sin (θs (x, y)) := fun a b c d ↦ by
    have hP : (fun z ↦ p z * Real.cos (θs z)) =
        (fun z ↦ Real.cos θ₀ * (p z * Real.cos (θ z)) + Real.sin θ₀ * (p z * Real.sin (θ z))) := by
      funext z; dsimp only [θs]; rw [Real.cos_sub]; ring
    have hQ : (fun z ↦ q z * Real.cos (θs z)) =
        (fun z ↦ Real.cos θ₀ * (q z * Real.cos (θ z)) + Real.sin θ₀ * (q z * Real.sin (θ z))) := by
      funext z; dsimp only [θs]; rw [Real.cos_sub]; ring
    rw [hP, hQ, rectCirc_linear_comb hpc_cont hqc_cont hps_cont hqs_cont, hcos, hsin]
    have hinner (x : ℝ) : (∫ y in c..d, g (x, y) * Real.sin (θs (x, y))) =
        Real.cos θ₀ * (∫ y in c..d, g (x, y) * Real.sin (θ (x, y))) -
          Real.sin θ₀ * (∫ y in c..d, g (x, y) * Real.cos (θ (x, y))) := by
      have hi1 : IntervalIntegrable (fun y ↦ Real.cos θ₀ * (g (x, y) * Real.sin (θ (x, y))))
          volume c d :=
        (continuous_const.mul (hgs_cont.comp (continuous_const.prodMk continuous_id))
          ).intervalIntegrable c d
      have hi2 : IntervalIntegrable (fun y ↦ Real.sin θ₀ * (g (x, y) * Real.cos (θ (x, y))))
          volume c d :=
        (continuous_const.mul (hgc_cont.comp (continuous_const.prodMk continuous_id))
          ).intervalIntegrable c d
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hi1 hi2]
      congr 1; funext y; dsimp only [θs]; rw [Real.sin_sub]; ring
    simp_rw [hinner]
    have hc1 : Continuous (fun x ↦ Real.cos θ₀ * ∫ y in c..d, g (x, y) * Real.sin (θ (x, y))) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgs_cont c d)
    have hc2 : Continuous (fun x ↦ Real.sin θ₀ * ∫ y in c..d, g (x, y) * Real.cos (θ (x, y))) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc_cont c d)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hsin_s : ∀ a b c d,
      rectCirc (fun z ↦ p z * Real.sin (θs z)) (fun z ↦ q z * Real.sin (θs z)) a b c d =
        ∫ x in a..b, ∫ y in c..d, g (x, y) * Real.cos (θs (x, y)) := fun a b c d ↦ by
    have hP : (fun z ↦ p z * Real.sin (θs z)) =
        (fun z ↦ (-Real.sin θ₀) * (p z * Real.cos (θ z)) +
          Real.cos θ₀ * (p z * Real.sin (θ z))) := by
      funext z; dsimp only [θs]; rw [Real.sin_sub]; ring
    have hQ : (fun z ↦ q z * Real.sin (θs z)) =
        (fun z ↦ (-Real.sin θ₀) * (q z * Real.cos (θ z)) +
          Real.cos θ₀ * (q z * Real.sin (θ z))) := by
      funext z; dsimp only [θs]; rw [Real.sin_sub]; ring
    rw [hP, hQ, rectCirc_linear_comb hpc_cont hqc_cont hps_cont hqs_cont, hcos, hsin]
    have hinner (x : ℝ) : (∫ y in c..d, g (x, y) * Real.cos (θs (x, y))) =
        Real.cos θ₀ * (∫ y in c..d, g (x, y) * Real.cos (θ (x, y))) +
          Real.sin θ₀ * (∫ y in c..d, g (x, y) * Real.sin (θ (x, y))) := by
      have hi1 : IntervalIntegrable (fun y ↦ Real.cos θ₀ * (g (x, y) * Real.cos (θ (x, y))))
          volume c d :=
        (continuous_const.mul (hgc_cont.comp (continuous_const.prodMk continuous_id))
          ).intervalIntegrable c d
      have hi2 : IntervalIntegrable (fun y ↦ Real.sin θ₀ * (g (x, y) * Real.sin (θ (x, y))))
          volume c d :=
        (continuous_const.mul (hgs_cont.comp (continuous_const.prodMk continuous_id))
          ).intervalIntegrable c d
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi1 hi2]
      congr 1; funext y; dsimp only [θs]; rw [Real.cos_sub]; ring
    simp_rw [hinner]
    have hc1 : Continuous (fun x ↦ Real.cos θ₀ * ∫ y in c..d, g (x, y) * Real.cos (θ (x, y))) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc_cont c d)
    have hc2 : Continuous (fun x ↦ Real.sin θ₀ * ∫ y in c..d, g (x, y) * Real.sin (θ (x, y))) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgs_cont c d)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rcases hne with hp0 | hq0
  · obtain ⟨U, hU, hz0, s_loc, hs_c1, hs_fd, hθ_der⟩ :=
      hartman_wintner_local_std hp hq hθs hg hθs0 hp0 hcos_s hsin_s
    refine ⟨U, hU, hz0, s_loc, hs_c1, hs_fd, fun γ r₀ l hγU hγd hγc ↦ ?_⟩
    have h1 := (hθ_der γ r₀ l hγU hγd hγc).add_const θ₀
    simpa [Function.comp_def, θs, sub_add_cancel] using h1
  · -- Swap coordinates (x, y) ↦ (y, x): (p, q, g) ↦ (q∘swap, p∘swap, -g∘swap).
    let p' : ℝ × ℝ → ℝ := fun z ↦ q (z.2, z.1)
    let q' : ℝ × ℝ → ℝ := fun z ↦ p (z.2, z.1)
    let θ' : ℝ × ℝ → ℝ := fun z ↦ θs (z.2, z.1)
    let g' : ℝ × ℝ → ℝ := fun z ↦ -g (z.2, z.1)
    have hp' : Continuous p' := hq.comp continuous_swap
    have hq' : Continuous q' := hp.comp continuous_swap
    have hθ' : Continuous θ' := hθs.comp continuous_swap
    have hg' : Continuous g' := (hg.comp continuous_swap).neg
    have hcos' : ∀ a b c d,
        rectCirc (fun z ↦ p' z * Real.cos (θ' z)) (fun z ↦ q' z * Real.cos (θ' z)) a b c d =
          -∫ x in a..b, ∫ y in c..d, g' (x, y) * Real.sin (θ' (x, y)) := fun a b c d ↦ by
      have hsw := rectCirc_swap (fun z ↦ p z * Real.cos (θs z))
        (fun z ↦ q z * Real.cos (θs z)) c d a b
      rw [hcos_s] at hsw
      have hswap_int := intervalIntegral_swap_continuous
        (f := fun z ↦ g z * Real.sin (θs z)) (hg.mul (Real.continuous_sin.comp hθs)) c d a b
      dsimp only [p', q', θ', g']
      rw [hsw, neg_neg, hswap_int]
      simp_rw [neg_mul, intervalIntegral.integral_neg, neg_neg]
    have hsin' : ∀ a b c d,
        rectCirc (fun z ↦ p' z * Real.sin (θ' z)) (fun z ↦ q' z * Real.sin (θ' z)) a b c d =
          ∫ x in a..b, ∫ y in c..d, g' (x, y) * Real.cos (θ' (x, y)) := fun a b c d ↦ by
      have hsw := rectCirc_swap (fun z ↦ p z * Real.sin (θs z))
        (fun z ↦ q z * Real.sin (θs z)) c d a b
      rw [hsin_s] at hsw
      have hswap_int := intervalIntegral_swap_continuous
        (f := fun z ↦ g z * Real.cos (θs z)) (hg.mul (Real.continuous_cos.comp hθs)) c d a b
      dsimp only [p', q', θ', g']
      rw [hsw, hswap_int]
      simp_rw [neg_mul, intervalIntegral.integral_neg]
    obtain ⟨U', hU', hz0', s_loc', hs_c1', hs_fd', hθ_der'⟩ :=
      hartman_wintner_local_std (z₀ := (z₀.2, z₀.1)) hp' hq' hθ' hg' hθs0 hq0 hcos' hsin'
    let U : Set (ℝ × ℝ) := Prod.swap ⁻¹' U'
    let s_loc : ℝ × ℝ → ℝ := fun z ↦ s_loc' (z.2, z.1)
    have hU_open : IsOpen U := hU'.preimage continuous_swap
    have hz0_U : z₀ ∈ U := hz0'
    have hs_c1 : ContDiffOn ℝ 1 s_loc U :=
      hs_c1'.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz ↦ hz)
    have hs_fd : ∀ z ∈ U, HasFDerivAt s_loc
        (p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      fun z hz ↦ by
        have hsw_fd : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.2, w.1))
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
          (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
        have hcomp := (hs_fd' (z.2, z.1) hz).comp z hsw_fd
        have hfun : (s_loc' ∘ fun w : ℝ × ℝ ↦ (w.2, w.1)) = s_loc := rfl
        rw [hfun] at hcomp
        convert hcomp using 1
        apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
        simp [p', q', add_comm]
    refine ⟨U, hU_open, hz0_U, s_loc, hs_c1, hs_fd, fun γ r₀ l hγU hγd hγc ↦ ?_⟩
    let γ' : ℝ → ℝ × ℝ := fun r ↦ ((γ r).2, (γ r).1)
    have hγ'd : HasDerivAt γ' (-(-l) * q' (γ' r₀), (-l) * p' (γ' r₀)) r₀ := by
      have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ r₀)).comp_hasDerivAt r₀ hγd).prodMk
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ r₀)).comp_hasDerivAt r₀ hγd)
      have hfun : (fun x ↦ ((Prod.snd ∘ γ) x, (Prod.fst ∘ γ) x)) = γ' := rfl
      rw [hfun] at h1
      simpa [p', q', γ'] using h1
    have h1 := (hθ_der' γ' r₀ (-l) hγU hγ'd hγc).add_const θ₀
    have hval : -(-l) * g' (γ' r₀) = -l * g (γ r₀) := by dsimp [g', γ']; ring
    rw [hval] at h1
    simpa [Function.comp_def, θ', γ', θs, sub_add_cancel] using h1

/-! ### 2. Global exactness by grid subdivision and main Hartman–Wintner theorem -/

/-- If `p dx + q dy` is locally exact around every point of `ℝ²`, its circulation vanishes on every
coordinate rectangle `[a, b] × [c, d]`. -/
private lemma rectCirc_eq_zero_of_local_exact {p q : ℝ × ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hloc : ∀ z₀ : ℝ × ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧
      ∃ s : ℝ × ℝ → ℝ, ∀ z ∈ U, HasFDerivAt s
        (p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (a b c d : ℝ) : rectCirc p q a b c d = 0 := by
  let K : Set (ℝ × ℝ) := uIcc a b ×ˢ uIcc c d
  have hK : IsCompact K := isCompact_uIcc.prod isCompact_uIcc
  choose U hU_open hz_in s hs_fd using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := U) hK hU_open
    (fun z _ ↦ mem_iUnion.mpr ⟨z, hz_in z⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (max |b - a| |d - c| / δ + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hnn : 0 ≤ max |b - a| |d - c| / δ := by positivity
    exact (add_pos_of_nonneg_of_pos hnn one_pos).trans hN
  have hcell_zero : ∀ i j : ℕ, i < N → j < N →
      let xL := a + (i : ℝ) / N * (b - a)
      let xR := a + ((i + 1 : ℕ) : ℝ) / N * (b - a)
      let yB := c + (j : ℝ) / N * (d - c)
      let yT := c + ((j + 1 : ℕ) : ℝ) / N * (d - c)
      rectCirc p q xL xR yB yT = 0 := fun i j hi hj ↦ by
    intro xL xR yB yT
    have hi_le : (i : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hi.le)
    have hi1_le : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hi)
    have hj_le : (j : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj.le)
    have hj1_le : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj)
    have hmem_seg : ∀ {u v t : ℝ}, 0 ≤ t → t ≤ 1 → u + t * (v - u) ∈ uIcc u v :=
      fun {u v t} ht0 ht1 ↦ by
        rw [Set.mem_uIcc]
        rcases le_total u v with h | h
        · left; exact ⟨by nlinarith only [ht0, ht1, h], by nlinarith only [ht0, ht1, h]⟩
        · right; exact ⟨by nlinarith only [ht0, ht1, h], by nlinarith only [ht0, ht1, h]⟩
    have hcorner : (xL, yB) ∈ K :=
      ⟨hmem_seg (by positivity) hi_le, hmem_seg (by positivity) hj_le⟩
    obtain ⟨z₀, hball_sub⟩ := hleb (xL, yB) hcorner
    have hdx : |xR - xL| < δ := by
      have h1 : xR - xL = (b - a) / N := by
        dsimp only [xR, xL]; push_cast; field_simp [hN_pos.ne']; ring
      rw [h1, abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
      have h2 : |b - a| / δ < (N : ℝ) :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left _ _) hδ.le)
          ((lt_add_one _).trans hN)
      rwa [div_lt_iff₀ hδ, mul_comm] at h2
    have hdy : |yT - yB| < δ := by
      have h1 : yT - yB = (d - c) / N := by
        dsimp only [yT, yB]; push_cast; field_simp [hN_pos.ne']; ring
      rw [h1, abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
      have h2 : |d - c| / δ < (N : ℝ) :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_right _ _) hδ.le)
          ((lt_add_one _).trans hN)
      rwa [div_lt_iff₀ hδ, mul_comm] at h2
    have hcell_in_U : ∀ x ∈ uIcc xL xR, ∀ y ∈ uIcc yB yT, (x, y) ∈ U z₀ := fun x hx y hy ↦ by
      apply hball_sub
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |x - xL| ≤ |xR - xL| := by
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          exact sub_le_sub_right h2 xL
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          exact neg_le_neg (sub_le_sub_right h1 xL)
      have h2 : |y - yB| ≤ |yT - yB| := by
        rw [Set.mem_uIcc] at hy
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          exact sub_le_sub_right h2 yB
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          exact neg_le_neg (sub_le_sub_right h1 yB)
      exact max_lt (h1.trans_lt hdx) (h2.trans_lt hdy)
    have hx_int (y : ℝ) (hy : y ∈ uIcc yB yT) :
        (∫ x in xL..xR, p (x, y)) = s z₀ (xR, y) - s z₀ (xL, y) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ s z₀ (x, y))
      · intro x hx
        have h1 := (hs_fd z₀ (x, y) (hcell_in_U x hx y hy)).comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
        simpa [Function.comp_def] using h1
      · exact (hp.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hy_int (x : ℝ) (hx : x ∈ uIcc xL xR) :
        (∫ y in yB..yT, q (x, y)) = s z₀ (x, yT) - s z₀ (x, yB) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ s z₀ (x, y))
      · intro y hy
        have h1 := (hs_fd z₀ (x, y) (hcell_in_U x hx y hy)).comp_hasDerivAt y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
        simpa [Function.comp_def] using h1
      · exact (hq.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [rectCirc_def, hx_int yB left_mem_uIcc, hx_int yT right_mem_uIcc,
      hy_int xR right_mem_uIcc, hy_int xL left_mem_uIcc]
    ring
  -- Sum over j = 0..N-1 for each column i, then sum over i = 0..N-1.
  have hcol : ∀ i < N, ∀ m ≤ N,
      rectCirc p q (a + (i : ℝ) / N * (b - a)) (a + ((i + 1 : ℕ) : ℝ) / N * (b - a))
        c (c + (m : ℝ) / N * (d - c)) = 0 := fun i hi m ↦ by
    induction m with
    | zero =>
      intro _; simp [rectCirc_def]
    | succ k ih =>
      intro hk
      rw [← rectCirc_add_vert hq _ _ c (c + (k : ℝ) / N * (d - c)) _,
        ih (Nat.le_of_succ_le hk), hcell_zero i k hi hk, add_zero]
  have hrow : ∀ m ≤ N, rectCirc p q a (a + (m : ℝ) / N * (b - a)) c d = 0 := fun m ↦ by
    induction m with
    | zero =>
      intro _; simp [rectCirc_def]
    | succ k ih =>
      intro hk
      have hcol_k := hcol k hk N le_rfl
      rw [div_self hN_pos.ne', one_mul, add_sub_cancel] at hcol_k
      rw [← rectCirc_add_horiz hp a (a + (k : ℝ) / N * (b - a)) _ c d,
        ih (Nat.le_of_succ_le hk), hcol_k, add_zero]
  have hfull := hrow N le_rfl
  rwa [div_self hN_pos.ne', one_mul, add_sub_cancel] at hfull

/-- **Hartman–Wintner Global Exactness and Angle-Derivative Theorem**:
Given continuous `p, q, θ, g : ℝ × ℝ → ℝ` with `∀ z, p z ≠ 0 ∨ q z ≠ 0` satisfying the integral
Pfaffian curl relations on all coordinate rectangles, there exists a global `C¹` potential
`s : ℝ × ℝ → ℝ` with `ds = p dx + q dy` such that along every level curve `γ` of `s` with
`γ'(r₀) = (-l q (γ r₀), l p (γ r₀))`, the angle `θ ∘ γ` has derivative `-l g (γ r₀)` at `r₀`. -/
theorem exists_contDiff_one_potential_and_angle_deriv
    {p q θ g : ℝ × ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hθ : Continuous θ) (hg : Continuous g)
    (hne : ∀ z, p z ≠ 0 ∨ q z ≠ 0)
    (hcos : ∀ a b c d,
      rectCirc (fun z ↦ p z * Real.cos (θ z)) (fun z ↦ q z * Real.cos (θ z)) a b c d =
        -∫ x in a..b, ∫ y in c..d, g (x, y) * Real.sin (θ (x, y)))
    (hsin : ∀ a b c d,
      rectCirc (fun z ↦ p z * Real.sin (θ z)) (fun z ↦ q z * Real.sin (θ z)) a b c d =
        ∫ x in a..b, ∫ y in c..d, g (x, y) * Real.cos (θ (x, y))) :
    ∃ s : ℝ × ℝ → ℝ, ContDiff ℝ 1 s ∧
      (∀ z, HasFDerivAt s
        (p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z) ∧
      (∀ (γ : ℝ → ℝ × ℝ) (r₀ l : ℝ),
        HasDerivAt γ (-l * q (γ r₀), l * p (γ r₀)) r₀ →
        (∀ᶠ r in 𝓝 r₀, s (γ r) = s (γ r₀)) →
        HasDerivAt (θ ∘ γ) (-l * g (γ r₀)) r₀) := by
  have hcirc0 : ∀ a b c d, rectCirc p q a b c d = 0 :=
    rectCirc_eq_zero_of_local_exact hp hq fun z₀ ↦ by
      obtain ⟨U, hU, hz0, s_loc, _, hs_fd, _⟩ :=
        hartman_wintner_local hp hq hθ hg (hne z₀) hcos hsin
      exact ⟨U, hU, hz0, s_loc, hs_fd⟩
  let s : ℝ × ℝ → ℝ := fun z ↦ (∫ r in (0 : ℝ)..z.1, p (r, z.2)) + ∫ t in (0 : ℝ)..z.2, q (0, t)
  have hs₁ : ∀ z : ℝ × ℝ, HasDerivAt (fun x ↦ s (x, z.2)) (p z) z.1 := fun z ↦ by
    have hc : Continuous (fun r : ℝ ↦ p (r, z.2)) :=
      hp.comp (continuous_id.prodMk continuous_const)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z.1)
      (hc.stronglyMeasurableAtFilter volume (𝓝 z.1)) hc.continuousAt).add_const
      (∫ t in (0 : ℝ)..z.2, q (0, t))
  have hs₂ : ∀ z : ℝ × ℝ, HasDerivAt (fun y ↦ s (z.1, y)) (q z) z.2 := fun z ↦ by
    have heq : ∀ y : ℝ, s (z.1, y) = (∫ r in (0 : ℝ)..z.1, p (r, 0)) + ∫ t in (0 : ℝ)..y, q (z.1, t)
        := fun y ↦ by
      have hc := hcirc0 0 z.1 0 y
      rw [rectCirc_def] at hc
      dsimp only [s]; linarith
    have hc : Continuous (fun t : ℝ ↦ q (z.1, t)) :=
      hq.comp (continuous_const.prodMk continuous_id)
    have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z.2)
      (hc.stronglyMeasurableAtFilter volume (𝓝 z.2)) hc.continuousAt).const_add
      (∫ r in (0 : ℝ)..z.1, p (r, 0))
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  have hs_fd : ∀ z : ℝ × ℝ, HasFDerivAt s
      (p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := fun z ↦
    hasFDerivAt_of_continuous_partials isOpen_univ hp.continuousOn hq.continuousOn
      (fun w _ ↦ hs₁ w) (fun w _ ↦ hs₂ w) (mem_univ z)
  have hs_c1 : ContDiff ℝ 1 s := contDiffOn_univ.mp
    (contDiffOn_one_of_continuous_partials isOpen_univ hp.continuousOn hq.continuousOn
      (fun w _ ↦ hs₁ w) (fun w _ ↦ hs₂ w))
  refine ⟨s, hs_c1, hs_fd, fun γ r₀ l hγd hγc ↦ ?_⟩
  obtain ⟨U, hU, hγU, s_loc, _, hs_loc_fd, hθ_der⟩ :=
    hartman_wintner_local hp hq hθ hg (hne (γ r₀)) hcos hsin
  obtain ⟨δ, hδ, hball_U⟩ := Metric.isOpen_iff.mp hU (γ r₀) hγU
  have hdiff_const : ∀ z ∈ ball (γ r₀) δ, s z - s_loc z = s (γ r₀) - s_loc (γ r₀) := fun z hz ↦
    (convex_ball (γ r₀) δ).is_const_of_fderivWithin_eq_zero (f := s - s_loc)
      (fun w hw ↦
        ((hs_fd w).sub (hs_loc_fd w (hball_U hw))).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by
        have h0 : HasFDerivAt (s - s_loc) (0 : (ℝ × ℝ) →L[ℝ] ℝ) w := by
          simpa using (hs_fd w).sub (hs_loc_fd w (hball_U hw))
        rw [h0.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw)])
      hz (mem_ball_self hδ)
  have hγ_loc_const : ∀ᶠ r in 𝓝 r₀, s_loc (γ r) = s_loc (γ r₀) := by
    have hball_ev : ∀ᶠ r in 𝓝 r₀, γ r ∈ ball (γ r₀) δ :=
      hγd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)
    filter_upwards [hball_ev, hγc] with r hrB hreq
    linarith [hdiff_const (γ r) hrB]
  exact hθ_der γ r₀ l hγU hγd hγ_loc_const

example :
    ∃ s : ℝ × ℝ → ℝ, ContDiff ℝ 1 s ∧
      (∀ z, HasFDerivAt s
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z) ∧
      (∀ (γ : ℝ → ℝ × ℝ) (r₀ l : ℝ),
        HasDerivAt γ (-l * 0, l * 1) r₀ →
        (∀ᶠ r in 𝓝 r₀, s (γ r) = s (γ r₀)) →
        HasDerivAt ((fun z : ℝ × ℝ ↦ z.2) ∘ γ) (-l * -1) r₀) := by
  refine exists_contDiff_one_potential_and_angle_deriv
    (p := fun _ ↦ 1) (q := fun _ ↦ 0) (θ := fun z ↦ z.2) (g := fun _ ↦ -1)
    continuous_const continuous_const continuous_snd continuous_const
    (fun _ ↦ Or.inl one_ne_zero) ?_ ?_
  · intro a b c d
    have hy : (∫ y in c..d, (-1 : ℝ) * Real.sin y) = Real.cos d - Real.cos c := by
      have hi : IntervalIntegrable (fun y ↦ (-1 : ℝ) * Real.sin y) volume c d :=
        (continuous_const.mul Real.continuous_sin).intervalIntegrable c d
      have hd : ∀ y ∈ uIcc c d, HasDerivAt Real.cos ((-1 : ℝ) * Real.sin y) y :=
        fun y _ ↦ by simpa only [neg_one_mul] using Real.hasDerivAt_cos y
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    simp only [rectCirc_def, one_mul, zero_mul, intervalIntegral.integral_zero,
      intervalIntegral.integral_const, smul_eq_mul, hy]
    ring
  · intro a b c d
    have hy : (∫ y in c..d, (-1 : ℝ) * Real.cos y) = Real.sin c - Real.sin d := by
      have hi : IntervalIntegrable (fun y ↦ (-1 : ℝ) * Real.cos y) volume c d :=
        (continuous_const.mul Real.continuous_cos).intervalIntegrable c d
      have hd : ∀ y ∈ uIcc c d,
          HasDerivAt (fun t ↦ -Real.sin t) ((-1 : ℝ) * Real.cos y) y :=
        fun y _ ↦ by simpa only [neg_one_mul] using (Real.hasDerivAt_sin y).fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      ring
    simp only [rectCirc_def, one_mul, zero_mul, intervalIntegral.integral_zero,
      intervalIntegral.integral_const, smul_eq_mul, hy]
    ring

end PaperLib.Geometry.Riemannian

end
