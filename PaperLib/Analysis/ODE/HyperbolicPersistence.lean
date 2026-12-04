/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Persistence of Hyperbolic Equilibria

This module develops Coppel–Palmer persistence of bounded hyperbolic trajectories for nonautonomous
perturbations `x'(t) = f (x t) + ε • g (x t) t` in real Banach spaces `E`, built on
`PaperLib.Analysis.ODE.HyperbolicLinear` and `TauCeti.Analysis.ODE.GreenIntegral`.

## Main declarations

* `ODE.exists_lipschitzOnWith_nonlin`, `ODE.existsUnique_retracted_green_fixedPt`: local small
  Lipschitz bound for the nonlinear remainder at a `C¹` equilibrium and Banach fixed-point solver
  for retracted Green-integral equations.
* `ODE.existsUnique_perturbedHyperbolicTrajectory_of_dichotomy`,
  `ODE.existsUnique_perturbedHyperbolicTrajectory`: Coppel–Palmer persistence and uniqueness in a
  closed ball of a bounded perturbed trajectory `a_ε` with `‖a_ε t - a‖ ≤ C * |ε|` around a
  hyperbolic equilibrium `a` (`f a = 0`, `HasFDerivAt f A a`, `ContDiffAt ℝ 1 f a`).
* `ODE.saddleMatrix_isSpectrallyHyperbolic`, `ODE.exists_saddlePersistence_witness`,
  `ODE.not_exists_bdd_sol_zero_linear_const_forcing`:
  concrete 2D saddle non-vacuity witness (with periodic forcing) and degenerate-linearization
  sharpness counterexample.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric NormedSpace Real Set Topology
open scoped BoundedContinuousFunction InnerProductSpace NNReal

namespace ODE

/-! ### 1. Local Nonlinear Remainder and Retracted Contraction Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exists_lipschitzOnWith_nonlin {a : E} {A : E →L[ℝ] E} {f : E → E}
    (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a) {η : ℝ≥0} (hη : 0 < η) :
    ∃ r_N > 0, LipschitzOnWith η (fun z ↦ f (a + z) - A z) (closedBall (0 : E) r_N) := by
  have hadd : HasFDerivAt (fun z : E ↦ a + z) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).const_add a
  rw [← add_zero a] at hf_diff hf_c1
  have hshift_diff : HasFDerivAt (fun z ↦ f (a + z)) A 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hf_diff.comp 0 hadd
  have hshift_c1 : ContDiffAt ℝ 1 (fun z ↦ f (a + z)) 0 :=
    hf_c1.comp 0 (contDiff_const.add contDiff_id).contDiffAt
  have hN_diff : HasFDerivAt (fun z ↦ f (a + z) - A z) (0 : E →L[ℝ] E) 0 := by
    convert hshift_diff.sub A.hasFDerivAt
    exact (sub_self A).symm
  have hN_c1 : ContDiffAt ℝ 1 (fun z ↦ f (a + z) - A z) 0 := hshift_c1.sub A.contDiff.contDiffAt
  have hN_strict := hN_c1.hasStrictFDerivAt hN_diff one_ne_zero
  obtain ⟨s, hs_mem, hs_lip⟩ :=
    hN_strict.exists_lipschitzOnWith_of_nnNorm_lt η (by simpa only [nnNorm_zero] using hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs_mem
  refine ⟨δ / 2, half_pos hδ, hs_lip.mono (fun z hz ↦ hball ?_)⟩
  rw [mem_ball_zero_iff]
  exact (mem_closedBall_zero_iff.1 hz).trans_lt (half_lt_self hδ)

lemma existsUnique_retracted_green_fixedPt [CompleteSpace E]
    {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {r_ret η ε M_g L_g_nn : ℝ} (hr_ret : 0 < r_ret)
    (hη_nn : 0 ≤ η) (hMg_nn : 0 ≤ M_g) (hLg_nn : 0 ≤ L_g_nn)
    (hη_bd : η ≤ (α : ℝ) / (16 * ((K : ℝ) + 1)))
    (hε_lg : |ε| * L_g_nn ≤ (α : ℝ) / (16 * ((K : ℝ) + 1)))
    {Ψ G : ℝ → E → E}
    (hΨ_zero : ∀ s : ℝ, Ψ s 0 = 0)
    (hΨ_cont : ∀ u : ℝ →ᵇ E, Continuous fun s ↦ Ψ s (TauCeti.radialRetraction r_ret (u s)))
    (hΨ_lip : ∀ s : ℝ, ∀ z ∈ closedBall 0 r_ret, ∀ z' ∈ closedBall 0 r_ret,
      ‖Ψ s z - Ψ s z'‖ ≤ η * ‖z - z'‖)
    (hG_cont : ∀ u : ℝ →ᵇ E, Continuous fun s ↦ G s (TauCeti.radialRetraction r_ret (u s)))
    (hG_bdd : ∀ s : ℝ, ∀ z ∈ closedBall 0 r_ret, ‖G s z‖ ≤ M_g)
    (hG_lip : ∀ s : ℝ, ∀ z ∈ closedBall 0 r_ret, ∀ z' ∈ closedBall 0 r_ret,
      ‖G s z - G s z'‖ ≤ L_g_nn * ‖z - z'‖) :
    let F : (ℝ →ᵇ E) → ℝ → E := fun u s ↦
      Ψ s (TauCeti.radialRetraction r_ret (u s)) + ε • G s (TauCeti.radialRetraction r_ret (u s))
    ∃ u_star : ℝ →ᵇ E,
      (∀ t : ℝ, u_star t = A.greenIntegral P (F u_star) t) ∧
      (∀ u : ℝ →ᵇ E, Continuous (F u)) ∧
      (∀ u : ℝ →ᵇ E, ∀ s : ℝ, ‖F u s‖ ≤ η * r_ret + |ε| * M_g) ∧
      ‖u_star‖ ≤ (4 * ((K : ℝ) + 1) * (M_g + 1) / (α : ℝ)) * |ε| ∧
      (∀ v : ℝ →ᵇ E, (∀ t : ℝ, v t = A.greenIntegral P (F v) t) → v = u_star) := by
  intro F
  let ret : E → E := TauCeti.radialRetraction r_ret
  have hret_lip : LipschitzWith 2 ret := TauCeti.lipschitzWith_radialRetraction hr_ret.le
  have hret_mem (z : E) : ret z ∈ closedBall 0 r_ret :=
    TauCeti.radialRetraction_mem_closedBall hr_ret.le z
  have hret_norm (z : E) : ‖ret z‖ ≤ r_ret := mem_closedBall_zero_iff.1 (hret_mem z)
  have hF_cont (u : ℝ →ᵇ E) : Continuous (F u) :=
    (hΨ_cont u).add (continuous_const.smul (hG_cont u))
  have hF_bdd (u : ℝ →ᵇ E) (s : ℝ) : ‖F u s‖ ≤ η * r_ret + |ε| * M_g := by
    have h1 : ‖Ψ s (ret (u s))‖ ≤ η * r_ret := by
      have hlip := hΨ_lip s (ret (u s)) (hret_mem (u s)) 0 (mem_closedBall_self hr_ret.le)
      rw [hΨ_zero s, sub_zero, sub_zero] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (hret_norm (u s)) hη_nn)
    have h2 : ‖ε • G s (ret (u s))‖ ≤ |ε| * M_g := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hG_bdd s _ (hret_mem (u s))) (abs_nonneg ε)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hF0_bdd (s : ℝ) : ‖F 0 s‖ ≤ |ε| * M_g := by
    have hret0 : ret ((0 : ℝ →ᵇ E) s) = 0 := TauCeti.radialRetraction_of_norm_eq_zero norm_zero
    simp only [F, ret, hret0, hΨ_zero, zero_add, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hG_bdd s 0 (mem_closedBall_self hr_ret.le)) (abs_nonneg ε)
  have hcoeff : (2 * (K : ℝ) / (α : ℝ)) * (2 * (η + |ε| * L_g_nn)) ≤ 1 / 2 := by
    have hα_pos : (0 : ℝ) < α := hα
    have hsum : η + |ε| * L_g_nn ≤ (α : ℝ) / (8 * ((K : ℝ) + 1)) := by
      have h1 : (α : ℝ) / (16 * ((K : ℝ) + 1)) + (α : ℝ) / (16 * ((K : ℝ) + 1)) =
          (α : ℝ) / (8 * ((K : ℝ) + 1)) := by field_simp; ring
      linarith
    calc (2 * (K : ℝ) / (α : ℝ)) * (2 * (η + |ε| * L_g_nn))
        ≤ (2 * (K : ℝ) / (α : ℝ)) * (2 * ((α : ℝ) / (8 * ((K : ℝ) + 1)))) := by gcongr
      _ = (K : ℝ) / (2 * ((K : ℝ) + 1)) := by field_simp [hα_pos.ne']; ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [K.coe_nonneg]
  let T : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun u ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (A.greenIntegral P (F u))
      (A.continuous_greenIntegral hs hu hα (hF_cont u) (hF_bdd u))
      ((2 * (K : ℝ) / (α : ℝ)) * (η * r_ret + |ε| * M_g))
      (norm_greenIntegral_le hs hu hα (hF_bdd u))
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
      BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    have hsub : T u t - T v t = A.greenIntegral P (fun s ↦ F u s - F v s) t := by
      change A.greenIntegral P (F u) t - A.greenIntegral P (F v) t = _
      exact (A.greenIntegral_sub hs hu hα (hF_cont u) (hF_bdd u) (hF_cont v) (hF_bdd v) t).symm
    rw [dist_eq_norm, hsub]
    have hF_lip (s : ℝ) : ‖F u s - F v s‖ ≤ (2 * (η + |ε| * L_g_nn)) * dist u v := by
      have h1 : ‖Ψ s (ret (u s)) - Ψ s (ret (v s))‖ ≤ η * ‖ret (u s) - ret (v s)‖ :=
        hΨ_lip s _ (hret_mem (u s)) _ (hret_mem (v s))
      have h2 : ‖ε • G s (ret (u s)) - ε • G s (ret (v s))‖ ≤
          (|ε| * L_g_nn) * ‖ret (u s) - ret (v s)‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hG_lip s _ (hret_mem (u s)) _ (hret_mem (v s))) (abs_nonneg ε)
      have hret_uv : ‖ret (u s) - ret (v s)‖ ≤ 2 * dist u v := by
        have hd := hret_lip.dist_le_mul (u s) (v s)
        rw [dist_eq_norm, NNReal.coe_ofNat] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left
          (BoundedContinuousFunction.dist_coe_le_dist s) (by norm_num))
      have hre : F u s - F v s = (Ψ s (ret (u s)) - Ψ s (ret (v s))) +
          (ε • G s (ret (u s)) - ε • G s (ret (v s))) := by dsimp only [F, ret]; abel
      calc ‖F u s - F v s‖
          ≤ ‖Ψ s (ret (u s)) - Ψ s (ret (v s))‖ +
              ‖ε • G s (ret (u s)) - ε • G s (ret (v s))‖ := hre ▸ norm_add_le _ _
        _ ≤ (η + |ε| * L_g_nn) * ‖ret (u s) - ret (v s)‖ := by linarith
        _ ≤ (η + |ε| * L_g_nn) * (2 * dist u v) :=
            mul_le_mul_of_nonneg_left hret_uv (by positivity)
        _ = (2 * (η + |ε| * L_g_nn)) * dist u v := by ring
    exact (norm_greenIntegral_le hs hu hα hF_lip t).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff dist_nonneg)
  let u_star : ℝ →ᵇ E := hT_contr.fixedPoint T
  have hT0_norm : ‖T 0‖ ≤ (2 * (K : ℝ) / (α : ℝ)) * (|ε| * M_g) := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    exact fun t ↦ norm_greenIntegral_le hs hu hα hF0_bdd t
  have hu_bd : ‖u_star‖ ≤ (4 * ((K : ℝ) + 1) * (M_g + 1) / (α : ℝ)) * |ε| := by
    have hdist := hT_contr.dist_fixedPoint_le (0 : ℝ →ᵇ E)
    rw [dist_zero_left, dist_zero_left, show (1 - ((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 by norm_num,
      div_div_eq_mul_div, div_one] at hdist
    have h0 : ‖u_star‖ ≤ (4 * (K : ℝ) * M_g / (α : ℝ)) * |ε| := by
      calc ‖u_star‖ ≤ ‖T 0‖ * 2 := hdist
        _ ≤ ((2 * (K : ℝ) / (α : ℝ)) * (|ε| * M_g)) * 2 := by linarith
        _ = (4 * (K : ℝ) * M_g / (α : ℝ)) * |ε| := by ring
    refine h0.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg ε))
    gcongr <;> linarith [K.coe_nonneg]
  refine ⟨u_star, fun t ↦ congrArg (fun w : ℝ →ᵇ E ↦ w t) hT_contr.fixedPoint_isFixedPt.symm,
    hF_cont, hF_bdd, hu_bd, fun v hv ↦ hT_contr.fixedPoint_unique ?_⟩
  ext t
  exact (hv t).symm

end Helpers

/-! ### 2. Coppel–Palmer Persistence of Hyperbolic Equilibria -/

section Persistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Coppel–Palmer persistence of hyperbolic equilibria (exponential-dichotomy form).**
Let `a` be an equilibrium of `f` (`f a = 0`) whose derivative `A = Df(a)` satisfies an exponential
dichotomy with commuting projection `P`, and suppose `f` is `C¹` at `a`. For any forcing `g` that
is continuous, bounded, and uniformly Lipschitz in `x` on `closedBall a r₀ ×ˢ univ`, there exist
`ε₀ > 0`, `r ∈ (0, r₀]`, and `C > 0` such that whenever `|ε| ≤ ε₀`, the perturbed system
`x'(t) = f (x t) + ε • g (x t) t` admits a unique global solution `a_ε` remaining in
`closedBall a r`; moreover `‖a_ε t - a‖ ≤ C * |ε|` for all `t` (and `a_0 = fun _ ↦ a`). -/
theorem existsUnique_perturbedHyperbolicTrajectory_of_dichotomy
    {a : E} {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P)
    {f : E → E} (fa : f a = 0) (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {r₀ M_g L_g : ℝ} (hr₀ : 0 < r₀)
    (hg_cont : ContinuousOn (Function.uncurry g) (closedBall a r₀ ×ˢ univ))
    (hg_bdd : ∀ x ∈ closedBall a r₀, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ t : ℝ, ∀ x ∈ closedBall a r₀, ∀ y ∈ closedBall a r₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r > 0, ∃ C > 0, r ≤ r₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        (∃! a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r) ∧
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t)) ∧
        (∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ C * |ε|) ∧ (ε = 0 → a_ε = fun _ ↦ a)) := by
  let N : E → E := fun z ↦ f (a + z) - A z
  have hN0 : N 0 = 0 := by simp [N, fa]
  have hMg_nn : 0 ≤ M_g := (norm_nonneg (g a 0)).trans (hg_bdd a (mem_closedBall_self hr₀.le) 0)
  let L_g_nn : ℝ := max L_g 0
  have hLg_nn : 0 ≤ L_g_nn := le_max_right _ _
  let η : ℝ≥0 := ⟨(α : ℝ) / (16 * ((K : ℝ) + 1)), by positivity⟩
  have hη : 0 < η := by change (0 : ℝ) < (α : ℝ) / (16 * ((K : ℝ) + 1)); positivity
  obtain ⟨r_N, hr_N, hN_lip⟩ := exists_lipschitzOnWith_nonlin hf_diff hf_c1 hη
  let r : ℝ := min r_N r₀
  have hr : 0 < r := lt_min hr_N hr₀
  have hr_le_0 : r ≤ r₀ := min_le_right _ _
  have hN_lip_r : LipschitzOnWith η N (closedBall 0 r) :=
    hN_lip.mono (closedBall_subset_closedBall (min_le_left _ _))
  let C : ℝ := 4 * ((K : ℝ) + 1) * (M_g + 1) / (α : ℝ)
  have hC : 0 < C := by positivity
  let ε₀ : ℝ := min (r / C) ((α : ℝ) / (16 * ((K : ℝ) + 1) * (L_g_nn + 1)))
  have hε₀ : 0 < ε₀ := lt_min (div_pos hr hC) (by positivity)
  refine ⟨ε₀, hε₀, r, hr, C, hC, hr_le_0, fun ε hε ↦ ?_⟩
  let ret : E → E := TauCeti.radialRetraction r
  have hret_lip : LipschitzWith 2 ret := TauCeti.lipschitzWith_radialRetraction hr.le
  have hret_mem (z : E) : ret z ∈ closedBall 0 r := TauCeti.radialRetraction_mem_closedBall hr.le z
  have hadd_mem (z : E) : a + ret z ∈ closedBall a r₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.1 (hret_mem z)).trans hr_le_0
  have hε_lg : |ε| * L_g_nn ≤ (α : ℝ) / (16 * ((K : ℝ) + 1)) := by
    have hε1 : |ε| ≤ (α : ℝ) / (16 * ((K : ℝ) + 1) * (L_g_nn + 1)) := hε.trans (min_le_right _ _)
    have hne : L_g_nn + 1 ≠ 0 := by linarith
    calc |ε| * L_g_nn
        ≤ ((α : ℝ) / (16 * ((K : ℝ) + 1) * (L_g_nn + 1))) * (L_g_nn + 1) :=
          mul_le_mul hε1 (le_add_of_nonneg_right zero_le_one) hLg_nn (by positivity)
      _ = (α : ℝ) / (16 * ((K : ℝ) + 1)) := by field_simp [hne]
  obtain ⟨u_star, hu_fp, hF_cont, hF_bdd, hu_star_bound, hu_uniq⟩ :=
    existsUnique_retracted_green_fixedPt hs hu hα hr η.coe_nonneg hMg_nn hLg_nn le_rfl hε_lg
      (Ψ := fun _ z ↦ N z) (G := fun s z ↦ g (a + z) s)
      (fun _ ↦ hN0)
      (fun u ↦ hN_lip_r.continuousOn.comp_continuous (hret_lip.continuous.comp u.continuous)
        fun s ↦ hret_mem (u s))
      (fun _ z hz z' hz' ↦ hN_lip_r.norm_sub_le hz hz')
      (fun u ↦ hg_cont.comp_continuous
        ((continuous_const.add (hret_lip.continuous.comp u.continuous)).prodMk continuous_id)
        fun s ↦ ⟨hadd_mem (u s), mem_univ _⟩)
      (fun s z hz ↦ hg_bdd (a + z) (by simpa [mem_closedBall, dist_eq_norm] using
        (mem_closedBall_zero_iff.1 hz).trans hr_le_0) s)
      (fun s z hz z' hz' ↦ by
        have hz0 : a + z ∈ closedBall a r₀ := by
          simpa [mem_closedBall, dist_eq_norm] using (mem_closedBall_zero_iff.1 hz).trans hr_le_0
        have hz0' : a + z' ∈ closedBall a r₀ := by
          simpa [mem_closedBall, dist_eq_norm] using (mem_closedBall_zero_iff.1 hz').trans hr_le_0
        have hgl := hg_lip s (a + z) hz0 (a + z') hz0'
        rw [add_sub_add_left_eq_sub] at hgl
        exact hgl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  let F : (ℝ →ᵇ E) → ℝ → E := fun u s ↦ N (ret (u s)) + ε • g (a + ret (u s)) s
  have hu_star_r (t : ℝ) : ‖u_star t‖ ≤ r := by
    have hε_r : C * |ε| ≤ r := by
      calc C * |ε| ≤ C * (r / C) := mul_le_mul_of_nonneg_left (hε.trans (min_le_left _ _)) hC.le
        _ = r := mul_div_cancel₀ r hC.ne'
    exact (u_star.norm_coe_le_norm t).trans (hu_star_bound.trans hε_r)
  have hu_deriv (t : ℝ) :
      HasDerivAt (fun s ↦ a + u_star s) (f (a + u_star t) + ε • g (a + u_star t) t) t := by
    have hu_eq : (u_star : ℝ → E) = A.greenIntegral P (F u_star) := funext hu_fp
    have hderiv := A.hasDerivAt_greenIntegral hs hu hα (hF_cont u_star) (hF_bdd u_star) t
    rw [← hu_eq] at hderiv
    have hretu : ret (u_star t) = u_star t := TauCeti.radialRetraction_of_norm_le (hu_star_r t)
    have hrhs : A (u_star t) + F u_star t = f (a + u_star t) + ε • g (a + u_star t) t := by
      simp only [F, N, hretu]; abel
    rw [hrhs] at hderiv
    have hadd : HasDerivAt (fun s ↦ a + u_star s)
        (0 + (f (a + u_star t) + ε • g (a + u_star t) t)) t :=
      (hasDerivAt_const t a).add hderiv
    rwa [zero_add] at hadd
  have huniq : ∀ b_ε : ℝ → E, (∀ t, ‖b_ε t - a‖ ≤ r) →
      (∀ t, HasDerivAt b_ε (f (b_ε t) + ε • g (b_ε t) t) t) → b_ε = fun t ↦ a + u_star t := by
    intro b_ε hb_r hb_deriv
    let v_fun : ℝ → E := fun t ↦ b_ε t - a
    have hv_cont : Continuous v_fun :=
      continuous_iff_continuousAt.2 fun t ↦ (hb_deriv t).continuousAt.sub continuousAt_const
    let v : ℝ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup v_fun hv_cont r hb_r
    have hretv (t : ℝ) : ret (v t) = v t := TauCeti.radialRetraction_of_norm_le (hb_r t)
    have hv_eq (t : ℝ) : v t = b_ε t - a := rfl
    have hv_lin : IsLinearSol A (F v) v := isLinearSol_iff.2 fun t ↦ by
      have h1 : HasDerivAt v (f (b_ε t) + ε • g (b_ε t) t - 0) t :=
        (hb_deriv t).sub (hasDerivAt_const t a)
      rw [sub_zero] at h1
      refine h1.congr_deriv ?_
      dsimp only [F, N]
      rw [hretv t, hv_eq t, add_sub_cancel]
      abel
    have hv_bdd : Bornology.IsBounded (range (v : ℝ → E)) :=
      isBounded_iff_forall_norm_le.2 ⟨r, by rintro _ ⟨t, rfl⟩; exact hb_r t⟩
    have hFv_bdd : Bornology.IsBounded (range (F v)) :=
      isBounded_iff_forall_norm_le.2
        ⟨(η : ℝ) * r + |ε| * M_g, by rintro _ ⟨t, rfl⟩; exact hF_bdd v t⟩
    have hv_green := eq_greenIntegral_of_isLinearSol_of_bdd hs hu hα hAP (hF_cont v) hFv_bdd
      hv_lin hv_bdd
    have hv_eq_u : v = u_star := hu_uniq v (congrFun hv_green)
    funext t
    have hpt := congrArg (fun w : ℝ →ᵇ E ↦ w t) hv_eq_u
    change b_ε t - a = u_star t at hpt
    rw [← hpt]; abel
  refine ⟨⟨fun t ↦ a + u_star t, ⟨fun t ↦ by simpa only [add_sub_cancel_left] using hu_star_r t,
    hu_deriv⟩, fun b_ε hb ↦ huniq b_ε hb.1 hb.2⟩, fun b_ε hb_r hb_deriv ↦ ?_⟩
  have hb_eq := huniq b_ε hb_r hb_deriv
  have hb_bound (t : ℝ) : ‖b_ε t - a‖ ≤ C * |ε| := by
    rw [hb_eq, add_sub_cancel_left]
    exact (u_star.norm_coe_le_norm t).trans hu_star_bound
  refine ⟨hb_bound, fun hε0 ↦ funext fun t ↦ ?_⟩
  exact sub_eq_zero.1 (norm_le_zero_iff.1 ((hb_bound t).trans_eq (by simp [hε0])))

end Persistence

/-! ### 3. Finite-Dimensional Spectrally Hyperbolic Specialization -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Coppel–Palmer persistence of hyperbolic equilibria (spectrally hyperbolic form).**
On a finite-dimensional real normed space `E`, if `f a = 0`, `HasFDerivAt f A a`,
`ContDiffAt ℝ 1 f a`, and `A` is spectrally hyperbolic (`A.IsSpectrallyHyperbolic`), then any
continuous, bounded, uniformly Lipschitz forcing `g` on `closedBall a r₀ ×ˢ univ` produces a unique
bounded perturbed trajectory `a_ε` in `closedBall a r` with `‖a_ε t - a‖ ≤ C * |ε|` for `|ε| ≤ ε₀`.
-/
theorem existsUnique_perturbedHyperbolicTrajectory
    {a : E} {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic)
    {f : E → E} (fa : f a = 0) (hf_diff : HasFDerivAt f A a) (hf_c1 : ContDiffAt ℝ 1 f a)
    {g : E → ℝ → E} {r₀ M_g L_g : ℝ} (hr₀ : 0 < r₀)
    (hg_cont : ContinuousOn (Function.uncurry g) (closedBall a r₀ ×ˢ univ))
    (hg_bdd : ∀ x ∈ closedBall a r₀, ∀ t : ℝ, ‖g x t‖ ≤ M_g)
    (hg_lip : ∀ t : ℝ, ∀ x ∈ closedBall a r₀, ∀ y ∈ closedBall a r₀,
      ‖g x t - g y t‖ ≤ L_g * ‖x - y‖) :
    ∃ ε₀ > 0, ∃ r > 0, ∃ C > 0, r ≤ r₀ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        (∃! a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r) ∧
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t)) ∧
        (∀ a_ε : ℝ → E,
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ r) →
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) →
          (∀ t : ℝ, ‖a_ε t - a‖ ≤ C * |ε|) ∧ (ε = 0 → a_ε = fun _ ↦ a)) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, _, hAP, K, α, _, hα, hs, hu⟩ := hA.exists_dichotomy
  exact existsUnique_perturbedHyperbolicTrajectory_of_dichotomy
    hs hu hα hAP fa hf_diff hf_c1 hr₀ hg_cont hg_bdd hg_lip

end FiniteDimensional

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma hasFDerivAt_saddleQuad (A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (e₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x ↦ A₂ x + (⟪x, e₀⟫_ℝ ^ 2) • e₀) A₂ 0 := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, e₀⟫_ℝ) (innerSL ℝ e₀) 0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, e₀⟫_ℝ) = innerSL ℝ e₀ :=
      funext fun x ↦ (real_inner_comm x e₀).symm
    rw [heq]; exact (innerSL ℝ e₀).hasFDerivAt
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, e₀⟫_ℝ ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [inner_zero_left] using hlin.pow 2
  have h := A₂.hasFDerivAt.add (hsq.smul_const e₀)
  simp only [ContinuousLinearMap.zero_smulRight, add_zero] at h
  exact h

private lemma contDiffAt_saddleQuad (A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (e₀ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 1 (fun x ↦ A₂ x + (⟪x, e₀⟫_ℝ ^ 2) • e₀) 0 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪x, e₀⟫_ℝ ^ 2) • e₀) =
      fun x ↦ (((innerSL ℝ e₀) x ^ 2) • e₀) :=
    funext fun x ↦ by simp only [innerSL_apply_apply, real_inner_comm]
  have hq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪x, e₀⟫_ℝ ^ 2) • e₀) := by
    rw [heq]; fun_prop
  exact (A₂.contDiff.add hq).contDiffAt

/-- The 2D saddle matrix `diag(-1, 1)` is spectrally hyperbolic, hence so is its induced linear
operator on `EuclideanSpace ℝ (Fin 2)`. -/
theorem saddleMatrix_isSpectrallyHyperbolic :
    (Matrix.diagonal (![-1, 1] : Fin 2 → ℝ)).IsSpectrallyHyperbolic ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal (![-1, 1] : Fin 2 → ℝ))).IsSpectrallyHyperbolic := by
  have hM : (Matrix.diagonal (![-1, 1] : Fin 2 → ℝ)).IsSpectrallyHyperbolic := by
    rw [Matrix.isSpectrallyHyperbolic_iff]
    intro z hz
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> norm_num
  exact ⟨hM, (Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff _).2 hM⟩

/-- **2D hyperbolic saddle persistence witness (with periodic forcing).**
On `EuclideanSpace ℝ (Fin 2)` with `A₂ = toEuclideanCLM (diag(-1, 1))`, `f x = A₂ x + ⟪x, e₀⟫² e₀`,
and `2π`-periodic forcing `g x t = cos t • e₀`, for small `ε` there exists a unique bounded
perturbed trajectory `a_ε`, which is `(2 * π)`-periodic and satisfies `‖a_ε t‖ ≤ C * |ε|`. -/
theorem exists_saddlePersistence_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-1, 1])
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ A₂ x + (⟪x, e₀⟫_ℝ ^ 2) • e₀
    let g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ t ↦ Real.cos t • e₀
    ∃ ε₀ > 0, ∃ r > 0, ∃ C > 0,
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        ∃! a_ε : ℝ → EuclideanSpace ℝ (Fin 2),
          (∀ t : ℝ, ‖a_ε t‖ ≤ r) ∧
          (∀ t : ℝ, HasDerivAt a_ε (f (a_ε t) + ε • g (a_ε t) t) t) ∧
          (∀ t : ℝ, ‖a_ε t‖ ≤ C * |ε|) ∧
          Function.Periodic a_ε (2 * Real.pi) := by
  intro e₀ A₂ f g
  have hA₂ : A₂.IsSpectrallyHyperbolic := saddleMatrix_isSpectrallyHyperbolic.2
  have he₀_norm : ‖e₀‖ = 1 := by
    simp only [e₀, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hg_cont : ContinuousOn (Function.uncurry g)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ univ) :=
    ((Real.continuous_cos.comp continuous_snd).smul continuous_const).continuousOn
  have hg_bdd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t : ℝ, ‖g x t‖ ≤ 1 :=
    fun _ _ t ↦ by
      simp only [g, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]; exact Real.abs_cos_le_one t
  obtain ⟨ε₀, hε₀, r, hr, C, hC, _, hpers⟩ :=
    existsUnique_perturbedHyperbolicTrajectory hA₂ (by simp)
      (hasFDerivAt_saddleQuad A₂ e₀) (contDiffAt_saddleQuad A₂ e₀)
      (r₀ := 1) (M_g := 1) (L_g := 0) one_pos hg_cont hg_bdd (fun _ _ _ _ _ ↦ by simp [g])
  refine ⟨ε₀, hε₀, r, hr, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨⟨a_ε, ⟨ha_r, ha_deriv⟩, ha_uniq⟩, ha_prop⟩ := hpers ε hε
  obtain ⟨ha_C, _⟩ := ha_prop a_ε ha_r ha_deriv
  have ha_per : Function.Periodic a_ε (2 * Real.pi) := fun t ↦ by
    have hshift_deriv : ∀ s : ℝ,
        HasDerivAt (fun u ↦ a_ε (u + 2 * Real.pi))
          (f (a_ε (s + 2 * Real.pi)) + ε • g (a_ε (s + 2 * Real.pi)) s) s := fun s ↦ by
      have hd := (ha_deriv (s + 2 * Real.pi)).scomp s ((hasDerivAt_id s).add_const (2 * Real.pi))
      simpa only [Function.comp_def, id_eq, one_smul, g, Real.cos_add_two_pi] using hd
    exact congrFun (ha_uniq _ ⟨fun s ↦ ha_r (s + 2 * Real.pi), hshift_deriv⟩) t
  refine ⟨a_ε, ⟨by simpa only [sub_zero] using ha_r, ha_deriv,
    by simpa only [sub_zero] using ha_C, ha_per⟩, ?_⟩
  intro b_ε ⟨hb_r, hb_deriv, _, _⟩
  exact ha_uniq b_ε ⟨by simpa only [sub_zero] using hb_r, hb_deriv⟩

/-- **Sharpness counterexample: non-hyperbolic equilibrium with constant forcing.**
When `f = 0` (whose linearization `A = 0` fails spectral hyperbolicity in any nontrivial
finite-dimensional space) and `g _ _ = e₀` with `e₀ ≠ 0`, for every `ε ≠ 0` no bounded solution
exists to `x'(t) = f (x t) + ε • g (x t) t` (in particular, no solution remains in any closed ball
`closedBall a r`). -/
theorem not_exists_bdd_sol_zero_linear_const_forcing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e₀ : E} (he₀ : e₀ ≠ 0)
    {ε : ℝ} (hε : ε ≠ 0) :
    (¬ ∃ x : ℝ → E, Bornology.IsBounded (range x) ∧
      ∀ t : ℝ, HasDerivAt x ((0 : E → E) (x t) + ε • (fun _ _ ↦ e₀) (x t) t) t) ∧
    (∀ (a : E) (r : ℝ), ¬ ∃ x : ℝ → E, (∀ t : ℝ, ‖x t - a‖ ≤ r) ∧
      ∀ t : ℝ, HasDerivAt x ((0 : E → E) (x t) + ε • (fun _ _ ↦ e₀) (x t) t) t) := by
  have hnobdd : ¬ ∃ x : ℝ → E, Bornology.IsBounded (range x) ∧
      ∀ t : ℝ, HasDerivAt x ((0 : E → E) (x t) + ε • (fun _ _ ↦ e₀) (x t) t) t := by
    rintro ⟨x, hx_bdd, hx_deriv⟩
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hx_bdd
    have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM (x 0) ⟨0, rfl⟩)
    have hconst : ∀ t : ℝ, x t - t • (ε • e₀) = x 0 - (0 : ℝ) • (ε • e₀) := fun t ↦ by
      refine is_const_of_deriv_eq_zero (f := fun t ↦ x t - t • (ε • e₀)) (fun r ↦ ?_)
        (fun r ↦ ?_) t 0
      · exact ((hx_deriv r).sub ((hasDerivAt_id r).smul_const (ε • e₀))).differentiableAt
      · have hd := (hx_deriv r).sub ((hasDerivAt_id r).smul_const (ε • e₀))
        simp only [Pi.zero_apply, zero_add, id_eq, one_smul, sub_self] at hd
        exact hd.deriv
    have hx_eq (t : ℝ) : x t = x 0 + t • (ε • e₀) := by
      have h0 := hconst t; simp only [zero_smul, sub_zero] at h0; exact eq_add_of_sub_eq h0
    have he₀_pos : 0 < ‖ε • e₀‖ := norm_pos_iff.2 (smul_ne_zero hε he₀)
    set t : ℝ := (M + ‖x 0‖ + 1) / ‖ε • e₀‖
    have hle : ‖x t‖ ≤ M := hM (x t) ⟨t, rfl⟩
    have hsm : ‖t • (ε • e₀)‖ = t * ‖ε • e₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : t * ‖ε • e₀‖ - ‖x 0‖ ≤ ‖x t‖ := by
      have hsub := norm_sub_le (x t) (x 0)
      rw [show x t - x 0 = t • (ε • e₀) by rw [hx_eq t]; abel, hsm] at hsub
      linarith
    rw [show t * ‖ε • e₀‖ = M + ‖x 0‖ + 1 by dsimp only [t]; exact div_mul_cancel₀ _ he₀_pos.ne']
      at htri
    linarith
  refine ⟨hnobdd, fun a r ⟨x, hx_ball, hx_deriv⟩ ↦ hnobdd ⟨x, ?_, hx_deriv⟩⟩
  refine isBounded_iff_forall_norm_le.2 ⟨r + ‖a‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  linarith [norm_le_insert' (x t) a, hx_ball t]

end Witnesses

end ODE
