/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Uniqueness

/-!
# Germ Uniqueness for First-Order Nonlinear Analytic Cauchy Problems

This module establishes germ uniqueness at `(0, 0)` for analytic solutions of general first-order
nonlinear Cauchy problems
$$
  \partial_x p(x, y) = F\bigl(x, y, p(x, y), \partial_y p(x, y)\bigr), \qquad p(0, y) = t(y)
$$
over any scalar field `𝕜` satisfying `[RCLike 𝕜]`. Using a two-point analytic Hadamard difference
formula, the difference `w = p₁ - p₂` of two solutions is shown to solve a linear homogeneous
first-order PDE `∂_x w = A w + B ∂_y w` with vanishing trace along `x = 0`. Inductive division by
`x` yields `w(x, y) = x ^ k W_k(x, y)` for all `k : ℕ`, forcing infinite vanishing order along
every line through the origin.

## Main declarations

* `PDE.eventuallyEq_zero_of_linear_firstOrder`: germ vanishing for analytic solutions of
  homogeneous linear first-order PDEs `∂_x w = A w + B ∂_y w` with `w(0, y) = 0` near `0`.
* `PDE.eventuallyEq_of_firstOrderCauchy`: germ uniqueness `p₁ =ᶠ[𝓝 (0, 0)] p₂` for
  analytic solutions of the general nonlinear first-order Cauchy problem over `[RCLike 𝕜]`.
* `PDE.not_unique_singular_firstOrder_pde_witness`: sharpness counterexample showing failure
  of uniqueness when the principal `∂_x` coefficient vanishes along the Cauchy line `x = 0`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace PDE

section Uniqueness

private lemma analyticAt_linear_uniq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : 𝕜) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt 𝕜 f x :=
  (LinearMap.mk ⟨f, hadd⟩ hsmul).toContinuousLinearMap.analyticAt x

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma hasDerivAt_fst_uniq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun x ↦ f (x, p.2)) (fderiv 𝕜 f p (1, 0)) p.1 := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt

private lemma hasDerivAt_snd_uniq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun y ↦ f (p.1, y)) (fderiv 𝕜 f p (0, 1)) p.2 := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt

private lemma hasDerivAt_partial_fst_uniq {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun x ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 := by
  rw [(hasDerivAt_fst_uniq hf).deriv]; exact hasDerivAt_fst_uniq hf

private lemma hasDerivAt_partial_snd_uniq {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun y ↦ f (p.1, y)) (deriv (fun y ↦ f (p.1, y)) p.2) p.2 := by
  rw [(hasDerivAt_snd_uniq hf).deriv]; exact hasDerivAt_snd_uniq hf

private lemma analyticAt_partial_fst_uniq {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun q : 𝕜 × 𝕜 ↦ deriv (fun x ↦ f (x, q.2)) q.1) p :=
  (((ContinuousLinearMap.apply 𝕜 E ((1 : 𝕜), (0 : 𝕜))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦ (hasDerivAt_fst_uniq hq.differentiableAt).deriv.symm)

private lemma analyticAt_partial_snd_uniq {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun q : 𝕜 × 𝕜 ↦ deriv (fun y ↦ f (q.1, y)) q.2) p :=
  (((ContinuousLinearMap.apply 𝕜 E ((0 : 𝕜), (1 : 𝕜))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦ (hasDerivAt_snd_uniq hq.differentiableAt).deriv.symm)

private lemma exists_analyticAt_sub_eq_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : E → 𝕜} {c₀ : E} (hF : AnalyticAt 𝕜 F c₀) :
    ∃ H : E × E → (E →L[𝕜] 𝕜), AnalyticAt 𝕜 H (c₀, c₀) ∧
      ∀ᶠ z : E × E in 𝓝 (c₀, c₀), F z.1 - F z.2 = H z (z.1 - z.2) := by
  have : SMulCommClass 𝕜 ℝ 𝕜 := SMulCommClass.symm ℝ 𝕜 𝕜
  have : SMulCommClass 𝕜 ℝ (E →L[𝕜] 𝕜) := ⟨fun a b M ↦ by ext v; exact smul_comm a b (M v)⟩
  let L₁ : (E × E) →L[𝕜] (E × E) :=
    (ContinuousLinearMap.fst 𝕜 E E).prod (ContinuousLinearMap.fst 𝕜 E E)
  let L₂ : (E × E) →L[𝕜] (E × E) :=
    (ContinuousLinearMap.snd 𝕜 E E).prod (ContinuousLinearMap.snd 𝕜 E E)
  let L : ℝ → (E × E) →L[𝕜] (E × E) := fun τ ↦ (τ : 𝕜) • L₁ + ((1 - τ : ℝ) : 𝕜) • L₂
  have hL_cont : Continuous L := by dsimp [L]; fun_prop
  have hL_norm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖L τ‖ ≤ 1 := fun τ hτ ↦
    (L τ).opNorm_le_bound zero_le_one fun z ↦ by
      have hb : ‖(τ : 𝕜) • z.1 + ((1 - τ : ℝ) : 𝕜) • z.2‖ ≤ 1 * ‖z‖ :=
        calc ‖(τ : 𝕜) • z.1 + ((1 - τ : ℝ) : 𝕜) • z.2‖
            ≤ ‖(τ : 𝕜) • z.1‖ + ‖((1 - τ : ℝ) : 𝕜) • z.2‖ := norm_add_le _ _
          _ = τ * ‖z.1‖ + (1 - τ) * ‖z.2‖ := by
              rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
                abs_of_nonneg hτ.1, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
          _ ≤ τ * ‖z‖ + (1 - τ) * ‖z‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) hτ.1)
                (mul_le_mul_of_nonneg_left (norm_snd_le z) (sub_nonneg.mpr hτ.2))
          _ = 1 * ‖z‖ := by ring
      simpa [L, L₁, L₂, Prod.norm_def] using hb
  let G₀ : E × E → (E →L[𝕜] 𝕜) := fun z ↦ fderiv 𝕜 F z.1
  have hInt_an : AnalyticAt 𝕜
      (fun z : E × E ↦ ∫ τ in (0 : ℝ)..1, G₀ ((c₀, c₀) + L τ (z - (c₀, c₀)))) (c₀, c₀) :=
    (hF.fderiv.comp analyticAt_fst).intervalIntegral_comp hL_cont.aestronglyMeasurable
      (.of_forall fun τ hτ ↦
        hL_norm τ <| Ioc_subset_Icc_self <| by rwa [Set.uIoc_of_le zero_le_one] at hτ)
  let H : E × E → (E →L[𝕜] 𝕜) := fun z ↦
    ∫ τ in (0 : ℝ)..1, fderiv 𝕜 F (z.2 + (τ : 𝕜) • (z.1 - z.2))
  have hH_eq : H = fun z : E × E ↦ ∫ τ in (0 : ℝ)..1, G₀ ((c₀, c₀) + L τ (z - (c₀, c₀))) := by
    ext1 z; exact intervalIntegral.integral_congr fun τ _ ↦ by
      dsimp only [G₀]; congr 1
      change z.2 + (τ : 𝕜) • (z.1 - z.2) =
        c₀ + ((τ : 𝕜) • (z.1 - c₀) + ((1 - τ : ℝ) : 𝕜) • (z.2 - c₀))
      simp only [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, smul_sub]
      abel
  rw [← hH_eq] at hInt_an; refine ⟨H, hInt_an, ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := hF.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (c₀, c₀) hρ] with z hz
  have hz_norm : max ‖z.1 - c₀‖ ‖z.2 - c₀‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hz
  have hz1 : ‖z.1 - c₀‖ < ρ := lt_of_le_of_lt (le_max_left _ _) hz_norm
  have hz2 : ‖z.2 - c₀‖ < ρ := lt_of_le_of_lt (le_max_right _ _) hz_norm
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, z.2 + (τ : 𝕜) • (z.1 - z.2) ∈ ball c₀ ρ := fun τ hτ ↦ by
    rw [mem_ball, dist_eq_norm, show z.2 + (τ : 𝕜) • (z.1 - z.2) - c₀ =
      ((1 - τ : ℝ) : 𝕜) • (z.2 - c₀) + (τ : 𝕜) • (z.1 - c₀) by
        simp only [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg hτ.1]
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · simpa using hz2
    · linarith [mul_le_mul_of_nonneg_left hz2.le (sub_nonneg.mpr hτ.2),
        mul_lt_mul_of_pos_left hz1 hτ0]
  have hcont : ContinuousOn (fun τ : ℝ ↦ fderiv 𝕜 F (z.2 + (τ : 𝕜) • (z.1 - z.2))) (Icc 0 1) :=
    fun τ hτ ↦ ((hball _ (hseg τ hτ)).fderiv.continuousAt.comp
      (f := fun s : ℝ ↦ z.2 + (s : 𝕜) • (z.1 - z.2)) (by fun_prop)).continuousWithinAt
  dsimp only [H]
  rw [ContinuousLinearMap.intervalIntegral_apply
    (μ := MeasureTheory.volume) (hcont.intervalIntegrable_of_Icc zero_le_one)]
  have hFTC := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := fun s : 𝕜 ↦ F (z.2 + s • (z.1 - z.2)))
    (f' := fun s ↦ fderiv 𝕜 F (z.2 + s • (z.1 - z.2)) (z.1 - z.2)) (z₀ := 0) (z₁ := 1)
    (by simpa [RCLike.real_smul_eq_coe_mul] using
      hcont.clm_apply (continuousOn_const (c := z.1 - z.2)))
    fun τ hτ ↦ by
      rw [show (0 + τ • (1 : 𝕜)) = (τ : 𝕜) by simp [RCLike.real_smul_eq_coe_mul]]
      simpa [Function.comp_def] using
        (hball _ (hseg τ hτ)).differentiableAt.hasFDerivAt.comp_hasDerivAt (τ : 𝕜)
          (((hasDerivAt_id (τ : 𝕜)).smul_const (z.1 - z.2)).const_add z.2)
  simpa [RCLike.real_smul_eq_coe_mul] using hFTC.symm

private lemma exists_analyticAt_eq_fst_mul_of_snd_zero {w : 𝕜 × 𝕜 → 𝕜}
    (hw : AnalyticAt 𝕜 w (0, 0)) (hw0 : (fun y ↦ w (0, y)) =ᶠ[𝓝 0] 0) :
    ∃ W₁ : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 W₁ (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)), w q = q.1 * W₁ q := by
  obtain ⟨H, hH_an, hH_eq⟩ := exists_analyticAt_sub_eq_linear hw
  let pair : (𝕜 × 𝕜) → (𝕜 × 𝕜) × (𝕜 × 𝕜) := fun q ↦ (q, (0, q.2))
  have hpair_an : AnalyticAt 𝕜 pair (0, 0) :=
    analyticAt_linear_uniq (by intros; dsimp [pair]; ext <;> simp)
      (by intros; dsimp [pair]; ext <;> simp) (0, 0)
  let W₁ : 𝕜 × 𝕜 → 𝕜 := (ContinuousLinearMap.apply 𝕜 𝕜 ((1 : 𝕜), 0)) ∘ (H ∘ pair)
  refine ⟨W₁, ((ContinuousLinearMap.apply 𝕜 𝕜 ((1 : 𝕜), 0)).analyticAt _).comp
    (hH_an.comp_of_eq hpair_an rfl), ?_⟩
  filter_upwards [hpair_an.continuousAt.tendsto.eventually hH_eq,
    (continuous_snd.tendsto ((0 : 𝕜), (0 : 𝕜))).eventually hw0] with q hHq hq0
  simp only [Pi.zero_apply] at hq0
  have h1 : w q - w (0, q.2) = H (pair q) (q - (0, q.2)) := hHq
  rw [hq0, sub_zero, show q - ((0 : 𝕜), q.2) = q.1 • ((1 : 𝕜), (0 : 𝕜)) by ext <;> simp,
    map_smul, smul_eq_mul] at h1
  exact h1

/-- **Germ uniqueness for homogeneous linear first-order analytic PDEs**: if `w, A, B : 𝕜 × 𝕜 → 𝕜`
are analytic at `(0, 0)`, `w(0, y) = 0` near `0`, and `∂_x w = A w + B ∂_y w` near `(0, 0)`, then
`w =ᶠ[𝓝 (0, 0)] 0`. -/
theorem eventuallyEq_zero_of_linear_firstOrder {w A B : 𝕜 × 𝕜 → 𝕜}
    (hw : AnalyticAt 𝕜 w (0, 0)) (hA : AnalyticAt 𝕜 A (0, 0)) (hB : AnalyticAt 𝕜 B (0, 0))
    (hw0 : (fun y ↦ w (0, y)) =ᶠ[𝓝 0] 0)
    (hpde : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ w (x, q.2)) q.1 = A q * w q + B q * deriv (fun y ↦ w (q.1, y)) q.2) :
    w =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] 0 := by
  have hpow : ∀ k : ℕ, ∃ W : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 W (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)), w q = q.1 ^ k * W q := by
    intro k; induction k with
    | zero => exact ⟨w, hw, .of_forall fun q ↦ by simp⟩
    | succ m ih =>
      rcases m with _ | m
      · obtain ⟨W₁, hW₁, hW₁ev⟩ := exists_analyticAt_eq_fst_mul_of_snd_zero hw hw0
        exact ⟨W₁, hW₁, hW₁ev.mono fun q hq ↦ by rw [Nat.zero_add, pow_one]; exact hq⟩
      · obtain ⟨W, hW, hWev⟩ := ih
        let W' : 𝕜 × 𝕜 → 𝕜 := fun q ↦
          ((m + 1 : 𝕜)⁻¹) * (A q * W q + B q * deriv (fun y ↦ W (q.1, y)) q.2 -
            deriv (fun x ↦ W (x, q.2)) q.1)
        have hW'_an : AnalyticAt 𝕜 W' (0, 0) :=
          analyticAt_const.mul (((hA.mul hW).add (hB.mul (analyticAt_partial_snd_uniq hW))).sub
            (analyticAt_partial_fst_uniq hW))
        refine ⟨W', hW'_an, ?_⟩
        let R : 𝕜 × 𝕜 → 𝕜 := fun q ↦ (m + 1 : 𝕜) * W q -
          q.1 * (A q * W q + B q * deriv (fun y ↦ W (q.1, y)) q.2 -
            deriv (fun x ↦ W (x, q.2)) q.1)
        have hR_cont : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)), ContinuousAt R q :=
          ((analyticAt_const.mul hW).sub (analyticAt_fst.mul
            (((hA.mul hW).add (hB.mul (analyticAt_partial_snd_uniq hW))).sub
              (analyticAt_partial_fst_uniq hW)))).eventually_analyticAt.mono fun _ hq ↦
                hq.continuousAt
        have hmul_zero : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)), q.1 ^ m * R q = 0 := by
          obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp
            (hpde.and (hWev.and hW.eventually_analyticAt))
          filter_upwards [hU_open.mem_nhds h0U] with q hq
          have hpde_q := (hU_sub q hq).1
          have hWx : HasDerivAt (fun x ↦ w (x, q.2))
              (((m + 1 : ℕ) : 𝕜) * q.1 ^ m * W q +
                q.1 ^ (m + 1) * deriv (fun x ↦ W (x, q.2)) q.1) q.1 :=
            (((by simpa using hasDerivAt_pow (m + 1) q.1 :
              HasDerivAt (fun x : 𝕜 ↦ x ^ (m + 1)) (((m + 1 : ℕ) : 𝕜) * q.1 ^ m) q.1).mul
              (hasDerivAt_partial_fst_uniq
                (hU_sub q hq).2.2.differentiableAt)).congr_of_eventuallyEq
                (((continuous_id.prodMk continuous_const).continuousAt.eventually
                  (hU_open.mem_nhds hq)).mono fun x hx ↦ (hU_sub (x, q.2) hx).2.1))
          have hWy : HasDerivAt (fun y ↦ w (q.1, y))
              (q.1 ^ (m + 1) * deriv (fun y ↦ W (q.1, y)) q.2) q.2 :=
            ((hasDerivAt_partial_snd_uniq (hU_sub q hq).2.2.differentiableAt).const_mul
              (q.1 ^ (m + 1))).congr_of_eventuallyEq
              (((continuous_const.prodMk continuous_id).continuousAt.eventually
                (hU_open.mem_nhds hq)).mono fun y hy ↦ (hU_sub (q.1, y) hy).2.1)
          rw [hWx.deriv, hWy.deriv, (hU_sub q hq).2.1] at hpde_q
          dsimp only [R]; push_cast at hpde_q; linear_combination hpde_q
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hmul_zero.and (hWev.and hR_cont))
        filter_upwards [Metric.ball_mem_nhds ((0 : 𝕜), (0 : 𝕜)) hδ] with q hq
        have hRq : R q = 0 := by
          by_cases hq1 : q.1 = 0
          · have hq_eq : ((0 : 𝕜), q.2) = q := Prod.ext hq1.symm rfl
            have hq_dist : dist ((0 : 𝕜), q.2) (0, 0) < δ := hq_eq.symm ▸ mem_ball.mp hq
            let seq : ℕ → 𝕜 := fun n ↦ RCLike.ofReal (((n : ℝ) + 1)⁻¹)
            have hlim1 : Tendsto seq atTop (𝓝 (0 : 𝕜)) := by
              have hc := (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0
              rw [RCLike.ofReal_zero] at hc
              exact hc.comp (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
            have hlim : Tendsto (fun n : ℕ ↦ (seq n, q.2)) atTop (𝓝 ((0 : 𝕜), q.2)) :=
              hlim1.prodMk_nhds tendsto_const_nhds
            have hev_zero : ∀ᶠ n : ℕ in atTop, R (seq n, q.2) = 0 := by
              filter_upwards [hlim.eventually
                (Metric.ball_mem_nhds ((0 : 𝕜), q.2) (sub_pos.mpr hq_dist))] with n hn
              have hn_ball : dist (seq n, q.2) (0, 0) < δ :=
                (dist_triangle _ (0, q.2) (0, 0)).trans_lt (by linarith [mem_ball.mp hn])
              have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
              exact (mul_eq_zero.mp (hball hn_ball).1).resolve_left
                (pow_ne_zero m (RCLike.ofReal_ne_zero.mpr hinv_pos.ne'))
            have hval : R (0, q.2) = 0 := tendsto_nhds_unique
              (((hball hq_dist).2.2.tendsto.comp hlim).congr' hev_zero) tendsto_const_nhds
            rwa [hq_eq] at hval
          · exact (mul_eq_zero.mp (hball (mem_ball.mp hq)).1).resolve_left (pow_ne_zero m hq1)
        have hWq : W q = q.1 * W' q := by
          have hne : (m + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          dsimp only [W']
          calc W q = (m + 1 : 𝕜)⁻¹ * ((m + 1 : 𝕜) * W q) := by rw [inv_mul_cancel_left₀ hne]
            _ = _ := by rw [sub_eq_zero.mp hRq]; ring
        rw [(hball (mem_ball.mp hq)).2.1, hWq]; ring
  rw [hw.eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul]
  intro v
  by_cases hv1 : v.1 = 0
  · have hc : Continuous (fun t : 𝕜 ↦ t * v.2) := continuous_id.mul continuous_const
    filter_upwards [(by simpa using hc.tendsto 0 :
      Tendsto (fun t : 𝕜 ↦ t * v.2) (𝓝 0) (𝓝 0)).eventually hw0] with t ht
    simpa [show ((0 : 𝕜), (0 : 𝕜)) + t • v = (0, t * v.2) by ext <;> simp [hv1, smul_eq_mul]]
      using ht
  · let g : 𝕜 → 𝕜 := fun t ↦ w ((0, 0) + t • v)
    have hg_an : AnalyticAt 𝕜 g 0 :=
      hw.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)
    suffices analyticOrderAt g 0 = ⊤ from analyticOrderAt_eq_top.mp this
    by_contra hne
    set k := analyticOrderNatAt g 0
    have hlt : analyticOrderAt g 0 < ((k + 1 : ℕ) : ℕ∞) := by
      rw [← Nat.cast_analyticOrderNatAt hne]; exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
    refine hlt.not_ge ?_
    obtain ⟨W, hW, hWev⟩ := hpow (k + 1)
    rw [natCast_le_analyticOrderAt hg_an]
    refine ⟨fun t ↦ v.1 ^ (k + 1) * W ((0, 0) + t • v),
      analyticAt_const.mul (hW.comp_of_eq
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)), ?_⟩
    have hc : Continuous (fun t : 𝕜 ↦ ((0 : 𝕜), (0 : 𝕜)) + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(by simpa using hc.tendsto 0 :
      Tendsto (fun t : 𝕜 ↦ (0, 0) + t • v) (𝓝 0) (𝓝 (0, 0))).eventually hWev] with t ht
    have h0t : (((0 : 𝕜), (0 : 𝕜)) + t • v).1 = t * v.1 := by simp [smul_eq_mul]
    dsimp only [g]; rw [ht, h0t]
    simp only [sub_zero, smul_eq_mul, mul_pow]; ring

/-- **Germ uniqueness for the first-order nonlinear analytic Cauchy–Kovalevskaya problem**:
if `p₁, p₂ : 𝕜 × 𝕜 → 𝕜` are analytic at `(0, 0)`, agree along `x = 0` near `y = 0`, and solve the
same first-order nonlinear PDE `∂_x p = F(x, y, p, ∂_y p)` near `(0, 0)` where `F` is analytic at
`(0, 0, t 0, deriv t 0)`, then `p₁ =ᶠ[𝓝 (0, 0)] p₂`. -/
theorem eventuallyEq_of_firstOrderCauchy {F : 𝕜 × 𝕜 × 𝕜 × 𝕜 → 𝕜} {t : 𝕜 → 𝕜} {p₁ p₂ : 𝕜 × 𝕜 → 𝕜}
    (hF : AnalyticAt 𝕜 F (0, 0, t 0, deriv t 0))
    (hp₁ : AnalyticAt 𝕜 p₁ (0, 0)) (hp₂ : AnalyticAt 𝕜 p₂ (0, 0))
    (hinit₁ : (fun y ↦ p₁ (0, y)) =ᶠ[𝓝 0] t) (hinit₂ : (fun y ↦ p₂ (0, y)) =ᶠ[𝓝 0] t)
    (hpde₁ : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p₁ (x, q.2)) q.1 = F (q.1, q.2, p₁ q, deriv (fun y ↦ p₁ (q.1, y)) q.2))
    (hpde₂ : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p₂ (x, q.2)) q.1 = F (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2)) :
    p₁ =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] p₂ := by
  let c₀ : 𝕜 × 𝕜 × 𝕜 × 𝕜 := (0, 0, t 0, deriv t 0)
  obtain ⟨H, hH_an, hH_eq⟩ := exists_analyticAt_sub_eq_linear hF
  let z₁ : 𝕜 × 𝕜 → 𝕜 × 𝕜 × 𝕜 × 𝕜 := fun q ↦ (q.1, q.2, p₁ q, deriv (fun y ↦ p₁ (q.1, y)) q.2)
  let z₂ : 𝕜 × 𝕜 → 𝕜 × 𝕜 × 𝕜 × 𝕜 := fun q ↦ (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2)
  have hz₁_0 : z₁ (0, 0) = c₀ := by simp [z₁, c₀, hinit₁.self_of_nhds, hinit₁.deriv_eq]
  have hz₂_0 : z₂ (0, 0) = c₀ := by simp [z₂, c₀, hinit₂.self_of_nhds, hinit₂.deriv_eq]
  have hz₁_an : AnalyticAt 𝕜 z₁ (0, 0) :=
    analyticAt_fst.prod (analyticAt_snd.prod (hp₁.prod (analyticAt_partial_snd_uniq hp₁)))
  have hz₂_an : AnalyticAt 𝕜 z₂ (0, 0) :=
    analyticAt_fst.prod (analyticAt_snd.prod (hp₂.prod (analyticAt_partial_snd_uniq hp₂)))
  have hHz_an : AnalyticAt 𝕜 (fun q ↦ H (z₁ q, z₂ q)) (0, 0) :=
    hH_an.comp_of_eq (hz₁_an.prod hz₂_an) (Prod.ext hz₁_0 hz₂_0)
  let A : 𝕜 × 𝕜 → 𝕜 := (ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), 0, 1, 0)) ∘ fun q ↦ H (z₁ q, z₂ q)
  let B : 𝕜 × 𝕜 → 𝕜 := (ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), 0, 0, 1)) ∘ fun q ↦ H (z₁ q, z₂ q)
  have hA_an : AnalyticAt 𝕜 A (0, 0) :=
    ((ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), 0, 1, 0)).analyticAt _).comp hHz_an
  have hB_an : AnalyticAt 𝕜 B (0, 0) :=
    ((ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), 0, 0, 1)).analyticAt _).comp hHz_an
  let w : 𝕜 × 𝕜 → 𝕜 := p₁ - p₂
  have hpair_tend : Tendsto (fun q ↦ (z₁ q, z₂ q)) (𝓝 (0, 0)) (𝓝 (c₀, c₀)) := by
    simpa [hz₁_0, hz₂_0] using (hz₁_an.prod hz₂_an).continuousAt.tendsto
  have hlin : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ w (x, q.2)) q.1 = A q * w q + B q * deriv (fun y ↦ w (q.1, y)) q.2 := by
    filter_upwards [hpde₁, hpde₂, hp₁.eventually_analyticAt, hp₂.eventually_analyticAt,
      hpair_tend.eventually hH_eq] with q hq1 hq2 han1 han2 hHq
    have hdx : deriv (fun x ↦ w (x, q.2)) q.1 =
        deriv (fun x ↦ p₁ (x, q.2)) q.1 - deriv (fun x ↦ p₂ (x, q.2)) q.1 :=
      ((hasDerivAt_partial_fst_uniq han1.differentiableAt).sub
        (hasDerivAt_partial_fst_uniq han2.differentiableAt)).deriv
    have hdy : deriv (fun y ↦ w (q.1, y)) q.2 =
        deriv (fun y ↦ p₁ (q.1, y)) q.2 - deriv (fun y ↦ p₂ (q.1, y)) q.2 :=
      ((hasDerivAt_partial_snd_uniq han1.differentiableAt).sub
        (hasDerivAt_partial_snd_uniq han2.differentiableAt)).deriv
    have hdiff_z : z₁ q - z₂ q = w q • ((0 : 𝕜), 0, 1, 0) +
        deriv (fun y ↦ w (q.1, y)) q.2 • ((0 : 𝕜), 0, 0, 1) := by rw [hdy]; ext <;> simp [z₁, z₂, w]
    rw [hdx, hq1, hq2]; change F (z₁ q) - F (z₂ q) = _
    rw [hHq, hdiff_z, map_add, map_smul, map_smul]; simp [A, B, smul_eq_mul, mul_comm]
  exact (eventuallyEq_zero_of_linear_firstOrder (hp₁.sub hp₂) hA_an hB_an
    ((hinit₁.sub hinit₂).trans (.of_forall fun _ ↦ sub_self _)) hlin).mono
    fun _ hq ↦ sub_eq_zero.mp hq

/-- **Singular-coefficient non-uniqueness witness** over `[RCLike 𝕜]`: when the principal
coefficient vanishes along the Cauchy line `x = 0` (`x * ∂_x p = p` with `p(0, y) = 0`), both
`p₁ = 0` and `p₂ = Prod.fst` are analytic at `(0, 0)` and satisfy the equation and initial datum
everywhere on `𝕜 × 𝕜`, yet their germs at `(0, 0)` are distinct. -/
theorem not_unique_singular_firstOrder_pde_witness :
    let p₁ : 𝕜 × 𝕜 → 𝕜 := fun _ ↦ 0
    let p₂ : 𝕜 × 𝕜 → 𝕜 := Prod.fst
    AnalyticAt 𝕜 p₁ (0, 0) ∧ AnalyticAt 𝕜 p₂ (0, 0) ∧
      (∀ y : 𝕜, p₁ (0, y) = 0 ∧ p₂ (0, y) = 0) ∧
      (∀ q : 𝕜 × 𝕜, q.1 * deriv (fun x ↦ p₁ (x, q.2)) q.1 = p₁ q ∧
        q.1 * deriv (fun x ↦ p₂ (x, q.2)) q.1 = p₂ q) ∧
      ¬ (p₁ =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] p₂) := by
  refine ⟨analyticAt_const, analyticAt_fst, fun _ ↦ ⟨rfl, rfl⟩,
    fun _ ↦ ⟨by simp, by simp⟩, fun heq ↦ ?_⟩
  have h1 : (fun _ : 𝕜 ↦ (0 : 𝕜)) =ᶠ[𝓝 0] id :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : 𝕜)).eventually heq
  exact zero_ne_one (by simpa using h1.deriv_eq : (0 : 𝕜) = 1)

end Uniqueness

end PDE
