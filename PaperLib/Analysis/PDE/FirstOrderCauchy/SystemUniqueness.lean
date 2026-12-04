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
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Uniqueness

/-!
# Germ and Global Uniqueness for First-Order Nonlinear Analytic PDE Systems

This module extends the scalar Cauchy uniqueness theory of
`PaperLib.Analysis.PDE.FirstOrderCauchy.Uniqueness` to Banach-space-valued first-order
nonlinear analytic Cauchy problems
$$
  \partial_x p(x, y) = F\bigl(x, y, p(x, y), \partial_y p(x, y)\bigr), \qquad p(x_0, y) = t(y)
$$
over any scalar field `𝕜` satisfying `[RCLike 𝕜]` and any `𝕜`-Banach space `E`. Using a vectorial
Hadamard difference factorization, the difference `w = p₁ - p₂` solves a linear homogeneous
operator system `∂_x w = A w + B ∂_y w` with vanishing trace along the Cauchy slice. Inductive
factorization `w(x, y) = x ^ k • W_k(x, y)` forces infinite analytic vanishing order along every
line through the origin, establishing germ uniqueness and continuation to preconnected open domains
and sets contained in the closure of their connected interior (such as half-open time slabs
`[0, T) × ℝ`).

## Main declarations

* `PDE.eventuallyEq_zero_of_linear_firstOrderSystem`: germ vanishing for Banach-valued analytic
  solutions of `∂_x w = A w + B ∂_y w` with `w(0, y) = 0` near `0`.
* `PDE.eventuallyEq_of_firstOrderCauchySystem`: germ uniqueness `p₁ =ᶠ[𝓝 (0, 0)] p₂` for
  analytic solutions of nonlinear first-order systems over `[RCLike 𝕜]`.
* `PDE.eqOn_of_firstOrderCauchySystem_preconnected`: global uniqueness across any open
  preconnected domain `Ω ⊆ 𝕜 × 𝕜` containing `(x₀, y₀)`.
* `PDE.eqOn_of_firstOrderCauchySystem_closure_interior`: global uniqueness on any set
  `S ⊆ closure (interior S)` whose interior is preconnected, when the PDE holds on `interior S`.
* `PDE.eqOn_coupled_wave_system_witness`: active coupled 2-component wave-system witness.
* `PDE.not_unique_singular_firstOrderSystem_witness`: sharpness counterexample when the principal
  `∂_x` coefficient vanishes along the Cauchy line `x = 0`.
-/

public section

open Filter Metric Set Topology

namespace PDE

section SystemUniqueness

private lemma analyticAt_linear_sys {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : 𝕜) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt 𝕜 f x :=
  (LinearMap.mk ⟨f, hadd⟩ hsmul).toContinuousLinearMap.analyticAt x

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma hasDerivAt_fst_sys {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun x ↦ f (x, p.2)) (fderiv 𝕜 f p (1, 0)) p.1 := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt

private lemma hasDerivAt_snd_sys {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun y ↦ f (p.1, y)) (fderiv 𝕜 f p (0, 1)) p.2 := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt

private lemma hasDerivAt_partial_fst_sys {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun x ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 := by
  rw [(hasDerivAt_fst_sys hf).deriv]; exact hasDerivAt_fst_sys hf

private lemma hasDerivAt_partial_snd_sys {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    HasDerivAt (fun y ↦ f (p.1, y)) (deriv (fun y ↦ f (p.1, y)) p.2) p.2 := by
  rw [(hasDerivAt_snd_sys hf).deriv]; exact hasDerivAt_snd_sys hf

private lemma analyticAt_partial_fst_sys {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun q : 𝕜 × 𝕜 ↦ deriv (fun x ↦ f (x, q.2)) q.1) p :=
  (((ContinuousLinearMap.apply 𝕜 E ((1 : 𝕜), (0 : 𝕜))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦ (hasDerivAt_fst_sys hq.differentiableAt).deriv.symm)

private lemma analyticAt_partial_snd_sys {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun q : 𝕜 × 𝕜 ↦ deriv (fun y ↦ f (q.1, y)) q.2) p :=
  (((ContinuousLinearMap.apply 𝕜 E ((0 : 𝕜), (1 : 𝕜))).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hq ↦ (hasDerivAt_snd_sys hq.differentiableAt).deriv.symm)

private lemma exists_analyticAt_sub_eq_linear_sys {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : D → E} {c₀ : D} (hF : AnalyticAt 𝕜 F c₀) :
    ∃ H : D × D → (D →L[𝕜] E), AnalyticAt 𝕜 H (c₀, c₀) ∧
      ∀ᶠ z : D × D in 𝓝 (c₀, c₀), F z.1 - F z.2 = H z (z.1 - z.2) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ (D →L[𝕜] E) := NormedSpace.restrictScalars ℝ 𝕜 (D →L[𝕜] E)
  have : SMulCommClass 𝕜 ℝ (D →L[𝕜] E) := ⟨fun a b M ↦ by
    change a • (algebraMap ℝ 𝕜 b • M) = algebraMap ℝ 𝕜 b • (a • M)
    rw [smul_smul, smul_smul, mul_comm]⟩
  let L₁ : (D × D) →L[𝕜] (D × D) :=
    (ContinuousLinearMap.fst 𝕜 D D).prod (ContinuousLinearMap.fst 𝕜 D D)
  let L₂ : (D × D) →L[𝕜] (D × D) :=
    (ContinuousLinearMap.snd 𝕜 D D).prod (ContinuousLinearMap.snd 𝕜 D D)
  let L : ℝ → (D × D) →L[𝕜] (D × D) := fun τ ↦ (τ : 𝕜) • L₁ + ((1 - τ : ℝ) : 𝕜) • L₂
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
  let G₀ : D × D → (D →L[𝕜] E) := fun z ↦ fderiv 𝕜 F z.1
  have hInt_an : AnalyticAt 𝕜
      (fun z : D × D ↦ ∫ τ in (0 : ℝ)..1, G₀ ((c₀, c₀) + L τ (z - (c₀, c₀)))) (c₀, c₀) :=
    (hF.fderiv.comp analyticAt_fst).intervalIntegral_comp hL_cont.aestronglyMeasurable
      (.of_forall fun τ hτ ↦
        hL_norm τ <| Ioc_subset_Icc_self <| by rwa [Set.uIoc_of_le zero_le_one] at hτ)
  let H : D × D → (D →L[𝕜] E) := fun z ↦
    ∫ τ in (0 : ℝ)..1, fderiv 𝕜 F (z.2 + (τ : 𝕜) • (z.1 - z.2))
  have hH_eq : H = fun z : D × D ↦ ∫ τ in (0 : ℝ)..1, G₀ ((c₀, c₀) + L τ (z - (c₀, c₀))) := by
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

private lemma exists_analyticAt_eq_fst_smul_of_snd_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {w : 𝕜 × 𝕜 → E}
    (hw : AnalyticAt 𝕜 w (0, 0)) (hw0 : (fun y ↦ w (0, y)) =ᶠ[𝓝 0] 0) :
    ∃ W₁ : 𝕜 × 𝕜 → E, AnalyticAt 𝕜 W₁ (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)), w q = q.1 • W₁ q := by
  obtain ⟨H, hH_an, hH_eq⟩ := exists_analyticAt_sub_eq_linear_sys hw
  let pair : (𝕜 × 𝕜) → (𝕜 × 𝕜) × (𝕜 × 𝕜) := fun q ↦ (q, (0, q.2))
  have hpair_an : AnalyticAt 𝕜 pair (0, 0) :=
    analyticAt_linear_sys (by intros; dsimp [pair]; ext <;> simp)
      (by intros; dsimp [pair]; ext <;> simp) (0, 0)
  let W₁ : 𝕜 × 𝕜 → E := (ContinuousLinearMap.apply 𝕜 E ((1 : 𝕜), 0)) ∘ (H ∘ pair)
  refine ⟨W₁, ((ContinuousLinearMap.apply 𝕜 E ((1 : 𝕜), 0)).analyticAt _).comp
    (hH_an.comp_of_eq hpair_an rfl), ?_⟩
  filter_upwards [hpair_an.continuousAt.tendsto.eventually hH_eq,
    (continuous_snd.tendsto ((0 : 𝕜), (0 : 𝕜))).eventually hw0] with q hHq hq0
  simp only [Pi.zero_apply] at hq0
  have h1 : w q - w (0, q.2) = H (pair q) (q - (0, q.2)) := hHq
  rw [hq0, sub_zero, show q - ((0 : 𝕜), q.2) = q.1 • ((1 : 𝕜), (0 : 𝕜)) by ext <;> simp,
    map_smul] at h1
  exact h1

/-- **Germ uniqueness for homogeneous linear first-order analytic PDE systems**: if
`w : 𝕜 × 𝕜 → E` and operator coefficients `A, B : 𝕜 × 𝕜 → (E →L[𝕜] E)` are analytic at `(0, 0)`
over `[RCLike 𝕜]` and a `𝕜`-Banach space `E`, `w(0, y) = 0` near `0`, and
`∂_x w = A w + B ∂_y w` near `(0, 0)`, then `w =ᶠ[𝓝 (0, 0)] 0`. -/
theorem eventuallyEq_zero_of_linear_firstOrderSystem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {w : 𝕜 × 𝕜 → E} {A B : 𝕜 × 𝕜 → (E →L[𝕜] E)}
    (hw : AnalyticAt 𝕜 w (0, 0)) (hA : AnalyticAt 𝕜 A (0, 0)) (hB : AnalyticAt 𝕜 B (0, 0))
    (hw0 : (fun y ↦ w (0, y)) =ᶠ[𝓝 0] 0)
    (hpde : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ w (x, q.2)) q.1 = A q (w q) + B q (deriv (fun y ↦ w (q.1, y)) q.2)) :
    w =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] 0 := by
  have hpow : ∀ k : ℕ, ∃ W : 𝕜 × 𝕜 → E, AnalyticAt 𝕜 W (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)), w q = q.1 ^ k • W q := by
    intro k; induction k with
    | zero => exact ⟨w, hw, .of_forall fun q ↦ by simp⟩
    | succ m ih =>
      rcases m with _ | m
      · obtain ⟨W₁, hW₁, hW₁ev⟩ := exists_analyticAt_eq_fst_smul_of_snd_zero hw hw0
        exact ⟨W₁, hW₁, hW₁ev.mono fun q hq ↦ by rw [Nat.zero_add, pow_one]; exact hq⟩
      · obtain ⟨W, hW, hWev⟩ := ih
        let W' : 𝕜 × 𝕜 → E := fun q ↦
          ((m + 1 : 𝕜)⁻¹) • (A q (W q) + B q (deriv (fun y ↦ W (q.1, y)) q.2) -
            deriv (fun x ↦ W (x, q.2)) q.1)
        have hW'_an : AnalyticAt 𝕜 W' (0, 0) :=
          analyticAt_const.smul
            ((((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)).analyticAt_bilinear _).comp₂ hA hW).add
              (((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)).analyticAt_bilinear _).comp₂ hB
                (analyticAt_partial_snd_sys hW)) |>.sub
              (analyticAt_partial_fst_sys hW))
        refine ⟨W', hW'_an, ?_⟩
        let R : 𝕜 × 𝕜 → E := fun q ↦ (m + 1 : 𝕜) • W q -
          q.1 • (A q (W q) + B q (deriv (fun y ↦ W (q.1, y)) q.2) -
            deriv (fun x ↦ W (x, q.2)) q.1)
        have hR_cont : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)), ContinuousAt R q :=
          ((analyticAt_const.smul hW).sub (analyticAt_fst.smul
            ((((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)).analyticAt_bilinear _).comp₂ hA hW).add
              (((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)).analyticAt_bilinear _).comp₂ hB
                (analyticAt_partial_snd_sys hW)) |>.sub
              (analyticAt_partial_fst_sys hW)))).eventually_analyticAt.mono fun _ hq ↦
                hq.continuousAt
        have hmul_zero : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)), q.1 ^ m • R q = 0 := by
          obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp
            (hpde.and (hWev.and hW.eventually_analyticAt))
          filter_upwards [hU_open.mem_nhds h0U] with q hq
          have hpde_q := (hU_sub q hq).1
          have hWx : HasDerivAt (fun x ↦ w (x, q.2))
              (q.1 ^ (m + 1) • deriv (fun x ↦ W (x, q.2)) q.1 +
                (((m + 1 : ℕ) : 𝕜) * q.1 ^ m) • W q) q.1 :=
            (((by simpa using hasDerivAt_pow (m + 1) q.1 :
              HasDerivAt (fun x : 𝕜 ↦ x ^ (m + 1)) (((m + 1 : ℕ) : 𝕜) * q.1 ^ m) q.1).smul
              (hasDerivAt_partial_fst_sys
                (hU_sub q hq).2.2.differentiableAt)).congr_of_eventuallyEq
                (((continuous_id.prodMk continuous_const).continuousAt.eventually
                  (hU_open.mem_nhds hq)).mono fun x hx ↦ (hU_sub (x, q.2) hx).2.1))
          have hWy : HasDerivAt (fun y ↦ w (q.1, y))
              (q.1 ^ (m + 1) • deriv (fun y ↦ W (q.1, y)) q.2) q.2 :=
            ((hasDerivAt_partial_snd_sys (hU_sub q hq).2.2.differentiableAt).const_smul
              (q.1 ^ (m + 1))).congr_of_eventuallyEq
              (((continuous_const.prodMk continuous_id).continuousAt.eventually
                (hU_open.mem_nhds hq)).mono fun y hy ↦ (hU_sub (q.1, y) hy).2.1)
          rw [hWx.deriv, hWy.deriv, (hU_sub q hq).2.1, map_smul, map_smul] at hpde_q
          have hpow1 : q.1 ^ (m + 1) = q.1 ^ m * q.1 := pow_succ q.1 m
          have hcm : ((m + 1 : ℕ) : 𝕜) = (m + 1 : 𝕜) := by push_cast; rfl
          rw [hcm] at hpde_q
          dsimp only [R]
          calc q.1 ^ m • ((m + 1 : 𝕜) • W q -
                q.1 • (A q (W q) + B q (deriv (fun y ↦ W (q.1, y)) q.2) -
                  deriv (fun x ↦ W (x, q.2)) q.1))
              = (q.1 ^ m * (m + 1 : 𝕜)) • W q -
                  (q.1 ^ m * q.1) • (A q (W q) + B q (deriv (fun y ↦ W (q.1, y)) q.2) -
                    deriv (fun x ↦ W (x, q.2)) q.1) := by
                rw [smul_sub, smul_smul, smul_smul]
            _ = (q.1 ^ (m + 1) • deriv (fun x ↦ W (x, q.2)) q.1 +
                    ((m + 1 : 𝕜) * q.1 ^ m) • W q) -
                  (q.1 ^ (m + 1) • A q (W q) +
                    q.1 ^ (m + 1) • B q (deriv (fun y ↦ W (q.1, y)) q.2)) := by
                rw [← hpow1, mul_comm (q.1 ^ m) (m + 1 : 𝕜), smul_sub, smul_add]; abel
            _ = 0 := sub_eq_zero.mpr hpde_q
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
              exact (smul_eq_zero.mp (hball hn_ball).1).resolve_left
                (pow_ne_zero m (RCLike.ofReal_ne_zero.mpr hinv_pos.ne'))
            have hval : R (0, q.2) = 0 := tendsto_nhds_unique
              (((hball hq_dist).2.2.tendsto.comp hlim).congr' hev_zero) tendsto_const_nhds
            rwa [hq_eq] at hval
          · exact (smul_eq_zero.mp (hball (mem_ball.mp hq)).1).resolve_left (pow_ne_zero m hq1)
        have hWq : W q = q.1 • W' q := by
          have hne : (m + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          have hW_sub := sub_eq_zero.mp hRq
          dsimp only [W']
          rw [smul_comm, ← hW_sub, inv_smul_smul₀ hne]
        rw [(hball (mem_ball.mp hq)).2.1, hWq, smul_smul, ← pow_succ]
  rw [hw.eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul]
  intro v
  by_cases hv1 : v.1 = 0
  · have hc : Continuous (fun t : 𝕜 ↦ t * v.2) := continuous_id.mul continuous_const
    filter_upwards [(by simpa using hc.tendsto 0 :
      Tendsto (fun t : 𝕜 ↦ t * v.2) (𝓝 0) (𝓝 0)).eventually hw0] with t ht
    simpa [show ((0 : 𝕜), (0 : 𝕜)) + t • v = (0, t * v.2) by ext <;> simp [hv1, smul_eq_mul]]
      using ht
  · let g : 𝕜 → E := fun t ↦ w ((0, 0) + t • v)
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
    refine ⟨fun t ↦ v.1 ^ (k + 1) • W ((0, 0) + t • v),
      analyticAt_const.smul (hW.comp_of_eq
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)), ?_⟩
    have hc : Continuous (fun t : 𝕜 ↦ ((0 : 𝕜), (0 : 𝕜)) + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(by simpa using hc.tendsto 0 :
      Tendsto (fun t : 𝕜 ↦ (0, 0) + t • v) (𝓝 0) (𝓝 (0, 0))).eventually hWev] with t ht
    have h0t : (((0 : 𝕜), (0 : 𝕜)) + t • v).1 = t * v.1 := by simp [smul_eq_mul]
    dsimp only [g]; rw [ht, h0t, sub_zero, mul_pow, mul_smul]

/-- **Germ uniqueness for first-order nonlinear analytic PDE systems**: if
`p₁, p₂ : 𝕜 × 𝕜 → E` are analytic at `(0, 0)` over `[RCLike 𝕜]` and a `𝕜`-Banach space `E`,
agree along `x = 0` near `y = 0`, and solve the same first-order nonlinear system
`∂_x p = F(x, y, p, ∂_y p)` near `(0, 0)` where `F` is analytic at `(0, 0, t 0, deriv t 0)`, then
`p₁ =ᶠ[𝓝 (0, 0)] p₂`. -/
theorem eventuallyEq_of_firstOrderCauchySystem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : 𝕜 × 𝕜 × E × E → E} {t : 𝕜 → E} {p₁ p₂ : 𝕜 × 𝕜 → E}
    (hF : AnalyticAt 𝕜 F (0, 0, t 0, deriv t 0))
    (hp₁ : AnalyticAt 𝕜 p₁ (0, 0)) (hp₂ : AnalyticAt 𝕜 p₂ (0, 0))
    (hinit₁ : (fun y ↦ p₁ (0, y)) =ᶠ[𝓝 0] t) (hinit₂ : (fun y ↦ p₂ (0, y)) =ᶠ[𝓝 0] t)
    (hpde₁ : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p₁ (x, q.2)) q.1 = F (q.1, q.2, p₁ q, deriv (fun y ↦ p₁ (q.1, y)) q.2))
    (hpde₂ : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p₂ (x, q.2)) q.1 = F (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2)) :
    p₁ =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] p₂ := by
  let c₀ : 𝕜 × 𝕜 × E × E := (0, 0, t 0, deriv t 0)
  obtain ⟨H, hH_an, hH_eq⟩ := exists_analyticAt_sub_eq_linear_sys hF
  let z₁ : 𝕜 × 𝕜 → 𝕜 × 𝕜 × E × E := fun q ↦ (q.1, q.2, p₁ q, deriv (fun y ↦ p₁ (q.1, y)) q.2)
  let z₂ : 𝕜 × 𝕜 → 𝕜 × 𝕜 × E × E := fun q ↦ (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2)
  have hz₁_0 : z₁ (0, 0) = c₀ := by simp [z₁, c₀, hinit₁.self_of_nhds, hinit₁.deriv_eq]
  have hz₂_0 : z₂ (0, 0) = c₀ := by simp [z₂, c₀, hinit₂.self_of_nhds, hinit₂.deriv_eq]
  have hz₁_an : AnalyticAt 𝕜 z₁ (0, 0) :=
    analyticAt_fst.prod (analyticAt_snd.prod (hp₁.prod (analyticAt_partial_snd_sys hp₁)))
  have hz₂_an : AnalyticAt 𝕜 z₂ (0, 0) :=
    analyticAt_fst.prod (analyticAt_snd.prod (hp₂.prod (analyticAt_partial_snd_sys hp₂)))
  have hHz_an : AnalyticAt 𝕜 (fun q ↦ H (z₁ q, z₂ q)) (0, 0) :=
    hH_an.comp_of_eq (hz₁_an.prod hz₂_an) (Prod.ext hz₁_0 hz₂_0)
  let ιp : E →L[𝕜] (𝕜 × 𝕜 × E × E) :=
    (0 : E →L[𝕜] 𝕜).prod ((0 : E →L[𝕜] 𝕜).prod ((ContinuousLinearMap.id 𝕜 E).prod 0))
  let ιy : E →L[𝕜] (𝕜 × 𝕜 × E × E) :=
    (0 : E →L[𝕜] 𝕜).prod ((0 : E →L[𝕜] 𝕜).prod ((0 : E →L[𝕜] E).prod (ContinuousLinearMap.id 𝕜 E)))
  let A : 𝕜 × 𝕜 → (E →L[𝕜] E) := fun q ↦ (H (z₁ q, z₂ q)).comp ιp
  let B : 𝕜 × 𝕜 → (E →L[𝕜] E) := fun q ↦ (H (z₁ q, z₂ q)).comp ιy
  have hA_an : AnalyticAt 𝕜 A (0, 0) :=
    (((ContinuousLinearMap.compL 𝕜 E (𝕜 × 𝕜 × E × E) E).flip ιp).analyticAt _).comp hHz_an
  have hB_an : AnalyticAt 𝕜 B (0, 0) :=
    (((ContinuousLinearMap.compL 𝕜 E (𝕜 × 𝕜 × E × E) E).flip ιy).analyticAt _).comp hHz_an
  let w : 𝕜 × 𝕜 → E := p₁ - p₂
  have hpair_tend : Tendsto (fun q ↦ (z₁ q, z₂ q)) (𝓝 (0, 0)) (𝓝 (c₀, c₀)) := by
    simpa [hz₁_0, hz₂_0] using (hz₁_an.prod hz₂_an).continuousAt.tendsto
  have hlin : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ w (x, q.2)) q.1 = A q (w q) + B q (deriv (fun y ↦ w (q.1, y)) q.2) := by
    filter_upwards [hpde₁, hpde₂, hp₁.eventually_analyticAt, hp₂.eventually_analyticAt,
      hpair_tend.eventually hH_eq] with q hq1 hq2 han1 han2 hHq
    have hdx : deriv (fun x ↦ w (x, q.2)) q.1 =
        deriv (fun x ↦ p₁ (x, q.2)) q.1 - deriv (fun x ↦ p₂ (x, q.2)) q.1 :=
      ((hasDerivAt_partial_fst_sys han1.differentiableAt).sub
        (hasDerivAt_partial_fst_sys han2.differentiableAt)).deriv
    have hdy : deriv (fun y ↦ w (q.1, y)) q.2 =
        deriv (fun y ↦ p₁ (q.1, y)) q.2 - deriv (fun y ↦ p₂ (q.1, y)) q.2 :=
      ((hasDerivAt_partial_snd_sys han1.differentiableAt).sub
        (hasDerivAt_partial_snd_sys han2.differentiableAt)).deriv
    have hdiff_z : z₁ q - z₂ q = ιp (w q) + ιy (deriv (fun y ↦ w (q.1, y)) q.2) := by
      rw [hdy]; ext <;> simp [z₁, z₂, w, ιp, ιy]
    rw [hdx, hq1, hq2]; change F (z₁ q) - F (z₂ q) = _
    rw [hHq, hdiff_z, map_add]; rfl
  exact (eventuallyEq_zero_of_linear_firstOrderSystem (hp₁.sub hp₂) hA_an hB_an
    ((hinit₁.sub hinit₂).trans (.of_forall fun _ ↦ sub_self _)) hlin).mono
    fun _ hq ↦ sub_eq_zero.mp hq

private lemma eventuallyEq_of_firstOrderCauchySystem_at {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : 𝕜 × 𝕜 × E × E → E} {t : 𝕜 → E} {p₁ p₂ : 𝕜 × 𝕜 → E} {x₀ y₀ : 𝕜}
    (hF : AnalyticAt 𝕜 F (x₀, y₀, t y₀, deriv t y₀))
    (hp₁ : AnalyticAt 𝕜 p₁ (x₀, y₀)) (hp₂ : AnalyticAt 𝕜 p₂ (x₀, y₀))
    (hinit₁ : (fun y ↦ p₁ (x₀, y)) =ᶠ[𝓝 y₀] t) (hinit₂ : (fun y ↦ p₂ (x₀, y)) =ᶠ[𝓝 y₀] t)
    (hpde₁ : ∀ᶠ q in 𝓝 (x₀, y₀),
      deriv (fun x ↦ p₁ (x, q.2)) q.1 = F (q.1, q.2, p₁ q, deriv (fun y ↦ p₁ (q.1, y)) q.2))
    (hpde₂ : ∀ᶠ q in 𝓝 (x₀, y₀),
      deriv (fun x ↦ p₂ (x, q.2)) q.1 = F (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2)) :
    p₁ =ᶠ[𝓝 (x₀, y₀)] p₂ := by
  let tr : 𝕜 × 𝕜 → 𝕜 × 𝕜 := fun q ↦ (x₀ + q.1, y₀ + q.2)
  let trInv : 𝕜 × 𝕜 → 𝕜 × 𝕜 := fun q ↦ (q.1 - x₀, q.2 - y₀)
  let p₁' : 𝕜 × 𝕜 → E := p₁ ∘ tr
  let p₂' : 𝕜 × 𝕜 → E := p₂ ∘ tr
  let t' : 𝕜 → E := fun y ↦ t (y₀ + y)
  let F' : 𝕜 × 𝕜 × E × E → E := fun z ↦ F (x₀ + z.1, y₀ + z.2.1, z.2.2.1, z.2.2.2)
  have htr_an : AnalyticAt 𝕜 tr (0, 0) :=
    (analyticAt_const.add analyticAt_fst).prod (analyticAt_const.add analyticAt_snd)
  have htr_0 : tr (0, 0) = (x₀, y₀) := by simp [tr]
  have htr_tend : Tendsto tr (𝓝 ((0 : 𝕜), (0 : 𝕜))) (𝓝 (x₀, y₀)) :=
    htr_0 ▸ htr_an.continuousAt.tendsto
  have hty₀ : deriv t' 0 = deriv t y₀ := by
    simpa [t', add_zero] using deriv_comp_const_add t y₀ 0
  have hF'_an : AnalyticAt 𝕜 F' (0, 0, t' 0, deriv t' 0) := by
    have hlin : AnalyticAt 𝕜 (fun z : 𝕜 × 𝕜 × E × E ↦ (x₀ + z.1, y₀ + z.2.1, z.2.2.1, z.2.2.2))
        (0, 0, t' 0, deriv t' 0) :=
      (analyticAt_const.add analyticAt_fst).prod
        ((analyticAt_const.add (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_snd.comp analyticAt_snd))
    refine hF.comp_of_eq hlin ?_
    simp [t', hty₀]
  have hp₁'_an : AnalyticAt 𝕜 p₁' (0, 0) := hp₁.comp_of_eq htr_an htr_0
  have hp₂'_an : AnalyticAt 𝕜 p₂' (0, 0) := hp₂.comp_of_eq htr_an htr_0
  have hshift_y : Tendsto (fun y : 𝕜 ↦ y₀ + y) (𝓝 0) (𝓝 y₀) := by
    have hcont : ContinuousAt (fun y : 𝕜 ↦ y₀ + y) 0 := continuousAt_const.add continuousAt_id
    simpa using hcont.tendsto
  have hinit₁' : (fun y ↦ p₁' (0, y)) =ᶠ[𝓝 0] t' :=
    (hshift_y.eventually hinit₁).mono fun y hy ↦ by simpa [p₁', tr, t'] using hy
  have hinit₂' : (fun y ↦ p₂' (0, y)) =ᶠ[𝓝 0] t' :=
    (hshift_y.eventually hinit₂).mono fun y hy ↦ by simpa [p₂', tr, t'] using hy
  have hpde₁' : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p₁' (x, q.2)) q.1 =
        F' (q.1, q.2, p₁' q, deriv (fun y ↦ p₁' (q.1, y)) q.2) := by
    filter_upwards [htr_tend.eventually hpde₁] with q hq
    have hdx : deriv (fun x ↦ p₁' (x, q.2)) q.1 = deriv (fun x ↦ p₁ (x, y₀ + q.2)) (x₀ + q.1) :=
      deriv_comp_const_add (fun x ↦ p₁ (x, y₀ + q.2)) x₀ q.1
    have hdy : deriv (fun y ↦ p₁' (q.1, y)) q.2 = deriv (fun y ↦ p₁ (x₀ + q.1, y)) (y₀ + q.2) :=
      deriv_comp_const_add (fun y ↦ p₁ (x₀ + q.1, y)) y₀ q.2
    rw [hdx, hdy]; exact hq
  have hpde₂' : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p₂' (x, q.2)) q.1 =
        F' (q.1, q.2, p₂' q, deriv (fun y ↦ p₂' (q.1, y)) q.2) := by
    filter_upwards [htr_tend.eventually hpde₂] with q hq
    have hdx : deriv (fun x ↦ p₂' (x, q.2)) q.1 = deriv (fun x ↦ p₂ (x, y₀ + q.2)) (x₀ + q.1) :=
      deriv_comp_const_add (fun x ↦ p₂ (x, y₀ + q.2)) x₀ q.1
    have hdy : deriv (fun y ↦ p₂' (q.1, y)) q.2 = deriv (fun y ↦ p₂ (x₀ + q.1, y)) (y₀ + q.2) :=
      deriv_comp_const_add (fun y ↦ p₂ (x₀ + q.1, y)) y₀ q.2
    rw [hdx, hdy]; exact hq
  have heq' := eventuallyEq_of_firstOrderCauchySystem hF'_an hp₁'_an hp₂'_an hinit₁' hinit₂'
    hpde₁' hpde₂'
  have hinv_t : Tendsto trInv (𝓝 (x₀, y₀)) (𝓝 ((0 : 𝕜), (0 : 𝕜))) := by
    have : Continuous trInv := by dsimp [trInv]; fun_prop
    simpa [trInv] using this.tendsto (x₀, y₀)
  filter_upwards [hinv_t.eventually heq'] with q hq
  simpa [p₁', p₂', tr, trInv] using hq

/-- **Global uniqueness on preconnected domains**: if `p₁, p₂ : 𝕜 × 𝕜 → E` are analytic on a
preconnected set `Ω` containing `(x₀, y₀)`, agree along `x = x₀` near `y₀`, and solve the
nonlinear first-order Cauchy system `∂_x p = F(x, y, p, ∂_y p)` near `(x₀, y₀)` with `F` analytic
at `(x₀, y₀, t y₀, deriv t y₀)`, then `p₁ = p₂` on all of `Ω`. -/
theorem eqOn_of_firstOrderCauchySystem_preconnected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {Ω : Set (𝕜 × 𝕜)} (hΩ_conn : IsPreconnected Ω)
    {x₀ y₀ : 𝕜} (h0 : (x₀, y₀) ∈ Ω)
    {F : 𝕜 × 𝕜 × E × E → E} {t : 𝕜 → E} {p₁ p₂ : 𝕜 × 𝕜 → E}
    (hF : AnalyticAt 𝕜 F (x₀, y₀, t y₀, deriv t y₀))
    (hp₁ : AnalyticOnNhd 𝕜 p₁ Ω) (hp₂ : AnalyticOnNhd 𝕜 p₂ Ω)
    (hinit₁ : (fun y ↦ p₁ (x₀, y)) =ᶠ[𝓝 y₀] t) (hinit₂ : (fun y ↦ p₂ (x₀, y)) =ᶠ[𝓝 y₀] t)
    (hpde₁ : ∀ᶠ q in 𝓝 (x₀, y₀),
      deriv (fun x ↦ p₁ (x, q.2)) q.1 = F (q.1, q.2, p₁ q, deriv (fun y ↦ p₁ (q.1, y)) q.2))
    (hpde₂ : ∀ᶠ q in 𝓝 (x₀, y₀),
      deriv (fun x ↦ p₂ (x, q.2)) q.1 = F (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2)) :
    EqOn p₁ p₂ Ω := by
  have hev := eventuallyEq_of_firstOrderCauchySystem_at hF (hp₁ _ h0) (hp₂ _ h0) hinit₁ hinit₂
    hpde₁ hpde₂
  exact hp₁.eqOn_of_preconnected_of_eventuallyEq hp₂ hΩ_conn h0 hev

/-- **Uniqueness across sets with preconnected dense interior**: if `S ⊆ closure (interior S)` has
preconnected interior and contains `(x₀, y₀)`, `p₁, p₂ : 𝕜 × 𝕜 → E` are analytic at every point of
`S`, agree along `x = x₀` near `y₀`, and solve `∂_x p = F(x, y, p, ∂_y p)` on `interior S` with
`F` analytic at `(x₀, y₀, t y₀, deriv t y₀)`, then `p₁ = p₂` on all of `S`. -/
theorem eqOn_of_firstOrderCauchySystem_closure_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {S : Set (𝕜 × 𝕜)} (hS_conn : IsPreconnected (interior S)) (hS_dense : S ⊆ closure (interior S))
    {x₀ y₀ : 𝕜} (h0 : (x₀, y₀) ∈ S)
    {F : 𝕜 × 𝕜 × E × E → E} {t : 𝕜 → E} {p₁ p₂ : 𝕜 × 𝕜 → E}
    (hF : AnalyticAt 𝕜 F (x₀, y₀, t y₀, deriv t y₀))
    (hp₁ : AnalyticOnNhd 𝕜 p₁ S) (hp₂ : AnalyticOnNhd 𝕜 p₂ S)
    (hinit₁ : (fun y ↦ p₁ (x₀, y)) =ᶠ[𝓝 y₀] t) (hinit₂ : (fun y ↦ p₂ (x₀, y)) =ᶠ[𝓝 y₀] t)
    (hpde₁ : ∀ q ∈ interior S,
      deriv (fun x ↦ p₁ (x, q.2)) q.1 = F (q.1, q.2, p₁ q, deriv (fun y ↦ p₁ (q.1, y)) q.2))
    (hpde₂ : ∀ q ∈ interior S,
      deriv (fun x ↦ p₂ (x, q.2)) q.1 = F (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2)) :
    EqOn p₁ p₂ S := by
  have hG_ext : ∀ {p : 𝕜 × 𝕜 → E}, AnalyticAt 𝕜 p (x₀, y₀) →
      (fun y ↦ p (x₀, y)) =ᶠ[𝓝 y₀] t →
      (∀ q ∈ interior S,
        deriv (fun x ↦ p (x, q.2)) q.1 = F (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2)) →
      ∀ᶠ q in 𝓝 (x₀, y₀),
        deriv (fun x ↦ p (x, q.2)) q.1 = F (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2) := by
    intro p hp hinit hpde
    let z : 𝕜 × 𝕜 → 𝕜 × 𝕜 × E × E := fun q ↦ (q.1, q.2, p q, deriv (fun y ↦ p (q.1, y)) q.2)
    have hz0 : z (x₀, y₀) = (x₀, y₀, t y₀, deriv t y₀) := by
      simp [z, hinit.self_of_nhds, hinit.deriv_eq]
    have hz_an : AnalyticAt 𝕜 z (x₀, y₀) :=
      analyticAt_fst.prod (analyticAt_snd.prod (hp.prod (analyticAt_partial_snd_sys hp)))
    let G : 𝕜 × 𝕜 → E := fun q ↦ deriv (fun x ↦ p (x, q.2)) q.1 - F (z q)
    have hG_an : AnalyticAt 𝕜 G (x₀, y₀) :=
      (analyticAt_partial_fst_sys hp).sub (hF.comp_of_eq hz_an hz0)
    obtain ⟨r, hr, hG_ball⟩ := hG_an.exists_ball_analyticOnNhd
    obtain ⟨q₁, hq₁_ball, hq₁_int⟩ :=
      mem_closure_iff.mp (hS_dense h0) (ball (x₀, y₀) r) isOpen_ball (mem_ball_self hr)
    have hG_ev : G =ᶠ[𝓝 q₁] 0 := by
      filter_upwards [(isOpen_ball.inter isOpen_interior).mem_nhds ⟨hq₁_ball, hq₁_int⟩]
        with q ⟨_, hq_int⟩
      exact sub_eq_zero.mpr (hpde q hq_int)
    have hG_zero : EqOn G 0 (ball (x₀, y₀) r) :=
      hG_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
        hq₁_ball hG_ev
    filter_upwards [ball_mem_nhds (x₀, y₀) hr] with q hq
    exact sub_eq_zero.mp (hG_zero hq)
  have hev := eventuallyEq_of_firstOrderCauchySystem_at hF (hp₁ _ h0) (hp₂ _ h0) hinit₁ hinit₂
    (hG_ext (hp₁ _ h0) hinit₁ hpde₁) (hG_ext (hp₂ _ h0) hinit₂ hpde₂)
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp hev
  obtain ⟨q₂, hq₂_U, hq₂_int⟩ := mem_closure_iff.mp (hS_dense h0) U hU_open h0U
  have hev_int : p₁ =ᶠ[𝓝 q₂] p₂ := by
    filter_upwards [hU_open.mem_nhds hq₂_U] with q hq
    exact hU_sub q hq
  have heq_int : EqOn p₁ p₂ (interior S) :=
    (hp₁.mono interior_subset).eqOn_of_preconnected_of_eventuallyEq (hp₂.mono interior_subset)
      hS_conn hq₂_int hev_int
  intro q hq
  have _ : (𝓝[interior S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hS_dense hq)
  exact tendsto_nhds_unique ((hp₁ q hq).continuousAt.continuousWithinAt.tendsto)
    ((hp₂ q hq).continuousAt.continuousWithinAt.tendsto.congr'
      (eventually_nhdsWithin_of_forall fun _ hz ↦ (heq_int hz).symm))

/-- **Coupled wave-system uniqueness witness** over `[RCLike 𝕜]`: any analytic solution
`p : 𝕜 × 𝕜 → 𝕜 × 𝕜` of the coupled linear first-order system `∂_x p = (∂_y p₂, ∂_y p₁)` with
`p(0, y) = (y, 0)` near `y = 0` coincides identically with `(x, y) ↦ (y, x)` on all of `𝕜 × 𝕜`. -/
theorem eqOn_coupled_wave_system_witness {p : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    (hp : AnalyticOnNhd 𝕜 p univ) (hinit : (fun y ↦ p (0, y)) =ᶠ[𝓝 0] fun y ↦ (y, 0))
    (hpde : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv (fun x ↦ p (x, q.2)) q.1 =
        ((deriv (fun y ↦ p (q.1, y)) q.2).2, (deriv (fun y ↦ p (q.1, y)) q.2).1)) :
    EqOn p (fun q ↦ (q.2, q.1)) univ := by
  let p₂ : 𝕜 × 𝕜 → 𝕜 × 𝕜 := fun q ↦ (q.2, q.1)
  let F : 𝕜 × 𝕜 × (𝕜 × 𝕜) × (𝕜 × 𝕜) → 𝕜 × 𝕜 := fun z ↦ (z.2.2.2.2, z.2.2.2.1)
  have hF : AnalyticAt 𝕜 F (0, 0, (0, 0), deriv (fun y : 𝕜 ↦ (y, (0 : 𝕜))) 0) :=
    (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).prod
      (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))
  have hp₂ : AnalyticOnNhd 𝕜 p₂ univ := fun _ _ ↦ analyticAt_snd.prod analyticAt_fst
  have hpde₂ : ∀ q : 𝕜 × 𝕜, deriv (fun x ↦ p₂ (x, q.2)) q.1 =
      F (q.1, q.2, p₂ q, deriv (fun y ↦ p₂ (q.1, y)) q.2) := fun q ↦ by
    have hdx : HasDerivAt (fun x : 𝕜 ↦ p₂ (x, q.2)) (0, 1) q.1 :=
      (hasDerivAt_const q.1 q.2).prodMk (hasDerivAt_id q.1)
    have hdy : HasDerivAt (fun y : 𝕜 ↦ p₂ (q.1, y)) (1, 0) q.2 :=
      (hasDerivAt_id q.2).prodMk (hasDerivAt_const q.2 q.1)
    simp [hdx.deriv, hdy.deriv, F]
  exact eqOn_of_firstOrderCauchySystem_preconnected (convex_univ.isPreconnected)
    (mem_univ _) hF hp hp₂ hinit (.of_forall fun _ ↦ rfl) hpde (.of_forall hpde₂)

/-- **Singular-coefficient system non-uniqueness witness** over `[RCLike 𝕜]`: when the principal
`∂_x`-coefficient vanishes along `x = 0` (`x • ∂_x p = p` with `p(0, y) = 0`), both `p₁ = 0` and
`p₂(x, y) = (x, x)` are analytic at `(0, 0)` and satisfy the system everywhere on `𝕜 × 𝕜`, yet
their germs at `(0, 0)` are distinct. -/
theorem not_unique_singular_firstOrderSystem_witness :
    let p₁ : 𝕜 × 𝕜 → 𝕜 × 𝕜 := fun _ ↦ (0, 0)
    let p₂ : 𝕜 × 𝕜 → 𝕜 × 𝕜 := fun q ↦ (q.1, q.1)
    AnalyticAt 𝕜 p₁ (0, 0) ∧ AnalyticAt 𝕜 p₂ (0, 0) ∧
      (∀ y : 𝕜, p₁ (0, y) = (0, 0) ∧ p₂ (0, y) = (0, 0)) ∧
      (∀ q : 𝕜 × 𝕜, q.1 • deriv (fun x ↦ p₁ (x, q.2)) q.1 = p₁ q ∧
        q.1 • deriv (fun x ↦ p₂ (x, q.2)) q.1 = p₂ q) ∧
      ¬ (p₁ =ᶠ[𝓝 ((0 : 𝕜), (0 : 𝕜))] p₂) := by
  refine ⟨analyticAt_const, analyticAt_fst.prod analyticAt_fst, fun _ ↦ ⟨rfl, rfl⟩,
    fun q ↦ ⟨by change q.1 • deriv (fun _ : 𝕜 ↦ ((0 : 𝕜), (0 : 𝕜))) q.1 = ((0 : 𝕜), (0 : 𝕜))
                rw [deriv_const, smul_zero]; rfl, ?_⟩, fun heq ↦ ?_⟩
  · have hd : HasDerivAt (fun x : 𝕜 ↦ (x, x)) (1, 1) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_id q.1)
    simp [hd.deriv]
  · have h1 : (fun _ : 𝕜 ↦ ((0 : 𝕜), (0 : 𝕜))) =ᶠ[𝓝 0] fun x : 𝕜 ↦ (x, x) :=
      ((continuous_id.prodMk continuous_const).tendsto (0 : 𝕜)).eventually heq
    have hd1 := congrArg Prod.fst h1.deriv_eq
    have hd0 : deriv (fun x : 𝕜 ↦ (x, x)) (0 : 𝕜) = (1, 1) :=
      ((hasDerivAt_id (0 : 𝕜)).prodMk (hasDerivAt_id (0 : 𝕜))).deriv
    simp [hd0] at hd1

end SystemUniqueness

end PDE
