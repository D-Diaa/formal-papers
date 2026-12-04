/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceSpectrum

import PaperLib.Analysis.PDE.CollarCommutator
import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexDilationLimit
import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexExhaustion
import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexTraceLimit
import PaperLib.Analysis.PolyhedralSteklovRegularity.FractionalShift
import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceShift
import PaperLib.Analysis.PolyhedralSteklovRegularity.HilbertWeakLimit
import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothBochnerReilly
import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothConvexGeometry
import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothRobinRegularity
import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

/-!
# Convex Steklov `H²` and `H^{1+s}` Shift Regularity

This module proves the global `H²` regularity bound (`exists_convex_steklov_h2_bound`) and the
fractional `H^{1+s}` shift (`exists_convex_steklov_shift`, `0 < s < 1`) for Steklov eigenfunctions
on arbitrary bounded convex Lipschitz domains `Ω ⊂ WithLp 2 (ℝ × E)`:

1. **Centered convex limit identification**: passing the shifted Robin weak formulation on a smooth
   convex exhaustion `Ω_k ↑ Ω₀` to the limit and identifying `u_lim = u₀` by limiting Robin
   coercivity.
2. **Centered convex `W^{2,2}` regularity**: solving shifted Robin problems in `W^{3,2}(Ω_k)`,
   applying the uniform Bochner–Reilly `H²` a priori bound, extracting a Rellich–Kondrachov limit
   of the dilated pullbacks, passing the energy and Hessian bounds to the limit, and assembling a
   `W^{2,2}(Ω₀)` lift via weak Hilbert compactness.
3. **General convex `H²` and `H^{1+s}` bounds**: reducing an arbitrary bounded convex Lipschitz
   domain to the centered case by translation.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Module
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace Pointwise

open PaperLib

namespace TauCeti

/-! ### Section 1: Centered convex Steklov `H²` regularity -/

section CenteredConvexSteklov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper bounding `‖W1p.value u‖ ≤ ‖u‖`. -/
private theorem norm_value_le_w1p_norm {Ω : Opens (WithLp 2 (ℝ × E))} (u : W1p volume Ω 2) :
    ‖W1p.value u‖ ≤ ‖u‖ := by
  have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hle : ‖W1p.value u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖W1p.gradient u‖]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

/-- Helper bounding `‖W1p.gradient u‖ ≤ ‖u‖`. -/
private theorem norm_gradient_le_w1p_norm {Ω : Opens (WithLp 2 (ℝ × E))} (u : W1p volume Ω 2) :
    ‖W1p.gradient u‖ ≤ ‖u‖ := by
  have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hle : ‖W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖W1p.value u‖]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

/-- Real `L²` inner product as an integral of pointwise product, polymorphic in `μ`. -/
private theorem l2_inner_eq_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- Real `L²` squared norm as an integral of pointwise square, polymorphic in `μ`. -/
private theorem l2_norm_sq_eq_integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [sq])

/-- Real `L²` inner product with the second factor replaced by an a.e. equal function. -/
private theorem l2_inner_eq_integral_mul_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℝ 2 μ) {h : X → ℝ} (hgh : (g : X → ℝ) =ᵐ[μ] h) :
    ⟪f, g⟫_ℝ = ∫ x, f x * h x ∂μ := by
  rw [l2_inner_eq_integral_mul]
  exact integral_congr_ae (hgh.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])

/-- Polymorphic inner-product identity `‖a - b‖² = ⟪a, a - b⟫ - ⟪b, a - b⟫`. -/
private theorem sub_norm_sq_eq_inner_sub_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    ‖a - b‖ ^ 2 = ⟪a, a - b⟫_ℝ - ⟪b, a - b⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left]

/-- Passing the shifted Robin weak formulation against a test function `ψ ∈ 𝓓(⊤, ℝ)` along an
exhausting sequence of smooth convex domains. -/
private theorem centered_robin_limit_test_eq
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex' : SmoothConvexExhaustion Ω₀ r R)
    (hr : 0 < r) (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {Lk : ℕ → ℝ≥0}
    (hΩk' : ∀ n, (ex'.domain n : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith (Lk n))
    {σ : ℝ} {u₀ u_lim : W1p volume Ω₀ 2}
    {u' : ∀ n, W1p volume (ex'.domain n) 2} {w' : ℕ → W1p volume Ω₀ 2} {B0 : ℝ}
    (hB0_nn : 0 ≤ B0) (hu'_bd : ∀ n, ‖u' n‖ ≤ B0)
    (hu'_eq : ∀ n (v : W1p volume (ex'.domain n) 2),
      robinBilinearForm (hΩk' n) (ex'.isSmoothConvex n).isBounded
        (robinShift E (r / 2) R σ) σ (u' n) v =
        robinShift E (r / 2) R σ *
          ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀), W1p.value v⟫_ℝ)
    (hw'_grad : ∀ n, W1p.gradient (w' n) =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ex'.scale n • W1p.gradient (u' n) (ex'.scale n • x))
    (hw'_lim : Tendsto w' atTop (𝓝 u_lim))
    (hu'_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K → K ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun n ↦ ∫ x in K, (W1p.value (u' n) x - W1p.value u_lim x) ^ 2) atTop (𝓝 0))
    (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let vψ := W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    ⟪W1p.gradient u_lim, W1p.gradient vψ⟫_ℝ +
        robinShift E (r / 2) R σ * ⟪W1p.value u_lim, W1p.value vψ⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
              (Metric.isBounded_ball.subset hsub) u_lim,
            W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
              (Metric.isBounded_ball.subset hsub) vψ⟫_ℝ =
      robinShift E (r / 2) R σ * ⟪W1p.value u₀, W1p.value vψ⟫_ℝ := by
  dsimp only
  have hb₀ : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))) := Metric.isBounded_ball.subset hsub
  have h0 : (0 : WithLp 2 (ℝ × E)) ∈ (Ω₀ : Set (WithLp 2 (ℝ × E))) :=
    hball (Metric.mem_ball_self hr)
  let Λ : ℝ := robinShift E (r / 2) R σ
  let vψ : W1p volume Ω₀ 2 := W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  let vψn : ∀ n, W1p volume (ex'.domain n) 2 := fun n ↦ W1p.restrictL (ex'.subsetDomain n) vψ
  have hval_sub_lim : Tendsto (fun n ↦
      ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u_lim)‖) atTop (𝓝 0) :=
    ex'.tendsto_norm_value_sub_restrictL hΩ₀_conv hball hsub hB0_nn hu'_bd hu'_cpt
  have hu'_grad_bd : ∀ n, ‖W1p.gradient (u' n)‖ ≤ B0 := fun n ↦
    (norm_gradient_le_w1p_norm (u' n)).trans (hu'_bd n)
  have hvψ_val : W1p.value vψ =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      (ψ : WithLp 2 (ℝ × E) → ℝ) :=
    W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ
  have hvψ_grad : W1p.gradient vψ =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x :=
    (W1p.gradient_restrictL_ae (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ψ))
  have hvψ_tr : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ vψ =ᵐ[
      frontierSurfaceMeasure (Ω₀ : Set (WithLp 2 (ℝ × E)))] (ψ : WithLp 2 (ℝ × E) → ℝ) :=
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ₀ hb₀
      ψ.continuous.continuousOn hvψ_val
  have hvψn_val : ∀ n, W1p.value (vψn n) =ᵐ[volume.restrict (ex'.domain n : Set _)]
      (ψ : WithLp 2 (ℝ × E) → ℝ) := fun n ↦
    (W1p.value_restrictL_ae (ex'.subsetDomain n) vψ).trans
      (hvψ_val.filter_mono (ae_mono (Measure.restrict_mono (ex'.subsetDomain n) le_rfl)))
  have hvψn_grad : ∀ n, W1p.gradient (vψn n) =ᵐ[volume.restrict (ex'.domain n : Set _)]
      fun x ↦ gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x := fun n ↦
    (W1p.gradient_restrictL_ae (ex'.subsetDomain n) vψ).trans
      (hvψ_grad.filter_mono (ae_mono (Measure.restrict_mono (ex'.subsetDomain n) le_rfl)))
  have hvψn_tr : ∀ n, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk' n)
      (ex'.isSmoothConvex n).isBounded (vψn n) =ᵐ[
        frontierSurfaceMeasure (ex'.domain n : Set (WithLp 2 (ℝ × E)))]
      (ψ : WithLp 2 (ℝ × E) → ℝ) := fun n ↦
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top (hΩk' n)
      (ex'.isSmoothConvex n).isBounded ψ.continuous.continuousOn (hvψn_val n)
  have hgrad_lim : Tendsto (fun n ↦ ⟪W1p.gradient (u' n), W1p.gradient (vψn n)⟫_ℝ)
      atTop (𝓝 ⟪W1p.gradient u_lim, W1p.gradient vψ⟫_ℝ) := by
    have hbase := tendsto_inner_gradient_of_dilated ex' hΩ₀_conv h0 hsub hB0_nn hu'_grad_bd
      hw'_grad hw'_lim ψ
    have hR_eq : ⟪W1p.gradient u_lim, W1p.gradient vψ⟫_ℝ =
        ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
          ⟪W1p.gradient u_lim x, gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hvψ_grad.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [hR_eq]
    refine hbase.congr fun n ↦ ?_
    rw [L2.inner_def]
    exact (integral_congr_ae ((hvψn_grad n).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])).symm
  have hval_lhs_lim : Tendsto (fun n ↦ ⟪W1p.value (u' n), W1p.value (vψn n)⟫_ℝ)
      atTop (𝓝 ⟪W1p.value u_lim, W1p.value vψ⟫_ℝ) := by
    have hpart1 : Tendsto (fun n ↦
        ⟪W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u_lim),
          W1p.value (vψn n)⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa only [zero_mul] using hval_sub_lim.mul_const ‖W1p.value vψ‖)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_value_restrictL_le_value (ex'.subsetDomain n) vψ) (norm_nonneg _))
    have hpart2 : Tendsto (fun n ↦
        ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) u_lim), W1p.value (vψn n)⟫_ℝ)
        atTop (𝓝 ⟪W1p.value u_lim, W1p.value vψ⟫_ℝ) := by
      have hbase := tendsto_integral_restrict_domain_mul ex' (W1p.value u_lim) (W1p.value vψ)
      rw [l2_inner_eq_integral_mul (W1p.value u_lim) (W1p.value vψ)]
      refine hbase.congr fun n ↦ ?_
      rw [l2_inner_eq_integral_mul]
      refine (integral_congr_ae ?_).symm
      filter_upwards [W1p.value_restrictL_ae (ex'.subsetDomain n) u_lim,
        W1p.value_restrictL_ae (ex'.subsetDomain n) vψ] with x h1 h2
      rw [h1, h2]
    simpa only [zero_add] using (hpart1.add hpart2).congr fun n ↦ by
      rw [← inner_add_left, sub_add_cancel]
  have htr_lim : Tendsto (fun n ↦
      ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk' n)
          (ex'.isSmoothConvex n).isBounded (u' n),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk' n)
          (ex'.isSmoothConvex n).isBounded (vψn n)⟫_ℝ)
      atTop
      (𝓝 ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ u_lim,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ vψ⟫_ℝ) := by
    have hbase := ex'.tendsto_integral_frontierTrace_mul hΩ₀_conv hball hsub hΩ₀ hΩk'
      hB0_nn hu'_bd hu'_cpt ψ.continuous
    rw [l2_inner_eq_integral_mul_of_ae _ _ hvψ_tr]
    exact hbase.congr fun n ↦ (l2_inner_eq_integral_mul_of_ae _ _ (hvψn_tr n)).symm
  have hrhs_lim : Tendsto (fun n ↦
      Λ * ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀), W1p.value (vψn n)⟫_ℝ)
      atTop (𝓝 (Λ * ⟪W1p.value u₀, W1p.value vψ⟫_ℝ)) := by
    have hbase := (tendsto_integral_restrict_domain_mul ex' (W1p.value u₀)
      (W1p.value vψ)).const_mul Λ
    rw [l2_inner_eq_integral_mul (W1p.value u₀) (W1p.value vψ)]
    refine hbase.congr fun n ↦ ?_
    rw [l2_inner_eq_integral_mul]
    congr 1
    refine (integral_congr_ae ?_).symm
    filter_upwards [W1p.value_restrictL_ae (ex'.subsetDomain n) u₀,
      W1p.value_restrictL_ae (ex'.subsetDomain n) vψ] with x h1 h2
    rw [h1, h2]
  have hlhs_lim := (hgrad_lim.add (hval_lhs_lim.const_mul Λ)).sub (htr_lim.const_mul σ)
  have hseq_eq : (fun n ↦ ⟪W1p.gradient (u' n), W1p.gradient (vψn n)⟫_ℝ +
        Λ * ⟪W1p.value (u' n), W1p.value (vψn n)⟫_ℝ -
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk' n)
            (ex'.isSmoothConvex n).isBounded (u' n),
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk' n)
            (ex'.isSmoothConvex n).isBounded (vψn n)⟫_ℝ) =
      fun n ↦ Λ * ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀), W1p.value (vψn n)⟫_ℝ :=
    funext fun n ↦ by
      have := hu'_eq n (vψn n)
      rwa [robinBilinearForm_apply] at this
  rw [hseq_eq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- Polymorphic inner-product algebra for the difference of a shifted Robin limit equation and the
Steklov eigenfunction weak formulation. -/
private theorem robin_diff_zero_algebra {H1 H2 H3 : Type*} [NormedAddCommGroup H1]
    [InnerProductSpace ℝ H1] [NormedAddCommGroup H2] [InnerProductSpace ℝ H2]
    [NormedAddCommGroup H3] [InnerProductSpace ℝ H3]
    {Λ σ : ℝ} {g1 g0 dg : H1} {v1 v0 dv : H2} {t1 t0 dt : H3}
    (hg : dg = g1 - g0) (hv : dv = v1 - v0) (ht : dt = t1 - t0)
    (h1 : ⟪g1, dg⟫_ℝ + Λ * ⟪v1, dv⟫_ℝ - σ * ⟪t1, dt⟫_ℝ = Λ * ⟪v0, dv⟫_ℝ)
    (h2 : ⟪g0, dg⟫_ℝ = σ * ⟪t0, dt⟫_ℝ) :
    ‖dg‖ ^ 2 + Λ * ‖dv‖ ^ 2 - σ * ‖dt‖ ^ 2 = 0 := by
  subst hg hv ht
  rw [sub_norm_sq_eq_inner_sub_left, sub_norm_sq_eq_inner_sub_left,
    sub_norm_sq_eq_inner_sub_left, mul_sub, mul_sub]
  linarith only [h1, h2]

/-- Passing the shifted Robin weak formulation along an exhausting sequence of smooth convex
domains to identify the Rellich–Kondrachov limit `u_lim` with the Steklov eigenfunction `u₀`. -/
private theorem centered_robin_limit_eq_eigenfunction
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex' : SmoothConvexExhaustion Ω₀ r R)
    (hr : 0 < r) (hR : r ≤ R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {Lk : ℕ → ℝ≥0}
    (hΩk' : ∀ n, (ex'.domain n : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith (Lk n))
    {σ : ℝ} {u₀ u_lim : W1p volume Ω₀ 2}
    (hu₀ : IsSteklovEigenfunction hΩ₀ (Metric.isBounded_ball.subset hsub) σ u₀)
    {u' : ∀ n, W1p volume (ex'.domain n) 2} {w' : ℕ → W1p volume Ω₀ 2} {B0 : ℝ}
    (hB0_nn : 0 ≤ B0) (hu'_bd : ∀ n, ‖u' n‖ ≤ B0)
    (hu'_eq : ∀ n (v : W1p volume (ex'.domain n) 2),
      robinBilinearForm (hΩk' n) (ex'.isSmoothConvex n).isBounded
        (robinShift E (r / 2) R σ) σ (u' n) v =
        robinShift E (r / 2) R σ *
          ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀), W1p.value v⟫_ℝ)
    (hw'_grad : ∀ n, W1p.gradient (w' n) =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ex'.scale n • W1p.gradient (u' n) (ex'.scale n • x))
    (hw'_lim : Tendsto w' atTop (𝓝 u_lim))
    (hu'_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K → K ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun n ↦ ∫ x in K, (W1p.value (u' n) x - W1p.value u_lim x) ^ 2) atTop (𝓝 0)) :
    u_lim = u₀ := by
  have hb₀ : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))) := Metric.isBounded_ball.subset hsub
  let Λ : ℝ := robinShift E (r / 2) R σ
  have hlim_eq_test : ∀ ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      let vψ := W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
      ⟪W1p.gradient u_lim, W1p.gradient vψ⟫_ℝ + Λ * ⟪W1p.value u_lim, W1p.value vψ⟫_ℝ -
          σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ u_lim,
                W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ vψ⟫_ℝ =
        Λ * ⟪W1p.value u₀, W1p.value vψ⟫_ℝ := fun ψ ↦
    centered_robin_limit_test_eq ex' hr hΩ₀_conv hball hsub hΩ₀ hΩk' hB0_nn hu'_bd hu'_eq
      hw'_grad hw'_lim hu'_cpt ψ
  have hlim_eq : ∀ v : W1p volume Ω₀ 2,
      ⟪W1p.gradient u_lim, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u_lim, W1p.value v⟫_ℝ -
          σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ u_lim,
                W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ v⟫_ℝ =
        Λ * ⟪W1p.value u₀, W1p.value v⟫_ℝ := by
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀
    have hc_val : Continuous (fun v : W1p volume Ω₀ 2 ↦ W1p.value v) := by
      have h := (W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2)).continuous
      exact h.congr fun v ↦ W1p.valueL_apply v
    have hc_grad : Continuous (fun v : W1p volume Ω₀ 2 ↦ W1p.gradient v) := by
      have h := (W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).continuous
      exact h.congr fun v ↦ W1p.gradientL_apply v
    have hcL : Continuous fun v : W1p volume Ω₀ 2 ↦
        ⟪W1p.gradient u_lim, W1p.gradient v⟫_ℝ + Λ * ⟪W1p.value u_lim, W1p.value v⟫_ℝ -
          σ * ⟪Tr u_lim, Tr v⟫_ℝ :=
      ((continuous_const.inner hc_grad).add
        (continuous_const.mul (continuous_const.inner hc_val))).sub
        (continuous_const.mul (continuous_const.inner Tr.continuous))
    have hcR : Continuous fun v : W1p volume Ω₀ 2 ↦ Λ * ⟪W1p.value u₀, W1p.value v⟫_ℝ :=
      continuous_const.mul (continuous_const.inner hc_val)
    intro v
    exact (W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ₀
      hb₀).induction_on v (isClosed_eq hcL hcR) hlim_eq_test
  let d_u : W1p volume Ω₀ 2 := u_lim - u₀
  have hdiff_zero : ‖W1p.gradient d_u‖ ^ 2 + Λ * ‖W1p.value d_u‖ ^ 2 -
      σ * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ d_u‖ ^ 2 = 0 := by
    have h1 := hlim_eq d_u
    have h2 := ((isSteklovEigenfunction_iff hΩ₀ hb₀ σ u₀).1 hu₀).2 d_u
    have hg_sub : W1p.gradient d_u = W1p.gradient u_lim - W1p.gradient u₀ := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    have hv_sub : W1p.value d_u = W1p.value u_lim - W1p.value u₀ := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    have htr_sub : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ d_u =
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ u_lim -
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ u₀ :=
      map_sub _ _ _
    exact robin_diff_zero_algebra hg_sub hv_sub htr_sub h1 h2
  have hcoer := limit_robin_coercivity ex' hr hR hΩ₀_conv hball hsub hΩ₀ σ d_u
  have hsq0 : ‖d_u‖ ^ 2 ≤ 0 := by linarith only [hdiff_zero, hcoer]
  have hnorm0 : ‖d_u‖ = 0 := sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

/-- Polymorphic inner-product identity extracting the Dirichlet energy from a self-tested
shifted Robin equation. -/
private theorem robin_self_algebra {H1 H2 H3 : Type*} [NormedAddCommGroup H1]
    [InnerProductSpace ℝ H1] [NormedAddCommGroup H2] [InnerProductSpace ℝ H2]
    [NormedAddCommGroup H3] [InnerProductSpace ℝ H3]
    {Λ σ : ℝ} {g : H1} {v f : H2} {t : H3}
    (h : ⟪g, g⟫_ℝ + Λ * ⟪v, v⟫_ℝ - σ * ⟪t, t⟫_ℝ = Λ * ⟪f, v⟫_ℝ) :
    σ * ‖t‖ ^ 2 - Λ * ⟪v - f, v⟫_ℝ = ‖g‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [inner_sub_left, real_inner_self_eq_norm_sq, mul_sub]
  linarith only [h]

/-- Passing the Dirichlet energy `‖∇(u' n)‖² → ‖∇ u₀‖²` along an exhausting sequence of shifted
Robin solutions converging to the Steklov eigenfunction `u₀`. -/
private theorem tendsto_gradient_sq_of_centered_robin
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex' : SmoothConvexExhaustion Ω₀ r R)
    (hr : 0 < r) (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {Lk : ℕ → ℝ≥0}
    (hΩk' : ∀ n, (ex'.domain n : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith (Lk n))
    {σ : ℝ} {u₀ : W1p volume Ω₀ 2}
    (hu₀ : IsSteklovEigenfunction hΩ₀ (Metric.isBounded_ball.subset hsub) σ u₀)
    {u' : ∀ n, W1p volume (ex'.domain n) 2} {B0 : ℝ}
    (hB0_nn : 0 ≤ B0) (hu'_bd : ∀ n, ‖u' n‖ ≤ B0)
    (hu'_eq : ∀ n (v : W1p volume (ex'.domain n) 2),
      robinBilinearForm (hΩk' n) (ex'.isSmoothConvex n).isBounded
        (robinShift E (r / 2) R σ) σ (u' n) v =
        robinShift E (r / 2) R σ *
          ⟪W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀), W1p.value v⟫_ℝ)
    (hu'_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K → K ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun n ↦ ∫ x in K, (W1p.value (u' n) x - W1p.value u₀ x) ^ 2) atTop (𝓝 0))
    (hval_sub_lim : Tendsto (fun n ↦
      ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖W1p.gradient (u' n)‖ ^ 2) atTop (𝓝 (‖W1p.gradient u₀‖ ^ 2)) := by
  have hb₀ : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))) := Metric.isBounded_ball.subset hsub
  let Λ : ℝ := robinShift E (r / 2) R σ
  have hΛ_pos : 0 < Λ := robinShift_pos (half_pos hr)
  have htr_sq_lim : Tendsto (fun n ↦
      σ * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk' n)
          (ex'.isSmoothConvex n).isBounded (u' n)‖ ^ 2)
      atTop (𝓝 (‖W1p.gradient u₀‖ ^ 2)) := by
    have hbase := ex'.tendsto_integral_frontierTrace_sq hΩ₀_conv hball hsub hΩ₀ hΩk'
      hB0_nn hu'_bd hu'_cpt
    have hR : σ * (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ u₀ x) ^ 2
            ∂μHE[finrank ℝ E]) = ‖W1p.gradient u₀‖ ^ 2 := by
      rw [← l2_norm_sq_eq_integral_sq
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ hb₀ u₀),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact (((isSteklovEigenfunction_iff hΩ₀ hb₀ σ u₀).1 hu₀).2 u₀).symm
    rw [← hR]
    exact (hbase.const_mul σ).congr fun n ↦
      congrArg (σ * ·) (l2_norm_sq_eq_integral_sq _).symm
  have herr_lim : Tendsto (fun n ↦
      Λ * ⟪W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀),
        W1p.value (u' n)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [mul_zero, zero_mul] using (hval_sub_lim.const_mul Λ).mul_const B0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hΛ_pos.le]
    have hv_bd : ‖W1p.value (u' n)‖ ≤ B0 := (norm_value_le_w1p_norm (u' n)).trans (hu'_bd n)
    calc Λ * |⟪W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀),
            W1p.value (u' n)⟫_ℝ|
        ≤ Λ * (‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀)‖ *
            ‖W1p.value (u' n)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hΛ_pos.le
      _ ≤ Λ * ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀)‖ * B0 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_bd (norm_nonneg _))
            hΛ_pos.le
  simpa only [sub_zero] using (htr_sq_lim.sub herr_lim).congr fun n ↦
    robin_self_algebra (by
      have htest := hu'_eq n (u' n)
      rwa [robinBilinearForm_apply] at htest)

/-- Pure real arithmetic bound turning dilated `L²` value, gradient, and Hessian bounds into a
uniform `W^{2,2}` norm bound independent of the dilation factor `lam ∈ [1/2, 1)`. -/
private theorem w22_norm_le_of_dilation_bounds {d : ℕ} {lam B0 H2 : ℝ}
    {nw vw gw hw vu gu hu : ℝ}
    (hlam_half : (1 / 2 : ℝ) ≤ lam) (hlam_lt : lam < 1)
    (hnw_nn : 0 ≤ nw) (hnw_sq : nw ^ 2 = vw ^ 2 + gw ^ 2 + hw ^ 2)
    (hu_sq : vu ^ 2 + gu ^ 2 ≤ B0 ^ 2)
    (hhess_u : hu ^ 2 ≤ H2)
    (hw_val : vw ^ 2 ≤ (lam ^ d)⁻¹ * vu ^ 2)
    (hw_grad : gw ^ 2 ≤ lam ^ 2 * ((lam ^ d)⁻¹ * gu ^ 2))
    (hw_hess : hw ^ 2 ≤ lam ^ 4 * ((lam ^ d)⁻¹ * hu ^ 2)) :
    nw ≤ Real.sqrt ((2 : ℝ) ^ d * (B0 ^ 2 + H2)) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hlam_half
  have hlam_le1 : lam ≤ 1 := hlam_lt.le
  have hinv_le : (lam ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 hlam_pos.le) ?_ d
    rw [inv_le_iff_one_le_mul₀ hlam_pos]
    linarith only [hlam_half]
  have hw_sq : nw ^ 2 ≤ (2 : ℝ) ^ d * (B0 ^ 2 + H2) := by
    rw [hnw_sq]
    have h1 : vw ^ 2 + gw ^ 2 ≤ (2 : ℝ) ^ d * B0 ^ 2 := by
      have hlam2 : lam ^ 2 ≤ 1 := pow_le_one₀ hlam_pos.le hlam_le1
      have hg : gw ^ 2 ≤ (lam ^ d)⁻¹ * gu ^ 2 :=
        hw_grad.trans (mul_le_of_le_one_left (by positivity) hlam2)
      calc vw ^ 2 + gw ^ 2
          ≤ (lam ^ d)⁻¹ * (vu ^ 2 + gu ^ 2) := by
            rw [mul_add]; exact add_le_add hw_val hg
        _ ≤ (2 : ℝ) ^ d * B0 ^ 2 := mul_le_mul hinv_le hu_sq (by positivity) (by positivity)
    have h2 : hw ^ 2 ≤ (2 : ℝ) ^ d * H2 := by
      have hlam4 : lam ^ 4 ≤ 1 := pow_le_one₀ hlam_pos.le hlam_le1
      calc hw ^ 2
          ≤ 1 * ((lam ^ d)⁻¹ * hu ^ 2) :=
            hw_hess.trans (mul_le_mul_of_nonneg_right hlam4 (by positivity))
        _ = (lam ^ d)⁻¹ * hu ^ 2 := one_mul _
        _ ≤ (2 : ℝ) ^ d * H2 := mul_le_mul hinv_le hhess_u (sq_nonneg _) (by positivity)
    rw [mul_add]
    exact add_le_add h1 h2
  simpa only [Real.sqrt_sq hnw_nn] using Real.sqrt_le_sqrt hw_sq

/-- Assemble the `W^{2,2}(Ω₀)` lift `W` of `u₀` with quantitative Bochner–Reilly norm bound from
convergence of the dilated sequence `w'` and its Hessian upper bound. -/
private theorem exists_w22_lift_of_bochner_limit
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex' : SmoothConvexExhaustion Ω₀ r R)
    (hr : 0 < r) (hR : r ≤ R) {σ : ℝ} (hσ : 0 ≤ σ) {u₀ : W1p volume Ω₀ 2}
    {u' : ∀ n, W1p volume (ex'.domain n) 2} {w' : ℕ → Wkp volume Ω₀ 2 2}
    (hw_lim : Tendsto (fun n ↦ Wkp.lowerOrder 1 (w' n)) atTop (𝓝 (u₀ : Wkp volume Ω₀ 2 1)))
    (hw'_hess : ∀ n, ‖Wkp.iteratedGradient 1 (w' n)‖ ^ 2 ≤
      (ex'.scale n) ^ 4 * (((ex'.scale n) ^ finrank ℝ (WithLp 2 (ℝ × E)))⁻¹ *
        (2 * (robinShift E (r / 2) R σ) ^ 2 *
          ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀)‖ ^ 2 +
          bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient (u' n)‖ ^ 2)))
    (hval_sub_lim : Tendsto (fun n ↦
      ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀)‖) atTop (𝓝 0))
    (hgrad_sq_lim : Tendsto (fun n ↦ ‖W1p.gradient (u' n)‖ ^ 2) atTop
      (𝓝 (‖W1p.gradient u₀‖ ^ 2))) :
    ∃ W : Wkp volume Ω₀ 2 2,
      Wkp.lowerOrder 1 W = u₀ ∧
      ‖W‖ ≤ (1 + Real.sqrt ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) *
          bochnerReillyConst E (r / 2) R)) * (1 + σ) * ‖u₀‖ := by
  let d : ℕ := finrank ℝ (WithLp 2 (ℝ × E))
  let Λ : ℝ := robinShift E (r / 2) R σ
  have hBR_pos : 0 < bochnerReillyConst E (r / 2) R :=
    bochnerReillyConst_pos (half_pos hr) (lt_of_lt_of_le hr hR)
  let a : ℕ → ℝ := fun n ↦
    (ex'.scale n) ^ 4 * (((ex'.scale n) ^ d)⁻¹ *
      (2 * Λ ^ 2 * ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀)‖ ^ 2 +
        bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient (u' n)‖ ^ 2))
  have ha_lim : Tendsto a atTop
      (𝓝 (bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient u₀‖ ^ 2)) := by
    have hscale : Tendsto (fun n ↦ (ex'.scale n) ^ 4) atTop (𝓝 1) := by
      simpa only [one_pow] using ex'.tendstoScale.pow 4
    have hinv : Tendsto (fun n ↦ ((ex'.scale n) ^ d)⁻¹) atTop (𝓝 1) := by
      simpa only [one_pow, inv_one] using
        (ex'.tendstoScale.pow d).inv₀ (pow_ne_zero d one_ne_zero)
    have hval2 : Tendsto (fun n ↦
        2 * Λ ^ 2 * ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀)‖ ^ 2)
        atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        (hval_sub_lim.pow 2).const_mul (2 * Λ ^ 2)
    have hgrad2 : Tendsto (fun n ↦
        bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient (u' n)‖ ^ 2)
        atTop (𝓝 (bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient u₀‖ ^ 2)) :=
      hgrad_sq_lim.const_mul _
    simpa only [zero_add, one_mul] using hscale.mul (hinv.mul (hval2.add hgrad2))
  obtain ⟨W, hW_low, hW_hess⟩ :=
    exists_w22_of_tendsto_lowerOrder_and_hessian_sq_le hw_lim hw'_hess ha_lim
  refine ⟨W, hW_low, ?_⟩
  have hH_le : ‖Wkp.iteratedGradient 1 W‖ ≤
      Real.sqrt ((d : ℝ) * bochnerReillyConst E (r / 2) R) * (1 + σ) * ‖u₀‖ := by
    have hsq_le : ‖Wkp.iteratedGradient 1 W‖ ^ 2 ≤
        (Real.sqrt ((d : ℝ) * bochnerReillyConst E (r / 2) R) * (1 + σ) * ‖u₀‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hg2 : ‖W1p.gradient u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_le_w1p_norm u₀) 2
      have heq : (d : ℝ) * (bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient u₀‖ ^ 2) =
          (d : ℝ) * bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient u₀‖ ^ 2 := by ring
      rw [heq] at hW_hess
      exact hW_hess.trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (by positivity : 0 ≤
        Real.sqrt ((d : ℝ) * bochnerReillyConst E (r / 2) R) * (1 + σ) * ‖u₀‖)] using
      Real.sqrt_le_sqrt hsq_le
  have hW_tri := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 W
  have hlow_norm : ‖Wkp.lowerOrder 1 W‖ = ‖u₀‖ := by
    have hsq : ‖Wkp.lowerOrder 1 W‖ ^ 2 = ‖u₀‖ ^ 2 := by
      rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 W),
        Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, hW_low,
        W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u₀]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq
  rw [hlow_norm] at hW_tri
  have hu0_le : ‖u₀‖ ≤ (1 + σ) * ‖u₀‖ :=
    le_mul_of_one_le_left (norm_nonneg u₀) (by linarith only [hσ])
  calc ‖W‖ ≤ ‖u₀‖ + ‖Wkp.iteratedGradient 1 W‖ := hW_tri
    _ ≤ (1 + σ) * ‖u₀‖ +
          Real.sqrt ((d : ℝ) * bochnerReillyConst E (r / 2) R) * (1 + σ) * ‖u₀‖ :=
        add_le_add hu0_le hH_le
    _ = (1 + Real.sqrt ((d : ℝ) * bochnerReillyConst E (r / 2) R)) * (1 + σ) * ‖u₀‖ := by ring

/-- Polymorphic scaling norm helper avoiding `Lp` rewrite unification. -/
private theorem norm_smul_sub_eq_of_eq {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ} (ha : 0 ≤ a) {x y z : V} (hz : z = a • y) :
    ‖a • x - z‖ = a * ‖x - y‖ := by
  rw [hz, ← smul_sub, norm_smul, Real.norm_of_nonneg ha]

/-- Polymorphic scalar-left inner-product helper avoiding `Lp` rewrite unification. -/
private theorem inner_smul_left_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a : ℝ} {x y z : H} (hz : z = a • x) :
    ⟪z, y⟫_ℝ = a * ⟪x, y⟫_ℝ := by
  rw [hz, real_inner_smul_left]

/-- Solve the shifted Robin problem on one smooth convex approximating domain `Ωk ⊆ Ω₀` and derive
its `W^{1,2}`, pointwise Bochner–Reilly, and uniform Hessian bounds. -/
private theorem exists_smooth_robin_approx_hessian_bound
    {Ω₀ Ωk : Opens (WithLp 2 (ℝ × E))} {φ : WithLp 2 (ℝ × E) → ℝ} {r R σ : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hσ : 0 ≤ σ)
    (hsm : IsSmoothConvexDomain Ωk φ (r / 2) R)
    (hΩk : (Ωk : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith 1)
    (hsub : (Ωk : Set (WithLp 2 (ℝ × E))) ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (u₀ : W1p volume Ω₀ 2) :
    ∃ (uk : W1p volume Ωk 2) (U2 : Wkp volume Ωk 2 2),
      Wkp.lowerOrder 1 U2 = uk ∧
      (∀ v : W1p volume Ωk 2,
        robinBilinearForm hΩk hsm.isBounded (robinShift E (r / 2) R σ) σ uk v =
          robinShift E (r / 2) R σ *
            ⟪W1p.value (W1p.restrictL hsub u₀), W1p.value v⟫_ℝ) ∧
      ‖uk‖ ≤ 2 * robinShift E (r / 2) R σ * ‖u₀‖ ∧
      ‖Wkp.iteratedGradient 1 U2‖ ^ 2 ≤
        2 * (robinShift E (r / 2) R σ) ^ 2 *
          ‖W1p.value uk - W1p.value (W1p.restrictL hsub u₀)‖ ^ 2 +
          bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient uk‖ ^ 2 ∧
      ‖Wkp.iteratedGradient 1 U2‖ ^ 2 ≤
        2 * (robinShift E (r / 2) R σ) ^ 2 *
          (2 * robinShift E (r / 2) R σ * ‖u₀‖ + ‖u₀‖) ^ 2 +
          bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 *
            (2 * robinShift E (r / 2) R σ * ‖u₀‖) ^ 2 := by
  let Λ : ℝ := robinShift E (r / 2) R σ
  let B0 : ℝ := 2 * Λ * ‖u₀‖
  have hr' : 0 < r / 2 := half_pos hr
  have hR0 : 0 < R := lt_of_lt_of_le hr hR
  have hΛ_pos : 0 < Λ := robinShift_pos hr'
  have hBR_pos : 0 < bochnerReillyConst E (r / 2) R := bochnerReillyConst_pos hr' hR0
  have hmaxσ : max σ 0 = σ := max_eq_left hσ
  let F : W1p volume Ωk 2 := Λ • W1p.restrictL hsub u₀
  have hF_val : W1p.value F = Λ • W1p.value (W1p.restrictL hsub u₀) := by
    dsimp only [F]
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  have hF_norm : ‖W1p.value F‖ ≤ Λ * ‖u₀‖ := by
    rw [hF_val, norm_smul, Real.norm_of_nonneg hΛ_pos.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_value_restrictL_le_value hsub u₀).trans (norm_value_le_w1p_norm u₀)) hΛ_pos.le
  obtain ⟨uk, ⟨heq, hbd_raw, Uk, hUval⟩, -⟩ :=
    PaperLib.Analysis.PolyhedralSteklovRegularity.exists_robin_w32_solution hsm hΩk σ F
  have hbd : ‖uk‖ ≤ B0 := by
    calc ‖uk‖ ≤ 2 * ‖W1p.value F‖ := hbd_raw
      _ ≤ 2 * (Λ * ‖u₀‖) := mul_le_mul_of_nonneg_left hF_norm (by norm_num)
      _ = B0 := by dsimp only [B0]; ring
  have hlow1 : Wkp.lowerOrder 1 (Wkp.lowerOrder 2 Uk) = uk :=
    W1p.ext_value (((Wkp.value_one _).symm.trans (Wkp.value_succ 1 _).symm).trans
      ((Wkp.value_succ 2 Uk).symm.trans hUval))
  have hbr : ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 Uk)‖ ^ 2 ≤
      2 * Λ ^ 2 * ‖W1p.value uk - W1p.value (W1p.restrictL hsub u₀)‖ ^ 2 +
        bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * ‖W1p.gradient uk‖ ^ 2 := by
    have h1 := hsm.norm_hessian_sq_le_of_robin_w32 hΩk σ heq Uk hUval
    have hnorm_eq : ‖robinShift E (r / 2) R σ • W1p.value uk - W1p.value F‖ =
        Λ * ‖W1p.value uk - W1p.value (W1p.restrictL hsub u₀)‖ :=
      norm_smul_sub_eq_of_eq hΛ_pos.le hF_val
    rw [hmaxσ, hnorm_eq, mul_pow] at h1
    linarith only [h1]
  have hhess_unif : ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 Uk)‖ ^ 2 ≤
      2 * Λ ^ 2 * (B0 + ‖u₀‖) ^ 2 +
        bochnerReillyConst E (r / 2) R * (1 + σ) ^ 2 * B0 ^ 2 := by
    have hval_u : ‖W1p.value uk‖ ≤ B0 := (norm_value_le_w1p_norm uk).trans hbd
    have hgrad_u : ‖W1p.gradient uk‖ ≤ B0 := (norm_gradient_le_w1p_norm uk).trans hbd
    have hdiff : ‖W1p.value uk - W1p.value (W1p.restrictL hsub u₀)‖ ≤ B0 + ‖u₀‖ :=
      (norm_sub_le _ _).trans (add_le_add hval_u
        ((norm_value_restrictL_le_value hsub u₀).trans (norm_value_le_w1p_norm u₀)))
    refine hbr.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hgrad_u 2) (by positivity)
  have heq' : ∀ v : W1p volume Ωk 2,
      robinBilinearForm hΩk hsm.isBounded (robinShift E (r / 2) R σ) σ uk v =
        Λ * ⟪W1p.value (W1p.restrictL hsub u₀), W1p.value v⟫_ℝ := fun v ↦
    (heq v).trans (inner_smul_left_of_eq hF_val)
  exact ⟨uk, Wkp.lowerOrder 2 Uk, hlow1, heq', hbd, hbr, hhess_unif⟩

/-- Transport an a.e. pullback identity along an equality of target functions. -/
private theorem ae_eq_comp_of_eq {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → β} {φ : α → α} (hf : f =ᵐ[μ] fun x ↦ g (φ x)) (hgh : g = h) :
    f =ᵐ[μ] fun x ↦ h (φ x) :=
  hgh ▸ hf

/-- Transport a scaled a.e. pullback identity along an equality of target functions. -/
private theorem ae_eq_smul_comp_of_eq {α β : Type*} [MeasurableSpace α] [SMul ℝ β]
    {μ : Measure α} {f g h : α → β} {φ : α → α} {lam : ℝ}
    (hf : f =ᵐ[μ] fun x ↦ lam • g (φ x)) (hgh : g = h) :
    f =ᵐ[μ] fun x ↦ lam • h (φ x) :=
  hgh ▸ hf

/-- Pull back a `W^{2,2}(Ωk)` function `U2` with first-order part `uk` along `x ↦ lam • x`
to `W^{2,2}(Ω₀)`, transporting both a Bochner–Reilly bound `H1` and a uniform Hessian bound `H2`. -/
private theorem exists_dilation_pullback_w22_bounds
    {Ω₀ Ωk : Opens (WithLp 2 (ℝ × E))} {lam B0 H1 H2 : ℝ}
    (hlam_half : (1 / 2 : ℝ) ≤ lam) (hlam_lt : lam < 1)
    (hsmul : lam • (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ (Ωk : Set (WithLp 2 (ℝ × E))))
    {uk : W1p volume Ωk 2} {U2 : Wkp volume Ωk 2 2}
    (hlow1 : Wkp.lowerOrder 1 U2 = uk)
    (hbd : ‖uk‖ ≤ B0)
    (hbr : ‖Wkp.iteratedGradient 1 U2‖ ^ 2 ≤ H1)
    (hhess_unif : ‖Wkp.iteratedGradient 1 U2‖ ^ 2 ≤ H2) :
    ∃ wk : Wkp volume Ω₀ 2 2,
      (W1p.value (Wkp.lowerOrder 1 wk) =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
        fun x ↦ W1p.value uk (lam • x)) ∧
      (W1p.gradient (Wkp.lowerOrder 1 wk) =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
        fun x ↦ lam • W1p.gradient uk (lam • x)) ∧
      ‖Wkp.iteratedGradient 1 wk‖ ^ 2 ≤
        lam ^ 4 * ((lam ^ finrank ℝ (WithLp 2 (ℝ × E)))⁻¹ * H1) ∧
      ‖wk‖ ≤ Real.sqrt ((2 : ℝ) ^ finrank ℝ (WithLp 2 (ℝ × E)) * (B0 ^ 2 + H2)) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hlam_half
  obtain ⟨wk, hw_val, hw_grad, hw_val_bd, hw_grad_bd, hw_hess_bd⟩ :=
    dilation_pullback_w22 hlam_pos hsmul U2
  have hv_eq : W1p.value (Wkp.lowerOrder 1 U2) = W1p.value uk := congrArg W1p.value hlow1
  have hg_eq : W1p.gradient (Wkp.lowerOrder 1 U2) = W1p.gradient uk := congrArg W1p.gradient hlow1
  have hw_val' := ae_eq_comp_of_eq hw_val (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hv_eq)
  have hw_grad' := ae_eq_smul_comp_of_eq hw_grad
    (congrArg (fun f : Lp (WithLp 2 (ℝ × E)) 2 _ ↦ (f : _ → WithLp 2 (ℝ × E))) hg_eq)
  have hnw_sq : ‖wk‖ ^ 2 = ‖W1p.value (Wkp.lowerOrder 1 wk)‖ ^ 2 +
      ‖W1p.gradient (Wkp.lowerOrder 1 wk)‖ ^ 2 + ‖Wkp.iteratedGradient 1 wk‖ ^ 2 := by
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 wk,
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 wk),
      Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero]
  have hu_sq : ‖W1p.value (Wkp.lowerOrder 1 U2)‖ ^ 2 +
      ‖W1p.gradient (Wkp.lowerOrder 1 U2)‖ ^ 2 ≤ B0 ^ 2 := by
    have hnv : ‖W1p.value (Wkp.lowerOrder 1 U2)‖ = ‖W1p.value uk‖ := congrArg (‖·‖) hv_eq
    have hng : ‖W1p.gradient (Wkp.lowerOrder 1 U2)‖ = ‖W1p.gradient uk‖ := congrArg (‖·‖) hg_eq
    rw [hnv, hng, ← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq uk]
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hw_hess_br := hw_hess_bd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbr (inv_nonneg.2 (pow_nonneg hlam_pos.le _)))
    (pow_nonneg hlam_pos.le 4))
  have hw_norm := w22_norm_le_of_dilation_bounds hlam_half hlam_lt (norm_nonneg wk) hnw_sq
    hu_sq hhess_unif hw_val_bd hw_grad_bd hw_hess_bd
  exact ⟨wk, hw_val', hw_grad', hw_hess_br, hw_norm⟩

/-- **Centered convex Steklov `W^{2,2}` regularity**: if `Ω₀` is a convex Lipschitz domain with
`B(0, r) ⊆ Ω₀ ⊆ B(0, R)` (`0 < r ≤ R`), then every Steklov eigenfunction `u₀` with eigenvalue `σ`
admits a `W^{2,2}(Ω₀)` lift `W` with
`‖W‖ ≤ (1 + √(d * bochnerReillyConst E (r / 2) R)) * (1 + σ) * ‖u₀‖`. -/
private theorem exists_w22_of_centered_convex_steklov
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {σ : ℝ} {u₀ : W1p volume Ω₀ 2}
    (hu₀ : IsSteklovEigenfunction hΩ₀ (Metric.isBounded_ball.subset hsub) σ u₀) :
    ∃ W : Wkp volume Ω₀ 2 2,
      Wkp.lowerOrder 1 W = u₀ ∧
      ‖W‖ ≤ (1 + Real.sqrt ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) *
          bochnerReillyConst E (r / 2) R)) * (1 + σ) * ‖u₀‖ := by
  let X := WithLp 2 (ℝ × E)
  have hb₀ : Bornology.IsBounded (Ω₀ : Set X) := Metric.isBounded_ball.subset hsub
  have h0 : (0 : X) ∈ (Ω₀ : Set X) := hball (Metric.mem_ball_self hr)
  have hσ : 0 ≤ σ := nonneg_of_isSteklovEigenvalue
    ((isSteklovEigenvalue_def hΩ₀ hb₀ σ).mpr ⟨u₀, hu₀⟩)
  let ex : SmoothConvexExhaustion Ω₀ r R :=
    Classical.choice (exists_smoothConvexExhaustion hΩ₀_conv hr hR hball hsub)
  let hΩk (k : ℕ) := (ex.isSmoothConvex k).isLipschitzDomainWith (L := 1) zero_lt_one
  -- Step 1: Solve the shifted Robin problem and pull back to `W^{2,2}(Ω₀)` for each `k`.
  have hsol := fun k ↦ exists_smooth_robin_approx_hessian_bound hr hR hσ
    (ex.isSmoothConvex k) (hΩk k) (ex.subsetDomain k) u₀
  choose u U2 hlow1 hu_eq hu_bd hbr hhess_unif using hsol
  have hpull := fun k ↦ exists_dilation_pullback_w22_bounds (ex.halfLeScale k) (ex.scaleLtOne k)
    (ex.smulSubset k) (hlow1 k) (hu_bd k) (hbr k) (hhess_unif k)
  choose w hw_val hw_grad hw_hess hw_bd using hpull
  -- Step 2: Extract a Rellich–Kondrachov `W^{1,2}(Ω₀)`-convergent subsequence.
  obtain ⟨u_lim, φ, hφ, hw_lim⟩ :=
    Wkp.exists_subseq_tendsto_lowerOrder_of_isLipschitzDomainWith hΩ₀ hb₀ 1 hw_bd
  -- Step 3: Re-index along `φ` and identify `u_lim = u₀`.
  let ex' : SmoothConvexExhaustion Ω₀ r R := ex.subseq φ hφ.tendsto_atTop
  let u' : ∀ n, W1p volume (ex'.domain n) 2 := fun n ↦ u (φ n)
  let w' : ℕ → Wkp volume Ω₀ 2 2 := fun n ↦ w (φ n)
  let hΩk' (n : ℕ) := hΩk (φ n)
  have hB0_nn : 0 ≤ 2 * robinShift E (r / 2) R σ * ‖u₀‖ := by
    have hΛ := robinShift_pos (E := E) (R := R) (σ := σ) (half_pos hr)
    positivity
  have hw'_lim1 : Tendsto (fun n ↦ (Wkp.lowerOrder 1 (w' n) : W1p volume Ω₀ 2)) atTop
      (𝓝 (u_lim : W1p volume Ω₀ 2)) := by
    have ⟨hval, hgrad⟩ := (Wkp.tendsto_iff_lowerOrder_iteratedGradient 0).1 hw_lim
    simp_rw [Wkp.lowerOrder_zero] at hval
    simp_rw [Wkp.iteratedGradient_zero] at hgrad
    exact W1p.tendsto_iff_value_gradient.2 ⟨hval, hgrad⟩
  have hu'_cpt : ∀ K : Set X, IsCompact K → K ⊆ (Ω₀ : Set X) →
      Tendsto (fun n ↦ ∫ x in K, (W1p.value (u' n) x - W1p.value u_lim x) ^ 2) atTop (𝓝 0) :=
    fun K hK_cpt hK_sub ↦
      tendsto_compact_l2_of_dilated_tendsto hΩ₀ hb₀ hΩ₀_conv h0 ex'.halfLeScale
        ex'.scaleLtOne ex'.tendstoScale (fun n ↦ hw_val (φ n))
        (W1p.tendsto_iff_value_gradient.1 hw'_lim1).1 hK_cpt hK_sub
  have hu_lim_eq : u_lim = u₀ :=
    centered_robin_limit_eq_eigenfunction ex' hr hR hΩ₀_conv hball hsub hΩ₀ hΩk' hu₀ hB0_nn
      (fun n ↦ hu_bd (φ n)) (fun n v ↦ hu_eq (φ n) v) (fun n ↦ hw_grad (φ n)) hw'_lim1 hu'_cpt
  rw [hu_lim_eq] at hw_lim hu'_cpt
  -- Step 4: Pass energy `‖∇(u' n)‖² → ‖∇ u₀‖²` and Bochner–Reilly to the `W^{2,2}` lift.
  have hval_sub_lim : Tendsto (fun n ↦
      ‖W1p.value (u' n) - W1p.value (W1p.restrictL (ex'.subsetDomain n) u₀)‖) atTop (𝓝 0) :=
    ex'.tendsto_norm_value_sub_restrictL hΩ₀_conv hball hsub hB0_nn (fun n ↦ hu_bd (φ n)) hu'_cpt
  have hgrad_sq_lim : Tendsto (fun n ↦ ‖W1p.gradient (u' n)‖ ^ 2) atTop
      (𝓝 (‖W1p.gradient u₀‖ ^ 2)) :=
    tendsto_gradient_sq_of_centered_robin ex' hr hΩ₀_conv hball hsub hΩ₀ hΩk' hu₀ hB0_nn
      (fun n ↦ hu_bd (φ n)) (fun n v ↦ hu_eq (φ n) v) hu'_cpt hval_sub_lim
  exact exists_w22_lift_of_bochner_limit ex' hr hR hσ hw_lim (fun n ↦ hw_hess (φ n))
    hval_sub_lim hgrad_sq_lim

end CenteredConvexSteklov

/-! ### Section 2: General convex Steklov `H²` and `H^{1+s}` shift bounds -/

section GeneralConvexSteklov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Global `H²` regularity for Steklov eigenfunctions on bounded convex Lipschitz domains**:
there exists `C₁ > 0` depending only on `Ω` such that every Steklov eigenfunction `u` with
eigenvalue `σ` lies in `H²(Ω)` (`MemDomainHsScale Ω 1 zero_le_one le_rfl u`) with
`domainHsScaleNorm Ω 1 zero_le_one le_rfl u ≤ C₁ * (1 + σ) * ‖u‖`. -/
theorem exists_convex_steklov_h2_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (σ : ℝ) (u : W1p volume Ω 2),
        IsSteklovEigenfunction hΩ hb σ u →
          MemDomainHsScale Ω 1 zero_le_one le_rfl u ∧
          domainHsScaleNorm Ω 1 zero_le_one le_rfl u ≤ C₁ * (1 + σ) * ‖u‖ := by
  let X := WithLp 2 (ℝ × E)
  rcases Set.eq_empty_or_nonempty (Ω : Set X) with hemp | ⟨x₀, hx₀⟩
  · refine ⟨1, zero_lt_one, fun σ u hu ↦ ?_⟩
    exfalso
    apply ((isSteklovEigenfunction_iff hΩ hb σ u).1 hu).1
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact False.elim (by rw [hemp] at hx; exact hx)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
    obtain ⟨R₀, hR₀⟩ := hb.subset_ball x₀
    let R : ℝ := max R₀ r
    have hR : r ≤ R := le_max_right R₀ r
    have hsub : (Ω : Set X) ⊆ Metric.ball x₀ R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ r))
    let τ : X ≃ᵃⁱ[ℝ] X := AffineIsometryEquiv.constVAdd ℝ X x₀
    let Ω₀ : Opens X := ⟨τ ⁻¹' (Ω : Set X), Ω.isOpen.preimage τ.continuous⟩
    have hΩ₀_img : (Ω₀ : Set X) = τ.symm '' (Ω : Set X) := by
      ext y
      simp only [Ω₀, Opens.coe_mk, mem_preimage, mem_image]
      exact ⟨fun hy ↦ ⟨τ y, hy, τ.symm_apply_apply y⟩,
        fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, τ.apply_symm_apply]; exact hz⟩
    have hΩ₀_lip : (Ω₀ : Set X).IsLipschitzDomainWith L :=
      hΩ₀_img ▸ hΩ.image_affineIsometryEquiv τ.symm
    have hΩ₀_conv : Convex ℝ (Ω₀ : Set X) := hconv.affine_preimage τ.toAffineMap
    have hball₀ : Metric.ball (0 : X) r ⊆ (Ω₀ : Set X) := fun y hy ↦ by
      have hdist : dist (τ y) x₀ < r := by
        simpa [τ, Metric.mem_ball, dist_eq_norm] using hy
      exact hball (Metric.mem_ball.2 hdist)
    have hsub₀ : (Ω₀ : Set X) ⊆ Metric.ball (0 : X) R := fun y hy ↦ by
      have hdist : dist (τ y) x₀ < R := Metric.mem_ball.1 (hsub hy)
      simpa [τ, Metric.mem_ball, dist_eq_norm] using hdist
    have hb₀ : Bornology.IsBounded (Ω₀ : Set X) := Metric.isBounded_ball.subset hsub₀
    have hmaps : MapsTo (· + (-x₀)) (Ω : Set X) (Ω₀ : Set X) := fun x hx ↦ by
      change τ (x + (-x₀)) ∈ (Ω : Set X)
      have hτ : τ (x + (-x₀)) = x := by
        change x₀ +ᵥ (x + (-x₀)) = x
        rw [vadd_eq_add]; abel
      rwa [hτ]
    let hcov : Wkp.IsChangeOfVariables 2 Ω Ω₀ (· + (-x₀)) 1 1 :=
      Wkp.IsChangeOfVariables.add_const (-x₀) hmaps
    let C₀ : ℝ := 1 + Real.sqrt ((finrank ℝ X : ℝ) * bochnerReillyConst E (r / 2) R)
    let C₁ : ℝ := max 1 (Wkp.compLBound 2 2 1 1) * C₀
    have hC₀_pos : 0 < C₀ := by
      have := Real.sqrt_nonneg ((finrank ℝ X : ℝ) * bochnerReillyConst E (r / 2) R)
      dsimp only [C₀]; linarith
    have hC₁_pos : 0 < C₁ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hC₀_pos
    refine ⟨C₁, hC₁_pos, fun σ u hu ↦ ?_⟩
    have hσ : 0 ≤ σ := nonneg_of_isSteklovEigenvalue
      ((isSteklovEigenvalue_def hΩ hb σ).mpr ⟨u, hu⟩)
    let u₀ : W1p volume Ω₀ 2 := W1p.compAffineIsometryEquivL τ rfl u
    have hu₀ : IsSteklovEigenfunction hΩ₀_lip hb₀ σ u₀ :=
      isSteklovEigenfunction_compAffineIsometryEquivL τ rfl hΩ hb hΩ₀_lip hb₀ hu
    obtain ⟨W₀, hW₀_low, hW₀_norm⟩ :=
      exists_w22_of_centered_convex_steklov hr hR hΩ₀_conv hball₀ hsub₀ hΩ₀_lip hu₀
    let W : Wkp volume Ω 2 2 := Wkp.compL hcov ENNReal.ofNat_ne_top W₀
    have hW_first : Wkp.firstOrder 1 W = u := by
      refine W1p.ext_value (Lp.ext ?_)
      have hvalW : W1p.value (Wkp.firstOrder 1 W) = Wkp.value 2 W :=
        Wkp.value_firstOrder 1 W
      have hvalW₀ : Wkp.value 2 W₀ = W1p.value u₀ :=
        calc Wkp.value 2 W₀ = Wkp.value 1 (Wkp.lowerOrder 1 W₀) := Wkp.value_succ 1 W₀
          _ = W1p.value (Wkp.lowerOrder 1 W₀) := Wkp.value_one _
          _ = W1p.value u₀ := congrArg W1p.value hW₀_low
      rw [hvalW]
      filter_upwards [Wkp.value_compL_ae hcov ENNReal.ofNat_ne_top W₀,
        hcov.ae_comp (W1p.value_compAffineIsometryEquivL_ae τ (U := Ω₀) rfl u)] with x hx1 hx2
      have hτ : τ (x + (-x₀)) = x := by
        change x₀ +ᵥ (x + (-x₀)) = x
        rw [vadd_eq_add]; abel
      rw [hx1, hvalW₀, hx2, hτ]
    refine ⟨(memDomainHsScale_one_iff Ω u).2 ⟨W, hW_first⟩, ?_⟩
    rw [domainHsScaleNorm_one_eq_w22_norm hW_first]
    have hu₀_norm : ‖u₀‖ ≤ ‖u‖ := W1p.norm_compAffineIsometryEquivL_le τ rfl u
    calc ‖W‖ ≤ Wkp.compLBound 2 2 1 1 * ‖W₀‖ :=
          Wkp.norm_compL_le hcov ENNReal.ofNat_ne_top W₀
      _ ≤ max 1 (Wkp.compLBound 2 2 1 1) * (C₀ * (1 + σ) * ‖u₀‖) :=
          mul_le_mul (le_max_right _ _) hW₀_norm (norm_nonneg W₀)
            (le_trans zero_le_one (le_max_left _ _))
      _ ≤ max 1 (Wkp.compLBound 2 2 1 1) * (C₀ * (1 + σ) * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu₀_norm (by positivity))
            (le_trans zero_le_one (le_max_left _ _))
      _ = C₁ * (1 + σ) * ‖u‖ := by dsimp only [C₁]; ring

/-- **Fractional `H^{1+s}` shift for Steklov eigenfunctions on bounded convex Lipschitz domains**:
for every `0 < s < 1`, every Steklov eigenfunction `u` with eigenvalue `σ` lies in `H^{1+s}(Ω)`
with `domainHsScaleNorm Ω s hs0.le hs1.le u ≤ Cs * (1 + σ) * ‖u‖`. -/
theorem exists_convex_steklov_shift
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (σ : ℝ) (u : W1p volume Ω 2),
        IsSteklovEigenfunction hΩ hb σ u →
          MemDomainHsScale Ω s hs0.le hs1.le u ∧
          domainHsScaleNorm Ω s hs0.le hs1.le u ≤ Cs * (1 + σ) * ‖u‖ := by
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_convex_steklov_h2_bound hΩ hb hconv
  obtain ⟨Cs₀, hCs₀, hshift⟩ := exists_domainHsScaleNorm_le_of_w22 hΩ hb hs0 hs1
  refine ⟨Cs₀ * C₁, mul_pos hCs₀ hC₁, fun σ u hu ↦ ?_⟩
  obtain ⟨hmem1, hnorm1⟩ := hbd1 σ u hu
  obtain ⟨w, hw⟩ := (memDomainHsScale_one_iff Ω u).1 hmem1
  obtain ⟨hmems, hnorms⟩ := hshift u w hw
  rw [domainHsScaleNorm_one_eq_w22_norm hw] at hnorm1
  refine ⟨hmems, ?_⟩
  calc domainHsScaleNorm Ω s hs0.le hs1.le u ≤ Cs₀ * ‖w‖ := hnorms
    _ ≤ Cs₀ * (C₁ * (1 + σ) * ‖u‖) := mul_le_mul_of_nonneg_left hnorm1 hCs₀.le
    _ = Cs₀ * C₁ * (1 + σ) * ‖u‖ := by ring

end GeneralConvexSteklov

end TauCeti
