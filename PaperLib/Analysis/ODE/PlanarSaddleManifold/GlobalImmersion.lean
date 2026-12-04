/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.OpenDomainStability
public import Mathlib.Geometry.Manifold.Immersion

import PaperLib.Analysis.ODE.PlanarSaddleManifold.LocalFlowParam
import PaperLib.Analysis.ODE.PlanarSaddleManifold.LocalStableGraph
import PaperLib.Analysis.ODE.PlanarSaddleManifold.MaximalCurveDomain
import TauCeti.Analysis.ODE.LyapunovPerron.Local
import TauCeti.Geometry.Manifold.IntegralCurve.Flow

/-!
# Global One-Dimensional Immersed Stable Manifold of a Planar Hyperbolic Saddle

Global stable-manifold theorem for planar hyperbolic saddles on an open domain `Ω ⊆ ℝ × ℝ`:
if `v : ℝ × ℝ → ℝ × ℝ` is `C¹` on open `Ω` and `p ∈ Ω` is an equilibrium (`v p = 0`) with
`HasFDerivAt v (prodMatrixCLM M) p` and `M.det < 0`, then the stable basin
`ODE.stableBasinOn v Ω p` is the image of a globally injective `C¹` immersion `γ : ℝ → ℝ × ℝ`
(`Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ`, `∀ s, deriv γ s ≠ 0`, `γ 0 = p`,
`Set.range γ = ODE.stableBasinOn v Ω p`).

## Main declarations

* `ODE.exists_isImmersion_stableBasinOn_of_det_neg`: global 1-dimensional injective `C¹` immersion
  parameterizing `ODE.stableBasinOn v Ω p` for any planar hyperbolic saddle in an open domain `Ω`.
* `ODE.exists_planarSaddleManifold_witnesses`: active linear saddle witness
  (`v(x, y) = (x, -y)` with `stableBasinOn = {q | q.1 = 0}`) and planar sink sharpness contrast
  (`w(x, y) = (-x, -y)` has open 2-dimensional basin `Set.univ` containing `Metric.ball 0 1`).
-/

@[expose] public section

open Filter Manifold Metric Set Topology
open scoped ContDiff NNReal Topology

noncomputable section

namespace ODE

open PlanarSaddleManifold

section MainTheorems

private lemma stableBasinOn_subset_range_glued
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    {p : ℝ × ℝ} (hpΩ : p ∈ Ω) (hp0 : v p = 0)
    {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {r ρ uPos : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (huPos_pos : 0 < uPos) (huPos_le : uPos ≤ ρ)
    {g : (ℝ × ℝ) → (ℝ × ℝ)} {e₁ : ℝ × ℝ} (he₁_norm : ‖e₁‖ = 1)
    (hrange_P : Set.range P = Set.range (fun u : ℝ ↦ u • e₁))
    (hg_zero : g 0 = 0)
    (hset : {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
      y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
      (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ))
    {ℓ : (ℝ × ℝ) →L[ℝ] ℝ} (hℓe₁ : ℓ e₁ = 1)
    {ψ₀ : ℝ → ℝ × ℝ} (hψ₀_def : ψ₀ = fun u ↦ p + u • e₁ + g (u • e₁))
    (hPψ₀ : ∀ u : ℝ, P (ψ₀ u - p) = u • e₁)
    (hℓ_ψ₀ : ∀ u : ℝ, ℓ (P (ψ₀ u - p)) = u)
    (hψ₀0 : ψ₀ 0 = p)
    {qPos qNeg : ℝ × ℝ} (hqPos_def : qPos = ψ₀ uPos) (hqNeg_eq : qNeg = ψ₀ (-uPos))
    (hqPosΩ : qPos ∈ Ω) (hqNegΩ : qNeg ∈ Ω)
    {θPos θNeg : ℝ → ℝ}
    {γ_curve : ℝ → ℝ × ℝ}
    (hγ_def : γ_curve = fun s ↦
      if s ≤ -1 then
        ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
          (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ (θNeg s) :
            (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ)
      else if s < 1 then ψ₀ (uPos * s)
      else
        ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
          (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ (θPos s) :
            (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ))
    (hγ_mid_eq : EqOn γ_curve (fun s ↦ ψ₀ (uPos * s)) (Ioo (-1) 1))
    (hγ0 : γ_curve 0 = p)
    (hhitPos : ∀ u ∈ Ioo 0 uPos, ∃ t ∈ Ioi (0 : ℝ),
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) = ψ₀ u)
    (hhitNeg : ∀ u ∈ Ioo (-uPos) 0, ∃ t ∈ Ioi (0 : ℝ),
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) = ψ₀ u)
    (hIciPos : Ici (0 : ℝ) ⊆ maximalIntegralCurveInterval
      (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) (I := 𝓘(ℝ, ℝ × ℝ))
      (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩)
    (hγPos_lim : Tendsto (fun t ↦
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ)) atTop (𝓝 p))
    (hγPos_cd : ContDiffOn ℝ 1 (fun t ↦
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ))
      (maximalIntegralCurveInterval (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩))
    (hγPos_nep : ∀ t ∈ maximalIntegralCurveInterval
      (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) (I := 𝓘(ℝ, ℝ × ℝ))
      (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩,
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) ≠ p)
    (hγPos_inj : InjOn (fun t ↦
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ))
      (maximalIntegralCurveInterval (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩))
    (hγPos_fwd : ∀ t ≥ 0, ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
      y 0 = ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) - p ∧
      MapsTo y (Ici 0) (closedBall 0 r))
    (hIciNeg : Ici (0 : ℝ) ⊆ maximalIntegralCurveInterval
      (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) (I := 𝓘(ℝ, ℝ × ℝ))
      (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩)
    (hγNeg_lim : Tendsto (fun t ↦
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ)) atTop (𝓝 p))
    (hγNeg_cd : ContDiffOn ℝ 1 (fun t ↦
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ))
      (maximalIntegralCurveInterval (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩))
    (hγNeg_nep : ∀ t ∈ maximalIntegralCurveInterval
      (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) (I := 𝓘(ℝ, ℝ × ℝ))
      (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩,
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) ≠ p)
    (hγNeg_inj : InjOn (fun t ↦
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ))
      (maximalIntegralCurveInterval (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩))
    (hγNeg_fwd : ∀ t ≥ 0, ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
      y 0 = ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ t :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) - p ∧
      MapsTo y (Ici 0) (closedBall 0 r))
    (hθPos_img : θPos '' Ici 1 = maximalIntegralCurveInterval
      (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) (I := 𝓘(ℝ, ℝ × ℝ))
      (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ ∩ Iic 0)
    (hθNeg_img : θNeg '' Iic (-1) = maximalIntegralCurveInterval
      (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) (I := 𝓘(ℝ, ℝ × ℝ))
      (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ ∩ Iic 0)
    (hivt : ∀ {c : ℝ → ℝ × ℝ} {a b u_target : ℝ},
      a ≤ b → ContinuousOn c (Icc a b) →
      (∀ t ∈ Icc a b, ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
        y 0 = c t - p ∧ MapsTo y (Ici 0) (closedBall 0 r)) →
      |u_target| ≤ ρ →
      ((ℓ (P (c a - p)) ≤ u_target ∧ u_target ≤ ℓ (P (c b - p))) ∨
       (ℓ (P (c b - p)) ≤ u_target ∧ u_target ≤ ℓ (P (c a - p)))) →
      ∃ t₀ ∈ Icc a b, c t₀ = p + u_target • e₁ + g (u_target • e₁))
    (hvM : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun z : (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)) ↦
        (⟨z, v z.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))))
    (hγPos0 : ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
      (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ 0 :
        (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) = qPos)
    (hγNeg0 : ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
      (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ 0 :
        (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) = qNeg)
    (hbranches_disj : ∀ t₁ ∈ maximalIntegralCurveInterval
      (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) (I := 𝓘(ℝ, ℝ × ℝ))
      (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩,
      ∀ t₂ ∈ maximalIntegralCurveInterval
        (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) (I := 𝓘(ℝ, ℝ × ℝ))
        (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩,
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qNeg, hqNegΩ⟩ t₁ :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ) ≠
      ((maximalIntegralCurve (M := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨qPos, hqPosΩ⟩ t₂ :
          (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ))
    {y₀ : ℝ × ℝ} (hy₀Ω : y₀ ∈ Ω) {x : ℝ → ℝ × ℝ}
    (hx_sol : IsGlobalForwardODESol v Ω y₀ x) (hx_lim : Tendsto x atTop (𝓝 p)) :
    ∃ s : ℝ, γ_curve s = y₀ := by
  let M_open : TopologicalSpace.Opens (ℝ × ℝ) := ⟨Ω, hΩ⟩
  let vM : (z : M_open) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
  let JPos : Set ℝ :=
    maximalIntegralCurveInterval (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩
  let γPos : ℝ → ℝ × ℝ := fun t ↦
    ((maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩ t : M_open) : ℝ × ℝ)
  let JNeg : Set ℝ :=
    maximalIntegralCurveInterval (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩
  let γNeg : ℝ → ℝ × ℝ := fun t ↦
    ((maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩ t : M_open) : ℝ × ℝ)
  have hP_lim : Tendsto (fun t : ℝ ↦ ‖P (x t - p)‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ P (x t - p)) atTop (𝓝 (P (p - p))) :=
      P.continuous.continuousAt.tendsto.comp (hx_lim.sub (tendsto_const_nhds (x := p)))
    simpa using h0.norm
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖x t - p‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ x t - p) atTop (𝓝 (p - p)) :=
      hx_lim.sub (tendsto_const_nhds (x := p))
    simpa using h0.norm
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hP_lim uPos huPos_pos
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hnorm_lim r hr
  let T : ℝ := max (max T₁ T₂) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_sub : x T - p ∈
      {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
        y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} := by
    refine ⟨⟨fun s ↦ x (T + s) - p, fun s hs ↦ ?_, by simp, fun s hs ↦ ?_⟩, ?_⟩
    · have hd := ((hx_sol.hasDerivWithinAt (add_nonneg hT_pos.le hs)).scomp
        s ((hasDerivWithinAt_id s (Ici 0)).const_add T)
        fun _ hy ↦ add_nonneg hT_pos.le hy)
      simpa only [Function.comp_def, id_eq, mul_one, one_smul, add_sub_cancel] using hd.sub_const p
    · rw [mem_closedBall_zero_iff]
      have hd := hT₂ (T + s) (by linarith [le_max_right T₁ T₂, le_max_left (max T₁ T₂) (1 : ℝ),
        show 0 ≤ s from hs])
      rw [Real.dist_eq, sub_zero] at hd; exact ((le_abs_self _).trans_lt hd).le
    · have hd := hT₁ T ((le_max_left T₁ T₂).trans (le_max_left _ _))
      rw [Real.dist_eq, sub_zero] at hd
      exact ((le_abs_self _).trans_lt hd).le.trans huPos_le
  rw [hset] at hT_sub
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hT_sub
  obtain ⟨u₀, rfl⟩ := hrange_P ▸ hz₀_mem.1
  have hxT_eq : x T = ψ₀ u₀ := by
    rw [hψ₀_def]; calc x T = p + (x T - p) := by abel
      _ = p + u₀ • e₁ + g (u₀ • e₁) := by rw [← hz₀_eq]; abel_nf
  have hu₀_abs : |u₀| < uPos := by
    have hd := hT₁ T ((le_max_left T₁ T₂).trans (le_max_left _ _))
    rw [Real.dist_eq, sub_zero] at hd
    have hP_xT : P (x T - p) = u₀ • e₁ := by rw [hxT_eq, hPψ₀]
    rw [hP_xT, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one] at hd
    exact (le_abs_self _).trans_lt hd
  have hx_sol' : IsGlobalForwardODESol v Ω (x 0) x := hx_sol.apply_zero ▸ hx_sol
  obtain ⟨hIcix, hEqx⟩ := maximalCurve_open_eqOn_Ici_sm hΩ hv hx_sol'
  have hy₀M_eq : (⟨x 0, hx_sol'.mem_domain le_rfl⟩ : M_open) = ⟨y₀, hy₀Ω⟩ :=
    Subtype.ext hx_sol.apply_zero
  rw [hy₀M_eq] at hIcix hEqx
  rcases lt_trichotomy u₀ 0 with hu₀_neg | rfl | hu₀_pos
  · obtain ⟨t₁, ht₁_pos, ht₁_eq⟩ := hhitNeg u₀ ⟨(abs_lt.mp hu₀_abs).1, hu₀_neg⟩
    have hcurve_T : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨y₀, hy₀Ω⟩ T =
        maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩ t₁ :=
      Subtype.ext ((hEqx hT_pos.le).trans (hxT_eq.trans ht₁_eq.symm))
    have hmem_J : t₁ - T ∈ JNeg := by
      have hiff := TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
        (v := vM) (x := ⟨y₀, hy₀Ω⟩) (t := T) (s := -T) hvM (hIcix hT_pos.le)
      rw [hcurve_T, TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
        hvM (hIciNeg ht₁_pos.le)] at hiff
      have h0_mem : 0 ∈ maximalIntegralCurveInterval
          (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨y₀, hy₀Ω⟩ := hIcix le_rfl
      rw [← add_neg_cancel T] at h0_mem
      have h1 := hiff.mpr h0_mem; rwa [← sub_eq_add_neg] at h1
    have hback := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨y₀, hy₀Ω⟩)
      (t := T) (s := -T) hvM (hIcix hT_pos.le) (by simpa only [add_neg_cancel] using hIcix le_rfl)
    rw [add_neg_cancel, maximalIntegralCurve_zero, hcurve_T,
      ← TauCeti.maximalIntegralCurve_add hvM (hIciNeg ht₁_pos.le)
        (by simpa only [← sub_eq_add_neg] using hmem_J)] at hback
    have hy₀_eq : γNeg (t₁ - T) = y₀ := by
      rw [sub_eq_add_neg]; exact congrArg Subtype.val hback.symm
    rcases le_or_gt (t₁ - T) 0 with hle0 | hgt0
    · obtain ⟨s', hs'_le, hs'_eq⟩ := (hθNeg_img ▸ ⟨hmem_J, hle0⟩ : t₁ - T ∈ θNeg '' Iic (-1))
      have hs'_le1 : s' ≤ -1 := hs'_le
      exact ⟨s', by rw [hγ_def]; dsimp only; rw [ite_eq_left hs'_le1]; exact hs'_eq ▸ hy₀_eq⟩
    · have hP_le : ‖P (γNeg (t₁ - T) - p)‖ ≤ uPos := by
        by_contra hgt_u; push Not at hgt_u
        have hmem_c₁ : P (γNeg (t₁ - T) - p) ∈ range fun u : ℝ ↦ u • e₁ := by
          rw [← hrange_P]; exact Set.mem_range_self _
        obtain ⟨c₁, hc₁⟩ := hmem_c₁
        have hc₁_abs : uPos < |c₁| := by
          rwa [← hc₁, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one] at hgt_u
        have hc₁_ℓ : ℓ (P (γNeg (t₁ - T) - p)) = c₁ := by
          rw [← hc₁, map_smul, hℓe₁, smul_eq_mul, mul_one]
        rcases le_or_gt 0 c₁ with hc₁_nn | hc₁_neg
        · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt (u_target := 0) hgt0.le
            (hγNeg_cd.continuousOn.mono (Icc_subset_Ici_self.trans hIciNeg))
            (fun t ht ↦ hγNeg_fwd t ht.1) (by simpa using hρ.le)
            (Or.inl ⟨by
                change ℓ (P (γNeg 0 - p)) ≤ 0
                dsimp only [γNeg, vM]
                rw [hγNeg0, hqNeg_eq, hℓ_ψ₀]; exact neg_nonpos.mpr huPos_pos.le,
              hc₁_ℓ ▸ hc₁_nn⟩)
          exact hγNeg_nep t₀ (hIciNeg ht₀_mem.1) (ht₀_eq.trans (by simp [hg_zero]))
        · have hc₁_lt : c₁ < -uPos := by rw [abs_of_neg hc₁_neg] at hc₁_abs; linarith
          have hlim : Tendsto (fun t : ℝ ↦ ℓ (P (γNeg t - p))) atTop (𝓝 0) := by
            have h0 : Tendsto (fun t ↦ ℓ (P (γNeg t - p))) atTop (𝓝 (ℓ (P (p - p)))) :=
              (ℓ.comp P).continuous.continuousAt.tendsto.comp
                (hγNeg_lim.sub (tendsto_const_nhds (x := p)))
            simpa using h0
          obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp hlim uPos huPos_pos
          let T' : ℝ := max T₃ (t₁ - T + 1)
          have hT'_gt : -uPos < ℓ (P (γNeg T' - p)) := by
            have hd := hT₃ T' (le_max_left _ _); rw [Real.dist_eq, sub_zero, abs_lt] at hd
            exact hd.1
          obtain ⟨t', ht'_mem, ht'_eq⟩ := hivt (u_target := -uPos)
            (by linarith [le_max_right T₃ (t₁ - T + 1)] : t₁ - T ≤ T')
            (hγNeg_cd.continuousOn.mono
              ((show Icc (t₁ - T) T' ⊆ Ici 0 from fun _ hx ↦ le_trans hgt0.le hx.1).trans hIciNeg))
            (fun t ht ↦ hγNeg_fwd t (le_trans (le_of_lt hgt0) ht.1))
            (by rw [abs_neg, abs_of_pos huPos_pos]; exact huPos_le)
            (Or.inl ⟨hc₁_ℓ ▸ hc₁_lt.le, hT'_gt.le⟩)
          have ht'0 := hγNeg_inj (hIciNeg (by simp only [mem_Ici]; linarith [ht'_mem.1, hgt0]))
            (hIciNeg le_rfl) ((ht'_eq.trans (by rw [hqNeg_eq, hψ₀_def])).trans hγNeg0.symm)
          linarith [ht'_mem.1]
      have hy₀_sub : y₀ - p ∈
          {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
            y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} :=
        ⟨hy₀_eq ▸ hγNeg_fwd (t₁ - T) hgt0.le, hy₀_eq ▸ hP_le.trans huPos_le⟩
      rw [hset] at hy₀_sub
      obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := hy₀_sub
      obtain ⟨u₁, rfl⟩ := hrange_P ▸ hz₁_mem.1
      have hy₀_ψ : y₀ = ψ₀ u₁ := by
        rw [hψ₀_def]; calc y₀ = p + (y₀ - p) := by abel
          _ = p + u₁ • e₁ + g (u₁ • e₁) := by rw [← hz₁_eq]; abel_nf
      have hu₁_lt : |u₁| < uPos := by
        refine lt_of_le_of_ne ?_ fun heq_abs ↦ ?_
        · have hP_y : P (y₀ - p) = u₁ • e₁ := by rw [hy₀_ψ, hPψ₀]
          rw [hy₀_eq, hP_y, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one] at hP_le
          exact hP_le
        · rcases abs_cases u₁ with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1] at heq_abs
            have hqPos_u1 : qPos = ψ₀ u₁ := hqPos_def.trans (congrArg ψ₀ heq_abs.symm)
            exact absurd ((hγPos0.trans (hqPos_u1.trans hy₀_ψ.symm)).trans hy₀_eq.symm)
              (fun h ↦ hbranches_disj (t₁ - T) (hIciNeg hgt0.le) 0 (hIciPos le_rfl) h.symm)
          · rw [h1] at heq_abs
            have hu1_eq : u₁ = -uPos := by linarith
            have ht0 := hγNeg_inj (hIciNeg hgt0.le) (hIciNeg le_rfl)
              (hy₀_eq.trans ((hy₀_ψ.trans (by rw [hu1_eq]; exact hqNeg_eq.symm)).trans hγNeg0.symm))
            linarith
      let s' : ℝ := u₁ / uPos
      have hu₁_bnd := abs_lt.mp hu₁_lt
      have hs'_mem : s' ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(lt_div_iff₀ huPos_pos).mpr (by linarith [hu₁_bnd.1]),
         (div_lt_iff₀ huPos_pos).mpr (by linarith [hu₁_bnd.2])⟩
      have hmid : γ_curve s' = ψ₀ (uPos * s') := hγ_mid_eq hs'_mem
      have hus' : uPos * s' = u₁ := mul_div_cancel₀ _ huPos_pos.ne'
      exact ⟨s', by rw [hmid, hus', ← hy₀_ψ]⟩
  · have hcurve_T : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨y₀, hy₀Ω⟩ T =
        ⟨p, hpΩ⟩ := Subtype.ext ((hEqx hT_pos.le).trans (hxT_eq.trans hψ₀0))
    have hback := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨y₀, hy₀Ω⟩)
      (t := T) (s := -T) hvM (hIcix hT_pos.le) (by simpa only [add_neg_cancel] using hIcix le_rfl)
    rw [add_neg_cancel, maximalIntegralCurve_zero, hcurve_T] at hback
    have hp_sol : IsGlobalForwardODESol v Ω ((fun _ : ℝ ↦ p) 0) (fun _ : ℝ ↦ p) :=
      ⟨rfl, fun _ _ ↦ hpΩ, fun t _ ↦ by simpa [hp0] using hasDerivWithinAt_const t (Ici (0 : ℝ)) p⟩
    obtain ⟨hp_Ici, hp_eq⟩ := maximalCurve_open_eqOn_Ici_sm (x := fun _ : ℝ ↦ p) hΩ hv hp_sol
    have hp_negT : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨p, hpΩ⟩ (-T) =
        ⟨p, hpΩ⟩ := by
      have hT_eq : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨p, hpΩ⟩ T =
          ⟨p, hpΩ⟩ := Subtype.ext (hp_eq hT_pos.le)
      have ha := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨p, hpΩ⟩)
        (t := T) (s := -T) hvM (hp_Ici hT_pos.le)
        (by simpa only [add_neg_cancel] using hp_Ici le_rfl)
      rw [add_neg_cancel, maximalIntegralCurve_zero, hT_eq] at ha
      exact ha.symm
    rw [hp_negT] at hback
    exact ⟨0, hγ0.trans (congrArg Subtype.val hback.symm)⟩
  · obtain ⟨t₁, ht₁_pos, ht₁_eq⟩ := hhitPos u₀ ⟨hu₀_pos, (abs_lt.mp hu₀_abs).2⟩
    have hcurve_T : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨y₀, hy₀Ω⟩ T =
        maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩ t₁ :=
      Subtype.ext ((hEqx hT_pos.le).trans (hxT_eq.trans ht₁_eq.symm))
    have hmem_J : t₁ - T ∈ JPos := by
      have hiff := TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
        (v := vM) (x := ⟨y₀, hy₀Ω⟩) (t := T) (s := -T) hvM (hIcix hT_pos.le)
      have hiff₂ := TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
        (v := vM) (x := ⟨qPos, hqPosΩ⟩) (t := t₁) (s := -T) hvM (hIciPos ht₁_pos.le)
      rw [hcurve_T] at hiff
      have h0_mem : 0 ∈ maximalIntegralCurveInterval
          (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨y₀, hy₀Ω⟩ := hIcix le_rfl
      rw [← add_neg_cancel T] at h0_mem
      have h1 := hiff₂.mp (hiff.mpr h0_mem); rwa [← sub_eq_add_neg] at h1
    have hback := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨y₀, hy₀Ω⟩)
      (t := T) (s := -T) hvM (hIcix hT_pos.le) (by simpa only [add_neg_cancel] using hIcix le_rfl)
    rw [add_neg_cancel, maximalIntegralCurve_zero, hcurve_T,
      ← TauCeti.maximalIntegralCurve_add hvM (hIciPos ht₁_pos.le)
        (by simpa only [← sub_eq_add_neg] using hmem_J)] at hback
    have hy₀_eq : γPos (t₁ - T) = y₀ := by
      rw [sub_eq_add_neg]; exact congrArg Subtype.val hback.symm
    rcases le_or_gt (t₁ - T) 0 with hle0 | hgt0
    · obtain ⟨s', hs'_ge, hs'_eq⟩ := (hθPos_img ▸ ⟨hmem_J, hle0⟩ : t₁ - T ∈ θPos '' Ici 1)
      have hs'_ge1 : 1 ≤ s' := hs'_ge
      exact ⟨s', by
        rw [hγ_def]; dsimp only
        rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hs'_ge1)]
        exact hs'_eq ▸ hy₀_eq⟩
    · have hP_le : ‖P (γPos (t₁ - T) - p)‖ ≤ uPos := by
        by_contra hgt_u; push Not at hgt_u
        have hmem_c₁ : P (γPos (t₁ - T) - p) ∈ range fun u : ℝ ↦ u • e₁ := by
          rw [← hrange_P]; exact Set.mem_range_self _
        obtain ⟨c₁, hc₁⟩ := hmem_c₁
        have hc₁_abs : uPos < |c₁| := by
          rwa [← hc₁, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one] at hgt_u
        have hc₁_ℓ : ℓ (P (γPos (t₁ - T) - p)) = c₁ := by
          rw [← hc₁, map_smul, hℓe₁, smul_eq_mul, mul_one]
        rcases le_or_gt c₁ 0 with hc₁_np | hc₁_pos
        · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt (u_target := 0) hgt0.le
            (hγPos_cd.continuousOn.mono (Icc_subset_Ici_self.trans hIciPos))
            (fun t ht ↦ hγPos_fwd t ht.1) (by simpa using hρ.le)
            (Or.inr ⟨hc₁_ℓ ▸ hc₁_np, by
              change 0 ≤ ℓ (P (γPos 0 - p))
              dsimp only [γPos, vM]
              rw [hγPos0, hqPos_def, hℓ_ψ₀]; exact huPos_pos.le⟩)
          exact hγPos_nep t₀ (hIciPos ht₀_mem.1) (ht₀_eq.trans (by simp [hg_zero]))
        · have hc₁_gt : uPos < c₁ := by rw [abs_of_pos hc₁_pos] at hc₁_abs; exact hc₁_abs
          have hlim : Tendsto (fun t : ℝ ↦ ℓ (P (γPos t - p))) atTop (𝓝 0) := by
            have h0 : Tendsto (fun t ↦ ℓ (P (γPos t - p))) atTop (𝓝 (ℓ (P (p - p)))) :=
              (ℓ.comp P).continuous.continuousAt.tendsto.comp
                (hγPos_lim.sub (tendsto_const_nhds (x := p)))
            simpa using h0
          obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp hlim uPos huPos_pos
          let T' : ℝ := max T₃ (t₁ - T + 1)
          have hT'_lt : ℓ (P (γPos T' - p)) < uPos := by
            have hd := hT₃ T' (le_max_left _ _); rw [Real.dist_eq, sub_zero, abs_lt] at hd
            exact hd.2
          obtain ⟨t', ht'_mem, ht'_eq⟩ := hivt (u_target := uPos)
            (by linarith [le_max_right T₃ (t₁ - T + 1)] : t₁ - T ≤ T')
            (hγPos_cd.continuousOn.mono
              ((show Icc (t₁ - T) T' ⊆ Ici 0 from fun _ hx ↦ le_trans hgt0.le hx.1).trans hIciPos))
            (fun t ht ↦ hγPos_fwd t (le_trans (le_of_lt hgt0) ht.1))
            (by rw [abs_of_pos huPos_pos]; exact huPos_le)
            (Or.inr ⟨hT'_lt.le, hc₁_ℓ ▸ hc₁_gt.le⟩)
          have ht'0 := hγPos_inj (hIciPos (by simp only [mem_Ici]; linarith [ht'_mem.1, hgt0]))
            (hIciPos le_rfl) ((ht'_eq.trans (by rw [hqPos_def, hψ₀_def])).trans hγPos0.symm)
          linarith [ht'_mem.1]
      have hy₀_sub : y₀ - p ∈
          {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
            y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} :=
        ⟨hy₀_eq ▸ hγPos_fwd (t₁ - T) hgt0.le, hy₀_eq ▸ hP_le.trans huPos_le⟩
      rw [hset] at hy₀_sub
      obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := hy₀_sub
      obtain ⟨u₁, rfl⟩ := hrange_P ▸ hz₁_mem.1
      have hy₀_ψ : y₀ = ψ₀ u₁ := by
        rw [hψ₀_def]; calc y₀ = p + (y₀ - p) := by abel
          _ = p + u₁ • e₁ + g (u₁ • e₁) := by rw [← hz₁_eq]; abel_nf
      have hu₁_lt : |u₁| < uPos := by
        refine lt_of_le_of_ne ?_ fun heq_abs ↦ ?_
        · have hP_y : P (y₀ - p) = u₁ • e₁ := by rw [hy₀_ψ, hPψ₀]
          rw [hy₀_eq, hP_y, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one] at hP_le
          exact hP_le
        · rcases abs_cases u₁ with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1] at heq_abs
            have hqPos_u1 : qPos = ψ₀ u₁ := hqPos_def.trans (congrArg ψ₀ heq_abs.symm)
            have ht0 := hγPos_inj (hIciPos hgt0.le) (hIciPos le_rfl)
              (hy₀_eq.trans ((hy₀_ψ.trans hqPos_u1.symm).trans hγPos0.symm))
            linarith
          · rw [h1] at heq_abs
            have hqNeg_u1 : qNeg = ψ₀ u₁ := by
              rw [← heq_abs, neg_neg] at hqNeg_eq; exact hqNeg_eq
            exact absurd ((hγNeg0.trans (hqNeg_u1.trans hy₀_ψ.symm)).trans hy₀_eq.symm)
              (hbranches_disj 0 (hIciNeg le_rfl) (t₁ - T) (hIciPos hgt0.le))
      let s' : ℝ := u₁ / uPos
      have hu₁_bnd := abs_lt.mp hu₁_lt
      have hs'_mem : s' ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(lt_div_iff₀ huPos_pos).mpr (by linarith [hu₁_bnd.1]),
         (div_lt_iff₀ huPos_pos).mpr (by linarith [hu₁_bnd.2])⟩
      have hmid : γ_curve s' = ψ₀ (uPos * s') := hγ_mid_eq hs'_mem
      have hus' : uPos * s' = u₁ := mul_div_cancel₀ _ huPos_pos.ne'
      exact ⟨s', by rw [hmid, hus', ← hy₀_ψ]⟩

/-- **Global one-dimensional immersed stable manifold of a planar hyperbolic saddle**
(`thm:ode-planar-saddle-immersion`): if `v : ℝ × ℝ → ℝ × ℝ` is `C¹` on an open subset
`Ω ⊆ ℝ × ℝ` and `p ∈ Ω` is an equilibrium (`v p = 0`) whose Jacobian matrix `M` has `M.det < 0`,
then `ODE.stableBasinOn v Ω p` is the image of a globally injective `C¹` immersion
`γ : ℝ → ℝ × ℝ` with `γ 0 = p` and nonvanishing derivative `deriv γ s ≠ 0` everywhere. -/
theorem exists_isImmersion_stableBasinOn_of_det_neg
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    {p : ℝ × ℝ} (hpΩ : p ∈ Ω) (hp0 : v p = 0) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hv' : HasFDerivAt v (prodMatrixCLM M) p) (hdet : M.det < 0) :
    ∃ γ : ℝ → ℝ × ℝ,
      Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ ∧
      (∀ s : ℝ, deriv γ s ≠ 0) ∧
      Function.Injective γ ∧
      γ 0 = p ∧
      Set.range γ = stableBasinOn v Ω p := by
  obtain ⟨P, r, hr, ρ, hρ, g, C, e₁, hball_Ω, hP, he₁_norm, hPe₁, hrange_P,
    hg_lip, hg_zero, hg_fderiv, hg_cd, hPg, hg_P, hset, htend⟩ :=
    exists_planar_saddle_localStableGraph_in_domain hΩ hv hpΩ hp0 hv' hdet
  have he₁_ne : e₁ ≠ 0 := ne_of_apply_ne norm (by simp [he₁_norm])
  obtain ⟨ℓ, hℓe₁⟩ := exists_coordFunctional_eq_one he₁_ne
  let ψ₀ : ℝ → ℝ × ℝ := fun u ↦ p + u • e₁ + g (u • e₁)
  have hPψ₀ : ∀ u : ℝ, P (ψ₀ u - p) = u • e₁ := fun u ↦ by
    have hsub : ψ₀ u - p = u • e₁ + g (u • e₁) := by dsimp [ψ₀]; abel
    rw [hsub, map_add, map_smul, hPe₁, hPg, add_zero]
  have hℓ_ψ₀ : ∀ u : ℝ, ℓ (P (ψ₀ u - p)) = u := fun u ↦ by
    rw [hPψ₀, map_smul, hℓe₁, smul_eq_mul, mul_one]
  have hψ₀0 : ψ₀ 0 = p := by simp [ψ₀, hg_zero]
  have hψ₀_inj : Function.Injective ψ₀ := fun u₁ u₂ heq ↦ by
    have h1 : P (ψ₀ u₁ - p) = P (ψ₀ u₂ - p) := congrArg (fun z ↦ P (z - p)) heq
    rw [hPψ₀, hPψ₀] at h1; exact smul_left_injective ℝ he₁_ne h1
  let ρ₁ : ℝ := min (ρ / 2) (r / (4 * (1 + (C : ℝ))))
  have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hρ) (div_pos hr (by positivity))
  have hρ₁_le : ρ₁ ≤ ρ := (min_le_left _ _).trans (half_le_self hρ.le)
  have hψ₀_ball : ∀ u ∈ Icc (-ρ₁) ρ₁, ψ₀ u ∈ Metric.ball p (r / 2) := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ψ₀ u - p = u • e₁ + g (u • e₁) := by dsimp [ψ₀]; abel
    have hgu : ‖g (u • e₁)‖ ≤ (C : ℝ) * ‖u • e₁‖ := by
      simpa [hg_zero] using hg_lip.norm_sub_le (u • e₁) 0
    have hu_norm : ‖u • e₁‖ = |u| := by
      rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
    have habs_le : |u| ≤ r / (4 * (1 + (C : ℝ))) := (abs_le.mpr hu).trans (min_le_right _ _)
    calc ‖ψ₀ u - p‖ ≤ ‖u • e₁‖ + ‖g (u • e₁)‖ := by rw [hsub]; exact norm_add_le _ _
      _ ≤ (1 + (C : ℝ)) * |u| := by rw [hu_norm] at hgu; linarith
      _ ≤ (1 + (C : ℝ)) * (r / (4 * (1 + (C : ℝ)))) :=
          mul_le_mul_of_nonneg_left habs_le (by positivity)
      _ = r / 4 := by field_simp
      _ < r / 2 := by linarith
  have hψ₀_cd : ContDiffOn ℝ 1 ψ₀ (Ioo (-ρ₁) ρ₁) := fun u hu ↦ by
    have hu_mem : u • e₁ ∈ closedBall (0 : ℝ × ℝ) ρ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
      exact (abs_le.mpr ⟨hu.1.le, hu.2.le⟩).trans hρ₁_le
    have hlin : ContDiffAt ℝ 1 (fun s : ℝ ↦ s • e₁) u :=
      (contDiff_id.smul contDiff_const).contDiffAt
    exact ((contDiffAt_const.add hlin).add ((hg_cd (u • e₁) hu_mem).comp u hlin)).contDiffWithinAt
  have hψ₀_deriv : ∀ u ∈ Ioo (-ρ₁) ρ₁, deriv ψ₀ u ≠ 0 := fun u hu hd0 ↦ by
    have hψ_at : HasDerivAt ψ₀ (deriv ψ₀ u) u :=
      ((hψ₀_cd.contDiffAt (Ioo_mem_nhds hu.1 hu.2)).differentiableAt one_ne_zero).hasDerivAt
    have hP_at : HasDerivAt (fun s : ℝ ↦ P (ψ₀ s - p)) (P (deriv ψ₀ u)) u :=
      P.hasFDerivAt.comp_hasDerivAt u (hψ_at.sub_const p)
    have hlin_at : HasDerivAt (fun s : ℝ ↦ s • e₁) e₁ u := by
      simpa using (hasDerivAt_id u).smul_const e₁
    rw [show (fun s : ℝ ↦ P (ψ₀ s - p)) = fun s : ℝ ↦ s • e₁ from funext hPψ₀] at hP_at
    have heq := hP_at.unique hlin_at; rw [hd0, map_zero] at heq; exact he₁_ne heq.symm
  let uPos : ℝ := ρ₁ / 2
  have huPos_pos : 0 < uPos := half_pos hρ₁_pos
  let qPos : ℝ × ℝ := ψ₀ uPos
  let qNeg : ℝ × ℝ := ψ₀ (-ρ₁ / 2)
  have hqPosΩ : qPos ∈ Ω :=
    hball_Ω (ball_subset_closedBall ((Metric.ball_subset_ball (half_lt_self hr).le)
      (hψ₀_ball uPos ⟨by dsimp [uPos]; linarith, by dsimp [uPos]; linarith⟩)))
  have hqNegΩ : qNeg ∈ Ω :=
    hball_Ω (ball_subset_closedBall ((Metric.ball_subset_ball (half_lt_self hr).le)
      (hψ₀_ball (-ρ₁ / 2) ⟨by linarith, by linarith⟩)))
  let M_open : TopologicalSpace.Opens (ℝ × ℝ) := ⟨Ω, hΩ⟩
  let vM : (z : M_open) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
  let JPos : Set ℝ :=
    maximalIntegralCurveInterval (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩
  let γPos : ℝ → ℝ × ℝ := fun t ↦
    ((maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩ t : M_open) : ℝ × ℝ)
  let JNeg : Set ℝ :=
    maximalIntegralCurveInterval (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩
  let γNeg : ℝ → ℝ × ℝ := fun t ↦
    ((maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩ t : M_open) : ℝ × ℝ)
  have hrange_P' : ∀ z ∈ Set.range P, ∃ c : ℝ, z = c • e₁ := by
    intro z hz; rw [hrange_P] at hz; obtain ⟨c, rfl⟩ := hz; exact ⟨c, rfl⟩
  obtain ⟨τPos, ηPos, hηPos_pos, hηPos_lt, hτPos_cd, hτPos1, hτPos'1, hτPos_eq, hhitPos⟩ :=
    exists_right_local_flow_reparam hΩ hv hpΩ hp0 hℓe₁ hball_Ω hr hρ hρ₁_pos hρ₁_le
      he₁_norm hPe₁ hrange_P' hPg hset htend rfl hψ₀_cd hψ₀_inj hψ₀_deriv hψ₀_ball hqPosΩ
  obtain ⟨τNeg, ηNeg, hηNeg_pos, hηNeg_lt, hτNeg_cd, hτNeg1, hτNeg'1, hτNeg_eq, hhitNeg⟩ :=
    exists_left_local_flow_reparam hΩ hv hpΩ hp0 hℓe₁ hball_Ω hr hρ hρ₁_pos hρ₁_le
      he₁_norm hPe₁ hrange_P' hPg hset htend rfl hψ₀_cd hψ₀_inj hψ₀_deriv hψ₀_ball hqNegΩ
  have hex_sol_local : ∀ u : ℝ, |u| ≤ ρ →
      ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol v Ω (ψ₀ u) x ∧
        MapsTo (fun t ↦ x t - p) (Ici 0) (closedBall 0 r) ∧
        Tendsto x atTop (𝓝 p) := fun u hu ↦ by
    have hu_mem : u • e₁ + g (u • e₁) ∈
        (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) := by
      refine ⟨u • e₁, ⟨⟨u • e₁, by rw [map_smul, hPe₁]⟩, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]; exact hu
    rw [← hset] at hu_mem
    obtain ⟨⟨y, hy_ic, hy0, hy_maps⟩, _⟩ := hu_mem
    refine ⟨fun t ↦ p + y t, ⟨by dsimp; rw [hy0]; simp [ψ₀]; abel, fun t ht ↦ hball_Ω ?_,
      fun t ht ↦ ?_⟩, by simpa using hy_maps,
      by simpa using tendsto_const_nhds.add (htend y hy_ic hy_maps)⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp (hy_maps ht)
    · have hd := (hy_ic t ht).const_add p; simpa only [add_sub_cancel_left] using hd
  have hbranch_props : ∀ (u₀ : ℝ) (hu₀_abs : |u₀| ≤ ρ) (hu₀_ne : u₀ ≠ 0) (hqΩ : ψ₀ u₀ ∈ Ω),
      let J : Set ℝ := maximalIntegralCurveInterval (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨ψ₀ u₀, hqΩ⟩
      let c : ℝ → ℝ × ℝ := fun t ↦
        ((maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨ψ₀ u₀, hqΩ⟩ t : M_open) : ℝ × ℝ)
      Ici (0 : ℝ) ⊆ J ∧ Tendsto c atTop (𝓝 p) ∧
      ContDiffOn ℝ 1 c J ∧ (∀ t ∈ J, HasDerivAt c (v (c t)) t) ∧
      (∀ t ∈ J, c t ≠ p) ∧ InjOn c J ∧ (∀ t ∈ J, c t ∈ stableBasinOn v Ω p) ∧
      ((BddBelow J ∧ J = Ioi (sInf J) ∧ sInf J < 0) ∨ (¬ BddBelow J ∧ J = univ)) ∧
      (∀ t ≥ 0, ∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
        y 0 = c t - p ∧ MapsTo y (Ici 0) (closedBall 0 r)) := by
    intro u₀ hu₀_abs hu₀_ne hqΩ J c
    obtain ⟨x, hx_sol, hx_ball, hx_lim⟩ := hex_sol_local u₀ hu₀_abs
    have hx_sol' : IsGlobalForwardODESol v Ω (x 0) x := hx_sol.apply_zero ▸ hx_sol
    obtain ⟨hIci, hEq⟩ := maximalCurve_open_eqOn_Ici_sm hΩ hv hx_sol'
    have hM_eq : (⟨x 0, hx_sol'.mem_domain le_rfl⟩ : M_open) = ⟨ψ₀ u₀, hqΩ⟩ :=
      Subtype.ext hx_sol.apply_zero
    rw [hM_eq] at hIci hEq
    have hc_lim : Tendsto c atTop (𝓝 p) :=
      hx_lim.congr'
        (Filter.eventually_of_mem (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ (hEq ht).symm)
    obtain ⟨hcd, hderiv⟩ := maximalCurve_open_contDiffOn_and_hasDerivAt hΩ hv hqΩ
    have hq_ne : ψ₀ u₀ ≠ p := fun h ↦ by
      have h0 : P (ψ₀ u₀ - p) = 0 := by rw [h, sub_self, map_zero]
      rw [hPψ₀] at h0; exact hu₀_ne ((smul_eq_zero.mp h0).resolve_right he₁_ne)
    obtain ⟨hne_p, hinj⟩ :=
      maximalCurve_open_ne_eq_and_injOn hΩ hv hqΩ hpΩ hp0 hq_ne hIci hc_lim
    refine ⟨hIci, hc_lim, hcd, hderiv, hne_p, hinj,
      maximalCurve_open_mem_stableBasinOn_of_tendsto hΩ hv hqΩ hIci hc_lim,
      maximalCurve_open_interval_eq_Ioi_or_univ hΩ hqΩ hIci, fun t ht ↦ ?_⟩
    refine ⟨fun s ↦ c (t + s) - p, fun s hs ↦ ?_, by simp, fun s hs ↦ ?_⟩
    · have hd := (hderiv (t + s) (hIci (show 0 ≤ t + s by linarith [show 0 ≤ s from hs]))).scomp
        s ((hasDerivAt_id s).const_add t)
      change HasDerivWithinAt (fun s ↦ c (t + s) - p) (v (p + (c (t + s) - p))) (Ici 0) s
      dsimp [c, vM]
      simpa only [Function.comp_def, id_eq, mul_one, one_smul, add_sub_cancel] using
        (hd.sub_const p).hasDerivWithinAt (s := Ici 0)
    · have h1 : c (t + s) = x (t + s) := hEq (show 0 ≤ t + s by linarith [show 0 ≤ s from hs])
      dsimp only; rw [h1]; exact hx_ball (show 0 ≤ t + s by linarith [show 0 ≤ s from hs])
  obtain ⟨hIciPos, hγPos_lim, hγPos_cd, hγPos_deriv, hγPos_nep, hγPos_inj,
      hγPos_basin, hJPos_int, hγPos_fwd⟩ :=
    hbranch_props uPos (by rw [abs_of_pos huPos_pos]; dsimp [uPos]; linarith) huPos_pos.ne' hqPosΩ
  obtain ⟨hIciNeg, hγNeg_lim, hγNeg_cd, hγNeg_deriv, hγNeg_nep, hγNeg_inj,
      hγNeg_basin, hJNeg_int, hγNeg_fwd⟩ :=
    hbranch_props (-ρ₁ / 2)
      (by
        rw [abs_div, abs_neg, abs_of_pos hρ₁_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith)
      (by linarith) hqNegΩ
  obtain ⟨θPos, η'Pos, hη'Pos_pos, hη'Pos_le, hθPos_cd, hθPos_neg,
      hθPos_eq, hθPos1, hθPos_anti, hθPos_img⟩ :=
    exists_glued_right_branch_param hηPos_pos hηPos_lt hτPos_cd hτPos1 hτPos'1 hJPos_int
  obtain ⟨θNeg, η'Neg, hη'Neg_pos, hη'Neg_le, hθNeg_cd, hθNeg_pos,
      hθNeg_eq, hθNeg1, hθNeg_mono, hθNeg_img⟩ :=
    exists_glued_left_branch_param hηNeg_pos hηNeg_lt hτNeg_cd hτNeg1 hτNeg'1 hJNeg_int
  have hθPos_maps : MapsTo θPos (Ioi (1 - η'Pos)) JPos := fun s hs ↦ by
    rcases lt_or_ge s 1 with hlt | hge
    · rw [hθPos_eq ⟨hs, hlt⟩]
      exact (hτPos_eq s ⟨by linarith [show 1 - η'Pos < s from hs, hη'Pos_le], by linarith⟩).1
    · have hmem : θPos s ∈ θPos '' Ici 1 := ⟨s, hge, rfl⟩; rw [hθPos_img] at hmem; exact hmem.1
  have hθNeg_maps : MapsTo θNeg (Iio (-1 + η'Neg)) JNeg := fun s hs ↦ by
    rcases le_or_gt s (-1) with hle | hgt
    · have hmem : θNeg s ∈ θNeg '' Iic (-1) := ⟨s, hle, rfl⟩; rw [hθNeg_img] at hmem; exact hmem.1
    · rw [hθNeg_eq ⟨hgt, hs⟩]
      exact (hτNeg_eq s ⟨by linarith, by linarith [show s < -1 + η'Neg from hs, hη'Neg_le]⟩).1
  let γ : ℝ → ℝ × ℝ := fun s ↦
    if s ≤ -1 then γNeg (θNeg s)
    else if s < 1 then ψ₀ (uPos * s)
    else γPos (θPos s)
  have hγ_left_eq : EqOn γ (γNeg ∘ θNeg) (Iio (-1 + η'Neg)) := fun s hs ↦ by
    dsimp [γ, Function.comp_def]; split_ifs with hle hlt
    · rfl
    · rw [hθNeg_eq ⟨not_le.mp hle, hs⟩]
      exact (hτNeg_eq s ⟨by linarith [not_le.mp hle],
        by linarith [show s < -1 + η'Neg from hs, hη'Neg_le]⟩).2
    · exfalso; linarith [show s < -1 + η'Neg from hs, hη'Neg_le, hηNeg_lt]
  have hγ_mid_eq : EqOn γ (fun s ↦ ψ₀ (uPos * s)) (Ioo (-1) 1) := fun s hs ↦ by
    dsimp [γ]; rw [ite_eq_right (not_le.mpr hs.1), ite_eq_left hs.2]
  have hγ_right_eq : EqOn γ (γPos ∘ θPos) (Ioi (1 - η'Pos)) := fun s hs ↦ by
    dsimp [γ, Function.comp_def]; split_ifs with hle hlt
    · exfalso; linarith [show 1 - η'Pos < s from hs, hη'Pos_le, hηPos_lt]
    · rw [hθPos_eq ⟨hs, hlt⟩]
      exact (hτPos_eq s ⟨by linarith [show 1 - η'Pos < s from hs, hη'Pos_le], by linarith⟩).2
    · rfl
  have hγ_cd : ContDiff ℝ 1 γ := by
    rw [contDiff_iff_contDiffAt]; intro s
    rcases lt_or_ge s (-1 + η'Neg / 2) with hs1 | hs1
    · have hnhds : Iio (-1 + η'Neg) ∈ 𝓝 s := Iio_mem_nhds (by linarith)
      exact ((hγNeg_cd.comp hθNeg_cd hθNeg_maps).contDiffAt hnhds).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun x hx ↦ hγ_left_eq hx)
    · rcases lt_or_ge s (1 - η'Pos / 2) with hs2 | hs2
      · have hnhds : Ioo (-1) 1 ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
        have hcomp : ContDiffOn ℝ 1 (fun x : ℝ ↦ ψ₀ (uPos * x)) (Ioo (-1) 1) :=
          hψ₀_cd.comp (contDiff_const.mul contDiff_id).contDiffOn fun x hx ↦
            ⟨by dsimp [uPos]; nlinarith [hx.1, hρ₁_pos],
             by dsimp [uPos]; nlinarith [hx.2, hρ₁_pos]⟩
        exact (hcomp.contDiffAt hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun x hx ↦ hγ_mid_eq hx)
      · have hnhds : Ioi (1 - η'Pos) ∈ 𝓝 s := Ioi_mem_nhds (by linarith)
        exact ((hγPos_cd.comp hθPos_cd hθPos_maps).contDiffAt hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun x hx ↦ hγ_right_eq hx)
  have hγ_deriv_ne : ∀ s : ℝ, deriv γ s ≠ 0 := by
    intro s
    rcases lt_or_ge s (-1 + η'Neg / 2) with hs1 | hs1
    · have hnhds : Iio (-1 + η'Neg) ∈ 𝓝 s := Iio_mem_nhds (by linarith)
      have hs_mem : s ∈ Iio (-1 + η'Neg) := by simp only [mem_Iio]; linarith
      have heq : γ =ᶠ[𝓝 s] (γNeg ∘ θNeg) := Filter.eventually_of_mem hnhds fun x hx ↦ hγ_left_eq hx
      rw [heq.deriv_eq]
      have hθ_at := ((hθNeg_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
      rw [((hγNeg_deriv (θNeg s) (hθNeg_maps hs_mem)).scomp s hθ_at).deriv]
      refine smul_ne_zero (hθNeg_pos s hs_mem).ne' fun hv0 ↦ ?_
      have hsol : IsGlobalForwardODESol v Ω ((fun _ : ℝ ↦ γNeg (θNeg s)) 0)
          (fun _ : ℝ ↦ γNeg (θNeg s)) :=
        ⟨rfl, fun _ _ ↦
            (maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩ (θNeg s)).2,
          fun t _ ↦ by
            have h1 : v (γNeg (θNeg s)) = 0 := hv0
            rw [h1]; exact hasDerivWithinAt_const t (Ici (0 : ℝ)) (γNeg (θNeg s))⟩
      obtain ⟨_, heq_const⟩ :=
        maximalCurve_open_eqOn_Ici_sm (x := fun _ : ℝ ↦ γNeg (θNeg s)) hΩ hv hsol
      have hM_eq : (⟨γNeg (θNeg s), hsol.mem_domain le_rfl⟩ : M_open) =
          maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩ (θNeg s) := rfl
      have hlim_c : Tendsto (fun t : ℝ ↦ γNeg (θNeg s + t)) atTop (𝓝 (γNeg (θNeg s))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hadd := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨qNeg, hqNegΩ⟩)
          (t := θNeg s) (s := t) (contMDiff_openSubmanifold_field_sm hΩ hv) (hθNeg_maps hs_mem)
          (ordConnected_maximalIntegralCurveInterval.out (hθNeg_maps hs_mem)
            (hIciNeg (le_max_left 0 (θNeg s + t))) ⟨by linarith, le_max_right 0 (θNeg s + t)⟩)
        rw [← hM_eq] at hadd; exact ((congrArg Subtype.val hadd).trans (heq_const ht)).symm
      exact hγNeg_nep (θNeg s) (hθNeg_maps hs_mem)
        (tendsto_nhds_unique hlim_c
          (hγNeg_lim.comp (tendsto_atTop_add_const_left atTop (θNeg s) tendsto_id)))
    · rcases lt_or_ge s (1 - η'Pos / 2) with hs2 | hs2
      · have hnhds : Ioo (-1) 1 ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
        have heq : γ =ᶠ[𝓝 s] (fun x ↦ ψ₀ (uPos * x)) :=
          Filter.eventually_of_mem hnhds fun x hx ↦ hγ_mid_eq hx
        rw [heq.deriv_eq]
        have hu_mem : uPos * s ∈ Ioo (-ρ₁) ρ₁ :=
          ⟨by dsimp [uPos]; nlinarith [hs1, hρ₁_pos], by dsimp [uPos]; nlinarith [hs2, hρ₁_pos]⟩
        have hψ_at := ((hψ₀_cd.contDiffAt (Ioo_mem_nhds hu_mem.1 hu_mem.2)).differentiableAt
          one_ne_zero).hasDerivAt
        rw [show deriv (fun x ↦ ψ₀ (uPos * x)) s = deriv (ψ₀ ∘ fun x ↦ uPos * x) s from rfl,
          (hψ_at.scomp s (by simpa using (hasDerivAt_id s).const_mul uPos)).deriv]
        exact smul_ne_zero huPos_pos.ne' (hψ₀_deriv (uPos * s) hu_mem)
      · have hnhds : Ioi (1 - η'Pos) ∈ 𝓝 s := Ioi_mem_nhds (by linarith)
        have hs_mem : s ∈ Ioi (1 - η'Pos) := by simp only [mem_Ioi]; linarith
        have heq : γ =ᶠ[𝓝 s] (γPos ∘ θPos) :=
          Filter.eventually_of_mem hnhds fun x hx ↦ hγ_right_eq hx
        rw [heq.deriv_eq]
        have hθ_at := ((hθPos_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
        rw [((hγPos_deriv (θPos s) (hθPos_maps hs_mem)).scomp s hθ_at).deriv]
        refine smul_ne_zero (hθPos_neg s hs_mem).ne fun hv0 ↦ ?_
        have hsol : IsGlobalForwardODESol v Ω ((fun _ : ℝ ↦ γPos (θPos s)) 0)
            (fun _ : ℝ ↦ γPos (θPos s)) :=
          ⟨rfl, fun _ _ ↦
              (maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩ (θPos s)).2,
            fun t _ ↦ by
              have h1 : v (γPos (θPos s)) = 0 := hv0
              rw [h1]; exact hasDerivWithinAt_const t (Ici (0 : ℝ)) (γPos (θPos s))⟩
        obtain ⟨_, heq_const⟩ :=
          maximalCurve_open_eqOn_Ici_sm (x := fun _ : ℝ ↦ γPos (θPos s)) hΩ hv hsol
        have hM_eq : (⟨γPos (θPos s), hsol.mem_domain le_rfl⟩ : M_open) =
            maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩ (θPos s) := rfl
        have hlim_c : Tendsto (fun t : ℝ ↦ γPos (θPos s + t)) atTop (𝓝 (γPos (θPos s))) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hadd := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨qPos, hqPosΩ⟩)
            (t := θPos s) (s := t) (contMDiff_openSubmanifold_field_sm hΩ hv) (hθPos_maps hs_mem)
            (ordConnected_maximalIntegralCurveInterval.out (hθPos_maps hs_mem)
              (hIciPos (le_max_left 0 (θPos s + t))) ⟨by linarith, le_max_right 0 (θPos s + t)⟩)
          rw [← hM_eq] at hadd; exact ((congrArg Subtype.val hadd).trans (heq_const ht)).symm
        exact hγPos_nep (θPos s) (hθPos_maps hs_mem)
          (tendsto_nhds_unique hlim_c
            (hγPos_lim.comp (tendsto_atTop_add_const_left atTop (θPos s) tendsto_id)))
  have hγ0 : γ 0 = p := by dsimp [γ]; simp [hψ₀0]
  have hivt := @exists_time_eq_psi0_of_clm_ivt v p P r ρ g e₁ ℓ
    hℓe₁ he₁_norm hPe₁ hrange_P' hPg hset
  have hvM : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun z : M_open ↦ (⟨z, vM z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M_open)) :=
    contMDiff_openSubmanifold_field_sm hΩ hv
  have hγPos0 : γPos 0 = qPos := congrArg Subtype.val maximalIntegralCurve_zero
  have hγNeg0 : γNeg 0 = qNeg := congrArg Subtype.val maximalIntegralCurve_zero
  have hqNeg_eq : qNeg = ψ₀ (-uPos) := by dsimp [qNeg, uPos]; congr 1; ring
  have hbranches_disj : ∀ t₁ ∈ JNeg, ∀ t₂ ∈ JPos, γNeg t₁ ≠ γPos t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    let S : ℝ := max (max 0 (-t₁)) (-t₂)
    have ht₁S : 0 ≤ t₁ + S := by
      linarith [le_max_right (0 : ℝ) (-t₁), le_max_left (max (0 : ℝ) (-t₁)) (-t₂)]
    have ht₂S : 0 ≤ t₂ + S := by linarith [le_max_right (max (0 : ℝ) (-t₁)) (-t₂)]
    have hshift : ∀ s ≥ 0, γNeg (t₁ + S + s) = γPos (t₂ + S + s) := fun s hs ↦ by
      have hM : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩ t₁ =
          maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩ t₂ :=
        Subtype.ext heq
      have hS_nn : 0 ≤ S := (le_max_left (0 : ℝ) (-t₁)).trans (le_max_left _ _)
      have ha1 := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨qNeg, hqNegΩ⟩)
        (t := t₁) (s := S + s) hvM ht₁ (hIciNeg (by simp only [mem_Ici]; linarith [hS_nn, hs]))
      have ha2 := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨qPos, hqPosΩ⟩)
        (t := t₂) (s := S + s) hvM ht₂ (hIciPos (by simp only [mem_Ici]; linarith [hS_nn, hs]))
      rw [hM, ← add_assoc] at ha1; rw [← add_assoc] at ha2
      exact congrArg Subtype.val (ha1.trans ha2.symm)
    have hP_lim : Tendsto (fun s : ℝ ↦ ‖P (γPos (t₂ + S + s) - p)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ γPos (t₂ + S + s)) atTop (𝓝 p) :=
        hγPos_lim.comp (tendsto_atTop_add_const_left atTop (t₂ + S) tendsto_id)
      have h0 : Tendsto (fun s : ℝ ↦ P (γPos (t₂ + S + s) - p)) atTop (𝓝 (P (p - p))) :=
        P.continuous.continuousAt.tendsto.comp (h1.sub (tendsto_const_nhds (x := p)))
      simpa using h0.norm
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hP_lim uPos huPos_pos
    let T : ℝ := max T₀ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hPT_lt : ‖P (γPos (t₂ + S + T) - p)‖ < uPos := by
      have hd := hT₀ T (le_max_left _ _); rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    have hT_sub : γPos (t₂ + S + T) - p ∈
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ v (p + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} :=
      ⟨hγPos_fwd (t₂ + S + T) (by linarith [ht₂S, hT_pos]),
       hPT_lt.le.trans (by dsimp [uPos]; linarith)⟩
    rw [hset] at hT_sub
    obtain ⟨zStar, hzStar_mem, hzStar_eq⟩ := hT_sub
    obtain ⟨uStar, rfl⟩ := hrange_P ▸ hzStar_mem.1
    have hγT_eq : γPos (t₂ + S + T) = ψ₀ uStar := by
      dsimp [ψ₀]; calc γPos (t₂ + S + T) = p + (γPos (t₂ + S + T) - p) := by abel
        _ = p + uStar • e₁ + g (uStar • e₁) := by rw [← hzStar_eq]; abel_nf
    rcases lt_trichotomy uStar 0 with hu_neg | rfl | hu_pos
    · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt (u_target := 0)
        (by linarith [ht₂S, hT_pos] : 0 ≤ t₂ + S + T)
        (hγPos_cd.continuousOn.mono (Icc_subset_Ici_self.trans hIciPos))
        (fun t ht ↦ hγPos_fwd t ht.1) (by simpa using hρ.le)
        (Or.inr ⟨by
            change ℓ (P (γPos (t₂ + S + T) - p)) ≤ 0
            rw [hγT_eq, hℓ_ψ₀]; exact hu_neg.le,
          by
            change 0 ≤ ℓ (P (γPos 0 - p))
            rw [hγPos0, hℓ_ψ₀]; exact huPos_pos.le⟩)
      exact hγPos_nep t₀ (hIciPos ht₀_mem.1) (ht₀_eq.trans (by simp [hg_zero]))
    · exact hγPos_nep (t₂ + S + T)
        (hIciPos (by simp only [mem_Ici]; linarith [ht₂S, hT_pos])) (hγT_eq.trans hψ₀0)
    · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt (u_target := 0)
        (by linarith [ht₁S, hT_pos] : 0 ≤ t₁ + S + T)
        (hγNeg_cd.continuousOn.mono (Icc_subset_Ici_self.trans hIciNeg))
        (fun t ht ↦ hγNeg_fwd t ht.1) (by simpa using hρ.le)
        (Or.inl ⟨by
            change ℓ (P (γNeg 0 - p)) ≤ 0
            rw [hγNeg0, hqNeg_eq, hℓ_ψ₀]; exact neg_nonpos.mpr huPos_pos.le,
          by
            change 0 ≤ ℓ (P (γNeg (t₁ + S + T) - p))
            rw [(hshift T hT_pos.le).trans hγT_eq, hℓ_ψ₀]; exact hu_pos.le⟩)
      exact hγNeg_nep t₀ (hIciNeg ht₀_mem.1) (ht₀_eq.trans (by simp [hg_zero]))
  have hmid_right_disj :
      ∀ s₁ ∈ Ioo (-1 : ℝ) 1, ∀ s₂ ∈ Ici (1 : ℝ), ψ₀ (uPos * s₁) ≠ γPos (θPos s₂) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hθ₂_mem : θPos s₂ ∈ JPos ∩ Iic 0 := by rw [← hθPos_img]; exact ⟨s₂, hs₂, rfl⟩
    let t₂ : ℝ := θPos s₂
    let u : ℝ := uPos * s₁
    rcases le_or_gt u 0 with hu_le | hu_gt
    · obtain ⟨x_u, hxu_sol, hxu_ball, _⟩ :=
        hex_sol_local u (by
          have habs : |u| < uPos := by
            rw [abs_mul, abs_of_pos huPos_pos]; nlinarith [abs_lt.mpr hs₁]
          dsimp [uPos] at habs; linarith)
      have hxu_sol' : IsGlobalForwardODESol v Ω (x_u 0) x_u := hxu_sol.apply_zero ▸ hxu_sol
      obtain ⟨hIciu, hEqu⟩ := maximalCurve_open_eqOn_Ici_sm hΩ hv hxu_sol'
      have hψuΩ : ψ₀ u ∈ Ω := by rw [← hxu_sol.apply_zero]; exact hxu_sol'.mem_domain le_rfl
      have hψuM_eq : (⟨x_u 0, hxu_sol'.mem_domain le_rfl⟩ : M_open) = ⟨ψ₀ u, hψuΩ⟩ :=
        Subtype.ext hxu_sol.apply_zero
      rw [hψuM_eq] at hIciu hEqu
      have hnt₂_nn : 0 ≤ -t₂ := neg_nonneg.mpr hθ₂_mem.2
      have hγt₂_M : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qPos, hqPosΩ⟩ t₂ =
          ⟨ψ₀ u, hψuΩ⟩ := Subtype.ext heq.symm
      have hadd := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨qPos, hqPosΩ⟩)
        (t := t₂) (s := -t₂) hvM hθ₂_mem.1 (by simpa only [add_neg_cancel] using hIciPos le_rfl)
      rw [add_neg_cancel, maximalIntegralCurve_zero, hγt₂_M] at hadd
      have hxu_nt₂ : x_u (-t₂) = qPos := by
        rw [← hEqu hnt₂_nn]; exact congrArg Subtype.val hadd.symm
      obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hivt (u_target := 0) hnt₂_nn
        (hxu_sol.continuousOn.mono Icc_subset_Ici_self)
        (fun t ht ↦ ⟨fun r' ↦ x_u (t + r') - p, fun r' hr' ↦ by
          have hd := ((hxu_sol.hasDerivWithinAt (add_nonneg ht.1 hr')).scomp
            r' ((hasDerivWithinAt_id r' (Ici 0)).const_add t) fun _ hy ↦ add_nonneg ht.1 hy)
          simpa only [Function.comp_def, id_eq, mul_one, one_smul, add_sub_cancel] using
            hd.sub_const p,
          by simp, fun r' hr' ↦ hxu_ball (add_nonneg ht.1 hr')⟩)
        (by simpa using hρ.le) (Or.inl ⟨by rw [hxu_sol.apply_zero, hℓ_ψ₀]; exact hu_le,
          by rw [hxu_nt₂, hℓ_ψ₀]; exact huPos_pos.le⟩)
      have hxus₀_p : x_u s₀ = p := hs₀_eq.trans (by simp [hg_zero])
      have hadd' := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨ψ₀ u, hψuΩ⟩)
        (t := s₀) (s := -t₂ - s₀) hvM (hIciu hs₀_mem.1)
        (by simpa only [add_sub_cancel] using hIciu hnt₂_nn)
      have hnt₂_M : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨ψ₀ u, hψuΩ⟩ (-t₂) =
          ⟨qPos, hqPosΩ⟩ := Subtype.ext ((hEqu hnt₂_nn).trans hxu_nt₂)
      have hs₀_M : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨ψ₀ u, hψuΩ⟩ s₀ =
          ⟨p, hpΩ⟩ := Subtype.ext ((hEqu hs₀_mem.1).trans hxus₀_p)
      rw [add_sub_cancel, hnt₂_M, hs₀_M] at hadd'
      have hp_sol : IsGlobalForwardODESol v Ω ((fun _ : ℝ ↦ p) 0) (fun _ : ℝ ↦ p) :=
        ⟨rfl, fun _ _ ↦ hpΩ, fun t _ ↦ by
          simpa [hp0] using hasDerivWithinAt_const t (Ici (0 : ℝ)) p⟩
      obtain ⟨_, hp_eq⟩ := maximalCurve_open_eqOn_Ici_sm (x := fun _ : ℝ ↦ p) hΩ hv hp_sol
      have hqp_eq : qPos = p :=
        (congrArg Subtype.val hadd').trans (hp_eq (sub_nonneg.mpr hs₀_mem.2))
      have h0 : P (qPos - p) = 0 := by rw [hqp_eq, sub_self, map_zero]
      rw [hPψ₀ uPos] at h0; exact huPos_pos.ne' ((smul_eq_zero.mp h0).resolve_right he₁_ne)
    · obtain ⟨t₁, ht₁_pos, ht₁_eq⟩ :=
        hhitPos u ⟨hu_gt, by dsimp [u, uPos]; nlinarith [hs₁.2, hρ₁_pos]⟩
      have ht₁_gt : 0 < t₁ := ht₁_pos
      have ht₂_le : t₂ ≤ 0 := hθ₂_mem.2
      have ht_eq := hγPos_inj (hIciPos ht₁_gt.le) hθ₂_mem.1 (ht₁_eq.trans heq)
      linarith
  have hmid_left_disj :
      ∀ s₁ ∈ Ioo (-1 : ℝ) 1, ∀ s₂ ∈ Iic (-1 : ℝ), ψ₀ (uPos * s₁) ≠ γNeg (θNeg s₂) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hθ₂_mem : θNeg s₂ ∈ JNeg ∩ Iic 0 := by rw [← hθNeg_img]; exact ⟨s₂, hs₂, rfl⟩
    let t₂ : ℝ := θNeg s₂
    let u : ℝ := uPos * s₁
    rcases le_or_gt 0 u with hu_ge | hu_lt
    · obtain ⟨x_u, hxu_sol, hxu_ball, _⟩ :=
        hex_sol_local u (by
          have habs : |u| < uPos := by
            rw [abs_mul, abs_of_pos huPos_pos]; nlinarith [abs_lt.mpr hs₁]
          dsimp [uPos] at habs; linarith)
      have hxu_sol' : IsGlobalForwardODESol v Ω (x_u 0) x_u := hxu_sol.apply_zero ▸ hxu_sol
      obtain ⟨hIciu, hEqu⟩ := maximalCurve_open_eqOn_Ici_sm hΩ hv hxu_sol'
      have hψuΩ : ψ₀ u ∈ Ω := by rw [← hxu_sol.apply_zero]; exact hxu_sol'.mem_domain le_rfl
      have hψuM_eq : (⟨x_u 0, hxu_sol'.mem_domain le_rfl⟩ : M_open) = ⟨ψ₀ u, hψuΩ⟩ :=
        Subtype.ext hxu_sol.apply_zero
      rw [hψuM_eq] at hIciu hEqu
      have hnt₂_nn : 0 ≤ -t₂ := neg_nonneg.mpr hθ₂_mem.2
      have hγt₂_M : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨qNeg, hqNegΩ⟩ t₂ =
          ⟨ψ₀ u, hψuΩ⟩ := Subtype.ext heq.symm
      have hadd := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨qNeg, hqNegΩ⟩)
        (t := t₂) (s := -t₂) hvM hθ₂_mem.1 (by simpa only [add_neg_cancel] using hIciNeg le_rfl)
      rw [add_neg_cancel, maximalIntegralCurve_zero, hγt₂_M] at hadd
      have hxu_nt₂ : x_u (-t₂) = qNeg := by
        rw [← hEqu hnt₂_nn]; exact congrArg Subtype.val hadd.symm
      obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hivt (u_target := 0) hnt₂_nn
        (hxu_sol.continuousOn.mono Icc_subset_Ici_self)
        (fun t ht ↦ ⟨fun r' ↦ x_u (t + r') - p, fun r' hr' ↦ by
          have hd := ((hxu_sol.hasDerivWithinAt (add_nonneg ht.1 hr')).scomp
            r' ((hasDerivWithinAt_id r' (Ici 0)).const_add t) fun _ hy ↦ add_nonneg ht.1 hy)
          simpa only [Function.comp_def, id_eq, mul_one, one_smul, add_sub_cancel] using
            hd.sub_const p,
          by simp, fun r' hr' ↦ hxu_ball (add_nonneg ht.1 hr')⟩)
        (by simpa using hρ.le)
        (Or.inr ⟨by rw [hxu_nt₂, hqNeg_eq, hℓ_ψ₀]; exact neg_nonpos.mpr huPos_pos.le,
          by rw [hxu_sol.apply_zero, hℓ_ψ₀]; exact hu_ge⟩)
      have hxus₀_p : x_u s₀ = p := hs₀_eq.trans (by simp [hg_zero])
      have hadd' := TauCeti.maximalIntegralCurve_add (v := vM) (x := ⟨ψ₀ u, hψuΩ⟩)
        (t := s₀) (s := -t₂ - s₀) hvM (hIciu hs₀_mem.1)
        (by simpa only [add_sub_cancel] using hIciu hnt₂_nn)
      have hnt₂_M : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨ψ₀ u, hψuΩ⟩ (-t₂) =
          ⟨qNeg, hqNegΩ⟩ := Subtype.ext ((hEqu hnt₂_nn).trans hxu_nt₂)
      have hs₀_M : maximalIntegralCurve (M := M_open) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨ψ₀ u, hψuΩ⟩ s₀ =
          ⟨p, hpΩ⟩ := Subtype.ext ((hEqu hs₀_mem.1).trans hxus₀_p)
      rw [add_sub_cancel, hnt₂_M, hs₀_M] at hadd'
      have hp_sol : IsGlobalForwardODESol v Ω ((fun _ : ℝ ↦ p) 0) (fun _ : ℝ ↦ p) :=
        ⟨rfl, fun _ _ ↦ hpΩ, fun t _ ↦ by
          simpa [hp0] using hasDerivWithinAt_const t (Ici (0 : ℝ)) p⟩
      obtain ⟨_, hp_eq⟩ := maximalCurve_open_eqOn_Ici_sm (x := fun _ : ℝ ↦ p) hΩ hv hp_sol
      have hqp_eq : qNeg = p :=
        (congrArg Subtype.val hadd').trans (hp_eq (sub_nonneg.mpr hs₀_mem.2))
      have h0 : P (qNeg - p) = 0 := by rw [hqp_eq, sub_self, map_zero]
      rw [hqNeg_eq, hPψ₀ (-uPos)] at h0
      exact (neg_ne_zero.mpr huPos_pos.ne') ((smul_eq_zero.mp h0).resolve_right he₁_ne)
    · obtain ⟨t₁, ht₁_pos, ht₁_eq⟩ :=
        hhitNeg u ⟨by dsimp [u, uPos]; nlinarith [hs₁.1, hρ₁_pos], hu_lt⟩
      have ht₁_gt : 0 < t₁ := ht₁_pos
      have ht₂_le : t₂ ≤ 0 := hθ₂_mem.2
      have ht_eq := hγNeg_inj (hIciNeg ht₁_gt.le) hθ₂_mem.1 (ht₁_eq.trans heq)
      linarith
  refine ⟨γ, contDiff_isImmersion_of_deriv_ne_zero hγ_cd hγ_deriv_ne, hγ_deriv_ne, ?_, hγ0, ?_⟩
  · -- Global injectivity of `γ`
    intro s₁ s₂ heq
    have hγ_left : ∀ s ≤ -1, γ s = γNeg (θNeg s) := fun s hs ↦ by dsimp [γ]; rw [ite_eq_left hs]
    have hγ_mid : ∀ s ∈ Ioo (-1 : ℝ) 1, γ s = ψ₀ (uPos * s) := fun s hs ↦ hγ_mid_eq hs
    have hγ_right : ∀ s ≥ 1, γ s = γPos (θPos s) := fun s hs ↦ by
      dsimp [γ]; rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hs)]
    rcases le_or_gt s₁ (-1) with hs1_le | hs1_gt
    · rcases le_or_gt s₂ (-1) with hs2_le | hs2_gt
      · rw [hγ_left s₁ hs1_le, hγ_left s₂ hs2_le] at heq
        exact hθNeg_mono.injOn hs1_le hs2_le
          (hγNeg_inj (hθNeg_maps (by simp; linarith)) (hθNeg_maps (by simp; linarith)) heq)
      · rcases lt_or_ge s₂ 1 with hs2_lt | hs2_ge
        · rw [hγ_left s₁ hs1_le, hγ_mid s₂ ⟨hs2_gt, hs2_lt⟩] at heq
          exact absurd heq.symm (hmid_left_disj s₂ ⟨hs2_gt, hs2_lt⟩ s₁ hs1_le)
        · rw [hγ_left s₁ hs1_le, hγ_right s₂ hs2_ge] at heq
          exact absurd heq (hbranches_disj (θNeg s₁) (hθNeg_maps (by simp; linarith))
            (θPos s₂) (hθPos_maps (by simp; linarith)))
    · rcases lt_or_ge s₁ 1 with hs1_lt | hs1_ge
      · rcases le_or_gt s₂ (-1) with hs2_le | hs2_gt
        · rw [hγ_mid s₁ ⟨hs1_gt, hs1_lt⟩, hγ_left s₂ hs2_le] at heq
          exact absurd heq (hmid_left_disj s₁ ⟨hs1_gt, hs1_lt⟩ s₂ hs2_le)
        · rcases lt_or_ge s₂ 1 with hs2_lt | hs2_ge
          · rw [hγ_mid s₁ ⟨hs1_gt, hs1_lt⟩, hγ_mid s₂ ⟨hs2_gt, hs2_lt⟩] at heq
            exact mul_left_cancel₀ huPos_pos.ne' (hψ₀_inj heq)
          · rw [hγ_mid s₁ ⟨hs1_gt, hs1_lt⟩, hγ_right s₂ hs2_ge] at heq
            exact absurd heq (hmid_right_disj s₁ ⟨hs1_gt, hs1_lt⟩ s₂ hs2_ge)
      · rcases le_or_gt s₂ (-1) with hs2_le | hs2_gt
        · rw [hγ_right s₁ hs1_ge, hγ_left s₂ hs2_le] at heq
          exact absurd heq.symm (hbranches_disj (θNeg s₂) (hθNeg_maps (by simp; linarith))
            (θPos s₁) (hθPos_maps (by simp; linarith)))
        · rcases lt_or_ge s₂ 1 with hs2_lt | hs2_ge
          · rw [hγ_right s₁ hs1_ge, hγ_mid s₂ ⟨hs2_gt, hs2_lt⟩] at heq
            exact absurd heq.symm (hmid_right_disj s₂ ⟨hs2_gt, hs2_lt⟩ s₁ hs1_ge)
          · rw [hγ_right s₁ hs1_ge, hγ_right s₂ hs2_ge] at heq
            exact hθPos_anti.injOn hs1_ge hs2_ge
              (hγPos_inj (hθPos_maps (by simp; linarith)) (hθPos_maps (by simp; linarith)) heq)
  · -- `Set.range γ = stableBasinOn v Ω p`
    ext y₀
    refine ⟨?_, ?_⟩
    · rintro ⟨s, rfl⟩
      dsimp [γ]; split_ifs with hle hlt
      · exact hγNeg_basin (θNeg s) (hθNeg_maps (by simp; linarith))
      · have huPos_le : uPos ≤ ρ := by dsimp [uPos]; linarith [hρ₁_pos, hρ₁_le]
        obtain ⟨x, hx_sol, _, hx_lim⟩ := hex_sol_local (uPos * s) (by
          have habs : |uPos * s| < uPos := by
            rw [abs_mul, abs_of_pos huPos_pos]; nlinarith [abs_lt.mpr ⟨not_le.mp hle, hlt⟩]
          exact habs.le.trans huPos_le)
        exact ⟨by rw [← hx_sol.apply_zero]; exact hx_sol.mem_domain le_rfl, x, hx_sol, hx_lim⟩
      · exact hγPos_basin (θPos s) (hθPos_maps (by simp; linarith))
    · rintro ⟨hy₀Ω, x, hx_sol, hx_lim⟩
      have huPos_le : uPos ≤ ρ := by dsimp [uPos]; linarith [hρ₁_pos, hρ₁_le]
      exact stableBasinOn_subset_range_glued hΩ hv hpΩ hp0 hr hρ huPos_pos
        huPos_le he₁_norm hrange_P hg_zero hset hℓe₁ rfl
        hPψ₀ hℓ_ψ₀ hψ₀0 rfl hqNeg_eq hqPosΩ hqNegΩ rfl hγ_mid_eq hγ0
        hhitPos hhitNeg hIciPos hγPos_lim hγPos_cd hγPos_nep hγPos_inj hγPos_fwd
        hIciNeg hγNeg_lim hγNeg_cd hγNeg_nep hγNeg_inj hγNeg_fwd
        hθPos_img hθNeg_img hivt hvM hγPos0 hγNeg0 hbranches_disj hy₀Ω hx_sol hx_lim

/-- **Linear planar saddle and planar sink basin witnesses**
(`prop:ode-planar-saddle-manifold-witnesses`):
1. For `v(x, y) = (x, -y)` on `ℝ × ℝ`, `γ(s) = (0, s)` is a globally injective `C¹` immersion
   with `γ(0) = (0, 0)`, `deriv γ s ≠ 0` everywhere, and
   `Set.range γ = stableBasinOn v univ (0, 0) = {q | q.1 = 0}`.
2. For `w(x, y) = (-x, -y)` on `ℝ × ℝ`,
   `Metric.ball (0 : ℝ × ℝ) 1 ⊆ stableBasinOn w univ (0, 0)`. -/
theorem exists_planarSaddleManifold_witnesses :
    (let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
     ∃ γ : ℝ → ℝ × ℝ,
       Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ ∧
       (∀ s : ℝ, deriv γ s ≠ 0) ∧
       Function.Injective γ ∧
       γ 0 = (0, 0) ∧
       Set.range γ = stableBasinOn v univ (0, 0) ∧
       stableBasinOn v univ (0, 0) = {q : ℝ × ℝ | q.1 = 0}) ∧
    (let w : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, -p.2)
     Metric.ball (0 : ℝ × ℝ) 1 ⊆ stableBasinOn w univ (0, 0)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    let γ : ℝ → ℝ × ℝ := fun s ↦ (0, s)
    have hγ_cd : ContDiff ℝ 1 γ := contDiff_const.prodMk contDiff_id
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (0, 1) s := fun s ↦
      (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)
    have hγ_deriv_ne : ∀ s : ℝ, deriv γ s ≠ 0 := fun s ↦ by
      rw [(hγ_deriv s).deriv]; simp
    have hbasin_eq : stableBasinOn v univ (0, 0) = {q : ℝ × ℝ | q.1 = 0} := by
      ext q
      simp only [mem_stableBasinOn_iff, mem_univ, true_and, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx_sol, hx_lim⟩
        let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * (x t).1
        have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) t := fun t ht ↦ by
          have hx1 : HasDerivWithinAt (fun s ↦ (x s).1) (x t).1 (Ici 0) t :=
            (hx_sol.hasDerivWithinAt ht).fst
          have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) (Ici 0) t := by
            have h : HasDerivWithinAt (Real.exp ∘ Neg.neg) (Real.exp (-t) * -1) (Ici 0) t :=
              ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt
            simpa [Function.comp_def] using h
          convert hexp.mul hx1 using 1; ring
        have hg_const : EqOn g (fun _ ↦ q.1) (Ici 0) := fun t ht ↦ by
          have h := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
            (fun r hr ↦ (hg_deriv r hr).differentiableWithinAt)
            (fun r hr ↦ by
              simpa using (hg_deriv r hr).hasFDerivWithinAt.fderivWithin
                (uniqueDiffOn_Ici (0 : ℝ) r hr))
            ht (le_rfl : (0 : ℝ) ∈ Ici 0)
          simpa [g, hx_sol.apply_zero] using h
        by_contra hq1
        have hlim1 : Tendsto (fun t ↦ (x t).1) atTop (𝓝 0) :=
          continuous_fst.continuousAt.tendsto.comp hx_lim
        have hbound : ∀ t ≥ 0, |(x t).1| ≥ |q.1| := fun t ht ↦ by
          have heq := hg_const ht; dsimp [g] at heq
          have hx_eq : (x t).1 = Real.exp t * q.1 := by
            calc (x t).1 = Real.exp t * (Real.exp (-t) * (x t).1) := by
                  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
              _ = Real.exp t * q.1 := by rw [heq]
          rw [hx_eq, abs_mul, abs_of_pos (Real.exp_pos t)]
          exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp ht)
        obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim1 (|q.1| / 2) (half_pos (abs_pos.mpr hq1))
        have hT0 := hT (max T 0) (le_max_left _ _); rw [Real.dist_eq, sub_zero] at hT0
        linarith [hbound (max T 0) (le_max_right _ _), abs_pos.mpr hq1]
      · intro hq1
        refine ⟨fun t ↦ (0, Real.exp (-t) * q.2), ⟨by ext <;> simp [hq1], fun _ _ ↦ trivial,
          fun t _ ↦ ?_⟩, ?_⟩
        · have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * q.2) (-Real.exp (-t) * q.2) t := by
            have h := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const q.2)
            simpa [Function.comp_def] using h
          have hd : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), Real.exp (-s) * q.2))
              (0, -Real.exp (-t) * q.2) t := by
            convert hd2.smul_const ((0 : ℝ), (1 : ℝ)) using 1 <;> ext <;> simp
          convert hd.hasDerivWithinAt using 1; ext <;> simp [v]
        · have hlim2 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * q.2) atTop (𝓝 0) := by
            simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const q.2
          rw [nhds_prod_eq]
          exact Filter.Tendsto.prodMk (tendsto_const_nhds (x := (0 : ℝ))) hlim2
    refine ⟨γ, contDiff_isImmersion_of_deriv_ne_zero hγ_cd hγ_deriv_ne, hγ_deriv_ne,
      fun s₁ s₂ h ↦ congrArg Prod.snd h, rfl, ?_, hbasin_eq⟩
    rw [hbasin_eq]; ext q; simp only [mem_range, mem_ofPred_eq, γ]
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ rfl, fun hq1 ↦ ⟨q.2, Prod.ext hq1.symm rfl⟩⟩
  · dsimp only; intro q _
    simp only [mem_stableBasinOn_iff, mem_univ, true_and]
    refine ⟨fun t ↦ (Real.exp (-t) * q.1, Real.exp (-t) * q.2),
      ⟨by ext <;> simp, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩, ?_⟩
    · have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * q.1) (-Real.exp (-t) * q.1) t := by
        have h := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const q.1)
        simpa [Function.comp_def] using h
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * q.2) (-Real.exp (-t) * q.2) t := by
        have h := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const q.2)
        simpa [Function.comp_def] using h
      have hd : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) * q.1, Real.exp (-s) * q.2))
          (-Real.exp (-t) * q.1, -Real.exp (-t) * q.2) t := by
        convert (hd1.smul_const ((1 : ℝ), (0 : ℝ))).add (hd2.smul_const ((0 : ℝ), (1 : ℝ))) using 1
        all_goals ext <;> simp
      convert hd.hasDerivWithinAt using 1; ext <;> simp
    · have hlim1 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * q.1) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const q.1
      have hlim2 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * q.2) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const q.2
      rw [nhds_prod_eq]
      exact Filter.Tendsto.prodMk hlim1 hlim2

end MainTheorems

end ODE

