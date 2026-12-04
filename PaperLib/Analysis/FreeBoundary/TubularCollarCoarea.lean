/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Distribution.TubularCoarea
public import PaperLib.Analysis.FreeBoundary.BoundaryHolder
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Eikonal Tubular Collar Geometry and Coarea Integral Bounds on Smooth Domains

This module develops eikonal tubular-collar geometry and singular-profile coarea integral bounds
for smooth connected bounded Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`), proved entirely under standard
Lean axioms:

1. **Eikonal identity for the tubular signed distance (`FreeBoundary.gradient_tubularSignedDist`,
   `FreeBoundary.norm_gradient_tubularSignedDist`)**: inside the smooth tubular collar around
   `frontier Ω`, the gradient of the signed distance function `TauCeti.PDE.tubularSignedDist`
   equals the outward unit normal evaluated at the nearest-point boundary projection, and hence
   has unit Euclidean norm everywhere on the collar.
2. **Eikonal collar structure (`FreeBoundary.isEikonalCollar_tubularSignedDist`)**: for any
   `0 < δ < tubularCollarRadius`, the sub-collar `{x ∈ tubularCollar | |s x| < δ}` equipped with
   the tubular signed distance `s` satisfies `TauCeti.Distribution.IsEikonalCollar`, enabling
   direct signed coarea disintegration over level hypersurfaces.
3. **Uniform fiber Hausdorff measure bound (`FreeBoundary.exists_fiber_hausdorffMeasure_bound`)**:
   using the global Lipschitz regularity of the outward unit normal on `frontier Ω` together with
   finiteness of the boundary surface measure, every level hypersurface `{s = t}` (`|t| < δ`) has
   uniformly bounded `(n - 1)`-dimensional normalized Euclidean Hausdorff measure `μHE[n - 1]`.
4. **Global smooth tubular collar distance and singular-power coarea estimate
   (`FreeBoundary.exists_global_smooth_tubular_collar`)**: clamping `-s` smoothly outside a
   sub-collar produces a global `C^∞` function `d : ℝⁿ → ℝ` that is strictly positive on `Ω`,
   vanishes on `frontier Ω` with outward normal derivative `-1`, has bounded gradient and
   Laplacian on `closure Ω`, and satisfies the coarea-dominated singular-power estimate
   `∫_{Ω ∩ {d < w - ε}} (d + ε)^(-α) ≤ J_bar * ∫_0^{w - ε} (s + ε)^(-α) ds`.
5. **Non-vacuity and sharpness witnesses**: concrete application to the planar unit disk
   (`FreeBoundary.exists_global_smooth_tubular_collar_ball_witness`) and refutation on the empty
   domain (`FreeBoundary.not_isSmoothConnectedDomain_empty_collar_witness`).

## Main declarations

* `FreeBoundary.gradient_tubularSignedDist`, `FreeBoundary.norm_gradient_tubularSignedDist`
* `FreeBoundary.isEikonalCollar_tubularSignedDist`
* `FreeBoundary.exists_fiber_hausdorffMeasure_bound`
* `FreeBoundary.exists_global_smooth_tubular_collar`
* `FreeBoundary.exists_global_smooth_tubular_collar_ball_witness`,
  `FreeBoundary.not_isSmoothConnectedDomain_empty_collar_witness`
-/

public section

noncomputable section

namespace FreeBoundary

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Eikonal gradient identity for the tubular signed distance -/

/-- Inside the tubular collar of a smooth connected bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), the
gradient of the tubular signed distance equals the outward unit normal at the boundary projection.
-/
theorem gradient_tubularSignedDist {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ TauCeti.PDE.tubularCollar hn hΩ) :
    gradient (TauCeti.PDE.tubularSignedDist hn hΩ) x =
      TauCeti.PDE.c1OutwardNormal (by omega) Ω (TauCeti.PDE.tubularProj hn hΩ x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let r : ℝ := TauCeti.PDE.tubularCollarRadius hn hΩ
  let U : Set E := TauCeti.PDE.tubularCollar hn hΩ
  let P : E → E := TauCeti.PDE.tubularProj hn hΩ
  let s : E → ℝ := TauCeti.PDE.tubularSignedDist hn hΩ
  let ν : E → E := TauCeti.PDE.c1OutwardNormal (by omega) Ω
  have hC1 : TauCeti.PDE.IsC1Domain (by omega) Ω := hΩ.isC1Domain hn
  have hU_open : IsOpen U := TauCeti.PDE.isOpen_tubularCollar hn hΩ
  have hs_diff : DifferentiableAt ℝ s x :=
    ((TauCeti.PDE.contDiffOn_tubularSignedDist hn hΩ).contDiffAt
      (hU_open.mem_nhds hx)).differentiableAt (by simp)
  have hP_diff : DifferentiableAt ℝ P x :=
    ((TauCeti.PDE.contDiffOn_tubularProj hn hΩ).contDiffAt
      (hU_open.mem_nhds hx)).differentiableAt (by simp)
  set z₀ : E := P x
  set t₀ : ℝ := s x
  have hz₀ : z₀ ∈ frontier Ω := TauCeti.PDE.tubularProj_mem_frontier hn hΩ hx
  have ht₀ : t₀ ∈ Ioo (-r) r := TauCeti.PDE.tubularSignedDist_mem_Ioo hn hΩ hx
  have hx_eq : x = z₀ + t₀ • ν z₀ := TauCeti.PDE.eq_tubularProj_add_smul hn hΩ hx
  have hν₀_norm : ‖ν z₀‖ = 1 := TauCeti.PDE.norm_c1OutwardNormal hC1 hz₀
  obtain ⟨-, ν_ext, -, hν_ext_cd, -, -, -, hν_ext_fr, -⟩ :=
    TauCeti.PDE.exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain hΩ.nonempty
  have hν_ext_diff : DifferentiableAt ℝ ν_ext z₀ := hν_ext_cd.differentiable (by simp) z₀
  -- Step 1: directional derivative along the normal `ν z₀` equals `1`.
  have hdir_normal : fderiv ℝ s x (ν z₀) = 1 := by
    let β : ℝ → E := fun t ↦ z₀ + (t₀ + t) • ν z₀
    have hβ0 : β 0 = x := by simp [β, hx_eq]
    have hβ_deriv : HasDerivAt β (ν z₀) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t₀ + t) 1 0 := (hasDerivAt_id 0).const_add t₀
      have h2 : HasDerivAt (fun t : ℝ ↦ (t₀ + t) • ν z₀) ((1 : ℝ) • ν z₀) 0 :=
        h1.smul_const (ν z₀)
      simpa [β, one_smul] using h2.const_add z₀
    have hs_at : HasFDerivAt s (fderiv ℝ s x) (β 0) := by
      rw [hβ0]; exact hs_diff.hasFDerivAt
    have hcomp : HasDerivAt (s ∘ β) (fderiv ℝ s x (ν z₀)) 0 :=
      hs_at.comp_hasDerivAt 0 hβ_deriv
    have hev : (s ∘ β) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t₀ + t := by
      have hnhds : (fun t : ℝ ↦ t₀ + t) ⁻¹' Ioo (-r) r ∈ 𝓝 (0 : ℝ) :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by simpa using ht₀))
      filter_upwards [hnhds] with t ht
      exact TauCeti.PDE.tubularSignedDist_add_smul hn hΩ hz₀ ht
    have hid : HasDerivAt (fun t : ℝ ↦ t₀ + t) 1 0 := (hasDerivAt_id 0).const_add t₀
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique hid
  -- Step 2: on `V = (ℝ ∙ ν z₀)ᗮ`, the linear map `L τ = τ + t₀ • D ν_ext(z₀) τ` maps `V` into
  -- `V`, is injective (via `D P(x) (L τ) = τ`), and lies in `ker (D s(x))`.
  let V : Submodule ℝ E := (ℝ ∙ ν z₀)ᗮ
  let L : E →ₗ[ℝ] E := LinearMap.id + t₀ • (fderiv ℝ ν_ext z₀).toLinearMap
  have htang : ∀ τ : E, ⟪τ, ν z₀⟫_ℝ = 0 →
      fderiv ℝ s x (L τ) = 0 ∧ fderiv ℝ P x (L τ) = τ ∧ ⟪L τ, ν z₀⟫_ℝ = 0 := by
    intro τ hτ
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := TauCeti.PDE.exists_c1_boundary_curve hC1 hz₀ hτ
    let α : ℝ → E := fun u ↦ γ u + t₀ • ν_ext (γ u)
    have hα0 : α 0 = x := by
      simp [α, hγ0, hν_ext_fr z₀ hz₀, hx_eq, ν]
    have hνγ_d : HasDerivAt (fun u ↦ ν_ext (γ u)) (fderiv ℝ ν_ext z₀ τ) 0 := by
      have hν_at : HasFDerivAt ν_ext (fderiv ℝ ν_ext z₀) (γ 0) := by
        rw [hγ0]; exact hν_ext_diff.hasFDerivAt
      exact hν_at.comp_hasDerivAt 0 hγd
    have hα_d : HasDerivAt α (L τ) 0 := by
      change HasDerivAt (fun u ↦ γ u + t₀ • ν_ext (γ u)) (τ + t₀ • fderiv ℝ ν_ext z₀ τ) 0
      exact hγd.fun_add (hνγ_d.const_smul t₀)
    have hs_ev : (s ∘ α) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ t₀ := by
      filter_upwards [hγfr] with u hu
      change s (γ u + t₀ • ν_ext (γ u)) = t₀
      rw [hν_ext_fr (γ u) hu]
      exact TauCeti.PDE.tubularSignedDist_add_smul hn hΩ hu ht₀
    have hs_zero : fderiv ℝ s x (L τ) = 0 := by
      have hs_at : HasFDerivAt s (fderiv ℝ s x) (α 0) := by
        rw [hα0]; exact hs_diff.hasFDerivAt
      exact ((hs_at.comp_hasDerivAt 0 hα_d).congr_of_eventuallyEq hs_ev.symm).unique
        (hasDerivAt_const 0 t₀)
    have hP_ev : (P ∘ α) =ᶠ[𝓝 (0 : ℝ)] γ := by
      filter_upwards [hγfr] with u hu
      change P (γ u + t₀ • ν_ext (γ u)) = γ u
      rw [hν_ext_fr (γ u) hu]
      exact TauCeti.PDE.tubularProj_add_smul hn hΩ hu ht₀
    have hP_eq : fderiv ℝ P x (L τ) = τ := by
      have hP_at : HasFDerivAt P (fderiv ℝ P x) (α 0) := by
        rw [hα0]; exact hP_diff.hasFDerivAt
      exact ((hP_at.comp_hasDerivAt 0 hα_d).congr_of_eventuallyEq hP_ev.symm).unique hγd
    have hinner_ev : (fun u ↦ ⟪ν_ext (γ u), ν_ext (γ u)⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hγfr] with u hu
      rw [hν_ext_fr (γ u) hu, real_inner_self_eq_norm_sq,
        TauCeti.PDE.norm_c1OutwardNormal hC1 hu, one_pow]
    have hinner_d : HasDerivAt (fun u ↦ ⟪ν_ext (γ u), ν_ext (γ u)⟫_ℝ)
        (⟪ν_ext (γ 0), fderiv ℝ ν_ext z₀ τ⟫_ℝ + ⟪fderiv ℝ ν_ext z₀ τ, ν_ext (γ 0)⟫_ℝ) 0 :=
      hνγ_d.inner ℝ hνγ_d
    have hinner_zero :
        ⟪ν_ext (γ 0), fderiv ℝ ν_ext z₀ τ⟫_ℝ + ⟪fderiv ℝ ν_ext z₀ τ, ν_ext (γ 0)⟫_ℝ = 0 :=
      (hinner_d.congr_of_eventuallyEq hinner_ev.symm).unique (hasDerivAt_const 0 (1 : ℝ))
    have hν'_orth : ⟪fderiv ℝ ν_ext z₀ τ, ν z₀⟫_ℝ = 0 := by
      rw [hγ0, hν_ext_fr z₀ hz₀] at hinner_zero
      change ⟪ν z₀, fderiv ℝ ν_ext z₀ τ⟫_ℝ + ⟪fderiv ℝ ν_ext z₀ τ, ν z₀⟫_ℝ = 0 at hinner_zero
      rw [real_inner_comm (ν z₀)] at hinner_zero
      rw [real_inner_comm]
      linarith [hinner_zero]
    have hL_orth : ⟪L τ, ν z₀⟫_ℝ = 0 := by
      simp only [L, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, inner_add_left, real_inner_smul_left, hτ, hν'_orth,
        mul_zero, add_zero]
    exact ⟨hs_zero, hP_eq, hL_orth⟩
  -- Step 3: `L` restricts to an injective, hence surjective, endomorphism of `V`.
  have hmemV : ∀ w : E, w ∈ V ↔ ⟪w, ν z₀⟫_ℝ = 0 := fun w ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  let LV : V →ₗ[ℝ] V := L.restrict fun τ hτ ↦ (hmemV _).mpr (htang τ ((hmemV τ).mp hτ)).2.2
  have hLV_inj : Function.Injective LV := by
    intro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ heq
    have hsub : L (τ₁ - τ₂) = 0 := by
      have h1 : L τ₁ = L τ₂ := congrArg Subtype.val heq
      rw [map_sub, h1, sub_self]
    have hmem : τ₁ - τ₂ ∈ V := V.sub_mem hτ₁ hτ₂
    have hP := (htang (τ₁ - τ₂) ((hmemV _).mp hmem)).2.1
    rw [hsub, map_zero] at hP
    exact Subtype.ext (sub_eq_zero.mp hP.symm)
  have hLV_surj : Function.Surjective LV := LinearMap.injective_iff_surjective.mp hLV_inj
  have hdir_orth : ∀ w : E, ⟪w, ν z₀⟫_ℝ = 0 → fderiv ℝ s x w = 0 := by
    intro w hw
    obtain ⟨⟨τ, hτ⟩, hτw⟩ := hLV_surj ⟨w, (hmemV w).mpr hw⟩
    have hLτ : L τ = w := congrArg Subtype.val hτw
    rw [← hLτ]
    exact (htang τ ((hmemV τ).mp hτ)).1
  -- Step 4: decompose every `v : E` into normal and tangential parts to identify `gradient s x`.
  refine ext_inner_right ℝ fun v ↦ ?_
  have hgrad_inner : ⟪gradient s x, v⟫_ℝ = fderiv ℝ s x v := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hgrad_inner]
  let w : E := v - ⟪ν z₀, v⟫_ℝ • ν z₀
  have hw_orth : ⟪w, ν z₀⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm,
      one_pow, mul_one, real_inner_comm (ν z₀) v, sub_self]
  have hv_eq : v = ⟪ν z₀, v⟫_ℝ • ν z₀ + w := by simp [w]
  calc fderiv ℝ s x v
      = fderiv ℝ s x (⟪ν z₀, v⟫_ℝ • ν z₀ + w) := by rw [← hv_eq]
    _ = ⟪ν z₀, v⟫_ℝ * fderiv ℝ s x (ν z₀) + fderiv ℝ s x w := by
          rw [map_add, map_smul, smul_eq_mul]
    _ = ⟪ν z₀, v⟫_ℝ := by rw [hdir_normal, hdir_orth w hw_orth, mul_one, add_zero]

/-- On the tubular collar of a smooth connected bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), the tubular
signed distance satisfies the eikonal equation `‖gradient (tubularSignedDist hn hΩ) x‖ = 1`. -/
theorem norm_gradient_tubularSignedDist {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ TauCeti.PDE.tubularCollar hn hΩ) :
    ‖gradient (TauCeti.PDE.tubularSignedDist hn hΩ) x‖ = 1 := by
  rw [gradient_tubularSignedDist hn hΩ hx]
  exact TauCeti.PDE.norm_c1OutwardNormal (hΩ.isC1Domain hn)
    (TauCeti.PDE.tubularProj_mem_frontier hn hΩ hx)

/-! ### Eikonal collar structure and uniform fiber Hausdorff measure bound -/

/-- The sub-collar slice `{x ∈ tubularCollar | |s x| < δ} ∩ s ⁻¹' K` is the image of
`frontier Ω ×ˢ K` under the normal-flow map `(z, t) ↦ z + t • ν(z)`. -/
private lemma subCollar_inter_preimage_eq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {δ : ℝ} (hδr : δ < TauCeti.PDE.tubularCollarRadius hn hΩ)
    {K : Set ℝ} (hK : K ⊆ Ioo (-δ) δ) :
    {x ∈ TauCeti.PDE.tubularCollar hn hΩ | |TauCeti.PDE.tubularSignedDist hn hΩ x| < δ} ∩
      (TauCeti.PDE.tubularSignedDist hn hΩ) ⁻¹' K =
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      p.1 + p.2 • TauCeti.PDE.c1OutwardNormal (by omega) Ω p.1) '' (frontier Ω ×ˢ K) := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨⟨hxU, _⟩, hxsK⟩
    refine ⟨TauCeti.PDE.tubularProj hn hΩ x, TauCeti.PDE.tubularSignedDist hn hΩ x,
      ⟨TauCeti.PDE.tubularProj_mem_frontier hn hΩ hxU, hxsK⟩, ?_⟩
    exact (TauCeti.PDE.eq_tubularProj_add_smul hn hΩ hxU).symm
  · rintro ⟨z, t, ⟨hz, htK⟩, rfl⟩
    have htδ : t ∈ Ioo (-δ) δ := hK htK
    have htr : t ∈ Ioo (-(TauCeti.PDE.tubularCollarRadius hn hΩ))
        (TauCeti.PDE.tubularCollarRadius hn hΩ) :=
      ⟨by linarith [htδ.1], by linarith [htδ.2]⟩
    have hxU : z + t • TauCeti.PDE.c1OutwardNormal (by omega) Ω z ∈
        TauCeti.PDE.tubularCollar hn hΩ :=
      (TauCeti.PDE.mem_tubularCollar_iff hn hΩ).mpr ⟨z, hz, t, htr, rfl⟩
    have hsd : TauCeti.PDE.tubularSignedDist hn hΩ
        (z + t • TauCeti.PDE.c1OutwardNormal (by omega) Ω z) = t :=
      TauCeti.PDE.tubularSignedDist_add_smul hn hΩ hz htr
    refine ⟨⟨hxU, ?_⟩, ?_⟩
    · rw [hsd]
      exact abs_lt.mpr htδ
    · rwa [hsd]

/-- For every `0 < δ < tubularCollarRadius`, the sub-collar `{x ∈ tubularCollar | |s x| < δ}`
equipped with `tubularSignedDist` is an eikonal tubular collar of `Ω`. -/
theorem isEikonalCollar_tubularSignedDist {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ < TauCeti.PDE.tubularCollarRadius hn hΩ) :
    TauCeti.Distribution.IsEikonalCollar Ω
      {x ∈ TauCeti.PDE.tubularCollar hn hΩ | |TauCeti.PDE.tubularSignedDist hn hΩ x| < δ}
      (TauCeti.PDE.tubularSignedDist hn hΩ) (-δ) δ := by
  let U := TauCeti.PDE.tubularCollar hn hΩ
  let s := TauCeti.PDE.tubularSignedDist hn hΩ
  let Uδ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | |s x| < δ}
  have hC1 : TauCeti.PDE.IsC1Domain (by omega) Ω := hΩ.isC1Domain hn
  have hU_open : IsOpen U := TauCeti.PDE.isOpen_tubularCollar hn hΩ
  have hs_contOn : ContinuousOn s U := (TauCeti.PDE.contDiffOn_tubularSignedDist hn hΩ).continuousOn
  have hUδ_open : IsOpen Uδ := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxs⟩
    have hcont : ContinuousAt (fun y ↦ |s y|) x :=
      (hs_contOn.continuousAt (hU_open.mem_nhds hxU)).abs
    exact Filter.inter_mem (hU_open.mem_nhds hxU) (hcont.preimage_mem_nhds (Iio_mem_nhds hxs))
  have hUδ_bdd : Bornology.IsBounded Uδ := by
    obtain ⟨R, hR⟩ := hC1.isCompact_frontier.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := R + δ)).subset ?_
    intro x ⟨hxU, hxs⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz : TauCeti.PDE.tubularProj hn hΩ x ∈ frontier Ω :=
      TauCeti.PDE.tubularProj_mem_frontier hn hΩ hxU
    have hz_norm : ‖TauCeti.PDE.tubularProj hn hΩ x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    have hx_eq := TauCeti.PDE.eq_tubularProj_add_smul hn hΩ hxU
    have hν_norm : ‖TauCeti.PDE.c1OutwardNormal (by omega) Ω
        (TauCeti.PDE.tubularProj hn hΩ x)‖ = 1 :=
      TauCeti.PDE.norm_c1OutwardNormal hC1 hz
    calc ‖x‖ = ‖TauCeti.PDE.tubularProj hn hΩ x +
            s x • TauCeti.PDE.c1OutwardNormal (by omega) Ω (TauCeti.PDE.tubularProj hn hΩ x)‖ :=
          by rw [← hx_eq]
      _ ≤ ‖TauCeti.PDE.tubularProj hn hΩ x‖ +
            ‖s x • TauCeti.PDE.c1OutwardNormal (by omega) Ω (TauCeti.PDE.tubularProj hn hΩ x)‖ :=
          norm_add_le _ _
      _ = ‖TauCeti.PDE.tubularProj hn hΩ x‖ +
            |s x| * ‖TauCeti.PDE.c1OutwardNormal (by omega) Ω
              (TauCeti.PDE.tubularProj hn hΩ x)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R + δ := by rw [hν_norm, mul_one]; linarith [hxs]
  rw [TauCeti.Distribution.isEikonalCollar_iff]
  refine ⟨neg_lt_zero.mpr hδ0, hδ0, hΩ.isOpen, hΩ.isBounded, hUδ_open, hUδ_bdd, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro z hz
    refine ⟨TauCeti.PDE.frontier_subset_tubularCollar hn hΩ hz, ?_⟩
    rw [TauCeti.PDE.tubularSignedDist_of_mem_frontier hn hΩ hz, abs_zero]
    exact hδ0
  · exact (TauCeti.PDE.contDiffOn_tubularSignedDist hn hΩ).mono fun _ hx ↦ hx.1
  · exact fun _ hx ↦ norm_gradient_tubularSignedDist hn hΩ hx.1
  · exact fun _ hx ↦ abs_lt.mp hx.2
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hxΩ, hxUδ⟩
      exact ⟨hxUδ, (TauCeti.PDE.mem_domain_iff_tubularSignedDist_neg hn hΩ hxUδ.1).mp hxΩ⟩
    · rintro ⟨hxUδ, hxs⟩
      exact ⟨(TauCeti.PDE.mem_domain_iff_tubularSignedDist_neg hn hΩ hxUδ.1).mpr hxs, hxUδ⟩
  · intro K hK hKsub
    rw [subCollar_inter_preimage_eq hn hΩ hδr hKsub]
    have hcont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          p.1 + p.2 • TauCeti.PDE.c1OutwardNormal (by omega) Ω p.1)
        (frontier Ω ×ˢ K) :=
      continuous_fst.continuousOn.add
        (continuous_snd.continuousOn.smul
          ((TauCeti.PDE.continuousOn_c1OutwardNormal hC1).comp
            continuous_fst.continuousOn (fun _ hp ↦ hp.1)))
    exact (hC1.isCompact_frontier.prod hK).image_of_continuousOn hcont

/-- Every level hypersurface `{x ∈ U_δ | s x = t}` (`|t| < δ`) of the tubular signed distance has
uniformly bounded `(n - 1)`-dimensional normalized Euclidean Hausdorff measure `μHE[n - 1]`. -/
theorem exists_fiber_hausdorffMeasure_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ < TauCeti.PDE.tubularCollarRadius hn hΩ) :
    ∃ J_bar : ℝ, 0 ≤ J_bar ∧ ∀ t ∈ Set.Ioo (-δ) δ,
      μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1]
        ({x ∈ TauCeti.PDE.tubularCollar hn hΩ | |TauCeti.PDE.tubularSignedDist hn hΩ x| < δ} ∩
          (TauCeti.PDE.tubularSignedDist hn hΩ) ⁻¹' {t}) ≤ ENNReal.ofReal J_bar := by
  have hC11 : TauCeti.PDE.IsC11Domain (by omega) Ω :=
    (hΩ.toIsC2AlphaDomain hn le_rfl).isC11Domain
  obtain ⟨K_ν, hK_ν⟩ := TauCeti.PDE.exists_lipschitzOnWith_c1OutwardNormal hC11
  let δ_nn : ℝ≥0 := ⟨δ, hδ0.le⟩
  let L : ℝ≥0 := 1 + δ_nn * K_ν
  let d : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1
  have hd_eq : d = n - 1 := by simp [d]
  have hsurf_lt : μHE[d] (frontier Ω) < ⊤ := by
    have hlt := TauCeti.PDE.surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain
    rw [TauCeti.PDE.surfaceMeasure_def, Measure.restrict_apply_univ] at hlt
    simpa [hd_eq] using hlt
  have hB_lt : (L : ℝ≥0∞) ^ d * μHE[d] (frontier Ω) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hsurf_lt
  refine ⟨((L : ℝ≥0∞) ^ d * μHE[d] (frontier Ω)).toReal, ENNReal.toReal_nonneg, fun t ht ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hB_lt.ne]
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ z + t • TauCeti.PDE.c1OutwardNormal (by omega) Ω z
  have hfib :
      {x ∈ TauCeti.PDE.tubularCollar hn hΩ | |TauCeti.PDE.tubularSignedDist hn hΩ x| < δ} ∩
        (TauCeti.PDE.tubularSignedDist hn hΩ) ⁻¹' {t} = f '' frontier Ω := by
    rw [subCollar_inter_preimage_eq hn hΩ hδr (singleton_subset_iff.mpr ht)]
    ext x
    simp [f]
  have hf_lip : LipschitzOnWith L f (frontier Ω) := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hν_dist : dist (TauCeti.PDE.c1OutwardNormal (by omega) Ω z₁)
        (TauCeti.PDE.c1OutwardNormal (by omega) Ω z₂) ≤ (K_ν : ℝ) * dist z₁ z₂ :=
      hK_ν.dist_le_mul z₁ hz₁ z₂ hz₂
    have ht_abs : |t| ≤ δ := (abs_lt.mpr ht).le
    calc dist (f z₁) (f z₂)
        = ‖(z₁ - z₂) + t • (TauCeti.PDE.c1OutwardNormal (by omega) Ω z₁ -
            TauCeti.PDE.c1OutwardNormal (by omega) Ω z₂)‖ := by
          simp only [f, dist_eq_norm, smul_sub]
          congr 1
          abel
      _ ≤ ‖z₁ - z₂‖ + ‖t • (TauCeti.PDE.c1OutwardNormal (by omega) Ω z₁ -
            TauCeti.PDE.c1OutwardNormal (by omega) Ω z₂)‖ :=
          norm_add_le _ _
      _ = ‖z₁ - z₂‖ + |t| * ‖TauCeti.PDE.c1OutwardNormal (by omega) Ω z₁ -
            TauCeti.PDE.c1OutwardNormal (by omega) Ω z₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ dist z₁ z₂ + δ * ((K_ν : ℝ) * dist z₁ z₂) := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          gcongr
      _ = (L : ℝ) * dist z₁ z₂ := by
          have hL_coe : (L : ℝ) = 1 + δ * (K_ν : ℝ) := rfl
          rw [hL_coe]
          ring
  rw [hfib]
  exact hf_lip.euclideanHausdorffMeasure_image_le d

/-! ### Smooth 1D clamping profile and global smooth tubular collar -/

/-- Upper smooth clamp: equals `u` on `(-∞, δ]`, equals `3δ/2` on `[7δ/4, ∞)`, and stays `≥ δ` on
`[δ, ∞)`. -/
private def upperClamp (δ u : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((u - δ) / (3 * δ / 4))) * u +
    Real.smoothTransition ((u - δ) / (3 * δ / 4)) * (3 * δ / 2)

private lemma contDiff_upperClamp (δ : ℝ) : ContDiff ℝ ∞ (upperClamp δ) := by
  have hτ : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.smoothTransition ((u - δ) / (3 * δ / 4))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.sub hτ).mul contDiff_id).add (hτ.mul contDiff_const)

private lemma upperClamp_eq_self {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ δ) : upperClamp δ u = u := by
  have harg : (u - δ) / (3 * δ / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [upperClamp, Real.smoothTransition.zero_of_nonpos harg]

private lemma upperClamp_eq_const {δ u : ℝ} (hδ : 0 < δ) (hu : 7 * δ / 4 ≤ u) :
    upperClamp δ u = 3 * δ / 2 := by
  have harg : 1 ≤ (u - δ) / (3 * δ / 4) := by
    rw [one_le_div (by positivity : (0 : ℝ) < 3 * δ / 4)]
    linarith
  simp [upperClamp, Real.smoothTransition.one_of_one_le harg]

private lemma le_upperClamp {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) : δ ≤ upperClamp δ u := by
  set τ := Real.smoothTransition ((u - δ) / (3 * δ / 4))
  have hτ0 : 0 ≤ τ := Real.smoothTransition.nonneg _
  have hτ1 : τ ≤ 1 := Real.smoothTransition.le_one _
  have h1 : (1 - τ) * δ ≤ (1 - τ) * u := mul_le_mul_of_nonneg_left hu (by linarith)
  have h2 : τ * δ ≤ τ * (3 * δ / 2) := mul_le_mul_of_nonneg_left (by linarith) hτ0
  change δ ≤ (1 - τ) * u + τ * (3 * δ / 2)
  linarith

/-- Symmetric smooth inward-distance clamping profile `φ(t) = upperClamp δ (-upperClamp δ t)`:
equals `-t` on `[-δ, δ]`, satisfies `φ(t) ≥ δ` on `(-∞, -δ]`, `φ(t) = 3δ/2` on `(-∞, -7δ/4]`,
and `φ(t) = -3δ/2` on `[7δ/4, ∞)`. -/
private def collarProfile (δ t : ℝ) : ℝ :=
  upperClamp δ (-upperClamp δ t)

private lemma contDiff_collarProfile (δ : ℝ) : ContDiff ℝ ∞ (collarProfile δ) :=
  (contDiff_upperClamp δ).comp (contDiff_upperClamp δ).neg

private lemma collarProfile_eq_neg {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ δ) :
    collarProfile δ t = -t := by
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have h1 : upperClamp δ t = t := upperClamp_eq_self hδ ht2
  rw [collarProfile, h1, upperClamp_eq_self hδ (by linarith)]

private lemma le_collarProfile_of_le_neg {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) :
    δ ≤ collarProfile δ t := by
  have h1 : upperClamp δ t = t := upperClamp_eq_self hδ (by linarith)
  rw [collarProfile, h1]
  exact le_upperClamp hδ (by linarith)

private lemma collarProfile_pos_of_neg {δ t : ℝ} (hδ : 0 < δ) (ht : t < 0) :
    0 < collarProfile δ t := by
  rcases le_or_gt t (-δ) with hle | hgt
  · exact hδ.trans_le (le_collarProfile_of_le_neg hδ hle)
  · rw [collarProfile_eq_neg hδ (abs_le.mpr ⟨hgt.le, by linarith⟩)]
    linarith

private lemma collarProfile_eq_top_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -(7 * δ / 4)) :
    collarProfile δ t = 3 * δ / 2 := by
  have h1 : upperClamp δ t = t := upperClamp_eq_self hδ (by linarith)
  rw [collarProfile, h1]
  exact upperClamp_eq_const hδ (by linarith)

private lemma collarProfile_eq_bot_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : 7 * δ / 4 ≤ t) :
    collarProfile δ t = -(3 * δ / 2) := by
  have h1 : upperClamp δ t = 3 * δ / 2 := upperClamp_eq_const hδ ht
  rw [collarProfile, h1, upperClamp_eq_self hδ (by linarith)]

/-- Every smooth connected bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) admits a globally `C^∞` tubular
distance function `d : ℝⁿ → ℝ` that is strictly positive in `Ω`, vanishes on `frontier Ω` with
outward normal derivative `-1`, has bounded gradient and Laplacian on `closure Ω`, and satisfies
the coarea singular-power bound on sublevel collars `{d < w - ε}`. -/
theorem exists_global_smooth_tubular_collar {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) :
    ∃ (d : EuclideanSpace ℝ (Fin n) → ℝ) (δ C_grad C_lap J_bar : ℝ),
      ContDiff ℝ ∞ d ∧ 0 < δ ∧ 0 ≤ C_grad ∧ 0 ≤ C_lap ∧ 0 ≤ J_bar ∧
      (∀ x ∈ Ω, 0 < d x) ∧
      (∀ x ∈ frontier Ω, d x = 0) ∧
      (∀ x ∈ frontier Ω,
        fderiv ℝ d x (TauCeti.PDE.c1OutwardNormal (by omega) Ω x) = -1) ∧
      (∀ x ∈ closure Ω,
        ‖fderiv ℝ d x‖ ≤ C_grad ∧ |Laplacian.laplacian d x| ≤ C_lap) ∧
      (∀ {w eps α : ℝ}, 0 < eps → eps < w → w ≤ δ → 0 ≤ α →
        ∫ y in Ω, (if d y < w - eps then (d y + eps) ^ (-α) else 0) ≤
          J_bar * ∫ s in Set.Ioo 0 (w - eps), (s + eps) ^ (-α)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let r : ℝ := TauCeti.PDE.tubularCollarRadius hn hΩ
  have hr : 0 < r := TauCeti.PDE.tubularCollarRadius_pos hn hΩ
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  have hδr : δ < r := by dsimp only [δ]; linarith
  have h2δr : 2 * δ < r := by dsimp only [δ]; linarith
  let U := TauCeti.PDE.tubularCollar hn hΩ
  let s := TauCeti.PDE.tubularSignedDist hn hΩ
  let Uδ : Set E := {x ∈ U | |s x| < δ}
  let U2δ : Set E := {x ∈ U | |s x| < 2 * δ}
  have hcol_δ : TauCeti.Distribution.IsEikonalCollar Ω Uδ s (-δ) δ :=
    isEikonalCollar_tubularSignedDist hn hΩ hδ hδr
  have hcol_2δ : TauCeti.Distribution.IsEikonalCollar Ω U2δ s (-(2 * δ)) (2 * δ) :=
    isEikonalCollar_tubularSignedDist hn hΩ (by positivity) h2δr
  obtain ⟨J_bar, hJ_nonneg, hJ_fib⟩ := exists_fiber_hausdorffMeasure_bound hn hΩ hδ hδr
  let d : E → ℝ := fun x ↦
    if x ∈ U2δ then collarProfile δ (s x)
    else if x ∈ Ω then 3 * δ / 2
    else -(3 * δ / 2)
  -- Step 1: global `C^∞` smoothness of `d`.
  have hd_cd : ContDiff ℝ ∞ d := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx2 : x ∈ U2δ
    · have hev : d =ᶠ[𝓝 x] fun y ↦ collarProfile δ (s y) := by
        filter_upwards [hcol_2δ.isOpen_collar.mem_nhds hx2] with y hy
        simp [d, hy]
      exact ((contDiff_collarProfile δ).contDiffAt.comp x
        (hcol_2δ.contDiffAt_dist hx2)).congr_of_eventuallyEq hev
    · have hK_comp : IsCompact (U2δ ∩ s ⁻¹' Icc (-(7 * δ / 4)) (7 * δ / 4)) :=
        hcol_2δ.isCompact_preimage isCompact_Icc fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      let K := U2δ ∩ s ⁻¹' Icc (-(7 * δ / 4)) (7 * δ / 4)
      by_cases hxΩ : x ∈ Ω
      · have hopen : IsOpen (Ω \ K) := hΩ.isOpen.sdiff hK_comp.isClosed
        have hx_mem : x ∈ Ω \ K := ⟨hxΩ, fun hmem ↦ hx2 hmem.1⟩
        have hev : d =ᶠ[𝓝 x] fun _ ↦ 3 * δ / 2 := by
          filter_upwards [hopen.mem_nhds hx_mem] with y ⟨hyΩ, hyK⟩
          by_cases hy2 : y ∈ U2δ
          · have hsy_neg : s y < 0 :=
              (TauCeti.PDE.mem_domain_iff_tubularSignedDist_neg hn hΩ hy2.1).mp hyΩ
            have hsy_le : s y ≤ -(7 * δ / 4) := by
              by_contra hgt
              push Not at hgt
              exact hyK ⟨hy2, hgt.le, by linarith⟩
            simp [d, hy2, collarProfile_eq_top_of_le hδ hsy_le]
          · simp [d, hy2, hyΩ]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hx_ncl : x ∉ closure Ω := fun hcl ↦
          hx2 (hcol_2δ.frontier_subset_collar ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩)
        have hopen : IsOpen ((closure Ω)ᶜ \ K) :=
          isClosed_closure.isOpen_compl.sdiff hK_comp.isClosed
        have hx_mem : x ∈ (closure Ω)ᶜ \ K := ⟨hx_ncl, fun hmem ↦ hx2 hmem.1⟩
        have hev : d =ᶠ[𝓝 x] fun _ ↦ -(3 * δ / 2) := by
          filter_upwards [hopen.mem_nhds hx_mem] with y ⟨hy_ncl, hyK⟩
          have hy_nΩ : y ∉ Ω := fun hΩy ↦ hy_ncl (subset_closure hΩy)
          by_cases hy2 : y ∈ U2δ
          · have hsy_pos : 0 < s y :=
              (TauCeti.PDE.mem_compl_closure_iff_tubularSignedDist_pos hn hΩ hy2.1).mp hy_ncl
            have hsy_ge : 7 * δ / 4 ≤ s y := by
              by_contra hlt
              push Not at hlt
              exact hyK ⟨hy2, by linarith, hlt.le⟩
            simp [d, hy2, collarProfile_eq_bot_of_ge hδ hsy_ge]
          · simp [d, hy2, hy_nΩ]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Step 2: sign, boundary value, and outward normal derivative.
  have hd_pos : ∀ x ∈ Ω, 0 < d x := by
    intro x hxΩ
    by_cases hx2 : x ∈ U2δ
    · simp only [d, hx2, ↓reduceIte]
      exact collarProfile_pos_of_neg hδ
        ((TauCeti.PDE.mem_domain_iff_tubularSignedDist_neg hn hΩ hx2.1).mp hxΩ)
    · simp only [d, hx2, hxΩ, ↓reduceIte]
      positivity
  have hd_eq_neg_on_Uδ : ∀ x ∈ Uδ, d x = -s x := by
    intro x hxδ
    have hx2 : x ∈ U2δ := ⟨hxδ.1, by linarith [hxδ.2]⟩
    simp only [d, hx2, ↓reduceIte]
    exact collarProfile_eq_neg hδ hxδ.2.le
  have hd_fr : ∀ x ∈ frontier Ω, d x = 0 := by
    intro x hx
    rw [hd_eq_neg_on_Uδ x (hcol_δ.frontier_subset_collar hx),
      hcol_δ.dist_eq_zero_of_mem_frontier hx, neg_zero]
  have hd_norm_deriv : ∀ x ∈ frontier Ω,
      fderiv ℝ d x (TauCeti.PDE.c1OutwardNormal (by omega) Ω x) = -1 := by
    intro x hx
    have hxδ : x ∈ Uδ := hcol_δ.frontier_subset_collar hx
    have hev : d =ᶠ[𝓝 x] fun y ↦ -s y := by
      filter_upwards [hcol_δ.isOpen_collar.mem_nhds hxδ] with y hy
      exact hd_eq_neg_on_Uδ y hy
    rw [hev.fderiv_eq, fderiv_fun_neg]
    simp only [neg_apply]
    have hs_diff : DifferentiableAt ℝ s x := hcol_δ.differentiableAt hxδ
    have hgrad_inner : fderiv ℝ s x (TauCeti.PDE.c1OutwardNormal (by omega) Ω x) =
        ⟪gradient s x, TauCeti.PDE.c1OutwardNormal (by omega) Ω x⟫_ℝ := by
      simp [gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad_inner, gradient_tubularSignedDist hn hΩ hxδ.1,
      TauCeti.PDE.tubularProj_of_mem_frontier hn hΩ hx,
      real_inner_self_eq_norm_sq, TauCeti.PDE.norm_c1OutwardNormal (hΩ.isC1Domain hn) hx, one_pow]
  -- Step 3: uniform gradient and Laplacian bounds on compact `closure Ω`.
  have hcl_cpt : IsCompact (closure Ω) := (hΩ.isC1Domain hn).isCompact_closure
  obtain ⟨C_grad0, hC_grad0⟩ :=
    hcl_cpt.exists_bound_of_continuousOn (hd_cd.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C_lap0, hC_lap0⟩ :=
    hcl_cpt.exists_bound_of_continuousOn
      ((hd_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_laplacian
        ).continuousOn
  let C_grad : ℝ := max C_grad0 0
  let C_lap : ℝ := max C_lap0 0
  have hbounds : ∀ x ∈ closure Ω,
      ‖fderiv ℝ d x‖ ≤ C_grad ∧ |Laplacian.laplacian d x| ≤ C_lap := by
    intro x hx
    refine ⟨(hC_grad0 x hx).trans (le_max_left _ _), ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC_lap0 x hx).trans (le_max_left _ _)
  -- Step 4: singular-power coarea bound.
  refine ⟨d, δ, C_grad, C_lap, J_bar, hd_cd, hδ, le_max_right _ _, le_max_right _ _, hJ_nonneg,
    hd_pos, hd_fr, hd_norm_deriv, hbounds, ?_⟩
  intro w eps α heps hlt hw hα
  let f : E → ℝ := fun y ↦ if d y < w - eps then (d y + eps) ^ (-α) else 0
  let ψ : E → ℝ := fun y ↦ if 0 < d y ∧ d y < w - eps then (d y + eps) ^ (-α) else 0
  -- Identify `Ω.indicator f = Uδ.indicator ψ`.
  have hind_eq : Ω.indicator f = Uδ.indicator ψ := by
    funext y
    by_cases hyΩ : y ∈ Ω
    · by_cases hyδ : y ∈ Uδ
      · simp [Set.indicator_of_mem hyΩ, Set.indicator_of_mem hyδ, f, ψ, hd_pos y hyΩ]
      · rw [Set.indicator_of_mem hyΩ, Set.indicator_of_notMem hyδ]
        have hdy_ge : δ ≤ d y := by
          by_cases hy2 : y ∈ U2δ
          · simp only [d, hy2, ↓reduceIte]
            have hsy_neg : s y < 0 :=
              (TauCeti.PDE.mem_domain_iff_tubularSignedDist_neg hn hΩ hy2.1).mp hyΩ
            have hsy_le : s y ≤ -δ := by
              by_contra hgt
              push Not at hgt
              exact hyδ ⟨hy2.1, abs_lt.mpr ⟨hgt, by linarith⟩⟩
            exact le_collarProfile_of_le_neg hδ hsy_le
          · simp only [d, hy2, hyΩ, ↓reduceIte]
            linarith
        have hnot : ¬ (d y < w - eps) := by linarith
        simp [f, hnot]
    · by_cases hyδ : y ∈ Uδ
      · rw [Set.indicator_of_notMem hyΩ, Set.indicator_of_mem hyδ]
        have hsy_nonneg : 0 ≤ s y := by
          by_contra hlt'
          push Not at hlt'
          exact hyΩ ((TauCeti.PDE.mem_domain_iff_tubularSignedDist_neg hn hΩ hyδ.1).mpr hlt')
        have hdy_nonpos : d y ≤ 0 := by rw [hd_eq_neg_on_Uδ y hyδ]; linarith
        have hnot : ¬ (0 < d y ∧ d y < w - eps) := fun h ↦ not_lt_of_ge hdy_nonpos h.1
        simp [ψ, hnot]
      · simp [Set.indicator_of_notMem hyΩ, Set.indicator_of_notMem hyδ]
  have hint_eq : ∫ y in Ω, f y = ∫ y in Uδ, ψ y := by
    rw [← integral_indicator hΩ.isOpen.measurableSet,
      ← integral_indicator hcol_δ.isOpen_collar.measurableSet, hind_eq]
  rw [hint_eq]
  have hψ_meas : Measurable ψ := by
    have hset : MeasurableSet {y : E | 0 < d y ∧ d y < w - eps} :=
      ((isOpen_lt continuous_const hd_cd.continuous).inter
        (isOpen_lt hd_cd.continuous continuous_const)).measurableSet
    have hpow : Measurable fun y : E ↦ (d y + eps) ^ (-α) :=
      (hd_cd.continuous.measurable.add measurable_const).pow_const (-α)
    exact Measurable.ite hset hpow measurable_const
  have hψ_bound : ∀ y : E, ‖ψ y‖ ≤ eps ^ (-α) := by
    intro y
    dsimp only [ψ]
    split_ifs with h
    · have hnonneg : 0 ≤ (d y + eps) ^ (-α) := Real.rpow_nonneg (by linarith [h.1]) _
      rw [Real.norm_of_nonneg hnonneg]
      exact Real.rpow_le_rpow_of_nonpos heps (by linarith [h.1]) (by linarith)
    · rw [norm_zero]
      exact Real.rpow_nonneg heps.le _
  have hψ_int : IntegrableOn ψ Uδ volume := by
    refine IntegrableOn.of_bound hcol_δ.isBounded_collar.measure_lt_top
      hψ_meas.aestronglyMeasurable (eps ^ (-α)) ?_
    exact Filter.Eventually.of_forall hψ_bound
  have hco := hcol_δ.coarea_disintegration hψ_meas hψ_int
  rw [hco.2.2]
  let c : ℝ → ℝ := fun t ↦ if 0 < -t ∧ -t < w - eps then (-t + eps) ^ (-α) else 0
  have hc_nonneg : ∀ t : ℝ, 0 ≤ c t := fun t ↦ by
    dsimp only [c]
    split_ifs with h
    · exact Real.rpow_nonneg (by linarith [h.1]) _
    · exact le_rfl
  have hc_meas : Measurable c := by
    have hset : MeasurableSet {t : ℝ | 0 < -t ∧ -t < w - eps} :=
      ((isOpen_lt continuous_const continuous_neg).inter
        (isOpen_lt continuous_neg continuous_const)).measurableSet
    have hpow : Measurable fun t : ℝ ↦ (-t + eps) ^ (-α) :=
      (continuous_neg.measurable.add measurable_const).pow_const (-α)
    exact Measurable.ite hset hpow measurable_const
  have hc_int : IntegrableOn c (Ioo (-δ) δ) volume := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top hc_meas.aestronglyMeasurable (eps ^ (-α)) ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only [c]
    split_ifs with h
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [h.1]) _)]
      exact Real.rpow_le_rpow_of_nonpos heps (by linarith [h.1]) (by linarith)
    · rw [norm_zero]
      exact Real.rpow_nonneg heps.le _
  have hstep1 :
      ∫ t in Ioo (-δ) δ,
        ∫ y in Uδ ∩ s ⁻¹' {t}, ψ y ∂μHE[Module.finrank ℝ E - 1] ≤
      ∫ t in Ioo (-δ) δ, J_bar * c t := by
    refine setIntegral_mono_on hco.2.1 (hc_int.const_mul J_bar) measurableSet_Ioo fun t ht ↦ ?_
    have hfib_meas : MeasurableSet (Uδ ∩ s ⁻¹' {t}) :=
      (hcol_δ.isCompact_preimage isCompact_singleton
        (singleton_subset_iff.mpr ht)).isClosed.measurableSet
    have hfib_eq :
        ∫ y in Uδ ∩ s ⁻¹' {t}, ψ y ∂μHE[Module.finrank ℝ E - 1] =
        ∫ _ in Uδ ∩ s ⁻¹' {t}, c t ∂μHE[Module.finrank ℝ E - 1] := by
      refine setIntegral_congr_fun hfib_meas fun y hy ↦ ?_
      have hsy : s y = t := hy.2
      simp only [ψ, c, hd_eq_neg_on_Uδ y hy.1, hsy]
    rw [hfib_eq, setIntegral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hc_nonneg t)
    rw [Measure.real, ← ENNReal.toReal_ofReal hJ_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hJ_fib t ht)
  have hstep2 :
      ∫ t in Ioo (-δ) δ, c t = ∫ u in Ioo 0 (w - eps), (u + eps) ^ (-α) := by
    have hsub : Ioo (-(w - eps)) 0 ⊆ Ioo (-δ) δ := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc_ind : (Ioo (-δ) δ).indicator c =
        (Ioo (-(w - eps)) 0).indicator (fun t ↦ (-t + eps) ^ (-α)) := by
      funext t
      by_cases ht1 : t ∈ Ioo (-(w - eps)) 0
      · have ht2 : t ∈ Ioo (-δ) δ := hsub ht1
        rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2]
        dsimp only [c]
        split_ifs with h
        · rfl
        · exfalso
          exact h ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
      · rw [Set.indicator_of_notMem ht1]
        by_cases ht2 : t ∈ Ioo (-δ) δ
        · rw [Set.indicator_of_mem ht2]
          dsimp only [c]
          split_ifs with h
          · exfalso
            exact ht1 ⟨by linarith [h.2], by linarith [h.1]⟩
          · rfl
        · rw [Set.indicator_of_notMem ht2]
    rw [← integral_indicator measurableSet_Ioo, hc_ind, integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -(w - eps) ≤ 0),
      intervalIntegral.integral_comp_neg (fun u ↦ (u + eps) ^ (-α))]
    simp only [neg_zero, neg_neg]
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ w - eps),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc ∫ t in Ioo (-δ) δ,
          ∫ y in Uδ ∩ s ⁻¹' {t}, ψ y ∂μHE[Module.finrank ℝ E - 1]
      ≤ ∫ t in Ioo (-δ) δ, J_bar * c t := hstep1
    _ = J_bar * ∫ t in Ioo (-δ) δ, c t := integral_const_mul J_bar c
    _ = J_bar * ∫ u in Ioo 0 (w - eps), (u + eps) ^ (-α) := by rw [hstep2]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: the planar open unit ball admits a global smooth tubular collar with
coarea singular-power bounds. -/
theorem exists_global_smooth_tubular_collar_ball_witness :
    ∃ (d : EuclideanSpace ℝ (Fin 2) → ℝ) (δ C_grad C_lap J_bar : ℝ),
      ContDiff ℝ ∞ d ∧ 0 < δ ∧ 0 ≤ C_grad ∧ 0 ≤ C_lap ∧ 0 ≤ J_bar ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < d x) ∧
      (∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), d x = 0) ∧
      (∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        fderiv ℝ d x (TauCeti.PDE.c1OutwardNormal (by omega)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) x) = -1) ∧
      (∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ‖fderiv ℝ d x‖ ≤ C_grad ∧ |Laplacian.laplacian d x| ≤ C_lap) ∧
      (∀ {w eps α : ℝ}, 0 < eps → eps < w → w ≤ δ → 0 ≤ α →
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (if d y < w - eps then (d y + eps) ^ (-α) else 0) ≤
          J_bar * ∫ s in Set.Ioo 0 (w - eps), (s + eps) ^ (-α)) :=
  exists_global_smooth_tubular_collar (by omega : 2 ≤ 2)
    TauCeti.PDE.isSmoothConnectedDomain_unitBall

/-- Sharpness witness: the empty set fails the smooth connected domain hypothesis. -/
theorem not_isSmoothConnectedDomain_empty_collar_witness :
    ¬ TauCeti.PDE.IsSmoothConnectedDomain (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun h ↦ h.nonempty.ne_empty rfl

end FreeBoundary

end
