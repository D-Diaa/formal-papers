module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothCollar

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Cylindrical Parabolic Comparison Principles

Under standard Lean axioms, parabolic comparison principles on unbounded smooth cylinders `D(Ω) =
ℝ × Ω` and on
compact lateral collars inside `D(Ω)`:

1. `exists_bound_localizedCylDrift`: uniform bounds on a localized cylindrical drift `k` and its
   axial moment on `closure (cylDomain Ω)`.
2. `cyl_unbounded_comparison`: active-locus parabolic comparison on `[T₁, T₂] × closure (D(Ω))`
   for bounded-above functions under localized drift `k` and inward-normal boundary condition.
3. `cyl_collar_comparison`: compact parabolic comparison on `[T₁, T₂] × [a - R_x, a + R_x] × U`
   with a strict inward-normal inequality on the lateral boundary.

## Main declarations

* `TauCeti.PDE.exists_bound_localizedCylDrift`
* `TauCeti.PDE.cyl_unbounded_comparison`
* `TauCeti.PDE.cyl_collar_comparison`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped ContDiff

section CylindricalComparison

variable {n : ℕ}

private lemma inner_gradient_nonpos_of_ray_max {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 1 w x)
    (hray : ∃ ε > 0, ∀ r ∈ Ioo (0 : ℝ) ε, w (x + r • v) ≤ w x) :
    inner ℝ (gradient w x) v ≤ 0 := by
  obtain ⟨ε, hε_pos, hle⟩ := hray
  have hderiv : HasDerivAt (fun r : ℝ ↦ w (x + r • v)) (inner ℝ (gradient w x) v) 0 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hw_at : HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • v) := by
      simpa using (hw.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hw_at.comp_hasDerivAt 0 hlin
    rwa [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)] at hcomp
  have hslope : Tendsto (fun r : ℝ ↦ (w (x + r • v) - w x) / r) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (gradient w x) v)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hr)
    refine hs.congr fun r ↦ ?_
    rw [slope_def_field]; simp
  have hlt_ε : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε :=
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hε_pos)
  refine le_of_tendsto hslope ?_
  filter_upwards [hlt_ε, self_mem_nhdsWithin] with r hrε hrpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle r ⟨hrpos, hrε⟩))
    (mem_Ioi.mp hrpos).le

private lemma deriv_nonneg_of_left_max {g : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hg : DifferentiableAt ℝ g t) (hmax : ∀ s ∈ Icc a t, g s ≤ g t) :
    0 ≤ deriv g t := by
  have hloc : IsLocalMaxOn g (Iic t) t :=
    Filter.mem_of_superset (Icc_mem_nhdsLE hat) fun s hs ↦ hmax s hs
  exact hloc.hasDerivWithinAt_Iic_nonneg hg.hasDerivAt.hasDerivWithinAt

private lemma gradient_eq_zero_of_isLocalMax {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hmax : IsLocalMax w x) : gradient w x = 0 := by
  rw [gradient, hmax.fderiv_eq_zero, map_zero]

/-- Uniform bound on a localized cylindrical drift `k` (`HasLocalizedCylDrift Ω k x₀`) and its
axial moment `|axialCoord x * axialCoord (k x)| ≤ x₀ * M_k` on `closure (cylDomain Ω)` for `0 < n`
and a smooth bounded cross-section `Ω`. -/
theorem exists_bound_localizedCylDrift (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧
      (∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k) ∧
      (∀ x ∈ closure (cylDomain Ω), |axialCoord x * axialCoord (k x)| ≤ x₀ * M_k) := by
  obtain ⟨hx₀_pos, hk_cd, hk_supp⟩ := hasLocalizedCylDrift_iff.mp hk
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    (cylSplitEquiv hn).symm '' (closure Ω ×ˢ Icc (-x₀) 0)
  have hS_comp : IsCompact S :=
    (hΩ.isCompact_closure.prod isCompact_Icc).image (cylSplitEquiv hn).symm.continuous
  obtain ⟨M_raw, hM_raw⟩ := hS_comp.exists_bound_of_continuousOn hk_cd.continuous.continuousOn
  let M_k : ℝ := max M_raw 0
  have hM_nonneg : 0 ≤ M_k := le_max_right _ _
  have hk_le : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k := fun x hx ↦ by
    by_cases hax : axialCoord x ∈ Icc (-x₀) 0
    · have hxS : x ∈ S := ⟨(cylCrossProj x, axialCoord x),
        ⟨by rwa [closure_cylDomain hn] at hx, hax⟩,
        by rw [cylSplitEquiv_symm_apply, cylCoordInsert_cylCrossProj_axialCoord hn]⟩
      exact (hM_raw x hxS).trans (le_max_left _ _)
    · have hout : axialCoord x < -x₀ ∨ 0 < axialCoord x := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hax; exact hax
      rw [hk_supp x hx hout, norm_zero]; exact hM_nonneg
  refine ⟨M_k, hM_nonneg, hk_le, fun x hx ↦ ?_⟩
  by_cases hax : axialCoord x ∈ Icc (-x₀) 0
  · have hax_abs : |axialCoord x| ≤ x₀ := abs_le.mpr ⟨hax.1, by linarith [hax.2]⟩
    have hkx_abs : |axialCoord (k x)| ≤ M_k := by
      have h1 : |axialCoord (k x)| ≤ ‖k x‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (k x))]
        refine Real.sqrt_le_sqrt ?_
        have hsq := norm_cylCoordInsert_sq hn (cylCrossProj (k x)) (axialCoord (k x))
        rw [cylCoordInsert_cylCrossProj_axialCoord hn] at hsq
        nlinarith [sq_nonneg ‖cylCrossProj (k x)‖]
      exact h1.trans (hk_le x hx)
    rw [abs_mul]
    exact mul_le_mul hax_abs hkx_abs (abs_nonneg _) hx₀_pos.le
  · have hout : axialCoord x < -x₀ ∨ 0 < axialCoord x := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hax; exact hax
    rw [hk_supp x hx hout, axialCoord_zero, mul_zero, abs_zero]
    exact mul_nonneg hx₀_pos.le hM_nonneg

/-- **Active-locus unbounded cylindrical parabolic comparison.** For `2 ≤ n`, a smooth connected
cross-section `Ω`, localized drift `k`, `T₁ ≤ T₂`, and `0 ≤ L`, if `v` is continuous and bounded
above on `[T₁, T₂] × closure (cylDomain Ω)`, `v(T₁, ·) ≤ 0`, `∂_t v + L_k v ≤ L * v` on `{v > 0}`
in `(T₁, T₂) × cylDomain Ω`, and `0 ≤ ⟪∇ v, cylLiftNormal ν'⟫` on `{v > 0}` along the lateral
boundary, then `v ≤ 0` on all of `[T₁, T₂] × closure (cylDomain Ω)`. -/
theorem cyl_unbounded_comparison (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) {T₁ T₂ L M : ℝ} (hT : T₁ ≤ T₂) (hL : 0 ≤ L)
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Icc T₁ T₂ ×ˢ closure (cylDomain Ω)))
    (hdt : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ closure (cylDomain Ω),
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hc1 : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (v t) x)
    (hc2 : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (v t) x)
    (hbdd : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), v t x ≤ M)
    (hinit : ∀ x ∈ closure (cylDomain Ω), v T₁ x ≤ 0)
    (hpde : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylDomain Ω, 0 < v t x →
      deriv (fun s ↦ v s x) t + stationaryDriftOp k (v t) x ≤ L * v t x)
    (hbc : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylLateralBoundary Ω, 0 < v t x →
      ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)), HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        0 ≤ inner ℝ (gradient (v t) x) (cylLiftNormal ν')) :
    ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω), v t x ≤ 0 := by
  have hn_pos : 0 < n := by omega
  rcases hT.eq_or_lt with rfl | hT_lt
  · intro t ht x hx
    have : t = T₁ := le_antisymm ht.2 ht.1
    subst this; exact hinit x hx
  -- Build smooth collar barrier `Φ(x) = (axialCoord x)² - d(cylCrossProj x) + (C_d + 1)`.
  obtain ⟨d, _, C_d, C_g, C_Δ, _, _, _, hd_cd, hC_d, hC_g, hC_Δ, _, _, _, hd_bounds, hd_fr,
    _, _, _, _, _, _⟩ := exists_smooth_collar_function hΩ.isSmoothBoundedDomain
  obtain ⟨M_k, hM_k_nonneg, hk_le, hk_ax⟩ :=
    exists_bound_localizedCylDrift hn_pos hΩ.isSmoothBoundedDomain hk
  have hx₀_pos : 0 < x₀ := (hasLocalizedCylDrift_iff.mp hk).1
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (axialCoord x) ^ 2 - d (cylCrossProj x) + (C_d + 1)
  have hsq_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ (axialCoord x) ^ 2) := by
    let L0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn_pos⟩
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (axialCoord x) ^ 2) = fun x ↦ (L0 x) ^ 2 :=
      funext fun x ↦ by simp [L0, hn_pos]
    rw [heq]
    exact L0.contDiff.pow 2
  have hd_comp_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ d (cylCrossProj x)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ d (cylCrossProj x)) =
        d ∘ cylCrossProjCLM hn_pos :=
      funext fun x ↦ congrArg d (cylCrossProjCLM_apply hn_pos x).symm
    rw [heq]
    exact (hd_cd.of_le (by simp)).comp (cylCrossProjCLM hn_pos).contDiff
  have hΦ_cd : ContDiff ℝ 2 Φ := (hsq_cd.sub hd_comp_cd).add contDiff_const
  have hΦ_ge : ∀ x : EuclideanSpace ℝ (Fin n), (axialCoord x) ^ 2 + 1 ≤ Φ x := fun x ↦ by
    have := (abs_le.mp (hd_bounds (cylCrossProj x)).1).2
    dsimp only [Φ]; linarith
  have hΦ_ge1 : ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ Φ x := fun x ↦ by
    linarith [hΦ_ge x, sq_nonneg (axialCoord x)]
  have hgrad_Φ : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient Φ x =
        (2 * axialCoord x) • EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ) -
          cylLiftNormal (gradient d (cylCrossProj x)) := fun x ↦ by
    have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (axialCoord y) ^ 2) x :=
      hsq_cd.differentiable (by decide) x
    have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ d (cylCrossProj y)) x :=
      hd_comp_cd.differentiable (by decide) x
    have hΦ_eq : Φ = ((fun y ↦ (axialCoord y) ^ 2) - (fun y ↦ d (cylCrossProj y))) +
        fun _ ↦ (C_d + 1) := rfl
    have hconst_grad : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ C_d + 1) x = 0 := by
      simp [gradient]
    rw [hΦ_eq, TauCeti.gradient_add (hd1.sub hd2) (differentiableAt_const _),
      TauCeti.gradient_sub hd1 hd2, hconst_grad, add_zero,
      gradient_comp_axialCoord hn_pos (g := fun r : ℝ ↦ r ^ 2) (by fun_prop),
      gradient_comp_cylCrossProj hn_pos (hd_cd.differentiable (by simp) _)]
    have hderiv_sq : deriv (fun r : ℝ ↦ r ^ 2) (axialCoord x) = 2 * axialCoord x := by
      have hsq : (fun r : ℝ ↦ r ^ 2) = fun r ↦ r * r := funext sq
      have h : HasDerivAt (fun r : ℝ ↦ r * r) (1 * axialCoord x + axialCoord x * 1)
          (axialCoord x) := (hasDerivAt_id' (axialCoord x)).mul (hasDerivAt_id' (axialCoord x))
      rw [hsq, h.deriv]; ring
    rw [hderiv_sq]
  have hlap_Φ : ∀ x : EuclideanSpace ℝ (Fin n),
      Laplacian.laplacian Φ x = 2 - Laplacian.laplacian d (cylCrossProj x) := fun x ↦ by
    have hΦ_eq : Φ = (fun y ↦ (axialCoord y) ^ 2 - d (cylCrossProj y)) +
        fun _ ↦ (C_d + 1) := rfl
    rw [hΦ_eq]
    have hadd := ((hsq_cd.sub hd_comp_cd).contDiffAt (x := x)).laplacian_add
      (contDiffAt_const (c := C_d + 1))
    have hsub := (hsq_cd.contDiffAt (x := x)).laplacian_sub (hd_comp_cd.contDiffAt (x := x))
    have hconst : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ C_d + 1) x = 0 := by
      rw [InnerProductSpace.laplacian_const]; rfl
    have hlap1 : Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ (axialCoord y) ^ 2) x =
        2 := by
      rw [laplacian_comp_axialCoord hn_pos (g := fun r : ℝ ↦ r ^ 2) (contDiff_id.pow 2)]
      have hd1 : deriv (fun r : ℝ ↦ r ^ 2) = fun r ↦ 2 * r := funext fun r ↦ by
        have hsq : (fun t : ℝ ↦ t ^ 2) = fun t ↦ t * t := funext sq
        have h : HasDerivAt (fun t : ℝ ↦ t * t) (1 * r + r * 1) r :=
          (hasDerivAt_id' r).mul (hasDerivAt_id' r)
        rw [hsq, h.deriv]; ring
      rw [hd1]
      simp
    have hlap2 : Laplacian.laplacian (fun y ↦ d (cylCrossProj y)) x =
        Laplacian.laplacian d (cylCrossProj x) :=
      laplacian_comp_cylCrossProj hn_pos (hd_cd.of_le (by simp)) x
    rw [hadd, hconst, add_zero]
    have hsub' : Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦
        (axialCoord y) ^ 2 - d (cylCrossProj y)) x =
        Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ (axialCoord y) ^ 2) x -
          Laplacian.laplacian (fun y ↦ d (cylCrossProj y)) x := hsub
    rw [hsub', hlap1, hlap2]
  let Λ : ℝ := C_Δ + 2 + 2 * x₀ * M_k + M_k * C_g + 1
  have hΛ_pos : 0 < Λ := by positivity
  have hΦ_op : ∀ x ∈ closure (cylDomain Ω),
      1 ≤ Λ * Φ x + stationaryDriftOp k Φ x := fun x hx ↦ by
    rw [stationaryDriftOp_apply, hlap_Φ x, hgrad_Φ x, inner_sub_right, inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp only [RCLike.conj_to_real, one_mul]
    have hΔ_bd := (abs_le.mp (hd_bounds (cylCrossProj x)).2.2).1
    have hax_bd := (abs_le.mp (hk_ax x hx)).1
    have hax_eq : k x ⟨0, hn_pos⟩ = axialCoord (k x) := (axialCoord_of_pos hn_pos (k x)).symm
    rw [hax_eq]
    have hcross_bd :
        inner ℝ (k x) (cylLiftNormal (gradient d (cylCrossProj x))) ≤ M_k * C_g := by
      calc inner ℝ (k x) (cylLiftNormal (gradient d (cylCrossProj x)))
          ≤ ‖k x‖ * ‖cylLiftNormal (gradient d (cylCrossProj x))‖ :=
            real_inner_le_norm _ _
        _ = ‖k x‖ * ‖gradient d (cylCrossProj x)‖ := by rw [norm_cylLiftNormal hn_pos]
        _ ≤ M_k * C_g := mul_le_mul (hk_le x hx) (hd_bounds (cylCrossProj x)).2.1
            (norm_nonneg _) hM_k_nonneg
    have hΦ1 := hΦ_ge1 x
    have hΛΦ : Λ ≤ Λ * Φ x := le_mul_of_one_le_right hΛ_pos.le hΦ1
    dsimp only [Λ] at hΛΦ ⊢
    nlinarith
  have hΦ_bc : ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient Φ x) (cylLiftNormal ν') < 0 := fun x hx ν' hν' ↦ by
    rw [hgrad_Φ x, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]
    have h0 : (cylLiftNormal ν') ⟨0, hn_pos⟩ = 0 := by
      rw [← axialCoord_of_pos hn_pos, axialCoord_cylLiftNormal]
    have hcross : inner ℝ (cylLiftNormal (gradient d (cylCrossProj x))) (cylLiftNormal ν') =
        inner ℝ (gradient d (cylCrossProj x)) ν' := by
      rw [cylLiftNormal_def, cylLiftNormal_def, inner_cylCoordInsert hn_pos, mul_zero, add_zero]
    rw [h0, hcross]
    have hpos := (hd_fr (cylCrossProj x) (mem_cylLateralBoundary_iff.mp hx).2).2 ν' hν'
    linarith
  -- Step 1: prove `v t x ≤ 0` for `t ∈ Icc T₁ τ` for any `τ ∈ Ioo T₁ T₂`.
  have hlt_top : ∀ τ ∈ Ioo T₁ T₂, ∀ t ∈ Icc T₁ τ,
      ∀ x ∈ closure (cylDomain Ω), v t x ≤ 0 := by
    intro τ hτ
    suffices hε : ∀ ε > 0, ∀ t ∈ Icc T₁ τ, ∀ x ∈ closure (cylDomain Ω),
        Real.exp (-L * (t - T₁)) * v t x - ε * Real.exp (Λ * (t - T₁)) * Φ x ≤ 0 by
      intro t ht x hx
      have h1 : Real.exp (-L * (t - T₁)) * v t x ≤ 0 := by
        by_contra! hpos
        let ε : ℝ :=
          (Real.exp (-L * (t - T₁)) * v t x) / (2 * Real.exp (Λ * (t - T₁)) * Φ x)
        have hΦ_pos : 0 < Φ x := by linarith [hΦ_ge1 x]
        have hden_pos : 0 < 2 * Real.exp (Λ * (t - T₁)) * Φ x :=
          mul_pos (mul_pos two_pos (Real.exp_pos _)) hΦ_pos
        have hε_pos : 0 < ε := div_pos hpos hden_pos
        have hle := hε ε hε_pos t ht x hx
        have hmul : ε * Real.exp (Λ * (t - T₁)) * Φ x =
            (Real.exp (-L * (t - T₁)) * v t x) / 2 := by
          dsimp only [ε]
          field_simp [(Real.exp_pos (Λ * (t - T₁))).ne', hΦ_pos.ne']
        linarith
      exact nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
    intro ε hε
    let W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
      Real.exp (-L * (t - T₁)) * v t x - ε * Real.exp (Λ * (t - T₁)) * Φ x
    have hW_cont : ContinuousOn (Function.uncurry W) (Icc T₁ τ ×ˢ closure (cylDomain Ω)) := by
      have hv_sub : ContinuousOn (Function.uncurry v) (Icc T₁ τ ×ˢ closure (cylDomain Ω)) :=
        hcont.mono (prod_mono (Icc_subset_Icc_right hτ.2.le) le_rfl)
      have he1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-L * (p.1 - T₁))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
      have he2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          ε * Real.exp (Λ * (p.1 - T₁)) * Φ p.2) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.sub continuous_const)))).mul
          (hΦ_cd.continuous.comp continuous_snd)
      exact (he1.continuousOn.mul hv_sub).sub he2.continuousOn
    have hW_decay : ∀ t ∈ Icc T₁ τ, ∀ x ∈ closure (cylDomain Ω),
        W t x ≤ max M 0 - ε * ((axialCoord x) ^ 2 + 1) := fun t ht x hx ↦ by
      have he1_le : Real.exp (-L * (t - T₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hv_le : v t x ≤ max M 0 :=
        (hbdd t ⟨ht.1, ht.2.trans hτ.2.le⟩ x hx).trans (le_max_left M 0)
      have hterm1 : Real.exp (-L * (t - T₁)) * v t x ≤ max M 0 := by
        calc Real.exp (-L * (t - T₁)) * v t x
            ≤ Real.exp (-L * (t - T₁)) * max M 0 :=
              mul_le_mul_of_nonneg_left hv_le (Real.exp_pos _).le
          _ ≤ 1 * max M 0 := mul_le_mul_of_nonneg_right he1_le (le_max_right M 0)
          _ = max M 0 := one_mul _
      have he2_ge : 1 ≤ Real.exp (Λ * (t - T₁)) :=
        Real.one_le_exp (mul_nonneg hΛ_pos.le (sub_nonneg.mpr ht.1))
      have hterm2 : ε * ((axialCoord x) ^ 2 + 1) ≤ ε * Real.exp (Λ * (t - T₁)) * Φ x := by
        calc ε * ((axialCoord x) ^ 2 + 1)
            ≤ ε * Φ x := mul_le_mul_of_nonneg_left (hΦ_ge x) hε.le
          _ = ε * 1 * Φ x := by ring
          _ ≤ ε * Real.exp (Λ * (t - T₁)) * Φ x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he2_ge hε.le)
                (by linarith [hΦ_ge1 x])
      dsimp only [W]; linarith
    intro t₁ ht₁ x₁ hx₁
    by_contra! hW_pos
    let R_cut : ℝ := max (|axialCoord x₁| + 1) (Real.sqrt (max M 0 / ε) + 1)
    have hR_pos : 0 < R_cut := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hR_sq : max M 0 - ε * (R_cut ^ 2 + 1) < 0 := by
      have h1 : Real.sqrt (max M 0 / ε) + 1 ≤ R_cut := le_max_right _ _
      have h2 : max M 0 / ε < R_cut ^ 2 := by
        have hsq : (Real.sqrt (max M 0 / ε)) ^ 2 = max M 0 / ε :=
          Real.sq_sqrt (div_nonneg (le_max_right M 0) hε.le)
        nlinarith [Real.sqrt_nonneg (max M 0 / ε)]
      have h3 : max M 0 < ε * R_cut ^ 2 := by linarith [(div_lt_iff₀ hε).mp h2]
      linarith
    let K_R : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ closure (cylDomain Ω) | axialCoord x ∈ Icc (-R_cut) R_cut}
    have hK_R_comp : IsCompact K_R := by
      have heq : K_R = (cylSplitEquiv hn_pos).symm '' (closure Ω ×ˢ Icc (-R_cut) R_cut) := by
        ext x; constructor
        · rintro ⟨hx, hax⟩
          exact ⟨(cylCrossProj x, axialCoord x),
            ⟨by rwa [closure_cylDomain hn_pos] at hx, hax⟩,
            by rw [cylSplitEquiv_symm_apply, cylCoordInsert_cylCrossProj_axialCoord hn_pos]⟩
        · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [closure_cylDomain hn_pos, mem_preimage, cylSplitEquiv_symm_apply,
              cylCrossProj_cylCoordInsert hn_pos]
            exact hy
          · rw [cylSplitEquiv_symm_apply, axialCoord_cylCoordInsert hn_pos]; exact hs
      rw [heq]
      exact (hΩ.isSmoothBoundedDomain.isCompact_closure.prod isCompact_Icc).image
        (cylSplitEquiv hn_pos).symm.continuous
    have hx₁_K : x₁ ∈ K_R := by
      refine ⟨hx₁, abs_le.mp ?_⟩
      have hle : |axialCoord x₁| + 1 ≤ R_cut := le_max_left _ _
      linarith
    obtain ⟨⟨t_s, x_s⟩, hmem_s, hmax_s⟩ := (isCompact_Icc.prod hK_R_comp).exists_isMaxOn
      ⟨(t₁, x₁), ht₁, hx₁_K⟩ (hW_cont.mono (prod_mono le_rfl fun x hx ↦ hx.1))
    have ht_s : t_s ∈ Icc T₁ τ := hmem_s.1
    have hx_s_cl : x_s ∈ closure (cylDomain Ω) := hmem_s.2.1
    have hW_s_pos : 0 < W t_s x_s :=
      hW_pos.trans_le (isMaxOn_iff.mp hmax_s (t₁, x₁) ⟨ht₁, hx₁_K⟩)
    -- Global max property on `Icc T₁ τ ×ˢ closure (cylDomain Ω)`.
    have hW_global_max : ∀ t ∈ Icc T₁ τ,
        ∀ x ∈ closure (cylDomain Ω), W t x ≤ W t_s x_s := by
      intro t ht x hx
      by_cases hxK : x ∈ K_R
      · exact isMaxOn_iff.mp hmax_s (t, x) ⟨ht, hxK⟩
      · have habs : R_cut < |axialCoord x| := by
          by_contra! hle
          exact hxK ⟨hx, abs_le.mp hle⟩
        have hsq_lt : R_cut ^ 2 ≤ (axialCoord x) ^ 2 := by
          have : R_cut ^ 2 ≤ |axialCoord x| ^ 2 := by
            nlinarith [hR_pos, abs_nonneg (axialCoord x)]
          rwa [sq_abs] at this
        have hW_neg : W t x < 0 := by
          have hdec := hW_decay t ht x hx
          nlinarith
        linarith
    have hv_s_pos : 0 < v t_s x_s := by
      have hterm2_pos : 0 < ε * Real.exp (Λ * (t_s - T₁)) * Φ x_s :=
        mul_pos (mul_pos hε (Real.exp_pos _)) (by linarith [hΦ_ge1 x_s])
      have hmul_pos : 0 < Real.exp (-L * (t_s - T₁)) * v t_s x_s := by
        dsimp only [W] at hW_s_pos; linarith
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hmul_pos
    have ht_s_gt : T₁ < t_s := by
      refine lt_of_le_of_ne ht_s.1 fun heq ↦ ?_
      have h0 : v t_s x_s ≤ 0 := by rw [← heq]; exact hinit x_s hx_s_cl
      have hterm2_pos : 0 < ε * Real.exp (Λ * (t_s - T₁)) * Φ x_s :=
        mul_pos (mul_pos hε (Real.exp_pos _)) (by linarith [hΦ_ge1 x_s])
      dsimp only [W] at hW_s_pos
      have : Real.exp (-L * (t_s - T₁)) * v t_s x_s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0
      linarith
    have ht_s_Ioo : t_s ∈ Ioo T₁ T₂ := ⟨ht_s_gt, ht_s.2.trans_lt hτ.2⟩
    -- Split into lateral boundary vs interior.
    by_cases hx_fr : x_s ∈ cylLateralBoundary Ω
    · obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt hΩ.isSmoothBoundedDomain
        (mem_cylLateralBoundary_iff.mp hx_fr).2
      have hlift := hasInwardUnitNormalAt_cylLiftNormal hn_pos hν' (axialCoord x_s)
      rw [cylCoordInsert_cylCrossProj_axialCoord hn_pos] at hlift
      obtain ⟨_, _, ⟨δ, hδ_pos, hray⟩, _⟩ := hasInwardUnitNormalAt_iff.mp hlift
      have hW_c1 : ContDiffAt ℝ 1 (W t_s) x_s :=
        (contDiffAt_const.mul (hc1 t_s ht_s_Ioo x_s hx_fr)).sub
          (contDiffAt_const.mul ((hΦ_cd.of_le one_le_two).contDiffAt))
      have hnorm_le : inner ℝ (gradient (W t_s) x_s) (cylLiftNormal ν') ≤ 0 :=
        inner_gradient_nonpos_of_ray_max hW_c1
          ⟨δ, hδ_pos, fun r hr ↦ hW_global_max t_s ht_s _ (subset_closure (hray r hr))⟩
      have hgrad_W : gradient (W t_s) x_s =
          Real.exp (-L * (t_s - T₁)) • gradient (v t_s) x_s -
            (ε * Real.exp (Λ * (t_s - T₁))) • gradient Φ x_s := by
        have hv_diff : DifferentiableAt ℝ (v t_s) x_s :=
          (hc1 t_s ht_s_Ioo x_s hx_fr).differentiableAt one_ne_zero
        have hΦ_diff : DifferentiableAt ℝ Φ x_s :=
          (hΦ_cd.differentiable (by decide) x_s)
        have hW_eq : W t_s = (Real.exp (-L * (t_s - T₁)) • v t_s) -
            ((ε * Real.exp (Λ * (t_s - T₁))) • Φ) := by
          ext x; simp [W, smul_eq_mul, mul_assoc]
        rw [hW_eq, TauCeti.gradient_sub (hv_diff.const_smul _) (hΦ_diff.const_smul _),
          TauCeti.gradient_const_smul, TauCeti.gradient_const_smul]
        simp only [RCLike.conj_to_real]
      rw [hgrad_W, inner_sub_left, inner_smul_left, inner_smul_left] at hnorm_le
      simp only [RCLike.conj_to_real] at hnorm_le
      have hv_bc := hbc t_s ht_s_Ioo x_s hx_fr hv_s_pos ν' hν'
      have hΦ_neg := hΦ_bc x_s hx_fr ν' hν'
      have hterm1 : 0 ≤ Real.exp (-L * (t_s - T₁)) *
          inner ℝ (gradient (v t_s) x_s) (cylLiftNormal ν') :=
        mul_nonneg (Real.exp_pos _).le hv_bc
      have hterm2 : ε * Real.exp (Λ * (t_s - T₁)) *
          inner ℝ (gradient Φ x_s) (cylLiftNormal ν') < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hε (Real.exp_pos _)) hΦ_neg
      linarith
    · have hx_dom : x_s ∈ cylDomain Ω := by
        have h1 : x_s ∈ closure (cylDomain Ω) \ frontier (cylDomain Ω) :=
          ⟨hx_s_cl, by rwa [frontier_cylDomain]⟩
        rwa [closure_sdiff_frontier, (isOpen_cylDomain hΩ.isOpen).interior_eq] at h1
      have hloc_x : IsLocalMax (W t_s) x_s :=
        Filter.eventually_of_mem ((isOpen_cylDomain hΩ.isOpen).mem_nhds hx_dom) fun y hy ↦
          hW_global_max t_s ht_s y (subset_closure hy)
      have hW_c2 : ContDiffAt ℝ 2 (W t_s) x_s :=
        (contDiffAt_const.mul (hc2 t_s ht_s_Ioo x_s hx_dom)).sub
          (contDiffAt_const.mul hΦ_cd.contDiffAt)
      have hgrad_W0 : gradient (W t_s) x_s = 0 := gradient_eq_zero_of_isLocalMax hloc_x
      have hlap_W : Laplacian.laplacian (W t_s) x_s ≤ 0 :=
        TauCeti.laplacian_nonpos_of_isLocalMax hW_c2 hloc_x
      have hdt_W : HasDerivAt (fun s ↦ W s x_s)
          (Real.exp (-L * (t_s - T₁)) * (deriv (fun s ↦ v s x_s) t_s - L * v t_s x_s) -
            ε * Real.exp (Λ * (t_s - T₁)) * (Λ * Φ x_s)) t_s := by
        have he1 : HasDerivAt (fun s ↦ Real.exp (-L * (s - T₁)))
            (Real.exp (-L * (t_s - T₁)) * (-L)) t_s := by
          have hin : HasDerivAt (fun s ↦ -L * (s - T₁)) (-L) t_s := by
            simpa using ((hasDerivAt_id t_s).sub_const T₁).const_mul (-L)
          exact hin.exp
        have he2 : HasDerivAt (fun s ↦ ε * Real.exp (Λ * (s - T₁)) * Φ x_s)
            (ε * (Real.exp (Λ * (t_s - T₁)) * Λ) * Φ x_s) t_s := by
          have hin : HasDerivAt (fun s ↦ Λ * (s - T₁)) Λ t_s := by
            simpa using ((hasDerivAt_id t_s).sub_const T₁).const_mul Λ
          exact ((hin.exp).const_mul ε).mul_const (Φ x_s)
        exact ((he1.mul (hdt t_s ht_s_Ioo x_s hx_s_cl).hasDerivAt).sub he2).congr_deriv (by ring)
      have hdt_nonneg : 0 ≤ deriv (fun s ↦ W s x_s) t_s :=
        deriv_nonneg_of_left_max ht_s_gt hdt_W.differentiableAt fun s hs ↦
          hW_global_max s ⟨hs.1, hs.2.trans ht_s.2⟩ x_s hx_s_cl
      have hop_nonneg : 0 ≤ deriv (fun s ↦ W s x_s) t_s + stationaryDriftOp k (W t_s) x_s := by
        rw [stationaryDriftOp_apply, hgrad_W0, inner_zero_right, add_zero]; linarith
      -- Expand `stationaryDriftOp k (W t_s) x_s`.
      have hv_c2 : ContDiffAt ℝ 2 (v t_s) x_s := hc2 t_s ht_s_Ioo x_s hx_dom
      have hv_d1 : DifferentiableAt ℝ (v t_s) x_s := hv_c2.differentiableAt (by decide)
      have hΦ_d1 : DifferentiableAt ℝ Φ x_s := hΦ_cd.differentiable (by decide) x_s
      have hW_eq : W t_s = (Real.exp (-L * (t_s - T₁)) • v t_s) -
          ((ε * Real.exp (Λ * (t_s - T₁))) • Φ) := by
        ext x; simp [W, smul_eq_mul, mul_assoc]
      have hlap_exp : Laplacian.laplacian (W t_s) x_s =
          Real.exp (-L * (t_s - T₁)) * Laplacian.laplacian (v t_s) x_s -
            (ε * Real.exp (Λ * (t_s - T₁))) * Laplacian.laplacian Φ x_s := by
        rw [hW_eq]
        have h1 : ContDiffAt ℝ 2 (Real.exp (-L * (t_s - T₁)) • v t_s) x_s :=
          hv_c2.const_smul (Real.exp (-L * (t_s - T₁)))
        have h2 : ContDiffAt ℝ 2 ((ε * Real.exp (Λ * (t_s - T₁))) • Φ) x_s :=
          (hΦ_cd.contDiffAt (x := x_s)).const_smul (ε * Real.exp (Λ * (t_s - T₁)))
        have hsub := h1.laplacian_sub h2
        have hsm1 := InnerProductSpace.laplacian_smul (Real.exp (-L * (t_s - T₁))) hv_c2
        have hsm2 := InnerProductSpace.laplacian_smul (ε * Real.exp (Λ * (t_s - T₁)))
          (hΦ_cd.contDiffAt (x := x_s))
        rw [hsub, hsm1, hsm2]; simp [smul_eq_mul]
      have hgrad_exp : gradient (W t_s) x_s =
          Real.exp (-L * (t_s - T₁)) • gradient (v t_s) x_s -
            (ε * Real.exp (Λ * (t_s - T₁))) • gradient Φ x_s := by
        rw [hW_eq, TauCeti.gradient_sub (hv_d1.const_smul _) (hΦ_d1.const_smul _),
          TauCeti.gradient_const_smul, TauCeti.gradient_const_smul]
        simp only [RCLike.conj_to_real]
      have hop_eq : deriv (fun s ↦ W s x_s) t_s + stationaryDriftOp k (W t_s) x_s =
          Real.exp (-L * (t_s - T₁)) *
            (deriv (fun s ↦ v s x_s) t_s + stationaryDriftOp k (v t_s) x_s - L * v t_s x_s) -
            ε * Real.exp (Λ * (t_s - T₁)) * (Λ * Φ x_s + stationaryDriftOp k Φ x_s) := by
        rw [hdt_W.deriv, stationaryDriftOp_apply, stationaryDriftOp_apply, stationaryDriftOp_apply,
          hlap_exp, hgrad_exp, inner_sub_right, inner_smul_right, inner_smul_right]
        ring
      have hpde_s := hpde t_s ht_s_Ioo x_s hx_dom hv_s_pos
      have hΦ_s := hΦ_op x_s hx_s_cl
      have hterm1_le : Real.exp (-L * (t_s - T₁)) *
          (deriv (fun s ↦ v s x_s) t_s + stationaryDriftOp k (v t_s) x_s - L * v t_s x_s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hterm2_pos : 0 < ε * Real.exp (Λ * (t_s - T₁)) *
          (Λ * Φ x_s + stationaryDriftOp k Φ x_s) :=
        mul_pos (mul_pos hε (Real.exp_pos _)) (by linarith)
      linarith
  -- Step 2: extend by continuity to `t = T₂`.
  intro t ht x hx
  rcases ht.2.lt_or_eq with ht_lt | ht_eq
  · rcases ht.1.eq_or_lt with rfl | ht_gt
    · exact hinit x hx
    · exact hlt_top ((t + T₂) / 2) ⟨by linarith, by linarith⟩ t ⟨ht.1, by linarith⟩ x hx
  · rw [ht_eq]
    have hcw : ContinuousWithinAt (fun s ↦ v s x) (Ico T₁ T₂) T₂ :=
      ((hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hx⟩) T₂
        ⟨hT_lt.le, le_rfl⟩).mono Ico_subset_Icc_self
    refine hcw.closure_le (by rw [closure_Ico hT_lt.ne]; exact ⟨hT_lt.le, le_rfl⟩)
      continuousWithinAt_const fun s hs ↦ ?_
    rcases hs.1.eq_or_lt with rfl | hs_gt
    · exact hinit x hx
    · exact hlt_top ((s + T₂) / 2) ⟨by linarith [hs.2], by linarith [hs.2]⟩ s
        ⟨hs.1, by linarith [hs.2]⟩ x hx

/-- **Compact collar parabolic comparison.** For `2 ≤ n`, a smooth connected cross-section `Ω`,
`T₁ ≤ T₂`, `0 < ρ`, `0 < δ₀ < m₀`, and a continuous function `d` vanishing on `frontier Ω` with
`m₀ ≤ d` on `closure Ω ∩ frontier (thickening ρ (frontier Ω))`, let
`K_col = {x ∈ closure (cylDomain Ω) | axialCoord x ∈ [a - R_x, a + R_x], cylCrossProj x ∈ U}`
where `U = {y ∈ closure Ω ∩ closure (thickening ρ (frontier Ω)) | d y ≤ δ₀}`. If `v` is continuous
on `[T₁, T₂] × K_col`, satisfies `∂_t v - Δ v ≤ 0` in the interior of `(T₁, T₂) × K_col`, `v ≤ 0`
at `t = T₁`, on the axial caps `axialCoord x = a ± R_x`, and on the inner collar wall `d(y) = δ₀`,
and `0 < ⟪∇ v, cylLiftNormal ν'⟫` on `cylLateralBoundary Ω` for `axialCoord x ∈ (a - R_x, a + R_x)`,
then `v ≤ 0` on `[T₁, T₂] × K_col`. -/
theorem cyl_collar_comparison (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ m₀ δ₀ a R_x T₁ T₂ : ℝ}
    (hd_cont : Continuous d) (hρ : 0 < ρ) (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < m₀) (hT : T₁ ≤ T₂)
    (hd_fr0 : ∀ y ∈ frontier Ω, d y = 0)
    (hd_wall : ∀ y ∈ closure Ω ∩ frontier (thickening ρ (frontier Ω)), m₀ ≤ d y)
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry v)
      (Icc T₁ T₂ ×ˢ {x ∈ closure (cylDomain Ω) |
        axialCoord x ∈ Icc (a - R_x) (a + R_x) ∧
        cylCrossProj x ∈ closure (thickening ρ (frontier Ω)) ∧ d (cylCrossProj x) ≤ δ₀}))
    (hdt : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylDomain Ω,
      axialCoord x ∈ Ioo (a - R_x) (a + R_x) →
      cylCrossProj x ∈ thickening ρ (frontier Ω) → d (cylCrossProj x) < δ₀ →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hc1 : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylLateralBoundary Ω,
      axialCoord x ∈ Ioo (a - R_x) (a + R_x) → ContDiffAt ℝ 1 (v t) x)
    (hc2 : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylDomain Ω,
      axialCoord x ∈ Ioo (a - R_x) (a + R_x) →
      cylCrossProj x ∈ thickening ρ (frontier Ω) → d (cylCrossProj x) < δ₀ →
      ContDiffAt ℝ 2 (v t) x)
    (hinit : ∀ x ∈ closure (cylDomain Ω), axialCoord x ∈ Icc (a - R_x) (a + R_x) →
      cylCrossProj x ∈ closure (thickening ρ (frontier Ω)) → d (cylCrossProj x) ≤ δ₀ →
      v T₁ x ≤ 0)
    (hcap : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω),
      (axialCoord x = a - R_x ∨ axialCoord x = a + R_x) →
      cylCrossProj x ∈ closure (thickening ρ (frontier Ω)) → d (cylCrossProj x) ≤ δ₀ →
      v t x ≤ 0)
    (hwall : ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ∈ Icc (a - R_x) (a + R_x) →
      cylCrossProj x ∈ closure (thickening ρ (frontier Ω)) → d (cylCrossProj x) = δ₀ →
      v t x ≤ 0)
    (hlat : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylLateralBoundary Ω,
      axialCoord x ∈ Ioo (a - R_x) (a + R_x) →
      ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)), HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        0 < inner ℝ (gradient (v t) x) (cylLiftNormal ν'))
    (hpde : ∀ t ∈ Ioo T₁ T₂, ∀ x ∈ cylDomain Ω,
      axialCoord x ∈ Ioo (a - R_x) (a + R_x) →
      cylCrossProj x ∈ thickening ρ (frontier Ω) → d (cylCrossProj x) < δ₀ →
      deriv (fun s ↦ v s x) t - Laplacian.laplacian (v t) x ≤ 0) :
    ∀ t ∈ Icc T₁ T₂, ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ∈ Icc (a - R_x) (a + R_x) →
      cylCrossProj x ∈ closure (thickening ρ (frontier Ω)) → d (cylCrossProj x) ≤ δ₀ →
      v t x ≤ 0 := by
  have hn_pos : 0 < n := by omega
  let K_col : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ closure (cylDomain Ω) |
      axialCoord x ∈ Icc (a - R_x) (a + R_x) ∧
      cylCrossProj x ∈ closure (thickening ρ (frontier Ω)) ∧ d (cylCrossProj x) ≤ δ₀}
  rcases hT.eq_or_lt with rfl | hT_lt
  · intro t ht x hx hax hth hd
    have : t = T₁ := le_antisymm ht.2 ht.1
    subst this; exact hinit x hx hax hth hd
  have hK_comp : IsCompact K_col := by
    let U : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
      closure Ω ∩ closure (thickening ρ (frontier Ω)) ∩ {y | d y ≤ δ₀}
    have hU_comp : IsCompact U :=
      hΩ.isSmoothBoundedDomain.isCompact_closure.of_isClosed_subset
        ((isClosed_closure.inter isClosed_closure).inter (isClosed_le hd_cont continuous_const))
        (fun y hy ↦ hy.1.1)
    have heq : K_col = (cylSplitEquiv hn_pos).symm '' (U ×ˢ Icc (a - R_x) (a + R_x)) := by
      ext x; constructor
      · rintro ⟨hx_cl, hax, hth, hd⟩
        refine ⟨(cylCrossProj x, axialCoord x), ⟨⟨⟨?_, hth⟩, hd⟩, hax⟩,
          by rw [cylSplitEquiv_symm_apply, cylCoordInsert_cylCrossProj_axialCoord hn_pos]⟩
        rwa [closure_cylDomain hn_pos] at hx_cl
      · rintro ⟨⟨y, s⟩, ⟨⟨⟨hy_cl, hy_th⟩, hy_d⟩, hs⟩, rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [closure_cylDomain hn_pos, mem_preimage, cylSplitEquiv_symm_apply,
            cylCrossProj_cylCoordInsert hn_pos]; exact hy_cl
        · rw [cylSplitEquiv_symm_apply, axialCoord_cylCoordInsert hn_pos]; exact hs
        · rw [cylSplitEquiv_symm_apply, cylCrossProj_cylCoordInsert hn_pos]; exact hy_th
        · rw [cylSplitEquiv_symm_apply, cylCrossProj_cylCoordInsert hn_pos]; exact hy_d
    rw [heq]
    exact (hU_comp.prod isCompact_Icc).image (cylSplitEquiv hn_pos).symm.continuous
  -- Step 1: prove `v t x ≤ 0` for `t ∈ Icc T₁ τ` for any `τ ∈ Ioo T₁ T₂`.
  have hlt_top : ∀ τ ∈ Ioo T₁ T₂, ∀ t ∈ Icc T₁ τ, ∀ x ∈ K_col, v t x ≤ 0 := by
    intro τ hτ
    suffices hε : ∀ ε > 0, ∀ t ∈ Icc T₁ τ, ∀ x ∈ K_col,
        v t x - ε * (t - T₁) ≤ 0 by
      intro t ht x hx
      by_contra! hpos
      have hsub_nonneg : 0 ≤ t - T₁ := sub_nonneg.mpr ht.1
      let ε : ℝ := v t x / (2 * (t - T₁ + 1))
      have hε_pos : 0 < ε := div_pos hpos (by linarith)
      have hle := hε ε hε_pos t ht x hx
      have hbound : ε * (t - T₁) < v t x := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (t - T₁ + 1))]
        nlinarith
      linarith
    intro ε hε
    let w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ v p.1 p.2 - ε * (p.1 - T₁)
    have hw_cont : ContinuousOn w (Icc T₁ τ ×ˢ K_col) :=
      (hcont.mono (prod_mono (Icc_subset_Icc_right hτ.2.le) le_rfl)).sub
        (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))
    intro t₁ ht₁ x₁ hx₁
    obtain ⟨⟨t_s, x_s⟩, hmem_s, hmax_s⟩ :=
      (isCompact_Icc.prod hK_comp).exists_isMaxOn ⟨(t₁, x₁), ht₁, hx₁⟩ hw_cont
    have ht_s : t_s ∈ Icc T₁ τ := hmem_s.1
    have hx_s : x_s ∈ K_col := hmem_s.2
    have hmax' : ∀ t ∈ Icc T₁ τ, ∀ x ∈ K_col,
        v t x - ε * (t - T₁) ≤ v t_s x_s - ε * (t_s - T₁) :=
      fun t ht x hx ↦ isMaxOn_iff.mp hmax_s (t, x) ⟨ht, hx⟩
    refine (hmax' t₁ ht₁ x₁ hx₁).trans ?_
    -- Boundary case 1: initial time `t_s = T₁`.
    rcases ht_s.1.eq_or_lt with hT_eq | ht_s_gt
    · rw [← hT_eq, sub_self, mul_zero, sub_zero]
      exact hinit x_s hx_s.1 hx_s.2.1 hx_s.2.2.1 hx_s.2.2.2
    have ht_s_Ioo : t_s ∈ Ioo T₁ T₂ := ⟨ht_s_gt, ht_s.2.trans_lt hτ.2⟩
    have ht_s_Icc : t_s ∈ Icc T₁ T₂ := ⟨ht_s.1, ht_s.2.trans hτ.2.le⟩
    -- Boundary case 2: axial caps `axialCoord x_s = a ± R_x`.
    by_cases hcap_s : axialCoord x_s = a - R_x ∨ axialCoord x_s = a + R_x
    · have := hcap t_s ht_s_Icc x_s hx_s.1 hcap_s hx_s.2.2.1 hx_s.2.2.2
      nlinarith [sub_nonneg.mpr ht_s.1]
    have hax_Ioo : axialCoord x_s ∈ Ioo (a - R_x) (a + R_x) := by
      push Not at hcap_s
      exact ⟨lt_of_le_of_ne hx_s.2.1.1 (Ne.symm hcap_s.1), lt_of_le_of_ne hx_s.2.1.2 hcap_s.2⟩
    -- Boundary case 3: inner collar wall `d (cylCrossProj x_s) = δ₀`.
    by_cases hwall_s : d (cylCrossProj x_s) = δ₀
    · have := hwall t_s ht_s_Icc x_s hx_s.1 hx_s.2.1 hx_s.2.2.1 hwall_s
      nlinarith [sub_nonneg.mpr ht_s.1]
    have hd_lt : d (cylCrossProj x_s) < δ₀ := lt_of_le_of_ne hx_s.2.2.2 hwall_s
    -- Boundary case 4: lateral boundary `cylCrossProj x_s ∈ frontier Ω` (impossible by `hlat`).
    by_cases hx_fr : x_s ∈ cylLateralBoundary Ω
    · exfalso
      have hy_fr : cylCrossProj x_s ∈ frontier Ω := (mem_cylLateralBoundary_iff.mp hx_fr).2
      obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt hΩ.isSmoothBoundedDomain hy_fr
      have hlift := hasInwardUnitNormalAt_cylLiftNormal hn_pos hν' (axialCoord x_s)
      rw [cylCoordInsert_cylCrossProj_axialCoord hn_pos] at hlift
      obtain ⟨_, _, ⟨δ₁, hδ₁_pos, hray₁⟩, _⟩ := hasInwardUnitNormalAt_iff.mp hlift
      have hy_th : cylCrossProj x_s ∈ thickening ρ (frontier Ω) :=
        self_subset_thickening hρ _ hy_fr
      have hray_K : ∀ᶠ r in 𝓝[>] (0 : ℝ), x_s + r • cylLiftNormal ν' ∈ K_col := by
        have hcont_ray : ContinuousAt (fun r : ℝ ↦ x_s + r • cylLiftNormal ν') 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ₁ :=
          (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (gt_mem_nhds hδ₁_pos)
        have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
            cylCrossProj (x_s + r • cylLiftNormal ν') ∈ thickening ρ (frontier Ω) :=
          ((continuous_cylCrossProj.continuousAt.comp hcont_ray).tendsto.mono_left
            nhdsWithin_le_nhds).eventually (isOpen_thickening.mem_nhds (by simpa using hy_th))
        have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
            d (cylCrossProj (x_s + r • cylLiftNormal ν')) < δ₀ :=
          ((hd_cont.continuousAt.comp (continuous_cylCrossProj.continuousAt.comp
            hcont_ray)).tendsto.mono_left nhdsWithin_le_nhds).eventually
            (gt_mem_nhds (show d (cylCrossProj (x_s + (0 : ℝ) • cylLiftNormal ν')) < δ₀ by
              simpa [hd_fr0 (cylCrossProj x_s) hy_fr] using hδ₀_pos))
        filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with r hr1 hr2 hr3 hrpos
        refine ⟨subset_closure (hray₁ r ⟨hrpos, hr1⟩), ?_, subset_closure hr2, hr3.le⟩
        rw [axialCoord_add, axialCoord_smul, axialCoord_cylLiftNormal, mul_zero, add_zero]
        exact hx_s.2.1
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hray_K
      have hnorm_le : inner ℝ (gradient (v t_s) x_s) (cylLiftNormal ν') ≤ 0 := by
        refine inner_gradient_nonpos_of_ray_max (hc1 t_s ht_s_Ioo x_s hx_fr hax_Ioo)
          ⟨δ₂, hδ₂_pos, fun r hr ↦ ?_⟩
        have hr_ball : r ∈ Metric.ball (0 : ℝ) δ₂ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2
        have hmemK := hδ₂ ⟨hr_ball, hr.1⟩
        linarith [hmax' t_s ht_s _ hmemK]
      linarith [hlat t_s ht_s_Ioo x_s hx_fr hax_Ioo ν' hν']
    -- Interior point of `K_col` (impossible by `hpde` and `ε > 0`).
    exfalso
    have hx_dom : x_s ∈ cylDomain Ω := by
      have h1 : x_s ∈ closure (cylDomain Ω) \ frontier (cylDomain Ω) :=
        ⟨hx_s.1, by rwa [frontier_cylDomain]⟩
      rwa [closure_sdiff_frontier, (isOpen_cylDomain hΩ.isOpen).interior_eq] at h1
    have hy_th : cylCrossProj x_s ∈ thickening ρ (frontier Ω) := by
      have hy_cl_Ω : cylCrossProj x_s ∈ closure Ω := by
        have hx_s_cl : x_s ∈ closure (cylDomain Ω) := hx_s.1
        rwa [closure_cylDomain hn_pos] at hx_s_cl
      have hy_not_fr_th :
          cylCrossProj x_s ∉ frontier (thickening ρ (frontier Ω)) := fun hfr ↦ by
        linarith [hd_wall (cylCrossProj x_s) ⟨hy_cl_Ω, hfr⟩]
      have h1 : cylCrossProj x_s ∈ closure (thickening ρ (frontier Ω)) \
          frontier (thickening ρ (frontier Ω)) := ⟨hx_s.2.2.1, hy_not_fr_th⟩
      rwa [closure_sdiff_frontier, isOpen_thickening.interior_eq] at h1
    let G_col : Set (EuclideanSpace ℝ (Fin n)) :=
      cylDomain Ω ∩ {x | axialCoord x ∈ Ioo (a - R_x) (a + R_x)} ∩
        {x | cylCrossProj x ∈ thickening ρ (frontier Ω)} ∩ {x | d (cylCrossProj x) < δ₀}
    have hG_open : IsOpen G_col :=
      (((isOpen_cylDomain hΩ.isOpen).inter (isOpen_Ioo.preimage continuous_axialCoord)).inter
        (isOpen_thickening.preimage continuous_cylCrossProj)).inter
        (isOpen_lt (hd_cont.comp continuous_cylCrossProj) continuous_const)
    have hG_sub : G_col ⊆ K_col := fun x hx ↦
      ⟨subset_closure hx.1.1.1, ⟨hx.1.1.2.1.le, hx.1.1.2.2.le⟩,
        subset_closure hx.1.2, hx.2.le⟩
    have hx_G : x_s ∈ G_col := ⟨⟨⟨hx_dom, hax_Ioo⟩, hy_th⟩, hd_lt⟩
    have hloc_x : IsLocalMax (v t_s) x_s :=
      Filter.eventually_of_mem (hG_open.mem_nhds hx_G) fun y hy ↦ by
        linarith [hmax' t_s ht_s y (hG_sub hy)]
    have hlap : Laplacian.laplacian (v t_s) x_s ≤ 0 :=
      TauCeti.laplacian_nonpos_of_isLocalMax (hc2 t_s ht_s_Ioo x_s hx_dom hax_Ioo hy_th hd_lt)
        hloc_x
    have hdt_v : DifferentiableAt ℝ (fun s ↦ v s x_s) t_s :=
      hdt t_s ht_s_Ioo x_s hx_dom hax_Ioo hy_th hd_lt
    have hg_deriv : HasDerivAt (fun s ↦ v s x_s - ε * (s - T₁))
        (deriv (fun s ↦ v s x_s) t_s - ε) t_s := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ε * (s - T₁)) ε t_s := by
        simpa using ((hasDerivAt_id t_s).sub_const T₁).const_mul ε
      exact hdt_v.hasDerivAt.sub hlin
    have hdt_ge : 0 ≤ deriv (fun s ↦ v s x_s) t_s - ε := by
      rw [← hg_deriv.deriv]
      exact deriv_nonneg_of_left_max ht_s_gt hg_deriv.differentiableAt fun s hs ↦
        hmax' s ⟨hs.1, hs.2.trans ht_s.2⟩ x_s hx_s
    linarith [hpde t_s ht_s_Ioo x_s hx_dom hax_Ioo hy_th hd_lt]
  -- Step 2: extend by continuity to `t = T₂`.
  intro t ht x hx hax hth hd
  have hxK : x ∈ K_col := ⟨hx, hax, hth, hd⟩
  rcases ht.2.lt_or_eq with ht_lt | ht_eq
  · rcases ht.1.eq_or_lt with rfl | ht_gt
    · exact hinit x hx hax hth hd
    · exact hlt_top ((t + T₂) / 2) ⟨by linarith, by linarith⟩ t ⟨ht.1, by linarith⟩ x hxK
  · rw [ht_eq]
    have hcw : ContinuousWithinAt (fun s ↦ v s x) (Ico T₁ T₂) T₂ :=
      ((hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hxK⟩) T₂
        ⟨hT_lt.le, le_rfl⟩).mono Ico_subset_Icc_self
    refine hcw.closure_le (by rw [closure_Ico hT_lt.ne]; exact ⟨hT_lt.le, le_rfl⟩)
      continuousWithinAt_const fun s hs ↦ ?_
    rcases hs.1.eq_or_lt with rfl | hs_gt
    · exact hinit x hx hax hth hd
    · exact hlt_top ((s + T₂) / 2) ⟨by linarith [hs.2], by linarith [hs.2]⟩ s
        ⟨hs.1, by linarith [hs.2]⟩ x hxK

end CylindricalComparison

end TauCeti.PDE

end
