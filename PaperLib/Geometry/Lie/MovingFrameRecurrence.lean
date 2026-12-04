/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.MovingFrame
public import PaperLib.Geometry.Lie.SecondKindCoordinates

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice

/-!
# Moving Frame Maurer--Cartan Recurrence, Reconstruction, and Concrete Witnesses

Differential recurrence formulas and reconstruction equations for equivariant moving frames on
finite-dimensional smooth real Lie groups `G` acting smoothly on finite-dimensional smooth real
manifolds `M`, complementing `PaperLib.Geometry.Lie.MovingFrame`:

1. **Right Maurer--Cartan pullback and differential recurrence**:
   `LieGroup.rightMaurerCartanPullback`, `LieGroup.invariantize_mfderiv_recurrence`,
   `LieGroup.invariantize_mfderiv_recurrence_basis`, and
   `LieGroup.invariantize_hasDerivAt_curve_recurrence`.
2. **Left logarithmic derivative and curve reconstruction**:
   `LieGroup.leftLogDeriv`, `LieGroup.mulInvariantVectorField_leftLogDeriv`,
   `LieGroup.leftLogDeriv_inv_eq_neg_rightLogDeriv`, and
   `LieGroup.hasMFDerivAt_inv_curve_rightLogDeriv`.
3. **Nontrivial concrete witnesses**:
   Additive translation of `Multiplicative ℝ` on `ℝ` (free, regular, global moving frame) and
   multiplicative scaling of `ℝˣ` on `ℝ` (free on `{x ≠ 0}`, non-locally-free at `0`).

## Main declarations

* `LieGroup.rightMaurerCartanPullback`, `LieGroup.invariantize_mfderiv_recurrence`,
  `LieGroup.invariantize_mfderiv_recurrence_basis`,
  `LieGroup.invariantize_hasDerivAt_curve_recurrence`
* `LieGroup.leftLogDeriv`, `LieGroup.mulInvariantVectorField_leftLogDeriv`,
  `LieGroup.leftLogDeriv_inv_eq_neg_rightLogDeriv`,
  `LieGroup.hasMFDerivAt_inv_curve_rightLogDeriv`
* `LieGroup.translationMovingFrame_witness`, `LieGroup.unitsScaling_not_isLocallyFreeOn_zero`
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff LieGroup Manifold

namespace LieGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Right Maurer--Cartan Pullback and Differential Recurrence -/

section MovingFrameRecurrence

/-- Right Maurer--Cartan pullback `ν = dρ · ρ⁻¹` at `z₀ : M` as a continuous linear map
`T_{z₀} M →L[ℝ] 𝔤`. -/
@[expose] def rightMaurerCartanPullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    (ρ : M → G) (z₀ : M) :
    TangentSpace I' z₀ →L[ℝ] GroupLieAlgebra I G :=
  mfderiv I' I (fun z ↦ ρ z * (ρ z₀)⁻¹) z₀

/-- Defining formula for `LieGroup.rightMaurerCartanPullback`. -/
theorem rightMaurerCartanPullback_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    (ρ : M → G) (z₀ : M) :
    rightMaurerCartanPullback I I' ρ z₀ =
      mfderiv I' I (fun z ↦ ρ z * (ρ z₀)⁻¹) z₀ :=
  rfl

/-- Evaluation rule for `LieGroup.rightMaurerCartanPullback`. -/
@[simp]
theorem rightMaurerCartanPullback_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    (ρ : M → G) (z₀ : M) (v : TangentSpace I' z₀) :
    rightMaurerCartanPullback I I' ρ z₀ v =
      mfderiv I' I (fun z ↦ ρ z * (ρ z₀)⁻¹) z₀ v :=
  rfl

/-- **Universal moving-frame differential recurrence relation**: for any smooth moving frame map
`ρ : M → G` differentiable at `z₀` and any `F : M → P` differentiable at `ρ z₀ • z₀`, the
differential of the invariantization `ι(F)(z) = F(ρ(z) • z)` splits into the pullback of `dF`
along the fixed transformation `ρ(z₀) • ·` plus the infinitesimal Lie derivative along the
right Maurer--Cartan pullback `ν_{z₀}(v)`. -/
theorem invariantize_mfderiv_recurrence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    {ρ : M → G} {F : M → P} {z₀ : M}
    (hρ : MDifferentiableAt I' I ρ z₀)
    (hF : MDifferentiableAt I' I'' F (ρ z₀ • z₀))
    (v : TangentSpace I' z₀) :
    mfderiv I' I'' (invariantize ρ F) z₀ v =
      mfderiv I' I'' (fun z ↦ F (ρ z₀ • z)) z₀ v +
        mfderiv I' I'' F (ρ z₀ • z₀)
          (fundamentalVectorField I' (rightMaurerCartanPullback I I' ρ z₀ v) (ρ z₀ • z₀)) := by
  let g₀ := ρ z₀
  let ψ : M → G × M := fun z ↦ (ρ z * g₀⁻¹, g₀ • z)
  let Φ_act : G × M → M := fun p ↦ p.1 • p.2
  have hψ₁ : MDifferentiableAt I' I (fun z ↦ ρ z * g₀⁻¹) z₀ :=
    ((contMDiff_mul_right (I := I) (n := ∞) (a := g₀⁻¹)).mdifferentiable (by simp) g₀).comp
      z₀ hρ
  have hψ₂ : MDifferentiableAt I' I' (fun z ↦ g₀ • z) z₀ :=
    ((ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).mdifferentiable
      (by simp) (g₀, z₀)).comp z₀ ((mdifferentiableAt_const (c := g₀)).prodMk mdifferentiableAt_id)
  have hψ : MDifferentiableAt I' (I.prod I') ψ z₀ := hψ₁.prodMk hψ₂
  have hψ₀ : ψ z₀ = (1, g₀ • z₀) := Prod.ext (mul_inv_cancel g₀) rfl
  have hΦ_act1 : MDifferentiableAt (I.prod I') I' Φ_act (1, g₀ • z₀) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).mdifferentiable
      (by simp) (1, g₀ • z₀)
  have hΦ_act : MDifferentiableAt (I.prod I') I' Φ_act (ψ z₀) := by rw [hψ₀]; exact hΦ_act1
  have hΦ_ψ : HasMFDerivAt I' I' (Φ_act ∘ ψ) z₀
      ((mfderiv (I.prod I') I' Φ_act (ψ z₀)).comp (mfderiv I' (I.prod I') ψ z₀)) :=
    hΦ_act.hasMFDerivAt.comp z₀ hψ.hasMFDerivAt
  have hcomp_ev : (fun z ↦ ρ z • z) =ᶠ[𝓝 z₀] Φ_act ∘ ψ :=
    Eventually.of_forall fun z ↦ by
      dsimp only [Function.comp_apply, Φ_act, ψ]
      rw [← mul_smul, inv_mul_cancel_right]
  have hρ_smul_has := hΦ_ψ.congr_of_eventuallyEq hcomp_ev
  have hF_full := hF.hasMFDerivAt.comp (f := fun z ↦ ρ z • z) z₀ hρ_smul_has
  have hψ_deriv : mfderiv I' (I.prod I') ψ z₀ v =
      (rightMaurerCartanPullback I I' ρ z₀ v, mfderiv I' I' (fun z ↦ g₀ • z) z₀ v) := by
    have hp := (hψ₁.hasMFDerivAt.prodMk hψ₂.hasMFDerivAt).mfderiv
    exact DFunLike.congr_fun hp v
  have hΦ_deriv : ∀ u : G × M, u = (1, g₀ • z₀) →
      ∀ (ξ : GroupLieAlgebra I G) (w : TangentSpace I' (g₀ • z₀)),
        mfderiv (I.prod I') I' Φ_act u (ξ, w) =
          fundamentalVectorField I' ξ (g₀ • z₀) + w := by
    rintro u rfl ξ w
    have hslice := TauCeti.mfderiv_smul_slice_apply (I := I) (J := I') (I' := I') (G := G)
      (σ := id) (s₀ := g₀ • z₀) mdifferentiableAt_id ξ w
    simpa [Φ_act] using hslice
  have hΦ_ψ_v : mfderiv I' I' (Φ_act ∘ ψ) z₀ v =
      fundamentalVectorField I' (rightMaurerCartanPullback I I' ρ z₀ v) (g₀ • z₀) +
        mfderiv I' I' (fun z ↦ g₀ • z) z₀ v := by
    rw [mfderiv_comp_apply_of_eq z₀ hΦ_act1 hψ hψ₀ v]
    have harg : mfderiv (I.prod I') I' Φ_act (1, g₀ • z₀) (mfderiv I' (I.prod I') ψ z₀ v) =
        mfderiv (I.prod I') I' Φ_act (1, g₀ • z₀)
          (rightMaurerCartanPullback I I' ρ z₀ v, mfderiv I' I' (fun z ↦ g₀ • z) z₀ v) :=
      congrArg (mfderiv (I.prod I') I' Φ_act (1, g₀ • z₀)) hψ_deriv
    exact harg.trans (hΦ_deriv (1, g₀ • z₀) rfl _ _)
  have hcast_heq : ∀ {y₁ y₂ : M} (h : y₁ = y₂) {v₁ : TangentSpace I' y₁}
      {v₂ : TangentSpace I' y₂}, HEq v₁ v₂ →
      (tangentSpaceCast I' y₁ y₂ : TangentSpace I' y₁ →L[ℝ] TangentSpace I' y₂) v₁ = v₂ := by
    rintro y₁ _ rfl v₁ v₂ h; cases h; rfl
  have h_eq1 : (Φ_act ∘ ψ) z₀ = g₀ • z₀ := by
    dsimp only [Function.comp_apply, Φ_act, ψ]
    rw [← mul_smul, inv_mul_cancel_right]
  have hfull_eq := DFunLike.congr_fun hF_full.mfderiv v
  rw [invariantize_def]
  change mfderiv I' I'' (F ∘ fun z ↦ ρ z • z) z₀ v = _
  rw [hfull_eq]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← mfderiv_comp_apply z₀ hΦ_act hψ v, hcast_heq h_eq1 (heq_of_eq hΦ_ψ_v), map_add,
    ← mfderiv_comp_apply z₀ hF hψ₂ v, add_comm]
  rfl

/-- **Basis-expanded recurrence relation**: expanding the right Maurer--Cartan pullback `ν` in
a basis `B` of the Lie algebra `𝔤` expresses `d(ι F)` in the moving-frame form
`ι(dF) + ∑ i, ν^i · ι(v_i(F))`. -/
theorem invariantize_mfderiv_recurrence_basis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ (GroupLieAlgebra I G))
    {ρ : M → G} {F : M → P} {z₀ : M}
    (hρ : MDifferentiableAt I' I ρ z₀)
    (hF : MDifferentiableAt I' I'' F (ρ z₀ • z₀))
    (v : TangentSpace I' z₀) :
    mfderiv I' I'' (invariantize ρ F) z₀ v =
      mfderiv I' I'' (fun z ↦ F (ρ z₀ • z)) z₀ v +
        ∑ i : ι, (B.repr (rightMaurerCartanPullback I I' ρ z₀ v)) i •
          mfderiv I' I'' F (ρ z₀ • z₀) (fundamentalVectorField I' (B i) (ρ z₀ • z₀)) := by
  rw [invariantize_mfderiv_recurrence hρ hF v]
  congr 1
  have hlin : ∀ (s : Finset ι) (c : ι → ℝ),
      fundamentalVectorField I' (∑ i ∈ s, c i • B i) (ρ z₀ • z₀) =
        ∑ i ∈ s, c i • fundamentalVectorField I' (B i) (ρ z₀ • z₀) := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty =>
        simp [fundamentalVectorField_zero]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, fundamentalVectorField_add, Pi.add_apply,
          fundamentalVectorField_smul, Pi.smul_apply, ih, Finset.sum_insert ha]
  have hsum := (B.sum_repr (rightMaurerCartanPullback I I' ρ z₀ v)).symm
  conv_lhs => rw [hsum, hlin, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

/-- **Curve differential recurrence relation**: along any differentiable curve `γ : ℝ → M` with
`ρ ∘ γ` differentiable at `t₀`, `d/dt [ι(F)(γ(t))]` equals the horizontal invariantized
derivative plus the Maurer--Cartan Lie derivative along `rightLogDeriv (ρ ∘ γ) t₀`. -/
theorem invariantize_hasDerivAt_curve_recurrence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ρ : M → G} {F : M → P} {γ : ℝ → M} {t₀ : ℝ}
    (hρ : MDifferentiableAt 𝓘(ℝ, ℝ) I (ρ ∘ γ) t₀)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ t₀)
    (hF : MDifferentiableAt I' 𝓘(ℝ, P) F (ρ (γ t₀) • γ t₀)) :
    HasDerivAt (fun s : ℝ ↦ invariantize ρ F (γ s))
      (mfderiv I' 𝓘(ℝ, P) (fun z ↦ F (ρ (γ t₀) • z)) (γ t₀)
          (mfderiv 𝓘(ℝ, ℝ) I' γ t₀ ((NormedSpace.fromTangentSpace t₀).symm (1 : ℝ))) +
        mfderiv I' 𝓘(ℝ, P) F (ρ (γ t₀) • γ t₀)
          (fundamentalVectorField I' (rightLogDeriv (I := I) (ρ ∘ γ) t₀)
            (ρ (γ t₀) • γ t₀))) t₀ := by
  let g₀ := ρ (γ t₀)
  let e₁ : TangentSpace 𝓘(ℝ, ℝ) t₀ := (NormedSpace.fromTangentSpace t₀).symm (1 : ℝ)
  let ψ : ℝ → G × M := fun s ↦ (ρ (γ s) * g₀⁻¹, g₀ • γ s)
  let Φ_act : G × M → M := fun p ↦ p.1 • p.2
  have hψ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ ρ (γ s) * g₀⁻¹) t₀ :=
    ((contMDiff_mul_right (I := I) (n := ∞) (a := g₀⁻¹)).mdifferentiable (by simp) g₀).comp
      t₀ hρ
  have hsmul_g₀ : MDifferentiableAt I' I' (fun z ↦ g₀ • z) (γ t₀) :=
    ((ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).mdifferentiable
      (by simp) (g₀, γ t₀)).comp (γ t₀) ((mdifferentiableAt_const (c := g₀)).prodMk
        mdifferentiableAt_id)
  have hψ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I' (fun s ↦ g₀ • γ s) t₀ := hsmul_g₀.comp t₀ hγ
  have hψ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod I') ψ t₀ := hψ₁.prodMk hψ₂
  have hψ₀ : ψ t₀ = (1, g₀ • γ t₀) := Prod.ext (mul_inv_cancel g₀) rfl
  have hΦ_act1 : MDifferentiableAt (I.prod I') I' Φ_act (1, g₀ • γ t₀) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).mdifferentiable
      (by simp) (1, g₀ • γ t₀)
  have hΦ_act : MDifferentiableAt (I.prod I') I' Φ_act (ψ t₀) := by rw [hψ₀]; exact hΦ_act1
  have h_act_ψ : HasMFDerivAt 𝓘(ℝ, ℝ) I' (Φ_act ∘ ψ) t₀
      ((mfderiv (I.prod I') I' Φ_act (ψ t₀)).comp (mfderiv 𝓘(ℝ, ℝ) (I.prod I') ψ t₀)) :=
    hΦ_act.hasMFDerivAt.comp t₀ hψ.hasMFDerivAt
  have hcomp_ev : (fun s ↦ ρ (γ s) • γ s) =ᶠ[𝓝 t₀] Φ_act ∘ ψ :=
    Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply, Φ_act, ψ]
      rw [← mul_smul, inv_mul_cancel_right]
  have h_smul_γ := h_act_ψ.congr_of_eventuallyEq hcomp_ev
  have h_full_ev : (fun s ↦ invariantize ρ F (γ s)) =ᶠ[𝓝 t₀] F ∘ (fun s ↦ ρ (γ s) • γ s) :=
    Eventually.of_forall fun s ↦ by simp [invariantize_apply]
  have h_full := (hF.hasMFDerivAt.comp t₀ h_smul_γ).congr_of_eventuallyEq h_full_ev
  have hψ_e₁ : mfderiv 𝓘(ℝ, ℝ) (I.prod I') ψ t₀ e₁ =
      (rightLogDeriv (I := I) (ρ ∘ γ) t₀,
        mfderiv I' I' (fun z ↦ g₀ • z) (γ t₀) (mfderiv 𝓘(ℝ, ℝ) I' γ t₀ e₁)) := by
    have hp := DFunLike.congr_fun ((hψ₁.hasMFDerivAt.prodMk hψ₂.hasMFDerivAt).mfderiv) e₁
    rw [hp]
    refine Prod.ext ?_ ?_
    · change mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ ρ (γ s) * g₀⁻¹) t₀ e₁ = _
      have hm := mfderiv_comp_apply t₀
        ((contMDiff_mul_right (I := I) (n := ∞) (a := g₀⁻¹)).mdifferentiableAt (by simp)) hρ e₁
      change mfderiv 𝓘(ℝ, ℝ) I ((fun x : G ↦ x * g₀⁻¹) ∘ (ρ ∘ γ)) t₀ e₁ = _
      rw [hm]
      rfl
    · exact mfderiv_comp_apply t₀ hsmul_g₀ hγ e₁
  have hΦ_deriv : ∀ u : G × M, u = (1, g₀ • γ t₀) →
      ∀ (ξ : GroupLieAlgebra I G) (w : TangentSpace I' (g₀ • γ t₀)),
        mfderiv (I.prod I') I' Φ_act u (ξ, w) =
          fundamentalVectorField I' ξ (g₀ • γ t₀) + w := by
    rintro u rfl ξ w
    simpa [Φ_act] using TauCeti.mfderiv_smul_slice_apply (I := I) (J := I') (I' := I') (G := G)
      (σ := id) (s₀ := g₀ • γ t₀) mdifferentiableAt_id ξ w
  have hΦ_ψ_e₁ : mfderiv 𝓘(ℝ, ℝ) I' (Φ_act ∘ ψ) t₀ e₁ =
      fundamentalVectorField I' (rightLogDeriv (I := I) (ρ ∘ γ) t₀) (g₀ • γ t₀) +
        mfderiv I' I' (fun z ↦ g₀ • z) (γ t₀) (mfderiv 𝓘(ℝ, ℝ) I' γ t₀ e₁) := by
    rw [mfderiv_comp_apply_of_eq t₀ hΦ_act1 hψ hψ₀ e₁]
    have hψ_e₁ : mfderiv 𝓘(ℝ, ℝ) (I.prod I') ψ t₀ e₁ =
        (rightLogDeriv (I := I) (ρ ∘ γ) t₀,
          mfderiv I' I' (fun z ↦ g₀ • z) (γ t₀) (mfderiv 𝓘(ℝ, ℝ) I' γ t₀ e₁)) := by
      have hp := DFunLike.congr_fun ((hψ₁.hasMFDerivAt.prodMk hψ₂.hasMFDerivAt).mfderiv) e₁
      rw [hp]
      refine Prod.ext ?_ ?_
      · change mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ ρ (γ s) * g₀⁻¹) t₀ e₁ = _
        have hm := mfderiv_comp_apply t₀
          ((contMDiff_mul_right (I := I) (n := ∞) (a := g₀⁻¹)).mdifferentiableAt (by simp)) hρ e₁
        change mfderiv 𝓘(ℝ, ℝ) I ((fun x : G ↦ x * g₀⁻¹) ∘ (ρ ∘ γ)) t₀ e₁ = _
        rw [hm]
        rfl
      · exact mfderiv_comp_apply t₀ hsmul_g₀ hγ e₁
    have harg : mfderiv (I.prod I') I' Φ_act (1, g₀ • γ t₀)
        (mfderiv 𝓘(ℝ, ℝ) (I.prod I') ψ t₀ e₁) =
        mfderiv (I.prod I') I' Φ_act (1, g₀ • γ t₀)
          (rightLogDeriv (I := I) (ρ ∘ γ) t₀,
            mfderiv I' I' (fun z ↦ g₀ • z) (γ t₀) (mfderiv 𝓘(ℝ, ℝ) I' γ t₀ e₁)) :=
      congrArg (mfderiv (I.prod I') I' Φ_act (1, g₀ • γ t₀)) hψ_e₁
    exact harg.trans (hΦ_deriv (1, g₀ • γ t₀) rfl _ _)
  have hderiv_val : NormedSpace.fromTangentSpace (invariantize ρ F (γ t₀))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) (fun s ↦ invariantize ρ F (γ s)) t₀ e₁) =
      NormedSpace.fromTangentSpace (F (g₀ • γ t₀))
        (mfderiv I' 𝓘(ℝ, P) (fun z ↦ F (g₀ • z)) (γ t₀) (mfderiv 𝓘(ℝ, ℝ) I' γ t₀ e₁) +
          mfderiv I' 𝓘(ℝ, P) F (g₀ • γ t₀)
            (fundamentalVectorField I' (rightLogDeriv (I := I) (ρ ∘ γ) t₀) (g₀ • γ t₀))) := by
    have h₁ := DFunLike.congr_fun h_full.mfderiv e₁
    have hcast_heq : ∀ {y₁ y₂ : M} (h : y₁ = y₂) {v₁ : TangentSpace I' y₁}
        {v₂ : TangentSpace I' y₂}, HEq v₁ v₂ →
        tangentSpaceCast I' y₁ y₂ v₁ = v₂ := by
      rintro y₁ _ rfl v₁ v₂ h; cases h; rfl
    have hcastP : ∀ y₁ y₂ : P, (h : y₁ = y₂) →
        ∀ v : TangentSpace 𝓘(ℝ, P) y₁,
          NormedSpace.fromTangentSpace y₂ (tangentSpaceCast 𝓘(ℝ, P) y₁ y₂ v) =
            NormedSpace.fromTangentSpace y₁ v := by
      rintro y₁ _ rfl v; rfl
    have h_eq1 : (Φ_act ∘ ψ) t₀ = g₀ • γ t₀ := by
      dsimp only [Function.comp_apply, Φ_act, ψ]
      rw [← mul_smul, inv_mul_cancel_right]
    have h_eq2 : F (g₀ • γ t₀) = invariantize ρ F (γ t₀) := rfl
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) (fun s ↦ invariantize ρ F (γ s)) t₀ e₁ = _ at h₁
    rw [h₁]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← mfderiv_comp_apply t₀ hΦ_act hψ e₁]
    change NormedSpace.fromTangentSpace (invariantize ρ F (γ t₀))
        (tangentSpaceCast 𝓘(ℝ, P) (F (g₀ • γ t₀)) (invariantize ρ F (γ t₀))
          (mfderiv I' 𝓘(ℝ, P) F (g₀ • γ t₀)
            (tangentSpaceCast I' ((Φ_act ∘ ψ) t₀) (g₀ • γ t₀)
              (mfderiv 𝓘(ℝ, ℝ) I' (Φ_act ∘ ψ) t₀ e₁)))) = _
    rw [hcastP (F (g₀ • γ t₀)) (invariantize ρ F (γ t₀)) h_eq2,
      hcast_heq h_eq1 (heq_of_eq hΦ_ψ_e₁), map_add,
      ← mfderiv_comp_apply (γ t₀) hF hsmul_g₀ _, add_comm]
    rfl
  let L : ℝ →L[ℝ] P :=
    (NormedSpace.fromTangentSpace (invariantize ρ F (γ t₀))).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) (fun s ↦ invariantize ρ F (γ s)) t₀).comp
        (NormedSpace.fromTangentSpace t₀).symm.toContinuousLinearMap)
  have hL : HasFDerivAt (fun s : ℝ ↦ invariantize ρ F (γ s)) L t₀ := by
    have hf := h_full.hasFDerivAt
    rw [← h_full.mfderiv] at hf
    exact hf
  refine hL.hasDerivAt.congr_deriv ?_
  change NormedSpace.fromTangentSpace (invariantize ρ F (γ t₀))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) (fun s ↦ invariantize ρ F (γ s)) t₀ e₁) = _
  rw [hderiv_val, NormedSpace.fromTangentSpace_apply]

end MovingFrameRecurrence

/-! ### 2. Left Logarithmic Derivative and Curve Reconstruction -/

section MovingFrameReconstruction

/-- The left logarithmic derivative `δ^L(g)_t = d(L_{g(t)⁻¹})_{g(t)}(g'(t)) ∈ GroupLieAlgebra I G`
of a curve `g : ℝ → G` at `t : ℝ`. -/
@[expose] def leftLogDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (g : ℝ → G) (t : ℝ) : GroupLieAlgebra I G :=
  mfderiv I I (fun x : G ↦ (g t)⁻¹ * x) (g t)
    (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)))

/-- Defining formula for `LieGroup.leftLogDeriv`. -/
theorem leftLogDeriv_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (g : ℝ → G) (t : ℝ) :
    leftLogDeriv I g t =
      mfderiv I I (fun x : G ↦ (g t)⁻¹ * x) (g t)
        (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))) :=
  rfl

/-- Evaluation rule for `LieGroup.leftLogDeriv`. -/
theorem leftLogDeriv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (g : ℝ → G) (t : ℝ) :
    leftLogDeriv I g t =
      mfderiv I I (fun x : G ↦ (g t)⁻¹ * x) (g t)
        (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))) :=
  rfl

/-- Recovering a curve's velocity from its left logarithmic derivative:
`g'(t) = d(L_{g(t)})_1(δ^L(g)_t)`. -/
theorem mulInvariantVectorField_leftLogDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (g : ℝ → G) (t : ℝ) :
    mulInvariantVectorField (I := I) (leftLogDeriv I g t) (g t) =
      mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)) := by
  rw [GroupLieAlgebra.mulInvariantVectorField_apply, leftLogDeriv_apply]
  have hid : ((fun x : G ↦ g t * x) ∘ fun x : G ↦ (g t)⁻¹ * x) = id :=
    funext fun x ↦ by simp
  have hm := mfderiv_comp_apply_of_eq (g t)
    ((contMDiff_mul_left (I := I) (n := ∞) (a := g t)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞) (a := (g t)⁻¹)).mdifferentiableAt (by simp))
    (inv_mul_cancel (g t))
    (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)))
  rw [← hm, hid, mfderiv_id, ContinuousLinearMap.id_apply]

/-- **Reconstruction equation in Lie-group form**: for any differentiable moving frame curve
`g : ℝ → G`, the left logarithmic derivative of `g⁻¹` equals minus the right logarithmic
derivative of `g`: `δ^L(g⁻¹)_t = -δ^R(g)_t` (corresponding to `dρ̄ = -ρ̄ ν`). -/
theorem leftLogDeriv_inv_eq_neg_rightLogDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {g : ℝ → G} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) :
    leftLogDeriv I (fun s ↦ (g s)⁻¹) t = -rightLogDeriv (I := I) g t := by
  have hinv_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ (g s)⁻¹) t :=
    ((_root_.contMDiff_inv I ∞).mdifferentiableAt (x := g t) (by simp)).comp t hg
  have hcomp_id : (fun x : G ↦ g t * x) =
      TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) (g t) ∘ (fun x : G ↦ x * g t) :=
    funext fun x ↦ by simp [TauCeti.Lie.conjDiffeomorph_apply, mul_assoc]
  have hC : MDiffAt (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) (g t)) 1 :=
    ((TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) (g t)).contMDiff.mdifferentiable
      (by simp)) 1
  have hL : leftLogDeriv I (fun s ↦ (g s)⁻¹) t =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (g t)
        (rightLogDeriv (I := I) (fun s ↦ (g s)⁻¹) t) := by
    rw [leftLogDeriv_apply, inv_inv]
    have hm := mfderiv_comp_apply_of_eq (g t)⁻¹ hC
      ((contMDiff_mul_right (I := I) (n := ∞) (a := g t)).mdifferentiableAt (by simp))
      (inv_mul_cancel (g t))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (g s)⁻¹) t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)))
    rw [← hcomp_id] at hm
    rw [hm, TauCeti.Lie.adjointContinuousLinearMap_apply, rightLogDeriv_apply, inv_inv]
  rw [hL, rightLogDeriv_inv hg, map_neg, neg_inj, ← ContinuousLinearMap.comp_apply,
    ← TauCeti.Lie.adjointContinuousLinearMap_mul, mul_inv_cancel,
    TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

/-- Tangent-velocity reconstruction formula: for a differentiable curve `g : ℝ → G`,
`d(g⁻¹)_t(1) = -dL_{g(t)⁻¹}(δ^R(g)_t)`. -/
theorem hasMFDerivAt_inv_curve_rightLogDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {g : ℝ → G} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ (g s)⁻¹) t
      ((NormedSpace.fromTangentSpace t).toContinuousLinearMap.smulRight
        (-mulInvariantVectorField (I := I) (rightLogDeriv (I := I) g t) (g t)⁻¹)) := by
  have hinv_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ (g s)⁻¹) t :=
    ((_root_.contMDiff_inv I ∞).mdifferentiableAt (x := g t) (by simp)).comp t hg
  refine hinv_diff.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun s ↦ ?_)
  have hs : s = (NormedSpace.fromTangentSpace t s) •
      (NormedSpace.fromTangentSpace t).symm (1 : ℝ) := by
    apply (NormedSpace.fromTangentSpace t).injective; simp
  conv_lhs => rw [hs, map_smul]
  rw [← mulInvariantVectorField_leftLogDeriv (fun r ↦ (g r)⁻¹) t,
    leftLogDeriv_inv_eq_neg_rightLogDeriv hg,
    show -rightLogDeriv (I := I) g t = (-1 : ℝ) • rightLogDeriv (I := I) g t from
      (neg_one_smul ℝ _).symm,
    mulInvariantVectorField_smul]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe,
    Pi.smul_apply, neg_smul, one_smul]

end MovingFrameReconstruction

/-! ### 3. Nontrivial Concrete Witnesses -/

section MovingFrameWitnesses

/-- **Positive concrete witness (translation on `ℝ`)**: the additive translation action of
`Multiplicative ℝ` on `ℝ` is free and regular everywhere, `{0}` is a smooth regular cross-section,
and `ρ(x) = Multiplicative.ofAdd (-x)` is a global smooth equivariant right moving frame. -/
theorem translationMovingFrame_witness :
    let e : Multiplicative ℝ ≃ₜ ℝ :=
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := toAdd_ofAdd, right_inv := ofAdd_toAdd,
        continuous_toFun := continuous_id, continuous_invFun := continuous_id }
    let _ : ChartedSpace ℝ (Multiplicative ℝ) := e.isOpenEmbedding.singletonChartedSpace
    let _ : IsManifold 𝓘(ℝ) ∞ (Multiplicative ℝ) := e.isOpenEmbedding.isManifold_singleton
    let he_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (e : Multiplicative ℝ → ℝ) := by
      rw [contMDiff_iff]
      refine ⟨e.continuous, fun x y ↦ contDiffOn_id.congr fun z _ ↦ ?_⟩
      exact e.isOpenEmbedding.toOpenPartialHomeomorph_right_inv (e : Multiplicative ℝ → ℝ)
        (Set.mem_range.mpr ⟨e.symm z, e.apply_symm_apply z⟩)
    let hesymm_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (e.symm : ℝ → Multiplicative ℝ) := by
      rw [contMDiff_iff]
      refine ⟨e.symm.continuous, fun x y ↦ contDiffOn_id.congr fun z _ ↦ ?_⟩
      change (e.isOpenEmbedding.toOpenPartialHomeomorph) (e.symm z) = z
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
      exact e.apply_symm_apply z
    let _ : ContMDiffMul 𝓘(ℝ) ∞ (Multiplicative ℝ) :=
      ⟨hesymm_smooth.comp ((he_smooth.comp contMDiff_fst).add (he_smooth.comp contMDiff_snd))⟩
    let _ : LieGroup 𝓘(ℝ) ∞ (Multiplicative ℝ) :=
      LieGroup.mk (hesymm_smooth.comp he_smooth.neg)
    let _ : ContMDiffSMul 𝓘(ℝ) 𝓘(ℝ) ∞ (Multiplicative ℝ) ℝ :=
      ⟨(he_smooth.comp contMDiff_fst).add contMDiff_snd⟩
    let ρ : ℝ → Multiplicative ℝ := fun x ↦ Multiplicative.ofAdd (-x)
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ρ ∧
      IsInvariantRightMovingFrameOn Set.univ ρ ∧
      IsRegularCrossSectionOn (G := Multiplicative ℝ) Set.univ ({0} : Set ℝ) ∧
      IsSmoothCrossSectionOn 𝓘(ℝ) (Multiplicative ℝ) 𝓘(ℝ) Set.univ ({0} : Set ℝ) ∧
      IsRegularActionOn 𝓘(ℝ) (Multiplicative ℝ) 𝓘(ℝ) (Set.univ : Set ℝ) ∧
      ∀ x : ℝ, ρ x • x ∈ ({0} : Set ℝ) := by
  let e : Multiplicative ℝ ≃ₜ ℝ :=
    { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
      left_inv := toAdd_ofAdd, right_inv := ofAdd_toAdd,
      continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  let _ : ChartedSpace ℝ (Multiplicative ℝ) := e.isOpenEmbedding.singletonChartedSpace
  let _ : IsManifold 𝓘(ℝ) ∞ (Multiplicative ℝ) := e.isOpenEmbedding.isManifold_singleton
  let he_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (e : Multiplicative ℝ → ℝ) := by
    rw [contMDiff_iff]
    refine ⟨e.continuous, fun x y ↦ contDiffOn_id.congr fun z _ ↦ ?_⟩
    exact e.isOpenEmbedding.toOpenPartialHomeomorph_right_inv (e : Multiplicative ℝ → ℝ)
      (Set.mem_range.mpr ⟨e.symm z, e.apply_symm_apply z⟩)
  let hesymm_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (e.symm : ℝ → Multiplicative ℝ) := by
    rw [contMDiff_iff]
    refine ⟨e.symm.continuous, fun x y ↦ contDiffOn_id.congr fun z _ ↦ ?_⟩
    change (e.isOpenEmbedding.toOpenPartialHomeomorph) (e.symm z) = z
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact e.apply_symm_apply z
  let _ : ContMDiffMul 𝓘(ℝ) ∞ (Multiplicative ℝ) :=
    ⟨hesymm_smooth.comp ((he_smooth.comp contMDiff_fst).add (he_smooth.comp contMDiff_snd))⟩
  let _ : LieGroup 𝓘(ℝ) ∞ (Multiplicative ℝ) :=
    LieGroup.mk (hesymm_smooth.comp he_smooth.neg)
  let _ : ContMDiffSMul 𝓘(ℝ) 𝓘(ℝ) ∞ (Multiplicative ℝ) ℝ :=
    ⟨(he_smooth.comp contMDiff_fst).add contMDiff_snd⟩
  let ρ : ℝ → Multiplicative ℝ := fun x ↦ Multiplicative.ofAdd (-x)
  have hρ_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ρ := hesymm_smooth.comp contMDiff_id.neg
  have hρ_inv : IsInvariantRightMovingFrameOn Set.univ ρ :=
    ⟨fun _ _ _ ↦ trivial, fun z _ g ↦ by
      change (-((g.toAdd) + z) : ℝ) = -z + (-g.toAdd)
      ring⟩
  have hK_reg : IsRegularCrossSectionOn (G := Multiplicative ℝ) Set.univ ({0} : Set ℝ) := by
    refine ⟨fun _ _ _ ↦ trivial, fun z _ ↦ ⟨ρ z, ?_, fun g hg ↦ ?_⟩⟩
    · change (-z : ℝ) + z = 0; ring
    · have hg0 : g.toAdd + z = 0 := hg
      change g = ρ z
      apply Multiplicative.toAdd.injective
      dsimp only [ρ]
      rw [toAdd_ofAdd]
      linarith
  have hK_smooth : IsSmoothCrossSectionOn 𝓘(ℝ) (Multiplicative ℝ) 𝓘(ℝ) Set.univ ({0} : Set ℝ) := by
    refine ⟨0, by simp, Manifold.isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ)) (M := ℝ) (r := ∞) 0,
      fun k hk ↦ ?_⟩
    rcases hk.1 with rfl
    rw [Manifold.submanifoldTangentSubspace_singleton (I := 𝓘(ℝ)) (r := ∞) (by simp) (0 : ℝ)]
    have hot : (InfinitesimalAction.fundamental 𝓘(ℝ) (Multiplicative ℝ) 𝓘(ℝ) ℝ).orbitTangent 0 =
        ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [TauCeti.InfinitesimalAction.mem_orbitTangent_iff]
      let w : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ) :=
        mfderiv 𝓘(ℝ) 𝓘(ℝ) (e.symm : ℝ → Multiplicative ℝ) (0 : ℝ) v
      refine ⟨w, ?_⟩
      rw [TauCeti.InfinitesimalAction.fundamental_apply, fundamentalVectorField_apply]
      have hid : (fun k : Multiplicative ℝ ↦ k • (0 : ℝ)) = (e : Multiplicative ℝ → ℝ) :=
        funext fun t ↦ add_zero t.toAdd
      rw [hid]
      have hcomp := mfderiv_comp_apply (0 : ℝ)
        (he_smooth.mdifferentiable (by simp) (1 : Multiplicative ℝ))
        (hesymm_smooth.mdifferentiable (by simp) (0 : ℝ)) v
      have hee : (e : Multiplicative ℝ → ℝ) ∘ (e.symm : ℝ → Multiplicative ℝ) = id :=
        funext fun z ↦ e.apply_symm_apply z
      change mfderiv 𝓘(ℝ) 𝓘(ℝ) (e : Multiplicative ℝ → ℝ) (e.symm (0 : ℝ))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (e.symm : ℝ → Multiplicative ℝ) (0 : ℝ) v) = v
      rw [← hcomp, hee, mfderiv_id, ContinuousLinearMap.id_apply]
    rw [hot]
    exact isCompl_top_bot
  have hreg : IsRegularActionOn 𝓘(ℝ) (Multiplicative ℝ) 𝓘(ℝ) (Set.univ : Set ℝ) := by
    have hsemi :=
      (IsLocallyFreeOn.of_isFreeOn hρ_inv.isRightMovingFrameOn.isFreeOn).isSemiRegularActionOn
        (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
    refine ⟨hsemi, fun x _ W hW ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hball, fun y ↦ ?_⟩
    have horb : MulAction.orbit (Multiplicative ℝ) y = Set.univ := by
      ext z
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Multiplicative.ofAdd (z - y), sub_add_cancel z y⟩⟩
    rw [horb, Set.inter_univ]
    exact (convex_ball x r).isPreconnected
  exact ⟨hρ_smooth, hρ_inv, hK_reg, hK_smooth, hreg, fun x ↦ by change (-x : ℝ) + x = 0; ring⟩

/-- **Negative concrete witness (scaling of `ℝˣ` at `0`)**: the multiplicative action of `ℝˣ`
on `ℝ` has non-discrete stabilizer at `0`, so it is not locally free near `0` and admits no
locally equivariant moving frame on any neighborhood of `0`. -/
theorem unitsScaling_not_isLocallyFreeOn_zero :
    ¬ IsLocallyFreeOn ℝˣ ({0} : Set ℝ) ∧
      ¬ ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
        ∃ ρ : ℝ → ℝˣ, IsLocallyEquivariantMovingFrameOn U ρ := by
  have hnot : ¬ IsLocallyFreeOn ℝˣ ({0} : Set ℝ) := by
    intro hloc
    have hd : DiscreteTopology (MulAction.stabilizer ℝˣ (0 : ℝ)) := hloc rfl
    let u : ℕ → MulAction.stabilizer ℝˣ (0 : ℝ) := fun n ↦
      ⟨Units.mk0 (1 + 1 / (n + 1 : ℝ)) (by positivity), by simp⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ (u n : ℝˣ)) Filter.atTop (𝓝 (1 : ℝˣ)) := by
      rw [Units.isInducing_embedProduct.tendsto_nhds_iff, map_one, nhds_prod_eq]
      have hcop : Continuous (MulOpposite.op : ℝ → ℝᵐᵒᵖ) := MulOpposite.continuous_op
      refine Filter.Tendsto.prodMk ?_ (hcop.continuousAt.tendsto.comp ?_)
      · have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n + 1 : ℝ)) Filter.atTop
            (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [u] using hzero
      · have hzero : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (n + 1 : ℝ))⁻¹) Filter.atTop
            (𝓝 ((1 + 0 : ℝ)⁻¹)) :=
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).inv₀ (by norm_num)
        simpa [u] using hzero
    have htend_sub : Filter.Tendsto u Filter.atTop (𝓝 (1 : MulAction.stabilizer ℝˣ (0 : ℝ))) :=
      tendsto_subtype_rng.mpr htend
    have hev : ∀ᶠ n in Filter.atTop, u n ∈ ({(1 : MulAction.stabilizer ℝˣ (0 : ℝ))} : Set _) :=
      htend_sub (mem_nhds_discrete.mpr rfl)
    obtain ⟨n, hn⟩ := hev.exists
    have hn' : u n = 1 := hn
    have hval := congrArg (fun x : MulAction.stabilizer ℝˣ (0 : ℝ) ↦ ((x : ℝˣ) : ℝ)) hn'
    dsimp only [u] at hval
    norm_num at hval
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  refine ⟨hnot, ?_⟩
  rintro ⟨U, _, hx₀U, ρ, hρ⟩
  have hloc := hρ.isLocallyFreeOn
  exact hnot (hloc.mono (Set.singleton_subset_iff.mpr hx₀U))

end MovingFrameWitnesses

end LieGroup
