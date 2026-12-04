module

public import PaperLib.Geometry.SmoothBoundary.NansonJacobian
public import PaperLib.Geometry.SmoothBoundary.TangentialOperators
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Evolving Smooth Boundaries, Material Derivatives, and Transport Identities

This module develops intrinsic material and normal time derivatives, Reynolds' evolving-domain
transport theorem, the evolving-boundary surface transport theorem, smooth spacetime outward normal
extensions, and the commutator between the material derivative and the tangential gradient on
compact smooth-boundary Euclidean domains `Ω₀ ⊆ ℝⁿ`:

1. **Material and normal time derivatives (`SmoothBoundary.circMaterialDeriv`,
   `SmoothBoundary.normalTimeDeriv`)**: intrinsic boundary invariance along `frontier (Φ s '' Ω₀)`
   and spacetime extension formulas (`circMaterialDeriv_eq_of_extension`,
   `normalTimeDeriv_eq_of_extension`).
2. **Reynolds and evolving surface transport (`SmoothBoundary.reynoldsTransport_evolvingDomain`,
   `SmoothBoundary.surfaceTransport_evolvingBoundary`,
   `SmoothBoundary.surfaceTransport_evolvingBoundary_smooth`)**: differentiation of volume and
   surface integrals over `Ω(t) = Φ(t)(Ω₀)` in terms of Eulerian divergence and tangential
   divergence.
3. **Spacetime normal extensions and tangential-gradient commutator
   (`SmoothBoundary.exists_evolvingOutwardNormalExtension`,
   `SmoothBoundary.circMaterialDeriv_tangentialGrad_comm`)**: construction of `C¹` spacetime unit
   normal extensions near `{t₀} ×ˢ frontier (Φ t₀ '' Ω₀)` and the exact commutator formula for
   `∂^∘ (∇_{∂Ω} ψ) - ∇_{∂Ω(t₀)} (∂^∘ ψ)`.

## Main declarations

* `SmoothBoundary.circMaterialDeriv`, `SmoothBoundary.circMaterialDeriv_def`,
  `SmoothBoundary.circMaterialDeriv_apply`,
  `SmoothBoundary.circMaterialDeriv_eq_of_eqOn_evolvingBoundary`,
  `SmoothBoundary.circMaterialDeriv_eq_add_fderiv`,
  `SmoothBoundary.circMaterialDeriv_eq_of_extension`
* `SmoothBoundary.normalTimeDeriv`, `SmoothBoundary.normalTimeDeriv_def`,
  `SmoothBoundary.normalTimeDeriv_apply`,
  `SmoothBoundary.normalTimeDeriv_eq_of_eqOn_evolvingBoundary`,
  `SmoothBoundary.normalTimeDeriv_eq_of_extension`
* `SmoothBoundary.reynoldsTransport_evolvingDomain`,
  `SmoothBoundary.surfaceTransport_evolvingBoundary`,
  `SmoothBoundary.surfaceTransport_evolvingBoundary_smooth`
* `SmoothBoundary.exists_evolvingOutwardNormalExtension`,
  `SmoothBoundary.circMaterialDeriv_tangentialGrad_comm`
-/

public section

noncomputable section

namespace SmoothBoundary

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open PaperLib.Analysis.PDE TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace

/-! ### Material Derivatives and Intrinsic Boundary Invariance -/

section MaterialDerivatives

variable {n : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin n)
local notation "EuclDiff(" k ")" => Eucl ≃ₘ^k⟮𝓘(ℝ, Eucl), 𝓘(ℝ, Eucl)⟯ Eucl

private theorem hasDerivAt_uncurry_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → Eucl → F} {t₀ : ℝ} {x : Eucl}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t₀, x)) :
    HasDerivAt (fun s ↦ g s x) (fderiv ℝ (Function.uncurry g) (t₀, x) (1, 0)) t₀ := by
  change HasDerivAt (Function.uncurry g ∘ fun s ↦ (s, x)) _ t₀
  exact hg.hasFDerivAt.comp_hasDerivAt t₀ (by simpa using (hasFDerivAt_prodMk_left t₀ x).hasDerivAt)

private theorem hasFDerivAt_uncurry_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → Eucl → F} {t₀ : ℝ} {x : Eucl}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t₀, x)) :
    HasFDerivAt (g t₀)
      ((fderiv ℝ (Function.uncurry g) (t₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ Eucl)) x :=
  hg.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t₀ x)

/-- **Material derivative** along an evolving diffeomorphism flow `Φ`:
`circMaterialDeriv Φ g t₀ x = (d/ds)|_{s=t₀} g(s, Φ s ((Φ t₀)⁻¹ x))`. -/
def circMaterialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω}
    (Φ : ℝ → EuclDiff(k)) (g : ℝ → Eucl → F) (t₀ : ℝ) (x : Eucl) : F :=
  deriv (fun s ↦ g s (Φ s ((Φ t₀).symm x))) t₀

theorem circMaterialDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω}
    (Φ : ℝ → EuclDiff(k)) (g : ℝ → Eucl → F) (t₀ : ℝ) (x : Eucl) :
    circMaterialDeriv Φ g t₀ x = deriv (fun s ↦ g s (Φ s ((Φ t₀).symm x))) t₀ := by
  rw [circMaterialDeriv]

@[simp, grind =]
theorem circMaterialDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω}
    (Φ : ℝ → EuclDiff(k)) (g : ℝ → Eucl → F) (t₀ : ℝ) (x : Eucl) :
    circMaterialDeriv Φ g t₀ x = deriv (fun s ↦ g s (Φ s ((Φ t₀).symm x))) t₀ :=
  circMaterialDeriv_def Φ g t₀ x

/-- **Intrinsic boundary invariance of `circMaterialDeriv`**: functions agreeing along the evolving
boundary `frontier (Φ s '' Ω₀)` near `(t₀, x₀)` have equal material derivatives at `(t₀, x₀)`. -/
theorem circMaterialDeriv_eq_of_eqOn_evolvingBoundary
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω}
    (Φ : ℝ → EuclDiff(k)) {Ω₀ : Set Eucl} {t₀ : ℝ} {x₀ : Eucl}
    (hx₀ : x₀ ∈ frontier (Φ t₀ '' Ω₀))
    (hΦ_cont : ContinuousAt (fun s ↦ Φ s ((Φ t₀).symm x₀)) t₀)
    {g₁ g₂ : ℝ → Eucl → F}
    (heq : ∀ᶠ p : ℝ × Eucl in 𝓝 (t₀, x₀),
      p.2 ∈ frontier (Φ p.1 '' Ω₀) → g₁ p.1 p.2 = g₂ p.1 p.2) :
    circMaterialDeriv Φ g₁ t₀ x₀ = circMaterialDeriv Φ g₂ t₀ x₀ := by
  have hz₀ : (Φ t₀).symm x₀ ∈ frontier Ω₀ := by
    rw [frontier_diffeomorph_image] at hx₀
    rcases hx₀ with ⟨z, hz, hzx⟩; rwa [← hzx, (Φ t₀).symm_apply_apply]
  have hev : (fun s ↦ g₁ s (Φ s ((Φ t₀).symm x₀))) =ᶠ[𝓝 t₀]
      fun s ↦ g₂ s (Φ s ((Φ t₀).symm x₀)) := by
    have h0 : (t₀, Φ t₀ ((Φ t₀).symm x₀)) = (t₀, x₀) := by simp
    filter_upwards [(continuousAt_id.prodMk hΦ_cont).tendsto.eventually (h0 ▸ heq)] with s hs
    exact hs (frontier_diffeomorph_image (Φ s) Ω₀ ▸ ⟨(Φ t₀).symm x₀, hz₀, rfl⟩)
  rw [circMaterialDeriv_apply, circMaterialDeriv_apply, hev.deriv_eq]

/-- Material derivative of a spacetime-differentiable function:
`circMaterialDeriv Φ g t₀ x = ∂_t g(t₀, x) + Df(t₀, ·)(x)(u(t₀, x))`. -/
theorem circMaterialDeriv_eq_add_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω}
    (Φ : ℝ → EuclDiff(k)) (u : ℝ → Eucl → Eucl) {t₀ : ℝ} {x : Eucl}
    (hvel : HasDerivAt (fun s ↦ Φ s ((Φ t₀).symm x)) (u t₀ x) t₀)
    {g : ℝ → Eucl → F} (hg : DifferentiableAt ℝ (Function.uncurry g) (t₀, x)) :
    circMaterialDeriv Φ g t₀ x =
      deriv (fun s ↦ g s x) t₀ + fderiv ℝ (g t₀) x (u t₀ x) := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, Φ s ((Φ t₀).symm x))) (1, u t₀ x) t₀ := by
    simpa using ((hasDerivAt_id t₀).hasFDerivAt.prodMk hvel.hasFDerivAt).hasDerivAt
  have hg' : HasDerivAt (fun s ↦ g s (Φ s ((Φ t₀).symm x)))
      (fderiv ℝ (Function.uncurry g) (t₀, x) (1, u t₀ x)) t₀ := by
    change HasDerivAt (Function.uncurry g ∘ fun s ↦ (s, Φ s ((Φ t₀).symm x))) _ t₀
    exact hg.hasFDerivAt.comp_hasDerivAt_of_eq t₀ hpath
      (Prod.ext rfl ((Φ t₀).apply_symm_apply x).symm)
  rw [circMaterialDeriv_apply, hg'.deriv, (hasDerivAt_uncurry_fst hg).deriv,
    (hasFDerivAt_uncurry_snd hg).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Extension formula for `circMaterialDeriv`: if `g` agrees along the evolving boundary near
`(t₀, x)` with a spacetime-differentiable extension `gExt`, then
`circMaterialDeriv Φ g t₀ x = ∂_t gExt(t₀, x) + D(gExt(t₀, ·))(x)(u(t₀, x))`. -/
theorem circMaterialDeriv_eq_of_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω}
    (Φ : ℝ → EuclDiff(k)) {Ω₀ : Set Eucl} (u : ℝ → Eucl → Eucl)
    {t₀ : ℝ} {x : Eucl} (hx : x ∈ frontier (Φ t₀ '' Ω₀))
    (hvel : HasDerivAt (fun s ↦ Φ s ((Φ t₀).symm x)) (u t₀ x) t₀)
    {g : ℝ → Eucl → F} {gExt : ℝ × Eucl → F}
    (hgExt : DifferentiableAt ℝ gExt (t₀, x))
    (heq : ∀ᶠ p : ℝ × Eucl in 𝓝 (t₀, x), p.2 ∈ frontier (Φ p.1 '' Ω₀) → g p.1 p.2 = gExt p) :
    circMaterialDeriv Φ g t₀ x =
      deriv (fun s ↦ gExt (s, x)) t₀ + fderiv ℝ (fun y ↦ gExt (t₀, y)) x (u t₀ x) := by
  rw [circMaterialDeriv_eq_of_eqOn_evolvingBoundary Φ hx hvel.continuousAt heq
    (g₂ := fun s y ↦ gExt (s, y))]
  exact circMaterialDeriv_eq_add_fderiv Φ u hvel hgExt

/-- **Normal time derivative** `∂^□ h(t₀, x) = ∂^∘ h(t₀, x) - ⟨∇_{∂Ω(t₀)} h(t₀, x), u(t₀, x)⟩`
along an evolving boundary with velocity field `u`. -/
def normalTimeDeriv {k : ℕ∞ω} (Φ : ℝ → EuclDiff(k)) (Ω₀ : Set Eucl)
    (u : ℝ → Eucl → Eucl) (h : ℝ → Eucl → ℝ) (t₀ : ℝ) (x : Eucl) : ℝ :=
  circMaterialDeriv Φ h t₀ x - ⟪tangentialGrad (Φ t₀ '' Ω₀) (h t₀) x, u t₀ x⟫_ℝ

theorem normalTimeDeriv_def {k : ℕ∞ω} (Φ : ℝ → EuclDiff(k)) (Ω₀ : Set Eucl)
    (u : ℝ → Eucl → Eucl) (h : ℝ → Eucl → ℝ) (t₀ : ℝ) (x : Eucl) :
    normalTimeDeriv Φ Ω₀ u h t₀ x =
      circMaterialDeriv Φ h t₀ x - ⟪tangentialGrad (Φ t₀ '' Ω₀) (h t₀) x, u t₀ x⟫_ℝ := by
  rw [normalTimeDeriv]

@[simp, grind =]
theorem normalTimeDeriv_apply {k : ℕ∞ω} (Φ : ℝ → EuclDiff(k)) (Ω₀ : Set Eucl)
    (u : ℝ → Eucl → Eucl) (h : ℝ → Eucl → ℝ) (t₀ : ℝ) (x : Eucl) :
    normalTimeDeriv Φ Ω₀ u h t₀ x =
      circMaterialDeriv Φ h t₀ x - ⟪tangentialGrad (Φ t₀ '' Ω₀) (h t₀) x, u t₀ x⟫_ℝ :=
  normalTimeDeriv_def Φ Ω₀ u h t₀ x

/-- **Intrinsic boundary invariance of `normalTimeDeriv`** along `frontier (Φ s '' Ω₀)`. -/
theorem normalTimeDeriv_eq_of_eqOn_evolvingBoundary (hn : 2 ≤ n) {k : ℕ∞ω}
    (Φ : ℝ → EuclDiff(k)) {t₀ : ℝ} {Ω₀ : Set Eucl}
    (hΩt₀ : IsCompactSmoothDomain (Φ t₀ '' Ω₀)) (u : ℝ → Eucl → Eucl)
    {x₀ : Eucl} (hx₀ : x₀ ∈ frontier (Φ t₀ '' Ω₀))
    (hΦ_cont : ContinuousAt (fun s ↦ Φ s ((Φ t₀).symm x₀)) t₀)
    {h₁ h₂ : ℝ → Eucl → ℝ}
    (hh₁ : DifferentiableAt ℝ (h₁ t₀) x₀) (hh₂ : DifferentiableAt ℝ (h₂ t₀) x₀)
    (heq : ∀ᶠ p : ℝ × Eucl in 𝓝 (t₀, x₀),
      p.2 ∈ frontier (Φ p.1 '' Ω₀) → h₁ p.1 p.2 = h₂ p.1 p.2) :
    normalTimeDeriv Φ Ω₀ u h₁ t₀ x₀ = normalTimeDeriv Φ Ω₀ u h₂ t₀ x₀ := by
  have heq_t₀ : ∀ᶠ y in 𝓝 x₀, y ∈ frontier (interior (Φ t₀ '' Ω₀)) → h₁ t₀ y = h₂ t₀ y := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually heq]
      with y hy hyfr; exact hy (hΩt₀.frontier_interior ▸ hyfr)
  rw [normalTimeDeriv_apply, normalTimeDeriv_apply,
    circMaterialDeriv_eq_of_eqOn_evolvingBoundary Φ hx₀ hΦ_cont heq,
    tangentialGrad_eq_of_eqOn_frontier hn hΩt₀.isSmoothBoundedDomain_interior
      (hΩt₀.frontier_interior.symm ▸ hx₀) hh₁ hh₂ heq_t₀]

/-- Extension formula for `normalTimeDeriv`:
`normalTimeDeriv Φ Ω₀ u h t₀ x = ∂_t hExt + ⟨u, ν⟩ * ⟨∇(hExt(t₀, ·)), ν⟩`. -/
theorem normalTimeDeriv_eq_of_extension (hn : 2 ≤ n) {k : ℕ∞ω}
    (Φ : ℝ → EuclDiff(k)) {t₀ : ℝ} {Ω₀ : Set Eucl}
    (hΩt₀ : IsCompactSmoothDomain (Φ t₀ '' Ω₀)) (u : ℝ → Eucl → Eucl)
    {x : Eucl} (hx : x ∈ frontier (Φ t₀ '' Ω₀))
    (hvel : HasDerivAt (fun s ↦ Φ s ((Φ t₀).symm x)) (u t₀ x) t₀)
    {h : ℝ → Eucl → ℝ} (hh_diff : DifferentiableAt ℝ (h t₀) x)
    {hExt : ℝ × Eucl → ℝ} (hhExt : DifferentiableAt ℝ hExt (t₀, x))
    (heq : ∀ᶠ p : ℝ × Eucl in 𝓝 (t₀, x),
      p.2 ∈ frontier (Φ p.1 '' Ω₀) → h p.1 p.2 = hExt p) :
    normalTimeDeriv Φ Ω₀ u h t₀ x =
      deriv (fun s ↦ hExt (s, x)) t₀ +
        ⟪u t₀ x, boundaryOutwardUnitNormal (Φ t₀ '' Ω₀) x⟫_ℝ *
          ⟪spatialGrad (fun y ↦ hExt (t₀, y)) x, boundaryOutwardUnitNormal (Φ t₀ '' Ω₀) x⟫_ℝ := by
  have heq_t₀ : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior (Φ t₀ '' Ω₀)) → h t₀ y = hExt (t₀, y) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually heq]
      with y hy hyfr; exact hy (hΩt₀.frontier_interior ▸ hyfr)
  have hExt_diff : DifferentiableAt ℝ (fun y ↦ hExt (t₀, y)) x :=
    (hasFDerivAt_uncurry_snd (g := fun s y ↦ hExt (s, y)) hhExt).differentiableAt
  have hf_grad : fderiv ℝ (fun y ↦ hExt (t₀, y)) x (u t₀ x) =
      ⟪spatialGrad (fun y ↦ hExt (t₀, y)) x, u t₀ x⟫_ℝ := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp hExt_diff.hasGradientAt).fderiv,
      InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Eucl), spatialGrad_eq_gradient]
  rw [normalTimeDeriv_apply, circMaterialDeriv_eq_of_extension Φ u hx hvel hhExt heq,
    tangentialGrad_eq_of_eqOn_frontier hn hΩt₀.isSmoothBoundedDomain_interior
      (hΩt₀.frontier_interior.symm ▸ hx) hh_diff hExt_diff heq_t₀, hf_grad]
  conv_lhs =>
    rw [spatialGrad_eq_tangentialGrad_add_normal (Φ t₀ '' Ω₀) (fun y ↦ hExt (t₀, y)) x,
      inner_add_left, real_inner_smul_left]
  rw [real_inner_comm (boundaryOutwardUnitNormal _ _) (spatialGrad _ _),
    real_inner_comm (boundaryOutwardUnitNormal _ _) (u t₀ x)]
  ring

end MaterialDerivatives

section SpacetimeFlowHelpers

variable {n : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin n)
local notation "EuclDiff(" k ")" => Eucl ≃ₘ^k⟮𝓘(ℝ, Eucl), 𝓘(ℝ, Eucl)⟯ Eucl

private def adjCLM : (Eucl →L[ℝ] Eucl) →L[ℝ] (Eucl →L[ℝ] Eucl) :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
    map_smul' := fun _ _ ↦ by simp
    cont := ContinuousLinearMap.adjoint.continuous }

private theorem fderiv_diffeomorph_comp {k : ℕ∞ω} (hk : 1 ≤ k) (D₁ D₂ : EuclDiff(k)) (x : Eucl) :
    fderiv ℝ (D₁.trans D₂) x = (fderiv ℝ D₂ (D₁ x)).comp (fderiv ℝ D₁ x) := by
  have hk_ne : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have h₂ := ((contMDiff_iff_contDiff.mp D₂.contMDiff_toFun).differentiable hk_ne) (D₁ x)
  have h₁ := ((contMDiff_iff_contDiff.mp D₁.contMDiff_toFun).differentiable hk_ne) x
  exact (h₂.hasFDerivAt.comp x h₁.hasFDerivAt).fderiv

private theorem fderiv_diffeomorph_comp_symm {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (x : Eucl) :
    (fderiv ℝ D x).comp (fderiv ℝ D.symm (D x)) = ContinuousLinearMap.id ℝ _ ∧
      (fderiv ℝ D.symm (D x)).comp (fderiv ℝ D x) = ContinuousLinearMap.id ℝ _ := by
  have hk_ne : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hD := ((contMDiff_iff_contDiff.mp D.contMDiff_toFun).differentiable hk_ne) x
  have hDs := ((contMDiff_iff_contDiff.mp D.contMDiff_invFun).differentiable hk_ne) (D x)
  have h1 : HasFDerivAt (fun y ↦ D (D.symm y))
      ((fderiv ℝ D x).comp (fderiv ℝ D.symm (D x))) (D x) :=
    (by simpa [D.symm_apply_apply] using hD.hasFDerivAt : HasFDerivAt (D : _ → _) _ _).comp
      (D x) hDs.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ D.symm (D y)) ((fderiv ℝ D.symm (D x)).comp (fderiv ℝ D x)) x :=
    hDs.hasFDerivAt.comp x hD.hasFDerivAt
  rw [show (fun y ↦ D (D.symm y)) = id from funext D.apply_symm_apply] at h1
  rw [show (fun y ↦ D.symm (D y)) = id from funext D.symm_apply_apply] at h2
  exact ⟨h1.unique (hasFDerivAt_id (D x)), h2.unique (hasFDerivAt_id x)⟩

private theorem isUnit_fderiv_diffeomorph {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (x : Eucl) :
    IsUnit (fderiv ℝ D x) :=
  let ⟨h1, h2⟩ := fderiv_diffeomorph_comp_symm hk D x
  ⟨⟨fderiv ℝ D x, fderiv ℝ D.symm (D x), h1, h2⟩, rfl⟩

private def clmToMatrixMap (L : Eucl →L[ℝ] Eucl) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ L (EuclideanSpace.single j 1) i

open scoped Matrix.Norms.Operator in
private noncomputable def clmToMatrixCLM :
    (Eucl →L[ℝ] Eucl) →L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := clmToMatrixMap
  map_add' L₁ L₂ := by ext i j; simp [clmToMatrixMap]
  map_smul' c L := by ext i j; simp [clmToMatrixMap]
  cont := continuous_matrix fun i j ↦ by
    change Continuous fun L : Eucl →L[ℝ] Eucl ↦
      EuclideanSpace.proj i (L (EuclideanSpace.single j 1))
    exact (EuclideanSpace.proj i).continuous.comp
      ((ContinuousLinearMap.apply ℝ Eucl (EuclideanSpace.single j 1)).continuous)

private theorem clmToMatrixMap_eq_toMatrix (L : Eucl →L[ℝ] Eucl) :
    clmToMatrixMap L =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap := by
  ext i j; simp [clmToMatrixMap, LinearMap.toMatrix_apply]

private theorem clmToMatrixCLM_det (L : Eucl →L[ℝ] Eucl) : (clmToMatrixMap L).det = L.det := by
  rw [clmToMatrixMap_eq_toMatrix]
  exact LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap

private theorem clmToMatrixCLM_one : clmToMatrixMap (ContinuousLinearMap.id ℝ Eucl) = 1 := by
  rw [clmToMatrixMap_eq_toMatrix]
  exact LinearMap.toMatrix_id (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Irreducible wrapper for the Fréchet derivative of `ContinuousLinearMap.det` via Jacobi's
adjugate formula, preventing expensive `Matrix.adjugate`/`clmToMatrixMap` unfoldings during
unification. -/
private irreducible_def detDerivFormula (A A' : Eucl →L[ℝ] Eucl) : ℝ :=
  ((clmToMatrixMap A).adjugate * clmToMatrixMap A').trace

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_clm_det {A : ℝ → Eucl →L[ℝ] Eucl} {A' : Eucl →L[ℝ] Eucl} {s : ℝ}
    (hA : HasDerivAt A A' s) :
    HasDerivAt (fun r ↦ (A r).det) (detDerivFormula (A s) A') s := by
  have hclm : HasDerivAt (fun r ↦ clmToMatrixCLM (A r)) (clmToMatrixCLM A') s :=
    (clmToMatrixCLM.hasFDerivAt (x := A s)).comp_hasDerivAt s hA
  have hd := ((Matrix.differentiable_det (𝕜 := ℝ)
    (clmToMatrixCLM (A s))).hasFDerivAt.comp_hasDerivAt s hclm).congr_deriv
    (Matrix.fderiv_det_apply_adjugate (clmToMatrixCLM (A s)) (clmToMatrixCLM A'))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
    (clmToMatrixCLM_det (A r)).symm)).congr_deriv (detDerivFormula_def (A s) A').symm

private theorem contDiffOn_velocity_at {k : ℕ∞ω} (hk : 1 ≤ k) (Φ : ℝ → EuclDiff(k))
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {U₀ : Set Eucl} (hU₀ : IsOpen U₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ U₀))
    {u : ℝ → Eucl → Eucl} (hu : ∀ t ∈ I, ∀ z ∈ U₀, HasDerivAt (fun s ↦ Φ s z) (u t (Φ t z)) t) :
    (∀ y ∈ Φ t₀ '' U₀,
        u t₀ y = fderiv ℝ (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (t₀, (Φ t₀).symm y) (1, 0)) ∧
      ContDiffOn ℝ 1 (u t₀) (Φ t₀ '' U₀) := by
  let F : ℝ × Eucl → Eucl := fun p ↦ Φ p.1 p.2
  have hDF_cd : ContDiffOn ℝ 1 (fderiv ℝ F) (I ×ˢ U₀) :=
    hΦ.fderiv_of_isOpen (hI.prod hU₀) (by norm_num)
  have hu_eq : ∀ y ∈ Φ t₀ '' U₀, u t₀ y = fderiv ℝ F (t₀, (Φ t₀).symm y) (1, 0) := by
    rintro y ⟨z, hz, rfl⟩; rw [(Φ t₀).symm_apply_apply]
    have hF_diff :=
      (hΦ.contDiffAt ((hI.prod hU₀).mem_nhds (x := (t₀, z)) ⟨ht₀, hz⟩)).differentiableAt (by simp)
    exact (hu t₀ ht₀ z hz).unique (hasDerivAt_uncurry_fst (g := fun s z ↦ Φ s z) hF_diff)
  have hDs_cd : ContDiff ℝ 1 ((Φ t₀).symm : _ → _) :=
    (contMDiff_iff_contDiff.mp (Φ t₀).contMDiff_invFun).of_le hk
  have hmaps : MapsTo (fun y : Eucl ↦ (t₀, (Φ t₀).symm y)) (Φ t₀ '' U₀) (I ×ˢ U₀) := by
    rintro y ⟨z, hz, rfl⟩; exact ⟨ht₀, by dsimp only; rwa [(Φ t₀).symm_apply_apply]⟩
  refine ⟨hu_eq, ((ContinuousLinearMap.apply ℝ Eucl (1, 0)).contDiff.comp_contDiffOn
    (hDF_cd.comp (contDiff_const.prodMk hDs_cd).contDiffOn hmaps)).congr fun y hy ↦ ?_⟩
  exact hu_eq y hy

private theorem spacetime_flow_deriv_pack {k : ℕ∞ω} (hk : 1 ≤ k) (Φ : ℝ → EuclDiff(k))
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {U₀ : Set Eucl} (hU₀ : IsOpen U₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ U₀)) :
    ∃ (A A' : ℝ → Eucl → Eucl →L[ℝ] Eucl),
      ContinuousOn (fun p : ℝ × Eucl ↦ A p.1 p.2) (I ×ˢ (Φ t₀ '' U₀)) ∧
      ContinuousOn (fun p : ℝ × Eucl ↦ A' p.1 p.2) (I ×ˢ (Φ t₀ '' U₀)) ∧
      ContinuousOn (fun p : ℝ × Eucl ↦
        fderiv ℝ (fun q : ℝ × Eucl ↦ Φ q.1 q.2) (p.1, (Φ t₀).symm p.2) (1, 0))
        (I ×ˢ (Φ t₀ '' U₀)) ∧
      ContinuousOn (fun p : ℝ × Eucl ↦ (p.1, ((Φ t₀).symm.trans (Φ p.1)) p.2))
        (I ×ˢ (Φ t₀ '' U₀)) ∧
      ContinuousOn (fun p : ℝ × Eucl ↦ (A p.1 p.2).det) (I ×ˢ (Φ t₀ '' U₀)) ∧
      (∀ s ∈ I, ∀ y ∈ Φ t₀ '' U₀, fderiv ℝ ((Φ t₀).symm.trans (Φ s)) y = A s y) ∧
      (∀ s ∈ I, ∀ y ∈ Φ t₀ '' U₀, HasDerivAt (fun r ↦ A r y) (A' s y) s) ∧
      (∀ s ∈ I, ∀ y ∈ Φ t₀ '' U₀,
        HasDerivAt (fun r ↦ ((Φ t₀).symm.trans (Φ r)) y)
          (fderiv ℝ (fun q : ℝ × Eucl ↦ Φ q.1 q.2) (s, (Φ t₀).symm y) (1, 0)) s) ∧
      (∀ y ∈ Φ t₀ '' U₀, A t₀ y = ContinuousLinearMap.id ℝ _) ∧
      (∀ y ∈ Φ t₀ '' U₀, A' t₀ y =
        ((fderiv ℝ (fun p : ℝ × Eucl ↦ (fderiv ℝ (fun q : ℝ × Eucl ↦ Φ q.1 q.2) p).comp
          (ContinuousLinearMap.inr ℝ ℝ _)) (t₀, (Φ t₀).symm y)) (1, 0)).comp
          (fderiv ℝ (Φ t₀).symm y)) := by
  let F : ℝ × Eucl → Eucl := fun p ↦ Φ p.1 p.2
  let D₂F : ℝ × Eucl → Eucl →L[ℝ] Eucl :=
    fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ _)
  refine ⟨fun s y ↦ (D₂F (s, (Φ t₀).symm y)).comp (fderiv ℝ (Φ t₀).symm y),
    fun s y ↦ ((fderiv ℝ D₂F (s, (Φ t₀).symm y)) (1, 0)).comp (fderiv ℝ (Φ t₀).symm y), ?_⟩
  have hDF_cd : ContDiffOn ℝ 1 (fderiv ℝ F) (I ×ˢ U₀) :=
    hΦ.fderiv_of_isOpen (hI.prod hU₀) (by norm_num)
  have hD₂F_cd : ContDiffOn ℝ 1 D₂F (I ×ˢ U₀) :=
    ((ContinuousLinearMap.compL ℝ Eucl (ℝ × Eucl) Eucl).flip
      (ContinuousLinearMap.inr ℝ ℝ Eucl)).contDiff.comp_contDiffOn hDF_cd
  have hDs_cd : ContDiff ℝ 1 ((Φ t₀).symm : _ → _) :=
    (contMDiff_iff_contDiff.mp (Φ t₀).contMDiff_invFun).of_le hk
  have hpull_cont : Continuous (fun p : ℝ × Eucl ↦ (p.1, (Φ t₀).symm p.2)) :=
    continuous_fst.prodMk ((Φ t₀).symm.continuous.comp continuous_snd)
  have hpull_maps : MapsTo (fun p : ℝ × Eucl ↦ (p.1, (Φ t₀).symm p.2))
      (I ×ˢ (Φ t₀ '' U₀)) (I ×ˢ U₀) := by
    rintro ⟨s, y⟩ ⟨hs, z, hz, rfl⟩; exact ⟨hs, by dsimp only; rwa [(Φ t₀).symm_apply_apply]⟩
  have hA_cont : ContinuousOn
      (fun p : ℝ × Eucl ↦ (D₂F (p.1, (Φ t₀).symm p.2)).comp (fderiv ℝ (Φ t₀).symm p.2))
      (I ×ˢ (Φ t₀ '' U₀)) :=
    (hD₂F_cd.continuousOn.comp hpull_cont.continuousOn hpull_maps).clm_comp
      ((hDs_cd.continuous_fderiv one_ne_zero).comp continuous_snd).continuousOn
  have hF_diff : ∀ s ∈ I, ∀ z ∈ U₀, DifferentiableAt ℝ F (s, z) := fun s hs z hz ↦
    (hΦ.contDiffAt ((hI.prod hU₀).mem_nhds (x := (s, z)) ⟨hs, hz⟩)).differentiableAt (by simp)
  refine ⟨hA_cont,
    ((((hD₂F_cd.continuousOn_fderiv_of_isOpen (hI.prod hU₀) le_rfl).comp
      hpull_cont.continuousOn hpull_maps).clm_apply continuousOn_const).clm_comp
      ((hDs_cd.continuous_fderiv one_ne_zero).comp continuous_snd).continuousOn),
    (hDF_cd.continuousOn.comp hpull_cont.continuousOn hpull_maps).clm_apply continuousOn_const,
    continuousOn_fst.prodMk (hΦ.continuousOn.comp hpull_cont.continuousOn hpull_maps),
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := Eucl) (r := 0)).continuous.comp_continuousOn
      hA_cont,
    ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · rintro s hs y ⟨z, hz, rfl⟩
    have hz_eq : (Φ t₀).symm (Φ t₀ z) = z := (Φ t₀).symm_apply_apply z
    have hΦs_at : HasFDerivAt (Φ s) (D₂F (s, (Φ t₀).symm (Φ t₀ z))) ((Φ t₀).symm (Φ t₀ z)) := by
      rw [hz_eq]; exact hasFDerivAt_uncurry_snd (g := fun r w ↦ Φ r w) (hF_diff s hs z hz)
    exact (hΦs_at.comp (Φ t₀ z) (hDs_cd.differentiable one_ne_zero (Φ t₀ z)).hasFDerivAt).fderiv
  · rintro s hs y ⟨z, hz, rfl⟩
    have hz_eq : (Φ t₀).symm (Φ t₀ z) = z := (Φ t₀).symm_apply_apply z
    have hpath : HasDerivAt (fun r ↦ D₂F (r, z)) (fderiv ℝ D₂F (s, z) (1, 0)) s :=
      hasDerivAt_uncurry_fst (g := fun r w ↦ D₂F (r, w))
        ((hD₂F_cd.contDiffAt ((hI.prod hU₀).mem_nhds (x := (s, z)) ⟨hs, hz⟩)).differentiableAt
          one_ne_zero)
    simpa [hz_eq] using hpath.clm_comp (hasDerivAt_const s _)
  · rintro s hs y ⟨z, hz, rfl⟩
    have hz_eq : (Φ t₀).symm (Φ t₀ z) = z := (Φ t₀).symm_apply_apply z
    have h1 : HasDerivAt (fun r ↦ Φ r z) (fderiv ℝ F (s, z) (1, 0)) s :=
      hasDerivAt_uncurry_fst (g := fun r w ↦ Φ r w) (hF_diff s hs z hz)
    change HasDerivAt (fun r ↦ Φ r ((Φ t₀).symm (Φ t₀ z))) _ s
    rwa [hz_eq]
  · intro y hy
    have hz_mem : (Φ t₀).symm y ∈ U₀ := by
      rcases hy with ⟨z, hz, rfl⟩; rwa [(Φ t₀).symm_apply_apply]
    have hD2_eq : D₂F (t₀, (Φ t₀).symm y) = fderiv ℝ (Φ t₀) ((Φ t₀).symm y) :=
      (hasFDerivAt_uncurry_snd (g := fun r w ↦ Φ r w) (hF_diff t₀ ht₀ _ hz_mem)).fderiv.symm
    dsimp only; rw [hD2_eq]
    exact (fderiv_diffeomorph_comp_symm hk (Φ t₀).symm y).2

private theorem spacetime_flow_deriv_at_t0 {k : ℕ∞ω} (hk : 1 ≤ k) (Φ : ℝ → EuclDiff(k))
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {U₀ : Set Eucl} (hU₀ : IsOpen U₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ U₀))
    {u : ℝ → Eucl → Eucl} (hu : ∀ t ∈ I, ∀ z ∈ U₀, HasDerivAt (fun s ↦ Φ s z) (u t (Φ t z)) t)
    {y : Eucl} (hy : y ∈ Φ t₀ '' U₀) :
    ((fderiv ℝ (fun p : ℝ × Eucl ↦ (fderiv ℝ (fun q : ℝ × Eucl ↦ Φ q.1 q.2) p).comp
        (ContinuousLinearMap.inr ℝ ℝ _)) (t₀, (Φ t₀).symm y)) (1, 0)).comp
      (fderiv ℝ (Φ t₀).symm y) = fderiv ℝ (u t₀) y := by
  let F : ℝ × Eucl → Eucl := fun p ↦ Φ p.1 p.2
  let D₂F : ℝ × Eucl → Eucl →L[ℝ] Eucl :=
    fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ _)
  obtain ⟨hu_eq, hu_cd⟩ := contDiffOn_velocity_at hk Φ hI ht₀ hU₀ hΦ hu
  have hDF_cd : ContDiffOn ℝ 1 (fderiv ℝ F) (I ×ˢ U₀) :=
    hΦ.fderiv_of_isOpen (hI.prod hU₀) (by norm_num)
  let preInr := (ContinuousLinearMap.compL ℝ Eucl (ℝ × Eucl) Eucl).flip
    (ContinuousLinearMap.inr ℝ ℝ Eucl)
  have hz_mem : (Φ t₀).symm y ∈ U₀ := by
    rcases hy with ⟨z, hz, rfl⟩; rwa [(Φ t₀).symm_apply_apply]
  have hF_cdAt : ContDiffAt ℝ 2 F (t₀, (Φ t₀).symm y) :=
    hΦ.contDiffAt ((hI.prod hU₀).mem_nhds (x := (t₀, (Φ t₀).symm y)) ⟨ht₀, hz_mem⟩)
  have hDF_at : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t₀, (Φ t₀).symm y))
      (t₀, (Φ t₀).symm y) :=
    ((hDF_cd.contDiffAt ((hI.prod hU₀).mem_nhds (x := (t₀, (Φ t₀).symm y))
      ⟨ht₀, hz_mem⟩)).differentiableAt one_ne_zero).hasFDerivAt
  refine ContinuousLinearMap.ext fun w ↦ ?_
  let v : Eucl := fderiv ℝ ((Φ t₀).symm : _ → _) y w
  have hsymm : fderiv ℝ D₂F (t₀, (Φ t₀).symm y) (1, 0) v =
      fderiv ℝ (fderiv ℝ F) (t₀, (Φ t₀).symm y) (0, v) (1, 0) := by
    change (fderiv ℝ (preInr ∘ fderiv ℝ F) (t₀, (Φ t₀).symm y) (1, 0)) v = _
    rw [(preInr.hasFDerivAt.comp (t₀, (Φ t₀).symm y) hDF_at).fderiv]
    exact IsSymmSndFDerivAt.eq (hF_cdAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, v)
  have hD₁_nhds : (fun z ↦ fderiv ℝ F (t₀, z) (1, 0)) =ᶠ[𝓝 ((Φ t₀).symm y)]
      fun z ↦ u t₀ (Φ t₀ z) := by
    filter_upwards [hU₀.mem_nhds hz_mem] with z hz
    simpa [(Φ t₀).symm_apply_apply] using (hu_eq (Φ t₀ z) ⟨z, hz, rfl⟩).symm
  have hD₁_at : HasFDerivAt (fun z ↦ fderiv ℝ F (t₀, z) (1, 0))
      ((ContinuousLinearMap.apply ℝ Eucl (1, 0)).comp
        ((fderiv ℝ (fderiv ℝ F) (t₀, (Φ t₀).symm y)).comp
          (ContinuousLinearMap.inr ℝ ℝ _))) ((Φ t₀).symm y) :=
    (ContinuousLinearMap.apply ℝ _ (1, 0)).hasFDerivAt.comp ((Φ t₀).symm y)
      (hDF_at.comp ((Φ t₀).symm y) (hasFDerivAt_prodMk_right t₀ ((Φ t₀).symm y)))
  have huΦ_at : HasFDerivAt (fun z ↦ u t₀ (Φ t₀ z))
      ((fderiv ℝ (u t₀) y).comp (fderiv ℝ (Φ t₀ : _ → _) ((Φ t₀).symm y))) ((Φ t₀).symm y) := by
    have hΦt_diff := ((contMDiff_iff_contDiff.mp (Φ t₀).contMDiff_toFun).of_le hk
      |>.differentiable one_ne_zero ((Φ t₀).symm y))
    have hu_at : HasFDerivAt (u t₀) (fderiv ℝ (u t₀) y) ((Φ t₀) ((Φ t₀).symm y)) := by
      rw [(Φ t₀).apply_symm_apply y]
      have hu_cdAt := hu_cd.contDiffAt (((Φ t₀).toHomeomorph.isOpenMap U₀ hU₀).mem_nhds hy)
      exact (hu_cdAt.differentiableAt one_ne_zero).hasFDerivAt
    exact hu_at.comp ((Φ t₀).symm y) hΦt_diff.hasFDerivAt
  have hv_eq := DFunLike.congr_fun ((hD₁_at.congr_of_eventuallyEq hD₁_nhds.symm).unique huΦ_at) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply] at hv_eq
  have hcomp_id : fderiv ℝ (Φ t₀ : _ → _) ((Φ t₀).symm y) v = w := by
    change ((fderiv ℝ (Φ t₀ : _ → _) ((Φ t₀).symm y)).comp
      (fderiv ℝ ((Φ t₀).symm : _ → _) y)) w = w
    have hid := (fderiv_diffeomorph_comp_symm hk (Φ t₀) ((Φ t₀).symm y)).1
    rw [(Φ t₀).apply_symm_apply] at hid; rw [hid]; rfl
  rw [ContinuousLinearMap.comp_apply, show fderiv ℝ ((Φ t₀).symm : _ → _) y w = v from rfl,
    hsymm, hv_eq, hcomp_id]

private theorem hasDerivAt_ringInverse_adjoint {A : ℝ → Eucl →L[ℝ] Eucl} {A' : Eucl →L[ℝ] Eucl}
    {s : ℝ} (hA : HasDerivAt A A' s) (u : (Eucl →L[ℝ] Eucl)ˣ) (hu : (u : Eucl →L[ℝ] Eucl) = A s)
    (ν : Eucl) :
    HasDerivAt (fun r ↦ (Ring.inverse (A r)).adjoint ν)
      (((-((↑(u⁻¹) : Eucl →L[ℝ] Eucl).comp
        (A'.comp (↑(u⁻¹) : Eucl →L[ℝ] Eucl)))).adjoint) ν) s := by
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) (R := Eucl →L[ℝ] Eucl) u).comp_hasDerivAt_of_eq
    s hA hu
  refine ((ContinuousLinearMap.apply ℝ Eucl ν).hasFDerivAt.comp_hasDerivAt s
    (adjCLM.hasFDerivAt.comp_hasDerivAt s hinv)).congr_deriv ?_
  simp only [adjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply]; rfl

private theorem hasDerivAt_norm_vector {w : ℝ → Eucl} {w' : Eucl} {s : ℝ}
    (hw : HasDerivAt w w' s) (hne : w s ≠ 0) :
    HasDerivAt (fun r ↦ ‖w r‖) (⟪w s, w'⟫_ℝ / ‖w s‖) s := by
  have hsq : HasDerivAt (fun r ↦ ‖w r‖ ^ 2) (2 * ⟪w s, w'⟫_ℝ) s := by
    simpa [real_inner_self_eq_norm_sq, real_inner_comm w' (w s), two_mul] using hw.inner ℝ hw
  have hsqrt := hsq.sqrt (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
  have hnorm_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hne
  rw [show (fun r ↦ Real.sqrt (‖w r‖ ^ 2)) = fun r ↦ ‖w r‖ from
    funext fun r ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnorm_pos.le] at hsqrt
  exact hsqrt.congr_deriv (by field_simp [hnorm_pos.ne'])

private theorem detDerivFormula_id_fderiv {F : Eucl → Eucl} {x : Eucl}
    (hF : DifferentiableAt ℝ F x) :
    detDerivFormula (ContinuousLinearMap.id ℝ Eucl) (fderiv ℝ F x) = divVec F x := by
  rw [detDerivFormula_def, clmToMatrixCLM_one, Matrix.adjugate_one, one_mul,
    divVec_eq_sum_single hF, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let π : Eucl →L[ℝ] ℝ := EuclideanSpace.proj i
  change _ = fderiv ℝ (⇑π ∘ F) x (EuclideanSpace.single i 1)
  rw [(π.hasFDerivAt.comp x hF.hasFDerivAt).fderiv]
  simp [π, Matrix.diag, clmToMatrixMap]

private theorem continuous_matrix_adjugate :
    Continuous (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]; fun_prop

private theorem continuousOn_detDerivFormula {X : Type*} [TopologicalSpace X] {S : Set X}
    {A A' : X → Eucl →L[ℝ] Eucl} (hA : ContinuousOn A S) (hA' : ContinuousOn A' S) :
    ContinuousOn (fun x ↦ detDerivFormula (A x) (A' x)) S := by
  simp_rw [detDerivFormula_def]
  have hM : Continuous clmToMatrixMap := continuous_matrix fun i j ↦
    (EuclideanSpace.proj i).continuous.comp
      (ContinuousLinearMap.apply ℝ Eucl (EuclideanSpace.single j 1)).continuous
  have htr : Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i, M i i; fun_prop
  exact htr.comp_continuousOn
    ((continuous_matrix_adjugate.comp_continuousOn (hM.comp_continuousOn hA)).mul
      (hM.comp_continuousOn hA'))

private theorem exists_flow_tube_ball {k : ℕ∞ω} (hk : 1 ≤ k) (Φ : ℝ → EuclDiff(k))
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {U₀ : Set Eucl} (hU₀ : IsOpen U₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ U₀))
    {K : Set Eucl} (hK_comp : IsCompact K) (hK_U₀ : K ⊆ Φ t₀ '' U₀)
    {W : Set (ℝ × Eucl)} (hW : IsOpen W) (hKW : ({t₀} ×ˢ K) ⊆ W) :
    ∃ δ > 0, ∀ s ∈ Metric.closedBall t₀ δ, ∀ y ∈ K,
      s ∈ I ∧ y ∈ Φ t₀ '' U₀ ∧ (s, ((Φ t₀).symm.trans (Φ s)) y) ∈ W ∧
        0 < (fderiv ℝ ((Φ t₀).symm.trans (Φ s)) y).det := by
  let Ψ : ℝ → EuclDiff(k) := fun s ↦ (Φ t₀).symm.trans (Φ s)
  have hIU₀_open : IsOpen (I ×ˢ (Φ t₀ '' U₀)) := hI.prod ((Φ t₀).toHomeomorph.isOpenMap U₀ hU₀)
  obtain ⟨A, _, _, _, _, hΨ_pair_cont, hdet_cont, hA_eq, _, _, hAt0, _⟩ :=
    spacetime_flow_deriv_pack hk Φ hI ht₀ hU₀ hΦ
  let O : Set (ℝ × Eucl) :=
    {p ∈ I ×ˢ (Φ t₀ '' U₀) | (p.1, Ψ p.1 p.2) ∈ W ∧ (0 : ℝ) < (A p.1 p.2).det}
  have hO_open : IsOpen O := by
    rw [isOpen_iff_mem_nhds]; rintro p ⟨hpIU, hpW, hpdet⟩
    have hnhds := hIU₀_open.mem_nhds hpIU
    have hc1 := (hΨ_pair_cont.continuousWithinAt hpIU).continuousAt hnhds
    have hc2 := (hdet_cont.continuousWithinAt hpIU).continuousAt hnhds
    filter_upwards [hnhds, hc1.tendsto.eventually (hW.mem_nhds hpW),
      hc2.tendsto.eventually (isOpen_Ioi.mem_nhds hpdet)] with q hq1 hq2 hq3
    exact ⟨hq1, hq2, hq3⟩
  have hO_sub : ({t₀} ×ˢ K) ⊆ O := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩; rw [mem_singleton_iff] at hs; rcases hs.symm with rfl
    refine ⟨⟨ht₀, hK_U₀ hy⟩, ?_, ?_⟩
    · change (t₀, Ψ t₀ y) ∈ W
      rw [show Ψ t₀ y = y from (Φ t₀).apply_symm_apply y]; exact hKW ⟨rfl, hy⟩
    · change (0 : ℝ) < (A t₀ y).det
      rw [hAt0 y (hK_U₀ hy), show (ContinuousLinearMap.id ℝ Eucl).det = 1 from LinearMap.det_id]
      exact zero_lt_one
  obtain ⟨V₁, V₂, hV₁, _, ht₀V₁, hKV₂, hV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_comp hO_open hO_sub
  obtain ⟨δ, hδ, hball_V₁⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hV₁.mem_nhds (singleton_subset_iff.mp ht₀V₁))
  refine ⟨δ, hδ, fun s hs y hy ↦ ?_⟩
  have hmem : (s, y) ∈ O := hV_sub (show (s, y) ∈ V₁ ×ˢ V₂ from ⟨hball_V₁ hs, hKV₂ hy⟩)
  exact ⟨hmem.1.1, hmem.1.2, hmem.2.1, by rw [hA_eq s hmem.1.1 y hmem.1.2]; exact hmem.2.2⟩

end SpacetimeFlowHelpers

/-! ### Reynolds and Evolving Surface Transport Theorems -/

section ReynoldsAndSurfaceTransport

variable {n : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin n)
local notation "EuclDiff(" k ")" => Eucl ≃ₘ^k⟮𝓘(ℝ, Eucl), 𝓘(ℝ, Eucl)⟯ Eucl
local notation "EuclDiff∞" => Eucl ≃ₘ^(WithTop.some (⊤ : ℕ∞))⟮𝓘(ℝ, Eucl), 𝓘(ℝ, Eucl)⟯ Eucl

/-- Abstract parametric differentiation of `s ↦ ∫ y, J s y * f s (ψ s y) ∂μ` over a compact
support `K` inside a finite measure space, formulated over a general normed space `E` to keep
kernel checking lightweight. -/
private theorem hasDerivAt_integral_weighted_pullback {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t₀ δ : ℝ} (hδ : 0 < δ) {K : Set E} (hK_comp : IsCompact K)
    {W : Set (ℝ × E)} (hW : IsOpen W)
    {f : ℝ → E → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) W)
    (μ : Measure E) [IsFiniteMeasure μ] (hμK : ∀ᵐ y ∂μ, y ∈ K)
    {ψ ψ' : ℝ → E → E}
    (hψ_maps : MapsTo (fun p : ℝ × E ↦ (p.1, ψ p.1 p.2)) ((Metric.closedBall t₀ δ) ×ˢ K) W)
    (hψ_cont : ContinuousOn (fun p : ℝ × E ↦ (p.1, ψ p.1 p.2)) ((Metric.closedBall t₀ δ) ×ˢ K))
    (hψ'_cont : ContinuousOn (fun p : ℝ × E ↦ ψ' p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ K))
    (hψ_diff : ∀ y ∈ K, ∀ s ∈ Metric.ball t₀ δ, HasDerivAt (fun r ↦ ψ r y) (ψ' s y) s)
    (hψ_t0 : ∀ y ∈ K, ψ t₀ y = y)
    {J J' : ℝ → E → ℝ}
    (hJ_cont : ContinuousOn (fun p : ℝ × E ↦ J p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ K))
    (hJ'_cont : ContinuousOn (fun p : ℝ × E ↦ J' p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ K))
    (hJ_diff : ∀ y ∈ K, ∀ s ∈ Metric.ball t₀ δ, HasDerivAt (fun r ↦ J r y) (J' s y) s) :
    HasDerivAt (fun s ↦ ∫ y, J s y * f s (ψ s y) ∂μ)
      (∫ y, (J' t₀ y * f t₀ y + J t₀ y * deriv (fun r ↦ f r (ψ r y)) t₀) ∂μ) t₀ := by
  let G : ℝ → E → ℝ := fun s y ↦ J s y * f s (ψ s y)
  let G' : ℝ → E → ℝ := fun s y ↦
    J' s y * f s (ψ s y) + J s y * fderiv ℝ (Function.uncurry f) (s, ψ s y) (1, ψ' s y)
  have hf_comp_cont : ContinuousOn (fun p : ℝ × E ↦ f p.1 (ψ p.1 p.2))
      ((Metric.closedBall t₀ δ) ×ˢ K) := hf.continuousOn.comp hψ_cont hψ_maps
  have hG'_cont : ContinuousOn (fun p : ℝ × E ↦ G' p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ K) :=
    (hJ'_cont.mul hf_comp_cont).add (hJ_cont.mul
      (((hf.continuousOn_fderiv_of_isOpen hW le_rfl).comp hψ_cont hψ_maps).clm_apply
        (continuousOn_const.prodMk hψ'_cont)))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ δ).prod hK_comp).exists_bound_of_continuousOn hG'_cont
  have hG_cont_s : ∀ s ∈ Metric.closedBall t₀ δ, ContinuousOn (G s) K := fun s hs ↦
    (hJ_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy ↦ ⟨hs, hy⟩)).mul
      (hf_comp_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy ↦ ⟨hs, hy⟩))
  have hG_meas_s : ∀ s ∈ Metric.closedBall t₀ δ, AEStronglyMeasurable (G s) μ := fun s hs ↦ by
    have hsub := (hG_cont_s s hs).aestronglyMeasurable hK_comp.isClosed.measurableSet (μ := μ)
    rwa [Measure.restrict_eq_self_of_ae_mem hμK] at hsub
  have hG'_meas : AEStronglyMeasurable (G' t₀) μ := by
    have hsub := (hG'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy ↦ ⟨Metric.mem_closedBall_self hδ.le, hy⟩)).aestronglyMeasurable
      hK_comp.isClosed.measurableSet (μ := μ)
    rwa [Measure.restrict_eq_self_of_ae_mem hμK] at hsub
  have hG_int_t0 : Integrable (G t₀) μ := by
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
      (hG_cont_s t₀ (Metric.mem_closedBall_self hδ.le))
    refine (integrable_const (max B 0)).mono'
      (hG_meas_s t₀ (Metric.mem_closedBall_self hδ.le)) ?_
    filter_upwards [hμK] with y hy; exact (hB y hy).trans (le_max_left B 0)
  have h_bound : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball t₀ δ, ‖G' s y‖ ≤ max C 0 := by
    filter_upwards [hμK] with y hy s hs
    exact (hC (s, y) ⟨Metric.ball_subset_closedBall hs, hy⟩).trans (le_max_left C 0)
  have hf_comp_diff : ∀ y ∈ K, ∀ s ∈ Metric.ball t₀ δ,
      HasDerivAt (fun r ↦ f r (ψ r y))
        (fderiv ℝ (Function.uncurry f) (s, ψ s y) (1, ψ' s y)) s := by
    intro y hy s hs
    have hW_sy : (s, ψ s y) ∈ W := hψ_maps (show (s, y) ∈ Metric.closedBall t₀ δ ×ˢ K from
      ⟨Metric.ball_subset_closedBall hs, hy⟩)
    have hf_at := ((hf.contDiffAt (hW.mem_nhds hW_sy)).differentiableAt one_ne_zero).hasFDerivAt
    have hpath : HasDerivAt (fun r : ℝ ↦ (r, ψ r y)) (1, ψ' s y) s := by
      simpa using ((hasDerivAt_id s).hasFDerivAt.prodMk (hψ_diff y hy s hs).hasFDerivAt).hasDerivAt
    change HasDerivAt (Function.uncurry f ∘ fun r ↦ (r, ψ r y)) _ s
    exact hf_at.comp_hasDerivAt s hpath
  have h_ae_diff : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball t₀ δ, HasDerivAt (fun r ↦ G r y) (G' s y) s := by
    filter_upwards [hμK] with y hy s hs
    exact (hJ_diff y hy s hs).mul (hf_comp_diff y hy s hs)
  have h_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hδ)
    (Filter.Eventually.mono (Metric.ball_mem_nhds t₀ hδ) fun s hs ↦
      hG_meas_s s (Metric.ball_subset_closedBall hs))
    hG_int_t0 hG'_meas h_bound (integrable_const (max C 0)) h_ae_diff).2
  refine h_int.congr_deriv (integral_congr_ae ?_)
  filter_upwards [hμK] with y hy
  have hd_t0 := (hf_comp_diff y hy t₀ (Metric.mem_ball_self hδ)).deriv
  dsimp only [G']
  rw [← hd_t0, hψ_t0 y hy]

/-- Unified parametric differentiation lemma for weighted pullback integrals over a compact set `K`
under a `C²` diffeomorphism flow `Φ`. -/
private theorem hasDerivAt_integral_flow_pullback {k : ℕ∞ω} (hk : 1 ≤ k) (Φ : ℝ → EuclDiff(k))
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {U₀ : Set Eucl} (hU₀ : IsOpen U₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ U₀))
    {K : Set Eucl} (hK_comp : IsCompact K)
    {W : Set (ℝ × Eucl)} (hW : IsOpen W)
    {f : ℝ → Eucl → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) W)
    (μ : Measure Eucl) (hμ_fin : IsFiniteMeasure μ) (hμK : ∀ᵐ y ∂μ, y ∈ K)
    {δ : ℝ} (hδ : 0 < δ)
    (htube : ∀ s ∈ Metric.closedBall t₀ δ, ∀ y ∈ K,
      s ∈ I ∧ y ∈ Φ t₀ '' U₀ ∧ (s, ((Φ t₀).symm.trans (Φ s)) y) ∈ W ∧
        0 < (fderiv ℝ ((Φ t₀).symm.trans (Φ s)) y).det)
    {J J' : ℝ → Eucl → ℝ}
    (hJ_cont : ContinuousOn (fun p : ℝ × Eucl ↦ J p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ K))
    (hJ'_cont : ContinuousOn (fun p : ℝ × Eucl ↦ J' p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ K))
    (hJ_diff : ∀ y ∈ K, ∀ s ∈ Metric.ball t₀ δ, HasDerivAt (fun r ↦ J r y) (J' s y) s) :
    HasDerivAt (fun s ↦ ∫ y, J s y * f s (((Φ t₀).symm.trans (Φ s)) y) ∂μ)
      (∫ y, (J' t₀ y * f t₀ y + J t₀ y * circMaterialDeriv Φ f t₀ y) ∂μ) t₀ := by
  obtain ⟨_, _, _, _, hF₁_cont, hΨ_pair_cont, _, _, _, hΨ_deriv, _, _⟩ :=
    spacetime_flow_deriv_pack hk Φ hI ht₀ hU₀ hΦ
  have hbox_sub : ((Metric.closedBall t₀ δ) ×ˢ K) ⊆ I ×ˢ (Φ t₀ '' U₀) := fun p hp ↦
    ⟨(htube p.1 hp.1 p.2 hp.2).1, (htube p.1 hp.1 p.2 hp.2).2.1⟩
  have hbox_W : MapsTo (fun p : ℝ × Eucl ↦ (p.1, ((Φ t₀).symm.trans (Φ p.1)) p.2))
      ((Metric.closedBall t₀ δ) ×ˢ K) W := fun p hp ↦ (htube p.1 hp.1 p.2 hp.2).2.2.1
  have h_int := hasDerivAt_integral_weighted_pullback hδ hK_comp hW hf μ hμK
    (ψ := fun s y ↦ ((Φ t₀).symm.trans (Φ s)) y)
    (ψ' := fun s y ↦ fderiv ℝ (fun q : ℝ × Eucl ↦ Φ q.1 q.2) (s, (Φ t₀).symm y) (1, 0))
    hbox_W (hΨ_pair_cont.mono hbox_sub) (hF₁_cont.mono hbox_sub)
    (fun y hy s hs ↦ by
      obtain ⟨hsI, hyU, _, _⟩ := htube s (Metric.ball_subset_closedBall hs) y hy
      exact hΨ_deriv s hsI y hyU)
    (fun y _ ↦ (Φ t₀).apply_symm_apply y)
    hJ_cont hJ'_cont hJ_diff
  exact h_int.congr_deriv (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [circMaterialDeriv_apply]; rfl))

/-- **Reynolds' evolving-domain transport theorem** (`[BDGP-book, Thm. 2.11.1]`): for a `C²`
family of diffeomorphisms `Φ(t)` with velocity `u(t, Φ(t, z)) = ∂_t Φ(t, z)` and a `C¹`
spacetime function `f` defined on an open neighborhood `W` of `{t₀} ×ˢ (Φ t₀ '' Ω₀)`,
`d/dt|_{t=t₀} ∫_{Φ(t)(Ω₀)} f(t, x) dx =
∫_{Φ(t₀)(Ω₀)} (∂_t f(t₀, x) + div(f(t₀, ·) u(t₀, ·))(x)) dx`. -/
theorem reynoldsTransport_evolvingDomain {k : ℕ∞ω} (hk : 1 ≤ k) (Φ : ℝ → EuclDiff(k))
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {Ω₀ : Set Eucl} (hΩ₀ : IsCompact Ω₀)
    {U₀ : Set Eucl} (hU₀ : IsOpen U₀) (hΩ₀U₀ : Ω₀ ⊆ U₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ U₀))
    (u : ℝ → Eucl → Eucl)
    (hu : ∀ t ∈ I, ∀ z ∈ U₀, HasDerivAt (fun s ↦ Φ s z) (u t (Φ t z)) t)
    {W : Set (ℝ × Eucl)} (hW : IsOpen W) (hΩt₀W : ({t₀} ×ˢ (Φ t₀ '' Ω₀)) ⊆ W)
    {f : ℝ → Eucl → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) W) :
    HasDerivAt (fun s ↦ ∫ x in Φ s '' Ω₀, f s x)
      (∫ x in Φ t₀ '' Ω₀, deriv (fun s ↦ f s x) t₀ + divVec (fun y ↦ f t₀ y • u t₀ y) x) t₀ := by
  let Ωt₀ := Φ t₀ '' Ω₀
  have hΩt₀_comp : IsCompact Ωt₀ := hΩ₀.image (Φ t₀).continuous
  have hΩt₀_U₀ : Ωt₀ ⊆ Φ t₀ '' U₀ := image_mono hΩ₀U₀
  let Ψ : ℝ → EuclDiff(k) := fun s ↦ (Φ t₀).symm.trans (Φ s)
  obtain ⟨_, hu_cd⟩ := contDiffOn_velocity_at hk Φ hI ht₀ hU₀ hΦ hu
  obtain ⟨A, A', hA_cont, hA'_cont, _, _, hdet_cont, hA_eq, hA_deriv, _, hAt0, hA't0⟩ :=
    spacetime_flow_deriv_pack hk Φ hI ht₀ hU₀ hΦ
  obtain ⟨δ, hδ, htube⟩ := exists_flow_tube_ball hk Φ hI ht₀ hU₀ hΦ hΩt₀_comp hΩt₀_U₀ hW hΩt₀W
  have hbox_sub : ((Metric.closedBall t₀ δ) ×ˢ Ωt₀) ⊆ I ×ˢ (Φ t₀ '' U₀) := fun p hp ↦
    ⟨(htube p.1 hp.1 p.2 hp.2).1, (htube p.1 hp.1 p.2 hp.2).2.1⟩
  let J : ℝ → Eucl → ℝ := fun s y ↦ (A s y).det
  let J' : ℝ → Eucl → ℝ := fun s y ↦ detDerivFormula (A s y) (A' s y)
  have hJ'_cont : ContinuousOn (fun p : ℝ × Eucl ↦ J' p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ Ωt₀) :=
    continuousOn_detDerivFormula (hA_cont.mono hbox_sub) (hA'_cont.mono hbox_sub)
  have hμ_fin : IsFiniteMeasure (volume.restrict Ωt₀) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩt₀_comp.measure_lt_top⟩
  have h_int := hasDerivAt_integral_flow_pullback hk Φ hI ht₀ hU₀ hΦ hΩt₀_comp
    hW hf (volume.restrict Ωt₀) hμ_fin (ae_restrict_mem hΩt₀_comp.isClosed.measurableSet)
    hδ htube (hdet_cont.mono hbox_sub) hJ'_cont
    (fun y hy s hs ↦ hasDerivAt_clm_det
      (hA_deriv s (htube s (Metric.ball_subset_closedBall hs) y hy).1 y (hΩt₀_U₀ hy)))
  have hev_int : (fun s ↦ ∫ x in Φ s '' Ω₀, f s x) =ᶠ[𝓝 t₀]
      fun s ↦ ∫ y in Ωt₀, J s y * f s (Ψ s y) := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with s hs
    rw [show Φ s '' Ω₀ = (Ψ s).toEquiv '' Ωt₀ by ext x; simp [Ψ, Ωt₀],
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
        hΩt₀_comp.isClosed.measurableSet
        (fun y _ ↦ (((contMDiff_iff_contDiff.mp (Ψ s).contMDiff_toFun).differentiable
          (zero_lt_one.trans_le hk).ne') y).hasFDerivAt.hasFDerivWithinAt)
        (Ψ s).injective.injOn]
    refine setIntegral_congr_fun hΩt₀_comp.isClosed.measurableSet fun y hy ↦ ?_
    obtain ⟨hsI, hyU, _, hdet_pos⟩ := htube s (Metric.ball_subset_closedBall hs) y hy
    have hAe : fderiv ℝ (Ψ s) y = A s y := hA_eq s hsI y hyU
    rw [hAe] at hdet_pos
    change |(fderiv ℝ (Ψ s) y).det| • f s (Ψ s y) = (A s y).det * f s (Ψ s y)
    rw [hAe, abs_of_pos hdet_pos, smul_eq_mul]
  refine (h_int.congr_of_eventuallyEq hev_int).congr_deriv ?_
  refine setIntegral_congr_fun hΩt₀_comp.isClosed.measurableSet fun y hy ↦ ?_
  have hyU : y ∈ Φ t₀ '' U₀ := hΩt₀_U₀ hy
  have hAt : A t₀ y = ContinuousLinearMap.id ℝ _ := hAt0 y hyU
  have hA't : A' t₀ y = fderiv ℝ (u t₀) y :=
    (hA't0 y hyU).trans (spacetime_flow_deriv_at_t0 hk Φ hI ht₀ hU₀ hΦ hu hyU)
  have hu_diff : DifferentiableAt ℝ (u t₀) y :=
    (hu_cd.contDiffAt (((Φ t₀).toHomeomorph.isOpenMap U₀ hU₀).mem_nhds hyU)).differentiableAt
      one_ne_zero
  have hf_diff : DifferentiableAt ℝ (Function.uncurry f) (t₀, y) :=
    (hf.contDiffAt (hW.mem_nhds (hΩt₀W ⟨mem_singleton t₀, hy⟩))).differentiableAt one_ne_zero
  have hft_diff : DifferentiableAt ℝ (f t₀) y := (hasFDerivAt_uncurry_snd hf_diff).differentiableAt
  have hvel : HasDerivAt (fun s ↦ Φ s ((Φ t₀).symm y)) (u t₀ y) t₀ := by
    simpa [(Φ t₀).apply_symm_apply] using hu t₀ ht₀ ((Φ t₀).symm y) (by
      rcases hyU with ⟨z, hz, rfl⟩; rwa [(Φ t₀).symm_apply_apply])
  have hx_d : fderiv ℝ (f t₀) y (u t₀ y) = ⟪gradient (f t₀) y, u t₀ y⟫_ℝ := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp hft_diff.hasGradientAt).fderiv,
      InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Eucl)]
  have hid1 : ContinuousLinearMap.id ℝ Eucl = 1 := rfl
  have hdet1 : (1 : Eucl →L[ℝ] Eucl).det = 1 := LinearMap.det_id
  dsimp only [J', J]
  rw [hAt, hA't, detDerivFormula_id_fderiv hu_diff, hid1, hdet1, one_mul,
    circMaterialDeriv_eq_add_fderiv Φ u hvel hf_diff, hx_d,
    TauCeti.PDE.divVec_smul_fun hft_diff hu_diff]
  ring

/-- **Evolving surface transport theorem** (`[BDGP-book, Thm. 2.10.1]`): for `2 ≤ n`, a `C²`
family of diffeomorphisms `Φ(t)` with velocity `u(t, Φ(t, z)) = ∂_t Φ(t, z)` such that
`Φ t₀ '' Ω₀` is a compact smooth-boundary domain, and a `C¹` spacetime function `f` defined on
an open neighborhood `W` of `{t₀} ×ˢ frontier (Φ t₀ '' Ω₀)`,
`d/dt|_{t=t₀} ∫_{∂Ω(t)} f(t, x) dS(x) =
∫_{∂Ω(t₀)} (∂^∘ f(t₀, x) + f(t₀, x) div_{∂Ω(t₀)} u(t₀, x)) dS(x)`. -/
theorem surfaceTransport_evolvingBoundary (hn : 2 ≤ n) {k : ℕ∞ω} (hk : 1 ≤ k)
    (Φ : ℝ → EuclDiff(k)) {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {Ω₀ : Set Eucl} (hΩt₀ : IsCompactSmoothDomain (Φ t₀ '' Ω₀))
    {U₀ : Set Eucl} (hU₀ : IsOpen U₀) (hΩ₀U₀ : Ω₀ ⊆ U₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ U₀))
    (u : ℝ → Eucl → Eucl)
    (hu : ∀ t ∈ I, ∀ z ∈ U₀, HasDerivAt (fun s ↦ Φ s z) (u t (Φ t z)) t)
    {W : Set (ℝ × Eucl)} (hW : IsOpen W) (hfrW : ({t₀} ×ˢ frontier (Φ t₀ '' Ω₀)) ⊆ W)
    {f : ℝ → Eucl → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) W) :
    HasDerivAt (fun s ↦ ∫ x, f s x ∂surfaceMeasure (Φ s '' Ω₀))
      (∫ x, (circMaterialDeriv Φ f t₀ x +
        f t₀ x * boundaryTangentialDiv (Φ t₀ '' Ω₀) (u t₀) x)
        ∂surfaceMeasure (Φ t₀ '' Ω₀)) t₀ := by
  let Ωt₀ := Φ t₀ '' Ω₀; let Γ₀ := frontier Ωt₀
  have hΓ₀_comp : IsCompact Γ₀ :=
    hΩt₀.isCompact.of_isClosed_subset isClosed_frontier hΩt₀.frontier_subset
  have hΓ₀_U₀ : Γ₀ ⊆ Φ t₀ '' U₀ := hΩt₀.frontier_subset.trans (image_mono hΩ₀U₀)
  let Ψ : ℝ → EuclDiff(k) := fun s ↦ (Φ t₀).symm.trans (Φ s)
  obtain ⟨_, hu_cd⟩ := contDiffOn_velocity_at hk Φ hI ht₀ hU₀ hΦ hu
  obtain ⟨A, A', hA_cont, hA'_cont, _, _, hdet_cont, hA_eq, hA_deriv, _, hAt0, hA't0⟩ :=
    spacetime_flow_deriv_pack hk Φ hI ht₀ hU₀ hΦ
  obtain ⟨δ, hδ, htube⟩ := exists_flow_tube_ball hk Φ hI ht₀ hU₀ hΦ hΓ₀_comp hΓ₀_U₀ hW hfrW
  let ν := boundaryOutwardUnitNormal Ωt₀
  let w : ℝ → Eucl → Eucl := fun s y ↦ (Ring.inverse (A s y)).adjoint (ν y)
  let w' : ℝ → Eucl → Eucl := fun s y ↦
    ((-((Ring.inverse (A s y)).comp ((A' s y).comp (Ring.inverse (A s y))))).adjoint) (ν y)
  let J : ℝ → Eucl → ℝ := fun s y ↦ (A s y).det * ‖w s y‖
  let J' : ℝ → Eucl → ℝ := fun s y ↦
    detDerivFormula (A s y) (A' s y) * ‖w s y‖ + (A s y).det * (⟪w s y, w' s y⟫_ℝ / ‖w s y‖)
  have hbox_sub : ((Metric.closedBall t₀ δ) ×ˢ Γ₀) ⊆ I ×ˢ (Φ t₀ '' U₀) := fun p hp ↦
    ⟨(htube p.1 hp.1 p.2 hp.2).1, (htube p.1 hp.1 p.2 hp.2).2.1⟩
  have hinvA_cont : ContinuousOn (fun p : ℝ × Eucl ↦ Ring.inverse (A p.1 p.2))
      ((Metric.closedBall t₀ δ) ×ˢ Γ₀) := fun p hp ↦ by
    obtain ⟨hsI, hyU, _, _⟩ := htube p.1 hp.1 p.2 hp.2
    have hu_p := isUnit_fderiv_diffeomorph hk (Ψ p.1) p.2; rw [hA_eq p.1 hsI p.2 hyU] at hu_p
    exact (contDiffAt_ringInverse (n := 0) ℝ hu_p.unit).continuousAt.comp_continuousWithinAt_of_eq
      ((hA_cont.mono hbox_sub).continuousWithinAt hp) hu_p.unit_spec.symm
  have hw_cont : ContinuousOn (fun p : ℝ × Eucl ↦ w p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ Γ₀) :=
    (adjCLM.continuous.comp_continuousOn hinvA_cont).clm_apply
      ((hΩt₀.continuousOn_boundaryOutwardUnitNormal hn).comp continuousOn_snd fun _ hp ↦ hp.2)
  have hw_ne : ∀ s ∈ Metric.closedBall t₀ δ, ∀ y ∈ Γ₀, w s y ≠ 0 := fun s hs y hy ↦ by
    obtain ⟨hsI, hyU, _, _⟩ := htube s hs y hy
    have hy_fr : y ∈ frontier (interior Ωt₀) :=
      hΩt₀.frontier_interior.symm ▸ (hy : y ∈ frontier Ωt₀)
    have hpos := norm_adjoint_ringInverse_fderiv_pos hn hΩt₀.isSmoothBoundedDomain_interior hk
      (Ψ s) hy_fr
    dsimp only [w]; rw [← hA_eq s hsI y hyU]; exact norm_ne_zero_iff.mp hpos.ne'
  have hJ'_cont :
      ContinuousOn (fun p : ℝ × Eucl ↦ J' p.1 p.2) ((Metric.closedBall t₀ δ) ×ˢ Γ₀) := by
    have htr := continuousOn_detDerivFormula (hA_cont.mono hbox_sub) (hA'_cont.mono hbox_sub)
    have hw'_cont : ContinuousOn (fun p : ℝ × Eucl ↦ w' p.1 p.2)
        ((Metric.closedBall t₀ δ) ×ˢ Γ₀) :=
      (adjCLM.continuous.comp_continuousOn
        ((hinvA_cont.clm_comp ((hA'_cont.mono hbox_sub).clm_comp hinvA_cont)).neg)).clm_apply
        ((hΩt₀.continuousOn_boundaryOutwardUnitNormal hn).comp continuousOn_snd fun _ hp ↦ hp.2)
    exact (htr.mul hw_cont.norm).add ((hdet_cont.mono hbox_sub).mul
      ((hw_cont.inner hw'_cont).div hw_cont.norm fun p hp ↦
        norm_ne_zero_iff.mpr (hw_ne p.1 hp.1 p.2 hp.2)))
  have hfin_int : IsFiniteMeasure (surfaceMeasure (interior Ωt₀)) :=
    isFiniteMeasure_surfaceMeasure hn hΩt₀.isSmoothBoundedDomain_interior
  rw [hΩt₀.surfaceMeasure_interior] at hfin_int
  have h_int := hasDerivAt_integral_flow_pullback hk Φ hI ht₀ hU₀ hΦ hΓ₀_comp
    hW hf (surfaceMeasure Ωt₀) hfin_int (ae_surfaceMeasure_frontier Ωt₀) hδ htube
    (J := J) (J' := J')
    ((hdet_cont.mono hbox_sub).mul hw_cont.norm) hJ'_cont
    (fun y hy s hs ↦ by
      have hs_cb := Metric.ball_subset_closedBall hs
      obtain ⟨hsI, hyU, _, _⟩ := htube s hs_cb y hy
      have hu_sy := isUnit_fderiv_diffeomorph hk (Ψ s) y
      have hu_eq : (hu_sy.unit : _ →L[ℝ] _) = A s y := hA_eq s hsI y hyU
      have hw_deriv : HasDerivAt (fun r ↦ w r y) (w' s y) s := by
        refine (hasDerivAt_ringInverse_adjoint
          (hA_deriv s hsI y hyU) hu_sy.unit hu_eq (ν y)).congr_deriv ?_
        dsimp only [w']; rw [← hu_eq, Ring.inverse_unit]
      exact (hasDerivAt_clm_det (hA_deriv s hsI y hyU)).mul
        (hasDerivAt_norm_vector hw_deriv (hw_ne s hs_cb y hy)))
  have hev_int : (fun s ↦ ∫ x, f s x ∂surfaceMeasure (Φ s '' Ω₀)) =ᶠ[𝓝 t₀]
      fun s ↦ ∫ y, J s y * f s (Ψ s y) ∂surfaceMeasure Ωt₀ := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with s hs
    rw [show Φ s '' Ω₀ = Ψ s '' Ωt₀ by ext x; simp [Ψ, Ωt₀],
      integral_surfaceMeasure_diffeomorph_image hn hΩt₀ hk (Ψ s) (f s)]
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ωt₀] with y hy
    obtain ⟨hsI, hyU, _, hdet_pos⟩ := htube s (Metric.ball_subset_closedBall hs) y hy
    have hAe : fderiv ℝ (Ψ s) y = A s y := hA_eq s hsI y hyU
    rw [hAe] at hdet_pos
    dsimp only [J]; rw [surfaceJacobian_apply, hAe, abs_of_pos hdet_pos, smul_eq_mul]
  refine (h_int.congr_of_eventuallyEq hev_int).congr_deriv ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_surfaceMeasure_frontier Ωt₀] with y hy
  have hyU : y ∈ Φ t₀ '' U₀ := hΓ₀_U₀ hy
  have hν_norm : ‖ν y‖ = 1 :=
    norm_boundaryOutwardUnitNormal hn hΩt₀.isSmoothBoundedDomain_interior
      (hΩt₀.frontier_interior.symm ▸ (hy : y ∈ frontier Ωt₀))
  have hAt : A t₀ y = ContinuousLinearMap.id ℝ _ := hAt0 y hyU
  have hA't : A' t₀ y = fderiv ℝ (u t₀) y :=
    (hA't0 y hyU).trans (spacetime_flow_deriv_at_t0 hk Φ hI ht₀ hU₀ hΦ hu hyU)
  have hu_diff : DifferentiableAt ℝ (u t₀) y :=
    (hu_cd.contDiffAt (((Φ t₀).toHomeomorph.isOpenMap U₀ hU₀).mem_nhds hyU)).differentiableAt
      one_ne_zero
  have hid1 : ContinuousLinearMap.id ℝ Eucl = 1 := rfl
  have hdet1 : (1 : Eucl →L[ℝ] Eucl).det = 1 := LinearMap.det_id
  have hw_t0 : w t₀ y = ν y := by
    dsimp only [w]; rw [hAt, hid1, Ring.inverse_one, ContinuousLinearMap.adjoint_one]; rfl
  have hw'_t0 : w' t₀ y = -((fderiv ℝ (u t₀) y).adjoint (ν y)) := by
    dsimp only [w']
    rw [hAt, hA't, hid1, Ring.inverse_one, ← hid1, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id, map_neg, neg_apply]
  dsimp only [J', J]
  rw [hw_t0, hw'_t0, hν_norm, hAt, hA't, detDerivFormula_id_fderiv hu_diff, hid1, hdet1,
    inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (ν y) ((fderiv ℝ (u t₀) y) (ν y)), boundaryTangentialDiv_apply]
  dsimp only [ν, Ωt₀]; ring

/-- `C^∞` specialization of `surfaceTransport_evolvingBoundary`, discharging
`IsCompactSmoothDomain (Φ t₀ '' Ω₀)` automatically from `hΩ₀ : IsCompactSmoothDomain Ω₀`. -/
theorem surfaceTransport_evolvingBoundary_smooth (hn : 2 ≤ n) (Φ : ℝ → EuclDiff∞)
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {Ω₀ : Set Eucl} (hΩ₀ : IsCompactSmoothDomain Ω₀)
    {U₀ : Set Eucl} (hU₀ : IsOpen U₀) (hΩ₀U₀ : Ω₀ ⊆ U₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ U₀))
    (u : ℝ → Eucl → Eucl)
    (hu : ∀ t ∈ I, ∀ z ∈ U₀, HasDerivAt (fun s ↦ Φ s z) (u t (Φ t z)) t)
    {W : Set (ℝ × Eucl)} (hW : IsOpen W) (hfrW : ({t₀} ×ˢ frontier (Φ t₀ '' Ω₀)) ⊆ W)
    {f : ℝ → Eucl → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) W) :
    HasDerivAt (fun s ↦ ∫ x, f s x ∂surfaceMeasure (Φ s '' Ω₀))
      (∫ x, (circMaterialDeriv Φ f t₀ x +
        f t₀ x * boundaryTangentialDiv (Φ t₀ '' Ω₀) (u t₀) x)
        ∂surfaceMeasure (Φ t₀ '' Ω₀)) t₀ :=
  surfaceTransport_evolvingBoundary hn (WithTop.coe_le_coe.mpr le_top) Φ hI ht₀
    (isCompactSmoothDomain_diffeomorph_image hΩ₀ (Φ t₀)) hU₀ hΩ₀U₀ hΦ u hu hW hfrW hf

end ReynoldsAndSurfaceTransport

/-! ### Spacetime Normal Extensions and `[BGN-book, Lemma 38]` Commutator -/

section NormalExtensionsAndCommutator

variable {n : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin n)
local notation "EuclDiff(" k ")" => Eucl ≃ₘ^k⟮𝓘(ℝ, Eucl), 𝓘(ℝ, Eucl)⟯ Eucl
local notation "EuclDiff∞" => Eucl ≃ₘ^(WithTop.some (⊤ : ℕ∞))⟮𝓘(ℝ, Eucl), 𝓘(ℝ, Eucl)⟯ Eucl

private def fderivDiffeomorphCLE {k : ℕ∞ω} (hk : 1 ≤ k) (D : EuclDiff(k)) (z : Eucl) :
    Eucl ≃L[ℝ] Eucl where
  toLinearMap := (fderiv ℝ D z).toLinearMap
  invFun := (fderiv ℝ D.symm (D z)).toLinearMap
  left_inv v := DFunLike.congr_fun (fderiv_diffeomorph_comp_symm hk D z).2 v
  right_inv v := DFunLike.congr_fun (fderiv_diffeomorph_comp_symm hk D z).1 v
  continuous_toFun := (fderiv ℝ D z).continuous
  continuous_invFun := (fderiv ℝ D.symm (D z)).continuous

private def skewProdCLM (L₁ : ℝ →L[ℝ] Eucl) (L₂ : Eucl ≃L[ℝ] Eucl) :
    (ℝ × Eucl) ≃L[ℝ] (ℝ × Eucl) where
  toFun q := (q.1, L₁ q.1 + L₂ q.2)
  invFun q := (q.1, L₂.symm (q.2 - L₁ q.1))
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (by simp [map_add]; abel)
  map_smul' := fun c ⟨a, v⟩ ↦ Prod.ext rfl (by
    change L₁ (c • a) + L₂ (c • v) = c • (L₁ a + L₂ v)
    rw [map_smul, map_smul, smul_add])
  continuous_toFun := continuous_fst.prodMk
    ((L₁.continuous.comp continuous_fst).add (L₂.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (L₂.symm.continuous.comp (continuous_snd.sub (L₁.continuous.comp continuous_fst)))

/-- Existence of a `C¹` spacetime unit normal extension `N(s, y)` of
`boundaryOutwardUnitNormal (Φ s '' Ω₀) y` on an open neighborhood `W` of
`{t₀} ×ˢ frontier (Φ t₀ '' Ω₀)`. -/
theorem exists_evolvingOutwardNormalExtension (hn : 2 ≤ n) (Φ : ℝ → EuclDiff∞)
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {Ω₀ : Set Eucl} (hΩ₀ : IsCompactSmoothDomain Ω₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ univ)) :
    ∃ (W : Set (ℝ × Eucl)) (N : ℝ → Eucl → Eucl),
      IsOpen W ∧ ({t₀} ×ˢ frontier (Φ t₀ '' Ω₀)) ⊆ W ∧
      ContDiffOn ℝ 1 (Function.uncurry N) W ∧
      (∀ s y, (s, y) ∈ W → ‖N s y‖ = 1) ∧
      (∀ s y, (s, y) ∈ W → y ∈ frontier (Φ s '' Ω₀) →
        N s y = boundaryOutwardUnitNormal (Φ s '' Ω₀) y) := by
  have hk_inf : (1 : ℕ∞ω) ≤ WithTop.some (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨N₀, hN₀_cd, _, _, hN₀_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ₀.isSmoothBoundedDomain_interior
  let F : ℝ × Eucl → Eucl := fun p ↦ Φ p.1 p.2
  let G : ℝ × Eucl → ℝ × Eucl := fun p ↦ (p.1, Φ p.1 p.2)
  have hG_cd : ContDiffOn ℝ 2 G (I ×ˢ univ) := contDiffOn_fst.prodMk hΦ
  have hinv_cdAt : ∀ s ∈ I, ∀ y : Eucl,
      ContDiffAt ℝ 2 (fun q : ℝ × Eucl ↦ (q.1, (Φ q.1).symm q.2)) (s, y) := by
    intro s hs y; let z := (Φ s).symm y
    have hG_at : ContDiffAt ℝ 2 G (s, z) :=
      hG_cd.contDiffAt ((hI.prod isOpen_univ).mem_nhds (x := (s, z)) ⟨hs, trivial⟩)
    let L₁ : ℝ →L[ℝ] Eucl := (fderiv ℝ F (s, z)).comp (ContinuousLinearMap.inl ℝ ℝ _)
    let L₂ := fderivDiffeomorphCLE hk_inf (Φ s) z
    let eG := skewProdCLM L₁ L₂
    have hG_fd : HasFDerivAt G (eG : (ℝ × Eucl) →L[ℝ] _) (s, z) := by
      have hF_at := (hΦ.contDiffAt ((hI.prod isOpen_univ).mem_nhds (x := (s, z))
        ⟨hs, trivial⟩)).differentiableAt (by simp) |>.hasFDerivAt
      have hF_eq : fderiv ℝ F (s, z) =
          L₁.comp (ContinuousLinearMap.fst ℝ ℝ _) +
            (L₂ : _ →L[ℝ] _).comp (ContinuousLinearMap.snd ℝ ℝ _) := by
        have hL₂_eq : (L₂ : Eucl →L[ℝ] Eucl) =
            (fderiv ℝ F (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ Eucl) :=
          (hasFDerivAt_uncurry_snd (g := fun r w ↦ Φ r w) hF_at.differentiableAt).fderiv
        refine ContinuousLinearMap.ext fun ⟨τ, v⟩ ↦ ?_
        have hdecomp : ((τ, v) : ℝ × Eucl) =
            ContinuousLinearMap.inl ℝ ℝ _ τ + ContinuousLinearMap.inr ℝ ℝ _ v :=
          Prod.ext (by simp) (by simp)
        rw [hL₂_eq]; conv_lhs => rw [hdecomp, map_add]
        rfl
      exact ((ContinuousLinearMap.fst ℝ ℝ Eucl).hasFDerivAt.prodMk hF_at).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨τ, v⟩ ↦ Prod.ext rfl (by rw [hF_eq]; rfl))
    have hGsz : G (s, z) = (s, y) := Prod.ext rfl ((Φ s).apply_symm_apply y)
    have hstrict := hG_at.hasStrictFDerivAt hG_fd (by norm_num)
    let locInv := hstrict.localInverse G eG (s, z)
    have hloc : ContDiffAt ℝ 2 locInv (G (s, z)) := hG_at.to_localInverse hG_fd (by norm_num)
    have hright : ∀ᶠ q in 𝓝 (G (s, z)), G (locInv q) = q := hstrict.eventually_right_inverse
    rw [hGsz] at hloc hright
    refine hloc.congr_of_eventuallyEq ?_
    filter_upwards [hright] with ⟨r, y'⟩ hq
    have h1 : (locInv (r, y')).1 = r := congrArg Prod.fst hq
    have h2 : Φ r (locInv (r, y')).2 = y' := by
      have h2' : Φ (locInv (r, y')).1 (locInv (r, y')).2 = y' := congrArg Prod.snd hq
      rwa [h1] at h2'
    refine Prod.ext h1.symm ((Φ r).injective ?_)
    change Φ r ((Φ r).symm y') = Φ r (locInv (r, y')).2
    rw [(Φ r).apply_symm_apply, h2]
  let M : ℝ → Eucl → Eucl := fun s y ↦
    (Ring.inverse (fderiv ℝ (Φ s) ((Φ s).symm y))).adjoint (N₀ ((Φ s).symm y))
  let N : ℝ → Eucl → Eucl := fun s y ↦ ‖M s y‖⁻¹ • M s y
  let D₂F : ℝ × Eucl → Eucl →L[ℝ] Eucl :=
    fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ _)
  have hD₂F_cd : ContDiffOn ℝ 1 D₂F (I ×ˢ univ) :=
    ((ContinuousLinearMap.compL ℝ Eucl (ℝ × Eucl) Eucl).flip
      (ContinuousLinearMap.inr ℝ ℝ _)).contDiff.comp_contDiffOn
      (hΦ.fderiv_of_isOpen (hI.prod isOpen_univ) (by norm_num))
  have hM_cdAt : ∀ s ∈ I, ∀ y : Eucl, ContDiffAt ℝ 1 (Function.uncurry M) (s, y) := by
    intro s hs y; let invPair : ℝ × Eucl → ℝ × Eucl := fun q ↦ (q.1, (Φ q.1).symm q.2)
    have hinv_at : ContDiffAt ℝ 1 invPair (s, y) := (hinv_cdAt s hs y).of_le (by norm_num)
    have hD₂_at : ContDiffAt ℝ 1 (D₂F ∘ invPair) (s, y) :=
      (hD₂F_cd.contDiffAt ((hI.prod isOpen_univ).mem_nhds (x := invPair (s, y))
        ⟨hs, trivial⟩)).comp (s, y) hinv_at
    have hD₂_eq :
        (D₂F ∘ invPair) =ᶠ[𝓝 (s, y)] fun q ↦ fderiv ℝ (Φ q.1) ((Φ q.1).symm q.2) := by
      filter_upwards [continuousAt_fst.tendsto.eventually (hI.mem_nhds hs)] with
        ⟨r, y'⟩ (hr : r ∈ I)
      change D₂F (r, (Φ r).symm y') = fderiv ℝ (Φ r) ((Φ r).symm y')
      exact (hasFDerivAt_uncurry_snd (g := fun r' w ↦ Φ r' w)
        ((hΦ.contDiffAt ((hI.prod isOpen_univ).mem_nhds
          (x := (r, (Φ r).symm y')) ⟨hr, trivial⟩)).differentiableAt (by simp))).fderiv.symm
    have hfd_at :
        ContDiffAt ℝ 1 (fun q : ℝ × Eucl ↦ fderiv ℝ (Φ q.1) ((Φ q.1).symm q.2)) (s, y) :=
      hD₂_at.congr_of_eventuallyEq hD₂_eq.symm
    let u_sy := (isUnit_fderiv_diffeomorph hk_inf (Φ s) ((Φ s).symm y)).unit
    have hinvR_at : ContDiffAt ℝ 1
        (fun q : ℝ × Eucl ↦ Ring.inverse (fderiv ℝ (Φ q.1) ((Φ q.1).symm q.2))) (s, y) := by
      have hring : ContDiffAt ℝ 1 (Ring.inverse : (Eucl →L[ℝ] Eucl) → _)
          (fderiv ℝ (Φ s) ((Φ s).symm y)) := by
        rw [← (isUnit_fderiv_diffeomorph hk_inf (Φ s) ((Φ s).symm y)).unit_spec]
        exact (contDiffAt_ringInverse ℝ u_sy).of_le (le_top : (1 : ℕ∞ω) ≤ ω)
      exact hring.comp (s, y) hfd_at
    have hadj_at : ContDiffAt ℝ 1
        (fun q : ℝ × Eucl ↦ (Ring.inverse (fderiv ℝ (Φ q.1) ((Φ q.1).symm q.2))).adjoint) (s, y) :=
      (adjCLM.contDiff (n := 1)).contDiffAt.comp (s, y) hinvR_at
    have hN₀_at : ContDiffAt ℝ 1 (fun q : ℝ × Eucl ↦ N₀ ((Φ q.1).symm q.2)) (s, y) :=
      ((hN₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).comp (s, y)
        (contDiffAt_snd.comp (s, y) hinv_at)
    exact hadj_at.clm_apply hN₀_at
  let W : Set (ℝ × Eucl) :=
    (I ×ˢ univ) ∩ {q : ℝ × Eucl | ContDiffAt ℝ 1 (Function.uncurry N) q ∧ M q.1 q.2 ≠ 0}
  have hM_ne_fr : ∀ x ∈ frontier (Φ t₀ '' Ω₀), M t₀ x ≠ 0 := fun x hx ↦ by
    have hz : (Φ t₀).symm x ∈ frontier (interior Ω₀) := by
      rw [frontier_diffeomorph_image, ← hΩ₀.frontier_interior] at hx
      rcases hx with ⟨z, hz, hzx⟩; rwa [← hzx, (Φ t₀).symm_apply_apply]
    have hpos := norm_adjoint_ringInverse_fderiv_pos hn hΩ₀.isSmoothBoundedDomain_interior hk_inf
      (Φ t₀) hz
    dsimp only [M]; rw [hN₀_eq _ hz]; exact norm_ne_zero_iff.mp hpos.ne'
  have hW_open : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun q hq ↦ ?_
    have hIU : q ∈ I ×ˢ (univ : Set Eucl) := hq.1
    have hN_q : ContDiffAt ℝ 1 (Function.uncurry N) q := hq.2.1
    have hM_q : M q.1 q.2 ≠ 0 := hq.2.2
    filter_upwards [(hI.prod isOpen_univ).mem_nhds hIU, hN_q.eventually (by simp),
      (hM_cdAt q.1 hIU.1 q.2).continuousAt.eventually_ne hM_q] with p hp0 hp1 hp2
    exact ⟨hp0, hp1, hp2⟩
  refine ⟨W, N, hW_open, ?_, fun q hq ↦ hq.2.1.contDiffWithinAt, ?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨hs, hx⟩; rw [mem_singleton_iff] at hs; rcases hs.symm with rfl
    have hMne := hM_ne_fr x hx
    exact ⟨⟨ht₀, trivial⟩,
      (((hM_cdAt t₀ ht₀ x).norm ℝ hMne).inv (norm_ne_zero_iff.mpr hMne)).smul
        (hM_cdAt t₀ ht₀ x), hMne⟩
  · intro s y hsy; have hne : M s y ≠ 0 := hsy.2.2; dsimp only [N]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · intro s y _ hyfr
    have hz : (Φ s).symm y ∈ frontier (interior Ω₀) := by
      rw [frontier_diffeomorph_image, ← hΩ₀.frontier_interior] at hyfr
      rcases hyfr with ⟨z, hz, hzy⟩; rwa [← hzy, (Φ s).symm_apply_apply]
    have hbd := boundaryOutwardUnitNormal_diffeomorph_image hn hΩ₀.isSmoothBoundedDomain_interior
      hk_inf (Φ s) ((Φ s).symm y)
    rw [(Φ s).apply_symm_apply y] at hbd; dsimp only [N, M]; rw [hN₀_eq _ hz, ← hbd]

/-- **Commutator of material derivative and tangential gradient** (`[BGN-book, Lemma 38]`):
for `2 ≤ n`, a `C^∞` evolving diffeomorphism flow `Φ(t)` with velocity `u`, a compact
smooth-boundary domain `Ω₀`, and a `C²` spacetime function `ψ` near `(t₀, x₀)` with
`x₀ ∈ frontier (Φ t₀ '' Ω₀)`,
`∂^∘ (∇_{∂Ω} ψ)(t₀, x₀) - ∇_{∂Ω(t₀)} (∂^∘ ψ(t₀, ·))(x₀) =
  ⟪ν, ∇_{∂Ω(t₀)} u(t₀)(x₀) (∇_{∂Ω(t₀)} ψ(t₀)(x₀))⟫ ν -
  P_{∂Ω(t₀)}(x₀) ((Du(t₀)(x₀))* ∇_{∂Ω(t₀)} ψ(t₀)(x₀))`. -/
theorem circMaterialDeriv_tangentialGrad_comm (hn : 2 ≤ n) (Φ : ℝ → EuclDiff∞)
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {Ω₀ : Set Eucl} (hΩ₀ : IsCompactSmoothDomain Ω₀)
    (hΦ : ContDiffOn ℝ 2 (fun p : ℝ × Eucl ↦ Φ p.1 p.2) (I ×ˢ univ))
    (u : ℝ → Eucl → Eucl) (hu : ∀ t ∈ I, ∀ z, HasDerivAt (fun s ↦ Φ s z) (u t (Φ t z)) t)
    {Wψ : Set (ℝ × Eucl)} (hWψ : IsOpen Wψ)
    {x₀ : Eucl} (hx₀Wψ : (t₀, x₀) ∈ Wψ) (hx₀ : x₀ ∈ frontier (Φ t₀ '' Ω₀))
    {ψ : ℝ → Eucl → ℝ} (hψ : ContDiffOn ℝ 2 (Function.uncurry ψ) Wψ) :
    circMaterialDeriv Φ (fun s y ↦ tangentialGrad (Φ s '' Ω₀) (ψ s) y) t₀ x₀ -
      tangentialGrad (Φ t₀ '' Ω₀) (fun y ↦ circMaterialDeriv Φ ψ t₀ y) x₀ =
      ⟪boundaryOutwardUnitNormal (Φ t₀ '' Ω₀) x₀,
        boundaryTangentialDeriv (Φ t₀ '' Ω₀) (u t₀) x₀
          (tangentialGrad (Φ t₀ '' Ω₀) (ψ t₀) x₀)⟫_ℝ •
        boundaryOutwardUnitNormal (Φ t₀ '' Ω₀) x₀ -
      boundaryTangentialProj (Φ t₀ '' Ω₀) x₀
        ((fderiv ℝ (u t₀) x₀).adjoint (tangentialGrad (Φ t₀ '' Ω₀) (ψ t₀) x₀)) := by
  have hk_inf : (1 : ℕ∞ω) ≤ WithTop.some (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let Ωt₀ := Φ t₀ '' Ω₀
  have hΩt₀ : IsCompactSmoothDomain Ωt₀ := isCompactSmoothDomain_diffeomorph_image hΩ₀ (Φ t₀)
  have hx₀_fr : x₀ ∈ frontier (interior Ωt₀) := hΩt₀.frontier_interior.symm ▸ hx₀
  obtain ⟨W_N, N, hW_N, hfr_WN, hN_cd, _, hN_eq⟩ :=
    exists_evolvingOutwardNormalExtension hn Φ hI ht₀ hΩ₀ hΦ
  let W := W_N ∩ Wψ ∩ (I ×ˢ univ)
  have hW : IsOpen W := (hW_N.inter hWψ).inter (hI.prod isOpen_univ)
  have hx₀W : (t₀, x₀) ∈ W := ⟨⟨hfr_WN ⟨rfl, hx₀⟩, hx₀Wψ⟩, ⟨ht₀, trivial⟩⟩
  obtain ⟨_, hu_cd⟩ :=
    contDiffOn_velocity_at hk_inf Φ hI ht₀ isOpen_univ hΦ (fun t ht z _ ↦ hu t ht z)
  have hu_diff : DifferentiableAt ℝ (u t₀) x₀ :=
    (hu_cd.contDiffAt (((Φ t₀).toHomeomorph.isOpenMap univ isOpen_univ).mem_nhds
      ⟨(Φ t₀).symm x₀, trivial, (Φ t₀).apply_symm_apply x₀⟩)).differentiableAt one_ne_zero
  let ν := boundaryOutwardUnitNormal Ωt₀ x₀; let u₀ := u t₀ x₀; let Du₀ := fderiv ℝ (u t₀) x₀
  let g := spatialGrad (ψ t₀) x₀; let τ := tangentialGrad Ωt₀ (ψ t₀) x₀
  have hν_eq : N t₀ x₀ = ν := hN_eq t₀ x₀ hx₀W.1.1 hx₀
  have hν_norm : ‖ν‖ = 1 :=
    norm_boundaryOutwardUnitNormal hn hΩt₀.isSmoothBoundedDomain_interior hx₀_fr
  have hDuτ : boundaryTangentialDeriv Ωt₀ (u t₀) x₀ τ = Du₀ τ := by
    rw [boundaryTangentialDeriv_apply,
      boundaryTangentialProj_tangentialGrad hn hΩt₀.isSmoothBoundedDomain_interior (ψ t₀) x₀]
  have hvel_x₀ : HasDerivAt (fun s ↦ Φ s ((Φ t₀).symm x₀)) u₀ t₀ := by
    simpa [u₀, (Φ t₀).apply_symm_apply] using hu t₀ ht₀ ((Φ t₀).symm x₀)
  -- Step 1: Material derivative of the normal extension `N` at `(t₀, x₀)`
  have hN_dot : circMaterialDeriv Φ N t₀ x₀ = ⟪ν, Du₀.adjoint ν⟫_ℝ • ν - Du₀.adjoint ν := by
    let z₀ := (Φ t₀).symm x₀
    have hz₀_fr : z₀ ∈ frontier (interior Ω₀) := by
      have hx₀' := hx₀
      rw [frontier_diffeomorph_image, ← hΩ₀.frontier_interior] at hx₀'
      rcases hx₀' with ⟨z, hz, hzx⟩; dsimp only [z₀]; rwa [← hzx, (Φ t₀).symm_apply_apply]
    let m : ℝ → Eucl := fun s ↦
      (Ring.inverse (fderiv ℝ (Φ s) z₀)).adjoint (boundaryOutwardUnitNormal Ω₀ z₀)
    have hpos_m :=
      norm_adjoint_ringInverse_fderiv_pos hn hΩ₀.isSmoothBoundedDomain_interior hk_inf (Φ t₀) hz₀_fr
    have hm_ne : m t₀ ≠ 0 := norm_ne_zero_iff.mp hpos_m.ne'
    have hnorm_m_ne : ‖m t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hm_ne
    have hm_t0 : m t₀ = ‖m t₀‖ • ν := by
      have hbd := boundaryOutwardUnitNormal_diffeomorph_image hn hΩ₀.isSmoothBoundedDomain_interior
        hk_inf (Φ t₀) z₀
      have hbd' : ν = ‖m t₀‖⁻¹ • m t₀ := by
        simpa [Ωt₀, m, z₀, (Φ t₀).apply_symm_apply] using hbd
      rw [hbd', smul_smul, mul_inv_cancel₀ hnorm_m_ne, one_smul]
    have hΦ_fderiv_deriv : HasDerivAt (fun s ↦ fderiv ℝ (Φ s) z₀)
        (Du₀.comp (fderiv ℝ (Φ t₀) z₀)) t₀ := by
      obtain ⟨A, A', _, _, _, _, _, hA_eq, hA_deriv, _, _, hA't0⟩ :=
        spacetime_flow_deriv_pack hk_inf Φ hI ht₀ isOpen_univ hΦ
      have hx₀_univ : x₀ ∈ Φ t₀ '' univ := ⟨z₀, trivial, (Φ t₀).apply_symm_apply x₀⟩
      have hconst := hasDerivAt_const t₀ (fderiv ℝ (Φ t₀) z₀)
      have hcomp :=
        ((hA_deriv t₀ ht₀ x₀ hx₀_univ).clm_comp hconst).congr_deriv
          (by rw [ContinuousLinearMap.comp_zero, add_zero])
      have heq_f : (fun r ↦ (A r x₀).comp (fderiv ℝ (Φ t₀) z₀)) =ᶠ[𝓝 t₀]
          fun r ↦ fderiv ℝ (Φ r) z₀ := by
        filter_upwards [hI.mem_nhds ht₀] with r hr
        rw [← hA_eq r hr x₀ hx₀_univ, ← (Φ t₀).apply_symm_apply x₀,
          ← fderiv_diffeomorph_comp hk_inf (Φ t₀) ((Φ t₀).symm.trans (Φ r)) z₀]
        congr 1; ext z; simp
      have hderiv_eq : (A' t₀ x₀).comp (fderiv ℝ (Φ t₀) z₀) = Du₀.comp (fderiv ℝ (Φ t₀) z₀) := by
        rw [hA't0 x₀ hx₀_univ, spacetime_flow_deriv_at_t0 hk_inf Φ hI ht₀ isOpen_univ hΦ
          (fun t ht z _ ↦ hu t ht z) hx₀_univ]
      exact (hcomp.congr_of_eventuallyEq heq_f.symm).congr_deriv hderiv_eq
    let u₀_L := (isUnit_fderiv_diffeomorph hk_inf (Φ t₀) z₀).unit
    have hm_deriv : HasDerivAt m (-(Du₀.adjoint (m t₀))) t₀ := by
      refine (hasDerivAt_ringInverse_adjoint hΦ_fderiv_deriv u₀_L rfl
        (boundaryOutwardUnitNormal Ω₀ z₀)).congr_deriv ?_
      have hu₀_eq : fderiv ℝ (Φ t₀) z₀ = (u₀_L : Eucl →L[ℝ] Eucl) := rfl
      have hmul : (u₀_L : Eucl →L[ℝ] Eucl).comp (↑u₀_L⁻¹ : Eucl →L[ℝ] Eucl) =
          ContinuousLinearMap.id ℝ Eucl := u₀_L.mul_inv
      rw [ContinuousLinearMap.comp_assoc, hu₀_eq, hmul,
        ContinuousLinearMap.comp_id, map_neg, neg_apply,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
        ← Ring.inverse_unit u₀_L]; rfl
    have hnorm_deriv : HasDerivAt (fun s ↦ ‖m s‖) (-(‖m t₀‖ * ⟪ν, Du₀.adjoint ν⟫_ℝ)) t₀ := by
      refine (hasDerivAt_norm_vector hm_deriv hm_ne).congr_deriv ?_
      rw [hm_t0, inner_neg_right, map_smul, real_inner_smul_left, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hm_ne), hν_norm, mul_one]
      field_simp [hnorm_m_ne]
    have hinvnorm_deriv : HasDerivAt (fun s ↦ ‖m s‖⁻¹) (⟪ν, Du₀.adjoint ν⟫_ℝ / ‖m t₀‖) t₀ := by
      refine (hnorm_deriv.inv hnorm_m_ne).congr_deriv ?_
      field_simp [hnorm_m_ne]
    have hunit_deriv : HasDerivAt (fun s ↦ ‖m s‖⁻¹ • m s)
        (⟪ν, Du₀.adjoint ν⟫_ℝ • ν - Du₀.adjoint ν) t₀ := by
      refine (hinvnorm_deriv.smul hm_deriv).congr_deriv ?_
      rw [hm_t0, norm_smul, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hm_ne), hν_norm, mul_one,
        map_smul, smul_neg, smul_smul, inv_mul_cancel₀ hnorm_m_ne, one_smul, smul_smul,
        div_mul_cancel₀ _ hnorm_m_ne, sub_eq_add_neg]; abel
    have hN_path_eq : (fun s ↦ N s (Φ s z₀)) =ᶠ[𝓝 t₀] fun s ↦ ‖m s‖⁻¹ • m s := by
      have hcont : ContinuousAt (fun s : ℝ ↦ (s, Φ s z₀)) t₀ :=
        continuousAt_id.prodMk (by simpa [z₀] using hvel_x₀.continuousAt)
      have h0 : (t₀, Φ t₀ z₀) = (t₀, x₀) := Prod.ext rfl ((Φ t₀).apply_symm_apply x₀)
      filter_upwards [hcont.tendsto.eventually (h0 ▸ hW_N.mem_nhds hx₀W.1.1)] with s hs
      rw [hN_eq s (Φ s z₀) hs
          (frontier_diffeomorph_image (Φ s) Ω₀ ▸ ⟨z₀, hΩ₀.frontier_interior ▸ hz₀_fr, rfl⟩),
        boundaryOutwardUnitNormal_diffeomorph_image hn hΩ₀.isSmoothBoundedDomain_interior hk_inf
          (Φ s) z₀]
    rw [circMaterialDeriv_apply, show (Φ t₀).symm x₀ = z₀ from rfl,
      (hunit_deriv.congr_of_eventuallyEq hN_path_eq).deriv]
  -- Step 2: Material derivative of `tangentialGrad (Φ s '' Ω₀) (ψ s) y`
  let g_vec : ℝ → Eucl → Eucl := fun s y ↦ spatialGrad (ψ s) y
  let g_dot := circMaterialDeriv Φ g_vec t₀ x₀
  have hψ_at : ContDiffAt ℝ 2 (Function.uncurry ψ) (t₀, x₀) := hψ.contDiffAt (hWψ.mem_nhds hx₀Wψ)
  have hψ_diff : ∀ s y, (s, y) ∈ W → DifferentiableAt ℝ (Function.uncurry ψ) (s, y) :=
    fun _ _ hsy ↦ (hψ.contDiffAt (hWψ.mem_nhds hsy.1.2)).differentiableAt (by simp)
  have hg_cd : ContDiffOn ℝ 1 (Function.uncurry g_vec) W := by
    let dualInv :=
      (InnerProductSpace.toDual ℝ Eucl).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hD₂ψ_cd : ContDiffOn ℝ 1
        (fun p : ℝ × Eucl ↦ (fderiv ℝ (Function.uncurry ψ) p).comp (ContinuousLinearMap.inr ℝ ℝ _))
        W :=
      (((ContinuousLinearMap.compL ℝ Eucl (ℝ × Eucl) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ _)).contDiff.comp_contDiffOn
        ((hψ.mono (inter_subset_left.trans inter_subset_right)).fderiv_of_isOpen hW (by norm_num)))
    refine (dualInv.contDiff.comp_contDiffOn hD₂ψ_cd).congr fun p hp ↦ ?_
    have hsp := hasFDerivAt_uncurry_snd (hψ_diff p.1 p.2 hp)
    rw [Function.uncurry_apply_pair, show g_vec p.1 p.2 = spatialGrad (ψ p.1) p.2 from rfl,
      spatialGrad_eq_gradient, gradient, hsp.fderiv]; rfl
  have hg_dot_eq : g_dot = deriv (fun s ↦ g_vec s x₀) t₀ + fderiv ℝ (g_vec t₀) x₀ u₀ :=
    circMaterialDeriv_eq_add_fderiv Φ u hvel_x₀
      ((hg_cd.contDiffAt (hW.mem_nhds hx₀W)).differentiableAt one_ne_zero)
  let G_ext : ℝ × Eucl → Eucl := fun p ↦ g_vec p.1 p.2 - ⟪N p.1 p.2, g_vec p.1 p.2⟫_ℝ • N p.1 p.2
  have hN_diff : DifferentiableAt ℝ (Function.uncurry N) (t₀, x₀) :=
    (hN_cd.contDiffAt (hW_N.mem_nhds hx₀W.1.1)).differentiableAt one_ne_zero
  have hg_diff : DifferentiableAt ℝ (Function.uncurry g_vec) (t₀, x₀) :=
    (hg_cd.contDiffAt (hW.mem_nhds hx₀W)).differentiableAt one_ne_zero
  have hG_ext_eq : ∀ᶠ p : ℝ × Eucl in 𝓝 (t₀, x₀),
      p.2 ∈ frontier (Φ p.1 '' Ω₀) → tangentialGrad (Φ p.1 '' Ω₀) (ψ p.1) p.2 = G_ext p := by
    filter_upwards [hW_N.mem_nhds hx₀W.1.1] with p hp hpfr
    rw [tangentialGrad_eq_sub_normalDeriv, ← hN_eq p.1 p.2 hp hpfr]
  have hterm1 : circMaterialDeriv Φ (fun s y ↦ tangentialGrad (Φ s '' Ω₀) (ψ s) y) t₀ x₀ =
      g_dot - (⟪circMaterialDeriv Φ N t₀ x₀, g⟫_ℝ + ⟪ν, g_dot⟫_ℝ) • ν -
        ⟪ν, g⟫_ℝ • circMaterialDeriv Φ N t₀ x₀ := by
    rw [circMaterialDeriv_eq_of_extension Φ u hx₀ hvel_x₀
      (hg_diff.sub ((hN_diff.inner ℝ hg_diff).smul hN_diff)) hG_ext_eq]
    have hNt := (hasDerivAt_uncurry_fst hN_diff).differentiableAt
    have hgt := (hasDerivAt_uncurry_fst hg_diff).differentiableAt
    have hNx := (hasFDerivAt_uncurry_snd hN_diff).differentiableAt
    have hgx := (hasFDerivAt_uncurry_snd hg_diff).differentiableAt
    have ht_G : deriv (fun s ↦ (Function.uncurry g_vec -
        (fun x : ℝ × Eucl ↦ ⟪Function.uncurry N x, Function.uncurry g_vec x⟫_ℝ) •
          Function.uncurry N) (s, x₀)) t₀ =
        deriv (fun s ↦ g_vec s x₀) t₀ -
          (⟪deriv (fun s ↦ N s x₀) t₀, g⟫_ℝ + ⟪ν, deriv (fun s ↦ g_vec s x₀) t₀⟫_ℝ) • ν -
          ⟪ν, g⟫_ℝ • deriv (fun s ↦ N s x₀) t₀ := by
      have hd :=
        (hgt.hasDerivAt.sub ((hNt.hasDerivAt.inner ℝ hgt.hasDerivAt).smul hNt.hasDerivAt)).deriv
      change deriv ((fun s ↦ g_vec s x₀) -
        (fun t ↦ ⟪N t x₀, g_vec t x₀⟫_ℝ) • fun s ↦ N s x₀) t₀ = _
      rw [hd, hν_eq]; module
    have hx_G : fderiv ℝ (fun y ↦ (Function.uncurry g_vec -
        (fun x : ℝ × Eucl ↦ ⟪Function.uncurry N x, Function.uncurry g_vec x⟫_ℝ) •
          Function.uncurry N) (t₀, y)) x₀ u₀ =
        fderiv ℝ (g_vec t₀) x₀ u₀ -
          (⟪fderiv ℝ (N t₀) x₀ u₀, g⟫_ℝ + ⟪ν, fderiv ℝ (g_vec t₀) x₀ u₀⟫_ℝ) • ν -
          ⟪ν, g⟫_ℝ • fderiv ℝ (N t₀) x₀ u₀ := by
      have hfd :=
        (hgx.hasFDerivAt.sub
          ((hNx.hasFDerivAt.inner ℝ hgx.hasFDerivAt).smul hNx.hasFDerivAt)).fderiv
      change fderiv ℝ (g_vec t₀ - (fun y ↦ ⟪N t₀ y, g_vec t₀ y⟫_ℝ) • N t₀) x₀ u₀ = _
      rw [hfd]
      simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, hν_eq]
      module
    rw [ht_G, hx_G, hg_dot_eq, circMaterialDeriv_eq_add_fderiv Φ u hvel_x₀ hN_diff]
    simp only [inner_add_left, inner_add_right, add_smul, smul_add]; module
  -- Step 3: Tangential gradient of `y ↦ circMaterialDeriv Φ ψ t₀ y` at `x₀`
  let h_ext : Eucl → ℝ := fun y ↦ deriv (fun s ↦ ψ s y) t₀ + ⟪spatialGrad (ψ t₀) y, u t₀ y⟫_ℝ
  have h_circ_eq_hext : ∀ y, (t₀, y) ∈ W → circMaterialDeriv Φ ψ t₀ y = h_ext y := fun y hyW ↦ by
    have hvel_y : HasDerivAt (fun s ↦ Φ s ((Φ t₀).symm y)) (u t₀ y) t₀ := by
      simpa [(Φ t₀).apply_symm_apply] using hu t₀ ht₀ ((Φ t₀).symm y)
    rw [circMaterialDeriv_eq_add_fderiv Φ u hvel_y (hψ_diff t₀ y hyW)]
    dsimp only [h_ext]
    rw [(hasGradientAt_iff_hasFDerivAt.mp
        (hasFDerivAt_uncurry_snd (hψ_diff t₀ y hyW)).differentiableAt.hasGradientAt).fderiv,
      InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Eucl), spatialGrad_eq_gradient]
  have hopen_t0 : IsOpen {y | (t₀, y) ∈ W} :=
    (continuous_const.prodMk continuous_id).isOpen_preimage W hW
  have hdt_cd : ContDiffOn ℝ 1 (fun y ↦ deriv (fun s ↦ ψ s y) t₀) {y | (t₀, y) ∈ W} := by
    have hD₁ψ_cd : ContDiffOn ℝ 1
        (fun p : ℝ × Eucl ↦ fderiv ℝ (Function.uncurry ψ) p (1, 0)) W :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp_contDiffOn
        ((hψ.mono (inter_subset_left.trans inter_subset_right)).fderiv_of_isOpen hW (by norm_num))
    exact (hD₁ψ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy ↦ hy)).congr fun y hy ↦ (hasDerivAt_uncurry_fst (hψ_diff t₀ y hy)).deriv
  have hdt_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x₀ :=
    (hdt_cd.contDiffAt (hopen_t0.mem_nhds hx₀W)).differentiableAt one_ne_zero
  have hg_t0_diff : DifferentiableAt ℝ (g_vec t₀) x₀ :=
    (hasFDerivAt_uncurry_snd hg_diff).differentiableAt
  have h_hext_diff : DifferentiableAt ℝ h_ext x₀ := hdt_diff.add (hg_t0_diff.inner ℝ hu_diff)
  have h_hext_grad : spatialGrad h_ext x₀ = g_dot + Du₀.adjoint g := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [spatialGrad_eq_gradient, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Eucl),
      ← (hasGradientAt_iff_hasFDerivAt.mp h_hext_diff.hasGradientAt).fderiv,
      show h_ext = (fun y ↦ deriv (fun s ↦ ψ s y) t₀) + fun y ↦ ⟪g_vec t₀ y, u t₀ y⟫_ℝ from rfl,
      (hdt_diff.hasFDerivAt.add (hg_t0_diff.hasFDerivAt.inner ℝ hu_diff.hasFDerivAt)).fderiv]
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    have hsymm_tw : fderiv ℝ (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x₀ w =
        ⟪deriv (fun s ↦ g_vec s x₀) t₀, w⟫_ℝ := by
      have hDF_at : HasFDerivAt (fderiv ℝ (Function.uncurry ψ))
          (fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (t₀, x₀)) (t₀, x₀) :=
        ((hψ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have h1 : HasFDerivAt (fun y ↦ deriv (fun s ↦ ψ s y) t₀)
          ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp
            ((fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ _))) x₀ := by
        refine ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp x₀
          (hDF_at.comp x₀ (hasFDerivAt_prodMk_right t₀ x₀))).congr_of_eventuallyEq ?_
        filter_upwards [hopen_t0.mem_nhds hx₀W] with y hy
        exact (hasDerivAt_uncurry_fst (hψ_diff t₀ y hy)).deriv
      have h2 : HasDerivAt (fun s ↦ ⟪g_vec s x₀, w⟫_ℝ)
          (fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (t₀, x₀) (1, 0) (0, w)) t₀ := by
        have hpath : HasDerivAt (fun s : ℝ ↦ (s, x₀)) (1, 0) t₀ := by
          simpa using (hasFDerivAt_prodMk_left t₀ x₀).hasDerivAt
        refine ((ContinuousLinearMap.apply ℝ ℝ (0, w)).hasFDerivAt.comp_hasDerivAt t₀
          (hDF_at.comp_hasDerivAt t₀ hpath)).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_id.prodMk continuous_const).isOpen_preimage W hW
          |>.mem_nhds hx₀W] with s hs
        have hsp := hasFDerivAt_uncurry_snd (hψ_diff s x₀ hs)
        change ⟪spatialGrad (ψ s) x₀, w⟫_ℝ = _
        rw [spatialGrad_eq_gradient, gradient, InnerProductSpace.toDual_symm_apply, hsp.fderiv]; rfl
      have hdt_gw : deriv (fun s ↦ ⟪g_vec s x₀, w⟫_ℝ) t₀ =
          ⟪deriv (fun s ↦ g_vec s x₀) t₀, w⟫_ℝ := by
        simpa [(hasDerivAt_uncurry_fst hg_diff).deriv] using
          ((hasDerivAt_uncurry_fst hg_diff).inner ℝ (hasDerivAt_const t₀ w)).deriv
      rw [h1.fderiv, ← hdt_gw, h2.deriv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.inr_apply]
      exact IsSymmSndFDerivAt.eq (hψ_at.isSymmSndFDerivAt (by simp)) (0, w) (1, 0)
    have hsymm_ww : ⟪fderiv ℝ (g_vec t₀) x₀ w, u₀⟫_ℝ = ⟪fderiv ℝ (g_vec t₀) x₀ u₀, w⟫_ℝ := by
      have hψt₀_at : ContDiffAt ℝ 2 (ψ t₀) x₀ :=
        hψ_at.comp x₀ (contDiff_const.prodMk contDiff_id).contDiffAt
      let dualInv :=
        (InnerProductSpace.toDual ℝ Eucl).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hcomp : fderiv ℝ (g_vec t₀) x₀ = dualInv.comp (fderiv ℝ (fderiv ℝ (ψ t₀)) x₀) := by
        rw [show g_vec t₀ = dualInv ∘ fderiv ℝ (ψ t₀) from
          funext fun y ↦ spatialGrad_eq_gradient (ψ t₀) y]
        have hfd_diff :=
          ((hψt₀_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        exact (dualInv.hasFDerivAt.comp x₀ hfd_diff).fderiv
      have heval : ∀ v₁ v₂, ⟪fderiv ℝ (g_vec t₀) x₀ v₁, v₂⟫_ℝ =
          fderiv ℝ (fderiv ℝ (ψ t₀)) x₀ v₁ v₂ := fun v₁ v₂ ↦ by rw [hcomp]; simp [dualInv]
      rw [heval w u₀, heval u₀ w]
      exact IsSymmSndFDerivAt.eq (hψt₀_at.isSymmSndFDerivAt (by simp)) w u₀
    rw [hsymm_tw, real_inner_comm ((fderiv ℝ (u t₀) x₀) w) (g_vec t₀ x₀), hsymm_ww,
      ← ContinuousLinearMap.adjoint_inner_right, real_inner_comm (Du₀.adjoint g) w,
      inner_add_left, hg_dot_eq, inner_add_left]; ring
  have hterm2 : tangentialGrad Ωt₀ (fun y ↦ circMaterialDeriv Φ ψ t₀ y) x₀ =
      boundaryTangentialProj Ωt₀ x₀ g_dot + boundaryTangentialProj Ωt₀ x₀ (Du₀.adjoint g) := by
    have hcirc_diff : DifferentiableAt ℝ (fun y ↦ circMaterialDeriv Φ ψ t₀ y) x₀ :=
      h_hext_diff.congr_of_eventuallyEq
        (by filter_upwards [hopen_t0.mem_nhds hx₀W] with y hy; exact h_circ_eq_hext y hy)
    have heq_fr : ∀ᶠ y in 𝓝 x₀, y ∈ frontier (interior Ωt₀) →
        circMaterialDeriv Φ ψ t₀ y = h_ext y := by
      filter_upwards [hopen_t0.mem_nhds hx₀W] with y hy _; exact h_circ_eq_hext y hy
    rw [tangentialGrad_eq_of_eqOn_frontier hn hΩt₀.isSmoothBoundedDomain_interior hx₀_fr
        hcirc_diff h_hext_diff heq_fr,
      tangentialGrad_apply, h_hext_grad, map_add]
  -- Step 4: Combine Steps 1, 2, 3
  rw [hterm1, hterm2, hN_dot, hDuτ]
  have hg_decomp : g = τ + ⟪ν, g⟫_ℝ • ν :=
    spatialGrad_eq_tangentialGrad_add_normal Ωt₀ (ψ t₀) x₀
  have hproj_gdot : boundaryTangentialProj Ωt₀ x₀ g_dot = g_dot - ⟪ν, g_dot⟫_ℝ • ν :=
    boundaryTangentialProj_apply Ωt₀ x₀ g_dot
  have hproj_adjg : boundaryTangentialProj Ωt₀ x₀ (Du₀.adjoint g) =
      boundaryTangentialProj Ωt₀ x₀ (Du₀.adjoint τ) +
        ⟪ν, g⟫_ℝ • (Du₀.adjoint ν - ⟪ν, Du₀.adjoint ν⟫_ℝ • ν) := by
    conv_lhs => rw [hg_decomp, map_add, map_smul, map_add, map_smul]
    rw [boundaryTangentialProj_apply Ωt₀ x₀ (Du₀.adjoint ν)]
  have hinner_Ndot_g : ⟪⟪ν, Du₀.adjoint ν⟫_ℝ • ν - Du₀.adjoint ν, g⟫_ℝ = -⟪ν, Du₀ τ⟫_ℝ := by
    have hντ : ⟪ν, τ⟫_ℝ = 0 := by
      dsimp only [τ, ν]
      rw [tangentialGrad_apply, boundaryTangentialProj_apply, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm]; ring
    conv_lhs => rw [hg_decomp]
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one, hντ, mul_zero, zero_add,
      real_inner_comm ((ContinuousLinearMap.adjoint Du₀) ν) ν,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]; ring
  rw [hproj_gdot, hproj_adjg, hinner_Ndot_g]; module

end NormalExtensionsAndCommutator

end SmoothBoundary

end
