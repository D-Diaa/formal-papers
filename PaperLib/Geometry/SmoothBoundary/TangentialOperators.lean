module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Geometry.SmoothBoundary.FirstVariation

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Tangential Gradient, Intrinsic Surface Laplacian, and Tangential Matrix Gradient

This module develops intrinsic, extension-independent first- and second-order tangential
differential operators on compact smooth-boundary Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`,
`IsCompactSmoothDomain Ω`):

1. **Tangential gradient (`tangentialGrad`)**: `P_∂Ω(∇f)`, linearity, product and chain rules,
   orthogonality to `boundaryOutwardUnitNormal`, intrinsic boundary invariance along `frontier Ω`,
   and compactly supported smooth ambient extensions.
2. **Surface Laplacian (`surfaceLaplacian`)**: extension-independent Laplace–Beltrami operator
   `Δf - ⟨D(∇f) ν_out, ν_out⟩ - H_out ⟨∇f, ν_out⟩`, proven equal to `div_∂Ω` of any `C¹`
   extension of `∇_∂Ω f`, intrinsically invariant along `frontier Ω`, continuous and integrable
   on compact smooth boundaries.
3. **Explicit round-sphere evaluations** on `closedBall 0 1`.

## Main declarations

* `SmoothBoundary.tangentialGrad`, `SmoothBoundary.tangentialGrad_eq_of_eqOn_frontier`
* `SmoothBoundary.exists_smooth_tangentialGradExtension`
* `SmoothBoundary.surfaceLaplacian`, `SmoothBoundary.surfaceLaplacian_eq_of_eqOn_frontier`
* `SmoothBoundary.continuousOn_surfaceLaplacian`, `SmoothBoundary.integrable_surfaceLaplacian`
* `SmoothBoundary.tangentialGrad_coord_closedBall`
* `SmoothBoundary.surfaceLaplacian_coord_closedBall`
-/

public section

noncomputable section

namespace SmoothBoundary

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open PaperLib.Analysis.PDE TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix

/-! ### Auxiliary Euclidean Coordinate and Calculus Helpers -/

section AuxHelpers

variable {n : ℕ}

private theorem fderiv_coord_apply
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ F y i) x v = fderiv ℝ F x v i := by
  change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i : _ →L[ℝ] ℝ) ∘ F) x v = _
  rw [((EuclideanSpace.proj (𝕜 := ℝ) i : _ →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv]
  rfl

private theorem euclid_inner_eq_sum (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private theorem divVec_eq_spatialDiv (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    divVec F x = spatialDiv F x := by
  rw [divVec_eq_sum_single hF, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_proj i i hF, partialDeriv_apply, fderiv_coord_apply hF]

private theorem isCompact_frontier_of_compactSmooth
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    IsCompact (frontier Ω) :=
  hΩ.isCompact.of_isClosed_subset isClosed_frontier hΩ.frontier_subset

private theorem isFiniteMeasure_surface (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    IsFiniteMeasure (surfaceMeasure Ω) := by
  rw [← hΩ.surfaceMeasure_interior]
  exact isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior

private theorem ae_surface_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    ∀ᵐ x ∂(surfaceMeasure Ω), x ∈ frontier Ω :=
  ae_surfaceMeasure_frontier Ω

private theorem contDiffAt_spatialGrad {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ k f x) (hm : m + 1 ≤ k) :
    ContDiffAt ℝ m (spatialGrad f) x := by
  have hEq : spatialGrad f =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap) ∘
        fderiv ℝ f := funext fun y ↦ spatialGrad_eq_gradient f y
  rw [hEq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
    (hf.fderiv_right hm)

private theorem contDiff_spatialGrad_of_open {m k : WithTop ℕ∞}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f W) (hm : m + 1 ≤ k) :
    ContDiffOn ℝ m (spatialGrad f) W :=
  fun _ hx ↦ (contDiffAt_spatialGrad (hf.contDiffAt (hW.mem_nhds hx)) hm).contDiffWithinAt

private theorem fderiv_spatialGrad_inner_symm {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (spatialGrad ψ) x u, v⟫_ℝ = ⟪fderiv ℝ (spatialGrad ψ) x v, u⟫_ℝ := by
  let dualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hsg_eq : spatialGrad ψ = dualInv ∘ fderiv ℝ ψ :=
    funext fun y ↦ spatialGrad_eq_gradient ψ y
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hcomp : fderiv ℝ (spatialGrad ψ) x = dualInv.comp (fderiv ℝ (fderiv ℝ ψ) x) := by
    rw [hsg_eq]
    exact (dualInv.hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
  have heval : ∀ w₁ w₂, ⟪fderiv ℝ (spatialGrad ψ) x w₁, w₂⟫_ℝ =
      fderiv ℝ (fderiv ℝ ψ) x w₁ w₂ := fun w₁ w₂ ↦ by
    rw [hcomp]
    simp [dualInv]
  rw [heval u v, heval v u]
  exact IsSymmSndFDerivAt.eq (hψ.isSymmSndFDerivAt (by simp)) u v

private theorem continuousOn_laplacian_of_contDiffOn {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f W) :
    ContinuousOn (Laplacian.laplacian f) W := by
  have hcd : ContDiffOn ℝ 0 (fun y ↦ ∑ i : Fin n, partialDeriv i (partialDeriv i f) y) W :=
    ContDiffOn.sum fun i _ ↦
    ContDiffOn.partialDeriv (ContDiffOn.partialDeriv hf hW (m := 1) (by norm_num) i) hW
      (m := 0) (by norm_num) i
  exact hcd.continuousOn.congr fun y hy ↦
    laplacian_eq_sum_partialDeriv_of_contDiffAt (hf.contDiffAt (hW.mem_nhds hy))

private theorem exists_contDiff_cutoff_eqOn_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {k : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f W) :
    ∃ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (fCut : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ frontier Ω, χ x = 1) ∧ ContDiff ℝ k fCut ∧
      ∀ x ∈ frontier Ω, fCut =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ_cmd, hχ_eq1, hχ_supp, hχ_W, _⟩ :=
    (isCompact_frontier_of_compactSmooth hΩ).exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hW hsub
  have hχ_cd : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp hχ_cmd
  let fCut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * f x
  have hfCut_cd : ContDiff ℝ k fCut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxW : x ∈ W
    · exact ((hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).mul
        (hf.contDiffAt (hW.mem_nhds hxW))
    · have hev : fCut =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
          fun h ↦ hxW (hχ_W h)] with y hy
        simp [fCut, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨χ, fCut, hχ_cd, hχ_supp, fun x hx ↦ hχ_eq1.self_of_nhdsSet x hx, hfCut_cd,
    fun x hx ↦ ?_⟩
  filter_upwards [mem_nhdsSet_iff_forall.mp hχ_eq1 x hx] with y hy
  simp [fCut, hy]

end AuxHelpers

/-! ### Tangential Gradient -/

section TangentialGrad

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Tangential gradient `∇_∂Ω f(x) = P_∂Ω(x)(∇ f(x))` along the boundary of `Ω ⊆ ℝⁿ`. -/
def tangentialGrad (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  boundaryTangentialProj Ω x (spatialGrad f x)

theorem tangentialGrad_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGrad Ω f x = boundaryTangentialProj Ω x (spatialGrad f x) := by
  rw [tangentialGrad]

@[grind =]
theorem tangentialGrad_apply (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGrad Ω f x = boundaryTangentialProj Ω x (spatialGrad f x) :=
  tangentialGrad_def Ω f x

@[simp]
theorem tangentialGrad_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGrad (interior Ω) f x = tangentialGrad Ω f x := by
  rw [tangentialGrad_def, tangentialGrad_def, boundaryTangentialProj_interior]

@[simp]
theorem tangentialGrad_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGrad Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  have h0 : spatialGrad (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by ext i; simp
  rw [tangentialGrad_def, h0, map_zero]

@[simp]
theorem tangentialGrad_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGrad Ω (fun _ ↦ c) x = 0 := by
  have hc : spatialGrad (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by ext i; simp
  rw [tangentialGrad_def, hc, map_zero]

theorem tangentialGrad_eq_sub_normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGrad Ω f x =
      spatialGrad f x -
        ⟪boundaryOutwardUnitNormal Ω x, spatialGrad f x⟫_ℝ • boundaryOutwardUnitNormal Ω x := by
  rw [tangentialGrad_def, boundaryTangentialProj_apply]

theorem spatialGrad_eq_tangentialGrad_add_normal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialGrad f x =
      tangentialGrad Ω f x +
        ⟪boundaryOutwardUnitNormal Ω x, spatialGrad f x⟫_ℝ • boundaryOutwardUnitNormal Ω x := by
  rw [tangentialGrad_eq_sub_normalDeriv, sub_add_cancel]

theorem inner_tangentialGrad_outwardUnitNormal (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (interior Ω)) :
    ⟪tangentialGrad Ω f x, boundaryOutwardUnitNormal Ω x⟫_ℝ = 0 := by
  rw [tangentialGrad_def]
  exact inner_boundaryTangentialProj_boundaryOutwardUnitNormal hn hΩ hx _

theorem inner_outwardUnitNormal_tangentialGrad (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (interior Ω)) :
    ⟪boundaryOutwardUnitNormal Ω x, tangentialGrad Ω f x⟫_ℝ = 0 := by
  rw [tangentialGrad_def]
  exact inner_boundaryOutwardUnitNormal_boundaryTangentialProj hn hΩ hx _

theorem boundaryTangentialProj_tangentialGrad (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryTangentialProj Ω x (tangentialGrad Ω f x) = tangentialGrad Ω f x := by
  rw [tangentialGrad_def]
  exact boundaryTangentialProj_idem hn hΩ x _

theorem inner_spatialGrad_boundaryTangentialProj (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪tangentialGrad Ω f x, v⟫_ℝ = ⟪spatialGrad f x, boundaryTangentialProj Ω x v⟫_ℝ := by
  rw [tangentialGrad_def]
  exact inner_boundaryTangentialProj_left Ω x _ v

theorem inner_tangentialGrad_eq_boundaryTangentialDeriv (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪tangentialGrad Ω f x, v⟫_ℝ = boundaryTangentialDeriv Ω f x v := by
  rw [inner_spatialGrad_boundaryTangentialProj, spatialGrad_eq_gradient,
    boundaryTangentialDeriv_apply]
  exact DFunLike.congr_fun
    ((hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv.symm) _

theorem inner_tangentialGrad_eq_inner_spatialGrad_of_tangent (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {x v : EuclideanSpace ℝ (Fin n)}
    (hv : ⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ = 0) :
    ⟪tangentialGrad Ω f x, v⟫_ℝ = ⟪spatialGrad f x, v⟫_ℝ := by
  rw [inner_spatialGrad_boundaryTangentialProj,
    boundaryTangentialProj_eq_self_of_inner_eq_zero hv]

theorem tangentialGrad_neg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGrad Ω (fun y ↦ -f y) x = -tangentialGrad Ω f x := by
  rw [tangentialGrad_def, tangentialGrad_def, ← map_neg]
  congr 1; ext i; rw [spatialGrad_apply, partialDeriv_neg, PiLp.neg_apply, spatialGrad_apply]

theorem tangentialGrad_add (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tangentialGrad Ω (fun y ↦ f y + g y) x = tangentialGrad Ω f x + tangentialGrad Ω g x := by
  rw [tangentialGrad_def, tangentialGrad_def, tangentialGrad_def, ← map_add]
  congr 1; ext i; rw [spatialGrad_apply, partialDeriv_add i hf hg, PiLp.add_apply,
    spatialGrad_apply, spatialGrad_apply]

theorem tangentialGrad_sub (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tangentialGrad Ω (fun y ↦ f y - g y) x = tangentialGrad Ω f x - tangentialGrad Ω g x := by
  rw [tangentialGrad_def, tangentialGrad_def, tangentialGrad_def, ← map_sub]
  congr 1; ext i; rw [spatialGrad_apply, partialDeriv_sub i hf hg, PiLp.sub_apply,
    spatialGrad_apply, spatialGrad_apply]

theorem tangentialGrad_const_smul (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    tangentialGrad Ω (fun y ↦ c * f y) x = c • tangentialGrad Ω f x := by
  rw [tangentialGrad_def, tangentialGrad_def, ← map_smul]
  congr 1; ext i; rw [spatialGrad_apply, show (fun y ↦ c * f y) = fun y ↦ c • f y from rfl,
    partialDeriv_const_smul i c hf, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply]

theorem tangentialGrad_fun_mul (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tangentialGrad Ω (fun y ↦ f y * g y) x =
      g x • tangentialGrad Ω f x + f x • tangentialGrad Ω g x := by
  rw [tangentialGrad_def, tangentialGrad_def, tangentialGrad_def, ← map_smul, ← map_smul,
    ← map_add]
  congr 1; ext i
  rw [spatialGrad_apply, partialDeriv_fun_mul i hf hg, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, spatialGrad_apply, spatialGrad_apply]
  ring

theorem tangentialGrad_comp_real (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {g : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    tangentialGrad Ω (fun y ↦ g (f y)) x = deriv g (f x) • tangentialGrad Ω f x := by
  rw [tangentialGrad_def, tangentialGrad_def, ← map_smul]
  congr 1
  rw [spatialGrad_eq_gradient, spatialGrad_eq_gradient]
  exact hg.hasDerivAt.comp_hasGradientAt hf.hasGradientAt |>.gradient

/-- **Intrinsic boundary invariance of `tangentialGrad`**: two functions differentiable at
`x ∈ frontier (interior Ω)` that agree on `frontier (interior Ω)` near `x` have equal tangential
gradients at `x`. -/
theorem tangentialGrad_eq_of_eqOn_frontier (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → f₁ y = f₂ y) :
    tangentialGrad Ω f₁ x = tangentialGrad Ω f₂ x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_tangentialGrad_eq_boundaryTangentialDeriv Ω h₁ v,
    inner_tangentialGrad_eq_boundaryTangentialDeriv Ω h₂ v,
    boundaryTangentialDeriv_eq_of_eqOn_frontier hn hΩ hx h₁ h₂ heq]

/-- A `C^{m+1}` function on an open neighborhood `W` of `frontier Ω` admits a global `Cᵐ`
compactly supported ambient extension of `tangentialGrad Ω f`. -/
theorem exists_smooth_tangentialGradExtension (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {m k : ℕ∞} (hm : m + 1 ≤ k) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ k f W) :
    ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ m G ∧ HasCompactSupport G ∧
      (∀ x ∈ frontier Ω, G x = tangentialGrad Ω f x) ∧
      (∀ x ∈ frontier Ω, ⟪G x, boundaryOutwardUnitNormal Ω x⟫_ℝ = 0) := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  obtain ⟨χ, fCut, hχ_cd, hχ_supp, hχ_one, hfCut_cd, hfCut_eq⟩ :=
    exists_contDiff_cutoff_eqOn_frontier hΩ hW hsub hf
  have hgrad_cd : ContDiff ℝ m (spatialGrad fCut) := by
    have hEq : spatialGrad fCut =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap) ∘
          fderiv ℝ fCut := funext fun y ↦ spatialGrad_eq_gradient fCut y
    rw [hEq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hfCut_cd.fderiv_right (by exact_mod_cast hm))
  have hN_cd' : ContDiff ℝ m N := hN_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ χ y • (spatialGrad fCut y - ⟪N y, spatialGrad fCut y⟫_ℝ • N y)
  have hG_cd : ContDiff ℝ m G :=
    (hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).smul
      (hgrad_cd.sub ((hN_cd'.inner ℝ hgrad_cd).smul hN_cd'))
  have hG_supp : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact hχ_supp fun y hy ↦
      subset_tsupport χ fun h0 ↦ hy (by simp [G, h0])
  refine ⟨G, hG_cd, hG_supp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxfr : x ∈ frontier (interior Ω) := hΩ.frontier_interior.symm ▸ hx
    have hgrad_eq : spatialGrad fCut x = spatialGrad f x := by
      rw [spatialGrad_eq_gradient, spatialGrad_eq_gradient, (hfCut_eq x hx).gradient_eq]
    rw [show G x = spatialGrad f x - ⟪boundaryOutwardUnitNormal Ω x, spatialGrad f x⟫_ℝ •
        boundaryOutwardUnitNormal Ω x by simp [G, hχ_one x hx, hgrad_eq, hN_eq x hxfr],
      ← tangentialGrad_eq_sub_normalDeriv]
  · have hxfr : x ∈ frontier (interior Ω) := hΩ.frontier_interior.symm ▸ hx
    have hnorm : ‖boundaryOutwardUnitNormal Ω x‖ = 1 :=
      norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hxfr
    rw [show G x = spatialGrad fCut x - ⟪boundaryOutwardUnitNormal Ω x, spatialGrad fCut x⟫_ℝ •
        boundaryOutwardUnitNormal Ω x by simp [G, hχ_one x hx, hN_eq x hxfr],
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow,
      mul_one, real_inner_comm, sub_self]

theorem continuousOn_tangentialGrad (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f W) :
    ContinuousOn (tangentialGrad Ω f) (frontier Ω) := by
  obtain ⟨G, hG_cd, _, hG_eq, _⟩ :=
    exists_smooth_tangentialGradExtension hn hΩ hW hsub (m := 0) (by norm_num) hf
  exact hG_cd.continuous.continuousOn.congr fun x hx ↦ (hG_eq x hx).symm

theorem integrable_tangentialGrad (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f W) :
    Integrable (tangentialGrad Ω f) (surfaceMeasure Ω) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surface hn hΩ
  obtain ⟨G, hG_cd, _, hG_eq, _⟩ :=
    exists_smooth_tangentialGradExtension hn hΩ hW hsub (m := 0) (by norm_num) hf
  obtain ⟨C, hC⟩ := (isCompact_frontier_of_compactSmooth hΩ).exists_bound_of_continuousOn
    hG_cd.continuous.continuousOn
  refine ((integrable_const C).mono' hG_cd.continuous.aestronglyMeasurable ?_).congr ?_
  · filter_upwards [ae_surface_frontier] with x hx using hC x hx
  · filter_upwards [ae_surface_frontier] with x hx using hG_eq x hx

end TangentialGrad

/-! ### Intrinsic Surface Laplacian (`Δ_∂Ω`) -/

section SurfaceLaplacian

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Intrinsic Laplace–Beltrami operator `Δ_∂Ω f` along `∂Ω`, defined extension-independently via
`Δ f - ⟨D(∇ f) ν_out, ν_out⟩ - H_out ⟨∇ f, ν_out⟩`. -/
def surfaceLaplacian (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Laplacian.laplacian f x -
    ⟪fderiv ℝ (spatialGrad f) x (boundaryOutwardUnitNormal Ω x),
      boundaryOutwardUnitNormal Ω x⟫_ℝ -
    boundaryMeanCurvature Ω x * ⟪spatialGrad f x, boundaryOutwardUnitNormal Ω x⟫_ℝ

theorem surfaceLaplacian_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceLaplacian Ω f x =
      Laplacian.laplacian f x -
        ⟪fderiv ℝ (spatialGrad f) x (boundaryOutwardUnitNormal Ω x),
          boundaryOutwardUnitNormal Ω x⟫_ℝ -
        boundaryMeanCurvature Ω x * ⟪spatialGrad f x, boundaryOutwardUnitNormal Ω x⟫_ℝ := by
  rw [surfaceLaplacian]

@[grind =]
theorem surfaceLaplacian_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceLaplacian Ω f x =
      Laplacian.laplacian f x -
        ⟪fderiv ℝ (spatialGrad f) x (boundaryOutwardUnitNormal Ω x),
          boundaryOutwardUnitNormal Ω x⟫_ℝ -
        boundaryMeanCurvature Ω x * ⟪spatialGrad f x, boundaryOutwardUnitNormal Ω x⟫_ℝ :=
  surfaceLaplacian_def Ω f x

@[simp]
theorem surfaceLaplacian_interior (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceLaplacian (interior Ω) f x = surfaceLaplacian Ω f x := by
  simp [surfaceLaplacian_apply]

@[simp]
theorem surfaceLaplacian_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceLaplacian Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  rw [surfaceLaplacian_apply, show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
    InnerProductSpace.laplacian_const]
  have h0 : spatialGrad (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 := by ext y i; simp
  simp [h0]

@[simp]
theorem surfaceLaplacian_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    surfaceLaplacian Ω (fun _ ↦ c) x = 0 := by
  have hc : spatialGrad (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 := by ext y i; simp
  simp [surfaceLaplacian_apply, hc, InnerProductSpace.laplacian_const]

theorem surfaceLaplacian_neg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) :
    surfaceLaplacian Ω (fun y ↦ -f y) x = -surfaceLaplacian Ω f x := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hsg_neg : spatialGrad (fun y ↦ -f y) =ᶠ[𝓝 x] fun y ↦ -spatialGrad f y := by
    filter_upwards [hev] with y _
    ext i; rw [spatialGrad_apply, partialDeriv_neg, PiLp.neg_apply, spatialGrad_apply]
  have hΔ : Laplacian.laplacian (fun y ↦ -f y) x = -Laplacian.laplacian f x := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hf.neg,
      laplacian_eq_sum_partialDeriv_of_contDiffAt hf, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : partialDeriv i (fun y ↦ -f y) =ᶠ[𝓝 x] fun y ↦ -partialDeriv i f y :=
      Filter.Eventually.of_forall fun y ↦ partialDeriv_neg i f y
    rw [partialDeriv_congr_nhds i hi, partialDeriv_neg]
  rw [surfaceLaplacian_apply, surfaceLaplacian_apply, hΔ, hsg_neg.fderiv_eq,
    show (fun y ↦ -spatialGrad f y) = -spatialGrad f from rfl, fderiv_neg,
    neg_apply, inner_neg_left,
    show spatialGrad (fun y ↦ -f y) x = -spatialGrad f x from hsg_neg.self_of_nhds,
    inner_neg_left, mul_neg]
  ring

theorem surfaceLaplacian_add (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    surfaceLaplacian Ω (fun y ↦ f y + g y) x =
      surfaceLaplacian Ω f x + surfaceLaplacian Ω g x := by
  have hevf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hevg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hsg_add : spatialGrad (fun y ↦ f y + g y) =ᶠ[𝓝 x]
      fun y ↦ spatialGrad f y + spatialGrad g y := by
    filter_upwards [hevf, hevg] with y hfy hgy
    ext i; rw [spatialGrad_apply, partialDeriv_add i hfy hgy, PiLp.add_apply,
      spatialGrad_apply, spatialGrad_apply]
  have hΔ : Laplacian.laplacian (fun y ↦ f y + g y) x =
      Laplacian.laplacian f x + Laplacian.laplacian g x := by
    have hev2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y ∧ ContDiffAt ℝ 2 g y :=
      (hf.eventually (by simp)).and (hg.eventually (by simp))
    have hfg := hf.add hg
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hfg,
      laplacian_eq_sum_partialDeriv_of_contDiffAt hf,
      laplacian_eq_sum_partialDeriv_of_contDiffAt hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : partialDeriv i (fun y ↦ f y + g y) =ᶠ[𝓝 x]
        fun y ↦ partialDeriv i f y + partialDeriv i g y := by
      filter_upwards [hev2] with y ⟨hfy, hgy⟩
      exact partialDeriv_add i (hfy.differentiableAt (by simp)) (hgy.differentiableAt (by simp))
    rw [partialDeriv_congr_nhds i hi]
    exact partialDeriv_add i
      ((ContDiffAt.partialDeriv hf (m := 1) (by norm_num) i).differentiableAt (by norm_num))
      ((ContDiffAt.partialDeriv hg (m := 1) (by norm_num) i).differentiableAt (by norm_num))
  have hf_sg := (contDiffAt_spatialGrad hf (m := 1) (by norm_num)).differentiableAt (by simp)
  have hg_sg := (contDiffAt_spatialGrad hg (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [surfaceLaplacian_apply, surfaceLaplacian_apply, surfaceLaplacian_apply, hΔ,
    hsg_add.fderiv_eq, show (fun y ↦ spatialGrad f y + spatialGrad g y) =
      spatialGrad f + spatialGrad g from rfl,
    fderiv_add hf_sg hg_sg, add_apply, inner_add_left,
    hsg_add.self_of_nhds, inner_add_left, mul_add]
  ring

theorem surfaceLaplacian_const_smul (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) :
    surfaceLaplacian Ω (fun y ↦ c * f y) x = c * surfaceLaplacian Ω f x := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hsg_smul : spatialGrad (fun y ↦ c * f y) =ᶠ[𝓝 x] fun y ↦ c • spatialGrad f y := by
    filter_upwards [hev] with y hy
    ext i; rw [spatialGrad_apply, show (fun z ↦ c * f z) = fun z ↦ c • f z from rfl,
      partialDeriv_const_smul i c hy, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply]
  have hΔ : Laplacian.laplacian (fun y ↦ c * f y) x = c * Laplacian.laplacian f x := by
    rw [show (fun y ↦ c * f y) = fun y ↦ c • f y from rfl,
      laplacian_eq_sum_partialDeriv_of_contDiffAt (hf.const_smul c),
      laplacian_eq_sum_partialDeriv_of_contDiffAt hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : partialDeriv i (fun y ↦ c • f y) =ᶠ[𝓝 x] fun y ↦ c • partialDeriv i f y := by
      filter_upwards [hev] with y hy
      exact partialDeriv_const_smul i c hy
    rw [partialDeriv_congr_nhds i hi, partialDeriv_const_smul i c
      ((ContDiffAt.partialDeriv hf (m := 1) (by norm_num) i).differentiableAt (by norm_num)),
      smul_eq_mul]
  have hf_sg := (contDiffAt_spatialGrad hf (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [surfaceLaplacian_apply, surfaceLaplacian_apply, hΔ, hsg_smul.fderiv_eq,
    show (fun y ↦ c • spatialGrad f y) = c • spatialGrad f from rfl,
    (hf_sg.hasFDerivAt.const_smul c).fderiv, smul_apply,
    real_inner_smul_left, hsg_smul.self_of_nhds, real_inner_smul_left]
  ring

/-- `surfaceLaplacian Ω f x` equals `boundaryTangentialDiv Ω (y ↦ ∇f y - ⟨N y, ∇f y⟩ N y) x`
for any differentiable local outward-normal extension `N` along `frontier (interior Ω)`. -/
theorem surfaceLaplacian_eq_boundaryTangentialDiv_extension (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffAt ℝ 2 f x) {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsOutwardNormalExtensionAt Ω N x) :
    surfaceLaplacian Ω f x =
      boundaryTangentialDiv Ω
        (fun y ↦ spatialGrad f y - ⟪N y, spatialGrad f y⟫_ℝ • N y) x := by
  set ν := boundaryOutwardUnitNormal Ω x
  have hN_diff : DifferentiableAt ℝ N x := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).1
  have hNx : N x = ν := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).2.self_of_nhds hx
  have hν_norm : ‖ν‖ = 1 := norm_boundaryOutwardUnitNormal hn hΩ hx
  have hsg_diff : DifferentiableAt ℝ (spatialGrad f) x :=
    (contDiffAt_spatialGrad hf (m := 1) (by norm_num)).differentiableAt (by simp)
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ spatialGrad f y - ⟪N y, spatialGrad f y⟫_ℝ • N y
  have hinn_fd : HasFDerivAt (fun y ↦ ⟪N y, spatialGrad f y⟫_ℝ)
      ((innerSL ℝ (N x)).comp (fderiv ℝ (spatialGrad f) x) +
        (innerSL ℝ (spatialGrad f x)).comp (fderiv ℝ N x)) x := by
    have hi := hN_diff.hasFDerivAt.inner ℝ hsg_diff.hasFDerivAt
    convert hi using 1
    ext w
    simp [real_inner_comm]
  have hG_fd : ∀ v, fderiv ℝ G x v =
      fderiv ℝ (spatialGrad f) x v -
        (⟪fderiv ℝ N x v, spatialGrad f x⟫_ℝ + ⟪N x, fderiv ℝ (spatialGrad f) x v⟫_ℝ) • N x -
        ⟪N x, spatialGrad f x⟫_ℝ • fderiv ℝ N x v := fun v ↦ by
    have hfd := (hsg_diff.hasFDerivAt.sub (hinn_fd.smul hN_diff.hasFDerivAt)).fderiv
    change fderiv ℝ G x v = _
    rw [show G = spatialGrad f - (fun y ↦ ⟪N y, spatialGrad f y⟫_ℝ) • N from rfl, hfd]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm ((fderiv ℝ N x) v) (spatialGrad f x)]
    module
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdivG : divVec G x =
      Laplacian.laplacian f x -
        (⟪fderiv ℝ N x ν, spatialGrad f x⟫_ℝ + ⟪ν, fderiv ℝ (spatialGrad f) x ν⟫_ℝ) -
        ⟪ν, spatialGrad f x⟫_ℝ * divVec N x := by
    rw [divVec_eq_sum_orthonormalBasis b]
    have hterm : ∀ i : Fin n, ⟪fderiv ℝ G x (b i), b i⟫_ℝ =
        ⟪fderiv ℝ (spatialGrad f) x (b i), b i⟫_ℝ -
          (⟪fderiv ℝ N x (b i), spatialGrad f x⟫_ℝ +
            ⟪ν, fderiv ℝ (spatialGrad f) x (b i)⟫_ℝ) * ⟪ν, b i⟫_ℝ -
          ⟪ν, spatialGrad f x⟫_ℝ * ⟪fderiv ℝ N x (b i), b i⟫_ℝ := fun i ↦ by
      rw [hG_fd (b i), hNx, inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm (b i)]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hs1 : ∑ i : Fin n, ⟪fderiv ℝ (spatialGrad f) x (b i), b i⟫_ℝ =
        Laplacian.laplacian f x := by
      rw [← divVec_eq_sum_orthonormalBasis b, divVec_eq_spatialDiv _ hsg_diff,
        spatialDiv_spatialGrad hf]
    have hs2 : ∑ i : Fin n, (⟪fderiv ℝ N x (b i), spatialGrad f x⟫_ℝ +
          ⟪ν, fderiv ℝ (spatialGrad f) x (b i)⟫_ℝ) * ⟪ν, b i⟫_ℝ =
        ⟪fderiv ℝ N x ν, spatialGrad f x⟫_ℝ + ⟪ν, fderiv ℝ (spatialGrad f) x ν⟫_ℝ := by
      let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
        (innerSL ℝ (spatialGrad f x)).toLinearMap.comp (fderiv ℝ N x).toLinearMap +
          (innerSL ℝ ν).toLinearMap.comp (fderiv ℝ (spatialGrad f) x).toLinearMap
      have hL : ∀ w, L w =
          ⟪fderiv ℝ N x w, spatialGrad f x⟫_ℝ + ⟪ν, fderiv ℝ (spatialGrad f) x w⟫_ℝ := fun w ↦ by
        simp [L, real_inner_comm]
      have hsum_L : ∑ i : Fin n, (⟪fderiv ℝ N x (b i), spatialGrad f x⟫_ℝ +
            ⟪ν, fderiv ℝ (spatialGrad f) x (b i)⟫_ℝ) * ⟪ν, b i⟫_ℝ =
          ∑ i : Fin n, L ((b.repr ν) i • b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, hL (b i), b.repr_apply_apply, real_inner_comm (b i) ν, mul_comm]
      rw [hsum_L, ← map_sum, b.sum_repr ν, hL ν]
    have hs3 : ∑ i : Fin n, ⟪ν, spatialGrad f x⟫_ℝ * ⟪fderiv ℝ N x (b i), b i⟫_ℝ =
        ⟪ν, spatialGrad f x⟫_ℝ * divVec N x := by
      rw [← Finset.mul_sum, divVec_eq_sum_orthonormalBasis b]
    rw [hs1, hs2, hs3]
  have hnorm_G : ⟪ν, fderiv ℝ G x ν⟫_ℝ =
      -⟪fderiv ℝ N x ν, spatialGrad f x⟫_ℝ -
        ⟪ν, spatialGrad f x⟫_ℝ * ⟪ν, fderiv ℝ N x ν⟫_ℝ := by
    rw [hG_fd ν, hNx, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
    ring
  rw [surfaceLaplacian_apply, boundaryTangentialDiv_apply, hdivG, hnorm_G,
    boundaryMeanCurvature_eq_of_extension hn hΩ hx hN, boundaryTangentialDiv_apply,
    real_inner_comm (spatialGrad f x) ν, real_inner_comm (fderiv ℝ (spatialGrad f) x ν) ν]
  ring

/-- **Intrinsic boundary invariance of `surfaceLaplacian`**: if `f₁, f₂` are `C²` at
`x ∈ frontier (interior Ω)` and agree along `frontier (interior Ω)` near `x`, then
`surfaceLaplacian Ω f₁ x = surfaceLaplacian Ω f₂ x`. -/
theorem surfaceLaplacian_eq_of_eqOn_frontier (hn : 2 ≤ n)
    (hΩ : IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (interior Ω)) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ContDiffAt ℝ 2 f₁ x) (h₂ : ContDiffAt ℝ 2 f₂ x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ frontier (interior Ω) → f₁ y = f₂ y) :
    surfaceLaplacian Ω f₁ x = surfaceLaplacian Ω f₂ x := by
  obtain ⟨N, hN⟩ := exists_isOutwardNormalExtensionAt hn hΩ (x := x)
  rw [surfaceLaplacian_eq_boundaryTangentialDiv_extension hn hΩ hx h₁ hN,
    surfaceLaplacian_eq_boundaryTangentialDiv_extension hn hΩ hx h₂ hN]
  have hN_diff : DifferentiableAt ℝ N x := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).1
  have h1_diff : DifferentiableAt ℝ
      (fun y ↦ spatialGrad f₁ y - ⟪N y, spatialGrad f₁ y⟫_ℝ • N y) x :=
    (contDiffAt_spatialGrad h₁ (m := 1) (by norm_num)).differentiableAt (by simp) |>.sub
      ((hN_diff.inner ℝ ((contDiffAt_spatialGrad h₁ (m := 1) (by norm_num)).differentiableAt
        (by simp))).smul hN_diff)
  have h2_diff : DifferentiableAt ℝ
      (fun y ↦ spatialGrad f₂ y - ⟪N y, spatialGrad f₂ y⟫_ℝ • N y) x :=
    (contDiffAt_spatialGrad h₂ (m := 1) (by norm_num)).differentiableAt (by simp) |>.sub
      ((hN_diff.inner ℝ ((contDiffAt_spatialGrad h₂ (m := 1) (by norm_num)).differentiableAt
        (by simp))).smul hN_diff)
  refine boundaryTangentialDiv_eq_of_eqOn_frontier hn hΩ hx h1_diff h2_diff ?_
  have hN₀_eq := (isOutwardNormalExtensionAt_iff _ _ _ |>.mp hN).2
  have hf1_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₁ y :=
    (h₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hf2_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₂ y :=
    (h₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have heq_nhds : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, z ∈ frontier (interior Ω) → f₁ z = f₂ z :=
    eventually_eventually_nhds.mpr heq
  filter_upwards [heq_nhds, hf1_ev, hf2_ev, hN₀_eq] with y hy_eq hy₁ hy₂ hyN hy_fr
  have htg := tangentialGrad_eq_of_eqOn_frontier hn hΩ hy_fr hy₁ hy₂ hy_eq
  rw [hyN hy_fr]
  change spatialGrad f₁ y - ⟪boundaryOutwardUnitNormal Ω y, spatialGrad f₁ y⟫_ℝ •
      boundaryOutwardUnitNormal Ω y =
    spatialGrad f₂ y - ⟪boundaryOutwardUnitNormal Ω y, spatialGrad f₂ y⟫_ℝ •
      boundaryOutwardUnitNormal Ω y
  rwa [← tangentialGrad_eq_sub_normalDeriv, ← tangentialGrad_eq_sub_normalDeriv]

theorem continuousOn_surfaceLaplacian (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f W) :
    ContinuousOn (surfaceLaplacian Ω f) (frontier Ω) := by
  have hgrad_cd : ContDiffOn ℝ 1 (spatialGrad f) W :=
    contDiff_spatialGrad_of_open hW hf (m := 1) (by norm_num)
  have hΔ_cont : ContinuousOn (Laplacian.laplacian f) (frontier Ω) :=
    (continuousOn_laplacian_of_contDiffOn hW hf).mono hsub
  have hDf_cont : ContinuousOn (fderiv ℝ (spatialGrad f)) (frontier Ω) :=
    (hgrad_cd.continuousOn_fderiv_of_isOpen hW le_rfl).mono hsub
  have hν_cont : ContinuousOn (boundaryOutwardUnitNormal Ω) (frontier Ω) :=
    hΩ.continuousOn_boundaryOutwardUnitNormal hn
  have hH_cont : ContinuousOn (boundaryMeanCurvature Ω) (frontier Ω) :=
    continuousOn_boundaryMeanCurvature hn hΩ
  have hsg_cont : ContinuousOn (spatialGrad f) (frontier Ω) := hgrad_cd.continuousOn.mono hsub
  refine ((hΔ_cont.sub ((hDf_cont.clm_apply hν_cont).inner hν_cont)).sub
    (hH_cont.mul (hsg_cont.inner hν_cont))).congr fun x _ ↦ ?_
  simp [surfaceLaplacian_apply]

theorem integrable_surfaceLaplacian (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f W) :
    Integrable (surfaceLaplacian Ω f) (surfaceMeasure Ω) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surface hn hΩ
  obtain ⟨C, hC⟩ := (isCompact_frontier_of_compactSmooth hΩ).exists_bound_of_continuousOn
    (continuousOn_surfaceLaplacian hn hΩ hW hsub hf)
  have hae : AEStronglyMeasurable (surfaceLaplacian Ω f) (surfaceMeasure Ω) := by
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
      exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
    obtain ⟨_, fCut, _, _, _, hfCut_cd, hfCut_eq⟩ :=
      exists_contDiff_cutoff_eqOn_frontier hΩ hW hsub hf
    have hsgCut_cd : ContDiff ℝ 1 (spatialGrad fCut) := by
      have hEq : spatialGrad fCut =
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap) ∘
            fderiv ℝ fCut := funext fun y ↦ spatialGrad_eq_gradient fCut y
      rw [hEq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
        (hfCut_cd.fderiv_right (m := 1) (by norm_num))
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      Laplacian.laplacian fCut x -
        ⟪fderiv ℝ (spatialGrad fCut) x (N x), N x⟫_ℝ -
        (divVec N x - ⟪N x, fderiv ℝ N x (N x)⟫_ℝ) * ⟪spatialGrad fCut x, N x⟫_ℝ
    have hΔ_cont : Continuous (Laplacian.laplacian fCut) :=
      continuousOn_univ.mp
        (continuousOn_laplacian_of_contDiffOn isOpen_univ hfCut_cd.contDiffOn)
    have hg_cont : Continuous g :=
      (hΔ_cont.sub (((hsgCut_cd.continuous_fderiv one_ne_zero).clm_apply hN_cd.continuous).inner
        hN_cd.continuous)).sub
        (((continuous_divVec (hN_cd.of_le (by simp))).sub
          (hN_cd.continuous.inner ((hN_cd.continuous_fderiv (by simp)).clm_apply
            hN_cd.continuous))).mul (hsgCut_cd.continuous.inner hN_cd.continuous))
    refine hg_cont.aestronglyMeasurable.congr ?_
    filter_upwards [ae_surface_frontier] with x hx
    have hxfr : x ∈ frontier (interior Ω) := hΩ.frontier_interior.symm ▸ hx
    have hev : fCut =ᶠ[𝓝 x] f := hfCut_eq x hx
    have hΔeq : Laplacian.laplacian fCut x = Laplacian.laplacian f x := by
      rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hfCut_cd.contDiffAt,
        laplacian_eq_sum_partialDeriv_of_contDiffAt (hf.contDiffAt (hW.mem_nhds (hsub hx)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : partialDeriv i fCut =ᶠ[𝓝 x] partialDeriv i f :=
        (eventually_eventually_nhds.mpr hev).mono fun _ hy ↦ partialDeriv_congr_nhds i hy
      rw [partialDeriv_congr_nhds i h1]
    have hsgeq : spatialGrad fCut =ᶠ[𝓝 x] spatialGrad f := by
      filter_upwards [eventually_eventually_nhds.mpr hev] with y hy
      rw [spatialGrad_eq_gradient, spatialGrad_eq_gradient, Filter.EventuallyEq.gradient_eq hy]
    have hNx : N x = boundaryOutwardUnitNormal Ω x := hN_eq x hxfr
    have hHeq : divVec N x - ⟪N x, fderiv ℝ N x (N x)⟫_ℝ = boundaryMeanCurvature Ω x := by
      have hN_ext : IsOutwardNormalExtensionAt Ω N x :=
        (isOutwardNormalExtensionAt_iff _ _ _).mpr
          ⟨(hN_cd.differentiable (by simp)) x, Filter.Eventually.of_forall hN_eq⟩
      rw [boundaryMeanCurvature_eq_of_extension hn hΩ.isSmoothBoundedDomain_interior hxfr hN_ext,
        boundaryTangentialDiv_apply, hNx]
    dsimp only [g]
    rw [hΔeq, hsgeq.fderiv_eq, hsgeq.self_of_nhds, hHeq, hNx, surfaceLaplacian_apply]
  refine (integrable_const |C|).mono' hae ?_
  filter_upwards [ae_surface_frontier] with x hx
  simpa only [Real.norm_eq_abs] using (hC x hx).trans (le_abs_self C)

end SurfaceLaplacian

/-! ### Explicit Round-Sphere Evaluations -/

section RoundSphereEvaluations

variable {n : ℕ}

private theorem spatialGrad_coord (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    spatialGrad (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) y = EuclideanSpace.single i (1 : ℝ) := by
  ext k
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) y =
      EuclideanSpace.proj (𝕜 := ℝ) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv
  rw [spatialGrad_apply, partialDeriv_apply, hfd]
  simp [EuclideanSpace.proj, eq_comm]

theorem tangentialGrad_coord_closedBall (hn : 2 ≤ n) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tangentialGrad (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (fun z ↦ z i) x =
      EuclideanSpace.single i (1 : ℝ) - x i • x := by
  have hν : boundaryOutwardUnitNormal (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x = x := by
    rw [boundaryOutwardUnitNormal_closedBall hn zero_lt_one hx]; simp
  rw [tangentialGrad_eq_sub_normalDeriv, spatialGrad_coord, hν,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]

theorem surfaceLaplacian_coord_closedBall (hn : 2 ≤ n) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    surfaceLaplacian (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (fun z ↦ z i) x =
      -((n : ℝ) - 1) * x i := by
  have hL : spatialGrad (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
      fun _ ↦ EuclideanSpace.single i (1 : ℝ) := funext (spatialGrad_coord i)
  have hΔ : Laplacian.laplacian (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) x = 0 := by
    have hproj : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hproj]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hconst : partialDeriv j (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
        fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ)) :=
      funext fun y ↦ by
        rw [partialDeriv_apply]
        exact congrArg (fun L ↦ L (EuclideanSpace.single j (1 : ℝ)))
          (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv
    rw [hconst, partialDeriv_const]
  have hH :
      boundaryMeanCurvature (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x = (n : ℝ) - 1 := by
    rw [boundaryMeanCurvature_closedBall hn 0 zero_lt_one hx, div_one]
  have hν : boundaryOutwardUnitNormal (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x = x := by
    rw [boundaryOutwardUnitNormal_closedBall hn zero_lt_one hx]; simp
  rw [surfaceLaplacian_apply, hΔ, hL, hH, hν]
  simp only [fderiv_const_apply, zero_apply, inner_zero_left, sub_zero,
    zero_sub, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
  ring

end RoundSphereEvaluations

end SmoothBoundary

end
