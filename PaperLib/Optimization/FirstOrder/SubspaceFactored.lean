module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Subspace-Factored Objectives, Gradient/Hessian Invariance, and Euclidean Projections

Coordinate-free Hilbert-space theory and finite-dimensional Euclidean matrix representations for
objectives factored through orthogonal projections onto linear subspaces:

1. **Subspace-factored predicate** (`Optimization.IsSubspaceFactored`): functions `f : E → ℝ`
   satisfying `f y = f (Φ.starProjection y)` for all `y : E`, characterizations via ambient
   factorizations and `Φ.orthogonalProjectionOnto`, shift invariance along `Φᗮ`, and subspace
   inclusion monotonicity.
2. **First-order gradient invariance**: orthogonality `⟪p, u⟫_ℝ = 0` for `u ∈ Φᗮ`, gradient
   containment `p ∈ Φ`, and projection fixed-point identities for `HasGradientAt` and `gradient`.
3. **Second-order Hessian operator invariance**: shift invariance of `gradient f` along `Φᗮ`,
   nullspace containment `Φᗮ ⊆ ker (TauCeti.hessianOperator f y)`, range containment
   `ran (TauCeti.hessianOperator f y) ⊆ Φ`, the operator sandwich
   `H = Φ.starProjection ∘L H ∘L Φ.starProjection`, and symmetry-based second-order orthogonality
   for `C²` objectives.
4. **Finite-dimensional Euclidean matrix bridge**: standard-basis matrix representation
   `Optimization.subspaceProjMatrix` on `EuclideanSpace ℝ ι`, symmetry, idempotence, and
   characterizations of `Φ` and `Φᗮ` via `Matrix.mulVec`.
5. **Nontrivial `EuclideanSpace ℝ (Fin 3)` witnesses**: a concrete 1D subspace `Φ` with a cubic
   subspace-factored potential `f y = (y 0)^3 + y 0` and a sharpness witness
   `g y = (y 0)^3 + (y 1)^2` failing both subspace factorization and gradient containment.

## Main declarations

- `Optimization.IsSubspaceFactored`, `Optimization.isSubspaceFactored_def`,
  `Optimization.isSubspaceFactored_iff`, `Optimization.isSubspaceFactored_iff_exists`,
  `Optimization.isSubspaceFactored_iff_exists_onto`,
  `Optimization.IsSubspaceFactored.apply_add_of_mem_orthogonal`,
  `Optimization.IsSubspaceFactored.mono`: subspace-factored objectives and structural properties.
- `Optimization.IsSubspaceFactored.inner_grad_eq_zero_of_mem_orthogonal`,
  `Optimization.IsSubspaceFactored.grad_mem`,
  `Optimization.IsSubspaceFactored.starProjection_grad_eq`,
  `Optimization.IsSubspaceFactored.gradient_mem`,
  `Optimization.IsSubspaceFactored.starProjection_gradient_eq`: first-order gradient invariance.
- `Optimization.IsSubspaceFactored.gradient_add_of_mem_orthogonal`,
  `Optimization.IsSubspaceFactored.hessian_apply_eq_zero_of_mem_orthogonal`,
  `Optimization.IsSubspaceFactored.hessian_apply_mem`,
  `Optimization.IsSubspaceFactored.hessian_comp_starProjection`,
  `Optimization.IsSubspaceFactored.hessianOperator_apply_eq_zero_of_mem_orthogonal`,
  `Optimization.IsSubspaceFactored.hessianOperator_apply_mem`,
  `Optimization.IsSubspaceFactored.inner_hessian_eq_zero_of_mem_orthogonal`: second-order Hessian
  nullspace, range, sandwich, and symmetry-orthogonality invariance.
- `Optimization.subspaceProjMatrix`, `Optimization.subspaceProjMatrix_def`,
  `Optimization.subspaceProjMatrix_apply`, `Optimization.subspaceProjMatrix_mulVec`,
  `Optimization.subspaceProjMatrix_isSymm`, `Optimization.subspaceProjMatrix_mul_self`,
  `Optimization.subspaceProjMatrix_mulVec_eq_self_iff`,
  `Optimization.subspaceProjMatrix_mulVec_eq_zero_iff`: Euclidean orthogonal projection matrix API.
- `Optimization.exists_isSubspaceFactored_cubic_witness`,
  `Optimization.exists_not_isSubspaceFactored_sharpness_witness`: nontrivial 3D positive and
  sharpness witnesses.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Optimization

/-! ### 1. Subspace-factored predicate -/

section SubspaceFactoredPredicate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real-valued objective `f : E → ℝ` is *subspace-factored* along `Φ : Submodule ℝ E` if
`f y = f (Φ.starProjection y)` for every `y : E`. -/
def IsSubspaceFactored (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] : Prop :=
  ∀ y : E, f y = f (Φ.starProjection y)

/-- Definitional unfolding of `Optimization.IsSubspaceFactored`. -/
theorem isSubspaceFactored_def (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] :
    IsSubspaceFactored f Φ = ∀ y : E, f y = f (Φ.starProjection y) :=
  rfl

@[simp, grind =]
theorem isSubspaceFactored_iff (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] :
    IsSubspaceFactored f Φ ↔ ∀ y : E, f y = f (Φ.starProjection y) :=
  Iff.rfl

/-- `f : E → ℝ` is subspace-factored along `Φ` if and only if `f` factors through
`Φ.starProjection` via some ambient map `g : E → ℝ`. -/
theorem isSubspaceFactored_iff_exists (f : E → ℝ) (Φ : Submodule ℝ E)
    [Φ.HasOrthogonalProjection] :
    IsSubspaceFactored f Φ ↔ ∃ g : E → ℝ, ∀ y : E, f y = g (Φ.starProjection y) := by
  refine ⟨fun hf ↦ ⟨f, hf⟩, fun ⟨g, hg⟩ y ↦ ?_⟩
  rw [hg y, hg (Φ.starProjection y),
    Φ.starProjection_eq_self_iff.mpr (Φ.starProjection_apply_mem y)]

/-- `f : E → ℝ` is subspace-factored along `Φ` if and only if `f` factors through the
codomain-restricted orthogonal projection `Φ.orthogonalProjectionOnto : E →L[ℝ] Φ`. -/
theorem isSubspaceFactored_iff_exists_onto (f : E → ℝ) (Φ : Submodule ℝ E)
    [Φ.HasOrthogonalProjection] :
    IsSubspaceFactored f Φ ↔
      ∃ g : Φ → ℝ, ∀ y : E, f y = g (Φ.orthogonalProjectionOnto y) := by
  refine ⟨fun hf ↦ ⟨fun z ↦ f z, fun y ↦ ?_⟩, fun ⟨g, hg⟩ y ↦ ?_⟩
  · dsimp only
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact hf y
  · rw [hg y, hg (Φ.starProjection y)]
    congr 1
    ext
    simp [Φ.starProjection_eq_self_iff.mpr (Φ.starProjection_apply_mem y)]

/-- If `f` is subspace-factored along `Φ`, then `f` is invariant under translations by vectors in
`Φᗮ`. -/
theorem IsSubspaceFactored.apply_add_of_mem_orthogonal {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ) {u : E} (hu : u ∈ Φᗮ)
    (y : E) :
    f (y + u) = f y := by
  rw [hf (y + u), map_add, Φ.starProjection_apply_eq_zero_iff.mpr hu, add_zero, ← hf y]

/-- Subspace factorization is monotone with respect to subspace inclusion: if `Φ ≤ Ψ` and `f`
is subspace-factored along `Φ`, then `f` is subspace-factored along `Ψ`. -/
theorem IsSubspaceFactored.mono {f : E → ℝ} {Φ Ψ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] [Ψ.HasOrthogonalProjection]
    (hΦΨ : Φ ≤ Ψ) (hf : IsSubspaceFactored f Φ) :
    IsSubspaceFactored f Ψ := by
  intro y
  have hcomp : Φ.starProjection (Ψ.starProjection y) = Φ.starProjection y :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hΦΨ) y
  rw [hf y, ← hcomp, ← hf (Ψ.starProjection y)]

end SubspaceFactoredPredicate

/-! ### 2. First-order gradient invariance -/

section FirstOrderInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order directional orthogonality: if `f` is subspace-factored along `Φ` and has
gradient `p` at `y`, then `⟪p, u⟫_ℝ = 0` for every `u ∈ Φᗮ`. -/
theorem IsSubspaceFactored.inner_grad_eq_zero_of_mem_orthogonal {f : E → ℝ}
    {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ)
    {p y : E} (hp : HasGradientAt f p y) {u : E} (hu : u ∈ Φᗮ) :
    ⟪p, u⟫_ℝ = 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (y + t • u)) ⟪p, u⟫_ℝ 0 := by
    simpa [Function.comp_def, innerSL_apply_apply] using
      hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hconst : (fun t : ℝ ↦ f (y + t • u)) = fun _ ↦ f y :=
    funext fun t ↦ hf.apply_add_of_mem_orthogonal (Φᗮ.smul_mem t hu) y
  rw [hconst] at hderiv
  exact hderiv.unique (hasDerivAt_const 0 (f y))

/-- First-order gradient containment: if `f` is subspace-factored along `Φ` and has gradient
`p` at `y`, then `p ∈ Φ`. -/
theorem IsSubspaceFactored.grad_mem {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ) {p y : E}
    (hp : HasGradientAt f p y) :
    p ∈ Φ := by
  set u : E := p - Φ.starProjection p
  have hu : u ∈ Φᗮ := Φ.sub_starProjection_mem_orthogonal p
  have hpu : ⟪p, u⟫_ℝ = 0 := hf.inner_grad_eq_zero_of_mem_orthogonal hp hu
  have hproju : ⟪Φ.starProjection p, u⟫_ℝ = 0 :=
    (Φ.mem_orthogonal u).mp hu (Φ.starProjection p) (Φ.starProjection_apply_mem p)
  have huu : ⟪u, u⟫_ℝ = 0 := by
    rw [show u = p - Φ.starProjection p from rfl, inner_sub_left, hpu, hproju, sub_zero]
  have hu0 : p = Φ.starProjection p := sub_eq_zero.mp (inner_self_eq_zero.mp huu)
  rw [hu0]
  exact Φ.starProjection_apply_mem p

/-- Projection fixed-point property for gradients: if `f` is subspace-factored along `Φ` and
has gradient `p` at `y`, then `Φ.starProjection p = p`. -/
theorem IsSubspaceFactored.starProjection_grad_eq {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ) {p y : E}
    (hp : HasGradientAt f p y) :
    Φ.starProjection p = p :=
  Φ.starProjection_eq_self_iff.mpr (hf.grad_mem hp)

/-- Gradient containment for `gradient f y`: if `f` is subspace-factored along `Φ` and
differentiable at `y`, then `gradient f y ∈ Φ`. -/
theorem IsSubspaceFactored.gradient_mem {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ) {y : E}
    (hy : DifferentiableAt ℝ f y) :
    gradient f y ∈ Φ :=
  hf.grad_mem hy.hasGradientAt

/-- Projection fixed-point property for `gradient f y`: if `f` is subspace-factored along `Φ`
and differentiable at `y`, then `Φ.starProjection (gradient f y) = gradient f y`. -/
theorem IsSubspaceFactored.starProjection_gradient_eq {f : E → ℝ}
    {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ) {y : E}
    (hy : DifferentiableAt ℝ f y) :
    Φ.starProjection (gradient f y) = gradient f y :=
  hf.starProjection_grad_eq hy.hasGradientAt

end FirstOrderInvariance

/-! ### 3. Second-order Hessian operator invariance -/

section SecondOrderInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient translation invariance along `Φᗮ`: if `f` is subspace-factored along `Φ` and
everywhere differentiable, then `gradient f (y + u) = gradient f y` for all `u ∈ Φᗮ` and
`y : E`. -/
theorem IsSubspaceFactored.gradient_add_of_mem_orthogonal {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ) (hdiff : Differentiable ℝ f)
    {u : E} (hu : u ∈ Φᗮ) (y : E) :
    gradient f (y + u) = gradient f y := by
  have hshift : (fun z : E ↦ f (z - u)) = f := by
    ext z
    exact (hf.apply_add_of_mem_orthogonal hu (z - u)).symm.trans (by rw [sub_add_cancel])
  have hsub : HasFDerivAt (fun z : E ↦ z - u) (ContinuousLinearMap.id ℝ E) (y + u) :=
    (hasFDerivAt_id (y + u)).sub_const u
  have hdy :
      HasFDerivAt f ((InnerProductSpace.toDual ℝ E) (gradient f y)) ((y + u) - u) := by
    simpa only [add_sub_cancel_right] using (hdiff y).hasGradientAt.hasFDerivAt
  have hcomp :
      HasFDerivAt (fun z : E ↦ f (z - u))
        (((InnerProductSpace.toDual ℝ E) (gradient f y)).comp (ContinuousLinearMap.id ℝ E))
        (y + u) :=
    hdy.comp (y + u) hsub
  rw [ContinuousLinearMap.comp_id, hshift] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

/-- Second-order nullspace invariance: if `f` is subspace-factored along `Φ` and everywhere
differentiable, and `H` is the Fréchet derivative of `gradient f` at `y`, then `H u = 0` for
every `u ∈ Φᗮ`. -/
theorem IsSubspaceFactored.hessian_apply_eq_zero_of_mem_orthogonal {f : E → ℝ}
    {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ)
    (hdiff : Differentiable ℝ f) {H : E →L[ℝ] E} {y : E}
    (hH : HasFDerivAt (gradient f) H y) {u : E} (hu : u ∈ Φᗮ) :
    H u = 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
  have hderiv : HasDerivAt (fun t : ℝ ↦ gradient f (y + t • u)) (H u) 0 := by
    simpa [Function.comp_def] using hH.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hconst : (fun t : ℝ ↦ gradient f (y + t • u)) = fun _ ↦ gradient f y :=
    funext fun t ↦ hf.gradient_add_of_mem_orthogonal hdiff (Φᗮ.smul_mem t hu) y
  rw [hconst] at hderiv
  exact hderiv.unique (hasDerivAt_const 0 (gradient f y))

/-- Second-order range invariance: if `f` is subspace-factored along `Φ` and everywhere
differentiable, and `H` is the Fréchet derivative of `gradient f` at `y`, then `H w ∈ Φ` for
every `w : E`. -/
theorem IsSubspaceFactored.hessian_apply_mem {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ) (hdiff : Differentiable ℝ f)
    {H : E →L[ℝ] E} {y : E} (hH : HasFDerivAt (gradient f) H y) (w : E) :
    H w ∈ Φ := by
  have hcomp : HasFDerivAt (fun z : E ↦ Φᗮ.starProjection (gradient f z))
      (Φᗮ.starProjection.comp H) y :=
    Φᗮ.starProjection.hasFDerivAt.comp y hH
  have hzero : (fun z : E ↦ Φᗮ.starProjection (gradient f z)) = fun _ ↦ (0 : E) :=
    funext fun z ↦ Φ.starProjection_orthogonal_apply_eq_zero (hf.gradient_mem (hdiff z))
  rw [hzero] at hcomp
  have hHop : Φᗮ.starProjection.comp H = 0 := hcomp.unique (hasFDerivAt_const (0 : E) y)
  have hHw : Φᗮ.starProjection (H w) = 0 := DFunLike.congr_fun hHop w
  rw [Φ.starProjection_orthogonal_val, sub_eq_zero] at hHw
  exact Φ.starProjection_eq_self_iff.mp hHw.symm

/-- Operator sandwich identity for the Hessian: if `f` is subspace-factored along `Φ` and
everywhere differentiable, and `H` is the Fréchet derivative of `gradient f` at `y`, then
`H = Φ.starProjection ∘L H ∘L Φ.starProjection`. -/
theorem IsSubspaceFactored.hessian_comp_starProjection {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf : IsSubspaceFactored f Φ) (hdiff : Differentiable ℝ f)
    {H : E →L[ℝ] E} {y : E} (hH : HasFDerivAt (gradient f) H y) :
    H = Φ.starProjection ∘L H ∘L Φ.starProjection := by
  ext w
  have horth : w - Φ.starProjection w ∈ Φᗮ := Φ.sub_starProjection_mem_orthogonal w
  have hsub0 : H (w - Φ.starProjection w) = 0 :=
    hf.hessian_apply_eq_zero_of_mem_orthogonal hdiff hH horth
  have hproj_in : H w = H (Φ.starProjection w) := sub_eq_zero.mp (by simpa using hsub0)
  have hmem : H (Φ.starProjection w) ∈ Φ :=
    hf.hessian_apply_mem hdiff hH (Φ.starProjection w)
  simp only [ContinuousLinearMap.comp_apply]
  rw [Φ.starProjection_eq_self_iff.mpr hmem, ← hproj_in]

/-- Nullspace invariance of `TauCeti.hessianOperator`: if `f` is `C²` and subspace-factored along
`Φ`, then `TauCeti.hessianOperator f y u = 0` for all `u ∈ Φᗮ` and `y : E`. -/
theorem IsSubspaceFactored.hessianOperator_apply_eq_zero_of_mem_orthogonal {f : E → ℝ}
    {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] (hf2 : ContDiff ℝ 2 f)
    (hf : IsSubspaceFactored f Φ) {u : E} (hu : u ∈ Φᗮ) (y : E) :
    TauCeti.hessianOperator f y u = 0 :=
  hf.hessian_apply_eq_zero_of_mem_orthogonal (hf2.differentiable (by norm_num))
    (hf2.contDiffAt.hasFDerivAt_gradient) hu

/-- Range invariance of `TauCeti.hessianOperator`: if `f` is `C²` and subspace-factored along `Φ`,
then `TauCeti.hessianOperator f y w ∈ Φ` for all `y, w : E`. -/
theorem IsSubspaceFactored.hessianOperator_apply_mem {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf2 : ContDiff ℝ 2 f)
    (hf : IsSubspaceFactored f Φ) (y w : E) :
    TauCeti.hessianOperator f y w ∈ Φ :=
  hf.hessian_apply_mem (hf2.differentiable (by norm_num))
    (hf2.contDiffAt.hasFDerivAt_gradient) w

/-- Operator sandwich identity for `TauCeti.hessianOperator`: if `f` is `C²` and subspace-factored
along `Φ`, then
`TauCeti.hessianOperator f y = Φ.starProjection ∘L TauCeti.hessianOperator f y ∘L Φ.starProjection`.
-/
theorem IsSubspaceFactored.hessianOperator_comp_starProjection {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf2 : ContDiff ℝ 2 f)
    (hf : IsSubspaceFactored f Φ) (y : E) :
    TauCeti.hessianOperator f y =
      Φ.starProjection ∘L TauCeti.hessianOperator f y ∘L Φ.starProjection :=
  hf.hessian_comp_starProjection (hf2.differentiable (by norm_num))
    (hf2.contDiffAt.hasFDerivAt_gradient)

/-- Symmetry-based second-order orthogonality: if `f` is `C²` and subspace-factored along `Φ`,
then `⟪u, TauCeti.hessianOperator f y w⟫_ℝ = 0` for all `u ∈ Φᗮ` and `y, w : E`. -/
theorem IsSubspaceFactored.inner_hessian_eq_zero_of_mem_orthogonal {f : E → ℝ}
    {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] (hf2 : ContDiff ℝ 2 f)
    (hf : IsSubspaceFactored f Φ) {u : E} (hu : u ∈ Φᗮ) (y w : E) :
    ⟪u, TauCeti.hessianOperator f y w⟫_ℝ = 0 := by
  have hadj : ContinuousLinearMap.adjoint (TauCeti.hessianOperator f y) =
      TauCeti.hessianOperator f y := hf2.contDiffAt.isSelfAdjoint_hessianOperator
  have hsymm : ⟪TauCeti.hessianOperator f y u, w⟫_ℝ = ⟪u, TauCeti.hessianOperator f y w⟫_ℝ := by
    simpa [hadj] using
      (ContinuousLinearMap.adjoint_inner_right (TauCeti.hessianOperator f y) u w).symm
  rw [← hsymm, hf.hessianOperator_apply_eq_zero_of_mem_orthogonal hf2 hu y, inner_zero_left]

end SecondOrderInvariance

/-! ### 4. Finite-dimensional Euclidean matrix bridge -/

section EuclideanMatrixBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard-basis matrix representation of the orthogonal projection `Φ.starProjection` on
`EuclideanSpace ℝ ι`. -/
noncomputable def subspaceProjMatrix (Φ : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis Φ.starProjection.toLinearMap

/-- Definitional unfolding of `Optimization.subspaceProjMatrix`. -/
theorem subspaceProjMatrix_def (Φ : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjMatrix Φ =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis Φ.starProjection.toLinearMap :=
  rfl

/-- Entrywise formula for `Optimization.subspaceProjMatrix`: the `(i, j)`-entry equals
`(Φ.starProjection (EuclideanSpace.single j 1)) i`. -/
@[simp, grind =]
theorem subspaceProjMatrix_apply (Φ : Submodule ℝ (EuclideanSpace ℝ ι)) (i j : ι) :
    subspaceProjMatrix Φ i j = (Φ.starProjection (EuclideanSpace.single j 1)) i := by
  rw [subspaceProjMatrix_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- Action of `Optimization.subspaceProjMatrix Φ` on coordinate vectors agrees with
`Φ.starProjection`. -/
@[simp, grind =]
theorem subspaceProjMatrix_mulVec (Φ : Submodule ℝ (EuclideanSpace ℝ ι))
    (v : EuclideanSpace ℝ ι) :
    subspaceProjMatrix Φ *ᵥ v.ofLp = (Φ.starProjection v).ofLp := by
  have hv : v.ofLp = (EuclideanSpace.basisFun ι ℝ).toBasis.repr v := by
    ext j
    simp [EuclideanSpace.basisFun_repr]
  rw [subspaceProjMatrix_def, hv, LinearMap.toMatrix_mulVec_repr]
  ext i
  simp [EuclideanSpace.basisFun_repr]

/-- `Optimization.subspaceProjMatrix Φ` is symmetric. -/
theorem subspaceProjMatrix_isSymm (Φ : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (subspaceProjMatrix Φ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, subspaceProjMatrix_apply, subspaceProjMatrix_apply]
  simpa [EuclideanSpace.inner_single_left, real_inner_comm] using
    (Φ.inner_starProjection_left_eq_right
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))).symm

/-- `Optimization.subspaceProjMatrix Φ` is idempotent: `P * P = P`. -/
theorem subspaceProjMatrix_mul_self (Φ : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjMatrix Φ * subspaceProjMatrix Φ = subspaceProjMatrix Φ := by
  rw [subspaceProjMatrix_def, ← LinearMap.toMatrix_mul]
  congr 1
  exact LinearMap.ext fun v ↦ Φ.starProjection_eq_self_iff.mpr (Φ.starProjection_apply_mem v)

/-- A vector `v : EuclideanSpace ℝ ι` is fixed by `Optimization.subspaceProjMatrix Φ` if and
only if `v ∈ Φ`. -/
theorem subspaceProjMatrix_mulVec_eq_self_iff (Φ : Submodule ℝ (EuclideanSpace ℝ ι))
    (v : EuclideanSpace ℝ ι) :
    subspaceProjMatrix Φ *ᵥ v.ofLp = v.ofLp ↔ v ∈ Φ := by
  rw [subspaceProjMatrix_mulVec, (WithLp.ofLp_injective 2).eq_iff,
    Φ.starProjection_eq_self_iff]

/-- A vector `v : EuclideanSpace ℝ ι` lies in the kernel of
`Optimization.subspaceProjMatrix Φ` if and only if `v ∈ Φᗮ`. -/
theorem subspaceProjMatrix_mulVec_eq_zero_iff (Φ : Submodule ℝ (EuclideanSpace ℝ ι))
    (v : EuclideanSpace ℝ ι) :
    subspaceProjMatrix Φ *ᵥ v.ofLp = 0 ↔ v ∈ Φᗮ := by
  have h0 : (0 : ι → ℝ) = (0 : EuclideanSpace ℝ ι).ofLp := rfl
  rw [subspaceProjMatrix_mulVec, h0, (WithLp.ofLp_injective 2).eq_iff,
    Φ.starProjection_apply_eq_zero_iff]

end EuclideanMatrixBridge

/-! ### 5. Nontrivial `EuclideanSpace ℝ (Fin 3)` witnesses -/

section Witnesses

private lemma starProjection_span_single_zero (w : EuclideanSpace ℝ (Fin 3)) :
    (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ)}).starProjection w =
      (w 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  rw [Submodule.starProjection_unit_singleton ℝ hnorm w, EuclideanSpace.inner_single_left]
  simp

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 3)`: for the proper 1D subspace
`Φ = Submodule.span ℝ {EuclideanSpace.single 0 1}` and the smooth cubic potential
`f y = (y 0)^3 + y 0`, `f` is subspace-factored along `Φ`, its gradient lies in `Φ` everywhere,
and `TauCeti.hessianOperator f y` annihilates `Φᗮ`. -/
theorem exists_isSubspaceFactored_cubic_witness :
    ∃ (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ),
      Φ = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} ∧
      f = (fun y ↦ (y 0) ^ 3 + y 0) ∧
      Φ ≠ ⊥ ∧ Φ ≠ ⊤ ∧
      IsSubspaceFactored f Φ ∧
      (∀ y : EuclideanSpace ℝ (Fin 3), gradient f y ∈ Φ) ∧
      (∀ y u : EuclideanSpace ℝ (Fin 3), u ∈ Φᗮ → TauCeti.hessianOperator f y u = 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let Φ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e₀}
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (y 0) ^ 3 + y 0
  have hne_bot : Φ ≠ ⊥ := by
    intro hbot
    have hmem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton e₀)
    simp only [Submodule.mem_bot] at hmem
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hmem
    simp [e₀] at h0
  have hne_top : Φ ≠ ⊤ := by
    intro htop
    have hmem : e₁ ∈ Φ := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
    simp [e₀, e₁] at h1
  have hf : IsSubspaceFactored f Φ := by
    intro y
    change (y 0) ^ 3 + y 0 =
      ((Φ.starProjection y) 0) ^ 3 + (Φ.starProjection y) 0
    rw [starProjection_span_single_zero y]
    simp
  let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hf_eq : f = fun y ↦ (coord0 y) ^ 3 + coord0 y := rfl
  have hf2 : ContDiff ℝ 2 f := by
    rw [hf_eq]
    exact (coord0.contDiff.pow 3).add coord0.contDiff
  have hdiff : Differentiable ℝ f := hf2.differentiable (by norm_num)
  refine ⟨Φ, f, rfl, rfl, hne_bot, hne_top, hf, fun y ↦ hf.gradient_mem (hdiff y),
    fun y u hu ↦ hf.hessianOperator_apply_eq_zero_of_mem_orthogonal hf2 hu y⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 3)`: adding the off-subspace quadratic term
`(y 1)^2` to form `g y = (y 0)^3 + (y 1)^2` destroys both subspace factorization along
`Φ = Submodule.span ℝ {EuclideanSpace.single 0 1}` and gradient containment at
`EuclideanSpace.single 1 1`. -/
theorem exists_not_isSubspaceFactored_sharpness_witness :
    ∃ (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → ℝ),
      Φ = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} ∧
      g = (fun y ↦ (y 0) ^ 3 + (y 1) ^ 2) ∧
      ¬ IsSubspaceFactored g Φ ∧
      gradient g (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ∉ Φ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let Φ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e₀}
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (y 0) ^ 3 + (y 1) ^ 2
  have hnot_sf : ¬ IsSubspaceFactored g Φ := by
    intro hg
    have heq := hg e₁
    have hproj : Φ.starProjection e₁ = 0 := by
      rw [starProjection_span_single_zero e₁]
      simp [e₁]
    rw [hproj] at heq
    simp [g, e₁] at heq
  have hnot_mem : gradient g e₁ ∉ Φ := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    let coord0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
    let coord1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
    have hg_eq : g = fun y ↦ (coord0 y) ^ 3 + (coord1 y) ^ 2 := rfl
    have hdiff_e₁ : DifferentiableAt ℝ g e₁ := by
      rw [hg_eq]
      exact ((coord0.differentiableAt.pow 3).add (coord1.differentiableAt.pow 2))
    have hline : HasDerivAt (fun t : ℝ ↦ e₁ + t • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add e₁
    have hderiv1 : HasDerivAt (fun t : ℝ ↦ g (e₁ + t • e₁)) ⟪gradient g e₁, e₁⟫_ℝ 0 := by
      simpa [Function.comp_def, innerSL_apply_apply] using
        hdiff_e₁.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hline_val : (fun t : ℝ ↦ g (e₁ + t • e₁)) = fun t : ℝ ↦ (1 + t) ^ 2 := by
      ext t
      simp [g, e₁]
    have hderiv2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) 2 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using h1.fun_pow 2
    rw [hline_val] at hderiv1
    have hinner2 : ⟪gradient g e₁, e₁⟫_ℝ = 2 := hderiv1.unique hderiv2
    have hinner0 : ⟪gradient g e₁, e₁⟫_ℝ = 0 := by
      rw [← hc, real_inner_smul_left, EuclideanSpace.inner_single_left]
      simp [e₁]
    linarith
  exact ⟨Φ, g, rfl, rfl, hnot_sf, hnot_mem⟩

end Witnesses

end Optimization
