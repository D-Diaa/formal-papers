module

public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

/-!
# Three-Dimensional Laplace Layer Potentials and Green's Representation Identities

This module develops classical potential-theoretic boundary layer operators and Green's second and
third representation identities on compact smooth-boundary domains in `ℝ³`
(`TauCeti.PDE.IsCompactSmoothDomain`), building on the outward Gauss–Green divergence theorem
(`TauCeti.PDE.gaussGreen_outward`) and the Euclidean Newtonian fundamental solution
(`TauCeti.newtonianKernel 3`):

1. **Boundary normal derivative and 3D Laplace layer potentials**: `boundaryNormalDeriv`,
   `laplaceSingleLayer`, `laplaceDoubleLayerKernel`, and `laplaceDoubleLayer` for complex-valued
   fields and boundary densities with respect to `TauCeti.PDE.surfaceMeasure`, together with
   explicit `1 / (4π ‖x - y‖)` and `⟪x - y, ν(y)⟫ / (4π ‖x - y‖³)` kernel formulas.
2. **Smooth domain-surgery operations in `ℝⁿ`**: excising a strictly interior open ball
   (`isCompactSmoothDomain_sdiff_ball`) and truncating an exterior region by an enclosing closed
   ball (`isCompactSmoothDomain_closedBall_sdiff_interior`), with explicit formulas for interiors,
   frontiers, additive surface measures, and outward unit normals on each boundary component.
3. **Interior and exterior Green's second and third identities**: representation formulas for
   twice continuously differentiable harmonic functions `u : ℝ³ → ℂ` on interior domains
   (`greenSecondIdentity_interior`, `greenThirdIdentity_interior`), Gauss's law for constant
   densities (`laplaceDoubleLayer_const_interior`, `laplaceDoubleLayer_const_exterior`), exterior
   domains under `O(‖y‖⁻¹)` / `O(‖y‖⁻²)` decay at infinity (`greenSecondIdentity_exterior`,
   `greenThirdIdentity_exterior`), and a point-source fundamental-solution witness
   (`laplaceDoubleLayer_sub_singleLayer_newtonianKernel_exterior`).

## Main declarations

* `MeasureTheory.boundaryNormalDeriv`
* `MeasureTheory.laplaceSingleLayer`
* `MeasureTheory.laplaceDoubleLayerKernel`
* `MeasureTheory.laplaceDoubleLayerKernel_eq_of_ne`
* `MeasureTheory.laplaceDoubleLayer`
* `MeasureTheory.isCompactSmoothDomain_sdiff_ball`
* `MeasureTheory.surfaceMeasure_sdiff_ball`
* `MeasureTheory.isCompactSmoothDomain_closedBall_sdiff_interior`
* `MeasureTheory.surfaceMeasure_closedBall_sdiff_interior`
* `MeasureTheory.greenSecondIdentity_interior`
* `MeasureTheory.greenThirdIdentity_interior`
* `MeasureTheory.laplaceDoubleLayer_const_interior`
* `MeasureTheory.laplaceDoubleLayer_const_exterior`
* `MeasureTheory.greenSecondIdentity_exterior`
* `MeasureTheory.greenThirdIdentity_exterior`

## References

* D. Gilbarg and N. S. Trudinger (2001), *Elliptic Partial Differential Equations of Second Order*,
  Chapter 2.
* R. Kress (2014), *Linear Integral Equations*, 3rd ed., Chapter 6.
* G. B. Folland (1995), *Introduction to Partial Differential Equations*, 2nd ed., Chapter 3.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian Set TopologicalSpace Topology
open Metric hiding mem_closure_iff
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Real

namespace MeasureTheory

open TauCeti TauCeti.PDE

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Three-Dimensional Boundary Normal Derivative and Laplace Layer Potentials -/

section LayerPotentials

/-- Outward boundary normal derivative `∂u/∂ν` of a complex-valued function `u : ℝ³ → ℂ` along
`boundaryOutwardUnitNormal Ω`. -/
def boundaryNormalDeriv (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  fderiv ℝ u y (boundaryOutwardUnitNormal Ω y)

theorem boundaryNormalDeriv_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) :
    boundaryNormalDeriv Ω u y = fderiv ℝ u y (boundaryOutwardUnitNormal Ω y) := by
  rw [boundaryNormalDeriv]

@[simp]
theorem boundaryNormalDeriv_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) :
    boundaryNormalDeriv Ω 0 y = 0 := by
  simp [boundaryNormalDeriv_def]

@[simp]
theorem boundaryNormalDeriv_const (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℂ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    boundaryNormalDeriv Ω (fun _ ↦ c) y = 0 := by
  simp [boundaryNormalDeriv_def]

theorem boundaryNormalDeriv_add (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {u v : EuclideanSpace ℝ (Fin 3) → ℂ} {y : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    boundaryNormalDeriv Ω (fun z ↦ u z + v z) y =
      boundaryNormalDeriv Ω u y + boundaryNormalDeriv Ω v y := by
  simp [boundaryNormalDeriv_def, fderiv_fun_add hu hv]

@[simp]
theorem boundaryNormalDeriv_neg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) :
    boundaryNormalDeriv Ω (fun z ↦ -u z) y = -boundaryNormalDeriv Ω u y := by
  change boundaryNormalDeriv Ω (-u) y = -boundaryNormalDeriv Ω u y
  simp [boundaryNormalDeriv_def, fderiv_neg]

theorem boundaryNormalDeriv_sub (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {u v : EuclideanSpace ℝ (Fin 3) → ℂ} {y : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    boundaryNormalDeriv Ω (fun z ↦ u z - v z) y =
      boundaryNormalDeriv Ω u y - boundaryNormalDeriv Ω v y := by
  simp [boundaryNormalDeriv_def, fderiv_fun_sub hu hv]

@[simp]
theorem boundaryNormalDeriv_const_mul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℂ)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) :
    boundaryNormalDeriv Ω (fun z ↦ c * u z) y = c * boundaryNormalDeriv Ω u y := by
  rw [boundaryNormalDeriv_def, boundaryNormalDeriv_def]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hu : DifferentiableAt ℝ u y
    · have hfd := hu.hasFDerivAt.const_smul c
      change HasFDerivAt (fun z ↦ c * u z) (c • fderiv ℝ u y) y at hfd
      rw [hfd.fderiv]; simp
    · have hcu : ¬DifferentiableAt ℝ (fun z ↦ c * u z) y := fun h ↦ hu <| by
        have hinv := h.const_smul c⁻¹
        change DifferentiableAt ℝ (fun z ↦ c⁻¹ * (c * u z)) y at hinv
        convert hinv using 1; ext z; exact (inv_mul_cancel_left₀ hc (u z)).symm
      rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hcu]; simp

@[simp]
theorem boundaryNormalDeriv_ofReal (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    boundaryNormalDeriv Ω (fun z ↦ (u z : ℂ)) y =
      (fderiv ℝ u y (boundaryOutwardUnitNormal Ω y) : ℂ) := by
  rw [boundaryNormalDeriv_def]
  by_cases hu : DifferentiableAt ℝ u y
  · have hfd : HasFDerivAt (fun z ↦ (u z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ u y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt
    rw [hfd.fderiv]; rfl
  · have hcu : ¬DifferentiableAt ℝ (fun z ↦ (u z : ℂ)) y :=
      fun h ↦ hu (Complex.reCLM.differentiableAt.comp y h)
    rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hcu]; simp

/-- Three-dimensional Laplace single-layer potential
`(S_Ω σ)(x) = ∫_{∂Ω} G₃(x - y) σ(y) dσ(y)` with `G₃(z) = (4π ‖z‖)⁻¹`. -/
def laplaceSingleLayer (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (σ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y, (newtonianKernel 3 (x - y) : ℂ) * σ y ∂surfaceMeasure Ω

theorem laplaceSingleLayer_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (σ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayer Ω σ x =
      ∫ y, (newtonianKernel 3 (x - y) : ℂ) * σ y ∂surfaceMeasure Ω := by
  rw [laplaceSingleLayer]

@[simp]
theorem laplaceSingleLayer_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayer Ω 0 x = 0 := by
  simp [laplaceSingleLayer_def]

@[simp]
theorem laplaceSingleLayer_const_mul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℂ)
    (σ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayer Ω (fun y ↦ c * σ y) x = c * laplaceSingleLayer Ω σ x := by
  rw [laplaceSingleLayer_def, laplaceSingleLayer_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

@[simp]
theorem laplaceSingleLayer_neg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (σ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayer Ω (fun y ↦ -σ y) x = -laplaceSingleLayer Ω σ x := by
  simpa using laplaceSingleLayer_const_mul Ω (-1) σ x

theorem laplaceSingleLayer_add {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (h₁ : Integrable (fun y ↦ (newtonianKernel 3 (x - y) : ℂ) * σ₁ y) (surfaceMeasure Ω))
    (h₂ : Integrable (fun y ↦ (newtonianKernel 3 (x - y) : ℂ) * σ₂ y) (surfaceMeasure Ω)) :
    laplaceSingleLayer Ω (fun y ↦ σ₁ y + σ₂ y) x =
      laplaceSingleLayer Ω σ₁ x + laplaceSingleLayer Ω σ₂ x := by
  rw [laplaceSingleLayer_def, laplaceSingleLayer_def, laplaceSingleLayer_def, ← integral_add h₁ h₂]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem laplaceSingleLayer_congr_ae {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin 3) → ℂ} (x : EuclideanSpace ℝ (Fin 3))
    (h : σ₁ =ᵐ[surfaceMeasure Ω] σ₂) :
    laplaceSingleLayer Ω σ₁ x = laplaceSingleLayer Ω σ₂ x := by
  rw [laplaceSingleLayer_def, laplaceSingleLayer_def]
  exact integral_congr_ae (h.mono fun _ hy ↦ by dsimp only; rw [hy])

/-- Explicit `1 / (4π ‖x - y‖)` integrand representation of `laplaceSingleLayer`. -/
theorem laplaceSingleLayer_eq_integral_inv_four_pi_norm (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (σ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayer Ω σ x =
      ∫ y, ((1 / (4 * Real.pi * ‖x - y‖) : ℝ) : ℂ) * σ y ∂surfaceMeasure Ω := by
  rw [laplaceSingleLayer_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [newtonianKernel_three, one_div])

/-- Three-dimensional Laplace double-layer kernel
`K_Ω(x, y) = ∂_{ν(y)} [z ↦ G₃(x - z)](y)` on `∂Ω`. -/
def laplaceDoubleLayerKernel (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fun z ↦ newtonianKernel 3 (x - z)) y (boundaryOutwardUnitNormal Ω y)

theorem laplaceDoubleLayerKernel_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x y : EuclideanSpace ℝ (Fin 3)) :
    laplaceDoubleLayerKernel Ω x y =
      fderiv ℝ (fun z ↦ newtonianKernel 3 (x - z)) y (boundaryOutwardUnitNormal Ω y) := by
  rw [laplaceDoubleLayerKernel]

private theorem three_mul_volume_real_unitBall_fin_three :
    (3 : ℝ) * volume.real (ball (0 : E3) 1) = 4 * Real.pi := by
  let e₀ : E3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h1 := newtonianKernel_def 3 e₀
  have h2 := newtonianKernel_three e₀
  have hsub : (3 : ℝ) - 2 = 1 := by ring
  have hrpow : (1 : ℝ) ^ (2 - (3 : ℝ)) = 1 := Real.one_rpow _
  push_cast at h1
  rw [he₀, hsub, mul_one, hrpow, mul_one] at h1
  rw [he₀, mul_one] at h2
  exact inv_injective (h1.symm.trans h2)

/-- Away from the diagonal `x ≠ y`, the 3D Laplace double-layer kernel equals
`⟪x - y, ν_Ω(y)⟫ / (4π ‖x - y‖³)`. -/
theorem laplaceDoubleLayerKernel_eq_of_ne (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    laplaceDoubleLayerKernel Ω x y =
      ⟪x - y, boundaryOutwardUnitNormal Ω y⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3) := by
  have hcomm : (fun z ↦ newtonianKernel 3 (x - z)) = fun z ↦ newtonianKernel 3 (z - x) :=
    funext fun z ↦ newtonianKernel_sub_comm 3 x z
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hrpow : ‖x - y‖ ^ (-(3 : ℝ)) = (‖x - y‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hnorm_pos.le]; norm_cast
  have hinner : ⟪y - x, boundaryOutwardUnitNormal Ω y⟫_ℝ =
      -⟪x - y, boundaryOutwardUnitNormal Ω y⟫_ℝ := by
    rw [← neg_sub x y, inner_neg_left]
  rw [laplaceDoubleLayerKernel_def, hcomm,
    fderiv_newtonianKernel_sub_apply 3 (by decide) y x (boundaryOutwardUnitNormal Ω y)]
  push_cast
  rw [three_mul_volume_real_unitBall_fin_three, norm_sub_rev y x, hrpow, hinner]
  ring

/-- Three-dimensional Laplace double-layer potential
`(D_Ω μ)(x) = ∫_{∂Ω} K_Ω(x, y) μ(y) dσ(y)`. -/
def laplaceDoubleLayer (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y, (laplaceDoubleLayerKernel Ω x y : ℂ) * μ y ∂surfaceMeasure Ω

theorem laplaceDoubleLayer_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceDoubleLayer Ω μ x =
      ∫ y, (laplaceDoubleLayerKernel Ω x y : ℂ) * μ y ∂surfaceMeasure Ω := by
  rw [laplaceDoubleLayer]

@[simp]
theorem laplaceDoubleLayer_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceDoubleLayer Ω 0 x = 0 := by
  simp [laplaceDoubleLayer_def]

@[simp]
theorem laplaceDoubleLayer_const_mul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℂ)
    (μ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceDoubleLayer Ω (fun y ↦ c * μ y) x = c * laplaceDoubleLayer Ω μ x := by
  rw [laplaceDoubleLayer_def, laplaceDoubleLayer_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

@[simp]
theorem laplaceDoubleLayer_neg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (μ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceDoubleLayer Ω (fun y ↦ -μ y) x = -laplaceDoubleLayer Ω μ x := by
  simpa using laplaceDoubleLayer_const_mul Ω (-1) μ x

theorem laplaceDoubleLayer_add {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (h₁ : Integrable (fun y ↦ (laplaceDoubleLayerKernel Ω x y : ℂ) * μ₁ y) (surfaceMeasure Ω))
    (h₂ : Integrable (fun y ↦ (laplaceDoubleLayerKernel Ω x y : ℂ) * μ₂ y) (surfaceMeasure Ω)) :
    laplaceDoubleLayer Ω (fun y ↦ μ₁ y + μ₂ y) x =
      laplaceDoubleLayer Ω μ₁ x + laplaceDoubleLayer Ω μ₂ x := by
  rw [laplaceDoubleLayer_def, laplaceDoubleLayer_def, laplaceDoubleLayer_def, ← integral_add h₁ h₂]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem laplaceDoubleLayer_congr_ae {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin 3) → ℂ} (x : EuclideanSpace ℝ (Fin 3))
    (h : μ₁ =ᵐ[surfaceMeasure Ω] μ₂) :
    laplaceDoubleLayer Ω μ₁ x = laplaceDoubleLayer Ω μ₂ x := by
  rw [laplaceDoubleLayer_def, laplaceDoubleLayer_def]
  exact integral_congr_ae (h.mono fun _ hy ↦ by dsimp only; rw [hy])

end LayerPotentials

/-! ### Domain-Surgery Operations on Compact Smooth-Boundary Domains -/

section DomainSurgery

variable {n : ℕ}

private theorem nontrivial_of_pos (hn : 1 ≤ n) : Nontrivial (E n) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun heq ↦ ?_⟩
  have := congrArg (fun v : E n ↦ v ⟨0, by omega⟩) heq
  simp at this

private theorem hasGradientAt_norm_sub_sq (c x : E n) :
    HasGradientAt (fun y : E n ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x := by
  have h1 : HasFDerivAt (fun y : E n ↦ y - c) (ContinuousLinearMap.id ℝ (E n)) x :=
    (hasFDerivAt_id x).sub_const c
  have h2 : HasFDerivAt (fun z : E n ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (E n) (x - c)) (x - c) := by
    refine (hasFDerivAt_id (x - c)).norm_sq.congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h2.comp x h1).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply]

private theorem gradient_norm_sub_sq_sub_const (c x : E n) (a : ℝ) :
    gradient (fun y : E n ↦ ‖y - c‖ ^ 2 - a) x = (2 : ℝ) • (x - c) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa using (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_sub_sq c x)).sub_const a

private theorem gradient_const_sub_norm_sub_sq (c x : E n) (a : ℝ) :
    gradient (fun y : E n ↦ a - ‖y - c‖ ^ 2) x = -((2 : ℝ) • (x - c)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact ((hasFDerivAt_const (𝕜 := ℝ) a x).sub
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_sub_sq c x))).congr_fderiv (zero_sub _)

private theorem gradient_neg_fun {φ : E n → ℝ} {y : E n} (hφ : DifferentiableAt ℝ φ y) :
    gradient (fun x ↦ -φ x) y = -gradient φ y := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.mp hφ.hasGradientAt).neg

private theorem contDiff_norm_sub_sq (c : E n) : ContDiff ℝ ∞ (fun y : E n ↦ ‖y - c‖ ^ 2) :=
  contDiff_norm_sq ℝ |>.comp (contDiff_id.sub contDiff_const)

/-- Perturbing a point `z` in an open set `U` along `gradient φ z ≠ 0` produces points in `U`
with strictly larger (and, along `-gradient φ z`, strictly smaller) values of `φ`. -/
private theorem exists_gradient_step_pos {U : Set (E n)} {φ : E n → ℝ} (hU : IsOpen U)
    (hφ : ContDiff ℝ ∞ φ) {z : E n} (hzU : z ∈ U) (hgrad : gradient φ z ≠ 0) :
    ∃ w ∈ U, φ z < φ w := by
  have hd : HasDerivAt (fun t : ℝ ↦ φ (z + t • gradient φ z)) (‖gradient φ z‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • gradient φ z) (gradient φ z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient φ z)).const_add z
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ z))
        (z + (0 : ℝ) • gradient φ z) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) z).hasGradientAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (z + t • gradient φ z))
        (InnerProductSpace.toDual ℝ _ (gradient φ z) (gradient φ z)) 0 :=
      hφ_at.comp_hasDerivAt 0 hline
    rwa [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hcomp
  have hpos : 0 < ‖gradient φ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hcont : Continuous (fun t : ℝ ↦ z + t • gradient φ z) := by fun_prop
  have hev_U : ∀ᶠ t : ℝ in 𝓝 0, z + t • gradient φ z ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hzU))
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ z < φ (z + t • gradient φ z) := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht_pos
    rw [mem_Ioi] at ht_pos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have hmul := mul_pos ht_pos ht
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  obtain ⟨t, ⟨htU, htφ⟩, _⟩ :=
    (((hev_U.filter_mono nhdsWithin_le_nhds).and hev_pos).and self_mem_nhdsWithin).exists
  exact ⟨z + t • gradient φ z, htU, htφ⟩

/-- Interior of `Ω \ ball x r` when `r > 0`: `interior Ω \ closedBall x r`. -/
theorem interior_sdiff_ball {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hr : 0 < r) :
    interior (Ω \ ball x r) = interior Ω \ closedBall x r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb : ball x r = univ := by ext y; simp [Subsingleton.elim y x, hr]
    have hcb : closedBall x r = univ := by ext y; simp [Subsingleton.elim y x, hr.le]
    simp [hb, hcb]
  · have := nontrivial_of_pos hn
    change interior (Ω ∩ (ball x r)ᶜ) = interior Ω \ closedBall x r
    rw [interior_inter, interior_compl, closure_ball x hr.ne']; rfl

private theorem closure_interior_sdiff_closedBall {Ω : Set (E n)} (hΩ : IsCompactSmoothDomain Ω)
    {x : E n} {r : ℝ} (hr : 0 < r) (hsub : closedBall x r ⊆ interior Ω) :
    closure (interior Ω \ closedBall x r) = Ω \ ball x r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb : ball x r = univ := by ext y; simp [Subsingleton.elim y x, hr]
    have hcb : closedBall x r = univ := by ext y; simp [Subsingleton.elim y x, hr.le]
    simp [hb, hcb]
  · refine Subset.antisymm
      (closure_minimal
        (fun y ⟨hyΩ, hycb⟩ ↦ ⟨interior_subset hyΩ, fun hyb ↦ hycb (ball_subset_closedBall hyb)⟩)
        (hΩ.isClosed.sdiff isOpen_ball))
      (fun y ⟨hyΩ, hyb⟩ ↦ ?_)
    by_cases hycb : y ∈ closedBall x r
    · have hynorm : ‖y - x‖ = r :=
        le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hycb)
          (by simpa [mem_ball, dist_eq_norm] using hyb)
      rw [mem_closure_iff]
      intro V hV hyV
      let φ : E n → ℝ := fun z ↦ ‖z - x‖ ^ 2 - r ^ 2
      have hgrad_ne : gradient φ y ≠ 0 := by
        rw [gradient_norm_sub_sq_sub_const x y (r ^ 2)]; intro h0
        have hnorm0 : ‖(2 : ℝ) • (y - x)‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hynorm] at hnorm0; linarith
      obtain ⟨w, ⟨hwV, hwint⟩, hwpos⟩ := exists_gradient_step_pos (hV.inter isOpen_interior)
        ((contDiff_norm_sub_sq x).sub contDiff_const) ⟨hyV, hsub hycb⟩ hgrad_ne
      refine ⟨w, hwV, hwint, ?_⟩
      rw [mem_closedBall, dist_eq_norm, not_le]
      simp only [hynorm, sub_self] at hwpos
      nlinarith [norm_nonneg (w - x)]
    · rw [mem_closure_iff]
      intro V hV hyV
      obtain ⟨z, ⟨hzV, hzncb⟩, hzint⟩ := mem_closure_iff.mp (hΩ.closure_interior.symm ▸ hyΩ)
        (V ∩ (closedBall x r)ᶜ) (hV.inter isClosed_closedBall.isOpen_compl) ⟨hyV, hycb⟩
      exact ⟨z, hzV, hzint, hzncb⟩

/-- Excising an open ball `ball x r` (`r > 0`) whose closure lies inside `interior Ω` from a
compact smooth-boundary domain `Ω` produces a compact smooth-boundary domain `Ω \ ball x r`. -/
theorem isCompactSmoothDomain_sdiff_ball {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x r ⊆ interior Ω) :
    IsCompactSmoothDomain (Ω \ ball x r) := by
  have hint := interior_sdiff_ball (Ω := Ω) (x := x) hr
  have hcl := closure_interior_sdiff_closedBall hΩ hr hsub
  refine isCompactSmoothDomain_iff.mpr ⟨hint ▸ ?_, by rw [hint, hcl]⟩
  rcases isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior with ⟨hopen, hbdd, hcharts⟩
  refine isSmoothBoundedDomain_iff.mpr
    ⟨hopen.sdiff isClosed_closedBall, hbdd.subset sdiff_subset, fun y hy ↦ ?_⟩
  have hy_cl : y ∈ Ω \ ball x r := hcl ▸ hy.1
  have hy_not : y ∉ interior Ω \ closedBall x r := fun h ↦
    hy.2 (interior_maximal Subset.rfl (hopen.sdiff isClosed_closedBall) h)
  by_cases hycb : y ∈ closedBall x r
  · have hynorm : ‖y - x‖ = r :=
      le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hycb)
        (by simpa [mem_ball, dist_eq_norm] using hy_cl.2)
    let φ : E n → ℝ := fun z ↦ r ^ 2 - ‖z - x‖ ^ 2
    have hgrad_ne : gradient φ y ≠ 0 := by
      rw [gradient_const_sub_norm_sub_sq x y (r ^ 2), neg_ne_zero]
      intro h0
      have hnorm0 : ‖(2 : ℝ) • (y - x)‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hynorm] at hnorm0; linarith
    refine ⟨interior Ω, φ, isOpen_interior, hsub hycb,
      contDiff_const.sub (contDiff_norm_sub_sq x), by simp [φ, hynorm], hgrad_ne, ?_⟩
    ext z
    simp only [φ, mem_inter_iff, Set.mem_sdiff, mem_closedBall, dist_eq_norm, mem_ofPred, not_le]
    exact ⟨fun ⟨hz, _, hgt⟩ ↦ ⟨hz, by nlinarith [norm_nonneg (z - x)]⟩,
      fun ⟨hz, hneg⟩ ↦ ⟨hz, hz, by nlinarith [norm_nonneg (z - x)]⟩⟩
  · have hyfr : y ∈ frontier (interior Ω) := by
      rw [hΩ.frontier_interior, hΩ.frontier_eq_diff]
      exact ⟨hy_cl.1, fun h ↦ hy_not ⟨h, hycb⟩⟩
    obtain ⟨V, φ, hV, hyV, hφ, hφ0, hgrad, hchart⟩ := hcharts y hyfr
    refine ⟨V \ closedBall x r, φ, hV.sdiff isClosed_closedBall, ⟨hyV, hycb⟩,
      hφ, hφ0, hgrad, ?_⟩
    ext z; simp only [mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨hzV, hzcb⟩, hzint, _⟩ ↦
        ⟨⟨hzV, hzcb⟩, (Set.ext_iff.mp hchart z |>.mp ⟨hzV, hzint⟩).2⟩,
      fun ⟨⟨hzV, hzcb⟩, hzφ⟩ ↦
        ⟨⟨hzV, hzcb⟩, (Set.ext_iff.mp hchart z |>.mpr ⟨hzV, hzφ⟩).2, hzcb⟩⟩

/-- Frontier of the punctured compact smooth domain `Ω \ ball x r`. -/
theorem frontier_sdiff_ball {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x r ⊆ interior Ω) :
    frontier (Ω \ ball x r) = frontier Ω ∪ sphere x r := by
  rw [(isCompactSmoothDomain_sdiff_ball hΩ hr hsub).frontier_eq_diff, interior_sdiff_ball hr,
    hΩ.frontier_eq_diff]
  ext y
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_union, mem_sphere, not_and, not_le]
  constructor
  · rintro ⟨⟨hyΩ, hyb⟩, hnot⟩
    by_cases hyint : y ∈ interior Ω
    · exact Or.inr (le_antisymm (le_of_not_gt (hnot hyint)) (not_lt.mp hyb))
    · exact Or.inl ⟨hyΩ, hyint⟩
  · rintro (⟨hyΩ, hyint⟩ | hysph)
    · exact ⟨⟨hyΩ, fun hyb ↦ hyint (hsub (ball_subset_closedBall hyb))⟩,
        fun hyint' ↦ False.elim (hyint hyint')⟩
    · refine ⟨⟨interior_subset (hsub (sphere_subset_closedBall hysph)), ?_⟩, ?_⟩
      · intro hlt; linarith
      · intro _ hlt; linarith

private theorem frontier_closedBall_eq_sphere_of_pos (c : E n) {r : ℝ} (hr : 0 < r) :
    frontier (closedBall c r) = sphere c r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcb : closedBall c r = univ := by ext y; simp [Subsingleton.elim y c, hr.le]
    have hs : sphere c r = ∅ := by ext y; simp [Subsingleton.elim y c, hr.ne]
    rw [hcb, hs, frontier_univ]
  · exact frontier_closedBall_eq_sphere hn c hr

/-- Additivity of `surfaceMeasure` on `Ω \ ball x r` across `∂Ω` and the inner sphere. -/
theorem surfaceMeasure_sdiff_ball {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x r ⊆ interior Ω) :
    surfaceMeasure (Ω \ ball x r) = surfaceMeasure Ω + surfaceMeasure (closedBall x r) := by
  have hdisj : Disjoint (frontier Ω) (sphere x r) := by
    rw [hΩ.frontier_eq_diff]
    exact disjoint_left.mpr fun y ⟨_, hyint⟩ hysph ↦
      hyint (hsub (sphere_subset_closedBall hysph))
  rw [surfaceMeasure_def, surfaceMeasure_def, surfaceMeasure_def,
    frontier_sdiff_ball hΩ hr hsub, frontier_closedBall_eq_sphere_of_pos x hr]
  exact Measure.restrict_union hdisj isClosed_sphere.measurableSet

/-- Outward unit normal of `Ω \ ball x r` on the outer boundary `frontier Ω`. -/
theorem boundaryOutwardUnitNormal_sdiff_ball_outer (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hsub : closedBall x r ⊆ interior Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier Ω) :
    boundaryOutwardUnitNormal (Ω \ ball x r) y = boundaryOutwardUnitNormal Ω y := by
  have hΩ' := isCompactSmoothDomain_sdiff_ball hΩ hr hsub
  have hyfr : y ∈ frontier (interior Ω) := hΩ.frontier_interior.symm ▸ hy
  have hyfr' : y ∈ frontier (interior (Ω \ ball x r)) := by
    rw [hΩ'.frontier_interior, frontier_sdiff_ball hΩ hr hsub]; exact Or.inl hy
  have hycb : y ∉ closedBall x r := fun hcb ↦ by
    rw [hΩ.frontier_eq_diff] at hy; exact hy.2 (hsub hcb)
  obtain ⟨V, φ, hV, hyV, hφ, _, hgrad, hchart⟩ :=
    (isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior).2.2 y hyfr
  have hchart' : (V \ closedBall x r) ∩ interior (Ω \ ball x r) =
      (V \ closedBall x r) ∩ {z | φ z < 0} := by
    rw [interior_sdiff_ball hr]; ext z; simp only [mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨hzV, hzcb⟩, hzint, _⟩ ↦
        ⟨⟨hzV, hzcb⟩, (Set.ext_iff.mp hchart z |>.mp ⟨hzV, hzint⟩).2⟩,
      fun ⟨⟨hzV, hzcb⟩, hzφ⟩ ↦
        ⟨⟨hzV, hzcb⟩, (Set.ext_iff.mp hchart z |>.mpr ⟨hzV, hzφ⟩).2, hzcb⟩⟩
  rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ'.isSmoothBoundedDomain_interior
      hyfr' (hV.sdiff isClosed_closedBall) ⟨hyV, hycb⟩ hφ hgrad hchart',
    boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ.isSmoothBoundedDomain_interior
      hyfr hV hyV hφ hgrad hchart]

/-- Outward unit normal of `Ω \ ball x r` on the inner sphere `sphere x r`: points into the
excised ball (`-(r⁻¹ • (y - x))`). -/
theorem boundaryOutwardUnitNormal_sdiff_ball_inner (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hsub : closedBall x r ⊆ interior Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ sphere x r) :
    boundaryOutwardUnitNormal (Ω \ ball x r) y = -(r⁻¹ • (y - x)) := by
  have hΩ' := isCompactSmoothDomain_sdiff_ball hΩ hr hsub
  have hyfr' : y ∈ frontier (interior (Ω \ ball x r)) := by
    rw [hΩ'.frontier_interior, frontier_sdiff_ball hΩ hr hsub]; exact Or.inr hy
  have hynorm : ‖y - x‖ = r := by simpa [mem_sphere, dist_eq_norm] using hy
  let φ : E n → ℝ := fun z ↦ r ^ 2 - ‖z - x‖ ^ 2
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub (contDiff_norm_sub_sq x)
  have hgrad_y : gradient φ y = -((2 : ℝ) • (y - x)) := gradient_const_sub_norm_sub_sq x y (r ^ 2)
  have hgrad_ne : gradient φ y ≠ 0 := by
    rw [hgrad_y, neg_ne_zero]; intro h0
    have hnorm0 : ‖(2 : ℝ) • (y - x)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hynorm] at hnorm0; linarith
  have hchart : interior Ω ∩ interior (Ω \ ball x r) = interior Ω ∩ {z | φ z < 0} := by
    rw [interior_sdiff_ball hr]; ext z
    simp only [φ, mem_inter_iff, Set.mem_sdiff, mem_closedBall, dist_eq_norm, mem_ofPred, not_le]
    exact ⟨fun ⟨hz, _, hgt⟩ ↦ ⟨hz, by nlinarith [norm_nonneg (z - x)]⟩,
      fun ⟨hz, hneg⟩ ↦ ⟨hz, hz, by nlinarith [norm_nonneg (z - x)]⟩⟩
  rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ'.isSmoothBoundedDomain_interior
      hyfr' isOpen_interior (hsub (sphere_subset_closedBall hy)) hφ hgrad_ne hchart,
    hgrad_y, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hynorm, smul_neg,
    mul_inv_rev, smul_smul]
  congr 2; field_simp

/-- Interior of the truncated exterior region `closedBall c R \ interior Ω`: `ball c R \ Ω`. -/
theorem interior_closedBall_sdiff_interior {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    interior (closedBall c R \ interior Ω) = ball c R \ Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb : ball c R = univ := by ext y; simp [Subsingleton.elim y c, hR]
    have hcb : closedBall c R = univ := by ext y; simp [Subsingleton.elim y c, hR.le]
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp [hb, hcb]
    · have hΩu : Ω = univ := by ext y; simpa [Subsingleton.elim y z] using hz
      simp [hb, hcb, hΩu]
  · rw [← interior_closedBall_eq_ball hn c hR]
    change interior (closedBall c R ∩ (interior Ω)ᶜ) = interior (closedBall c R) \ Ω
    rw [interior_inter, interior_compl, hΩ.closure_interior]; rfl

private theorem mem_compactSmoothDomain_iff_nonpos {Ω V : Set (E n)} (hΩ : IsCompactSmoothDomain Ω)
    {φ : E n → ℝ} (hV : IsOpen V) (hφ : ContDiff ℝ ∞ φ)
    (hchart : V ∩ interior Ω = V ∩ {z | φ z < 0})
    {z : E n} (hzV : z ∈ V) (hgrad : gradient φ z ≠ 0) :
    z ∈ Ω ↔ φ z ≤ 0 := by
  constructor
  · intro hzΩ
    by_contra hpos; rw [not_le] at hpos
    obtain ⟨w, ⟨hwV, hwpos⟩, hwint⟩ := mem_closure_iff.mp (hΩ.closure_interior.symm ▸ hzΩ)
      (V ∩ {w | 0 < φ w}) (hV.inter (isOpen_lt continuous_const hφ.continuous)) ⟨hzV, hpos⟩
    have hwneg : φ w < 0 := (Set.ext_iff.mp hchart w |>.mp ⟨hwV, hwint⟩).2
    change 0 < φ w at hwpos; linarith
  · intro hzle
    rcases lt_or_eq_of_le hzle with hzneg | hz0
    · exact interior_subset (Set.ext_iff.mp hchart z |>.mpr ⟨hzV, hzneg⟩).2
    · rw [← hΩ.closure_interior, mem_closure_iff]
      intro W hW hzW
      have hneg_grad : gradient (fun x ↦ -φ x) z ≠ 0 := by
        rw [gradient_neg_fun (hφ.differentiable (by simp) z), neg_ne_zero]; exact hgrad
      obtain ⟨w, ⟨hwV, hwW⟩, hwlt⟩ :=
        exists_gradient_step_pos (hV.inter hW) hφ.neg ⟨hzV, hzW⟩ hneg_grad
      have hwneg : φ w < 0 := by simp only [hz0, neg_zero] at hwlt; linarith
      exact ⟨w, hwW, (Set.ext_iff.mp hchart w |>.mpr ⟨hwV, hwneg⟩).2⟩

private theorem closure_ball_sdiff_compactSmoothDomain {Ω : Set (E n)}
    (hΩ : IsCompactSmoothDomain Ω) (c : E n) {R : ℝ} (hR : 0 < R) (hsub : Ω ⊆ ball c R) :
    closure (ball c R \ Ω) = closedBall c R \ interior Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb : ball c R = univ := by ext y; simp [Subsingleton.elim y c, hR]
    have hcb : closedBall c R = univ := by ext y; simp [Subsingleton.elim y c, hR.le]
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp [hb, hcb]
    · have hΩu : Ω = univ := by ext y; simpa [Subsingleton.elim y z] using hz
      simp [hb, hcb, hΩu]
  · refine Subset.antisymm
      (closure_minimal
        (fun y ⟨hyb, hyΩ⟩ ↦ ⟨ball_subset_closedBall hyb, fun hyi ↦ hyΩ (interior_subset hyi)⟩)
        (isClosed_closedBall.sdiff isOpen_interior))
      (fun y ⟨hycb, hyint⟩ ↦ ?_)
    by_cases hyb : y ∈ ball c R
    · by_cases hyΩ : y ∈ Ω
      · have hyfr : y ∈ frontier (interior Ω) := by
          rw [hΩ.frontier_interior, hΩ.frontier_eq_diff]; exact ⟨hyΩ, hyint⟩
        obtain ⟨V, φ, hV, hyV, hφ, hφ0, hgrad, hchart⟩ :=
          (isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior).2.2 y hyfr
        rw [mem_closure_iff]
        intro W hW hyW
        have hG_cont : Continuous (gradient φ) :=
          (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
            (hφ.continuous_fderiv (by simp))
        let U : Set (E n) := (W ∩ ball c R) ∩ (V ∩ {z | gradient φ z ≠ 0})
        have hU : IsOpen U :=
          (hW.inter isOpen_ball).inter (hV.inter (isOpen_ne_fun hG_cont continuous_const))
        obtain ⟨w, ⟨⟨hwW, hwb⟩, hwV, hwgrad⟩, hwpos⟩ :=
          exists_gradient_step_pos hU hφ ⟨⟨hyW, hyb⟩, hyV, hgrad⟩ hgrad
        rw [hφ0] at hwpos
        have hnotΩ : w ∉ Ω := by
          rw [mem_compactSmoothDomain_iff_nonpos hΩ hV hφ hchart hwV hwgrad]; linarith
        exact ⟨w, hwW, hwb, hnotΩ⟩
      · exact subset_closure ⟨hyb, hyΩ⟩
    · have hynorm : ‖y - c‖ = R :=
        le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hycb)
          (by simpa [mem_ball, dist_eq_norm] using hyb)
      rw [mem_closure_iff]
      intro V hV hyV
      let φ : E n → ℝ := fun z ↦ R ^ 2 - ‖z - c‖ ^ 2
      have hgrad_ne : gradient φ y ≠ 0 := by
        rw [gradient_const_sub_norm_sub_sq c y (R ^ 2), neg_ne_zero]; intro h0
        have hnorm0 : ‖(2 : ℝ) • (y - c)‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hynorm] at hnorm0; linarith
      obtain ⟨w, ⟨hwV, hwnΩ⟩, hwpos⟩ := exists_gradient_step_pos
        (hV.inter hΩ.isClosed.isOpen_compl) (contDiff_const.sub (contDiff_norm_sub_sq c))
        ⟨hyV, fun h ↦ hyb (hsub h)⟩ hgrad_ne
      refine ⟨w, hwV, ?_, hwnΩ⟩
      rw [mem_ball, dist_eq_norm]
      simp only [hynorm, sub_self] at hwpos
      nlinarith [norm_nonneg (w - c)]

private theorem inner_chart_closedBall_sdiff_interior {Ω V : Set (E n)}
    (hΩ : IsCompactSmoothDomain Ω) (c : E n) {R : ℝ} (hR : 0 < R)
    {φ : E n → ℝ} (hV : IsOpen V) (hφ : ContDiff ℝ ∞ φ)
    (hchart : V ∩ interior Ω = V ∩ {z | φ z < 0}) :
    let V₁ := (V ∩ {z | gradient φ z ≠ 0}) ∩ ball c R
    IsOpen V₁ ∧ V₁ ∩ interior (closedBall c R \ interior Ω) = V₁ ∩ {z | -φ z < 0} := by
  have hG_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  refine ⟨(hV.inter (isOpen_ne_fun hG_cont continuous_const)).inter isOpen_ball, ?_⟩
  rw [interior_closedBall_sdiff_interior hΩ c hR]
  ext z; simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred, neg_lt_zero]
  exact ⟨fun ⟨⟨⟨hzV, hzgrad⟩, hzb⟩, _, hznotΩ⟩ ↦ ⟨⟨⟨hzV, hzgrad⟩, hzb⟩, by
      rw [mem_compactSmoothDomain_iff_nonpos hΩ hV hφ hchart hzV hzgrad, not_le] at hznotΩ
      exact hznotΩ⟩,
    fun ⟨⟨⟨hzV, hzgrad⟩, hzb⟩, hzpos⟩ ↦ ⟨⟨⟨hzV, hzgrad⟩, hzb⟩, hzb, by
      rw [mem_compactSmoothDomain_iff_nonpos hΩ hV hφ hchart hzV hzgrad]; linarith⟩⟩

/-- Truncating the exterior `(interior Ω)ᶜ` of a compact smooth-boundary domain `Ω ⊆ ball c R`
(`R > 0`) by `closedBall c R` produces a compact smooth-boundary domain
`closedBall c R \ interior Ω`. -/
theorem isCompactSmoothDomain_closedBall_sdiff_interior {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (hsub : Ω ⊆ ball c R) :
    IsCompactSmoothDomain (closedBall c R \ interior Ω) := by
  have hint := interior_closedBall_sdiff_interior hΩ c hR
  have hcl := closure_ball_sdiff_compactSmoothDomain hΩ c hR hsub
  refine isCompactSmoothDomain_iff.mpr ⟨hint ▸ ?_, by rw [hint, hcl]⟩
  refine isSmoothBoundedDomain_iff.mpr
    ⟨isOpen_ball.sdiff hΩ.isClosed, (isBounded_ball (x := c) (r := R)).subset sdiff_subset,
      fun y hy ↦ ?_⟩
  have hy_cl : y ∈ closedBall c R \ interior Ω := hcl ▸ hy.1
  have hy_not : y ∉ ball c R \ Ω := fun h ↦
    hy.2 (interior_maximal Subset.rfl (isOpen_ball.sdiff hΩ.isClosed) h)
  by_cases hyb : y ∈ ball c R
  · have hyΩ : y ∈ Ω := by_contra fun h ↦ hy_not ⟨hyb, h⟩
    have hyfr : y ∈ frontier (interior Ω) := by
      rw [hΩ.frontier_interior, hΩ.frontier_eq_diff]; exact ⟨hyΩ, hy_cl.2⟩
    obtain ⟨V, φ, hV, hyV, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior).2.2 y hyfr
    obtain ⟨hV₁, hchart₁⟩ := inner_chart_closedBall_sdiff_interior hΩ c hR hV hφ hchart
    rw [hint] at hchart₁
    have hneg_grad : gradient (fun z ↦ -φ z) y ≠ 0 := by
      rw [gradient_neg_fun (hφ.differentiable (by simp) y), neg_ne_zero]; exact hgrad
    exact ⟨_, fun z ↦ -φ z, hV₁, ⟨⟨hyV, hgrad⟩, hyb⟩, hφ.neg, by simp [hφ0], hneg_grad, hchart₁⟩
  · have hynorm : ‖y - c‖ = R :=
      le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hy_cl.1)
        (by simpa [mem_ball, dist_eq_norm] using hyb)
    let φ : E n → ℝ := fun z ↦ ‖z - c‖ ^ 2 - R ^ 2
    have hgrad_ne : gradient φ y ≠ 0 := by
      rw [gradient_norm_sub_sq_sub_const c y (R ^ 2)]; intro h0
      have hnorm0 : ‖(2 : ℝ) • (y - c)‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hynorm] at hnorm0; linarith
    refine ⟨Ωᶜ, φ, hΩ.isClosed.isOpen_compl, fun h ↦ hyb (hsub h),
      (contDiff_norm_sub_sq c).sub contDiff_const, by simp [φ, hynorm], hgrad_ne, ?_⟩
    ext z
    simp only [φ, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_ofPred]
    exact ⟨fun ⟨hzΩ, hzb, _⟩ ↦ ⟨hzΩ, by nlinarith [norm_nonneg (z - c)]⟩,
      fun ⟨hzΩ, hzφ⟩ ↦ ⟨hzΩ, by nlinarith [norm_nonneg (z - c)], hzΩ⟩⟩

/-- Frontier of `closedBall c R \ interior Ω`: `sphere c R ∪ frontier Ω`. -/
theorem frontier_closedBall_sdiff_interior {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (hsub : Ω ⊆ ball c R) :
    frontier (closedBall c R \ interior Ω) = sphere c R ∪ frontier Ω := by
  rw [(isCompactSmoothDomain_closedBall_sdiff_interior hΩ c hR hsub).frontier_eq_diff,
    interior_closedBall_sdiff_interior hΩ c hR, hΩ.frontier_eq_diff]
  ext y
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, mem_union, mem_sphere, not_and]
  constructor
  · rintro ⟨⟨hycb, hyint⟩, hnot⟩
    by_cases hyb : dist y c < R
    · exact Or.inr ⟨by_contra fun hyΩ ↦ hnot hyb hyΩ, hyint⟩
    · exact Or.inl (le_antisymm hycb (le_of_not_gt hyb))
  · rintro (hysph | ⟨hyΩ, hyint⟩)
    · exact ⟨⟨hysph.le, fun hyi ↦ absurd hysph (hsub (interior_subset hyi)).ne⟩,
        fun hyb _ ↦ absurd hysph hyb.ne⟩
    · exact ⟨⟨ball_subset_closedBall (hsub hyΩ), hyint⟩, fun _ hynot ↦ hynot hyΩ⟩

/-- Additivity of `surfaceMeasure` on `closedBall c R \ interior Ω` across the outer sphere and
`frontier Ω`. -/
theorem surfaceMeasure_closedBall_sdiff_interior {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (hsub : Ω ⊆ ball c R) :
    surfaceMeasure (closedBall c R \ interior Ω) =
      surfaceMeasure (closedBall c R) + surfaceMeasure Ω := by
  have hdisj : Disjoint (sphere c R) (frontier Ω) :=
    disjoint_left.mpr fun y hysph hyfr ↦
      absurd (mem_sphere.mp hysph) (mem_ball.mp (hsub (hΩ.frontier_subset hyfr))).ne
  rw [surfaceMeasure_def, surfaceMeasure_def, surfaceMeasure_def,
    frontier_closedBall_sdiff_interior hΩ c hR hsub, frontier_closedBall_eq_sphere_of_pos c hR]
  exact Measure.restrict_union hdisj isClosed_frontier.measurableSet

/-- Outward unit normal of `closedBall c R \ interior Ω` on the outer sphere `sphere c R`:
`R⁻¹ • (y - c)`. -/
theorem boundaryOutwardUnitNormal_closedBall_sdiff_interior_outer (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) (hsub : Ω ⊆ ball c R)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ sphere c R) :
    boundaryOutwardUnitNormal (closedBall c R \ interior Ω) y = R⁻¹ • (y - c) := by
  have hΩ' := isCompactSmoothDomain_closedBall_sdiff_interior hΩ c hR hsub
  have hyfr' : y ∈ frontier (interior (closedBall c R \ interior Ω)) := by
    rw [hΩ'.frontier_interior, frontier_closedBall_sdiff_interior hΩ c hR hsub]; exact Or.inl hy
  have hynorm : ‖y - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy
  let φ : E n → ℝ := fun z ↦ ‖z - c‖ ^ 2 - R ^ 2
  have hφ : ContDiff ℝ ∞ φ := (contDiff_norm_sub_sq c).sub contDiff_const
  have hgrad_y : gradient φ y = (2 : ℝ) • (y - c) := gradient_norm_sub_sq_sub_const c y (R ^ 2)
  have hgrad_ne : gradient φ y ≠ 0 := by
    rw [hgrad_y]; intro h0
    have hnorm0 : ‖(2 : ℝ) • (y - c)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hynorm] at hnorm0; linarith
  have hy_notΩ : y ∉ Ω := fun h ↦ absurd (mem_sphere.mp hy) (mem_ball.mp (hsub h)).ne
  have hchart : Ωᶜ ∩ interior (closedBall c R \ interior Ω) = Ωᶜ ∩ {z | φ z < 0} := by
    rw [interior_closedBall_sdiff_interior hΩ c hR]; ext z
    simp only [φ, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_ofPred]
    exact ⟨fun ⟨hzΩ, hzb, _⟩ ↦ ⟨hzΩ, by nlinarith [norm_nonneg (z - c)]⟩,
      fun ⟨hzΩ, hzφ⟩ ↦ ⟨hzΩ, by nlinarith [norm_nonneg (z - c)], hzΩ⟩⟩
  rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ'.isSmoothBoundedDomain_interior
      hyfr' hΩ.isClosed.isOpen_compl hy_notΩ hφ hgrad_ne hchart,
    hgrad_y, norm_smul, Real.norm_of_nonneg (by positivity), hynorm, mul_inv_rev, smul_smul]
  congr 1; field_simp

/-- Outward unit normal of `closedBall c R \ interior Ω` on the inner boundary `frontier Ω`:
`-boundaryOutwardUnitNormal Ω y`. -/
theorem boundaryOutwardUnitNormal_closedBall_sdiff_interior_inner (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) (hsub : Ω ⊆ ball c R)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier Ω) :
    boundaryOutwardUnitNormal (closedBall c R \ interior Ω) y =
      -boundaryOutwardUnitNormal Ω y := by
  have hΩ' := isCompactSmoothDomain_closedBall_sdiff_interior hΩ c hR hsub
  have hyfr : y ∈ frontier (interior Ω) := hΩ.frontier_interior.symm ▸ hy
  have hyfr' : y ∈ frontier (interior (closedBall c R \ interior Ω)) := by
    rw [hΩ'.frontier_interior, frontier_closedBall_sdiff_interior hΩ c hR hsub]; exact Or.inr hy
  obtain ⟨V, φ, hV, hyV, hφ, _, hgrad, hchart⟩ :=
    (isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior).2.2 y hyfr
  obtain ⟨hV₁, hchart₁⟩ := inner_chart_closedBall_sdiff_interior hΩ c hR hV hφ hchart
  have hg_neg : gradient (fun z ↦ -φ z) y = -gradient φ y :=
    gradient_neg_fun (hφ.differentiable (by simp) y)
  have hneg_grad : gradient (fun z ↦ -φ z) y ≠ 0 := by rw [hg_neg, neg_ne_zero]; exact hgrad
  rw [boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ'.isSmoothBoundedDomain_interior
      hyfr' hV₁ ⟨⟨hyV, hgrad⟩, hsub (hΩ.frontier_subset hy)⟩ hφ.neg hneg_grad hchart₁,
    boundaryOutwardUnitNormal_eq_of_definingFunction hn hΩ.isSmoothBoundedDomain_interior
      hyfr hV hyV hφ hgrad hchart, hg_neg, norm_neg, smul_neg]

end DomainSurgery

/-! ### Three-Dimensional Interior and Exterior Green's Representation Identities -/

section GreenIdentities

private theorem isFiniteMeasure_surfaceMeasure_compactSmoothDomain
    {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω) :
    IsFiniteMeasure (surfaceMeasure Ω) := by
  rw [← hΩ.surfaceMeasure_interior]
  exact isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior

private theorem integrable_surfaceMeasure_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω)
    {f : E3 → F} (hf : ContinuousOn f (frontier Ω)) :
    Integrable f (surfaceMeasure Ω) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) :=
    isFiniteMeasure_surfaceMeasure_compactSmoothDomain hΩ
  obtain ⟨C, hC⟩ := (hΩ.isCompact.of_isClosed_subset isClosed_frontier
    hΩ.frontier_subset).exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (surfaceMeasure Ω) := by
    rw [surfaceMeasure_def]; exact hf.aestronglyMeasurable isClosed_frontier.measurableSet
  exact Integrable.of_bound hmeas C
    ((ae_surfaceMeasure_frontier Ω).mono fun y hy ↦ hC y hy)

private theorem surfaceMeasure_real_closedBall_fin_three (c : E3) {r : ℝ} (hr : 0 < r) :
    (surfaceMeasure (closedBall c r)).real univ = 4 * Real.pi * r ^ 2 := by
  rw [Measure.real_def, surfaceMeasure_closedBall (by decide) c hr, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
  change (3 : ℝ) * r ^ 2 * volume.real (ball (0 : E3) 1) = 4 * Real.pi * r ^ 2
  calc (3 : ℝ) * r ^ 2 * volume.real (ball (0 : E3) 1)
      = ((3 : ℝ) * volume.real (ball (0 : E3) 1)) * r ^ 2 := by ring
    _ = 4 * Real.pi * r ^ 2 := by rw [three_mul_volume_real_unitBall_fin_three]

private theorem contDiffOn_gradient_of_isOpen {W : Set E3} (hW : IsOpen W)
    {u : E3 → ℝ} (hu : ContDiffOn ℝ 2 u W) :
    ContDiffOn ℝ 1 (gradient u) W :=
  (InnerProductSpace.toDual ℝ E3).symm.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hW (by norm_num))

private theorem greenSecondIdentity_interior_real {Ω W : Set E3}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {u : E3 → ℝ} (hu_cd : ContDiffOn ℝ 2 u W)
    (hu_harm : ∀ y ∈ W, Δ u y = 0) {x : E3} (hx : x ∉ Ω) :
    ∫ y, (newtonianKernel 3 (x - y) * fderiv ℝ u y (boundaryOutwardUnitNormal Ω y) -
        laplaceDoubleLayerKernel Ω x y * u y) ∂surfaceMeasure Ω = 0 := by
  let W' : Set E3 := W \ {x}
  have hW' : IsOpen W' := hW.sdiff isClosed_singleton
  have hsub' : Ω ⊆ W' := fun y hy ↦ ⟨hsub hy, fun hyx ↦ hx (hyx ▸ hy)⟩
  let g : E3 → ℝ := fun y ↦ newtonianKernel 3 (x - y)
  have hg_comm : g = fun y ↦ newtonianKernel 3 (y - x) :=
    funext fun y ↦ newtonianKernel_sub_comm 3 x y
  have hg_at : ∀ y ∈ W', ContDiffAt ℝ 2 g y := fun y hy ↦ by
    rw [hg_comm]; exact contDiffAt_newtonianKernel_sub 3 hy.2
  have hg_cd : ContDiffOn ℝ 2 g W' := fun y hy ↦ (hg_at y hy).contDiffWithinAt
  have hg_harm : ∀ y ∈ W', Δ g y = 0 := fun y hy ↦ by
    rw [hg_comm]; exact laplacian_newtonianKernel_sub 3 hy.2
  have hu_cd' : ContDiffOn ℝ 2 u W' := hu_cd.mono sdiff_subset
  have hgu_cd : ContDiffOn ℝ 1 (gradient u) W' := contDiffOn_gradient_of_isOpen hW' hu_cd'
  have hgg_cd : ContDiffOn ℝ 1 (gradient g) W' := contDiffOn_gradient_of_isOpen hW' hg_cd
  let F : E3 → E3 := fun y ↦ g y • gradient u y + (-u y) • gradient g y
  have hF_cd : ContDiffOn ℝ 1 F W' :=
    ((hg_cd.of_le (by norm_num)).smul hgu_cd).add (((hu_cd'.of_le (by norm_num)).neg).smul hgg_cd)
  have hdiv0 : ∀ y ∈ Ω, divVec F y = 0 := fun y hy ↦ by
    have hyW' : y ∈ W' := hsub' hy
    have hu_at : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (hW.mem_nhds hyW'.1)
    have hg_at_y : ContDiffAt ℝ 2 g y := hg_at y hyW'
    have hdu : DifferentiableAt ℝ u y := hu_at.differentiableAt (by norm_num)
    have hdg : DifferentiableAt ℝ g y := hg_at_y.differentiableAt (by norm_num)
    have hdgu : DifferentiableAt ℝ (gradient u) y :=
      (hgu_cd.contDiffAt (hW'.mem_nhds hyW')).differentiableAt one_ne_zero
    have hdgg : DifferentiableAt ℝ (gradient g) y :=
      (hgg_cd.contDiffAt (hW'.mem_nhds hyW')).differentiableAt one_ne_zero
    have hdu_neg : DifferentiableAt ℝ (fun z ↦ -u z) y := hdu.neg
    dsimp only [F]
    rw [divVec_add (show DifferentiableAt ℝ (fun z ↦ g z • gradient u z) y from hdg.smul hdgu)
        (show DifferentiableAt ℝ (fun z ↦ -u z • gradient g z) y from hdu_neg.smul hdgg),
      divVec_smul_fun hdg hdgu, divVec_smul_fun hdu_neg hdgg, gradient_neg_fun hdu,
      divVec_gradient_eq_laplacian hu_at, divVec_gradient_eq_laplacian hg_at_y,
      hu_harm y hyW'.1, hg_harm y hyW', inner_neg_left, real_inner_comm (gradient u y)]
    ring
  have hgg := gaussGreen_outward (by decide) hΩ hW' hsub' hF_cd
  have hint0 : ∫ y in Ω, divVec F y = 0 :=
    (setIntegral_congr_fun hΩ.isClosed.measurableSet fun y hy ↦ hdiv0 y hy).trans (by simp)
  rw [hint0] at hgg
  rw [← hgg.symm]
  refine integral_congr_ae ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with y hy
  have hyW' : y ∈ W' := hsub' (hΩ.frontier_subset hy)
  have hdu : DifferentiableAt ℝ u y :=
    (hu_cd.contDiffAt (hW.mem_nhds hyW'.1)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ g y := (hg_at y hyW').differentiableAt (by norm_num)
  have hgu_in : ⟪gradient u y, boundaryOutwardUnitNormal Ω y⟫_ℝ =
      fderiv ℝ u y (boundaryOutwardUnitNormal Ω y) := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp hdu.hasGradientAt).fderiv]; rfl
  have hgg_in : ⟪gradient g y, boundaryOutwardUnitNormal Ω y⟫_ℝ =
      laplaceDoubleLayerKernel Ω x y := by
    rw [laplaceDoubleLayerKernel_def, (hasGradientAt_iff_hasFDerivAt.mp hdg.hasGradientAt).fderiv]
    rfl
  simp only [F, inner_add_left, real_inner_smul_left, hgu_in, hgg_in]; ring

private theorem continuousOn_singleLayerIntegrand {Ω W : Set E3}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : frontier Ω ⊆ W)
    {u : E3 → ℂ} (hu : ContDiffOn ℝ 1 u W) {x : E3} (hx : x ∉ frontier Ω) :
    ContinuousOn (fun y ↦ (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv Ω u y)
      (frontier Ω) := by
  have hG : ContinuousOn (fun y ↦ (newtonianKernel 3 (x - y) : ℂ)) (frontier Ω) := by
    refine Complex.continuous_ofReal.comp_continuousOn fun y hy ↦ ?_
    have hxy : y ≠ x := fun h ↦ hx (by rwa [← h])
    rw [funext fun z ↦ newtonianKernel_sub_comm 3 x z]
    exact (contDiffAt_newtonianKernel_sub 3 hxy).continuousAt.continuousWithinAt
  exact hG.mul (((hu.continuousOn_fderiv_of_isOpen hW le_rfl).mono hsub).clm_apply
    (hΩ.continuousOn_boundaryOutwardUnitNormal (by decide)))

private theorem continuousOn_doubleLayerIntegrand {Ω : Set E3}
    (hΩ : IsCompactSmoothDomain Ω) {u : E3 → ℂ} (hu : ContinuousOn u (frontier Ω))
    {x : E3} (hx : x ∉ frontier Ω) :
    ContinuousOn (fun y ↦ (laplaceDoubleLayerKernel Ω x y : ℂ) * u y) (frontier Ω) := by
  have hcd : ContDiffOn ℝ 2 (fun z ↦ newtonianKernel 3 (x - z)) ({x}ᶜ) := fun y hy ↦ by
    rw [funext fun z ↦ newtonianKernel_sub_comm 3 x z]
    exact (contDiffAt_newtonianKernel_sub 3 hy).contDiffWithinAt
  have hfd := hcd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by norm_num)
  have hK : ContinuousOn (fun y ↦ laplaceDoubleLayerKernel Ω x y) (frontier Ω) :=
    (hfd.mono fun y hy h ↦ hx (h ▸ hy)).clm_apply
      (hΩ.continuousOn_boundaryOutwardUnitNormal (by decide))
  exact (Complex.continuous_ofReal.comp_continuousOn hK).mul hu

/-- **Interior Green's Second Identity in `ℝ³`**: if `u : ℝ³ → ℂ` is `C²` and harmonic on an open
neighborhood `W` of a compact smooth-boundary domain `Ω`, then for every exterior point `x ∉ Ω`,
`laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x - laplaceDoubleLayer Ω u x = 0`. -/
theorem greenSecondIdentity_interior {Ω W : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu_cd : ContDiffOn ℝ 2 u W)
    (hu_harm : ∀ y ∈ W, Δ u y = 0) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ Ω) :
    laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x - laplaceDoubleLayer Ω u x = 0 := by
  let uRe : E3 → ℝ := fun z ↦ (u z).re
  let uIm : E3 → ℝ := fun z ↦ (u z).im
  have huRe_cd : ContDiffOn ℝ 2 uRe W := Complex.reCLM.contDiff.comp_contDiffOn hu_cd
  have huIm_cd : ContDiffOn ℝ 2 uIm W := Complex.imCLM.contDiff.comp_contDiffOn hu_cd
  have huRe_harm : ∀ y ∈ W, Δ uRe y = 0 := fun y hy ↦ by
    have h := (hu_cd.contDiffAt (hW.mem_nhds hy)).laplacian_CLM_comp_left (l := Complex.reCLM)
    change Δ uRe y = (Δ u y).re at h; rw [h, hu_harm y hy, Complex.zero_re]
  have huIm_harm : ∀ y ∈ W, Δ uIm y = 0 := fun y hy ↦ by
    have h := (hu_cd.contDiffAt (hW.mem_nhds hy)).laplacian_CLM_comp_left (l := Complex.imCLM)
    change Δ uIm y = (Δ u y).im at h; rw [h, hu_harm y hy, Complex.zero_im]
  have hRe0 := greenSecondIdentity_interior_real hΩ hW hsub huRe_cd huRe_harm hx
  have hIm0 := greenSecondIdentity_interior_real hΩ hW hsub huIm_cd huIm_harm hx
  have hxfr : x ∉ frontier Ω := fun h ↦ hx (hΩ.frontier_subset h)
  have hfrW : frontier Ω ⊆ W := hΩ.frontier_subset.trans hsub
  have hSc := continuousOn_singleLayerIntegrand hΩ hW hfrW (hu_cd.of_le (by norm_num)) hxfr
  have hDc := continuousOn_doubleLayerIntegrand hΩ (hu_cd.continuousOn.mono hfrW) hxfr
  have hint : Integrable (fun y ↦ (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv Ω u y -
      (laplaceDoubleLayerKernel Ω x y : ℂ) * u y) (surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuousOn hΩ hSc).sub
      (integrable_surfaceMeasure_of_continuousOn hΩ hDc)
  rw [laplaceSingleLayer_def, laplaceDoubleLayer_def,
    ← integral_sub (integrable_surfaceMeasure_of_continuousOn hΩ hSc)
      (integrable_surfaceMeasure_of_continuousOn hΩ hDc)]
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, Complex.zero_re]
    refine (integral_congr_ae ?_).trans hRe0
    filter_upwards [ae_surfaceMeasure_frontier Ω] with y hy
    have hdu : DifferentiableAt ℝ u y :=
      (hu_cd.contDiffAt (hW.mem_nhds (hfrW hy))).differentiableAt (by norm_num)
    have hfRe : fderiv ℝ uRe y = Complex.reCLM.comp (fderiv ℝ u y) :=
      (Complex.reCLM.hasFDerivAt.comp y hdu.hasFDerivAt).fderiv
    simp [boundaryNormalDeriv_def, hfRe, uRe]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, Complex.zero_im]
    refine (integral_congr_ae ?_).trans hIm0
    filter_upwards [ae_surfaceMeasure_frontier Ω] with y hy
    have hdu : DifferentiableAt ℝ u y :=
      (hu_cd.contDiffAt (hW.mem_nhds (hfrW hy))).differentiableAt (by norm_num)
    have hfIm : fderiv ℝ uIm y = Complex.imCLM.comp (fderiv ℝ u y) :=
      (Complex.imCLM.hasFDerivAt.comp y hdu.hasFDerivAt).fderiv
    simp [boundaryNormalDeriv_def, hfIm, uIm]

/-- **Interior Green's Third Identity in `ℝ³`**: if `u : ℝ³ → ℂ` is `C²` and harmonic on an open
neighborhood `W` of a compact smooth-boundary domain `Ω`, then for every interior point
`x ∈ interior Ω`,
`laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x - laplaceDoubleLayer Ω u x = u x`. -/
theorem greenThirdIdentity_interior {Ω W : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu_cd : ContDiffOn ℝ 2 u W)
    (hu_harm : ∀ y ∈ W, Δ u y = 0) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ interior Ω) :
    laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x - laplaceDoubleLayer Ω u x = u x := by
  let D : ℂ :=
    (laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x - laplaceDoubleLayer Ω u x) - u x
  suffices hD : D = 0 by exact sub_eq_zero.mp hD
  by_contra hD_ne
  have hε : 0 < ‖D‖ := norm_pos_iff.mpr hD_ne
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hcb₀_sub : closedBall x (r₀ / 2) ⊆ interior Ω :=
    (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub
  obtain ⟨δ, hδ, hδ_u⟩ := Metric.continuousAt_iff.mp
    (hu_cd.continuousOn.continuousAt (hW.mem_nhds (hsub (interior_subset hx))))
    (‖D‖ / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (r₀ / 2)).exists_bound_of_continuousOn
    (((hu_cd.of_le (by norm_num)).continuousOn_fderiv_of_isOpen hW le_rfl).mono
      (hcb₀_sub.trans (interior_subset.trans hsub)))
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self (half_pos hr₀).le))
  let r : ℝ := min (min (r₀ / 2) (δ / 2)) ((‖D‖ / 4) / (M + 1))
  have hr : 0 < r :=
    lt_min (lt_min (half_pos hr₀) (half_pos hδ)) (div_pos (by positivity) (by positivity))
  have hr_le_r₀ : r ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_lt_δ : r < δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hr_M : M * r < ‖D‖ / 2 := by
    have hr_le : r ≤ (‖D‖ / 4) / (M + 1) := min_le_right _ _
    calc M * r ≤ (M + 1) * ((‖D‖ / 4) / (M + 1)) := by gcongr; linarith
      _ = ‖D‖ / 4 := mul_div_cancel₀ _ (by positivity)
      _ < ‖D‖ / 2 := by linarith
  have hcb_sub : closedBall x r ⊆ interior Ω :=
    (closedBall_subset_closedBall hr_le_r₀).trans hcb₀_sub
  let Ωr : Set E3 := Ω \ ball x r
  have hΩr : IsCompactSmoothDomain Ωr := isCompactSmoothDomain_sdiff_ball hΩ hr hcb_sub
  have hx_not_Ωr : x ∉ Ωr := fun h ↦ h.2 (mem_ball_self hr)
  have h2nd := greenSecondIdentity_interior hΩr hW (sdiff_subset.trans hsub) hu_cd hu_harm hx_not_Ωr
  have hxfr_Ωr : x ∉ frontier Ωr := fun h ↦ hx_not_Ωr (hΩr.frontier_subset h)
  have hfr_sub_W : frontier Ωr ⊆ W := hΩr.frontier_subset.trans (sdiff_subset.trans hsub)
  have hS_cont :=
    continuousOn_singleLayerIntegrand hΩr hW hfr_sub_W (hu_cd.of_le (by norm_num)) hxfr_Ωr
  have hD_cont :=
    continuousOn_doubleLayerIntegrand hΩr (hu_cd.continuousOn.mono hfr_sub_W) hxfr_Ωr
  have hB : IsCompactSmoothDomain (closedBall x r) := isCompactSmoothDomain_closedBall x hr
  have : IsFiniteMeasure (surfaceMeasure (closedBall x r)) :=
    isFiniteMeasure_surfaceMeasure_compactSmoothDomain hB
  have hfrΩ_sub : frontier Ω ⊆ frontier Ωr := by
    rw [frontier_sdiff_ball hΩ hr hcb_sub]; exact subset_union_left
  have hfrB_sub : frontier (closedBall x r) ⊆ frontier Ωr := by
    rw [frontier_sdiff_ball hΩ hr hcb_sub, frontier_closedBall_eq_sphere (by decide) x hr]
    exact subset_union_right
  have hS_split : laplaceSingleLayer Ωr (boundaryNormalDeriv Ωr u) x =
      laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x +
        ∫ y, (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv Ωr u y
          ∂surfaceMeasure (closedBall x r) := by
    rw [laplaceSingleLayer_def, surfaceMeasure_sdiff_ball hΩ hr hcb_sub,
      integral_add_measure (integrable_surfaceMeasure_of_continuousOn hΩ (hS_cont.mono hfrΩ_sub))
        (integrable_surfaceMeasure_of_continuousOn hB (hS_cont.mono hfrB_sub))]
    congr 1; rw [laplaceSingleLayer_def]; refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with y hy
    rw [boundaryNormalDeriv_def, boundaryNormalDeriv_def,
      boundaryOutwardUnitNormal_sdiff_ball_outer (by decide) hΩ hr hcb_sub hy]
  have hD_split : laplaceDoubleLayer Ωr u x =
      laplaceDoubleLayer Ω u x +
        ∫ y, (laplaceDoubleLayerKernel Ωr x y : ℂ) * u y ∂surfaceMeasure (closedBall x r) := by
    rw [laplaceDoubleLayer_def, surfaceMeasure_sdiff_ball hΩ hr hcb_sub,
      integral_add_measure (integrable_surfaceMeasure_of_continuousOn hΩ (hD_cont.mono hfrΩ_sub))
        (integrable_surfaceMeasure_of_continuousOn hB (hD_cont.mono hfrB_sub))]
    congr 1; rw [laplaceDoubleLayer_def]; refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with y hy
    rw [laplaceDoubleLayerKernel_def, laplaceDoubleLayerKernel_def,
      boundaryOutwardUnitNormal_sdiff_ball_outer (by decide) hΩ hr hcb_sub hy]
  have hS_ball_le :
      ‖∫ y, (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv Ωr u y
        ∂surfaceMeasure (closedBall x r)‖ ≤ M * r := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hbound : ∀ᵐ y ∂surfaceMeasure (closedBall x r),
        ‖(newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv Ωr u y‖ ≤
          (4 * Real.pi * r)⁻¹ * M := by
      filter_upwards [ae_surfaceMeasure_frontier (closedBall x r)] with y hy
      rw [frontier_closedBall_eq_sphere (by decide) x hr] at hy
      have hynorm : ‖y - x‖ = r := by simpa [mem_sphere, dist_eq_norm] using hy
      have hν_norm : ‖boundaryOutwardUnitNormal Ωr y‖ = 1 := by
        rw [boundaryOutwardUnitNormal_sdiff_ball_inner (by decide) hΩ hr hcb_sub hy, norm_neg,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hynorm, inv_mul_cancel₀ hr.ne']
      rw [norm_mul, Complex.norm_real, newtonianKernel_three, norm_sub_rev x y, hynorm,
        Real.norm_of_nonneg (by positivity), boundaryNormalDeriv_def]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖fderiv ℝ u y (boundaryOutwardUnitNormal Ωr y)‖
          ≤ ‖fderiv ℝ u y‖ * ‖boundaryOutwardUnitNormal Ωr y‖ := (fderiv ℝ u y).le_opNorm _
        _ = ‖fderiv ℝ u y‖ := by rw [hν_norm, mul_one]
        _ ≤ M := hM y (closedBall_subset_closedBall hr_le_r₀ (sphere_subset_closedBall hy))
    calc ‖∫ y, (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv Ωr u y
            ∂surfaceMeasure (closedBall x r)‖
        ≤ ((4 * Real.pi * r)⁻¹ * M) * (surfaceMeasure (closedBall x r)).real univ :=
          norm_integral_le_of_norm_le_const hbound
      _ = M * r := by
          rw [surfaceMeasure_real_closedBall_fin_three x hr]
          have := Real.pi_ne_zero; have := hr.ne'; field_simp
  have hD_ball_le :
      ‖(∫ y, (laplaceDoubleLayerKernel Ωr x y : ℂ) * u y ∂surfaceMeasure (closedBall x r)) -
        u x‖ ≤ ‖D‖ / 2 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hconst_ux : u x =
        ∫ y, (((4 * Real.pi * r ^ 2)⁻¹ : ℝ) : ℂ) * u x ∂surfaceMeasure (closedBall x r) := by
      have harea := surfaceMeasure_real_closedBall_fin_three x hr
      rw [Measure.real_def] at harea
      rw [integral_const, Measure.real_def, Complex.real_smul, harea]; push_cast; field_simp
    have hK_ae : (fun y ↦ (laplaceDoubleLayerKernel Ωr x y : ℂ) * u y) =ᵐ[
          surfaceMeasure (closedBall x r)]
        fun y ↦ (((4 * Real.pi * r ^ 2)⁻¹ : ℝ) : ℂ) * u y := by
      filter_upwards [ae_surfaceMeasure_frontier (closedBall x r)] with y hy
      rw [frontier_closedBall_eq_sphere (by decide) x hr] at hy
      have hynorm : ‖x - y‖ = r := by
        rw [norm_sub_rev]; simpa [mem_sphere, dist_eq_norm] using hy
      have hxy : x ≠ y := fun h ↦ hr.ne' (by simpa [h] using hynorm.symm)
      rw [laplaceDoubleLayerKernel_eq_of_ne Ωr hxy,
        boundaryOutwardUnitNormal_sdiff_ball_inner (by decide) hΩ hr hcb_sub hy]
      have hneg : -(r⁻¹ • (y - x)) = r⁻¹ • (x - y) := by rw [← smul_neg, neg_sub]
      rw [hneg, real_inner_smul_right, real_inner_self_eq_norm_sq, hynorm]; congr 1
      push_cast; field_simp
    have hint1 : Integrable (fun y ↦ (((4 * Real.pi * r ^ 2)⁻¹ : ℝ) : ℂ) * u y)
        (surfaceMeasure (closedBall x r)) :=
      (integrable_surfaceMeasure_of_continuousOn hB (hD_cont.mono hfrB_sub)).congr hK_ae
    rw [integral_congr_ae hK_ae, hconst_ux, ← integral_sub hint1 (integrable_const _)]
    have hbound : ∀ᵐ y ∂surfaceMeasure (closedBall x r),
        ‖(((4 * Real.pi * r ^ 2)⁻¹ : ℝ) : ℂ) * u y -
          (((4 * Real.pi * r ^ 2)⁻¹ : ℝ) : ℂ) * u x‖ ≤
          (4 * Real.pi * r ^ 2)⁻¹ * (‖D‖ / 2) := by
      filter_upwards [ae_surfaceMeasure_frontier (closedBall x r)] with y hy
      rw [frontier_closedBall_eq_sphere (by decide) x hr] at hy
      have hydist : dist y x < δ := by rwa [mem_sphere.mp hy]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hδ_u hydist).le)
        (by positivity)
    calc ‖∫ y, ((((4 * Real.pi * r ^ 2)⁻¹ : ℝ) : ℂ) * u y -
            (((4 * Real.pi * r ^ 2)⁻¹ : ℝ) : ℂ) * u x) ∂surfaceMeasure (closedBall x r)‖
        ≤ ((4 * Real.pi * r ^ 2)⁻¹ * (‖D‖ / 2)) * (surfaceMeasure (closedBall x r)).real univ :=
          norm_integral_le_of_norm_le_const hbound
      _ = ‖D‖ / 2 := by
          rw [surfaceMeasure_real_closedBall_fin_three x hr]
          have := Real.pi_ne_zero; have := hr.ne'; field_simp
  have hD_eq : D =
      -(∫ y, (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv Ωr u y
          ∂surfaceMeasure (closedBall x r)) +
        ((∫ y, (laplaceDoubleLayerKernel Ωr x y : ℂ) * u y ∂surfaceMeasure (closedBall x r)) -
          u x) := by
    simp only [D]; rw [hS_split, hD_split] at h2nd; linear_combination h2nd
  have hlt : ‖D‖ < ‖D‖ := by
    calc ‖D‖
        ≤ ‖∫ y, (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv Ωr u y
              ∂surfaceMeasure (closedBall x r)‖ +
            ‖(∫ y, (laplaceDoubleLayerKernel Ωr x y : ℂ) * u y
                ∂surfaceMeasure (closedBall x r)) - u x‖ := by
          rw [hD_eq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
      _ < ‖D‖ / 2 + ‖D‖ / 2 := add_lt_add_of_lt_of_le (hS_ball_le.trans_lt hr_M) hD_ball_le
      _ = ‖D‖ := add_halves ‖D‖
  exact hlt.false

/-- **Gauss's Law (Interior)**: for any compact smooth-boundary domain `Ω ⊆ ℝ³`, constant
`c : ℂ`, and interior point `x ∈ interior Ω`, `laplaceDoubleLayer Ω (fun _ ↦ c) x = -c`. -/
theorem laplaceDoubleLayer_const_interior {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (c : ℂ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ interior Ω) :
    laplaceDoubleLayer Ω (fun _ ↦ c) x = -c := by
  have h := greenThirdIdentity_interior hΩ isOpen_univ (subset_univ Ω)
    (contDiffOn_const (c := c)) (fun _ _ ↦ by simp) hx
  have hbn : boundaryNormalDeriv Ω (fun _ ↦ c) = 0 := funext fun y ↦ boundaryNormalDeriv_const Ω c y
  rw [hbn, laplaceSingleLayer_zero, zero_sub, neg_eq_iff_eq_neg] at h
  exact h

/-- **Gauss's Law (Exterior)**: for any compact smooth-boundary domain `Ω ⊆ ℝ³`, constant
`c : ℂ`, and exterior point `x ∉ Ω`, `laplaceDoubleLayer Ω (fun _ ↦ c) x = 0`. -/
theorem laplaceDoubleLayer_const_exterior {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (c : ℂ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ Ω) :
    laplaceDoubleLayer Ω (fun _ ↦ c) x = 0 := by
  have h := greenSecondIdentity_interior hΩ isOpen_univ (subset_univ Ω)
    (contDiffOn_const (c := c)) (fun _ _ ↦ by simp) hx
  have hbn : boundaryNormalDeriv Ω (fun _ ↦ c) = 0 := funext fun y ↦ boundaryNormalDeriv_const Ω c y
  rw [hbn, laplaceSingleLayer_zero, zero_sub, neg_eq_zero] at h
  exact h

private theorem norm_outerSphere_green_le {W : Set E3} (hW : IsOpen W)
    {u : E3 → ℂ} (hu_cd : ContDiffOn ℝ 2 u W) {C R₀ R : ℝ}
    (hu_decay : ∀ y, R₀ ≤ ‖y‖ → ‖u y‖ ≤ C / ‖y‖ ∧ ‖fderiv ℝ u y‖ ≤ C / ‖y‖ ^ 2)
    {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω) (hsubW : (interior Ω)ᶜ ⊆ W)
    (hsubR : Ω ⊆ ball 0 R) {x : E3} (hxfrΩ : x ∉ frontier Ω) (hRR₀ : R₀ ≤ R)
    (hRx : 2 * ‖x‖ + 1 ≤ R) :
    ‖laplaceSingleLayer (closedBall 0 R \ interior Ω)
        (boundaryNormalDeriv (closedBall 0 R \ interior Ω) u) x -
      laplaceDoubleLayer (closedBall 0 R \ interior Ω) u x -
      (laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x)‖ ≤
      6 * max C 0 / R := by
  let ΩR : Set E3 := closedBall 0 R \ interior Ω
  have hR : 0 < R := by linarith [norm_nonneg x]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hΩR : IsCompactSmoothDomain ΩR :=
    isCompactSmoothDomain_closedBall_sdiff_interior hΩ 0 hR hsubR
  have hB : IsCompactSmoothDomain (closedBall (0 : E3) R) := isCompactSmoothDomain_closedBall 0 hR
  have : IsFiniteMeasure (surfaceMeasure (closedBall (0 : E3) R)) :=
    isFiniteMeasure_surfaceMeasure_compactSmoothDomain hB
  have hxfr_ΩR : x ∉ frontier ΩR := by
    rw [frontier_closedBall_sdiff_interior hΩ 0 hR hsubR, mem_union]
    rintro (h | h)
    · rw [mem_sphere, dist_zero_right] at h; linarith [norm_nonneg x]
    · exact hxfrΩ h
  have hfr_sub_W : frontier ΩR ⊆ W :=
    hΩR.frontier_subset.trans (Subset.trans (fun _ hy ↦ hy.2) hsubW)
  have hS_cont :=
    continuousOn_singleLayerIntegrand hΩR hW hfr_sub_W (hu_cd.of_le (by norm_num)) hxfr_ΩR
  have hD_cont :=
    continuousOn_doubleLayerIntegrand hΩR (hu_cd.continuousOn.mono hfr_sub_W) hxfr_ΩR
  have hfrB_sub : frontier (closedBall (0 : E3) R) ⊆ frontier ΩR := by
    rw [frontier_closedBall_sdiff_interior hΩ 0 hR hsubR,
      frontier_closedBall_eq_sphere (by decide) 0 hR]
    exact subset_union_left
  have hfrΩ_sub : frontier Ω ⊆ frontier ΩR := by
    rw [frontier_closedBall_sdiff_interior hΩ 0 hR hsubR]; exact subset_union_right
  have hS_split : laplaceSingleLayer ΩR (boundaryNormalDeriv ΩR u) x =
      (∫ y, (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv ΩR u y
          ∂surfaceMeasure (closedBall 0 R)) -
        laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x := by
    rw [laplaceSingleLayer_def, surfaceMeasure_closedBall_sdiff_interior hΩ 0 hR hsubR,
      integral_add_measure (integrable_surfaceMeasure_of_continuousOn hB (hS_cont.mono hfrB_sub))
        (integrable_surfaceMeasure_of_continuousOn hΩ (hS_cont.mono hfrΩ_sub)), sub_eq_add_neg]
    congr 1; rw [laplaceSingleLayer_def, ← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with y hy
    rw [boundaryNormalDeriv_def, boundaryNormalDeriv_def,
      boundaryOutwardUnitNormal_closedBall_sdiff_interior_inner (by decide) hΩ 0 hR hsubR hy,
      map_neg, mul_neg]
  have hD_split : laplaceDoubleLayer ΩR u x =
      (∫ y, (laplaceDoubleLayerKernel ΩR x y : ℂ) * u y ∂surfaceMeasure (closedBall 0 R)) -
        laplaceDoubleLayer Ω u x := by
    rw [laplaceDoubleLayer_def, surfaceMeasure_closedBall_sdiff_interior hΩ 0 hR hsubR,
      integral_add_measure (integrable_surfaceMeasure_of_continuousOn hB (hD_cont.mono hfrB_sub))
        (integrable_surfaceMeasure_of_continuousOn hΩ (hD_cont.mono hfrΩ_sub)), sub_eq_add_neg]
    congr 1; rw [laplaceDoubleLayer_def, ← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with y hy
    rw [laplaceDoubleLayerKernel_def, laplaceDoubleLayerKernel_def,
      boundaryOutwardUnitNormal_closedBall_sdiff_interior_inner (by decide) hΩ 0 hR hsubR hy,
      map_neg, Complex.ofReal_neg, neg_mul]
  change ‖laplaceSingleLayer ΩR (boundaryNormalDeriv ΩR u) x - laplaceDoubleLayer ΩR u x -
      (laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x)‖ ≤ _
  have hdiff_eq :
      laplaceSingleLayer ΩR (boundaryNormalDeriv ΩR u) x - laplaceDoubleLayer ΩR u x -
        (laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x) =
      ∫ y, ((newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv ΩR u y -
        (laplaceDoubleLayerKernel ΩR x y : ℂ) * u y) ∂surfaceMeasure (closedBall 0 R) := by
    calc laplaceSingleLayer ΩR (boundaryNormalDeriv ΩR u) x - laplaceDoubleLayer ΩR u x -
            (laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x)
        = (∫ y, (newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv ΩR u y
              ∂surfaceMeasure (closedBall 0 R)) -
            (∫ y, (laplaceDoubleLayerKernel ΩR x y : ℂ) * u y
              ∂surfaceMeasure (closedBall 0 R)) := by rw [hS_split, hD_split]; ring
      _ = ∫ y, ((newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv ΩR u y -
            (laplaceDoubleLayerKernel ΩR x y : ℂ) * u y) ∂surfaceMeasure (closedBall 0 R) :=
          (integral_sub (integrable_surfaceMeasure_of_continuousOn hB (hS_cont.mono hfrB_sub))
            (integrable_surfaceMeasure_of_continuousOn hB (hD_cont.mono hfrB_sub))).symm
  rw [hdiff_eq]
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hC_le : C ≤ C' := le_max_left C 0
  have hbound : ∀ᵐ y ∂surfaceMeasure (closedBall (0 : E3) R),
      ‖(newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv ΩR u y -
        (laplaceDoubleLayerKernel ΩR x y : ℂ) * u y‖ ≤
        ((4 * Real.pi * (R / 2))⁻¹ * (C' / R ^ 2) +
          (4 * Real.pi * (R / 2) ^ 2)⁻¹ * (C' / R)) := by
    filter_upwards [ae_surfaceMeasure_frontier (closedBall 0 R)] with y hy
    rw [frontier_closedBall_eq_sphere (by decide) 0 hR] at hy
    have hynorm : ‖y‖ = R := by simpa [mem_sphere, dist_zero_right] using hy
    have hxy_ge : R / 2 ≤ ‖x - y‖ := by
      have htri := norm_sub_norm_le y x; rw [hynorm, norm_sub_rev] at htri; linarith
    have hxy_pos : 0 < ‖x - y‖ := (half_pos hR).trans_le hxy_ge
    have hxy_ne : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp hxy_pos.ne')
    have hν_norm : ‖boundaryOutwardUnitNormal ΩR y‖ = 1 :=
      norm_boundaryOutwardUnitNormal (by decide) hΩR.isSmoothBoundedDomain_interior
        (hΩR.frontier_interior.symm ▸ hfrB_sub (by
          rw [frontier_closedBall_eq_sphere (by decide) 0 hR]; exact hy))
    have hdec := hu_decay y (hRR₀.trans_eq hynorm.symm)
    rw [hynorm] at hdec
    have hdu_le : ‖boundaryNormalDeriv ΩR u y‖ ≤ C' / R ^ 2 := by
      rw [boundaryNormalDeriv_def]
      calc ‖fderiv ℝ u y (boundaryOutwardUnitNormal ΩR y)‖
          ≤ ‖fderiv ℝ u y‖ * ‖boundaryOutwardUnitNormal ΩR y‖ := (fderiv ℝ u y).le_opNorm _
        _ = ‖fderiv ℝ u y‖ := by rw [hν_norm, mul_one]
        _ ≤ C' / R ^ 2 := hdec.2.trans (div_le_div_of_nonneg_right hC_le (sq_nonneg R))
    have hG_le : ‖(newtonianKernel 3 (x - y) : ℂ)‖ ≤ (4 * Real.pi * (R / 2))⁻¹ := by
      rw [Complex.norm_real, newtonianKernel_three,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      exact inv_anti₀ (by positivity) (by gcongr)
    have hden_pos : 0 < 4 * Real.pi * ‖x - y‖ ^ 3 := by positivity
    have hK_le : ‖(laplaceDoubleLayerKernel ΩR x y : ℂ)‖ ≤ (4 * Real.pi * (R / 2) ^ 2)⁻¹ := by
      rw [Complex.norm_real, laplaceDoubleLayerKernel_eq_of_ne ΩR hxy_ne, Real.norm_eq_abs,
        abs_div, abs_of_pos hden_pos]
      have hin_le : |⟪x - y, boundaryOutwardUnitNormal ΩR y⟫_ℝ| ≤ ‖x - y‖ := by
        calc |⟪x - y, boundaryOutwardUnitNormal ΩR y⟫_ℝ|
            ≤ ‖x - y‖ * ‖boundaryOutwardUnitNormal ΩR y‖ := abs_real_inner_le_norm _ _
          _ = ‖x - y‖ := by rw [hν_norm, mul_one]
      calc |⟪x - y, boundaryOutwardUnitNormal ΩR y⟫_ℝ| / (4 * Real.pi * ‖x - y‖ ^ 3)
          ≤ ‖x - y‖ / (4 * Real.pi * ‖x - y‖ ^ 3) :=
            div_le_div_of_nonneg_right hin_le hden_pos.le
        _ = (4 * Real.pi * ‖x - y‖ ^ 2)⁻¹ := by
            have hne : ‖x - y‖ ≠ 0 := hxy_pos.ne'
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp
        _ ≤ (4 * Real.pi * (R / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hG_le hdu_le (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul hK_le (hdec.1.trans (div_le_div_of_nonneg_right hC_le hR.le))
        (norm_nonneg _) (by positivity)
  calc ‖∫ y, ((newtonianKernel 3 (x - y) : ℂ) * boundaryNormalDeriv ΩR u y -
          (laplaceDoubleLayerKernel ΩR x y : ℂ) * u y) ∂surfaceMeasure (closedBall 0 R)‖
      ≤ ((4 * Real.pi * (R / 2))⁻¹ * (C' / R ^ 2) +
          (4 * Real.pi * (R / 2) ^ 2)⁻¹ * (C' / R)) *
          (surfaceMeasure (closedBall (0 : E3) R)).real univ :=
        norm_integral_le_of_norm_le_const hbound
    _ = 6 * C' / R := by
        rw [surfaceMeasure_real_closedBall_fin_three 0 hR]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hR_ne : R ≠ 0 := hR.ne'
        field_simp
        ring

private theorem exterior_green_eq_of_truncated {Ω W : Set E3}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : (interior Ω)ᶜ ⊆ W)
    {u : E3 → ℂ} (hu_cd : ContDiffOn ℝ 2 u W)
    (hu_decay : ∃ C R₀ : ℝ, 0 < R₀ ∧
      ∀ y, R₀ ≤ ‖y‖ → ‖u y‖ ≤ C / ‖y‖ ∧ ‖fderiv ℝ u y‖ ≤ C / ‖y‖ ^ 2)
    {x : E3} (hxfrΩ : x ∉ frontier Ω) {val : ℂ}
    (htrunc : ∀ R : ℝ, 0 < R → Ω ⊆ ball 0 R → 2 * ‖x‖ + 1 ≤ R →
      laplaceSingleLayer (closedBall 0 R \ interior Ω)
        (boundaryNormalDeriv (closedBall 0 R \ interior Ω) u) x -
      laplaceDoubleLayer (closedBall 0 R \ interior Ω) u x = val) :
    laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x = val := by
  let D : ℂ :=
    (laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x) - val
  suffices hD : D = 0 by exact sub_eq_zero.mp hD
  by_contra hD_ne
  have hε : 0 < ‖D‖ := norm_pos_iff.mpr hD_ne
  obtain ⟨C, R₀, hR₀, hdec⟩ := hu_decay
  obtain ⟨R₁, hR₁_sub⟩ := (Metric.isBounded_iff_subset_ball 0).mp hΩ.isBounded
  let R : ℝ := max (max R₀ (R₁ + 1)) (max (2 * ‖x‖ + 1) ((6 * max C 0 + 1) / (‖D‖ / 2)))
  have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_pos : 0 < R := hR₀.trans_le hRR₀
  have hRR₁ : R₁ < R := by
    have : R₁ + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _); linarith
  have hsubR : Ω ⊆ ball 0 R := hR₁_sub.trans (ball_subset_ball hRR₁.le)
  have hRx : 2 * ‖x‖ + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have houter := norm_outerSphere_green_le hW hu_cd hdec hΩ hsub hsubR hxfrΩ hRR₀ hRx
  have htr := htrunc R hR_pos hsubR hRx
  have hrew :
      laplaceSingleLayer (closedBall 0 R \ interior Ω)
        (boundaryNormalDeriv (closedBall 0 R \ interior Ω) u) x -
      laplaceDoubleLayer (closedBall 0 R \ interior Ω) u x -
      (laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x) = -D := by
    simp only [D]; linear_combination htr
  rw [hrew, norm_neg] at houter
  have hR_big : (6 * max C 0 + 1) / (‖D‖ / 2) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hlt : 6 * max C 0 / R < ‖D‖ := by
    have hmul : 6 * max C 0 < (‖D‖ / 2) * R := by
      have := (div_le_iff₀ (half_pos hε)).mp hR_big; linarith
    have hdiv : 6 * max C 0 / R < ‖D‖ / 2 := (div_lt_iff₀ hR_pos).mpr hmul
    linarith
  exact (houter.trans_lt hlt).false

/-- **Exterior Green's Second Identity in `ℝ³`**: if `u : ℝ³ → ℂ` is `C²` and harmonic on an open
neighborhood `W` of `(interior Ω)ᶜ` with `‖u y‖ = O(‖y‖⁻¹)` and `‖fderiv ℝ u y‖ = O(‖y‖⁻²)` as
`‖y‖ → ∞`, then for every interior point `x ∈ interior Ω`,
`laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x = 0`. -/
theorem greenSecondIdentity_exterior {Ω W : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : (interior Ω)ᶜ ⊆ W)
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu_cd : ContDiffOn ℝ 2 u W)
    (hu_harm : ∀ y ∈ W, Δ u y = 0)
    (hu_decay : ∃ C R₀ : ℝ, 0 < R₀ ∧
      ∀ y, R₀ ≤ ‖y‖ → ‖u y‖ ≤ C / ‖y‖ ∧ ‖fderiv ℝ u y‖ ≤ C / ‖y‖ ^ 2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ interior Ω) :
    laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x = 0 := by
  have hxfrΩ : x ∉ frontier Ω := fun h ↦ by rw [hΩ.frontier_eq_diff] at h; exact h.2 hx
  refine exterior_green_eq_of_truncated hΩ hW hsub hu_cd hu_decay hxfrΩ fun R hR hsubR _ ↦ ?_
  exact greenSecondIdentity_interior
    (isCompactSmoothDomain_closedBall_sdiff_interior hΩ 0 hR hsubR) hW
    (Subset.trans (fun _ hy ↦ hy.2) hsub) hu_cd hu_harm fun h ↦ h.2 hx

/-- **Exterior Green's Third Identity in `ℝ³`**: if `u : ℝ³ → ℂ` is `C²` and harmonic on an open
neighborhood `W` of `(interior Ω)ᶜ` with `‖u y‖ = O(‖y‖⁻¹)` and `‖fderiv ℝ u y‖ = O(‖y‖⁻²)` as
`‖y‖ → ∞`, then for every exterior point `x ∉ Ω`,
`laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x = u x`. -/
theorem greenThirdIdentity_exterior {Ω W : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : (interior Ω)ᶜ ⊆ W)
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu_cd : ContDiffOn ℝ 2 u W)
    (hu_harm : ∀ y ∈ W, Δ u y = 0)
    (hu_decay : ∃ C R₀ : ℝ, 0 < R₀ ∧
      ∀ y, R₀ ≤ ‖y‖ → ‖u y‖ ≤ C / ‖y‖ ∧ ‖fderiv ℝ u y‖ ≤ C / ‖y‖ ^ 2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ Ω) :
    laplaceDoubleLayer Ω u x - laplaceSingleLayer Ω (boundaryNormalDeriv Ω u) x = u x := by
  refine exterior_green_eq_of_truncated hΩ hW hsub hu_cd hu_decay
    (fun h ↦ hx (hΩ.frontier_subset h)) fun R hR hsubR hRx ↦ ?_
  have hx_int : x ∈ interior (closedBall 0 R \ interior Ω) := by
    rw [interior_closedBall_sdiff_interior hΩ 0 hR]
    exact ⟨by rw [mem_ball, dist_zero_right]; linarith [norm_nonneg x], hx⟩
  exact greenThirdIdentity_interior
    (isCompactSmoothDomain_closedBall_sdiff_interior hΩ 0 hR hsubR) hW
    (Subset.trans (fun _ hy ↦ hy.2) hsub) hu_cd hu_harm hx_int

/-- **Exterior Point-Source Representation Witness**: for any interior source point
`z₀ ∈ interior Ω` of a compact smooth-boundary domain `Ω ⊆ ℝ³` and any exterior evaluation point
`x ∉ Ω`, the Newtonian fundamental solution `u(y) = G₃(y - z₀)` satisfies all exterior regularity,
harmonicity, and `O(‖y‖⁻¹)` / `O(‖y‖⁻²)` decay hypotheses, so its Cauchy boundary data on `∂Ω`
reproduces `G₃(x - z₀)` via `greenThirdIdentity_exterior`. -/
theorem laplaceDoubleLayer_sub_singleLayer_newtonianKernel_exterior
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {z₀ x : EuclideanSpace ℝ (Fin 3)} (hz₀ : z₀ ∈ interior Ω) (hx : x ∉ Ω) :
    laplaceDoubleLayer Ω (fun y ↦ (newtonianKernel 3 (y - z₀) : ℂ)) x -
      laplaceSingleLayer Ω
        (boundaryNormalDeriv Ω (fun y ↦ (newtonianKernel 3 (y - z₀) : ℂ))) x =
      (newtonianKernel 3 (x - z₀) : ℂ) := by
  let uR : E3 → ℝ := fun y ↦ newtonianKernel 3 (y - z₀)
  let u : E3 → ℂ := fun y ↦ (uR y : ℂ)
  have huR_at : ∀ y ∈ ({z₀}ᶜ : Set E3), ContDiffAt ℝ 2 uR y :=
    fun _ hy ↦ contDiffAt_newtonianKernel_sub 3 hy
  have hu_cd : ContDiffOn ℝ 2 u ({z₀}ᶜ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (fun y hy ↦ (huR_at y hy).contDiffWithinAt)
  have hu_harm : ∀ y ∈ ({z₀}ᶜ : Set E3), Δ u y = 0 := fun y hy ↦ by
    have h := (huR_at y hy).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change Δ u y = (Δ uR y : ℂ) at h
    rw [h, laplacian_newtonianKernel_sub 3 hy, Complex.ofReal_zero]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdecay : ∃ C R₀ : ℝ, 0 < R₀ ∧
      ∀ y, R₀ ≤ ‖y‖ → ‖u y‖ ≤ C / ‖y‖ ∧ ‖fderiv ℝ u y‖ ≤ C / ‖y‖ ^ 2 := by
    refine ⟨max ((2 * Real.pi)⁻¹) (Real.pi⁻¹), 2 * ‖z₀‖ + 1, by positivity, fun y hy ↦ ?_⟩
    have hy_pos : 0 < ‖y‖ := by linarith [norm_nonneg z₀]
    have hyz_ge : ‖y‖ / 2 ≤ ‖y - z₀‖ := by have := norm_sub_norm_le y z₀; linarith
    have hyz_pos : 0 < ‖y - z₀‖ := (half_pos hy_pos).trans_le hyz_ge
    have hyz_ne : y ≠ z₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp hyz_pos.ne')
    constructor
    · dsimp only [u, uR]
      rw [Complex.norm_real, newtonianKernel_three,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      calc (4 * Real.pi * ‖y - z₀‖)⁻¹
          ≤ (4 * Real.pi * (‖y‖ / 2))⁻¹ := inv_anti₀ (by positivity) (by gcongr)
        _ = (2 * Real.pi)⁻¹ / ‖y‖ := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hyn : ‖y‖ ≠ 0 := hy_pos.ne'
            field_simp; ring
        _ ≤ max ((2 * Real.pi)⁻¹) (Real.pi⁻¹) / ‖y‖ :=
            div_le_div_of_nonneg_right (le_max_left _ _) hy_pos.le
    · have hfd : fderiv ℝ u y = Complex.ofRealCLM.comp (fderiv ℝ uR y) :=
        (Complex.ofRealCLM.hasFDerivAt.comp y
          ((huR_at y hyz_ne).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      have hnorm_le : ‖fderiv ℝ u y‖ ≤ ‖fderiv ℝ uR y‖ := by
        rw [hfd]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
        nlinarith [norm_nonneg (fderiv ℝ uR y)]
      have hrpow : ‖y - z₀‖ ^ (1 - (3 : ℝ)) = (‖y - z₀‖ ^ 2)⁻¹ := by
        rw [show (1 : ℝ) - 3 = -(2 : ℝ) by ring, Real.rpow_neg hyz_pos.le]; norm_cast
      have huR_norm : ‖fderiv ℝ uR y‖ = (4 * Real.pi * ‖y - z₀‖ ^ 2)⁻¹ := by
        dsimp only [uR]
        rw [norm_fderiv_newtonianKernel_sub 3 (by decide) hyz_ne]
        push_cast
        rw [three_mul_volume_real_unitBall_fin_three, hrpow]
        ring
      refine hnorm_le.trans ?_
      rw [huR_norm]
      calc (4 * Real.pi * ‖y - z₀‖ ^ 2)⁻¹
          ≤ (4 * Real.pi * (‖y‖ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
        _ = Real.pi⁻¹ / ‖y‖ ^ 2 := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hyn : ‖y‖ ≠ 0 := hy_pos.ne'
            field_simp; ring
        _ ≤ max ((2 * Real.pi)⁻¹) (Real.pi⁻¹) / ‖y‖ ^ 2 :=
            div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  exact greenThirdIdentity_exterior hΩ isOpen_compl_singleton
    (fun _ hy h ↦ hy (h ▸ hz₀)) hu_cd hu_harm hdecay hx

end GreenIdentities

end MeasureTheory

end
