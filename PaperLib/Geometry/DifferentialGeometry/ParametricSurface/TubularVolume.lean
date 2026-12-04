module

public import PaperLib.Analysis.PDE.IncompressibleVorticity.TripleProduct
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Normal-Tubular Coordinates, Weyl's Jacobian Formula, and Tubular Slab Volume

This module develops the normal-tubular coordinate infrastructure and Weyl's tubular volume
formula for parametrized $C^2$ regular surfaces $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$
(`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`):

1. **Normal-tubular coordinates and measure-preserving pack/unpack bridge**:
   `ParametricSurface.tubularCoord`, `ParametricSurface.packTubular`,
   `ParametricSurface.tubularMap`, their continuous linear extensions and `MeasurableEquiv`
   bridge `ParametricSurface.packTubularEquiv`, and the volume-preservation theorem
   `ParametricSurface.packTubular_measurePreserving`.
2. **Weingarten derivative and Weyl's Jacobian determinant formula**:
   Fréchet differentiability of `normalCross σ` and `unitNormal σ` at regular $C^2$ points,
   normal orthogonality and the Weingarten inner-product identity, coordinate expansion of
   `fderiv ℝ (unitNormal σ) p` in the tangent basis with matrix `weingartenMatrix σ p`, and
   Weyl's Jacobian formula `ParametricSurface.det_fderiv_tubularMap`:
   $$\det D\Phi_\sigma(p, s) = \|\partial_0\sigma \times \partial_1\sigma\|
     (1 - 2 H(p) s + K(p) s^2).$$
3. **Normal-graph slabs, exact Weyl Lebesgue volume, and thin-slab $O(\varepsilon^2)$ bound**:
   `ParametricSurface.normalSlab`, `ParametricSurface.volume_normalSlab`,
   `ParametricSurface.volumeReal_normalSlab`, and the uniform asymptotic estimate
   `ParametricSurface.abs_volumeReal_normalSlab_sub_integral_le`.
4. **Concrete non-vacuity and curvature-correction witnesses**:
   a flat coordinate rectangle slab with unit Jacobian and Euclidean box volume $a b c$, and an
   inward-oriented vertical circular cylinder shell sector with Jacobian $R - s$ and exact volume
   $L \pi (R c - c^2 / 2)$ exhibiting the nonzero $-2 H s$ mean-curvature term.

## Main declarations

- `ParametricSurface.tubularCoord`, `ParametricSurface.packTubular`,
  `ParametricSurface.tubularMap`, `ParametricSurface.tubularCoordCLM`,
  `ParametricSurface.packTubularCLM`, `ParametricSurface.packTubularEquiv`,
  `ParametricSurface.packTubular_measurePreserving`.
- `ParametricSurface.hasFDerivAt_paramTangent_of_contDiffAt`,
  `ParametricSurface.hasFDerivAt_normalCross`, `ParametricSurface.hasFDerivAt_unitNormal`,
  `ParametricSurface.inner_fderiv_unitNormal_eq_zero`,
  `ParametricSurface.inner_paramTangent_fderiv_unitNormal`,
  `ParametricSurface.fderiv_unitNormal_single`,
  `ParametricSurface.hasFDerivAt_tubularMap_packTubular`,
  `ParametricSurface.det_fderiv_tubularMap`, `ParametricSurface.abs_det_fderiv_tubularMap`.
- `ParametricSurface.normalSlab`, `ParametricSurface.normalSlab_eq_image_tubularMap`,
  `ParametricSurface.continuousAt_weingarten_invariants`,
  `ParametricSurface.volume_normalSlab`, `ParametricSurface.volumeReal_normalSlab`,
  `ParametricSurface.volumeReal_normalSlab_of_integrableOn`,
  `ParametricSurface.abs_volumeReal_normalSlab_sub_integral_le`.
- `ParametricSurface.det_fderiv_tubularMap_plane`,
  `ParametricSurface.volumeReal_normalSlab_plane_rect`,
  `ParametricSurface.det_fderiv_tubularMap_verticalCylinder`,
  `ParametricSurface.volumeReal_normalSlab_verticalCylinder_sector`,
  `ParametricSurface.volumeReal_normalSlab_verticalCylinder_sector_lt`.

## Source correspondence

Corresponds to `TubularVolume.tex` (`\label{sec:parametric-tubular-volume}`):
- `\label{def:tubular-coord-map}`: `tubularCoord`, `packTubular`, `tubularMap`, `tubularCoordCLM`,
  `packTubularCLM`, `packTubularEquiv`, `packTubular_measurePreserving`.
- `\label{prop:weingarten-fderiv-unit-normal}`: `hasFDerivAt_normalCross`,
  `hasFDerivAt_unitNormal`, `inner_fderiv_unitNormal_eq_zero`,
  `inner_paramTangent_fderiv_unitNormal`, `fderiv_unitNormal_single`.
- `\label{thm:weyl-jacobian-tubular-map}`: `hasFDerivAt_tubularMap_packTubular`,
  `det_fderiv_tubularMap`, `abs_det_fderiv_tubularMap`, `abs_det_fderiv_tubularMap_of_nonneg`.
- `\label{thm:weyl-volume-normal-slab}`: `continuousAt_weingarten_invariants`, `normalSlab`,
  `normalSlab_eq_image_tubularMap`, `volume_normalSlab`, `volumeReal_normalSlab`,
  `volumeReal_normalSlab_of_integrableOn`.
- `\label{prop:thin-slab-asymptotic-bound}`: `abs_volumeReal_normalSlab_sub_integral_le`.
- `\label{rem:tubular-volume-witnesses}`: `det_fderiv_tubularMap_plane`,
  `volumeReal_normalSlab_plane_rect`, `det_fderiv_tubularMap_verticalCylinder`,
  `volumeReal_normalSlab_verticalCylinder_sector`,
  `volumeReal_normalSlab_verticalCylinder_sector_lt`.
-/

@[expose] public section

open Function IncompressibleNavierStokes Matrix MeasureTheory Measure PaperLib.PDE Set WithLp
open scoped ContDiff ENNReal Matrix RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Normal-tubular coordinates and measure-preserving pack/unpack bridge -/

section TubularCoordinates

/-- Projection of `x : ℝ³` onto its first two parameter coordinates `(x₀, x₁) : ℝ²`. -/
def tubularCoord (x : ℝ³) : ℝ² := toLp 2 ![x 0, x 1]

/-- Defining formula for `ParametricSurface.tubularCoord`. -/
theorem tubularCoord_def (x : ℝ³) : tubularCoord x = toLp 2 ![x 0, x 1] := rfl

@[simp, grind =]
theorem tubularCoord_apply_zero (x : ℝ³) : tubularCoord x 0 = x 0 := rfl

@[simp, grind =]
theorem tubularCoord_apply_one (x : ℝ³) : tubularCoord x 1 = x 1 := rfl

/-- Packing `(p, s) : ℝ² × ℝ` into `ℝ³` as `(p₀, p₁, s)`. -/
def packTubular (p : ℝ²) (s : ℝ) : ℝ³ := toLp 2 ![p 0, p 1, s]

/-- Defining formula for `ParametricSurface.packTubular`. -/
theorem packTubular_def (p : ℝ²) (s : ℝ) : packTubular p s = toLp 2 ![p 0, p 1, s] := rfl

@[simp, grind =]
theorem packTubular_apply_zero (p : ℝ²) (s : ℝ) : packTubular p s 0 = p 0 := rfl

@[simp, grind =]
theorem packTubular_apply_one (p : ℝ²) (s : ℝ) : packTubular p s 1 = p 1 := rfl

@[simp, grind =]
theorem packTubular_apply_two (p : ℝ²) (s : ℝ) : packTubular p s 2 = s := rfl

@[simp, grind =]
theorem tubularCoord_packTubular (p : ℝ²) (s : ℝ) : tubularCoord (packTubular p s) = p := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem packTubular_tubularCoord (x : ℝ³) : packTubular (tubularCoord x) (x 2) = x := by
  ext k; fin_cases k <;> rfl

/-- Normal-tubular map `x ↦ σ(x₀, x₁) + x₂ N(x₀, x₁)` associated to `σ : ℝ² → ℝ³`. -/
def tubularMap (σ : ℝ² → ℝ³) (x : ℝ³) : ℝ³ :=
  σ (tubularCoord x) + x 2 • unitNormal σ (tubularCoord x)

/-- Defining formula for `ParametricSurface.tubularMap`. -/
theorem tubularMap_def (σ : ℝ² → ℝ³) (x : ℝ³) :
    tubularMap σ x = σ (tubularCoord x) + x 2 • unitNormal σ (tubularCoord x) := rfl

@[simp, grind =]
theorem tubularMap_packTubular (σ : ℝ² → ℝ³) (p : ℝ²) (s : ℝ) :
    tubularMap σ (packTubular p s) = σ p + s • unitNormal σ p := by
  simp [tubularMap_def]

/-- `tubularCoord` realized as a continuous linear map `ℝ³ →L[ℝ] ℝ²`. -/
def tubularCoordCLM : ℝ³ →L[ℝ] ℝ² :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 2) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 2) 1)

/-- Defining formula for `ParametricSurface.tubularCoordCLM`. -/
theorem tubularCoordCLM_def :
    tubularCoordCLM =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 2) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 2) 1) := rfl

@[simp, grind =]
theorem tubularCoordCLM_apply (x : ℝ³) : tubularCoordCLM x = tubularCoord x := by
  ext i; fin_cases i <;> simp [tubularCoordCLM]

/-- Functional equality of `tubularCoord` and `tubularCoordCLM`. -/
theorem tubularCoord_eq_clm : tubularCoord = (tubularCoordCLM : ℝ³ → ℝ²) := by
  funext x; exact (tubularCoordCLM_apply x).symm

/-- `tubularCoord` is continuous. -/
theorem tubularCoord_continuous : Continuous tubularCoord :=
  tubularCoord_eq_clm ▸ tubularCoordCLM.continuous

/-- `tubularCoord` is measurable. -/
theorem tubularCoord_measurable : Measurable tubularCoord :=
  tubularCoord_continuous.measurable

/-- `tubularCoord` is smooth of every order `n`. -/
theorem tubularCoord_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n tubularCoord :=
  tubularCoord_eq_clm ▸ tubularCoordCLM.contDiff

/-- Fréchet derivative of `tubularCoord` at any `x : ℝ³`. -/
theorem hasFDerivAt_tubularCoord (x : ℝ³) : HasFDerivAt tubularCoord tubularCoordCLM x :=
  tubularCoord_eq_clm ▸ tubularCoordCLM.hasFDerivAt

/-- Uncurried packing `(p, s) ↦ packTubular p s` realized as a continuous linear map
`(ℝ² × ℝ) →L[ℝ] ℝ³`. -/
def packTubularCLM : (ℝ² × ℝ) →L[ℝ] ℝ³ :=
  ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ ℝ² ℝ)).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ ℝ² ℝ)).smulRight (EuclideanSpace.single (1 : Fin 3) 1) +
    (ContinuousLinearMap.snd ℝ ℝ² ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) 1)

/-- Defining formula for `ParametricSurface.packTubularCLM`. -/
theorem packTubularCLM_def :
    packTubularCLM =
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ ℝ² ℝ)).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).comp
          (ContinuousLinearMap.fst ℝ ℝ² ℝ)).smulRight (EuclideanSpace.single (1 : Fin 3) 1) +
        (ContinuousLinearMap.snd ℝ ℝ² ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) 1) := rfl

@[simp, grind =]
theorem packTubularCLM_apply (ps : ℝ² × ℝ) : packTubularCLM ps = packTubular ps.1 ps.2 := by
  ext k; fin_cases k <;> simp [packTubularCLM]

private lemma packTubular_eq_clm :
    (fun ps : ℝ² × ℝ ↦ packTubular ps.1 ps.2) = (packTubularCLM : (ℝ² × ℝ) → ℝ³) := by
  funext ps; exact (packTubularCLM_apply ps).symm

/-- `fun ps ↦ packTubular ps.1 ps.2` is continuous. -/
theorem packTubular_continuous : Continuous (fun ps : ℝ² × ℝ ↦ packTubular ps.1 ps.2) :=
  packTubular_eq_clm ▸ packTubularCLM.continuous

/-- `fun ps ↦ packTubular ps.1 ps.2` is measurable. -/
theorem packTubular_measurable : Measurable (fun ps : ℝ² × ℝ ↦ packTubular ps.1 ps.2) :=
  packTubular_continuous.measurable

/-- `fun ps ↦ packTubular ps.1 ps.2` is smooth of every order `n`. -/
theorem packTubular_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun ps : ℝ² × ℝ ↦ packTubular ps.1 ps.2) :=
  packTubular_eq_clm ▸ packTubularCLM.contDiff

/-- Fréchet derivative of `fun ps ↦ packTubular ps.1 ps.2` at any `ps : ℝ² × ℝ`. -/
theorem hasFDerivAt_packTubular (ps : ℝ² × ℝ) :
    HasFDerivAt (fun q : ℝ² × ℝ ↦ packTubular q.1 q.2) packTubularCLM ps :=
  packTubular_eq_clm ▸ packTubularCLM.hasFDerivAt

/-- Measurable equivalence `(ℝ² × ℝ) ≃ᵐ ℝ³` given by `(p, s) ↦ packTubular p s` with inverse
`x ↦ (tubularCoord x, x 2)`. -/
def packTubularEquiv : (ℝ² × ℝ) ≃ᵐ ℝ³ where
  toFun ps := packTubular ps.1 ps.2
  invFun x := (tubularCoord x, x 2)
  left_inv ps := by ext <;> simp
  right_inv x := packTubular_tubularCoord x
  measurable_toFun := packTubular_measurable
  measurable_invFun :=
    tubularCoord_measurable.prodMk (PiLp.continuous_apply 2 _ 2).measurable

@[simp, grind =]
theorem packTubularEquiv_apply (ps : ℝ² × ℝ) :
    packTubularEquiv ps = packTubular ps.1 ps.2 := rfl

@[simp, grind =]
theorem packTubularEquiv_symm_apply (x : ℝ³) :
    packTubularEquiv.symm x = (tubularCoord x, x 2) := rfl

/-- Packing `(p, s) ↦ packTubular p s` preserves Lebesgue measure between `ℝ² × ℝ` and `ℝ³`. -/
theorem packTubular_measurePreserving :
    MeasurePreserving (fun ps : ℝ² × ℝ ↦ packTubular ps.1 ps.2) volume volume := by
  have h1 : MeasurePreserving (Prod.swap : ℝ² × ℝ → ℝ × ℝ²) volume volume := by
    simpa [Measure.volume_eq_prod] using Measure.measurePreserving_swap
  have h2 : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (@WithLp.ofLp 2 (Fin 2 → ℝ))) volume volume := by
    simpa [Measure.volume_eq_prod] using
      (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  have h4 := PiLp.volume_preserving_toLp (Fin 3)
  have hcomp := ((h4.comp h3).comp h2).comp h1
  have heq :
      ((((@WithLp.toLp 2 (Fin 3 → ℝ)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm) ∘
          Prod.map (id : ℝ → ℝ) (@WithLp.ofLp 2 (Fin 2 → ℝ))) ∘
          (Prod.swap : ℝ² × ℝ → ℝ × ℝ²)) =
        fun ps : ℝ² × ℝ ↦ packTubular ps.1 ps.2 := by
    funext ⟨p, s⟩; ext k
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, packTubular_def]
    fin_cases k
    · exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 s (ofLp p) 0
    · exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 s (ofLp p) 1
    · exact Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) 2 s (ofLp p)
  rwa [heq] at hcomp

/-- `packTubularEquiv` is a measure-preserving measurable equivalence `(ℝ² × ℝ) ≃ᵐ ℝ³`. -/
theorem packTubularEquiv_measurePreserving :
    MeasurePreserving packTubularEquiv volume volume :=
  packTubular_measurePreserving

end TubularCoordinates

/-! ### Weingarten derivative and Weyl's Jacobian determinant formula -/

section WeylJacobian

/-- At a `C²` point `p`, each coordinate tangent map `q ↦ paramTangent σ q i` has Fréchet
derivative `(fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single i 1)` at `p`. -/
theorem hasFDerivAt_paramTangent_of_contDiffAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i : Fin 2) :
    HasFDerivAt (fun q ↦ paramTangent σ q i)
      ((fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single i 1)) p := by
  simpa only [paramTangent_def] using
    hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)

/-- At a `C²` point `p`, `normalCross σ` is Fréchet differentiable at `p` via the cross-product
Leibniz rule. -/
theorem hasFDerivAt_normalCross {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    HasFDerivAt (normalCross σ)
      (crossProduct3DBilinear.precompR ℝ² (paramTangent σ p 0)
          (fderiv ℝ (fun q ↦ paramTangent σ q 1) p) +
        crossProduct3DBilinear.precompL ℝ²
          (fderiv ℝ (fun q ↦ paramTangent σ q 0) p) (paramTangent σ p 1)) p := by
  have h0 := hasFDerivAt_paramTangent_of_contDiffAt hσ 0
  have h1 := hasFDerivAt_paramTangent_of_contDiffAt hσ 1
  rw [← h0.fderiv] at h0; rw [← h1.fderiv] at h1
  exact hasFDerivAt_crossProduct3D h0 h1

/-- At a `C²` point `p`, `normalCross σ` is differentiable at `p`. -/
theorem differentiableAt_normalCross {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) :
    DifferentiableAt ℝ (normalCross σ) p :=
  (hasFDerivAt_normalCross hσ).differentiableAt

/-- At a `C²` regular point (`normalCross σ p ≠ 0`), `unitNormal σ` is Fréchet differentiable
at `p`, with derivative given by the normalized orthogonal projection of `D(normalCross σ)(p)`. -/
theorem hasFDerivAt_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    HasFDerivAt (unitNormal σ)
      (‖normalCross σ p‖⁻¹ •
        (fderiv ℝ (normalCross σ) p -
          ((innerSL ℝ (unitNormal σ p)).comp (fderiv ℝ (normalCross σ) p)).smulRight
            (unitNormal σ p))) p := by
  have hdiff_nc := (differentiableAt_normalCross hσ).hasFDerivAt
  have hnorm_ne : ‖normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hsqrt : HasFDerivAt (fun q ↦ ‖normalCross σ q‖)
      ((innerSL ℝ (unitNormal σ p)).comp (fderiv ℝ (normalCross σ) p)) p := by
    have hs := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_ne)).comp_hasFDerivAt p hdiff_nc.norm_sq
    have hfun : ((fun x : ℝ ↦ √x) ∘ fun q ↦ ‖normalCross σ q‖ ^ 2) =
        fun q ↦ ‖normalCross σ q‖ := by
      funext q; exact Real.sqrt_sq (norm_nonneg _)
    have hderiv :
        (1 / (2 * √(‖normalCross σ p‖ ^ 2))) •
            (2 • (innerSL ℝ (normalCross σ p)).comp (fderiv ℝ (normalCross σ) p)) =
          (innerSL ℝ (unitNormal σ p)).comp (fderiv ℝ (normalCross σ) p) := by
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
        Real.sqrt_sq (norm_nonneg _), unitNormal_def, real_inner_smul_left]
      field_simp [hnorm_ne]; simp [nsmul_eq_mul]
    rwa [hfun, hderiv] at hs
  have hprod := ((hasDerivAt_inv hnorm_ne).comp_hasFDerivAt p hsqrt).smul hdiff_nc
  have hfn : (((fun y : ℝ ↦ y⁻¹) ∘ fun q ↦ ‖normalCross σ q‖) • normalCross σ) =
      unitNormal σ := by
    funext q; exact (unitNormal_def σ q).symm
  rw [hfn] at hprod
  refine hprod.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, _root_.sub_apply, innerSL_apply_apply, smul_eq_mul,
    Function.comp_apply]
  rw [smul_sub, smul_smul, unitNormal_def, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2; field_simp [hnorm_ne]

/-- At a `C²` regular point (`normalCross σ p ≠ 0`), `unitNormal σ` is differentiable at `p`. -/
theorem differentiableAt_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    DifferentiableAt ℝ (unitNormal σ) p :=
  (hasFDerivAt_unitNormal hσ hnc).differentiableAt

/-- At a `C²` regular point (`normalCross σ p ≠ 0`), `fderiv ℝ (unitNormal σ) p v` is
orthogonal to `unitNormal σ p` for every direction `v : ℝ²`. -/
theorem inner_fderiv_unitNormal_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (v : ℝ²) :
    inner ℝ (fderiv ℝ (unitNormal σ) p v) (unitNormal σ p) = 0 := by
  rw [(hasFDerivAt_unitNormal hσ hnc).fderiv]
  simp only [smul_apply, _root_.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left, inner_sub_left,
    inner_self_unitNormal_of_ne_zero hnc, mul_one, real_inner_comm (fderiv ℝ (normalCross σ) p v),
    sub_self, mul_zero]

/-- **Weingarten inner-product identity.** At a `C²` regular point (`normalCross σ p ≠ 0`),
`⟨∂ᵢσ(p), DN(p)(eⱼ)⟩ = -IIᵢⱼ(p)` for all `i, j : Fin 2`. -/
theorem inner_paramTangent_fderiv_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    inner ℝ (paramTangent σ p i) (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single j 1)) =
      -secondFundFormMat σ p i j := by
  have hT := hasFDerivAt_paramTangent_of_contDiffAt hσ i
  have hN := (differentiableAt_unitNormal hσ hnc).hasFDerivAt
  have hinner := hT.inner ℝ hN
  have hzero : (fun q ↦ inner ℝ (paramTangent σ q i) (unitNormal σ q)) = fun _ ↦ (0 : ℝ) := by
    funext q; exact inner_paramTangent_unitNormal σ q i
  rw [hzero] at hinner
  have hd0 := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
    (hinner.unique (hasFDerivAt_const (0 : ℝ) p))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at hd0
  have hflip :
      ((fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) =
        paramSecondDeriv σ p i j := by
    change fderiv ℝ (fderiv ℝ σ) p (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) = _
    rw [← paramSecondDeriv_eq_fderiv_fderiv hσ j i, paramSecondDeriv_comm hσ j i]
  rw [hflip, show inner ℝ (paramSecondDeriv σ p i j) (unitNormal σ p) =
    secondFundFormMat σ p i j from rfl] at hd0
  linarith

/-- **Weingarten coordinate expansion.** At a `C²` regular point (`normalCross σ p ≠ 0`),
`DN(p)(eⱼ) = ∑ k, W_{k j}(p) • ∂_k σ(p)`. -/
theorem fderiv_unitNormal_single {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (j : Fin 2) :
    fderiv ℝ (unitNormal σ) p (EuclideanSpace.single j 1) =
      ∑ k : Fin 2, weingartenMatrix σ p k j • paramTangent σ p k := by
  set lhs : ℝ³ := fderiv ℝ (unitNormal σ) p (EuclideanSpace.single j 1)
  set rhs : ℝ³ := ∑ k : Fin 2, weingartenMatrix σ p k j • paramTangent σ p k
  set d : ℝ³ := lhs - rhs
  have hli : LinearIndependent ℝ ![paramTangent σ p 0, paramTangent σ p 1, unitNormal σ p] := by
    rw [← inner_crossProduct3D_ne_zero_iff_linearIndependent]
    change inner ℝ (normalCross σ p) (unitNormal σ p) ≠ 0
    have hn : ‖normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
    rw [unitNormal_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hn]; exact hn
  have hspan :
      Submodule.span ℝ
        (Set.range ![paramTangent σ p 0, paramTangent σ p 1, unitNormal σ p]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hd_tang : ∀ i : Fin 2, inner ℝ (paramTangent σ p i) d = 0 := fun i ↦ by
    have hmul : (firstFundForm σ p * weingartenMatrix σ p) i j = -secondFundFormMat σ p i j := by
      rw [weingartenMatrix_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((isUnit_firstFundForm_det_iff σ p).mpr hnc),
        one_mul, Matrix.neg_apply]
    have hrhs : inner ℝ (paramTangent σ p i) rhs = -secondFundFormMat σ p i j := by
      calc
        inner ℝ (paramTangent σ p i) rhs
          = ∑ k : Fin 2, firstFundForm σ p i k * weingartenMatrix σ p k j := by
              simp only [rhs, inner_sum, real_inner_smul_right, firstFundForm_apply, mul_comm]
        _ = (firstFundForm σ p * weingartenMatrix σ p) i j := by rw [Matrix.mul_apply]
        _ = -secondFundFormMat σ p i j := hmul
    rw [inner_sub_right, inner_paramTangent_fderiv_unitNormal hσ hnc i j, hrhs, sub_self]
  have hd_N : inner ℝ (unitNormal σ p) d = 0 := by
    have hrhs : inner ℝ (unitNormal σ p) rhs = 0 := by
      simp [rhs, inner_add_right, real_inner_smul_right]
    rw [inner_sub_right, hrhs, sub_zero, real_inner_comm]
    exact inner_fderiv_unitNormal_eq_zero hσ hnc _
  have hd_all : ∀ w : ℝ³, inner ℝ w d = 0 := fun w ↦ by
    have hw : w ∈ Submodule.span ℝ
        (Set.range ![paramTangent σ p 0, paramTangent σ p 1, unitNormal σ p]) := by
      rw [hspan]; trivial
    induction hw using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨k, rfl⟩
        fin_cases k <;> [exact hd_tang 0; exact hd_tang 1; exact hd_N]
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [real_inner_smul_left, hx]
  exact sub_eq_zero.mp (ext_inner_left ℝ fun w ↦ by rw [hd_all w, inner_zero_right])

/-- Fréchet derivative of `tubularMap σ` at `packTubular p s` whenever `σ` is `C²` and regular
at `p`. -/
theorem hasFDerivAt_tubularMap_packTubular {σ : ℝ² → ℝ³} {p : ℝ²} (s : ℝ)
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    HasFDerivAt (tubularMap σ)
      ((fderiv ℝ σ p).comp tubularCoordCLM +
        (s • ((fderiv ℝ (unitNormal σ) p).comp tubularCoordCLM) +
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).smulRight (unitNormal σ p)))
      (packTubular p s) := by
  have hσ_diff : DifferentiableAt ℝ σ (tubularCoord (packTubular p s)) := by
    rw [tubularCoord_packTubular]; exact hσ.differentiableAt (by norm_num)
  have hN_diff : DifferentiableAt ℝ (unitNormal σ) (tubularCoord (packTubular p s)) := by
    rw [tubularCoord_packTubular]; exact differentiableAt_unitNormal hσ hnc
  have h1 : HasFDerivAt (fun x : ℝ³ ↦ σ (tubularCoord x))
      ((fderiv ℝ σ p).comp tubularCoordCLM) (packTubular p s) := by
    have hc := hσ_diff.hasFDerivAt.comp (packTubular p s) (hasFDerivAt_tubularCoord _)
    rwa [tubularCoord_packTubular] at hc
  have hN_comp : HasFDerivAt (fun x : ℝ³ ↦ unitNormal σ (tubularCoord x))
      ((fderiv ℝ (unitNormal σ) p).comp tubularCoordCLM) (packTubular p s) := by
    have hc := hN_diff.hasFDerivAt.comp (packTubular p s) (hasFDerivAt_tubularCoord _)
    rwa [tubularCoord_packTubular] at hc
  have hx2 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt (x := packTubular p s)
  have hsum := h1.add (hx2.smul hN_comp)
  have hfun : ((fun x : ℝ³ ↦ σ (tubularCoord x)) +
      ⇑(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2) •
        (fun x : ℝ³ ↦ unitNormal σ (tubularCoord x))) = tubularMap σ := by
    funext x; rfl
  rwa [hfun, PiLp.proj_apply, packTubular_apply_two, tubularCoord_packTubular] at hsum

/-- Differentiability of `tubularMap σ` at `packTubular p s` when `σ` is `C²` and regular
at `p`. -/
theorem differentiableAt_tubularMap_packTubular {σ : ℝ² → ℝ³} {p : ℝ²} (s : ℝ)
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    DifferentiableAt ℝ (tubularMap σ) (packTubular p s) :=
  (hasFDerivAt_tubularMap_packTubular s hσ hnc).differentiableAt

private lemma det_linearMap_vec3_eq_inner_cross (T : ℝ³ →ₗ[ℝ] ℝ³) :
    LinearMap.det T =
      inner ℝ (PaperLib.PDE.crossProduct3D
        (T (EuclideanSpace.single 0 1)) (T (EuclideanSpace.single 1 1)))
        (T (EuclideanSpace.single 2 1)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat :
      (LinearMap.toMatrix b b T)ᵀ =
        Matrix.of ![ofLp (T (EuclideanSpace.single 0 1)),
          ofLp (T (EuclideanSpace.single 1 1)),
          ofLp (T (EuclideanSpace.single 2 1))] := by
    ext i j
    fin_cases i <;>
      simp [Matrix.transpose_apply, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix b T, ← Matrix.det_transpose, hmat,
    ← inner_crossProduct3D_eq_det]

private lemma det_one_add_smul_fin_two (W : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) + s • W).det = 1 + W.trace * s + W.det * s ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

private lemma fderiv_tubularMap_basis_tan {σ : ℝ² → ℝ³} {p : ℝ²} (s : ℝ)
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (j : Fin 2) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • weingartenMatrix σ p
    fderiv ℝ (tubularMap σ) (packTubular p s) (EuclideanSpace.single (Fin.castSucc j) 1) =
      M 0 j • paramTangent σ p 0 + M 1 j • paramTangent σ p 1 := by
  intro M
  have he : tubularCoordCLM (EuclideanSpace.single (Fin.castSucc j) 1) =
      EuclideanSpace.single j 1 := by
    ext k; fin_cases j <;> fin_cases k <;> simp [tubularCoordCLM]
  have hp2 : (EuclideanSpace.single (Fin.castSucc j) (1 : ℝ)) 2 = 0 := by
    fin_cases j <;> simp
  rw [(hasFDerivAt_tubularMap_packTubular s hσ hnc).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, hp2, zero_smul, add_zero, he,
    ← paramTangent_def, fderiv_unitNormal_single hσ hnc j, Fin.sum_univ_two, smul_add, smul_smul]
  fin_cases j <;> simp [M, Matrix.add_apply, Matrix.smul_apply] <;> module

/-- **Weyl's Jacobian determinant formula.** At any `C²` regular point `p` (`normalCross σ p ≠ 0`)
and any normal offset `s : ℝ`,
`det (Df_σ(p, s)) = surfaceAreaElement σ p * (1 - 2 H(p) s + K(p) s²)`. -/
theorem det_fderiv_tubularMap {σ : ℝ² → ℝ³} {p : ℝ²} (s : ℝ)
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    LinearMap.det (fderiv ℝ (tubularMap σ) (packTubular p s) : ℝ³ →ₗ[ℝ] ℝ³) =
      surfaceAreaElement σ p *
        (1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2) := by
  let D := (fderiv ℝ (tubularMap σ) (packTubular p s) : ℝ³ →ₗ[ℝ] ℝ³)
  let M : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • weingartenMatrix σ p
  have hD0 : D (EuclideanSpace.single 0 1) =
      M 0 0 • paramTangent σ p 0 + M 1 0 • paramTangent σ p 1 :=
    fderiv_tubularMap_basis_tan s hσ hnc 0
  have hD1 : D (EuclideanSpace.single 1 1) =
      M 0 1 • paramTangent σ p 0 + M 1 1 • paramTangent σ p 1 :=
    fderiv_tubularMap_basis_tan s hσ hnc 1
  have hD2 : D (EuclideanSpace.single 2 1) = unitNormal σ p := by
    change fderiv ℝ (tubularMap σ) (packTubular p s) (EuclideanSpace.single 2 1) = _
    have he2 : tubularCoordCLM (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
      ext k; fin_cases k <;> simp [tubularCoordCLM]
    rw [(hasFDerivAt_tubularMap_packTubular s hσ hnc).fderiv]
    simp [he2]
  have hcross : PaperLib.PDE.crossProduct3D (D (EuclideanSpace.single 0 1))
      (D (EuclideanSpace.single 1 1)) = M.det • normalCross σ p := by
    rw [hD0, hD1, Matrix.det_fin_two]
    ext k; fin_cases k <;>
      simp [PaperLib.PDE.crossProduct3D_def, normalCross_def, cross_apply] <;> ring
  have hinner : inner ℝ (normalCross σ p) (unitNormal σ p) = surfaceAreaElement σ p := by
    have hn : ‖normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
    rw [unitNormal_def, real_inner_smul_right, real_inner_self_eq_norm_sq, surfaceAreaElement_def]
    field_simp [hn]
  rw [det_linearMap_vec3_eq_inner_cross D, hcross, hD2, real_inner_smul_left, hinner]
  have hMdet : M.det = 1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2 := by
    dsimp only [M]; rw [det_one_add_smul_fin_two, meanCurvature_def, gaussCurvature_def]; ring
  rw [hMdet, mul_comm]

/-- Absolute value of the Jacobian determinant of `tubularMap σ` at `packTubular p s`. -/
theorem abs_det_fderiv_tubularMap {σ : ℝ² → ℝ³} {p : ℝ²} (s : ℝ)
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    |LinearMap.det (fderiv ℝ (tubularMap σ) (packTubular p s) : ℝ³ →ₗ[ℝ] ℝ³)| =
      surfaceAreaElement σ p *
        |1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2| := by
  rw [det_fderiv_tubularMap s hσ hnc, abs_mul, abs_of_nonneg (surfaceAreaElement_nonneg σ p)]

/-- When `0 ≤ 1 - 2 * H(p) * s + K(p) * s^2`, the absolute Jacobian determinant of
`tubularMap σ` equals `surfaceAreaElement σ p * (1 - 2 * H(p) * s + K(p) * s^2)`. -/
theorem abs_det_fderiv_tubularMap_of_nonneg {σ : ℝ² → ℝ³} {p : ℝ²} (s : ℝ)
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hnonneg : 0 ≤ 1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2) :
    |LinearMap.det (fderiv ℝ (tubularMap σ) (packTubular p s) : ℝ³ →ₗ[ℝ] ℝ³)| =
      surfaceAreaElement σ p *
        (1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2) := by
  rw [abs_det_fderiv_tubularMap s hσ hnc, abs_of_nonneg hnonneg]

end WeylJacobian

/-! ### Normal-graph slabs and exact Weyl tubular Lebesgue volume -/

section TubularSlabVolume

/-- Normal-graph slab `{σ p + s • N(p) | p ∈ R, h₁ p ≤ s ≤ h₂ p}` over `R ⊆ ℝ²`. -/
def normalSlab (σ : ℝ² → ℝ³) (R : Set ℝ²) (h₁ h₂ : ℝ² → ℝ) : Set ℝ³ :=
  {x : ℝ³ | ∃ p ∈ R, ∃ s ∈ Set.Icc (h₁ p) (h₂ p), x = σ p + s • unitNormal σ p}

/-- Defining formula for `ParametricSurface.normalSlab`. -/
theorem normalSlab_def (σ : ℝ² → ℝ³) (R : Set ℝ²) (h₁ h₂ : ℝ² → ℝ) :
    normalSlab σ R h₁ h₂ =
      {x : ℝ³ | ∃ p ∈ R, ∃ s ∈ Set.Icc (h₁ p) (h₂ p), x = σ p + s • unitNormal σ p} := rfl

@[simp, grind =]
theorem mem_normalSlab_iff (σ : ℝ² → ℝ³) (R : Set ℝ²) (h₁ h₂ : ℝ² → ℝ) (x : ℝ³) :
    x ∈ normalSlab σ R h₁ h₂ ↔
      ∃ p ∈ R, ∃ s ∈ Set.Icc (h₁ p) (h₂ p), x = σ p + s • unitNormal σ p := Iff.rfl

/-- Realization of `normalSlab σ R h₁ h₂` as the image under `tubularMap σ` of the fibered
parameter-normal domain
`{x : ℝ³ | tubularCoord x ∈ R ∧ x 2 ∈ [h₁(tubularCoord x), h₂(tubularCoord x)]}`. -/
theorem normalSlab_eq_image_tubularMap (σ : ℝ² → ℝ³) (R : Set ℝ²) (h₁ h₂ : ℝ² → ℝ) :
    normalSlab σ R h₁ h₂ =
      tubularMap σ ''
        {x : ℝ³ | tubularCoord x ∈ R ∧
          x 2 ∈ Set.Icc (h₁ (tubularCoord x)) (h₂ (tubularCoord x))} := by
  ext y; constructor
  · rintro ⟨p, hp, s, hs, rfl⟩
    exact ⟨packTubular p s, ⟨by simpa using hp, by simpa using hs⟩, by simp⟩
  · rintro ⟨x, ⟨hxR, hxs⟩, rfl⟩
    exact ⟨tubularCoord x, hxR, x 2, hxs, (tubularMap_def σ x).symm⟩

private lemma continuousAt_paramSecondDeriv_of_contDiffAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i j : Fin 2) :
    ContinuousAt (fun q ↦ paramSecondDeriv σ q i j) p := by
  have hev : (fun q ↦ paramSecondDeriv σ q i j) =ᶠ[𝓝 p] fun q ↦
      fderiv ℝ (fderiv ℝ σ) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    filter_upwards [hσ.eventually (by simp)] with q hq
    exact paramSecondDeriv_eq_fderiv_fderiv hq i j
  have h0 : ContinuousAt (fun q ↦ fderiv ℝ (fderiv ℝ σ) q) p :=
    ((hσ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((h0.clm_apply continuousAt_const).clm_apply continuousAt_const).congr hev.symm

/-- At any `C²` regular point `p`, the surface area element, mean curvature, and Gaussian curvature
are continuous at `p`. -/
theorem continuousAt_weingarten_invariants {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    ContinuousAt (surfaceAreaElement σ) p ∧
      ContinuousAt (meanCurvature σ) p ∧ ContinuousAt (gaussCurvature σ) p := by
  have hnc_cont := (differentiableAt_normalCross hσ).continuousAt
  have hN_cont := (differentiableAt_unitNormal hσ hnc).continuousAt
  have hT_cont : ∀ i : Fin 2, ContinuousAt (fun q ↦ paramTangent σ q i) p := fun i ↦
    (hasFDerivAt_paramTangent_of_contDiffAt hσ i).continuousAt
  have harea : ContinuousAt (surfaceAreaElement σ) p :=
    (show surfaceAreaElement σ = fun q ↦ ‖normalCross σ q‖ from rfl) ▸ hnc_cont.norm
  have hI : ∀ i j : Fin 2, ContinuousAt (fun q ↦ firstFundForm σ q i j) p := fun i j ↦
    (show (fun q ↦ firstFundForm σ q i j) =
      fun q ↦ inner ℝ (paramTangent σ q i) (paramTangent σ q j) from rfl) ▸
      (hT_cont i).inner (hT_cont j)
  have hII : ∀ i j : Fin 2, ContinuousAt (fun q ↦ secondFundFormMat σ q i j) p := fun i j ↦
    (show (fun q ↦ secondFundFormMat σ q i j) =
      fun q ↦ inner ℝ (paramSecondDeriv σ q i j) (unitNormal σ q) from rfl) ▸
      (continuousAt_paramSecondDeriv_of_contDiffAt hσ i j).inner hN_cont
  have hdetI_cont : ContinuousAt (fun q ↦ (firstFundForm σ q).det) p := by
    have hfun : (fun q ↦ (firstFundForm σ q).det) =
        fun q ↦ firstFundForm σ q 0 0 * firstFundForm σ q 1 1 -
          firstFundForm σ q 0 1 * firstFundForm σ q 1 0 := funext fun q ↦ Matrix.det_fin_two _
    rw [hfun]; exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
  have hdetI_ne : (firstFundForm σ p).det ≠ 0 :=
    ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have hIinv : ∀ i j : Fin 2, ContinuousAt (fun q ↦ (firstFundForm σ q)⁻¹ i j) p := fun i j ↦ by
    have hadj : ContinuousAt (fun q ↦ (firstFundForm σ q).adjugate i j) p := by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two]
      · exact hI 1 1
      · exact (hI 0 1).neg
      · exact (hI 1 0).neg
      · exact hI 0 0
    have hfun : (fun q ↦ (firstFundForm σ q)⁻¹ i j) =
        fun q ↦ ((firstFundForm σ q).det)⁻¹ * (firstFundForm σ q).adjugate i j := by
      funext q; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [hfun]; exact (hdetI_cont.inv₀ hdetI_ne).mul hadj
  have hW : ∀ i j : Fin 2, ContinuousAt (fun q ↦ weingartenMatrix σ q i j) p := fun i j ↦ by
    have hfun : (fun q ↦ weingartenMatrix σ q i j) =
        fun q ↦ -((firstFundForm σ q)⁻¹ i 0 * secondFundFormMat σ q 0 j +
          (firstFundForm σ q)⁻¹ i 1 * secondFundFormMat σ q 1 j) := by
      funext q
      rw [weingartenMatrix_def, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply,
        Fin.sum_univ_two]
    rw [hfun]; exact (((hIinv i 0).mul (hII 0 j)).add ((hIinv i 1).mul (hII 1 j))).neg
  have hH : ContinuousAt (meanCurvature σ) p := by
    have hfun : meanCurvature σ =
        fun q ↦ -(1 / 2 : ℝ) * (weingartenMatrix σ q 0 0 + weingartenMatrix σ q 1 1) := by
      funext q; rw [meanCurvature_def, Matrix.trace_fin_two]
    rw [hfun]; exact continuousAt_const.mul ((hW 0 0).add (hW 1 1))
  have hK : ContinuousAt (gaussCurvature σ) p := by
    have hfun : gaussCurvature σ = fun q ↦ weingartenMatrix σ q 0 0 * weingartenMatrix σ q 1 1 -
        weingartenMatrix σ q 0 1 * weingartenMatrix σ q 1 0 := by
      funext q; rw [gaussCurvature_def, Matrix.det_fin_two]
    rw [hfun]; exact ((hW 0 0).mul (hW 1 1)).sub ((hW 0 1).mul (hW 1 0))
  exact ⟨harea, hH, hK⟩

private lemma intervalIntegral_weyl_poly (A H K a b : ℝ) :
    ∫ s in a..b, A * (1 - 2 * H * s + K * s ^ 2) =
      A * ((b - a) - H * (b ^ 2 - a ^ 2) + (1 / 3 : ℝ) * K * (b ^ 3 - a ^ 3)) := by
  let F : ℝ → ℝ := fun s ↦ A * (s - H * s ^ 2 + (1 / 3 : ℝ) * K * s ^ 3)
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt F (A * (1 - 2 * H * s + K * s ^ 2)) s := fun s _ ↦ by
    have hsum := (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).const_mul H)).add
      ((hasDerivAt_pow 3 s).const_mul ((1 / 3 : ℝ) * K))).const_mul A
    have hF : (fun y : ℝ ↦ A * (((id : ℝ → ℝ) - fun z : ℝ ↦ H * z ^ 2) +
        fun z : ℝ ↦ (1 / 3 : ℝ) * K * z ^ 3) y) = F := rfl
    rw [hF] at hsum
    exact hsum.congr_deriv (by ring)
  have hcont : Continuous fun s : ℝ ↦ A * (1 - 2 * H * s + K * s ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  dsimp only [F]; ring

private lemma weylWeight_nonneg {σ : ℝ² → ℝ³} {R : Set ℝ²} {h₁ h₂ : ℝ² → ℝ}
    (hle : ∀ p ∈ R, h₁ p ≤ h₂ p)
    (hnonneg : ∀ p ∈ R, ∀ s ∈ Set.Icc (h₁ p) (h₂ p),
      0 ≤ 1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2) :
    ∀ p ∈ R, 0 ≤ surfaceAreaElement σ p *
      ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
        (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3)) := by
  intro p hp
  rw [← intervalIntegral_weyl_poly, intervalIntegral.integral_of_le (hle p hp),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact setIntegral_nonneg measurableSet_Icc fun s hs ↦
    mul_nonneg (surfaceAreaElement_nonneg σ p) (hnonneg p hp s hs)

private lemma weylWeight_aestronglyMeasurable
    {σ : ℝ² → ℝ³} {R : Set ℝ²} {h₁ h₂ : ℝ² → ℝ}
    (hR : MeasurableSet R) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hσ : ∀ p ∈ R, ContDiffAt ℝ 2 σ p) (hnc : ∀ p ∈ R, normalCross σ p ≠ 0) :
    AEStronglyMeasurable
      (fun p ↦ surfaceAreaElement σ p *
        ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
          (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3)))
      (volume.restrict R) := by
  have hA : AEMeasurable (surfaceAreaElement σ) (volume.restrict R) :=
    ContinuousOn.aemeasurable
      (fun p hp ↦ (continuousAt_weingarten_invariants (hσ p hp) (hnc p hp)).1.continuousWithinAt)
      hR
  have hH : AEMeasurable (meanCurvature σ) (volume.restrict R) :=
    ContinuousOn.aemeasurable
      (fun p hp ↦
        (continuousAt_weingarten_invariants (hσ p hp) (hnc p hp)).2.1.continuousWithinAt)
      hR
  have hK : AEMeasurable (gaussCurvature σ) (volume.restrict R) :=
    ContinuousOn.aemeasurable
      (fun p hp ↦
        (continuousAt_weingarten_invariants (hσ p hp) (hnc p hp)).2.2.continuousWithinAt)
      hR
  exact (hA.mul (((hh₂.aemeasurable.sub hh₁.aemeasurable).sub
    (hH.mul ((hh₂.aemeasurable.pow_const 2).sub (hh₁.aemeasurable.pow_const 2)))).add
    ((aemeasurable_const.mul hK).mul
      ((hh₂.aemeasurable.pow_const 3).sub
        (hh₁.aemeasurable.pow_const 3))))).aestronglyMeasurable

/-- **Exact Weyl Lebesgue volume of a normal-graph slab.** Let `R ⊆ ℝ²` be measurable and
`h₁, h₂ : ℝ² → ℝ` be measurable with `h₁ ≤ h₂` on `R`. Assume `σ` is `C²` and regular
(`normalCross σ p ≠ 0`) on `R`, `tubularMap σ` is injective on the fibered parameter-normal
domain `S_dom`, and `1 - 2 H(p) s + K(p) s² ≥ 0` on `[h₁ p, h₂ p]` for all `p ∈ R`. Then
`volume (normalSlab σ R h₁ h₂)` equals
`∫⁻ p in R, ENNReal.ofReal (dA_σ(p) * ((h₂ p - h₁ p) - H(p)(h₂ p² - h₁ p²) +
  (1/3) K(p)(h₂ p³ - h₁ p³)))`. -/
theorem volume_normalSlab {σ : ℝ² → ℝ³} {R : Set ℝ²} {h₁ h₂ : ℝ² → ℝ}
    (hR : MeasurableSet R) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hle : ∀ p ∈ R, h₁ p ≤ h₂ p)
    (hσ : ∀ p ∈ R, ContDiffAt ℝ 2 σ p) (hnc : ∀ p ∈ R, normalCross σ p ≠ 0)
    (hinj : Set.InjOn (tubularMap σ)
      {x : ℝ³ | tubularCoord x ∈ R ∧
        x 2 ∈ Set.Icc (h₁ (tubularCoord x)) (h₂ (tubularCoord x))})
    (hnonneg : ∀ p ∈ R, ∀ s ∈ Set.Icc (h₁ p) (h₂ p),
      0 ≤ 1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2) :
    volume (normalSlab σ R h₁ h₂) =
      ∫⁻ p in R, ENNReal.ofReal (surfaceAreaElement σ p *
        ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
          (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3))) := by
  let S_dom : Set ℝ³ :=
    {x : ℝ³ | tubularCoord x ∈ R ∧
      x 2 ∈ Set.Icc (h₁ (tubularCoord x)) (h₂ (tubularCoord x))}
  have hS_dom : MeasurableSet S_dom :=
    (hR.preimage tubularCoord_measurable).inter
      ((measurableSet_le (hh₁.comp tubularCoord_measurable)
          (PiLp.continuous_apply 2 _ 2).measurable).inter
        (measurableSet_le (PiLp.continuous_apply 2 _ 2).measurable
          (hh₂.comp tubularCoord_measurable)))
  have hfderiv : ∀ x ∈ S_dom,
      HasFDerivWithinAt (tubularMap σ) (fderiv ℝ (tubularMap σ) x) S_dom x := fun x hx ↦ by
    have hdiff : DifferentiableAt ℝ (tubularMap σ) x := by
      rw [← packTubular_tubularCoord x]
      exact differentiableAt_tubularMap_packTubular (x 2) (hσ _ hx.1) (hnc _ hx.1)
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    (volume : Measure ℝ³) hS_dom hfderiv hinj
  rw [normalSlab_eq_image_tubularMap, ← hjac]
  let g : ℝ³ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (surfaceAreaElement σ (tubularCoord x) *
      (1 - 2 * meanCurvature σ (tubularCoord x) * x 2 +
        gaussCurvature σ (tubularCoord x) * x 2 ^ 2))
  have hcongr : (∫⁻ x in S_dom, ENNReal.ofReal |(fderiv ℝ (tubularMap σ) x).det|) =
      ∫⁻ x in S_dom, g x := by
    refine setLIntegral_congr_fun hS_dom fun x hx ↦ ?_
    have h := abs_det_fderiv_tubularMap_of_nonneg (x 2) (hσ _ hx.1) (hnc _ hx.1)
      (hnonneg (tubularCoord x) hx.1 (x 2) hx.2)
    rw [packTubular_tubularCoord x] at h
    simp only [g, h]
  let S_prod : Set (ℝ² × ℝ) := {ps | ps.1 ∈ R ∧ ps.2 ∈ Set.Icc (h₁ ps.1) (h₂ ps.1)}
  let T : Set (ℝ² × ℝ) := {ps | ps.2 ∈ Set.Icc (h₁ ps.1) (h₂ ps.1)}
  let F : ℝ² × ℝ → ℝ≥0∞ := fun ps ↦
    ENNReal.ofReal (surfaceAreaElement σ ps.1 *
      (1 - 2 * meanCurvature σ ps.1 * ps.2 + gaussCurvature σ ps.1 * ps.2 ^ 2))
  have hpre : packTubularEquiv ⁻¹' S_dom = S_prod := by
    ext ps; simp [S_dom, S_prod]
  have hpull : (∫⁻ x in S_dom, g x) = ∫⁻ ps in S_prod, F ps := by
    rw [← packTubularEquiv_measurePreserving.setLIntegral_comp_preimage_emb
      packTubularEquiv.measurableEmbedding g S_dom, hpre]
    congr 1; funext ps; simp [g, F]
  have hT : MeasurableSet T :=
    (measurableSet_le (hh₁.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hh₂.comp measurable_fst))
  have hS_eq : T ∩ (R ×ˢ Set.univ) = S_prod := by
    ext ps; simp [T, S_prod]; tauto
  have hprod_meas :
      ((volume : Measure ℝ²).restrict R).prod (volume : Measure ℝ) =
        (volume : Measure (ℝ² × ℝ)).restrict (R ×ˢ Set.univ) := by
    rw [Measure.volume_eq_prod (α := ℝ²) (β := ℝ)]
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
  have htonelli : (∫⁻ ps in S_prod, F ps) =
      ∫⁻ ps, T.indicator F ps ∂((volume.restrict R).prod (volume : Measure ℝ)) := by
    rw [hprod_meas, lintegral_indicator hT, Measure.restrict_restrict hT, hS_eq]
  have hF_meas : AEMeasurable (T.indicator F)
      ((volume.restrict R).prod (volume : Measure ℝ)) := by
    have hA : AEMeasurable (fun ps : ℝ² × ℝ ↦ surfaceAreaElement σ ps.1)
        ((volume.restrict R).prod (volume : Measure ℝ)) :=
      (ContinuousOn.aemeasurable
        (fun p hp ↦
          (continuousAt_weingarten_invariants (hσ p hp) (hnc p hp)).1.continuousWithinAt)
        hR).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hH : AEMeasurable (fun ps : ℝ² × ℝ ↦ meanCurvature σ ps.1)
        ((volume.restrict R).prod (volume : Measure ℝ)) :=
      (ContinuousOn.aemeasurable
        (fun p hp ↦
          (continuousAt_weingarten_invariants (hσ p hp) (hnc p hp)).2.1.continuousWithinAt)
        hR).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hK : AEMeasurable (fun ps : ℝ² × ℝ ↦ gaussCurvature σ ps.1)
        ((volume.restrict R).prod (volume : Measure ℝ)) :=
      (ContinuousOn.aemeasurable
        (fun p hp ↦
          (continuousAt_weingarten_invariants (hσ p hp) (hnc p hp)).2.2.continuousWithinAt)
        hR).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hs : AEMeasurable (fun ps : ℝ² × ℝ ↦ ps.2)
        ((volume.restrict R).prod (volume : Measure ℝ)) := measurable_snd.aemeasurable
    exact ((hA.mul (((aemeasurable_const.sub ((aemeasurable_const.mul hH).mul hs)).add
      (hK.mul (hs.pow_const 2))))).ennreal_ofReal).indicator hT
  rw [hcongr, hpull, htonelli, lintegral_prod (T.indicator F) hF_meas]
  refine setLIntegral_congr_fun hR fun p hp ↦ ?_
  have hinner_eq : (fun s : ℝ ↦ T.indicator F (p, s)) =
      (Set.Icc (h₁ p) (h₂ p)).indicator (fun s : ℝ ↦ F (p, s)) := by
    funext s
    by_cases hs : s ∈ Set.Icc (h₁ p) (h₂ p)
    · have ht : (p, s) ∈ T := hs
      simp [ht, hs]
    · have ht : (p, s) ∉ T := hs
      simp [ht, hs]
  rw [hinner_eq, lintegral_indicator measurableSet_Icc]
  have hcont : Continuous (fun s : ℝ ↦ surfaceAreaElement σ p *
      (1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2)) := by fun_prop
  have hnn : ∀ᵐ s ∂(volume.restrict (Set.Icc (h₁ p) (h₂ p))),
      0 ≤ surfaceAreaElement σ p *
        (1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun s hs ↦
      mul_nonneg (surfaceAreaElement_nonneg σ p) (hnonneg p hp s hs))
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hle p hp),
    intervalIntegral_weyl_poly]

/-- **Real-valued Weyl volume of a normal-graph slab**
(given `volume (normalSlab σ R h₁ h₂) ≠ ⊤`). -/
theorem volumeReal_normalSlab {σ : ℝ² → ℝ³} {R : Set ℝ²} {h₁ h₂ : ℝ² → ℝ}
    (hR : MeasurableSet R) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hle : ∀ p ∈ R, h₁ p ≤ h₂ p)
    (hσ : ∀ p ∈ R, ContDiffAt ℝ 2 σ p) (hnc : ∀ p ∈ R, normalCross σ p ≠ 0)
    (hinj : Set.InjOn (tubularMap σ)
      {x : ℝ³ | tubularCoord x ∈ R ∧
        x 2 ∈ Set.Icc (h₁ (tubularCoord x)) (h₂ (tubularCoord x))})
    (hnonneg : ∀ p ∈ R, ∀ s ∈ Set.Icc (h₁ p) (h₂ p),
      0 ≤ 1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2)
    (hfin : volume (normalSlab σ R h₁ h₂) ≠ ⊤) :
    (volume (normalSlab σ R h₁ h₂)).toReal =
      ∫ p in R, surfaceAreaElement σ p *
        ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
          (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3)) := by
  let W : ℝ² → ℝ := fun p ↦ surfaceAreaElement σ p *
    ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
      (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3))
  have hvol := volume_normalSlab hR hh₁ hh₂ hle hσ hnc hinj hnonneg
  have hW_nonneg := weylWeight_nonneg hle hnonneg
  have hW_aesm := weylWeight_aestronglyMeasurable hR hh₁ hh₂ hσ hnc
  have hW_int : IntegrableOn W R := by
    refine ⟨hW_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : (∫⁻ p in R, ‖W p‖ₑ) = ∫⁻ p in R, ENNReal.ofReal (W p) :=
      setLIntegral_congr_fun hR fun p hp ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW_nonneg p hp)]
    rw [hcongr, ← hvol]
    exact hfin.lt_top
  rw [hvol, integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' hR).mpr (ae_of_all _ hW_nonneg)) hW_aesm]

/-- **Real-valued Weyl volume of a normal-graph slab** assuming `IntegrableOn` of the Weyl
polynomial weight on `R`. -/
theorem volumeReal_normalSlab_of_integrableOn {σ : ℝ² → ℝ³} {R : Set ℝ²} {h₁ h₂ : ℝ² → ℝ}
    (hR : MeasurableSet R) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hle : ∀ p ∈ R, h₁ p ≤ h₂ p)
    (hσ : ∀ p ∈ R, ContDiffAt ℝ 2 σ p) (hnc : ∀ p ∈ R, normalCross σ p ≠ 0)
    (hinj : Set.InjOn (tubularMap σ)
      {x : ℝ³ | tubularCoord x ∈ R ∧
        x 2 ∈ Set.Icc (h₁ (tubularCoord x)) (h₂ (tubularCoord x))})
    (hnonneg : ∀ p ∈ R, ∀ s ∈ Set.Icc (h₁ p) (h₂ p),
      0 ≤ 1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2)
    (hint : IntegrableOn (fun p ↦ surfaceAreaElement σ p *
      ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
        (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3))) R) :
    (volume (normalSlab σ R h₁ h₂)).toReal =
      ∫ p in R, surfaceAreaElement σ p *
        ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
          (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3)) := by
  let W : ℝ² → ℝ := fun p ↦ surfaceAreaElement σ p *
    ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
      (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3))
  have hW_nonneg := weylWeight_nonneg hle hnonneg
  have hvol := volume_normalSlab hR hh₁ hh₂ hle hσ hnc hinj hnonneg
  have hfin : volume (normalSlab σ R h₁ h₂) ≠ ⊤ := by
    rw [hvol]
    have hcongr : (∫⁻ p in R, ENNReal.ofReal (W p)) = ∫⁻ p in R, ‖W p‖ₑ :=
      setLIntegral_congr_fun hR fun p hp ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW_nonneg p hp)]
    rw [hcongr]
    exact (hasFiniteIntegral_iff_eNorm.mp hint.hasFiniteIntegral).ne
  exact volumeReal_normalSlab hR hh₁ hh₂ hle hσ hnc hinj hnonneg hfin

/-- **Thin-slab `O(ε²)` leading-order volume approximation.** Under uniform bounds on the area
element, mean curvature, Gaussian curvature, and slab thickness `|h₁|, |h₂| ≤ C_h * |ε|` over a
finite-measure parameter domain `R`, the tubular slab volume deviates from the leading-order
thickness integral `∫_R (h₂ - h₁) dA_σ` by at most
`(volume R).toReal * C_A * (2 * C_H * C_h^2 * |ε|^2 + (2 / 3) * C_K * C_h^3 * |ε|^3)`. -/
theorem abs_volumeReal_normalSlab_sub_integral_le
    {σ : ℝ² → ℝ³} {R : Set ℝ²} {h₁ h₂ : ℝ² → ℝ}
    {C_A C_H C_K C_h ε : ℝ}
    (hR : MeasurableSet R) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hle : ∀ p ∈ R, h₁ p ≤ h₂ p)
    (hσ : ∀ p ∈ R, ContDiffAt ℝ 2 σ p) (hnc : ∀ p ∈ R, normalCross σ p ≠ 0)
    (hinj : Set.InjOn (tubularMap σ)
      {x : ℝ³ | tubularCoord x ∈ R ∧
        x 2 ∈ Set.Icc (h₁ (tubularCoord x)) (h₂ (tubularCoord x))})
    (hnonneg : ∀ p ∈ R, ∀ s ∈ Set.Icc (h₁ p) (h₂ p),
      0 ≤ 1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2)
    (hA : ∀ p ∈ R, surfaceAreaElement σ p ≤ C_A)
    (hH : ∀ p ∈ R, |meanCurvature σ p| ≤ C_H)
    (hK : ∀ p ∈ R, |gaussCurvature σ p| ≤ C_K)
    (hh₁_bd : ∀ p ∈ R, |h₁ p| ≤ C_h * |ε|)
    (hh₂_bd : ∀ p ∈ R, |h₂ p| ≤ C_h * |ε|)
    (hRfin : volume R ≠ ⊤) :
    |(volume (normalSlab σ R h₁ h₂)).toReal -
        ∫ p in R, surfaceAreaElement σ p * (h₂ p - h₁ p)| ≤
      (volume R).toReal * C_A *
        (2 * C_H * C_h ^ 2 * |ε| ^ 2 + (2 / 3 : ℝ) * C_K * C_h ^ 3 * |ε| ^ 3) := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · have hslab : normalSlab σ ∅ h₁ h₂ = ∅ := by ext x; simp
    simp [hslab]
  have hCA : 0 ≤ C_A := (surfaceAreaElement_nonneg σ p₀).trans (hA p₀ hp₀)
  have hCH : 0 ≤ C_H := (abs_nonneg _).trans (hH p₀ hp₀)
  have hCK : 0 ≤ C_K := (abs_nonneg _).trans (hK p₀ hp₀)
  by_cases hε : ε = 0
  · have hh_zero : ∀ p ∈ R, h₁ p = 0 ∧ h₂ p = 0 := fun p hp ↦
      ⟨abs_nonpos_iff.mp (by simpa [hε] using hh₁_bd p hp),
       abs_nonpos_iff.mp (by simpa [hε] using hh₂_bd p hp)⟩
    have hvol0 : volume (normalSlab σ R h₁ h₂) = 0 := by
      rw [volume_normalSlab hR hh₁ hh₂ hle hσ hnc hinj hnonneg]
      have hzero_fn : (∫⁻ p in R, ENNReal.ofReal (surfaceAreaElement σ p *
          ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
            (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3)))) =
          ∫⁻ _p in R, 0 :=
        setLIntegral_congr_fun hR fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := hh_zero p hp; simp [hp1, hp2]
      rw [hzero_fn, lintegral_zero]
    have hint0 : ∫ p in R, surfaceAreaElement σ p * (h₂ p - h₁ p) = 0 := by
      have hcongr : ∫ p in R, surfaceAreaElement σ p * (h₂ p - h₁ p) = ∫ _p in R, (0 : ℝ) :=
        setIntegral_congr_fun hR fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := hh_zero p hp; simp [hp1, hp2]
      rw [hcongr, integral_zero]
    simp [hvol0, hint0, hε]
  have hCh : 0 ≤ C_h :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (h₁ p₀)).trans (hh₁_bd p₀ hp₀)) (abs_pos.mpr hε)
  let W : ℝ² → ℝ := fun p ↦ surfaceAreaElement σ p *
    ((h₂ p - h₁ p) - meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
      (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3))
  let L : ℝ² → ℝ := fun p ↦ surfaceAreaElement σ p * (h₂ p - h₁ p)
  have hL_aesm : AEStronglyMeasurable L (volume.restrict R) :=
    ((ContinuousOn.aemeasurable
      (fun p hp ↦
        (continuousAt_weingarten_invariants (hσ p hp) (hnc p hp)).1.continuousWithinAt)
      hR).mul (hh₂.aemeasurable.sub hh₁.aemeasurable)).aestronglyMeasurable
  have hW_aesm := weylWeight_aestronglyMeasurable hR hh₁ hh₂ hσ hnc
  have hdiff_bd : ∀ p ∈ R, ‖W p - L p‖ ≤
      C_A * (2 * C_H * C_h ^ 2 * |ε| ^ 2 + (2 / 3 : ℝ) * C_K * C_h ^ 3 * |ε| ^ 3) := by
    intro p hp
    have hsub : W p - L p = surfaceAreaElement σ p *
        (-meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
          (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3)) := by
      dsimp only [W, L]; ring
    have hsq : |h₂ p ^ 2 - h₁ p ^ 2| ≤ 2 * (C_h * |ε|) ^ 2 := by
      calc
        |h₂ p ^ 2 - h₁ p ^ 2| ≤ |h₂ p ^ 2| + |h₁ p ^ 2| := abs_sub _ _
        _ = |h₂ p| ^ 2 + |h₁ p| ^ 2 := by simp [abs_pow]
        _ ≤ (C_h * |ε|) ^ 2 + (C_h * |ε|) ^ 2 := add_le_add
            (sq_le_sq' (by linarith [abs_nonneg (h₂ p), hh₂_bd p hp]) (hh₂_bd p hp))
            (sq_le_sq' (by linarith [abs_nonneg (h₁ p), hh₁_bd p hp]) (hh₁_bd p hp))
        _ = 2 * (C_h * |ε|) ^ 2 := by ring
    have hcb : |h₂ p ^ 3 - h₁ p ^ 3| ≤ 2 * (C_h * |ε|) ^ 3 := by
      calc
        |h₂ p ^ 3 - h₁ p ^ 3| ≤ |h₂ p ^ 3| + |h₁ p ^ 3| := abs_sub _ _
        _ = |h₂ p| ^ 3 + |h₁ p| ^ 3 := by simp [abs_pow]
        _ ≤ (C_h * |ε|) ^ 3 + (C_h * |ε|) ^ 3 := add_le_add
            (pow_le_pow_left₀ (abs_nonneg _) (hh₂_bd p hp) 3)
            (pow_le_pow_left₀ (abs_nonneg _) (hh₁_bd p hp) 3)
        _ = 2 * (C_h * |ε|) ^ 3 := by ring
    rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_nonneg (surfaceAreaElement_nonneg σ p)]
    refine mul_le_mul (hA p hp) ?_ (abs_nonneg _) hCA
    calc
      |-meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2) +
          (1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3)|
        ≤ |-meanCurvature σ p * (h₂ p ^ 2 - h₁ p ^ 2)| +
            |(1 / 3 : ℝ) * gaussCurvature σ p * (h₂ p ^ 3 - h₁ p ^ 3)| := abs_add_le _ _
      _ = |meanCurvature σ p| * |h₂ p ^ 2 - h₁ p ^ 2| +
            (1 / 3 : ℝ) * |gaussCurvature σ p| * |h₂ p ^ 3 - h₁ p ^ 3| := by
          simp [abs_mul, abs_neg]
      _ ≤ C_H * (2 * (C_h * |ε|) ^ 2) + (1 / 3 : ℝ) * C_K * (2 * (C_h * |ε|) ^ 3) := by
          gcongr; exacts [hH p hp, hK p hp]
      _ = 2 * C_H * C_h ^ 2 * |ε| ^ 2 + (2 / 3 : ℝ) * C_K * C_h ^ 3 * |ε| ^ 3 := by ring
  have hL_bd : ∀ p ∈ R, ‖L p‖ ≤ C_A * (2 * C_h * |ε|) := fun p hp ↦ by
    rw [Real.norm_eq_abs]; dsimp only [L]
    rw [abs_mul, abs_of_nonneg (surfaceAreaElement_nonneg σ p)]
    have hdiff : |h₂ p - h₁ p| ≤ 2 * C_h * |ε| := by
      calc |h₂ p - h₁ p| ≤ |h₂ p| + |h₁ p| := abs_sub _ _
        _ ≤ C_h * |ε| + C_h * |ε| := add_le_add (hh₂_bd p hp) (hh₁_bd p hp)
        _ = 2 * C_h * |ε| := by ring
    exact mul_le_mul (hA p hp) hdiff (abs_nonneg _) hCA
  have hW_bd : ∀ p ∈ R, ‖W p‖ ≤ C_A * (2 * C_h * |ε|) +
      C_A * (2 * C_H * C_h ^ 2 * |ε| ^ 2 + (2 / 3 : ℝ) * C_K * C_h ^ 3 * |ε| ^ 3) :=
    fun p hp ↦ (norm_le_add_norm_add (W p - L p) (L p) |> fun _ ↦ by
      calc ‖W p‖ = ‖L p + (W p - L p)‖ := by congr 1; ring
        _ ≤ ‖L p‖ + ‖W p - L p‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (hL_bd p hp) (hdiff_bd p hp))
  have hL_int : IntegrableOn L R :=
    IntegrableOn.of_bound hRfin.lt_top hL_aesm _ ((ae_restrict_iff' hR).mpr (ae_of_all _ hL_bd))
  have hW_int : IntegrableOn W R :=
    IntegrableOn.of_bound hRfin.lt_top hW_aesm _ ((ae_restrict_iff' hR).mpr (ae_of_all _ hW_bd))
  rw [volumeReal_normalSlab_of_integrableOn hR hh₁ hh₂ hle hσ hnc hinj hnonneg hW_int,
    ← integral_sub hW_int hL_int]
  have hnorm := norm_setIntegral_le_of_norm_le_const hRfin.lt_top hdiff_bd
  rw [Real.norm_eq_abs, Measure.real_def] at hnorm
  linarith [hnorm]

end TubularSlabVolume

/-! ### Concrete non-vacuity and curvature-correction witnesses -/

section Witnesses

private lemma volume_eucl2_rect {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) :
    volume {p : ℝ² | p 0 ∈ Set.Icc a₀ a₁ ∧ p 1 ∈ Set.Icc b₀ b₁} =
      ENNReal.ofReal ((a₁ - a₀) * (b₁ - b₀)) := by
  let e : ℝ² ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : {p : ℝ² | p 0 ∈ Set.Icc a₀ a₁ ∧ p 1 ∈ Set.Icc b₀ b₁} =
      e ⁻¹' (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) := by
    ext p; simp [e, MeasurableEquiv.finTwoArrow]; tauto
  rw [hpre, he.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr ha)]

private def planeCLM : ℝ² →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 3) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 3) 1)

private lemma plane_eq_planeCLM :
    (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0]) = (planeCLM : ℝ² → ℝ³) := by
  funext p; ext k; fin_cases k <;> simp [planeCLM]

private lemma normalCross_plane (p : ℝ²) :
    normalCross (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = EuclideanSpace.single (2 : Fin 3) 1 := by
  have ht : ∀ i : Fin 2, paramTangent (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p i =
      EuclideanSpace.single (Fin.castSucc i) 1 := fun i ↦ by
    rw [paramTangent_def, plane_eq_planeCLM, planeCLM.fderiv]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [planeCLM]
  rw [normalCross_def, ht 0, ht 1]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma gaussCurvature_plane (p : ℝ²) :
    gaussCurvature (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 := by
  have hsd : ∀ i j : Fin 2,
      paramSecondDeriv (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p i j = 0 := fun i j ↦ by
    rw [paramSecondDeriv_def]
    have hconst : (fun q ↦ paramTangent (fun r : ℝ² ↦ toLp 2 ![r 0, r 1, 0]) q j) =
        fun _ ↦ EuclideanSpace.single (Fin.castSucc j) 1 := by
      funext q; rw [paramTangent_def, plane_eq_planeCLM, planeCLM.fderiv]
      fin_cases j <;> ext k <;> fin_cases k <;> simp [planeCLM]
    rw [hconst, fderiv_const_apply]; rfl
  have hII : secondFundFormMat (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p = 0 := by
    ext i j; simp [secondFundFormMat_apply, hsd]
  simp [gaussCurvature_def, weingartenMatrix_def, hII]

/-- **Flat-plane Weyl Jacobian witness.** For `σ(u, v) = (u, v, 0)`, the tubular map has
unit Jacobian determinant `1` at every `(p, s)`. -/
theorem det_fderiv_tubularMap_plane (p : ℝ²) (s : ℝ) :
    LinearMap.det
        (fderiv ℝ (tubularMap (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]))
          (packTubular p s) : ℝ³ →ₗ[ℝ] ℝ³) = 1 := by
  let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, q 1, 0]
  have hσ : ContDiffAt ℝ 2 σ p := by
    change ContDiffAt ℝ 2 (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p
    rw [plane_eq_planeCLM]; exact planeCLM.contDiff.contDiffAt
  have hnc : normalCross σ p ≠ 0 := fun h ↦ by
    rw [normalCross_plane] at h
    have h2 := congrArg (fun x : ℝ³ ↦ x 2) h; simp [EuclideanSpace.single] at h2
  rw [det_fderiv_tubularMap s hσ hnc, surfaceAreaElement_planarEmbedding,
    meanCurvature_plane, gaussCurvature_plane]
  ring

/-- **Flat-plane rectangular box witness.** For `0 ≤ a`, `0 ≤ b`, `0 ≤ c`, the normal slab over
`[0, a] × [0, b]` of height `[0, c]` has Lebesgue volume `a * b * c`. -/
theorem volumeReal_normalSlab_plane_rect {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (volume (normalSlab (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0])
      {p : ℝ² | p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 b}
      (fun _ ↦ 0) (fun _ ↦ c))).toReal = a * b * c := by
  let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, q 1, 0]
  let R : Set ℝ² := {p : ℝ² | p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 b}
  have hR : MeasurableSet R :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hσ : ∀ p ∈ R, ContDiffAt ℝ 2 σ p := fun p _ ↦ by
    change ContDiffAt ℝ 2 (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p
    rw [plane_eq_planeCLM]; exact planeCLM.contDiff.contDiffAt
  have hnc : ∀ p ∈ R, normalCross σ p ≠ 0 := fun p _ h ↦ by
    rw [normalCross_plane] at h
    have h2 := congrArg (fun x : ℝ³ ↦ x 2) h; simp [EuclideanSpace.single] at h2
  have htub_id : tubularMap σ = id := funext fun x ↦ by
    have hun : unitNormal σ (tubularCoord x) = EuclideanSpace.single (2 : Fin 3) 1 := by
      rw [unitNormal_def, normalCross_plane]; simp [EuclideanSpace.single]
    rw [tubularMap_def, hun]; ext k; fin_cases k <;> simp [σ]
  have hvolR : volume R = ENNReal.ofReal (a * b) := by
    simpa [R] using volume_eucl2_rect (b₀ := 0) (b₁ := b) ha
  have hcon_fn : (fun p ↦ surfaceAreaElement σ p *
      ((c - 0) - meanCurvature σ p * (c ^ 2 - 0 ^ 2) +
        (1 / 3 : ℝ) * gaussCurvature σ p * (c ^ 3 - 0 ^ 3))) = fun _ ↦ c := funext fun p ↦ by
    rw [surfaceAreaElement_planarEmbedding, meanCurvature_plane, gaussCurvature_plane]; ring
  rw [volumeReal_normalSlab_of_integrableOn hR measurable_const measurable_const (fun _ _ ↦ hc)
    hσ hnc (htub_id ▸ injective_id.injOn)
    (fun p _ s _ ↦ by rw [meanCurvature_plane, gaussCurvature_plane]; norm_num)
    (hcon_fn ▸ integrableOn_const (by rw [hvolR]; exact ENNReal.ofReal_lt_top.ne))]
  rw [hcon_fn, setIntegral_const, smul_eq_mul, Measure.real_def, hvolR,
    ENNReal.toReal_ofReal (mul_nonneg ha hb)]

private lemma contDiffAt_verticalCylinder (R : ℝ) (p : ℝ²) :
    ContDiffAt ℝ 2 (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) =
      fun q ↦ (R * Real.cos (P1 q)) • EuclideanSpace.single (0 : Fin 3) 1 +
        (R * Real.sin (P1 q)) • EuclideanSpace.single (1 : Fin 3) 1 +
        (P0 q) • EuclideanSpace.single (2 : Fin 3) 1 := by
    funext q; ext k; fin_cases k <;> simp [P0, P1]
  rw [hfun]
  exact ((((contDiff_const.mul (Real.contDiff_cos.comp P1.contDiff)).smul contDiff_const).add
    ((contDiff_const.mul (Real.contDiff_sin.comp P1.contDiff)).smul contDiff_const)).add
    (P0.contDiff.smul contDiff_const)).contDiffAt

private lemma paramTangent_verticalCylinder (R : ℝ) (p : ℝ²) (i : Fin 2) :
    paramTangent (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p i =
      if i = 0 then EuclideanSpace.single (2 : Fin 3) 1
      else toLp 2 ![-R * Real.sin (p 1), R * Real.cos (p 1), 0] := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) =
      ((fun y ↦ ((fun y ↦ R * Real.cos y) ∘ P1) y • e0) +
        fun y ↦ ((fun y ↦ R * Real.sin y) ∘ P1) y • e1) + fun y ↦ P0 y • e2 := by
    funext q; ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2]
  have hcos := ((Real.hasDerivAt_cos (p 1)).const_mul R).comp_hasFDerivAt p P1.hasFDerivAt
  have hsin := ((Real.hasDerivAt_sin (p 1)).const_mul R).comp_hasFDerivAt p P1.hasFDerivAt
  have hsum := ((hcos.smul_const e0).add (hsin.smul_const e1)).add (P0.hasFDerivAt.smul_const e2)
  rw [paramTangent_def, hfun, hsum.fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1, e0, e1, e2]

private lemma surfaceAreaElement_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    surfaceAreaElement
        (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p = R := by
  let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]
  have hnc : normalCross σ p = toLp 2 ![-R * Real.cos (p 1), -R * Real.sin (p 1), 0] := by
    rw [normalCross_def, paramTangent_verticalCylinder, paramTangent_verticalCylinder]
    ext k; fin_cases k <;> simp [cross_apply]
  rw [surfaceAreaElement_def, hnc]
  refine (sq_eq_sq₀ (norm_nonneg _) hR.le).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  change (-R * Real.cos (p 1)) ^ 2 + (-R * Real.sin (p 1)) ^ 2 + 0 ^ 2 = R ^ 2
  nlinarith [Real.cos_sq_add_sin_sq (p 1)]

private lemma gaussCurvature_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    gaussCurvature
        (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) p = 0 := by
  let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]
  have hnc : normalCross σ p ≠ 0 := by
    rw [← surfaceAreaElement_ne_zero_iff, surfaceAreaElement_verticalCylinder hR]; exact hR.ne'
  have hsd0 : ∀ i : Fin 2, paramSecondDeriv σ p i 0 = 0 := fun i ↦ by
    rw [paramSecondDeriv_def]
    have hpt : (fun q ↦ paramTangent σ q 0) = fun _ ↦ EuclideanSpace.single (2 : Fin 3) 1 :=
      funext fun q ↦ by simp [σ, paramTangent_verticalCylinder]
    rw [hpt, fderiv_const_apply]; rfl
  have hII0 : ∀ i : Fin 2, secondFundFormMat σ p i 0 = 0 := fun i ↦ by
    simp [secondFundFormMat_apply, hsd0 i]
  rw [gaussCurvature_eq_det_div hnc, Matrix.det_fin_two, hII0 0, hII0 1]; ring

/-- **Vertical-cylinder Weyl Jacobian witness.** For `R > 0`, the inward-oriented circular
cylinder `σ(z, θ) = (R cos θ, R sin θ, z)` has tubular Jacobian determinant
`R * (1 - s / R) = R - s`, exhibiting the nonzero `-2 H s` mean-curvature shift. -/
theorem det_fderiv_tubularMap_verticalCylinder {R : ℝ} (hR : 0 < R) (p : ℝ²) (s : ℝ) :
    LinearMap.det
        (fderiv ℝ
          (tubularMap (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]))
          (packTubular p s) : ℝ³ →ₗ[ℝ] ℝ³) = R - s := by
  let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]
  have hnc : normalCross σ p ≠ 0 := by
    rw [← surfaceAreaElement_ne_zero_iff, surfaceAreaElement_verticalCylinder hR]; exact hR.ne'
  rw [det_fderiv_tubularMap s (contDiffAt_verticalCylinder R p) hnc,
    surfaceAreaElement_verticalCylinder hR, meanCurvature_verticalCylinder hR,
    gaussCurvature_verticalCylinder hR]
  field_simp [hR.ne']; ring

/-- **Vertical-cylinder shell sector volume witness.** For `0 < R`, `0 ≤ L`, and `0 ≤ c < R`,
the inward normal slab of thickness `[0, c]` over `[0, L] × [0, π]` has exact Lebesgue volume
`L * π * (R * c - c ^ 2 / 2)`. -/
theorem volumeReal_normalSlab_verticalCylinder_sector {R L c : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) (hc0 : 0 ≤ c) (hcR : c < R) :
    (volume (normalSlab
      (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0])
      {p : ℝ² | p 0 ∈ Set.Icc 0 L ∧ p 1 ∈ Set.Icc 0 Real.pi}
      (fun _ ↦ 0) (fun _ ↦ c))).toReal =
      L * Real.pi * (R * c - c ^ 2 / 2) := by
  let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]
  let D : Set ℝ² := {p : ℝ² | p 0 ∈ Set.Icc 0 L ∧ p 1 ∈ Set.Icc 0 Real.pi}
  have hD : MeasurableSet D :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hnc : ∀ p ∈ D, normalCross σ p ≠ 0 := fun p _ ↦ by
    rw [← surfaceAreaElement_ne_zero_iff, surfaceAreaElement_verticalCylinder hR]; exact hR.ne'
  have hinj : Set.InjOn (tubularMap σ)
      {x : ℝ³ | tubularCoord x ∈ D ∧ x 2 ∈ Set.Icc 0 c} := fun x hx y hy hxy ↦ by
    have hform : ∀ z : ℝ³, tubularMap σ z =
        toLp 2 ![(R - z 2) * Real.cos (z 1), (R - z 2) * Real.sin (z 1), z 0] := fun z ↦ by
      rw [tubularMap_def, unitNormal_verticalCylinder hR]
      ext k; fin_cases k <;> simp [σ] <;> ring
    rw [hform x, hform y] at hxy
    have h0 : (R - x 2) * Real.cos (x 1) = (R - y 2) * Real.cos (y 1) := by
      simpa using congrArg (fun z : ℝ³ ↦ z 0) hxy
    have h1 : (R - x 2) * Real.sin (x 1) = (R - y 2) * Real.sin (y 1) := by
      simpa using congrArg (fun z : ℝ³ ↦ z 1) hxy
    have h2 : x 0 = y 0 := by simpa using congrArg (fun z : ℝ³ ↦ z 2) hxy
    have hrad_sq : (R - x 2) ^ 2 = (R - y 2) ^ 2 := by
      calc (R - x 2) ^ 2 = ((R - x 2) * Real.cos (x 1)) ^ 2 +
            ((R - x 2) * Real.sin (x 1)) ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq (x 1)]
        _ = ((R - y 2) * Real.cos (y 1)) ^ 2 + ((R - y 2) * Real.sin (y 1)) ^ 2 := by rw [h0, h1]
        _ = (R - y 2) ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq (y 1)]
    have hx_pos : 0 < R - x 2 := by linarith [hx.2.2]
    have hrad : R - x 2 = R - y 2 :=
      (sq_eq_sq₀ hx_pos.le (by linarith [hy.2.2])).mp hrad_sq
    have hcos : Real.cos (x 1) = Real.cos (y 1) :=
      mul_left_cancel₀ hx_pos.ne' (by rwa [← hrad] at h0)
    ext k; fin_cases k
    · exact h2
    · exact Real.strictAntiOn_cos.injOn hx.1.2 hy.1.2 hcos
    · change x 2 = y 2; linarith [hrad]
  have hnonneg : ∀ p ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) c,
      0 ≤ 1 - 2 * meanCurvature σ p * s + gaussCurvature σ p * s ^ 2 := fun p _ s hs ↦ by
    rw [meanCurvature_verticalCylinder hR, gaussCurvature_verticalCylinder hR]
    have hfrac : s / R ≤ 1 := (div_le_one hR).mpr (hs.2.trans hcR.le)
    have heq : 1 - 2 * (1 / (2 * R)) * s + 0 * s ^ 2 = 1 - s / R := by
      field_simp [hR.ne']; ring
    linarith
  have hvolD : volume D = ENNReal.ofReal (L * Real.pi) := by
    simpa [D] using volume_eucl2_rect (b₀ := 0) (b₁ := Real.pi) hL
  have hcon_fn : (fun p ↦ surfaceAreaElement σ p *
      ((c - 0) - meanCurvature σ p * (c ^ 2 - 0 ^ 2) +
        (1 / 3 : ℝ) * gaussCurvature σ p * (c ^ 3 - 0 ^ 3))) =
      fun _ ↦ R * c - c ^ 2 / 2 := funext fun p ↦ by
    rw [surfaceAreaElement_verticalCylinder hR, meanCurvature_verticalCylinder hR,
      gaussCurvature_verticalCylinder hR]
    field_simp [hR.ne']; ring
  rw [volumeReal_normalSlab_of_integrableOn hD measurable_const measurable_const
    (fun _ _ ↦ hc0) (fun p _ ↦ contDiffAt_verticalCylinder R p) hnc hinj hnonneg
    (hcon_fn ▸ integrableOn_const (by rw [hvolD]; exact ENNReal.ofReal_lt_top.ne))]
  rw [hcon_fn, setIntegral_const, smul_eq_mul, Measure.real_def, hvolD,
    ENNReal.toReal_ofReal (mul_nonneg hL Real.pi_pos.le), mul_comm]

/-- **Strict curvature-shift witness.** For `0 < R`, `0 < L`, and `0 < c < R`, the inward
normal-slab volume of the vertical cylinder sector is strictly less than the Euclidean flat-slab
product `L * π * R * c` by `(L * π / 2) * c ^ 2`. -/
theorem volumeReal_normalSlab_verticalCylinder_sector_lt {R L c : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hc0 : 0 < c) (hcR : c < R) :
    (volume (normalSlab
      (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0])
      {p : ℝ² | p 0 ∈ Set.Icc 0 L ∧ p 1 ∈ Set.Icc 0 Real.pi}
      (fun _ ↦ 0) (fun _ ↦ c))).toReal < L * Real.pi * R * c := by
  rw [volumeReal_normalSlab_verticalCylinder_sector hR hL.le hc0.le hcR]
  have hpos : 0 < L * Real.pi * (c ^ 2 / 2) := by positivity [Real.pi_pos]
  linarith

end Witnesses

end ParametricSurface

end
