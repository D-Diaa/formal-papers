module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Analysis.Contour.Winding.RealIntegral.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import PaperLib.Geometry.Sphere.Triangle

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Scale
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Spherical Pullback Density, Punctured-Sphere Primitive, and Homotopy Invariance

This module develops the differential-form and integral calculus of the spherical area pullback
density for maps into the unit $2$-sphere $S^2 \subset \mathbb{R}^3$, together with its
orientation-preserving change-of-variables law, punctured-sphere $1$-form primitive, Stokes and
winding-number reductions on closed discs and annuli, half-plane alignment winding lemma, and
smooth deformation invariance.
-/

public section

open Matrix MeasureTheory Metric Set WithLp
open scoped ContDiff Manifold Real RealInnerProductSpace Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

namespace PaperLib.EuclideanSpace

open _root_.EuclideanSpace

/-! ### 1. Canonical spherical pullback density and `SO(3)` invariance -/

/-- Canonical spherical area pullback density `tripleProd (v p) (∂₀ v p) (∂₁ v p)`. -/
@[expose] noncomputable def sphereAreaPullback
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  tripleProd (v p) (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1))

/-- Definitional unfolding of `PaperLib.EuclideanSpace.sphereAreaPullback`. -/
theorem sphereAreaPullback_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : sphereAreaPullback v p = tripleProd (v p)
      (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := rfl

/-- Determinant expression for `PaperLib.EuclideanSpace.sphereAreaPullback`. -/
theorem sphereAreaPullback_eq_det (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : sphereAreaPullback v p = Matrix.det (Matrix.of ![ofLp (v p),
      ofLp (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0)),
      ofLp (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1))]) := tripleProd_eq_det _ _ _

private lemma volumeForm_basisFun_eq_tripleProd (u v w : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm ![u, v, w] =
      tripleProd u v w := by
  let ob := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [ob.toBasis.orientation.volumeForm_robust ob rfl, ob.toBasis.det_apply,
    tripleProd_eq_det, ← Matrix.det_transpose]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [ob, Module.Basis.toMatrix_apply]

private lemma volumeForm_basisFun_apply (f : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm f =
      tripleProd (f 0) (f 1) (f 2) := by
  have hf : f = ![f 0, f 1, f 2] := funext fun i ↦ by fin_cases i <;> rfl
  conv_lhs => rw [hf, volumeForm_basisFun_eq_tripleProd]

private lemma mdifferentiableAt_sphere_iff_coe
    (v : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) v p ↔
      DifferentiableAt ℝ (fun q ↦ (v q : EuclideanSpace ℝ (Fin 3))) p := by
  refine ⟨fun hv ↦ (((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero).comp p
    hv).differentiableAt, fun hcoe ↦ ?_⟩
  refine (mdifferentiableAt_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I' := 𝓡 2) v p).2
    ⟨hcoe.continuousAt.codRestrict (fun q ↦ (v q).2), ?_⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-v p))).repr
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ U (stereoToFun (-(v p) : EuclideanSpace ℝ (Fin 3)) x)
  have hmem : (v p : EuclideanSpace ℝ (Fin 3)) ∈
      {x : EuclideanSpace ℝ (Fin 3) | innerSL ℝ (-(v p) : EuclideanSpace ℝ (Fin 3)) x ≠ 1} := by
    simp only [Set.mem_ofPred_eq, innerSL_apply_apply, inner_neg_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v p), one_pow]; norm_num
  have hg : DifferentiableAt ℝ g (v p : EuclideanSpace ℝ (Fin 3)) :=
    U.toContinuousLinearEquiv.differentiableAt.comp _
      (((contDiffOn_stereoToFun (n := 1)).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_ne_fun (innerSL ℝ (-(v p) : EuclideanSpace ℝ (Fin 3))).continuous
          continuous_const).mem_nhds hmem))
  convert (hg.comp p hcoe).differentiableWithinAt using 1
  · funext x; simp only [g, writtenInExtChartAt, extChartAt, chartAt, ChartedSpace.chartAt,
      stereographic']; rfl
  · simp

end PaperLib.EuclideanSpace

namespace PaperLib.Orientation

/-- Pointwise equivalence between the pullback of `Orientation.sphereVolumeForm` along a map
`v : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and
`PaperLib.EuclideanSpace.sphereAreaPullback`. -/
theorem mpullback_sphereVolumeForm_apply
    (v : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) v
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereVolumeForm.1 p
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] =
      EuclideanSpace.sphereAreaPullback (fun q ↦ (v q : EuclideanSpace ℝ (Fin 3))) p := by
  by_cases hv : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) v p
  · have hcomp := (mfderiv_comp p ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
      hv).symm.trans mfderiv_eq_fderiv
    rw [TauCeti.mpullback_apply, Orientation.sphereVolumeForm_apply,
      EuclideanSpace.volumeForm_basisFun_apply, EuclideanSpace.sphereAreaPullback_def]
    exact congrArg₂ (EuclideanSpace.tripleProd (v p : EuclideanSpace ℝ (Fin 3)))
      (DFunLike.congr_fun hcomp _) (DFunLike.congr_fun hcomp _)
  · have hcoe := mt (EuclideanSpace.mdifferentiableAt_sphere_iff_coe v p).2 hv
    rw [TauCeti.mpullback_apply, mfderiv_zero_of_not_mdifferentiableAt hv,
      Orientation.sphereVolumeForm_apply, EuclideanSpace.sphereAreaPullback_def,
      fderiv_zero_of_not_differentiableAt hcoe]
    simp only [zero_apply, map_zero, EuclideanSpace.tripleProd_def, EuclideanSpace.cross_self,
      inner_zero_right]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm.map_coord_zero 1 rfl

/-- Smooth-form version of `PaperLib.Orientation.mpullback_sphereVolumeForm_apply`. -/
theorem smoothForm_mpullback_sphereVolumeForm_apply
    {v : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ v) (p : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.SmoothForm.mpullback v hv
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereVolumeForm).1 p
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] =
      EuclideanSpace.sphereAreaPullback (fun q ↦ (v q : EuclideanSpace ℝ (Fin 3))) p := by
  rw [TauCeti.SmoothForm.coe_mpullback]; exact Orientation.mpullback_sphereVolumeForm_apply v p

end PaperLib.Orientation

namespace PaperLib.EuclideanSpace

open _root_.EuclideanSpace

private lemma tripleProd_map_linearMap
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    tripleProd (T x) (T y) (T z) = LinearMap.det T * tripleProd x y z := by
  let ob := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcomp : ![T x, T y, T z] = T ∘ ![x, y, z] := by ext i; fin_cases i <;> rfl
  rw [← volumeForm_basisFun_eq_tripleProd, ← volumeForm_basisFun_eq_tripleProd,
    Orientation.volumeForm_robust _ ob rfl, hcomp]
  change (ob.toBasis.det.compLinearMap T) ![x, y, z] = LinearMap.det T * ob.toBasis.det ![x, y, z]
  rw [(ob.toBasis.det.compLinearMap T).eq_smul_basis_det ob.toBasis, smul_apply, smul_eq_mul]
  congr 1; rw [AlternatingMap.compLinearMap_apply, ob.toBasis.det_apply,
    ← LinearMap.det_toMatrix ob.toBasis]
  congr 1; ext i j; simp [ob, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]

/-- Invariance of `PaperLib.EuclideanSpace.sphereAreaPullback` under `SO(3)` (`det T = 1`). -/
theorem sphereAreaPullback_orthogonal
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hdet : LinearMap.det T.toLinearMap = 1)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)) :
    sphereAreaPullback (T ∘ v) p = sphereAreaPullback v p := by
  have hd (e : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (T ∘ v) p e = T (fderiv ℝ v p e) := by
    change fderiv ℝ (T.toContinuousLinearEquiv ∘ v) p e =
      T.toContinuousLinearEquiv (fderiv ℝ v p e)
    rw [T.toContinuousLinearEquiv.comp_fderiv]; rfl
  rw [sphereAreaPullback_def, sphereAreaPullback_def, Function.comp_apply, hd, hd]
  change tripleProd (T.toLinearMap (v p)) (T.toLinearMap (fderiv ℝ v p _))
    (T.toLinearMap (fderiv ℝ v p _)) = _
  rw [tripleProd_map_linearMap, hdet, one_mul]

private noncomputable def negXYIsometry :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2 ![-(u 0), -(u 1), u 2]
  invFun u := WithLp.toLp 2 ![-(u 0), -(u 1), u 2]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, dotProduct,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]; dsimp [ofLp]; ring

private lemma det_negXYIsometry : LinearMap.det negXYIsometry.toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, negXYIsometry, b]

/-- Invariance of `PaperLib.EuclideanSpace.sphereAreaPullback` under `(x, y, z) ↦ (-x, -y, z)`. -/
theorem sphereAreaPullback_neg_xy (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    sphereAreaPullback (fun q ↦ WithLp.toLp 2 ![-(v q 0), -(v q 1), v q 2]) p =
      sphereAreaPullback v p :=
  sphereAreaPullback_orthogonal negXYIsometry det_negXYIsometry v p

/-! ### 2. Explicit punctured-sphere 1-form primitive -/

/-- Punctured-sphere $1$-form $\alpha_\sigma(u)(w) = (u_0 w_1 - u_1 w_0)/(1 + \sigma u_2)$. -/
@[expose] noncomputable def puncturedSphereForm (σ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
  (1 + σ * u 2)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ 0
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) -
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0)) u)

/-- Evaluation of `PaperLib.EuclideanSpace.puncturedSphereForm` on a single tangent vector. -/
@[simp, grind =]
theorem puncturedSphereForm_apply (σ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (w : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    puncturedSphereForm σ u w = (u 0 * w 0 1 - u 1 * w 0 0) / (1 + σ * u 2) := by
  simp [puncturedSphereForm, inv_mul_eq_div]

/-- Smoothness of `PaperLib.EuclideanSpace.puncturedSphereForm` away from `1 + σ * u 2 = 0`. -/
theorem contDiffAt_puncturedSphereForm {n : ℕ∞ω} (σ : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : 1 + σ * u 2 ≠ 0) :
    ContDiffAt ℝ n (puncturedSphereForm σ) u := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  have hden : ContDiffAt ℝ ω (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 + σ * x 2)⁻¹) u :=
    ((contDiff_const.add (contDiff_const.mul p2.contDiff)).contDiffAt).inv hu
  let L : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  exact (hden.smul (L.comp (p0.smulRight p1 - p1.smulRight p0)).contDiff.contDiffAt).of_le le_top

/-- `PaperLib.EuclideanSpace.puncturedSphereForm` vanishes at the pole `σ • single 2 1`. -/
@[simp]
theorem puncturedSphereForm_pole (σ : ℝ) :
    puncturedSphereForm σ (σ • EuclideanSpace.single 2 (1 : ℝ)) = 0 := by ext w; simp

/-- Equatorial (`u 2 = 0`) formula for `PaperLib.EuclideanSpace.puncturedSphereForm`. -/
theorem puncturedSphereForm_equator (σ : ℝ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u 2 = 0) (w : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    puncturedSphereForm σ u w = u 0 * w 0 1 - u 1 * w 0 0 := by simp [hu]

private lemma fderiv_puncturedSphereForm_apply_const (σ : ℝ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : 1 + σ * u 2 ≠ 0) (w a : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun x ↦ puncturedSphereForm σ x (fun _ ↦ w)) u a =
      ((a 0 * w 1 - a 1 * w 0) * (1 + σ * u 2) -
        (u 0 * w 1 - u 1 * w 0) * (σ * a 2)) / (1 + σ * u 2) ^ 2 := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  have hnum :=
    ((p0.hasFDerivAt (x := u)).mul_const (w 1)).sub ((p1.hasFDerivAt (x := u)).mul_const (w 0))
  have hden := (hasFDerivAt_const (1 : ℝ) u).add ((p2.hasFDerivAt (x := u)).const_mul σ)
  have hprod := hnum.mul ((hasFDerivAt_inv
    (by simpa [p2] using hu : (1 : ℝ) + σ * p2 u ≠ 0)).comp u hden)
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ puncturedSphereForm σ x (fun _ ↦ w)) =
      ((fun y ↦ p0 y * w 1) - (fun y ↦ p1 y * w 0)) *
        (fun x ↦ x⁻¹) ∘ ((fun _ ↦ (1 : ℝ)) + (fun y ↦ σ * p2 y)) := by
    ext x; simp [p0, p1, p2, div_eq_mul_inv]
  rw [heq, hprod.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, zero_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Function.comp_apply, Pi.sub_apply, Pi.add_apply, PiLp.proj_apply, p0, p1, p2]
  field_simp; ring

private lemma extDeriv_puncturedSphereForm_apply (σ : ℝ) {u a b : EuclideanSpace ℝ (Fin 3)}
    (hnorm : ‖u‖ = 1) (ha : ⟪u, a⟫ = 0) (hb : ⟪u, b⟫ = 0)
    (hσ : σ ^ 2 = 1) (hu : 1 + σ * u 2 ≠ 0) :
    extDeriv (puncturedSphereForm σ) u ![a, b] = σ * tripleProd u a b := by
  have hd := (contDiffAt_puncturedSphereForm (n := 1) σ hu).differentiableAt one_ne_zero
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hd a b,
    fderiv_puncturedSphereForm_apply_const σ hu b a,
    fderiv_puncturedSphereForm_apply_const σ hu a b]
  have hn : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hnorm; rw [← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three] at h
    linarith
  have ha' : u 0 * a 0 + u 1 * a 1 + u 2 * a 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three] at ha; linarith
  have hb' : u 0 * b 0 + u 1 * b 1 + u 2 * b 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three] at hb; linarith
  have ht : tripleProd u a b = u 0 * (a 1 * b 2 - a 2 * b 1) + u 1 * (a 2 * b 0 - a 0 * b 2) +
      u 2 * (a 0 * b 1 - a 1 * b 0) := by
    rw [tripleProd_eq_det, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [ht]; rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simp only [one_mul] at hu ⊢; have hu2_ne : (1 + u 2) ^ 2 ≠ 0 := pow_ne_zero 2 hu; field_simp
    linear_combination (2 + u 2) * (u 0 * b 1 - u 1 * b 0) * ha' -
      (2 + u 2) * (u 0 * a 1 - u 1 * a 0) * hb' - (2 + u 2) * (a 0 * b 1 - a 1 * b 0) * hn
  · simp only [neg_one_mul] at hu ⊢; rw [← sub_eq_add_neg] at hu
    have hu2_ne : (1 - u 2) ^ 2 ≠ 0 := pow_ne_zero 2 hu; rw [← sub_eq_add_neg]; field_simp
    linear_combination (2 - u 2) * (u 0 * b 1 - u 1 * b 0) * ha' -
      (2 - u 2) * (u 0 * a 1 - u 1 * a 0) * hb' - (2 - u 2) * (a 0 * b 1 - a 1 * b 0) * hn

private lemma inner_fderiv_eq_zero_of_norm_eq_one {E' E : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E' → E} {p : E'}
    (hv : DifferentiableAt ℝ v p) (hnorm : ∀ᶠ q in 𝓝 p, ‖v q‖ = 1) (e : E') :
    ⟪v p, fderiv ℝ v p e⟫ = 0 := by
  have hd : HasFDerivAt (fun q ↦ ⟪v q, v q⟫) (0 : E' →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq
      (hnorm.mono fun q hq ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hq, one_pow])
  have h0 := congrArg (fun L : E' →L[ℝ] ℝ ↦ L e)
    (hd.unique (hv.hasFDerivAt.inner ℝ hv.hasFDerivAt))
  simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at h0
  rw [real_inner_comm] at h0; rw [real_inner_comm]; linarith

/-- Exterior derivative of `v^* (puncturedSphereForm σ)` under `∀ᶠ q in 𝓝 p, ‖v q‖ = 1`. -/
theorem extDeriv_pullback_puncturedSphereForm_eventually
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 2)} {σ : ℝ} (hv : ContDiffAt ℝ 2 v p)
    (hnorm : ∀ᶠ q in 𝓝 p, ‖v q‖ = 1) (hσ : σ ^ 2 = 1) (hp : 1 + σ * v p 2 ≠ 0) :
    extDeriv (fun q ↦ (puncturedSphereForm σ (v q)).compContinuousLinearMap (fderiv ℝ v q))
        p ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] =
      σ * sphereAreaPullback v p := by
  have hω := (contDiffAt_puncturedSphereForm (n := 1) σ hp).differentiableAt one_ne_zero
  have hpull := congrArg (fun A ↦ A ![EuclideanSpace.basisFun (Fin 2) ℝ 0,
    EuclideanSpace.basisFun (Fin 2) ℝ 1]) (extDeriv_pullback hω hv (by norm_num))
  have hvec : (fun i : Fin 2 ↦ fderiv ℝ v p (![EuclideanSpace.basisFun (Fin 2) ℝ 0,
      EuclideanSpace.basisFun (Fin 2) ℝ 1] i)) =
      ![fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by ext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hvec] at hpull
  have hv1 := hv.differentiableAt (by norm_num)
  rw [hpull, extDeriv_puncturedSphereForm_apply σ hnorm.self_of_nhds
    (inner_fderiv_eq_zero_of_norm_eq_one hv1 hnorm _)
    (inner_fderiv_eq_zero_of_norm_eq_one hv1 hnorm _) hσ hp, sphereAreaPullback_def]

/-- Exterior derivative of `v^* (puncturedSphereForm σ)` along a global unit-sphere map `v`. -/
theorem extDeriv_pullback_puncturedSphereForm
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 2)} {σ : ℝ} (hv : ContDiffAt ℝ 2 v p) (hnorm : ∀ q, ‖v q‖ = 1)
    (hσ : σ ^ 2 = 1) (hp : 1 + σ * v p 2 ≠ 0) :
    extDeriv (fun q ↦ (puncturedSphereForm σ (v q)).compContinuousLinearMap (fderiv ℝ v q))
        p ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] =
      σ * sphereAreaPullback v p :=
  extDeriv_pullback_puncturedSphereForm_eventually hv (Filter.Eventually.of_forall hnorm) hσ hp

/-! ### 3. Diffeomorphism change of variables for `sphereAreaPullback` -/

private lemma tripleProd_comp_linearMap_fin2
    (u : EuclideanSpace ℝ (Fin 3)) (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    tripleProd u (A (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)))
      (A (L (EuclideanSpace.basisFun (Fin 2) ℝ 1))) =
    LinearMap.det L * tripleProd u (A (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hexp (x : EuclideanSpace ℝ (Fin 2)) : x = x 0 • b 0 + x 1 • b 1 := by
    ext i; fin_cases i <;> simp [b]
  have hdet : LinearMap.det L = L (b 0) 0 * L (b 1) 1 - L (b 0) 1 * L (b 1) 0 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]; simp [LinearMap.toMatrix_apply, b]; ring
  change tripleProd u (A (L (b 0))) (A (L (b 1))) =
    LinearMap.det L * tripleProd u (A (b 0)) (A (b 1))
  rw [hexp (L (b 0)), hexp (L (b 1)), map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    hdet, tripleProd_eq_det, tripleProd_eq_det, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ofLp_add, ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Chain-rule transformation of `PaperLib.EuclideanSpace.sphereAreaPullback` under `φ`. -/
theorem sphereAreaPullback_comp {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {q : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v (φ q)) (hφ : DifferentiableAt ℝ φ q) :
    sphereAreaPullback (v ∘ φ) q =
      LinearMap.det (fderiv ℝ φ q).toLinearMap * sphereAreaPullback v (φ q) := by
  rw [sphereAreaPullback_def, sphereAreaPullback_def, Function.comp_apply, fderiv_comp q hv hφ]
  exact tripleProd_comp_linearMap_fin2 (v (φ q)) (fderiv ℝ v (φ q)).toLinearMap
    (fderiv ℝ φ q).toLinearMap

/-- Orientation-preserving change of variables for `PaperLib.EuclideanSpace.sphereAreaPullback`. -/
theorem integral_sphereAreaPullback_image_of_det_pos
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ q ∈ s, DifferentiableAt ℝ φ q)
    (hv : ∀ q ∈ s, DifferentiableAt ℝ v (φ q))
    (hdet : ∀ q ∈ s, 0 ≤ LinearMap.det (fderiv ℝ φ q).toLinearMap) :
    (∫ p in φ '' s, sphereAreaPullback v p) = ∫ q in s, sphereAreaPullback (v ∘ φ) q := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun q hq ↦ (hφ q hq).hasFDerivAt.hasFDerivWithinAt) hinj (sphereAreaPullback v)]
  refine setIntegral_congr_fun hs fun q hq ↦ ?_
  change |(LinearMap.det (fderiv ℝ φ q).toLinearMap)| • sphereAreaPullback v (φ q) = _
  rw [abs_of_nonneg (hdet q hq), smul_eq_mul, ← sphereAreaPullback_comp (hv q hq) (hφ q hq)]

/-! ### 4. Complex planar identification, Stokes reductions, and winding numbers -/

/-- Canonical $\mathbb{R}$-linear isometric equivalence between `EuclideanSpace ℝ (Fin 2)` and
`ℂ`, sending `p` to `(p 0 : ℂ) + (p 1 : ℂ) * Complex.I`. -/
@[expose] noncomputable def equivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun p := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  map_add' p q := by simp only [PiLp.add_apply, Complex.ofReal_add]; ring
  map_smul' r p := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul,
      RingHom.id_apply]; ring
  norm_map' p := by
    dsimp only
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two]; simp

/-- Explicit evaluation of `PaperLib.EuclideanSpace.equivComplex`. -/
theorem equivComplex_apply (p : EuclideanSpace ℝ (Fin 2)) :
    equivComplex p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := rfl

/-- Real part of `PaperLib.EuclideanSpace.equivComplex p`. -/
@[simp, grind =] theorem equivComplex_re (p : EuclideanSpace ℝ (Fin 2)) :
    (equivComplex p).re = p 0 := by simp [equivComplex_apply]

/-- Imaginary part of `PaperLib.EuclideanSpace.equivComplex p`. -/
@[simp, grind =] theorem equivComplex_im (p : EuclideanSpace ℝ (Fin 2)) :
    (equivComplex p).im = p 1 := by simp [equivComplex_apply]

/-- Explicit formula for `PaperLib.EuclideanSpace.equivComplex.symm`. -/
theorem equivComplex_symm_apply (z : ℂ) : equivComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := rfl

/-- Zeroth coordinate of `PaperLib.EuclideanSpace.equivComplex.symm z`. -/
@[simp, grind =] theorem equivComplex_symm_apply_zero (z : ℂ) :
    equivComplex.symm z 0 = z.re := rfl

/-- First coordinate of `PaperLib.EuclideanSpace.equivComplex.symm z`. -/
@[simp, grind =] theorem equivComplex_symm_apply_one (z : ℂ) : equivComplex.symm z 1 = z.im := rfl

/-- `PaperLib.EuclideanSpace.equivComplex` preserves Lebesgue volume. -/
theorem measurePreserving_equivComplex : MeasurePreserving equivComplex volume volume :=
  equivComplex.measurePreserving

/-- Image of a closed ball under `PaperLib.EuclideanSpace.equivComplex`. -/
theorem image_equivComplex_closedBall (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    equivComplex '' Metric.closedBall p₀ r = Metric.closedBall (equivComplex p₀) r :=
  equivComplex.toIsometryEquiv.image_closedBall p₀ r

/-- Image of a sphere under `PaperLib.EuclideanSpace.equivComplex`. -/
theorem image_equivComplex_sphere (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    equivComplex '' Metric.sphere p₀ r = Metric.sphere (equivComplex p₀) r :=
  equivComplex.toIsometryEquiv.image_sphere p₀ r

/-- Image of a closed annulus under `PaperLib.EuclideanSpace.equivComplex`. -/
theorem image_equivComplex_annulus (p₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    equivComplex '' {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂} =
      {z : ℂ | r₁ ≤ ‖z - equivComplex p₀‖ ∧ ‖z - equivComplex p₀‖ ≤ r₂} := by
  ext z; refine ⟨?_, fun hz ↦ ⟨equivComplex.symm z, ?_, equivComplex.apply_symm_apply z⟩⟩
  · rintro ⟨p, hp, rfl⟩; simpa only [Set.mem_ofPred_eq, ← map_sub, equivComplex.norm_map] using hp
  · have hn : ‖equivComplex.symm z - p₀‖ = ‖z - equivComplex p₀‖ := by
      rw [← equivComplex.norm_map, map_sub, equivComplex.apply_symm_apply]
    simpa only [Set.mem_ofPred_eq, hn] using hz

/-- Counterclockwise parametrization `p₀ + r (cos θ, sin θ)` of `Metric.sphere p₀ r`. -/
@[expose] noncomputable def circlePt (p₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) := equivComplex.symm (circleMap (equivComplex p₀) r θ)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.circlePt`. -/
theorem circlePt_def (p₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    circlePt p₀ r θ = equivComplex.symm (circleMap (equivComplex p₀) r θ) := rfl

/-- `PaperLib.EuclideanSpace.equivComplex` intertwines `PaperLib.EuclideanSpace.circlePt` with
`circleMap`. -/
@[simp, grind =] theorem equivComplex_circlePt (p₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    equivComplex (circlePt p₀ r θ) = circleMap (equivComplex p₀) r θ :=
  equivComplex.apply_symm_apply _

/-- Coordinate formula for `PaperLib.EuclideanSpace.circlePt`. -/
theorem circlePt_eq (p₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    circlePt p₀ r θ = p₀ + r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  ext i; fin_cases i <;> simp [circlePt_def, circleMap, Complex.exp_mul_I,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- At zero radius, `PaperLib.EuclideanSpace.circlePt` collapses to its center `p₀`. -/
@[simp] theorem circlePt_zero_radius (p₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    circlePt p₀ 0 θ = p₀ := by simp [circlePt_def]

/-- $2\pi$-periodicity of `PaperLib.EuclideanSpace.circlePt`. -/
theorem circlePt_periodic (p₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    circlePt p₀ r (θ + 2 * Real.pi) = circlePt p₀ r θ := by
  rw [circlePt_def, circlePt_def, periodic_circleMap]

/-- Closure of `PaperLib.EuclideanSpace.circlePt` at `-π` and `π`. -/
theorem circlePt_neg_pi_eq_pi (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circlePt p₀ r (-Real.pi) = circlePt p₀ r Real.pi := by
  have h := circlePt_periodic p₀ r (-Real.pi); ring_nf at h; exact h.symm

/-- For `0 ≤ r`, `PaperLib.EuclideanSpace.circlePt p₀ r θ` lies on `Metric.sphere p₀ r`. -/
theorem circlePt_mem_sphere (p₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    circlePt p₀ r θ ∈ Metric.sphere p₀ r := by
  rw [Metric.mem_sphere, dist_eq_norm, ← equivComplex.norm_map, map_sub, equivComplex_circlePt,
    ← dist_eq_norm]
  exact Metric.mem_sphere.mp (circleMap_mem_sphere (equivComplex p₀) hr θ)

/-- Smoothness of `PaperLib.EuclideanSpace.circlePt p₀ r`. -/
theorem contDiff_circlePt {n : ℕ∞ω} (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ContDiff ℝ n (circlePt p₀ r) :=
  equivComplex.symm.contDiff.comp (contDiff_circleMap (equivComplex p₀) r)

private noncomputable def projXYComplexCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).smulRight Complex.I

private lemma projXYComplexCLM_apply (u : EuclideanSpace ℝ (Fin 3)) :
    projXYComplexCLM u = equivComplex (WithLp.toLp 2 ![u 0, u 1]) := by
  simp [projXYComplexCLM, equivComplex_apply]

private lemma projXYComplexCLM_re (u : EuclideanSpace ℝ (Fin 3)) :
    (projXYComplexCLM u).re = u 0 := by simp [projXYComplexCLM]

private lemma projXYComplexCLM_im (u : EuclideanSpace ℝ (Fin 3)) :
    (projXYComplexCLM u).im = u 1 := by simp [projXYComplexCLM]

private lemma mem_annulus_of_mem_sphere_left {p₀ p : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (hp : p ∈ Metric.sphere p₀ r₁) :
    p ∈ {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂} := by
  have hs := Metric.mem_sphere.mp hp; rw [dist_eq_norm] at hs; exact ⟨hs.symm.le, hs.le.trans hr⟩

private lemma mem_annulus_of_mem_sphere_right {p₀ p : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (hp : p ∈ Metric.sphere p₀ r₂) :
    p ∈ {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂} := by
  have hs := Metric.mem_sphere.mp hp; rw [dist_eq_norm] at hs; exact ⟨hr.trans hs.symm.le, hs.le⟩

/-- **Stokes boundary-integral formula on a closed annulus** for
`PaperLib.EuclideanSpace.sphereAreaPullback` in terms of
`PaperLib.EuclideanSpace.puncturedSphereForm`. -/
theorem integral_sphereAreaPullback_annulus_boundary
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ σ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂}, ‖v p‖ = 1)
    (hp : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      1 + σ * v p 2 ≠ 0) :
    (∫ p in {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
        sphereAreaPullback v p) =
      σ * ((∫ θ in -Real.pi..Real.pi, puncturedSphereForm σ (v (circlePt p₀ r₂ θ))
            (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ r₂ s)) θ)) -
        ∫ θ in -Real.pi..Real.pi, puncturedSphereForm σ (v (circlePt p₀ r₁ θ))
            (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ r₁ s)) θ)) := by
  let z₀ : ℂ := equivComplex p₀
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    equivComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂}
  let Sℂ : Set ℂ := {z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}
  let η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q ↦ (puncturedSphereForm σ (v q)).compContinuousLinearMap (fderiv ℝ v q)
  let α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦ (η (A z)).compContinuousLinearMap A
  have hAnorm (z : ℂ) : ‖A z - p₀‖ = ‖z - z₀‖ := by
    rw [← equivComplex.norm_map, map_sub]; simp [A, z₀]
  have hAS {z : ℂ} (hz : z ∈ Sℂ) : A z ∈ S := by
    simpa only [S, Sℂ, Set.mem_ofPred_eq, hAnorm] using hz
  have hη {p : EuclideanSpace ℝ (Fin 2)} (hpS : p ∈ S) : ContDiffAt ℝ 1 η p :=
    (hv p hpS).differentialForm_pullback (contDiffAt_puncturedSphereForm (n := 1) σ (hp p hpS))
  have hα (z : ℂ) (hz : z ∈ Sℂ) : ContDiffAt ℝ 1 α z :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin 1)
      A).contDiff.contDiffAt.comp z ((hη (hAS hz)).comp z A.contDiff.contDiffAt)
  have hstokes := TauCeti.integral_extDeriv_annulus z₀ hr₁ hr hα
  have hcircle {r : ℝ} (hrS : ∀ θ, circlePt p₀ r θ ∈ S) :
      (∫ θ in -Real.pi..Real.pi, α (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * Complex.I)) =
        ∫ θ in -Real.pi..Real.pi, puncturedSphereForm σ (v (circlePt p₀ r θ))
          (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ r s)) θ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      have hd : deriv (fun s ↦ v (circlePt p₀ r s)) θ =
          fderiv ℝ v (circlePt p₀ r θ) (A (circleMap 0 r θ * Complex.I)) :=
        (((hv _ (hrS θ)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
          (A.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap z₀ r θ))).deriv
      simp [α, η, hd, ContinuousAlternatingMap.compContinuousLinearMap_apply]; rfl
  rw [hcircle fun θ ↦
      mem_annulus_of_mem_sphere_right hr (circlePt_mem_sphere p₀ (hr₁.trans hr) θ),
    hcircle fun θ ↦ mem_annulus_of_mem_sphere_left hr (circlePt_mem_sphere p₀ hr₁ θ)] at hstokes
  have hSℂ_meas : MeasurableSet Sℂ := by
    have hn : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
    exact (isClosed_le continuous_const hn).measurableSet.inter
      (isClosed_le hn continuous_const).measurableSet
  have hae : ∀ᵐ z ∂volume.restrict Sℂ,
      extDeriv α z ![1, Complex.I] = σ * sphereAreaPullback v (equivComplex.symm z) := by
    rw [ae_restrict_iff' hSℂ_meas]
    filter_upwards [compl_mem_ae_iff.mpr (measure_union_null (Measure.addHaar_sphere volume z₀ r₁)
      (Measure.addHaar_sphere volume z₀ r₂))] with z hz_not_sph hzS
    have hlt1 : r₁ < ‖z - z₀‖ := lt_of_le_of_ne hzS.1 fun heq ↦
      hz_not_sph (Or.inl (by rw [Metric.mem_sphere, dist_eq_norm, heq]))
    have hlt2 : ‖z - z₀‖ < r₂ := lt_of_le_of_ne hzS.2 fun heq ↦
      hz_not_sph (Or.inr (by rw [Metric.mem_sphere, dist_eq_norm, heq]))
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | r₁ < ‖q - p₀‖ ∧ ‖q - p₀‖ < r₂} := by
      have hn : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - p₀‖) := by fun_prop
      exact (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
    have hnorm_nhds : ∀ᶠ q in 𝓝 (A z), ‖v q‖ = 1 := by
      filter_upwards [hopen.mem_nhds ⟨(hAnorm z) ▸ hlt1, (hAnorm z) ▸ hlt2⟩] with q hq
      exact hnorm q ⟨hq.1.le, hq.2.le⟩
    have hpull := congrArg (fun M ↦ M ![(1 : ℂ), Complex.I])
      (A.extDeriv_pullback (x := z) ((hη (hAS hzS)).differentiableAt one_ne_zero))
    have hvec : (A ∘ ![(1 : ℂ), Complex.I]) =
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hvec] at hpull
    exact hpull.trans (extDeriv_pullback_puncturedSphereForm_eventually (hv (A z) (hAS hzS))
      hnorm_nhds hσ (hp (A z) (hAS hzS)))
  have hlhs :
      (∫ z in Sℂ, extDeriv α z ![1, Complex.I]) = σ * ∫ p in S, sphereAreaPullback v p := by
    rw [integral_congr_ae hae]; change (∫ z in {z | r₁ ≤ ‖z - equivComplex p₀‖ ∧
      ‖z - equivComplex p₀‖ ≤ r₂}, _) = _
    rw [← image_equivComplex_annulus p₀ r₁ r₂,
      MeasurePreserving.setIntegral_image_emb equivComplex.measurePreserving
        equivComplex.toHomeomorph.measurableEmbedding
        (fun z ↦ σ * sphereAreaPullback v (equivComplex.symm z)) S]
    simp only [LinearIsometryEquiv.symm_apply_apply, integral_const_mul]
  rw [hlhs] at hstokes
  linear_combination -hσ * (∫ p in S, sphereAreaPullback v p) + σ * hstokes

/-- **Stokes boundary-integral formula on a closed disc** for
`PaperLib.EuclideanSpace.sphereAreaPullback` in terms of
`PaperLib.EuclideanSpace.puncturedSphereForm`. -/
theorem integral_sphereAreaPullback_closedBall_boundary
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r σ : ℝ} (hr : 0 ≤ r) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ Metric.closedBall p₀ r, ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ Metric.closedBall p₀ r, ‖v p‖ = 1)
    (hp : ∀ p ∈ Metric.closedBall p₀ r, 1 + σ * v p 2 ≠ 0) :
    (∫ p in Metric.closedBall p₀ r, sphereAreaPullback v p) =
      σ * ∫ θ in -Real.pi..Real.pi, puncturedSphereForm σ (v (circlePt p₀ r θ))
        (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ r s)) θ) := by
  have hset : {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r} =
      Metric.closedBall p₀ r := by ext p; simp [Metric.mem_closedBall, dist_eq_norm]
  have h := integral_sphereAreaPullback_annulus_boundary le_rfl hr hσ
    (hset.symm ▸ hv) (hset.symm ▸ hnorm) (hset.symm ▸ hp)
  have hzero : (fun θ : ℝ ↦ puncturedSphereForm σ (v (circlePt p₀ 0 θ))
      (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ 0 s)) θ)) = fun _ ↦ 0 := funext fun θ ↦ by
    simp only [circlePt_zero_radius, deriv_const]
    exact (puncturedSphereForm σ (v p₀)).map_coord_zero 0 rfl
  rwa [hset, hzero, intervalIntegral.integral_zero, sub_zero] at h

private lemma circle_integral_puncturedSphereForm_of_const
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {u₀ : EuclideanSpace ℝ (Fin 3)} {r σ : ℝ}
    (hr : 0 ≤ r) (hc : ∀ p ∈ Metric.sphere p₀ r, v p = u₀) :
    (∫ θ in -Real.pi..Real.pi, puncturedSphereForm σ (v (circlePt p₀ r θ))
      (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ r s)) θ)) = 0 := by
  have hconst : (fun s : ℝ ↦ v (circlePt p₀ r s)) = fun _ ↦ u₀ :=
    funext fun s ↦ hc _ (circlePt_mem_sphere p₀ hr s)
  have hzero : (fun θ : ℝ ↦ puncturedSphereForm σ (v (circlePt p₀ r θ))
      (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ r s)) θ)) = fun _ ↦ 0 := funext fun θ ↦ by
    rw [hconst, deriv_const]
    exact (puncturedSphereForm σ (v (circlePt p₀ r θ))).map_coord_zero 0 rfl
  rw [hzero, intervalIntegral.integral_zero]

private lemma circle_integral_puncturedSphereForm_eq_windingNumber
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r σ c : ℝ} (hr : 0 ≤ r) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ Metric.sphere p₀ r, ContDiffAt ℝ 1 v p)
    (hnorm : ∀ p ∈ Metric.sphere p₀ r, ‖v p‖ = 1)
    (hp : ∀ p ∈ Metric.sphere p₀ r, 1 + σ * v p 2 ≠ 0)
    (hc : ∀ p ∈ Metric.sphere p₀ r, v p 2 = c) :
    (∫ θ in -Real.pi..Real.pi, puncturedSphereForm σ (v (circlePt p₀ r θ))
        (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ r s)) θ)) =
      2 * Real.pi * (1 - σ * c) * (TauCeti.Contour.windingNumber
        (fun θ ↦ equivComplex (WithLp.toLp 2 ![v (circlePt p₀ r θ) 0, v (circlePt p₀ r θ) 1]))
        (-Real.pi) Real.pi 0).re := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [circle_integral_puncturedSphereForm_of_const le_rfl (u₀ := v p₀) fun p hp0 ↦ by
      rw [Metric.sphere_zero, Set.mem_singleton_iff] at hp0; rw [hp0]]
    simp [circlePt_zero_radius, TauCeti.Contour.windingNumber_const]
  have hmem (θ : ℝ) : circlePt p₀ r θ ∈ Metric.sphere p₀ r := circlePt_mem_sphere p₀ hr θ
  have hn_sq (θ : ℝ) : v (circlePt p₀ r θ) 0 ^ 2 + v (circlePt p₀ r θ) 1 ^ 2 = 1 - c ^ 2 := by
    have h1 := congrArg (· ^ 2) (hnorm _ (hmem θ))
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three, hc _ (hmem θ)] at h1; linarith
  by_cases h1c : 1 - σ * c = 0
  · rw [h1c, mul_zero, zero_mul]
    have hc2 : 1 - c ^ 2 = 0 := by linear_combination (1 + σ * c) * h1c + c ^ 2 * hσ
    have hzero : (fun θ : ℝ ↦ puncturedSphereForm σ (v (circlePt p₀ r θ))
        (fun _ ↦ deriv (fun s ↦ v (circlePt p₀ r s)) θ)) = fun _ ↦ 0 := funext fun θ ↦ by
      have hxy := hn_sq θ; rw [hc2] at hxy
      have hx0 : v (circlePt p₀ r θ) 0 = 0 := by nlinarith
      have hy0 : v (circlePt p₀ r θ) 1 = 0 := by nlinarith
      simp [hx0, hy0]
    rw [hzero, intervalIntegral.integral_zero]
  · have h1pc : 1 + σ * c ≠ 0 := by have h0 := hp _ (hmem 0); rwa [hc _ (hmem 0)] at h0
    have hfac : 1 - c ^ 2 = (1 - σ * c) * (1 + σ * c) := by linear_combination c ^ 2 * hσ
    have hc2_ne : 1 - c ^ 2 ≠ 0 := by rw [hfac]; exact mul_ne_zero h1c h1pc
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ v (circlePt p₀ r s)
    let γ : ℝ → ℂ := fun θ ↦ projXYComplexCLM (g θ)
    have hg : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.mpr fun θ ↦
      (hv _ (hmem θ)).comp θ (contDiff_circlePt p₀ r).contDiffAt
    have hγ : ContDiff ℝ 1 γ := projXYComplexCLM.contDiff.comp hg
    have hγ_eq : γ = fun θ ↦
        equivComplex (WithLp.toLp 2 ![v (circlePt p₀ r θ) 0, v (circlePt p₀ r θ) 1]) :=
      funext fun θ ↦ projXYComplexCLM_apply (g θ)
    have hnormSq (θ : ℝ) : Complex.normSq (γ θ) = 1 - c ^ 2 := by
      rw [Complex.normSq_apply, projXYComplexCLM_re, projXYComplexCLM_im]
      simpa [g, sq] using hn_sq θ
    have havoid : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, γ θ ≠ 0 := fun θ _ h0 ↦ by
      have hns := hnormSq θ; rw [h0, map_zero] at hns; exact hc2_ne hns.symm
    have hclosed : γ (-Real.pi) = γ Real.pi := by simp only [γ, g, circlePt_neg_pi_eq_pi]
    have hint : IntervalIntegrable (fun θ ↦ (γ θ - 0)⁻¹ * deriv γ θ) volume (-Real.pi) Real.pi :=
      TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuous.continuousOn havoid
        ((hγ.continuous_deriv le_rfl).intervalIntegrable _ _)
    have hwind := TauCeti.Contour.windingNumber_eq_real_integral_of_closed hclosed
      Set.countable_empty hγ.continuous.continuousOn
      (fun θ _ ↦ hγ.differentiable one_ne_zero θ) havoid hint
    have hre : (TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi 0).re =
        1 / (2 * Real.pi) * ∫ θ in -Real.pi..Real.pi,
          TauCeti.Contour.realWindingIntegrand (γ θ - 0) (deriv γ θ) := by
      rw [hwind, Complex.ofReal_re]
    have hpt (θ : ℝ) : puncturedSphereForm σ (g θ) (fun _ ↦ deriv g θ) =
        (1 - σ * c) * TauCeti.Contour.realWindingIntegrand (γ θ - 0) (deriv γ θ) := by
      have hdγ : deriv γ θ = projXYComplexCLM (deriv g θ) :=
        (projXYComplexCLM.hasFDerivAt.comp_hasDerivAt θ
          (hg.differentiable one_ne_zero θ).hasDerivAt).deriv
      rw [puncturedSphereForm_apply, hc _ (hmem θ), sub_zero,
        TauCeti.Contour.realWindingIntegrand_eq_div, hnormSq θ, hfac, hdγ,
        projXYComplexCLM_re, projXYComplexCLM_im, projXYComplexCLM_re, projXYComplexCLM_im]
      field_simp
    rw [← hγ_eq]
    have hint_eq : (∫ θ in -Real.pi..Real.pi, puncturedSphereForm σ (g θ) (fun _ ↦ deriv g θ)) =
        (1 - σ * c) * ∫ θ in -Real.pi..Real.pi,
          TauCeti.Contour.realWindingIntegrand (γ θ - 0) (deriv γ θ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ hpt θ
    change (∫ θ in -Real.pi..Real.pi, puncturedSphereForm σ (g θ) (fun _ ↦ deriv g θ)) = _
    rw [hint_eq, hre]; have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp

/-- **Stokes and winding-number reduction on a closed disc** when `v p 2 = c` on the boundary. -/
theorem integral_sphereAreaPullback_closedBall
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r σ c : ℝ} (hr : 0 ≤ r) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ Metric.closedBall p₀ r, ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ Metric.closedBall p₀ r, ‖v p‖ = 1)
    (hp : ∀ p ∈ Metric.closedBall p₀ r, 1 + σ * v p 2 ≠ 0)
    (hc : ∀ p ∈ Metric.sphere p₀ r, v p 2 = c) :
    (∫ p in Metric.closedBall p₀ r, sphereAreaPullback v p) =
      2 * Real.pi * σ * (1 - σ * c) * (TauCeti.Contour.windingNumber
        (fun θ ↦ equivComplex (WithLp.toLp 2 ![v (circlePt p₀ r θ) 0, v (circlePt p₀ r θ) 1]))
        (-Real.pi) Real.pi 0).re := by
  rw [integral_sphereAreaPullback_closedBall_boundary hr hσ hv hnorm hp,
    circle_integral_puncturedSphereForm_eq_windingNumber hr hσ
      (fun p hpS ↦ (hv p (Metric.sphere_subset_closedBall hpS)).of_le (by norm_num))
      (fun p hpS ↦ hnorm p (Metric.sphere_subset_closedBall hpS))
      (fun p hpS ↦ hp p (Metric.sphere_subset_closedBall hpS)) hc]; ring

/-- Equatorial (`c = 0`) specialization on a closed disc. -/
theorem integral_sphereAreaPullback_closedBall_equator
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r σ : ℝ} (hr : 0 ≤ r) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ Metric.closedBall p₀ r, ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ Metric.closedBall p₀ r, ‖v p‖ = 1)
    (hp : ∀ p ∈ Metric.closedBall p₀ r, 1 + σ * v p 2 ≠ 0)
    (heq : ∀ p ∈ Metric.sphere p₀ r, v p 2 = 0) :
    (∫ p in Metric.closedBall p₀ r, sphereAreaPullback v p) =
      2 * Real.pi * σ * (TauCeti.Contour.windingNumber
        (fun θ ↦ equivComplex (WithLp.toLp 2 ![v (circlePt p₀ r θ) 0, v (circlePt p₀ r θ) 1]))
        (-Real.pi) Real.pi 0).re := by
  simpa using integral_sphereAreaPullback_closedBall hr hσ hv hnorm hp heq

/-- Constant-boundary specialization on a closed disc: the disc integral vanishes. -/
theorem integral_sphereAreaPullback_closedBall_of_const_sphere
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {u₀ : EuclideanSpace ℝ (Fin 3)} {r σ : ℝ}
    (hr : 0 ≤ r) (hσ : σ ^ 2 = 1) (hv : ∀ p ∈ Metric.closedBall p₀ r, ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ Metric.closedBall p₀ r, ‖v p‖ = 1)
    (hp : ∀ p ∈ Metric.closedBall p₀ r, 1 + σ * v p 2 ≠ 0)
    (hc : ∀ p ∈ Metric.sphere p₀ r, v p = u₀) :
    (∫ p in Metric.closedBall p₀ r, sphereAreaPullback v p) = 0 := by
  rw [integral_sphereAreaPullback_closedBall_boundary hr hσ hv hnorm hp,
    circle_integral_puncturedSphereForm_of_const hr hc, mul_zero]

/-- **Stokes and winding-number reduction on a closed annulus** with latitudes `c₁`, `c₂`. -/
theorem integral_sphereAreaPullback_annulus_const_lat
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ σ c₁ c₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂}, ‖v p‖ = 1)
    (hp : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      1 + σ * v p 2 ≠ 0)
    (hc₁ : ∀ p ∈ Metric.sphere p₀ r₁, v p 2 = c₁) (hc₂ : ∀ p ∈ Metric.sphere p₀ r₂, v p 2 = c₂) :
    (∫ p in {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
        sphereAreaPullback v p) =
      2 * Real.pi * σ *
        ((1 - σ * c₂) * (TauCeti.Contour.windingNumber (fun θ ↦ equivComplex
            (WithLp.toLp 2 ![v (circlePt p₀ r₂ θ) 0, v (circlePt p₀ r₂ θ) 1]))
            (-Real.pi) Real.pi 0).re -
          (1 - σ * c₁) * (TauCeti.Contour.windingNumber (fun θ ↦ equivComplex
            (WithLp.toLp 2 ![v (circlePt p₀ r₁ θ) 0, v (circlePt p₀ r₁ θ) 1]))
            (-Real.pi) Real.pi 0).re) := by
  rw [integral_sphereAreaPullback_annulus_boundary hr₁ hr hσ hv hnorm hp,
    circle_integral_puncturedSphereForm_eq_windingNumber (hr₁.trans hr) hσ
      (fun p hpS ↦ (hv p (mem_annulus_of_mem_sphere_right hr hpS)).of_le (by norm_num))
      (fun p hpS ↦ hnorm p (mem_annulus_of_mem_sphere_right hr hpS))
      (fun p hpS ↦ hp p (mem_annulus_of_mem_sphere_right hr hpS)) hc₂,
    circle_integral_puncturedSphereForm_eq_windingNumber hr₁ hσ
      (fun p hpS ↦ (hv p (mem_annulus_of_mem_sphere_left hr hpS)).of_le (by norm_num))
      (fun p hpS ↦ hnorm p (mem_annulus_of_mem_sphere_left hr hpS))
      (fun p hpS ↦ hp p (mem_annulus_of_mem_sphere_left hr hpS)) hc₁]; ring

/-- Equatorial specialization (`c₁ = c₂ = 0`) on a closed annulus. -/
theorem integral_sphereAreaPullback_annulus
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ σ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂}, ‖v p‖ = 1)
    (hp : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      1 + σ * v p 2 ≠ 0)
    (heq₁ : ∀ p ∈ Metric.sphere p₀ r₁, v p 2 = 0) (heq₂ : ∀ p ∈ Metric.sphere p₀ r₂, v p 2 = 0) :
    (∫ p in {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
        sphereAreaPullback v p) =
      2 * Real.pi * σ *
        ((TauCeti.Contour.windingNumber (fun θ ↦ equivComplex
            (WithLp.toLp 2 ![v (circlePt p₀ r₂ θ) 0, v (circlePt p₀ r₂ θ) 1]))
            (-Real.pi) Real.pi 0).re -
          (TauCeti.Contour.windingNumber (fun θ ↦ equivComplex
            (WithLp.toLp 2 ![v (circlePt p₀ r₁ θ) 0, v (circlePt p₀ r₁ θ) 1]))
            (-Real.pi) Real.pi 0).re) := by
  simpa using integral_sphereAreaPullback_annulus_const_lat hr₁ hr hσ hv hnorm hp heq₁ heq₂

/-- Outer-annulus cap formula when `v p = u₀` on the outer circle and `v p 2 = 0` on the inner. -/
theorem integral_sphereAreaPullback_outerAnnulus
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {u₀ : EuclideanSpace ℝ (Fin 3)} {r₁ r₂ σ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂}, ‖v p‖ = 1)
    (hp : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      1 + σ * v p 2 ≠ 0)
    (heq₁ : ∀ p ∈ Metric.sphere p₀ r₁, v p 2 = 0) (houter : ∀ p ∈ Metric.sphere p₀ r₂, v p = u₀) :
    (∫ p in {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
        sphereAreaPullback v p) =
      -2 * Real.pi * σ * (TauCeti.Contour.windingNumber
        (fun θ ↦ equivComplex (WithLp.toLp 2 ![v (circlePt p₀ r₁ θ) 0, v (circlePt p₀ r₁ θ) 1]))
        (-Real.pi) Real.pi 0).re := by
  rw [integral_sphereAreaPullback_annulus_boundary hr₁ hr hσ hv hnorm hp,
    circle_integral_puncturedSphereForm_of_const (hr₁.trans hr) houter,
    circle_integral_puncturedSphereForm_eq_windingNumber hr₁ hσ
      (fun p hpS ↦ (hv p (mem_annulus_of_mem_sphere_left hr hpS)).of_le (by norm_num))
      (fun p hpS ↦ hnorm p (mem_annulus_of_mem_sphere_left hr hpS))
      (fun p hpS ↦ hp p (mem_annulus_of_mem_sphere_left hr hpS)) heq₁]; ring

end PaperLib.EuclideanSpace

namespace PaperLib.Complex

/-- **Half-plane alignment winding lemma on `[-π, π]`.** If a $C^1$ closed loop `γ : ℝ → ℂ`
(`γ (-π) = γ π`) satisfies `0 < (γ θ * conj (c₀ * exp (θ * I))).re` on `[-π, π]` (`c₀ ≠ 0`), then
`TauCeti.Contour.windingNumber γ (-π) π 0 = 1`. -/
theorem windingNumber_eq_one_of_re_mul_conj_pos {γ : ℝ → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc (-Real.pi) Real.pi)) (hclosed : γ (-Real.pi) = γ Real.pi)
    (halign : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < (γ θ * starRingEnd ℂ (c₀ * Complex.exp (θ * Complex.I))).re) :
    TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi 0 = 1 := by
  have huIcc : Set.uIcc (-Real.pi) Real.pi = Set.Icc (-Real.pi) Real.pi :=
    Set.uIcc_of_le (by linarith [Real.pi_pos])
  let ref : ℝ → ℂ := fun θ ↦ c₀ * Complex.exp (θ * Complex.I)
  let H : ℝ → ℝ → ℂ := fun s θ ↦ ((1 - s : ℝ) : ℂ) * ref θ + (s : ℂ) * γ θ
  have href_smooth : ContDiff ℝ 1 ref := by
    change ContDiff ℝ 1 (fun θ : ℝ ↦ c₀ * Complex.exp (Complex.ofRealCLM θ * Complex.I)); fun_prop
  have hH_cont : ContinuousOn (Function.uncurry H)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
    rw [huIcc]; exact (((Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_fst)).continuousOn).mul
      (href_smooth.continuous.comp continuous_snd).continuousOn).add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hγ.continuousOn.comp continuous_snd.continuousOn fun p hp ↦ hp.2))
  have hH_pw (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) :
      TauCeti.IsPiecewiseC1On (H s) (-Real.pi) Real.pi := by
    refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_; rw [huIcc]
    exact (contDiffOn_const.mul href_smooth.contDiffOn).add (contDiffOn_const.mul hγ)
  have href_closed : ref (-Real.pi) = ref Real.pi := by
    have h1 := periodic_circleMap 0 1 (-Real.pi); ring_nf at h1
    simpa only [ref, circleMap, zero_add, Complex.ofReal_one, one_mul] using
      congrArg (c₀ * ·) h1.symm
  have hH_avoid (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (θ : ℝ) (hθ : θ ∈ Set.uIcc (-Real.pi) Real.pi) : H s θ ≠ 0 := by
    rw [huIcc] at hθ
    have hu_pos : 0 < (ref θ * starRingEnd ℂ (ref θ)).re := by
      rw [show (ref θ * starRingEnd ℂ (ref θ)).re = Complex.normSq (ref θ) by
        simp [Complex.normSq_apply]]
      exact Complex.normSq_pos.mpr (mul_ne_zero hc₀ (Complex.exp_ne_zero _))
    have hpos : 0 < (H s θ * starRingEnd ℂ (ref θ)).re := by
      rw [show (H s θ * starRingEnd ℂ (ref θ)).re =
          (1 - s) * (ref θ * starRingEnd ℂ (ref θ)).re + s * (γ θ * starRingEnd ℂ (ref θ)).re by
        simp [H, add_mul, mul_assoc, Complex.mul_re]]
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · have ha := halign θ hθ; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs_lt) hu_pos)
          (mul_nonneg hs.1 (halign θ hθ).le)
    intro h0; rw [h0, zero_mul, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hhom := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry
    isPreconnected_Icc hH_cont hH_pw (fun s _ ↦ by simp only [H, href_closed, hclosed]) hH_avoid
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rw [show H 1 = γ from funext fun θ ↦ by simp [H],
    show H 0 = fun θ ↦ c₀ * circleMap 0 1 θ from funext fun θ ↦ by simp [H, ref, circleMap]]
    at hhom
  rw [hhom]
  have hw := TauCeti.Contour.windingNumber_const_mul
    (γ := circleMap 0 1) (a := -Real.pi) (b := Real.pi) (z₀ := 0) hc₀
  rw [mul_zero] at hw; rw [hw, TauCeti.Contour.windingNumber_circleMap_center one_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp; norm_num

/-- Real-part form of `PaperLib.Complex.windingNumber_eq_one_of_re_mul_conj_pos`. -/
theorem re_windingNumber_eq_one_of_re_mul_conj_pos {γ : ℝ → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc (-Real.pi) Real.pi)) (hclosed : γ (-Real.pi) = γ Real.pi)
    (halign : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < (γ θ * starRingEnd ℂ (c₀ * Complex.exp (θ * Complex.I))).re) :
    (TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi 0).re = 1 := by
  rw [windingNumber_eq_one_of_re_mul_conj_pos hc₀ hγ hclosed halign, Complex.one_re]

end PaperLib.Complex

namespace PaperLib.EuclideanSpace

open _root_.EuclideanSpace

/-! ### 5. Smooth homotopy invariance of spherical pullback integrals -/

private noncomputable def radialAreaForm (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeFormL.curryLeft x

private lemma radialAreaForm_apply (x a b : EuclideanSpace ℝ (Fin 3)) :
    radialAreaForm x ![a, b] = tripleProd x a b := by
  rw [radialAreaForm, ContinuousAlternatingMap.curryLeft_apply_apply,
    Orientation.volumeFormL_apply, volumeForm_basisFun_apply]; rfl

private lemma contDiff_radialAreaForm {n : ℕ∞ω} : ContDiff ℝ n radialAreaForm :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeFormL.curryLeft :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] _).contDiff

private lemma extDeriv_pullback_radialAreaForm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → EuclideanSpace ℝ (Fin 3)} {p : E}
    (hF : ContDiffAt ℝ 2 F p) (hnorm : ∀ᶠ q in 𝓝 p, ‖F q‖ = 1) :
    extDeriv (fun q ↦ (radialAreaForm (F q)).compContinuousLinearMap (fderiv ℝ F q)) p = 0 := by
  have hω_diff : DifferentiableAt ℝ radialAreaForm (F p) :=
    (contDiff_radialAreaForm (n := 1)).contDiffAt.differentiableAt one_ne_zero
  rw [extDeriv_pullback hω_diff hF (by norm_num)]; ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change (extDeriv radialAreaForm (F p)) (fderiv ℝ F p ∘ v) = 0
  have hFd := hF.differentiableAt (by norm_num)
  have horth (i : Fin 3) : ⟪F p, fderiv ℝ F p (v i)⟫ = 0 :=
    inner_fderiv_eq_zero_of_norm_eq_one hFd hnorm (v i)
  have hdep : tripleProd (fderiv ℝ F p (v 0)) (fderiv ℝ F p (v 1)) (fderiv ℝ F p (v 2)) = 0 := by
    have hu : F p ≠ 0 := fun h0 ↦ by
      have hn := hnorm.self_of_nhds; rw [h0, norm_zero] at hn; norm_num at hn
    by_contra hne
    let B := basisOfLinearIndependentOfCardEqFinrank
      (tripleProd_ne_zero_iff_linearIndependent.mp hne) (by simp)
    have hself : ⟪F p, ∑ i, B.repr (F p) i • B i⟫ = 0 := by
      rw [inner_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hBi : B i = fderiv ℝ F p (v i) := by
        simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank]; fin_cases i <;> rfl
      rw [real_inner_smul_right, hBi, horth i, mul_zero]
    rw [B.sum_repr] at hself; exact hu (inner_self_eq_zero.mp hself)
  have hcur : extDeriv radialAreaForm (F p) = ContinuousAlternatingMap.alternatizeUncurryFin
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeFormL.curryLeft :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] _) := ContinuousLinearMap.extDeriv_eq _ (F p)
  rw [hcur, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  simp only [Function.comp_def, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, Fin.val_two, even_two, Even.neg_pow, one_pow,
    ContinuousAlternatingMap.curryLeft_apply_apply, Orientation.volumeFormL_apply,
    volumeForm_basisFun_apply]
  change tripleProd (fderiv ℝ F p (v 0)) (fderiv ℝ F p (v 1)) (fderiv ℝ F p (v 2)) +
      (-tripleProd (fderiv ℝ F p (v 1)) (fderiv ℝ F p (v 0)) (fderiv ℝ F p (v 2))) +
      tripleProd (fderiv ℝ F p (v 2)) (fderiv ℝ F p (v 0)) (fderiv ℝ F p (v 1)) = 0
  have h1 : tripleProd (fderiv ℝ F p (v 1)) (fderiv ℝ F p (v 0)) (fderiv ℝ F p (v 2)) =
      -tripleProd (fderiv ℝ F p (v 0)) (fderiv ℝ F p (v 1)) (fderiv ℝ F p (v 2)) := by
    rw [tripleProd_cyclic (fderiv ℝ F p (v 1)), tripleProd_swap_last, tripleProd_cyclic,
      tripleProd_cyclic]
  rw [h1, tripleProd_cyclic (fderiv ℝ F p (v 2)), hdep]; ring

private lemma tripleProd_eq_zero_of_orth_and_coord2_zero {u a b : EuclideanSpace ℝ (Fin 3)}
    (hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0) (ha : ⟪u, a⟫ = 0) (hb : ⟪u, b⟫ = 0)
    (ha2 : a 2 = 0) (hb2 : b 2 = 0) : tripleProd u a b = 0 := by
  have ha' : u 0 * a 0 + u 1 * a 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      ha2, zero_mul, add_zero] at ha; linarith
  have hb' : u 0 * b 0 + u 1 * b 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      hb2, zero_mul, add_zero] at hb; linarith
  have ht : tripleProd u a b = u 2 * (a 0 * b 1 - a 1 * b 0) := by
    rw [tripleProd_eq_det, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ha2, hb2]; ring
  rw [ht]; by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (by rw [hu0, h1]; norm_num)
    rw [hu0, zero_mul, zero_add] at ha' hb'
    simp [(mul_eq_zero.mp ha').resolve_left hu1, (mul_eq_zero.mp hb').resolve_left hu1]
  · have hdet : u 0 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination b 1 * ha' - a 1 * hb'
    rw [(mul_eq_zero.mp hdet).resolve_left hu0, mul_zero]

private lemma integral2_slice_sub_eq_sides_local
    {ψ : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) [⋀^Fin 2]→L[ℝ] ℝ} {a b : ℝ × ℝ} (hab : a ≤ b)
    (hψ : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 ψ p)
    (hdψ : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1, extDeriv ψ p = 0) :
    ((∫ s in a.1..b.1, ∫ t in a.2..b.2, ψ ((s, t), 1) ![((1, 0), 0), ((0, 1), 0)]) -
        ∫ s in a.1..b.1, ∫ t in a.2..b.2, ψ ((s, t), 0) ![((1, 0), 0), ((0, 1), 0)]) =
      ((∫ t in a.2..b.2, ∫ c in (0 : ℝ)..1, ψ ((a.1, t), c) ![((0, 1), 0), (0, 1)]) -
          ∫ t in a.2..b.2, ∫ c in (0 : ℝ)..1, ψ ((b.1, t), c) ![((0, 1), 0), (0, 1)]) -
        ((∫ s in a.1..b.1, ∫ c in (0 : ℝ)..1, ψ ((s, a.2), c) ![((1, 0), 0), (0, 1)]) -
          ∫ s in a.1..b.1, ∫ c in (0 : ℝ)..1, ψ ((s, b.2), c) ![((1, 0), 0), (0, 1)]) := by
  have hopen_ψ : IsOpen {p : (ℝ × ℝ) × ℝ | ContDiffAt ℝ 1 ψ p} :=
    isOpen_iff_mem_nhds.mpr fun p hp ↦ hp.eventually (by simp : (1 : ℕ∞ω) ≠ ∞)
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open
    hopen_ψ hψ
  let S' : Set (ℝ × ℝ) :=
    Set.Icc (a.1 - δ / 2) (b.1 + δ / 2) ×ˢ Set.Icc (a.2 - δ / 2) (b.2 + δ / 2)
  have hS'_conv : Convex ℝ S' := (convex_Icc _ _).prod (convex_Icc _ _)
  have hS'_uniq : UniqueDiffOn ℝ S' :=
    (uniqueDiffOn_Icc (by linarith [hab.1, hδ])).prod (uniqueDiffOn_Icc (by linarith [hab.2, hδ]))
  have hS'_sub : S' ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Metric.thickening δ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
    rintro ⟨⟨s, t⟩, c⟩ ⟨⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩, hc⟩; rw [Metric.mem_thickening_iff]
    refine ⟨((max a.1 (min s b.1), max a.2 (min t b.2)), c), ⟨⟨⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨max_le hab.1 (min_le_right _ _), max_le hab.2 (min_le_right _ _)⟩⟩, hc⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq, Real.dist_eq,
      Real.dist_eq]
    have hcl (x l u : ℝ) (hlu : l ≤ u) (hl : l - δ / 2 ≤ x) (hu : x ≤ u + δ / 2) :
        |x - max l (min x u)| < δ := by
      rw [abs_lt]; by_cases h1 : x ≤ l
      · rw [max_eq_left (min_le_of_left_le h1)]; constructor <;> linarith
      · by_cases h2 : x ≤ u
        · rw [min_eq_left h2, max_eq_right (le_of_not_ge h1)]; constructor <;> linarith
        · rw [min_eq_right (le_of_not_ge h2), max_eq_right hlu]; constructor <;> linarith
    exact max_lt (hcl s a.1 b.1 hab.1 hs1 hs2) (hcl t a.2 b.2 hab.2 ht1 ht2)
  have hψ_on : ContDiffOn ℝ (1 : ℕ∞) ψ (S' ×ˢ Set.Icc (0 : ℝ) 1) := fun p hp ↦
    (hthick (hS'_sub hp)).contDiffWithinAt
  let β := TauCeti.cylinderHomotopy ψ
  have hβ_on : ContDiffOn ℝ (1 : ℕ∞) β S' := hS'_conv.contDiffOn_cylinderHomotopy hS'_uniq hψ_on
  have hS'_nhds {z : ℝ × ℝ} (hz : z ∈ Set.Icc a b) : S' ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith [hz.1.1, hδ], by linarith [hz.2.1, hδ]⟩,
       ⟨by linarith [hz.1.2, hδ], by linarith [hz.2.2, hδ]⟩⟩)
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hdβ (z : ℝ × ℝ) (hz : z ∈ Set.Icc a b) : extDeriv β z =
      (ψ (z, 1)).compContinuousLinearMap (.inl ℝ (ℝ × ℝ) ℝ) -
        (ψ (z, 0)).compContinuousLinearMap (.inl ℝ (ℝ × ℝ) ℝ) := by
    have hzS : z ∈ S' := mem_of_mem_nhds (hS'_nhds hz)
    have h1 := hS'_conv.extDerivWithin_cylinderHomotopy_add_cylinderHomotopy_extDerivWithin
      hS'_uniq hψ_on hzS
    rw [TauCeti.extDerivWithin_of_mem_nhds (hS'_nhds hz)] at h1
    have hzero : TauCeti.cylinderHomotopy (extDerivWithin ψ (S' ×ˢ Set.Icc 0 1)) z = 0 := by
      rw [TauCeti.cylinderHomotopy_congr (ω₂ := 0) fun c hc ↦ ?_, TauCeti.cylinderHomotopy_zero,
        Pi.zero_apply]
      rw [((hψ (z, c) ⟨hz, hc⟩).differentiableAt one_ne_zero).extDerivWithin
        ((hS'_uniq.prod uniqueDiffOn_Icc_zero_one) (z, c) ⟨hzS, hc⟩)]
      exact hdψ (z, c) ⟨hz, hc⟩
    rwa [hzero, add_zero] at h1
  have hβv (z : ℝ × ℝ) (hz : z ∈ Set.Icc a b) (v : ℝ × ℝ) :
      β z (fun _ ↦ v) = -∫ c in (0 : ℝ)..1, ψ (z, c) ![(v, 0), (0, 1)] := by
    have hint : IntervalIntegrable (fun c ↦ ψ (z, c)) volume 0 1 :=
      ContinuousOn.intervalIntegrable <| by
        rw [Set.uIcc_of_le zero_le_one]; exact fun c hc ↦ ((hψ (z, c) ⟨hz, hc⟩).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    rw [TauCeti.cylinderHomotopy_apply_apply hint, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun c _ ↦ ?_
    have hv : (![(v, 0), (0, 1)] ∘ Equiv.swap (0 : Fin 2) 1 : Fin 2 → (ℝ × ℝ) × ℝ) =
        Fin.cons (0, 1) fun _ ↦ (v, 0) := by funext i; fin_cases i <;> rfl
    exact (congrArg (ψ (z, c)) hv).symm.trans ((ψ (z, c)).toAlternatingMap.map_swap
      (v := ![(v, 0), (0, 1)]) (i := 0) (j := 1) (by decide))
  have hcont (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
      ContinuousOn (fun z : ℝ × ℝ ↦ ψ (z, c) ![((1, 0), 0), ((0, 1), 0)])
        (Set.Icc a.1 b.1 ×ˢ Set.Icc a.2 b.2) := fun z hz ↦ by
    have hzc : ContinuousAt (ψ ∘ fun w : ℝ × ℝ ↦ (w, c)) z :=
      ContinuousAt.comp (hψ (z, c) ⟨(Set.Icc_prod_eq a b).symm ▸ hz, hc⟩).continuousAt
        (continuous_id.prodMk (continuous_const (y := c))).continuousAt
    exact (ContinuousAt.comp (ContinuousAlternatingMap.apply ℝ ((ℝ × ℝ) × ℝ) ℝ
      ![((1, 0), 0), ((0, 1), 0)]).continuous.continuousAt hzc).continuousWithinAt
  have hin (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Set.Icc a.1 b.1) :
      IntervalIntegrable (fun t ↦ ψ ((s, t), c) ![((1, 0), 0), ((0, 1), 0)]) volume a.2 b.2 :=
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le hab.2]; exact (hcont c hc).comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs, ht⟩
  have hout (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
      IntervalIntegrable (fun s ↦ ∫ t in a.2..b.2, ψ ((s, t), c) ![((1, 0), 0), ((0, 1), 0)])
        volume a.1 b.1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.1]
    have hint3 : Integrable (fun z : ℝ × ℝ ↦ ψ (z, c) ![((1, 0), 0), ((0, 1), 0)])
        ((volume.restrict (Set.Ioc a.1 b.1)).prod (volume.restrict (Set.Ioc a.2 b.2))) := by
      rw [Measure.prod_restrict]; change IntegrableOn _ _ _; rw [← Measure.volume_eq_prod]
      exact ((hcont c hc).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp only [intervalIntegral.integral_of_le hab.2]
    exact hint3.integral_prod_left
  have htop : ((∫ s in a.1..b.1, ∫ t in a.2..b.2, ψ ((s, t), 1) ![((1, 0), 0), ((0, 1), 0)]) -
        ∫ s in a.1..b.1, ∫ t in a.2..b.2, ψ ((s, t), 0) ![((1, 0), 0), ((0, 1), 0)]) =
      ∫ s in a.1..b.1, ∫ t in a.2..b.2, extDeriv β (s, t) ![(1, 0), (0, 1)] := by
    rw [← intervalIntegral.integral_sub (hout 1 ⟨zero_le_one, le_rfl⟩)
      (hout 0 ⟨le_rfl, zero_le_one⟩)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.1] at hs
    rw [← intervalIntegral.integral_sub (hin 1 ⟨zero_le_one, le_rfl⟩ s hs)
      (hin 0 ⟨le_rfl, zero_le_one⟩ s hs)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.2] at ht
    rw [hdβ (s, t) ⟨⟨hs.1, ht.1⟩, ⟨hs.2, ht.2⟩⟩, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 2 <;> funext i <;> fin_cases i <;> rfl
  rw [htop, TauCeti.integral2_extDeriv fun z hz ↦ by
    rw [Set.uIcc_of_le hab.1, Set.uIcc_of_le hab.2, ← Set.Icc_prod_eq] at hz
    exact (hβ_on.contDiffAt (hS'_nhds hz) : ContDiffAt ℝ (1 : ℕ∞) β z)]
  have hside {x y : ℝ} (hxy : x ≤ y) (f : ℝ → ℝ × ℝ) (v : ℝ × ℝ)
      (hf : ∀ u ∈ Set.Icc x y, f u ∈ Set.Icc a b) : (∫ u in x..y, β (f u) (fun _ ↦ v)) =
        -∫ u in x..y, ∫ c in (0 : ℝ)..1, ψ (f u, c) ![(v, 0), (0, 1)] := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u hu ↦ hβv (f u) (hf u (Set.uIcc_of_le hxy ▸ hu)) v
  rw [hside hab.2 (fun t ↦ (b.1, t)) (0, 1) fun t ht ↦ ⟨⟨hab.1, ht.1⟩, ⟨le_rfl, ht.2⟩⟩,
    hside hab.2 (fun t ↦ (a.1, t)) (0, 1) fun t ht ↦ ⟨⟨le_rfl, ht.1⟩, ⟨hab.1, ht.2⟩⟩,
    hside hab.1 (fun s ↦ (s, b.2)) (1, 0) fun s hs ↦ ⟨⟨hs.1, hab.2⟩, ⟨hs.2, le_rfl⟩⟩,
    hside hab.1 (fun s ↦ (s, a.2)) (1, 0) fun s hs ↦ ⟨⟨hs.1, le_rfl⟩, ⟨hs.2, hab.2⟩⟩]; abel

private lemma side_integral_vanish_polar
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      DifferentiableAt ℝ V (c, circlePt p₀ r θ))
    (hnorm : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ∀ᶠ q in 𝓝 (c, circlePt p₀ r θ), ‖V q‖ = 1)
    (hbdry : r = 0 ∨ (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r, V (c, p) = V (0, p)) ∨
      (∃ lat : ℝ, ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r, V (c, p) 2 = lat)) :
    (∫ θ in -Real.pi..Real.pi, ∫ c in (0 : ℝ)..1,
      let F : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun q ↦ V (q.2, circlePt p₀ q.1.1 q.1.2)
      ((radialAreaForm (F ((r, θ), c))).compContinuousLinearMap (fderiv ℝ F ((r, θ), c)))
        ![((0, 1), 0), (0, 1)]) = 0 := by
  let P : (ℝ × ℝ) × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ (q.2, equivComplex.symm (equivComplex p₀ + Complex.polarCoord.symm q.1))
  let F : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ V (q.2, circlePt p₀ q.1.1 q.1.2)
  have hP_pt (s θ c : ℝ) : P ((s, θ), c) = (c, circlePt p₀ s θ) := by
    change (c, equivComplex.symm (equivComplex p₀ + Complex.polarCoord.symm (s, θ))) = _
    rw [TauCeti.add_polarCoord_symm_eq_circleMap, circlePt_def]
  have hP_eq : F = V ∘ P := funext fun ⟨⟨s, t⟩, u⟩ ↦ by
    change V (u, circlePt p₀ s t) = V (P ((s, t), u)); rw [hP_pt]
  have hP_cont : Continuous P := continuous_snd.prodMk (equivComplex.symm.continuous.comp
    ((TauCeti.contDiff_add_polarCoord_symm (equivComplex p₀) (n := 1)).continuous.comp
      continuous_fst))
  have hF_diff (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1)
      (θ : ℝ) (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) : DifferentiableAt ℝ F ((r, θ), c) := by
    rw [hP_eq]; exact ((hP_pt r θ c).symm ▸ hV c hc θ hθ).comp _
      (differentiableAt_snd.prodMk (equivComplex.symm.differentiableAt.comp _
        (((TauCeti.contDiff_add_polarCoord_symm (equivComplex p₀) (n := 1)).differentiable
          one_ne_zero _).comp _ differentiableAt_fst)))
  have hvanish : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      ((radialAreaForm (F ((r, θ), c))).compContinuousLinearMap (fderiv ℝ F ((r, θ), c)))
        ![((0, 1), 0), (0, 1)] = 0 := by
    intro θ hθ c hc
    have hθI := Set.Ioo_subset_Icc_self hθ; have hcI := Set.Ioo_subset_Icc_self hc
    have hFd := hF_diff c hcI θ hθI
    have hvec : (fderiv ℝ F ((r, θ), c) ∘ ![((0, 1), 0), (0, 1)]) =
        ![fderiv ℝ F ((r, θ), c) ((0, 1), 0), fderiv ℝ F ((r, θ), c) (0, 1)] := by
      ext i; fin_cases i <;> rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hvec, radialAreaForm_apply]
    have hd_c : HasDerivAt (fun u : ℝ ↦ V (u, circlePt p₀ r θ))
        (fderiv ℝ F ((r, θ), c) (0, 1)) c :=
      hFd.hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_const c (r, θ)).prodMk (hasDerivAt_id c))
    have hd_θ : HasDerivAt (fun s : ℝ ↦ V (c, circlePt p₀ r s))
        (fderiv ℝ F ((r, θ), c) ((0, 1), 0)) θ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((r, s), c)) ((0, 1), 0) θ :=
        ((hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)).prodMk (hasDerivAt_const θ c)
      exact hFd.hasFDerivAt.comp_hasDerivAt θ h1
    rcases hbdry with rfl | hfix | ⟨lat, hlat⟩
    · rw [hd_θ.unique (by simpa [circlePt_zero_radius] using hasDerivAt_const θ (V (c, p₀))),
        tripleProd_def]; simp [cross_def]
    · have hconst : (fun u : ℝ ↦ V (u, circlePt p₀ r θ)) =ᶠ[𝓝 c]
          fun _ ↦ V (0, circlePt p₀ r θ) := by
        filter_upwards [Ioo_mem_nhds hc.1 hc.2] with u hu
        exact hfix u (Set.Ioo_subset_Icc_self hu) _ (circlePt_mem_sphere p₀ hr θ)
      rw [hd_c.unique ((hasDerivAt_const c _).congr_of_eventuallyEq hconst), tripleProd_def]
      simp [cross_def]
    · have hsq : V (c, circlePt p₀ r θ) 0 ^ 2 + V (c, circlePt p₀ r θ) 1 ^ 2 = 1 - lat ^ 2 := by
        have h1 := congrArg (· ^ 2) (hnorm c hcI θ hθI).self_of_nhds
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_three, hlat c hcI _ (circlePt_mem_sphere p₀ hr θ)] at h1
        linarith
      by_cases hlat1 : 1 - lat ^ 2 = 0
      · have hconst_c : (fun u : ℝ ↦ V (u, circlePt p₀ r θ)) =ᶠ[𝓝 c]
            fun _ ↦ WithLp.toLp 2 ![0, 0, lat] := by
          filter_upwards [Ioo_mem_nhds hc.1 hc.2] with u hu
          have huI := Set.Ioo_subset_Icc_self hu
          have hn1 := congrArg (· ^ 2) (hnorm u huI θ hθI).self_of_nhds
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct, Fin.sum_univ_three, hlat u huI _ (circlePt_mem_sphere p₀ hr θ)] at hn1
          ext i; fin_cases i
          · exact by simpa using (by nlinarith : V (u, circlePt p₀ r θ) 0 = 0)
          · exact by simpa using (by nlinarith : V (u, circlePt p₀ r θ) 1 = 0)
          · simpa using hlat u huI _ (circlePt_mem_sphere p₀ hr θ)
        rw [hd_c.unique ((hasDerivAt_const c _).congr_of_eventuallyEq hconst_c), tripleProd_def]
        simp [cross_def]
      · have hF_norm : ∀ᶠ q in 𝓝 ((r, θ), c), ‖F q‖ = 1 := by
          filter_upwards [hP_cont.continuousAt.eventually
            ((hP_pt r θ c).symm ▸ hnorm c hcI θ hθI)] with q hq; simpa [hP_eq] using hq
        let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
        have hc2 : (fderiv ℝ F ((r, θ), c) (0, 1)) 2 = 0 :=
          (p2.hasFDerivAt.comp_hasDerivAt c hd_c).unique
            ((hasDerivAt_const c lat).congr_of_eventuallyEq <| by
              filter_upwards [Ioo_mem_nhds hc.1 hc.2] with u hu
              exact hlat u (Set.Ioo_subset_Icc_self hu) _ (circlePt_mem_sphere p₀ hr θ))
        have hθ2 : (fderiv ℝ F ((r, θ), c) ((0, 1), 0)) 2 = 0 :=
          (p2.hasFDerivAt.comp_hasDerivAt θ hd_θ).unique
            ((hasDerivAt_const θ lat).congr_of_eventuallyEq <| by
              filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with s _
              exact hlat c hcI _ (circlePt_mem_sphere p₀ hr s))
        exact tripleProd_eq_zero_of_orth_and_coord2_zero (by simpa [F, hsq] using hlat1)
          (inner_fderiv_eq_zero_of_norm_eq_one hFd hF_norm _)
          (inner_fderiv_eq_zero_of_norm_eq_one hFd hF_norm _) hθ2 hc2
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun c hc ↦ hvanish θ hθ c hc

private lemma integral_sphereAreaPullback_annulus_eq_of_homotopy_core
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂},
      ContDiffAt ℝ 2 V (t, p))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂},
      ∀ᶠ q in 𝓝 (t, p), ‖V q‖ = 1)
    (hbdry₁ : r₁ = 0 ∨ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r₁, V (t, p) = V (0, p)) ∨
      (∃ c₁ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r₁, V (t, p) 2 = c₁))
    (hbdry₂ : r₂ = 0 ∨ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r₂, V (t, p) = V (0, p)) ∨
      (∃ c₂ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r₂, V (t, p) 2 = c₂)) :
    (∫ p in {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂},
        sphereAreaPullback (fun q ↦ V (1, q)) p) =
      ∫ p in {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂},
        sphereAreaPullback (fun q ↦ V (0, q)) p := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂}
  let z₀ : ℂ := equivComplex p₀
  let Sℂ : Set ℂ := {z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}
  let Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ equivComplex.symm (z₀ + Complex.polarCoord.symm z)
  let P : (ℝ × ℝ) × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun q ↦ (q.2, Q q.1)
  let F : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := V ∘ P
  let ψ : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
    fun q ↦ (radialAreaForm (F q)).compContinuousLinearMap (fderiv ℝ F q)
  have hQ_pt (s θ : ℝ) : Q (s, θ) = circlePt p₀ s θ := by
    change equivComplex.symm (equivComplex p₀ + Complex.polarCoord.symm (s, θ)) = _
    rw [TauCeti.add_polarCoord_symm_eq_circleMap, circlePt_def]
  have hP_smooth : ContDiff ℝ 2 P := contDiff_snd.prodMk (equivComplex.symm.contDiff.comp
    ((TauCeti.contDiff_add_polarCoord_symm z₀).comp contDiff_fst))
  have hP_mem {q : (ℝ × ℝ) × ℝ}
      (hq : q ∈ Set.Icc (r₁, -Real.pi) (r₂, Real.pi) ×ˢ Set.Icc (0 : ℝ) 1) :
      P q ∈ Set.Icc (0 : ℝ) 1 ×ˢ S := by
    refine ⟨hq.2, ?_⟩
    have hm := TauCeti.add_polarCoord_symm_mem_annulus z₀ hr₁ ⟨hq.1.1.1, hq.1.2.1⟩
    have hn : ‖equivComplex.symm (z₀ + Complex.polarCoord.symm q.1) - p₀‖ =
        ‖z₀ + Complex.polarCoord.symm q.1 - z₀‖ := by
      rw [← equivComplex.norm_map, map_sub, equivComplex.apply_symm_apply]
    simpa only [P, Q, S, Set.mem_ofPred_eq, hn] using hm
  have hF_c2 {q : (ℝ × ℝ) × ℝ}
      (hq : q ∈ Set.Icc (r₁, -Real.pi) (r₂, Real.pi) ×ˢ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 F q :=
    (hV (P q).1 (hP_mem hq).1 (P q).2 (hP_mem hq).2).comp q hP_smooth.contDiffAt
  have hcube := integral2_slice_sub_eq_sides_local (⟨hr, by linarith [Real.pi_pos]⟩)
    (fun q hq ↦ (hF_c2 hq).differentialForm_pullback contDiff_radialAreaForm.contDiffAt)
    (fun q hq ↦ extDeriv_pullback_radialAreaForm_eq_zero (hF_c2 hq)
      (hP_smooth.continuous.continuousAt.eventually
        (hnorm (P q).1 (hP_mem hq).1 (P q).2 (hP_mem hq).2)))
  have hF_eq : F = fun q ↦ V (q.2, circlePt p₀ q.1.1 q.1.2) :=
    funext fun ⟨⟨s, θ⟩, c⟩ ↦ by change V (c, Q (s, θ)) = _; rw [hQ_pt]
  have hside_r1 : (∫ θ in -Real.pi..Real.pi, ∫ c in (0 : ℝ)..1,
      ψ ((r₁, θ), c) ![((0, 1), 0), (0, 1)]) = 0 := by
    simpa only [ψ, hF_eq] using side_integral_vanish_polar hr₁
      (fun c hc θ _ ↦ (hV c hc _ (mem_annulus_of_mem_sphere_left hr
        (circlePt_mem_sphere p₀ hr₁ θ))).differentiableAt (by norm_num))
      (fun c hc θ _ ↦ hnorm c hc _ (mem_annulus_of_mem_sphere_left hr
        (circlePt_mem_sphere p₀ hr₁ θ))) hbdry₁
  have hside_r2 : (∫ θ in -Real.pi..Real.pi, ∫ c in (0 : ℝ)..1,
      ψ ((r₂, θ), c) ![((0, 1), 0), (0, 1)]) = 0 := by
    simpa only [ψ, hF_eq] using side_integral_vanish_polar (hr₁.trans hr)
      (fun c hc θ _ ↦ (hV c hc _ (mem_annulus_of_mem_sphere_right hr
        (circlePt_mem_sphere p₀ (hr₁.trans hr) θ))).differentiableAt (by norm_num))
      (fun c hc θ _ ↦ hnorm c hc _ (mem_annulus_of_mem_sphere_right hr
        (circlePt_mem_sphere p₀ (hr₁.trans hr) θ))) hbdry₂
  have hseam : (∫ s in r₁..r₂, ∫ c in (0 : ℝ)..1, ψ ((s, -Real.pi), c) ![((1, 0), 0), (0, 1)]) =
      ∫ s in r₁..r₂, ∫ c in (0 : ℝ)..1, ψ ((s, Real.pi), c) ![((1, 0), 0), (0, 1)] := by
    refine intervalIntegral.integral_congr fun s hs ↦
      intervalIntegral.integral_congr fun c hc ↦ ?_
    rw [Set.uIcc_of_le hr] at hs; rw [Set.uIcc_of_le zero_le_one] at hc
    let T : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q ↦ q + ((0, 2 * Real.pi), 0)
    have hFT : F ∘ T = F := funext fun ⟨⟨r', θ'⟩, u⟩ ↦ by
      simp only [Function.comp_apply, hF_eq, T, Prod.mk_add_mk, add_zero, circlePt_periodic]
    have hT_pt : T ((s, -Real.pi), c) = ((s, Real.pi), c) :=
      Prod.ext (Prod.ext (by simp [T]) (by simp [T]; ring)) (by simp [T])
    have hq_pi : ((s, Real.pi), c) ∈ Set.Icc (r₁, -Real.pi) (r₂, Real.pi) ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨⟨hs.1, by linarith [Real.pi_pos]⟩, ⟨hs.2, le_rfl⟩⟩, hc⟩
    have hF_pi : HasFDerivAt F (fderiv ℝ F ((s, Real.pi), c)) (T ((s, -Real.pi), c)) :=
      hT_pt.symm ▸ ((hF_c2 hq_pi).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := (hF_pi.comp ((s, -Real.pi), c)
      ((hasFDerivAt_id ((s, -Real.pi), c)).add_const ((0, 2 * Real.pi), 0))).fderiv
    rw [hFT, ContinuousLinearMap.comp_id] at hcomp
    have hF_val : F ((s, -Real.pi), c) = F ((s, Real.pi), c) := by
      simpa only [Function.comp_apply, hT_pt] using (congrFun hFT ((s, -Real.pi), c)).symm
    simp only [ψ, hF_val, hcomp]
  have hslice (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
      (∫ s in r₁..r₂, ∫ θ in -Real.pi..Real.pi, ψ ((s, θ), c) ![((1, 0), 0), ((0, 1), 0)]) =
        ∫ p in S, sphereAreaPullback (fun q ↦ V (c, q)) p := by
    let vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun q ↦ V (c, q)
    have hpt (s : ℝ) (hs : s ∈ Set.Icc r₁ r₂) (θ : ℝ) (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
        ψ ((s, θ), c) ![((1, 0), 0), ((0, 1), 0)] =
          s * sphereAreaPullback vc (circlePt p₀ s θ) := by
      have hq : ((s, θ), c) ∈ Set.Icc (r₁, -Real.pi) (r₂, Real.pi) ×ˢ Set.Icc (0 : ℝ) 1 :=
        ⟨⟨⟨hs.1, hθ.1⟩, ⟨hs.2, hθ.2⟩⟩, hc⟩
      have hmemS : circlePt p₀ s θ ∈ S := by
        have hm := (hP_mem hq).2
        rwa [show (P ((s, θ), c)).2 = circlePt p₀ s θ from hQ_pt s θ] at hm
      have hvc_diff : DifferentiableAt ℝ vc (circlePt p₀ s θ) :=
        ((hV c hc _ hmemS).differentiableAt (by norm_num)).comp _
          (hasFDerivAt_prodMk_right c _).differentiableAt
      have hcomp_s : HasFDerivAt (vc ∘ Q)
          ((fderiv ℝ F ((s, θ), c)).comp (.inl ℝ (ℝ × ℝ) ℝ)) (s, θ) := by
        change HasFDerivAt (F ∘ fun z : ℝ × ℝ ↦ (z, c)) _ (s, θ)
        exact ((hF_c2 hq).differentiableAt (by norm_num)).hasFDerivAt.comp (s, θ)
          (hasFDerivAt_prodMk_left (s, θ) c)
      have hvc_at_Q : HasFDerivAt vc (fderiv ℝ vc (circlePt p₀ s θ)) (Q (s, θ)) := by
        rw [hQ_pt]; exact hvc_diff.hasFDerivAt
      have hdeq := hcomp_s.unique (hvc_at_Q.comp (s, θ) (equivComplex.symm.hasFDerivAt.comp (s, θ)
        (TauCeti.hasFDerivAt_add_polarCoord_symm (s, θ) z₀)))
      have h10 : fderiv ℝ F ((s, θ), c) ((1, 0), 0) =
          fderiv ℝ vc (circlePt p₀ s θ) (equivComplex.symm (Complex.exp (θ * Complex.I))) := by
        simpa [TauCeti.equivRealProd_symm_fderivPolarCoordSymm_apply_one_zero] using
          DFunLike.congr_fun hdeq (1, 0)
      have h01 : fderiv ℝ F ((s, θ), c) ((0, 1), 0) =
          fderiv ℝ vc (circlePt p₀ s θ) (equivComplex.symm (circleMap 0 s θ * Complex.I)) := by
        simpa [TauCeti.equivRealProd_symm_fderivPolarCoordSymm_apply_zero_one] using
          DFunLike.congr_fun hdeq (0, 1)
      have hvec : (fderiv ℝ F ((s, θ), c) ∘ ![((1, 0), 0), ((0, 1), 0)]) =
          ![fderiv ℝ F ((s, θ), c) ((1, 0), 0), fderiv ℝ F ((s, θ), c) ((0, 1), 0)] := by
        ext i; fin_cases i <;> rfl
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hvec, radialAreaForm_apply,
        h10, h01, hF_eq]
      let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun p ↦ p 0 • equivComplex.symm (Complex.exp (θ * Complex.I)) +
            p 1 • equivComplex.symm (circleMap 0 s θ * Complex.I)
          map_add' := fun p q ↦ by simp [add_smul]; abel
          map_smul' := fun r p ↦ by simp [mul_smul, smul_add] }
      have hL0 : L (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
          equivComplex.symm (Complex.exp (θ * Complex.I)) := by simp [L]
      have hL1 : L (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
          equivComplex.symm (circleMap 0 s θ * Complex.I) := by simp [L]
      have hdetL : LinearMap.det L = s := by
        let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        have hrepr (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr x i = x i := by simp [b]
        rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
        simp only [LinearMap.toMatrix_apply, show b 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 from
          rfl, show b 1 = EuclideanSpace.basisFun (Fin 2) ℝ 1 from rfl, hL0, hL1, hrepr,
          equivComplex_symm_apply_zero, equivComplex_symm_apply_one, circleMap, zero_add,
          Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
        linear_combination s * Real.sin_sq_add_cos_sq θ
      rw [← hL0, ← hL1]
      let df := (fderiv ℝ vc (circlePt p₀ s θ)).toLinearMap
      change tripleProd (vc (circlePt p₀ s θ)) (df (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)))
        (df (L (EuclideanSpace.basisFun (Fin 2) ℝ 1))) =
        s * sphereAreaPullback vc (circlePt p₀ s θ)
      rw [tripleProd_comp_linearMap_fin2, hdetL, sphereAreaPullback_def]; rfl
    have hcont_vc :
        ContinuousOn (fun z : ℂ ↦ sphereAreaPullback vc (equivComplex.symm z)) Sℂ := by
      intro z hz
      have hpS : equivComplex.symm z ∈ S := by
        have hn : ‖equivComplex.symm z - p₀‖ = ‖z - z₀‖ := by
          rw [← equivComplex.norm_map, map_sub, equivComplex.apply_symm_apply]
        simpa only [S, Sℂ, Set.mem_ofPred_eq, hn] using hz
      have hvc_c1 : ContDiffAt ℝ 1 vc (equivComplex.symm z) :=
        ((hV c hc _ hpS).of_le (by norm_num)).comp _
          (contDiff_const.prodMk contDiff_id).contDiffAt
      have heq : (fun p ↦ sphereAreaPullback vc p) = fun p ↦
          (radialAreaForm (vc p)).compContinuousLinearMap (fderiv ℝ vc p)
            ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] :=
        funext fun p ↦ by
          have hv : (fderiv ℝ vc p ∘
              ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1]) =
              ![fderiv ℝ vc p (EuclideanSpace.basisFun (Fin 2) ℝ 0),
                fderiv ℝ vc p (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
            ext i; fin_cases i <;> rfl
          rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hv, radialAreaForm_apply,
            sphereAreaPullback_def]
      have hpull_c0 : ContinuousAt (fun p ↦ sphereAreaPullback vc p) (equivComplex.symm z) := by
        rw [heq]
        exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
          _).continuous.continuousAt.comp (hvc_c1.differentialForm_pullback (r := 0)
            contDiff_radialAreaForm.contDiffAt).continuousAt
      exact (hpull_c0.comp equivComplex.symm.continuous.continuousAt).continuousWithinAt
    have hpol := TauCeti.integral_annulus_eq_integral_circleMap hr₁ hr hcont_vc
    rw [(image_equivComplex_annulus p₀ r₁ r₂).symm,
      MeasurePreserving.setIntegral_image_emb equivComplex.measurePreserving
        equivComplex.toHomeomorph.measurableEmbedding
        (fun z ↦ sphereAreaPullback vc (equivComplex.symm z)) S] at hpol
    simp only [LinearIsometryEquiv.symm_apply_apply] at hpol; rw [hpol]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr] at hs; rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hθ
    simpa only [circlePt_def] using hpt s hs θ hθ
  rw [hslice 1 ⟨zero_le_one, le_rfl⟩, hslice 0 ⟨le_rfl, zero_le_one⟩, hside_r1, hside_r2,
    hseam, sub_self, sub_self, sub_zero] at hcube
  exact sub_eq_zero.mp hcube

/-- **Smooth homotopy invariance of spherical area pullback integrals on a closed annulus**
under fixed-boundary or constant-latitude boundary conditions on each boundary circle. -/
theorem integral_sphereAreaPullback_annulus_eq_of_homotopy
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂},
      ContDiffAt ℝ 2 V (t, p))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂},
      ∀ᶠ q in 𝓝 (t, p), ‖V q‖ = 1)
    (hbdry₁ : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r₁, V (t, p) = V (0, p)) ∨
      (∃ c₁ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r₁, V (t, p) 2 = c₁))
    (hbdry₂ : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r₂, V (t, p) = V (0, p)) ∨
      (∃ c₂ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r₂, V (t, p) 2 = c₂)) :
    (∫ p in {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂},
        sphereAreaPullback (fun q ↦ V (1, q)) p) =
      ∫ p in {q : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂},
        sphereAreaPullback (fun q ↦ V (0, q)) p :=
  integral_sphereAreaPullback_annulus_eq_of_homotopy_core hr₁ hr hV hnorm
    (Or.inr hbdry₁) (Or.inr hbdry₂)

/-- **Smooth homotopy invariance of spherical area pullback integrals on a closed disc**
under fixed-boundary or constant-latitude boundary conditions on `Metric.sphere p₀ r`. -/
theorem integral_sphereAreaPullback_closedBall_eq_of_homotopy
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.closedBall p₀ r, ContDiffAt ℝ 2 V (t, p))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.closedBall p₀ r,
      ∀ᶠ q in 𝓝 (t, p), ‖V q‖ = 1)
    (hbdry : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r, V (t, p) = V (0, p)) ∨
      (∃ c : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r, V (t, p) 2 = c)) :
    (∫ p in Metric.closedBall p₀ r, sphereAreaPullback (fun q ↦ V (1, q)) p) =
      ∫ p in Metric.closedBall p₀ r, sphereAreaPullback (fun q ↦ V (0, q)) p := by
  have hset : {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r} =
      Metric.closedBall p₀ r := by ext q; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [← hset]
  exact integral_sphereAreaPullback_annulus_eq_of_homotopy_core le_rfl hr
    (fun t ht p hp ↦ hV t ht p (hset ▸ hp)) (fun t ht p hp ↦ hnorm t ht p (hset ▸ hp))
    (Or.inl rfl) (Or.inr hbdry)

end PaperLib.EuclideanSpace
