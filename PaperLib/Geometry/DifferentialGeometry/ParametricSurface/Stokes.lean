module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import TauCeti.Analysis.Green.Jordan

import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.Analysis.Green.Winding

/-!
# Classical Kelvin–Stokes Theorem on Parametric Surface Patches in $\mathbb{R}^3$

This module develops the three-dimensional Euclidean cross-product calculus on
`EuclideanSpace ℝ (Fin 3)`, classical product and curl-cross identities for
`IncompressibleNavierStokes.spatialDiv`, `IncompressibleNavierStokes.vecCurl`, and
`IncompressibleNavierStokes.spatialConvection`, the pullback of ambient `1`-forms along parametric
surfaces $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ to the oriented complex parameter plane via
`Complex.orthonormalBasisOneI.repr`, the classical Kelvin–Stokes theorem on Jordan and circular
parametric surface patches with respect to `2`-dimensional Euclidean Hausdorff measure `μHE[2]`,
its conormal cross-product corollaries, and a concrete curved paraboloid-cap witness.

## Main declarations

- `ParametricSurface.vecCross`, `ParametricSurface.vecCrossCLM`,
  `ParametricSurface.inner_vecCross_left`, `ParametricSurface.vecCross_vecCross`,
  `ParametricSurface.norm_vecCross_sq`, `HasFDerivAt.vecCross`, `HasDerivAt.vecCross`,
  `DifferentiableAt.vecCross`, `ContDiff.vecCross`, `ContDiffAt.vecCross`, `ContDiffOn.vecCross`,
  `ParametricSurface.normalCross_eq_vecCross`,
  `ParametricSurface.surfaceAreaElement_smul_unitNormal`.
- `ParametricSurface.spatialDiv_smul_field`, `ParametricSurface.vecCurl_smul_field`,
  `ParametricSurface.spatialDiv_vecCross`, `ParametricSurface.vecCurl_vecCross`,
  `ParametricSurface.inner_vecCurl_vecCross_left`,
  `ParametricSurface.inner_spatialConvection_self_eq_zero_of_norm_sq_eventuallyEq`.
- `ParametricSurface.pullbackFormP`, `ParametricSurface.pullbackFormQ`,
  `ParametricSurface.contDiffOn_pullbackFormP`, `ParametricSurface.contDiffOn_pullbackFormQ`,
  `ParametricSurface.curl_pullbackForm_eq_inner_vecCurl_normalCross`,
  `ParametricSurface.deriv_comp_orthonormalBasisOneI_repr`,
  `ParametricSurface.circulationFun_pullbackForm_eq_inner_deriv`.
- `ParametricSurface.kelvin_stokes_jordan`, `ParametricSurface.kelvin_stokes_disc`,
  `ParametricSurface.kelvin_stokes_vecCross_jordan`,
  `ParametricSurface.kelvin_stokes_vecCross_disc`.
- `ParametricSurface.paraboloidCap`, `ParametricSurface.contDiff_paraboloidCap`,
  `ParametricSurface.injective_paraboloidCap`, `ParametricSurface.normalCross_paraboloidCap`,
  `ParametricSurface.one_le_surfaceAreaElement_paraboloidCap`,
  `ParametricSurface.paraboloidNormalField`, `ParametricSurface.contDiff_paraboloidNormalField`,
  `ParametricSurface.norm_paraboloidNormalField`,
  `ParametricSurface.paraboloidNormalField_comp_paraboloidCap`,
  `ParametricSurface.integral_circulation_paraboloidCap_circleMap`,
  `ParametricSurface.integral_vecCurl_paraboloidCap_ball`,
  `ParametricSurface.paraboloidCap_kelvin_stokes_witness`.
-/

@[expose] public section

open Filter Function IncompressibleNavierStokes InnerProductSpace Matrix MeasureTheory Metric Set
  TauCeti WithLp
open scoped ContDiff Gradient Matrix RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Euclidean 3-space cross product and continuous bilinear calculus -/

section VecCross

/-- The right-handed Euclidean cross product `u × v` on `EuclideanSpace ℝ (Fin 3)`, lifting
`Matrix.crossProduct` (`⨯₃`) through `WithLp.toLp 2`. -/
def vecCross (u v : ℝ³) : ℝ³ := toLp 2 (ofLp u ⨯₃ ofLp v)

/-- Defining formula for `ParametricSurface.vecCross`. -/
theorem vecCross_def (u v : ℝ³) : vecCross u v = toLp 2 (ofLp u ⨯₃ ofLp v) := rfl

private lemma ofLp_vecCross (u v : ℝ³) : ofLp (vecCross u v) = ofLp u ⨯₃ ofLp v := rfl

private lemma inner_eq_dot3 (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- First coordinate `(u × v)₀ = u₁ v₂ - u₂ v₁` of `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_apply_zero (u v : ℝ³) : vecCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

/-- Second coordinate `(u × v)₁ = u₂ v₀ - u₀ v₂` of `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_apply_one (u v : ℝ³) : vecCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

/-- Third coordinate `(u × v)₂ = u₀ v₁ - u₁ v₀` of `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_apply_two (u v : ℝ³) : vecCross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Left zero absorption `0 × v = 0` for `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_zero_left (v : ℝ³) : vecCross 0 v = 0 := by ext i; fin_cases i <;> simp

/-- Right zero absorption `u × 0 = 0` for `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_zero_right (u : ℝ³) : vecCross u 0 = 0 := by ext i; fin_cases i <;> simp

/-- Self-annihilation `u × u = 0` for `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_self (u : ℝ³) : vecCross u u = 0 := by ext i; fin_cases i <;> simp <;> ring

/-- Anticommutativity `u × v = -(v × u)` of `ParametricSurface.vecCross`. -/
theorem vecCross_anticomm (u v : ℝ³) : vecCross u v = -vecCross v u := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left additivity `(u + v) × w = u × w + v × w` of `ParametricSurface.vecCross`. -/
theorem vecCross_add_left (u v w : ℝ³) : vecCross (u + v) w = vecCross u w + vecCross v w := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity `u × (v + w) = u × v + u × w` of `ParametricSurface.vecCross`. -/
theorem vecCross_add_right (u v w : ℝ³) : vecCross u (v + w) = vecCross u v + vecCross u w := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left subtractivity `(u - v) × w = u × w - v × w` of `ParametricSurface.vecCross`. -/
theorem vecCross_sub_left (u v w : ℝ³) : vecCross (u - v) w = vecCross u w - vecCross v w := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right subtractivity `u × (v - w) = u × v - u × w` of `ParametricSurface.vecCross`. -/
theorem vecCross_sub_right (u v w : ℝ³) : vecCross u (v - w) = vecCross u v - vecCross u w := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left scalar linearity `(c • u) × v = c • (u × v)` of `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_smul_left (c : ℝ) (u v : ℝ³) : vecCross (c • u) v = c • vecCross u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right scalar linearity `u × (c • v) = c • (u × v)` of `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_smul_right (c : ℝ) (u v : ℝ³) : vecCross u (c • v) = c • vecCross u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left negation `(-u) × v = -(u × v)` of `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_neg_left (u v : ℝ³) : vecCross (-u) v = -vecCross u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right negation `u × (-v) = -(u × v)` of `ParametricSurface.vecCross`. -/
@[simp, grind =]
theorem vecCross_neg_right (u v : ℝ³) : vecCross u (-v) = -vecCross u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Orthogonality `⟪u × v, u⟫ = 0` of `vecCross u v` to its first factor. -/
@[simp, grind =]
theorem inner_vecCross_self_left (u v : ℝ³) : ⟪vecCross u v, u⟫ = 0 := by
  rw [real_inner_comm, inner_eq_dot3, ofLp_vecCross, dot_self_cross]

/-- Orthogonality `⟪u × v, v⟫ = 0` of `vecCross u v` to its second factor. -/
@[simp, grind =]
theorem inner_vecCross_self_right (u v : ℝ³) : ⟪vecCross u v, v⟫ = 0 := by
  rw [real_inner_comm, inner_eq_dot3, ofLp_vecCross, dot_cross_self]

/-- Symmetric orthogonality `⟪u, u × v⟫ = 0`. -/
@[simp, grind =]
theorem inner_self_vecCross_left (u v : ℝ³) : ⟪u, vecCross u v⟫ = 0 := by
  rw [real_inner_comm, inner_vecCross_self_left]

/-- Symmetric orthogonality `⟪v, u × v⟫ = 0`. -/
@[simp, grind =]
theorem inner_self_vecCross_right (u v : ℝ³) : ⟪v, vecCross u v⟫ = 0 := by
  rw [real_inner_comm, inner_vecCross_self_right]

/-- **Cyclic scalar triple product identity.** For all `u, v, w : ℝ³`,
`⟪vecCross u v, w⟫ = ⟪u, vecCross v w⟫`. -/
theorem inner_vecCross_left (u v w : ℝ³) : ⟪vecCross u v, w⟫ = ⟪u, vecCross v w⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    vecCross_apply_zero, vecCross_apply_one, vecCross_apply_two]
  ring

/-- Symmetric form of the cyclic scalar triple product identity:
`⟪u, vecCross v w⟫ = ⟪vecCross u v, w⟫`. -/
theorem inner_vecCross_right (u v w : ℝ³) : ⟪u, vecCross v w⟫ = ⟪vecCross u v, w⟫ :=
  (inner_vecCross_left u v w).symm

/-- **Vector triple product (BAC–CAB) identity.** For all `u, v, w : ℝ³`,
`u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem vecCross_vecCross (u v w : ℝ³) :
    vecCross u (vecCross v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul' (ofLp u) (ofLp v) (ofLp w)) i
  simpa [inner_eq_dot3, ofLp_vecCross, dotProduct_comm (ofLp v) (ofLp u)] using h

/-- **Binet–Cauchy identity** for `ParametricSurface.vecCross`. -/
theorem inner_vecCross_vecCross (u v w x : ℝ³) :
    ⟪vecCross u v, vecCross w x⟫ = ⟪u, w⟫ * ⟪v, x⟫ - ⟪u, x⟫ * ⟪v, w⟫ := by
  simp only [inner_eq_dot3, ofLp_vecCross, cross_dot_cross]

/-- **Lagrange's norm identity.** For all `u, v : ℝ³`,
`‖vecCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2`. -/
theorem norm_vecCross_sq (u v : ℝ³) :
    ‖vecCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vecCross_vecCross, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- The Euclidean cross product on `ℝ³` bundled as a continuous `ℝ`-bilinear map
`ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³` of operator norm at most `1`. -/
def vecCrossCLM : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ vecCross u v
          map_add' := fun v w ↦ vecCross_add_right u v w
          map_smul' := fun c v ↦ by simp }
      map_add' := fun u v ↦ by ext w i; simp [vecCross_add_left]
      map_smul' := fun c u ↦ by ext w i; simp }
    1 fun u v ↦ (abs_le_of_sq_le_sq'
      (by change ‖vecCross u v‖ ^ 2 ≤ _; rw [norm_vecCross_sq]; nlinarith [sq_nonneg ⟪u, v⟫])
      (by positivity)).2

/-- Defining formula for `ParametricSurface.vecCrossCLM`. -/
theorem vecCrossCLM_def :
    vecCrossCLM = LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ vecCross u v
            map_add' := fun v w ↦ vecCross_add_right u v w
            map_smul' := fun c v ↦ by simp }
        map_add' := fun u v ↦ by ext w i; simp [vecCross_add_left]
        map_smul' := fun c u ↦ by ext w i; simp }
      1 fun u v ↦ (abs_le_of_sq_le_sq'
        (by change ‖vecCross u v‖ ^ 2 ≤ _; rw [norm_vecCross_sq]; nlinarith [sq_nonneg ⟪u, v⟫])
        (by positivity)).2 := rfl

/-- Evaluation of `ParametricSurface.vecCrossCLM` on vectors `u, v : ℝ³`. -/
@[simp, grind =]
theorem vecCrossCLM_apply (u v : ℝ³) : vecCrossCLM u v = vecCross u v := rfl

end VecCross

end ParametricSurface

section VecCrossCalculus

open ParametricSurface

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Fréchet derivative product rule for `ParametricSurface.vecCross`. -/
theorem HasFDerivAt.vecCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ³} {f' g' : E →L[ℝ] ℝ³} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ vecCross (f y) (g y))
      ((vecCrossCLM.flip (g x)).comp f' + (vecCrossCLM (f x)).comp g') x := by
  have h := vecCrossCLM.hasFDerivAt_of_bilinear hf hg
  have heq : vecCrossCLM.precompR E (f x) g' + vecCrossCLM.precompL E f' (g x) =
      (vecCrossCLM.flip (g x)).comp f' + (vecCrossCLM (f x)).comp g' := by
    ext v; simp [add_comm]
  rwa [heq] at h

/-- One-variable Leibniz differentiation rule for `ParametricSurface.vecCross`. -/
theorem HasDerivAt.vecCross {f g : ℝ → ℝ³} {f' g' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vecCross (f s) (g s))
      (vecCross f' (g t) + vecCross (f t) g') t := by
  simpa using (hf.hasFDerivAt.vecCross hg.hasFDerivAt).hasDerivAt

/-- Differentiability at a point is preserved by `ParametricSurface.vecCross`. -/
theorem DifferentiableAt.vecCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ³} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ vecCross (f y) (g y)) x :=
  (hf.hasFDerivAt.vecCross hg.hasFDerivAt).differentiableAt

/-- `C^n` smoothness is preserved by `ParametricSurface.vecCross`. -/
theorem ContDiff.vecCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ³} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ vecCross (f x) (g x)) :=
  (vecCrossCLM.contDiff.comp hf).clm_apply hg

/-- Pointwise `C^n` smoothness (`ContDiffAt`) is preserved by `ParametricSurface.vecCross`. -/
theorem ContDiffAt.vecCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ³} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ vecCross (f y) (g y)) x :=
  (vecCrossCLM.contDiff.contDiffAt.comp x hf).clm_apply hg

/-- `C^n` smoothness on a subset (`ContDiffOn`) is preserved by `ParametricSurface.vecCross`. -/
theorem ContDiffOn.vecCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ³} {s : Set E}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (fun x ↦ vecCross (f x) (g x)) s :=
  (vecCrossCLM.contDiff.comp_contDiffOn hf).clm_apply hg

end VecCrossCalculus

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section VecCrossSurfaceBridge

/-- Bridge identifying `ParametricSurface.normalCross σ p` with the cross product
`vecCross (paramTangent σ p 0) (paramTangent σ p 1)`. -/
theorem normalCross_eq_vecCross (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross σ p = vecCross (paramTangent σ p 0) (paramTangent σ p 1) := by
  rw [normalCross_def, vecCross_def]

/-- At any regular parameter `p` (`surfaceAreaElement σ p ≠ 0`), scaling `unitNormal σ p` by
`surfaceAreaElement σ p` recovers the unnormalized normal `normalCross σ p`. -/
theorem surfaceAreaElement_smul_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : surfaceAreaElement σ p ≠ 0) :
    surfaceAreaElement σ p • unitNormal σ p = normalCross σ p := by
  rw [unitNormal_def, ← surfaceAreaElement_def, smul_smul, mul_inv_cancel₀ h, one_smul]

end VecCrossSurfaceBridge

/-! ### Three-dimensional vector calculus product and curl-cross identities -/

section VectorCalculusIdentities

private lemma differentiableAt_coord3 {w : ℝ³ → ℝ³} {x : ℝ³}
    (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ w y i) x :=
  ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).differentiableAt).comp x hw

private lemma fderiv_coord3_eq_apply {w : ℝ³ → ℝ³} {x : ℝ³}
    (hw : DifferentiableAt ℝ w x) (i : Fin 3) (h : ℝ³) :
    fderiv ℝ (fun y ↦ w y i) x h = fderiv ℝ w x h i :=
  congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L h)
    (((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x hw.hasFDerivAt).fderiv)

private lemma gradient_coord3_eq_fderiv (φ : ℝ³ → ℝ) (x : ℝ³) (i : Fin 3) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) := by
  have hi : gradient φ x i = ⟪gradient φ x, EuclideanSpace.single i (1 : ℝ)⟫ := by
    rw [PiLp.inner_apply]; simp
  rw [hi, inner_gradient_left]

private lemma spatialConvection_coord_eq_sum {a b : ℝ³ → ℝ³} {x : ℝ³}
    (hb : DifferentiableAt ℝ b x) (i : Fin 3) :
    spatialConvection a b x i =
      ∑ j : Fin 3, a x j * fderiv ℝ (fun y ↦ b y i) x (EuclideanSpace.single j (1 : ℝ)) := by
  rw [spatialConvection_apply, real_inner_comm, inner_gradient_left]
  have ha : ∑ j : Fin 3, a x j • EuclideanSpace.single j (1 : ℝ) = a x := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (a x)
  conv_lhs => rw [← ha]
  simp [map_sum, map_smul, fderiv_coord3_eq_apply hb i]

private lemma spatialConvection_eq_fderiv_apply {a b : ℝ³ → ℝ³} {x : ℝ³}
    (hb : DifferentiableAt ℝ b x) :
    spatialConvection a b x = fderiv ℝ b x (a x) := by
  ext i
  rw [spatialConvection_apply, real_inner_comm, inner_gradient_left,
    fderiv_coord3_eq_apply hb i (a x)]

private lemma fderiv_smul_coord3 {φ : ℝ³ → ℝ} {v : ℝ³ → ℝ³} {x : ℝ³}
    (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) (i j : Fin 3) :
    fderiv ℝ (fun y ↦ φ y * v y i) x (EuclideanSpace.single j (1 : ℝ)) =
      gradient φ x j * v x i +
        φ x * fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j (1 : ℝ)) := by
  have hm := (hφ.hasFDerivAt.fun_mul (differentiableAt_coord3 hv i).hasFDerivAt).fderiv
  have happ := congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ))) hm
  simp only [add_apply, smul_apply, smul_eq_mul] at happ
  rw [happ, gradient_coord3_eq_fderiv]
  ring

/-- **Divergence of a scalar-multiplied vector field.** If `φ : ℝ³ → ℝ` and `v : ℝ³ → ℝ³` are
differentiable at `x`, then
`spatialDiv (fun y ↦ φ y • v y) x = ⟪gradient φ x, v x⟫ + φ x * spatialDiv v x`. -/
theorem spatialDiv_smul_field {φ : ℝ³ → ℝ} {v : ℝ³ → ℝ³} {x : ℝ³}
    (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ φ y • v y) x = ⟪gradient φ x, v x⟫ + φ x * spatialDiv v x := by
  simp only [spatialDiv_apply, PiLp.smul_apply, smul_eq_mul, fderiv_smul_coord3 hφ hv,
    PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- **Curl of a scalar-multiplied vector field.** If `φ : ℝ³ → ℝ` and `v : ℝ³ → ℝ³` are
differentiable at `x`, then
`vecCurl (fun y ↦ φ y • v y) x = φ x • vecCurl v x + vecCross (gradient φ x) (v x)`. -/
theorem vecCurl_smul_field {φ : ℝ³ → ℝ} {v : ℝ³ → ℝ³} {x : ℝ³}
    (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) :
    vecCurl (fun y ↦ φ y • v y) x = φ x • vecCurl v x + vecCross (gradient φ x) (v x) := by
  ext m
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vecCurl_apply, curlIndexPair_zero,
      curlIndexPair_one, curlIndexPair_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecCross_apply_zero, vecCross_apply_one, vecCross_apply_two, fderiv_smul_coord3 hφ hv] <;>
    ring

private lemma fderiv_vecCross_coord {u v : ℝ³ → ℝ³} {x : ℝ³}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (a b j : Fin 3) :
    fderiv ℝ (fun y ↦ u y a * v y b - u y b * v y a) x (EuclideanSpace.single j (1 : ℝ)) =
      fderiv ℝ (fun y ↦ u y a) x (EuclideanSpace.single j (1 : ℝ)) * v x b +
        u x a * fderiv ℝ (fun y ↦ v y b) x (EuclideanSpace.single j (1 : ℝ)) -
        (fderiv ℝ (fun y ↦ u y b) x (EuclideanSpace.single j (1 : ℝ)) * v x a +
          u x b * fderiv ℝ (fun y ↦ v y a) x (EuclideanSpace.single j (1 : ℝ))) := by
  have h1 := (differentiableAt_coord3 hu a).hasFDerivAt.fun_mul
    (differentiableAt_coord3 hv b).hasFDerivAt
  have h2 := (differentiableAt_coord3 hu b).hasFDerivAt.fun_mul
    (differentiableAt_coord3 hv a).hasFDerivAt
  have happ := congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ)))
    (h1.fun_sub h2).fderiv
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at happ
  rw [happ]
  ring

/-- **Divergence of a cross product.** If `u, v : ℝ³ → ℝ³` are differentiable at `x`, then
`spatialDiv (fun y ↦ vecCross (u y) (v y)) x = ⟪vecCurl u x, v x⟫ - ⟪u x, vecCurl v x⟫`. -/
theorem spatialDiv_vecCross {u v : ℝ³ → ℝ³} {x : ℝ³}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ vecCross (u y) (v y)) x =
      ⟪vecCurl u x, v x⟫ - ⟪u x, vecCurl v x⟫ := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  simp only [vecCross_apply_zero, vecCross_apply_one, vecCross_apply_two,
    fderiv_vecCross_coord hu hv, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]
  ring

/-- **Curl of a cross product.** If `u, v : ℝ³ → ℝ³` are differentiable at `x`, then
`vecCurl (fun y ↦ vecCross (u y) (v y)) x` equals
`spatialDiv v x • u x - spatialDiv u x • v x + spatialConvection v u x - spatialConvection u v x`.
-/
theorem vecCurl_vecCross {u v : ℝ³ → ℝ³} {x : ℝ³}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecCurl (fun y ↦ vecCross (u y) (v y)) x =
      spatialDiv v x • u x - spatialDiv u x • v x +
        spatialConvection v u x - spatialConvection u v x := by
  ext m
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vecCurl_apply, curlIndexPair_zero,
      curlIndexPair_one, curlIndexPair_two, vecCross_apply_zero, vecCross_apply_one,
      vecCross_apply_two, fderiv_vecCross_coord hu hv, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, spatialDiv_apply, spatialConvection_coord_eq_sum hu,
      spatialConvection_coord_eq_sum hv, Fin.sum_univ_three] <;>
    ring

/-- **Projection of `vecCurl (vecCross k v)` onto `k`.** If `k, v : ℝ³ → ℝ³` are differentiable
at `x`, then `⟪vecCurl (fun y ↦ vecCross (k y) (v y)) x, k x⟫` equals
`‖k x‖ ^ 2 * spatialDiv v x - ⟪k x, v x⟫ * spatialDiv k x -
(⟪k x, spatialConvection k v x⟫ - ⟪k x, spatialConvection v k x⟫)`. -/
theorem inner_vecCurl_vecCross_left {k v : ℝ³ → ℝ³} {x : ℝ³}
    (hk : DifferentiableAt ℝ k x) (hv : DifferentiableAt ℝ v x) :
    ⟪vecCurl (fun y ↦ vecCross (k y) (v y)) x, k x⟫ =
      ‖k x‖ ^ 2 * spatialDiv v x - ⟪k x, v x⟫ * spatialDiv k x -
        (⟪k x, spatialConvection k v x⟫ - ⟪k x, spatialConvection v k x⟫) := by
  rw [vecCurl_vecCross hk hv, inner_sub_left, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm (v x) (k x), real_inner_comm (spatialConvection v k x) (k x),
    real_inner_comm (spatialConvection k v x) (k x)]
  ring

/-- **Orthogonality of convection along a locally constant-norm vector field.** If `‖k y‖ ^ 2`
is eventually constant on a neighborhood of `x` and `k` is differentiable at `x`, then
`⟪k x, spatialConvection v k x⟫ = 0` for every vector field `v`. -/
theorem inner_spatialConvection_self_eq_zero_of_norm_sq_eventuallyEq
    {k v : ℝ³ → ℝ³} {x : ℝ³} {c : ℝ}
    (hnorm : (fun y ↦ ‖k y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ c)
    (hk : DifferentiableAt ℝ k x) :
    ⟪k x, spatialConvection v k x⟫ = 0 := by
  have heq : (fun y ↦ ⟪k y, k y⟫) =ᶠ[𝓝 x] fun _ ↦ c := by
    simpa only [real_inner_self_eq_norm_sq] using hnorm
  have hd0 := (hasFDerivAt_const (𝕜 := ℝ) c x).congr_of_eventuallyEq heq
  have hzero : ⟪k x, fderiv ℝ k x (v x)⟫ + ⟪fderiv ℝ k x (v x), k x⟫ = 0 := by
    rw [← fderiv_inner_apply ℝ hk hk (v x), hd0.fderiv, zero_apply]
  rw [real_inner_comm (k x) (fderiv ℝ k x (v x))] at hzero
  rw [spatialConvection_eq_fderiv_apply hk]
  linarith

end VectorCalculusIdentities

/-! ### Parametric surface 1-form pullback and pointwise curl identity -/

section PullbackForm

/-- Horizontal coefficient `P(z) = ⟪F(σ(e(z))), ∂₀σ(e(z))⟫` of the pullback tangential `1`-form
on `ℂ`, where `e = Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] ℝ²`. -/
def pullbackFormP (σ : ℝ² → ℝ³) (F : ℝ³ → ℝ³) (z : ℂ) : ℝ :=
  ⟪F (σ (Complex.orthonormalBasisOneI.repr z)),
    paramTangent σ (Complex.orthonormalBasisOneI.repr z) 0⟫

/-- Defining formula for `ParametricSurface.pullbackFormP`. -/
theorem pullbackFormP_def (σ : ℝ² → ℝ³) (F : ℝ³ → ℝ³) :
    pullbackFormP σ F = fun z ↦
      ⟪F (σ (Complex.orthonormalBasisOneI.repr z)),
        paramTangent σ (Complex.orthonormalBasisOneI.repr z) 0⟫ := rfl

/-- Evaluation of `ParametricSurface.pullbackFormP` at `z : ℂ`. -/
@[simp, grind =]
theorem pullbackFormP_apply (σ : ℝ² → ℝ³) (F : ℝ³ → ℝ³) (z : ℂ) :
    pullbackFormP σ F z =
      ⟪F (σ (Complex.orthonormalBasisOneI.repr z)),
        paramTangent σ (Complex.orthonormalBasisOneI.repr z) 0⟫ := rfl

/-- Vertical coefficient `Q(z) = ⟪F(σ(e(z))), ∂₁σ(e(z))⟫` of the pullback tangential `1`-form
on `ℂ`, where `e = Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] ℝ²`. -/
def pullbackFormQ (σ : ℝ² → ℝ³) (F : ℝ³ → ℝ³) (z : ℂ) : ℝ :=
  ⟪F (σ (Complex.orthonormalBasisOneI.repr z)),
    paramTangent σ (Complex.orthonormalBasisOneI.repr z) 1⟫

/-- Defining formula for `ParametricSurface.pullbackFormQ`. -/
theorem pullbackFormQ_def (σ : ℝ² → ℝ³) (F : ℝ³ → ℝ³) :
    pullbackFormQ σ F = fun z ↦
      ⟪F (σ (Complex.orthonormalBasisOneI.repr z)),
        paramTangent σ (Complex.orthonormalBasisOneI.repr z) 1⟫ := rfl

/-- Evaluation of `ParametricSurface.pullbackFormQ` at `z : ℂ`. -/
@[simp, grind =]
theorem pullbackFormQ_apply (σ : ℝ² → ℝ³) (F : ℝ³ → ℝ³) (z : ℂ) :
    pullbackFormQ σ F z =
      ⟪F (σ (Complex.orthonormalBasisOneI.repr z)),
        paramTangent σ (Complex.orthonormalBasisOneI.repr z) 1⟫ := rfl

private lemma repr_one_eq_single_zero :
    Complex.orthonormalBasisOneI.repr (1 : ℂ) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]

private lemma repr_I_eq_single_one :
    Complex.orthonormalBasisOneI.repr Complex.I = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]

private lemma contDiffOn_pullbackForm_coord {σ : ℝ² → ℝ³} {F : ℝ³ → ℝ³} {U : Set ℂ} {V : Set ℝ³}
    (hU : IsOpen U) (hσ : ContDiffOn ℝ 2 σ (Complex.orthonormalBasisOneI.repr '' U))
    (hmaps : σ '' (Complex.orthonormalBasisOneI.repr '' U) ⊆ V)
    (hF : ContDiffOn ℝ 1 F V) (j : Fin 2) :
    ContDiffOn ℝ 1
      (fun z : ℂ ↦ ⟪F (σ (Complex.orthonormalBasisOneI.repr z)),
        paramTangent σ (Complex.orthonormalBasisOneI.repr z) j⟫) U := by
  let e := Complex.orthonormalBasisOneI.repr
  have hUe : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have he_cd : ContDiffOn ℝ 1 (⇑e) U := e.contDiff.contDiffOn
  have hFσe : ContDiffOn ℝ 1 (fun z ↦ F (σ (e z))) U :=
    (hF.comp (hσ.of_le (by norm_num)) (mapsTo_iff_image_subset.mpr hmaps)).comp
      he_cd (mapsTo_image e U)
  have htang : ContDiffOn ℝ 1 (fun p ↦ paramTangent σ p j) (e '' U) := by
    simpa only [paramTangent_def] using
      (hσ.fderiv_of_isOpen hUe (by norm_num)).clm_apply contDiffOn_const
  exact hFσe.inner ℝ (htang.comp he_cd (mapsTo_image e U))

/-- `C¹` regularity of `pullbackFormP σ F` on an open set `U ⊆ ℂ` when `σ` is `C²` on `e '' U`
and `F` is `C¹` on a set `V ⊆ ℝ³` containing `σ '' (e '' U)`. -/
theorem contDiffOn_pullbackFormP {σ : ℝ² → ℝ³} {F : ℝ³ → ℝ³} {U : Set ℂ} {V : Set ℝ³}
    (hU : IsOpen U) (hσ : ContDiffOn ℝ 2 σ (Complex.orthonormalBasisOneI.repr '' U))
    (hmaps : σ '' (Complex.orthonormalBasisOneI.repr '' U) ⊆ V)
    (hF : ContDiffOn ℝ 1 F V) :
    ContDiffOn ℝ 1 (pullbackFormP σ F) U :=
  contDiffOn_pullbackForm_coord hU hσ hmaps hF 0

/-- `C¹` regularity of `pullbackFormQ σ F` on an open set `U ⊆ ℂ` when `σ` is `C²` on `e '' U`
and `F` is `C¹` on a set `V ⊆ ℝ³` containing `σ '' (e '' U)`. -/
theorem contDiffOn_pullbackFormQ {σ : ℝ² → ℝ³} {F : ℝ³ → ℝ³} {U : Set ℂ} {V : Set ℝ³}
    (hU : IsOpen U) (hσ : ContDiffOn ℝ 2 σ (Complex.orthonormalBasisOneI.repr '' U))
    (hmaps : σ '' (Complex.orthonormalBasisOneI.repr '' U) ⊆ V)
    (hF : ContDiffOn ℝ 1 F V) :
    ContDiffOn ℝ 1 (pullbackFormQ σ F) U :=
  contDiffOn_pullbackForm_coord hU hσ hmaps hF 1

private lemma inner_fderiv_sub_eq_inner_vecCurl_vecCross {F : ℝ³ → ℝ³} {x : ℝ³}
    (hF : DifferentiableAt ℝ F x) (u v : ℝ³) :
    ⟪fderiv ℝ F x u, v⟫ - ⟪fderiv ℝ F x v, u⟫ = ⟪vecCurl F x, vecCross u v⟫ := by
  have hexp : ∀ (w : ℝ³) (m : Fin 3),
      fderiv ℝ F x w m =
        ∑ k : Fin 3, w k * fderiv ℝ (fun y ↦ F y m) x (EuclideanSpace.single k (1 : ℝ)) := by
    intro w m
    rw [← fderiv_coord3_eq_apply hF m w]
    have hw : ∑ k : Fin 3, w k • EuclideanSpace.single k (1 : ℝ) = w := by
      simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
    conv_lhs => rw [← hw]
    simp [map_sum, map_smul]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, hexp,
    vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
    vecCross_apply_zero, vecCross_apply_one, vecCross_apply_two]
  ring

private lemma hasFDerivAt_pullback_coord {σ : ℝ² → ℝ³} {F : ℝ³ → ℝ³} {z : ℂ}
    (hσ : ContDiffAt ℝ 2 σ (Complex.orthonormalBasisOneI.repr z))
    (hF : DifferentiableAt ℝ F (σ (Complex.orthonormalBasisOneI.repr z))) (j : Fin 2) :
    DifferentiableAt ℝ
      (fun w : ℂ ↦ ⟪F (σ (Complex.orthonormalBasisOneI.repr w)),
        paramTangent σ (Complex.orthonormalBasisOneI.repr w) j⟫) z ∧
      ∀ v : ℂ,
        fderiv ℝ (fun w : ℂ ↦ ⟪F (σ (Complex.orthonormalBasisOneI.repr w)),
          paramTangent σ (Complex.orthonormalBasisOneI.repr w) j⟫) z v =
          ⟪fderiv ℝ F (σ (Complex.orthonormalBasisOneI.repr z))
              (fderiv ℝ σ (Complex.orthonormalBasisOneI.repr z)
                (Complex.orthonormalBasisOneI.repr v)),
            paramTangent σ (Complex.orthonormalBasisOneI.repr z) j⟫ +
          ⟪F (σ (Complex.orthonormalBasisOneI.repr z)),
            fderiv ℝ (fun q ↦ paramTangent σ q j) (Complex.orthonormalBasisOneI.repr z)
              (Complex.orthonormalBasisOneI.repr v)⟫ := by
  let e := Complex.orthonormalBasisOneI.repr
  let p := e z
  have hσ_diff : DifferentiableAt ℝ σ p := hσ.differentiableAt (by norm_num)
  have hf1 : HasFDerivAt (fun w : ℂ ↦ F (σ (e w)))
      ((fderiv ℝ F (σ p)).comp ((fderiv ℝ σ p).comp (e : ℂ →L[ℝ] ℝ²))) z :=
    hF.hasFDerivAt.comp z (hσ_diff.hasFDerivAt.comp z e.hasFDerivAt)
  have htang_diff : DifferentiableAt ℝ (fun q ↦ paramTangent σ q j) p := by
    simpa only [paramTangent_def] using
      (hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j (1 : ℝ))).differentiableAt
  have hg1 : HasFDerivAt ((fun q ↦ paramTangent σ q j) ∘ ⇑e)
      ((fderiv ℝ (fun q ↦ paramTangent σ q j) p).comp (e : ℂ →L[ℝ] ℝ²)) z :=
    htang_diff.hasFDerivAt.comp z e.hasFDerivAt
  refine ⟨hf1.differentiableAt.inner ℝ hg1.differentiableAt, fun v ↦ ?_⟩
  have hev : ((e : ℂ →L[ℝ] ℝ²) v) = e v := rfl
  change fderiv ℝ (fun w ↦ ⟪F (σ (e w)), ((fun q ↦ paramTangent σ q j) ∘ ⇑e) w⟫) z v = _
  rw [fderiv_inner_apply ℝ hf1.differentiableAt hg1.differentiableAt v, hf1.fderiv, hg1.fderiv]
  simp only [e, p, Function.comp_apply, ContinuousLinearMap.comp_apply, hev]
  linarith

/-- **Pointwise pullback curl identity.** At any parameter `z : ℂ` where `σ` is `C²` at
`e(z) = Complex.orthonormalBasisOneI.repr z` and `F` is differentiable at `σ(e(z))`, the planar
curl of `(pullbackFormP σ F, pullbackFormQ σ F)` equals
`⟪vecCurl F (σ (e z)), normalCross σ (e z)⟫`. -/
theorem curl_pullbackForm_eq_inner_vecCurl_normalCross {σ : ℝ² → ℝ³} {F : ℝ³ → ℝ³} {z : ℂ}
    (hσ : ContDiffAt ℝ 2 σ (Complex.orthonormalBasisOneI.repr z))
    (hF : DifferentiableAt ℝ F (σ (Complex.orthonormalBasisOneI.repr z))) :
    TauCeti.Green.curl (pullbackFormP σ F) (pullbackFormQ σ F) z =
      ⟪vecCurl F (σ (Complex.orthonormalBasisOneI.repr z)),
        normalCross σ (Complex.orthonormalBasisOneI.repr z)⟫ := by
  let p := Complex.orthonormalBasisOneI.repr z
  obtain ⟨hdP, hfP⟩ := hasFDerivAt_pullback_coord hσ hF 0
  obtain ⟨hdQ, hfQ⟩ := hasFDerivAt_pullback_coord hσ hF 1
  rw [pullbackFormP_def, pullbackFormQ_def, TauCeti.Green.curl_eq_deriv_slices hdP hdQ,
    hdQ.hasFDerivAt.hasDerivAt_re_slice.deriv,
    hdP.hasFDerivAt.hasDerivAt_im_slice.deriv,
    hfQ 1, hfP Complex.I, repr_one_eq_single_zero, repr_I_eq_single_one,
    ← paramSecondDeriv_def, ← paramSecondDeriv_def, ← paramTangent_def, ← paramTangent_def,
    paramSecondDeriv_comm hσ 0 1]
  have hcancel :
      (⟪fderiv ℝ F (σ p) (paramTangent σ p 0), paramTangent σ p 1⟫ +
          ⟪F (σ p), paramSecondDeriv σ p 1 0⟫) -
        (⟪fderiv ℝ F (σ p) (paramTangent σ p 1), paramTangent σ p 0⟫ +
          ⟪F (σ p), paramSecondDeriv σ p 1 0⟫) =
        ⟪fderiv ℝ F (σ p) (paramTangent σ p 0), paramTangent σ p 1⟫ -
          ⟪fderiv ℝ F (σ p) (paramTangent σ p 1), paramTangent σ p 0⟫ := by ring
  rw [hcancel, inner_fderiv_sub_eq_inner_vecCurl_vecCross hF, ← normalCross_eq_vecCross]

/-- **Curve velocity pullback.** Along a differentiable planar curve `γ : ℝ → ℂ` composed with
`Complex.orthonormalBasisOneI.repr` and a differentiable surface parametrization `σ`, the ambient
velocity `deriv (σ ∘ e ∘ γ) t` expands in `paramTangent σ (e (γ t)) 0` and
`paramTangent σ (e (γ t)) 1` with coefficients `(deriv γ t).re` and `(deriv γ t).im`. -/
theorem deriv_comp_orthonormalBasisOneI_repr {γ : ℝ → ℂ} {σ : ℝ² → ℝ³} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t)
    (hσ : DifferentiableAt ℝ σ (Complex.orthonormalBasisOneI.repr (γ t))) :
    deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t =
      (deriv γ t).re • paramTangent σ (Complex.orthonormalBasisOneI.repr (γ t)) 0 +
        (deriv γ t).im • paramTangent σ (Complex.orthonormalBasisOneI.repr (γ t)) 1 := by
  let e := Complex.orthonormalBasisOneI.repr
  have heγ : HasDerivAt (e ∘ γ) (e (deriv γ t)) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hcomp : HasDerivAt (σ ∘ e ∘ γ) (fderiv ℝ σ (e (γ t)) (e (deriv γ t))) t :=
    hσ.hasFDerivAt.comp_hasDerivAt t heγ
  rw [hcomp.deriv, fderiv_apply_fin_two]
  simp [e, Complex.orthonormalBasisOneI_repr_apply]

/-- **Circulation integrand pullback.** When `γ` is differentiable at `t` and `σ` is
differentiable at `e (γ t)`, the planar circulation integrand of
`(pullbackFormP σ F, pullbackFormQ σ F)` along `γ` equals `⟪F (Γ t), deriv Γ t⟫` for
`Γ = σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ`. -/
theorem circulationFun_pullbackForm_eq_inner_deriv {γ : ℝ → ℂ} {σ : ℝ² → ℝ³} (F : ℝ³ → ℝ³)
    {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hσ : DifferentiableAt ℝ σ (Complex.orthonormalBasisOneI.repr (γ t))) :
    TauCeti.Green.circulationFun (pullbackFormP σ F) (pullbackFormQ σ F) γ t =
      ⟪F ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t),
        deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t⟫ := by
  rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.oneForm_apply,
    pullbackFormP_apply, pullbackFormQ_apply, deriv_comp_orthonormalBasisOneI_repr hγ hσ,
    Function.comp_apply, Function.comp_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

end PullbackForm

/-! ### Classical Kelvin–Stokes theorems on parametric surface patches (`μHE[2]`) -/

section KelvinStokes

private lemma surface_curl_pullback_bridge {σ : ℝ² → ℝ³} {F N : ℝ³ → ℝ³}
    {U D : Set ℂ} {V : Set ℝ³}
    (hU : IsOpen U) (hD : MeasurableSet D) (hDU : D ⊆ U) (hV : IsOpen V)
    (hmaps : σ '' (Complex.orthonormalBasisOneI.repr '' U) ⊆ V)
    (hσ : ContDiffOn ℝ 2 σ (Complex.orthonormalBasisOneI.repr '' U))
    (hF : ContDiffOn ℝ 1 F V)
    (hσ_inj : Set.InjOn σ (Complex.orthonormalBasisOneI.repr '' D))
    (hreg : ∀ ξ ∈ Complex.orthonormalBasisOneI.repr '' D, surfaceAreaElement σ ξ ≠ 0)
    (hN : ∀ ξ ∈ Complex.orthonormalBasisOneI.repr '' D, N (σ ξ) = unitNormal σ ξ)
    (hcurl_int : IntegrableOn (TauCeti.Green.curl (pullbackFormP σ F) (pullbackFormQ σ F)) D) :
    IntegrableOn (fun x ↦ ⟪vecCurl F x, N x⟫)
        (σ '' (Complex.orthonormalBasisOneI.repr '' D)) μHE[2] ∧
      (∫ z in D, TauCeti.Green.curl (pullbackFormP σ F) (pullbackFormQ σ F) z) =
        ∫ x in σ '' (Complex.orthonormalBasisOneI.repr '' D), ⟪vecCurl F x, N x⟫ ∂μHE[2] := by
  let e := Complex.orthonormalBasisOneI.repr
  have he_emb : MeasurableEmbedding ⇑e := e.toHomeomorph.measurableEmbedding
  let E := e '' D
  let g : ℝ³ → ℝ := fun x ↦ ⟪vecCurl F x, N x⟫
  let φ : ℝ² → ℝ := fun ξ ↦ g (σ ξ) * surfaceAreaElement σ ξ
  have hUe : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have hE : MeasurableSet E := he_emb.measurableSet_image.mpr hD
  have hpre : e ⁻¹' E = D := Set.preimage_image_eq D e.injective
  have hEU : E ⊆ e '' U := Set.image_mono hDU
  have hdiff_σ : ∀ ξ ∈ E, DifferentiableAt ℝ σ ξ := fun ξ hξ ↦
    (hσ.contDiffAt (hUe.mem_nhds (hEU hξ))).differentiableAt (by norm_num)
  have hpt : ∀ z ∈ D,
      TauCeti.Green.curl (pullbackFormP σ F) (pullbackFormQ σ F) z = φ (e z) := by
    intro z hz
    have hze : e z ∈ E := mem_image_of_mem e hz
    have hσz : ContDiffAt ℝ 2 σ (e z) := hσ.contDiffAt (hUe.mem_nhds (hEU hze))
    have hFz : DifferentiableAt ℝ F (σ (e z)) :=
      (hF.differentiableOn one_ne_zero).differentiableAt
        (hV.mem_nhds (hmaps (mem_image_of_mem σ (hEU hze))))
    rw [curl_pullbackForm_eq_inner_vecCurl_normalCross hσz hFz,
      ← surfaceAreaElement_smul_unitNormal (hreg (e z) hze), ← hN (e z) hze,
      real_inner_smul_right, mul_comm]
  have hφ_int : IntegrableOn φ E := by
    rw [← e.measurePreserving.integrableOn_comp_preimage he_emb, hpre]
    exact hcurl_int.congr_fun hpt hD
  have hg_int : IntegrableOn g (σ '' E) μHE[2] :=
    (integrableOn_image_iff_integrableOn_mul_surfaceAreaElement
      hE hdiff_σ hreg hσ_inj g).mpr hφ_int
  refine ⟨hg_int, ?_⟩
  calc (∫ z in D, TauCeti.Green.curl (pullbackFormP σ F) (pullbackFormQ σ F) z)
      = ∫ z in e ⁻¹' E, φ (e z) := by rw [hpre]; exact setIntegral_congr_fun hD hpt
    _ = ∫ ξ in E, φ ξ := e.measurePreserving.setIntegral_preimage_emb he_emb φ E
    _ = ∫ x in σ '' E, g x ∂μHE[2] :=
        (integral_image_eq_integral_mul_surfaceAreaElement hE hdiff_σ hreg hσ_inj g).symm

/-- **Classical Kelvin–Stokes theorem for a Jordan parametric surface patch.** Let `γ : ℝ → ℂ` be
a simple closed absolutely continuous curve on `[a, b]` (`a < b`, `γ a = γ b`,
`InjOn γ (Ico a b)`), let `U ⊆ ℂ` be an open neighborhood of `filledHull (γ '' uIcc a b)`, let
`σ : ℝ² → ℝ³` be `C²` on `e '' U` (`e = Complex.orthonormalBasisOneI.repr`) and injective with
nonvanishing `surfaceAreaElement` on `E = e '' (filledHull C \ C)` (`C = γ '' uIcc a b`), let
`F : ℝ³ → ℝ³` be `C¹` on an open neighborhood `V` of `σ '' (e '' U)`, and let `N : ℝ³ → ℝ³` agree
with `unitNormal σ` along `E`. Then both the boundary circulation along `Γ = σ ∘ e ∘ γ` and the
`μHE[2]`-surface curl flux over `σ '' E` are integrable, and the circulation equals
`TauCeti.Contour.jordanSign γ a b` times the surface integral of `⟪vecCurl F x, N x⟫`. -/
theorem kelvin_stokes_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {V : Set ℝ³}
    {σ : ℝ² → ℝ³} {F N : ℝ³ → ℝ³}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hV : IsOpen V) (hmaps : σ '' (Complex.orthonormalBasisOneI.repr '' U) ⊆ V)
    (hσ : ContDiffOn ℝ 2 σ (Complex.orthonormalBasisOneI.repr '' U))
    (hF : ContDiffOn ℝ 1 F V)
    (hσ_inj : Set.InjOn σ
      (Complex.orthonormalBasisOneI.repr '' (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))))
    (hreg : ∀ ξ ∈ Complex.orthonormalBasisOneI.repr ''
      (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)), surfaceAreaElement σ ξ ≠ 0)
    (hN : ∀ ξ ∈ Complex.orthonormalBasisOneI.repr ''
      (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)), N (σ ξ) = unitNormal σ ξ) :
    IntervalIntegrable
      (fun t ↦ ⟪F ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t),
        deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t⟫) volume a b ∧
      IntegrableOn (fun x ↦ ⟪vecCurl F x, N x⟫)
        (σ '' (Complex.orthonormalBasisOneI.repr ''
          (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)))) μHE[2] ∧
      (∫ t in a..b, ⟪F ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t),
          deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t⟫) =
        (TauCeti.Contour.jordanSign γ a b : ℝ) *
          ∫ x in σ '' (Complex.orthonormalBasisOneI.repr ''
            (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))),
            ⟪vecCurl F x, N x⟫ ∂μHE[2] := by
  let e := Complex.orthonormalBasisOneI.repr
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have hUe : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have hD : MeasurableSet D :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  obtain ⟨hcirc_int, hcurl_int, hgreen⟩ :=
    TauCeti.Green.green_ac_jordan hab hγ hclosed hinj hU hregion
      (contDiffOn_pullbackFormP hU hσ hmaps hF) (contDiffOn_pullbackFormQ hU hσ hmaps hF)
  have hae_circ : ∀ᵐ t ∂volume, t ∈ uIoc a b →
      TauCeti.Green.circulationFun (pullbackFormP σ F) (pullbackFormQ σ F) γ t =
        ⟪F ((σ ∘ e ∘ γ) t), deriv (σ ∘ e ∘ γ) t⟫ := by
    filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
    have ht_cc : t ∈ uIcc a b := uIoc_subset_uIcc hmem
    have hγU : γ t ∈ U := (subset_filledHull.trans hregion) (mem_image_of_mem γ ht_cc)
    have hσ_diff : DifferentiableAt ℝ σ (e (γ t)) :=
      (hσ.contDiffAt (hUe.mem_nhds (mem_image_of_mem e hγU))).differentiableAt (by norm_num)
    exact circulationFun_pullbackForm_eq_inner_deriv F (ht ht_cc) hσ_diff
  have hbdry_int : IntervalIntegrable
      (fun t ↦ ⟪F ((σ ∘ e ∘ γ) t), deriv (σ ∘ e ∘ γ) t⟫) volume a b := by
    rw [intervalIntegrable_iff] at hcirc_int ⊢
    exact hcirc_int.congr ((ae_restrict_iff' measurableSet_uIoc).mpr hae_circ)
  obtain ⟨hsurf_int, hsurf_eq⟩ := surface_curl_pullback_bridge hU hD
    (sdiff_subset.trans hregion) hV hmaps hσ hF hσ_inj hreg hN hcurl_int
  refine ⟨hbdry_int, hsurf_int, ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae_circ, hgreen, hsurf_eq]

/-- **Classical Kelvin–Stokes theorem for a circular parametric surface patch.** For `0 < R`, an
open neighborhood `W ⊆ ℝ²` of `closedBall 0 R`, a `C²` parametrization `σ : ℝ² → ℝ³` on `W` that
is injective with nonvanishing `surfaceAreaElement` on `ball 0 R`, a `C¹` vector field
`F : ℝ³ → ℝ³` on an open neighborhood `V` of `σ '' W`, and `N : ℝ³ → ℝ³` agreeing with
`unitNormal σ` along `ball 0 R`, the boundary circulation along
`Γ = σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R` over `[0, 2π]` equals the `μHE[2]`
surface integral of `⟪vecCurl F x, N x⟫` over `σ '' ball 0 R`. -/
theorem kelvin_stokes_disc {R : ℝ} {W : Set ℝ²} {V : Set ℝ³}
    {σ : ℝ² → ℝ³} {F N : ℝ³ → ℝ³}
    (hR : 0 < R) (hW : IsOpen W) (hball : closedBall (0 : ℝ²) R ⊆ W)
    (hV : IsOpen V) (hmaps : σ '' W ⊆ V)
    (hσ : ContDiffOn ℝ 2 σ W) (hF : ContDiffOn ℝ 1 F V)
    (hσ_inj : Set.InjOn σ (ball (0 : ℝ²) R))
    (hreg : ∀ ξ ∈ ball (0 : ℝ²) R, surfaceAreaElement σ ξ ≠ 0)
    (hN : ∀ ξ ∈ ball (0 : ℝ²) R, N (σ ξ) = unitNormal σ ξ) :
    IntervalIntegrable
      (fun t ↦ ⟪F ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t),
        deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t⟫) volume 0 (2 * Real.pi) ∧
      IntegrableOn (fun x ↦ ⟪vecCurl F x, N x⟫) (σ '' ball (0 : ℝ²) R) μHE[2] ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          ⟪F ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t),
            deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t⟫) =
        ∫ x in σ '' ball (0 : ℝ²) R, ⟪vecCurl F x, N x⟫ ∂μHE[2] := by
  let e := Complex.orthonormalBasisOneI.repr
  let U : Set ℂ := e ⁻¹' W
  have hU : IsOpen U := hW.preimage e.continuous
  have heU : e '' U = W := e.surjective.image_preimage W
  have hσU : ContDiffOn ℝ 2 σ (e '' U) := heU ▸ hσ
  have hmapsU : σ '' (e '' U) ⊆ V := heU ▸ hmaps
  have hcbU : closedBall (0 : ℂ) R ⊆ U := fun z hz ↦ hball <| by
    simpa [mem_closedBall, dist_zero_right] using hz
  have hballU : ball (0 : ℂ) R ⊆ U := ball_subset_closedBall.trans hcbU
  have htrace : circleMap 0 R '' uIcc 0 (2 * Real.pi) ⊆ U := by
    rw [Complex.image_circleMap_uIcc, abs_of_pos hR]
    exact sphere_subset_closedBall.trans hcbU
  have hindex : ∀ z ∉ U, TauCeti.Contour.windingNumber (circleMap 0 R) 0 (2 * Real.pi) z = 0 :=
    fun z hz ↦ TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [mem_closedBall] using (fun h ↦ hz (hcbU h))))
  have hac : AbsolutelyContinuousOnInterval (circleMap 0 R) 0 (2 * Real.pi) :=
    (lipschitzWith_circleMap 0 R).lipschitzOnWith.absolutelyContinuousOnInterval
  have hclosed : circleMap 0 R 0 = circleMap 0 R (2 * Real.pi) := by
    simpa using ((periodic_circleMap 0 R) 0).symm
  obtain ⟨hcirc_int, hw_int, hgreen⟩ :=
    TauCeti.Green.green_ac_winding Real.two_pi_pos hac hclosed hU htrace
      (contDiffOn_pullbackFormP hU hσU hmapsU hF)
      (contDiffOn_pullbackFormQ hU hσU hmapsU hF) hindex
  have hw_eq : (fun z ↦ TauCeti.Green.windingWeight (circleMap 0 R) 0 (2 * Real.pi) z *
      TauCeti.Green.curl (pullbackFormP σ F) (pullbackFormQ σ F) z) =
      (ball (0 : ℂ) R).indicator (TauCeti.Green.curl (pullbackFormP σ F) (pullbackFormQ σ F)) := by
    ext z
    rw [TauCeti.Green.Examples.windingWeight_circleMap hR]
    by_cases hz : z ∈ ball (0 : ℂ) R <;> simp [hz]
  have hcurl_int : IntegrableOn
      (TauCeti.Green.curl (pullbackFormP σ F) (pullbackFormQ σ F)) (ball (0 : ℂ) R) :=
    (hw_int.mono_set hballU).congr_fun
      (fun z hz ↦ by rw [hw_eq, indicator_of_mem hz]) measurableSet_ball
  have he_ball : e '' ball (0 : ℂ) R = ball (0 : ℝ²) R := by
    ext ξ
    refine ⟨fun ⟨z, hz, h⟩ ↦ h ▸ by simpa [mem_ball, dist_zero_right] using hz, fun hξ ↦ ?_⟩
    exact ⟨e.symm ξ, by simpa [mem_ball, dist_zero_right] using hξ, e.apply_symm_apply ξ⟩
  obtain ⟨hsurf_int, hsurf_eq⟩ := surface_curl_pullback_bridge hU measurableSet_ball hballU
    hV hmapsU hσU hF (he_ball ▸ hσ_inj) (he_ball ▸ hreg) (he_ball ▸ hN) hcurl_int
  have hae_circ : ∀ᵐ t ∂volume, t ∈ uIoc 0 (2 * Real.pi) →
      TauCeti.Green.circulationFun (pullbackFormP σ F) (pullbackFormQ σ F) (circleMap 0 R) t =
        ⟪F ((σ ∘ e ∘ circleMap 0 R) t), deriv (σ ∘ e ∘ circleMap 0 R) t⟫ := by
    refine Eventually.of_forall fun t ht ↦ ?_
    have hW_mem : e (circleMap 0 R t) ∈ W := htrace (mem_image_of_mem _ (uIoc_subset_uIcc ht))
    have hσ_diff : DifferentiableAt ℝ σ (e (circleMap 0 R t)) :=
      (hσ.contDiffAt (hW.mem_nhds hW_mem)).differentiableAt (by norm_num)
    exact circulationFun_pullbackForm_eq_inner_deriv F (differentiable_circleMap 0 R t) hσ_diff
  have hbdry_int : IntervalIntegrable
      (fun t ↦ ⟪F ((σ ∘ e ∘ circleMap 0 R) t), deriv (σ ∘ e ∘ circleMap 0 R) t⟫)
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff] at hcirc_int ⊢
    exact hcirc_int.congr ((ae_restrict_iff' measurableSet_uIoc).mpr hae_circ)
  rw [he_ball] at hsurf_int hsurf_eq
  refine ⟨hbdry_int, hsurf_int, ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae_circ, hgreen, hw_eq,
    setIntegral_indicator measurableSet_ball, inter_eq_right.mpr hballU, hsurf_eq]

/-- **Conormal cross-product Kelvin–Stokes corollary (Jordan patch).** Specializing
`kelvin_stokes_jordan` to `F x = vecCross (k x) (v x)` for `C¹` vector fields `k, v : ℝ³ → ℝ³`
on `V` rewrites the boundary circulation integrand via the cyclic scalar triple product as
`⟪vecCross (deriv Γ t) (k (Γ t)), v (Γ t)⟫`. -/
theorem kelvin_stokes_vecCross_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {V : Set ℝ³}
    {σ : ℝ² → ℝ³} {k v N : ℝ³ → ℝ³}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hV : IsOpen V) (hmaps : σ '' (Complex.orthonormalBasisOneI.repr '' U) ⊆ V)
    (hσ : ContDiffOn ℝ 2 σ (Complex.orthonormalBasisOneI.repr '' U))
    (hk : ContDiffOn ℝ 1 k V) (hv : ContDiffOn ℝ 1 v V)
    (hσ_inj : Set.InjOn σ
      (Complex.orthonormalBasisOneI.repr '' (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))))
    (hreg : ∀ ξ ∈ Complex.orthonormalBasisOneI.repr ''
      (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)), surfaceAreaElement σ ξ ≠ 0)
    (hN : ∀ ξ ∈ Complex.orthonormalBasisOneI.repr ''
      (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)), N (σ ξ) = unitNormal σ ξ) :
    IntervalIntegrable
      (fun t ↦ ⟪vecCross (deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t)
          (k ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t)),
        v ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t)⟫) volume a b ∧
      IntegrableOn (fun x ↦ ⟪vecCurl (fun y ↦ vecCross (k y) (v y)) x, N x⟫)
        (σ '' (Complex.orthonormalBasisOneI.repr ''
          (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)))) μHE[2] ∧
      (∫ t in a..b, ⟪vecCross (deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t)
            (k ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t)),
          v ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ) t)⟫) =
        (TauCeti.Contour.jordanSign γ a b : ℝ) *
          ∫ x in σ '' (Complex.orthonormalBasisOneI.repr ''
            (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))),
            ⟪vecCurl (fun y ↦ vecCross (k y) (v y)) x, N x⟫ ∂μHE[2] := by
  let Γ := σ ∘ Complex.orthonormalBasisOneI.repr ∘ γ
  obtain ⟨h1, h2, h3⟩ := kelvin_stokes_jordan (F := fun y ↦ vecCross (k y) (v y))
    hab hγ hclosed hinj hU hregion hV hmaps hσ (hk.vecCross hv) hσ_inj hreg hN
  have hpt : (fun t ↦ ⟪vecCross (k (Γ t)) (v (Γ t)), deriv Γ t⟫) =
      fun t ↦ ⟪vecCross (deriv Γ t) (k (Γ t)), v (Γ t)⟫ := by
    ext t; rw [real_inner_comm, ← inner_vecCross_left]
  change IntervalIntegrable (fun t ↦ ⟪vecCross (k (Γ t)) (v (Γ t)), deriv Γ t⟫) volume a b at h1
  change (∫ t in a..b, ⟪vecCross (k (Γ t)) (v (Γ t)), deriv Γ t⟫) = _ at h3
  rw [hpt] at h1 h3
  exact ⟨h1, h2, h3⟩

/-- **Conormal cross-product Kelvin–Stokes corollary (circular disc patch).** Specializing
`kelvin_stokes_disc` to `F x = vecCross (k x) (v x)` for `C¹` vector fields `k, v : ℝ³ → ℝ³` on
`V` rewrites the boundary circulation integrand as
`⟪vecCross (deriv Γ t) (k (Γ t)), v (Γ t)⟫`. -/
theorem kelvin_stokes_vecCross_disc {R : ℝ} {W : Set ℝ²} {V : Set ℝ³}
    {σ : ℝ² → ℝ³} {k v N : ℝ³ → ℝ³}
    (hR : 0 < R) (hW : IsOpen W) (hball : closedBall (0 : ℝ²) R ⊆ W)
    (hV : IsOpen V) (hmaps : σ '' W ⊆ V)
    (hσ : ContDiffOn ℝ 2 σ W) (hk : ContDiffOn ℝ 1 k V) (hv : ContDiffOn ℝ 1 v V)
    (hσ_inj : Set.InjOn σ (ball (0 : ℝ²) R))
    (hreg : ∀ ξ ∈ ball (0 : ℝ²) R, surfaceAreaElement σ ξ ≠ 0)
    (hN : ∀ ξ ∈ ball (0 : ℝ²) R, N (σ ξ) = unitNormal σ ξ) :
    IntervalIntegrable
      (fun t ↦ ⟪vecCross (deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t)
          (k ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t)),
        v ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t)⟫)
      volume 0 (2 * Real.pi) ∧
      IntegrableOn (fun x ↦ ⟪vecCurl (fun y ↦ vecCross (k y) (v y)) x, N x⟫)
        (σ '' ball (0 : ℝ²) R) μHE[2] ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          ⟪vecCross (deriv (σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t)
              (k ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t)),
            v ((σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R) t)⟫) =
        ∫ x in σ '' ball (0 : ℝ²) R,
          ⟪vecCurl (fun y ↦ vecCross (k y) (v y)) x, N x⟫ ∂μHE[2] := by
  let Γ := σ ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R
  obtain ⟨h1, h2, h3⟩ := kelvin_stokes_disc (F := fun y ↦ vecCross (k y) (v y))
    hR hW hball hV hmaps hσ (hk.vecCross hv) hσ_inj hreg hN
  have hpt : (fun t ↦ ⟪vecCross (k (Γ t)) (v (Γ t)), deriv Γ t⟫) =
      fun t ↦ ⟪vecCross (deriv Γ t) (k (Γ t)), v (Γ t)⟫ := by
    ext t; rw [real_inner_comm, ← inner_vecCross_left]
  change IntervalIntegrable (fun t ↦ ⟪vecCross (k (Γ t)) (v (Γ t)), deriv Γ t⟫)
    volume 0 (2 * Real.pi) at h1
  change (∫ t in (0 : ℝ)..(2 * Real.pi), ⟪vecCross (k (Γ t)) (v (Γ t)), deriv Γ t⟫) = _ at h3
  rw [hpt] at h1 h3
  exact ⟨h1, h2, h3⟩

end KelvinStokes

/-! ### Concrete curved-surface witness: rotational paraboloid cap -/

section ParaboloidWitness

/-- Smooth rotational paraboloid parametrization `u ↦ (u₀, u₁, u₀² + u₁²)` in `ℝ³`. -/
def paraboloidCap (u : ℝ²) : ℝ³ := toLp 2 ![u 0, u 1, u 0 ^ 2 + u 1 ^ 2]

/-- Defining formula for `ParametricSurface.paraboloidCap`. -/
theorem paraboloidCap_def (u : ℝ²) :
    paraboloidCap u = toLp 2 ![u 0, u 1, u 0 ^ 2 + u 1 ^ 2] := rfl

/-- First coordinate of `ParametricSurface.paraboloidCap`. -/
@[simp, grind =]
theorem paraboloidCap_apply_zero (u : ℝ²) : paraboloidCap u 0 = u 0 := rfl

/-- Second coordinate of `ParametricSurface.paraboloidCap`. -/
@[simp, grind =]
theorem paraboloidCap_apply_one (u : ℝ²) : paraboloidCap u 1 = u 1 := rfl

/-- Third coordinate of `ParametricSurface.paraboloidCap`. -/
@[simp, grind =]
theorem paraboloidCap_apply_two (u : ℝ²) : paraboloidCap u 2 = u 0 ^ 2 + u 1 ^ 2 := rfl

/-- `ParametricSurface.paraboloidCap` is `C^∞` on `ℝ²`. -/
theorem contDiff_paraboloidCap : ContDiff ℝ ∞ paraboloidCap := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  · exact (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  · exact ((EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.pow 2)

/-- `ParametricSurface.paraboloidCap` is globally injective on `ℝ²`. -/
theorem injective_paraboloidCap : Injective paraboloidCap := by
  intro u v huv
  ext i
  fin_cases i
  · exact congrArg (fun x : ℝ³ ↦ x 0) huv
  · exact congrArg (fun x : ℝ³ ↦ x 1) huv

private lemma fderiv_paraboloidCap (u : ℝ²) :
    fderiv ℝ paraboloidCap u =
      (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        (((2 * u 0) • (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ) +
            (2 * u 1) • (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
  let P0 := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)
  let P1 := (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)
  let e0 : ℝ³ := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : ℝ³ := EuclideanSpace.single 1 (1 : ℝ)
  let e2 : ℝ³ := EuclideanSpace.single 2 (1 : ℝ)
  have hfun : paraboloidCap =
      fun p : ℝ² ↦ P0 p • e0 + P1 p • e1 + (P0 p * P0 p + P1 p * P1 p) • e2 := by
    funext p; ext k; fin_cases k <;> simp [paraboloidCap, P0, P1, e0, e1, e2, sq]
  have h0 := (P0.hasFDerivAt (x := u)).smul_const e0
  have h1 := (P1.hasFDerivAt (x := u)).smul_const e1
  have hq0 : HasFDerivAt (fun p ↦ P0 p * P0 p) ((2 * u 0) • P0) u := by
    convert (P0.hasFDerivAt (x := u)).fun_mul (P0.hasFDerivAt (x := u)) using 1
    ext v; simp [P0]; ring
  have hq1 : HasFDerivAt (fun p ↦ P1 p * P1 p) ((2 * u 1) • P1) u := by
    convert (P1.hasFDerivAt (x := u)).fun_mul (P1.hasFDerivAt (x := u)) using 1
    ext v; simp [P1]; ring
  rw [hfun, ((h0.fun_add h1).fun_add ((hq0.fun_add hq1).smul_const e2)).fderiv]

private lemma paramTangent_paraboloidCap_zero (u : ℝ²) :
    paramTangent paraboloidCap u 0 = toLp 2 ![1, 0, 2 * u 0] := by
  rw [paramTangent_def, fderiv_paraboloidCap]; ext k; fin_cases k <;> simp

private lemma paramTangent_paraboloidCap_one (u : ℝ²) :
    paramTangent paraboloidCap u 1 = toLp 2 ![0, 1, 2 * u 1] := by
  rw [paramTangent_def, fderiv_paraboloidCap]; ext k; fin_cases k <;> simp

/-- The unnormalized normal cross product of `paraboloidCap` at `u` equals
`(-2 u₀, -2 u₁, 1)`. -/
theorem normalCross_paraboloidCap (u : ℝ²) :
    normalCross paraboloidCap u = toLp 2 ![-2 * u 0, -2 * u 1, 1] := by
  rw [normalCross_eq_vecCross, paramTangent_paraboloidCap_zero, paramTangent_paraboloidCap_one]
  ext k; fin_cases k <;> simp

/-- Explicit formula `√(1 + 4 (u₀² + u₁²))` for the surface area element of `paraboloidCap`. -/
theorem surfaceAreaElement_paraboloidCap (u : ℝ²) :
    surfaceAreaElement paraboloidCap u = √(1 + 4 * (u 0 ^ 2 + u 1 ^ 2)) := by
  have hsq : surfaceAreaElement paraboloidCap u ^ 2 = 1 + 4 * (u 0 ^ 2 + u 1 ^ 2) := by
    rw [surfaceAreaElement_def, ← real_inner_self_eq_norm_sq, normalCross_paraboloidCap,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [← Real.sqrt_sq (surfaceAreaElement_nonneg paraboloidCap u), hsq]

/-- Uniform lower bound `1 ≤ surfaceAreaElement paraboloidCap u` on `ℝ²`. -/
theorem one_le_surfaceAreaElement_paraboloidCap (u : ℝ²) :
    1 ≤ surfaceAreaElement paraboloidCap u := by
  rw [surfaceAreaElement_paraboloidCap]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])

/-- Smooth ambient unit vector field `x ↦ (1 + 4 (x₀² + x₁²))⁻¹/² • (-2 x₀, -2 x₁, 1)` on `ℝ³`
extending the upward unit normal of `paraboloidCap`. -/
def paraboloidNormalField (x : ℝ³) : ℝ³ :=
  (√(1 + 4 * (x 0 ^ 2 + x 1 ^ 2)))⁻¹ • toLp 2 ![-2 * x 0, -2 * x 1, 1]

/-- Defining formula for `ParametricSurface.paraboloidNormalField`. -/
theorem paraboloidNormalField_def (x : ℝ³) :
    paraboloidNormalField x =
      (√(1 + 4 * (x 0 ^ 2 + x 1 ^ 2)))⁻¹ • toLp 2 ![-2 * x 0, -2 * x 1, 1] := rfl

/-- Evaluation of `ParametricSurface.paraboloidNormalField` at `x : ℝ³`. -/
@[grind =]
theorem paraboloidNormalField_apply (x : ℝ³) :
    paraboloidNormalField x =
      (√(1 + 4 * (x 0 ^ 2 + x 1 ^ 2)))⁻¹ • toLp 2 ![-2 * x 0, -2 * x 1, 1] := rfl

/-- `ParametricSurface.paraboloidNormalField` is `C^∞` on all of `ℝ³`. -/
theorem contDiff_paraboloidNormalField : ContDiff ℝ ∞ paraboloidNormalField := by
  have hpoly : ContDiff ℝ ∞ (fun x : ℝ³ ↦ 1 + 4 * (x 0 ^ 2 + x 1 ^ 2)) :=
    contDiff_const.add <| contDiff_const.mul <|
      (((EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.pow 2))
  have hpos : ∀ x : ℝ³, 0 < 1 + 4 * (x 0 ^ 2 + x 1 ^ 2) := fun x ↦ by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hinv : ContDiff ℝ ∞ (fun x : ℝ³ ↦ (√(1 + 4 * (x 0 ^ 2 + x 1 ^ 2)))⁻¹) :=
    (contDiff_iff_contDiffAt.mpr fun x ↦ (hpoly.contDiffAt).sqrt (hpos x).ne').inv
      fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne'
  have hvec : ContDiff ℝ ∞ (fun x : ℝ³ ↦ (toLp 2 ![-2 * x 0, -2 * x 1, 1] : ℝ³)) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff
    · exact contDiff_const
  exact hinv.smul hvec

/-- `paraboloidNormalField x` has unit Euclidean norm at every `x : ℝ³`. -/
@[simp]
theorem norm_paraboloidNormalField (x : ℝ³) : ‖paraboloidNormalField x‖ = 1 := by
  have hpos : 0 < 1 + 4 * (x 0 ^ 2 + x 1 ^ 2) := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hvnorm : ‖(toLp 2 ![-2 * x 0, -2 * x 1, 1] : ℝ³)‖ = √(1 + 4 * (x 0 ^ 2 + x 1 ^ 2)) := by
    have hsq : ‖(toLp 2 ![-2 * x 0, -2 * x 1, 1] : ℝ³)‖ ^ 2 = 1 + 4 * (x 0 ^ 2 + x 1 ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [paraboloidNormalField_def, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    hvnorm, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

/-- Restricting `paraboloidNormalField` to `paraboloidCap u` recovers `unitNormal paraboloidCap u`
at every parameter `u : ℝ²`. -/
@[simp]
theorem paraboloidNormalField_comp_paraboloidCap (u : ℝ²) :
    paraboloidNormalField (paraboloidCap u) = unitNormal paraboloidCap u := by
  rw [unitNormal_def, ← surfaceAreaElement_def, surfaceAreaElement_paraboloidCap,
    normalCross_paraboloidCap, paraboloidNormalField_def]
  rfl

/-- **Boundary circulation on the curved paraboloid rim.** For the ambient vector field
`F(x) = (-x₁, x₀, x₂)` and any `R : ℝ`, the line integral around the circular rim
`paraboloidCap ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R` over `[0, 2π]` equals
`2 * Real.pi * R ^ 2`. -/
theorem integral_circulation_paraboloidCap_circleMap (R : ℝ) :
    let F : ℝ³ → ℝ³ := fun x ↦ toLp 2 ![-x 1, x 0, x 2]
    let Γ : ℝ → ℝ³ := paraboloidCap ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R
    (∫ t in (0 : ℝ)..(2 * Real.pi), ⟪F (Γ t), deriv Γ t⟫) = 2 * Real.pi * R ^ 2 := by
  intro F Γ
  have hpt : ∀ t : ℝ, ⟪F (Γ t), deriv Γ t⟫ = R ^ 2 := by
    intro t
    have hσ_diff : DifferentiableAt ℝ paraboloidCap
        (Complex.orthonormalBasisOneI.repr (circleMap 0 R t)) :=
      (contDiff_paraboloidCap.differentiable (by simp)).differentiableAt
    rw [← circulationFun_pullbackForm_eq_inner_deriv F (differentiable_circleMap 0 R t) hσ_diff,
      TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.oneForm_apply,
      pullbackFormP_apply, pullbackFormQ_apply, paramTangent_paraboloidCap_zero,
      paramTangent_paraboloidCap_one, deriv_circleMap]
    simp only [F, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, paraboloidCap_apply_zero,
      paraboloidCap_apply_one, paraboloidCap_apply_two, Complex.orthonormalBasisOneI_repr_apply,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, circleMap_zero_re,
      circleMap_zero_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]

/-- **Surface curl flux over the curved paraboloid cap.** For `F(x) = (-x₁, x₀, x₂)` and `R > 0`,
the `μHE[2]` surface integral of `⟪vecCurl F x, paraboloidNormalField x⟫` over
`paraboloidCap '' ball 0 R` equals `2 * Real.pi * R ^ 2`. -/
theorem integral_vecCurl_paraboloidCap_ball {R : ℝ} (hR : 0 < R) :
    let F : ℝ³ → ℝ³ := fun x ↦ toLp 2 ![-x 1, x 0, x 2]
    (∫ x in paraboloidCap '' ball (0 : ℝ²) R, ⟪vecCurl F x, paraboloidNormalField x⟫ ∂μHE[2]) =
      2 * Real.pi * R ^ 2 := by
  intro F
  have hF : ContDiff ℝ 1 F := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.neg
    · exact (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff
    · exact (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff
  have hreg : ∀ ξ ∈ ball (0 : ℝ²) R, surfaceAreaElement paraboloidCap ξ ≠ 0 := fun ξ _ ↦ by
    linarith [one_le_surfaceAreaElement_paraboloidCap ξ]
  have hstokes := (kelvin_stokes_disc hR isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
    (contDiff_paraboloidCap.of_le (by simp)).contDiffOn hF.contDiffOn
    injective_paraboloidCap.injOn hreg
    (fun ξ _ ↦ paraboloidNormalField_comp_paraboloidCap ξ)).2.2
  rw [← hstokes]
  exact integral_circulation_paraboloidCap_circleMap R

/-- **Quantitative curved-surface Kelvin–Stokes witness.** For `F(x) = (-x₁, x₀, x₂)` and any
`R > 0`, both the boundary circulation around the circular paraboloid rim and the `μHE[2]`
surface curl flux over `paraboloidCap '' ball 0 R` equal `2 * Real.pi * R ^ 2 ≠ 0`. -/
theorem paraboloidCap_kelvin_stokes_witness {R : ℝ} (hR : 0 < R) :
    let F : ℝ³ → ℝ³ := fun x ↦ toLp 2 ![-x 1, x 0, x 2]
    let Γ : ℝ → ℝ³ := paraboloidCap ∘ Complex.orthonormalBasisOneI.repr ∘ circleMap 0 R
    (∫ t in (0 : ℝ)..(2 * Real.pi), ⟪F (Γ t), deriv Γ t⟫) = 2 * Real.pi * R ^ 2 ∧
      (∫ x in paraboloidCap '' ball (0 : ℝ²) R, ⟪vecCurl F x, paraboloidNormalField x⟫ ∂μHE[2]) =
        2 * Real.pi * R ^ 2 ∧
      2 * Real.pi * R ^ 2 ≠ 0 :=
  ⟨integral_circulation_paraboloidCap_circleMap R, integral_vecCurl_paraboloidCap_ball hR,
    by positivity⟩

end ParaboloidWitness

end ParametricSurface

end
