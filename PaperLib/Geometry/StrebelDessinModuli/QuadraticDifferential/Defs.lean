module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Pullback

import all TauCeti.Analysis.Complex.RiemannSurface.Differential.Basic

/-!
# Quadratic Differentials: Definitions, Tensor Products, Pullbacks, and Chart Coefficients

Core definitions and local coordinate algebra for quadratic differentials on Riemann surfaces:
`QuadraticDifferential X`, symmetry and diagonal evaluation (`bilinear_symm`, `bilinear_ext`,
`evalDiag`), tensor products and squares of `1`-forms (`OneForm.tensorProd`, `OneForm.sq`),
pullbacks (`pullback`), and local chart coefficients (`coeff`) satisfying the quadratic coordinate
transformation law `(deriv ψ) ^ 2`.

## Main declarations

* `TauCeti.RiemannSurface.QuadraticDifferential`,
  `TauCeti.RiemannSurface.QuadraticDifferential.bilinear_symm`,
  `TauCeti.RiemannSurface.QuadraticDifferential.bilinear_ext`,
  `TauCeti.RiemannSurface.QuadraticDifferential.evalDiag`.
* `TauCeti.RiemannSurface.OneForm.tensorProd`, `TauCeti.RiemannSurface.OneForm.sq`,
  `TauCeti.RiemannSurface.OneForm.pullback_tensorProd`,
  `TauCeti.RiemannSurface.OneForm.pullback_sq`.
* `TauCeti.RiemannSurface.QuadraticDifferential.pullback`,
  `TauCeti.RiemannSurface.QuadraticDifferential.pullback_comp`.
* `TauCeti.RiemannSurface.QuadraticDifferential.coeff`,
  `TauCeti.RiemannSurface.QuadraticDifferential.coeff_smul_mvfderiv_sq`,
  `TauCeti.RiemannSurface.QuadraticDifferential.coeff_eq_coeff_mul_deriv_sq`,
  `TauCeti.RiemannSurface.QuadraticDifferential.coeff_pullback`,
  `TauCeti.RiemannSurface.QuadraticDifferential.coeff_pullback_eventuallyEq`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

/-- A **quadratic differential** on a Riemann surface `X`, with no regularity imposed: a field
assigning to each `x : X` a continuous `ℂ`-bilinear form
`TangentSpace 𝓘(ℂ) x →L[ℂ] TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ`. -/
abbrev QuadraticDifferential (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Type _ :=
  (x : X) → TangentSpace 𝓘(ℂ) x →L[ℂ] TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ

/-! ### Symmetry, extensionality, and diagonal evaluation -/

namespace QuadraticDifferential

section Basic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

private theorem tangent_eq_smul_of_ne_zero {y : X} {v : TangentSpace 𝓘(ℂ) y} (hv : v ≠ 0)
    (w : TangentSpace 𝓘(ℂ) y) :
    w = (tangentSpaceCastModel 𝓘(ℂ) y w / tangentSpaceCastModel 𝓘(ℂ) y v) • v := by
  apply (tangentSpaceCastModel 𝓘(ℂ) y).injective
  rw [map_smul, smul_eq_mul, div_mul_cancel₀]; simpa using hv

/-- Every continuous `ℂ`-bilinear form on the one-dimensional tangent space at a point of a
Riemann surface is symmetric. -/
theorem bilinear_symm {y : X}
    (B : TangentSpace 𝓘(ℂ) y →L[ℂ] TangentSpace 𝓘(ℂ) y →L[ℂ] ℂ)
    (v w : TangentSpace 𝓘(ℂ) y) : B v w = B w v := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [tangent_eq_smul_of_ne_zero hv w, map_smul, map_smul, smul_apply]

/-- Two continuous `ℂ`-bilinear forms on the tangent space at a point of a Riemann surface are
equal whenever they agree on `(v, v)` for one nonzero tangent vector `v`. -/
theorem bilinear_ext {y : X}
    {B₁ B₂ : TangentSpace 𝓘(ℂ) y →L[ℂ] TangentSpace 𝓘(ℂ) y →L[ℂ] ℂ}
    {v : TangentSpace 𝓘(ℂ) y} (hv : v ≠ 0) (h : B₁ v v = B₂ v v) : B₁ = B₂ :=
  ContinuousLinearMap.ext fun w₁ ↦ ContinuousLinearMap.ext fun w₂ ↦ by
    rw [tangent_eq_smul_of_ne_zero hv w₁, tangent_eq_smul_of_ne_zero hv w₂]
    simp only [map_smul, smul_apply, h]

/-- Evaluation of a quadratic differential `q` along the diagonal `(v, v)` at `x : X`. -/
def evalDiag (q : QuadraticDifferential X) (x : X) (v : TangentSpace 𝓘(ℂ) x) : ℂ := q x v v

/-- Definitional formula for `QuadraticDifferential.evalDiag`. -/
theorem evalDiag_def (q : QuadraticDifferential X) (x : X) (v : TangentSpace 𝓘(ℂ) x) :
    q.evalDiag x v = q x v v := rfl

/-- Diagonal evaluation of a quadratic differential is homogeneous of degree `2` in the tangent
vector. -/
@[simp, grind =]
theorem evalDiag_smul_vec (q : QuadraticDifferential X) (x : X) (c : ℂ)
    (v : TangentSpace 𝓘(ℂ) x) : q.evalDiag x (c • v) = c ^ 2 * q.evalDiag x v := by
  simp only [evalDiag_def, map_smul, smul_apply, smul_eq_mul]; ring

end Basic

end QuadraticDifferential

/-! ### Tensor products and squares of `1`-forms -/

namespace OneForm

section TensorProd

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

private theorem quad_ext {q₁ q₂ : QuadraticDifferential X}
    (h : ∀ x (v w : TangentSpace 𝓘(ℂ) x), q₁ x v w = q₂ x v w) : q₁ = q₂ :=
  funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ h x v w

/-- The **tensor product** `ω ⊗ η` of two `1`-forms on a Riemann surface `X`, sending `(v, w)` at
`x` to `ω x v * η x w`. -/
def tensorProd (ω η : OneForm X) : QuadraticDifferential X :=
  fun x ↦ ContinuousLinearMap.smulRight (ω x) (η x)

/-- Definitional formula for `OneForm.tensorProd`. -/
theorem tensorProd_def (ω η : OneForm X) :
    ω.tensorProd η = fun x ↦ ContinuousLinearMap.smulRight (ω x) (η x) := rfl

/-- Evaluation of `OneForm.tensorProd` at a point `x` and tangent vectors `v, w`. -/
@[simp, grind =]
theorem tensorProd_apply (ω η : OneForm X) (x : X) (v w : TangentSpace 𝓘(ℂ) x) :
    ω.tensorProd η x v w = ω x v * η x w := rfl

/-- The **quadratic square** `ω^{\otimes 2} = ω ⊗ ω` of a `1`-form `ω` on `X`. -/
def sq (ω : OneForm X) : QuadraticDifferential X := ω.tensorProd ω

/-- Definitional formula for `OneForm.sq`. -/
theorem sq_def (ω : OneForm X) : ω.sq = ω.tensorProd ω := rfl

/-- Evaluation of `OneForm.sq` at a point `x` and tangent vectors `v, w`. -/
@[simp, grind =]
theorem sq_apply (ω : OneForm X) (x : X) (v w : TangentSpace 𝓘(ℂ) x) :
    ω.sq x v w = ω x v * ω x w := rfl

/-- The tensor product of `0` with any `1`-form is `0`. -/
@[simp, grind =]
theorem zero_tensorProd (η : OneForm X) : (0 : OneForm X).tensorProd η = 0 :=
  quad_ext fun _ _ _ ↦ by simp

/-- The tensor product of any `1`-form with `0` is `0`. -/
@[simp, grind =]
theorem tensorProd_zero (ω : OneForm X) : ω.tensorProd 0 = 0 := quad_ext fun _ _ _ ↦ by simp

/-- Left additivity of `OneForm.tensorProd`. -/
@[simp, grind =]
theorem add_tensorProd (ω₁ ω₂ η : OneForm X) :
    (ω₁ + ω₂).tensorProd η = ω₁.tensorProd η + ω₂.tensorProd η :=
  quad_ext fun _ _ _ ↦ by simp [add_mul]

/-- Right additivity of `OneForm.tensorProd`. -/
@[simp, grind =]
theorem tensorProd_add (ω η₁ η₂ : OneForm X) :
    ω.tensorProd (η₁ + η₂) = ω.tensorProd η₁ + ω.tensorProd η₂ :=
  quad_ext fun _ _ _ ↦ by simp [mul_add]

/-- Left homogeneity of `OneForm.tensorProd` under scalar multiplication by functions `X → ℂ`. -/
@[simp, grind =]
theorem smul_tensorProd (f : X → ℂ) (ω η : OneForm X) :
    (f • ω).tensorProd η = f • ω.tensorProd η :=
  quad_ext fun x v w ↦ by
    change (f x • ω x) v * η x w = (f x • (ω.tensorProd η x) v) w
    simp only [smul_apply, tensorProd_apply, smul_eq_mul, mul_assoc]

/-- Right homogeneity of `OneForm.tensorProd` under scalar multiplication by functions `X → ℂ`. -/
@[simp, grind =]
theorem tensorProd_smul (f : X → ℂ) (ω η : OneForm X) :
    ω.tensorProd (f • η) = f • ω.tensorProd η :=
  quad_ext fun x v w ↦ by
    change ω x v * (f x • η x) w = (f x • (ω.tensorProd η x) v) w
    simp only [smul_apply, tensorProd_apply, smul_eq_mul, mul_left_comm]

/-- Because `TangentSpace 𝓘(ℂ) x` is `1`-dimensional, the tensor product of `1`-forms on a
Riemann surface is commutative. -/
theorem tensorProd_comm (ω η : OneForm X) : ω.tensorProd η = η.tensorProd ω :=
  quad_ext fun x v w ↦ by
    simpa only [tensorProd_apply, mul_comm] using
      QuadraticDifferential.bilinear_symm (ω.tensorProd η x) v w

/-- The quadratic square of the zero `1`-form is `0`. -/
@[simp, grind =]
theorem sq_zero : (0 : OneForm X).sq = 0 := zero_tensorProd 0

/-- Negating a `1`-form leaves its quadratic square unchanged. -/
@[simp, grind =]
theorem sq_neg (ω : OneForm X) : (-ω).sq = ω.sq := quad_ext fun _ _ _ ↦ by simp

/-- Scaling a `1`-form by a function `f : X → ℂ` scales its quadratic square by `f ^ 2`. -/
@[simp, grind =]
theorem sq_smul (f : X → ℂ) (ω : OneForm X) : (f • ω).sq = (f ^ 2) • ω.sq :=
  quad_ext fun x v w ↦ by
    change (f x • ω x) v * (f x • ω x) w = ((f x ^ 2) • (ω.sq x) v) w
    simp only [smul_apply, sq_apply, smul_eq_mul]; ring

/-- Scaling a `1`-form by a complex constant `c` scales its quadratic square by `c ^ 2`. -/
@[simp, grind =]
theorem sq_const_smul (c : ℂ) (ω : OneForm X) : (c • ω).sq = (c ^ 2) • ω.sq :=
  quad_ext fun _ _ _ ↦ by simp only [sq_apply, Pi.smul_apply, smul_apply, smul_eq_mul]; ring

end TensorProd

end OneForm

/-! ### Pullback of quadratic differentials -/

namespace QuadraticDifferential

section Pullback

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- **Pullback** of a quadratic differential `q` on `Y` along a map `φ : X → Y`, sending `(v, w)`
at `x` to `q (φ x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x v) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x w)`. -/
def pullback (q : QuadraticDifferential Y) (φ : X → Y) : QuadraticDifferential X :=
  fun x ↦ {
    toFun := fun v ↦ (q (φ x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x v)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x)
    map_add' := fun v₁ v₂ ↦ ContinuousLinearMap.ext fun w ↦ by
      simp only [map_add, add_apply, ContinuousLinearMap.comp_apply]
    map_smul' := fun c v ↦ ContinuousLinearMap.ext fun w ↦ by
      simp only [map_smul, smul_apply, ContinuousLinearMap.comp_apply, RingHom.id_apply]
    cont := by
      have := (tangentSpaceCastModel 𝓘(ℂ) x).isNormableSpace
      have := (tangentSpaceCastModel 𝓘(ℂ) (φ x)).isNormableSpace
      let dφ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x
      exact (((ContinuousLinearMap.compL ℂ (TangentSpace 𝓘(ℂ) x)
        (TangentSpace 𝓘(ℂ) (φ x)) ℂ).flip dφ).continuous).comp
          ((q (φ x)).continuous.comp dφ.continuous)
  }

/-- Evaluation of `QuadraticDifferential.pullback` at a point `x` and tangent vectors `v, w`. -/
@[simp, grind =]
theorem pullback_apply (q : QuadraticDifferential Y) (φ : X → Y) (x : X)
    (v w : TangentSpace 𝓘(ℂ) x) :
    q.pullback φ x v w = q (φ x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x v) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x w) := rfl

/-- Definitional formula for `QuadraticDifferential.pullback`. -/
theorem pullback_def (q : QuadraticDifferential Y) (φ : X → Y) :
    q.pullback φ = fun x ↦ {
      toFun := fun v ↦ (q (φ x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x v)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x)
      map_add' := (q.pullback φ x).map_add'
      map_smul' := (q.pullback φ x).map_smul'
      cont := (q.pullback φ x).cont
    } := rfl

/-- Pulling back a quadratic differential along the identity map leaves it unchanged. -/
@[simp, grind =]
theorem pullback_id (q : QuadraticDifferential X) : q.pullback id = q :=
  funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
    simp only [pullback_apply, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]

/-- Pulling back the zero quadratic differential yields `0`. -/
@[simp, grind =]
theorem pullback_zero (φ : X → Y) : (0 : QuadraticDifferential Y).pullback φ = 0 :=
  funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- Pullback of quadratic differentials preserves addition. -/
@[simp, grind =]
theorem pullback_add (q₁ q₂ : QuadraticDifferential Y) (φ : X → Y) :
    (q₁ + q₂).pullback φ = q₁.pullback φ + q₂.pullback φ :=
  funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- Pullback of quadratic differentials preserves negation. -/
@[simp, grind =]
theorem pullback_neg (q : QuadraticDifferential Y) (φ : X → Y) :
    (-q).pullback φ = -q.pullback φ :=
  funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- Pullback of quadratic differentials preserves subtraction. -/
@[simp, grind =]
theorem pullback_sub (q₁ q₂ : QuadraticDifferential Y) (φ : X → Y) :
    (q₁ - q₂).pullback φ = q₁.pullback φ - q₂.pullback φ :=
  funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- Pullback of `f • q` along `φ` equals `(f ∘ φ) • (q.pullback φ)`. -/
@[simp, grind =]
theorem pullback_smul (f : Y → ℂ) (q : QuadraticDifferential Y) (φ : X → Y) :
    (f • q).pullback φ = (f ∘ φ) • q.pullback φ :=
  funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- Pullback of quadratic differentials commutes with constant complex scalar multiplication. -/
@[simp, grind =]
theorem pullback_const_smul (c : ℂ) (q : QuadraticDifferential Y) (φ : X → Y) :
    (c • q).pullback φ = c • q.pullback φ :=
  funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- Pullback of a quadratic differential at `x` reverses composition of maps differentiable at `x`
and `φ x`. -/
theorem pullback_comp_apply (q : QuadraticDifferential Z) {φ : X → Y} {ψ : Y → Z} {x : X}
    (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ x) (hψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ (φ x)) :
    q.pullback (ψ ∘ φ) x = (q.pullback ψ).pullback φ x :=
  ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
    simp only [pullback_apply, mfderiv_comp x hψ hφ, ContinuousLinearMap.comp_apply, comp_apply]

/-- Pullback of quadratic differentials reverses composition of differentiable maps. -/
theorem pullback_comp (q : QuadraticDifferential Z) {φ : X → Y} {ψ : Y → Z}
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hψ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ) :
    q.pullback (ψ ∘ φ) = (q.pullback ψ).pullback φ :=
  funext fun x ↦ q.pullback_comp_apply (hφ x) (hψ (φ x))

end Pullback

end QuadraticDifferential

namespace OneForm

section PullbackTensorProd

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Pullback commutes with tensor products of `1`-forms without regularity assumptions. -/
@[simp, grind =]
theorem pullback_tensorProd (ω η : OneForm Y) (φ : X → Y) :
    (ω.tensorProd η).pullback φ = (ω.pullback φ).tensorProd (η.pullback φ) :=
  funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
    simp only [QuadraticDifferential.pullback_apply, tensorProd_apply, pullback_apply]

/-- Pullback commutes with taking the quadratic square of a `1`-form. -/
@[simp, grind =]
theorem pullback_sq (ω : OneForm Y) (φ : X → Y) : ω.sq.pullback φ = (ω.pullback φ).sq :=
  pullback_tensorProd ω ω φ

end PullbackTensorProd

end OneForm

/-! ### Local chart coefficients and coordinate transformation law -/

namespace QuadraticDifferential

section Coeff

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {q : QuadraticDifferential X} {e e' : OpenPartialHomeomorph X ℂ}

/-- The **local coefficient** of a quadratic differential `q` in a chart `e`: `q` evaluated on the
coordinate tangent vector pair `(∂/∂z, ∂/∂z)` at `e.symm z`, so that `q = q_e(z) dz^{\otimes 2}` on
`e.source` (`coeff_smul_mvfderiv_sq`). -/
def coeff (q : QuadraticDifferential X) (e : OpenPartialHomeomorph X ℂ) (z : ℂ) : ℂ :=
  let v := mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z ((NormedSpace.fromTangentSpace z).symm 1)
  q (e.symm z) v v

/-- Definitional formula for `QuadraticDifferential.coeff`. -/
theorem coeff_def (q : QuadraticDifferential X) (e : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    q.coeff e z = q (e.symm z)
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z ((NormedSpace.fromTangentSpace z).symm 1))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z ((NormedSpace.fromTangentSpace z).symm 1)) := rfl

/-- The local chart coefficient of the zero quadratic differential is `0`. -/
@[simp, grind =]
theorem coeff_zero (e : OpenPartialHomeomorph X ℂ) : (0 : QuadraticDifferential X).coeff e = 0 :=
  rfl

/-- Local chart coefficients are additive in the quadratic differential. -/
@[simp, grind =]
theorem coeff_add (q₁ q₂ : QuadraticDifferential X) (e : OpenPartialHomeomorph X ℂ) :
    (q₁ + q₂).coeff e = q₁.coeff e + q₂.coeff e := rfl

/-- Local chart coefficients commute with negation. -/
@[simp, grind =]
theorem coeff_neg (q : QuadraticDifferential X) (e : OpenPartialHomeomorph X ℂ) :
    (-q).coeff e = -q.coeff e := rfl

/-- Local chart coefficients preserve subtraction. -/
@[simp, grind =]
theorem coeff_sub (q₁ q₂ : QuadraticDifferential X) (e : OpenPartialHomeomorph X ℂ) :
    (q₁ - q₂).coeff e = q₁.coeff e - q₂.coeff e := rfl

/-- Local chart coefficients commute with constant complex scalar multiplication. -/
@[simp, grind =]
theorem coeff_const_smul (c : ℂ) (q : QuadraticDifferential X) (e : OpenPartialHomeomorph X ℂ) :
    (c • q).coeff e = c • q.coeff e := rfl

/-- The chart coefficient of `f • q` is `f ∘ e.symm` times the chart coefficient of `q`. -/
@[simp, grind =]
theorem coeff_smul (f : X → ℂ) (q : QuadraticDifferential X) (e : OpenPartialHomeomorph X ℂ) :
    (f • q).coeff e = (f ∘ e.symm) * q.coeff e := rfl

/-- The chart coefficient of `ω ⊗ η` is the product of the chart coefficients of `ω` and `η`. -/
@[simp, grind =]
theorem coeff_tensorProd (ω η : OneForm X) (e : OpenPartialHomeomorph X ℂ) :
    (ω.tensorProd η).coeff e = ω.coeff e * η.coeff e := funext fun _ ↦ rfl

/-- The chart coefficient of `ω^{\otimes 2}` is the square of the chart coefficient of `ω`. -/
@[simp, grind =]
theorem coeff_sq (ω : OneForm X) (e : OpenPartialHomeomorph X ℂ) :
    ω.sq.coeff e = ω.coeff e ^ 2 := by rw [OneForm.sq_def, coeff_tensorProd, sq]

/-- The quadratic square `(de)^{\otimes 2}` of a chart differential vanishes nowhere on the chart
domain. -/
theorem mvfderiv_sq_ne_zero (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {y : X} (hy : y ∈ e.source) :
    OneForm.sq (mvfderiv 𝓘(ℂ) e) y ≠ 0 := by
  have hv := OneForm.mvfderiv_mfderiv_symm he (e.map_source hy)
  intro h0
  have h0' : OneForm.sq (mvfderiv 𝓘(ℂ) e) (e.symm (e y)) = 0 := by rwa [e.left_inv hy]
  have hval : OneForm.sq (mvfderiv 𝓘(ℂ) e) (e.symm (e y))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e y) ((NormedSpace.fromTangentSpace (e y)).symm 1))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e y) ((NormedSpace.fromTangentSpace (e y)).symm 1)) = 0 := by
    rw [h0']; rfl
  rw [OneForm.sq_apply, hv, mul_one] at hval; exact one_ne_zero hval

/-- **`q = q_e(z) dz^{\otimes 2}` in a chart.** -/
theorem coeff_smul_mvfderiv_sq (q : QuadraticDifferential X) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {z : ℂ} (hz : z ∈ e.target) :
    q.coeff e z • OneForm.sq (mvfderiv 𝓘(ℂ) e) (e.symm z) = q (e.symm z) := by
  have hv := OneForm.mvfderiv_mfderiv_symm he hz
  refine bilinear_ext
    (v := mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z ((NormedSpace.fromTangentSpace z).symm 1))
    (fun h0 ↦ by rw [h0, map_zero] at hv; exact zero_ne_one hv) ?_
  rw [smul_apply, smul_apply, OneForm.sq_apply, hv, mul_one, smul_eq_mul, mul_one, coeff_def]

/-- `q.coeff e (e y)` is the unique scalar `c` satisfying `c • (de)_y^{\otimes 2} = q_y`. -/
theorem coeff_eq_iff (q : QuadraticDifferential X) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {y : X} (hy : y ∈ e.source) {c : ℂ} :
    q.coeff e (e y) = c ↔ c • OneForm.sq (mvfderiv 𝓘(ℂ) e) y = q y := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have h := q.coeff_smul_mvfderiv_sq he (e.map_source hy)
    rw [e.left_inv hy, hc] at h; exact h
  · have hv := OneForm.mvfderiv_mfderiv_symm he (e.map_source hy)
    have hc' : c • OneForm.sq (mvfderiv 𝓘(ℂ) e) (e.symm (e y)) = q (e.symm (e y)) := by
      rwa [e.left_inv hy]
    have hval := congrArg (fun B ↦ B
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e y) ((NormedSpace.fromTangentSpace (e y)).symm 1))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e y) ((NormedSpace.fromTangentSpace (e y)).symm 1))) hc'
    simpa only [smul_apply, OneForm.sq_apply, hv, mul_one, smul_eq_mul, coeff_def] using hval.symm

/-- **Coordinate transformation law of a quadratic differential.** -/
theorem coeff_eq_coeff_mul_deriv_sq (q : QuadraticDifferential X)
    {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {y : X} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    q.coeff e' (e' y) = q.coeff e (e y) * (deriv (e ∘ e'.symm) (e' y)) ^ 2 := by
  have hde := OneForm.mvfderiv_eq_deriv_smul (f := e) he' hy'
  have hsq : OneForm.sq (mvfderiv 𝓘(ℂ) e) y =
      (deriv (e ∘ e'.symm) (e' y)) ^ 2 • OneForm.sq (mvfderiv 𝓘(ℂ) e') y :=
    ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
      simp only [OneForm.sq_apply, hde, smul_apply, smul_eq_mul]; ring
  rw [coeff_eq_iff q he' hy', mul_smul, ← hsq, ← coeff_eq_iff q he hy]

/-- Germ form of the coordinate transformation law on chart overlaps. -/
theorem coeff_eventuallyEq (q : QuadraticDifferential X)
    {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    q.coeff e' =ᶠ[𝓝 (e' x)] (q.coeff e ∘ (e ∘ e'.symm)) * (deriv (e ∘ e'.symm)) ^ 2 := by
  have hsrc : e'.symm (e' x) ∈ e.source := by rwa [e'.left_inv hx']
  filter_upwards [e'.open_target.mem_nhds (e'.map_source hx'),
    (e'.continuousAt_symm (e'.map_source hx')).preimage_mem_nhds (e.open_source.mem_nhds hsrc)]
    with w hw hw'
  have h := q.coeff_eq_coeff_mul_deriv_sq he he' hw' (e'.map_target hw)
  rw [e'.right_inv hw] at h; simp only [h, Pi.mul_apply, Pi.pow_apply, comp_apply]

/-- In source and target charts, pullback multiplies the pulled-back coefficient by the squared
derivative of the coordinate representative. -/
theorem coeff_pullback (q : QuadraticDifferential Y) {φ : X → Y} {x : X}
    {e : OpenPartialHomeomorph X ℂ} {d : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hd : d ∈ maximalAtlas 𝓘(ℂ) 1 Y)
    (hx : x ∈ e.source) (hφx : φ x ∈ d.source) (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ x) :
    (q.pullback φ).coeff e (e x) =
      q.coeff d (d (φ x)) * (deriv ((d ∘ φ) ∘ e.symm) (e x)) ^ 2 := by
  have hq := q.coeff_smul_mvfderiv_sq hd (d.map_source hφx); rw [d.left_inv hφx] at hq
  have hdφ := mdifferentiableAt_of_mem_maximalAtlas hd hφx
  have hdc := (OneForm.coeff_eq_iff (mvfderiv 𝓘(ℂ) (d ∘ φ)) he hx).mp
    (OneForm.coeff_mvfderiv he (e.map_source hx))
  rw [coeff_eq_iff _ he hx]
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [pullback_apply, ← hq]
  have hdcv : deriv ((d ∘ φ) ∘ e.symm) (e x) * mvfderiv 𝓘(ℂ) e x v =
      mvfderiv 𝓘(ℂ) (d ∘ φ) x v := by
    simpa only [smul_apply, smul_eq_mul] using congrArg (fun L ↦ L v) hdc
  have hdcw : deriv ((d ∘ φ) ∘ e.symm) (e x) * mvfderiv 𝓘(ℂ) e x w =
      mvfderiv 𝓘(ℂ) (d ∘ φ) x w := by
    simpa only [smul_apply, smul_eq_mul] using congrArg (fun L ↦ L w) hdc
  simp only [smul_apply, OneForm.sq_apply, smul_eq_mul, mvfderiv_comp_apply x hdφ hφ] at hdcv hdcw ⊢
  calc
    q.coeff d (d (φ x)) * deriv ((d ∘ φ) ∘ e.symm) (e x) ^ 2 *
        (mvfderiv 𝓘(ℂ) e x v * mvfderiv 𝓘(ℂ) e x w)
      = q.coeff d (d (φ x)) * ((deriv ((d ∘ φ) ∘ e.symm) (e x) * mvfderiv 𝓘(ℂ) e x v) *
          (deriv ((d ∘ φ) ∘ e.symm) (e x) * mvfderiv 𝓘(ℂ) e x w)) := by ring
    _ = q.coeff d (d (φ x)) * (mvfderiv 𝓘(ℂ) d (φ x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x v) *
          mvfderiv 𝓘(ℂ) d (φ x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ x w)) := by rw [hdcv, hdcw]

/-- Local germ formula for the coefficient of a pulled-back quadratic differential. -/
theorem coeff_pullback_eventuallyEq [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    (q : QuadraticDifferential Y) {φ : X → Y} {x : X}
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) :
    (q.pullback φ).coeff (chartAt ℂ x) =ᶠ[𝓝 (chartAt ℂ x x)]
      (q.coeff (chartAt ℂ (φ x)) ∘ ((chartAt ℂ (φ x) ∘ φ) ∘ (chartAt ℂ x).symm)) *
        (deriv ((chartAt ℂ (φ x) ∘ φ) ∘ (chartAt ℂ x).symm)) ^ 2 := by
  let e := chartAt ℂ x; let d := chartAt ℂ (φ x)
  have hφx := hφ.self_of_nhds.continuousAt.eventually
    (d.open_source.mem_nhds (mem_chart_source ℂ (φ x)))
  have he := e.continuousAt_symm (e.map_source (mem_chart_source ℂ x))
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x)),
    he.eventually (by simpa only [e.left_inv (mem_chart_source ℂ x)] using hφ.and hφx)]
    with z hz hzφ
  simpa only [e, d, (chartAt ℂ x).right_inv hz, Pi.mul_apply, Pi.pow_apply, comp_apply] using
    q.coeff_pullback (chart_mem_maximalAtlas x) (chart_mem_maximalAtlas (φ x))
      (e.map_target hz) hzφ.2 hzφ.1

end Coeff

end QuadraticDifferential

end TauCeti.RiemannSurface
