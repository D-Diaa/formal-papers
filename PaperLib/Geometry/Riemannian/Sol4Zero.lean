/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Normed.Group.Prod
public import TauCeti.Analysis.Normed.Operator.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The four-dimensional Thurston model geometry $\mathrm{Sol}_0^4$

`ThurstonGeometry.Sol4Zero` is `ℝ⁴`, with coordinates `(x, y, z, t)`, carrying the analytic
left-invariant Riemannian metric `e^{-2t}(dx² + dy²) + e^{4t} dz² + dt²` of the four-dimensional
solvable Lie group `ℝ³ ⋊ ℝ` in which `t ∈ ℝ` acts on `ℝ³` by
`t • (x, y, z) = (e^t x, e^t y, e^{-2t} z)`. It is one of the nineteen four-dimensional model
geometries in Filipkiewicz's classification (with continuous isotropy `SO(2)`).

In the left-invariant orthonormal frame
`e₁ = e^t ∂_x`, `e₂ = e^t ∂_y`, `e₃ = e^{-2t} ∂_z`, `e₄ = ∂_t`,
the non-zero Lie brackets are `[e₁, e₄] = -e₁`, `[e₂, e₄] = -e₂`, and `[e₃, e₄] = 2 e₃`,
and the Levi-Civita connection is determined by `∇_{e₁} e₁ = e₄`, `∇_{e₁} e₄ = -e₁`,
`∇_{e₂} e₂ = e₄`, `∇_{e₂} e₄ = -e₂`, `∇_{e₃} e₃ = -2 e₄`, and `∇_{e₃} e₄ = 2 e₃`.
Together with the two compatible almost complex structures `J₁, J₂` satisfying
`J₁ e₁ = e₂, J₁ e₃ = e₄` and `J₂ e₁ = e₂, J₂ e₃ = -e₄`, the curvature tensor takes the explicit
algebraic form of D'haene, Inoguchi, and Van der Veken, and the Ricci tensor is `-6 dt ⊗ dt`.

All results are proved under standard Lean axioms.

## References

* R. P. Filipkiewicz, *Four-dimensional geometries*, Ph.D. thesis, University of Warwick, 1983.
* C. T. C. Wall, *Geometric structures on compact complex analytic surfaces*, Topology 25 (1986),
  no. 2, 119–153.
* Z. Erjavec and J. Inoguchi, *Minimal submanifolds in $\mathrm{Sol}_0^4$*, J. Geom. Anal. 33
  (2023), Paper No. 274.
* M. D'haene, J. Inoguchi, and J. Van der Veken, *Parallel and totally umbilical hypersurfaces of
  the four-dimensional Thurston geometry $\mathrm{Sol}_0^4$*, Math. Nachr. 297 (2024), 4555–4571.
-/

public section

open Bundle Manifold CovariantDerivative VectorField Real
open scoped ContDiff Manifold Matrix

noncomputable section

namespace ThurstonGeometry

/-- Thurston's four-dimensional model geometry $\mathrm{Sol}_0^4$: the space `ℝ⁴`, with
coordinates `(x, y, z, t)`, carrying the analytic left-invariant Riemannian metric
`e^{-2t}(dx² + dy²) + e^{4t} dz² + dt²` of the solvable Lie group `ℝ³ ⋊ ℝ`. -/
@[expose] def Sol4Zero : Type := ℝ × ℝ × ℝ × ℝ

namespace Sol4Zero

local notation "P4" => ℝ × ℝ × ℝ × ℝ
local notation "J4" => 𝓘(ℝ, P4)

/-- The coordinates `(x, y, z, t)` of a point of `Sol4Zero`, as an equivalence with `ℝ⁴`. -/
@[expose] def toProd : Sol4Zero ≃ P4 := Equiv.refl _

instance : TopologicalSpace Sol4Zero := inferInstanceAs (TopologicalSpace P4)

instance : T2Space Sol4Zero := inferInstanceAs (T2Space P4)

/-- `Sol4Zero` is contractible: its underlying topology is that of `ℝ⁴`. -/
instance : ContractibleSpace Sol4Zero := inferInstanceAs (ContractibleSpace P4)

instance : ChartedSpace P4 Sol4Zero := inferInstanceAs (ChartedSpace P4 P4)

instance : IsManifold J4 ω Sol4Zero := inferInstanceAs (IsManifold J4 ω P4)

/-- The point of `Sol4Zero` with coordinates `(x, y, z, t)`. -/
@[expose] def mk (x y z t : ℝ) : Sol4Zero := toProd.symm (x, y, z, t)

/-- The first horizontal coordinate `x` of a point of `Sol4Zero`. -/
@[expose] def x (p : Sol4Zero) : ℝ := (toProd p).1

/-- The second horizontal coordinate `y` of a point of `Sol4Zero`. -/
@[expose] def y (p : Sol4Zero) : ℝ := (toProd p).2.1

/-- The third horizontal coordinate `z` of a point of `Sol4Zero`. -/
@[expose] def z (p : Sol4Zero) : ℝ := (toProd p).2.2.1

/-- The fourth (height) coordinate `t` of a point of `Sol4Zero`. -/
@[expose] def t (p : Sol4Zero) : ℝ := (toProd p).2.2.2

@[simp] theorem x_mk (a b c d : ℝ) : (mk a b c d).x = a := (rfl)

@[simp] theorem y_mk (a b c d : ℝ) : (mk a b c d).y = b := (rfl)

@[simp] theorem z_mk (a b c d : ℝ) : (mk a b c d).z = c := (rfl)

@[simp] theorem t_mk (a b c d : ℝ) : (mk a b c d).t = d := (rfl)

@[simp] theorem toProd_mk (a b c d : ℝ) : toProd (mk a b c d) = (a, b, c, d) := (rfl)

@[simp] theorem x_toProd_symm (r : P4) : (toProd.symm r).x = r.1 := (rfl)

@[simp] theorem y_toProd_symm (r : P4) : (toProd.symm r).y = r.2.1 := (rfl)

@[simp] theorem z_toProd_symm (r : P4) : (toProd.symm r).z = r.2.2.1 := (rfl)

@[simp] theorem t_toProd_symm (r : P4) : (toProd.symm r).t = r.2.2.2 := (rfl)

@[simp] theorem fst_toProd (p : Sol4Zero) : (toProd p).1 = p.x := (rfl)

@[simp] theorem fst_snd_toProd (p : Sol4Zero) : (toProd p).2.1 = p.y := (rfl)

@[simp] theorem fst_snd_snd_toProd (p : Sol4Zero) : (toProd p).2.2.1 = p.z := (rfl)

@[simp] theorem snd_snd_snd_toProd (p : Sol4Zero) : (toProd p).2.2.2 = p.t := (rfl)

/-- A point of `Sol4Zero` is determined by its four coordinates. -/
@[ext]
theorem ext {p q : Sol4Zero} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z)
    (ht : p.t = q.t) : p = q :=
  toProd.injective (Prod.ext hx (Prod.ext hy (Prod.ext hz ht)))

@[simp]
theorem mk_x_y_z_t (p : Sol4Zero) : mk p.x p.y p.z p.t = p := (rfl)

/-- The global coordinate diffeomorphism of `Sol4Zero` with `ℝ⁴`. -/
@[expose] def toProdDiffeomorph : Sol4Zero ≃ₘ⟮J4, J4⟯ P4 where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph : ⇑toProdDiffeomorph = toProd := (rfl)

@[simp] theorem coe_toProdDiffeomorph_symm : ⇑toProdDiffeomorph.symm = toProd.symm := (rfl)

/-! ### The solvable Lie group structure and faithful matrix representation -/

/-- The semidirect product multiplication on `Sol4Zero`. -/
instance : Mul Sol4Zero :=
  ⟨fun p q ↦ mk (p.x + exp p.t * q.x) (p.y + exp p.t * q.y)
    (p.z + exp (-2 * p.t) * q.z) (p.t + q.t)⟩

instance : One Sol4Zero := ⟨mk 0 0 0 0⟩

instance : Inv Sol4Zero :=
  ⟨fun p ↦ mk (-(exp (-p.t) * p.x)) (-(exp (-p.t) * p.y)) (-(exp (2 * p.t) * p.z)) (-p.t)⟩

@[simp] theorem x_mul (p q : Sol4Zero) : (p * q).x = p.x + exp p.t * q.x := (rfl)

@[simp] theorem y_mul (p q : Sol4Zero) : (p * q).y = p.y + exp p.t * q.y := (rfl)

@[simp] theorem z_mul (p q : Sol4Zero) : (p * q).z = p.z + exp (-2 * p.t) * q.z := (rfl)

@[simp] theorem t_mul (p q : Sol4Zero) : (p * q).t = p.t + q.t := (rfl)

@[simp] theorem x_one : (1 : Sol4Zero).x = 0 := (rfl)

@[simp] theorem y_one : (1 : Sol4Zero).y = 0 := (rfl)

@[simp] theorem z_one : (1 : Sol4Zero).z = 0 := (rfl)

@[simp] theorem t_one : (1 : Sol4Zero).t = 0 := (rfl)

@[simp] theorem x_inv (p : Sol4Zero) : p⁻¹.x = -(exp (-p.t) * p.x) := (rfl)

@[simp] theorem y_inv (p : Sol4Zero) : p⁻¹.y = -(exp (-p.t) * p.y) := (rfl)

@[simp] theorem z_inv (p : Sol4Zero) : p⁻¹.z = -(exp (2 * p.t) * p.z) := (rfl)

@[simp] theorem t_inv (p : Sol4Zero) : p⁻¹.t = -p.t := (rfl)

private theorem exp_neg_sub (a b : ℝ) : exp (-a - b) = exp (-a) * exp (-b) := by
  rw [sub_eq_add_neg, exp_add]

/-- `Sol4Zero` is a group: the semidirect product `ℝ³ ⋊ ℝ` in which `t ∈ ℝ` acts on `ℝ³` by
`diag(e^t, e^t, e^{-2t})`. -/
instance instGroup : Group Sol4Zero where
  mul_assoc p q r := by ext <;> simp [mul_add, exp_add] <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

/-- The faithful `4 × 4` upper-triangular affine matrix representation of `Sol4Zero`. -/
@[expose] def toMatrix (p : Sol4Zero) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![exp p.t, 0, 0, p.x;
     0, exp p.t, 0, p.y;
     0, 0, exp (-2 * p.t), p.z;
     0, 0, 0, 1]

@[simp]
theorem toMatrix_one : toMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix]

@[simp]
theorem toMatrix_mul (p q : Sol4Zero) : toMatrix (p * q) = toMatrix p * toMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_four, mul_add, exp_add] <;> ring

/-- Distinct elements of `Sol4Zero` have distinct matrix representatives. -/
theorem toMatrix_injective : Function.Injective toMatrix := by
  intro p q h
  have h00 : exp p.t = exp q.t := by simpa [toMatrix] using congrFun (congrFun h 0) 0
  have h03 : p.x = q.x := by simpa [toMatrix] using congrFun (congrFun h 0) 3
  have h13 : p.y = q.y := by simpa [toMatrix] using congrFun (congrFun h 1) 3
  have h23 : p.z = q.z := by simpa [toMatrix] using congrFun (congrFun h 2) 3
  exact ext h03 h13 h23 (exp_injective h00)

private theorem det_toMatrix (p : Sol4Zero) : (toMatrix p).det = 1 := by
  have hut : (toMatrix p).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [toMatrix]
  rw [Matrix.det_of_isUpperTriangular hut, Fin.prod_univ_four]
  simp [toMatrix, ← exp_add]
  ring_nf

/-- The injective group homomorphism from `Sol4Zero` into `GL(4, ℝ)`. -/
@[expose] def toMatrixHom : Sol4Zero →* Matrix.GeneralLinearGroup (Fin 4) ℝ where
  toFun p := Matrix.GeneralLinearGroup.mkOfDetNeZero (toMatrix p)
    (by rw [det_toMatrix]; exact one_ne_zero)
  map_one' := Units.ext toMatrix_one
  map_mul' p q := Units.ext (toMatrix_mul p q)

@[simp]
theorem coe_toMatrixHom (p : Sol4Zero) :
    (toMatrixHom p : Matrix (Fin 4) (Fin 4) ℝ) = toMatrix p := (rfl)

/-- The group homomorphism `toMatrixHom : Sol4Zero →* GL(4, ℝ)` is injective. -/
theorem toMatrixHom_injective : Function.Injective toMatrixHom := fun _ _ h ↦
  toMatrix_injective (congrArg Units.val h)

/-! ### The analytic left-invariant Riemannian metric -/

private def xL : P4 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

private def yL : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private def zL : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def tL : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def form (s : ℝ) : P4 →L[ℝ] P4 →L[ℝ] ℝ :=
  (exp (-2 * s) • xL).smulRight xL + (exp (-2 * s) • yL).smulRight yL +
    (exp (4 * s) • zL).smulRight zL + tL.smulRight tL

private theorem form_apply (s : ℝ) (v w : P4) :
    form s v w = exp (-2 * s) * v.1 * w.1 + exp (-2 * s) * v.2.1 * w.2.1 +
      exp (4 * s) * v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2 := by
  simp [form, xL, yL, zL, tL]

private theorem contDiff_form : ContDiff ℝ ω fun r : P4 ↦ form r.2.2.2 := by
  have ht : ContDiff ℝ ω fun r : P4 ↦ r.2.2.2 := tL.contDiff
  unfold form
  exact (((((contDiff_const.mul ht).exp.smul_const _).smulRight contDiff_const).add
    (((contDiff_const.mul ht).exp.smul_const _).smulRight contDiff_const)).add
    (((contDiff_const.mul ht).exp.smul_const _).smulRight contDiff_const)).add contDiff_const

private theorem norm_mul_self_le_sum_sq (v : P4) :
    ‖v‖ * ‖v‖ ≤ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 := by
  have hv : ‖v‖ ≤ √(v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2) := by
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩ <;>
      refine Real.abs_le_sqrt ?_ <;>
      nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2.1, sq_nonneg v.2.2.2]
  exact (mul_self_le_mul_self (norm_nonneg v) hv).trans (Real.mul_self_sqrt (by positivity)).le

private theorem isCoercive_form (s : ℝ) : IsCoercive (form s) := by
  refine ⟨exp (-4 * |s|), exp_pos _, fun v ↦ ?_⟩
  have h₁ : exp (-4 * |s|) ≤ exp (-2 * s) :=
    exp_le_exp.2 (by linarith [le_abs_self s, abs_nonneg s])
  have h₂ : exp (-4 * |s|) ≤ exp (4 * s) := exp_le_exp.2 (by linarith [neg_abs_le s])
  have h₃ : exp (-4 * |s|) ≤ 1 := exp_le_one_iff.2 (by linarith [abs_nonneg s])
  have hv : ‖v‖ * ‖v‖ ≤ v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2 := by
    simpa only [sq] using norm_mul_self_le_sum_sq v
  rw [form_apply, mul_assoc]
  calc exp (-4 * |s|) * (‖v‖ * ‖v‖)
      ≤ exp (-4 * |s|) *
          (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2) :=
        mul_le_mul_of_nonneg_left hv (exp_pos _).le
    _ ≤ exp (-2 * s) * v.1 * v.1 + exp (-2 * s) * v.2.1 * v.2.1 +
          exp (4 * s) * v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2 := by
        nlinarith [mul_le_mul_of_nonneg_right h₁ (mul_self_nonneg v.1),
          mul_le_mul_of_nonneg_right h₁ (mul_self_nonneg v.2.1),
          mul_le_mul_of_nonneg_right h₂ (mul_self_nonneg v.2.2.1),
          mul_le_mul_of_nonneg_right h₃ (mul_self_nonneg v.2.2.2)]

/-- The analytic left-invariant Riemannian metric `e^{-2t}(dx² + dy²) + e^{4t} dz² + dt²` on
`Sol4Zero`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric J4 ω P4 (fun p : Sol4Zero ↦ TangentSpace J4 p) :=
  TauCeti.coerciveRiemannianMetric (fun r : P4 ↦ form r.2.2.2) contDiff_form
    (fun r v w ↦ by rw [form_apply, form_apply]; ring) fun r ↦ isCoercive_form r.2.2.2

/-- The metric of `Sol4Zero` at `p` evaluated in global model coordinates. -/
@[simp]
theorem riemannianMetric_inner (p : Sol4Zero) (v w : TangentSpace J4 p) :
    riemannianMetric.inner p v w =
      exp (-2 * p.t) * (tangentSpaceCastModel J4 p v).1 * (tangentSpaceCastModel J4 p w).1 +
        exp (-2 * p.t) * (tangentSpaceCastModel J4 p v).2.1 *
          (tangentSpaceCastModel J4 p w).2.1 +
        exp (4 * p.t) * (tangentSpaceCastModel J4 p v).2.2.1 *
          (tangentSpaceCastModel J4 p w).2.2.1 +
        (tangentSpaceCastModel J4 p v).2.2.2 * (tangentSpaceCastModel J4 p w).2.2.2 :=
  (TauCeti.coerciveRiemannianMetric_inner _ _ _ _ (toProd p) v w).trans (form_apply _ _ _)

/-- `Sol4Zero` carries the metric `e^{-2t}(dx² + dy²) + e^{4t} dz² + dt²`. -/
instance : RiemannianBundle (fun p : Sol4Zero ↦ TangentSpace J4 p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- The metric of `Sol4Zero` is analytic. -/
instance : IsContMDiffRiemannianBundle J4 ω P4 (fun p : Sol4Zero ↦ TangentSpace J4 p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- The metric of `Sol4Zero` is continuous. -/
instance : IsContinuousRiemannianBundle P4 (fun p : Sol4Zero ↦ TangentSpace J4 p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- The inner product of two tangent vectors `v`, `w` at a point `p` of `Sol4Zero` is
`e^{-2t}(v₁ w₁ + v₂ w₂) + e^{4t} v₃ w₃ + v₄ w₄`. -/
@[simp]
theorem inner_def (p : Sol4Zero) (v w : TangentSpace J4 p) :
    inner ℝ v w =
      exp (-2 * p.t) * (tangentSpaceCastModel J4 p v).1 * (tangentSpaceCastModel J4 p w).1 +
        exp (-2 * p.t) * (tangentSpaceCastModel J4 p v).2.1 *
          (tangentSpaceCastModel J4 p w).2.1 +
        exp (4 * p.t) * (tangentSpaceCastModel J4 p v).2.2.1 *
          (tangentSpaceCastModel J4 p w).2.2.1 +
        (tangentSpaceCastModel J4 p v).2.2.2 * (tangentSpaceCastModel J4 p w).2.2.2 :=
  riemannianMetric_inner p v w

/-! ### Left-invariant orthonormal frame and Lie brackets -/

/-- The vector field with constant value `v` in the global coordinates of `Sol4Zero`. -/
@[expose] def constantField (v : P4) (p : Sol4Zero) : TangentSpace J4 p :=
  (tangentSpaceCastModel J4 p).symm v

@[simp]
theorem constantField_apply (v : P4) (p : Sol4Zero) :
    constantField v p = (tangentSpaceCastModel J4 p).symm v := (rfl)

/-- Constant coordinate fields are smooth as sections of the tangent bundle. -/
theorem contMDiff_constantField (v : P4) :
    ContMDiff J4 ((J4).prod J4) ∞
      (fun q ↦ (⟨q, constantField v q⟩ : TangentBundle J4 Sol4Zero)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : P4 ↦ v)).2 contDiff_const

/-- Constant coordinate fields are differentiable as sections of the tangent bundle. -/
theorem mdifferentiableAt_constantField (v : P4) (p : Sol4Zero) :
    MDifferentiableAt J4 ((J4).prod J4)
      (fun q ↦ (⟨q, constantField v q⟩ : TangentBundle J4 Sol4Zero)) p :=
  (contMDiff_constantField v p).mdifferentiableAt (by simp)

/-- Constant coordinate fields on `Sol4Zero` have zero Lie bracket. -/
@[simp]
theorem mlieBracket_constantField (u v : P4) (p : Sol4Zero) :
    mlieBracket J4 (constantField u) (constantField v) p = 0 :=
  mlieBracket_const_model_space u v (toProd p)

/-- The first left-invariant orthonormal frame field `e₁ = e^t ∂_x`. -/
@[expose] def e1 (p : Sol4Zero) : TangentSpace J4 p := constantField (exp p.t, 0, 0, 0) p

/-- The second left-invariant orthonormal frame field `e₂ = e^t ∂_y`. -/
@[expose] def e2 (p : Sol4Zero) : TangentSpace J4 p := constantField (0, exp p.t, 0, 0) p

/-- The third left-invariant orthonormal frame field `e₃ = e^{-2t} ∂_z`. -/
@[expose] def e3 (p : Sol4Zero) : TangentSpace J4 p := constantField (0, 0, exp (-2 * p.t), 0) p

/-- The fourth left-invariant orthonormal frame field `e₄ = ∂_t`. -/
@[expose] def e4 (p : Sol4Zero) : TangentSpace J4 p := constantField (0, 0, 0, 1) p

/-- The indexed left-invariant orthonormal frame `(e₁, e₂, e₃, e₄)` on `Sol4Zero`. -/
@[expose] def eFrame : Fin 4 → Π p : Sol4Zero, TangentSpace J4 p := ![e1, e2, e3, e4]

@[simp] theorem eFrame_zero : eFrame 0 = e1 := (rfl)

@[simp] theorem eFrame_one : eFrame 1 = e2 := (rfl)

@[simp] theorem eFrame_two : eFrame 2 = e3 := (rfl)

@[simp] theorem eFrame_three : eFrame 3 = e4 := (rfl)

/-- At every point `p : Sol4Zero`, `(e₁(p), e₂(p), e₃(p), e₄(p))` is an orthonormal family. -/
theorem orthonormal_eFrame (p : Sol4Zero) : Orthonormal ℝ (fun i ↦ eFrame i p) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [norm_eq_sqrt_real_inner, ← Real.sqrt_one]
    congr 1
    fin_cases i
    · change inner ℝ (e1 p) (e1 p) = 1; rw [inner_def]; simp [e1, ← exp_add]; ring
    · change inner ℝ (e2 p) (e2 p) = 1; rw [inner_def]; simp [e2, ← exp_add]; ring
    · change inner ℝ (e3 p) (e3 p) = 1; rw [inner_def]; simp [e3, ← exp_add]; ring
    · change inner ℝ (e4 p) (e4 p) = 1; rw [inner_def]; simp [e4]
  · fin_cases i <;> fin_cases j <;> simp_all [eFrame, e1, e2, e3, e4]

/-- The left-invariant orthonormal basis `(e₁(p), e₂(p), e₃(p), e₄(p))` of `T_p Sol4Zero`. -/
@[expose] def eBasis (p : Sol4Zero) : OrthonormalBasis (Fin 4) ℝ (TangentSpace J4 p) :=
  OrthonormalBasis.mk (orthonormal_eFrame p) <| by
    intro v _
    let u := tangentSpaceCastModel J4 p v
    have hv : v = (exp (-p.t) * u.1) • eFrame 0 p + (exp (-p.t) * u.2.1) • eFrame 1 p +
        (exp (2 * p.t) * u.2.2.1) • eFrame 2 p + u.2.2.2 • eFrame 3 p := by
      apply (tangentSpaceCastModel J4 p).injective
      simp only [u, eFrame_zero, eFrame_one, eFrame_two, eFrame_three, e1, e2, e3, e4,
        constantField_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      ext <;> simp [mul_right_comm, ← exp_add]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))

@[simp]
theorem eBasis_apply (p : Sol4Zero) (i : Fin 4) : eBasis p i = eFrame i p := by
  simp [eBasis]

private theorem hasFDerivAt_exp_t (c : ℝ) (p : Sol4Zero) :
    HasFDerivAt (fun q : P4 ↦ exp (c * q.2.2.2)) (exp (c * p.t) • c • tL) (toProd p) :=
  (tL.hasFDerivAt.const_mul c).exp

private theorem contMDiff_exp_t (c : ℝ) :
    ContMDiff J4 𝓘(ℝ) ∞ (fun q : Sol4Zero ↦ exp (c * q.t)) :=
  ((contDiff_const.mul tL.contDiff).exp).contMDiff

/-- The directional derivative of `q ↦ exp (c * q.t)` along a constant coordinate field. -/
theorem mvfderiv_exp_t (c : ℝ) (p : Sol4Zero) (u : P4) :
    mvfderiv J4 (fun q : Sol4Zero ↦ exp (c * q.t)) p (constantField u p) =
      exp (c * p.t) * c * u.2.2.2 := by
  rw [constantField_apply]
  change mvfderiv J4 (fun q : P4 ↦ exp (c * q.2.2.2)) (toProd p) u = _
  rw [mvfderiv_eq_fderiv, (hasFDerivAt_exp_t c p).fderiv]
  change exp (c * p.t) • c • tL u = _
  simp [tL, mul_assoc]

private theorem contMDiff_exp_smul_const (c : ℝ) (v : P4) :
    ContMDiff J4 ((J4).prod J4) ∞
      (fun q : Sol4Zero ↦
        (⟨q, ((fun r : Sol4Zero ↦ exp (c * r.t)) • constantField v) q⟩ :
          TangentBundle J4 Sol4Zero)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun r : P4 ↦ exp (c * r.2.2.2) • v)).2
    (((contDiff_const.mul tL.contDiff).exp).smul contDiff_const)

private theorem e1_eq_smul :
    e1 = (fun q : Sol4Zero ↦ exp (1 * q.t)) • constantField (1, 0, 0, 0) := by
  funext q; apply (tangentSpaceCastModel J4 q).injective; simp [e1]

private theorem e2_eq_smul :
    e2 = (fun q : Sol4Zero ↦ exp (1 * q.t)) • constantField (0, 1, 0, 0) := by
  funext q; apply (tangentSpaceCastModel J4 q).injective; simp [e2]

private theorem e3_eq_smul :
    e3 = (fun q : Sol4Zero ↦ exp (-2 * q.t)) • constantField (0, 0, 1, 0) := by
  funext q; apply (tangentSpaceCastModel J4 q).injective; simp [e3]

private theorem e4_eq_smul :
    e4 = (fun q : Sol4Zero ↦ exp (0 * q.t)) • constantField (0, 0, 0, 1) := by
  funext q; simp [e4]

/-- The frame vector field `e₁` is smooth. -/
theorem contMDiff_e1 :
    ContMDiff J4 ((J4).prod J4) ∞ (fun q ↦ (⟨q, e1 q⟩ : TangentBundle J4 Sol4Zero)) := by
  simpa only [e1_eq_smul] using contMDiff_exp_smul_const 1 (1, 0, 0, 0)

/-- The frame vector field `e₂` is smooth. -/
theorem contMDiff_e2 :
    ContMDiff J4 ((J4).prod J4) ∞ (fun q ↦ (⟨q, e2 q⟩ : TangentBundle J4 Sol4Zero)) := by
  simpa only [e2_eq_smul] using contMDiff_exp_smul_const 1 (0, 1, 0, 0)

/-- The frame vector field `e₃` is smooth. -/
theorem contMDiff_e3 :
    ContMDiff J4 ((J4).prod J4) ∞ (fun q ↦ (⟨q, e3 q⟩ : TangentBundle J4 Sol4Zero)) := by
  simpa only [e3_eq_smul] using contMDiff_exp_smul_const (-2) (0, 0, 1, 0)

/-- The frame vector field `e₄` is smooth. -/
theorem contMDiff_e4 :
    ContMDiff J4 ((J4).prod J4) ∞ (fun q ↦ (⟨q, e4 q⟩ : TangentBundle J4 Sol4Zero)) :=
  contMDiff_constantField (0, 0, 0, 1)

private theorem mlieBracket_exp_const (c₁ c₂ : ℝ) (u v : P4) (p : Sol4Zero) :
    mlieBracket J4 ((fun q : Sol4Zero ↦ exp (c₁ * q.t)) • constantField u)
      ((fun q : Sol4Zero ↦ exp (c₂ * q.t)) • constantField v) p =
      (exp (c₁ * p.t) * exp (c₂ * p.t) * c₂ * u.2.2.2) • constantField v p -
        (exp (c₂ * p.t) * exp (c₁ * p.t) * c₁ * v.2.2.2) • constantField u p := by
  have hf₁ : MDifferentiableAt J4 𝓘(ℝ) (fun q : Sol4Zero ↦ exp (c₁ * q.t)) p :=
    (contMDiff_exp_t c₁ p).mdifferentiableAt (by simp)
  have hf₂ : MDifferentiableAt J4 𝓘(ℝ) (fun q : Sol4Zero ↦ exp (c₂ * q.t)) p :=
    (contMDiff_exp_t c₂ p).mdifferentiableAt (by simp)
  rw [mlieBracket_smul_right hf₂ (mdifferentiableAt_constantField v p),
    mlieBracket_smul_left (W := constantField v) hf₁ (mdifferentiableAt_constantField u p)]
  simp only [mlieBracket_constantField, smul_zero, map_smul,
    mvfderiv_exp_t, Pi.smul_apply', smul_eq_mul]
  apply (tangentSpaceCastModel J4 p).injective
  ext <;> simp <;> ring

@[simp] theorem mlieBracket_e1_e2 (p : Sol4Zero) : mlieBracket J4 e1 e2 p = 0 := by
  rw [e1_eq_smul, e2_eq_smul, mlieBracket_exp_const]; simp

@[simp] theorem mlieBracket_e1_e3 (p : Sol4Zero) : mlieBracket J4 e1 e3 p = 0 := by
  rw [e1_eq_smul, e3_eq_smul, mlieBracket_exp_const]; simp

@[simp] theorem mlieBracket_e2_e3 (p : Sol4Zero) : mlieBracket J4 e2 e3 p = 0 := by
  rw [e2_eq_smul, e3_eq_smul, mlieBracket_exp_const]; simp

@[simp] theorem mlieBracket_e1_e4 (p : Sol4Zero) : mlieBracket J4 e1 e4 p = -e1 p := by
  rw [e1_eq_smul, e4_eq_smul, mlieBracket_exp_const]
  apply (tangentSpaceCastModel J4 p).injective; simp

@[simp] theorem mlieBracket_e2_e4 (p : Sol4Zero) : mlieBracket J4 e2 e4 p = -e2 p := by
  rw [e2_eq_smul, e4_eq_smul, mlieBracket_exp_const]
  apply (tangentSpaceCastModel J4 p).injective; simp

@[simp] theorem mlieBracket_e3_e4 (p : Sol4Zero) : mlieBracket J4 e3 e4 p = (2 : ℝ) • e3 p := by
  rw [e3_eq_smul, e4_eq_smul, mlieBracket_exp_const]
  apply (tangentSpaceCastModel J4 p).injective; simp; ring

/-! ### The Levi-Civita connection -/

private theorem mvfderiv_inner_constantField (u v w : P4) (p : Sol4Zero) :
    mvfderiv J4 (fun q ↦ inner ℝ (constantField u q) (constantField v q)) p
      (constantField w p) =
      -2 * exp (-2 * p.t) * w.2.2.2 * u.1 * v.1 -
        2 * exp (-2 * p.t) * w.2.2.2 * u.2.1 * v.2.1 +
        4 * exp (4 * p.t) * w.2.2.2 * u.2.2.1 * v.2.2.1 := by
  have heq : (fun q ↦ inner ℝ (constantField u q) (constantField v q)) =
      fun q : Sol4Zero ↦ exp (-2 * q.t) * u.1 * v.1 +
        exp (-2 * q.t) * u.2.1 * v.2.1 +
        exp (4 * q.t) * u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2 := by
    funext q
    simp only [inner_def, constantField, ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  change (mvfderiv J4 (fun q : P4 ↦ exp (-2 * q.2.2.2) * u.1 * v.1 +
    exp (-2 * q.2.2.2) * u.2.1 * v.2.1 +
    exp (4 * q.2.2.2) * u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2) (toProd p)) w = _
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ (fun q : P4 ↦ exp (-2 * q.2.2.2) * u.1 * v.1 +
    exp (-2 * q.2.2.2) * u.2.1 * v.2.1 +
    exp (4 * q.2.2.2) * u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2) (toProd p) w = _
  have h := (((((hasFDerivAt_exp_t (-2) p).mul_const u.1).mul_const v.1).add
    (((hasFDerivAt_exp_t (-2) p).mul_const u.2.1).mul_const v.2.1)).add
    (((hasFDerivAt_exp_t 4 p).mul_const u.2.2.1).mul_const v.2.2.1)).add_const
      (u.2.2.2 * v.2.2.2)
  simp only [Pi.add_apply] at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, tL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd']
  ring

/-- The Levi-Civita derivative of a constant coordinate field on `Sol4Zero`. -/
@[simp]
theorem leviCivitaConnection_const_apply (p : Sol4Zero) (u v : P4) :
    tangentSpaceCastModel J4 p
      (leviCivitaConnection J4 Sol4Zero (constantField v) p
        ((tangentSpaceCastModel J4 p).symm u)) =
      (-(u.2.2.2 * v.1 + v.2.2.2 * u.1),
        -(u.2.2.2 * v.2.1 + v.2.2.2 * u.2.1),
        2 * (u.2.2.2 * v.2.2.1 + v.2.2.2 * u.2.2.1),
        exp (-2 * p.t) * u.1 * v.1 + exp (-2 * p.t) * u.2.1 * v.2.1 -
          2 * exp (4 * p.t) * u.2.2.1 * v.2.2.1) := by
  let a : P4 := (-(u.2.2.2 * v.1 + v.2.2.2 * u.1),
    -(u.2.2.2 * v.2.1 + v.2.2.2 * u.2.1),
    2 * (u.2.2.2 * v.2.2.1 + v.2.2.2 * u.2.2.1),
    exp (-2 * p.t) * u.1 * v.1 + exp (-2 * p.t) * u.2.1 * v.2.1 -
      2 * exp (4 * p.t) * u.2.2.1 * v.2.2.1)
  have heq : leviCivitaConnection J4 Sol4Zero (constantField v) p (constantField u p) =
      constantField a p := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨w, rfl⟩ := (tangentSpaceCastModel J4 p).symm.surjective w
    have h := two_inner_leviCivitaConnection_eq_koszul (I := J4) (M := Sol4Zero)
      (mdifferentiableAt_constantField u p) (mdifferentiableAt_constantField v p)
      (mdifferentiableAt_constantField w p)
    rw [TauCeti.Manifold.koszul_apply] at h
    simp only [mlieBracket_constantField, inner_zero_left, mvfderiv_inner_constantField] at h
    simp only [inner_def, constantField, ContinuousLinearEquiv.apply_symm_apply] at h ⊢
    dsimp only [a]
    linear_combination h / 2
  exact congrArg (tangentSpaceCastModel J4 p) heq

private theorem leviCivitaConnection_exp_const_apply (c₁ c₂ : ℝ) (u v : P4) (p : Sol4Zero) :
    tangentSpaceCastModel J4 p
      (leviCivitaConnection J4 Sol4Zero
        ((fun q : Sol4Zero ↦ exp (c₂ * q.t)) • constantField v) p
        (((fun q : Sol4Zero ↦ exp (c₁ * q.t)) • constantField u) p)) =
      (exp (c₁ * p.t) * exp (c₂ * p.t) * c₂ * u.2.2.2) • v +
        (exp (c₁ * p.t) * exp (c₂ * p.t)) •
          (-(u.2.2.2 * v.1 + v.2.2.2 * u.1),
            -(u.2.2.2 * v.2.1 + v.2.2.2 * u.2.1),
            2 * (u.2.2.2 * v.2.2.1 + v.2.2.2 * u.2.2.1),
            exp (-2 * p.t) * u.1 * v.1 + exp (-2 * p.t) * u.2.1 * v.2.1 -
              2 * exp (4 * p.t) * u.2.2.1 * v.2.2.1) := by
  have hf₂ : MDifferentiableAt J4 𝓘(ℝ) (fun q : Sol4Zero ↦ exp (c₂ * q.t)) p :=
    (contMDiff_exp_t c₂ p).mdifferentiableAt (by simp)
  rw [(leviCivitaConnection J4 Sol4Zero).isCovariantDerivativeOnUniv.leibniz
    (mdifferentiableAt_constantField v p) hf₂]
  simp only [Pi.smul_apply', add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, mvfderiv_exp_t]
  simp only [constantField_apply, leviCivitaConnection_const_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp <;> ring

/-- `∇_{e₁} e₁ = e₄`. -/
@[simp] theorem leviCivitaConnection_e1_e1 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e1 p (e1 p) = e4 p := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e1_eq_smul, leviCivitaConnection_exp_const_apply]
  ext <;> simp [e4, ← exp_add]; ring

/-- `∇_{e₁} e₂ = 0`. -/
@[simp] theorem leviCivitaConnection_e1_e2 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e2 p (e1 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e1_eq_smul, e2_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₁} e₃ = 0`. -/
@[simp] theorem leviCivitaConnection_e1_e3 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e3 p (e1 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e1_eq_smul, e3_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₁} e₄ = -e₁`. -/
@[simp] theorem leviCivitaConnection_e1_e4 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e4 p (e1 p) = -e1 p := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e1_eq_smul, e4_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₂} e₁ = 0`. -/
@[simp] theorem leviCivitaConnection_e2_e1 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e1 p (e2 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e2_eq_smul, e1_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₂} e₂ = e₄`. -/
@[simp] theorem leviCivitaConnection_e2_e2 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e2 p (e2 p) = e4 p := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e2_eq_smul, leviCivitaConnection_exp_const_apply]
  ext <;> simp [e4, ← exp_add]; ring

/-- `∇_{e₂} e₃ = 0`. -/
@[simp] theorem leviCivitaConnection_e2_e3 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e3 p (e2 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e2_eq_smul, e3_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₂} e₄ = -e₂`. -/
@[simp] theorem leviCivitaConnection_e2_e4 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e4 p (e2 p) = -e2 p := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e2_eq_smul, e4_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₃} e₁ = 0`. -/
@[simp] theorem leviCivitaConnection_e3_e1 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e1 p (e3 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e3_eq_smul, e1_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₃} e₂ = 0`. -/
@[simp] theorem leviCivitaConnection_e3_e2 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e2 p (e3 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e3_eq_smul, e2_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₃} e₃ = -2 e₄`. -/
@[simp] theorem leviCivitaConnection_e3_e3 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e3 p (e3 p) = (-2 : ℝ) • e4 p := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e3_eq_smul, leviCivitaConnection_exp_const_apply]
  ext <;>
    simp only [e4, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, neg_mul, mul_neg,
      mul_zero, zero_smul, add_zero, neg_zero, mul_one, zero_sub, Prod.smul_mk, smul_eq_mul,
      zero_add, neg_smul, map_neg, map_smul, Prod.fst_neg, Prod.snd_neg, neg_inj]
  rw [← mul_assoc, ← exp_add, mul_right_comm, ← exp_add]; ring_nf; simp [exp_zero]

/-- `∇_{e₃} e₄ = 2 e₃`. -/
@[simp] theorem leviCivitaConnection_e3_e4 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e4 p (e3 p) = (2 : ℝ) • e3 p := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e3_eq_smul, e4_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp; ring

/-- `∇_{e₄} e₁ = 0`. -/
@[simp] theorem leviCivitaConnection_e4_e1 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e1 p (e4 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e4_eq_smul, e1_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₄} e₂ = 0`. -/
@[simp] theorem leviCivitaConnection_e4_e2 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e2 p (e4 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e4_eq_smul, e2_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₄} e₃ = 0`. -/
@[simp] theorem leviCivitaConnection_e4_e3 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e3 p (e4 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e4_eq_smul, e3_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-- `∇_{e₄} e₄ = 0`. -/
@[simp] theorem leviCivitaConnection_e4_e4 (p : Sol4Zero) :
    leviCivitaConnection J4 Sol4Zero e4 p (e4 p) = 0 := by
  apply (tangentSpaceCastModel J4 p).injective
  rw [e4_eq_smul, leviCivitaConnection_exp_const_apply]; ext <;> simp

/-! ### Compatible complex structures, curvature tensor, and Ricci curvature -/

/-- The first metric-compatible complex structure `J₁` on `T_p Sol4Zero`, characterized by
`J₁ e₁ = e₂`, `J₁ e₂ = -e₁`, `J₁ e₃ = e₄`, `J₁ e₄ = -e₃`. -/
@[expose] def J1 (p : Sol4Zero) : TangentSpace J4 p →ₗ[ℝ] TangentSpace J4 p where
  toFun v :=
    let u := tangentSpaceCastModel J4 p v
    (tangentSpaceCastModel J4 p).symm
      (-u.2.1, u.1, -exp (-2 * p.t) * u.2.2.2, exp (2 * p.t) * u.2.2.1)
  map_add' v w := by apply (tangentSpaceCastModel J4 p).injective; ext <;> simp <;> ring
  map_smul' r v := by apply (tangentSpaceCastModel J4 p).injective; ext <;> simp <;> ring

/-- The second metric-compatible complex structure `J₂` on `T_p Sol4Zero`, characterized by
`J₂ e₁ = e₂`, `J₂ e₂ = -e₁`, `J₂ e₃ = -e₄`, `J₂ e₄ = e₃`. -/
@[expose] def J2 (p : Sol4Zero) : TangentSpace J4 p →ₗ[ℝ] TangentSpace J4 p where
  toFun v :=
    let u := tangentSpaceCastModel J4 p v
    (tangentSpaceCastModel J4 p).symm
      (-u.2.1, u.1, exp (-2 * p.t) * u.2.2.2, -exp (2 * p.t) * u.2.2.1)
  map_add' v w := by apply (tangentSpaceCastModel J4 p).injective; ext <;> simp <;> ring
  map_smul' r v := by apply (tangentSpaceCastModel J4 p).injective; ext <;> simp <;> ring

@[simp] theorem J1_e1 (p : Sol4Zero) : J1 p (e1 p) = e2 p := by
  apply (tangentSpaceCastModel J4 p).injective; ext <;> simp [J1, e1, e2]

@[simp] theorem J1_e2 (p : Sol4Zero) : J1 p (e2 p) = -e1 p := by
  apply (tangentSpaceCastModel J4 p).injective; ext <;> simp [J1, e1, e2]

@[simp] theorem J1_e3 (p : Sol4Zero) : J1 p (e3 p) = e4 p := by
  apply (tangentSpaceCastModel J4 p).injective
  ext <;> simp only [J1, e3, e4, constantField_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply, mul_zero, neg_zero]
  rw [← exp_add]; ring_nf; exact exp_zero

@[simp] theorem J1_e4 (p : Sol4Zero) : J1 p (e4 p) = -e3 p := by
  apply (tangentSpaceCastModel J4 p).injective; ext <;> simp [J1, e3, e4]

@[simp] theorem J2_e1 (p : Sol4Zero) : J2 p (e1 p) = e2 p := by
  apply (tangentSpaceCastModel J4 p).injective; ext <;> simp [J2, e1, e2]

@[simp] theorem J2_e2 (p : Sol4Zero) : J2 p (e2 p) = -e1 p := by
  apply (tangentSpaceCastModel J4 p).injective; ext <;> simp [J2, e1, e2]

@[simp] theorem J2_e3 (p : Sol4Zero) : J2 p (e3 p) = -e4 p := by
  apply (tangentSpaceCastModel J4 p).injective
  ext <;> simp only [J2, e3, e4, constantField_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply, map_neg, Prod.fst_neg, Prod.snd_neg,
    mul_zero, neg_zero]
  rw [neg_mul, ← exp_add]; ring_nf; simp [exp_zero]

@[simp] theorem J2_e4 (p : Sol4Zero) : J2 p (e4 p) = e3 p := by
  apply (tangentSpaceCastModel J4 p).injective; ext <;> simp [J2, e3, e4]

@[simp] theorem J1_J1 (p : Sol4Zero) (v : TangentSpace J4 p) : J1 p (J1 p v) = -v := by
  apply (tangentSpaceCastModel J4 p).injective
  ext <;>
    simp only [J1, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply,
      map_neg, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul, ← mul_assoc] <;>
    (rw [← exp_add]; ring_nf; simp [exp_zero])

@[simp] theorem J2_J2 (p : Sol4Zero) (v : TangentSpace J4 p) : J2 p (J2 p v) = -v := by
  apply (tangentSpaceCastModel J4 p).injective
  ext <;>
    simp only [J2, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply,
      map_neg, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul, ← mul_assoc] <;>
    (rw [← exp_add]; ring_nf; simp [exp_zero])

/-- Orthogonal projection onto the distinguished unit direction `e₄(p)`. -/
@[expose] def projE4 (p : Sol4Zero) (v : TangentSpace J4 p) : TangentSpace J4 p :=
  inner ℝ v (e4 p) • e4 p

private def spatialConnection (u v : P4) : P4 :=
  (-(u.2.2.2 * v.1 + v.2.2.2 * u.1), -(u.2.2.2 * v.2.1 + v.2.2.2 * u.2.1),
    2 * (u.2.2.2 * v.2.2.1 + v.2.2.2 * u.2.2.1), 0)

private theorem connection_const (u v : P4) :
    (fun q ↦ leviCivitaConnection J4 Sol4Zero (constantField v) q (constantField u q)) =
      constantField (spatialConnection u v) +
        (fun q : Sol4Zero ↦ exp (-2 * q.t)) • constantField (0, 0, 0, u.1 * v.1 + u.2.1 * v.2.1) +
        (fun q : Sol4Zero ↦ exp (4 * q.t)) • constantField (0, 0, 0, -2 * u.2.2.1 * v.2.2.1) := by
  funext q
  apply (tangentSpaceCastModel J4 q).injective
  rw [constantField_apply, leviCivitaConnection_const_apply]
  ext <;> simp [spatialConnection]; ring

private theorem second_connection_const (p : Sol4Zero) (u v w : P4) :
    tangentSpaceCastModel J4 p
      (leviCivitaConnection J4 Sol4Zero
        (fun q ↦ leviCivitaConnection J4 Sol4Zero (constantField w) q (constantField v q)) p
        (constantField u p)) =
      (u.2.2.2 * (v.2.2.2 * w.1 + w.2.2.2 * v.1) -
          (exp (-2 * p.t) * (v.1 * w.1 + v.2.1 * w.2.1) -
            2 * exp (4 * p.t) * v.2.2.1 * w.2.2.1) * u.1,
        u.2.2.2 * (v.2.2.2 * w.2.1 + w.2.2.2 * v.2.1) -
          (exp (-2 * p.t) * (v.1 * w.1 + v.2.1 * w.2.1) -
            2 * exp (4 * p.t) * v.2.2.1 * w.2.2.1) * u.2.1,
        4 * u.2.2.2 * (v.2.2.2 * w.2.2.1 + w.2.2.2 * v.2.2.1) +
          2 * (exp (-2 * p.t) * (v.1 * w.1 + v.2.1 * w.2.1) -
            2 * exp (4 * p.t) * v.2.2.1 * w.2.2.1) * u.2.2.1,
        -exp (-2 * p.t) * u.1 * (v.2.2.2 * w.1 + w.2.2.2 * v.1) -
          exp (-2 * p.t) * u.2.1 * (v.2.2.2 * w.2.1 + w.2.2.2 * v.2.1) -
          4 * exp (4 * p.t) * u.2.2.1 * (v.2.2.2 * w.2.2.1 + w.2.2.2 * v.2.2.1) -
          2 * exp (-2 * p.t) * u.2.2.2 * (v.1 * w.1 + v.2.1 * w.2.1) -
          8 * exp (4 * p.t) * u.2.2.2 * v.2.2.1 * w.2.2.1) := by
  let nabla := leviCivitaConnection J4 Sol4Zero
  have hneg : MDifferentiableAt J4 𝓘(ℝ) (fun q : Sol4Zero ↦ exp (-2 * q.t)) p :=
    (contMDiff_exp_t (-2) p).mdifferentiableAt (by simp)
  have hpos : MDifferentiableAt J4 𝓘(ℝ) (fun q : Sol4Zero ↦ exp (4 * q.t)) p :=
    (contMDiff_exp_t 4 p).mdifferentiableAt (by simp)
  rw [connection_const,
    nabla.isCovariantDerivativeOnUniv.add
      (mdifferentiableAt_add_section (mdifferentiableAt_constantField _ p)
        (hneg.smul_section (mdifferentiableAt_constantField _ p)))
      (hpos.smul_section (mdifferentiableAt_constantField _ p)),
    nabla.isCovariantDerivativeOnUniv.add (mdifferentiableAt_constantField _ p)
      (hneg.smul_section (mdifferentiableAt_constantField _ p)),
    nabla.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_constantField _ p) hneg,
    nabla.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_constantField _ p) hpos]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  rw [mvfderiv_exp_t, mvfderiv_exp_t]
  simp only [nabla, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
    leviCivitaConnection_const_apply]
  ext <;> simp [spatialConnection] <;> ring

/-- Coordinate formula for the Riemann curvature tensor of `Sol4Zero`. -/
theorem curvatureTensor_eq (p : Sol4Zero) (a b c : TangentSpace J4 p) :
    let u := tangentSpaceCastModel J4 p a
    let v := tangentSpaceCastModel J4 p b
    let w := tangentSpaceCastModel J4 p c
    tangentSpaceCastModel J4 p ((leviCivitaConnection J4 Sol4Zero).curvatureTensor p a b c) =
      (w.2.2.2 * (u.2.2.2 * v.1 - v.2.2.2 * u.1) +
          exp (-2 * p.t) * w.2.1 * (u.2.1 * v.1 - v.2.1 * u.1) +
          2 * exp (4 * p.t) * w.2.2.1 * (v.2.2.1 * u.1 - u.2.2.1 * v.1),
        w.2.2.2 * (u.2.2.2 * v.2.1 - v.2.2.2 * u.2.1) +
          exp (-2 * p.t) * w.1 * (u.1 * v.2.1 - v.1 * u.2.1) +
          2 * exp (4 * p.t) * w.2.2.1 * (v.2.2.1 * u.2.1 - u.2.2.1 * v.2.1),
        4 * w.2.2.2 * (u.2.2.2 * v.2.2.1 - v.2.2.2 * u.2.2.1) +
          2 * exp (-2 * p.t) * w.1 * (v.1 * u.2.2.1 - u.1 * v.2.2.1) +
          2 * exp (-2 * p.t) * w.2.1 * (v.2.1 * u.2.2.1 - u.2.1 * v.2.2.1),
        -exp (-2 * p.t) * w.1 * (u.2.2.2 * v.1 - v.2.2.2 * u.1) -
          exp (-2 * p.t) * w.2.1 * (u.2.2.2 * v.2.1 - v.2.2.2 * u.2.1) -
          4 * exp (4 * p.t) * w.2.2.1 * (u.2.2.2 * v.2.2.1 - v.2.2.2 * u.2.2.1)) := by
  let nabla := leviCivitaConnection J4 Sol4Zero
  obtain ⟨u, rfl⟩ := (tangentSpaceCastModel J4 p).symm.surjective a
  obtain ⟨v, rfl⟩ := (tangentSpaceCastModel J4 p).symm.surjective b
  obtain ⟨w, rfl⟩ := (tangentSpaceCastModel J4 p).symm.surjective c
  dsimp only
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [← constantField_apply, ← constantField_apply, ← constantField_apply]
  rw [nabla.curvatureTensor_apply p (contMDiff_constantField u)
    (contMDiff_constantField v) (contMDiff_constantField w), nabla.curvatureOperator_apply]
  rw [mlieBracket_constantField, map_zero, sub_zero, map_sub,
    second_connection_const, second_connection_const]
  ext <;> simp <;> ring

/-- Explicit algebraic formula for the Riemann curvature tensor of `Sol4Zero` in terms of the
compatible complex structures `J₁`, `J₂` and the projection `projE4` (D'haene–Inoguchi–Van der
Veken 2024). -/
theorem curvatureTensor_apply (p : Sol4Zero) (X Y Z : TangentSpace J4 p) :
    (leviCivitaConnection J4 Sol4Zero).curvatureTensor p X Y Z =
      (2 : ℝ) • (inner ℝ Y Z • X - inner ℝ X Z • Y) -
        (1 / 2 : ℝ) • (inner ℝ (J1 p Y) Z • J1 p X - inner ℝ (J1 p X) Z • J1 p Y +
          (2 * inner ℝ X (J1 p Y)) • J1 p Z) -
        (1 / 2 : ℝ) • (inner ℝ (J2 p Y) Z • J2 p X - inner ℝ (J2 p X) Z • J2 p Y +
          (2 * inner ℝ X (J2 p Y)) • J2 p Z) -
        (3 : ℝ) • (inner ℝ (projE4 p Y) Z • X + inner ℝ Y Z • projE4 p X -
          inner ℝ (projE4 p X) Z • Y - inner ℝ X Z • projE4 p Y) := by
  apply (tangentSpaceCastModel J4 p).injective
  have hneg2 : exp (-(2 * p.t)) = (exp p.t)⁻¹ ^ 2 := by
    have : (2 : ℝ) * p.t = (2 : ℕ) * p.t := by norm_num
    rw [this, exp_neg, exp_nat_mul, inv_pow]
  have hpos2 : exp (2 * p.t) = exp p.t ^ 2 := by
    have : (2 : ℝ) * p.t = (2 : ℕ) * p.t := by norm_num
    rw [this, exp_nat_mul]
  have hpos4 : exp (4 * p.t) = exp p.t ^ 4 := by
    have : (4 : ℝ) * p.t = (4 : ℕ) * p.t := by norm_num
    rw [this, exp_nat_mul]
  rw [curvatureTensor_eq]
  simp only [map_sub, map_add, map_smul, J1, J2, projE4, e4, constantField_apply,
    inner_def, ContinuousLinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, neg_mul,
    hneg2, hpos2, hpos4]
  ext <;>
    (simp only [Prod.smul_def, smul_eq_mul, Prod.fst_add, Prod.snd_add,
       Prod.fst_sub, Prod.snd_sub]
     field_simp [exp_ne_zero p.t]
     ring)

/-- The Ricci tensor of `Sol4Zero` is `-6 dt ⊗ dt` at every point. -/
@[simp↓]
theorem ricciTensor_eq (p : Sol4Zero) (u v : TangentSpace J4 p) :
    (leviCivitaConnection J4 Sol4Zero).ricciTensor p u v =
      -6 * (tangentSpaceCastModel J4 p u).2.2.2 * (tangentSpaceCastModel J4 p v).2.2.2 := by
  let b := (Module.Basis.singleton Unit ℝ).prod
    ((Module.Basis.singleton Unit ℝ).prod
      ((Module.Basis.singleton Unit ℝ).prod (Module.Basis.singleton Unit ℝ)))
  rw [(leviCivitaConnection J4 Sol4Zero).ricciTensor_eq_sum p
    (b.map (tangentSpaceCastModel J4 p).symm.toLinearEquiv)]
  simp [b, Module.Basis.map_repr, curvatureTensor_eq]
  ring

end Sol4Zero

end ThurstonGeometry
