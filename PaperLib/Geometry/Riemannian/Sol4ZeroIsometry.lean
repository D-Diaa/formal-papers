/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Sol4Zero
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Ext
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# The full isometry group of $\mathrm{Sol}_0^4$

This module determines the full Riemannian isometry group of the four-dimensional Thurston
model geometry `ThurstonGeometry.Sol4Zero` (`ℝ³ ⋊ ℝ` with analytic left-invariant metric
`e^{-2t}(dx² + dy²) + e^{4t} dz² + dt²`).

Every left translation `p ↦ g * p` is a Riemannian isometry, so `Sol4Zero` is homogeneous.
The point-stabilizer of the identity element `1 = (0, 0, 0, 0)` is isomorphic to `O(2) × ℤˣ`:
for `R ∈ O(2)` and `σ ∈ {±1}`, the linear automorphism
`(x, y, z, t) ↦ (R_{00} x + R_{01} y, R_{10} x + R_{11} y, σ z, t)`
preserves both the solvable group law and the Riemannian metric.

Using naturality of the Ricci tensor (`Ric = -6 dt ⊗ dt`), connectedness of `ℝ⁴`, metric
asymptotics along the vertical coordinate `t`, and constancy of `C^2` orthogonal maps on `ℝ²`,
we prove that every Riemannian isometry of `Sol4Zero` decomposes uniquely as a stabilizer
symmetry followed by a left translation. In particular, every isometry preserves `e₄ = ∂_t`
everywhere and preserves `e₃ = e^{-2t} ∂_z` up to a global sign. Thus
`Isom(Sol4Zero) ≃* Sol4Zero ⋊ (O(2) × ℤˣ)`, and the connected component of the identity
`Sol4Zero ⋊ SO(2)` admits a faithful `4 × 4` upper-block affine matrix representation.

## Main declarations

* `ThurstonGeometry.Sol4Zero.leftMulDiffeomorph` and
  `ThurstonGeometry.Sol4Zero.leftMulIsometry`: left translation as a diffeomorphism and isometry.
* `ThurstonGeometry.Sol4Zero.exists_riemannianIsometry_apply_eq`: transitivity of isometries.
* `ThurstonGeometry.Sol4Zero.stabilizerAction` and
  `ThurstonGeometry.Sol4Zero.stabilizerIsometry`: the `O(2) × ℤˣ` isotropy action at `1`.
* `ThurstonGeometry.Sol4Zero.isometry_eq_leftMul_comp_stabilizer`: unique factorization of every
  Riemannian isometry into an isotropy symmetry followed by a left translation.
* `ThurstonGeometry.Sol4Zero.mfderiv_e4_eq` and `ThurstonGeometry.Sol4Zero.mfderiv_e3_eq_pm`:
  canonical vertical frame rigidity for arbitrary Riemannian isometries.
* `ThurstonGeometry.Sol4Zero.isometryGroupMulEquiv` and
  `ThurstonGeometry.Sol4Zero.isometryGroupEquiv`: group isomorphisms with
  `Sol4Zero ⋊ (O(2) × ℤˣ)`.
* `ThurstonGeometry.Sol4Zero.toMatrixSO2` and `ThurstonGeometry.Sol4Zero.toMatrixSO2Hom`: faithful
  `4 × 4` matrix presentation of `Sol4Zero ⋊ SO(2)`.

## References

* R. P. Filipkiewicz, *Four-dimensional geometries*, Ph.D. thesis, University of Warwick, 1983.
* C. T. C. Wall, *Geometric structures on compact complex analytic surfaces*, Topology 25 (1986),
  no. 2, 119–153.
* M. D'haene, J. Inoguchi, and J. Van der Veken, *Parallel and totally umbilical hypersurfaces of
  the four-dimensional Thurston geometry $\mathrm{Sol}_0^4$*, Math. Nachr. 297 (2024), 4555–4571.
-/

public section

open Bundle Manifold Real Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace ThurstonGeometry.Sol4Zero

local notation "P4" => ℝ × ℝ × ℝ × ℝ
local notation "J4" => 𝓘(ℝ, P4)

/-! ### Left translations and homogeneity -/

private def xL : P4 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

private def yL : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private def zL : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def tL : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def leftMulLinear (g : Sol4Zero) : P4 →L[ℝ] P4 :=
  (exp g.t • xL).prod ((exp g.t • yL).prod ((exp (-2 * g.t) • zL).prod tL))

private theorem leftMul_eq_affine (g : Sol4Zero) :
    (g * ·) = toProd.symm ∘ (fun r : P4 ↦ leftMulLinear g r + toProd g) ∘ toProd := by
  funext p; ext <;> simp [leftMulLinear, xL, yL, zL, tL, add_comm]

private theorem contMDiff_leftMul {n : ℕ∞ω} (g : Sol4Zero) : ContMDiff J4 J4 n (g * ·) := by
  rw [leftMul_eq_affine]; exact ((leftMulLinear g).contDiff.add contDiff_const).contMDiff

private theorem hasMFDerivAt_leftMul (g p : Sol4Zero) :
    HasMFDerivAt J4 J4 (g * ·) p (leftMulLinear g) := by
  rw [leftMul_eq_affine]; exact ((leftMulLinear g).hasFDerivAt.add_const (toProd g)).hasMFDerivAt

private theorem tangentSpaceCastModel_mfderiv_leftMul (g p : Sol4Zero)
    (v : TangentSpace J4 p) :
    tangentSpaceCastModel J4 (g * p) (mfderiv J4 J4 (g * ·) p v) =
      leftMulLinear g (tangentSpaceCastModel J4 p v) :=
  congrArg (fun L ↦ tangentSpaceCastModel J4 (g * p) (L v)) (hasMFDerivAt_leftMul g p).mfderiv

/-- Left multiplication by `g : Sol4Zero` as a smooth diffeomorphism. -/
def leftMulDiffeomorph (g : Sol4Zero) : Sol4Zero ≃ₘ⟮J4, J4⟯ Sol4Zero where
  toFun := (g * ·)
  invFun := (g⁻¹ * ·)
  left_inv := inv_mul_cancel_left g
  right_inv := mul_inv_cancel_left g
  contMDiff_toFun := contMDiff_leftMul g
  contMDiff_invFun := contMDiff_leftMul g⁻¹

@[simp] theorem leftMulDiffeomorph_apply (g p : Sol4Zero) : leftMulDiffeomorph g p = g * p := (rfl)

@[simp] theorem leftMulDiffeomorph_symm_apply (g p : Sol4Zero) :
    (leftMulDiffeomorph g).symm p = g⁻¹ * p := (rfl)

/-- Left multiplication by `g : Sol4Zero` as a Riemannian isometry of `Sol4Zero`. -/
def leftMulIsometry (g : Sol4Zero) : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero where
  toDiffeomorph := leftMulDiffeomorph g
  inner_mfderiv' p v w := by
    change inner ℝ (mfderiv J4 J4 (g * ·) p v) (mfderiv J4 J4 (g * ·) p w) = inner ℝ v w
    rw [inner_def, inner_def, tangentSpaceCastModel_mfderiv_leftMul,
      tangentSpaceCastModel_mfderiv_leftMul]
    have h₁ : exp (-2 * (g * p).t) * exp g.t * exp g.t = exp (-2 * p.t) := by
      rw [← exp_add, ← exp_add, t_mul]; ring_nf
    have h₂ : exp (4 * (g * p).t) * exp (-2 * g.t) * exp (-2 * g.t) = exp (4 * p.t) := by
      rw [← exp_add, ← exp_add, t_mul]; ring_nf
    simp only [leftMulLinear, xL, yL, zL, tL, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
      Function.comp_apply, smul_eq_mul]
    linear_combination
      (tangentSpaceCastModel J4 p v).1 * (tangentSpaceCastModel J4 p w).1 * h₁ +
      (tangentSpaceCastModel J4 p v).2.1 * (tangentSpaceCastModel J4 p w).2.1 * h₁ +
      (tangentSpaceCastModel J4 p v).2.2.1 * (tangentSpaceCastModel J4 p w).2.2.1 * h₂

@[simp]
theorem leftMulIsometry_apply (g p : Sol4Zero) : leftMulIsometry g p = g * p := (rfl)

@[simp]
theorem leftMulIsometry_one :
    leftMulIsometry 1 = TauCeti.RiemannianIsometry.refl J4 Sol4Zero :=
  TauCeti.RiemannianIsometry.ext fun p ↦ by
    simp only [leftMulIsometry_apply, TauCeti.RiemannianIsometry.refl_apply, one_mul]

theorem leftMulIsometry_mul (g h : Sol4Zero) :
    leftMulIsometry (g * h) = (leftMulIsometry h).trans (leftMulIsometry g) :=
  TauCeti.RiemannianIsometry.ext fun p ↦ by
    simp only [leftMulIsometry_apply, TauCeti.RiemannianIsometry.trans_apply, mul_assoc]

/-- Distinct elements of `Sol4Zero` act by distinct left-translation isometries. -/
theorem leftMulIsometry_injective : Function.Injective leftMulIsometry := fun g h hgh ↦ by
  simpa using DFunLike.congr_fun hgh 1

/-- Left multiplication as a group homomorphism into the Riemannian isometry group of `Sol4Zero`. -/
def leftMulHom : Sol4Zero →* TauCeti.Isom J4 Sol4Zero where
  toFun := leftMulIsometry
  map_one' := leftMulIsometry_one
  map_mul' g h := by
    rw [TauCeti.RiemannianIsometry.mul_def]
    exact leftMulIsometry_mul g h

@[simp]
theorem leftMulHom_apply (g : Sol4Zero) : leftMulHom g = leftMulIsometry g := (rfl)

private theorem e1_eq (p : Sol4Zero) : e1 p = constantField (exp p.t, 0, 0, 0) p := (rfl)

private theorem e2_eq (p : Sol4Zero) : e2 p = constantField (0, exp p.t, 0, 0) p := (rfl)

private theorem e3_eq (p : Sol4Zero) : e3 p = constantField (0, 0, exp (-2 * p.t), 0) p := (rfl)

private theorem e4_eq (p : Sol4Zero) : e4 p = constantField (0, 0, 0, 1) p := (rfl)

/-- Left translation pushes `e₁(p)` forward to `e₁(g * p)`. -/
@[simp]
theorem mfderiv_leftMulIsometry_e1 (g p : Sol4Zero) :
    mfderiv J4 J4 (leftMulIsometry g) p (e1 p) = e1 (g * p) := by
  apply (tangentSpaceCastModel J4 (g * p)).injective
  change tangentSpaceCastModel J4 (g * p) (mfderiv J4 J4 (g * ·) p (e1 p)) = _
  rw [tangentSpaceCastModel_mfderiv_leftMul, e1_eq, e1_eq]
  ext <;> simp [leftMulLinear, xL, yL, zL, tL, ← exp_add]

/-- Left translation pushes `e₂(p)` forward to `e₂(g * p)`. -/
@[simp]
theorem mfderiv_leftMulIsometry_e2 (g p : Sol4Zero) :
    mfderiv J4 J4 (leftMulIsometry g) p (e2 p) = e2 (g * p) := by
  apply (tangentSpaceCastModel J4 (g * p)).injective
  change tangentSpaceCastModel J4 (g * p) (mfderiv J4 J4 (g * ·) p (e2 p)) = _
  rw [tangentSpaceCastModel_mfderiv_leftMul, e2_eq, e2_eq]
  ext <;> simp [leftMulLinear, xL, yL, zL, tL, ← exp_add]

/-- Left translation pushes `e₃(p)` forward to `e₃(g * p)`. -/
@[simp]
theorem mfderiv_leftMulIsometry_e3 (g p : Sol4Zero) :
    mfderiv J4 J4 (leftMulIsometry g) p (e3 p) = e3 (g * p) := by
  apply (tangentSpaceCastModel J4 (g * p)).injective
  change tangentSpaceCastModel J4 (g * p) (mfderiv J4 J4 (g * ·) p (e3 p)) = _
  rw [tangentSpaceCastModel_mfderiv_leftMul, e3_eq, e3_eq]
  ext <;> simp [leftMulLinear, xL, yL, zL, tL, ← exp_add, mul_add]

/-- Left translation pushes `e₄(p)` forward to `e₄(g * p)`. -/
theorem mfderiv_leftMulIsometry_e4 (g p : Sol4Zero) :
    mfderiv J4 J4 (leftMulIsometry g) p (e4 p) = e4 (g * p) := by
  apply (tangentSpaceCastModel J4 (g * p)).injective
  change tangentSpaceCastModel J4 (g * p) (mfderiv J4 J4 (g * ·) p (e4 p)) = _
  rw [tangentSpaceCastModel_mfderiv_leftMul, e4_eq, e4_eq]
  ext <;> simp [leftMulLinear, xL, yL, zL, tL]

/-- The Riemannian isometry group of `Sol4Zero` acts transitively. -/
theorem exists_riemannianIsometry_apply_eq (p q : Sol4Zero) :
    ∃ Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero, Φ p = q :=
  ⟨leftMulIsometry (q * p⁻¹), inv_mul_cancel_right q p⟩

instance isPretransitive_isom : MulAction.IsPretransitive (TauCeti.Isom J4 Sol4Zero) Sol4Zero :=
  ⟨fun p q ↦ exists_riemannianIsometry_apply_eq p q⟩

/-! ### Point-stabilizer symmetries `O(2) × ℤˣ` at the identity -/

/-- The linear action of `(R, σ) ∈ O(2) × ℤˣ` on `Sol4Zero`, rotating or reflecting the
`(x, y)`-plane by `R` and scaling `z` by `σ = ±1`. -/
@[expose] def stabilizerAction (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) (p : Sol4Zero) :
    Sol4Zero :=
  mk (R.1 0 0 * p.x + R.1 0 1 * p.y) (R.1 1 0 * p.x + R.1 1 1 * p.y) ((σ : ℝ) * p.z) p.t

@[simp] theorem x_stabilizerAction (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) (p : Sol4Zero) :
    (stabilizerAction R σ p).x = R.1 0 0 * p.x + R.1 0 1 * p.y := (rfl)

@[simp] theorem y_stabilizerAction (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) (p : Sol4Zero) :
    (stabilizerAction R σ p).y = R.1 1 0 * p.x + R.1 1 1 * p.y := (rfl)

@[simp] theorem z_stabilizerAction (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) (p : Sol4Zero) :
    (stabilizerAction R σ p).z = (σ : ℝ) * p.z := (rfl)

@[simp] theorem t_stabilizerAction (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) (p : Sol4Zero) :
    (stabilizerAction R σ p).t = p.t := (rfl)

@[simp] theorem stabilizerAction_one (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) :
    stabilizerAction R σ 1 = 1 := by ext <;> simp

@[simp] theorem stabilizerAction_one_one (p : Sol4Zero) : stabilizerAction 1 1 p = p := by
  ext <;> simp

/-- Every `(R, σ) ∈ O(2) × ℤˣ` acts as a group automorphism of `Sol4Zero`. -/
theorem stabilizerAction_mul (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) (p q : Sol4Zero) :
    stabilizerAction R σ (p * q) = stabilizerAction R σ p * stabilizerAction R σ q := by
  ext <;> simp <;> ring

/-- Composition of stabilizer actions corresponds to multiplication in `O(2) × ℤˣ`. -/
theorem stabilizerAction_comp (R₁ R₂ : Matrix.orthogonalGroup (Fin 2) ℝ) (σ₁ σ₂ : ℤˣ)
    (p : Sol4Zero) :
    stabilizerAction (R₁ * R₂) (σ₁ * σ₂) p = stabilizerAction R₁ σ₁ (stabilizerAction R₂ σ₂ p) := by
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Distinct pairs `(R, σ) ∈ O(2) × ℤˣ` induce distinct maps on `Sol4Zero`. -/
theorem stabilizerAction_injective :
    Function.Injective (fun k : Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ ↦
      stabilizerAction k.1 k.2) := by
  rintro ⟨R₁, σ₁⟩ ⟨R₂, σ₂⟩ h
  have hx := congrFun h (mk 1 0 0 0)
  have hy := congrFun h (mk 0 1 0 0)
  have hz := congrFun h (mk 0 0 1 0)
  have hR : R₁ = R₂ := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
    · simpa using congrArg x hx
    · simpa using congrArg x hy
    · simpa using congrArg y hx
    · simpa using congrArg y hy
  have hσ : σ₁ = σ₂ := by
    have hz' : (σ₁ : ℝ) = (σ₂ : ℝ) := by simpa using congrArg z hz
    exact Units.ext (Int.cast_injective hz')
  exact Prod.ext hR hσ

/-- The homomorphism `O(2) × ℤˣ →* MulAut Sol4Zero` realizing the point-stabilizer by group
automorphisms of `Sol4Zero`. -/
def stabilizerMulAut : (Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ) →* MulAut Sol4Zero where
  toFun k :=
    { toFun := stabilizerAction k.1 k.2
      invFun := stabilizerAction k.1⁻¹ k.2⁻¹
      left_inv p := by
        rw [← stabilizerAction_comp, inv_mul_cancel, inv_mul_cancel, stabilizerAction_one_one]
      right_inv p := by
        rw [← stabilizerAction_comp, mul_inv_cancel, mul_inv_cancel, stabilizerAction_one_one]
      map_mul' := stabilizerAction_mul k.1 k.2 }
  map_one' := MulEquiv.ext stabilizerAction_one_one
  map_mul' _ _ := MulEquiv.ext (stabilizerAction_comp _ _ _ _)

@[simp] theorem stabilizerMulAut_apply (k : Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ) (p : Sol4Zero) :
    stabilizerMulAut k p = stabilizerAction k.1 k.2 p := (rfl)

theorem stabilizerMulAut_injective : Function.Injective stabilizerMulAut := fun _ _ h ↦
  stabilizerAction_injective (funext fun p ↦ DFunLike.congr_fun h p)

private def stabilizerLinear (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) : P4 →L[ℝ] P4 :=
  (R.1 0 0 • xL + R.1 0 1 • yL).prod
    ((R.1 1 0 • xL + R.1 1 1 • yL).prod (((σ : ℝ) • zL).prod tL))

private theorem stabilizerAction_eq_linear (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) :
    stabilizerAction R σ = toProd.symm ∘ stabilizerLinear R σ ∘ toProd := by
  funext p; ext <;> simp [stabilizerLinear, xL, yL, zL, tL]

private theorem contMDiff_stabilizerAction {n : ℕ∞ω} (R : Matrix.orthogonalGroup (Fin 2) ℝ)
    (σ : ℤˣ) : ContMDiff J4 J4 n (stabilizerAction R σ) := by
  rw [stabilizerAction_eq_linear]; exact (stabilizerLinear R σ).contDiff.contMDiff

private theorem hasMFDerivAt_stabilizerAction (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ)
    (p : Sol4Zero) : HasMFDerivAt J4 J4 (stabilizerAction R σ) p (stabilizerLinear R σ) := by
  rw [stabilizerAction_eq_linear]; exact (stabilizerLinear R σ).hasFDerivAt.hasMFDerivAt

private theorem tangentSpaceCastModel_mfderiv_stabilizerAction
    (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) (p : Sol4Zero) (v : TangentSpace J4 p) :
    tangentSpaceCastModel J4 (stabilizerAction R σ p)
        (mfderiv J4 J4 (stabilizerAction R σ) p v) =
      stabilizerLinear R σ (tangentSpaceCastModel J4 p v) :=
  congrArg (fun L ↦ tangentSpaceCastModel J4 (stabilizerAction R σ p) (L v))
    (hasMFDerivAt_stabilizerAction R σ p).mfderiv

private theorem orthogonal_col_norms (R : Matrix.orthogonalGroup (Fin 2) ℝ) :
    (R.1 0 0 ^ 2 + R.1 1 0 ^ 2 = 1) ∧ (R.1 0 1 ^ 2 + R.1 1 1 ^ 2 = 1) ∧
      (R.1 0 0 * R.1 0 1 + R.1 1 0 * R.1 1 1 = 0) := by
  have h : R.1ᵀ * R.1 = 1 := Unitary.coe_star_mul_self R
  have h00 : (R.1ᵀ * R.1) 0 0 = 1 := by rw [h]; rfl
  have h11 : (R.1ᵀ * R.1) 1 1 = 1 := by rw [h]; rfl
  have h01 : (R.1ᵀ * R.1) 0 1 = 0 := by rw [h]; rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h00 h11 h01
  exact ⟨by linear_combination h00, by linear_combination h11, h01⟩

private theorem int_units_sq (σ : ℤˣ) : (σ : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num

/-- Each `(R, σ) ∈ O(2) × ℤˣ` acts on `Sol4Zero` as a Riemannian isometry fixing `1`. -/
def stabilizerIsometry (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) :
    TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero where
  toFun := stabilizerAction R σ
  invFun := stabilizerAction R⁻¹ σ⁻¹
  left_inv p := by
    rw [← stabilizerAction_comp, inv_mul_cancel, inv_mul_cancel, stabilizerAction_one_one]
  right_inv p := by
    rw [← stabilizerAction_comp, mul_inv_cancel, mul_inv_cancel, stabilizerAction_one_one]
  contMDiff_toFun := contMDiff_stabilizerAction R σ
  contMDiff_invFun := contMDiff_stabilizerAction R⁻¹ σ⁻¹
  inner_mfderiv' p v w := by
    change inner ℝ (mfderiv J4 J4 (stabilizerAction R σ) p v)
      (mfderiv J4 J4 (stabilizerAction R σ) p w) = inner ℝ v w
    rw [inner_def, inner_def, tangentSpaceCastModel_mfderiv_stabilizerAction,
      tangentSpaceCastModel_mfderiv_stabilizerAction, t_stabilizerAction]
    obtain ⟨hc0, hc1, hc01⟩ := orthogonal_col_norms R
    have hσ := int_units_sq σ
    set u := tangentSpaceCastModel J4 p v
    set z := tangentSpaceCastModel J4 p w
    simp only [stabilizerLinear, xL, yL, zL, tL, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul]
    linear_combination
      exp (-2 * p.t) * u.1 * z.1 * hc0 +
      exp (-2 * p.t) * u.2.1 * z.2.1 * hc1 +
      exp (-2 * p.t) * (u.1 * z.2.1 + u.2.1 * z.1) * hc01 +
      exp (4 * p.t) * u.2.2.1 * z.2.2.1 * hσ

@[simp]
theorem stabilizerIsometry_apply (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) (p : Sol4Zero) :
    stabilizerIsometry R σ p = stabilizerAction R σ p := (rfl)

@[simp]
theorem stabilizerIsometry_one :
    stabilizerIsometry 1 1 = TauCeti.RiemannianIsometry.refl J4 Sol4Zero :=
  TauCeti.RiemannianIsometry.ext fun p ↦ by
    simp only [stabilizerIsometry_apply, TauCeti.RiemannianIsometry.refl_apply,
      stabilizerAction_one_one]

theorem stabilizerIsometry_mul (R₁ R₂ : Matrix.orthogonalGroup (Fin 2) ℝ) (σ₁ σ₂ : ℤˣ) :
    stabilizerIsometry (R₁ * R₂) (σ₁ * σ₂) =
      (stabilizerIsometry R₂ σ₂).trans (stabilizerIsometry R₁ σ₁) :=
  TauCeti.RiemannianIsometry.ext fun p ↦ by
    simp only [stabilizerIsometry_apply, TauCeti.RiemannianIsometry.trans_apply,
      stabilizerAction_comp]

theorem stabilizerIsometry_apply_one (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ) :
    stabilizerIsometry R σ 1 = 1 :=
  stabilizerAction_one R σ

theorem stabilizerIsometry_injective :
    Function.Injective (fun k : Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ ↦
      stabilizerIsometry k.1 k.2) := fun _ _ h ↦
  stabilizerAction_injective (funext fun p ↦ DFunLike.congr_fun h p)

/-- The injective group homomorphism `O(2) × ℤˣ →* Isom(Sol4Zero)` realizing the isotropy group
at the identity. -/
def stabilizerHom : (Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ) →* TauCeti.Isom J4 Sol4Zero where
  toFun k := stabilizerIsometry k.1 k.2
  map_one' := stabilizerIsometry_one
  map_mul' _ _ := by
    rw [TauCeti.RiemannianIsometry.mul_def]
    exact stabilizerIsometry_mul _ _ _ _

@[simp]
theorem stabilizerHom_apply (k : Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ) :
    stabilizerHom k = stabilizerIsometry k.1 k.2 := (rfl)

/-- Action of a stabilizer symmetry on the frame vector `e₁(p)`. -/
@[simp]
theorem mfderiv_stabilizerIsometry_e1 (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ)
    (p : Sol4Zero) :
    mfderiv J4 J4 (stabilizerIsometry R σ) p (e1 p) =
      R.1 0 0 • e1 (stabilizerIsometry R σ p) + R.1 1 0 • e2 (stabilizerIsometry R σ p) := by
  apply (tangentSpaceCastModel J4 (stabilizerIsometry R σ p)).injective
  change tangentSpaceCastModel J4 (stabilizerAction R σ p)
      (mfderiv J4 J4 (stabilizerAction R σ) p (e1 p)) = _
  rw [tangentSpaceCastModel_mfderiv_stabilizerAction, e1_eq, e1_eq, e2_eq]
  ext <;> simp [stabilizerLinear, xL, yL, zL, tL, mul_comm]

/-- Action of a stabilizer symmetry on the frame vector `e₂(p)`. -/
@[simp]
theorem mfderiv_stabilizerIsometry_e2 (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ)
    (p : Sol4Zero) :
    mfderiv J4 J4 (stabilizerIsometry R σ) p (e2 p) =
      R.1 0 1 • e1 (stabilizerIsometry R σ p) + R.1 1 1 • e2 (stabilizerIsometry R σ p) := by
  apply (tangentSpaceCastModel J4 (stabilizerIsometry R σ p)).injective
  change tangentSpaceCastModel J4 (stabilizerAction R σ p)
      (mfderiv J4 J4 (stabilizerAction R σ) p (e2 p)) = _
  rw [tangentSpaceCastModel_mfderiv_stabilizerAction, e2_eq, e1_eq, e2_eq]
  ext <;> simp [stabilizerLinear, xL, yL, zL, tL, mul_comm]

/-- Action of a stabilizer symmetry on the frame vector `e₃(p)`. -/
@[simp]
theorem mfderiv_stabilizerIsometry_e3 (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ)
    (p : Sol4Zero) :
    mfderiv J4 J4 (stabilizerIsometry R σ) p (e3 p) =
      (σ : ℝ) • e3 (stabilizerIsometry R σ p) := by
  apply (tangentSpaceCastModel J4 (stabilizerIsometry R σ p)).injective
  change tangentSpaceCastModel J4 (stabilizerAction R σ p)
      (mfderiv J4 J4 (stabilizerAction R σ) p (e3 p)) = _
  rw [tangentSpaceCastModel_mfderiv_stabilizerAction, e3_eq, e3_eq]
  ext <;> simp [stabilizerLinear, xL, yL, zL, tL]

/-- Every stabilizer symmetry preserves the distinguished vertical frame vector `e₄(p)`. -/
theorem mfderiv_stabilizerIsometry_e4 (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ)
    (p : Sol4Zero) :
    mfderiv J4 J4 (stabilizerIsometry R σ) p (e4 p) = e4 (stabilizerIsometry R σ p) := by
  apply (tangentSpaceCastModel J4 (stabilizerIsometry R σ p)).injective
  change tangentSpaceCastModel J4 (stabilizerAction R σ p)
      (mfderiv J4 J4 (stabilizerAction R σ) p (e4 p)) = _
  rw [tangentSpaceCastModel_mfderiv_stabilizerAction, e4_eq, e4_eq]
  ext <;> simp [stabilizerLinear, xL, yL, zL, tL]

/-! ### Classification of Riemannian isometries and frame rigidity -/

private def coordinateMap (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) : P4 → P4 :=
  (toProd ∘ Φ) ∘ toProd.symm

private theorem contDiff_coordinateMap
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) :
    ContDiff ℝ ∞ (coordinateMap Φ) := by
  dsimp only [coordinateMap]
  simpa only [Diffeomorph.coe_trans, coe_toProdDiffeomorph, coe_toProdDiffeomorph_symm,
    TauCeti.RiemannianIsometry.coe_toDiffeomorph] using
    (toProdDiffeomorph.symm.trans (Φ.toDiffeomorph.trans toProdDiffeomorph)).contMDiff.contDiff

private theorem fderiv_coordinateMap_apply
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (p : Sol4Zero)
    (u : TangentSpace J4 p) :
    fderiv ℝ (coordinateMap Φ) (toProd p) (tangentSpaceCastModel J4 p u) =
      tangentSpaceCastModel J4 (Φ p) (mfderiv J4 J4 Φ p u) := by
  have hm := ((contDiff_coordinateMap Φ).differentiable (by simp)
    (toProd p)).hasFDerivAt.hasMFDerivAt.mfderiv
  exact (congrArg (fun L ↦ L (tangentSpaceCastModel J4 p u)) hm).symm

private theorem fderiv_x_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → P4} {a : E} (hg : DifferentiableAt ℝ g a) (v : E) :
    fderiv ℝ (fun y ↦ (g y).1) a v = (fderiv ℝ g a v).1 :=
  congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (xL.hasFDerivAt.comp a hg.hasFDerivAt).fderiv

private theorem fderiv_y_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → P4} {a : E} (hg : DifferentiableAt ℝ g a) (v : E) :
    fderiv ℝ (fun y ↦ (g y).2.1) a v = (fderiv ℝ g a v).2.1 :=
  congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (yL.hasFDerivAt.comp a hg.hasFDerivAt).fderiv

private theorem fderiv_z_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → P4} {a : E} (hg : DifferentiableAt ℝ g a) (v : E) :
    fderiv ℝ (fun y ↦ (g y).2.2.1) a v = (fderiv ℝ g a v).2.2.1 :=
  congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (zL.hasFDerivAt.comp a hg.hasFDerivAt).fderiv

private theorem fderiv_t_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → P4} {a : E} (hg : DifferentiableAt ℝ g a) (v : E) :
    fderiv ℝ (fun y ↦ (g y).2.2.2) a v = (fderiv ℝ g a v).2.2.2 :=
  congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (tL.hasFDerivAt.comp a hg.hasFDerivAt).fderiv

private theorem t_derivative_mul
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (p : P4) (u v : P4) :
    (fderiv ℝ (coordinateMap Φ) p u).2.2.2 * (fderiv ℝ (coordinateMap Φ) p v).2.2.2 =
      u.2.2.2 * v.2.2.2 := by
  have h := Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv (toProd.symm p)
    ((tangentSpaceCastModel J4 (toProd.symm p)).symm u)
    ((tangentSpaceCastModel J4 (toProd.symm p)).symm v)
  rw [ricciTensor_eq, ricciTensor_eq, ← fderiv_coordinateMap_apply,
    ← fderiv_coordinateMap_apply] at h
  simp only [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  linarith

private theorem t_derivative_sign
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (p : P4) :
    (fderiv ℝ (coordinateMap Φ) p (0, 0, 0, 1)).2.2.2 = 1 ∨
      (fderiv ℝ (coordinateMap Φ) p (0, 0, 0, 1)).2.2.2 = -1 := by
  have h := t_derivative_mul Φ p (0, 0, 0, 1) (0, 0, 0, 1)
  dsimp only at h
  exact sq_eq_one_iff.mp (by nlinarith)

private theorem t_derivative_sign_constant
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (p : P4) :
    (fderiv ℝ (coordinateMap Φ) p (0, 0, 0, 1)).2.2.2 =
      (fderiv ℝ (coordinateMap Φ) 0 (0, 0, 0, 1)).2.2.2 := by
  let a : P4 → ℝ := fun q ↦ (fderiv ℝ (coordinateMap Φ) q (0, 0, 0, 1)).2.2.2
  have ha : Continuous a :=
    (((contDiff_coordinateMap Φ).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)).snd.snd.snd
  have hz : ∀ q, a q ≠ 0 := fun q ↦ by
    rcases t_derivative_sign Φ q with h | h <;> simp [a, h]
  rcases t_derivative_sign Φ p with hp | hp <;>
    rcases t_derivative_sign Φ 0 with h0 | h0
  · exact hp.trans h0.symm
  · obtain ⟨q, hq⟩ := intermediate_value_univ 0 p ha
      (by simp [a, hp, h0] : (0 : ℝ) ∈ Icc (a 0) (a p))
    exact (hz q hq).elim
  · obtain ⟨q, hq⟩ := intermediate_value_univ p 0 ha
      (by simp [a, hp, h0] : (0 : ℝ) ∈ Icc (a p) (a 0))
    exact (hz q hq).elim
  · exact hp.trans h0.symm

private theorem exists_fderiv_t_eq
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ (p : P4) (u : P4),
      (fderiv ℝ (coordinateMap Φ) p u).2.2.2 = ε * u.2.2.2 := by
  refine ⟨(fderiv ℝ (coordinateMap Φ) 0 (0, 0, 0, 1)).2.2.2, t_derivative_sign Φ 0, ?_⟩
  intro p u
  have h := t_derivative_mul Φ p u (0, 0, 0, 1)
  rw [t_derivative_sign_constant Φ p] at h
  rcases t_derivative_sign Φ 0 with hs | hs <;> rw [hs] at h ⊢ <;> linarith

private theorem exists_t_eq_of_fixes_one
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (hfix : Φ 1 = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ p : Sol4Zero, (Φ p).t = ε * p.t := by
  obtain ⟨ε, hε, hd⟩ := exists_fderiv_t_eq Φ
  have hfc := (contDiff_coordinateMap Φ).differentiable (by simp)
  have hf : Differentiable ℝ (fun q : P4 ↦ (coordinateMap Φ q).2.2.2) :=
    fun q ↦ (tL.differentiable.comp hfc) q
  have hg : Differentiable ℝ (fun q : P4 ↦ ε * q.2.2.2) := by fun_prop
  have heq := eq_of_fderiv_eq hf hg (fun q ↦ by
    apply ContinuousLinearMap.ext; intro u
    rw [fderiv_t_apply (hfc q), hd q u]
    change ε * u.2.2.2 = fderiv ℝ (ε • tL) q u
    rw [(ε • tL).hasFDerivAt.fderiv]; simp [tL]) (toProd 1) (by
      change (toProd (Φ 1)).2.2.2 = ε * (toProd 1).2.2.2
      rw [hfix]; change (0 : ℝ) = ε * 0; ring)
  refine ⟨ε, hε, fun p ↦ ?_⟩
  simpa [coordinateMap] using congrFun heq (toProd p)

private theorem spatial_independent_of_t
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) {ε : ℝ}
    (hd : ∀ (p : P4) (u : P4), (fderiv ℝ (coordinateMap Φ) p u).2.2.2 = ε * u.2.2.2)
    (x y z t : ℝ) :
    (coordinateMap Φ (x, y, z, t)).1 = (coordinateMap Φ (x, y, z, 0)).1 ∧
      (coordinateMap Φ (x, y, z, t)).2.1 = (coordinateMap Φ (x, y, z, 0)).2.1 ∧
      (coordinateMap Φ (x, y, z, t)).2.2.1 = (coordinateMap Φ (x, y, z, 0)).2.2.1 := by
  have hfc := (contDiff_coordinateMap Φ).differentiable (by simp)
  have hvert (q : P4) : fderiv ℝ (coordinateMap Φ) q (0, 0, 0, 1) = (0, 0, 0, ε) := by
    have ht : (fderiv ℝ (coordinateMap Φ) q (0, 0, 0, 1)).2.2.2 = ε := by
      simpa using hd q (0, 0, 0, 1)
    have hn := Φ.inner_mfderiv (toProd.symm q)
      ((tangentSpaceCastModel J4 (toProd.symm q)).symm (0, 0, 0, 1))
      ((tangentSpaceCastModel J4 (toProd.symm q)).symm (0, 0, 0, 1))
    rw [inner_def, inner_def, ← fderiv_coordinateMap_apply] at hn
    simp only [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_zero, zero_add, mul_one] at hn
    set w := fderiv ℝ (coordinateMap Φ) q (0, 0, 0, 1)
    have hε2 : ε * ε = 1 := by
      have hsq := t_derivative_mul Φ q (0, 0, 0, 1) (0, 0, 0, 1)
      dsimp only at hsq
      rw [ht] at hsq
      nlinarith
    rw [ht, hε2] at hn
    have hnn1 : 0 ≤ exp (-2 * (Φ (toProd.symm q)).t) * w.1 ^ 2 :=
      mul_nonneg (exp_pos _).le (sq_nonneg _)
    have hnn2 : 0 ≤ exp (-2 * (Φ (toProd.symm q)).t) * w.2.1 ^ 2 :=
      mul_nonneg (exp_pos _).le (sq_nonneg _)
    have hnn3 : 0 ≤ exp (4 * (Φ (toProd.symm q)).t) * w.2.2.1 ^ 2 :=
      mul_nonneg (exp_pos _).le (sq_nonneg _)
    have hw1 : w.1 = 0 := by
      have : exp (-2 * (Φ (toProd.symm q)).t) * w.1 ^ 2 = 0 := by linarith
      simpa [exp_ne_zero] using this
    have hw2 : w.2.1 = 0 := by
      have : exp (-2 * (Φ (toProd.symm q)).t) * w.2.1 ^ 2 = 0 := by linarith
      simpa [exp_ne_zero] using this
    have hw3 : w.2.2.1 = 0 := by
      have : exp (4 * (Φ (toProd.symm q)).t) * w.2.2.1 ^ 2 = 0 := by linarith
      simpa [exp_ne_zero] using this
    exact Prod.ext hw1 (Prod.ext hw2 (Prod.ext hw3 ht))
  have hline (s : ℝ) :
      HasFDerivAt (fun r : ℝ ↦ ((x, y, z, r) : P4))
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))) s :=
    ((hasFDerivAt_const x s).prodMk ((hasFDerivAt_const y s).prodMk
      ((hasFDerivAt_const z s).prodMk (hasFDerivAt_id s))))
  have hcomp : Differentiable ℝ (fun r : ℝ ↦ coordinateMap Φ (x, y, z, r)) :=
    hfc.comp fun s ↦ (hline s).differentiableAt
  have hderiv_r (s : ℝ) :
      fderiv ℝ (fun r : ℝ ↦ coordinateMap Φ (x, y, z, r)) s 1 = (0, 0, 0, ε) := by
    change fderiv ℝ (coordinateMap Φ ∘ fun r : ℝ ↦ ((x, y, z, r) : P4)) s 1 = _
    rw [fderiv_comp s (hfc _) (hline s).differentiableAt, (hline s).fderiv]
    simp [hvert]
  have h1 : (fun r : ℝ ↦ (coordinateMap Φ (x, y, z, r)).1) = fun _ ↦
      (coordinateMap Φ (x, y, z, 0)).1 :=
    eq_of_fderiv_eq (xL.differentiable.comp hcomp) (differentiable_const _) (fun s ↦ by
      apply ContinuousLinearMap.ext; intro v
      rw [fderiv_x_apply (hcomp s), show v = v • (1 : ℝ) by simp, map_smul, hderiv_r s]
      simp) 0 rfl
  have h2 : (fun r : ℝ ↦ (coordinateMap Φ (x, y, z, r)).2.1) = fun _ ↦
      (coordinateMap Φ (x, y, z, 0)).2.1 :=
    eq_of_fderiv_eq (yL.differentiable.comp hcomp) (differentiable_const _) (fun s ↦ by
      apply ContinuousLinearMap.ext; intro v
      rw [fderiv_y_apply (hcomp s), show v = v • (1 : ℝ) by simp, map_smul, hderiv_r s]
      simp) 0 rfl
  have h3 : (fun r : ℝ ↦ (coordinateMap Φ (x, y, z, r)).2.2.1) = fun _ ↦
      (coordinateMap Φ (x, y, z, 0)).2.2.1 :=
    eq_of_fderiv_eq (zL.differentiable.comp hcomp) (differentiable_const _) (fun s ↦ by
      apply ContinuousLinearMap.ext; intro v
      rw [fderiv_z_apply (hcomp s), show v = v • (1 : ℝ) by simp, map_smul, hderiv_r s]
      simp) 0 rfl
  exact ⟨congrFun h1 t, congrFun h2 t, congrFun h3 t⟩

private theorem t_sign_eq_one_of_fixes_one
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (hfix : Φ 1 = 1) :
    ∀ p : Sol4Zero, (Φ p).t = p.t := by
  obtain ⟨ε, hε, hd⟩ := exists_fderiv_t_eq Φ
  obtain ⟨ε', hε', ht⟩ := exists_t_eq_of_fixes_one Φ hfix
  have hεeq : ε' = ε := by
    have h0 := hd (0, 0, 0, 0) (0, 0, 0, 1)
    simp only [mul_one] at h0
    have hline :
        HasFDerivAt (fun r : ℝ ↦ ((0, 0, 0, r) : P4))
          ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod
            ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))) 0 :=
      ((hasFDerivAt_const (0 : ℝ) 0).prodMk ((hasFDerivAt_const (0 : ℝ) 0).prodMk
        ((hasFDerivAt_const (0 : ℝ) 0).prodMk (hasFDerivAt_id 0))))
    have hcomp : Differentiable ℝ (fun r : ℝ ↦ coordinateMap Φ (0, 0, 0, r)) :=
      ((contDiff_coordinateMap Φ).differentiable (by simp)).comp (by fun_prop)
    have heq : (fun r : ℝ ↦ (coordinateMap Φ (0, 0, 0, r)).2.2.2) = fun r : ℝ ↦ ε' * r := by
      funext r
      change (Φ (mk 0 0 0 r)).t = ε' * r
      simpa using ht (mk 0 0 0 r)
    have hd1 : fderiv ℝ (fun r : ℝ ↦ (coordinateMap Φ (0, 0, 0, r)).2.2.2) 0 1 = ε' := by
      rw [heq]; simp
    rw [fderiv_t_apply (hcomp 0)] at hd1
    change (fderiv ℝ (coordinateMap Φ ∘ fun r : ℝ ↦ ((0, 0, 0, r) : P4)) 0 1).2.2.2 = ε' at hd1
    rw [fderiv_comp 0 ((contDiff_coordinateMap Φ).differentiable (by simp) _)
      hline.differentiableAt, hline.fderiv] at hd1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_id', id_eq] at hd1
    linarith
  subst hεeq
  rcases hε with rfl | rfl
  · simpa using ht
  · exfalso
    have hfc := (contDiff_coordinateMap Φ).differentiable (by simp)
    have hconst : ∀ s : ℝ,
        (fderiv ℝ (coordinateMap Φ) (0, 0, 0, s) (0, 0, 1, 0)).1 =
          (fderiv ℝ (coordinateMap Φ) 0 (0, 0, 1, 0)).1 ∧
        (fderiv ℝ (coordinateMap Φ) (0, 0, 0, s) (0, 0, 1, 0)).2.1 =
          (fderiv ℝ (coordinateMap Φ) 0 (0, 0, 1, 0)).2.1 ∧
        (fderiv ℝ (coordinateMap Φ) (0, 0, 0, s) (0, 0, 1, 0)).2.2.1 =
          (fderiv ℝ (coordinateMap Φ) 0 (0, 0, 1, 0)).2.2.1 := by
      intro s
      have hline (r : ℝ) :
          HasFDerivAt (fun z : ℝ ↦ ((0, 0, z, r) : P4))
            ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)))) 0 :=
        ((hasFDerivAt_const (0 : ℝ) 0).prodMk ((hasFDerivAt_const (0 : ℝ) 0).prodMk
          ((hasFDerivAt_id 0).prodMk (hasFDerivAt_const r 0))))
      have hcomp (r : ℝ) : Differentiable ℝ (fun z : ℝ ↦ coordinateMap Φ (0, 0, z, r)) :=
        hfc.comp (by fun_prop)
      have h1_eq : (fun z : ℝ ↦ (coordinateMap Φ (0, 0, z, s)).1) =
          fun z : ℝ ↦ (coordinateMap Φ (0, 0, z, 0)).1 :=
        funext fun z ↦ (spatial_independent_of_t Φ hd 0 0 z s).1
      have h2_eq : (fun z : ℝ ↦ (coordinateMap Φ (0, 0, z, s)).2.1) =
          fun z : ℝ ↦ (coordinateMap Φ (0, 0, z, 0)).2.1 :=
        funext fun z ↦ (spatial_independent_of_t Φ hd 0 0 z s).2.1
      have h3_eq : (fun z : ℝ ↦ (coordinateMap Φ (0, 0, z, s)).2.2.1) =
          fun z : ℝ ↦ (coordinateMap Φ (0, 0, z, 0)).2.2.1 :=
        funext fun z ↦ (spatial_independent_of_t Φ hd 0 0 z s).2.2
      have d1 := congrArg (fun f : ℝ → ℝ ↦ fderiv ℝ f 0 1) h1_eq
      have d2 := congrArg (fun f : ℝ → ℝ ↦ fderiv ℝ f 0 1) h2_eq
      have d3 := congrArg (fun f : ℝ → ℝ ↦ fderiv ℝ f 0 1) h3_eq
      rw [fderiv_x_apply (hcomp s 0), fderiv_x_apply (hcomp 0 0)] at d1
      rw [fderiv_y_apply (hcomp s 0), fderiv_y_apply (hcomp 0 0)] at d2
      rw [fderiv_z_apply (hcomp s 0), fderiv_z_apply (hcomp 0 0)] at d3
      change (fderiv ℝ (coordinateMap Φ ∘ fun z ↦ ((0, 0, z, s) : P4)) 0 1).1 =
        (fderiv ℝ (coordinateMap Φ ∘ fun z ↦ ((0, 0, z, 0) : P4)) 0 1).1 at d1
      change (fderiv ℝ (coordinateMap Φ ∘ fun z ↦ ((0, 0, z, s) : P4)) 0 1).2.1 =
        (fderiv ℝ (coordinateMap Φ ∘ fun z ↦ ((0, 0, z, 0) : P4)) 0 1).2.1 at d2
      change (fderiv ℝ (coordinateMap Φ ∘ fun z ↦ ((0, 0, z, s) : P4)) 0 1).2.2.1 =
        (fderiv ℝ (coordinateMap Φ ∘ fun z ↦ ((0, 0, z, 0) : P4)) 0 1).2.2.1 at d3
      rw [fderiv_comp 0 (hfc _) (hline s).differentiableAt,
        fderiv_comp 0 (hfc _) (hline 0).differentiableAt, (hline s).fderiv, (hline 0).fderiv]
        at d1 d2 d3
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.coe_id', id_eq] using ⟨d1, d2, d3⟩
    set w := fderiv ℝ (coordinateMap Φ) 0 (0, 0, 1, 0)
    have hnorm (s : ℝ) :
        exp (2 * s) * (w.1 ^ 2 + w.2.1 ^ 2) + exp (-4 * s) * w.2.2.1 ^ 2 = exp (4 * s) := by
      have hn := Φ.inner_mfderiv (mk 0 0 0 s)
        ((tangentSpaceCastModel J4 (mk 0 0 0 s)).symm (0, 0, 1, 0))
        ((tangentSpaceCastModel J4 (mk 0 0 0 s)).symm (0, 0, 1, 0))
      rw [inner_def, inner_def, ← fderiv_coordinateMap_apply] at hn
      simp only [ContinuousLinearEquiv.apply_symm_apply, toProd_mk, t_mk, mul_zero,
        zero_add, mul_one] at hn
      have ht_s : (Φ (mk 0 0 0 s)).t = -s := by simpa using ht (mk 0 0 0 s)
      have hw4 : (fderiv ℝ (coordinateMap Φ) (0, 0, 0, s) (0, 0, 1, 0)).2.2.2 = 0 := by
        simpa using hd (0, 0, 0, s) (0, 0, 1, 0)
      obtain ⟨hc1, hc2, hc3⟩ := hconst s
      rw [ht_s, hc1, hc2, hc3, hw4] at hn
      have he1 : exp (-2 * -s) = exp (2 * s) := by congr 1; ring
      have he2 : exp (4 * -s) = exp (-4 * s) := by congr 1; ring
      rw [he1, he2] at hn
      linear_combination hn
    have h0 := hnorm 0
    have hm1 := hnorm (-1)
    simp only [mul_zero, exp_zero, one_mul, mul_neg, mul_one, neg_neg] at h0 hm1
    set C := w.1 ^ 2 + w.2.1 ^ 2
    set D := w.2.2.1 ^ 2
    have hC0 : 0 ≤ C := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hD0 : 0 ≤ D := sq_nonneg _
    have hexp1 : (2 : ℝ) < exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    have hexp2 : (4 : ℝ) < exp 2 := by
      have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith
    have hexp4 : (16 : ℝ) < exp 4 := by
      have : exp 4 = exp 2 * exp 2 := by rw [← exp_add]; norm_num
      nlinarith
    have hC_bound : C < 1 / 4 := by
      have h1 : exp (-2) * C ≤ exp (-4) := by nlinarith [mul_nonneg (exp_pos 4).le hD0]
      have h2 : C ≤ exp (-2) := by
        calc C = exp 2 * (exp (-2) * C) := by rw [← mul_assoc, ← exp_add]; norm_num
          _ ≤ exp 2 * exp (-4) := mul_le_mul_of_nonneg_left h1 (exp_pos 2).le
          _ = exp (-2) := by rw [← exp_add]; norm_num
      have h3 : exp (-2) < 1 / 4 := by
        rw [exp_neg, inv_lt_comm₀ (exp_pos 2) (by norm_num)]; linarith
      linarith
    have hD_bound : D < 1 / 16 := by
      have h1 : exp 4 * D ≤ exp (-4) := by nlinarith [mul_nonneg (exp_pos (-2)).le hC0]
      have h2 : D ≤ exp (-8) := by
        calc D = exp (-4) * (exp 4 * D) := by rw [← mul_assoc, ← exp_add]; norm_num
          _ ≤ exp (-4) * exp (-4) := mul_le_mul_of_nonneg_left h1 (exp_pos (-4)).le
          _ = exp (-8) := by rw [← exp_add]; norm_num
      have hlt : exp (-8) < exp (-4) := exp_lt_exp.2 (by norm_num)
      have h4 : exp (-4) < 1 / 16 := by
        rw [exp_neg, inv_lt_comm₀ (exp_pos 4) (by norm_num)]; linarith
      linarith
    linarith

private theorem affine_of_isometry_plane
    (h : (ℝ × ℝ) → (ℝ × ℝ)) (hc : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (horth : ∀ x (u : ℝ × ℝ), (fderiv ℝ h x u).1 ^ 2 + (fderiv ℝ h x u).2 ^ 2 = u.1 ^ 2 + u.2 ^ 2) :
    ∃ R : Matrix.orthogonalGroup (Fin 2) ℝ, ∀ x : ℝ × ℝ,
      h x = (R.1 0 0 * x.1 + R.1 0 1 * x.2, R.1 1 0 * x.1 + R.1 1 1 * x.2) := by
  let D : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ h
  have hD_diff : Differentiable ℝ D :=
    (hc.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hinner (x : ℝ × ℝ) (u w : ℝ × ℝ) :
      (D x u).1 * (D x w).1 + (D x u).2 * (D x w).2 = u.1 * w.1 + u.2 * w.2 := by
    have h1 := horth x (u + w)
    have h2 := horth x u
    have h3 := horth x w
    simp only [map_add, Prod.fst_add, Prod.snd_add] at h1
    linarith
  have hderiv_orth (x v u w : ℝ × ℝ) :
      (fderiv ℝ D x v u).1 * (D x w).1 + (fderiv ℝ D x v u).2 * (D x w).2 +
        ((D x u).1 * (fderiv ℝ D x v w).1 + (D x u).2 * (fderiv ℝ D x v w).2) = 0 := by
    have hfun : (fun y : ℝ × ℝ ↦ (D y u).1 * (D y w).1 + (D y u).2 * (D y w).2) =
        fun _ ↦ u.1 * w.1 + u.2 * w.2 := funext fun y ↦ hinner y u w
    have hu_at : HasFDerivAt (fun y ↦ D y u) ((fderiv ℝ D x).flip u) x :=
      ((hD_diff x).hasFDerivAt.clm_apply (hasFDerivAt_const u x)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hw_at : HasFDerivAt (fun y ↦ D y w) ((fderiv ℝ D x).flip w) x :=
      ((hD_diff x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hprod :
        fderiv ℝ (fun y : ℝ × ℝ ↦ (D y u).1 * (D y w).1 + (D y u).2 * (D y w).2) x =
          ((D x u).1 • ContinuousLinearMap.fst ℝ ℝ ℝ ∘SL (fderiv ℝ D x).flip w +
            (D x w).1 • ContinuousLinearMap.fst ℝ ℝ ℝ ∘SL (fderiv ℝ D x).flip u) +
          ((D x u).2 • ContinuousLinearMap.snd ℝ ℝ ℝ ∘SL (fderiv ℝ D x).flip w +
            (D x w).2 • ContinuousLinearMap.snd ℝ ℝ ℝ ∘SL (fderiv ℝ D x).flip u) :=
      ((hu_at.fst.mul hw_at.fst).add (hu_at.snd.mul hw_at.snd)).fderiv
    have h0' :
        fderiv ℝ (fun y : ℝ × ℝ ↦ (D y u).1 * (D y w).1 + (D y u).2 * (D y w).2) x v = 0 := by
      rw [hfun]; simp
    rw [hprod] at h0'
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul] at h0'
    change (D x u).1 * (fderiv ℝ D x v w).1 + (D x w).1 * (fderiv ℝ D x v u).1 +
      ((D x u).2 * (fderiv ℝ D x v w).2 + (D x w).2 * (fderiv ℝ D x v u).2) = 0 at h0'
    linarith
  have hsymm (x u v : ℝ × ℝ) : fderiv ℝ D x u v = fderiv ℝ D x v u :=
    (hc.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have htriple (x u v w : ℝ × ℝ) :
      (fderiv ℝ D x u v).1 * (D x w).1 + (fderiv ℝ D x u v).2 * (D x w).2 = 0 := by
    let T := fun a b c : ℝ × ℝ ↦
      (fderiv ℝ D x a b).1 * (D x c).1 + (fderiv ℝ D x a b).2 * (D x c).2
    have hs1 : ∀ a b c, T a b c = T b a c := fun a b c ↦ by simp [T, hsymm x a b]
    have hs2 : ∀ a b c, T a b c + T a c b = 0 := fun a b c ↦ by
      have h := hderiv_orth x a b c
      dsimp only [T]
      linarith
    have h1 : T u v w + T u w v = 0 := hs2 u v w
    have h2 : T v w u + T v u w = 0 := hs2 v w u
    have h3 : T w u v + T w v u = 0 := hs2 w u v
    rw [hs1 v w u, hs1 v u w] at h2
    rw [hs1 w u v] at h3
    change T u v w = 0
    linarith
  have hD_fderiv_zero (x : ℝ × ℝ) : fderiv ℝ D x = 0 := by
    apply ContinuousLinearMap.ext; intro u
    apply ContinuousLinearMap.ext; intro v
    have h1 := htriple x u v (1, 0)
    have h2 := htriple x u v (0, 1)
    have ho11 := horth x (1, 0)
    have ho22 := horth x (0, 1)
    have ho12 := hinner x (1, 0) (0, 1)
    simp only [mul_one, mul_zero, add_zero] at ho11 ho22 ho12
    set a := fderiv ℝ D x u v
    set d1 := D x (1, 0)
    set d2 := D x (0, 1)
    have hdet : (d1.1 * d2.2 - d1.2 * d2.1) ^ 2 = 1 := by
      nlinarith [sq_nonneg (d1.1 * d2.1 + d1.2 * d2.2)]
    have ha1 : a.1 * (d1.1 * d2.2 - d1.2 * d2.1) = 0 := by
      linear_combination d2.2 * h1 - d1.2 * h2
    have ha2 : a.2 * (d1.1 * d2.2 - d1.2 * d2.1) = 0 := by
      linear_combination -d2.1 * h1 + d1.1 * h2
    have hdet0 : d1.1 * d2.2 - d1.2 * d2.1 ≠ 0 := by
      intro h0'; rw [h0'] at hdet; norm_num at hdet
    ext
    · exact (mul_eq_zero.mp ha1).resolve_right hdet0
    · exact (mul_eq_zero.mp ha2).resolve_right hdet0
  have hD_const : D = fun _ ↦ D 0 :=
    eq_of_fderiv_eq hD_diff (differentiable_const _) (fun x ↦ by simp [hD_fderiv_zero x]) 0 rfl
  have hh_eq : h = fun x : ℝ × ℝ ↦ D 0 x :=
    eq_of_fderiv_eq (hc.differentiable (by simp)) (D 0).differentiable
      (fun x ↦ by
        have hfx : fderiv ℝ h x = D 0 := congrFun hD_const x
        rw [hfx, (D 0).fderiv]) 0 (by simp [h0])
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      match (i : ℕ), (j : ℕ) with
      | 0, 0 => (D 0 (1, 0)).1
      | 0, 1 => (D 0 (0, 1)).1
      | 1, 0 => (D 0 (1, 0)).2
      | 1, 1 => (D 0 (0, 1)).2
      | _, _ => 0
  have hA : A ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Unitary.mem_iff]
    have ho11 := horth 0 (1, 0)
    have ho22 := horth 0 (0, 1)
    have ho12 := hinner 0 (1, 0) (0, 1)
    simp only [mul_one, mul_zero, add_zero] at ho11 ho22 ho12
    norm_num at ho11 ho22
    set a := (D 0 (1, 0)).1; set b := (D 0 (0, 1)).1
    set c := (D 0 (1, 0)).2; set d := (D 0 (0, 1)).2
    have hdet : (a * d - b * c) ^ 2 = 1 := by nlinarith [sq_nonneg (a * b + c * d)]
    have ha_eq : a = d * (a * d - b * c) := by linear_combination -a * ho22 + b * ho12
    have hb_eq : b = -c * (a * d - b * c) := by linear_combination -b * ho11 + a * ho12
    have hc_eq : c = -b * (a * d - b * c) := by linear_combination -c * ho22 + d * ho12
    have hd_eq : d = a * (a * d - b * c) := by linear_combination -d * ho11 + c * ho12
    have hr1 : a ^ 2 + b ^ 2 = 1 := by
      have h1 : a ^ 2 + b ^ 2 = (c ^ 2 + d ^ 2) * (a * d - b * c) ^ 2 := by
        linear_combination (a + d * (a * d - b * c)) * ha_eq +
          (b - c * (a * d - b * c)) * hb_eq
      rw [hdet, mul_one] at h1; linarith
    have hr2 : c ^ 2 + d ^ 2 = 1 := by
      have h2 : c ^ 2 + d ^ 2 = (a ^ 2 + b ^ 2) * (a * d - b * c) ^ 2 := by
        linear_combination (c - b * (a * d - b * c)) * hc_eq +
          (d + a * (a * d - b * c)) * hd_eq
      rw [hdet, mul_one] at h2; linarith
    have hr12 : a * c + b * d = 0 := by linear_combination c * ha_eq + d * hb_eq
    dsimp only [a, b, c, d] at ho11 ho22 ho12 hr1 hr2 hr12
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  refine ⟨⟨A, hA⟩, fun x ↦ ?_⟩
  have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
  have hDx : D 0 x = x.1 • D 0 (1, 0) + x.2 • D 0 (0, 1) := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
  rw [congrFun hh_eq x, hDx]
  ext <;> simp [A, mul_comm]

private theorem exists_stabilizer_of_fixes_one
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (hfix : Φ 1 = 1) :
    ∃ (R : Matrix.orthogonalGroup (Fin 2) ℝ) (σ : ℤˣ), Φ = stabilizerIsometry R σ := by
  have ht := t_sign_eq_one_of_fixes_one Φ hfix
  have hfc := (contDiff_coordinateMap Φ).differentiable (by simp)
  have hd_t : ∀ (p : P4) (u : P4), (fderiv ℝ (coordinateMap Φ) p u).2.2.2 = u.2.2.2 := by
    intro p u
    have hfun : (fun q : P4 ↦ (coordinateMap Φ q).2.2.2) = fun q : P4 ↦ q.2.2.2 := by
      funext q; simpa [coordinateMap] using ht (toProd.symm q)
    have hd := congrArg (fun f : P4 → ℝ ↦ fderiv ℝ f p u) hfun
    change (fderiv ℝ (fun q : P4 ↦ (coordinateMap Φ q).2.2.2) p) u = (fderiv ℝ tL p) u at hd
    rw [fderiv_t_apply (hfc p), tL.hasFDerivAt.fderiv] at hd
    simpa [tL] using hd
  have hsp_t (x y z t : ℝ) :=
    spatial_independent_of_t Φ (ε := 1) (fun r v ↦ by simpa using hd_t r v) x y z t
  have hhor_metric (p : P4) (u : P4) (hu : u.2.2.2 = 0) :
      let w := fderiv ℝ (coordinateMap Φ) p u
      w.2.2.1 ^ 2 = u.2.2.1 ^ 2 ∧ w.1 ^ 2 + w.2.1 ^ 2 = u.1 ^ 2 + u.2.1 ^ 2 := by
    have hinv (s : ℝ) :
        exp (-2 * s) * ((fderiv ℝ (coordinateMap Φ) (p.1, p.2.1, p.2.2.1, s) u).1 ^ 2 +
          (fderiv ℝ (coordinateMap Φ) (p.1, p.2.1, p.2.2.1, s) u).2.1 ^ 2) +
        exp (4 * s) * (fderiv ℝ (coordinateMap Φ) (p.1, p.2.1, p.2.2.1, s) u).2.2.1 ^ 2 =
          exp (-2 * s) * (u.1 ^ 2 + u.2.1 ^ 2) + exp (4 * s) * u.2.2.1 ^ 2 := by
      have hn := Φ.inner_mfderiv (mk p.1 p.2.1 p.2.2.1 s)
        ((tangentSpaceCastModel J4 (mk p.1 p.2.1 p.2.2.1 s)).symm u)
        ((tangentSpaceCastModel J4 (mk p.1 p.2.1 p.2.2.1 s)).symm u)
      rw [inner_def, inner_def, ← fderiv_coordinateMap_apply] at hn
      simp only [ContinuousLinearEquiv.apply_symm_apply, toProd_mk, t_mk] at hn
      have hts : (Φ (mk p.1 p.2.1 p.2.2.1 s)).t = s := ht _
      have hw4 : (fderiv ℝ (coordinateMap Φ) (p.1, p.2.1, p.2.2.1, s) u).2.2.2 = 0 := by
        rw [hd_t, hu]
      rw [hts, hw4, hu] at hn
      linear_combination hn
    have hsp_deriv (s : ℝ) :
        (fderiv ℝ (coordinateMap Φ) (p.1, p.2.1, p.2.2.1, s) u).1 =
          (fderiv ℝ (coordinateMap Φ) p u).1 ∧
        (fderiv ℝ (coordinateMap Φ) (p.1, p.2.1, p.2.2.1, s) u).2.1 =
          (fderiv ℝ (coordinateMap Φ) p u).2.1 ∧
        (fderiv ℝ (coordinateMap Φ) (p.1, p.2.1, p.2.2.1, s) u).2.2.1 =
          (fderiv ℝ (coordinateMap Φ) p u).2.2.1 := by
      have hline (r : ℝ) :
          HasFDerivAt (fun q : P4 ↦ ((q.1, q.2.1, q.2.2.1, r) : P4))
            (xL.prod (yL.prod (zL.prod (0 : P4 →L[ℝ] ℝ)))) p :=
        (xL.hasFDerivAt.prodMk (yL.hasFDerivAt.prodMk
          (zL.hasFDerivAt.prodMk (hasFDerivAt_const r p))))
      have hcomp (r : ℝ) :
          Differentiable ℝ (fun q : P4 ↦ coordinateMap Φ (q.1, q.2.1, q.2.2.1, r)) :=
        hfc.comp (by fun_prop)
      have hl (r : ℝ) : fderiv ℝ (fun q : P4 ↦ ((q.1, q.2.1, q.2.2.1, r) : P4)) p u = u := by
        rw [(hline r).fderiv]
        ext <;> simp [xL, yL, zL, hu]
      have h1_eq : (fun q : P4 ↦ (coordinateMap Φ (q.1, q.2.1, q.2.2.1, s)).1) =
          fun q : P4 ↦ (coordinateMap Φ (q.1, q.2.1, q.2.2.1, p.2.2.2)).1 :=
        funext fun q ↦ (hsp_t q.1 q.2.1 q.2.2.1 s).1.trans (hsp_t q.1 q.2.1 q.2.2.1 p.2.2.2).1.symm
      have h2_eq : (fun q : P4 ↦ (coordinateMap Φ (q.1, q.2.1, q.2.2.1, s)).2.1) =
          fun q : P4 ↦ (coordinateMap Φ (q.1, q.2.1, q.2.2.1, p.2.2.2)).2.1 :=
        funext fun q ↦
          (hsp_t q.1 q.2.1 q.2.2.1 s).2.1.trans (hsp_t q.1 q.2.1 q.2.2.1 p.2.2.2).2.1.symm
      have h3_eq : (fun q : P4 ↦ (coordinateMap Φ (q.1, q.2.1, q.2.2.1, s)).2.2.1) =
          fun q : P4 ↦ (coordinateMap Φ (q.1, q.2.1, q.2.2.1, p.2.2.2)).2.2.1 :=
        funext fun q ↦
          (hsp_t q.1 q.2.1 q.2.2.1 s).2.2.trans (hsp_t q.1 q.2.1 q.2.2.1 p.2.2.2).2.2.symm
      have d1 := congrArg (fun f : P4 → ℝ ↦ fderiv ℝ f p u) h1_eq
      have d2 := congrArg (fun f : P4 → ℝ ↦ fderiv ℝ f p u) h2_eq
      have d3 := congrArg (fun f : P4 → ℝ ↦ fderiv ℝ f p u) h3_eq
      rw [fderiv_x_apply (hcomp s p), fderiv_x_apply (hcomp p.2.2.2 p)] at d1
      rw [fderiv_y_apply (hcomp s p), fderiv_y_apply (hcomp p.2.2.2 p)] at d2
      rw [fderiv_z_apply (hcomp s p), fderiv_z_apply (hcomp p.2.2.2 p)] at d3
      change (fderiv ℝ (coordinateMap Φ ∘ fun q ↦ ((q.1, q.2.1, q.2.2.1, s) : P4)) p u).1 =
        (fderiv ℝ (coordinateMap Φ ∘ fun q ↦ ((q.1, q.2.1, q.2.2.1, p.2.2.2) : P4)) p u).1 at d1
      change (fderiv ℝ (coordinateMap Φ ∘ fun q ↦ ((q.1, q.2.1, q.2.2.1, s) : P4)) p u).2.1 =
        (fderiv ℝ (coordinateMap Φ ∘ fun q ↦ ((q.1, q.2.1, q.2.2.1, p.2.2.2) : P4)) p u).2.1
        at d2
      change (fderiv ℝ (coordinateMap Φ ∘ fun q ↦ ((q.1, q.2.1, q.2.2.1, s) : P4)) p u).2.2.1 =
        (fderiv ℝ (coordinateMap Φ ∘ fun q ↦ ((q.1, q.2.1, q.2.2.1, p.2.2.2) : P4)) p u).2.2.1
        at d3
      rw [fderiv_comp p (hfc _) (hline s).differentiableAt,
        fderiv_comp p (hfc _) (hline p.2.2.2).differentiableAt,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hl s, hl p.2.2.2] at d1 d2 d3
      exact ⟨d1, d2, d3⟩
    have h0 := hinv 0
    have h1 := hinv 1
    obtain ⟨s0a, s0b, s0c⟩ := hsp_deriv 0
    obtain ⟨s1a, s1b, s1c⟩ := hsp_deriv 1
    rw [s0a, s0b, s0c] at h0
    rw [s1a, s1b, s1c] at h1
    simp only [mul_zero, exp_zero, one_mul, mul_one] at h0 h1
    set w := fderiv ℝ (coordinateMap Φ) p u
    have hdiff_exp : exp 4 - exp (-2) ≠ 0 := sub_ne_zero.mpr (exp_injective.ne (by norm_num))
    have hz_eq : (exp 4 - exp (-2)) * w.2.2.1 ^ 2 = (exp 4 - exp (-2)) * u.2.2.1 ^ 2 := by
      linear_combination h1 - exp (-2) * h0
    have hw3 : w.2.2.1 ^ 2 = u.2.2.1 ^ 2 := mul_left_cancel₀ hdiff_exp hz_eq
    exact ⟨hw3, by linear_combination h0 - hw3⟩
  have hplane_deriv (z : ℝ) (q v : ℝ × ℝ) :
      fderiv ℝ (fun w : ℝ × ℝ ↦ ((w.1, w.2, z, 0) : P4)) q v = (v.1, v.2, 0, 0) := by
    have hline :
        HasFDerivAt (fun w : ℝ × ℝ ↦ ((w.1, w.2, z, 0) : P4))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)))) q :=
      ((hasFDerivAt_fst).prodMk ((hasFDerivAt_snd).prodMk
        ((hasFDerivAt_const z q).prodMk (hasFDerivAt_const (0 : ℝ) q))))
    rw [hline.fderiv]
    simp
  have hz_indep (x y z t : ℝ) :
      (coordinateMap Φ (x, y, z, t)).2.2.1 = (coordinateMap Φ (0, 0, z, 0)).2.2.1 := by
    rw [(hsp_t x y z t).2.2]
    have hline : Differentiable ℝ (fun q : ℝ × ℝ ↦ ((q.1, q.2, z, 0) : P4)) := by fun_prop
    have hcomp : Differentiable ℝ (fun q : ℝ × ℝ ↦ coordinateMap Φ (q.1, q.2, z, 0)) :=
      hfc.comp hline
    have heq : (fun q : ℝ × ℝ ↦ (coordinateMap Φ (q.1, q.2, z, 0)).2.2.1) =
        fun _ ↦ (coordinateMap Φ (0, 0, z, 0)).2.2.1 := by
      refine eq_of_fderiv_eq (zL.differentiable.comp hcomp) (differentiable_const _)
        (fun q ↦ ?_) (0, 0) rfl
      apply ContinuousLinearMap.ext; intro v
      rw [fderiv_z_apply (hcomp q)]
      change (fderiv ℝ (coordinateMap Φ ∘ fun w : ℝ × ℝ ↦ ((w.1, w.2, z, 0) : P4)) q v).2.2.1 = _
      rw [fderiv_comp q (hfc _) (hline q), ContinuousLinearMap.comp_apply, hplane_deriv z q v]
      have hsq := (hhor_metric (q.1, q.2, z, 0) (v.1, v.2, 0, 0) rfl).1
      simpa using hsq
    exact congrFun heq (x, y)
  have hzline_deriv (x y r : ℝ) :
      fderiv ℝ (fun s : ℝ ↦ ((x, y, s, 0) : P4)) r 1 = (0, 0, 1, 0) := by
    have hline :
        HasFDerivAt (fun s : ℝ ↦ ((x, y, s, 0) : P4))
          ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)))) r :=
      ((hasFDerivAt_const x r).prodMk ((hasFDerivAt_const y r).prodMk
        ((hasFDerivAt_id r).prodMk (hasFDerivAt_const (0 : ℝ) r))))
    rw [hline.fderiv]
    simp
  have hxy_indep (x y z t : ℝ) :
      (coordinateMap Φ (x, y, z, t)).1 = (coordinateMap Φ (x, y, 0, 0)).1 ∧
      (coordinateMap Φ (x, y, z, t)).2.1 = (coordinateMap Φ (x, y, 0, 0)).2.1 := by
    rw [(hsp_t x y z t).1, (hsp_t x y z t).2.1]
    have hline : Differentiable ℝ (fun r : ℝ ↦ ((x, y, r, 0) : P4)) := by fun_prop
    have hcomp : Differentiable ℝ (fun r : ℝ ↦ coordinateMap Φ (x, y, r, 0)) := hfc.comp hline
    have hderiv_z (r : ℝ) :
        (fderiv ℝ (coordinateMap Φ) (x, y, r, 0) (0, 0, 1, 0)).1 = 0 ∧
        (fderiv ℝ (coordinateMap Φ) (x, y, r, 0) (0, 0, 1, 0)).2.1 = 0 := by
      have hsq := (hhor_metric (x, y, r, 0) (0, 0, 1, 0) rfl).2
      simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsq
      have h1 : (fderiv ℝ (coordinateMap Φ) (x, y, r, 0) (0, 0, 1, 0)).1 = 0 := by
        nlinarith [sq_nonneg (fderiv ℝ (coordinateMap Φ) (x, y, r, 0) (0, 0, 1, 0)).1,
          sq_nonneg (fderiv ℝ (coordinateMap Φ) (x, y, r, 0) (0, 0, 1, 0)).2.1]
      have h2 : (fderiv ℝ (coordinateMap Φ) (x, y, r, 0) (0, 0, 1, 0)).2.1 = 0 := by
        nlinarith [sq_nonneg (fderiv ℝ (coordinateMap Φ) (x, y, r, 0) (0, 0, 1, 0)).1,
          sq_nonneg (fderiv ℝ (coordinateMap Φ) (x, y, r, 0) (0, 0, 1, 0)).2.1]
      exact ⟨h1, h2⟩
    have hx_eq : (fun r : ℝ ↦ (coordinateMap Φ (x, y, r, 0)).1) =
        fun _ ↦ (coordinateMap Φ (x, y, 0, 0)).1 :=
      eq_of_fderiv_eq (xL.differentiable.comp hcomp) (differentiable_const _) (fun r ↦ by
        apply ContinuousLinearMap.ext; intro v
        rw [fderiv_x_apply (hcomp r), show v = v • (1 : ℝ) by simp, map_smul]
        change v * (fderiv ℝ (coordinateMap Φ ∘ fun s : ℝ ↦ ((x, y, s, 0) : P4)) r 1).1 = _
        rw [fderiv_comp r (hfc _) (hline r), ContinuousLinearMap.comp_apply,
          hzline_deriv x y r, (hderiv_z r).1]
        simp) 0 rfl
    have hy_eq : (fun r : ℝ ↦ (coordinateMap Φ (x, y, r, 0)).2.1) =
        fun _ ↦ (coordinateMap Φ (x, y, 0, 0)).2.1 :=
      eq_of_fderiv_eq (yL.differentiable.comp hcomp) (differentiable_const _) (fun r ↦ by
        apply ContinuousLinearMap.ext; intro v
        rw [fderiv_y_apply (hcomp r), show v = v • (1 : ℝ) by simp, map_smul]
        change v * (fderiv ℝ (coordinateMap Φ ∘ fun s : ℝ ↦ ((x, y, s, 0) : P4)) r 1).2.1 = _
        rw [fderiv_comp r (hfc _) (hline r), ContinuousLinearMap.comp_apply,
          hzline_deriv x y r, (hderiv_z r).2]
        simp) 0 rfl
    exact ⟨congrFun hx_eq z, congrFun hy_eq z⟩
  let gz : ℝ → ℝ := fun z ↦ (coordinateMap Φ (0, 0, z, 0)).2.2.1
  have hgz_diff : Differentiable ℝ gz := by
    have hline : Differentiable ℝ (fun z : ℝ ↦ ((0, 0, z, 0) : P4)) := by fun_prop
    exact zL.differentiable.comp (hfc.comp hline)
  have hgz_deriv (z : ℝ) :
      fderiv ℝ gz z 1 = (fderiv ℝ (coordinateMap Φ) (0, 0, z, 0) (0, 0, 1, 0)).2.2.1 := by
    have hline : Differentiable ℝ (fun r : ℝ ↦ ((0, 0, r, 0) : P4)) := by fun_prop
    rw [fderiv_z_apply (g := fun r : ℝ ↦ coordinateMap Φ (0, 0, r, 0)) ((hfc.comp hline) z)]
    change (fderiv ℝ (coordinateMap Φ ∘ fun r : ℝ ↦ ((0, 0, r, 0) : P4)) z 1).2.2.1 = _
    rw [fderiv_comp z (hfc _) (hline z), ContinuousLinearMap.comp_apply, hzline_deriv 0 0 z]
  have hgz_sq (z : ℝ) : (fderiv ℝ gz z 1) ^ 2 = 1 := by
    rw [hgz_deriv]
    simpa using (hhor_metric (0, 0, z, 0) (0, 0, 1, 0) rfl).1
  have hgz_cont : Continuous (fun z : ℝ ↦ fderiv ℝ gz z 1) := by
    have hgz_c : ContDiff ℝ ∞ gz :=
      zL.contDiff.comp ((contDiff_coordinateMap Φ).comp (by fun_prop))
    exact ((hgz_c.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const))
  have hgz_const (z : ℝ) : fderiv ℝ gz z 1 = fderiv ℝ gz 0 1 := by
    have hne : ∀ r, fderiv ℝ gz r 1 ≠ 0 := fun r h ↦ by
      have hsq := hgz_sq r; rw [h] at hsq; norm_num at hsq
    rcases sq_eq_one_iff.mp (hgz_sq z) with hz | hz <;>
      rcases sq_eq_one_iff.mp (hgz_sq 0) with h0 | h0
    · exact hz.trans h0.symm
    · obtain ⟨r, hr⟩ := intermediate_value_univ 0 z hgz_cont
        (by simp [hz, h0] : (0 : ℝ) ∈ Icc (fderiv ℝ gz 0 1) (fderiv ℝ gz z 1))
      exact (hne r hr).elim
    · obtain ⟨r, hr⟩ := intermediate_value_univ z 0 hgz_cont
        (by simp [hz, h0] : (0 : ℝ) ∈ Icc (fderiv ℝ gz z 1) (fderiv ℝ gz 0 1))
      exact (hne r hr).elim
    · exact hz.trans h0.symm
  let σ : ℤˣ := if fderiv ℝ gz 0 1 = 1 then 1 else -1
  have hσ_val : (σ : ℝ) = fderiv ℝ gz 0 1 := by
    rcases sq_eq_one_iff.mp (hgz_sq 0) with h0 | h0 <;> simp [σ, h0]; norm_num
  have hgz0 : gz 0 = 0 := by
    change (toProd (Φ 1)).2.2.1 = 0
    rw [hfix]; simp
  have hgz_linear : gz = fun z : ℝ ↦ (σ : ℝ) * z :=
    eq_of_fderiv_eq hgz_diff (by fun_prop) (fun z ↦ by
      apply ContinuousLinearMap.ext; intro v
      rw [show v = v • (1 : ℝ) by simp, map_smul, hgz_const z, ← hσ_val]
      simp [mul_comm]) 0 (by simp [hgz0])
  let h : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦
    ((coordinateMap Φ (q.1, q.2, 0, 0)).1, (coordinateMap Φ (q.1, q.2, 0, 0)).2.1)
  have hh_cd : ContDiff ℝ ∞ h :=
    (xL.contDiff.comp ((contDiff_coordinateMap Φ).comp (by fun_prop))).prodMk
      (yL.contDiff.comp ((contDiff_coordinateMap Φ).comp (by fun_prop)))
  have hh0 : h 0 = 0 := by
    change ((toProd (Φ 1)).1, (toProd (Φ 1)).2.1) = 0
    rw [hfix]; simp
  have hh_orth (q v : ℝ × ℝ) :
      (fderiv ℝ h q v).1 ^ 2 + (fderiv ℝ h q v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
    have hline : Differentiable ℝ (fun w : ℝ × ℝ ↦ ((w.1, w.2, 0, 0) : P4)) := by fun_prop
    have hcomp : Differentiable ℝ (fun w : ℝ × ℝ ↦ coordinateMap Φ (w.1, w.2, 0, 0)) :=
      hfc.comp hline
    have hf1 :
        HasFDerivAt h
          ((fderiv ℝ (fun w : ℝ × ℝ ↦ (coordinateMap Φ (w.1, w.2, 0, 0)).1) q).prod
            (fderiv ℝ (fun w : ℝ × ℝ ↦ (coordinateMap Φ (w.1, w.2, 0, 0)).2.1) q)) q :=
      ((xL.differentiable.comp hcomp) q).hasFDerivAt.prodMk
        ((yL.differentiable.comp hcomp) q).hasFDerivAt
    have h1 : (fderiv ℝ h q v).1 =
        (fderiv ℝ (coordinateMap Φ) (q.1, q.2, 0, 0) (v.1, v.2, 0, 0)).1 := by
      rw [hf1.fderiv, ContinuousLinearMap.prod_apply, fderiv_x_apply (hcomp q)]
      change (fderiv ℝ (coordinateMap Φ ∘ fun w : ℝ × ℝ ↦ ((w.1, w.2, 0, 0) : P4)) q v).1 = _
      rw [fderiv_comp q (hfc _) (hline q), ContinuousLinearMap.comp_apply, hplane_deriv 0 q v]
    have h2 : (fderiv ℝ h q v).2 =
        (fderiv ℝ (coordinateMap Φ) (q.1, q.2, 0, 0) (v.1, v.2, 0, 0)).2.1 := by
      rw [hf1.fderiv, ContinuousLinearMap.prod_apply, fderiv_y_apply (hcomp q)]
      change (fderiv ℝ (coordinateMap Φ ∘ fun w : ℝ × ℝ ↦ ((w.1, w.2, 0, 0) : P4)) q v).2.1 = _
      rw [fderiv_comp q (hfc _) (hline q), ContinuousLinearMap.comp_apply, hplane_deriv 0 q v]
    rw [h1, h2]
    simpa using (hhor_metric (q.1, q.2, 0, 0) (v.1, v.2, 0, 0) rfl).2
  obtain ⟨R, hR⟩ := affine_of_isometry_plane h hh_cd hh0 hh_orth
  refine ⟨R, σ, ?_⟩
  ext p
  · obtain ⟨hx, _⟩ := hxy_indep p.x p.y p.z p.t
    have hRp := congrArg Prod.fst (hR (p.x, p.y))
    have hp_eq : toProd.symm (p.x, p.y, p.z, p.t) = p := rfl
    simpa [coordinateMap, h, hp_eq] using hx.trans hRp
  · obtain ⟨_, hy⟩ := hxy_indep p.x p.y p.z p.t
    have hRp := congrArg Prod.snd (hR (p.x, p.y))
    have hp_eq : toProd.symm (p.x, p.y, p.z, p.t) = p := rfl
    simpa [coordinateMap, h, hp_eq] using hy.trans hRp
  · have hz := hz_indep p.x p.y p.z p.t
    have hzp := congrFun hgz_linear p.z
    have hp_eq : toProd.symm (p.x, p.y, p.z, p.t) = p := rfl
    simpa [coordinateMap, gz, hp_eq] using hz.trans hzp
  · exact ht p

/-- **Classification of Riemannian isometries of `Sol4Zero`**: every Riemannian isometry `Φ`
decomposes uniquely as a point-stabilizer symmetry `(R, σ) ∈ O(2) × ℤˣ` followed by a left
translation by `g ∈ Sol4Zero`, so `Φ p = g * stabilizerAction R σ p`. -/
theorem isometry_eq_leftMul_comp_stabilizer
    (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) :
    ∃! triple : Sol4Zero × Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ,
      Φ = (stabilizerIsometry triple.2.1 triple.2.2).trans (leftMulIsometry triple.1) := by
  let g := Φ 1
  let Ψ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero :=
    Φ.trans (leftMulIsometry g⁻¹)
  have hΨ1 : Ψ 1 = 1 := by simp [Ψ, g]
  obtain ⟨R, σ, hΨ⟩ := exists_stabilizer_of_fixes_one Ψ hΨ1
  refine ⟨(g, R, σ), ?_, ?_⟩
  · apply TauCeti.RiemannianIsometry.ext
    intro p
    have hp := DFunLike.congr_fun hΨ p
    simp only [Ψ, stabilizerIsometry_apply, TauCeti.RiemannianIsometry.trans_apply,
      leftMulIsometry_apply] at hp ⊢
    rw [← hp, mul_inv_cancel_left]
  · rintro ⟨g', R', σ'⟩ hΦ'
    have hg' : g' = g := by
      have h1 := DFunLike.congr_fun hΦ' 1
      simpa [g] using h1.symm
    subst hg'
    have hstab : stabilizerIsometry R' σ' = stabilizerIsometry R σ := by
      apply TauCeti.RiemannianIsometry.ext
      intro p
      have hp := DFunLike.congr_fun hΦ' p
      have hp0 := DFunLike.congr_fun hΨ p
      simp only [Ψ, stabilizerIsometry_apply, TauCeti.RiemannianIsometry.trans_apply,
        leftMulIsometry_apply] at hp hp0 ⊢
      exact mul_left_cancel (a := g) (hp.symm.trans (by rw [← hp0, mul_inv_cancel_left]))
    cases stabilizerIsometry_injective (a₁ := (R', σ')) (a₂ := (R, σ)) hstab
    rfl

/-- The image of `stabilizerHom` is the full point-stabilizer of `1` in `Isom(Sol4Zero)`. -/
theorem range_stabilizerHom_eq_stabilizer :
    stabilizerHom.range = MulAction.stabilizer (TauCeti.Isom J4 Sol4Zero) (1 : Sol4Zero) := by
  ext Φ
  rw [MulAction.mem_stabilizer_iff, TauCeti.RiemannianIsometry.smul_def]
  constructor
  · rintro ⟨⟨R, σ⟩, rfl⟩
    exact stabilizerIsometry_apply_one R σ
  · intro hΦ1
    obtain ⟨⟨g, R, σ⟩, hΦ, _⟩ := isometry_eq_leftMul_comp_stabilizer Φ
    have hg : g = 1 := by
      have h1 := DFunLike.congr_fun hΦ 1
      simpa [hΦ1] using h1.symm
    refine ⟨(R, σ), ?_⟩
    apply TauCeti.RiemannianIsometry.ext
    intro p
    have hp := DFunLike.congr_fun hΦ p
    simpa [hg] using hp.symm

/-- Every Riemannian isometry of `Sol4Zero` preserves the fourth frame field `e₄ = ∂_t`. -/
@[simp]
theorem mfderiv_e4_eq (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (p : Sol4Zero) :
    mfderiv J4 J4 Φ p (e4 p) = e4 (Φ p) := by
  obtain ⟨⟨g, R, σ⟩, hΦ, _⟩ := isometry_eq_leftMul_comp_stabilizer Φ
  have hfn : (Φ : Sol4Zero → Sol4Zero) = (leftMulIsometry g : Sol4Zero → Sol4Zero) ∘
      (stabilizerIsometry R σ : Sol4Zero → Sol4Zero) := by
    funext q; simp [hΦ]
  rw [hfn, mfderiv_comp_apply p ((leftMulIsometry g).mdifferentiableAt _)
    ((stabilizerIsometry R σ).mdifferentiableAt p) (e4 p),
    mfderiv_stabilizerIsometry_e4, mfderiv_leftMulIsometry_e4]
  rfl

/-- Every Riemannian isometry of `Sol4Zero` preserves the third frame field `e₃ = e^{-2t} ∂_z`
up to a sign. -/
theorem mfderiv_e3_eq_pm (Φ : TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero) (p : Sol4Zero) :
    mfderiv J4 J4 Φ p (e3 p) = e3 (Φ p) ∨ mfderiv J4 J4 Φ p (e3 p) = -e3 (Φ p) := by
  obtain ⟨⟨g, R, σ⟩, hΦ, _⟩ := isometry_eq_leftMul_comp_stabilizer Φ
  have hfn : (Φ : Sol4Zero → Sol4Zero) = (leftMulIsometry g : Sol4Zero → Sol4Zero) ∘
      (stabilizerIsometry R σ : Sol4Zero → Sol4Zero) := by
    funext q; simp [hΦ]
  rw [hfn, mfderiv_comp_apply p ((leftMulIsometry g).mdifferentiableAt _)
    ((stabilizerIsometry R σ).mdifferentiableAt p) (e3 p),
    mfderiv_stabilizerIsometry_e3, map_smul, mfderiv_leftMulIsometry_e3]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · left
    change ((1 : ℤˣ) : ℝ) • e3 (g * stabilizerIsometry R 1 p) = e3 (g * stabilizerIsometry R 1 p)
    rw [Units.val_one, Int.cast_one, one_smul]
  · right
    change ((-1 : ℤˣ) : ℝ) • e3 (g * stabilizerIsometry R (-1) p) =
      -e3 (g * stabilizerIsometry R (-1) p)
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]

/-! ### Semidirect product isomorphism and `4 × 4` matrix presentation of `Sol4Zero ⋊ SO(2)` -/

private theorem stabilizerIsometry_conj_leftMul
    (k : Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ) (g : Sol4Zero) :
    stabilizerHom k * leftMulHom g * (stabilizerHom k)⁻¹ = leftMulHom (stabilizerMulAut k g) := by
  apply TauCeti.RiemannianIsometry.ext; intro p
  simp only [TauCeti.RiemannianIsometry.mul_apply, TauCeti.RiemannianIsometry.inv_apply,
    stabilizerHom_apply, stabilizerIsometry_apply, leftMulHom_apply, leftMulIsometry_apply,
    stabilizerMulAut_apply]
  rw [stabilizerAction_mul]; congr 1
  exact TauCeti.RiemannianIsometry.apply_symm_apply (stabilizerHom k) p

/-- The canonical group homomorphism from `Sol4Zero ⋊ (O(2) × ℤˣ)` into `Isom(Sol4Zero)`. -/
def semidirectProductToIsom :
    (Sol4Zero ⋊[stabilizerMulAut] (Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ)) →*
      TauCeti.Isom J4 Sol4Zero :=
  SemidirectProduct.lift leftMulHom stabilizerHom fun k ↦ MonoidHom.ext fun g ↦
    (stabilizerIsometry_conj_leftMul k g).symm

@[simp] theorem semidirectProductToIsom_apply
    (a : Sol4Zero ⋊[stabilizerMulAut] (Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ)) (p : Sol4Zero) :
    semidirectProductToIsom a p = a.left * stabilizerAction a.right.1 a.right.2 p := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right a]
  rw [map_mul, TauCeti.RiemannianIsometry.mul_apply, semidirectProductToIsom,
    SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, leftMulHom_apply, leftMulIsometry_apply,
    stabilizerHom_apply, stabilizerIsometry_apply]

/-- The full Riemannian isometry group of `Sol4Zero` is isomorphic to
`Sol4Zero ⋊ (O(2) × ℤˣ)` under function composition. -/
def isometryGroupMulEquiv :
    (Sol4Zero ⋊[stabilizerMulAut] (Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ)) ≃*
      TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero :=
  MulEquiv.ofBijective semidirectProductToIsom ⟨
    fun a b hab ↦ by
      have hl : a.left = b.left := by simpa using DFunLike.congr_fun hab 1
      refine SemidirectProduct.ext hl (stabilizerAction_injective (funext fun p ↦ ?_))
      exact mul_left_cancel (a := b.left) (by simpa [hl] using DFunLike.congr_fun hab p),
    fun Φ ↦ by
      obtain ⟨⟨g, R, σ⟩, hΦ, _⟩ := isometry_eq_leftMul_comp_stabilizer Φ
      refine ⟨⟨g, (R, σ)⟩, TauCeti.RiemannianIsometry.ext fun p ↦ ?_⟩
      have hp := DFunLike.congr_fun hΦ p
      simpa using hp.symm⟩

@[simp] theorem isometryGroupMulEquiv_apply
    (a : Sol4Zero ⋊[stabilizerMulAut] (Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ)) :
    isometryGroupMulEquiv a = semidirectProductToIsom a := (rfl)

/-- Group isomorphism between `Sol4Zero ⋊ (O(2) × ℤˣ)` and the opposite group of Riemannian
isometries (diagrammatic composition order `(Φ * Ψ) p = Ψ (Φ p)`). -/
def isometryGroupEquiv :
    (Sol4Zero ⋊[stabilizerMulAut] (Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ)) ≃*
      (TauCeti.RiemannianIsometry J4 J4 Sol4Zero Sol4Zero)ᵐᵒᵖ where
  toFun a := MulOpposite.op (isometryGroupMulEquiv a⁻¹)
  invFun Φ := (isometryGroupMulEquiv.symm (MulOpposite.unop Φ))⁻¹
  left_inv a := by dsimp only; rw [MulOpposite.unop_op, MulEquiv.symm_apply_apply, inv_inv]
  right_inv Φ := by dsimp only; rw [inv_inv, MulEquiv.apply_symm_apply, MulOpposite.op_unop]
  map_mul' a b := by rw [mul_inv_rev, map_mul, MulOpposite.op_mul]

@[simp] theorem isometryGroupEquiv_apply
    (a : Sol4Zero ⋊[stabilizerMulAut] (Matrix.orthogonalGroup (Fin 2) ℝ × ℤˣ)) :
    isometryGroupEquiv a = MulOpposite.op (isometryGroupMulEquiv a⁻¹) := (rfl)

/-- Inclusion of `SO(2)` into `O(2)`. -/
def so2ToO2 : Matrix.specialOrthogonalGroup (Fin 2) ℝ →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun R := ⟨R.1, R.2.1⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp] theorem coe_so2ToO2 (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (so2ToO2 R).1 = R.1 := (rfl)

/-- Action of `SO(2)` on `Sol4Zero` by group automorphisms rotating the `(x, y)`-plane. -/
def so2MulAut : Matrix.specialOrthogonalGroup (Fin 2) ℝ →* MulAut Sol4Zero :=
  stabilizerMulAut.comp (so2ToO2.prod 1)

@[simp] theorem so2MulAut_apply (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (p : Sol4Zero) :
    so2MulAut R p = stabilizerAction (so2ToO2 R) 1 p := (rfl)

/-- The faithful `4 × 4` upper-block affine matrix presentation of the identity component
`Sol4Zero ⋊ SO(2)`. -/
@[expose] def toMatrixSO2
    (a : Sol4Zero ⋊[so2MulAut] Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match (i : ℕ), (j : ℕ) with
    | 0, 0 => exp a.left.t * a.right.1 0 0
    | 0, 1 => exp a.left.t * a.right.1 0 1
    | 0, 3 => a.left.x
    | 1, 0 => exp a.left.t * a.right.1 1 0
    | 1, 1 => exp a.left.t * a.right.1 1 1
    | 1, 3 => a.left.y
    | 2, 2 => exp (-2 * a.left.t)
    | 2, 3 => a.left.z
    | 3, 3 => 1
    | _, _ => 0

@[simp] theorem toMatrixSO2_one : toMatrixSO2 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrixSO2]

@[simp] theorem toMatrixSO2_mul
    (a b : Sol4Zero ⋊[so2MulAut] Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    toMatrixSO2 (a * b) = toMatrixSO2 a * toMatrixSO2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrixSO2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      mul_add, exp_add] <;> ring

/-- Distinct elements of `Sol4Zero ⋊ SO(2)` have distinct `4 × 4` matrix representatives. -/
theorem toMatrixSO2_injective : Function.Injective toMatrixSO2 := by
  intro a b h
  have h22 : exp (-2 * a.left.t) = exp (-2 * b.left.t) := by
    simpa [toMatrixSO2] using congrFun (congrFun h 2) 2
  have ht : a.left.t = b.left.t := by have := exp_injective h22; linarith
  have hx : a.left.x = b.left.x := by simpa [toMatrixSO2] using congrFun (congrFun h 0) 3
  have hy : a.left.y = b.left.y := by simpa [toMatrixSO2] using congrFun (congrFun h 1) 3
  have hz : a.left.z = b.left.z := by simpa [toMatrixSO2] using congrFun (congrFun h 2) 3
  have hl : a.left = b.left := ext hx hy hz ht
  have hexp_ne : exp a.left.t ≠ 0 := exp_ne_zero _
  have hR : a.right = b.right := by
    apply Subtype.ext; ext i j
    have hij : toMatrixSO2 a (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
        toMatrixSO2 b (Fin.castAdd 2 i) (Fin.castAdd 2 j) :=
      congrFun (congrFun h (Fin.castAdd 2 i)) (Fin.castAdd 2 j)
    have hij' : exp a.left.t * a.right.1 i j = exp b.left.t * b.right.1 i j := by
      fin_cases i <;> fin_cases j <;> simpa [toMatrixSO2] using hij
    rw [ht] at hij'
    exact mul_left_cancel₀ (ht ▸ hexp_ne) hij'
  exact SemidirectProduct.ext hl hR

private theorem det_toMatrixSO2
    (a : Sol4Zero ⋊[so2MulAut] Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (toMatrixSO2 a).det = 1 := by
  have hdetR : a.right.1.det = 1 := a.right.2.2
  rw [Matrix.det_fin_two] at hdetR
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [toMatrixSO2, Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  have hexp : exp a.left.t * (exp a.left.t * exp (-(2 * a.left.t))) = 1 := by
    rw [← exp_add, ← exp_add, show a.left.t + (a.left.t + -(2 * a.left.t)) = 0 by ring, exp_zero]
  calc exp a.left.t * a.right.1 0 0 * (exp a.left.t * a.right.1 1 1 * exp (-(2 * a.left.t))) -
        exp a.left.t * a.right.1 0 1 * (exp a.left.t * a.right.1 1 0 * exp (-(2 * a.left.t)))
      = (exp a.left.t * (exp a.left.t * exp (-(2 * a.left.t)))) *
          (a.right.1 0 0 * a.right.1 1 1 - a.right.1 0 1 * a.right.1 1 0) := by ring
    _ = 1 := by rw [hexp, hdetR, mul_one]

/-- The injective group homomorphism `Sol4Zero ⋊ SO(2) →* GL(4, ℝ)`. -/
@[expose] def toMatrixSO2Hom :
    (Sol4Zero ⋊[so2MulAut] Matrix.specialOrthogonalGroup (Fin 2) ℝ) →*
      Matrix.GeneralLinearGroup (Fin 4) ℝ where
  toFun a := Matrix.GeneralLinearGroup.mkOfDetNeZero (toMatrixSO2 a)
    (by rw [det_toMatrixSO2]; exact one_ne_zero)
  map_one' := Units.ext toMatrixSO2_one
  map_mul' a b := Units.ext (toMatrixSO2_mul a b)

@[simp] theorem coe_toMatrixSO2Hom
    (a : Sol4Zero ⋊[so2MulAut] Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (toMatrixSO2Hom a : Matrix (Fin 4) (Fin 4) ℝ) = toMatrixSO2 a := (rfl)

/-- The group homomorphism `toMatrixSO2Hom : Sol4Zero ⋊ SO(2) →* GL(4, ℝ)` is injective. -/
theorem toMatrixSO2Hom_injective : Function.Injective toMatrixSO2Hom := fun _ _ h ↦
  toMatrixSO2_injective (congrArg Units.val h)

end ThurstonGeometry.Sol4Zero
