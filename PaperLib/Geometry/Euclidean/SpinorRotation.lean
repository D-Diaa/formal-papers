module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame
public import TauCeti.RepresentationTheory.SU2.Adjoint

import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Spinor Rotations, Euler Generators, Double Cover, and Frame Transport

This module develops the spinor lift of 3D Euclidean rotations via `TauCeti.SU2`, its
quaternion-conjugation double cover onto `Matrix.specialOrthogonalGroup (Fin 3) ℝ`,
Rodrigues axis-angle rotations and intrinsic–extrinsic Euler composition, and oriented
orthonormal frame transport:

1. **Elemental `SU(2)` Euler generators**: `EuclideanGeometry.upsilonZ` and
   `EuclideanGeometry.upsilonX`, parametrizing rotations about the $z$- and $x$-axes with
   $4\pi$-periodicity (`upsilonZ_two_pi`, `upsilonX_two_pi`, `upsilonZ_four_pi`,
   `upsilonX_four_pi`).
2. **Quaternion double cover `su2ToSO3 : SU(2) →* SO(3)`**: `EuclideanGeometry.pureQuatOfVec` /
   `EuclideanGeometry.vecOfPureQuat` sending `(e₀, e₁, e₂) ↦ (j, k, i)` and the surjective
   continuous homomorphism `EuclideanGeometry.su2ToSO3` realized by unit-quaternion conjugation
   `q p q⁻¹`, with kernel `{1, TauCeti.SU2.torusHom (-1)}` and explicit `3 × 3` matrices on
   `upsilonZ` and `upsilonX`.
3. **Rodrigues rotations, intrinsic–extrinsic duality, and frame transport**:
   `EuclideanGeometry.axisRotation`, conjugation equivariance (`axisRotation_conj`),
   intrinsic–extrinsic `ZXZ` Euler duality (`intrinsic_euler_eq_extrinsic`), and frame
   transport (`ofFrame_mul_su2ToSO3_euler`).

Spherical polygon fan holonomy in `SU(2)` builds on this module in
`PaperLib.Geometry.Euclidean.SphericalFanHolonomy`.

## Main declarations

- `EuclideanGeometry.upsilonZ`, `EuclideanGeometry.upsilonX`: elemental `SU(2)` Euler
  generators about the $z$- and $x$-axes.
- `EuclideanGeometry.pureQuatOfVec`, `EuclideanGeometry.vecOfPureQuat`,
  `EuclideanGeometry.su2ToSO3`: pure-quaternion coordinates and the double cover `SU(2) →* SO(3)`.
- `EuclideanGeometry.axisRotation`, `EuclideanGeometry.axisRotation_conj`,
  `EuclideanGeometry.intrinsic_euler_eq_extrinsic`,
  `EuclideanGeometry.ofFrame_mul_su2ToSO3_euler`: Rodrigues axis-angle rotations,
  intrinsic–extrinsic `ZXZ` Euler duality, and oriented frame transport.
-/

public section

open Matrix Real
open scoped Quaternion

namespace EuclideanGeometry

/-! ### 1. Elemental `SU(2)` Euler generators -/

private theorem coe_torusHom_neg_one :
    (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [TauCeti.SU2.coe_torusHom]; ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem torusHom_neg_one_mul_self :
    TauCeti.SU2.torusHom (-1) * TauCeti.SU2.torusHom (-1) = 1 := by
  rw [← map_mul, neg_mul_neg, one_mul, map_one]

private noncomputable def upsilonZQuat (γ : ℝ) : unitary ℍ[ℝ] :=
  ⟨⟨cos (γ / 2), sin (γ / 2), 0, 0⟩, by
    rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']
    simp [cos_sq_add_sin_sq]⟩

private noncomputable def upsilonXQuat (γ : ℝ) : unitary ℍ[ℝ] :=
  ⟨⟨cos (γ / 2), 0, sin (γ / 2), 0⟩, by
    rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']
    simp [cos_sq_add_sin_sq]⟩

/-- The elemental `SU(2)` rotation generator about the $z$-axis by angle `γ`:
`diag(exp(i γ / 2), exp(-i γ / 2))`. -/
noncomputable def upsilonZ (γ : ℝ) : TauCeti.SU2 := TauCeti.SU2.torusExp (γ / 2)

/-- Definitional unfolding of `EuclideanGeometry.upsilonZ`. -/
theorem upsilonZ_def (γ : ℝ) : upsilonZ γ = TauCeti.SU2.torusExp (γ / 2) := (rfl)

/-- Explicit `2 × 2` complex matrix representation of `upsilonZ γ`. -/
theorem coe_upsilonZ (γ : ℝ) :
    (upsilonZ γ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![Complex.exp (Complex.I * (γ : ℂ) / 2), 0],
                  ![0, Complex.exp (-Complex.I * (γ : ℂ) / 2)]] := by
  rw [upsilonZ_def, TauCeti.SU2.coe_torusExp]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm, mul_div_assoc, neg_div]

@[simp, grind =] theorem upsilonZ_apply_zero_zero (γ : ℝ) :
    (upsilonZ γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.exp (Complex.I * (γ : ℂ) / 2) := by
  rw [coe_upsilonZ]; rfl

@[simp, grind =] theorem upsilonZ_apply_zero_one (γ : ℝ) :
    (upsilonZ γ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by rw [coe_upsilonZ]; rfl

@[simp, grind =] theorem upsilonZ_apply_one_zero (γ : ℝ) :
    (upsilonZ γ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by rw [coe_upsilonZ]; rfl

@[simp, grind =] theorem upsilonZ_apply_one_one (γ : ℝ) :
    (upsilonZ γ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = Complex.exp (-Complex.I * (γ : ℂ) / 2) := by
  rw [coe_upsilonZ]; rfl

@[simp, grind =] theorem upsilonZ_zero : upsilonZ 0 = 1 := by
  rw [upsilonZ_def, zero_div, TauCeti.SU2.torusExp_zero]

@[simp, grind =] theorem upsilonZ_add (α β : ℝ) : upsilonZ (α + β) = upsilonZ α * upsilonZ β := by
  rw [upsilonZ_def, upsilonZ_def, upsilonZ_def, add_div, TauCeti.SU2.torusExp_add]

@[simp, grind =] theorem upsilonZ_neg (γ : ℝ) : upsilonZ (-γ) = (upsilonZ γ)⁻¹ := by
  rw [upsilonZ_def, upsilonZ_def, neg_div, TauCeti.SU2.torusExp_neg]

/-- A full `2π` turn around the $z$-axis lifts to `-1` in `SU(2)`. -/
theorem upsilonZ_two_pi : upsilonZ (2 * π) = TauCeti.SU2.torusHom (-1) := by
  rw [upsilonZ_def, TauCeti.SU2.torusExp_def]; congr 1; apply Circle.ext
  rw [show (2 * π : ℝ) / 2 = π by ring, Circle.coe_exp, Circle.coe_neg, Circle.coe_one,
    Complex.exp_pi_mul_I]

/-- A `4π` turn around the $z$-axis lifts to the identity in `SU(2)`. -/
theorem upsilonZ_four_pi : upsilonZ (4 * π) = 1 := by
  rw [show (4 * π : ℝ) = 2 * π + 2 * π by ring, upsilonZ_add, upsilonZ_two_pi,
    torusHom_neg_one_mul_self]

/-- Continuity of the $z$-axis spinor generator `upsilonZ`. -/
@[fun_prop] theorem continuous_upsilonZ : Continuous upsilonZ :=
  TauCeti.SU2.continuous_torusExp.comp (continuous_id.div_const 2)

private theorem exp_I_half_eq (γ : ℝ) :
    Complex.exp (Complex.I * (γ : ℂ) / 2) =
      (cos (γ / 2) : ℂ) + (sin (γ / 2) : ℂ) * Complex.I ∧
    Complex.exp (-Complex.I * (γ : ℂ) / 2) =
      (cos (γ / 2) : ℂ) - (sin (γ / 2) : ℂ) * Complex.I := by
  constructor
  · rw [show Complex.I * (γ : ℂ) / 2 = ((γ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · rw [show -Complex.I * (γ : ℂ) / 2 = ((-(γ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    push_cast; ring

private theorem upsilonZ_eq_unitaryEquiv (γ : ℝ) :
    upsilonZ γ = Quaternion.unitaryEquivSpecialUnitaryGroup (upsilonZQuat γ) := by
  obtain ⟨h1, h2⟩ := exp_I_half_eq γ; apply Subtype.ext
  rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.toComplexMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j
  · change (upsilonZ γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = _; rw [upsilonZ_apply_zero_zero, h1]; rfl
  · simp [upsilonZQuat]
  · simp [upsilonZQuat]
  · change (upsilonZ γ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = _; rw [upsilonZ_apply_one_one, h2]; rfl

/-- The elemental `SU(2)` rotation generator about the $x$-axis by angle `γ`:
`[[cos(γ / 2), sin(γ / 2)], [-sin(γ / 2), cos(γ / 2)]]`. -/
noncomputable def upsilonX (γ : ℝ) : TauCeti.SU2 :=
  Quaternion.unitaryEquivSpecialUnitaryGroup (upsilonXQuat γ)

/-- Explicit `2 × 2` complex matrix representation of `upsilonX γ`. -/
theorem coe_upsilonX (γ : ℝ) :
    (upsilonX γ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(cos (γ / 2) : ℂ), (sin (γ / 2) : ℂ)],
                  ![-(sin (γ / 2) : ℂ), (cos (γ / 2) : ℂ)]] := by
  rw [upsilonX, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
    Quaternion.toComplexMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [upsilonXQuat]

@[simp, grind =] theorem upsilonX_apply_zero_zero (γ : ℝ) :
    (upsilonX γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (cos (γ / 2) : ℂ) := by rw [coe_upsilonX]; rfl

@[simp, grind =] theorem upsilonX_apply_zero_one (γ : ℝ) :
    (upsilonX γ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (sin (γ / 2) : ℂ) := by rw [coe_upsilonX]; rfl

@[simp, grind =] theorem upsilonX_apply_one_zero (γ : ℝ) :
    (upsilonX γ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -(sin (γ / 2) : ℂ) := by rw [coe_upsilonX]; rfl

@[simp, grind =] theorem upsilonX_apply_one_one (γ : ℝ) :
    (upsilonX γ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (cos (γ / 2) : ℂ) := by rw [coe_upsilonX]; rfl

@[simp, grind =] theorem upsilonX_zero : upsilonX 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem upsilonX_add (α β : ℝ) : upsilonX (α + β) = upsilonX α * upsilonX β := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_div, cos_add, sin_add] <;> ring

@[simp, grind =] theorem upsilonX_neg (γ : ℝ) : upsilonX (-γ) = (upsilonX γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← upsilonX_add, neg_add_cancel, upsilonX_zero])

/-- A full `2π` turn around the $x$-axis lifts to `-1` in `SU(2)`. -/
theorem upsilonX_two_pi : upsilonX (2 * π) = TauCeti.SU2.torusHom (-1) := by
  apply Subtype.ext; rw [coe_torusHom_neg_one]
  have h : (2 * π) / 2 = π := by ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [h]

/-- A `4π` turn around the $x$-axis lifts to the identity in `SU(2)`. -/
theorem upsilonX_four_pi : upsilonX (4 * π) = 1 := by
  rw [show (4 * π : ℝ) = 2 * π + 2 * π by ring, upsilonX_add, upsilonX_two_pi,
    torusHom_neg_one_mul_self]

/-- Continuity of the $x$-axis spinor generator `upsilonX`. -/
@[fun_prop] theorem continuous_upsilonX : Continuous upsilonX := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_id.div_const 2))).congr fun γ ↦ (upsilonX_apply_zero_zero γ).symm
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_id.div_const 2))).congr fun γ ↦ (upsilonX_apply_zero_one γ).symm
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_id.div_const 2))).neg.congr fun γ ↦ (upsilonX_apply_one_zero γ).symm
  · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_id.div_const 2))).congr fun γ ↦ (upsilonX_apply_one_one γ).symm

/-! ### 2. Pure quaternions and the double cover `SU(2) →* SO(3)` -/

/-- Embeds `v = (v₀, v₁, v₂)` as the pure quaternion `v₂ i + v₀ j + v₁ k`. -/
def pureQuatOfVec (v : Fin 3 → ℝ) : ℍ[ℝ] := ⟨0, v 2, v 0, v 1⟩

/-- Definitional unfolding of `EuclideanGeometry.pureQuatOfVec`. -/
theorem pureQuatOfVec_def (v : Fin 3 → ℝ) : pureQuatOfVec v = ⟨0, v 2, v 0, v 1⟩ := (rfl)

@[simp, grind =] theorem pureQuatOfVec_re (v : Fin 3 → ℝ) : (pureQuatOfVec v).re = 0 := (rfl)

@[simp, grind =] theorem pureQuatOfVec_imI (v : Fin 3 → ℝ) : (pureQuatOfVec v).imI = v 2 := (rfl)

@[simp, grind =] theorem pureQuatOfVec_imJ (v : Fin 3 → ℝ) : (pureQuatOfVec v).imJ = v 0 := (rfl)

@[simp, grind =] theorem pureQuatOfVec_imK (v : Fin 3 → ℝ) : (pureQuatOfVec v).imK = v 1 := (rfl)

/-- Extracts the 3D coordinate vector `(q.imJ, q.imK, q.imI)` of a quaternion `q`. -/
def vecOfPureQuat (q : ℍ[ℝ]) : Fin 3 → ℝ := ![q.imJ, q.imK, q.imI]

/-- Definitional unfolding of `EuclideanGeometry.vecOfPureQuat`. -/
theorem vecOfPureQuat_def (q : ℍ[ℝ]) : vecOfPureQuat q = ![q.imJ, q.imK, q.imI] := (rfl)

@[simp, grind =] theorem vecOfPureQuat_pureQuatOfVec (v : Fin 3 → ℝ) :
    vecOfPureQuat (pureQuatOfVec v) = v := by ext i; fin_cases i <;> rfl

theorem pureQuatOfVec_vecOfPureQuat {q : ℍ[ℝ]} (hq : q.re = 0) :
    pureQuatOfVec (vecOfPureQuat q) = q := by
  ext <;> simp [pureQuatOfVec_def, vecOfPureQuat_def, hq]

/-- `pureQuatOfVec` is injective. -/
theorem pureQuatOfVec_injective : Function.Injective pureQuatOfVec :=
  Function.LeftInverse.injective vecOfPureQuat_pureQuatOfVec

/-- Multiplication of pure quaternions encodes the dot and cross products of `ℝ³`. -/
theorem pureQuatOfVec_mul (u v : Fin 3 → ℝ) :
    pureQuatOfVec u * pureQuatOfVec v =
      ⟨-(u ⬝ᵥ v), (u ⨯₃ v) 2, (u ⨯₃ v) 0, (u ⨯₃ v) 1⟩ := by
  ext <;> simp [pureQuatOfVec_def, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private def quatPauliMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]]

private def quatPauliFrame : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨quatPauliMatrix, by
    refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [quatPauliMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [quatPauliMatrix, Matrix.det_fin_three]⟩

private theorem quatPauliFrame_mul_self : quatPauliFrame * quatPauliFrame = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [quatPauliFrame, quatPauliMatrix]

private theorem toComplexMatrix_pureQuatOfVec (v : Fin 3 → ℝ) :
    Quaternion.toComplexMatrix (pureQuatOfVec v) =
      (-Complex.I) • TauCeti.pauli (quatPauliMatrix *ᵥ v) := by
  rw [Quaternion.toComplexMatrix_apply, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pureQuatOfVec_def, quatPauliMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The **double cover `SU(2) →* SO(3)`** realized by unit-quaternion conjugation
`p ↦ q p q⁻¹` in the right-handed pure-quaternion coordinates `(e₀, e₁, e₂) ↦ (j, k, i)`. -/
noncomputable def su2ToSO3 : TauCeti.SU2 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (MulAut.conj quatPauliFrame).toMonoidHom.comp TauCeti.SU2.toSO3

/-- `su2ToSO3 U` acts on `v ∈ ℝ³` via unit-quaternion conjugation `q * pureQuatOfVec v * q⁻¹`. -/
theorem pureQuatOfVec_su2ToSO3_mulVec (U : TauCeti.SU2) (v : Fin 3 → ℝ) :
    pureQuatOfVec ((su2ToSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm U : unitary ℍ[ℝ]) : ℍ[ℝ]) *
        pureQuatOfVec v *
        ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm U : unitary ℍ[ℝ]) : ℍ[ℝ])⁻¹ := by
  let q : unitary ℍ[ℝ] := Quaternion.unitaryEquivSpecialUnitaryGroup.symm U
  have hqinv : ((q : ℍ[ℝ])⁻¹) = star (q : ℍ[ℝ]) := (eq_inv_of_mul_eq_one_left q.2.1).symm
  apply Quaternion.toComplexMatrix_injective
  rw [map_mul, map_mul, hqinv, map_star,
    Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply U, toComplexMatrix_pureQuatOfVec,
    toComplexMatrix_pureQuatOfVec, mul_smul_comm, smul_mul_assoc]
  congr 1
  have hP : quatPauliMatrix * quatPauliMatrix = 1 :=
    congrArg Subtype.val quatPauliFrame_mul_self
  have hsu : (su2ToSO3 U : Matrix (Fin 3) (Fin 3) ℝ) =
      quatPauliMatrix * (TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) * quatPauliMatrix := by
    change ((quatPauliFrame * TauCeti.SU2.toSO3 U * quatPauliFrame⁻¹ :
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = _
    rw [inv_eq_of_mul_eq_one_left quatPauliFrame_mul_self]; rfl
  have hvec : quatPauliMatrix *ᵥ ((su2ToSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      (TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (quatPauliMatrix *ᵥ v) := by
    rw [hsu, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, one_mul,
      ← Matrix.mulVec_mulVec]
  rw [hvec, TauCeti.SU2.coe_toSO3]
  exact TauCeti.pauli_pauliRotation_mulVec _ _

/-- Coordinate form of the quaternion-conjugation action `su2ToSO3`. -/
theorem su2ToSO3_mulVec_eq_vecOfPureQuat (U : TauCeti.SU2) (v : Fin 3 → ℝ) :
    (su2ToSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
      vecOfPureQuat
        (((Quaternion.unitaryEquivSpecialUnitaryGroup.symm U : unitary ℍ[ℝ]) : ℍ[ℝ]) *
          pureQuatOfVec v *
          ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm U : unitary ℍ[ℝ]) : ℍ[ℝ])⁻¹) := by
  rw [← pureQuatOfVec_su2ToSO3_mulVec, vecOfPureQuat_pureQuatOfVec]

/-- The kernel of `su2ToSO3 : SU(2) →* SO(3)` is `{1, -1}` (`{1, TauCeti.SU2.torusHom (-1)}`). -/
theorem su2ToSO3_eq_one_iff (U : TauCeti.SU2) :
    su2ToSO3 U = 1 ↔ U = 1 ∨ U = TauCeti.SU2.torusHom (-1) := by
  have hconj : su2ToSO3 U = 1 ↔ TauCeti.SU2.toSO3 U = 1 := by
    change quatPauliFrame * TauCeti.SU2.toSO3 U * quatPauliFrame⁻¹ = 1 ↔ _
    exact ⟨fun h ↦ mul_left_cancel ((by simpa [mul_assoc] using congrArg (· * quatPauliFrame) h :
      quatPauliFrame * TauCeti.SU2.toSO3 U = quatPauliFrame).trans (mul_one _).symm),
      fun h ↦ by simp [h]⟩
  rw [hconj, TauCeti.SU2.toSO3_eq_one_iff]
  exact ⟨fun h ↦ h.imp Subtype.ext (fun h' ↦ Subtype.ext (h'.trans coe_torusHom_neg_one.symm)),
    fun h ↦ h.imp (fun h' ↦ by rw [h']; rfl) (fun h' ↦ by rw [h']; exact coe_torusHom_neg_one)⟩

/-- The double cover `su2ToSO3 : SU(2) →* SO(3)` is surjective. -/
theorem su2ToSO3_surjective : Function.Surjective su2ToSO3 :=
  (MulAut.conj quatPauliFrame).surjective.comp TauCeti.SU2.toSO3_surjective

/-- The double cover `su2ToSO3 : SU(2) →* SO(3)` is continuous. -/
@[fun_prop] theorem continuous_su2ToSO3 : Continuous su2ToSO3 := by
  change Continuous fun U : TauCeti.SU2 ↦ quatPauliFrame * TauCeti.SU2.toSO3 U * quatPauliFrame⁻¹
  exact (continuous_const.mul TauCeti.SU2.continuous_toSO3).mul continuous_const

/-- `su2ToSO3 (upsilonZ γ)` is the counterclockwise rotation by `γ` about `e₂ = (0, 0, 1)`. -/
theorem coe_su2ToSO3_upsilonZ (γ : ℝ) :
    (su2ToSO3 (upsilonZ γ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![cos γ, -sin γ, 0], ![sin γ, cos γ, 0], ![0, 0, 1]] := by
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ pureQuatOfVec_injective ?_
  rw [pureQuatOfVec_su2ToSO3_mulVec,
    show Quaternion.unitaryEquivSpecialUnitaryGroup.symm (upsilonZ γ) = upsilonZQuat γ by
      rw [upsilonZ_eq_unitaryEquiv, MulEquiv.symm_apply_apply],
    (eq_inv_of_mul_eq_one_left (upsilonZQuat γ).2.1).symm]
  have hcos : cos γ = cos (γ / 2) ^ 2 - sin (γ / 2) ^ 2 := by
    have h := cos_two_mul' (γ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at h
  have hsin : sin γ = 2 * sin (γ / 2) * cos (γ / 2) := by
    have h := sin_two_mul (γ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at h
  have hsq : cos (γ / 2) ^ 2 + sin (γ / 2) ^ 2 = 1 := cos_sq_add_sin_sq (γ / 2)
  ext <;> simp [upsilonZQuat, pureQuatOfVec_def, dotProduct, Fin.sum_univ_three, hcos, hsin]
  · ring
  · linear_combination v 2 * hsq
  · ring
  · ring

/-- Vector action of `su2ToSO3 (upsilonZ γ)`: rotation by `γ` in the `xy`-plane fixing `z`. -/
theorem su2ToSO3_upsilonZ_mulVec (γ : ℝ) (v : Fin 3 → ℝ) :
    (su2ToSO3 (upsilonZ γ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
      ![cos γ * v 0 - sin γ * v 1, sin γ * v 0 + cos γ * v 1, v 2] := by
  rw [coe_su2ToSO3_upsilonZ]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring

/-- `su2ToSO3 (upsilonX γ)` is the counterclockwise rotation by `γ` about `e₀ = (1, 0, 0)`. -/
theorem coe_su2ToSO3_upsilonX (γ : ℝ) :
    (su2ToSO3 (upsilonX γ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, cos γ, -sin γ], ![0, sin γ, cos γ]] := by
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ pureQuatOfVec_injective ?_
  rw [pureQuatOfVec_su2ToSO3_mulVec,
    show Quaternion.unitaryEquivSpecialUnitaryGroup.symm (upsilonX γ) = upsilonXQuat γ by
      rw [upsilonX, MulEquiv.symm_apply_apply],
    (eq_inv_of_mul_eq_one_left (upsilonXQuat γ).2.1).symm]
  have hcos : cos γ = cos (γ / 2) ^ 2 - sin (γ / 2) ^ 2 := by
    have h := cos_two_mul' (γ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at h
  have hsin : sin γ = 2 * sin (γ / 2) * cos (γ / 2) := by
    have h := sin_two_mul (γ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at h
  have hsq : cos (γ / 2) ^ 2 + sin (γ / 2) ^ 2 = 1 := cos_sq_add_sin_sq (γ / 2)
  ext <;> simp [upsilonXQuat, pureQuatOfVec_def, dotProduct, Fin.sum_univ_three, hcos, hsin]
  · ring
  · ring
  · linear_combination v 0 * hsq
  · ring

/-- Vector action of `su2ToSO3 (upsilonX γ)`: rotation by `γ` in the `yz`-plane fixing `x`. -/
theorem su2ToSO3_upsilonX_mulVec (γ : ℝ) (v : Fin 3 → ℝ) :
    (su2ToSO3 (upsilonX γ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
      ![v 0, cos γ * v 1 - sin γ * v 2, sin γ * v 1 + cos γ * v 2] := by
  rw [coe_su2ToSO3_upsilonX]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring

/-! ### 3. Rodrigues axis-angle rotations, intrinsic–extrinsic duality, and frame transport -/

/-- The **Rodrigues axis-angle rotation matrix** about axis `a` by angle `γ`:
`cos γ • I + (1 - cos γ) • (a aᵀ) + sin γ • [a]×`. -/
noncomputable def axisRotation (a : Fin 3 → ℝ) (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  cos γ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 - cos γ) • Matrix.vecMulVec a a +
    sin γ • TauCeti.crossProductMatrix ℝ a

/-- Definitional unfolding of `EuclideanGeometry.axisRotation`. -/
theorem axisRotation_def (a : Fin 3 → ℝ) (γ : ℝ) :
    axisRotation a γ = cos γ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (1 - cos γ) • Matrix.vecMulVec a a + sin γ • TauCeti.crossProductMatrix ℝ a := (rfl)

/-- Vector action of the Rodrigues rotation matrix `axisRotation a γ`. -/
theorem axisRotation_mulVec (a : Fin 3 → ℝ) (γ : ℝ) (v : Fin 3 → ℝ) :
    axisRotation a γ *ᵥ v = (a ⬝ᵥ v) • a + cos γ • (v - (a ⬝ᵥ v) • a) + sin γ • (a ⨯₃ v) := by
  rw [axisRotation_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, TauCeti.crossProductMatrix_mulVec]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec,
    Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]; ring

/-- `axisRotation` about `e₂ = (0, 0, 1)` coincides with `su2ToSO3 (upsilonZ γ)`. -/
theorem axisRotation_e2_eq_su2ToSO3_upsilonZ (γ : ℝ) :
    axisRotation ![0, 0, 1] γ = (su2ToSO3 (upsilonZ γ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_; rw [axisRotation_mulVec, su2ToSO3_upsilonZ_mulVec]
  ext i; fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- `axisRotation` about `e₀ = (1, 0, 0)` coincides with `su2ToSO3 (upsilonX γ)`. -/
theorem axisRotation_e0_eq_su2ToSO3_upsilonX (γ : ℝ) :
    axisRotation ![1, 0, 0] γ = (su2ToSO3 (upsilonX γ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_; rw [axisRotation_mulVec, su2ToSO3_upsilonX_mulVec]
  ext i; fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **Conjugation equivariance of Rodrigues rotations**: rotating the axis by `R ∈ SO(3)`
conjugates `axisRotation a γ` by `R`. -/
theorem axisRotation_conj (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a : Fin 3 → ℝ) (γ : ℝ) : axisRotation (R.1 *ᵥ a) γ = R.1 * axisRotation a γ * R.1ᵀ := by
  have hRR : R.1 * R.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1
  refine Matrix.ext_iff_mulVec.mpr fun w ↦ ?_
  set v := R.1ᵀ *ᵥ w; have hw : R.1 *ᵥ v = w := by rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  rw [show (R.1 * axisRotation a γ * R.1ᵀ) *ᵥ w = R.1 *ᵥ (axisRotation a γ *ᵥ v) by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec], ← hw, axisRotation_mulVec,
    axisRotation_mulVec, Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp R.2.1,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2]
  simp [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

private theorem exists_SO3_mulVec_e0 {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    ∃ F : Matrix.specialOrthogonalGroup (Fin 3) ℝ, F.1 *ᵥ ![1, 0, 0] = a := by
  have hb : ∃ b : Fin 3 → ℝ, b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 := by
    by_cases hxy : a 0 ^ 2 + a 1 ^ 2 = 0
    · have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
        by simp [dotProduct, Fin.sum_univ_three, h0]⟩
    · have hpos : 0 < a 0 ^ 2 + a 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
      set s := √(a 0 ^ 2 + a 1 ^ 2); have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      refine ⟨s⁻¹ • ![-a 1, a 0, 0], ?_, ?_⟩
      · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsq : s ^ 2 = a 0 ^ 2 + a 1 ^ 2 := Real.sq_sqrt hpos.le; field_simp; linarith
      · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  obtain ⟨b, hb1, hab⟩ := hb
  refine ⟨⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame a b,
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨ha, hb1, hab⟩⟩, ?_⟩
  rw [show (![1, 0, 0] : Fin 3 → ℝ) = Pi.single 0 1 by ext i; fin_cases i <;> simp,
    Matrix.mulVec_single_one]
  exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero a b

/-- For every unit vector `a`, `axisRotation a γ` lies in `SO(3)`. -/
theorem axisRotation_mem_specialOrthogonalGroup {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (γ : ℝ) :
    axisRotation a γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨F, hFe0⟩ := exists_SO3_mulVec_e0 ha
  rw [← hFe0, axisRotation_conj, axisRotation_e0_eq_su2ToSO3_upsilonX]
  exact (F * su2ToSO3 (upsilonX γ) * F⁻¹).2

@[simp, grind =] theorem axisRotation_zero (a : Fin 3 → ℝ) : axisRotation a 0 = 1 := by
  simp [axisRotation_def]

/-- Composition of Rodrigues rotations about the same unit axis adds the rotation angles. -/
theorem axisRotation_add {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (α β : ℝ) :
    axisRotation a (α + β) = axisRotation a α * axisRotation a β := by
  obtain ⟨F, hFe0⟩ := exists_SO3_mulVec_e0 ha
  have hFT : F.1ᵀ * F.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp F.2.1
  rw [← hFe0, axisRotation_conj, axisRotation_conj, axisRotation_conj,
    axisRotation_e0_eq_su2ToSO3_upsilonX, axisRotation_e0_eq_su2ToSO3_upsilonX,
    axisRotation_e0_eq_su2ToSO3_upsilonX, upsilonX_add, map_mul, Submonoid.coe_mul]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.1ᵀ F.1, hFT, one_mul]

/-- Rotating about a unit axis `a` fixes `a`. -/
theorem axisRotation_mulVec_self {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (γ : ℝ) :
    axisRotation a γ *ᵥ a = a := by
  rw [axisRotation_mulVec, ha, one_smul, sub_self, smul_zero, add_zero, cross_self, smul_zero,
    add_zero]

/-- **Intrinsic–extrinsic Euler composition duality (`ZXZ` convention)**:
sequential intrinsic rotations about `e₂`, `x' = R_z(ψ) e₀`, and `z'' = R_{x'}(θ) e₂` compose
to `su2ToSO3 (upsilonZ ψ * upsilonX θ * upsilonZ φ)`. -/
theorem intrinsic_euler_eq_extrinsic (ψ θ φ : ℝ) :
    let Rzψ := axisRotation ![0, 0, 1] ψ; let x' := Rzψ *ᵥ ![1, 0, 0]
    let Rx'θ := axisRotation x' θ; let z'' := Rx'θ *ᵥ ![0, 0, 1]
    axisRotation z'' φ * Rx'θ * Rzψ =
      (su2ToSO3 (upsilonZ ψ * upsilonX θ * upsilonZ φ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  dsimp only; set U1 := su2ToSO3 (upsilonZ ψ); set U2 := su2ToSO3 (upsilonX θ)
  have hRzψ : axisRotation ![0, 0, 1] ψ = U1.1 := axisRotation_e2_eq_su2ToSO3_upsilonZ ψ
  have h1 : axisRotation (U1.1 *ᵥ ![1, 0, 0]) θ * U1.1 = (U1 * U2).1 := by
    rw [axisRotation_conj, axisRotation_e0_eq_su2ToSO3_upsilonX, Submonoid.coe_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp U1.2.1, mul_one]
  have hz'' : axisRotation (U1.1 *ᵥ ![1, 0, 0]) θ *ᵥ ![0, 0, 1] = (U1 * U2).1 *ᵥ ![0, 0, 1] := by
    have hfix : U1.1 *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
      rw [← hRzψ]; exact axisRotation_mulVec_self (by simp [dotProduct, Fin.sum_univ_three]) ψ
    conv_lhs => rw [← hfix]; rw [Matrix.mulVec_mulVec, h1]
  rw [hRzψ, hz'', Matrix.mul_assoc, h1, axisRotation_conj, axisRotation_e2_eq_su2ToSO3_upsilonZ,
    Matrix.mul_assoc, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp (U1 * U2).2.1,
    mul_one]
  simp only [U1, U2, map_mul, Submonoid.coe_mul]

private theorem cross_cross_orth_unit {n r : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hr : r ⬝ᵥ r = 1) (hnr : n ⬝ᵥ r = 0) :
    r ⨯₃ (n ⨯₃ r) = n ∧ n ⨯₃ (n ⨯₃ r) = -r ∧ (r ⨯₃ n) ⨯₃ r = n ∧
      (n ⨯₃ r) ⬝ᵥ (n ⨯₃ r) = 1 := by
  have hrn : r ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnr]
  exact ⟨by rw [cross_cross_eq_smul_sub_smul', hr, hnr]; simp,
    by rw [cross_cross_eq_smul_sub_smul', hnr, hn]; simp,
    by rw [cross_cross_eq_smul_sub_smul, hr, hnr]; simp,
    by rw [cross_dot_cross, hn, hr, hnr, hrn]; ring⟩

private theorem ofFrame_mul_SO3_eq {u v u' v' : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h0 : TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v *ᵥ R.col 0 = u')
    (h1 : TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v *ᵥ R.col 1 = v') :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v * R =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u' v' := by
  have hprod := Submonoid.mul_mem _
    (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨hu, hv, huv⟩) hR
  rw [← TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero_col_one hprod,
    Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col, h0, h1]

/-- Right-multiplying `ofFrame r (n ⨯₃ r)` by `su2ToSO3 (upsilonZ ψ)` rotates `r` around `n`. -/
theorem ofFrame_mul_su2ToSO3_upsilonZ {n r : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hr : r ⬝ᵥ r = 1) (hnr : n ⬝ᵥ r = 0) (ψ : ℝ) :
    let r' := cos ψ • r + sin ψ • (n ⨯₃ r)
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame r (n ⨯₃ r) *
        (su2ToSO3 (upsilonZ ψ) : Matrix (Fin 3) (Fin 3) ℝ) =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame r' (n ⨯₃ r') := by
  intro r'; obtain ⟨_, hnnr, _, hnr_norm⟩ := cross_cross_orth_unit hn hr hnr
  have hnr'_cross : n ⨯₃ r' = (-sin ψ) • r + cos ψ • (n ⨯₃ r) := by
    simp only [r', map_add, map_smul, hnnr, smul_neg, neg_smul]; abel
  refine ofFrame_mul_SO3_eq hr hnr_norm (dot_cross_self n r) (su2ToSO3 (upsilonZ ψ)).2 ?_ ?_
  · ext i; simp [r', coe_su2ToSO3_upsilonZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]; ring
  · rw [hnr'_cross]; ext i; simp [coe_su2ToSO3_upsilonZ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]; ring

/-- Right-multiplying `ofFrame r (n ⨯₃ r)` by `su2ToSO3 (upsilonX θ)` tilts `n` around `r`. -/
theorem ofFrame_mul_su2ToSO3_upsilonX {n r : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hr : r ⬝ᵥ r = 1) (hnr : n ⬝ᵥ r = 0) (θ : ℝ) :
    let n' := cos θ • n + sin θ • (r ⨯₃ n)
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame r (n ⨯₃ r) *
        (su2ToSO3 (upsilonX θ) : Matrix (Fin 3) (Fin 3) ℝ) =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame r (n' ⨯₃ r) := by
  intro n'; obtain ⟨hcol2, _, hrnr, hnr_norm⟩ := cross_cross_orth_unit hn hr hnr
  have hn'r_cross : n' ⨯₃ r = cos θ • (n ⨯₃ r) + sin θ • n := by
    change (cos θ • n + sin θ • (r ⨯₃ n)) ⨯₃ r = _
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hrnr]
  refine ofFrame_mul_SO3_eq hr hnr_norm (dot_cross_self n r) (su2ToSO3 (upsilonX θ)).2 ?_ ?_
  · ext i; simp [coe_su2ToSO3_upsilonX, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]
  · rw [hn'r_cross]; ext i; have h2 := congrFun hcol2 i
    simp [coe_su2ToSO3_upsilonX, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, h2]; ring

/-- **3D oriented frame transport via `ZXZ` Euler angles**:
`ofFrame r_u (n_u ⨯₃ r_u) * su2ToSO3 (upsilonZ ψ * upsilonX θ * upsilonZ φ) =
ofFrame r_{u'} (n_{u'} ⨯₃ r_{u'})`. -/
theorem ofFrame_mul_su2ToSO3_euler {n_u r_u r' n_u' r_u' : Fin 3 → ℝ}
    (hn_u : n_u ⬝ᵥ n_u = 1) (hr_u : r_u ⬝ᵥ r_u = 1) (hnr_u : n_u ⬝ᵥ r_u = 0) {ψ θ φ : ℝ}
    (hr' : r' = cos ψ • r_u + sin ψ • (n_u ⨯₃ r_u))
    (hn' : n_u' = cos θ • n_u + sin θ • (r' ⨯₃ n_u))
    (hr'' : r_u' = cos φ • r' + sin φ • (n_u' ⨯₃ r')) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame r_u (n_u ⨯₃ r_u) *
        (su2ToSO3 (upsilonZ ψ * upsilonX θ * upsilonZ φ) : Matrix (Fin 3) (Fin 3) ℝ) =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame r_u' (n_u' ⨯₃ r_u') := by
  have hnr_norm := (cross_cross_orth_unit hn_u hr_u hnr_u).2.2.2
  have hr'_unit : r' ⬝ᵥ r' = 1 := by
    rw [hr']; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hr_u, hnr_norm, dot_cross_self, dotProduct_comm (n_u ⨯₃ r_u) r_u]
    linarith [cos_sq_add_sin_sq ψ]
  have hnr' : n_u ⬝ᵥ r' = 0 := by
    rw [hr']; simp [dotProduct_add, dotProduct_smul, hnr_u, dot_self_cross]
  have hr'n_norm : (r' ⨯₃ n_u) ⬝ᵥ (r' ⨯₃ n_u) = 1 := by
    rw [← cross_anticomm, neg_dotProduct, dotProduct_neg, neg_neg]
    exact (cross_cross_orth_unit hn_u hr'_unit hnr').2.2.2
  have hn'_unit : n_u' ⬝ᵥ n_u' = 1 := by
    rw [hn']; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hn_u, hr'n_norm, dot_cross_self, dotProduct_comm (r' ⨯₃ n_u) n_u]
    linarith [cos_sq_add_sin_sq θ]
  have hn'r' : n_u' ⬝ᵥ r' = 0 := by
    rw [hn', add_dotProduct, smul_dotProduct, smul_dotProduct, hnr',
      dotProduct_comm (r' ⨯₃ n_u) r', dot_self_cross]; simp
  simp only [map_mul, Submonoid.coe_mul, ← Matrix.mul_assoc]
  rw [ofFrame_mul_su2ToSO3_upsilonZ hn_u hr_u hnr_u ψ, ← hr',
    ofFrame_mul_su2ToSO3_upsilonX hn_u hr'_unit hnr' θ, ← hn',
    ofFrame_mul_su2ToSO3_upsilonZ hn'_unit hr'_unit hn'r' φ, ← hr'']

end EuclideanGeometry
