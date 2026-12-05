module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TwistedSpectralTriple.RealStructure

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.Pauli
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Krein Inner Products, Krein Adjoints, and Twisted Gauge Covariance

Indefinite Krein (`ρ`-inner) products `⟪x, R y⟫_ℂ` induced by unitaries `R` on a complex Hilbert
space `H`, the fixed subspace `fixedSubspace R = ker (R - 1)`, the inner twist `R O R⁻¹` and
Krein adjoint `(R O R⁻¹)†`, bounded and unbounded Krein self-adjointness, compatibility with weak
twisted real structures and twisted gauge covariance `Ad(ρ u) O Ad(u^*)`, and finite-dimensional
sharpness and non-degeneracy witnesses on `EuclideanSpace ℂ (Fin 2)`.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `NoncommutativeGeometry.fixedSubspace`, `NoncommutativeGeometry.mem_fixedSubspace_iff`,
  `NoncommutativeGeometry.isClosed_fixedSubspace`, `NoncommutativeGeometry.kreinInner`,
  `NoncommutativeGeometry.kreinSesqForm`, `NoncommutativeGeometry.kreinInner_conj_symm`
* `NoncommutativeGeometry.innerTwist`, `NoncommutativeGeometry.kreinAdjoint`,
  `NoncommutativeGeometry.kreinAdjoint_eq`, `NoncommutativeGeometry.kreinInner_apply_right`,
  `NoncommutativeGeometry.kreinAdjoint_kreinAdjoint_of_isSelfAdjoint`
* `NoncommutativeGeometry.IsKreinSelfAdjoint`, `NoncommutativeGeometry.IsKreinSelfAdjointDirac`,
  `NoncommutativeGeometry.twistConjugateDirac`,
  `NoncommutativeGeometry.isKreinSelfAdjoint_conj_innerTwist`,
  `NoncommutativeGeometry.isKreinSelfAdjointDirac_twistConjugateDirac`
* `NoncommutativeGeometry.innerTwist_adUnitary`,
  `NoncommutativeGeometry.kreinAdjoint_adUnitary_star`,
  `NoncommutativeGeometry.isKreinSelfAdjoint_conj_twistAdUnitary`,
  `NoncommutativeGeometry.isKreinSelfAdjointDirac_twistGaugeDirac`
* `NoncommutativeGeometry.exists_kreinSelfAdjoint_not_isSelfAdjoint_gauge_fin_two`,
  `NoncommutativeGeometry.exists_not_kreinAdjoint_involutive_fin_two`
-/

public section
noncomputable section
open Complex
open scoped ENNReal Topology InnerProductSpace ComplexStarModule

namespace NoncommutativeGeometry

section FixedSubspaceAndKreinInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The fixed subspace `H_R := ker (R - 1)` of a bounded operator `R : H →L[ℂ] H`. -/
def fixedSubspace (R : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.ker ((R - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H)

/-- Definitional formula for `fixedSubspace R`. -/
theorem fixedSubspace_def (R : H →L[ℂ] H) :
    fixedSubspace R = LinearMap.ker ((R - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) := by rfl

/-- Membership characterization `x ∈ fixedSubspace R ↔ R x = x`. -/
@[simp, grind =] theorem mem_fixedSubspace_iff (R : H →L[ℂ] H) (x : H) :
    x ∈ fixedSubspace R ↔ R x = x := by
  rw [fixedSubspace_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    _root_.sub_apply, one_apply_eq_self, sub_eq_zero]

/-- The fixed subspace `fixedSubspace R` is closed in `H`. -/
theorem isClosed_fixedSubspace (R : H →L[ℂ] H) : IsClosed (fixedSubspace R : Set H) :=
  (R - 1).isClosed_ker

/-- `fixedSubspace R = ⊤` if and only if `R = 1`. -/
theorem fixedSubspace_eq_top_iff (R : H →L[ℂ] H) : fixedSubspace R = ⊤ ↔ R = 1 := by
  rw [Submodule.eq_top_iff', ContinuousLinearMap.ext_iff]
  simp only [mem_fixedSubspace_iff, one_apply_eq_self]

/-- The Krein (`ρ`-inner) product `⟪x, R y⟫_ℂ` induced by `R : H →L[ℂ] H`. -/
def kreinInner (R : H →L[ℂ] H) (x y : H) : ℂ := ⟪x, R y⟫_ℂ

/-- Definitional formula `kreinInner R x y = ⟪x, R y⟫_ℂ`. -/
theorem kreinInner_def (R : H →L[ℂ] H) (x y : H) : kreinInner R x y = ⟪x, R y⟫_ℂ := by rfl

/-- Evaluation formula `kreinInner R x y = ⟪x, R y⟫_ℂ`. -/
@[simp, grind =] theorem kreinInner_apply (R : H →L[ℂ] H) (x y : H) :
    kreinInner R x y = ⟪x, R y⟫_ℂ := by rfl

/-- Left additivity of `kreinInner`. -/
theorem kreinInner_add_left (R : H →L[ℂ] H) (x₁ x₂ y : H) :
    kreinInner R (x₁ + x₂) y = kreinInner R x₁ y + kreinInner R x₂ y := by simp [inner_add_left]

/-- Conjugate linearity of `kreinInner` in the first slot. -/
theorem kreinInner_smul_left (R : H →L[ℂ] H) (c : ℂ) (x y : H) :
    kreinInner R (c • x) y = starRingEnd ℂ c * kreinInner R x y := by simp [inner_smul_left]

/-- Right additivity of `kreinInner`. -/
theorem kreinInner_add_right (R : H →L[ℂ] H) (x y₁ y₂ : H) :
    kreinInner R x (y₁ + y₂) = kreinInner R x y₁ + kreinInner R x y₂ := by simp [inner_add_right]

/-- Linearity of `kreinInner` in the second slot. -/
theorem kreinInner_smul_right (R : H →L[ℂ] H) (c : ℂ) (x y : H) :
    kreinInner R x (c • y) = c * kreinInner R x y := by simp [inner_smul_right]

/-- Bundled sesquilinear form `H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ` associated with `kreinInner R`. -/
def kreinSesqForm (R : H →L[ℂ] H) : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := kreinInner R x
      map_add' := kreinInner_add_right R x
      map_smul' := fun c ↦ kreinInner_smul_right R c x }
  map_add' x₁ x₂ := by ext y; exact kreinInner_add_left R x₁ x₂ y
  map_smul' c x := by ext y; exact kreinInner_smul_left R c x y

/-- Pointwise evaluation of `kreinSesqForm R`. -/
@[simp, grind =] theorem kreinSesqForm_apply (R : H →L[ℂ] H) (x y : H) :
    kreinSesqForm R x y = ⟪x, R y⟫_ℂ := by rfl

/-- Identification of `kreinSesqForm R x y` with `kreinInner R x y`. -/
theorem kreinSesqForm_eq_kreinInner (R : H →L[ℂ] H) (x y : H) :
    kreinSesqForm R x y = kreinInner R x y := by rfl

/-- On `fixedSubspace R` in the second slot, `kreinInner R` coincides with `⟪x, y⟫_ℂ`. -/
theorem kreinInner_eq_inner_of_mem_fixedSubspace (R : H →L[ℂ] H) (x : H) {y : H}
    (hy : y ∈ fixedSubspace R) : kreinInner R x y = ⟪x, y⟫_ℂ := by
  rw [kreinInner_apply, (mem_fixedSubspace_iff R y).mp hy]

/-- For a unitary `R : H ≃ₗᵢ[ℂ] H`, `kreinInner R x (R.symm y) = ⟪x, y⟫_ℂ`. -/
theorem kreinInner_unitary_symm_right (R : H ≃ₗᵢ[ℂ] H) (x y : H) :
    kreinInner (R : H →L[ℂ] H) x (R.symm y) = ⟪x, y⟫_ℂ := by simp

/-- A unitary `R : H ≃ₗᵢ[ℂ] H` is non-degenerate with respect to `kreinInner`. -/
theorem kreinInner_nondegenerate (R : H ≃ₗᵢ[ℂ] H) {x : H}
    (hx : ∀ y : H, kreinInner (R : H →L[ℂ] H) x y = 0) : x = 0 := by simpa using hx (R.symm x)

section Complete
variable [CompleteSpace H]
/-- When `IsSelfAdjoint R`, `kreinInner R` is Hermitian conjugate-symmetric. -/
theorem kreinInner_conj_symm {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (x y : H) :
    starRingEnd ℂ (kreinInner R y x) = kreinInner R x y := by
  rw [kreinInner_apply, kreinInner_apply, inner_conj_symm]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR x y

/-- A unitary `R : H ≃ₗᵢ[ℂ] H` is self-adjoint iff `R.symm = R`. -/
theorem isSelfAdjoint_coe_iff_symm_eq (R : H ≃ₗᵢ[ℂ] H) :
    IsSelfAdjoint (R : H →L[ℂ] H) ↔ R.symm = R := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [IsSelfAdjoint, LinearIsometryEquiv.star_eq_symm, h]⟩
  rw [IsSelfAdjoint, LinearIsometryEquiv.star_eq_symm] at h
  ext x; exact congrArg (fun L : H →L[ℂ] H ↦ L x) h

/-- A unitary `R : H ≃ₗᵢ[ℂ] H` is self-adjoint iff `(R : H →L[ℂ] H) * (R : H →L[ℂ] H) = 1`. -/
theorem isSelfAdjoint_coe_iff_mul_self_eq_one (R : H ≃ₗᵢ[ℂ] H) :
    IsSelfAdjoint (R : H →L[ℂ] H) ↔ (R : H →L[ℂ] H) * (R : H →L[ℂ] H) = 1 := by
  rw [isSelfAdjoint_coe_iff_symm_eq]
  refine ⟨fun h ↦ by ext x; change R (R x) = x; have hx := R.apply_symm_apply x; rwa [h] at hx,
    fun h ↦ by ext x; exact R.injective (by
      simpa [LinearIsometryEquiv.apply_symm_apply] using (DFunLike.congr_fun h x).symm)⟩
end Complete
end FixedSubspaceAndKreinInner

section InnerTwistAndKreinAdjoint
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem apply_apply_of_isSelfAdjoint {R : H ≃ₗᵢ[ℂ] H}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H)) (v : H) : R (R v) = v := by
  have hv := R.apply_symm_apply v; rwa [(isSelfAdjoint_coe_iff_symm_eq R).mp hR] at hv

/-- The **inner twist automorphism** `ρ(O) := R ∘ O ∘ R⁻¹` implemented by `R : H ≃ₗᵢ[ℂ] H`. -/
def innerTwist (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) : H →L[ℂ] H := R.conjStarAlgEquiv O

/-- Definitional formula `innerTwist R O = R.conjStarAlgEquiv O`. -/
theorem innerTwist_def (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    innerTwist R O = R.conjStarAlgEquiv O := by rfl

/-- Evaluation formula `innerTwist R O x = R (O (R.symm x))`. -/
@[simp, grind =] theorem innerTwist_apply (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) (x : H) :
    innerTwist R O x = R (O (R.symm x)) := by rfl

/-- Product formula `innerTwist R O = (R : H →L[ℂ] H) * O * (R.symm : H →L[ℂ] H)`. -/
theorem innerTwist_eq_mul (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    innerTwist R O = (R : H →L[ℂ] H) * O * (R.symm : H →L[ℂ] H) := by rfl

/-- `innerTwist R` preserves `1`. -/
@[simp] theorem innerTwist_one (R : H ≃ₗᵢ[ℂ] H) : innerTwist R 1 = 1 := by
  rw [innerTwist_def, map_one]

/-- Additivity of `innerTwist R`. -/
@[simp] theorem innerTwist_add (R : H ≃ₗᵢ[ℂ] H) (O₁ O₂ : H →L[ℂ] H) :
    innerTwist R (O₁ + O₂) = innerTwist R O₁ + innerTwist R O₂ := by simp [innerTwist_def]

/-- Scalar homogeneity of `innerTwist R`. -/
@[simp] theorem innerTwist_smul (R : H ≃ₗᵢ[ℂ] H) (c : ℂ) (O : H →L[ℂ] H) :
    innerTwist R (c • O) = c • innerTwist R O := by simp [innerTwist_def]

/-- Multiplicativity of `innerTwist R`. -/
@[simp] theorem innerTwist_mul (R : H ≃ₗᵢ[ℂ] H) (O₁ O₂ : H →L[ℂ] H) :
    innerTwist R (O₁ * O₂) = innerTwist R O₁ * innerTwist R O₂ := by simp [innerTwist_def]

/-- `⋆`-compatibility of `innerTwist R`. -/
@[simp] theorem innerTwist_star (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    innerTwist R (star O) = star (innerTwist R O) := by
  rw [innerTwist_def, map_star, innerTwist_def]

/-- Inverse cancellation `innerTwist R.symm (innerTwist R O) = O`. -/
@[simp] theorem innerTwist_symm_innerTwist (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    innerTwist R.symm (innerTwist R O) = O := by ext x; simp

/-- `innerTwist R` fixes `O` if and only if `R` commutes with `O`. -/
theorem innerTwist_eq_self_iff_commute (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    innerTwist R O = O ↔ Commute (R : H →L[ℂ] H) O := by
  have h1 : (R.symm : H →L[ℂ] H) * (R : H →L[ℂ] H) = 1 := by ext x; simp
  have h2 : (R : H →L[ℂ] H) * (R.symm : H →L[ℂ] H) = 1 := by ext x; simp
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [innerTwist_eq_mul, h.eq, mul_assoc, h2, mul_one]⟩
  rw [Commute, SemiconjBy, ← mul_one ((R : H →L[ℂ] H) * O), ← h1]
  simpa only [innerTwist_eq_mul, mul_assoc] using congrArg (· * (R : H →L[ℂ] H)) h

/-- When `IsSelfAdjoint (R : H →L[ℂ] H)`, `innerTwist R` is involutive. -/
theorem innerTwist_innerTwist_of_isSelfAdjoint {R : H ≃ₗᵢ[ℂ] H}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H)) (O : H →L[ℂ] H) :
    innerTwist R (innerTwist R O) = O := by
  have hsymm : R.symm = R := (isSelfAdjoint_coe_iff_symm_eq R).mp hR
  conv_lhs => arg 1; rw [← hsymm]
  exact innerTwist_symm_innerTwist R O

/-- When `R * R = c • 1` with `c ≠ 0`, `innerTwist R` is involutive. -/
theorem innerTwist_innerTwist_of_mul_self_eq_smul {R : H ≃ₗᵢ[ℂ] H} {c : ℂ} (hc : c ≠ 0)
    (hR : (R : H →L[ℂ] H) * (R : H →L[ℂ] H) = c • 1) (O : H →L[ℂ] H) :
    innerTwist R (innerTwist R O) = O := by
  have hsr : (R.symm : H →L[ℂ] H) * (R : H →L[ℂ] H) = 1 := by ext x; simp
  have hrs : (R : H →L[ℂ] H) * (R.symm : H →L[ℂ] H) = 1 := by ext x; simp
  have hc_mul : c • ((R.symm : H →L[ℂ] H) * (R.symm : H →L[ℂ] H)) = 1 := by
    calc c • ((R.symm : H →L[ℂ] H) * (R.symm : H →L[ℂ] H))
        = (R.symm : H →L[ℂ] H) * ((R : H →L[ℂ] H) * (R : H →L[ℂ] H)) *
            (R.symm : H →L[ℂ] H) := by rw [hR]; simp
      _ = 1 := by simp only [mul_assoc, hrs, mul_one, hsr]
  have hR' : (R.symm : H →L[ℂ] H) * (R.symm : H →L[ℂ] H) = c⁻¹ • 1 :=
    ((inv_smul_eq_iff₀ hc).mpr hc_mul.symm).symm
  simp only [innerTwist_eq_mul, mul_assoc]
  rw [← mul_assoc (R : H →L[ℂ] H) (R : H →L[ℂ] H), hR, hR']
  simp [smul_smul, mul_comm c⁻¹ c, mul_inv_cancel₀ hc]

/-- The **Krein adjoint** `O^+ := ρ(O)^† = star (innerTwist R O)` of `O : H →L[ℂ] H`. -/
def kreinAdjoint (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) : H →L[ℂ] H := star (innerTwist R O)

/-- Definitional formula `kreinAdjoint R O = star (innerTwist R O)`. -/
theorem kreinAdjoint_def (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    kreinAdjoint R O = star (innerTwist R O) := by rfl

/-- Equivalent formula `kreinAdjoint R O = innerTwist R (star O)`. -/
theorem kreinAdjoint_eq_innerTwist_star (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    kreinAdjoint R O = innerTwist R (star O) := by rw [kreinAdjoint_def, innerTwist_star]

/-- Evaluation formula `kreinAdjoint R O x = R (star O (R.symm x))`. -/
@[simp, grind =] theorem kreinAdjoint_apply (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) (x : H) :
    kreinAdjoint R O x = R (star O (R.symm x)) := by
  rw [kreinAdjoint_eq_innerTwist_star, innerTwist_apply]

/-- Product formula `kreinAdjoint R O = (R : H →L[ℂ] H) * star O * (R.symm : H →L[ℂ] H)`. -/
theorem kreinAdjoint_eq (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    kreinAdjoint R O = (R : H →L[ℂ] H) * star O * (R.symm : H →L[ℂ] H) := by
  rw [kreinAdjoint_eq_innerTwist_star, innerTwist_eq_mul]

/-- **Fundamental Krein adjoint duality** (for all unitary `R : H ≃ₗᵢ[ℂ] H`):
`kreinInner R x (O y) = kreinInner R (kreinAdjoint R O x) y`. -/
theorem kreinInner_apply_right (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) (x y : H) :
    kreinInner (R : H →L[ℂ] H) x (O y) = kreinInner (R : H →L[ℂ] H) (kreinAdjoint R O x) y := by
  rw [kreinInner_apply, kreinInner_apply, kreinAdjoint_apply]
  calc ⟪x, R (O y)⟫_ℂ = ⟪R (R.symm x), R (O y)⟫_ℂ := by rw [R.apply_symm_apply]
    _ = ⟪R.symm x, O y⟫_ℂ := R.inner_map_map _ _
    _ = ⟪star O (R.symm x), y⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪R (star O (R.symm x)), R y⟫_ℂ := (R.inner_map_map _ _).symm

/-- Left-hand Krein adjoint duality using `R.symm`. -/
theorem kreinInner_apply_left (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) (x y : H) :
    kreinInner (R : H →L[ℂ] H) (O x) y =
      kreinInner (R : H →L[ℂ] H) x (kreinAdjoint R.symm O y) := by
  rw [kreinInner_apply, kreinInner_apply, kreinAdjoint_apply, LinearIsometryEquiv.symm_symm]
  calc ⟪O x, R y⟫_ℂ = ⟪x, star O (R y)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪x, R (R.symm (star O (R y)))⟫_ℂ := by rw [R.apply_symm_apply]

/-- Uniqueness of `kreinAdjoint R O` from `kreinInner` duality. -/
theorem kreinAdjoint_eq_of_kreinInner (R : H ≃ₗᵢ[ℂ] H) {O K : H →L[ℂ] H}
    (h : ∀ x y : H, kreinInner (R : H →L[ℂ] H) x (O y) = kreinInner (R : H →L[ℂ] H) (K x) y) :
    kreinAdjoint R O = K := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun z ↦ ?_
  have hz := h x (R.symm z)
  rwa [kreinInner_apply_right, kreinInner_unitary_symm_right, kreinInner_unitary_symm_right] at hz

/-- `kreinAdjoint R 1 = 1`. -/
@[simp] theorem kreinAdjoint_one (R : H ≃ₗᵢ[ℂ] H) : kreinAdjoint R 1 = 1 := by
  simp [kreinAdjoint_def]

/-- Additivity of `kreinAdjoint R`. -/
@[simp] theorem kreinAdjoint_add (R : H ≃ₗᵢ[ℂ] H) (O₁ O₂ : H →L[ℂ] H) :
    kreinAdjoint R (O₁ + O₂) = kreinAdjoint R O₁ + kreinAdjoint R O₂ := by simp [kreinAdjoint_def]

/-- Conjugate-linear scaling `kreinAdjoint R (c • O) = starRingEnd ℂ c • kreinAdjoint R O`. -/
@[simp] theorem kreinAdjoint_smul (R : H ≃ₗᵢ[ℂ] H) (c : ℂ) (O : H →L[ℂ] H) :
    kreinAdjoint R (c • O) = starRingEnd ℂ c • kreinAdjoint R O := by simp [kreinAdjoint_def]

/-- Anti-multiplicativity `kreinAdjoint R (O₁ * O₂) = kreinAdjoint R O₂ * kreinAdjoint R O₁`. -/
@[simp] theorem kreinAdjoint_mul (R : H ≃ₗᵢ[ℂ] H) (O₁ O₂ : H →L[ℂ] H) :
    kreinAdjoint R (O₁ * O₂) = kreinAdjoint R O₂ * kreinAdjoint R O₁ := by simp [kreinAdjoint_def]

/-- `kreinAdjoint R (star O) = innerTwist R O`. -/
@[simp] theorem kreinAdjoint_star (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    kreinAdjoint R (star O) = innerTwist R O := by simp [kreinAdjoint_eq_innerTwist_star]

/-- `star (kreinAdjoint R O) = innerTwist R O`. -/
@[simp] theorem star_kreinAdjoint (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    star (kreinAdjoint R O) = innerTwist R O := by rw [kreinAdjoint_def, star_star]

/-- **Involutivity of Krein adjoint**: when `IsSelfAdjoint (R : H →L[ℂ] H)`,
`kreinAdjoint R (kreinAdjoint R O) = O`. -/
theorem kreinAdjoint_kreinAdjoint_of_isSelfAdjoint {R : H ≃ₗᵢ[ℂ] H}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H)) (O : H →L[ℂ] H) :
    kreinAdjoint R (kreinAdjoint R O) = O := by
  rw [kreinAdjoint_eq_innerTwist_star, star_kreinAdjoint,
    innerTwist_innerTwist_of_isSelfAdjoint hR]

/-- Involutivity under scalar square `R * R = c • 1` (`c ≠ 0`). -/
theorem kreinAdjoint_kreinAdjoint_of_mul_self_eq_smul {R : H ≃ₗᵢ[ℂ] H} {c : ℂ} (hc : c ≠ 0)
    (hR : (R : H →L[ℂ] H) * (R : H →L[ℂ] H) = c • 1) (O : H →L[ℂ] H) :
    kreinAdjoint R (kreinAdjoint R O) = O := by
  rw [kreinAdjoint_eq_innerTwist_star, star_kreinAdjoint,
    innerTwist_innerTwist_of_mul_self_eq_smul hc hR]

/-- A bounded operator `O : H →L[ℂ] H` is **Krein self-adjoint** if `kreinAdjoint R O = O`. -/
def IsKreinSelfAdjoint (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) : Prop := kreinAdjoint R O = O

/-- Definitional formula for `IsKreinSelfAdjoint R O`. -/
theorem isKreinSelfAdjoint_def (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    IsKreinSelfAdjoint R O = (kreinAdjoint R O = O) := by rfl

/-- Characterization `IsKreinSelfAdjoint R O ↔ kreinAdjoint R O = O`. -/
@[simp, grind =] theorem isKreinSelfAdjoint_iff (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    IsKreinSelfAdjoint R O ↔ kreinAdjoint R O = O := Iff.rfl

/-- A bounded operator `O` is Krein self-adjoint iff it is symmetric for `kreinInner R`. -/
theorem isKreinSelfAdjoint_iff_kreinInner (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    IsKreinSelfAdjoint R O ↔
      ∀ x y : H, kreinInner (R : H →L[ℂ] H) (O x) y = kreinInner (R : H →L[ℂ] H) x (O y) :=
  ⟨fun hO x y ↦ by rw [kreinInner_apply_right, (isKreinSelfAdjoint_iff R O).mp hO],
    fun h ↦ kreinAdjoint_eq_of_kreinInner R fun x y ↦ (h x y).symm⟩

/-- A Hilbert self-adjoint operator commuting with `R` is Krein self-adjoint. -/
theorem isKreinSelfAdjoint_of_isSelfAdjoint_of_commute {R : H ≃ₗᵢ[ℂ] H} {O : H →L[ℂ] H}
    (hO : IsSelfAdjoint O) (hcomm : Commute (R : H →L[ℂ] H) O) : IsKreinSelfAdjoint R O := by
  rw [isKreinSelfAdjoint_iff, kreinAdjoint_eq_innerTwist_star, hO.star_eq]
  exact (innerTwist_eq_self_iff_commute R O).mpr hcomm

/-- **Twisted unitary gauge covariance (abstract bounded form)**: when `IsSelfAdjoint R`,
conjugating `O` by `(innerTwist R U, star U)` preserves `IsKreinSelfAdjoint R`. -/
theorem isKreinSelfAdjoint_conj_innerTwist {R : H ≃ₗᵢ[ℂ] H}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H)) {O : H →L[ℂ] H} (hO : IsKreinSelfAdjoint R O)
    (U : H →L[ℂ] H) : IsKreinSelfAdjoint R (innerTwist R U * O * star U) := by
  rw [isKreinSelfAdjoint_iff, kreinAdjoint_mul, kreinAdjoint_mul, kreinAdjoint_star,
    (isKreinSelfAdjoint_iff R O).mp hO, kreinAdjoint_def,
    innerTwist_innerTwist_of_isSelfAdjoint hR, mul_assoc]

/-- An unbounded operator `D : H →ₗ.[ℂ] H` is **Krein self-adjoint** with respect to
`R : H ≃ₗᵢ[ℂ] H` if `LinearPMap.unitaryConj R D.adjoint = D`. -/
def IsKreinSelfAdjointDirac (R : H ≃ₗᵢ[ℂ] H) (D : H →ₗ.[ℂ] H) : Prop :=
  LinearPMap.unitaryConj R D.adjoint = D

/-- Definitional formula for `IsKreinSelfAdjointDirac R D`. -/
theorem isKreinSelfAdjointDirac_def (R : H ≃ₗᵢ[ℂ] H) (D : H →ₗ.[ℂ] H) :
    IsKreinSelfAdjointDirac R D = (LinearPMap.unitaryConj R D.adjoint = D) := by rfl

/-- Characterization `IsKreinSelfAdjointDirac R D ↔ LinearPMap.unitaryConj R D.adjoint = D`. -/
@[simp, grind =] theorem isKreinSelfAdjointDirac_iff (R : H ≃ₗᵢ[ℂ] H) (D : H →ₗ.[ℂ] H) :
    IsKreinSelfAdjointDirac R D ↔ LinearPMap.unitaryConj R D.adjoint = D := Iff.rfl

/-- Every Krein self-adjoint unbounded operator `D` has dense domain in `H`. -/
theorem IsKreinSelfAdjointDirac.dense_domain {R : H ≃ₗᵢ[ℂ] H} {D : H →ₗ.[ℂ] H}
    (hD : IsKreinSelfAdjointDirac R D) : Dense (D.domain : Set H) := by
  have heq := (isKreinSelfAdjointDirac_iff R D).mp hD
  by_contra hnd
  have hD0 : ∀ x : D.domain, D x = 0 := fun x ↦ by
    have hx' : x.1 ∈ (LinearPMap.unitaryConj R D.adjoint).domain := by rw [heq]; exact x.2
    rw [LinearPMap.congr_fun heq.symm x.2 hx', LinearPMap.unitaryConj_apply,
      LinearPMap.adjoint_apply_of_not_dense hnd, map_zero]
  have htop : D.adjoint.domain = ⊤ := Submodule.eq_top_iff'.mpr fun y ↦ by
    rw [LinearPMap.mem_adjoint_domain_iff,
      show (innerₛₗ ℂ y).comp D.toFun = 0 by ext x; change ⟪y, D x⟫_ℂ = 0; simp [hD0 x]]
    exact continuous_zero
  exact hnd (by
    rw [show D.domain = ⊤ from Submodule.eq_top_iff'.mpr fun x ↦ by
      rw [← heq, LinearPMap.mem_unitaryConj_domain_iff, htop]; trivial]
    exact dense_univ)

/-- Any Krein self-adjoint unbounded operator is symmetric for `kreinInner R` on `D.domain`. -/
theorem IsKreinSelfAdjointDirac.kreinInner_eq {R : H ≃ₗᵢ[ℂ] H} {D : H →ₗ.[ℂ] H}
    (hD : IsKreinSelfAdjointDirac R D) (x y : D.domain) :
    kreinInner (R : H →L[ℂ] H) (D x) y = kreinInner (R : H →L[ℂ] H) x (D y) := by
  have heq : LinearPMap.unitaryConj R D.adjoint = D := (isKreinSelfAdjointDirac_iff R D).mp hD
  have hx0 : (x : H) ∈ (LinearPMap.unitaryConj R D.adjoint).domain := by rw [heq]; exact x.2
  have hDx : D x = R (D.adjoint ⟨R.symm (x : H),
      (LinearPMap.mem_unitaryConj_domain_iff).mp hx0⟩) :=
    (LinearPMap.congr_fun heq.symm x.2 hx0).trans (LinearPMap.unitaryConj_apply R D.adjoint _)
  rw [kreinInner_apply, kreinInner_apply, hDx]
  calc ⟪R (D.adjoint ⟨R.symm (x : H), _⟩), R (y : H)⟫_ℂ
      = ⟪D.adjoint ⟨R.symm (x : H), _⟩, (y : H)⟫_ℂ := R.inner_map_map _ _
    _ = ⟪R.symm (x : H), D y⟫_ℂ := LinearPMap.adjoint_isFormalAdjoint hD.dense_domain _ y
    _ = ⟪(x : H), R (D y)⟫_ℂ := by
        rw [← R.inner_map_map (R.symm (x : H)) (D y), R.apply_symm_apply]

/-- For bounded `O : H →L[ℂ] H` on domain `⊤`, `IsKreinSelfAdjointDirac` reduces to
`IsKreinSelfAdjoint`. -/
theorem isKreinSelfAdjointDirac_toPMap_top_iff (R : H ≃ₗᵢ[ℂ] H) (O : H →L[ℂ] H) :
    IsKreinSelfAdjointDirac R ((O : H →ₗ[ℂ] H).toPMap ⊤) ↔ IsKreinSelfAdjoint R O := by
  rw [isKreinSelfAdjointDirac_iff, isKreinSelfAdjoint_iff,
    show ((O : H →ₗ[ℂ] H).toPMap ⊤).adjoint = (((star O : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense O dense_univ]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h ↦ LinearPMap.ext
    (by ext x; rw [LinearPMap.mem_unitaryConj_domain_iff]; simp) fun x _ _ ↦ by
      rw [LinearPMap.unitaryConj_apply]; change R (star O (R.symm x)) = O x
      rw [← kreinAdjoint_apply, h]⟩
  have hx' : x ∈
      (LinearPMap.unitaryConj R (((star O : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤)).domain :=
    (LinearPMap.mem_unitaryConj_domain_iff).mpr Submodule.mem_top
  simpa [LinearPMap.unitaryConj_apply] using LinearPMap.congr_fun h hx' Submodule.mem_top

/-- When `IsSelfAdjoint (R : H →L[ℂ] H)`, `IsKreinSelfAdjointDirac R D` is equivalent to
Hilbert self-adjointness of `R ∘ D`. -/
theorem isKreinSelfAdjointDirac_iff_isSelfAdjoint_comp {R : H ≃ₗᵢ[ℂ] H}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H)) (D : H →ₗ.[ℂ] H) :
    IsKreinSelfAdjointDirac R D ↔
      IsSelfAdjoint (((R : H →L[ℂ] H) : H →ₗ[ℂ] H).compPMap D) := by
  have hsymm : R.symm = R := (isSelfAdjoint_coe_iff_symm_eq R).mp hR
  set RD : H →ₗ.[ℂ] H := ((R : H →L[ℂ] H) : H →ₗ[ℂ] H).compPMap D
  have hR_sym : ∀ u v : H, ⟪R u, v⟫_ℂ = ⟪u, R v⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR
  refine ⟨fun hD ↦ ?_, fun hRD ↦ ?_⟩
  · have hdRD : Dense (RD.domain : Set H) := hD.dense_domain
    have hform : RD.IsFormalAdjoint RD := fun x y ↦ by
      have hk := hD.kreinInner_eq x y; simp only [kreinInner_apply] at hk
      exact (hR_sym (D x) (y : H)).trans hk
    have hle : RD ≤ RD.adjoint := hform.le_adjoint hdRD
    have hdom_le : RD.adjoint.domain ≤ RD.domain := fun y hy ↦ by
      have hmem : R.symm y ∈ D.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists _
        ⟨RD.adjoint ⟨y, hy⟩, fun x ↦ by
          have h1 := LinearPMap.adjoint_isFormalAdjoint hdRD ⟨y, hy⟩ x
          change ⟪RD.adjoint ⟨y, hy⟩, (x : H)⟫_ℂ = ⟪y, R (D x)⟫_ℂ at h1
          rw [h1, ← hR_sym y (D x)]; change ⟪R y, D x⟫_ℂ = ⟪R.symm y, D x⟫_ℂ; rw [hsymm]⟩
      change y ∈ D.domain
      rw [← (isKreinSelfAdjointDirac_iff R D).mp hD]
      exact (LinearPMap.mem_unitaryConj_domain_iff).mpr hmem
    rw [LinearPMap.isSelfAdjoint_def]
    exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom_le)).symm
  · have hd : Dense (D.domain : Set H) := hRD.dense_domain
    have hadj_dom (y : H) : R.symm y ∈ D.adjoint.domain ↔ y ∈ D.domain := by
      rw [LinearPMap.mem_adjoint_domain_iff,
        show y ∈ D.domain ↔ y ∈ RD.adjoint.domain by
          rw [LinearPMap.isSelfAdjoint_def.mp hRD]; rfl,
        LinearPMap.mem_adjoint_domain_iff,
        show (innerₛₗ ℂ (R.symm y)).comp D.toFun = (innerₛₗ ℂ y).comp RD.toFun by
          ext x; change ⟪R.symm y, D x⟫_ℂ = ⟪y, R (D x)⟫_ℂ; rw [hsymm, hR_sym]]
      rfl
    refine LinearPMap.ext
      (by ext y; rw [LinearPMap.mem_unitaryConj_domain_iff]; exact hadj_dom y) fun y hy1 hy2 ↦ ?_
    have hval : D.adjoint ⟨R.symm y, (LinearPMap.mem_unitaryConj_domain_iff).mp hy1⟩ =
        R (D ⟨y, hy2⟩) := LinearPMap.adjoint_apply_eq hd _ fun x ↦ by
      change ⟪R (D ⟨y, hy2⟩), (x : H)⟫_ℂ = ⟪R.symm y, D x⟫_ℂ
      rw [hsymm]; exact (hRD.isFormalAdjoint ⟨y, hy2⟩ x).trans (hR_sym y (D x)).symm
    rw [LinearPMap.unitaryConj_apply, hval, apply_apply_of_isSelfAdjoint hR]

/-- A Hilbert self-adjoint `D` preserved and commuted with by `R` is Krein self-adjoint. -/
theorem isKreinSelfAdjointDirac_of_isSelfAdjoint_of_commute {R : H ≃ₗᵢ[ℂ] H}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H)) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hdom : ∀ x : D.domain, R x ∈ D.domain)
    (hcomm : ∀ x : D.domain, D ⟨R x, hdom x⟩ = R (D x)) : IsKreinSelfAdjointDirac R D := by
  have hsymm : R.symm = R := (isSelfAdjoint_coe_iff_symm_eq R).mp hR
  rw [isKreinSelfAdjointDirac_iff, LinearPMap.isSelfAdjoint_def.mp hD]
  refine LinearPMap.ext (by
    ext y; rw [LinearPMap.mem_unitaryConj_domain_iff, hsymm]
    exact ⟨fun hy ↦ by have h2 := hdom ⟨R y, hy⟩; rwa [apply_apply_of_isSelfAdjoint hR] at h2,
      fun hy ↦ hdom ⟨y, hy⟩⟩) fun y hy1 hy2 ↦ ?_
  rw [LinearPMap.unitaryConj_apply]
  have hyR : R.symm y ∈ D.domain := (LinearPMap.mem_unitaryConj_domain_iff).mp hy1
  have hceq := hcomm ⟨R.symm y, hyR⟩
  rw [show (⟨R (R.symm y), hdom ⟨R.symm y, hyR⟩⟩ : D.domain) = ⟨y, hy2⟩ from
    Subtype.ext (R.apply_symm_apply y)] at hceq
  rw [← hceq]

/-- The **twisted unitary conjugation** `(R U R⁻¹) ∘ D ∘ U⁻¹` of an unbounded operator `D`. -/
def twistConjugateDirac (R U : H ≃ₗᵢ[ℂ] H) (D : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  ((innerTwist R (U : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H).compPMap
    { domain := D.domain.comap U.symm.toLinearMap
      toFun := D.toFun.comp
        ((U.symm.toLinearMap.comp (D.domain.comap U.symm.toLinearMap).subtype).codRestrict
          D.domain fun x ↦ x.property) }

/-- Domain membership characterization for `twistConjugateDirac R U D`. -/
@[simp, grind =] theorem mem_twistConjugateDirac_domain_iff (R U : H ≃ₗᵢ[ℂ] H) (D : H →ₗ.[ℂ] H)
    {x : H} : x ∈ (twistConjugateDirac R U D).domain ↔ U.symm x ∈ D.domain := Iff.rfl

/-- Evaluation formula for `twistConjugateDirac R U D`. -/
@[simp, grind =] theorem twistConjugateDirac_apply (R U : H ≃ₗᵢ[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x : (twistConjugateDirac R U D).domain) :
    twistConjugateDirac R U D x =
      R (U (R.symm (D ⟨U.symm (x : H),
        (mem_twistConjugateDirac_domain_iff R U D).mp x.2⟩))) := by rfl

/-- **Unbounded twisted unitary gauge covariance**: when `IsSelfAdjoint (R : H →L[ℂ] H)`,
`twistConjugateDirac R U` preserves `IsKreinSelfAdjointDirac R`. -/
theorem isKreinSelfAdjointDirac_twistConjugateDirac {R : H ≃ₗᵢ[ℂ] H}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H)) (U : H ≃ₗᵢ[ℂ] H) {D : H →ₗ.[ℂ] H}
    (hD : IsKreinSelfAdjointDirac R D) :
    IsKreinSelfAdjointDirac R (twistConjugateDirac R U D) := by
  rw [isKreinSelfAdjointDirac_iff_isSelfAdjoint_comp hR] at hD ⊢
  have hs : R.symm = R := (isSelfAdjoint_coe_iff_symm_eq R).mp hR
  have heq : ((R : H →L[ℂ] H) : H →ₗ[ℂ] H).compPMap (twistConjugateDirac R U D) =
      LinearPMap.unitaryConj U (((R : H →L[ℂ] H) : H →ₗ[ℂ] H).compPMap D) := by
    refine LinearPMap.ext (by ext x; rw [LinearPMap.mem_unitaryConj_domain_iff]; rfl)
      fun x hx1 hx2 ↦ ?_
    change R (twistConjugateDirac R U D ⟨x, hx1⟩) =
      LinearPMap.unitaryConj U (((R : H →L[ℂ] H) : H →ₗ[ℂ] H).compPMap D) ⟨x, hx2⟩
    rw [twistConjugateDirac_apply, LinearPMap.unitaryConj_apply]
    change R (R (U (R.symm (D ⟨U.symm x, hx1⟩)))) = U (R (D ⟨U.symm x, hx1⟩))
    rw [apply_apply_of_isSelfAdjoint hR, hs]
  rw [heq]; exact LinearPMap.isSelfAdjoint_unitaryConj hD

end InnerTwistAndKreinAdjoint

section WeakTwistedRealStructureCompatibility
section StarAlg
variable {𝕜 A H : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Module 𝕜 (H →L[ℂ] H)]
  {T : TwistedSpectralTriple 𝕜 A H} {ε ε' : ℤ}

private theorem conj_symm_symm_apply (R_real : T.WeakTwistedRealStructure ε ε')
    {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x)) (x : H) :
    R_real.conj.symm (R.symm x) = s • R.symm (R_real.conj.symm x) := by
  apply R_real.conj.injective; apply R.injective
  rw [R_real.conj.apply_symm_apply, R.apply_symm_apply, map_zsmul, map_zsmul, hs.2, smul_smul,
    ← sq, hs.1, one_smul, R.apply_symm_apply, R_real.conj.apply_symm_apply]

/-- Under a unitary `R` implementing `T.twist` and (anti)commuting with `R_real.conj`,
`innerTwist R` maps `R_real.oppRep b` to `R_real.oppTwistRep b`. -/
theorem innerTwist_oppRep (R_real : T.WeakTwistedRealStructure ε ε') {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x)) (b : A) :
    innerTwist R (R_real.oppRep b) = R_real.oppTwistRep b := by
  ext x
  rw [innerTwist_apply, R_real.oppRep_apply, conj_symm_symm_apply R_real hs, map_zsmul,
    map_zsmul, map_zsmul, hs.2, smul_smul, ← sq, hs.1, one_smul, ← innerTwist_apply, himpl,
    map_star, R_real.oppTwistRep_apply]

/-- Compatibility with `adUnitary`:
`innerTwist R (R_real.adUnitary u) = R_real.twistAdUnitary u`. -/
theorem innerTwist_adUnitary (R_real : T.WeakTwistedRealStructure ε ε') {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x)) (u : A) :
    innerTwist R (R_real.adUnitary u) = R_real.twistAdUnitary u := by
  rw [R_real.adUnitary_def, innerTwist_mul, himpl, innerTwist_oppRep R_real himpl hs,
    ← R_real.twistAdUnitary_eq_rep_mul_oppTwistRep]
end StarAlg

section InvolutiveStarAlg
variable {𝕜 A H : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
  [InvolutiveStar A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Module 𝕜 (H →L[ℂ] H)] {T : TwistedSpectralTriple 𝕜 A H} {ε ε' : ℤ}

/-- Krein adjoint of `Ad(u^*)`:
`kreinAdjoint R (R_real.adUnitary (star u)) = R_real.twistAdUnitary u`. -/
theorem kreinAdjoint_adUnitary_star (R_real : T.WeakTwistedRealStructure ε ε')
    {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x)) (u : A) :
    kreinAdjoint R (R_real.adUnitary (star u)) = R_real.twistAdUnitary u := by
  rw [kreinAdjoint_eq_innerTwist_star, R_real.star_adUnitary, star_star,
    innerTwist_adUnitary R_real himpl hs]

/-- Unitary `LinearIsometryEquiv` induced by `R_real.adUnitary u` when `u` is unitary. -/
def adUnitaryEquiv (R_real : T.WeakTwistedRealStructure ε ε') {u : A}
    (hu1 : T.rep u * T.rep (star u) = 1) (hu2 : T.rep (star u) * T.rep u = 1) : H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ⟨R_real.adUnitary u, by
    rw [Unitary.mem_iff, R_real.star_adUnitary]
    exact ⟨R_real.star_mul_adUnitary hu2, R_real.adUnitary_mul_star hu1⟩⟩

/-- Coercion of `adUnitaryEquiv R_real hu1 hu2` to `H →L[ℂ] H`. -/
@[simp, grind =] theorem coe_adUnitaryEquiv (R_real : T.WeakTwistedRealStructure ε ε') {u : A}
    (hu1 : T.rep u * T.rep (star u) = 1) (hu2 : T.rep (star u) * T.rep u = 1) :
    (adUnitaryEquiv R_real hu1 hu2 : H →L[ℂ] H) = R_real.adUnitary u := by rfl

/-- Coercion of `(adUnitaryEquiv R_real hu1 hu2).symm` to `H →L[ℂ] H`. -/
theorem coe_adUnitaryEquiv_symm (R_real : T.WeakTwistedRealStructure ε ε')
    {u : A} (hu1 : T.rep u * T.rep (star u) = 1) (hu2 : T.rep (star u) * T.rep u = 1) :
    ((adUnitaryEquiv R_real hu1 hu2).symm : H →L[ℂ] H) = R_real.adUnitary (star u) := by
  rw [← LinearIsometryEquiv.star_eq_symm, coe_adUnitaryEquiv, R_real.star_adUnitary]

/-- Invariance of `kreinInner R` under `(R_real.twistAdUnitary u, R_real.adUnitary u)`. -/
theorem kreinInner_twistAdUnitary_adUnitary (R_real : T.WeakTwistedRealStructure ε ε')
    {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    {u : A} (hu2 : T.rep (star u) * T.rep u = 1) (x y : H) :
    kreinInner (R : H →L[ℂ] H) (R_real.twistAdUnitary u x) (R_real.adUnitary u y) =
      kreinInner (R : H →L[ℂ] H) x y := by
  rw [kreinInner_apply, ← innerTwist_adUnitary R_real himpl hs, innerTwist_apply]
  calc ⟪R (R_real.adUnitary u (R.symm x)), (R : H →L[ℂ] H) (R_real.adUnitary u y)⟫_ℂ
      = ⟪R_real.adUnitary u (R.symm x), R_real.adUnitary u y⟫_ℂ := R.inner_map_map _ _
    _ = ⟪star (R_real.adUnitary u) (R_real.adUnitary u (R.symm x)), y⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪R.symm x, y⟫_ℂ := by
        rw [← mul_apply_eq_comp, R_real.star_adUnitary,
          R_real.star_mul_adUnitary hu2, one_apply_eq_self]
    _ = ⟪x, R y⟫_ℂ := by rw [← R.inner_map_map (R.symm x) y, R.apply_symm_apply]

/-- **Twisted gauge covariance of bounded Krein self-adjointness**: when
`IsSelfAdjoint (R : H →L[ℂ] H)`, `IsKreinSelfAdjoint R O` is preserved by
`O ↦ R_real.twistAdUnitary u * O * R_real.adUnitary (star u)`. -/
theorem isKreinSelfAdjoint_conj_twistAdUnitary (R_real : T.WeakTwistedRealStructure ε ε')
    {R : H ≃ₗᵢ[ℂ] H} {s : ℤ} (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    {O : H →L[ℂ] H} (hO : IsKreinSelfAdjoint R O) (u : A) :
    IsKreinSelfAdjoint R (R_real.twistAdUnitary u * O * R_real.adUnitary (star u)) := by
  rw [← innerTwist_adUnitary R_real himpl hs u, ← R_real.star_adUnitary u]
  exact isKreinSelfAdjoint_conj_innerTwist hR hO (R_real.adUnitary u)

/-- **Twisted gauge covariance of unbounded Krein self-adjoint Dirac operators**. -/
theorem isKreinSelfAdjointDirac_twistGaugeDirac (R_real : T.WeakTwistedRealStructure ε ε')
    {R : H ≃ₗᵢ[ℂ] H} (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    {u : A} (hu1 : T.rep u * T.rep (star u) = 1) (hu2 : T.rep (star u) * T.rep u = 1)
    {D : H →ₗ.[ℂ] H} (hD : IsKreinSelfAdjointDirac R D) :
    IsKreinSelfAdjointDirac R (twistConjugateDirac R (adUnitaryEquiv R_real hu1 hu2) D) :=
  isKreinSelfAdjointDirac_twistConjugateDirac hR (adUnitaryEquiv R_real hu1 hu2) hD

/-- Explicit evaluation of `twistConjugateDirac R (adUnitaryEquiv R_real hu1 hu2) D` as
`R_real.twistAdUnitary u (D (R_real.adUnitary (star u) x))`. -/
theorem twistGaugeDirac_apply (R_real : T.WeakTwistedRealStructure ε ε')
    {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    {u : A} (hu1 : T.rep u * T.rep (star u) = 1) (hu2 : T.rep (star u) * T.rep u = 1)
    {D : H →ₗ.[ℂ] H} (x : (twistConjugateDirac R (adUnitaryEquiv R_real hu1 hu2) D).domain)
    (hx : R_real.adUnitary (star u) (x : H) ∈ D.domain) :
    twistConjugateDirac R (adUnitaryEquiv R_real hu1 hu2) D x =
      R_real.twistAdUnitary u (D ⟨R_real.adUnitary (star u) (x : H), hx⟩) := by
  have hsub : (⟨(adUnitaryEquiv R_real hu1 hu2).symm (x : H),
      (mem_twistConjugateDirac_domain_iff R _ D).mp x.2⟩ : D.domain) =
      ⟨R_real.adUnitary (star u) (x : H), hx⟩ := Subtype.ext
    (congrArg (fun L : H →L[ℂ] H ↦ L (x : H)) (coe_adUnitaryEquiv_symm R_real hu1 hu2))
  rw [twistConjugateDirac_apply, hsub]
  change R ((adUnitaryEquiv R_real hu1 hu2 : H →L[ℂ] H) (R.symm _)) = _
  rw [coe_adUnitaryEquiv, ← innerTwist_apply, innerTwist_adUnitary R_real himpl hs]

/-- **Pointwise Krein symmetry preservation on `D.domain`**: if `D` is `kreinInner R`-symmetric
on `D.domain` and `R_real.adUnitary (star u)` preserves `D.domain`, then
`x ↦ R_real.twistAdUnitary u (D (R_real.adUnitary (star u) x))` is `kreinInner R`-symmetric. -/
theorem kreinInner_twistAdUnitary_dirac_adUnitary_star (R_real : T.WeakTwistedRealStructure ε ε')
    {R : H ≃ₗᵢ[ℂ] H} {s : ℤ} (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x)) {D : H →ₗ.[ℂ] H}
    (hD : ∀ x y : D.domain,
      kreinInner (R : H →L[ℂ] H) (D x) y = kreinInner (R : H →L[ℂ] H) x (D y))
    (u : A) (hdom : ∀ x : D.domain, R_real.adUnitary (star u) x ∈ D.domain) (x y : D.domain) :
    kreinInner (R : H →L[ℂ] H)
        (R_real.twistAdUnitary u (D ⟨R_real.adUnitary (star u) x, hdom x⟩)) (y : H) =
      kreinInner (R : H →L[ℂ] H) (x : H)
        (R_real.twistAdUnitary u (D ⟨R_real.adUnitary (star u) y, hdom y⟩)) := by
  have hsymm : R.symm = R := (isSelfAdjoint_coe_iff_symm_eq R).mp hR
  have hL : R_real.twistAdUnitary (star u) (R (y : H)) = R (R_real.adUnitary (star u) y) := by
    rw [← innerTwist_adUnitary R_real himpl hs (star u), innerTwist_apply, hsymm,
      apply_apply_of_isSelfAdjoint hR]
  have hR' : R_real.adUnitary u (R (D ⟨R_real.adUnitary (star u) y, hdom y⟩)) =
      R (R_real.twistAdUnitary u (D ⟨R_real.adUnitary (star u) y, hdom y⟩)) := by
    rw [← innerTwist_adUnitary R_real himpl hs u, innerTwist_apply, hsymm,
      apply_apply_of_isSelfAdjoint hR]
  rw [kreinInner_apply, kreinInner_apply]
  calc ⟪R_real.twistAdUnitary u (D ⟨R_real.adUnitary (star u) x, hdom x⟩), R (y : H)⟫_ℂ
      = ⟪D ⟨R_real.adUnitary (star u) x, hdom x⟩,
          star (R_real.twistAdUnitary u) (R (y : H))⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪D ⟨R_real.adUnitary (star u) x, hdom x⟩, R (R_real.adUnitary (star u) y)⟫_ℂ := by
        rw [R_real.star_twistAdUnitary, hL]
    _ = ⟪R_real.adUnitary (star u) x, R (D ⟨R_real.adUnitary (star u) y, hdom y⟩)⟫_ℂ := by
        simpa [kreinInner_apply] using
          hD ⟨R_real.adUnitary (star u) x, hdom x⟩ ⟨R_real.adUnitary (star u) y, hdom y⟩
    _ = ⟪(x : H),
          star (R_real.adUnitary (star u)) (R (D ⟨R_real.adUnitary (star u) y, hdom y⟩))⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪(x : H), R (R_real.twistAdUnitary u (D ⟨R_real.adUnitary (star u) y, hdom y⟩))⟫_ℂ := by
        rw [R_real.star_adUnitary, star_star, hR']

/-- Specialization of `kreinInner_twistAdUnitary_dirac_adUnitary_star` to `T.dirac`. -/
theorem kreinInner_twistAdUnitary_T_dirac (R_real : T.WeakTwistedRealStructure ε ε')
    {R : H ≃ₗᵢ[ℂ] H} {s : ℤ} (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    (hRdom : ∀ x : T.dirac.domain, R x ∈ T.dirac.domain)
    (hRcomm : ∀ x : T.dirac.domain, T.dirac ⟨R x, hRdom x⟩ = R (T.dirac x))
    (u : A) (x y : T.dirac.domain) :
    kreinInner (R : H →L[ℂ] H) (R_real.twistAdUnitary u
        (T.dirac ⟨R_real.adUnitary (star u) x, R_real.adUnitary_mem_domain (star u) x⟩)) (y : H) =
      kreinInner (R : H →L[ℂ] H) (x : H) (R_real.twistAdUnitary u
        (T.dirac ⟨R_real.adUnitary (star u) y, R_real.adUnitary_mem_domain (star u) y⟩)) :=
  kreinInner_twistAdUnitary_dirac_adUnitary_star R_real hR himpl hs
    (isKreinSelfAdjointDirac_of_isSelfAdjoint_of_commute hR T.isSelfAdjoint_dirac hRdom
      hRcomm).kreinInner_eq u (R_real.adUnitary_mem_domain (star u)) x y
end InvolutiveStarAlg
end WeakTwistedRealStructureCompatibility

section SharpnessWitnesses
open TauCeti

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private def toE2CLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] E2 →L[ℂ] E2 := Matrix.toEuclideanCLM

private def sigmaXCLM : E2 →L[ℂ] E2 := toE2CLM (pauli ![1, 0, 0])

private theorem sigmaXCLM_apply (v : E2) (i : Fin 2) : (sigmaXCLM v) i = v (1 - i) := by
  change (toE2CLM (pauli ![1, 0, 0]) v).ofLp i = _; rw [toE2CLM, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauli_apply]

private theorem isSelfAdjoint_sigmaXCLM : IsSelfAdjoint sigmaXCLM :=
  IsSelfAdjoint.map toE2CLM (isHermitian_pauli ![1, 0, 0])

private theorem sigmaXCLM_sq : sigmaXCLM * sigmaXCLM = 1 := by
  rw [sigmaXCLM, ← map_mul, pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

private def sigmaXEquiv : E2 ≃ₗᵢ[ℂ] E2 := Unitary.linearIsometryEquiv ⟨sigmaXCLM, by
  rw [Unitary.mem_iff, isSelfAdjoint_sigmaXCLM.star_eq, sigmaXCLM_sq]; exact ⟨rfl, rfl⟩⟩

private theorem sigmaXEquiv_apply (v : E2) (i : Fin 2) : sigmaXEquiv v i = v (1 - i) :=
  sigmaXCLM_apply v i

private theorem sigmaXEquiv_symm_apply (v : E2) (i : Fin 2) :
    sigmaXEquiv.symm v i = v (1 - i) := by
  have hs : (sigmaXEquiv.symm : E2 →L[ℂ] E2) = sigmaXCLM := by
    rw [← LinearIsometryEquiv.star_eq_symm]; exact isSelfAdjoint_sigmaXCLM.star_eq
  exact (congrArg (fun L : E2 →L[ℂ] E2 ↦ L v i) hs).trans (sigmaXCLM_apply v i)

private def diagPairCLM (p : ℂ × ℂ) : E2 →L[ℂ] E2 := toE2CLM !![p.1, 0; 0, p.2]

private theorem diagPairCLM_apply (p : ℂ × ℂ) (v : E2) (i : Fin 2) :
    (diagPairCLM p v) i = if i = 0 then p.1 * v 0 else p.2 * v 1 := by
  change (toE2CLM !![p.1, 0; 0, p.2] v).ofLp i = _; rw [toE2CLM, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem star_diagPairCLM (p : ℂ × ℂ) : star (diagPairCLM p) = diagPairCLM (star p) := by
  rw [diagPairCLM, diagPairCLM, ← map_star]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

private def witnessPairRep : (ℂ × ℂ) →⋆ₙₐ[ℂ] E2 →L[ℂ] E2 where
  toFun := diagPairCLM
  map_smul' _ _ := by ext v i; fin_cases i <;> simp [diagPairCLM_apply, mul_assoc]
  map_zero' := by ext v i; fin_cases i <;> simp [diagPairCLM_apply]
  map_add' _ _ := by ext v i; fin_cases i <;> simp [diagPairCLM_apply, add_mul]
  map_mul' _ _ := by ext v i; fin_cases i <;> simp [diagPairCLM_apply, mul_assoc]
  map_star' p := (star_diagPairCLM p).symm

private def witnessFlipEquiv : (ℂ × ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ) where
  toFun := Prod.swap; invFun := Prod.swap; left_inv := Prod.swap_swap
  right_inv := Prod.swap_swap; map_mul' _ _ := rfl; map_add' _ _ := rfl
  map_star' _ := rfl; map_smul' _ _ := rfl

private def witnessSwapConj : E2 ≃ₗᵢ⋆[ℂ] E2 where
  toFun v := WithLp.toLp 2 ![starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)]
  invFun v := WithLp.toLp 2 ![starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  norm_map' v := by simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; congr 1; simp [add_comm]

private theorem witnessSwapConj_apply (v : E2) (i : Fin 2) :
    witnessSwapConj v i = starRingEnd ℂ (v (1 - i)) := by fin_cases i <;> rfl

private def phaseDiagEquiv : E2 ≃ₗᵢ[ℂ] E2 := Unitary.linearIsometryEquiv ⟨diagPairCLM (1, I), by
  rw [Unitary.mem_iff, star_diagPairCLM]
  constructor <;> (ext v i; fin_cases i <;> simp [diagPairCLM_apply, ← mul_assoc, I_mul_I])⟩

private theorem phaseDiagEquiv_apply (v : E2) (i : Fin 2) :
    phaseDiagEquiv v i = if i = 0 then v 0 else I * v 1 := by
  change diagPairCLM (1, I) v i = _; fin_cases i <;> simp [diagPairCLM_apply]

private theorem phaseDiagEquiv_symm_apply (v : E2) (i : Fin 2) :
    phaseDiagEquiv.symm v i = if i = 0 then v 0 else -I * v 1 := by
  change (phaseDiagEquiv.symm : E2 →L[ℂ] E2) v i = _
  rw [← LinearIsometryEquiv.star_eq_symm]; change (star (diagPairCLM (1, I)) v) i = _
  rw [star_diagPairCLM]; fin_cases i <;> simp [diagPairCLM_apply]

/-- **Witness 1 (Non-degenerate indefinite Krein inner product & gauge covariance)**:
On `EuclideanSpace ℂ (Fin 2)` with `R = σ_x = [[0, 1], [1, 0]]`, `kreinInner R` is indefinite
and non-degenerate, and on the doubled triple of `ℂ × ℂ` there exist a unitary `u` and operator
`O` with `IsKreinSelfAdjoint R O` yet `¬ IsSelfAdjoint O`, while the twisted gauge transformation
`R_real.twistAdUnitary u * 1 * R_real.adUnitary (star u)` preserves `IsKreinSelfAdjoint R` and
breaks `IsSelfAdjoint`. -/
theorem exists_kreinSelfAdjoint_not_isSelfAdjoint_gauge_fin_two :
    ∃ (T : TwistedSpectralTriple ℂ (ℂ × ℂ) (EuclideanSpace ℂ (Fin 2)))
      (R_real : T.WeakTwistedRealStructure 1 1)
      (R : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      (O : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (u : ℂ × ℂ),
      IsSelfAdjoint (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      (∃ x, 0 < (kreinInner (R : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x x).re) ∧
      (∃ x, (kreinInner (R : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x x).re < 0) ∧
      (∃ x, x ≠ 0 ∧ kreinInner (R : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) x x = 0) ∧
      (∀ a, innerTwist R (T.rep a) = T.rep (T.twist a)) ∧
      (∀ x, R (R_real.conj x) = (1 : ℤ) • R_real.conj (R x)) ∧
      T.rep u * T.rep (star u) = 1 ∧ T.rep (star u) * T.rep u = 1 ∧
      IsKreinSelfAdjoint R O ∧ ¬ IsSelfAdjoint O ∧
      IsKreinSelfAdjoint R (R_real.twistAdUnitary u *
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        R_real.adUnitary (star u)) ∧
      ¬ IsSelfAdjoint (R_real.twistAdUnitary u *
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        R_real.adUnitary (star u)) := by
  let T := TwistedSpectralTriple.ofFiniteDimensional witnessPairRep witnessFlipEquiv
    (1 : E2 →L[ℂ] E2) (IsSelfAdjoint.one _)
  let R_real : T.WeakTwistedRealStructure 1 1 :=
    { conj := witnessSwapConj, eps_sq := rfl, epsPrime_sq := rfl
      conj_conj := fun x ↦ by ext i; fin_cases i <;> simp [witnessSwapConj_apply]
      conj_mem_domain := fun _ ↦ Submodule.mem_top
      dirac_conj := fun ⟨x, _⟩ ↦ by simp only [one_zsmul]; rfl
      commute_rep_oppRep := fun a b ↦ by
        ext v i; fin_cases i <;> simp [T, witnessPairRep, diagPairCLM_apply,
          witnessSwapConj_apply, show ∀ w j, witnessSwapConj.symm w j =
            starRingEnd ℂ (w (1 - j)) from witnessSwapConj_apply, mul_left_comm] }
  let z : ℂ := ((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * I
  let u : ℂ × ℂ := (1, z)
  let O : E2 →L[ℂ] E2 := diagPairCLM (I, -I)
  let G : E2 →L[ℂ] E2 := R_real.twistAdUnitary u * (1 : E2 →L[ℂ] E2) * R_real.adUnitary (star u)
  have hzz : z * starRingEnd ℂ z = 1 := by simp [z, map_ofNat]; ring_nf; rw [I_sq]; ring
  have himpl : ∀ a : ℂ × ℂ, innerTwist sigmaXEquiv (T.rep a) = T.rep (T.twist a) := fun a ↦ by
    ext v i; fin_cases i <;> simp [T, witnessPairRep, sigmaXEquiv_apply, sigmaXEquiv_symm_apply,
      diagPairCLM_apply, witnessFlipEquiv]
  have hs : ∀ x : E2, sigmaXEquiv (R_real.conj x) = (1 : ℤ) • R_real.conj (sigmaXEquiv x) :=
    fun x ↦ by ext i; fin_cases i <;> simp [R_real, sigmaXEquiv_apply, witnessSwapConj_apply]
  have hu1 : T.rep u * T.rep (star u) = 1 := by
    ext v i; fin_cases i <;> simp [T, witnessPairRep, diagPairCLM_apply, u, ← mul_assoc, hzz]
  have hu2 : T.rep (star u) * T.rep u = 1 := by
    ext v i; fin_cases i <;> simp [T, witnessPairRep, diagPairCLM_apply, u, ← mul_assoc,
      mul_comm (starRingEnd ℂ z) z, hzz]
  have hO_krein : IsKreinSelfAdjoint sigmaXEquiv O := by
    rw [isKreinSelfAdjoint_iff]; ext v i; rw [kreinAdjoint_apply]
    change sigmaXEquiv (star O (sigmaXEquiv.symm v)) i = O v i
    rw [show star O = diagPairCLM (star (I, -I)) from star_diagPairCLM _]
    fin_cases i <;> simp [O, sigmaXEquiv_apply, sigmaXEquiv_symm_apply, diagPairCLM_apply]
  have hO_nsa : ¬ IsSelfAdjoint O := fun h ↦ by
    have hv := congrArg (fun L : E2 →L[ℂ] E2 ↦ (L (WithLp.toLp 2 ![1, 0])) 0) h.star_eq
    have hl : (star O (WithLp.toLp 2 ![1, 0])) 0 = -I := by
      rw [show star O = diagPairCLM (star (I, -I)) from star_diagPairCLM _]
      simp [diagPairCLM_apply]
    have hr : O (WithLp.toLp 2 ![1, 0]) 0 = I := by simp [O, diagPairCLM_apply]
    rw [hl, hr] at hv; have him := congrArg Complex.im hv; norm_num at him
  have hgauge_krein : IsKreinSelfAdjoint sigmaXEquiv G :=
    isKreinSelfAdjoint_conj_twistAdUnitary R_real (R := sigmaXEquiv) isSelfAdjoint_sigmaXCLM himpl
      ⟨rfl, hs⟩ (by rw [isKreinSelfAdjoint_iff, kreinAdjoint_one]) u
  have hgauge_nsa : ¬ IsSelfAdjoint G := fun h ↦ by
    let he0 : E2 := WithLp.toLp 2 ![1, 0]
    have hv := congrArg (fun L : E2 →L[ℂ] E2 ↦ (L he0) 0) h.star_eq
    have hsw : ∀ w j, witnessSwapConj.symm w j = starRingEnd ℂ (w (1 - j)) :=
      witnessSwapConj_apply
    have hev : G he0 0 = z ^ 2 := by
      simp only [G, mul_one, mul_apply_eq_comp, R_real.twistAdUnitary_apply,
        R_real.adUnitary_apply, R_real.oppRep_apply]
      simp [R_real, T, witnessPairRep, diagPairCLM_apply, witnessSwapConj_apply, hsw,
        witnessFlipEquiv, u, z, he0, map_ofNat]; ring
    have hev_star : (star G) he0 0 = (star z) ^ 2 := by
      simp only [G, star_mul, star_one, one_mul, R_real.star_adUnitary, star_star,
        R_real.star_twistAdUnitary, mul_apply_eq_comp, R_real.adUnitary_apply,
        R_real.twistAdUnitary_apply, R_real.oppRep_apply]
      simp [R_real, T, witnessPairRep, diagPairCLM_apply, witnessSwapConj_apply, hsw,
        witnessFlipEquiv, u, z, he0, map_ofNat]; ring
    rw [hev_star, hev] at hv; have him := congrArg Complex.im hv
    simp [z, sq] at him; norm_num at him
  have hk_val : ∀ a b : ℂ, kreinInner (sigmaXEquiv : E2 →L[ℂ] E2) (WithLp.toLp 2 ![a, b])
      (WithLp.toLp 2 ![a, b]) = starRingEnd ℂ a * b + starRingEnd ℂ b * a := fun a b ↦ by
    simp [kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_two, sigmaXEquiv_apply]; ring
  refine ⟨T, R_real, sigmaXEquiv, O, u, isSelfAdjoint_sigmaXCLM,
    ⟨WithLp.toLp 2 ![1, 1], by rw [hk_val]; norm_num⟩,
    ⟨WithLp.toLp 2 ![1, -1], by rw [hk_val]; norm_num⟩,
    ⟨WithLp.toLp 2 ![1, 0], fun h0 ↦ one_ne_zero (congrArg (fun v : E2 ↦ v 0) h0),
      by rw [hk_val]; norm_num⟩, himpl, hs, hu1, hu2, hO_krein, hO_nsa, hgauge_krein, hgauge_nsa⟩

/-- **Witness 2 (Sharpness of `R² = ±1`)**: On `EuclideanSpace ℂ (Fin 2)` with the diagonal
phase unitary `R = diag(1, i)` (`R² ≠ ±1`), `kreinAdjoint R` is not involutive
(`kreinAdjoint R (kreinAdjoint R σ_x) ≠ σ_x`), and twisted gauge conjugation by `U = σ_x` fails
to preserve `IsKreinSelfAdjoint R`. -/
theorem exists_not_kreinAdjoint_involutive_fin_two :
    ∃ (R : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      (O O₀ U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 1 ∧
      (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ -1 ∧
      kreinAdjoint R (kreinAdjoint R O) ≠ O ∧
      U * star U = 1 ∧ star U * U = 1 ∧
      IsKreinSelfAdjoint R O₀ ∧
      ¬ IsKreinSelfAdjoint R (innerTwist R U * O₀ * star U) := by
  let O : E2 →L[ℂ] E2 := sigmaXCLM
  let O₀ : E2 →L[ℂ] E2 := diagPairCLM (1, -1)
  have hOstar : star O = O := isSelfAdjoint_sigmaXCLM.star_eq
  refine ⟨phaseDiagEquiv, O, O₀, O, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h1 := congrArg (fun L : E2 →L[ℂ] E2 ↦ (L (WithLp.toLp 2 ![0, 1])) 1) h
    simp [phaseDiagEquiv_apply] at h1; norm_num at h1
  · intro h; have h0 := congrArg (fun L : E2 →L[ℂ] E2 ↦ (L (WithLp.toLp 2 ![1, 0])) 0) h
    simp [phaseDiagEquiv_apply] at h0; norm_num at h0
  · intro h; have h1 := congrArg (fun L : E2 →L[ℂ] E2 ↦ (L (WithLp.toLp 2 ![0, 1])) 0) h
    have hk : kreinAdjoint phaseDiagEquiv O = toE2CLM !![0, -I; I, 0] := by
      ext v i; rw [kreinAdjoint_apply, hOstar]
      fin_cases i <;> simp [O, toE2CLM, phaseDiagEquiv_apply, phaseDiagEquiv_symm_apply,
        sigmaXCLM_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hk_star : star (kreinAdjoint phaseDiagEquiv O) = kreinAdjoint phaseDiagEquiv O := by
      rw [hk, ← map_star]
      congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.star_apply]
    rw [kreinAdjoint_apply, hk_star, hk] at h1
    simp [O, toE2CLM, phaseDiagEquiv_apply, phaseDiagEquiv_symm_apply, sigmaXCLM_apply,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
  · rw [hOstar]; exact sigmaXCLM_sq
  · rw [hOstar]; exact sigmaXCLM_sq
  · rw [isKreinSelfAdjoint_iff]; ext v i; rw [kreinAdjoint_apply]
    change phaseDiagEquiv (star O₀ (phaseDiagEquiv.symm v)) i = O₀ v i
    rw [show star O₀ = diagPairCLM (star (1, -1)) from star_diagPairCLM _]
    fin_cases i <;> simp [O₀, diagPairCLM_apply, phaseDiagEquiv_apply,
      phaseDiagEquiv_symm_apply, ← mul_assoc, I_mul_I]
  · intro h; rw [isKreinSelfAdjoint_iff] at h
    have h0 := congrArg (fun L : E2 →L[ℂ] E2 ↦ (L (WithLp.toLp 2 ![1, 0])) 0) h
    have hgauge : innerTwist phaseDiagEquiv O * O₀ * star O = I • (1 : E2 →L[ℂ] E2) := by
      ext v i; rw [hOstar]
      fin_cases i <;> simp [O, O₀, innerTwist_apply, phaseDiagEquiv_apply,
        phaseDiagEquiv_symm_apply, sigmaXCLM_apply, diagPairCLM_apply]
    rw [hgauge, kreinAdjoint_smul, kreinAdjoint_one] at h0
    have hl : ((starRingEnd ℂ I • (1 : E2 →L[ℂ] E2)) (WithLp.toLp 2 ![1, 0])) 0 = -I := by
      simp [smul_apply]
    have hr : ((I • (1 : E2 →L[ℂ] E2)) (WithLp.toLp 2 ![1, 0])) 0 = I := by simp [smul_apply]
    rw [hl, hr] at h0; have him := congrArg Complex.im h0; norm_num at him

end SharpnessWitnesses

end NoncommutativeGeometry
end
