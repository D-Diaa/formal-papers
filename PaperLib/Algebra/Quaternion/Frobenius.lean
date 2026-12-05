module

public import PaperLib.Algebra.Quaternion.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Frobenius trace pairings, Azumaya criterion, and separability idempotents on quaternions

Characteristic-free Frobenius bilinear trace pairings, Gram matrices, discriminant nondegeneracy
and unimodularity criteria, explicit Frobenius self-duality, Casimir and separability tensors,
Reynolds averaging identities, bimodule sandwich traces, and the three-way Azumaya equivalence for
general quaternion algebras `ℍ[R,c₁,c₂,c₃]` and two-parameter specializations `ℍ[R,a,b]` over a
commutative ring `R`.

## Main declarations

* `QuaternionAlgebra.reducedTracePairing`, `QuaternionAlgebra.toMatrix_reducedTracePairing`,
  `QuaternionAlgebra.det_toMatrix_reducedTracePairing`: symmetric associative `R`-bilinear pairing
  `(x, y) ↦ reducedTrace c₁ c₂ c₃ (x * y)` and its block-diagonal Gram matrix.
* `QuaternionAlgebra.isFrobeniusFunctional_reducedTrace_iff`,
  `QuaternionAlgebra.isSymmetricFrobeniusFunctional_reducedTrace_iff`,
  `QuaternionAlgebra.nondegenerate_reducedTracePairing_iff`: Frobenius nondegeneracy iff
  `IsRegular (c₃ * QuadraticAlgebra.discr c₁ c₂)`.
* `QuaternionAlgebra.reTracePairing`, `QuaternionAlgebra.isPerfPair_reTracePairing_iff`,
  `QuaternionAlgebra.reTraceDualEquiv`, `QuaternionAlgebra.reDualBasis`: scalar-part pairing on
  `ℍ[R,a,b]`, diagonal Gram matrix, nondegeneracy/unimodularity, self-duality, and dual basis.
* `QuaternionAlgebra.reCasimir`, `QuaternionAlgebra.separabilityIdempotent`,
  `QuaternionAlgebra.reynolds_sum`, `QuaternionAlgebra.reynolds_units_sum`,
  `QuaternionAlgebra.trace_mulLeft_comp_mulRight`: Frobenius Casimir tensor, separability
  idempotent, Reynolds averaging identities, and bimodule sandwich trace.
* `QuaternionAlgebra.isAzumaya_tfae`, `QuaternionAlgebra.isAzumaya_iff_isUnit_discr`,
  `QuaternionAlgebra.threeParamToMatrix`, `QuaternionAlgebra.threeParamEquivMatrix`,
  `QuaternionAlgebra.hamilton_int_frobenius_not_azumaya`,
  `QuaternionAlgebra.unramified_int_azumaya_split`: three-way Azumaya equivalence, explicit matrix
  splitting `ℍ[R,c₁,c₂,1] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R`, and arithmetic `ℤ` witnesses.
-/

public section

open MulOpposite
open scoped Quaternion TensorProduct

namespace QuaternionAlgebra

section BasisHelpers
variable {R : Type*} [CommRing R]
private lemma bOne (c₁ c₂ c₃ : R) : basisOneIJK c₁ c₂ c₃ 0 = 1 := by ext <;> simp [basisOneIJK]

private lemma bI (c₁ c₂ c₃ : R) : basisOneIJK c₁ c₂ c₃ 1 = ⟨0, 1, 0, 0⟩ := by
  ext <;> simp [basisOneIJK]

private lemma bJ (c₁ c₂ c₃ : R) : basisOneIJK c₁ c₂ c₃ 2 = ⟨0, 0, 1, 0⟩ := by
  ext <;> simp [basisOneIJK]

private lemma bK (c₁ c₂ c₃ : R) : basisOneIJK c₁ c₂ c₃ 3 = ⟨0, 0, 0, 1⟩ := by
  ext <;> simp [basisOneIJK]
end BasisHelpers

/-! ### 1. Reduced-trace bilinear pairing, Gram matrix, and Frobenius criterion -/

section ReducedTracePairing
variable {R : Type*} [CommRing R]
/-- `R`-bilinear reduced-trace pairing `(x, y) ↦ reducedTrace c₁ c₂ c₃ (x * y)` on
`ℍ[R,c₁,c₂,c₃]`. -/
def reducedTracePairing (c₁ c₂ c₃ : R) : LinearMap.BilinForm R ℍ[R,c₁,c₂,c₃] :=
  (LinearMap.mul R ℍ[R,c₁,c₂,c₃]).compr₂ (reducedTrace c₁ c₂ c₃)

/-- Structural definition of `QuaternionAlgebra.reducedTracePairing` via `LinearMap.compr₂`. -/
theorem reducedTracePairing_def (c₁ c₂ c₃ : R) :
    reducedTracePairing c₁ c₂ c₃ = (LinearMap.mul R _).compr₂ (reducedTrace c₁ c₂ c₃) := by rfl

/-- Evaluation formula `reducedTracePairing c₁ c₂ c₃ x y = reducedTrace c₁ c₂ c₃ (x * y)`. -/
@[simp, grind =]
theorem reducedTracePairing_apply (c₁ c₂ c₃ : R) (x y : ℍ[R,c₁,c₂,c₃]) :
    reducedTracePairing c₁ c₂ c₃ x y = reducedTrace c₁ c₂ c₃ (x * y) := by rfl

/-- Symmetry of the reduced-trace pairing on `ℍ[R,c₁,c₂,c₃]`. -/
theorem reducedTracePairing_comm {c₁ c₂ c₃ : R} (x y : ℍ[R,c₁,c₂,c₃]) :
    reducedTracePairing c₁ c₂ c₃ x y = reducedTracePairing c₁ c₂ c₃ y x :=
  reducedTrace_mul_comm x y

/-- The reduced-trace pairing on `ℍ[R,c₁,c₂,c₃]` is symmetric. -/
theorem isSymm_reducedTracePairing (c₁ c₂ c₃ : R) : (reducedTracePairing c₁ c₂ c₃).IsSymm :=
  ⟨reducedTracePairing_comm⟩

/-- Flipping arguments leaves `QuaternionAlgebra.reducedTracePairing` unchanged. -/
@[simp, grind =]
theorem flip_reducedTracePairing (c₁ c₂ c₃ : R) :
    (reducedTracePairing c₁ c₂ c₃).flip = reducedTracePairing c₁ c₂ c₃ := by
  ext x y; exact reducedTracePairing_comm y x

/-- Associativity of `reducedTracePairing` with quaternion multiplication. -/
theorem reducedTracePairing_mul_left {c₁ c₂ c₃ : R} (x y z : ℍ[R,c₁,c₂,c₃]) :
    reducedTracePairing c₁ c₂ c₃ (x * y) z = reducedTracePairing c₁ c₂ c₃ x (y * z) := by
  simp only [reducedTracePairing_apply, mul_assoc]

/-- Two-sided `ℍ[R,c₁,c₂,c₃]`-bimodule equivariance `T(a * x * b, y) = T(x, b * y * a)`. -/
theorem reducedTracePairing_mul_mul {c₁ c₂ c₃ : R} (a x b y : ℍ[R,c₁,c₂,c₃]) :
    reducedTracePairing c₁ c₂ c₃ (a * x * b) y = reducedTracePairing c₁ c₂ c₃ x (b * y * a) := by
  rw [mul_assoc a x b, reducedTracePairing_mul_left, reducedTracePairing_comm]
  simp only [reducedTracePairing_apply, mul_assoc]

/-- Block-diagonal Gram matrix of `reducedTracePairing c₁ c₂ c₃` in `basisOneIJK c₁ c₂ c₃`. -/
theorem toMatrix_reducedTracePairing (c₁ c₂ c₃ : R) :
    LinearMap.BilinForm.toMatrix (basisOneIJK c₁ c₂ c₃) (reducedTracePairing c₁ c₂ c₃) =
      Matrix.of ![![2, c₂, 0, 0], ![c₂, 2 * c₁ + c₂ ^ 2, 0, 0],
        ![0, 0, 2 * c₃, c₂ * c₃], ![0, 0, c₂ * c₃, -(2 * c₁ * c₃)]] := by
  ext p q; rw [LinearMap.BilinForm.toMatrix_apply]
  fin_cases p <;> fin_cases q <;> simp [bOne, bI, bJ, bK]
  all_goals ring

/-- Determinant of the upper-left `2 × 2` block of the Gram matrix of `reducedTracePairing`. -/
theorem det_upperLeft_reducedTracePairing (c₁ c₂ : R) :
    (Matrix.of ![![2, c₂], ![c₂, 2 * c₁ + c₂ ^ 2]] : Matrix (Fin 2) (Fin 2) R).det =
      QuadraticAlgebra.discr c₁ c₂ := by
  rw [Matrix.det_fin_two, QuadraticAlgebra.discr_def]; simp; ring

/-- Determinant of the lower-right `2 × 2` block of the Gram matrix of `reducedTracePairing`. -/
theorem det_lowerRight_reducedTracePairing (c₁ c₂ c₃ : R) :
    (Matrix.of ![![2 * c₃, c₂ * c₃], ![c₂ * c₃, -(2 * c₁ * c₃)]] : Matrix (Fin 2) (Fin 2) R).det =
      -(c₃ ^ 2 * QuadraticAlgebra.discr c₁ c₂) := by
  rw [Matrix.det_fin_two, QuadraticAlgebra.discr_def]; simp; ring

/-- Gram determinant `-(c₃ * QuadraticAlgebra.discr c₁ c₂) ^ 2` of `reducedTracePairing`. -/
theorem det_toMatrix_reducedTracePairing (c₁ c₂ c₃ : R) :
    (LinearMap.BilinForm.toMatrix (basisOneIJK c₁ c₂ c₃) (reducedTracePairing c₁ c₂ c₃)).det =
      -(c₃ * QuadraticAlgebra.discr c₁ c₂) ^ 2 := by
  rw [toMatrix_reducedTracePairing, QuadraticAlgebra.discr_def]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; ring

private def unnormDualVec (c₁ c₂ c₃ : R) : Fin 4 → ℍ[R,c₁,c₂,c₃]
  | 0 => ⟨c₃ * (2 * c₁ + c₂ ^ 2), -(c₂ * c₃), 0, 0⟩
  | 1 => ⟨-(c₂ * c₃), 2 * c₃, 0, 0⟩
  | 2 => ⟨0, 0, 2 * c₁, c₂⟩
  | 3 => ⟨0, 0, c₂, -2⟩

private lemma reducedTracePairing_basis_unnormDualVec (c₁ c₂ c₃ : R) (p q : Fin 4) :
    reducedTracePairing c₁ c₂ c₃ (basisOneIJK c₁ c₂ c₃ p) (unnormDualVec c₁ c₂ c₃ q) =
      if p = q then c₃ * QuadraticAlgebra.discr c₁ c₂ else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [unnormDualVec, bOne, bI, bJ, bK, QuadraticAlgebra.discr_def]
  all_goals ring

private lemma repr_mul_discr_eq_pairing_unnormDualVec (c₁ c₂ c₃ : R) (x : ℍ[R,c₁,c₂,c₃])
    (q : Fin 4) :
    (basisOneIJK c₁ c₂ c₃).repr x q * (c₃ * QuadraticAlgebra.discr c₁ c₂) =
      reducedTracePairing c₁ c₂ c₃ x (unnormDualVec c₁ c₂ c₃ q) := by
  fin_cases q <;> simp [unnormDualVec, QuadraticAlgebra.discr_def]
  all_goals ring

private lemma sum_pairing_basis_smul_unnormDualVec (c₁ c₂ c₃ : R) (x : ℍ[R,c₁,c₂,c₃]) :
    ∑ r : Fin 4,
        reducedTracePairing c₁ c₂ c₃ (basisOneIJK c₁ c₂ c₃ r) x • unnormDualVec c₁ c₂ c₃ r =
      (c₃ * QuadraticAlgebra.discr c₁ c₂) • x := by
  ext <;> simp [Fin.sum_univ_four, unnormDualVec, bOne, bI, bJ, bK, QuadraticAlgebra.discr_def]
  all_goals ring

private lemma reynolds_unnormDualVec (c₁ c₂ c₃ : R) (y : ℍ[R,c₁,c₂,c₃]) :
    ∑ p : Fin 4, basisOneIJK c₁ c₂ c₃ p * y * unnormDualVec c₁ c₂ c₃ p =
      algebraMap R ℍ[R,c₁,c₂,c₃]
        (c₃ * QuadraticAlgebra.discr c₁ c₂ * reducedTrace c₁ c₂ c₃ y) := by
  ext <;> simp [Fin.sum_univ_four, unnormDualVec, bOne, bI, bJ, bK,
    QuadraticAlgebra.discr_def, algebraMap_eq]
  all_goals ring

/-- Exact characteristic-free Frobenius nondegeneracy criterion: `reducedTrace c₁ c₂ c₃` is a
Frobenius functional on `ℍ[R,c₁,c₂,c₃]` iff `IsRegular (c₃ * QuadraticAlgebra.discr c₁ c₂)`. -/
theorem isFrobeniusFunctional_reducedTrace_iff (c₁ c₂ c₃ : R) :
    (reducedTrace c₁ c₂ c₃).IsFrobeniusFunctional ↔
      IsRegular (c₃ * QuadraticAlgebra.discr c₁ c₂) := by
  rw [LinearMap.isFrobeniusFunctional_iff]
  refine ⟨fun ⟨hleft, _⟩ ↦ ?_, fun hreg ↦ ?_⟩
  · rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
    intro r hr
    let d := QuadraticAlgebra.discr c₁ c₂
    have hrd_c3 : (r * d) * c₃ = 0 := by linear_combination hr
    by_cases hrd : r * d = 0
    · have hd' : r * (c₂ ^ 2 + 4 * c₁) = 0 := by rwa [← QuadraticAlgebra.discr_def]
      by_cases hw1 : (⟨r * c₂, -(2 * r), 0, 0⟩ : ℍ[R,c₁,c₂,c₃]) = 0
      · by_cases hw2 : (⟨r * (2 * c₁ + c₂ ^ 2), -(r * c₂), 0, 0⟩ : ℍ[R,c₁,c₂,c₃]) = 0
        · have h2r : 2 * r = 0 := by simpa using neg_eq_zero.mp (congrArg imI hw1)
          have hrc2 : r * c₂ = 0 := congrArg re hw1
          refine congrArg re (hleft ⟨r, 0, 0, 0⟩ fun y ↦ ?_)
          simp only [reducedTrace_apply, re_mul, imI_mul]
          linear_combination y.re * h2r + y.imI * hrc2
        · refine (hw2 (hleft _ fun y ↦ ?_)).elim
          simp only [reducedTrace_apply, re_mul, imI_mul]; linear_combination y.re * hd'
      · refine (hw1 (hleft _ fun y ↦ ?_)).elim
        simp only [reducedTrace_apply, re_mul, imI_mul]; linear_combination -(y.imI * hd')
    · refine (hrd (congrArg imJ (hleft ⟨0, 0, r * d, 0⟩ fun y ↦ ?_))).elim
      simp only [reducedTrace_apply, re_mul, imI_mul]
      linear_combination (2 * y.imJ + c₂ * y.imK) * hrd_c3
  · have hleft : ∀ x : ℍ[R,c₁,c₂,c₃], (∀ y, reducedTrace c₁ c₂ c₃ (x * y) = 0) → x = 0 := by
      intro x hx; apply (basisOneIJK c₁ c₂ c₃).repr.injective
      ext q; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact hreg.right.eq_iff.mp
        (by rw [zero_mul, repr_mul_discr_eq_pairing_unnormDualVec, reducedTracePairing_apply, hx])
    exact ⟨hleft, fun y hy ↦ hleft y fun z ↦ (reducedTrace_mul_comm y z).trans (hy z)⟩

/-- `reducedTrace c₁ c₂ c₃` is a symmetric Frobenius functional iff
`IsRegular (c₃ * QuadraticAlgebra.discr c₁ c₂)`. -/
theorem isSymmetricFrobeniusFunctional_reducedTrace_iff (c₁ c₂ c₃ : R) :
    (reducedTrace c₁ c₂ c₃).IsSymmetricFrobeniusFunctional ↔
      IsRegular (c₃ * QuadraticAlgebra.discr c₁ c₂) :=
  ⟨fun h ↦ (isFrobeniusFunctional_reducedTrace_iff c₁ c₂ c₃).mp h.isFrobeniusFunctional,
    fun h ↦ ⟨(isFrobeniusFunctional_reducedTrace_iff c₁ c₂ c₃).mpr h, reducedTrace_mul_comm⟩⟩

/-- `reducedTracePairing c₁ c₂ c₃` is nondegenerate iff `IsRegular (c₃ * discr c₁ c₂)`. -/
theorem nondegenerate_reducedTracePairing_iff (c₁ c₂ c₃ : R) :
    (reducedTracePairing c₁ c₂ c₃).Nondegenerate ↔
      IsRegular (c₃ * QuadraticAlgebra.discr c₁ c₂) := by
  rw [← isFrobeniusFunctional_reducedTrace_iff, LinearMap.isFrobeniusFunctional_iff]
  simp [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight]
end ReducedTracePairing

/-! ### 2. Scalar-part trace pairing, nondegeneracy, and explicit unimodular self-duality -/

section ReTracePairing
variable {R : Type*} [CommRing R]
/-- Characteristic-free scalar-part bilinear pairing `B_re(x, y) := (x * y).re` on `ℍ[R,a,b]`. -/
def reTracePairing (a b : R) : LinearMap.BilinForm R ℍ[R,a,b] :=
  (LinearMap.mul R ℍ[R,a,b]).compr₂ (reₗ a 0 b)

/-- Structural definition of `QuaternionAlgebra.reTracePairing` via `LinearMap.compr₂`. -/
theorem reTracePairing_def (a b : R) :
    reTracePairing a b = (LinearMap.mul R ℍ[R,a,b]).compr₂ (reₗ a 0 b) := by rfl

/-- Evaluation formula `reTracePairing a b x y = (x * y).re`. -/
@[simp, grind =]
theorem reTracePairing_apply (a b : R) (x y : ℍ[R,a,b]) :
    reTracePairing a b x y = (x * y).re := by rfl

/-- Explicit coordinate expansion of `reTracePairing a b x y` on `ℍ[R,a,b]`. -/
theorem reTracePairing_coords (a b : R) (x y : ℍ[R,a,b]) :
    reTracePairing a b x y =
      x.re * y.re + a * x.imI * y.imI + b * x.imJ * y.imJ - a * b * x.imK * y.imK := by
  simp only [reTracePairing_apply, re_mul]; ring

/-- On `ℍ[R,a,b]`, `reducedTracePairing a 0 b` equals `2 • reTracePairing a b`. -/
theorem reducedTracePairing_zero_middle_eq_two_smul_reTracePairing (a b : R) :
    reducedTracePairing a 0 b = (2 : R) • reTracePairing a b := by ext x y; simp

/-- Coordinate formula for `reTracePairing a b x (star y)` on `ℍ[R,a,b]`. -/
theorem reTracePairing_mul_star (a b : R) (x y : ℍ[R,a,b]) :
    reTracePairing a b x (star y) =
      x.re * y.re - a * x.imI * y.imI - b * x.imJ * y.imJ + a * b * x.imK * y.imK := by
  simp only [reTracePairing_coords, re_star, zero_mul, add_zero, imI_star, imJ_star, imK_star]; ring

/-- Symmetry of `reTracePairing` on `ℍ[R,a,b]`. -/
theorem reTracePairing_comm {a b : R} (x y : ℍ[R,a,b]) :
    reTracePairing a b x y = reTracePairing a b y x :=
  re_mul_comm a b x y

/-- `reTracePairing a b` is a symmetric bilinear form on `ℍ[R,a,b]`. -/
theorem isSymm_reTracePairing (a b : R) : (reTracePairing a b).IsSymm := ⟨reTracePairing_comm⟩

/-- Flipping arguments leaves `QuaternionAlgebra.reTracePairing` unchanged. -/
@[simp, grind =]
theorem flip_reTracePairing (a b : R) : (reTracePairing a b).flip = reTracePairing a b := by
  ext x y; exact reTracePairing_comm y x

/-- Associativity of `reTracePairing` with multiplication. -/
theorem reTracePairing_mul_left {a b : R} (x y z : ℍ[R,a,b]) :
    reTracePairing a b (x * y) z = reTracePairing a b x (y * z) := by
  simp only [reTracePairing_apply, mul_assoc]

/-- Diagonal Gram matrix `diag(1, a, b, -a * b)` of `reTracePairing a b` in `basisOneIJK a 0 b`. -/
theorem toMatrix_reTracePairing (a b : R) :
    LinearMap.BilinForm.toMatrix (basisOneIJK a 0 b) (reTracePairing a b) =
      Matrix.diagonal ![1, a, b, -(a * b)] := by
  ext p q; rw [LinearMap.BilinForm.toMatrix_apply]
  fin_cases p <;> fin_cases q <;> simp [bOne, bI, bJ, bK, Matrix.diagonal]

/-- Determinant `-(a ^ 2 * b ^ 2)` of the Gram matrix of `reTracePairing a b`. -/
theorem det_toMatrix_reTracePairing (a b : R) :
    (LinearMap.BilinForm.toMatrix (basisOneIJK a 0 b) (reTracePairing a b)).det =
      -(a ^ 2 * b ^ 2) := by
  rw [toMatrix_reTracePairing, Matrix.det_diagonal, Fin.prod_univ_four]; simp; ring

/-- Characteristic-free nondegeneracy criterion: `reₗ a 0 b` is a Frobenius functional on `ℍ[R,a,b]`
iff `IsRegular (a * b)`. -/
theorem isFrobeniusFunctional_reₗ_iff (a b : R) :
    (reₗ a (0 : R) b).IsFrobeniusFunctional ↔ IsRegular (a * b) := by
  rw [LinearMap.isFrobeniusFunctional_iff]
  refine ⟨fun ⟨hleft, _⟩ ↦ ?_, fun hreg ↦ ?_⟩
  · rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
    intro r hr; refine congrArg imK (hleft ⟨0, 0, 0, r⟩ fun y ↦ ?_)
    change reTracePairing a b ⟨0, 0, 0, r⟩ y = 0
    rw [reTracePairing_coords]; linear_combination -(y.imK * hr)
  · have ha : ∀ r : R, a * r = 0 → r = 0 := fun r har ↦
      hreg.left.eq_iff.mp (by linear_combination b * har)
    have hb : ∀ r : R, b * r = 0 → r = 0 := fun r hbr ↦
      hreg.left.eq_iff.mp (by linear_combination a * hbr)
    have hleft : ∀ x : ℍ[R,a,b], (∀ y, reₗ a 0 b (x * y) = 0) → x = 0 := fun x hx ↦ by
      have h0 : x.re = 0 := by simpa [reTracePairing_coords] using hx 1
      have h1 : a * x.imI = 0 := by simpa [reTracePairing_coords] using hx ⟨0, 1, 0, 0⟩
      have h2 : b * x.imJ = 0 := by simpa [reTracePairing_coords] using hx ⟨0, 0, 1, 0⟩
      have h3 : -(a * b * x.imK) = 0 := by simpa [reTracePairing_coords] using hx ⟨0, 0, 0, 1⟩
      have h3' : x.imK = 0 := hreg.left.eq_iff.mp (by rw [mul_zero]; exact neg_eq_zero.mp h3)
      ext; exacts [h0, ha x.imI h1, hb x.imJ h2, h3']
    exact ⟨hleft, fun y hy ↦ hleft y fun z ↦ (re_mul_comm a b y z).trans (hy z)⟩

/-- `reₗ a 0 b` is a symmetric Frobenius functional on `ℍ[R,a,b]` iff `IsRegular (a * b)`. -/
theorem isSymmetricFrobeniusFunctional_reₗ_iff (a b : R) :
    (reₗ a (0 : R) b).IsSymmetricFrobeniusFunctional ↔ IsRegular (a * b) :=
  ⟨fun h ↦ (isFrobeniusFunctional_reₗ_iff a b).mp h.isFrobeniusFunctional,
    fun h ↦ ⟨(isFrobeniusFunctional_reₗ_iff a b).mpr h, fun x y ↦ re_mul_comm a b x y⟩⟩

/-- `reTracePairing a b` is nondegenerate iff `IsRegular (a * b)`. -/
theorem nondegenerate_reTracePairing_iff (a b : R) :
    (reTracePairing a b).Nondegenerate ↔ IsRegular (a * b) := by
  rw [← isFrobeniusFunctional_reₗ_iff, LinearMap.isFrobeniusFunctional_iff]
  simp [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight]

/-- Explicit `R`-linear self-duality `ℍ[R,(a : R),(b : R)] ≃ₗ[R] Module.Dual R ℍ[R,(a : R),(b : R)]`
induced by `reTracePairing` for `a, b : Rˣ`. -/
def reTraceDualEquiv (a b : Rˣ) :
    ℍ[R,(a : R),(b : R)] ≃ₗ[R] Module.Dual R ℍ[R,(a : R),(b : R)] :=
  LinearEquiv.ofLinearMap (reTracePairing (a : R) (b : R))
    { toFun := fun φ ↦ ⟨φ 1, (↑a⁻¹ : R) * φ ⟨0, 1, 0, 0⟩, (↑b⁻¹ : R) * φ ⟨0, 0, 1, 0⟩,
        -((↑(a * b)⁻¹ : R) * φ ⟨0, 0, 0, 1⟩)⟩
      map_add' := fun φ ψ ↦ by ext <;> simp <;> ring
      map_smul' := fun r φ ↦ by ext <;> simp <;> ring }
    (LinearMap.ext fun φ ↦ (basisOneIJK (a : R) 0 (b : R)).ext fun q ↦ by
      fin_cases q <;> simp [bOne, bI, bJ, bK, mul_inv_rev]
      · grind [Units.mul_inv])
    (LinearMap.ext fun x ↦ by ext <;> simp [mul_inv_rev]; grind [Units.inv_mul])

/-- Underlying linear map of `QuaternionAlgebra.reTraceDualEquiv`. -/
theorem reTraceDualEquiv_def (a b : Rˣ) (x : ℍ[R,(a : R),(b : R)]) :
    reTraceDualEquiv a b x = reTracePairing (a : R) (b : R) x := by rfl

/-- Evaluation formula `reTraceDualEquiv a b x y = (x * y).re`. -/
@[simp, grind =]
theorem reTraceDualEquiv_apply (a b : Rˣ) (x y : ℍ[R,(a : R),(b : R)]) :
    reTraceDualEquiv a b x y = (x * y).re := by rfl

/-- Explicit inverse formula of `QuaternionAlgebra.reTraceDualEquiv` on dual functionals. -/
@[simp, grind =]
theorem reTraceDualEquiv_symm_apply (a b : Rˣ) (φ : Module.Dual R ℍ[R,(a : R),(b : R)]) :
    (reTraceDualEquiv a b).symm φ =
      ⟨φ 1, (↑a⁻¹ : R) * φ ⟨0, 1, 0, 0⟩, (↑b⁻¹ : R) * φ ⟨0, 0, 1, 0⟩,
        -((↑(a * b)⁻¹ : R) * φ ⟨0, 0, 0, 1⟩)⟩ := by rfl

/-- Unimodularity criterion: `reTracePairing a b` is a perfect pairing iff `IsUnit (a * b)`. -/
theorem isPerfPair_reTracePairing_iff (a b : R) :
    (reTracePairing a b).IsPerfPair ↔ IsUnit (a * b) := by
  refine ⟨fun hp ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hp.bijective_left.surjective (imKₗ a 0 b)
    have hxk := LinearMap.congr_fun hx ⟨0, 0, 0, 1⟩
    have h1 : reTracePairing a b x ⟨0, 0, 0, 1⟩ = -(a * b * x.imK) := by
      rw [reTracePairing_coords]; simp
    rw [h1, show imKₗ a 0 b ⟨0, 0, 0, 1⟩ = 1 from rfl] at hxk
    exact IsUnit.of_mul_eq_one (-x.imK) (by rw [mul_neg]; exact hxk)
  · have hbij : Function.Bijective (reTracePairing a b) :=
      (reTraceDualEquiv (isUnit_of_mul_isUnit_left hab).unit
        (isUnit_of_mul_isUnit_right hab).unit).bijective
    exact ⟨hbij, (flip_reTracePairing a b).symm ▸ hbij⟩

/-- `reTracePairing a b` is a perfect pairing iff both `a` and `b` are units in `R`. -/
theorem isPerfPair_reTracePairing_iff_isUnit_and (a b : R) :
    (reTracePairing a b).IsPerfPair ↔ IsUnit a ∧ IsUnit b :=
  (isPerfPair_reTracePairing_iff a b).trans IsUnit.mul_iff

/-- Dual basis `(1, a⁻¹ • i, b⁻¹ • j, -(a * b)⁻¹ • k)` to `basisOneIJK` under `reTracePairing`. -/
noncomputable def reDualBasis (a b : Rˣ) : Module.Basis (Fin 4) R ℍ[R,(a : R),(b : R)] :=
  ((basisOneIJK (a : R) 0 (b : R)).dualBasis).map (reTraceDualEquiv a b).symm

/-- Structural definition of `QuaternionAlgebra.reDualBasis`. -/
theorem reDualBasis_def (a b : Rˣ) :
    reDualBasis a b =
      (basisOneIJK (a : R) 0 (b : R)).dualBasis.map (reTraceDualEquiv a b).symm := by rfl

/-- The `0`-th vector of `QuaternionAlgebra.reDualBasis` is `1`. -/
@[simp, grind =]
theorem reDualBasis_zero (a b : Rˣ) : reDualBasis a b 0 = 1 := by
  ext <;> simp [reDualBasis, reTraceDualEquiv]

/-- The `1`-st vector of `QuaternionAlgebra.reDualBasis` is `a⁻¹ • i`. -/
@[simp, grind =] theorem reDualBasis_one (a b : Rˣ) :
    reDualBasis a b 1 = (↑a⁻¹ : R) • ⟨0, 1, 0, 0⟩ := by ext <;> simp [reDualBasis, reTraceDualEquiv]

/-- The `2`-nd vector of `QuaternionAlgebra.reDualBasis` is `b⁻¹ • j`. -/
@[simp, grind =] theorem reDualBasis_two (a b : Rˣ) :
    reDualBasis a b 2 = (↑b⁻¹ : R) • ⟨0, 0, 1, 0⟩ := by ext <;> simp [reDualBasis, reTraceDualEquiv]

/-- The `3`-rd vector of `QuaternionAlgebra.reDualBasis` is `-((a * b)⁻¹ • k)`. -/
@[simp, grind =] theorem reDualBasis_three (a b : Rˣ) :
    reDualBasis a b 3 = -((↑(a * b)⁻¹ : R) • ⟨0, 0, 0, 1⟩) := by
  ext <;> simp [reDualBasis, reTraceDualEquiv]

/-- Biorthogonality `B_re(e_i, e^j) = δ_{ij}` between `basisOneIJK` and `reDualBasis`. -/
@[grind =]
theorem reTracePairing_basis_reDualBasis (a b : Rˣ) (i j : Fin 4) :
    reTracePairing (a : R) (b : R) (basisOneIJK (a : R) 0 (b : R) i) (reDualBasis a b j) =
      if i = j then 1 else 0 := by
  rw [reTracePairing_comm]
  change reTraceDualEquiv a b (reDualBasis a b j) (basisOneIJK (a : R) 0 (b : R) i) = _
  simp only [reDualBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.dualBasis_apply_self]
end ReTracePairing

/-! ### 3. Frobenius Casimir tensor, separability idempotent, Reynolds & sandwich trace -/

section CasimirAndReynolds
variable {R : Type*} [CommRing R]
/-- Frobenius Casimir tensor `C_{a,b} = ∑ p, e_p ⊗ₜ e^p` of `(ℍ[R,a,b], B_re)` for `a, b : Rˣ`. -/
noncomputable def reCasimir (a b : Rˣ) : ℍ[R,(a : R),(b : R)] ⊗[R] ℍ[R,(a : R),(b : R)] :=
  ∑ p : Fin 4, basisOneIJK (a : R) 0 (b : R) p ⊗ₜ[R] reDualBasis a b p

/-- Structural sum formula for `QuaternionAlgebra.reCasimir`. -/
theorem reCasimir_def (a b : Rˣ) :
    reCasimir a b = ∑ p : Fin 4, basisOneIJK (a : R) 0 (b : R) p ⊗ₜ[R] reDualBasis a b p := by rfl

/-- Explicit four-term coordinate expansion of `reCasimir a b`. -/
theorem reCasimir_eq_explicit (a b : Rˣ) : reCasimir a b =
    (1 : ℍ[R,(a : R),(b : R)]) ⊗ₜ[R] 1 +
      (↑a⁻¹ : R) • ((⟨0, 1, 0, 0⟩ : ℍ[R,(a : R),(b : R)]) ⊗ₜ[R] ⟨0, 1, 0, 0⟩) +
      (↑b⁻¹ : R) • ((⟨0, 0, 1, 0⟩ : ℍ[R,(a : R),(b : R)]) ⊗ₜ[R] ⟨0, 0, 1, 0⟩) -
      (↑(a * b)⁻¹ : R) • ((⟨0, 0, 0, 1⟩ : ℍ[R,(a : R),(b : R)]) ⊗ₜ[R] ⟨0, 0, 0, 1⟩) := by
  rw [reCasimir_def, Fin.sum_univ_four]
  simp only [bOne, bI, bJ, bK, reDualBasis_zero, reDualBasis_one, reDualBasis_two,
    reDualBasis_three, TensorProduct.tmul_neg, TensorProduct.tmul_smul]; abel

/-- Bimodule centrality `∑ (z * e_p) ⊗ₜ e^p = ∑ e_p ⊗ₜ (e^p * z)` of `reCasimir a b`. -/
theorem rTensor_mulLeft_reCasimir_eq_lTensor_mulRight (a b : Rˣ) (z : ℍ[R,(a : R),(b : R)]) :
    LinearMap.rTensor ℍ[R,(a : R),(b : R)] (LinearMap.mulLeft R z) (reCasimir a b) =
      LinearMap.lTensor ℍ[R,(a : R),(b : R)] (LinearMap.mulRight R z) (reCasimir a b) := by
  let e := basisOneIJK (a : R) 0 (b : R); let d := reDualBasis a b
  have hexp_e : ∀ x : ℍ[R,(a : R),(b : R)],
      ∑ q : Fin 4, reTracePairing (a : R) (b : R) x (d q) • e q = x := fun x ↦ by
    conv_rhs => rw [← e.sum_repr x]
    refine Finset.sum_congr rfl fun q _ ↦ congrArg (· • e q) ?_
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    have h1 : ∀ p : Fin 4, reTracePairing (a : R) (b : R) (e p) (d q) = if p = q then 1 else 0 :=
      fun p ↦ reTracePairing_basis_reDualBasis a b p q
    simp_rw [h1]; simp
  have hexp_d : ∀ x : ℍ[R,(a : R),(b : R)],
      ∑ p : Fin 4, reTracePairing (a : R) (b : R) (e p) x • d p = x := fun x ↦ by
    apply (reTraceDualEquiv a b).injective; refine e.ext fun q ↦ ?_
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    have h1 : ∀ p : Fin 4, reTraceDualEquiv a b (d p) (e q) = if q = p then 1 else 0 := fun p ↦
      (reTracePairing_comm (d p) (e q)).trans (reTracePairing_basis_reDualBasis a b q p)
    simp_rw [h1]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact reTracePairing_comm (e q) x
  have hcyc : ∀ p q : Fin 4, reTracePairing (a : R) (b : R) (z * e p) (d q) =
      reTracePairing (a : R) (b : R) (e p) (d q * z) := fun p q ↦ by
    rw [reTracePairing_comm, ← reTracePairing_mul_left, reTracePairing_comm]
  simp only [reCasimir, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  calc ∑ p : Fin 4, (z * e p) ⊗ₜ[R] d p
      = ∑ p : Fin 4, (∑ q : Fin 4, reTracePairing (a : R) (b : R) (z * e p) (d q) • e q)
          ⊗ₜ[R] d p := Finset.sum_congr rfl fun p _ ↦ by rw [hexp_e (z * e p)]
    _ = ∑ q : Fin 4, ∑ p : Fin 4,
          e q ⊗ₜ[R] (reTracePairing (a : R) (b : R) (e p) (d q * z) • d p) := by
        simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul, hcyc]; exact Finset.sum_comm
    _ = ∑ q : Fin 4, e q ⊗ₜ[R] (d q * z) :=
        Finset.sum_congr rfl fun q _ ↦ by rw [← TensorProduct.tmul_sum, hexp_d (d q * z)]

/-- Under `LinearMap.mul'`, `reCasimir a b` has augmentation `4`. -/
@[simp, grind =]
theorem mul'_reCasimir (a b : Rˣ) :
    LinearMap.mul' R ℍ[R,(a : R),(b : R)] (reCasimir a b) = 4 := by
  rw [reCasimir_def, Fin.sum_univ_four]
  simp only [map_add, LinearMap.mul'_apply, bOne, bI, bJ, bK, reDualBasis_zero, reDualBasis_one,
    reDualBasis_two, reDualBasis_three]
  ext <;> simp [mul_inv_rev]
  · grind [Units.inv_mul]

/-- Separability idempotent `(1/4) ∑ p, e_p ⊗ₜ (e^p)^op` when `a, b : Rˣ` and `Invertible 2`. -/
noncomputable def separabilityIdempotent (a b : Rˣ) [Invertible (2 : R)] :
    ℍ[R,(a : R),(b : R)] ⊗[R] ℍ[R,(a : R),(b : R)]ᵐᵒᵖ :=
  (⅟(2 : R) * ⅟(2 : R)) •
    LinearMap.lTensor ℍ[R,(a : R),(b : R)] (opLinearEquiv R).toLinearMap (reCasimir a b)

/-- Structural formula for `QuaternionAlgebra.separabilityIdempotent` in terms of `reCasimir`. -/
theorem separabilityIdempotent_def (a b : Rˣ) [Invertible (2 : R)] :
    separabilityIdempotent a b =
      (⅟(2 : R) * ⅟(2 : R)) •
        LinearMap.lTensor ℍ[R,(a : R),(b : R)] (opLinearEquiv R).toLinearMap (reCasimir a b) := by
  rfl

/-- Bimodule centrality `(z ⊗ₜ 1) * e_sep = (1 ⊗ₜ z^op) * e_sep` of `separabilityIdempotent a b`. -/
theorem tmul_one_mul_separabilityIdempotent (a b : Rˣ) [Invertible (2 : R)]
    (z : ℍ[R,(a : R),(b : R)]) :
    (z ⊗ₜ[R] (1 : ℍ[R,(a : R),(b : R)]ᵐᵒᵖ)) * separabilityIdempotent a b =
      ((1 : ℍ[R,(a : R),(b : R)]) ⊗ₜ[R] op z) * separabilityIdempotent a b := by
  have hl : ∀ w : ℍ[R,(a : R),(b : R)] ⊗[R] ℍ[R,(a : R),(b : R)],
      (z ⊗ₜ[R] (1 : ℍ[R,(a : R),(b : R)]ᵐᵒᵖ)) *
        LinearMap.lTensor ℍ[R,(a : R),(b : R)] (opLinearEquiv R).toLinearMap w =
        LinearMap.lTensor ℍ[R,(a : R),(b : R)] (opLinearEquiv R).toLinearMap
          (LinearMap.rTensor ℍ[R,(a : R),(b : R)] (LinearMap.mulLeft R z) w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add]
  have hr : ∀ w : ℍ[R,(a : R),(b : R)] ⊗[R] ℍ[R,(a : R),(b : R)],
      ((1 : ℍ[R,(a : R),(b : R)]) ⊗ₜ[R] op z) *
        LinearMap.lTensor ℍ[R,(a : R),(b : R)] (opLinearEquiv R).toLinearMap w =
        LinearMap.lTensor ℍ[R,(a : R),(b : R)] (opLinearEquiv R).toLinearMap
          (LinearMap.lTensor ℍ[R,(a : R),(b : R)] (LinearMap.mulRight R z) w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul x y => simp [← op_mul]
    | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add]
  rw [separabilityIdempotent, mul_smul_comm, mul_smul_comm, hl, hr,
    rTensor_mulLeft_reCasimir_eq_lTensor_mulRight]

/-- Augmentation identity `AlgHom.mulLeftRight R _ (separabilityIdempotent a b) 1 = 1`. -/
@[simp, grind =]
theorem mulLeftRight_separabilityIdempotent_one (a b : Rˣ) [Invertible (2 : R)] :
    AlgHom.mulLeftRight R ℍ[R,(a : R),(b : R)] (separabilityIdempotent a b) 1 = 1 := by
  have hcas : AlgHom.mulLeftRight R ℍ[R,(a : R),(b : R)]
      (LinearMap.lTensor ℍ[R,(a : R),(b : R)] (opLinearEquiv R).toLinearMap (reCasimir a b)) 1 =
      4 := by
    rw [reCasimir_def]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.coe_sum, Finset.sum_apply,
      AlgHom.mulLeftRight_apply, mul_one]
    simp_rw [show ∀ x : ℍ[R,(a : R),(b : R)], ((opLinearEquiv R).toLinearMap x).unop = x
      from fun _ ↦ rfl]
    rw [Fin.sum_univ_four]
    ext <;> simp [reDualBasis, reTraceDualEquiv, bOne, bI, bJ, bK, mul_inv_rev]
    · grind [Units.mul_inv, Units.inv_mul]
  simp only [separabilityIdempotent, map_smul, LinearMap.smul_apply, hcas]
  have h4 : (4 : ℍ[R,(a : R),(b : R)]) = (2 * 2 : R) • (1 : ℍ[R,(a : R),(b : R)]) := by
    ext <;> simp; ring
  have hinv : ⅟(2 : R) * ⅟(2 : R) * (2 * 2) = 1 := by
    linear_combination (⅟(2 : R) * 2 + 1) * invOf_mul_self (2 : R)
  rw [h4, smul_smul, hinv, one_smul]

/-- `separabilityIdempotent a b` is idempotent in the enveloping algebra. -/
theorem isIdempotentElem_separabilityIdempotent (a b : Rˣ) [Invertible (2 : R)] :
    IsIdempotentElem (separabilityIdempotent a b) := by
  have habsorb : ∀ w : ℍ[R,(a : R),(b : R)] ⊗[R] ℍ[R,(a : R),(b : R)]ᵐᵒᵖ,
      w * separabilityIdempotent a b =
        (AlgHom.mulLeftRight R ℍ[R,(a : R),(b : R)] w 1 ⊗ₜ[R] 1) * separabilityIdempotent a b := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      calc (u ⊗ₜ[R] v) * separabilityIdempotent a b
          = (u ⊗ₜ[R] 1) * ((1 ⊗ₜ[R] op v.unop) * separabilityIdempotent a b) := by
            rw [op_unop, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = (AlgHom.mulLeftRight R ℍ[R,(a : R),(b : R)] (u ⊗ₜ[R] v) 1 ⊗ₜ[R] 1) *
              separabilityIdempotent a b := by
            rw [← tmul_one_mul_separabilityIdempotent a b v.unop, ← mul_assoc,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul]; simp
    | add x y hx hy =>
      rw [add_mul, hx, hy, map_add, LinearMap.add_apply, TensorProduct.add_tmul, add_mul]
  rw [IsIdempotentElem, habsorb (separabilityIdempotent a b),
    mulLeftRight_separabilityIdempotent_one, ← Algebra.TensorProduct.one_def, one_mul]

/-- Universal denominator-free Reynolds averaging identity on `ℍ[R,a,b]`:
`(a * b) • x + b • (i * x * i) + a • (j * x * j) - k * x * k = ↑(4 * a * b * x.re)`. -/
theorem reynolds_sum (a b : R) (x : ℍ[R,a,b]) :
    (a * b) • x + b • ((⟨0, 1, 0, 0⟩ : ℍ[R,a,b]) * x * ⟨0, 1, 0, 0⟩) +
      a • ((⟨0, 0, 1, 0⟩ : ℍ[R,a,b]) * x * ⟨0, 0, 1, 0⟩) -
      (⟨0, 0, 0, 1⟩ : ℍ[R,a,b]) * x * ⟨0, 0, 0, 1⟩ =
      ((4 * a * b * x.re : R) : ℍ[R,a,b]) := by ext <;> simp <;> ring

/-- Unit-parameter Reynolds averaging identity on `ℍ[R,(a : R),(b : R)]`:
`x + a⁻¹ • (i * x * i) + b⁻¹ • (j * x * j) - (a * b)⁻¹ • (k * x * k) = ↑(4 * x.re)`. -/
theorem reynolds_units_sum (a b : Rˣ) (x : ℍ[R,(a : R),(b : R)]) :
    x + (↑a⁻¹ : R) • ((⟨0, 1, 0, 0⟩ : ℍ[R,(a : R),(b : R)]) * x * ⟨0, 1, 0, 0⟩) +
      (↑b⁻¹ : R) • ((⟨0, 0, 1, 0⟩ : ℍ[R,(a : R),(b : R)]) * x * ⟨0, 0, 1, 0⟩) -
      (↑(a * b)⁻¹ : R) • ((⟨0, 0, 0, 1⟩ : ℍ[R,(a : R),(b : R)]) * x * ⟨0, 0, 0, 1⟩) =
      ((4 * x.re : R) : ℍ[R,(a : R),(b : R)]) := by
  ext <;> simp [mul_inv_rev] <;> grind [Units.inv_mul]

/-- Bimodule sandwich operator trace identity on `ℍ[R,c₁,c₂,c₃]`:
`tr_R(x ↦ u * x * v) = reducedTrace u * reducedTrace v`. -/
theorem trace_mulLeft_comp_mulRight (c₁ c₂ c₃ : R) (u v : ℍ[R,c₁,c₂,c₃]) :
    LinearMap.trace R ℍ[R,c₁,c₂,c₃] (LinearMap.mulLeft R u ∘ₗ LinearMap.mulRight R v) =
      reducedTrace c₁ c₂ c₃ u * reducedTrace c₁ c₂ c₃ v := by
  rw [LinearMap.trace_eq_matrix_trace R (basisOneIJK c₁ c₂ c₃), Matrix.trace, Fin.sum_univ_four]
  simp [Matrix.diag, LinearMap.toMatrix_apply, bOne, bI, bJ, bK]; ring
end CasimirAndReynolds

/-! ### 4. Characteristic-free Azumaya equivalence, explicit splitting, and `ℤ` witnesses -/

section AzumayaAndSplitting
variable {R : Type*} [CommRing R]
private lemma isUnit_discr_of_surjective_reducedTracePairing {c₁ c₂ c₃ : R}
    (hsurj : Function.Surjective (reducedTracePairing c₁ c₂ c₃)) :
    IsUnit (c₃ * QuadraticAlgebra.discr c₁ c₂) := by
  let b := basisOneIJK c₁ c₂ c₃
  let G := LinearMap.BilinForm.toMatrix b (reducedTracePairing c₁ c₂ c₃)
  choose v hv using fun j : Fin 4 ↦ hsurj (b.dualBasis j)
  have hGM : G * Matrix.of (fun k j ↦ b.repr (v j) k) = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hij := LinearMap.congr_fun (hv j) (b i)
    rw [b.dualBasis_apply_self] at hij
    have hlhs : reducedTracePairing c₁ c₂ c₃ (v j) (b i) = ∑ k : Fin 4, G i k * b.repr (v j) k := by
      conv_lhs => rw [← b.sum_repr (v j)]
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [reducedTracePairing_comm, mul_comm, ← LinearMap.BilinForm.toMatrix_apply]
    simpa only [Matrix.of_apply, hlhs] using hij
  have hdet : IsUnit G.det := IsUnit.of_mul_eq_one (Matrix.of fun k j ↦ b.repr (v j) k).det
    (by rw [← Matrix.det_mul, hGM, Matrix.det_one])
  rwa [show G = LinearMap.BilinForm.toMatrix (basisOneIJK c₁ c₂ c₃) (reducedTracePairing c₁ c₂ c₃)
    from rfl, det_toMatrix_reducedTracePairing, IsUnit.neg_iff,
    isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)] at hdet

private lemma isPerfPair_reducedTracePairing_of_isUnit_discr {c₁ c₂ c₃ : R}
    (hu : IsUnit (c₃ * QuadraticAlgebra.discr c₁ c₂)) :
    (reducedTracePairing c₁ c₂ c₃).IsPerfPair := by
  obtain ⟨u, hu_eq⟩ := hu
  let eDual : Fin 4 → ℍ[R,c₁,c₂,c₃] := fun p ↦ (↑u⁻¹ : R) • unnormDualVec c₁ c₂ c₃ p
  have hpair : ∀ p q : Fin 4,
      reducedTracePairing c₁ c₂ c₃ (basisOneIJK c₁ c₂ c₃ p) (eDual q) =
        if p = q then 1 else 0 := fun p q ↦ by
    simp only [eDual, map_smul, smul_eq_mul, reducedTracePairing_basis_unnormDualVec, ← hu_eq]
    split_ifs <;> simp
  have hbij : Function.Bijective (reducedTracePairing c₁ c₂ c₃) := by
    refine ⟨fun x y hxy ↦ ?_, fun φ ↦ ?_⟩
    · apply (basisOneIJK c₁ c₂ c₃).repr.injective; ext q
      have hq := LinearMap.congr_fun hxy (eDual q)
      have hexp : ∀ z : ℍ[R,c₁,c₂,c₃],
          reducedTracePairing c₁ c₂ c₃ z (eDual q) = (basisOneIJK c₁ c₂ c₃).repr z q := fun z ↦ by
        conv_lhs => rw [← (basisOneIJK c₁ c₂ c₃).sum_repr z]
        simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
          smul_eq_mul]
        simp_rw [hpair]; simp
      rwa [hexp x, hexp y] at hq
    · refine ⟨∑ p : Fin 4, φ (basisOneIJK c₁ c₂ c₃ p) • eDual p,
        (basisOneIJK c₁ c₂ c₃).ext fun q ↦ ?_⟩
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        smul_eq_mul]
      simp_rw [fun p ↦ (reducedTracePairing_comm (eDual p) _).trans (hpair q p)]; simp
  exact ⟨hbij, (flip_reducedTracePairing c₁ c₂ c₃).symm ▸ hbij⟩

private lemma surjective_reducedTracePairing_of_isAzumaya {c₁ c₂ c₃ : R}
    [hAz : IsAzumaya R ℍ[R,c₁,c₂,c₃]] :
    Function.Surjective (reducedTracePairing c₁ c₂ c₃) := by
  let g : ℍ[R,c₁,c₂,c₃] ⊗[R] ℍ[R,c₁,c₂,c₃]ᵐᵒᵖ →ₗ[R] ℍ[R,c₁,c₂,c₃] :=
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun w ↦ reducedTrace c₁ c₂ c₃ w.unop • u
            map_add' := fun w₁ w₂ ↦ by rw [unop_add, map_add, add_smul]
            map_smul' := fun r w ↦ by rw [unop_smul, map_smul, smul_eq_mul, mul_smul]; rfl }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ smul_add _ _ _
        map_smul' := fun r u ↦ LinearMap.ext fun w ↦ smul_comm _ _ _ }
  have htr : ∀ (w : ℍ[R,c₁,c₂,c₃] ⊗[R] ℍ[R,c₁,c₂,c₃]ᵐᵒᵖ) (y : ℍ[R,c₁,c₂,c₃]),
      LinearMap.trace R ℍ[R,c₁,c₂,c₃]
        (AlgHom.mulLeftRight R ℍ[R,c₁,c₂,c₃] w ∘ₗ LinearMap.mulLeft R y) =
        reducedTracePairing c₁ c₂ c₃ (g w) y := fun w y ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      have hcomp : AlgHom.mulLeftRight R ℍ[R,c₁,c₂,c₃] (u ⊗ₜ[R] v) ∘ₗ LinearMap.mulLeft R y =
          LinearMap.mulLeft R (u * y) ∘ₗ LinearMap.mulRight R v.unop :=
        LinearMap.ext fun x ↦ by simp [mul_assoc]
      rw [hcomp, trace_mulLeft_comp_mulRight]
      change _ = reducedTracePairing c₁ c₂ c₃ (reducedTrace c₁ c₂ c₃ v.unop • u) y
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, reducedTracePairing_apply, mul_comm]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, LinearMap.add_comp, map_add, hw₁, hw₂, map_add, map_add, LinearMap.add_apply]
  intro φ
  obtain ⟨w, hw⟩ := hAz.bij.surjective (Algebra.linearMap R ℍ[R,c₁,c₂,c₃] ∘ₗ φ)
  refine ⟨g w, LinearMap.ext fun y ↦ ?_⟩
  rw [← htr w y, hw, LinearMap.trace_eq_matrix_trace R (basisOneIJK c₁ c₂ c₃), Matrix.trace,
    Fin.sum_univ_four]
  simp [Matrix.diag, LinearMap.toMatrix_apply, bOne, bI, bJ, bK]

private lemma isAzumaya_of_isUnit_discr {c₁ c₂ c₃ : R}
    (hu : IsUnit (c₃ * QuadraticAlgebra.discr c₁ c₂)) :
    IsAzumaya R ℍ[R,c₁,c₂,c₃] := by
  let b := basisOneIJK c₁ c₂ c₃
  obtain ⟨u, hu_eq⟩ := hu
  let eDual : Fin 4 → ℍ[R,c₁,c₂,c₃] := fun p ↦ (↑u⁻¹ : R) • unnormDualVec c₁ c₂ c₃ p
  have hpair_symm : ∀ p q : Fin 4,
      reducedTracePairing c₁ c₂ c₃ (eDual q) (b p) = if p = q then 1 else 0 := fun p q ↦ by
    rw [reducedTracePairing_comm]
    simp only [b, eDual, map_smul, smul_eq_mul, reducedTracePairing_basis_unnormDualVec, ← hu_eq]
    split_ifs <;> simp
  have hexp_b : ∀ x : ℍ[R,c₁,c₂,c₃],
      ∑ q : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual q) x • b q = x := fun x ↦ by
    conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun q _ ↦ congrArg (· • b q) ?_
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]; simp_rw [hpair_symm]; simp
  have hexp_dual : ∀ x : ℍ[R,c₁,c₂,c₃],
      ∑ r : Fin 4, reducedTracePairing c₁ c₂ c₃ (b r) x • eDual r = x := fun x ↦ by
    have h1 := congrArg ((↑u⁻¹ : R) • ·) (sum_pairing_basis_smul_unnormDualVec c₁ c₂ c₃ x)
    simp only [Finset.smul_sum, ← hu_eq, smul_smul, Units.inv_mul, one_smul] at h1
    exact (Finset.sum_congr rfl fun r _ ↦ by simp [b, eDual, smul_smul, mul_comm]).trans h1
  have hreyn : ∀ y : ℍ[R,c₁,c₂,c₃], ∑ p : Fin 4, b p * y * eDual p =
      algebraMap R ℍ[R,c₁,c₂,c₃] (reducedTrace c₁ c₂ c₃ y) := fun y ↦ by
    have h1 := congrArg ((↑u⁻¹ : R) • ·) (reynolds_unnormDualVec c₁ c₂ c₃ y)
    rw [Finset.smul_sum] at h1
    have h2 : (∑ p : Fin 4, b p * y * eDual p) =
        ∑ p : Fin 4, (↑u⁻¹ : R) • (b p * y * unnormDualVec c₁ c₂ c₃ p) :=
      Finset.sum_congr rfl fun p _ ↦ by simp [eDual, Algebra.mul_smul_comm]
    rw [h2, h1, ← hu_eq, ← Algebra.linearMap_apply, ← map_smul, smul_eq_mul, ← mul_assoc,
      Units.inv_mul, one_mul, Algebra.linearMap_apply]
  let opLin : ℍ[R,c₁,c₂,c₃] →ₗ[R] ℍ[R,c₁,c₂,c₃]ᵐᵒᵖ := (opLinearEquiv R).toLinearMap
  let θInv : Module.End R ℍ[R,c₁,c₂,c₃] →ₗ[R] ℍ[R,c₁,c₂,c₃] ⊗[R] ℍ[R,c₁,c₂,c₃]ᵐᵒᵖ :=
    { toFun := fun f ↦ ∑ p : Fin 4, ∑ q : Fin 4,
        (b q * b p * ∑ r : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual q) (f (b r)) • eDual r)
          ⊗ₜ[R] op (eDual p)
      map_add' := fun f₁ f₂ ↦ by
        simp only [LinearMap.add_apply, map_add, add_smul, Finset.sum_add_distrib, mul_add,
          TensorProduct.add_tmul]
      map_smul' := fun c f ↦ by
        simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          Algebra.mul_smul_comm, RingHom.id_apply]
        simp only [Finset.smul_sum, TensorProduct.smul_tmul'] }
  have hcomp_right : ∀ f : Module.End R ℍ[R,c₁,c₂,c₃],
      AlgHom.mulLeftRight R ℍ[R,c₁,c₂,c₃] (θInv f) = f := fun f ↦ LinearMap.ext fun x ↦ by
    simp only [θInv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.coe_sum,
      Finset.sum_apply, AlgHom.mulLeftRight_apply, unop_op]
    have hstep1 : ∀ q : Fin 4,
        ∑ p : Fin 4,
          (b q * b p * ∑ r : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual q) (f (b r)) • eDual r) *
            x * eDual p = reducedTracePairing c₁ c₂ c₃ (eDual q) (f x) • b q := fun q ↦ by
      calc ∑ p : Fin 4,
            (b q * b p * ∑ r : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual q) (f (b r)) • eDual r) *
              x * eDual p
          = b q * ∑ p : Fin 4, b p *
              ((∑ r : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual q) (f (b r)) • eDual r) * x) *
                eDual p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by simp only [mul_assoc]
        _ = reducedTrace c₁ c₂ c₃
              ((∑ r : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual q) (f (b r)) • eDual r) * x) •
              b q := by rw [hreyn, ← Algebra.commutes, ← Algebra.smul_def]
        _ = reducedTracePairing c₁ c₂ c₃ (eDual q) (f x) • b q := congrArg (· • b q) (by
            simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
            calc ∑ r : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual q) (f (b r)) *
                    reducedTrace c₁ c₂ c₃ (eDual r * x)
                = reducedTracePairing c₁ c₂ c₃ (eDual q)
                    (f (∑ r : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual r) x • b r)) := by
                  simp only [map_sum, map_smul, smul_eq_mul, mul_comm, reducedTracePairing_apply]
              _ = reducedTracePairing c₁ c₂ c₃ (eDual q) (f x) := by rw [hexp_b x])
    rw [Finset.sum_comm]; simp_rw [hstep1]; exact hexp_b (f x)
  have hcomp_left : ∀ w : ℍ[R,c₁,c₂,c₃] ⊗[R] ℍ[R,c₁,c₂,c₃]ᵐᵒᵖ,
      θInv (AlgHom.mulLeftRight R ℍ[R,c₁,c₂,c₃] w) = w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a c =>
      simp only [θInv, LinearMap.coe_mk, AddHom.coe_mk]
      have dinner : ∀ q : Fin 4, ∑ r : Fin 4,
          reducedTracePairing c₁ c₂ c₃ (eDual q)
            (AlgHom.mulLeftRight R ℍ[R,c₁,c₂,c₃] (a ⊗ₜ[R] c) (b r)) • eDual r =
          c.unop * eDual q * a := fun q ↦ by
        have hperm : ∀ r : Fin 4,
            reducedTracePairing c₁ c₂ c₃ (eDual q)
              (AlgHom.mulLeftRight R ℍ[R,c₁,c₂,c₃] (a ⊗ₜ[R] c) (b r)) =
              reducedTracePairing c₁ c₂ c₃ (b r) (c.unop * eDual q * a) := fun r ↦ by
          rw [AlgHom.mulLeftRight_apply, reducedTracePairing_comm, reducedTracePairing_mul_mul]
        simp_rw [hperm]; exact hexp_dual (c.unop * eDual q * a)
      simp_rw [dinner]
      have hcas : ∀ q : Fin 4,
          ∑ p : Fin 4, (b q * b p * (c.unop * eDual q * a)) ⊗ₜ[R] op (eDual p) =
            ∑ s : Fin 4, (b q * b s * (eDual q * a)) ⊗ₜ[R] op (c.unop * eDual s) := fun q ↦ by
        have hcyc : ∀ p s : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual s) (b p * c.unop) =
            reducedTracePairing c₁ c₂ c₃ (b p) (c.unop * eDual s) := fun p s ↦ by
          rw [← reducedTracePairing_mul_left, reducedTracePairing_comm,
            ← reducedTracePairing_mul_left, reducedTracePairing_comm]
        calc ∑ p : Fin 4, (b q * b p * (c.unop * eDual q * a)) ⊗ₜ[R] op (eDual p)
            = ∑ p : Fin 4, (b q *
                (∑ s : Fin 4, reducedTracePairing c₁ c₂ c₃ (eDual s) (b p * c.unop) • b s) *
                (eDual q * a)) ⊗ₜ[R] opLin (eDual p) :=
              Finset.sum_congr rfl fun p _ ↦ by
                rw [hexp_b (b p * c.unop)]; simp only [opLin, mul_assoc]; rfl
          _ = ∑ s : Fin 4, ∑ p : Fin 4, (b q * b s * (eDual q * a)) ⊗ₜ[R]
                opLin (reducedTracePairing c₁ c₂ c₃ (b p) (c.unop * eDual s) • eDual p) := by
              simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
                Algebra.smul_mul_assoc, TensorProduct.sum_tmul, TensorProduct.smul_tmul,
                ← map_smul opLin, hcyc]; exact Finset.sum_comm
          _ = ∑ s : Fin 4, (b q * b s * (eDual q * a)) ⊗ₜ[R] op (c.unop * eDual s) :=
              Finset.sum_congr rfl fun s _ ↦ by
                rw [← TensorProduct.tmul_sum, ← map_sum opLin, hexp_dual (c.unop * eDual s)]; rfl
      rw [Finset.sum_comm]; simp_rw [hcas]; rw [Finset.sum_comm]
      calc ∑ s : Fin 4, ∑ q : Fin 4, (b q * b s * (eDual q * a)) ⊗ₜ[R] op (c.unop * eDual s)
          = ∑ s : Fin 4, ((∑ q : Fin 4, b q * b s * eDual q) * a) ⊗ₜ[R] op (c.unop * eDual s) :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [← TensorProduct.sum_tmul, Finset.sum_mul]
              exact congrArg (· ⊗ₜ[R] _) (Finset.sum_congr rfl fun q _ ↦ by simp only [mul_assoc])
        _ = ∑ s : Fin 4, (algebraMap R ℍ[R,c₁,c₂,c₃] (reducedTrace c₁ c₂ c₃ (b s)) * a) ⊗ₜ[R]
              opLin (c.unop * eDual s) :=
            Finset.sum_congr rfl fun s _ ↦ by rw [hreyn (b s)]; rfl
        _ = a ⊗ₜ[R] opLin (c.unop * ∑ s : Fin 4, reducedTrace c₁ c₂ c₃ (b s) • eDual s) := by
            simp only [← Algebra.smul_def, TensorProduct.smul_tmul, ← map_smul opLin,
              ← TensorProduct.tmul_sum, ← map_sum opLin, Algebra.mul_smul_comm, Finset.mul_sum]
        _ = a ⊗ₜ[R] c := by
            have h1_sum : ∑ s : Fin 4, reducedTrace c₁ c₂ c₃ (b s) • eDual s = 1 :=
              (Finset.sum_congr rfl fun s _ ↦ by
                simp only [reducedTracePairing_apply, mul_one]).trans (hexp_dual 1)
            rw [h1_sum, mul_one]; exact congrArg (a ⊗ₜ[R] ·) (op_unop c)
    | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, hw₁, hw₂]
  have hfaith : FaithfulSMul R ℍ[R,c₁,c₂,c₃] :=
    (faithfulSMul_iff_algebraMap_injective R ℍ[R,c₁,c₂,c₃]).mpr algebraMap_injective
  exact { eq_of_smul_eq_smul := hfaith.eq_of_smul_eq_smul
          bij := Function.bijective_iff_has_inverse.mpr ⟨θInv, hcomp_left, hcomp_right⟩ }

/-- `reducedTracePairing c₁ c₂ c₃` is unimodular iff `IsUnit (c₃ * discr c₁ c₂)`. -/
theorem isPerfPair_reducedTracePairing_iff_isUnit_discr (c₁ c₂ c₃ : R) :
    (reducedTracePairing c₁ c₂ c₃).IsPerfPair ↔ IsUnit (c₃ * QuadraticAlgebra.discr c₁ c₂) :=
  ⟨fun hp ↦ isUnit_discr_of_surjective_reducedTracePairing hp.bijective_left.surjective,
    isPerfPair_reducedTracePairing_of_isUnit_discr⟩

/-- Characteristic-free Azumaya equivalence with reduced-trace unimodularity. -/
theorem isAzumaya_iff_isPerfPair_reducedTracePairing (c₁ c₂ c₃ : R) :
    IsAzumaya R ℍ[R,c₁,c₂,c₃] ↔ (reducedTracePairing c₁ c₂ c₃).IsPerfPair :=
  ⟨fun hAz ↦ isPerfPair_reducedTracePairing_of_isUnit_discr
      (isUnit_discr_of_surjective_reducedTracePairing
        (surjective_reducedTracePairing_of_isAzumaya (hAz := hAz))),
    fun hp ↦ isAzumaya_of_isUnit_discr
      ((isPerfPair_reducedTracePairing_iff_isUnit_discr c₁ c₂ c₃).mp hp)⟩

/-- Characteristic-free Azumaya discriminant criterion on `ℍ[R,c₁,c₂,c₃]`. -/
theorem isAzumaya_iff_isUnit_discr (c₁ c₂ c₃ : R) :
    IsAzumaya R ℍ[R,c₁,c₂,c₃] ↔ IsUnit (c₃ * QuadraticAlgebra.discr c₁ c₂) :=
  (isAzumaya_iff_isPerfPair_reducedTracePairing c₁ c₂ c₃).trans
    (isPerfPair_reducedTracePairing_iff_isUnit_discr c₁ c₂ c₃)

/-- `IsAzumaya R ℍ[R,c₁,c₂,c₃]` iff both `c₃` and `QuadraticAlgebra.discr c₁ c₂` are units. -/
theorem isAzumaya_iff_isUnit_and (c₁ c₂ c₃ : R) :
    IsAzumaya R ℍ[R,c₁,c₂,c₃] ↔ IsUnit c₃ ∧ IsUnit (QuadraticAlgebra.discr c₁ c₂) :=
  (isAzumaya_iff_isUnit_discr c₁ c₂ c₃).trans IsUnit.mul_iff

/-- Characteristic-free three-way Azumaya equivalence (`List.TFAE`) on `ℍ[R,c₁,c₂,c₃]`. -/
theorem isAzumaya_tfae (c₁ c₂ c₃ : R) :
    List.TFAE [IsAzumaya R ℍ[R,c₁,c₂,c₃], (reducedTracePairing c₁ c₂ c₃).IsPerfPair,
      IsUnit (c₃ * QuadraticAlgebra.discr c₁ c₂)] := by
  tfae_have 1 ↔ 2 := isAzumaya_iff_isPerfPair_reducedTracePairing c₁ c₂ c₃
  tfae_have 2 ↔ 3 := isPerfPair_reducedTracePairing_iff_isUnit_discr c₁ c₂ c₃
  tfae_finish

private def threeParamMatrixBasis (c₁ c₂ : R) : Basis (Matrix (Fin 2) (Fin 2) R) c₁ c₂ 1 where
  i := Matrix.of ![![0, c₁], ![1, c₂]]
  j := Matrix.of ![![1, c₂], ![0, -1]]
  k := Matrix.of ![![0, -c₁], ![1, 0]]
  i_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two]; ring
  j_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two]
  i_mul_j := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Explicit characteristic-free `R`-algebra homomorphism `Ψ : ℍ[R,c₁,c₂,1] →ₐ[R] M₂(R)`. -/
def threeParamToMatrix (c₁ c₂ : R) : ℍ[R,c₁,c₂,1] →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (threeParamMatrixBasis c₁ c₂).liftHom

/-- Coordinate formula for `QuaternionAlgebra.threeParamToMatrix`. -/
@[simp, grind =]
theorem threeParamToMatrix_apply (c₁ c₂ : R) (x : ℍ[R,c₁,c₂,1]) :
    threeParamToMatrix c₁ c₂ x =
      Matrix.of ![![x.re + x.imJ, c₁ * x.imI + c₂ * x.imJ - c₁ * x.imK],
        ![x.imI + x.imK, x.re + c₂ * x.imI - x.imJ]] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [threeParamToMatrix, threeParamMatrixBasis, Basis.lift,
      Algebra.algebraMap_eq_smul_one, Matrix.one_fin_two]
  all_goals ring

/-- The matrix trace of `threeParamToMatrix c₁ c₂ x` equals `reducedTrace c₁ c₂ 1 x`. -/
@[grind =]
theorem trace_threeParamToMatrix (c₁ c₂ : R) (x : ℍ[R,c₁,c₂,1]) :
    (threeParamToMatrix c₁ c₂ x).trace = reducedTrace c₁ c₂ 1 x := by
  simp [Matrix.trace_fin_two]; ring

/-- The matrix determinant of `threeParamToMatrix c₁ c₂ x` equals `normForm c₁ c₂ 1 x`. -/
@[grind =]
theorem det_threeParamToMatrix (c₁ c₂ : R) (x : ℍ[R,c₁,c₂,1]) :
    (threeParamToMatrix c₁ c₂ x).det = normForm c₁ c₂ 1 x := by
  simp [Matrix.det_fin_two, normForm_apply_coordinates]; ring

/-- `4 × 4` matrix of `threeParamToMatrix c₁ c₂` in `(1, i, j, k)` and `(E₁₁, E₁₂, E₂₁, E₂₂)`. -/
theorem toMatrix_threeParamToMatrix (c₁ c₂ : R) :
    LinearMap.toMatrix (basisOneIJK c₁ c₂ 1)
      ((Matrix.stdBasis R (Fin 2) (Fin 2)).reindex finProdFinEquiv)
      (threeParamToMatrix c₁ c₂).toLinearMap =
      Matrix.of ![![1, 0, 1, 0], ![0, c₁, c₂, -c₁], ![0, 1, 0, 1], ![1, c₂, -1, 0]] := by
  have hrepr : ∀ (M : Matrix (Fin 2) (Fin 2) R) (p : Fin (2 * 2)),
      ((Matrix.stdBasis R (Fin 2) (Fin 2)).reindex finProdFinEquiv).repr M p =
        M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := fun _ _ ↦ by
    simp [Matrix.stdBasis]
  ext p q; rw [LinearMap.toMatrix_apply, hrepr]
  fin_cases p <;> fin_cases q <;>
    simp [bOne, bI, bJ, bK, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- Linear determinant `QuadraticAlgebra.discr c₁ c₂` of `threeParamToMatrix c₁ c₂`. -/
theorem det_toMatrix_threeParamToMatrix (c₁ c₂ : R) :
    (LinearMap.toMatrix (basisOneIJK c₁ c₂ 1)
      ((Matrix.stdBasis R (Fin 2) (Fin 2)).reindex finProdFinEquiv)
      (threeParamToMatrix c₁ c₂).toLinearMap).det =
      QuadraticAlgebra.discr c₁ c₂ := by
  rw [toMatrix_threeParamToMatrix, QuadraticAlgebra.discr_def]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; ring

private def threeParamMatrixInv (c₁ c₂ : R) (u : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    ℍ[R,c₁,c₂,1] :=
  ⟨(↑u⁻¹ : R) * ((2 * c₁ + c₂ ^ 2) * M 0 0 + 2 * c₁ * M 1 1 - c₂ * M 0 1 - c₁ * c₂ * M 1 0),
   (↑u⁻¹ : R) * (2 * M 0 1 + 2 * c₁ * M 1 0 - c₂ * (M 0 0 - M 1 1)),
   (↑u⁻¹ : R) * (2 * c₁ * M 0 0 - 2 * c₁ * M 1 1 + c₂ * M 0 1 + c₁ * c₂ * M 1 0),
   (↑u⁻¹ : R) * (c₂ * M 0 0 - 2 * M 0 1 + (2 * c₁ + c₂ ^ 2) * M 1 0 - c₂ * M 1 1)⟩

private lemma threeParamMatrixInv_leftInverse (c₁ c₂ : R) (u : Rˣ)
    (hu : (u : R) = QuadraticAlgebra.discr c₁ c₂) :
    Function.LeftInverse (threeParamMatrixInv c₁ c₂ u) (threeParamToMatrix c₁ c₂) := fun x ↦ by
  have hd : (↑u⁻¹ : R) * (c₂ ^ 2 + 4 * c₁) = 1 := by
    rw [← QuadraticAlgebra.discr_def, ← hu, Units.inv_mul]
  ext <;> simp only [threeParamMatrixInv, threeParamToMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination x.re * hd
  · linear_combination x.imI * hd
  · linear_combination x.imJ * hd
  · linear_combination x.imK * hd

private lemma threeParamMatrixInv_rightInverse (c₁ c₂ : R) (u : Rˣ)
    (hu : (u : R) = QuadraticAlgebra.discr c₁ c₂) :
    Function.RightInverse (threeParamMatrixInv c₁ c₂ u) (threeParamToMatrix c₁ c₂) := fun M ↦ by
  have hd : (↑u⁻¹ : R) * (c₂ ^ 2 + 4 * c₁) = 1 := by
    rw [← QuadraticAlgebra.discr_def, ← hu, Units.inv_mul]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [threeParamMatrixInv, threeParamToMatrix_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination M 0 0 * hd
  · linear_combination M 0 1 * hd
  · linear_combination M 1 0 * hd
  · linear_combination M 1 1 * hd

/-- Explicit characteristic-free `R`-algebra isomorphism `ℍ[R,c₁,c₂,1] ≃ₐ[R] M₂(R)` when
`IsUnit (QuadraticAlgebra.discr c₁ c₂)` (with no hypothesis on `2`). -/
noncomputable def threeParamEquivMatrix (c₁ c₂ : R) (hu : IsUnit (QuadraticAlgebra.discr c₁ c₂)) :
    ℍ[R,c₁,c₂,1] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  { threeParamToMatrix c₁ c₂ with
    invFun := threeParamMatrixInv c₁ c₂ hu.unit
    left_inv := threeParamMatrixInv_leftInverse c₁ c₂ hu.unit hu.unit_spec
    right_inv := threeParamMatrixInv_rightInverse c₁ c₂ hu.unit hu.unit_spec }

/-- Underlying algebra homomorphism of `QuaternionAlgebra.threeParamEquivMatrix`. -/
theorem threeParamEquivMatrix_def (c₁ c₂ : R) (hu : IsUnit (QuadraticAlgebra.discr c₁ c₂))
    (x : ℍ[R,c₁,c₂,1]) : threeParamEquivMatrix c₁ c₂ hu x = threeParamToMatrix c₁ c₂ x := by rfl

/-- Explicit `2 × 2` matrix formula for `QuaternionAlgebra.threeParamEquivMatrix`. -/
@[simp, grind =]
theorem threeParamEquivMatrix_apply (c₁ c₂ : R) (hu : IsUnit (QuadraticAlgebra.discr c₁ c₂))
    (x : ℍ[R,c₁,c₂,1]) :
    threeParamEquivMatrix c₁ c₂ hu x =
      Matrix.of ![![x.re + x.imJ, c₁ * x.imI + c₂ * x.imJ - c₁ * x.imK],
        ![x.imI + x.imK, x.re + c₂ * x.imI - x.imJ]] :=
  threeParamToMatrix_apply c₁ c₂ x

/-- Explicit coordinate formula for `(threeParamEquivMatrix c₁ c₂ hu).symm`. -/
@[simp, grind =]
theorem threeParamEquivMatrix_symm_apply (c₁ c₂ : R) (hu : IsUnit (QuadraticAlgebra.discr c₁ c₂))
    (M : Matrix (Fin 2) (Fin 2) R) :
    (threeParamEquivMatrix c₁ c₂ hu).symm M =
      ⟨(↑hu.unit⁻¹ : R) *
          ((2 * c₁ + c₂ ^ 2) * M 0 0 + 2 * c₁ * M 1 1 - c₂ * M 0 1 - c₁ * c₂ * M 1 0),
       (↑hu.unit⁻¹ : R) * (2 * M 0 1 + 2 * c₁ * M 1 0 - c₂ * (M 0 0 - M 1 1)),
       (↑hu.unit⁻¹ : R) * (2 * c₁ * M 0 0 - 2 * c₁ * M 1 1 + c₂ * M 0 1 + c₁ * c₂ * M 1 0),
       (↑hu.unit⁻¹ : R) *
          (c₂ * M 0 0 - 2 * M 0 1 + (2 * c₁ + c₂ ^ 2) * M 1 0 - c₂ * M 1 1)⟩ := by rfl

/-- `threeParamToMatrix c₁ c₂` is bijective iff `IsUnit (QuadraticAlgebra.discr c₁ c₂)`. -/
theorem bijective_threeParamToMatrix_iff_isUnit_discr (c₁ c₂ : R) :
    Function.Bijective (threeParamToMatrix c₁ c₂) ↔ IsUnit (QuadraticAlgebra.discr c₁ c₂) := by
  refine ⟨fun hbij ↦ ?_, fun hu ↦ (threeParamEquivMatrix c₁ c₂ hu).bijective⟩
  let e := LinearEquiv.ofBijective (threeParamToMatrix c₁ c₂).toLinearMap hbij
  let b₁ := basisOneIJK c₁ c₂ 1
  let b₂ := (Matrix.stdBasis R (Fin 2) (Fin 2)).reindex finProdFinEquiv
  have hmul : LinearMap.toMatrix b₁ b₂ (threeParamToMatrix c₁ c₂).toLinearMap *
      LinearMap.toMatrix b₂ b₁ e.symm.toLinearMap = 1 := by
    have he : e.toLinearMap = (threeParamToMatrix c₁ c₂).toLinearMap := rfl
    rw [← he, ← LinearMap.toMatrix_comp, e.comp_symm, LinearMap.toMatrix_id]
  have hdet : IsUnit (LinearMap.toMatrix b₁ b₂ (threeParamToMatrix c₁ c₂).toLinearMap).det :=
    IsUnit.of_mul_eq_one (LinearMap.toMatrix b₂ b₁ e.symm.toLinearMap).det
      (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  rwa [det_toMatrix_threeParamToMatrix] at hdet

/-! ### 5. Arithmetic contrast witnesses over `ℤ` -/
/-- Arithmetic contrast on Hamilton's integral quaternion ring `ℍ[ℤ] = ℍ[ℤ,-1,0,-1]`:
`reducedTrace` is a symmetric Frobenius functional (`c₃ * discr = 4` is regular), `ℍ[ℤ]` is not
Azumaya over `ℤ` (`4 ∉ ℤˣ`), and `reTracePairing` is unimodular (`(-1) * (-1) = 1 ∈ ℤˣ`). -/
theorem hamilton_int_frobenius_not_azumaya :
    (reducedTrace (-1 : ℤ) 0 (-1)).IsSymmetricFrobeniusFunctional ∧
      ¬ IsAzumaya ℤ ℍ[ℤ] ∧
      (reTracePairing (-1 : ℤ) (-1)).IsPerfPair := by
  have hd : (-1 : ℤ) * QuadraticAlgebra.discr (-1 : ℤ) 0 = 4 := by simp [QuadraticAlgebra.discr_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [isSymmetricFrobeniusFunctional_reducedTrace_iff, hd]; exact IsRegular.of_ne_zero (by decide)
  · change ¬ IsAzumaya ℤ ℍ[ℤ,-1,0,-1]
    rw [isAzumaya_iff_isUnit_discr, hd, Int.isUnit_iff]; omega
  · rw [isPerfPair_reTracePairing_iff]; norm_num

/-- Arithmetic witness on the unramified integral three-parameter quaternion algebra `ℍ[ℤ,0,1,1]`:
it is an Azumaya `ℤ`-algebra and splits explicitly over `ℤ` as `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem unramified_int_azumaya_split :
    IsAzumaya ℤ ℍ[ℤ,0,1,1] ∧ Nonempty (ℍ[ℤ,0,1,1] ≃ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ) := by
  have hu : IsUnit (QuadraticAlgebra.discr (0 : ℤ) 1) := by
    rw [QuadraticAlgebra.discr_def]; norm_num
  exact ⟨(isAzumaya_iff_isUnit_discr (0 : ℤ) 1 1).mpr (by simpa using hu),
    ⟨threeParamEquivMatrix 0 1 hu⟩⟩
end AzumayaAndSplitting
end QuaternionAlgebra
