module

public import PaperLib.RingTheory.Etale.Separable
public import TauCeti.Algebra.QuadraticAlgebra.Etale

/-!
# Frobenius Pairings, Casimir Elements, Different, Trace Duality, and Separability

This module develops the characteristic-free Frobenius, different, and separability theory of
general rank-two quadratic algebras `QuadraticAlgebra R a b = R[X] / (X² - b X - a)` over any
commutative ring `R`:

1. **The different element (`QuadraticAlgebra.different`, `QuadraticAlgebra.differentUnit`)**:
   `δ = ω - star ω = ⟨-b, 2⟩`, satisfying `star δ = -δ`, `trace δ = 0`, `norm δ = -discr a b`,
   `δ ^ 2 = algebraMap R _ (discr a b)`, `z - star z = z.im • δ`, regularity equivalence
   `different a b ∈ A⁰ ↔ discr a b ∈ R⁰`, and `IsUnit (different a b) ↔ IsUnit (discr a b)`.
2. **Unconditional imaginary-part Frobenius structure (`QuadraticAlgebra.imPairing`,
   `QuadraticAlgebra.imDualEquiv`, `QuadraticAlgebra.imDualBasis`, `QuadraticAlgebra.imCasimir`)**:
   `(x, y) ↦ (x * y).im` has Gram matrix `Matrix.of ![![0, 1], ![1, b]]` of determinant `-1`,
   making `imₗ a b` unconditionally a symmetric Frobenius functional and `imPairing a b` a perfect
   pairing, with dual basis `(ω - b, 1)` and Casimir element `imCasimir a b` contracting to
   `different a b`.
3. **Trace bilinear pairing and discriminant Frobenius criterion (`QuadraticAlgebra.tracePairing`,
   `QuadraticAlgebra.traceDualEquiv`, `QuadraticAlgebra.traceDualBasis`)**:
   `(x, y) ↦ trace (x * y)` agrees with `Algebra.traceForm`, has Gram determinant `discr a b`, is
   Frobenius / nondegenerate iff `IsRegular (discr a b)`, and is perfect iff `IsUnit (discr a b)`.
4. **Explicit separability idempotent and five-way étale equivalence
   (`QuadraticAlgebra.separabilityIdempotent`, `QuadraticAlgebra.etale_tfae`)**:
   `e = (discr a b)⁻¹ • ((different a b ⊗ₜ 1) * imCasimir a b)` coincides with the trace-dual
   Casimir sum `∑ i, basis a b i ⊗ₜ traceDualBasis hu i` and is the unique separability idempotent,
   establishing the five-way equivalence between unit discriminant, étaleness, Auslander–Goldman
   separability, perfection of `tracePairing a b`, and invertibility of `lmul' R (imCasimir a b)`,
   witnessed over `ℤ` and `ZMod 2`.

## Main declarations

* `QuadraticAlgebra.different`, `QuadraticAlgebra.differentUnit`,
  `QuadraticAlgebra.different_mem_nonZeroDivisors_iff`, `QuadraticAlgebra.isUnit_different_iff`:
  different element `ω - star ω`, regularity, and explicit unit inverse.
* `QuadraticAlgebra.imPairing`, `QuadraticAlgebra.isSymmetricFrobeniusFunctional_imₗ`,
  `QuadraticAlgebra.isPerfPair_imPairing`, `QuadraticAlgebra.imDualEquiv`,
  `QuadraticAlgebra.imDualBasis`, `QuadraticAlgebra.imCasimir`: unconditional Frobenius duality.
* `QuadraticAlgebra.tracePairing`, `QuadraticAlgebra.tracePairing_eq_traceForm`,
  `QuadraticAlgebra.isFrobeniusFunctional_trace_iff`,
  `QuadraticAlgebra.nondegenerate_tracePairing_iff`, `QuadraticAlgebra.isPerfPair_tracePairing_iff`,
  `QuadraticAlgebra.traceDualEquiv`, `QuadraticAlgebra.traceDualBasis`: trace pairing duality.
* `QuadraticAlgebra.separabilityIdempotent`,
  `QuadraticAlgebra.isSeparabilityIdempotent_separabilityIdempotent`,
  `QuadraticAlgebra.etale_tfae`, `QuadraticAlgebra.isSeparableAlgebra_iff_isUnit_discr`:
  separability idempotent and five-way étale equivalence.
* `QuadraticAlgebra.gaussian_int_trace_frobenius_not_etale`,
  `QuadraticAlgebra.split_int_etale_separable`, `QuadraticAlgebra.dual_int_trace_not_frobenius`,
  `QuadraticAlgebra.zmod_two_artinSchreier_etale_and_inseparable`: concrete witnesses.
-/

public section

open scoped nonZeroDivisors TensorProduct

namespace QuadraticAlgebra

/-! ### 0. The different element `δ = ω - star ω` -/

section Different

variable {R : Type*} [CommRing R]

/-- The different element `δ(a, b) = ω - star ω = -b + 2 ω` of `QuadraticAlgebra R a b`. -/
def different (a b : R) : QuadraticAlgebra R a b := ω - star ω

/-- Defining identity `different a b = ω - star ω`. -/
theorem different_def (a b : R) : different a b = (ω : QuadraticAlgebra R a b) - star ω := by rfl

/-- The real coordinate of `different a b` is `-b`. -/
@[simp, grind =]
theorem re_different (a b : R) : (different a b).re = -b := by simp [different_def]

/-- The imaginary coordinate of `different a b` is `2`. -/
@[simp, grind =]
theorem im_different (a b : R) : (different a b).im = 2 := by simp [different_def]; norm_num

/-- Quadratic conjugation negates `different a b`. -/
@[simp, grind =]
theorem star_different (a b : R) : star (different a b) = -different a b := by
  rw [different_def, star_sub, star_star, neg_sub]

/-- The quadratic trace of `different a b` is `0`. -/
@[simp, grind =]
theorem trace_different (a b : R) : trace (different a b) = 0 := by
  rw [trace_def, re_different, im_different]; ring

/-- The quadratic norm of `different a b` is `-discr a b`. -/
@[simp, grind =]
theorem norm_different (a b : R) : norm (different a b) = -discr a b := by
  rw [norm_def, re_different, im_different, discr_def]; ring

/-- The square of `different a b` is the scalar image of `discr a b`. -/
@[simp, grind =]
theorem different_sq (a b : R) :
    (different a b) ^ 2 = algebraMap R (QuadraticAlgebra R a b) (discr a b) :=
  (algebraMap_discr a b).symm

/-- For every `z`, `z - star z` equals `z.im • different a b`. -/
theorem sub_star_eq_im_smul_different {a b : R} (z : QuadraticAlgebra R a b) :
    z - star z = z.im • different a b := sub_star z

/-- `different a b` is a non-zero-divisor iff `discr a b` is a non-zero-divisor in `R`. -/
@[simp]
theorem different_mem_nonZeroDivisors_iff {a b : R} :
    different a b ∈ (QuadraticAlgebra R a b)⁰ ↔ discr a b ∈ R⁰ := by
  rw [← norm_mem_nonZeroDivisors_iff, norm_different]
  simp only [_root_.mem_nonZeroDivisors_iff, mul_neg, neg_mul, neg_eq_zero]

/-- `different a b` is regular iff `discr a b` is regular in `R`. -/
theorem isRegular_different_iff {a b : R} : IsRegular (different a b) ↔ IsRegular (discr a b) := by
  rw [isRegular_iff_mem_nonZeroDivisors, isRegular_iff_mem_nonZeroDivisors,
    different_mem_nonZeroDivisors_iff]

/-- `different a b` is a unit iff `discr a b` is a unit in `R`. -/
@[simp]
theorem isUnit_different_iff {a b : R} : IsUnit (different a b) ↔ IsUnit (discr a b) := by
  rw [isUnit_iff_norm_isUnit, norm_different, IsUnit.neg_iff]

/-- Explicit unit structure on `different a b` when `IsUnit (discr a b)`, with inverse
`(↑h.unit⁻¹ : R) • different a b`. -/
noncomputable def differentUnit {a b : R} (h : IsUnit (discr a b)) :
    (QuadraticAlgebra R a b)ˣ where
  val := different a b
  inv := (↑h.unit⁻¹ : R) • different a b
  val_inv := by
    rw [Algebra.mul_smul_comm, ← sq, different_sq, Algebra.smul_def, ← map_mul,
      h.val_inv_mul, map_one]
  inv_val := by
    rw [Algebra.smul_mul_assoc, ← sq, different_sq, Algebra.smul_def, ← map_mul,
      h.val_inv_mul, map_one]

/-- The underlying element of `differentUnit h` is `different a b`. -/
@[simp, grind =]
theorem coe_differentUnit {a b : R} (h : IsUnit (discr a b)) :
    (differentUnit h : QuadraticAlgebra R a b) = different a b := by rfl

/-- The underlying element of `(differentUnit h)⁻¹` is `(↑h.unit⁻¹ : R) • different a b`. -/
@[simp, grind =]
theorem coe_differentUnit_inv {a b : R} (h : IsUnit (discr a b)) :
    (↑(differentUnit h)⁻¹ : QuadraticAlgebra R a b) = (↑h.unit⁻¹ : R) • different a b := by rfl

end Different

/-! ### 1. Unconditional imaginary-part Frobenius pairing, dual basis, and Casimir element -/

section ImFrobenius

variable {R : Type*} [CommRing R]

/-- The `R`-bilinear Frobenius pairing `(x, y) ↦ (x * y).im` on `QuadraticAlgebra R a b`. -/
def imPairing (a b : R) : LinearMap.BilinForm R (QuadraticAlgebra R a b) :=
  (LinearMap.mul R (QuadraticAlgebra R a b)).compr₂ (imₗ a b)

/-- Structural definition of `QuadraticAlgebra.imPairing` via `LinearMap.compr₂`. -/
theorem imPairing_def (a b : R) :
    imPairing a b = (LinearMap.mul R (QuadraticAlgebra R a b)).compr₂ (imₗ a b) := by rfl

/-- Evaluation of `QuadraticAlgebra.imPairing` on a pair of elements. -/
@[simp, grind =]
theorem imPairing_apply (a b : R) (x y : QuadraticAlgebra R a b) :
    imPairing a b x y = (x * y).im := by rfl

/-- Explicit coordinate expansion of `imPairing a b x y`. -/
theorem imPairing_coords (a b : R) (x y : QuadraticAlgebra R a b) :
    imPairing a b x y = x.re * y.im + x.im * y.re + b * x.im * y.im := by
  simp only [imPairing_apply, im_mul]

/-- Symmetry of `imPairing` on `QuadraticAlgebra R a b`. -/
theorem imPairing_comm {a b : R} (x y : QuadraticAlgebra R a b) :
    imPairing a b x y = imPairing a b y x := by
  rw [imPairing_apply, imPairing_apply, mul_comm]

/-- `imPairing a b` is a symmetric `R`-bilinear form. -/
theorem isSymm_imPairing (a b : R) : (imPairing a b).IsSymm :=
  ⟨imPairing_comm⟩

/-- Flipping the arguments of `imPairing a b` leaves it unchanged. -/
@[simp, grind =]
theorem flip_imPairing (a b : R) : (imPairing a b).flip = imPairing a b := by
  ext x y
  exact imPairing_comm y x

/-- Associativity of `imPairing` with multiplication on `QuadraticAlgebra R a b`. -/
theorem imPairing_mul_left {a b : R} (x y z : QuadraticAlgebra R a b) :
    imPairing a b (x * y) z = imPairing a b x (y * z) := by
  simp only [imPairing_apply, mul_assoc]

/-- Gram matrix `Matrix.of ![![0, 1], ![1, b]]` of `imPairing a b` in the basis `basis a b`. -/
theorem toMatrix_imPairing (a b : R) :
    LinearMap.BilinForm.toMatrix (basis a b) (imPairing a b) =
      Matrix.of ![![0, 1], ![1, b]] := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- The Gram determinant of `imPairing a b` in `basis a b` is identically `-1`. -/
theorem det_toMatrix_imPairing (a b : R) :
    (LinearMap.BilinForm.toMatrix (basis a b) (imPairing a b)).det = -1 := by
  rw [toMatrix_imPairing, Matrix.det_fin_two]
  simp

/-- Explicit `R`-linear self-duality `QuadraticAlgebra R a b ≃ₗ[R] Module.Dual R _` induced by
`imPairing a b`, with explicit inverse `f ↦ ⟨f ω - b * f 1, f 1⟩`. -/
def imDualEquiv (a b : R) :
    QuadraticAlgebra R a b ≃ₗ[R] Module.Dual R (QuadraticAlgebra R a b) :=
  LinearEquiv.ofLinearMap
    (imPairing a b)
    { toFun := fun f ↦ ⟨f ω - b * f 1, f 1⟩
      map_add' := fun f g ↦ by ext <;> simp; ring
      map_smul' := fun r f ↦ by ext <;> simp; ring }
    (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
      calc
        imPairing a b ⟨f ω - b * f 1, f 1⟩ y
            = y.re * f 1 + y.im * f ω := by
              rw [imPairing_coords]
              simp only
              ring
        _ = f (y.re • (1 : QuadraticAlgebra R a b) + y.im • ω) := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = f y := congrArg f (re_smul_add_im_smul y))
    (LinearMap.ext fun x ↦ by
      ext
      · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          imPairing_coords, re_omega, im_omega, re_one, im_one]
        ring
      · simp)

/-- Underlying linear map of `QuadraticAlgebra.imDualEquiv`. -/
theorem imDualEquiv_def (a b : R) (x : QuadraticAlgebra R a b) :
    imDualEquiv a b x = imPairing a b x := by rfl

/-- Evaluation of `QuadraticAlgebra.imDualEquiv` on elements. -/
@[simp, grind =]
theorem imDualEquiv_apply (a b : R) (x y : QuadraticAlgebra R a b) :
    imDualEquiv a b x y = (x * y).im := by rfl

/-- Explicit coordinate formula for the inverse of `QuadraticAlgebra.imDualEquiv`. -/
@[simp, grind =]
theorem imDualEquiv_symm_apply (a b : R) (f : Module.Dual R (QuadraticAlgebra R a b)) :
    (imDualEquiv a b).symm f = ⟨f ω - b * f 1, f 1⟩ := by rfl

/-- `QuadraticAlgebra.imDualEquiv` is an isomorphism of right `QuadraticAlgebra R a b`-modules:
`imDualEquiv a b (x * c) = DomMulAct.mk c • imDualEquiv a b x`. -/
theorem imDualEquiv_mul (a b : R) (x c : QuadraticAlgebra R a b) :
    imDualEquiv a b (x * c) = DomMulAct.mk c • imDualEquiv a b x := by
  ext y
  simp [DomMulAct.smul_linearMap_apply, mul_assoc]

/-- Over any commutative ring `R`, `imPairing a b` is unconditionally a perfect pairing. -/
instance isPerfPair_imPairing (a b : R) : (imPairing a b).IsPerfPair where
  bijective_left := (imDualEquiv a b).bijective
  bijective_right := (flip_imPairing a b).symm ▸ (imDualEquiv a b).bijective

/-- Over any commutative ring `R`, `imₗ a b` is unconditionally a Frobenius functional on
`QuadraticAlgebra R a b`. -/
theorem isFrobeniusFunctional_imₗ (a b : R) : (imₗ a b).IsFrobeniusFunctional := by
  rw [LinearMap.isFrobeniusFunctional_iff]
  have hinj : Function.Injective (imDualEquiv a b) := (imDualEquiv a b).injective
  refine ⟨fun x hx ↦ hinj (LinearMap.ext fun y ↦ by simpa using hx y),
    fun y hy ↦ hinj (LinearMap.ext fun x ↦ by simpa [mul_comm] using hy x)⟩

/-- Over any commutative ring `R`, `imₗ a b` is unconditionally a symmetric Frobenius functional on
`QuadraticAlgebra R a b`. -/
theorem isSymmetricFrobeniusFunctional_imₗ (a b : R) :
    (imₗ a b).IsSymmetricFrobeniusFunctional :=
  ⟨isFrobeniusFunctional_imₗ a b, fun x y ↦ by rw [mul_comm]⟩

/-- `QuadraticAlgebra.imDualEquiv` agrees with Mathlib's `LinearMap.toPerfPair` attached to
`imPairing a b`. -/
theorem imDualEquiv_eq_toPerfPair (a b : R) :
    imDualEquiv a b = (imPairing a b).toPerfPair := by
  ext x y
  rfl

/-- Explicit `R`-basis `(ω - b, 1)` of `QuadraticAlgebra R a b` dual to `basis a b = (1, ω)` under
`imPairing a b`. -/
noncomputable def imDualBasis (a b : R) : Module.Basis (Fin 2) R (QuadraticAlgebra R a b) :=
  (basis a b).dualBasis.map (imDualEquiv a b).symm

/-- Structural definition of `QuadraticAlgebra.imDualBasis`. -/
theorem imDualBasis_def (a b : R) :
    imDualBasis a b = (basis a b).dualBasis.map (imDualEquiv a b).symm := by rfl

/-- Zeroth vector of `imDualBasis a b` is `⟨-b, 1⟩ = ω - algebraMap R _ b`. -/
@[simp, grind =]
theorem imDualBasis_zero (a b : R) : imDualBasis a b 0 = ⟨-b, 1⟩ := by
  ext <;> simp [imDualBasis_def]

/-- `imDualBasis a b 0` expressed in terms of `ω` and `algebraMap`. -/
theorem imDualBasis_zero_eq_omega_sub (a b : R) :
    imDualBasis a b 0 = ω - algebraMap R (QuadraticAlgebra R a b) b := by
  ext <;> simp

/-- First vector of `imDualBasis a b` is `1`. -/
@[simp, grind =]
theorem imDualBasis_one (a b : R) : imDualBasis a b 1 = 1 := by
  ext <;> simp [imDualBasis_def]

/-- Biorthogonality `imPairing a b (basis a b i) (imDualBasis a b j) = δ_{ij}`. -/
@[grind =]
theorem imPairing_basis_imDualBasis (a b : R) (i j : Fin 2) :
    imPairing a b (basis a b i) (imDualBasis a b j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- `imDualEquiv a b` sends `imDualBasis a b i` to the algebraic dual basis vector
`(basis a b).dualBasis i`. -/
theorem imDualEquiv_imDualBasis (a b : R) (i : Fin 2) :
    imDualEquiv a b (imDualBasis a b i) = (basis a b).dualBasis i := by
  rw [imDualBasis_def, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- Dual-basis expansion of the inverse of `QuadraticAlgebra.imDualEquiv`:
`(imDualEquiv a b).symm f = f 1 • imDualBasis a b 0 + f ω • imDualBasis a b 1`. -/
theorem imDualEquiv_symm_eq_sum_imDualBasis (a b : R)
    (f : Module.Dual R (QuadraticAlgebra R a b)) :
    (imDualEquiv a b).symm f = f 1 • imDualBasis a b 0 + f ω • imDualBasis a b 1 := by
  ext <;> simp [sub_eq_add_neg]; ring

/-- Universal Frobenius Casimir element `1 ⊗ₜ ω + ω ⊗ₜ 1 - b • (1 ⊗ₜ 1)` in
`QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b` associated to `imPairing a b`. -/
noncomputable def imCasimir (a b : R) :
    QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b :=
  (1 : QuadraticAlgebra R a b) ⊗ₜ[R] ω + ω ⊗ₜ[R] (1 : QuadraticAlgebra R a b) -
    b • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b))

/-- Structural definition of `QuadraticAlgebra.imCasimir`. -/
theorem imCasimir_def (a b : R) :
    imCasimir a b =
      (1 : QuadraticAlgebra R a b) ⊗ₜ[R] ω + ω ⊗ₜ[R] (1 : QuadraticAlgebra R a b) -
        b • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) := by rfl

/-- `imCasimir a b` is the canonical Casimir sum `∑ i, basis a b i ⊗ₜ imDualBasis a b i`. -/
theorem imCasimir_eq_sum_basis (a b : R) :
    imCasimir a b = ∑ i : Fin 2, basis a b i ⊗ₜ[R] imDualBasis a b i := by
  rw [Fin.sum_univ_two, basis_apply_zero, basis_apply_one, imDualBasis_zero_eq_omega_sub,
    imDualBasis_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, imCasimir_def]
  abel

/-- `imCasimir a b` is symmetric under swapping the tensor factors. -/
@[simp, grind =]
theorem comm_imCasimir (a b : R) :
    Algebra.TensorProduct.comm R (QuadraticAlgebra R a b) (QuadraticAlgebra R a b)
        (imCasimir a b) =
      imCasimir a b := by
  rw [imCasimir_def, map_sub, map_add, map_smul, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm (ω ⊗ₜ[R] 1)]

/-- Bimodule centrality of `imCasimir a b`: `(z ⊗ₜ 1) * imCasimir a b = (1 ⊗ₜ z) * imCasimir a b`
for every `z : QuadraticAlgebra R a b`. -/
theorem tmul_one_mul_imCasimir_eq_one_tmul_mul {a b : R} (z : QuadraticAlgebra R a b) :
    (z ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) * imCasimir a b =
      ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] z) * imCasimir a b := by
  have hω : ((ω : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) * imCasimir a b =
      ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] ω) * imCasimir a b := by
    rw [imCasimir_def, mul_sub, mul_add, mul_sub, mul_add, mul_smul_comm, mul_smul_comm]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, omega_mul_omega_eq_add,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    abel
  rw [← re_smul_add_im_smul z, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, hω]

/-- Contracting `imCasimir a b` along multiplication yields `2 • ω - algebraMap R _ b`. -/
@[simp, grind =]
theorem lmul'_imCasimir (a b : R) :
    Algebra.TensorProduct.lmul' R (imCasimir a b) =
      2 • (ω : QuadraticAlgebra R a b) - algebraMap R (QuadraticAlgebra R a b) b := by
  rw [imCasimir_def, map_sub, map_add, map_smul, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
    one_mul, mul_one, mul_one, two_smul, Algebra.algebraMap_eq_smul_one]

/-- The contracted Frobenius Casimir element `lmul' R (imCasimir a b)` equals `different a b`. -/
theorem lmul'_imCasimir_eq_different (a b : R) :
    Algebra.TensorProduct.lmul' R (imCasimir a b) = different a b := by
  rw [lmul'_imCasimir, different_def]; ext <;> simp [two_smul]

/-- The contracted Frobenius Casimir element `lmul' R (imCasimir a b)` equals `ω - star ω`. -/
theorem lmul'_imCasimir_eq_omega_sub_star (a b : R) :
    Algebra.TensorProduct.lmul' R (imCasimir a b) = (ω : QuadraticAlgebra R a b) - star ω :=
  lmul'_imCasimir_eq_different a b

/-- The square of the contracted Frobenius Casimir element `lmul' R (imCasimir a b)` is the
discriminant `algebraMap R _ (discr a b)`. -/
theorem lmul'_imCasimir_sq (a b : R) :
    (Algebra.TensorProduct.lmul' R (imCasimir a b)) ^ 2 =
      algebraMap R (QuadraticAlgebra R a b) (discr a b) := by
  rw [lmul'_imCasimir_eq_omega_sub_star, algebraMap_discr]

end ImFrobenius

/-! ### 2. Trace bilinear pairing, Gram determinant, and Frobenius/perfection criteria -/

section TraceFrobenius

variable {R : Type*} [CommRing R]

/-- The `R`-bilinear trace pairing `(x, y) ↦ trace (x * y)` on `QuadraticAlgebra R a b`. -/
def tracePairing (a b : R) : LinearMap.BilinForm R (QuadraticAlgebra R a b) :=
  (LinearMap.mul R (QuadraticAlgebra R a b)).compr₂ trace

/-- Structural definition of `QuadraticAlgebra.tracePairing` via `LinearMap.compr₂`. -/
theorem tracePairing_def (a b : R) :
    tracePairing a b = (LinearMap.mul R (QuadraticAlgebra R a b)).compr₂ trace := by rfl

/-- Evaluation of `QuadraticAlgebra.tracePairing` on a pair of elements. -/
@[simp, grind =]
theorem tracePairing_apply (a b : R) (x y : QuadraticAlgebra R a b) :
    tracePairing a b x y = trace (x * y) := by rfl

/-- Explicit coordinate expansion of `tracePairing a b x y`. -/
theorem tracePairing_coords (a b : R) (x y : QuadraticAlgebra R a b) :
    tracePairing a b x y =
      2 * x.re * y.re + b * (x.re * y.im + x.im * y.re) + (2 * a + b ^ 2) * x.im * y.im := by
  simp only [tracePairing_apply, trace_def, re_mul, im_mul]
  ring

/-- `tracePairing a b` coincides with Mathlib's `Algebra.traceForm R (QuadraticAlgebra R a b)`. -/
theorem tracePairing_eq_traceForm (a b : R) :
    tracePairing a b = Algebra.traceForm R (QuadraticAlgebra R a b) := by
  ext x y
  rw [tracePairing_apply, Algebra.traceForm_apply, Algebra.trace_quadraticAlgebra_apply]

/-- Symmetry of `tracePairing` on `QuadraticAlgebra R a b`. -/
theorem tracePairing_comm {a b : R} (x y : QuadraticAlgebra R a b) :
    tracePairing a b x y = tracePairing a b y x := by
  rw [tracePairing_apply, tracePairing_apply, mul_comm]

/-- `tracePairing a b` is a symmetric `R`-bilinear form. -/
theorem isSymm_tracePairing (a b : R) : (tracePairing a b).IsSymm :=
  ⟨tracePairing_comm⟩

/-- Flipping the arguments of `tracePairing a b` leaves it unchanged. -/
@[simp, grind =]
theorem flip_tracePairing (a b : R) : (tracePairing a b).flip = tracePairing a b := by
  ext x y
  exact tracePairing_comm y x

/-- Associativity of `tracePairing` with multiplication on `QuadraticAlgebra R a b`. -/
theorem tracePairing_mul_left {a b : R} (x y z : QuadraticAlgebra R a b) :
    tracePairing a b (x * y) z = tracePairing a b x (y * z) := by
  simp only [tracePairing_apply, mul_assoc]

/-- Gram matrix `Matrix.of ![![2, b], ![b, 2 * a + b ^ 2]]` of `tracePairing a b` in `basis a b`. -/
theorem toMatrix_tracePairing (a b : R) :
    LinearMap.BilinForm.toMatrix (basis a b) (tracePairing a b) =
      Matrix.of ![![2, b], ![b, 2 * a + b ^ 2]] := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [trace_def]
  ring

/-- The Gram determinant of `tracePairing a b` in `basis a b` equals `discr a b`. -/
theorem det_toMatrix_tracePairing (a b : R) :
    (LinearMap.BilinForm.toMatrix (basis a b) (tracePairing a b)).det = discr a b := by
  rw [toMatrix_tracePairing, Matrix.det_fin_two, discr_def]
  simp
  ring

/-- Characteristic-free Frobenius criterion for `trace`: `trace` is a Frobenius functional on
`QuadraticAlgebra R a b` iff `IsRegular (discr a b)`. -/
theorem isFrobeniusFunctional_trace_iff (a b : R) :
    (trace : QuadraticAlgebra R a b →ₗ[R] R).IsFrobeniusFunctional ↔ IsRegular (discr a b) := by
  rw [LinearMap.isFrobeniusFunctional_iff]
  refine ⟨fun ⟨hleft, _⟩ ↦ ?_, fun hreg ↦ ?_⟩
  · rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
    intro r hr
    have hd : r * (b ^ 2 + 4 * a) = 0 := by rwa [← discr_def]
    by_cases hw1 : (⟨r * b, -(2 * r)⟩ : QuadraticAlgebra R a b) = 0
    · by_cases hw2 : (⟨r * (2 * a + b ^ 2), -(r * b)⟩ : QuadraticAlgebra R a b) = 0
      · have h2r : 2 * r = 0 := by simpa using neg_eq_zero.mp (congrArg im hw1)
        have hrb : r * b = 0 := congrArg re hw1
        refine congrArg re (hleft ⟨r, 0⟩ fun y ↦ ?_)
        change tracePairing a b ⟨r, 0⟩ y = 0
        rw [tracePairing_coords]
        linear_combination y.re * h2r + y.im * hrb
      · refine (hw2 (hleft ⟨r * (2 * a + b ^ 2), -(r * b)⟩ fun y ↦ ?_)).elim
        change tracePairing a b _ y = 0
        rw [tracePairing_coords]
        linear_combination y.re * hd
    · refine (hw1 (hleft ⟨r * b, -(2 * r)⟩ fun y ↦ ?_)).elim
      change tracePairing a b _ y = 0
      rw [tracePairing_coords]
      linear_combination -(y.im * hd)
  · have hleft : ∀ x : QuadraticAlgebra R a b, (∀ y, trace (x * y) = 0) → x = 0 := fun x hx ↦ by
      have h0 : 2 * x.re + b * x.im = 0 := by simpa [trace_def] using hx 1
      have h1 : b * x.re + (2 * a + b ^ 2) * x.im = 0 := by
        have hω := hx ω
        change tracePairing a b x ω = 0 at hω
        rw [tracePairing_coords] at hω
        simpa using hω
      have hre : x.re * discr a b = 0 := by
        rw [discr_def]
        linear_combination (2 * a + b ^ 2) * h0 - b * h1
      have him : x.im * discr a b = 0 := by
        rw [discr_def]
        linear_combination (-b) * h0 + 2 * h1
      ext
      · exact hreg.right (by simpa using hre)
      · exact hreg.right (by simpa using him)
    exact ⟨hleft, fun y hy ↦ hleft y fun z ↦ by rw [mul_comm, hy z]⟩

/-- `trace` is a symmetric Frobenius functional on `QuadraticAlgebra R a b` iff
`IsRegular (discr a b)`. -/
theorem isSymmetricFrobeniusFunctional_trace_iff (a b : R) :
    (trace : QuadraticAlgebra R a b →ₗ[R] R).IsSymmetricFrobeniusFunctional ↔
      IsRegular (discr a b) :=
  ⟨fun h ↦ (isFrobeniusFunctional_trace_iff a b).mp h.isFrobeniusFunctional,
    fun h ↦ ⟨(isFrobeniusFunctional_trace_iff a b).mpr h, fun x y ↦ by rw [mul_comm]⟩⟩

/-- `tracePairing a b` is nondegenerate iff `IsRegular (discr a b)`. -/
theorem nondegenerate_tracePairing_iff (a b : R) :
    (tracePairing a b).Nondegenerate ↔ IsRegular (discr a b) := by
  rw [← isFrobeniusFunctional_trace_iff, LinearMap.isFrobeniusFunctional_iff]
  simp [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight]

/-- Explicit `R`-linear self-duality `QuadraticAlgebra R a b ≃ₗ[R] Module.Dual R _` induced by
`tracePairing a b` when `hu : IsUnit (discr a b)`, with inverse matrix
`u⁻¹ * !![2 * a + b ^ 2, -b; -b, 2]`. -/
noncomputable def traceDualEquiv {a b : R} (hu : IsUnit (discr a b)) :
    QuadraticAlgebra R a b ≃ₗ[R] Module.Dual R (QuadraticAlgebra R a b) :=
  let u := hu.unit
  have hu_inv : (↑u⁻¹ : R) * (b ^ 2 + 4 * a) = 1 := by
    rw [← discr_def, ← hu.unit_spec, Units.inv_mul]
  LinearEquiv.ofLinearMap
    (tracePairing a b)
    { toFun := fun f ↦
        ⟨(↑u⁻¹ : R) * ((2 * a + b ^ 2) * f 1 - b * f ω),
          (↑u⁻¹ : R) * (-(b * f 1) + 2 * f ω)⟩
      map_add' := fun f g ↦ by ext <;> simp <;> ring
      map_smul' := fun r f ↦ by ext <;> simp <;> ring }
    (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
      calc
        tracePairing a b
            ⟨(↑u⁻¹ : R) * ((2 * a + b ^ 2) * f 1 - b * f ω),
              (↑u⁻¹ : R) * (-(b * f 1) + 2 * f ω)⟩ y
            = y.re * f 1 + y.im * f ω := by
              rw [tracePairing_coords]
              simp only
              linear_combination (y.re * f 1 + y.im * f ω) * hu_inv
        _ = f (y.re • (1 : QuadraticAlgebra R a b) + y.im • ω) := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = f y := congrArg f (re_smul_add_im_smul y))
    (LinearMap.ext fun x ↦ by
      ext
      · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          tracePairing_coords, re_one, im_one, re_omega, im_omega]
        linear_combination x.re * hu_inv
      · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          tracePairing_coords, re_one, im_one, re_omega, im_omega]
        linear_combination x.im * hu_inv)

/-- Underlying linear map of `QuadraticAlgebra.traceDualEquiv`. -/
theorem traceDualEquiv_def {a b : R} (hu : IsUnit (discr a b)) (x : QuadraticAlgebra R a b) :
    traceDualEquiv hu x = tracePairing a b x := by rfl

/-- Evaluation of `QuadraticAlgebra.traceDualEquiv` on elements. -/
@[simp, grind =]
theorem traceDualEquiv_apply {a b : R} (hu : IsUnit (discr a b)) (x y : QuadraticAlgebra R a b) :
    traceDualEquiv hu x y = trace (x * y) := by rfl

/-- Explicit inverse formula for `QuadraticAlgebra.traceDualEquiv` on dual functionals. -/
@[simp, grind =]
theorem traceDualEquiv_symm_apply {a b : R} (hu : IsUnit (discr a b))
    (f : Module.Dual R (QuadraticAlgebra R a b)) :
    (traceDualEquiv hu).symm f =
      ⟨(↑hu.unit⁻¹ : R) * ((2 * a + b ^ 2) * f 1 - b * f ω),
        (↑hu.unit⁻¹ : R) * (-(b * f 1) + 2 * f ω)⟩ := by rfl

/-- Unimodularity criterion: `tracePairing a b` is a perfect pairing iff `IsUnit (discr a b)`. -/
theorem isPerfPair_tracePairing_iff (a b : R) :
    (tracePairing a b).IsPerfPair ↔ IsUnit (discr a b) := by
  refine ⟨fun hp ↦ ?_, fun hu ↦ ?_⟩
  · let e := (tracePairing a b).toPerfPair
    let v : Fin 2 → QuadraticAlgebra R a b := fun j ↦ e.symm ((basis a b).dualBasis j)
    let G := LinearMap.BilinForm.toMatrix (basis a b) (tracePairing a b)
    have hGM : G * Matrix.of (fun k j ↦ (basis a b).repr (v j) k) = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hij : tracePairing a b (v j) (basis a b i) = if i = j then 1 else 0 := by
        have h := LinearMap.congr_fun (e.apply_symm_apply ((basis a b).dualBasis j)) (basis a b i)
        rw [Module.Basis.dualBasis_apply_self] at h
        simpa only [e, v, LinearMap.toPerfPair_apply, eq_comm] using h
      have hlhs : tracePairing a b (v j) (basis a b i) =
          ∑ k : Fin 2, G i k * (basis a b).repr (v j) k := by
        conv_lhs => rw [← (basis a b).sum_repr (v j)]
        simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [tracePairing_comm, mul_comm, ← LinearMap.BilinForm.toMatrix_apply]
      simpa only [Matrix.of_apply, hlhs] using hij
    have hdet : IsUnit G.det :=
      IsUnit.of_mul_eq_one (Matrix.of fun k j ↦ (basis a b).repr (v j) k).det
        (by rw [← Matrix.det_mul, hGM, Matrix.det_one])
    rwa [show G = LinearMap.BilinForm.toMatrix (basis a b) (tracePairing a b) from rfl,
      det_toMatrix_tracePairing] at hdet
  · exact ⟨(traceDualEquiv hu).bijective,
      (flip_tracePairing a b).symm ▸ (traceDualEquiv hu).bijective⟩

/-- `QuadraticAlgebra.traceDualEquiv` agrees with Mathlib's `LinearMap.toPerfPair`. -/
theorem traceDualEquiv_eq_toPerfPair {a b : R} (hu : IsUnit (discr a b)) :
    have : (tracePairing a b).IsPerfPair := (isPerfPair_tracePairing_iff a b).mpr hu
    traceDualEquiv hu = (tracePairing a b).toPerfPair := by
  ext x y
  rfl

/-- Explicit `R`-basis dual to `basis a b = (1, ω)` under `tracePairing a b` when
`hu : IsUnit (discr a b)`. -/
noncomputable def traceDualBasis {a b : R} (hu : IsUnit (discr a b)) :
    Module.Basis (Fin 2) R (QuadraticAlgebra R a b) :=
  (basis a b).dualBasis.map (traceDualEquiv hu).symm

/-- Structural definition of `QuadraticAlgebra.traceDualBasis`. -/
theorem traceDualBasis_def {a b : R} (hu : IsUnit (discr a b)) :
    traceDualBasis hu = (basis a b).dualBasis.map (traceDualEquiv hu).symm := by rfl

/-- Zeroth vector of `traceDualBasis hu` is `(discr a b)⁻¹ • ⟨2 * a + b ^ 2, -b⟩`. -/
@[simp, grind =]
theorem traceDualBasis_zero {a b : R} (hu : IsUnit (discr a b)) :
    traceDualBasis hu 0 =
      (hu.unit⁻¹ : Rˣ) • (⟨2 * a + b ^ 2, -b⟩ : QuadraticAlgebra R a b) := by
  ext <;> simp [traceDualBasis_def, Units.smul_def]; ring

/-- First vector of `traceDualBasis hu` is `(discr a b)⁻¹ • ⟨-b, 2⟩`. -/
@[simp, grind =]
theorem traceDualBasis_one {a b : R} (hu : IsUnit (discr a b)) :
    traceDualBasis hu 1 =
      (hu.unit⁻¹ : Rˣ) • (⟨-b, 2⟩ : QuadraticAlgebra R a b) := by
  ext <;> simp [traceDualBasis_def, Units.smul_def]

/-- Biorthogonality `tracePairing a b (basis a b i) (traceDualBasis hu j) = δ_{ij}`. -/
@[grind =]
theorem tracePairing_basis_traceDualBasis {a b : R} (hu : IsUnit (discr a b)) (i j : Fin 2) :
    tracePairing a b (basis a b i) (traceDualBasis hu j) = if i = j then 1 else 0 := by
  rw [tracePairing_comm]
  change traceDualEquiv hu (traceDualBasis hu j) (basis a b i) = _
  simp only [traceDualBasis_def, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.dualBasis_apply_self]

/-- `traceDualEquiv hu` sends `traceDualBasis hu i` to `(basis a b).dualBasis i`. -/
theorem traceDualEquiv_traceDualBasis {a b : R} (hu : IsUnit (discr a b)) (i : Fin 2) :
    traceDualEquiv hu (traceDualBasis hu i) = (basis a b).dualBasis i := by
  rw [traceDualBasis_def, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- `QuadraticAlgebra.traceDualEquiv` is an isomorphism of right `QuadraticAlgebra R a b`-modules:
`traceDualEquiv hu (x * c) = DomMulAct.mk c • traceDualEquiv hu x`. -/
theorem traceDualEquiv_mul {a b : R} (hu : IsUnit (discr a b)) (x c : QuadraticAlgebra R a b) :
    traceDualEquiv hu (x * c) = DomMulAct.mk c • traceDualEquiv hu x := by
  ext y
  simp [DomMulAct.smul_linearMap_apply, mul_assoc]

/-- Dual-basis expansion of the inverse of `QuadraticAlgebra.traceDualEquiv`:
`(traceDualEquiv hu).symm f = f 1 • traceDualBasis hu 0 + f ω • traceDualBasis hu 1`. -/
theorem traceDualEquiv_symm_eq_sum_traceDualBasis {a b : R} (hu : IsUnit (discr a b))
    (f : Module.Dual R (QuadraticAlgebra R a b)) :
    (traceDualEquiv hu).symm f = f 1 • traceDualBasis hu 0 + f ω • traceDualBasis hu 1 := by
  ext <;> simp [Units.smul_def] <;> ring

end TraceFrobenius

/-! ### 3. Explicit separability idempotent and five-way étale equivalence -/

section SeparabilityAndEtale

variable {R : Type*} [CommRing R]

/-- Explicit separability idempotent of `QuadraticAlgebra R a b` over `R` when
`hu : IsUnit (discr a b)`:
`(discr a b)⁻¹ • (2 • (ω ⊗ₜ ω) - b • (ω ⊗ₜ 1) - b • (1 ⊗ₜ ω) + (2 * a + b ^ 2) • (1 ⊗ₜ 1))`. -/
noncomputable def separabilityIdempotent {a b : R} (hu : IsUnit (discr a b)) :
    QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b :=
  (hu.unit⁻¹ : Rˣ) •
    (2 • ((ω : QuadraticAlgebra R a b) ⊗ₜ[R] ω) -
      b • (ω ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) -
      b • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] ω) +
      (2 * a + b ^ 2) • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b)))

/-- Structural definition of `QuadraticAlgebra.separabilityIdempotent`. -/
theorem separabilityIdempotent_def {a b : R} (hu : IsUnit (discr a b)) :
    separabilityIdempotent hu =
      (hu.unit⁻¹ : Rˣ) •
        (2 • ((ω : QuadraticAlgebra R a b) ⊗ₜ[R] ω) -
          b • (ω ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) -
          b • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] ω) +
          (2 * a + b ^ 2) • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b))) := by
  rfl

/-- Factorization of `separabilityIdempotent hu` through the universal Frobenius Casimir element:
`separabilityIdempotent hu = (discr a b)⁻¹ • (((ω - star ω) ⊗ₜ 1) * imCasimir a b)`. -/
theorem separabilityIdempotent_eq_mul_imCasimir {a b : R} (hu : IsUnit (discr a b)) :
    separabilityIdempotent hu =
      (hu.unit⁻¹ : Rˣ) •
        ((((ω : QuadraticAlgebra R a b) - star ω) ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) *
          imCasimir a b) := by
  rw [separabilityIdempotent_def]
  congr 1
  have hdiff : (ω : QuadraticAlgebra R a b) - star ω =
      2 • ω - b • (1 : QuadraticAlgebra R a b) := by
    ext <;> simp [two_smul]
  rw [hdiff, imCasimir_def, mul_sub, mul_add, mul_smul_comm]
  simp only [TensorProduct.sub_tmul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    omega_mul_omega_eq_add, TensorProduct.add_tmul, smul_add, smul_sub, smul_mul_assoc,
    ← TensorProduct.smul_tmul', smul_smul, add_smul]
  have h2a : (2 : ℕ) • (a • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b))) =
      (2 * a) • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) := by
    rw [two_smul, ← add_smul, two_mul]
  have h2b : (2 : ℕ) • (b • ((ω : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b))) =
      b • (ω ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) + b • (ω ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) := by
    rw [two_smul]
  have hb2 : b • ((2 : ℕ) • ((ω : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b))) =
      b • (ω ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) + b • (ω ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) := by
    rw [two_smul, smul_add]
  have hbb : (b * b) • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) =
      b ^ 2 • ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) := by
    rw [sq]
  rw [h2a, h2b, hb2, hbb]
  abel

/-- Contracting `separabilityIdempotent hu` along multiplication gives `1`. -/
@[simp, grind =]
theorem lmul'_separabilityIdempotent {a b : R} (hu : IsUnit (discr a b)) :
    Algebra.TensorProduct.lmul' R (separabilityIdempotent hu) = 1 := by
  have hinv : (↑hu.unit⁻¹ : R) * discr a b = 1 := hu.val_inv_mul
  rw [separabilityIdempotent_eq_mul_imCasimir, Units.smul_def, map_smul, map_mul,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, lmul'_imCasimir_eq_omega_sub_star, ← sq,
    ← algebraMap_discr, Algebra.algebraMap_eq_smul_one, smul_smul, hinv, one_smul]

/-- Bimodule intertwining
`(z ⊗ₜ 1) * separabilityIdempotent hu = (1 ⊗ₜ z) * separabilityIdempotent hu`. -/
theorem tmul_one_mul_separabilityIdempotent {a b : R} (hu : IsUnit (discr a b))
    (z : QuadraticAlgebra R a b) :
    (z ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) * separabilityIdempotent hu =
      ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] z) * separabilityIdempotent hu := by
  rw [separabilityIdempotent_eq_mul_imCasimir, Units.smul_def, mul_smul_comm, mul_smul_comm]
  congr 1
  calc
    (z ⊗ₜ[R] (1 : QuadraticAlgebra R a b)) *
        (((ω - star ω) ⊗ₜ[R] 1) * imCasimir a b)
        = (((ω - star ω) ⊗ₜ[R] 1) * ((z ⊗ₜ[R] 1) * imCasimir a b)) := by ring
    _ = (((ω - star ω) ⊗ₜ[R] 1) * (((1 : QuadraticAlgebra R a b) ⊗ₜ[R] z) * imCasimir a b)) := by
        rw [tmul_one_mul_imCasimir_eq_one_tmul_mul]
    _ = ((1 : QuadraticAlgebra R a b) ⊗ₜ[R] z) *
        (((ω - star ω) ⊗ₜ[R] 1) * imCasimir a b) := by ring

/-- `QuadraticAlgebra.separabilityIdempotent hu` is a separability idempotent of
`QuadraticAlgebra R a b` over `R`. -/
theorem isSeparabilityIdempotent_separabilityIdempotent {a b : R} (hu : IsUnit (discr a b)) :
    Algebra.IsSeparabilityIdempotent R (separabilityIdempotent hu) :=
  (Algebra.isSeparabilityIdempotent_iff R _).mpr
    ⟨lmul'_separabilityIdempotent hu, tmul_one_mul_separabilityIdempotent hu⟩

/-- `separabilityIdempotent hu` coincides with the trace-dual Casimir sum
`∑ i, basis a b i ⊗ₜ traceDualBasis hu i`. -/
theorem separabilityIdempotent_eq_sum_traceDualBasis {a b : R} (hu : IsUnit (discr a b)) :
    separabilityIdempotent hu = ∑ i : Fin 2, basis a b i ⊗ₜ[R] traceDualBasis hu i := by
  rw [Fin.sum_univ_two, basis_apply_zero, basis_apply_one, traceDualBasis_zero, traceDualBasis_one,
    Units.smul_def, Units.smul_def, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← smul_add,
    separabilityIdempotent_def, Units.smul_def]
  congr 1
  have h0 : (⟨2 * a + b ^ 2, -b⟩ : QuadraticAlgebra R a b) =
      (2 * a + b ^ 2) • (1 : QuadraticAlgebra R a b) - b • ω := by
    ext <;> simp
  have h1 : (⟨-b, 2⟩ : QuadraticAlgebra R a b) =
      -(b • (1 : QuadraticAlgebra R a b)) + 2 • ω := by
    ext <;> simp [two_smul]; norm_num
  rw [h0, h1, TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_neg,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul]
  abel

/-- Uniqueness: every separability idempotent of `QuadraticAlgebra R a b` over `R` equals
`QuadraticAlgebra.separabilityIdempotent hu`. -/
theorem eq_separabilityIdempotent_of_isSeparabilityIdempotent {a b : R} (hu : IsUnit (discr a b))
    {e : QuadraticAlgebra R a b ⊗[R] QuadraticAlgebra R a b}
    (he : Algebra.IsSeparabilityIdempotent R e) :
    e = separabilityIdempotent hu :=
  he.eq (isSeparabilityIdempotent_separabilityIdempotent hu)

/-- `QuadraticAlgebra.separabilityIdempotent hu` is idempotent in `A ⊗[R] A`. -/
theorem isIdempotentElem_separabilityIdempotent {a b : R} (hu : IsUnit (discr a b)) :
    IsIdempotentElem (separabilityIdempotent hu) :=
  (isSeparabilityIdempotent_separabilityIdempotent hu).isIdempotentElem

/-- `QuadraticAlgebra.separabilityIdempotent hu` is fixed by `Algebra.TensorProduct.comm`. -/
@[simp, grind =]
theorem comm_separabilityIdempotent {a b : R} (hu : IsUnit (discr a b)) :
    Algebra.TensorProduct.comm R (QuadraticAlgebra R a b) (QuadraticAlgebra R a b)
      (separabilityIdempotent hu) = separabilityIdempotent hu :=
  (isSeparabilityIdempotent_separabilityIdempotent hu).comm

/-- Swapped trace-dual Casimir expansion:
`separabilityIdempotent hu = ∑ i, traceDualBasis hu i ⊗ₜ basis a b i`. -/
theorem separabilityIdempotent_eq_sum_traceDualBasis_tmul_basis {a b : R}
    (hu : IsUnit (discr a b)) :
    separabilityIdempotent hu = ∑ i : Fin 2, traceDualBasis hu i ⊗ₜ[R] basis a b i := by
  rw [← comm_separabilityIdempotent hu, separabilityIdempotent_eq_sum_traceDualBasis hu, map_sum]
  rfl

/-- Invertibility of the contracted Frobenius Casimir element `lmul' R (imCasimir a b)` in
`QuadraticAlgebra R a b` is equivalent to `IsUnit (discr a b)`. -/
theorem isUnit_lmul'_imCasimir_iff_isUnit_discr (a b : R) :
    IsUnit (Algebra.TensorProduct.lmul' R (imCasimir a b)) ↔ IsUnit (discr a b) := by
  have hsq : (Algebra.TensorProduct.lmul' R (imCasimir a b)) ^ 2 =
      algebraMap R (QuadraticAlgebra R a b) (discr a b) :=
    lmul'_imCasimir_sq a b
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have hnorm : IsUnit (norm (Algebra.TensorProduct.lmul' R (imCasimir a b))) :=
      isUnit_iff_norm_isUnit.mp hu
    have hnorm_eq : norm (Algebra.TensorProduct.lmul' R (imCasimir a b)) = -(discr a b) := by
      rw [lmul'_imCasimir, norm_def, discr_def]
      simp [two_smul]
      ring
    rwa [hnorm_eq, IsUnit.neg_iff] at hnorm
  · have hpow : IsUnit ((Algebra.TensorProduct.lmul' R (imCasimir a b)) ^ 2) := by
      rw [hsq]
      exact hu.map (algebraMap R (QuadraticAlgebra R a b))
    exact (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hpow

/-- **Five-way characteristic-free étale/separability equivalence on `QuadraticAlgebra R a b`**:
the following are equivalent over any commutative ring `R`:
1. `IsUnit (discr a b)`,
2. `Algebra.Etale R (QuadraticAlgebra R a b)`,
3. `Algebra.IsSeparableAlgebra R (QuadraticAlgebra R a b)`,
4. `(tracePairing a b).IsPerfPair`,
5. `IsUnit (Algebra.TensorProduct.lmul' R (imCasimir a b))`. -/
theorem etale_tfae (a b : R) :
    List.TFAE
      [IsUnit (discr a b),
       Algebra.Etale R (QuadraticAlgebra R a b),
       Algebra.IsSeparableAlgebra R (QuadraticAlgebra R a b),
       (tracePairing a b).IsPerfPair,
       IsUnit (Algebra.TensorProduct.lmul' R (imCasimir a b))] := by
  tfae_have 1 ↔ 2 := etale_iff_isUnit_discr.symm
  tfae_have 2 ↔ 3 :=
    (Algebra.tfae_etale_of_finite_of_projective R (QuadraticAlgebra R a b)).out 1 4
  tfae_have 1 ↔ 4 := (isPerfPair_tracePairing_iff a b).symm
  tfae_have 1 ↔ 5 := (isUnit_lmul'_imCasimir_iff_isUnit_discr a b).symm
  tfae_finish

/-- `QuadraticAlgebra R a b` is separable over `R` iff `IsUnit (discr a b)`. -/
theorem isSeparableAlgebra_iff_isUnit_discr (a b : R) :
    Algebra.IsSeparableAlgebra R (QuadraticAlgebra R a b) ↔ IsUnit (discr a b) :=
  ((etale_tfae a b).out 3 1)

/-- `QuadraticAlgebra.separabilityIdempotent hu` coincides with the canonical
`Algebra.separabilityIdempotent R (QuadraticAlgebra R a b)`. -/
theorem separabilityIdempotent_eq_algebra {a b : R} (hu : IsUnit (discr a b)) :
    have : Algebra.IsSeparableAlgebra R (QuadraticAlgebra R a b) :=
      (isSeparableAlgebra_iff_isUnit_discr a b).mpr hu
    separabilityIdempotent hu = Algebra.separabilityIdempotent R (QuadraticAlgebra R a b) := by
  have : Algebra.IsSeparableAlgebra R (QuadraticAlgebra R a b) :=
    (isSeparableAlgebra_iff_isUnit_discr a b).mpr hu
  exact (isSeparabilityIdempotent_separabilityIdempotent hu).eq_separabilityIdempotent

end SeparabilityAndEtale

/-! ### 4. Concrete arithmetic and characteristic-two sharpness witnesses -/

section Witnesses

/-- Arithmetic contrast on the Gaussian integer model `QuadraticAlgebra ℤ (-1) 0` (`discr = -4`):
`trace` is a symmetric Frobenius functional (`-4` is regular in `ℤ`), `imPairing` is perfect, yet
the algebra is neither étale nor separable over `ℤ` (`-4 ∉ ℤˣ`). -/
theorem gaussian_int_trace_frobenius_not_etale :
    (trace : QuadraticAlgebra ℤ (-1) 0 →ₗ[ℤ] ℤ).IsSymmetricFrobeniusFunctional ∧
      (imPairing (-1 : ℤ) 0).IsPerfPair ∧
      ¬ Algebra.Etale ℤ (QuadraticAlgebra ℤ (-1) 0) ∧
      ¬ Algebra.IsSeparableAlgebra ℤ (QuadraticAlgebra ℤ (-1) 0) := by
  have hd : discr (-1 : ℤ) 0 = -4 := by rw [discr_def]; norm_num
  have hnu : ¬ IsUnit (discr (-1 : ℤ) 0) := by rw [hd, Int.isUnit_iff]; omega
  refine ⟨?_, inferInstance, ?_, ?_⟩
  · rw [isSymmetricFrobeniusFunctional_trace_iff, hd]
    exact IsRegular.of_ne_zero (by decide)
  · rwa [etale_iff_isUnit_discr]
  · rwa [isSeparableAlgebra_iff_isUnit_discr]

/-- Arithmetic witness on the split unramified quadratic `ℤ`-algebra `QuadraticAlgebra ℤ 0 1`
(`discr = 1`): it is étale and separable over `ℤ`, with explicit separability idempotent
`2 • (ω ⊗ₜ ω) - ω ⊗ₜ 1 - 1 ⊗ₜ ω + 1 ⊗ₜ 1`. -/
theorem split_int_etale_separable :
    Algebra.Etale ℤ (QuadraticAlgebra ℤ 0 1) ∧
      Algebra.IsSeparableAlgebra ℤ (QuadraticAlgebra ℤ 0 1) ∧
      ∃ hu : IsUnit (discr (0 : ℤ) 1),
        Algebra.IsSeparabilityIdempotent ℤ (separabilityIdempotent hu) ∧
          separabilityIdempotent hu =
            2 • ((ω : QuadraticAlgebra ℤ 0 1) ⊗ₜ[ℤ] ω) -
              ω ⊗ₜ[ℤ] (1 : QuadraticAlgebra ℤ 0 1) -
              (1 : QuadraticAlgebra ℤ 0 1) ⊗ₜ[ℤ] ω +
              (1 : QuadraticAlgebra ℤ 0 1) ⊗ₜ[ℤ] (1 : QuadraticAlgebra ℤ 0 1) := by
  have hu : IsUnit (discr (0 : ℤ) 1) := by rw [discr_def]; norm_num
  have hunit : hu.unit = 1 := Units.ext (by rw [hu.unit_spec, discr_def]; norm_num)
  refine ⟨etale_iff_isUnit_discr.mpr hu, (isSeparableAlgebra_iff_isUnit_discr 0 1).mpr hu,
    hu, isSeparabilityIdempotent_separabilityIdempotent hu, ?_⟩
  rw [separabilityIdempotent_def, hunit, inv_one, one_smul]
  norm_num

/-- Arithmetic contrast on the dual-number model `QuadraticAlgebra ℤ 0 0` (`discr = 0`): `trace` is
NOT a Frobenius functional, yet `imₗ 0 0` IS unconditionally a symmetric Frobenius functional with
perfect pairing `imPairing 0 0`. -/
theorem dual_int_trace_not_frobenius :
    ¬ (trace : QuadraticAlgebra ℤ 0 0 →ₗ[ℤ] ℤ).IsFrobeniusFunctional ∧
      (imₗ (0 : ℤ) 0).IsSymmetricFrobeniusFunctional ∧
      (imPairing (0 : ℤ) 0).IsPerfPair := by
  refine ⟨?_, isSymmetricFrobeniusFunctional_imₗ 0 0, inferInstance⟩
  rw [isFrobeniusFunctional_trace_iff, discr_def]
  intro hreg
  have h0 : (0 : ℤ) = 1 := hreg.right (by simp)
  exact zero_ne_one h0

/-- Characteristic-two contrast over `ZMod 2`: the Artin–Schreier quadratic algebra
`QuadraticAlgebra (ZMod 2) 1 1` (`discr = 1`) is étale and separable with perfect trace pairing
and explicit separability idempotent `ω ⊗ₜ 1 + 1 ⊗ₜ ω + 1 ⊗ₜ 1`, whereas the inseparable
quadratic algebra `QuadraticAlgebra (ZMod 2) 1 0` (`discr = 0`) is neither étale, separable, nor
trace-Frobenius (yet still has symmetric Frobenius functional `imₗ 1 0`). -/
theorem zmod_two_artinSchreier_etale_and_inseparable :
    (Algebra.Etale (ZMod 2) (QuadraticAlgebra (ZMod 2) 1 1) ∧
      Algebra.IsSeparableAlgebra (ZMod 2) (QuadraticAlgebra (ZMod 2) 1 1) ∧
      (tracePairing (1 : ZMod 2) 1).IsPerfPair ∧
      ∃ hu : IsUnit (discr (1 : ZMod 2) 1),
        Algebra.IsSeparabilityIdempotent (ZMod 2) (separabilityIdempotent hu) ∧
          separabilityIdempotent hu =
            (ω : QuadraticAlgebra (ZMod 2) 1 1) ⊗ₜ[ZMod 2]
                (1 : QuadraticAlgebra (ZMod 2) 1 1) +
              (1 : QuadraticAlgebra (ZMod 2) 1 1) ⊗ₜ[ZMod 2] ω +
              (1 : QuadraticAlgebra (ZMod 2) 1 1) ⊗ₜ[ZMod 2]
                (1 : QuadraticAlgebra (ZMod 2) 1 1)) ∧
    (¬ Algebra.Etale (ZMod 2) (QuadraticAlgebra (ZMod 2) 1 0) ∧
      ¬ Algebra.IsSeparableAlgebra (ZMod 2) (QuadraticAlgebra (ZMod 2) 1 0) ∧
      ¬ (trace : QuadraticAlgebra (ZMod 2) 1 0 →ₗ[ZMod 2] ZMod 2).IsFrobeniusFunctional ∧
      (imₗ (1 : ZMod 2) 0).IsSymmetricFrobeniusFunctional) := by
  have hd1 : discr (1 : ZMod 2) 1 = 1 := by
    rw [discr_def]
    decide
  have hu1 : IsUnit (discr (1 : ZMod 2) 1) := by
    rw [hd1]
    exact isUnit_one
  have hunit1 : hu1.unit = 1 := Units.ext (by simp [hd1])
  have hd0 : discr (1 : ZMod 2) 0 = 0 := by
    rw [discr_def]
    decide
  have hnu0 : ¬ IsUnit (discr (1 : ZMod 2) 0) := by
    rw [hd0]
    exact not_isUnit_zero
  refine ⟨⟨etale_iff_isUnit_discr.mpr hu1, (isSeparableAlgebra_iff_isUnit_discr 1 1).mpr hu1,
    (isPerfPair_tracePairing_iff 1 1).mpr hu1, hu1,
    isSeparabilityIdempotent_separabilityIdempotent hu1, ?_⟩,
    ⟨by rwa [etale_iff_isUnit_discr], by rwa [isSeparableAlgebra_iff_isUnit_discr], ?_,
      isSymmetricFrobeniusFunctional_imₗ 1 0⟩⟩
  · rw [separabilityIdempotent_def, hunit1, inv_one, one_smul]
    have h2 : (2 : ℕ) •
        ((ω : QuadraticAlgebra (ZMod 2) 1 1) ⊗ₜ[ZMod 2] (ω : QuadraticAlgebra (ZMod 2) 1 1)) =
        0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]
    have hneg : ∀ x : QuadraticAlgebra (ZMod 2) 1 1 ⊗[ZMod 2] QuadraticAlgebra (ZMod 2) 1 1,
        -x = x := fun x ↦ by
      rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]
    have hc : (2 * (1 : ZMod 2) + (1 : ZMod 2) ^ 2) = 1 := by decide
    rw [h2, hc, one_smul, one_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, zero_add]
  · rw [isFrobeniusFunctional_trace_iff, hd0]
    intro hreg
    have h0 : (0 : ZMod 2) = 1 := hreg.right (by simp)
    exact zero_ne_one h0

end Witnesses

end QuadraticAlgebra
