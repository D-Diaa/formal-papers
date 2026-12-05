module

public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import
PaperLib.RingTheory.Semisimple.SeparableBimoduleCasimir.SeparableAlgebraCasimirElementHochschildZero
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Coalgebra.IsFrobenius

import PaperLib.Algebra.Algebra.Frobenius
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import TauCeti.Algebra.Algebra.Frobenius.DivisionRing
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.Module.Injective.Frobenius
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Frobenius, Symmetric, Nakayama, and Separable Algebras

This module develops the structural equivalences, Nakayama automorphism theory, self-injectivity,
homological separability, and concrete examples illustrating strict inclusions for
finite-dimensional Frobenius, symmetric, and separable associative algebras over fields.

## Main declarations

All declarations below are in the namespace `PaperLib.RepresentationTheory.FrobeniusAlmostSplit`.

* `IsFrobeniusBilinForm`, `IsSymmetricFrobeniusBilinForm`, `IsFrobeniusBilinForm.nakayamaAut`:
  nondegenerate associative bilinear forms, their symmetric specialization, and the Nakayama
  automorphism `B a b = B b (hB.nakayamaAut a)`.
* `IsFrobeniusAlgebra`, `IsSymmetricAlgebra`, `isFrobeniusAlgebra_tfae`, `isSymmetricAlgebra_tfae`:
  equivalences linking Frobenius bilinear forms, Frobenius functionals, left and right
  `A`-module dual isomorphisms, and noncommutative 2D-TQFT `Coalgebra.IsFrobenius` structures,
  and their symmetric counterparts.
* `frobenius_nakayamaAutomorphism_unique`:
  uniqueness of the Nakayama automorphism up to inner automorphism across any two Frobenius
  forms, pointwise uniqueness, center invariance, symmetry criterion, and verification on
  group algebras `MonoidAlgebra k G`.
* `frobeniusAlgebra_isSelfInjective`, `frobeniusAlgebra_moduleProjective_iff_moduleInjective`,
  `isFrobeniusAlgebra_of_isSemisimpleRing`:
  two-sided self-injectivity and quasi-Frobenius property of Frobenius algebras, coincidence of
  arbitrary projective and injective modules, and the Wedderburn--Artin Frobenius theorem for
  finite-dimensional semisimple algebras.
* `separableAlgebra_casimirElement_iff`, `separableAlgebra_tfae`:
  equivalence of associative separability (`IsSeparableAlgebra`), enveloping separability
  idempotents (`IsSeparabilityIdempotent`), finite Casimir separability families
  (`HasFiniteSeparabilityCasimir`), positive-degree Hochschild cohomology vanishing
  `HHⁿ(A, M) = 0` (`n ≥ 1`) via explicit contracting homotopy `separableHomotopy`, and geometric
  semisimplicity `IsSemisimpleRing (L ⊗[k] A)` across all field extensions `L / k`.
* Concrete rational examples illustrating strict inclusions among these classes:
  `Matrix (Fin 2) (Fin 2) ℚ` and `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` (symmetric Frobenius
  and separable), Sweedler's four-dimensional algebra over `ℚ` (Frobenius, not symmetric), the
  `2 × 2` upper triangular rational matrix subalgebra (finite-dimensional, not Frobenius), and
  `DualNumber ℚ` (symmetric Frobenius, not separable).
-/

public section

open MulOpposite TensorProduct RingTheory.MotzkinKaplanskySeparable
open scoped Coalgebra

universe u v w

namespace PaperLib.RepresentationTheory.FrobeniusAlmostSplit

/-! ### 1. Frobenius and Symmetric Bilinear Forms -/

section BilinForm

variable {k : Type*} {A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- A `k`-bilinear form `B` on an associative `k`-algebra `A` is a **Frobenius bilinear form**
when it is nondegenerate on both sides and associative (`B (a * b) c = B a (b * c)`). Over a field
`k` with `[FiniteDimensional k A]`, nondegeneracy coincides with being a perfect pairing
(`B.IsPerfPair`), yielding the standard Frobenius pairing condition. -/
structure IsFrobeniusBilinForm (B : LinearMap.BilinForm k A) : Prop where
  /-- The bilinear form is nondegenerate. -/
  nondegenerate : B.Nondegenerate
  /-- The bilinear form satisfies the associativity identity `B (a * b) c = B a (b * c)`. -/
  assoc : ∀ a b c : A, B (a * b) c = B a (b * c)

/-- Characterization of `IsFrobeniusBilinForm B` by nondegeneracy and associativity. -/
theorem isFrobeniusBilinForm_iff (B : LinearMap.BilinForm k A) :
    IsFrobeniusBilinForm B ↔
      B.Nondegenerate ∧ ∀ a b c : A, B (a * b) c = B a (b * c) :=
  ⟨fun h ↦ ⟨h.nondegenerate, h.assoc⟩, fun ⟨hnd, hass⟩ ↦ ⟨hnd, hass⟩⟩

/-- Any associative bilinear form `B` on a unital algebra equals `(a, b) ↦ (B.flip 1) (a * b)`. -/
theorem IsFrobeniusBilinForm.eq_mul_compr₂ {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) :
    B = (LinearMap.mul k A).compr₂ (B.flip 1) := by
  ext a b; change B a b = B (a * b) 1; rw [hB.assoc a b 1, mul_one]

/-- The linear functional `a ↦ B a 1` attached to a Frobenius bilinear form `B` is a Frobenius
functional. -/
theorem IsFrobeniusBilinForm.isFrobeniusFunctional {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) : (B.flip 1).IsFrobeniusFunctional := by
  rw [LinearMap.isFrobeniusFunctional_iff]
  refine ⟨fun a ha ↦ hB.nondegenerate.1 a fun b ↦ ?_,
    fun b hb ↦ hB.nondegenerate.2 b fun a ↦ ?_⟩
  · have h : B (a * b) 1 = 0 := ha b; rwa [hB.assoc a b 1, mul_one] at h
  · have h : B (a * b) 1 = 0 := hb a; rwa [hB.assoc a b 1, mul_one] at h

/-- The multiplication bilinear form `(a, b) ↦ φ (a * b)` is a Frobenius bilinear form if and only
if `φ` is a Frobenius functional. -/
@[simp, grind =]
theorem isFrobeniusBilinForm_mul_compr₂_iff (φ : A →ₗ[k] k) :
    IsFrobeniusBilinForm ((LinearMap.mul k A).compr₂ φ) ↔ φ.IsFrobeniusFunctional := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun a b c ↦ by simp [mul_assoc]⟩⟩
  · have h1 : ((LinearMap.mul k A).compr₂ φ).flip 1 = φ := by ext x; simp
    rw [← h1]; exact h.isFrobeniusFunctional
  · exact (LinearMap.isFrobeniusFunctional_iff.mp h).1 a fun b ↦ by simpa using ha b
  · exact (LinearMap.isFrobeniusFunctional_iff.mp h).2 b fun a ↦ by simpa using hb a

/-- A **symmetric Frobenius bilinear form** is a Frobenius bilinear form `B` that is symmetric
(`B a b = B b a`). -/
structure IsSymmetricFrobeniusBilinForm (B : LinearMap.BilinForm k A) : Prop
    extends IsFrobeniusBilinForm B where
  /-- The bilinear form is symmetric. -/
  symm : B.IsSymm

/-- Characterization of `IsSymmetricFrobeniusBilinForm B`. -/
@[grind =]
theorem isSymmetricFrobeniusBilinForm_iff (B : LinearMap.BilinForm k A) :
    IsSymmetricFrobeniusBilinForm B ↔ IsFrobeniusBilinForm B ∧ B.IsSymm :=
  ⟨fun h ↦ ⟨h.toIsFrobeniusBilinForm, h.symm⟩,
    fun ⟨hF, hS⟩ ↦ { toIsFrobeniusBilinForm := hF, symm := hS }⟩

/-- The linear functional `a ↦ B a 1` attached to a symmetric Frobenius bilinear form `B` is a
symmetric Frobenius functional. -/
theorem IsSymmetricFrobeniusBilinForm.isSymmetricFrobeniusFunctional
    {B : LinearMap.BilinForm k A} (hB : IsSymmetricFrobeniusBilinForm B) :
    (B.flip 1).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := hB.toIsFrobeniusBilinForm.isFrobeniusFunctional
  apply_mul_comm a b := by
    change B (a * b) 1 = B (b * a) 1
    rw [hB.assoc a b 1, mul_one, hB.assoc b a 1, mul_one]
    exact hB.symm.eq a b

/-- The multiplication bilinear form `(a, b) ↦ φ (a * b)` is a symmetric Frobenius bilinear form if
and only if `φ` is a symmetric Frobenius functional. -/
@[simp, grind =]
theorem isSymmetricFrobeniusBilinForm_mul_compr₂_iff (φ : A →ₗ[k] k) :
    IsSymmetricFrobeniusBilinForm ((LinearMap.mul k A).compr₂ φ) ↔
      φ.IsSymmetricFrobeniusFunctional := by
  refine ⟨fun h ↦ ?_, fun h ↦
    ⟨(isFrobeniusBilinForm_mul_compr₂_iff φ).mpr h.isFrobeniusFunctional, ?_⟩⟩
  · refine ⟨(isFrobeniusBilinForm_mul_compr₂_iff φ).mp h.toIsFrobeniusBilinForm, fun a b ↦ ?_⟩
    simpa using h.symm.eq a b
  · exact LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ by simpa using h.apply_mul_comm x y

end BilinForm

section BilinFormNakayama

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- The **Nakayama automorphism** of a Frobenius bilinear form `B` on a finite-dimensional
`k`-algebra `A`, the unique `k`-algebra automorphism `ν` satisfying `B a b = B b (ν a)`. -/
noncomputable def IsFrobeniusBilinForm.nakayamaAut {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) : A ≃ₐ[k] A :=
  hB.isFrobeniusFunctional.nakayamaAut

/-- Definitional characterization of `IsFrobeniusBilinForm.nakayamaAut`. -/
theorem IsFrobeniusBilinForm.nakayamaAut_def {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) :
    hB.nakayamaAut = hB.isFrobeniusFunctional.nakayamaAut := by rfl

/-- The defining identity `B b (hB.nakayamaAut a) = B a b` of the Nakayama automorphism of a
Frobenius bilinear form `B`. -/
@[simp]
theorem IsFrobeniusBilinForm.apply_nakayamaAut {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) (a b : A) : B b (hB.nakayamaAut a) = B a b := by
  have h : B (b * hB.nakayamaAut a) 1 = B (a * b) 1 :=
    hB.isFrobeniusFunctional.apply_mul_nakayamaAut a b
  rwa [hB.assoc b (hB.nakayamaAut a) 1, mul_one, hB.assoc a b 1, mul_one] at h

/-- Symmetrized form of the Nakayama defining identity: `B a b = B b (hB.nakayamaAut a)`. -/
theorem IsFrobeniusBilinForm.apply_eq_apply_nakayamaAut {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) (a b : A) : B a b = B b (hB.nakayamaAut a) :=
  (hB.apply_nakayamaAut a b).symm

/-- Pointwise uniqueness of the Nakayama automorphism for a fixed Frobenius bilinear form `B`. -/
theorem IsFrobeniusBilinForm.coe_nakayamaAut_eq {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) {σ : A → A} (hσ : ∀ a b : A, B a b = B b (σ a)) :
    ⇑hB.nakayamaAut = σ := by
  refine hB.isFrobeniusFunctional.coe_nakayamaAut_eq fun a b ↦ ?_
  change B (b * σ a) 1 = B (a * b) 1
  rw [hB.assoc b (σ a) 1, mul_one, hB.assoc a b 1, mul_one]; exact (hσ a b).symm

/-- The Nakayama automorphism of a Frobenius bilinear form `B` is the identity if and only if `B` is
symmetric. -/
theorem IsFrobeniusBilinForm.nakayamaAut_eq_refl_iff {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) : hB.nakayamaAut = AlgEquiv.refl ↔ B.IsSymm := by
  rw [nakayamaAut_def, hB.isFrobeniusFunctional.nakayamaAut_eq_refl_iff,
    LinearMap.BilinForm.isSymm_def]
  refine ⟨fun h x y ↦ ?_, fun h a b ↦ ?_⟩
  · have hxy : B (x * y) 1 = B (y * x) 1 := h x y
    rwa [hB.assoc x y 1, mul_one, hB.assoc y x 1, mul_one] at hxy
  · change B (a * b) 1 = B (b * a) 1
    rw [hB.assoc a b 1, mul_one, hB.assoc b a 1, mul_one]; exact h a b

/-- The Nakayama automorphism of a symmetric Frobenius bilinear form is the identity. -/
@[simp]
theorem IsSymmetricFrobeniusBilinForm.nakayamaAut_eq_refl {B : LinearMap.BilinForm k A}
    (hB : IsSymmetricFrobeniusBilinForm B) :
    hB.toIsFrobeniusBilinForm.nakayamaAut = AlgEquiv.refl :=
  hB.toIsFrobeniusBilinForm.nakayamaAut_eq_refl_iff.mpr hB.symm

end BilinFormNakayama

/-! ### 2. Frobenius and Symmetric Algebras, Dual Equivs, and 2D-TQFT Coalgebras -/

section FrobeniusAlgebraClass

/-- A finite-dimensional `k`-algebra `A` is a **Frobenius algebra** if it admits a Frobenius
functional `φ : A →ₗ[k] k`. -/
class IsFrobeniusAlgebra (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] : Prop where
  /-- Existence of a Frobenius functional on `A`. -/
  exists_isFrobeniusFunctional : ∃ φ : A →ₗ[k] k, φ.IsFrobeniusFunctional

/-- Characterization of `IsFrobeniusAlgebra k A` by existence of a Frobenius functional. -/
theorem isFrobeniusAlgebra_iff (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] :
    IsFrobeniusAlgebra k A ↔ ∃ φ : A →ₗ[k] k, φ.IsFrobeniusFunctional :=
  ⟨fun h ↦ h.exists_isFrobeniusFunctional, fun h ↦ ⟨h⟩⟩

/-- A finite-dimensional `k`-algebra `A` is a **symmetric algebra** if it admits a symmetric
Frobenius functional `φ : A →ₗ[k] k`. -/
class IsSymmetricAlgebra (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] : Prop where
  /-- Existence of a symmetric Frobenius functional on `A`. -/
  exists_isSymmetricFrobeniusFunctional : ∃ φ : A →ₗ[k] k, φ.IsSymmetricFrobeniusFunctional

/-- Characterization of `IsSymmetricAlgebra k A` by existence of a symmetric Frobenius
functional. -/
theorem isSymmetricAlgebra_iff (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] :
    IsSymmetricAlgebra k A ↔ ∃ φ : A →ₗ[k] k, φ.IsSymmetricFrobeniusFunctional :=
  ⟨fun h ↦ h.exists_isSymmetricFrobeniusFunctional, fun h ↦ ⟨h⟩⟩

/-- Every symmetric algebra is a Frobenius algebra. -/
instance (priority := 100) IsSymmetricAlgebra.toIsFrobeniusAlgebra (k : Type*) (A : Type*)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [h : IsSymmetricAlgebra k A] :
    IsFrobeniusAlgebra k A :=
  ⟨let ⟨φ, hφ⟩ := h.exists_isSymmetricFrobeniusFunctional; ⟨φ, hφ.isFrobeniusFunctional⟩⟩

end FrobeniusAlgebraClass

section LeftDualEquiv

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- The left `A`-module isomorphism `A ≃ₗ[k] Module.Dual k A` attached to a Frobenius functional
`φ`, sending `a` to `x ↦ φ (x * a)`. -/
noncomputable def toLeftDualEquiv {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) :
    A ≃ₗ[k] Module.Dual k A :=
  LinearEquiv.ofBijective ((LinearMap.mul k A).compr₂ φ).flip hφ.isPerfPair.bijective_right

/-- Evaluation of `toLeftDualEquiv hφ` at `a` and `x` yields `φ (x * a)`. -/
@[simp, grind =]
theorem toLeftDualEquiv_apply_apply {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) (a x : A) :
    toLeftDualEquiv hφ a x = φ (x * a) := by
  rfl

/-- Left `A`-module equivariance of `toLeftDualEquiv hφ`: `e (c * a) x = e a (x * c)`. -/
theorem toLeftDualEquiv_mul {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) (c a x : A) :
    toLeftDualEquiv hφ (c * a) x = toLeftDualEquiv hφ a (x * c) := by
  simp [mul_assoc]

/-- The value at `1` of a left `A`-module isomorphism `A ≃ₗ[k] Module.Dual k A` is a Frobenius
functional on a finite-dimensional algebra. -/
theorem isFrobeniusFunctional_of_leftDualEquiv {e : A ≃ₗ[k] Module.Dual k A}
    (he : ∀ a c x : A, e (c * a) x = e a (x * c)) : (e 1).IsFrobeniusFunctional := by
  refine LinearMap.IsFrobeniusFunctional.of_right fun b hb ↦ ?_
  refine e.injective (LinearMap.ext fun x ↦ ?_)
  rw [map_zero, LinearMap.zero_apply]
  have h1 : e b x = e 1 (x * b) := by simpa only [mul_one] using he 1 b x
  rw [h1]
  exact hb x

end LeftDualEquiv

section CoalgebraConstruction

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- The dual basis family `d i := hφ.toDualEquiv.symm (b.coord i)` associated to a Frobenius
functional `φ` and a `k`-basis `b` of `A`. -/
noncomputable def frobeniusDualBasis {ι : Type*} {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) : ι → A :=
  fun i ↦ hφ.toDualEquiv.symm (b.coord i)

/-- Definitional unfolding of `frobeniusDualBasis`. -/
theorem frobeniusDualBasis_def {ι : Type*} {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) (i : ι) :
    frobeniusDualBasis hφ b i = hφ.toDualEquiv.symm (b.coord i) := by
  rfl

/-- Fundamental dual-basis pairing `φ (frobeniusDualBasis hφ b i * x) = b.repr x i`. -/
@[simp, grind =]
theorem apply_frobeniusDualBasis_mul {ι : Type*} {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) (i : ι) (x : A) :
    φ (frobeniusDualBasis hφ b i * x) = b.repr x i := by
  rw [frobeniusDualBasis_def, ← hφ.toDualEquiv_apply_apply, hφ.toDualEquiv.apply_symm_apply,
    b.coord_apply]

/-- Dual-basis reconstruction `∑ i, φ (x * b i) • frobeniusDualBasis hφ b i = x` for arbitrary
finite-dimensional `A`. -/
theorem sum_apply_mul_frobeniusDualBasis {ι : Type*} [Fintype ι] {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) (x : A) :
    ∑ i : ι, φ (x * b i) • frobeniusDualBasis hφ b i = x := by
  refine hφ.toDualEquiv.injective (LinearMap.ext fun y ↦ ?_)
  rw [map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, hφ.toDualEquiv_apply_apply,
    apply_frobeniusDualBasis_mul, smul_eq_mul]
  calc
    ∑ i : ι, φ (x * b i) * b.repr y i
        = ∑ i : ι, φ (x * (b.repr y i • b i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
    _ = φ (x * ∑ i : ι, b.repr y i • b i) := by rw [Finset.mul_sum, map_sum]
    _ = φ (x * y) := by rw [b.sum_repr]

/-- Casimir-type intertwining `∑ i, (a * b i) ⊗ₜ d i = ∑ i, b i ⊗ₜ (d i * a)` in `A ⊗[k] A`
for an arbitrary noncommutative Frobenius algebra `A`. -/
theorem sum_mul_basis_tmul_frobeniusDualBasis {ι : Type*} [Fintype ι] {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) (a : A) :
    ∑ i : ι, (a * b i) ⊗ₜ[k] frobeniusDualBasis hφ b i =
      ∑ i : ι, b i ⊗ₜ[k] (frobeniusDualBasis hφ b i * a) := by
  have hexp (i : ι) :
      (a * b i) ⊗ₜ[k] frobeniusDualBasis hφ b i =
        ∑ j : ι, b j ⊗ₜ[k] (φ ((frobeniusDualBasis hφ b j * a) * b i) •
          frobeniusDualBasis hφ b i) := by
    conv_lhs => rw [← b.sum_repr (a * b i)]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← apply_frobeniusDualBasis_mul hφ b j (a * b i), ← mul_assoc, TensorProduct.smul_tmul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.tmul_sum, sum_apply_mul_frobeniusDualBasis hφ b]

private noncomputable def frobeniusComulOfBasis {ι : Type*} [Fintype ι] {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) : A →ₗ[k] A ⊗[k] A where
  toFun a := ∑ i : ι, (a * b i) ⊗ₜ[k] frobeniusDualBasis hφ b i
  map_add' x y := by
    simp only [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_mul_assoc, TensorProduct.smul_tmul', Finset.smul_sum]

private theorem frobeniusComulOfBasis_apply {ι : Type*} [Fintype ι] {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) (a : A) :
    frobeniusComulOfBasis hφ b a = ∑ i : ι, (a * b i) ⊗ₜ[k] frobeniusDualBasis hφ b i := rfl

private theorem frobenius_left_eq_comul_mul {ι : Type*} [Fintype ι] {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) (x y : A) :
    (LinearMap.mul' k A).lTensor A
        (TensorProduct.assoc k A A A (frobeniusComulOfBasis hφ b x ⊗ₜ[k] y)) =
      frobeniusComulOfBasis hφ b (x * y) := by
  rw [frobeniusComulOfBasis_apply, TensorProduct.sum_tmul, map_sum, map_sum]
  simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
  have h1 : ∑ i : ι, (x * b i) ⊗ₜ[k] (frobeniusDualBasis hφ b i * y) =
      LinearMap.rTensor A (LinearMap.mulLeft k x)
        (∑ i : ι, b i ⊗ₜ[k] (frobeniusDualBasis hφ b i * y)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [LinearMap.rTensor_tmul]
  rw [h1, ← sum_mul_basis_tmul_frobeniusDualBasis hφ b y, map_sum, frobeniusComulOfBasis_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [LinearMap.rTensor_tmul, mul_assoc]

private theorem frobenius_right_eq_comul_mul {ι : Type*} [Fintype ι] {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (b : Module.Basis ι k A) (x y : A) :
    (LinearMap.mul' k A).rTensor A
        ((TensorProduct.assoc k A A A).symm (x ⊗ₜ[k] frobeniusComulOfBasis hφ b y)) =
      frobeniusComulOfBasis hφ b (x * y) := by
  rw [frobeniusComulOfBasis_apply, TensorProduct.tmul_sum, map_sum, map_sum,
    frobeniusComulOfBasis_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]

/-- The canonical 2D-TQFT `Coalgebra k A` structure attached to a Frobenius functional `φ` on an
arbitrary (possibly noncommutative) finite-dimensional `k`-algebra `A`, with counit `φ` and
comultiplication `a ↦ ∑ i, (a * b i) ⊗ₜ d i`. -/
@[instance_reducible]
noncomputable def coalgebraOfFrobeniusFunctional {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) : Coalgebra k A where
  comul := frobeniusComulOfBasis hφ (Module.finBasis k A)
  counit := φ
  coassoc := by
    let b := Module.finBasis k A
    ext a
    change TensorProduct.assoc k A A A
        (LinearMap.rTensor A (frobeniusComulOfBasis hφ b) (frobeniusComulOfBasis hφ b a)) =
      LinearMap.lTensor A (frobeniusComulOfBasis hφ b) (frobeniusComulOfBasis hφ b a)
    conv_lhs => arg 2; arg 2; rw [frobeniusComulOfBasis_apply]
    conv_rhs => arg 2; rw [frobeniusComulOfBasis_apply]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    have hstep (i : Fin (Module.finrank k A)) :
        (TensorProduct.assoc k A A A)
            (frobeniusComulOfBasis hφ b (a * b i) ⊗ₜ[k] frobeniusDualBasis hφ b i) =
          ∑ j : Fin (Module.finrank k A),
            (a * b j) ⊗ₜ[k] ((frobeniusDualBasis hφ b j * b i) ⊗ₜ[k]
              frobeniusDualBasis hφ b i) := by
      rw [← frobenius_left_eq_comul_mul hφ b a (b i)]
      have hcomm :
          ((LinearMap.mul' k A).lTensor A
              (TensorProduct.assoc k A A A (frobeniusComulOfBasis hφ b a ⊗ₜ[k] b i))) ⊗ₜ[k]
              frobeniusDualBasis hφ b i =
            ∑ j : Fin (Module.finrank k A),
              ((a * b j) ⊗ₜ[k] (frobeniusDualBasis hφ b j * b i)) ⊗ₜ[k]
              frobeniusDualBasis hφ b i := by
        rw [frobeniusComulOfBasis_apply, TensorProduct.sum_tmul, map_sum, map_sum,
          TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hcomm, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.assoc_tmul _ _ _
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← TensorProduct.tmul_sum]; rfl
  rTensor_counit_comp_comul := by
    let b := Module.finBasis k A
    ext a
    simp only [LinearMap.comp_apply, frobeniusComulOfBasis_apply, map_sum, LinearMap.rTensor_tmul,
      TensorProduct.mk_apply]
    have hsum : ∑ i : Fin (Module.finrank k A), φ (a * b i) ⊗ₜ[k] frobeniusDualBasis hφ b i =
        (1 : k) ⊗ₜ[k] (∑ i, φ (a * b i) • frobeniusDualBasis hφ b i) := by
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    rw [hsum, sum_apply_mul_frobeniusDualBasis hφ b]
  lTensor_counit_comp_comul := by
    let b := Module.finBasis k A
    ext a
    simp only [LinearMap.comp_apply, frobeniusComulOfBasis_apply, map_sum, LinearMap.lTensor_tmul,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    have hsum : ∑ i : Fin (Module.finrank k A), (a * b i) ⊗ₜ[k] φ (frobeniusDualBasis hφ b i) =
        (a * ∑ i, b.repr 1 i • b i) ⊗ₜ[k] (1 : k) := by
      rw [Finset.mul_sum, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrepr : φ (frobeniusDualBasis hφ b i) = b.repr 1 i := by
        simpa [mul_one] using apply_frobeniusDualBasis_mul hφ b i 1
      rw [hrepr, show (a * b i) ⊗ₜ[k] b.repr 1 i = (a * b i) ⊗ₜ[k] (b.repr 1 i • (1 : k)) from
        by simp, ← TensorProduct.smul_tmul, mul_smul_comm]
    rw [hsum, b.sum_repr 1, mul_one]

/-- The counit of `coalgebraOfFrobeniusFunctional hφ` is `φ`. -/
@[simp]
theorem coalgebraOfFrobeniusFunctional_counit {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) :
    (coalgebraOfFrobeniusFunctional hφ).counit = φ := by
  rfl

/-- Explicit comultiplication formula for `coalgebraOfFrobeniusFunctional hφ`. -/
theorem coalgebraOfFrobeniusFunctional_comul_apply {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) (a : A) :
    (coalgebraOfFrobeniusFunctional hφ).comul a =
      ∑ i : Fin (Module.finrank k A),
        (a * Module.finBasis k A i) ⊗ₜ[k] frobeniusDualBasis hφ (Module.finBasis k A) i := by
  rfl

/-- The coalgebra `coalgebraOfFrobeniusFunctional hφ` satisfies the Frobenius equations
`Coalgebra.IsFrobenius k A` for any (possibly noncommutative) finite-dimensional `k`-algebra `A`. -/
theorem coalgebraIsFrobenius_of_isFrobeniusFunctional {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) :
    @Coalgebra.IsFrobenius k A _ _ _ _ _ (coalgebraOfFrobeniusFunctional hφ).toCoalgebraStruct := by
  let _ : Coalgebra k A := coalgebraOfFrobeniusFunctional hφ
  refine ⟨TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)⟩
  change (LinearMap.mul' k A).lTensor A
      (TensorProduct.assoc k A A A (frobeniusComulOfBasis hφ (Module.finBasis k A) x ⊗ₜ[k] y)) =
    (LinearMap.mul' k A).rTensor A
      ((TensorProduct.assoc k A A A).symm
        (x ⊗ₜ[k] frobeniusComulOfBasis hφ (Module.finBasis k A) y))
  rw [frobenius_left_eq_comul_mul, frobenius_right_eq_comul_mul]

end CoalgebraConstruction

section TFAE

variable (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- **Six-way characterization of finite-dimensional Frobenius algebras**: existence of a
Frobenius functional, Frobenius bilinear form, right `A`-module dual isomorphism, left `A`-module
dual isomorphism, and 2D-TQFT `Coalgebra.IsFrobenius` structure. -/
theorem isFrobeniusAlgebra_tfae :
    List.TFAE
      [IsFrobeniusAlgebra k A,
        ∃ B : LinearMap.BilinForm k A, IsFrobeniusBilinForm B,
        ∃ φ : A →ₗ[k] k, φ.IsFrobeniusFunctional,
        ∃ e : A ≃ₗ[k] Module.Dual k A, ∀ a c : A, e (a * c) = DomMulAct.mk c • e a,
        ∃ e : A ≃ₗ[k] Module.Dual k A, ∀ a c x : A, e (c * a) x = e a (x * c),
        ∃ C : Coalgebra k A, @Coalgebra.IsFrobenius k A _ _ _ _ _ C.toCoalgebraStruct] := by
  tfae_have 1 ↔ 3 := isFrobeniusAlgebra_iff k A
  tfae_have 3 → 2 := fun ⟨φ, hφ⟩ ↦
    ⟨(LinearMap.mul k A).compr₂ φ, (isFrobeniusBilinForm_mul_compr₂_iff φ).mpr hφ⟩
  tfae_have 2 → 3 := fun ⟨B, hB⟩ ↦ ⟨B.flip 1, hB.isFrobeniusFunctional⟩
  tfae_have 3 ↔ 4 := LinearMap.exists_isFrobeniusFunctional_iff
  tfae_have 3 → 5 := fun ⟨φ, hφ⟩ ↦ ⟨toLeftDualEquiv hφ, fun a c x ↦ toLeftDualEquiv_mul hφ c a x⟩
  tfae_have 5 → 3 := fun ⟨e, he⟩ ↦ ⟨e 1, isFrobeniusFunctional_of_leftDualEquiv he⟩
  tfae_have 3 → 6 := fun ⟨φ, hφ⟩ ↦
    ⟨coalgebraOfFrobeniusFunctional hφ, coalgebraIsFrobenius_of_isFrobeniusFunctional hφ⟩
  tfae_have 6 → 3 := fun ⟨C, hF⟩ ↦ by
    let _ := C
    let _ := hF
    have hnd := Coalgebra.IsFrobenius.nondegenerate_compr₂_mul_counit (R := k) (A := A)
    exact ⟨Coalgebra.counit, LinearMap.isFrobeniusFunctional_iff.mpr
      ⟨fun a ha ↦ hnd.1 a fun b ↦ by simpa using ha b,
       fun b hb ↦ hnd.2 b fun a ↦ by simpa using hb a⟩⟩
  tfae_finish

/-- A finite-dimensional algebra is Frobenius iff it admits a Frobenius bilinear form. -/
theorem isFrobeniusAlgebra_iff_exists_isFrobeniusBilinForm :
    IsFrobeniusAlgebra k A ↔ ∃ B : LinearMap.BilinForm k A, IsFrobeniusBilinForm B :=
  (isFrobeniusAlgebra_tfae k A).out 1 2

/-- A finite-dimensional algebra is Frobenius iff `A ≃ₗ[k] Module.Dual k A` as right
`A`-modules. -/
theorem isFrobeniusAlgebra_iff_exists_rightDualEquiv :
    IsFrobeniusAlgebra k A ↔
      ∃ e : A ≃ₗ[k] Module.Dual k A, ∀ a c : A, e (a * c) = DomMulAct.mk c • e a :=
  (isFrobeniusAlgebra_tfae k A).out 1 4

/-- A finite-dimensional algebra is Frobenius iff `A ≃ₗ[k] Module.Dual k A` as left `A`-modules. -/
theorem isFrobeniusAlgebra_iff_exists_leftDualEquiv :
    IsFrobeniusAlgebra k A ↔
      ∃ e : A ≃ₗ[k] Module.Dual k A, ∀ a c x : A, e (c * a) x = e a (x * c) :=
  (isFrobeniusAlgebra_tfae k A).out 1 5

/-- A finite-dimensional algebra is Frobenius iff it admits a `Coalgebra.IsFrobenius` structure. -/
theorem isFrobeniusAlgebra_iff_exists_coalgebraIsFrobenius :
    IsFrobeniusAlgebra k A ↔
      ∃ C : Coalgebra k A, @Coalgebra.IsFrobenius k A _ _ _ _ _ C.toCoalgebraStruct :=
  (isFrobeniusAlgebra_tfae k A).out 1 6

/-- **Five-way characterization of symmetric algebras**: `IsSymmetricAlgebra k A`, symmetric
Frobenius bilinear form, symmetric Frobenius functional, `(A, A)`-bimodule isomorphism
`A ≃ₗ[k] Module.Dual k A`, and Frobenius functional with inner Nakayama automorphism. -/
theorem isSymmetricAlgebra_tfae :
    List.TFAE
      [IsSymmetricAlgebra k A,
        ∃ B : LinearMap.BilinForm k A, IsSymmetricFrobeniusBilinForm B,
        ∃ φ : A →ₗ[k] k, φ.IsSymmetricFrobeniusFunctional,
        ∃ e : A ≃ₗ[k] Module.Dual k A,
          (∀ a c : A, e (a * c) = DomMulAct.mk c • e a) ∧
            (∀ a c x : A, e (c * a) x = e a (x * c)),
        ∃ (φ : A →ₗ[k] k) (hφ : φ.IsFrobeniusFunctional) (u : Aˣ),
          ∀ a : A, hφ.nakayamaAut a = (u : A) * a * (↑u⁻¹ : A)] := by
  tfae_have 1 ↔ 3 := isSymmetricAlgebra_iff k A
  tfae_have 3 → 2 := fun ⟨φ, hφ⟩ ↦
    ⟨(LinearMap.mul k A).compr₂ φ, (isSymmetricFrobeniusBilinForm_mul_compr₂_iff φ).mpr hφ⟩
  tfae_have 2 → 3 := fun ⟨B, hB⟩ ↦ ⟨B.flip 1, hB.isSymmetricFrobeniusFunctional⟩
  tfae_have 3 → 4 := fun ⟨φ, hφ⟩ ↦ ⟨hφ.isFrobeniusFunctional.toDualEquiv,
    hφ.isFrobeniusFunctional.toDualEquiv_mul, fun a c x ↦ by
      simp only [LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply]
      calc
        φ ((c * a) * x) = φ (c * (a * x)) := by rw [mul_assoc]
        _ = φ ((a * x) * c) := hφ.apply_mul_comm c (a * x)
        _ = φ (a * (x * c)) := by rw [mul_assoc]⟩
  tfae_have 4 → 3 := fun ⟨e, heR, heL⟩ ↦ by
    refine ⟨e 1, LinearMap.isFrobeniusFunctional_apply_one heR, fun a b ↦ ?_⟩
    have hR : e a b = e 1 (a * b) := by
      simpa [DomMulAct.smul_linearMap_apply] using LinearMap.congr_fun (heR 1 a) b
    have hL : e a b = e 1 (b * a) := by simpa using heL 1 a b
    exact hR.symm.trans hL
  tfae_have 3 → 5 := fun ⟨φ, hφ⟩ ↦
    ⟨φ, hφ.isFrobeniusFunctional, 1, fun a ↦ by simp [hφ.nakayamaAut_eq_refl]⟩
  tfae_have 5 → 3 := fun ⟨φ, hφ, u, hu⟩ ↦ by
    have hmem : hφ.nakayamaAut ∈ TauCeti.innerAlgAut k A :=
      (TauCeti.mem_innerAlgAut_iff k A hφ.nakayamaAut).mpr ⟨u, hu⟩
    exact hφ.exists_isSymmetricFrobeniusFunctional_iff_mem_innerAlgAut.mpr hmem
  tfae_finish

/-- A finite-dimensional algebra is symmetric iff it admits a symmetric Frobenius bilinear form. -/
theorem isSymmetricAlgebra_iff_exists_isSymmetricFrobeniusBilinForm :
    IsSymmetricAlgebra k A ↔ ∃ B : LinearMap.BilinForm k A, IsSymmetricFrobeniusBilinForm B :=
  (isSymmetricAlgebra_tfae k A).out 1 2

/-- A finite-dimensional algebra is symmetric iff `A ≃ₗ[k] Module.Dual k A` as an
`(A, A)`-bimodule. -/
theorem isSymmetricAlgebra_iff_exists_bimoduleDualEquiv :
    IsSymmetricAlgebra k A ↔
      ∃ e : A ≃ₗ[k] Module.Dual k A,
        (∀ a c : A, e (a * c) = DomMulAct.mk c • e a) ∧
          (∀ a c x : A, e (c * a) x = e a (x * c)) :=
  (isSymmetricAlgebra_tfae k A).out 1 4

/-- A finite-dimensional algebra is symmetric iff it admits a Frobenius functional with inner
Nakayama automorphism. -/
theorem isSymmetricAlgebra_iff_exists_inner_nakayamaAut :
    IsSymmetricAlgebra k A ↔
      ∃ (φ : A →ₗ[k] k) (hφ : φ.IsFrobeniusFunctional) (u : Aˣ),
        ∀ a : A, hφ.nakayamaAut a = (u : A) * a * (↑u⁻¹ : A) :=
  (isSymmetricAlgebra_tfae k A).out 1 5

end TFAE

/-! ### 3. Uniqueness of the Nakayama Automorphism and Finite Group Algebras -/

section NakayamaUniqueness

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Functional version of inner uniqueness of the Nakayama automorphism across any two Frobenius
functionals. -/
theorem isFrobeniusFunctional_nakayamaAut_unique_inner {φ₁ φ₂ : A →ₗ[k] k}
    (h₁ : φ₁.IsFrobeniusFunctional) (h₂ : φ₂.IsFrobeniusFunctional) :
    ∃ u : Aˣ, ∀ a : A, h₂.nakayamaAut a = (u : A) * h₁.nakayamaAut a * (↑u⁻¹ : A) := by
  obtain ⟨u, hu⟩ := (TauCeti.mem_innerAlgAut_iff k A _).mp
    (h₁.nakayamaAut_mul_inv_mem_innerAlgAut h₂)
  refine ⟨u, fun a ↦ ?_⟩
  have hua := hu (h₁.nakayamaAut a)
  rw [AlgEquiv.mul_apply] at hua
  change h₂.nakayamaAut (h₁.nakayamaAut.symm (h₁.nakayamaAut a)) = _ at hua
  rwa [AlgEquiv.symm_apply_apply] at hua

/-- **Uniqueness of the Nakayama automorphism up to inner automorphism**: any two Frobenius
bilinear forms `B₁, B₂` on a finite-dimensional `k`-algebra `A` have Nakayama automorphisms
differing by conjugation by a unit `u : Aˣ`. -/
theorem frobenius_nakayamaAutomorphism_unique {B₁ B₂ : LinearMap.BilinForm k A}
    (h₁ : IsFrobeniusBilinForm B₁) (h₂ : IsFrobeniusBilinForm B₂) :
    ∃ u : Aˣ, ∀ a : A, h₂.nakayamaAut a = (u : A) * h₁.nakayamaAut a * (↑u⁻¹ : A) :=
  isFrobeniusFunctional_nakayamaAut_unique_inner h₁.isFrobeniusFunctional h₂.isFrobeniusFunctional

/-- Any two Frobenius bilinear forms have Nakayama automorphisms differing by an inner
automorphism. -/
theorem isFrobeniusBilinForm_nakayamaAut_outer_eq {B₁ B₂ : LinearMap.BilinForm k A}
    (h₁ : IsFrobeniusBilinForm B₁) (h₂ : IsFrobeniusBilinForm B₂) :
    ∃ u : Aˣ, ∀ a : A, h₂.nakayamaAut a = (u : A) * h₁.nakayamaAut a * (↑u⁻¹ : A) :=
  frobenius_nakayamaAutomorphism_unique h₁ h₂

/-- The Nakayama automorphism of any Frobenius bilinear form fixes the center
`Subalgebra.center k A` pointwise. -/
theorem isFrobeniusBilinForm_nakayamaAut_apply_of_mem_center {B : LinearMap.BilinForm k A}
    (hB : IsFrobeniusBilinForm B) {z : A} (hz : z ∈ Subalgebra.center k A) :
    hB.nakayamaAut z = z :=
  hB.isFrobeniusFunctional.nakayamaAut_apply_of_mem_center hz

/-- In a symmetric algebra, the Nakayama automorphism of every Frobenius bilinear form is inner. -/
theorem IsSymmetricAlgebra.nakayamaAut_isInner [hSym : IsSymmetricAlgebra k A]
    {B : LinearMap.BilinForm k A} (hB : IsFrobeniusBilinForm B) :
    ∃ u : Aˣ, ∀ a : A, hB.nakayamaAut a = (u : A) * a * (↑u⁻¹ : A) := by
  obtain ⟨ψ, hψ⟩ := hSym.exists_isSymmetricFrobeniusFunctional
  have hBψ : IsSymmetricFrobeniusBilinForm ((LinearMap.mul k A).compr₂ ψ) :=
    (isSymmetricFrobeniusBilinForm_mul_compr₂_iff ψ).mpr hψ
  obtain ⟨u, hu⟩ := frobenius_nakayamaAutomorphism_unique hBψ.toIsFrobeniusBilinForm hB
  refine ⟨u, fun a ↦ ?_⟩
  simpa [hBψ.nakayamaAut_eq_refl] using hu a

end NakayamaUniqueness

section GroupAlgebra

/-- The canonical identity-coefficient linear functional `x ↦ x.coeff 1` on a monoid algebra
`MonoidAlgebra k G`. -/
def monoidAlgebraIdentityTrace (k : Type*) (G : Type*) [CommSemiring k] [One G] :
    MonoidAlgebra k G →ₗ[k] k where
  toFun x := x.coeff 1
  map_add' x y := by simp [MonoidAlgebra.coeff_add]
  map_smul' r x := by simp

/-- Definitional unfolding of `monoidAlgebraIdentityTrace`. -/
@[simp]
theorem monoidAlgebraIdentityTrace_apply {k G : Type*} [CommSemiring k] [One G]
    (x : MonoidAlgebra k G) : monoidAlgebraIdentityTrace k G x = x.coeff 1 := by rfl

private theorem monoidAlgebra_mul_single_coeff_one {k G : Type*} [CommSemiring k] [Group G]
    (x : MonoidAlgebra k G) (g : G) :
    (x * MonoidAlgebra.single g⁻¹ (1 : k)).coeff 1 = x.coeff g := by
  rw [MonoidAlgebra.coeff_mul_apply_right]
  simp [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]

private theorem monoidAlgebra_single_mul_coeff_one {k G : Type*} [CommSemiring k] [Group G]
    (g : G) (y : MonoidAlgebra k G) :
    (MonoidAlgebra.single g⁻¹ (1 : k) * y).coeff 1 = y.coeff g := by
  rw [MonoidAlgebra.coeff_mul_apply_left]
  simp [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- On any finite group algebra `MonoidAlgebra k G` over a field `k`, `monoidAlgebraIdentityTrace`
is a symmetric Frobenius functional. -/
theorem isSymmetricFrobeniusFunctional_monoidAlgebraIdentityTrace (k : Type*) (G : Type*)
    [Field k] [Group G] [Finite G] :
    (monoidAlgebraIdentityTrace k G).IsSymmetricFrobeniusFunctional := by
  classical
  let _ := Fintype.ofFinite G
  refine ⟨LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩,
    fun x y ↦ ?_⟩
  · ext g
    simpa [monoidAlgebra_mul_single_coeff_one] using hx (MonoidAlgebra.single g⁻¹ 1)
  · ext g
    simpa [monoidAlgebra_single_mul_coeff_one] using hy (MonoidAlgebra.single g⁻¹ 1)
  · change (x * y).coeff 1 = (y * x).coeff 1
    rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_left]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
    simp [mul_comm]

/-- Every finite group algebra `MonoidAlgebra k G` over a field `k` is a symmetric algebra via the
identity-coefficient trace `monoidAlgebraIdentityTrace k G`. -/
instance instIsSymmetricAlgebraMonoidAlgebra (k : Type*) (G : Type*) [Field k] [Group G]
    [Finite G] : IsSymmetricAlgebra k (MonoidAlgebra k G) :=
  ⟨⟨monoidAlgebraIdentityTrace k G,
    isSymmetricFrobeniusFunctional_monoidAlgebraIdentityTrace k G⟩⟩

/-- The Nakayama automorphism of `monoidAlgebraIdentityTrace k G` is the identity. -/
@[simp]
theorem monoidAlgebra_identityTrace_nakayamaAut (k : Type*) (G : Type*) [Field k] [Group G]
    [Finite G] :
    (isSymmetricFrobeniusFunctional_monoidAlgebraIdentityTrace k
      G).isFrobeniusFunctional.nakayamaAut = AlgEquiv.refl :=
  LinearMap.IsSymmetricFrobeniusFunctional.nakayamaAut_eq_refl
    (isSymmetricFrobeniusFunctional_monoidAlgebraIdentityTrace k G)

/-- For any Frobenius bilinear form on a finite group algebra `MonoidAlgebra k G`, its Nakayama
automorphism is inner. -/
theorem monoidAlgebra_nakayamaAut_isInner (k : Type*) (G : Type*) [Field k] [Group G] [Finite G]
    {B : LinearMap.BilinForm k (MonoidAlgebra k G)} (hB : IsFrobeniusBilinForm B) :
    ∃ u : (MonoidAlgebra k G)ˣ, ∀ a : MonoidAlgebra k G,
      hB.nakayamaAut a = (u : MonoidAlgebra k G) * a * (↑u⁻¹ : MonoidAlgebra k G) :=
  IsSymmetricAlgebra.nakayamaAut_isInner hB

end GroupAlgebra

/-! ### 4. Self-Injectivity, Projective-Injective Coincidence, and Wedderburn--Artin -/

section SelfInjectiveAndSemisimple

/-- **Self-injectivity of Frobenius algebras**: every finite-dimensional Frobenius algebra `A` over
a field `k` is two-sided self-injective (`Ring.IsSelfInjective A`). -/
theorem frobeniusAlgebra_isSelfInjective (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [hF : IsFrobeniusAlgebra k A] : Ring.IsSelfInjective A :=
  let ⟨_, hφ⟩ := hF.exists_isFrobeniusFunctional
  hφ.isQuasiFrobenius.toIsSelfInjective

/-- Every finite-dimensional Frobenius algebra `A` over a field `k` is quasi-Frobenius. -/
theorem frobeniusAlgebra_isQuasiFrobenius (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [hF : IsFrobeniusAlgebra k A] : Ring.IsQuasiFrobenius A :=
  let ⟨_, hφ⟩ := hF.exists_isFrobeniusFunctional
  hφ.isQuasiFrobenius

/-- Over a Frobenius algebra, every projective left `A`-module (in any universe) is injective. -/
theorem frobeniusAlgebra_moduleInjective_of_projective {k : Type u} {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [hF : IsFrobeniusAlgebra k A] (M : Type w)
    [AddCommGroup M] [Module A M] [Module.Projective A M] : Module.Injective A M :=
  let ⟨_, hφ⟩ := hF.exists_isFrobeniusFunctional
  hφ.moduleInjective_of_projective M

/-- Over a Frobenius algebra, every injective left `A`-module `M : Type w` with `[Small.{w} A]` is
projective. -/
theorem frobeniusAlgebra_moduleProjective_of_injective {k : Type u} {A : Type v} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [hF : IsFrobeniusAlgebra k A] [Small.{w} A]
    (M : Type w) [AddCommGroup M] [Module A M] [Module.Injective A M] : Module.Projective A M :=
  let ⟨_, hφ⟩ := hF.exists_isFrobeniusFunctional
  hφ.moduleProjective_of_injective M

/-- **Coincidence of projective and injective modules over Frobenius algebras**: for any
`A`-module `M : Type w` with `[Small.{w} A]`, `Module.Projective A M ↔ Module.Injective A M`. -/
theorem frobeniusAlgebra_moduleProjective_iff_moduleInjective {k : Type u} {A : Type v} [Field k]
    [Ring A] [Algebra k A] [FiniteDimensional k A] [hF : IsFrobeniusAlgebra k A] [Small.{w} A]
    (M : Type w) [AddCommGroup M] [Module A M] :
    Module.Projective A M ↔ Module.Injective A M :=
  let ⟨_, hφ⟩ := hF.exists_isFrobeniusFunctional
  hφ.moduleProjective_iff_moduleInjective M

private noncomputable def matrixTraceAlgLinear (k D : Type*) (m : ℕ) [CommSemiring k] [Semiring D]
    [Algebra k D] : Matrix (Fin m) (Fin m) D →ₗ[k] D where
  toFun M := M.trace
  map_add' := Matrix.trace_add
  map_smul' r M := by
    simp only [RingHom.id_apply, Matrix.trace, Matrix.diag_smul, Pi.smul_apply, Finset.smul_sum]

private theorem isFrobeniusFunctional_comp_matrixTrace {k D : Type*} (m : ℕ) [Field k]
    [DivisionRing D] [Algebra k D] {s : D →ₗ[k] k} (hs : s ≠ 0) :
    (s ∘ₗ matrixTraceAlgLinear k D m).IsFrobeniusFunctional := by
  have hsF := (LinearMap.isFrobeniusFunctional_iff_ne_zero s).mpr hs
  refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun M hM ↦ ?_, fun N hN ↦ ?_⟩ <;>
    ext i j
  · refine hsF.eq_zero_of_forall_left fun d ↦ ?_
    have h0 : s ((M * Matrix.single j i d).trace) = 0 := hM (Matrix.single j i d)
    have htr : (M * Matrix.single j i d).trace = M i j * d := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Finset.sum_eq_single j (fun r _ hr ↦ by simp [hr.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    rwa [htr] at h0
  · refine hsF.eq_zero_of_forall_right fun d ↦ ?_
    have h0 : s ((Matrix.single j i d * N).trace) = 0 := hN (Matrix.single j i d)
    have htr : (Matrix.single j i d * N).trace = d * N i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single j (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj),
        Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    rwa [htr] at h0

/-- **Wedderburn--Artin Frobenius theorem**: every finite-dimensional semisimple `k`-algebra `A`
is a Frobenius algebra. -/
theorem isFrobeniusAlgebra_of_isSemisimpleRing (k : Type*) (A : Type*) [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [IsSemisimpleRing A] : IsFrobeniusAlgebra k A := by
  classical
  let P := IsSemisimpleRing.finiteWedderburnAlgebraPresentation k A
  have hex (i : Fin P.blockCount) : ∃ s : P.divisionRing i →ₗ[k] k, s ≠ 0 := by
    obtain ⟨s, hs1⟩ :=
      Module.Projective.exists_dual_eq_one k (x := (1 : P.divisionRing i)) one_ne_zero
    exact ⟨s, fun hs0 ↦ by simp [hs0] at hs1⟩
  choose s hs using hex
  let Φ : (∀ i, Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)) →ₗ[k] k :=
    { toFun := fun x ↦ ∑ i, (s i ∘ₗ matrixTraceAlgLinear k (P.divisionRing i) (P.degree i)) (x i)
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum] }
  have hΦ_single (i : Fin P.blockCount) (m : Matrix (Fin (P.degree i)) (Fin (P.degree i))
      (P.divisionRing i)) : Φ (Pi.single i m) =
        (s i ∘ₗ matrixTraceAlgLinear k (P.divisionRing i) (P.degree i)) m := by
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  have hΦ : Φ.IsFrobeniusFunctional := by
    refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩ <;> funext i
    · refine (isFrobeniusFunctional_comp_matrixTrace (P.degree i) (hs i)).eq_zero_of_forall_left
        fun b ↦ ?_
      have hxb := hx (Pi.single i b)
      rwa [← Pi.single_mul_right, hΦ_single] at hxb
    · refine (isFrobeniusFunctional_comp_matrixTrace (P.degree i) (hs i)).eq_zero_of_forall_right
        fun a ↦ ?_
      have hay := hy (Pi.single i a)
      rwa [← Pi.single_mul_left, hΦ_single] at hay
  exact ⟨⟨Φ ∘ₗ P.equiv.toLinearMap,
    (LinearMap.isFrobeniusFunctional_comp_algEquiv_iff P.equiv Φ).mpr hΦ⟩⟩

end SelfInjectiveAndSemisimple

/-! ### 5. Separable Algebras, Casimir Idempotents, Hochschild Cohomology, and Semisimplicity -/

section Separable

/-- An associative `k`-algebra `A` is separable (`IsSeparableAlgebra k A`) iff it admits a finite
Casimir separability family `(u, v)` in `A`. -/
theorem separableAlgebra_casimirElement_iff (k : Type u) (A : Type v) [CommSemiring k]
    [Semiring A] [Algebra k A] :
    IsSeparableAlgebra k A ↔ HasFiniteSeparabilityCasimir k A :=
  (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k A).trans
    (exists_isSeparabilityIdempotent_iff_hasFiniteSeparabilityCasimir k A)

/-- An associative `k`-algebra `A` is separable iff it admits an enveloping separability idempotent
`e : A ⊗[k] Aᵐᵒᵖ`. -/
theorem separableAlgebra_isSeparabilityIdempotent_iff (k : Type u) (A : Type v) [CommSemiring k]
    [Semiring A] [Algebra k A] :
    IsSeparableAlgebra k A ↔ ∃ e : A ⊗[k] Aᵐᵒᵖ, IsSeparabilityIdempotent k e :=
  isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k A

/-- Explicit contracting homotopy on Hochschild bimodule cochains attached to a separability
idempotent: `δₙ (sₙ ω) + sₙ₊₁ (δₙ₊₁ ω) = ω` for every `n : ℕ`. -/
theorem separableAlgebra_hochschild_contractingHomotopy (k : Type u) (A : Type v) (M : Type w)
    [CommRing k] [Semiring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    {e : A ⊗[k] Aᵐᵒᵖ} (he : IsSeparabilityIdempotent k e) (n : ℕ)
    (ω : (Fin (n + 1) → A) →ₘₗ[k] M) :
    TauCeti.hochschildBimoduleCoboundary k A M n (separableHomotopy k A M e n ω) +
        separableHomotopy k A M e (n + 1)
          (TauCeti.hochschildBimoduleCoboundary k A M (n + 1) ω) = ω :=
  coboundary_separableHomotopy_add k A M he n ω

/-- Over any separable `k`-algebra `A`, positive-degree Hochschild bimodule cohomology vanishes for
every `k`-central `A`-bimodule `M` in any universe. -/
theorem separableAlgebra_hochschildCohomology_subsingleton (k : Type u) (A : Type v) (M : Type w)
    [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsSeparableAlgebra k A] (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (hochschildBimoduleCohomology k A M n) :=
  subsingleton_hochschildBimoduleCohomology_of_isSeparableAlgebra k A M n hn

/-- Separability transfers along `k`-algebra equivalences. -/
theorem isSeparableAlgebra_of_algEquiv {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] (φ : A ≃ₐ[k] B) [IsSeparableAlgebra k A] :
    IsSeparableAlgebra k B := by
  obtain ⟨e, he⟩ := (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k A).mp inferInstance
  rw [isSeparabilityIdempotent_iff] at he
  let F : A ⊗[k] Aᵐᵒᵖ ≃ₐ[k] B ⊗[k] Bᵐᵒᵖ := Algebra.TensorProduct.congr φ φ.op
  have hmul (z : A ⊗[k] Aᵐᵒᵖ) : mulOpLinear k B (F z) = φ (mulOpLinear k A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [F]
    | add _ _ hx hy => simp [map_add, hx, hy]
  refine (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k B).mpr
    ⟨F e, (isSeparabilityIdempotent_iff k (F e)).mpr ⟨by rw [hmul, he.1, map_one], fun b ↦ ?_⟩⟩
  have h1 : (b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) * F e = F ((φ.symm b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * e) := by
    simp [F, map_mul]
  have h2 : ((1 : B) ⊗ₜ[k] op b) * F e = F (((1 : A) ⊗ₜ[k] op (φ.symm b)) * e) := by
    simp [F, map_mul]
  rw [h1, h2, he.2 (φ.symm b)]

/-- Finite direct products of separable `k`-algebras are separable over `k`. -/
theorem isSeparableAlgebra_pi (k : Type*) {ι : Type*} [Finite ι] (B : ι → Type*)
    [CommSemiring k] [∀ i, Semiring (B i)] [∀ i, Algebra k (B i)]
    [∀ i, IsSeparableAlgebra k (B i)] : IsSeparableAlgebra k (∀ i, B i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hex (i : ι) : ∃ s : B i ⊗[k] (B i)ᵐᵒᵖ, IsSeparabilityIdempotent k s :=
    (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k (B i)).mp inferInstance
  choose s hs using hex
  simp_rw [isSeparabilityIdempotent_iff] at hs
  let singleL (i : ι) : B i →ₗ[k] (∀ j, B j) :=
    { toFun := Pi.single i
      map_add' := Pi.single_add i
      map_smul' := fun r x ↦ by ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*] }
  let emb (i : ι) : B i ⊗[k] (B i)ᵐᵒᵖ →ₗ[k] (∀ j, B j) ⊗[k] (∀ j, B j)ᵐᵒᵖ :=
    TensorProduct.map (singleL i) ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ singleL i ∘ₗ
      (MulOpposite.opLinearEquiv k).symm.toLinearMap)
  have hL (a : ∀ j, B j) (i : ι) (u : B i) : a * Pi.single i u = Pi.single i (a i * u) := by
    ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hR (a : ∀ j, B j) (i : ι) (u : B i) : Pi.single i u * a = Pi.single i (u * a i) := by
    ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hmul (i : ι) (z : B i ⊗[k] (B i)ᵐᵒᵖ) :
      mulOpLinear k (∀ j, B j) (emb i z) = Pi.single i (mulOpLinear k (B i) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [emb, singleL, Pi.single_mul]
    | add _ _ hx hy => simp [map_add, Pi.single_add, hx, hy]
  have hactL (a : ∀ j, B j) (i : ι) (z : B i ⊗[k] (B i)ᵐᵒᵖ) :
      (a ⊗ₜ[k] (1 : (∀ j, B j)ᵐᵒᵖ)) * emb i z = emb i ((a i ⊗ₜ[k] (1 : (B i)ᵐᵒᵖ)) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [emb, singleL, Algebra.TensorProduct.tmul_mul_tmul, hL]
    | add _ _ hx hy => rw [map_add, mul_add, mul_add, map_add, hx, hy]
  have hactR (a : ∀ j, B j) (i : ι) (z : B i ⊗[k] (B i)ᵐᵒᵖ) :
      ((1 : ∀ j, B j) ⊗ₜ[k] op a) * emb i z = emb i (((1 : B i) ⊗ₜ[k] op (a i)) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [emb, singleL, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, hR]
    | add _ _ hx hy => rw [map_add, mul_add, mul_add, map_add, hx, hy]
  refine (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k _).mpr
    ⟨∑ i : ι, emb i (s i), (isSeparabilityIdempotent_iff k _).mpr ⟨?_, fun a ↦ ?_⟩⟩
  · rw [map_sum]; simp_rw [hmul, (hs _).1]; ext j; simp
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hactL, hactR, (hs i).2 (a i)]

private theorem isSeparableAlgebra_of_baseChange_field {k : Type u} {L : Type w} {A : Type v}
    [Field k] [Field L] [Algebra k L] [Ring A] [Algebra k A]
    [IsSeparableAlgebra L (L ⊗[k] A)] : IsSeparableAlgebra k A := by
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one k (x := (1 : L)) one_ne_zero
  obtain ⟨E, hE⟩ :=
    (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent L (L ⊗[k] A)).mp inferInstance
  rw [isSeparabilityIdempotent_iff] at hE
  let Φ := baseChangeEnvelopingAlgEquiv k L A
  let desc : L ⊗[k] (A ⊗[k] Aᵐᵒᵖ) →ₗ[k] A ⊗[k] Aᵐᵒᵖ :=
    (TensorProduct.lid k (A ⊗[k] Aᵐᵒᵖ)).toLinearMap ∘ₗ LinearMap.rTensor (A ⊗[k] Aᵐᵒᵖ) π
  let g : L ⊗[k] A →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ LinearMap.rTensor A π
  have hmul (u : L ⊗[k] (A ⊗[k] Aᵐᵒᵖ)) :
      mulOpLinear k A (desc u) = g (mulOpLinear L (L ⊗[k] A) (Φ u)) := by
    induction u using TensorProduct.inductionOn with
    | tmul _ z =>
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [Φ, desc, g, Algebra.TensorProduct.tmul_mul_tmul]
      | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hact (z₀ : A ⊗[k] Aᵐᵒᵖ) (u : L ⊗[k] (A ⊗[k] Aᵐᵒᵖ)) :
      desc (((1 : L) ⊗ₜ[k] z₀) * u) = z₀ * desc u := by
    induction u using TensorProduct.inductionOn with
    | tmul l z =>
      simp only [desc, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact (mul_smul_comm (π l) z₀ z).symm
    | add x y hx hy =>
      have hdist : ((1 : L) ⊗ₜ[k] z₀) * (x + y) =
          ((1 : L) ⊗ₜ[k] z₀) * x + ((1 : L) ⊗ₜ[k] z₀) * y :=
        Φ.injective (by simp only [map_mul, map_add, mul_add])
      rw [hdist, map_add, hx, hy, map_add, mul_add]
  let w : L ⊗[k] (A ⊗[k] Aᵐᵒᵖ) := Φ.symm E
  refine (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k A).mpr
    ⟨desc w, (isSeparabilityIdempotent_iff k (desc w)).mpr ⟨?_, fun a ↦ ?_⟩⟩
  · rw [hmul, show Φ w = E from Φ.apply_symm_apply E, hE.1, Algebra.TensorProduct.one_def]
    simp [g, hπ]
  · have hEq : ((1 : L) ⊗ₜ[k] (a ⊗ₜ[k] (1 : Aᵐᵒᵖ))) * w =
        ((1 : L) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] op a)) * w := by
      apply Φ.injective
      simp only [map_mul, show Φ w = E from Φ.apply_symm_apply E, Φ,
        baseChangeEnvelopingAlgEquiv_tmul, unop_one, ← Algebra.TensorProduct.one_def, op_one]
      exact hE.2 ((1 : L) ⊗ₜ[k] a)
    simpa [hact] using congrArg desc hEq

/-- If `L ⊗[k] A` is semisimple for every field extension `L / k` in the universe of `k`, then a
finite-dimensional `k`-algebra `A` is separable over `k`. -/
theorem isSeparableAlgebra_of_forall_field_isSemisimpleRing (k : Type u) (A : Type v) [Field k]
    [Ring A] [Algebra k A] [FiniteDimensional k A]
    (h : ∀ (L : Type u) [Field L] [Algebra k L], IsSemisimpleRing (L ⊗[k] A)) :
    IsSeparableAlgebra k A := by
  let L := AlgebraicClosure k
  have hss : IsSemisimpleRing (L ⊗[k] A) := h L
  let P := IsSemisimpleRing.splitWedderburnAlgebraPresentation L (L ⊗[k] A)
  have _ (i : Fin P.blockCount) :
      IsSeparableAlgebra L (Matrix (Fin (P.degree i)) (Fin (P.degree i)) L) :=
    let _ : Nonempty (Fin (P.degree i)) := ⟨⟨0, NeZero.pos (P.degree i)⟩⟩
    inferInstance
  have _ := isSeparableAlgebra_pi L (fun i ↦ Matrix (Fin (P.degree i)) (Fin (P.degree i)) L)
  have _ : IsSeparableAlgebra L (L ⊗[k] A) := isSeparableAlgebra_of_algEquiv P.equiv.symm
  exact isSeparableAlgebra_of_baseChange_field (k := k) (L := L) (A := A)

/-- **Five-way characterization of finite-dimensional separable algebras over a field**:
projectivity of `EnvelopingRegularBimodule k A` (`IsSeparableAlgebra k A`), existence of a
separability idempotent, existence of a finite Casimir family, vanishing of positive-degree
Hochschild cohomology `HHⁿ(A, M) = 0` (`n ≥ 1`), and geometric semisimplicity `IsSemisimpleRing
(L ⊗[k] A)` across all field extensions `L / k`. -/
theorem separableAlgebra_tfae (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] :
    List.TFAE
      [IsSeparableAlgebra k A,
        ∃ e : A ⊗[k] Aᵐᵒᵖ, IsSeparabilityIdempotent k e,
        HasFiniteSeparabilityCasimir k A,
        ∀ (M : Type v) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
          [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] (n : ℕ),
          1 ≤ n → Subsingleton (hochschildBimoduleCohomology k A M n),
        ∀ (L : Type u) [Field L] [Algebra k L], IsSemisimpleRing (L ⊗[k] A)] := by
  tfae_have 1 ↔ 2 := isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k A
  tfae_have 2 ↔ 3 := exists_isSeparabilityIdempotent_iff_hasFiniteSeparabilityCasimir k A
  tfae_have 1 → 4 := fun _ M _ _ _ _ _ _ _ n hn ↦
    subsingleton_hochschildBimoduleCohomology_of_isSeparableAlgebra k A M n hn
  tfae_have 4 → 1 := fun h ↦
    (isSeparableAlgebra_iff_hochschildH1_subsingleton k A).mpr fun M _ _ _ _ _ _ _ ↦ h M 1 le_rfl
  tfae_have 1 → 5 := fun _ L _ _ ↦ isSemisimpleRing_of_isSeparableAlgebra_field L (L ⊗[k] A)
  tfae_have 5 → 1 := isSeparableAlgebra_of_forall_field_isSemisimpleRing k A
  tfae_finish

/-- A finite-dimensional `k`-algebra `A` is separable iff all positive-degree Hochschild cohomology
groups vanish on bimodules in the universe of `A`. -/
theorem separableAlgebra_iff_hochschildCohomology_subsingleton (k : Type u) (A : Type v) [Field k]
    [Ring A] [Algebra k A] [FiniteDimensional k A] :
    IsSeparableAlgebra k A ↔
      ∀ (M : Type v) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
        [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] (n : ℕ),
        1 ≤ n → Subsingleton (hochschildBimoduleCohomology k A M n) :=
  (separableAlgebra_tfae k A).out 1 4

/-- **Geometric semisimplicity criterion**: a finite-dimensional `k`-algebra `A` is separable iff
`L ⊗[k] A` is semisimple for every field extension `L / k`. -/
theorem separableAlgebra_iff_geom_semisimple (k : Type u) (A : Type v) [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] :
    IsSeparableAlgebra k A ↔
      ∀ (L : Type u) [Field L] [Algebra k L], IsSemisimpleRing (L ⊗[k] A) :=
  (separableAlgebra_tfae k A).out 1 5

/-- Every finite-dimensional separable algebra over a field is a Frobenius algebra. -/
theorem isFrobeniusAlgebra_of_isSeparableAlgebra (k : Type u) (A : Type v) [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [IsSeparableAlgebra k A] : IsFrobeniusAlgebra k A :=
  let _ : IsSemisimpleRing A := isSemisimpleRing_of_isSeparableAlgebra_field k A
  isFrobeniusAlgebra_of_isSemisimpleRing k A

end Separable

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every finite-dimensional matrix algebra `Matrix n n k` over a field `k` is a symmetric
algebra. -/
instance instIsSymmetricAlgebraMatrix (k : Type*) (n : Type*) [Field k] [Fintype n]
    [DecidableEq n] : IsSymmetricAlgebra k (Matrix n n k) :=
  ⟨⟨Matrix.traceLinearMap n k k, Matrix.isSymmetricFrobeniusFunctional_traceLinearMap n⟩⟩

-- Generator `g = diag(1, -1)` of Sweedler's 4-dimensional Hopf algebra inside `M₂(ℚ[ε])`.
private def sweedlerG : Matrix (Fin 2) (Fin 2) (DualNumber ℚ) := !![1, 0; 0, -1]

-- Definitional unfolding of `sweedlerG`.
private theorem sweedlerG_def : sweedlerG = !![(1 : DualNumber ℚ), 0; 0, -1] := by rfl

-- Generator `x = [[0, ε], [ε, 0]]` of Sweedler's 4-dimensional Hopf algebra inside `M₂(ℚ[ε])`.
private def sweedlerX : Matrix (Fin 2) (Fin 2) (DualNumber ℚ) :=
  !![0, DualNumber.eps; DualNumber.eps, 0]

-- Definitional unfolding of `sweedlerX`.
private theorem sweedlerX_def : sweedlerX = !![0, DualNumber.eps; DualNumber.eps, 0] := by rfl

-- Sweedler's 4-dimensional algebra `H₄` realized as the `ℚ`-subalgebra of `M₂(ℚ[ε])` generated
-- by `g = diag(1, -1)` and `x = [[0, ε], [ε, 0]]`.
private def SweedlerFourRat : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) :=
  Algebra.adjoin ℚ {sweedlerG, sweedlerX}

-- Definitional unfolding of `SweedlerFourRat`.
private theorem SweedlerFourRat_def :
    SweedlerFourRat = Algebra.adjoin ℚ {sweedlerG, sweedlerX} := by rfl

private theorem sweedlerG_mem : sweedlerG ∈ SweedlerFourRat :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem sweedlerX_mem : sweedlerX ∈ SweedlerFourRat :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private def sweedlerSubalg : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) where
  carrier := {M | (M 0 0).snd = 0 ∧ (M 1 1).snd = 0 ∧ (M 0 1).fst = 0 ∧ (M 1 0).fst = 0}
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA00, hA11, hA01, hA10⟩; rcases hB with ⟨hB00, hB11, hB01, hB10⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11, hA01, hA10, hB00, hB11, hB01, hB10]
  one_mem' := by simp
  add_mem' {A B} hA hB := by
    rcases hA with ⟨hA00, hA11, hA01, hA10⟩; rcases hB with ⟨hB00, hB11, hB01, hB10⟩
    exact ⟨by simp [hA00, hB00], by simp [hA11, hB11], by simp [hA01, hB01], by simp [hA10, hB10]⟩
  zero_mem' := by simp
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one]

private theorem sweedlerFourRat_le_sweedlerSubalg : SweedlerFourRat ≤ sweedlerSubalg := by
  rw [SweedlerFourRat_def, Algebra.adjoin_le_iff]
  rintro M (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl⟩

private def swE00 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ) := !![1, 0; 0, 0]

private def swE11 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ) := !![0, 0; 0, 1]

private def swE01 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ) := !![0, DualNumber.eps; 0, 0]

private def swE10 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ) := !![0, 0; DualNumber.eps, 0]

private theorem swE00_mem : swE00 ∈ SweedlerFourRat := by
  convert Subalgebra.smul_mem SweedlerFourRat (add_mem (one_mem _) sweedlerG_mem) (1 / 2 : ℚ)
  refine Matrix.ext fun i j ↦ TrivSqZeroExt.ext ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [swE00, sweedlerG_def]; norm_num
  · fin_cases i <;> fin_cases j <;> simp [swE00, sweedlerG_def]

private theorem swE11_mem : swE11 ∈ SweedlerFourRat := by
  convert Subalgebra.smul_mem SweedlerFourRat (sub_mem (one_mem _) sweedlerG_mem) (1 / 2 : ℚ)
  refine Matrix.ext fun i j ↦ TrivSqZeroExt.ext ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [swE11, sweedlerG_def]; norm_num
  · fin_cases i <;> fin_cases j <;> simp [swE11, sweedlerG_def]

private theorem swE01_mem : swE01 ∈ SweedlerFourRat := by
  have h := add_mem sweedlerX_mem (mul_mem sweedlerG_mem sweedlerX_mem)
  convert Subalgebra.smul_mem SweedlerFourRat h (1 / 2 : ℚ)
  refine Matrix.ext fun i j ↦ TrivSqZeroExt.ext ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [swE01, sweedlerG_def, sweedlerX_def]
  · fin_cases i <;> fin_cases j <;> simp [swE01, sweedlerG_def, sweedlerX_def]; norm_num

private theorem swE10_mem : swE10 ∈ SweedlerFourRat := by
  have h := sub_mem sweedlerX_mem (mul_mem sweedlerG_mem sweedlerX_mem)
  convert Subalgebra.smul_mem SweedlerFourRat h (1 / 2 : ℚ)
  refine Matrix.ext fun i j ↦ TrivSqZeroExt.ext ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [swE10, sweedlerG_def, sweedlerX_def]
  · fin_cases i <;> fin_cases j <;> simp [swE10, sweedlerG_def, sweedlerX_def]; norm_num

private theorem mem_sweedlerFourRat_iff (M : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) :
    M ∈ SweedlerFourRat ↔
      (M 0 0).snd = 0 ∧ (M 1 1).snd = 0 ∧ (M 0 1).fst = 0 ∧ (M 1 0).fst = 0 := by
  refine ⟨fun h ↦ sweedlerFourRat_le_sweedlerSubalg h, fun ⟨h00, h11, h01, h10⟩ ↦ ?_⟩
  have hdecomp : M = (M 0 0).fst • swE00 + (M 1 1).fst • swE11 +
      (M 0 1).snd • swE01 + (M 1 0).snd • swE10 := by
    refine Matrix.ext fun i j ↦ TrivSqZeroExt.ext ?_ ?_
    · fin_cases i <;> fin_cases j <;> simp [swE00, swE11, swE01, swE10, h01, h10]
    · fin_cases i <;> fin_cases j <;> simp [swE00, swE11, swE01, swE10, h00, h11]
  rw [hdecomp]
  exact add_mem (add_mem (add_mem (Subalgebra.smul_mem _ swE00_mem _)
    (Subalgebra.smul_mem _ swE11_mem _)) (Subalgebra.smul_mem _ swE01_mem _))
    (Subalgebra.smul_mem _ swE10_mem _)

private def sweedlerTrace : SweedlerFourRat →ₗ[ℚ] ℚ where
  toFun A := (A.1 0 1).snd - (A.1 1 0).snd
  map_add' A B := by simp; ring
  map_smul' r A := by simp; ring

-- `SweedlerFourRat` is finite-dimensional over `ℚ`, Frobenius, and NOT symmetric.
example :
    FiniteDimensional ℚ SweedlerFourRat ∧
      IsFrobeniusAlgebra ℚ SweedlerFourRat ∧ ¬ IsSymmetricAlgebra ℚ SweedlerFourRat := by
  have hFrob : sweedlerTrace.IsFrobeniusFunctional := by
    refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
    · have hm := (mem_sweedlerFourRat_iff A.1).mp A.2
      have h00 := hA ⟨swE01, swE01_mem⟩; have h11 := hA ⟨swE10, swE10_mem⟩
      have h01 := hA ⟨swE11, swE11_mem⟩; have h10 := hA ⟨swE00, swE00_mem⟩
      simp only [sweedlerTrace, swE00, swE11, swE01, swE10, LinearMap.coe_mk, AddHom.coe_mk,
        Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
        zero_add, mul_one, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
        TrivSqZeroExt.snd_zero, sub_zero, zero_sub, neg_eq_zero, hm.1, hm.2.1] at h00 h11 h01 h10
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [h00, h11, h01, h10, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    · have hm := (mem_sweedlerFourRat_iff B.1).mp B.2
      have h00 := hB ⟨swE10, swE10_mem⟩; have h11 := hB ⟨swE01, swE01_mem⟩
      have h01 := hB ⟨swE00, swE00_mem⟩; have h10 := hB ⟨swE11, swE11_mem⟩
      simp only [sweedlerTrace, swE00, swE11, swE01, swE10, LinearMap.coe_mk, AddHom.coe_mk,
        Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
        zero_add, one_mul, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
        TrivSqZeroExt.snd_zero, sub_zero, zero_sub, neg_eq_zero, hm.1, hm.2.1] at h00 h11 h01 h10
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [h00, h11, h01, h10, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  refine ⟨inferInstance, ⟨⟨sweedlerTrace, hFrob⟩⟩, fun hSym ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hSym.exists_isSymmetricFrobeniusFunctional
  let g : SweedlerFourRat := ⟨sweedlerG, sweedlerG_mem⟩
  let x : SweedlerFourRat := ⟨sweedlerX, sweedlerX_mem⟩
  have hgx_anti : x * g = -(g * x) := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [g, x, sweedlerG_def, sweedlerX_def]
  have hg_sq : g * g = 1 := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [g, sweedlerG_def]
  have hψgx : ψ (g * x) = 0 := by
    have hcomm := hψ.apply_mul_comm g x; rw [hgx_anti, map_neg] at hcomm; linarith
  have hψx : ψ x = 0 := by
    have h1 : g * (g * x) = x := by rw [← mul_assoc, hg_sq, one_mul]
    have h2 : (g * x) * g = -x := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [g, x, sweedlerG_def, sweedlerX_def]
    have hcomm := hψ.apply_mul_comm g (g * x); rw [h1, h2, map_neg] at hcomm; linarith
  have hx_zero : x = 0 := by
    refine hψ.isFrobeniusFunctional.eq_zero_of_forall_left fun Y ↦ ?_
    have hm := (mem_sweedlerFourRat_iff Y.1).mp Y.2
    let a := (Y.1 0 0).fst; let d := (Y.1 1 1).fst
    have hXY : x * Y = ((a + d) / 2 : ℚ) • x + ((d - a) / 2 : ℚ) • (g * x) := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [x, g, a, d, sweedlerG_def, sweedlerX_def, Matrix.mul_apply, Fin.sum_univ_two,
          hm.1, hm.2.1, hm.2.2.1, hm.2.2.2] <;> ring
    rw [hXY, map_add, map_smul, map_smul, hψx, hψgx, smul_zero, smul_zero, add_zero]
  have hne := congrArg (fun Z : SweedlerFourRat ↦ (Z.1 0 1).snd) hx_zero
  simp [x, sweedlerX_def] at hne

-- The `ℚ`-subalgebra of `2 × 2` upper triangular matrices over `ℚ`.
private def upperTriangularTwoRatSubalg : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    dsimp at hA hB ⊢; simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  one_mem' := rfl
  add_mem' {A B} hA hB := by dsimp at hA hB ⊢; simp [hA, hB]
  zero_mem' := rfl
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one]

-- Membership characterization in `upperTriangularTwoRatSubalg`.
private theorem mem_upperTriangularTwoRatSubalg_iff (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M ∈ upperTriangularTwoRatSubalg ↔ M 1 0 = 0 := Iff.rfl

-- `upperTriangularTwoRatSubalg` is a finite-dimensional `ℚ`-algebra that is NOT Frobenius.
example :
    FiniteDimensional ℚ upperTriangularTwoRatSubalg ∧
      ¬ IsFrobeniusAlgebra ℚ upperTriangularTwoRatSubalg := by
  refine ⟨inferInstance, fun hF ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hF.exists_isFrobeniusFunctional
  let e00 : upperTriangularTwoRatSubalg := ⟨!![1, 0; 0, 0], rfl⟩
  let e01 : upperTriangularTwoRatSubalg := ⟨!![0, 1; 0, 0], rfl⟩
  let u : upperTriangularTwoRatSubalg := φ e00 • e01 - φ e01 • e00
  have hu_zero : u = 0 := by
    refine hφ.eq_zero_of_forall_right fun M ↦ ?_
    have hM : M.1 1 0 = 0 := M.2
    have hM00 : M * e00 = (M.1 0 0) • e00 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e00, Matrix.mul_apply, Fin.sum_univ_two, hM]
    have hM01 : M * e01 = (M.1 0 0) • e01 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e01, Matrix.mul_apply, Fin.sum_univ_two, hM]
    rw [mul_sub, mul_smul_comm, mul_smul_comm, hM00, hM01]; simp [map_sub, map_smul]; ring
  have hφ01 : φ e01 = 0 := by
    have h0 := congrArg (fun Z : upperTriangularTwoRatSubalg ↦ Z.1 0 0) hu_zero
    simp only [u, Subalgebra.coe_sub, Subalgebra.coe_smul, ZeroMemClass.coe_zero, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, e00, e01, Matrix.of_apply,
      Matrix.cons_val_zero] at h0
    linarith
  have he01_zero : e01 = 0 := by
    refine hφ.eq_zero_of_forall_left fun M ↦ ?_
    have hM : M.1 1 0 = 0 := M.2
    have heM : e01 * M = (M.1 1 1) • e01 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e01, Matrix.mul_apply, Fin.sum_univ_two, hM]
    rw [heM, map_smul, hφ01, smul_zero]
  have h1 := congrArg (fun Z : upperTriangularTwoRatSubalg ↦ Z.1 0 1) he01_zero
  simp [e01] at h1

-- `DualNumber ℚ` is a symmetric Frobenius algebra over `ℚ`.
private theorem dualNumber_rat_symmetric : IsSymmetricAlgebra ℚ (DualNumber ℚ) := by
  refine ⟨⟨TrivSqZeroExt.sndHom ℚ ℚ,
    LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩,
    fun a b ↦ by simp [mul_comm, add_comm]⟩⟩
  · have h1 := hx 1; have hε := hx DualNumber.eps
    simp only [TrivSqZeroExt.sndHom_apply, mul_one, DualNumber.snd_mul, DualNumber.fst_eps,
      DualNumber.snd_eps, mul_zero, add_zero] at h1 hε
    exact TrivSqZeroExt.ext hε h1
  · have h1 := hy 1; have hε := hy DualNumber.eps
    simp only [TrivSqZeroExt.sndHom_apply, one_mul, DualNumber.snd_mul, DualNumber.fst_eps,
      DualNumber.snd_eps, zero_mul, zero_add] at h1 hε
    exact TrivSqZeroExt.ext hε h1

-- `Matrix (Fin 2) (Fin 2) ℚ` is finite-dimensional, symmetric Frobenius, and separable.
example :
    FiniteDimensional ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSymmetricAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSeparableAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Maschke separability theorem**: any finite group algebra `MonoidAlgebra k G` over a field `k`
whose characteristic does not divide `|G|` is separable over `k`. -/
theorem isSeparableAlgebra_monoidAlgebra (k : Type*) (G : Type*) [Field k] [Group G] [Finite G]
    (hcard : (Nat.card G : k) ≠ 0) : IsSeparableAlgebra k (MonoidAlgebra k G) := by
  classical
  let _ := Fintype.ofFinite G
  have hcard' : (Fintype.card G : k) ≠ 0 := by simpa [Nat.card_eq_fintype_card] using hcard
  let e : MonoidAlgebra k G ⊗[k] (MonoidAlgebra k G)ᵐᵒᵖ :=
    (Fintype.card G : k)⁻¹ •
      ∑ g : G, MonoidAlgebra.single g (1 : k) ⊗ₜ[k] op (MonoidAlgebra.single g⁻¹ (1 : k))
  refine (isSeparableAlgebra_iff_exists_isSeparabilityIdempotent k _).mpr
    ⟨e, (isSeparabilityIdempotent_iff k e).mpr ⟨?_, fun a ↦ ?_⟩⟩
  · rw [map_smul, map_sum]
    simp only [mulOpLinear_tmul, unop_op, MonoidAlgebra.single_mul_single, mul_inv_cancel,
      mul_one, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard', one_smul, ← MonoidAlgebra.one_def]
  · have hsingle (h : G) :
        (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] (1 : (MonoidAlgebra k G)ᵐᵒᵖ)) * e =
          ((1 : MonoidAlgebra k G) ⊗ₜ[k] op (MonoidAlgebra.single h (1 : k))) * e := by
      rw [mul_smul_comm, mul_smul_comm, Finset.mul_sum, Finset.mul_sum]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← op_mul,
        MonoidAlgebra.single_mul_single]
      refine congrArg ((Fintype.card G : k)⁻¹ • ·) (Fintype.sum_equiv (Equiv.mulLeft h) _ _
        fun g ↦ by simp [mul_assoc])
    have ha : a = ∑ h : G, a.coeff h • MonoidAlgebra.single h (1 : k) := by
      ext g; simp [MonoidAlgebra.coeff_single]
    have hop : op a = ∑ h : G, a.coeff h • op (MonoidAlgebra.single h (1 : k)) := by
      conv_lhs => rw [ha]
      exact (map_sum (MulOpposite.opLinearEquiv k) _ _).trans
        (Finset.sum_congr rfl fun _ _ ↦ map_smul (MulOpposite.opLinearEquiv k) _ _)
    conv_lhs => rw [ha, TensorProduct.sum_tmul, Finset.sum_mul]
    rw [hop, TensorProduct.tmul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc, smul_mul_assoc,
        hsingle h]

-- `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` is symmetric Frobenius and separable over `ℚ`.
example :
    FiniteDimensional ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      IsSymmetricAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      IsSeparableAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  ⟨inferInstance, inferInstance,
    isSeparableAlgebra_monoidAlgebra ℚ (Multiplicative (ZMod 2)) (by norm_num)⟩

/-- Over any nontrivial commutative ring `R`, the dual numbers `DualNumber R` are NOT separable. -/
theorem not_isSeparableAlgebra_dualNumber (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsSeparableAlgebra R (DualNumber R) := by
  rw [isSeparableAlgebra_iff_exists_isSeparabilityIdempotent]
  rintro ⟨e, he⟩
  rw [isSeparabilityIdempotent_iff] at he
  let fstAlg : (DualNumber R)ᵐᵒᵖ →ₐ[R] DualNumber R :=
    (Algebra.ofId R (DualNumber R)).comp
      ((TrivSqZeroExt.fstHom R R R).comp (AlgEquiv.toOpposite R (DualNumber R)).symm.toAlgHom)
  let ψ : DualNumber R ⊗[R] (DualNumber R)ᵐᵒᵖ →ₐ[R] DualNumber R :=
    Algebra.TensorProduct.lift (AlgHom.id R (DualNumber R)) fstAlg fun _ _ ↦ Commute.all _ _
  have hmul (z : DualNumber R ⊗[R] (DualNumber R)ᵐᵒᵖ) :
      (ψ z).fst = (mulOpLinear R (DualNumber R) z).fst := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [ψ, fstAlg, Algebra.algebraMap_eq_smul_one, mul_comm]
    | add _ _ hx hy => simp [map_add, hx, hy]
  have h0 : DualNumber.eps * ψ e = 0 := by simpa [ψ, fstAlg] using congrArg ψ (he.2 DualNumber.eps)
  have h1 : (ψ e).fst = 1 := by simpa [he.1] using hmul e
  have h2 : (DualNumber.eps * ψ e).snd = 0 := congrArg TrivSqZeroExt.snd h0
  simp [h1] at h2

-- `DualNumber ℚ` is finite-dimensional, symmetric Frobenius, and NOT separable over `ℚ`.
example :
    FiniteDimensional ℚ (DualNumber ℚ) ∧ IsSymmetricAlgebra ℚ (DualNumber ℚ) ∧
      ¬ IsSeparableAlgebra ℚ (DualNumber ℚ) :=
  ⟨inferInstance, dualNumber_rat_symmetric, not_isSeparableAlgebra_dualNumber ℚ⟩

end Witnesses

end PaperLib.RepresentationTheory.FrobeniusAlmostSplit
