module

public import Mathlib.Algebra.Azumaya.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.RingTheory.Unramified.Field
public import TauCeti.Algebra.Central.BaseChange
public import TauCeti.Algebra.Lie.Derivation.Center
public import TauCeti.Algebra.Subalgebra.Center

import PaperLib.Algebra.BrauerGroup.Azumaya
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Base Derivations, Separability Tensors, and Inner Derivations of Azumaya Algebras

This module develops the differential and Lie-algebraic theory of central algebras and Azumaya
algebras over commutative rings, following Auslander--Goldman, Hochschild, Jacobson, and Noether:

1. **Center annihilation and induced base-ring derivations along scalar towers**:
   Every `K`-derivation of a central `K`-algebra `A` kills `Subalgebra.center K A`, so
   `TauCeti.derivationLieAlgebra.restrictCenter K A = 0` and the Lie bracket is bilinear over
   `Subalgebra.center K A`. Along a tower `R → K → A` with `Algebra.IsCentral K A` and
   `FaithfulSMul K A`, transporting center restriction across `TauCeti.centerAlgEquivOfIsCentral`
   yields `PaperLib.DerivationLieAlgebra.baseDerivation R K A :
   TauCeti.derivationLieAlgebra R A →ₗ⁅R⁆ Derivation R K K`, obeying the semilinear Leibniz rule
   `PaperLib.DerivationLieAlgebra.apply_smul_of_isCentral` and vanishing on inner derivations.
   Scalar restriction gives `PaperLib.DerivationLieAlgebra.restrictScalarsToKerLieEquiv :
   TauCeti.derivationLieAlgebra K A ≃ₗ⁅R⁆ (baseDerivation R K A).ker`, upgrading to
   `TauCeti.derivationLieAlgebra K A ≃ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` when
   `Subsingleton (Derivation R K K)` holds (e.g. formally unramified or separable field extensions).
2. **Splitting of base derivations under free scalar extension**:
   Tensoring `d : Derivation R K K` with `id_B` gives
   `PaperLib.DerivationLieAlgebra.lTensorBaseLieHom R K B :
   Derivation R K K →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R (K ⊗[R] B)`. Unit retractions `B →ₗ[R] R`
   transfer faithfulness to `K ⊗[R] B`, making `lTensorBaseLieHom R K B` an `R`-Lie right inverse to
   `baseDerivation R K (K ⊗[R] B)` when `K` is `R`-free and `B` is `R`-central.
3. **Noether--Hochschild--Jacobson inner derivation theorem for Azumaya algebras**:
   For an Azumaya `R`-algebra `A` and `φ : A →ₗ[R] R`, the preimage
   `PaperLib.IsAzumaya.separabilityElem φ` of `(Algebra.linearMap R A).comp φ` under
   `AlgHom.mulLeftRight R A` satisfies `(a ⊗ₜ 1) * e = (1 ⊗ₜ op a) * e`. Contracting via
   `PaperLib.DerivationLieAlgebra.mulDerContraction` (`u ⊗ₜ op v ↦ u * D v`) represents every
   `R`-derivation `D` as `TauCeti.innerDerivation R (-mulDerContraction D e)` when `φ 1 = 1`,
   proving surjectivity of `TauCeti.innerDerivation R`, inducing
   `(A ⧸ (Subalgebra.center R A).toSubmodule) ≃ₗ[R] TauCeti.derivationLieAlgebra R A`, and yielding
   innerness of all derivations on finite-dimensional central simple algebras over arbitrary fields.
4. **Outer `ℤ`-derivation on the Lipschitz integral Hamilton quaternions `ℍ[ℤ]`**:
   While `ℍ[ℤ]` is central over `ℤ`, free of rank `4`, and a domain, all imaginary coordinates of
   inner `ℤ`-derivations on `ℍ[ℤ]` are even, whereas `PaperLib.Quaternion.halfConjIDerivation` sends
   `k` to `-j`. Thus `TauCeti.innerDerivation ℤ` is not surjective on `ℍ[ℤ]` (hence
   `¬ IsAzumaya ℤ ℍ[ℤ]`), contrasted with active positive witnesses on `Matrix (Fin 2) (Fin 2) ℤ`.

## Main definitions

* `PaperLib.LieSubalgebra.instLieAlgebraOfIsScalarTower`: scalar-tower `LieAlgebra` on
  `LieSubalgebra`.
* `PaperLib.DerivationLieAlgebra.baseDerivation`,
  `PaperLib.DerivationLieAlgebra.restrictScalarsLieHom`,
  `PaperLib.DerivationLieAlgebra.restrictScalarsToKerLieEquiv`,
  `PaperLib.DerivationLieAlgebra.restrictScalarsLieEquivOfSubsingleton`,
  `PaperLib.DerivationLieAlgebra.restrictScalarsLieEquivOfFormallyUnramified`,
  `PaperLib.DerivationLieAlgebra.restrictScalarsLieEquivOfIsSeparable`: induced base derivations
  and scalar-restriction Lie equivalences.
* `PaperLib.DerivationLieAlgebra.lTensorBaseLieHom`,
  `PaperLib.DerivationLieAlgebra.mulDerContraction`: tensor splitting and enveloping contraction.
* `PaperLib.IsAzumaya.separabilityElem`,
  `PaperLib.IsAzumaya.quotientCenterLinearEquivDerivation`: Azumaya separability elements and
  canonical quotient isomorphism `A ⧸ Z_R(A) ≃ₗ[R] Der_R(A)`.
* `PaperLib.Quaternion.halfConjIDerivation`: explicit outer `ℤ`-derivation on `ℍ[ℤ]`.

## Main results

* `PaperLib.DerivationLieAlgebra.apply_eq_zero_of_mem_center`,
  `PaperLib.DerivationLieAlgebra.restrictCenter_eq_zero_of_isCentral`,
  `PaperLib.DerivationLieAlgebra.algebraMap_center_smul`,
  `PaperLib.DerivationLieAlgebra.lie_center_smul_of_isCentral`: center vanishing and central
  scalars.
* `PaperLib.DerivationLieAlgebra.apply_smul_of_isCentral`,
  `PaperLib.DerivationLieAlgebra.baseDerivation_innerDerivation`,
  `PaperLib.DerivationLieAlgebra.range_restrictScalarsLieHom_eq_ker_baseDerivation`: semilinear
  Leibniz rule, vanishing on inner derivations, and exactness of scalar restriction.
* `PaperLib.DerivationLieAlgebra.faithfulSMul_baseChange_of_retraction`,
  `PaperLib.DerivationLieAlgebra.baseDerivation_lTensorBaseLieHom`,
  `PaperLib.DerivationLieAlgebra.baseDerivation_comp_lTensorBaseLieHom`,
  `PaperLib.DerivationLieAlgebra.baseDerivation_tensorProduct_surjective`: splitting on `K ⊗[R] B`.
* `PaperLib.Algebra.innerDerivation_eq_zero_iff`,
  `PaperLib.Algebra.ker_toLinearMap_innerDerivation`: kernel of inner derivations.
* `PaperLib.IsAzumaya.tmul_one_mul_separabilityElem`,
  `PaperLib.IsAzumaya.exists_separabilityElem`,
  `PaperLib.IsAzumaya.innerDerivation_neg_mulDerContraction_separabilityElem`,
  `PaperLib.IsAzumaya.innerDerivation_surjective`,
  `PaperLib.Algebra.innerDerivation_surjective_of_isSimpleRing`: separability elements and
  Noether--Hochschild--Jacobson inner derivation theorem.
* `PaperLib.Quaternion.two_dvd_imJ_innerDerivation`,
  `PaperLib.Quaternion.halfConjIDerivation_notMem_range_innerDerivation`,
  `PaperLib.Quaternion.not_surjective_innerDerivation_int`,
  `PaperLib.Quaternion.not_isAzumaya_int`,
  `PaperLib.Algebra.innerDerivation_matrix_two_int_surjective`,
  `PaperLib.Algebra.nontrivial_derivationLieAlgebra_matrix_two_int`: outer derivation on `ℍ[ℤ]` and
  matrix witnesses over `ℤ`.

## References

* G. Hochschild, *On the Cohomology Groups of an Associative Algebra*, Ann. of Math. **46** (1945),
  58--67, doi:10.2307/1969145.
* M. Auslander and O. Goldman, *The Brauer group of a commutative ring*, Trans. Amer. Math. Soc.
  **97** (1960), 367--409, doi:10.1090/s0002-9947-1960-0121392-6.
* A. Rosenberg and D. Zelinsky, *Automorphisms of separable algebras*, Pacific J. Math. **11**
  (1961), 1109--1117, doi:10.2140/pjm.1961.11.1109.
* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*, Lecture Notes in
  Mathematics **181**, Springer-Verlag, 1971, doi:10.1007/bfb0061226.
* R. S. Pierce, *Associative Algebras*, Graduate Texts in Mathematics **88**, Springer, 1982,
  doi:10.1007/978-1-4757-0163-0.
* N. Jacobson, *Basic Algebra II*, 2nd ed., W. H. Freeman, 1989, ISBN 0-7167-1933-9.

## Tags

central algebra, Azumaya algebra, derivation, inner derivation, separability element, quaternions
-/

public section

open scoped TensorProduct Quaternion
open MulOpposite

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PaperLib

namespace LieSubalgebra

/-- Any `K`-Lie subalgebra `L'` of a Lie algebra `L` over a compatible scalar action `R → K`
inherits an `R`-Lie algebra structure extending its `R`-module structure. -/
scoped instance instLieAlgebraOfIsScalarTower {R K L : Type*} [CommRing R] [CommRing K] [LieRing L]
    [LieAlgebra K L] [SMul R K] [Module R L] [IsScalarTower R K L] (L' : LieSubalgebra K L) :
    LieAlgebra R L' where
  lie_smul t x y := by rw [← smul_one_smul K t y, lie_smul, smul_one_smul]

end LieSubalgebra

/-! ### Vanishing center restriction and induced base-ring derivations -/

namespace DerivationLieAlgebra

open TauCeti TauCeti.derivationLieAlgebra
open scoped PaperLib.LieSubalgebra

section CenterScalar

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Pointwise central multiplication of a `K`-derivation `D` by
`algebraMap K (Subalgebra.center K A) k` agrees with `K`-scalar multiplication `k • D`. -/
@[simp, grind =]
theorem algebraMap_toCenter_smul (k : K) (D : derivationLieAlgebra K A) :
    algebraMap K (Subalgebra.center K A) k • D = k • D := by
  ext a; simp [Algebra.smul_def]

/-- Pointwise central multiplication of a `K`-derivation `D` by `algebraMap K A k` agrees with
`K`-scalar multiplication `k • D`. -/
@[grind =]
theorem algebraMap_center_smul (k : K) (D : derivationLieAlgebra K A) :
    (⟨algebraMap K A k, Subalgebra.algebraMap_mem _ k⟩ : Subalgebra.center K A) • D = k • D := by
  simp

/-- The Lie bracket of `K`-derivations commutes with central scalar multiplication by
`algebraMap K A k` in the right argument. -/
@[grind =]
theorem lie_algebraMap_center_smul (k : K) (D₁ D₂ : TauCeti.derivationLieAlgebra K A) :
    ⁅D₁, (⟨algebraMap K A k, Subalgebra.algebraMap_mem _ k⟩ : Subalgebra.center K A) • D₂⁆ =
      k • ⁅D₁, D₂⁆ := by
  rw [algebraMap_center_smul, lie_smul]

end CenterScalar

section IsCentralVanishing

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]

/-- Every `K`-linear derivation of a central `K`-algebra vanishes on `Subalgebra.center K A`. -/
theorem apply_eq_zero_of_mem_center (D : derivationLieAlgebra K A) {z : A}
    (hz : z ∈ Subalgebra.center K A) : (D : Module.End K A) z = 0 := by
  obtain ⟨k, hk⟩ := (Algebra.IsCentral.mem_center_iff K).mp hz
  rw [hk, map_algebraMap]

variable (K A) in
/-- For a central `K`-algebra `A`, the center-restriction Lie algebra homomorphism
`restrictCenter K A : derivationLieAlgebra K A →ₗ⁅K⁆ Derivation K (Z_K(A)) (Z_K(A))` is zero. -/
@[simp, grind =]
theorem restrictCenter_eq_zero_of_isCentral : restrictCenter K A = 0 := by
  ext D z; simp [apply_eq_zero_of_mem_center D z.property]

/-- Over a central `K`-algebra `A`, the Lie bracket on `derivationLieAlgebra K A` is linear in the
second argument over `Subalgebra.center K A`. -/
@[simp, grind =]
theorem lie_center_smul_of_isCentral (D₁ D₂ : derivationLieAlgebra K A)
    (z : Subalgebra.center K A) : ⁅D₁, z • D₂⁆ = z • ⁅D₁, D₂⁆ := by
  rw [lie_center_smul, restrictCenter_eq_zero_of_isCentral]; simp

/-- Over a central `K`-algebra `A`, the Lie bracket on `derivationLieAlgebra K A` is linear in the
first argument over `Subalgebra.center K A`. -/
@[simp, grind =]
theorem center_smul_lie_of_isCentral (D₁ D₂ : derivationLieAlgebra K A)
    (z : Subalgebra.center K A) : ⁅z • D₁, D₂⁆ = z • ⁅D₁, D₂⁆ := by
  rw [← lie_skew, lie_center_smul_of_isCentral, ← smul_neg, lie_skew]

/-- Over a central `K`-algebra `A` with faithful `K`-scalars, central multiplication by
`z : Subalgebra.center K A` agrees with scalar multiplication by
`TauCeti.centerAlgEquivOfIsCentral K A z`. -/
theorem center_smul_eq_centerAlgEquivOfIsCentral_smul [FaithfulSMul K A]
    (z : Subalgebra.center K A) (D : derivationLieAlgebra K A) :
    z • D = TauCeti.centerAlgEquivOfIsCentral K A z • D := by
  rw [← algebraMap_center_smul]
  congr 1; ext
  exact (TauCeti.algebraMap_centerAlgEquivOfIsCentral K A z).symm

end IsCentralVanishing

section BaseDerivation

/-- For any `R`-derivation `D` of `A` and any scalar `k : K`, `D (algebraMap K A k)` lies in
`Subalgebra.center K A`. -/
theorem map_algebraMap_mem_center {R K A : Type*} [CommRing R] [CommRing K] [Ring A]
    [Algebra K A] [Algebra R A] (D : derivationLieAlgebra R A) (k : K) :
    (D : Module.End R A) (algebraMap K A k) ∈ Subalgebra.center K A := by
  have hk : algebraMap K A k ∈ Subalgebra.center R A :=
    Subalgebra.mem_center_iff.mpr fun a ↦ (Algebra.commutes k a).symm
  exact Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (map_mem_center D hk))

variable (R K A : Type*) [CommRing R] [CommRing K] [Ring A]
  [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A]
  [Algebra.IsCentral K A] [FaithfulSMul K A]

/-- Induced base-ring derivation homomorphism `∂_K : Der_R(A) →ₗ⁅R⁆ Der_R(K)` along a compatible
scalar tower `R → K → A` when `A` is central over `K` with faithful `K`-scalars, uniquely
determined by `algebraMap K A (baseDerivation R K A D k) = D (algebraMap K A k)`. -/
noncomputable def baseDerivation : derivationLieAlgebra R A →ₗ⁅R⁆ Derivation R K K :=
  let hinj : Function.Injective (algebraMap K A) := FaithfulSMul.algebraMap_injective K A
  let f : derivationLieAlgebra R A → K → K := fun D k ↦
    TauCeti.centerAlgEquivOfIsCentral K A
      ⟨(D : Module.End R A) (algebraMap K A k), map_algebraMap_mem_center D k⟩
  have hf : ∀ (D : derivationLieAlgebra R A) (k : K),
      algebraMap K A (f D k) = (D : Module.End R A) (algebraMap K A k) := fun D k ↦
    TauCeti.algebraMap_centerAlgEquivOfIsCentral K A _
  have hsmul : ∀ (r : R) (y : K), algebraMap K A (r • y) = r • algebraMap K A y := fun r y ↦ by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R K A, ← Algebra.smul_def]
  { toFun := fun D ↦
      Derivation.mk'
        { toFun := f D
          map_add' := fun x y ↦ hinj <| by rw [map_add, hf, map_add, map_add, hf, hf]
          map_smul' := fun r x ↦ hinj <| by
            rw [RingHom.id_apply, hf, hsmul, map_smul, hsmul, hf] }
        fun x y ↦ hinj <| by
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [hf, map_mul, leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
            hf, hf, Algebra.commutes y ((D : Module.End R A) (algebraMap K A x)), add_comm]
    map_add' := fun D₁ D₂ ↦ Derivation.ext fun k ↦ hinj <| by simp [hf]
    map_smul' := fun r D ↦ Derivation.ext fun k ↦ hinj <| by simp [hf, hsmul]
    map_lie' := fun {D₁ D₂} ↦ Derivation.ext fun k ↦ hinj <| by
      change algebraMap K A (f ⁅D₁, D₂⁆ k) = algebraMap K A (f D₁ (f D₂ k) - f D₂ (f D₁ k))
      rw [map_sub, hf, LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
        mul_apply_eq_comp, mul_apply_eq_comp, ← hf D₂ k, ← hf D₁ k, ← hf D₁ (f D₂ k),
        ← hf D₂ (f D₁ k)] }

variable {R K A}

/-- Explicit coordinate formula for `baseDerivation R K A` via `centerAlgEquivOfIsCentral`. -/
theorem baseDerivation_def (D : derivationLieAlgebra R A) (k : K) :
    baseDerivation R K A D k =
      TauCeti.centerAlgEquivOfIsCentral K A
        ⟨(D : Module.End R A) (algebraMap K A k), map_algebraMap_mem_center D k⟩ := by rfl

/-- Defining intertwining identity for `baseDerivation R K A`: applying `algebraMap K A` to
`baseDerivation R K A D k` recovers `(D : Module.End R A) (algebraMap K A k)`. -/
@[simp, grind =]
theorem algebraMap_baseDerivation_apply (D : derivationLieAlgebra R A) (k : K) :
    algebraMap K A (baseDerivation R K A D k) = (D : Module.End R A) (algebraMap K A k) :=
  TauCeti.algebraMap_centerAlgEquivOfIsCentral K A
    ⟨(D : Module.End R A) (algebraMap K A k), map_algebraMap_mem_center D k⟩

/-- Uniqueness characterization of `baseDerivation R K A D` by its action on `algebraMap K A k`. -/
theorem baseDerivation_eq_iff {D : derivationLieAlgebra R A} {d : Derivation R K K} :
    baseDerivation R K A D = d ↔
      ∀ k : K, (D : Module.End R A) (algebraMap K A k) = algebraMap K A (d k) := by
  rw [Derivation.ext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [← (FaithfulSMul.algebraMap_injective K A).eq_iff, algebraMap_baseDerivation_apply]

/-- Semilinear Leibniz identity for an `R`-derivation `D` of a central `K`-algebra `A` with
faithful `K`-scalars: `D (k • a) = baseDerivation R K A D k • a + k • D a`. -/
theorem apply_smul_of_isCentral (D : derivationLieAlgebra R A) (k : K) (a : A) :
    (D : Module.End R A) (k • a) =
      baseDerivation R K A D k • a + k • (D : Module.End R A) a := by
  rw [Algebra.smul_def, leibniz, ← algebraMap_baseDerivation_apply, ← Algebra.smul_def,
    ← Algebra.smul_def]

/-- Every inner `R`-derivation of `A` induces the zero base derivation on `K`. -/
@[simp, grind =]
theorem baseDerivation_innerDerivation (b : A) :
    baseDerivation R K A (TauCeti.innerDerivation R b) = 0 := by
  rw [baseDerivation_eq_iff]; intro k; simp [Ring.lie_def, (Algebra.commutes k b).symm]

/-- `baseDerivation R K A D = 0` holds iff `D` vanishes on `algebraMap K A k` for all `k : K`. -/
theorem baseDerivation_eq_zero_iff {D : derivationLieAlgebra R A} :
    baseDerivation R K A D = 0 ↔ ∀ k : K, (D : Module.End R A) (algebraMap K A k) = 0 := by
  rw [baseDerivation_eq_iff]; simp

/-- Membership in `(baseDerivation R K A).ker` holds iff `D` kills the image of `algebraMap K A`. -/
@[grind =]
theorem mem_ker_baseDerivation_iff {D : derivationLieAlgebra R A} :
    D ∈ (baseDerivation R K A).ker ↔ ∀ k : K, (D : Module.End R A) (algebraMap K A k) = 0 := by
  rw [LieHom.mem_ker, baseDerivation_eq_zero_iff]

end BaseDerivation

section RestrictScalars

variable (R K A : Type*) [CommRing R] [CommRing K] [Ring A]
  [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A]

/-- Restriction of scalars from `K` to `R` as an `R`-Lie algebra homomorphism
`derivationLieAlgebra K A →ₗ⁅R⁆ derivationLieAlgebra R A`. -/
def restrictScalarsLieHom : derivationLieAlgebra K A →ₗ⁅R⁆ derivationLieAlgebra R A where
  toFun E := ⟨(E : Module.End K A).restrictScalars R,
    TauCeti.mem_derivationLieAlgebra.mpr (leibniz E)⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  map_lie' := fun {_ _} ↦ by rfl

variable {R K A}

/-- Underlying `R`-linear endomorphism of `restrictScalarsLieHom R K A E`. -/
theorem restrictScalarsLieHom_def (E : derivationLieAlgebra K A) :
    (restrictScalarsLieHom R K A E : Module.End R A) =
      (E : Module.End K A).restrictScalars R := by rfl

/-- Evaluating `restrictScalarsLieHom R K A E` at `a : A` agrees with `(E : Module.End K A) a`. -/
@[simp, grind =]
theorem restrictScalarsLieHom_apply (E : derivationLieAlgebra K A) (a : A) :
    (restrictScalarsLieHom R K A E : Module.End R A) a = (E : Module.End K A) a := by rfl

/-- Scalar restriction `restrictScalarsLieHom R K A` is injective. -/
theorem restrictScalarsLieHom_injective :
    Function.Injective (restrictScalarsLieHom R K A) := fun _ _ h ↦
  ext fun a ↦ LinearMap.congr_fun (congrArg Subtype.val h) a

section FaithfulCentral

variable [Algebra.IsCentral K A] [FaithfulSMul K A]

/-- Every `K`-linear derivation induces the zero base derivation on `K` after scalar restriction to
`R`. -/
@[simp, grind =]
theorem baseDerivation_restrictScalarsLieHom (E : derivationLieAlgebra K A) :
    baseDerivation R K A (restrictScalarsLieHom R K A E) = 0 := by
  rw [baseDerivation_eq_zero_iff]; intro k; simp

/-- The image of `restrictScalarsLieHom R K A` equals `(baseDerivation R K A).ker`. -/
theorem range_restrictScalarsLieHom_eq_ker_baseDerivation :
    (restrictScalarsLieHom R K A).range = (baseDerivation R K A).ker := by
  ext D
  change D ∈ (restrictScalarsLieHom R K A).range ↔ D ∈ (baseDerivation R K A).ker
  rw [LieHom.mem_range, mem_ker_baseDerivation_iff]
  refine ⟨fun ⟨E, hE⟩ k ↦ by simp [← hE], fun hD ↦ ?_⟩
  refine ⟨⟨{ toFun := (D : Module.End R A)
             map_add' := map_add (D : Module.End R A)
             map_smul' := fun k a ↦ by
               have h0 : baseDerivation R K A D = 0 := baseDerivation_eq_zero_iff.mpr hD
               simpa [h0] using apply_smul_of_isCentral (R := R) D k a },
           TauCeti.mem_derivationLieAlgebra.mpr (leibniz D)⟩, ?_⟩
  ext a; rfl

variable (R K A) in
/-- Explicit `R`-Lie algebra isomorphism `Der_K(A) ≃ₗ⁅R⁆ ker(∂_K)` sending each `K`-derivation to
its `R`-scalar restriction and upgrading any `D ∈ (baseDerivation R K A).ker` to a `K`-linear
derivation via `apply_smul_of_isCentral`. -/
noncomputable def restrictScalarsToKerLieEquiv :
    derivationLieAlgebra K A ≃ₗ⁅R⁆ (baseDerivation R K A).ker where
  toFun E := ⟨restrictScalarsLieHom R K A E,
    LieHom.mem_ker.mpr (baseDerivation_restrictScalarsLieHom E)⟩
  invFun D :=
    ⟨{ toFun := ((D : derivationLieAlgebra R A) : Module.End R A)
       map_add' := map_add ((D : derivationLieAlgebra R A) : Module.End R A)
       map_smul' := fun k a ↦ by
         have hk0 : baseDerivation R K A (D : derivationLieAlgebra R A) k = 0 := by
           rw [LieHom.mem_ker.mp D.2]; rfl
         simpa [hk0] using
           apply_smul_of_isCentral (R := R) (D : derivationLieAlgebra R A) k a },
      TauCeti.mem_derivationLieAlgebra.mpr (leibniz (D : derivationLieAlgebra R A))⟩
  map_add' _ _ := by rfl
  map_smul' r E := Subtype.ext ((restrictScalarsLieHom R K A).map_smul r E)
  map_lie' := fun {_ _} ↦ by rfl
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (ext fun _ ↦ rfl)

/-- Forward underlying `R`-derivation of `restrictScalarsToKerLieEquiv R K A`. -/
theorem restrictScalarsToKerLieEquiv_def (E : derivationLieAlgebra K A) :
    (restrictScalarsToKerLieEquiv R K A E : derivationLieAlgebra R A) =
      restrictScalarsLieHom R K A E := by rfl

/-- Underlying evaluation of `restrictScalarsToKerLieEquiv R K A E` at `a : A`. -/
@[simp, grind =]
theorem restrictScalarsToKerLieEquiv_apply_coe (E : derivationLieAlgebra K A) (a : A) :
    (((restrictScalarsToKerLieEquiv R K A E : derivationLieAlgebra R A) : Module.End R A)) a =
      (E : Module.End K A) a := by rfl

/-- Underlying evaluation of `(restrictScalarsToKerLieEquiv R K A).symm D` at `a : A`. -/
@[simp, grind =]
theorem restrictScalarsToKerLieEquiv_symm_apply_coe (D : (baseDerivation R K A).ker) (a : A) :
    ((restrictScalarsToKerLieEquiv R K A).symm D : Module.End K A) a =
      ((D : derivationLieAlgebra R A) : Module.End R A) a := by
  rw [← restrictScalarsToKerLieEquiv_apply_coe (R := R), LieEquiv.apply_symm_apply]

section SubsingletonBaseDer

variable (R K A)

/-- When `Derivation R K K` is subsingleton, `baseDerivation R K A` is zero. -/
@[simp, grind =]
theorem baseDerivation_eq_zero_of_subsingleton [Subsingleton (Derivation R K K)] :
    baseDerivation R K A = 0 :=
  LieHom.ext fun _ ↦ Subsingleton.elim _ _

/-- When `Derivation R K K` is subsingleton, restriction of scalars from `K` to `R` is an `R`-Lie
algebra isomorphism `Der_K(A) ≃ₗ⁅R⁆ Der_R(A)`. -/
noncomputable def restrictScalarsLieEquivOfSubsingleton [Subsingleton (Derivation R K K)] :
    derivationLieAlgebra K A ≃ₗ⁅R⁆ derivationLieAlgebra R A where
  toFun := restrictScalarsLieHom R K A
  invFun D := (restrictScalarsToKerLieEquiv R K A).symm
    ⟨D, LieHom.mem_ker.mpr (Subsingleton.elim _ _)⟩
  map_add' := map_add (restrictScalarsLieHom R K A)
  map_smul' := map_smul (restrictScalarsLieHom R K A)
  map_lie' := LieHom.map_lie (restrictScalarsLieHom R K A) _ _
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ext fun _ ↦ rfl

variable {R K A}

/-- Forward map of `restrictScalarsLieEquivOfSubsingleton` agrees with `restrictScalarsLieHom`. -/
theorem restrictScalarsLieEquivOfSubsingleton_def [Subsingleton (Derivation R K K)]
    (E : derivationLieAlgebra K A) :
    restrictScalarsLieEquivOfSubsingleton R K A E = restrictScalarsLieHom R K A E := by rfl

/-- Evaluating `restrictScalarsLieEquivOfSubsingleton R K A E` at `a : A`. -/
@[simp, grind =]
theorem restrictScalarsLieEquivOfSubsingleton_apply [Subsingleton (Derivation R K K)]
    (E : derivationLieAlgebra K A) (a : A) :
    (restrictScalarsLieEquivOfSubsingleton R K A E : Module.End R A) a =
      (E : Module.End K A) a := by rfl

/-- Evaluating `(restrictScalarsLieEquivOfSubsingleton R K A).symm D` at `a : A`. -/
@[simp, grind =]
theorem restrictScalarsLieEquivOfSubsingleton_symm_apply [Subsingleton (Derivation R K K)]
    (D : derivationLieAlgebra R A) (a : A) :
    ((restrictScalarsLieEquivOfSubsingleton R K A).symm D : Module.End K A) a =
      (D : Module.End R A) a := by
  rw [← restrictScalarsLieEquivOfSubsingleton_apply (R := R), LieEquiv.apply_symm_apply]

end SubsingletonBaseDer

section FormallyUnramified

private theorem subsingleton_derivation_of_formallyUnramified (R₀ K₀ : Type*) [CommRing R₀]
    [CommRing K₀] [Algebra R₀ K₀] [Algebra.FormallyUnramified R₀ K₀] :
    Subsingleton (Derivation R₀ K₀ K₀) :=
  (KaehlerDifferential.linearMapEquivDerivation R₀ K₀).symm.injective.subsingleton

variable (R K A)

/-- When `K` is formally unramified over `R`, `baseDerivation R K A` vanishes identically. -/
@[simp, grind =]
theorem baseDerivation_eq_zero_of_formallyUnramified [Algebra.FormallyUnramified R K] :
    baseDerivation R K A = 0 := by
  have := subsingleton_derivation_of_formallyUnramified R K
  exact baseDerivation_eq_zero_of_subsingleton R K A

/-- When `K` is formally unramified over `R`, restriction of scalars defines an `R`-Lie algebra
isomorphism `Der_K(A) ≃ₗ⁅R⁆ Der_R(A)`. -/
noncomputable def restrictScalarsLieEquivOfFormallyUnramified [Algebra.FormallyUnramified R K] :
    derivationLieAlgebra K A ≃ₗ⁅R⁆ derivationLieAlgebra R A :=
  have := subsingleton_derivation_of_formallyUnramified R K
  restrictScalarsLieEquivOfSubsingleton R K A

variable {R K A}

/-- Forward map of `restrictScalarsLieEquivOfFormallyUnramified` is `restrictScalarsLieHom`. -/
theorem restrictScalarsLieEquivOfFormallyUnramified_def [Algebra.FormallyUnramified R K]
    (E : derivationLieAlgebra K A) :
    restrictScalarsLieEquivOfFormallyUnramified R K A E = restrictScalarsLieHom R K A E := by rfl

/-- Evaluating `restrictScalarsLieEquivOfFormallyUnramified R K A E` at `a : A`. -/
@[simp, grind =]
theorem restrictScalarsLieEquivOfFormallyUnramified_apply [Algebra.FormallyUnramified R K]
    (E : derivationLieAlgebra K A) (a : A) :
    (restrictScalarsLieEquivOfFormallyUnramified R K A E : Module.End R A) a =
      (E : Module.End K A) a := by rfl

/-- Evaluating `(restrictScalarsLieEquivOfFormallyUnramified R K A).symm D` at `a : A`. -/
@[simp, grind =]
theorem restrictScalarsLieEquivOfFormallyUnramified_symm_apply [Algebra.FormallyUnramified R K]
    (D : derivationLieAlgebra R A) (a : A) :
    ((restrictScalarsLieEquivOfFormallyUnramified R K A).symm D : Module.End K A) a =
      (D : Module.End R A) a := by
  rw [← restrictScalarsLieEquivOfFormallyUnramified_apply (R := R), LieEquiv.apply_symm_apply]

end FormallyUnramified

end FaithfulCentral

end RestrictScalars

section SeparableFields

variable (R K A : Type*) [Field R] [Field K] [Ring A]
  [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A]
  [Algebra.IsCentral K A]

/-- Over a separable algebraic extension of fields `K / R`, `baseDerivation R K A` is zero whenever
`K` acts faithfully on `A` (which holds automatically for every nontrivial `A`). -/
@[simp, grind =]
theorem baseDerivation_eq_zero_of_isSeparable [Algebra.IsSeparable R K] [FaithfulSMul K A] :
    baseDerivation R K A = 0 := by
  have : Algebra.FormallyUnramified R K := Algebra.FormallyUnramified.of_isSeparable R K
  exact baseDerivation_eq_zero_of_formallyUnramified R K A

/-- Over a separable algebraic extension of fields `K / R` and any central `K`-algebra `A`,
restriction of scalars from `K` to `R` is an `R`-Lie algebra isomorphism
`Der_K(A) ≃ₗ⁅R⁆ Der_R(A)`. -/
def restrictScalarsLieEquivOfIsSeparable [Algebra.IsSeparable R K] :
    derivationLieAlgebra K A ≃ₗ⁅R⁆ derivationLieAlgebra R A where
  toFun := restrictScalarsLieHom R K A
  invFun D :=
    ⟨{ toFun := (D : Module.End R A)
       map_add' := map_add (D : Module.End R A)
       map_smul' := fun k a ↦ by
         rcases subsingleton_or_nontrivial A with hA | hA
         · exact Subsingleton.elim _ _
         · have h0 : baseDerivation R K A D = 0 := by simp
           simpa [h0] using apply_smul_of_isCentral (R := R) D k a },
      TauCeti.mem_derivationLieAlgebra.mpr (leibniz D)⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  map_lie' := fun {_ _} ↦ by rfl
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ext fun _ ↦ rfl

variable {R K A}

/-- Forward map of `restrictScalarsLieEquivOfIsSeparable` agrees with `restrictScalarsLieHom`. -/
theorem restrictScalarsLieEquivOfIsSeparable_def [Algebra.IsSeparable R K]
    (E : derivationLieAlgebra K A) :
    restrictScalarsLieEquivOfIsSeparable R K A E = restrictScalarsLieHom R K A E := by rfl

/-- Evaluating `restrictScalarsLieEquivOfIsSeparable R K A E` at `a : A`. -/
@[simp, grind =]
theorem restrictScalarsLieEquivOfIsSeparable_apply [Algebra.IsSeparable R K]
    (E : derivationLieAlgebra K A) (a : A) :
    (restrictScalarsLieEquivOfIsSeparable R K A E : Module.End R A) a =
      (E : Module.End K A) a := by rfl

/-- Evaluating `(restrictScalarsLieEquivOfIsSeparable R K A).symm D` at `a : A`. -/
@[simp, grind =]
theorem restrictScalarsLieEquivOfIsSeparable_symm_apply [Algebra.IsSeparable R K]
    (D : derivationLieAlgebra R A) (a : A) :
    ((restrictScalarsLieEquivOfIsSeparable R K A).symm D : Module.End K A) a =
      (D : Module.End R A) a := by
  rw [← restrictScalarsLieEquivOfIsSeparable_apply (R := R), LieEquiv.apply_symm_apply]

end SeparableFields

/-! ### Splitting of `baseDerivation` under free scalar extension `K ⊗[R] B` -/

section BaseDerivationSplit

section LTensorBase

variable (R K B : Type*) [CommRing R] [CommRing K] [Algebra R K] [Ring B] [Algebra R B]

/-- The `R`-Lie algebra homomorphism `σ : Der_R(K) →ₗ⁅R⁆ Der_R(K ⊗[R] B)` sending an
`R`-derivation `d` of `K` to the tensor operator `d ⊗ id_B = LinearMap.rTensor B d.toLinearMap`. -/
def lTensorBaseLieHom : Derivation R K K →ₗ⁅R⁆ derivationLieAlgebra R (K ⊗[R] B) where
  toFun d :=
    ⟨LinearMap.rTensor B d.toLinearMap, TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]; abel
      | tmul k₁ b₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]; abel
        | tmul k₂ b₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
            Derivation.coeFn_coe, d.leibniz k₁ k₂, smul_eq_mul, TensorProduct.add_tmul]
          rw [mul_comm k₁ (d k₂), mul_comm k₂ (d k₁), add_comm]⟩
  map_add' d₁ d₂ := Subtype.ext <| TensorProduct.ext' fun k b ↦
    TensorProduct.add_tmul (d₁ k) (d₂ k) b
  map_smul' r d := Subtype.ext <| TensorProduct.ext' fun k b ↦
    (TensorProduct.smul_tmul' r (d k) b).symm
  map_lie' {d₁ d₂} := Subtype.ext <| TensorProduct.ext' fun k b ↦
    TensorProduct.sub_tmul (d₁ (d₂ k)) (d₂ (d₁ k)) b

variable {R K B}

/-- Underlying `R`-linear endomorphism of `lTensorBaseLieHom R K B d` is `d ⊗ id_B`. -/
theorem lTensorBaseLieHom_def (d : Derivation R K K) :
    (lTensorBaseLieHom R K B d : Module.End R (K ⊗[R] B)) = LinearMap.rTensor B d.toLinearMap := by
  rfl

/-- Evaluating `lTensorBaseLieHom R K B d` on a pure tensor `k ⊗ₜ[R] b` yields `d k ⊗ₜ[R] b`. -/
@[simp, grind =] theorem lTensorBaseLieHom_apply_tmul (d : Derivation R K K) (k : K) (b : B) :
    (lTensorBaseLieHom R K B d : Module.End R (K ⊗[R] B)) (k ⊗ₜ[R] b) = d k ⊗ₜ[R] b := by rfl

/-- If an `R`-algebra `B` admits an `R`-linear retraction `φ : B →ₗ[R] R` with `φ 1 = 1`, then any
commutative `R`-algebra `K` acts faithfully on the scalar extension `K ⊗[R] B`. -/
theorem faithfulSMul_baseChange_of_retraction (hφ : ∃ φ : B →ₗ[R] R, φ 1 = 1) :
    FaithfulSMul K (K ⊗[R] B) := by
  obtain ⟨φ, hφ₁⟩ := hφ
  refine ⟨fun {k₁ k₂} hk ↦ ?_⟩
  let ret : K ⊗[R] B →ₗ[R] K := (TensorProduct.rid R K).toLinearMap.comp (LinearMap.lTensor K φ)
  have h1 := congrArg ret (hk (1 ⊗ₜ[R] (1 : B)))
  have eval_ret : ∀ k : K, ret (k • (1 ⊗ₜ[R] (1 : B))) = k := fun k ↦ by
    change TensorProduct.rid R K (LinearMap.lTensor K φ ((k * 1) ⊗ₜ[R] (1 : B))) = k
    simp [hφ₁]
  rwa [eval_ret k₁, eval_ret k₂] at h1

end LTensorBase

section SplitRightInverse

variable (R K B : Type*) [CommRing R] [CommRing K] [Algebra R K] [Module.Free R K]
  [Ring B] [Algebra R B] [Algebra.IsCentral R B] [FaithfulSMul K (K ⊗[R] B)]

variable {R K B} in
/-- For `R`-free `K` and `R`-central `B` with faithful `K`-action on `K ⊗[R] B`, `baseDerivation`
evaluated at `lTensorBaseLieHom R K B d` recovers `d`. -/
@[simp, grind =]
theorem baseDerivation_lTensorBaseLieHom (d : Derivation R K K) :
    baseDerivation R K (K ⊗[R] B) (lTensorBaseLieHom R K B d) = d := by
  rw [baseDerivation_eq_iff]; intro k; simp [Algebra.TensorProduct.algebraMap_apply]

/-- `lTensorBaseLieHom R K B` is an `R`-Lie algebra right inverse to
`baseDerivation R K (K ⊗[R] B)`. -/
@[simp, grind =]
theorem baseDerivation_comp_lTensorBaseLieHom :
    (baseDerivation R K (K ⊗[R] B)).comp (lTensorBaseLieHom R K B) = LieHom.id := by
  ext d k; simp

/-- When `K` acts faithfully on `K ⊗[R] B` (with `K` free and `B` central over `R`),
`lTensorBaseLieHom R K B` is injective. -/
theorem lTensorBaseLieHom_injective : Function.Injective (lTensorBaseLieHom R K B) :=
  Function.LeftInverse.injective baseDerivation_lTensorBaseLieHom

/-- Under free scalar extension of a central `R`-algebra `B` with faithful `K`-scalars,
`baseDerivation R K (K ⊗[R] B) : Der_R(K ⊗[R] B) → Der_R(K)` is surjective. -/
theorem baseDerivation_tensorProduct_surjective :
    Function.Surjective (baseDerivation R K (K ⊗[R] B)) := fun d ↦
  ⟨lTensorBaseLieHom R K B d, baseDerivation_lTensorBaseLieHom d⟩

end SplitRightInverse

end BaseDerivationSplit

/-! ### Enveloping contraction `mulDerContraction` -/

section MulDerContraction

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The `R`-linear contraction `μ_D : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A` associated to an `R`-derivation
`D : derivationLieAlgebra R A`, sending `u ⊗ₜ op v` to `u * D v`. -/
def mulDerContraction (D : derivationLieAlgebra R A) : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A :=
  TensorProduct.lift
    ((LinearMap.mul R A).compl₂
      ((D : Module.End R A).comp (MulOpposite.opLinearEquiv R).symm.toLinearMap))

/-- Explicit `TensorProduct.lift` presentation of `mulDerContraction D`. -/
theorem mulDerContraction_def (D : derivationLieAlgebra R A) :
    mulDerContraction D =
      TensorProduct.lift
        ((LinearMap.mul R A).compl₂
          ((D : Module.End R A).comp (MulOpposite.opLinearEquiv R).symm.toLinearMap)) := by rfl

/-- Evaluating `mulDerContraction D` on a pure tensor `u ⊗ₜ[R] w` gives `u * D w.unop`. -/
@[simp, grind =] theorem mulDerContraction_tmul (D : derivationLieAlgebra R A) (u : A) (w : Aᵐᵒᵖ) :
    mulDerContraction D (u ⊗ₜ[R] w) = u * (D : Module.End R A) w.unop := by rfl

/-- Left `A`-linearity of `mulDerContraction D` along `a ↦ a ⊗ₜ 1`. -/
theorem mulDerContraction_tmul_one_mul (D : derivationLieAlgebra R A) (a : A)
    (z : A ⊗[R] Aᵐᵒᵖ) :
    mulDerContraction D ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) = a * mulDerContraction D z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [mul_add, hx, hy]
  | tmul u w => simp [mul_assoc]

/-- Twisted right `A`-derivation law for `mulDerContraction D` along `a ↦ 1 ⊗ₜ op a`. -/
theorem mulDerContraction_one_tmul_op_mul (D : derivationLieAlgebra R A) (a : A)
    (z : A ⊗[R] Aᵐᵒᵖ) :
    mulDerContraction D (((1 : A) ⊗ₜ[R] op a) * z) =
      mulDerContraction D z * a +
        AlgHom.mulLeftRight R A z 1 * (D : Module.End R A) a := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy, add_mul]; abel
  | tmul u w =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mulDerContraction_tmul, unop_mul,
      unop_op, leibniz, mul_add, mul_assoc, AlgHom.mulLeftRight_apply]

end MulDerContraction

end DerivationLieAlgebra

/-! ### Kernel of `innerDerivation` -/

namespace Algebra

section InnerDerivationKer

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]

/-- An inner derivation `TauCeti.innerDerivation R z` vanishes iff `z ∈ Subalgebra.center R A`. -/
@[simp, grind =]
theorem innerDerivation_eq_zero_iff {z : A} :
    TauCeti.innerDerivation R z = 0 ↔ z ∈ Subalgebra.center R A := by
  rw [← Subtype.coe_inj, TauCeti.coe_innerDerivation, ZeroMemClass.coe_zero,
    TauCeti.LieAlgebra.ad_eq_zero_iff_mem_center]

/-- The `R`-linear kernel of `TauCeti.innerDerivation R` is
`(Subalgebra.center R A).toSubmodule`. -/
@[simp, grind =]
theorem ker_toLinearMap_innerDerivation :
    LinearMap.ker (TauCeti.innerDerivation R :
        A →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A).toLinearMap =
      (Subalgebra.center R A).toSubmodule := by
  ext z; exact innerDerivation_eq_zero_iff

end InnerDerivationKer

end Algebra

/-! ### Noether--Hochschild--Jacobson inner derivation theorem for Azumaya algebras -/

namespace IsAzumaya

section SeparabilityAndInner

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A] [_root_.IsAzumaya R A]

/-- Separability tensor `e_φ ∈ A ⊗[R] Aᵐᵒᵖ` associated to an `R`-linear functional `φ : A →ₗ[R] R`
on an Azumaya `R`-algebra `A`, defined as the unique preimage of `(Algebra.linearMap R A).comp φ`
under the enveloping isomorphism `AlgHom.mulLeftRight R A`. -/
noncomputable def separabilityElem (φ : A →ₗ[R] R) : A ⊗[R] Aᵐᵒᵖ :=
  (AlgEquiv.ofBijective (AlgHom.mulLeftRight R A) _root_.IsAzumaya.bij).symm
    ((_root_.Algebra.linearMap R A).comp φ)

/-- Defining preimage presentation of `PaperLib.IsAzumaya.separabilityElem φ`. -/
theorem separabilityElem_def (φ : A →ₗ[R] R) :
    separabilityElem φ =
      (AlgEquiv.ofBijective (AlgHom.mulLeftRight R A) _root_.IsAzumaya.bij).symm
        ((_root_.Algebra.linearMap R A).comp φ) := by rfl

/-- Applying `AlgHom.mulLeftRight R A (separabilityElem φ)` to `x : A` returns
`algebraMap R A (φ x)`. -/
@[simp, grind =] theorem mulLeftRight_separabilityElem_apply (φ : A →ₗ[R] R) (x : A) :
    AlgHom.mulLeftRight R A (separabilityElem φ) x = algebraMap R A (φ x) := by
  have heq : AlgHom.mulLeftRight R A (separabilityElem φ) =
      (_root_.Algebra.linearMap R A).comp φ :=
    (AlgEquiv.ofBijective (AlgHom.mulLeftRight R A) _root_.IsAzumaya.bij).apply_symm_apply _
  simp [heq]

/-- Uniqueness characterization of `PaperLib.IsAzumaya.separabilityElem φ` by its action under
`AlgHom.mulLeftRight R A`. -/
theorem eq_separabilityElem_iff {φ : A →ₗ[R] R} {e : A ⊗[R] Aᵐᵒᵖ} :
    e = separabilityElem φ ↔
      ∀ x : A, AlgHom.mulLeftRight R A e x = algebraMap R A (φ x) := by
  refine ⟨fun h x ↦ by rw [h, mulLeftRight_separabilityElem_apply], fun h ↦ ?_⟩
  apply (_root_.IsAzumaya.bij (R := R) (A := A)).injective
  ext x; rw [h x, mulLeftRight_separabilityElem_apply]

/-- When `φ 1 = 1`, `AlgHom.mulLeftRight R A (separabilityElem φ) 1 = 1`. -/
theorem mulLeftRight_separabilityElem_one {φ : A →ₗ[R] R} (hφ : φ 1 = 1) :
    AlgHom.mulLeftRight R A (separabilityElem φ) 1 = 1 := by
  rw [mulLeftRight_separabilityElem_apply, hφ, map_one]

/-- Centralizing bimodule identity `(a ⊗ₜ 1) * e = (1 ⊗ₜ op a) * e` for
`PaperLib.IsAzumaya.separabilityElem` over an Azumaya `R`-algebra `A`. -/
theorem tmul_one_mul_separabilityElem (φ : A →ₗ[R] R) (a : A) :
    (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * separabilityElem φ =
      ((1 : A) ⊗ₜ[R] op a) * separabilityElem φ := by
  apply (_root_.IsAzumaya.bij (R := R) (A := A)).injective
  ext x
  simp only [map_mul, mul_apply_eq_comp, mulLeftRight_separabilityElem_apply,
    AlgHom.mulLeftRight_apply, unop_one, mul_one, unop_op, one_mul]
  exact (_root_.Algebra.commutes (φ x) a).symm

variable (R A) in
/-- Every Azumaya `R`-algebra `A` admits a separability element `e ∈ A ⊗[R] Aᵐᵒᵖ` satisfying
`AlgHom.mulLeftRight R A e 1 = 1` and `(a ⊗ₜ 1) * e = (1 ⊗ₜ op a) * e` for all `a : A`. -/
theorem exists_separabilityElem :
    ∃ e : A ⊗[R] Aᵐᵒᵖ,
      AlgHom.mulLeftRight R A e 1 = 1 ∧
        ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e = ((1 : A) ⊗ₜ[R] op a) * e := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_linearMap_one_eq_one R A
  exact ⟨separabilityElem φ, mulLeftRight_separabilityElem_one hφ,
    tmul_one_mul_separabilityElem φ⟩

/-- Explicit Noether--Hochschild--Jacobson generator formula: for any Azumaya `R`-algebra `A`, any
unit retraction `φ : A →ₗ[R] R` with `φ 1 = 1`, and any `D : TauCeti.derivationLieAlgebra R A`,
`-mulDerContraction D (separabilityElem φ)` generates `D` as an inner derivation. -/
theorem innerDerivation_neg_mulDerContraction_separabilityElem
    (D : TauCeti.derivationLieAlgebra R A) {φ : A →ₗ[R] R} (hφ : φ 1 = 1) :
    TauCeti.innerDerivation R
        (-DerivationLieAlgebra.mulDerContraction D (separabilityElem φ)) = D := by
  set m : A := DerivationLieAlgebra.mulDerContraction D (separabilityElem φ)
  ext a
  have hkey := congrArg (DerivationLieAlgebra.mulDerContraction D)
    (tmul_one_mul_separabilityElem φ a)
  rw [DerivationLieAlgebra.mulDerContraction_tmul_one_mul,
    DerivationLieAlgebra.mulDerContraction_one_tmul_op_mul,
    mulLeftRight_separabilityElem_one hφ, one_mul] at hkey
  simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, neg_mul, mul_neg,
    sub_neg_eq_add]
  calc
    -(m * a) + a * m = -(m * a) + (m * a + (D : Module.End R A) a) := by rw [hkey]
    _ = (D : Module.End R A) a := neg_add_cancel_left (m * a) _

variable (R A) in
/-- **Noether--Hochschild--Jacobson theorem**: every `R`-derivation of an Azumaya `R`-algebra `A`
is inner (`TauCeti.innerDerivation R : A →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A` is surjective). -/
theorem innerDerivation_surjective :
    Function.Surjective (TauCeti.innerDerivation R : A →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_linearMap_one_eq_one R A
  exact fun D ↦ ⟨-DerivationLieAlgebra.mulDerContraction D (separabilityElem φ),
    innerDerivation_neg_mulDerContraction_separabilityElem D hφ⟩

variable (R A) in
/-- Canonical `R`-linear isomorphism `(A ⧸ Z_R(A)) ≃ₗ[R] Der_R(A)` induced by
`TauCeti.innerDerivation R` for an Azumaya `R`-algebra `A`. -/
noncomputable def quotientCenterLinearEquivDerivation :
    (A ⧸ (Subalgebra.center R A).toSubmodule) ≃ₗ[R] TauCeti.derivationLieAlgebra R A :=
  let φ₀ : A →ₗ[R] R := (Module.Projective.exists_linearMap_one_eq_one R A).choose
  have hφ₀ : φ₀ 1 = 1 := (Module.Projective.exists_linearMap_one_eq_one R A).choose_spec
  { toLinearMap := (Subalgebra.center R A).toSubmodule.liftQ
      (TauCeti.innerDerivation R : A →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A).toLinearMap
      (by rw [Algebra.ker_toLinearMap_innerDerivation])
    invFun := fun D ↦ Submodule.Quotient.mk
      (-DerivationLieAlgebra.mulDerContraction D (separabilityElem φ₀))
    left_inv := fun q ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.Quotient.eq]
      change -DerivationLieAlgebra.mulDerContraction (TauCeti.innerDerivation R a)
          (separabilityElem φ₀) - a ∈ Subalgebra.center R A
      rw [← Algebra.innerDerivation_eq_zero_iff (R := R), map_sub,
        innerDerivation_neg_mulDerContraction_separabilityElem _ hφ₀, sub_self]
    right_inv := fun D ↦ innerDerivation_neg_mulDerContraction_separabilityElem D hφ₀ }

/-- Forward `R`-linear map of `quotientCenterLinearEquivDerivation R A`. -/
theorem quotientCenterLinearEquivDerivation_def :
    (quotientCenterLinearEquivDerivation R A).toLinearMap =
      (Subalgebra.center R A).toSubmodule.liftQ
        (TauCeti.innerDerivation R : A →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A).toLinearMap
        (by rw [Algebra.ker_toLinearMap_innerDerivation]) := by rfl

/-- Evaluating `quotientCenterLinearEquivDerivation R A` on `Submodule.Quotient.mk a` yields
`TauCeti.innerDerivation R a`. -/
@[simp, grind =] theorem quotientCenterLinearEquivDerivation_apply_mk (a : A) :
    quotientCenterLinearEquivDerivation R A (Submodule.Quotient.mk a) =
      TauCeti.innerDerivation R a := by rfl

/-- Explicit retraction-independent formula for `(quotientCenterLinearEquivDerivation R A).symm`:
for any `R`-linear retraction `φ : A →ₗ[R] R` with `φ 1 = 1`, the inverse class of `D` is
`Submodule.Quotient.mk (-mulDerContraction D (separabilityElem φ))`. -/
theorem quotientCenterLinearEquivDerivation_symm_apply_eq
    (D : TauCeti.derivationLieAlgebra R A) {φ : A →ₗ[R] R} (hφ : φ 1 = 1) :
    (quotientCenterLinearEquivDerivation R A).symm D =
      Submodule.Quotient.mk
        (-DerivationLieAlgebra.mulDerContraction D (separabilityElem φ)) := by
  apply (quotientCenterLinearEquivDerivation R A).injective
  rw [LinearEquiv.apply_symm_apply, quotientCenterLinearEquivDerivation_apply_mk,
    innerDerivation_neg_mulDerContraction_separabilityElem D hφ]

end SeparabilityAndInner

end IsAzumaya

namespace Algebra

/-- Over any field `K` of arbitrary characteristic, every `K`-linear derivation of a
finite-dimensional central simple `K`-algebra `B` is inner. -/
theorem innerDerivation_surjective_of_isSimpleRing (K B : Type*) [Field K] [Ring B]
    [_root_.Algebra K B] [_root_.Algebra.IsCentral K B] [IsSimpleRing B] [FiniteDimensional K B] :
    Function.Surjective (TauCeti.innerDerivation K : B →ₗ⁅K⁆ TauCeti.derivationLieAlgebra K B) := by
  have : _root_.IsAzumaya K B :=
    isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional.mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact IsAzumaya.innerDerivation_surjective K B

end Algebra

/-! ### Non-inner `ℤ`-derivation on `ℍ[ℤ]` and active matrix witnesses over `ℤ` -/

namespace Quaternion

/-- The Lipschitz integral Hamilton quaternion ring `ℍ[ℤ]` is central over `ℤ`, free of rank `4`
over `ℤ`, and has no zero divisors. -/
theorem isCentral_and_finrank_and_noZeroDivisors_int :
    _root_.Algebra.IsCentral ℤ ℍ[ℤ] ∧ Module.Free ℤ ℍ[ℤ] ∧
      Module.finrank ℤ ℍ[ℤ] = 4 ∧ NoZeroDivisors ℍ[ℤ] :=
  ⟨inferInstance, inferInstance, _root_.Quaternion.finrank_eq_four, inferInstance⟩

/-- Explicit outer `ℤ`-derivation `δ` on the integral Hamilton quaternions `ℍ[ℤ]`, given in
coordinates by `x ↦ ⟨0, 0, -x.imK, x.imJ⟩` (the restriction to `ℍ[ℤ]` of conjugation by `(1/2) i`
in `ℍ[ℚ]`). -/
def halfConjIDerivation : TauCeti.derivationLieAlgebra ℤ ℍ[ℤ] :=
  ⟨{ toFun := fun x ↦ ⟨0, 0, -x.imK, x.imJ⟩
     map_add' := fun x y ↦ by ext <;> simp [add_comm]
     map_smul' := fun n x ↦ by ext <;> simp },
    TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ by
      ext <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, _root_.Quaternion.re_mul,
        _root_.Quaternion.imI_mul, _root_.Quaternion.imJ_mul, _root_.Quaternion.imK_mul,
        _root_.Quaternion.re_add, _root_.Quaternion.imI_add, _root_.Quaternion.imJ_add,
        _root_.Quaternion.imK_add] <;> ring⟩

/-- Coordinate evaluation formula for `PaperLib.Quaternion.halfConjIDerivation`. -/
theorem halfConjIDerivation_def (x : ℍ[ℤ]) :
    (halfConjIDerivation : Module.End ℤ ℍ[ℤ]) x = ⟨0, 0, -x.imK, x.imJ⟩ := by rfl

/-- Real coordinate of `halfConjIDerivation x` is `0`. -/
@[simp, grind =] theorem re_halfConjIDerivation (x : ℍ[ℤ]) :
    ((halfConjIDerivation : Module.End ℤ ℍ[ℤ]) x).re = 0 := by rfl

/-- The `i`-coordinate of `halfConjIDerivation x` is `0`. -/
@[simp, grind =] theorem imI_halfConjIDerivation (x : ℍ[ℤ]) :
    ((halfConjIDerivation : Module.End ℤ ℍ[ℤ]) x).imI = 0 := by rfl

/-- The `j`-coordinate of `halfConjIDerivation x` is `-x.imK`. -/
@[simp, grind =] theorem imJ_halfConjIDerivation (x : ℍ[ℤ]) :
    ((halfConjIDerivation : Module.End ℤ ℍ[ℤ]) x).imJ = -x.imK := by rfl

/-- The `k`-coordinate of `halfConjIDerivation x` is `x.imJ`. -/
@[simp, grind =] theorem imK_halfConjIDerivation (x : ℍ[ℤ]) :
    ((halfConjIDerivation : Module.End ℤ ℍ[ℤ]) x).imK = x.imJ := by rfl

/-- `halfConjIDerivation` vanishes on `1 : ℍ[ℤ]`. -/
@[grind =] theorem halfConjIDerivation_one : (halfConjIDerivation : Module.End ℤ ℍ[ℤ]) 1 = 0 :=
  TauCeti.derivationLieAlgebra.apply_one_eq_zero halfConjIDerivation

/-- `halfConjIDerivation` vanishes on `i = ⟨0, 1, 0, 0⟩`. -/
@[simp, grind =] theorem halfConjIDerivation_i :
    (halfConjIDerivation : Module.End ℤ ℍ[ℤ]) ⟨0, 1, 0, 0⟩ = 0 := by
  ext <;> simp

/-- `halfConjIDerivation` sends `j = ⟨0, 0, 1, 0⟩` to `k = ⟨0, 0, 0, 1⟩`. -/
@[simp, grind =] theorem halfConjIDerivation_j :
    (halfConjIDerivation : Module.End ℤ ℍ[ℤ]) ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by ext <;> simp

/-- `halfConjIDerivation` sends `k = ⟨0, 0, 0, 1⟩` to `-j = ⟨0, 0, -1, 0⟩`. -/
@[simp, grind =] theorem halfConjIDerivation_k :
    (halfConjIDerivation : Module.End ℤ ℍ[ℤ]) ⟨0, 0, 0, 1⟩ = ⟨0, 0, -1, 0⟩ := by ext <;> simp

/-- The `j`-coordinate of `halfConjIDerivation` at `k = ⟨0, 0, 0, 1⟩` is `-1`. -/
theorem imJ_halfConjIDerivation_k :
    ((halfConjIDerivation : Module.End ℤ ℍ[ℤ]) ⟨0, 0, 0, 1⟩).imJ = -1 := by simp

/-- Over any commutative ring `R`, the `i`-coordinate of an inner derivation on `ℍ[R]` is
`2 * (q.imJ * x.imK - q.imK * x.imJ)`. -/
theorem imI_innerDerivation_apply {R : Type*} [CommRing R] (q x : ℍ[R]) :
    ((TauCeti.innerDerivation R q : Module.End R ℍ[R]) x).imI =
      2 * (q.imJ * x.imK - q.imK * x.imJ) := by
  simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
    _root_.Quaternion.imI_sub, _root_.Quaternion.imI_mul]; ring

/-- Over any commutative ring `R`, the `j`-coordinate of an inner derivation on `ℍ[R]` is
`2 * (q.imK * x.imI - q.imI * x.imK)`. -/
theorem imJ_innerDerivation_apply {R : Type*} [CommRing R] (q x : ℍ[R]) :
    ((TauCeti.innerDerivation R q : Module.End R ℍ[R]) x).imJ =
      2 * (q.imK * x.imI - q.imI * x.imK) := by
  simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
    _root_.Quaternion.imJ_sub, _root_.Quaternion.imJ_mul]; ring

/-- Over any commutative ring `R`, the `k`-coordinate of an inner derivation on `ℍ[R]` is
`2 * (q.imI * x.imJ - q.imJ * x.imI)`. -/
theorem imK_innerDerivation_apply {R : Type*} [CommRing R] (q x : ℍ[R]) :
    ((TauCeti.innerDerivation R q : Module.End R ℍ[R]) x).imK =
      2 * (q.imI * x.imJ - q.imJ * x.imI) := by
  simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
    _root_.Quaternion.imK_sub, _root_.Quaternion.imK_mul]; ring

/-- For all `q, x : ℍ[ℤ]`, the `i`-coordinate of `(innerDerivation ℤ q) x` is even. -/
theorem two_dvd_imI_innerDerivation (q x : ℍ[ℤ]) :
    2 ∣ ((TauCeti.innerDerivation ℤ q : Module.End ℤ ℍ[ℤ]) x).imI :=
  ⟨q.imJ * x.imK - q.imK * x.imJ, imI_innerDerivation_apply q x⟩

/-- For all `q, x : ℍ[ℤ]`, the `j`-coordinate of `(innerDerivation ℤ q) x` is even. -/
theorem two_dvd_imJ_innerDerivation (q x : ℍ[ℤ]) :
    2 ∣ ((TauCeti.innerDerivation ℤ q : Module.End ℤ ℍ[ℤ]) x).imJ :=
  ⟨q.imK * x.imI - q.imI * x.imK, imJ_innerDerivation_apply q x⟩

/-- For all `q, x : ℍ[ℤ]`, the `k`-coordinate of `(innerDerivation ℤ q) x` is even. -/
theorem two_dvd_imK_innerDerivation (q x : ℍ[ℤ]) :
    2 ∣ ((TauCeti.innerDerivation ℤ q : Module.End ℤ ℍ[ℤ]) x).imK :=
  ⟨q.imI * x.imJ - q.imJ * x.imI, imK_innerDerivation_apply q x⟩

/-- The `ℤ`-derivation `halfConjIDerivation` on `ℍ[ℤ]` is not an inner derivation. -/
theorem halfConjIDerivation_notMem_range_innerDerivation :
    halfConjIDerivation ∉
      (TauCeti.innerDerivation ℤ : ℍ[ℤ] →ₗ⁅ℤ⁆ TauCeti.derivationLieAlgebra ℤ ℍ[ℤ]).range := by
  rintro ⟨q, hq⟩
  have hdvd : (2 : ℤ) ∣ ((halfConjIDerivation : Module.End ℤ ℍ[ℤ]) ⟨0, 0, 0, 1⟩).imJ := by
    rw [← hq]; exact two_dvd_imJ_innerDerivation q ⟨0, 0, 0, 1⟩
  rw [imJ_halfConjIDerivation_k] at hdvd; omega

/-- On the Lipschitz integral Hamilton quaternions `ℍ[ℤ]`, the inner derivation homomorphism
`TauCeti.innerDerivation ℤ : ℍ[ℤ] →ₗ⁅ℤ⁆ TauCeti.derivationLieAlgebra ℤ ℍ[ℤ]` is not surjective. -/
theorem not_surjective_innerDerivation_int :
    ¬ Function.Surjective
      (TauCeti.innerDerivation ℤ : ℍ[ℤ] →ₗ⁅ℤ⁆ TauCeti.derivationLieAlgebra ℤ ℍ[ℤ]) := fun hsurj ↦
  halfConjIDerivation_notMem_range_innerDerivation (hsurj halfConjIDerivation)

/-- Although `ℍ[ℤ]` is central over `ℤ`, free of rank `4`, and a domain, `ℍ[ℤ]` is not an Azumaya
`ℤ`-algebra, witnessed by the existence of the non-inner `ℤ`-derivation `halfConjIDerivation`. -/
theorem not_isAzumaya_int : ¬ _root_.IsAzumaya ℤ ℍ[ℤ] := fun _ ↦
  not_surjective_innerDerivation_int (IsAzumaya.innerDerivation_surjective ℤ ℍ[ℤ])

end Quaternion

namespace Algebra

/-- Active positive witness over the non-field base ring `ℤ`: every `ℤ`-derivation of the Azumaya
algebra `Matrix (Fin 2) (Fin 2) ℤ` is inner. -/
theorem innerDerivation_matrix_two_int_surjective :
    Function.Surjective
      (TauCeti.innerDerivation ℤ :
        Matrix (Fin 2) (Fin 2) ℤ →ₗ⁅ℤ⁆
          TauCeti.derivationLieAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ)) :=
  have : _root_.IsAzumaya ℤ (Matrix (Fin 2) (Fin 2) ℤ) := isAzumaya_matrix_two_int
  IsAzumaya.innerDerivation_surjective ℤ (Matrix (Fin 2) (Fin 2) ℤ)

/-- The `ℤ`-derivation Lie algebra of `Matrix (Fin 2) (Fin 2) ℤ` is nontrivial, ensuring
non-vacuity of `innerDerivation_matrix_two_int_surjective`. -/
theorem nontrivial_derivationLieAlgebra_matrix_two_int :
    Nontrivial (TauCeti.derivationLieAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ)) := by
  refine ⟨⟨TauCeti.innerDerivation ℤ (Matrix.single (0 : Fin 2) (1 : Fin 2) 1), 0, fun h ↦ ?_⟩⟩
  have heval := congr_fun₂
    (LinearMap.congr_fun (congrArg Subtype.val h) (Matrix.single (1 : Fin 2) (0 : Fin 2) 1)) 0 0
  simp [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def] at heval

end Algebra

end PaperLib
