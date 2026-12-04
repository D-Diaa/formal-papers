module

public import PaperLib.Algebra.MvPolynomial.ClosedTwoForm
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Jacobian

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Derivation.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Symmetric Algebra Jacobian, Chain Rule, and Positive-Characteristic Frobenius Kernel Bridge

This module bridges the universal derivations and basis-relative Jacobians of
`TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.{Basic,PDeriv,Jacobian}` with the positive-
characteristic multivariate polynomial calculus and `AlgHom.jacobian` theory of
`PaperLib.Algebra.MvPolynomial.ClosedTwoForm`, working solely under standard Lean axioms.

## Main declarations

* Universal derivations and `pderiv` bridge: `pderiv_eq_mkDerivation`,
  `mkDerivationEquiv_symm_pderiv`, `derivation_eq_sum_smul_pderiv`,
  `mkDerivation_eq_sum_smul_pderiv`, `pderiv_algHom_comp_apply`.
* Coordinate transport and Jacobian chain rule: `conjMvPolyAlgHom`, `jacobianMatrix_ι_basis`,
  `jacobian_ι_basis`, `equivMvPolynomial_mapMatrix_jacobianMatrix`,
  `equivMvPolynomial_jacobian_eq_det_algHomJacobian`, `jacobianMatrix_algHom_comp_apply`,
  `jacobian_algHom_comp_apply`, `jacobian_chainRule_algEndo_comp`,
  `jacobian_linearMap_specialization`, `jacobian_changeOfBasis_isUnit_iff`,
  `jacobian_eq_one_of_isUpperUnitriangular`.
* Automorphism invertibility: `jacobian_automorphism_symm_mul`, `jacobian_automorphism_isUnit`,
  `jacobianMatrix_automorphism_isUnit`, `mvPolynomial_jacobian_automorphism_isUnit`,
  `mvPolynomial_jacobian_automorphism_det_isUnit`, `jacobian_linearEquiv_isUnit`.
* Characteristic-`p` Frobenius subalgebra and Cartier joint kernel: `commonPderivKernel`,
  `pderiv_vanishesOn_frobeniusSubalgebra_simp`, `frobeniusSubalgebra_eq_commonPderivKernel`,
  `frobeniusSubalgebra_toSubmodule_eq_iInf_ker`, `jacobian_comp_expand_eq_zero`,
  `not_isUnit_jacobian_comp_expand`, `symFrobeniusSubalgebra`, `symCommonPderivKernel`,
  `symFrobeniusSubalgebraAlgEquiv`, `symFrobeniusSubalgebra_eq_symCommonPderivKernel`,
  `mem_symFrobeniusSubalgebra_iff_forall_pderiv_dual`,
  `jacobian_eq_zero_of_mem_symFrobeniusSubalgebra`.
* Triangular shear automorphism: `triangularShearAut`.
-/

public section

noncomputable section

namespace PaperLib.LinearAlgebra.SymJacobianFrobInterop

open TauCeti.SymmetricAlgebra

/-! ### 1. Universal derivations and `mkDerivation` / `pderiv` bridge -/

section UniversalDerivations

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]

/-- Every directional derivative `SymmetricAlgebra.pderiv φ` coincides with the universal
derivation `SymmetricAlgebra.mkDerivation` induced by `m ↦ algebraMap R _ (φ m)`. -/
theorem pderiv_eq_mkDerivation (φ : Module.Dual R M) :
    SymmetricAlgebra.pderiv φ =
      SymmetricAlgebra.mkDerivation
        ((Algebra.linearMap R (SymmetricAlgebra R M)).comp φ) := by
  refine SymmetricAlgebra.derivation_ext fun x ↦ ?_
  simp

/-- Restricting `SymmetricAlgebra.pderiv φ` to the generating module via
`SymmetricAlgebra.mkDerivationEquiv.symm` recovers the scalar-valued linear form
`(Algebra.linearMap R (SymmetricAlgebra R M)).comp φ`. -/
theorem mkDerivationEquiv_symm_pderiv (φ : Module.Dual R M) :
    SymmetricAlgebra.mkDerivationEquiv.symm (SymmetricAlgebra.pderiv φ) =
      (Algebra.linearMap R (SymmetricAlgebra R M)).comp φ := by
  ext m
  simp

/-- Pointwise evaluation of `mkDerivationEquiv.symm (SymmetricAlgebra.pderiv φ)`. -/
theorem mkDerivationEquiv_symm_pderiv_apply (φ : Module.Dual R M) (m : M) :
    SymmetricAlgebra.mkDerivationEquiv.symm (SymmetricAlgebra.pderiv φ) m =
      algebraMap R (SymmetricAlgebra R M) (φ m) := by
  simp

/-- Over a finite basis `b`, every `R`-derivation `D` of `SymmetricAlgebra R M` into itself
expands in the coordinate derivations `SymmetricAlgebra.pderiv (b.coord i)`. -/
theorem derivation_eq_sum_smul_pderiv {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (D : Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M)) :
    D = ∑ i : ι, D (SymmetricAlgebra.ι R M (b i)) • SymmetricAlgebra.pderiv (b.coord i) := by
  classical
  refine SymmetricAlgebra.derivation_ext fun x ↦ ?_
  have hlin : (D.toLinearMap ∘ₗ SymmetricAlgebra.ι R M) =
      ((∑ i : ι, D (SymmetricAlgebra.ι R M (b i)) •
        SymmetricAlgebra.pderiv (b.coord i)).toLinearMap ∘ₗ SymmetricAlgebra.ι R M) := by
    refine b.ext fun j ↦ ?_
    simp [Derivation.coe_sum_linearMap, Derivation.coe_smul_linearMap,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  exact LinearMap.congr_fun hlin x

/-- Pointwise coordinate expansion of an `R`-derivation of `SymmetricAlgebra R M` into itself. -/
theorem derivation_apply_eq_sum_mul_pderiv {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (D : Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M))
    (p : SymmetricAlgebra R M) :
    D p = ∑ i : ι, D (SymmetricAlgebra.ι R M (b i)) * SymmetricAlgebra.pderiv (b.coord i) p := by
  conv_lhs => rw [derivation_eq_sum_smul_pderiv b D]
  simp [smul_eq_mul]

/-- Over a finite basis `b`, the universal derivation `SymmetricAlgebra.mkDerivation f` into
`SymmetricAlgebra R M` expands along `SymmetricAlgebra.pderiv (b.coord i)` with coefficients
`f (b i)`. -/
theorem mkDerivation_eq_sum_smul_pderiv {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (f : M →ₗ[R] SymmetricAlgebra R M) :
    SymmetricAlgebra.mkDerivation f =
      ∑ i : ι, f (b i) • SymmetricAlgebra.pderiv (b.coord i) := by
  rw [derivation_eq_sum_smul_pderiv b (SymmetricAlgebra.mkDerivation f)]
  simp only [SymmetricAlgebra.mkDerivation_ι]

/-- Over a finite basis `b`, `SymmetricAlgebra.mkDerivation f p` expands in any
`SymmetricAlgebra R M`-module `A` along `SymmetricAlgebra.pderiv (b.coord i) p`. -/
theorem mkDerivation_apply_eq_sum_smul_pderiv {ι A : Type*} [Fintype ι]
    (b : Module.Basis ι R M) [AddCommMonoid A] [Module R A] [Module (SymmetricAlgebra R M) A]
    [IsScalarTower R (SymmetricAlgebra R M) A] (f : M →ₗ[R] A)
    (p : SymmetricAlgebra R M) :
    SymmetricAlgebra.mkDerivation f p =
      ∑ i : ι, SymmetricAlgebra.pderiv (b.coord i) p • f (b i) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι x =>
    have hx := (b.sum_equivFun x).symm
    have hlhs : SymmetricAlgebra.mkDerivation f (SymmetricAlgebra.ι R M x) =
        ∑ i : ι, b.equivFun x i • f (b i) := by
      rw [SymmetricAlgebra.mkDerivation_ι]
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul]
    have hrhs : (∑ i : ι, SymmetricAlgebra.pderiv (b.coord i) (SymmetricAlgebra.ι R M x) •
        f (b i)) = ∑ i : ι, b.equivFun x i • f (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [SymmetricAlgebra.pderiv_ι, Module.Basis.coord_apply, Module.Basis.equivFun_apply,
        algebraMap_smul]
    exact hlhs.trans hrhs.symm
  | mul a c ha hc =>
    simp only [Derivation.leibniz, ha, hc, Finset.smul_sum, add_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_smul, smul_eq_mul]
  | add a c ha hc => simp only [map_add, ha, hc, add_smul, Finset.sum_add_distrib]

/-- General chain rule for `SymmetricAlgebra.pderiv` composed with an `R`-algebra homomorphism
`Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N` over a finite basis `b` of `M`. -/
theorem pderiv_algHom_comp_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N)
    (ψ : Module.Dual R N) (p : SymmetricAlgebra R M) :
    SymmetricAlgebra.pderiv ψ (Φ p) =
      ∑ i : ι, Φ (SymmetricAlgebra.pderiv (b.coord i) p) *
        SymmetricAlgebra.pderiv ψ (Φ (SymmetricAlgebra.ι R M (b i))) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι x =>
    have hx := (b.sum_equivFun x).symm
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, SymmetricAlgebra.pderiv_ι, AlgHom.commutes,
      Module.Basis.coord_apply, Algebra.smul_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Module.Basis.equivFun_apply]
  | mul a c ha hc =>
    simp only [map_mul, Derivation.leibniz, ha, hc, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc Φ a * (Φ (SymmetricAlgebra.pderiv (b.coord i) c) *
            SymmetricAlgebra.pderiv ψ (Φ (SymmetricAlgebra.ι R M (b i)))) +
          Φ c * (Φ (SymmetricAlgebra.pderiv (b.coord i) a) *
            SymmetricAlgebra.pderiv ψ (Φ (SymmetricAlgebra.ι R M (b i))))
        = (Φ a * Φ (SymmetricAlgebra.pderiv (b.coord i) c) +
            Φ c * Φ (SymmetricAlgebra.pderiv (b.coord i) a)) *
            SymmetricAlgebra.pderiv ψ (Φ (SymmetricAlgebra.ι R M (b i))) := by
          simp only [mul_assoc, add_mul]
      _ = Φ (a * SymmetricAlgebra.pderiv (b.coord i) c +
            c * SymmetricAlgebra.pderiv (b.coord i) a) *
            SymmetricAlgebra.pderiv ψ (Φ (SymmetricAlgebra.ι R M (b i))) := by
          rw [← map_mul, ← map_mul, ← map_add]
  | add a c ha hc => simp only [map_add, ha, hc, add_mul, Finset.sum_add_distrib]

/-- Compatibility of `pderiv_algHom_comp_apply` with `MvPolynomial.pderiv_aeval` under basis
coordinate transport. -/
theorem equivMvPolynomial_pderiv_algHom_comp {ι κ : Type*} [Fintype ι]
    (b : Module.Basis ι R M) (c : Module.Basis κ R N)
    (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N)
    (j : κ) (p : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial c (SymmetricAlgebra.pderiv (c.coord j) (Φ p)) =
      ∑ i : ι,
        SymmetricAlgebra.equivMvPolynomial c (Φ (SymmetricAlgebra.pderiv (b.coord i) p)) *
          MvPolynomial.pderiv j
            (SymmetricAlgebra.equivMvPolynomial c (Φ (SymmetricAlgebra.ι R M (b i)))) := by
  let ψ : MvPolynomial ι R →ₐ[R] MvPolynomial κ R :=
    ((SymmetricAlgebra.equivMvPolynomial c).toAlgHom.comp Φ).comp
      (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom
  have hψ : ψ = MvPolynomial.aeval fun i ↦
      SymmetricAlgebra.equivMvPolynomial c (Φ (SymmetricAlgebra.ι R M (b i))) := by
    ext1 i
    simp [ψ]
  rw [SymmetricAlgebra.equivMvPolynomial_pderiv_coord]
  have hp : SymmetricAlgebra.equivMvPolynomial c (Φ p) =
      ψ (SymmetricAlgebra.equivMvPolynomial b p) := by
    simp [ψ]
  rw [hp, hψ, MvPolynomial.pderiv_aeval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hψ, ← SymmetricAlgebra.equivMvPolynomial_pderiv_coord]
  simp [ψ]

end UniversalDerivations

/-! ### 2. Coordinate transport to `AlgHom.jacobian` and Jacobian chain rules -/

section JacobianTransportAndChainRule

section ConjAlgHom

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (b : Module.Basis ι R M)

/-- Conjugating an `R`-algebra endomorphism `Φ` of `SymmetricAlgebra R M` by the coordinate
equivalence `SymmetricAlgebra.equivMvPolynomial b` yields an `R`-algebra endomorphism of
`MvPolynomial ι R`. -/
def conjMvPolyAlgHom (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) :
    MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  ((SymmetricAlgebra.equivMvPolynomial b).toAlgHom.comp Φ).comp
    (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom

/-- Unfolding formula for `conjMvPolyAlgHom`. -/
theorem conjMvPolyAlgHom_def (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) :
    conjMvPolyAlgHom b Φ =
      ((SymmetricAlgebra.equivMvPolynomial b).toAlgHom.comp Φ).comp
        (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom := by rfl

/-- Pointwise evaluation of `conjMvPolyAlgHom`. -/
@[simp, grind =]
theorem conjMvPolyAlgHom_apply (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M)
    (p : MvPolynomial ι R) :
    conjMvPolyAlgHom b Φ p =
      SymmetricAlgebra.equivMvPolynomial b
        (Φ ((SymmetricAlgebra.equivMvPolynomial b).symm p)) := by rfl

/-- Conjugating the identity endomorphism yields the identity endomorphism of `MvPolynomial ι R`. -/
@[simp]
theorem conjMvPolyAlgHom_id :
    conjMvPolyAlgHom b (AlgHom.id R (SymmetricAlgebra R M)) =
      AlgHom.id R (MvPolynomial ι R) := by ext p; simp

/-- Conjugation by `SymmetricAlgebra.equivMvPolynomial b` respects composition of endomorphisms. -/
theorem conjMvPolyAlgHom_comp (Ψ Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) :
    conjMvPolyAlgHom b (Ψ.comp Φ) =
      (conjMvPolyAlgHom b Ψ).comp (conjMvPolyAlgHom b Φ) := by ext p; simp

/-- Action of `conjMvPolyAlgHom b Φ` on the coordinate variable `MvPolynomial.X i`. -/
@[grind =]
theorem conjMvPolyAlgHom_X (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) (i : ι) :
    conjMvPolyAlgHom b Φ (MvPolynomial.X i) =
      SymmetricAlgebra.equivMvPolynomial b (Φ (SymmetricAlgebra.ι R M (b i))) := by simp

end ConjAlgHom

section JacobianChainRule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- The Jacobian matrix of the basis generators `fun i ↦ SymmetricAlgebra.ι R M (b i)` is the
identity matrix. -/
@[simp]
theorem jacobianMatrix_ι_basis (b : Module.Basis n R M) :
    SymmetricAlgebra.jacobianMatrix b (fun i ↦ SymmetricAlgebra.ι R M (b i)) = 1 := by
  ext i j
  rw [SymmetricAlgebra.jacobianMatrix_apply, SymmetricAlgebra.pderiv_ι,
    Module.Basis.coord_apply, Module.Basis.repr_self]
  obtain rfl | hij := eq_or_ne i j
  · simp
  · simp [Finsupp.single_eq_of_ne hij.symm, Matrix.one_apply_ne hij]

/-- The Jacobian determinant of the basis generators `fun i ↦ SymmetricAlgebra.ι R M (b i)` is
`1`. -/
@[simp]
theorem jacobian_ι_basis (b : Module.Basis n R M) :
    SymmetricAlgebra.jacobian b (fun i ↦ SymmetricAlgebra.ι R M (b i)) = 1 := by
  rw [SymmetricAlgebra.jacobian_def, jacobianMatrix_ι_basis, Matrix.det_one]

/-- Transporting the symmetric-algebra Jacobian matrix of `fun i ↦ Φ (ι R M (b i))` along
`SymmetricAlgebra.equivMvPolynomial b` produces `AlgHom.jacobian (conjMvPolyAlgHom b Φ)`. -/
theorem equivMvPolynomial_mapMatrix_jacobianMatrix (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) :
    (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.mapMatrix
        (SymmetricAlgebra.jacobianMatrix b
          (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i)))) =
      AlgHom.jacobian (conjMvPolyAlgHom b Φ) := by
  ext i j
  simp [SymmetricAlgebra.equivMvPolynomial_pderiv_coord]

/-- Transporting the symmetric-algebra Jacobian determinant of `fun i ↦ Φ (ι R M (b i))` along
`SymmetricAlgebra.equivMvPolynomial b` yields `(AlgHom.jacobian (conjMvPolyAlgHom b Φ)).det`. -/
theorem equivMvPolynomial_jacobian_eq_det_algHomJacobian (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial b
        (SymmetricAlgebra.jacobian b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i)))) =
      (AlgHom.jacobian (conjMvPolyAlgHom b Φ)).det := by
  rw [SymmetricAlgebra.jacobian_def, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det,
    equivMvPolynomial_mapMatrix_jacobianMatrix]

/-- Matrix chain rule for a homomorphism `Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N`
evaluated on a family `f : n → SymmetricAlgebra R M` with bases `b` and `c`. -/
theorem jacobianMatrix_algHom_comp_of_bases (b : Module.Basis n R M) (c : Module.Basis n R N)
    (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N) (f : n → SymmetricAlgebra R M) :
    SymmetricAlgebra.jacobianMatrix c (fun i ↦ Φ (f i)) =
      Φ.mapMatrix (SymmetricAlgebra.jacobianMatrix b f) *
        SymmetricAlgebra.jacobianMatrix c (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))) := by
  ext i j
  simp only [SymmetricAlgebra.jacobianMatrix_apply, Matrix.mul_apply, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  exact pderiv_algHom_comp_apply b Φ (c.coord j) (f i)

/-- Determinant chain rule for a homomorphism `Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N`
evaluated on a family `f : n → SymmetricAlgebra R M` with bases `b` and `c`. -/
theorem jacobian_algHom_comp_of_bases (b : Module.Basis n R M) (c : Module.Basis n R N)
    (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N) (f : n → SymmetricAlgebra R M) :
    SymmetricAlgebra.jacobian c (fun i ↦ Φ (f i)) =
      Φ (SymmetricAlgebra.jacobian b f) *
        SymmetricAlgebra.jacobian c (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))) := by
  rw [SymmetricAlgebra.jacobian_def, jacobianMatrix_algHom_comp_of_bases b c Φ f,
    Matrix.det_mul, ← AlgHom.map_det, SymmetricAlgebra.jacobian_def,
    SymmetricAlgebra.jacobian_def]

/-- Matrix chain rule for an endomorphism `Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M`
applied to a family `f : n → SymmetricAlgebra R M`. -/
theorem jacobianMatrix_algHom_comp_apply (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) (f : n → SymmetricAlgebra R M) :
    SymmetricAlgebra.jacobianMatrix b (fun i ↦ Φ (f i)) =
      Φ.mapMatrix (SymmetricAlgebra.jacobianMatrix b f) *
        SymmetricAlgebra.jacobianMatrix b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))) :=
  jacobianMatrix_algHom_comp_of_bases b b Φ f

/-- Determinant chain rule for an endomorphism `Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M`
applied to a family `f : n → SymmetricAlgebra R M`. -/
theorem jacobian_algHom_comp_apply (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) (f : n → SymmetricAlgebra R M) :
    SymmetricAlgebra.jacobian b (fun i ↦ Φ (f i)) =
      Φ (SymmetricAlgebra.jacobian b f) *
        SymmetricAlgebra.jacobian b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))) :=
  jacobian_algHom_comp_of_bases b b Φ f

/-- **Chain rule for Jacobians of algebra endomorphisms**: for any `R`-algebra endomorphisms
`Ψ, Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M` and finite basis `b`, the Jacobian of
`Ψ ∘ Φ` equals `Ψ(Jac(Φ)) * Jac(Ψ)`. -/
theorem jacobian_chainRule_algEndo_comp (b : Module.Basis n R M)
    (Ψ Φ : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M) :
    SymmetricAlgebra.jacobian b (fun i ↦ (Ψ.comp Φ) (SymmetricAlgebra.ι R M (b i))) =
      Ψ (SymmetricAlgebra.jacobian b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i)))) *
        SymmetricAlgebra.jacobian b (fun i ↦ Ψ (SymmetricAlgebra.ι R M (b i))) := by
  simpa only [AlgHom.comp_apply] using
    jacobian_algHom_comp_apply b Ψ (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i)))

/-- Specialization of the Jacobian to linear endomorphisms: the Jacobian of
`SymmetricAlgebra.map R g` in any finite basis `b` is `algebraMap R _ (LinearMap.det g)`. -/
theorem jacobian_linearMap_specialization (b : Module.Basis n R M) (g : M →ₗ[R] M) :
    SymmetricAlgebra.jacobian b
        (fun i ↦ SymmetricAlgebra.map R g (SymmetricAlgebra.ι R M (b i))) =
      algebraMap R (SymmetricAlgebra R M) (LinearMap.det g) := by
  rw [SymmetricAlgebra.jacobian_map b g (fun i ↦ SymmetricAlgebra.ι R M (b i)),
    jacobian_ι_basis, map_one, mul_one]

/-- Invertibility of a Jacobian in `SymmetricAlgebra R M` is invariant under change of finite
basis. -/
theorem jacobian_changeOfBasis_isUnit_iff (b b' : Module.Basis n R M)
    (f : n → SymmetricAlgebra R M) :
    IsUnit (SymmetricAlgebra.jacobian b' f) ↔ IsUnit (SymmetricAlgebra.jacobian b f) := by
  rw [SymmetricAlgebra.jacobian_eq_algebraMap_det_mul b b' f]
  have hunit : IsUnit (algebraMap R (SymmetricAlgebra R M) (b'.det b)) :=
    (b'.isUnit_det b).map (algebraMap R (SymmetricAlgebra R M))
  refine ⟨fun h ↦ ?_, fun h ↦ hunit.mul h⟩
  obtain ⟨u, hu⟩ := hunit
  simpa [← hu, mul_assoc] using (u⁻¹.isUnit).mul h

/-- A Jacobian matrix that is upper triangular with `1`s on the diagonal has Jacobian determinant
`1`. -/
theorem jacobian_eq_one_of_isUpperUnitriangular [LinearOrder n] (b : Module.Basis n R M)
    {f : n → SymmetricAlgebra R M}
    (htri : (SymmetricAlgebra.jacobianMatrix b f).IsUpperTriangular)
    (hdiag : ∀ i, SymmetricAlgebra.jacobianMatrix b f i i = 1) :
    SymmetricAlgebra.jacobian b f = 1 := by
  have hu : Matrix.IsUpperUnitriangular (SymmetricAlgebra.jacobianMatrix b f) :=
    (Matrix.isUpperUnitriangular_def _).mpr ⟨htri, hdiag⟩
  rw [SymmetricAlgebra.jacobian_def, hu.det_eq_one]

/-- A Jacobian matrix that is upper triangular with `1`s on the diagonal has unit Jacobian
determinant. -/
theorem isUnit_jacobian_of_isUpperUnitriangular [LinearOrder n] (b : Module.Basis n R M)
    {f : n → SymmetricAlgebra R M}
    (htri : (SymmetricAlgebra.jacobianMatrix b f).IsUpperTriangular)
    (hdiag : ∀ i, SymmetricAlgebra.jacobianMatrix b f i i = 1) :
    IsUnit (SymmetricAlgebra.jacobian b f) := by
  rw [jacobian_eq_one_of_isUpperUnitriangular b htri hdiag]
  exact isUnit_one

end JacobianChainRule

end JacobianTransportAndChainRule

/-! ### 3. Invertibility of Jacobians for automorphisms -/

section AutomorphismJacobians

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {n σ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [DecidableEq σ]

/-- Chain-rule inverse identity for an `R`-algebra automorphism `Φ` of `SymmetricAlgebra R M`:
`Φ(Jac(Φ⁻¹)) * Jac(Φ) = 1`. -/
theorem jacobian_automorphism_symm_mul (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M) :
    Φ (SymmetricAlgebra.jacobian b (fun i ↦ Φ.symm (SymmetricAlgebra.ι R M (b i)))) *
      SymmetricAlgebra.jacobian b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))) = 1 := by
  have hcomp : Φ.toAlgHom.comp Φ.symm.toAlgHom = AlgHom.id R (SymmetricAlgebra R M) := by
    ext x
    simp
  have hcr := jacobian_chainRule_algEndo_comp b Φ.toAlgHom Φ.symm.toAlgHom
  rw [hcomp] at hcr
  simpa [jacobian_ι_basis] using hcr.symm

/-- Companion chain-rule inverse identity `Jac(Φ) * Φ(Jac(Φ⁻¹)) = 1`. -/
theorem jacobian_automorphism_mul_symm (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M) :
    SymmetricAlgebra.jacobian b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))) *
      Φ (SymmetricAlgebra.jacobian b (fun i ↦ Φ.symm (SymmetricAlgebra.ι R M (b i)))) = 1 := by
  rw [mul_comm, jacobian_automorphism_symm_mul]

/-- The Jacobian determinant of any `R`-algebra automorphism of `SymmetricAlgebra R M` is a unit.
-/
theorem jacobian_automorphism_isUnit (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M) :
    IsUnit (SymmetricAlgebra.jacobian b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i)))) :=
  ⟨⟨SymmetricAlgebra.jacobian b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))),
      Φ (SymmetricAlgebra.jacobian b (fun i ↦ Φ.symm (SymmetricAlgebra.ι R M (b i)))),
      jacobian_automorphism_mul_symm b Φ, jacobian_automorphism_symm_mul b Φ⟩, rfl⟩

/-- Matrix chain-rule inverse identity for an `R`-algebra automorphism of `SymmetricAlgebra R M`.
-/
theorem jacobianMatrix_automorphism_symm_mul (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M) :
    Φ.toAlgHom.mapMatrix
        (SymmetricAlgebra.jacobianMatrix b (fun i ↦ Φ.symm (SymmetricAlgebra.ι R M (b i)))) *
      SymmetricAlgebra.jacobianMatrix b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))) = 1 := by
  have hcr := jacobianMatrix_algHom_comp_apply b Φ.toAlgHom
    (fun i ↦ Φ.symm (SymmetricAlgebra.ι R M (b i)))
  have hid : (fun i ↦ Φ.toAlgHom (Φ.symm (SymmetricAlgebra.ι R M (b i)))) =
      fun i ↦ SymmetricAlgebra.ι R M (b i) := funext fun i ↦ by simp
  rw [hid, jacobianMatrix_ι_basis] at hcr
  exact hcr.symm

/-- The Jacobian matrix of any `R`-algebra automorphism of `SymmetricAlgebra R M` is invertible
as a matrix. -/
theorem jacobianMatrix_automorphism_isUnit (b : Module.Basis n R M)
    (Φ : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M) :
    IsUnit (SymmetricAlgebra.jacobianMatrix b
      (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i)))) := by
  have hleft := jacobianMatrix_automorphism_symm_mul b Φ
  have hright_raw := jacobianMatrix_automorphism_symm_mul b Φ.symm
  simp only [AlgEquiv.symm_symm] at hright_raw
  have hright := congrArg Φ.toAlgHom.mapMatrix hright_raw
  have hmap_mul :
      Φ.toAlgHom.mapMatrix
          (Φ.symm.toAlgHom.mapMatrix
            (SymmetricAlgebra.jacobianMatrix b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i)))) *
          SymmetricAlgebra.jacobianMatrix b (fun i ↦ Φ.symm (SymmetricAlgebra.ι R M (b i)))) =
        SymmetricAlgebra.jacobianMatrix b (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i))) *
          Φ.toAlgHom.mapMatrix
            (SymmetricAlgebra.jacobianMatrix b
              (fun i ↦ Φ.symm (SymmetricAlgebra.ι R M (b i)))) := by
    ext i j
    simp [Matrix.mul_apply]
  have hone : Φ.toAlgHom.mapMatrix (1 : Matrix n n (SymmetricAlgebra R M)) = 1 := by
    ext i j
    obtain rfl | hij := eq_or_ne i j <;> simp [Matrix.one_apply_ne, *]
  rw [hmap_mul, hone] at hright
  exact ⟨⟨_, _, hright, hleft⟩, rfl⟩

omit [Fintype n] [DecidableEq n] in
/-- The Jacobian matrix of an `R`-algebra automorphism of `SymmetricAlgebra R M` is
nondegenerate. -/
theorem jacobianMatrix_automorphism_nondegenerate {m : Type*} [Finite m]
    (b : Module.Basis m R M) (Φ : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M) :
    (SymmetricAlgebra.jacobianMatrix b
      (fun i ↦ Φ (SymmetricAlgebra.ι R M (b i)))).Nondegenerate := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  have hunit := jacobian_automorphism_isUnit b Φ
  rw [SymmetricAlgebra.jacobian_def] at hunit
  exact Matrix.Nondegenerate.of_det_mem_nonZeroDivisors hunit.mem_nonZeroDivisors

/-- The Jacobian matrix `AlgHom.jacobian φ.toAlgHom` of any `R`-algebra automorphism
`φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R` is invertible as a matrix. -/
theorem mvPolynomial_jacobian_automorphism_isUnit
    (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    IsUnit (AlgHom.jacobian φ.toAlgHom) := by
  have hmul : ∀ ψ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R,
      (AlgHom.jacobian ψ.symm.toAlgHom).map ψ.toAlgHom *
        AlgHom.jacobian ψ.toAlgHom = 1 := fun ψ ↦ by
    have hcomp : ψ.toAlgHom.comp ψ.symm.toAlgHom = AlgHom.id R (MvPolynomial σ R) := by
      ext1 i
      simp
    rw [← AlgHom.jacobian_comp ψ.toAlgHom ψ.symm.toAlgHom, hcomp, AlgHom.jacobian_id]
  have hleft := hmul φ
  have hright_raw := hmul φ.symm
  simp only [AlgEquiv.symm_symm] at hright_raw
  have hright := congrArg (fun M ↦ M.map φ.toAlgHom) hright_raw
  have hmap :
      ((AlgHom.jacobian φ.toAlgHom).map φ.symm.toAlgHom *
          AlgHom.jacobian φ.symm.toAlgHom).map φ.toAlgHom =
        AlgHom.jacobian φ.toAlgHom *
          (AlgHom.jacobian φ.symm.toAlgHom).map φ.toAlgHom := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmap] at hright
  have hone : (1 : Matrix σ σ (MvPolynomial σ R)).map φ.toAlgHom = 1 := by
    ext i j
    obtain rfl | hij := eq_or_ne i j <;> simp [Matrix.one_apply_ne, *]
  rw [hone] at hright
  exact ⟨⟨_, _, hright, hleft⟩, rfl⟩

/-- The Jacobian determinant `(AlgHom.jacobian φ.toAlgHom).det` of any `R`-algebra automorphism
`φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R` is a unit. -/
theorem mvPolynomial_jacobian_automorphism_det_isUnit
    (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    IsUnit (AlgHom.jacobian φ.toAlgHom).det := by
  obtain ⟨u, hu⟩ := mvPolynomial_jacobian_automorphism_isUnit φ
  have hmul : (u : Matrix σ σ (MvPolynomial σ R)).det *
      (↑u⁻¹ : Matrix σ σ (MvPolynomial σ R)).det = 1 := by
    rw [← Matrix.det_mul, u.mul_inv, Matrix.det_one]
  exact ⟨⟨(AlgHom.jacobian φ.toAlgHom).det,
    (↑u⁻¹ : Matrix σ σ (MvPolynomial σ R)).det,
    by rw [← hu]; exact hmul, by rw [← hu, mul_comm]; exact hmul⟩, rfl⟩

/-- Explicit adjugate identity for the Jacobian matrix of an `R`-algebra automorphism of
`MvPolynomial σ R`. -/
theorem mvPolynomial_jacobian_automorphism_mul_adjugate
    (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :
    AlgHom.jacobian φ.toAlgHom * (AlgHom.jacobian φ.toAlgHom).adjugate =
      (AlgHom.jacobian φ.toAlgHom).det • (1 : Matrix σ σ (MvPolynomial σ R)) :=
  Matrix.mul_adjugate (AlgHom.jacobian φ.toAlgHom)

/-- For any linear automorphism `e : M ≃ₗ[R] M`, the induced symmetric-algebra endomorphism
`SymmetricAlgebra.map R e.toLinearMap` has unit Jacobian determinant. -/
theorem jacobian_linearEquiv_isUnit (b : Module.Basis n R M) (e : M ≃ₗ[R] M) :
    IsUnit (SymmetricAlgebra.jacobian b
      (fun i ↦ SymmetricAlgebra.map R e.toLinearMap (SymmetricAlgebra.ι R M (b i)))) := by
  have heq : (fun i ↦ SymmetricAlgebra.map R e.toLinearMap (SymmetricAlgebra.ι R M (b i))) =
      fun i ↦ (SymmetricAlgebra.mapEquiv R e) (SymmetricAlgebra.ι R M (b i)) := by
    ext i
    simp [SymmetricAlgebra.mapEquiv_apply]
  rw [heq]
  exact jacobian_automorphism_isUnit b (SymmetricAlgebra.mapEquiv R e)

end AutomorphismJacobians

/-! ### 4. Characteristic-`p` Frobenius subalgebra and Cartier joint kernel -/

section FrobeniusKernelBridge

section MvPolynomialKernel

variable (k σ : Type*) [CommSemiring k]

/-- The **joint partial-derivative kernel** in `MvPolynomial σ k`, consisting of all polynomials
annihilated by `MvPolynomial.pderiv i` for every variable `i : σ`. -/
def commonPderivKernel : Subalgebra k (MvPolynomial σ k) where
  carrier := {f : MvPolynomial σ k | ∀ i : σ, MvPolynomial.pderiv i f = 0}
  mul_mem' {a b} ha hb i := by simp [ha i, hb i]
  one_mem' i := by simp
  add_mem' {a b} ha hb i := by simp [ha i, hb i]
  zero_mem' i := by simp
  algebraMap_mem' r i := by simp

/-- Unfolding formula for the underlying set of `commonPderivKernel`. -/
theorem commonPderivKernel_def :
    (commonPderivKernel k σ : Set (MvPolynomial σ k)) =
      {f : MvPolynomial σ k | ∀ i : σ, MvPolynomial.pderiv i f = 0} := by
  rfl

variable {k σ}

/-- Membership in `commonPderivKernel k σ` is vanishing of all partial derivatives. -/
@[simp, grind =]
theorem mem_commonPderivKernel {f : MvPolynomial σ k} :
    f ∈ commonPderivKernel k σ ↔ ∀ i : σ, MvPolynomial.pderiv i f = 0 := Iff.rfl

variable (k σ)

/-- As a `k`-submodule of `MvPolynomial σ k`, `commonPderivKernel k σ` is the infimum of the
kernels of the partial derivations `MvPolynomial.pderiv i`. -/
theorem commonPderivKernel_toSubmodule_eq_iInf_ker :
    (commonPderivKernel k σ).toSubmodule =
      ⨅ i : σ, LinearMap.ker (MvPolynomial.pderiv (R := k) (σ := σ) i).toLinearMap := by
  ext f
  simp

end MvPolynomialKernel

/-- In characteristic `p`, every partial derivative annihilates elements of the Frobenius
subalgebra `MvPolynomial.frobeniusSubalgebra k σ p`. -/
@[simp]
theorem pderiv_vanishesOn_frobeniusSubalgebra_simp {k σ : Type*} [CommSemiring k]
    {p : ℕ} [CharP k p] (i : σ) (g : MvPolynomial.frobeniusSubalgebra k σ p) :
    MvPolynomial.pderiv i (g : MvPolynomial σ k) = 0 :=
  MvPolynomial.pderiv_eq_zero_of_mem_frobeniusSubalgebra g.2 i

/-- Over a commutative ring of prime characteristic `p`, the Frobenius subalgebra equals the
joint kernel of all partial derivations (`commonPderivKernel`). -/
theorem frobeniusSubalgebra_eq_commonPderivKernel (k σ : Type*) [CommRing k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    MvPolynomial.frobeniusSubalgebra k σ p = commonPderivKernel k σ := by
  ext g
  exact MvPolynomial.mem_frobeniusSubalgebra_iff_forall_pderiv_eq_zero

/-- Over a commutative ring of prime characteristic `p`, the underlying submodule of
`MvPolynomial.frobeniusSubalgebra k σ p` is the infimum of the kernels of `MvPolynomial.pderiv i`.
-/
theorem frobeniusSubalgebra_toSubmodule_eq_iInf_ker (k σ : Type*) [CommRing k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    (MvPolynomial.frobeniusSubalgebra k σ p).toSubmodule =
      ⨅ i : σ, LinearMap.ker (MvPolynomial.pderiv (R := k) (σ := σ) i).toLinearMap := by
  rw [frobeniusSubalgebra_eq_commonPderivKernel k σ p,
    commonPderivKernel_toSubmodule_eq_iInf_ker]

/-- In characteristic `p`, precomposing any `k`-algebra homomorphism `φ` with
`MvPolynomial.expand p` has identically zero Jacobian matrix. -/
theorem jacobian_comp_expand_eq_zero {k σ τ : Type*} [CommSemiring k] (p : ℕ) [CharP k p]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    AlgHom.jacobian (φ.comp (MvPolynomial.expand p)) = 0 := by
  ext i j
  simp only [AlgHom.jacobian_apply, AlgHom.comp_apply, MvPolynomial.expand_X, map_pow,
    MvPolynomial.pderiv_pow, Matrix.zero_apply]
  have hp : (p : MvPolynomial τ k) = 0 := by
    rw [← map_natCast (algebraMap k (MvPolynomial τ k)) p, CharP.cast_eq_zero k p, map_zero]
  rw [hp, zero_mul, zero_mul]

/-- In characteristic `p`, postcomposing any `k`-algebra homomorphism `φ` with
`MvPolynomial.expand p` has identically zero Jacobian matrix. -/
theorem jacobian_expand_comp_eq_zero {k σ τ : Type*} [CommSemiring k] (p : ℕ) [CharP k p]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) :
    AlgHom.jacobian ((MvPolynomial.expand p).comp φ) = 0 := by
  ext i j
  simp [MvPolynomial.pderiv_expand]

/-- In characteristic `p`, when `k` is nontrivial and `σ` is nonempty, the Jacobian matrix of
`φ.comp (MvPolynomial.expand p)` is not invertible. -/
theorem not_isUnit_jacobian_comp_expand {k σ : Type*} [CommRing k] [Nontrivial k]
    (p : ℕ) [CharP k p] [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) :
    ¬ IsUnit (AlgHom.jacobian (φ.comp (MvPolynomial.expand p))) := by
  rw [jacobian_comp_expand_eq_zero]
  intro hunit
  have h10 : (1 : Matrix σ σ (MvPolynomial σ k)) = 0 := by
    obtain ⟨u, hu⟩ := hunit
    have hmul : (u : Matrix σ σ (MvPolynomial σ k)) * (u⁻¹ : Units _) = 1 := u.mul_inv
    rw [hu, zero_mul] at hmul
    exact hmul.symm
  let i₀ : σ := Classical.arbitrary σ
  have hentry := congrFun (congrFun h10 i₀) i₀
  simp at hentry

/-- In characteristic `p`, when `k` is nontrivial and `σ` is nonempty, the Jacobian determinant of
`φ.comp (MvPolynomial.expand p)` vanishes and is not a unit. -/
theorem not_isUnit_jacobian_comp_expand_det {k σ : Type*} [CommRing k] [Nontrivial k]
    (p : ℕ) [CharP k p] [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) :
    (AlgHom.jacobian (φ.comp (MvPolynomial.expand p))).det = 0 ∧
      ¬ IsUnit (AlgHom.jacobian (φ.comp (MvPolynomial.expand p))).det := by
  have hmat : AlgHom.jacobian (φ.comp (MvPolynomial.expand p)) = 0 :=
    jacobian_comp_expand_eq_zero p φ
  let i₀ : σ := Classical.arbitrary σ
  have hdet : (AlgHom.jacobian (φ.comp (MvPolynomial.expand p))).det = 0 := by
    rw [hmat]
    exact Matrix.det_eq_zero_of_row_eq_zero i₀ fun _ ↦ rfl
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact not_isUnit_zero

/-- Consequently, over a nontrivial commutative ring of characteristic `p` with nonempty finite
variable set `σ`, `φ.comp (MvPolynomial.expand p)` cannot be an `R`-algebra automorphism. -/
theorem comp_expand_ne_algEquiv {k σ : Type*} [CommRing k] [Nontrivial k] (p : ℕ) [CharP k p]
    [Finite σ] [Nonempty σ]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) :
    φ.comp (MvPolynomial.expand p) ≠ ψ.toAlgHom := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  intro h
  have hunit := mvPolynomial_jacobian_automorphism_isUnit ψ
  rw [← h] at hunit
  exact not_isUnit_jacobian_comp_expand p φ hunit

section SymmetricAlgebraKernel

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The **Frobenius subalgebra** of `SymmetricAlgebra R M` with respect to a basis `b` and
exponent `p`, pulled back from `MvPolynomial.frobeniusSubalgebra R ι p` along
`SymmetricAlgebra.equivMvPolynomial b`. -/
def symFrobeniusSubalgebra (b : Module.Basis ι R M) (p : ℕ) :
    Subalgebra R (SymmetricAlgebra R M) :=
  (MvPolynomial.frobeniusSubalgebra R ι p).comap
    (SymmetricAlgebra.equivMvPolynomial b).toAlgHom

/-- Unfolding formula for `symFrobeniusSubalgebra`. -/
theorem symFrobeniusSubalgebra_def (b : Module.Basis ι R M) (p : ℕ) :
    symFrobeniusSubalgebra b p =
      (MvPolynomial.frobeniusSubalgebra R ι p).comap
        (SymmetricAlgebra.equivMvPolynomial b).toAlgHom := by rfl

/-- Membership in `symFrobeniusSubalgebra b p` is membership of the polynomial coordinate image in
`MvPolynomial.frobeniusSubalgebra R ι p`. -/
@[simp, grind =]
theorem mem_symFrobeniusSubalgebra (b : Module.Basis ι R M) (p : ℕ)
    {x : SymmetricAlgebra R M} :
    x ∈ symFrobeniusSubalgebra b p ↔
      SymmetricAlgebra.equivMvPolynomial b x ∈ MvPolynomial.frobeniusSubalgebra R ι p := by rfl

/-- Explicit `MvPolynomial.expand p` characterization of membership in `symFrobeniusSubalgebra`.
-/
theorem mem_symFrobeniusSubalgebra_iff_exists_expand (b : Module.Basis ι R M) (p : ℕ)
    {x : SymmetricAlgebra R M} :
    x ∈ symFrobeniusSubalgebra b p ↔
      ∃ h : MvPolynomial ι R, (SymmetricAlgebra.equivMvPolynomial b).symm
        (MvPolynomial.expand p h) = x := by
  rw [mem_symFrobeniusSubalgebra, MvPolynomial.mem_frobeniusSubalgebra]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, (SymmetricAlgebra.equivMvPolynomial b).symm_apply_eq.mpr hh⟩,
    fun ⟨h, hh⟩ ↦ ⟨h, by rw [← hh]; simp⟩⟩

variable (R M) in
/-- The **basis-free joint partial-derivative kernel** in `SymmetricAlgebra R M`, consisting of
all elements annihilated by `SymmetricAlgebra.pderiv φ` for every linear form
`φ : Module.Dual R M`. -/
def symCommonPderivKernel : Subalgebra R (SymmetricAlgebra R M) where
  carrier := {x : SymmetricAlgebra R M | ∀ φ : Module.Dual R M, SymmetricAlgebra.pderiv φ x = 0}
  mul_mem' {a b} ha hb φ := by simp [Derivation.leibniz, ha φ, hb φ]
  one_mem' φ := by simp
  add_mem' {a b} ha hb φ := by simp [ha φ, hb φ]
  zero_mem' φ := by simp
  algebraMap_mem' r φ := by simp

/-- Unfolding formula for the underlying set of `symCommonPderivKernel`. -/
theorem symCommonPderivKernel_def :
    (symCommonPderivKernel R M : Set (SymmetricAlgebra R M)) =
      {x : SymmetricAlgebra R M | ∀ φ : Module.Dual R M, SymmetricAlgebra.pderiv φ x = 0} := by
  rfl

/-- Membership in `symCommonPderivKernel R M` is annihilation by every directional derivative. -/
@[simp, grind =]
theorem mem_symCommonPderivKernel {x : SymmetricAlgebra R M} :
    x ∈ symCommonPderivKernel R M ↔
      ∀ φ : Module.Dual R M, SymmetricAlgebra.pderiv φ x = 0 := Iff.rfl

/-- As an `R`-submodule, `symCommonPderivKernel R M` is the infimum of the kernels of all
directional derivations `SymmetricAlgebra.pderiv φ`. -/
theorem symCommonPderivKernel_toSubmodule_eq_iInf_ker :
    (symCommonPderivKernel R M).toSubmodule =
      ⨅ φ : Module.Dual R M,
        LinearMap.ker (SymmetricAlgebra.pderiv (R := R) (M := M) φ).toLinearMap := by
  ext x; simp

/-- For `hp : p ≠ 0`, `MvPolynomial.frobeniusSubalgebraAlgEquiv` and
`SymmetricAlgebra.equivMvPolynomial b` induce a canonical `R`-algebra isomorphism
`SymmetricAlgebra R M ≃ₐ[R] symFrobeniusSubalgebra b p`. -/
def symFrobeniusSubalgebraAlgEquiv (b : Module.Basis ι R M) {p : ℕ} (hp : p ≠ 0) :
    SymmetricAlgebra R M ≃ₐ[R] symFrobeniusSubalgebra b p where
  toFun x :=
    ⟨(SymmetricAlgebra.equivMvPolynomial b).symm
        (MvPolynomial.frobeniusSubalgebraAlgEquiv (k := R) (σ := ι) hp
          (SymmetricAlgebra.equivMvPolynomial b x) : MvPolynomial ι R),
      by simp⟩
  invFun y :=
    (SymmetricAlgebra.equivMvPolynomial b).symm
      ((MvPolynomial.frobeniusSubalgebraAlgEquiv (k := R) (σ := ι) hp).symm
        ⟨SymmetricAlgebra.equivMvPolynomial b y, (mem_symFrobeniusSubalgebra b p).mp y.2⟩)
  left_inv x := by simp
  right_inv y := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' r := Subtype.ext (by simp only [AlgEquiv.commutes, Subalgebra.coe_algebraMap])

/-- Unfolding formula for `symFrobeniusSubalgebraAlgEquiv`. -/
theorem symFrobeniusSubalgebraAlgEquiv_def (b : Module.Basis ι R M) {p : ℕ} (hp : p ≠ 0) :
    (symFrobeniusSubalgebraAlgEquiv b hp).toAlgHom =
      ((SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom.comp
        ((MvPolynomial.frobeniusSubalgebra R ι p).val.comp
          ((MvPolynomial.frobeniusSubalgebraAlgEquiv (k := R) (σ := ι) hp).toAlgHom.comp
            (SymmetricAlgebra.equivMvPolynomial b).toAlgHom))).codRestrict
        (symFrobeniusSubalgebra b p) (fun x ↦ by simp) :=
  AlgHom.ext fun _ ↦ Subtype.ext rfl

/-- Evaluation formula for `symFrobeniusSubalgebraAlgEquiv`. -/
@[simp, grind =]
theorem symFrobeniusSubalgebraAlgEquiv_apply (b : Module.Basis ι R M) {p : ℕ} (hp : p ≠ 0)
    (x : SymmetricAlgebra R M) :
    symFrobeniusSubalgebraAlgEquiv b hp x =
      ⟨(SymmetricAlgebra.equivMvPolynomial b).symm
          (MvPolynomial.expand p (SymmetricAlgebra.equivMvPolynomial b x)),
        by simp⟩ := by rfl

/-- Underlying symmetric-algebra element of `symFrobeniusSubalgebraAlgEquiv b hp x`. -/
theorem coe_symFrobeniusSubalgebraAlgEquiv_apply (b : Module.Basis ι R M) {p : ℕ} (hp : p ≠ 0)
    (x : SymmetricAlgebra R M) :
    (symFrobeniusSubalgebraAlgEquiv b hp x : SymmetricAlgebra R M) =
      (SymmetricAlgebra.equivMvPolynomial b).symm
        (MvPolynomial.expand p (SymmetricAlgebra.equivMvPolynomial b x)) := by rfl

/-- Inverse evaluation formula for `symFrobeniusSubalgebraAlgEquiv`. -/
@[simp, grind =]
theorem symFrobeniusSubalgebraAlgEquiv_symm_apply (b : Module.Basis ι R M) {p : ℕ} (hp : p ≠ 0)
    (y : symFrobeniusSubalgebra b p) :
    (symFrobeniusSubalgebraAlgEquiv b hp).symm y =
      (SymmetricAlgebra.equivMvPolynomial b).symm
        ((MvPolynomial.frobeniusSubalgebraAlgEquiv (k := R) (σ := ι) hp).symm
          ⟨SymmetricAlgebra.equivMvPolynomial b y, (mem_symFrobeniusSubalgebra b p).mp y.2⟩) := by
  rfl

/-- Round-trip identity recovering `y : symFrobeniusSubalgebra b p` from its inverse image under
`symFrobeniusSubalgebraAlgEquiv`. -/
@[grind =]
theorem expand_equivMvPolynomial_symm_symFrobeniusSubalgebraAlgEquiv (b : Module.Basis ι R M)
    {p : ℕ} (hp : p ≠ 0) (y : symFrobeniusSubalgebra b p) :
    (SymmetricAlgebra.equivMvPolynomial b).symm
        (MvPolynomial.expand p
          (SymmetricAlgebra.equivMvPolynomial b ((symFrobeniusSubalgebraAlgEquiv b hp).symm y))) =
      y := by
  have h := congrArg Subtype.val ((symFrobeniusSubalgebraAlgEquiv b hp).apply_symm_apply y)
  rwa [coe_symFrobeniusSubalgebraAlgEquiv_apply] at h

/-- Over a commutative semiring of characteristic `p`, every directional derivative annihilates
elements of `symFrobeniusSubalgebra b p`. -/
theorem pderiv_eq_zero_of_mem_symFrobeniusSubalgebra (b : Module.Basis ι R M)
    {p : ℕ} [CharP R p] {x : SymmetricAlgebra R M} (hx : x ∈ symFrobeniusSubalgebra b p)
    (φ : Module.Dual R M) : SymmetricAlgebra.pderiv φ x = 0 := by
  obtain ⟨h, rfl⟩ := (mem_symFrobeniusSubalgebra_iff_exists_expand b p).mp hx
  clear hx
  induction h using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.expand_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Derivation.map_algebraMap]
  | add a c ha hc => simp [map_add, ha, hc]
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.expand_X, map_pow,
      SymmetricAlgebra.equivMvPolynomial_symm_X]
    rw [Derivation.leibniz, ha, smul_zero, add_zero, Derivation.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul R p, CharP.cast_eq_zero R p, zero_smul, smul_zero]

/-- Simp-normal annihilation of directional derivatives on coerced elements of
`symFrobeniusSubalgebra b p`. -/
@[simp]
theorem pderiv_vanishesOn_symFrobeniusSubalgebra_simp (b : Module.Basis ι R M)
    {p : ℕ} [CharP R p] (φ : Module.Dual R M) (y : symFrobeniusSubalgebra b p) :
    SymmetricAlgebra.pderiv φ (y : SymmetricAlgebra R M) = 0 :=
  pderiv_eq_zero_of_mem_symFrobeniusSubalgebra b y.2 φ

end SymmetricAlgebraKernel

section SymmetricAlgebraKernelRing

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Cartier-Frobenius kernel identification in `SymmetricAlgebra`**: over a commutative ring `R`
of prime characteristic `p`, `symFrobeniusSubalgebra b p` equals the basis-free joint kernel
`symCommonPderivKernel R M`. -/
theorem symFrobeniusSubalgebra_eq_symCommonPderivKernel (b : Module.Basis ι R M)
    (p : ℕ) [Fact p.Prime] [CharP R p] :
    symFrobeniusSubalgebra b p = symCommonPderivKernel R M := by
  ext x
  refine ⟨fun hx φ ↦ pderiv_eq_zero_of_mem_symFrobeniusSubalgebra b hx φ, fun hx ↦ ?_⟩
  rw [mem_symFrobeniusSubalgebra, MvPolynomial.mem_frobeniusSubalgebra_iff_forall_pderiv_eq_zero]
  intro i
  rw [← SymmetricAlgebra.equivMvPolynomial_pderiv_coord, hx (b.coord i), map_zero]

/-- **Basis-independent membership criterion**: over a commutative ring of prime characteristic
`p`, `x ∈ symFrobeniusSubalgebra b p` if and only if `SymmetricAlgebra.pderiv φ x = 0` for all
`φ : Module.Dual R M`. -/
theorem mem_symFrobeniusSubalgebra_iff_forall_pderiv_dual (b : Module.Basis ι R M)
    (p : ℕ) [Fact p.Prime] [CharP R p] {x : SymmetricAlgebra R M} :
    x ∈ symFrobeniusSubalgebra b p ↔
      ∀ φ : Module.Dual R M, SymmetricAlgebra.pderiv φ x = 0 := by
  rw [symFrobeniusSubalgebra_eq_symCommonPderivKernel b p, mem_symCommonPderivKernel]

/-- **Basis-independence of `symFrobeniusSubalgebra`**: any two bases `b` and `b'` of `M` over a
commutative ring of prime characteristic `p` define the exact same Frobenius subalgebra. -/
theorem symFrobeniusSubalgebra_eq_of_basis {κ : Type*} (b : Module.Basis ι R M)
    (b' : Module.Basis κ R M) (p : ℕ) [Fact p.Prime] [CharP R p] :
    symFrobeniusSubalgebra b p = symFrobeniusSubalgebra b' p := by
  rw [symFrobeniusSubalgebra_eq_symCommonPderivKernel b p,
    symFrobeniusSubalgebra_eq_symCommonPderivKernel b' p]

/-- Characteristic-`p` transfer from `R` to `SymmetricAlgebra R M` via the canonical left inverse
of `algebraMap R (SymmetricAlgebra R M)`. -/
private theorem charP_symmetricAlgebra (p : ℕ) [CharP R p] :
    CharP (SymmetricAlgebra R M) p :=
  charP_of_injective_algebraMap (SymmetricAlgebra.algebraMap_leftInverse (R := R) M).injective p

/-- Any family `f : n → SymmetricAlgebra R M` having at least one component `f i₀` in
`symFrobeniusSubalgebra b p` (in characteristic `p`) has vanishing Jacobian determinant. -/
theorem jacobian_eq_zero_of_mem_symFrobeniusSubalgebra {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n R M) (p : ℕ) [CharP R p] {f : n → SymmetricAlgebra R M} {i₀ : n}
    (hf : f i₀ ∈ symFrobeniusSubalgebra b p) :
    SymmetricAlgebra.jacobian b f = 0 := by
  rw [SymmetricAlgebra.jacobian_def]
  refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
  rw [SymmetricAlgebra.jacobianMatrix_apply]
  exact pderiv_eq_zero_of_mem_symFrobeniusSubalgebra b hf (b.coord j)

/-- Any family `f : n → SymmetricAlgebra R M` on a nonempty finite index type whose components all
lie in `symFrobeniusSubalgebra b p` has vanishing Jacobian determinant. -/
theorem jacobian_eq_zero_of_forall_mem_symFrobeniusSubalgebra {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (b : Module.Basis n R M) (p : ℕ) [CharP R p]
    {f : n → SymmetricAlgebra R M} (hf : ∀ i, f i ∈ symFrobeniusSubalgebra b p) :
    SymmetricAlgebra.jacobian b f = 0 :=
  jacobian_eq_zero_of_mem_symFrobeniusSubalgebra b p (hf (Classical.arbitrary n))

/-- Any family `f : n → SymmetricAlgebra R M` having a component in `symCommonPderivKernel R M`
has vanishing Jacobian determinant. -/
theorem jacobian_eq_zero_of_mem_symCommonPderivKernel {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n R M) {f : n → SymmetricAlgebra R M} {i₀ : n}
    (hf : f i₀ ∈ symCommonPderivKernel R M) :
    SymmetricAlgebra.jacobian b f = 0 := by
  rw [SymmetricAlgebra.jacobian_def]
  refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
  rw [SymmetricAlgebra.jacobianMatrix_apply]
  exact hf (b.coord j)

/-- Over a nontrivial commutative ring of characteristic `p`, if some `f i₀` lies in
`symFrobeniusSubalgebra b p`, then `SymmetricAlgebra.jacobian b f` is not a unit. -/
theorem not_isUnit_jacobian_of_mem_symFrobeniusSubalgebra {n : Type*} [Fintype n]
    [DecidableEq n] [Nontrivial R] (b : Module.Basis n R M) (p : ℕ) [CharP R p]
    {f : n → SymmetricAlgebra R M} {i₀ : n} (hf : f i₀ ∈ symFrobeniusSubalgebra b p) :
    ¬ IsUnit (SymmetricAlgebra.jacobian b f) := by
  have _ := charP_symmetricAlgebra (R := R) (M := M) p
  rw [jacobian_eq_zero_of_mem_symFrobeniusSubalgebra b p hf]
  exact not_isUnit_zero

end SymmetricAlgebraKernelRing

end FrobeniusKernelBridge

/-! ### 5. Non-degenerate witnesses -/

section Witnesses

/-- The nonlinear triangular polynomial automorphism `(X₀, X₁) ↦ (X₀ + X₁², X₁)` on
`SymmetricAlgebra ℤ (Fin 2 → ℤ)`. -/
def triangularShearAut :
    SymmetricAlgebra ℤ (Fin 2 → ℤ) ≃ₐ[ℤ] SymmetricAlgebra ℤ (Fin 2 → ℤ) :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift ((Pi.basisFun ℤ (Fin 2)).constr ℤ
      ![SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1) +
          (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) ^ 2,
        SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)]))
    (SymmetricAlgebra.lift ((Pi.basisFun ℤ (Fin 2)).constr ℤ
      ![SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1) -
          (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) ^ 2,
        SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)]))
    (by
      refine SymmetricAlgebra.algHom_ext ((Pi.basisFun ℤ (Fin 2)).ext fun i ↦ ?_)
      fin_cases i <;> simp [Pi.basisFun_apply])
    (by
      refine SymmetricAlgebra.algHom_ext ((Pi.basisFun ℤ (Fin 2)).ext fun i ↦ ?_)
      fin_cases i <;> simp [Pi.basisFun_apply])

/-- Unfolding formula for `triangularShearAut.toAlgHom`. -/
theorem triangularShearAut_def :
    triangularShearAut.toAlgHom =
      SymmetricAlgebra.lift ((Pi.basisFun ℤ (Fin 2)).constr ℤ
        ![SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1) +
            (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) ^ 2,
          SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)]) := by
  rfl

/-- Action of `triangularShearAut` on the first coordinate generator `ι ℤ _ (Pi.single 0 1)`. -/
@[simp, grind =]
theorem triangularShearAut_apply_zero :
    triangularShearAut (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1)) =
      SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1) +
        (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) ^ 2 := by
  change triangularShearAut.toAlgHom (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1)) = _
  rw [triangularShearAut_def, SymmetricAlgebra.lift_ι_apply,
    ← Pi.basisFun_apply ℤ (Fin 2) 0, Module.Basis.constr_basis]; rfl

/-- Action of `triangularShearAut` on the second coordinate generator `ι ℤ _ (Pi.single 1 1)`.
-/
@[simp, grind =]
theorem triangularShearAut_apply_one :
    triangularShearAut (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) =
      SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1) := by
  change triangularShearAut.toAlgHom (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) = _
  rw [triangularShearAut_def, SymmetricAlgebra.lift_ι_apply,
    ← Pi.basisFun_apply ℤ (Fin 2) 1, Module.Basis.constr_basis]; rfl

/-- Action of `triangularShearAut.symm` on `ι ℤ _ (Pi.single 0 1)`. -/
@[simp, grind =]
theorem triangularShearAut_symm_apply_zero :
    triangularShearAut.symm (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1)) =
      SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1) -
        (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) ^ 2 := by
  rw [← AlgEquiv.coe_toAlgHom]
  change (SymmetricAlgebra.lift ((Pi.basisFun ℤ (Fin 2)).constr ℤ
    ![SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1) -
        (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) ^ 2,
      SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)]))
    (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1)) = _
  rw [SymmetricAlgebra.lift_ι_apply, ← Pi.basisFun_apply ℤ (Fin 2) 0, Module.Basis.constr_basis]
  rfl

/-- Action of `triangularShearAut.symm` on `ι ℤ _ (Pi.single 1 1)`. -/
@[simp, grind =]
theorem triangularShearAut_symm_apply_one :
    triangularShearAut.symm (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) =
      SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1) := by
  rw [← AlgEquiv.coe_toAlgHom]
  change (SymmetricAlgebra.lift ((Pi.basisFun ℤ (Fin 2)).constr ℤ
    ![SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1) -
        (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) ^ 2,
      SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)]))
    (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 1 1)) = _
  rw [SymmetricAlgebra.lift_ι_apply, ← Pi.basisFun_apply ℤ (Fin 2) 1, Module.Basis.constr_basis]
  rfl

/-- **Nonlinear triangular automorphism witness**: on `SymmetricAlgebra ℤ (Fin 2 → ℤ)`,
`triangularShearAut` has an upper-unitriangular Jacobian matrix, Jacobian determinant `1`, unit
Jacobian determinant and Jacobian matrix, and is not induced by any linear endomorphism
`g : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)`. -/
private theorem triangularShearAut_witness :
    let b := Pi.basisFun ℤ (Fin 2)
    let f : Fin 2 → SymmetricAlgebra ℤ (Fin 2 → ℤ) :=
      fun i ↦ triangularShearAut (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i))
    (SymmetricAlgebra.jacobianMatrix b f).IsUpperTriangular ∧
      (∀ i, SymmetricAlgebra.jacobianMatrix b f i i = 1) ∧
      SymmetricAlgebra.jacobian b f = 1 ∧
      IsUnit (SymmetricAlgebra.jacobian b f) ∧
      IsUnit (SymmetricAlgebra.jacobianMatrix b f) ∧
      ∀ g : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ),
        triangularShearAut.toAlgHom ≠ SymmetricAlgebra.map ℤ g := by
  let b := Pi.basisFun ℤ (Fin 2)
  let f : Fin 2 → SymmetricAlgebra ℤ (Fin 2 → ℤ) :=
    fun i ↦ triangularShearAut (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (b i))
  have h00 : SymmetricAlgebra.jacobianMatrix b f 0 0 = 1 := by
    simp [f, b, Pi.basisFun_apply, Derivation.leibniz_pow, Module.Basis.coord_apply,
      Pi.basisFun_repr]
  have h10 : SymmetricAlgebra.jacobianMatrix b f 1 0 = 0 := by
    simp [f, b, Pi.basisFun_apply, Module.Basis.coord_apply, Pi.basisFun_repr]
  have h11 : SymmetricAlgebra.jacobianMatrix b f 1 1 = 1 := by
    simp [f, b, Pi.basisFun_apply, Module.Basis.coord_apply, Pi.basisFun_repr]
  have htri : (SymmetricAlgebra.jacobianMatrix b f).IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h10
  have hdiag : ∀ i, SymmetricAlgebra.jacobianMatrix b f i i = 1 := fun i ↦ by
    fin_cases i <;> assumption
  have hdet := jacobian_eq_one_of_isUpperUnitriangular b htri hdiag
  refine ⟨htri, hdiag, hdet, hdet ▸ isUnit_one, jacobianMatrix_automorphism_isUnit b _, ?_⟩
  intro g hg
  have heq := congrArg (fun Ψ ↦ SymmetricAlgebra.equivMvPolynomial b
    (Ψ (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1)))) hg
  have hlhs : SymmetricAlgebra.equivMvPolynomial b
      (triangularShearAut.toAlgHom (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1))) =
      (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) := by
    change SymmetricAlgebra.equivMvPolynomial b
      (triangularShearAut (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1))) = _
    rw [triangularShearAut_apply_zero, map_add, map_pow, ← Pi.basisFun_apply ℤ (Fin 2) 0,
      ← Pi.basisFun_apply ℤ (Fin 2) 1, SymmetricAlgebra.equivMvPolynomial_ι_apply b 0,
      SymmetricAlgebra.equivMvPolynomial_ι_apply b 1]
  have hrhs : SymmetricAlgebra.equivMvPolynomial b
      (SymmetricAlgebra.map ℤ g (SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.single 0 1))) =
      (b.constr ℤ MvPolynomial.X) (g (Pi.single 0 1)) := by
    rw [SymmetricAlgebra.map_apply_ι, SymmetricAlgebra.equivMvPolynomial_ι]
  rw [hlhs, hrhs] at heq
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦
    p.coeff (Finsupp.single (1 : Fin 2) 2)) heq
  have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 2 := fun h ↦ by
    simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
  have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 2 := fun h ↦ by
    simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
  have hzero : ((b.constr ℤ (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ))
      (g (Pi.single 0 1))).coeff (Finsupp.single (1 : Fin 2) 2) = 0 := by
    have hconstr : (b.constr ℤ (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ))
          (g (Pi.single 0 1)) =
        g (Pi.single 0 1) 0 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) +
          g (Pi.single 0 1) 1 • (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
      simp [b]
    rw [hconstr, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    simp [hne0, hne1]
  have hone : ((MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).coeff
      (Finsupp.single (1 : Fin 2) 2)) = 1 := by
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_monomial, MvPolynomial.X_pow_eq_monomial, hne0]
  rw [hone, hzero] at hcoeff
  exact one_ne_zero hcoeff

/-- **`ZMod 2` Frobenius kernel and vanishing Jacobian witness**:
in `SymmetricAlgebra (ZMod 2) (Fin 2 → ZMod 2)`, `x₀² + x₁²` lies in both
`symFrobeniusSubalgebra b 2` and `symCommonPderivKernel`, `x₀ * x₁` does not, the subalgebra is
invariant under shear change of basis, and the Frobenius endomorphism `(x₀, x₁) ↦ (x₀², x₁²)`
has vanishing non-unit Jacobian. -/
private theorem frobeniusKernel_witness_zmod_two :
    let b := Pi.basisFun (ZMod 2) (Fin 2)
    let x₀ := SymmetricAlgebra.ι (ZMod 2) (Fin 2 → ZMod 2) (b 0)
    let x₁ := SymmetricAlgebra.ι (ZMod 2) (Fin 2 → ZMod 2) (b 1)
    let f : Fin 2 → SymmetricAlgebra (ZMod 2) (Fin 2 → ZMod 2) := ![x₀ ^ 2, x₁ ^ 2]
    symFrobeniusSubalgebra b 2 = symCommonPderivKernel (ZMod 2) (Fin 2 → ZMod 2) ∧
      (x₀ ^ 2 + x₁ ^ 2 ∈ symFrobeniusSubalgebra b 2) ∧
      (x₀ * x₁ ∉ symFrobeniusSubalgebra b 2) ∧
      (x₀ + x₁) ^ 2 ∈ symFrobeniusSubalgebra b 2 ∧
      SymmetricAlgebra.jacobian b f = 0 ∧
      ¬ IsUnit (SymmetricAlgebra.jacobian b f) ∧
      AlgHom.jacobian (MvPolynomial.expand (R := ZMod 2) (σ := Fin 2) 2) = 0 := by
  let b := Pi.basisFun (ZMod 2) (Fin 2)
  let x₀ := SymmetricAlgebra.ι (ZMod 2) (Fin 2 → ZMod 2) (b 0)
  let x₁ := SymmetricAlgebra.ι (ZMod 2) (Fin 2 → ZMod 2) (b 1)
  let f : Fin 2 → SymmetricAlgebra (ZMod 2) (Fin 2 → ZMod 2) := ![x₀ ^ 2, x₁ ^ 2]
  have hmem : x₀ ^ 2 + x₁ ^ 2 ∈ symFrobeniusSubalgebra b 2 := by
    rw [mem_symFrobeniusSubalgebra]
    refine ⟨MvPolynomial.X 0 + MvPolynomial.X 1, ?_⟩
    simp [x₀, x₁]
  have hnmem : x₀ * x₁ ∉ symFrobeniusSubalgebra b 2 := by
    intro h
    have hp := pderiv_eq_zero_of_mem_symFrobeniusSubalgebra b h (b.coord 0)
    have hval : SymmetricAlgebra.pderiv (b.coord 0) (x₀ * x₁) = x₁ := by
      simp [x₀, x₁, Derivation.leibniz, Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [hval] at hp
    have hx1 : SymmetricAlgebra.equivMvPolynomial b x₁ = MvPolynomial.X 1 := by
      simp [x₁]
    have h0 := congrArg (SymmetricAlgebra.equivMvPolynomial b) hp
    rw [hx1, map_zero] at h0
    exact MvPolynomial.X_ne_zero (1 : Fin 2) h0
  have hshear : (x₀ + x₁) ^ 2 ∈ symFrobeniusSubalgebra b 2 := by
    have _ := charP_symmetricAlgebra (R := ZMod 2) (M := Fin 2 → ZMod 2) 2
    rw [add_pow_char]
    exact Subalgebra.add_mem _
      (by rw [mem_symFrobeniusSubalgebra]; exact ⟨MvPolynomial.X 0, by simp [x₀]⟩)
      (by rw [mem_symFrobeniusSubalgebra]; exact ⟨MvPolynomial.X 1, by simp [x₁]⟩)
  have hf0 : f 0 ∈ symFrobeniusSubalgebra b 2 := by
    rw [mem_symFrobeniusSubalgebra]
    exact ⟨MvPolynomial.X 0, by simp [f, x₀]⟩
  refine ⟨symFrobeniusSubalgebra_eq_symCommonPderivKernel b 2, hmem, hnmem, hshear,
    jacobian_eq_zero_of_mem_symFrobeniusSubalgebra b 2 hf0,
    not_isUnit_jacobian_of_mem_symFrobeniusSubalgebra b 2 hf0, ?_⟩
  simpa using jacobian_comp_expand_eq_zero (p := 2)
    (AlgHom.id (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)))

/-- **`ZMod 3` Frobenius kernel and characteristic-3 sharpness witness**:
over `ZMod 3`, `X 0 ^ 3 + X 1 ^ 3` lies in `commonPderivKernel` and `frobeniusSubalgebra`, whereas
`X 0 ^ 2` does not (distinguishing characteristic `3` from characteristic `2`); in
`SymmetricAlgebra (ZMod 3) (Fin 2 → ZMod 3)`, `x₀³ * x₁³` lies in `symFrobeniusSubalgebra` while
`x₀² * x₁` does not, and the cubic Frobenius map has vanishing non-unit Jacobian. -/
private theorem frobeniusKernel_witness_zmod_three :
    let b := Pi.basisFun (ZMod 3) (Fin 2)
    let x₀ := SymmetricAlgebra.ι (ZMod 3) (Fin 2 → ZMod 3) (b 0)
    let x₁ := SymmetricAlgebra.ι (ZMod 3) (Fin 2 → ZMod 3) (b 1)
    let f : Fin 2 → SymmetricAlgebra (ZMod 3) (Fin 2 → ZMod 3) := ![x₀ ^ 3, x₁ ^ 3]
    MvPolynomial.frobeniusSubalgebra (ZMod 3) (Fin 2) 3 =
        commonPderivKernel (ZMod 3) (Fin 2) ∧
      ((MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) ∈
        commonPderivKernel (ZMod 3) (Fin 2)) ∧
      ((MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 3)) ∉
        commonPderivKernel (ZMod 3) (Fin 2)) ∧
      (x₀ ^ 3 * x₁ ^ 3 ∈ symFrobeniusSubalgebra b 3) ∧
      (x₀ ^ 2 * x₁ ∉ symFrobeniusSubalgebra b 3) ∧
      SymmetricAlgebra.jacobian b f = 0 ∧
      ¬ IsUnit (SymmetricAlgebra.jacobian b f) ∧
      ¬ IsUnit (AlgHom.jacobian (MvPolynomial.expand (R := ZMod 3) (σ := Fin 2) 3)) ∧
      ((MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 :
        MvPolynomial (Fin 2) (ZMod 3)).coeff (Finsupp.single (0 : Fin 2) 2) ≠ 0) := by
  let b := Pi.basisFun (ZMod 3) (Fin 2)
  let x₀ := SymmetricAlgebra.ι (ZMod 3) (Fin 2 → ZMod 3) (b 0)
  let x₁ := SymmetricAlgebra.ι (ZMod 3) (Fin 2 → ZMod 3) (b 1)
  let f : Fin 2 → SymmetricAlgebra (ZMod 3) (Fin 2 → ZMod 3) := ![x₀ ^ 3, x₁ ^ 3]
  have hmv3 : (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) ∈
      commonPderivKernel (ZMod 3) (Fin 2) := by
    rw [← frobeniusSubalgebra_eq_commonPderivKernel (ZMod 3) (Fin 2) 3]
    exact ⟨MvPolynomial.X 0 + MvPolynomial.X 1, by simp⟩
  have hmv2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 3)) ∉
      commonPderivKernel (ZMod 3) (Fin 2) := fun h ↦ by
    have hp0 := (mem_commonPderivKernel.mp h) 0
    simp only [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one] at hp0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 3) ↦
      p.coeff (Finsupp.single 0 1)) hp0
    have hval : (2 : ZMod 3) = 0 := by
      simpa [← map_ofNat (MvPolynomial.C : ZMod 3 →+* MvPolynomial (Fin 2) (ZMod 3)) 2,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] using hcoeff
    exact absurd hval (by decide)
  have hsym3 : x₀ ^ 3 * x₁ ^ 3 ∈ symFrobeniusSubalgebra b 3 := by
    rw [mem_symFrobeniusSubalgebra]
    exact ⟨MvPolynomial.X 0 * MvPolynomial.X 1, by simp [x₀, x₁]⟩
  have hsym2 : x₀ ^ 2 * x₁ ∉ symFrobeniusSubalgebra b 3 := fun h ↦ by
    have hp1 := pderiv_eq_zero_of_mem_symFrobeniusSubalgebra b h (b.coord 1)
    have hval : SymmetricAlgebra.pderiv (b.coord 1) (x₀ ^ 2 * x₁) = x₀ ^ 2 := by
      simp [x₀, x₁, Derivation.leibniz, Derivation.leibniz_pow, Module.Basis.coord_apply,
        Module.Basis.repr_self]
    rw [hval] at hp1
    have h0 := congrArg (SymmetricAlgebra.equivMvPolynomial b) hp1
    simp only [map_pow, SymmetricAlgebra.equivMvPolynomial_ι_apply, map_zero, x₀] at h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 3) ↦
      p.coeff (Finsupp.single 0 2)) h0
    simp [MvPolynomial.X_pow_eq_monomial] at hc
  have hf0 : f 0 ∈ symFrobeniusSubalgebra b 3 := by
    rw [mem_symFrobeniusSubalgebra]; exact ⟨MvPolynomial.X 0, by simp [f, x₀]⟩
  have hdiff : ((MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 :
      MvPolynomial (Fin 2) (ZMod 3)).coeff (Finsupp.single (0 : Fin 2) 2)) = -1 := by
    have hne : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single (0 : Fin 2) 2 := fun h ↦ by
      simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
    rw [MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [hne]
  refine ⟨frobeniusSubalgebra_eq_commonPderivKernel (ZMod 3) (Fin 2) 3, hmv3, hmv2,
    hsym3, hsym2, jacobian_eq_zero_of_mem_symFrobeniusSubalgebra b 3 hf0,
    not_isUnit_jacobian_of_mem_symFrobeniusSubalgebra b 3 hf0, ?_, ?_⟩
  · simpa using not_isUnit_jacobian_comp_expand (p := 3)
      (AlgHom.id (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)))
  · exact hdiff ▸ (by decide : (-1 : ZMod 3) ≠ 0)

end Witnesses

end PaperLib.LinearAlgebra.SymJacobianFrobInterop
