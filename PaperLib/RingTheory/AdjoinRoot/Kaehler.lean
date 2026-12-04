module

public import PaperLib.RingTheory.Smooth.Exal.FormallySmooth
public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic

import PaperLib.RingTheory.AdjoinRoot.EulerTrace
import TauCeti.RingTheory.Derivation.Quotient

/-!
# Derivations, Relative Kähler Differentials, Conormal Sequence, and Fitting Ideals of `AdjoinRoot`

This module develops universal derivations, relative Kähler differentials, double-quotient
Jacobian presentations, Fitting ideals, and the conormal sequence for `AdjoinRoot f = R[X] / (f)`
over an arbitrary commutative ring `R`, without monicity or domain assumptions on `f : R[X]`:

1. **Universal derivation torsion equivalence**: every `D : Derivation R (AdjoinRoot f) M` obeys
   `D (mk f p) = mk f p.derivative • D (root f)` (`AdjoinRoot.derivation_mk`) and annihilates
   `mk f f.derivative` at `root f` (`AdjoinRoot.mk_derivative_smul_derivation_root`), yielding the
   `AdjoinRoot f`-linear equivalence `AdjoinRoot.derivationEquivTorsion` with inverse
   `AdjoinRoot.derivationOfTorsion`.
2. **Relative Kähler differentials, annihilator, and Fitting ideals**:
   `AdjoinRoot.kaehlerDifferentialEquiv` identifies `Ω[AdjoinRoot f⁄R]` `AdjoinRoot f`-linearly
   with `AdjoinRoot f ⧸ Ideal.span {mk f f.derivative}`. Composing with
   `AdjoinRoot.quotientSpanMkDerivativeAlgEquiv` gives
   `AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv` intertwining `mk f q • ·` with `q • ·`,
   while `Polynomial.kaehlerDifferentialQuotientEquivQuotientSpanPair` packages the canonical
   `R[X]`-linear isomorphism `Ω[(R[X] ⧸ Ideal.span {f})⁄R] ≃ₗ[R[X]] R[X] ⧸ Ideal.span {f, f'}`.
   This yields finite presentation, annihilator, `0`-th and higher Fitting ideals, Jacobian
   preimage, and the unramifiedness equivalence `AdjoinRoot.formallyUnramified_kaehler_tfae`.
3. **Conormal freeness and left-exactness criterion for regular relators**:
   `Polynomial.quotientTensorKaehlerEquiv` and `AdjoinRoot.quotientTensorKaehlerEquiv` identify
   `(R[X] ⧸ Ideal.span {f}) ⊗[R[X]] Ω[R[X]⁄R]` `(R[X] ⧸ Ideal.span {f})`-linearly with
   `R[X] ⧸ Ideal.span {f}` and `R`-linearly (intertwining `AdjoinRoot f`-multiplication) with
   `AdjoinRoot f`. For `f ∈ nonZeroDivisors R[X]`, `(Ideal.span {f}).Cotangent` is free of rank `1`
   on `f` (`Polynomial.cotangentSpanSingletonEquivQuotient`,
   `Polynomial.cotangentSpanSingletonBasis`,
   `AdjoinRoot.cotangentSpanSingletonEquiv`), transporting `kerCotangentToTensor`
   `(R[X] ⧸ Ideal.span {f})`-linearly to right multiplication by the class of `f.derivative`
   (`Polynomial.quotientTensorKaehlerEquiv_comp_kerCotangentToTensor_comp_symm`) and characterizing
   injectivity via `mk f f.derivative ∈ nonZeroDivisors (AdjoinRoot f)`. Witnesses over `ZMod 2`
   (`X ^ 2`, dimension `2`) and `ℤ` (`X ^ 2 + 1`) separate both regimes.

## Main declarations

- `AdjoinRoot.derivation_mk`, `AdjoinRoot.mk_derivative_smul_derivation_root`,
  `AdjoinRoot.derivationOfTorsion`, `AdjoinRoot.derivationEquivTorsion`
- `AdjoinRoot.kaehlerDifferentialEquiv`, `AdjoinRoot.quotientSpanMkDerivativeAlgEquiv`,
  `AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv`,
  `AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv_mk_smul`,
  `AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv_symm_smul`,
  `Polynomial.kaehlerDifferentialQuotientEquivQuotientSpanPair`
- `AdjoinRoot.annihilator_kaehlerDifferential`, `AdjoinRoot.finitePresentation_kaehlerDifferential`,
  `AdjoinRoot.fittingIdeal_zero_kaehlerDifferential`,
  `AdjoinRoot.comap_mk_fittingIdeal_zero_kaehlerDifferential`,
  `AdjoinRoot.fittingIdeal_kaehlerDifferential_of_pos`, `AdjoinRoot.formallyUnramified_kaehler_tfae`
- `Polynomial.quotientTensorKaehlerEquiv`, `AdjoinRoot.quotientTensorKaehlerEquiv`,
  `AdjoinRoot.quotientTensorKaehlerEquiv_mk_smul`, `AdjoinRoot.quotientTensorKaehlerEquiv_symm_mul`,
  `Polynomial.cotangentSpanSingletonEquivQuotient`, `Polynomial.cotangentSpanSingletonBasis`,
  `AdjoinRoot.cotangentSpanSingletonEquiv`, `AdjoinRoot.cotangentSpanSingletonEquiv_mk_smul`,
  `AdjoinRoot.cotangentSpanSingletonEquiv_symm_mul`,
  `Polynomial.quotientTensorKaehlerEquiv_comp_kerCotangentToTensor_comp_symm`,
  `AdjoinRoot.quotientTensorKaehlerEquiv_kerCotangentToTensor_symm`,
  `AdjoinRoot.kerCotangentToTensor_injective_iff`,
  `AdjoinRoot.kerCotangentToTensor_injective_iff_of_monic`
- `AdjoinRoot.nontrivial_cotangent_span_X_sq_zmod_two`,
  `AdjoinRoot.finrank_cotangent_span_X_sq_zmod_two`,
  `AdjoinRoot.kerCotangentToTensor_X_sq_zmod_two_eq_zero`,
  `AdjoinRoot.not_injective_kerCotangentToTensor_X_sq_zmod_two`,
  `AdjoinRoot.nontrivial_kaehlerDifferential_X_sq_add_one_int`,
  `AdjoinRoot.injective_kerCotangentToTensor_X_sq_add_one_int`
-/

public section
noncomputable section
open Polynomial KaehlerDifferential TensorProduct

/-! ### 1. Universal derivation torsion isomorphism -/

namespace AdjoinRoot

section DerivationEval
variable {R : Type*} [CommRing R] {f : R[X]}
  {M : Type*} [AddCommMonoid M] [Module R M] [Module (AdjoinRoot f) M]

/-- Every `R`-derivation `D` on `AdjoinRoot f` evaluates on `mk f p` as
`mk f p.derivative • D (root f)`. -/
theorem derivation_mk (D : Derivation R (AdjoinRoot f) M) (p : R[X]) :
    D (mk f p) = mk f p.derivative • D (root f) := by
  rw [← aeval_eq, D.map_aeval, aeval_eq]

/-- For every `R`-derivation `D` on `AdjoinRoot f`, `D (root f)` is annihilated by
`mk f f.derivative`. -/
theorem mk_derivative_smul_derivation_root (D : Derivation R (AdjoinRoot f) M) :
    mk f f.derivative • D (root f) = 0 := by
  rw [← derivation_mk D f, mk_self, map_zero]
end DerivationEval

section DerivationOfTorsion
variable {R : Type*} [CommRing R]

/-- The `R`-derivation `AdjoinRoot f → M` associated to a `mk f f.derivative`-torsion element
`m : M`, sending `mk f p` to `mk f p.derivative • m`. -/
def derivationOfTorsion (f : R[X]) {M : Type*} [AddCommGroup M] [Module R M]
    [Module (AdjoinRoot f) M] [IsScalarTower R (AdjoinRoot f) M]
    (m : M) (hm : mk f f.derivative • m = 0) : Derivation R (AdjoinRoot f) M :=
  let instModQ : Module (R[X] ⧸ Ideal.span {f}) M := inferInstanceAs (Module (AdjoinRoot f) M)
  let instModP : Module R[X] M := Module.compHom M (mk f)
  have instTowerR : IsScalarTower R R[X] M :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ by
      change mk f (C r) • x = r • x
      rw [mk_C, ← algebraMap_eq, algebraMap_smul]
  have instTowerQ : IsScalarTower R[X] (R[X] ⧸ Ideal.span {f}) M :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  (Polynomial.mkDerivation R m).liftQuotient (Ideal.span {f}) fun _ hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    change mk f (f * q).derivative • m = 0
    rw [derivative_mul, map_add, map_mul, map_mul, mk_self, zero_mul, add_zero, mul_comm,
      mul_smul, hm, smul_zero]

/-- `derivationOfTorsion f m hm` evaluates on `mk f p` as `mk f p.derivative • m`. -/
@[simp, grind =] theorem derivationOfTorsion_mk (f : R[X]) {M : Type*} [AddCommGroup M]
    [Module R M] [Module (AdjoinRoot f) M] [IsScalarTower R (AdjoinRoot f) M]
    (m : M) (hm : mk f f.derivative • m = 0) (p : R[X]) :
    derivationOfTorsion f m hm (mk f p) = mk f p.derivative • m := by
  let instModQ : Module (R[X] ⧸ Ideal.span {f}) M := inferInstanceAs (Module (AdjoinRoot f) M)
  let instModP : Module R[X] M := Module.compHom M (mk f)
  have instTowerQ : IsScalarTower R[X] (R[X] ⧸ Ideal.span {f}) M :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  dsimp only [derivationOfTorsion]
  exact @Derivation.liftQuotient_mk R R[X] _ _ _ (Ideal.span {f}) M _ _ instModP instModQ
    instTowerQ _ _ p

/-- `derivationOfTorsion f m hm` maps the adjoined root `root f` to `m`. -/
@[simp, grind =] theorem derivationOfTorsion_root (f : R[X]) {M : Type*} [AddCommGroup M]
    [Module R M] [Module (AdjoinRoot f) M] [IsScalarTower R (AdjoinRoot f) M]
    (m : M) (hm : mk f f.derivative • m = 0) :
    derivationOfTorsion f m hm (root f) = m := by
  rw [← mk_X, derivationOfTorsion_mk, derivative_X, map_one, one_smul]
end DerivationOfTorsion

/-- Universal `AdjoinRoot f`-linear isomorphism identifying `Derivation R (AdjoinRoot f) M` with
the `mk f f.derivative`-torsion submodule of `M` via evaluation at `AdjoinRoot.root f`. -/
def derivationEquivTorsion (R : Type*) [CommRing R] (f : R[X])
    (M : Type*) [AddCommGroup M] [Module R M] [Module (AdjoinRoot f) M]
    [IsScalarTower R (AdjoinRoot f) M] :
    Derivation R (AdjoinRoot f) M ≃ₗ[AdjoinRoot f]
      LinearMap.ker (DistribSMul.toLinearMap (AdjoinRoot f) M (mk f f.derivative)) where
  toFun D := ⟨D (root f), LinearMap.mem_ker.mpr (mk_derivative_smul_derivation_root D)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := derivationOfTorsion f m.1
    ((DistribSMul.toLinearMap_apply (AdjoinRoot f) M (mk f f.derivative) m.1).symm.trans
      (LinearMap.mem_ker.mp m.2))
  left_inv D := by
    ext x; obtain ⟨p, rfl⟩ := mk_surjective x
    change derivationOfTorsion f (D (root f)) _ (mk f p) = D (mk f p)
    rw [derivationOfTorsion_mk, derivation_mk]
  right_inv m := Subtype.ext (derivationOfTorsion_root f m.1 (LinearMap.mem_ker.mp m.2))

/-- Explicit subtype formula for `AdjoinRoot.derivationEquivTorsion`. -/
theorem derivationEquivTorsion_def (R : Type*) [CommRing R] (f : R[X])
    (M : Type*) [AddCommGroup M] [Module R M] [Module (AdjoinRoot f) M]
    [IsScalarTower R (AdjoinRoot f) M] (D : Derivation R (AdjoinRoot f) M) :
    derivationEquivTorsion R f M D =
      ⟨D (root f), LinearMap.mem_ker.mpr (mk_derivative_smul_derivation_root D)⟩ := by rfl

/-- The underlying element in `M` of `derivationEquivTorsion R f M D` is `D (root f)`. -/
@[simp, grind =] theorem coe_derivationEquivTorsion_apply (R : Type*) [CommRing R] (f : R[X])
    (M : Type*) [AddCommGroup M] [Module R M] [Module (AdjoinRoot f) M]
    [IsScalarTower R (AdjoinRoot f) M] (D : Derivation R (AdjoinRoot f) M) :
    (derivationEquivTorsion R f M D : M) = D (root f) := by rfl

/-- The inverse derivation `(derivationEquivTorsion R f M).symm m` evaluates on `mk f p` as
`mk f p.derivative • (m : M)`. -/
@[simp, grind =] theorem derivationEquivTorsion_symm_apply_mk (R : Type*) [CommRing R] (f : R[X])
    (M : Type*) [AddCommGroup M] [Module R M] [Module (AdjoinRoot f) M]
    [IsScalarTower R (AdjoinRoot f) M]
    (m : LinearMap.ker (DistribSMul.toLinearMap (AdjoinRoot f) M (mk f f.derivative)))
    (p : R[X]) :
    (derivationEquivTorsion R f M).symm m (mk f p) = mk f p.derivative • (m : M) :=
  derivationOfTorsion_mk f m.1 (LinearMap.mem_ker.mp m.2) p

/-- The inverse derivation `(derivationEquivTorsion R f M).symm m` maps `root f` to `(m : M)`. -/
@[simp, grind =] theorem derivationEquivTorsion_symm_apply_root (R : Type*) [CommRing R] (f : R[X])
    (M : Type*) [AddCommGroup M] [Module R M] [Module (AdjoinRoot f) M]
    [IsScalarTower R (AdjoinRoot f) M]
    (m : LinearMap.ker (DistribSMul.toLinearMap (AdjoinRoot f) M (mk f f.derivative))) :
    (derivationEquivTorsion R f M).symm m (root f) = (m : M) :=
  derivationOfTorsion_root f m.1 (LinearMap.mem_ker.mp m.2)

/-! ### 2. Relative Kähler differentials, double-quotient presentation, and Fitting ideals -/

section KaehlerPresentation
variable {R : Type*} [CommRing R]

/-- Canonical `AdjoinRoot f`-linear isomorphism presenting `Ω[AdjoinRoot f⁄R]` as the cyclic
quotient `AdjoinRoot f ⧸ Ideal.span {mk f f.derivative}`. -/
def kaehlerDifferentialEquiv (f : R[X]) :
    Ω[AdjoinRoot f⁄R] ≃ₗ[AdjoinRoot f] AdjoinRoot f ⧸ Ideal.span {mk f f.derivative} := by
  have hm : mk f f.derivative • (1 : AdjoinRoot f ⧸ Ideal.span {mk f f.derivative}) = 0 := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let F : Ω[AdjoinRoot f⁄R] →ₗ[AdjoinRoot f] AdjoinRoot f ⧸ Ideal.span {mk f f.derivative} :=
    (derivationOfTorsion f 1 hm).liftKaehlerDifferential
  let G : (AdjoinRoot f ⧸ Ideal.span {mk f f.derivative}) →ₗ[AdjoinRoot f] Ω[AdjoinRoot f⁄R] :=
    Submodule.liftQSpanSingleton (mk f f.derivative)
      (LinearMap.toSpanSingleton (AdjoinRoot f) _ (KaehlerDifferential.D R (AdjoinRoot f) (root f)))
      (by simpa using mk_derivative_smul_derivation_root (KaehlerDifferential.D R (AdjoinRoot f)))
  have hG : ∀ a : AdjoinRoot f,
      G (Ideal.Quotient.mk (Ideal.span {mk f f.derivative}) a) =
        a • KaehlerDifferential.D R (AdjoinRoot f) (root f) :=
    fun a ↦ Submodule.liftQSpanSingleton_apply _ _ _ a
  refine LinearEquiv.ofLinearMap F G ?_ ?_
  · apply LinearMap.ext; intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change F (G (Ideal.Quotient.mk _ a)) = Ideal.Quotient.mk _ a
    rw [hG, map_smul]
    change a • (derivationOfTorsion f 1 hm).liftKaehlerDifferential
      (KaehlerDifferential.D R (AdjoinRoot f) (root f)) = _
    rw [Derivation.liftKaehlerDifferential_comp_D, derivationOfTorsion_root,
      Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
  · apply Derivation.liftKaehlerDifferential_unique; ext x
    obtain ⟨p, rfl⟩ := mk_surjective x
    change G ((derivationOfTorsion f 1 hm).liftKaehlerDifferential
      (KaehlerDifferential.D R (AdjoinRoot f) (mk f p))) =
      KaehlerDifferential.D R (AdjoinRoot f) (mk f p)
    rw [Derivation.liftKaehlerDifferential_comp_D, derivationOfTorsion_mk,
      Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, hG]
    exact (derivation_mk (KaehlerDifferential.D R (AdjoinRoot f)) p).symm

/-- `kaehlerDifferentialEquiv f` sends `D (mk f p)` to the residue class of `mk f p.derivative`
modulo `mk f f.derivative`. -/
@[simp, grind =] theorem kaehlerDifferentialEquiv_D_mk (f p : R[X]) :
    kaehlerDifferentialEquiv f (KaehlerDifferential.D R (AdjoinRoot f) (mk f p)) =
      Ideal.Quotient.mk (Ideal.span {mk f f.derivative}) (mk f p.derivative) := by
  change (derivationOfTorsion f (1 : AdjoinRoot f ⧸ _) _).liftKaehlerDifferential
      (KaehlerDifferential.D R (AdjoinRoot f) (mk f p)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, derivationOfTorsion_mk,
    Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]

/-- `kaehlerDifferentialEquiv f` sends `D (root f)` to `1`. -/
@[simp, grind =] theorem kaehlerDifferentialEquiv_D_root (f : R[X]) :
    kaehlerDifferentialEquiv f (KaehlerDifferential.D R (AdjoinRoot f) (root f)) = 1 := by
  rw [← mk_X, kaehlerDifferentialEquiv_D_mk, derivative_X, map_one, map_one]

/-- `(kaehlerDifferentialEquiv f).symm` sends the residue class of `a` to
`a • D (root f)`. -/
@[simp, grind =] theorem kaehlerDifferentialEquiv_symm_mk (f : R[X]) (a : AdjoinRoot f) :
    (kaehlerDifferentialEquiv f).symm (Ideal.Quotient.mk (Ideal.span {mk f f.derivative}) a) =
      a • KaehlerDifferential.D R (AdjoinRoot f) (root f) := by
  apply (kaehlerDifferentialEquiv f).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, kaehlerDifferentialEquiv_D_root,
    Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]

/-- Double-quotient `R`-algebra isomorphism identifying
`AdjoinRoot f ⧸ Ideal.span {mk f f.derivative}` with `R[X] ⧸ Ideal.span {f, f.derivative}`. -/
def quotientSpanMkDerivativeAlgEquiv (f : R[X]) :
    (AdjoinRoot f ⧸ Ideal.span {mk f f.derivative}) ≃ₐ[R]
      (R[X] ⧸ Ideal.span ({f, f.derivative} : Set R[X])) :=
  have hmap : (Ideal.span {mk f f.derivative} : Ideal (R[X] ⧸ Ideal.span {f})) =
      (Ideal.span {f.derivative}).map (Ideal.Quotient.mkₐ R (Ideal.span {f})) := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  ((Ideal.quotientEquivAlgOfEq R hmap).trans
    (DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span {f}) (Ideal.span {f.derivative}))).trans
    (Ideal.quotientEquivAlgOfEq R (Ideal.span_insert f {f.derivative}).symm)

/-- `quotientSpanMkDerivativeAlgEquiv f` sends the double-quotient class of `mk f p` to the
residue class of `p` modulo `{f, f.derivative}`. -/
@[simp, grind =] theorem quotientSpanMkDerivativeAlgEquiv_mk_mk (f p : R[X]) :
    quotientSpanMkDerivativeAlgEquiv f
        (Ideal.Quotient.mk (Ideal.span {mk f f.derivative}) (mk f p)) =
      Ideal.Quotient.mk (Ideal.span ({f, f.derivative} : Set R[X])) p := by rfl

/-- `(quotientSpanMkDerivativeAlgEquiv f).symm` sends the residue class of `p` modulo
`{f, f.derivative}` to the double-quotient class of `mk f p`. -/
@[simp, grind =] theorem quotientSpanMkDerivativeAlgEquiv_symm_mk (f p : R[X]) :
    (quotientSpanMkDerivativeAlgEquiv f).symm
        (Ideal.Quotient.mk (Ideal.span ({f, f.derivative} : Set R[X])) p) =
      Ideal.Quotient.mk (Ideal.span {mk f f.derivative}) (mk f p) := by rfl

/-- Composite `R`-linear isomorphism presenting `Ω[AdjoinRoot f⁄R]` as the Jacobian polynomial
quotient `R[X] ⧸ Ideal.span {f, f.derivative}`, intertwining `mk f q • ·` with `q • ·`. -/
def kaehlerDifferentialQuotientSpanPairEquiv (f : R[X]) :
    Ω[AdjoinRoot f⁄R] ≃ₗ[R] R[X] ⧸ Ideal.span ({f, f.derivative} : Set R[X]) :=
  ((kaehlerDifferentialEquiv f).restrictScalars R).trans
    (quotientSpanMkDerivativeAlgEquiv f).toLinearEquiv

/-- Explicit definition of `AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv`. -/
theorem kaehlerDifferentialQuotientSpanPairEquiv_def (f : R[X]) :
    kaehlerDifferentialQuotientSpanPairEquiv f =
      ((kaehlerDifferentialEquiv f).restrictScalars R).trans
        (quotientSpanMkDerivativeAlgEquiv f).toLinearEquiv := by rfl

/-- `kaehlerDifferentialQuotientSpanPairEquiv f` sends `D (mk f p)` to the residue class of
`p.derivative` modulo `{f, f.derivative}`. -/
@[simp, grind =] theorem kaehlerDifferentialQuotientSpanPairEquiv_D_mk (f p : R[X]) :
    kaehlerDifferentialQuotientSpanPairEquiv f (KaehlerDifferential.D R (AdjoinRoot f) (mk f p)) =
      Ideal.Quotient.mk (Ideal.span ({f, f.derivative} : Set R[X])) p.derivative := by
  simp [kaehlerDifferentialQuotientSpanPairEquiv]

/-- `(kaehlerDifferentialQuotientSpanPairEquiv f).symm` sends the residue class of `p` modulo
`{f, f.derivative}` to `mk f p • D (root f)`. -/
@[simp, grind =] theorem kaehlerDifferentialQuotientSpanPairEquiv_symm_mk (f p : R[X]) :
    (kaehlerDifferentialQuotientSpanPairEquiv f).symm
        (Ideal.Quotient.mk (Ideal.span ({f, f.derivative} : Set R[X])) p) =
      mk f p • KaehlerDifferential.D R (AdjoinRoot f) (root f) := by
  simp [kaehlerDifferentialQuotientSpanPairEquiv]

/-- `AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv` intertwines `mk f q • ·` on
`Ω[AdjoinRoot f⁄R]` with the `R[X]`-module action `q • ·` on `R[X] ⧸ Ideal.span {f, f'}`. -/
@[simp, grind =] theorem kaehlerDifferentialQuotientSpanPairEquiv_mk_smul (f q : R[X])
    (ω : Ω[AdjoinRoot f⁄R]) :
    kaehlerDifferentialQuotientSpanPairEquiv f (mk f q • ω) =
      q • kaehlerDifferentialQuotientSpanPairEquiv f ω := by
  change quotientSpanMkDerivativeAlgEquiv f (kaehlerDifferentialEquiv f (mk f q • ω)) = _
  rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul,
    quotientSpanMkDerivativeAlgEquiv_mk_mk]
  rfl

/-- Inverse `R[X]`-scalar compatibility for
`AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv`. -/
@[simp, grind =] theorem kaehlerDifferentialQuotientSpanPairEquiv_symm_smul (f q : R[X])
    (z : R[X] ⧸ Ideal.span ({f, f.derivative} : Set R[X])) :
    (kaehlerDifferentialQuotientSpanPairEquiv f).symm (q • z) =
      mk f q • (kaehlerDifferentialQuotientSpanPairEquiv f).symm z := by
  apply (kaehlerDifferentialQuotientSpanPairEquiv f).injective
  rw [LinearEquiv.apply_symm_apply, kaehlerDifferentialQuotientSpanPairEquiv_mk_smul,
    LinearEquiv.apply_symm_apply]

/-- The annihilator ideal of `Ω[AdjoinRoot f⁄R]` in `AdjoinRoot f` is `Ideal.span {mk f f'}`. -/
@[simp] theorem annihilator_kaehlerDifferential (f : R[X]) :
    Module.annihilator (AdjoinRoot f) Ω[AdjoinRoot f⁄R] = Ideal.span {mk f f.derivative} := by
  rw [(kaehlerDifferentialEquiv f).annihilator_eq, Ideal.annihilator_quotient]

/-- `Ω[AdjoinRoot f⁄R]` is finitely presented over `AdjoinRoot f` for every `f : R[X]`. -/
instance finitePresentation_kaehlerDifferential (f : R[X]) :
    Module.FinitePresentation (AdjoinRoot f) Ω[AdjoinRoot f⁄R] := by
  have : Module.FinitePresentation (AdjoinRoot f)
      (AdjoinRoot f ⧸ Ideal.span {mk f f.derivative}) := by
    refine (Module.FinitePresentation.fg_ker_iff
      (Ideal.span {mk f f.derivative}).mkQ (Submodule.mkQ_surjective _)).mp ?_
    rw [Submodule.ker_mkQ]; exact Submodule.fg_span_singleton _
  exact Module.FinitePresentation.of_equiv (kaehlerDifferentialEquiv f).symm

/-- The zeroth Fitting ideal of `Ω[AdjoinRoot f⁄R]` over `AdjoinRoot f` is `(mk f f.derivative)`. -/
@[simp] theorem fittingIdeal_zero_kaehlerDifferential (f : R[X]) :
    TauCeti.fittingIdeal (AdjoinRoot f) Ω[AdjoinRoot f⁄R] 0 = Ideal.span {mk f f.derivative} := by
  rw [TauCeti.fittingIdeal_congr (kaehlerDifferentialEquiv f), TauCeti.fittingIdeal_quotient_zero]

/-- The preimage of `fittingIdeal (AdjoinRoot f) Ω[AdjoinRoot f⁄R] 0` under `AdjoinRoot.mk f` is
`Ideal.span {f, f.derivative}`. -/
theorem comap_mk_fittingIdeal_zero_kaehlerDifferential (f : R[X]) :
    (TauCeti.fittingIdeal (AdjoinRoot f) Ω[AdjoinRoot f⁄R] 0).comap (mk f) =
      Ideal.span ({f, f.derivative} : Set R[X]) := by
  rw [fittingIdeal_zero_kaehlerDifferential]
  have hmap : Ideal.span ({mk f f.derivative} : Set (AdjoinRoot f)) =
      (Ideal.span {f.derivative}).map (mk f) := by rw [Ideal.map_span, Set.image_singleton]
  have hker : RingHom.ker (mk f) = Ideal.span {f} := by
    ext p; rw [RingHom.mem_ker, mk_eq_zero, Ideal.mem_span_singleton]
  rw [hmap, Ideal.comap_map_of_surjective' (mk f) mk_surjective, hker, Ideal.span_insert, sup_comm]

/-- For `k > 0`, the `k`-th Fitting ideal of `Ω[AdjoinRoot f⁄R]` over `AdjoinRoot f` is `⊤`. -/
@[simp] theorem fittingIdeal_kaehlerDifferential_of_pos (f : R[X]) {k : ℕ} (hk : 0 < k) :
    TauCeti.fittingIdeal (AdjoinRoot f) Ω[AdjoinRoot f⁄R] k = ⊤ := by
  nontriviality AdjoinRoot f
  rw [TauCeti.fittingIdeal_congr (kaehlerDifferentialEquiv f)]
  exact TauCeti.fittingIdeal_eq_top_of_surjective
    (Submodule.mkQ_surjective (Ideal.span {mk f f.derivative}))
    (by rw [Module.finrank_self]; exact hk)

/-- Four-way equivalence between vanishing of `Ω[AdjoinRoot f⁄R]`, formal unramifiedness of
`AdjoinRoot f` over `R`, triviality of `Fitt₀(Ω[AdjoinRoot f⁄R])`, and separability of `f`. -/
theorem formallyUnramified_kaehler_tfae (f : R[X]) :
    List.TFAE [Subsingleton Ω[AdjoinRoot f⁄R], Algebra.FormallyUnramified R (AdjoinRoot f),
      TauCeti.fittingIdeal (AdjoinRoot f) Ω[AdjoinRoot f⁄R] 0 = ⊤, f.Separable] := by
  tfae_have 2 ↔ 1 := Algebra.formallyUnramified_iff R (AdjoinRoot f)
  tfae_have 1 ↔ 3 := by
    rw [fittingIdeal_zero_kaehlerDifferential, (kaehlerDifferentialEquiv f).subsingleton_congr,
      Submodule.Quotient.subsingleton_iff]
  tfae_have 4 ↔ 3 := by
    rw [fittingIdeal_zero_kaehlerDifferential, Ideal.span_singleton_eq_top,
      separable_iff_isUnit_mk_derivative]
  tfae_finish
end KaehlerPresentation

end AdjoinRoot

namespace Polynomial

section KaehlerAndConormalAmbient
variable {R : Type*} [CommRing R]

private lemma kaehler_D_quotient_mk (f p : R[X]) :
    KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f}) (Ideal.Quotient.mk (Ideal.span {f}) p) =
      p.derivative •
        KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f}) (Ideal.Quotient.mk (Ideal.span {f}) X) := by
  have hp : ∀ q : R[X], Ideal.Quotient.mk (Ideal.span {f}) q =
      aeval (Ideal.Quotient.mk (Ideal.span {f}) X) q := fun q ↦ by
    conv_lhs => rw [← aeval_X_left_apply q]
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ R (Ideal.span {f})) X q).symm
  rw [hp p, (KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f})).map_aeval, ← hp p.derivative]
  exact (algebraMap_smul (R[X] ⧸ Ideal.span {f}) p.derivative
    (KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f}) (Ideal.Quotient.mk (Ideal.span {f}) X))).symm

private def quotientToAdjoinRootAlgHom (f : R[X]) :
    (R[X] ⧸ Ideal.span {f}) →ₐ[R] AdjoinRoot f :=
  Ideal.Quotient.liftₐ (Ideal.span {f}) (AdjoinRoot.mkₐ f) fun _ hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp

private abbrev quotientAdjoinRootAlgebra (f : R[X]) :
    Algebra (R[X] ⧸ Ideal.span {f}) (AdjoinRoot f) :=
  (quotientToAdjoinRootAlgHom f).toRingHom.toAlgebra

private theorem quotientAdjoinRootTower (f : R[X]) :
    let _ := quotientAdjoinRootAlgebra f; IsScalarTower R (R[X] ⧸ Ideal.span {f}) (AdjoinRoot f) :=
  let _ := quotientAdjoinRootAlgebra f
  .of_algebraMap_eq' (quotientToAdjoinRootAlgHom f).comp_algebraMap.symm

private def kaehlerQuotientToSpanPair (f : R[X]) :
    Ω[(R[X] ⧸ Ideal.span {f})⁄R] →ₗ[R[X]] R[X] ⧸ Ideal.span ({f, f.derivative} : Set R[X]) :=
  let S := R[X] ⧸ Ideal.span {f}
  let _ := quotientAdjoinRootAlgebra f; have _ := quotientAdjoinRootTower f
  let F₀ : Ω[S⁄R] →ₗ[R] R[X] ⧸ Ideal.span ({f, f.derivative} : Set R[X]) :=
    (AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv f).toLinearMap.comp
      ((KaehlerDifferential.map R R S (AdjoinRoot f)).restrictScalars R)
  { toFun := F₀, map_add' := F₀.map_add,
    map_smul' := fun q ω ↦ by
      rw [RingHom.id_apply, ← algebraMap_smul S q ω]
      change AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv f
        (KaehlerDifferential.map R R S (AdjoinRoot f) (Ideal.Quotient.mk _ q • ω)) = q • F₀ ω
      rw [LinearMap.map_smul]
      exact AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv_mk_smul f q _ }

private lemma kaehlerQuotientToSpanPair_D_mk (f p : R[X]) :
    kaehlerQuotientToSpanPair f
        (KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f}) (Ideal.Quotient.mk (Ideal.span {f}) p)) =
      Ideal.Quotient.mk (Ideal.span ({f, f.derivative} : Set R[X])) p.derivative := by
  let _ := quotientAdjoinRootAlgebra f; have _ := quotientAdjoinRootTower f
  change AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv f
    (KaehlerDifferential.map R R (R[X] ⧸ Ideal.span {f}) (AdjoinRoot f)
      (KaehlerDifferential.D R _ (Ideal.Quotient.mk (Ideal.span {f}) p))) = _
  rw [KaehlerDifferential.map_D]
  exact AdjoinRoot.kaehlerDifferentialQuotientSpanPairEquiv_D_mk f p

private def spanPairToKaehlerQuotient (f : R[X]) :
    (R[X] ⧸ Ideal.span ({f, f.derivative} : Set R[X])) →ₗ[R[X]] Ω[(R[X] ⧸ Ideal.span {f})⁄R] :=
  Submodule.liftQ (Ideal.span ({f, f.derivative} : Set R[X]))
    (LinearMap.toSpanSingleton R[X] Ω[(R[X] ⧸ Ideal.span {f})⁄R]
      (KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f}) X))) <| by
    rw [Submodule.span_le]; rintro p (rfl | hp)
    · change p • KaehlerDifferential.D R (R[X] ⧸ Ideal.span {p})
        (Ideal.Quotient.mk (Ideal.span {p}) X) = 0
      rw [← algebraMap_smul (R[X] ⧸ Ideal.span {p}) p, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)]
      exact zero_smul (R[X] ⧸ Ideal.span {p})
        (KaehlerDifferential.D R (R[X] ⧸ Ideal.span {p}) (Ideal.Quotient.mk (Ideal.span {p}) X))
    · rw [Set.mem_singleton_iff] at hp; subst hp
      change f.derivative • KaehlerDifferential.D R _ (Ideal.Quotient.mk (Ideal.span {f}) X) = 0
      rw [← kaehler_D_quotient_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), map_zero]

/-- Canonical `R[X]`-linear isomorphism presenting `Ω[(R[X] ⧸ Ideal.span {f})⁄R]` as the Jacobian
polynomial quotient `R[X] ⧸ Ideal.span {f, f.derivative}`. -/
def kaehlerDifferentialQuotientEquivQuotientSpanPair (f : R[X]) :
    Ω[(R[X] ⧸ Ideal.span {f})⁄R] ≃ₗ[R[X]] R[X] ⧸ Ideal.span ({f, f.derivative} : Set R[X]) :=
  LinearEquiv.ofLinearMap (kaehlerQuotientToSpanPair f) (spanPairToKaehlerQuotient f)
    (LinearMap.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change kaehlerQuotientToSpanPair f
        (p • KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f}) (Ideal.Quotient.mk _ X)) = _
      rw [map_smul, kaehlerQuotientToSpanPair_D_mk, derivative_X]
      change Ideal.Quotient.mk _ (p * (1 : R[X])) = Ideal.Quotient.mk _ p
      rw [mul_one])
    (by
      let S := R[X] ⧸ Ideal.span {f}
      let lhsS : Ω[S⁄R] →ₗ[S] Ω[S⁄R] :=
        ((spanPairToKaehlerQuotient f).comp (kaehlerQuotientToSpanPair f)).extendScalarsOfSurjective
          Ideal.Quotient.mk_surjective
      have hlhs : lhsS = LinearMap.id := by
        apply Derivation.liftKaehlerDifferential_unique; ext x
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        change spanPairToKaehlerQuotient f (kaehlerQuotientToSpanPair f
          (KaehlerDifferential.D R S (Ideal.Quotient.mk (Ideal.span {f}) p))) = _
        rw [kaehlerQuotientToSpanPair_D_mk]; exact (kaehler_D_quotient_mk f p).symm
      exact congrArg (LinearMap.restrictScalars R[X]) hlhs)

/-- `kaehlerDifferentialQuotientEquivQuotientSpanPair f` sends `D (mk p)` to the residue class of
`p.derivative` modulo `{f, f.derivative}`. -/
@[simp, grind =] theorem kaehlerDifferentialQuotientEquivQuotientSpanPair_D_mk (f p : R[X]) :
    kaehlerDifferentialQuotientEquivQuotientSpanPair f
        (KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f}) (Ideal.Quotient.mk (Ideal.span {f}) p)) =
      Ideal.Quotient.mk (Ideal.span ({f, f.derivative} : Set R[X])) p.derivative :=
  kaehlerQuotientToSpanPair_D_mk f p

/-- `(kaehlerDifferentialQuotientEquivQuotientSpanPair f).symm` sends the residue class of `p`
modulo `{f, f.derivative}` to `p • D (mk X)`. -/
@[simp, grind =] theorem kaehlerDifferentialQuotientEquivQuotientSpanPair_symm_mk (f p : R[X]) :
    (kaehlerDifferentialQuotientEquivQuotientSpanPair f).symm
        (Ideal.Quotient.mk (Ideal.span ({f, f.derivative} : Set R[X])) p) =
      p • KaehlerDifferential.D R (R[X] ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f}) X) := by
  rfl

/-! ### 3. Conormal freeness and left-exactness criterion for regular relators -/

/-- Canonical `(R[X] ⧸ Ideal.span {f})`-linear isomorphism identifying the base-changed ambient
differential module `(R[X] ⧸ Ideal.span {f}) ⊗[R[X]] Ω[R[X]⁄R]` with `R[X] ⧸ Ideal.span {f}`. -/
def quotientTensorKaehlerEquiv (f : R[X]) :
    ((R[X] ⧸ Ideal.span {f}) ⊗[R[X]] Ω[R[X]⁄R]) ≃ₗ[R[X] ⧸ Ideal.span {f}]
      (R[X] ⧸ Ideal.span {f}) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl (R[X] ⧸ Ideal.span {f}) _)
      (KaehlerDifferential.polynomialEquiv R)).trans
    (AlgebraTensorModule.rid R[X] (R[X] ⧸ Ideal.span {f}) (R[X] ⧸ Ideal.span {f}))

/-- Explicit definition of `Polynomial.quotientTensorKaehlerEquiv`. -/
theorem quotientTensorKaehlerEquiv_def (f : R[X]) :
    quotientTensorKaehlerEquiv f =
      (AlgebraTensorModule.congr (LinearEquiv.refl (R[X] ⧸ Ideal.span {f}) _)
          (KaehlerDifferential.polynomialEquiv R)).trans
        (AlgebraTensorModule.rid R[X] (R[X] ⧸ Ideal.span {f}) (R[X] ⧸ Ideal.span {f})) := by rfl

/-- `Polynomial.quotientTensorKaehlerEquiv f` maps `a ⊗ₜ D R R[X] p` to
`a * Ideal.Quotient.mk (Ideal.span {f}) p.derivative`. -/
@[simp, grind =] theorem quotientTensorKaehlerEquiv_tmul_D (f : R[X])
    (a : R[X] ⧸ Ideal.span {f}) (p : R[X]) :
    quotientTensorKaehlerEquiv f (a ⊗ₜ[R[X]] KaehlerDifferential.D R R[X] p) =
      a * Ideal.Quotient.mk (Ideal.span {f}) p.derivative := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [quotientTensorKaehlerEquiv, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, KaehlerDifferential.polynomialEquiv_D, AlgebraTensorModule.rid_tmul]
  change Ideal.Quotient.mk (Ideal.span {f}) (p.derivative * q) =
    Ideal.Quotient.mk (Ideal.span {f}) q * Ideal.Quotient.mk (Ideal.span {f}) p.derivative
  rw [map_mul, mul_comm]

/-- `(Polynomial.quotientTensorKaehlerEquiv f).symm` maps `a` to `a ⊗ₜ D R R[X] X`. -/
@[simp, grind =] theorem quotientTensorKaehlerEquiv_symm_apply (f : R[X])
    (a : R[X] ⧸ Ideal.span {f}) :
    (quotientTensorKaehlerEquiv f).symm a = a ⊗ₜ[R[X]] KaehlerDifferential.D R R[X] X := by
  apply (quotientTensorKaehlerEquiv f).injective
  rw [LinearEquiv.apply_symm_apply, quotientTensorKaehlerEquiv_tmul_D,
    derivative_X, map_one, mul_one]

/-- For `f ∈ nonZeroDivisors R[X]`, `(Ideal.span {f}).Cotangent` is canonically
`(R[X] ⧸ Ideal.span {f})`-linearly isomorphic to `R[X] ⧸ Ideal.span {f}` via `f * q ↦ q̅`. -/
def cotangentSpanSingletonEquivQuotient {f : R[X]} (hf : f ∈ nonZeroDivisors R[X]) :
    (Ideal.span {f}).Cotangent ≃ₗ[R[X] ⧸ Ideal.span {f}] (R[X] ⧸ Ideal.span {f}) :=
  (PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular
    (isRegular_iff_mem_nonZeroDivisors.mpr hf)).symm

/-- Explicit definition of `Polynomial.cotangentSpanSingletonEquivQuotient`. -/
theorem cotangentSpanSingletonEquivQuotient_def {f : R[X]} (hf : f ∈ nonZeroDivisors R[X]) :
    cotangentSpanSingletonEquivQuotient hf =
      (PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular
        (isRegular_iff_mem_nonZeroDivisors.mpr hf)).symm := by rfl

/-- `cotangentSpanSingletonEquivQuotient hf` sends the cotangent class of `f * q` to the residue
class of `q` modulo `f`. -/
@[simp, grind =] theorem cotangentSpanSingletonEquivQuotient_toCotangent_mul {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) (q : R[X]) :
    cotangentSpanSingletonEquivQuotient hf
        ((Ideal.span {f}).toCotangent
          ⟨f * q, Ideal.mul_mem_right q _ (Ideal.mem_span_singleton_self f)⟩) =
      Ideal.Quotient.mk (Ideal.span {f}) q :=
  PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular_symm_toCotangent
    (isRegular_iff_mem_nonZeroDivisors.mpr hf) q

/-- `(cotangentSpanSingletonEquivQuotient hf).symm` sends the residue class of `q` modulo `f` to
the cotangent class of `f * q`. -/
@[simp, grind =] theorem cotangentSpanSingletonEquivQuotient_symm_mk {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) (q : R[X]) :
    (cotangentSpanSingletonEquivQuotient hf).symm (Ideal.Quotient.mk (Ideal.span {f}) q) =
      (Ideal.span {f}).toCotangent
        ⟨f * q, Ideal.mul_mem_right q _ (Ideal.mem_span_singleton_self f)⟩ :=
  PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular_mk
    (isRegular_iff_mem_nonZeroDivisors.mpr hf) q

/-- Rank-one `(R[X] ⧸ Ideal.span {f})`-basis of `(Ideal.span {f}).Cotangent` on the class of `f`
whenever `f ∈ nonZeroDivisors R[X]`. -/
def cotangentSpanSingletonBasis {f : R[X]} (hf : f ∈ nonZeroDivisors R[X]) :
    Module.Basis Unit (R[X] ⧸ Ideal.span {f}) (Ideal.span {f}).Cotangent :=
  Module.Basis.ofRepr ((cotangentSpanSingletonEquivQuotient hf).trans
    (Finsupp.uniqueLinearEquiv (R[X] ⧸ Ideal.span {f}) (R[X] ⧸ Ideal.span {f}) ()).symm)

/-- The sole basis vector of `cotangentSpanSingletonBasis hf` is the cotangent class of `f`. -/
@[simp, grind =] theorem cotangentSpanSingletonBasis_apply {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) (u : Unit) :
    cotangentSpanSingletonBasis hf u =
      (Ideal.span {f}).toCotangent ⟨f, Ideal.mem_span_singleton_self f⟩ := by
  apply (cotangentSpanSingletonEquivQuotient hf).injective
  have h1 : (Ideal.span {f}).toCotangent ⟨f, Ideal.mem_span_singleton_self f⟩ =
      (Ideal.span {f}).toCotangent
        ⟨f * 1, Ideal.mul_mem_right 1 _ (Ideal.mem_span_singleton_self f)⟩ :=
    congrArg (Ideal.span {f}).toCotangent (Subtype.ext (mul_one f).symm)
  rw [h1, cotangentSpanSingletonEquivQuotient_toCotangent_mul, RingHom.map_one]
  cases u; simp [cotangentSpanSingletonBasis]

/-- Transporting `kerCotangentToTensor` across `Ideal.Cotangent.equivOfEq`,
`Polynomial.cotangentSpanSingletonEquivQuotient`, and `Polynomial.quotientTensorKaehlerEquiv` yields
`(R[X] ⧸ Ideal.span {f})`-linear right multiplication by the residue class of `f.derivative`. -/
theorem quotientTensorKaehlerEquiv_comp_kerCotangentToTensor_comp_symm {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) :
    (quotientTensorKaehlerEquiv f).toLinearMap ∘ₗ
        ((KaehlerDifferential.kerCotangentToTensor R R[X] (R[X] ⧸ Ideal.span {f}) ∘ₗ
            (Ideal.Cotangent.equivOfEq
              (RingHom.ker (algebraMap R[X] (R[X] ⧸ Ideal.span {f})))
              (Ideal.span {f}) Ideal.mk_ker).symm.toLinearMap).extendScalarsOfSurjective
          (Ideal.Quotient.mk_surjective (I := Ideal.span {f}))) ∘ₗ
        (cotangentSpanSingletonEquivQuotient hf).symm.toLinearMap =
      LinearMap.mulRight (R[X] ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f}) f.derivative) := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.extendScalarsOfSurjective_apply,
    LinearMap.mulRight_apply, cotangentSpanSingletonEquivQuotient_symm_mk,
    Ideal.Cotangent.equivOfEq_symm, Ideal.Cotangent.equivOfEq_toCotangent,
    KaehlerDifferential.kerCotangentToTensor_toCotangent]
  change quotientTensorKaehlerEquiv f (1 ⊗ₜ[R[X]] KaehlerDifferential.D R R[X] (f * q)) = _
  rw [quotientTensorKaehlerEquiv_tmul_D, one_mul, derivative_mul, map_add, map_mul, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), zero_mul, add_zero,
    mul_comm]
end KaehlerAndConormalAmbient

end Polynomial

namespace AdjoinRoot

section Conormal
variable {R : Type*} [CommRing R]

/-- Canonical `R`-linear isomorphism identifying `(R[X] ⧸ Ideal.span {f}) ⊗[R[X]] Ω[R[X]⁄R]` with
`AdjoinRoot f`, intertwining `(R[X] ⧸ Ideal.span {f})`-scalars with multiplication in
`AdjoinRoot f`. -/
def quotientTensorKaehlerEquiv (f : R[X]) :
    ((R[X] ⧸ Ideal.span {f}) ⊗[R[X]] Ω[R[X]⁄R]) ≃ₗ[R] AdjoinRoot f :=
  ((Polynomial.quotientTensorKaehlerEquiv f).restrictScalars R).trans
    (Polynomial.quotientSpanEquivAdjoinRoot f)

/-- Explicit definition of `AdjoinRoot.quotientTensorKaehlerEquiv`. -/
theorem quotientTensorKaehlerEquiv_def (f : R[X]) :
    quotientTensorKaehlerEquiv f =
      ((Polynomial.quotientTensorKaehlerEquiv f).restrictScalars R).trans
        (Polynomial.quotientSpanEquivAdjoinRoot f) := by rfl

/-- `AdjoinRoot.quotientTensorKaehlerEquiv f` maps `a ⊗ₜ D R R[X] p` to
`Polynomial.quotientSpanEquivAdjoinRoot f a * mk f p.derivative`. -/
@[simp, grind =] theorem quotientTensorKaehlerEquiv_tmul_D (f : R[X])
    (a : R[X] ⧸ Ideal.span {f}) (p : R[X]) :
    quotientTensorKaehlerEquiv f (a ⊗ₜ[R[X]] KaehlerDifferential.D R R[X] p) =
      Polynomial.quotientSpanEquivAdjoinRoot f a * mk f p.derivative := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [quotientTensorKaehlerEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Polynomial.quotientTensorKaehlerEquiv_tmul_D, ← map_mul,
    Polynomial.quotientSpanEquivAdjoinRoot_mk]

/-- Under `AdjoinRoot.quotientTensorKaehlerEquiv`, `1 ⊗ₜ D R R[X] p` maps to `mk f p.derivative`. -/
@[grind =] theorem quotientTensorKaehlerEquiv_one_tmul_D (f p : R[X]) :
    quotientTensorKaehlerEquiv f (1 ⊗ₜ[R[X]] KaehlerDifferential.D R R[X] p) =
      mk f p.derivative := by
  have h1 : (1 : R[X] ⧸ Ideal.span {f}) = Ideal.Quotient.mk (Ideal.span {f}) 1 := rfl
  rw [h1, quotientTensorKaehlerEquiv_tmul_D, Polynomial.quotientSpanEquivAdjoinRoot_mk,
    map_one, one_mul]

/-- `(AdjoinRoot.quotientTensorKaehlerEquiv f).symm` maps `mk f p` to
`Ideal.Quotient.mk (Ideal.span {f}) p ⊗ₜ D R R[X] X`. -/
@[simp, grind =] theorem quotientTensorKaehlerEquiv_symm_mk (f p : R[X]) :
    (quotientTensorKaehlerEquiv f).symm (mk f p) =
      Ideal.Quotient.mk (Ideal.span {f}) p ⊗ₜ[R[X]] KaehlerDifferential.D R R[X] X := by
  apply (quotientTensorKaehlerEquiv f).injective
  rw [LinearEquiv.apply_symm_apply, quotientTensorKaehlerEquiv_tmul_D,
    Polynomial.quotientSpanEquivAdjoinRoot_mk, derivative_X, map_one, mul_one]

/-- `AdjoinRoot.quotientTensorKaehlerEquiv` intertwines `(R[X] ⧸ Ideal.span {f})`-scalar
multiplication with multiplication in `AdjoinRoot f`. -/
@[simp, grind =] theorem quotientTensorKaehlerEquiv_mk_smul (f q : R[X])
    (x : (R[X] ⧸ Ideal.span {f}) ⊗[R[X]] Ω[R[X]⁄R]) :
    quotientTensorKaehlerEquiv f (Ideal.Quotient.mk (Ideal.span {f}) q • x) =
      mk f q * quotientTensorKaehlerEquiv f x := by
  change Polynomial.quotientSpanEquivAdjoinRoot f
    (Polynomial.quotientTensorKaehlerEquiv f (Ideal.Quotient.mk (Ideal.span {f}) q • x)) = _
  rw [map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul,
    Polynomial.quotientSpanEquivAdjoinRoot_smul]; rfl

/-- Inverse `AdjoinRoot f`-scalar compatibility for `AdjoinRoot.quotientTensorKaehlerEquiv`. -/
@[simp, grind =] theorem quotientTensorKaehlerEquiv_symm_mul (f q : R[X]) (a : AdjoinRoot f) :
    (quotientTensorKaehlerEquiv f).symm (mk f q * a) =
      Ideal.Quotient.mk (Ideal.span {f}) q • (quotientTensorKaehlerEquiv f).symm a := by
  apply (quotientTensorKaehlerEquiv f).injective
  rw [LinearEquiv.apply_symm_apply, quotientTensorKaehlerEquiv_mk_smul,
    LinearEquiv.apply_symm_apply]

/-- Under `AdjoinRoot.quotientTensorKaehlerEquiv`, `kerCotangentToTensor` sends the cotangent class
of `f * q` (`q : R[X]`) to `mk f q * mk f f.derivative`. -/
theorem quotientTensorKaehlerEquiv_kerCotangentToTensor_mul (f q : R[X]) :
    quotientTensorKaehlerEquiv f
        (KaehlerDifferential.kerCotangentToTensor R R[X] (R[X] ⧸ Ideal.span {f})
          ((RingHom.ker (algebraMap R[X] (R[X] ⧸ Ideal.span {f}))).toCotangent
            ⟨f * q, by rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
                       exact Ideal.mul_mem_right q _ (Ideal.mem_span_singleton_self f)⟩)) =
      mk f q * mk f f.derivative := by
  rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, quotientTensorKaehlerEquiv_one_tmul_D,
    derivative_mul, map_add, map_mul, map_mul, mk_self, zero_mul, add_zero, mul_comm]

/-- For `f ∈ nonZeroDivisors R[X]`, `(Ideal.span {f}).Cotangent` is `R`-linearly isomorphic to
`AdjoinRoot f` via `f * q ↦ mk f q`, intertwining `(R[X] ⧸ Ideal.span {f})`-scalars with
`AdjoinRoot f`-multiplication. -/
def cotangentSpanSingletonEquiv {f : R[X]} (hf : f ∈ nonZeroDivisors R[X]) :
    (Ideal.span {f}).Cotangent ≃ₗ[R] AdjoinRoot f :=
  (((Polynomial.cotangentSpanSingletonEquivQuotient hf).restrictScalars R[X]).restrictScalars
      R).trans (Polynomial.quotientSpanEquivAdjoinRoot f)

/-- Explicit definition of `AdjoinRoot.cotangentSpanSingletonEquiv`. -/
theorem cotangentSpanSingletonEquiv_def {f : R[X]} (hf : f ∈ nonZeroDivisors R[X]) :
    cotangentSpanSingletonEquiv hf =
      (((Polynomial.cotangentSpanSingletonEquivQuotient hf).restrictScalars R[X]).restrictScalars
          R).trans (Polynomial.quotientSpanEquivAdjoinRoot f) := by rfl

/-- `AdjoinRoot.cotangentSpanSingletonEquiv hf` sends the cotangent class of `f * q` to
`mk f q`. -/
@[simp, grind =] theorem cotangentSpanSingletonEquiv_toCotangent_mul {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) (q : R[X]) :
    cotangentSpanSingletonEquiv hf
        ((Ideal.span {f}).toCotangent
          ⟨f * q, Ideal.mul_mem_right q _ (Ideal.mem_span_singleton_self f)⟩) = mk f q := by
  simp [cotangentSpanSingletonEquiv]

/-- `(AdjoinRoot.cotangentSpanSingletonEquiv hf).symm` sends `mk f q` to the cotangent class of
`f * q`. -/
@[simp, grind =] theorem cotangentSpanSingletonEquiv_symm_mk {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) (q : R[X]) :
    (cotangentSpanSingletonEquiv hf).symm (mk f q) =
      (Ideal.span {f}).toCotangent
        ⟨f * q, Ideal.mul_mem_right q _ (Ideal.mem_span_singleton_self f)⟩ := by
  apply (cotangentSpanSingletonEquiv hf).injective
  rw [LinearEquiv.apply_symm_apply, cotangentSpanSingletonEquiv_toCotangent_mul]

/-- `AdjoinRoot.cotangentSpanSingletonEquiv` intertwines `(R[X] ⧸ Ideal.span {f})`-scalar
multiplication with multiplication in `AdjoinRoot f`. -/
@[simp, grind =] theorem cotangentSpanSingletonEquiv_mk_smul {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) (q : R[X]) (c : (Ideal.span {f}).Cotangent) :
    cotangentSpanSingletonEquiv hf (Ideal.Quotient.mk (Ideal.span {f}) q • c) =
      mk f q * cotangentSpanSingletonEquiv hf c := by
  change Polynomial.quotientSpanEquivAdjoinRoot f
    (Polynomial.cotangentSpanSingletonEquivQuotient hf (Ideal.Quotient.mk _ q • c)) = _
  rw [map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul,
    Polynomial.quotientSpanEquivAdjoinRoot_smul]; rfl

/-- Inverse `AdjoinRoot f`-scalar compatibility for `AdjoinRoot.cotangentSpanSingletonEquiv`. -/
@[simp, grind =] theorem cotangentSpanSingletonEquiv_symm_mul {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) (q : R[X]) (a : AdjoinRoot f) :
    (cotangentSpanSingletonEquiv hf).symm (mk f q * a) =
      Ideal.Quotient.mk (Ideal.span {f}) q • (cotangentSpanSingletonEquiv hf).symm a := by
  apply (cotangentSpanSingletonEquiv hf).injective
  rw [LinearEquiv.apply_symm_apply, cotangentSpanSingletonEquiv_mk_smul,
    LinearEquiv.apply_symm_apply]

/-- Transporting `kerCotangentToTensor` across `Ideal.Cotangent.equivOfEq`,
`AdjoinRoot.cotangentSpanSingletonEquiv`, and `AdjoinRoot.quotientTensorKaehlerEquiv` yields
multiplication by `mk f f.derivative` on `AdjoinRoot f`. -/
theorem quotientTensorKaehlerEquiv_kerCotangentToTensor_symm {f : R[X]}
    (hf : f ∈ nonZeroDivisors R[X]) (a : AdjoinRoot f) :
    quotientTensorKaehlerEquiv f
        (KaehlerDifferential.kerCotangentToTensor R R[X] (R[X] ⧸ Ideal.span {f})
          ((Ideal.Cotangent.equivOfEq
              (RingHom.ker (algebraMap R[X] (R[X] ⧸ Ideal.span {f})))
              (Ideal.span {f}) Ideal.mk_ker).symm
            ((cotangentSpanSingletonEquiv hf).symm a))) = a * mk f f.derivative := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  rw [cotangentSpanSingletonEquiv_symm_mk, Ideal.Cotangent.equivOfEq_symm,
    Ideal.Cotangent.equivOfEq_toCotangent]
  exact quotientTensorKaehlerEquiv_kerCotangentToTensor_mul f q

/-- Left-exactness criterion for a regular relator `f ∈ nonZeroDivisors R[X]`:
`kerCotangentToTensor R R[X] (R[X] ⧸ Ideal.span {f})` is injective iff `mk f f.derivative` is a
non-zero-divisor in `AdjoinRoot f`. -/
theorem kerCotangentToTensor_injective_iff {f : R[X]} (hf : f ∈ nonZeroDivisors R[X]) :
    Function.Injective (KaehlerDifferential.kerCotangentToTensor R R[X] (R[X] ⧸ Ideal.span {f})) ↔
      mk f f.derivative ∈ nonZeroDivisors (AdjoinRoot f) := by
  have hinj : Function.Injective
      (LinearMap.mulRight (R[X] ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f}) f.derivative)) ↔
      mk f f.derivative ∈ nonZeroDivisors (AdjoinRoot f) :=
    (injective_iff_map_eq_zero _).trans mem_nonZeroDivisors_iff_right.symm
  rw [← Polynomial.quotientTensorKaehlerEquiv_comp_kerCotangentToTensor_comp_symm hf,
    LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    (Polynomial.quotientTensorKaehlerEquiv f).injective.of_comp_iff,
    Function.Injective.of_comp_iff' _
      (Polynomial.cotangentSpanSingletonEquivQuotient hf).symm.bijective] at hinj
  change Function.Injective
      (KaehlerDifferential.kerCotangentToTensor R R[X] (R[X] ⧸ Ideal.span {f}) ∘
        (Ideal.Cotangent.equivOfEq _ (Ideal.span {f}) Ideal.mk_ker).symm) ↔ _ at hinj
  rwa [Function.Injective.of_comp_iff' _
    (Ideal.Cotangent.equivOfEq _ (Ideal.span {f}) Ideal.mk_ker).symm.bijective] at hinj

/-- Monic specialization of `AdjoinRoot.kerCotangentToTensor_injective_iff`. -/
theorem kerCotangentToTensor_injective_iff_of_monic {f : R[X]} (hf : f.Monic) :
    Function.Injective (KaehlerDifferential.kerCotangentToTensor R R[X] (R[X] ⧸ Ideal.span {f})) ↔
      mk f f.derivative ∈ nonZeroDivisors (AdjoinRoot f) :=
  kerCotangentToTensor_injective_iff hf.mem_nonZeroDivisors
end Conormal

/-! ### 4. Concrete separation witnesses over `ZMod 2` and `ℤ` -/

section Witnesses

private lemma derivative_X_sq_zmod_two : ((X ^ 2 : (ZMod 2)[X])).derivative = 0 := by
  rw [derivative_X_pow]
  have h2 : (C (2 : ZMod 2) : (ZMod 2)[X]) = 0 := by
    have : (2 : ZMod 2) = 0 := rfl; rw [this, map_zero]
  simpa using congrArg (· * (X : (ZMod 2)[X])) h2

/-- Over `ZMod 2`, `AdjoinRoot (X ^ 2)` is nontrivial (`1 ≠ 0`). -/
theorem nontrivial_adjoinRoot_X_sq_zmod_two :
    Nontrivial (AdjoinRoot (X ^ 2 : (ZMod 2)[X])) :=
  (nontrivial_iff_of_monic (monic_X_pow 2)).mpr (by simp)

/-- Over `ZMod 2`, `(Ideal.span {X ^ 2}).Cotangent` is nontrivial. -/
theorem nontrivial_cotangent_span_X_sq_zmod_two :
    Nontrivial (Ideal.span {(X ^ 2 : (ZMod 2)[X])}).Cotangent := by
  have := nontrivial_adjoinRoot_X_sq_zmod_two
  exact (cotangentSpanSingletonEquiv (monic_X_pow 2).mem_nonZeroDivisors).symm.injective.nontrivial

/-- Over `ZMod 2`, `(Ideal.span {X ^ 2}).Cotangent` has `ZMod 2`-dimension `2`. -/
theorem finrank_cotangent_span_X_sq_zmod_two :
    Module.finrank (ZMod 2) (Ideal.span ({X ^ 2} : Set (ZMod 2)[X])).Cotangent = 2 := by
  rw [(cotangentSpanSingletonEquiv (monic_X_pow 2).mem_nonZeroDivisors).finrank_eq,
    (powerBasis' (monic_X_pow 2)).finrank, powerBasis'_dim, natDegree_X_pow]

/-- Over `ZMod 2` for `f = X ^ 2`, `kerCotangentToTensor` vanishes since `(X ^ 2)' = 0`. -/
theorem kerCotangentToTensor_X_sq_zmod_two_eq_zero :
    KaehlerDifferential.kerCotangentToTensor (ZMod 2) (ZMod 2)[X]
        ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 2 : (ZMod 2)[X])}) = 0 := by
  ext z
  obtain ⟨⟨p, hp⟩, rfl⟩ := (RingHom.ker (algebraMap (ZMod 2)[X]
    ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 2 : (ZMod 2)[X])}))).toCotangent_surjective z
  rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, LinearMap.zero_apply]
  rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  apply (quotientTensorKaehlerEquiv (X ^ 2 : (ZMod 2)[X])).injective
  rw [map_zero, quotientTensorKaehlerEquiv_one_tmul_D, derivative_mul,
    derivative_X_sq_zmod_two, zero_mul, zero_add, map_mul, mk_self, zero_mul]

/-- Over `ZMod 2`, `X ^ 2` is monic with nontrivial conormal module, yet `kerCotangentToTensor` is
not injective. -/
theorem not_injective_kerCotangentToTensor_X_sq_zmod_two :
    ¬ Function.Injective
        (KaehlerDifferential.kerCotangentToTensor (ZMod 2) (ZMod 2)[X]
          ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 2 : (ZMod 2)[X])})) := by
  rw [kerCotangentToTensor_injective_iff_of_monic (monic_X_pow 2),
    derivative_X_sq_zmod_two, map_zero, mem_nonZeroDivisors_iff_right]
  push Not; have := nontrivial_adjoinRoot_X_sq_zmod_two; exact ⟨1, mul_zero 1, one_ne_zero⟩

/-- Over `ℤ`, `Ω[AdjoinRoot (X ^ 2 + 1)⁄ℤ]` is nontrivial (nonzero torsion). -/
theorem nontrivial_kaehlerDifferential_X_sq_add_one_int :
    Nontrivial Ω[AdjoinRoot (X ^ 2 + 1 : ℤ[X])⁄ℤ] := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  have hsep : (X ^ 2 + 1 : ℤ[X]).Separable :=
    ((formallyUnramified_kaehler_tfae (X ^ 2 + 1 : ℤ[X])).out 1 4).mp hsub
  exact int_X_sq_add_one_separation.choose_spec.2.2.1
    (Polynomial.separable_iff_isUnit_mk_derivative.mp hsep)

/-- Over `ℤ`, for the ramified monic polynomial `g = X ^ 2 + 1`, `kerCotangentToTensor` is injective
because `mk g (2 * X)` is a non-zero-divisor in `AdjoinRoot (X ^ 2 + 1)`. -/
theorem injective_kerCotangentToTensor_X_sq_add_one_int :
    Function.Injective
      (KaehlerDifferential.kerCotangentToTensor ℤ ℤ[X]
        (ℤ[X] ⧸ Ideal.span {(X ^ 2 + 1 : ℤ[X])})) :=
  (kerCotangentToTensor_injective_iff_of_monic monic_int_X_sq_add_one).mpr
    mem_nonZeroDivisors_mk_derivative_int_X_sq_add_one

end Witnesses

end AdjoinRoot

end
