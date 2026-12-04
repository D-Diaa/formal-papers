module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Existence
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.RingTheory.DifferentialOperator.Localization
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates

import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Coordinate-Free Bernstein–Sato Ideals and Functoriality

This module develops the coordinate-free Bernstein–Sato ideal and polynomial using
`DifferentialOperator.derivationMulSubalgebra` and `DifferentialOperator.evalBaseScalar`, proves
functoriality along formally étale morphisms, localization, algebra isomorphisms, and base change,
and establishes finite basic-open descent and scheme-level gluing over Noetherian base rings.

## Main declarations

- `DifferentialOperator.evalBaseScalar`, `DifferentialOperator.evalBaseScalar_eq_sum`,
  `DifferentialOperator.evalBaseScalar_map_smul`, `DifferentialOperator.map_evalBaseScalar`,
  `DifferentialOperator.evalBaseScalar_map_baseChange`: scalar evaluation API for operator
  polynomials.
- `DifferentialOperator.endSubalgebraEtaleAlgHom`,
  `DifferentialOperator.derivationMulSubalgebraEtaleAlgHom`,
  `DifferentialOperator.derivationMulSubalgebraEquiv`,
  `DifferentialOperator.derivationMulSubalgebraBaseChangeAlgHom`: formally étale lifting,
  isomorphism transport, and base change of `derivationMulSubalgebra`.
- `DifferentialOperator.bernsteinSatoIdeal`, `DifferentialOperator.bernsteinSatoPolynomial`:
  coordinate-free Bernstein–Sato ideal and monic polynomial over commutative algebras, with
  unit/zero boundary behavior, étale/localization/base-change functoriality, and finite
  basic-open descent (`DifferentialOperator.mem_bernsteinSatoIdeal_of_localizationAway`).
- `AlgebraicGeometry.Scheme.bernsteinSatoIdeal`,
  `AlgebraicGeometry.Scheme.bernsteinSatoPolynomial`,
  `AlgebraicGeometry.Scheme.bernsteinSatoIdeal_eq_of_isAffine`,
  `AlgebraicGeometry.Scheme.bernsteinSatoIdeal_eq_iInf_of_iSup_eq_top`:
  scheme-level Bernstein–Sato ideal and monic polynomial, affine compatibility, and open-cover
  intersection formula.
-/

public section

open scoped Polynomial TensorProduct
open CategoryTheory TauCeti

/-! ### 1. Operator polynomial scalar evaluation, étale lifting, and base change -/

namespace DifferentialOperator

section EvalBaseScalarAPI

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- Evaluation of an operator polynomial `P : (derivationMulSubalgebra K R)[X]` at a central base
scalar `c : K`, yielding `P.eval (algebraMap K (derivationMulSubalgebra K R) c)`. -/
noncomputable def evalBaseScalar (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    derivationMulSubalgebra K R :=
  P.eval (algebraMap K (derivationMulSubalgebra K R) c)

theorem evalBaseScalar_def (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalBaseScalar P c = P.eval (algebraMap K (derivationMulSubalgebra K R) c) := by rfl

theorem evalBaseScalar_eq_sum (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalBaseScalar P c = ∑ i ∈ P.support, c ^ i • P.coeff i := by
  rw [evalBaseScalar_def, Polynomial.eval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RingHom.id_apply, ← map_pow, ← Algebra.commutes (c ^ i), ← Algebra.smul_def]

@[simp, grind =]
theorem evalBaseScalar_zero (c : K) :
    evalBaseScalar (0 : (derivationMulSubalgebra K R)[X]) c = 0 := by
  simp [evalBaseScalar_def]

@[simp, grind =]
theorem evalBaseScalar_one (c : K) :
    evalBaseScalar (1 : (derivationMulSubalgebra K R)[X]) c = 1 := by
  simp [evalBaseScalar_def]

@[simp, grind =]
theorem evalBaseScalar_C (A : derivationMulSubalgebra K R) (c : K) :
    evalBaseScalar (Polynomial.C A) c = A := by
  simp [evalBaseScalar_def]

@[simp, grind =]
theorem evalBaseScalar_X (c : K) :
    evalBaseScalar (Polynomial.X : (derivationMulSubalgebra K R)[X]) c =
      algebraMap K (derivationMulSubalgebra K R) c := by
  simp [evalBaseScalar_def]

@[simp, grind =]
theorem evalBaseScalar_add (P Q : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalBaseScalar (P + Q) c = evalBaseScalar P c + evalBaseScalar Q c := by
  simp [evalBaseScalar_def]

@[simp, grind =]
theorem evalBaseScalar_mul (P Q : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalBaseScalar (P * Q) c = evalBaseScalar P c * evalBaseScalar Q c := by
  rw [evalBaseScalar_def, Polynomial.eval, Polynomial.eval₂_mul_noncomm]
  · rfl
  · intro k; exact (Algebra.commutes c (Q.coeff k)).symm

@[simp, grind =]
theorem evalBaseScalar_smul (k : K) (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalBaseScalar (k • P) c = k • evalBaseScalar P c := by
  rw [Algebra.smul_def, evalBaseScalar_mul]
  simp [Algebra.smul_def, evalBaseScalar_def]

@[grind =]
theorem evalBaseScalar_C_mul (A : derivationMulSubalgebra K R)
    (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalBaseScalar (Polynomial.C A * P) c = A * evalBaseScalar P c := by
  rw [evalBaseScalar_mul, evalBaseScalar_C]

theorem evalBaseScalar_map_smul (b : K[X]) (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalBaseScalar (Polynomial.map (algebraMap K (derivationMulSubalgebra K R)) b * P) c =
      b.eval c • evalBaseScalar P c := by
  have hb : Polynomial.eval₂ (algebraMap K (derivationMulSubalgebra K R))
      (algebraMap K (derivationMulSubalgebra K R) c) b =
      algebraMap K (derivationMulSubalgebra K R) (b.eval c) := by
    simp
  rw [evalBaseScalar_mul, evalBaseScalar_def, Polynomial.eval, Polynomial.eval₂_map,
    RingHom.id_comp, hb, ← Algebra.smul_def]

private noncomputable def evalBaseScalarRingHom (c : K) :
    (derivationMulSubalgebra K R)[X] →+* derivationMulSubalgebra K R where
  toFun P := evalBaseScalar P c
  map_one' := evalBaseScalar_one c
  map_mul' P Q := evalBaseScalar_mul P Q c
  map_zero' := evalBaseScalar_zero c
  map_add' P Q := evalBaseScalar_add P Q c

theorem map_evalBaseScalar_of_ringHom {F S : Type*} [CommRing F] [CommRing S] [Algebra F S]
    (φ : derivationMulSubalgebra K R →+* derivationMulSubalgebra F S) (σ : K →+* F)
    (hσ : ∀ c : K, φ (algebraMap K (derivationMulSubalgebra K R) c) =
      algebraMap F (derivationMulSubalgebra F S) (σ c))
    (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    φ (evalBaseScalar P c) = evalBaseScalar (Polynomial.map φ P) (σ c) := by
  rw [evalBaseScalar_def, evalBaseScalar_def, Polynomial.eval, Polynomial.eval,
    Polynomial.eval₂_map, RingHom.id_comp, Polynomial.hom_eval₂, RingHom.comp_id, hσ]

theorem map_evalBaseScalar {S : Type*} [CommRing S] [Algebra K S]
    (φ : derivationMulSubalgebra K R →ₐ[K] derivationMulSubalgebra K S)
    (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    φ (evalBaseScalar P c) = evalBaseScalar (Polynomial.map φ.toRingHom P) c :=
  map_evalBaseScalar_of_ringHom φ.toRingHom (RingHom.id K) (fun k ↦ φ.commutes k) P c

end EvalBaseScalarAPI

section EtaleLift

variable (K R S : Type*) [CommRing K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [Algebra.FormallyEtale R S]

/-- Canonical `K`-algebra homomorphism `endSubalgebra K R →ₐ[K] endSubalgebra K S` lifting
finite-order differential operators along a formally étale `R`-algebra `S`. -/
noncomputable def endSubalgebraEtaleAlgHom :
    endSubalgebra K R →ₐ[K] endSubalgebra K S where
  toFun P :=
    let hP := (mem_endSubalgebra_iff K R).mp P.2
    let D := liftEndOfFormallyEtale S ⟨(P : Module.End K R), hP.choose_spec⟩
    ⟨(D : Module.End K S), (mem_endSubalgebra_iff K S).mpr ⟨hP.choose, D.2⟩⟩
  map_one' := by
    let h1 := (mem_endSubalgebra_iff K R).mp (1 : endSubalgebra K R).2
    have h1S : ((1 : endSubalgebra K S) : Module.End K S) ∈
        differentialOperators K S S S h1.choose :=
      differentialOperators_mono (Nat.zero_le _)
        (LinearMap.id : S →ₗ[S] S).restrictScalars_mem_differentialOperators_zero
    refine Subtype.ext <| ext_of_formallyUnramified (A := R) (m := h1.choose)
      (liftEndOfFormallyEtale S ⟨_, h1.choose_spec⟩).2 h1S fun a ↦ by
        change (liftEndOfFormallyEtale S ⟨_, h1.choose_spec⟩ : S →ₗ[K] S)
          (algebraMap R S a) = algebraMap R S a
        rw [liftEndOfFormallyEtale_algebraMap]; rfl
  map_mul' P Q := by
    let hP := (mem_endSubalgebra_iff K R).mp P.2
    let hQ := (mem_endSubalgebra_iff K R).mp Q.2
    let hPQ := (mem_endSubalgebra_iff K R).mp (P * Q).2
    refine Subtype.ext <| ext_of_formallyUnramified (A := R)
      (m := max hPQ.choose (hP.choose + hQ.choose))
      (differentialOperators_mono (le_max_left _ _)
        (liftEndOfFormallyEtale S ⟨_, hPQ.choose_spec⟩).2)
      (differentialOperators_mono (le_max_right _ _)
        (comp_mem_differentialOperators (liftEndOfFormallyEtale S ⟨_, hP.choose_spec⟩).2
          (liftEndOfFormallyEtale S ⟨_, hQ.choose_spec⟩).2)) fun a ↦ by
        change (liftEndOfFormallyEtale S ⟨_, hPQ.choose_spec⟩ : S →ₗ[K] S) (algebraMap R S a) =
          (liftEndOfFormallyEtale S ⟨_, hP.choose_spec⟩ : S →ₗ[K] S)
            ((liftEndOfFormallyEtale S ⟨_, hQ.choose_spec⟩ : S →ₗ[K] S) (algebraMap R S a))
        simp only [liftEndOfFormallyEtale_algebraMap]; rfl
  map_zero' := by
    let h0 := (mem_endSubalgebra_iff K R).mp (0 : endSubalgebra K R).2
    exact Subtype.ext <| ext_of_formallyUnramified (A := R) (m := h0.choose)
      (liftEndOfFormallyEtale S ⟨_, h0.choose_spec⟩).2 (zero_mem _) fun a ↦ by simp
  map_add' P Q := by
    let hP := (mem_endSubalgebra_iff K R).mp P.2
    let hQ := (mem_endSubalgebra_iff K R).mp Q.2
    let hPQ := (mem_endSubalgebra_iff K R).mp (P + Q).2
    refine Subtype.ext <| ext_of_formallyUnramified (A := R)
      (m := max hPQ.choose (max hP.choose hQ.choose))
      (differentialOperators_mono (le_max_left _ _)
        (liftEndOfFormallyEtale S ⟨_, hPQ.choose_spec⟩).2)
      (differentialOperators_mono (le_max_right _ _)
        (add_mem (differentialOperators_mono (le_max_left _ _)
            (liftEndOfFormallyEtale S ⟨_, hP.choose_spec⟩).2)
          (differentialOperators_mono (le_max_right _ _)
            (liftEndOfFormallyEtale S ⟨_, hQ.choose_spec⟩).2))) fun a ↦ by
        change (liftEndOfFormallyEtale S ⟨_, hPQ.choose_spec⟩ : S →ₗ[K] S) (algebraMap R S a) =
          (liftEndOfFormallyEtale S ⟨_, hP.choose_spec⟩ : S →ₗ[K] S) (algebraMap R S a) +
            (liftEndOfFormallyEtale S ⟨_, hQ.choose_spec⟩ : S →ₗ[K] S) (algebraMap R S a)
        simp only [liftEndOfFormallyEtale_algebraMap]; simp
  commutes' k := by
    let hk := (mem_endSubalgebra_iff K R).mp (algebraMap K (endSubalgebra K R) k).2
    have halg : (algebraMap K (endSubalgebra K S) k : Module.End K S) ∈
        differentialOperators K S S S hk.choose :=
      differentialOperators_mono (Nat.zero_le _)
        (Algebra.Filtration.algebraMap_mem_zero (TauCeti.differentialOperators K S S S) k)
    refine Subtype.ext <| ext_of_formallyUnramified (A := R) (m := hk.choose)
      (liftEndOfFormallyEtale S ⟨_, hk.choose_spec⟩).2 halg fun a ↦ by
        change (liftEndOfFormallyEtale S ⟨_, hk.choose_spec⟩ : S →ₗ[K] S) (algebraMap R S a) =
          (algebraMap K (endSubalgebra K S) k : Module.End K S) (algebraMap R S a)
        rw [liftEndOfFormallyEtale_algebraMap]
        change algebraMap R S (k • a) = k • algebraMap R S a
        exact map_smul (IsScalarTower.toAlgHom K R S) k a

variable {K R S}

theorem endSubalgebraEtaleAlgHom_def (P : endSubalgebra K R) :
    let hP := (mem_endSubalgebra_iff K R).mp P.2
    let D := liftEndOfFormallyEtale S ⟨(P : Module.End K R), hP.choose_spec⟩
    endSubalgebraEtaleAlgHom K R S P =
      ⟨(D : Module.End K S), (mem_endSubalgebra_iff K S).mpr ⟨hP.choose, D.2⟩⟩ := by rfl

@[simp, grind =]
theorem endSubalgebraEtaleAlgHom_algebraMap (P : endSubalgebra K R) (a : R) :
    (endSubalgebraEtaleAlgHom K R S P : Module.End K S) (algebraMap R S a) =
      algebraMap R S ((P : Module.End K R) a) :=
  liftEndOfFormallyEtale_algebraMap (B := S) _ a

private lemma eq_endSubalgebraEtaleAlgHom (P : endSubalgebra K R) {Q : endSubalgebra K S}
    (h : ∀ a : R, (Q : Module.End K S) (algebraMap R S a) =
      algebraMap R S ((P : Module.End K R) a)) :
    Q = endSubalgebraEtaleAlgHom K R S P := by
  obtain ⟨m₁, hm₁⟩ := (mem_endSubalgebra_iff K S).mp Q.2
  obtain ⟨m₂, hm₂⟩ := (mem_endSubalgebra_iff K S).mp (endSubalgebraEtaleAlgHom K R S P).2
  exact Subtype.ext <| ext_of_formallyUnramified (A := R) (m := max m₁ m₂)
    (differentialOperators_mono (le_max_left m₁ m₂) hm₁)
    (differentialOperators_mono (le_max_right m₁ m₂) hm₂) fun a ↦ by
      rw [h a, endSubalgebraEtaleAlgHom_algebraMap]

@[simp, grind =]
theorem endSubalgebraEtaleAlgHom_lsmulEndSubalgebraAlgHom (a : R) :
    endSubalgebraEtaleAlgHom K R S (lsmulEndSubalgebraAlgHom K R a) =
      lsmulEndSubalgebraAlgHom K S (algebraMap R S a) :=
  (eq_endSubalgebraEtaleAlgHom (lsmulEndSubalgebraAlgHom K R a) fun x ↦ by
    simp [map_mul]).symm

theorem endSubalgebraEtaleAlgHom_derivation (D : Derivation K R R) :
    endSubalgebraEtaleAlgHom K R S ⟨(D : Module.End K R), derivation_mem_endSubalgebra D⟩ =
      ⟨((Derivation.restrictOfFormallyEtaleEquiv K R S S).symm
          ((Algebra.linearMap R S).compDer D) : Module.End K S),
        derivation_mem_endSubalgebra _⟩ := by
  refine (eq_endSubalgebraEtaleAlgHom _ fun a ↦ ?_).symm
  simp only [Derivation.restrictOfFormallyEtaleEquiv_symm_apply, Derivation.coeFn_coe,
    Derivation.extendOfFormallyEtale_algebraMap, Derivation.coe_comp]
  rfl

theorem endSubalgebraEtaleAlgHom_mem_derivationMulSubalgebra (P : derivationMulSubalgebra K R) :
    (endSubalgebraEtaleAlgHom K R S
        (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra K R) P) :
      Module.End K S) ∈ derivationMulSubalgebra K S := by
  let f : endSubalgebra K R →ₐ[K] Module.End K S :=
    (endSubalgebra K S).val.comp (endSubalgebraEtaleAlgHom K R S)
  let T : Subalgebra K (Module.End K R) :=
    ((derivationMulSubalgebra K S).comap f).map (endSubalgebra K R).val
  have hle : derivationMulSubalgebra K R ≤ T := by
    rw [derivationMulSubalgebra_def, Algebra.adjoin_le_iff]
    rintro Q (⟨a, rfl⟩ | ⟨D, rfl⟩)
    · refine ⟨lsmulEndSubalgebraAlgHom K R a, ?_, coe_lsmulEndSubalgebraAlgHom_apply a⟩
      change f (lsmulEndSubalgebraAlgHom K R a) ∈ derivationMulSubalgebra K S
      simp only [f, AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
        endSubalgebraEtaleAlgHom_lsmulEndSubalgebraAlgHom, coe_lsmulEndSubalgebraAlgHom_apply]
      exact lsmul_mem_derivationMulSubalgebra (algebraMap R S a)
    · refine ⟨⟨(D : Module.End K R), derivation_mem_endSubalgebra D⟩, ?_, rfl⟩
      change f ⟨(D : Module.End K R), derivation_mem_endSubalgebra D⟩ ∈ derivationMulSubalgebra K S
      simp only [f, AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
        endSubalgebraEtaleAlgHom_derivation]
      exact derivation_mem_derivationMulSubalgebra _
  obtain ⟨Q, hQ, hQeq⟩ := hle P.2
  exact (Subtype.ext hQeq : Q = Subalgebra.inclusion _ P) ▸ hQ

variable (K R S) in
/-- Canonical `K`-algebra homomorphism `derivationMulSubalgebra K R →ₐ[K]
derivationMulSubalgebra K S` along a formally étale `R`-algebra `S`. -/
noncomputable def derivationMulSubalgebraEtaleAlgHom :
    derivationMulSubalgebra K R →ₐ[K] derivationMulSubalgebra K S :=
  ((endSubalgebra K S).val.comp
    ((endSubalgebraEtaleAlgHom K R S).comp
      (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra K R)))).codRestrict
    (derivationMulSubalgebra K S)
    endSubalgebraEtaleAlgHom_mem_derivationMulSubalgebra

theorem derivationMulSubalgebraEtaleAlgHom_def :
    derivationMulSubalgebraEtaleAlgHom K R S =
      ((endSubalgebra K S).val.comp
        ((endSubalgebraEtaleAlgHom K R S).comp
          (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra K R)))).codRestrict
        (derivationMulSubalgebra K S)
        endSubalgebraEtaleAlgHom_mem_derivationMulSubalgebra := by rfl

@[simp, grind =]
theorem coe_derivationMulSubalgebraEtaleAlgHom_apply (P : derivationMulSubalgebra K R) :
    (derivationMulSubalgebraEtaleAlgHom K R S P : Module.End K S) =
      (endSubalgebraEtaleAlgHom K R S
        (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra K R) P) :
        Module.End K S) := by rfl

@[grind =]
theorem derivationMulSubalgebraEtaleAlgHom_algebraMap (P : derivationMulSubalgebra K R) (a : R) :
    (derivationMulSubalgebraEtaleAlgHom K R S P : Module.End K S) (algebraMap R S a) =
      algebraMap R S ((P : Module.End K R) a) := by
  rw [coe_derivationMulSubalgebraEtaleAlgHom_apply, endSubalgebraEtaleAlgHom_algebraMap]; rfl

@[simp, grind =]
theorem derivationMulSubalgebraEtaleAlgHom_lsmulAlgHom (a : R) :
    derivationMulSubalgebraEtaleAlgHom K R S (lsmulAlgHom K R a) =
      lsmulAlgHom K S (algebraMap R S a) := by
  refine Subtype.ext ?_
  have hinc : Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra K R)
      (lsmulAlgHom K R a) = lsmulEndSubalgebraAlgHom K R a :=
    DFunLike.congr_fun (inclusion_comp_lsmulAlgHom K R) a
  rw [coe_derivationMulSubalgebraEtaleAlgHom_apply, hinc,
    endSubalgebraEtaleAlgHom_lsmulEndSubalgebraAlgHom,
    coe_lsmulEndSubalgebraAlgHom_apply, coe_lsmulAlgHom_apply]

theorem derivationMulSubalgebraEtaleAlgHom_derivation (D : Derivation K R R) :
    derivationMulSubalgebraEtaleAlgHom K R S
        ⟨(D : Module.End K R), derivation_mem_derivationMulSubalgebra D⟩ =
      ⟨((Derivation.restrictOfFormallyEtaleEquiv K R S S).symm
          ((Algebra.linearMap R S).compDer D) : Module.End K S),
        derivation_mem_derivationMulSubalgebra _⟩ := by
  refine Subtype.ext ?_
  rw [coe_derivationMulSubalgebraEtaleAlgHom_apply]
  change (endSubalgebraEtaleAlgHom K R S
    ⟨(D : Module.End K R), derivation_mem_endSubalgebra D⟩ : Module.End K S) = _
  rw [endSubalgebraEtaleAlgHom_derivation]

end EtaleLift

section EquivAndBaseChange

private def conjDerivation {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (D : Derivation K R R) :
    Derivation K S S where
  toLinearMap := e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply, smul_eq_mul, smul_eq_mul]

private def conjEndAlgEquiv {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) :
    Module.End K R ≃ₐ[K] Module.End K S :=
  { e.toLinearEquiv.conjRingEquiv with
    commutes' := fun c ↦ by ext x; simp }

private lemma conjEndAlgEquiv_mem {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (P : derivationMulSubalgebra K R) :
    conjEndAlgEquiv e (P : Module.End K R) ∈ derivationMulSubalgebra K S := by
  let T : Subalgebra K (Module.End K R) :=
    (derivationMulSubalgebra K S).comap (conjEndAlgEquiv e).toAlgHom
  have hle : derivationMulSubalgebra K R ≤ T := by
    rw [derivationMulSubalgebra_def, Algebra.adjoin_le_iff]
    rintro Q (⟨a, rfl⟩ | ⟨D, rfl⟩)
    · have hl : conjEndAlgEquiv e (Algebra.lsmul K K R a) = Algebra.lsmul K K S (e a) := by
        ext y; simp [conjEndAlgEquiv]
      change conjEndAlgEquiv e (Algebra.lsmul K K R a) ∈ derivationMulSubalgebra K S
      rw [hl]; exact lsmul_mem_derivationMulSubalgebra (e a)
    · have hd : conjEndAlgEquiv e (D : Module.End K R) =
          (conjDerivation e D : Module.End K S) := by ext y; rfl
      change conjEndAlgEquiv e (D : Module.End K R) ∈ derivationMulSubalgebra K S
      rw [hd]; exact derivation_mem_derivationMulSubalgebra _
  exact hle P.2

/-- Transport of `derivationMulSubalgebra` along a `K`-algebra equivalence `e : R ≃ₐ[K] S`. -/
def derivationMulSubalgebraEquiv {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) :
    derivationMulSubalgebra K R ≃ₐ[K] derivationMulSubalgebra K S :=
  AlgEquiv.ofAlgHom
    ((conjEndAlgEquiv e).toAlgHom.comp (derivationMulSubalgebra K R).val |>.codRestrict
      (derivationMulSubalgebra K S) (conjEndAlgEquiv_mem e))
    ((conjEndAlgEquiv e.symm).toAlgHom.comp (derivationMulSubalgebra K S).val |>.codRestrict
      (derivationMulSubalgebra K R) (conjEndAlgEquiv_mem e.symm))
    (AlgHom.ext fun Q ↦ Subtype.ext <| by ext y; simp [conjEndAlgEquiv])
    (AlgHom.ext fun P ↦ Subtype.ext <| by ext x; simp [conjEndAlgEquiv])

@[simp, grind =]
theorem derivationMulSubalgebraEquiv_apply {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (P : derivationMulSubalgebra K R) (x : R) :
    (derivationMulSubalgebraEquiv e P : Module.End K S) (e x) = e ((P : Module.End K R) x) := by
  change e ((P : Module.End K R) (e.symm (e x))) = _; simp

private noncomputable def baseChangeDerivation {K F R : Type*} [CommRing K] [CommRing F]
    [CommRing R] [Algebra K F] [Algebra K R] (D : Derivation K R R) :
    Derivation F (F ⊗[K] R) (F ⊗[K] R) where
  toLinearMap := D.toLinearMap.baseChange F
  map_one_eq_zero' := by
    change D.toLinearMap.baseChange F (1 ⊗ₜ[K] 1) = 0
    rw [LinearMap.baseChange_tmul, Derivation.coeFn_coe, D.map_one_eq_zero, TensorProduct.tmul_zero]
  leibniz' x y := by
    induction x using TensorProduct.inductionOn with
    | tmul a r =>
      induction y using TensorProduct.inductionOn with
      | tmul b s =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
          Derivation.coeFn_coe, D.leibniz, smul_eq_mul, TensorProduct.tmul_add, mul_comm b a]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [mul_add, map_add, smul_add, add_smul, hy₁, hy₂]; abel
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, map_add, smul_add, add_smul, hx₁, hx₂]; abel

/-- Canonical `K`-algebra homomorphism
`derivationMulSubalgebra K R →ₐ[K] derivationMulSubalgebra F (F ⊗[K] R)` induced by scalar base
change along `K →+* F`. -/
noncomputable def derivationMulSubalgebraBaseChangeAlgHom (K F R : Type*) [CommRing K]
    [CommRing F] [CommRing R] [Algebra K F] [Algebra K R] :
    derivationMulSubalgebra K R →ₐ[K] derivationMulSubalgebra F (F ⊗[K] R) :=
  let φ : Module.End K R →ₐ[K] Module.End F (F ⊗[K] R) := Module.End.baseChangeHom K F R
  have hmem : ∀ P : derivationMulSubalgebra K R,
      φ (P : Module.End K R) ∈ derivationMulSubalgebra F (F ⊗[K] R) := by
    intro P
    have hle : Subalgebra.map φ (derivationMulSubalgebra K R) ≤
        (derivationMulSubalgebra F (F ⊗[K] R)).restrictScalars K := by
      rw [derivationMulSubalgebra_def, Subalgebra.map_le, Algebra.adjoin_le_iff]
      have hbc : ∀ f : Module.End K R, φ f = f.baseChange F :=
        fun f ↦ LinearMap.baseChangeHom_apply K F R R f
      rintro Q (⟨a, rfl⟩ | ⟨D, rfl⟩)
      · have hl : φ (Algebra.lsmul K K R a) =
            Algebra.lsmul F F (F ⊗[K] R) ((1 : F) ⊗ₜ[K] a) := by
          rw [hbc]
          refine LinearMap.ext fun z ↦ ?_
          induction z using TensorProduct.inductionOn with
          | tmul b r =>
            rw [LinearMap.baseChange_tmul, Algebra.lsmul_apply, Algebra.lsmul_apply,
              smul_eq_mul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          | add x y hx hy => simp [map_add, hx, hy]
        change φ (Algebra.lsmul K K R a) ∈ derivationMulSubalgebra F (F ⊗[K] R)
        rw [hl]
        exact lsmul_mem_derivationMulSubalgebra ((1 : F) ⊗ₜ[K] a)
      · change φ (D : Module.End K R) ∈ derivationMulSubalgebra F (F ⊗[K] R)
        have hd : φ (D : Module.End K R) =
            (baseChangeDerivation (K := K) (F := F) (R := R) D :
              Module.End F (F ⊗[K] R)) := by
          rw [hbc]; rfl
        rw [hd]
        exact derivation_mem_derivationMulSubalgebra
          (baseChangeDerivation (K := K) (F := F) (R := R) D)
    exact hle ⟨P.1, P.2, rfl⟩
  { toFun := fun P ↦ ⟨φ P.1, hmem P⟩
    map_one' := Subtype.ext (map_one φ)
    map_mul' := fun P Q ↦ Subtype.ext (map_mul φ P.1 Q.1)
    map_zero' := Subtype.ext (map_zero φ)
    map_add' := fun P Q ↦ Subtype.ext (map_add φ P.1 Q.1)
    commutes' := fun k ↦ Subtype.ext (φ.commutes k) }

@[simp, grind =]
theorem coe_derivationMulSubalgebraBaseChangeAlgHom_apply {K F R : Type*} [CommRing K]
    [CommRing F] [CommRing R] [Algebra K F] [Algebra K R] (P : derivationMulSubalgebra K R) :
    (derivationMulSubalgebraBaseChangeAlgHom K F R P : Module.End F (F ⊗[K] R)) =
      (P : Module.End K R).baseChange F :=
  LinearMap.baseChangeHom_apply K F R R P.1

theorem evalBaseScalar_map_baseChange {K F R : Type*} [CommRing K] [CommRing F] [CommRing R]
    [Algebra K F] [Algebra K R] (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalBaseScalar (Polynomial.map (derivationMulSubalgebraBaseChangeAlgHom K F R).toRingHom P)
        (algebraMap K F c) =
      derivationMulSubalgebraBaseChangeAlgHom K F R (evalBaseScalar P c) :=
  (map_evalBaseScalar_of_ringHom (derivationMulSubalgebraBaseChangeAlgHom K F R).toRingHom
    (algebraMap K F) (fun k ↦ by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      refine Subtype.ext <| LinearMap.ext fun z ↦ ?_
      simp [Algebra.algebraMap_eq_smul_one, smul_assoc]) P c).symm

end EquivAndBaseChange

/-! ### 2. Coordinate-free Bernstein–Sato ideal, localization, and basic-open descent -/

section CoordinateFreeBernsteinSato

/-- The coordinate-free Bernstein–Sato ideal `ℐ_f ⊆ K[X]` of `f : R` with respect to the
derivation–multiplication algebra `derivationMulSubalgebra K R`. -/
noncomputable def bernsteinSatoIdeal (K R : Type*) [CommRing K] [CommRing R] [Algebra K R]
    (f : R) : Ideal K[X] where
  carrier := { b : K[X] | ∃ P : (derivationMulSubalgebra K R)[X],
    ∀ m : ℕ, (evalBaseScalar P (m : K) : Module.End K R) (f ^ (m + 1)) =
      b.eval (m : K) • f ^ m }
  add_mem' := by
    rintro b₁ b₂ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩
    refine ⟨P₁ + P₂, fun m ↦ ?_⟩
    rw [evalBaseScalar_add, Subalgebra.coe_add, LinearMap.add_apply, h₁ m, h₂ m,
      Polynomial.eval_add, add_smul]
  zero_mem' := ⟨0, fun m ↦ by simp⟩
  smul_mem' q b := by
    rintro ⟨P, hP⟩
    refine ⟨Polynomial.map (algebraMap K (derivationMulSubalgebra K R)) q * P, fun m ↦ ?_⟩
    rw [evalBaseScalar_map_smul, Subalgebra.coe_smul, LinearMap.smul_apply, hP m,
      smul_eq_mul, Polynomial.eval_mul, mul_smul]

theorem bernsteinSatoIdeal_def (K R : Type*) [CommRing K] [CommRing R] [Algebra K R] (f : R) :
    (bernsteinSatoIdeal K R f : Set K[X]) =
      { b : K[X] | ∃ P : (derivationMulSubalgebra K R)[X],
        ∀ m : ℕ, (evalBaseScalar P (m : K) : Module.End K R) (f ^ (m + 1)) =
          b.eval (m : K) • f ^ m } := by rfl

@[grind =]
theorem mem_bernsteinSatoIdeal_iff {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    {f : R} {b : K[X]} :
    b ∈ bernsteinSatoIdeal K R f ↔
      ∃ P : (derivationMulSubalgebra K R)[X],
        ∀ m : ℕ, (evalBaseScalar P (m : K) : Module.End K R) (f ^ (m + 1)) =
          b.eval (m : K) • f ^ m :=
  Iff.rfl

/-- For a unit `f : R`, `bernsteinSatoIdeal K R f = ⊤`, witnessed by multiplication by `f⁻¹`. -/
theorem bernsteinSatoIdeal_eq_top_of_isUnit {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    {f : R} (hf : IsUnit f) : bernsteinSatoIdeal K R f = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_bernsteinSatoIdeal_iff]
  obtain ⟨u, rfl⟩ := hf
  refine ⟨Polynomial.C (lsmulAlgHom K R (↑u⁻¹ : R)), fun m ↦ ?_⟩
  rw [evalBaseScalar_C, lsmulAlgHom_apply_apply, Polynomial.eval_one, one_smul, pow_succ',
    ← mul_assoc, Units.inv_mul, one_mul]

/-- At `f = 0` over a field `K` and nontrivial `K`-algebra `R`, `bernsteinSatoIdeal K R 0` equals
`Ideal.span {Polynomial.X}` because `0^(0+1) = 0` while `0^0 = 1`. -/
theorem bernsteinSatoIdeal_zero (K R : Type*) [Field K] [CommRing R] [Algebra K R] [Nontrivial R] :
    bernsteinSatoIdeal K R 0 = Ideal.span {Polynomial.X} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · intro b hb
    rcases mem_bernsteinSatoIdeal_iff.mp hb with ⟨P, hP⟩
    have h0 := hP 0
    rw [zero_add, pow_one, map_zero, pow_zero, Nat.cast_zero] at h0
    have hroot : b.eval 0 = 0 := by
      by_contra hne
      have h1 : (1 : R) = 0 := by
        calc (1 : R) = algebraMap K R (b.eval 0)⁻¹ * (b.eval 0 • (1 : R)) := by
              rw [Algebra.smul_def, mul_one, ← map_mul, inv_mul_cancel₀ hne, map_one]
          _ = 0 := by rw [← h0, mul_zero]
      exact one_ne_zero h1
    simpa using Ideal.mem_span_singleton.mpr (Polynomial.dvd_iff_isRoot.mpr hroot)
  · refine mem_bernsteinSatoIdeal_iff.mpr ⟨0, fun m ↦ ?_⟩
    rcases m with _ | m <;> simp

/-- The monic generator `b_f(s) ∈ K[X]` of `bernsteinSatoIdeal K R f` (or `0` when the ideal is
`⊥`). -/
noncomputable def bernsteinSatoPolynomial (K R : Type*) [Field K] [CommRing R] [Algebra K R]
    (f : R) : K[X] :=
  let g := Submodule.IsPrincipal.generator (bernsteinSatoIdeal K R f)
  g * Polynomial.C g.leadingCoeff⁻¹

theorem bernsteinSatoPolynomial_def (K R : Type*) [Field K] [CommRing R] [Algebra K R] (f : R) :
    bernsteinSatoPolynomial K R f =
      let g := Submodule.IsPrincipal.generator (bernsteinSatoIdeal K R f)
      g * Polynomial.C g.leadingCoeff⁻¹ := by rfl

theorem monic_bernsteinSatoPolynomial {K R : Type*} [Field K] [CommRing R] [Algebra K R] {f : R}
    (hne : bernsteinSatoIdeal K R f ≠ ⊥) : (bernsteinSatoPolynomial K R f).Monic := by
  rw [bernsteinSatoPolynomial_def]
  refine Polynomial.monic_mul_leadingCoeff_inv fun h0 ↦ hne ?_
  have hg := Submodule.IsPrincipal.span_singleton_generator (bernsteinSatoIdeal K R f)
  rw [h0, Submodule.span_zero_singleton] at hg
  exact hg.symm

theorem span_bernsteinSatoPolynomial (K R : Type*) [Field K] [CommRing R] [Algebra K R] (f : R) :
    Ideal.span {bernsteinSatoPolynomial K R f} = bernsteinSatoIdeal K R f := by
  let g := Submodule.IsPrincipal.generator (bernsteinSatoIdeal K R f)
  have hspan : Ideal.span {g} = bernsteinSatoIdeal K R f :=
    Submodule.IsPrincipal.span_singleton_generator (bernsteinSatoIdeal K R f)
  by_cases hbot : bernsteinSatoIdeal K R f = ⊥
  · have hg : g = 0 := Ideal.span_singleton_eq_bot.mp (hspan.trans hbot)
    change Ideal.span {g * Polynomial.C g.leadingCoeff⁻¹} = bernsteinSatoIdeal K R f
    rw [hg, zero_mul, Ideal.span_singleton_eq_bot.mpr rfl, hbot]
  · have hg_ne : g ≠ 0 :=
      fun h0 ↦ hbot (hspan.symm.trans (by rw [h0, Ideal.span_singleton_eq_bot]))
    have hunit : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
      (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))).map Polynomial.C
    exact bernsteinSatoPolynomial_def K R f ▸
      (Ideal.span_singleton_mul_right_unit hunit g).trans hspan

theorem bernsteinSatoPolynomial_mem_bernsteinSatoIdeal (K R : Type*) [Field K] [CommRing R]
    [Algebra K R] (f : R) : bernsteinSatoPolynomial K R f ∈ bernsteinSatoIdeal K R f := by
  rw [← span_bernsteinSatoPolynomial]; exact Ideal.mem_span_singleton_self _

theorem bernsteinSatoPolynomial_dvd_iff {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {f : R} {b : K[X]} :
    bernsteinSatoPolynomial K R f ∣ b ↔ b ∈ bernsteinSatoIdeal K R f := by
  rw [← Ideal.mem_span_singleton, span_bernsteinSatoPolynomial]

theorem eq_bernsteinSatoPolynomial_of_monic_of_span {K R : Type*} [Field K] [CommRing R]
    [Algebra K R] {f : R} {q : K[X]} (hq_monic : q.Monic)
    (hq_span : Ideal.span {q} = bernsteinSatoIdeal K R f) :
    q = bernsteinSatoPolynomial K R f := by
  have hne : bernsteinSatoIdeal K R f ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.span_singleton_eq_bot] at hq_span
    exact hq_monic.ne_zero hq_span
  exact Polynomial.eq_of_monic_of_associated hq_monic (monic_bernsteinSatoPolynomial hne)
    (Ideal.span_singleton_eq_span_singleton.mp
      (hq_span.trans (span_bernsteinSatoPolynomial K R f).symm))

theorem bernsteinSatoPolynomial_eq_top_unit {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {f : R} (hf : IsUnit f) : bernsteinSatoPolynomial K R f = 1 :=
  (eq_bernsteinSatoPolynomial_of_monic_of_span Polynomial.monic_one
    (Ideal.span_singleton_one.trans (bernsteinSatoIdeal_eq_top_of_isUnit hf).symm)).symm

theorem bernsteinSatoPolynomial_zero (K R : Type*) [Field K] [CommRing R] [Algebra K R]
    [Nontrivial R] : bernsteinSatoPolynomial K R 0 = Polynomial.X :=
  (eq_bernsteinSatoPolynomial_of_monic_of_span Polynomial.monic_X
    (bernsteinSatoIdeal_zero K R).symm).symm

/-- Formally étale functoriality: `bernsteinSatoIdeal K R f ≤ bernsteinSatoIdeal K S
(algebraMap R S f)` whenever `S` is formally étale over `R`. -/
theorem bernsteinSatoIdeal_le_of_formallyEtale {K R S : Type*} [CommRing K] [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FormallyEtale R S] (f : R) :
    bernsteinSatoIdeal K R f ≤ bernsteinSatoIdeal K S (algebraMap R S f) := by
  rintro b ⟨P, hP⟩
  refine ⟨Polynomial.map (derivationMulSubalgebraEtaleAlgHom K R S).toRingHom P, fun m ↦ ?_⟩
  rw [← map_evalBaseScalar (derivationMulSubalgebraEtaleAlgHom K R S) P (m : K),
    ← map_pow (algebraMap R S), derivationMulSubalgebraEtaleAlgHom_algebraMap, hP m]
  exact (map_smul (IsScalarTower.toAlgHom K R S) (b.eval (m : K)) (f ^ m)).trans
    (by rw [map_pow, IsScalarTower.toAlgHom_apply])

/-- Localization compatibility: `bernsteinSatoIdeal K R f ≤ bernsteinSatoIdeal K
(Localization.Away r) (algebraMap R _ f)`. -/
theorem bernsteinSatoIdeal_le_localizationAway {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (r f : R) :
    bernsteinSatoIdeal K R f ≤
      bernsteinSatoIdeal K (Localization.Away r) (algebraMap R (Localization.Away r) f) :=
  let _ : Algebra.FormallyEtale R (Localization.Away r) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  bernsteinSatoIdeal_le_of_formallyEtale f

theorem bernsteinSatoIdeal_algEquiv {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (f : R) :
    bernsteinSatoIdeal K S (e f) = bernsteinSatoIdeal K R f := by
  refine le_antisymm ?_ ?_ <;> rintro b ⟨P, hP⟩
  · refine ⟨Polynomial.map (derivationMulSubalgebraEquiv e.symm).toAlgHom.toRingHom P, fun m ↦ ?_⟩
    have hf : f ^ (m + 1) = e.symm ((e f) ^ (m + 1)) := by
      rw [← map_pow, e.symm_apply_apply]
    rw [← map_evalBaseScalar (derivationMulSubalgebraEquiv e.symm).toAlgHom P (m : K), hf]
    change ((derivationMulSubalgebraEquiv e.symm) (evalBaseScalar P (m : K)) :
      Module.End K R) (e.symm ((e f) ^ (m + 1))) = _
    rw [derivationMulSubalgebraEquiv_apply, hP m, map_smul, map_pow, e.symm_apply_apply]
  · refine ⟨Polynomial.map (derivationMulSubalgebraEquiv e).toAlgHom.toRingHom P, fun m ↦ ?_⟩
    rw [← map_evalBaseScalar (derivationMulSubalgebraEquiv e).toAlgHom P (m : K), ← map_pow e]
    change ((derivationMulSubalgebraEquiv e) (evalBaseScalar P (m : K)) :
      Module.End K S) (e (f ^ (m + 1))) = _
    rw [derivationMulSubalgebraEquiv_apply, hP m, map_smul, map_pow]

theorem bernsteinSatoPolynomial_algEquiv {K R S : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (f : R) :
    bernsteinSatoPolynomial K S (e f) = bernsteinSatoPolynomial K R f := by
  by_cases hbot : bernsteinSatoIdeal K R f = ⊥
  · have hbotS : bernsteinSatoIdeal K S (e f) = ⊥ := (bernsteinSatoIdeal_algEquiv e f).trans hbot
    let gR := Submodule.IsPrincipal.generator (bernsteinSatoIdeal K R f)
    let gS := Submodule.IsPrincipal.generator (bernsteinSatoIdeal K S (e f))
    have hgR : gR = 0 := Ideal.span_singleton_eq_bot.mp
      ((Submodule.IsPrincipal.span_singleton_generator _).trans hbot)
    have hgS : gS = 0 := Ideal.span_singleton_eq_bot.mp
      ((Submodule.IsPrincipal.span_singleton_generator _).trans hbotS)
    change gS * Polynomial.C gS.leadingCoeff⁻¹ = gR * Polynomial.C gR.leadingCoeff⁻¹
    rw [hgR, hgS]
  · have hneS : bernsteinSatoIdeal K S (e f) ≠ ⊥ := by rwa [bernsteinSatoIdeal_algEquiv]
    exact eq_bernsteinSatoPolynomial_of_monic_of_span (monic_bernsteinSatoPolynomial hneS)
      ((span_bernsteinSatoPolynomial K S (e f)).trans (bernsteinSatoIdeal_algEquiv e f))

theorem map_mem_bernsteinSatoIdeal_baseChange {K F R : Type*} [CommRing K] [CommRing F]
    [CommRing R] [Algebra K F] [Algebra K R] {f : R} {b : K[X]}
    (hb : b ∈ bernsteinSatoIdeal K R f) :
    Polynomial.map (algebraMap K F) b ∈ bernsteinSatoIdeal F (F ⊗[K] R) (1 ⊗ₜ[K] f) := by
  rcases mem_bernsteinSatoIdeal_iff.mp hb with ⟨P, hP⟩
  refine mem_bernsteinSatoIdeal_iff.mpr
    ⟨Polynomial.map (derivationMulSubalgebraBaseChangeAlgHom K F R).toRingHom P, fun m ↦ ?_⟩
  have hcast : (m : F) = algebraMap K F (m : K) := by simp
  have heval : (Polynomial.map (algebraMap K F) b).eval (algebraMap K F (m : K)) =
      algebraMap K F (b.eval (m : K)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [hcast, evalBaseScalar_map_baseChange, coe_derivationMulSubalgebraBaseChangeAlgHom_apply,
    Algebra.TensorProduct.tmul_pow, one_pow, LinearMap.baseChange_tmul, hP m,
    Algebra.TensorProduct.tmul_pow, one_pow, heval,
    ← TensorProduct.smul_tmul (R := K) (R' := K), Algebra.smul_def (A := F), mul_one,
    Algebra.smul_def (R := F) (A := F ⊗[K] R), Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self (R := F), RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

end CoordinateFreeBernsteinSato

section BasicOpenDescent

private lemma clear_derivation_denom {K R : Type*} [CommRing K] [IsNoetherianRing K] [CommRing R]
    [Algebra K R] [Algebra.FiniteType K R] (r : R)
    (D : Derivation K (Localization.Away r) (Localization.Away r)) :
    ∃ (N : ℕ) (D₀ : Derivation K R R),
      ∀ a : R, algebraMap R (Localization.Away r) (D₀ a) =
        algebraMap R (Localization.Away r) (r ^ N) * D (algebraMap R (Localization.Away r) a) := by
  classical
  set L := Localization.Away r
  set ι : R →+* L := algebraMap R L
  obtain ⟨n, π, hπ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := K) (S := R)).mp
    inferInstance
  have hgen : ∀ i : Fin n, ∃ (z : R) (k : ℕ),
      ι (r ^ k) * D (ι (π (MvPolynomial.X i))) = ι z := fun i ↦ by
    obtain ⟨⟨z, s⟩, hz⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers r) (D (ι (π (MvPolynomial.X i))))
    obtain ⟨k, hk⟩ := s.2
    have hs_eq : (s : R) = r ^ k := hk.symm
    refine ⟨z, k, ?_⟩
    rw [← hz, ← hs_eq]
    exact IsLocalization.mk'_spec' L z s
  choose z k hk using hgen
  let k₀ : ℕ := Finset.univ.sup k
  let u : Fin n → R := fun i ↦ r ^ (k₀ - k i) * z i
  let _ : Algebra (MvPolynomial (Fin n) K) R := π.toRingHom.toAlgebra
  have _ : IsScalarTower K (MvPolynomial (Fin n) K) R :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
  let Δ : Derivation K (MvPolynomial (Fin n) K) R := MvPolynomial.mkDerivation K u
  have hΔ_apply : ∀ p : MvPolynomial (Fin n) K,
      ι (Δ p) = ι (r ^ k₀) * D (ι (π p)) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change ι (Δ (algebraMap K _ c)) = ι (r ^ k₀) * D (ι (π (algebraMap K _ c)))
      rw [Δ.map_algebraMap, map_zero, π.commutes,
        ← IsScalarTower.algebraMap_apply K R L, D.map_algebraMap, mul_zero]
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add, map_add, map_add, mul_add]
    | mul_X p i ih =>
      have hXi : ι (Δ (MvPolynomial.X i)) = ι (r ^ k₀) * D (ι (π (MvPolynomial.X i))) := by
        have hki : k i ≤ k₀ := Finset.le_sup (Finset.mem_univ i)
        rw [MvPolynomial.mkDerivation_X]
        dsimp only [u]
        rw [map_mul, ← hk i, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hki]
      rw [Δ.leibniz, Algebra.smul_def, Algebra.smul_def]
      change ι (π p * Δ (MvPolynomial.X i) + π (MvPolynomial.X i) * Δ p) = _
      rw [map_add, map_mul, map_mul, ih, hXi, map_mul, map_mul, D.leibniz, smul_eq_mul,
        smul_eq_mul]
      ring
  have _ : IsNoetherianRing (MvPolynomial (Fin n) K) := MvPolynomial.isNoetherianRing
  obtain ⟨g, hg⟩ := IsNoetherian.noetherian (RingHom.ker π.toRingHom)
  have hker_g : ∀ q : MvPolynomial (Fin n) K, ∃ m : ℕ,
      q ∈ (g : Set (MvPolynomial (Fin n) K)) → r ^ m * Δ q = 0 := fun q ↦ by
    by_cases hq : q ∈ (g : Set (MvPolynomial (Fin n) K))
    · have hπq : π q = 0 := by
        change q ∈ RingHom.ker π.toRingHom
        rw [← hg]; exact Ideal.subset_span hq
      have hι0 : ι (Δ q) = ι 0 := by
        rw [hΔ_apply q, hπq, map_zero, map_zero, mul_zero]
      obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (x := r) hι0
      exact ⟨m, fun _ ↦ by simpa using hm⟩
    · exact ⟨0, fun h ↦ absurd h hq⟩
  choose m hm using hker_g
  let m₀ : ℕ := g.sup m
  have hker : ∀ q ∈ RingHom.ker π.toRingHom, r ^ m₀ * Δ q = 0 := by
    intro q hq
    rw [← hg] at hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      rw [show m₀ = (m₀ - m q) + m q from (Nat.sub_add_cancel (Finset.le_sup hq)).symm,
        pow_add, mul_assoc, hm q hq, mul_zero]
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add, mul_add, ihx, ihy, add_zero]
    | smul a x hx ihx =>
      have hπx : π x = 0 := by change x ∈ RingHom.ker π.toRingHom; rw [← hg]; exact hx
      change r ^ m₀ * Δ (a * x) = 0
      rw [Δ.leibniz, Algebra.smul_def, Algebra.smul_def]
      change r ^ m₀ * (π a * Δ x + π x * Δ a) = 0
      rw [hπx, zero_mul, add_zero, mul_left_comm, ihx, mul_zero]
  let sec : R → MvPolynomial (Fin n) K := Function.surjInv hπ
  have hsec : ∀ a : R, π (sec a) = a := Function.surjInv_eq hπ
  have hwell : ∀ a : R, ∀ p : MvPolynomial (Fin n) K, π p = a →
      r ^ m₀ * Δ p = r ^ m₀ * Δ (sec a) := fun a p hp ↦ by
    have h0 := hker (p - sec a) (by change π (p - sec a) = 0; rw [map_sub, hp, hsec a, sub_self])
    rw [map_sub, mul_sub, sub_eq_zero] at h0; exact h0
  let D₀ : Derivation K R R :=
    { toFun := fun a ↦ r ^ m₀ * Δ (sec a)
      map_add' := fun a b ↦ by
        rw [← hwell (a + b) (sec a + sec b) (by rw [map_add, hsec, hsec]), map_add, mul_add]
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, ← hwell (c • a) (c • sec a) (by rw [map_smul, hsec]),
          Δ.map_smul, mul_smul_comm]
      map_one_eq_zero' := by
        change r ^ m₀ * Δ (sec 1) = 0
        rw [← hwell 1 1 (map_one π), Δ.map_one_eq_zero, mul_zero]
      leibniz' := fun a b ↦ by
        change r ^ m₀ * Δ (sec (a * b)) = a • (r ^ m₀ * Δ (sec b)) + b • (r ^ m₀ * Δ (sec a))
        rw [← hwell (a * b) (sec a * sec b) (by rw [map_mul, hsec, hsec]), Δ.leibniz,
          Algebra.smul_def, Algebra.smul_def]
        change r ^ m₀ * (π (sec a) * Δ (sec b) + π (sec b) * Δ (sec a)) = _
        rw [hsec a, hsec b, mul_add, smul_eq_mul, smul_eq_mul]; ring }
  refine ⟨m₀ + k₀, D₀, fun a ↦ ?_⟩
  change ι (r ^ m₀ * Δ (sec a)) = ι (r ^ (m₀ + k₀)) * D (ι a)
  rw [map_mul, hΔ_apply (sec a), hsec a, pow_add, map_mul, mul_assoc]

private lemma clear_derivationMulSubalgebra_denom {K R : Type*} [CommRing K] [IsNoetherianRing K]
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R] (r : R)
    (Q : derivationMulSubalgebra K (Localization.Away r)) :
    ∀ k : ℕ, ∃ (N : ℕ) (P₀ : derivationMulSubalgebra K R),
      lsmulAlgHom K (Localization.Away r) (algebraMap R (Localization.Away r) (r ^ N)) *
        (Q * lsmulAlgHom K (Localization.Away r) (IsLocalization.Away.invSelf r ^ k)) =
      derivationMulSubalgebraLocalizationAlgHom K R (Localization.Away r)
        (Submonoid.powers r) P₀ := by
  classical
  set L := Localization.Away r
  set ι : R →+* L := algebraMap R L
  set inv_r : L := IsLocalization.Away.invSelf r
  set Φ := derivationMulSubalgebraLocalizationAlgHom K R L (Submonoid.powers r)
  have hmul_inv : ∀ m : ℕ, ι (r ^ m) * inv_r ^ m = 1 := fun m ↦ by
    rw [map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  have hQ : (Q : Module.End K L) ∈ Algebra.adjoin K
      (Set.range (fun a : L ↦ Algebra.lsmul K K L a) ∪
        Set.range (fun D : Derivation K L L ↦ (D : Module.End K L))) := by
    simpa [derivationMulSubalgebra_def] using Q.2
  have hmain : ∀ E ∈ Algebra.adjoin K
      (Set.range (fun a : L ↦ Algebra.lsmul K K L a) ∪
        Set.range (fun D : Derivation K L L ↦ (D : Module.End K L))),
      (hE : E ∈ derivationMulSubalgebra K L) → ∀ k : ℕ,
        ∃ (N : ℕ) (P₀ : derivationMulSubalgebra K R),
        lsmulAlgHom K L (ι (r ^ N)) * (⟨E, hE⟩ * lsmulAlgHom K L (inv_r ^ k)) = Φ P₀ := by
    intro E hE_adj
    induction hE_adj using Algebra.adjoin_induction with
    | mem E hE =>
      intro hE_mem k
      rcases hE with ⟨u, hEu⟩ | ⟨D, hED⟩
      · obtain ⟨⟨z, s⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) u
        obtain ⟨m, hm⟩ := s.2
        have hs_eq : (s : R) = r ^ m := hm.symm
        have hzu : ι (r ^ m) * u = ι z := by
          rw [← hs_eq, ← hz]; exact IsLocalization.mk'_spec' L z s
        have hEq : (⟨E, hE_mem⟩ : derivationMulSubalgebra K L) = lsmulAlgHom K L u :=
          Subtype.ext (hEu.symm.trans (coe_lsmulAlgHom_apply u).symm)
        refine ⟨m + k, lsmulAlgHom K R z, Subtype.ext <| LinearMap.ext fun y ↦ ?_⟩
        rw [hEq, ← map_mul, ← map_mul, derivationMulSubalgebraLocalizationAlgHom_lsmulAlgHom,
          lsmulAlgHom_apply_apply, lsmulAlgHom_apply_apply, pow_add, map_mul]
        calc ι (r ^ m) * ι (r ^ k) * (u * inv_r ^ k) * y
            = (ι (r ^ m) * u) * (ι (r ^ k) * inv_r ^ k) * y := by ring
          _ = ι z * y := by rw [hzu, hmul_inv k, mul_one]
      · obtain ⟨N₀, D₀, hD₀⟩ := clear_derivation_denom r D
        let P₀ : derivationMulSubalgebra K R :=
          lsmulAlgHom K R (r ^ k) *
            ⟨(D₀ : Module.End K R), derivation_mem_derivationMulSubalgebra D₀⟩ -
            lsmulAlgHom K R (D₀ (r ^ k))
        refine ⟨N₀ + 2 * k, P₀, ?_⟩
        have hΦ_apply : ∀ a : R,
            (Φ P₀ : Module.End K L) (ι a) = ι (r ^ k * D₀ a - D₀ (r ^ k) * a) := fun a ↦ by
          rw [derivationMulSubalgebraLocalizationAlgHom_algebraMap]
          simp only [P₀, Subalgebra.coe_sub, Subalgebra.coe_mul, LinearMap.sub_apply,
            mul_apply_eq_comp, lsmulAlgHom_apply_apply, Derivation.coeFn_coe]
          rfl
        have hD_inv : ι (r ^ (N₀ + 2 * k)) * D (inv_r ^ k) = -ι (D₀ (r ^ k)) := by
          have h1 : D (ι (r ^ k) * inv_r ^ k) = 0 := by rw [hmul_inv k, D.map_one_eq_zero]
          rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h1
          have hlhs : ι (r ^ (N₀ + 2 * k)) * D (inv_r ^ k) +
              ι (r ^ N₀) * D (ι (r ^ k)) = 0 := by
            calc ι (r ^ (N₀ + 2 * k)) * D (inv_r ^ k) + ι (r ^ N₀) * D (ι (r ^ k))
                = ι (r ^ (N₀ + k)) * (ι (r ^ k) * D (inv_r ^ k)) +
                    ι (r ^ N₀) * (ι (r ^ k) * inv_r ^ k) * D (ι (r ^ k)) := by
                  rw [show N₀ + 2 * k = (N₀ + k) + k by omega, pow_add, map_mul, mul_assoc,
                    hmul_inv k, mul_one]
              _ = ι (r ^ (N₀ + k)) * (ι (r ^ k) * D (inv_r ^ k) + inv_r ^ k * D (ι (r ^ k))) := by
                  rw [pow_add, map_mul]; ring
              _ = 0 := by rw [h1, mul_zero]
          rw [← hD₀ (r ^ k)] at hlhs
          exact eq_neg_of_add_eq_zero_left hlhs
        let Q_lhs : derivationMulSubalgebra K L := lsmulAlgHom K L (ι (r ^ (N₀ + 2 * k))) *
          ((⟨E, hE_mem⟩ : derivationMulSubalgebra K L) * lsmulAlgHom K L (inv_r ^ k))
        have hEqEnd :
            Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra K L) Q_lhs =
            Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra K L) (Φ P₀) := by
          refine eq_of_mem_endSubalgebra (Submonoid.powers r) fun a ↦ ?_
          dsimp only [Q_lhs]
          simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul, mul_apply_eq_comp,
            lsmulAlgHom_apply_apply]
          change ι (r ^ (N₀ + 2 * k)) * E (inv_r ^ k * ι a) = (Φ P₀ : Module.End K L) (ι a)
          rw [← hED, Derivation.coeFn_coe, D.leibniz, smul_eq_mul, smul_eq_mul, mul_add, hΦ_apply a]
          have hterm1 : ι (r ^ (N₀ + 2 * k)) * (inv_r ^ k * D (ι a)) = ι (r ^ k * D₀ a) := by
            rw [show N₀ + 2 * k = (N₀ + k) + k by omega, pow_add, map_mul, pow_add, map_mul]
            calc ((ι (r ^ N₀) * ι (r ^ k)) * ι (r ^ k)) * (inv_r ^ k * D (ι a))
                = ι (r ^ k) * (ι (r ^ k) * inv_r ^ k) * (ι (r ^ N₀) * D (ι a)) := by ring
              _ = ι (r ^ k * D₀ a) := by rw [hmul_inv k, mul_one, ← hD₀ a, ← map_mul]
          have hterm2 : ι (r ^ (N₀ + 2 * k)) * (ι a * D (inv_r ^ k)) = -ι (D₀ (r ^ k) * a) := by
            rw [mul_left_comm, hD_inv, mul_neg, map_mul, mul_comm]
          rw [hterm1, hterm2, map_sub, sub_eq_add_neg]
        exact Subtype.ext <| congrArg (fun x : endSubalgebra K L ↦ (x : Module.End K L)) hEqEnd
    | algebraMap c =>
      intro hE_mem k
      have hEq : (⟨algebraMap K (Module.End K L) c, hE_mem⟩ : derivationMulSubalgebra K L) =
          algebraMap K _ c := rfl
      refine ⟨k, algebraMap K (derivationMulSubalgebra K R) c,
        Subtype.ext <| LinearMap.ext fun y ↦ ?_⟩
      rw [hEq, AlgHom.commutes, Algebra.commutes c _, ← mul_assoc, ← map_mul,
        hmul_inv k, map_one, one_mul]
    | add E₁ E₂ hE₁ hE₂ ih₁ ih₂ =>
      intro _ k
      have h1 : E₁ ∈ derivationMulSubalgebra K L := (derivationMulSubalgebra_def K L).symm ▸ hE₁
      have h2 : E₂ ∈ derivationMulSubalgebra K L := (derivationMulSubalgebra_def K L).symm ▸ hE₂
      obtain ⟨N₁, P₁, hP₁⟩ := ih₁ h1 k
      obtain ⟨N₂, P₂, hP₂⟩ := ih₂ h2 k
      refine ⟨max N₁ N₂, lsmulAlgHom K R (r ^ (max N₁ N₂ - N₁)) * P₁ +
        lsmulAlgHom K R (r ^ (max N₁ N₂ - N₂)) * P₂, ?_⟩
      have hL₁ : lsmulAlgHom K L (ι (r ^ (max N₁ N₂ - N₁))) *
          (lsmulAlgHom K L (ι (r ^ N₁)) * (⟨E₁, h1⟩ * lsmulAlgHom K L (inv_r ^ k))) =
          lsmulAlgHom K L (ι (r ^ max N₁ N₂)) * (⟨E₁, h1⟩ * lsmulAlgHom K L (inv_r ^ k)) := by
        rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_add, Nat.sub_add_cancel (le_max_left N₁ N₂)]
      have hL₂ : lsmulAlgHom K L (ι (r ^ (max N₁ N₂ - N₂))) *
          (lsmulAlgHom K L (ι (r ^ N₂)) * (⟨E₂, h2⟩ * lsmulAlgHom K L (inv_r ^ k))) =
          lsmulAlgHom K L (ι (r ^ max N₁ N₂)) * (⟨E₂, h2⟩ * lsmulAlgHom K L (inv_r ^ k)) := by
        rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_add, Nat.sub_add_cancel (le_max_right N₁ N₂)]
      change lsmulAlgHom K L (ι (r ^ max N₁ N₂)) *
          ((⟨E₁, h1⟩ + ⟨E₂, h2⟩) * lsmulAlgHom K L (inv_r ^ k)) = _
      rw [add_mul, mul_add, ← hL₁, ← hL₂, hP₁, hP₂, map_add, map_mul, map_mul,
        derivationMulSubalgebraLocalizationAlgHom_lsmulAlgHom,
        derivationMulSubalgebraLocalizationAlgHom_lsmulAlgHom, map_pow, map_pow]
    | mul E₁ E₂ hE₁ hE₂ ih₁ ih₂ =>
      intro _ k
      have h1 : E₁ ∈ derivationMulSubalgebra K L := (derivationMulSubalgebra_def K L).symm ▸ hE₁
      have h2 : E₂ ∈ derivationMulSubalgebra K L := (derivationMulSubalgebra_def K L).symm ▸ hE₂
      obtain ⟨N₂, P₂, hP₂⟩ := ih₂ h2 k
      obtain ⟨N₁, P₁, hP₁⟩ := ih₁ h1 N₂
      refine ⟨N₁, P₁ * P₂, ?_⟩
      have hcancel : lsmulAlgHom K L (inv_r ^ N₂) * lsmulAlgHom K L (ι (r ^ N₂)) = 1 := by
        rw [← map_mul, mul_comm, hmul_inv N₂, map_one]
      calc lsmulAlgHom K L (ι (r ^ N₁)) *
            ((⟨E₁, h1⟩ * ⟨E₂, h2⟩) * lsmulAlgHom K L (inv_r ^ k))
          = lsmulAlgHom K L (ι (r ^ N₁)) *
              (⟨E₁, h1⟩ * (1 * (⟨E₂, h2⟩ * lsmulAlgHom K L (inv_r ^ k)))) := by
            rw [one_mul, mul_assoc]
        _ = (lsmulAlgHom K L (ι (r ^ N₁)) * (⟨E₁, h1⟩ * lsmulAlgHom K L (inv_r ^ N₂))) *
              (lsmulAlgHom K L (ι (r ^ N₂)) * (⟨E₂, h2⟩ * lsmulAlgHom K L (inv_r ^ k))) := by
            rw [← hcancel]; simp only [mul_assoc]
        _ = Φ (P₁ * P₂) := by rw [hP₁, hP₂, map_mul]
  exact hmain Q.1 hQ Q.2

/-- **Finite basic-open descent** for `DifferentialOperator.bernsteinSatoIdeal`: if `K` is a
Noetherian ring, `R` is of finite type over `K`, `Ideal.span (s : Set R) = ⊤`, and
`b ∈ bernsteinSatoIdeal K (Localization.Away r) (algebraMap R _ f)` for every `r ∈ s`, then
`b ∈ bernsteinSatoIdeal K R f`. -/
theorem mem_bernsteinSatoIdeal_of_localizationAway {K R : Type*} [CommRing K] [IsNoetherianRing K]
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R] (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤) (f : R) (b : K[X])
    (hb : ∀ r ∈ s,
      b ∈ bernsteinSatoIdeal K (Localization.Away r) (algebraMap R (Localization.Away r) f)) :
    b ∈ bernsteinSatoIdeal K R f := by
  classical
  have hlocal : ∀ r ∈ s, ∃ (N_r : ℕ) (P_r : (derivationMulSubalgebra K R)[X]),
      ∀ m : ℕ, (evalBaseScalar P_r (m : K) : Module.End K R) (f ^ (m + 1)) =
        b.eval (m : K) • (r ^ N_r * f ^ m) := by
    intro r hr
    obtain ⟨P, hP⟩ := mem_bernsteinSatoIdeal_iff.mp (hb r hr)
    set L := Localization.Away r
    set ι : R →+* L := algebraMap R L
    set Φ := derivationMulSubalgebraLocalizationAlgHom K R L (Submonoid.powers r)
    have hcoeff : ∀ i : ℕ, ∃ (N : ℕ) (Q : derivationMulSubalgebra K R),
        lsmulAlgHom K L (ι (r ^ N)) * P.coeff i = Φ Q := fun i ↦ by
      simpa using clear_derivationMulSubalgebra_denom r (P.coeff i) 0
    choose N_i Q_i hQ_i using hcoeff
    let N₁ : ℕ := P.support.sup N_i
    let Q₀ : (derivationMulSubalgebra K R)[X] :=
      ∑ i ∈ P.support, Polynomial.monomial i (lsmulAlgHom K R (r ^ (N₁ - N_i i)) * Q_i i)
    have hQ₀ : Polynomial.C (lsmulAlgHom K L (ι (r ^ N₁))) * P =
        Polynomial.map Φ.toRingHom Q₀ := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
      dsimp only [Q₀]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      change _ = Φ.toRingHom ((Polynomial.lcoeff _ i) (∑ i ∈ P.support, _))
      rw [map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      by_cases hi : i ∈ P.support
      · have hle : N_i i ≤ N₁ := Finset.le_sup hi
        simp only [hi, ↓reduceIte]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
          derivationMulSubalgebraLocalizationAlgHom_lsmulAlgHom, ← hQ_i i, ← mul_assoc, ← map_mul,
          ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
      · simp [hi, Polynomial.notMem_support_iff.mp hi]
    have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
    let I : ℕ →o Ideal R :=
      ⟨fun k ↦ { carrier := { x : R | r ^ k * x = 0 }
                 zero_mem' := mul_zero _
                 add_mem' := fun hx hy ↦ by
                   change r ^ k * _ = 0; rw [mul_add]; exact add_eq_zero_iff_eq_neg.mpr (by
                     change r ^ k * _ = 0 at hx hy; rw [hx, hy, neg_zero])
                 smul_mem' := fun c x hx ↦ by
                   change r ^ k * (c * x) = 0; rw [mul_left_comm, hx, mul_zero] },
       fun k₁ k₂ hkl x hx ↦ by
         change r ^ k₂ * x = 0
         calc r ^ k₂ * x = r ^ (k₂ - k₁) * (r ^ k₁ * x) := by
               rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkl]
           _ = 0 := by rw [hx, mul_zero]⟩
    obtain ⟨N₂, hN₂⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
    refine ⟨N₂ + N₁, Polynomial.C (lsmulAlgHom K R (r ^ N₂)) * Q₀, fun m ↦ ?_⟩
    have hev := congrArg
      (fun T ↦ (evalBaseScalar T (m : K) : Module.End K L) (ι (f ^ (m + 1)))) hQ₀
    rw [evalBaseScalar_C_mul, ← map_evalBaseScalar Φ Q₀ (m : K), Subalgebra.coe_mul,
      mul_apply_eq_comp, lsmulAlgHom_apply_apply,
      derivationMulSubalgebraLocalizationAlgHom_algebraMap] at hev
    have hm_rhs : (evalBaseScalar P (m : K) : Module.End K L) (ι (f ^ (m + 1))) =
        ι (b.eval (m : K) • f ^ m) := by
      rw [map_pow, hP m, ← IsScalarTower.toAlgHom_apply K R L, ← map_pow, ← map_smul,
        IsScalarTower.toAlgHom_apply]
    rw [hm_rhs, ← map_mul] at hev
    have hdiff : ι ((evalBaseScalar Q₀ (m : K) : Module.End K R) (f ^ (m + 1))) =
        ι (r ^ N₁ * (b.eval (m : K) • f ^ m)) := hev.symm
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (x := r) hdiff
    have hmem : (evalBaseScalar Q₀ (m : K) : Module.End K R) (f ^ (m + 1)) -
        r ^ N₁ * (b.eval (m : K) • f ^ m) ∈ I (max k N₂) := by
      change r ^ max k N₂ * _ = 0
      calc r ^ max k N₂ * ((evalBaseScalar Q₀ (m : K) : Module.End K R) (f ^ (m + 1)) -
              r ^ N₁ * (b.eval (m : K) • f ^ m))
          = r ^ (max k N₂ - k) * (r ^ k * ((evalBaseScalar Q₀ (m : K) : Module.End K R)
              (f ^ (m + 1)) - r ^ N₁ * (b.eval (m : K) • f ^ m))) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left k N₂)]
        _ = 0 := by rw [mul_sub, hk, sub_self, mul_zero]
    rw [← hN₂ (max k N₂) (le_max_right k N₂)] at hmem
    have hkill : r ^ N₂ * ((evalBaseScalar Q₀ (m : K) : Module.End K R) (f ^ (m + 1)) -
        r ^ N₁ * (b.eval (m : K) • f ^ m)) = 0 := hmem
    rw [mul_sub, sub_eq_zero] at hkill
    rw [evalBaseScalar_C_mul, Subalgebra.coe_mul, mul_apply_eq_comp,
      lsmulAlgHom_apply_apply, hkill, pow_add, mul_smul_comm, mul_smul_comm, mul_assoc]
  choose! N_r P_r hPr using hlocal
  have htop : Ideal.span (Set.range fun x : (s : Set R) ↦ x.1 ^ N_r x.1) = ⊤ :=
    Ideal.span_range_pow_eq_top (s : Set R) hs (fun x ↦ N_r x.1)
  have h1 : (1 : R) ∈ Ideal.span (Set.range fun x : (s : Set R) ↦ x.1 ^ N_r x.1) :=
    htop ▸ Submodule.mem_top
  change (1 : R) ∈ Submodule.span R (Set.range fun x : (s : Set R) ↦ x.1 ^ N_r x.1) at h1
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
  obtain ⟨c, hc_sum⟩ := h1
  have hc_fin : ∑ x ∈ s.attach, c ⟨x.1, x.2⟩ * x.1 ^ N_r x.1 = 1 := by
    rw [← hc_sum, Finsupp.sum_fintype]
    · simp [smul_eq_mul]
    · intro i; simp
  refine mem_bernsteinSatoIdeal_iff.mpr
    ⟨∑ x ∈ s.attach, Polynomial.C (lsmulAlgHom K R (c ⟨x.1, x.2⟩)) * P_r x.1, fun m ↦ ?_⟩
  have hev_sum : evalBaseScalar
      (∑ x ∈ s.attach, Polynomial.C (lsmulAlgHom K R (c ⟨x.1, x.2⟩)) * P_r x.1) (m : K) =
      ∑ x ∈ s.attach, lsmulAlgHom K R (c ⟨x.1, x.2⟩) * evalBaseScalar (P_r x.1) (m : K) := by
    change evalBaseScalarRingHom (m : K) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ evalBaseScalar_C_mul _ _ _
  rw [hev_sum, ← Subalgebra.val_apply (derivationMulSubalgebra K R), map_sum,
    LinearMap.sum_apply]
  simp_rw [Subalgebra.val_apply, Subalgebra.coe_mul, mul_apply_eq_comp, lsmulAlgHom_apply_apply]
  calc ∑ x ∈ s.attach, c ⟨x.1, x.2⟩ *
        (evalBaseScalar (P_r x.1) (m : K) : Module.End K R) (f ^ (m + 1))
      = ∑ x ∈ s.attach, c ⟨x.1, x.2⟩ * (b.eval (m : K) • (x.1 ^ N_r x.1 * f ^ m)) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hPr x.1 x.2 m]
    _ = ∑ x ∈ s.attach, b.eval (m : K) • ((c ⟨x.1, x.2⟩ * x.1 ^ N_r x.1) * f ^ m) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [mul_smul_comm, mul_assoc]
    _ = b.eval (m : K) • ((∑ x ∈ s.attach, c ⟨x.1, x.2⟩ * x.1 ^ N_r x.1) * f ^ m) := by
        rw [← Finset.smul_sum, ← Finset.sum_mul]
    _ = b.eval (m : K) • f ^ m := by rw [hc_fin, one_mul]

end BasicOpenDescent

end DifferentialOperator

/-! ### 3. Scheme-level Bernstein–Sato ideal and polynomial -/

namespace AlgebraicGeometry.Scheme

section SchemeBernsteinSato

universe u

/-- The `K`-algebra structure on `Γ(X, U)` induced by `X ↘ Spec (.of K)`. -/
@[expose, instance_reducible]
noncomputable def sectionBaseAlgebra (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (U : X.Opens) : Algebra K Γ(X, U) :=
  ((X.baseRingToStructurePresheaf K).app (Opposite.op U)).hom.toAlgebra

attribute [local instance] sectionBaseAlgebra

private lemma sectionBaseAlgebra_finiteType (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {U : X.Opens} (hU : IsAffineOpen U) :
    @Algebra.FiniteType K Γ(X, U) _ _ (sectionBaseAlgebra K X U) := by
  let _ : Algebra K Γ(X, U) := sectionBaseAlgebra K X U
  rw [← RingHom.finiteType_algebraMap]
  change ((X.baseRingToStructurePresheaf K).app (Opposite.op U)).hom.FiniteType
  rw [X.baseRingToStructurePresheaf_app_eq_appLE K U]
  exact (X ↘ Spec (.of K)).finiteType_ΓSpecIso_inv_comp_appLE hU

private lemma sectionRestrict_commutes (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {U V : X.Opens} (hVU : V ≤ U) (c : K) :
    X.presheaf.map (homOfLE hVU).op
        (((X.baseRingToStructurePresheaf K).app (Opposite.op U)).hom c) =
      ((X.baseRingToStructurePresheaf K).app (Opposite.op V)).hom c := by
  have hnat := (X.baseRingToStructurePresheaf K).naturality (homOfLE hVU).op
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at hnat
  simpa using (ConcreteCategory.congr_hom hnat c).symm

/-- The Bernstein–Sato ideal `ℐ_f(X) ⊆ K[X]` of a global section `f : Γ(X, ⊤)` on a scheme `X`
over `Spec (.of K)`, defined as the intersection of the coordinate-free Bernstein–Sato ideals
across all affine open subschemes of `X`. -/
noncomputable def bernsteinSatoIdeal (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : Γ(X, ⊤)) : Ideal K[X] :=
  ⨅ U : X.affineOpens,
    @DifferentialOperator.bernsteinSatoIdeal K Γ(X, U.1) _ _ (sectionBaseAlgebra K X U.1)
      (X.presheaf.map U.1.leTop.op f)

/-- Definitional formula for `AlgebraicGeometry.Scheme.bernsteinSatoIdeal`. -/
theorem bernsteinSatoIdeal_def (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : Γ(X, ⊤)) :
    X.bernsteinSatoIdeal K f =
      ⨅ U : X.affineOpens,
        @DifferentialOperator.bernsteinSatoIdeal K Γ(X, U.1) _ _ (sectionBaseAlgebra K X U.1)
          (X.presheaf.map U.1.leTop.op f) := by
  rfl

/-- The monic Bernstein–Sato polynomial `b_f(s) ∈ K[X]` of a global section `f : Γ(X, ⊤)` on a
scheme `X` over a field `K` (or `0` if `X.bernsteinSatoIdeal K f = ⊥`). -/
noncomputable def bernsteinSatoPolynomial (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : Γ(X, ⊤)) : K[X] :=
  let g := Submodule.IsPrincipal.generator (X.bernsteinSatoIdeal K f)
  g * Polynomial.C g.leadingCoeff⁻¹

/-- Definitional formula for `AlgebraicGeometry.Scheme.bernsteinSatoPolynomial`. -/
theorem bernsteinSatoPolynomial_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : Γ(X, ⊤)) :
    X.bernsteinSatoPolynomial K f =
      let g := Submodule.IsPrincipal.generator (X.bernsteinSatoIdeal K f)
      g * Polynomial.C g.leadingCoeff⁻¹ := by
  rfl

/-- `X.bernsteinSatoPolynomial K f` is monic whenever `X.bernsteinSatoIdeal K f ≠ ⊥`. -/
theorem monic_bernsteinSatoPolynomial {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {f : Γ(X, ⊤)} (hne : X.bernsteinSatoIdeal K f ≠ ⊥) :
    (X.bernsteinSatoPolynomial K f).Monic := by
  rw [bernsteinSatoPolynomial_def]
  refine Polynomial.monic_mul_leadingCoeff_inv fun h0 ↦ hne ?_
  have hg := Submodule.IsPrincipal.span_singleton_generator (X.bernsteinSatoIdeal K f)
  rw [h0, Submodule.span_zero_singleton] at hg
  exact hg.symm

/-- `X.bernsteinSatoPolynomial K f` generates `X.bernsteinSatoIdeal K f`. -/
theorem span_bernsteinSatoPolynomial (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : Γ(X, ⊤)) :
    Ideal.span {X.bernsteinSatoPolynomial K f} = X.bernsteinSatoIdeal K f := by
  let g := Submodule.IsPrincipal.generator (X.bernsteinSatoIdeal K f)
  have hspan : Ideal.span {g} = X.bernsteinSatoIdeal K f :=
    Submodule.IsPrincipal.span_singleton_generator (X.bernsteinSatoIdeal K f)
  by_cases hbot : X.bernsteinSatoIdeal K f = ⊥
  · have hg : g = 0 := Ideal.span_singleton_eq_bot.mp (hspan.trans hbot)
    change Ideal.span {g * Polynomial.C g.leadingCoeff⁻¹} = X.bernsteinSatoIdeal K f
    rw [hg, zero_mul, Ideal.span_singleton_eq_bot.mpr rfl, hbot]
  · have hg_ne : g ≠ 0 :=
      fun h0 ↦ hbot (hspan.symm.trans (by rw [h0, Ideal.span_singleton_eq_bot]))
    have hunit : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
      (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))).map Polynomial.C
    exact X.bernsteinSatoPolynomial_def K f ▸
      (Ideal.span_singleton_mul_right_unit hunit g).trans hspan

/-- `X.bernsteinSatoPolynomial K f` belongs to `X.bernsteinSatoIdeal K f`. -/
theorem bernsteinSatoPolynomial_mem_bernsteinSatoIdeal (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : Γ(X, ⊤)) :
    X.bernsteinSatoPolynomial K f ∈ X.bernsteinSatoIdeal K f := by
  rw [← X.span_bernsteinSatoPolynomial K f]
  exact Ideal.mem_span_singleton_self _

/-- Divisibility characterization of `X.bernsteinSatoPolynomial K f`. -/
theorem bernsteinSatoPolynomial_dvd_iff {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {f : Γ(X, ⊤)} {b : K[X]} :
    X.bernsteinSatoPolynomial K f ∣ b ↔ b ∈ X.bernsteinSatoIdeal K f := by
  rw [← Ideal.mem_span_singleton, X.span_bernsteinSatoPolynomial K f]

/-- Uniqueness of `X.bernsteinSatoPolynomial K f` as monic generator. -/
theorem eq_bernsteinSatoPolynomial_of_monic_of_span {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {f : Γ(X, ⊤)} {q : K[X]} (hq_monic : q.Monic)
    (hq_span : Ideal.span {q} = X.bernsteinSatoIdeal K f) :
    q = X.bernsteinSatoPolynomial K f := by
  have hne : X.bernsteinSatoIdeal K f ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.span_singleton_eq_bot] at hq_span
    exact hq_monic.ne_zero hq_span
  exact Polynomial.eq_of_monic_of_associated hq_monic (monic_bernsteinSatoPolynomial hne)
    (Ideal.span_singleton_eq_span_singleton.mp
      (hq_span.trans (X.span_bernsteinSatoPolynomial K f).symm))

/-- On every affine open `U : X.affineOpens`, `X.bernsteinSatoIdeal K f` is contained in the
coordinate-free Bernstein–Sato ideal on `Γ(X, U.1)`. -/
theorem bernsteinSatoIdeal_le_affineOpen (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (f : Γ(X, ⊤)) (U : X.affineOpens) :
    X.bernsteinSatoIdeal K f ≤
      DifferentialOperator.bernsteinSatoIdeal K Γ(X, U.1) (X.presheaf.map U.1.leTop.op f) :=
  iInf_le _ U

private noncomputable def basicOpenLocalizationAlgEquiv (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {U W : X.Opens} (hU : IsAffineOpen U) (hWU : W ≤ U)
    (r : Γ(X, U)) (hW : W = X.basicOpen r) :
    Localization.Away r ≃ₐ[K] Γ(X, W) := by
  let _ : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have _ : IsScalarTower K Γ(X, U) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (sectionRestrict_commutes K X hWU c).symm
  have _ : IsLocalization.Away r Γ(X, W) := hU.isLocalization_of_eq_basicOpen r (homOfLE hWU) hW
  exact (IsLocalization.algEquiv (Submonoid.powers r)
    (Localization.Away r) Γ(X, W)).restrictScalars K

private lemma basicOpenLocalizationAlgEquiv_apply_algebraMap (K : Type u) [CommRing K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] {U W : X.Opens} (hU : IsAffineOpen U) (hWU : W ≤ U)
    (r a : Γ(X, U)) (hW : W = X.basicOpen r) :
    basicOpenLocalizationAlgEquiv K X hU hWU r hW (algebraMap Γ(X, U) (Localization.Away r) a) =
      X.presheaf.map (homOfLE hWU).op a := by
  let _ : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have _ : IsScalarTower K Γ(X, U) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (sectionRestrict_commutes K X hWU c).symm
  have _ : IsLocalization.Away r Γ(X, W) := hU.isLocalization_of_eq_basicOpen r (homOfLE hWU) hW
  exact (IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) Γ(X, W)).commutes a

/-- Restriction monotonicity of `DifferentialOperator.bernsteinSatoIdeal` along nested affine
opens `V.1 ≤ U.1` of a scheme locally of finite type over a Noetherian ring `K`. -/
theorem bernsteinSatoIdeal_affineOpen_mono (K : Type u) [CommRing K] [IsNoetherianRing K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {U V : X.affineOpens} (hVU : V.1 ≤ U.1) (fU : Γ(X, U.1)) :
    DifferentialOperator.bernsteinSatoIdeal K Γ(X, U.1) fU ≤
      DifferentialOperator.bernsteinSatoIdeal K Γ(X, V.1)
        (X.presheaf.map (homOfLE hVU).op fU) := by
  classical
  have _ : Algebra.FiniteType K Γ(X, V.1) := sectionBaseAlgebra_finiteType K X V.2
  have _ : IsNoetherianRing Γ(X, V.1) := Algebra.FiniteType.isNoetherianRing K Γ(X, V.1)
  intro b hb
  let S : Set Γ(X, V.1) :=
    {g : Γ(X, V.1) | ∃ r : Γ(X, U.1), X.basicOpen r ≤ V.1 ∧ X.presheaf.map (homOfLE hVU).op r = g}
  have hS_top : Ideal.span S = ⊤ := U.2.span_restrict_basicOpen_le_eq_top V.2 hVU
  obtain ⟨s, hs_sub, hs_top⟩ : ∃ s : Finset Γ(X, V.1), (s : Set Γ(X, V.1)) ⊆ S ∧
      Ideal.span (s : Set Γ(X, V.1)) = ⊤ := by
    have h1 : (1 : Γ(X, V.1)) ∈ Submodule.span Γ(X, V.1) S := (Ideal.eq_top_iff_one _).mp hS_top
    obtain ⟨s, hs_sub, h1s⟩ := Submodule.mem_span_finite_of_mem_span h1
    exact ⟨s, hs_sub, (Ideal.eq_top_iff_one _).mpr h1s⟩
  refine DifferentialOperator.mem_bernsteinSatoIdeal_of_localizationAway s hs_top _ b fun g hg ↦ ?_
  obtain ⟨r, hrV, hrg⟩ := hs_sub hg
  have hbo_eq : X.basicOpen r = X.basicOpen g := by
    rw [← hrg, X.basicOpen_res r (homOfLE hVU).op, inf_eq_right.mpr hrV]
  have hU_aff : IsAffineOpen U.1 := U.2
  have hV_aff : IsAffineOpen V.1 := V.2
  let eU : Localization.Away r ≃ₐ[K] Γ(X, X.basicOpen r) :=
    basicOpenLocalizationAlgEquiv K X hU_aff (X.basicOpen_le r) r rfl
  let eV : Localization.Away g ≃ₐ[K] Γ(X, X.basicOpen r) :=
    basicOpenLocalizationAlgEquiv K X hV_aff hrV g hbo_eq
  have hbU : b ∈ DifferentialOperator.bernsteinSatoIdeal K (Localization.Away r)
      (algebraMap Γ(X, U.1) (Localization.Away r) fU) :=
    DifferentialOperator.bernsteinSatoIdeal_le_localizationAway r fU hb
  have hbW : b ∈ DifferentialOperator.bernsteinSatoIdeal K Γ(X, X.basicOpen r)
      (eU (algebraMap Γ(X, U.1) (Localization.Away r) fU)) := by
    rwa [DifferentialOperator.bernsteinSatoIdeal_algEquiv eU]
  have hf_eq : eU (algebraMap Γ(X, U.1) (Localization.Away r) fU) =
      eV (algebraMap Γ(X, V.1) (Localization.Away g) (X.presheaf.map (homOfLE hVU).op fU)) := by
    dsimp only [eU, eV]
    rw [basicOpenLocalizationAlgEquiv_apply_algebraMap,
      basicOpenLocalizationAlgEquiv_apply_algebraMap, ← Functor.map_comp_apply, ← op_comp,
      homOfLE_comp]
  rw [hf_eq, DifferentialOperator.bernsteinSatoIdeal_algEquiv eV] at hbW
  exact hbW

/-- On an affine scheme `X` locally of finite type over a Noetherian ring `K`,
`X.bernsteinSatoIdeal K f` coincides with `DifferentialOperator.bernsteinSatoIdeal K Γ(X, ⊤) f`. -/
theorem bernsteinSatoIdeal_eq_of_isAffine (K : Type u) [CommRing K] [IsNoetherianRing K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [IsAffine X] (f : Γ(X, ⊤)) :
    X.bernsteinSatoIdeal K f = DifferentialOperator.bernsteinSatoIdeal K Γ(X, ⊤) f := by
  let Utop : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  refine le_antisymm ?_ (le_iInf fun U ↦ ?_)
  · have hle := X.bernsteinSatoIdeal_le_affineOpen K f Utop
    have hf : X.presheaf.map Utop.1.leTop.op f = f := by
      change X.presheaf.map (𝟙 _) f = f
      rw [X.presheaf.map_id]; rfl
    rwa [hf] at hle
  · exact X.bernsteinSatoIdeal_affineOpen_mono K (U := Utop) (V := U) le_top f

/-- On an affine scheme `X` locally of finite type over a field `K`,
`X.bernsteinSatoPolynomial K f` coincides with
`DifferentialOperator.bernsteinSatoPolynomial K Γ(X, ⊤) f`. -/
theorem bernsteinSatoPolynomial_eq_of_isAffine (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [IsAffine X] (f : Γ(X, ⊤)) :
    X.bernsteinSatoPolynomial K f = DifferentialOperator.bernsteinSatoPolynomial K Γ(X, ⊤) f := by
  have hI : X.bernsteinSatoIdeal K f = DifferentialOperator.bernsteinSatoIdeal K Γ(X, ⊤) f :=
    X.bernsteinSatoIdeal_eq_of_isAffine K f
  rw [bernsteinSatoPolynomial_def, DifferentialOperator.bernsteinSatoPolynomial_def, hI]

/-- Agreement of `Scheme.bernsteinSatoIdeal` on `Spec (.of R)` with
`DifferentialOperator.bernsteinSatoIdeal K R f`. -/
theorem bernsteinSatoIdeal_spec (K R : Type u) [CommRing K] [IsNoetherianRing K] [CommRing R]
    [Algebra K R] [Algebra.FiniteType K R] (f : R) :
    @bernsteinSatoIdeal K _ (Spec (.of R)) ⟨Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
      ((Scheme.ΓSpecIso (.of R)).inv f) =
      DifferentialOperator.bernsteinSatoIdeal K R f := by
  let _ : (Spec (.of R)).Over (Spec (.of K)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
  have _ : LocallyOfFiniteType (Spec (.of R) ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  change (Spec (.of R)).bernsteinSatoIdeal K ((Scheme.ΓSpecIso (.of R)).inv f) =
    DifferentialOperator.bernsteinSatoIdeal K R f
  rw [(Spec (.of R)).bernsteinSatoIdeal_eq_of_isAffine K]
  let e : R ≃ₐ[K] Γ(Spec (.of R), ⊤) :=
    { (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv with
      commutes' := fun c ↦ by
        change (Scheme.ΓSpecIso (.of R)).inv (algebraMap K R c) =
          ((Spec (.of R)).baseRingToStructurePresheaf K).app (Opposite.op ⊤) c
        rw [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.ofHom_apply,
          Scheme.Modules.baseRingToGlobalSections_apply]
        change (Scheme.ΓSpecIso (.of R)).inv (algebraMap K R c) =
          (Spec.map (CommRingCat.ofHom (algebraMap K R))).appTop ((Scheme.ΓSpecIso (.of K)).inv c)
        have hcomp : (Scheme.ΓSpecIso (.of K)).inv ≫
            (Spec.map (CommRingCat.ofHom (algebraMap K R))).appTop =
            CommRingCat.ofHom (algebraMap K R) ≫ (Scheme.ΓSpecIso (.of R)).inv := by
          simp
        exact (ConcreteCategory.congr_hom hcomp c).symm }
  exact DifferentialOperator.bernsteinSatoIdeal_algEquiv e f

/-- Agreement of `Scheme.bernsteinSatoPolynomial` on `Spec (.of R)` with
`DifferentialOperator.bernsteinSatoPolynomial K R f`. -/
theorem bernsteinSatoPolynomial_spec (K R : Type u) [Field K] [CommRing R]
    [Algebra K R] [Algebra.FiniteType K R] (f : R) :
    @bernsteinSatoPolynomial K _ (Spec (.of R)) ⟨Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
      ((Scheme.ΓSpecIso (.of R)).inv f) =
      DifferentialOperator.bernsteinSatoPolynomial K R f := by
  let _ : (Spec (.of R)).Over (Spec (.of K)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
  have hI : (Spec (.of R)).bernsteinSatoIdeal K ((Scheme.ΓSpecIso (.of R)).inv f) =
      DifferentialOperator.bernsteinSatoIdeal K R f :=
    bernsteinSatoIdeal_spec K R f
  change (Spec (.of R)).bernsteinSatoPolynomial K ((Scheme.ΓSpecIso (.of R)).inv f) =
    DifferentialOperator.bernsteinSatoPolynomial K R f
  rw [bernsteinSatoPolynomial_def, DifferentialOperator.bernsteinSatoPolynomial_def, hI]

/-- **Affine open-cover intersection formula**: if `U : ι → X.affineOpens` covers `X`
(`⨆ i, (U i).1 = ⊤`), then `X.bernsteinSatoIdeal K f` equals the intersection of the affine
Bernstein–Sato ideals on the charts `U i`. -/
theorem bernsteinSatoIdeal_eq_iInf_of_iSup_eq_top {K : Type u} [CommRing K] [IsNoetherianRing K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {ι : Type*} (U : ι → X.affineOpens) (hcov : ⨆ i, (U i).1 = ⊤) (f : Γ(X, ⊤)) :
    X.bernsteinSatoIdeal K f =
      ⨅ i : ι,
        DifferentialOperator.bernsteinSatoIdeal K Γ(X, (U i).1)
          (X.presheaf.map (U i).1.leTop.op f) := by
  classical
  refine le_antisymm (le_iInf fun i ↦ X.bernsteinSatoIdeal_le_affineOpen K f (U i))
    (le_iInf fun W ↦ ?_)
  let _ : Algebra K Γ(X, W.1) := sectionBaseAlgebra K X W.1
  have _ : Algebra.FiniteType K Γ(X, W.1) := sectionBaseAlgebra_finiteType K X W.2
  have _ : IsNoetherianRing Γ(X, W.1) := Algebra.FiniteType.isNoetherianRing K Γ(X, W.1)
  intro b hb
  let S : Set Γ(X, W.1) := {g : Γ(X, W.1) | ∃ i : ι, X.basicOpen g ≤ (U i).1}
  have hS_top : Ideal.span S = ⊤ := by
    refine (W.2.self_le_iSup_basicOpen_iff).mp fun x hx ↦ ?_
    have hx_top : x ∈ (⨆ i, (U i).1 : X.Opens) := hcov.symm ▸ trivial
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_top
    obtain ⟨g, hg, hxg⟩ := W.2.exists_basicOpen_le ⟨x, hxi⟩ hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, i, hg⟩, hxg⟩
  have h1 : (1 : Γ(X, W.1)) ∈ Submodule.span Γ(X, W.1) S := (Ideal.eq_top_iff_one _).mp hS_top
  obtain ⟨s, hs_sub, h1s⟩ := Submodule.mem_span_finite_of_mem_span h1
  have hs_top : Ideal.span (s : Set Γ(X, W.1)) = ⊤ := (Ideal.eq_top_iff_one _).mpr h1s
  refine DifferentialOperator.mem_bernsteinSatoIdeal_of_localizationAway s hs_top _ b fun g hg ↦ ?_
  obtain ⟨i, hgi⟩ := hs_sub hg
  let Wg : X.affineOpens := ⟨X.basicOpen g, W.2.basicOpen g⟩
  let _ : Algebra K Γ(X, Wg.1) := sectionBaseAlgebra K X Wg.1
  have hb_i := (Ideal.mem_iInf.mp hb) i
  have hb_Wg := X.bernsteinSatoIdeal_affineOpen_mono K (U := U i) (V := Wg) hgi
    (X.presheaf.map (U i).1.leTop.op f) hb_i
  have hres_eq : X.presheaf.map (homOfLE hgi).op (X.presheaf.map (U i).1.leTop.op f) =
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op (X.presheaf.map W.1.leTop.op f) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, Subsingleton.elim
      ((U i).1.leTop.op ≫ (homOfLE hgi).op) (W.1.leTop.op ≫ (homOfLE (X.basicOpen_le g)).op)]
  rw [hres_eq] at hb_Wg
  let eW : Localization.Away g ≃ₐ[K] Γ(X, Wg.1) :=
    basicOpenLocalizationAlgEquiv K X W.2 (X.basicOpen_le g) g rfl
  have heW_f : eW (algebraMap Γ(X, W.1) (Localization.Away g) (X.presheaf.map W.1.leTop.op f)) =
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op (X.presheaf.map W.1.leTop.op f) :=
    basicOpenLocalizationAlgEquiv_apply_algebraMap K X W.2 (X.basicOpen_le g) g _ rfl
  rw [← heW_f, DifferentialOperator.bernsteinSatoIdeal_algEquiv eW] at hb_Wg
  exact hb_Wg

/-- For a unit global section `f : Γ(X, ⊤)` on a scheme `X` over `K`,
`X.bernsteinSatoIdeal K f = ⊤`. -/
theorem bernsteinSatoIdeal_eq_top_of_isUnit {K : Type u} [CommRing K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {f : Γ(X, ⊤)} (hf : IsUnit f) :
    X.bernsteinSatoIdeal K f = ⊤ := by
  rw [bernsteinSatoIdeal_def, eq_top_iff]
  refine le_iInf fun U ↦ ?_
  let _ : Algebra K Γ(X, U.1) := sectionBaseAlgebra K X U.1
  change ⊤ ≤ DifferentialOperator.bernsteinSatoIdeal K Γ(X, U.1) (X.presheaf.map U.1.leTop.op f)
  rw [DifferentialOperator.bernsteinSatoIdeal_eq_top_of_isUnit
    (hf.map (X.presheaf.map U.1.leTop.op).hom)]

/-- For a unit global section `f : Γ(X, ⊤)` on a scheme `X` over a field `K`,
`X.bernsteinSatoPolynomial K f = 1`. -/
theorem bernsteinSatoPolynomial_eq_one_of_isUnit {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {f : Γ(X, ⊤)} (hf : IsUnit f) :
    X.bernsteinSatoPolynomial K f = 1 :=
  (X.eq_bernsteinSatoPolynomial_of_monic_of_span Polynomial.monic_one
    (Ideal.span_singleton_one.trans (X.bernsteinSatoIdeal_eq_top_of_isUnit hf).symm)).symm

/-- At `f = 0` on a nonempty scheme `X` over a field `K`, `X.bernsteinSatoIdeal K 0 =
Ideal.span {Polynomial.X}` and `X.bernsteinSatoPolynomial K 0 = Polynomial.X`. -/
theorem bernsteinSatoIdeal_zero (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Nonempty X] :
    X.bernsteinSatoIdeal K 0 = Ideal.span {Polynomial.X} := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  let U : X.affineOpens := ⟨V, hV⟩
  refine le_antisymm ?_ (le_iInf fun W ↦ ?_)
  · have hle := X.bernsteinSatoIdeal_le_affineOpen K 0 U
    let _ : Algebra K Γ(X, U.1) := sectionBaseAlgebra K X U.1
    have _ : Nonempty U.1 := ⟨⟨x, hxV⟩⟩
    simpa only [map_zero, DifferentialOperator.bernsteinSatoIdeal_zero] using hle
  · let _ : Algebra K Γ(X, W.1) := sectionBaseAlgebra K X W.1
    change Ideal.span {Polynomial.X} ≤
      DifferentialOperator.bernsteinSatoIdeal K Γ(X, W.1) (X.presheaf.map W.1.leTop.op 0)
    rw [map_zero, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      DifferentialOperator.mem_bernsteinSatoIdeal_iff]
    refine ⟨0, fun m ↦ ?_⟩
    rcases m with _ | m <;> simp

/-- At `f = 0` on a nonempty scheme `X` over a field `K`,
`X.bernsteinSatoPolynomial K 0 = Polynomial.X`. -/
theorem bernsteinSatoPolynomial_zero (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Nonempty X] :
    X.bernsteinSatoPolynomial K 0 = Polynomial.X :=
  (X.eq_bernsteinSatoPolynomial_of_monic_of_span Polynomial.monic_X
    (X.bernsteinSatoIdeal_zero K).symm).symm

end SchemeBernsteinSato

end AlgebraicGeometry.Scheme
