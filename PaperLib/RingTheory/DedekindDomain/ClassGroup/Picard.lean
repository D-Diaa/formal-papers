module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

import TauCeti.RingTheory.ClassGroup.Basic

/-!
# The Units–Principal–Class Group Sequence, Picard Naturality, and Capitulation

This module develops the exact sequences, functorial Picard comparisons, relative capitulation
isomorphisms, and concrete trivial and nontrivial class-group witnesses over integral domains and
Dedekind domains:

1. **Units–principal–class group exact sequence**: along any faithful algebra map `R → A`, the
   induced unit homomorphism `Rˣ →* Aˣ` is injective (`PaperLib.Units.map_algebraMap_injective`)
   and forms a multiplicatively exact pair with `Aˣ →* (Submodule R A)ˣ`
   (`PaperLib.Submodule.mulExact_unitsMap_algebraMap_spanSingleton`). Over an integral domain `R`
   with any fraction field `K`, the principal fractional ideal map `toPrincipalIdeal R K` has kernel
   `(Units.map (algebraMap R K : R →* K)).range` (`PaperLib.FractionalIdeal.ker_toPrincipalIdeal`,
   `PaperLib.FractionalIdeal.mulExact_unitsMap_toPrincipalIdeal`), inducing a canonical group
   isomorphism `PaperLib.FractionalIdeal.quotientUnitsRangeEquivPrincipalIdeals R K`, while
   `ClassGroup.mk K` is surjective (`PaperLib.ClassGroup.mk_surjective`) with kernel
   `(toPrincipalIdeal R K).range` (`PaperLib.ClassGroup.ker_mk`,
   `PaperLib.ClassGroup.mulExact_toPrincipalIdeal_mk`).
2. **Evaluation and functorial naturality of `ClassGroup.equivPic`**: invertible fractional ideals
   in faithful localizations (`PaperLib.FractionalIdeal.instModuleInvertibleCoeUnits`) and nonzero
   ideals of Dedekind domains (`PaperLib.Ideal.instModuleInvertibleCoeNonZeroDivisors`) are
   invertible `R`-modules; `ClassGroup.equivPic R` sends `ClassGroup.mk K I` to
   `CommRing.Pic.mk R (I : FractionalIdeal R⁰ K)` (`PaperLib.ClassGroup.equivPic_mk`) and
   `ClassGroup.mk0 J` to `CommRing.Pic.mk R (J : Ideal R)` (`PaperLib.ClassGroup.equivPic_mk0`);
   and `ClassGroup.equivPic` intertwines `ClassGroup.map`, `ClassGroup.extendedHom`, and
   `ClassGroup.mulEquiv` with `CommRing.Pic.mapRingHom` and `CommRing.Pic.mapAlgebra` across
   arbitrary universe levels (`PaperLib.ClassGroup.mapRingHom_equivPic`,
   `PaperLib.ClassGroup.mapAlgebra_equivPic`, `PaperLib.ClassGroup.equivPic_mulEquiv`).
3. **Invertible submodule class map and relative capitulation exact sequence**: for any torsion-free
   extension `A → B` of integral domains, `PaperLib.ClassGroup.unitsSubmoduleToClassGroup A B` fits
   into the five-term exact sequence
   `1 → Aˣ → Bˣ → (Submodule A B)ˣ → ClassGroup A → ClassGroup B`
   (`PaperLib.ClassGroup.ker_unitsSubmoduleToClassGroup`,
   `PaperLib.ClassGroup.range_unitsSubmoduleToClassGroup`,
   `PaperLib.ClassGroup.mulExact_unitsMap_spanSingleton_unitsSubmoduleToClassGroup`,
   `PaperLib.ClassGroup.mulExact_unitsSubmoduleToClassGroup_extendedHom`), identifying the quotient
   of `(Submodule A B)ˣ` modulo principal `A`-submodules with the capitulation subgroup
   `(ClassGroup.extendedHom A B).ker`
   (`PaperLib.ClassGroup.unitsSubmoduleQuotEquivKerExtendedHom`), and with `ClassGroup A` itself
   whenever `ClassGroup B` is trivial (`PaperLib.ClassGroup.unitsSubmoduleQuotEquivOfSubsingleton`).
4. **Principal and quadratic-order witnesses**: `ClassGroup ℤ` and `CommRing.Pic ℤ` have order `1`
   (`PaperLib.ClassGroup.natCard_int`, `PaperLib.CommRing.Pic.natCard_int`), whereas for `ℤ[√-5]`
   both `ClassGroup (QuadraticAlgebra ℤ (-5) 0)` and `CommRing.Pic (QuadraticAlgebra ℤ (-5) 0)` are
   nontrivial of order `2` (`PaperLib.CommRing.Pic.natCard_quadraticAlgebra_neg_five`,
   `PaperLib.ClassGroup.instNontrivialQuadraticAlgebraNegFive`,
   `PaperLib.CommRing.Pic.instNontrivialQuadraticAlgebraNegFive`), and the capitulation kernel into
   `FractionRing (QuadraticAlgebra ℤ (-5) 0)` is nontrivial
   (`PaperLib.ClassGroup.nontrivial_ker_extendedHom_fractionRing_quadraticAlgebra_neg_five`).

## Main declarations

- `PaperLib.Units.map_algebraMap_injective`,
  `PaperLib.Submodule.mulExact_unitsMap_algebraMap_spanSingleton`:
  injectivity of `Rˣ →* Aˣ` and exactness at `Aˣ` for a faithful algebra `R → A`.
- `PaperLib.FractionalIdeal.ker_toPrincipalIdeal`,
  `PaperLib.FractionalIdeal.mulExact_unitsMap_toPrincipalIdeal`,
  `PaperLib.FractionalIdeal.quotientUnitsRangeEquivPrincipalIdeals`: exactness at `Kˣ` and first
  isomorphism
  `Kˣ ⧸ (Units.map (algebraMap R K : R →* K)).range ≃* (toPrincipalIdeal R K).range`.
- `PaperLib.ClassGroup.mk_surjective`, `PaperLib.ClassGroup.ker_mk`,
  `PaperLib.ClassGroup.mulExact_toPrincipalIdeal_mk`:
  surjectivity, kernel, and exactness of `ClassGroup.mk K` for any fraction field `K`.
- `PaperLib.FractionalIdeal.instModuleInvertibleCoeUnits`,
  `PaperLib.Ideal.instModuleInvertibleCoeNonZeroDivisors`:
  `Module.Invertible` instances on invertible fractional ideals and nonzero Dedekind ideals.
- `PaperLib.ClassGroup.equivPic_mk`, `PaperLib.ClassGroup.equivPic_symm_mk`,
  `PaperLib.ClassGroup.equivPic_mk0`, `PaperLib.ClassGroup.equivPic_symm_mk0`: explicit evaluation
  of `ClassGroup.equivPic` and its inverse.
- `PaperLib.ClassGroup.extendedHom_eq_map`, `PaperLib.ClassGroup.mapAlgebra_equivPic`,
  `PaperLib.ClassGroup.mapAlgebra_comp_equivPic`, `PaperLib.ClassGroup.equivPic_symm_mapAlgebra`,
  `PaperLib.ClassGroup.mapRingHom_equivPic`, `PaperLib.ClassGroup.mapRingHom_comp_equivPic`,
  `PaperLib.ClassGroup.equivPic_symm_mapRingHom`, `PaperLib.ClassGroup.equivPic_mulEquiv`,
  `PaperLib.ClassGroup.equivPic_comp_mulEquiv`: universe-polymorphic functorial naturality of
  `ClassGroup.equivPic`.
- `PaperLib.ClassGroup.unitsSubmoduleToClassGroup`,
  `PaperLib.ClassGroup.ker_unitsSubmoduleToClassGroup`,
  `PaperLib.ClassGroup.range_unitsSubmoduleToClassGroup`,
  `PaperLib.ClassGroup.unitsSubmoduleQuotEquivKerExtendedHom`,
  `PaperLib.ClassGroup.unitsSubmoduleQuotEquivOfSubsingleton`: invertible submodule class
  homomorphism and relative capitulation exact sequence and quotient isomorphisms.
- `PaperLib.ClassGroup.natCard_int`, `PaperLib.CommRing.Pic.natCard_int`,
  `PaperLib.CommRing.Pic.natCard_quadraticAlgebra_neg_five`,
  `PaperLib.ClassGroup.nontrivial_quadraticAlgebra_neg_five`,
  `PaperLib.CommRing.Pic.nontrivial_quadraticAlgebra_neg_five`,
  `PaperLib.ClassGroup.nontrivial_ker_extendedHom_fractionRing_quadraticAlgebra_neg_five`: positive
  and negative cardinality and nontriviality witnesses over `ℤ` and `ℤ[√-5]`.
-/

public section

open scoped nonZeroDivisors TensorProduct

universe u v

namespace PaperLib

/-! ### 1. Units–Principal–Class Group Exact Sequence -/

namespace Units

section FaithfulSMul

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [FaithfulSMul R A]

/-- Along any faithful algebra map `R → A`, the induced homomorphism `Rˣ →* Aˣ` on unit groups is
injective. -/
theorem map_algebraMap_injective :
    Function.Injective (Units.map (algebraMap R A : R →* A)) :=
  Units.map_injective (FaithfulSMul.algebraMap_injective R A)

end FaithfulSMul

end Units

namespace Submodule

section FaithfulSMul

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [FaithfulSMul R A]

/-- Multiplicative exactness of `Rˣ →* Aˣ →* (Submodule R A)ˣ` at `Aˣ` for a faithful `R`-algebra
`A`. -/
theorem mulExact_unitsMap_algebraMap_spanSingleton :
    Function.MulExact (Units.map (algebraMap R A : R →* A))
      (Units.map (Submodule.spanSingleton R).toMonoidHom) :=
  MonoidHom.mulExact_iff.mpr Submodule.ker_unitsMap_spanSingleton

end FaithfulSMul

end Submodule

namespace FractionalIdeal

section PrincipalExact

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a commutative ring `R` with fraction field `K`, the kernel of the principal fractional
ideal homomorphism `toPrincipalIdeal R K : Kˣ →* (FractionalIdeal R⁰ K)ˣ` is the image of `Rˣ`
under `algebraMap R K`. -/
theorem ker_toPrincipalIdeal :
    (toPrincipalIdeal R K).ker = (Units.map (algebraMap R K : R →* K)).range := by
  ext u
  exact FractionalIdeal.toPrincipalIdeal_eq_one_iff u

/-- Multiplicative exactness of `Rˣ →* Kˣ →* (FractionalIdeal R⁰ K)ˣ` at `Kˣ`. -/
theorem mulExact_unitsMap_toPrincipalIdeal :
    Function.MulExact (Units.map (algebraMap R K : R →* K)) (toPrincipalIdeal R K) :=
  MonoidHom.mulExact_iff.mpr ker_toPrincipalIdeal

variable (R K) in
/-- Canonical group isomorphism identifying the quotient of `Kˣ` modulo the image of `Rˣ` with the
subgroup `(toPrincipalIdeal R K).range` of nonzero principal fractional ideals. -/
@[expose]
noncomputable def quotientUnitsRangeEquivPrincipalIdeals :
    Kˣ ⧸ (Units.map (algebraMap R K : R →* K)).range ≃* (toPrincipalIdeal R K).range :=
  (QuotientGroup.congr _ _ (MulEquiv.refl Kˣ)
    ((Subgroup.map_id _).trans ker_toPrincipalIdeal.symm)).trans
    (QuotientGroup.quotientKerEquivRange (toPrincipalIdeal R K))

/-- Explicit definition of `FractionalIdeal.quotientUnitsRangeEquivPrincipalIdeals`. -/
theorem quotientUnitsRangeEquivPrincipalIdeals_def :
    quotientUnitsRangeEquivPrincipalIdeals R K =
      (QuotientGroup.congr _ _ (MulEquiv.refl Kˣ)
        ((Subgroup.map_id _).trans ker_toPrincipalIdeal.symm)).trans
        (QuotientGroup.quotientKerEquivRange (toPrincipalIdeal R K)) :=
  rfl

/-- `FractionalIdeal.quotientUnitsRangeEquivPrincipalIdeals R K` sends the coset of `x : Kˣ` to
the principal fractional ideal `toPrincipalIdeal R K x`. -/
@[simp, grind =]
theorem quotientUnitsRangeEquivPrincipalIdeals_apply_mk (x : Kˣ) :
    quotientUnitsRangeEquivPrincipalIdeals R K (QuotientGroup.mk x) =
      ⟨toPrincipalIdeal R K x, ⟨x, rfl⟩⟩ :=
  rfl

/-- `(FractionalIdeal.quotientUnitsRangeEquivPrincipalIdeals R K).symm` sends
`⟨toPrincipalIdeal R K x, hx⟩` back to `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem quotientUnitsRangeEquivPrincipalIdeals_symm_toPrincipalIdeal (x : Kˣ)
    (hx : toPrincipalIdeal R K x ∈ (toPrincipalIdeal R K).range) :
    (quotientUnitsRangeEquivPrincipalIdeals R K).symm ⟨toPrincipalIdeal R K x, hx⟩ =
      QuotientGroup.mk x :=
  (quotientUnitsRangeEquivPrincipalIdeals R K).symm_apply_eq.mpr rfl

/-- On an element `I` of `(toPrincipalIdeal R K).range` generated by `x : Kˣ`, the inverse of
`FractionalIdeal.quotientUnitsRangeEquivPrincipalIdeals R K` evaluates to `QuotientGroup.mk x`. -/
theorem quotientUnitsRangeEquivPrincipalIdeals_symm_apply {I : (toPrincipalIdeal R K).range}
    {x : Kˣ} (hx : toPrincipalIdeal R K x = I) :
    (quotientUnitsRangeEquivPrincipalIdeals R K).symm I = QuotientGroup.mk x := by
  apply (quotientUnitsRangeEquivPrincipalIdeals R K).injective
  rw [MulEquiv.apply_symm_apply, quotientUnitsRangeEquivPrincipalIdeals_apply_mk]
  exact Subtype.ext hx.symm

end PrincipalExact

section InvertibleModule

/-- Every invertible fractional ideal in a faithful localization `P` of `R` is an invertible
`R`-module. -/
instance instModuleInvertibleCoeUnits {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*}
    [CommRing P] [Algebra R P] [IsLocalization S P] [FaithfulSMul R P]
    (I : (FractionalIdeal S P)ˣ) : Module.Invertible R (I : FractionalIdeal S P) :=
  inferInstanceAs
    (Module.Invertible R (FractionalIdeal.unitsMulEquivSubmodule I : Submodule R P))

end InvertibleModule

end FractionalIdeal

namespace Ideal

/-- Every nonzero ideal `J : (Ideal R)⁰` of a Dedekind domain `R` is an invertible `R`-module. -/
instance instModuleInvertibleCoeNonZeroDivisors {R : Type*} [CommRing R] [IsDedekindDomain R]
    (J : (Ideal R)⁰) : Module.Invertible R (J : Ideal R) :=
  Ideal.moduleInvertible_of_isUnit_fractionalIdeal (S := R⁰) (P := FractionRing R) (J : Ideal R)
    (FractionalIdeal.mk0 (FractionRing R) J).isUnit

end Ideal

namespace ClassGroup

section DivisorExact

variable {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- For any fraction field `K` of an integral domain `R`, the canonical class projection
`ClassGroup.mk K : (FractionalIdeal R⁰ K)ˣ →* ClassGroup R` is surjective. -/
theorem mk_surjective : Function.Surjective (ClassGroup.mk (R := R) K) :=
  fun c ↦ ClassGroup.induction K (fun I ↦ ⟨I, rfl⟩) c

/-- For any fraction field `K` of an integral domain `R`, the kernel of `ClassGroup.mk K` is the
subgroup `(toPrincipalIdeal R K).range` of nonzero principal fractional ideals. -/
theorem ker_mk : (ClassGroup.mk (R := R) K).ker = (toPrincipalIdeal R K).range := by
  ext I
  exact ClassGroup.mk_eq_one_iff_exists

/-- Multiplicative exactness of `Kˣ →* (FractionalIdeal R⁰ K)ˣ →* ClassGroup R` at
`(FractionalIdeal R⁰ K)ˣ` for any fraction field `K` of `R`. -/
theorem mulExact_toPrincipalIdeal_mk :
    Function.MulExact (toPrincipalIdeal R K) (ClassGroup.mk (R := R) K) :=
  MonoidHom.mulExact_iff.mpr (ker_mk K)

end DivisorExact

/-! ### 2. Evaluation and Functorial Naturality of `ClassGroup.equivPic` -/

section EquivPicEval

private noncomputable def canonicalEquivLinearEquiv {R : Type u} {K : Type v} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (I : FractionalIdeal R⁰ K) :
    I ≃ₗ[R] FractionalIdeal.canonicalEquiv R⁰ K (FractionRing R) I := by
  have hsub : R⁰ ≤ R⁰.comap (RingHom.id R) := fun _ hy ↦ hy
  let φ : K →+* FractionRing R := IsLocalization.map (FractionRing R) (RingHom.id R) hsub
  let ψ : FractionRing R →+* K := IsLocalization.map K (RingHom.id R) hsub
  have hψφ (x : K) : ψ (φ x) = x := by
    obtain ⟨r, s, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
    simp only [φ, ψ, IsLocalization.map_mk', RingHom.id_apply, Subtype.coe_eta]
  have hφψ (y : FractionRing R) : φ (ψ y) = y := by
    obtain ⟨r, s, rfl⟩ := IsLocalization.mk'_surjective R⁰ y
    simp only [φ, ψ, IsLocalization.map_mk', RingHom.id_apply, Subtype.coe_eta]
  refine
    { toFun := fun x ↦ ⟨φ x.1, (FractionalIdeal.mem_canonicalEquiv_apply R⁰ K
        (FractionRing R)).mpr ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext <| by
        change φ (r • x.1) = r • φ x.1
        rw [Algebra.smul_def, map_mul, IsLocalization.map_eq hsub r, RingHom.id_apply,
          Algebra.smul_def]
      invFun := fun y ↦ ⟨ψ y.1, by
        obtain ⟨x, hx, heq⟩ :=
          (FractionalIdeal.mem_canonicalEquiv_apply R⁰ K (FractionRing R)).mp y.2
        have hφx : φ x = y.1 := heq
        rw [← hφx, hψφ]
        exact hx⟩
      left_inv := fun x ↦ Subtype.ext (hψφ x.1)
      right_inv := fun y ↦ Subtype.ext (hφψ y.1) }

private theorem equivPic_mk_fractionRing {R : Type u} [CommRing R] [IsDomain R]
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.equivPic R (ClassGroup.mk (FractionRing R) I) =
      CommRing.Pic.mk R (I : FractionalIdeal R⁰ (FractionRing R)) := by
  rw [ClassGroup.equivPic_apply, ← ClassGroup.Quot_mk_eq_mk I]
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨LinearEquiv.refl R _⟩

/-- For any integral domain `R` and any fraction field `K` of `R` (in an arbitrary universe), the
canonical isomorphism `ClassGroup.equivPic R` sends `ClassGroup.mk K I` to
`CommRing.Pic.mk R (I : FractionalIdeal R⁰ K)`. -/
@[simp high, grind =]
theorem equivPic_mk {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (I : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.equivPic R (ClassGroup.mk K I) =
      CommRing.Pic.mk R (I : FractionalIdeal R⁰ K) := by
  rw [← ClassGroup.mk_canonicalEquiv K (FractionRing R) I, equivPic_mk_fractionRing]
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨(canonicalEquivLinearEquiv I.1).symm⟩

/-- For any integral domain `R` and any fraction field `K` of `R`, `(ClassGroup.equivPic R).symm`
sends `CommRing.Pic.mk R (I : FractionalIdeal R⁰ K)` to `ClassGroup.mk K I`. -/
@[simp high]
theorem equivPic_symm_mk {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (I : (FractionalIdeal R⁰ K)ˣ) :
    (ClassGroup.equivPic R).symm (CommRing.Pic.mk R (I : FractionalIdeal R⁰ K)) =
      ClassGroup.mk K I :=
  (ClassGroup.equivPic R).symm_apply_eq.mpr (equivPic_mk I).symm

/-- Over a Dedekind domain `R`, `ClassGroup.equivPic R` sends the ideal class `ClassGroup.mk0 J` of
any nonzero ideal `J : (Ideal R)⁰` to `CommRing.Pic.mk R (J : Ideal R)`. -/
@[simp high, grind =]
theorem equivPic_mk0 {R : Type u} [CommRing R] [IsDedekindDomain R] (J : (Ideal R)⁰) :
    ClassGroup.equivPic R (ClassGroup.mk0 J) = CommRing.Pic.mk R (J : Ideal R) := by
  rw [← ClassGroup.mk_mk0 (FractionRing R) J, equivPic_mk, CommRing.Pic.mk_eq_mk_iff]
  have hmap : Submodule.map (Algebra.linearMap R (FractionRing R)) (J : Ideal R) =
      ((FractionalIdeal.mk0 (FractionRing R) J :
        FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) := by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeToSubmodule_coeIdeal,
      IsLocalization.coeSubmodule]
  exact ⟨((Submodule.equivMapOfInjective (Algebra.linearMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R)) (J : Ideal R)).trans
    (LinearEquiv.ofEq _ _ hmap)).symm⟩

/-- Over a Dedekind domain `R`, `(ClassGroup.equivPic R).symm` sends
`CommRing.Pic.mk R (J : Ideal R)` to `ClassGroup.mk0 J`. -/
@[simp high]
theorem equivPic_symm_mk0 {R : Type u} [CommRing R] [IsDedekindDomain R] (J : (Ideal R)⁰) :
    (ClassGroup.equivPic R).symm (CommRing.Pic.mk R (J : Ideal R)) = ClassGroup.mk0 J :=
  (ClassGroup.equivPic R).symm_apply_eq.mpr (equivPic_mk0 J).symm

end EquivPicEval

section EquivPicNaturality

/-- `ClassGroup.extendedHom A B` agrees with `ClassGroup.map` along `algebraMap A B`. -/
theorem extendedHom_eq_map (A : Type u) (B : Type v) [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] :
    ClassGroup.extendedHom A B =
      ClassGroup.map (algebraMap A B) (FaithfulSMul.algebraMap_injective A B) := by
  ext c
  refine ClassGroup.induction (FractionRing A) (fun I ↦ ?_) c
  have hqA : ClassGroup.mk (FractionRing A) I = (QuotientGroup.mk I : ClassGroup A) :=
    (ClassGroup.Quot_mk_eq_mk I).symm
  rw [hqA, ClassGroup.extendedHom_quotientMk, ClassGroup.map_quotientMk]

private noncomputable def extendedTensorLinearEquiv {A : Type u} {B : Type v} [CommRing A]
    [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B]
    (I : (FractionalIdeal A⁰ (FractionRing A))ˣ) :
    B ⊗[A] (I : FractionalIdeal A⁰ (FractionRing A)) ≃ₗ[B]
      ((Units.map (FractionalIdeal.extendedHom (FractionRing B) B).toMonoidHom I :
        (FractionalIdeal B⁰ (FractionRing B))ˣ) : FractionalIdeal B⁰ (FractionRing B)) := by
  have hf₀ : A⁰ ≤ B⁰.comap (algebraMap A B) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (algebraMap A B)
      (FaithfulSMul.algebraMap_injective A B)
  set J : (FractionalIdeal B⁰ (FractionRing B))ˣ :=
    Units.map (FractionalIdeal.extendedHom (FractionRing B) B).toMonoidHom I
  let φ : FractionRing A →+* FractionRing B :=
    IsLocalization.map (FractionRing B) (algebraMap A B) hf₀
  have hmem (x : (I : FractionalIdeal A⁰ (FractionRing A))) :
      φ x.1 ∈ (J : FractionalIdeal B⁰ (FractionRing B)) := by
    change φ x.1 ∈ FractionalIdeal.extended (FractionRing B) hf₀ I.1
    rw [FractionalIdeal.mem_extended_iff]
    exact Submodule.subset_span ⟨x.1, x.2, rfl⟩
  let _ : Module A (J : FractionalIdeal B⁰ (FractionRing B)) :=
    Module.compHom (J : FractionalIdeal B⁰ (FractionRing B)) (algebraMap A B)
  have hsmulA (a : A) (y : (J : FractionalIdeal B⁰ (FractionRing B))) :
      (a • y).1 = algebraMap A B a • y.1 :=
    rfl
  let g : B →ₗ[A] (I : FractionalIdeal A⁰ (FractionRing A)) →ₗ[A]
      (J : FractionalIdeal B⁰ (FractionRing B)) :=
    { toFun := fun b ↦
        { toFun := fun x ↦ ⟨b • φ x.1, Submodule.smul_mem _ b (hmem x)⟩
          map_add' := fun x y ↦ Subtype.ext <| by
            change b • φ (x.1 + y.1) = b • φ x.1 + b • φ y.1
            rw [map_add, smul_add]
          map_smul' := fun a x ↦ Subtype.ext <| by
            rw [hsmulA]
            change b • φ (a • x.1) = algebraMap A B a • b • φ x.1
            have hφa : φ (algebraMap A (FractionRing A) a) =
                algebraMap B (FractionRing B) (algebraMap A B a) :=
              IsLocalization.map_eq hf₀ a
            simp_rw [Algebra.smul_def, map_mul, hφa]
            ring }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun x ↦ Subtype.ext (add_smul b₁ b₂ (φ x.1))
      map_smul' := fun a b ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        rw [RingHom.id_apply, LinearMap.smul_apply, hsmulA]
        change (a • b) • φ x.1 = algebraMap A B a • b • φ x.1
        simp_rw [Algebra.smul_def, map_mul]
        ring }
  let μ₀ : B ⊗[A] (I : FractionalIdeal A⁰ (FractionRing A)) →ₗ[A]
      (J : FractionalIdeal B⁰ (FractionRing B)) :=
    TensorProduct.lift g
  let μ : B ⊗[A] (I : FractionalIdeal A⁰ (FractionRing A)) →ₗ[B]
      (J : FractionalIdeal B⁰ (FractionRing B)) :=
    { toFun := μ₀
      map_add' := μ₀.map_add
      map_smul' := fun c t ↦ by
        rw [RingHom.id_apply]
        induction t using TensorProduct.inductionOn with
        | tmul b x =>
          apply Subtype.ext
          change ((c * b) • φ x.1 : FractionRing B) = c • b • φ x.1
          rw [mul_smul]
        | add t₁ t₂ ht₁ ht₂ =>
          rw [smul_add, map_add, ht₁, ht₂, map_add, smul_add] }
  have hspan : (J.1 : Submodule B (FractionRing B)) ≤
      LinearMap.range ((J.1 : Submodule B (FractionRing B)).subtype.comp μ) := by
    change ((FractionalIdeal.extended (FractionRing B) hf₀ I.1 :
      FractionalIdeal B⁰ (FractionRing B)) : Submodule B (FractionRing B)) ≤ _
    rw [FractionalIdeal.coeToSubmodule_extended_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨1 ⊗ₜ ⟨x, hx⟩, by simp [μ, μ₀, g, φ]⟩
  have hsurj : Function.Surjective μ := fun y ↦ by
    obtain ⟨t, ht⟩ := hspan y.2
    exact ⟨t, Subtype.ext ht⟩
  exact LinearEquiv.ofBijective μ (Module.Invertible.bijective_of_surjective hsurj)

/- Not `@[simp]`: Mathlib's `@[simps!]` lemmas `ClassGroup.equivPic_apply` and
`CommRing.Pic.mapAlgebra_apply` rewrite the strict subterm `ClassGroup.equivPic A c`, so `simpNF`
places `@[simp]` on the bundled composition `ClassGroup.mapAlgebra_comp_equivPic` below. -/
/-- For any torsion-free algebra extension `A → B` of integral domains, `CommRing.Pic.mapAlgebra`
intertwines `ClassGroup.equivPic` with `ClassGroup.extendedHom`. -/
@[grind =]
theorem mapAlgebra_equivPic {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] (c : ClassGroup A) :
    CommRing.Pic.mapAlgebra A B (ClassGroup.equivPic A c) =
      ClassGroup.equivPic B (ClassGroup.extendedHom A B c) := by
  refine ClassGroup.induction (FractionRing A) (fun I ↦ ?_) c
  rw [equivPic_mk, ClassGroup.extendedHom_mk, equivPic_mk, CommRing.Pic.mapAlgebra_apply,
    CommRing.Pic.mk_eq_mk_iff]
  exact ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (CommRing.Pic.mk.linearEquiv A (I : FractionalIdeal A⁰ (FractionRing A)))).trans
    (extendedTensorLinearEquiv I)⟩

/-- Bundled homomorphism form of `ClassGroup.mapAlgebra_equivPic`. -/
@[simp, grind =]
theorem mapAlgebra_comp_equivPic (A : Type u) (B : Type v) [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] :
    (CommRing.Pic.mapAlgebra A B).comp (ClassGroup.equivPic A : ClassGroup A →* CommRing.Pic A) =
      (ClassGroup.equivPic B : ClassGroup B →* CommRing.Pic B).comp
        (ClassGroup.extendedHom A B) := by
  ext c
  exact mapAlgebra_equivPic c

/-- Compatibility of `(ClassGroup.equivPic ·).symm` with `CommRing.Pic.mapAlgebra` and
`ClassGroup.extendedHom`. -/
theorem equivPic_symm_mapAlgebra {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] (m : CommRing.Pic A) :
    (ClassGroup.equivPic B).symm (CommRing.Pic.mapAlgebra A B m) =
      ClassGroup.extendedHom A B ((ClassGroup.equivPic A).symm m) := by
  apply (ClassGroup.equivPic B).injective
  rw [MulEquiv.apply_symm_apply, ← mapAlgebra_equivPic, MulEquiv.apply_symm_apply]

/-- Along any injective ring homomorphism `f : A →+* B` between integral domains, base change on
Picard groups (`CommRing.Pic.mapRingHom f`) intertwines `ClassGroup.equivPic` with fractional-ideal
extension (`ClassGroup.map f hf`). -/
@[grind =]
theorem mapRingHom_equivPic {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (f : A →+* B) (hf : Function.Injective f) (c : ClassGroup A) :
    CommRing.Pic.mapRingHom f (ClassGroup.equivPic A c) =
      ClassGroup.equivPic B (ClassGroup.map f hf c) := by
  let _ : Algebra A B := f.toAlgebra
  have hfaith : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (by rwa [RingHom.algebraMap_toAlgebra])
  have hmap : ClassGroup.extendedHom A B c = ClassGroup.map f hf c := by
    rw [extendedHom_eq_map]
    congr! 2
  change CommRing.Pic.mapAlgebra A B (ClassGroup.equivPic A c) = _
  rw [mapAlgebra_equivPic, hmap]

/-- Bundled homomorphism form of `ClassGroup.mapRingHom_equivPic`. -/
@[simp, grind =]
theorem mapRingHom_comp_equivPic {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (f : A →+* B) (hf : Function.Injective f) :
    (CommRing.Pic.mapRingHom f).comp (ClassGroup.equivPic A : ClassGroup A →* CommRing.Pic A) =
      (ClassGroup.equivPic B : ClassGroup B →* CommRing.Pic B).comp (ClassGroup.map f hf) := by
  ext c
  exact mapRingHom_equivPic f hf c

/-- Compatibility of `(ClassGroup.equivPic ·).symm` with `CommRing.Pic.mapRingHom` and
`ClassGroup.map`. -/
theorem equivPic_symm_mapRingHom {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (f : A →+* B) (hf : Function.Injective f) (m : CommRing.Pic A) :
    (ClassGroup.equivPic B).symm (CommRing.Pic.mapRingHom f m) =
      ClassGroup.map f hf ((ClassGroup.equivPic A).symm m) := by
  apply (ClassGroup.equivPic B).injective
  rw [MulEquiv.apply_symm_apply, ← mapRingHom_equivPic f hf, MulEquiv.apply_symm_apply]

/-- Compatibility of `ClassGroup.equivPic` with the class-group isomorphism `ClassGroup.mulEquiv g`
induced by a ring isomorphism `g : A ≃+* B` of integral domains. -/
@[grind =]
theorem equivPic_mulEquiv {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (g : A ≃+* B) (c : ClassGroup A) :
    ClassGroup.equivPic B (ClassGroup.mulEquiv g c) =
      CommRing.Pic.mapRingHom (g : A →+* B) (ClassGroup.equivPic A c) :=
  (mapRingHom_equivPic (g : A →+* B) g.injective c).symm

/-- Bundled homomorphism form of `ClassGroup.equivPic_mulEquiv`. -/
@[simp, grind =]
theorem equivPic_comp_mulEquiv {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (g : A ≃+* B) :
    (ClassGroup.equivPic B : ClassGroup B →* CommRing.Pic B).comp
        (ClassGroup.mulEquiv g : ClassGroup A →* ClassGroup B) =
      (CommRing.Pic.mapRingHom (g : A →+* B)).comp
        (ClassGroup.equivPic A : ClassGroup A →* CommRing.Pic A) := by
  ext c
  exact equivPic_mulEquiv g c

end EquivPicNaturality

/-! ### 3. Invertible Submodule Class Map and Relative Capitulation Exact Sequence -/

section Capitulation

variable (A : Type u) (B : Type v) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra A B] [Module.IsTorsionFree A B]

/-- For a torsion-free algebra extension `A → B` of integral domains, the invertible submodule
class homomorphism `(Submodule A B)ˣ →* ClassGroup A` sends an invertible `A`-submodule `U ⊆ B` to
the ideal class corresponding under `ClassGroup.equivPic A` to `[U] ∈ CommRing.Pic A`. -/
@[expose]
noncomputable def unitsSubmoduleToClassGroup : (Submodule A B)ˣ →* ClassGroup A :=
  (ClassGroup.equivPic A).symm.toMonoidHom.comp (Submodule.unitsToPic A B)

/-- Explicit definition of `ClassGroup.unitsSubmoduleToClassGroup`. -/
theorem unitsSubmoduleToClassGroup_def :
    unitsSubmoduleToClassGroup A B =
      (ClassGroup.equivPic A).symm.toMonoidHom.comp (Submodule.unitsToPic A B) :=
  rfl

/-- Pointwise formula for `ClassGroup.unitsSubmoduleToClassGroup`. -/
theorem unitsSubmoduleToClassGroup_apply (U : (Submodule A B)ˣ) :
    unitsSubmoduleToClassGroup A B U =
      (ClassGroup.equivPic A).symm (CommRing.Pic.mk A (U : Submodule A B)) :=
  rfl

variable {A B} in
/-- `ClassGroup.equivPic A` sends `ClassGroup.unitsSubmoduleToClassGroup A B U` to
`CommRing.Pic.mk A (U : Submodule A B)`. -/
@[simp high, grind =]
theorem equivPic_unitsSubmoduleToClassGroup (U : (Submodule A B)ˣ) :
    ClassGroup.equivPic A (unitsSubmoduleToClassGroup A B U) =
      CommRing.Pic.mk A (U : Submodule A B) := by
  rw [unitsSubmoduleToClassGroup_apply, MulEquiv.apply_symm_apply]

/-- Over a fraction field `K` of `A`, `ClassGroup.unitsSubmoduleToClassGroup A K` recovers
`ClassGroup.mk K` along `FractionalIdeal.unitsMulEquivSubmodule`. -/
@[simp, grind =]
theorem unitsSubmoduleToClassGroup_unitsMulEquivSubmodule {R : Type u} (K : Type v) [CommRing R]
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (I : (FractionalIdeal R⁰ K)ˣ) :
    unitsSubmoduleToClassGroup R K (FractionalIdeal.unitsMulEquivSubmodule I) =
      ClassGroup.mk K I := by
  apply (ClassGroup.equivPic R).injective
  rw [equivPic_unitsSubmoduleToClassGroup, equivPic_mk]
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨LinearEquiv.refl R _⟩

/-- Exactness at `(Submodule A B)ˣ`: the kernel of `ClassGroup.unitsSubmoduleToClassGroup A B` is
the subgroup of principal invertible `A`-submodules generated by `Bˣ`. -/
theorem ker_unitsSubmoduleToClassGroup :
    (unitsSubmoduleToClassGroup A B).ker =
      (Units.map (Submodule.spanSingleton A).toMonoidHom).range := by
  rw [← Submodule.ker_unitsToPic A B]
  ext U
  simp only [MonoidHom.mem_ker, unitsSubmoduleToClassGroup_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff]

variable {A B} in
/-- An invertible `A`-submodule `U` of `B` maps to `1` in `ClassGroup A` if and only if `U` is
generated by a unit of `B`. -/
theorem unitsSubmoduleToClassGroup_eq_one_iff {U : (Submodule A B)ˣ} :
    unitsSubmoduleToClassGroup A B U = 1 ↔
      ∃ b : Bˣ, Units.map (Submodule.spanSingleton A).toMonoidHom b = U := by
  rw [← MonoidHom.mem_ker, ker_unitsSubmoduleToClassGroup, MonoidHom.mem_range]

variable {A B} in
/-- Principal invertible `A`-submodules generated by `b : Bˣ` map to `1` in `ClassGroup A`. -/
@[simp, grind =]
theorem unitsSubmoduleToClassGroup_spanSingleton (b : Bˣ) :
    unitsSubmoduleToClassGroup A B (Units.map (Submodule.spanSingleton A).toMonoidHom b) = 1 :=
  unitsSubmoduleToClassGroup_eq_one_iff.mpr ⟨b, rfl⟩

/-- Multiplicative exactness of `Bˣ →* (Submodule A B)ˣ →* ClassGroup A` at `(Submodule A B)ˣ`. -/
theorem mulExact_unitsMap_spanSingleton_unitsSubmoduleToClassGroup :
    Function.MulExact (Units.map (Submodule.spanSingleton A).toMonoidHom)
      (unitsSubmoduleToClassGroup A B) :=
  MonoidHom.mulExact_iff.mpr (ker_unitsSubmoduleToClassGroup A B)

/-- Exactness at `ClassGroup A`: the image of `ClassGroup.unitsSubmoduleToClassGroup A B` equals
the capitulation kernel `(ClassGroup.extendedHom A B).ker`. -/
theorem range_unitsSubmoduleToClassGroup :
    (unitsSubmoduleToClassGroup A B).range = (ClassGroup.extendedHom A B).ker := by
  ext c
  constructor
  · rintro ⟨U, rfl⟩
    rw [MonoidHom.mem_ker]
    apply (ClassGroup.equivPic B).injective
    rw [map_one, ← mapAlgebra_equivPic, equivPic_unitsSubmoduleToClassGroup]
    have hmem : Submodule.unitsToPic A B U ∈ CommRing.relPic A B := by
      rw [← Submodule.range_unitsToPic A B]
      exact ⟨U, rfl⟩
    exact hmem
  · intro hc
    have hpic : ClassGroup.equivPic A c ∈ (Submodule.unitsToPic A B).range := by
      rw [Submodule.range_unitsToPic A B]
      change CommRing.Pic.mapAlgebra A B (ClassGroup.equivPic A c) = 1
      rw [mapAlgebra_equivPic, MonoidHom.mem_ker.mp hc, map_one]
    rcases hpic with ⟨U, hU⟩
    refine ⟨U, ?_⟩
    apply (ClassGroup.equivPic A).injective
    rw [equivPic_unitsSubmoduleToClassGroup]
    exact hU

variable {A B} in
/-- Every class in the image of `ClassGroup.unitsSubmoduleToClassGroup A B` capitulates under
`ClassGroup.extendedHom A B`. -/
@[simp, grind =]
theorem extendedHom_unitsSubmoduleToClassGroup (U : (Submodule A B)ˣ) :
    ClassGroup.extendedHom A B (unitsSubmoduleToClassGroup A B U) = 1 := by
  rw [← MonoidHom.mem_ker, ← range_unitsSubmoduleToClassGroup A B]
  exact ⟨U, rfl⟩

variable {A B} in
/-- An ideal class `c : ClassGroup A` capitulates in `B` if and only if it is the class of an
invertible `A`-submodule of `B`. -/
theorem mem_ker_extendedHom_iff {c : ClassGroup A} :
    c ∈ (ClassGroup.extendedHom A B).ker ↔
      ∃ U : (Submodule A B)ˣ, unitsSubmoduleToClassGroup A B U = c := by
  rw [← range_unitsSubmoduleToClassGroup A B, MonoidHom.mem_range]

/-- Multiplicative exactness of `(Submodule A B)ˣ →* ClassGroup A →* ClassGroup B` at
`ClassGroup A`. -/
theorem mulExact_unitsSubmoduleToClassGroup_extendedHom :
    Function.MulExact (unitsSubmoduleToClassGroup A B) (ClassGroup.extendedHom A B) :=
  MonoidHom.mulExact_iff.mpr (range_unitsSubmoduleToClassGroup A B).symm

/-- Canonical group isomorphism from invertible `A`-submodules of `B` modulo principal
`A`-submodules onto the capitulation subgroup `(ClassGroup.extendedHom A B).ker`. -/
@[expose]
noncomputable def unitsSubmoduleQuotEquivKerExtendedHom :
    (Submodule A B)ˣ ⧸ (Units.map (Submodule.spanSingleton A).toMonoidHom).range ≃*
      (ClassGroup.extendedHom A B).ker :=
  (QuotientGroup.congr _ _ (MulEquiv.refl (Submodule A B)ˣ)
    ((Subgroup.map_id _).trans (ker_unitsSubmoduleToClassGroup A B).symm)).trans <|
    (QuotientGroup.quotientKerEquivRange (unitsSubmoduleToClassGroup A B)).trans
      (MulEquiv.subgroupCongr (range_unitsSubmoduleToClassGroup A B))

/-- Explicit definition of `ClassGroup.unitsSubmoduleQuotEquivKerExtendedHom`. -/
theorem unitsSubmoduleQuotEquivKerExtendedHom_def :
    unitsSubmoduleQuotEquivKerExtendedHom A B =
      ((QuotientGroup.congr _ _ (MulEquiv.refl (Submodule A B)ˣ)
        ((Subgroup.map_id _).trans (ker_unitsSubmoduleToClassGroup A B).symm)).trans <|
        (QuotientGroup.quotientKerEquivRange (unitsSubmoduleToClassGroup A B)).trans
          (MulEquiv.subgroupCongr (range_unitsSubmoduleToClassGroup A B))) :=
  rfl

variable {A B} in
/-- `ClassGroup.unitsSubmoduleQuotEquivKerExtendedHom A B` sends `QuotientGroup.mk U` to
`⟨ClassGroup.unitsSubmoduleToClassGroup A B U, _⟩`. -/
@[simp, grind =]
theorem unitsSubmoduleQuotEquivKerExtendedHom_apply_mk (U : (Submodule A B)ˣ) :
    unitsSubmoduleQuotEquivKerExtendedHom A B (QuotientGroup.mk U) =
      ⟨unitsSubmoduleToClassGroup A B U,
        MonoidHom.mem_ker.mpr (extendedHom_unitsSubmoduleToClassGroup U)⟩ :=
  rfl

variable {A B} in
/-- `(ClassGroup.unitsSubmoduleQuotEquivKerExtendedHom A B).symm` sends
`⟨ClassGroup.unitsSubmoduleToClassGroup A B U, hU⟩` back to `QuotientGroup.mk U`. -/
@[simp, grind =]
theorem unitsSubmoduleQuotEquivKerExtendedHom_symm_unitsSubmoduleToClassGroup
    (U : (Submodule A B)ˣ)
    (hU : unitsSubmoduleToClassGroup A B U ∈ (ClassGroup.extendedHom A B).ker) :
    (unitsSubmoduleQuotEquivKerExtendedHom A B).symm ⟨unitsSubmoduleToClassGroup A B U, hU⟩ =
      QuotientGroup.mk U :=
  (unitsSubmoduleQuotEquivKerExtendedHom A B).symm_apply_eq.mpr rfl

variable {A B} in
/-- Evaluation of `(ClassGroup.unitsSubmoduleQuotEquivKerExtendedHom A B).symm` on a capitulating
ideal class `c` represented by `U : (Submodule A B)ˣ`. -/
theorem unitsSubmoduleQuotEquivKerExtendedHom_symm_apply
    {c : (ClassGroup.extendedHom A B).ker} {U : (Submodule A B)ˣ}
    (hU : unitsSubmoduleToClassGroup A B U = c) :
    (unitsSubmoduleQuotEquivKerExtendedHom A B).symm c = QuotientGroup.mk U := by
  apply (unitsSubmoduleQuotEquivKerExtendedHom A B).injective
  rw [MulEquiv.apply_symm_apply, unitsSubmoduleQuotEquivKerExtendedHom_apply_mk]
  exact Subtype.ext hU.symm

section TrivialTarget

variable [Subsingleton (ClassGroup B)]

/-- When `ClassGroup B` is trivial, every ideal class of `A` capitulates in `B`. -/
@[simp]
theorem ker_extendedHom_eq_top : (ClassGroup.extendedHom A B).ker = ⊤ :=
  top_unique fun _ _ ↦ Subsingleton.elim _ _

/-- When `ClassGroup B` is trivial, `ClassGroup.unitsSubmoduleToClassGroup A B` is surjective. -/
theorem unitsSubmoduleToClassGroup_surjective :
    Function.Surjective (unitsSubmoduleToClassGroup A B) := by
  rw [← MonoidHom.range_eq_top, range_unitsSubmoduleToClassGroup, ker_extendedHom_eq_top]

/-- When `ClassGroup B` is trivial, invertible `A`-submodules of `B` modulo principal
`A`-submodules are canonically isomorphic to the full class group `ClassGroup A`. -/
@[expose]
noncomputable def unitsSubmoduleQuotEquivOfSubsingleton :
    (Submodule A B)ˣ ⧸ (Units.map (Submodule.spanSingleton A).toMonoidHom).range ≃* ClassGroup A :=
  (unitsSubmoduleQuotEquivKerExtendedHom A B).trans
    ((MulEquiv.subgroupCongr (ker_extendedHom_eq_top A B)).trans Subgroup.topEquiv)

/-- Explicit definition of `ClassGroup.unitsSubmoduleQuotEquivOfSubsingleton`. -/
theorem unitsSubmoduleQuotEquivOfSubsingleton_def :
    unitsSubmoduleQuotEquivOfSubsingleton A B =
      (unitsSubmoduleQuotEquivKerExtendedHom A B).trans
        ((MulEquiv.subgroupCongr (ker_extendedHom_eq_top A B)).trans Subgroup.topEquiv) :=
  rfl

variable {A B} in
/-- `ClassGroup.unitsSubmoduleQuotEquivOfSubsingleton A B` sends `QuotientGroup.mk U` to
`ClassGroup.unitsSubmoduleToClassGroup A B U`. -/
@[simp, grind =]
theorem unitsSubmoduleQuotEquivOfSubsingleton_apply_mk (U : (Submodule A B)ˣ) :
    unitsSubmoduleQuotEquivOfSubsingleton A B (QuotientGroup.mk U) =
      unitsSubmoduleToClassGroup A B U :=
  rfl

variable {A B} in
/-- `(ClassGroup.unitsSubmoduleQuotEquivOfSubsingleton A B).symm` sends
`ClassGroup.unitsSubmoduleToClassGroup A B U` back to `QuotientGroup.mk U`. -/
@[simp, grind =]
theorem unitsSubmoduleQuotEquivOfSubsingleton_symm_unitsSubmoduleToClassGroup
    (U : (Submodule A B)ˣ) :
    (unitsSubmoduleQuotEquivOfSubsingleton A B).symm (unitsSubmoduleToClassGroup A B U) =
      QuotientGroup.mk U :=
  (unitsSubmoduleQuotEquivOfSubsingleton A B).symm_apply_eq.mpr rfl

variable {A B} in
/-- Evaluation of `(ClassGroup.unitsSubmoduleQuotEquivOfSubsingleton A B).symm` on an ideal class
`c : ClassGroup A` represented by `U : (Submodule A B)ˣ`. -/
theorem unitsSubmoduleQuotEquivOfSubsingleton_symm_apply {c : ClassGroup A} {U : (Submodule A B)ˣ}
    (hU : unitsSubmoduleToClassGroup A B U = c) :
    (unitsSubmoduleQuotEquivOfSubsingleton A B).symm c = QuotientGroup.mk U := by
  subst hU
  exact unitsSubmoduleQuotEquivOfSubsingleton_symm_unitsSubmoduleToClassGroup U

end TrivialTarget

/-- Whenever `ClassGroup A` is nontrivial and `ClassGroup B` is trivial, the capitulation subgroup
`(ClassGroup.extendedHom A B).ker` is nontrivial. -/
theorem nontrivial_ker_extendedHom_of_subsingleton [Nontrivial (ClassGroup A)]
    [Subsingleton (ClassGroup B)] :
    Nontrivial (ClassGroup.extendedHom A B).ker :=
  ((MulEquiv.subgroupCongr (ker_extendedHom_eq_top A B)).trans Subgroup.topEquiv).toEquiv.nontrivial

end Capitulation

/-! ### 4. Principal and Quadratic-Order Witnesses -/

/-- The ideal class group of `ℤ` is trivial of cardinality `1`. -/
theorem natCard_int : Nat.card (ClassGroup ℤ) = 1 :=
  Nat.card_eq_fintype_card.trans card_classGroup_eq_one

/-- The ideal class group of `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0` is nontrivial. -/
theorem nontrivial_quadraticAlgebra_neg_five :
    Nontrivial (ClassGroup (QuadraticAlgebra ℤ (-5) 0)) := by
  obtain ⟨c, hc, -⟩ :=
    (Nat.card_eq_two_iff' (1 : ClassGroup (QuadraticAlgebra ℤ (-5) 0))).mp
      TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two
  exact ⟨⟨c, 1, hc⟩⟩

/-- `ClassGroup (QuadraticAlgebra ℤ (-5) 0)` carries a canonical `Nontrivial` instance. -/
instance instNontrivialQuadraticAlgebraNegFive :
    Nontrivial (ClassGroup (QuadraticAlgebra ℤ (-5) 0)) :=
  nontrivial_quadraticAlgebra_neg_five

/-- The capitulation subgroup of `ClassGroup (QuadraticAlgebra ℤ (-5) 0)` into its fraction field
`FractionRing (QuadraticAlgebra ℤ (-5) 0)` is nontrivial. -/
theorem nontrivial_ker_extendedHom_fractionRing_quadraticAlgebra_neg_five :
    Nontrivial
      (ClassGroup.extendedHom (QuadraticAlgebra ℤ (-5) 0)
        (FractionRing (QuadraticAlgebra ℤ (-5) 0))).ker :=
  nontrivial_ker_extendedHom_of_subsingleton (QuadraticAlgebra ℤ (-5) 0)
    (FractionRing (QuadraticAlgebra ℤ (-5) 0))

/-- `Nontrivial` instance on the capitulation subgroup of `ℤ[√-5]` into its fraction field. -/
scoped instance instNontrivialKerExtendedHomFractionRingQuadraticAlgebraNegFive :
    Nontrivial
      (ClassGroup.extendedHom (QuadraticAlgebra ℤ (-5) 0)
        (FractionRing (QuadraticAlgebra ℤ (-5) 0))).ker :=
  nontrivial_ker_extendedHom_fractionRing_quadraticAlgebra_neg_five

end ClassGroup

namespace CommRing.Pic

/-- The Picard group of `ℤ` is trivial of cardinality `1`. -/
theorem natCard_int : Nat.card (CommRing.Pic ℤ) = 1 :=
  (Nat.card_congr (ClassGroup.equivPic ℤ).symm.toEquiv).trans ClassGroup.natCard_int

/-- The Picard group of `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0` has order `2`. -/
theorem natCard_quadraticAlgebra_neg_five :
    Nat.card (CommRing.Pic (QuadraticAlgebra ℤ (-5) 0)) = 2 :=
  (Nat.card_congr (ClassGroup.equivPic (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv).trans
    TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two

/-- The Picard group of `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0` is nontrivial. -/
theorem nontrivial_quadraticAlgebra_neg_five :
    Nontrivial (CommRing.Pic (QuadraticAlgebra ℤ (-5) 0)) :=
  (ClassGroup.equivPic (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv.nontrivial

/-- `CommRing.Pic (QuadraticAlgebra ℤ (-5) 0)` carries a canonical `Nontrivial` instance. -/
instance instNontrivialQuadraticAlgebraNegFive :
    Nontrivial (CommRing.Pic (QuadraticAlgebra ℤ (-5) 0)) :=
  nontrivial_quadraticAlgebra_neg_five

end CommRing.Pic

end PaperLib
