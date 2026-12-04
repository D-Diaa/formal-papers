/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Examples.SqrtNegFive
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Conductor
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.SubgroupConductor.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RaySubgroup
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Weber Ray Class Fields, Artin Character Reciprocity, and Conductor-Discriminant Compatibility

Let `K` be a number field and `𝔪` a modulus of `K`. By global class field theory, the ray subgroup
`U_𝔪` of the idele class group `C_K` determines a unique finite abelian extension
`K_𝔪 = rayClassField 𝔪` of `K` inside `SeparableClosure K` whose idele-class norm group is `U_𝔪`.
This module develops the classical Weber ray class field interface, Artin character reciprocity,
and conductor-discriminant compatibility:

1. **Existence, uniqueness, maximality, and splitting laws**:
   - `PaperLib.weberRayClassField_exists`: for every number field `K` and modulus `𝔪`, there exists
     a finite abelian extension `L/K` and a reciprocity isomorphism `e : Cl_𝔪 ≃* Gal(L/K)` with
     `[L : K] = |Cl_𝔪|`, norm group `U_𝔪`, unramified at all finite places outside `𝔪.support` and
     all infinite places outside `𝔪.infinitePart`, satisfying the Frobenius splitting law
     `IsArithFrobAt (𝓞 K) (e (idealClass 𝔪 𝔭)) Q`.
   - `PaperLib.weberRayClassField_unique` and
     `PaperLib.weberRayClassField_le_iff_abelianConductor_dvd`: uniqueness by norm group and
     maximality among abelian extensions of conductor dividing `𝔪`.
   - `PaperLib.weberRayClassField_tower_artin_compat`: compatibility of the ray-class Artin
     isomorphisms with field restriction across a divisibility tower `𝔪 ∣ 𝔫`.
   - `PaperLib.weberRayClassField_splitsCompletely_iff` and
     `PaperLib.weberRayClassField_inertiaDeg_eq_orderOf`: Weber's splitting law and residue degree
     formula.

2. **Artin character reciprocity and conductor-discriminant compatibility**:
   - `PaperLib.rayCharacter_artinReciprocity_equiv`: the canonical multiplicative isomorphism
     `RayClassCharacter 𝔪 ≃* (Gal(K_𝔪 / K) →* ℂˣ)` induced by the inverse ray-class Artin
     isomorphism.
   - `PaperLib.rayCharacter_artinReciprocity_apply_frob`: evaluation at any arithmetic Frobenius
     element recovers the ideal character value `η.onIdeals 𝔭`.
   - `PaperLib.rayCharacter_artinReciprocity_conductor_eq`: the Artin conductor of the fixed field
     of the kernel of `rayCharacter_artinReciprocity_equiv 𝔪 η` equals the ray-class character
     conductor `η.conductor`.
   - `PaperLib.weberRayClassField_relDiscr_eq_prod_conductor` and
     `PaperLib.weberRayClassField_multiplicity_relDiscr_eq_sum_conductorExponent`: the
     conductor-discriminant formula `𝔡_{K_𝔪/K} = ∏_η 𝔣(η)` and its prime-by-prime exponent form,
     together with the divisibility bound `𝔡_{K_𝔪/K} ∣ 𝔪_0^{|Cl_𝔪| - 1}`
     (`PaperLib.weberRayClassField_relDiscr_dvd_pow`).
   - `PaperLib.abelianSubextensionCharacterSubgroup`,
     `PaperLib.abelianSubextensionCharacterEquiv`,
     `PaperLib.abelianSubextension_character_conductor_eq`, and
     `PaperLib.abelianSubextension_relDiscr_eq_prod_rayCharacter_conductor`: restriction of the
     character correspondence and conductor-discriminant formula to any finite abelian extension
     `L/K` with admissible modulus `𝔪`.

3. **Concrete ground cases and sharpness obstructions**:
   - Ground cases over `ℚ` at the trivial modulus `(1)` and at `(4)·∞`, and the Hilbert class
     field of `ℚ(√-5)` (degree `2`, unramified everywhere, trivial relative discriminant).
   - Sharpness obstructions showing that neither the archimedean component `∞` nor the finite
     component `(4)` can be dropped from the admissible modulus `(4)·∞` of `ℚ(i)/ℚ`.

## References

- J. Neukirch, *Algebraic Number Theory*, Springer-Verlag, 1999, Chapter VI, §§6-7, and
  Chapter VII, §11.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 5.
- J.-P. Serre, *Local Fields*, GTM 67, Springer-Verlag, 1979, Chapter VI, §3.
-/

public section

noncomputable section

namespace PaperLib

open IsDedekindDomain NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

/-! ### Existence, uniqueness, maximality, and tower compatibility -/

section RayClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- **Existence of the Weber ray class field**: for any number field `K` and modulus `𝔪` of `K`,
there exist a finite abelian extension `L` of `K` inside `SeparableClosure K` and a multiplicative
group isomorphism `e : Cl_𝔪 ≃* Gal(L / K)` such that:
1. `[L : K] = |Cl_𝔪|`;
2. the idele-class norm group of `L/K` is the ray subgroup `U_𝔪`;
3. `L/K` is unramified at every finite place outside `𝔪.support`;
4. `L/K` is unramified at every infinite place outside `𝔪.infinitePart`;
5. for every integral prime ideal `I` prime to `𝔪` and every prime `Q` of `𝓞 L` above `I`,
   `e (idealClass 𝔪 I)` is an arithmetic Frobenius automorphism at `Q`. -/
theorem weberRayClassField_exists (𝔪 : Modulus K) :
    ∃ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L)
      (_ : NumberField L) (_ : IsAbelianGalois K L) (e : RayClassGroup 𝔪 ≃* Gal(L/K)),
      Module.finrank K L = Nat.card (RayClassGroup 𝔪) ∧
      (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range =
        raySubgroup 𝔪 ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ 𝔪.support →
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q) ∧
      (∀ v : InfinitePlace K, (∀ v' ∈ 𝔪.infinitePart, (v' : InfinitePlace K) ≠ v) →
        ∀ (w : InfinitePlace L) [w.LiesOver v], w.IsUnramified K) ∧
      (∀ (I : integralIdealsPrimeTo 𝔪) (Q : Ideal (𝓞 L)) [Q.IsPrime]
        [Q.LiesOver (I : Ideal (𝓞 K))], IsArithFrobAt (𝓞 K) (e (idealClass 𝔪 I)) Q) := by
  refine ⟨rayClassField 𝔪, inferInstance, inferInstance, inferInstance, rayClassArtinEquiv 𝔪,
    finrank_rayClassField 𝔪, range_ideleClassNormMap_rayClassField 𝔪,
    (isAdmissibleModulus_rayClassField 𝔪).isUnramifiedAway,
    fun v hv w _ ↦ (isAdmissibleModulus_rayClassField 𝔪).isUnramified_of_forall_ne hv w,
    fun I Q _ _ ↦ ?_⟩
  rw [rayClassArtinEquiv_apply]
  exact isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) I Q

/-- **Uniqueness of the Weber ray class field**: any finite abelian extension `L/K`, embedded in
`SeparableClosure K` via `ι`, whose idele-class norm group equals `raySubgroup 𝔪` coincides with
`rayClassField 𝔪`. -/
theorem weberRayClassField_unique {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (𝔪 : Modulus K) (ι : L →ₐ[K] SeparableClosure K)
    (hnorm : (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range =
      raySubgroup 𝔪) :
    ι.fieldRange = rayClassField 𝔪 :=
  (fieldRange_eq_rayClassField_iff 𝔪 ι).2 hnorm

/-- **Maximality of the Weber ray class field**: a finite abelian extension `L/K` embeds into
`rayClassField 𝔪` (via any `K`-embedding `ι` into `SeparableClosure K`) if and only if its
conductor `abelianConductor K L` divides `𝔪`. -/
theorem weberRayClassField_le_iff_abelianConductor_dvd {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (𝔪 : Modulus K) (ι : L →ₐ[K] SeparableClosure K) :
    ι.fieldRange ≤ rayClassField 𝔪 ↔ abelianConductor K L ∣ 𝔪 := by
  rw [← isAdmissibleModulus_iff_le_rayClassField, isAdmissibleModulus_iff_abelianConductor_dvd]

/-- **Conductor of the Weber ray class field**: `abelianConductor K (rayClassField 𝔪)` equals the
conductor of the trivial subgroup of `RayClassGroup 𝔪`. -/
theorem weberRayClassField_conductor_eq_rayClassConductor_bot (𝔪 : Modulus K) :
    abelianConductor K (rayClassField 𝔪) =
      Subgroup.rayClassConductor (⊥ : Subgroup (RayClassGroup 𝔪)) :=
  abelianConductor_eq_rayClassConductor_bot_of_range_eq (range_ideleClassNormMap_rayClassField 𝔪)

/-- The conductor of `rayClassField 𝔪` divides `𝔪`. -/
theorem weberRayClassField_conductor_dvd (𝔪 : Modulus K) :
    abelianConductor K (rayClassField 𝔪) ∣ 𝔪 :=
  (isAdmissibleModulus_iff_abelianConductor_dvd 𝔪).1 (isAdmissibleModulus_rayClassField 𝔪)

/-- Every finite prime of `K` ramified in `rayClassField 𝔪` lies in the support of `𝔪`. -/
theorem weberRayClassField_ramifiedSupport_subset (𝔪 : Modulus K) :
    TauCeti.NumberField.ramifiedSupport K (rayClassField 𝔪) ⊆ 𝔪.support :=
  (isAdmissibleModulus_rayClassField 𝔪).ramifiedSupport_subset_support

/-- **Tower compatibility of the ray-class Artin isomorphism**: if `𝔪 ∣ 𝔫`, then
`rayClassField 𝔪 ≤ rayClassField 𝔫`, and restricting the ray-class Artin automorphism of `c ∈ Cl_𝔫`
to `rayClassField 𝔪` gives the ray-class Artin automorphism of `classMap h c ∈ Cl_𝔪`. -/
theorem weberRayClassField_tower_artin_compat {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (c : RayClassGroup 𝔫) :
    (IntermediateField.inclusion (rayClassField_mono h)).restrictNormalHom
        (rayClassArtinEquiv 𝔫 c) =
      rayClassArtinEquiv 𝔪 (classMap h c) := by
  obtain ⟨x, rfl⟩ := rayClassQuotient_surjective 𝔫 c
  have hincl : (IntermediateField.inclusion (rayClassField_mono h)).restrictNormalHom
      (ideleClassArtinMap K (rayClassField 𝔫) x) =
      ideleClassArtinMap K (rayClassField 𝔪) x := by
    apply Group.Abelianization.of_injective
    have hcomp := DFunLike.congr_fun
      (globalArtinMap_comp K (rayClassField 𝔫)
        (IntermediateField.inclusion (rayClassField_mono h)) IsSepClosed.lift)
      (Additive.ofMul x)
    have hmul := congrArg Additive.toMul hcomp
    simp only [AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive, Function.comp_apply,
      toMul_ofMul] at hmul
    rw [← of_ideleClassArtinMap K (rayClassField 𝔫) IsSepClosed.lift x,
      ← of_ideleClassArtinMap K (rayClassField 𝔪)
        (IsSepClosed.lift.comp (IntermediateField.inclusion (rayClassField_mono h))) x,
      Group.Abelianization.map_of] at hmul
    exact hmul
  have hcm : classMap h (rayClassQuotient 𝔫 x) = rayClassQuotient 𝔪 x :=
    DFunLike.congr_fun (classMap_comp_rayClassQuotient h) x
  rw [rayClassArtinEquiv_apply, rayClassArtinEquiv_apply, hcm,
    rayClassArtinMap_rayClassQuotient, rayClassArtinMap_rayClassQuotient, hincl]

/-- **Weber's splitting law for the ray class field**: a nonzero prime ideal `𝔭` of `𝓞 K` prime to
`𝔪` splits completely in `rayClassField 𝔪` (i.e., has `|Cl_𝔪|` primes lying above it) if and only
if its ray class in `Cl_𝔪` is trivial. -/
theorem weberRayClassField_splitsCompletely_iff (𝔪 : Modulus K) (I : integralIdealsPrimeTo 𝔪)
    [(I : Ideal (𝓞 K)).IsMaximal] :
    ((I : Ideal (𝓞 K)).primesOver (𝓞 (rayClassField 𝔪))).ncard = Nat.card (RayClassGroup 𝔪) ↔
      idealClass 𝔪 I = 1 := by
  rw [← finrank_rayClassField 𝔪,
    ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
      (isAdmissibleModulus_rayClassField 𝔪) I,
    ← rayClassArtinEquiv_apply, MulEquiv.map_eq_one_iff]

/-- **Congruence-principal splitting characterization**: a nonzero prime ideal `𝔭` of `𝓞 K` prime
to `𝔪` splits completely in `rayClassField 𝔪` if and only if it is generated as a fractional ideal
by an element `x ∈ Kˣ` congruent to `1` modulo `𝔪`. -/
theorem weberRayClassField_splitsCompletely_iff_exists_isCongrOne (𝔪 : Modulus K)
    (I : integralIdealsPrimeTo 𝔪) [(I : Ideal (𝓞 K)).IsMaximal] :
    ((I : Ideal (𝓞 K)).primesOver (𝓞 (rayClassField 𝔪))).ncard = Nat.card (RayClassGroup 𝔪) ↔
      ∃ x : Kˣ, IsCongrOne 𝔪 x ∧
        ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) := by
  rw [weberRayClassField_splitsCompletely_iff, idealClass_eq_one_iff]

/-- **Residue degree formula in the Weber ray class field**: for a prime ideal `I` of `𝓞 K` prime
to `𝔪` and a prime `Q` of `𝓞 (rayClassField 𝔪)` above `I`, the inertia degree `f(Q / I)` equals
the order of `idealClass 𝔪 I` in `Cl_𝔪`. -/
theorem weberRayClassField_inertiaDeg_eq_orderOf (𝔪 : Modulus K) (I : integralIdealsPrimeTo 𝔪)
    (Q : Ideal (𝓞 (rayClassField 𝔪))) [Q.IsPrime] [Q.LiesOver (I : Ideal (𝓞 K))] :
    Q.inertiaDeg (𝓞 K) = orderOf (idealClass 𝔪 I) := by
  rw [← orderOf_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) I Q,
    ← rayClassArtinEquiv_apply, MulEquiv.orderOf_eq]

/-! ### Artin character reciprocity and conductor-discriminant compatibility -/

/-- **Artin character reciprocity equivalence**: for any number field `K` and modulus `𝔪`,
precomposition with the inverse ray-class Artin isomorphism `(rayClassArtinEquiv 𝔪).symm` defines a
multiplicative group isomorphism between ray class characters of `𝔪` and complex linear characters
of `Gal(rayClassField 𝔪 / K)`. -/
@[nolint defsWithUnderscore]
def rayCharacter_artinReciprocity_equiv (𝔪 : Modulus K) :
    RayClassCharacter 𝔪 ≃* (Gal(rayClassField 𝔪/K) →* ℂˣ) where
  toFun η := η.comp (rayClassArtinEquiv 𝔪).symm.toMonoidHom
  invFun χ := χ.comp (rayClassArtinEquiv 𝔪).toMonoidHom
  left_inv η := MonoidHom.ext fun c ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  right_inv χ := MonoidHom.ext fun σ ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  map_mul' η₁ η₂ := MonoidHom.ext fun σ ↦ rfl

/-- Evaluating the Galois character attached to `η` at the Artin symbol of `c ∈ Cl_𝔪` recovers
`η c`. -/
theorem rayCharacter_artinReciprocity_apply (𝔪 : Modulus K) (η : RayClassCharacter 𝔪)
    (c : RayClassGroup 𝔪) :
    rayCharacter_artinReciprocity_equiv 𝔪 η (rayClassArtinEquiv 𝔪 c) = η c := by
  simp only [rayCharacter_artinReciprocity_equiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

/-- Evaluating the inverse character correspondence at a ray class `c` applies the Galois
character to `rayClassArtinEquiv 𝔪 c`. -/
@[simp]
theorem rayCharacter_artinReciprocity_symm_apply (𝔪 : Modulus K)
    (χ : Gal(rayClassField 𝔪/K) →* ℂˣ) (c : RayClassGroup 𝔪) :
    (rayCharacter_artinReciprocity_equiv 𝔪).symm χ c = χ (rayClassArtinEquiv 𝔪 c) :=
  (rfl)

/-- **Frobenius evaluation of Artin character reciprocity**: for a prime ideal `I` prime to `𝔪`,
any prime `Q` of `𝓞 (rayClassField 𝔪)` above `I`, and any arithmetic Frobenius automorphism `σ`
at `Q`, the Galois character attached to `η` evaluates at `σ` to `η.onIdeals I`. -/
theorem rayCharacter_artinReciprocity_apply_frob (𝔪 : Modulus K) (η : RayClassCharacter 𝔪)
    (I : integralIdealsPrimeTo 𝔪) (Q : Ideal (𝓞 (rayClassField 𝔪))) [Q.IsPrime]
    [Q.LiesOver (I : Ideal (𝓞 K))] {σ : Gal(rayClassField 𝔪/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    rayCharacter_artinReciprocity_equiv 𝔪 η σ = η.onIdeals I := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    (isAdmissibleModulus_rayClassField 𝔪).isUnramifiedAt_of_integralIdealsPrimeTo I Q
  have hfrob : IsArithFrobAt (𝓞 K) (rayClassArtinEquiv 𝔪 (idealClass 𝔪 I)) Q := by
    rw [rayClassArtinEquiv_apply]
    exact isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) I Q
  have hEq : σ = rayClassArtinEquiv 𝔪 (idealClass 𝔪 I) :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσ hfrob
  rw [hEq, rayCharacter_artinReciprocity_apply, RayClassCharacter.onIdeals_apply]

/-- **Tower compatibility of Artin character reciprocity**: inducing a ray class character along
`h : 𝔪 ∣ 𝔫` corresponds to inflating its Galois character along restriction from
`Gal(rayClassField 𝔫 / K)` to `Gal(rayClassField 𝔪 / K)`. -/
theorem rayCharacter_artinReciprocity_tower_compat {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (η : RayClassCharacter 𝔪) (σ : Gal(rayClassField 𝔫/K)) :
    rayCharacter_artinReciprocity_equiv 𝔫 (η.induced h) σ =
      rayCharacter_artinReciprocity_equiv 𝔪 η
        ((IntermediateField.inclusion (rayClassField_mono h)).restrictNormalHom σ) := by
  obtain ⟨c, rfl⟩ := (rayClassArtinEquiv 𝔫).surjective σ
  rw [weberRayClassField_tower_artin_compat h c, rayCharacter_artinReciprocity_apply,
    rayCharacter_artinReciprocity_apply, RayClassCharacter.induced_apply]

private theorem fixedField_abelianConductor_eq_rayClassCharacter_conductor
    {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (𝔪 : Modulus K) (h : IsAdmissibleModulus K L 𝔪) (χ : Gal(L/K) →* ℂˣ) :
    abelianConductor K (IntermediateField.fixedField χ.ker) =
      RayClassCharacter.conductor (χ.comp (rayClassArtinMap 𝔪 h)) := by
  have key (𝔫 : Modulus K) :
      abelianConductor K (IntermediateField.fixedField χ.ker) ∣ 𝔫 ↔
        RayClassCharacter.conductor (χ.comp (rayClassArtinMap 𝔪 h)) ∣ 𝔫 := by
    rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_iff,
      ← HeckeCharacter.conductor_ofRayClassCharacter (χ.comp (rayClassArtinMap 𝔪 h))
        (HeckeCharacter.isFiniteOrder_ofRayClassCharacter _),
      HeckeCharacter.conductor_dvd_iff, HeckeCharacter.mem_range_ofRayClassCharacter_iff]
    constructor <;> intro hsub c hc
    · have hnorm := (mem_range_ideleClassNormMap_fixedField_iff K L χ.ker c).1 (hsub hc)
      rw [MonoidHom.mem_ker, ← rayClassArtinMap_rayClassQuotient h] at hnorm
      rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, HeckeCharacter.ofRayClassCharacter_apply,
        MonoidHom.comp_apply]
      exact hnorm
    · refine (mem_range_ideleClassNormMap_fixedField_iff K L χ.ker c).2 ?_
      rw [MonoidHom.mem_ker, ← rayClassArtinMap_rayClassQuotient h]
      have hc' := hsub hc
      rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, HeckeCharacter.ofRayClassCharacter_apply,
        MonoidHom.comp_apply] at hc'
      exact hc'
  exact Modulus.dvd_antisymm
    ((key _).2 (Modulus.dvd_refl _))
    ((key _).1 (Modulus.dvd_refl _))

/-- **Conductor preservation under Artin character reciprocity**: for every ray class character
`η` of `𝔪`, the conductor of the cyclic subextension of `rayClassField 𝔪` cut out by the kernel
of `rayCharacter_artinReciprocity_equiv 𝔪 η` equals the character conductor `η.conductor`. -/
theorem rayCharacter_artinReciprocity_conductor_eq (𝔪 : Modulus K) (η : RayClassCharacter 𝔪) :
    abelianConductor K
        (IntermediateField.fixedField (rayCharacter_artinReciprocity_equiv 𝔪 η).ker) =
      η.conductor := by
  let χ : Gal(rayClassField 𝔪/K) →* ℂˣ := rayCharacter_artinReciprocity_equiv 𝔪 η
  have hcomp : χ.comp (rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪)) = η := by
    refine MonoidHom.ext fun c ↦ ?_
    rw [MonoidHom.comp_apply, ← rayClassArtinEquiv_apply, rayCharacter_artinReciprocity_apply]
  change abelianConductor K (IntermediateField.fixedField χ.ker) = η.conductor
  rw [fixedField_abelianConductor_eq_rayClassCharacter_conductor 𝔪
    (isAdmissibleModulus_rayClassField 𝔪) χ, hcomp]

/-- **Primitivity criterion under Artin character reciprocity**: a ray class character `η` of `𝔪`
is primitive if and only if the cyclic subextension of `rayClassField 𝔪` cut out by its Galois
character has conductor equal to `𝔪`. -/
theorem rayCharacter_artinReciprocity_isPrimitive_iff (𝔪 : Modulus K) (η : RayClassCharacter 𝔪) :
    η.IsPrimitive ↔
      abelianConductor K
          (IntermediateField.fixedField (rayCharacter_artinReciprocity_equiv 𝔪 η).ker) = 𝔪 := by
  rw [RayClassCharacter.isPrimitive_iff_conductor_eq,
    rayCharacter_artinReciprocity_conductor_eq]

/-- **Prime-by-prime conductor-discriminant formula for the Weber ray class field**: at every
finite place `v` of `K`, the multiplicity of `v` in `relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪))` equals
the sum over all ray class characters `η` of `𝔪` of the conductor exponent `η.conductor.exponent v`.
-/
theorem weberRayClassField_multiplicity_relDiscr_eq_sum_conductorExponent (𝔪 : Modulus K)
    (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪))) =
      ∑ᶠ η : RayClassCharacter 𝔪, η.conductor.exponent v := by
  have h := multiplicity_relDiscr_eq_finsum_exponent_abelianConductor
    (K := K) (L := rayClassField 𝔪) ℂ v
  rw [h, ← finsum_comp_equiv (rayCharacter_artinReciprocity_equiv 𝔪).toEquiv]
  refine finsum_congr fun η ↦ ?_
  change (abelianConductor K
      (IntermediateField.fixedField (rayCharacter_artinReciprocity_equiv 𝔪 η).ker)).exponent v =
    η.conductor.exponent v
  rw [rayCharacter_artinReciprocity_conductor_eq]

/-- **Conductor-discriminant formula for the Weber ray class field**: the relative discriminant of
`rayClassField 𝔪 / K` equals the product over all ray class characters `η` of `𝔪` of the finite
parts of their conductors. -/
theorem weberRayClassField_relDiscr_eq_prod_conductor (𝔪 : Modulus K) :
    relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪)) =
      ∏ᶠ η : RayClassCharacter 𝔪, η.conductor.finitePart := by
  have h := relDiscr_eq_finprod_finitePart_abelianConductor
    (K := K) (L := rayClassField 𝔪) ℂ
  rw [h, ← finprod_comp_equiv (rayCharacter_artinReciprocity_equiv 𝔪).toEquiv]
  refine finprod_congr fun η ↦ ?_
  change (abelianConductor K
      (IntermediateField.fixedField (rayCharacter_artinReciprocity_equiv 𝔪 η).ker)).finitePart =
    η.conductor.finitePart
  rw [rayCharacter_artinReciprocity_conductor_eq]

/-- **Discriminant divisibility bound for the Weber ray class field**: the relative discriminant of
`rayClassField 𝔪 / K` divides `𝔪.finitePart ^ (|Cl_𝔪| - 1)`. -/
theorem weberRayClassField_relDiscr_dvd_pow (𝔪 : Modulus K) :
    relDiscr (𝓞 K) (𝓞 (rayClassField 𝔪)) ∣
      𝔪.finitePart ^ (Nat.card (RayClassGroup 𝔪) - 1) := by
  classical
  let : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite (RayClassCharacter 𝔪)
  rw [weberRayClassField_relDiscr_eq_prod_conductor 𝔪, finprod_eq_prod_of_fintype]
  have hcard : Fintype.card (RayClassCharacter 𝔪) = Nat.card (RayClassGroup 𝔪) := by
    rw [← Nat.card_eq_fintype_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (RayClassGroup 𝔪) ℂ
  have hsplit : (∏ η : RayClassCharacter 𝔪, η.conductor.finitePart) =
      ∏ η ∈ (Finset.univ : Finset (RayClassCharacter 𝔪)).erase 1, η.conductor.finitePart := by
    rw [← Finset.mul_prod_erase Finset.univ (fun η : RayClassCharacter 𝔪 ↦ η.conductor.finitePart)
      (Finset.mem_univ (1 : RayClassCharacter 𝔪)), RayClassCharacter.conductor_one,
      Modulus.one_finitePart, Ideal.one_eq_top.symm, one_mul]
  rw [hsplit]
  have hlen : ((Finset.univ : Finset (RayClassCharacter 𝔪)).erase 1).card =
      Nat.card (RayClassGroup 𝔪) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  calc
    ∏ η ∈ (Finset.univ : Finset (RayClassCharacter 𝔪)).erase 1, η.conductor.finitePart
        ∣ ∏ _η ∈ (Finset.univ : Finset (RayClassCharacter 𝔪)).erase 1, 𝔪.finitePart :=
      Finset.prod_dvd_prod_of_dvd _ _ fun η _ ↦ (Modulus.dvd_iff.mp η.conductor_dvd).1
    _ = 𝔪.finitePart ^ (Nat.card (RayClassGroup 𝔪) - 1) := by
      rw [Finset.prod_const, hlen]

/-! ### Character reciprocity and conductor-discriminant for abelian subextensions -/

section Subextension

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

/-- The subgroup of ray class characters of `𝔪` vanishing on the kernel of the ray-class Artin map
of a finite abelian extension `L/K`. -/
def abelianSubextensionCharacterSubgroup (𝔪 : Modulus K) (h : IsAdmissibleModulus K L 𝔪) :
    Subgroup (RayClassCharacter 𝔪) where
  carrier := {η : RayClassCharacter 𝔪 | (rayClassArtinMap 𝔪 h).ker ≤ η.ker}
  one_mem' _ _ := rfl
  mul_mem' {η₁ η₂} h₁ h₂ c hc := by
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.mp (h₁ hc),
      MonoidHom.mem_ker.mp (h₂ hc), one_mul]
  inv_mem' {η} hη c hc := by
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, MonoidHom.mem_ker.mp (hη hc), inv_one]

/-- **Subextension character reciprocity**: for a finite abelian extension `L/K` and an admissible
modulus `𝔪`, pullback along the surjective ray-class Artin map `rayClassArtinMap 𝔪 h` identifies
complex linear characters of `Gal(L / K)` with the subgroup of ray class characters of `𝔪`
vanishing on `(rayClassArtinMap 𝔪 h).ker`. -/
def abelianSubextensionCharacterEquiv (𝔪 : Modulus K) (h : IsAdmissibleModulus K L 𝔪) :
    (Gal(L/K) →* ℂˣ) ≃* abelianSubextensionCharacterSubgroup 𝔪 h where
  toFun χ := ⟨χ.comp (rayClassArtinMap 𝔪 h), fun c hc ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hc, map_one]⟩
  invFun η := (rayClassArtinMap 𝔪 h).liftOfSurjective (rayClassArtinMap_surjective h) ⟨η.1, η.2⟩
  left_inv χ := MonoidHom.ext fun σ ↦ by
    obtain ⟨c, rfl⟩ := rayClassArtinMap_surjective h σ
    exact MonoidHom.liftOfRightInverse_comp_apply (rayClassArtinMap 𝔪 h) _
      (Function.rightInverse_surjInv (rayClassArtinMap_surjective h)) _ c
  right_inv η := Subtype.ext <| MonoidHom.ext fun c ↦
    MonoidHom.liftOfRightInverse_comp_apply (rayClassArtinMap 𝔪 h) _
      (Function.rightInverse_surjInv (rayClassArtinMap_surjective h)) _ c
  map_mul' χ₁ χ₂ := Subtype.ext <| MonoidHom.ext fun c ↦ rfl

/-- **Conductor preservation for abelian subextensions**: for any character `χ : Gal(L / K) →* ℂˣ`
of a finite abelian extension `L/K` with admissible modulus `𝔪`, the conductor of the fixed field
`L^{ker χ}` equals the conductor of the pulled-back ray class character
`χ.comp (rayClassArtinMap 𝔪 h)`. -/
theorem abelianSubextension_character_conductor_eq (𝔪 : Modulus K) (h : IsAdmissibleModulus K L 𝔪)
    (χ : Gal(L/K) →* ℂˣ) :
    abelianConductor K (IntermediateField.fixedField χ.ker) =
      RayClassCharacter.conductor (χ.comp (rayClassArtinMap 𝔪 h)) :=
  fixedField_abelianConductor_eq_rayClassCharacter_conductor 𝔪 h χ

/-- **Conductor-discriminant formula for abelian subextensions via ray class characters**: for a
finite abelian extension `L/K` with admissible modulus `𝔪`, the relative discriminant of `L/K`
equals the product of the finite parts of the conductors of the ray class characters of `𝔪`
vanishing on `(rayClassArtinMap 𝔪 h).ker`. -/
theorem abelianSubextension_relDiscr_eq_prod_rayCharacter_conductor (𝔪 : Modulus K)
    (h : IsAdmissibleModulus K L 𝔪) :
    relDiscr (𝓞 K) (𝓞 L) =
      ∏ᶠ η : abelianSubextensionCharacterSubgroup 𝔪 h, η.1.conductor.finitePart := by
  rw [relDiscr_eq_finprod_finitePart_abelianConductor (K := K) (L := L) ℂ,
    ← finprod_comp_equiv (abelianSubextensionCharacterEquiv 𝔪 h).symm.toEquiv]
  refine finprod_congr fun η ↦ ?_
  have hχ : (abelianSubextensionCharacterEquiv 𝔪 h
      ((abelianSubextensionCharacterEquiv 𝔪 h).symm η)).1 = η.1 :=
    congrArg Subtype.val ((abelianSubextensionCharacterEquiv 𝔪 h).apply_symm_apply η)
  change (abelianConductor K (IntermediateField.fixedField
      ((abelianSubextensionCharacterEquiv 𝔪 h).symm η).ker)).finitePart =
    η.1.conductor.finitePart
  rw [abelianSubextension_character_conductor_eq 𝔪 h,
    show (((abelianSubextensionCharacterEquiv 𝔪 h).symm η).comp (rayClassArtinMap 𝔪 h)) = η.1
      from hχ]

end Subextension

end RayClassFieldTheory

/-! ### Concrete ground cases and sharpness counterexamples -/

section ConcreteGroundAndObstructions

/-- `-5` is squarefree as an integer. -/
theorem squarefree_neg_five : Squarefree (-5 : ℤ) := by
  have h5 : Squarefree (5 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  intro x hx
  exact h5 x (dvd_neg.mp (by simpa [mul_comm] using hx))

/-- **Ground case at the trivial modulus over `ℚ`**: the ray class field of `(1)` over `ℚ` has
degree `1` and trivial relative discriminant `⊤`. -/
theorem weberRayClassField_rat_trivial_finrank_and_discr :
    Module.finrank ℚ (rayClassField (Modulus.one ℚ)) = 1 ∧
      relDiscr (𝓞 ℚ) (𝓞 (rayClassField (Modulus.one ℚ))) = ⊤ := by
  have hdeg : Module.finrank ℚ (rayClassField (Modulus.one ℚ)) = 1 := by
    rw [show rayClassField (Modulus.one ℚ) = hilbertClassField ℚ from rfl,
      finrank_hilbertClassField, Rat.classNumber_eq]
  refine ⟨hdeg, ?_⟩
  have hcard : Nat.card (RayClassGroup (Modulus.one ℚ)) = 1 := by
    rw [← finrank_rayClassField, hdeg]
  have hdvd := weberRayClassField_relDiscr_dvd_pow (Modulus.one ℚ)
  rw [hcard, Nat.sub_self, pow_zero, Ideal.one_eq_top, Ideal.dvd_iff_le, top_le_iff] at hdvd
  exact hdvd

/-- **Ground case at `(4)·∞` over `ℚ`**: the ray class group of `(4)·∞` has order `2`, the Weber
ray class field `K_{(4)·∞}` has degree `2` over `ℚ`, both `RayClassCharacter ((4)·∞)` and
`Gal(K_{(4)·∞} / ℚ) →* ℂˣ` have cardinality `2`, every `ℚ`-embedding of `ℚ(i) = CyclotomicField 4 ℚ`
into `SeparableClosure ℚ` lands in `K_{(4)·∞}`, and the relative discriminant divides `(4)`. -/
theorem weberRayClassField_rat_four_inf_finrank_and_chars :
    Nat.card (RayClassGroup (ratModulus 4 (by decide))) = 2 ∧
      Module.finrank ℚ (rayClassField (ratModulus 4 (by decide))) = 2 ∧
      Nat.card (RayClassCharacter (ratModulus 4 (by decide))) = 2 ∧
      Nat.card (Gal(rayClassField (ratModulus 4 (by decide))/ℚ) →* ℂˣ) = 2 ∧
      (∀ ι : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ,
        ι.fieldRange ≤ rayClassField (ratModulus 4 (by decide))) ∧
      relDiscr (𝓞 ℚ) (𝓞 (rayClassField (ratModulus 4 (by decide)))) ∣
        (ratModulus 4 (by decide)).finitePart := by
  have hcard : Nat.card (RayClassGroup (ratModulus 4 (by decide))) = 2 := by
    rw [Nat.card_congr (ratModulusEquivZMod 4 (by decide)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    decide
  have hfin : Module.finrank ℚ (rayClassField (ratModulus 4 (by decide))) = 2 := by
    rw [finrank_rayClassField, hcard]
  have hray : Nat.card (RayClassCharacter (ratModulus 4 (by decide))) = 2 := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (RayClassGroup _) ℂ, hcard]
  have hgal : Nat.card (Gal(rayClassField (ratModulus 4 (by decide))/ℚ) →* ℂˣ) = 2 := by
    rw [← Nat.card_congr (rayCharacter_artinReciprocity_equiv (ratModulus 4 (by decide))).toEquiv,
      hray]
  have hemb : ∀ ι : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ,
      ι.fieldRange ≤ rayClassField (ratModulus 4 (by decide)) := fun ι ↦ by
    have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    have : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
      IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
    rw [weberRayClassField_le_iff_abelianConductor_dvd,
      abelianConductor_cyclotomic_eq_ratModulus 4 (CyclotomicField 4 ℚ) (by decide) (by decide)]
  have hdvd : relDiscr (𝓞 ℚ) (𝓞 (rayClassField (ratModulus 4 (by decide)))) ∣
      (ratModulus 4 (by decide)).finitePart := by
    have h := weberRayClassField_relDiscr_dvd_pow (ratModulus 4 (by decide))
    simpa [hcard] using h
  exact ⟨hcard, hfin, hray, hgal, hemb, hdvd⟩

private theorem hilbertClassField_relDiscr_eq_top {K : Type} [Field K] [NumberField K] :
    relDiscr (𝓞 K) (𝓞 (rayClassField (Modulus.one K))) = ⊤ := by
  have hdvd := weberRayClassField_relDiscr_dvd_pow (Modulus.one K)
  rw [Modulus.one_finitePart, Ideal.one_eq_top.symm, one_pow, Ideal.one_eq_top,
    Ideal.dvd_iff_le, top_le_iff] at hdvd
  exact hdvd

private theorem card_gal_char_rayClassField_eq_finrank {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) :
    Nat.card (Gal(rayClassField 𝔪/K) →* ℂˣ) = Module.finrank K (rayClassField 𝔪) := by
  rw [← Nat.card_congr (rayCharacter_artinReciprocity_equiv 𝔪).toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (RayClassGroup 𝔪) ℂ,
    ← finrank_rayClassField 𝔪]

/-- **Ground case over `ℚ(√-5)`**: the Hilbert class field (Weber ray class field at the trivial
modulus) of `ℚ(√-5)` has degree `2`, is unramified at all finite and infinite places, has trivial
relative discriminant `⊤`, and admits exactly `2` complex Galois characters. -/
theorem weberRayClassField_sqrt_neg_five_hilbert_finrank_and_unramified :
    let K := TauCeti.Multiquadratic.candidateGenusFieldBase squarefree_neg_five
    let _ : Algebra K (SeparableClosure K) :=
      (separableClosure K (AlgebraicClosure K)).toSubalgebra.algebra
    let _ : ∀ F : IntermediateField K (SeparableClosure K), Algebra K F :=
      fun F ↦ F.toSubalgebra.algebra
    let _ : ∀ F : IntermediateField K (SeparableClosure K), Module K F :=
      fun _ ↦ Algebra.toModule
    Module.finrank K (rayClassField (Modulus.one K)) = 2 ∧
      (∀ w : HeightOneSpectrum (𝓞 (rayClassField (Modulus.one K))),
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
      IsUnramifiedAtInfinitePlaces K (rayClassField (Modulus.one K)) ∧
      relDiscr (𝓞 K) (𝓞 (rayClassField (Modulus.one K))) = ⊤ ∧
      Nat.card (Gal(rayClassField (Modulus.one K)/K) →* ℂˣ) = 2 := by
  intro K _ _ _
  have hdeg : Module.finrank K (rayClassField (Modulus.one K)) = 2 :=
    finrank_hilbertClassField_sqrt_neg_five squarefree_neg_five
  exact ⟨hdeg, isUnramifiedAt_hilbertClassField K,
    isUnramifiedAtInfinitePlaces_hilbertClassField K,
    hilbertClassField_relDiscr_eq_top,
    (card_gal_char_rayClassField_eq_finrank (Modulus.one K)).trans hdeg⟩

/-- **Sharpness counterexample (omitting the archimedean place `∞`)**: replacing `(4)·∞` by the
purely finite modulus `(4)` collapses the ray class group order and ray class field degree over `ℚ`
from `2` to `1`, `(4)` is not admissible for `ℚ(i) = CyclotomicField 4 ℚ`, and no `ℚ`-embedding of
`ℚ(i)` lands inside `rayClassField (ratFiniteModulus 4 _)`. -/
theorem ratFiniteModulus_four_finrank_eq_one_and_not_admissible_gaussian :
    Nat.card (RayClassGroup (ratFiniteModulus 4 (by decide))) = 1 ∧
      Module.finrank ℚ (rayClassField (ratFiniteModulus 4 (by decide))) = 1 ∧
      ¬ IsAdmissibleModulus ℚ (CyclotomicField 4 ℚ) (ratFiniteModulus 4 (by decide)) ∧
      ∀ ι : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ,
        ¬ ι.fieldRange ≤ rayClassField (ratFiniteModulus 4 (by decide)) := by
  have h2 : 2 * Nat.card (RayClassGroup (ratFiniteModulus 4 (by decide))) = (4 : ℕ).totient :=
    two_mul_card_rayClassGroup_ratFiniteModulus (by decide)
  have htot : (4 : ℕ).totient = 2 := by decide
  have hcard : Nat.card (RayClassGroup (ratFiniteModulus 4 (by decide))) = 1 := by
    omega
  have hdeg : Module.finrank ℚ (rayClassField (ratFiniteModulus 4 (by decide))) = 1 := by
    rw [finrank_rayClassField, hcard]
  have hnot : ¬ IsAdmissibleModulus ℚ (CyclotomicField 4 ℚ) (ratFiniteModulus 4 (by decide)) := by
    have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact not_isAdmissibleModulus_of_forall_ne 2 Rat.isReal_infinitePlace (by simp)
      (n := 2) (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)) (by norm_num)
  refine ⟨hcard, hdeg, hnot, fun ι hle ↦ hnot ?_⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
  exact (isAdmissibleModulus_iff_le_rayClassField (ratFiniteModulus 4 (by decide)) ι).2 hle

/-- **Sharpness counterexample (omitting the finite part `(4)`)**: neither the trivial modulus `(1)`
nor the narrow modulus `∞` is admissible for `ℚ(i) = CyclotomicField 4 ℚ`, while there exists a
nontrivial primitive quadratic (order-`2`) ray class character of `(4)·∞` whose conductor and
associated Galois fixed-field conductor both equal `(4)·∞`. -/
theorem ratModulus_one_not_admissible_gaussian_and_primitive_char :
    ¬ IsAdmissibleModulus ℚ (CyclotomicField 4 ℚ) (Modulus.one ℚ) ∧
      ¬ IsAdmissibleModulus ℚ (CyclotomicField 4 ℚ) (narrowModulus ℚ) ∧
      ∃ η : RayClassCharacter (ratModulus 4 (by decide)),
        η ≠ 1 ∧ orderOf η = 2 ∧ η.IsPrimitive ∧
          η.conductor = ratModulus 4 (by decide) ∧
          abelianConductor ℚ
              (IntermediateField.fixedField
                (rayCharacter_artinReciprocity_equiv (ratModulus 4 (by decide)) η).ker) =
            ratModulus 4 (by decide) := by
  let 𝔪₄ : Modulus ℚ := ratModulus 4 (by decide)
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : NeZero (4 : ℕ) := ⟨by decide⟩
  have hcond_Qi : abelianConductor ℚ (CyclotomicField 4 ℚ) = 𝔪₄ :=
    abelianConductor_cyclotomic_eq_ratModulus 4 (CyclotomicField 4 ℚ) (by decide) (by decide)
  have hnot_one : ¬ IsAdmissibleModulus ℚ (CyclotomicField 4 ℚ) (Modulus.one ℚ) :=
    not_isAdmissibleModulus_one_Qi (CyclotomicField 4 ℚ)
  have hnot_narrow : ¬ IsAdmissibleModulus ℚ (CyclotomicField 4 ℚ) (narrowModulus ℚ) := by
    rw [isAdmissibleModulus_iff_abelianConductor_dvd, hcond_Qi, Modulus.dvd_iff,
      ratModulus_finitePart, narrowModulus_finitePart, Ideal.dvd_iff_le, top_le_iff,
      Ideal.span_singleton_eq_top]
    rintro ⟨hunit, -⟩
    have h4 : IsUnit (4 : ℤ) := by
      have hm := hunit.map Rat.ringOfIntegersEquiv.toRingHom
      rwa [map_natCast] at hm
    exact (by decide : ¬ IsUnit (4 : ℤ)) h4
  have hcard : Nat.card (RayClassGroup 𝔪₄) = 2 := by
    rw [Nat.card_congr (ratModulusEquivZMod 4 (by decide)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    decide
  have hne_one : ∃ c : RayClassGroup 𝔪₄, c ≠ 1 := by
    by_contra hall
    push Not at hall
    have : Subsingleton (RayClassGroup 𝔪₄) :=
      ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    have h1 : Nat.card (RayClassGroup 𝔪₄) = 1 := Nat.card_unique
    omega
  obtain ⟨c₀, hc₀⟩ := hne_one
  obtain ⟨η, hηc₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (RayClassGroup 𝔪₄) ℂ hc₀
  have hη_ne : η ≠ 1 := fun h ↦ hηc₀ (by rw [h]; rfl)
  have hη_ord : orderOf η = 2 := by
    have hray_card : Nat.card (RayClassCharacter 𝔪₄) = 2 := by
      rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (RayClassGroup _) ℂ, hcard]
    have : Fintype (RayClassCharacter 𝔪₄) := Fintype.ofFinite (RayClassCharacter 𝔪₄)
    have hpow : η ^ 2 = 1 := by
      rw [← hray_card, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime hpow hη_ne
  have hker_eq : (rayCharacter_artinReciprocity_equiv 𝔪₄ η).ker = ⊥ := by
    set χ := rayCharacter_artinReciprocity_equiv 𝔪₄ η
    have hχ_ne : χ ≠ 1 := fun h ↦ hη_ne <|
      (rayCharacter_artinReciprocity_equiv 𝔪₄).injective (h.trans (map_one _).symm)
    have hGcard : Nat.card Gal(rayClassField 𝔪₄/ℚ) = 2 := by
      rw [← Nat.card_congr (rayClassArtinEquiv 𝔪₄).toEquiv, hcard]
    have hdvd : Nat.card χ.ker ∣ 2 := by
      rw [← hGcard]
      exact Subgroup.card_subgroup_dvd_card χ.ker
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have htop : χ.ker = ⊤ := Subgroup.eq_top_of_card_eq _ (h2.trans hGcard.symm)
      exact hχ_ne (MonoidHom.ext fun σ ↦ MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top σ))
  have hcond_eq : RayClassCharacter.conductor η = 𝔪₄ := by
    have hbot := rayCharacter_artinReciprocity_conductor_eq 𝔪₄ η
    rw [hker_eq] at hbot
    rw [← hbot]
    let Ebot := IntermediateField.fixedField (⊥ : Subgroup Gal(rayClassField 𝔪₄/ℚ))
    have hnorm_top :
        (ideleClassNormMap ℚ Ebot :
          IdeleClassGroup (𝓞 Ebot) Ebot →* IdeleClassGroup (𝓞 ℚ) ℚ).range =
        raySubgroup 𝔪₄ := by
      ext c
      rw [mem_range_ideleClassNormMap_fixedField_iff ℚ (rayClassField 𝔪₄) ⊥,
        Subgroup.mem_bot, ← MonoidHom.mem_ker, ker_ideleClassArtinMap,
        range_ideleClassNormMap_rayClassField]
    rw [abelianConductor_eq_rayClassConductor_bot_of_range_eq hnorm_top,
      ← abelianConductor_cyclotomic_eq_rayClassConductor_bot 4 (CyclotomicField 4 ℚ), hcond_Qi]
  have hprim : RayClassCharacter.IsPrimitive η :=
    (RayClassCharacter.isPrimitive_iff_conductor_eq η).2 hcond_eq
  have hfixed_cond :
      abelianConductor ℚ
          (IntermediateField.fixedField (rayCharacter_artinReciprocity_equiv 𝔪₄ η).ker) = 𝔪₄ :=
    (rayCharacter_artinReciprocity_conductor_eq 𝔪₄ η).trans hcond_eq
  exact ⟨hnot_one, hnot_narrow, η, hη_ne, hη_ord, hprim, hcond_eq, hfixed_cond⟩

end ConcreteGroundAndObstructions

end PaperLib
