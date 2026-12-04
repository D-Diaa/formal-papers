module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Separable Dominant Morphisms, Separable Integral Intersections, and Affine Factorization

Separable integral-closure intersections (`separableIntegralSubalgebra`, `separableInterSubalgebra`,
`separableInterRestrict`, `isLocalization_separableInterSubalgebra`), generic étaleness
(`exists_away_etale_of_isSeparable_fractionRing`), separable dominant morphisms
(`AlgebraicGeometry.Scheme.Hom.IsSeparableMorphism`), affine radicial–separable factorization
(`AlgebraicGeometry.Scheme.Hom.affine_radicial_separable_factorization`), and $\mathbb{F}_2[T]$
witnesses (`not_isSeparableMorphism_specMap_frobenius_polynomial_zmod_two`).

## Main declarations
* `separableIntegralSubalgebra`, `separableInterSubalgebra`, `separableInterRestrict`,
  `isIntegrallyClosed_separableInterSubalgebra`, `isFractionRing_separableInterSubalgebra`,
  `exists_pow_mem_separableInterSubalgebra`,
  `bijective_separableInterRestrict_of_isIntegrallyClosed`,
  `isLocalization_separableInterSubalgebra`, `isLocalization_away_separableInterSubalgebra`,
  `exists_away_etale_of_isSeparable_fractionRing`
* `AlgebraicGeometry.Scheme.Hom.functionFieldAlgebra`,
  `AlgebraicGeometry.Scheme.Hom.IsSeparableMorphism`,
  `AlgebraicGeometry.Scheme.Hom.affine_radicial_separable_factorization`,
  `AlgebraicGeometry.Scheme.Hom.not_isSeparableMorphism_specMap_frobenius_polynomial_zmod_two`
-/

@[expose] public section

open scoped nonZeroDivisors IntermediateField
section SeparableInterSubalgebra
variable (A K L B : Type*) [CommRing A] [Field K] [Field L] [CommRing B] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra A B] [Algebra B L]
  [IsScalarTower A B L]

/-- The $A$-subalgebra $A^s \subseteq L$ of elements integral over $A$ and separable over $K$. -/
noncomputable def separableIntegralSubalgebra : Subalgebra A L :=
  integralClosure A L ⊓ (separableClosure K L).toSubalgebra.restrictScalars A

/-- Definitional equation for `separableIntegralSubalgebra A K L`. -/
theorem separableIntegralSubalgebra_def : separableIntegralSubalgebra A K L =
    integralClosure A L ⊓ (separableClosure K L).toSubalgebra.restrictScalars A := rfl

/-- The $A$-subalgebra $A' = A^s \cap B \subseteq B$ of $A$-integral, $K$-separable elements. -/
noncomputable def separableInterSubalgebra : Subalgebra A B :=
  (separableIntegralSubalgebra A K L).comap (IsScalarTower.toAlgHom A B L)

/-- Definitional equation for `separableInterSubalgebra A K L B`. -/
theorem separableInterSubalgebra_def : separableInterSubalgebra A K L B =
    (separableIntegralSubalgebra A K L).comap (IsScalarTower.toAlgHom A B L) := rfl

section Membership
variable {A K L B}

/-- Membership characterization for `separableIntegralSubalgebra A K L`: an element of $L$ lies in
$A^s$ iff it is integral over $A$ and separable over $K$. -/
@[simp, grind =] theorem mem_separableIntegralSubalgebra_iff {x : L} :
    x ∈ separableIntegralSubalgebra A K L ↔ IsIntegral A x ∧ IsSeparable K x := Iff.rfl

/-- Membership characterization for `separableInterSubalgebra A K L B`: an element $b \in B$ lies
in $A'$ iff its image in $L$ is integral over $A$ and separable over $K$. -/
@[simp, grind =] theorem mem_separableInterSubalgebra_iff {b : B} :
    b ∈ separableInterSubalgebra A K L B ↔
      IsIntegral A (algebraMap B L b) ∧ IsSeparable K (algebraMap B L b) := Iff.rfl

/-- When $B / A$ is integral, an element $b \in B$ lies in `separableInterSubalgebra A K L B` iff
its image in $L$ is separable over $K$. -/
theorem mem_separableInterSubalgebra_iff_of_isIntegral [Algebra.IsIntegral A B] {b : B} :
    b ∈ separableInterSubalgebra A K L B ↔ IsSeparable K (algebraMap B L b) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom A B L), h⟩⟩
end Membership

namespace Subalgebra

/-- Integrality of `separableInterSubalgebra A K L B` over $A$ when $B / A$ is integral. -/
instance instIsIntegralSeparableInterSubalgebra [Algebra.IsIntegral A B] :
    Algebra.IsIntegral A (separableInterSubalgebra A K L B) :=
  ⟨fun x ↦ (isIntegral_algHom_iff (separableInterSubalgebra A K L B).val Subtype.val_injective).mp
    (Algebra.IsIntegral.isIntegral x.1)⟩

/-- Canonical algebra structure on `separableClosure K L` over `separableInterSubalgebra`. -/
noncomputable instance instAlgebraSeparableInterSeparableClosure :
    Algebra (separableInterSubalgebra A K L B) (separableClosure K L) :=
  ((((IsScalarTower.toAlgHom A B L).comp (separableInterSubalgebra A K L B).val)).codRestrict
    ((separableClosure K L).toSubalgebra.restrictScalars A) (fun x ↦ x.2.2)).toRingHom.toAlgebra

/-- Over a Noetherian ring $A$, module-finiteness of $B$ implies module-finiteness of $A'$. -/
instance moduleFinite_separableInterSubalgebra_of_finite [IsNoetherianRing A] [Module.Finite A B] :
    Module.Finite A (separableInterSubalgebra A K L B) :=
  have : IsNoetherian A B := isNoetherian_of_isNoetherianRing_of_finite A B
  have : IsNoetherian A (separableInterSubalgebra A K L B) := isNoetherian_of_ker_bot
    (separableInterSubalgebra A K L B).val.toLinearMap
    (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
  Module.IsNoetherian.finite A (separableInterSubalgebra A K L B)

end Subalgebra

variable {A K L B} in
/-- Coercion to $L$ of the canonical algebra map from `separableInterSubalgebra A K L B` to
`separableClosure K L`. -/
@[simp, grind =]
theorem coe_algebraMap_separableInterSubalgebra_separableClosure
    (x : separableInterSubalgebra A K L B) :
    (algebraMap (separableInterSubalgebra A K L B) (separableClosure K L) x : L) =
      algebraMap B L x.1 := rfl

/-- `separableInterSubalgebra A K L B` is integrally closed when $B$ is integrally closed in $L$. -/
theorem isIntegrallyClosed_separableInterSubalgebra [IsIntegrallyClosedIn B L] :
    IsIntegrallyClosed (separableInterSubalgebra A K L B) := by
  have hB := isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn B L›
  have : IsIntegrallyClosed (integralClosure A (separableClosure K L)) :=
    .of_isIntegrallyClosedIn (integralClosure A (separableClosure K L)) (separableClosure K L)
  let φ : separableInterSubalgebra A K L B →+* integralClosure A (separableClosure K L) :=
    { toFun x := ⟨⟨algebraMap B L x.1, x.2.2⟩, (isIntegral_algHom_iff
        ((separableClosure K L).val.restrictScalars A) Subtype.val_injective).mp x.2.1⟩
      map_one' := Subtype.ext <| Subtype.ext <| map_one _
      map_zero' := Subtype.ext <| Subtype.ext <| map_zero _
      map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))
      map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _)) }
  refine .of_equiv (RingEquiv.ofBijective φ ⟨fun x y hxy ↦ Subtype.ext <| hB.1 <|
    congrArg (fun z : integralClosure A (separableClosure K L) ↦ (z.1 : L)) hxy, fun y ↦ ?_⟩).symm
  have hyA : IsIntegral A (y.1 : L) := (isIntegral_algHom_iff
    ((separableClosure K L).val.restrictScalars A) Subtype.val_injective).mpr y.2
  obtain ⟨b, hb⟩ := hB.2 hyA.tower_top
  exact ⟨⟨b, by rw [mem_separableInterSubalgebra_iff, hb]; exact ⟨hyA, y.1.2⟩⟩,
    Subtype.ext (Subtype.ext hb)⟩

/-- For integral faithful domains $A \to B$ (`L = Frac B`), `Frac A' = separableClosure K L`. -/
theorem isFractionRing_separableInterSubalgebra [IsDomain A] [IsDomain B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] [IsFractionRing B L] :
    IsFractionRing (separableInterSubalgebra A K L B) (separableClosure K L) := by
  let A' := separableInterSubalgebra A K L B
  refine ⟨⟨fun ⟨x, hx⟩ ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp hx <|
    Subtype.ext <| IsFractionRing.injective B L <| by
      simpa only [coe_algebraMap_separableInterSubalgebra_separableClosure, ZeroMemClass.coe_zero,
        map_zero] using congrArg Subtype.val h0, ?_, fun {x y} hxy ↦ ⟨1, by
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext (IsFractionRing.injective B L (congrArg Subtype.val hxy))⟩⟩⟩
  rintro ⟨z, hz⟩; obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq B⁰ z
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  obtain ⟨c, a, ha0, hac⟩ :=
    Algebra.IsAlgebraic.exists_smul_eq_mul A (1 : B) (nonZeroDivisors.coe_ne_zero s)
  rw [Algebra.smul_def, mul_one] at hac
  have hbc_eq : algebraMap B L (b * c) =
      algebraMap K L (algebraMap A K a) * IsLocalization.mk' L b s := by
    rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L, hac, map_mul,
      map_mul, mul_comm (algebraMap B L s), mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mul_cancel_left, mul_comm]
  have haA' : algebraMap A A' a ∈ A'⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
    ha0 ((FaithfulSMul.algebraMap_injective A B) (by simpa using congrArg Subtype.val h0))
  refine ⟨⟨⟨b * c, (Algebra.IsIntegral.isIntegral (b * c)).map (IsScalarTower.toAlgHom A B L),
    hbc_eq ▸ mul_mem (algebraMap_mem (separableClosure K L) _) hz⟩, ⟨algebraMap A A' a, haA'⟩⟩,
    Subtype.ext ?_⟩
  change IsLocalization.mk' L b s * algebraMap B L (algebraMap A A' a).1 = algebraMap B L (b * c)
  rw [Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply A B L,
    IsScalarTower.algebraMap_apply A K L, hbc_eq, mul_comm]

/-- In `[ExpChar K q]` with $B / A$ integral, every $b \in B$ has some $b^{q^n} \in A'$. -/
theorem exists_pow_mem_separableInterSubalgebra [Algebra.IsIntegral A B] (q : ℕ) [ExpChar K q]
    (b : B) : ∃ n : ℕ, b ^ q ^ n ∈ separableInterSubalgebra A K L B := by
  let x : L := algebraMap B L b; let E : IntermediateField K L := K⟮x⟯
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_adjoin_simple
    (((Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B L)).tower_top)
  have : ExpChar (separableClosure K E) q :=
    expChar_of_injective_algebraMap (algebraMap K (separableClosure K E)).injective q
  have : IsPurelyInseparable (separableClosure K E) E := separableClosure.isPurelyInseparable K E
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K E) q
    (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : E)
  refine ⟨n, mem_separableInterSubalgebra_iff.mpr
    ⟨(Algebra.IsIntegral.isIntegral (R := A) (b ^ q ^ n)).map (IsScalarTower.toAlgHom A B L), ?_⟩⟩
  have hval : algebraMap B L (b ^ q ^ n) = (y : L) := by
    rw [map_pow]; exact congrArg (fun z : E ↦ (z : L)) hy.symm
  exact hval ▸ IsSeparable.map E.val Subtype.val_injective y.2
end SeparableInterSubalgebra
section SeparableInterRestriction
variable (A K L C M B : Type*) [CommRing A] [Field K] [Field L] [CommRing C] [Field M] [CommRing B]
  [Algebra A C] [Algebra C B] [Algebra A B] [IsScalarTower A C B] [Algebra.IsIntegral A C]
  [Algebra A K] [Algebra C M] [Algebra B L] [Algebra K M] [Algebra M L] [Algebra K L] [Algebra A L]
  [Algebra C L] [IsScalarTower K M L] [IsScalarTower C M L] [IsScalarTower C B L]
  [IsScalarTower A K L] [IsScalarTower A B L] [Algebra.IsSeparable K M]

/-- Canonical $A$-algebra map $C \to A'$ when $C / A$ is integral and $M / K$ is separable. -/
noncomputable def separableInterRestrict : C →ₐ[A] separableInterSubalgebra A K L B :=
  (IsScalarTower.toAlgHom A C B).codRestrict (separableInterSubalgebra A K L B) fun c ↦ by
    rw [mem_separableInterSubalgebra_iff, IsScalarTower.toAlgHom_apply]
    have hcb : algebraMap B L (algebraMap C B c) = algebraMap M L (algebraMap C M c) := by
      rw [← IsScalarTower.algebraMap_apply C B L, IsScalarTower.algebraMap_apply C M L]
    have : IsScalarTower A C L := .of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A C B,
        ← IsScalarTower.algebraMap_apply C B L]
    exact ⟨hcb ▸ IsScalarTower.algebraMap_apply C M L c ▸
        (Algebra.IsIntegral.isIntegral c).map (IsScalarTower.toAlgHom A C L),
      hcb ▸ IsSeparable.map (IsScalarTower.toAlgHom K M L) (algebraMap M L).injective
        (Algebra.IsSeparable.isSeparable K (algebraMap C M c))⟩

variable {A K L C M B} in
/-- The underlying element in $B$ of `separableInterRestrict A K L C M B c` is
`algebraMap C B c`. -/
@[simp, grind =]
theorem coe_separableInterRestrict_apply (c : C) :
    (separableInterRestrict A K L C M B c : B) = algebraMap C B c := rfl

/-- Bijectivity of `separableInterRestrict` when $C$ is integrally closed in $M$, $B \to L$ is
faithful, and $L / M$ is purely inseparable. -/
theorem bijective_separableInterRestrict_of_isIntegrallyClosedIn [IsIntegrallyClosedIn C M]
    [FaithfulSMul B L] [IsPurelyInseparable M L] :
    Function.Bijective (separableInterRestrict A K L C M B) := by
  have hCM := isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn C M›
  refine ⟨fun c₁ c₂ h ↦ hCM.1 ((algebraMap M L).injective ?_), fun x ↦ ?_⟩
  · rw [← IsScalarTower.algebraMap_apply C M L, ← IsScalarTower.algebraMap_apply C M L,
      IsScalarTower.algebraMap_apply C B L, IsScalarTower.algebraMap_apply C B L]
    exact congrArg (fun z : separableInterSubalgebra A K L B ↦ algebraMap B L z.1) h
  · have : IsPurelyInseparable M (separableClosure M L) := .tower_bot M (separableClosure M L) L
    obtain ⟨m, hm⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable
      M (separableClosure M L) ⟨algebraMap B L x.1, IsSeparable.tower_top M x.2.2⟩
    have hmL : algebraMap M L m = algebraMap B L x.1 := congrArg Subtype.val hm
    let : Algebra A M := ((algebraMap C M).comp (algebraMap A C)).toAlgebra
    have : IsScalarTower A C M := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower A M L := .of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A C M, ← IsScalarTower.algebraMap_apply C M L,
        IsScalarTower.algebraMap_apply C B L, ← IsScalarTower.algebraMap_apply A C B,
        ← IsScalarTower.algebraMap_apply A B L]
    obtain ⟨c, hc⟩ := hCM.2 (IsIntegral.tower_top ((isIntegral_algHom_iff
      (IsScalarTower.toAlgHom A M L) (algebraMap M L).injective).mp (hmL.symm ▸ x.2.1)))
    exact ⟨c, Subtype.ext <| FaithfulSMul.algebraMap_injective B L <| by
      rw [coe_separableInterRestrict_apply, ← IsScalarTower.algebraMap_apply C B L,
        IsScalarTower.algebraMap_apply C M L, hc, hmL]⟩

/-- Bijectivity of `separableInterRestrict` for integrally closed $C$ with $M = \mathrm{Frac}(C)$,
faithful $B \to L$, and purely inseparable $L / M$. -/
theorem bijective_separableInterRestrict_of_isIntegrallyClosed [IsIntegrallyClosed C]
    [IsFractionRing C M] [FaithfulSMul B L] [IsPurelyInseparable M L] :
    Function.Bijective (separableInterRestrict A K L C M B) :=
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn M).mp ‹IsIntegrallyClosed C›
  bijective_separableInterRestrict_of_isIntegrallyClosedIn A K L C M B
end SeparableInterRestriction

/-- Bijectivity of `algebraMap A C` for integral $C / A$ with `IsIntegrallyClosedIn A K`, faithful
$C \to M$, and surjective $K \to M$. -/
theorem bijective_algebraMap_of_isIntegrallyClosedIn_of_surjective_fraction (A K C M : Type*)
    [CommRing A] [Field K] [CommRing C] [Field M] [Algebra A K] [IsIntegrallyClosedIn A K]
    [Algebra A C] [Algebra.IsIntegral A C] [Algebra C M] [FaithfulSMul C M] [Algebra K M]
    [Algebra A M] [IsScalarTower A K M] [IsScalarTower A C M]
    (hsurj : Function.Surjective (algebraMap K M)) : Function.Bijective (algebraMap A C) := by
  have hA := isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn A K›
  refine ⟨fun a₁ a₂ h ↦ hA.1 ((algebraMap K M).injective ?_), fun c ↦ ?_⟩
  · rw [← IsScalarTower.algebraMap_apply A K M, ← IsScalarTower.algebraMap_apply A K M,
      IsScalarTower.algebraMap_apply A C M, IsScalarTower.algebraMap_apply A C M, h]
  · obtain ⟨k, hk⟩ := hsurj (algebraMap C M c)
    obtain ⟨a, ha⟩ := hA.2 ((isIntegral_algHom_iff (IsScalarTower.toAlgHom A K M)
      (algebraMap K M).injective).mp
      (hk.symm ▸ (Algebra.IsIntegral.isIntegral c).map (IsScalarTower.toAlgHom A C M)))
    exact ⟨a, FaithfulSMul.algebraMap_injective C M (by
      rw [← IsScalarTower.algebraMap_apply A C M, IsScalarTower.algebraMap_apply A K M, ha, hk])⟩
section SeparableInterLocalization
variable {A Aₘ K L B Bₘ : Type*} [CommRing A] [CommRing Aₘ] [Field K] [Field L] [CommRing B]
  [CommRing Bₘ] [Algebra A Aₘ] [Algebra B Bₘ] [Algebra A B] [Algebra Aₘ Bₘ] [Algebra A Bₘ]
  [IsScalarTower A B Bₘ] [IsScalarTower A Aₘ Bₘ] [Algebra A K] [Algebra Aₘ K]
  [IsScalarTower A Aₘ K] [Algebra K L] [Algebra A L] [Algebra Aₘ L] [Algebra B L] [Algebra Bₘ L]
  [IsScalarTower B Bₘ L] [IsScalarTower A K L] [IsScalarTower A B L] [IsScalarTower Aₘ K L]
  [IsScalarTower Aₘ Bₘ L]

/-- Localization invariance of `separableInterSubalgebra` at any submonoid $M \subseteq A$. -/
theorem isLocalization_separableInterSubalgebra (M : Submonoid A) [IsLocalization M Aₘ]
    [IsLocalization (Algebra.algebraMapSubmonoid B M) Bₘ]
    [Algebra (separableInterSubalgebra A K L B) (separableInterSubalgebra Aₘ K L Bₘ)]
    [IsScalarTower (separableInterSubalgebra A K L B) (separableInterSubalgebra Aₘ K L Bₘ) Bₘ]
    [IsScalarTower A (separableInterSubalgebra A K L B) (separableInterSubalgebra Aₘ K L Bₘ)] :
    IsLocalization (Algebra.algebraMapSubmonoid (separableInterSubalgebra A K L B) M)
      (separableInterSubalgebra Aₘ K L Bₘ) := by
  let A' := separableInterSubalgebra A K L B; let Aₘ' := separableInterSubalgebra Aₘ K L Bₘ
  refine ⟨⟨fun ⟨_, m, hm, rfl⟩ ↦ ?_, fun ⟨s, hs_int, hs_sep⟩ ↦ ?_, ?_⟩⟩
  · convert (IsLocalization.map_units (S := Aₘ) ⟨m, hm⟩).map (algebraMap Aₘ Aₘ') using 1
    exact (IsScalarTower.algebraMap_apply A A' Aₘ' m).symm.trans
      (IsScalarTower.algebraMap_apply A Aₘ Aₘ' m)
  · obtain ⟨⟨x, _, m₁, hm₁, rfl⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B M) s
    dsimp only at e
    have : IsScalarTower A Aₘ L := .of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A Aₘ K,
        ← IsScalarTower.algebraMap_apply Aₘ K L]
    obtain ⟨⟨m₂, hm₂⟩, hm₂s⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization M (algebraMap Bₘ L s) hs_int
    rw [Submonoid.smul_def, Algebra.smul_def] at hm₂s
    have heL : algebraMap Bₘ L s * algebraMap A L m₁ = algebraMap B L x := by
      simpa only [map_mul, ← IsScalarTower.algebraMap_apply B Bₘ L,
        ← IsScalarTower.algebraMap_apply A B L] using congrArg (algebraMap Bₘ L) e
    have hm₂x_int : IsIntegral A (algebraMap B L (m₂ • x)) := by
      have hmul : IsIntegral A ((algebraMap A L m₂ * algebraMap Bₘ L s) * algebraMap A L m₁) :=
        hm₂s.mul isIntegral_algebraMap
      rwa [mul_assoc, heL, IsScalarTower.algebraMap_apply A B L, ← map_mul,
        ← Algebra.smul_def] at hmul
    have hm₂x_sep : IsSeparable K (algebraMap B L (m₂ • x)) := by
      change algebraMap B L (m₂ • x) ∈ separableClosure K L
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L, ← heL,
        IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L]
      exact mul_mem (algebraMap_mem _ _) (mul_mem hs_sep (algebraMap_mem _ _))
    refine ⟨⟨⟨m₂ • x, hm₂x_int, hm₂x_sep⟩, _, m₁ * m₂, mul_mem hm₁ hm₂, rfl⟩, Subtype.ext ?_⟩
    have h1 : ((algebraMap A' Aₘ' (algebraMap A A' (m₁ * m₂)) : Aₘ') : Bₘ) =
        algebraMap A Bₘ (m₁ * m₂) := by
      rw [← IsScalarTower.algebraMap_apply A A' Aₘ', Subalgebra.coe_algebraMap,
        IsScalarTower.algebraMap_apply A Aₘ Bₘ]
    have h2 : ((algebraMap A' Aₘ' ⟨m₂ • x, hm₂x_int, hm₂x_sep⟩ : Aₘ') : Bₘ) =
        algebraMap B Bₘ (m₂ • x) := (IsScalarTower.algebraMap_apply A' Aₘ' Bₘ _).symm
    change s * ((algebraMap A' Aₘ' (algebraMap A A' (m₁ * m₂)) : Aₘ') : Bₘ) =
      ((algebraMap A' Aₘ' ⟨m₂ • x, hm₂x_int, hm₂x_sep⟩ : Aₘ') : Bₘ)
    rw [h1, h2, Algebra.smul_def, IsScalarTower.algebraMap_apply A B Bₘ,
      map_mul, map_mul, map_mul, ← mul_assoc, e, mul_comm]
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    have hBm : algebraMap B Bₘ a = algebraMap B Bₘ b := by
      have h1 := congrArg (algebraMap Aₘ' Bₘ) e
      rwa [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
    obtain ⟨⟨_, m, hm, rfl⟩, hm_eq⟩ :=
      (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid B M) Bₘ).mp hBm
    exact ⟨⟨_, m, hm, rfl⟩, Subtype.ext (by simpa using hm_eq)⟩

/-- Principal-open specialization of `isLocalization_separableInterSubalgebra` away from `a`. -/
theorem isLocalization_away_separableInterSubalgebra (a : A) [IsLocalization.Away a Aₘ]
    [IsLocalization.Away (algebraMap A B a) Bₘ]
    [Algebra (separableInterSubalgebra A K L B) (separableInterSubalgebra Aₘ K L Bₘ)]
    [IsScalarTower (separableInterSubalgebra A K L B) (separableInterSubalgebra Aₘ K L Bₘ) Bₘ]
    [IsScalarTower A (separableInterSubalgebra A K L B) (separableInterSubalgebra Aₘ K L Bₘ)] :
    IsLocalization.Away (algebraMap A (separableInterSubalgebra A K L B) a)
      (separableInterSubalgebra Aₘ K L Bₘ) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers a)) Bₘ := by
    convert (inferInstance : IsLocalization.Away (algebraMap A B a) Bₘ); simp
  convert isLocalization_separableInterSubalgebra (A := A) (Aₘ := Aₘ) (K := K) (L := L)
    (B := B) (Bₘ := Bₘ) (Submonoid.powers a); simp
end SeparableInterLocalization

/-- Generic étaleness of a module-finite extension of domains over a Noetherian domain $A$ with
separable fraction-field extension. -/
theorem exists_away_etale_of_isSeparable_fractionRing (A K C M : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K] [CommRing C] [IsDomain C]
    [Algebra A C] [Module.Finite A C] [Field M] [Algebra C M] [IsFractionRing C M] [Algebra K M]
    [Algebra A M] [IsScalarTower A K M] [IsScalarTower A C M] [Algebra.IsSeparable K M] :
    ∃ a : A, a ≠ 0 ∧
      (let : Algebra (Localization.Away a) (Localization.Away (algebraMap A C a)) :=
        (Localization.awayMap (algebraMap A C) a).toAlgebra
      Algebra.FormallyUnramified (Localization.Away a) (Localization.Away (algebraMap A C a)) ∧
      Module.Flat (Localization.Away a) (Localization.Away (algebraMap A C a)) ∧
      Module.Finite (Localization.Away a) (Localization.Away (algebraMap A C a)) ∧
      Algebra.Etale (Localization.Away a) (Localization.Away (algebraMap A C a))) := by
  have : Algebra.IsUnramifiedAt A (⊥ : Ideal C) := by
    have : Algebra.FormallyEtale K M := .of_isSeparable K M
    have : Algebra.FormallyUnramified A K := .of_isLocalization A⁰
    have : Algebra.FormallyUnramified A M := .comp A K M
    have hsub : (⊥ : Ideal C).primeCompl = C⁰ := by
      ext x; simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
    have : IsLocalization (⊥ : Ideal C).primeCompl M := hsub ▸ inferInstance
    exact .of_equiv ((IsLocalization.algEquiv (⊥ : Ideal C).primeCompl M
      (Localization.AtPrime (⊥ : Ideal C))).restrictScalars A)
  obtain ⟨c, hc0, hunr_c⟩ :=
    Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := A) (⊥ : Ideal C)
  have : Algebra.IsAlgebraic A C := (Algebra.IsIntegral.of_finite A C).isAlgebraic
  obtain ⟨c', a₂, ha₂, hac⟩ :=
    Algebra.IsAlgebraic.exists_smul_eq_mul A (1 : C) (Ideal.mem_bot.not.mp hc0)
  rw [Algebra.smul_def, mul_one] at hac
  have : Module.FinitePresentation A C := Module.finitePresentation_of_finite A C
  let : Field (Localization A⁰) := IsFractionRing.toField A
  obtain ⟨a₁, ha₁_mem, _, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers A⁰
    (LocalizedModule.mkLinearMap A⁰ C) (Localization A⁰)
  let a := a₁ * a₂; refine ⟨a, mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp ha₁_mem) ha₂, ?_⟩
  let Aa := Localization.Away a; let Ca := Localization.Away (algebraMap A C a)
  let : Algebra Aa Ca := (Localization.awayMap (algebraMap A C) a).toAlgebra
  have : IsScalarTower A Aa Ca := .of_algebraMap_eq fun x ↦ by
    simp only [Aa, Ca, RingHom.algebraMap_toAlgebra, Localization.awayMap,
      IsLocalization.Away.map, IsLocalization.map_eq]
    exact (IsScalarTower.algebraMap_apply A C _ x).symm
  let fCa := (IsScalarTower.toAlgHom A C Ca).toLinearMap
  have : IsLocalizedModule (.powers a) fCa := isLocalizedModule_iff_isLocalization.mpr inferInstance
  have hfin : Module.Finite Aa Ca := .of_isLocalizedModule (.powers a) fCa
  have : IsNoetherianRing Aa := IsLocalization.isNoetherianRing (.powers a) Aa ‹_›
  have hfp : Algebra.FinitePresentation Aa Ca :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallyUnramified A Ca := by
    rw [← Algebra.basicOpen_subset_unramifiedLocus_iff] at hunr_c ⊢
    refine (?_ : (_ : Set (PrimeSpectrum C)) ⊆ _).trans hunr_c
    rw [show algebraMap A C a = c * (c' * algebraMap A C a₁) by
      rw [show a = a₂ * a₁ from mul_comm a₁ a₂, map_mul, hac, mul_assoc],
      PrimeSpectrum.basicOpen_mul]; exact Set.inter_subset_left
  have hunr_rel : Algebra.FormallyUnramified Aa Ca := .of_restrictScalars A Aa Ca
  have hproj₁ : Module.Projective (Localization.Away a₁) (LocalizedModule.Away a₁ C) := .of_free
  rw [← Module.basicOpen_subset_freeLocus_iff] at hproj₁
  have hbo₁ : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆ PrimeSpectrum.basicOpen a₁ := by
    rw [PrimeSpectrum.basicOpen_mul]; exact Set.inter_subset_left
  have : Module.Projective Aa (LocalizedModule.Away a C) :=
    Module.basicOpen_subset_freeLocus_iff.mp (hbo₁.trans hproj₁)
  have : Module.Projective Aa Ca := .of_equiv
    ((IsLocalizedModule.iso (.powers a) fCa).extendScalarsOfIsLocalization (.powers a) Aa)
  have hflat : Module.Flat Aa Ca := .of_projective
  exact ⟨hunr_rel, hflat, hfin, RingHom.etale_algebraMap.mp <|
    RingHom.Etale.iff_flat_and_formallyUnramified.mpr ⟨RingHom.flat_algebraMap_iff.mpr hflat,
      RingHom.formallyUnramified_algebraMap.mpr hunr_rel,
      RingHom.finitePresentation_algebraMap.mpr hfp⟩⟩
section SeparableMorphisms
open CategoryTheory TauCeti.AlgebraicGeometry
universe u
namespace AlgebraicGeometry
/-- If every $s \in S$ has some $q^n$-th power in `f.range`, $\mathrm{Spec}(f)$ is radicial. -/
theorem universallyInjective_specMap_of_forall_exists_pow_mem_range {R S : Type u} [CommRing R]
    [CommRing S] (f : R →+* S) (q : ℕ) [hq : ExpChar S q]
    (hpow : ∀ s : S, ∃ n : ℕ, s ^ q ^ n ∈ f.range) :
    UniversallyInjective (Spec.map (CommRingCat.ofHom f)) := by
  rw [UniversallyInjective.SpecMap_iff]; intro K _ g₁ g₂ hcomp; ext s
  obtain ⟨n, r, hr⟩ := hpow s; have hgn : g₁ (s ^ q ^ n) = g₂ (s ^ q ^ n) := hr ▸ congr($hcomp r)
  rcases hq with _ | hp
  · simpa only [one_pow, pow_one] using hgn
  · obtain ⟨c, hc⟩ := CharP.exists K
    have hdvd : c ∣ q := (CharP.cast_eq_zero_iff K c q).mp
      (by rw [← map_natCast g₁ q, CharP.cast_eq_zero, map_zero])
    have : CharP K q := ((hp.dvd_iff_eq (CharP.char_ne_one K c)).mp hdvd).symm ▸ hc
    have : ExpChar K q := (expChar_prime_iff K hp).mpr this
    exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨q ^ n, by
      rw [sub_pow_expChar_pow, ← map_pow, ← map_pow, hgn, sub_self]⟩)

private noncomputable def specToFunctionField (R : Type u) [CommRing R] [IsDomain R] :
    CommRingCat.of R ⟶ (Spec (.of R)).functionField :=
  have : Nonempty (⊤ : (Spec (.of R)).Opens) := ⟨⟨genericPoint (Spec (.of R)), trivial⟩⟩
  (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).germToFunctionField ⊤

private theorem specToFunctionField_naturality {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (φ : R →+* S) [IsDominant (Spec.map (CommRingCat.ofHom φ))] :
    specToFunctionField R ≫ (Spec.map (CommRingCat.ofHom φ)).functionFieldMap =
      CommRingCat.ofHom φ ≫ specToFunctionField S := by
  let f := Spec.map (CommRingCat.ofHom φ)
  have : Nonempty (⊤ : (Spec (.of R)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have : Nonempty (⊤ : (Spec (.of S)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  dsimp only [specToFunctionField]
  rw [Category.assoc, Scheme.Hom.germToFunctionField_functionFieldMap,
    show f.app ⊤ ≫ (Spec (.of S)).germToFunctionField (f ⁻¹ᵁ ⊤) =
      f.appTop ≫ (Spec (.of S)).germToFunctionField ⊤ from rfl, ← Category.assoc,
    show (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ),
        Category.assoc, Iso.hom_inv_id, Category.comp_id], Category.assoc]

private theorem isFractionRing_specFunctionField (R : Type u) [CommRing R] [IsDomain R] :
    let : Algebra R (Spec (.of R)).functionField := (specToFunctionField R).hom.toAlgebra
    IsFractionRing R (Spec (.of R)).functionField := by
  let SR := Spec (.of R); have : Nonempty (⊤ : SR.Opens) := ⟨⟨genericPoint SR, trivial⟩⟩
  have : IsFractionRing Γ(SR, ⊤) SR.functionField :=
    functionField_isFractionRing_of_isAffineOpen SR ⊤ (isAffineOpen_top SR)
  let : Algebra R SR.functionField := (specToFunctionField R).hom.toAlgebra
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  refine ⟨⟨fun ⟨r, hr⟩ ↦ IsLocalization.map_units SR.functionField
    ⟨(Scheme.ΓSpecIso (.of R)).inv r, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp hr (e.symm.injective (h0.trans (map_zero _).symm))⟩,
    fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact e.symm.injective (IsFractionRing.injective Γ(SR, ⊤) SR.functionField hxy)⟩⟩⟩
  obtain ⟨⟨g, s⟩, hz⟩ := IsLocalization.surj Γ(SR, ⊤)⁰ z; let s0 : Γ(SR, ⊤) := s.1
  refine ⟨⟨e g, e s0, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
    nonZeroDivisors.coe_ne_zero s (e.injective (h0.trans (map_zero e).symm))⟩, ?_⟩
  change z * SR.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv (e s0)) =
    SR.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv (e g))
  rwa [show (Scheme.ΓSpecIso (.of R)).inv (e s0) = s0 from e.symm_apply_apply s0,
    show (Scheme.ΓSpecIso (.of R)).inv (e g) = g from e.symm_apply_apply g]
namespace Scheme.Hom
variable {W X Y Z : Scheme.{u}}

/-- Algebra structure on `X.functionField` over `Y.functionField` from `f.functionFieldMap`. -/
@[instance_reducible]
noncomputable def functionFieldAlgebra [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y)
    [IsDominant f] : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra

/-- Definitional equation for `f.functionFieldAlgebra`. -/
theorem functionFieldAlgebra_def [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y)
    [IsDominant f] : f.functionFieldAlgebra = f.functionFieldMap.hom.toAlgebra := rfl

/-- Evaluation of `algebraMap` for `f.functionFieldAlgebra` as `f.functionFieldMap`. -/
@[simp] theorem algebraMap_functionFieldAlgebra_apply [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] (y : Y.functionField) :
    @algebraMap Y.functionField X.functionField _ _ f.functionFieldAlgebra y =
      f.functionFieldMap y := rfl

/-- Congruence lemma for `Scheme.Hom.functionFieldMap` along equal dominant morphisms. -/
theorem functionFieldMap_congr [IrreducibleSpace X] [IrreducibleSpace Y] {f g : X ⟶ Y}
    [IsDominant f] [IsDominant g] (h : f = g) : f.functionFieldMap = g.functionFieldMap := by
  subst h; rfl

private theorem stalkSpecializes_comp_stalkMap_eq_functionFieldMap [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] :
    Y.presheaf.stalkSpecializes (specializes_of_eq f.genericPoint_eq_of_isDominant) ≫
      f.stalkMap (genericPoint X) = f.functionFieldMap := by
  rw [eq_functionFieldMap_iff, Spec.map_comp_assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- Every open immersion between irreducible schemes is dominant. -/
instance instIsDominantOfIsOpenImmersion [IrreducibleSpace W] [IrreducibleSpace X] (u : W ⟶ X)
    [IsOpenImmersion u] : IsDominant u :=
  isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion u)

section IntegralSchemes
variable [IsIntegral X] [IsIntegral Y]

/-- A dominant morphism $f : X \to Y$ of integral schemes is separable if $K(X) / K(Y)$ is. -/
def IsSeparableMorphism (f : X ⟶ Y) [IsDominant f] : Prop :=
  @Algebra.IsSeparable Y.functionField X.functionField _ _ f.functionFieldAlgebra

/-- Definitional equation for `f.IsSeparableMorphism`. -/
theorem isSeparableMorphism_def (f : X ⟶ Y) [IsDominant f] : f.IsSeparableMorphism =
    @Algebra.IsSeparable Y.functionField X.functionField _ _ f.functionFieldAlgebra := rfl

/-- Characterization of `f.IsSeparableMorphism` as separability of `X.functionField` over
`Y.functionField` via `f.functionFieldAlgebra`. -/
@[grind =] theorem isSeparableMorphism_iff (f : X ⟶ Y) [IsDominant f] :
    f.IsSeparableMorphism ↔
      @Algebra.IsSeparable Y.functionField X.functionField _ _ f.functionFieldAlgebra := Iff.rfl

/-- Congruence lemma for `Scheme.Hom.IsSeparableMorphism` along equal dominant morphisms. -/
theorem isSeparableMorphism_congr {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    f.IsSeparableMorphism ↔ g.IsSeparableMorphism := by subst h; rfl

/-- Any dominant morphism inducing an isomorphism on function fields is separable. -/
theorem IsSeparableMorphism.of_isIso_functionFieldMap (f : X ⟶ Y) [IsDominant f]
    [IsIso f.functionFieldMap] : f.IsSeparableMorphism :=
  let : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  AlgEquiv.Algebra.isSeparable (AlgEquiv.ofBijective (Algebra.ofId _ _)
    (ConcreteCategory.bijective_of_isIso f.functionFieldMap))

/-- Every isomorphism of integral schemes induces an isomorphism on function fields. -/
instance isIso_functionFieldMap_of_isIso (f : X ⟶ Y) [IsIso f] : IsIso f.functionFieldMap :=
  ⟨⟨(inv f).functionFieldMap, by rw [← functionFieldMap_comp,
    functionFieldMap_congr (IsIso.inv_hom_id f), functionFieldMap_id], by
    rw [← functionFieldMap_comp, functionFieldMap_congr (IsIso.hom_inv_id f),
      functionFieldMap_id]⟩⟩

/-- Every isomorphism of integral schemes is a separable morphism. -/
theorem IsSeparableMorphism.of_isIso (f : X ⟶ Y) [IsIso f] : f.IsSeparableMorphism :=
  .of_isIso_functionFieldMap f

variable (X) in
omit [IsIntegral Y] in
/-- On any integral scheme $X$, the identity morphism $\mathrm{id}_X$ is separable. -/
theorem isSeparableMorphism_id : IsSeparableMorphism (𝟙 X) := .of_isIso (𝟙 X)

/-- Composition of dominant separable morphisms between integral schemes is separable. -/
theorem IsSeparableMorphism.comp [IsIntegral Z] {f : X ⟶ Y} {g : Y ⟶ Z} [IsDominant f]
    [IsDominant g] (hf : f.IsSeparableMorphism) (hg : g.IsSeparableMorphism) :
    (f ≫ g).IsSeparableMorphism := by
  rw [isSeparableMorphism_iff] at hf hg ⊢
  let : Algebra Z.functionField Y.functionField := g.functionFieldAlgebra
  let : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  let : Algebra Z.functionField X.functionField := (f ≫ g).functionFieldAlgebra
  have : IsScalarTower Z.functionField Y.functionField X.functionField := .of_algebraMap_eq fun z ↦
    by change (f ≫ g).functionFieldMap z = _; rw [functionFieldMap_comp]; rfl
  exact Algebra.IsSeparable.trans Z.functionField Y.functionField X.functionField

/-- Left invariance of `IsSeparableMorphism` under an isomorphism on function fields. -/
theorem isSeparableMorphism_comp_left_iff_of_isIso_functionFieldMap [IsIntegral W] (u : W ⟶ X)
    (f : X ⟶ Y) [IsDominant u] [IsDominant f] [IsIso u.functionFieldMap] :
    (u ≫ f).IsSeparableMorphism ↔ f.IsSeparableMorphism := by
  refine ⟨fun huf ↦ ?_, fun hf ↦ (IsSeparableMorphism.of_isIso_functionFieldMap u).comp hf⟩
  rw [isSeparableMorphism_iff] at huf ⊢
  let : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  let : Algebra Y.functionField W.functionField := (u ≫ f).functionFieldAlgebra
  let eW := (asIso u.functionFieldMap).commRingCatIsoToRingEquiv
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := Y.functionField) (B₁ := W.functionField)
    (RingEquiv.refl _) eW.symm (RingHom.ext fun y ↦ eW.injective ?_)
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.refl_apply,
    eW.apply_symm_apply]
  change u.functionFieldMap (f.functionFieldMap y) = (u ≫ f).functionFieldMap y
  rw [functionFieldMap_comp, CommRingCat.comp_apply]

/-- Right invariance of `IsSeparableMorphism` under an isomorphism on function fields. -/
theorem isSeparableMorphism_comp_right_iff_of_isIso_functionFieldMap [IsIntegral Z] (f : X ⟶ Y)
    (v : Y ⟶ Z) [IsDominant f] [IsDominant v] [IsIso v.functionFieldMap] :
    (f ≫ v).IsSeparableMorphism ↔ f.IsSeparableMorphism := by
  refine ⟨fun hfv ↦ ?_, fun hf ↦ hf.comp (.of_isIso_functionFieldMap v)⟩
  rw [isSeparableMorphism_iff] at hfv ⊢
  let : Algebra Z.functionField X.functionField := (f ≫ v).functionFieldAlgebra
  let : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := Z.functionField) (B₁ := X.functionField)
    (asIso v.functionFieldMap).commRingCatIsoToRingEquiv (RingEquiv.refl _) (RingHom.ext fun z ↦ ?_)
  change f.functionFieldMap (v.functionFieldMap z) = (f ≫ v).functionFieldMap z
  rw [functionFieldMap_comp, CommRingCat.comp_apply]

omit [IsIntegral Y] in
/-- Every open immersion from a nonempty scheme into an integral scheme is separable. -/
theorem IsSeparableMorphism.of_isOpenImmersion [Nonempty W] (u : W ⟶ X) [IsOpenImmersion u] :
    let : IsIntegral W := isIntegral_of_isOpenImmersion u; u.IsSeparableMorphism :=
  let : IsIntegral W := isIntegral_of_isOpenImmersion u; .of_isIso_functionFieldMap u

/-- Precomposing with a nonempty open immersion preserves and reflects `IsSeparableMorphism`. -/
theorem isSeparableMorphism_comp_of_isOpenImmersion_iff [Nonempty W] (u : W ⟶ X) [IsOpenImmersion u]
    (f : X ⟶ Y) [IsDominant f] :
    let : IsIntegral W := isIntegral_of_isOpenImmersion u
    (u ≫ f).IsSeparableMorphism ↔ f.IsSeparableMorphism :=
  let : IsIntegral W := isIntegral_of_isOpenImmersion u
  isSeparableMorphism_comp_left_iff_of_isIso_functionFieldMap u f

/-- Restricting a dominant morphism of integral schemes to a nonempty open preserves dominance. -/
instance instIsDominantMorphismRestrict (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) [Nonempty U] :
    IsDominant (f ∣_ U) := by
  refine isDominant_iff_genericPoint_eq.mpr (U.ι.injective ?_)
  rw [← comp_apply, morphismRestrict_ι, comp_apply, genericPoint_eq_of_isOpenImmersion,
    f.genericPoint_eq_of_isDominant, genericPoint_eq_of_isOpenImmersion]

/-- Restricting to a nonempty open $U \subseteq Y$ preserves and reflects `IsSeparableMorphism`. -/
theorem isSeparableMorphism_morphismRestrict_iff (f : X ⟶ Y) [IsDominant f] (U : Y.Opens)
    [Nonempty U] : (f ∣_ U).IsSeparableMorphism ↔ f.IsSeparableMorphism := by
  rw [← isSeparableMorphism_comp_right_iff_of_isIso_functionFieldMap (f ∣_ U) U.ι,
    isSeparableMorphism_congr (morphismRestrict_ι f U),
    isSeparableMorphism_comp_left_iff_of_isIso_functionFieldMap (f ⁻¹ᵁ U).ι f]

/-- Restriction of a separable dominant morphism to a nonempty open of the target is separable. -/
theorem IsSeparableMorphism.morphismRestrict {f : X ⟶ Y} [IsDominant f]
    (hf : f.IsSeparableMorphism) (U : Y.Opens) [Nonempty U] : (f ∣_ U).IsSeparableMorphism :=
  (f.isSeparableMorphism_morphismRestrict_iff U).mpr hf

/-- Any morphism $f : X \to Y$ birational over $Y$ is dominant and an iso on function fields. -/
theorem isIso_functionFieldMap_of_birationalOver {f : X ⟶ Y} (h : Scheme.BirationalOver f (𝟙 Y)) :
    ∃ hf : IsDominant f, @IsIso _ _ _ _ (@functionFieldMap X Y _ _ f hf) := by
  obtain ⟨φ, hφ⟩ := h; have hφ0 : φ.iso.hom ≫ φ.target.ι ≫ 𝟙 Y = φ.source.ι ≫ f := hφ
  rw [Category.comp_id] at hφ0
  have : Nonempty φ.source :=
    Set.Nonempty.to_subtype (φ.dense_source.nonempty_iff.mpr inferInstance)
  have : Nonempty φ.target :=
    Set.Nonempty.to_subtype (φ.dense_target.nonempty_iff.mpr inferInstance)
  have : IsDominant (φ.source.ι ≫ f) := hφ0 ▸ inferInstance
  have hf : IsDominant f := IsDominant.of_comp φ.source.ι f
  have hcomp : IsIso (φ.source.ι ≫ f).functionFieldMap := by
    rw [← functionFieldMap_congr hφ0, functionFieldMap_comp]; infer_instance
  rw [functionFieldMap_comp] at hcomp
  exact ⟨hf, IsIso.of_isIso_comp_right f.functionFieldMap φ.source.ι.functionFieldMap⟩

/-- Every birational dominant morphism between integral schemes is separable. -/
theorem IsSeparableMorphism.of_birational {f : X ⟶ Y} [IsDominant f]
    (h : Scheme.BirationalOver f (𝟙 Y)) : f.IsSeparableMorphism :=
  have := (isIso_functionFieldMap_of_birationalOver h).2; .of_isIso_functionFieldMap f

/-- Every modification between integral schemes is dominant. -/
instance instIsDominantOfIsModification (f : X ⟶ Y) [IsModification f] : IsDominant f :=
  (isIso_functionFieldMap_of_birationalOver (IsModification.birationalOver f)).1

/-- Every modification between integral schemes is a separable morphism. -/
theorem IsSeparableMorphism.of_isModification (f : X ⟶ Y) [IsModification f] :
    f.IsSeparableMorphism := .of_birational (IsModification.birationalOver f)

/-- Dominant formally unramified morphisms locally of finite type are separable. -/
theorem IsSeparableMorphism.of_formallyUnramified (f : X ⟶ Y) [IsDominant f]
    [FormallyUnramified f] [LocallyOfFiniteType f] : f.IsSeparableMorphism := by
  rw [isSeparableMorphism_iff]
  let : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  let hspec := specializes_of_eq f.genericPoint_eq_of_isDominant
  have : IsIso (Y.presheaf.stalkSpecializes hspec) :=
    inferInstanceAs
      (IsIso (Y.presheaf.stalkCongr (Inseparable.of_eq f.genericPoint_eq_of_isDominant.symm)).hom)
  have hfu : f.functionFieldMap.hom.FormallyUnramified := by
    rw [← stalkSpecializes_comp_stalkMap_eq_functionFieldMap f, CommRingCat.hom_comp,
      RingHom.FormallyUnramified.respectsIso.cancel_left_isIso _ _]
    exact FormallyUnramified.stalkMap f (genericPoint X)
  have heft : f.functionFieldMap.hom.EssFiniteType := by
    rw [← stalkSpecializes_comp_stalkMap_eq_functionFieldMap f, CommRingCat.hom_comp,
      RingHom.EssFiniteType.respectsIso.cancel_left_isIso _ _]
    exact LocallyOfFiniteType.stalkMap f (genericPoint X)
  have : Algebra.FormallyUnramified Y.functionField X.functionField :=
    RingHom.formallyUnramified_algebraMap.mpr hfu
  have : Algebra.EssFiniteType Y.functionField X.functionField :=
    RingHom.essFiniteType_algebraMap.mpr heft
  exact Algebra.FormallyUnramified.isSeparable Y.functionField X.functionField

/-- Every dominant étale morphism between integral schemes is separable. -/
theorem IsSeparableMorphism.of_etale (f : X ⟶ Y) [IsDominant f] [Etale f] :
    f.IsSeparableMorphism := .of_formallyUnramified f

/-- Dominant radicial morphisms of integral schemes induce purely inseparable $K(X) / K(Y)$. -/
theorem isPurelyInseparable_functionField_of_universallyInjective (f : X ⟶ Y) [IsDominant f]
    [UniversallyInjective f] :
    @IsPurelyInseparable Y.functionField X.functionField _ _ f.functionFieldAlgebra := by
  let : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  have hUI : UniversallyInjective (Spec.map f.functionFieldMap) := by
    refine ((tfae_universallyInjective (Spec.map f.functionFieldMap)).out 1 2).mpr ?_
    intro K _ g₁ g₂ h; have hf_tfae := (tfae_universallyInjective f).out 1 2
    rw [← cancel_mono (X.fromSpecStalk (genericPoint X))]
    exact hf_tfae.mp ‹UniversallyInjective f› K <| by
      simpa only [Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk] using
        h =≫ Y.fromSpecStalk (genericPoint Y)
  have : Nonempty (X.functionField →+* AlgebraicClosure X.functionField) := ⟨algebraMap _ _⟩
  exact IsPurelyInseparable.of_injective_comp_algebraMap Y.functionField X.functionField
    (AlgebraicClosure X.functionField) ((UniversallyInjective.SpecMap_iff f.functionFieldMap).mp
      hUI (AlgebraicClosure X.functionField))
end IntegralSchemes

/-- A dominant affine morphism of domains with separable fraction-field extension is separable. -/
theorem isSeparableMorphism_specMap_of_isSeparable_fractionRing (R F₁ S F₂ : Type u) [CommRing R]
    [IsDomain R] [Field F₁] [Algebra R F₁] [IsFractionRing R F₁] [CommRing S] [IsDomain S]
    [Field F₂] [Algebra S F₂] [IsFractionRing S F₂] [Algebra R S] [Algebra F₁ F₂] [Algebra R F₂]
    [IsScalarTower R F₁ F₂] [IsScalarTower R S F₂] [Algebra.IsSeparable F₁ F₂]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R S)))] :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).IsSeparableMorphism := by
  rw [isSeparableMorphism_iff]
  let : Algebra (Spec (.of R)).functionField (Spec (.of S)).functionField :=
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).functionFieldAlgebra
  let : Algebra R (Spec (.of R)).functionField := (specToFunctionField R).hom.toAlgebra
  let : Algebra S (Spec (.of S)).functionField := (specToFunctionField S).hom.toAlgebra
  have := isFractionRing_specFunctionField R; have := isFractionRing_specFunctionField S
  refine Algebra.IsSeparable.of_equiv_equiv
    (IsLocalization.algEquiv R⁰ F₁ (Spec (.of R)).functionField).toRingEquiv
    (IsLocalization.algEquiv S⁰ F₂ (Spec (.of S)).functionField).toRingEquiv
    (IsLocalization.ringHom_ext R⁰ (RingHom.ext fun r ↦ ?_))
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply R F₁ F₂,
    IsScalarTower.algebraMap_apply R S F₂]
  exact congr($(specToFunctionField_naturality (algebraMap R S)) r)
section AffineSeparableInter
variable (A K L B : Type u) [CommRing A] [Field K] [Field L] [CommRing B] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra A B] [Algebra B L]
  [IsScalarTower A B L]

/-- Factorization identity `Spec B ⟶ Spec A' ⟶ Spec A` for `separableInterSubalgebra A K L B`. -/
@[reassoc] theorem specMap_separableInterSubalgebra_comp :
    Spec.map (CommRingCat.ofHom (separableInterSubalgebra A K L B).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (separableInterSubalgebra A K L B))) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by rw [← Spec.map_comp]; rfl

/-- Finiteness of $\mathrm{Spec}(B) \to \mathrm{Spec}(A')$ for module-finite $B / A$. -/
instance isFinite_specMap_separableInterSubalgebra_val [Module.Finite A B] :
    IsFinite (Spec.map (CommRingCat.ofHom (separableInterSubalgebra A K L B).val.toRingHom)) :=
  have : Module.Finite (separableInterSubalgebra A K L B) B := .of_restrictScalars_finite A _ B
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr this)

/-- Surjectivity of $\mathrm{Spec}(B) \to \mathrm{Spec}(A')$ for integral $B / A$. -/
instance surjective_specMap_separableInterSubalgebra_val [Algebra.IsIntegral A B] :
    Surjective (Spec.map (CommRingCat.ofHom (separableInterSubalgebra A K L B).val.toRingHom)) :=
  have : Algebra.IsIntegral (separableInterSubalgebra A K L B) B := .tower_top A
  ⟨(algebraMap_isIntegral_iff.mpr this).comap_surjective Subtype.val_injective⟩

/-- Universal injectivity of $\mathrm{Spec}(B) \to \mathrm{Spec}(A')$ for integral $B / A$ with
faithful $B \to L$. -/
instance universallyInjective_specMap_separableInterSubalgebra_val [Algebra.IsIntegral A B]
    [FaithfulSMul B L] :
    UniversallyInjective
      (Spec.map (CommRingCat.ofHom (separableInterSubalgebra A K L B).val.toRingHom)) := by
  have : IsDomain B := (FaithfulSMul.algebraMap_injective B L).isDomain (algebraMap B L)
  obtain ⟨q, _⟩ := ExpChar.exists B
  have : ExpChar L q := expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective B L) q
  have : ExpChar K q := RingHom.expChar (algebraMap K L) (algebraMap K L).injective q
  refine universallyInjective_specMap_of_forall_exists_pow_mem_range _ q fun b ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_mem_separableInterSubalgebra A K L B q b
  exact ⟨n, ⟨b ^ q ^ n, hn⟩, rfl⟩

/-- **Affine radicial leg**: for integral $B / A$ with faithful $B \to L$, `Spec B ⟶ Spec A'` is a
universal homeomorphism. -/
instance isUniversalHomeomorphism_specMap_separableInterSubalgebra_val [Algebra.IsIntegral A B]
    [FaithfulSMul B L] : IsUniversalHomeomorphism
      (Spec.map (CommRingCat.ofHom (separableInterSubalgebra A K L B).val.toRingHom)) :=
  have : Algebra.IsIntegral (separableInterSubalgebra A K L B) B := .tower_top A
  have : IsIntegralHom
      (Spec.map (CommRingCat.ofHom (separableInterSubalgebra A K L B).val.toRingHom)) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr this)
  (isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective _).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- Finiteness of $\mathrm{Spec}(A') \to \mathrm{Spec}(A)$ over Noetherian $A$ for module-finite
$B / A$. -/
instance isFinite_specMap_algebraMap_separableInterSubalgebra [IsNoetherianRing A]
    [Module.Finite A B] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (separableInterSubalgebra A K L B)))) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- Surjectivity of $\mathrm{Spec}(A') \to \mathrm{Spec}(A)$ for integral faithful $A \to B$. -/
instance surjective_specMap_algebraMap_separableInterSubalgebra [FaithfulSMul A B]
    [Algebra.IsIntegral A B] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A (separableInterSubalgebra A K L B)))) :=
  ⟨(algebraMap_isIntegral_iff.mpr inferInstance).comap_surjective fun _ _ h ↦
    (FaithfulSMul.algebraMap_injective A B) (congrArg Subtype.val h)⟩

/-- Dominance of $\mathrm{Spec}(A') \to \mathrm{Spec}(A)$ for integral faithful $A \to B$. -/
instance instIsDominantSpecMapSeparableInterSubalgebra [FaithfulSMul A B] [Algebra.IsIntegral A B] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A (separableInterSubalgebra A K L B)))) :=
  ⟨(Spec.map (CommRingCat.ofHom
    (algebraMap A (separableInterSubalgebra A K L B)))).surjective.denseRange⟩

/-- **Affine separable leg**: $\mathrm{Spec}(A') \to \mathrm{Spec}(A)$ is separable. -/
theorem isSeparableMorphism_specMap_separableInterSubalgebra [IsDomain A] [IsFractionRing A K]
    [IsDomain B] [IsFractionRing B L] [FaithfulSMul A B] [Algebra.IsIntegral A B] :
    (Spec.map (CommRingCat.ofHom
      (algebraMap A (separableInterSubalgebra A K L B)))).IsSeparableMorphism := by
  have := isFractionRing_separableInterSubalgebra A K L B
  have : IsScalarTower A K (separableClosure K L) := .of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply A K L a)
  have : IsScalarTower A (separableInterSubalgebra A K L B) (separableClosure K L) :=
    .of_algebraMap_eq fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply A B L a)
  exact isSeparableMorphism_specMap_of_isSeparable_fractionRing
    A K (separableInterSubalgebra A K L B) (separableClosure K L)
end AffineSeparableInter

/-- **Affine Radicial–Separable Factorization** of `Spec B ⟶ Spec A` through `Spec A'`. -/
theorem affine_radicial_separable_factorization (A B : Type u) [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] :
    let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
    let A' := separableInterSubalgebra A (FractionRing A) (FractionRing B) B
    let p : Spec (.of B) ⟶ Spec (.of A') := Spec.map (CommRingCat.ofHom A'.val.toRingHom)
    let q : Spec (.of A') ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A A'))
    p ≫ q = Spec.map (CommRingCat.ofHom (algebraMap A B)) ∧
      IsFinite p ∧ Surjective p ∧ UniversallyInjective p ∧ IsUniversalHomeomorphism p ∧
      IsFinite q ∧ Surjective q ∧ IsDominant q ∧ q.IsSeparableMorphism := by
  let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  exact ⟨specMap_separableInterSubalgebra_comp A (FractionRing A) (FractionRing B) B, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isSeparableMorphism_specMap_separableInterSubalgebra A (FractionRing A) (FractionRing B) B⟩
end Scheme.Hom

section PolynomialWitness
open scoped Polynomial

/-- Nontriviality of the affine line $\mathrm{Spec}(\mathbb{F}_2[T])$. -/
scoped instance instNontrivialSpecPolynomialZModTwo : Nontrivial (Spec (.of (ZMod 2)[X])) := by
  let p₀ : PrimeSpectrum (ZMod 2)[X] := ⊥
  let p₁ : PrimeSpectrum (ZMod 2)[X] := PrimeSpectrum.comap (Polynomial.evalRingHom 0) ⊥
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hmem : (Polynomial.X : (ZMod 2)[X]) ∈ p₁.asIdeal := by simp [p₁]
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (h ▸ hmem))

namespace Scheme.Hom

/-- Positive witness on $\mathrm{Spec}(\mathbb{F}_2[T])$: $D(T)$ is nonempty and separable. -/
theorem isSeparableMorphism_basicOpen_polynomial_zmod_two :
    ∃ hne : Nonempty ((Spec (.of (ZMod 2)[X])).basicOpen
      ((Scheme.ΓSpecIso (.of (ZMod 2)[X])).inv Polynomial.X)),
      let := hne; ((Spec (.of (ZMod 2)[X])).basicOpen
        ((Scheme.ΓSpecIso (.of (ZMod 2)[X])).inv Polynomial.X)).ι.IsSeparableMorphism := by
  let S : Scheme.{0} := Spec (.of (ZMod 2)[X])
  let t : Γ(S, ⊤) := (Scheme.ΓSpecIso (.of (ZMod 2)[X])).inv Polynomial.X
  have hne : Nonempty (S.basicOpen t) := by
    refine ⟨⟨genericPoint S, (S.mem_basicOpen t (genericPoint S) trivial).mpr ?_⟩⟩
    have : Nonempty (⊤ : S.Opens) := ⟨⟨genericPoint S, trivial⟩⟩
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ Polynomial.X_ne_zero (R := ZMod 2) ?_
    have ht0 : t = 0 := S.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
    simpa [t] using congrArg (Scheme.ΓSpecIso (.of (ZMod 2)[X])).hom ht0
  exact ⟨hne, .of_isOpenImmersion _⟩

/-- Frobenius $T \mapsto T^2$ on $\mathrm{Spec}(\mathbb{F}_2[T])$ is a universal homeomorphism. -/
scoped instance isUniversalHomeomorphism_specMap_frobenius_polynomial_zmod_two :
    IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (frobenius (ZMod 2)[X] 2))) := by
  let φ : (ZMod 2)[X] →+* (ZMod 2)[X] := frobenius (ZMod 2)[X] 2
  let f := Spec.map (CommRingCat.ofHom φ)
  have hint : φ.IsIntegral := fun p ↦ ⟨Polynomial.X ^ 2 - Polynomial.C p,
    Polynomial.monic_X_pow_sub_C p two_ne_zero, by simp [φ, frobenius_def]⟩
  have : IsIntegralHom f := IsIntegralHom.SpecMap_iff.mpr hint
  have : Surjective f := ⟨hint.comap_surjective (frobenius_inj (ZMod 2)[X] 2)⟩
  have : UniversallyInjective f := universallyInjective_specMap_of_forall_exists_pow_mem_range φ 2
    fun s ↦ ⟨1, s, by simp [φ, frobenius_def]⟩
  exact (isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective f).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- Dominance of Frobenius $T \mapsto T^2$ on $\mathrm{Spec}(\mathbb{F}_2[T])$. -/
scoped instance instIsDominantSpecMapFrobeniusPolynomialZModTwo :
    IsDominant (Spec.map (CommRingCat.ofHom (frobenius (ZMod 2)[X] 2))) :=
  ⟨(Spec.map (CommRingCat.ofHom (frobenius (ZMod 2)[X] 2))).surjective.denseRange⟩

/-- Frobenius $T \mapsto T^2$ on $\mathrm{Spec}(\mathbb{F}_2[T])$ is not a separable morphism. -/
theorem not_isSeparableMorphism_specMap_frobenius_polynomial_zmod_two :
    ¬ (Spec.map (CommRingCat.ofHom (frobenius (ZMod 2)[X] 2))).IsSeparableMorphism := by
  let R := (ZMod 2)[X]; let S : Scheme.{0} := Spec (.of R)
  let φ : R →+* R := frobenius R 2; let f : S ⟶ S := Spec.map (CommRingCat.ofHom φ)
  intro hsep; let : Algebra S.functionField S.functionField := f.functionFieldAlgebra
  have : IsPurelyInseparable S.functionField S.functionField :=
    f.isPurelyInseparable_functionField_of_universallyInjective
  have : Algebra.IsSeparable S.functionField S.functionField := hsep
  have hsurj : Function.Surjective f.functionFieldMap :=
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable S.functionField S.functionField
  let : Algebra R S.functionField := (specToFunctionField R).hom.toAlgebra
  have : IsFractionRing R S.functionField := isFractionRing_specFunctionField R
  obtain ⟨z, hz⟩ := hsurj (algebraMap R S.functionField Polynomial.X)
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ z
  have hcomm : ∀ r : R, f.functionFieldMap (algebraMap R S.functionField r) =
      algebraMap R S.functionField (r ^ 2) := fun r ↦ congr($(specToFunctionField_naturality φ) r)
  have hmap := congrArg f.functionFieldMap (IsLocalization.mk'_spec' S.functionField a b)
  rw [map_mul, hz, hcomm a, hcomm b.1, ← map_mul] at hmap
  have hdeg := congrArg Polynomial.natDegree (IsFractionRing.injective R S.functionField hmap)
  rw [Polynomial.natDegree_mul (pow_ne_zero 2 (nonZeroDivisors.coe_ne_zero b)) Polynomial.X_ne_zero,
    Polynomial.natDegree_pow, Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

end Scheme.Hom
end PolynomialWitness
end AlgebraicGeometry
end SeparableMorphisms
