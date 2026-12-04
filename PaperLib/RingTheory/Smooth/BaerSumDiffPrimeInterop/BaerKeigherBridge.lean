module

public import TauCeti.RingTheory.Extension.SquareZero.Pullback
public import TauCeti.RingTheory.Extension.SquareZero.BaerSum
public import PaperLib.RingTheory.Derivation.Prime

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.Ext
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Nilpotent.Lemmas
import PaperLib.RingTheory.Derivation.Ideal
import TauCeti.Examples.RingTheory.Extension.SquareZero
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Extension.SquareZero.Basic

/-!
# Baer Sums, Pullbacks, Differential Primes, and Keigher Closure on Square-Zero Extensions

This module bridges the groupoid and abelian-group structure of square-zero extensions
(`TauCeti.SquareZeroExtension`, `TauCeti.Exal`, `TauCeti.SquareZeroExtension.baerSum`,
`TauCeti.SquareZeroExtension.pullback`) with differential prime ideals, prime differential
ideals, Keigher's `♯`-closure, and Keigher special differential ideals
(`Ideal.IsDifferentialPrime`, `Ideal.IsPrimeDifferential`, `Ideal.keigherClosure`,
`Ideal.IsKeigherSpecial`), proved under standard Lean axioms:

1. **Baer Sum Laws and Fiber-Product/Antidiagonal API**:
   The antidiagonal kernel `TauCeti.SquareZeroExtension.antidiagonal E F` in the fiber product
   `E ×_B F` has square zero (`antidiagonal_sq_eq_bot`), the swap morphism `baerSumComm` is an
   involution (`baerSumComm_comp_baerSumComm`), splittings of `E` and `F` induce a splitting of
   `E.baerSum F` (`baerSumSplittingOfSplittings`) compatible with `baerSumComm`, and
   `baerSum_comm_assoc_trivialZero` packages the abelian-group laws of `TauCeti.Exal A B M`
   directly at the level of `baerSum`, `squareZero`, and `neg`.
2. **Pullback Linearity of Baer Sums and Lifting Compatibility**:
   Constructs the explicit extension morphism
   `pullbackBaerSumHom : (E.pullback T).baerSum (F.pullback T) ⟶ (E.baerSum F).pullback T` via
   `baerSumLift`, `fiberProductLift`, and `pullbackLift`, together with `pullbackNegHom`,
   proves `pullback_preserves_baerSum`, packages `TauCeti.Exal.pullback T` as an additive monoid
   homomorphism `exalPullbackAddMonoidHom` satisfying identity and composition functoriality, and
   constructs induced algebra lifts into `E.baerSum F` via `splittingPullbackEquiv`
   (`pullbackBaerSumLift`, `pullbackBaerSum_exists_lift`).
3. **Prime, Radical, Differential-Prime, Prime-Differential, and Keigher-Special Spectra**:
   Establishes `squareZeroKer_le_of_isRadical` and `squareZeroKer_le_of_isPrime` and constructs
   order isomorphisms `primeOrderIsoSquareZero` and `radicalOrderIsoSquareZero` between spectra
   of `E.Ring` and `B`. For derivations `D_E` on `E.Ring` and `D_B` on `B` compatible with
   `E.π`, establishes invariance of `Ideal.IsDifferential`, `Ideal.IsDifferentialPrime`
   (`differentialPrime_squareZeroPreimage`, `differentialPrimeOrderIsoSquareZero`),
   `Ideal.IsPrimeDifferential` (`primeDifferential_squareZeroPreimage`), and
   `Ideal.IsKeigherSpecial` (`keigherSpecial_squareZeroPreimage`,
   `keigherSpecialOrderIsoSquareZero`).
4. **Keigher Closure Invariance across Nilpotent and Square-Zero Extensions**:
   Proves the characteristic-free power-core inclusion `differentialCore_sup_pow_le`, deduces
   nilpotent-ideal absorption `keigherClosure_sup_of_isNilpotent`, proves contraction compatibility
   `differentialCore_comap_eq` and `keigherClosure_comap_eq`, and establishes topological
   invariance of Keigher's `♯`-closure across any surjective ring homomorphism with nilpotent
   kernel (`keigherClosure_nilpotentExtension_eq`) and across any square-zero extension
   (`keigherClosure_squareZeroExtension_eq`).
5. **Concrete Non-Vacuity and Sharpness Witnesses**:
   Constructs the componentwise derivation `trivSqZeroExtDerivationSelf` on `TrivSqZeroExt B B`
   and applies it to the Euler derivation `X • Polynomial.derivative'` on `ℚ[X]` to witness a
   nontrivial differential prime preimage, Keigher special ideal, and Keigher closure equality on
   `TrivSqZeroExt ℚ[X] ℚ[X]`, alongside nontrivial Baer-sum and pullback witnesses on
   `TauCeti.SquareZeroExtension.zmodFour` and `ZMod 2`.

## Main declarations

- `antidiagonal_sq_eq_bot`, `baerSumComm_comp_baerSumComm`, `baerSumSplittingOfSplittings`,
  `baerSum_comm_assoc_trivialZero`: fiber-product/antidiagonal laws, splitting sums, and
  extension-level abelian group laws.
- `pullbackBaerSumProj`, `pullbackBaerSumHom`, `pullbackNegHom`, `pullback_preserves_baerSum`,
  `exalPullbackAddMonoidHom`, `exalPullbackAddMonoidHom_id`, `exalPullbackAddMonoidHom_comp`,
  `pullbackBaerSumLift`, `pullbackBaerSum_exists_lift`: pullback linearity of Baer sums,
  additivity of `TauCeti.Exal.pullback`, and lifting compatibility via `splittingPullbackEquiv`.
- `squareZeroKer_le_of_isRadical`, `squareZeroKer_le_of_isPrime`, `primeOrderIsoSquareZero`,
  `radicalOrderIsoSquareZero`, `isDifferential_ker_π`, `isDifferential_comap_π_iff`,
  `isDifferential_map_π_iff`, `differentialPrime_squareZeroPreimage`,
  `differentialPrimeOrderIsoSquareZero`, `primeDifferential_squareZeroPreimage`,
  `keigherSpecial_squareZeroPreimage`, `keigherSpecialOrderIsoSquareZero`: spectral order
  isomorphisms and preimage characterizations across square-zero extensions.
- `differentialCore_sup_pow_le`, `keigherClosure_sup_of_isNilpotent`,
  `differentialCore_comap_eq`, `keigherClosure_comap_eq`,
  `keigherClosure_nilpotentExtension_eq`, `keigherClosure_squareZeroExtension_eq`: Keigher
  closure invariance across nilpotent and square-zero extensions.
- `trivSqZeroExtDerivationSelf`, `trivSqZeroExtDerivationSelf_eulerRat_witness`,
  `baerSum_zmodFour_splitting_and_exalPullback_nontrivial`,
  `pullbackBaerSum_zmodFour_trivial_witness`: concrete non-vacuity and sharpness witnesses.

## Source correspondence

- `BaerKeigherBridge.tex` (`sec:rt-sqzero-baer-keigher`).
-/

public section

namespace RingTheory.SquareZeroKaehlerInterop

open CategoryTheory

universe u v v' t w

/-! ### 1. Baer Sum Laws and Fiber-Product / Antidiagonal API -/

section BaerSumLaws

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] (E F : TauCeti.SquareZeroExtension.{w} A B M)

/-- The antidiagonal ideal `{(ι_E m, -ι_F m)}` of the fiber product `E ×_B F` has square
zero. -/
theorem antidiagonal_sq_eq_bot :
    (TauCeti.SquareZeroExtension.antidiagonal E F) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  rintro p hp q hq
  obtain ⟨m, hm⟩ := (TauCeti.SquareZeroExtension.mem_antidiagonal).1 hp
  obtain ⟨n, hn⟩ := (TauCeti.SquareZeroExtension.mem_antidiagonal).1 hq
  rw [Ideal.mem_bot]
  apply Subtype.ext
  ext
  · simp [hm, hn]
  · simp [hm, hn]

/-- Swapping the two factors of a Baer sum twice yields the identity morphism on
`E.baerSum F`. -/
theorem baerSumComm_comp_baerSumComm :
    TauCeti.SquareZeroExtension.baerSumComm E F ≫
      TauCeti.SquareZeroExtension.baerSumComm F E =
    𝟙 (TauCeti.SquareZeroExtension.baerSum E F) := by
  apply TauCeti.SquareZeroExtension.hom_ext
  intro q
  obtain ⟨p, rfl⟩ := TauCeti.SquareZeroExtension.baerSumMk_surjective E F q
  simp only [TauCeti.SquareZeroExtension.comp_toAlgHom, AlgHom.comp_apply,
    TauCeti.SquareZeroExtension.baerSumComm_toAlgHom_baerSumMk,
    TauCeti.SquareZeroExtension.id_toAlgHom, AlgHom.id_apply]

/-- Functoriality of `TauCeti.SquareZeroExtension.baerSumMap` on identity morphisms. -/
theorem baerSumMap_id :
    TauCeti.SquareZeroExtension.baerSumMap (𝟙 E) (𝟙 F) =
      𝟙 (TauCeti.SquareZeroExtension.baerSum E F) := by
  apply TauCeti.SquareZeroExtension.hom_ext
  intro q
  obtain ⟨p, rfl⟩ := TauCeti.SquareZeroExtension.baerSumMk_surjective E F q
  simp only [TauCeti.SquareZeroExtension.baerSumMap_toAlgHom_baerSumMk,
    TauCeti.SquareZeroExtension.id_toAlgHom, AlgHom.id_apply, Prod.mk.eta, Subtype.coe_eta]

/-- Functoriality of `TauCeti.SquareZeroExtension.baerSumMap` under composition of extension
morphisms. -/
theorem baerSumMap_comp {E' E'' F' F'' : TauCeti.SquareZeroExtension.{w} A B M}
    (e₁ : E ⟶ E') (e₂ : E' ⟶ E'') (f₁ : F ⟶ F') (f₂ : F' ⟶ F'') :
    TauCeti.SquareZeroExtension.baerSumMap (e₁ ≫ e₂) (f₁ ≫ f₂) =
      TauCeti.SquareZeroExtension.baerSumMap e₁ f₁ ≫
        TauCeti.SquareZeroExtension.baerSumMap e₂ f₂ := by
  apply TauCeti.SquareZeroExtension.hom_ext
  intro q
  obtain ⟨p, rfl⟩ := TauCeti.SquareZeroExtension.baerSumMk_surjective E F q
  simp only [TauCeti.SquareZeroExtension.baerSumMap_toAlgHom_baerSumMk,
    TauCeti.SquareZeroExtension.comp_toAlgHom, AlgHom.comp_apply]

variable {E F}

/-- Given splittings `s : E.Splitting` and `t : F.Splitting`, the induced splitting of the Baer
sum `E.baerSum F` sending `b : B` to the class of `(s b, t b)`. -/
@[expose] noncomputable def baerSumSplittingOfSplittings
    (s : E.Splitting) (t : F.Splitting) :
    (TauCeti.SquareZeroExtension.baerSum E F).Splitting where
  toAlgHom := (TauCeti.SquareZeroExtension.baerSumMk E F).comp
    (TauCeti.SquareZeroExtension.fiberProductLift s.toAlgHom t.toAlgHom fun b ↦ by simp)
  π_toAlgHom b := by simp

/-- Defining equation for the underlying `A`-algebra map of `baerSumSplittingOfSplittings`. -/
theorem baerSumSplittingOfSplittings_toAlgHom (s : E.Splitting) (t : F.Splitting) :
    (baerSumSplittingOfSplittings s t).toAlgHom =
      (TauCeti.SquareZeroExtension.baerSumMk E F).comp
        (TauCeti.SquareZeroExtension.fiberProductLift s.toAlgHom t.toAlgHom
          fun b ↦ by simp) :=
  rfl

/-- Pointwise evaluation of `baerSumSplittingOfSplittings s t` at `b : B`. -/
@[simp]
theorem baerSumSplittingOfSplittings_toAlgHom_apply
    (s : E.Splitting) (t : F.Splitting) (b : B) :
    (baerSumSplittingOfSplittings s t).toAlgHom b =
      TauCeti.SquareZeroExtension.baerSumMk E F ⟨(s.toAlgHom b, t.toAlgHom b), by simp⟩ := by
  rw [baerSumSplittingOfSplittings_toAlgHom, AlgHom.comp_apply]
  exact congrArg (TauCeti.SquareZeroExtension.baerSumMk E F) (Subtype.ext (by simp))

/-- Transporting `baerSumSplittingOfSplittings s t` along `baerSumComm E F` yields
`baerSumSplittingOfSplittings t s`. -/
@[simp]
theorem baerSumSplittingOfSplittings_map_baerSumComm (s : E.Splitting) (t : F.Splitting) :
    (baerSumSplittingOfSplittings s t).map (TauCeti.SquareZeroExtension.baerSumComm E F) =
      baerSumSplittingOfSplittings t s := by
  apply TauCeti.SquareZeroExtension.Splitting.ext
  ext b
  simp

end BaerSumLaws

section BaerSumAbelianLaws

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]
  [Module A M] [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

/-- Abelian-group laws on `TauCeti.Exal A B M` expressed via `baerSum`, `squareZero`, and `neg`:
commutativity, associativity, left and right trivial unit laws, and additive inverses. -/
theorem baerSum_comm_assoc_trivialZero
    (E F G : TauCeti.SquareZeroExtension.{max v t} A B M) :
    (TauCeti.SquareZeroExtension.baerSum E F).extensionClass =
      (TauCeti.SquareZeroExtension.baerSum F E).extensionClass ∧
    (TauCeti.SquareZeroExtension.baerSum
        (TauCeti.SquareZeroExtension.baerSum E F) G).extensionClass =
      (TauCeti.SquareZeroExtension.baerSum E
        (TauCeti.SquareZeroExtension.baerSum F G)).extensionClass ∧
    (TauCeti.SquareZeroExtension.baerSum
        (TauCeti.SquareZeroExtension.squareZero A B M) E).extensionClass =
      E.extensionClass ∧
    (TauCeti.SquareZeroExtension.baerSum E
        (TauCeti.SquareZeroExtension.squareZero A B M)).extensionClass =
      E.extensionClass ∧
    (TauCeti.SquareZeroExtension.baerSum E
        (TauCeti.SquareZeroExtension.neg E)).extensionClass = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [add_comm]
  · simp [add_assoc]
  · simp
  · simp
  · simp

end BaerSumAbelianLaws

/-! ### 2. Pullback Linearity of Baer Sums and Lifting Compatibility -/

section PullbackBaerSum

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]
  (E F : TauCeti.SquareZeroExtension.{w} A B M)
  (T : Type v') [CommRing T] [Algebra A T] [Algebra T B] [IsScalarTower A T B]
  [Module T M] [IsScalarTower T B M]

/-- Canonical `A`-algebra map from the fiber product `(E.pullback T) ×_T (F.pullback T)` to
`(E.baerSum F).Ring`, factoring through `pullbackFst` on both factors. -/
private noncomputable def pullbackBaerSumToBaseFiber :
    TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T) →ₐ[A]
      (E.baerSum F).Ring :=
  (TauCeti.SquareZeroExtension.baerSumMk E F).comp
    (TauCeti.SquareZeroExtension.fiberProductLift
      ((E.pullbackFst T).comp ((AlgHom.fst A _ _).comp
        (TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)).val))
      ((F.pullbackFst T).comp ((AlgHom.snd A _ _).comp
        (TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)).val))
      fun p ↦ by simp [TauCeti.SquareZeroExtension.mem_fiberProduct.1 p.2])

private lemma pullbackBaerSumToBaseFiber_apply
    (p : TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)) :
    pullbackBaerSumToBaseFiber E F T p =
      TauCeti.SquareZeroExtension.baerSumMk E F
        ⟨(E.pullbackFst T p.1.1, F.pullbackFst T p.1.2),
          TauCeti.SquareZeroExtension.mem_fiberProduct.2
            (by simp [TauCeti.SquareZeroExtension.mem_fiberProduct.1 p.2])⟩ := by
  simp only [pullbackBaerSumToBaseFiber, AlgHom.comp_apply]
  exact congrArg (TauCeti.SquareZeroExtension.baerSumMk E F) (Subtype.ext (by simp))

/-- Canonical `A`-algebra map `((E.pullback T).baerSum (F.pullback T)).Ring →ₐ[A]
(E.baerSum F).Ring` induced by the pullback projections `pullbackFst`. -/
noncomputable def pullbackBaerSumProj :
    ((E.pullback T).baerSum (F.pullback T)).Ring →ₐ[A] (E.baerSum F).Ring :=
  (TauCeti.SquareZeroExtension.baerSumMk (E.pullback T) (F.pullback T)).liftOfSurjective
    (TauCeti.SquareZeroExtension.baerSumMk_surjective (E.pullback T) (F.pullback T))
    (pullbackBaerSumToBaseFiber E F T)
    (by
      intro p hp
      have hp0 : TauCeti.SquareZeroExtension.baerSumMk (E.pullback T) (F.pullback T) p = 0 :=
        RingHom.mem_ker.mp hp
      have hp' := hp0.trans
        (map_zero (TauCeti.SquareZeroExtension.baerSumMk (E.pullback T) (F.pullback T))).symm
      obtain ⟨m, hm⟩ := TauCeti.SquareZeroExtension.baerSumMk_eq_baerSumMk_iff.mp hp'
      rw [ZeroMemClass.coe_zero, sub_zero] at hm
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        pullbackBaerSumToBaseFiber_apply]
      have hp1 : p.1.1 = (E.pullback T).ι m := congrArg Prod.fst hm
      have hp2 : p.1.2 = -(F.pullback T).ι m := congrArg Prod.snd hm
      have hcoord : (⟨(E.pullbackFst T p.1.1, F.pullbackFst T p.1.2),
          TauCeti.SquareZeroExtension.mem_fiberProduct.2
            (by simp [TauCeti.SquareZeroExtension.mem_fiberProduct.1 p.2])⟩ :
          TauCeti.SquareZeroExtension.fiberProduct E F) =
          ⟨(E.ι m, F.ι (-m)), by simp⟩ :=
        Subtype.ext (by ext <;> simp [hp1, hp2])
      rw [hcoord, TauCeti.SquareZeroExtension.baerSumMk_ι_ι, add_neg_cancel, map_zero])

/-- Pointwise evaluation of `pullbackBaerSumProj` on `baerSumMk`. -/
@[simp]
theorem pullbackBaerSumProj_baerSumMk
    (p : TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)) :
    pullbackBaerSumProj E F T
        (TauCeti.SquareZeroExtension.baerSumMk (E.pullback T) (F.pullback T) p) =
      TauCeti.SquareZeroExtension.baerSumMk E F
        ⟨(E.pullbackFst T p.1.1, F.pullbackFst T p.1.2),
          TauCeti.SquareZeroExtension.mem_fiberProduct.2
            (by simp [TauCeti.SquareZeroExtension.mem_fiberProduct.1 p.2])⟩ := by
  rw [pullbackBaerSumProj, AlgHom.liftOfSurjective_apply, pullbackBaerSumToBaseFiber_apply]

/-- Canonical `A`-algebra map from the fiber product `(E.pullback T) ×_T (F.pullback T)` to
`(E.baerSum F).pullback T`, constructed via `pullbackLift`, `baerSumMk`, and
`fiberProductLift`. -/
private noncomputable def pullbackBaerSumFiberAlgHom :
    TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T) →ₐ[A]
      ((E.baerSum F).pullback T).Ring :=
  (E.baerSum F).pullbackLift T
    (pullbackBaerSumToBaseFiber E F T)
    ((E.pullback T).π.comp ((AlgHom.fst A _ _).comp
      (TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)).val))
    (by ext p; simp [pullbackBaerSumToBaseFiber_apply])

/-- Explicit morphism of square-zero extensions `(E.pullback T).baerSum (F.pullback T) ⟶
(E.baerSum F).pullback T` witnessing compatibility of Baer sums with pullbacks along `T → B`. -/
noncomputable def pullbackBaerSumHom :
    (E.pullback T).baerSum (F.pullback T) ⟶ (E.baerSum F).pullback T :=
  TauCeti.SquareZeroExtension.baerSumLift (pullbackBaerSumFiberAlgHom E F T)
    (fun p ↦ by simp [pullbackBaerSumFiberAlgHom])
    (fun m n ↦ by
      apply (E.baerSum F).pullback_ext T
      · simp only [pullbackBaerSumFiberAlgHom,
          TauCeti.SquareZeroExtension.pullbackFst_pullbackLift_apply,
          pullbackBaerSumToBaseFiber_apply]
        have hcoord : (⟨(E.pullbackFst T ((E.pullback T).ι m),
            F.pullbackFst T ((F.pullback T).ι n)), by simp⟩ :
            TauCeti.SquareZeroExtension.fiberProduct E F) =
            ⟨(E.ι m, F.ι n), by simp⟩ :=
          Subtype.ext (by simp)
        rw [hcoord, TauCeti.SquareZeroExtension.baerSumMk_ι_ι,
          TauCeti.SquareZeroExtension.pullbackFst_ι]
      · simp [pullbackBaerSumFiberAlgHom])

/-- Pointwise evaluation of `pullbackBaerSumHom` on `baerSumMk`. -/
theorem pullbackBaerSumHom_toAlgHom_baerSumMk
    (p : TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)) :
    (pullbackBaerSumHom E F T).toAlgHom
        (TauCeti.SquareZeroExtension.baerSumMk (E.pullback T) (F.pullback T) p) =
      (E.baerSum F).pullbackLift T
        ((TauCeti.SquareZeroExtension.baerSumMk E F).comp
          (TauCeti.SquareZeroExtension.fiberProductLift
            ((E.pullbackFst T).comp ((AlgHom.fst A _ _).comp
              (TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)).val))
            ((F.pullbackFst T).comp ((AlgHom.snd A _ _).comp
              (TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)).val))
            fun q ↦ by simp [TauCeti.SquareZeroExtension.mem_fiberProduct.1 q.2]))
        ((E.pullback T).π.comp ((AlgHom.fst A _ _).comp
          (TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)).val))
        (by ext q; simp) p := by
  rw [pullbackBaerSumHom, TauCeti.SquareZeroExtension.baerSumLift_toAlgHom_baerSumMk]
  rfl

/-- Composition of `pullbackBaerSumHom` with the first pullback projection `pullbackFst`. -/
@[simp]
theorem pullbackFst_comp_pullbackBaerSumHom :
    ((E.baerSum F).pullbackFst T).comp (pullbackBaerSumHom E F T).toAlgHom =
      pullbackBaerSumProj E F T := by
  ext q
  obtain ⟨p, rfl⟩ :=
    TauCeti.SquareZeroExtension.baerSumMk_surjective (E.pullback T) (F.pullback T) q
  simp only [AlgHom.comp_apply, pullbackBaerSumHom_toAlgHom_baerSumMk,
    TauCeti.SquareZeroExtension.pullbackFst_pullbackLift_apply, pullbackBaerSumProj_baerSumMk]
  exact congrArg (TauCeti.SquareZeroExtension.baerSumMk E F) (Subtype.ext (by simp))

/-- Pointwise evaluation of `(E.baerSum F).pullbackFst T` on `pullbackBaerSumHom`. -/
@[simp]
theorem pullbackFst_pullbackBaerSumHom_apply
    (q : ((E.pullback T).baerSum (F.pullback T)).Ring) :
    (E.baerSum F).pullbackFst T ((pullbackBaerSumHom E F T).toAlgHom q) =
      pullbackBaerSumProj E F T q :=
  AlgHom.congr_fun (pullbackFst_comp_pullbackBaerSumHom E F T) q

/-- Pointwise evaluation of `(E.baerSum F).pullbackFst T` on the image of `baerSumMk` under
`pullbackBaerSumHom`. -/
theorem pullbackFst_pullbackBaerSumHom_baerSumMk
    (p : TauCeti.SquareZeroExtension.fiberProduct (E.pullback T) (F.pullback T)) :
    (E.baerSum F).pullbackFst T
        ((pullbackBaerSumHom E F T).toAlgHom
          (TauCeti.SquareZeroExtension.baerSumMk (E.pullback T) (F.pullback T) p)) =
      TauCeti.SquareZeroExtension.baerSumMk E F
        ⟨(E.pullbackFst T p.1.1, F.pullbackFst T p.1.2),
          TauCeti.SquareZeroExtension.mem_fiberProduct.2
            (by simp [TauCeti.SquareZeroExtension.mem_fiberProduct.1 p.2])⟩ := by
  rw [pullbackFst_pullbackBaerSumHom_apply, pullbackBaerSumProj_baerSumMk]

/-- Canonical morphism of square-zero extensions `(E.pullback T).neg ⟶ (E.neg).pullback T`
witnessing compatibility of extension negation with pullbacks along `T → B`. -/
noncomputable def pullbackNegHom :
    (E.pullback T).neg ⟶ (E.neg).pullback T where
  toAlgHom := (E.neg).pullbackLift T (E.pullbackFst T) (E.pullback T).π
    (by ext x; simp)
  π_toAlgHom x := by simp
  toAlgHom_ι m := by apply (E.neg).pullback_ext T <;> simp

/-- Composition of `pullbackNegHom` with `pullbackFst`. -/
@[simp]
theorem pullbackFst_comp_pullbackNegHom :
    ((E.neg).pullbackFst T).comp (pullbackNegHom E T).toAlgHom = E.pullbackFst T := by
  simp [pullbackNegHom]

/-- Pointwise evaluation of `(E.neg).pullbackFst T` on `pullbackNegHom`. -/
@[simp]
theorem pullbackFst_pullbackNegHom_apply (x : ((E.pullback T).neg).Ring) :
    (E.neg).pullbackFst T ((pullbackNegHom E T).toAlgHom x) = E.pullbackFst T x := by
  simp [pullbackNegHom]

end PullbackBaerSum

section PullbackExalHom

variable {A : Type u} {B T : Type v} {M : Type t}
  [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
  [CommRing T] [Algebra A T] [Algebra T B] [IsScalarTower A T B]
  [Module T M] [IsScalarTower T B M]

/-- Extension-level preservation of Baer sums under pullback along `T → B`. -/
theorem pullbackBaerSum_extensionClass
    (E F : TauCeti.SquareZeroExtension.{max v t} A B M) :
    ((E.baerSum F).pullback T).extensionClass =
      (E.pullback T).extensionClass + (F.pullback T).extensionClass := by
  rw [← TauCeti.SquareZeroExtension.extensionClass_baerSum]
  exact (TauCeti.SquareZeroExtension.extensionClass_eq_extensionClass_iff.2
    ⟨pullbackBaerSumHom E F T⟩).symm

/-- Pullback along `T → B` preserves Baer sums both on `TauCeti.Exal A B M` and on extension
representatives. -/
theorem pullback_preserves_baerSum :
    (∀ x y : TauCeti.Exal A B M,
      TauCeti.Exal.pullback T (x + y) =
        TauCeti.Exal.pullback T x + TauCeti.Exal.pullback T y) ∧
    (∀ E F : TauCeti.SquareZeroExtension.{max v t} A B M,
      ((E.baerSum F).pullback T).extensionClass =
        (E.pullback T).extensionClass + (F.pullback T).extensionClass) := by
  refine ⟨fun x y ↦ ?_, fun E F ↦ pullbackBaerSum_extensionClass E F⟩
  obtain ⟨E, rfl⟩ := TauCeti.SquareZeroExtension.extensionClass_surjective x
  obtain ⟨F, rfl⟩ := TauCeti.SquareZeroExtension.extensionClass_surjective y
  rw [← TauCeti.SquareZeroExtension.extensionClass_baerSum]
  simp only [TauCeti.Exal.pullback_extensionClass,
    TauCeti.SquareZeroExtension.morphismObstruction_def]
  exact pullbackBaerSum_extensionClass E F

variable [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]
  [Module Tᵐᵒᵖ M] [IsCentralScalar T M] [IsScalarTower A T M] [IsScalarTower A Tᵐᵒᵖ M]

/-- Pullback along `T → B` packaged as an additive monoid homomorphism
`TauCeti.Exal A B M →+ TauCeti.Exal A T M`. -/
@[expose] noncomputable def exalPullbackAddMonoidHom :
    TauCeti.Exal A B M →+ TauCeti.Exal A T M where
  toFun := TauCeti.Exal.pullback T
  map_zero' := TauCeti.Exal.pullback_zero
  map_add' := (pullback_preserves_baerSum (A := A) (B := B) (T := T) (M := M)).1

/-- Pointwise evaluation of `exalPullbackAddMonoidHom`. -/
@[simp]
theorem exalPullbackAddMonoidHom_apply (x : TauCeti.Exal A B M) :
    exalPullbackAddMonoidHom (A := A) (B := B) (T := T) (M := M) x =
      TauCeti.Exal.pullback T x :=
  rfl

/-- Pullback is contravariantly functorial on `TauCeti.Exal` along a tower `A → U → T → B`. -/
theorem exalPullbackAddMonoidHom_comp
    {U : Type v} [CommRing U] [Algebra A U] [Algebra U T] [Algebra U B]
    [IsScalarTower A U T] [IsScalarTower A U B] [IsScalarTower U T B]
    [Module U M] [IsScalarTower U T M] [IsScalarTower U B M]
    [Module Uᵐᵒᵖ M] [IsCentralScalar U M] [IsScalarTower A U M] [IsScalarTower A Uᵐᵒᵖ M] :
    (exalPullbackAddMonoidHom (A := A) (B := T) (T := U) (M := M)).comp
        (exalPullbackAddMonoidHom (A := A) (B := B) (T := T) (M := M)) =
      exalPullbackAddMonoidHom (A := A) (B := B) (T := U) (M := M) := by
  ext x
  exact TauCeti.Exal.pullback_pullback U x

end PullbackExalHom

section PullbackExalId

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

/-- Pullback along the identity algebra map `B → B` is the identity on `TauCeti.Exal A B M`. -/
@[simp]
theorem exalPullbackAddMonoidHom_id :
    exalPullbackAddMonoidHom (A := A) (B := B) (T := B) (M := M) =
      AddMonoidHom.id (TauCeti.Exal A B M) := by
  ext x
  exact TauCeti.Exal.pullback_self x

end PullbackExalId

section PullbackLiftingCompatibility

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]
  {E F : TauCeti.SquareZeroExtension.{w} A B M}
  (T : Type v') [CommRing T] [Algebra A T] [Algebra T B] [IsScalarTower A T B]
  [Module T M] [IsScalarTower T B M]

/-- Given `A`-algebra lifts `gE : T →ₐ[A] E.Ring` and `gF : T →ₐ[A] F.Ring` of `T → B`,
constructs an explicit `A`-algebra lift `T →ₐ[A] (E.baerSum F).Ring` via
`splittingPullbackEquiv`, `baerSumSplittingOfSplittings`, and `pullbackBaerSumHom`. -/
noncomputable def pullbackBaerSumLift
    (gE : {g : T →ₐ[A] E.Ring // E.π.comp g = IsScalarTower.toAlgHom A T B})
    (gF : {g : T →ₐ[A] F.Ring // F.π.comp g = IsScalarTower.toAlgHom A T B}) :
    {g : T →ₐ[A] (E.baerSum F).Ring //
      (E.baerSum F).π.comp g = IsScalarTower.toAlgHom A T B} :=
  (E.baerSum F).splittingPullbackEquiv T
    ((baerSumSplittingOfSplittings
      ((E.splittingPullbackEquiv T).symm gE)
      ((F.splittingPullbackEquiv T).symm gF)).map (pullbackBaerSumHom E F T))

/-- Pointwise evaluation of `pullbackBaerSumLift T gE gF` at `x : T`. -/
@[simp]
theorem pullbackBaerSumLift_apply
    (gE : {g : T →ₐ[A] E.Ring // E.π.comp g = IsScalarTower.toAlgHom A T B})
    (gF : {g : T →ₐ[A] F.Ring // F.π.comp g = IsScalarTower.toAlgHom A T B}) (x : T) :
    (pullbackBaerSumLift T gE gF).1 x =
      TauCeti.SquareZeroExtension.baerSumMk E F
        ⟨(gE.1 x, gF.1 x), TauCeti.SquareZeroExtension.mem_fiberProduct.2
          (by rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, gE.2, gF.2])⟩ := by
  simp only [pullbackBaerSumLift, TauCeti.SquareZeroExtension.splittingPullbackEquiv_apply,
    AlgHom.comp_apply, TauCeti.SquareZeroExtension.Splitting.map_toAlgHom,
    baerSumSplittingOfSplittings_toAlgHom_apply, pullbackBaerSumHom_toAlgHom_baerSumMk,
    TauCeti.SquareZeroExtension.pullbackFst_pullbackLift_apply,
    TauCeti.SquareZeroExtension.splittingPullbackEquiv_symm_apply]
  exact congrArg (TauCeti.SquareZeroExtension.baerSumMk E F) (Subtype.ext (by simp))

/-- Existential lifting compatibility: if `T → B` admits `A`-algebra lifts through `E` and `F`,
then it admits an `A`-algebra lift through `E.baerSum F`. -/
theorem pullbackBaerSum_exists_lift
    (hE : ∃ gE : T →ₐ[A] E.Ring, E.π.comp gE = IsScalarTower.toAlgHom A T B)
    (hF : ∃ gF : T →ₐ[A] F.Ring, F.π.comp gF = IsScalarTower.toAlgHom A T B) :
    ∃ g : T →ₐ[A] (E.baerSum F).Ring,
      (E.baerSum F).π.comp g = IsScalarTower.toAlgHom A T B := by
  obtain ⟨gE, hgE⟩ := hE
  obtain ⟨gF, hgF⟩ := hF
  exact ⟨(pullbackBaerSumLift T ⟨gE, hgE⟩ ⟨gF, hgF⟩).1,
    (pullbackBaerSumLift T ⟨gE, hgE⟩ ⟨gF, hgF⟩).2⟩

end PullbackLiftingCompatibility

/-! ### 3. Prime, Radical, Differential-Prime, Prime-Differential, and Keigher-Special Spectra -/

section Spectra

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] (E : TauCeti.SquareZeroExtension.{w} A B M)

/-- Every radical ideal of `E.Ring` contains the square-zero kernel `RingHom.ker E.π.toRingHom`. -/
theorem squareZeroKer_le_of_isRadical {I : Ideal E.Ring} (hI : I.IsRadical) :
    RingHom.ker E.π.toRingHom ≤ I := by
  intro x hx
  apply hI
  refine ⟨2, ?_⟩
  have hx2 : x ^ 2 ∈ RingHom.ker E.π ^ 2 := Ideal.pow_mem_pow hx 2
  rw [E.sq_ker_π, Ideal.mem_bot] at hx2
  rw [hx2]
  exact I.zero_mem

/-- Every prime ideal of `E.Ring` contains the square-zero kernel `RingHom.ker E.π.toRingHom`. -/
theorem squareZeroKer_le_of_isPrime {P : Ideal E.Ring} (hP : P.IsPrime) :
    RingHom.ker E.π.toRingHom ≤ P :=
  squareZeroKer_le_of_isRadical E hP.isRadical

private lemma isRadical_comap_of_surjective {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {φ : R₁ →+* R₂} (hsurj : Function.Surjective φ) {J : Ideal R₂} :
    (J.comap φ).IsRadical ↔ J.IsRadical := by
  refine ⟨fun hJ b ⟨n, hbn⟩ ↦ ?_, fun hJ a ⟨n, han⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj b
    exact hJ ⟨n, by simpa only [Ideal.mem_comap, map_pow] using hbn⟩
  · exact hJ ⟨n, by simpa only [Ideal.mem_comap, map_pow] using han⟩

/-- Order isomorphism between prime ideals of `E.Ring` and prime ideals of `B` induced by
extension and contraction along `E.π`. -/
@[expose] noncomputable def primeOrderIsoSquareZero :
    {P : Ideal E.Ring // P.IsPrime} ≃o {Q : Ideal B // Q.IsPrime} where
  toFun P := by
    have : P.1.IsPrime := P.2
    exact ⟨P.1.map E.π.toRingHom,
      Ideal.map_isPrime_of_surjective E.π_surjective (squareZeroKer_le_of_isPrime E P.2)⟩
  invFun Q := by
    have : Q.1.IsPrime := Q.2
    exact ⟨Q.1.comap E.π.toRingHom, Ideal.comap_isPrime E.π.toRingHom Q.1⟩
  left_inv P := by
    apply Subtype.ext
    change (P.1.map E.π.toRingHom).comap E.π.toRingHom = P.1
    rw [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr (squareZeroKer_le_of_isPrime E P.2)]
  right_inv Q := by
    apply Subtype.ext
    exact Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective Q.1
  map_rel_iff' {P₁ P₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
    have h' := Ideal.comap_mono (f := E.π.toRingHom) h
    change (P₁.1.map E.π.toRingHom).comap E.π.toRingHom ≤
      (P₂.1.map E.π.toRingHom).comap E.π.toRingHom at h'
    rwa [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr (squareZeroKer_le_of_isPrime E P₁.2),
      sup_eq_left.mpr (squareZeroKer_le_of_isPrime E P₂.2)] at h'

/-- Evaluation of `primeOrderIsoSquareZero E` as `Ideal.map E.π.toRingHom`. -/
@[simp]
theorem primeOrderIsoSquareZero_apply (P : {P : Ideal E.Ring // P.IsPrime}) :
    (primeOrderIsoSquareZero E P : Ideal B) = P.1.map E.π.toRingHom :=
  rfl

/-- Evaluation of `(primeOrderIsoSquareZero E).symm` as `Ideal.comap E.π.toRingHom`. -/
@[simp]
theorem primeOrderIsoSquareZero_symm_apply (Q : {Q : Ideal B // Q.IsPrime}) :
    ((primeOrderIsoSquareZero E).symm Q : Ideal E.Ring) = Q.1.comap E.π.toRingHom :=
  rfl

/-- Order isomorphism between radical ideals of `E.Ring` and radical ideals of `B` induced by
extension and contraction along `E.π`. -/
@[expose] noncomputable def radicalOrderIsoSquareZero :
    {I : Ideal E.Ring // I.IsRadical} ≃o {J : Ideal B // J.IsRadical} where
  toFun I := ⟨I.1.map E.π.toRingHom, fun b ⟨n, hbn⟩ ↦ by
    obtain ⟨a, rfl⟩ := E.π_surjective b
    have ha_comap : a ^ n ∈ (I.1.map E.π.toRingHom).comap E.π.toRingHom := by
      rw [Ideal.mem_comap, map_pow]
      exact hbn
    rw [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr (squareZeroKer_le_of_isRadical E I.2)]
      at ha_comap
    exact Ideal.mem_map_of_mem _ (I.2 ⟨n, ha_comap⟩)⟩
  invFun J := ⟨J.1.comap E.π.toRingHom, fun a ⟨n, han⟩ ↦
    J.2 ⟨n, by simpa only [Ideal.mem_comap, map_pow] using han⟩⟩
  left_inv I := by
    apply Subtype.ext
    change (I.1.map E.π.toRingHom).comap E.π.toRingHom = I.1
    rw [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr (squareZeroKer_le_of_isRadical E I.2)]
  right_inv J := by
    apply Subtype.ext
    exact Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective J.1
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
    have h' := Ideal.comap_mono (f := E.π.toRingHom) h
    change (I₁.1.map E.π.toRingHom).comap E.π.toRingHom ≤
      (I₂.1.map E.π.toRingHom).comap E.π.toRingHom at h'
    rwa [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr (squareZeroKer_le_of_isRadical E I₁.2),
      sup_eq_left.mpr (squareZeroKer_le_of_isRadical E I₂.2)] at h'

/-- Evaluation of `radicalOrderIsoSquareZero E` as `Ideal.map E.π.toRingHom`. -/
@[simp]
theorem radicalOrderIsoSquareZero_apply (I : {I : Ideal E.Ring // I.IsRadical}) :
    (radicalOrderIsoSquareZero E I : Ideal B) = I.1.map E.π.toRingHom :=
  rfl

/-- Evaluation of `(radicalOrderIsoSquareZero E).symm` as `Ideal.comap E.π.toRingHom`. -/
@[simp]
theorem radicalOrderIsoSquareZero_symm_apply (J : {J : Ideal B // J.IsRadical}) :
    ((radicalOrderIsoSquareZero E).symm J : Ideal E.Ring) = J.1.comap E.π.toRingHom :=
  rfl

section CompatibleDerivations

variable {D_E : Derivation A E.Ring E.Ring} {D_B : Derivation A B B}
  (hD : ∀ x, E.π (D_E x) = D_B (E.π x))

include hD

/-- For compatible derivations `D_E` and `D_B` along `E.π`, the kernel `RingHom.ker E.π.toRingHom`
is a `D_E`-differential ideal. -/
theorem isDifferential_ker_π : (RingHom.ker E.π.toRingHom).IsDifferential D_E :=
  Ideal.isDifferential_ker hD

/-- Contraction along `E.π` reflects and preserves differential ideals for compatible derivations
`D_E` and `D_B`. -/
theorem isDifferential_comap_π_iff (J : Ideal B) :
    (J.comap E.π.toRingHom).IsDifferential D_E ↔ J.IsDifferential D_B := by
  refine ⟨fun hJ b hb ↦ ?_, fun hJ ↦ hJ.comap hD⟩
  obtain ⟨x, rfl⟩ := E.π_surjective b
  rw [← hD x]
  exact hJ hb

/-- Extension along `E.π` preserves and reflects differential ideals containing
`RingHom.ker E.π.toRingHom`. -/
theorem isDifferential_map_π_iff {I : Ideal E.Ring}
    (hker : RingHom.ker E.π.toRingHom ≤ I) :
    (I.map E.π.toRingHom).IsDifferential D_B ↔ I.IsDifferential D_E := by
  rw [← isDifferential_comap_π_iff E hD,
    Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective I,
    ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]

private lemma isDifferential_map_π_of_isDifferential {I : Ideal E.Ring}
    (hI : I.IsDifferential D_E) :
    (I.map E.π.toRingHom).IsDifferential D_B := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective E.π.toRingHom E.π_surjective).mp hb
  change D_B (E.π a) ∈ Ideal.map E.π.toRingHom I
  rw [← hD a]
  exact Ideal.mem_map_of_mem E.π.toRingHom (hI ha)

/-- Preimage correspondence for differential primes across a square-zero extension:
`(Q.comap E.π.toRingHom).IsDifferentialPrime D_E ↔ Q.IsDifferentialPrime D_B`. -/
theorem differentialPrime_squareZeroPreimage (Q : Ideal B) :
    (Q.comap E.π.toRingHom).IsDifferentialPrime D_E ↔ Q.IsDifferentialPrime D_B := by
  rw [Ideal.isDifferentialPrime_iff, Ideal.isDifferentialPrime_iff,
    isDifferential_comap_π_iff E hD Q]
  refine and_congr_left fun _ ↦ ⟨fun hP ↦ ?_, fun hQ ↦ Ideal.comap_isPrime E.π.toRingHom Q⟩
  have hmap := Ideal.map_isPrime_of_surjective E.π_surjective (squareZeroKer_le_of_isPrime E hP)
  change (Ideal.map E.π.toRingHom (Ideal.comap E.π.toRingHom Q)).IsPrime at hmap
  rwa [Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective Q] at hmap

/-- Image correspondence for differential primes across a square-zero extension: if
`P.IsDifferentialPrime D_E`, then `(P.map E.π.toRingHom).IsDifferentialPrime D_B`. -/
theorem differentialPrime_squareZeroImage {P : Ideal E.Ring}
    (hP : P.IsDifferentialPrime D_E) :
    (P.map E.π.toRingHom).IsDifferentialPrime D_B := by
  have : P.IsPrime := hP.isPrime
  exact ⟨Ideal.map_isPrime_of_surjective E.π_surjective (squareZeroKer_le_of_isPrime E hP.isPrime),
    (isDifferential_map_π_iff E hD (squareZeroKer_le_of_isPrime E hP.isPrime)).mpr
      hP.isDifferential⟩

/-- Order isomorphism between differential prime ideals of `(E.Ring, D_E)` and differential prime
ideals of `(B, D_B)` induced by `E.π`. -/
@[expose] noncomputable def differentialPrimeOrderIsoSquareZero :
    {P : Ideal E.Ring // P.IsDifferentialPrime D_E} ≃o
      {Q : Ideal B // Q.IsDifferentialPrime D_B} where
  toFun P := ⟨P.1.map E.π.toRingHom, differentialPrime_squareZeroImage E hD P.2⟩
  invFun Q := ⟨Q.1.comap E.π.toRingHom, (differentialPrime_squareZeroPreimage E hD Q.1).mpr Q.2⟩
  left_inv P := by
    apply Subtype.ext
    change (P.1.map E.π.toRingHom).comap E.π.toRingHom = P.1
    rw [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr (squareZeroKer_le_of_isPrime E P.2.isPrime)]
  right_inv Q := by
    apply Subtype.ext
    exact Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective Q.1
  map_rel_iff' {P₁ P₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
    have h' := Ideal.comap_mono (f := E.π.toRingHom) h
    change (P₁.1.map E.π.toRingHom).comap E.π.toRingHom ≤
      (P₂.1.map E.π.toRingHom).comap E.π.toRingHom at h'
    rwa [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr (squareZeroKer_le_of_isPrime E P₁.2.isPrime),
      sup_eq_left.mpr (squareZeroKer_le_of_isPrime E P₂.2.isPrime)] at h'

/-- Evaluation of `differentialPrimeOrderIsoSquareZero` as `Ideal.map E.π.toRingHom`. -/
@[simp]
theorem differentialPrimeOrderIsoSquareZero_apply
    (P : {P : Ideal E.Ring // P.IsDifferentialPrime D_E}) :
    (differentialPrimeOrderIsoSquareZero E hD P : Ideal B) = P.1.map E.π.toRingHom :=
  rfl

/-- Evaluation of `(differentialPrimeOrderIsoSquareZero).symm` as `Ideal.comap E.π.toRingHom`. -/
@[simp]
theorem differentialPrimeOrderIsoSquareZero_symm_apply
    (Q : {Q : Ideal B // Q.IsDifferentialPrime D_B}) :
    ((differentialPrimeOrderIsoSquareZero E hD).symm Q : Ideal E.Ring) =
      Q.1.comap E.π.toRingHom :=
  rfl

/-- Every prime differential ideal of `(E.Ring, D_E)` contains `RingHom.ker E.π.toRingHom`
because `RingHom.ker E.π.toRingHom` is differential and has square zero. -/
theorem squareZeroKer_le_of_isPrimeDifferential {P : Ideal E.Ring}
    (hP : P.IsPrimeDifferential D_E) :
    RingHom.ker E.π.toRingHom ≤ P := by
  refine hP.pow_le (isDifferential_ker_π E hD) (n := 2) ?_
  change (RingHom.ker E.π) ^ 2 ≤ P
  rw [E.sq_ker_π]
  exact bot_le

private lemma isPrimeDifferential_of_comap {Q : Ideal B}
    (hQ : (Q.comap E.π.toRingHom).IsPrimeDifferential D_E) :
    Q.IsPrimeDifferential D_B := by
  refine ⟨fun htop ↦ hQ.ne_top (htop ▸ Ideal.comap_top),
    (isDifferential_comap_π_iff E hD Q).mp hQ.isDifferential, fun I_B J_B hIB hJB hIJ ↦ ?_⟩
  have hIE : (I_B.comap E.π.toRingHom).IsDifferential D_E :=
    (isDifferential_comap_π_iff E hD I_B).mpr hIB
  have hJE : (J_B.comap E.π.toRingHom).IsDifferential D_E :=
    (isDifferential_comap_π_iff E hD J_B).mpr hJB
  have hprod : I_B.comap E.π.toRingHom * J_B.comap E.π.toRingHom ≤ Q.comap E.π.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap (f := E.π.toRingHom), Ideal.map_mul,
      Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective I_B,
      Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective J_B]
    exact hIJ
  rcases hQ.mul_le hIE hJE hprod with hI | hJ
  · left
    rwa [← Ideal.map_le_iff_le_comap (f := E.π.toRingHom),
      Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective I_B] at hI
  · right
    rwa [← Ideal.map_le_iff_le_comap (f := E.π.toRingHom),
      Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective J_B] at hJ

private lemma isPrimeDifferential_comap {Q : Ideal B} (hQ : Q.IsPrimeDifferential D_B) :
    (Q.comap E.π.toRingHom).IsPrimeDifferential D_E := by
  refine ⟨fun htop ↦ hQ.ne_top ?_,
    (isDifferential_comap_π_iff E hD Q).mpr hQ.isDifferential, fun I_E J_E hIE hJE hIJ ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have h1 : (1 : E.Ring) ∈ Q.comap E.π.toRingHom := htop ▸ Submodule.mem_top
    simpa only [Ideal.mem_comap, map_one] using h1
  · have hIB : (I_E.map E.π.toRingHom).IsDifferential D_B :=
      isDifferential_map_π_of_isDifferential E hD hIE
    have hJB : (J_E.map E.π.toRingHom).IsDifferential D_B :=
      isDifferential_map_π_of_isDifferential E hD hJE
    have hprod : I_E.map E.π.toRingHom * J_E.map E.π.toRingHom ≤ Q := by
      rw [← Ideal.map_mul, Ideal.map_le_iff_le_comap (f := E.π.toRingHom)]
      exact hIJ
    rcases hQ.mul_le hIB hJB hprod with hI | hJ
    · exact Or.inl ((Ideal.map_le_iff_le_comap (f := E.π.toRingHom)).mp hI)
    · exact Or.inr ((Ideal.map_le_iff_le_comap (f := E.π.toRingHom)).mp hJ)

/-- Preimage correspondence for prime differential ideals across a square-zero extension:
`(Q.comap E.π.toRingHom).IsPrimeDifferential D_E ↔ Q.IsPrimeDifferential D_B`. -/
theorem primeDifferential_squareZeroPreimage (Q : Ideal B) :
    (Q.comap E.π.toRingHom).IsPrimeDifferential D_E ↔ Q.IsPrimeDifferential D_B :=
  ⟨isPrimeDifferential_of_comap E hD, isPrimeDifferential_comap E hD⟩

/-- Preimage correspondence for Keigher special differential ideals across a square-zero extension:
`(J.comap E.π.toRingHom).IsKeigherSpecial D_E ↔ J.IsKeigherSpecial D_B`. -/
theorem keigherSpecial_squareZeroPreimage (J : Ideal B) :
    (J.comap E.π.toRingHom).IsKeigherSpecial D_E ↔ J.IsKeigherSpecial D_B := by
  rw [Ideal.isKeigherSpecial_iff, Ideal.isKeigherSpecial_iff,
    isDifferential_comap_π_iff E hD J, isRadical_comap_of_surjective E.π_surjective]

/-- Image correspondence for Keigher special differential ideals across a square-zero extension: if
`I.IsKeigherSpecial D_E`, then `(I.map E.π.toRingHom).IsKeigherSpecial D_B`. -/
theorem keigherSpecial_squareZeroImage {I : Ideal E.Ring} (hI : I.IsKeigherSpecial D_E) :
    (I.map E.π.toRingHom).IsKeigherSpecial D_B := by
  refine ⟨(isDifferential_map_π_iff E hD (squareZeroKer_le_of_isRadical E hI.isRadical)).mpr
      hI.isDifferential, fun b ⟨n, hbn⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := E.π_surjective b
  have ha_comap : a ^ n ∈ (I.map E.π.toRingHom).comap E.π.toRingHom := by
    rw [Ideal.mem_comap, map_pow]
    exact hbn
  rw [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
    ← RingHom.ker_eq_comap_bot,
    sup_eq_left.mpr (squareZeroKer_le_of_isRadical E hI.isRadical)] at ha_comap
  exact Ideal.mem_map_of_mem _ (hI.isRadical ⟨n, ha_comap⟩)

/-- Order isomorphism between Keigher special differential ideals of `(E.Ring, D_E)` and Keigher
special differential ideals of `(B, D_B)` induced by `E.π`. -/
@[expose] noncomputable def keigherSpecialOrderIsoSquareZero :
    {I : Ideal E.Ring // I.IsKeigherSpecial D_E} ≃o
      {J : Ideal B // J.IsKeigherSpecial D_B} where
  toFun I := ⟨I.1.map E.π.toRingHom, keigherSpecial_squareZeroImage E hD I.2⟩
  invFun J := ⟨J.1.comap E.π.toRingHom, (keigherSpecial_squareZeroPreimage E hD J.1).mpr J.2⟩
  left_inv I := by
    apply Subtype.ext
    change (I.1.map E.π.toRingHom).comap E.π.toRingHom = I.1
    rw [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr (squareZeroKer_le_of_isRadical E I.2.isRadical)]
  right_inv J := by
    apply Subtype.ext
    exact Ideal.map_comap_of_surjective E.π.toRingHom E.π_surjective J.1
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
    have h' := Ideal.comap_mono (f := E.π.toRingHom) h
    change (I₁.1.map E.π.toRingHom).comap E.π.toRingHom ≤
      (I₂.1.map E.π.toRingHom).comap E.π.toRingHom at h'
    rwa [Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      Ideal.comap_map_of_surjective E.π.toRingHom E.π_surjective,
      ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr (squareZeroKer_le_of_isRadical E I₁.2.isRadical),
      sup_eq_left.mpr (squareZeroKer_le_of_isRadical E I₂.2.isRadical)] at h'

/-- Evaluation of `keigherSpecialOrderIsoSquareZero` as `Ideal.map E.π.toRingHom`. -/
@[simp]
theorem keigherSpecialOrderIsoSquareZero_apply
    (I : {I : Ideal E.Ring // I.IsKeigherSpecial D_E}) :
    (keigherSpecialOrderIsoSquareZero E hD I : Ideal B) = I.1.map E.π.toRingHom :=
  rfl

/-- Evaluation of `(keigherSpecialOrderIsoSquareZero).symm` as `Ideal.comap E.π.toRingHom`. -/
@[simp]
theorem keigherSpecialOrderIsoSquareZero_symm_apply
    (J : {J : Ideal B // J.IsKeigherSpecial D_B}) :
    ((keigherSpecialOrderIsoSquareZero E hD).symm J : Ideal E.Ring) =
      J.1.comap E.π.toRingHom :=
  rfl

end CompatibleDerivations

end Spectra

/-! ### 4. Keigher Closure Invariance across Nilpotent and Square-Zero Extensions -/

section KeigherClosureInvariance

private lemma sup_pow_le_sup_pow {A : Type*} [CommSemiring A] (I K : Ideal A) (k : ℕ) :
    (I ⊔ K) ^ k ≤ I ⊔ K ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact Ideal.mul_le_right.trans le_sup_left
    · exact Ideal.mul_le_right.trans le_sup_left
    · exact Ideal.mul_le_left.trans le_sup_left
    · exact le_sup_right

/-- Characteristic-free core power inclusion: for any ideals `I, K` of a commutative `R`-algebra
`A` with `R`-derivation `D` and any `k : ℕ`, `((I ⊔ K).differentialCore D) ^ k ≤
(I ⊔ K ^ k).differentialCore D`. -/
theorem differentialCore_sup_pow_le
    {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) (I K : Ideal A) (k : ℕ) :
    ((I ⊔ K).differentialCore D) ^ k ≤ (I ⊔ K ^ k).differentialCore D := by
  have hpow_diff : (((I ⊔ K).differentialCore D) ^ k).IsDifferential D :=
    ((I ⊔ K).isDifferential_differentialCore D).pow k
  rw [Ideal.le_differentialCore_iff hpow_diff]
  exact (Ideal.pow_right_mono ((I ⊔ K).differentialCore_le D) k).trans (sup_pow_le_sup_pow I K k)

/-- Absorbing a nilpotent ideal `K` into `I` leaves Keigher's `♯`-closure unchanged:
`(I ⊔ K).keigherClosure D = I.keigherClosure D`. -/
theorem keigherClosure_sup_of_isNilpotent
    {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) (I : Ideal A) {K : Ideal A} (hK : IsNilpotent K) :
    (I ⊔ K).keigherClosure D = I.keigherClosure D := by
  refine le_antisymm ?_ (Ideal.keigherClosure_mono D le_sup_left)
  intro a ha
  rw [Ideal.mem_keigherClosure_iff] at ha ⊢
  obtain ⟨m, hm⟩ := ha
  obtain ⟨k, hk⟩ := hK
  have hmk : a ^ (m * k) ∈ (I ⊔ K ^ k).differentialCore D := by
    rw [pow_mul]
    exact differentialCore_sup_pow_le D I K k (Ideal.pow_mem_pow hm k)
  rw [hk, Ideal.zero_eq_bot, sup_bot_eq] at hmk
  exact ⟨m * k, hmk⟩

private lemma iterate_comp_eq_of_comm
    {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B]
    {D_A : Derivation R A A} {D_B : Derivation R B B}
    {φ : A →+* B} (hφ : ∀ a, φ (D_A a) = D_B (φ a)) (n : ℕ) (a : A) :
    φ ((⇑D_A)^[n] a) = (⇑D_B)^[n] (φ a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (D_A a), hφ a]

/-- Compatibility of `Ideal.differentialCore` with contraction `Ideal.comap φ` along a ring
homomorphism `φ` intertwining derivations `D_A` and `D_B`. -/
theorem differentialCore_comap_eq
    {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B]
    {D_A : Derivation R A A} {D_B : Derivation R B B}
    {φ : A →+* B} (hφ : ∀ a, φ (D_A a) = D_B (φ a)) (J : Ideal B) :
    (J.comap φ).differentialCore D_A = (J.differentialCore D_B).comap φ := by
  ext a
  simp only [Ideal.mem_differentialCore_iff, Ideal.mem_comap, iterate_comp_eq_of_comm hφ]

/-- Compatibility of Keigher's `♯`-closure with contraction `Ideal.comap φ` along a ring
homomorphism `φ` intertwining derivations `D_A` and `D_B`. -/
theorem keigherClosure_comap_eq
    {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B]
    {D_A : Derivation R A A} {D_B : Derivation R B B}
    {φ : A →+* B} (hφ : ∀ a, φ (D_A a) = D_B (φ a)) (J : Ideal B) :
    (J.comap φ).keigherClosure D_A = (J.keigherClosure D_B).comap φ := by
  ext a
  simp only [Ideal.mem_keigherClosure_iff, Ideal.mem_comap, differentialCore_comap_eq hφ, map_pow]

/-- Invariance of Keigher's `♯`-closure across any surjective ring homomorphism
`φ : E' →+* B` with nilpotent kernel and compatible derivations `D_E`, `D_B`:
`I.keigherClosure D_E = ((I.map φ).keigherClosure D_B).comap φ`. -/
theorem keigherClosure_nilpotentExtension_eq
    {R E' B : Type*} [CommRing R] [CommRing E'] [CommRing B] [Algebra R E'] [Algebra R B]
    {φ : E' →+* B} (hsurj : Function.Surjective φ)
    (hnil : IsNilpotent (RingHom.ker φ))
    {D_E : Derivation R E' E'} {D_B : Derivation R B B}
    (hD : ∀ x, φ (D_E x) = D_B (φ x)) (I : Ideal E') :
    I.keigherClosure D_E = ((I.map φ).keigherClosure D_B).comap φ := by
  rw [← keigherClosure_comap_eq hD (I.map φ),
    Ideal.comap_map_of_surjective φ hsurj I, ← RingHom.ker_eq_comap_bot]
  exact (keigherClosure_sup_of_isNilpotent D_E I hnil).symm

/-- Specialization of `keigherClosure_nilpotentExtension_eq` to a square-zero extension
`E : TauCeti.SquareZeroExtension.{w} A B M`. -/
theorem keigherClosure_squareZeroExtension_eq
    {A : Type u} {B : Type v} {M : Type t}
    [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
    (E : TauCeti.SquareZeroExtension.{w} A B M)
    {D_E : Derivation A E.Ring E.Ring} {D_B : Derivation A B B}
    (hD : ∀ x, E.π (D_E x) = D_B (E.π x)) (I : Ideal E.Ring) :
    I.keigherClosure D_E =
      ((I.map E.π.toRingHom).keigherClosure D_B).comap E.π.toRingHom :=
  keigherClosure_nilpotentExtension_eq E.π_surjective ⟨2, E.sq_ker_π⟩ hD I

end KeigherClosureInvariance

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Componentwise `A`-derivation `(b, m) ↦ (D b, D m)` on the trivial square-zero extension
`TrivSqZeroExt B B` induced by a derivation `D : Derivation A B B`. -/
@[expose] def trivSqZeroExtDerivationSelf
    {A : Type u} {B : Type v} [CommSemiring A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) :
    Derivation A (TrivSqZeroExt B B) (TrivSqZeroExt B B) where
  toLinearMap :=
    { toFun x := TrivSqZeroExt.inl (D x.fst) + TrivSqZeroExt.inr (D x.snd)
      map_add' x y := by ext <;> simp [map_add]
      map_smul' a x := by ext <;> simp }
  map_one_eq_zero' := by ext <;> simp
  leibniz' x y := by
    ext
    · simp [Derivation.leibniz, smul_eq_mul]
    · simp [Derivation.leibniz, smul_eq_mul]
      ring

/-- Pointwise evaluation of `trivSqZeroExtDerivationSelf D`. -/
@[simp]
theorem trivSqZeroExtDerivationSelf_apply
    {A : Type u} {B : Type v} [CommSemiring A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (x : TrivSqZeroExt B B) :
    trivSqZeroExtDerivationSelf D x =
      TrivSqZeroExt.inl (D x.fst) + TrivSqZeroExt.inr (D x.snd) :=
  rfl

/-- First coordinate of `trivSqZeroExtDerivationSelf D x`. -/
theorem trivSqZeroExtDerivationSelf_fst
    {A : Type u} {B : Type v} [CommSemiring A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (x : TrivSqZeroExt B B) :
    (trivSqZeroExtDerivationSelf D x).fst = D x.fst := by
  simp

/-- Second coordinate of `trivSqZeroExtDerivationSelf D x`. -/
theorem trivSqZeroExtDerivationSelf_snd
    {A : Type u} {B : Type v} [CommSemiring A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (x : TrivSqZeroExt B B) :
    (trivSqZeroExtDerivationSelf D x).snd = D x.snd := by
  simp

/-- Compatibility of `trivSqZeroExtDerivationSelf D` with the projection
`(TauCeti.SquareZeroExtension.squareZero A B B).π`. -/
theorem trivSqZeroExtDerivationSelf_π
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (x : TrivSqZeroExt B B) :
    (TauCeti.SquareZeroExtension.squareZero A B B).π
        (trivSqZeroExtDerivationSelf D x) =
      D ((TauCeti.SquareZeroExtension.squareZero A B B).π x) := by
  simp

open Polynomial in
/-- Concrete Euler derivation witness on `TrivSqZeroExt ℚ[X] ℚ[X]`: lifting the Euler
derivation `X • Polynomial.derivative'` via `trivSqZeroExtDerivationSelf` produces a nontrivial
proper differential prime preimage `P = (X).comap π`, which is Keigher special and equals the
Keigher `♯`-closure of the non-radical principal ideal `(TrivSqZeroExt.inl (X ^ 2))`. -/
theorem trivSqZeroExtDerivationSelf_eulerRat_witness :
    let D_B : Derivation ℚ ℚ[X] ℚ[X] := (X : ℚ[X]) • derivative'
    let D_E : Derivation ℚ (TrivSqZeroExt ℚ[X] ℚ[X]) (TrivSqZeroExt ℚ[X] ℚ[X]) :=
      trivSqZeroExtDerivationSelf D_B
    let π : TrivSqZeroExt ℚ[X] ℚ[X] →+* ℚ[X] :=
      (TrivSqZeroExt.fstHom ℚ ℚ[X] ℚ[X]).toRingHom
    let P : Ideal (TrivSqZeroExt ℚ[X] ℚ[X]) := (Ideal.span {(X : ℚ[X])}).comap π
    let I₀ : Ideal (TrivSqZeroExt ℚ[X] ℚ[X]) :=
      Ideal.span {TrivSqZeroExt.inl (X ^ 2 : ℚ[X])}
    P ≠ ⊥ ∧ P ≠ ⊤ ∧ P.IsDifferentialPrime D_E ∧ P.IsKeigherSpecial D_E ∧
      I₀.keigherClosure D_E = P := by
  intro D_B D_E π P I₀
  have hsurj : Function.Surjective π := fun b ↦ ⟨TrivSqZeroExt.inl b, rfl⟩
  have hker_sq : RingHom.ker π ^ 2 = ⊥ :=
    (TauCeti.SquareZeroExtension.squareZero ℚ ℚ[X] ℚ[X]).sq_ker_π
  have hcompat : ∀ x, π (D_E x) = D_B (π x) :=
    trivSqZeroExtDerivationSelf_π D_B
  have hQ_dp : (Ideal.span {(X : ℚ[X])}).IsDifferentialPrime D_B :=
    Ideal.isDifferentialPrime_span_X_euler_rat
  have : (Ideal.span {(X : ℚ[X])}).IsPrime := hQ_dp.isPrime
  have hP_diff : P.IsDifferential D_E := hQ_dp.isDifferential.comap hcompat
  have hP_prime : P.IsPrime := Ideal.comap_isPrime π (Ideal.span {(X : ℚ[X])})
  have hP_dp : P.IsDifferentialPrime D_E := ⟨hP_prime, hP_diff⟩
  have hP_ks : P.IsKeigherSpecial D_E := hP_dp.isKeigherSpecial
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hinr : TrivSqZeroExt.inr (1 : ℚ[X]) ∈ P := by
      simp [P, π]
    rw [hbot, Ideal.mem_bot] at hinr
    have h1 : (1 : ℚ[X]) = 0 := congrArg TrivSqZeroExt.snd hinr
    exact one_ne_zero h1
  have hP_ne_top : P ≠ ⊤ := hP_dp.ne_top
  have hI₀_map : I₀.map π = Ideal.span {(X ^ 2 : ℚ[X])} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hX2_kc : (Ideal.span {(X ^ 2 : ℚ[X])}).keigherClosure D_B =
      Ideal.span {(X : ℚ[X])} := by
    rw [Ideal.keigherClosure_eq_radical (Ideal.isDifferential_span_X_pow_succ_euler 1)]
    refine le_antisymm ?_ ?_
    · rw [Ideal.IsPrime.radical_le_iff hQ_dp.isPrime, Ideal.span_le, Set.singleton_subset_iff, sq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact ⟨2, Ideal.subset_span (Set.mem_singleton _)⟩
  have hkc : I₀.keigherClosure D_E = P := by
    rw [keigherClosure_nilpotentExtension_eq hsurj ⟨2, hker_sq⟩ hcompat I₀, hI₀_map, hX2_kc]
  exact ⟨hP_ne_bot, hP_ne_top, hP_dp, hP_ks, hkc⟩

/-- Concrete nontrivial Baer-sum and pullback witness on `TauCeti.SquareZeroExtension.zmodFour`:
`zmodFour` does not split and has nonzero class in `TauCeti.Exal ℤ (ZMod 2) (ZMod 2)`, its Baer
sum `zmodFour.baerSum zmodFour.neg` splits (via `baerSumNegSplitting`), and
`exalPullbackAddMonoidHom (ZMod 2)` is nontrivial. -/
theorem baerSum_zmodFour_splitting_and_exalPullback_nontrivial :
    (∃ E : TauCeti.SquareZeroExtension.{0} ℤ (ZMod 2) (ZMod 2),
      IsEmpty E.Splitting ∧
      E.extensionClass ≠ 0 ∧
      Nonempty (E.baerSum E.neg).Splitting ∧
      (E.baerSum E.neg).extensionClass = 0) ∧
    exalPullbackAddMonoidHom (A := ℤ) (B := ZMod 2) (T := ZMod 2) (M := ZMod 2) ≠ 0 := by
  refine ⟨⟨TauCeti.SquareZeroExtension.zmodFour,
    TauCeti.SquareZeroExtension.isEmpty_splitting_zmodFour,
    TauCeti.SquareZeroExtension.zmodFour_extensionClass_ne_zero,
    ⟨TauCeti.SquareZeroExtension.baerSumNegSplitting TauCeti.SquareZeroExtension.zmodFour⟩,
    ?_⟩, ?_⟩
  · exact (TauCeti.SquareZeroExtension.extensionClass_eq_zero_iff _).mpr
      ⟨TauCeti.SquareZeroExtension.baerSumNegSplitting TauCeti.SquareZeroExtension.zmodFour⟩
  · intro hzero
    have hval := DFunLike.congr_fun hzero
      TauCeti.SquareZeroExtension.zmodFour.extensionClass
    rw [exalPullbackAddMonoidHom_id, AddMonoidHom.id_apply, AddMonoidHom.zero_apply] at hval
    exact TauCeti.SquareZeroExtension.zmodFour_extensionClass_ne_zero hval

/-- Concrete pullback trivialization witness on `TauCeti.SquareZeroExtension.zmodFour`: pulling
`zmodFour` back along the quotient `ZMod 4 → ZMod 2` yields a split extension of `ZMod 4` by
`ZMod 2` over `ℤ`. -/
theorem pullbackBaerSum_zmodFour_trivial_witness :
    let π₄₂ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
    let _ : Algebra (ZMod 4) (ZMod 2) := π₄₂.toAlgebra
    let _ : IsScalarTower ℤ (ZMod 4) (ZMod 2) :=
      IsScalarTower.of_algebraMap_eq (fun x ↦ by simp)
    let _ : Module (ZMod 4) (ZMod 2) := Module.compHom (ZMod 2) π₄₂
    let _ : IsScalarTower (ZMod 4) (ZMod 2) (ZMod 2) := ⟨fun a b m ↦ by
      change (π₄₂ a * b) * m = π₄₂ a * (b * m)
      exact mul_assoc (π₄₂ a) b m⟩
    ∃ E : TauCeti.SquareZeroExtension.{0} ℤ (ZMod 2) (ZMod 2),
      E.extensionClass ≠ 0 ∧ Nonempty (E.pullback (ZMod 4)).Splitting := by
  intro π₄₂ _ _ _ _
  refine ⟨TauCeti.SquareZeroExtension.zmodFour,
    TauCeti.SquareZeroExtension.zmodFour_extensionClass_ne_zero,
    ⟨(TauCeti.SquareZeroExtension.zmodFour.splittingPullbackEquiv (ZMod 4)).symm
      ⟨AlgHom.id ℤ (ZMod 4), ?_⟩⟩⟩
  ext x
  rfl

end Witnesses

end RingTheory.SquareZeroKaehlerInterop
