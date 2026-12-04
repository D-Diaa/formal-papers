module

public import PaperLib.RingTheory.RingHom.Epimorphism
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.QuasiFinite

import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.Etale.Weakly
import TauCeti.RingTheory.Flat.Descent
import TauCeti.RingTheory.Ideal.Pure
import TauCeti.RingTheory.TensorProduct.Descent
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Unramified and Weakly Étale Ring Homomorphisms

This module develops the ring-homomorphism APIs and structural theorems for unramified maps
(`RingHom.Unramified`, wrapping `Algebra.Unramified`) and weakly étale (absolutely flat) maps
(`RingHom.WeaklyEtale`, wrapping `Algebra.WeaklyEtale`), building on `Mathlib` and `TauCeti`.

## Main declarations

* `RingHom.Unramified`: ring homomorphisms that are formally unramified and of finite type, with
  surjectivity/étale/quasi-finite bridges, characterizations of `Etale` as `Smooth ∧ Unramified`
  and `Flat ∧ FinitePresentation ∧ Unramified`, unconditional right-cancellation (`of_comp`),
  `RingHom.PropertyIsLocal`, and faithfully flat descent (`codescendsAlong_faithfullyFlat`).
* `Algebra.WeaklyEtale.formallyUnramified`, `RingHom.WeaklyEtale.formallyUnramified`: Kähler
  vanishing (`Ω[S⁄R] = 0`) for weakly étale algebras and ring homomorphisms via pure diagonal
  ideals (`I² = I`).
* `Algebra.etale_iff_weaklyEtale_and_finitePresentation`,
  `RingHom.etale_iff_weaklyEtale_and_finitePresentation`: étaleness equals weak étaleness plus
  finite presentation.
* `Algebra.WeaklyEtale.of_flat_of_isEpi`, `RingHom.WeaklyEtale.of_flat_of_isEpimorphism`,
  `Algebra.WeaklyEtale.of_isLocalization`, `RingHom.WeaklyEtale.holdsForLocalization`: flat
  epimorphisms and arbitrary submonoid localizations are weakly étale.
* `Algebra.WeaklyEtale.of_restrictScalars`, `RingHom.WeaklyEtale.of_comp`: diagonal tower
  cancellation across arbitrary universes, together with `RingHom.PropertyIsLocal`,
  `RingHom.OfLocalizationPrime`, and `RingHom.CodescendsAlong` along faithfully flat maps.
* Explicit `[Nontrivial]` witnesses (`ℤ →+* ℚ`, `ℤ →+* ℤ / (2)`, `ℚ →+* ℚ[X]`, and
  `ℤ × ℤ →+* ℤ`) separating unramified, weakly étale, smooth, and étale homomorphisms.
-/

@[expose] public section

open TensorProduct

/-! ### Section 1: Algebra-level unramified and étale characterizations -/

namespace Algebra

universe u v w

/-- An `R`-algebra `S` is unramified if and only if it is formally unramified and of finite type. -/
theorem unramified_iff (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] :
    Unramified R S ↔ FormallyUnramified R S ∧ FiniteType R S :=
  ⟨fun h ↦ ⟨h.formallyUnramified, h.finiteType⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every surjective `R`-algebra homomorphism from an unramified `R`-algebra has unramified
codomain. -/
theorem Unramified.of_surjective {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Unramified R A]
    (f : A →ₐ[R] B) (hf : Function.Surjective f) : Unramified R B :=
  ⟨FormallyUnramified.of_surjective f hf, FiniteType.of_surjective f hf⟩

/-- Right-cancellation of unramifiedness in scalar towers (with no assumption on `R → S`). -/
theorem Unramified.of_restrictScalars (R : Type u) (S : Type v) (T : Type w)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Unramified R T] : Unramified S T :=
  ⟨FormallyUnramified.of_restrictScalars R S T, FiniteType.of_restrictScalars_finiteType R S T⟩

/-- An `R`-algebra is étale if and only if it is smooth and unramified. -/
theorem etale_iff_smooth_and_unramified {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    Etale R S ↔ Smooth R S ∧ Unramified R S := by
  rw [Etale.iff_formallyUnramified_and_smooth, unramified_iff]
  exact ⟨fun ⟨hfu, hsm⟩ ↦ ⟨hsm, hfu, inferInstance⟩, fun ⟨hsm, hfu, _⟩ ↦ ⟨hfu, hsm⟩⟩

/-- An `R`-algebra is étale if and only if it is flat, finitely presented, and unramified. -/
theorem etale_iff_flat_and_finitePresentation_and_unramified {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    Etale R S ↔ Module.Flat R S ∧ FinitePresentation R S ∧ Unramified R S := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩, fun ⟨_, _, _⟩ ↦ ?_⟩
  exact Etale.of_formallyUnramified_of_flat

end Algebra

/-! ### Section 2: Unramified ring homomorphisms (`RingHom.Unramified`) -/

namespace RingHom

universe u v w

/-- A ring homomorphism `f : R →+* S` is **unramified** if `S`, endowed with `f.toAlgebra`, is an
unramified `R`-algebra (formally unramified and of finite type). -/
@[algebraize RingHom.Unramified.toAlgebra]
def Unramified {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  @Algebra.Unramified R _ S _ f.toAlgebra

section UnramifiedGeneral

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

theorem unramified_def (f : R →+* S) :
    f.Unramified ↔ @Algebra.Unramified R _ S _ f.toAlgebra := Iff.rfl

/-- Helper lemma for `algebraize`: an unramified ring map makes its codomain an unramified
algebra. -/
theorem Unramified.toAlgebra {f : R →+* S} (hf : f.Unramified) :
    @Algebra.Unramified R _ S _ f.toAlgebra := hf

@[simp, grind =]
theorem unramified_algebraMap [Algebra R S] :
    (algebraMap R S).Unramified ↔ Algebra.Unramified R S := by
  rw [Unramified, toAlgebra_algebraMap]

/-- A ring homomorphism is unramified if and only if it is formally unramified and of finite
type. -/
theorem unramified_iff_formallyUnramified_and_finiteType (f : R →+* S) :
    f.Unramified ↔ f.FormallyUnramified ∧ f.FiniteType := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.unramified_iff R S

/-- Every unramified ring homomorphism is formally unramified. -/
theorem Unramified.formallyUnramified {f : R →+* S} (hf : f.Unramified) : f.FormallyUnramified :=
  ((unramified_iff_formallyUnramified_and_finiteType f).mp hf).1

/-- Every unramified ring homomorphism is of finite type. -/
theorem Unramified.finiteType {f : R →+* S} (hf : f.Unramified) : f.FiniteType :=
  ((unramified_iff_formallyUnramified_and_finiteType f).mp hf).2

/-- Every surjective ring homomorphism is unramified. -/
theorem Unramified.of_surjective {f : R →+* S} (hf : Function.Surjective f) : f.Unramified :=
  (unramified_iff_formallyUnramified_and_finiteType f).mpr
    ⟨FormallyUnramified.of_surjective hf, FiniteType.of_surjective f hf⟩

/-- Every bijective ring homomorphism is unramified. -/
theorem Unramified.of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.Unramified :=
  Unramified.of_surjective hf.surjective

variable (R) in
/-- The identity homomorphism on any commutative ring is unramified. -/
theorem Unramified.id : (RingHom.id R).Unramified :=
  Unramified.of_surjective Function.surjective_id

/-- Every étale ring homomorphism is unramified. -/
theorem Etale.unramified {f : R →+* S} (hf : f.Etale) : f.Unramified := by
  algebraize [f]
  exact inferInstanceAs (Algebra.Unramified R S)

/-- Every unramified ring homomorphism is quasi-finite. -/
theorem Unramified.quasiFinite {f : R →+* S} (hf : f.Unramified) : f.QuasiFinite := by
  algebraize [f]
  exact inferInstanceAs (Algebra.QuasiFinite R S)

/-- A ring homomorphism is étale if and only if it is smooth and unramified. -/
theorem etale_iff_smooth_and_unramified (f : R →+* S) :
    f.Etale ↔ f.Smooth ∧ f.Unramified := by
  algebraize [f]
  exact Algebra.etale_iff_smooth_and_unramified (R := R) (S := S)

/-- A ring homomorphism is étale if and only if it is flat, finitely presented, and unramified. -/
theorem etale_iff_flat_and_finitePresentation_and_unramified (f : R →+* S) :
    f.Etale ↔ f.Flat ∧ f.FinitePresentation ∧ f.Unramified := by
  algebraize [f]
  exact Algebra.etale_iff_flat_and_finitePresentation_and_unramified (R := R) (S := S)

/-- Composition of unramified ring homomorphisms across arbitrary universes is unramified. -/
theorem Unramified.comp {g : S →+* T} {f : R →+* S}
    (hg : g.Unramified) (hf : f.Unramified) : (g.comp f).Unramified := by
  algebraize [f, g, g.comp f]
  exact Algebra.Unramified.comp R S T

/-- Right-cancellation of unramifiedness: if `g.comp f` is unramified (with no hypothesis on `f`),
then `g` is unramified. -/
theorem Unramified.of_comp {f : R →+* S} {g : S →+* T}
    (h : (g.comp f).Unramified) : g.Unramified := by
  algebraize [f, g, g.comp f]
  exact Algebra.Unramified.of_restrictScalars R S T

end UnramifiedGeneral

private lemma unramified_eq_formallyUnramified_and_finiteType :
    @Unramified.{u, u} = fun R S (_ : CommRing R) (_ : CommRing S) f ↦
      f.FormallyUnramified ∧ f.FiniteType := by
  ext R S _ _ f
  exact unramified_iff_formallyUnramified_and_finiteType f

namespace Unramified

/-- Unramified ring homomorphisms contain all identity maps. -/
theorem containsIdentities : ContainsIdentities.{u} Unramified := Unramified.id

/-- Unramified ring homomorphisms are closed under composition. -/
theorem stableUnderComposition : StableUnderComposition.{u} Unramified :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hg.comp hf

/-- Unramified ring homomorphisms are invariant under ring isomorphisms on either side. -/
theorem respectsIso : RespectsIso.{u} Unramified :=
  stableUnderComposition.respectsIso fun e ↦ of_bijective e.bijective

/-- Unramified ring homomorphisms are stable under arbitrary cobase change. -/
theorem isStableUnderBaseChange : IsStableUnderBaseChange.{u} Unramified := by
  rw [unramified_eq_formallyUnramified_and_finiteType]
  exact FormallyUnramified.isStableUnderBaseChange.and finiteType_isStableUnderBaseChange

/-- Unramifiedness holds for all localizations away from a single element. -/
theorem holdsForLocalizationAway : HoldsForLocalizationAway.{u} Unramified :=
  fun _ S _ _ _ r _ ↦ (unramified_iff_formallyUnramified_and_finiteType _).mpr
    ⟨FormallyUnramified.holdsForLocalizationAway S r, finiteType_holdsForLocalizationAway S r⟩

/-- Unramified maps are preserved under submonoid localization (`LocalizationPreserves`). -/
theorem localizationPreserves : LocalizationPreserves.{u} Unramified :=
  isStableUnderBaseChange.localizationPreserves

/-- Unramifiedness is a local property on both the algebraic source and target. -/
theorem propertyIsLocal : PropertyIsLocal.{u} Unramified := by
  rw [unramified_eq_formallyUnramified_and_finiteType]
  exact FormallyUnramified.propertyIsLocal.and finiteType_isLocal

/-- Unramifiedness is Zariski-local on the algebraic target. -/
theorem ofLocalizationSpanTarget : OfLocalizationSpanTarget.{u} Unramified :=
  propertyIsLocal.ofLocalizationSpanTarget

/-- Unramifiedness is Zariski-local on the algebraic source. -/
theorem ofLocalizationSpan : OfLocalizationSpan.{u} Unramified :=
  propertyIsLocal.ofLocalizationSpan

/-- Unramifiedness descends along faithfully flat ring homomorphisms. -/
theorem codescendsAlong_faithfullyFlat : CodescendsAlong.{u} Unramified FaithfullyFlat := by
  rw [unramified_eq_formallyUnramified_and_finiteType]
  exact FormallyUnramified.codescendsAlong_faithfullyFlat.and
    FiniteType.codescendsAlong_faithfullyFlat

end Unramified

end RingHom

/-! ### Section 3: Algebra-level weakly étale theorems (Kähler vanishing, epimorphisms, towers) -/

namespace Algebra

universe u v w

namespace WeaklyEtale

/-- **Kähler vanishing for weakly étale algebras.** Every weakly étale `R`-algebra `S` is formally
unramified (`Ω[S⁄R]` is subsingleton): flatness of the surjective multiplication map
`S ⊗[R] S →ₐ[R] S` makes its kernel pure, hence idempotent (`I² = I`), forcing `I / I² = 0`. -/
instance (priority := 100) formallyUnramified {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [WeaklyEtale R S] : FormallyUnramified R S := by
  have hpure : (KaehlerDifferential.ideal R S).Pure :=
    (Ideal.pure_iff_forall_exists_eq_mul _).mpr <|
      (AlgHom.flat_iff_forall_exists_eq_mul_of_surjective _
        (Algebra.TensorProduct.lmul'_surjective R S)).mp (WeaklyEtale.flat_lmul' R S)
  have hsub : Subsingleton (KaehlerDifferential.ideal R S).Cotangent :=
    (Ideal.cotangent_subsingleton_iff _).mpr (Ideal.isIdempotentElem_of_pure _)
  exact ⟨hsub⟩

/-- Every flat `R`-algebra epimorphism (`Module.Flat R S` and `Algebra.IsEpi R S`) is weakly
étale because `S ⊗[R] S →ₐ[R] S` is bijective and hence flat. -/
theorem of_flat_of_isEpi {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.IsEpi R S] : WeaklyEtale R S where
  flat_lmul' := RingHom.Flat.of_bijective ((Algebra.isEpi_iff_bijective_lmul' R S).mp inferInstance)

/-- Every localization `S = M⁻¹R` of a commutative ring at a multiplicative submonoid `M` is
weakly étale over `R`. -/
theorem of_isLocalization {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] : WeaklyEtale R S :=
  have := IsLocalization.flat S M
  have := Algebra.IsEpi.of_isLocalization M S
  of_flat_of_isEpi

/-- Weakly étale algebras are preserved under `R`-algebra equivalences. -/
theorem of_equiv {R : Type u} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [WeaklyEtale R A] (e : A ≃ₐ[R] B) : WeaklyEtale R B := by
  let _ : Algebra A B := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Algebra.Etale A B :=
    .of_equiv ({ e with commutes' := fun _ ↦ rfl } : A ≃ₐ[A] B)
  exact WeaklyEtale.trans R A B

/-- Weakly étale algebras are invariant under `R`-algebra equivalences. -/
theorem iff_of_equiv {R : Type u} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) : WeaklyEtale R A ↔ WeaklyEtale R B :=
  ⟨fun _ ↦ of_equiv e, fun _ ↦ of_equiv e.symm⟩

attribute [local instance] ULift.algebra' in
/-- **Diagonal tower cancellation for weakly étale algebras.** In any scalar tower `R → S → T`
across arbitrary universes, if `S` and `T` are weakly étale over `R`, then `T` is weakly étale
over `S`. -/
theorem of_restrictScalars (R : Type u) (S : Type v) (T : Type w)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [WeaklyEtale R S] [WeaklyEtale R T] : WeaklyEtale S T := by
  have hflat : Module.Flat S T := by
    let R' := ULift.{max v w} R
    let S' := ULift.{max u w} S
    let T' := ULift.{max u v} T
    have : IsScalarTower R' S' T' := .of_algebraMap_eq fun ⟨r⟩ ↦
      ULift.ext (IsScalarTower.algebraMap_apply R S T r)
    have : WeaklyEtale R' S' := ulift_iff.mpr ‹_›
    have : Module.Flat R' T' :=
      Module.Flat.ulift_left_iff.mpr (Module.Flat.ulift_right_iff.mpr inferInstance)
    have : Module.Flat S' T' := (WeaklyEtale.flat_iff (R := R') (S := S') (T := T')).mpr this
    exact Module.Flat.ulift_right_iff.mp (Module.Flat.ulift_left_iff.mp this)
  refine ⟨hflat, ?_⟩
  let q : T ⊗[R] T →ₐ[R] T ⊗[S] T := Algebra.TensorProduct.mapOfCompatibleSMul S R R T T
  have hq : Function.Surjective q := Algebra.TensorProduct.mapOfCompatibleSMul_surjective S R R T T
  have hcomp : ((Algebra.TensorProduct.lmul' S (S := T)).restrictScalars R).comp q =
      Algebra.TensorProduct.lmul' R (S := T) := by ext <;> rfl
  refine (AlgHom.flat_iff_forall_exists_eq_mul_of_surjective _
    (Algebra.TensorProduct.lmul'_surjective S T)).mpr fun z hz ↦ ?_
  obtain ⟨z', rfl⟩ := hq z
  have hz' : Algebra.TensorProduct.lmul' R z' = 0 := by
    simpa [← hcomp] using hz
  obtain ⟨w', hw'0, hzw'⟩ :=
    (AlgHom.flat_iff_forall_exists_eq_mul_of_surjective _
      (Algebra.TensorProduct.lmul'_surjective R T)).mp (WeaklyEtale.flat_lmul' R T) z' hz'
  refine ⟨q w', ?_, by rw [← map_mul, ← hzw']⟩
  simpa [← hcomp] using hw'0

/-- **Faithfully flat descent of weak étaleness.** If `T` is faithfully flat over `R` and
`T ⊗[R] S` is weakly étale over `T` (with `S` and `T` in a common universe), then `S` is weakly
étale over `R`. -/
theorem of_weaklyEtale_tensorProduct_of_faithfullyFlat {R : Type v} {S : Type u} (T : Type u)
    [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Algebra R T] [Module.FaithfullyFlat R T]
    [WeaklyEtale T (T ⊗[R] S)] : WeaklyEtale R S where
  flat := Module.Flat.of_flat_tensorProduct R S T
  flat_lmul' := by
    refine RingHom.Flat.codescendsAlong_faithfullyFlat.of_tensorProduct_map (S := T)
      (Algebra.TensorProduct.lmul' R (S := S)) ?_
    let e : (T ⊗[R] S) ⊗[T] (T ⊗[R] S) ≃ₐ[T] T ⊗[R] (S ⊗[R] S) :=
      (Algebra.TensorProduct.cancelBaseChange R T T _ _).trans (Algebra.TensorProduct.assoc ..)
    have heq : (Algebra.TensorProduct.map (AlgHom.id R T)
        (Algebra.TensorProduct.lmul' R (S := S))).toRingHom.comp e.toRingEquiv.toRingHom =
        (Algebra.TensorProduct.lmul' T (S := T ⊗[R] S)).toRingHom := by
      ext <;> simp [e, TensorProduct.one_def, Algebra.smul_def]
    exact (RingHom.Flat.comp_iff_of_bijective_right e.bijective).mp
      (heq ▸ WeaklyEtale.flat_lmul' T (T ⊗[R] S))

end WeaklyEtale

/-- **Finite-presentation criterion for étale algebras.** An `R`-algebra `S` is étale if and only
if it is weakly étale and of finite presentation. -/
theorem etale_iff_weaklyEtale_and_finitePresentation {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    Etale R S ↔ WeaklyEtale R S ∧ FinitePresentation R S :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ Etale.of_formallyUnramified_of_flat⟩

end Algebra

/-! ### Section 4: Weakly étale ring homomorphisms (`RingHom.WeaklyEtale`) -/

namespace RingHom

universe u v w

/-- A ring homomorphism `f : R →+* S` is **weakly étale** (or **absolutely flat**) if `S`, endowed
with `f.toAlgebra`, is a weakly étale `R`-algebra (`f` and `S ⊗[R] S → S` are both flat). -/
@[algebraize RingHom.WeaklyEtale.toAlgebra]
def WeaklyEtale {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  @Algebra.WeaklyEtale R S _ _ f.toAlgebra

section WeaklyEtaleGeneral

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

theorem weaklyEtale_def (f : R →+* S) :
    f.WeaklyEtale ↔ @Algebra.WeaklyEtale R S _ _ f.toAlgebra := Iff.rfl

/-- Helper lemma for `algebraize`: a weakly étale ring map makes its codomain a weakly étale
algebra. -/
theorem WeaklyEtale.toAlgebra {f : R →+* S} (hf : f.WeaklyEtale) :
    @Algebra.WeaklyEtale R S _ _ f.toAlgebra := hf

@[simp, grind =]
theorem weaklyEtale_algebraMap [Algebra R S] :
    (algebraMap R S).WeaklyEtale ↔ Algebra.WeaklyEtale R S := by
  rw [WeaklyEtale, toAlgebra_algebraMap]

/-- A ring homomorphism `f : R →+* S` is weakly étale iff `f` is flat and the induced diagonal
multiplication `S ⊗[R] S → S` is flat. -/
theorem weaklyEtale_iff_flat_and_flat_lmul' (f : R →+* S) :
    f.WeaklyEtale ↔
      f.Flat ∧ (RingHomClass.toRingHom (@Algebra.TensorProduct.lmul' R S _ _ f.toAlgebra)).Flat :=
  by
    let _ : Algebra R S := f.toAlgebra
    exact Algebra.weaklyEtale_iff R S

/-- Every weakly étale ring homomorphism is flat. -/
theorem WeaklyEtale.flat {f : R →+* S} (hf : f.WeaklyEtale) : f.Flat :=
  ((weaklyEtale_iff_flat_and_flat_lmul' f).mp hf).1

/-- **Kähler vanishing for weakly étale maps**: every weakly étale ring homomorphism is formally
unramified. -/
theorem WeaklyEtale.formallyUnramified {f : R →+* S} (hf : f.WeaklyEtale) : f.FormallyUnramified :=
  by
    algebraize [f]
    exact inferInstanceAs (Algebra.FormallyUnramified R S)

/-- Every étale ring homomorphism is weakly étale. -/
theorem Etale.weaklyEtale {f : R →+* S} (hf : f.Etale) : f.WeaklyEtale := by
  algebraize [f]
  exact inferInstanceAs (Algebra.WeaklyEtale R S)

/-- **Finite-presentation criterion for étale ring homomorphisms**: `f` is étale iff `f` is weakly
étale and of finite presentation. -/
theorem etale_iff_weaklyEtale_and_finitePresentation (f : R →+* S) :
    f.Etale ↔ f.WeaklyEtale ∧ f.FinitePresentation := by
  algebraize [f]
  exact Algebra.etale_iff_weaklyEtale_and_finitePresentation (R := R) (S := S)

/-- Every flat ring epimorphism (`f.Flat` and `f.IsEpimorphism`) is weakly étale. -/
theorem WeaklyEtale.of_flat_of_isEpimorphism {f : R →+* S} (hf : f.Flat)
    (hepi : f.IsEpimorphism) : f.WeaklyEtale := by
  let _ : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf
  have : Algebra.IsEpi R S := hepi.toAlgebra
  exact Algebra.WeaklyEtale.of_flat_of_isEpi

/-- Every flat `R`-algebra structure map satisfying `1 ⊗ₜ s = s ⊗ₜ 1` for all `s : S` is weakly
étale. -/
theorem WeaklyEtale.of_flat_of_forall_one_tmul_eq [Algebra R S] (hf : (algebraMap R S).Flat)
    (hepi : ∀ s : S, (1 : S) ⊗ₜ[R] s = s ⊗ₜ[R] (1 : S)) : (algebraMap R S).WeaklyEtale :=
  WeaklyEtale.of_flat_of_isEpimorphism hf <|
    isEpimorphism_algebraMap.mpr ((Algebra.isEpi_iff_forall_one_tmul_eq R S).mpr hepi)

/-- Every bijective ring homomorphism is weakly étale. -/
theorem WeaklyEtale.of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.WeaklyEtale :=
  (Etale.of_bijective hf).weaklyEtale

variable (R) in
/-- The identity homomorphism on any commutative ring is weakly étale. -/
theorem WeaklyEtale.id : (RingHom.id R).WeaklyEtale :=
  WeaklyEtale.of_bijective Function.bijective_id

/-- Composition of weakly étale ring homomorphisms across arbitrary universes is weakly étale. -/
theorem WeaklyEtale.comp {g : S →+* T} {f : R →+* S}
    (hg : g.WeaklyEtale) (hf : f.WeaklyEtale) : (g.comp f).WeaklyEtale := by
  algebraize [f, g, g.comp f]
  exact Algebra.WeaklyEtale.trans R S T

/-- **Diagonal tower cancellation**: if `f : R →+* S` and `g.comp f : R →+* T` are weakly étale,
then `g : S →+* T` is weakly étale. -/
theorem WeaklyEtale.of_comp {f : R →+* S} {g : S →+* T}
    (hf : f.WeaklyEtale) (hgf : (g.comp f).WeaklyEtale) : g.WeaklyEtale := by
  algebraize [f, g, g.comp f]
  exact Algebra.WeaklyEtale.of_restrictScalars R S T

end WeaklyEtaleGeneral

namespace WeaklyEtale

/-- Weakly étale ring homomorphisms contain all identity maps. -/
theorem containsIdentities : ContainsIdentities.{u} WeaklyEtale := WeaklyEtale.id

/-- Weakly étale ring homomorphisms are closed under composition. -/
theorem stableUnderComposition : StableUnderComposition.{u} WeaklyEtale :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hg.comp hf

/-- Weakly étale ring homomorphisms are invariant under ring isomorphisms on either side. -/
theorem respectsIso : RespectsIso.{u} WeaklyEtale :=
  stableUnderComposition.respectsIso fun e ↦ of_bijective e.bijective

/-- Weakly étale ring homomorphisms hold for all localizations at multiplicative submonoids. -/
theorem holdsForLocalization : HoldsForLocalization.{u} WeaklyEtale := fun _ _ _ _ _ M _ ↦
  weaklyEtale_algebraMap.mpr (Algebra.WeaklyEtale.of_isLocalization M)

/-- Weakly étale ring homomorphisms hold for all localizations away from an element. -/
theorem holdsForLocalizationAway : HoldsForLocalizationAway.{u} WeaklyEtale :=
  holdsForLocalization.holdsForLocalizationAway

/-- Weakly étale ring homomorphisms are stable under arbitrary cobase change. -/
theorem isStableUnderBaseChange : IsStableUnderBaseChange.{u} WeaklyEtale := by
  refine IsStableUnderBaseChange.mk respectsIso fun R S T _ _ _ _ _ h ↦ ?_
  rw [weaklyEtale_algebraMap] at h ⊢
  infer_instance

/-- Weakly étale maps are preserved under submonoid localization (`LocalizationPreserves`). -/
theorem localizationPreserves : LocalizationPreserves.{u} WeaklyEtale :=
  isStableUnderBaseChange.localizationPreserves

/-- Weak étaleness is Zariski-local on the algebraic target. -/
theorem ofLocalizationSpanTarget : OfLocalizationSpanTarget.{u} WeaklyEtale := by
  intro R S _ _ f s hs H
  have hflat : f.Flat := Flat.ofLocalizationSpanTarget f s hs fun t ↦ (H t).flat
  let _ : Algebra R S := f.toAlgebra
  refine ⟨hflat, Flat.ofLocalizationSpanTarget (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
    s hs fun ⟨t, ht⟩ ↦ ?_⟩
  dsimp only
  have hwe : Algebra.WeaklyEtale R (Localization.Away t) := by
    rw [← weaklyEtale_algebraMap, IsScalarTower.algebraMap_eq R S (Localization.Away t),
      f.algebraMap_toAlgebra]
    exact H ⟨t, ht⟩
  let j : S →ₐ[R] Localization.Away t := IsScalarTower.toAlgHom R S (Localization.Away t)
  have hj : j.toRingHom.Flat := Flat.holdsForLocalizationAway _ t
  have hφ : (Algebra.TensorProduct.map j j).toRingHom.Flat := hj.tensorProductMap hj
  have hμ : (Algebra.TensorProduct.lmul' R (S := Localization.Away t)).toRingHom.Flat :=
    hwe.flat_lmul'
  have hfac : (algebraMap S (Localization.Away t)).comp
      (Algebra.TensorProduct.lmul' R (S := S)).toRingHom =
      (Algebra.TensorProduct.lmul' R (S := Localization.Away t)).toRingHom.comp
        (Algebra.TensorProduct.map j j).toRingHom := by
    ext <;> simp [j]
  rw [hfac]
  exact hφ.comp hμ

/-- Weak étaleness is Zariski-local on the algebraic source. -/
theorem ofLocalizationSpan : OfLocalizationSpan.{u} WeaklyEtale :=
  ofLocalizationSpanTarget.ofLocalizationSpan
    (stableUnderComposition.stableUnderCompositionWithLocalizationAway
      holdsForLocalizationAway).left

/-- Weak étaleness is a local property on both the algebraic source and target. -/
theorem propertyIsLocal : PropertyIsLocal.{u} WeaklyEtale where
  localizationAwayPreserves := localizationPreserves.away
  ofLocalizationSpanTarget := ofLocalizationSpanTarget
  ofLocalizationSpan := ofLocalizationSpan
  StableUnderCompositionWithLocalizationAwayTarget :=
    (stableUnderComposition.stableUnderCompositionWithLocalizationAway
      holdsForLocalizationAway).right

/-- Weak étaleness can be tested at all prime localizations (`OfLocalizationPrime`). -/
theorem ofLocalizationPrime : OfLocalizationPrime.{u} WeaklyEtale := by
  intro R S _ _ f H
  have hflat : f.Flat := Flat.ofLocalizationPrime f fun P hP ↦ (H P hP).flat
  let _ : Algebra R S := f.toAlgebra
  let μ : S ⊗[R] S →+* S := (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
  refine ⟨hflat, Flat.ofLocalizationPrime μ fun P hP ↦ ?_⟩
  let p : Ideal R := P.comap f
  have : p.IsPrime := Ideal.IsPrime.comap f
  let Q : Ideal (S ⊗[R] S) := P.comap μ
  have : Q.IsPrime := Ideal.IsPrime.comap μ
  let L : Localization.AtPrime Q →+* Localization.AtPrime P :=
    Localization.localRingHom Q P μ rfl
  have hRp : (algebraMap R (Localization.AtPrime p)).WeaklyEtale :=
    holdsForLocalization _ p.primeCompl
  have hSP_we : Algebra.WeaklyEtale R (Localization.AtPrime P) := by
    rw [← weaklyEtale_algebraMap]
    have hcomp : ((Localization.localRingHom p P f rfl).comp
        (algebraMap R (Localization.AtPrime p))).WeaklyEtale := (H P hP).comp hRp
    have heq : (Localization.localRingHom p P f rfl).comp
        (algebraMap R (Localization.AtPrime p)) = algebraMap R (Localization.AtPrime P) := by
      ext r
      exact (Localization.localRingHom_to_map p P f rfl r).trans rfl
    exact heq ▸ hcomp
  let j : S →ₐ[R] Localization.AtPrime P := IsScalarTower.toAlgHom R S (Localization.AtPrime P)
  let φ : S ⊗[R] S →ₐ[R] Localization.AtPrime P ⊗[R] Localization.AtPrime P :=
    Algebra.TensorProduct.map j j
  let μ_P := Algebra.TensorProduct.lmul' R (S := Localization.AtPrime P)
  have hL_surj : Function.Surjective L := fun y ↦ by
    obtain ⟨⟨s, u, hu⟩, hy⟩ := IsLocalization.surj P.primeCompl y
    have huQ : u ⊗ₜ[R] (1 : S) ∈ Q.primeCompl := by
      change μ (u ⊗ₜ[R] 1) ∉ P
      simpa [μ] using hu
    refine ⟨IsLocalization.mk' (Localization.AtPrime Q) (s ⊗ₜ[R] 1) ⟨u ⊗ₜ[R] 1, huQ⟩, ?_⟩
    apply (IsLocalization.map_units (Localization.AtPrime P) ⟨u, hu⟩).mul_left_inj.mp
    rw [hy, Localization.localRingHom_mk']
    simp [μ]
  let ψ₁ : Localization.AtPrime P →ₐ[R] Localization.AtPrime Q :=
    IsLocalization.liftAlgHom (M := P.primeCompl)
      (f := (IsScalarTower.toAlgHom R (S ⊗[R] S) (Localization.AtPrime Q)).comp
        Algebra.TensorProduct.includeLeft)
      fun ⟨u, hu⟩ ↦ IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q)
        ⟨u ⊗ₜ[R] (1 : S), by change μ (u ⊗ₜ[R] (1 : S)) ∉ P; simpa [μ] using hu⟩
  let ψ₂ : Localization.AtPrime P →ₐ[R] Localization.AtPrime Q :=
    IsLocalization.liftAlgHom (M := P.primeCompl)
      (f := (IsScalarTower.toAlgHom R (S ⊗[R] S) (Localization.AtPrime Q)).comp
        Algebra.TensorProduct.includeRight)
      fun ⟨u, hu⟩ ↦ IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q)
        ⟨(1 : S) ⊗ₜ[R] u, by change μ ((1 : S) ⊗ₜ[R] u) ∉ P; simpa [μ] using hu⟩
  let ψ : Localization.AtPrime P ⊗[R] Localization.AtPrime P →ₐ[R] Localization.AtPrime Q :=
    Algebra.TensorProduct.lift ψ₁ ψ₂ fun _ _ ↦ Commute.all _ _
  have hψφ : ψ.comp φ = IsScalarTower.toAlgHom R (S ⊗[R] S) (Localization.AtPrime Q) := by
    ext s
    · simp [ψ, φ, ψ₁, j]
    · simp [ψ, φ, ψ₂, j]
  have hLψ₁ : L.comp ψ₁.toRingHom = RingHom.id (Localization.AtPrime P) := by
    refine IsLocalization.ringHom_ext P.primeCompl ?_
    ext s
    have h1 : ψ₁ (algebraMap S (Localization.AtPrime P) s) =
        algebraMap (S ⊗[R] S) (Localization.AtPrime Q) (s ⊗ₜ[R] 1) :=
      IsLocalization.lift_eq (M := P.primeCompl) _ s
    simp [h1, L, μ]
  have hLψ₂ : L.comp ψ₂.toRingHom = RingHom.id (Localization.AtPrime P) := by
    refine IsLocalization.ringHom_ext P.primeCompl ?_
    ext s
    have h2 : ψ₂ (algebraMap S (Localization.AtPrime P) s) =
        algebraMap (S ⊗[R] S) (Localization.AtPrime Q) (1 ⊗ₜ[R] s) :=
      IsLocalization.lift_eq (M := P.primeCompl) _ s
    simp [h2, L, μ]
  have hLψ : ∀ w, L (ψ w) = μ_P w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [ψ, Algebra.TensorProduct.lift_tmul, map_mul, μ_P,
        Algebra.TensorProduct.lmul'_apply_tmul]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun hLψ₁ a) (DFunLike.congr_fun hLψ₂ b)
    | add x y hx hy => simp [map_add, hx, hy]
  refine (RingHom.flat_iff_forall_exists_eq_mul_of_surjective L hL_surj).mpr fun z hz ↦ ?_
  obtain ⟨⟨x, q⟩, hzq⟩ := IsLocalization.surj Q.primeCompl z
  have hx0 : μ_P (φ x) = 0 := by
    have hψφx : ψ (φ x) = algebraMap (S ⊗[R] S) (Localization.AtPrime Q) x :=
      DFunLike.congr_fun hψφ x
    rw [← hLψ, hψφx, ← hzq, map_mul, hz, zero_mul]
  obtain ⟨w_P, hw0, hxw⟩ :=
    (AlgHom.flat_iff_forall_exists_eq_mul_of_surjective μ_P
      (Algebra.TensorProduct.lmul'_surjective R (Localization.AtPrime P))).mp
      hSP_we.flat_lmul' (φ x) hx0
  refine ⟨ψ w_P, (hLψ w_P).trans hw0, ?_⟩
  apply (IsLocalization.map_units (Localization.AtPrime Q) q).mul_left_inj.mp
  have hψφx : ψ (φ x) = algebraMap (S ⊗[R] S) (Localization.AtPrime Q) x :=
    DFunLike.congr_fun hψφ x
  calc
    z * algebraMap (S ⊗[R] S) (Localization.AtPrime Q) q
      = ψ (φ x) := hzq.trans hψφx.symm
    _ = ψ (φ x) * ψ w_P := by rw [← map_mul, ← hxw]
    _ = (z * ψ w_P) * algebraMap (S ⊗[R] S) (Localization.AtPrime Q) q := by
      rw [hψφx, ← hzq, mul_right_comm]

/-- Weak étaleness descends along faithfully flat ring homomorphisms. -/
theorem codescendsAlong_faithfullyFlat : CodescendsAlong.{u} WeaklyEtale FaithfullyFlat := by
  refine .mk _ respectsIso fun R S T _ _ _ _ _ h h' ↦ ?_
  rw [weaklyEtale_algebraMap] at h' ⊢
  rw [faithfullyFlat_algebraMap_iff] at h
  exact Algebra.WeaklyEtale.of_weaklyEtale_tensorProduct_of_faithfullyFlat S

end WeaklyEtale

/-! ### Section 5: Explicit `[Nontrivial]` witnesses separating the morphism classes -/

section Witnesses

/-- **Witness (a)**: `ℤ →+* ℚ` is weakly étale (localization at `ℤ⁰`). -/
theorem weaklyEtale_algebraMap_int_rat : (algebraMap ℤ ℚ).WeaklyEtale :=
  weaklyEtale_algebraMap.mpr (Algebra.WeaklyEtale.of_isLocalization (nonZeroDivisors ℤ))

/-- `ℤ →+* ℚ` is not unramified because `ℚ` is not a finitely generated `ℤ`-algebra. -/
theorem not_unramified_algebraMap_int_rat : ¬ (algebraMap ℤ ℚ).Unramified := by
  intro hunr
  obtain ⟨s, hs⟩ := (unramified_algebraMap.mp hunr).finiteType.out
  let D : ℕ := ∏ x ∈ s, x.den
  have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ x.pos
  have hspan : ∀ q ∈ Algebra.adjoin ℤ (s : Set ℚ), ∃ k : ℕ, ∃ a : ℤ, q * (D : ℚ) ^ k = a := by
    intro q hq
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
    · intro x hx
      refine ⟨1, x.num * ∏ y ∈ s.erase x, (y.den : ℤ), ?_⟩
      have hprod : (D : ℚ) = (x.den : ℚ) * ∏ y ∈ s.erase x, (y.den : ℚ) := by
        exact_mod_cast (Finset.mul_prod_erase s (·.den) hx).symm
      rw [pow_one, hprod, ← mul_assoc, Rat.mul_den_eq_num]
      push_cast; ring
    · exact fun r ↦ ⟨0, r, by simp⟩
    · rintro q₁ q₂ - - ⟨k₁, a₁, h₁⟩ ⟨k₂, a₂, h₂⟩
      refine ⟨k₁ + k₂, a₁ * (D : ℤ) ^ k₂ + a₂ * (D : ℤ) ^ k₁, ?_⟩
      push_cast
      calc
        (q₁ + q₂) * (D : ℚ) ^ (k₁ + k₂)
          = q₁ * (D : ℚ) ^ k₁ * (D : ℚ) ^ k₂ + q₂ * (D : ℚ) ^ k₂ * (D : ℚ) ^ k₁ := by
            rw [pow_add]; ring
        _ = (a₁ : ℚ) * (D : ℚ) ^ k₂ + (a₂ : ℚ) * (D : ℚ) ^ k₁ := by rw [h₁, h₂]
    · rintro q₁ q₂ - - ⟨k₁, a₁, h₁⟩ ⟨k₂, a₂, h₂⟩
      refine ⟨k₁ + k₂, a₁ * a₂, ?_⟩
      push_cast
      calc
        q₁ * q₂ * (D : ℚ) ^ (k₁ + k₂) = (q₁ * (D : ℚ) ^ k₁) * (q₂ * (D : ℚ) ^ k₂) := by
          rw [pow_add]; ring
        _ = (a₁ : ℚ) * (a₂ : ℚ) := by rw [h₁, h₂]
  obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (D + 1)
  obtain ⟨k, a, hka⟩ := hspan (p : ℚ)⁻¹ (hs ▸ Algebra.mem_top)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow_q : (D : ℚ) ^ k = (a : ℚ) * (p : ℚ) := by
    calc
      (D : ℚ) ^ k = (p : ℚ) * ((p : ℚ)⁻¹ * (D : ℚ) ^ k) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
      _ = (a : ℚ) * (p : ℚ) := by rw [hka, mul_comm]
  have hpow_z : (D : ℤ) ^ k = a * (p : ℤ) := by exact_mod_cast hpow_q
  have hdvd_pow : p ∣ D ^ k := Int.natCast_dvd_natCast.mp ⟨a, by push_cast; rw [mul_comm, hpow_z]⟩
  exact Nat.not_dvd_of_pos_of_lt hD_pos (by omega) (hp.dvd_of_dvd_pow hdvd_pow)

/-- `ℤ →+* ℚ` is not étale. -/
theorem not_etale_algebraMap_int_rat : ¬ (algebraMap ℤ ℚ).Etale :=
  fun h ↦ not_unramified_algebraMap_int_rat h.unramified

/-- **Witness (b)**: `ℤ →+* ℤ / (2)` is unramified (surjective). -/
theorem unramified_quotient_mk_int_two :
    (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})).Unramified :=
  Unramified.of_surjective Ideal.Quotient.mk_surjective

/-- `ℤ →+* ℤ / (2)` is not weakly étale because `(2) ⊆ ℤ` is not idempotent (`(4) ≠ (2)`), so
`ℤ / (2)` is not flat over `ℤ`. -/
theorem not_weaklyEtale_quotient_mk_int_two :
    ¬ (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})).WeaklyEtale := by
  intro hwe
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hpure : I.Pure := hwe.flat
  have hidem : I * I = I := Ideal.isIdempotentElem_of_pure I
  rw [Ideal.span_singleton_mul_span_singleton] at hidem
  have hmem : (2 : ℤ) ∈ Ideal.span {(2 * 2 : ℤ)} := hidem ▸ Ideal.mem_span_singleton_self (2 : ℤ)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  omega

/-- **Witness (c)**: `ℚ →+* ℚ[X]` is smooth. -/
theorem smooth_algebraMap_rat_polynomial : (algebraMap ℚ (Polynomial ℚ)).Smooth := by
  have h : Algebra.IsStandardSmooth ℚ (Polynomial ℚ) :=
    .of_algEquiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1))
  exact (isStandardSmooth_algebraMap.mpr h).smooth

/-- `ℚ →+* ℚ[X]` is not formally unramified because `Ω[ℚ[X]⁄ℚ] ≠ 0` (`d/dX (X) = 1 ≠ 0`). -/
theorem not_formallyUnramified_algebraMap_rat_polynomial :
    ¬ (algebraMap ℚ (Polynomial ℚ)).FormallyUnramified := by
  intro hfu
  have : Algebra.FormallyUnramified ℚ (Polynomial ℚ) := formallyUnramified_algebraMap.mp hfu
  let δ : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ) :=
    { toLinearMap := Polynomial.derivative
      map_one_eq_zero' := Polynomial.derivative_one
      leibniz' := fun a b ↦ by simp [Polynomial.derivative_mul, smul_eq_mul]; ring }
  have hcomp := DFunLike.congr_fun δ.liftKaehlerDifferential_comp Polynomial.X
  have hDX : KaehlerDifferential.D ℚ (Polynomial ℚ) Polynomial.X = 0 := Subsingleton.elim _ _
  simp [δ, hDX] at hcomp

/-- `ℚ →+* ℚ[X]` is not weakly étale. -/
theorem not_weaklyEtale_algebraMap_rat_polynomial :
    ¬ (algebraMap ℚ (Polynomial ℚ)).WeaklyEtale :=
  fun h ↦ not_formallyUnramified_algebraMap_rat_polynomial h.formallyUnramified

/-- **Witness (d)**: `RingHom.fst ℤ ℤ : ℤ × ℤ →+* ℤ` is étale (localization away from `(1, 0)`). -/
theorem etale_fst_int : (RingHom.fst ℤ ℤ).Etale := by
  algebraize [RingHom.fst ℤ ℤ]
  exact inferInstanceAs (Algebra.Etale (ℤ × ℤ) ℤ)

/-- `RingHom.fst ℤ ℤ : ℤ × ℤ →+* ℤ` is unramified. -/
theorem unramified_fst_int : (RingHom.fst ℤ ℤ).Unramified := etale_fst_int.unramified

/-- `RingHom.fst ℤ ℤ : ℤ × ℤ →+* ℤ` is weakly étale. -/
theorem weaklyEtale_fst_int : (RingHom.fst ℤ ℤ).WeaklyEtale := etale_fst_int.weaklyEtale

end Witnesses

end RingHom
