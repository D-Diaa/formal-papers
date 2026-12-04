module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Frobenius.Twist
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Frobenius.Finite
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Frobenius Covers of Schemes and Kollár's Purely Inseparable Factorization

This module develops Frobenius covers (finite universal homeomorphisms) of schemes, bridges them to
`TauCeti`'s universal homeomorphisms, absolute/relative Frobenius morphisms, and normal schemes,
and proves Kollár's purely inseparable factorization theorem at the algebraic and scheme levels:

1. **Finite universal homeomorphisms (`AlgebraicGeometry.IsFrobCover`)**: defines `IsFrobCover`,
   bridges to `TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism`, proves equivalences via
   locally-of-finite-type universal homeomorphisms, Zariski's Main Theorem (`IsProper` and
   `LocallyQuasiFinite`), and radiciality (`tfae_isFrobCover`), and establishes permanence under
   composition, pullbacks, Zariski target covers, and postcomposition (`@UniversallyInjective` and
   `@IsFrobCover`).
2. **Frobenius bridges**: shows `X.frobenius`, `X.iterateFrobenius` (over a perfect base ring),
   `π.relativeFrobenius`, `π.iterateRelativeFrobenius` (for locally-of-finite-type `π`), and
   `Spec.map` of `iterateFrobenius` on perfect rings and `Polynomial R` are Frobenius covers.
3. **Kollár's purely inseparable factorization**: defines `Subalgebra.ofIterateFrobeniusMemRange`
   and `RingHom.frobeniusFactor` at `[CommSemiring]` and `[ExpChar A q]` generality, proves
   `IsIntegrallyClosed.exists_frobeniusFactor_of_isPurelyInseparable`, and deduces unique
   iterated-Frobenius factorizations for affine `IsFrobCover`s of normal integral schemes
   (`[IsIntegrallyClosed A]` and `[TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of A))]`),
   connecting to `(Spec (.of B)).iterateFrobenius` in prime characteristic `p`.
4. **Nontrivial witnesses**: positive non-identity, non-isomorphism `IsFrobCover` on
   `Spec (.of (Polynomial (ZMod p)))`, and `[Nontrivial]` negative witnesses
   `Spec (R[X]) ⟶ Spec R`, `Spec (K × K) ⟶ Spec K`, and `Spec R ⟶ Spec (R × R)`.

## Main declarations

* `AlgebraicGeometry.IsFrobCover`, `AlgebraicGeometry.isFrobCover_iff`,
  `AlgebraicGeometry.isFrobCover_eq`, `AlgebraicGeometry.IsFrobCover.isUniversalHomeomorphism`,
  `AlgebraicGeometry.isFrobCover_iff_isFinite_and_isUniversalHomeomorphism`,
  `AlgebraicGeometry.isFrobCover_iff_locallyOfFiniteType_and_isUniversalHomeomorphism`,
  `AlgebraicGeometry.isFrobCover_iff_isProper_locallyQuasiFinite_surjective_universallyInjective`,
  `AlgebraicGeometry.tfae_isFrobCover`
* `AlgebraicGeometry.Scheme.isFrobCover_frobenius`,
  `AlgebraicGeometry.Scheme.isFrobCover_iterateFrobenius`,
  `AlgebraicGeometry.Scheme.Hom.isFrobCover_relativeFrobenius`,
  `AlgebraicGeometry.Scheme.Hom.isFrobCover_iterateRelativeFrobenius`,
  `AlgebraicGeometry.instIsFrobCoverSpecMapIterateFrobeniusPolynomial`
* `Subalgebra.ofIterateFrobeniusMemRange`, `RingHom.frobeniusFactor`,
  `IsIntegrallyClosed.exists_frobeniusFactor_of_isPurelyInseparable`,
  `AlgebraicGeometry.IsFrobCover.exists_SpecMap_frobeniusFactor_of_isIntegrallyClosed`,
  `AlgebraicGeometry.IsFrobCover.exists_SpecMap_frobeniusFactor_of_isNormalScheme`,
  `AlgebraicGeometry.IsFrobCover.exists_iterateFrobenius_factor_of_isNormalScheme`
* `AlgebraicGeometry.isFrobCover_SpecMap_iterateFrobenius_polynomial_zmod`,
  `AlgebraicGeometry.SpecMap_iterateFrobenius_polynomial_zmod_ne_id`,
  `AlgebraicGeometry.not_isFrobCover_SpecMap_polynomial_C`,
  `AlgebraicGeometry.not_isFrobCover_SpecMap_algebraMap_prod`
-/

@[expose] public section

section FrobCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty TopologicalSpace
  TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y Z S : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` is a **Frobenius cover** (or finite universal homeomorphism)
if it is finite, surjective, and universally injective (radicial). -/
class IsFrobCover (f : X ⟶ Y) : Prop extends IsFinite f, Surjective f, UniversallyInjective f

/-- A morphism of schemes `f` is a Frobenius cover iff it is finite, surjective, and universally
injective. -/
@[grind =]
theorem isFrobCover_iff (f : X ⟶ Y) :
    IsFrobCover f ↔ IsFinite f ∧ Surjective f ∧ UniversallyInjective f :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨_, _, _⟩ ↦ ⟨⟩⟩

/-- As a `MorphismProperty` on `Scheme`, `IsFrobCover` is `@IsFinite ⊓ (@Surjective ⊓
@UniversallyInjective)`. -/
theorem isFrobCover_eq :
    @IsFrobCover.{u} = (@IsFinite.{u} ⊓ (@Surjective.{u} ⊓ @UniversallyInjective.{u}) :
      MorphismProperty Scheme.{u}) := by ext X Y f; exact isFrobCover_iff f

namespace IsFrobCover

/-- Every Frobenius cover of schemes is a universal homeomorphism. -/
instance isUniversalHomeomorphism (f : X ⟶ Y) [IsFrobCover f] :
    IsUniversalHomeomorphism f :=
  (isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective f).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every Frobenius cover of schemes induces a homeomorphism on underlying topological spaces. -/
theorem isHomeomorph (f : X ⟶ Y) [IsFrobCover f] : IsHomeomorph f :=
  IsUniversalHomeomorphism.isHomeomorph f

end IsFrobCover

/-- A morphism of schemes is a Frobenius cover iff it is finite and a universal homeomorphism. -/
theorem isFrobCover_iff_isFinite_and_isUniversalHomeomorphism (f : X ⟶ Y) :
    IsFrobCover f ↔ IsFinite f ∧ IsUniversalHomeomorphism f :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- A morphism of schemes is a Frobenius cover iff it is finite and universally a homeomorphism. -/
theorem isFrobCover_iff_isFinite_and_universally_isHomeomorph (f : X ⟶ Y) :
    IsFrobCover f ↔ IsFinite f ∧ universally (topologically IsHomeomorph) f := by
  rw [isFrobCover_iff_isFinite_and_isUniversalHomeomorphism, isUniversalHomeomorphism_iff]

/-- Since every universal homeomorphism is integral, `f` is a Frobenius cover iff it is locally of
finite type and a universal homeomorphism. -/
theorem isFrobCover_iff_locallyOfFiniteType_and_isUniversalHomeomorphism (f : X ⟶ Y) :
    IsFrobCover f ↔ LocallyOfFiniteType f ∧ IsUniversalHomeomorphism f := by
  rw [isFrobCover_iff_isFinite_and_isUniversalHomeomorphism,
    IsFinite.iff_isIntegralHom_and_locallyOfFiniteType]
  exact ⟨fun ⟨⟨_, hft⟩, huh⟩ ↦ ⟨hft, huh⟩, fun ⟨hft, huh⟩ ↦ ⟨⟨inferInstance, hft⟩, huh⟩⟩

/-- Any universal homeomorphism locally of finite type is a Frobenius cover. -/
theorem IsFrobCover.of_locallyOfFiniteType_of_isUniversalHomeomorphism (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsUniversalHomeomorphism f] : IsFrobCover f :=
  (isFrobCover_iff_locallyOfFiniteType_and_isUniversalHomeomorphism f).mpr
    ⟨inferInstance, inferInstance⟩

/-- By Zariski's Main Theorem, `f` is a Frobenius cover iff it is proper, locally quasi-finite,
surjective, and universally injective. -/
theorem isFrobCover_iff_isProper_locallyQuasiFinite_surjective_universallyInjective (f : X ⟶ Y) :
    IsFrobCover f ↔ IsProper f ∧ LocallyQuasiFinite f ∧ Surjective f ∧ UniversallyInjective f := by
  rw [isFrobCover_iff, IsFinite.iff_isProper_and_locallyQuasiFinite, and_assoc]

/-- Because universal injectivity and local finite type imply local quasi-finiteness, `f` is a
Frobenius cover iff it is proper, surjective, and universally injective. -/
theorem isFrobCover_iff_isProper_surjective_universallyInjective (f : X ⟶ Y) :
    IsFrobCover f ↔ IsProper f ∧ Surjective f ∧ UniversallyInjective f := by
  rw [isFrobCover_iff_isProper_locallyQuasiFinite_surjective_universallyInjective]
  exact ⟨fun ⟨hp, _, hs, hu⟩ ↦ ⟨hp, hs, hu⟩, fun ⟨hp, hs, hu⟩ ↦ ⟨hp, inferInstance, hs, hu⟩⟩

/-- A morphism of schemes is a Frobenius cover iff it is finite, bijective on points, and induces
purely inseparable extensions on all residue fields. -/
theorem isFrobCover_iff_isFinite_and_radicial (f : X ⟶ Y) :
    IsFrobCover f ↔
      IsFinite f ∧ Function.Bijective f ∧ ∀ x, (f.residueFieldMap x).hom.IsPurelyInseparable := by
  have hrad := (tfae_universallyInjective f).out 1 3
  rw [isFrobCover_iff, surjective_iff, hrad, Function.Bijective]; tauto

/-- An affine morphism `Spec.map φ` is a Frobenius cover iff `φ.hom` is module-finite,
precomposition with `φ.hom` is injective into every field, and `PrimeSpectrum.comap` is
surjective. -/
theorem IsFrobCover.SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsFrobCover (Spec.map φ) ↔
      φ.hom.Finite ∧
        (∀ (K : Type u) [Field K], Function.Injective fun g : S →+* K ↦ g.comp φ.hom) ∧
        Function.Surjective (PrimeSpectrum.comap φ.hom) := by
  rw [isFrobCover_iff, IsFinite.SpecMap_iff, UniversallyInjective.SpecMap_iff, surjective_iff,
    funext (Spec.map_apply φ)]; tauto

/-- Equivalence of six characterizations of a Frobenius cover `f : X ⟶ Y` of schemes:
(1) `IsFrobCover f`; (2) finite, surjective, universally injective, and universally closed;
(3) finite, bijective on points, and radicial on residue fields; (4) finite universal
homeomorphism; (5) locally of finite type universal homeomorphism; (6) proper, locally
quasi-finite, surjective, and universally injective. -/
theorem tfae_isFrobCover (f : X ⟶ Y) :
    List.TFAE [
      IsFrobCover f,
      IsFinite f ∧ Surjective f ∧ UniversallyInjective f ∧ UniversallyClosed f,
      IsFinite f ∧ Function.Bijective f ∧ ∀ x, (f.residueFieldMap x).hom.IsPurelyInseparable,
      IsFinite f ∧ IsUniversalHomeomorphism f,
      LocallyOfFiniteType f ∧ IsUniversalHomeomorphism f,
      IsProper f ∧ LocallyQuasiFinite f ∧ Surjective f ∧ UniversallyInjective f ] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  tfae_have 2 → 1 := fun ⟨_, _, _, _⟩ ↦ ⟨⟩
  tfae_have 1 ↔ 3 := isFrobCover_iff_isFinite_and_radicial f
  tfae_have 1 ↔ 4 := isFrobCover_iff_isFinite_and_isUniversalHomeomorphism f
  tfae_have 1 ↔ 5 := isFrobCover_iff_locallyOfFiniteType_and_isUniversalHomeomorphism f
  tfae_have 1 ↔ 6 :=
    isFrobCover_iff_isProper_locallyQuasiFinite_surjective_universallyInjective f
  tfae_finish

namespace IsFrobCover

/-- Every isomorphism of schemes is a Frobenius cover. -/
instance (priority := 900) instOfIsIso (f : X ⟶ Y) [IsIso f] : IsFrobCover f where

/-- Frobenius covers of schemes are stable under composition. -/
instance isStableUnderComposition : IsStableUnderComposition @IsFrobCover.{u} where
  comp_mem f g hf hg := by
    let := hf; let := hg
    have := MorphismProperty.comp_mem @UniversallyInjective f g inferInstance inferInstance
    exact ⟨⟩

/-- The composite of two Frobenius covers of schemes is a Frobenius cover. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsFrobCover f] [IsFrobCover g] :
    IsFrobCover (f ≫ g) := IsStableUnderComposition.comp_mem f g ‹_› ‹_›

/-- Frobenius covers form a multiplicative morphism property on `Scheme`. -/
instance isMultiplicative : IsMultiplicative @IsFrobCover.{u} where
  id_mem _ := inferInstance

/-- The morphism property `IsFrobCover` respects isomorphisms. -/
instance respectsIso : RespectsIso @IsFrobCover.{u} :=
  respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ inferInstance

/-- The morphism property `IsFrobCover` is stable under arbitrary base change. -/
instance isStableUnderBaseChange : IsStableUnderBaseChange @IsFrobCover.{u} := by
  rw [isFrobCover_eq]
  have : IsStableUnderBaseChange (@Surjective.{u} ⊓ @UniversallyInjective.{u}) :=
    IsStableUnderBaseChange.inf
  exact IsStableUnderBaseChange.inf

/-- Base change of a Frobenius cover along any pullback square is a Frobenius cover. -/
theorem of_isPullback {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) [IsFrobCover g] : IsFrobCover fst :=
  IsStableUnderBaseChange.of_isPullback h.flip ‹_›

/-- The first pullback projection of a Frobenius cover is a Frobenius cover. -/
instance pullback_fst (f : X ⟶ S) (g : Y ⟶ S) [IsFrobCover g] :
    IsFrobCover (pullback.fst f g) := of_isPullback (IsPullback.of_hasPullback f g)

/-- The second pullback projection of a Frobenius cover is a Frobenius cover. -/
instance pullback_snd (f : X ⟶ S) (g : Y ⟶ S) [IsFrobCover f] :
    IsFrobCover (pullback.snd f g) :=
  of_isPullback (IsPullback.of_hasPullback f g).flip

/-- Being a Frobenius cover is Zariski-local at the target. -/
instance isZariskiLocalAtTarget : IsZariskiLocalAtTarget @IsFrobCover.{u} := by
  have heq : @IsFrobCover.{u} = (@LocallyOfFiniteType.{u} ⊓ @IsUniversalHomeomorphism.{u} :
      MorphismProperty Scheme.{u}) := by
    ext X Y f; exact isFrobCover_iff_locallyOfFiniteType_and_isUniversalHomeomorphism f
  rw [heq]
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget _ _
      instHasRingHomPropertyLocallyOfFiniteTypeFiniteType
  exact MorphismProperty.IsLocalAtTarget.inf (K := Scheme.zariskiPrecoverage)
    @LocallyOfFiniteType.{u} @IsUniversalHomeomorphism.{u}

/-- Restricting a Frobenius cover to an open subscheme of the target yields a Frobenius cover. -/
instance restrict (f : X ⟶ Y) (V : Y.Opens) [IsFrobCover f] : IsFrobCover (f ∣_ V) :=
  IsZariskiLocalAtTarget.restrict ‹_› V

end IsFrobCover

namespace UniversallyInjective

/-- Universal injectivity cancels under arbitrary postcomposition. -/
instance hasOfPostcompProperty_top :
    MorphismProperty.HasOfPostcompProperty @UniversallyInjective.{u} ⊤ :=
  MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    fun _ _ _ _ ↦ inferInstanceAs (UniversallyInjective _)

/-- Every universally injective morphism of schemes is separated. -/
instance isSeparated (f : X ⟶ Y) [UniversallyInjective f] : IsSeparated f :=
  isSeparated_of_injective f f.injective

end UniversallyInjective

private lemma universallyInjective_of_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [UniversallyInjective (f ≫ g)] : UniversallyInjective f :=
  MorphismProperty.of_postcomp (W' := ⊤) @UniversallyInjective f g trivial ‹_›

/-- The diagonal of `f` is a Frobenius cover iff `f` is universally injective. -/
theorem IsFrobCover.diagonal_iff (f : X ⟶ Y) :
    IsFrobCover (pullback.diagonal f) ↔ UniversallyInjective f := by
  refine ⟨fun h ↦ (UniversallyInjective.iff_diagonal f).mpr h.toSurjective, fun h ↦ ?_⟩
  let := h; have : Surjective (pullback.diagonal f) := (UniversallyInjective.iff_diagonal f).mp h
  exact ⟨⟩

/-- Universal homeomorphisms cancel on the right along universally injective morphisms. -/
instance isUniversalHomeomorphism_hasOfPostcompProperty_universallyInjective :
    MorphismProperty.HasOfPostcompProperty
      @IsUniversalHomeomorphism.{u} @UniversallyInjective.{u} where
  of_postcomp f g hg hfg := by
    let := hg; let := hfg
    have hsurj : Surjective f := ⟨fun y ↦ by
      obtain ⟨x, hx⟩ := (f ≫ g).surjective (g y); exact ⟨x, g.injective hx⟩⟩
    have := UniversallyClosed.of_comp_of_isSeparated f g
    have := universallyInjective_of_comp f g
    exact (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective f).mpr
      ⟨inferInstance, inferInstance, hsurj⟩

/-- Universal homeomorphisms satisfy postcomposition cancellation. -/
instance isUniversalHomeomorphism_hasOfPostcompProperty :
    MorphismProperty.HasOfPostcompProperty
      @IsUniversalHomeomorphism.{u} @IsUniversalHomeomorphism.{u} :=
  MorphismProperty.HasOfPostcompProperty.of_le @IsUniversalHomeomorphism @UniversallyInjective
    fun _ _ _ _ ↦ inferInstance

/-- If `f ≫ g` is a universal homeomorphism, `g` is separated, and `f` is surjective, then `f` is
a universal homeomorphism. -/
theorem isUniversalHomeomorphism_of_comp_of_isSeparated_of_surjective (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsUniversalHomeomorphism (f ≫ g)] [IsSeparated g] [Surjective f] :
    IsUniversalHomeomorphism f := by
  have := UniversallyClosed.of_comp_of_isSeparated f g; have := universallyInjective_of_comp f g
  exact (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective f).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

namespace IsFrobCover

/-- Frobenius covers cancel on the right along universally injective morphisms. -/
instance hasOfPostcompProperty_universallyInjective :
    MorphismProperty.HasOfPostcompProperty @IsFrobCover.{u} @UniversallyInjective.{u} where
  of_postcomp f g hg hfg := by
    let := hg; let := hfg
    have := MorphismProperty.of_postcomp (W' := @UniversallyInjective) @IsUniversalHomeomorphism
      f g ‹_› inferInstance
    have := IsFinite.of_comp f g; exact ⟨⟩

/-- Frobenius covers satisfy postcomposition cancellation. -/
instance hasOfPostcompProperty :
    MorphismProperty.HasOfPostcompProperty @IsFrobCover.{u} @IsFrobCover.{u} :=
  MorphismProperty.HasOfPostcompProperty.of_le @IsFrobCover @UniversallyInjective
    fun _ _ _ _ ↦ inferInstance

/-- If `f ≫ g` is a Frobenius cover and `g` is universally injective, then `f` is one too. -/
theorem of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsFrobCover (f ≫ g)]
    [UniversallyInjective g] : IsFrobCover f :=
  MorphismProperty.of_postcomp (W' := @UniversallyInjective) @IsFrobCover f g ‹_› ‹_›

/-- Postcomposing with a Frobenius cover `g` preserves and reflects being a Frobenius cover. -/
theorem comp_iff {f : X ⟶ Y} {g : Y ⟶ Z} [IsFrobCover g] :
    IsFrobCover (f ≫ g) ↔ IsFrobCover f :=
  ⟨fun _ ↦ of_comp f g, fun _ ↦ inferInstance⟩

/-- If `f ≫ g` is a Frobenius cover, `g` is separated, and `f` is surjective, then `f` is a
Frobenius cover. -/
theorem of_comp_of_isSeparated_of_surjective (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFrobCover (f ≫ g)] [IsSeparated g] [Surjective f] : IsFrobCover f :=
  have := IsFinite.of_comp f g; have := universallyInjective_of_comp f g; ⟨⟩

end IsFrobCover

end AlgebraicGeometry

end FrobCover

section IterateFrobeniusCover

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

private lemma add_pow_expChar_pow_of_algebra {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] (q n : ℕ) [hA : ExpChar A q] (x y : B) :
    (x + y) ^ q ^ n = x ^ q ^ n + y ^ q ^ n := by
  rcases hA with _ | hp
  · simp
  · have : Fact q.Prime := ⟨hp⟩
    have hqB : (q : B) = 0 := by rw [← map_natCast (algebraMap A B), CharP.cast_eq_zero, map_zero]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih, ← TauCeti.powRingHom_apply hqB, map_add,
        TauCeti.powRingHom_apply, TauCeti.powRingHom_apply, ← pow_mul, ← pow_mul, ← pow_succ]

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-- Over a perfect ring `R` of characteristic `p`, `X.frobenius p hX` is a Frobenius cover for any
scheme `X` locally of finite type over `Spec (.of R)`. -/
theorem isFrobCover_frobenius {R : Type u} [CommRing R] [ExpChar R p] [PerfectRing R p]
    (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] (hX : (p : Γ(X, ⊤)) = 0) :
    IsFrobCover (X.frobenius p hX) :=
  have := X.isFinite_frobenius f hX
  (isFrobCover_iff_isFinite_and_isUniversalHomeomorphism _).mpr ⟨inferInstance, inferInstance⟩

/-- Over a perfect ring `R` of characteristic `p`, `X.iterateFrobenius p hX r` is a Frobenius cover
for any scheme `X` locally of finite type over `Spec (.of R)`. -/
theorem isFrobCover_iterateFrobenius {R : Type u} [CommRing R] [ExpChar R p] [PerfectRing R p]
    (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] (hX : (p : Γ(X, ⊤)) = 0) (r : ℕ) :
    IsFrobCover (X.iterateFrobenius p hX r) := by
  induction r with
  | zero => rw [iterateFrobenius_zero]; infer_instance
  | succ r ih =>
    rw [iterateFrobenius_succ]; have := X.isFrobCover_frobenius f hX; exact IsFrobCover.comp _ _

/-- Over a perfect ring `R` of characteristic `p`, `X.iterateFrobenius p hX r` is finite for any
scheme `X` locally of finite type over `Spec (.of R)`. -/
theorem isFinite_iterateFrobenius {R : Type u} [CommRing R] [ExpChar R p] [PerfectRing R p]
    (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] (hX : (p : Γ(X, ⊤)) = 0) (r : ℕ) :
    IsFinite (X.iterateFrobenius p hX r) :=
  (X.isFrobCover_iterateFrobenius f hX r).toIsFinite

/-- Any morphism locally of finite type invertible up to an iterated absolute Frobenius is a
Frobenius cover. -/
theorem isFrobCover_of_comp_eq_iterateFrobenius {f : X ⟶ Y} [LocallyOfFiniteType f] (g : Y ⟶ X)
    (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ)
    (hfg : f ≫ g = X.iterateFrobenius p (natCast_eq_zero_of_hom f hY) n)
    (hgf : g ≫ f = Y.iterateFrobenius p hY n) : IsFrobCover f :=
  have := isUniversalHomeomorphism_of_comp_eq_iterateFrobenius g hY n hfg hgf
  IsFrobCover.of_locallyOfFiniteType_of_isUniversalHomeomorphism f

namespace Hom

/-- For `π : X ⟶ S` locally of finite type over `S` with `(p : Γ(S, ⊤)) = 0`,
`π.iterateRelativeFrobenius p hS n` is a Frobenius cover. -/
instance isFrobCover_iterateRelativeFrobenius (π : X ⟶ S) [LocallyOfFiniteType π]
    (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) : IsFrobCover (π.iterateRelativeFrobenius p hS n) := by
  have : LocallyOfFiniteType (π.iterateRelativeFrobenius p hS n ≫ Limits.pullback.snd _ _) := by
    rw [iterateRelativeFrobenius_snd]; infer_instance
  have : LocallyOfFiniteType (π.iterateRelativeFrobenius p hS n) :=
    locallyOfFiniteType_of_comp _ (Limits.pullback.snd _ _)
  exact IsFrobCover.of_locallyOfFiniteType_of_isUniversalHomeomorphism _

/-- For `π : X ⟶ S` locally of finite type over `S` with `(p : Γ(S, ⊤)) = 0`,
`π.relativeFrobenius p hS` is a Frobenius cover. -/
instance isFrobCover_relativeFrobenius (π : X ⟶ S) [LocallyOfFiniteType π]
    (hS : (p : Γ(S, ⊤)) = 0) : IsFrobCover (π.relativeFrobenius p hS) := by
  have : LocallyOfFiniteType (π.relativeFrobenius p hS ≫ Limits.pullback.snd _ _) := by
    rw [relativeFrobenius_snd]; infer_instance
  have : LocallyOfFiniteType (π.relativeFrobenius p hS) :=
    locallyOfFiniteType_of_comp _ (Limits.pullback.snd _ _)
  exact IsFrobCover.of_locallyOfFiniteType_of_isUniversalHomeomorphism _

end Hom

end AlgebraicGeometry.Scheme

/-- For a commutative semiring `R` of exponential characteristic `q`,
`PrimeSpectrum.comap (iterateFrobenius R q r)` acts as the identity on points. -/
@[simp]
theorem PrimeSpectrum.comap_iterateFrobenius_apply {R : Type*} [CommSemiring R] (q r : ℕ)
    [ExpChar R q] (x : PrimeSpectrum R) :
    PrimeSpectrum.comap (iterateFrobenius R q r) x = x := by
  ext a; rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, iterateFrobenius_def]
  exact x.isPrime.pow_mem_iff_mem (q ^ r) (expChar_pow_pos R q r)

/-- For any commutative ring `R` of exponential characteristic `q`, `iterateFrobenius R q r` is an
integral ring homomorphism. -/
theorem RingHom.isIntegral_iterateFrobenius {R : Type*} [CommRing R] (q r : ℕ) [ExpChar R q] :
    (iterateFrobenius R q r).IsIntegral := fun x ↦
  ⟨Polynomial.X ^ q ^ r - Polynomial.C x,
    Polynomial.monic_X_pow_sub_C x (expChar_pow_pos R q r).ne', by simp [iterateFrobenius_def]⟩

/-- Over a perfect commutative ring `R` of exponential characteristic `q`,
`iterateFrobenius (Polynomial R) q r` is a finite ring homomorphism. -/
theorem RingHom.finite_iterateFrobenius_polynomial {R : Type*} [CommRing R] (q r : ℕ)
    [ExpChar R q] [PerfectRing R q] : (iterateFrobenius (Polynomial R) q r).Finite := by
  have hint := RingHom.isIntegral_iterateFrobenius (R := Polynomial R) q r
  have hcomp : ((iterateFrobenius (Polynomial R) q r).comp
      (Polynomial.C.comp ((iterateFrobeniusEquiv R q r).symm : R →+* R))).FiniteType := by
    have heq : (iterateFrobenius (Polynomial R) q r).comp
        (Polynomial.C.comp ((iterateFrobeniusEquiv R q r).symm : R →+* R)) = Polynomial.C :=
      RingHom.ext fun a ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def, ← Polynomial.C_pow]
        congr 1; exact (iterateFrobeniusEquiv R q r).apply_symm_apply a
    rw [heq]; exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact hint.to_finite (RingHom.FiniteType.of_comp_finiteType hcomp)

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R] (q r : ℕ) [ExpChar R q]

/-- For a commutative ring `R` of exponential characteristic `q`, `Spec.map` of
`iterateFrobenius R q r` acts as the identity on points of `Spec (.of R)`. -/
@[simp]
theorem SpecMap_iterateFrobenius_apply (x : Spec (.of R)) :
    Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius R q r)) x = x :=
  PrimeSpectrum.comap_iterateFrobenius_apply q r x

/-- For any commutative ring `R` of exponential characteristic `q`, `Spec.map` of
`iterateFrobenius R q r` is a universal homeomorphism. -/
instance instIsUniversalHomeomorphismSpecMapIterateFrobenius :
    IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius R q r))) := by
  refine (IsUniversalHomeomorphism.SpecMap_iff _).mpr
    ⟨RingHom.isIntegral_iterateFrobenius q r, fun K _ g₁ g₂ hg ↦ ?_,
      fun x ↦ ⟨x, PrimeSpectrum.comap_iterateFrobenius_apply q r x⟩⟩
  ext x; let _ : Algebra R K := g₁.hom.toAlgebra
  have hpow : g₁.hom x ^ q ^ r = g₂.hom x ^ q ^ r := by
    have hhom := congrArg CommRingCat.Hom.hom hg
    simpa [RingHom.comp_apply, _root_.iterateFrobenius_def, ← map_pow] using congr($hhom x)
  have hsub : (g₁.hom x - g₂.hom x) ^ q ^ r = 0 := by
    have hadd := add_pow_expChar_pow_of_algebra (A := R) q r (g₁.hom x - g₂.hom x) (g₂.hom x)
    rw [sub_add_cancel, hpow] at hadd; exact add_eq_right.mp hadd.symm
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

/-- Whenever `iterateFrobenius R q r` is finite, `Spec.map` of it is a Frobenius cover. -/
theorem isFrobCover_SpecMap_iterateFrobenius (hfin : (_root_.iterateFrobenius R q r).Finite) :
    IsFrobCover (Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius R q r))) :=
  have := (IsFinite.SpecMap_iff (CommRingCat.ofHom (_root_.iterateFrobenius R q r))).mpr hfin; ⟨⟩

/-- Over a perfect ring `R` of exponential characteristic `q`, `Spec.map` of
`iterateFrobenius R q r` is a Frobenius cover. -/
instance instIsFrobCoverSpecMapIterateFrobeniusOfPerfectRing [PerfectRing R q] :
    IsFrobCover (Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius R q r))) :=
  isFrobCover_SpecMap_iterateFrobenius R q r
    (RingHom.Finite.of_surjective _ (bijective_iterateFrobenius R q r).surjective)

/-- Over a perfect ring `R` of exponential characteristic `q`, `Spec.map` of
`iterateFrobenius (Polynomial R) q r` is a Frobenius cover. -/
instance instIsFrobCoverSpecMapIterateFrobeniusPolynomial [PerfectRing R q] :
    IsFrobCover (Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius (Polynomial R) q r))) :=
  isFrobCover_SpecMap_iterateFrobenius (Polynomial R) q r
    (RingHom.finite_iterateFrobenius_polynomial q r)

end AlgebraicGeometry

end IterateFrobeniusCover

section KollarFactorization

open CategoryTheory TauCeti.AlgebraicGeometry

private lemma RingHom.pow_expChar_pow_mem_range_of_le {A B : Type*} [CommSemiring A]
    [CommSemiring B] (f : A →+* B) (q : ℕ) {b : B} {k n : ℕ} (hkn : k ≤ n)
    (hb : b ^ q ^ k ∈ Set.range f) : b ^ q ^ n ∈ Set.range f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn; obtain ⟨a, ha⟩ := hb
  exact ⟨a ^ q ^ d, by rw [map_pow, ha, ← pow_mul, ← pow_add]⟩

private lemma RingHom.exists_uniform_pow_expChar_pow_mem_range_finset {A B : Type*}
    [CommSemiring A] [CommSemiring B] (f : A →+* B) (q : ℕ) (s : Finset B)
    (hs : ∀ x ∈ s, ∃ k : ℕ, x ^ q ^ k ∈ Set.range f) :
    ∃ n : ℕ, ∀ x ∈ s, x ^ q ^ n ∈ Set.range f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨k, hk⟩ := hs a (Finset.mem_insert_self a s)
    obtain ⟨m, hm⟩ := ih (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
    refine ⟨max k m, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact f.pow_expChar_pow_mem_range_of_le q (le_max_left k m) hk
    · exact f.pow_expChar_pow_mem_range_of_le q (le_max_right k m) (hm x hxs)

section SubalgebraRoot

variable (A B : Type*) [CommSemiring A] [CommSemiring B] [Algebra A B] (q n : ℕ) [ExpChar A q]

/-- For a commutative `A`-algebra `B` where `A` has exponential characteristic `q`, the elements
`b : B` whose `q ^ n`-th power lies in `Set.range (algebraMap A B)` form an `A`-subalgebra. -/
def Subalgebra.ofIterateFrobeniusMemRange : Subalgebra A B where
  carrier := {b : B | b ^ q ^ n ∈ Set.range (algebraMap A B)}
  mul_mem' := by rintro x y ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a * b, by rw [map_mul, ha, hb, mul_pow]⟩
  one_mem' := ⟨1, by rw [map_one, one_pow]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, add_pow_expChar_pow_of_algebra (A := A) q n]⟩
  zero_mem' := ⟨0, by rw [map_zero, zero_pow (expChar_pow_pos A q n).ne']⟩
  algebraMap_mem' a := ⟨a ^ q ^ n, map_pow (algebraMap A B) a (q ^ n)⟩

/-- Definitional unfolding of the underlying carrier set of
`Subalgebra.ofIterateFrobeniusMemRange A B q n`. -/
theorem Subalgebra.ofIterateFrobeniusMemRange_def :
    (Subalgebra.ofIterateFrobeniusMemRange A B q n : Set B) =
      {b : B | b ^ q ^ n ∈ Set.range (algebraMap A B)} := rfl

end SubalgebraRoot

/-- An element `b : B` belongs to `Subalgebra.ofIterateFrobeniusMemRange A B q n` iff `b ^ q ^ n`
lies in `Set.range (algebraMap A B)`. -/
@[simp, grind =]
theorem Subalgebra.mem_ofIterateFrobeniusMemRange {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] (q n : ℕ) [ExpChar A q] {b : B} :
    b ∈ Subalgebra.ofIterateFrobeniusMemRange A B q n ↔
      b ^ q ^ n ∈ Set.range (algebraMap A B) := Iff.rfl

/-- At exponent `0`, `Subalgebra.ofIterateFrobeniusMemRange A B q 0` is the bottom `A`-subalgebra
`⊥`. -/
@[simp]
theorem Subalgebra.ofIterateFrobeniusMemRange_zero (A B : Type*) [CommSemiring A] [CommSemiring B]
    [Algebra A B] (q : ℕ) [ExpChar A q] :
    Subalgebra.ofIterateFrobeniusMemRange A B q 0 = ⊥ := by ext b; simp [Algebra.mem_bot]

/-- The Frobenius-root subalgebras form an ascending filtration in `n`. -/
theorem Subalgebra.ofIterateFrobeniusMemRange_mono {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] (q : ℕ) [ExpChar A q] {m n : ℕ} (hmn : m ≤ n) :
    Subalgebra.ofIterateFrobeniusMemRange A B q m ≤
      Subalgebra.ofIterateFrobeniusMemRange A B q n :=
  fun _ hb ↦ (algebraMap A B).pow_expChar_pow_mem_range_of_le q hmn hb

/-- If `f : A →+* B` is of finite type with `A` of exponential characteristic `q` and every
`b : B` has some `b ^ q ^ k` in `Set.range f`, then a single `n : ℕ` works uniformly for `B`. -/
theorem RingHom.exists_uniform_pow_expChar_pow_mem_range_of_finiteType {A B : Type*} [CommRing A]
    [CommRing B] {f : A →+* B} (hf : f.FiniteType) (q : ℕ) [ExpChar A q]
    (hpow : ∀ b : B, ∃ k : ℕ, b ^ q ^ k ∈ Set.range f) :
    ∃ n : ℕ, ∀ b : B, b ^ q ^ n ∈ Set.range f := by
  algebraize [f]; obtain ⟨s, hs⟩ := hf.out
  obtain ⟨n, hn⟩ := f.exists_uniform_pow_expChar_pow_mem_range_finset q s (fun x _ ↦ hpow x)
  refine ⟨n, fun b ↦ ?_⟩
  have hle : (⊤ : Subalgebra A B) ≤ Subalgebra.ofIterateFrobeniusMemRange A B q n := by
    rw [← hs, Algebra.adjoin_le_iff]; exact fun x hx ↦ hn x hx
  exact hle Algebra.mem_top

section FrobeniusFactor

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B) (hf : Function.Injective f)
  (q n : ℕ) [ExpChar A q] (h : ∀ b : B, b ^ q ^ n ∈ Set.range f)

/-- Given an injective `f : A →+* B` with `A` of exponential characteristic `q` and
`b ^ q ^ n ∈ Set.range f` for all `b : B`, `RingHom.frobeniusFactor` is the induced homomorphism
`g : B →+* A` satisfying `f (g b) = b ^ q ^ n`. -/
noncomputable def RingHom.frobeniusFactor : B →+* A :=
  have : ExpChar B q := expChar_of_injective_ringHom hf q
  ((RingEquiv.ofBijective f.rangeSRestrict
    ⟨fun _ _ hxy ↦ hf (Subtype.ext_iff.mp hxy), f.rangeSRestrict_surjective⟩).symm :
      f.rangeS →+* A).comp ((iterateFrobenius B q n).codRestrict f.rangeS h)

/-- Definitional unfolding of `RingHom.frobeniusFactor`. -/
theorem RingHom.frobeniusFactor_def :
    f.frobeniusFactor hf q n h =
      have : ExpChar B q := expChar_of_injective_ringHom hf q
      ((RingEquiv.ofBijective f.rangeSRestrict
        ⟨fun _ _ hxy ↦ hf (Subtype.ext_iff.mp hxy), f.rangeSRestrict_surjective⟩).symm :
          f.rangeS →+* A).comp ((iterateFrobenius B q n).codRestrict f.rangeS h) := rfl

/-- Applying `f` after `f.frobeniusFactor hf q n h` evaluates to the `q ^ n`-th power map on `B`. -/
@[simp, grind =]
theorem RingHom.apply_frobeniusFactor (b : B) :
    f (f.frobeniusFactor hf q n h b) = b ^ q ^ n := by
  let _ : ExpChar B q := expChar_of_injective_ringHom hf q
  let e := RingEquiv.ofBijective f.rangeSRestrict
    ⟨fun _ _ hxy ↦ hf (Subtype.ext_iff.mp hxy), f.rangeSRestrict_surjective⟩
  exact congrArg Subtype.val
    (e.apply_symm_apply ((iterateFrobenius B q n).codRestrict f.rangeS h b))

/-- Applying `f.frobeniusFactor hf q n h` after `f` evaluates to the `q ^ n`-th power map on `A`. -/
@[simp, grind =]
theorem RingHom.frobeniusFactor_apply_apply (a : A) :
    f.frobeniusFactor hf q n h (f a) = a ^ q ^ n :=
  hf (by rw [f.apply_frobeniusFactor, map_pow])

/-- Precomposing `f.frobeniusFactor` with `f` recovers `iterateFrobenius A q n`. -/
theorem RingHom.frobeniusFactor_comp :
    (f.frobeniusFactor hf q n h).comp f = iterateFrobenius A q n :=
  RingHom.ext fun a ↦ f.frobeniusFactor_apply_apply hf q n h a

/-- Postcomposing `f.frobeniusFactor` with `f` recovers `iterateFrobenius B q n`. -/
theorem RingHom.comp_frobeniusFactor [ExpChar B q] :
    f.comp (f.frobeniusFactor hf q n h) = iterateFrobenius B q n :=
  RingHom.ext fun b ↦ f.apply_frobeniusFactor hf q n h b

end FrobeniusFactor

/-- If `f : A →+* B` is injective and `b ^ q ^ n ∈ Set.range f` for all `b : B`, there is a unique
`g : B →+* A` factoring `iterateFrobenius B q n` and `iterateFrobenius A q n`. -/
theorem RingHom.existsUnique_frobeniusFactor_of_forall_pow_mem {A B : Type*} [CommSemiring A]
    [CommSemiring B] (f : A →+* B) (hf : Function.Injective f) (q n : ℕ) [ExpChar A q]
    [ExpChar B q] (h : ∀ b : B, b ^ q ^ n ∈ Set.range f) :
    ∃! g : B →+* A, f.comp g = iterateFrobenius B q n ∧ g.comp f = iterateFrobenius A q n := by
  refine ⟨f.frobeniusFactor hf q n h,
    ⟨f.comp_frobeniusFactor hf q n h, f.frobeniusFactor_comp hf q n h⟩, ?_⟩
  rintro g ⟨hg, _⟩; ext b; apply hf
  rw [f.apply_frobeniusFactor, ← RingHom.comp_apply, hg, iterateFrobenius_def]

/-- If `f : A →+* B` is an injective finite-type ring homomorphism and every `b : B` has some
`q ^ k`-th power in `Set.range f`, there exist `n : ℕ` and a unique `g : B →+* A` factoring the
`n`-th iterated Frobenius on both `B` and `A`. -/
theorem RingHom.exists_frobeniusFactor_of_finiteType {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Injective f) (hft : f.FiniteType) (q : ℕ) [ExpChar A q]
    [ExpChar B q] (hpow : ∀ b : B, ∃ k : ℕ, b ^ q ^ k ∈ Set.range f) :
    ∃ n : ℕ, ∃! g : B →+* A,
      f.comp g = iterateFrobenius B q n ∧ g.comp f = iterateFrobenius A q n := by
  obtain ⟨n, hn⟩ := f.exists_uniform_pow_expChar_pow_mem_range_of_finiteType hft q hpow
  exact ⟨n, f.existsUnique_frobeniusFactor_of_forall_pow_mem hf q n hn⟩

/-- For an integral extension `A → B` of domains with fraction fields `K, L`, where `A` is
integrally closed of exponential characteristic `q` and `L / K` is purely inseparable, every
`b : B` has some `q ^ k`-th power in `Set.range (algebraMap A B)`. -/
theorem IsIntegrallyClosed.exists_pow_expChar_pow_mem_range_of_isPurelyInseparable
    {A B K L : Type*} [CommRing A] [IsIntegrallyClosed A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra B L]
    [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    (q : ℕ) [ExpChar A q] [IsPurelyInseparable K L] (b : B) :
    ∃ k : ℕ, b ^ q ^ k ∈ Set.range (algebraMap A B) := by
  have : ExpChar K q := expChar_of_injective_algebraMap (IsFractionRing.injective A K) q
  obtain ⟨k, y, hy⟩ := IsPurelyInseparable.pow_mem K q (algebraMap B L b); rw [← map_pow] at hy
  have hintL : IsIntegral A (algebraMap K L y) := by
    rw [hy, ← IsScalarTower.toAlgHom_apply A B L]
    exact IsIntegral.map (IsScalarTower.toAlgHom A B L) (Algebra.IsIntegral.isIntegral (b ^ q ^ k))
  have hintK : IsIntegral A y :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).mp hintL
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hintK
  refine ⟨k, a, IsFractionRing.injective B L ?_⟩
  rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L, hy]

/-- **Kollár's purely inseparable factorization (algebraic form)**: for a module-finite extension
`A → B` of domains with `A` integrally closed of exponential characteristic `q` and purely
inseparable fraction field extension `L / K`, there exist `n : ℕ` and a unique `g : B →+* A`
satisfying `algebraMap A B (g b) = b ^ q ^ n` and
`g.comp (algebraMap A B) = iterateFrobenius A q n`. -/
theorem IsIntegrallyClosed.exists_frobeniusFactor_of_isPurelyInseparable
    {A B K L : Type*} [CommRing A] [IsIntegrallyClosed A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra B L]
    [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    (q : ℕ) [ExpChar A q] [IsPurelyInseparable K L] :
    ∃ n : ℕ, ∃! g : B →+* A,
      (∀ b : B, algebraMap A B (g b) = b ^ q ^ n) ∧
        g.comp (algebraMap A B) = iterateFrobenius A q n := by
  have hinj : Function.Injective (algebraMap A B) := fun a₁ a₂ ha ↦
    IsFractionRing.injective A K <| (algebraMap K L).injective <| by
      rw [← IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply A K L,
        IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A B L, ha]
  let _ : ExpChar B q := expChar_of_injective_ringHom hinj q
  obtain ⟨n, g, ⟨hg₁, hg₂⟩, huniq⟩ :=
    RingHom.exists_frobeniusFactor_of_finiteType hinj
      (RingHom.finiteType_algebraMap.mpr inferInstance) q
      (IsIntegrallyClosed.exists_pow_expChar_pow_mem_range_of_isPurelyInseparable
        (K := K) (L := L) q)
  refine ⟨n, g, ⟨fun b ↦ by simpa [iterateFrobenius_def] using congr($hg₁ b), hg₂⟩, ?_⟩
  rintro g' ⟨hg'₁, hg'₂⟩; exact huniq g' ⟨RingHom.ext hg'₁, hg'₂⟩

namespace AlgebraicGeometry

universe u

variable {A B : Type u} [CommRing A] [CommRing B]

/-- A ring homomorphism from an integral domain `A` with surjective `Spec.map` is injective. -/
theorem injective_of_surjective_SpecMap (f : A →+* B) [IsDomain A]
    [Surjective (Spec.map (CommRingCat.ofHom f))] : Function.Injective f := by
  rw [injective_iff_map_eq_zero]; intro a ha
  obtain ⟨P, hP⟩ := (Spec.map (CommRingCat.ofHom f)).surjective (⊥ : PrimeSpectrum A)
  let P' : PrimeSpectrum B := P
  have hmem : a ∈ (PrimeSpectrum.comap f P').asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, ha]; exact P'.asIdeal.zero_mem
  have hP' : PrimeSpectrum.comap f P' = ⊥ := hP; rw [hP'] at hmem; exact hmem

/-- Universal injectivity of `Spec.map (CommRingCat.ofHom (algebraMap A B))` implies pure
inseparability of the induced fraction field extension `L / K`. -/
theorem isPurelyInseparable_of_universallyInjective_SpecMap {K L : Type u} [Algebra A B]
    [Field K] [Algebra A K] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    IsPurelyInseparable K L := by
  have : Nonempty (L →+* AlgebraicClosure L) := ⟨algebraMap L (AlgebraicClosure L)⟩
  apply IsPurelyInseparable.of_injective_comp_algebraMap K L (AlgebraicClosure L)
  intro g₁ g₂ hg; apply IsLocalization.ringHom_ext (nonZeroDivisors B)
  have hinj := (UniversallyInjective.SpecMap_iff
    (CommRingCat.ofHom (algebraMap A B))).mp inferInstance (AlgebraicClosure L)
  apply hinj; ext a
  simpa only [RingHom.comp_apply, CommRingCat.hom_ofHom, ← IsScalarTower.algebraMap_apply A B L,
    IsScalarTower.algebraMap_apply A K L] using congr($hg (algebraMap A K a))

/-- If `A` is an integrally closed domain of exponential characteristic `q`, `B` is a domain, and
`Spec.map (CommRingCat.ofHom f)` is a Frobenius cover, there exist `n : ℕ` and a unique
`g : B →+* A` factoring the `q ^ n`-th power map. -/
theorem IsFrobCover.exists_frobeniusFactor_of_isIntegrallyClosed (f : A →+* B) (q : ℕ)
    [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [ExpChar A q]
    [IsFrobCover (Spec.map (CommRingCat.ofHom f))] :
    ∃ n : ℕ, ∃! g : B →+* A,
      (∀ b : B, f (g b) = b ^ q ^ n) ∧ g.comp f = _root_.iterateFrobenius A q n := by
  have hinj : Function.Injective f := injective_of_surjective_SpecMap f
  have hfin : f.Finite := (IsFinite.SpecMap_iff (CommRingCat.ofHom f)).mp inferInstance
  algebraize [f]; let K := FractionRing A; let L := FractionRing B
  let _ : Algebra K L := (IsLocalization.map L f
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hinj)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsScalarTower.algebraMap_apply A B L a).trans
      (IsLocalization.map_eq (T := nonZeroDivisors B)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hinj) a).symm
  have : IsPurelyInseparable K L :=
    isPurelyInseparable_of_universallyInjective_SpecMap (A := A) (B := B) (K := K) (L := L)
  exact IsIntegrallyClosed.exists_frobeniusFactor_of_isPurelyInseparable
    (A := A) (B := B) (K := K) (L := L) q

/-- Normal-scheme form of `IsFrobCover.exists_frobeniusFactor_of_isIntegrallyClosed` using
`[IsNormalScheme (Spec (.of A))]` with `[ExpChar A q]` alone. -/
theorem IsFrobCover.exists_frobeniusFactor_of_isNormalScheme (f : A →+* B) (q : ℕ)
    [IsDomain A] [IsNormalScheme (Spec (.of A))] [IsDomain B] [ExpChar A q]
    [IsFrobCover (Spec.map (CommRingCat.ofHom f))] :
    ∃ n : ℕ, ∃! g : B →+* A,
      (∀ b : B, f (g b) = b ^ q ^ n) ∧ g.comp f = _root_.iterateFrobenius A q n := by
  have : IsIntegrallyClosed A := (isNormalScheme_Spec_iff (.of A)).mp inferInstance
  exact IsFrobCover.exists_frobeniusFactor_of_isIntegrallyClosed f q

/-- Scheme-level Kollár factorization over an integrally closed domain `A` through `Spec.map` of
`iterateFrobenius` on both `Spec (.of B)` and `Spec (.of A)`. -/
theorem IsFrobCover.exists_SpecMap_frobeniusFactor_of_isIntegrallyClosed (f : A →+* B) (q : ℕ)
    [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [ExpChar A q] [ExpChar B q]
    [IsFrobCover (Spec.map (CommRingCat.ofHom f))] :
    ∃ n : ℕ, ∃! g : Spec (.of A) ⟶ Spec (.of B),
      Spec.map (CommRingCat.ofHom f) ≫ g =
        Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius B q n)) ∧
      g ≫ Spec.map (CommRingCat.ofHom f) =
        Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius A q n)) := by
  obtain ⟨n, g, ⟨hg₁, hg₂⟩, huniq⟩ :=
    IsFrobCover.exists_frobeniusFactor_of_isIntegrallyClosed f q
  refine ⟨n, Spec.map (CommRingCat.ofHom g), ?_, ?_⟩
  · dsimp only
    have hg₁' : f.comp g = _root_.iterateFrobenius B q n := RingHom.ext hg₁
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hg₁', hg₂]; exact ⟨rfl, rfl⟩
  · rintro ψ ⟨hψ₁, hψ₂⟩; obtain ⟨φ, rfl⟩ := Spec.map_surjective ψ; rw [← Spec.map_comp] at hψ₁ hψ₂
    have h₁ : ∀ b : B, f (φ.hom b) = b ^ q ^ n := fun b ↦ by
      have := congrArg CommRingCat.Hom.hom (Spec.map_injective hψ₁)
      simpa [_root_.iterateFrobenius_def] using congr($this b)
    have h₂ : φ.hom.comp f = _root_.iterateFrobenius A q n :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hψ₂)
    exact congrArg Spec.map (CommRingCat.hom_ext (huniq φ.hom ⟨h₁, h₂⟩))

/-- Scheme-level Kollár factorization over a normal affine integral scheme `Spec (.of A)`. -/
theorem IsFrobCover.exists_SpecMap_frobeniusFactor_of_isNormalScheme
    (f : CommRingCat.of A ⟶ CommRingCat.of B) (q : ℕ)
    [IsDomain A] [IsNormalScheme (Spec (.of A))] [IsDomain B]
    [ExpChar A q] [ExpChar B q] [IsFrobCover (Spec.map f)] :
    ∃ n : ℕ, ∃! g : Spec (.of A) ⟶ Spec (.of B),
      Spec.map f ≫ g = Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius B q n)) ∧
      g ≫ Spec.map f = Spec.map (CommRingCat.ofHom (_root_.iterateFrobenius A q n)) := by
  have : IsIntegrallyClosed A := (isNormalScheme_Spec_iff (.of A)).mp inferInstance
  exact IsFrobCover.exists_SpecMap_frobeniusFactor_of_isIntegrallyClosed f.hom q

/-- Characteristic-`p` scheme-level Kollár factorization via `TauCeti`'s `Scheme.iterateFrobenius`
over a normal integral scheme `Spec (.of A)` (requiring no characteristic binder on `B`). -/
theorem IsFrobCover.exists_iterateFrobenius_factor_of_isNormalScheme
    (f : CommRingCat.of A ⟶ CommRingCat.of B) (p : ℕ) [Fact p.Prime] [CharP A p]
    [IsDomain A] [IsNormalScheme (Spec (.of A))] [IsDomain B] [IsFrobCover (Spec.map f)] :
    ∃ n : ℕ, ∃! g : Spec (.of A) ⟶ Spec (.of B),
      Spec.map f ≫ g =
        (Spec (.of B)).iterateFrobenius p
          (Scheme.natCast_eq_zero_of_hom (Spec.map f) (Scheme.natCast_spec_eq_zero (.of A))) n ∧
      g ≫ Spec.map f =
        (Spec (.of A)).iterateFrobenius p (Scheme.natCast_spec_eq_zero (.of A)) n := by
  have : ExpChar A p := .prime Fact.out
  have hinj : Function.Injective f.hom := injective_of_surjective_SpecMap f.hom
  let _ : CharP B p := charP_of_injective_ringHom hinj p
  let _ : ExpChar B p := .prime Fact.out
  simpa only [Scheme.Spec_map_iterateFrobenius] using
    IsFrobCover.exists_SpecMap_frobeniusFactor_of_isNormalScheme f p

end AlgebraicGeometry

end KollarFactorization

section FrobCoverWitnesses

open CategoryTheory CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry

/-- For a prime `p`, the affine line `Spec (.of (ZMod p)[X])` is a nontrivial scheme. -/
theorem nontrivial_Spec_polynomial_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Spec (.of (Polynomial (ZMod p)))) := by
  let p₀ : PrimeSpectrum (Polynomial (ZMod p)) := ⊥
  let p₁ : PrimeSpectrum (Polynomial (ZMod p)) := PrimeSpectrum.comap (Polynomial.evalRingHom 0) ⊥
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hmem : (Polynomial.X : Polynomial (ZMod p)) ∈ p₁.asIdeal := by simp [p₁]
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (h ▸ hmem))

/-- Positive `[Nontrivial]` witness: `Spec.map` of `iterateFrobenius` on `(ZMod p)[X]` is a
Frobenius cover on `Spec (.of (ZMod p)[X])`. -/
theorem isFrobCover_SpecMap_iterateFrobenius_polynomial_zmod (p r : ℕ) [Fact p.Prime] :
    IsFrobCover (Spec.map (CommRingCat.ofHom (iterateFrobenius (Polynomial (ZMod p)) p r))) :=
  inferInstance

/-- For a prime `p` and `1 ≤ r`, `Spec.map` of `iterateFrobenius` on `(ZMod p)[X]` is not `𝟙`. -/
theorem SpecMap_iterateFrobenius_polynomial_zmod_ne_id (p : ℕ) [Fact p.Prime] {r : ℕ}
    (hr : 1 ≤ r) :
    Spec.map (CommRingCat.ofHom (iterateFrobenius (Polynomial (ZMod p)) p r)) ≠
      𝟙 (Spec (.of (Polynomial (ZMod p)))) := by
  intro h; rw [← Spec.map_id] at h
  have hhom := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hX : (Polynomial.X : Polynomial (ZMod p)) ^ p ^ r = Polynomial.X := by
    simpa [iterateFrobenius_def] using congr($hhom Polynomial.X)
  have hdeg := congrArg Polynomial.natDegree hX
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
  have : 1 < p ^ r := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).two_le; omega

/-- For a prime `p` and `1 ≤ r`, `Spec.map` of `iterateFrobenius` on `(ZMod p)[X]` is a
non-isomorphism Frobenius cover on a nontrivial scheme. -/
theorem not_isIso_SpecMap_iterateFrobenius_polynomial_zmod (p : ℕ) [Fact p.Prime] {r : ℕ}
    (hr : 1 ≤ r) :
    ¬ IsIso (Spec.map (CommRingCat.ofHom (iterateFrobenius (Polynomial (ZMod p)) p r))) := by
  intro h; rw [isIso_SpecMap_iff] at h; obtain ⟨q, hq⟩ := h.2 Polynomial.X
  have hdeg : (q ^ p ^ r).natDegree = (Polynomial.X : Polynomial (ZMod p)).natDegree := by
    simpa [CommRingCat.hom_ofHom, iterateFrobenius_def] using congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_eq_one] at hdeg
  have : 1 < p ^ r := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).two_le; omega

/-- For any commutative ring `R`, `Spec (.of R[X]) ⟶ Spec (.of R)` is surjective. -/
theorem surjective_SpecMap_polynomial_C (R : Type u) [CommRing R] :
    Surjective (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) := by
  refine ⟨fun P ↦ ?_⟩; let P' : PrimeSpectrum R := P
  refine ⟨(PrimeSpectrum.comap (Polynomial.evalRingHom 0) P' : PrimeSpectrum (Polynomial R)), ?_⟩
  change PrimeSpectrum.comap Polynomial.C (PrimeSpectrum.comap (Polynomial.evalRingHom 0) P') = P'
  ext r; simp

/-- Negative `[Nontrivial]` witness (not finite): `Spec (.of R[X]) ⟶ Spec (.of R)` is not finite
over any nontrivial commutative ring `R`. -/
theorem not_isFinite_SpecMap_polynomial_C (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsFinite (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) := by
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, ← Polynomial.algebraMap_eq,
    RingHom.finite_algebraMap]; intro hfin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := Polynomial R)
  let N := s.sup Polynomial.natDegree
  have hmem : (Polynomial.X ^ (N + 1) : Polynomial R) ∈
      Submodule.span R (s : Set (Polynomial R)) := by rw [hs]; trivial
  have hdeg : (Polynomial.X ^ (N + 1) : Polynomial R).natDegree ≤ N :=
    Submodule.span_induction (fun p hp ↦ Finset.le_sup (f := Polynomial.natDegree) hp) (by simp)
      (fun p q _ _ hp hq ↦ (Polynomial.natDegree_add_le p q).trans (max_le hp hq))
      (fun r p _ hp ↦ (Polynomial.natDegree_smul_le r p).trans hp) hmem
  rw [Polynomial.natDegree_X_pow] at hdeg; omega

/-- Negative `[Nontrivial]` witness: `Spec (.of R[X]) ⟶ Spec (.of R)` is surjective on a
nontrivial scheme but not a Frobenius cover. -/
theorem not_isFrobCover_SpecMap_polynomial_C (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsFrobCover (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) :=
  fun h ↦ not_isFinite_SpecMap_polynomial_C R h.toIsFinite

/-- Over any nontrivial commutative ring `R`, `Spec (.of (R × R))` is a nontrivial scheme. -/
theorem nontrivial_Spec_prod (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial (Spec (.of (R × R))) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R; let m' : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  let P₁ : Spec (.of (R × R)) := PrimeSpectrum.comap (RingHom.fst R R) m'
  let P₂ : Spec (.of (R × R)) := PrimeSpectrum.comap (RingHom.snd R R) m'
  refine ⟨⟨P₁, P₂, fun h ↦ ?_⟩⟩
  have hmem : ((0 : R), (1 : R)) ∈ P₁.asIdeal := by simp [P₁, PrimeSpectrum.comap_asIdeal]
  rw [h] at hmem; exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hmem isUnit_one)

/-- Over any commutative ring `K`, `Spec.map (algebraMap K (K × K))` is a finite morphism. -/
theorem isFinite_SpecMap_algebraMap_prod (K : Type u) [CommRing K] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (K × K)))) := by
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]; infer_instance

/-- Over any commutative ring `K`, `Spec.map (algebraMap K (K × K))` is surjective. -/
theorem surjective_SpecMap_algebraMap_prod (K : Type u) [CommRing K] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap K (K × K)))) := by
  refine ⟨fun P ↦ ?_⟩; let P' : PrimeSpectrum K := P
  refine ⟨(PrimeSpectrum.comap (RingHom.fst K K) P' : PrimeSpectrum (K × K)), ?_⟩
  change PrimeSpectrum.comap (algebraMap K (K × K)) (PrimeSpectrum.comap (RingHom.fst K K) P') = P'
  ext x; rfl

/-- Negative `[Nontrivial]` witness (not universally injective): over any nontrivial commutative
ring `K` (in particular any field `K`), `Spec (.of (K × K)) ⟶ Spec (.of K)` is not universally
injective. -/
theorem not_universallyInjective_SpecMap_algebraMap_prod (K : Type u) [CommRing K] [Nontrivial K] :
    ¬ UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap K (K × K)))) := by
  intro h; obtain ⟨m, hm⟩ := Ideal.exists_maximal K; let m' : PrimeSpectrum K := ⟨m, hm.isPrime⟩
  let P₁ : Spec (.of (K × K)) := PrimeSpectrum.comap (RingHom.fst K K) m'
  let P₂ : Spec (.of (K × K)) := PrimeSpectrum.comap (RingHom.snd K K) m'
  have himg : Spec.map (CommRingCat.ofHom (algebraMap K (K × K))) P₁ =
      Spec.map (CommRingCat.ofHom (algebraMap K (K × K))) P₂ := by
    change PrimeSpectrum.comap (algebraMap K (K × K)) P₁ =
      PrimeSpectrum.comap (algebraMap K (K × K)) P₂
    ext x; simp [P₁, P₂, PrimeSpectrum.comap_asIdeal]
  have heq : P₁ = P₂ := (Spec.map (CommRingCat.ofHom (algebraMap K (K × K)))).injective himg
  have hmem : ((0 : K), (1 : K)) ∈ P₁.asIdeal := by simp [P₁, PrimeSpectrum.comap_asIdeal]
  rw [heq] at hmem; exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hmem isUnit_one)

/-- Negative `[Nontrivial]` witness: over any nontrivial commutative ring `K` (in particular any
field `K`), the finite surjective morphism `Spec (.of (K × K)) ⟶ Spec (.of K)` is not a Frobenius
cover. -/
theorem not_isFrobCover_SpecMap_algebraMap_prod (K : Type u) [CommRing K] [Nontrivial K] :
    ¬ IsFrobCover (Spec.map (CommRingCat.ofHom (algebraMap K (K × K)))) :=
  fun h ↦ not_universallyInjective_SpecMap_algebraMap_prod K h.toUniversallyInjective

/-- Negative `[Nontrivial]` witness (not surjective): over any nontrivial commutative ring `R`,
`Spec (.of R) ⟶ Spec (.of (R × R))` induced by `RingHom.fst R R` is finite and universally
injective, but not surjective and hence not a Frobenius cover. -/
theorem not_isFrobCover_SpecMap_fst (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsFrobCover (Spec.map (CommRingCat.ofHom (RingHom.fst R R))) := by
  intro h; obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let P : Spec (.of (R × R)) := PrimeSpectrum.comap (RingHom.snd R R) ⟨m, hm.isPrime⟩
  obtain ⟨Q, hQ⟩ := h.surj P
  have h1 : ((1 : R), (0 : R)) ∈ P.asIdeal := by simp [P, PrimeSpectrum.comap_asIdeal]
  rw [← hQ] at h1; exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Postcomposition cancellation of `@IsFrobCover` fails along `@IsSeparated` alone: for
`R = ULift.{u} ℚ`, `Spec.map (fst) ≫ Spec.map (algebraMap) = 𝟙`, `Spec.map (algebraMap)` is
separated, yet `Spec.map (fst)` is not surjective. -/
theorem not_hasOfPostcompProperty_isFrobCover_isSeparated :
    ¬ MorphismProperty.HasOfPostcompProperty @IsFrobCover.{u} @IsSeparated.{u} := by
  intro h; let R := ULift.{u} ℚ
  let f : Spec (.of R) ⟶ Spec (.of (R × R)) := Spec.map (CommRingCat.ofHom (RingHom.fst R R))
  let g : Spec (.of (R × R)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (R × R)))
  have hfg : f ≫ g = 𝟙 (Spec (.of R)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have heq : (RingHom.fst R R).comp (algebraMap R (R × R)) = RingHom.id R := by ext x; rfl
    rw [heq, CommRingCat.ofHom_id, Spec.map_id]
  have hfrob : IsFrobCover (f ≫ g) := by rw [hfg]; infer_instance
  exact not_isFrobCover_SpecMap_fst R
    (MorphismProperty.of_postcomp (W' := @IsSeparated) @IsFrobCover f g inferInstance hfrob)

end AlgebraicGeometry

end FrobCoverWitnesses
