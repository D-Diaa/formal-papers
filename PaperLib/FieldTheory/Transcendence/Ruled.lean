module

public import PaperLib.FieldTheory.Transcendence.PurelyTranscendental
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.RatFunc.Luroth
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.IntermediateField.FieldRange
import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Ruled Field Extensions, Lüroth Descent, and Exactness of Constants

This module defines ruled field extensions (`PaperLib.Algebra.IsRuled K L`) — field extensions that
are purely transcendental over a finite intermediate extension of `K` — and develops:

- Canonical constant-field uniqueness (`E = algebraicClosure K L`), equivalence with pure
  transcendence over `algebraicClosure K L`, collapse under exactness of constants
  (`IsIntegrallyClosedIn K L`, in particular `[IsAlgClosed K]`), `AlgEquiv` invariance, and finite
  base-step / purely-transcendental upper-step tower permanence.
- Dimension-one (`Algebra.trdeg K L = 1`) characterizations via simple transcendental generation
  (`E⟮z⟯ = ⊤`) and `RatFunc E` equivalences, together with Lüroth subextension descent over finite
  constant extensions.
- Coprime power generation (`K⟮y ^ e⟯ = K⟮y⟯`) in radical extensions and exactness of constants
  (`IsIntegrallyClosedIn k K` and `algebraicClosure k K = ⊥`) in non-ruled extensions of prime
  degree `[K : L] = p` over a purely transcendental intermediate extension `L / k`.
- Arithmetic separation witness over `ℚ`: `RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))` is
  ruled over `ℚ` yet not purely transcendental over `ℚ`.

## Main declarations

- `PaperLib.Algebra.IsRuled`, `PaperLib.Algebra.isRuled_def`, `PaperLib.Algebra.isRuled_iff`:
  ruled field extension predicate and unfolding characterizations.
- `PaperLib.IntermediateField.eq_algebraicClosure_of_isAlgebraic_of_isIntegrallyClosedIn`,
  `PaperLib.IntermediateField.eq_algebraicClosure_of_isPurelyTranscendental`,
  `PaperLib.Algebra.isRuled_iff_algebraicClosure`,
  `PaperLib.Algebra.IsPurelyTranscendental.isRuled`,
  `PaperLib.Algebra.isRuled_iff_isPurelyTranscendental_of_isIntegrallyClosedIn`,
  `PaperLib.IsAlgClosed.isRuled_iff_isPurelyTranscendental`, `PaperLib.AlgEquiv.isRuled`,
  `PaperLib.Algebra.IsRuled.self`, `PaperLib.Algebra.IsRuled.of_finiteDimensional`,
  `PaperLib.MvPolynomial.instIsRuledFractionRing`, `PaperLib.RatFunc.instIsRuled`,
  `PaperLib.Algebra.IsRuled.of_finiteDimensional_tower`,
  `PaperLib.Algebra.IsRuled.trans_isPurelyTranscendental`: constant-field canonicality and
  permanence.
- `PaperLib.Algebra.isRuled_iff_exists_transcendental_adjoin_eq_top`,
  `PaperLib.Algebra.isRuled_iff_exists_algEquiv_ratFunc`,
  `PaperLib.IntermediateField.isPurelyTranscendental_of_exists_transcendental_adjoin_eq_top`,
  `PaperLib.IntermediateField.isRuled_of_exists_transcendental_adjoin_eq_top`,
  `PaperLib.IntermediateField.isRuled_of_le_of_exists_transcendental_adjoin_eq_top`,
  `PaperLib.IntermediateField.exists_transcendental_adjoin_eq_of_lt`: dimension-one
  characterizations and Lüroth subextension descent.
- `PaperLib.IntermediateField.adjoin_pow_eq_adjoin_of_coprime`,
  `PaperLib.Algebra.isIntegrallyClosedIn_of_isPurelyTranscendental_of_finrank_prime_of_not_isRuled`,
  and
`PaperLib.Algebra.algebraicClosure_eq_bot_of_isPurelyTranscendental_of_finrank_prime_of_not_isRuled`
  (with specialization
  `PaperLib.IntermediateField.isIntegrallyClosedIn_of_finrank_adjoin_X_prime_of_not_isRuled`):
  coprime power generation and prime-degree tower exactness of constants.
- `PaperLib.RatFunc.isRuled_adjoinRoot_X_sq_add_one_rat`,
  `PaperLib.RatFunc.not_isPurelyTranscendental_adjoinRoot_X_sq_add_one_rat`,
  `PaperLib.RatFunc.isRuled_and_not_isPurelyTranscendental_adjoinRoot_X_sq_add_one_rat`: separation
  witness over `ℚ`.
-/

public section

open _root_.IntermediateField _root_.Polynomial
open scoped Cardinal _root_.IntermediateField

namespace PaperLib

section RuledDefAndPermanence

/-- A field extension `L / K` is *ruled* if `L` is purely transcendental over a finite
intermediate extension `E` of `K`. -/
class Algebra.IsRuled (K L : Type*) [Field K] [Field L] [Algebra K L] : Prop where
  /-- Existence of a finite intermediate extension `E` of `K` in `L` over which `L` is purely
  transcendental. -/
  exists_finiteDimensional_isPurelyTranscendental :
    ∃ E : _root_.IntermediateField K L,
      FiniteDimensional K E ∧ Algebra.IsPurelyTranscendental E L

/-- Definitional equality for `PaperLib.Algebra.IsRuled`. -/
lemma Algebra.isRuled_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra.IsRuled K L =
      (∃ E : _root_.IntermediateField K L,
        FiniteDimensional K E ∧ Algebra.IsPurelyTranscendental E L) :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `PaperLib.Algebra.IsRuled K L` via existence of a finite
intermediate field `E` of `L / K` with `PaperLib.Algebra.IsPurelyTranscendental E L`. -/
@[grind =]
lemma Algebra.isRuled_iff {K L : Type*} [Field K] [Field L] [Algebra K L] :
    Algebra.IsRuled K L ↔
      ∃ E : _root_.IntermediateField K L,
        FiniteDimensional K E ∧ Algebra.IsPurelyTranscendental E L :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

private lemma isPurelyTranscendental_iff_of_surjective_algebraMap
    {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    (hsurj : Function.Surjective (algebraMap K E)) :
    Algebra.IsPurelyTranscendental E L ↔ Algebra.IsPurelyTranscendental K L := by
  have halg : _root_.Algebra.IsAlgebraic K E :=
    (_root_.AlgEquiv.ofBijective (_root_.Algebra.ofId K E)
      ⟨(algebraMap K E).injective, hsurj⟩).isAlgebraic
  have hadj : ∀ s : Set L,
      (_root_.IntermediateField.adjoin E s).restrictScalars K =
        _root_.IntermediateField.adjoin K s := fun s ↦ by
    apply le_antisymm
    · change (_root_.IntermediateField.adjoin E s : Set L) ⊆ _root_.IntermediateField.adjoin K s
      rw [_root_.IntermediateField.adjoin_subset_adjoin_iff]
      refine ⟨?_, _root_.IntermediateField.subset_adjoin K s⟩
      rintro _ ⟨x, rfl⟩
      obtain ⟨c, rfl⟩ := hsurj x
      change algebraMap E L (algebraMap K E c) ∈ _root_.IntermediateField.adjoin K s
      rw [← IsScalarTower.algebraMap_apply]
      exact (_root_.IntermediateField.adjoin K s).algebraMap_mem c
    · exact fun _ hx ↦ _root_.IntermediateField.adjoin_le_subfield _ _
        (fun _ ⟨c, hc⟩ ↦ hc ▸ by
          rw [IsScalarTower.algebraMap_apply K E L]
          exact (_root_.IntermediateField.adjoin E s).algebraMap_mem _)
        (_root_.IntermediateField.subset_adjoin E s) hx
  simp only [Algebra.isPurelyTranscendental_iff]
  refine ⟨fun ⟨s, hs, htop⟩ ↦
      ⟨s, (_root_.Algebra.IsAlgebraic.algebraicIndependent_iff K E).mpr hs, ?_⟩,
    fun ⟨s, hs, htop⟩ ↦
      ⟨s, (_root_.Algebra.IsAlgebraic.algebraicIndependent_iff K E).mp hs, ?_⟩⟩
  · rw [← hadj s, htop]; rfl
  · apply _root_.IntermediateField.restrictScalars_injective K; rw [hadj s, htop]; rfl

private lemma surjective_algebraMap_bot (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Function.Surjective (algebraMap K ↥(⊥ : _root_.IntermediateField K L)) := by
  rintro ⟨_, hx⟩
  obtain ⟨c, rfl⟩ := _root_.IntermediateField.mem_bot.mp hx
  exact ⟨c, rfl⟩

/-- Any intermediate field `E` of `L / K` that is algebraic over `K` and integrally closed in `L`
coincides with the relative algebraic closure `algebraicClosure K L`. -/
theorem IntermediateField.eq_algebraicClosure_of_isAlgebraic_of_isIntegrallyClosedIn
    {K L : Type*} [Field K] [Field L] [Algebra K L] (E : _root_.IntermediateField K L)
    [_root_.Algebra.IsAlgebraic K E] (h : IsIntegrallyClosedIn E L) :
    E = algebraicClosure K L := by
  refine le_antisymm (le_algebraicClosure K L E) fun x hx ↦ ?_
  let _ := h
  have hintE : IsIntegral E x := (mem_algebraicClosure_iff'.mp hx).tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hintE
  exact y.2

/-- Any algebraic intermediate field `E` of `L / K` over which `L` is purely transcendental
coincides with `algebraicClosure K L` (and `E.toSubalgebra = integralClosure K L`). -/
theorem IntermediateField.eq_algebraicClosure_of_isPurelyTranscendental
    {K L : Type*} [Field K] [Field L] [Algebra K L] (E : _root_.IntermediateField K L)
    [_root_.Algebra.IsAlgebraic K E] [Algebra.IsPurelyTranscendental E L] :
    E = algebraicClosure K L :=
  IntermediateField.eq_algebraicClosure_of_isAlgebraic_of_isIntegrallyClosedIn E
    (Algebra.IsPurelyTranscendental.isIntegrallyClosedIn E L)

/-- Canonical relative-algebraic-closure characterization of ruled extensions: `L / K` is ruled if
and only if `algebraicClosure K L` is finite-dimensional over `K` and `L` is purely transcendental
over `algebraicClosure K L`. -/
theorem Algebra.isRuled_iff_algebraicClosure (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra.IsRuled K L ↔
      FiniteDimensional K (algebraicClosure K L) ∧
        Algebra.IsPurelyTranscendental (algebraicClosure K L) L := by
  refine ⟨fun ⟨⟨E, hfin, hpt⟩⟩ ↦ ?_, fun ⟨hfin, hpt⟩ ↦ ⟨⟨algebraicClosure K L, hfin, hpt⟩⟩⟩
  let _ := hfin; let _ := hpt
  have hE : E = algebraicClosure K L :=
    IntermediateField.eq_algebraicClosure_of_isPurelyTranscendental E
  subst hE; exact ⟨hfin, hpt⟩

/-- In any ruled field extension `L / K`, the relative algebraic closure `algebraicClosure K L` is
finite-dimensional over `K`. -/
theorem Algebra.IsRuled.finiteDimensional_algebraicClosure (K L : Type*)
    [Field K] [Field L] [Algebra K L] [Algebra.IsRuled K L] :
    FiniteDimensional K (algebraicClosure K L) :=
  ((Algebra.isRuled_iff_algebraicClosure K L).mp ‹_›).1

/-- In any ruled field extension `L / K`, `L` is purely transcendental over
`algebraicClosure K L`. -/
theorem Algebra.IsRuled.isPurelyTranscendental_algebraicClosure (K L : Type*)
    [Field K] [Field L] [Algebra K L] [Algebra.IsRuled K L] :
    Algebra.IsPurelyTranscendental (algebraicClosure K L) L :=
  ((Algebra.isRuled_iff_algebraicClosure K L).mp ‹_›).2

/-- Every purely transcendental field extension `L / K` is ruled. -/
theorem Algebra.IsPurelyTranscendental.isRuled {K L : Type*}
    [Field K] [Field L] [Algebra K L] [Algebra.IsPurelyTranscendental K L] :
    Algebra.IsRuled K L :=
  ⟨⟨⊥, inferInstance,
    (isPurelyTranscendental_iff_of_surjective_algebraMap (surjective_algebraMap_bot K L)).mpr ‹_›⟩⟩

/-- When the base field `K` is integrally closed in `L` (`algebraicClosure K L = ⊥`), `L / K` is
ruled if and only if `L / K` is purely transcendental. -/
theorem Algebra.isRuled_iff_isPurelyTranscendental_of_isIntegrallyClosedIn
    {K L : Type*} [Field K] [Field L] [Algebra K L] (h : IsIntegrallyClosedIn K L) :
    Algebra.IsRuled K L ↔ Algebra.IsPurelyTranscendental K L := by
  refine ⟨fun hruled ↦ ?_, fun hpt ↦ hpt.isRuled⟩
  have hbot : algebraicClosure K L = ⊥ := by
    let _ := h
    exact eq_bot_iff.mpr fun x hx ↦ _root_.IntermediateField.mem_bot.mpr
      (IsIntegrallyClosedIn.isIntegral_iff.mp (mem_algebraicClosure_iff'.mp hx))
  have hpt : Algebra.IsPurelyTranscendental (algebraicClosure K L) L :=
    hruled.isPurelyTranscendental_algebraicClosure K L
  rw [hbot] at hpt
  exact (isPurelyTranscendental_iff_of_surjective_algebraMap (surjective_algebraMap_bot K L)).mp hpt

/-- Over an algebraically closed base field `K`, a field extension `L / K` is ruled if and only if
it is purely transcendental. -/
theorem IsAlgClosed.isRuled_iff_isPurelyTranscendental (K L : Type*)
    [Field K] [_root_.IsAlgClosed K] [Field L] [Algebra K L] :
    Algebra.IsRuled K L ↔ Algebra.IsPurelyTranscendental K L := by
  have hclosed : IsIntegrallyClosedIn K L := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨(algebraMap K L).injective, fun {x} hx ↦ ?_⟩
    have hc : minpoly K x = X + C ((minpoly K x).coeff 0) :=
      (minpoly.monic hx).eq_X_add_C
        (Polynomial.natDegree_eq_of_degree_eq_some
          (_root_.IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx)))
    refine ⟨-(minpoly K x).coeff 0, ?_⟩
    have haev := minpoly.aeval K x
    rw [hc, map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at haev
    rw [map_neg, ← haev]
  exact Algebra.isRuled_iff_isPurelyTranscendental_of_isIntegrallyClosedIn hclosed

namespace Algebra.IsRuled

/-- Every field `K` is ruled over itself. -/
instance self (K : Type*) [Field K] : Algebra.IsRuled K K :=
  Algebra.IsPurelyTranscendental.isRuled

/-- Every finite-dimensional field extension `L / K` is ruled (witnessed by `E = ⊤`). -/
theorem of_finiteDimensional {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : Algebra.IsRuled K L := by
  refine ⟨⟨⊤,
    (_root_.IntermediateField.topEquiv (F := K) (E := L)).symm.toLinearEquiv.finiteDimensional,
    ?_⟩⟩
  exact AlgEquiv.isPurelyTranscendental
    (_root_.AlgEquiv.ofBijective (_root_.Algebra.ofId ↥(⊤ : _root_.IntermediateField K L) L)
      ⟨(_root_.Algebra.ofId ↥(⊤ : _root_.IntermediateField K L) L).toRingHom.injective,
        fun x ↦ ⟨⟨x, trivial⟩, rfl⟩⟩)

end Algebra.IsRuled

namespace MvPolynomial

/-- Every multivariate rational function field `FractionRing (MvPolynomial ι K)` is ruled over
`K`. -/
instance instIsRuledFractionRing (K ι : Type*) [Field K] :
    Algebra.IsRuled K (FractionRing (_root_.MvPolynomial ι K)) :=
  Algebra.IsPurelyTranscendental.isRuled

end MvPolynomial

namespace RatFunc

/-- The univariate rational function field `RatFunc K` is ruled over `K`. -/
instance instIsRuled (K : Type*) [Field K] : Algebra.IsRuled K (_root_.RatFunc K) :=
  Algebra.IsPurelyTranscendental.isRuled

end RatFunc

private lemma isPurelyTranscendental_map_intermediateField
    {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (e : L ≃ₐ[K] L') (E : _root_.IntermediateField K L) [Algebra.IsPurelyTranscendental E L] :
    Algebra.IsPurelyTranscendental (E.map e.toAlgHom) L' := by
  obtain ⟨s, hs, htop⟩ := (Algebra.isPurelyTranscendental_iff (K := E) (L := L)).mp ‹_›
  let E' : _root_.IntermediateField K L' := E.map e.toAlgHom
  let eE : E ≃ₐ[K] E' := _root_.IntermediateField.intermediateFieldMap e E
  refine ⟨⟨e '' s, ?_, ?_⟩⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    let se : s ≃ ↑(e '' s) := Equiv.Set.image e s e.injective
    let q : _root_.MvPolynomial s E :=
      _root_.MvPolynomial.rename se.symm (_root_.MvPolynomial.map eE.symm.toRingHom p)
    have hq : _root_.MvPolynomial.aeval ((↑) : s → L) q = 0 := by
      apply e.injective; rw [map_zero]
      have hmap : ∀ r : _root_.MvPolynomial ↑(e '' s) E',
          e (_root_.MvPolynomial.aeval ((↑) : s → L)
            (_root_.MvPolynomial.rename se.symm (_root_.MvPolynomial.map eE.symm.toRingHom r))) =
            _root_.MvPolynomial.aeval ((↑) : ↑(e '' s) → L') r := fun r ↦ by
        induction r using _root_.MvPolynomial.induction_on with
        | C a =>
          rw [_root_.MvPolynomial.map_C, _root_.MvPolynomial.rename_C,
            _root_.MvPolynomial.aeval_C, _root_.MvPolynomial.aeval_C]
          change e (eE.symm a : L) = (a : L')
          rw [_root_.IntermediateField.intermediateFieldMap_symm_apply_coe, e.apply_symm_apply]
        | add r₁ r₂ ih₁ ih₂ =>
          rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
        | mul_X r₁ i ih =>
          rw [map_mul, _root_.MvPolynomial.map_X, map_mul, _root_.MvPolynomial.rename_X, map_mul,
            _root_.MvPolynomial.aeval_X, map_mul, ih, map_mul, _root_.MvPolynomial.aeval_X]
          exact congrArg _ (congrArg Subtype.val (se.apply_symm_apply i))
      rw [hmap p, hp]
    have hmap0 : _root_.MvPolynomial.map eE.symm.toRingHom p = 0 :=
      (_root_.MvPolynomial.renameEquiv E se.symm).injective
        (by simpa [q] using algebraicIndependent_iff.mp hs q hq)
    exact (_root_.MvPolynomial.map_injective _ eE.symm.injective) (by simpa using hmap0)
  · rw [_root_.eq_top_iff]
    rintro y -
    have hx : e.symm y ∈ _root_.IntermediateField.adjoin E s := by rw [htop]; trivial
    let M : Subfield L :=
      (_root_.IntermediateField.adjoin E' (e '' s)).toSubfield.comap e.toRingHom
    have hsub : (_root_.IntermediateField.adjoin E s : Set L) ⊆ (M : Set L) :=
      _root_.IntermediateField.adjoin_le_subfield _ _
        (fun _ ⟨x, hxE⟩ ↦ hxE ▸
          (_root_.IntermediateField.adjoin E' (e '' s)).algebraMap_mem ⟨e x, x, x.2, rfl⟩)
        (fun x hxs ↦ _root_.IntermediateField.subset_adjoin E' (e '' s) ⟨x, hxs, rfl⟩)
    have hy' : e (e.symm y) ∈ _root_.IntermediateField.adjoin E' (e '' s) := hsub hx
    rwa [e.apply_symm_apply] at hy'

/-- Ruledness transfers across `K`-algebra equivalences `L ≃ₐ[K] L'`. -/
theorem AlgEquiv.isRuled {K L L' : Type*} [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L') [Algebra.IsRuled K L] :
    Algebra.IsRuled K L' := by
  obtain ⟨E, hfin, hpt⟩ := (Algebra.isRuled_iff (K := K) (L := L)).mp ‹_›
  let _ := hfin; let _ := hpt
  exact ⟨⟨E.map e.toAlgHom,
    (_root_.IntermediateField.intermediateFieldMap e E).toLinearEquiv.finiteDimensional,
    isPurelyTranscendental_map_intermediateField e E⟩⟩

/-- Two `K`-algebra equivalent field extensions are simultaneously ruled. -/
theorem AlgEquiv.isRuled_iff {K L L' : Type*} [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L') :
    Algebra.IsRuled K L ↔ Algebra.IsRuled K L' :=
  ⟨fun _ ↦ AlgEquiv.isRuled e, fun _ ↦ AlgEquiv.isRuled e.symm⟩

/-- Scalar-tower descent of ruledness across finite base extensions: if `K / E / L` is a field
tower with `E / K` finite-dimensional and `L / E` ruled, then `L / K` is ruled. -/
theorem Algebra.IsRuled.of_finiteDimensional_tower (K E L : Type*)
    [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [FiniteDimensional K E] [Algebra.IsRuled E L] :
    Algebra.IsRuled K L := by
  obtain ⟨F, hfin, hpt⟩ := (Algebra.isRuled_iff (K := E) (L := L)).mp ‹_›
  let _ := hfin
  let F_K : _root_.IntermediateField K L :=
    { F.toSubfield with
      algebraMap_mem' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply K E L]; exact F.algebraMap_mem _ }
  have hfinF : FiniteDimensional K F := Module.Finite.trans E F
  let eFK : F ≃ₗ[K] F_K :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨⟨F_K, eFK.symm.finiteDimensional, hpt⟩⟩

/-- If `E` is a finite intermediate extension of `L / K` and `L / E` is ruled, then `L / K` is
ruled. -/
theorem Algebra.IsRuled.of_intermediateField {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : _root_.IntermediateField K L) [FiniteDimensional K E] [Algebra.IsRuled E L] :
    Algebra.IsRuled K L :=
  Algebra.IsRuled.of_finiteDimensional_tower K E L

/-- Composition of a ruled extension `E / K` with an upper purely transcendental extension
`L / E` yields a ruled extension `L / K`. -/
theorem Algebra.IsRuled.trans_isPurelyTranscendental (K E L : Type*)
    [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [Algebra.IsRuled K E] [Algebra.IsPurelyTranscendental E L] :
    Algebra.IsRuled K L := by
  obtain ⟨F, hfin, hptFE⟩ := (Algebra.isRuled_iff (K := K) (L := E)).mp ‹_›
  let _ := hfin; let _ := hptFE
  have hptFL : Algebra.IsPurelyTranscendental F L := Algebra.IsPurelyTranscendental.trans F E L
  have hruledFL : Algebra.IsRuled F L := hptFL.isRuled
  exact Algebra.IsRuled.of_finiteDimensional_tower K F L

end RuledDefAndPermanence

section DimensionOneAndLuroth

private lemma exists_transcendental_adjoin_eq_top_iff_isPurelyTranscendental
    {E L : Type*} [Field E] [Field L] [Algebra E L] (htr : _root_.Algebra.trdeg E L = 1) :
    Algebra.IsPurelyTranscendental E L ↔ ∃ z : L, Transcendental E z ∧ E⟮z⟯ = ⊤ := by
  refine ⟨fun hpt ↦ ?_, fun ⟨z, hz, htop⟩ ↦ ?_⟩
  · let s := Algebra.IsPurelyTranscendental.transcendenceSet E L
    have hcard : #s = 1 :=
      (Algebra.IsPurelyTranscendental.cardinalMk_transcendenceSet_eq_trdeg E L).trans htr
    obtain ⟨⟨z, hzs⟩⟩ := Cardinal.mk_ne_zero_iff.mp (hcard.symm ▸ one_ne_zero)
    have hsub : Subsingleton s := Cardinal.le_one_iff_subsingleton.mp hcard.le
    have hs_eq : s = {z} := Set.ext fun w ↦
      ⟨fun hw ↦ congrArg Subtype.val (hsub.elim ⟨w, hw⟩ ⟨z, hzs⟩), fun hw ↦ hw ▸ hzs⟩
    exact ⟨z,
      (Algebra.IsPurelyTranscendental.algebraicIndependent_transcendenceSet E L).transcendental
        ⟨z, hzs⟩,
      hs_eq ▸ Algebra.IsPurelyTranscendental.adjoin_transcendenceSet_eq_top E L⟩
  · exact Algebra.IsPurelyTranscendental.of_algebraicIndependent (X := fun _ : Unit ↦ z)
      (algebraicIndependent_unique_type_iff.mpr hz) (by rwa [Set.range_const])

/-- For a field extension `L / K` of transcendence degree `Algebra.trdeg K L = 1`, `L / K` is ruled
if and only if there exist a finite intermediate extension `E` of `L / K` and an element `z : L`
transcendental over `E` such that `E⟮z⟯ = ⊤`. -/
theorem Algebra.isRuled_iff_exists_transcendental_adjoin_eq_top
    {K L : Type*} [Field K] [Field L] [Algebra K L] (htr : _root_.Algebra.trdeg K L = 1) :
    Algebra.IsRuled K L ↔
      ∃ E : _root_.IntermediateField K L,
        FiniteDimensional K E ∧ ∃ z : L, Transcendental E z ∧ E⟮z⟯ = ⊤ := by
  rw [Algebra.isRuled_iff]
  refine ⟨fun ⟨E, hfin, hpt⟩ ↦ ?_, fun ⟨E, hfin, z, hz, htop⟩ ↦ ?_⟩
  · let _ := hfin
    have htrE : _root_.Algebra.trdeg E L = 1 :=
      (TauCeti.trdeg_eq_of_isAlgebraic_base (R := K) (S := E) (A := L)).trans htr
    exact ⟨E, hfin, (exists_transcendental_adjoin_eq_top_iff_isPurelyTranscendental htrE).mp hpt⟩
  · exact ⟨E, hfin,
      Algebra.IsPurelyTranscendental.of_algebraicIndependent (X := fun _ : Unit ↦ z)
        (algebraicIndependent_unique_type_iff.mpr hz) (by rwa [Set.range_const])⟩

/-- For a field extension `L / K` of transcendence degree `Algebra.trdeg K L = 1`, `L / K` is ruled
if and only if there exists a finite intermediate extension `E` of `L / K` such that `L` is
`E`-algebra isomorphic to `RatFunc E`. -/
theorem Algebra.isRuled_iff_exists_algEquiv_ratFunc
    {K L : Type*} [Field K] [Field L] [Algebra K L] (htr : _root_.Algebra.trdeg K L = 1) :
    Algebra.IsRuled K L ↔
      ∃ E : _root_.IntermediateField K L,
        FiniteDimensional K E ∧ Nonempty (L ≃ₐ[E] _root_.RatFunc E) := by
  rw [Algebra.isRuled_iff_exists_transcendental_adjoin_eq_top htr]
  refine ⟨fun ⟨E, hfin, z, hz, htop⟩ ↦
      ⟨E, hfin, ⟨((_root_.RatFunc.algEquivOfTranscendental z hz).trans
        ((_root_.IntermediateField.equivOfEq htop).trans _root_.IntermediateField.topEquiv)).symm⟩⟩,
    fun ⟨E, hfin, ⟨e⟩⟩ ↦ ⟨E, hfin, e.symm _root_.RatFunc.X,
      fun halg ↦ _root_.RatFunc.transcendental_X (by simpa using halg.algHom e.toAlgHom), ?_⟩⟩
  rw [_root_.eq_top_iff]; rintro y -
  have hy : e y ∈ E⟮(_root_.RatFunc.X : _root_.RatFunc E)⟯ := by
    rw [_root_.RatFunc.adjoin_X]; trivial
  have hmap :
      (E⟮(_root_.RatFunc.X : _root_.RatFunc E)⟯ :
          _root_.IntermediateField E (_root_.RatFunc E)).map e.symm.toAlgHom =
        E⟮e.symm _root_.RatFunc.X⟯ := by
    simpa using _root_.IntermediateField.adjoin_map E {(_root_.RatFunc.X : _root_.RatFunc E)}
      e.symm.toAlgHom
  rw [← hmap]; exact ⟨e y, hy, by simp⟩

/-- Lüroth's theorem over an arbitrary simple transcendental extension `L = F⟮z⟯`: every
intermediate field `M` of `L / F` is purely transcendental over `F`. -/
theorem IntermediateField.isPurelyTranscendental_of_exists_transcendental_adjoin_eq_top
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hL : ∃ z : L, Transcendental F z ∧ F⟮z⟯ = ⊤) (M : _root_.IntermediateField F L) :
    Algebra.IsPurelyTranscendental F M := by
  obtain ⟨z, hz, htop⟩ := hL
  let φ : _root_.RatFunc F ≃ₐ[F] L :=
    (_root_.RatFunc.algEquivOfTranscendental z hz).trans
      ((_root_.IntermediateField.equivOfEq htop).trans _root_.IntermediateField.topEquiv)
  have hpt : Algebra.IsPurelyTranscendental F ↥(M.map φ.symm.toAlgHom) :=
    RatFunc.isPurelyTranscendental_intermediateField (M.map φ.symm.toAlgHom)
  exact AlgEquiv.isPurelyTranscendental
    (_root_.IntermediateField.intermediateFieldMap φ.symm M).symm

/-- Explicit Lüroth generator over `F`: if `L = F⟮z⟯` with `z` transcendental over `F`, then every
nontrivial intermediate field `M ≠ ⊥` of `L / F` admits `w : M` transcendental over `F` with
`F⟮w⟯ = ⊤`. -/
theorem IntermediateField.exists_transcendental_adjoin_eq_top_of_ne_bot
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hL : ∃ z : L, Transcendental F z ∧ F⟮z⟯ = ⊤)
    {M : _root_.IntermediateField F L} (hM : M ≠ ⊥) :
    ∃ w : M, Transcendental F w ∧ F⟮w⟯ = ⊤ := by
  obtain ⟨z, hz, htop⟩ := hL
  let φ : _root_.RatFunc F ≃ₐ[F] L :=
    (_root_.RatFunc.algEquivOfTranscendental z hz).trans
      ((_root_.IntermediateField.equivOfEq htop).trans _root_.IntermediateField.topEquiv)
  let M' : _root_.IntermediateField F (_root_.RatFunc F) := M.map φ.symm.toAlgHom
  have hM' : M' ≠ ⊥ := fun hbot ↦ hM <| eq_bot_iff.mpr fun x hx ↦ by
    have hx' : φ.symm x ∈ M' := ⟨x, hx, rfl⟩
    rw [hbot] at hx'
    obtain ⟨c, hc⟩ := _root_.IntermediateField.mem_bot.mp hx'
    have hφc := congrArg φ hc
    rw [_root_.AlgEquiv.commutes, φ.apply_symm_apply] at hφc
    exact _root_.IntermediateField.mem_bot.mpr ⟨c, hφc⟩
  let ψ : _root_.RatFunc F ≃ₐ[F] M :=
    (_root_.RatFunc.Luroth.algEquiv hM').trans
      (_root_.IntermediateField.intermediateFieldMap φ.symm M).symm
  refine ⟨ψ _root_.RatFunc.X, fun halg ↦ _root_.RatFunc.transcendental_X
    (by simpa using halg.algHom ψ.symm.toAlgHom), ?_⟩
  rw [_root_.eq_top_iff]; rintro y -
  have hy : ψ.symm y ∈ F⟮(_root_.RatFunc.X : _root_.RatFunc F)⟯ := by
    rw [_root_.RatFunc.adjoin_X]; trivial
  have hmap :
      (F⟮(_root_.RatFunc.X : _root_.RatFunc F)⟯ :
          _root_.IntermediateField F (_root_.RatFunc F)).map ψ.toAlgHom =
        F⟮ψ _root_.RatFunc.X⟯ := by
    simpa using _root_.IntermediateField.adjoin_map F {(_root_.RatFunc.X : _root_.RatFunc F)}
      ψ.toAlgHom
  rw [← hmap]; exact ⟨ψ.symm y, hy, by simp⟩

/-- Lüroth descent of ruledness in scalar towers: if `K / F / L` is a field tower with `F / K`
finite-dimensional and `L = F⟮z⟯` for some `z : L` transcendental over `F`, then every intermediate
field `M` of `L / F` is purely transcendental over `F` and ruled over `K`. -/
theorem IntermediateField.isRuled_of_exists_transcendental_adjoin_eq_top
    (K : Type*) {F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [FiniteDimensional K F]
    (hL : ∃ z : L, Transcendental F z ∧ F⟮z⟯ = ⊤) (M : _root_.IntermediateField F L) :
    Algebra.IsPurelyTranscendental F M ∧ Algebra.IsRuled K M := by
  have hpt : Algebra.IsPurelyTranscendental F M :=
    IntermediateField.isPurelyTranscendental_of_exists_transcendental_adjoin_eq_top hL M
  have hruledF : Algebra.IsRuled F M := hpt.isRuled
  exact ⟨hpt, Algebra.IsRuled.of_finiteDimensional_tower K F M⟩

/-- Lüroth descent of ruledness for intermediate fields `E ≤ M` of `L / K`: if `E / K` is
finite-dimensional and `L = E⟮z⟯` for some `z : L` transcendental over `E`, then `M / K` is
ruled. -/
theorem IntermediateField.isRuled_of_le_of_exists_transcendental_adjoin_eq_top
    {K L : Type*} [Field K] [Field L] [Algebra K L] {E M : _root_.IntermediateField K L}
    (hEM : E ≤ M) [FiniteDimensional K E] (hL : ∃ z : L, Transcendental E z ∧ E⟮z⟯ = ⊤) :
    Algebra.IsRuled K M :=
  (IntermediateField.isRuled_of_exists_transcendental_adjoin_eq_top K hL
    (_root_.IntermediateField.extendScalars hEM)).2

/-- Explicit Lüroth generator for intermediate fields `E < M` of `L / K`: if `L = E⟮z⟯` for some
`z : L` transcendental over `E` and `E < M`, then there exists `w : L` transcendental over `E`
such that `E⟮w⟯.restrictScalars K = M`. -/
theorem IntermediateField.exists_transcendental_adjoin_eq_of_lt
    {K L : Type*} [Field K] [Field L] [Algebra K L] {E M : _root_.IntermediateField K L}
    (hEM : E < M) (hL : ∃ z : L, Transcendental E z ∧ E⟮z⟯ = ⊤) :
    ∃ w : L, Transcendental E w ∧ E⟮w⟯.restrictScalars K = M := by
  let M_E : _root_.IntermediateField E L := _root_.IntermediateField.extendScalars hEM.le
  have hne : M_E ≠ ⊥ := fun hbot ↦ hEM.ne' <| by
    have hres := congrArg (_root_.IntermediateField.restrictScalars K) hbot
    rwa [_root_.IntermediateField.extendScalars_restrictScalars,
      _root_.IntermediateField.restrictScalars_bot_eq_self] at hres
  obtain ⟨w, hw, htop⟩ := IntermediateField.exists_transcendental_adjoin_eq_top_of_ne_bot hL hne
  refine ⟨(w : L), (transcendental_algebraMap_iff M_E.val.injective).mpr hw, ?_⟩
  have hmap : (E⟮w⟯ : _root_.IntermediateField E M_E).map M_E.val = E⟮(w : L)⟯ := by
    simpa using _root_.IntermediateField.adjoin_map E {w} M_E.val
  rw [htop, ← AlgHom.fieldRange_eq_map, _root_.IntermediateField.fieldRange_val] at hmap
  rw [← hmap]; rfl

end DimensionOneAndLuroth

section PrimeDegreeTowerExactConstants

/-- Coprime power generation in radical extensions: if `y ^ n = algebraMap K L a` and
`Nat.Coprime e n`, then `K⟮y ^ e⟯ = K⟮y⟯`. -/
theorem IntermediateField.adjoin_pow_eq_adjoin_of_coprime
    {K L : Type*} [Field K] [Field L] [Algebra K L] {y : L} {a : K} {e n : ℕ}
    (hy : y ^ n = algebraMap K L a) (hcop : Nat.Coprime e n) :
    K⟮y ^ e⟯ = K⟮y⟯ := by
  apply le_antisymm
  · exact _root_.IntermediateField.adjoin_simple_le_iff.mpr
      (pow_mem (_root_.IntermediateField.mem_adjoin_simple_self K y) e)
  · rw [_root_.IntermediateField.adjoin_simple_le_iff]
    by_cases hy0 : y = 0
    · rw [hy0]; exact zero_mem _
    · have hbez : (e : ℤ) * Nat.gcdA e n + (n : ℤ) * Nat.gcdB e n = 1 := by
        have hgcd := Nat.gcd_eq_gcd_ab e n
        rwa [hcop.gcd_eq_one, Nat.cast_one, eq_comm] at hgcd
      have hy1 : y = (y ^ e) ^ Nat.gcdA e n * (algebraMap K L a) ^ Nat.gcdB e n := by
        calc
          y = y ^ (1 : ℤ) := (zpow_one y).symm
          _ = y ^ ((e : ℤ) * Nat.gcdA e n + (n : ℤ) * Nat.gcdB e n) := by rw [hbez]
          _ = y ^ ((e : ℤ) * Nat.gcdA e n) * y ^ ((n : ℤ) * Nat.gcdB e n) := zpow_add₀ hy0 _ _
          _ = (y ^ e) ^ Nat.gcdA e n * (y ^ n) ^ Nat.gcdB e n := by
            rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
          _ = (y ^ e) ^ Nat.gcdA e n * (algebraMap K L a) ^ Nat.gcdB e n := by rw [hy]
      have hmem : (y ^ e) ^ Nat.gcdA e n * (algebraMap K L a) ^ Nat.gcdB e n ∈ K⟮y ^ e⟯ :=
        mul_mem (zpow_mem (_root_.IntermediateField.mem_adjoin_simple_self K (y ^ e)) _)
          (zpow_mem ((K⟮y ^ e⟯).algebraMap_mem a) _)
      rwa [← hy1] at hmem

/-- Exactness of constants in non-ruled prime-degree extensions over purely transcendental
subextensions: in any field tower `k → L → K` with `L / k` purely transcendental, `[K : L] = p`
prime, and `K / k` not ruled, the base field `k` is integrally closed in `K`. -/
theorem Algebra.isIntegrallyClosedIn_of_isPurelyTranscendental_of_finrank_prime_of_not_isRuled
    {k L K : Type*} [Field k] [Field L] [Field K] [Algebra k L] [Algebra L K] [Algebra k K]
    [IsScalarTower k L K] [Algebra.IsPurelyTranscendental k L] {p : ℕ} (hp : p.Prime)
    (hfin : Module.finrank L K = p) (hnot : ¬ Algebra.IsRuled k K) :
    IsIntegrallyClosedIn k K := by
  let ι : L →ₐ[k] K := IsScalarTower.toAlgHom k L K
  let F : _root_.IntermediateField k K := ι.fieldRange
  have hptF : Algebra.IsPurelyTranscendental k F :=
    AlgEquiv.isPurelyTranscendental ι.equivFieldRange
  have hfinF : Module.finrank F K = p := (ι.finrank_fieldRange fun _ ↦ rfl).trans hfin
  rw [isIntegrallyClosedIn_iff]
  refine ⟨(algebraMap k K).injective, fun {θ} hθ ↦ ?_⟩
  by_contra hθ_not
  have hθ_bot : θ ∉ (⊥ : _root_.IntermediateField k K) :=
    fun hm ↦ hθ_not (_root_.IntermediateField.mem_bot.mp hm)
  let E : _root_.IntermediateField k K := k⟮θ⟯
  have hfinE : FiniteDimensional k E := _root_.IntermediateField.adjoin.finiteDimensional hθ
  have hgt1 : 1 < Module.finrank k E := by
    have hpos : 0 < Module.finrank k E := Module.finrank_pos
    by_contra hle
    have heq1 : Module.finrank k E = 1 := by omega
    exact hθ_bot ((_root_.IntermediateField.finrank_eq_one_iff.mp heq1) ▸
      _root_.IntermediateField.mem_adjoin_simple_self k θ)
  have hexF : IsIntegrallyClosedIn k F := hptF.isIntegrallyClosedIn k F
  have hdeg_eq :
      Module.finrank F ↥(F⟮θ⟯ : _root_.IntermediateField F K) = Module.finrank k E :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn
      hexF hθ
  have hfinFK : FiniteDimensional F K := Module.finite_of_finrank_pos (hfinF ▸ hp.pos)
  have hmul := Module.finrank_mul_finrank F ↥(F⟮θ⟯ : _root_.IntermediateField F K) K
  rw [hdeg_eq, hfinF] at hmul
  have hEp : Module.finrank k E = p :=
    ((hp.dvd_iff_eq (by omega)).mp ⟨_, hmul.symm⟩).symm
  rw [hEp] at hmul
  have hcodim1 : Module.finrank ↥(F⟮θ⟯ : _root_.IntermediateField F K) K = 1 :=
    Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (mul_one p).symm)
  have htop_Fθ : (F⟮θ⟯ : _root_.IntermediateField F K) = ⊤ := by
    rw [_root_.eq_top_iff]
    have htop1 : (⊤ : _root_.IntermediateField ↥(F⟮θ⟯ : _root_.IntermediateField F K) K) = ⊥ :=
      _root_.IntermediateField.finrank_eq_one_iff.mp
        (_root_.IntermediateField.topEquiv.toLinearEquiv.finrank_eq.trans hcodim1)
    rintro z -
    have hz : z ∈ (⊤ : _root_.IntermediateField ↥(F⟮θ⟯ : _root_.IntermediateField F K) K) := trivial
    rw [htop1] at hz
    obtain ⟨w, rfl⟩ := _root_.IntermediateField.mem_bot.mp hz
    exact w.2
  obtain ⟨s, hs, htop_s⟩ := (Algebra.isPurelyTranscendental_iff (K := k) (L := F)).mp hptF
  let t : s → K := F.val ∘ ((↑) : s → F)
  have ht_k : _root_.AlgebraicIndependent k t := hs.map' (f := F.val) F.val.injective
  have ht_E : _root_.AlgebraicIndependent E t :=
    (_root_.Algebra.IsAlgebraic.algebraicIndependent_iff k E).mp ht_k
  have hF_eq : _root_.IntermediateField.adjoin k (Set.range t) = F := by
    have hmap := _root_.IntermediateField.adjoin_map k s F.val
    rw [htop_s, ← AlgHom.fieldRange_eq_map, _root_.IntermediateField.fieldRange_val] at hmap
    have hrng : F.val '' s = Set.range t := by rw [Set.range_comp, Subtype.range_val]
    exact hrng ▸ hmap.symm
  have htop_Et : _root_.IntermediateField.adjoin E (Set.range t) = ⊤ := by
    let M : _root_.IntermediateField k K :=
      (_root_.IntermediateField.adjoin E (Set.range t)).restrictScalars k
    have hF_le : F ≤ M := by
      rw [← hF_eq, _root_.IntermediateField.adjoin_le_iff]
      exact _root_.IntermediateField.subset_adjoin E (Set.range t)
    have hθ_mem : θ ∈ _root_.IntermediateField.extendScalars hF_le :=
      (_root_.IntermediateField.adjoin E (Set.range t)).algebraMap_mem
        ⟨θ, _root_.IntermediateField.mem_adjoin_simple_self k θ⟩
    have hM_top : _root_.IntermediateField.extendScalars hF_le = ⊤ :=
      top_unique (htop_Fθ ▸ _root_.IntermediateField.adjoin_simple_le_iff.mpr hθ_mem)
    rw [_root_.eq_top_iff]
    rintro z -
    have hz : z ∈ _root_.IntermediateField.extendScalars hF_le := by rw [hM_top]; trivial
    exact hz
  exact hnot ⟨⟨E, hfinE, Algebra.IsPurelyTranscendental.of_algebraicIndependent ht_E htop_Et⟩⟩

/-- In any field tower `k → L → K` with `L / k` purely transcendental, `[K : L] = p` prime, and
`K / k` not ruled, the relative algebraic closure `algebraicClosure k K` is `⊥`. -/
theorem Algebra.algebraicClosure_eq_bot_of_isPurelyTranscendental_of_finrank_prime_of_not_isRuled
    {k L K : Type*} [Field k] [Field L] [Field K] [Algebra k L] [Algebra L K] [Algebra k K]
    [IsScalarTower k L K] [Algebra.IsPurelyTranscendental k L] {p : ℕ} (hp : p.Prime)
    (hfin : Module.finrank L K = p) (hnot : ¬ Algebra.IsRuled k K) :
    algebraicClosure k K = ⊥ := by
  have hex :=
    Algebra.isIntegrallyClosedIn_of_isPurelyTranscendental_of_finrank_prime_of_not_isRuled
      hp hfin hnot
  let _ := hex
  exact eq_bot_iff.mpr fun x hx ↦
    _root_.IntermediateField.mem_bot.mpr
      (IsIntegrallyClosedIn.isIntegral_iff.mp (mem_algebraicClosure_iff'.mp hx))

/-- Univariate specialization of prime-degree exactness of constants: if `X : K` is transcendental
over `k`, `[K : k⟮X⟯] = p` is prime, and `K / k` is not ruled, then `k` is integrally closed in
`K`. -/
theorem IntermediateField.isIntegrallyClosedIn_of_finrank_adjoin_X_prime_of_not_isRuled
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} (hp : p.Prime)
    {X : K} (hX : Transcendental k X)
    (hfin : Module.finrank ↥(k⟮X⟯ : _root_.IntermediateField k K) K = p)
    (hnot : ¬ Algebra.IsRuled k K) :
    IsIntegrallyClosedIn k K := by
  have hptX : Algebra.IsPurelyTranscendental k ↥(k⟮X⟯ : _root_.IntermediateField k K) := by
    have hfam : _root_.AlgebraicIndependent k (fun _ : Unit ↦ X) :=
      algebraicIndependent_unique_type_iff.mpr hX
    have hpt := AlgebraicIndependent.isPurelyTranscendental_adjoin_range hfam
    rwa [Set.range_const] at hpt
  exact Algebra.isIntegrallyClosedIn_of_isPurelyTranscendental_of_finrank_prime_of_not_isRuled
    hp hfin hnot

end PrimeDegreeTowerExactConstants

section SeparationWitness

local instance instRuledAdjoinRootIsDomainOfFactIrreducible {K : Type*} [Field K] (f : K[X])
    [Fact (Irreducible f)] : IsDomain (AdjoinRoot f) :=
  AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp Fact.out)

local instance instRuledFactIrreducibleXSqAddOneRat :
    Fact (Irreducible (Polynomial.X ^ 2 + 1 : ℚ[X])) :=
  ⟨Polynomial.irreducible_X_sq_add_one ℚ⟩

/-- The rational function field `RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))` over the
Gaussian rationals `ℚ(i)` is ruled over `ℚ`. -/
theorem RatFunc.isRuled_adjoinRoot_X_sq_add_one_rat :
    Algebra.IsRuled ℚ (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))) := by
  have htower : @IsScalarTower ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))
      (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))
      DivisionRing.toRatAlgebra.toSMul Algebra.toSMul DivisionRing.toRatAlgebra.toSMul :=
    @IsScalarTower.of_algebraMap_eq' ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))
      (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))
      _ _ _ DivisionRing.toRatAlgebra inferInstance DivisionRing.toRatAlgebra
      (RingHom.ext fun q ↦ by simp)
  have hfin : FiniteDimensional ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) :=
    (AdjoinRoot.powerBasis (Polynomial.irreducible_X_sq_add_one ℚ).ne_zero).finite
  exact @Algebra.IsRuled.of_finiteDimensional_tower ℚ
    (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))
    (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))
    _ _ _ DivisionRing.toRatAlgebra inferInstance DivisionRing.toRatAlgebra
    htower hfin inferInstance

/-- The rational function field `RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))` is not purely
transcendental over `ℚ` (since `i` is algebraic over `ℚ` and not in `ℚ`). -/
theorem RatFunc.not_isPurelyTranscendental_adjoinRoot_X_sq_add_one_rat :
    ¬ Algebra.IsPurelyTranscendental ℚ
      (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))) := by
  have htower : @IsScalarTower ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))
      (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))
      DivisionRing.toRatAlgebra.toSMul Algebra.toSMul DivisionRing.toRatAlgebra.toSMul :=
    @IsScalarTower.of_algebraMap_eq' ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))
      (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))
      _ _ _ DivisionRing.toRatAlgebra inferInstance DivisionRing.toRatAlgebra
      (RingHom.ext fun q ↦ by simp)
  intro hpt
  let ι : AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]) →ₐ[ℚ]
      _root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) :=
    @IsScalarTower.toAlgHom ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))
      (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))
      _ _ _ DivisionRing.toRatAlgebra inferInstance DivisionRing.toRatAlgebra htower
  let r : AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]) :=
    AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X])
  have hr_sq : r ^ 2 + 1 = 0 := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : ℚ[X])
    simpa [r] using hr
  have hint : IsIntegral ℚ (ι r) :=
    ⟨Polynomial.X ^ 2 + 1, monic_X_pow_add_C 1 two_ne_zero, by
      rw [eval₂_add, eval₂_X_pow, eval₂_one, ← map_pow, ← map_one ι, ← map_add, hr_sq, map_zero]⟩
  have hex : IsIntegrallyClosedIn ℚ (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))) :=
    hpt.isIntegrallyClosedIn ℚ (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))
  let _ := hex
  obtain ⟨q, hq⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  have hq_sq : q ^ 2 + 1 = 0 := by
    apply (algebraMap ℚ (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))).injective
    rw [map_add, map_pow, map_one, hq, ← map_pow, ← map_one ι, ← map_add, hr_sq, map_zero,
      map_zero]
  have hpos : (0 : ℚ) < q ^ 2 + 1 := by positivity
  linarith

/-- Separation witness over `ℚ`: `RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))` is ruled over
`ℚ` yet not purely transcendental over `ℚ`. -/
theorem RatFunc.isRuled_and_not_isPurelyTranscendental_adjoinRoot_X_sq_add_one_rat :
    Algebra.IsRuled ℚ (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))) ∧
      ¬ Algebra.IsPurelyTranscendental ℚ
        (_root_.RatFunc (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))) :=
  ⟨RatFunc.isRuled_adjoinRoot_X_sq_add_one_rat,
    RatFunc.not_isPurelyTranscendental_adjoinRoot_X_sq_add_one_rat⟩

end SeparationWitness

end PaperLib
