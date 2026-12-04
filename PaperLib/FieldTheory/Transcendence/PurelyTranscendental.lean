module

public import PaperLib.FieldTheory.Transcendence.RationalFunctionField
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.Smooth.Field

import PaperLib.FieldTheory.Transcendence.LinearDisjointness
import Mathlib.FieldTheory.RatFunc.Luroth
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Purely Transcendental Field Extensions, Exact Constants, and Subextensions

This module defines purely transcendental field extensions
(`PaperLib.Algebra.IsPurelyTranscendental K L`) and develops their equivalent characterizations,
structural permanence properties, exact-constant identities, and univariate subextension theory:

- Intrinsic definition (`PaperLib.Algebra.IsPurelyTranscendental K L`), canonical transcendence
  generating set (`PaperLib.Algebra.IsPurelyTranscendental.transcendenceSet`) forming a
  transcendence basis of cardinality `Algebra.trdeg K L`, and canonical $K$-algebra isomorphism
  `FractionRing (MvPolynomial ↥(transcendenceSet K L) K) ≃ₐ[K] L`
  (`PaperLib.Algebra.IsPurelyTranscendental.algEquivFractionRing`).
- Equivalent characterizations via transcendence bases, indexed algebraically independent families,
  and $K$-algebra isomorphisms with multivariate rational function fields
  (`PaperLib.Algebra.isPurelyTranscendental_iff_exists_isTranscendenceBasis`,
  `PaperLib.Algebra.isPurelyTranscendental_iff_exists_family`,
  `PaperLib.Algebra.isPurelyTranscendental_iff_exists_algEquiv_fractionRing`), invariance under
  `AlgEquiv`, canonical instances for `K / K`, `FractionRing (MvPolynomial ι K)`, `RatFunc K`, and
  adjoined subfields `adjoin K (Set.range X)`, and linear disjointness of bivariate coordinate
  subfields (`PaperLib.MvPolynomial.linearDisjoint_adjoin_fractionRingX_finTwo`).
- Tower transitivity (`PaperLib.Algebra.IsPurelyTranscendental.trans`), preservation of integral
  domains under tensor product (`PaperLib.Algebra.IsPurelyTranscendental.isDomain_tensorProduct`),
  geometric reducedness, separable generation, transcendental separability, formal smoothness, and
  exactness of the base field (`PaperLib.Algebra.IsPurelyTranscendental.algebraicClosure_eq_bot`,
  `PaperLib.Algebra.IsPurelyTranscendental.isIntegrallyClosedIn`,
  `PaperLib.Algebra.IsPurelyTranscendental.map_algebraicClosure_eq`,
  `PaperLib.Algebra.isPurelyTranscendental_and_isAlgebraic_iff`).
- Lüroth's theorem that every intermediate field of `RatFunc K / K` is purely transcendental over
  `K` (`PaperLib.RatFunc.isPurelyTranscendental_intermediateField`), contrasted with failure of
  upper-step descent along $K \subsetneq K(X^2) \subsetneq K(X)$
  (`PaperLib.RatFunc.finrank_over_adjoin_X_sq`,
  `PaperLib.RatFunc.not_isPurelyTranscendental_over_adjoin_X_sq`) and nontrivial separation
  witnesses over every field `K`.

## Main declarations

- `PaperLib.Algebra.IsPurelyTranscendental`: a field extension `L / K` admitting an algebraically
  independent subset `s : Set L` over `K` with `IntermediateField.adjoin K s = ⊤`.
- `PaperLib.Algebra.IsPurelyTranscendental.transcendenceSet`,
  `PaperLib.Algebra.IsPurelyTranscendental.algEquivFractionRing`: chosen transcendence basis of
  `L / K` and induced `K`-algebra isomorphism from the corresponding rational function field onto
  `L`.
- `PaperLib.Algebra.isPurelyTranscendental_iff_exists_isTranscendenceBasis`,
  `PaperLib.Algebra.isPurelyTranscendental_iff_exists_family`,
  `PaperLib.Algebra.isPurelyTranscendental_iff_exists_algEquiv_fractionRing`: equivalent
  characterizations of purely transcendental extensions.
- `PaperLib.Algebra.IsPurelyTranscendental.trans`,
  `PaperLib.Algebra.IsPurelyTranscendental.isDomain_tensorProduct`,
  `PaperLib.Algebra.IsPurelyTranscendental.isSeparablyGenerated`,
  `PaperLib.Algebra.IsPurelyTranscendental.isGeometricallyReduced`,
  `PaperLib.Algebra.IsPurelyTranscendental.isTranscendentalSeparable`,
  `PaperLib.Algebra.IsPurelyTranscendental.formallySmooth`: tower transitivity, domain base change,
  and separability/smoothness properties.
- `PaperLib.Algebra.IsPurelyTranscendental.algebraicClosure_eq_bot`,
  `PaperLib.Algebra.IsPurelyTranscendental.isIntegrallyClosedIn`,
  `PaperLib.Algebra.IsPurelyTranscendental.map_algebraicClosure_eq`,
  `PaperLib.Algebra.isPurelyTranscendental_and_isAlgebraic_iff`: exactness of constants in purely
  transcendental extensions and towers.
- `PaperLib.RatFunc.isPurelyTranscendental_intermediateField`,
  `PaperLib.RatFunc.not_isPurelyTranscendental_over_adjoin_X_sq`,
  `PaperLib.Algebra.exists_nontrivial_isPurelyTranscendental`,
  `PaperLib.Algebra.exists_nontrivial_not_isPurelyTranscendental`: Lüroth subextensions and failure
  of upper-step descent.
-/

public section

universe u v

open scoped Cardinal TensorProduct _root_.IntermediateField

namespace PaperLib

section PurelyTranscendentalDef

/-- A field extension `L / K` is purely transcendental if `L` is generated as an intermediate
field over `K` by a subset `s : Set L` whose inclusion family `(↑) : s → L` is algebraically
independent over `K`. -/
class Algebra.IsPurelyTranscendental (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Prop where
  /-- Existence of an algebraically independent generating subset `s : Set L` of `L / K`. -/
  exists_algebraicIndependent_adjoin_eq_top :
    ∃ s : Set L,
      _root_.AlgebraicIndependent K ((↑) : s → L) ∧ _root_.IntermediateField.adjoin K s = ⊤

/-- Definitional equality for `PaperLib.Algebra.IsPurelyTranscendental`. -/
lemma Algebra.isPurelyTranscendental_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra.IsPurelyTranscendental K L =
      (∃ s : Set L,
        _root_.AlgebraicIndependent K ((↑) : s → L) ∧ _root_.IntermediateField.adjoin K s = ⊤) :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `PaperLib.Algebra.IsPurelyTranscendental K L` via existence of an
algebraically independent subset `s : Set L` with `IntermediateField.adjoin K s = ⊤`. -/
@[grind =]
lemma Algebra.isPurelyTranscendental_iff {K L : Type*} [Field K] [Field L] [Algebra K L] :
    Algebra.IsPurelyTranscendental K L ↔
      ∃ s : Set L,
        _root_.AlgebraicIndependent K ((↑) : s → L) ∧ _root_.IntermediateField.adjoin K s = ⊤ :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

namespace Algebra.IsPurelyTranscendental

/-- Chosen algebraically independent generating subset `s : Set L` of a purely transcendental
field extension `L / K`. -/
@[expose] noncomputable def transcendenceSet (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] : Set L :=
  (exists_algebraicIndependent_adjoin_eq_top (K := K) (L := L)).choose

/-- Definitional equality for `PaperLib.Algebra.IsPurelyTranscendental.transcendenceSet`. -/
lemma transcendenceSet_def (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] :
    transcendenceSet K L =
      (exists_algebraicIndependent_adjoin_eq_top (K := K) (L := L)).choose :=
  rfl

/-- The canonical inclusion `(↑) : transcendenceSet K L → L` is algebraically independent over
`K`. -/
theorem algebraicIndependent_transcendenceSet (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] :
    _root_.AlgebraicIndependent K ((↑) : transcendenceSet K L → L) :=
  (exists_algebraicIndependent_adjoin_eq_top (K := K) (L := L)).choose_spec.1

/-- The intermediate field generated over `K` by
`PaperLib.Algebra.IsPurelyTranscendental.transcendenceSet` is the entire extension `⊤`. -/
@[simp]
theorem adjoin_transcendenceSet_eq_top (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] :
    _root_.IntermediateField.adjoin K (transcendenceSet K L) = ⊤ :=
  (exists_algebraicIndependent_adjoin_eq_top (K := K) (L := L)).choose_spec.2

/-- The chosen generating set `PaperLib.Algebra.IsPurelyTranscendental.transcendenceSet K L` forms
a transcendence basis of `L / K`. -/
theorem isTranscendenceBasis_transcendenceSet (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] :
    IsTranscendenceBasis K ((↑) : transcendenceSet K L → L) := by
  have htop : _root_.Algebra.IsAlgebraic (⊤ : _root_.IntermediateField K L) L :=
    ⟨fun x ↦ isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : _root_.IntermediateField K L))⟩
  have halg : _root_.Algebra.IsAlgebraic
      (_root_.IntermediateField.adjoin K (transcendenceSet K L)) L := by
    rwa [adjoin_transcendenceSet_eq_top]
  refine (algebraicIndependent_transcendenceSet K L).isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [Subtype.range_val]
  exact _root_.IntermediateField.isAlgebraic_adjoin_iff_top.mp halg

/-- The cardinality of `PaperLib.Algebra.IsPurelyTranscendental.transcendenceSet K L` equals the
transcendence degree `Algebra.trdeg K L`. -/
@[simp]
theorem cardinalMk_transcendenceSet_eq_trdeg (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] :
    #(transcendenceSet K L) = _root_.Algebra.trdeg K L :=
  (isTranscendenceBasis_transcendenceSet K L).cardinalMk_eq_trdeg

/-- Canonical `K`-algebra isomorphism from the multivariate rational function field on
`PaperLib.Algebra.IsPurelyTranscendental.transcendenceSet K L` onto `L`. -/
@[expose] noncomputable def algEquivFractionRing (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] :
    FractionRing (_root_.MvPolynomial ↥(transcendenceSet K L) K) ≃ₐ[K] L :=
  (algebraicIndependent_transcendenceSet K L).aevalEquivField.trans <|
    (_root_.IntermediateField.equivOfEq <| by
      rw [Subtype.range_val, adjoin_transcendenceSet_eq_top]).trans
      _root_.IntermediateField.topEquiv

/-- Definitional equality for `PaperLib.Algebra.IsPurelyTranscendental.algEquivFractionRing`. -/
lemma algEquivFractionRing_def (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] :
    algEquivFractionRing K L =
      ((algebraicIndependent_transcendenceSet K L).aevalEquivField.trans <|
        (_root_.IntermediateField.equivOfEq <| by
          rw [Subtype.range_val, adjoin_transcendenceSet_eq_top]).trans
          _root_.IntermediateField.topEquiv) :=
  rfl

/-- On multivariate polynomials `P`, `PaperLib.Algebra.IsPurelyTranscendental.algEquivFractionRing`
evaluates `P` at the canonical inclusion `(↑) : transcendenceSet K L → L`. -/
@[simp]
theorem algEquivFractionRing_algebraMap (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L]
    (P : _root_.MvPolynomial ↥(transcendenceSet K L) K) :
    algEquivFractionRing K L
      (algebraMap (_root_.MvPolynomial ↥(transcendenceSet K L) K)
        (FractionRing (_root_.MvPolynomial ↥(transcendenceSet K L) K)) P) =
      _root_.MvPolynomial.aeval ((↑) : transcendenceSet K L → L) P := by
  simp [algEquivFractionRing]

/-- Each canonical rational function field coordinate `PaperLib.MvPolynomial.fractionRingX K _ s`
maps under `PaperLib.Algebra.IsPurelyTranscendental.algEquivFractionRing K L` to `(s : L)`. -/
theorem algEquivFractionRing_fractionRingX (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsPurelyTranscendental K L] (s : transcendenceSet K L) :
    algEquivFractionRing K L (MvPolynomial.fractionRingX K ↥(transcendenceSet K L) s) =
      (s : L) := by
  rw [MvPolynomial.fractionRingX_apply, algEquivFractionRing_algebraMap,
    _root_.MvPolynomial.aeval_X]

end Algebra.IsPurelyTranscendental

end PurelyTranscendentalDef

section CharacterizationsAndExamples

/-- A field extension `L / K` is purely transcendental if and only if there exists a subset
`s : Set L` forming a transcendence basis of `L / K` with `IntermediateField.adjoin K s = ⊤`. -/
theorem Algebra.isPurelyTranscendental_iff_exists_isTranscendenceBasis
    (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra.IsPurelyTranscendental K L ↔
      ∃ s : Set L,
        IsTranscendenceBasis K ((↑) : s → L) ∧ _root_.IntermediateField.adjoin K s = ⊤ :=
  ⟨fun _ ↦ ⟨Algebra.IsPurelyTranscendental.transcendenceSet K L,
      Algebra.IsPurelyTranscendental.isTranscendenceBasis_transcendenceSet K L,
      Algebra.IsPurelyTranscendental.adjoin_transcendenceSet_eq_top K L⟩,
    fun ⟨s, hs, htop⟩ ↦ ⟨⟨s, hs.1, htop⟩⟩⟩

/-- Any algebraically independent family `X : ι → L` over `K` generating `L` as an intermediate
field witnesses `PaperLib.Algebra.IsPurelyTranscendental K L`. -/
theorem Algebra.IsPurelyTranscendental.of_algebraicIndependent
    {K L ι : Type*} [Field K] [Field L] [Algebra K L] {X : ι → L}
    (hX : _root_.AlgebraicIndependent K X)
    (htop : _root_.IntermediateField.adjoin K (Set.range X) = ⊤) :
    Algebra.IsPurelyTranscendental K L :=
  ⟨⟨Set.range X, hX.to_subtype_range, htop⟩⟩

/-- For a field extension `L / K` with `L : Type v`, `PaperLib.Algebra.IsPurelyTranscendental K L`
holds if and only if there exist an index type `ι : Type v` and an algebraically independent family
`X : ι → L` over `K` such that `IntermediateField.adjoin K (Set.range X) = ⊤`. -/
theorem Algebra.isPurelyTranscendental_iff_exists_family
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    Algebra.IsPurelyTranscendental K L ↔
      ∃ (ι : Type v) (X : ι → L),
        _root_.AlgebraicIndependent K X ∧
          _root_.IntermediateField.adjoin K (Set.range X) = ⊤ := by
  refine ⟨fun _ ↦ ⟨↥(Algebra.IsPurelyTranscendental.transcendenceSet K L), (↑),
      Algebra.IsPurelyTranscendental.algebraicIndependent_transcendenceSet K L, ?_⟩,
    fun ⟨_, _, hX, htop⟩ ↦ Algebra.IsPurelyTranscendental.of_algebraicIndependent hX htop⟩
  rw [Subtype.range_val, Algebra.IsPurelyTranscendental.adjoin_transcendenceSet_eq_top]

/-- Any `K`-algebra isomorphism `FractionRing (MvPolynomial ι K) ≃ₐ[K] L` implies that `L / K` is
purely transcendental. -/
theorem Algebra.IsPurelyTranscendental.of_algEquiv_fractionRing
    {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (e : FractionRing (_root_.MvPolynomial ι K) ≃ₐ[K] L) :
    Algebra.IsPurelyTranscendental K L := by
  refine Algebra.IsPurelyTranscendental.of_algebraicIndependent
    ((MvPolynomial.algebraicIndependent_fractionRingX K ι).map'
      (f := e.toAlgHom) e.injective) ?_
  rw [Set.range_comp, ← _root_.IntermediateField.adjoin_map,
    MvPolynomial.adjoin_range_fractionRingX_eq_top, ← AlgHom.fieldRange_eq_map]
  exact AlgHom.fieldRange_eq_top.mpr e.surjective

/-- For a field extension `L / K` with `L : Type v`, `PaperLib.Algebra.IsPurelyTranscendental K L`
holds if and only if `L` is `K`-algebra isomorphic to `FractionRing (MvPolynomial ι K)` for some
index type `ι : Type v`. -/
theorem Algebra.isPurelyTranscendental_iff_exists_algEquiv_fractionRing
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    Algebra.IsPurelyTranscendental K L ↔
      ∃ ι : Type v, Nonempty (FractionRing (_root_.MvPolynomial ι K) ≃ₐ[K] L) :=
  ⟨fun _ ↦ ⟨↥(Algebra.IsPurelyTranscendental.transcendenceSet K L),
      ⟨Algebra.IsPurelyTranscendental.algEquivFractionRing K L⟩⟩,
    fun ⟨_, ⟨e⟩⟩ ↦ Algebra.IsPurelyTranscendental.of_algEquiv_fractionRing e⟩

/-- Pure transcendence transfers across `K`-algebra equivalences `L ≃ₐ[K] L'`. -/
theorem AlgEquiv.isPurelyTranscendental
    {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (e : L ≃ₐ[K] L') [Algebra.IsPurelyTranscendental K L] :
    Algebra.IsPurelyTranscendental K L' :=
  Algebra.IsPurelyTranscendental.of_algEquiv_fractionRing
    ((Algebra.IsPurelyTranscendental.algEquivFractionRing K L).trans e)

/-- Two `K`-algebra equivalent field extensions are simultaneously purely transcendental. -/
theorem AlgEquiv.isPurelyTranscendental_iff
    {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (e : L ≃ₐ[K] L') :
    Algebra.IsPurelyTranscendental K L ↔ Algebra.IsPurelyTranscendental K L' :=
  ⟨fun _ ↦ AlgEquiv.isPurelyTranscendental e, fun _ ↦ AlgEquiv.isPurelyTranscendental e.symm⟩

namespace Algebra.IsPurelyTranscendental

/-- Every field `K` is purely transcendental over itself (via the empty generating set). -/
instance self (K : Type*) [Field K] :
    Algebra.IsPurelyTranscendental K K := by
  refine ⟨⟨∅, (algebraicIndependent_empty_iff K K).mpr Function.injective_id, ?_⟩⟩
  rw [_root_.IntermediateField.adjoin_empty, _root_.eq_top_iff]
  rintro x -
  exact _root_.IntermediateField.mem_bot.mpr ⟨x, rfl⟩

end Algebra.IsPurelyTranscendental

namespace MvPolynomial

/-- Every multivariate rational function field `FractionRing (MvPolynomial ι K)` is purely
transcendental over `K`. -/
instance instIsPurelyTranscendentalFractionRing (K ι : Type*) [Field K] :
    Algebra.IsPurelyTranscendental K (FractionRing (_root_.MvPolynomial ι K)) :=
  Algebra.IsPurelyTranscendental.of_algEquiv_fractionRing _root_.AlgEquiv.refl

end MvPolynomial

namespace RatFunc

/-- The univariate rational function field `RatFunc K` is purely transcendental over `K`. -/
instance instIsPurelyTranscendental (K : Type*) [Field K] :
    Algebra.IsPurelyTranscendental K (_root_.RatFunc K) :=
  Algebra.IsPurelyTranscendental.of_algebraicIndependent (X := fun _ : Unit ↦ _root_.RatFunc.X)
    (algebraicIndependent_unique_type_iff.mpr _root_.RatFunc.transcendental_X)
    (by rw [Set.range_const, _root_.RatFunc.adjoin_X])

end RatFunc

/-- The intermediate field `IntermediateField.adjoin K (Set.range X)` generated by an algebraically
independent family `X : ι → Ω` over `K` is purely transcendental over `K`. -/
theorem AlgebraicIndependent.isPurelyTranscendental_adjoin_range
    {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω] {X : ι → Ω}
    (hX : _root_.AlgebraicIndependent K X) :
    Algebra.IsPurelyTranscendental K ↥(_root_.IntermediateField.adjoin K (Set.range X)) :=
  Algebra.IsPurelyTranscendental.of_algEquiv_fractionRing hX.aevalEquivField

/-- Every simple coordinate subfield `K⟮PaperLib.MvPolynomial.fractionRingX K ι i⟯` of
`FractionRing (MvPolynomial ι K)` is purely transcendental over `K`. -/
theorem MvPolynomial.isPurelyTranscendental_adjoin_fractionRingX
    (K : Type*) {ι : Type*} [Field K] (i : ι) :
    Algebra.IsPurelyTranscendental K ↥K⟮MvPolynomial.fractionRingX K ι i⟯ := by
  have h : _root_.AlgebraicIndependent K (fun _ : Unit ↦ MvPolynomial.fractionRingX K ι i) :=
    algebraicIndependent_unique_type_iff.mpr (MvPolynomial.transcendental_fractionRingX K i)
  have hpt := AlgebraicIndependent.isPurelyTranscendental_adjoin_range h
  rwa [Set.range_const] at hpt

/-- In the bivariate rational function field `FractionRing (MvPolynomial (Fin 2) K)`, the two
purely transcendental coordinate subfields `K⟮PaperLib.MvPolynomial.fractionRingX K (Fin 2) 0⟯` and
`K⟮PaperLib.MvPolynomial.fractionRingX K (Fin 2) 1⟯` are linearly disjoint over `K`. -/
theorem MvPolynomial.linearDisjoint_adjoin_fractionRingX_finTwo (K : Type*) [Field K] :
    K⟮MvPolynomial.fractionRingX K (Fin 2) 0⟯.LinearDisjoint
      ↥K⟮MvPolynomial.fractionRingX K (Fin 2) 1⟯ := by
  have h := IntermediateField.linearDisjoint_adjoin_range_of_algebraicIndependent
    K⟮MvPolynomial.fractionRingX K (Fin 2) 0⟯
    (MvPolynomial.algebraicIndependent_fractionRingX_finTwo_one_over_zero K)
  rwa [Set.range_const] at h

/-- In `FractionRing (MvPolynomial (Fin 2) K)`, the coordinate subfields
`K⟮PaperLib.MvPolynomial.fractionRingX K (Fin 2) 0⟯` and
`K⟮PaperLib.MvPolynomial.fractionRingX K (Fin 2) 1⟯` intersect in the base field `⊥`. -/
theorem MvPolynomial.adjoin_fractionRingX_finTwo_zero_inf_one_eq_bot (K : Type*) [Field K] :
    K⟮MvPolynomial.fractionRingX K (Fin 2) 0⟯ ⊓
      K⟮MvPolynomial.fractionRingX K (Fin 2) 1⟯ = ⊥ :=
  (MvPolynomial.linearDisjoint_adjoin_fractionRingX_finTwo K).inf_eq_bot

end CharacterizationsAndExamples

section StructuralProperties

/-- Transitivity of purely transcendental extensions in towers: if `E / K` and `L / E` are purely
transcendental field extensions, then `L / K` is purely transcendental. -/
theorem Algebra.IsPurelyTranscendental.trans (K E L : Type*)
    [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [Algebra.IsPurelyTranscendental K E]
    [Algebra.IsPurelyTranscendental E L] :
    Algebra.IsPurelyTranscendental K L := by
  let S := transcendenceSet K E
  let U := transcendenceSet E L
  let f : E →ₐ[K] L := IsScalarTower.toAlgHom K E L
  have hSU : _root_.AlgebraicIndependent K
      (Sum.elim ((↑) : U → L) (algebraMap E L ∘ ((↑) : S → E))) :=
    (algebraicIndependent_transcendenceSet K E).sumElim_comp
      (algebraicIndependent_transcendenceSet E L)
  refine of_algebraicIndependent hSU ?_
  rw [_root_.eq_top_iff]
  rintro z -
  let W := Set.range (Sum.elim ((↑) : U → L) (algebraMap E L ∘ ((↑) : S → E)))
  have hE_le : f.fieldRange ≤ _root_.IntermediateField.adjoin K W := by
    rw [AlgHom.fieldRange_eq_map, ← adjoin_transcendenceSet_eq_top K E,
      _root_.IntermediateField.adjoin_map]
    refine _root_.IntermediateField.adjoin.mono K _ _ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨Sum.inr ⟨s, hs⟩, rfl⟩
  have hU_sub : U ⊆ (_root_.IntermediateField.adjoin K W : Set L) := fun u hu ↦
    _root_.IntermediateField.subset_adjoin K W ⟨Sum.inl ⟨u, hu⟩, rfl⟩
  have htop_L :
      (_root_.IntermediateField.adjoin E U).restrictScalars K ≤
        _root_.IntermediateField.adjoin K W := by
    change (_root_.IntermediateField.adjoin E U : Set L) ⊆ _root_.IntermediateField.adjoin K W
    rw [_root_.IntermediateField.adjoin_subset_adjoin_iff]
    exact ⟨hE_le, hU_sub⟩
  have hz : z ∈ (_root_.IntermediateField.adjoin E U).restrictScalars K := by
    rw [adjoin_transcendenceSet_eq_top E L]
    trivial
  exact htop_L hz

/-- If `L / K` is purely transcendental and `D` is any commutative integral domain over `K`, then
the tensor product `L ⊗[K] D` is an integral domain. -/
theorem Algebra.IsPurelyTranscendental.isDomain_tensorProduct (K L D : Type*)
    [Field K] [Field L] [Algebra K L] [Algebra.IsPurelyTranscendental K L]
    [CommRing D] [IsDomain D] [Algebra K D] :
    IsDomain (L ⊗[K] D) :=
  (_root_.Algebra.TensorProduct.congr (algEquivFractionRing K L)
      (_root_.AlgEquiv.refl : D ≃ₐ[K] D)).symm
    |>.toMulEquiv.isDomain

/-- Every purely transcendental field extension `L / K` is separably generated. -/
theorem Algebra.IsPurelyTranscendental.isSeparablyGenerated (K L : Type*)
    [Field K] [Field L] [Algebra K L] [Algebra.IsPurelyTranscendental K L] :
    _root_.Algebra.IsSeparablyGenerated K L := by
  refine ⟨⟨transcendenceSet K L, isTranscendenceBasis_transcendenceSet K L, ?_⟩⟩
  rw [adjoin_transcendenceSet_eq_top]
  exact _root_.Algebra.IsSeparable.of_equiv_equiv _root_.IntermediateField.topEquiv.symm.toRingEquiv
    (RingEquiv.refl L) (by ext; rfl)

/-- Every purely transcendental field extension `L / K` is geometrically reduced over `K`. -/
theorem Algebra.IsPurelyTranscendental.isGeometricallyReduced (K L : Type*)
    [Field K] [Field L] [Algebra K L] [Algebra.IsPurelyTranscendental K L] :
    _root_.Algebra.IsGeometricallyReduced K L := by
  rw [_root_.Algebra.isGeometricallyReduced_field_iff]
  have : IsDomain (L ⊗[K] AlgebraicClosure K) :=
    isDomain_tensorProduct K L (AlgebraicClosure K)
  have : IsDomain (AlgebraicClosure K ⊗[K] L) :=
    (_root_.Algebra.TensorProduct.comm K (AlgebraicClosure K) L).toMulEquiv.isDomain
  infer_instance

/-- Every purely transcendental field extension `L / K` is transcendentally separable (every
finitely generated intermediate field of `L / K` is separably generated over `K`). -/
theorem Algebra.IsPurelyTranscendental.isTranscendentalSeparable
    (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsPurelyTranscendental K L] :
    _root_.Algebra.IsTranscendentalSeparable K L := by
  refine ⟨fun E _ ↦ ?_⟩
  have : _root_.Algebra.IsGeometricallyReduced K L := isGeometricallyReduced K L
  have : _root_.Algebra.IsGeometricallyReduced K E :=
    _root_.Algebra.IsGeometricallyReduced.of_injective E.val E.val.injective
  obtain ⟨s, hs, hsep⟩ :=
    TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced K E
  exact ⟨⟨(s : Set E), hs, hsep⟩⟩

/-- Every purely transcendental field extension `L / K` is formally smooth over `K`. -/
theorem Algebra.IsPurelyTranscendental.formallySmooth (K L : Type*)
    [Field K] [Field L] [Algebra K L] [Algebra.IsPurelyTranscendental K L] :
    _root_.Algebra.FormallySmooth K L :=
  _root_.Algebra.FormallySmooth.of_algebraicIndependent (algebraicIndependent_transcendenceSet K L)
    (by rw [Subtype.range_val, adjoin_transcendenceSet_eq_top])

/-- The base field `K` is relatively algebraically closed in every multivariate rational function
field `FractionRing (MvPolynomial ι K)`. -/
theorem MvPolynomial.algebraicClosure_fractionRing_eq_bot (K ι : Type*) [Field K] :
    algebraicClosure K (FractionRing (_root_.MvPolynomial ι K)) = ⊥ :=
  TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct (AlgebraicClosure K)

/-- For any algebraically independent family `X : ι → Ω` over `K`, the relative algebraic closure
of `K` in `IntermediateField.adjoin K (Set.range X)` is `⊥`. -/
theorem IntermediateField.algebraicClosure_adjoin_range_eq_bot
    {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω] {X : ι → Ω}
    (hX : _root_.AlgebraicIndependent K X) :
    algebraicClosure K ↥(_root_.IntermediateField.adjoin K (Set.range X)) = ⊥ := by
  rw [← algebraicClosure.map_eq_of_algEquiv hX.aevalEquivField,
    MvPolynomial.algebraicClosure_fractionRing_eq_bot, _root_.IntermediateField.map_bot]

/-- In any purely transcendental field extension `L / K`, the relative algebraic closure of `K` in
`L` is `⊥`. -/
theorem Algebra.IsPurelyTranscendental.algebraicClosure_eq_bot (K L : Type*)
    [Field K] [Field L] [Algebra K L] [Algebra.IsPurelyTranscendental K L] :
    algebraicClosure K L = ⊥ := by
  rw [← algebraicClosure.map_eq_of_algEquiv (algEquivFractionRing K L),
    MvPolynomial.algebraicClosure_fractionRing_eq_bot, _root_.IntermediateField.map_bot]

/-- In any purely transcendental field extension `L / K`, the base field `K` is integrally closed
in `L`. -/
theorem Algebra.IsPurelyTranscendental.isIntegrallyClosedIn (K L : Type*)
    [Field K] [Field L] [Algebra K L] [Algebra.IsPurelyTranscendental K L] :
    IsIntegrallyClosedIn K L := by
  rw [← IsIntegrallyClosedIn.integralClosure_eq_bot_iff L (algebraMap K L).injective,
    ← algebraicClosure_toSubalgebra, algebraicClosure_eq_bot K L,
    _root_.IntermediateField.bot_toSubalgebra]

/-- In any field tower `K / E / M` with `M / E` purely transcendental, the relative algebraic
closure of `K` in `M` equals the image of `algebraicClosure K E` along `algebraMap E M`. -/
theorem Algebra.IsPurelyTranscendental.map_algebraicClosure_eq (K E M : Type*)
    [Field K] [Field E] [Field M] [Algebra K E] [Algebra E M] [Algebra K M]
    [IsScalarTower K E M] [Algebra.IsPurelyTranscendental E M] :
    (algebraicClosure K E).map (IsScalarTower.toAlgHom K E M) = algebraicClosure K M :=
  algebraicClosure.map_eq_of_algebraicClosure_eq_bot K (algebraicClosure_eq_bot E M)

/-- A field extension `L / K` is simultaneously purely transcendental and algebraic if and only if
`algebraMap K L` is surjective. -/
theorem Algebra.isPurelyTranscendental_and_isAlgebraic_iff (K L : Type*)
    [Field K] [Field L] [Algebra K L] :
    Algebra.IsPurelyTranscendental K L ∧ _root_.Algebra.IsAlgebraic K L ↔
      Function.Surjective (algebraMap K L) := by
  refine ⟨fun ⟨hpt, halg⟩ y ↦ ?_, fun hsurj ↦ ?_⟩
  · have htop : algebraicClosure K L = ⊤ := (algebraicClosure.eq_top_iff K L).mpr halg
    have hbot : (⊤ : _root_.IntermediateField K L) = ⊥ :=
      htop.symm.trans (hpt.algebraicClosure_eq_bot K L)
    exact _root_.IntermediateField.mem_bot.mp (hbot ▸ _root_.IntermediateField.mem_top)
  · let e : K ≃ₐ[K] L :=
      _root_.AlgEquiv.ofBijective (_root_.Algebra.ofId K L) ⟨(algebraMap K L).injective, hsurj⟩
    exact ⟨AlgEquiv.isPurelyTranscendental e, e.isAlgebraic⟩

end StructuralProperties

section LurothAndNonDescent

/-- By Lüroth's theorem, every intermediate field `E` of the univariate rational function field
`RatFunc K / K` is purely transcendental over `K`. -/
theorem RatFunc.isPurelyTranscendental_intermediateField {K : Type*} [Field K]
    (E : _root_.IntermediateField K (_root_.RatFunc K)) :
    Algebra.IsPurelyTranscendental K E := by
  by_cases hE : E = ⊥
  · subst hE
    exact AlgEquiv.isPurelyTranscendental
      (_root_.IntermediateField.botEquiv K (_root_.RatFunc K)).symm
  · exact AlgEquiv.isPurelyTranscendental (_root_.RatFunc.Luroth.algEquiv hE)

/-- In `RatFunc K`, the intermediate field `K⟮X ^ 2⟯` generated by the square of the indeterminate
is purely transcendental over `K`. -/
theorem RatFunc.isPurelyTranscendental_adjoin_X_sq (K : Type*) [Field K] :
    Algebra.IsPurelyTranscendental K ↥K⟮(_root_.RatFunc.X : _root_.RatFunc K) ^ 2⟯ :=
  RatFunc.isPurelyTranscendental_intermediateField K⟮(_root_.RatFunc.X : _root_.RatFunc K) ^ 2⟯

/-- The degree `[RatFunc K : K⟮X ^ 2⟯]` equals `2` over every field `K`. -/
theorem RatFunc.finrank_over_adjoin_X_sq (K : Type*) [Field K] :
    Module.finrank ↥K⟮(_root_.RatFunc.X : _root_.RatFunc K) ^ 2⟯ (_root_.RatFunc K) = 2 := by
  rw [← _root_.RatFunc.algebraMap_X, ← map_pow, _root_.RatFunc.finrank_eq_max_natDegree,
    _root_.RatFunc.num_algebraMap, _root_.RatFunc.denom_algebraMap, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_one, Nat.max_zero]

/-- Failure of upper-step descent for pure transcendence: `RatFunc K` is not purely transcendental
over `K⟮X ^ 2⟯`, even though both `RatFunc K / K` and `K⟮X ^ 2⟯ / K` are purely transcendental. -/
theorem RatFunc.not_isPurelyTranscendental_over_adjoin_X_sq (K : Type*) [Field K] :
    ¬ Algebra.IsPurelyTranscendental
      ↥K⟮(_root_.RatFunc.X : _root_.RatFunc K) ^ 2⟯ (_root_.RatFunc K) := by
  intro hpt
  let E := K⟮(_root_.RatFunc.X : _root_.RatFunc K) ^ 2⟯
  have hfin : Module.finrank ↥E (_root_.RatFunc K) = 2 := RatFunc.finrank_over_adjoin_X_sq K
  have : FiniteDimensional ↥E (_root_.RatFunc K) :=
    Module.finite_of_finrank_pos (by omega)
  have hsurj : Function.Surjective (algebraMap ↥E (_root_.RatFunc K)) :=
    (Algebra.isPurelyTranscendental_and_isAlgebraic_iff ↥E (_root_.RatFunc K)).mp
      ⟨hpt, inferInstance⟩
  let e : ↥E ≃ₐ[↥E] _root_.RatFunc K :=
    _root_.AlgEquiv.ofBijective (_root_.Algebra.ofId ↥E (_root_.RatFunc K))
      ⟨(algebraMap ↥E (_root_.RatFunc K)).injective, hsurj⟩
  have h1 : Module.finrank ↥E (_root_.RatFunc K) = 1 := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
  omega

/-- Over every field `K`, `RatFunc K / K` is a strictly nontrivial purely transcendental field
extension (`algebraMap K (RatFunc K)` is not surjective). -/
theorem Algebra.exists_nontrivial_isPurelyTranscendental (K : Type*) [Field K] :
    ¬ Function.Surjective (algebraMap K (_root_.RatFunc K)) ∧
      Algebra.IsPurelyTranscendental K (_root_.RatFunc K) := by
  refine ⟨fun hsurj ↦ ?_, inferInstance⟩
  obtain ⟨c, hc⟩ := hsurj _root_.RatFunc.X
  exact _root_.RatFunc.transcendental_X (hc ▸ isAlgebraic_algebraMap c)

/-- Over every field `K`, there exists an intermediate field `E` of `RatFunc K / K` with
`⊥ < E < ⊤` such that `E / K` is purely transcendental while `RatFunc K / E` is not purely
transcendental. -/
theorem Algebra.exists_nontrivial_not_isPurelyTranscendental (K : Type*) [Field K] :
    ∃ E : _root_.IntermediateField K (_root_.RatFunc K),
      ⊥ < E ∧ E < ⊤ ∧ Algebra.IsPurelyTranscendental K E ∧
        ¬ Algebra.IsPurelyTranscendental E (_root_.RatFunc K) := by
  refine ⟨K⟮(_root_.RatFunc.X : _root_.RatFunc K) ^ 2⟯, RatFunc.bot_lt_adjoin_X_sq K,
    lt_top_iff_ne_top.mpr fun htop ↦ ?_, RatFunc.isPurelyTranscendental_adjoin_X_sq K,
    RatFunc.not_isPurelyTranscendental_over_adjoin_X_sq K⟩
  have hfin := RatFunc.finrank_over_adjoin_X_sq K
  rw [htop, _root_.IntermediateField.finrank_top] at hfin
  omega

end LurothAndNonDescent

end PaperLib
