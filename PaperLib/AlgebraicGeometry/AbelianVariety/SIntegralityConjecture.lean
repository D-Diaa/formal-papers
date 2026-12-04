/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero

/-!
# Ih's S-Integrality Conjecture for Abelian Varieties

This module formalizes **Su-ion Ih's `S`-integrality conjecture for abelian varieties** as a
proposition-level open conjecture under standard Lean axioms, following the Mathlib
`RiemannHypothesis` pattern: for a number field `k`, a finite set `S` of finite places of `k`, an
abelian variety `A / k`, a proper `O_{k, S}`-model `(𝒜, f𝒜, incl)`, and an effective Weil divisor
`D ≥ 0` on `A_{\overline{k}}` having at least one irreducible component that is not a translate of
an abelian subvariety by a torsion point, the set of torsion points of `A(\overline{k})` whose
Zariski closures in `𝒜` are disjoint from `\overline{D}` is not Zariski dense in
`A_{\overline{k}}`.

## Main definitions

In `namespace TauCeti.AlgebraicGeometry.AbelianVariety`:

* `IsTorsionTranslateOfAbelianSubvariety`: predicate asserting that a prime divisor
  (codimension-one point) on an abelian variety `A / K` is a translate of the image of an abelian
  subvariety `B ⟶ A` by a `K`-rational torsion point.
* `ihSIntegralityConjectureFor`: object-wise `S`-integrality conjecture `Prop` for a fixed tuple
  `(k, S, A, 𝒜, f𝒜, incl, D)`.
* `ihSIntegralityConjecture`: global quantified `S`-integrality conjecture `Prop` over all number
  fields `k`, place sets `S`, abelian varieties `A / k`, proper `O_{k, S}`-models `(𝒜, f𝒜, incl)`,
  and Weil divisors `D`.

## Main results

* `isTorsionTranslateOfAbelianSubvariety_def`, `isTorsionTranslateOfAbelianSubvariety_iff`,
  `ihSIntegralityConjectureFor_def`, `ihSIntegralityConjectureFor_iff`,
  `ihSIntegralityConjecture_def`, `ihSIntegralityConjecture_iff`: definitional unfoldings and
  equivalences for the conjecture predicates.
* `ihSIntegralityConjectureFor_of_divisor_eq_zero`, `ihSIntegralityConjectureFor_of_not_finite`:
  unconditional base cases (under standard Lean axioms) when `D = 0` or `¬ S.Finite`.
* `ihSIntegralityConjecture.for`, `not_closure_torsion_disjoint_eq_univ`: conditional
  instantiations of `ihSIntegralityConjecture` proved under standard Lean axioms.
* `witness_ihSIntegralityConjectureFor_trivial_zero`,
  `witness_trivial_torsion_dense_without_component_hyp`: positive base witness and sharpness
  counterexample showing the necessity of a non-torsion-translate divisor component on
  `AbelianVariety.trivial ℚ`.

## References

* M. Baker, S. Ih, and R. Rumely, *A finiteness property of torsion points*, Algebra & Number
  Theory **2** (2008), no. 2, 217–248, `doi:10.2140/ant.2008.2.217`.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2001,
  `doi:10.1017/cbo9780511542879`.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics, Springer, 2000, `doi:10.1007/978-1-4612-1210-2`.
* B. Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics **186**, American
  Mathematical Society, 2017, `doi:10.1090/gsm/186`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

/-- A prime divisor (codimension-one point `x`) on an abelian variety `A` over a field `K` is a
translate of an abelian subvariety by a torsion point if there exist an abelian variety `B / K`, a
closed-immersion homomorphism `j : B ⟶ A`, and a `K`-rational torsion point `τ` of `A` whose
`τ`-translate of `j(B)` has Zariski closure equal to `closure {(x : A.toScheme)}`. -/
@[expose]
def IsTorsionTranslateOfAbelianSubvariety {K : Type u} [Field K] (A : AbelianVariety K)
    (x : CodimensionOnePoint A.toScheme) : Prop :=
  ∃ (B : AbelianVariety K) (j : B ⟶ A)
    (τ : Spec (.of K) ⟶ A.toScheme) (hτ : τ ≫ A.toOver.hom = 𝟙 _),
    IsClosedImmersion (AbelianVariety.Hom.toSchemeHom j) ∧
    (∃ n : ℕ, 0 < n ∧
      τ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A n) = A.zeroSection) ∧
    closure (Set.range (CartesianMonoidalCategory.lift (AbelianVariety.Hom.toOverHom j)
      (Over.homMk B.toOver.hom (by simp) ≫
        (Over.homMk τ (by simpa using hτ) : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)) ≫
      μ[A.toOver]).left.base) = closure {(x : A.toScheme)}

/-- Definitional unfolding of `IsTorsionTranslateOfAbelianSubvariety`. -/
theorem isTorsionTranslateOfAbelianSubvariety_def {K : Type u} [Field K] (A : AbelianVariety K)
    (x : CodimensionOnePoint A.toScheme) :
    IsTorsionTranslateOfAbelianSubvariety A x =
      (∃ (B : AbelianVariety K) (j : B ⟶ A)
        (τ : Spec (.of K) ⟶ A.toScheme) (hτ : τ ≫ A.toOver.hom = 𝟙 _),
        IsClosedImmersion (AbelianVariety.Hom.toSchemeHom j) ∧
        (∃ n : ℕ, 0 < n ∧
          τ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A n) = A.zeroSection) ∧
        closure (Set.range (CartesianMonoidalCategory.lift (AbelianVariety.Hom.toOverHom j)
          (Over.homMk B.toOver.hom (by simp) ≫
            (Over.homMk τ (by simpa using hτ) : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)) ≫
          μ[A.toOver]).left.base) = closure {(x : A.toScheme)}) := rfl

/-- Characterization of `IsTorsionTranslateOfAbelianSubvariety`. -/
theorem isTorsionTranslateOfAbelianSubvariety_iff {K : Type u} [Field K] (A : AbelianVariety K)
    (x : CodimensionOnePoint A.toScheme) :
    IsTorsionTranslateOfAbelianSubvariety A x ↔
      ∃ (B : AbelianVariety K) (j : B ⟶ A)
        (τ : Spec (.of K) ⟶ A.toScheme) (hτ : τ ≫ A.toOver.hom = 𝟙 _),
        IsClosedImmersion (AbelianVariety.Hom.toSchemeHom j) ∧
        (∃ n : ℕ, 0 < n ∧
          τ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A n) = A.zeroSection) ∧
        closure (Set.range (CartesianMonoidalCategory.lift (AbelianVariety.Hom.toOverHom j)
          (Over.homMk B.toOver.hom (by simp) ≫
            (Over.homMk τ (by simpa using hτ) : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)) ≫
          μ[A.toOver]).left.base) = closure {(x : A.toScheme)} :=
  Iff.rfl

section IhFor

variable (k : Type u) [Field k] [NumberField k]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)))
  (A : AbelianVariety k) (𝒜 : Scheme.{u}) (f𝒜 : 𝒜 ⟶ Spec (.of (S.integer k)))
  (incl : A.toScheme ⟶ 𝒜)
  (D : SchemeWeilDivisor (A.baseChange (AlgebraicClosure k)).toScheme)

include k S A 𝒜 f𝒜 incl D

/-- Object-wise `S`-integrality conjecture for an abelian variety `A` over a number field `k`, a
proper `O_{k, S}`-model `(𝒜, f𝒜, incl)`, and an effective Weil divisor `D` on `A_{\overline{k}}`:
whenever `S` is finite, `f𝒜` is proper, `(𝒜, incl)` pulls back to `A`, `0 ≤ D`, and `D` has a
component not equal to a torsion translate of an abelian subvariety, the torsion points of
`A(\overline{k})` whose closures in `𝒜` are disjoint from `\overline{D}` are not Zariski dense
in `A_{\overline{k}}`. -/
@[expose]
def ihSIntegralityConjectureFor : Prop :=
  let kbar := AlgebraicClosure k; let Abar := A.baseChange kbar
  let π_bar : Abar.toScheme ⟶ A.toScheme :=
    eqToHom (AbelianVariety.baseChange_toScheme A kbar) ≫
      Limits.pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k kbar)))
  let D_cl : Set 𝒜 := closure ((π_bar ≫ incl).base ''
    ((fun y : CodimensionOnePoint Abar.toScheme ↦ (y : Abar.toScheme)) ''
      (D.support : Set (CodimensionOnePoint Abar.toScheme))))
  S.Finite → IsProper f𝒜 → IsPullback incl A.toOver.hom f𝒜
    (Spec.map (CommRingCat.ofHom (algebraMap (S.integer k) k))) → 0 ≤ D →
  (∃ x ∈ D.support, ¬ IsTorsionTranslateOfAbelianSubvariety Abar x) →
  closure { p : Abar.toScheme |
    ∃ (ξ : Spec (.of kbar) ⟶ Abar.toScheme), ξ ≫ Abar.toOver.hom = 𝟙 _ ∧
      p = ξ (IsLocalRing.closedPoint kbar) ∧ (∃ n : ℕ, 0 < n ∧
        ξ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy Abar n) = Abar.zeroSection) ∧
      Disjoint (closure {(π_bar ≫ incl).base p}) D_cl } ≠ Set.univ

/-- Definitional unfolding of `ihSIntegralityConjectureFor`. -/
theorem ihSIntegralityConjectureFor_def :
    ihSIntegralityConjectureFor k S A 𝒜 f𝒜 incl D =
      (let kbar := AlgebraicClosure k; let Abar := A.baseChange kbar
      let π_bar : Abar.toScheme ⟶ A.toScheme :=
        eqToHom (AbelianVariety.baseChange_toScheme A kbar) ≫
          Limits.pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k kbar)))
      let D_cl : Set 𝒜 := closure ((π_bar ≫ incl).base ''
        ((fun y : CodimensionOnePoint Abar.toScheme ↦ (y : Abar.toScheme)) ''
          (D.support : Set (CodimensionOnePoint Abar.toScheme))))
      S.Finite → IsProper f𝒜 → IsPullback incl A.toOver.hom f𝒜
        (Spec.map (CommRingCat.ofHom (algebraMap (S.integer k) k))) → 0 ≤ D →
      (∃ x ∈ D.support, ¬ IsTorsionTranslateOfAbelianSubvariety Abar x) →
      closure { p : Abar.toScheme |
        ∃ (ξ : Spec (.of kbar) ⟶ Abar.toScheme), ξ ≫ Abar.toOver.hom = 𝟙 _ ∧
          p = ξ (IsLocalRing.closedPoint kbar) ∧ (∃ n : ℕ, 0 < n ∧
            ξ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy Abar n) =
              Abar.zeroSection) ∧
          Disjoint (closure {(π_bar ≫ incl).base p}) D_cl } ≠ Set.univ) := rfl

/-- Characterization of `ihSIntegralityConjectureFor`. -/
theorem ihSIntegralityConjectureFor_iff :
    ihSIntegralityConjectureFor k S A 𝒜 f𝒜 incl D ↔
      (let kbar := AlgebraicClosure k; let Abar := A.baseChange kbar
      let π_bar : Abar.toScheme ⟶ A.toScheme :=
        eqToHom (AbelianVariety.baseChange_toScheme A kbar) ≫
          Limits.pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k kbar)))
      let D_cl : Set 𝒜 := closure ((π_bar ≫ incl).base ''
        ((fun y : CodimensionOnePoint Abar.toScheme ↦ (y : Abar.toScheme)) ''
          (D.support : Set (CodimensionOnePoint Abar.toScheme))))
      S.Finite → IsProper f𝒜 → IsPullback incl A.toOver.hom f𝒜
        (Spec.map (CommRingCat.ofHom (algebraMap (S.integer k) k))) → 0 ≤ D →
      (∃ x ∈ D.support, ¬ IsTorsionTranslateOfAbelianSubvariety Abar x) →
      closure { p : Abar.toScheme |
        ∃ (ξ : Spec (.of kbar) ⟶ Abar.toScheme), ξ ≫ Abar.toOver.hom = 𝟙 _ ∧
          p = ξ (IsLocalRing.closedPoint kbar) ∧ (∃ n : ℕ, 0 < n ∧
            ξ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy Abar n) =
              Abar.zeroSection) ∧
          Disjoint (closure {(π_bar ≫ incl).base p}) D_cl } ≠ Set.univ) :=
  Iff.rfl

end IhFor

/-- Global `S`-integrality conjecture for abelian varieties: for every number field `k`, finite
set `S` of finite places of `k`, abelian variety `A / k`, proper `O_{k, S}`-model `(𝒜, f𝒜, incl)`,
and effective Weil divisor `D` on `A_{\overline{k}}` having at least one component not a torsion
translate of an abelian subvariety, the set of torsion points of `A(\overline{k})` whose closures
in `𝒜` are disjoint from `\overline{D}` is not Zariski dense in `A_{\overline{k}}`. -/
@[expose]
def ihSIntegralityConjecture : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)))
    (A : AbelianVariety k) (𝒜 : Scheme.{u}) (f𝒜 : 𝒜 ⟶ Spec (.of (S.integer k)))
    (incl : A.toScheme ⟶ 𝒜)
    (D : SchemeWeilDivisor (A.baseChange (AlgebraicClosure k)).toScheme),
    ihSIntegralityConjectureFor k S A 𝒜 f𝒜 incl D

/-- Definitional unfolding of `ihSIntegralityConjecture`. -/
theorem ihSIntegralityConjecture_def :
    ihSIntegralityConjecture.{u} =
      (∀ (k : Type u) [Field k] [NumberField k]
        (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)))
        (A : AbelianVariety k) (𝒜 : Scheme.{u}) (f𝒜 : 𝒜 ⟶ Spec (.of (S.integer k)))
        (incl : A.toScheme ⟶ 𝒜)
        (D : SchemeWeilDivisor (A.baseChange (AlgebraicClosure k)).toScheme),
        ihSIntegralityConjectureFor k S A 𝒜 f𝒜 incl D) := rfl

/-- Characterization of `ihSIntegralityConjecture`. -/
theorem ihSIntegralityConjecture_iff :
    ihSIntegralityConjecture.{u} ↔
      (∀ (k : Type u) [Field k] [NumberField k]
        (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)))
        (A : AbelianVariety k) (𝒜 : Scheme.{u}) (f𝒜 : 𝒜 ⟶ Spec (.of (S.integer k)))
        (incl : A.toScheme ⟶ 𝒜)
        (D : SchemeWeilDivisor (A.baseChange (AlgebraicClosure k)).toScheme),
        ihSIntegralityConjectureFor k S A 𝒜 f𝒜 incl D) :=
  Iff.rfl

section BaseCasesAndConditional

/-- Unconditional base case under standard Lean axioms: the object-wise `S`-integrality conjecture
holds whenever the Weil divisor `D` is zero (its support is empty, so no non-torsion-translate
component exists). -/
@[simp]
theorem ihSIntegralityConjectureFor_of_divisor_eq_zero (k : Type u) [Field k] [NumberField k]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)))
    (A : AbelianVariety k) (𝒜 : Scheme.{u}) (f𝒜 : 𝒜 ⟶ Spec (.of (S.integer k)))
    (incl : A.toScheme ⟶ 𝒜) :
    ihSIntegralityConjectureFor k S A 𝒜 f𝒜 incl 0 := by
  intro _ _ _ _ ⟨x, hx, _⟩
  simp at hx

/-- Unconditional vacuous case under standard Lean axioms: if `S` is infinite,
`ihSIntegralityConjectureFor` holds. -/
theorem ihSIntegralityConjectureFor_of_not_finite (k : Type u) [Field k] [NumberField k]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)))
    (A : AbelianVariety k) (𝒜 : Scheme.{u}) (f𝒜 : 𝒜 ⟶ Spec (.of (S.integer k)))
    (incl : A.toScheme ⟶ 𝒜)
    (D : SchemeWeilDivisor (A.baseChange (AlgebraicClosure k)).toScheme)
    (hS : ¬ S.Finite) :
    ihSIntegralityConjectureFor k S A 𝒜 f𝒜 incl D :=
  fun hfin ↦ False.elim (hS hfin)

/-- Instantiation of the global `ihSIntegralityConjecture` at a given tuple
`(k, S, A, 𝒜, f𝒜, incl, D)`, proved under standard Lean axioms. -/
theorem ihSIntegralityConjecture.for (h : ihSIntegralityConjecture.{u})
    (k : Type u) [Field k] [NumberField k]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)))
    (A : AbelianVariety k) (𝒜 : Scheme.{u}) (f𝒜 : 𝒜 ⟶ Spec (.of (S.integer k)))
    (incl : A.toScheme ⟶ 𝒜)
    (D : SchemeWeilDivisor (A.baseChange (AlgebraicClosure k)).toScheme) :
    ihSIntegralityConjectureFor k S A 𝒜 f𝒜 incl D :=
  h k S A 𝒜 f𝒜 incl D

/-- Conditional consequence of `ihSIntegralityConjecture` under standard Lean axioms: under the
conjecture and its hypotheses on `(k, S, A, 𝒜, f𝒜, incl, D)`, the Zariski closure of the
`D`-disjoint torsion locus in `A_{\overline{k}}` is strictly smaller than `Set.univ`. -/
theorem not_closure_torsion_disjoint_eq_univ (h : ihSIntegralityConjecture.{u})
    {k : Type u} [Field k] [NumberField k]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k))}
    {A : AbelianVariety k} {𝒜 : Scheme.{u}} {f𝒜 : 𝒜 ⟶ Spec (.of (S.integer k))}
    {incl : A.toScheme ⟶ 𝒜}
    {D : SchemeWeilDivisor (A.baseChange (AlgebraicClosure k)).toScheme}
    (hS : S.Finite)
    (hf𝒜 : IsProper f𝒜)
    (hpb : IsPullback incl A.toOver.hom f𝒜
      (Spec.map (CommRingCat.ofHom (algebraMap (S.integer k) k))))
    (hD_eff : 0 ≤ D)
    (hD_comp : ∃ x ∈ D.support,
      ¬ IsTorsionTranslateOfAbelianSubvariety (A.baseChange (AlgebraicClosure k)) x) :
    let kbar := AlgebraicClosure k; let Abar := A.baseChange kbar
    let π_bar : Abar.toScheme ⟶ A.toScheme :=
      eqToHom (AbelianVariety.baseChange_toScheme A kbar) ≫
        Limits.pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap k kbar)))
    let D_cl : Set 𝒜 := closure ((π_bar ≫ incl).base ''
      ((fun y : CodimensionOnePoint Abar.toScheme ↦ (y : Abar.toScheme)) ''
        (D.support : Set (CodimensionOnePoint Abar.toScheme))))
    closure { p : Abar.toScheme |
      ∃ (ξ : Spec (.of kbar) ⟶ Abar.toScheme), ξ ≫ Abar.toOver.hom = 𝟙 _ ∧
        p = ξ (IsLocalRing.closedPoint kbar) ∧ (∃ n : ℕ, 0 < n ∧
          ξ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy Abar n) = Abar.zeroSection) ∧
        Disjoint (closure {(π_bar ≫ incl).base p}) D_cl } ≠ Set.univ :=
  h k S A 𝒜 f𝒜 incl D hS hf𝒜 hpb hD_eff hD_comp

end BaseCasesAndConditional

section Witnesses

/-- Positive base witness: on the trivial abelian variety `AbelianVariety.trivial ℚ` over `ℚ`
with the canonical `ℤ = ∅.integer ℚ` model `Spec ℤ` and divisor `D = 0`,
`ihSIntegralityConjectureFor` holds unconditionally. -/
theorem witness_ihSIntegralityConjectureFor_trivial_zero :
    let S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) := ∅
    let A := AbelianVariety.trivial ℚ
    let 𝒜 := Spec (.of (S.integer ℚ))
    let incl : A.toScheme ⟶ 𝒜 :=
      A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (S.integer ℚ) ℚ))
    ihSIntegralityConjectureFor ℚ S A 𝒜 (𝟙 𝒜) incl 0 :=
  ihSIntegralityConjectureFor_of_divisor_eq_zero ℚ ∅ (AbelianVariety.trivial ℚ)
    (Spec (.of ((∅ : Set _).integer ℚ))) (𝟙 _) _

/-- Sharpness witness for the divisor-component hypothesis: on `AbelianVariety.trivial ℚ` with
`D = 0`, all hypotheses except `(∃ x ∈ D.support, ¬ IsTorsionTranslateOfAbelianSubvariety Abar x)`
hold, yet the `D`-disjoint torsion locus has Zariski closure equal to `Set.univ`. -/
theorem witness_trivial_torsion_dense_without_component_hyp :
    let kbar := AlgebraicClosure ℚ
    let A := AbelianVariety.trivial ℚ
    let Abar := A.baseChange kbar
    let S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) := ∅
    let 𝒜 := Spec (.of (S.integer ℚ))
    let incl : A.toScheme ⟶ 𝒜 :=
      A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (S.integer ℚ) ℚ))
    let π_bar : Abar.toScheme ⟶ A.toScheme :=
      eqToHom (AbelianVariety.baseChange_toScheme A kbar) ≫
        Limits.pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap ℚ kbar)))
    let D_cl : Set 𝒜 := closure ((π_bar ≫ incl).base ''
      ((fun y : CodimensionOnePoint Abar.toScheme ↦ (y : Abar.toScheme)) ''
        ((0 : SchemeWeilDivisor Abar.toScheme).support :
          Set (CodimensionOnePoint Abar.toScheme))))
    closure { p : Abar.toScheme |
      ∃ (ξ : Spec (.of kbar) ⟶ Abar.toScheme), ξ ≫ Abar.toOver.hom = 𝟙 _ ∧
        p = ξ (IsLocalRing.closedPoint kbar) ∧ (∃ n : ℕ, 0 < n ∧
          ξ ≫ AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy Abar n) = Abar.zeroSection) ∧
        Disjoint (closure {(π_bar ≫ incl).base p}) D_cl } = Set.univ := by
  intro kbar A Abar S 𝒜 incl π_bar D_cl
  have hdim : Abar.dim = 0 := AbelianVariety.dim_baseChange_trivial (K := ℚ) kbar
  have hD_empty : D_cl = ∅ := by
    simp [D_cl]
  ext p
  simp only [Set.mem_univ, iff_true]
  apply subset_closure
  have hs := (AbelianVariety.surjective_zeroSection_iff Abar).mpr hdim
  rw [surjective_iff] at hs
  obtain ⟨q, rfl⟩ := hs p
  refine ⟨Abar.zeroSection, Abar.zeroSection_comp_toOver_hom, ?_, ⟨1, one_pos, ?_⟩, ?_⟩
  · exact congrArg Abar.zeroSection.base (Subsingleton.elim q (IsLocalRing.closedPoint kbar))
  · rw [AbelianVariety.mulBy_eq_id_of_dim_eq_zero hdim,
      AbelianVariety.Hom.toSchemeHom_id, Category.comp_id]
  · rw [hD_empty]
    exact Set.disjoint_empty _

end Witnesses

end TauCeti.AlgebraicGeometry.AbelianVariety
