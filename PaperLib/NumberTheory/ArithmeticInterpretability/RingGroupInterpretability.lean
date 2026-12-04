module

public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import PaperLib.NumberTheory.ArithmeticInterpretability.InjectiveInterpretation

import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitarInterpretation
import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink

/-!
# Unconditional Base Cases and Countable Smallness Reductions in Arithmetic Interpretability

This module provides shared model-theoretic group structure wrapping, unconditional arithmetic
interpretability base cases under standard Lean axioms, and countable small-universe isomorphism
reductions for algebraic number fields, finitely generated integral domains, and finitely generated
solvable groups:
1. **Scoped First-Order Group Structure**: `instGroupLanguageStructure` wraps
   `TauCeti.Group.structureOfGroup` inside `PaperLib.NumberTheory.ArithmeticInterpretability` as an
   `@[instance_reducible]` scoped instance for `FirstOrder.Language.group`.
2. **Unconditional Base Cases**:
   - `injectiveEmptyInterpretable_int_ringOfIntegers_rat` and
     `interpretable_int_ringOfIntegers_rat`: injective $\emptyset$-interpretability and
     parameterized interpretability of $\mathbb{Z}$ in `NumberField.RingOfIntegers ℚ`.
   - `unconditional_polynomial_int_interpretability`: infinitude, finite ring generation, and
     parameterized interpretability of $\mathbb{Z}$ in `Polynomial ℤ` over `{Polynomial.X}`.
   - `BaumslagSolitarOne.isInjectiveInterpretableIn_int_bs1`,
     `BaumslagSolitarOne.injectiveInterpretable_int_bs1`,
     `BaumslagSolitarOne.isInjectiveInterpretableIn_ringOfIntegers_bs1`, and
     `BaumslagSolitarOne.injectiveInterpretable_ringOfIntegers_bs1`: injective parameterized
     interpretability of $\mathbb{Z}$ and `NumberField.RingOfIntegers K` in `BaumslagSolitarOne k`
     for every $k > 1$.
3. **Countable Smallness Reductions**:
   - `exists_small_numberField_ringEquiv`: ring isomorphism from a universe-`0` algebraic number
     field `K₀ : Type` to any algebraic number field `K : Type u`.
   - `exists_small_fg_domain_ringEquiv`: ring isomorphism from a universe-`0` infinite finitely
     generated commutative integral domain `R₀ : Type` to any `R : Type u`.
   - `exists_small_fg_solvable_mulEquiv`: group isomorphism from a universe-`0` finitely generated
     non-virtually-abelian solvable group `G₀ : Type` to any `G : Type u`.
-/

public section

namespace PaperLib.NumberTheory.ArithmeticInterpretability

open FirstOrder FirstOrder.Language

/-- Canonical first-order `FirstOrder.Language.group` structure on any type carrying `One`, `Inv`,
and `Mul`, exposed as a `scoped` reducible wrapper around `TauCeti.Group.structureOfGroup`. -/
@[instance_reducible]
scoped instance instGroupLanguageStructure (G : Type*) [One G] [Inv G] [Mul G] :
    Language.group.Structure G :=
  TauCeti.Group.structureOfGroup G

section UnconditionalSpecialCases

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Unconditional rational base case: $\mathbb{Z}$ is injectively $\emptyset$-interpretable in
`NumberField.RingOfIntegers ℚ` in `FirstOrder.Language.ring`. -/
theorem injectiveEmptyInterpretable_int_ringOfIntegers_rat :
    InjectiveEmptyInterpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers ℚ) :=
  (FirstOrder.Ring.injectiveEmptyInterpretable_congr
    (RingEquiv.refl ℤ) Rat.ringOfIntegersEquiv.symm).mp
    (InjectiveEmptyInterpretable.refl Language.ring ℤ)

/-- Unconditional parameterized interpretability of $\mathbb{Z}$ in
`NumberField.RingOfIntegers ℚ` in `FirstOrder.Language.ring`. -/
theorem interpretable_int_ringOfIntegers_rat :
    Interpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers ℚ) :=
  Interpretable.of_emptyInterpretable
    injectiveEmptyInterpretable_int_ringOfIntegers_rat.emptyInterpretable

/-- Unconditional polynomial-domain base case: `Polynomial ℤ` is infinite and finitely generated as
a ring, and $\mathbb{Z}$ is interpretable in `Polynomial ℤ` over `{Polynomial.X}` and with
parameters. -/
theorem unconditional_polynomial_int_interpretability :
    Infinite (Polynomial ℤ) ∧ IsFinitelyGeneratedRing (Polynomial ℤ) ∧
      IsInterpretableIn Language.ring ℤ Language.ring (Polynomial ℤ)
        ({Polynomial.X} : Set (Polynomial ℤ)) ∧
      Interpretable Language.ring ℤ Language.ring (Polynomial ℤ) :=
  ⟨Infinite.of_injective (Nat.cast : ℕ → Polynomial ℤ) Nat.cast_injective,
    isFinitelyGeneratedRing_polynomial_int,
    FirstOrder.Ring.isInterpretableIn_int_polynomial_int,
    FirstOrder.Ring.interpretable_int_polynomial_int⟩

/-- Unconditional Baumslag–Solitar base case: for every `1 < k`, the ring $\mathbb{Z}$ is
injectively interpretable in `BaumslagSolitarOne k` over `{BaumslagSolitarOne.b k}`. -/
theorem BaumslagSolitarOne.isInjectiveInterpretableIn_int_bs1 {k : ℕ} (hk : 1 < k) :
    IsInjectiveInterpretableIn Language.ring ℤ Language.group (BaumslagSolitarOne k)
      ({BaumslagSolitarOne.b k} : Set (BaumslagSolitarOne k)) :=
  (isInjectiveInterpretableIn_iff Language.ring ℤ Language.group (BaumslagSolitarOne k)
    ({BaumslagSolitarOne.b k} : Set (BaumslagSolitarOne k))).mpr
    ⟨BaumslagSolitarOne.intInBS1Interpretation hk,
      BaumslagSolitarOne.injective_intInBS1Interpretation_coord hk⟩

/-- Unconditional Baumslag–Solitar base case: for every `1 < k`, the ring $\mathbb{Z}$ is
injectively interpretable with parameters in `BaumslagSolitarOne k`. -/
theorem BaumslagSolitarOne.injectiveInterpretable_int_bs1 {k : ℕ} (hk : 1 < k) :
    InjectiveInterpretable Language.ring ℤ Language.group (BaumslagSolitarOne k) :=
  InjectiveInterpretable.of_isInjectiveInterpretableIn
    (BaumslagSolitarOne.isInjectiveInterpretableIn_int_bs1 hk)

/-- Unconditional composed interpretability: for every algebraic number field `K` and every
`1 < k`, `NumberField.RingOfIntegers K` (`Language.ring`) is injectively interpretable in
`BaumslagSolitarOne k` (`Language.group`) over `{BaumslagSolitarOne.b k}`. -/
theorem BaumslagSolitarOne.isInjectiveInterpretableIn_ringOfIntegers_bs1
    (K : Type*) [Field K] [NumberField K] {k : ℕ} (hk : 1 < k) :
    IsInjectiveInterpretableIn Language.ring (NumberField.RingOfIntegers K)
      Language.group (BaumslagSolitarOne k)
      ({BaumslagSolitarOne.b k} : Set (BaumslagSolitarOne k)) :=
  IsInjectiveInterpretableIn.of_injectiveEmptyInterpretable_left
    (NumberField.RingOfIntegers.injectiveEmptyInterpretable_in_int K)
    (BaumslagSolitarOne.isInjectiveInterpretableIn_int_bs1 hk)

/-- Unconditional composed interpretability: for every algebraic number field `K` and every
`1 < k`, `NumberField.RingOfIntegers K` (`Language.ring`) is injectively interpretable with
parameters in `BaumslagSolitarOne k` (`Language.group`). -/
theorem BaumslagSolitarOne.injectiveInterpretable_ringOfIntegers_bs1
    (K : Type*) [Field K] [NumberField K] {k : ℕ} (hk : 1 < k) :
    InjectiveInterpretable Language.ring (NumberField.RingOfIntegers K)
      Language.group (BaumslagSolitarOne k) :=
  InjectiveInterpretable.of_isInjectiveInterpretableIn
    (BaumslagSolitarOne.isInjectiveInterpretableIn_ringOfIntegers_bs1 K hk)

end UnconditionalSpecialCases

section CountableSmallnessReductions

universe u

/-- Countable smallness reduction for algebraic number fields: every algebraic number field
`K : Type u` is ring-isomorphic to an algebraic number field `K₀ : Type`. -/
theorem exists_small_numberField_ringEquiv (K : Type u) [Field K] [NumberField K] :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀), Nonempty (K₀ ≃+* K) := by
  have : Countable K := NumberField.countable K
  let K₀ : Type := Shrink.{0} K
  let eK : K₀ ≃+* K := Shrink.ringEquiv.{0} K
  exact ⟨K₀, inferInstance, (eK.numberField_iff).mpr ‹NumberField K›, ⟨eK⟩⟩

/-- Countable smallness reduction for finitely generated integral domains: every infinite finitely
generated commutative integral domain `R : Type u` is ring-isomorphic to an infinite finitely
generated commutative integral domain `R₀ : Type`. -/
theorem exists_small_fg_domain_ringEquiv (R : Type u) [CommRing R] [IsDomain R]
    [Infinite R] (hR : IsFinitelyGeneratedRing R) :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : IsDomain R₀) (_ : Infinite R₀),
      IsFinitelyGeneratedRing R₀ ∧ Nonempty (R₀ ≃+* R) := by
  have : Countable R := hR.countable
  let R₀ : Type := Shrink.{0} R
  let eR : R₀ ≃+* R := Shrink.ringEquiv.{0} R
  have hDom₀ : IsDomain R₀ := eR.injective.isDomain eR
  have hInf₀ : Infinite R₀ := Infinite.of_injective eR.symm eR.symm.injective
  have hR₀ : IsFinitelyGeneratedRing R₀ := (eR.isFinitelyGeneratedRing_iff).mpr hR
  exact ⟨R₀, inferInstance, hDom₀, hInf₀, hR₀, ⟨eR⟩⟩

/-- Countable smallness reduction for finitely generated solvable groups: every finitely generated
non-virtually-abelian solvable group `G : Type u` is group-isomorphic to a finitely generated
non-virtually-abelian solvable group `G₀ : Type`. -/
theorem exists_small_fg_solvable_mulEquiv (G : Type u) [Group G] [Group.FG G]
    [Group.IsSolvable G] (hG : ¬ Group.IsVirtuallyAbelian G) :
    ∃ (G₀ : Type) (_ : Group G₀) (_ : Group.FG G₀) (_ : Group.IsSolvable G₀),
      ¬ Group.IsVirtuallyAbelian G₀ ∧ Nonempty (G₀ ≃* G) := by
  have : Countable G := Group.FG.countable G
  let G₀ : Type := Shrink.{0} G
  let eG : G₀ ≃* G := Shrink.mulEquiv
  have hFG₀ : Group.FG G₀ := (eG.group_fg_iff).mpr ‹Group.FG G›
  have hSolv₀ : Group.IsSolvable G₀ := (eG.isSolvable_iff).mpr ‹Group.IsSolvable G›
  have hVA₀ : ¬ Group.IsVirtuallyAbelian G₀ := mt (eG.isVirtuallyAbelian_iff).mp hG
  exact ⟨G₀, inferInstance, hFG₀, hSolv₀, hVA₀, ⟨eG⟩⟩

end CountableSmallnessReductions

end PaperLib.NumberTheory.ArithmeticInterpretability
