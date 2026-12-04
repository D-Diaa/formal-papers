module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import PaperLib.NumberTheory.ArithmeticInterpretability.InjectiveInterpretation

import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing
import PaperLib.NumberTheory.ArithmeticInterpretability.RingGroupInterpretability
import PaperLib.NumberTheory.ArithmeticInterpretability.RobinsonIntProof
import PaperLib.NumberTheory.ArithmeticInterpretability.RobinsonNFProof
import PaperLib.NumberTheory.ArithmeticInterpretability.Sharpness

/-!
# Julia Robinson's Number-Field Arithmetic Interpretability Theorems and Consequences

This module establishes Julia Robinson's two uniform parameter-free arithmetic interpretability
theorems for algebraic number fields and their rings of algebraic integers under standard Lean
axioms, and derives their unconditional consequences across independent universes:
1. **Main Number-Field Interpretability Theorems**:
   - `juliaRobinson_ringOfIntegers_int`: injective $\emptyset$-interpretability of $\mathbb{Z}$
     in `NumberField.RingOfIntegers K` for every algebraic number field `K : Type`
     (J. Robinson 1959).
   - `juliaRobinson_integers_in_numberField`: injective $\emptyset$-interpretability of
     `NumberField.RingOfIntegers K` in `K` for every algebraic number field `K : Type`
     (J. Robinson 1959; cf. J. Robinson 1949 for $\mathbb{Z}$ in $\mathbb{Q}$).
2. **Universe-Polymorphic Elimination and Mutual Interpretability**:
   - Injective $\emptyset$-interpretability, $\emptyset$-interpretability, and parameterized
     interpretability of $\mathbb{Z}$ in `NumberField.RingOfIntegers K`, of
     `NumberField.RingOfIntegers K` in `K`, and of $\mathbb{Z}$ in `K` (and in particular
     $\mathbb{Z}$ in $\mathbb{Q}$) across arbitrary universes `u` and `v`.
   - Mutual injective $\emptyset$-interpretability between rings of algebraic integers
     `NumberField.RingOfIntegers K` and `NumberField.RingOfIntegers L`, and mutual
     $\emptyset$-interpretability between arbitrary algebraic number fields `K` and `L`.
   - Functorial transfer of injective $\emptyset$-interpretability in $\mathbb{Z}$ (including
     finitely generated $\mathbb{Z}$-free rings) into `NumberField.RingOfIntegers K` and `K`,
     and parameterized interpretability of $\mathbb{Z}$ in
     `Polynomial (NumberField.RingOfIntegers K)` and `Polynomial K`.

## Main declarations

- Main theorems:
  - `juliaRobinson_ringOfIntegers_int`
  - `juliaRobinson_integers_in_numberField`
- Unconditional universe-polymorphic consequences:
  - `injectiveEmptyInterpretable_int_ringOfIntegers`,
    `emptyInterpretable_int_ringOfIntegers`,
    `interpretable_int_ringOfIntegers`
  - `injectiveEmptyInterpretable_ringOfIntegers_numberField`,
    `emptyInterpretable_ringOfIntegers_numberField`,
    `interpretable_ringOfIntegers_numberField`
  - `injectiveEmptyInterpretable_int_numberField`,
    `emptyInterpretable_int_numberField`,
    `interpretable_int_numberField`
  - `injectiveEmptyInterpretable_int_rat`, `interpretable_int_rat`
  - `injectiveEmptyInterpretable_ringOfIntegers_ringOfIntegers`,
    `injectiveEmptyInterpretable_ringOfIntegers_in_numberField`,
    `emptyInterpretable_numberField_ringOfIntegers`,
    `emptyInterpretable_numberField_numberField`,
    `emptyInterpretable_rat_ringOfIntegers`,
    `emptyInterpretable_rat_numberField`
  - `injectiveEmptyInterpretable_ringOfIntegers_of_free_finite`,
    `injectiveEmptyInterpretable_numberField_of_free_finite`,
    `injectiveEmptyInterpretable_of_injectiveEmptyInterpretable_int_ringOfIntegers`,
    `injectiveEmptyInterpretable_of_injectiveEmptyInterpretable_int_numberField`
  - `interpretable_int_polynomial_ringOfIntegers`,
    `interpretable_int_polynomial_numberField`
-/

public section

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Main Number-Field Interpretability Theorems -/

section MainTheorems

/-- **Julia Robinson's Ring-of-Integers Interpretability Theorem** (J. Robinson 1959, *Proc. Amer.
Math. Soc.* 10, 950–957, Theorems 1 and 2; cf. J. Robinson 1949, *J. Symbolic Logic* 14, 98–114
for $\mathbb{Z}$ in $\mathbb{Q}$): for every algebraic number field `K : Type`, the ring of
rational integers $\mathbb{Z}$ is injectively $\emptyset$-interpretable in the ring of algebraic
integers `NumberField.RingOfIntegers K` in `FirstOrder.Language.ring`. -/
theorem juliaRobinson_ringOfIntegers_int :
    ∀ (K : Type) [Field K] [NumberField K],
      InjectiveEmptyInterpretable Language.ring ℤ Language.ring
        (NumberField.RingOfIntegers K) :=
  juliaRobinson_ringOfIntegers_int_proof

/-- **Julia Robinson's Algebraic-Integer Definability Theorem in Number Fields** (J. Robinson 1959,
*Proc. Amer. Math. Soc.* 10, 950–957, Theorems 1 and 2; cf. J. Robinson 1949, *J. Symbolic Logic*
14, 98–114 for $\mathbb{Z}$ in $\mathbb{Q}$): for every algebraic number field `K : Type`, its
ring of algebraic integers `NumberField.RingOfIntegers K` is injectively $\emptyset$-interpretable
in `K` in `FirstOrder.Language.ring`. -/
theorem juliaRobinson_integers_in_numberField :
    ∀ (K : Type) [Field K] [NumberField K],
      InjectiveEmptyInterpretable Language.ring (NumberField.RingOfIntegers K)
        Language.ring K :=
  fun K _ _ ↦ FirstOrder.Ring.injectiveEmptyInterpretable_ringOfIntegers_in_numberField K

end MainTheorems

/-! ### Unconditional Standard Corollaries -/

section UnconditionalCorollaries

/- Allow algebraic number fields, rings, and interpreted structures to inhabit independent
universes `u` and `v`. -/
universe u v

/-- Unconditional universe-polymorphic Julia Robinson theorem: for every algebraic number field
`K : Type u`, the ring $\mathbb{Z}$ is injectively $\emptyset$-interpretable in
`NumberField.RingOfIntegers K` in `Language.ring`. -/
theorem injectiveEmptyInterpretable_int_ringOfIntegers (K : Type u) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers K) := by
  obtain ⟨K₀, hF, hNF, ⟨eK⟩⟩ :=
    PaperLib.NumberTheory.ArithmeticInterpretability.exists_small_numberField_ringEquiv K
  let : Field K₀ := hF; have : NumberField K₀ := hNF
  exact (FirstOrder.Ring.injectiveEmptyInterpretable_congr
    (RingEquiv.refl ℤ) (NumberField.RingOfIntegers.mapRingEquiv eK)).mp
    (juliaRobinson_ringOfIntegers_int K₀)

/-- For every algebraic number field `K : Type u`, the ring $\mathbb{Z}$ is
$\emptyset$-interpretable in `NumberField.RingOfIntegers K` in `Language.ring`. -/
theorem emptyInterpretable_int_ringOfIntegers (K : Type u) [Field K] [NumberField K] :
    EmptyInterpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers K) :=
  (injectiveEmptyInterpretable_int_ringOfIntegers K).emptyInterpretable

/-- For every algebraic number field `K : Type u`, the ring $\mathbb{Z}$ is interpretable with
parameters in `NumberField.RingOfIntegers K` in `Language.ring`. -/
theorem interpretable_int_ringOfIntegers (K : Type u) [Field K] [NumberField K] :
    Interpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers K) :=
  Interpretable.of_emptyInterpretable (emptyInterpretable_int_ringOfIntegers K)

/-- Unconditional universe-polymorphic Julia Robinson theorem: for every algebraic number field
`K : Type u`, its ring of algebraic integers `NumberField.RingOfIntegers K` is injectively
$\emptyset$-interpretable in `K` in `Language.ring`. -/
theorem injectiveEmptyInterpretable_ringOfIntegers_numberField
    (K : Type u) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring (NumberField.RingOfIntegers K) Language.ring K := by
  obtain ⟨K₀, hF, hNF, ⟨eK⟩⟩ :=
    PaperLib.NumberTheory.ArithmeticInterpretability.exists_small_numberField_ringEquiv K
  let : Field K₀ := hF; have : NumberField K₀ := hNF
  exact (FirstOrder.Ring.injectiveEmptyInterpretable_congr
    (NumberField.RingOfIntegers.mapRingEquiv eK) eK).mp
    (juliaRobinson_integers_in_numberField K₀)

/-- For every algebraic number field `K : Type u`, `NumberField.RingOfIntegers K` is
$\emptyset$-interpretable in `K` in `Language.ring`. -/
theorem emptyInterpretable_ringOfIntegers_numberField (K : Type u) [Field K] [NumberField K] :
    EmptyInterpretable Language.ring (NumberField.RingOfIntegers K) Language.ring K :=
  (injectiveEmptyInterpretable_ringOfIntegers_numberField K).emptyInterpretable

/-- For every algebraic number field `K : Type u`, `NumberField.RingOfIntegers K` is interpretable
with parameters in `K` in `Language.ring`. -/
theorem interpretable_ringOfIntegers_numberField (K : Type u) [Field K] [NumberField K] :
    Interpretable Language.ring (NumberField.RingOfIntegers K) Language.ring K :=
  Interpretable.of_emptyInterpretable (emptyInterpretable_ringOfIntegers_numberField K)

/-- Composed Julia Robinson theorem: for every algebraic number field `K : Type u`, the ring
$\mathbb{Z}$ is injectively $\emptyset$-interpretable in `K` in `Language.ring`. -/
theorem injectiveEmptyInterpretable_int_numberField (K : Type u) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring ℤ Language.ring K :=
  (injectiveEmptyInterpretable_int_ringOfIntegers K).trans
    (injectiveEmptyInterpretable_ringOfIntegers_numberField K)

/-- For every algebraic number field `K : Type u`, the ring $\mathbb{Z}$ is
$\emptyset$-interpretable in `K` in `Language.ring`. -/
theorem emptyInterpretable_int_numberField (K : Type u) [Field K] [NumberField K] :
    EmptyInterpretable Language.ring ℤ Language.ring K :=
  (injectiveEmptyInterpretable_int_numberField K).emptyInterpretable

/-- For every algebraic number field `K : Type u`, the ring $\mathbb{Z}$ is interpretable with
parameters in `K` in `Language.ring`. -/
theorem interpretable_int_numberField (K : Type u) [Field K] [NumberField K] :
    Interpretable Language.ring ℤ Language.ring K :=
  Interpretable.of_emptyInterpretable (emptyInterpretable_int_numberField K)

/-- Julia Robinson's definability of $\mathbb{Z}$ in $\mathbb{Q}$ (J. Robinson 1949): the ring
$\mathbb{Z}$ is injectively $\emptyset$-interpretable in `ℚ` in `Language.ring`. -/
theorem injectiveEmptyInterpretable_int_rat :
    InjectiveEmptyInterpretable Language.ring ℤ Language.ring ℚ :=
  open PaperLib.NumberTheory.ArithmeticInterpretability
    (injectiveEmptyInterpretable_int_ringOfIntegers_rat) in
  injectiveEmptyInterpretable_int_ringOfIntegers_rat.trans
    (injectiveEmptyInterpretable_ringOfIntegers_numberField ℚ)

/-- The ring $\mathbb{Z}$ is interpretable with parameters in `ℚ` in `Language.ring`. -/
theorem interpretable_int_rat :
    Interpretable Language.ring ℤ Language.ring ℚ :=
  Interpretable.of_emptyInterpretable injectiveEmptyInterpretable_int_rat.emptyInterpretable

/-- Mutual injective $\emptyset$-interpretability of rings of algebraic integers: for any two
algebraic number fields `K : Type u` and `L : Type v`, `NumberField.RingOfIntegers K` is
injectively $\emptyset$-interpretable in `NumberField.RingOfIntegers L` in `Language.ring`. -/
theorem injectiveEmptyInterpretable_ringOfIntegers_ringOfIntegers
    (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] :
    InjectiveEmptyInterpretable Language.ring (NumberField.RingOfIntegers K)
      Language.ring (NumberField.RingOfIntegers L) :=
  (NumberField.RingOfIntegers.injectiveEmptyInterpretable_in_int K).trans
    (injectiveEmptyInterpretable_int_ringOfIntegers L)

/-- For any two algebraic number fields `K : Type u` and `L : Type v`,
`NumberField.RingOfIntegers K` is injectively $\emptyset$-interpretable in `L` in
`Language.ring`. -/
theorem injectiveEmptyInterpretable_ringOfIntegers_in_numberField
    (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] :
    InjectiveEmptyInterpretable Language.ring (NumberField.RingOfIntegers K) Language.ring L :=
  (NumberField.RingOfIntegers.injectiveEmptyInterpretable_in_int K).trans
    (injectiveEmptyInterpretable_int_numberField L)

/-- For any two algebraic number fields `K : Type u` and `L : Type v`, the field `K` is
$\emptyset$-interpretable in `NumberField.RingOfIntegers L` in `Language.ring`. -/
theorem emptyInterpretable_numberField_ringOfIntegers
    (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] :
    EmptyInterpretable Language.ring K Language.ring (NumberField.RingOfIntegers L) :=
  (NumberField.emptyInterpretable_in_int K).trans (emptyInterpretable_int_ringOfIntegers L)

/-- Mutual parameter-free interpretability of algebraic number fields: any algebraic number field
`K : Type u` is $\emptyset$-interpretable in any algebraic number field `L : Type v` in
`Language.ring`. -/
theorem emptyInterpretable_numberField_numberField
    (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] :
    EmptyInterpretable Language.ring K Language.ring L :=
  (NumberField.emptyInterpretable_in_int K).trans (emptyInterpretable_int_numberField L)

/-- For every algebraic number field `K : Type u`, the rational field `ℚ` is
$\emptyset$-interpretable in `NumberField.RingOfIntegers K` in `Language.ring`. -/
theorem emptyInterpretable_rat_ringOfIntegers (K : Type u) [Field K] [NumberField K] :
    EmptyInterpretable Language.ring ℚ Language.ring (NumberField.RingOfIntegers K) :=
  FirstOrder.Ring.emptyInterpretable_rat_int.trans (emptyInterpretable_int_ringOfIntegers K)

/-- For every algebraic number field `K : Type u`, the rational field `ℚ` is
$\emptyset$-interpretable in `K` in `Language.ring`. -/
theorem emptyInterpretable_rat_numberField (K : Type u) [Field K] [NumberField K] :
    EmptyInterpretable Language.ring ℚ Language.ring K :=
  FirstOrder.Ring.emptyInterpretable_rat_int.trans (emptyInterpretable_int_numberField K)

/-- Every ring `R : Type v` whose underlying additive group is a finitely generated free
$\mathbb{Z}$-module is injectively $\emptyset$-interpretable in `NumberField.RingOfIntegers K`
for every algebraic number field `K : Type u`. -/
theorem injectiveEmptyInterpretable_ringOfIntegers_of_free_finite
    (R : Type v) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (K : Type u) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring R Language.ring (NumberField.RingOfIntegers K) :=
  (FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite R).trans
    (injectiveEmptyInterpretable_int_ringOfIntegers K)

/-- Every ring `R : Type v` whose underlying additive group is a finitely generated free
$\mathbb{Z}$-module is injectively $\emptyset$-interpretable in every algebraic number field
`K : Type u`. -/
theorem injectiveEmptyInterpretable_numberField_of_free_finite
    (R : Type v) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (K : Type u) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring R Language.ring K :=
  (FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite R).trans
    (injectiveEmptyInterpretable_int_numberField K)

/-- Functorial transfer into rings of algebraic integers: any `L`-structure `N : Type v` that is
injectively $\emptyset$-interpretable in $\mathbb{Z}$ is injectively $\emptyset$-interpretable in
`NumberField.RingOfIntegers K` for every algebraic number field `K : Type u`. -/
theorem injectiveEmptyInterpretable_of_injectiveEmptyInterpretable_int_ringOfIntegers
    {L : Language} {N : Type v} [L.Structure N]
    (K : Type u) [Field K] [NumberField K]
    (hN : InjectiveEmptyInterpretable L N Language.ring ℤ) :
    InjectiveEmptyInterpretable L N Language.ring (NumberField.RingOfIntegers K) :=
  hN.trans (injectiveEmptyInterpretable_int_ringOfIntegers K)

/-- Functorial transfer into algebraic number fields: any `L`-structure `N : Type v` that is
injectively $\emptyset$-interpretable in $\mathbb{Z}$ is injectively $\emptyset$-interpretable in
every algebraic number field `K : Type u`. -/
theorem injectiveEmptyInterpretable_of_injectiveEmptyInterpretable_int_numberField
    {L : Language} {N : Type v} [L.Structure N]
    (K : Type u) [Field K] [NumberField K]
    (hN : InjectiveEmptyInterpretable L N Language.ring ℤ) :
    InjectiveEmptyInterpretable L N Language.ring K :=
  hN.trans (injectiveEmptyInterpretable_int_numberField K)

/-- For every algebraic number field `K : Type u`, the ring $\mathbb{Z}$ is interpretable with
parameters in the polynomial ring `Polynomial (NumberField.RingOfIntegers K)` in
`Language.ring`. -/
theorem interpretable_int_polynomial_ringOfIntegers (K : Type u) [Field K] [NumberField K] :
    Interpretable Language.ring ℤ Language.ring (Polynomial (NumberField.RingOfIntegers K)) :=
  (interpretable_int_ringOfIntegers K).trans
    (FirstOrder.Ring.interpretable_ring_polynomial (NumberField.RingOfIntegers K))

/-- For every algebraic number field `K : Type u`, the ring $\mathbb{Z}$ is interpretable with
parameters in the polynomial ring `Polynomial K` in `Language.ring`. -/
theorem interpretable_int_polynomial_numberField (K : Type u) [Field K] [NumberField K] :
    Interpretable Language.ring ℤ Language.ring (Polynomial K) :=
  (interpretable_int_numberField K).trans (FirstOrder.Ring.interpretable_ring_polynomial K)

end UnconditionalCorollaries
