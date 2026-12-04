module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.MvPolynomial.Equiv
import PaperLib.Meta.Megatheorem
import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity
import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing

/-!
# Scanlon–Poonen–Pop Finitely Generated Field Interpretability Theorem and Consequences

This module states the Poonen–Pop–Scanlon–Dittmann–Pop theorem on first-order interpretability of
the ring of integers $\mathbb{Z}$ in infinite finitely generated fields away from characteristic
$2$ as a universe-polymorphic `megatheorem` pillar in `PaperLib`, establishes unconditional
joint-hypothesis non-vacuity, infinitude-sharpness, and multivariate rational function field
results under standard Lean axioms, and derives `@[megatheorem_corollary]` consequences for
finitely generated fields, rational function fields, fraction fields of finitely generated domains
and multivariate polynomial rings, algebraic number fields, finiteness characterizations, and
transitive interpretability transfers.

## Main results

- Canonical megatheorem pillar:
  - `PaperLib.NumberTheory.Diophantine.scanlon_fg_field_int`: universe-polymorphic first-order
    interpretability of $\mathbb{Z}$ with parameters in any infinite finitely generated field
    `F : Type u` with `ringChar F ≠ 2`.
- Unconditional results under standard Lean axioms:
  - `PaperLib.NumberTheory.Diophantine.infinite_field_fg_ringChar_ne_two_rat`
  - `PaperLib.NumberTheory.Diophantine.infinite_field_fg_ringChar_ne_two_ratFunc_zmod`
  - `PaperLib.NumberTheory.Diophantine.fg_field_ringChar_ne_two_not_interpretable_int_zmod`
  - `PaperLib.NumberTheory.Diophantine.not_forall_fg_field_ringChar_ne_two_interpretable_int`
  - `PaperLib.NumberTheory.Diophantine.field_fg_fractionRing_mvPolynomial`
  - `PaperLib.NumberTheory.Diophantine.infinite_fractionRing_mvPolynomial`
  - `PaperLib.NumberTheory.Diophantine.not_interpretable_int_fractionRing_mvPolynomial_zero_zmod`
- `@[megatheorem_corollary]` consequences:
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_of_fg_field`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_of_fg_field_charZero`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_ratFunc`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_ratFunc_of_finite`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_ratFunc_zmod`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_ratFunc_rat`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_fractionRing`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_fractionRing_charZero`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_fractionRing_mvPolynomial`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_numberField_of_scanlon`
  - `PaperLib.NumberTheory.Diophantine.interpretable_int_of_fg_field_iff_infinite`
  - `PaperLib.NumberTheory.Diophantine.finite_of_not_interpretable_int_fg_field`
  - `PaperLib.NumberTheory.Diophantine.interpretable_of_interpretable_int_fg_field`
  - `PaperLib.NumberTheory.Diophantine.interpretable_free_finite_ring_of_fg_field`
  - `PaperLib.NumberTheory.Diophantine.interpretable_ringOfIntegers_of_fg_field`

## References

- F. Pop (2002), *Elementary equivalence versus isomorphism*, *Invent. Math.* 150, 385–408,
  doi:10.1007/s00222-002-0238-7.
- B. Poonen (2007), *Uniform first-order definitions in finitely generated fields*,
  *Duke Math. J.* 138, 1–21, doi:10.1215/s0012-7094-07-13811-0.
- T. Scanlon (2008), *Infinite finitely generated fields are biinterpretable with $\mathbb{N}$*,
  *J. Amer. Math. Soc.* 21, 893–908, doi:10.1090/s0894-0347-08-00598-5.
- P. Dittmann and F. Pop (2023), *Characterizing finitely generated fields by a single field
  axiom*, *Ann. of Math.* 198, 1203–1227, doi:10.4007/annals.2023.198.3.4.

## Tags

arithmetic interpretability, finitely generated fields, first-order model theory, Scanlon, Poonen,
Pop
-/

public section

namespace PaperLib.NumberTheory.Diophantine

/-! ### Canonical Megatheorem Pillar and Standard-Axiom Companion Results -/

section MegatheoremPillar

universe u

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Poonen–Pop / Scanlon Finitely Generated Field Interpretability Theorem**: for every infinite
finitely generated field `F : Type u` (`Field.FG F`) with `ringChar F ≠ 2`, the ring of rational
integers $\mathbb{Z}$ is interpretable with parameters in `F` in the first-order language of rings
`FirstOrder.Language.ring`.

Combines uniform definability of valuation rings via Pfister quadratic forms and quaternion-norm
local-global principles with curve fibrations, alterations, and symmetric-power arithmetic on
algebraic curves over infinite finitely generated fields away from characteristic $2$.

References:
- F. Pop (2002), *Elementary equivalence versus isomorphism*, *Invent. Math.* 150, 385–408,
  doi:10.1007/s00222-002-0238-7.
- B. Poonen (2007), *Uniform first-order definitions in finitely generated fields*,
  *Duke Math. J.* 138, 1–21, doi:10.1215/s0012-7094-07-13811-0.
- T. Scanlon (2008), *Infinite finitely generated fields are biinterpretable with $\mathbb{N}$*,
  *J. Amer. Math. Soc.* 21, 893–908, doi:10.1090/s0894-0347-08-00598-5.
- P. Dittmann and F. Pop (2023), *Characterizing finitely generated fields by a single field
  axiom*, *Ann. of Math.* 198, 1203–1227, doi:10.4007/annals.2023.198.3.4. -/
megatheorem scanlon_fg_field_int
    (F : Type u) [Field F] [Infinite F] [Field.FG F] (hchar : ringChar F ≠ 2) :
    Interpretable Language.ring ℤ Language.ring F

/-- Characteristic-$0$ joint-hypothesis satisfiability for `scanlon_fg_field_int` proved under
standard Lean axioms: `ℚ` is infinite, finitely generated as a field, and satisfies
`ringChar ℚ ≠ 2`. -/
theorem infinite_field_fg_ringChar_ne_two_rat :
    Infinite ℚ ∧ Field.FG ℚ ∧ ringChar ℚ ≠ 2 :=
  ⟨inferInstance, inferInstance, by simp [ringChar.eq_zero]⟩

/-- Odd positive-characteristic joint-hypothesis satisfiability for `scanlon_fg_field_int` proved
under standard Lean axioms: for every odd prime `p`, the rational function field `RatFunc (ZMod p)`
is infinite, finitely generated as a field, and satisfies `ringChar (RatFunc (ZMod p)) ≠ 2`. -/
theorem infinite_field_fg_ringChar_ne_two_ratFunc_zmod
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Infinite (RatFunc (ZMod p)) ∧ Field.FG (RatFunc (ZMod p)) ∧
      ringChar (RatFunc (ZMod p)) ≠ 2 := by
  have : Field.FG (ZMod p) := Field.FG.of_finite (ZMod p)
  refine ⟨infinite_ratFunc (ZMod p), field_fg_ratFunc (ZMod p), ?_⟩
  rwa [ringChar_ratFunc (ZMod p), ZMod.ringChar_zmod_n p]

/-- Sharpness of the infinitude hypothesis in `scanlon_fg_field_int` proved under standard Lean
axioms: for every odd prime `p`, `ZMod p` is a finitely generated field with
`ringChar (ZMod p) ≠ 2`, yet `ℤ` is not interpretable in `ZMod p`. -/
theorem fg_field_ringChar_ne_two_not_interpretable_int_zmod
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Field.FG (ZMod p) ∧ ringChar (ZMod p) ≠ 2 ∧
      ¬ Interpretable Language.ring ℤ Language.ring (ZMod p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨Field.FG.of_finite (ZMod p), ?_, not_interpretable_of_finite_of_infinite⟩
  rwa [ZMod.ringChar_zmod_n p]

/-- Universal refutation proving under standard Lean axioms that the `[Infinite F]` hypothesis in
`scanlon_fg_field_int` cannot be omitted (refuted by `ZMod 3`). -/
theorem not_forall_fg_field_ringChar_ne_two_interpretable_int :
    ¬ ∀ (F : Type) [Field F] [Field.FG F],
        ringChar F ≠ 2 → Interpretable Language.ring ℤ Language.ring F := fun h ↦ by
  have ⟨_, hchar, hnot⟩ := fg_field_ringChar_ne_two_not_interpretable_int_zmod 3 (by decide)
  exact hnot (h (ZMod 3) hchar)

/-- Unconditional finite generation under standard Lean axioms: for every finitely generated field
`F : Type u` and every `n : ℕ`, the multivariate rational function field
`FractionRing (MvPolynomial (Fin n) F)` is finitely generated as a field. -/
theorem field_fg_fractionRing_mvPolynomial
    (F : Type u) [Field F] [Field.FG F] (n : ℕ) :
    Field.FG (FractionRing (MvPolynomial (Fin n) F)) := by
  classical
  obtain ⟨S, hS⟩ := (Field.fg_iff F).mp ‹Field.FG F›
  let ι : MvPolynomial (Fin n) F →+* FractionRing (MvPolynomial (Fin n) F) :=
    algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  let ιF : F →+* FractionRing (MvPolynomial (Fin n) F) := ι.comp MvPolynomial.C
  let T : Finset (FractionRing (MvPolynomial (Fin n) F)) :=
    (Finset.univ.image fun i : Fin n ↦ ι (MvPolynomial.X i)) ∪ S.image ιF
  let L : Subfield (FractionRing (MvPolynomial (Fin n) F)) := Subfield.closure (T : Set _)
  have hX : ∀ i : Fin n, ι (MvPolynomial.X i) ∈ L := fun i ↦
    Subfield.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hC : ∀ c : F, ι (MvPolynomial.C c) ∈ L := fun c ↦ by
    have hc : c ∈ Subfield.closure (S : Set F) := hS.symm ▸ Subfield.mem_top c
    have hmap : ιF c ∈ Subfield.closure (ιF '' (S : Set F)) := by
      rw [← ιF.map_field_closure]
      exact Subfield.mem_map.mpr ⟨c, hc, rfl⟩
    have hsub : ιF '' (S : Set F) ⊆ (T : Set (FractionRing (MvPolynomial (Fin n) F))) := by
      rw [← Finset.coe_image]
      exact Finset.coe_subset.mpr Finset.subset_union_right
    exact Subfield.closure_mono hsub hmap
  have hPoly : ∀ p : MvPolynomial (Fin n) F, ι p ∈ L := fun p ↦ by
    refine MvPolynomial.induction_on (motive := fun q ↦ ι q ∈ L) p hC
      (fun p₁ p₂ h₁ h₂ ↦ ?_) (fun p₁ i ih ↦ ?_)
    · rw [map_add]
      exact L.add_mem h₁ h₂
    · rw [map_mul]
      exact L.mul_mem ih (hX i)
  refine ⟨T, top_unique fun y _ ↦ ?_⟩
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) F) y
  exact L.div_mem (hPoly p) (hPoly q)

/-- Unconditional infinitude under standard Lean axioms: for every field `F : Type u` and every
`0 < n`, the multivariate rational function field `FractionRing (MvPolynomial (Fin n) F)` is
infinite. -/
theorem infinite_fractionRing_mvPolynomial
    (F : Type u) [Field F] {n : ℕ} (hn : 0 < n) :
    Infinite (FractionRing (MvPolynomial (Fin n) F)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let ι : MvPolynomial (Fin n) F →+* FractionRing (MvPolynomial (Fin n) F) :=
    algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  refine Infinite.of_injective (fun k : ℕ ↦ ι (MvPolynomial.X i₀ ^ k)) fun k m hkm ↦ ?_
  have hp : (MvPolynomial.X i₀ : MvPolynomial (Fin n) F) ^ k = MvPolynomial.X i₀ ^ m :=
    IsFractionRing.injective (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F)) hkm
  by_contra hne
  have hc := congrArg (fun p : MvPolynomial (Fin n) F ↦ p.coeff (Finsupp.single i₀ k)) hp
  rw [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow] at hc
  have hsingle : Finsupp.single i₀ m ≠ Finsupp.single i₀ k :=
    fun h ↦ hne (Finsupp.single_injective i₀ h).symm
  simp only [↓reduceIte, hsingle] at hc
  exact one_ne_zero hc

/-- Sharpness of `0 < n` for multivariate rational function fields over finite base fields, proved
under standard Lean axioms: at `n = 0`, `FractionRing (MvPolynomial (Fin 0) (ZMod 3))` is finite
and therefore does not interpret `ℤ`. -/
theorem not_interpretable_int_fractionRing_mvPolynomial_zero_zmod :
    ¬ Interpretable Language.ring ℤ Language.ring
        (FractionRing (MvPolynomial (Fin 0) (ZMod 3))) := by
  have hfinPoly : Finite (MvPolynomial (Fin 0) (ZMod 3)) :=
    Finite.of_equiv (ZMod 3) (MvPolynomial.isEmptyRingEquiv (ZMod 3) (Fin 0)).symm.toEquiv
  let f : MvPolynomial (Fin 0) (ZMod 3) × MvPolynomial (Fin 0) (ZMod 3) →
      FractionRing (MvPolynomial (Fin 0) (ZMod 3)) :=
    fun pq ↦ algebraMap _ _ pq.1 / algebraMap _ _ pq.2
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨p, q, _, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 0) (ZMod 3)) y
    exact ⟨(p, q), rfl⟩
  have : Finite (FractionRing (MvPolynomial (Fin 0) (ZMod 3))) :=
    Finite.of_surjective f hsurj
  exact not_interpretable_of_finite_of_infinite

end MegatheoremPillar

/-! ### `@[megatheorem_corollary]` Consequences of Scanlon's Theorem -/

section MegatheoremCorollaries

/- Allow fields, rings, number fields, and interpreted structures to inhabit independent universes
`u`, `v`, `w₁`, and `w₂`. -/
universe u v w₁ w₂

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Unconditional universe-polymorphic finitely generated field interpretability: for every
infinite finitely generated field `F : Type u` (`Field.FG F`) with `ringChar F ≠ 2`, the ring
$\mathbb{Z}$ is interpretable with parameters in `F` in `FirstOrder.Language.ring`. -/
@[megatheorem_corollary]
theorem interpretable_int_of_fg_field
    (F : Type u) [Field F] [Infinite F] [Field.FG F] (hchar : ringChar F ≠ 2) :
    Interpretable Language.ring ℤ Language.ring F :=
  scanlon_fg_field_int F hchar

/-- Unconditional characteristic-zero finitely generated field interpretability: for every finitely
generated field `F : Type u` of characteristic zero (`CharZero F`), the ring $\mathbb{Z}$ is
interpretable with parameters in `F` in `FirstOrder.Language.ring`. -/
@[megatheorem_corollary]
theorem interpretable_int_of_fg_field_charZero
    (F : Type u) [Field F] [CharZero F] [Field.FG F] :
    Interpretable Language.ring ℤ Language.ring F := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have hchar : ringChar F ≠ 2 := by
    rw [ringChar.eq_zero]
    omega
  exact interpretable_int_of_fg_field F hchar

/-- Unconditional rational function field interpretability: for every finitely generated field
`F : Type u` (finite or infinite) with `ringChar F ≠ 2`, the ring $\mathbb{Z}$ is interpretable
with parameters in `RatFunc F` in `FirstOrder.Language.ring`. -/
@[megatheorem_corollary]
theorem interpretable_int_ratFunc
    (F : Type u) [Field F] [Field.FG F] (hchar : ringChar F ≠ 2) :
    Interpretable Language.ring ℤ Language.ring (RatFunc F) := by
  have : Infinite (RatFunc F) := infinite_ratFunc F
  have : Field.FG (RatFunc F) := field_fg_ratFunc F
  have hchar' : ringChar (RatFunc F) ≠ 2 := by rwa [ringChar_ratFunc]
  exact scanlon_fg_field_int (RatFunc F) hchar'

/-- Unconditional interpretability of $\mathbb{Z}$ in the rational function field `RatFunc F` over
any finite field `F : Type u` of characteristic `ringChar F ≠ 2`. -/
@[megatheorem_corollary]
theorem interpretable_int_ratFunc_of_finite
    (F : Type u) [Field F] [Finite F] (hchar : ringChar F ≠ 2) :
    Interpretable Language.ring ℤ Language.ring (RatFunc F) := by
  have : Field.FG F := Field.FG.of_finite F
  exact interpretable_int_ratFunc F hchar

/-- Unconditional interpretability of $\mathbb{Z}$ in the rational function field
`RatFunc (ZMod p)` over the prime field $\mathbb{F}_p$ for every odd prime `p`. -/
@[megatheorem_corollary]
theorem interpretable_int_ratFunc_zmod
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Interpretable Language.ring ℤ Language.ring (RatFunc (ZMod p)) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  exact interpretable_int_ratFunc_of_finite (ZMod p) hchar

/-- Unconditional interpretability of $\mathbb{Z}$ in the rational function field `RatFunc ℚ`
over $\mathbb{Q}$. -/
@[megatheorem_corollary]
theorem interpretable_int_ratFunc_rat :
    Interpretable Language.ring ℤ Language.ring (RatFunc ℚ) :=
  interpretable_int_ratFunc ℚ (by rw [ringChar.eq_zero]; omega)

/-- Unconditional fraction-field interpretability: for every infinite finitely generated commutative
integral domain `R : Type u` with `ringChar R ≠ 2`, the ring $\mathbb{Z}$ is interpretable with
parameters in `FractionRing R` in `FirstOrder.Language.ring`. -/
@[megatheorem_corollary]
theorem interpretable_int_fractionRing
    (R : Type u) [CommRing R] [IsDomain R] [Infinite R]
    (hR : IsFinitelyGeneratedRing R) (hchar : ringChar R ≠ 2) :
    Interpretable Language.ring ℤ Language.ring (FractionRing R) := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  have : Infinite (FractionRing R) := Infinite.of_injective _ hinj
  have : Field.FG (FractionRing R) := hR.field_fg_of_isFractionRing
  have hchar' : ringChar (FractionRing R) ≠ 2 := by
    rwa [ringChar.eq_iff.mpr
      (((algebraMap R (FractionRing R)).charP_iff hinj _).mp (ringChar.charP R))]
  exact scanlon_fg_field_int (FractionRing R) hchar'

/-- Unconditional characteristic-zero fraction-field interpretability: for every finitely generated
commutative integral domain `R : Type u` of characteristic zero (`CharZero R`), the ring
$\mathbb{Z}$ is interpretable with parameters in `FractionRing R` in `FirstOrder.Language.ring`. -/
@[megatheorem_corollary]
theorem interpretable_int_fractionRing_charZero
    (R : Type u) [CommRing R] [IsDomain R] [CharZero R]
    (hR : IsFinitelyGeneratedRing R) :
    Interpretable Language.ring ℤ Language.ring (FractionRing R) := by
  have : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  have hchar : ringChar R ≠ 2 := by
    rw [ringChar.eq_zero]
    omega
  exact interpretable_int_fractionRing R hR hchar

/-- Unconditional multivariate rational function field interpretability: for every finitely
generated field `F : Type u` with `ringChar F ≠ 2` and every `0 < n`, the ring $\mathbb{Z}$ is
interpretable with parameters in `FractionRing (MvPolynomial (Fin n) F)`. -/
@[megatheorem_corollary]
theorem interpretable_int_fractionRing_mvPolynomial
    (F : Type u) [Field F] [Field.FG F] (hchar : ringChar F ≠ 2) {n : ℕ} (hn : 0 < n) :
    Interpretable Language.ring ℤ Language.ring (FractionRing (MvPolynomial (Fin n) F)) := by
  have : Infinite (FractionRing (MvPolynomial (Fin n) F)) :=
    infinite_fractionRing_mvPolynomial F hn
  have : Field.FG (FractionRing (MvPolynomial (Fin n) F)) :=
    field_fg_fractionRing_mvPolynomial F n
  let ιF : F →+* FractionRing (MvPolynomial (Fin n) F) :=
    (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))).comp
      MvPolynomial.C
  have hinj : Function.Injective ιF :=
    (IsFractionRing.injective (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F))).comp (MvPolynomial.C_injective (Fin n) F)
  have hchar' : ringChar (FractionRing (MvPolynomial (Fin n) F)) ≠ 2 := by
    rwa [ringChar.eq_iff.mpr ((ιF.charP_iff hinj _).mp (ringChar.charP F))]
  exact interpretable_int_of_fg_field (FractionRing (MvPolynomial (Fin n) F)) hchar'

/-- Unconditional number-field interpretability via Scanlon's theorem: for every algebraic number
field `K : Type u`, the ring $\mathbb{Z}$ is interpretable with parameters in `K` in
`FirstOrder.Language.ring`. -/
@[megatheorem_corollary]
theorem interpretable_int_numberField_of_scanlon
    (K : Type u) [Field K] [NumberField K] :
    Interpretable Language.ring ℤ Language.ring K := by
  have : Field.FG K := Field.FG.of_numberField K
  exact interpretable_int_of_fg_field_charZero K

/-- Exact infinitude characterization for finitely generated fields away from characteristic $2$:
a finitely generated field `F : Type u` with `ringChar F ≠ 2` interprets $\mathbb{Z}$ with
parameters in `FirstOrder.Language.ring` if and only if `F` is infinite. -/
@[megatheorem_corollary]
theorem interpretable_int_of_fg_field_iff_infinite
    (F : Type u) [Field F] [Field.FG F] (hchar : ringChar F ≠ 2) :
    Interpretable Language.ring ℤ Language.ring F ↔ Infinite F := by
  refine ⟨fun h ↦ ?_, fun _ ↦ interpretable_int_of_fg_field F hchar⟩
  by_contra hinf
  have : Finite F := not_infinite_iff_finite.mp hinf
  exact not_interpretable_of_finite_of_infinite h

/-- Contrapositive finiteness criterion: any finitely generated field `F : Type u` with
`ringChar F ≠ 2` that fails to interpret $\mathbb{Z}$ with parameters is finite. -/
@[megatheorem_corollary]
theorem finite_of_not_interpretable_int_fg_field
    (F : Type u) [Field F] [Field.FG F] (hchar : ringChar F ≠ 2)
    (h : ¬ Interpretable Language.ring ℤ Language.ring F) :
    Finite F :=
  not_infinite_iff_finite.mp (mt (interpretable_int_of_fg_field_iff_infinite F hchar).mpr h)

/-- Transitive interpretability transfer: any first-order structure `(L, N)` interpretable with
parameters in the ring $\mathbb{Z}$ is interpretable with parameters in every infinite finitely
generated field `F : Type u` with `ringChar F ≠ 2`. -/
@[megatheorem_corollary]
theorem interpretable_of_interpretable_int_fg_field
    {L : Language.{w₁, w₂}} {N : Type v} [L.Structure N]
    (F : Type u) [Field F] [Infinite F] [Field.FG F] (hchar : ringChar F ≠ 2)
    (hN : Interpretable L N Language.ring ℤ) :
    Interpretable L N Language.ring F :=
  hN.trans (interpretable_int_of_fg_field F hchar)

/-- Every ring `R : Type v` whose underlying additive group is a finitely generated free
$\mathbb{Z}$-module is interpretable with parameters in every infinite finitely generated field
`F : Type u` with `ringChar F ≠ 2`. -/
@[megatheorem_corollary]
theorem interpretable_free_finite_ring_of_fg_field
    (R : Type v) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (F : Type u) [Field F] [Infinite F] [Field.FG F] (hchar : ringChar F ≠ 2) :
    Interpretable Language.ring R Language.ring F :=
  interpretable_of_interpretable_int_fg_field F hchar
    (Interpretable.of_emptyInterpretable
      (FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite R).emptyInterpretable)

/-- For every algebraic number field `K : Type v`, its ring of algebraic integers
`NumberField.RingOfIntegers K` is interpretable with parameters in every infinite finitely
generated field `F : Type u` with `ringChar F ≠ 2`. -/
@[megatheorem_corollary]
theorem interpretable_ringOfIntegers_of_fg_field
    (K : Type v) [Field K] [NumberField K]
    (F : Type u) [Field F] [Infinite F] [Field.FG F] (hchar : ringChar F ≠ 2) :
    Interpretable Language.ring (NumberField.RingOfIntegers K) Language.ring F :=
  interpretable_free_finite_ring_of_fg_field (NumberField.RingOfIntegers K) F hchar

end MegatheoremCorollaries

end PaperLib.NumberTheory.Diophantine
