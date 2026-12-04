module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import PaperLib.NumberTheory.ArithmeticInterpretability.InjectiveInterpretation

import PaperLib.NumberTheory.ArithmeticInterpretability.DomainReduction
import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing
import PaperLib.NumberTheory.ArithmeticInterpretability.FunctionFieldInterp
import PaperLib.NumberTheory.ArithmeticInterpretability.NumberFieldInterp
import PaperLib.NumberTheory.ArithmeticInterpretability.RingGroupInterpretability
import Mathlib.Algebra.Field.ZMod

/-!
# Aschenbrenner–Khélif–Naziazeno–Scanlon Integral-Domain Interpretability Theorem

This module proves the Aschenbrenner–Khélif–Naziazeno–Scanlon (AKNS) theorem on first-order
interpretability of the ring of integers $\mathbb{Z}$ (`FirstOrder.Language.ring`) in every
infinite finitely generated commutative integral domain under standard Lean axioms, and derives
its unconditional
consequences across independent universes:
- arbitrary infinite finitely generated commutative integral domains (`IsFinitelyGeneratedRing R`
  and `Algebra.FiniteType ℤ R`), including characteristic-zero domains and rings of algebraic
  integers `NumberField.RingOfIntegers K`;
- univariate polynomial rings `Polynomial R` (in particular `Polynomial (ZMod p)` for prime $p$ and
  characteristic-$2$ `Polynomial (ZMod 2)`), multivariate polynomial rings `MvPolynomial (Fin n) R`
  for $n > 0$, and infinite prime quotients `R ⧸ P`;
- the exact dichotomy characterizing interpretability of $\mathbb{Z}$ in a finitely generated
  commutative integral domain $R$ by `Infinite R` (and its finiteness contrapositive);
- transitive transfer of interpretability from $\mathbb{Z}$ to any infinite finitely generated
  commutative integral domain $R$, including all finitely generated free $\mathbb{Z}$-algebras and
  rings of algebraic integers `NumberField.RingOfIntegers K`.

## Main declarations

- Main theorem:
  - `aschenbrennerKhelifNaziazenoScanlon_fg_domain_int`
- Unconditional consequences:
  - `interpretable_int_of_fg_domain`
  - `interpretable_int_of_finiteType_int_domain`
  - `interpretable_int_of_fg_domain_charZero`
  - `interpretable_int_ringOfIntegers_of_fg_domain`
  - `interpretable_int_polynomial_of_fg_domain`
  - `interpretable_int_polynomial_zmod`
  - `interpretable_int_polynomial_zmod_two`
  - `interpretable_int_mvPolynomial_of_fg_domain`
  - `interpretable_int_quotient_prime`
  - `interpretable_int_of_fg_domain_iff_infinite`
  - `finite_of_not_interpretable_int_fg_domain`
  - `interpretable_of_interpretable_int_fg_domain`
  - `interpretable_free_finite_ring_of_fg_domain`
  - `interpretable_ringOfIntegers_of_fg_domain`
-/

@[expose] public section

/-! ### Main AKNS Theorem -/

section MainTheorem

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Aschenbrenner–Khélif–Naziazeno–Scanlon Integral-Domain Interpretability Theorem**
(M. Aschenbrenner, A. Khélif, E. Naziazeno, and T. Scanlon, 2020, *Int. Math. Res. Not. IMRN*
2020(1), 112–166, Theorem A): for every infinite finitely generated commutative integral domain
`R : Type` (`IsFinitelyGeneratedRing R`), the ring of integers $\mathbb{Z}$ is interpretable with
parameters in $R$ in the first-order language of rings `FirstOrder.Language.ring`. -/
theorem aschenbrennerKhelifNaziazenoScanlon_fg_domain_int :
    ∀ (R : Type) [CommRing R] [IsDomain R] [Infinite R],
      IsFinitelyGeneratedRing R → Interpretable Language.ring ℤ Language.ring R := by
  intro R _ _ _ hfg
  have hch : CharP R (ringChar R) := ringChar.charP R
  rcases CharP.char_is_prime_or_zero R (ringChar R) with hp | h0
  · have : Fact (ringChar R).Prime := ⟨hp⟩
    obtain ⟨S, _, _, _, hinj, hfin, hSR⟩ :=
      FirstOrder.Ring.exists_finite_over_poly_interpretable R (ringChar R) hfg
    exact (FirstOrder.Ring.interpretable_int_of_finite_over_poly_zmod (ringChar R) S
      hinj hfin).trans hSR
  · have : CharP R 0 := h0 ▸ hch
    have : CharZero R := CharP.charP_to_charZero R
    obtain ⟨K, _, _, b, hb, hlocR⟩ :=
      FirstOrder.Ring.exists_numberField_localization_interpretable R hfg
    exact (FirstOrder.Ring.interpretable_int_localization_ringOfIntegers K b hb).trans hlocR

end MainTheorem

/-! ### Unconditional Standard Corollaries -/

section UnconditionalCorollaries

/- Allow ambient domains, interpreted structures, and number fields to inhabit independent
universes `u` and `v`. -/
universe u v

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private lemma infinite_polynomial_of_nontrivial (R : Type u) [CommRing R] [Nontrivial R] :
    Infinite (Polynomial R) := by
  refine Infinite.of_injective (fun n : ℕ ↦ (Polynomial.X : Polynomial R) ^ n) fun m n hmn ↦ ?_
  by_contra hne
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff m) hmn
  simp only [Polynomial.coeff_X_pow, ↓reduceIte, hne] at hc
  exact one_ne_zero hc

private lemma infinite_mvPolynomial_fin (R : Type u) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 0 < n) : Infinite (MvPolynomial (Fin n) R) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine Infinite.of_injective
    (fun k : ℕ ↦ (MvPolynomial.X i₀ : MvPolynomial (Fin n) R) ^ k) fun j k hjk ↦ ?_
  by_contra hne
  have hc := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff (Finsupp.single i₀ j)) hjk
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
  have hneq : Finsupp.single i₀ k ≠ Finsupp.single i₀ j := fun h ↦
    hne ((Finsupp.single_injective i₀ h).symm)
  simp only [↓reduceIte, hneq] at hc
  exact one_ne_zero hc

private lemma isFinitelyGeneratedRing_mvPolynomial_fin (R : Type u) [CommRing R]
    (hR : IsFinitelyGeneratedRing R) (n : ℕ) :
    IsFinitelyGeneratedRing (MvPolynomial (Fin n) R) := by
  classical
  obtain ⟨S, hS⟩ := hR
  let cHom : R →+* MvPolynomial (Fin n) R := MvPolynomial.C
  let T : Finset (MvPolynomial (Fin n) R) :=
    (Finset.univ.image MvPolynomial.X) ∪ (S.image cHom)
  let W : Subring (MvPolynomial (Fin n) R) := Subring.closure (T : Set (MvPolynomial (Fin n) R))
  have hX : ∀ i : Fin n, MvPolynomial.X i ∈ W := fun i ↦
    Subring.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  have hC : ∀ r : R, cHom r ∈ W := fun r ↦ by
    have hr : r ∈ Subring.closure (S : Set R) := hS.symm ▸ Subring.mem_top r
    have hmap : cHom r ∈ Subring.closure (cHom '' (S : Set R)) := by
      rw [← cHom.map_closure]
      exact Subring.mem_map.mpr ⟨r, hr, rfl⟩
    have hsub : cHom '' (S : Set R) ⊆ (T : Set (MvPolynomial (Fin n) R)) := by
      rw [← Finset.coe_image]
      exact Finset.coe_subset.mpr Finset.subset_union_right
    exact Subring.closure_mono hsub hmap
  refine ⟨T, top_unique fun p _ ↦ ?_⟩
  refine MvPolynomial.induction_on p hC (fun p₁ p₂ h₁ h₂ ↦ W.add_mem h₁ h₂)
    (fun p i hp ↦ W.mul_mem hp (hX i))

/-- Unconditional universe-polymorphic AKNS theorem: the ring of integers $\mathbb{Z}$ is
interpretable with parameters in every infinite finitely generated commutative integral domain
`R : Type u` in `FirstOrder.Language.ring`. -/
theorem interpretable_int_of_fg_domain (R : Type u) [CommRing R] [IsDomain R] [Infinite R]
    (hR : IsFinitelyGeneratedRing R) :
    Interpretable Language.ring ℤ Language.ring R := by
  obtain ⟨R₀, hCR, hDom, hInf, hR₀, ⟨eR⟩⟩ :=
    PaperLib.NumberTheory.ArithmeticInterpretability.exists_small_fg_domain_ringEquiv R hR
  let : CommRing R₀ := hCR
  have : IsDomain R₀ := hDom
  have : Infinite R₀ := hInf
  exact (FirstOrder.Ring.interpretable_congr (RingEquiv.refl ℤ) eR).mp
    (aschenbrennerKhelifNaziazenoScanlon_fg_domain_int R₀ hR₀)

/-- Unconditional AKNS theorem phrased via `Algebra.FiniteType ℤ R`: the ring of integers
$\mathbb{Z}$ is interpretable with parameters in every infinite commutative integral domain
`R : Type u` of finite type over $\mathbb{Z}$. -/
theorem interpretable_int_of_finiteType_int_domain (R : Type u) [CommRing R] [IsDomain R]
    [Infinite R] [Algebra.FiniteType ℤ R] :
    Interpretable Language.ring ℤ Language.ring R :=
  interpretable_int_of_fg_domain R
    ((isFinitelyGeneratedRing_iff_finiteType_int R).mpr ‹Algebra.FiniteType ℤ R›)

/-- Unconditional characteristic-zero specialization of AKNS: the ring of integers $\mathbb{Z}$ is
interpretable with parameters in every finitely generated commutative integral domain `R : Type u`
of characteristic zero. -/
theorem interpretable_int_of_fg_domain_charZero (R : Type u) [CommRing R] [IsDomain R]
    [CharZero R] (hR : IsFinitelyGeneratedRing R) :
    Interpretable Language.ring ℤ Language.ring R := by
  have : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  exact interpretable_int_of_fg_domain R hR

/-- Unconditional ring-of-integers specialization of AKNS: for every algebraic number field
`K : Type u`, the ring of integers $\mathbb{Z}$ is interpretable with parameters in
`NumberField.RingOfIntegers K`. -/
theorem interpretable_int_ringOfIntegers_of_fg_domain (K : Type u) [Field K] [NumberField K] :
    Interpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers K) := by
  have : Infinite (NumberField.RingOfIntegers K) :=
    Infinite.of_injective (Nat.cast : ℕ → NumberField.RingOfIntegers K) Nat.cast_injective
  exact interpretable_int_of_fg_domain (NumberField.RingOfIntegers K)
    (isFinitelyGeneratedRing_ringOfIntegers K)

/-- Unconditional polynomial-ring specialization of AKNS: for every finitely generated commutative
integral domain `R : Type u` (finite or infinite), the ring of integers $\mathbb{Z}$ is
interpretable with parameters in `Polynomial R`. -/
theorem interpretable_int_polynomial_of_fg_domain (R : Type u) [CommRing R] [IsDomain R]
    (hR : IsFinitelyGeneratedRing R) :
    Interpretable Language.ring ℤ Language.ring (Polynomial R) := by
  have : Infinite (Polynomial R) := infinite_polynomial_of_nontrivial R
  exact interpretable_int_of_fg_domain (Polynomial R) hR.polynomial

/-- Unconditional positive-characteristic polynomial specialization of AKNS: for every prime `p`,
the ring of integers $\mathbb{Z}$ is interpretable with parameters in `Polynomial (ZMod p)`. -/
theorem interpretable_int_polynomial_zmod (p : ℕ) [Fact p.Prime] :
    Interpretable Language.ring ℤ Language.ring (Polynomial (ZMod p)) :=
  interpretable_int_polynomial_of_fg_domain (ZMod p)
    (isFinitelyGeneratedRing_int.of_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective)

/-- Unconditional characteristic-$2$ polynomial specialization of AKNS: the ring of integers
$\mathbb{Z}$ is interpretable with parameters in `Polynomial (ZMod 2)`. -/
theorem interpretable_int_polynomial_zmod_two :
    Interpretable Language.ring ℤ Language.ring (Polynomial (ZMod 2)) :=
  interpretable_int_polynomial_zmod 2

/-- Unconditional multivariate polynomial-ring specialization of AKNS: for every finitely generated
commutative integral domain `R : Type u` (finite or infinite) and every positive `n : ℕ`, the ring
of integers $\mathbb{Z}$ is interpretable with parameters in `MvPolynomial (Fin n) R`. -/
theorem interpretable_int_mvPolynomial_of_fg_domain (R : Type u) [CommRing R] [IsDomain R]
    (hR : IsFinitelyGeneratedRing R) {n : ℕ} (hn : 0 < n) :
    Interpretable Language.ring ℤ Language.ring (MvPolynomial (Fin n) R) := by
  have : Infinite (MvPolynomial (Fin n) R) := infinite_mvPolynomial_fin R hn
  exact interpretable_int_of_fg_domain (MvPolynomial (Fin n) R)
    (isFinitelyGeneratedRing_mvPolynomial_fin R hR n)

/-- Unconditional prime-quotient specialization of AKNS: for every finitely generated commutative
ring `R : Type u` and prime ideal `P : Ideal R` with infinite quotient `R ⧸ P`, the ring of
integers $\mathbb{Z}$ is interpretable with parameters in `R ⧸ P`. -/
theorem interpretable_int_quotient_prime (R : Type u) [CommRing R]
    (hR : IsFinitelyGeneratedRing R) (P : Ideal R) [P.IsPrime] [Infinite (R ⧸ P)] :
    Interpretable Language.ring ℤ Language.ring (R ⧸ P) :=
  interpretable_int_of_fg_domain (R ⧸ P)
    (hR.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective)

/-- Exact finiteness–interpretability dichotomy for finitely generated commutative integral domains:
$\mathbb{Z}$ is interpretable with parameters in `R` if and only if `R` is infinite. -/
theorem interpretable_int_of_fg_domain_iff_infinite (R : Type u) [CommRing R] [IsDomain R]
    (hR : IsFinitelyGeneratedRing R) :
    Interpretable Language.ring ℤ Language.ring R ↔ Infinite R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ interpretable_int_of_fg_domain R hR⟩
  by_contra hnot
  have : Finite R := not_infinite_iff_finite.mp hnot
  exact not_interpretable_of_finite_of_infinite h

/-- Finiteness contrapositive of AKNS: any finitely generated commutative integral domain `R` that
does not interpret $\mathbb{Z}$ with parameters must be finite. -/
theorem finite_of_not_interpretable_int_fg_domain (R : Type u) [CommRing R] [IsDomain R]
    (hR : IsFinitelyGeneratedRing R) (h : ¬ Interpretable Language.ring ℤ Language.ring R) :
    Finite R :=
  not_infinite_iff_finite.mp fun _ ↦ h (interpretable_int_of_fg_domain R hR)

/-- Transitive transfer from $\mathbb{Z}$ to any infinite finitely generated commutative integral
domain `R`: every `L`-structure `N : Type v` interpretable with parameters in $\mathbb{Z}$ is
interpretable with parameters in `R`. -/
theorem interpretable_of_interpretable_int_fg_domain {L : Language} {N : Type v} [L.Structure N]
    (R : Type u) [CommRing R] [IsDomain R] [Infinite R] (hR : IsFinitelyGeneratedRing R)
    (hN : Interpretable L N Language.ring ℤ) :
    Interpretable L N Language.ring R :=
  hN.trans (interpretable_int_of_fg_domain R hR)

/-- Every associative unital ring `A : Type v` whose underlying additive group is a finitely
generated free $\mathbb{Z}$-module is interpretable with parameters in every infinite finitely
generated commutative integral domain `R : Type u`. -/
theorem interpretable_free_finite_ring_of_fg_domain (A : Type v) [Ring A]
    [Module.Free ℤ A] [Module.Finite ℤ A]
    (R : Type u) [CommRing R] [IsDomain R] [Infinite R] (hR : IsFinitelyGeneratedRing R) :
    Interpretable Language.ring A Language.ring R :=
  interpretable_of_interpretable_int_fg_domain R hR
    (Interpretable.of_emptyInterpretable
      (FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite A).emptyInterpretable)

/-- For every algebraic number field `K : Type v`, its ring of algebraic integers
`NumberField.RingOfIntegers K` is interpretable with parameters in every infinite finitely
generated commutative integral domain `R : Type u`. -/
theorem interpretable_ringOfIntegers_of_fg_domain (K : Type v) [Field K] [NumberField K]
    (R : Type u) [CommRing R] [IsDomain R] [Infinite R] (hR : IsFinitelyGeneratedRing R) :
    Interpretable Language.ring (NumberField.RingOfIntegers K) Language.ring R :=
  interpretable_free_finite_ring_of_fg_domain (NumberField.RingOfIntegers K) R hR

end UnconditionalCorollaries
