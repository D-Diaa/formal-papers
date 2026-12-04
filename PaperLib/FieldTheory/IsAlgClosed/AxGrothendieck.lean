module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Valuation

/-!
# Lefschetz Transfer and the Ax–Grothendieck Theorem for Affine Varieties

This module develops universe-polymorphic Lefschetz transfer for algebraically closed fields,
constructs a first-order encoding of bounded-degree polynomial endomorphisms of affine varieties
over the language of rings, and proves the Ax–Grothendieck theorem together with sharp separating
counterexamples over non-algebraically-closed fields.

1. **Lefschetz transfer and elementary equivalence**: completeness of `Theory.ACF p` yields
   universe-polymorphic elementary equivalence of algebraically closed fields of the same
   characteristic (`FirstOrder.Field.realize_sentence_iff_models_ACF`,
   `FirstOrder.Field.elementarilyEquivalent_of_charP`,
   `FirstOrder.Field.realize_sentence_iff_of_charP`,
   `FirstOrder.Field.realize_sentence_iff_of_charZero`), infinite- and cofinite-prime Lefschetz
   transfer in characteristic zero (`FirstOrder.Field.realize_sentence_charZero_iff_infinite_prime`,
   `FirstOrder.Field.realize_sentence_charZero_iff_cofinite_prime`,
   `FirstOrder.Field.realize_sentence_charZero_of_eventually_prime`), and universal transfer from
   all prime-characteristic algebraic closures
   (`FirstOrder.Field.realize_sentence_of_forall_prime`).
2. **First-order encoding of bounded-degree polynomial endomorphisms**: monomials of total degree
   at most `d` in `n` variables are indexed by `FirstOrder.Field.BoundedExponents n d` with
   `FirstOrder.Field.boundedExponentsEquiv`, `FirstOrder.Field.mvPolyOfCoeff`,
   `FirstOrder.Field.boundedTotalDegreeEquiv`, and `FirstOrder.Field.genericMvPoly`. Composing
   `FirstOrder.Ring.termOfFreeCommRing` with `Term.subst` and finite quantifiers yields
   `FirstOrder.Field.axGrothendieckVarietySentence n m d D`, whose exact bidirectional semantics
   over any commutative ring is `FirstOrder.Field.realize_axGrothendieckVarietySentence`.
3. **The Ax–Grothendieck theorem and sharpness**: over `AlgebraicClosure (ZMod p)`, adjoining the
   finitely many coefficients of `f` and target coordinates to `ZMod p` yields a finite subfield
   where injectivity forces surjectivity on any `f`-invariant subset `V`
   (`MvPolynomial.surjOn_eval_algebraicClosure_zmod_of_injOn`). Lefschetz transfer and Hilbert's
   Basis Theorem then establish the full Ax–Grothendieck theorem for every closed affine variety
   `MvPolynomial.zeroLocus K I` over any algebraically closed field `K`
   (`MvPolynomial.surjOn_eval_zeroLocus_of_injOn`, `MvPolynomial.bijOn_eval_zeroLocus_of_injOn`,
   `MvPolynomial.surjective_eval_of_injective`, `MvPolynomial.bijective_eval_of_injective`,
   `Complex.surjOn_eval_zeroLocus_of_injOn`, `Complex.surjective_eval_of_injective`), with
   sharpness witnessed by `x ↦ x ^ 3` over `ℚ` and Frobenius `x ↦ x ^ p` over `RatFunc k`
   (`Rat.exists_injective_not_surjective_mvPolynomial_eval`,
   `RatFunc.exists_injective_not_surjective_mvPolynomial_eval`).

## Main declarations
- `FirstOrder.Field.realize_sentence_iff_models_ACF`,
  `FirstOrder.Field.elementarilyEquivalent_of_charP`,
  `FirstOrder.Field.realize_sentence_iff_of_charP`,
  `FirstOrder.Field.realize_sentence_iff_of_charZero`,
  `FirstOrder.Field.realize_sentence_algebraicClosure_zmod_iff`,
  `FirstOrder.Field.realize_sentence_charZero_iff_infinite_ACF_prime`,
  `FirstOrder.Field.realize_sentence_charZero_iff_cofinite_ACF_prime`,
  `FirstOrder.Field.realize_sentence_charZero_iff_infinite_prime`,
  `FirstOrder.Field.realize_sentence_charZero_iff_cofinite_prime`,
  `FirstOrder.Field.realize_sentence_charZero_of_eventually_prime`,
  `FirstOrder.Field.realize_sentence_of_forall_prime`
- `FirstOrder.Field.BoundedExponents`, `FirstOrder.Field.boundedExponentsEquiv`,
  `FirstOrder.Field.instFintypeBoundedExponents`, `FirstOrder.Field.mvPolyOfCoeff`,
  `FirstOrder.Field.boundedTotalDegreeEquiv`, `FirstOrder.Field.genericMvPoly`,
  `FirstOrder.Field.evalGenericPolyTerm`, `FirstOrder.Field.axGrothendieckVarietySentence`,
  `FirstOrder.Field.realize_axGrothendieckVarietySentence`
- `MvPolynomial.surjOn_eval_algebraicClosure_zmod_of_injOn`,
  `FirstOrder.Field.realize_axGrothendieckVarietySentence_algebraicClosure_zmod`,
  `FirstOrder.Field.realize_axGrothendieckVarietySentence_of_isAlgClosed`,
  `MvPolynomial.surjOn_eval_setOf_of_injOn`, `MvPolynomial.surjOn_eval_zeroLocus_of_injOn`,
  `MvPolynomial.bijOn_eval_zeroLocus_of_injOn`, `MvPolynomial.surjective_eval_of_injective`,
  `MvPolynomial.bijective_eval_of_injective`, `Complex.surjOn_eval_zeroLocus_of_injOn`,
  `Complex.surjective_eval_of_injective`
- `Rat.exists_injective_not_surjective_mvPolynomial_eval`,
  `RatFunc.exists_injective_not_surjective_mvPolynomial_eval`
-/

/-! ### Part 1: Lefschetz Transfer and Elementary Equivalence for Algebraically Closed Fields -/

@[expose] public section

namespace FirstOrder.Field

open FirstOrder.Language FirstOrder.Ring

section LefschetzTransfer

/-- An algebraically closed field `K` of characteristic `p` in any universe realizes a first-order
ring sentence `φ` if and only if `Theory.ACF p` models `φ`. -/
theorem realize_sentence_iff_models_ACF {K : Type*} [Field K] {p : ℕ} [CharP K p]
    [IsAlgClosed K] [CompatibleRing K] (φ : Language.ring.Sentence) :
    K ⊨ φ ↔ Theory.ACF p ⊨ᵇ φ :=
  (ACF_isComplete (CharP.char_is_prime_or_zero K p)).realize_sentence_iff φ K

/-- Any two algebraically closed fields of the same characteristic `p` (in arbitrary universes)
are elementarily equivalent in the language of rings. -/
theorem elementarilyEquivalent_of_charP (p : ℕ) {K L : Type*} [Field K] [Field L]
    [CharP K p] [CharP L p] [IsAlgClosed K] [IsAlgClosed L]
    [CompatibleRing K] [CompatibleRing L] :
    K ≅[Language.ring] L :=
  (ACF_isComplete (CharP.char_is_prime_or_zero K p)).models_elementarily_equivalent K L

/-- Any two algebraically closed fields of the same characteristic `p` (in arbitrary universes)
satisfy the same first-order sentences in the language of rings. -/
theorem realize_sentence_iff_of_charP (p : ℕ) {K L : Type*} [Field K] [Field L]
    [CharP K p] [CharP L p] [IsAlgClosed K] [IsAlgClosed L]
    [CompatibleRing K] [CompatibleRing L] (φ : Language.ring.Sentence) :
    K ⊨ φ ↔ L ⊨ φ :=
  (elementarilyEquivalent_of_charP p (K := K) (L := L)).realize_sentence φ

/-- Any two algebraically closed fields of characteristic zero (in arbitrary universes) satisfy the
same first-order sentences in the language of rings. -/
theorem realize_sentence_iff_of_charZero {K L : Type*} [Field K] [Field L]
    [CharZero K] [CharZero L] [IsAlgClosed K] [IsAlgClosed L]
    [CompatibleRing K] [CompatibleRing L] (φ : Language.ring.Sentence) :
    K ⊨ φ ↔ L ⊨ φ :=
  realize_sentence_iff_of_charP 0 (K := K) (L := L) φ

/-- For every prime `p`, the algebraic closure of `ZMod p` realizes a ring sentence `φ` if and only
if `Theory.ACF p` models `φ`. -/
theorem realize_sentence_algebraicClosure_zmod_iff (p : ℕ) [Fact p.Prime]
    (φ : Language.ring.Sentence) :
    @Sentence.Realize _ (AlgebraicClosure (ZMod p)) (compatibleRingOfRing _).toStructure φ ↔
      Theory.ACF p ⊨ᵇ φ := by
  let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
  exact realize_sentence_iff_models_ACF (K := AlgebraicClosure (ZMod p)) (p := p) φ

/-- Lefschetz transfer (infinite-primes form via `Theory.ACF`): an algebraically closed field of
characteristic zero in any universe realizes `φ` iff `Theory.ACF p` models `φ` for infinitely many
primes `p`. -/
theorem realize_sentence_charZero_iff_infinite_ACF_prime {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [CompatibleRing K] (φ : Language.ring.Sentence) :
    K ⊨ φ ↔ Set.Infinite { p : Nat.Primes | Theory.ACF p ⊨ᵇ φ } :=
  (realize_sentence_iff_models_ACF (K := K) (p := 0) φ).trans
    ACF_zero_realize_iff_infinite_ACF_prime_realize

/-- Lefschetz transfer (cofinite-primes form via `Theory.ACF`): an algebraically closed field of
characteristic zero in any universe realizes `φ` iff `Theory.ACF p` fails to model `φ` for only
finitely many primes `p`. -/
theorem realize_sentence_charZero_iff_cofinite_ACF_prime {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [CompatibleRing K] (φ : Language.ring.Sentence) :
    K ⊨ φ ↔ Set.Finite { p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ φ } :=
  (realize_sentence_iff_models_ACF (K := K) (p := 0) φ).trans
    ACF_zero_realize_iff_finite_ACF_prime_not_realize

private theorem image_primes_realize_eq (φ : Language.ring.Sentence) :
    ((↑) : Nat.Primes → ℕ) '' { p : Nat.Primes | Theory.ACF p ⊨ᵇ φ } =
      { p : ℕ | ∃ _ : Fact p.Prime,
        @Sentence.Realize _ (AlgebraicClosure (ZMod p))
          (compatibleRingOfRing _).toStructure φ } := by
  ext p
  refine ⟨?_, fun ⟨hp, hreal⟩ ↦
    ⟨⟨p, hp.out⟩, (realize_sentence_algebraicClosure_zmod_iff p φ).mp hreal, rfl⟩⟩
  rintro ⟨⟨q, hq⟩, hmod, rfl⟩
  have hfact : Fact q.Prime := ⟨hq⟩
  exact ⟨hfact, (realize_sentence_algebraicClosure_zmod_iff q φ).mpr hmod⟩

private theorem image_primes_not_realize_eq (φ : Language.ring.Sentence) :
    ((↑) : Nat.Primes → ℕ) '' { p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ φ } =
      { p : ℕ | ∃ _ : Fact p.Prime,
        ¬ @Sentence.Realize _ (AlgebraicClosure (ZMod p))
            (compatibleRingOfRing _).toStructure φ } := by
  ext p
  refine ⟨?_, fun ⟨hp, hreal⟩ ↦
    ⟨⟨p, hp.out⟩, mt (realize_sentence_algebraicClosure_zmod_iff p φ).mpr hreal, rfl⟩⟩
  rintro ⟨⟨q, hq⟩, hmod, rfl⟩
  have hfact : Fact q.Prime := ⟨hq⟩
  exact ⟨hfact, mt (realize_sentence_algebraicClosure_zmod_iff q φ).mp hmod⟩

/-- Lefschetz transfer (infinite-primes form via `AlgebraicClosure (ZMod p)`): an algebraically
closed field of characteristic zero in any universe realizes `φ` iff `AlgebraicClosure (ZMod p)`
realizes `φ` for infinitely many primes `p`. -/
theorem realize_sentence_charZero_iff_infinite_prime {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [CompatibleRing K] (φ : Language.ring.Sentence) :
    K ⊨ φ ↔ Set.Infinite { p : ℕ | ∃ _ : Fact p.Prime,
      @Sentence.Realize _ (AlgebraicClosure (ZMod p)) (compatibleRingOfRing _).toStructure φ } := by
  rw [realize_sentence_charZero_iff_infinite_ACF_prime (K := K) φ, ← image_primes_realize_eq φ,
    Set.infinite_image_iff Subtype.val_injective.injOn]
  rfl

/-- Lefschetz transfer (cofinite-primes form via `AlgebraicClosure (ZMod p)`): an algebraically
closed field of characteristic zero in any universe realizes `φ` iff `AlgebraicClosure (ZMod p)`
fails to realize `φ` for only finitely many primes `p`. -/
theorem realize_sentence_charZero_iff_cofinite_prime {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [CompatibleRing K] (φ : Language.ring.Sentence) :
    K ⊨ φ ↔ Set.Finite { p : ℕ | ∃ _ : Fact p.Prime,
      ¬ @Sentence.Realize _ (AlgebraicClosure (ZMod p))
          (compatibleRingOfRing _).toStructure φ } := by
  rw [realize_sentence_charZero_iff_cofinite_ACF_prime (K := K) φ, ← image_primes_not_realize_eq φ,
    Set.finite_image_iff Subtype.val_injective.injOn]
  rfl

/-- If a first-order ring sentence `φ` holds in `AlgebraicClosure (ZMod p)` for all sufficiently
large primes `p`, then `φ` holds in every algebraically closed field of characteristic zero. -/
theorem realize_sentence_charZero_of_eventually_prime {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [CompatibleRing K] {φ : Language.ring.Sentence}
    (h : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      @Sentence.Realize _ (AlgebraicClosure (ZMod p)) (compatibleRingOfRing _).toStructure φ) :
    K ⊨ φ := by
  rw [realize_sentence_charZero_iff_cofinite_prime (K := K) φ]
  rcases h with ⟨N, hN⟩
  refine (Set.finite_lt_nat N).subset fun p ⟨_, hnot⟩ ↦ ?_
  by_contra hlt
  exact hnot (hN p (Nat.le_of_not_lt hlt))

/-- Universal Lefschetz transfer across all characteristics: if a first-order ring sentence `φ`
holds in `AlgebraicClosure (ZMod p)` for every prime `p`, then `φ` holds in every algebraically
closed field `K` (of arbitrary characteristic and arbitrary universe). -/
theorem realize_sentence_of_forall_prime {K : Type*} [Field K] [IsAlgClosed K]
    [CompatibleRing K] {φ : Language.ring.Sentence}
    (h : ∀ (p : ℕ) [Fact p.Prime],
      @Sentence.Realize _ (AlgebraicClosure (ZMod p)) (compatibleRingOfRing _).toStructure φ) :
    K ⊨ φ := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · have hfact : Fact p.Prime := ⟨hprime⟩
    let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
    exact (realize_sentence_iff_of_charP p (K := K) (L := AlgebraicClosure (ZMod p)) φ).mpr (h p)
  · have : CharZero K := CharP.charP_to_charZero K
    exact realize_sentence_charZero_of_eventually_prime (K := K) ⟨0, fun q _ _ ↦ h q⟩

end LefschetzTransfer

/-! ### Part 2: First-Order Encoding of Bounded-Degree Polynomial Endomorphisms -/

section GenericPolynomialEncoding

/-- Canonical subtype of `n`-variable monomial exponent vectors of total degree at most `d`. -/
abbrev BoundedExponents (n d : ℕ) : Type :=
  { e : Fin n →₀ ℕ // (e.sum fun _ k ↦ k) ≤ d }

/-- Explicit bijection between `BoundedExponents n d` and `n`-tuples in `Fin (d + 1)` with
coordinate sum at most `d`. -/
noncomputable def boundedExponentsEquiv (n d : ℕ) :
    BoundedExponents n d ≃ { f : Fin n → Fin (d + 1) // ∑ i, (f i : ℕ) ≤ d } where
  toFun e :=
    ⟨fun i ↦ ⟨e.1 i, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans <| by
        simpa [Finsupp.sum_fintype] using e.2⟩,
      by simpa [Finsupp.sum_fintype] using e.2⟩
  invFun f :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f.1 i : ℕ)),
      by simpa [Finsupp.sum_fintype] using f.2⟩
  left_inv e := by
    ext i
    simp
  right_inv f := by
    ext i
    simp

/-- The forward map `boundedExponentsEquiv n d` preserves every coordinate exponent. -/
@[simp]
theorem boundedExponentsEquiv_apply_val (n d : ℕ) (e : BoundedExponents n d) (i : Fin n) :
    ((boundedExponentsEquiv n d e).1 i : ℕ) = e.1 i := rfl

/-- The inverse map `(boundedExponentsEquiv n d).symm` preserves every coordinate exponent. -/
@[simp]
theorem boundedExponentsEquiv_symm_apply_val (n d : ℕ)
    (f : { f : Fin n → Fin (d + 1) // ∑ i, (f i : ℕ) ≤ d }) (i : Fin n) :
    ((boundedExponentsEquiv n d).symm f).1 i = (f.1 i : ℕ) := rfl

/-- Canonical `Fintype` instance on `BoundedExponents n d` induced by `boundedExponentsEquiv`. -/
noncomputable instance instFintypeBoundedExponents (n d : ℕ) : Fintype (BoundedExponents n d) :=
  Fintype.ofEquiv _ (boundedExponentsEquiv n d).symm

/-- Reconstructs the `n`-variable polynomial of total degree at most `d` over `R` from its
coefficient family `c : BoundedExponents n d → R`. -/
noncomputable def mvPolyOfCoeff {R : Type*} [CommSemiring R] {n d : ℕ}
    (c : BoundedExponents n d → R) : MvPolynomial (Fin n) R :=
  ∑ e : BoundedExponents n d, MvPolynomial.monomial e.1 (c e)

/-- Definitional expansion of `mvPolyOfCoeff` as a finite sum of monomials. -/
theorem mvPolyOfCoeff_def {R : Type*} [CommSemiring R] {n d : ℕ}
    (c : BoundedExponents n d → R) :
    mvPolyOfCoeff c = ∑ e : BoundedExponents n d, MvPolynomial.monomial e.1 (c e) := rfl

/-- Coefficient formula for `mvPolyOfCoeff c` at any exponent vector `s : Fin n →₀ ℕ`. -/
theorem coeff_mvPolyOfCoeff {R : Type*} [CommSemiring R] {n d : ℕ}
    (c : BoundedExponents n d → R) (s : Fin n →₀ ℕ) :
    (mvPolyOfCoeff c).coeff s = if hs : (s.sum fun _ k ↦ k) ≤ d then c ⟨s, hs⟩ else 0 := by
  classical
  rw [mvPolyOfCoeff, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hs
  · rw [Finset.sum_eq_single ⟨s, hs⟩]
    · simp
    · intro e _ hne
      rw [ite_eq_right]
      exact fun heq ↦ hne (Subtype.ext heq)
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [ite_eq_right]
    exact fun heq ↦ hs (heq ▸ e.2)

/-- For any bounded exponent `e : BoundedExponents n d`, the `e`-th coefficient of
`mvPolyOfCoeff c` is `c e`. -/
@[simp]
theorem coeff_mvPolyOfCoeff_of_le {R : Type*} [CommSemiring R] {n d : ℕ}
    (c : BoundedExponents n d → R) (e : BoundedExponents n d) :
    (mvPolyOfCoeff c).coeff e.1 = c e := by
  rw [coeff_mvPolyOfCoeff, dite_eq_left e.2]

/-- Every polynomial constructed via `mvPolyOfCoeff` has total degree at most `d`. -/
theorem totalDegree_mvPolyOfCoeff_le {R : Type*} [CommSemiring R] {n d : ℕ}
    (c : BoundedExponents n d → R) :
    (mvPolyOfCoeff c).totalDegree ≤ d :=
  MvPolynomial.totalDegree_finsetSum_le fun e _ ↦
    (MvPolynomial.totalDegree_monomial_le e.1 (c e)).trans e.2

/-- Every polynomial of total degree at most `d` is recovered from its bounded-degree coefficient
vector by `mvPolyOfCoeff`. -/
theorem mvPolyOfCoeff_coeff {R : Type*} [CommSemiring R] {n d : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.totalDegree ≤ d) :
    mvPolyOfCoeff (fun e : BoundedExponents n d ↦ p.coeff e.1) = p := by
  ext s
  rw [coeff_mvPolyOfCoeff]
  split_ifs with hs
  · rfl
  · symm
    by_contra hne
    exact hs ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hp)

/-- Explicit evaluation formula for `mvPolyOfCoeff c` at a point `x : Fin n → R`. -/
theorem eval_mvPolyOfCoeff {R : Type*} [CommSemiring R] {n d : ℕ}
    (c : BoundedExponents n d → R) (x : Fin n → R) :
    MvPolynomial.eval x (mvPolyOfCoeff c) =
      ∑ e : BoundedExponents n d, c e * ∏ i : Fin n, x i ^ e.1 i := by
  rw [mvPolyOfCoeff, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- Canonical equivalence between coefficient families `BoundedExponents n d → R` and polynomials
in `MvPolynomial (Fin n) R` of total degree at most `d`. -/
noncomputable def boundedTotalDegreeEquiv (R : Type*) [CommSemiring R] (n d : ℕ) :
    (BoundedExponents n d → R) ≃ { p : MvPolynomial (Fin n) R // p.totalDegree ≤ d } where
  toFun c := ⟨mvPolyOfCoeff c, totalDegree_mvPolyOfCoeff_le c⟩
  invFun p := fun e ↦ p.1.coeff e.1
  left_inv c := funext fun e ↦ coeff_mvPolyOfCoeff_of_le c e
  right_inv p := Subtype.ext (mvPolyOfCoeff_coeff p.2)

/-- The underlying polynomial of `boundedTotalDegreeEquiv R n d c` is `mvPolyOfCoeff c`. -/
@[simp]
theorem boundedTotalDegreeEquiv_apply {R : Type*} [CommSemiring R] (n d : ℕ)
    (c : BoundedExponents n d → R) :
    (boundedTotalDegreeEquiv R n d c).1 = mvPolyOfCoeff c := rfl

/-- The inverse `(boundedTotalDegreeEquiv R n d).symm` extracts the `e`-th coefficient of `p`. -/
@[simp]
theorem boundedTotalDegreeEquiv_symm_apply {R : Type*} [CommSemiring R] (n d : ℕ)
    (p : { p : MvPolynomial (Fin n) R // p.totalDegree ≤ d }) (e : BoundedExponents n d) :
    (boundedTotalDegreeEquiv R n d).symm p e = p.1.coeff e.1 := rfl

/-- Generic `n`-variable polynomial of total degree at most `d` in the free commutative ring, with
left variables indexing coefficients and right variables indexing the `n` indeterminates. -/
noncomputable def genericMvPoly (n d : ℕ) : FreeCommRing (BoundedExponents n d ⊕ Fin n) :=
  ∑ e : BoundedExponents n d,
    FreeCommRing.of (Sum.inl e) * ∏ i : Fin n, FreeCommRing.of (Sum.inr i) ^ e.1 i

/-- Definitional expansion of `genericMvPoly n d`. -/
theorem genericMvPoly_def (n d : ℕ) :
    genericMvPoly n d = ∑ e : BoundedExponents n d,
      FreeCommRing.of (Sum.inl e) * ∏ i : Fin n, FreeCommRing.of (Sum.inr i) ^ e.1 i := rfl

/-- Lifting `genericMvPoly n d` along a coefficient vector `c` and a point `x` computes
`MvPolynomial.eval x (mvPolyOfCoeff c)` in any commutative ring `R`. -/
theorem lift_genericMvPoly {R : Type*} [CommRing R] {n d : ℕ}
    (c : BoundedExponents n d → R) (x : Fin n → R) :
    FreeCommRing.lift (Sum.elim c x) (genericMvPoly n d) =
      MvPolynomial.eval x (mvPolyOfCoeff c) := by
  rw [genericMvPoly, eval_mvPolyOfCoeff, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [map_mul, map_prod, map_pow, FreeCommRing.lift_of, Sum.elim_inl, Sum.elim_inr]

/-- First-order ring term evaluating the generic `n`-variable polynomial of total degree at most
`d` with coefficients at `cIdx` on the tuple of argument terms `args`. -/
noncomputable def evalGenericPolyTerm {α : Type*} (n d : ℕ)
    (cIdx : BoundedExponents n d → α) (args : Fin n → Language.ring.Term α) :
    Language.ring.Term α :=
  (termOfFreeCommRing (genericMvPoly n d)).subst (Sum.elim (fun e ↦ Term.var (cIdx e)) args)

/-- Definitional formula for `evalGenericPolyTerm`. -/
theorem evalGenericPolyTerm_def {α : Type*} (n d : ℕ)
    (cIdx : BoundedExponents n d → α) (args : Fin n → Language.ring.Term α) :
    evalGenericPolyTerm n d cIdx args =
      (termOfFreeCommRing (genericMvPoly n d)).subst
        (Sum.elim (fun e ↦ Term.var (cIdx e)) args) := rfl

/-- Realizing `evalGenericPolyTerm n d cIdx args` in a compatible commutative ring `R` evaluates
the reconstructed polynomial `mvPolyOfCoeff (v ∘ cIdx)` at the realized arguments. -/
@[simp]
theorem realize_evalGenericPolyTerm {α : Type*} {R : Type*} [CommRing R] [CompatibleRing R]
    (n d : ℕ) (cIdx : BoundedExponents n d → α) (args : Fin n → Language.ring.Term α)
    (v : α → R) :
    (evalGenericPolyTerm n d cIdx args).realize v =
      MvPolynomial.eval (fun i ↦ (args i).realize v) (mvPolyOfCoeff fun e ↦ v (cIdx e)) := by
  rw [evalGenericPolyTerm, Term.realize_subst, realize_termOfFreeCommRing]
  have hfun : (fun a : BoundedExponents n d ⊕ Fin n ↦
      (Sum.elim (fun e ↦ Term.var (cIdx e)) args a).realize v) =
      Sum.elim (fun e ↦ v (cIdx e)) (fun i ↦ (args i).realize v) := by
    ext a
    cases a <;> rfl
  rw [hfun, lift_genericMvPoly]

end GenericPolynomialEncoding

end FirstOrder.Field

end

public section

namespace FirstOrder.Field

open FirstOrder.Language FirstOrder.Ring

section VarietySentence

private noncomputable def inZeroLocusFormula {α : Type*} (n m D : ℕ)
    (gIdx : Fin m → BoundedExponents n D → α) (args : Fin n → Language.ring.Term α) :
    Language.ring.Formula α :=
  Formula.iInf fun j : Fin m ↦ Term.equal (evalGenericPolyTerm n D (gIdx j) args) 0

private theorem realize_inZeroLocusFormula {α : Type*} {R : Type*} [CommRing R]
    [CompatibleRing R] (n m D : ℕ) (gIdx : Fin m → BoundedExponents n D → α)
    (args : Fin n → Language.ring.Term α) (v : α → R) :
    (inZeroLocusFormula n m D gIdx args).Realize v ↔
      ∀ j : Fin m,
        MvPolynomial.eval (fun i ↦ (args i).realize v)
          (mvPolyOfCoeff fun e ↦ v (gIdx j e)) = 0 := by
  simp [inZeroLocusFormula]

private noncomputable def mapsToVarietyFormula {α : Type*} (n m d D : ℕ)
    (gIdx : Fin m → BoundedExponents n D → α) (fIdx : Fin n → BoundedExponents n d → α) :
    Language.ring.Formula α :=
  Formula.iAlls (Fin n) <|
    (inZeroLocusFormula n m D (fun j e ↦ Sum.inl (gIdx j e)) (fun i ↦ Term.var (Sum.inr i))).imp
      (inZeroLocusFormula n m D (fun j e ↦ Sum.inl (gIdx j e)) fun i ↦
        evalGenericPolyTerm n d (fun e ↦ Sum.inl (fIdx i e)) fun k ↦ Term.var (Sum.inr k))

private theorem realize_mapsToVarietyFormula {α : Type*} {R : Type*} [CommRing R]
    [CompatibleRing R] (n m d D : ℕ) (gIdx : Fin m → BoundedExponents n D → α)
    (fIdx : Fin n → BoundedExponents n d → α) (v : α → R) :
    (mapsToVarietyFormula n m d D gIdx fIdx).Realize v ↔
      Set.MapsTo (fun x i ↦ MvPolynomial.eval x (mvPolyOfCoeff fun e ↦ v (fIdx i e)))
        { x | ∀ j, MvPolynomial.eval x (mvPolyOfCoeff fun e ↦ v (gIdx j e)) = 0 }
        { x | ∀ j, MvPolynomial.eval x (mvPolyOfCoeff fun e ↦ v (gIdx j e)) = 0 } := by
  simp [mapsToVarietyFormula, realize_inZeroLocusFormula, Set.MapsTo]

private noncomputable def injOnVarietyFormula {α : Type*} (n m d D : ℕ)
    (gIdx : Fin m → BoundedExponents n D → α) (fIdx : Fin n → BoundedExponents n d → α) :
    Language.ring.Formula α :=
  Formula.iAlls (Fin n ⊕ Fin n) <|
    let xV : Fin n → Language.ring.Term (α ⊕ (Fin n ⊕ Fin n)) := fun i ↦ Term.var (.inr (.inl i))
    let yV : Fin n → Language.ring.Term (α ⊕ (Fin n ⊕ Fin n)) := fun i ↦ Term.var (.inr (.inr i))
    (inZeroLocusFormula n m D (fun j e ↦ .inl (gIdx j e)) xV ⊓
      inZeroLocusFormula n m D (fun j e ↦ .inl (gIdx j e)) yV ⊓
      Formula.iInf fun i : Fin n ↦
        Term.equal (evalGenericPolyTerm n d (fun e ↦ .inl (fIdx i e)) xV)
          (evalGenericPolyTerm n d (fun e ↦ .inl (fIdx i e)) yV)).imp
      (Formula.iInf fun i : Fin n ↦ Term.equal (xV i) (yV i))

private theorem realize_injOnVarietyFormula {α : Type*} {R : Type*} [CommRing R]
    [CompatibleRing R] (n m d D : ℕ) (gIdx : Fin m → BoundedExponents n D → α)
    (fIdx : Fin n → BoundedExponents n d → α) (v : α → R) :
    (injOnVarietyFormula n m d D gIdx fIdx).Realize v ↔
      Set.InjOn (fun x i ↦ MvPolynomial.eval x (mvPolyOfCoeff fun e ↦ v (fIdx i e)))
        { x | ∀ j, MvPolynomial.eval x (mvPolyOfCoeff fun e ↦ v (gIdx j e)) = 0 } := by
  simp only [injOnVarietyFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    realize_inZeroLocusFormula, Formula.realize_iInf, Formula.realize_equal,
    realize_evalGenericPolyTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h x hx y hy hxy ↦ funext fun i ↦
      h (Sum.elim x y) ⟨⟨hx, hy⟩, fun k ↦ congr_fun hxy k⟩ i,
    fun h xy ⟨⟨hx, hy⟩, hxy⟩ i ↦ congr_fun (h hx hy (funext hxy)) i⟩

private noncomputable def surjOnVarietyFormula {α : Type*} (n m d D : ℕ)
    (gIdx : Fin m → BoundedExponents n D → α) (fIdx : Fin n → BoundedExponents n d → α) :
    Language.ring.Formula α :=
  Formula.iAlls (Fin n) <|
    (inZeroLocusFormula n m D (fun j e ↦ .inl (gIdx j e)) fun i ↦ Term.var (.inr i)).imp <|
      Formula.iExs (Fin n) <|
        inZeroLocusFormula n m D (fun j e ↦ .inl (.inl (gIdx j e))) (fun i ↦ Term.var (.inr i)) ⊓
          Formula.iInf fun i : Fin n ↦
            Term.equal
              (evalGenericPolyTerm n d (fun e ↦ .inl (.inl (fIdx i e))) fun k ↦ Term.var (.inr k))
              (Term.var (.inl (.inr i)))

private theorem realize_surjOnVarietyFormula {α : Type*} {R : Type*} [CommRing R]
    [CompatibleRing R] (n m d D : ℕ) (gIdx : Fin m → BoundedExponents n D → α)
    (fIdx : Fin n → BoundedExponents n d → α) (v : α → R) :
    (surjOnVarietyFormula n m d D gIdx fIdx).Realize v ↔
      Set.SurjOn (fun x i ↦ MvPolynomial.eval x (mvPolyOfCoeff fun e ↦ v (fIdx i e)))
        { x | ∀ j, MvPolynomial.eval x (mvPolyOfCoeff fun e ↦ v (gIdx j e)) = 0 }
        { x | ∀ j, MvPolynomial.eval x (mvPolyOfCoeff fun e ↦ v (gIdx j e)) = 0 } := by
  simp only [surjOnVarietyFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
    Formula.realize_inf, realize_inZeroLocusFormula, Formula.realize_iInf, Formula.realize_equal,
    realize_evalGenericPolyTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y hy ↦ let ⟨x, hx, hxy⟩ := h y hy; ⟨x, hx, funext hxy⟩,
    fun h y hy ↦ let ⟨x, hx, hxy⟩ := h hy; ⟨x, hx, fun i ↦ congr_fun hxy i⟩⟩

/-- First-order sentence in the language of rings stating the bounded-degree Ax–Grothendieck
property: for every `m`-tuple of `n`-variable polynomials `g` of total degree at most `D` and every
`n`-tuple of `n`-variable polynomials `f` of total degree at most `d`, if `f` maps the common zero
locus of `g` into itself and is injective on that zero locus, then `f` is surjective on that zero
locus. -/
noncomputable def axGrothendieckVarietySentence (n m d D : ℕ) : Language.ring.Sentence :=
  Formula.iAlls ((Fin m × BoundedExponents n D) ⊕ (Fin n × BoundedExponents n d)) <|
    let gIdx : Fin m → BoundedExponents n D →
        Empty ⊕ ((Fin m × BoundedExponents n D) ⊕ (Fin n × BoundedExponents n d)) :=
      fun j e ↦ .inr (.inl (j, e))
    let fIdx : Fin n → BoundedExponents n d →
        Empty ⊕ ((Fin m × BoundedExponents n D) ⊕ (Fin n × BoundedExponents n d)) :=
      fun i e ↦ .inr (.inr (i, e))
    (mapsToVarietyFormula n m d D gIdx fIdx ⊓ injOnVarietyFormula n m d D gIdx fIdx).imp
      (surjOnVarietyFormula n m d D gIdx fIdx)

/-- Exact semantic characterization of `axGrothendieckVarietySentence n m d D` over any commutative
ring `K` with a compatible ring structure. -/
theorem realize_axGrothendieckVarietySentence {K : Type*} [CommRing K] [CompatibleRing K]
    (n m d D : ℕ) :
    K ⊨ axGrothendieckVarietySentence n m d D ↔
      ∀ (g : Fin m → MvPolynomial (Fin n) K) (f : Fin n → MvPolynomial (Fin n) K),
        (∀ j, (g j).totalDegree ≤ D) →
        (∀ i, (f i).totalDegree ≤ d) →
        Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
          { x | ∀ j, MvPolynomial.eval x (g j) = 0 }
          { x | ∀ j, MvPolynomial.eval x (g j) = 0 } →
        Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i))
          { x | ∀ j, MvPolynomial.eval x (g j) = 0 } →
        Set.SurjOn (fun x i ↦ MvPolynomial.eval x (f i))
          { x | ∀ j, MvPolynomial.eval x (g j) = 0 }
          { x | ∀ j, MvPolynomial.eval x (g j) = 0 } := by
  simp only [Sentence.Realize, axGrothendieckVarietySentence, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_inf, realize_mapsToVarietyFormula,
    realize_injOnVarietyFormula, realize_surjOnVarietyFormula, Sum.elim_inr]
  constructor
  · intro h g f hg hf hmaps hinj
    let v : (Fin m × BoundedExponents n D) ⊕ (Fin n × BoundedExponents n d) → K :=
      Sum.elim (fun p ↦ (g p.1).coeff p.2.1) (fun p ↦ (f p.1).coeff p.2.1)
    have hspec := h v
    have hg_eq : ∀ j : Fin m, (mvPolyOfCoeff fun e ↦ v (.inl (j, e))) = g j :=
      fun j ↦ mvPolyOfCoeff_coeff (hg j)
    have hf_eq : ∀ i : Fin n, (mvPolyOfCoeff fun e ↦ v (.inr (i, e))) = f i :=
      fun i ↦ mvPolyOfCoeff_coeff (hf i)
    simp only [hg_eq, hf_eq] at hspec
    exact hspec ⟨hmaps, hinj⟩
  · rintro h v ⟨hmaps, hinj⟩
    exact h (fun j ↦ mvPolyOfCoeff fun e ↦ v (.inl (j, e)))
      (fun i ↦ mvPolyOfCoeff fun e ↦ v (.inr (i, e)))
      (fun _ ↦ totalDegree_mvPolyOfCoeff_le _) (fun _ ↦ totalDegree_mvPolyOfCoeff_le _) hmaps hinj

end VarietySentence

end FirstOrder.Field

/-! ### Part 3: The Ax–Grothendieck Theorem for Affine Varieties and Sharpness Counterexamples -/

section PositiveCharAndTransfer

private theorem eval_mem_intermediateField {k K : Type*} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (E : IntermediateField k K) {p : MvPolynomial (Fin n) K}
    (hp : ∀ s ∈ p.support, p.coeff s ∈ E) {x : Fin n → K} (hx : ∀ i, x i ∈ E) :
    MvPolynomial.eval x p ∈ E := by
  rw [MvPolynomial.eval_eq']
  exact E.sum_mem fun s hs ↦ E.mul_mem (hp s hs) (E.prod_mem fun i _ ↦ pow_mem (hx i) (s i))

/-- Positive-characteristic Ax–Grothendieck theorem over `AlgebraicClosure (ZMod p)`: every
injective polynomial self-map of any subset `V` of `Fin n → AlgebraicClosure (ZMod p)` is
surjective onto `V`. -/
theorem MvPolynomial.surjOn_eval_algebraicClosure_zmod_of_injOn (p : ℕ) [Fact p.Prime] {n : ℕ}
    (V : Set (Fin n → AlgebraicClosure (ZMod p)))
    (f : Fin n → MvPolynomial (Fin n) (AlgebraicClosure (ZMod p)))
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i)) V V)
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) V) :
    Set.SurjOn (fun x i ↦ MvPolynomial.eval x (f i)) V V := by
  classical
  intro y hy
  let K := AlgebraicClosure (ZMod p)
  let S : Finset K :=
    (Finset.univ.biUnion fun i ↦ (f i).support.image (f i).coeff) ∪ Finset.univ.image y
  let E : IntermediateField (ZMod p) K := IntermediateField.adjoin (ZMod p) (S : Set K)
  have hS_sub : ∀ z ∈ S, z ∈ E := fun _ hz ↦ IntermediateField.subset_adjoin _ _ hz
  have hf_mem : ∀ i s, s ∈ (f i).support → (f i).coeff s ∈ E := fun i s hs ↦
    hS_sub _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hs⟩))
  have hy_mem : ∀ i, y i ∈ E := fun i ↦
    hS_sub _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hfd : FiniteDimensional (ZMod p) E :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦
      (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hfinE : Finite E := Module.finite_of_finite (ZMod p)
  let VE := { x : Fin n → E // (fun i ↦ (x i : K)) ∈ V }
  let fE : VE → VE := fun x ↦
    ⟨fun i ↦ ⟨MvPolynomial.eval (fun k ↦ (x.1 k : K)) (f i),
        eval_mem_intermediateField E (hf_mem i) (fun k ↦ (x.1 k).2)⟩, hmaps x.2⟩
  have hfE_inj : Function.Injective fE := fun x₁ x₂ h ↦ by
    have hK : (fun i ↦ MvPolynomial.eval (fun k ↦ (x₁.1 k : K)) (f i)) =
        (fun i ↦ MvPolynomial.eval (fun k ↦ (x₂.1 k : K)) (f i)) :=
      funext fun i ↦ congrArg Subtype.val (congrFun (congrArg Subtype.val h) i)
    ext i
    exact congrFun (hinj x₁.2 x₂.2 hK) i
  obtain ⟨xE, hxE⟩ := Finite.surjective_of_injective hfE_inj ⟨fun i ↦ ⟨y i, hy_mem i⟩, hy⟩
  exact ⟨fun i ↦ (xE.1 i : K), xE.2,
    funext fun i ↦ congrArg Subtype.val (congrFun (congrArg Subtype.val hxE) i)⟩

/-- Every bounded-degree Ax–Grothendieck variety sentence holds in `AlgebraicClosure (ZMod p)`. -/
theorem FirstOrder.Field.realize_axGrothendieckVarietySentence_algebraicClosure_zmod
    (p : ℕ) [Fact p.Prime] (n m d D : ℕ) :
    @FirstOrder.Language.Sentence.Realize _ (AlgebraicClosure (ZMod p))
      (FirstOrder.Ring.compatibleRingOfRing _).toStructure
      (FirstOrder.Field.axGrothendieckVarietySentence n m d D) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure (ZMod p))
  rw [FirstOrder.Field.realize_axGrothendieckVarietySentence]
  intro g f _ _ hmaps hinj
  exact MvPolynomial.surjOn_eval_algebraicClosure_zmod_of_injOn p _ f hmaps hinj

/-- Every bounded-degree Ax–Grothendieck variety sentence holds in every algebraically closed
field `K` (of arbitrary characteristic and arbitrary universe). -/
theorem FirstOrder.Field.realize_axGrothendieckVarietySentence_of_isAlgClosed
    {K : Type*} [Field K] [IsAlgClosed K] [FirstOrder.Ring.CompatibleRing K] (n m d D : ℕ) :
    K ⊨ FirstOrder.Field.axGrothendieckVarietySentence n m d D :=
  FirstOrder.Field.realize_sentence_of_forall_prime fun p _ ↦
    FirstOrder.Field.realize_axGrothendieckVarietySentence_algebraicClosure_zmod p n m d D

end PositiveCharAndTransfer

namespace MvPolynomial

/-- Ax–Grothendieck theorem on a finite-equation zero locus in `Fin n → K` over any algebraically
closed field `K` (arbitrary characteristic and universe). -/
theorem surjOn_eval_setOf_of_injOn {K : Type*} [Field K] [IsAlgClosed K] {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) K) (f : Fin n → MvPolynomial (Fin n) K)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 }
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 })
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i))
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 }) :
    Set.SurjOn (fun x i ↦ MvPolynomial.eval x (f i))
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 }
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 } := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let D : ℕ := Finset.univ.sup fun j ↦ (g j).totalDegree
  let d : ℕ := Finset.univ.sup fun i ↦ (f i).totalDegree
  exact (FirstOrder.Field.realize_axGrothendieckVarietySentence (K := K) n m d D).mp
    (FirstOrder.Field.realize_axGrothendieckVarietySentence_of_isAlgClosed (K := K) n m d D) g f
    (fun j ↦ Finset.le_sup (f := fun j ↦ (g j).totalDegree) (Finset.mem_univ j))
    (fun i ↦ Finset.le_sup (f := fun i ↦ (f i).totalDegree) (Finset.mem_univ i)) hmaps hinj

/-- **Ax–Grothendieck theorem for closed affine varieties**: over any algebraically closed field
`K` (of arbitrary characteristic and universe) and any finite coordinate index type `σ`, every
injective polynomial self-map of `MvPolynomial.zeroLocus K I` is surjective onto
`MvPolynomial.zeroLocus K I`. -/
theorem surjOn_eval_zeroLocus_of_injOn {σ : Type*} [Finite σ] {K : Type*} [Field K]
    [IsAlgClosed K] (I : Ideal (MvPolynomial σ K)) (f : σ → MvPolynomial σ K)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I))
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) (MvPolynomial.zeroLocus K I)) :
    Set.SurjOn (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let I' : Ideal (MvPolynomial (Fin n) K) := Ideal.map (MvPolynomial.rename e) I
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I'
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let g : Fin S.card → MvPolynomial (Fin n) K := fun j ↦ (eS j).1
  have hrange : Set.range g = (S : Set (MvPolynomial (Fin n) K)) := by
    ext p
    simp only [Set.mem_range, Finset.mem_coe, g]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eS j).2, fun hp ↦ ⟨eS.symm ⟨p, hp⟩, by simp⟩⟩
  have hmem_iff : ∀ y : Fin n → K,
      (∀ j, MvPolynomial.eval y (g j) = 0) ↔ (y ∘ e) ∈ MvPolynomial.zeroLocus K I := by
    intro y
    have h1 : (∀ j, MvPolynomial.eval y (g j) = 0) ↔ y ∈ MvPolynomial.zeroLocus K I' := by
      rw [← hS, ← hrange, MvPolynomial.zeroLocus_span]
      simp [Set.mem_range]
    rw [h1]
    refine ⟨fun hy p hp ↦ by
        simpa [MvPolynomial.eval_rename] using hy _ (Ideal.mem_map_of_mem _ hp),
      fun hy q hq ↦ ?_⟩
    dsimp only [I'] at hq
    rw [Ideal.mem_map_iff_of_surjective _ (MvPolynomial.rename_surjective e e.surjective)] at hq
    rcases hq with ⟨p, hp, rfl⟩
    simpa [MvPolynomial.eval_rename] using hy p hp
  let f' : Fin n → MvPolynomial (Fin n) K := fun i ↦ MvPolynomial.rename e (f (e.symm i))
  have hf'_comp : ∀ y : Fin n → K,
      (fun i ↦ MvPolynomial.eval y (f' i)) ∘ e = fun s ↦ MvPolynomial.eval (y ∘ e) (f s) :=
    fun y ↦ funext fun s ↦ by simp [f', MvPolynomial.eval_rename]
  have hmaps' : Set.MapsTo (fun y i ↦ MvPolynomial.eval y (f' i))
      { y | ∀ j, MvPolynomial.eval y (g j) = 0 }
      { y | ∀ j, MvPolynomial.eval y (g j) = 0 } := fun y hy ↦ by
    rw [Set.mem_ofPred_eq, hmem_iff, hf'_comp]
    exact hmaps ((hmem_iff y).mp hy)
  have hinj' : Set.InjOn (fun y i ↦ MvPolynomial.eval y (f' i))
      { y | ∀ j, MvPolynomial.eval y (g j) = 0 } := fun y₁ hy₁ y₂ hy₂ hEq ↦ by
    dsimp only at hEq
    have hye := hinj ((hmem_iff y₁).mp hy₁) ((hmem_iff y₂).mp hy₂) (by
      dsimp only
      rw [← hf'_comp, ← hf'_comp, hEq])
    funext i
    simpa using congrFun hye (e.symm i)
  have hsurj' := surjOn_eval_setOf_of_injOn g f' hmaps' hinj'
  intro y hy
  obtain ⟨x', hx', hfx'⟩ := hsurj' (show y ∘ e.symm ∈ _ from by
    rw [Set.mem_ofPred_eq, hmem_iff]
    simpa [Function.comp_assoc] using hy)
  refine ⟨x' ∘ e, (hmem_iff x').mp hx', ?_⟩
  dsimp only at hfx' ⊢
  rw [← hf'_comp, hfx']
  funext s
  simp

/-- **Ax–Grothendieck bijection theorem for closed affine varieties**: an injective polynomial
self-map of `MvPolynomial.zeroLocus K I` over an algebraically closed field `K` is bijective on
`MvPolynomial.zeroLocus K I`. -/
theorem bijOn_eval_zeroLocus_of_injOn {σ : Type*} [Finite σ] {K : Type*} [Field K]
    [IsAlgClosed K] (I : Ideal (MvPolynomial σ K)) (f : σ → MvPolynomial σ K)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I))
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) (MvPolynomial.zeroLocus K I)) :
    Set.BijOn (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I) :=
  ⟨hmaps, hinj, surjOn_eval_zeroLocus_of_injOn I f hmaps hinj⟩

/-- **Ax–Grothendieck theorem for affine space**: every injective polynomial self-map of `σ → K`
(with `σ` finite and `K` algebraically closed) is surjective. -/
theorem surjective_eval_of_injective {σ : Type*} [Finite σ] {K : Type*} [Field K]
    [IsAlgClosed K] (f : σ → MvPolynomial σ K)
    (hinj : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i))) :
    Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) := fun y ↦ by
  obtain ⟨x, -, hfx⟩ := surjOn_eval_zeroLocus_of_injOn (⊥ : Ideal (MvPolynomial σ K)) f
    (by simp [Set.MapsTo]) hinj.injOn (by simp : y ∈ MvPolynomial.zeroLocus K (⊥ : Ideal _))
  exact ⟨x, hfx⟩

/-- **Ax–Grothendieck bijection theorem for affine space**: every injective polynomial self-map of
`σ → K` (with `σ` finite and `K` algebraically closed) is bijective. -/
theorem bijective_eval_of_injective {σ : Type*} [Finite σ] {K : Type*} [Field K]
    [IsAlgClosed K] (f : σ → MvPolynomial σ K)
    (hinj : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i))) :
    Function.Bijective (fun x i ↦ MvPolynomial.eval x (f i)) :=
  ⟨hinj, surjective_eval_of_injective f hinj⟩

end MvPolynomial

/-! ### Complex Specializations and Sharpness Counterexamples -/

namespace Complex

/-- Complex Ax–Grothendieck theorem for closed affine varieties: every injective polynomial
self-map of `MvPolynomial.zeroLocus ℂ I` is surjective onto `MvPolynomial.zeroLocus ℂ I`. -/
theorem surjOn_eval_zeroLocus_of_injOn {σ : Type*} [Finite σ] (I : Ideal (MvPolynomial σ ℂ))
    (f : σ → MvPolynomial σ ℂ)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I))
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) (MvPolynomial.zeroLocus ℂ I)) :
    Set.SurjOn (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I) :=
  MvPolynomial.surjOn_eval_zeroLocus_of_injOn I f hmaps hinj

/-- Complex Ax–Grothendieck theorem for affine space: every injective polynomial map `ℂⁿ → ℂⁿ`
(indexed by any finite type `σ`) is surjective. -/
theorem surjective_eval_of_injective {σ : Type*} [Finite σ] (f : σ → MvPolynomial σ ℂ)
    (hinj : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i))) :
    Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) :=
  MvPolynomial.surjective_eval_of_injective f hinj

end Complex

section SharpnessCounterexamples

private theorem rat_cube_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hq' : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden0).mp (Rat.num_div_den q)
    rw [hq', mul_pow, hq]
  have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hmul
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  rcases Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 3, hnat⟩ with ⟨k, hk⟩
  have h2b_eq : q.den ^ 3 = 2 * (2 * k ^ 3) := by
    have h8 : 2 * (4 * k ^ 3) = 2 * q.den ^ 3 := by
      calc 2 * (4 * k ^ 3) = (2 * k) ^ 3 := by ring
        _ = q.num.natAbs ^ 3 := by rw [← hk]
        _ = 2 * q.den ^ 3 := hnat
    have h4 : 4 * k ^ 3 = q.den ^ 3 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h8
    linarith
  have h2b : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * k ^ 3, h2b_eq⟩
  have hdvd1 : 2 ∣ 1 := q.reduced.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, hk⟩ h2b
  exact Nat.prime_two.not_dvd_one hdvd1

/-- Sharpness over `ℚ`: the cubic polynomial map `x ↦ x ^ 3` on `Fin 1 → ℚ` is injective yet not
surjective (since `2` has no rational cube root), showing algebraic closure cannot be weakened to
characteristic zero in the Ax–Grothendieck theorem. -/
theorem Rat.exists_injective_not_surjective_mvPolynomial_eval :
    ∃ f : Fin 1 → MvPolynomial (Fin 1) ℚ,
      Function.Injective (fun x i ↦ MvPolynomial.eval x (f i)) ∧
        ¬ Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) := by
  refine ⟨fun _ ↦ MvPolynomial.X 0 ^ 3, fun x y hxy ↦ ?_, fun hsurj ↦ ?_⟩
  · have h0 : x 0 ^ 3 = y 0 ^ 3 := by simpa using congrFun hxy 0
    have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
    funext i
    rw [Fin.eq_zero i]
    exact (hodd.strictMono_pow (R := ℚ)).injective h0
  · obtain ⟨x, hx⟩ := hsurj (fun _ ↦ (2 : ℚ))
    exact rat_cube_ne_two (x 0) (by simpa using congrFun hx 0)

/-- Sharpness in positive characteristic (including `C₁` fields such as
`RatFunc (AlgebraicClosure (ZMod p))`): for any prime `p` and any field `k` of characteristic `p`,
the Frobenius polynomial map `x ↦ x ^ p` on `Fin 1 → RatFunc k` is injective yet not surjective
(since `RatFunc.X` has degree `1` and is therefore not a `p`-th power). -/
theorem RatFunc.exists_injective_not_surjective_mvPolynomial_eval (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] :
    ∃ f : Fin 1 → MvPolynomial (Fin 1) (RatFunc k),
      Function.Injective (fun x i ↦ MvPolynomial.eval x (f i)) ∧
        ¬ Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) := by
  have hchar : CharP (RatFunc k) p :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap k (RatFunc k))) p
  refine ⟨fun _ ↦ MvPolynomial.X 0 ^ p, fun x y hxy ↦ ?_, fun hsurj ↦ ?_⟩
  · have h0 : x 0 ^ p = y 0 ^ p := by simpa using congrFun hxy 0
    have hsub : (x 0 - y 0) ^ p = 0 := by rw [sub_pow_char, h0, sub_self]
    funext i
    rw [Fin.eq_zero i]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  · obtain ⟨x, hx⟩ := hsurj (fun _ ↦ (RatFunc.X : RatFunc k))
    have h0 : x 0 ^ p = (RatFunc.X : RatFunc k) := by simpa using congrFun hx 0
    have hx0 : x 0 ≠ 0 := fun hzero ↦ by
      rw [hzero, zero_pow (Fact.out : p.Prime).ne_zero] at h0
      exact RatFunc.X_ne_zero h0.symm
    have hdeg : (p : ℤ) * (x 0).intDegree = 1 := by
      classical
      have hval := congrArg (RatFunc.inftyValuation k) h0
      rw [map_pow, RatFunc.inftyValuation.X, RatFunc.inftyValuation_apply,
        RatFunc.inftyValuation_of_ne_zero k hx0, ← WithZero.exp_nsmul, WithZero.exp_inj,
        nsmul_eq_mul] at hval
      exact hval
    exact (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp ⟨(x 0).intDegree, hdeg.symm⟩)

end SharpnessCounterexamples

end
