module

public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Order.KrullDimension
import Mathlib.Order.Height
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.IntegralClosure.GoingDown
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Cohen–Seidenberg Chain Theorems, Prime Heights, and Krull Dimension

This module provides universe-polymorphic commutative algebra results in
`RingTheory.KrullPrueferHomol` built directly on Mathlib's canonical `Ideal.height` and
`ringKrullDim`:

1. **Prime height API on `PrimeSpectrum R`**:
   `primeHeight p = p.asIdeal.height`, order-height identification, monotonicity, domain zero-prime
   height, and the supremum identity
   `(⨆ p : PrimeSpectrum R, primeHeight p : WithBot ℕ∞) = ringKrullDim R`.
2. **Pairwise and `LTSeries` Cohen–Seidenberg theorems**:
   Lying-Over, Incomparability, Going-Up, and Going-Down (both for integrally closed integral
   domain extensions and for flat algebras), together with strictly ascending prime chain lifting
   and descending with pointwise `Ideal.LiesOver` correspondence.
3. **Prime heights, dimension invariance, localization, and quotients**:
   contraction upper bound `P.height ≤ (P.under R).height` for arbitrary integral algebras,
   height equality for integral extensions of domains over an integrally closed base,
   Krull dimension invariance for faithful integral algebras, injective integral ring
   homomorphisms, and quotients `ringKrullDim (S ⧸ P) = ringKrullDim (R ⧸ P.under R)`,
   localization height invariance `ht(p R_M) = ht(p)` and `dim R_p = ht(p)`, localization and
   quotient Krull dimension bounds, `ht(p) + dim(R ⧸ p) ≤ dim R`, and the strict quotient height
   drop `(p.map (Ideal.Quotient.mk q)).height + 1 ≤ p.height` for nonzero ideals `q ≤ p` in a
   domain.
4. **Seidenberg's polynomial-ring Krull dimension sandwich and exact equalities**:
   `1 + ringKrullDim R ≤ ringKrullDim R[X] ≤ 1 + 2 * ringKrullDim R`, together with exact
   `1 + ringKrullDim` formulas for Noetherian rings, multivariable polynomial rings, fields,
   principal ideal domains, valuation domains, and domains whose maximal localizations are
   valuation rings (Prüfer domains).
5. **Concrete non-degenerate and sharpness witnesses**:
   `ℤ` and `ℤ[X]` with `(Ideal.span {(2 : ℤ)}).height = 1`, and Seidenberg's 1-dimensional local
   domain `A_ℚ` satisfying `ringKrullDim V = 1` and `ringKrullDim V[X] = 1 + 2 * ringKrullDim V`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Declarations

* **Prime height API**: `primeHeight`, `primeHeight_def`, `primeHeight_eq_orderHeight`,
  `primeHeight_mono`, `primeHeight_le_ringKrullDim`, `primeHeight_bot_of_isDomain`,
  `ringKrullDim_eq_iSup_primeHeight`.
* **Pairwise & chain Cohen–Seidenberg**: `cohenSeidenberg_lyingOver`,
  `cohenSeidenberg_incomparability`, `cohenSeidenberg_goingUp`,
  `goingDown_of_integrallyClosed_domain`, `goingDown_of_flat`,
  `cohenSeidenberg_goingUp_ltSeries`, `cohenSeidenberg_lyingOver_ltSeries`,
  `goingDown_ltSeries_of_integrallyClosed_domain`, `goingDown_ltSeries_of_flat`.
* **Prime heights, dimension invariance, localization, and quotients**:
  `height_le_height_under_of_isIntegral`, `height_under_eq_of_integrallyClosed_domain`,
  `cohenSeidenberg_krullDim_eq_of_integral`, `cohenSeidenberg_krullDim_eq_of_injective`,
  `cohenSeidenberg_krullDim_quotient_eq_of_integral`, `height_map_localization_eq`,
  `height_comap_localization_eq`, `ringKrullDim_localization_atPrime_eq_height`,
  `ringKrullDim_localization_le`, `ringKrullDim_quotient_le`, `height_map_quotient_le`,
  `ringKrullDim_quotient_add_height_le`, `height_map_quotient_add_one_le_of_domain`.
* **Polynomial Krull dimension**: `krullDim_polynomialRing_bounds`,
  `krullDim_polynomialRing_of_noetherian`, `krullDim_mvPolynomial_of_noetherian`,
  `krullDim_polynomialRing_of_field`, `krullDim_mvPolynomial_of_field`,
  `krullDim_polynomialRing_of_pid`, `krullDim_polynomialRing_of_valuationRing`,
  `krullDim_polynomialRing_of_valuation_localizations`.
* **Concrete and sharpness witnesses**: `krullDim_int_and_polynomial_example`,
  `seidenberg_polynomial_upperBound_sharp_example`.
-/

public section

namespace RingTheory.KrullPrueferHomol

open Polynomial

universe u v

/-! ### 1. Prime Height API on `PrimeSpectrum R` -/

/-- The Krull height of a prime ideal `p : PrimeSpectrum R`. -/
noncomputable def primeHeight {R : Type u} [CommRing R] (p : PrimeSpectrum R) : ℕ∞ :=
  p.asIdeal.height

/-- Defining equation of `primeHeight`. -/
@[simp, grind =]
theorem primeHeight_def {R : Type u} [CommRing R] (p : PrimeSpectrum R) :
    primeHeight p = p.asIdeal.height := by
  rfl

/-- `primeHeight p` equals the order-theoretic height of `p` in `PrimeSpectrum R`. -/
theorem primeHeight_eq_orderHeight {R : Type u} [CommRing R] (p : PrimeSpectrum R) :
    primeHeight p = Order.height p := by
  rw [primeHeight_def]
  exact PrimeSpectrum.height_eq_orderHeight p

/-- `primeHeight` is monotone with respect to inclusion of prime ideals. -/
theorem primeHeight_mono {R : Type u} [CommRing R] {p q : PrimeSpectrum R} (h : p ≤ q) :
    primeHeight p ≤ primeHeight q := by
  rw [primeHeight_def, primeHeight_def]
  exact Ideal.height_mono h

/-- Every prime ideal has height bounded above by `ringKrullDim R`. -/
theorem primeHeight_le_ringKrullDim {R : Type u} [CommRing R] (p : PrimeSpectrum R) :
    (primeHeight p : WithBot ℕ∞) ≤ ringKrullDim R := by
  rw [primeHeight_def]
  exact Ideal.height_le_ringKrullDim_of_isPrime (I := p.asIdeal)

/-- In an integral domain `R`, the zero prime ideal `⊥` has height `0`. -/
theorem primeHeight_bot_of_isDomain (R : Type u) [CommRing R] [IsDomain R] :
    primeHeight (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) = 0 := by
  rw [primeHeight_def]
  exact Ideal.height_bot

/-- In any nontrivial commutative ring `R`, `ringKrullDim R` is the supremum of `primeHeight p`
over all `p : PrimeSpectrum R`. -/
theorem ringKrullDim_eq_iSup_primeHeight (R : Type u) [CommRing R] [Nontrivial R] :
    ringKrullDim R = ↑(⨆ p : PrimeSpectrum R, primeHeight p) := by
  rw [← Ideal.sup_isPrime_height_eq_ringKrullDim]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup_le fun I ↦ iSup_le fun hI ↦ ?_
    exact le_iSup (fun p : PrimeSpectrum R ↦ primeHeight p) ⟨I, hI⟩
  · refine iSup_le fun p ↦ ?_
    exact le_iSup_of_le p.asIdeal (le_iSup_of_le p.isPrime le_rfl)

/-! ### 2. Pairwise and `LTSeries` Cohen–Seidenberg Theorems -/

/-- **Cohen–Seidenberg Lying-Over Theorem**: in a faithful integral algebra `S` over `R`, every
prime ideal `p` of `R` is contracted from a prime ideal `P` of `S`. -/
theorem cohenSeidenberg_lyingOver {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (p : Ideal R) [p.IsPrime] :
    ∃ (P : Ideal S), P.IsPrime ∧ P.LiesOver p := by
  obtain ⟨⟨P, hP, hlo⟩⟩ := Ideal.nonempty_primesOver (S := S) p
  exact ⟨P, hP, hlo⟩

/-- **Cohen–Seidenberg Incomparability Theorem**: in an integral algebra `S` over `R`, if `P ≤ Q`
are ideals of `S` with `P` prime and `P.under R = Q.under R`, then `P = Q`. -/
theorem cohenSeidenberg_incomparability {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] {P Q : Ideal S} [P.IsPrime]
    (hPQ : P ≤ Q) (hunder : P.under R = Q.under R) :
    P = Q := by
  by_contra hne
  have hlt : P < Q := lt_of_le_of_ne hPQ hne
  exact (ne_of_lt (Ideal.IsIntegral.under_lt_under hlt)) hunder

/-- **Cohen–Seidenberg Going-Up Theorem**: in an integral algebra `S` over `R`, given prime ideals
`p₁ ≤ p₂` in `R` and a prime `P₁` of `S` lying over `p₁`, there exists a prime `P₂ ≥ P₁` of `S`
lying over `p₂`. -/
theorem cohenSeidenberg_goingUp {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] {p₁ p₂ : Ideal R} [p₂.IsPrime]
    (P₁ : Ideal S) [P₁.IsPrime] [P₁.LiesOver p₁] (hle : p₁ ≤ p₂) :
    ∃ P₂ : Ideal S, P₁ ≤ P₂ ∧ P₂.IsPrime ∧ P₂.LiesOver p₂ :=
  Ideal.exists_ideal_ge_liesOver_of_le P₁ hle

/-- **Cohen–Seidenberg Going-Down Theorem** for an integral extension of domains over an integrally
closed base domain: given prime ideals `p₁ ≤ p₂` in `R` and a prime `Q₂` of `S` lying over `p₂`,
there exists a prime `Q₁ ≤ Q₂` of `S` lying over `p₁`. -/
theorem goingDown_of_integrallyClosed_domain {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [IsIntegrallyClosed R]
    [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
    {p₁ p₂ : Ideal R} [p₁.IsPrime] (Q₂ : Ideal S) [Q₂.IsPrime] [Q₂.LiesOver p₂]
    (hle : p₁ ≤ p₂) :
    ∃ Q₁ : Ideal S, Q₁ ≤ Q₂ ∧ Q₁.IsPrime ∧ Q₁.LiesOver p₁ :=
  Ideal.exists_ideal_le_liesOver_of_le Q₂ hle

/-- **Going-Down Theorem for Flat Algebras**: given prime ideals `p₁ ≤ p₂` in `R` and a prime `Q₂`
of a flat `R`-algebra `S` lying over `p₂`, there exists a prime `Q₁ ≤ Q₂` of `S` lying over
`p₁`. -/
theorem goingDown_of_flat {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {p₁ p₂ : Ideal R} [p₁.IsPrime]
    (Q₂ : Ideal S) [Q₂.IsPrime] [Q₂.LiesOver p₂] (hle : p₁ ≤ p₂) :
    ∃ Q₁ : Ideal S, Q₁ ≤ Q₂ ∧ Q₁.IsPrime ∧ Q₁.LiesOver p₁ :=
  Ideal.exists_ideal_le_liesOver_of_le Q₂ hle

private theorem liesOver_of_map_comap_eq {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] {L : LTSeries (PrimeSpectrum S)} {l : LTSeries (PrimeSpectrum R)}
    (hlen : L.length = l.length)
    (hmap : List.map (PrimeSpectrum.comap (algebraMap R S)) L.toList = l.toList)
    (i : Fin (l.length + 1)) :
    (L (Fin.cast (by omega) i)).asIdeal.LiesOver (l i).asIdeal := by
  constructor
  have h1 : (PrimeSpectrum.comap (algebraMap R S)) (L (Fin.cast (by omega) i)) = l i := by
    have hopt := congrArg (fun xs : List (PrimeSpectrum R) ↦ xs[(i : ℕ)]?) hmap
    simp only [RelSeries.toList, List.getElem?_map, List.getElem?_ofFn] at hopt
    have hltL : (i : ℕ) < L.length + 1 := by omega
    have hltl : (i : ℕ) < l.length + 1 := i.isLt
    simp only [hltL, hltl, dite_true, Option.map_some, Option.some.injEq] at hopt
    exact hopt
  rw [Ideal.under_def]
  exact (PrimeSpectrum.ext_iff.mp h1).symm

/-- **Chain Going-Up Theorem**: any strictly ascending prime chain `l` in `R` lifts to a strictly
ascending prime chain `L` of the same length in `S` starting at a chosen prime `P` over
`l.head`, with pointwise `Ideal.LiesOver` correspondence. -/
theorem cohenSeidenberg_goingUp_ltSeries {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (l : LTSeries (PrimeSpectrum R))
    (P : Ideal S) [P.IsPrime] [P.LiesOver (RelSeries.head l).asIdeal] :
    ∃ (L : LTSeries (PrimeSpectrum S)) (hlen : L.length = l.length),
      L.head = ⟨P, inferInstance⟩ ∧
      ∀ i : Fin (l.length + 1),
        (L (Fin.cast (congrArg (· + 1) hlen.symm) i)).asIdeal.LiesOver (l i).asIdeal := by
  obtain ⟨L, hlen, hhead, hmap⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  exact ⟨L, hlen, hhead, fun i ↦ liesOver_of_map_comap_eq hlen hmap i⟩

/-- **Chain Lying-Over Theorem**: in a faithful integral algebra `S` over `R`, any strictly
ascending prime chain `l` in `R` lifts to a strictly ascending prime chain `L` of the same
length in `S` with pointwise `Ideal.LiesOver` correspondence. -/
theorem cohenSeidenberg_lyingOver_ltSeries {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ (L : LTSeries (PrimeSpectrum S)) (hlen : L.length = l.length),
      ∀ i : Fin (l.length + 1),
        (L (Fin.cast (congrArg (· + 1) hlen.symm) i)).asIdeal.LiesOver (l i).asIdeal := by
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ :=
    Ideal.nonempty_primesOver (S := S) (RelSeries.head l).asIdeal
  obtain ⟨L, hlen, -, hlo⟩ := cohenSeidenberg_goingUp_ltSeries l P
  exact ⟨L, hlen, hlo⟩

/-- **Chain Going-Down Theorem** for an integral extension of domains over an integrally closed
base domain: any strictly ascending prime chain `l` in `R` descends to a strictly ascending prime
chain `L` in `S` ending at a chosen prime `Q` over `l.last`, with pointwise `Ideal.LiesOver`
correspondence. -/
theorem goingDown_ltSeries_of_integrallyClosed_domain {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [IsIntegrallyClosed R]
    [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
    (l : LTSeries (PrimeSpectrum R)) (Q : Ideal S) [Q.IsPrime] [Q.LiesOver l.last.asIdeal] :
    ∃ (L : LTSeries (PrimeSpectrum S)) (hlen : L.length = l.length),
      L.last = ⟨Q, inferInstance⟩ ∧
      ∀ i : Fin (l.length + 1),
        (L (Fin.cast (congrArg (· + 1) hlen.symm) i)).asIdeal.LiesOver (l i).asIdeal := by
  obtain ⟨L, hlen, hlast, hmap⟩ := Ideal.exists_ltSeries_of_hasGoingDown l Q
  exact ⟨L, hlen, hlast, fun i ↦ liesOver_of_map_comap_eq hlen hmap i⟩

/-- **Chain Going-Down Theorem for Flat Algebras**: any strictly ascending prime chain `l` in `R`
descends along a flat algebra `S` to a chain ending at a given prime `Q` over `l.last`, with
pointwise `Ideal.LiesOver` correspondence. -/
theorem goingDown_ltSeries_of_flat {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (l : LTSeries (PrimeSpectrum R))
    (Q : Ideal S) [Q.IsPrime] [Q.LiesOver l.last.asIdeal] :
    ∃ (L : LTSeries (PrimeSpectrum S)) (hlen : L.length = l.length),
      L.last = ⟨Q, inferInstance⟩ ∧
      ∀ i : Fin (l.length + 1),
        (L (Fin.cast (congrArg (· + 1) hlen.symm) i)).asIdeal.LiesOver (l i).asIdeal := by
  obtain ⟨L, hlen, hlast, hmap⟩ := Ideal.exists_ltSeries_of_hasGoingDown l Q
  exact ⟨L, hlen, hlast, fun i ↦ liesOver_of_map_comap_eq hlen hmap i⟩

/-! ### 3. Prime Heights, Dimension Invariance, Localization, and Quotients -/

/-- In any integral algebra `S` over `R` (without going-down or domain assumptions), the height of
a prime ideal `P` of `S` is at most the height of its contraction `P.under R`. -/
theorem height_le_height_under_of_isIntegral {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (P : Ideal S) [P.IsPrime] :
    P.height ≤ (P.under R).height := by
  have hmono : StrictMono (PrimeSpectrum.comap (algebraMap R S)) :=
    fun _ _ hpq ↦ Ideal.IsIntegral.under_lt_under hpq
  have h := Order.height_le_height_apply_of_strictMono
    (PrimeSpectrum.comap (algebraMap R S)) hmono ⟨P, inferInstance⟩
  simpa only [← PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.comap_asIdeal,
    Ideal.under_def] using h

/-- In an integral extension of domains over an integrally closed base domain, every ideal `P`
of `S` satisfies `P.height = (P.under R).height`. -/
theorem height_under_eq_of_integrallyClosed_domain {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [IsIntegrallyClosed R]
    [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S] (P : Ideal S) :
    P.height = (P.under R).height :=
  Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown P

/-- **Cohen–Seidenberg Dimension Invariance (Algebra Form)**: any faithful integral algebra `S`
over `R` satisfies `ringKrullDim S = ringKrullDim R`. -/
theorem cohenSeidenberg_krullDim_eq_of_integral (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R :=
  TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul

/-- **Cohen–Seidenberg Dimension Invariance (Ring-Homomorphism Form)**: an injective integral ring
homomorphism `f : R →+* S` preserves Krull dimension. -/
theorem cohenSeidenberg_krullDim_eq_of_injective {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := ⟨hint⟩
  have _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  exact cohenSeidenberg_krullDim_eq_of_integral R S

/-- **Quotient Dimension Invariance Under Integral Extensions**: for any integral algebra `S`
over `R` and any ideal `P` of `S`, `ringKrullDim (S ⧸ P) = ringKrullDim (R ⧸ P.under R)`. -/
theorem cohenSeidenberg_krullDim_quotient_eq_of_integral {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] (P : Ideal S) :
    ringKrullDim (S ⧸ P) = ringKrullDim (R ⧸ P.under R) := by
  have hinj : Function.Injective (Ideal.quotientMap P (algebraMap R S) le_rfl) :=
    Ideal.quotientMap_injective
  have hint : (Ideal.quotientMap P (algebraMap R S) le_rfl).IsIntegral := by
    rw [isIntegral_quotientMap_iff]
    exact RingHom.IsIntegral.trans (algebraMap R S) (Ideal.Quotient.mk P)
      (Algebra.IsIntegral.isIntegral (R := R) (A := S))
      (RingHom.isIntegral_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective)
  exact cohenSeidenberg_krullDim_eq_of_injective
    (Ideal.quotientMap P (algebraMap R S) le_rfl) hinj hint

/-- **Localization Preserves Prime Height (Extension Form)**: for any localization `S` of `R` at a
submonoid `M` and any prime ideal `p` of `R` disjoint from `M`, `(p.map (algebraMap R S)).height =
p.height`. -/
theorem height_map_localization_eq {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (p : Ideal R) [p.IsPrime] (hdisj : Disjoint (M : Set R) (p : Set R)) :
    (p.map (algebraMap R S)).height = p.height :=
  IsLocalization.height_map_of_disjoint M p hdisj

/-- **Localization Preserves Ideal Height (Contraction Form)**: for any localization `S` of `R` at
a submonoid `M` and any ideal `J` of `S`, `(J.comap (algebraMap R S)).height = J.height`. -/
theorem height_comap_localization_eq {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (J : Ideal S) :
    (J.comap (algebraMap R S)).height = J.height := by
  simpa only [Ideal.under_def] using IsLocalization.height_under M J

/-- The Krull dimension of the localization `Localization.AtPrime p` equals `p.height`. -/
theorem ringKrullDim_localization_atPrime_eq_height {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] :
    ringKrullDim (Localization.AtPrime p) = p.height :=
  IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)

/-- Localizing a commutative ring at any submonoid `M` cannot increase its Krull dimension. -/
theorem ringKrullDim_localization_le {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  rw [ringKrullDim_le_iff_height_le]
  intro Q hQ
  have hcomap : (Q.comap (algebraMap R S)).IsPrime := Ideal.IsPrime.comap (algebraMap R S)
  rw [← height_comap_localization_eq M Q]
  exact Ideal.height_le_ringKrullDim_of_isPrime (I := Q.comap (algebraMap R S))

/-- Passing to a quotient ring `R ⧸ I` cannot increase Krull dimension. -/
theorem ringKrullDim_quotient_le {R : Type u} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) ≤ ringKrullDim R :=
  _root_.ringKrullDim_quotient_le I

/-- Passing to the quotient `R ⧸ q` does not increase the height of an ideal `p ≥ q`. -/
theorem height_map_quotient_le {R : Type u} [CommRing R] {p q : Ideal R} (hqp : q ≤ p) :
    (p.map (Ideal.Quotient.mk q)).height ≤ p.height :=
  Ideal.height_map_quotientMk_le hqp

/-- For any ideal `p` of a commutative ring `R`,
`ringKrullDim (R ⧸ p) + p.height ≤ ringKrullDim R`. -/
theorem ringKrullDim_quotient_add_height_le {R : Type u} [CommRing R] (p : Ideal R) :
    ringKrullDim (R ⧸ p) + p.height ≤ ringKrullDim R := by
  rw [add_comm]
  exact Ideal.height_add_ringKrullDim_quotient_le p

/-- In an integral domain `R`, quotienting by a nonzero ideal `q ≤ p` drops the height of `p` by
at least `1`. -/
theorem height_map_quotient_add_one_le_of_domain {R : Type u} [CommRing R] [IsDomain R]
    {p q : Ideal R} (hqp : q ≤ p) (hq : q ≠ ⊥) :
    (p.map (Ideal.Quotient.mk q)).height + 1 ≤ p.height := by
  refine Ideal.height_map_quotientMk_add_one_le hqp ?_
  intro m hm hqm
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hm
  subst hm
  exact hq (le_bot_iff.mp hqm)

/-! ### 4. Seidenberg's Polynomial-Ring Sandwich & Exact Equality Cases -/

/-- **Seidenberg's Krull Dimension Sandwich**: for any commutative ring `R`,
`1 + ringKrullDim R ≤ ringKrullDim R[X] ≤ 1 + 2 * ringKrullDim R`. -/
theorem krullDim_polynomialRing_bounds (R : Type u) [CommRing R] :
    1 + ringKrullDim R ≤ ringKrullDim R[X] ∧ ringKrullDim R[X] ≤ 1 + 2 * ringKrullDim R := by
  refine ⟨?_, ?_⟩
  · rw [add_comm]
    exact ringKrullDim_succ_le_ringKrullDim_polynomial
  · rw [add_comm]
    exact Polynomial.ringKrullDim_le

/-- Over a Noetherian commutative ring `R`, `ringKrullDim R[X] = 1 + ringKrullDim R`. -/
theorem krullDim_polynomialRing_of_noetherian (R : Type u) [CommRing R] [IsNoetherianRing R] :
    ringKrullDim R[X] = 1 + ringKrullDim R := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, add_comm]

/-- Over a Noetherian commutative ring `R`, `ringKrullDim (MvPolynomial (Fin n) R)` equals
`n + ringKrullDim R`. -/
theorem krullDim_mvPolynomial_of_noetherian (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) R) = n + ringKrullDim R := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_fin, add_comm]

/-- Over any field `K`, the univariate polynomial ring `K[X]` has Krull dimension `1`. -/
theorem krullDim_polynomialRing_of_field (K : Type u) [Field K] :
    ringKrullDim K[X] = 1 := by
  rw [krullDim_polynomialRing_of_noetherian K, ringKrullDim_eq_zero_of_field, add_zero]

/-- Over any field `K`, the multivariable polynomial ring `MvPolynomial (Fin n) K` has Krull
dimension `n`. -/
theorem krullDim_mvPolynomial_of_field (K : Type u) [Field K] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) K) = n := by
  rw [krullDim_mvPolynomial_of_noetherian K n, ringKrullDim_eq_zero_of_field, add_zero]

/-- Over a principal ideal domain `R` that is not a field, `R[X]` has Krull dimension `2`. -/
theorem krullDim_polynomialRing_of_pid (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (h : ¬ IsField R) :
    ringKrullDim R[X] = 2 := by
  rw [krullDim_polynomialRing_of_noetherian R, IsPrincipalIdealRing.ringKrullDim_eq_one R h]
  norm_num

private theorem isPrime_map_C_aux {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] :
    (p.map (C : R →+* R[X])).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp (Ideal.isDomain_map_C_quotient ‹p.IsPrime›)

private theorem comap_C_map_C_aux {R : Type*} [CommRing R] (I : Ideal R) :
    (I.map (C : R →+* R[X])).comap C = I := by
  ext a
  simp only [Ideal.mem_comap, Ideal.mem_map_C_iff, coeff_C]
  exact ⟨fun h ↦ by simpa using h 0, fun ha n ↦ by split_ifs <;> simp [ha]⟩

private theorem eq_map_C_comap_of_lt_of_comap_C_eq {R : Type*} [CommRing R]
    {P Q : Ideal R[X]} [P.IsPrime] [Q.IsPrime]
    (hPQ : P < Q) (hcomap : P.comap C = Q.comap C) : P = (P.comap C).map C := by
  let p : Ideal R := P.comap C
  have hp : p.IsPrime := Ideal.IsPrime.comap C
  rcases (Ideal.map_comap_le : p.map C ≤ P).eq_or_lt with hEq | hlt
  · exact hEq.symm
  exfalso
  let pSpec : PrimeSpectrum R := ⟨p, hp⟩
  have hfib : Order.krullDim (PrimeSpectrum.comap (C : R →+* R[X]) ⁻¹' {pSpec}) ≤ (1 : ℕ) := by
    rw [show (C : R →+* R[X]) = algebraMap R R[X] from rfl,
      Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R R[X] pSpec),
      ← ringKrullDim,
      ← ringKrullDim_eq_of_ringEquiv (polyEquivTensor R pSpec.asIdeal.ResidueField).toRingEquiv,
      ← Ring.krullDimLE_iff]
    infer_instance
  let s : LTSeries (PrimeSpectrum.comap (C : R →+* R[X]) ⁻¹' {pSpec}) :=
    ⟨2, ![⟨⟨p.map C, isPrime_map_C_aux p⟩, PrimeSpectrum.ext (comap_C_map_C_aux p)⟩,
        ⟨⟨P, ‹_›⟩, rfl⟩, ⟨⟨Q, ‹_›⟩, PrimeSpectrum.ext hcomap.symm⟩], fun i ↦ by
      fin_cases i <;> [exact hlt; exact hPQ]⟩
  have hbad : (2 : WithBot ℕ∞) ≤ (1 : ℕ) := (Order.LTSeries.length_le_krullDim s).trans hfib
  norm_cast at hbad

private theorem exists_eq_C_mul_and_coeff_eq_one {V : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] {f : V[X]} (hf : f ≠ 0) :
    ∃ (c : V) (f₀ : V[X]),
      c ≠ 0 ∧ f = C c * f₀ ∧ (∀ n, c ∣ f.coeff n) ∧ ∃ j, f₀.coeff j = 1 := by
  obtain ⟨j, hj, hdiv⟩ := TauCeti.PreValuationRing.exists_mem_forall_dvd
    (Polynomial.support_nonempty.mpr hf) (fun i ↦ f.coeff i)
  let c := f.coeff j
  have hc : c ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hdiv_all (n : ℕ) : c ∣ f.coeff n :=
    if hn : n ∈ f.support then hdiv n hn else (Polynomial.notMem_support_iff.mp hn) ▸ dvd_zero c
  let f₀ : V[X] := ∑ i ∈ f.support, monomial i (hdiv_all i).choose
  have hcoeff (n : ℕ) : f₀.coeff n = if n ∈ f.support then (hdiv_all n).choose else 0 := by
    change (lcoeff V n) (∑ i ∈ f.support, monomial i (hdiv_all i).choose) = _
    rw [map_sum]
    simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq']
  refine ⟨c, f₀, hc, ?_, hdiv_all, j, ?_⟩
  · ext n
    rw [coeff_C_mul, hcoeff]
    by_cases hn : n ∈ f.support
    · rw [ite_eq_left hn, ← (hdiv_all n).choose_spec]
    · rw [ite_eq_right hn, mul_zero, Polynomial.notMem_support_iff.mp hn]
  · rw [hcoeff, ite_eq_left hj]
    exact mul_left_cancel₀ hc ((hdiv_all j).choose_spec.symm.trans (mul_one c).symm)

private theorem eq_map_C_comap_of_le_map_C {V : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] {P : Ideal V[X]} [P.IsPrime] {q : Ideal V} (hq : q ≠ ⊤)
    (hPq : P ≤ q.map C) : P = (P.comap C).map C := by
  refine le_antisymm (fun g hg ↦ ?_) Ideal.map_comap_le
  rcases eq_or_ne g 0 with rfl | hg0
  · exact Ideal.zero_mem _
  obtain ⟨c, g₀, _, hgf, _, j, hj1⟩ := exists_eq_C_mul_and_coeff_eq_one hg0
  rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› (hgf ▸ hg) with hcP | hg₀P
  · exact hgf ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C hcP)
  · exact (hq ((Ideal.eq_top_iff_one q).mpr
      (hj1 ▸ Ideal.mem_map_C_iff.mp (hPq hg₀P) j))).elim

private theorem height_map_C {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    (p : Ideal V) [p.IsPrime] : (p.map (C : V →+* V[X])).height = p.height := by
  let Qp : PrimeSpectrum V[X] := ⟨p.map C, isPrime_map_C_aux p⟩
  let pp : PrimeSpectrum V := ⟨p, ‹_›⟩
  rw [show (p.map (C : V →+* V[X])).height = Qp.asIdeal.height from rfl,
    show p.height = pp.asIdeal.height from rfl,
    PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  refine le_antisymm (Order.height_le_iff.mpr fun s hs ↦ ?_)
    (Order.height_le_iff.mpr fun t ht ↦ ?_)
  · have hstrict (i : Fin s.length) :
        PrimeSpectrum.comap C (s i.castSucc) < PrimeSpectrum.comap C (s i.succ) := by
      change (s i.castSucc).asIdeal.comap C < (s i.succ).asIdeal.comap C
      refine (Ideal.comap_mono (s.step i).le).lt_of_ne fun hEq ↦ (s.step i).ne <|
        PrimeSpectrum.ext (by
          rw [eq_map_C_comap_of_le_map_C (Ideal.IsPrime.ne_top ‹_›)
            ((s.monotone (Fin.le_last i.castSucc)).trans hs), hEq,
            ← eq_map_C_comap_of_le_map_C (Ideal.IsPrime.ne_top ‹_›)
            ((s.monotone (Fin.le_last i.succ)).trans hs)])
    exact Order.length_le_height (p := ⟨s.length, fun k ↦ PrimeSpectrum.comap C (s k), hstrict⟩)
      ((Ideal.comap_mono hs).trans_eq (comap_C_map_C_aux p))
  · let mapSpec : PrimeSpectrum V → PrimeSpectrum V[X] :=
      fun q ↦ ⟨q.asIdeal.map C, isPrime_map_C_aux q.asIdeal⟩
    have hmap_strict : StrictMono mapSpec := fun q₁ q₂ hlt ↦
      (Ideal.map_mono hlt.le).lt_of_ne fun hEq ↦ hlt.ne (PrimeSpectrum.ext
        (by rw [← comap_C_map_C_aux q₁.asIdeal, hEq, comap_C_map_C_aux q₂.asIdeal]))
    simpa using Order.length_le_height (p := t.map mapSpec hmap_strict) (Ideal.map_mono ht)

private theorem orderHeight_le_comap_add_one {V : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] :
    ∀ (n : ℕ) (x : PrimeSpectrum V[X]) (s : LTSeries (PrimeSpectrum V[X])),
      s.length = n → s.last = x →
        (n : ℕ∞) ≤ Order.height (PrimeSpectrum.comap (C : V →+* V[X]) x) + 1
  | 0, _, _, _, _ => by simp
  | m + 1, x, s, hlen, hlast => by
    let y : PrimeSpectrum V[X] := s.eraseLast.last
    have hyx : y < x := hlast ▸ s.eraseLast_last_rel_last (by omega)
    have hlen_erase : s.eraseLast.length = m := by simp [hlen]
    rcases (Ideal.comap_mono hyx.le : y.asIdeal.comap C ≤ x.asIdeal.comap C).eq_or_lt
      with hEq | hlt
    · have hy_eq : y.asIdeal = (x.asIdeal.comap C).map C :=
        hEq ▸ eq_map_C_comap_of_lt_of_comap_C_eq hyx hEq
      have hy_height :
          Order.height y = Order.height (PrimeSpectrum.comap (C : V →+* V[X]) x) := by
        have : (x.asIdeal.comap (C : V →+* V[X])).IsPrime := Ideal.IsPrime.comap C
        rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight, hy_eq]
        exact height_map_C (x.asIdeal.comap C)
      have hm : (m : ℕ∞) ≤ Order.height (PrimeSpectrum.comap C x) := by
        rw [← hy_height, ← hlen_erase]
        exact Order.length_le_height_last
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add hm le_rfl
    · have hlt' : PrimeSpectrum.comap C y < PrimeSpectrum.comap C x := hlt
      have hm := (orderHeight_le_comap_add_one m y s.eraseLast hlen_erase rfl).trans
        (Order.height_add_one_le hlt')
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add hm le_rfl

/-- Over a valuation domain `V` (not assumed Noetherian),
`ringKrullDim V[X] = 1 + ringKrullDim V`. -/
theorem krullDim_polynomialRing_of_valuationRing (V : Type u) [CommRing V] [IsDomain V]
    [ValuationRing V] :
    ringKrullDim V[X] = 1 + ringKrullDim V := by
  refine le_antisymm ?_ (by rw [add_comm]; exact ringKrullDim_succ_le_ringKrullDim_polynomial)
  rw [ringKrullDim, Order.krullDim_eq_iSup_height]
  refine iSup_le fun x ↦ ?_
  have hle_height : Order.height x ≤ Order.height (PrimeSpectrum.comap (C : V →+* V[X]) x) + 1 :=
    Order.height_le fun s hs ↦ orderHeight_le_comap_add_one s.length x s rfl hs
  have hpx :
      (Order.height (PrimeSpectrum.comap (C : V →+* V[X]) x) : WithBot ℕ∞) ≤ ringKrullDim V :=
    Order.height_le_krullDim (PrimeSpectrum.comap (C : V →+* V[X]) x)
  rw [add_comm]
  exact (WithBot.coe_le_coe.mpr hle_height).trans
    ((WithBot.coe_add _ 1).le.trans (add_le_add hpx le_rfl))

attribute [local instance] Polynomial.algebra in
/-- **Polynomial Krull Dimension of Prüfer Domains**: if `R` is an integral domain whose
localization at every maximal ideal is a valuation ring, then
`ringKrullDim R[X] = 1 + ringKrullDim R`. -/
theorem krullDim_polynomialRing_of_valuation_localizations (R : Type u) [CommRing R] [IsDomain R]
    (hval : ∀ (m : Ideal R) [m.IsMaximal], ValuationRing (Localization.AtPrime m)) :
    ringKrullDim R[X] = 1 + ringKrullDim R := by
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim_le_iff_height_le]
    intro Q hQ
    let p : Ideal R := Q.comap C
    have hp : p.IsPrime := Ideal.IsPrime.comap C
    obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
    have : m.IsPrime := hm_max.isPrime
    let V := Localization.AtPrime m
    have : ValuationRing V := @hval m hm_max
    have : IsDomain V := IsLocalization.isDomain_of_atPrime V m
    let M : Submonoid R[X] := m.primeCompl.map C
    have : IsLocalization M V[X] := Polynomial.isLocalization m.primeCompl V
    have hdisj : Disjoint (M : Set R[X]) (Q : Set R[X]) := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hrQ
      exact hr (hpm hrQ)
    let QV : Ideal V[X] := Q.map (algebraMap R[X] V[X])
    have hQV_prime : QV.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M V[X] Q hQ hdisj
    have hQ_height : Q.height = QV.height :=
      (IsLocalization.height_map_of_disjoint M Q hdisj).symm
    have hQV_le : (QV.height : WithBot ℕ∞) ≤ ringKrullDim V[X] :=
      Ideal.height_le_ringKrullDim_of_isPrime
    have hVX_dim : ringKrullDim V[X] = 1 + ringKrullDim V :=
      krullDim_polynomialRing_of_valuationRing V
    have hV_dim : ringKrullDim V = m.height :=
      IsLocalization.AtPrime.ringKrullDim_eq_height m V
    have hm_le : (m.height : WithBot ℕ∞) ≤ ringKrullDim R :=
      Ideal.height_le_ringKrullDim_of_isPrime
    rw [hQ_height]
    calc
      (QV.height : WithBot ℕ∞) ≤ ringKrullDim V[X] := hQV_le
      _ = 1 + ringKrullDim V := hVX_dim
      _ = 1 + (m.height : WithBot ℕ∞) := by rw [hV_dim]
      _ ≤ 1 + ringKrullDim R := add_le_add le_rfl hm_le
  · rw [add_comm]
    exact ringKrullDim_succ_le_ringKrullDim_polynomial

/-! ### 5. Concrete Non-Degenerate & Sharpness Witnesses -/

/-- `ℤ` has Krull dimension `1`, `ℤ[X]` has Krull dimension `2`, and the prime ideal `(2)` has
height `1`. -/
theorem krullDim_int_and_polynomial_example :
    ringKrullDim ℤ = 1 ∧ ringKrullDim ℤ[X] = 2 ∧ (Ideal.span {(2 : ℤ)}).height = 1 := by
  have hZ : ringKrullDim ℤ = 1 := IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField
  have hZX : ringKrullDim ℤ[X] = 2 := by
    rw [krullDim_polynomialRing_of_noetherian ℤ, hZ]
    norm_num
  have hm : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_two.irreducible)
  have h2 : (Ideal.span {(2 : ℤ)}).height = 1 :=
    IsPrincipalIdealRing.height_eq_one_of_isMaximal (Ideal.span {(2 : ℤ)}) Int.not_isField
  exact ⟨hZ, hZX, h2⟩

private noncomputable def seidenbergSubring (k : Type*) [Field k] :
    Subring (PowerSeries (RatFunc k)) :=
  (algebraMap k (RatFunc k)).range.comap PowerSeries.constantCoeff

private instance instIsDomainSeidenbergSubring (k : Type*) [Field k] :
    IsDomain (seidenbergSubring k) :=
  Subring.instIsDomainSubtypeMem (seidenbergSubring k)

private noncomputable def seidenbergMaximalIdeal (k : Type*) [Field k] :
    Ideal (seidenbergSubring k) :=
  RingHom.ker ((PowerSeries.constantCoeff (R := RatFunc k)).comp (seidenbergSubring k).subtype)

private theorem mem_seidenbergMaximalIdeal_iff {k : Type*} [Field k] {f : seidenbergSubring k} :
    f ∈ seidenbergMaximalIdeal k ↔ PowerSeries.constantCoeff f.1 = 0 := by rfl

private theorem algebraMap_num_coeff_zero_seidenberg (k : Type*) [Field k]
    (f : seidenbergSubring k) :
    algebraMap k (RatFunc k) (((PowerSeries.constantCoeff f.1).num).coeff 0) =
      PowerSeries.constantCoeff f.1 := by
  obtain ⟨c, hc⟩ := f.2
  rw [← hc, RatFunc.algebraMap_eq_C, RatFunc.num_C, coeff_C_zero]

private noncomputable def seidenbergConstantCoeff (k : Type*) [Field k] :
    seidenbergSubring k →+* k where
  toFun f := ((PowerSeries.constantCoeff f.1).num).coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' f g := (algebraMap k (RatFunc k)).injective <| by
    simp only [map_add, algebraMap_num_coeff_zero_seidenberg]
    exact map_add _ f.1 g.1
  map_mul' f g := (algebraMap k (RatFunc k)).injective <| by
    simp only [map_mul, algebraMap_num_coeff_zero_seidenberg]
    exact map_mul _ f.1 g.1

private theorem algebraMap_seidenbergConstantCoeff {k : Type*} [Field k]
    (f : seidenbergSubring k) :
    algebraMap k (RatFunc k) (seidenbergConstantCoeff k f) = PowerSeries.constantCoeff f.1 :=
  algebraMap_num_coeff_zero_seidenberg k f

private theorem ker_seidenbergConstantCoeff (k : Type*) [Field k] :
    RingHom.ker (seidenbergConstantCoeff k) = seidenbergMaximalIdeal k := by
  ext f
  rw [RingHom.mem_ker, mem_seidenbergMaximalIdeal_iff, ← algebraMap_seidenbergConstantCoeff]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ (algebraMap k (RatFunc k)).injective (h.trans (map_zero _).symm)⟩

private noncomputable def seidenbergS (k : Type*) [Field k] : seidenbergSubring k :=
  ⟨PowerSeries.X, ⟨0, by simp⟩⟩

private theorem seidenbergS_ne_zero (k : Type*) [Field k] : seidenbergS k ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : seidenbergSubring k ↦ PowerSeries.coeff 1 x.1) h
  simp [seidenbergS] at h1

private theorem seidenbergS_mem_maximalIdeal (k : Type*) [Field k] :
    seidenbergS k ∈ seidenbergMaximalIdeal k := by
  simp [mem_seidenbergMaximalIdeal_iff, seidenbergS]

private noncomputable def seidenbergTS (k : Type*) [Field k] : seidenbergSubring k :=
  ⟨PowerSeries.C RatFunc.X * PowerSeries.X, ⟨0, by simp⟩⟩

private noncomputable def seidenbergEvalHom (k : Type*) [Field k] :
    (seidenbergSubring k)[X] →+* PowerSeries (RatFunc k) :=
  eval₂RingHom (seidenbergSubring k).subtype (PowerSeries.C RatFunc.X)

private theorem isUnit_seidenbergSubring_iff {k : Type*} [Field k] {f : seidenbergSubring k} :
    IsUnit f ↔ PowerSeries.constantCoeff f.1 ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ h0 ↦ ?_, fun hf0 ↦ ?_⟩
  · have h1 : PowerSeries.constantCoeff (u.1 * (u⁻¹).1).1 = 1 := by simp
    rw [Subring.coe_mul, map_mul, hu, h0, zero_mul] at h1
    exact zero_ne_one h1
  · obtain ⟨c, hc⟩ := f.2
    have hinv_mem : (f.1)⁻¹ ∈ seidenbergSubring k := by
      change PowerSeries.constantCoeff (f.1)⁻¹ ∈ (algebraMap k (RatFunc k)).range
      rw [PowerSeries.constantCoeff_inv, ← hc, ← map_inv₀]
      exact ⟨c⁻¹, rfl⟩
    exact ⟨⟨f, ⟨(f.1)⁻¹, hinv_mem⟩, Subtype.ext (PowerSeries.mul_inv_cancel f.1 hf0),
      Subtype.ext (PowerSeries.inv_mul_cancel f.1 hf0)⟩, rfl⟩

private theorem le_seidenbergMaximalIdeal_of_isPrime {k : Type*} [Field k]
    (p : Ideal (seidenbergSubring k)) [p.IsPrime] :
    p ≤ seidenbergMaximalIdeal k := by
  intro f hf
  by_contra hnot
  have hunit : IsUnit f := isUnit_seidenbergSubring_iff.mpr hnot
  exact ‹p.IsPrime›.ne_top (p.eq_top_of_isUnit_mem hf hunit)

private theorem eq_seidenbergMaximalIdeal_of_isPrime_of_ne_bot {k : Type*} [Field k]
    {p : Ideal (seidenbergSubring k)} [p.IsPrime] (hp : p ≠ ⊥) :
    p = seidenbergMaximalIdeal k := by
  refine le_antisymm (le_seidenbergMaximalIdeal_of_isPrime p) fun g hg ↦ ?_
  obtain ⟨f, hfp, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  let m := f.1.order.toNat
  let u := f.1.divXPowOrder
  have hu0 : PowerSeries.constantCoeff u ≠ 0 :=
    PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr fun h ↦ hf0 (Subtype.ext h)
  obtain ⟨h, hgh⟩ := PowerSeries.X_dvd_iff.mpr (mem_seidenbergMaximalIdeal_iff.mp hg)
  let w : seidenbergSubring k := ⟨PowerSeries.X * u⁻¹ * h ^ (m + 1), ⟨0, by simp⟩⟩
  have hgpow : g ^ (m + 1) = f * w := Subtype.ext <| by
    change g.1 ^ (m + 1) = f.1 * (PowerSeries.X * u⁻¹ * h ^ (m + 1))
    rw [hgh, mul_pow, ← PowerSeries.X_pow_order_mul_divXPowOrder (f := f.1), pow_succ]
    calc
      PowerSeries.X ^ (m + 1) * h ^ (m + 1)
          = PowerSeries.X ^ m * PowerSeries.X * (u * u⁻¹) * h ^ (m + 1) := by
            rw [PowerSeries.mul_inv_cancel u hu0, mul_one, ← pow_succ]
      _ = PowerSeries.X ^ m * u * (PowerSeries.X * u⁻¹ * h ^ (m + 1)) := by ring
  exact Ideal.IsPrime.mem_of_pow_mem ‹p.IsPrime› (m + 1) (hgpow ▸ Ideal.mul_mem_right w p hfp)

private theorem ringKrullDim_seidenbergSubring (k : Type*) [Field k] :
    ringKrullDim (seidenbergSubring k) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim, Order.krullDim_le_one_iff]
    intro p
    rcases eq_or_ne p.asIdeal ⊥ with hp | hp
    · exact .inl fun q _ ↦ show p.asIdeal ≤ q.asIdeal by rw [hp]; exact bot_le
    · refine .inr fun q _ ↦ ?_
      change q.asIdeal ≤ p.asIdeal
      rw [eq_seidenbergMaximalIdeal_of_isPrime_of_ne_bot hp]
      exact le_seidenbergMaximalIdeal_of_isPrime q.asIdeal
  · rw [ringKrullDim, Order.one_le_krullDim_iff]
    have hm_prime : (seidenbergMaximalIdeal k).IsPrime := RingHom.ker_isPrime _
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨seidenbergMaximalIdeal k, hm_prime⟩,
      bot_lt_iff_ne_bot.mpr fun h ↦ seidenbergS_ne_zero k ?_⟩
    have hm_bot : seidenbergMaximalIdeal k = ⊥ := congrArg PrimeSpectrum.asIdeal h
    exact (Submodule.mem_bot (R := seidenbergSubring k)).mp
      (hm_bot ▸ seidenbergS_mem_maximalIdeal k)

private theorem comap_evalZero_eq_map_C_sup_span_X {R : Type*} [CommRing R] (I : Ideal R) :
    I.comap (evalRingHom (0 : R)) = I.map C ⊔ Ideal.span {X} := by
  refine le_antisymm (fun F hF ↦ ?_) (sup_le ?_ ?_)
  · rw [Ideal.mem_comap, coe_evalRingHom] at hF
    have hdvd : (X : R[X]) ∣ F - C (F.eval 0) := by
      simpa using (X_sub_C_dvd_sub_C_eval (a := (0 : R)) (p := F))
    rw [show F = C (F.eval 0) + (F - C (F.eval 0)) by ring]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem C hF))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr hdvd))
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simpa using ha
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, coe_evalRingHom, eval_X]
    exact I.zero_mem

private theorem bot_lt_ker_seidenbergEvalHom (k : Type*) [Field k] :
    (⊥ : Ideal (seidenbergSubring k)[X]) < RingHom.ker (seidenbergEvalHom k) := by
  refine bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨C (seidenbergS k) * X - C (seidenbergTS k), ?_, fun h0 ↦ ?_⟩)
  · rw [RingHom.mem_ker, map_sub, map_mul, seidenbergEvalHom]
    simp only [coe_eval₂RingHom, eval₂_C, eval₂_X, Subring.coe_subtype]
    simp [seidenbergS, seidenbergTS, mul_comm]
  · have h1 := congrArg (fun p : (seidenbergSubring k)[X] ↦ p.coeff 1) h0
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, sub_zero,
      coeff_zero] at h1
    exact seidenbergS_ne_zero k h1

private theorem ker_seidenbergEvalHom_lt_map_C_seidenbergMaximalIdeal (k : Type*) [Field k] :
    RingHom.ker (seidenbergEvalHom k) < (seidenbergMaximalIdeal k).map C := by
  refine lt_of_le_of_ne (fun F hF ↦ ?_) (fun hEq ↦ ?_)
  · rw [RingHom.mem_ker, seidenbergEvalHom, coe_eval₂RingHom] at hF
    have h0 := congrArg PowerSeries.constantCoeff hF
    rw [map_zero, hom_eval₂, PowerSeries.constantCoeff_C] at h0
    have hcomp : PowerSeries.constantCoeff.comp (seidenbergSubring k).subtype =
        (algebraMap k (RatFunc k)).comp (seidenbergConstantCoeff k) :=
      RingHom.ext fun g ↦ (algebraMap_seidenbergConstantCoeff g).symm
    rw [hcomp, ← eval₂_map, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap] at h0
    have hFmap := (RatFunc.algebraMap_injective k) (h0.trans (map_zero _).symm)
    rw [Ideal.mem_map_C_iff]
    intro j
    have hj := congrArg (fun p : k[X] ↦ p.coeff j) hFmap
    simp only [coeff_map, coeff_zero] at hj
    rwa [← ker_seidenbergConstantCoeff, RingHom.mem_ker]
  · have hmem :=
      Ideal.mem_map_of_mem (C : seidenbergSubring k →+* _) (seidenbergS_mem_maximalIdeal k)
    rw [← hEq, RingHom.mem_ker, seidenbergEvalHom, coe_eval₂RingHom, eval₂_C] at hmem
    exact PowerSeries.X_ne_zero hmem

private theorem map_C_seidenbergMaximalIdeal_lt_sup_span_X (k : Type*) [Field k] :
    (seidenbergMaximalIdeal k).map C <
      (seidenbergMaximalIdeal k).map C ⊔ Ideal.span {(X : (seidenbergSubring k)[X])} := by
  refine lt_of_le_of_ne le_sup_left fun hEq ↦ ?_
  have hmem := hEq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self X)
  have h1 := (Ideal.mem_map_C_iff.mp hmem) 1
  rw [coeff_X_one, mem_seidenbergMaximalIdeal_iff] at h1
  simp at h1

private theorem ringKrullDim_polynomial_seidenbergSubring (k : Type*) [Field k] :
    ringKrullDim (seidenbergSubring k)[X] = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := Polynomial.ringKrullDim_le (R := seidenbergSubring k)
    rw [ringKrullDim_seidenbergSubring] at hle
    norm_num at hle
    exact hle
  · have hm_prime : (seidenbergMaximalIdeal k).IsPrime := RingHom.ker_isPrime _
    have hp2 : ((seidenbergMaximalIdeal k).map (C : seidenbergSubring k →+* _)).IsPrime :=
      isPrime_map_C_aux (seidenbergMaximalIdeal k)
    have hp3 : ((seidenbergMaximalIdeal k).map C ⊔
        Ideal.span {(X : (seidenbergSubring k)[X])}).IsPrime := by
      rw [← comap_evalZero_eq_map_C_sup_span_X]
      exact Ideal.IsPrime.comap _
    let s : LTSeries (PrimeSpectrum (seidenbergSubring k)[X]) :=
      ⟨3, ![⟨⊥, Ideal.isPrime_bot⟩, ⟨RingHom.ker (seidenbergEvalHom k), RingHom.ker_isPrime _⟩,
          ⟨(seidenbergMaximalIdeal k).map C, hp2⟩,
          ⟨(seidenbergMaximalIdeal k).map C ⊔ Ideal.span {X}, hp3⟩], fun i ↦ by
        fin_cases i <;> [exact bot_lt_ker_seidenbergEvalHom k;
          exact ker_seidenbergEvalHom_lt_map_C_seidenbergMaximalIdeal k;
          exact map_C_seidenbergMaximalIdeal_lt_sup_span_X k]⟩
    exact Order.LTSeries.length_le_krullDim s

/-- Seidenberg's 1-dimensional local domain `A_ℚ` witnesses that the upper bound
`ringKrullDim V[X] ≤ 1 + 2 * ringKrullDim V` is sharp. -/
theorem seidenberg_polynomial_upperBound_sharp_example :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V),
      ringKrullDim V = 1 ∧ ringKrullDim V[X] = 1 + 2 * ringKrullDim V := by
  refine ⟨seidenbergSubring ℚ, inferInstance, inferInstance, ?_, ?_⟩
  · exact ringKrullDim_seidenbergSubring ℚ
  · rw [ringKrullDim_seidenbergSubring ℚ, ringKrullDim_polynomial_seidenbergSubring ℚ]
    norm_num

end RingTheory.KrullPrueferHomol
