module

public import PaperLib.RingTheory.MultiplicativeIdeal.DedekindMertens
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer

import PaperLib.RingTheory.Ideal.FractionalIdeal.Prufer
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Gaussian Polynomials and Gaussian Rings

Let $R$ be a commutative semiring, and for $h \in R[X]$ denote by $c(h) \subseteq R$ its content
ideal (`Polynomial.contentIdeal`). One always has the submultiplicative inclusion
$c(f g) \subseteq c(f)\,c(g)$. A polynomial $f \in R[X]$ is *Gaussian* (`Polynomial.IsGaussian f`)
if $c(f g) = c(f)\,c(g)$ for every $g \in R[X]$, and $R$ is a *Gaussian semiring* (or *Gaussian
ring*, `Ring.IsGaussian R`) if every polynomial in $R[X]$ is Gaussian.

This module establishes the submonoid calculus, Dedekind–Mertens cancellation criteria, surjective
and localization permanence, maximal and prime local-global principles, Tsang's theorem for
pre-valuation and arithmetical rings, and the Tsang–Gilmer–Bazzoni–Glaz characterization of
integral-domain and reduced Gaussian rings:

1. **Definitions and submonoid structure (`\label{def:poly-gaussian}`,
   `\label{prop:poly-gaussian-submonoid}`(a))**: `Polynomial.IsGaussian` (`isGaussian_iff`,
   `IsGaussian.contentIdeal_mul`, `IsGaussian.contentIdeal_mul_right`,
   `isGaussian_iff_mul_contentIdeal_le`), `Ring.IsGaussian` (`isGaussian_iff`,
   `isGaussian_iff_contentIdeal_mul`, `Polynomial.isGaussian_of_isGaussian`), Gaussianity of
   monomials, constants, and powers of $X$ (`isGaussian_zero`, `isGaussian_one`, `isGaussian_C`,
   `isGaussian_monomial`, `isGaussian_C_mul_X_pow`, `isGaussian_X`, `isGaussian_X_pow`), closure
   under scalar and polynomial multiplication (`IsGaussian.C_mul`, `IsGaussian.mul`), and the
   bundled submonoid `Polynomial.gaussianSubmonoid`.
2. **Dedekind–Mertens criteria and homomorphic permanence
   (`\label{prop:poly-gaussian-submonoid}`(b)–(c))**: over a commutative ring, unit-content, monic,
   ideal-left-cancellative, and fractionally invertible polynomials are Gaussian
   (`isGaussian_of_contentIdeal_eq_top`, `Monic.isGaussian`, `isGaussian_of_mul_left_cancel`,
   `isGaussian_of_isUnit_coeIdeal`); over commutative semirings, surjective homomorphisms,
   quotients, and ring equivalences preserve Gaussian polynomials and Gaussian semirings
   (`IsGaussian.map_of_surjective`, `Ring.IsGaussian.of_surjective`,
   `Ideal.Quotient.instIsGaussian`, `RingEquiv.isGaussian_polynomial_iff`,
   `RingEquiv.isGaussian_iff`).
3. **Localization permanence and local-global principles
   (`\label{thm:poly-gaussian-local-global}`)**: Gaussian polynomials and Gaussian commutative rings
   descend and ascend across localizations at arbitrary multiplicative submonoids and across all
   maximal or all prime stalks (`IsGaussian.map_algebraMap_of_isLocalization`,
   `Ring.IsGaussian.of_isLocalization`, `Localization.instIsGaussian`,
   `Localization.AtPrime.instIsGaussian`, `Polynomial.isGaussian_iff_forall_isMaximal`,
   `Polynomial.isGaussian_iff_forall_isPrime`, `Ring.isGaussian_iff_forall_isMaximal`,
   `Ring.isGaussian_iff_forall_isPrime`).
4. **Tsang's quadratic ideal identities and pre-valuation theorem
   (`\label{thm:poly-tsang-prevaluation}`)**: over a Gaussian commutative ring,
   $(a, b)^2 = (a^2, b^2)$, $a b \in (a^2, b^2)$, and $a b = 0 \Rightarrow (a, b)^2 = (a^2 + b^2)$
   (`Ring.IsGaussian.span_pair_sq`, `Ring.IsGaussian.mul_mem_span_pair_sq`,
   `Ring.IsGaussian.span_pair_sq_of_mul_eq_zero`); over a commutative `PreValuationRing`, every
   polynomial factors as $f = C(a) f_1$ with $c(f) = (a)$ and $c(f_1) = \top$
   (`PreValuationRing.exists_eq_C_mul_and_contentIdeal_eq_top`), making every commutative
   pre-valuation ring and every arithmetical ring Gaussian (`Ring.instIsGaussianOfPreValuationRing`,
   `Ring.isGaussian_of_forall_isMaximal_preValuationRing`).
5. **Domain and reduced characterizations and separation witnesses
   (`\label{thm:poly-gaussian-reduced}`)**: an integral domain is Gaussian iff it is a Prüfer domain
   (`Ring.isGaussian_iff_isPruferDomain`, `IsPruferDomain.toIsGaussian`); a reduced local
   commutative ring is Gaussian iff it is an integral domain and a valuation ring
   (`Ring.IsGaussian.isDomain_of_isLocalRing_of_isReduced`, `Ring.isGaussian_iff_valuationRing`,
   `Ring.isGaussian_iff_isDomain_and_preValuationRing`); a reduced commutative ring satisfies the
   three-way stalk characterization `Ring.isGaussian_reduced_tfae`; and concrete witnesses separate
   reduced Gaussian domains (`Int.instIsGaussian`), non-reduced Gaussian rings
   (`ZMod.isGaussian_four_and_not_isReduced`), factorial non-Gaussian domains
   (`Polynomial.not_isGaussian_int`), and non-integrally-closed domains
   (`Polynomial.not_isGaussian_cuspSubalgebra`).

## Main declarations

- `Polynomial.IsGaussian`, `Polynomial.isGaussian_iff`,
  `Polynomial.IsGaussian.contentIdeal_mul`, `Polynomial.IsGaussian.contentIdeal_mul_right`,
  `Ring.IsGaussian`, `Ring.isGaussian_iff`,
  `Ring.isGaussian_iff_contentIdeal_mul`, `Polynomial.isGaussian_of_isGaussian`:
  Gaussian polynomials and Gaussian commutative semirings.
- `Polynomial.isGaussian_iff_mul_contentIdeal_le`, `Polynomial.isGaussian_zero`,
  `Polynomial.isGaussian_one`, `Polynomial.isGaussian_C`, `Polynomial.isGaussian_monomial`,
  `Polynomial.isGaussian_C_mul_X_pow`, `Polynomial.isGaussian_X`, `Polynomial.isGaussian_X_pow`,
  `Polynomial.IsGaussian.C_mul`, `Polynomial.IsGaussian.mul`, `Polynomial.gaussianSubmonoid`,
  `Polynomial.gaussianSubmonoid_def`, `Polynomial.mem_gaussianSubmonoid_iff`:
  monomial Gaussianity and multiplicative submonoid structure.
- `Polynomial.isGaussian_of_contentIdeal_eq_top`, `Polynomial.Monic.isGaussian`,
  `Polynomial.isGaussian_of_mul_left_cancel`, `Polynomial.isGaussian_of_isUnit_coeIdeal`,
  `Polynomial.IsGaussian.map_of_surjective`, `Ring.IsGaussian.of_surjective`,
  `Ideal.Quotient.instIsGaussian`, `RingEquiv.isGaussian_polynomial_iff`,
  `RingEquiv.isGaussian_iff`:
  Dedekind–Mertens cancellation criteria and surjective/isomorphic permanence.
- `Polynomial.IsGaussian.map_algebraMap_of_isLocalization`, `Ring.IsGaussian.of_isLocalization`,
  `Localization.instIsGaussian`, `Localization.AtPrime.instIsGaussian`,
  `Polynomial.isGaussian_iff_forall_isMaximal`, `Polynomial.isGaussian_iff_forall_isPrime`,
  `Ring.isGaussian_iff_forall_isMaximal`, `Ring.isGaussian_iff_forall_isPrime`:
  localization stability and maximal/prime local-global principles.
- `Ring.IsGaussian.span_pair_sq`, `Ring.IsGaussian.mul_mem_span_pair_sq`,
  `Ring.IsGaussian.span_pair_sq_of_mul_eq_zero`,
  `PreValuationRing.exists_eq_C_mul_and_contentIdeal_eq_top`,
  `Ring.instIsGaussianOfPreValuationRing`,
  `Ring.isGaussian_of_forall_isMaximal_preValuationRing`:
  Tsang's quadratic ideal identities, primitive factorization over pre-valuation rings, and
  Gaussianity of pre-valuation and arithmetical rings.
- `Ring.isGaussian_iff_isPruferDomain`, `IsPruferDomain.toIsGaussian`,
  `Ring.IsGaussian.isDomain_of_isLocalRing_of_isReduced`, `Ring.isGaussian_iff_valuationRing`,
  `Ring.isGaussian_iff_isDomain_and_preValuationRing`, `Ring.isGaussian_reduced_tfae`,
  `Int.instIsGaussian`, `ZMod.isGaussian_four_and_not_isReduced`, `Polynomial.not_isGaussian_int`,
  `Polynomial.not_isGaussian_cuspSubalgebra`:
  Tsang–Gilmer–Bazzoni–Glaz domain/reduced characterizations and separation witnesses.
-/

public section

open scoped Polynomial nonZeroDivisors

/-! ### Definitions of Gaussian polynomials and Gaussian commutative semirings -/

namespace Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A polynomial `f : R[X]` over a commutative semiring `R` is *Gaussian* if
`(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for every `g : R[X]`. -/
def IsGaussian (f : R[X]) : Prop :=
  ∀ g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal

/-- Definitional characterization of `Polynomial.IsGaussian`: `f : R[X]` is Gaussian if and only
if `(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for every `g : R[X]`. -/
@[grind =]
theorem isGaussian_iff {f : R[X]} :
    f.IsGaussian ↔ ∀ g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
  Iff.rfl

/-- Left content multiplicativity for a Gaussian polynomial `f : R[X]`. -/
theorem IsGaussian.contentIdeal_mul {f : R[X]} (hf : f.IsGaussian) (g : R[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
  hf g

/-- Right content multiplicativity for a Gaussian polynomial `g : R[X]`. -/
theorem IsGaussian.contentIdeal_mul_right (f : R[X]) {g : R[X]} (hg : g.IsGaussian) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  rw [mul_comm f g, hg.contentIdeal_mul, mul_comm]

/-- Because `(f * g).contentIdeal ≤ f.contentIdeal * g.contentIdeal` always holds, `f : R[X]` is
Gaussian if and only if `f.contentIdeal * g.contentIdeal ≤ (f * g).contentIdeal` for all `g`. -/
theorem isGaussian_iff_mul_contentIdeal_le {f : R[X]} :
    f.IsGaussian ↔ ∀ g : R[X], f.contentIdeal * g.contentIdeal ≤ (f * g).contentIdeal :=
  ⟨fun hf g ↦ (hf.contentIdeal_mul g).ge,
    fun h g ↦ le_antisymm (f.contentIdeal_mul_le_mul_contentIdeal g) (h g)⟩

/-- Every monomial `monomial n r` over a commutative semiring is Gaussian. -/
theorem isGaussian_monomial (n : ℕ) (r : R) : (monomial n r).IsGaussian := fun g ↦ by
  rw [contentIdeal_monomial_mul, contentIdeal_monomial]

/-- Every constant polynomial `C r` over a commutative semiring is Gaussian. -/
theorem isGaussian_C (r : R) : (C r).IsGaussian := by
  rw [← monomial_zero_left]
  exact isGaussian_monomial 0 r

/-- The zero polynomial over a commutative semiring is Gaussian. -/
theorem isGaussian_zero : (0 : R[X]).IsGaussian := by
  simpa only [map_zero] using isGaussian_C (0 : R)

/-- The constant polynomial `1` over a commutative semiring is Gaussian. -/
theorem isGaussian_one : (1 : R[X]).IsGaussian := by
  simpa only [map_one] using isGaussian_C (1 : R)

/-- Every scalar monomial `C r * X ^ n` over a commutative semiring is Gaussian. -/
theorem isGaussian_C_mul_X_pow (r : R) (n : ℕ) : (C r * X ^ n).IsGaussian := by
  rw [C_mul_X_pow_eq_monomial]
  exact isGaussian_monomial n r

/-- Every monomial power `X ^ n` over a commutative semiring is Gaussian. -/
theorem isGaussian_X_pow (n : ℕ) : (X ^ n : R[X]).IsGaussian := by
  simpa only [map_one, one_mul] using isGaussian_C_mul_X_pow (1 : R) n

/-- The indeterminate `X` over a commutative semiring is Gaussian. -/
theorem isGaussian_X : (X : R[X]).IsGaussian := by
  simpa only [pow_one] using isGaussian_X_pow (R := R) 1

/-- The product of two Gaussian polynomials over a commutative semiring is Gaussian. -/
theorem IsGaussian.mul {f g : R[X]} (hf : f.IsGaussian) (hg : g.IsGaussian) :
    (f * g).IsGaussian := fun h ↦ by
  rw [mul_assoc, hf.contentIdeal_mul, hg.contentIdeal_mul, ← mul_assoc, ← hf.contentIdeal_mul]

/-- Left scalar multiplication by `C r` preserves Gaussian polynomials over a commutative
semiring. -/
theorem IsGaussian.C_mul {f : R[X]} (hf : f.IsGaussian) (r : R) : (C r * f).IsGaussian :=
  (isGaussian_C r).mul hf

end CommSemiring

section GaussianSubmonoid

variable (R : Type*) [CommSemiring R]

/-- The multiplicative submonoid of Gaussian polynomials in `R[X]` over a commutative semiring
`R`. -/
def gaussianSubmonoid : Submonoid R[X] where
  carrier := {f : R[X] | f.IsGaussian}
  one_mem' := isGaussian_one
  mul_mem' hf hg := hf.mul hg

/-- Carrier characterization of `Polynomial.gaussianSubmonoid`. -/
theorem gaussianSubmonoid_def :
    (gaussianSubmonoid R : Set R[X]) = {f : R[X] | f.IsGaussian} := by
  rfl

variable {R} in
/-- A polynomial `f : R[X]` belongs to `Polynomial.gaussianSubmonoid R` if and only if
`f.IsGaussian`. -/
@[simp, grind =]
theorem mem_gaussianSubmonoid_iff {f : R[X]} :
    f ∈ gaussianSubmonoid R ↔ f.IsGaussian :=
  Iff.rfl

end GaussianSubmonoid

end Polynomial

namespace Ring

/-- A commutative semiring `R` is *Gaussian* if every polynomial `f : R[X]` is Gaussian, i.e.,
`(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for all `f, g : R[X]`. -/
class IsGaussian (R : Type*) [CommSemiring R] : Prop where
  /-- Every polynomial over `R` is Gaussian. -/
  isGaussian_polynomial : ∀ f : R[X], f.IsGaussian

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Definitional characterization of `Ring.IsGaussian R`: `R` is Gaussian if and only if every
polynomial `f : R[X]` is Gaussian. -/
@[grind =]
theorem isGaussian_iff :
    Ring.IsGaussian R ↔ ∀ f : R[X], f.IsGaussian :=
  ⟨fun h ↦ h.isGaussian_polynomial, fun h ↦ ⟨h⟩⟩

/-- Expanded content-ideal characterization of `Ring.IsGaussian R`: content ideals are
multiplicative on all pairs `f, g : R[X]`. -/
theorem isGaussian_iff_contentIdeal_mul :
    Ring.IsGaussian R ↔ ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
  ⟨fun h f g ↦ (h.isGaussian_polynomial f).contentIdeal_mul g, fun h ↦ ⟨fun f ↦ h f⟩⟩

end CommSemiring

end Ring

/-- Over a Gaussian commutative semiring `R`, every polynomial `f : R[X]` is Gaussian. -/
theorem Polynomial.isGaussian_of_isGaussian {R : Type*} [CommSemiring R] [Ring.IsGaussian R]
    (f : R[X]) : f.IsGaussian :=
  Ring.IsGaussian.isGaussian_polynomial f

/-! ### Dedekind–Mertens cancellation criteria and surjective/isomorphic permanence -/

section DedekindMertensAndSurjective

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, if left multiplication by `f.contentIdeal` cancels on ideals of
`R`, then `f` is Gaussian. -/
theorem isGaussian_of_mul_left_cancel {f : R[X]}
    (hc : ∀ ⦃I J : Ideal R⦄, f.contentIdeal * I = f.contentIdeal * J → I = J) :
    f.IsGaussian :=
  contentIdeal_mul_of_mul_left_cancel hc

/-- Over a commutative ring `R`, every polynomial `f : R[X]` with `f.contentIdeal = ⊤` is
Gaussian. -/
theorem isGaussian_of_contentIdeal_eq_top {f : R[X]} (hf : f.contentIdeal = ⊤) :
    f.IsGaussian :=
  isGaussian_of_mul_left_cancel fun I J h ↦ by simpa only [hf, Ideal.top_mul] using h

/-- Over a commutative ring `R`, every monic polynomial `f : R[X]` is Gaussian. -/
theorem Monic.isGaussian {f : R[X]} (hf : f.Monic) : f.IsGaussian :=
  isGaussian_of_contentIdeal_eq_top hf.contentIdeal_eq_top

/-- Over a commutative ring `R`, if `f.contentIdeal` is invertible as a fractional ideal in a total
ring of fractions `K` of `R`, then `f` is Gaussian. -/
theorem isGaussian_of_isUnit_coeIdeal {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]
    {f : R[X]} (hf : IsUnit (f.contentIdeal : FractionalIdeal R⁰ K)) : f.IsGaussian :=
  contentIdeal_mul_of_isUnit_coeIdeal hf

end CommRing

section Surjective

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Surjective homomorphic images of Gaussian polynomials over commutative semirings are
Gaussian. -/
theorem IsGaussian.map_of_surjective {f : R[X]} (hf : f.IsGaussian) (φ : R →+* S)
    (hφ : Function.Surjective φ) : (f.map φ).IsGaussian := fun G ↦ by
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective φ hφ G
  rw [← Polynomial.map_mul, contentIdeal_map_eq_map_contentIdeal, hf.contentIdeal_mul,
    Ideal.map_mul, ← contentIdeal_map_eq_map_contentIdeal, ← contentIdeal_map_eq_map_contentIdeal]

end Surjective

end Polynomial

/-- Every surjective homomorphic image of a Gaussian commutative semiring is Gaussian. -/
theorem Ring.IsGaussian.of_surjective {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Ring.IsGaussian R] (φ : R →+* S) (hφ : Function.Surjective φ) : Ring.IsGaussian S where
  isGaussian_polynomial F := by
    obtain ⟨f, rfl⟩ := Polynomial.map_surjective φ hφ F
    exact (Polynomial.isGaussian_of_isGaussian f).map_of_surjective φ hφ

namespace Ideal.Quotient

/-- Every quotient `R ⧸ I` of a Gaussian commutative ring `R` by an ideal `I` is Gaussian. -/
instance instIsGaussian {R : Type*} [CommRing R] [Ring.IsGaussian R] (I : Ideal R) :
    Ring.IsGaussian (R ⧸ I) :=
  Ring.IsGaussian.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end Ideal.Quotient

/-- Semiring equivalences preserve and reflect Gaussian polynomials. -/
theorem RingEquiv.isGaussian_polynomial_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) {f : R[X]} : (f.map (e : R →+* S)).IsGaussian ↔ f.IsGaussian := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.map_of_surjective (e : R →+* S) e.surjective⟩
  have hsymm := hf.map_of_surjective (e.symm : S →+* R) e.symm.surjective
  rwa [Polynomial.map_map, e.symm_comp, Polynomial.map_id] at hsymm

/-- Semiring equivalences preserve and reflect Gaussian commutative semirings. -/
theorem RingEquiv.isGaussian_iff {R S : Type*} [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    Ring.IsGaussian R ↔ Ring.IsGaussian S :=
  ⟨fun _ ↦ @Ring.IsGaussian.of_surjective R S _ _ ‹_› (e : R →+* S) e.surjective,
    fun _ ↦ @Ring.IsGaussian.of_surjective S R _ _ ‹_› (e.symm : S →+* R) e.symm.surjective⟩

end DedekindMertensAndSurjective

/-! ### Localization stability and local-global principles -/

section LocalGlobal

section LocalizationHelpers

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private lemma exists_C_algebraMap_mul_eq_map (W : Submonoid R) [IsLocalization W A] (G : A[X]) :
    ∃ w : W, ∃ g : R[X], Polynomial.C (algebraMap R A w) * G = g.map (algebraMap R A) := by
  obtain ⟨b, hb, hmap⟩ := IsLocalization.integerNormalization_spec W G
  refine ⟨⟨b, hb⟩, IsLocalization.integerNormalization W G, ?_⟩
  rw [hmap, ← IsScalarTower.algebraMap_smul A b G, Polynomial.smul_eq_C_mul]

private lemma contentIdeal_C_mul_of_isUnit {u : A} (hu : IsUnit u) (P : A[X]) :
    (Polynomial.C u * P).contentIdeal = P.contentIdeal := by
  rw [Polynomial.contentIdeal_C_mul, Ideal.span_singleton_eq_top.mpr hu, Ideal.top_mul]

end LocalizationHelpers

/-- **Localization stability for Gaussian polynomials**: if `A` is a localization of a commutative
ring `R` at a multiplicative submonoid `W` and `f : R[X]` is Gaussian over `R`, then
`f.map (algebraMap R A)` is Gaussian over `A`. -/
theorem Polynomial.IsGaussian.map_algebraMap_of_isLocalization {R : Type*} [CommRing R]
    (W : Submonoid R) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization W A] {f : R[X]}
    (hf : f.IsGaussian) : (f.map (algebraMap R A)).IsGaussian := fun G ↦ by
  obtain ⟨w, g, hwg⟩ := exists_C_algebraMap_mul_eq_map W G
  have hu : IsUnit (algebraMap R A w) := IsLocalization.map_units A w
  have hcG : (g.map (algebraMap R A)).contentIdeal = G.contentIdeal := by
    rw [← hwg, contentIdeal_C_mul_of_isUnit hu]
  have hmul : Polynomial.C (algebraMap R A w) * (f.map (algebraMap R A) * G) =
      (f * g).map (algebraMap R A) := by
    rw [Polynomial.map_mul, ← hwg, mul_left_comm]
  calc
    (f.map (algebraMap R A) * G).contentIdeal
      = ((f * g).map (algebraMap R A)).contentIdeal := by
        rw [← hmul, contentIdeal_C_mul_of_isUnit hu]
    _ = Ideal.map (algebraMap R A) (f * g).contentIdeal :=
        (f * g).contentIdeal_map_eq_map_contentIdeal (algebraMap R A)
    _ = Ideal.map (algebraMap R A) f.contentIdeal * Ideal.map (algebraMap R A) g.contentIdeal := by
        rw [hf.contentIdeal_mul, Ideal.map_mul]
    _ = (f.map (algebraMap R A)).contentIdeal * G.contentIdeal := by
        rw [← f.contentIdeal_map_eq_map_contentIdeal, ← g.contentIdeal_map_eq_map_contentIdeal,
          hcG]

/-- **Localization stability for Gaussian rings**: every localization `A` of a Gaussian commutative
ring `R` at a multiplicative submonoid `W` is Gaussian. -/
theorem Ring.IsGaussian.of_isLocalization {R : Type*} [CommRing R] [Ring.IsGaussian R]
    (W : Submonoid R) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization W A] :
    Ring.IsGaussian A where
  isGaussian_polynomial F := fun G ↦ by
    obtain ⟨w, f, hwf⟩ := exists_C_algebraMap_mul_eq_map W F
    have hu : IsUnit (algebraMap R A w) := IsLocalization.map_units A w
    have hfA : (f.map (algebraMap R A)).IsGaussian :=
      (Polynomial.isGaussian_of_isGaussian f).map_algebraMap_of_isLocalization W A
    have hFG : Polynomial.C (algebraMap R A w) * (F * G) = f.map (algebraMap R A) * G := by
      rw [← mul_assoc, hwf]
    calc
      (F * G).contentIdeal
        = (f.map (algebraMap R A) * G).contentIdeal := by
          rw [← hFG, contentIdeal_C_mul_of_isUnit hu]
      _ = (f.map (algebraMap R A)).contentIdeal * G.contentIdeal := hfA.contentIdeal_mul G
      _ = F.contentIdeal * G.contentIdeal := by
          rw [← hwf, contentIdeal_C_mul_of_isUnit hu]

namespace Localization

/-- The canonical localization `Localization W` of a Gaussian commutative ring `R` at a submonoid
`W` is Gaussian. -/
instance instIsGaussian {R : Type*} [CommRing R] [Ring.IsGaussian R]
    (W : Submonoid R) : Ring.IsGaussian (Localization W) :=
  Ring.IsGaussian.of_isLocalization W (Localization W)

namespace AtPrime

/-- The localization `Localization.AtPrime P` of a Gaussian commutative ring `R` at any prime ideal
`P` is Gaussian. -/
instance instIsGaussian {R : Type*} [CommRing R] [Ring.IsGaussian R]
    (P : Ideal R) [P.IsPrime] : Ring.IsGaussian (Localization.AtPrime P) :=
  Ring.IsGaussian.of_isLocalization P.primeCompl (Localization.AtPrime P)

end AtPrime

end Localization

section SpectrumCriteria

variable {R : Type*} [CommRing R]

/-- **Maximal local-global principle for Gaussian polynomials**: `f : R[X]` is Gaussian over a
commutative ring `R` if and only if `f.map (algebraMap R (Localization.AtPrime M))` is Gaussian
over `Localization.AtPrime M` for every maximal ideal `M` of `R`. -/
theorem Polynomial.isGaussian_iff_forall_isMaximal {f : R[X]} :
    f.IsGaussian ↔
      ∀ (M : Ideal R) [M.IsMaximal],
        (f.map (algebraMap R (Localization.AtPrime M))).IsGaussian := by
  refine ⟨fun hf M _ ↦ hf.map_algebraMap_of_isLocalization M.primeCompl (Localization.AtPrime M),
    fun hloc g ↦ Ideal.eq_of_localization_maximal fun M hM ↦ ?_⟩
  let ι := algebraMap R (Localization.AtPrime M)
  calc
    Ideal.map ι (f * g).contentIdeal
      = ((f * g).map ι).contentIdeal := ((f * g).contentIdeal_map_eq_map_contentIdeal ι).symm
    _ = (f.map ι * g.map ι).contentIdeal := by rw [Polynomial.map_mul]
    _ = (f.map ι).contentIdeal * (g.map ι).contentIdeal := (hloc M).contentIdeal_mul (g.map ι)
    _ = Ideal.map ι (f.contentIdeal * g.contentIdeal) := by
        rw [f.contentIdeal_map_eq_map_contentIdeal, g.contentIdeal_map_eq_map_contentIdeal,
          Ideal.map_mul]

/-- **Prime local-global principle for Gaussian polynomials**: `f : R[X]` is Gaussian over a
commutative ring `R` if and only if `f.map (algebraMap R (Localization.AtPrime P))` is Gaussian
over `Localization.AtPrime P` for every prime ideal `P` of `R`. -/
theorem Polynomial.isGaussian_iff_forall_isPrime {f : R[X]} :
    f.IsGaussian ↔
      ∀ (P : Ideal R) [P.IsPrime],
        (f.map (algebraMap R (Localization.AtPrime P))).IsGaussian :=
  ⟨fun hf P _ ↦ hf.map_algebraMap_of_isLocalization P.primeCompl (Localization.AtPrime P),
    fun h ↦ Polynomial.isGaussian_iff_forall_isMaximal.mpr fun M hM ↦
      have : M.IsPrime := hM.isPrime
      h M⟩

/-- **Maximal local-global principle for Gaussian rings**: a commutative ring `R` is Gaussian if
and only if `Localization.AtPrime M` is Gaussian for every maximal ideal `M` of `R`. -/
theorem Ring.isGaussian_iff_forall_isMaximal :
    Ring.IsGaussian R ↔
      ∀ (M : Ideal R) [M.IsMaximal], Ring.IsGaussian (Localization.AtPrime M) :=
  ⟨fun _ M hM ↦
    have : M.IsPrime := hM.isPrime
    inferInstance,
    fun h ↦ ⟨fun f ↦ Polynomial.isGaussian_iff_forall_isMaximal.mpr fun M _ ↦
      (h M).isGaussian_polynomial (f.map (algebraMap R (Localization.AtPrime M)))⟩⟩

/-- **Prime local-global principle for Gaussian rings**: a commutative ring `R` is Gaussian if and
only if `Localization.AtPrime P` is Gaussian for every prime ideal `P` of `R`. -/
theorem Ring.isGaussian_iff_forall_isPrime :
    Ring.IsGaussian R ↔
      ∀ (P : Ideal R) [P.IsPrime], Ring.IsGaussian (Localization.AtPrime P) :=
  ⟨fun _ _ _ ↦ inferInstance,
    fun h ↦ Ring.isGaussian_iff_forall_isMaximal.mpr fun M hM ↦
      have : M.IsPrime := hM.isPrime
      h M⟩

end SpectrumCriteria

end LocalGlobal

/-! ### Tsang's theorem for pre-valuation and arithmetical rings -/

section TsangPreValuation

section QuadraticIdentities

variable {R : Type*} [CommRing R]

/-- **Quadratic ideal identity** over a Gaussian commutative ring `R`: for all `a, b : R`,
`(a, b) ^ 2 = (a ^ 2, b ^ 2)`. -/
theorem Ring.IsGaussian.span_pair_sq [Ring.IsGaussian R] (a b : R) :
    Ideal.span ({a, b} : Set R) ^ 2 = Ideal.span {a ^ 2, b ^ 2} := by
  let f : R[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
  let g : R[X] := Polynomial.C a - Polynomial.C b * Polynomial.X
  have hmul : (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
    (Polynomial.isGaussian_of_isGaussian f).contentIdeal_mul g
  calc
    Ideal.span ({a, b} : Set R) ^ 2
      = f.contentIdeal * g.contentIdeal := by
        dsimp only [f, g]
        rw [sq, Polynomial.contentIdeal_C_add_C_mul_X, Polynomial.contentIdeal_C_sub_C_mul_X]
    _ = (f * g).contentIdeal := hmul.symm
    _ = Ideal.span {a ^ 2, b ^ 2} :=
        Polynomial.contentIdeal_C_add_C_mul_X_mul_C_sub_C_mul_X a b

/-- Over a Gaussian commutative ring `R`, `a * b ∈ Ideal.span {a ^ 2, b ^ 2}` for all `a, b : R`. -/
theorem Ring.IsGaussian.mul_mem_span_pair_sq [Ring.IsGaussian R] (a b : R) :
    a * b ∈ Ideal.span ({a ^ 2, b ^ 2} : Set R) := by
  rw [← Ring.IsGaussian.span_pair_sq a b, sq]
  exact Submodule.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

/-- Over a Gaussian commutative ring `R`, if `a * b = 0`, then `(a, b) ^ 2 = (a ^ 2 + b ^ 2)`. -/
theorem Ring.IsGaussian.span_pair_sq_of_mul_eq_zero [Ring.IsGaussian R] {a b : R}
    (hab : a * b = 0) :
    Ideal.span ({a, b} : Set R) ^ 2 = Ideal.span {a ^ 2 + b ^ 2} := by
  let f : R[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
  let g : R[X] := Polynomial.C b + Polynomial.C a * Polynomial.X
  have hmul : (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
    (Polynomial.isGaussian_of_isGaussian f).contentIdeal_mul g
  have hprod : f * g = Polynomial.monomial 1 (a ^ 2 + b ^ 2) := by
    dsimp only [f, g]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
    calc
      (Polynomial.C a + Polynomial.C b * Polynomial.X) *
          (Polynomial.C b + Polynomial.C a * Polynomial.X)
        = Polynomial.C (a * b) + Polynomial.C (a ^ 2 + b ^ 2) * Polynomial.X +
            Polynomial.C (a * b) * Polynomial.X ^ 2 := by
          simp only [map_add, map_mul, map_pow]; ring
      _ = Polynomial.C (a ^ 2 + b ^ 2) * Polynomial.X := by simp [hab]
  have hspan_comm : Ideal.span ({b, a} : Set R) = Ideal.span {a, b} := by
    rw [Set.pair_comm]
  calc
    Ideal.span ({a, b} : Set R) ^ 2
      = f.contentIdeal * g.contentIdeal := by
        dsimp only [f, g]
        rw [sq, Polynomial.contentIdeal_C_add_C_mul_X, Polynomial.contentIdeal_C_add_C_mul_X,
          hspan_comm]
    _ = (f * g).contentIdeal := hmul.symm
    _ = Ideal.span {a ^ 2 + b ^ 2} := by
        rw [hprod, Polynomial.contentIdeal_monomial]

end QuadraticIdentities

section PreValuation

variable {R : Type*} [CommRing R]

/-- **Primitive polynomial factorization over a pre-valuation ring**: over any commutative ring `R`
with total divisibility (`PreValuationRing R`), every polynomial `f : R[X]` (including `0`, and
without nontriviality assumptions on `R`) factors as `f = C a * f₁` with `f.contentIdeal = (a)` and
`f₁.contentIdeal = ⊤`. -/
theorem PreValuationRing.exists_eq_C_mul_and_contentIdeal_eq_top [PreValuationRing R] (f : R[X]) :
    ∃ (a : R) (f₁ : R[X]),
      f = Polynomial.C a * f₁ ∧ f.contentIdeal = Ideal.span {a} ∧ f₁.contentIdeal = ⊤ := by
  classical
  let s : Finset ℕ := Finset.range (f.natDegree + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨k, hks, hdiv⟩ := TauCeti.PreValuationRing.exists_mem_forall_dvd hs (fun i ↦ f.coeff i)
  let a : R := f.coeff k
  have hdvd_all : ∀ i : ℕ, a ∣ f.coeff i := fun i ↦
    if hi : i ∈ s then hdiv i hi
    else by
      have hlt : f.natDegree < i := by simp only [s, Finset.mem_range, not_lt] at hi; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      exact dvd_zero a
  let u : ℕ → R := fun i ↦ if i = k then 1 else (hdvd_all i).choose
  have hau : ∀ i : ℕ, a * u i = f.coeff i := fun i ↦ by
    dsimp only [u]
    split_ifs with hik
    · rw [hik, mul_one]
    · exact (hdvd_all i).choose_spec.symm
  let f₁ : R[X] := ∑ i ∈ s, Polynomial.monomial i (u i)
  have hcoeff_f₁ (n : ℕ) : f₁.coeff n = if n ∈ s then u n else 0 := by
    simp only [f₁, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq']
  have hf_eq : f = Polynomial.C a * f₁ := by
    ext n
    rw [Polynomial.coeff_C_mul, hcoeff_f₁]
    by_cases hn : n ∈ s
    · simp only [hn, ↓reduceIte, hau n]
    · have hlt : f.natDegree < n := by simp only [s, Finset.mem_range, not_lt] at hn; omega
      simp only [hn, ↓reduceIte, mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  have hf₁_top : f₁.contentIdeal = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hk1 : f₁.coeff k = 1 := by simp [hcoeff_f₁, hks, u]
    exact hk1 ▸ f₁.coeff_mem_contentIdeal k
  have hf_span : f.contentIdeal = Ideal.span {a} := by
    rw [hf_eq, Polynomial.contentIdeal_C_mul, hf₁_top, Ideal.mul_top]
  exact ⟨a, f₁, hf_eq, hf_span, hf₁_top⟩

namespace Ring

/-- **Tsang's theorem for pre-valuation rings**: every commutative ring `R` with total divisibility
(`PreValuationRing R`) is Gaussian. -/
instance (priority := 100) instIsGaussianOfPreValuationRing [PreValuationRing R] :
    Ring.IsGaussian R where
  isGaussian_polynomial f := by
    obtain ⟨a, f₁, rfl, -, hf₁_top⟩ := PreValuationRing.exists_eq_C_mul_and_contentIdeal_eq_top f
    exact (Polynomial.isGaussian_of_contentIdeal_eq_top hf₁_top).C_mul a

end Ring

/-- **Arithmetical rings are Gaussian**: if `Localization.AtPrime M` is a `PreValuationRing` for
every maximal ideal `M` of a commutative ring `R`, then `R` is Gaussian. -/
theorem Ring.isGaussian_of_forall_isMaximal_preValuationRing
    (h : ∀ (M : Ideal R) [M.IsMaximal], PreValuationRing (Localization.AtPrime M)) :
    Ring.IsGaussian R :=
  Ring.isGaussian_iff_forall_isMaximal.mpr fun M _ ↦
    have : PreValuationRing (Localization.AtPrime M) := h M
    inferInstance

end PreValuation

end TsangPreValuation

/-! ### Tsang–Gilmer–Bazzoni–Glaz domain and reduced characterizations and witnesses -/

section DomainAndReduced

section PruferBridge

namespace IsPruferDomain

/-- Every Prüfer domain is a Gaussian ring: every nonzero finitely generated ideal is invertible in
the fraction field, and the zero polynomial is Gaussian unconditionally. -/
instance (priority := 100) toIsGaussian {R : Type*} [CommRing R] [IsDomain R]
    [IsPruferDomain R] : Ring.IsGaussian R where
  isGaussian_polynomial f := by
    by_cases hf0 : f = 0
    · subst hf0
      exact Polynomial.isGaussian_zero
    · have hne : f.contentIdeal ≠ ⊥ := mt f.contentIdeal_eq_bot_iff.mp hf0
      exact Polynomial.isGaussian_of_isUnit_coeIdeal
        (IsPruferDomain.isUnit_coeIdeal (K := FractionRing R) f.contentIdeal_FG hne)

end IsPruferDomain

/-- In a local Gaussian integral domain, divisibility is total, so the ring is a valuation
domain. -/
private theorem valuationRing_of_isLocalRing_of_isGaussian_domain {R : Type*} [CommRing R]
    [IsDomain R] [IsLocalRing R] [Ring.IsGaussian R] : ValuationRing R := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun a b ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha; exact Or.inr (dvd_zero b)
  by_cases hb : b = 0
  · subst hb; exact Or.inl (dvd_zero a)
  obtain ⟨r, s, hrs_eq⟩ := Ideal.mem_span_pair.mp (Ring.IsGaussian.mul_mem_span_pair_sq a b)
  have hrs : r * a ^ 2 + s * b ^ 2 = a * b := by linear_combination hrs_eq
  let f : R[X] := Polynomial.C (-(r * a)) + Polynomial.C b * Polynomial.X
  let g : R[X] := Polynomial.C (-(s * b)) + Polynomial.C a * Polynomial.X
  let q : R[X] := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (r * s)
  have hq_monic : q.Monic := by
    dsimp only [q]
    rw [sub_add_eq_add_sub, add_sub_assoc]
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hfg : f * g = Polynomial.C (a * b) * q := by
    dsimp only [f, g, q]
    have hlin : (Polynomial.C (-(r * a)) + Polynomial.C b * Polynomial.X) *
        (Polynomial.C (-(s * b)) + Polynomial.C a * Polynomial.X) =
        Polynomial.C (a * b) * Polynomial.X ^ 2 -
          Polynomial.C (r * a ^ 2 + s * b ^ 2) * Polynomial.X +
          Polynomial.C (a * b * (r * s)) := by
      simp only [map_neg, map_add, map_mul, map_pow]; ring
    rw [hlin, hrs]
    simp only [map_mul]; ring
  have hcf : f.contentIdeal = Ideal.span {b, r * a} := by
    dsimp only [f]
    rw [Polynomial.contentIdeal_C_add_C_mul_X, Ideal.span_insert_neg, Ideal.span_pair_comm]
  have hcg : g.contentIdeal = Ideal.span {a, s * b} := by
    dsimp only [g]
    rw [Polynomial.contentIdeal_C_add_C_mul_X, Ideal.span_insert_neg, Ideal.span_pair_comm]
  have hcfg : (f * g).contentIdeal = Ideal.span {a * b} := by
    rw [hfg, Polynomial.contentIdeal_C_mul, hq_monic.contentIdeal_eq_top, Ideal.mul_top]
  have hmul_ideal : Ideal.span ({b, r * a} : Set R) * Ideal.span {a, s * b} =
      Ideal.span {a * b} := by
    rw [← hcf, ← hcg, ← (Polynomial.isGaussian_of_isGaussian f).contentIdeal_mul g, hcfg]
  have hra_mem : r * a * a ∈ Ideal.span ({a * b} : Set R) := by
    rw [← hmul_ideal]
    exact Submodule.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have hsb_mem : b * (s * b) ∈ Ideal.span ({a * b} : Set R) := by
    rw [← hmul_ideal]
    exact Submodule.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  obtain ⟨u, hu_eq⟩ := Ideal.mem_span_singleton.mp hra_mem
  obtain ⟨v, hv_eq⟩ := Ideal.mem_span_singleton.mp hsb_mem
  have hu : r * a = b * u := mul_right_cancel₀ ha (by linear_combination hu_eq)
  have hv : s * b = a * v := mul_left_cancel₀ hb (by linear_combination hv_eq)
  have huv_ab : (u + v) * (a * b) = 1 * (a * b) := by
    calc
      (u + v) * (a * b) = (b * u) * a + (a * v) * b := by ring
      _ = (r * a) * a + (s * b) * b := by rw [← hu, ← hv]
      _ = r * a ^ 2 + s * b ^ 2 := by ring
      _ = 1 * (a * b) := by rw [hrs, one_mul]
  have huv : u + v = 1 := mul_right_cancel₀ (mul_ne_zero ha hb) huv_ab
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one huv with hu_unit | hv_unit
  · left
    obtain ⟨w, hw⟩ := hu_unit
    refine ⟨r * ↑w⁻¹, ?_⟩
    calc
      b = b * (u * ↑w⁻¹) := by rw [← hw, Units.mul_inv, mul_one]
      _ = (b * u) * ↑w⁻¹ := (mul_assoc _ _ _).symm
      _ = (r * a) * ↑w⁻¹ := by rw [← hu]
      _ = a * (r * ↑w⁻¹) := by ring
  · right
    obtain ⟨w, hw⟩ := hv_unit
    refine ⟨s * ↑w⁻¹, ?_⟩
    calc
      a = a * (v * ↑w⁻¹) := by rw [← hw, Units.mul_inv, mul_one]
      _ = (a * v) * ↑w⁻¹ := (mul_assoc _ _ _).symm
      _ = (s * b) * ↑w⁻¹ := by rw [← hv]
      _ = b * (s * ↑w⁻¹) := by ring

/-- **Gauss–Tsang–Gilmer theorem**: an integral domain `R` is a Gaussian ring if and only if `R` is
a Prüfer domain (`IsPruferDomain R`). -/
theorem Ring.isGaussian_iff_isPruferDomain {R : Type*} [CommRing R] [IsDomain R] :
    Ring.IsGaussian R ↔ IsPruferDomain R := by
  refine ⟨fun _ ↦
    PaperLib.IsPruferDomain.iff_forall_isMaximal_valuationRing.mpr fun M hM ↦ ?_,
    fun _ ↦ inferInstance⟩
  have : M.IsPrime := hM.isPrime
  exact valuationRing_of_isLocalRing_of_isGaussian_domain

end PruferBridge

section LocalReduced

/-- **Bazzoni–Glaz local reduced domain theorem**: every reduced local Gaussian commutative ring is
an integral domain. -/
theorem Ring.IsGaussian.isDomain_of_isLocalRing_of_isReduced {R : Type*} [CommRing R]
    [IsLocalRing R] [IsReduced R] [Ring.IsGaussian R] : IsDomain R := by
  have : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
    have ha_mem : a ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
    have ha2 : a ^ 2 ∈ Ideal.span ({a ^ 2 + b ^ 2} : Set R) := by
      rw [← Ring.IsGaussian.span_pair_sq_of_mul_eq_zero hab, sq, sq]
      exact Submodule.mul_mem_mul ha_mem ha_mem
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha2
    have ha2b2 : a ^ 2 * b ^ 2 = 0 := by
      calc a ^ 2 * b ^ 2 = (a * b) ^ 2 := (mul_pow a b 2).symm
        _ = 0 := by rw [hab, zero_pow two_ne_zero]
    have hsum : u + (1 - u) = 1 := add_sub_cancel u 1
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu_unit | h1u_unit
    · right
      have hub4 : u * b ^ 4 = 0 := by
        calc
          u * b ^ 4 = (a ^ 2 + b ^ 2) * u * b ^ 2 - u * (a ^ 2 * b ^ 2) := by ring
          _ = a ^ 2 * b ^ 2 - u * 0 := by rw [← hu, ha2b2]
          _ = 0 := by rw [ha2b2, mul_zero, sub_zero]
      exact IsNilpotent.eq_zero ⟨4, hu_unit.mul_right_eq_zero.mp hub4⟩
    · left
      have h1ua4 : (1 - u) * a ^ 4 = 0 := by
        calc
          (1 - u) * a ^ 4 = (a ^ 2 - (a ^ 2 + b ^ 2) * u) * a ^ 2 + u * (a ^ 2 * b ^ 2) := by ring
          _ = 0 * a ^ 2 + u * 0 := by rw [← hu, sub_self, ha2b2]
          _ = 0 := by simp
      exact IsNilpotent.eq_zero ⟨4, h1u_unit.mul_right_eq_zero.mp h1ua4⟩⟩
  exact NoZeroDivisors.to_isDomain R

/-- A local integral domain `R` is a Gaussian ring if and only if `R` is a valuation domain
(`ValuationRing R`). -/
theorem Ring.isGaussian_iff_valuationRing {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] :
    Ring.IsGaussian R ↔ ValuationRing R := by
  rw [Ring.isGaussian_iff_isPruferDomain, valuationRing_iff_isPruferDomain_and_isLocalRing]
  exact ⟨fun h ↦ ⟨h, ‹_›⟩, fun h ↦ h.1⟩

/-- **Characterization of reduced local Gaussian rings**: a reduced local commutative ring `R` is
Gaussian if and only if `R` is an integral domain and a pre-valuation ring (i.e., a valuation
domain). -/
theorem Ring.isGaussian_iff_isDomain_and_preValuationRing {R : Type*} [CommRing R] [IsLocalRing R]
    [IsReduced R] :
    Ring.IsGaussian R ↔ IsDomain R ∧ PreValuationRing R := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have hdom : IsDomain R := Ring.IsGaussian.isDomain_of_isLocalRing_of_isReduced
  have hval : ValuationRing R := (Ring.isGaussian_iff_valuationRing (R := R)).mp h
  exact ⟨hdom, hval.toPreValuationRing⟩

end LocalReduced

/-- **Bazzoni–Glaz characterization of reduced Gaussian rings**: for a reduced commutative ring
`R`, the following three conditions are equivalent:
1. `Ring.IsGaussian R`;
2. for every prime ideal `P` of `R`, `Localization.AtPrime P` is an integral domain and a
   `PreValuationRing` (equivalently, a valuation domain);
3. for every maximal ideal `M` of `R`, `Localization.AtPrime M` is an integral domain and a
   `PreValuationRing` (equivalently, a valuation domain). -/
theorem Ring.isGaussian_reduced_tfae (R : Type*) [CommRing R] [IsReduced R] :
    List.TFAE
      [Ring.IsGaussian R,
       ∀ (P : Ideal R) [P.IsPrime],
         IsDomain (Localization.AtPrime P) ∧ PreValuationRing (Localization.AtPrime P),
       ∀ (M : Ideal R) [M.IsMaximal],
         IsDomain (Localization.AtPrime M) ∧ PreValuationRing (Localization.AtPrime M)] := by
  tfae_have 1 ↔ 2 := by
    rw [Ring.isGaussian_iff_forall_isPrime]
    refine forall₂_congr fun P _ ↦ ?_
    exact Ring.isGaussian_iff_isDomain_and_preValuationRing
  tfae_have 2 → 3 := fun h M hM ↦ by
    have : M.IsPrime := hM.isPrime
    exact h M
  tfae_have 3 → 1 := fun h ↦
    Ring.isGaussian_of_forall_isMaximal_preValuationRing fun M _ ↦ (h M).2
  tfae_finish

/-! ### Separation witnesses -/

section SeparationWitnesses

namespace Int

/-- The ring of integers `ℤ` is a Gaussian ring. -/
instance instIsGaussian : Ring.IsGaussian ℤ :=
  inferInstance

end Int

/-- `ZMod 4` is a non-reduced Gaussian commutative ring: divisibility in `ℤ / 4ℤ` is total
(`1 ∣ 2 ∣ 0`), yet `(2 : ZMod 4) ≠ 0` satisfies `2 ^ 2 = 0`. -/
theorem ZMod.isGaussian_four_and_not_isReduced :
    Ring.IsGaussian (ZMod 4) ∧ ¬ IsReduced (ZMod 4) := by
  have hpre : PreValuationRing (ZMod 4) :=
    ⟨fun a b ↦ by
      have ha : a.val < 4 := ZMod.val_lt a
      have hb : b.val < 4 := ZMod.val_lt b
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
      interval_cases a.val <;> interval_cases b.val <;> first
        | exact ⟨0, .inl (by decide)⟩ | exact ⟨0, .inr (by decide)⟩ | exact ⟨1, .inl (by decide)⟩
        | exact ⟨2, .inl (by decide)⟩ | exact ⟨2, .inr (by decide)⟩ | exact ⟨3, .inl (by decide)⟩⟩
  refine ⟨Ring.instIsGaussianOfPreValuationRing, fun hred ↦ ?_⟩
  have hzero : (2 : ZMod 4) = 0 := hred.eq_zero (2 : ZMod 4) ⟨2, by decide⟩
  revert hzero
  decide

/-- The polynomial ring `ℤ[X]` is a factorial integrally closed domain that is not Gaussian. -/
theorem Polynomial.not_isGaussian_int : ¬ Ring.IsGaussian ℤ[X] := by
  rw [Ring.isGaussian_iff_isPruferDomain]
  exact Polynomial.not_isPruferDomain_int

/-- The cuspidal subalgebra `ℚ[X ^ 2, X ^ 3]` (`Polynomial.cuspSubalgebra`) is an integral domain
that is not Gaussian, witnessed both by failure of integral closure and by strict content inclusion
for `cuspPolyPlus` and `cuspPolyMinus`. -/
theorem Polynomial.not_isGaussian_cuspSubalgebra :
    ¬ Ring.IsGaussian Polynomial.cuspSubalgebra := by
  intro hG
  exact (Polynomial.contentIdeal_cuspPolyPlus_mul_cuspPolyMinus_lt).ne
    ((Polynomial.isGaussian_of_isGaussian Polynomial.cuspPolyPlus).contentIdeal_mul
      Polynomial.cuspPolyMinus)

end SeparationWitnesses

end DomainAndReduced
