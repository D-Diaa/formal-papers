/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.MvPolynomial.Content
public import PaperLib.RingTheory.Polynomial.Gaussian

/-!
# Multivariate Gaussian Polynomials, Kronecker Reduction, and Local-Global Permanence

Let $R$ be a commutative semiring and $\sigma$ an arbitrary variable index set. For
$h \in R[X_\sigma]$, let $c(h) \subseteq R$ denote its content ideal (`MvPolynomial.contentIdeal`),
spanned by the coefficients of $h$. One always has the submultiplicative inclusion
$c(f g) \subseteq c(f)\,c(g)$. A multivariate polynomial $f \in R[X_\sigma]$ is *Gaussian*
(`PaperLib.MvPolynomial.IsGaussian f`) if $c(f g) = c(f)\,c(g)$ for every $g \in R[X_\sigma]$.

Building directly on multivariate content-ideal calculus and Coquand's Dedekind–Mertens theorem
(`PaperLib.Algebra.MvPolynomial.Content`), univariate Gaussian polynomial and Gaussian semiring
theory (`PaperLib.RingTheory.Polynomial.Gaussian`), and Kronecker's weight-separating
substitution (`PaperLib.RingTheory.MvPolynomial.Kronecker`), this module develops:

1. **Multivariate Gaussian polynomials and submonoid structure**: `PaperLib.MvPolynomial.IsGaussian`
   (`isGaussian_iff`, `IsGaussian.contentIdeal_mul`, `IsGaussian.contentIdeal_mul_right`,
   `isGaussian_iff_mul_contentIdeal_le`), Gaussianity of `0`, `1`, constants `C r`, variables
   `X i`, variable powers `X i ^ n`, scalar powers `C r * X i ^ n`, and monomials `monomial m r`,
   closure under scalar and monomial multiplication, products, finite products, and powers, and the
   bundled submonoid `PaperLib.MvPolynomial.gaussianSubmonoid`.
2. **Dedekind–Mertens cancellation criteria and homomorphic/reindexing permanence**: over a
   commutative ring, polynomials with ideal-left-cancellative content, unit content
   (`f.contentIdeal = ⊤`), or invertible fractional content ideal are Gaussian
   (`isGaussian_of_mul_left_cancel`, `isGaussian_of_contentIdeal_eq_top`,
   `isGaussian_of_isUnit_coeIdeal`); over commutative semirings, surjective homomorphisms,
   quotients, and ring equivalences preserve Gaussianity (`IsGaussian.map_of_surjective`,
   `IsGaussian.map_mk_quotient`, `isGaussian_map_ringEquiv_iff`), injective variable renamings
   reflect Gaussianity (`IsGaussian.of_rename_injective`), and bijective `renameEquiv` equivalences
   preserve and reflect Gaussianity (`isGaussian_renameEquiv_iff`).
3. **Kronecker reduction, localization permanence, local-global principles, and Gaussian ring /
   Prüfer bridges**: univariate reflection along `Polynomial.aeval (X i)`
   (`PaperLib.Polynomial.isGaussian_of_mvPolynomial_aeval_X`), Kronecker lifting of
   `Ring.IsGaussian R` to all `f : MvPolynomial σ R`
   (`PaperLib.MvPolynomial.isGaussian_of_isGaussian`), the converse equivalence under `[Nonempty σ]`
   (`PaperLib.Ring.isGaussian_iff_forall_mvPolynomial_isGaussian`) and its Prüfer domain
   characterization (`PaperLib.isPruferDomain_iff_forall_mvPolynomial_isGaussian`), localization
   permanence at arbitrary multiplicative submonoids
   (`PaperLib.MvPolynomial.IsGaussian.map_algebraMap_of_isLocalization`), and prime/maximal stalk
   local-global equivalences (`PaperLib.MvPolynomial.isGaussian_iff_forall_isPrime`,
   `PaperLib.MvPolynomial.isGaussian_iff_forall_isMaximal`,
   `PaperLib.MvPolynomial.isGaussian_local_tfae`).
4. **Concrete positive and negative witnesses**: over the unique factorization domain `ℤ[X]`, the
   bivariate polynomial `X 0 + 1` in `MvPolynomial (Fin 2) ℤ[X]` has unit content and is
   Gaussian, whereas `C Polynomial.X * X 0 + C 2 * X 1` fails to be Gaussian (witnessed against
   `C Polynomial.X * X 0 - C 2 * X 1`), establishing both `∃ f, f.IsGaussian` and
   `∃ f, ¬ f.IsGaussian` on a nontrivial carrier.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MvPolynomial.IsGaussian`: predicate that `f : MvPolynomial σ R` satisfies
  `(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for every `g : MvPolynomial σ R`.
* `PaperLib.MvPolynomial.gaussianSubmonoid`: the multiplicative submonoid of Gaussian
  multivariate polynomials in `MvPolynomial σ R`.

## Main results

* `PaperLib.MvPolynomial.isGaussian_iff`, `PaperLib.MvPolynomial.IsGaussian.contentIdeal_mul`,
  `PaperLib.MvPolynomial.IsGaussian.contentIdeal_mul_right`,
  `PaperLib.MvPolynomial.isGaussian_iff_mul_contentIdeal_le`:
  characterizations and content-multiplicativity API for multivariate Gaussian polynomials.
* `PaperLib.MvPolynomial.isGaussian_monomial`, `PaperLib.MvPolynomial.isGaussian_C`,
  `PaperLib.MvPolynomial.isGaussian_zero`, `PaperLib.MvPolynomial.isGaussian_one`,
  `PaperLib.MvPolynomial.isGaussian_C_mul_X_pow`, `PaperLib.MvPolynomial.isGaussian_C_mul_X`,
  `PaperLib.MvPolynomial.isGaussian_X_pow`, `PaperLib.MvPolynomial.isGaussian_X`,
  `PaperLib.MvPolynomial.IsGaussian.mul`, `PaperLib.MvPolynomial.IsGaussian.C_mul`,
  `PaperLib.MvPolynomial.IsGaussian.smul`, `PaperLib.MvPolynomial.IsGaussian.monomial_mul`,
  `PaperLib.MvPolynomial.IsGaussian.X_mul`, `PaperLib.MvPolynomial.IsGaussian.mul_X`,
  `PaperLib.MvPolynomial.IsGaussian.pow`, `PaperLib.MvPolynomial.isGaussian_prod`,
  `PaperLib.MvPolynomial.gaussianSubmonoid_def`,
  `PaperLib.MvPolynomial.mem_gaussianSubmonoid_iff`:
  monomial Gaussianity and multiplicative submonoid closure.
* `PaperLib.MvPolynomial.IsGaussian.neg`, `PaperLib.MvPolynomial.isGaussian_neg_iff`,
  `PaperLib.MvPolynomial.isGaussian_of_mul_left_cancel`,
  `PaperLib.MvPolynomial.isGaussian_of_contentIdeal_eq_top`,
  `PaperLib.MvPolynomial.isGaussian_of_isUnit_coeIdeal`,
  `PaperLib.MvPolynomial.IsGaussian.map_of_surjective`,
  `PaperLib.MvPolynomial.IsGaussian.map_mk_quotient`,
  `PaperLib.MvPolynomial.isGaussian_map_ringEquiv_iff`,
  `PaperLib.MvPolynomial.isGaussian_mapEquiv_iff`,
  `PaperLib.MvPolynomial.IsGaussian.of_rename_injective`,
  `PaperLib.MvPolynomial.isGaussian_rename_equiv_iff`,
  `PaperLib.MvPolynomial.isGaussian_renameEquiv_iff`:
  Dedekind–Mertens cancellation criteria, surjective/quotient/ring-equivalence permanence, and
  injective/bijective variable renaming invariance.
* `PaperLib.Polynomial.isGaussian_of_mvPolynomial_toMvPolynomial`,
  `PaperLib.Polynomial.isGaussian_of_mvPolynomial_aeval_X`,
  `PaperLib.MvPolynomial.isGaussian_of_isEmpty`, `PaperLib.MvPolynomial.isGaussian_of_isGaussian`,
  `PaperLib.Ring.isGaussian_of_forall_mvPolynomial_isGaussian`,
  `PaperLib.Ring.isGaussian_iff_forall_mvPolynomial_isGaussian`,
  `PaperLib.isPruferDomain_iff_forall_mvPolynomial_isGaussian`:
  univariate reflection, Kronecker lifting from Gaussian semirings, and Gaussian/Prüfer
  characterizations when `σ` is nonempty.
* `PaperLib.MvPolynomial.IsGaussian.map_algebraMap_of_isLocalization`,
  `PaperLib.MvPolynomial.isGaussian_iff_forall_isMaximal`,
  `PaperLib.MvPolynomial.isGaussian_iff_forall_isPrime`,
  `PaperLib.MvPolynomial.isGaussian_local_tfae`:
  localization permanence and prime/maximal local-global principles.
* `PaperLib.MvPolynomial.contentIdeal_X_zero_add_one`,
  `PaperLib.MvPolynomial.isGaussian_X_zero_add_one`,
  `PaperLib.MvPolynomial.isGaussian_X_zero_add_one_int_poly`,
  `PaperLib.MvPolynomial.not_isGaussian_C_X_mul_X_zero_add_C_two_mul_X_one`,
  `PaperLib.MvPolynomial.exists_isGaussian_fin_two_int_poly`,
  `PaperLib.MvPolynomial.exists_not_isGaussian_fin_two_int_poly`:
  nontrivial positive and negative bivariate Gaussian witnesses over `ℤ[X]`.

## References

* R. W. Gilmer, *Some Applications of the Hilfssatz von Dedekind-Mertens*, Mathematica
  Scandinavica **20** (1967), 240--244, doi:10.7146/math.scand.a-10833.
* R. W. Gilmer, *Multiplicative Ideal Theory*, Queen's Papers in Pure and Applied
  Mathematics 12, Queen's University, 1968.
* [N. Bourbaki, *Commutative Algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, ISBN 3-540-19371-5.

## Tags

multivariate polynomial, Gaussian polynomial, content ideal, Dedekind--Mertens,
Kronecker substitution, Prüfer domain, local-global
-/

public section

open scoped Polynomial nonZeroDivisors

namespace PaperLib

open _root_.MvPolynomial

/-! ### Definition and submonoid closure of multivariate Gaussian polynomials -/

namespace MvPolynomial

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `f : MvPolynomial σ R` over a commutative semiring `R` is *Gaussian*
if `(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for every `g : MvPolynomial σ R`. -/
def IsGaussian (f : MvPolynomial σ R) : Prop :=
  ∀ g : MvPolynomial σ R, (f * g).contentIdeal = f.contentIdeal * g.contentIdeal

/-- Characterization of `PaperLib.MvPolynomial.IsGaussian`: `f` is Gaussian iff
`(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for every `g : MvPolynomial σ R`. -/
theorem isGaussian_iff {f : MvPolynomial σ R} :
    IsGaussian f ↔
      ∀ g : MvPolynomial σ R, (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
  Iff.rfl

/-- Left content-ideal multiplicativity for a Gaussian multivariate polynomial `f`. -/
theorem IsGaussian.contentIdeal_mul {f : MvPolynomial σ R} (hf : IsGaussian f)
    (g : MvPolynomial σ R) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
  hf g

/-- Right content-ideal multiplicativity for a Gaussian multivariate polynomial `g`. -/
theorem IsGaussian.contentIdeal_mul_right (f : MvPolynomial σ R) {g : MvPolynomial σ R}
    (hg : IsGaussian g) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  rw [mul_comm f g, hg.contentIdeal_mul, mul_comm]

/-- Because `(f * g).contentIdeal ≤ f.contentIdeal * g.contentIdeal` holds unconditionally,
`f : MvPolynomial σ R` is Gaussian if and only if
`f.contentIdeal * g.contentIdeal ≤ (f * g).contentIdeal` for every `g : MvPolynomial σ R`. -/
theorem isGaussian_iff_mul_contentIdeal_le {f : MvPolynomial σ R} :
    IsGaussian f ↔
      ∀ g : MvPolynomial σ R, f.contentIdeal * g.contentIdeal ≤ (f * g).contentIdeal :=
  ⟨fun hf g ↦ (hf.contentIdeal_mul g).ge,
    fun h g ↦ le_antisymm (contentIdeal_mul_le f g) (h g)⟩

/-- Every monomial `monomial m r` in `MvPolynomial σ R` over a commutative semiring is Gaussian. -/
@[simp]
theorem isGaussian_monomial (m : σ →₀ ℕ) (r : R) :
    IsGaussian (monomial m r : MvPolynomial σ R) := fun g ↦ by
  rw [contentIdeal_monomial_mul, contentIdeal_monomial]

/-- Every scalar constant `C r` in `MvPolynomial σ R` over a commutative semiring is Gaussian. -/
@[simp]
theorem isGaussian_C (r : R) : IsGaussian (C r : MvPolynomial σ R) := by
  rw [C_apply]
  exact isGaussian_monomial 0 r

/-- The zero polynomial in `MvPolynomial σ R` over a commutative semiring is Gaussian. -/
@[simp]
theorem isGaussian_zero : IsGaussian (0 : MvPolynomial σ R) := by
  simpa only [map_zero] using isGaussian_C (σ := σ) (0 : R)

/-- The constant polynomial `1` in `MvPolynomial σ R` over a commutative semiring is Gaussian. -/
@[simp]
theorem isGaussian_one : IsGaussian (1 : MvPolynomial σ R) := by
  simpa only [map_one] using isGaussian_C (σ := σ) (1 : R)

/-- Every single-variable scalar power `C r * X i ^ n` in `MvPolynomial σ R` is Gaussian. -/
theorem isGaussian_C_mul_X_pow (r : R) (i : σ) (n : ℕ) :
    IsGaussian (C r * X i ^ n : MvPolynomial σ R) := by
  rw [C_mul_X_pow_eq_monomial]
  exact isGaussian_monomial (Finsupp.single i n) r

/-- Every single-variable scalar term `C r * X i` in `MvPolynomial σ R` is Gaussian. -/
theorem isGaussian_C_mul_X (r : R) (i : σ) :
    IsGaussian (C r * X i : MvPolynomial σ R) := by
  simpa only [pow_one] using isGaussian_C_mul_X_pow r i 1

/-- Every variable power `X i ^ n` in `MvPolynomial σ R` over a commutative semiring is Gaussian. -/
@[simp]
theorem isGaussian_X_pow (i : σ) (n : ℕ) : IsGaussian (X i ^ n : MvPolynomial σ R) := by
  simpa only [map_one, one_mul] using isGaussian_C_mul_X_pow (1 : R) i n

/-- Every indeterminate `X i` in `MvPolynomial σ R` over a commutative semiring is Gaussian. -/
@[simp]
theorem isGaussian_X (i : σ) : IsGaussian (X i : MvPolynomial σ R) := by
  simpa only [pow_one] using isGaussian_X_pow (R := R) i 1

/-- The product of two Gaussian polynomials in `MvPolynomial σ R` is Gaussian. -/
theorem IsGaussian.mul {f₁ f₂ : MvPolynomial σ R} (hf₁ : IsGaussian f₁) (hf₂ : IsGaussian f₂) :
    IsGaussian (f₁ * f₂) := fun g ↦ by
  rw [mul_assoc, hf₁.contentIdeal_mul, hf₂.contentIdeal_mul, ← mul_assoc, ← hf₁.contentIdeal_mul]

/-- Left multiplication by `C r` preserves Gaussian multivariate polynomials. -/
theorem IsGaussian.C_mul {f : MvPolynomial σ R} (hf : IsGaussian f) (r : R) :
    IsGaussian (C r * f) :=
  (isGaussian_C r).mul hf

/-- Scalar multiplication by `r : R` preserves Gaussian multivariate polynomials. -/
theorem IsGaussian.smul {f : MvPolynomial σ R} (hf : IsGaussian f) (r : R) :
    IsGaussian (r • f) := by
  rw [smul_eq_C_mul]
  exact hf.C_mul r

/-- Left multiplication by `monomial m r` preserves Gaussian multivariate polynomials. -/
theorem IsGaussian.monomial_mul {f : MvPolynomial σ R} (hf : IsGaussian f) (m : σ →₀ ℕ) (r : R) :
    IsGaussian (monomial m r * f) :=
  (isGaussian_monomial m r).mul hf

/-- Left multiplication by `X i` preserves Gaussian multivariate polynomials. -/
theorem IsGaussian.X_mul {f : MvPolynomial σ R} (hf : IsGaussian f) (i : σ) :
    IsGaussian (X i * f) :=
  (isGaussian_X i).mul hf

/-- Right multiplication by `X i` preserves Gaussian multivariate polynomials. -/
theorem IsGaussian.mul_X {f : MvPolynomial σ R} (hf : IsGaussian f) (i : σ) :
    IsGaussian (f * X i) :=
  hf.mul (isGaussian_X i)

/-- Every natural-number power `f ^ n` of a Gaussian multivariate polynomial `f` is Gaussian. -/
theorem IsGaussian.pow {f : MvPolynomial σ R} (hf : IsGaussian f) :
    ∀ n : ℕ, IsGaussian (f ^ n)
  | 0 => by simpa only [pow_zero] using isGaussian_one (σ := σ) (R := R)
  | n + 1 => by
    rw [pow_succ]
    exact (hf.pow n).mul hf

/-- Any finite product of Gaussian multivariate polynomials is Gaussian. -/
theorem isGaussian_prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ R}
    (hf : ∀ i ∈ s, IsGaussian (f i)) :
    IsGaussian (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using isGaussian_one (σ := σ) (R := R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- When the variable index type `σ` is empty, every polynomial in `MvPolynomial σ R` is a scalar
constant and is therefore Gaussian. -/
theorem isGaussian_of_isEmpty [IsEmpty σ] (f : MvPolynomial σ R) : IsGaussian f := by
  rw [eq_C_of_isEmpty f]
  exact isGaussian_C (f.coeff 0)

end CommSemiring

section GaussianSubmonoid

variable (σ R : Type*) [CommSemiring R]

/-- The multiplicative submonoid of Gaussian polynomials in `MvPolynomial σ R` over a commutative
semiring `R`. -/
def gaussianSubmonoid : Submonoid (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | IsGaussian f}
  one_mem' := isGaussian_one
  mul_mem' hf hg := hf.mul hg

/-- Carrier characterization of `PaperLib.MvPolynomial.gaussianSubmonoid`. -/
theorem gaussianSubmonoid_def :
    (gaussianSubmonoid σ R : Set (MvPolynomial σ R)) = {f : MvPolynomial σ R | IsGaussian f} := by
  rfl

variable {σ R} in
/-- Membership characterization of `PaperLib.MvPolynomial.gaussianSubmonoid`:
`f ∈ gaussianSubmonoid σ R ↔ IsGaussian f`. -/
@[simp, grind =]
theorem mem_gaussianSubmonoid_iff {f : MvPolynomial σ R} :
    f ∈ gaussianSubmonoid σ R ↔ IsGaussian f :=
  Iff.rfl

end GaussianSubmonoid

/-! ### Dedekind–Mertens cancellation criteria and homomorphic/reindexing permanence -/

section DedekindMertensCriteria

variable {σ R : Type*} [CommRing R]

/-- Negating a Gaussian multivariate polynomial over a commutative ring preserves Gaussianity. -/
theorem IsGaussian.neg {f : MvPolynomial σ R} (hf : IsGaussian f) : IsGaussian (-f) := fun g ↦ by
  rw [neg_mul, contentIdeal_neg, contentIdeal_neg, hf.contentIdeal_mul]

/-- Over a commutative ring `R`, `-f` is Gaussian if and only if `f` is Gaussian. -/
@[simp, grind =]
theorem isGaussian_neg_iff {f : MvPolynomial σ R} : IsGaussian (-f) ↔ IsGaussian f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, IsGaussian.neg⟩

/-- **Multivariate Dedekind–Mertens cancellation criterion**: over a commutative ring `R`, if left
multiplication by `f.contentIdeal` cancels on ideals of `R`, then `f : MvPolynomial σ R` is
Gaussian. -/
theorem isGaussian_of_mul_left_cancel {f : MvPolynomial σ R}
    (hc : ∀ ⦃I J : Ideal R⦄, f.contentIdeal * I = f.contentIdeal * J → I = J) :
    IsGaussian f := fun g ↦
  contentIdeal_mul_of_cancel (f := f) (g := g) fun I J h ↦ hc (I := I) (J := J) h

/-- Over a commutative ring `R`, every polynomial `f : MvPolynomial σ R` with unit content ideal
(`f.contentIdeal = ⊤`) is Gaussian. -/
theorem isGaussian_of_contentIdeal_eq_top {f : MvPolynomial σ R} (hf : f.contentIdeal = ⊤) :
    IsGaussian f :=
  isGaussian_of_mul_left_cancel fun {I J} h ↦ by
    calc I = ⊤ * I := (Ideal.top_mul I).symm
      _ = ⊤ * J := by simpa only [hf] using h
      _ = J := Ideal.top_mul J

/-- **Fractional-ideal Gaussian criterion**: over a commutative ring `R` (in particular, over any
integral domain `R` with fraction field `K`), if `f.contentIdeal` is invertible as a fractional
ideal in a total ring of fractions `K` of `R`, then `f : MvPolynomial σ R` is Gaussian. -/
theorem isGaussian_of_isUnit_coeIdeal {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K]
    {f : MvPolynomial σ R} (hf : IsUnit (f.contentIdeal : FractionalIdeal R⁰ K)) :
    IsGaussian f :=
  isGaussian_of_mul_left_cancel fun {I J} h ↦
    Ideal.mul_left_cancel_of_isUnit_coeIdeal (J₁ := I) (J₂ := J) hf h

end DedekindMertensCriteria

section SurjectiveAndRename

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- **Surjective homomorphism permanence**: if `φ : R →+* S` is surjective and
`f : MvPolynomial σ R` is Gaussian, then `map φ f : MvPolynomial σ S` is Gaussian. -/
theorem IsGaussian.map_of_surjective {f : MvPolynomial σ R} (hf : IsGaussian f) (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsGaussian (map φ f) := fun G ↦ by
  obtain ⟨g, rfl⟩ := map_surjective φ hφ G
  rw [← (map φ).map_mul, contentIdeal_map, hf.contentIdeal_mul, Ideal.map_mul, ← contentIdeal_map,
    ← contentIdeal_map]

/-- Quotient permanence: reducing the coefficients of a Gaussian multivariate polynomial modulo an
ideal `I` of a commutative ring `R'` yields a Gaussian polynomial over `R' ⧸ I`. -/
theorem IsGaussian.map_mk_quotient {R' : Type*} [CommRing R'] {f : MvPolynomial σ R'}
    (hf : IsGaussian f) (I : Ideal R') :
    IsGaussian (map (Ideal.Quotient.mk I) f) :=
  hf.map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Semiring equivalences `e : R ≃+* S` preserve and reflect Gaussian multivariate polynomials. -/
@[simp]
theorem isGaussian_map_ringEquiv_iff (e : R ≃+* S) {f : MvPolynomial σ R} :
    IsGaussian (map (e : R →+* S) f) ↔ IsGaussian f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.map_of_surjective (e : R →+* S) e.surjective⟩
  have hsymm := hf.map_of_surjective (e.symm : S →+* R) e.symm.surjective
  have hcomp : (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R :=
    RingHom.ext e.symm_apply_apply
  rwa [map_map, hcomp, map_id] at hsymm

/-- `MvPolynomial.mapEquiv σ e` preserves and reflects Gaussian multivariate polynomials. -/
theorem isGaussian_mapEquiv_iff (e : R ≃+* S) {f : MvPolynomial σ R} :
    IsGaussian (mapEquiv σ e f) ↔ IsGaussian f :=
  isGaussian_map_ringEquiv_iff e

/-- **Injective variable renaming reflection**: if `e : σ → τ` is injective and
`rename e f : MvPolynomial τ R` is Gaussian, then `f : MvPolynomial σ R` is Gaussian. -/
theorem IsGaussian.of_rename_injective {e : σ → τ} (he : Function.Injective e)
    {f : MvPolynomial σ R} (hf : IsGaussian (rename e f)) : IsGaussian f := fun g ↦ by
  calc
    (f * g).contentIdeal
      = (rename e (f * g)).contentIdeal := (contentIdeal_rename_of_injective e he (f * g)).symm
    _ = (rename e f * rename e g).contentIdeal := by rw [map_mul]
    _ = (rename e f).contentIdeal * (rename e g).contentIdeal := hf.contentIdeal_mul (rename e g)
    _ = f.contentIdeal * g.contentIdeal := by
        rw [contentIdeal_rename_of_injective e he f, contentIdeal_rename_of_injective e he g]

/-- Bijective variable renamings `e : σ ≃ τ` preserve and reflect Gaussian multivariate
polynomials. -/
@[simp]
theorem isGaussian_rename_equiv_iff (e : σ ≃ τ) {f : MvPolynomial σ R} :
    IsGaussian (rename e f) ↔ IsGaussian f := by
  refine ⟨IsGaussian.of_rename_injective e.injective, fun hf ↦ ?_⟩
  refine IsGaussian.of_rename_injective e.symm.injective ?_
  rwa [rename_rename, e.symm_comp_self, rename_id_apply]

/-- `MvPolynomial.renameEquiv R e` preserves and reflects Gaussian multivariate polynomials. -/
theorem isGaussian_renameEquiv_iff (e : σ ≃ τ) {f : MvPolynomial σ R} :
    IsGaussian (renameEquiv R e f) ↔ IsGaussian f :=
  isGaussian_rename_equiv_iff e

end SurjectiveAndRename

end MvPolynomial

/-! ### Kronecker reduction, localization permanence, local-global principles, and Prüfer bridge -/

section KroneckerAndGaussianRings

/-- **Univariate reflection (`toMvPolynomial`)**: if `p.toMvPolynomial i : MvPolynomial σ R` is
Gaussian for some variable `i : σ`, then `p : R[X]` is Gaussian. -/
theorem Polynomial.isGaussian_of_mvPolynomial_toMvPolynomial {σ R : Type*} [CommSemiring R]
    (i : σ) {p : R[X]} (hp : MvPolynomial.IsGaussian (p.toMvPolynomial i)) : p.IsGaussian :=
  _root_.Polynomial.isGaussian_iff.mpr fun q ↦ by
    calc
      (p * q).contentIdeal
        = ((p * q).toMvPolynomial i).contentIdeal :=
            (_root_.MvPolynomial.contentIdeal_toMvPolynomial i (p * q)).symm
      _ = (p.toMvPolynomial i * q.toMvPolynomial i).contentIdeal := by rw [map_mul]
      _ = (p.toMvPolynomial i).contentIdeal * (q.toMvPolynomial i).contentIdeal :=
          hp.contentIdeal_mul (q.toMvPolynomial i)
      _ = p.contentIdeal * q.contentIdeal := by
          rw [_root_.MvPolynomial.contentIdeal_toMvPolynomial,
            _root_.MvPolynomial.contentIdeal_toMvPolynomial]

/-- **Univariate reflection (`aeval (X i)`)**: for any `i : σ` and `p : R[X]`, if
`Polynomial.aeval (MvPolynomial.X i) p` is Gaussian in `MvPolynomial σ R`, then `p` is Gaussian in
`R[X]`. -/
theorem Polynomial.isGaussian_of_mvPolynomial_aeval_X {σ R : Type*} [CommSemiring R] (i : σ)
    {p : R[X]}
    (hp : MvPolynomial.IsGaussian
      (_root_.Polynomial.aeval (_root_.MvPolynomial.X i : MvPolynomial σ R) p)) :
    p.IsGaussian :=
  Polynomial.isGaussian_of_mvPolynomial_toMvPolynomial i hp

/-- **Kronecker lift for Gaussian semirings**: over a Gaussian commutative semiring `R`
(`Ring.IsGaussian R`), every multivariate polynomial `f : MvPolynomial σ R` in any variable set
`σ` is Gaussian. -/
theorem MvPolynomial.isGaussian_of_isGaussian {σ R : Type*} [CommSemiring R]
    [_root_.Ring.IsGaussian R] (f : MvPolynomial σ R) : MvPolynomial.IsGaussian f := fun g ↦ by
  classical
  let T₀ : Finset (σ →₀ ℕ) := f.support ∪ g.support ∪ (f * g).support
  obtain ⟨w, hw⟩ := Finsupp.exists_injOn_weight T₀
  have hfT : (f.support : Set (σ →₀ ℕ)) ⊆ T₀ := fun m hm ↦
    Finset.mem_coe.mpr (by simp [T₀, Finset.mem_coe.mp hm])
  have hgT : (g.support : Set (σ →₀ ℕ)) ⊆ T₀ := fun m hm ↦
    Finset.mem_coe.mpr (by simp [T₀, Finset.mem_coe.mp hm])
  have hfgT : ((f * g).support : Set (σ →₀ ℕ)) ⊆ T₀ := fun m hm ↦
    Finset.mem_coe.mpr (by simp [T₀, Finset.mem_coe.mp hm])
  let κ : MvPolynomial σ R →ₐ[R] R[X] :=
    _root_.MvPolynomial.aeval fun i ↦ (_root_.Polynomial.X : R[X]) ^ w i
  calc
    (f * g).contentIdeal
      = (κ (f * g)).contentIdeal :=
          (_root_.MvPolynomial.contentIdeal_aeval_X_pow_eq hw hfgT).symm
    _ = (κ f * κ g).contentIdeal := by rw [map_mul]
    _ = (κ f).contentIdeal * (κ g).contentIdeal :=
        (_root_.Polynomial.isGaussian_of_isGaussian (κ f)).contentIdeal_mul (κ g)
    _ = f.contentIdeal * g.contentIdeal := by
        rw [_root_.MvPolynomial.contentIdeal_aeval_X_pow_eq hw hfT,
          _root_.MvPolynomial.contentIdeal_aeval_X_pow_eq hw hgT]

/-- When `σ` is nonempty, if every polynomial in `MvPolynomial σ R` is Gaussian, then `R` is a
Gaussian commutative semiring. -/
theorem Ring.isGaussian_of_forall_mvPolynomial_isGaussian {σ R : Type*} [CommSemiring R]
    [Nonempty σ] (h : ∀ f : MvPolynomial σ R, MvPolynomial.IsGaussian f) :
    _root_.Ring.IsGaussian R :=
  let ⟨i⟩ := ‹Nonempty σ›
  _root_.Ring.isGaussian_iff.mpr fun p ↦
    Polynomial.isGaussian_of_mvPolynomial_aeval_X i
      (h (_root_.Polynomial.aeval (_root_.MvPolynomial.X i) p))

/-- **Kronecker characterization of Gaussian semirings**: for any nonempty variable index type `σ`
and commutative semiring `R`, every polynomial in `MvPolynomial σ R` is Gaussian if and only if
`R` is a Gaussian semiring (`Ring.IsGaussian R`). -/
theorem Ring.isGaussian_iff_forall_mvPolynomial_isGaussian {σ R : Type*} [CommSemiring R]
    [Nonempty σ] :
    (∀ f : MvPolynomial σ R, MvPolynomial.IsGaussian f) ↔ _root_.Ring.IsGaussian R :=
  ⟨Ring.isGaussian_of_forall_mvPolynomial_isGaussian,
    fun _ ↦ MvPolynomial.isGaussian_of_isGaussian⟩

/-- **Multivariate Gauss–Tsang–Gilmer theorem**: over an integral domain `R` and any nonempty
variable index type `σ`, every polynomial in `MvPolynomial σ R` is Gaussian if and only if `R` is a
Prüfer domain (`IsPruferDomain R`). -/
theorem isPruferDomain_iff_forall_mvPolynomial_isGaussian {σ R : Type*} [CommRing R] [IsDomain R]
    [Nonempty σ] :
    (∀ f : MvPolynomial σ R, MvPolynomial.IsGaussian f) ↔ IsPruferDomain R :=
  Ring.isGaussian_iff_forall_mvPolynomial_isGaussian.trans _root_.Ring.isGaussian_iff_isPruferDomain

end KroneckerAndGaussianRings

section LocalGlobal

namespace MvPolynomial

section LocalizationHelpers

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private lemma exists_C_algebraMap_mul_eq_map (M : Submonoid R) [IsLocalization M S]
    (G : MvPolynomial σ S) :
    ∃ m : M, ∃ g : MvPolynomial σ R, C (algebraMap R S m) * G = map (algebraMap R S) g := by
  classical
  let s : Finset (σ →₀ ℕ) := G.support
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples M s fun d ↦ G.coeff d
  choose c hc using fun d (hd : d ∈ s) ↦ hm d hd
  let u : (σ →₀ ℕ) → R := fun d ↦ if hd : d ∈ s then c d hd else 0
  refine ⟨m, ∑ d ∈ s, monomial d (u d), ?_⟩
  ext d
  rw [coeff_C_mul, coeff_map, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hd
  · simp only [u, hd, ↓reduceDIte]
    simpa only [Algebra.smul_def] using (hc d hd).symm
  · rw [notMem_support_iff.mp hd, mul_zero, map_zero]

private lemma contentIdeal_C_mul_of_isUnit {u : S} (hu : IsUnit u) (P : MvPolynomial σ S) :
    (C u * P).contentIdeal = P.contentIdeal := by
  rw [contentIdeal_C_mul, Ideal.span_singleton_eq_top.mpr hu, Ideal.top_mul]

end LocalizationHelpers

/-- **Localization permanence for multivariate Gaussian polynomials**: if `S` is a localization of a
commutative ring `R` at a multiplicative submonoid `M` and `f : MvPolynomial σ R` is Gaussian, then
`map (algebraMap R S) f : MvPolynomial σ S` is Gaussian. -/
theorem IsGaussian.map_algebraMap_of_isLocalization {σ R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] {f : MvPolynomial σ R}
    (hf : IsGaussian f) : IsGaussian (map (algebraMap R S) f) := fun G ↦ by
  obtain ⟨m, g, hmg⟩ := exists_C_algebraMap_mul_eq_map M G
  have hu : IsUnit (algebraMap R S m) := IsLocalization.map_units S m
  have hcG : (map (algebraMap R S) g).contentIdeal = G.contentIdeal := by
    rw [← hmg, contentIdeal_C_mul_of_isUnit hu]
  have hmul : C (algebraMap R S m) * (map (algebraMap R S) f * G) =
      map (algebraMap R S) (f * g) := by
    rw [(map (algebraMap R S)).map_mul, ← hmg, mul_left_comm]
  calc
    (map (algebraMap R S) f * G).contentIdeal
      = (map (algebraMap R S) (f * g)).contentIdeal := by
        rw [← hmul, contentIdeal_C_mul_of_isUnit hu]
    _ = (f * g).contentIdeal.map (algebraMap R S) := contentIdeal_map (algebraMap R S) (f * g)
    _ = f.contentIdeal.map (algebraMap R S) * g.contentIdeal.map (algebraMap R S) := by
        rw [hf.contentIdeal_mul, Ideal.map_mul]
    _ = (map (algebraMap R S) f).contentIdeal * G.contentIdeal := by
        rw [← contentIdeal_map, ← contentIdeal_map, hcG]

section SpectrumCriteria

variable {σ R : Type*} [CommRing R]

/-- **Maximal local-global principle for multivariate Gaussian polynomials**: `f : MvPolynomial σ R`
over a commutative ring `R` is Gaussian if and only if
`map (algebraMap R (Localization.AtPrime M)) f` is Gaussian over `Localization.AtPrime M` for every
maximal ideal `M` of `R`. -/
theorem isGaussian_iff_forall_isMaximal {f : MvPolynomial σ R} :
    IsGaussian f ↔
      ∀ (M : Ideal R) [M.IsMaximal],
        IsGaussian (map (algebraMap R (Localization.AtPrime M)) f) := by
  refine ⟨fun hf M _ ↦ hf.map_algebraMap_of_isLocalization M.primeCompl (Localization.AtPrime M),
    fun hloc g ↦ Ideal.eq_of_localization_maximal fun M hM ↦ ?_⟩
  let ι := algebraMap R (Localization.AtPrime M)
  calc
    Ideal.map ι (f * g).contentIdeal
      = (map ι (f * g)).contentIdeal := (contentIdeal_map ι (f * g)).symm
    _ = (map ι f * map ι g).contentIdeal := by rw [(map ι).map_mul]
    _ = (map ι f).contentIdeal * (map ι g).contentIdeal := (hloc M).contentIdeal_mul (map ι g)
    _ = Ideal.map ι (f.contentIdeal * g.contentIdeal) := by
        rw [contentIdeal_map, contentIdeal_map, Ideal.map_mul]

/-- **Prime local-global principle for multivariate Gaussian polynomials**: `f : MvPolynomial σ R`
over a commutative ring `R` is Gaussian if and only if
`map (algebraMap R (Localization.AtPrime P)) f` is Gaussian over `Localization.AtPrime P` for every
prime ideal `P` of `R`. -/
theorem isGaussian_iff_forall_isPrime {f : MvPolynomial σ R} :
    IsGaussian f ↔
      ∀ (P : Ideal R) [P.IsPrime],
        IsGaussian (map (algebraMap R (Localization.AtPrime P)) f) :=
  ⟨fun hf P _ ↦ hf.map_algebraMap_of_isLocalization P.primeCompl (Localization.AtPrime P),
    fun h ↦ isGaussian_iff_forall_isMaximal.mpr fun M hM ↦
      have : M.IsPrime := hM.isPrime
      h M⟩

/-- **Three-way local-global characterization (`List.TFAE`)** for multivariate Gaussian polynomials
over a commutative ring `R`:
1. `f` is Gaussian in `MvPolynomial σ R`;
2. for every prime ideal `P` of `R`, `map (algebraMap R (Localization.AtPrime P)) f` is Gaussian;
3. for every maximal ideal `M` of `R`, `map (algebraMap R (Localization.AtPrime M)) f` is
   Gaussian. -/
theorem isGaussian_local_tfae (f : MvPolynomial σ R) :
    List.TFAE
      [IsGaussian f,
       ∀ (P : Ideal R) [P.IsPrime],
         IsGaussian (map (algebraMap R (Localization.AtPrime P)) f),
       ∀ (M : Ideal R) [M.IsMaximal],
         IsGaussian (map (algebraMap R (Localization.AtPrime M)) f)] := by
  tfae_have 1 ↔ 2 := isGaussian_iff_forall_isPrime
  tfae_have 1 ↔ 3 := isGaussian_iff_forall_isMaximal
  tfae_finish

end SpectrumCriteria

end MvPolynomial

end LocalGlobal

/-! ### Positive and negative multivariate Gaussian witnesses -/

section Witnesses

namespace MvPolynomial

/-- Over any commutative semiring `R`, the bivariate polynomial `X 0 + 1` in
`MvPolynomial (Fin 2) R` has unit content ideal `⊤`. -/
theorem contentIdeal_X_zero_add_one {R : Type*} [CommSemiring R] :
    (X 0 + 1 : MvPolynomial (Fin 2) R).contentIdeal = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hcoeff : (X 0 + 1 : MvPolynomial (Fin 2) R).coeff 0 = 1 := by simp
  exact hcoeff ▸ coeff_mem_contentIdeal (X 0 + 1 : MvPolynomial (Fin 2) R) 0

/-- Over any commutative ring `R`, `X 0 + 1 : MvPolynomial (Fin 2) R` is Gaussian. -/
theorem isGaussian_X_zero_add_one {R : Type*} [CommRing R] :
    IsGaussian (X 0 + 1 : MvPolynomial (Fin 2) R) :=
  isGaussian_of_contentIdeal_eq_top contentIdeal_X_zero_add_one

/-- Positive multivariate Gaussian witness over the unique factorization domain `ℤ[X]`:
`X 0 + 1 : MvPolynomial (Fin 2) ℤ[X]` is Gaussian. -/
theorem isGaussian_X_zero_add_one_int_poly :
    IsGaussian (X 0 + 1 : MvPolynomial (Fin 2) ℤ[X]) :=
  isGaussian_X_zero_add_one

/-- Negative multivariate Gaussian witness over the unique factorization domain `ℤ[X]`:
`C Polynomial.X * X 0 + C 2 * X 1 : MvPolynomial (Fin 2) ℤ[X]` is not Gaussian, witnessed by
multiplying with `C Polynomial.X * X 0 - C 2 * X 1`, where `2 * Polynomial.X` belongs to
`c(f) * c(g) = (Polynomial.X, 2) ^ 2` but not to `c(f * g) = (Polynomial.X ^ 2, 4)`. -/
theorem not_isGaussian_C_X_mul_X_zero_add_C_two_mul_X_one :
    ¬ IsGaussian (C (_root_.Polynomial.X : ℤ[X]) * X 0 + C (2 : ℤ[X]) * X 1 :
        MvPolynomial (Fin 2) ℤ[X]) := by
  intro hf
  let f : MvPolynomial (Fin 2) ℤ[X] := C _root_.Polynomial.X * X 0 + C 2 * X 1
  let g : MvPolynomial (Fin 2) ℤ[X] := C _root_.Polynomial.X * X 0 - C 2 * X 1
  have hmul_eq : (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := hf.contentIdeal_mul g
  have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have h0 := Finsupp.ext_iff.mp h 0
    simp at h0
  have hXf : (_root_.Polynomial.X : ℤ[X]) ∈ f.contentIdeal := by
    have hc : f.coeff (Finsupp.single 0 1) = _root_.Polynomial.X := by
      simp [f, coeff_X, hne01.symm]
    exact hc ▸ f.coeff_mem_contentIdeal (Finsupp.single 0 1)
  have h2g : (_root_.Polynomial.C (-2) : ℤ[X]) ∈ g.contentIdeal := by
    have hc : g.coeff (Finsupp.single 1 1) = _root_.Polynomial.C (-2) := by
      simp [g, coeff_X, hne01]
    exact hc ▸ g.coeff_mem_contentIdeal (Finsupp.single 1 1)
  have hmem_prod : (_root_.Polynomial.C (-2) : ℤ[X]) * _root_.Polynomial.X ∈
      f.contentIdeal * g.contentIdeal :=
    mul_comm (_root_.Polynomial.X : ℤ[X]) (_root_.Polynomial.C (-2)) ▸
      Submodule.mul_mem_mul hXf h2g
  rw [← hmul_eq] at hmem_prod
  have hfg_eq : f * g =
      monomial (Finsupp.single 0 2) (_root_.Polynomial.X ^ 2) -
        monomial (Finsupp.single 1 2) 4 := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    dsimp only [f, g]
    have h4 : (C (4 : ℤ[X]) : MvPolynomial (Fin 2) ℤ[X]) = C 2 ^ 2 := by
      rw [← C_pow]; norm_num
    rw [map_pow, h4]
    ring
  have hle : (f * g).contentIdeal ≤
      Ideal.span ({_root_.Polynomial.X ^ 2, (4 : ℤ[X])} : Set ℤ[X]) := by
    rw [hfg_eq]
    refine (contentIdeal_sub_le _ _).trans (sup_le ?_ ?_) <;>
      rw [contentIdeal_monomial, Ideal.span_le, Set.singleton_subset_iff] <;>
      exact Ideal.subset_span (by simp)
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hle hmem_prod)
  have hc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) huv
  have hu1 : (u * _root_.Polynomial.X ^ 2).coeff 1 = 0 := by
    simp [_root_.Polynomial.coeff_mul_X_pow']
  have hv1 : (v * (4 : ℤ[X])).coeff 1 = v.coeff 1 * 4 := by
    change (v * _root_.Polynomial.C 4).coeff 1 = v.coeff 1 * 4
    exact _root_.Polynomial.coeff_mul_C v 1 4
  have hrhs1 : ((_root_.Polynomial.C (-2) : ℤ[X]) * _root_.Polynomial.X).coeff 1 = -2 := by
    simp
  rw [_root_.Polynomial.coeff_add, hu1, hv1, zero_add, hrhs1] at hc1
  omega

/-- There exists a nonzero Gaussian polynomial in `MvPolynomial (Fin 2) ℤ[X]`. -/
theorem exists_isGaussian_fin_two_int_poly :
    ∃ f : MvPolynomial (Fin 2) ℤ[X], f ≠ 0 ∧ IsGaussian f := by
  refine ⟨X 0 + 1, fun h ↦ ?_, isGaussian_X_zero_add_one_int_poly⟩
  have hc := congr_arg (fun p : MvPolynomial (Fin 2) ℤ[X] ↦ p.coeff 0) h
  simp at hc

/-- There exists a polynomial in `MvPolynomial (Fin 2) ℤ[X]` that is not Gaussian. -/
theorem exists_not_isGaussian_fin_two_int_poly :
    ∃ f : MvPolynomial (Fin 2) ℤ[X], ¬ IsGaussian f :=
  ⟨C _root_.Polynomial.X * X 0 + C 2 * X 1,
    not_isGaussian_C_X_mul_X_zero_add_C_two_mul_X_one⟩

end MvPolynomial

end Witnesses

end PaperLib
