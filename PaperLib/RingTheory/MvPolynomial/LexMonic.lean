/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Submodule
import PaperLib.RingTheory.UnimodularRow.MonomialSubalgebra

/-!
# Leading-Coefficient Ideal Heights, Lexicographically Monic Polynomials, and Nagata Normalization

This module develops four reusable commutative-algebra pillars connecting univariate and
multivariate polynomial ideals, lexicographic monomial orders, ideal height, Krull dimension of
localizations, and Nagata-type variable shifts:

1. **Vaserstein–Suslin leading-coefficient height inequality**: for any ideal $I \le R[X]$ over a
   Noetherian commutative ring $R$, the ideal of leading coefficients
   $\mathrm{lc}(I) = \{a \in R \mid \exists f \in I,\; \mathrm{lc}(f) = a\}$ satisfies
   $\mathrm{ht}(I) \le \mathrm{ht}(\mathrm{lc}(I))$.
2. **Lexicographically monic polynomials and submonoids**: over any commutative semiring $R$, the
   polynomials $f \in R[X_0, \dots, X_{n - 1}]$ that are monic with respect to
   `MonomialOrder.lex` ($X_0 > X_1 > \dots > X_{n - 1}$) form a multiplicative submonoid of
   non-zero-divisors `MvPolynomial.lexMonicSubmonoid`, characterized recursively by the leading
   coefficient under `MvPolynomial.finSuccEquiv` and stable under high-power shifts in $X_0$.
3. **Height thresholds and Krull dimension of lex-monic localizations**: over a Noetherian
   commutative ring $C$ of Krull dimension at most $D$, every ideal $I \le C[X_0, \dots, X_{n - 1}]$
   of height at least $D + 1$ contains a lexicographically monic polynomial; consequently, the
   localization of $C[X_0, \dots, X_{n - 1}]$ at the multiplicative submonoid of lexicographically
   monic polynomials has Krull dimension at most $\dim C$ (sharpness over every field $K$).
4. **Last-variable equivalence and Nagata normalization**: the explicit $R$-algebra automorphism
   `MvPolynomial.nagataShiftEquiv` sending $X_j \mapsto X_j + X_n^{K^{n - j}}$ ($j < n$) and
   $X_n \mapsto X_n$ transforms every lexicographically monic polynomial $f \in R[X_0, \dots, X_n]$
   with coordinate exponents strictly below $K$ ($K \ge 2$) into a polynomial that is monic in the
   last variable $X_n$ under `MvPolynomial.finSuccEquivLast`.

All declarations in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Polynomial.leadingCoeffIdeal`: the ideal of leading coefficients of polynomials in $I \le R[X]$.
- `MvPolynomial.lexMonicSubmonoid`: the submonoid of lexicographically monic polynomials in
  `MvPolynomial (Fin n) R`.
- `MvPolynomial.finSuccEquivLast`: the $R$-algebra equivalence identifying
  `MvPolynomial (Fin (n + 1)) R` with univariate polynomials in the last variable $X_n$.
- `MvPolynomial.nagataShiftEquiv`: Nagata's exponential variable-shift $R$-algebra automorphism.

## Main results

- `Polynomial.height_le_height_leadingCoeffIdeal`: Vaserstein–Suslin inequality
  $\mathrm{ht}(I) \le \mathrm{ht}(\mathrm{lc}(I))$ over any Noetherian commutative ring.
- `MvPolynomial.lex_degree_eq_cons_finSuccEquiv`,
  `MvPolynomial.lex_leadingCoeff_eq_leadingCoeff_finSuccEquiv`,
  `MvPolynomial.lex_monic_iff_leadingCoeff_lex_monic`: recursive characterization under
  `MvPolynomial.finSuccEquiv`.
- `MvPolynomial.exists_lex_monic_add_X_zero_pow_mul`: stabilizing high $X_0$-power shifts.
- `MvPolynomial.exists_lex_monic_of_le_height`: every ideal of height $\ge \dim C + 1$ contains a
  lexicographically monic polynomial.
- `MvPolynomial.ringKrullDim_localization_lexMonic_le`,
  `MvPolynomial.ringKrullDim_localization_lexMonic_eq_zero`: localizing $C[X_0, \dots, X_{n - 1}]$
  at `MvPolynomial.lexMonicSubmonoid` has Krull dimension at most $\dim C$, attaining $0$ over
  every field.
- `MvPolynomial.monic_finSuccEquivLast_nagataShiftEquiv`,
  `MvPolynomial.exists_algEquiv_monic_finSuccEquivLast`: Nagata normalization into polynomials monic
  in the last variable $X_n$.

## References

- L. N. Vaserstein and A. A. Suslin, *Serre's problem on projective modules over polynomial rings,
  and algebraic K-theory*, Math. USSR Izv. **10** (1976), 937–1001, Lemma 10.4.
- A. A. Suslin, *On the structure of the special linear group over polynomial rings*, Math. USSR
  Izv. **11** (1977), 221–238, `doi:10.1070/im1977v011n02abeh001709`.
- M. Nagata, *Local Rings*, Interscience Tracts in Pure and Applied Mathematics **13**, Wiley,
  1962.
- H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1987, `doi:10.1017/cbo9781139171762`.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer, 1995, `doi:10.1007/978-1-4612-5350-1`.
- G. Kemper, *A Course in Commutative Algebra*, Graduate Texts in Mathematics **256**, Springer,
  2011, `doi:10.1007/978-3-642-03545-6`.
-/

public section

/-! ### 1. Vaserstein–Suslin Leading-Coefficient Ideal and Height Lemma -/

namespace Polynomial

section LeadingCoeffIdeal

variable {R : Type*} [CommSemiring R]

/-- The ideal of leading coefficients of all polynomials in an ideal $I \le R[X]$. -/
@[expose] def leadingCoeffIdeal (I : Ideal R[X]) : Ideal R where
  carrier := {a : R | ∃ f ∈ I, f.leadingCoeff = a}
  zero_mem' := ⟨0, I.zero_mem, Polynomial.leadingCoeff_zero⟩
  add_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    by_cases h0 : f.leadingCoeff + g.leadingCoeff = 0
    · exact ⟨0, I.zero_mem, by rw [Polynomial.leadingCoeff_zero, h0]⟩
    refine ⟨f * X ^ g.natDegree + g * X ^ f.natDegree,
      I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_right _ hg), ?_⟩
    have hcoeff : (f * X ^ g.natDegree + g * X ^ f.natDegree).coeff
        (f.natDegree + g.natDegree) = f.leadingCoeff + g.leadingCoeff := by
      rw [coeff_add, coeff_mul_X_pow, add_comm f.natDegree g.natDegree, coeff_mul_X_pow]
      rfl
    have hle : (f * X ^ g.natDegree + g * X ^ f.natDegree).natDegree ≤
        f.natDegree + g.natDegree := by
      have h1 : (f * X ^ g.natDegree).natDegree ≤ f.natDegree + g.natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_pow_le (R := R) g.natDegree) _)
      have h2 : (g * X ^ f.natDegree).natDegree ≤ g.natDegree + f.natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_pow_le (R := R) f.natDegree) _)
      exact (natDegree_add_le _ _).trans (max_le h1 (add_comm g.natDegree f.natDegree ▸ h2))
    have hge : f.natDegree + g.natDegree ≤
        (f * X ^ g.natDegree + g * X ^ f.natDegree).natDegree :=
      le_natDegree_of_ne_zero (hcoeff.symm ▸ h0)
    rw [leadingCoeff, le_antisymm hle hge, hcoeff]
  smul_mem' := by
    rintro r a ⟨f, hf, rfl⟩
    by_cases h0 : r * f.leadingCoeff = 0
    · exact ⟨0, I.zero_mem, by rw [Polynomial.leadingCoeff_zero, smul_eq_mul, h0]⟩
    refine ⟨C r * f, I.mul_mem_left (C r) hf, ?_⟩
    have hcoeff : (C r * f).coeff f.natDegree = r * f.leadingCoeff := by
      rw [coeff_C_mul, leadingCoeff]
    have hle : (C r * f).natDegree ≤ f.natDegree := natDegree_C_mul_le r f
    have hge : f.natDegree ≤ (C r * f).natDegree := le_natDegree_of_ne_zero (hcoeff.symm ▸ h0)
    rw [leadingCoeff, le_antisymm hle hge, hcoeff, smul_eq_mul]

/-- Carrier characterization of `Polynomial.leadingCoeffIdeal`. -/
lemma leadingCoeffIdeal_def (I : Ideal R[X]) :
    (leadingCoeffIdeal I : Set R) = {a : R | ∃ f ∈ I, f.leadingCoeff = a} :=
  rfl

/-- Membership characterization for `Polynomial.leadingCoeffIdeal`. -/
lemma mem_leadingCoeffIdeal {I : Ideal R[X]} {a : R} :
    a ∈ leadingCoeffIdeal I ↔ ∃ f ∈ I, f.leadingCoeff = a :=
  Iff.rfl

/-- The leading coefficient of any element of $I$ belongs to `Polynomial.leadingCoeffIdeal`. -/
lemma leadingCoeff_mem_leadingCoeffIdeal {I : Ideal R[X]} {f : R[X]} (hf : f ∈ I) :
    f.leadingCoeff ∈ leadingCoeffIdeal I :=
  ⟨f, hf, rfl⟩

/-- `Polynomial.leadingCoeffIdeal` is monotone with respect to ideal inclusion. -/
@[gcongr]
lemma leadingCoeffIdeal_mono {I J : Ideal R[X]} (h : I ≤ J) :
    leadingCoeffIdeal I ≤ leadingCoeffIdeal J := by
  rintro a ⟨f, hf, rfl⟩
  exact ⟨f, h hf, rfl⟩

/-- The leading-coefficient ideal of $I \le R[X]$ is $\top$ if and only if $I$ contains a monic
polynomial. -/
lemma leadingCoeffIdeal_eq_top_iff {I : Ideal R[X]} :
    leadingCoeffIdeal I = ⊤ ↔ ∃ f ∈ I, f.Monic := by
  rw [Ideal.eq_top_iff_one, mem_leadingCoeffIdeal]
  rfl

end LeadingCoeffIdeal

section LeadingCoeffHeight

private lemma height_le_height_map_isLocalization {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (I : Ideal A) :
    I.height ≤ (I.map (algebraMap A B)).height := by
  rw [(I.map (algebraMap A B)).height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have : Q.IsPrime := hQ.isPrime
  rw [← IsLocalization.height_under M Q]
  exact Ideal.height_mono (Ideal.le_comap_of_map_le hQ.le)

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- **Vaserstein–Suslin Leading-Coefficient Height Lemma**: over any Noetherian commutative ring
$R$, the height of an ideal $I \le R[X]$ is at most the height of its ideal of leading coefficients
`Polynomial.leadingCoeffIdeal`. -/
theorem height_le_height_leadingCoeffIdeal {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R[X]) : I.height ≤ (leadingCoeffIdeal I).height := by
  classical
  -- Step 1: Reduce to bounding `I.height ≤ P.height` for minimal primes `P` over `lc(I)`.
  rw [(leadingCoeffIdeal I).height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP ↦ ?_
  have hPprime : P.IsPrime := hP.isPrime
  have hIleP : leadingCoeffIdeal I ≤ P := hP.le
  by_cases hPtop : P.height = ⊤
  · rw [hPtop]
    exact le_top
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hPtop
  -- Step 2: Localize at `P`; assume for contradiction `ht(Iₚ) ≥ d + 1` to get a monic `g ∈ Iₚ`.
  let Rₚ := Localization.AtPrime P
  have : IsNoetherianRing Rₚ := IsLocalization.isNoetherianRing P.primeCompl Rₚ inferInstance
  have hntRₚ : Nontrivial Rₚ := IsLocalization.AtPrime.nontrivial Rₚ P
  have hdimRₚ : ringKrullDim Rₚ ≤ (d : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P Rₚ, ← hd]
    rfl
  let Iₚ : Ideal Rₚ[X] := I.map (algebraMap R[X] Rₚ[X])
  have hI_le_Iₚ : I.height ≤ Iₚ.height :=
    height_le_height_map_isLocalization (P.primeCompl.map Polynomial.C) I
  suffices hIₚ_le : Iₚ.height ≤ (d : ℕ∞) from hI_le_Iₚ.trans (hd ▸ hIₚ_le)
  by_contra hnot
  have hlt : (d : ℕ∞) < Iₚ.height := lt_of_not_ge hnot
  have hge : ((d + 1 : ℕ) : ℕ∞) ≤ Iₚ.height := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hlt
  obtain ⟨g, hgIₚ, hgmon⟩ :=
    Polynomial.exists_monic_of_ringKrullDim_le_of_le_height hdimRₚ hge
  -- Step 3: Clear denominators to represent `g * C(ι s)` as the image `f'` of `f ∈ I`.
  obtain ⟨⟨⟨f, hfI⟩, m⟩, hgm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (P.primeCompl.map Polynomial.C) Rₚ[X]).mp hgIₚ
  obtain ⟨s, hs, hms⟩ := m.2
  have halg : ∀ q : R[X], algebraMap R[X] Rₚ[X] q = q.map (algebraMap R Rₚ) := fun _ ↦ rfl
  have hf_map : g * C (algebraMap R Rₚ s) = f.map (algebraMap R Rₚ) := by
    have h1 : algebraMap R[X] Rₚ[X] (m : R[X]) = C (algebraMap R Rₚ s) := by
      rw [halg, ← hms, Polynomial.map_C]
    simpa only [h1, halg] using hgm
  set f' : Rₚ[X] := f.map (algebraMap R Rₚ) with hf'_def
  have hu : IsUnit (algebraMap R Rₚ s) := IsLocalization.map_units Rₚ ⟨s, hs⟩
  have hCs_coeff : f'.coeff g.natDegree = algebraMap R Rₚ s := by
    rw [← hf_map, mul_comm, coeff_C_mul, hgmon.coeff_natDegree, mul_one]
  have hCs_le : f'.natDegree ≤ g.natDegree := by
    rw [← hf_map, mul_comm]
    exact natDegree_C_mul_le _ g
  have hCs_ge : g.natDegree ≤ f'.natDegree :=
    le_natDegree_of_ne_zero (hCs_coeff.symm ▸ hu.ne_zero)
  have hf'_deg : f'.natDegree = g.natDegree := le_antisymm hCs_le hCs_ge
  have hf'_lc : f'.leadingCoeff = algebraMap R Rₚ s := by
    rw [leadingCoeff, hf'_deg, hCs_coeff]
  -- Step 4: Annihilate vanishing higher coefficients of `f` via `t ∈ Pᶜ` so `lc(t * f) ∈ P ∩ Pᶜ`.
  let S₀ : Finset ℕ := f.support.filter fun k ↦ algebraMap R Rₚ (f.coeff k) = 0
  have hkill : ∀ k ∈ S₀, ∃ t : P.primeCompl, (t : R) * f.coeff k = 0 := fun k hk ↦ by
    have hk0 : algebraMap R Rₚ (f.coeff k) = 0 := (Finset.mem_filter.mp hk).2
    rw [← map_zero (algebraMap R Rₚ)] at hk0
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl Rₚ).mp hk0
    exact ⟨t, by simpa using ht⟩
  choose tk htk using fun k : S₀ ↦ hkill k.1 k.2
  let t : P.primeCompl := ∏ k : S₀, tk k
  let f₁ : R[X] := C (t : R) * f
  have hf₁I : f₁ ∈ I := I.mul_mem_left (C (t : R)) hfI
  have hf₁_zero : ∀ k, f'.natDegree < k → f₁.coeff k = 0 := fun k hk ↦ by
    rw [coeff_C_mul]
    by_cases hksupp : k ∈ f.support
    · have hk_map : algebraMap R Rₚ (f.coeff k) = 0 := by
        have := coeff_eq_zero_of_natDegree_lt hk
        rwa [hf'_def, coeff_map] at this
      have hkS₀ : k ∈ S₀ := Finset.mem_filter.mpr ⟨hksupp, hk_map⟩
      have hdvd : (tk ⟨k, hkS₀⟩ : R) ∣ (t : R) := by
        have hmem : (⟨k, hkS₀⟩ : S₀) ∈ (Finset.univ : Finset S₀) := Finset.mem_univ _
        have hcoe : (t : R) = ∏ j : S₀, (tk j : R) := map_prod P.primeCompl.subtype _ _
        rw [hcoe]
        exact Finset.dvd_prod_of_mem (fun j : S₀ ↦ (tk j : R)) hmem
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, mul_assoc, mul_comm q, ← mul_assoc, htk ⟨k, hkS₀⟩, zero_mul]
    · rw [notMem_support_iff.mp hksupp, mul_zero]
  have hf₁_map_top : algebraMap R Rₚ (f₁.coeff f'.natDegree) = algebraMap R Rₚ ((t : R) * s) := by
    rw [coeff_C_mul, map_mul, map_mul]
    have hcoeff_f' : algebraMap R Rₚ (f.coeff f'.natDegree) = algebraMap R Rₚ s := by
      rw [← coeff_map, ← hf'_def, ← leadingCoeff, hf'_lc]
    rw [hcoeff_f']
  have hts_mem : (t : R) * s ∈ P.primeCompl := P.primeCompl.mul_mem t.2 hs
  have hts_unit : IsUnit (algebraMap R Rₚ ((t : R) * s)) :=
    IsLocalization.map_units Rₚ ⟨(t : R) * s, hts_mem⟩
  have hf₁_top_ne : f₁.coeff f'.natDegree ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hf₁_map_top
    exact hts_unit.ne_zero hf₁_map_top.symm
  have hf₁_deg : f₁.natDegree = f'.natDegree := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hf₁_top_ne)
    exact natDegree_le_iff_coeff_eq_zero.mpr hf₁_zero
  have hf₁_lc_eq : algebraMap R Rₚ f₁.leadingCoeff = algebraMap R Rₚ ((t : R) * s) := by
    rw [leadingCoeff, hf₁_deg, hf₁_map_top]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl Rₚ).mp hf₁_lc_eq
  have hmemP : (c : R) * f₁.leadingCoeff ∈ P :=
    P.mul_mem_left (c : R) (hIleP (leadingCoeff_mem_leadingCoeffIdeal hf₁I))
  have hnotP : (c : R) * ((t : R) * s) ∉ P := P.primeCompl.mul_mem c.2 hts_mem
  exact hnotP (hc ▸ hmemP)

end LeadingCoeffHeight

end Polynomial

/-! ### 2. Lexicographically Monic Submonoid and Recursive Characterization -/

namespace MvPolynomial

open scoped MonomialOrder nonZeroDivisors

section LexMonicSubmonoid

variable (R : Type*) [CommSemiring R]

/-- The multiplicative submonoid of lexicographically monic polynomials in `MvPolynomial (Fin n) R`
with respect to `MonomialOrder.lex` ($X_0 > X_1 > \dots > X_{n - 1}$). -/
@[expose] def lexMonicSubmonoid (n : ℕ) : Submonoid (MvPolynomial (Fin n) R) where
  carrier := {f | MonomialOrder.lex.Monic f}
  one_mem' := MonomialOrder.monic_one
  mul_mem' hf hg := hf.mul hg

/-- Carrier characterization of `MvPolynomial.lexMonicSubmonoid`. -/
lemma lexMonicSubmonoid_def (n : ℕ) :
    (lexMonicSubmonoid R n : Set (MvPolynomial (Fin n) R)) = {f | MonomialOrder.lex.Monic f} :=
  rfl

variable {R} in
/-- Membership characterization of `MvPolynomial.lexMonicSubmonoid`. -/
@[simp, grind =]
lemma mem_lexMonicSubmonoid {n : ℕ} {f : MvPolynomial (Fin n) R} :
    f ∈ lexMonicSubmonoid R n ↔ MonomialOrder.lex.Monic f :=
  Iff.rfl

/-- Every lexicographically monic polynomial in `MvPolynomial (Fin n) R` is a non-zero-divisor. -/
lemma lexMonicSubmonoid_le_nonZeroDivisors (n : ℕ) :
    lexMonicSubmonoid R n ≤ (MvPolynomial (Fin n) R)⁰ := fun f hf ↦ by
  apply MonomialOrder.mem_nonZeroDivisors_of_leadingCoeff_mem_nonZeroDivisors
    (m := MonomialOrder.lex)
  rw [hf.leadingCoeff_eq_one]
  exact Submonoid.one_mem _

end LexMonicSubmonoid

section LexMonicProperties

variable {R : Type*} [CommSemiring R]

private lemma lex_cons_lt_cons_iff {n : ℕ} {a b : ℕ} {u v : Fin n →₀ ℕ} :
    Finsupp.cons a u ≺[MonomialOrder.lex] Finsupp.cons b v ↔
      a < b ∨ (a = b ∧ u ≺[MonomialOrder.lex] v) := by
  rw [MonomialOrder.lex_lt_iff, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨i, hi, hlt⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i hi hlt
    · intro _ hlt0
      left
      simpa using hlt0
    · intro hij hltj
      right
      refine ⟨by simpa using hij 0 (Fin.succ_pos j), j, fun k hk ↦ ?_, by simpa using hltj⟩
      simpa using hij k.succ (Fin.succ_lt_succ_iff.mpr hk)
  · rintro (hab | ⟨rfl, j, hj, hlt⟩)
    · exact ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k), by simpa using hab⟩
    · refine ⟨j.succ, fun k hk ↦ ?_, by simpa using hlt⟩
      refine Fin.cases (by simp) (fun k' hk' ↦ ?_) k hk
      simpa using hj k' (Fin.succ_lt_succ_iff.mp hk')

private lemma lex_cons_le_cons_iff {n : ℕ} {a b : ℕ} {u v : Fin n →₀ ℕ} :
    Finsupp.cons a u ≼[MonomialOrder.lex] Finsupp.cons b v ↔
      a < b ∨ (a = b ∧ u ≼[MonomialOrder.lex] v) := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt, lex_cons_lt_cons_iff]
  constructor
  · rintro (heq | hlt | ⟨rfl, hlt⟩)
    · have hcons : Finsupp.cons a u = Finsupp.cons b v := MonomialOrder.lex.toSyn.injective heq
      have hab : a = b := by
        simpa using congrArg (fun x : Fin (n + 1) →₀ ℕ ↦ x 0) hcons
      have huv : u = v := by
        ext j
        simpa using congrArg (fun x : Fin (n + 1) →₀ ℕ ↦ x j.succ) hcons
      exact Or.inr ⟨hab, Or.inl (congrArg _ huv)⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, Or.inr hlt⟩
  · rintro (hlt | ⟨rfl, heq | hlt⟩)
    · exact Or.inr (Or.inl hlt)
    · left
      rw [MonomialOrder.lex.toSyn.injective heq]
    · exact Or.inr (Or.inr ⟨rfl, hlt⟩)

/-- The `MonomialOrder.lex` degree of $f \in R[X_0, \dots, X_n]$ decomposes as `Finsupp.cons` of the
univariate degree in $X_0$ and the `MonomialOrder.lex` degree of its leading coefficient in
$R[X_1, \dots, X_n]$ under `MvPolynomial.finSuccEquiv`. -/
theorem lex_degree_eq_cons_finSuccEquiv {n : ℕ} (f : MvPolynomial (Fin (n + 1)) R) :
    MonomialOrder.lex.degree f =
      Finsupp.cons (finSuccEquiv R n f).natDegree
        (MonomialOrder.lex.degree (finSuccEquiv R n f).leadingCoeff) := by
  by_cases hf : f = 0
  · subst hf
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  let p : Polynomial (MvPolynomial (Fin n) R) := finSuccEquiv R n f
  have hp : p ≠ 0 := by
    intro hp0
    exact hf ((finSuccEquiv R n).injective (by simpa [p] using hp0))
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  apply MonomialOrder.lex.toSyn.injective
  refine le_antisymm ?_ ?_
  · rw [MonomialOrder.degree_le_iff]
    intro d hd
    have hd0_supp : d 0 ∈ p.support := by
      rw [support_finSuccEquiv]
      exact Finset.mem_image_of_mem _ hd
    have hd0_le : d 0 ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp _ hd0_supp
    have hd_eq : d = Finsupp.cons (d 0) d.tail := (Finsupp.cons_tail d).symm
    rw [hd_eq, lex_cons_le_cons_iff]
    rcases lt_or_eq_of_le hd0_le with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, MonomialOrder.le_degree ?_⟩
      rw [Polynomial.leadingCoeff, mem_support_coeff_finSuccEquiv, ← heq, Finsupp.cons_tail]
      exact hd
  · refine MonomialOrder.le_degree ?_
    rw [← mem_support_coeff_finSuccEquiv, ← Polynomial.leadingCoeff]
    exact MonomialOrder.degree_mem_support hlc

/-- The `MonomialOrder.lex` leading coefficient of $f \in R[X_0, \dots, X_n]$ coincides with the
`MonomialOrder.lex` leading coefficient of `(MvPolynomial.finSuccEquiv R n f).leadingCoeff`. -/
theorem lex_leadingCoeff_eq_leadingCoeff_finSuccEquiv {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    MonomialOrder.lex.leadingCoeff f =
      MonomialOrder.lex.leadingCoeff (finSuccEquiv R n f).leadingCoeff := by
  rw [MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, lex_degree_eq_cons_finSuccEquiv,
    ← finSuccEquiv_coeff_coeff]
  rfl

/-- A multivariate polynomial $f \in R[X_0, \dots, X_n]$ is lexicographically monic if and only if
its univariate leading coefficient in $X_0$ under `MvPolynomial.finSuccEquiv` is lexicographically
monic in $R[X_1, \dots, X_n]$. -/
theorem lex_monic_iff_leadingCoeff_lex_monic {n : ℕ} (f : MvPolynomial (Fin (n + 1)) R) :
    MonomialOrder.lex.Monic f ↔ MonomialOrder.lex.Monic (finSuccEquiv R n f).leadingCoeff := by
  rw [MonomialOrder.Monic, MonomialOrder.Monic, lex_leadingCoeff_eq_leadingCoeff_finSuccEquiv]

/-- For $n > 0$ and any $g, h \in R[X_0, \dots, X_{n - 1}]$ with $h$ lexicographically monic,
there exists $K \in \mathbb{N}$ such that $g + X_0^K h$ is lexicographically monic. -/
theorem exists_lex_monic_add_X_zero_pow_mul {n : ℕ} (hn : 0 < n)
    (g h : MvPolynomial (Fin n) R) (hh : MonomialOrder.lex.Monic h) :
    ∃ K : ℕ, MonomialOrder.lex.Monic (g + X ⟨0, hn⟩ ^ K * h) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact ⟨0, MonomialOrder.monic_of_subsingleton _⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let K : ℕ := MonomialOrder.lex.degree g i₀ + 1
  refine ⟨K, ?_⟩
  have hXK_mon : MonomialOrder.lex.Monic (X i₀ ^ K : MvPolynomial (Fin n) R) :=
    MonomialOrder.monic_X.pow
  have hmul_mon : MonomialOrder.lex.Monic (X i₀ ^ K * h) := hXK_mon.mul hh
  have hXK_deg : MonomialOrder.lex.degree (X i₀ ^ K : MvPolynomial (Fin n) R) =
      Finsupp.single i₀ K := by
    have hpow_ne : (MonomialOrder.lex.leadingCoeff (X i₀ : MvPolynomial (Fin n) R)) ^ K ≠ 0 := by
      rw [MonomialOrder.leadingCoeff_X, one_pow]
      exact one_ne_zero
    rw [MonomialOrder.degree_pow_of_pow_leadingCoeff_ne_zero hpow_ne, MonomialOrder.degree_X,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  have hmul_deg : MonomialOrder.lex.degree (X i₀ ^ K * h) =
      Finsupp.single i₀ K + MonomialOrder.lex.degree h := by
    have hlc_ne : MonomialOrder.lex.leadingCoeff (X i₀ ^ K : MvPolynomial (Fin n) R) *
        MonomialOrder.lex.leadingCoeff h ≠ 0 := by
      rw [hXK_mon.leadingCoeff_eq_one, hh.leadingCoeff_eq_one, one_mul]
      exact one_ne_zero
    rw [MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero hlc_ne, hXK_deg]
  have hlt : MonomialOrder.lex.degree g ≺[MonomialOrder.lex]
      MonomialOrder.lex.degree (X i₀ ^ K * h) := by
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨i₀, fun j hj ↦ ?_, ?_⟩
    · exact absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero j.val)
    · simp only [ofLex_toLex, hmul_deg, Finsupp.add_apply, Finsupp.single_eq_same, K]
      omega
  rw [add_comm]
  exact hmul_mon.add_of_lt hlt

/-- Extending an ideal $I \le R[X_0, \dots, X_{n - 1}]$ to the localization at
`MvPolynomial.lexMonicSubmonoid` yields $\top$ if and only if $I$ contains a lexicographically monic
polynomial. -/
theorem map_eq_top_localization_lexMonic_iff {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R)) :
    I.map (algebraMap _ (Localization (lexMonicSubmonoid R n))) = ⊤ ↔
      ∃ f ∈ I, MonomialOrder.lex.Monic f := by
  rw [← not_iff_not, ← ne_eq,
    IsLocalization.map_algebraMap_ne_top_iff_disjoint (lexMonicSubmonoid R n), Set.disjoint_left]
  constructor
  · rintro h ⟨f, hfI, hfS⟩
    exact h hfS hfI
  · intro h f hfS hfI
    exact h ⟨f, hfI, hfS⟩

end LexMonicProperties

/-! ### 3. Height Thresholds and Localization Krull-Dimension Bounds -/

section HeightAndLocalization

/-- **Multivariate Lex-Monic Height Theorem**: over a Noetherian commutative ring $C$ with
$\mathrm{ringKrullDim}\,C \le D$, every ideal $I \le C[X_0, \dots, X_{n - 1}]$ of height at least
$D + 1$ contains a lexicographically monic polynomial. -/
theorem exists_lex_monic_of_le_height {C : Type*} [CommRing C] [IsNoetherianRing C]
    {n D : ℕ} (hdim : ringKrullDim C ≤ (D : WithBot ℕ∞))
    {I : Ideal (MvPolynomial (Fin n) C)} (hI : ((D + 1 : ℕ) : ℕ∞) ≤ I.height) :
    ∃ f ∈ I, MonomialOrder.lex.Monic f := by
  induction n with
  | zero =>
    have hItop : I = ⊤ := by
      by_contra hne
      have hdim0 : ringKrullDim (MvPolynomial (Fin 0) C) ≤ (D : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_of_ringEquiv (isEmptyRingEquiv C (Fin 0))]
        exact hdim
      have hle : ((D + 1 : ℕ) : WithBot ℕ∞) ≤ (D : WithBot ℕ∞) :=
        (WithBot.coe_le_coe.mpr hI).trans ((Ideal.height_le_ringKrullDim_of_ne_top hne).trans hdim0)
      norm_cast at hle
      omega
    exact ⟨1, hItop.symm ▸ Submodule.mem_top, MonomialOrder.monic_one⟩
  | succ n ih =>
    let e : MvPolynomial (Fin (n + 1)) C ≃+* Polynomial (MvPolynomial (Fin n) C) :=
      (finSuccEquiv C n).toRingEquiv
    let I' : Ideal (Polynomial (MvPolynomial (Fin n) C)) := I.map e
    have hI'_ht : ((D + 1 : ℕ) : ℕ∞) ≤ I'.height := by
      simpa only [I', RingEquiv.height_map] using hI
    let J : Ideal (MvPolynomial (Fin n) C) := Polynomial.leadingCoeffIdeal I'
    have hJ_ht : ((D + 1 : ℕ) : ℕ∞) ≤ J.height :=
      hI'_ht.trans (Polynomial.height_le_height_leadingCoeffIdeal I')
    obtain ⟨g, hgJ, hgmon⟩ := ih hJ_ht
    obtain ⟨p, hpI', rfl⟩ := Polynomial.mem_leadingCoeffIdeal.mp hgJ
    let f : MvPolynomial (Fin (n + 1)) C := e.symm p
    have hfI : f ∈ I := by
      have hp' : p ∈ I.comap e.symm := by
        simpa only [I', Ideal.comap_symm] using hpI'
      exact hp'
    have hfe : finSuccEquiv C n f = p := e.apply_symm_apply p
    refine ⟨f, hfI, (lex_monic_iff_leadingCoeff_lex_monic f).mpr ?_⟩
    rwa [hfe]

/-- **Krull Dimension of Lex-Monic Localization**: over any Noetherian commutative ring $C$ and
$n \in \mathbb{N}$, localizing $C[X_0, \dots, X_{n - 1}]$ at the multiplicative submonoid of
lexicographically monic polynomials has Krull dimension at most $\mathrm{ringKrullDim}\,C$. -/
theorem ringKrullDim_localization_lexMonic_le (C : Type*) [CommRing C] [IsNoetherianRing C]
    (n : ℕ) : ringKrullDim (Localization (lexMonicSubmonoid C n)) ≤ ringKrullDim C := by
  let A := MvPolynomial (Fin n) C
  let S := lexMonicSubmonoid C n
  let L := Localization S
  change ringKrullDim L ≤ ringKrullDim C
  by_cases hbot : ringKrullDim C = ⊥
  · have hsubC : Subsingleton C := ringKrullDim_eq_bot_iff_subsingleton.mp hbot
    have hsubL : Subsingleton L := by
      refine subsingleton_of_zero_eq_one ?_
      rw [← map_zero (algebraMap A L), ← map_one (algebraMap A L)]
      exact congrArg (algebraMap A L) (Subsingleton.elim 0 1)
    rw [hbot, ringKrullDim_eq_bot_of_subsingleton]
  by_cases htop : ringKrullDim C = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have hd_ne : d ≠ ⊤ := fun h ↦ htop (by rw [← hd, h]; rfl)
  obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.mp hd_ne
  have hC : ringKrullDim C = (D : WithBot ℕ∞) := by
    rw [← hd, ← hD]
    rfl
  rw [hC, ringKrullDim_le_iff_height_le]
  intro Q hQ
  have ⟨_, hdisj⟩ := (IsLocalization.isPrime_iff_isPrime_disjoint S L Q).mp hQ
  have hht : (Q.under A).height = Q.height := IsLocalization.height_under S Q
  by_contra hnot
  have hlt : (D : ℕ∞) < (Q.under A).height := by
    rw [hht]
    exact WithBot.coe_lt_coe.mp (lt_of_not_ge hnot)
  have hge : ((D + 1 : ℕ) : ℕ∞) ≤ (Q.under A).height := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hlt
  obtain ⟨f, hfP, hfmon⟩ := exists_lex_monic_of_le_height (C := C) hC.le hge
  exact Set.disjoint_left.mp hdisj hfmon hfP

/-- Sharpness witness: localizing $\mathbb{Q}[X_0]$ at the trivial submonoid $\bot$ leaves the
Krull dimension equal to $1$. -/
theorem ringKrullDim_localization_bot_fin_one_rat :
    ringKrullDim (Localization (⊥ : Submonoid (MvPolynomial (Fin 1) ℚ))) = 1 := by
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[MvPolynomial (Fin 1) ℚ]
      Localization (⊥ : Submonoid (MvPolynomial (Fin 1) ℚ)) :=
    IsLocalization.atUnits (MvPolynomial (Fin 1) ℚ) (⊥ : Submonoid (MvPolynomial (Fin 1) ℚ)) bot_le
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-- Over any field $K$ and any $n \in \mathbb{N}$, localizing $K[X_0, \dots, X_{n - 1}]$ at
`MvPolynomial.lexMonicSubmonoid` achieves exact Krull dimension $0 = \mathrm{ringKrullDim}\,K$. -/
theorem ringKrullDim_localization_lexMonic_eq_zero (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (Localization (lexMonicSubmonoid K n)) = 0 := by
  have hle : ringKrullDim (Localization (lexMonicSubmonoid K n)) ≤ 0 :=
    (ringKrullDim_localization_lexMonic_le K n).trans (ringKrullDim_eq_zero_of_field K).le
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin n) K) (Localization (lexMonicSubmonoid K n))) :=
    IsLocalization.injective _ (lexMonicSubmonoid_le_nonZeroDivisors K n)
  have : Nontrivial (Localization (lexMonicSubmonoid K n)) := hinj.nontrivial
  exact le_antisymm hle ringKrullDim_nonneg_of_nontrivial

/-- Sharpness witness: localizing $\mathbb{Q}[X_0]$ at `MvPolynomial.lexMonicSubmonoid` achieves
exact Krull dimension $0 = \mathrm{ringKrullDim}\,\mathbb{Q}$. -/
theorem ringKrullDim_localization_lexMonic_fin_one_rat :
    ringKrullDim (Localization (lexMonicSubmonoid ℚ 1)) = 0 :=
  ringKrullDim_localization_lexMonic_eq_zero ℚ 1

end HeightAndLocalization

/-! ### 4. Last-Variable Equivalence and Nagata / Lex-Monic Normalization -/

section FinSuccEquivLast

variable (R : Type*) [CommSemiring R]

/-- The $R$-algebra isomorphism viewing `MvPolynomial (Fin (n + 1)) R` as univariate polynomials in
the last variable $X_n$ with coefficients in `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def finSuccEquivLast (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (renameEquiv R (finSuccEquiv' (Fin.last n))).trans (optionEquivLeft R (Fin n))

/-- Definitional unfolding of `MvPolynomial.finSuccEquivLast`. -/
lemma finSuccEquivLast_def (n : ℕ) :
    finSuccEquivLast R n =
      (renameEquiv R (finSuccEquiv' (Fin.last n))).trans (optionEquivLeft R (Fin n)) :=
  rfl

/-- Action of `MvPolynomial.finSuccEquivLast` on scalar constants. -/
@[simp]
lemma finSuccEquivLast_C (n : ℕ) (r : R) :
    finSuccEquivLast R n (C r) = Polynomial.C (C r) := by
  simp [finSuccEquivLast]

/-- Action of `MvPolynomial.finSuccEquivLast` on the last indeterminate $X_n$. -/
@[simp]
lemma finSuccEquivLast_X_last (n : ℕ) :
    finSuccEquivLast R n (X (Fin.last n)) = Polynomial.X := by
  simp [finSuccEquivLast]

/-- Action of `MvPolynomial.finSuccEquivLast` on an initial indeterminate $X_j$ ($j < n$). -/
@[simp]
lemma finSuccEquivLast_X_castSucc {n : ℕ} (j : Fin n) :
    finSuccEquivLast R n (X (Fin.castSucc j)) = Polynomial.C (X j) := by
  simp [finSuccEquivLast, finSuccEquiv'_below (Fin.castSucc_lt_last j)]

/-- Action of `(MvPolynomial.finSuccEquivLast R n).symm` on nested scalar constants. -/
@[simp]
lemma finSuccEquivLast_symm_C_C (n : ℕ) (r : R) :
    (finSuccEquivLast R n).symm (Polynomial.C (C r)) = C r := by
  simp [finSuccEquivLast]

/-- Action of `(MvPolynomial.finSuccEquivLast R n).symm` on the univariate indeterminate `X`. -/
@[simp]
lemma finSuccEquivLast_symm_X (n : ℕ) :
    (finSuccEquivLast R n).symm Polynomial.X = X (Fin.last n) := by
  simp [finSuccEquivLast]

/-- Action of `(MvPolynomial.finSuccEquivLast R n).symm` on a coefficient variable $X_j$. -/
@[simp]
lemma finSuccEquivLast_symm_C_X {n : ℕ} (j : Fin n) :
    (finSuccEquivLast R n).symm (Polynomial.C (X j)) = X (Fin.castSucc j) := by
  simp [finSuccEquivLast]

end FinSuccEquivLast

section NagataNormalization

variable (R : Type*) [CommRing R]

/-- The Nagata variable-shift $R$-algebra automorphism of `MvPolynomial (Fin (n + 1)) R` sending
$X_j \mapsto X_j + X_n^{K^{n - j}}$ for $j < n$ and fixing $X_n$. -/
@[expose] noncomputable def nagataShiftEquiv (n K : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom
    (aeval (Fin.lastCases (X (Fin.last n))
      (fun j ↦ X (Fin.castSucc j) + X (Fin.last n) ^ (K ^ (n - j.val)))))
    (aeval (Fin.lastCases (X (Fin.last n))
      (fun j ↦ X (Fin.castSucc j) - X (Fin.last n) ^ (K ^ (n - j.val)))))
    (by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)
    (by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)

/-- Definitional unfolding of `MvPolynomial.nagataShiftEquiv`. -/
lemma nagataShiftEquiv_def (n K : ℕ) :
    nagataShiftEquiv R n K =
      AlgEquiv.ofAlgHom
        (aeval (Fin.lastCases (X (Fin.last n))
          (fun j ↦ X (Fin.castSucc j) + X (Fin.last n) ^ (K ^ (n - j.val)))))
        (aeval (Fin.lastCases (X (Fin.last n))
          (fun j ↦ X (Fin.castSucc j) - X (Fin.last n) ^ (K ^ (n - j.val)))))
        (by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)
        (by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp) :=
  rfl

/-- Action of `MvPolynomial.nagataShiftEquiv` on scalar constants. -/
@[simp]
lemma nagataShiftEquiv_C (n K : ℕ) (r : R) :
    nagataShiftEquiv R n K (C r) = C r := by
  simp [nagataShiftEquiv]

/-- Action of `MvPolynomial.nagataShiftEquiv` on an initial indeterminate $X_j$ ($j < n$). -/
@[simp]
lemma nagataShiftEquiv_X_castSucc {n : ℕ} (K : ℕ) (j : Fin n) :
    nagataShiftEquiv R n K (X (Fin.castSucc j)) =
      X (Fin.castSucc j) + X (Fin.last n) ^ (K ^ (n - j.val)) := by
  simp [nagataShiftEquiv]

/-- Action of `MvPolynomial.nagataShiftEquiv` on the last indeterminate $X_n$. -/
@[simp]
lemma nagataShiftEquiv_X_last (n K : ℕ) :
    nagataShiftEquiv R n K (X (Fin.last n)) = X (Fin.last n) := by
  simp [nagataShiftEquiv]

/-- Action of `(MvPolynomial.nagataShiftEquiv R n K).symm` on scalar constants. -/
@[simp]
lemma nagataShiftEquiv_symm_C (n K : ℕ) (r : R) :
    (nagataShiftEquiv R n K).symm (C r) = C r := by
  simp [nagataShiftEquiv]

/-- Action of `(MvPolynomial.nagataShiftEquiv R n K).symm` on an initial indeterminate $X_j$. -/
@[simp]
lemma nagataShiftEquiv_symm_X_castSucc {n : ℕ} (K : ℕ) (j : Fin n) :
    (nagataShiftEquiv R n K).symm (X (Fin.castSucc j)) =
      X (Fin.castSucc j) - X (Fin.last n) ^ (K ^ (n - j.val)) := by
  simp [nagataShiftEquiv]

/-- Action of `(MvPolynomial.nagataShiftEquiv R n K).symm` on the last indeterminate $X_n$. -/
@[simp]
lemma nagataShiftEquiv_symm_X_last (n K : ℕ) :
    (nagataShiftEquiv R n K).symm (X (Fin.last n)) = X (Fin.last n) := by
  simp [nagataShiftEquiv]

private def nagataWeight (n K : ℕ) (d : Fin (n + 1) →₀ ℕ) : ℕ :=
  ∑ i : Fin (n + 1), d i * K ^ (n - i.val)

private lemma one_add_sum_pred_mul_pow {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    1 + ∑ r ∈ Finset.range m, (K - 1) * K ^ r = K ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hmul : K ^ m + (K - 1) * K ^ m = (1 + (K - 1)) * K ^ m := by ring
    rw [hmul, Nat.add_sub_of_le hK, pow_succ']

private lemma sum_fin_split {n : ℕ} (i₀ : Fin (n + 1)) (g : Fin (n + 1) → ℕ) :
    ∑ j : Fin (n + 1), g j =
      (∑ j ∈ Finset.univ.filter (· < i₀), g j) + g i₀ +
        (∑ j ∈ Finset.univ.filter (i₀ < ·), g j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i₀) g]
  have hmem : i₀ ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ j < i₀) := by simp
  rw [← Finset.add_sum_erase _ g hmem, add_assoc]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle (Ne.symm hne), fun hlt ↦ ⟨hlt.ne', hlt.le⟩⟩

private lemma nagataWeight_lt_of_lex_lt {n K : ℕ} (hK : 1 ≤ K)
    {a b : Fin (n + 1) →₀ ℕ} (ha : ∀ i, a i < K)
    (hlt : a ≺[MonomialOrder.lex] b) :
    nagataWeight n K a < nagataWeight n K b := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff] at hlt
  obtain ⟨i₀, hpre, hlt₀⟩ := hlt
  simp only [ofLex_toLex] at hpre hlt₀
  dsimp only [nagataWeight]
  rw [sum_fin_split i₀ (fun j ↦ a j * K ^ (n - j.val)),
    sum_fin_split i₀ (fun j ↦ b j * K ^ (n - j.val))]
  have hleft : ∑ j ∈ Finset.univ.filter (· < i₀), a j * K ^ (n - j.val) =
      ∑ j ∈ Finset.univ.filter (· < i₀), b j * K ^ (n - j.val) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_filter.mp hj).2]
  have htail_le : ∑ j ∈ Finset.univ.filter (i₀ < ·), a j * K ^ (n - j.val) ≤
      ∑ j ∈ Finset.univ.filter (i₀ < ·), (K - 1) * K ^ (n - j.val) :=
    Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (ha j))
  have htail_eq : ∑ j ∈ Finset.univ.filter (i₀ < ·), (K - 1) * K ^ (n - j.val) =
      ∑ r ∈ Finset.range (n - i₀.val), (K - 1) * K ^ r := by
    refine Finset.sum_nbij' (fun j : Fin (n + 1) ↦ n - j.val)
      (fun r : ℕ ↦ ⟨n - r, by omega⟩) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro j hj
      have hjgt : i₀.val < j.val := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    · intro r hr
      have hrlt : r < n - i₀.val := Finset.mem_range.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩
    · intro j _
      have hjle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      exact Fin.ext (by dsimp; omega)
    · intro r hr
      have hrlt : r < n - i₀.val := Finset.mem_range.mp hr
      dsimp
      omega
  have htail_lt : ∑ j ∈ Finset.univ.filter (i₀ < ·), a j * K ^ (n - j.val) <
      K ^ (n - i₀.val) := by
    have hsum := one_add_sum_pred_mul_pow hK (n - i₀.val)
    omega
  have hmid : a i₀ * K ^ (n - i₀.val) + K ^ (n - i₀.val) ≤ b i₀ * K ^ (n - i₀.val) := by
    have h1 : a i₀ * K ^ (n - i₀.val) + K ^ (n - i₀.val) = (a i₀ + 1) * K ^ (n - i₀.val) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_right _ hlt₀
  omega

variable {R}

/-- **Nagata Normalization of Lexicographically Monic Polynomials**: if $f \in R[X_0, \dots, X_n]$
is lexicographically monic, $K \ge 2$, and every exponent $d \in \mathrm{supp}(f)$ satisfies
$d(i) < K$ for all $i$, then applying `MvPolynomial.nagataShiftEquiv` makes $f$ monic in the last
variable $X_n$ under `MvPolynomial.finSuccEquivLast`. -/
theorem monic_finSuccEquivLast_nagataShiftEquiv {n K : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    (hf : MonomialOrder.lex.Monic f) (hK : 2 ≤ K) (hdeg : ∀ d ∈ f.support, ∀ i, d i < K) :
    ((finSuccEquivLast R n) (nagataShiftEquiv R n K f)).Monic := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Polynomial.monic_of_subsingleton _
  -- Step 1: Compute the monicity and exact degree `K ^ (n - i)` of `ψ (X i)` for each variable.
  let ψ : MvPolynomial (Fin (n + 1)) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
    (finSuccEquivLast R n).toAlgHom.comp (nagataShiftEquiv R n K).toAlgHom
  change (ψ f).Monic
  have hψX : ∀ i : Fin (n + 1),
      (ψ (X i)).Monic ∧ (ψ (X i)).natDegree = K ^ (n - i.val) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hX : ψ (X (Fin.last n)) = Polynomial.X := by
        simp [ψ]
      rw [hX, Fin.val_last, Nat.sub_self, pow_zero]
      exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    · have hX : ψ (X (Fin.castSucc j)) =
          Polynomial.C (X j) + Polynomial.X ^ (K ^ (n - j.val)) := by
        simp [ψ]
      have hpos : 0 < K ^ (n - j.val) := Nat.pow_pos (by omega)
      have hlt : (Polynomial.C (X j : MvPolynomial (Fin n) R)).degree <
          (Polynomial.X ^ (K ^ (n - j.val)) : Polynomial (MvPolynomial (Fin n) R)).degree := by
        rw [Polynomial.degree_X_pow]
        exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hpos)
      rw [hX, Fin.val_castSucc, add_comm]
      refine ⟨(Polynomial.monic_X_pow _).add_of_left hlt, ?_⟩
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  -- Step 2: Deduce `ψ (monomial d 1)` is monic of degree `nagataWeight n K d`.
  have hψmon : ∀ d : Fin (n + 1) →₀ ℕ,
      (ψ (monomial d (1 : R))).Monic ∧
        (ψ (monomial d (1 : R))).degree = (nagataWeight n K d : WithBot ℕ) := fun d ↦ by
    have hprod : monomial d (1 : R) =
        ∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) R) ^ d i := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hψprod : ψ (monomial d (1 : R)) = ∏ i : Fin (n + 1), (ψ (X i)) ^ d i := by
      rw [hprod, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ map_pow ψ (X i) (d i)
    have hfac_mon : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), ((ψ (X i)) ^ d i).Monic :=
      fun i _ ↦ (hψX i).1.pow (d i)
    have hmon_prod : (ψ (monomial d (1 : R))).Monic := by
      rw [hψprod]
      exact Polynomial.monic_prod_of_monic _ _ hfac_mon
    refine ⟨hmon_prod, ?_⟩
    rw [Polynomial.degree_eq_natDegree hmon_prod.ne_zero, hψprod,
      Polynomial.natDegree_prod_of_monic _ _ hfac_mon]
    congr 1
    dsimp only [nagataWeight]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hψX i).1.natDegree_pow, (hψX i).2]
  -- Step 3: Split `f` at its lex-leading exponent `d₀` and dominate all trailing degrees.
  let d₀ : Fin (n + 1) →₀ ℕ := MonomialOrder.lex.degree f
  have hd₀_supp : d₀ ∈ f.support := MonomialOrder.degree_mem_support hf.ne_zero
  have hf_split : f = monomial d₀ (1 : R) +
      ∑ d ∈ f.support.erase d₀, monomial d (f.coeff d) := by
    have hsum := MvPolynomial.as_sum f
    rw [← Finset.add_sum_erase _ _ hd₀_supp, hf.coeff_degree] at hsum
    exact hsum
  have hψf : ψ f = ψ (monomial d₀ (1 : R)) +
      ∑ d ∈ f.support.erase d₀, ψ (monomial d (f.coeff d)) := by
    conv_lhs => rw [hf_split]
    rw [map_add, map_sum]
  rw [hψf]
  refine (hψmon d₀).1.add_of_left ?_
  rw [(hψmon d₀).2]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff ?_).mpr fun d hd ↦ ?_
  · rw [Nat.cast_withBot]
    exact WithBot.bot_lt_coe _
  have hd_supp : d ∈ f.support := Finset.mem_of_mem_erase hd
  have hd_ne : d ≠ d₀ := Finset.ne_of_mem_erase hd
  have hd_lt : d ≺[MonomialOrder.lex] d₀ :=
    lt_of_le_of_ne (MonomialOrder.le_degree hd_supp) (MonomialOrder.lex.toSyn.injective.ne hd_ne)
  have hw_lt : nagataWeight n K d < nagataWeight n K d₀ :=
    nagataWeight_lt_of_lex_lt (by omega) (hdeg d hd_supp) hd_lt
  have hterm : monomial d (f.coeff d) = C (f.coeff d) * monomial d (1 : R) := by
    rw [C_mul_monomial, mul_one]
  rw [hterm, map_mul]
  have hC : ψ (C (f.coeff d)) = Polynomial.C (C (f.coeff d)) := by
    simp [ψ]
  rw [hC]
  calc (Polynomial.C (C (f.coeff d)) * ψ (monomial d (1 : R))).degree
      ≤ (Polynomial.C (C (f.coeff d))).degree + (ψ (monomial d (1 : R))).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ 0 + (nagataWeight n K d : WithBot ℕ) := by
        rw [(hψmon d).2]
        exact add_le_add_left Polynomial.degree_C_le _
    _ = (nagataWeight n K d : WithBot ℕ) := zero_add _
    _ < (nagataWeight n K d₀ : WithBot ℕ) := WithBot.coe_lt_coe.mpr hw_lt

/-- **Lex-Monic Normalization Existence**: for any lexicographically monic polynomial
$f \in R[X_0, \dots, X_n]$ over a commutative ring $R$, there exists an $R$-algebra automorphism
$\varphi$ of $R[X_0, \dots, X_n]$ such that $\varphi(f)$ is monic in the last variable $X_n$
under `MvPolynomial.finSuccEquivLast`. -/
theorem exists_algEquiv_monic_finSuccEquivLast {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    (hf : MonomialOrder.lex.Monic f) :
    ∃ φ : MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R,
      ((finSuccEquivLast R n) (φ f)).Monic := by
  refine ⟨nagataShiftEquiv R n (f.totalDegree + 2),
    monic_finSuccEquivLast_nagataShiftEquiv hf (by omega) fun d hd i ↦ ?_⟩
  have hle : d i ≤ d.sum fun _ e ↦ e := by
    by_cases hi : i ∈ d.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  exact lt_of_le_of_lt (hle.trans (le_totalDegree hd)) (by omega)

/-- Concrete separation witness over $\mathbb{Z}[X_0, X_1]$: the lexicographically monic polynomial
$X_0$ is not monic in the last variable $X_1$ under `MvPolynomial.finSuccEquivLast`. -/
theorem not_monic_finSuccEquivLast_X_zero_int :
    ¬ ((finSuccEquivLast ℤ 1) (X 0 : MvPolynomial (Fin 2) ℤ)).Monic := by
  intro hmon
  have hX0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  rw [hX0, finSuccEquivLast_X_castSucc, Polynomial.Monic, Polynomial.leadingCoeff_C] at hmon
  have h0 := congrArg (fun p : MvPolynomial (Fin 1) ℤ ↦ p.coeff 0) hmon
  simp [coeff_X] at h0

/-- Concrete normalization witness over $\mathbb{Z}[X_0, X_1]$: applying
`MvPolynomial.nagataShiftEquiv` with $K = 2$ transforms the lexicographically monic polynomial
$X_0$ into a polynomial that is monic in $X_1$ under `MvPolynomial.finSuccEquivLast`. -/
theorem monic_finSuccEquivLast_nagataShiftEquiv_X_zero_int :
    ((finSuccEquivLast ℤ 1) (nagataShiftEquiv ℤ 1 2 (X 0 : MvPolynomial (Fin 2) ℤ))).Monic := by
  refine monic_finSuccEquivLast_nagataShiftEquiv MonomialOrder.monic_X (le_refl 2) fun d hd i ↦ ?_
  rw [support_X, Finset.mem_singleton] at hd
  subst hd
  by_cases hi : i = 0
  · subst hi
    simp
  · rw [Finsupp.single_eq_of_ne hi]
    omega

end NagataNormalization

end MvPolynomial
