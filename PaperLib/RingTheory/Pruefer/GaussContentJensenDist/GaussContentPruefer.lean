module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.ContentIdeal

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Dedekind–Mertens Content Lemma, McCoy's Theorem, and Prüfer Domain Equivalences

This module develops the Dedekind–Mertens polynomial content lemma over an arbitrary commutative
ring, deduces McCoy's characterization of zero-divisors in polynomial rings, and establishes
classical Gauss–Gilmer–Jensen equivalences characterizing Prüfer domains directly in terms of
Mathlib's canonical valuation-ring localization predicate
`∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)` (without introducing a
duplicate `IsPruferDomain` carrier):
1. Localizations at all maximal ideals are valuation rings iff localizations at all prime ideals
   are valuation rings, together with stability under Bézout domains, valuation rings, fields,
   ring equivalences, and localizations.
2. Full Dedekind–Mertens content lemma `c(f)^{deg g + 1} c(g) = c(f)^{deg g} c(f g)` over any
   commutative ring and McCoy's zero-divisor theorem.
3. Gauss–Gilmer content multiplicativity `(f * g).contentIdeal = f.contentIdeal * g.contentIdeal`.
4. Jensen's ideal-lattice distributivity `I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)` and the
   sum–intersection identity `(I ⊔ J) * (I ⊓ J) = I * J`.
5. Jensen's Chinese Remainder Theorem characterization (finite pairwise-compatible congruence
   solvability and the 3-ideal equivalence), plus concrete positive and sharpness witnesses on
   `ℤ`, `ℚ`, and `ℤ[X]`.

All results are proved under standard Lean axioms using Mathlib's canonical `ValuationRing`,
`Localization.AtPrime`, and `Polynomial.contentIdeal`.

## Main declarations

* `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_iff_forall_prime`,
  `RingTheory.GaussSymbolicHigman.valuationRing_atPrime_of_forall_maximal`,
  `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_of_isBezout`,
  `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_of_valuationRing`,
  `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_of_field`,
  `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_of_ringEquiv`,
  `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_iff_of_ringEquiv`,
  `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_of_isLocalization`,
  `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_localization`:
  Structural permanence of the Prüfer valuation-localization condition across prime localizations,
  Bézout domains, valuation rings, fields, ring isomorphisms, and localizations.
* `RingTheory.GaussSymbolicHigman.dedekindMertens_polynomialContent_lemma`,
  `RingTheory.GaussSymbolicHigman.mccoy_isZeroDivisor_iff`:
  Dedekind–Mertens polynomial content lemma over arbitrary commutative rings and McCoy's theorem.
* `RingTheory.GaussSymbolicHigman.prueferDomain_iff_gaussContentMultiplicative`,
  `RingTheory.GaussSymbolicHigman.prueferDomain_iff_idealLatticeDistributive`,
  `RingTheory.GaussSymbolicHigman.prueferDomain_iff_sup_mul_inf_eq_mul`,
  `RingTheory.GaussSymbolicHigman.chineseRemainder_finset_of_forall_maximal_valuationRing`,
  `RingTheory.GaussSymbolicHigman.prueferDomain_iff_chineseRemainder_three`,
  `RingTheory.GaussSymbolicHigman.prueferDomain_tfae`:
  Gauss–Gilmer content multiplicativity, Jensen's ideal-lattice distributivity, sum–intersection
  product, Jensen's finite and 3-ideal Chinese Remainder Theorem, and 5-way TFAE.
* `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_int`,
  `RingTheory.GaussSymbolicHigman.forall_maximal_valuationRing_rat`,
  `RingTheory.GaussSymbolicHigman.not_forall_maximal_valuationRing_polynomial_int`,
  `RingTheory.GaussSymbolicHigman.exists_crt_three_failure_polynomial_int`:
  Positive, negative, and sharpness witnesses on `ℤ`, `ℚ`, and `ℤ[X]`.
-/

public section

namespace RingTheory.GaussSymbolicHigman

open Polynomial

universe u v

/-! ### Section 1: Prüfer Valuation-Localization Criterion and Structural Stability -/

/-- Any localization of a valuation ring (that remains an integral domain) is a valuation ring. -/
private theorem valuationRing_of_isLocalization {A : Type u} {B : Type v}
    [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing B] [IsDomain B] (S : Submonoid A) [Algebra A B] [IsLocalization S B] :
    ValuationRing B := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective S y
  rcases ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · left
    refine ⟨IsLocalization.mk' B (c * s) t, ?_⟩
    dsimp only
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [Submonoid.coe_mul]
    ring
  · right
    refine ⟨IsLocalization.mk' B (c * t) s, ?_⟩
    dsimp only
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [Submonoid.coe_mul]
    ring

/-- An integral domain has valuation-ring localizations at all maximal ideals if and only if its
localization at every prime ideal is a valuation ring. -/
theorem forall_maximal_valuationRing_iff_forall_prime {R : Type u} [CommRing R] [IsDomain R] :
    (∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) ↔
      ∀ (P : Ideal R) [P.IsPrime], ValuationRing (Localization.AtPrime P) := by
  constructor
  · intro hR P hP
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
    have : M.IsMaximal := hM
    have : ValuationRing (Localization.AtPrime M) := hR M
    have hle : M.primeCompl ≤ P.primeCompl := fun x hx hmem ↦ hx (hPM hmem)
    let _ : Algebra (Localization.AtPrime M) (Localization.AtPrime P) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe
        (Localization.AtPrime M) (Localization.AtPrime P) M.primeCompl P.primeCompl hle
    have : IsScalarTower R (Localization.AtPrime M) (Localization.AtPrime P) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le
        (Localization.AtPrime M) (Localization.AtPrime P) M.primeCompl P.primeCompl hle
    have : IsLocalization (P.primeCompl.map (algebraMap R (Localization.AtPrime M)))
        (Localization.AtPrime P) :=
      IsLocalization.isLocalization_of_submonoid_le
        (Localization.AtPrime M) (Localization.AtPrime P) M.primeCompl P.primeCompl hle
    exact valuationRing_of_isLocalization
      (P.primeCompl.map (algebraMap R (Localization.AtPrime M)))
  · intro hR P hP
    exact hR P

/-- If the localization of a domain `R` at every maximal ideal is a valuation ring, then its
localization at any prime ideal `P` is a valuation ring. -/
theorem valuationRing_atPrime_of_forall_maximal {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M))
    (P : Ideal R) [P.IsPrime] :
    ValuationRing (Localization.AtPrime P) :=
  (forall_maximal_valuationRing_iff_forall_prime.mp hR) P

/-- Every Bézout domain has valuation-ring localizations at all maximal ideals. -/
theorem forall_maximal_valuationRing_of_isBezout {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] :
    ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M) := by
  intro P hP
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  have hfg : (Ideal.span ({a, b} : Set R)).FG :=
    Submodule.fg_span (Set.toFinite ({a, b} : Set R))
  have hprin : (Ideal.span ({a, b} : Set R)).IsPrincipal :=
    IsBezout.isPrincipal_of_FG _ hfg
  set d := hprin.generator
  have hd_eq : Ideal.span ({a, b} : Set R) = Ideal.span {d} := hprin.span_singleton_generator.symm
  by_cases hd0 : d = 0
  · have ha0 : a = 0 := by
      have : a ∈ Ideal.span ({0} : Set R) := by
        rw [← hd0, ← hd_eq]
        exact Ideal.subset_span (by simp)
      simpa using this
    have hb0 : b = 0 := by
      have : b ∈ Ideal.span ({0} : Set R) := by
        rw [← hd0, ← hd_eq]
        exact Ideal.subset_span (by simp)
      simpa using this
    subst ha0 hb0
    left
    simp
  · have ha_mem : a ∈ Ideal.span {d} := hd_eq ▸ Ideal.subset_span (by simp)
    have hb_mem : b ∈ Ideal.span {d} := hd_eq ▸ Ideal.subset_span (by simp)
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp ha_mem
    obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.mp hb_mem
    have hd_mem : d ∈ Ideal.span ({a, b} : Set R) := hd_eq.symm ▸ Ideal.subset_span rfl
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hd_mem
    have hsum : u * a' + v * b' = 1 := by
      apply mul_left_cancel₀ hd0
      calc d * (u * a' + v * b') = u * (d * a') + v * (d * b') := by ring
        _ = u * a + v * b := by rw [← ha', ← hb']
        _ = d := huv
        _ = d * 1 := (mul_one d).symm
    have hnotboth : ¬ (a' ∈ P ∧ b' ∈ P) := by
      rintro ⟨haP, hbP⟩
      have h1 : (1 : R) ∈ P := by
        rw [← hsum]
        exact P.add_mem (P.mul_mem_left u haP) (P.mul_mem_left v hbP)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    by_cases haP : a' ∈ P
    · have hbP : b' ∉ P := fun h ↦ hnotboth ⟨haP, h⟩
      right
      refine ⟨IsLocalization.mk' (Localization.AtPrime P) (a' * t)
        (⟨b' * s, P.primeCompl.mul_mem hbP s.2⟩ : P.primeCompl), ?_⟩
      dsimp only
      rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
      congr 1
      rw [ha', hb']
      simp only [Submonoid.coe_mul]
      ring
    · left
      refine ⟨IsLocalization.mk' (Localization.AtPrime P) (b' * s)
        (⟨a' * t, P.primeCompl.mul_mem haP t.2⟩ : P.primeCompl), ?_⟩
      dsimp only
      rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
      congr 1
      rw [ha', hb']
      simp only [Submonoid.coe_mul]
      ring

/-- Every valuation ring has valuation-ring localizations at all maximal ideals. -/
theorem forall_maximal_valuationRing_of_valuationRing {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] :
    ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M) :=
  forall_maximal_valuationRing_of_isBezout

/-- Every field has valuation-ring localizations at all maximal ideals. -/
theorem forall_maximal_valuationRing_of_field {K : Type u} [Field K] :
    ∀ (M : Ideal K) [M.IsMaximal], ValuationRing (Localization.AtPrime M) :=
  forall_maximal_valuationRing_of_valuationRing

/-- The Prüfer valuation-localization property transfers forward along a ring isomorphism. -/
theorem forall_maximal_valuationRing_of_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (e : R ≃+* S)
    (hR : ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) :
    ∀ (N : Ideal S) [N.IsMaximal], ValuationRing (Localization.AtPrime N) := by
  intro Q hQ
  set P : Ideal R := Q.comap e.toRingHom
  have hP : P.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
  have : ValuationRing (Localization.AtPrime P) := hR P
  let locEquiv : Localization.AtPrime P ≃+* Localization.AtPrime Q :=
    Localization.localRingEquiv P Q e rfl
  exact Function.Surjective.valuationRing locEquiv.toRingHom locEquiv.surjective

/-- The Prüfer valuation-localization property is invariant under ring isomorphism. -/
theorem forall_maximal_valuationRing_iff_of_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (e : R ≃+* S) :
    (∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) ↔
      ∀ (N : Ideal S) [N.IsMaximal], ValuationRing (Localization.AtPrime N) :=
  ⟨forall_maximal_valuationRing_of_ringEquiv e, forall_maximal_valuationRing_of_ringEquiv e.symm⟩

/-- Every localization of a Prüfer domain (that remains a domain) is again a Prüfer domain. -/
theorem forall_maximal_valuationRing_of_isLocalization {R : Type u} {T : Type v}
    [CommRing R] [IsDomain R] [CommRing T] [IsDomain T]
    (S : Submonoid R) [Algebra R T] [IsLocalization S T]
    (hR : ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) :
    ∀ (Q : Ideal T) [Q.IsMaximal], ValuationRing (Localization.AtPrime Q) := by
  intro Q hQ
  set P : Ideal R := Q.comap (algebraMap R T)
  have : P.IsPrime := Ideal.IsPrime.comap (algebraMap R T)
  have : IsLocalization.AtPrime (Localization.AtPrime Q) P :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S (Localization.AtPrime Q) Q
  have : ValuationRing (Localization.AtPrime P) := valuationRing_atPrime_of_forall_maximal hR P
  let e : Localization.AtPrime P ≃ₐ[R] Localization.AtPrime Q :=
    IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (Localization.AtPrime Q)
  exact Function.Surjective.valuationRing e.toRingHom e.surjective

/-- The canonical localization `Localization S` of a Prüfer domain at a submonoid of
non-zero-divisors has valuation-ring localizations at all maximal ideals. -/
theorem forall_maximal_valuationRing_localization {R : Type u} [CommRing R] [IsDomain R]
    (S : Submonoid R) (hS : S ≤ nonZeroDivisors R)
    (hR : ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) :
    let _ : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
    ∀ (Q : Ideal (Localization S)) [Q.IsMaximal], ValuationRing (Localization.AtPrime Q) := by
  let _ : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  exact forall_maximal_valuationRing_of_isLocalization S hR

/-! ### Section 2: Dedekind–Mertens Content Lemma and McCoy's Theorem -/

private theorem contentIdeal_le_iff {R : Type u} [CommRing R] {p : R[X]} {I : Ideal R} :
    p.contentIdeal ≤ I ↔ ∀ n : ℕ, p.coeff n ∈ I := by
  rw [Polynomial.contentIdeal_def, Ideal.span_le]
  constructor
  · intro h n
    by_cases hn : p.coeff n = 0
    · rw [hn]; exact I.zero_mem
    · exact h (Polynomial.coeff_mem_coeffs hn)
  · intro h x hx
    obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
    exact h n

private theorem contentIdeal_C_mul {R : Type u} [CommRing R] (r : R) (p : R[X]) :
    (C r * p).contentIdeal = Ideal.span {r} * p.contentIdeal := by
  apply le_antisymm
  · calc (C r * p).contentIdeal ≤ (C r).contentIdeal * p.contentIdeal :=
          Polynomial.contentIdeal_mul_le_mul_contentIdeal (C r) p
      _ = Ideal.span {r} * p.contentIdeal := by rw [Polynomial.contentIdeal_C]
  · rw [Polynomial.contentIdeal_def, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hb
    change a * p.coeff n ∈ (C a * p).contentIdeal
    rw [← Polynomial.coeff_C_mul]
    exact Polynomial.coeff_mem_contentIdeal (C a * p) n

private theorem contentIdeal_add_le {R : Type u} [CommRing R] (p q : R[X]) :
    (p + q).contentIdeal ≤ p.contentIdeal ⊔ q.contentIdeal := by
  rw [contentIdeal_le_iff]
  intro n
  rw [Polynomial.coeff_add]
  exact Submodule.add_mem _
    (le_sup_left (a := p.contentIdeal) (b := q.contentIdeal)
      (Polynomial.coeff_mem_contentIdeal p n))
    (le_sup_right (a := p.contentIdeal) (b := q.contentIdeal)
      (Polynomial.coeff_mem_contentIdeal q n))

private theorem contentIdeal_neg {R : Type u} [CommRing R] (p : R[X]) :
    (-p).contentIdeal = p.contentIdeal := by
  have h : -p = C (-1 : R) * p := by simp
  rw [h, contentIdeal_C_mul]
  have htop : Ideal.span ({(-1 : R)} : Set R) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span rfl) isUnit_one.neg
  rw [htop, Ideal.top_mul]

private theorem contentIdeal_X_mul {R : Type u} [CommRing R] (p : R[X]) :
    (X * p).contentIdeal = p.contentIdeal := by
  apply le_antisymm
  · exact Polynomial.contentIdeal_le_contentIdeal_of_dvd (dvd_mul_left p X)
  · rw [contentIdeal_le_iff]
    intro n
    have hcoeff : p.coeff n = (X * p).coeff (n + 1) := by simp
    rw [hcoeff]
    exact Polynomial.coeff_mem_contentIdeal (X * p) (n + 1)

private theorem contentIdeal_C_add_X_mul {R : Type u} [CommRing R] (a : R) (p : R[X]) :
    (C a + X * p).contentIdeal = Ideal.span {a} ⊔ p.contentIdeal := by
  apply le_antisymm
  · calc (C a + X * p).contentIdeal
        ≤ (C a).contentIdeal ⊔ (X * p).contentIdeal := contentIdeal_add_le _ _
      _ = Ideal.span {a} ⊔ p.contentIdeal := by
          rw [Polynomial.contentIdeal_C, contentIdeal_X_mul]
  · refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      have h0 : (C a + X * p).coeff 0 = a := by simp
      have hmem := Polynomial.coeff_mem_contentIdeal (C a + X * p) 0
      rwa [h0] at hmem
    · rw [contentIdeal_le_iff]
      intro n
      have hn : (C a + X * p).coeff (n + 1) = p.coeff n := by simp
      have hmem := Polynomial.coeff_mem_contentIdeal (C a + X * p) (n + 1)
      rwa [hn] at hmem

private theorem ideal_pow_mono {R : Type u} [CommRing R] {A B : Ideal R} (h : A ≤ B) (k : ℕ) :
    A ^ k ≤ B ^ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

private theorem ideal_sup_pow_succ_le {R : Type u} [CommRing R] (A B : Ideal R) (k : ℕ) :
    (A ⊔ B) ^ (k + 1) ≤ A * (A ⊔ B) ^ k ⊔ B ^ (k + 1) := by
  induction k with
  | zero =>
    rw [Nat.zero_add, pow_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    calc (A ⊔ B) ^ (k + 2)
        = (A ⊔ B) * (A ⊔ B) ^ (k + 1) := pow_succ' (A ⊔ B) (k + 1)
      _ = A * (A ⊔ B) ^ (k + 1) ⊔ B * (A ⊔ B) ^ (k + 1) := Ideal.sup_mul _ _ _
      _ ≤ A * (A ⊔ B) ^ (k + 1) ⊔ B * (A * (A ⊔ B) ^ k ⊔ B ^ (k + 1)) :=
          sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = A * (A ⊔ B) ^ (k + 1) ⊔ (B * (A * (A ⊔ B) ^ k) ⊔ B * B ^ (k + 1)) := by
          rw [Ideal.mul_sup]
      _ ≤ A * (A ⊔ B) ^ (k + 1) ⊔ B ^ (k + 2) := by
          refine sup_le le_sup_left (sup_le ?_ ?_)
          · calc B * (A * (A ⊔ B) ^ k)
                = A * (B * (A ⊔ B) ^ k) := by ring
              _ ≤ A * ((A ⊔ B) * (A ⊔ B) ^ k) :=
                  Ideal.mul_mono_right (Ideal.mul_mono_left le_sup_right)
              _ = A * (A ⊔ B) ^ (k + 1) := by rw [pow_succ']
              _ ≤ A * (A ⊔ B) ^ (k + 1) ⊔ B ^ (k + 2) := le_sup_left
          · rw [← pow_succ']
            exact le_sup_right

private theorem natDegree_divX_eq_pred {R : Type u} [CommRing R] {p : R[X]}
    (hp : 0 < p.natDegree) : p.divX.natDegree = p.natDegree - 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [hm, Nat.succ_sub_one]
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_divX]
    have hne : p.coeff p.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hm
        exact Nat.noConfusion hm)
    rwa [hm] at hne

/-- The Dedekind–Mertens polynomial content lemma over an arbitrary commutative ring:
for all polynomials `f, g : R[X]`,
`f.contentIdeal ^ (g.natDegree + 1) * g.contentIdeal =
  f.contentIdeal ^ g.natDegree * (f * g).contentIdeal`. -/
theorem dedekindMertens_polynomialContent_lemma {R : Type u} [CommRing R] (f g : R[X]) :
    f.contentIdeal ^ (g.natDegree + 1) * g.contentIdeal =
      f.contentIdeal ^ g.natDegree * (f * g).contentIdeal := by
  apply le_antisymm
  · suffices h : ∀ d : ℕ, ∀ f g : R[X], f.natDegree + g.natDegree = d →
        f.contentIdeal ^ (g.natDegree + 1) * g.contentIdeal ≤
          f.contentIdeal ^ g.natDegree * (f * g).contentIdeal from
      h (f.natDegree + g.natDegree) f g rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f g hd
      by_cases hg0 : g.natDegree = 0
      · have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
        rw [hg0, zero_add, pow_one, pow_zero, one_mul, hgC, Polynomial.contentIdeal_C, mul_comm f,
          contentIdeal_C_mul, mul_comm]
      · by_cases hf0 : f.natDegree = 0
        · have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
          rw [hfC, Polynomial.contentIdeal_C, contentIdeal_C_mul, pow_succ, mul_assoc]
        · have hfp : 0 < f.natDegree := Nat.pos_of_ne_zero hf0
          have hgp : 0 < g.natDegree := Nat.pos_of_ne_zero hg0
          set a := f.coeff 0
          set f₁ := f.divX
          set b := g.coeff 0
          set g₁ := g.divX
          have hf_eq : f = C a + X * f₁ := by
            simp [a, f₁, add_comm]
          have hg_eq : g = C b + X * g₁ := by
            simp [b, g₁, add_comm]
          have hf₁_deg : f₁.natDegree = f.natDegree - 1 := natDegree_divX_eq_pred hfp
          have hg₁_deg : g₁.natDegree = g.natDegree - 1 := natDegree_divX_eq_pred hgp
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hg0
          have hg₁_eq_m : g₁.natDegree = m := by omega
          set A : Ideal R := Ideal.span {a}
          set B : Ideal R := Ideal.span {b}
          set F : Ideal R := f.contentIdeal
          set F₁ : Ideal R := f₁.contentIdeal
          set G : Ideal R := g.contentIdeal
          set G₁ : Ideal R := g₁.contentIdeal
          set H : Ideal R := (f * g).contentIdeal
          set I : Ideal R := F ^ (m + 1) * H
          have hF : F = A ⊔ F₁ := by
            change f.contentIdeal = A ⊔ F₁
            rw [hf_eq, contentIdeal_C_add_X_mul]
          have hG : G = B ⊔ G₁ := by
            change g.contentIdeal = B ⊔ G₁
            rw [hg_eq, contentIdeal_C_add_X_mul]
          have hA_le : A ≤ F := hF ▸ le_sup_left
          have hF₁_le : F₁ ≤ F := hF ▸ le_sup_right
          have hB_le : B ≤ G := hG ▸ le_sup_left
          have hfg1 : f * g = C (a * b) + X * (C b * f₁ + f * g₁) := by
            calc f * g = f * (C b + X * g₁) := by rw [hg_eq]
              _ = (C a + X * f₁) * C b + X * (f * g₁) := by rw [hf_eq]; ring
              _ = C (a * b) + X * (C b * f₁ + f * g₁) := by rw [map_mul]; ring
          have hfg2 : f * g = C (a * b) + X * (C a * g₁ + f₁ * g) := by
            calc f * g = (C a + X * f₁) * g := by rw [hf_eq]
              _ = C a * (C b + X * g₁) + X * (f₁ * g) := by rw [hg_eq]; ring
              _ = C (a * b) + X * (C a * g₁ + f₁ * g) := by rw [map_mul]; ring
          have hAB_le : A * B ≤ H := by
            change Ideal.span {a} * Ideal.span {b} ≤ (f * g).contentIdeal
            rw [Ideal.span_singleton_mul_span_singleton, hfg1, contentIdeal_C_add_X_mul]
            exact le_sup_left
          have hfg₁_le : (f * g₁).contentIdeal ≤ H ⊔ B * F₁ := by
            have hsum_le : (C b * f₁ + f * g₁).contentIdeal ≤ H := by
              change (C b * f₁ + f * g₁).contentIdeal ≤ (f * g).contentIdeal
              rw [hfg1, contentIdeal_C_add_X_mul]
              exact le_sup_right
            have hdecomp : f * g₁ = (C b * f₁ + f * g₁) + -(C b * f₁) := by ring
            calc (f * g₁).contentIdeal
                = ((C b * f₁ + f * g₁) + -(C b * f₁)).contentIdeal := by rw [← hdecomp]
              _ ≤ (C b * f₁ + f * g₁).contentIdeal ⊔ (-(C b * f₁)).contentIdeal :=
                  contentIdeal_add_le _ _
              _ = (C b * f₁ + f * g₁).contentIdeal ⊔ B * F₁ := by
                  rw [contentIdeal_neg, contentIdeal_C_mul]
              _ ≤ H ⊔ B * F₁ := sup_le_sup_right hsum_le _
          have hf₁g_le : (f₁ * g).contentIdeal ≤ H ⊔ A * G₁ := by
            have hsum_le : (C a * g₁ + f₁ * g).contentIdeal ≤ H := by
              change (C a * g₁ + f₁ * g).contentIdeal ≤ (f * g).contentIdeal
              rw [hfg2, contentIdeal_C_add_X_mul]
              exact le_sup_right
            have hdecomp : f₁ * g = (C a * g₁ + f₁ * g) + -(C a * g₁) := by ring
            calc (f₁ * g).contentIdeal
                = ((C a * g₁ + f₁ * g) + -(C a * g₁)).contentIdeal := by rw [← hdecomp]
              _ ≤ (C a * g₁ + f₁ * g).contentIdeal ⊔ (-(C a * g₁)).contentIdeal :=
                  contentIdeal_add_le _ _
              _ = (C a * g₁ + f₁ * g).contentIdeal ⊔ A * G₁ := by
                  rw [contentIdeal_neg, contentIdeal_C_mul]
              _ ≤ H ⊔ A * G₁ := sup_le_sup_right hsum_le _
          have hIH1 : F ^ (m + 1) * G₁ ≤ F ^ m * H ⊔ F ^ m * (B * F₁) := by
            have hstep := ih (f.natDegree + g₁.natDegree) (by omega) f g₁ rfl
            rw [hg₁_eq_m] at hstep
            calc F ^ (m + 1) * G₁ ≤ F ^ m * (f * g₁).contentIdeal := hstep
              _ ≤ F ^ m * (H ⊔ B * F₁) := Ideal.mul_mono_right hfg₁_le
              _ = F ^ m * H ⊔ F ^ m * (B * F₁) := Ideal.mul_sup _ _ _
          have hAFG₁ : A * (F ^ (m + 1) * G₁) ≤ I := by
            calc A * (F ^ (m + 1) * G₁)
                ≤ A * (F ^ m * H ⊔ F ^ m * (B * F₁)) := Ideal.mul_mono_right hIH1
              _ = A * (F ^ m * H) ⊔ A * (F ^ m * (B * F₁)) := Ideal.mul_sup _ _ _
              _ ≤ I := by
                  refine sup_le ?_ ?_
                  · calc A * (F ^ m * H) = (A * F ^ m) * H := by ring
                      _ ≤ (F * F ^ m) * H :=
                          Ideal.mul_mono_left (Ideal.mul_mono_left hA_le)
                      _ = I := by rw [← pow_succ']
                  · calc A * (F ^ m * (B * F₁)) = (F ^ m * F₁) * (A * B) := by ring
                      _ ≤ (F ^ m * F) * H :=
                          Ideal.mul_mono (Ideal.mul_mono_right hF₁_le) hAB_le
                      _ = I := by rw [← pow_succ]
          have hF₁G : F₁ ^ (m + 2) * G ≤ I := by
            have hstep := ih (f₁.natDegree + g.natDegree) (by omega) f₁ g rfl
            rw [hm] at hstep
            calc F₁ ^ (m + 2) * G ≤ F₁ ^ (m + 1) * (f₁ * g).contentIdeal := hstep
              _ ≤ F₁ ^ (m + 1) * (H ⊔ A * G₁) := Ideal.mul_mono_right hf₁g_le
              _ = F₁ ^ (m + 1) * H ⊔ F₁ ^ (m + 1) * (A * G₁) := Ideal.mul_sup _ _ _
              _ ≤ I := by
                  refine sup_le ?_ ?_
                  · exact Ideal.mul_mono_left (ideal_pow_mono hF₁_le _)
                  · calc F₁ ^ (m + 1) * (A * G₁) = A * (F₁ ^ (m + 1) * G₁) := by ring
                      _ ≤ A * (F ^ (m + 1) * G₁) :=
                          Ideal.mul_mono_right
                            (Ideal.mul_mono_left (ideal_pow_mono hF₁_le _))
                      _ ≤ I := hAFG₁
          have hFF₁B : F ^ (m + 1) * (F₁ * B) ≤ I := by
            have hpow : F ^ (m + 1) ≤ A * F ^ m ⊔ F₁ ^ (m + 1) := by
              rw [hF]
              exact ideal_sup_pow_succ_le A F₁ m
            calc F ^ (m + 1) * (F₁ * B)
                ≤ (A * F ^ m ⊔ F₁ ^ (m + 1)) * (F₁ * B) := Ideal.mul_mono_left hpow
              _ = (A * F ^ m) * (F₁ * B) ⊔ F₁ ^ (m + 1) * (F₁ * B) := Ideal.sup_mul _ _ _
              _ ≤ I := by
                  refine sup_le ?_ ?_
                  · calc (A * F ^ m) * (F₁ * B) = (F ^ m * F₁) * (A * B) := by ring
                      _ ≤ (F ^ m * F) * H :=
                          Ideal.mul_mono (Ideal.mul_mono_right hF₁_le) hAB_le
                      _ = I := by rw [← pow_succ]
                  · calc F₁ ^ (m + 1) * (F₁ * B) = (F₁ ^ (m + 1) * F₁) * B := by ring
                      _ = F₁ ^ (m + 2) * B := by rw [← pow_succ]
                      _ ≤ F₁ ^ (m + 2) * G := Ideal.mul_mono_right hB_le
                      _ ≤ I := hF₁G
          have hFG₁ : F ^ (m + 2) * G₁ ≤ I := by
            calc F ^ (m + 2) * G₁
                = F * (F ^ (m + 1) * G₁) := by rw [pow_succ', mul_assoc]
              _ ≤ F * (F ^ m * H ⊔ F ^ m * (B * F₁)) := Ideal.mul_mono_right hIH1
              _ = F * (F ^ m * H) ⊔ F * (F ^ m * (B * F₁)) := Ideal.mul_sup _ _ _
              _ ≤ I := by
                  refine sup_le ?_ ?_
                  · rw [← mul_assoc, ← pow_succ']
                  · calc F * (F ^ m * (B * F₁)) = F ^ (m + 1) * (F₁ * B) := by
                          rw [pow_succ']; ring
                      _ ≤ I := hFF₁B
          have hFB : F ^ (m + 2) * B ≤ I := by
            calc F ^ (m + 2) * B
                = (A ⊔ F₁) * (F ^ (m + 1) * B) := by rw [pow_succ', mul_assoc, ← hF]
              _ = A * (F ^ (m + 1) * B) ⊔ F₁ * (F ^ (m + 1) * B) := Ideal.sup_mul _ _ _
              _ ≤ I := by
                  refine sup_le ?_ ?_
                  · calc A * (F ^ (m + 1) * B) = F ^ (m + 1) * (A * B) := by ring
                      _ ≤ F ^ (m + 1) * H := Ideal.mul_mono_right hAB_le
                  · calc F₁ * (F ^ (m + 1) * B) = F ^ (m + 1) * (F₁ * B) := by ring
                      _ ≤ I := hFF₁B
          rw [hm]
          change F ^ (m + 2) * G ≤ I
          rw [hG, Ideal.mul_sup]
          exact sup_le hFB hFG₁
  · calc f.contentIdeal ^ g.natDegree * (f * g).contentIdeal
        ≤ f.contentIdeal ^ g.natDegree * (f.contentIdeal * g.contentIdeal) :=
          Ideal.mul_mono_right (Polynomial.contentIdeal_mul_le_mul_contentIdeal f g)
      _ = f.contentIdeal ^ (g.natDegree + 1) * g.contentIdeal := by rw [pow_succ, mul_assoc]

/-- McCoy's theorem: a polynomial over an arbitrary commutative ring is a zero-divisor in `R[X]`
if and only if it is annihilated by a nonzero constant polynomial. -/
theorem mccoy_isZeroDivisor_iff {R : Type u} [CommRing R] (f : R[X]) :
    (∃ g : R[X], g ≠ 0 ∧ f * g = 0) ↔ ∃ r : R, r ≠ 0 ∧ C r * f = 0 := by
  classical
  constructor
  · rintro ⟨g, hg0, hfg⟩
    have hbot : f.contentIdeal ^ (g.natDegree + 1) * g.contentIdeal = ⊥ := by
      rw [dedekindMertens_polynomialContent_lemma f g, hfg, Polynomial.contentIdeal_zero,
        Ideal.mul_bot]
    have hex : ∃ k : ℕ, f.contentIdeal ^ k * g.contentIdeal = ⊥ := ⟨g.natDegree + 1, hbot⟩
    set k := Nat.find hex
    have hk : f.contentIdeal ^ k * g.contentIdeal = ⊥ := Nat.find_spec hex
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Ideal.one_eq_top, Ideal.top_mul, Polynomial.contentIdeal_eq_bot_iff] at hk
      exact hg0 hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hm_ne : f.contentIdeal ^ m * g.contentIdeal ≠ ⊥ :=
      Nat.find_min hex (by omega)
    obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
    refine ⟨r, hr_ne, ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    have hmul_mem : r * f.coeff n ∈ f.contentIdeal ^ k * g.contentIdeal := by
      rw [hm, pow_succ', mul_assoc, mul_comm r]
      exact Ideal.mul_mem_mul (Polynomial.coeff_mem_contentIdeal f n) hr_mem
    rw [hk, Ideal.mem_bot] at hmul_mem
    exact hmul_mem
  · rintro ⟨r, hr0, hrf⟩
    refine ⟨C r, Polynomial.C_ne_zero.mpr hr0, ?_⟩
    rw [mul_comm, hrf]

/-! ### Section 3: Gauss Content Multiplicativity Characterization of Prüfer Domains -/

private theorem mem_span_singleton_mul {R : Type u} [CommRing R] {a y : R} {J : Ideal R} :
    y ∈ Ideal.span {a} * J ↔ ∃ c ∈ J, y = a * c := by
  constructor
  · intro hy
    let K : Ideal R :=
      { carrier := {z | ∃ c ∈ J, z = a * c}
        add_mem' := by
          rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
          exact ⟨c₁ + c₂, J.add_mem hc₁ hc₂, by ring⟩
        zero_mem' := ⟨0, J.zero_mem, by ring⟩
        smul_mem' := by
          rintro r _ ⟨c, hc, rfl⟩
          exact ⟨r * c, J.mul_mem_left r hc, by simp [smul_eq_mul]; ring⟩ }
    have hle : Ideal.span {a} * J ≤ K := by
      rw [Ideal.mul_le]
      intro u hu v hv
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
      exact ⟨r * v, J.mul_mem_left r hv, by ring⟩
    exact hle hy
  · rintro ⟨c, hc, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hc

private theorem contentIdeal_mul_of_isBezout {V : Type u} [CommRing V] [IsDomain V] [IsBezout V]
    (p q : V[X]) : (p * q).contentIdeal = p.contentIdeal * q.contentIdeal := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · simp [hq0]
  have hp_prin : p.contentIdeal.IsPrincipal :=
    IsBezout.isPrincipal_of_FG _ p.contentIdeal_FG
  have hq_prin : q.contentIdeal.IsPrincipal :=
    IsBezout.isPrincipal_of_FG _ q.contentIdeal_FG
  set a := hp_prin.generator
  set b := hq_prin.generator
  have hp_span : p.contentIdeal = Ideal.span {a} := hp_prin.span_singleton_generator.symm
  have hq_span : q.contentIdeal = Ideal.span {b} := hq_prin.span_singleton_generator.symm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero, Polynomial.contentIdeal_eq_bot_iff] at hp_span
    exact hp0 hp_span
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero, Polynomial.contentIdeal_eq_bot_iff] at hq_span
    exact hq0 hq_span
  obtain ⟨p₀, hp_eq⟩ := Submodule.IsPrincipal.contentIdeal_generator_dvd hp_prin
  obtain ⟨q₀, hq_eq⟩ := Submodule.IsPrincipal.contentIdeal_generator_dvd hq_prin
  have hp₀_top : p₀.contentIdeal = ⊤ := by
    have hmem : a ∈ Ideal.span {a} * p₀.contentIdeal := by
      rw [← contentIdeal_C_mul, ← hp_eq, hp_span]
      exact Ideal.subset_span rfl
    obtain ⟨c, hc, hac⟩ := mem_span_singleton_mul.mp hmem
    have hc1 : c = 1 := mul_left_cancel₀ ha0 (by rw [← hac, mul_one])
    rw [hc1] at hc
    exact Ideal.eq_top_of_isUnit_mem _ hc isUnit_one
  have hq₀_top : q₀.contentIdeal = ⊤ := by
    have hmem : b ∈ Ideal.span {b} * q₀.contentIdeal := by
      rw [← contentIdeal_C_mul, ← hq_eq, hq_span]
      exact Ideal.subset_span rfl
    obtain ⟨c, hc, hbc⟩ := mem_span_singleton_mul.mp hmem
    have hc1 : c = 1 := mul_left_cancel₀ hb0 (by rw [← hbc, mul_one])
    rw [hc1] at hc
    exact Ideal.eq_top_of_isUnit_mem _ hc isUnit_one
  have hpq₀_top : (p₀ * q₀).contentIdeal = ⊤ :=
    Polynomial.contentIdeal_mul_eq_top_of_contentIdeal_eq_top hp₀_top hq₀_top
  have hpq_eq : p * q = C (a * b) * (p₀ * q₀) := by
    rw [hp_eq, hq_eq, map_mul]
    ring
  rw [hpq_eq, contentIdeal_C_mul, hpq₀_top, Ideal.mul_top, hp_span, hq_span,
    Ideal.span_singleton_mul_span_singleton]

private theorem exists_clear_denom_polynomial {R : Type u} [CommRing R] (S : Submonoid R)
    (p : (Localization S)[X]) :
    ∃ (s : S) (f : R[X]),
      C (algebraMap R (Localization S) s) * p = f.map (algebraMap R (Localization S)) := by
  classical
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples S p.support p.coeff
  choose c hc using fun i (hi : i ∈ p.support) ↦ hs i hi
  let f : R[X] := ∑ i ∈ p.support.attach, Polynomial.monomial i.1 (c i.1 i.2)
  refine ⟨s, f, ?_⟩
  ext n
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  have hcoeff_f : f.coeff n =
      ∑ i ∈ p.support.attach, (Polynomial.monomial i.1 (c i.1 i.2)).coeff n := by
    simp [f]
  rw [hcoeff_f]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp only [Polynomial.coeff_monomial]
      have hspec := hc n hn
      simpa [Algebra.smul_def] using hspec.symm
    · intro b _ hne
      have hne' : b.1 ≠ n := fun h ↦ hne (Subtype.ext h)
      simp [Polynomial.coeff_monomial, hne']
    · intro hnot
      exact False.elim (hnot (Finset.mem_attach _ _))
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    · intro b _
      have hne : b.1 ≠ n := fun h ↦ hn (h ▸ b.2)
      simp [Polynomial.coeff_monomial, hne]

private theorem contentIdeal_C_unit_mul {R : Type u} [CommRing R] {u : R} (hu : IsUnit u)
    (p : R[X]) : (C u * p).contentIdeal = p.contentIdeal := by
  rw [contentIdeal_C_mul, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span rfl) hu, Ideal.top_mul]

private theorem gaussContentMultiplicative_localization {R : Type u} [CommRing R]
    (S : Submonoid R)
    (hG : ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal)
    (p q : (Localization S)[X]) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal := by
  set φ := algebraMap R (Localization S)
  obtain ⟨s, f, hf⟩ := exists_clear_denom_polynomial S p
  obtain ⟨t, g, hg⟩ := exists_clear_denom_polynomial S q
  have hus : IsUnit (φ s) := IsLocalization.map_units (Localization S) s
  have hut : IsUnit (φ t) := IsLocalization.map_units (Localization S) t
  have hp : p.contentIdeal = f.contentIdeal.map φ := by
    rw [← contentIdeal_C_unit_mul hus p, hf, Polynomial.contentIdeal_map_eq_map_contentIdeal]
  have hq : q.contentIdeal = g.contentIdeal.map φ := by
    rw [← contentIdeal_C_unit_mul hut q, hg, Polynomial.contentIdeal_map_eq_map_contentIdeal]
  have hpq : (p * q).contentIdeal = (f * g).contentIdeal.map φ := by
    rw [← contentIdeal_C_unit_mul (hus.mul hut) (p * q)]
    have hmul : C (φ s * φ t) * (p * q) = (f * g).map φ := by
      rw [Polynomial.map_mul, ← hf, ← hg, map_mul]
      ring
    rw [hmul, Polynomial.contentIdeal_map_eq_map_contentIdeal]
  rw [hpq, hG f g, Ideal.map_mul, hp, hq]

private theorem dvd_of_monic_quadratic_of_gaussContent {V : Type u} [CommRing V] [IsDomain V]
    (hV : ∀ p q : V[X], (p * q).contentIdeal = p.contentIdeal * q.contentIdeal)
    {u v c d : V} (hv : v ≠ 0) (hrel : u ^ 2 + c * u * v + d * v ^ 2 = 0) :
    v ∣ u := by
  let f : V[X] := C v * X - C u
  let g : V[X] := C v * X + C (u + c * v)
  have hfg_eq : f * g = C (v ^ 2) * (X ^ 2 + C c * X + C d) := by
    have hconst : u * (u + c * v) = -(v ^ 2 * d) := by
      have : u * (u + c * v) + v ^ 2 * d = 0 := by
        calc u * (u + c * v) + v ^ 2 * d = u ^ 2 + c * u * v + d * v ^ 2 := by ring
          _ = 0 := hrel
      exact eq_neg_of_add_eq_zero_left this
    have h1 : f * g = C (v ^ 2) * X ^ 2 + C (v ^ 2 * c) * X - C (u * (u + c * v)) := by
      simp only [f, g, map_add, map_mul, map_pow]
      ring
    rw [h1, hconst, map_neg, sub_neg_eq_add]
    simp only [map_mul]
    ring
  have hu_mem : u ∈ f.contentIdeal := by
    have hneg : -u ∈ f.contentIdeal := by
      have h0 : f.coeff 0 = -u := by simp [f]
      rw [← h0]
      exact Polynomial.coeff_mem_contentIdeal f 0
    simpa using f.contentIdeal.neg_mem hneg
  have hv_mem : v ∈ g.contentIdeal := by
    have h1 : g.coeff 1 = v := by simp [g]
    rw [← h1]
    exact Polynomial.coeff_mem_contentIdeal g 1
  have huv_mem : u * v ∈ Ideal.span {v ^ 2} := by
    have hmem : u * v ∈ (f * g).contentIdeal := by
      rw [hV f g]
      exact Ideal.mul_mem_mul hu_mem hv_mem
    have hle : (f * g).contentIdeal ≤ Ideal.span {v ^ 2} := by
      rw [← Polynomial.contentIdeal_C]
      exact Polynomial.contentIdeal_le_contentIdeal_of_dvd ⟨X ^ 2 + C c * X + C d, hfg_eq⟩
    exact hle hmem
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp huv_mem
  refine ⟨t, mul_right_cancel₀ hv ?_⟩
  calc u * v = v ^ 2 * t := ht
    _ = v * t * v := by ring

private theorem valuationRing_of_isLocalRing_of_gaussContent {V : Type u}
    [CommRing V] [IsDomain V] [IsLocalRing V]
    (hV : ∀ p q : V[X], (p * q).contentIdeal = p.contentIdeal * q.contentIdeal) :
    ValuationRing V := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; right; exact dvd_zero y
  by_cases hy : y = 0
  · subst hy; left; exact dvd_zero x
  let p : V[X] := C x + C y * X
  let q : V[X] := C y + C x * X
  set a : V := x * y
  set b : V := x ^ 2 + y ^ 2
  have hpq : p * q = C a + C b * X + C a * X ^ 2 := by
    simp only [p, q, a, b, map_add, map_mul, map_pow]
    ring
  have hpq_le : (p * q).contentIdeal ≤ Ideal.span ({a, b} : Set V) := by
    rw [contentIdeal_le_iff]
    intro n
    rw [hpq]
    have hcoeff : ∀ k : ℕ, (C a + C b * X + C a * X ^ 2).coeff k =
        (C a).coeff k + (C b * X).coeff k + (C a * X ^ 2).coeff k := fun k ↦ by
      simp only [Polynomial.coeff_add]
    rw [hcoeff]
    match n with
    | 0 =>
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, add_zero]
      exact Ideal.subset_span (by simp)
    | 1 =>
      simp only [Polynomial.coeff_C_succ, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte,
        mul_zero, zero_add, add_zero]
      exact Ideal.subset_span (by simp)
    | 2 =>
      simp only [Polynomial.coeff_C_succ, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ↓reduceIte, mul_one, zero_add]
      exact Ideal.subset_span (by simp)
    | n + 3 =>
      have hne : n + 3 ≠ 2 := by omega
      simp only [Polynomial.coeff_C_succ, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, hne, ↓reduceIte, mul_zero, add_zero]
      exact Ideal.zero_mem _
  have hx_p : x ∈ p.contentIdeal := by
    have h0 : p.coeff 0 = x := by simp [p]
    rw [← h0]
    exact Polynomial.coeff_mem_contentIdeal p 0
  have hx_q : x ∈ q.contentIdeal := by
    have h1 : q.coeff 1 = x := by simp [q]
    rw [← h1]
    exact Polynomial.coeff_mem_contentIdeal q 1
  have hxx_mem : x ^ 2 ∈ Ideal.span ({x * y, x ^ 2 + y ^ 2} : Set V) := by
    apply hpq_le
    rw [hV p q, sq]
    exact Ideal.mul_mem_mul hx_p hx_q
  obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp hxx_mem
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self s with hs_unit | h1s_unit
  · obtain ⟨w, hw⟩ := hs_unit.exists_left_inv
    left
    refine dvd_of_monic_quadratic_of_gaussContent hV hx (c := w * r) (d := -(w * (1 - s))) ?_
    calc y ^ 2 + (w * r) * y * x + -(w * (1 - s)) * x ^ 2
        = w * (s * (x ^ 2 + y ^ 2) + r * (x * y) - x ^ 2) + (1 - w * s) * y ^ 2 := by ring
      _ = w * (x ^ 2 - x ^ 2) + (1 - 1) * y ^ 2 := by rw [add_comm (s * _), hrs, hw]
      _ = 0 := by ring
  · obtain ⟨w, hw⟩ := h1s_unit.exists_left_inv
    right
    refine dvd_of_monic_quadratic_of_gaussContent hV hy (c := -(w * r)) (d := -(w * s)) ?_
    calc x ^ 2 + -(w * r) * x * y + -(w * s) * y ^ 2
        = w * (x ^ 2 - (r * (x * y) + s * (x ^ 2 + y ^ 2))) + (1 - w * (1 - s)) * x ^ 2 := by
          ring
      _ = w * (x ^ 2 - x ^ 2) + (1 - 1) * x ^ 2 := by rw [hrs, hw]
      _ = 0 := by ring

/-- A domain has valuation-ring localizations at all maximal ideals (Prüfer domain) if and only if
polynomial content ideals are multiplicative:
`(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for all `f, g : R[X]`. -/
theorem prueferDomain_iff_gaussContentMultiplicative {R : Type u} [CommRing R] [IsDomain R] :
    (∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) ↔
      ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  constructor
  · intro hR f g
    apply Ideal.eq_of_localization_maximal
    intro M hM
    have : ValuationRing (Localization.AtPrime M) := hR M
    rw [Ideal.map_mul, ← Polynomial.contentIdeal_map_eq_map_contentIdeal,
      ← Polynomial.contentIdeal_map_eq_map_contentIdeal,
      ← Polynomial.contentIdeal_map_eq_map_contentIdeal, Polynomial.map_mul]
    exact contentIdeal_mul_of_isBezout _ _
  · intro hG M hM
    exact valuationRing_of_isLocalRing_of_gaussContent
      (gaussContentMultiplicative_localization M.primeCompl hG)

/-! ### Section 4: Jensen's Ideal-Lattice Distributivity Characterization -/

private theorem valuationRing_of_isLocalRing_of_distributive {V : Type u}
    [CommRing V] [IsDomain V] [IsLocalRing V]
    (hD : ∀ I J K : Ideal V, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) :
    ValuationRing V := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; right; exact dvd_zero y
  by_cases hy : y = 0
  · subst hy; left; exact dvd_zero x
  by_cases hxy : x + y = 0
  · left
    refine ⟨-1, ?_⟩
    have : y = -x := eq_neg_of_add_eq_zero_right hxy
    rw [this]; ring
  set I : Ideal V := Ideal.span {x + y}
  set J : Ideal V := Ideal.span {x}
  set K : Ideal V := Ideal.span {y}
  have hmem : x + y ∈ (I ⊓ J) ⊔ (I ⊓ K) := by
    rw [← hD I J K]
    refine ⟨Ideal.subset_span rfl, ?_⟩
    exact Submodule.add_mem _ (le_sup_left (a := J) (b := K) (Ideal.subset_span rfl))
      (le_sup_right (a := J) (b := K) (Ideal.subset_span rfl))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha.1
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb.1
  have hrs : r + s = 1 := by
    apply mul_left_cancel₀ hxy
    calc (x + y) * (r + s) = (x + y) * r + (x + y) * s := by ring
      _ = a + b := by rw [← hr, ← hs]
      _ = x + y := hab
      _ = (x + y) * 1 := (mul_one _).symm
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hrs ▸ isUnit_one) with hr_unit | hs_unit
  · left
    obtain ⟨w, hw⟩ := hr_unit.exists_left_inv
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ha.2
    refine ⟨w * t - 1, ?_⟩
    calc y = (w * r) * (x + y) - x := by rw [hw]; ring
      _ = w * ((x + y) * r) - x := by ring
      _ = w * (x * t) - x := by rw [← hr, ht]
      _ = x * (w * t - 1) := by ring
  · right
    obtain ⟨w, hw⟩ := hs_unit.exists_left_inv
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hb.2
    refine ⟨w * t - 1, ?_⟩
    calc x = (w * s) * (x + y) - y := by rw [hw]; ring
      _ = w * ((x + y) * s) - y := by ring
      _ = w * (y * t) - y := by rw [← hs, ht]
      _ = y * (w * t - 1) := by ring

/-- A domain has valuation-ring localizations at all maximal ideals (Prüfer domain) if and only if
its lattice of ideals is distributive:
`I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)` for all ideals `I, J, K : Ideal R`. -/
theorem prueferDomain_iff_idealLatticeDistributive {R : Type u} [CommRing R] [IsDomain R] :
    (∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) ↔
      ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  constructor
  · intro hR I J K
    apply Ideal.eq_of_localization_maximal
    intro M hM
    have : ValuationRing (Localization.AtPrime M) := hR M
    set φ := algebraMap R (Localization.AtPrime M)
    rw [IsLocalization.map_inf M.primeCompl, Ideal.map_sup, Ideal.map_sup,
      IsLocalization.map_inf M.primeCompl, IsLocalization.map_inf M.primeCompl]
    rcases (ValuationRing.iff_ideal_total.mp (hR M)).total (J.map φ) (K.map φ) with hJK | hKJ
    · rw [sup_eq_right.mpr hJK, sup_eq_right.mpr (inf_le_inf_left _ hJK)]
    · rw [sup_eq_left.mpr hKJ, sup_eq_left.mpr (inf_le_inf_left _ hKJ)]
  · intro hD M hM
    refine valuationRing_of_isLocalRing_of_distributive ?_
    intro I J K
    rw [← IsLocalization.map_under (M := M.primeCompl) (S := Localization.AtPrime M) I,
      ← IsLocalization.map_under (M := M.primeCompl) (S := Localization.AtPrime M) J,
      ← IsLocalization.map_under (M := M.primeCompl) (S := Localization.AtPrime M) K,
      ← Ideal.map_sup, ← IsLocalization.map_inf M.primeCompl, hD, Ideal.map_sup,
      IsLocalization.map_inf M.primeCompl, IsLocalization.map_inf M.primeCompl]

/-! ### Section 5: The `(I ⊔ J) * (I ⊓ J) = I * J` Characterization -/

private theorem valuationRing_of_isLocalRing_of_sup_mul_inf {V : Type u}
    [CommRing V] [IsDomain V] [IsLocalRing V]
    (hM : ∀ I J : Ideal V, (I ⊔ J) * (I ⊓ J) = I * J) :
    ValuationRing V := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; right; exact dvd_zero y
  by_cases hy : y = 0
  · subst hy; left; exact dvd_zero x
  set I : Ideal V := Ideal.span {x}
  set J : Ideal V := Ideal.span {y}
  have hxy_mem : x * y ∈ I * (I ⊓ J) ⊔ J * (I ⊓ J) := by
    rw [← Ideal.sup_mul, hM I J]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxy_mem
  obtain ⟨z₁, hz₁, rfl⟩ := mem_span_singleton_mul.mp ha
  obtain ⟨z₂, hz₂, rfl⟩ := mem_span_singleton_mul.mp hb
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz₁.2
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hz₂.1
  have hrs : r + s = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero hx hy)
    calc (x * y) * (r + s) = x * (y * r) + y * (x * s) := by ring
      _ = x * z₁ + y * z₂ := by rw [← hr, ← hs]
      _ = x * y := hab
      _ = (x * y) * 1 := (mul_one _).symm
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hrs ▸ isUnit_one) with hr_unit | hs_unit
  · left
    obtain ⟨w, hw⟩ := hr_unit.exists_left_inv
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hz₁.1
    refine ⟨w * t, ?_⟩
    calc y = (w * r) * y := by rw [hw]; ring
      _ = w * (y * r) := by ring
      _ = w * (x * t) := by rw [← hr, ht]
      _ = x * (w * t) := by ring
  · right
    obtain ⟨w, hw⟩ := hs_unit.exists_left_inv
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hz₂.2
    refine ⟨w * t, ?_⟩
    calc x = (w * s) * x := by rw [hw]; ring
      _ = w * (x * s) := by ring
      _ = w * (y * t) := by rw [← hs, ht]
      _ = y * (w * t) := by ring

/-- A domain has valuation-ring localizations at all maximal ideals (Prüfer domain) if and only if
`(I ⊔ J) * (I ⊓ J) = I * J` for all ideals `I, J : Ideal R`. -/
theorem prueferDomain_iff_sup_mul_inf_eq_mul {R : Type u} [CommRing R] [IsDomain R] :
    (∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) ↔
      ∀ I J : Ideal R, (I ⊔ J) * (I ⊓ J) = I * J := by
  constructor
  · intro hR I J
    apply Ideal.eq_of_localization_maximal
    intro M hM
    have : ValuationRing (Localization.AtPrime M) := hR M
    set φ := algebraMap R (Localization.AtPrime M)
    rw [Ideal.map_mul, Ideal.map_sup, IsLocalization.map_inf M.primeCompl, Ideal.map_mul]
    rcases (ValuationRing.iff_ideal_total.mp (hR M)).total (I.map φ) (J.map φ) with hIJ | hJI
    · rw [sup_eq_right.mpr hIJ, inf_eq_left.mpr hIJ, mul_comm]
    · rw [sup_eq_left.mpr hJI, inf_eq_right.mpr hJI]
  · intro hM M hMax
    refine valuationRing_of_isLocalRing_of_sup_mul_inf ?_
    intro I J
    rw [← IsLocalization.map_under (M := M.primeCompl) (S := Localization.AtPrime M) I,
      ← IsLocalization.map_under (M := M.primeCompl) (S := Localization.AtPrime M) J,
      ← Ideal.map_sup, ← IsLocalization.map_inf M.primeCompl, ← Ideal.map_mul, hM, Ideal.map_mul]

/-! ### Section 6: Jensen's Chinese Remainder Theorem Characterization -/

private theorem sup_inf_eq_of_forall_maximal_valuationRing {R : Type u} [CommRing R] [IsDomain R]
    (hR : ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M))
    (I J K : Ideal R) :
    I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
  apply Ideal.eq_of_localization_maximal
  intro M hM
  have : ValuationRing (Localization.AtPrime M) := hR M
  set φ := algebraMap R (Localization.AtPrime M)
  rw [Ideal.map_sup, IsLocalization.map_inf M.primeCompl, IsLocalization.map_inf M.primeCompl,
    Ideal.map_sup, Ideal.map_sup]
  rcases (ValuationRing.iff_ideal_total.mp (hR M)).total (J.map φ) (K.map φ) with hJK | hKJ
  · rw [inf_eq_left.mpr hJK, inf_eq_left.mpr (sup_le_sup_left hJK _)]
  · rw [inf_eq_right.mpr hKJ, inf_eq_right.mpr (sup_le_sup_left hKJ _)]

private theorem sup_finsetInf_eq_of_forall_maximal_valuationRing {R : Type u} {ι : Type v}
    [CommRing R] [IsDomain R]
    (hR : ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M))
    (I : Ideal R) (s : Finset ι) (J : ι → Ideal R) :
    I ⊔ (⨅ i ∈ s, J i) = ⨅ i ∈ s, (I ⊔ J i) := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a t hat ih
  rw [Finset.iInf_insert, Finset.iInf_insert,
    sup_inf_eq_of_forall_maximal_valuationRing hR, ih]

/-- **Jensen's finite Chinese Remainder Theorem for Prüfer domains**: if every maximal-ideal
localization of a domain `R` is a valuation ring, then every finite pairwise-compatible system of
congruences `a i - a j ∈ I i ⊔ I j` (`i, j ∈ s`) admits a simultaneous solution `x ∈ R`. -/
theorem chineseRemainder_finset_of_forall_maximal_valuationRing {R : Type u} {ι : Type v}
    [CommRing R] [IsDomain R]
    (hR : ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M))
    (s : Finset ι) (I : ι → Ideal R) (a : ι → R)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, a i - a j ∈ I i ⊔ I j) :
    ∃ x : R, ∀ i ∈ s, x - a i ∈ I i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert k t hk ih =>
    have hcompat_t : ∀ i ∈ t, ∀ j ∈ t, a i - a j ∈ I i ⊔ I j := fun i hi j hj ↦
      hcompat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy⟩ := ih hcompat_t
    have hyk : y - a k ∈ I k ⊔ (⨅ i ∈ t, I i) := by
      rw [sup_finsetInf_eq_of_forall_maximal_valuationRing hR]
      rw [Submodule.mem_iInf]
      intro i
      rw [Submodule.mem_iInf]
      intro hi
      have h1 : y - a i ∈ I i := hy i hi
      have h2 : a i - a k ∈ I i ⊔ I k :=
        hcompat i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_self k t)
      have hsum : (y - a i) + (a i - a k) ∈ I k ⊔ I i := by
        rw [sup_comm]
        exact Ideal.add_mem _ (Ideal.mem_sup_left h1) h2
      simpa [sub_add_sub_cancel] using hsum
    rw [Submodule.mem_sup] at hyk
    obtain ⟨z, hz, w, hw, hzw⟩ := hyk
    refine ⟨y - w, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · have hsub : (y - w) - a i = z := by
        calc (y - w) - a i = (y - a i) - w := by ring
          _ = (z + w) - w := by rw [← hzw]
          _ = z := by ring
      rwa [hsub]
    · have hw_i : w ∈ I i := by
        simp only [Submodule.mem_iInf] at hw
        exact hw i hit
      have hsub : (y - w) - a i = (y - a i) - w := by ring
      rw [hsub]
      exact Ideal.sub_mem _ (hy i hit) hw_i

/-- **Jensen's Chinese Remainder Theorem characterization of Prüfer domains**: an integral domain
`R` has valuation-ring localizations at all maximal ideals if and only if every
pairwise-compatible system of three ideal congruences in `R` admits a simultaneous solution. -/
theorem prueferDomain_iff_chineseRemainder_three {R : Type u} [CommRing R] [IsDomain R] :
    (∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M)) ↔
      ∀ (I J K : Ideal R) (a b c : R),
        a - b ∈ I ⊔ J → b - c ∈ J ⊔ K → a - c ∈ I ⊔ K →
        ∃ x : R, x - a ∈ I ∧ x - b ∈ J ∧ x - c ∈ K := by
  constructor
  · intro hR I J K a b c hab hbc hac
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hab
    let y : R := a - u
    have hya : y - a ∈ I := by
      have : y - a = -u := by ring
      rw [this]
      exact Submodule.neg_mem I hu
    have hyb : y - b ∈ J := by
      have : y - b = v := by
        calc y - b = (a - b) - u := by ring
          _ = (u + v) - u := by rw [← huv]
          _ = v := by ring
      rwa [this]
    have hyc : y - c ∈ (I ⊓ J) ⊔ K := by
      rw [sup_comm, sup_inf_eq_of_forall_maximal_valuationRing hR]
      constructor
      · have hsum : (y - a) + (a - c) ∈ K ⊔ I := by
          rw [sup_comm]
          exact Ideal.add_mem _ (Ideal.mem_sup_left hya) hac
        simpa [sub_add_sub_cancel] using hsum
      · have hsum : (y - b) + (b - c) ∈ K ⊔ J := by
          rw [sup_comm]
          exact Ideal.add_mem _ (Ideal.mem_sup_left hyb) hbc
        simpa [sub_add_sub_cancel] using hsum
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hyc
    refine ⟨y - w, ?_, ?_, ?_⟩
    · have : (y - w) - a = (y - a) - w := by ring
      rw [this]
      exact Ideal.sub_mem I hya hw.1
    · have : (y - w) - b = (y - b) - w := by ring
      rw [this]
      exact Ideal.sub_mem J hyb hw.2
    · have : (y - w) - c = z := by
        calc (y - w) - c = (y - c) - w := by ring
          _ = (w + z) - w := by rw [← hwz]
          _ = z := by ring
      rwa [this]
  · intro hcrt
    rw [prueferDomain_iff_idealLatticeDistributive]
    intro I J K
    apply le_antisymm
    · intro a ha
      have haI : a ∈ I := ha.1
      have haJK : a ∈ J ⊔ K := ha.2
      have h00 : (0 : R) - 0 ∈ I ⊔ J := by simp
      have h0a_JK : (0 : R) - a ∈ J ⊔ K := by
        simpa using Submodule.neg_mem (J ⊔ K) haJK
      have h0a_IK : (0 : R) - a ∈ I ⊔ K := by
        simpa using Submodule.neg_mem (I ⊔ K) (Ideal.mem_sup_left haI)
      obtain ⟨x, hxI, hxJ, hxK⟩ := hcrt I J K 0 0 a h00 h0a_JK h0a_IK
      have hxI' : x ∈ I := by simpa using hxI
      have hxJ' : x ∈ J := by simpa using hxJ
      have haxI : a - x ∈ I := Ideal.sub_mem I haI hxI'
      have haxK : a - x ∈ K := by
        have h : a - x = -(x - a) := by ring
        rw [h]
        exact Submodule.neg_mem K hxK
      have hsplit : a = x + (a - x) := by ring
      rw [hsplit]
      exact Ideal.add_mem _ (Ideal.mem_sup_left ⟨hxI', hxJ'⟩) (Ideal.mem_sup_right ⟨haxI, haxK⟩)
    · exact sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right)

/-! ### Section 7: TFAE Summary and Concrete Witnesses -/

/-- The five fundamental characterizations of a Prüfer domain are equivalent. -/
theorem prueferDomain_tfae (R : Type u) [CommRing R] [IsDomain R] :
    List.TFAE
      [ ∀ (M : Ideal R) [M.IsMaximal], ValuationRing (Localization.AtPrime M),
        ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal,
        ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K),
        ∀ I J : Ideal R, (I ⊔ J) * (I ⊓ J) = I * J,
        ∀ (I J K : Ideal R) (a b c : R),
          a - b ∈ I ⊔ J → b - c ∈ J ⊔ K → a - c ∈ I ⊔ K →
          ∃ x : R, x - a ∈ I ∧ x - b ∈ J ∧ x - c ∈ K ] := by
  tfae_have 1 ↔ 2 := prueferDomain_iff_gaussContentMultiplicative
  tfae_have 1 ↔ 3 := prueferDomain_iff_idealLatticeDistributive
  tfae_have 1 ↔ 4 := prueferDomain_iff_sup_mul_inf_eq_mul
  tfae_have 1 ↔ 5 := prueferDomain_iff_chineseRemainder_three
  tfae_finish

/-- The ring of integers `ℤ` has valuation-ring localizations at all maximal ideals. -/
theorem forall_maximal_valuationRing_int :
    ∀ (M : Ideal ℤ) [M.IsMaximal], ValuationRing (Localization.AtPrime M) :=
  forall_maximal_valuationRing_of_isBezout

/-- The field of rational numbers `ℚ` has valuation-ring localizations at all maximal ideals. -/
theorem forall_maximal_valuationRing_rat :
    ∀ (M : Ideal ℚ) [M.IsMaximal], ValuationRing (Localization.AtPrime M) :=
  forall_maximal_valuationRing_of_field

/-- The polynomial ring `ℤ[X]` fails the Prüfer valuation-localization property, witnessed by
the ideals `I = (2)` and `J = (X)` failing `(I ⊔ J) * (I ⊓ J) = I * J`. -/
theorem not_forall_maximal_valuationRing_polynomial_int :
    ¬ ∀ (M : Ideal ℤ[X]) [M.IsMaximal], ValuationRing (Localization.AtPrime M) := by
  intro h
  set I : Ideal ℤ[X] := Ideal.span {(C 2 : ℤ[X])}
  set J : Ideal ℤ[X] := Ideal.span {(X : ℤ[X])}
  have hmul : (I ⊔ J) * (I ⊓ J) = I * J := prueferDomain_iff_sup_mul_inf_eq_mul.mp h I J
  have hinf_le : I ⊓ J ≤ Ideal.span {(C 2 * X : ℤ[X])} := by
    intro p hp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp.1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hp.2
    have hq0 : q.coeff 0 = 0 := by
      have h0 : p.coeff 0 = 0 := by rw [hr]; simp
      have h2 : (C (2 : ℤ) * q).coeff 0 = 2 * q.coeff 0 := by simp
      rw [← hq, h0] at h2
      omega
    have hqX : q = X * q.divX := by
      have := Polynomial.X_mul_divX_add q
      rw [hq0, map_zero, add_zero] at this
      exact this.symm
    rw [Ideal.mem_span_singleton]
    refine ⟨q.divX, ?_⟩
    calc p = C 2 * q := hq
      _ = C 2 * (X * q.divX) := congrArg (C 2 * ·) hqX
      _ = C 2 * X * q.divX := by ring
  have hsup_eq : I ⊔ J = Ideal.span ({(C 2 : ℤ[X]), X} : Set ℤ[X]) := by
    rw [← Ideal.span_union, Set.singleton_union]
  have hprod_le : (I ⊔ J) * (I ⊓ J) ≤ Ideal.span ({C 4 * X, C 2 * X ^ 2} : Set ℤ[X]) := by
    rw [Ideal.mul_le]
    intro u hu v hv
    obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp (hsup_eq ▸ hu)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hinf_le hv)
    have huv : u * v = (r * t) * (C 4 * X) + (s * t) * (C 2 * X ^ 2) := by
      have h4 : (C (2 : ℤ) : ℤ[X]) * C 2 = C 4 := by rw [← map_mul]; norm_num
      calc u * v = (r * C 2 + s * X) * (C 2 * X * t) := by rw [← hrs, ht]
        _ = r * t * (C 2 * C 2 * X) + s * t * (C 2 * X ^ 2) := by ring
        _ = r * t * (C 4 * X) + s * t * (C 2 * X ^ 2) := by rw [h4]
    rw [huv]
    exact Ideal.mem_span_pair.mpr ⟨r * t, s * t, rfl⟩
  have hmem : (C 2 * X : ℤ[X]) ∈ Ideal.span ({C 4 * X, C 2 * X ^ 2} : Set ℤ[X]) := by
    apply hprod_le
    rw [hmul]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
  have hcoeff1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hab
  have h1 : (a * (C 4 * X) + b * (C 2 * X ^ 2)).coeff 1 = 4 * a.coeff 0 := by
    have ha : (a * (C 4 * X)).coeff 1 = 4 * a.coeff 0 := by
      have : a * (C 4 * X) = X * (C 4 * a) := by ring
      rw [this, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hb : (b * (C 2 * X ^ 2)).coeff 1 = 0 := by
      have : b * (C 2 * X ^ 2) = X ^ 2 * (C 2 * b) := by ring
      rw [this, Polynomial.coeff_X_pow_mul']
      simp
    rw [Polynomial.coeff_add, ha, hb, add_zero]
  have h2 : (C (2 : ℤ) * X).coeff 1 = 2 := by simp
  rw [h1, h2] at hcoeff1
  omega

/-- Sharpness witness for Jensen's Chinese Remainder Theorem: in `ℤ[X]`, the three ideals
`I = (2 + X)`, `J = (2)`, and `K = (X)` with residues `(0, 0, 2 + X)` are pairwise compatible yet
admit no simultaneous solution `x ∈ ℤ[X]`. -/
theorem exists_crt_three_failure_polynomial_int :
    ∃ (I J K : Ideal ℤ[X]) (a b c : ℤ[X]),
      a - b ∈ I ⊔ J ∧ b - c ∈ J ⊔ K ∧ a - c ∈ I ⊔ K ∧
      ¬ ∃ x : ℤ[X], x - a ∈ I ∧ x - b ∈ J ∧ x - c ∈ K := by
  let p : ℤ[X] := C 2 + X
  refine ⟨Ideal.span {p}, Ideal.span {C 2}, Ideal.span {X}, 0, 0, p, ?_, ?_, ?_, ?_⟩
  · simp
  · have hmem : p ∈ Ideal.span {(C 2 : ℤ[X])} ⊔ Ideal.span {X} :=
      Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
        (Ideal.mem_sup_right (Ideal.subset_span rfl))
    simpa using Submodule.neg_mem _ hmem
  · have hmem : p ∈ Ideal.span {p} ⊔ Ideal.span {X} :=
      Ideal.mem_sup_left (Ideal.subset_span rfl)
    simpa using Submodule.neg_mem _ hmem
  · rintro ⟨x, hxI, hxJ, hxK⟩
    have hxI' : x ∈ Ideal.span {p} := by simpa using hxI
    have hxJ' : x ∈ Ideal.span {(C 2 : ℤ[X])} := by simpa using hxJ
    rw [Ideal.mem_span_singleton] at hxI' hxJ' hxK
    obtain ⟨q, rfl⟩ := hxI'
    obtain ⟨r, hr⟩ := hxJ'
    obtain ⟨s, hs⟩ := hxK
    have hq0 : 2 ∣ q.coeff 0 := by
      have h1 : (p * q).coeff 1 = (C 2 * r).coeff 1 := congr_arg (fun f : ℤ[X] ↦ f.coeff 1) hr
      have hpq1 : (p * q).coeff 1 = 2 * q.coeff 1 + q.coeff 0 := by
        simp [p, add_mul, Polynomial.coeff_X_mul]
      have hcr1 : (C 2 * r).coeff 1 = 2 * r.coeff 1 := by
        simp
      rw [hpq1, hcr1] at h1
      refine ⟨r.coeff 1 - q.coeff 1, ?_⟩
      omega
    have hev0 : (p * q - p).coeff 0 = (X * s).coeff 0 := congr_arg (fun f : ℤ[X] ↦ f.coeff 0) hs
    have hcoeff0 : 2 * q.coeff 0 - 2 = 0 := by
      simpa [p, add_mul, Polynomial.coeff_X_mul] using hev0
    obtain ⟨k, hk⟩ := hq0
    omega

end RingTheory.GaussSymbolicHigman
