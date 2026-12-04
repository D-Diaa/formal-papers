module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# 1-Absorbing Prime and 1-Absorbing Primary Ideals

This module develops the theory of *1-absorbing prime ideals* (Yassine–Nikmehr–Nikandish, 2021)
and *1-absorbing primary ideals* (Badawi–Yetkin Celikel, 2020) of commutative semirings and
commutative rings.

A proper ideal $I$ of a commutative semiring $R$ is:
- **1-absorbing prime** (`PaperLib.Ideal.IsOneAbsorbingPrime`) if whenever nonunits $a, b, c \in R$
  satisfy $abc \in I$, either $ab \in I$ or $c \in I$;
- **1-absorbing primary** (`PaperLib.Ideal.IsOneAbsorbingPrimary`) if whenever nonunits
  $a, b, c \in R$ satisfy $abc \in I$, either $ab \in I$ or $c \in \sqrt{I}$.

While every prime ideal is 1-absorbing prime and every primary ideal is 1-absorbing primary,
strictly non-prime 1-absorbing prime ideals exist in local rings: for example, in a local ring
$(R, \mathfrak{m})$, every proper ideal containing $\mathfrak{m}^2$ is 1-absorbing prime
(specifically $(4) \subset \mathbb{Z}/8\mathbb{Z}$ and
$4\mathbb{Z}_{(2)} \subset \mathbb{Z}_{(2)}$), and every proper ideal of $R$ is 1-absorbing prime
if and only if $\mathfrak{m}^2 = \bot$. Conversely, over any non-local commutative semiring, every
1-absorbing prime ideal collapses to a prime ideal and every 1-absorbing primary ideal collapses
to a primary ideal. Over a Dedekind domain, the nonzero 1-absorbing prime ideals are precisely the
maximal ideals together with (when the domain is local) the square of the unique maximal ideal.

## Main declarations

- `PaperLib.Ideal.IsOneAbsorbingPrime`, `PaperLib.Ideal.isOneAbsorbingPrime_def`,
  `PaperLib.Ideal.isOneAbsorbingPrime_iff`, `PaperLib.Ideal.IsOneAbsorbingPrime.ne_top`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.nontrivial`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.mem_or_mem`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.mul_mem_of_notMem`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_top`,
  `PaperLib.Ideal.not_exists_isOneAbsorbingPrime_of_subsingleton`.
- `PaperLib.Ideal.IsOneAbsorbingPrimary`, `PaperLib.Ideal.isOneAbsorbingPrimary_def`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_iff`, `PaperLib.Ideal.IsOneAbsorbingPrimary.ne_top`,
  `PaperLib.Ideal.IsOneAbsorbingPrimary.nontrivial`,
  `PaperLib.Ideal.IsOneAbsorbingPrimary.mem_or_mem`,
  `PaperLib.Ideal.IsOneAbsorbingPrimary.mul_mem_of_notMem_radical`,
  `PaperLib.Ideal.not_isOneAbsorbingPrimary_top`,
  `PaperLib.Ideal.not_exists_isOneAbsorbingPrimary_of_subsingleton`.
- `PaperLib.Ideal.IsPrime.isOneAbsorbingPrime`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.isOneAbsorbingPrimary`,
  `PaperLib.Ideal.IsPrimary.isOneAbsorbingPrimary`.
- `PaperLib.Ideal.IsOneAbsorbingPrime.comap_equiv`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.map_equiv`,
  `PaperLib.Ideal.isOneAbsorbingPrime_comap_equiv_iff`,
  `PaperLib.Ideal.isOneAbsorbingPrime_map_equiv_iff`,
  `PaperLib.Ideal.IsOneAbsorbingPrimary.comap_equiv`,
  `PaperLib.Ideal.IsOneAbsorbingPrimary.map_equiv`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_comap_equiv_iff`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_map_equiv_iff`.
- `PaperLib.Ideal.IsOneAbsorbingPrimary.isPrime_radical`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.isPrime_radical`,
  `PaperLib.Ideal.IsOneAbsorbingPrimary.minimalPrimes_eq_singleton`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.minimalPrimes_eq_singleton`.
- `PaperLib.Ideal.IsOneAbsorbingPrime.mem_or_le_of_span_mul_le`,
  `PaperLib.Ideal.isOneAbsorbingPrime_iff_span_mul_le`,
  `PaperLib.Ideal.isOneAbsorbingPrime_iff_mul_le`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_iff_mul_le`.
- `PaperLib.Ideal.isOneAbsorbingPrime_of_maximalIdeal_sq_le`,
  `PaperLib.Ideal.isOneAbsorbingPrime_maximalIdeal_sq`,
  `PaperLib.Ideal.isOneAbsorbingPrime_of_maximalIdeal_sq_eq_bot`,
  `PaperLib.Ideal.isOneAbsorbingPrime_iff_ne_top_of_maximalIdeal_sq_eq_bot`,
  `PaperLib.Ideal.forall_isOneAbsorbingPrime_iff_maximalIdeal_pow_two_eq_bot`.
- `PaperLib.Ideal.IsOneAbsorbingPrimary.isPrimary_of_not_isLocalRing`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_iff_isPrimary_of_not_isLocalRing`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.isPrime_of_not_isLocalRing`,
  `PaperLib.Ideal.isOneAbsorbingPrime_iff_isPrime_of_not_isLocalRing`.
- `PaperLib.Ideal.IsOneAbsorbingPrime.exists_isMaximal_eq_or_eq_sq`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.eq_bot_or_exists_isMaximal_eq_or_eq_sq`,
  `PaperLib.Ideal.isOneAbsorbingPrime_iff_of_isDedekindDomain`,
  `PaperLib.Ideal.isOneAbsorbingPrime_iff_isMaximal_of_not_isLocalRing`,
  `PaperLib.Ideal.isOneAbsorbingPrime_iff_eq_maximalIdeal_or_sq`.
- `PaperLib.Ideal.isOneAbsorbingPrime_span_four_zmod_eight`,
  `PaperLib.Ideal.not_isPrime_span_four_zmod_eight`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_bot_zmod_eight`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_bot_zmod_eight`,
  `PaperLib.Ideal.instIsPrimeSpanTwoInt`,
  `PaperLib.Ideal.isOneAbsorbingPrime_maximalIdeal_sq_locAtTwo`,
  `PaperLib.Ideal.isPrimary_span_four_int`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_span_four_int`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_span_four_int`.
-/

public section

open Ideal

namespace PaperLib.Ideal

/-! ### 1. Definitions and Basic API over Commutative Semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A proper ideal `I` of a commutative semiring `R` is a *1-absorbing prime ideal*
(Yassine–Nikmehr–Nikandish, 2021) if whenever nonunits `a, b, c : R` satisfy `a * b * c ∈ I`,
either `a * b ∈ I` or `c ∈ I`. -/
def IsOneAbsorbingPrime (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b c : R⦄, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c → a * b * c ∈ I → a * b ∈ I ∨ c ∈ I

/-- Definitional unfolding of `PaperLib.Ideal.IsOneAbsorbingPrime`. -/
lemma isOneAbsorbingPrime_def (I : Ideal R) :
    IsOneAbsorbingPrime I =
      (I ≠ ⊤ ∧
        ∀ ⦃a b c : R⦄, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c → a * b * c ∈ I → a * b ∈ I ∨ c ∈ I) := by
  rfl

/-- Logical characterization of `PaperLib.Ideal.IsOneAbsorbingPrime`. -/
theorem isOneAbsorbingPrime_iff {I : Ideal R} :
    IsOneAbsorbingPrime I ↔
      I ≠ ⊤ ∧
        ∀ ⦃a b c : R⦄, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c → a * b * c ∈ I → a * b ∈ I ∨ c ∈ I :=
  Iff.rfl

/-- Every 1-absorbing prime ideal is a proper ideal. -/
theorem IsOneAbsorbingPrime.ne_top {I : Ideal R} (hI : IsOneAbsorbingPrime I) : I ≠ ⊤ :=
  hI.1

/-- A commutative semiring admitting a 1-absorbing prime ideal is nontrivial. -/
theorem IsOneAbsorbingPrime.nontrivial {I : Ideal R} (hI : IsOneAbsorbingPrime I) : Nontrivial R :=
  (subsingleton_or_nontrivial R).resolve_left fun _ ↦ hI.ne_top (Subsingleton.elim _ _)

/-- Triple nonunit product absorption for a 1-absorbing prime ideal. -/
theorem IsOneAbsorbingPrime.mem_or_mem {I : Ideal R} (hI : IsOneAbsorbingPrime I) {a b c : R}
    (ha : ¬IsUnit a) (hb : ¬IsUnit b) (hc : ¬IsUnit c) (habc : a * b * c ∈ I) :
    a * b ∈ I ∨ c ∈ I :=
  hI.2 ha hb hc habc

/-- If `I` is 1-absorbing prime, `a` and `b` are nonunits, `a * b * c ∈ I`, and `c ∉ I`, then
`a * b ∈ I` (without assuming `c` is a nonunit). -/
theorem IsOneAbsorbingPrime.mul_mem_of_notMem {I : Ideal R} (hI : IsOneAbsorbingPrime I)
    {a b c : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b) (habc : a * b * c ∈ I) (hcI : c ∉ I) :
    a * b ∈ I := by
  by_cases hc : IsUnit c
  · obtain ⟨u, rfl⟩ := hc
    simpa using I.mul_mem_right (↑u⁻¹) habc
  · exact (hI.mem_or_mem ha hb hc habc).resolve_right hcI

/-- The improper ideal `⊤` is not 1-absorbing prime. -/
@[simp]
theorem not_isOneAbsorbingPrime_top : ¬IsOneAbsorbingPrime (⊤ : Ideal R) :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton commutative semiring has no 1-absorbing prime ideals. -/
theorem not_exists_isOneAbsorbingPrime_of_subsingleton [Subsingleton R] :
    ¬∃ I : Ideal R, IsOneAbsorbingPrime I :=
  fun ⟨I, hI⟩ ↦ hI.ne_top (Subsingleton.elim I ⊤)

/-- A proper ideal `I` of a commutative semiring `R` is a *1-absorbing primary ideal*
(Badawi–Yetkin Celikel, 2020) if whenever nonunits `a, b, c : R` satisfy `a * b * c ∈ I`,
either `a * b ∈ I` or `c ∈ I.radical`. -/
def IsOneAbsorbingPrimary (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧
    ∀ ⦃a b c : R⦄, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c → a * b * c ∈ I →
      a * b ∈ I ∨ c ∈ I.radical

/-- Definitional unfolding of `PaperLib.Ideal.IsOneAbsorbingPrimary`. -/
lemma isOneAbsorbingPrimary_def (I : Ideal R) :
    IsOneAbsorbingPrimary I =
      (I ≠ ⊤ ∧
        ∀ ⦃a b c : R⦄, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c → a * b * c ∈ I →
          a * b ∈ I ∨ c ∈ I.radical) := by
  rfl

/-- Logical characterization of `PaperLib.Ideal.IsOneAbsorbingPrimary`. -/
theorem isOneAbsorbingPrimary_iff {I : Ideal R} :
    IsOneAbsorbingPrimary I ↔
      I ≠ ⊤ ∧
        ∀ ⦃a b c : R⦄, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c → a * b * c ∈ I →
          a * b ∈ I ∨ c ∈ I.radical :=
  Iff.rfl

/-- Every 1-absorbing primary ideal is a proper ideal. -/
theorem IsOneAbsorbingPrimary.ne_top {I : Ideal R} (hI : IsOneAbsorbingPrimary I) : I ≠ ⊤ :=
  hI.1

/-- A commutative semiring admitting a 1-absorbing primary ideal is nontrivial. -/
theorem IsOneAbsorbingPrimary.nontrivial {I : Ideal R} (hI : IsOneAbsorbingPrimary I) :
    Nontrivial R :=
  (subsingleton_or_nontrivial R).resolve_left fun _ ↦ hI.ne_top (Subsingleton.elim _ _)

/-- Triple nonunit product absorption for a 1-absorbing primary ideal. -/
theorem IsOneAbsorbingPrimary.mem_or_mem {I : Ideal R} (hI : IsOneAbsorbingPrimary I) {a b c : R}
    (ha : ¬IsUnit a) (hb : ¬IsUnit b) (hc : ¬IsUnit c) (habc : a * b * c ∈ I) :
    a * b ∈ I ∨ c ∈ I.radical :=
  hI.2 ha hb hc habc

/-- If `I` is 1-absorbing primary, `a` and `b` are nonunits, `a * b * c ∈ I`, and `c ∉ I.radical`,
then `a * b ∈ I` (without assuming `c` is a nonunit). -/
theorem IsOneAbsorbingPrimary.mul_mem_of_notMem_radical {I : Ideal R}
    (hI : IsOneAbsorbingPrimary I) {a b c : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b)
    (habc : a * b * c ∈ I) (hcI : c ∉ I.radical) : a * b ∈ I := by
  by_cases hc : IsUnit c
  · obtain ⟨u, rfl⟩ := hc
    simpa using I.mul_mem_right (↑u⁻¹) habc
  · exact (hI.mem_or_mem ha hb hc habc).resolve_right hcI

/-- The improper ideal `⊤` is not 1-absorbing primary. -/
@[simp]
theorem not_isOneAbsorbingPrimary_top : ¬IsOneAbsorbingPrimary (⊤ : Ideal R) :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton commutative semiring has no 1-absorbing primary ideals. -/
theorem not_exists_isOneAbsorbingPrimary_of_subsingleton [Subsingleton R] :
    ¬∃ I : Ideal R, IsOneAbsorbingPrimary I :=
  fun ⟨I, hI⟩ ↦ hI.ne_top (Subsingleton.elim I ⊤)

/-- Every prime ideal of a commutative semiring is 1-absorbing prime. -/
theorem IsPrime.isOneAbsorbingPrime {I : Ideal R} (hI : I.IsPrime) : IsOneAbsorbingPrime I :=
  ⟨hI.ne_top, fun _ _ _ _ _ _ habc ↦ hI.mem_or_mem habc⟩

/-- Every 1-absorbing prime ideal of a commutative semiring is 1-absorbing primary. -/
theorem IsOneAbsorbingPrime.isOneAbsorbingPrimary {I : Ideal R} (hI : IsOneAbsorbingPrime I) :
    IsOneAbsorbingPrimary I :=
  ⟨hI.ne_top, fun _ _ _ ha hb hc habc ↦
    (hI.mem_or_mem ha hb hc habc).imp_right fun hcI ↦ le_radical hcI⟩

/-- Every primary ideal of a commutative semiring is 1-absorbing primary. -/
theorem IsPrimary.isOneAbsorbingPrimary {I : Ideal R} (hI : I.IsPrimary) :
    IsOneAbsorbingPrimary I :=
  ⟨(isPrimary_iff.mp hI).1, fun _ _ _ _ _ _ habc ↦ (isPrimary_iff.mp hI).2 habc⟩

end CommSemiring

/-! ### 2. Ring-Equivalence Transfers -/

section RingEquiv

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Pulling back a 1-absorbing prime ideal along a ring isomorphism preserves the 1-absorbing
prime property. -/
theorem IsOneAbsorbingPrime.comap_equiv {J : Ideal S} (hJ : IsOneAbsorbingPrime J) (e : R ≃+* S) :
    IsOneAbsorbingPrime (J.comap e) := by
  refine ⟨comap_ne_top e hJ.ne_top, fun a b c ha hb hc habc ↦ ?_⟩
  have ha' : ¬IsUnit (e a) := fun hu ↦ ha (e.symm_apply_apply a ▸ hu.map (e.symm : S →+* R))
  have hb' : ¬IsUnit (e b) := fun hu ↦ hb (e.symm_apply_apply b ▸ hu.map (e.symm : S →+* R))
  have hc' : ¬IsUnit (e c) := fun hu ↦ hc (e.symm_apply_apply c ▸ hu.map (e.symm : S →+* R))
  have habc' : e a * e b * e c ∈ J := by simpa [mem_comap, map_mul] using habc
  simpa [mem_comap, map_mul] using hJ.mem_or_mem ha' hb' hc' habc'

/-- Pushing forward a 1-absorbing prime ideal along a ring isomorphism preserves the 1-absorbing
prime property. -/
theorem IsOneAbsorbingPrime.map_equiv {I : Ideal R} (hI : IsOneAbsorbingPrime I) (e : R ≃+* S) :
    IsOneAbsorbingPrime (I.map e) :=
  comap_symm e ▸ hI.comap_equiv e.symm

/-- Preimage of an ideal under a ring isomorphism is 1-absorbing prime iff the ideal is. -/
@[simp]
theorem isOneAbsorbingPrime_comap_equiv_iff (e : R ≃+* S) {J : Ideal S} :
    IsOneAbsorbingPrime (J.comap e) ↔ IsOneAbsorbingPrime J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_equiv e⟩
  have hJ : (J.comap e).comap e.symm = J := by
    ext x
    simp only [mem_comap, RingEquiv.apply_symm_apply]
  exact hJ ▸ h.comap_equiv e.symm

/-- Image of an ideal under a ring isomorphism is 1-absorbing prime iff the ideal is. -/
@[simp]
theorem isOneAbsorbingPrime_map_equiv_iff (e : R ≃+* S) {I : Ideal R} :
    IsOneAbsorbingPrime (I.map e) ↔ IsOneAbsorbingPrime I := by
  rw [← comap_symm, isOneAbsorbingPrime_comap_equiv_iff]

/-- Pulling back a 1-absorbing primary ideal along a ring isomorphism preserves the 1-absorbing
primary property. -/
theorem IsOneAbsorbingPrimary.comap_equiv {J : Ideal S} (hJ : IsOneAbsorbingPrimary J)
    (e : R ≃+* S) : IsOneAbsorbingPrimary (J.comap e) := by
  refine ⟨comap_ne_top e hJ.ne_top, fun a b c ha hb hc habc ↦ ?_⟩
  have ha' : ¬IsUnit (e a) := fun hu ↦ ha (e.symm_apply_apply a ▸ hu.map (e.symm : S →+* R))
  have hb' : ¬IsUnit (e b) := fun hu ↦ hb (e.symm_apply_apply b ▸ hu.map (e.symm : S →+* R))
  have hc' : ¬IsUnit (e c) := fun hu ↦ hc (e.symm_apply_apply c ▸ hu.map (e.symm : S →+* R))
  have habc' : e a * e b * e c ∈ J := by simpa [mem_comap, map_mul] using habc
  rcases hJ.mem_or_mem ha' hb' hc' habc' with hab | ⟨n, hcn⟩
  · exact Or.inl (by simpa [mem_comap, map_mul] using hab)
  · exact Or.inr ⟨n, by simpa [mem_comap, map_pow] using hcn⟩

/-- Pushing forward a 1-absorbing primary ideal along a ring isomorphism preserves the 1-absorbing
primary property. -/
theorem IsOneAbsorbingPrimary.map_equiv {I : Ideal R} (hI : IsOneAbsorbingPrimary I) (e : R ≃+* S) :
    IsOneAbsorbingPrimary (I.map e) :=
  comap_symm e ▸ hI.comap_equiv e.symm

/-- Preimage of an ideal under a ring isomorphism is 1-absorbing primary iff the ideal is. -/
@[simp]
theorem isOneAbsorbingPrimary_comap_equiv_iff (e : R ≃+* S) {J : Ideal S} :
    IsOneAbsorbingPrimary (J.comap e) ↔ IsOneAbsorbingPrimary J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_equiv e⟩
  have hJ : (J.comap e).comap e.symm = J := by
    ext x
    simp only [mem_comap, RingEquiv.apply_symm_apply]
  exact hJ ▸ h.comap_equiv e.symm

/-- Image of an ideal under a ring isomorphism is 1-absorbing primary iff the ideal is. -/
@[simp]
theorem isOneAbsorbingPrimary_map_equiv_iff (e : R ≃+* S) {I : Ideal R} :
    IsOneAbsorbingPrimary (I.map e) ↔ IsOneAbsorbingPrimary I := by
  rw [← comap_symm, isOneAbsorbingPrimary_comap_equiv_iff]

end RingEquiv

/-! ### 3. Radical Primality, Minimal Primes, and Ideal-Product Characterizations -/

section RadicalAndProducts

variable {R : Type*} [CommSemiring R]

/-- The radical of any 1-absorbing primary ideal in a commutative semiring is a prime ideal
(Badawi–Yetkin Celikel, 2020). -/
theorem IsOneAbsorbingPrimary.isPrime_radical {I : Ideal R} (hI : IsOneAbsorbingPrimary I) :
    I.radical.IsPrime := by
  refine ⟨mt radical_eq_top.mp hI.ne_top, fun {a b} hab ↦ ?_⟩
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    exact Or.inr (by simpa using I.radical.mul_mem_left (↑u⁻¹) hab)
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    exact Or.inl (by simpa using I.radical.mul_mem_right (↑u⁻¹) hab)
  obtain ⟨n, hn⟩ := hab
  let m := n + 1
  have hm_ne : m ≠ 0 := Nat.succ_ne_zero n
  have h2m_ne : m + m ≠ 0 := by omega
  have hmI : (a * b) ^ m ∈ I := by
    rw [pow_succ]
    exact I.mul_mem_right (a * b) hn
  have habc : a ^ m * a ^ m * b ^ (m + m) ∈ I := by
    have hsq : (a * b) ^ m * (a * b) ^ m ∈ I := I.mul_mem_right ((a * b) ^ m) hmI
    convert hsq using 1
    rw [pow_add, mul_pow]
    ring
  have ha' : ¬IsUnit (a ^ m) := mt (isUnit_pow_iff hm_ne).mp ha
  have hb' : ¬IsUnit (b ^ (m + m)) := mt (isUnit_pow_iff h2m_ne).mp hb
  rcases hI.mem_or_mem ha' ha' hb' habc with ha2 | hb2
  · exact Or.inl ⟨m + m, by rwa [pow_add]⟩
  · obtain ⟨k, hk⟩ := hb2
    exact Or.inr ⟨(m + m) * k, by rwa [pow_mul]⟩

/-- The radical of any 1-absorbing prime ideal in a commutative semiring is a prime ideal
(Yassine–Nikmehr–Nikandish, 2021). -/
theorem IsOneAbsorbingPrime.isPrime_radical {I : Ideal R} (hI : IsOneAbsorbingPrime I) :
    I.radical.IsPrime :=
  hI.isOneAbsorbingPrimary.isPrime_radical

/-- A 1-absorbing primary ideal has `I.radical` as its unique minimal prime over `I`. -/
theorem IsOneAbsorbingPrimary.minimalPrimes_eq_singleton {I : Ideal R}
    (hI : IsOneAbsorbingPrimary I) : I.minimalPrimes = {I.radical} := by
  have : I.radical.IsPrime := hI.isPrime_radical
  rw [← I.radical_minimalPrimes]
  exact minimalPrimes_eq_subsingleton_self

/-- A 1-absorbing prime ideal has `I.radical` as its unique minimal prime over `I`. -/
theorem IsOneAbsorbingPrime.minimalPrimes_eq_singleton {I : Ideal R} (hI : IsOneAbsorbingPrime I) :
    I.minimalPrimes = {I.radical} :=
  hI.isOneAbsorbingPrimary.minimalPrimes_eq_singleton

private lemma forall_nonunit_mul_mem_iff_mul_le {I J : Ideal R} :
    (∀ ⦃a b c : R⦄, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c → a * b * c ∈ I → a * b ∈ I ∨ c ∈ J) ↔
      ∀ ⦃I₁ I₂ I₃ : Ideal R⦄, I₁ ≠ ⊤ → I₂ ≠ ⊤ → I₃ ≠ ⊤ →
        I₁ * I₂ * I₃ ≤ I → I₁ * I₂ ≤ I ∨ I₃ ≤ J := by
  constructor
  · intro habsorb I₁ I₂ I₃ h₁ h₂ h₃ hle
    rw [or_iff_not_imp_right]
    intro h₃J
    obtain ⟨c, hc₃, hcJ⟩ := Set.not_subset.mp h₃J
    have hc : ¬IsUnit c := fun hu ↦ h₃ (I₃.eq_top_of_isUnit_mem hc₃ hu)
    refine mul_le.mpr fun a ha₁ b hb₂ ↦ ?_
    have ha : ¬IsUnit a := fun hu ↦ h₁ (I₁.eq_top_of_isUnit_mem ha₁ hu)
    have hb : ¬IsUnit b := fun hu ↦ h₂ (I₂.eq_top_of_isUnit_mem hb₂ hu)
    exact (habsorb ha hb hc (hle (mul_mem_mul (mul_mem_mul ha₁ hb₂) hc₃))).resolve_right hcJ
  · intro hmul a b c ha hb hc habc
    have h₁ : span {a} ≠ ⊤ := mt span_singleton_eq_top.mp ha
    have h₂ : span {b} ≠ ⊤ := mt span_singleton_eq_top.mp hb
    have h₃ : span {c} ≠ ⊤ := mt span_singleton_eq_top.mp hc
    have hle : span {a} * span {b} * span {c} ≤ I := by
      rwa [span_singleton_mul_span_singleton, span_singleton_mul_span_singleton,
        span_singleton_le_iff_mem]
    rcases hmul h₁ h₂ h₃ hle with hab | hcJ
    · rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem] at hab
      exact Or.inl hab
    · rw [span_singleton_le_iff_mem] at hcJ
      exact Or.inr hcJ

/-- If `I` is a 1-absorbing prime ideal of a commutative semiring `R`, `a, b : R` are nonunits,
`J ≠ ⊤` is a proper ideal, and `span {a * b} * J ≤ I`, then `a * b ∈ I` or `J ≤ I`. -/
theorem IsOneAbsorbingPrime.mem_or_le_of_span_mul_le {I J : Ideal R}
    (hI : IsOneAbsorbingPrime I) {a b : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b) (hJ : J ≠ ⊤)
    (hle : span {a * b} * J ≤ I) : a * b ∈ I ∨ J ≤ I := by
  rw [or_iff_not_imp_right]
  intro hJI
  obtain ⟨c, hcJ, hcI⟩ := Set.not_subset.mp hJI
  have hc : ¬IsUnit c := fun hu ↦ hJ (J.eq_top_of_isUnit_mem hcJ hu)
  exact (hI.mem_or_mem ha hb hc
    (hle (mul_mem_mul (mem_span_singleton_self (a * b)) hcJ))).resolve_right hcI

/-- Mixed element-ideal product characterization of 1-absorbing prime ideals: an ideal `I` of a
commutative semiring `R` is 1-absorbing prime if and only if `I` is proper and for all nonunits
`a, b : R` and proper ideals `J ≠ ⊤`, `span {a * b} * J ≤ I` implies `a * b ∈ I` or `J ≤ I`. -/
theorem isOneAbsorbingPrime_iff_span_mul_le {I : Ideal R} :
    IsOneAbsorbingPrime I ↔
      I ≠ ⊤ ∧ ∀ ⦃a b : R⦄ ⦃J : Ideal R⦄, ¬IsUnit a → ¬IsUnit b → J ≠ ⊤ →
        span {a * b} * J ≤ I → a * b ∈ I ∨ J ≤ I := by
  refine ⟨fun hI ↦ ⟨hI.ne_top, fun a b J ha hb hJ hle ↦
      hI.mem_or_le_of_span_mul_le ha hb hJ hle⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun a b c ha hb hc habc ↦ ?_⟩⟩
  have hJ : span {c} ≠ ⊤ := mt span_singleton_eq_top.mp hc
  have hle : span {a * b} * span {c} ≤ I := by
    rwa [span_singleton_mul_span_singleton, span_singleton_le_iff_mem]
  exact (h ha hb hJ hle).imp_right (span_singleton_le_iff_mem I).mp

/-- Ideal-product characterization of 1-absorbing prime ideals (Yassine–Nikmehr–Nikandish, 2021):
an ideal `I` of a commutative semiring `R` is 1-absorbing prime if and only if `I` is proper and
for all proper ideals `I₁, I₂, I₃` of `R`, `I₁ * I₂ * I₃ ≤ I` implies `I₁ * I₂ ≤ I` or `I₃ ≤ I`. -/
theorem isOneAbsorbingPrime_iff_mul_le {I : Ideal R} :
    IsOneAbsorbingPrime I ↔
      I ≠ ⊤ ∧ ∀ ⦃I₁ I₂ I₃ : Ideal R⦄, I₁ ≠ ⊤ → I₂ ≠ ⊤ → I₃ ≠ ⊤ →
        I₁ * I₂ * I₃ ≤ I → I₁ * I₂ ≤ I ∨ I₃ ≤ I :=
  and_congr_right' forall_nonunit_mul_mem_iff_mul_le

/-- Ideal-product characterization of 1-absorbing primary ideals (Badawi–Yetkin Celikel, 2020):
an ideal `I` of a commutative semiring `R` is 1-absorbing primary if and only if `I` is proper and
for all proper ideals `I₁, I₂, I₃` of `R`, `I₁ * I₂ * I₃ ≤ I` implies `I₁ * I₂ ≤ I` or
`I₃ ≤ I.radical`. -/
theorem isOneAbsorbingPrimary_iff_mul_le {I : Ideal R} :
    IsOneAbsorbingPrimary I ↔
      I ≠ ⊤ ∧ ∀ ⦃I₁ I₂ I₃ : Ideal R⦄, I₁ ≠ ⊤ → I₂ ≠ ⊤ → I₃ ≠ ⊤ →
        I₁ * I₂ * I₃ ≤ I → I₁ * I₂ ≤ I ∨ I₃ ≤ I.radical :=
  and_congr_right' forall_nonunit_mul_mem_iff_mul_le

end RadicalAndProducts

/-! ### 4. Local Sufficiency and Non-Local Collapse -/

section LocalSufficiency

variable {R : Type*} [CommSemiring R] [IsLocalRing R]

/-- In a local commutative semiring `(R, 𝔪)`, every proper ideal `I` containing `𝔪 ^ 2` is
1-absorbing prime. -/
theorem isOneAbsorbingPrime_of_maximalIdeal_sq_le {I : Ideal R}
    (hM : IsLocalRing.maximalIdeal R ^ 2 ≤ I) (hI : I ≠ ⊤) : IsOneAbsorbingPrime I := by
  refine ⟨hI, fun a b _ ha hb _ _ ↦ Or.inl (hM ?_)⟩
  rw [sq]
  exact mul_mem_mul ((IsLocalRing.mem_maximalIdeal a).mpr ha)
    ((IsLocalRing.mem_maximalIdeal b).mpr hb)

/-- In any local commutative semiring `(R, 𝔪)`, the square `𝔪 ^ 2` of the maximal ideal is
1-absorbing prime. -/
theorem isOneAbsorbingPrime_maximalIdeal_sq :
    IsOneAbsorbingPrime (IsLocalRing.maximalIdeal R ^ 2) :=
  isOneAbsorbingPrime_of_maximalIdeal_sq_le le_rfl
    (fun h ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (top_le_iff.mp (h ▸ pow_le_self (by decide : 2 ≠ 0))))

/-- In a local commutative semiring `(R, 𝔪)` with `𝔪 ^ 2 = ⊥`, every proper ideal `I` is
1-absorbing prime. -/
theorem isOneAbsorbingPrime_of_maximalIdeal_sq_eq_bot {I : Ideal R}
    (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥) (hI : I ≠ ⊤) : IsOneAbsorbingPrime I :=
  isOneAbsorbingPrime_of_maximalIdeal_sq_le (hM.le.trans bot_le) hI

/-- In a local commutative semiring `(R, 𝔪)` with `𝔪 ^ 2 = ⊥`, an ideal `I` is 1-absorbing prime
if and only if `I ≠ ⊤`. -/
theorem isOneAbsorbingPrime_iff_ne_top_of_maximalIdeal_sq_eq_bot {I : Ideal R}
    (hM : IsLocalRing.maximalIdeal R ^ 2 = ⊥) : IsOneAbsorbingPrime I ↔ I ≠ ⊤ :=
  ⟨IsOneAbsorbingPrime.ne_top, isOneAbsorbingPrime_of_maximalIdeal_sq_eq_bot hM⟩

end LocalSufficiency

section LocalCommRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- In a local commutative ring `(R, 𝔪)`, every proper ideal of `R` is 1-absorbing prime if and
only if `𝔪 ^ 2 = ⊥`. -/
theorem forall_isOneAbsorbingPrime_iff_maximalIdeal_pow_two_eq_bot :
    (∀ I : Ideal R, I ≠ ⊤ → IsOneAbsorbingPrime I) ↔
      IsLocalRing.maximalIdeal R ^ 2 = ⊥ := by
  refine ⟨fun h ↦ ?_, fun hM _ hI ↦ isOneAbsorbingPrime_of_maximalIdeal_sq_eq_bot hM hI⟩
  have hcube : ∀ a b c : R, a ∈ IsLocalRing.maximalIdeal R →
      b ∈ IsLocalRing.maximalIdeal R → c ∈ IsLocalRing.maximalIdeal R → a * b * c = 0 := by
    intro a b c ha hb hc
    have ha_nu : ¬IsUnit a := (IsLocalRing.mem_maximalIdeal a).mp ha
    have hb_nu : ¬IsUnit b := (IsLocalRing.mem_maximalIdeal b).mp hb
    have hc_nu : ¬IsUnit c := (IsLocalRing.mem_maximalIdeal c).mp hc
    have habcM : a * b * c ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.maximalIdeal R).mul_mem_right c
        ((IsLocalRing.maximalIdeal R).mul_mem_right b ha)
    have hne : span {a * b * c} ≠ ⊤ := fun htop ↦
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (top_le_iff.mp (htop ▸ (span_singleton_le_iff_mem _).mpr habcM))
    rcases (h _ hne).mem_or_mem ha_nu hb_nu hc_nu (mem_span_singleton_self _) with hab | hc'
    · obtain ⟨r, hr⟩ := mem_span_singleton'.mp hab
      have hrc_nu : ¬IsUnit (r * c) :=
        (IsLocalRing.mem_maximalIdeal (r * c)).mp
          ((IsLocalRing.maximalIdeal R).mul_mem_left r hc)
      obtain ⟨u, hu⟩ :=
        (IsLocalRing.isUnit_or_isUnit_one_sub_self (r * c)).resolve_left hrc_nu
      have h0 : a * b * (1 - r * c) = 0 := by
        calc a * b * (1 - r * c) = a * b - r * (a * b * c) := by ring
          _ = 0 := by rw [hr, sub_self]
      have hab0 : a * b = 0 := by
        calc a * b = a * b * (1 - r * c) * ↑u⁻¹ := by rw [← hu, Units.mul_inv_cancel_right]
          _ = 0 := by rw [h0, zero_mul]
      rw [hab0, zero_mul]
    · obtain ⟨r, hr⟩ := mem_span_singleton'.mp hc'
      have hrab_nu : ¬IsUnit (r * (a * b)) :=
        (IsLocalRing.mem_maximalIdeal (r * (a * b))).mp
          ((IsLocalRing.maximalIdeal R).mul_mem_left r
            ((IsLocalRing.maximalIdeal R).mul_mem_right b ha))
      obtain ⟨u, hu⟩ :=
        (IsLocalRing.isUnit_or_isUnit_one_sub_self (r * (a * b))).resolve_left hrab_nu
      have h0 : c * (1 - r * (a * b)) = 0 := by
        calc c * (1 - r * (a * b)) = c - r * (a * b * c) := by ring
          _ = 0 := by rw [hr, sub_self]
      have hc0 : c = 0 := by
        calc c = c * (1 - r * (a * b)) * ↑u⁻¹ := by rw [← hu, Units.mul_inv_cancel_right]
          _ = 0 := by rw [h0, zero_mul]
      rw [hc0, mul_zero]
  rw [eq_bot_iff, sq, mul_le]
  intro x hx y hy
  rw [Submodule.mem_bot]
  have hx_nu : ¬IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp hx
  have hy_nu : ¬IsUnit y := (IsLocalRing.mem_maximalIdeal y).mp hy
  rcases (h ⊥ bot_ne_top).mem_or_mem hx_nu hy_nu hx_nu
      (by rw [mem_bot]; exact hcube x y x hx hy hx) with hxy | hx0
  · exact mem_bot.mp hxy
  · rw [mem_bot.mp hx0, zero_mul]

end LocalCommRing

section NonLocalCollapse

variable {R : Type*} [CommSemiring R]

private lemma exists_add_eq_one_not_isUnit_of_not_isLocalRing [Nontrivial R]
    (hloc : ¬IsLocalRing R) : ∃ x y : R, x + y = 1 ∧ ¬IsUnit x ∧ ¬IsUnit y := by
  by_contra! H
  exact hloc ⟨fun {x y} hxy ↦ or_iff_not_imp_left.mpr (H x y hxy)⟩

private lemma mem_left_of_mul_mem_of_not_isLocalRing {I J : Ideal R} (hIJ : I ≤ J) (hI_ne : I ≠ ⊤)
    (hloc : ¬IsLocalRing R)
    (habsorb : ∀ ⦃x y z : R⦄, ¬IsUnit x → ¬IsUnit y → ¬IsUnit z → x * y * z ∈ I →
      x * y ∈ I ∨ z ∈ J)
    {a b : R} (hab : a * b ∈ I) (hbJ : b ∉ J) : a ∈ I := by
  have : Nontrivial R :=
    (subsingleton_or_nontrivial R).resolve_left fun _ ↦ hI_ne (Subsingleton.elim _ _)
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    exact (hbJ (hIJ (by simpa using I.mul_mem_left (↑u⁻¹) hab))).elim
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    simpa using I.mul_mem_right (↑u⁻¹) hab
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_add_eq_one_not_isUnit_of_not_isLocalRing hloc
  have hxa : x * a ∈ I :=
    (habsorb hx ha hb (mul_assoc x a b ▸ I.mul_mem_left x hab)).resolve_right hbJ
  have hya : y * a ∈ I :=
    (habsorb hy ha hb (mul_assoc y a b ▸ I.mul_mem_left y hab)).resolve_right hbJ
  simpa [← add_mul, hxy] using I.add_mem hxa hya

/-- Over a non-local commutative semiring, every 1-absorbing primary ideal is primary
(Badawi–Yetkin Celikel, 2020). -/
theorem IsOneAbsorbingPrimary.isPrimary_of_not_isLocalRing {I : Ideal R}
    (hI : IsOneAbsorbingPrimary I) (hloc : ¬IsLocalRing R) : I.IsPrimary :=
  isPrimary_iff.mpr ⟨hI.ne_top, fun {_ _} hab ↦ or_iff_not_imp_right.mpr
    (mem_left_of_mul_mem_of_not_isLocalRing le_radical hI.ne_top hloc hI.2 hab)⟩

/-- Over a non-local commutative semiring, an ideal is 1-absorbing primary if and only if it is
primary. -/
theorem isOneAbsorbingPrimary_iff_isPrimary_of_not_isLocalRing {I : Ideal R}
    (hloc : ¬IsLocalRing R) : IsOneAbsorbingPrimary I ↔ I.IsPrimary :=
  ⟨fun hI ↦ hI.isPrimary_of_not_isLocalRing hloc, IsPrimary.isOneAbsorbingPrimary⟩

/-- Over a non-local commutative semiring, every 1-absorbing prime ideal is prime
(Yassine–Nikmehr–Nikandish, 2021). -/
theorem IsOneAbsorbingPrime.isPrime_of_not_isLocalRing {I : Ideal R} (hI : IsOneAbsorbingPrime I)
    (hloc : ¬IsLocalRing R) : I.IsPrime :=
  ⟨hI.ne_top, fun {_ _} hab ↦ or_iff_not_imp_right.mpr
    (mem_left_of_mul_mem_of_not_isLocalRing le_rfl hI.ne_top hloc hI.2 hab)⟩

/-- Over a non-local commutative semiring, an ideal is 1-absorbing prime if and only if it is
prime. -/
theorem isOneAbsorbingPrime_iff_isPrime_of_not_isLocalRing {I : Ideal R} (hloc : ¬IsLocalRing R) :
    IsOneAbsorbingPrime I ↔ I.IsPrime :=
  ⟨fun hI ↦ hI.isPrime_of_not_isLocalRing hloc, IsPrime.isOneAbsorbingPrime⟩

end NonLocalCollapse

/-! ### 5. Classification over Dedekind Domains -/

section DedekindDomain

private lemma not_pow_dvd_pow_of_lt {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha0 : a ≠ 0)
    (ha : ¬IsUnit a) {m n : ℕ} (hmn : n < m) : ¬a ^ m ∣ a ^ n := by
  rintro ⟨c, hc⟩
  have hcancel : a ^ n * (a ^ (m - n) * c) = a ^ n * 1 := by
    rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hmn.le, ← hc]
  have h1 : a ^ (m - n) * c = 1 := mul_left_cancel₀ (pow_ne_zero n ha0) hcancel
  exact ha ((isUnit_pow_iff (Nat.sub_ne_zero_of_lt hmn)).mp (IsUnit.of_mul_eq_one c h1))

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Over a Dedekind domain, every nonzero 1-absorbing prime ideal is either a maximal ideal `M`
or the square `M ^ 2` of a maximal ideal `M` (Yassine–Nikmehr–Nikandish, 2021). -/
theorem IsOneAbsorbingPrime.exists_isMaximal_eq_or_eq_sq {I : Ideal R} (hI : IsOneAbsorbingPrime I)
    (hI₀ : I ≠ ⊥) : ∃ M : Ideal R, M.IsMaximal ∧ (I = M ∨ I = M ^ 2) := by
  by_cases hloc : IsLocalRing R
  · have : IsLocalRing R := hloc
    have hMmax : (IsLocalRing.maximalIdeal R).IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
    have hprinc : (IsLocalRing.maximalIdeal R).IsPrincipal :=
      maximalIdeal_isPrincipal_of_isDedekindDomain R
    obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal R hprinc I hI₀
    match n with
    | 0 =>
      rw [pow_zero, one_eq_top] at hn
      exact (hI.ne_top hn).elim
    | 1 => exact ⟨IsLocalRing.maximalIdeal R, hMmax, Or.inl (hn.trans (pow_one _))⟩
    | 2 => exact ⟨IsLocalRing.maximalIdeal R, hMmax, Or.inr hn⟩
    | k + 3 =>
      obtain ⟨π, hπ : IsLocalRing.maximalIdeal R = span {π}⟩ := hprinc
      have hIπ : I = span {π ^ (k + 3)} := by
        rw [hn, hπ, span_singleton_pow]
      have hπ0 : π ≠ 0 := by
        rintro rfl
        exact hI₀ (by simp [hIπ])
      have hπ_nu : ¬IsUnit π :=
        (IsLocalRing.mem_maximalIdeal π).mp (hπ.symm ▸ subset_span rfl)
      have hπk_nu : ¬IsUnit (π ^ (k + 1)) :=
        mt (isUnit_pow_iff (Nat.succ_ne_zero k)).mp hπ_nu
      have habc : π * π * π ^ (k + 1) ∈ I := by
        have hmem : π ^ (k + 3) ∈ I := hIπ ▸ subset_span rfl
        convert hmem using 1
        ring
      rcases hI.mem_or_mem hπ_nu hπ_nu hπk_nu habc with hπ2 | hπk
      · rw [hIπ, mem_span_singleton, ← sq] at hπ2
        exact (not_pow_dvd_pow_of_lt hπ0 hπ_nu (by omega : 2 < k + 3) hπ2).elim
      · rw [hIπ, mem_span_singleton] at hπk
        exact (not_pow_dvd_pow_of_lt hπ0 hπ_nu (by omega : k + 1 < k + 3) hπk).elim
  · exact ⟨I, (hI.isPrime_of_not_isLocalRing hloc).isMaximal hI₀, Or.inl rfl⟩

/-- Trichotomy of 1-absorbing prime ideals over a Dedekind domain: every 1-absorbing prime ideal is
`⊥`, a maximal ideal `M`, or the square `M ^ 2` of a maximal ideal `M`. -/
theorem IsOneAbsorbingPrime.eq_bot_or_exists_isMaximal_eq_or_eq_sq {I : Ideal R}
    (hI : IsOneAbsorbingPrime I) :
    I = ⊥ ∨ ∃ M : Ideal R, M.IsMaximal ∧ (I = M ∨ I = M ^ 2) := by
  by_cases hI₀ : I = ⊥
  · exact Or.inl hI₀
  · exact Or.inr (hI.exists_isMaximal_eq_or_eq_sq hI₀)

/-- Complete characterization of 1-absorbing prime ideals in a Dedekind domain `R`: an ideal `I` is
1-absorbing prime if and only if `I = ⊥`, `I` is maximal, or `R` is local and `I = M ^ 2` for a
maximal ideal `M` of `R`. -/
theorem isOneAbsorbingPrime_iff_of_isDedekindDomain {I : Ideal R} :
    IsOneAbsorbingPrime I ↔
      I = ⊥ ∨ I.IsMaximal ∨ (IsLocalRing R ∧ ∃ M : Ideal R, M.IsMaximal ∧ I = M ^ 2) := by
  constructor
  · intro hI
    by_cases hI₀ : I = ⊥
    · exact Or.inl hI₀
    by_cases hloc : IsLocalRing R
    · rcases hI.exists_isMaximal_eq_or_eq_sq hI₀ with ⟨M, hM, rfl | rfl⟩
      · exact Or.inr (Or.inl hM)
      · exact Or.inr (Or.inr ⟨hloc, M, hM, rfl⟩)
    · exact Or.inr (Or.inl ((hI.isPrime_of_not_isLocalRing hloc).isMaximal hI₀))
  · rintro (rfl | hmax | ⟨hloc, M, hM, rfl⟩)
    · have hbot : (⊥ : Ideal R).IsPrime :=
        ⟨bot_ne_top, fun {_ _} hab ↦ by simpa only [Submodule.mem_bot, mul_eq_zero] using hab⟩
      exact IsPrime.isOneAbsorbingPrime hbot
    · exact IsPrime.isOneAbsorbingPrime hmax.isPrime
    · have : IsLocalRing R := hloc
      rw [IsLocalRing.eq_maximalIdeal hM]
      exact isOneAbsorbingPrime_maximalIdeal_sq

/-- Over a non-local Dedekind domain `R`, a nonzero ideal `I` is 1-absorbing prime if and only if
`I` is maximal. -/
theorem isOneAbsorbingPrime_iff_isMaximal_of_not_isLocalRing (hloc : ¬IsLocalRing R)
    {I : Ideal R} (hI₀ : I ≠ ⊥) : IsOneAbsorbingPrime I ↔ I.IsMaximal :=
  (isOneAbsorbingPrime_iff_isPrime_of_not_isLocalRing hloc).trans
    ⟨fun hp ↦ hp.isMaximal hI₀, IsMaximal.isPrime⟩

/-- Over a local Dedekind domain `(R, 𝔪)`, a nonzero ideal `I` is 1-absorbing prime if and only if
`I = 𝔪` or `I = 𝔪 ^ 2`. -/
theorem isOneAbsorbingPrime_iff_eq_maximalIdeal_or_sq [IsLocalRing R] {I : Ideal R}
    (hI₀ : I ≠ ⊥) :
    IsOneAbsorbingPrime I ↔
      I = IsLocalRing.maximalIdeal R ∨ I = IsLocalRing.maximalIdeal R ^ 2 := by
  refine ⟨fun hI ↦ ?_, ?_⟩
  · obtain ⟨M, hM, hIM⟩ := hI.exists_isMaximal_eq_or_eq_sq hI₀
    rwa [IsLocalRing.eq_maximalIdeal hM] at hIM
  · rintro (rfl | rfl)
    · exact IsPrime.isOneAbsorbingPrime (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    · exact isOneAbsorbingPrime_maximalIdeal_sq

end DedekindDomain

/-! ### 6. Separating Witnesses in `ZMod 8`, `ℤ_{(2)}`, and `ℤ` -/

section SeparatingWitnesses

/-- In `ZMod 8`, the principal ideal `Ideal.span {4}` is 1-absorbing prime. -/
theorem isOneAbsorbingPrime_span_four_zmod_eight :
    IsOneAbsorbingPrime (span {(4 : ZMod 8)}) := by
  have h4 : ∀ a b : ZMod 8, ¬IsUnit a → ¬IsUnit b → ∃ k : ZMod 8, k * 4 = a * b := by decide
  refine ⟨?_, fun a b _ ha hb _ _ ↦ Or.inl (mem_span_singleton'.mpr (h4 a b ha hb))⟩
  rw [ne_eq, span_singleton_eq_top]
  decide

/-- In `ZMod 8`, the 1-absorbing prime ideal `Ideal.span {4}` is not prime, since `2 * 2 = 4` lies
in `Ideal.span {4}` while `2` does not. -/
theorem not_isPrime_span_four_zmod_eight :
    ¬(span {(4 : ZMod 8)}).IsPrime := by
  intro hprime
  have h4 : (2 : ZMod 8) * 2 ∈ span {(4 : ZMod 8)} := by
    change (4 : ZMod 8) ∈ span {(4 : ZMod 8)}
    exact subset_span rfl
  have h2 : (2 : ZMod 8) ∈ span {(4 : ZMod 8)} :=
    (hprime.mem_or_mem h4).elim id id
  rw [mem_span_singleton'] at h2
  exact absurd h2 (by decide)

/-- In `ZMod 8`, the zero ideal `⊥` is 1-absorbing primary (as every nonunit of `ZMod 8` is
nilpotent, so `⊥` is primary). -/
theorem isOneAbsorbingPrimary_bot_zmod_eight :
    IsOneAbsorbingPrimary (⊥ : Ideal (ZMod 8)) := by
  have hne : (⊥ : Ideal (ZMod 8)) ≠ ⊤ := by
    intro h
    have h1 : (1 : ZMod 8) ∈ (⊥ : Ideal (ZMod 8)) := h.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    exact absurd h1 (by decide)
  have hc3 : ∀ c : ZMod 8, ¬IsUnit c → c ^ 3 = 0 := by decide
  refine ⟨hne, fun _ _ c _ _ hc _ ↦ Or.inr ⟨3, ?_⟩⟩
  rw [Submodule.mem_bot]
  exact hc3 c hc

/-- In `ZMod 8`, the 1-absorbing primary ideal `⊥` is not 1-absorbing prime, since `2 * 2 * 2 = 0`
while `2 * 2 = 4 ≠ 0` and `2 ≠ 0`. -/
theorem not_isOneAbsorbingPrime_bot_zmod_eight :
    ¬IsOneAbsorbingPrime (⊥ : Ideal (ZMod 8)) := by
  intro hI
  have hnu : ¬IsUnit (2 : ZMod 8) := by decide
  have hmem : (2 : ZMod 8) * 2 * 2 ∈ (⊥ : Ideal (ZMod 8)) := by
    rw [Submodule.mem_bot]
    decide
  rcases hI.mem_or_mem hnu hnu hnu hmem with h4 | h2
  · rw [Submodule.mem_bot] at h4
    exact absurd h4 (by decide)
  · rw [Submodule.mem_bot] at h2
    exact absurd h2 (by decide)

/-- Scoped primality instance on `Ideal.span {(2 : ℤ)}`, enabling the discrete valuation ring
`Localization.AtPrime (Ideal.span {(2 : ℤ)})`. -/
scoped instance instIsPrimeSpanTwoInt : (span {(2 : ℤ)}).IsPrime :=
  (span_singleton_prime (by decide)).mpr Int.prime_two

/-- In the discrete valuation ring `ℤ_{(2)} = Localization.AtPrime (span {(2 : ℤ)})`, the square
`𝔪 ^ 2` of the maximal ideal is a nonzero 1-absorbing prime ideal that is not prime. -/
theorem isOneAbsorbingPrime_maximalIdeal_sq_locAtTwo :
    IsDiscreteValuationRing (Localization.AtPrime (span {(2 : ℤ)})) ∧
      IsLocalRing.maximalIdeal (Localization.AtPrime (span {(2 : ℤ)})) ^ 2 ≠ ⊥ ∧
      IsOneAbsorbingPrime
        (IsLocalRing.maximalIdeal (Localization.AtPrime (span {(2 : ℤ)})) ^ 2) ∧
      ¬(IsLocalRing.maximalIdeal (Localization.AtPrime (span {(2 : ℤ)})) ^ 2).IsPrime := by
  let LocAtTwo := Localization.AtPrime (span {(2 : ℤ)})
  have h2_ne_bot : span {(2 : ℤ)} ≠ ⊥ := span_singleton_eq_bot.not.mpr (by decide)
  have hdvr : IsDiscreteValuationRing LocAtTwo :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ h2_ne_bot _
  let M := IsLocalRing.maximalIdeal LocAtTwo
  have h2_nu : ¬IsUnit (algebraMap ℤ LocAtTwo 2) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff LocAtTwo (span {(2 : ℤ)}) (2 : ℤ)]
    exact fun hc ↦ hc (mem_span_singleton_self 2)
  have h2M : (2 : LocAtTwo) ∈ M :=
    (IsLocalRing.mem_maximalIdeal (2 : LocAtTwo)).mpr (by simpa using h2_nu)
  have h2_ne : (2 : LocAtTwo) ≠ 0 := fun h0 ↦
    (by decide : (2 : ℤ) ≠ 0)
      (IsLocalization.injective LocAtTwo (span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
        (by simpa using h0))
  have hsq_ne_bot : M ^ 2 ≠ ⊥ := fun hbot ↦
    pow_ne_zero 2 h2_ne (mem_bot.mp (hbot ▸ pow_mem_pow h2M 2))
  refine ⟨hdvr, hsq_ne_bot, isOneAbsorbingPrime_maximalIdeal_sq, fun hprime ↦ ?_⟩
  have hM_le : M ≤ M ^ 2 := fun x hx ↦
    (hprime.mem_or_mem (pow_two M ▸ mul_mem_mul hx hx)).elim id id
  have hjac : M ≤ Ring.jacobson LocAtTwo := by
    rw [← jacobson_bot]
    exact le_sInf fun J ⟨_, hJ⟩ ↦ (IsLocalRing.eq_maximalIdeal hJ).ge
  have hM_bot : M = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson M M (IsNoetherian.noetherian M)
      (by simpa only [sq, smul_eq_mul] using hM_le) hjac
  exact h2_ne (mem_bot.mp (hM_bot ▸ h2M))

/-- In `ℤ`, the principal ideal `span {(4 : ℤ)}` is primary. -/
theorem isPrimary_span_four_int : (span {(4 : ℤ)}).IsPrimary := by
  refine isPrimary_iff.mpr ⟨by rw [ne_eq, span_singleton_eq_top]; decide, fun {a b} hab ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_span_singleton.mp hab
  by_cases hb : b % 2 = 0
  · refine Or.inr ⟨2, mem_span_singleton.mpr ⟨(b / 2) ^ 2, ?_⟩⟩
    have hb' : b = 2 * (b / 2) := by omega
    calc b ^ 2 = (2 * (b / 2)) ^ 2 := by rw [← hb']
      _ = 4 * (b / 2) ^ 2 := by ring
  · refine Or.inl (mem_span_singleton.mpr ⟨a / 4, ?_⟩)
    have hmod := congrArg (· % 4) hk
    rw [Int.mul_emod] at hmod
    rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with hb4 | hb4 <;> rw [hb4] at hmod <;> omega

/-- In `ℤ`, the principal ideal `span {(4 : ℤ)}` is 1-absorbing primary. -/
theorem isOneAbsorbingPrimary_span_four_int : IsOneAbsorbingPrimary (span {(4 : ℤ)}) :=
  IsPrimary.isOneAbsorbingPrimary isPrimary_span_four_int

/-- In the non-local Dedekind domain `ℤ`, the 1-absorbing primary ideal `span {(4 : ℤ)}` is not
1-absorbing prime, since `2 * 3 * 2 = 12 ∈ span {(4 : ℤ)}` for nonunits `2, 3 : ℤ` while
`6, 2 ∉ span {(4 : ℤ)}`. -/
theorem not_isOneAbsorbingPrime_span_four_int : ¬IsOneAbsorbingPrime (span {(4 : ℤ)}) := by
  intro hI
  have h2 : ¬IsUnit (2 : ℤ) := by decide
  have h3 : ¬IsUnit (3 : ℤ) := by decide
  have habc : (2 : ℤ) * 3 * 2 ∈ span {(4 : ℤ)} := mem_span_singleton.mpr ⟨3, rfl⟩
  rcases hI.mem_or_mem h2 h3 h2 habc with h6 | h2m
  · obtain ⟨r, hr⟩ := mem_span_singleton.mp h6; omega
  · obtain ⟨r, hr⟩ := mem_span_singleton.mp h2m; omega

end SeparatingWitnesses

end PaperLib.Ideal
