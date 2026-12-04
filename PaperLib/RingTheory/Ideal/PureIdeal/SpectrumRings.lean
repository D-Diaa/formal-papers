module

public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import PaperLib.RingTheory.Ideal.PureIdeal.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# Spectrum Rings (`IsMpRing`, `IsMidRing`) and Strongly $\pi$-Regular Ideals

This module develops commutative ring theory connecting $N$-pure ideals,
minimal-prime and Gelfand spectrum separation (`PaperLib.Ring.IsMpRing`,
`PaperLib.Ring.IsMidRing`, `Ring.IsGelfandRing`), strongly $\pi$-regular ideals
(`PaperLib.Ideal.IsStronglyPiRegular`), zero-dimensionality (`Ring.KrullDimLE 0 R`), and
minimal-prime descriptions of localization kernels at primes (`Localization.AtPrime`).

## Main declarations

* `PaperLib.Ring.IsMpRing`, `PaperLib.Ring.isMpRing_iff`,
  `PaperLib.Ring.IsMpRing.existsUnique_minimalPrime_of_isPrime`,
  `PaperLib.Ring.isMpRing_iff_existsUnique_minimalPrime`, `PaperLib.Ring.IsMpRing.of_isDomain`,
  `PaperLib.Ring.IsMpRing.of_field`, `PaperLib.Ring.IsMpRing.of_krullDimLE_zero`,
  `PaperLib.RingEquiv.isMpRing_iff`: mp-rings and baseline invariance.
* `PaperLib.Ring.IsMpRing.quotient_iff_le_nilradical`,
  `PaperLib.Ring.IsMpRing.quotient_nilradical_iff`,
  `PaperLib.Ring.IsGelfandRing.quotient_iff_le_nilradical`,
  `PaperLib.Ring.IsGelfandRing.quotient_nilradical_iff`,
  `PaperLib.Ring.IsMpRing.exists_colon_pow_sup_eq_top_of_mul_eq_zero`: nilradical quotient
  invariance of mp- and Gelfand rings, and zero-product annihilator separation.
* `PaperLib.Ring.IsMidRing`, `PaperLib.Ring.isMidRing_iff`,
  `PaperLib.Ring.isMidRing_iff_forall_isPrimary_ker`, `PaperLib.Ring.IsMidRing.isMpRing`,
  `PaperLib.Ring.IsMidRing.of_isReduced_isMpRing`, `PaperLib.RingEquiv.isMidRing_iff`: mid-rings,
  primary localization-kernel characterization, and reduced equivalence with mp-rings.
* `PaperLib.Ideal.IsStronglyPiRegular`, `PaperLib.Ideal.isStronglyPiRegular_def`,
  `PaperLib.Ideal.isStronglyPiRegular_iff`, `PaperLib.Ideal.IsStronglyPiRegular.isNPure`,
  `PaperLib.Ideal.isStronglyPiRegular_top_iff`,
  `PaperLib.Ring.krullDimLE_zero_iff_isStronglyPiRegular`: strongly $\pi$-regular ideals and
  zero-dimensional ring equivalence.
* `PaperLib.Ideal.radical_ker_atPrime_eq_sInf_minimalPrimes`: minimal-prime radical formula for
  localization kernels at primes.
* `PaperLib.Field.instIsMidRing`, `PaperLib.Int.instIsMidRing`, `PaperLib.ZMod.isMidRing_four`,
  `PaperLib.ZMod.not_isReduced_four`, `PaperLib.Ring.isMpRing_mvPolynomial_quotient`,
  `PaperLib.Ring.not_isMidRing_mvPolynomial_quotient`: concrete instances and strict separation
  witnesses.
-/

public section

namespace PaperLib

/-! ### 1. `PaperLib.Ring.IsMpRing` and `PaperLib.Ring.IsMidRing` -/

section MpAndMidRings

namespace Ring

/-- A commutative ring `R` is an *mp-ring* (`PaperLib.Ring.IsMpRing R`) if every prime ideal of `R`
contains a unique minimal prime ideal of `R`. -/
class IsMpRing (R : Type*) [CommRing R] : Prop where
  /-- Any two minimal prime ideals contained in the same prime ideal coincide. -/
  unique_minimalPrime_of_isPrime :
    ∀ ⦃P p₁ p₂ : Ideal R⦄,
      P.IsPrime → p₁ ∈ minimalPrimes R → p₂ ∈ minimalPrimes R → p₁ ≤ P → p₂ ≤ P → p₁ = p₂

variable {R : Type*} [CommRing R]

/-- Equivalence characterization of `PaperLib.Ring.IsMpRing`. -/
@[grind =]
theorem isMpRing_iff :
    IsMpRing R ↔
      ∀ ⦃P p₁ p₂ : Ideal R⦄,
        P.IsPrime → p₁ ∈ minimalPrimes R → p₂ ∈ minimalPrimes R → p₁ ≤ P → p₂ ≤ P → p₁ = p₂ :=
  ⟨fun h ↦ h.unique_minimalPrime_of_isPrime, fun h ↦ ⟨h⟩⟩

/-- In an mp-ring `R`, every prime ideal `P` contains a unique minimal prime ideal. -/
theorem IsMpRing.existsUnique_minimalPrime_of_isPrime [IsMpRing R] {P : Ideal R}
    (hP : P.IsPrime) : ∃! p : Ideal R, p ∈ minimalPrimes R ∧ p ≤ P := by
  obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := P) bot_le
  exact ⟨p, ⟨hp, hpP⟩, fun q ⟨hq, hqP⟩ ↦
    IsMpRing.unique_minimalPrime_of_isPrime hP hq hp hqP hpP⟩

/-- A commutative ring `R` is an mp-ring if and only if every prime ideal contains a unique
minimal prime ideal. -/
theorem isMpRing_iff_existsUnique_minimalPrime :
    IsMpRing R ↔ ∀ ⦃P : Ideal R⦄, P.IsPrime → ∃! p : Ideal R, p ∈ minimalPrimes R ∧ p ≤ P :=
  ⟨fun _ _ hP ↦ IsMpRing.existsUnique_minimalPrime_of_isPrime hP,
    fun h ↦ ⟨fun _ p₁ p₂ hP hp₁ hp₂ h₁ h₂ ↦ by
      obtain ⟨_, _, huniq⟩ := h hP
      exact (huniq p₁ ⟨hp₁, h₁⟩).trans (huniq p₂ ⟨hp₂, h₂⟩).symm⟩⟩

variable (R) in
/-- Every integral domain is an mp-ring. -/
theorem IsMpRing.of_isDomain [IsDomain R] : IsMpRing R :=
  ⟨fun _ p₁ p₂ _ hp₁ hp₂ _ _ ↦ by
    have hbot : minimalPrimes R = {⊥} := IsDomain.minimalPrimes_eq_singleton_bot R
    rw [hbot] at hp₁ hp₂
    exact hp₁.trans hp₂.symm⟩

/-- Every field is an mp-ring. -/
instance IsMpRing.of_field (K : Type*) [Field K] : IsMpRing K :=
  IsMpRing.of_isDomain K

variable (R) in
/-- Every commutative ring of Krull dimension at most `0` is an mp-ring. -/
theorem IsMpRing.of_krullDimLE_zero [_root_.Ring.KrullDimLE 0 R] : IsMpRing R :=
  ⟨fun _ p₁ p₂ hP hp₁ hp₂ h₁ h₂ ↦ by
    let _ := hp₁.isPrime
    let _ := hp₂.isPrime
    have hm₁ : p₁.IsMaximal := Ideal.isMaximal_of_isPrime p₁
    have hm₂ : p₂.IsMaximal := Ideal.isMaximal_of_isPrime p₂
    exact (hm₁.eq_of_le hP.ne_top h₁).trans (hm₂.eq_of_le hP.ne_top h₂).symm⟩

end Ring

private lemma isMpRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (hA : Ring.IsMpRing A) : Ring.IsMpRing B := by
  refine ⟨fun P p₁ p₂ hP hp₁ hp₂ h₁ h₂ ↦ ?_⟩
  have hker : (⊥ : Ideal B).comap (φ : A →+* B) = ⊥ :=
    Ideal.comap_bot_of_injective _ φ.injective
  have hp₁' : p₁.comap (φ : A →+* B) ∈ minimalPrimes A := by
    change p₁.comap (φ : A →+* B) ∈ (⊥ : Ideal A).minimalPrimes
    rw [← hker]
    exact Ideal.minimalPrimes_comap_of_surjective φ.surjective hp₁
  have hp₂' : p₂.comap (φ : A →+* B) ∈ minimalPrimes A := by
    change p₂.comap (φ : A →+* B) ∈ (⊥ : Ideal A).minimalPrimes
    rw [← hker]
    exact Ideal.minimalPrimes_comap_of_surjective φ.surjective hp₂
  have hP' : (P.comap (φ : A →+* B)).IsPrime := hP.comap _
  have heq := hA.unique_minimalPrime_of_isPrime hP' hp₁' hp₂'
    (Ideal.comap_mono h₁) (Ideal.comap_mono h₂)
  exact Ideal.comap_injective_of_surjective (φ : A →+* B) φ.surjective heq

/-- Ring isomorphisms preserve the mp-ring property. -/
theorem RingEquiv.isMpRing_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.IsMpRing R ↔ Ring.IsMpRing S :=
  ⟨isMpRing_of_ringEquiv e, isMpRing_of_ringEquiv e.symm⟩

namespace Ring

private lemma minimalPrimes_eq_of_le_nilradical {R : Type*} [CommRing R] {K : Ideal R}
    (hK : K ≤ nilradical R) : K.minimalPrimes = minimalPrimes R := by
  ext p
  refine ⟨fun ⟨⟨hp, _⟩, hmin⟩ ↦ ⟨⟨hp, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦
      hmin ⟨hq, hK.trans (nilradical_le_prime q)⟩ hqp⟩,
    fun ⟨⟨hp, _⟩, hmin⟩ ↦ ⟨⟨hp, hK.trans (nilradical_le_prime p)⟩, fun q ⟨hq, _⟩ hqp ↦
      hmin ⟨hq, bot_le⟩ hqp⟩⟩

section MpRingProps

variable {R : Type*} [CommRing R]

/-- Quotienting by an ideal contained in the nilradical preserves and reflects `Ring.IsMpRing`. -/
theorem IsMpRing.quotient_iff_le_nilradical {K : Ideal R} (hK : K ≤ nilradical R) :
    IsMpRing (R ⧸ K) ↔ IsMpRing R := by
  have hmin : K.minimalPrimes = minimalPrimes R := minimalPrimes_eq_of_le_nilradical hK
  constructor
  · intro hq
    refine ⟨fun P p₁ p₂ hP hp₁ hp₂ h₁ h₂ ↦ ?_⟩
    rw [← hmin, Ideal.minimalPrimes_eq_comap] at hp₁ hp₂
    obtain ⟨Q₁, hQ₁, rfl⟩ := hp₁
    obtain ⟨Q₂, hQ₂, rfl⟩ := hp₂
    have hKP : K ≤ P := hK.trans (nilradical_le_prime P)
    have hPm : (P.map (Ideal.Quotient.mk K)).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hKP
    have hQ₁_le : Q₁ ≤ P.map (Ideal.Quotient.mk K) := by
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q₁]
      exact Ideal.map_mono h₁
    have hQ₂_le : Q₂ ≤ P.map (Ideal.Quotient.mk K) := by
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q₂]
      exact Ideal.map_mono h₂
    exact congrArg (Ideal.comap (Ideal.Quotient.mk K))
      (hq.unique_minimalPrime_of_isPrime hPm hQ₁ hQ₂ hQ₁_le hQ₂_le)
  · intro hR
    refine ⟨fun P Q₁ Q₂ hP hQ₁ hQ₂ h₁ h₂ ↦ ?_⟩
    have hp₁ : Q₁.comap (Ideal.Quotient.mk K) ∈ minimalPrimes R := by
      rw [← hmin, Ideal.minimalPrimes_eq_comap]
      exact ⟨Q₁, hQ₁, rfl⟩
    have hp₂ : Q₂.comap (Ideal.Quotient.mk K) ∈ minimalPrimes R := by
      rw [← hmin, Ideal.minimalPrimes_eq_comap]
      exact ⟨Q₂, hQ₂, rfl⟩
    have heq := hR.unique_minimalPrime_of_isPrime (hP.comap _) hp₁ hp₂
      (Ideal.comap_mono h₁) (Ideal.comap_mono h₂)
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq

/-- `R ⧸ nilradical R` is an mp-ring if and only if `R` is an mp-ring. -/
theorem IsMpRing.quotient_nilradical_iff :
    IsMpRing (R ⧸ nilradical R) ↔ IsMpRing R :=
  IsMpRing.quotient_iff_le_nilradical le_rfl

/-- Quotienting by an ideal contained in the nilradical preserves and reflects
`Ring.IsGelfandRing`. -/
theorem IsGelfandRing.quotient_iff_le_nilradical {K : Ideal R} (hK : K ≤ nilradical R) :
    _root_.Ring.IsGelfandRing (R ⧸ K) ↔ _root_.Ring.IsGelfandRing R := by
  constructor
  · intro hq
    refine ⟨fun P M₁ M₂ hP hM₁ hM₂ h₁ h₂ ↦ ?_⟩
    have hKM₁ : K ≤ M₁ := (hK.trans (nilradical_le_prime P)).trans h₁
    have hKM₂ : K ≤ M₂ := (hK.trans (nilradical_le_prime P)).trans h₂
    have hPm : (P.map (Ideal.Quotient.mk K)).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime (hK.trans (nilradical_le_prime P))
    have hM₁_ne : M₁.map (Ideal.Quotient.mk K) ≠ ⊤ := by
      intro htop
      have hc := congrArg (Ideal.comap (Ideal.Quotient.mk K)) htop
      rw [Ideal.comap_map_quotientMk, Ideal.comap_top, sup_eq_right.mpr hKM₁] at hc
      exact hM₁.ne_top hc
    have hM₂_ne : M₂.map (Ideal.Quotient.mk K) ≠ ⊤ := by
      intro htop
      have hc := congrArg (Ideal.comap (Ideal.Quotient.mk K)) htop
      rw [Ideal.comap_map_quotientMk, Ideal.comap_top, sup_eq_right.mpr hKM₂] at hc
      exact hM₂.ne_top hc
    have hM₁m : (M₁.map (Ideal.Quotient.mk K)).IsMaximal :=
      (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hM₁).resolve_left
        hM₁_ne
    have hM₂m : (M₂.map (Ideal.Quotient.mk K)).IsMaximal :=
      (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hM₂).resolve_left
        hM₂_ne
    have heq := hq.unique_maximal_of_isPrime hPm hM₁m hM₂m (Ideal.map_mono h₁) (Ideal.map_mono h₂)
    have hce := congrArg (Ideal.comap (Ideal.Quotient.mk K)) heq
    simpa [Ideal.comap_map_quotientMk, sup_eq_right.mpr hKM₁, sup_eq_right.mpr hKM₂] using hce
  · intro hR
    refine ⟨fun P M₁ M₂ hP hM₁ hM₂ h₁ h₂ ↦ ?_⟩
    have hM₁c : (M₁.comap (Ideal.Quotient.mk K)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hM₂c : (M₂.comap (Ideal.Quotient.mk K)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have heq := hR.unique_maximal_of_isPrime (hP.comap _) hM₁c hM₂c
      (Ideal.comap_mono h₁) (Ideal.comap_mono h₂)
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq

/-- `R ⧸ nilradical R` is a Gelfand ring if and only if `R` is a Gelfand ring. -/
theorem IsGelfandRing.quotient_nilradical_iff :
    _root_.Ring.IsGelfandRing (R ⧸ nilradical R) ↔ _root_.Ring.IsGelfandRing R :=
  IsGelfandRing.quotient_iff_le_nilradical le_rfl

private def powAnnihilatorIdeal (z : R) : Ideal R where
  carrier := {a : R | ∃ n ≥ 1, a * z ^ n = 0}
  zero_mem' := ⟨1, le_rfl, zero_mul _⟩
  add_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m + n, Nat.le_add_right_of_le hm, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, ha, zero_mul, zero_add, mul_comm (z ^ m), ← mul_assoc, hb,
      zero_mul]
  smul_mem' := by
    rintro r a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [smul_eq_mul, mul_assoc, ha, mul_zero]⟩

private lemma exists_minimalPrime_le_notMem {P : Ideal R} (hP : P.IsPrime) {z : R}
    (hz : powAnnihilatorIdeal z ≤ P) :
    ∃ p ∈ minimalPrimes R, p ≤ P ∧ z ∉ p := by
  have h1 : (1 : R) ∉ P := P.ne_top_iff_one.mp hP.ne_top
  let S : Submonoid R :=
    { carrier := {w : R | ∃ s ∉ P, ∃ n : ℕ, w = s * z ^ n}
      one_mem' := ⟨1, h1, 0, by simp⟩
      mul_mem' := fun ⟨s₁, hs₁, n₁, hw₁⟩ ⟨s₂, hs₂, n₂, hw₂⟩ ↦
        ⟨s₁ * s₂, fun hmem ↦ (hP.mem_or_mem hmem).elim hs₁ hs₂, n₁ + n₂, by
          rw [hw₁, hw₂, pow_add]; ring⟩ }
  have hzero : (0 : R) ∉ S := by
    rintro ⟨s, hs, n, h0⟩
    cases n with
    | zero =>
      simp only [pow_zero, mul_one] at h0
      exact hs (h0 ▸ P.zero_mem)
    | succ k =>
      exact hs (hz ⟨k + 1, Nat.succ_pos k, h0.symm⟩)
  have hdisj : Disjoint ((⊥ : Ideal R) : Set R) S :=
    Set.disjoint_left.mpr fun w hw hwS ↦ hzero (Ideal.mem_bot.mp hw ▸ hwS)
  obtain ⟨q, hq, _, hqS⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S hdisj
  have hqP : q ≤ P := fun s hsq ↦ by
    by_contra hsP
    exact Set.disjoint_left.mp hqS hsq ⟨s, hsP, 0, by simp⟩
  have hzq : z ∉ q := fun hzq ↦
    Set.disjoint_left.mp hqS hzq ⟨1, h1, 1, by simp⟩
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := q) bot_le
  exact ⟨p, hp, hpq.trans hqP, fun hzp ↦ hzq (hpq hzp)⟩

/-- In an mp-ring `R`, whenever `x * y = 0`, there exists `u ≥ 1` such that
`(⊥ : Ideal R).colon {x ^ u} ⊔ (⊥ : Ideal R).colon {y ^ u} = ⊤`. -/
theorem IsMpRing.exists_colon_pow_sup_eq_top_of_mul_eq_zero [IsMpRing R] {x y : R}
    (hxy : x * y = 0) :
    ∃ u ≥ 1, (⊥ : Ideal R).colon {x ^ u} ⊔ (⊥ : Ideal R).colon {y ^ u} = ⊤ := by
  by_contra h
  have htop : powAnnihilatorIdeal x ⊔ powAnnihilatorIdeal y ≠ ⊤ := by
    intro heq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp heq)
    obtain ⟨m, hm, ham⟩ := ha
    obtain ⟨n, hn, hbn⟩ := hb
    let u : ℕ := max m n
    have hu : u ≥ 1 := le_trans hm (le_max_left m n)
    have hm_le : m ≤ u := le_max_left m n
    have hn_le : n ≤ u := le_max_right m n
    have hax : a ∈ (⊥ : Ideal R).colon {x ^ u} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot,
        ← Nat.add_sub_of_le hm_le, pow_add, ← mul_assoc, ham, zero_mul]
    have hby : b ∈ (⊥ : Ideal R).colon {y ^ u} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot,
        ← Nat.add_sub_of_le hn_le, pow_add, ← mul_assoc, hbn, zero_mul]
    exact h ⟨u, hu, (Ideal.eq_top_iff_one _).mpr (hab ▸ Submodule.add_mem_sup hax hby)⟩
  obtain ⟨P, hPm, hPle⟩ := Ideal.exists_le_maximal _ htop
  have hxP : powAnnihilatorIdeal x ≤ P := le_sup_left.trans hPle
  have hyP : powAnnihilatorIdeal y ≤ P := le_sup_right.trans hPle
  obtain ⟨p₁, hp₁, hp₁P, hxp₁⟩ := exists_minimalPrime_le_notMem hPm.isPrime hxP
  obtain ⟨p₂, hp₂, hp₂P, hyp₂⟩ := exists_minimalPrime_le_notMem hPm.isPrime hyP
  have heq := IsMpRing.unique_minimalPrime_of_isPrime hPm.isPrime hp₁ hp₂ hp₁P hp₂P
  rw [← heq] at hyp₂
  have h0 : x * y ∈ p₁ := hxy ▸ p₁.zero_mem
  exact (hp₁.isPrime.mem_or_mem h0).elim hxp₁ hyp₂

end MpRingProps

/-- A commutative ring `R` is a *mid-ring* (`PaperLib.Ring.IsMidRing R`) if every principal
annihilator ideal `(⊥ : Ideal R).colon {a}` is $N$-pure. -/
class IsMidRing (R : Type*) [CommRing R] : Prop where
  /-- Every principal annihilator ideal `(⊥ : Ideal R).colon {a}` is $N$-pure. -/
  isNPure_annihilator : ∀ a : R, PaperLib.Ideal.IsNPure ((⊥ : Ideal R).colon {a})

variable {R : Type*} [CommRing R]

/-- Equivalence characterization of `PaperLib.Ring.IsMidRing`. -/
@[grind =]
theorem isMidRing_iff :
    IsMidRing R ↔ ∀ a : R, PaperLib.Ideal.IsNPure ((⊥ : Ideal R).colon {a}) :=
  ⟨fun h ↦ h.isNPure_annihilator, fun h ↦ ⟨h⟩⟩

/-- A commutative ring `R` is a mid-ring if and only if for every prime ideal `p`, the
localization kernel `RingHom.ker (algebraMap R (Localization.AtPrime p))` is primary. -/
theorem isMidRing_iff_forall_isPrimary_ker :
    IsMidRing R ↔
      ∀ (p : Ideal R) [p.IsPrime],
        (RingHom.ker (algebraMap R (Localization.AtPrime p))).IsPrimary := by
  constructor
  · intro hR p hp
    rw [Ideal.isPrimary_iff]
    refine ⟨?_, fun {x y} hxy ↦ ?_⟩
    · have : Nontrivial (Localization.AtPrime p) := IsLocalization.AtPrime.nontrivial _ p
      exact RingHom.ker_ne_top _
    · rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl] at hxy
      obtain ⟨⟨s, hs⟩, hmul⟩ := hxy
      have hy_col : y ∈ (⊥ : Ideal R).colon {s * x} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
        calc
          y * (s * x) = s * (x * y) := by ring
          _ = 0 := hmul
      obtain ⟨n, _, b, hb, hyn⟩ :=
        (Ideal.isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero _).mp
          (hR.isNPure_annihilator (s * x)) y hy_col
      by_cases hbp : b ∈ p
      · refine Or.inr (Ideal.mem_radical_iff.mpr ⟨n, ?_⟩)
        rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl]
        have h1b : 1 - b ∈ p.primeCompl := fun hmem ↦
          hp.ne_top ((Ideal.eq_top_iff_one p).mpr (by
            have heq : (1 : R) = (1 - b) + b := by ring
            rw [heq]; exact p.add_mem hmem hbp))
        exact ⟨⟨1 - b, h1b⟩, by simpa [mul_comm] using hyn⟩
      · refine Or.inl ?_
        rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl]
        have hbs : b * s ∈ p.primeCompl := fun hmem ↦
          (hp.mem_or_mem hmem).elim hbp hs
        have hbx : b * (s * x) = 0 := by
          simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hb
        exact ⟨⟨b * s, hbs⟩, by rw [mul_assoc, hbx]⟩
  · intro hker
    refine ⟨fun a ↦ (Ideal.isNPure_iff_forall_colon_pow_sup_eq_top _).mpr fun x hx ↦ ?_⟩
    by_contra h
    have hxa : x * a = 0 := by
      simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hx
    have htop : powAnnihilatorIdeal x ⊔ (⊥ : Ideal R).colon {a} ≠ ⊤ := by
      intro heq
      obtain ⟨c, hc, b, hb, hcb⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp heq)
      obtain ⟨t, ht, hct⟩ := hc
      have hc_col : c ∈ (⊥ : Ideal R).colon {x ^ t} := by
        simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hct
      exact h ⟨t, ht, (Ideal.eq_top_iff_one _).mpr (hcb ▸ Submodule.add_mem_sup hc_col hb)⟩
    obtain ⟨p, hpm, hple⟩ := Ideal.exists_le_maximal _ htop
    let _ := hpm.isPrime
    have hJp : powAnnihilatorIdeal x ≤ p := le_sup_left.trans hple
    have hIp : (⊥ : Ideal R).colon {a} ≤ p := le_sup_right.trans hple
    have hax : a * x ∈ RingHom.ker (algebraMap R (Localization.AtPrime p)) := by
      rw [RingHom.mem_ker, mul_comm, hxa, map_zero]
    rcases (Ideal.isPrimary_iff.mp (hker p)).2 hax with ha_ker | hx_rad
    · rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl] at ha_ker
      obtain ⟨⟨s, hs⟩, hsa⟩ := ha_ker
      exact hs (hIp (by simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hsa))
    · obtain ⟨k, hxk⟩ := Ideal.mem_radical_iff.mp hx_rad
      let t : ℕ := max k 1
      have hk_le : k ≤ t := le_max_left k 1
      have hxt : x ^ t ∈ RingHom.ker (algebraMap R (Localization.AtPrime p)) := by
        rw [← Nat.add_sub_of_le hk_le, pow_add]
        exact Ideal.mul_mem_right _ _ hxk
      rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl] at hxt
      obtain ⟨⟨s, hs⟩, hsx⟩ := hxt
      exact hs (hJp ⟨t, le_max_right k 1, hsx⟩)

/-- Every mid-ring is an mp-ring. -/
theorem IsMidRing.isMpRing [hR : IsMidRing R] : IsMpRing R := by
  refine ⟨fun P p₁ p₂ hP hp₁ hp₂ h₁ h₂ ↦ ?_⟩
  let K := RingHom.ker (algebraMap R (Localization.AtPrime P))
  have hK_prim : K.IsPrimary := (isMidRing_iff_forall_isPrimary_ker.mp hR P)
  have hsub := Ideal.minimalPrimes_eq_subsingleton hK_prim
  have hKp₁ : K ≤ p₁ := fun a ha ↦ by
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl] at ha
    obtain ⟨⟨s, hs⟩, hsa⟩ := ha
    exact (hp₁.isPrime.mem_or_mem (hsa ▸ p₁.zero_mem)).resolve_left fun hmem ↦ hs (h₁ hmem)
  have hKp₂ : K ≤ p₂ := fun a ha ↦ by
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl] at ha
    obtain ⟨⟨s, hs⟩, hsa⟩ := ha
    exact (hp₂.isPrime.mem_or_mem (hsa ▸ p₂.zero_mem)).resolve_left fun hmem ↦ hs (h₂ hmem)
  have hp₁K : p₁ ∈ K.minimalPrimes := ⟨⟨hp₁.isPrime, hKp₁⟩, fun q ⟨hq, _⟩ hqp ↦
    hp₁.2 ⟨hq, bot_le⟩ hqp⟩
  have hp₂K : p₂ ∈ K.minimalPrimes := ⟨⟨hp₂.isPrime, hKp₂⟩, fun q ⟨hq, _⟩ hqp ↦
    hp₂.2 ⟨hq, bot_le⟩ hqp⟩
  rw [hsub] at hp₁K hp₂K
  exact hp₁K.trans hp₂K.symm

variable (R) in
/-- Every reduced mp-ring is a mid-ring. -/
theorem IsMidRing.of_isReduced_isMpRing [IsReduced R] [IsMpRing R] : IsMidRing R := by
  refine ⟨fun a ↦ (Ideal.isNPure_iff_forall_colon_pow_sup_eq_top _).mpr fun x hx ↦ ?_⟩
  have hxa : x * a = 0 := by
    simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hx
  obtain ⟨u, hu, hsup⟩ := IsMpRing.exists_colon_pow_sup_eq_top_of_mul_eq_zero hxa
  have hle : (⊥ : Ideal R).colon {a ^ u} ≤ (⊥ : Ideal R).colon {a} := by
    intro b hb
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hb ⊢
    refine eq_zero_of_pow_eq_zero (n := u) ?_
    calc
      (b * a) ^ u = b ^ u * a ^ u := mul_pow b a u
      _ = b ^ ((u - 1) + 1) * a ^ u := by rw [Nat.sub_add_cancel hu]
      _ = b ^ (u - 1) * (b * a ^ u) := by rw [pow_succ]; ring
      _ = 0 := by rw [hb, mul_zero]
  refine ⟨u, hu, top_le_iff.mp (hsup ▸ sup_le_sup_left hle _)⟩

end Ring

private lemma isMidRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (hA : Ring.IsMidRing A) : Ring.IsMidRing B := by
  refine ⟨fun b ↦ (Ideal.isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero _).mpr fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hy
  have hx : x ∈ (⊥ : Ideal A).colon {φ.symm b} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
    apply φ.injective
    rw [map_mul, φ.apply_symm_apply, map_zero, hy]
  obtain ⟨n, hn, c, hc, hmul⟩ :=
    (Ideal.isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero _).mp
      (hA.isNPure_annihilator (φ.symm b)) x hx
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hc
  refine ⟨n, hn, φ c, ?_, ?_⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot,
      ← φ.apply_symm_apply b, ← map_mul, hc, map_zero]
  · rw [← map_pow, ← map_one φ, ← map_sub, ← map_mul, hmul, map_zero]

/-- Ring isomorphisms preserve the mid-ring property. -/
theorem RingEquiv.isMidRing_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.IsMidRing R ↔ Ring.IsMidRing S :=
  ⟨isMidRing_of_ringEquiv e, isMidRing_of_ringEquiv e.symm⟩

end MpAndMidRings

/-! ### 2. Strongly $\pi$-Regular Ideals and Zero-Dimensional Rings -/

section StronglyPiRegularIdeals

namespace Ideal

/-- An ideal `I` of a commutative semiring `R` is *strongly $\pi$-regular*
(`PaperLib.Ideal.IsStronglyPiRegular I`) if every `a ∈ I` admits `n ≥ 1` and `b ∈ I` such that
`a ^ n = a ^ (n + 1) * b`. -/
def IsStronglyPiRegular {R : Type*} [CommSemiring R] (I : Ideal R) : Prop :=
  ∀ a ∈ I, ∃ n ≥ 1, ∃ b ∈ I, a ^ n = a ^ (n + 1) * b

/-- Definitional expansion of `PaperLib.Ideal.IsStronglyPiRegular`. -/
lemma isStronglyPiRegular_def {R : Type*} [CommSemiring R] (I : Ideal R) :
    IsStronglyPiRegular I ↔ ∀ a ∈ I, ∃ n ≥ 1, ∃ b ∈ I, a ^ n = a ^ (n + 1) * b :=
  Iff.rfl

/-- Elementwise characterization of `PaperLib.Ideal.IsStronglyPiRegular`. -/
@[grind =]
theorem isStronglyPiRegular_iff {R : Type*} [CommSemiring R] {I : Ideal R} :
    IsStronglyPiRegular I ↔ ∀ a ∈ I, ∃ n ≥ 1, ∃ b ∈ I, a ^ n = a ^ (n + 1) * b :=
  Iff.rfl

/-- Every strongly $\pi$-regular ideal of a commutative ring is $N$-pure. -/
theorem IsStronglyPiRegular.isNPure {R : Type*} [CommRing R] {I : Ideal R}
    (hI : IsStronglyPiRegular I) : IsNPure I := by
  rw [isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero]
  intro a ha
  obtain ⟨n, hn, b, hb, hpow⟩ := hI a ha
  refine ⟨n, hn, a * b, I.mul_mem_left a hb, ?_⟩
  rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hpow, sub_self]

/-- The unit ideal `⊤` of a commutative semiring `R` is strongly $\pi$-regular if and only if
`R` is strongly $\pi$-regular (`_root_.IsStronglyPiRegular R`). -/
theorem isStronglyPiRegular_top_iff {R : Type*} [CommSemiring R] :
    IsStronglyPiRegular (⊤ : Ideal R) ↔ _root_.IsStronglyPiRegular R := by
  rw [CommSemiring.isStronglyPiRegular_iff_isRightStronglyPiRegular,
    isStronglyPiRegular_iff, isRightStronglyPiRegular_iff]
  simp only [Submodule.mem_top, forall_true_left, true_and]

end Ideal

namespace Ring

variable {R : Type*} [CommRing R]

/-- A commutative ring `R` has Krull dimension at most `0` if and only if it is strongly
$\pi$-regular. -/
theorem krullDimLE_zero_iff_isStronglyPiRegular :
    _root_.Ring.KrullDimLE 0 R ↔ _root_.IsStronglyPiRegular R := by
  rw [CommSemiring.isStronglyPiRegular_iff_isRightStronglyPiRegular,
    isRightStronglyPiRegular_iff, _root_.Ring.krullDimLE_zero_iff]
  constructor
  · intro hdim a
    by_contra h
    have htop : powAnnihilatorIdeal a ⊔ Ideal.span {a} ≠ ⊤ := by
      intro heq
      obtain ⟨r, hr, c, hc, hrc⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp heq)
      obtain ⟨n, hn, hrn⟩ := hr
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hc
      refine h ⟨n, hn, b, ?_⟩
      calc
        a ^ n = a ^ n * 1 := (mul_one _).symm
        _ = a ^ n * (r + a * b) := by rw [← hrc, ← hb]
        _ = r * a ^ n + a ^ (n + 1) * b := by rw [mul_add, pow_succ]; ring
        _ = a ^ (n + 1) * b := by rw [hrn, zero_add]
    obtain ⟨P, hPm, hPle⟩ := Ideal.exists_le_maximal _ htop
    have haP : a ∈ P := hPle (Submodule.mem_sup_right (Ideal.subset_span rfl))
    obtain ⟨q, hq, hqP, haq⟩ := exists_minimalPrime_le_notMem hPm.isPrime (le_sup_left.trans hPle)
    have hqm : q.IsMaximal := hdim q hq.isPrime
    exact haq ((hqm.eq_of_le hPm.ne_top hqP).symm ▸ haP)
  · intro hreg p hp
    refine ⟨hp.ne_top, fun J hpJ ↦ ?_⟩
    obtain ⟨a, haJ, hap⟩ := (IsConcreteLE.lt_iff_le_and_exists.mp hpJ).2
    obtain ⟨n, _, b, hab⟩ := hreg a
    have hmul : a ^ n * (1 - a * b) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hab, sub_self]
    have hmem : a ^ n * (1 - a * b) ∈ p := hmul ▸ p.zero_mem
    have h1ab : 1 - a * b ∈ p :=
      (hp.mem_or_mem hmem).resolve_left fun han ↦ hap (hp.mem_of_pow_mem n han)
    refine (Ideal.eq_top_iff_one J).mpr ?_
    have heq : (1 : R) = (1 - a * b) + a * b := by ring
    rw [heq]
    exact J.add_mem (hpJ.le h1ab) (J.mul_mem_right b haJ)

end Ring

end StronglyPiRegularIdeals

/-! ### 3. Localization Kernels (`Localization.AtPrime`) -/

section LocalizationKernels

namespace Ideal

variable {R : Type*} [CommRing R]

/-- For any prime ideal `p` of a commutative ring `R`, the radical of
`RingHom.ker (algebraMap R (Localization.AtPrime p))` equals the intersection of all minimal
prime ideals of `R` contained in `p`. -/
theorem radical_ker_atPrime_eq_sInf_minimalPrimes (p : Ideal R) [hp : p.IsPrime] :
    (RingHom.ker (algebraMap R (Localization.AtPrime p))).radical =
      sInf {q : Ideal R | q ∈ minimalPrimes R ∧ q ≤ p} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf fun q ⟨hq, hqp⟩ a ha ↦ ?_
    obtain ⟨n, hn⟩ := _root_.Ideal.mem_radical_iff.mp ha
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl] at hn
    obtain ⟨⟨s, hs⟩, hsa⟩ := hn
    have hsq : s ∉ q := fun hmem ↦ hs (hqp hmem)
    exact hq.isPrime.mem_of_pow_mem n ((hq.isPrime.mem_or_mem (hsa ▸ q.zero_mem)).resolve_left hsq)
  · intro a ha
    rw [RingHom.ker_eq_comap_bot, ← _root_.Ideal.comap_radical, _root_.Ideal.mem_comap]
    change algebraMap R (Localization.AtPrime p) a ∈ nilradical (Localization.AtPrime p)
    rw [nilradical_eq_sInf, Submodule.mem_sInf]
    intro (Q : Ideal (Localization.AtPrime p)) hQ
    obtain ⟨hQ'_prime, hQ'_disj⟩ :=
      (IsLocalization.isPrime_iff_isPrime_disjoint p.primeCompl (Localization.AtPrime p) Q).mp hQ
    let _ := hQ'_prime
    have hQ'_le : Q.under R ≤ p := fun x hx ↦
      not_not.mp fun hxp ↦ Set.disjoint_left.mp hQ'_disj hxp hx
    obtain ⟨q, hq, hqQ'⟩ := _root_.Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) bot_le
      (J := Q.under R)
    exact hqQ' (Submodule.mem_sInf.mp ha q ⟨hq, hqQ'.trans hQ'_le⟩)

end Ideal

end LocalizationKernels

/-! ### 4. Concrete Witnesses and Separations -/

section ConcreteWitnesses

/-- Every field is a mid-ring. -/
instance Field.instIsMidRing (K : Type*) [Field K] : Ring.IsMidRing K :=
  Ring.IsMidRing.of_isReduced_isMpRing K

/-- The ring of integers `ℤ` is a mid-ring. -/
instance Int.instIsMidRing : Ring.IsMidRing ℤ :=
  have : Ring.IsMpRing ℤ := Ring.IsMpRing.of_isDomain ℤ
  Ring.IsMidRing.of_isReduced_isMpRing ℤ

/-- `ZMod 4` is a mid-ring (hence also an mp-ring and Gelfand ring). -/
theorem ZMod.isMidRing_four : Ring.IsMidRing (ZMod 4) := by
  refine ⟨fun a ↦ Ideal.isNPure_iff.mpr fun x hx ↦ ?_⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hx
  have ha_cases : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases ha_cases a with rfl | rfl | rfl | rfl
  · refine ⟨1, ?_, by simp⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_zero]
  · refine ⟨0, zero_mem _, ?_⟩
    rw [mul_one] at hx
    simp [hx]
  · refine ⟨0, zero_mem _, _root_.mem_nilradical.mpr ⟨2, ?_⟩⟩
    have hnil : ∀ u : ZMod 4, u * 2 = 0 → (u * (1 - 0)) ^ 2 = 0 := by decide
    exact hnil x hx
  · refine ⟨0, zero_mem _, _root_.mem_nilradical.mpr ⟨1, ?_⟩⟩
    have h3 : ∀ u : ZMod 4, u * 3 = 0 → (u * (1 - 0)) ^ 1 = 0 := by decide
    exact h3 x hx

/-- `ZMod 4` is not reduced, witnessing a non-reduced mid-ring. -/
theorem ZMod.not_isReduced_four : ¬ IsReduced (ZMod 4) := by
  intro h
  have h2 : (2 : ZMod 4) ^ 2 = 0 := by decide
  have h0 : (2 : ZMod 4) ≠ 0 := by decide
  exact h0 (eq_zero_of_pow_eq_zero h2)

section MvPolynomialWitness

private noncomputable def evalXOneRingHom : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C fun i ↦ if i = 0 then 0 else Polynomial.X

private lemma evalXOneRingHom_eq_zero_iff (f : MvPolynomial (Fin 2) ℚ) :
    evalXOneRingHom f = 0 ↔ f ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)} := by
  constructor
  · intro hf
    let ι : Polynomial ℚ →+* MvPolynomial (Fin 2) ℚ :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
    have hsub : ∀ g : MvPolynomial (Fin 2) ℚ, g - ι (evalXOneRingHom g) ∈
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)} := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c =>
        simp [evalXOneRingHom, ι]
      | add p q hp hq =>
        simpa only [map_add, sub_add_sub_comm] using Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        fin_cases i
        · change p * MvPolynomial.X 0 - ι (evalXOneRingHom (p * MvPolynomial.X 0)) ∈
              Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)}
          have hev : evalXOneRingHom (p * MvPolynomial.X 0) = 0 := by
            simp [evalXOneRingHom]
          rw [hev, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
        · change p * MvPolynomial.X 1 - ι (evalXOneRingHom (p * MvPolynomial.X 1)) ∈
              Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)}
          have hev : evalXOneRingHom (p * MvPolynomial.X 1) =
              evalXOneRingHom p * Polynomial.X := by
            simp [evalXOneRingHom]
          rw [hev, map_mul, show ι Polynomial.X = MvPolynomial.X 1 from by simp [ι], ← sub_mul]
          exact Ideal.mul_mem_right (MvPolynomial.X 1) _ hp
    simpa [hf] using hsub f
  · intro hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    simp [evalXOneRingHom]

/-- `ℚ[X₀, X₁] / (X₀², X₀ X₁)` is an mp-ring (its nilradical `(X₀)` is its unique minimal
prime). -/
theorem Ring.isMpRing_mvPolynomial_quotient :
    Ring.IsMpRing
      (MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2,
          MvPolynomial.X 0 * MvPolynomial.X 1}) := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1}
  have hI_le : I ≤ RingHom.ker evalXOneRingHom := by
    rw [Ideal.span_le]
    rintro g (rfl | rfl) <;> simp [RingHom.mem_ker, evalXOneRingHom]
  let πbar : (MvPolynomial (Fin 2) ℚ ⧸ I) →+* Polynomial ℚ :=
    Ideal.Quotient.lift I evalXOneRingHom hI_le
  have hker_prime : (RingHom.ker πbar).IsPrime := by
    rw [RingHom.ker_eq_comap_bot]
    exact Ideal.IsPrime.comap πbar
  have hker_le_nil : RingHom.ker πbar ≤ nilradical (MvPolynomial (Fin 2) ℚ ⧸ I) := by
    rintro ⟨f⟩ hf
    have hfx : evalXOneRingHom f = 0 := hf
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp ((evalXOneRingHom_eq_zero_iff f).mp hfx)
    have hpow : (Ideal.Quotient.mk I f) ^ 2 = 0 := by
      change Ideal.Quotient.mk I (f ^ 2) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hg]
      have hsq : (MvPolynomial.X 0 * g) ^ 2 = g ^ 2 * MvPolynomial.X 0 ^ 2 := by ring
      rw [hsq]
      exact I.mul_mem_left (g ^ 2) (Ideal.subset_span (Set.mem_insert _ _))
    exact _root_.mem_nilradical.mpr ⟨2, hpow⟩
  have hnil_eq : nilradical (MvPolynomial (Fin 2) ℚ ⧸ I) = RingHom.ker πbar :=
    le_antisymm (nilradical_le_prime (RingHom.ker πbar)) hker_le_nil
  have hnil_prime : (nilradical (MvPolynomial (Fin 2) ℚ ⧸ I)).IsPrime := hnil_eq ▸ hker_prime
  refine ⟨fun P p₁ p₂ _ hp₁ hp₂ _ _ ↦ ?_⟩
  let _ := hp₁.isPrime
  let _ := hp₂.isPrime
  have heq₁ : p₁ = nilradical (MvPolynomial (Fin 2) ℚ ⧸ I) :=
    le_antisymm (hp₁.2 ⟨hnil_prime, bot_le⟩ (nilradical_le_prime p₁)) (nilradical_le_prime p₁)
  have heq₂ : p₂ = nilradical (MvPolynomial (Fin 2) ℚ ⧸ I) :=
    le_antisymm (hp₂.2 ⟨hnil_prime, bot_le⟩ (nilradical_le_prime p₂)) (nilradical_le_prime p₂)
  exact heq₁.trans heq₂.symm

/-- `ℚ[X₀, X₁] / (X₀², X₀ X₁)` is not a mid-ring, strictly separating `Ring.IsMpRing` from
`Ring.IsMidRing`. -/
theorem Ring.not_isMidRing_mvPolynomial_quotient :
    ¬ Ring.IsMidRing
      (MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2,
          MvPolynomial.X 0 * MvPolynomial.X 1}) := by
  intro hmid
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1}
  let xbar : MvPolynomial (Fin 2) ℚ ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let ybar : MvPolynomial (Fin 2) ℚ ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 1)
  have hy_col : ybar ∈ (⊥ : Ideal (MvPolynomial (Fin 2) ℚ ⧸ I)).colon {xbar} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
    change Ideal.Quotient.mk I (MvPolynomial.X 1 * MvPolynomial.X 0) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨n, _, b, hb, hmul⟩ :=
    (Ideal.isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero _).mp
      (hmid.isNPure_annihilator xbar) ybar hy_col
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hfx : f * MvPolynomial.X 0 ∈ I := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hb
    exact Ideal.Quotient.eq_zero_iff_mem.mp hb
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hfx
  have hf_eq : f = p * MvPolynomial.X 0 + q * MvPolynomial.X 1 := by
    refine mul_right_cancel₀ (MvPolynomial.X_ne_zero (R := ℚ) 0) ?_
    calc
      f * MvPolynomial.X 0
          = p * MvPolynomial.X 0 ^ 2 + q * (MvPolynomial.X 0 * MvPolynomial.X 1) := hpq.symm
      _ = (p * MvPolynomial.X 0 + q * MvPolynomial.X 1) * MvPolynomial.X 0 := by ring
  have hpow_mem : MvPolynomial.X 1 ^ n * (1 - f) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hmul
  have hI_le : I ≤ RingHom.ker evalXOneRingHom := by
    rw [Ideal.span_le]
    rintro g (rfl | rfl) <;> simp [RingHom.mem_ker, evalXOneRingHom]
  have hev0 : evalXOneRingHom (MvPolynomial.X 1 ^ n * (1 - f)) = 0 := hI_le hpow_mem
  have hpoly : Polynomial.X ^ n * (1 - evalXOneRingHom f) = 0 := by
    simpa [evalXOneRingHom] using hev0
  have h1f : evalXOneRingHom f = 1 :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero n Polynomial.X_ne_zero)) |>.symm
  have hcoeff0 : (evalXOneRingHom f).coeff 0 = 0 := by
    rw [hf_eq, map_add, map_mul, map_mul,
      show evalXOneRingHom (MvPolynomial.X 0) = 0 from by simp [evalXOneRingHom],
      show evalXOneRingHom (MvPolynomial.X 1) = Polynomial.X from by simp [evalXOneRingHom]]
    simp
  have hcoeff1 : (evalXOneRingHom f).coeff 0 = 1 := by
    rw [h1f, (AddMonoidAlgebra.coeff_one_zero (M := ℕ))]
  exact one_ne_zero (hcoeff1.symm.trans hcoeff0)

end MvPolynomialWitness

end ConcreteWitnesses

end PaperLib

end
