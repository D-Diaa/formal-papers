/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Ideal.Order
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.Length

/-!
# Height-One Valuations, Localized Characteristic Ideals, and Congruence Bounds

This module develops height-one prime valuation, localization, descent, and congruence-ideal
machinery for Iwasawa characteristic divisors and characteristic ideals. It introduces the `ℕ∞`
local orders `heightOneIdealOrder` and `heightOneOrder` with DVR valuation calculus and height-one
membership/containment criteria for `charIdeal`, establishes height-one prime correspondence,
local-length invariance, and base change of `charDivisor`/`charIdeal` under localization, proves
divisibility descent across localizations together with a `[Nontrivial]` sharpness counterexample,
and establishes congruence-ideal order lower bounds from quotient maps, linear functionals, and
perturbed eigenvectors.

## Main declarations

- `TauCeti.Iwasawa.heightOneIdealOrder`, `TauCeti.Iwasawa.heightOneOrder`,
  `TauCeti.Iwasawa.le_heightOneIdealOrder_iff`, `TauCeti.Iwasawa.le_heightOneOrder_iff`,
  `TauCeti.Iwasawa.heightOneIdealOrder_eq_orderAt`, `TauCeti.Iwasawa.heightOneIdealOrder_anti`,
  `TauCeti.Iwasawa.heightOneOrder_eq_addVal`, `TauCeti.Iwasawa.heightOneOrder_mul`,
  `TauCeti.Iwasawa.heightOneOrder_eq_top_iff`.
- `TauCeti.Iwasawa.mem_charIdeal_iff_forall_height_eq_one`,
  `TauCeti.Iwasawa.mem_charIdeal_iff_forall_height_eq_one_length`,
  `TauCeti.Iwasawa.charIdeal_le_span_singleton_iff`,
  `TauCeti.Iwasawa.charIdeal_le_span_singleton_iff_length`.
- `TauCeti.Iwasawa.heightOnePrimeLocalizationEquiv`,
  `TauCeti.Iwasawa.heightOneIdealOrder_map_localization`,
  `TauCeti.Iwasawa.heightOneOrder_algebraMap_localization`,
  `TauCeti.Iwasawa.length_localizedModule_localization_atPrime`,
  `TauCeti.Iwasawa.charDivisor_localizedModule_apply`,
  `TauCeti.Iwasawa.map_charIdeal_localization`,
  `TauCeti.Iwasawa.charIdeal_localizedModule_le_span_singleton_iff`.
- `TauCeti.Iwasawa.charIdeal_localizedModule_le_of_localizedModule_le`,
  `TauCeti.Iwasawa.charIdeal_le_span_singleton_of_localizedModule_le`,
  `TauCeti.Iwasawa.charIdeal_localized_powers_three_int_quotient_four_sharpness`.
- `TauCeti.Iwasawa.le_heightOneIdealOrder_comap_of_quotient_factor`,
  `TauCeti.Iwasawa.le_heightOneIdealOrder_comap_of_module_functional`,
  `TauCeti.Iwasawa.heightOneOrder_le_heightOneIdealOrder_comap_of_eigenvector`,
  `TauCeti.Iwasawa.heightOneIdealOrder_int_quotient_twelve_congruence_witness`.
-/

public section

open IsLocalRing

namespace TauCeti.Iwasawa

/-! ### 1. Local ideal and element orders at prime ideals -/

section HeightOneOrder

variable {A : Type*} [CommRing A]

/-- The local order $\mathrm{ord}_P(I) \in \mathbb{N}_\infty$ of an ideal $I \trianglelefteq A$ at
a prime ideal $P \trianglelefteq A$. -/
noncomputable def heightOneIdealOrder (P : Ideal A) [P.IsPrime] (I : Ideal A) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ k : ℕ, (k : ℕ∞) ≤ n →
    I.map (algebraMap A (Localization.AtPrime P)) ≤ maximalIdeal (Localization.AtPrime P) ^ k}

/-- Definitional expansion of `heightOneIdealOrder`. -/
theorem heightOneIdealOrder_def (P : Ideal A) [P.IsPrime] (I : Ideal A) :
    heightOneIdealOrder P I = sSup {n : ℕ∞ | ∀ k : ℕ, (k : ℕ∞) ≤ n →
      I.map (algebraMap A (Localization.AtPrime P)) ≤
        maximalIdeal (Localization.AtPrime P) ^ k} := by rw [heightOneIdealOrder]

/-- The local order $\mathrm{ord}_P(x) \in \mathbb{N}_\infty$ of $x \in A$ at a prime $P$, defined
as `heightOneIdealOrder P (Ideal.span {x})`. -/
noncomputable def heightOneOrder (P : Ideal A) [P.IsPrime] (x : A) : ℕ∞ :=
  heightOneIdealOrder P (Ideal.span {x})

/-- Definitional expansion of `heightOneOrder`. -/
theorem heightOneOrder_def (P : Ideal A) [P.IsPrime] (x : A) :
    heightOneOrder P x = heightOneIdealOrder P (Ideal.span {x}) := by rw [heightOneOrder]

/-- Finite threshold characterization: $(m : \mathbb{N}_\infty) \le \mathrm{ord}_P(I)$ iff
$I A_P \subseteq \mathfrak{m}_P^m$. -/
@[simp, grind =]
theorem le_heightOneIdealOrder_iff (P : Ideal A) [P.IsPrime] (I : Ideal A) (m : ℕ) :
    (m : ℕ∞) ≤ heightOneIdealOrder P I ↔
      I.map (algebraMap A (Localization.AtPrime P)) ≤
        maximalIdeal (Localization.AtPrime P) ^ m := by
  rw [heightOneIdealOrder_def]
  refine ⟨fun hm ↦ ?_, fun hm ↦
    le_sSup fun k hk ↦ hm.trans (Ideal.pow_le_pow_right (Nat.cast_le.mp hk))⟩
  rcases m with _ | m
  · simp
  · have hlt : (m : ℕ∞) < _ := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hm
    obtain ⟨n, hn_mem, hn_lt⟩ := lt_sSup_iff.mp hlt
    exact hn_mem (m + 1) (by simpa [ENat.natCast_add_one_le_iff] using hn_lt)

/-- Finite threshold characterization: $(m : \mathbb{N}_\infty) \le \mathrm{ord}_P(x)$ iff the
image of $x$ in $A_P$ lies in $\mathfrak{m}_P^m$. -/
@[simp, grind =]
theorem le_heightOneOrder_iff (P : Ideal A) [P.IsPrime] (x : A) (m : ℕ) :
    (m : ℕ∞) ≤ heightOneOrder P x ↔
      algebraMap A (Localization.AtPrime P) x ∈ maximalIdeal (Localization.AtPrime P) ^ m := by
  rw [heightOneOrder_def, le_heightOneIdealOrder_iff, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem]

/-- `heightOneIdealOrder P I` agrees with `Ideal.orderAt I ⟨P, _⟩`. -/
theorem heightOneIdealOrder_eq_orderAt (P : Ideal A) [P.IsPrime] (I : Ideal A) :
    heightOneIdealOrder P I = I.orderAt ⟨P, ‹_›⟩ :=
  ENat.eq_of_forall_natCast_le_iff fun m ↦ by
    rw [le_heightOneIdealOrder_iff, Ideal.natCast_le_orderAt_iff]

/-- Congruence of `heightOneIdealOrder` along prime-ideal equality. -/
theorem heightOneIdealOrder_congr {P₁ P₂ : Ideal A} [P₁.IsPrime] [P₂.IsPrime] (hP : P₁ = P₂)
    (I : Ideal A) : heightOneIdealOrder P₁ I = heightOneIdealOrder P₂ I := by subst hP; rfl

/-- Congruence of `heightOneOrder` along prime-ideal equality. -/
theorem heightOneOrder_congr {P₁ P₂ : Ideal A} [P₁.IsPrime] [P₂.IsPrime] (hP : P₁ = P₂) (x : A) :
    heightOneOrder P₁ x = heightOneOrder P₂ x := by subst hP; rfl

/-- Inclusion of ideals reverses `heightOneIdealOrder`: $I \le J \implies
\mathrm{ord}_P(J) \le \mathrm{ord}_P(I)$. -/
theorem heightOneIdealOrder_anti (P : Ideal A) [P.IsPrime] {I J : Ideal A} (h : I ≤ J) :
    heightOneIdealOrder P J ≤ heightOneIdealOrder P I := by
  rw [heightOneIdealOrder_eq_orderAt, heightOneIdealOrder_eq_orderAt]
  exact Ideal.orderAt_anti h ⟨P, ‹_›⟩

/-- If $x \in I$, then $\mathrm{ord}_P(I) \le \mathrm{ord}_P(x)$. -/
theorem heightOneIdealOrder_le_heightOneOrder_of_mem (P : Ideal A) [P.IsPrime] {I : Ideal A}
    {x : A} (hx : x ∈ I) : heightOneIdealOrder P I ≤ heightOneOrder P x :=
  heightOneOrder_def P x ▸ heightOneIdealOrder_anti P ((Ideal.span_singleton_le_iff_mem I).mpr hx)

@[simp] theorem heightOneIdealOrder_bot (P : Ideal A) [P.IsPrime] : heightOneIdealOrder P ⊥ = ⊤ :=
  (heightOneIdealOrder_eq_orderAt P ⊥).trans (Ideal.orderAt_bot _)

@[simp] theorem heightOneIdealOrder_top (P : Ideal A) [P.IsPrime] : heightOneIdealOrder P ⊤ = 0 :=
  (heightOneIdealOrder_eq_orderAt P ⊤).trans (Ideal.orderAt_top _)

theorem one_le_heightOneIdealOrder_iff (P : Ideal A) [P.IsPrime] (I : Ideal A) :
    1 ≤ heightOneIdealOrder P I ↔ I ≤ P := by
  rw [heightOneIdealOrder_eq_orderAt, Ideal.one_le_orderAt_iff]

@[simp] theorem heightOneIdealOrder_eq_zero_iff (P : Ideal A) [P.IsPrime] (I : Ideal A) :
    heightOneIdealOrder P I = 0 ↔ ¬ I ≤ P := by
  rw [heightOneIdealOrder_eq_orderAt, Ideal.orderAt_eq_zero_iff]

@[simp] theorem heightOneIdealOrder_sup (P : Ideal A) [P.IsPrime] (I J : Ideal A) :
    heightOneIdealOrder P (I ⊔ J) = min (heightOneIdealOrder P I) (heightOneIdealOrder P J) := by
  rw [heightOneIdealOrder_eq_orderAt, heightOneIdealOrder_eq_orderAt,
    heightOneIdealOrder_eq_orderAt, Ideal.orderAt_sup]

@[simp] theorem heightOneOrder_zero (P : Ideal A) [P.IsPrime] : heightOneOrder P (0 : A) = ⊤ := by
  rw [heightOneOrder_def, Ideal.span_singleton_zero, heightOneIdealOrder_bot]

@[simp] theorem heightOneOrder_one (P : Ideal A) [P.IsPrime] : heightOneOrder P (1 : A) = 0 := by
  rw [heightOneOrder_def, Ideal.span_singleton_one, heightOneIdealOrder_top]

theorem one_le_heightOneOrder_iff (P : Ideal A) [P.IsPrime] (x : A) :
    1 ≤ heightOneOrder P x ↔ x ∈ P := by
  rw [heightOneOrder_def, one_le_heightOneIdealOrder_iff, Ideal.span_singleton_le_iff_mem]

@[simp] theorem heightOneOrder_eq_zero_iff (P : Ideal A) [P.IsPrime] (x : A) :
    heightOneOrder P x = 0 ↔ x ∉ P := by
  rw [heightOneOrder_def, heightOneIdealOrder_eq_zero_iff, Ideal.span_singleton_le_iff_mem]

/-- Divisibility increases element order: $x \mid y \implies \mathrm{ord}_P(x) \le
\mathrm{ord}_P(y)$. -/
theorem heightOneOrder_dvd (P : Ideal A) [P.IsPrime] {x y : A} (h : x ∣ y) :
    heightOneOrder P x ≤ heightOneOrder P y := by
  rw [heightOneOrder_def, heightOneOrder_def]
  exact heightOneIdealOrder_anti P (Ideal.span_singleton_le_span_singleton.mpr h)

/-- Ultrametric inequality:
$\min(\mathrm{ord}_P(x), \mathrm{ord}_P(y)) \le \mathrm{ord}_P(x + y)$. -/
theorem min_heightOneOrder_le_add (P : Ideal A) [P.IsPrime] (x y : A) :
    min (heightOneOrder P x) (heightOneOrder P y) ≤ heightOneOrder P (x + y) := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
  rw [le_min_iff, le_heightOneOrder_iff, le_heightOneOrder_iff] at hm
  rw [le_heightOneOrder_iff, map_add]
  exact Ideal.add_mem _ hm.1 hm.2

end HeightOneOrder

/-! ### Discrete valuation properties and characteristic-ideal valuation criteria -/

section DiscreteValuation

variable {A : Type*} [CommRing A]

/-- Over a DVR localization $A_P$, `heightOneOrder P x` equals `IsDiscreteValuationRing.addVal`. -/
theorem heightOneOrder_eq_addVal (P : Ideal A) [P.IsPrime]
    [IsDomain (Localization.AtPrime P)] [IsDiscreteValuationRing (Localization.AtPrime P)]
    (x : A) : heightOneOrder P x =
      IsDiscreteValuationRing.addVal (Localization.AtPrime P)
        (algebraMap A (Localization.AtPrime P) x) :=
  ENat.eq_of_forall_natCast_le_iff fun m ↦ by
    rw [le_heightOneOrder_iff, TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]

/-- Over a DVR localization $A_P$, `heightOneOrder P` converts multiplication into addition. -/
theorem heightOneOrder_mul (P : Ideal A) [P.IsPrime]
    [IsDomain (Localization.AtPrime P)] [IsDiscreteValuationRing (Localization.AtPrime P)]
    (x y : A) : heightOneOrder P (x * y) = heightOneOrder P x + heightOneOrder P y := by
  rw [heightOneOrder_eq_addVal, heightOneOrder_eq_addVal, heightOneOrder_eq_addVal, map_mul,
    IsDiscreteValuationRing.addVal_mul]

/-- Over a DVR localization $A_P$, $\mathrm{ord}_P(x^n) = n \cdot \mathrm{ord}_P(x)$. -/
@[simp]
theorem heightOneOrder_pow (P : Ideal A) [P.IsPrime]
    [IsDomain (Localization.AtPrime P)] [IsDiscreteValuationRing (Localization.AtPrime P)]
    (x : A) (n : ℕ) : heightOneOrder P (x ^ n) = n • heightOneOrder P x := by
  rw [heightOneOrder_eq_addVal, heightOneOrder_eq_addVal, map_pow,
    IsDiscreteValuationRing.addVal_pow]

/-- Over a DVR localization $A_P$, $\mathrm{ord}_P(x) = \top$ iff $x$ maps to $0$ in $A_P$. -/
theorem heightOneOrder_eq_top_iff_algebraMap_eq_zero (P : Ideal A) [P.IsPrime]
    [IsDomain (Localization.AtPrime P)] [IsDiscreteValuationRing (Localization.AtPrime P)]
    (x : A) : heightOneOrder P x = ⊤ ↔ algebraMap A (Localization.AtPrime P) x = 0 := by
  rw [heightOneOrder_eq_addVal, IsDiscreteValuationRing.addVal_eq_top_iff]

/-- Over a domain $A$ with DVR localization $A_P$, $\mathrm{ord}_P(x) = \top$ iff $x = 0$. -/
@[simp]
theorem heightOneOrder_eq_top_iff [IsDomain A] (P : Ideal A) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime P)] {x : A} :
    heightOneOrder P x = ⊤ ↔ x = 0 := by
  rw [heightOneOrder_eq_top_iff_algebraMap_eq_zero,
    map_eq_zero_iff _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)]

end DiscreteValuation

section CharIdealValuation

private lemma prime_pow_dvd_of_dvd_mul_left_ufd {A : Type*} [CommRing A] [IsDomain A] {p s x : A}
    (hp : Prime p) (hs : ¬ p ∣ s) : ∀ k : ℕ, p ^ k ∣ s * x → p ^ k ∣ x
  | 0, _ => by rw [pow_zero]; exact one_dvd x
  | k + 1, ⟨c, hc⟩ => by
    have hp_sx : p ∣ s * x := ⟨p ^ k * c, by rw [pow_succ'] at hc; linear_combination hc⟩
    obtain ⟨y, rfl⟩ := (hp.dvd_or_dvd hp_sx).resolve_left hs
    have hcancel : s * y = p ^ k * c :=
      mul_left_cancel₀ hp.ne_zero (by rw [pow_succ'] at hc; linear_combination hc)
    obtain ⟨z, rfl⟩ := prime_pow_dvd_of_dvd_mul_left_ufd hp hs k ⟨c, hcancel⟩
    exact ⟨z, by rw [pow_succ']; ring⟩

private lemma le_span_singleton_of_forall_height_one_map_le {A : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] {I : Ideal A} {g : A}
    (hg : g ≠ 0)
    (hloc : ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height = 1 →
      I.map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) ≤
        (Ideal.span {g}).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))) :
    I ≤ Ideal.span {g} := by
  intro x hx
  rw [Ideal.mem_span_singleton]
  induction g using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hg
  | h1 hu => exact hu.dvd
  | @hpr p k hp =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero]; exact one_dvd x
    · let 𝔭 : PrimeSpectrum A := ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩
      have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
      have h𝔭_ht : 𝔭.asIdeal.height = 1 :=
        Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit
      have hxloc := hloc 𝔭 h𝔭_ht (Ideal.mem_map_of_mem _ hx)
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.asIdeal.primeCompl] at hxloc
      obtain ⟨s, hs, hsx⟩ := hxloc
      exact prime_pow_dvd_of_dvd_mul_left_ufd hp
        (by simpa [𝔭, Ideal.mem_span_singleton] using hs) k (Ideal.mem_span_singleton.mp hsx)
  | @hcp u v huv ihu ihv =>
    exact huv.mul_dvd
      (ihu (left_ne_zero_of_mul hg) fun 𝔭 h𝔭 ↦ (hloc 𝔭 h𝔭).trans <|
        Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right u v)))
      (ihv (right_ne_zero_of_mul hg) fun 𝔭 h𝔭 ↦ (hloc 𝔭 h𝔭).trans <|
        Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left v u)))

private lemma map_charIdeal_atPrime_eq {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    (charIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (𝔭.asIdeal ^ charDivisor A M 𝔭).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  classical
  let R := Localization.AtPrime 𝔭.asIdeal
  rw [charIdeal_def, ← Finsupp.mul_prod_erase' (charDivisor A M) 𝔭 _ fun _ ↦ pow_zero _,
    Ideal.map_mul]
  suffices htop :
      (((charDivisor A M).erase 𝔭).prod fun 𝔮 n ↦ 𝔮.asIdeal ^ n).map (algebraMap A R) = ⊤ by
    rw [htop, Ideal.mul_top]
  rw [← Ideal.mapHom_apply, map_finsuppProd, Finsupp.prod, ← Ideal.one_eq_top]
  refine Finset.prod_eq_one fun 𝔮 h𝔮 ↦ ?_
  rw [Finsupp.support_erase, Finset.mem_erase] at h𝔮
  have h𝔮_ht : 𝔮.asIdeal.height = 1 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h𝔮.2 (charDivisor_apply_of_height_ne_one hne)
  have hnotle : ¬ 𝔮.asIdeal ≤ 𝔭.asIdeal := fun hle ↦ by
    have : 𝔮.asIdeal.FiniteHeight := ⟨.inr (by simp [h𝔮_ht])⟩
    exact h𝔮.1 (PrimeSpectrum.ext (𝔮.asIdeal.eq_of_le_of_height_le hle (h𝔭.trans h𝔮_ht.symm).le))
  obtain ⟨s, hs𝔮, hs𝔭⟩ := Set.not_subset.mp hnotle
  rw [Ideal.mapHom_apply, Ideal.map_pow,
    (𝔮.asIdeal.map (algebraMap A R)).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem _ hs𝔮)
      (IsLocalization.map_units R (⟨s, hs𝔭⟩ : 𝔭.asIdeal.primeCompl)),
    ← Ideal.one_eq_top, one_pow]

private lemma charIdeal_ne_bot_of_domain {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] : charIdeal A M ≠ ⊥ := by
  classical
  intro hbot
  rw [charIdeal_def, Finsupp.prod] at hbot
  have hbotp : (⊥ : Ideal A).IsPrime := inferInstance
  obtain ⟨𝔭, h𝔭, hle⟩ := hbotp.prod_le.mp hbot.le
  have hht : 𝔭.asIdeal.height = 1 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h𝔭 (charDivisor_apply_of_height_ne_one hne)
  exact 𝔭.asIdeal.ne_bot_of_height_eq_one hht (le_bot_iff.mp (hbotp.le_of_pow_le hle))

/-- Over a Noetherian integrally closed domain $A$, the local order of $\mathrm{char}_A(M)$ at any
height-one prime $\mathfrak{p}$ equals $\mathrm{div}_A(M)(\mathfrak{p})$. -/
theorem heightOneIdealOrder_charIdeal_of_height_eq_one
    {A M : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [AddCommGroup M] [Module A M] {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    heightOneIdealOrder 𝔭.asIdeal (charIdeal A M) = (charDivisor A M 𝔭 : ℕ∞) := by
  let R := Localization.AtPrime 𝔭.asIdeal
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 R
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmap : (charIdeal A M).map (algebraMap A R) = maximalIdeal R ^ charDivisor A M 𝔭 := by
    rw [map_charIdeal_atPrime_eq h𝔭, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  refine ENat.eq_of_forall_natCast_le_iff fun m ↦ ?_
  rw [le_heightOneIdealOrder_iff, hmap, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, hϖ.addVal_pow, hϖ.addVal_pow]

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
  {M : Type*} [AddCommGroup M] [Module A M]

/-- **Height-one valuation membership criterion for $\mathrm{char}_A(M)$** over a Noetherian UFD. -/
theorem mem_charIdeal_iff_forall_height_eq_one {x : A} :
    x ∈ charIdeal A M ↔
      ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 →
        (charDivisor A M 𝔭 : ℕ∞) ≤ heightOneOrder 𝔭.asIdeal x := by
  refine ⟨fun hx 𝔭 h𝔭 ↦ ?_, fun h ↦ ?_⟩
  · rw [← heightOneIdealOrder_charIdeal_of_height_eq_one h𝔭]
    exact heightOneIdealOrder_le_heightOneOrder_of_mem 𝔭.asIdeal hx
  · obtain ⟨g, hg⟩ := (charIdeal_isPrincipal (A := A) (M := M)).principal
    rw [Ideal.submodule_span_eq] at hg
    have hg0 : g ≠ 0 := fun h0 ↦
      charIdeal_ne_bot_of_domain (A := A) (M := M) (by simpa [h0] using hg)
    rw [← Ideal.span_singleton_le_iff_mem, hg]
    refine le_span_singleton_of_forall_height_one_map_le hg0 fun 𝔭 h𝔭 ↦ ?_
    rw [← hg, map_charIdeal_atPrime_eq h𝔭, Ideal.map_pow,
      Localization.AtPrime.map_eq_maximalIdeal, ← le_heightOneIdealOrder_iff, ← heightOneOrder_def]
    exact h 𝔭 h𝔭

/-- **Height-one local-length membership criterion for $\mathrm{char}_A(M)$** for finitely
generated torsion modules over a Noetherian UFD. -/
theorem mem_charIdeal_iff_forall_height_eq_one_length [Module.Finite A M]
    (hM : Module.IsTorsion A M) {x : A} :
    x ∈ charIdeal A M ↔
      ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 →
        Module.length (Localization.AtPrime 𝔭.asIdeal)
          (LocalizedModule 𝔭.asIdeal.primeCompl M) ≤ heightOneOrder 𝔭.asIdeal x := by
  rw [mem_charIdeal_iff_forall_height_eq_one]
  exact forall₂_congr fun 𝔭 h𝔭 ↦ by rw [coe_charDivisor_apply hM h𝔭]

/-- **Height-one valuation containment criterion for $\mathrm{char}_A(M) \le (f)$** ($f \neq 0$)
over a Noetherian UFD. -/
theorem charIdeal_le_span_singleton_iff {f : A} (hf : f ≠ 0) :
    charIdeal A M ≤ Ideal.span {f} ↔
      ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 →
        heightOneOrder 𝔭.asIdeal f ≤ (charDivisor A M 𝔭 : ℕ∞) := by
  refine ⟨fun hle 𝔭 h𝔭 ↦ ?_,
    fun h ↦ le_span_singleton_of_forall_height_one_map_le hf fun 𝔭 h𝔭 ↦ ?_⟩
  · rw [← heightOneIdealOrder_charIdeal_of_height_eq_one h𝔭, heightOneOrder_def]
    exact heightOneIdealOrder_anti 𝔭.asIdeal hle
  · let R := Localization.AtPrime 𝔭.asIdeal
    have : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 R
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    rw [map_charIdeal_atPrime_eq h𝔭, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal,
      hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_span_singleton, ← IsDiscreteValuationRing.addVal_le_iff_dvd,
      hϖ.addVal_pow, ← heightOneOrder_eq_addVal]
    exact h 𝔭 h𝔭

/-- **Height-one local-length containment criterion for $\mathrm{char}_A(M) \le (f)$** ($f \neq 0$)
for finitely generated torsion modules over a Noetherian UFD. -/
theorem charIdeal_le_span_singleton_iff_length [Module.Finite A M] (hM : Module.IsTorsion A M)
    {f : A} (hf : f ≠ 0) :
    charIdeal A M ≤ Ideal.span {f} ↔
      ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 →
        heightOneOrder 𝔭.asIdeal f ≤
          Module.length (Localization.AtPrime 𝔭.asIdeal)
            (LocalizedModule 𝔭.asIdeal.primeCompl M) := by
  rw [charIdeal_le_span_singleton_iff hf]
  exact forall₂_congr fun 𝔭 h𝔭 ↦ by rw [coe_charDivisor_apply hM h𝔭]

end CharIdealValuation

/-! ### 2. Localization of height-one primes, `charDivisor`, and `charIdeal` -/

section LocalizationCorrespondence

variable {A : Type*} [CommRing A]

/-- Contraction from `Localization S` to `A` preserves the height of every prime ideal. -/
private lemma height_comap_localization (S : Submonoid A) (𝔮 : PrimeSpectrum (Localization S)) :
    (PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮).asIdeal.height = 𝔮.asIdeal.height :=
  IsLocalization.height_under S 𝔮.asIdeal

/-- Every prime of `Localization S` contracts to a prime of `A` disjoint from `S`. -/
theorem disjoint_comap_localization (S : Submonoid A) (𝔮 : PrimeSpectrum (Localization S)) :
    Disjoint ((PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮).asIdeal : Set A) S :=
  ((IsLocalization.isPrime_iff_isPrime_disjoint S (Localization S) 𝔮.asIdeal).mp
    𝔮.isPrime).2.symm

/-- **Height-preserving prime correspondence under localization**: height-one primes of
`Localization S` correspond bijectively to height-one primes of `A` disjoint from `S`. -/
def heightOnePrimeLocalizationEquiv (S : Submonoid A) :
    {𝔮 : PrimeSpectrum (Localization S) // 𝔮.asIdeal.height = 1} ≃
      {𝔭 : PrimeSpectrum A // 𝔭.asIdeal.height = 1 ∧ Disjoint (𝔭.asIdeal : Set A) S} where
  toFun 𝔮 := ⟨PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮.1,
    (height_comap_localization S 𝔮.1).trans 𝔮.2, disjoint_comap_localization S 𝔮.1⟩
  invFun 𝔭 :=
    ⟨⟨𝔭.1.asIdeal.map (algebraMap A (Localization S)),
        IsLocalization.isPrime_of_isPrime_disjoint S (Localization S) 𝔭.1.asIdeal 𝔭.1.isPrime
          𝔭.2.2.symm⟩,
      (IsLocalization.height_map_of_disjoint S 𝔭.1.asIdeal 𝔭.2.2.symm).trans 𝔭.2.1⟩
  left_inv 𝔮 := Subtype.ext <| PrimeSpectrum.ext <|
    IsLocalization.map_under S (Localization S) 𝔮.1.asIdeal
  right_inv 𝔭 := Subtype.ext <| PrimeSpectrum.ext <|
    IsLocalization.under_map_of_isPrime_disjoint S (Localization S) 𝔭.1.isPrime 𝔭.2.2.symm

@[simp]
theorem heightOnePrimeLocalizationEquiv_apply_coe (S : Submonoid A)
    (𝔮 : {𝔮 : PrimeSpectrum (Localization S) // 𝔮.asIdeal.height = 1}) :
    (heightOnePrimeLocalizationEquiv S 𝔮 : PrimeSpectrum A) =
      PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮.1 := by
  rw [heightOnePrimeLocalizationEquiv]; rfl

@[simp]
theorem heightOnePrimeLocalizationEquiv_symm_apply_asIdeal (S : Submonoid A)
    (𝔭 : {𝔭 : PrimeSpectrum A // 𝔭.asIdeal.height = 1 ∧ Disjoint (𝔭.asIdeal : Set A) S}) :
    ((heightOnePrimeLocalizationEquiv S).symm 𝔭 : PrimeSpectrum (Localization S)).asIdeal =
      𝔭.1.asIdeal.map (algebraMap A (Localization S)) := by
  rw [heightOnePrimeLocalizationEquiv]; rfl

private lemma map_maximalIdeal_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂) :
    (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ := by
  have hmax : (Ideal.map e (maximalIdeal R₁)).IsMaximal := by
    rw [← Ideal.comap_symm e]
    exact Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective
  exact eq_maximalIdeal hmax

/-- Local ideal order at $\mathfrak{q} \in \mathrm{Spec}(S^{-1} A)$ of $I S^{-1} A$ agrees with the
local ideal order of $I$ at $\mathfrak{q} \cap A$. -/
theorem heightOneIdealOrder_map_localization (S : Submonoid A)
    (𝔮 : PrimeSpectrum (Localization S)) (I : Ideal A) :
    heightOneIdealOrder 𝔮.asIdeal (I.map (algebraMap A (Localization S))) =
      heightOneIdealOrder (𝔮.asIdeal.comap (algebraMap A (Localization S))) I := by
  let Q := 𝔮.asIdeal
  let P := Q.comap (algebraMap A (Localization S))
  let σ := IsLocalization.localizationLocalizationAtPrimeIsoLocalization S Q
  let e : Localization.AtPrime P ≃+* Localization.AtPrime Q := σ.toRingEquiv
  have map_equiv_le (J K : Ideal (Localization.AtPrime P)) :
      J.map e.toRingHom ≤ K.map e.toRingHom ↔ J ≤ K :=
    ⟨fun h ↦ by
      simpa only [Ideal.map_map, e.symm_toRingHom_comp_toRingHom, Ideal.map_id] using
        Ideal.map_mono (f := e.symm.toRingHom) h, fun h ↦ Ideal.map_mono h⟩
  refine ENat.eq_of_forall_natCast_le_iff fun m ↦ ?_
  rw [le_heightOneIdealOrder_iff, le_heightOneIdealOrder_iff]
  have hmax : (maximalIdeal (Localization.AtPrime P) ^ m).map e.toRingHom =
      maximalIdeal (Localization.AtPrime Q) ^ m := by
    rw [Ideal.map_pow, map_maximalIdeal_ringEquiv e]
  have hI : (I.map (algebraMap A (Localization S))).map (algebraMap _ (Localization.AtPrime Q)) =
      (I.map (algebraMap A (Localization.AtPrime P))).map e.toRingHom := by
    rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (Ideal.map · I) (RingHom.ext fun x ↦ (σ.commutes x).symm)
  rw [hI, ← hmax, map_equiv_le]

/-- Local element order of `algebraMap A (Localization S) x` at `𝔮` agrees with the order of `x`
at `𝔮.asIdeal.comap (algebraMap A (Localization S))`. -/
@[simp]
theorem heightOneOrder_algebraMap_localization (S : Submonoid A)
    (𝔮 : PrimeSpectrum (Localization S)) (x : A) :
    heightOneOrder 𝔮.asIdeal (algebraMap A (Localization S) x) =
      heightOneOrder (𝔮.asIdeal.comap (algebraMap A (Localization S))) x := by
  rw [heightOneOrder_def, heightOneOrder_def, ← Set.image_singleton, ← Ideal.map_span,
    heightOneIdealOrder_map_localization]

private lemma algebraMap_localization_smul_mk {M : Type*} [AddCommGroup M] [Module A M]
    (S : Submonoid A) (a : A) (n : M) (s : S) :
    algebraMap A (Localization S) a • LocalizedModule.mk n s = LocalizedModule.mk (a • n) s := by
  rw [algebraMap_smul, LocalizedModule.smul'_mk]

private noncomputable def doubleLocalizedModuleMap {M : Type*} [AddCommGroup M] [Module A M]
    (S : Submonoid A) (Q : Ideal (Localization S)) [Q.IsPrime] :
    LocalizedModule (Q.comap (algebraMap A (Localization S))).primeCompl M →ₛₗ[
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization S Q).toRingHom]
      LocalizedModule Q.primeCompl (LocalizedModule S M) where
  toFun x := x.liftOn
    (fun p ↦ LocalizedModule.mk (LocalizedModule.mk p.1 1) ⟨algebraMap A _ p.2.1, p.2.2⟩)
    fun ⟨m, p⟩ ⟨m', p'⟩ ⟨u, hu⟩ ↦ LocalizedModule.mk_eq.mpr ⟨⟨algebraMap A _ u.1, u.2⟩, by
      simp only [Submonoid.smul_def, algebraMap_localization_smul_mk] at hu ⊢
      exact congrArg (LocalizedModule.mk · 1) hu⟩
  map_add' x y := by
    induction x using LocalizedModule.induction_on with | h m p => ?_
    induction y using LocalizedModule.induction_on with | h m' p' => ?_
    rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
      LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk]
    simp only [Submonoid.smul_def, algebraMap_localization_smul_mk, LocalizedModule.mk_add_mk,
      one_mul, one_smul]
    exact congrArg _ (Subtype.ext (map_mul (algebraMap A (Localization S)) p.1 p'.1))
  map_smul' c x := by
    induction c using Localization.induction_on with | H r => ?_
    induction x using LocalizedModule.induction_on with | h m p => ?_
    rcases r with ⟨a, q⟩
    let σ := IsLocalization.localizationLocalizationAtPrimeIsoLocalization S Q
    have hσ : σ.toRingHom (Localization.mk a q) =
        Localization.mk (algebraMap A (Localization S) a) ⟨algebraMap A _ q.1, q.2⟩ := by
      rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply,
        IsLocalization.eq_mk'_iff_mul_eq]
      change σ (IsLocalization.mk' _ a q) * algebraMap A (Localization.AtPrime Q) q.1 =
        algebraMap A (Localization.AtPrime Q) a
      rw [← σ.commutes q.1, ← σ.commutes a, ← map_mul, IsLocalization.mk'_spec]
    dsimp only
    rw [LocalizedModule.mk_smul_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
    change LocalizedModule.mk (LocalizedModule.mk (a • m) 1)
        ⟨algebraMap A (Localization S) (q * p).1, (q * p).2⟩ =
      σ.toRingHom (Localization.mk a q) •
        LocalizedModule.mk (LocalizedModule.mk m 1) ⟨algebraMap A (Localization S) p.1, p.2⟩
    rw [hσ, LocalizedModule.mk_smul_mk, algebraMap_localization_smul_mk]
    exact congrArg _ (Subtype.ext (map_mul (algebraMap A (Localization S)) q.1 p.1))

private lemma doubleLocalizedModuleMap_bijective {M : Type*} [AddCommGroup M] [Module A M]
    (S : Submonoid A) (Q : Ideal (Localization S)) [Q.IsPrime] :
    Function.Bijective (doubleLocalizedModuleMap (M := M) S Q) := by
  let P := Q.comap (algebraMap A (Localization S))
  have hS_notMem (s : S) : (s : A) ∉ P := fun hs ↦
    ‹Q.IsPrime›.ne_top (Q.eq_top_of_isUnit_mem hs (IsLocalization.map_units (Localization S) s))
  have hnum_notMem {a : A} {s : S} (hq : Localization.mk a s ∉ Q) : a ∉ P := fun ha ↦ hq <| by
    rw [show Localization.mk a s = algebraMap A (Localization S) a * Localization.mk 1 s by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]]
    exact Q.mul_mem_right _ ha
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · induction x using LocalizedModule.induction_on with | h m₁ p₁ => ?_
    induction y using LocalizedModule.induction_on with | h m₂ p₂ => ?_
    change LocalizedModule.mk (LocalizedModule.mk m₁ 1) ⟨algebraMap A (Localization S) p₁.1, p₁.2⟩ =
      LocalizedModule.mk (LocalizedModule.mk m₂ 1) ⟨algebraMap A (Localization S) p₂.1, p₂.2⟩ at hxy
    obtain ⟨⟨q, hq⟩, hq_eq⟩ := LocalizedModule.mk_eq.mp hxy
    induction q using Localization.induction_on with | H qs => ?_
    rcases qs with ⟨a, s⟩
    simp only [Submonoid.smul_def] at hq_eq
    rw [algebraMap_localization_smul_mk, algebraMap_localization_smul_mk,
      LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk, mul_one] at hq_eq
    obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp hq_eq
    simp only [Submonoid.smul_def] at ht
    refine LocalizedModule.mk_eq.mpr ⟨⟨(t : A) * ((s : A) * a), P.primeCompl.mul_mem (hS_notMem t)
      (P.primeCompl.mul_mem (hS_notMem s) (hnum_notMem hq))⟩, ?_⟩
    simpa only [Submonoid.smul_def, mul_smul] using ht
  · induction z using LocalizedModule.induction_on with | h y q => ?_
    induction y using LocalizedModule.induction_on with | h m s => ?_
    rcases q with ⟨qval, hq⟩
    induction qval using Localization.induction_on with | H qs => ?_
    rcases qs with ⟨a, t⟩
    have hsaP : (s : A) * a ∈ P.primeCompl := P.primeCompl.mul_mem (hS_notMem s) (hnum_notMem hq)
    refine ⟨LocalizedModule.mk ((t : A) • m) ⟨(s : A) * a, hsaP⟩, ?_⟩
    change LocalizedModule.mk (LocalizedModule.mk ((t : A) • m) 1)
        ⟨algebraMap A (Localization S) ((s : A) * a), hsaP⟩ =
      LocalizedModule.mk (LocalizedModule.mk m s) ⟨Localization.mk a t, hq⟩
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    rw [one_smul, one_smul, Submonoid.smul_def, Submonoid.smul_def,
      LocalizedModule.mk_smul_mk, algebraMap_localization_smul_mk, mul_one]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, smul_smul]
    exact congrArg (· • m) (by ring)

/-- **Local-length invariance under intermediate localization**: $(S^{-1} M)_{\mathfrak{q}}$ over
$(S^{-1} A)_{\mathfrak{q}}$ has the same length as $M_{\mathfrak{q} \cap A}$ over
$A_{\mathfrak{q} \cap A}$. -/
theorem length_localizedModule_localization_atPrime {M : Type*} [AddCommGroup M] [Module A M]
    (S : Submonoid A) (𝔮 : PrimeSpectrum (Localization S)) :
    Module.length (Localization.AtPrime 𝔮.asIdeal)
        (LocalizedModule 𝔮.asIdeal.primeCompl (LocalizedModule S M)) =
      Module.length (Localization.AtPrime (𝔮.asIdeal.comap (algebraMap A (Localization S))))
        (LocalizedModule (𝔮.asIdeal.comap (algebraMap A (Localization S))).primeCompl M) := by
  let σ := IsLocalization.localizationLocalizationAtPrimeIsoLocalization S 𝔮.asIdeal
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  exact (LinearMap.length_eq_of_bijective (doubleLocalizedModuleMap (M := M) S 𝔮.asIdeal)
    (doubleLocalizedModuleMap_bijective S 𝔮.asIdeal)).symm

/-- **Characteristic divisor of a localized module**:
$\mathrm{div}_{S^{-1} A}(S^{-1} M)(\mathfrak{q}) = \mathrm{div}_A(M)(\mathfrak{q} \cap A)$. -/
theorem charDivisor_localizedModule_apply [IsNoetherianRing A] {M : Type*} [AddCommGroup M]
    [Module A M] [Module.Finite A M] (hM : Module.IsTorsion A M) (S : Submonoid A)
    (𝔮 : PrimeSpectrum (Localization S)) :
    charDivisor (Localization S) (LocalizedModule S M) 𝔮 =
      charDivisor A M (PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮) := by
  by_cases h𝔮 : 𝔮.asIdeal.height = 1
  · have h𝔭 : (PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮).asIdeal.height = 1 :=
      (height_comap_localization S 𝔮).trans h𝔮
    apply Nat.cast_inj (R := ℕ∞) |>.mp
    rw [coe_charDivisor_apply (hM.localizedModule S) h𝔮, coe_charDivisor_apply hM h𝔭]
    exact length_localizedModule_localization_atPrime S 𝔮
  · have h𝔭 : (PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮).asIdeal.height ≠ 1 := by
      rwa [height_comap_localization]
    rw [charDivisor_apply_of_height_ne_one h𝔮, charDivisor_apply_of_height_ne_one h𝔭]

/-- **Base change of characteristic ideals under localization**: extending $\mathrm{char}_A(M)$ to
`Localization S` yields `charIdeal (Localization S) (LocalizedModule S M)`. -/
theorem map_charIdeal_localization [IsNoetherianRing A] {M : Type*} [AddCommGroup M]
    [Module A M] [Module.Finite A M] (hM : Module.IsTorsion A M) (S : Submonoid A) :
    (charIdeal A M).map (algebraMap A (Localization S)) =
      charIdeal (Localization S) (LocalizedModule S M) := by
  classical
  let f := algebraMap A (Localization S)
  rw [charIdeal_def, charIdeal_def, ← Ideal.mapHom_apply, map_finsuppProd]
  simp only [Ideal.mapHom_apply, Ideal.map_pow, Finsupp.prod]
  rw [← Finset.prod_filter_mul_prod_filter_not (charDivisor A M).support
    (fun 𝔭 : PrimeSpectrum A ↦ Disjoint (𝔭.asIdeal : Set A) S)
    (fun 𝔭 ↦ 𝔭.asIdeal.map f ^ charDivisor A M 𝔭)]
  have hkill : (∏ 𝔭 ∈ (charDivisor A M).support with ¬ Disjoint (𝔭.asIdeal : Set A) S,
      𝔭.asIdeal.map f ^ charDivisor A M 𝔭) = 1 := Finset.prod_eq_one fun 𝔭 h𝔭 ↦ by
    obtain ⟨s, hs𝔭, hsS⟩ := Set.not_disjoint_iff.mp (Finset.mem_filter.mp h𝔭).2
    rw [(𝔭.asIdeal.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs𝔭)
      (IsLocalization.map_units (Localization S) ⟨s, hsS⟩), ← Ideal.one_eq_top, one_pow]
  rw [hkill, mul_one]
  symm
  refine Finset.prod_bij (fun 𝔮 _ ↦ PrimeSpectrum.comap f 𝔮) ?_ ?_ ?_ ?_
  · intro 𝔮 h𝔮
    rw [Finset.mem_filter, Finsupp.mem_support_iff, ← charDivisor_localizedModule_apply hM S 𝔮]
    exact ⟨Finsupp.mem_support_iff.mp h𝔮, disjoint_comap_localization S 𝔮⟩
  · intro 𝔮₁ _ 𝔮₂ _ h12
    exact PrimeSpectrum.ext <|
      (IsLocalization.map_under S (Localization S) 𝔮₁.asIdeal).symm.trans <|
        (congrArg (·.asIdeal.map f) h12).trans
          (IsLocalization.map_under S (Localization S) 𝔮₂.asIdeal)
  · intro 𝔭 h𝔭
    rw [Finset.mem_filter] at h𝔭
    let 𝔮 : PrimeSpectrum (Localization S) := ⟨𝔭.asIdeal.map f,
      IsLocalization.isPrime_of_isPrime_disjoint S _ 𝔭.asIdeal 𝔭.isPrime h𝔭.2.symm⟩
    have hcomap : PrimeSpectrum.comap f 𝔮 = 𝔭 :=
      PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint S _ 𝔭.isPrime h𝔭.2.symm)
    refine ⟨𝔮, ?_, hcomap⟩
    rw [Finsupp.mem_support_iff, charDivisor_localizedModule_apply hM S 𝔮, hcomap]
    exact Finsupp.mem_support_iff.mp h𝔭.1
  · intro 𝔮 _
    rw [charDivisor_localizedModule_apply hM S 𝔮, PrimeSpectrum.comap_asIdeal,
      IsLocalization.map_under S (Localization S) 𝔮.asIdeal]

/-- **Localized characteristic-ideal inclusion criterion**: over a Noetherian UFD, for a finitely
generated torsion module $M$ and $f \neq 0$, $\mathrm{char}_{S^{-1} A}(S^{-1} M) \le f S^{-1} A$
holds iff $\mathrm{ord}_{\mathfrak{p}}(f) \le \mathrm{div}_A(M)(\mathfrak{p})$ for all height-one
primes $\mathfrak{p}$ disjoint from $S$. -/
theorem charIdeal_localizedModule_le_span_singleton_iff
    [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M] (hM : Module.IsTorsion A M)
    (S : Submonoid A) {f : A} (hf : f ≠ 0) :
    charIdeal (Localization S) (LocalizedModule S M) ≤
        Ideal.span {algebraMap A (Localization S) f} ↔
      ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 →
        Disjoint (𝔭.asIdeal : Set A) S →
        heightOneOrder 𝔭.asIdeal f ≤ (charDivisor A M 𝔭 : ℕ∞) := by
  by_cases h0 : (0 : A) ∈ S
  · have : Subsingleton (Localization S) := IsLocalization.subsingleton h0
    exact ⟨fun _ 𝔭 _ hd ↦ (Set.disjoint_left.mp hd 𝔭.asIdeal.zero_mem h0).elim,
      fun _ x _ ↦ Subsingleton.elim x 0 ▸ Ideal.zero_mem _⟩
  · have hS : S ≤ nonZeroDivisors A := fun s hs ↦
      mem_nonZeroDivisors_of_ne_zero fun hs0 ↦ h0 (hs0 ▸ hs)
    have : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
    have hf_loc : algebraMap A (Localization S) f ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective (Localization S) hS)).mpr hf
    rw [charIdeal_le_span_singleton_iff hf_loc]
    refine ⟨fun h 𝔭 h𝔭 hd ↦ ?_, fun h 𝔮 h𝔮 ↦ ?_⟩
    · let 𝔮 := (heightOnePrimeLocalizationEquiv S).symm ⟨𝔭, h𝔭, hd⟩
      have hcomap : PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮.1 = 𝔭 :=
        (heightOnePrimeLocalizationEquiv_apply_coe S 𝔮).symm.trans <|
          congrArg Subtype.val ((heightOnePrimeLocalizationEquiv S).apply_symm_apply ⟨𝔭, h𝔭, hd⟩)
      have hP_eq : 𝔮.1.asIdeal.comap (algebraMap A (Localization S)) = 𝔭.asIdeal :=
        congrArg PrimeSpectrum.asIdeal hcomap
      have hq := h 𝔮.1 𝔮.2
      rwa [heightOneOrder_algebraMap_localization, charDivisor_localizedModule_apply hM S,
        heightOneOrder_congr hP_eq, hcomap] at hq
    · rw [heightOneOrder_algebraMap_localization, charDivisor_localizedModule_apply hM S]
      exact h (PrimeSpectrum.comap (algebraMap A (Localization S)) 𝔮)
        ((height_comap_localization S 𝔮).trans h𝔮) (disjoint_comap_localization S 𝔮)

end LocalizationCorrespondence

/-! ### 3. Descent of characteristic-ideal divisibility across localizations -/

section DivisibilityDescent

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- **Descent of characteristic-ideal divisibility across localizations**: if
$\mathrm{char}_{S^{-1} A}(S^{-1} M) \le f S^{-1} A$ ($f \neq 0$) and $f$ avoids every height-one
prime disjoint from $T$ and meeting $S$, then
$\mathrm{char}_{T^{-1} A}(T^{-1} M) \le f T^{-1} A$. -/
theorem charIdeal_localizedModule_le_of_localizedModule_le (hM : Module.IsTorsion A M)
    {T S : Submonoid A} {f : A} (hf : f ≠ 0)
    (hloc : charIdeal (Localization S) (LocalizedModule S M) ≤
      Ideal.span {algebraMap A (Localization S) f})
    (havoid : ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height = 1 →
      Disjoint (𝔭.asIdeal : Set A) T → ¬ Disjoint (𝔭.asIdeal : Set A) S → f ∉ 𝔭.asIdeal) :
    charIdeal (Localization T) (LocalizedModule T M) ≤
      Ideal.span {algebraMap A (Localization T) f} := by
  rw [charIdeal_localizedModule_le_span_singleton_iff hM T hf]
  intro 𝔭 h𝔭 hdT
  by_cases hdS : Disjoint (𝔭.asIdeal : Set A) S
  · exact (charIdeal_localizedModule_le_span_singleton_iff hM S hf).mp hloc 𝔭 h𝔭 hdS
  · exact (heightOneOrder_eq_zero_iff 𝔭.asIdeal f).mpr (havoid 𝔭 h𝔭 hdT hdS) ▸ zero_le

/-- **Global descent of characteristic-ideal divisibility from a localization**: if
$\mathrm{char}_{S^{-1} A}(S^{-1} M) \le f S^{-1} A$ ($f \neq 0$) and $f$ avoids every height-one
prime of $A$ meeting $S$, then $\mathrm{char}_A(M) \le (f)$. -/
theorem charIdeal_le_span_singleton_of_localizedModule_le (hM : Module.IsTorsion A M)
    {S : Submonoid A} {f : A} (hf : f ≠ 0)
    (hloc : charIdeal (Localization S) (LocalizedModule S M) ≤
      Ideal.span {algebraMap A (Localization S) f})
    (havoid : ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height = 1 →
      ¬ Disjoint (𝔭.asIdeal : Set A) S → f ∉ 𝔭.asIdeal) :
    charIdeal A M ≤ Ideal.span {f} := by
  rw [charIdeal_le_span_singleton_iff hf]
  intro 𝔭 h𝔭
  by_cases hdS : Disjoint (𝔭.asIdeal : Set A) S
  · exact (charIdeal_localizedModule_le_span_singleton_iff hM S hf).mp hloc 𝔭 h𝔭 hdS
  · exact (heightOneOrder_eq_zero_iff 𝔭.asIdeal f).mpr (havoid 𝔭 h𝔭 hdS) ▸ zero_le

end DivisibilityDescent

/-! ### 4. Congruence and Eisenstein ideal height-one order lower bounds -/

section CongruenceOrderBound

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]

/-- **Quotient-factorization lower bound**: if $f : R \to A_P / \mathfrak{m}_P^m$ annihilates $I$
and commutes with the maps from $A$, then $(m : \mathbb{N}_\infty) \le \mathrm{ord}_P(I \cap A)$. -/
theorem le_heightOneIdealOrder_comap_of_quotient_factor {P : Ideal A} [P.IsPrime] {I : Ideal R}
    {m : ℕ} (f : R →+* Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P) ^ m)
    (hI : I ≤ RingHom.ker f)
    (hcomp : f.comp (algebraMap A R) =
      (Ideal.Quotient.mk (maximalIdeal (Localization.AtPrime P) ^ m)).comp
        (algebraMap A (Localization.AtPrime P))) :
    (m : ℕ∞) ≤ heightOneIdealOrder P (I.comap (algebraMap A R)) := by
  rw [le_heightOneIdealOrder_iff, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap] at ha ⊢
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change ((Ideal.Quotient.mk (maximalIdeal (Localization.AtPrime P) ^ m)).comp
    (algebraMap A (Localization.AtPrime P))) a = 0
  rw [← hcomp, RingHom.comp_apply]
  exact hI ha

/-- **Module-functional lower bound**: if $\ell : M \to_A A_P$ satisfies $\ell(v) \notin
\mathfrak{m}_P$ and $\ell(t \cdot v) \in \mathfrak{m}_P^m$ for all $t \in I$, then
$(m : \mathbb{N}_\infty) \le \mathrm{ord}_P(I \cap A)$. -/
theorem le_heightOneIdealOrder_comap_of_module_functional {M : Type*} [AddCommMonoid M]
    [Module A M] [Module R M] [IsScalarTower A R M] {P : Ideal A} [P.IsPrime] {I : Ideal R}
    {m : ℕ} {v : M} (l : M →ₗ[A] Localization.AtPrime P)
    (hv : l v ∉ maximalIdeal (Localization.AtPrime P))
    (hI : ∀ t ∈ I, l (t • v) ∈ maximalIdeal (Localization.AtPrime P) ^ m) :
    (m : ℕ∞) ≤ heightOneIdealOrder P (I.comap (algebraMap A R)) := by
  rw [le_heightOneIdealOrder_iff, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap] at ha ⊢
  have hmem : l v * algebraMap A (Localization.AtPrime P) a ∈
      maximalIdeal (Localization.AtPrime P) ^ m := by
    rw [mul_comm, ← Algebra.smul_def, ← l.map_smul, ← algebraMap_smul R a v]
    exact hI (algebraMap A R a) ha
  exact (Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.mp hv)).mp hmem

/-- **Eigenvector-perturbation bound**: if $e \in N$ is a $\chi$-eigenvector, $e - L \cdot e' \in M$
for a $T$-submodule $M$ with compatible $R$-action via surjective $\pi : T \twoheadrightarrow R$,
and $\ell(e) \notin \mathfrak{m}_P$, then
$\mathrm{ord}_P(L) \le \mathrm{ord}_P(\pi(\ker \chi) \cap A)$. -/
theorem heightOneOrder_le_heightOneIdealOrder_comap_of_eigenvector
    {T N : Type*} [CommRing T] [Algebra A T] [AddCommGroup N] [Module A N] [Module T N]
    [IsScalarTower A T N] (π : T →ₐ[A] R) (hπ : Function.Surjective π) (χ : T →ₐ[A] A)
    (M : Submodule T N) [Module R M] [IsScalarTower A R M]
    (hact : ∀ (t : T) (x : M), (π t • x : M) = t • x)
    {P : Ideal A} [P.IsPrime] {e e' : N} {L : A}
    (he : ∀ t : T, t • e = χ t • e) (hmem : e - L • e' ∈ M)
    (l : N →ₗ[A] Localization.AtPrime P) (hle : l e ∉ maximalIdeal (Localization.AtPrime P)) :
    heightOneOrder P L ≤
      heightOneIdealOrder P
        (((RingHom.ker (χ : T →+* A)).map (π : T →+* R)).comap (algebraMap A R)) := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
  rcases m with _ | m
  · exact zero_le
  · rw [le_heightOneOrder_iff] at hm
    have hL_max : algebraMap A (Localization.AtPrime P) L ∈ maximalIdeal (Localization.AtPrime P) :=
      Ideal.pow_le_self (Nat.succ_ne_zero m) hm
    let v : M := ⟨e - L • e', hmem⟩
    let lM : M →ₗ[A] Localization.AtPrime P := l.comp (M.restrictScalars A).subtype
    have hlv : lM v ∉ maximalIdeal (Localization.AtPrime P) := fun hcontra ↦ by
      have hl_eq : l e = lM v + algebraMap A (Localization.AtPrime P) L * l e' := by
        change l e = l (e - L • e') + _
        rw [map_sub, l.map_smul, Algebra.smul_def, sub_add_cancel]
      rw [hl_eq] at hle
      exact hle (Ideal.add_mem _ hcontra (Ideal.mul_mem_right (l e') _ hL_max))
    refine le_heightOneIdealOrder_comap_of_module_functional (v := v) lM hlv fun r hr ↦ ?_
    obtain ⟨t, ht_ker, rfl⟩ := (Ideal.mem_map_iff_of_surjective (π : T →+* R) hπ).mp hr
    have hte : t • e = 0 := by
      rw [RingHom.mem_ker] at ht_ker
      change χ t = 0 at ht_ker
      rw [he t, ht_ker, zero_smul]
    have hrv : ((π t • v : M) : N) = -(L • (t • e')) := by
      rw [hact t v]
      change t • (e - L • e') = _
      rw [smul_sub, hte, zero_sub, smul_comm]
    change l ((π t • v : M) : N) ∈ _
    rw [hrv, map_neg, l.map_smul, Algebra.smul_def]
    exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hm)

end CongruenceOrderBound

/-! ### 5. Concrete `[Nontrivial]` witnesses and sharpness counterexample over `ℤ` -/

section ArithmeticWitnesses

/-- The principal ideal `(2)` of `ℤ` is prime. -/
theorem isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two

/-- The principal ideal `(3)` of `ℤ` is prime. -/
theorem isPrime_span_three_int : (Ideal.span {(3 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr Int.prime_three

attribute [local instance] isPrime_span_two_int isPrime_span_three_int

private lemma isDVR_atPrime_span_int {p : ℤ} (hp : Prime p) [hP : (Ideal.span {p}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {p})) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit) _

private lemma heightOneOrder_prime_self_int {p : ℤ} (hp : Prime p) [hP : (Ideal.span {p}).IsPrime] :
    heightOneOrder (Ideal.span {p}) p = 1 := by
  let P : Ideal ℤ := Ideal.span {p}
  refine le_antisymm ?_ ((one_le_heightOneOrder_iff P p).mpr (Ideal.mem_span_singleton_self p))
  rw [← not_lt]
  intro hlt
  have h2 : ((2 : ℕ) : ℕ∞) ≤ heightOneOrder P p :=
    ENat.natCast_add_one_le_iff.mpr (hlt : ((1 : ℕ) : ℕ∞) < heightOneOrder P p)
  rw [le_heightOneOrder_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at h2
  obtain ⟨s, hsP, hsp⟩ := h2
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq] at hsp
  exact hsP (Ideal.mem_span_singleton.mpr
    ((mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [mul_comm] using hsp)))

private lemma nontrivial_int_quotient {n : ℤ} (hn : ¬ n ∣ 1) : Nontrivial (ℤ ⧸ Ideal.span {n}) :=
  ⟨⟨Ideal.Quotient.mk _ 1, 0, by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]⟩⟩

private lemma isTorsion_int_quotient {n : ℤ} (hn : n ≠ 0) :
    Module.IsTorsion ℤ (ℤ ⧸ Ideal.span {n}) :=
  Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self n)
    (mem_nonZeroDivisors_of_ne_zero hn)

/-- Concrete evaluation $\mathrm{ord}_{(2)}(12) = 2$ over $\mathbb{Z}$. -/
theorem heightOneOrder_int_span_two_twelve : heightOneOrder (Ideal.span {(2 : ℤ)}) 12 = 2 := by
  have := isDVR_atPrime_span_int Int.prime_two
  have h3 : heightOneOrder (Ideal.span {(2 : ℤ)}) 3 = 0 :=
    (heightOneOrder_eq_zero_iff _ 3).mpr (by rw [Ideal.mem_span_singleton]; decide)
  rw [show (12 : ℤ) = 2 * (2 * 3) by decide, heightOneOrder_mul, heightOneOrder_mul,
    heightOneOrder_prime_self_int Int.prime_two, h3, add_zero]
  rfl

/-- Concrete evaluation $\mathrm{ord}_{(2)}(3) = 0$ over $\mathbb{Z}$. -/
theorem heightOneOrder_int_span_two_three : heightOneOrder (Ideal.span {(2 : ℤ)}) 3 = 0 :=
  (heightOneOrder_eq_zero_iff _ 3).mpr (by rw [Ideal.mem_span_singleton]; decide)

/-- Concrete evaluation $\mathrm{ord}_{(3)}(12) = 1$ over $\mathbb{Z}$. -/
theorem heightOneOrder_int_span_three_twelve : heightOneOrder (Ideal.span {(3 : ℤ)}) 12 = 1 := by
  have := isDVR_atPrime_span_int Int.prime_three
  have h2 : heightOneOrder (Ideal.span {(3 : ℤ)}) 2 = 0 :=
    (heightOneOrder_eq_zero_iff _ 2).mpr (by rw [Ideal.mem_span_singleton]; decide)
  rw [show (12 : ℤ) = 2 * (2 * 3) by decide, heightOneOrder_mul, heightOneOrder_mul, h2,
    heightOneOrder_prime_self_int Int.prime_three, zero_add, zero_add]

/-- Nontrivial localization witness over $\mathbb{Z}$: localizing $M = \mathbb{Z} / (12)$ at
$S = \{3^k\}$ produces $\mathrm{char}_{S^{-1}\mathbb{Z}}(S^{-1} M) = 4 S^{-1}\mathbb{Z}$. -/
theorem charIdeal_localized_powers_three_int_quotient_twelve :
    Nontrivial (ℤ ⧸ Ideal.span {(12 : ℤ)}) ∧
      charIdeal (Localization (Submonoid.powers (3 : ℤ)))
        (LocalizedModule (Submonoid.powers (3 : ℤ)) (ℤ ⧸ Ideal.span {(12 : ℤ)})) =
        Ideal.span {algebraMap ℤ (Localization (Submonoid.powers (3 : ℤ))) 4} := by
  let S := Submonoid.powers (3 : ℤ)
  refine ⟨nontrivial_int_quotient (by decide), ?_⟩
  rw [← map_charIdeal_localization (isTorsion_int_quotient (by decide)) S,
    charIdeal_quotient_span_singleton (by decide), Ideal.map_span, Set.image_singleton,
    show algebraMap ℤ (Localization S) 12 =
      algebraMap ℤ (Localization S) 3 * algebraMap ℤ (Localization S) 4 by rw [← map_mul]; rfl,
    Ideal.span_singleton_mul_left_unit
      (IsLocalization.map_units (Localization S) ⟨3, Submonoid.mem_powers 3⟩)]

/-- Active descent witness over $\mathbb{Z}$: descending divisibility by $2$ from $\mathbb{Z}[1/3]$
to $\mathbb{Z}$ for $\mathbb{Z} / (12)$. -/
theorem charIdeal_int_quotient_twelve_le_span_two_by_descent :
    charIdeal ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)}) ≤ Ideal.span {(2 : ℤ)} := by
  let S := Submonoid.powers (3 : ℤ)
  refine charIdeal_le_span_singleton_of_localizedModule_le (isTorsion_int_quotient (by decide))
    (S := S) (by decide) ?_ ?_
  · rw [charIdeal_localized_powers_three_int_quotient_twelve.2,
      Ideal.span_singleton_le_span_singleton]
    exact ⟨algebraMap ℤ (Localization S) 2, by rw [← map_mul]; rfl⟩
  · intro 𝔭 _ hmeet h2mem
    obtain ⟨s, hs𝔭, k, rfl⟩ := Set.not_disjoint_iff.mp hmeet
    have h1mem : (1 : ℤ) ∈ 𝔭.asIdeal := by
      simpa using 𝔭.asIdeal.sub_mem (𝔭.isPrime.mem_of_pow_mem k hs𝔭) h2mem
    exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)

/-- **Sharpness counterexample for divisibility descent** ($f = 6$, $S = \{3^k\}$): on
$N = \mathbb{Z} / (4)$, $\mathrm{char}_{\mathbb{Z}[1/3]}(N[1/3]) \le 6 \mathbb{Z}[1/3]$, yet $6$
lies in $(3)$ meeting $S$ and $\mathrm{char}_{\mathbb{Z}}(N) \not\le (6)$. -/
theorem charIdeal_localized_powers_three_int_quotient_four_sharpness :
    Nontrivial (ℤ ⧸ Ideal.span {(4 : ℤ)}) ∧
      charIdeal (Localization (Submonoid.powers (3 : ℤ)))
        (LocalizedModule (Submonoid.powers (3 : ℤ)) (ℤ ⧸ Ideal.span {(4 : ℤ)})) ≤
        Ideal.span {algebraMap ℤ (Localization (Submonoid.powers (3 : ℤ))) 6} ∧
      ¬ (charIdeal ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}) ≤ Ideal.span {(6 : ℤ)}) := by
  let S := Submonoid.powers (3 : ℤ)
  refine ⟨nontrivial_int_quotient (by decide), ?_, ?_⟩
  · rw [← map_charIdeal_localization (isTorsion_int_quotient (by decide)) S,
      charIdeal_quotient_span_singleton (by decide), Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_span_singleton]
    refine ⟨Localization.mk 2 ⟨3, Submonoid.mem_powers 3⟩, ?_⟩
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul]
    exact Localization.mk_eq_mk_iff.mpr <| Localization.r_of_eq (by decide)
  · rw [charIdeal_quotient_span_singleton (by decide), Ideal.span_singleton_le_span_singleton]
    decide

/-- Nontrivial congruence-ideal witness over $A = \mathbb{Z}$ at $P = (2)$: on
$R = \mathbb{Z} / (12)$ with $I = (4) R$, $E = I \cap \mathbb{Z} = (4)$ satisfies
$\mathrm{ord}_{(2)}(E) = 2$ via `le_heightOneIdealOrder_comap_of_quotient_factor`. -/
theorem heightOneIdealOrder_int_quotient_twelve_congruence_witness :
    let R := ℤ ⧸ Ideal.span {(12 : ℤ)}
    let I : Ideal R := Ideal.span {Ideal.Quotient.mk (Ideal.span {(12 : ℤ)}) 4}
    let E : Ideal ℤ := I.comap (algebraMap ℤ R)
    Nontrivial R ∧ E = Ideal.span {(4 : ℤ)} ∧
      heightOneIdealOrder (Ideal.span {(2 : ℤ)}) E = 2 := by
  intro R I E
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let J12 : Ideal ℤ := Ideal.span {(12 : ℤ)}
  have := isDVR_atPrime_span_int Int.prime_two
  have hord4 : heightOneOrder P 4 = ((2 : ℕ) : ℕ∞) := by
    rw [show (4 : ℤ) = 2 ^ 2 by decide, heightOneOrder_pow,
      heightOneOrder_prime_self_int Int.prime_two]; rfl
  have h4_mem : algebraMap ℤ (Localization.AtPrime P) 4 ∈
      maximalIdeal (Localization.AtPrime P) ^ 2 := (le_heightOneOrder_iff P 4 2).mp hord4.ge
  have hE : E = Ideal.span {(4 : ℤ)} := by
    rw [show E = I.comap (Ideal.Quotient.mk J12) from rfl,
      show I = (Ideal.span {(4 : ℤ)}).map (Ideal.Quotient.mk J12) by
        rw [Ideal.map_span, Set.image_singleton],
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left]
    exact Ideal.span_singleton_le_span_singleton.mpr (by decide)
  let M2 := maximalIdeal (Localization.AtPrime P) ^ 2
  let qmap : ℤ →+* Localization.AtPrime P ⧸ M2 :=
    (Ideal.Quotient.mk M2).comp (algebraMap ℤ (Localization.AtPrime P))
  have hJ12_le : J12 ≤ RingHom.ker qmap := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [show (12 : ℤ) = 4 * 3 by decide, map_mul]
    exact Ideal.mul_mem_right _ _ h4_mem
  let φ : R →+* Localization.AtPrime P ⧸ M2 := Ideal.Quotient.lift J12 qmap hJ12_le
  have hI_ker : I ≤ RingHom.ker φ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h4_mem
  have h2_le : (2 : ℕ∞) ≤ heightOneIdealOrder P E :=
    le_heightOneIdealOrder_comap_of_quotient_factor φ hI_ker (RingHom.ext fun _ ↦ rfl)
  exact ⟨nontrivial_int_quotient (by decide), hE,
    le_antisymm (by rw [hE, ← heightOneOrder_def, hord4]; rfl) h2_le⟩

end ArithmeticWitnesses

end TauCeti.Iwasawa

end
