module

public import PaperLib.NumberTheory.ArithmeticInterpretability.PrimeCardInterp
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import PaperLib.NumberTheory.ArithmeticInterpretability.NumberFieldKummer
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Localization.Ideal

/-!
# Interpreting `ℤ` in Localizations of Number-Field Rings of Integers

This module proves that for any number field `K` and any nonzero algebraic integer `b : 𝓞 K`,
the ring `ℤ` is first-order interpretable (with parameters) in `Localization.Away b`.

Following the Aschenbrenner–Khélif–Naziazeno–Scanlon strategy, we reduce to
`FirstOrder.Ring.interpretable_int_of_primePairFormula` using:
1. Prime correspondence and ideal-class localization between `𝓞 K` and `D = Localization.Away b`.
2. Finite generation of `Dˣ` modulo squares (via Dirichlet's unit theorem and `S_b`-valuations).
3. First-order formulas `testF` and `legF` encoding square-class witnesses `P · 𝔠_γ · B² = (π)`
   and quadratic residue symbols modulo test primes `Q`.
4. Well-definedness of the quadratic residue relation via 2-torsion class representatives and
   universal bipartition realization via `NumberField.exists_prime_quadRes_spec`.

## Main declarations

- `FirstOrder.Ring.interpretable_int_localization_ringOfIntegers`: interprets `ℤ` with parameters
  in `Localization.Away b` for every number field `K` and nonzero `b : 𝓞 K`.
-/

@[expose] public section

namespace FirstOrder.Ring

open FirstOrder FirstOrder.Language IsDedekindDomain NumberField
open scoped BigOperators nonZeroDivisors

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

section ListFormulas

private noncomputable def listAnd {D α : Type*} :
    List (Language.ring[[(Set.univ : Set D)]].Formula α) →
      Language.ring[[(Set.univ : Set D)]].Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ listAnd l

private lemma realize_listAnd {D α : Type*} [CommRing D]
    (l : List (Language.ring[[(Set.univ : Set D)]].Formula α)) (v : α → D) :
    (listAnd l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [listAnd]
  | cons φ l ih => simp [listAnd, ih]

private noncomputable def listOr {D α : Type*} :
    List (Language.ring[[(Set.univ : Set D)]].Formula α) →
      Language.ring[[(Set.univ : Set D)]].Formula α
  | [] => ⊥
  | φ :: l => φ ⊔ listOr l

private lemma realize_listOr {D α : Type*} [CommRing D]
    (l : List (Language.ring[[(Set.univ : Set D)]].Formula α)) (v : α → D) :
    (listOr l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [listOr]
  | cons φ l ih => simp [listOr, ih]

end ListFormulas

section AwayHelpers

private lemma finite_primes_containing {K : Type*} [Field K] [NumberField K]
    {x : 𝓞 K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | x ∈ v.asIdeal}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | x ∈ v.asIdeal} ⊆
      HeightOneSpectrum.Support (𝓞 K) (algebraMap (𝓞 K) K x)⁻¹ := by
    intro v hv
    change 1 < v.valuation K (algebraMap (𝓞 K) K x)⁻¹
    have hlt : v.valuation K (algebraMap (𝓞 K) K x) < 1 :=
      (v.valuation_lt_one_iff_mem (K := K) x).mpr hv
    have hne : v.valuation K (algebraMap (𝓞 K) K x) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact fun h ↦ hx (IsFractionRing.injective (𝓞 K) K (h.trans (map_zero _).symm))
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hne, hlt⟩
  exact (HeightOneSpectrum.Support.finite (𝓞 K) _).subset hsub

private lemma span_singleton_ne_bot {R : Type*} [CommRing R] {x : R} (hx : x ≠ 0) :
    Ideal.span ({x} : Set R) ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp hx

private lemma away_surj {R : Type*} [CommRing R] (b : R) (z : Localization.Away b) :
    ∃ (a : R) (k : ℕ),
      z * algebraMap R (Localization.Away b) b ^ k = algebraMap R (Localization.Away b) a := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers b) z
  rcases s.2 with ⟨k, hk⟩
  refine ⟨a, k, ?_⟩
  simpa [← hk, map_pow] using h

private lemma isPrime_of_prime_ideal {R : Type*} [CommRing R] [IsDedekindDomain R]
    {p : Ideal R} (hp : Prime p) : p.IsPrime := by
  refine ⟨fun htop ↦ hp.not_isUnit (by rw [htop, ← Ideal.one_eq_top]; exact isUnit_one), ?_⟩
  intro x y hxy
  have hdvd : p ∣ Ideal.span {x} * Ideal.span {y} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    exact hxy
  rcases hp.dvd_or_dvd hdvd with hx | hy
  · left; exact (Ideal.span_singleton_le_iff_mem p).mp (Ideal.dvd_iff_le.mp hx)
  · right; exact (Ideal.span_singleton_le_iff_mem p).mp (Ideal.dvd_iff_le.mp hy)

private lemma ideal_eq_of_associated {R : Type*} [CommRing R] {I J : Ideal R}
    (h : Associated I J) : I = J := by
  rcases h with ⟨u, rfl⟩
  have hu1 : (u : Ideal R) = 1 := by
    apply le_antisymm
    · rw [Ideal.one_eq_top]; exact le_top
    · rw [← u.mul_inv]; exact Ideal.mul_le_left
  rw [hu1, mul_one]

private lemma isCoprime_comap_map_away {R : Type*} [CommRing R] {b : R}
    {J : Ideal R} (hcop : IsCoprime J (Ideal.span {b})) :
    Ideal.comap (algebraMap R (Localization.Away b))
      (Ideal.map (algebraMap R (Localization.Away b)) J) = J := by
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
  rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers b)] at hx
  rcases hx with ⟨_, ⟨k, rfl⟩, hbx⟩
  have hcopk : IsCoprime J (Ideal.span {b ^ k}) := by
    rw [← Ideal.span_singleton_pow]
    exact hcop.pow_right
  have htop : J ⊔ Ideal.span {b ^ k} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcopk
  have h1 : (1 : R) ∈ J ⊔ Ideal.span {b ^ k} := htop ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨j, hj, y, hy, hjy⟩
  rcases Ideal.mem_span_singleton.mp hy with ⟨r, rfl⟩
  have hx' : x = j * x + r * (b ^ k * x) := by
    calc x = 1 * x := (one_mul x).symm
      _ = (j + b ^ k * r) * x := by rw [hjy]
      _ = j * x + r * (b ^ k * x) := by ring
  rw [hx']
  exact J.add_mem (J.mul_mem_right x hj) (J.mul_mem_left r hbx)

private lemma ideal_span_away_unit_mul {R : Type*} [CommRing R] {b : R}
    (x : Localization.Away b) (k : ℕ) :
    Ideal.span {x * algebraMap R (Localization.Away b) b ^ k} = Ideal.span {x} := by
  have hu : IsUnit (algebraMap R (Localization.Away b) b ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit b).pow k
  exact Ideal.span_singleton_mul_right_unit hu x

private lemma exists_split_coprime_b {K : Type*} [Field K] [NumberField K]
    {b : 𝓞 K} (_hb : b ≠ 0)
    (K_b : Subgroup (ClassGroup (𝓞 K)))
    (hKb : ∀ v : HeightOneSpectrum (𝓞 K), b ∈ v.asIdeal →
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ∈ K_b)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ (I₁ I₂ : (Ideal (𝓞 K))⁰),
      I = I₁.1 * I₂.1 ∧
      IsCoprime I₁.1 (Ideal.span {b}) ∧
      Ideal.map (algebraMap (𝓞 K) (Localization.Away b)) I₂.1 = ⊤ ∧
      ClassGroup.mk0 I₂ ∈ K_b := by
  classical
  let s : Multiset (Ideal (𝓞 K)) := UniqueFactorizationMonoid.normalizedFactors I
  have hs_prod : s.prod = I :=
    ideal_eq_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hI)
  have hs_prime : ∀ p ∈ s, Prime p := fun p hp ↦
    UniqueFactorizationMonoid.prime_of_normalized_factor p hp
  let s₁ : Multiset (Ideal (𝓞 K)) := s.filter (fun p ↦ b ∉ p)
  let s₂ : Multiset (Ideal (𝓞 K)) := s.filter (fun p ↦ b ∈ p)
  have hs_eq : s₁ + s₂ = s := by
    have h := Multiset.filter_add_not (fun p : Ideal (𝓞 K) ↦ b ∈ p) s
    simpa [s₁, s₂, add_comm] using h
  have hprod : I = s₁.prod * s₂.prod := by
    rw [← hs_prod, ← hs_eq, Multiset.prod_add]
  have hs₁_ne : s₁.prod ≠ ⊥ := fun h0 ↦ hI (by rw [hprod, h0, Ideal.zero_eq_bot.symm, zero_mul])
  have hs₂_ne : s₂.prod ≠ ⊥ := fun h0 ↦ hI (by rw [hprod, h0, Ideal.zero_eq_bot.symm, mul_zero])
  have hcop_aux : ∀ t : Multiset (Ideal (𝓞 K)), (∀ p ∈ t, Prime p ∧ b ∉ p) →
      IsCoprime t.prod (Ideal.span {b}) := by
    intro t
    induction t using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.prod_zero]
      exact isCoprime_one_left
    | cons p t ih =>
      intro ht
      rw [Multiset.prod_cons]
      have ⟨hp_prime, hbp⟩ := ht p (Multiset.mem_cons_self p t)
      have hp_ip : p.IsPrime := isPrime_of_prime_ideal hp_prime
      have hp_max : p.IsMaximal := hp_ip.isMaximal hp_prime.ne_zero
      have hp_cop : IsCoprime p (Ideal.span {b}) := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have heq : p = p ⊔ Ideal.span {b} := hp_max.eq_of_le hne le_sup_left
        exact hbp ((le_sup_right.trans heq.symm.le) (Ideal.subset_span rfl))
      exact hp_cop.mul_left (ih fun q hq ↦ ht q (Multiset.mem_cons_of_mem hq))
  have hcop : IsCoprime s₁.prod (Ideal.span {b}) :=
    hcop_aux s₁ fun p hp ↦ ⟨hs_prime p (Multiset.mem_of_mem_filter hp),
      (Multiset.mem_filter.mp hp).2⟩
  have hmap_and_Kb : ∀ t : Multiset (Ideal (𝓞 K)),
      (∀ p ∈ t, Prime p ∧ b ∈ p) →
      ∃ ht : t.prod ∈ (Ideal (𝓞 K))⁰,
        Ideal.map (algebraMap (𝓞 K) (Localization.Away b)) t.prod = ⊤ ∧
        ClassGroup.mk0 ⟨t.prod, ht⟩ ∈ K_b := by
    intro t
    induction t using Multiset.induction_on with
    | empty =>
      intro _
      refine ⟨by simp [Ideal.one_eq_top], ?_, ?_⟩
      · rw [Multiset.prod_zero, Ideal.one_eq_top, Ideal.map_top]
      · have h1 : (⟨(0 : Multiset (Ideal (𝓞 K))).prod, by simp [Ideal.one_eq_top]⟩ :
            (Ideal (𝓞 K))⁰) = 1 := Subtype.ext (by simp)
        rw [h1, map_one]
        exact K_b.one_mem
    | cons p t ih =>
      intro ht
      have ⟨hp_prime, hbp⟩ := ht p (Multiset.mem_cons_self p t)
      obtain ⟨ht_mem, ht_top, ht_Kb⟩ := ih fun q hq ↦ ht q (Multiset.mem_cons_of_mem hq)
      have hp_ip : p.IsPrime := isPrime_of_prime_ideal hp_prime
      have hp_mem : p ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hp_prime.ne_zero
      let v : HeightOneSpectrum (𝓞 K) := ⟨p, hp_ip, hp_prime.ne_zero⟩
      have hv_Kb : ClassGroup.mk0 ⟨p, hp_mem⟩ ∈ K_b := hKb v hbp
      have hp_top : Ideal.map (algebraMap (𝓞 K) (Localization.Away b)) p = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hbp)
          (IsLocalization.Away.algebraMap_isUnit b)
      have hprod_mem : (p ::ₘ t).prod ∈ (Ideal (𝓞 K))⁰ := by
        rw [Multiset.prod_cons]
        exact mul_mem hp_mem ht_mem
      refine ⟨hprod_mem, ?_, ?_⟩
      · rw [Multiset.prod_cons, Ideal.map_mul, hp_top, ht_top, Ideal.top_mul]
      · have hmul_sub : (⟨(p ::ₘ t).prod, hprod_mem⟩ : (Ideal (𝓞 K))⁰) =
            ⟨p, hp_mem⟩ * ⟨t.prod, ht_mem⟩ := Subtype.ext (Multiset.prod_cons p t)
        rw [hmul_sub, map_mul]
        exact K_b.mul_mem hv_Kb ht_Kb
  obtain ⟨hs₂_mem, hs₂_top, hs₂_Kb⟩ :=
    hmap_and_Kb s₂ (fun p hp ↦ ⟨hs_prime p (Multiset.mem_of_mem_filter hp),
      (Multiset.mem_filter.mp hp).2⟩)
  exact ⟨⟨s₁.prod, mem_nonZeroDivisors_of_ne_zero hs₁_ne⟩, ⟨s₂.prod, hs₂_mem⟩,
    hprod, hcop, hs₂_top, hs₂_Kb⟩

private lemma mem_Kb_of_map_eq_span {K : Type*} [Field K] [NumberField K]
    {b : 𝓞 K} (hb : b ≠ 0)
    (K_b : Subgroup (ClassGroup (𝓞 K)))
    (hKb : ∀ v : HeightOneSpectrum (𝓞 K), b ∈ v.asIdeal →
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ∈ K_b)
    (I : (Ideal (𝓞 K))⁰) {π : Localization.Away b} (hπ : π ≠ 0)
    (hmap : Ideal.map (algebraMap (𝓞 K) (Localization.Away b)) I.1 = Ideal.span {π}) :
    ClassGroup.mk0 I ∈ K_b := by
  let f := algebraMap (𝓞 K) (Localization.Away b)
  obtain ⟨a, k, hπk⟩ := away_surj b π
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at hπk
    have hu : IsUnit (f b ^ k) := (IsLocalization.Away.algebraMap_isUnit b).pow k
    exact hπ (hu.mul_left_eq_zero.mp hπk)
  have hmap_a : Ideal.map f I.1 = Ideal.map f (Ideal.span {a}) := by
    rw [hmap, Ideal.map_span, Set.image_singleton, ← hπk, ideal_span_away_unit_mul]
  obtain ⟨I₁, I₂, hIeq, hI₁cop, hI₂top, hI₂Kb⟩ :=
    exists_split_coprime_b hb K_b hKb I.1 (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨A₁, A₂, hAeq, hA₁cop, hA₂top, hA₂Kb⟩ :=
    exists_split_coprime_b hb K_b hKb (Ideal.span {a}) (span_singleton_ne_bot ha0)
  have hmap_eq : Ideal.map f I₁.1 = Ideal.map f A₁.1 := by
    calc Ideal.map f I₁.1 = Ideal.map f I₁.1 * ⊤ := (Ideal.mul_top _).symm
      _ = Ideal.map f I₁.1 * Ideal.map f I₂.1 := by rw [hI₂top]
      _ = Ideal.map f I.1 := by rw [← Ideal.map_mul, ← hIeq]
      _ = Ideal.map f (Ideal.span {a}) := hmap_a
      _ = Ideal.map f A₁.1 * Ideal.map f A₂.1 := by rw [hAeq, Ideal.map_mul]
      _ = Ideal.map f A₁.1 := by rw [hA₂top, Ideal.mul_top]
  have hI₁_eq_A₁ : I₁ = A₁ := by
    apply Subtype.ext
    rw [← isCoprime_comap_map_away hI₁cop, hmap_eq, isCoprime_comap_map_away hA₁cop]
  have hA_one : ClassGroup.mk0 ⟨Ideal.span {a},
      mem_nonZeroDivisors_of_ne_zero (span_singleton_ne_bot ha0)⟩ = 1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr ⟨a, rfl⟩
  have hA_mul : ClassGroup.mk0 A₁ * ClassGroup.mk0 A₂ = 1 := by
    rw [← map_mul]
    convert hA_one using 2
    exact Subtype.ext hAeq.symm
  have hA₁_Kb : ClassGroup.mk0 A₁ ∈ K_b := by
    have hA₁_inv : ClassGroup.mk0 A₁ = (ClassGroup.mk0 A₂)⁻¹ := eq_inv_of_mul_eq_one_left hA_mul
    rw [hA₁_inv]
    exact K_b.inv_mem hA₂Kb
  have hI_eq_mul : I = I₁ * I₂ := Subtype.ext hIeq
  rw [hI_eq_mul, map_mul, hI₁_eq_A₁]
  exact K_b.mul_mem hA₁_Kb hI₂Kb

private lemma exists_map_principal_of_mem_Kb {K : Type*} [Field K] [NumberField K]
    {b : 𝓞 K} (hb : b ≠ 0)
    (S_b : Finset (HeightOneSpectrum (𝓞 K)))
    (hSb : ∀ v : HeightOneSpectrum (𝓞 K), v ∈ S_b ↔ b ∈ v.asIdeal)
    (K_b : Subgroup (ClassGroup (𝓞 K)))
    (hKb_eq : K_b = Subgroup.closure {c | ∃ v ∈ S_b,
      c = ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩})
    (I : (Ideal (𝓞 K))⁰) (hI : ClassGroup.mk0 I ∈ K_b) :
    ∃ π₀ : 𝓞 K, π₀ ≠ 0 ∧
      Ideal.map (algebraMap (𝓞 K) (Localization.Away b)) I.1 =
        Ideal.span {algebraMap (𝓞 K) (Localization.Away b) π₀} := by
  let D := Localization.Away b
  let f := algebraMap (𝓞 K) D
  have hb_nzd : Submonoid.powers b ≤ (𝓞 K)⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hb)
  have : IsDomain D := IsLocalization.isDomain_localization hb_nzd
  have : IsDedekindDomain D := IsLocalization.isDedekindDomain (𝓞 K) hb_nzd D
  have hrep : ∀ c ∈ K_b, ∃ J₁ J₂ : (Ideal (𝓞 K))⁰,
      Ideal.map f J₁.1 = ⊤ ∧ Ideal.map f J₂.1 = ⊤ ∧
      c = ClassGroup.mk0 J₁ * (ClassGroup.mk0 J₂)⁻¹ := by
    intro c hc
    rw [hKb_eq] at hc
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩, 1, ?_, ?_, ?_⟩
      · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ((hSb v).mp hv))
          (IsLocalization.Away.algebraMap_isUnit b)
      · simpa [Submonoid.coe_one, Ideal.one_eq_top] using Ideal.map_top f
      · simp
    · refine ⟨1, 1, ?_, ?_, by simp⟩ <;>
        simpa [Submonoid.coe_one, Ideal.one_eq_top] using Ideal.map_top f
    · rintro _ _ _ _ ⟨J₁, J₂, h1, h2, rfl⟩ ⟨J₁', J₂', h1', h2', rfl⟩
      refine ⟨J₁ * J₁', J₂ * J₂', ?_, ?_, ?_⟩
      · change Ideal.map f (J₁.1 * J₁'.1) = ⊤; rw [Ideal.map_mul, h1, h1', Ideal.top_mul]
      · change Ideal.map f (J₂.1 * J₂'.1) = ⊤; rw [Ideal.map_mul, h2, h2', Ideal.top_mul]
      · rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]
    · rintro _ _ ⟨J₁, J₂, h1, h2, rfl⟩
      refine ⟨J₂, J₁, h2, h1, ?_⟩
      rw [mul_inv, inv_inv, mul_comm]
  obtain ⟨J₁, J₂, hJ₁top, hJ₂top, hceq⟩ := hrep (ClassGroup.mk0 I) hI
  have hmk_eq : ClassGroup.mk0 (I * J₂) = ClassGroup.mk0 J₁ := by
    rw [map_mul, hceq, inv_mul_cancel_right]
  obtain ⟨a₁, a₂, ha₁, ha₂, haeq⟩ := ClassGroup.mk0_eq_mk0_iff.mp hmk_eq
  have hmap_eq : Ideal.span {f a₁} * Ideal.map f I.1 = Ideal.span {f a₂} := by
    have hm := congrArg (Ideal.map f) haeq
    change Ideal.map f (Ideal.span {a₁} * (I.1 * J₂.1)) =
      Ideal.map f (Ideal.span {a₂} * J₁.1) at hm
    simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hJ₁top, hJ₂top,
      Ideal.mul_top] at hm
    exact hm
  have hfa₁_ne : f a₁ ≠ 0 := by
    intro h0
    exact ha₁ (IsLocalization.injective D hb_nzd (h0.trans (map_zero f).symm))
  have hfa₂_ne : f a₂ ≠ 0 := by
    intro h0
    exact ha₂ (IsLocalization.injective D hb_nzd (h0.trans (map_zero f).symm))
  have ha₂_mem : f a₂ ∈ Ideal.span {f a₁} := by
    have hle : Ideal.span {f a₂} ≤ Ideal.span {f a₁} := by
      rw [← hmap_eq]; exact Ideal.mul_le_left
    exact hle (Ideal.subset_span rfl)
  obtain ⟨π, hπeq⟩ := Ideal.mem_span_singleton.mp ha₂_mem
  have hπ_ne : π ≠ 0 := fun h0 ↦ hfa₂_ne (by rw [hπeq, h0, mul_zero])
  have hspan_pi : Ideal.map f I.1 = Ideal.span {π} := by
    have hmul_eq : Ideal.span {f a₁} * Ideal.map f I.1 = Ideal.span {f a₁} * Ideal.span {π} := by
      rw [hmap_eq, Ideal.span_singleton_mul_span_singleton, hπeq]
    exact mul_left_cancel₀ (span_singleton_ne_bot hfa₁_ne) hmul_eq
  obtain ⟨π₀, k, hπk⟩ := away_surj b π
  have hπ₀_ne : π₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπk
    have hu : IsUnit (f b ^ k) := (IsLocalization.Away.algebraMap_isUnit b).pow k
    exact hπ_ne (hu.mul_left_eq_zero.mp hπk)
  refine ⟨π₀, hπ₀_ne, ?_⟩
  rw [hspan_pi, ← hπk, ideal_span_away_unit_mul]

private lemma exists_unit_sq_generators {K : Type*} [Field K] [NumberField K]
    {b : 𝓞 K} (hb : b ≠ 0) :
    ∃ U : Finset (𝓞 K),
      (∀ w ∈ U, w ≠ 0 ∧ IsUnit (algebraMap (𝓞 K) (Localization.Away b) w)) ∧
      ∀ u : (Localization.Away b)ˣ,
        ∃ t ⊆ U, ∃ v : (Localization.Away b)ˣ,
          (u : Localization.Away b) =
            (∏ w ∈ t, algebraMap (𝓞 K) (Localization.Away b) w) *
              (v : Localization.Away b) ^ 2 := by
  classical
  let D := Localization.Away b
  let f := algebraMap (𝓞 K) D
  have hb_nzd : Submonoid.powers b ≤ (𝓞 K)⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hb)
  have : IsDomain D := IsLocalization.isDomain_localization hb_nzd
  have hbK_ne : algebraMap (𝓞 K) K b ≠ 0 :=
    fun h ↦ hb (IsFractionRing.injective (𝓞 K) K (h.trans (map_zero _).symm))
  have hbK_unit : IsUnit (algebraMap (𝓞 K) K b) := IsUnit.mk0 _ hbK_ne
  let fK : D →+* K := IsLocalization.Away.lift b hbK_unit
  have hfK_comp : ∀ x : 𝓞 K,
      fK (algebraMap (𝓞 K) (Localization.Away b) x) = algebraMap (𝓞 K) K x := fun x ↦
    IsLocalization.Away.lift_eq b hbK_unit x
  have hfK_inj : Function.Injective fK := by
    intro x y hxy
    obtain ⟨ax, kx, hkx⟩ := away_surj b x
    obtain ⟨ay, ky, hky⟩ := away_surj b y
    have hval : algebraMap (𝓞 K) K (ax * b ^ ky) = algebraMap (𝓞 K) K (ay * b ^ kx) := by
      have hx' : fK x * (algebraMap (𝓞 K) K b) ^ kx = algebraMap (𝓞 K) K ax := by
        simpa [map_mul, map_pow, hfK_comp] using congrArg fK hkx
      have hy' : fK y * (algebraMap (𝓞 K) K b) ^ ky = algebraMap (𝓞 K) K ay := by
        simpa [map_mul, map_pow, hfK_comp] using congrArg fK hky
      rw [map_mul, map_mul, map_pow, map_pow, ← hx', ← hy', hxy]
      ring
    have ha_eq : ax * b ^ ky = ay * b ^ kx := IsFractionRing.injective (𝓞 K) K hval
    have hmul : x * f b ^ (kx + ky) = y * f b ^ (kx + ky) := by
      calc x * f b ^ (kx + ky) = (x * f b ^ kx) * f b ^ ky := by rw [pow_add]; ring
        _ = f (ax * b ^ ky) := by rw [hkx, map_mul, map_pow]
        _ = f (ay * b ^ kx) := by rw [ha_eq]
        _ = (y * f b ^ ky) * f b ^ kx := by rw [hky, map_mul, map_pow]
        _ = y * f b ^ (kx + ky) := by rw [pow_add]; ring
    have hu : IsUnit (f b ^ (kx + ky)) := (IsLocalization.Away.algebraMap_isUnit b).pow _
    exact hu.mul_left_inj.mp hmul
  let S_b : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_containing hb).toFinset
  have hSb_mem : ∀ v : HeightOneSpectrum (𝓞 K), v ∈ S_b ↔ b ∈ v.asIdeal := fun v ↦
    Set.Finite.mem_toFinset _
  have hval_ne0 : ∀ (v : HeightOneSpectrum (𝓞 K)) (u : Dˣ), v.valuation K (fK (u : D)) ≠ 0 := by
    intro v u
    rw [Valuation.ne_zero_iff]
    intro h0
    exact u.ne_zero (hfK_inj (h0.trans (map_zero fK).symm))
  let φ_add : Additive Dˣ →+ (S_b → ℤ) :=
    { toFun := fun u v ↦ Multiplicative.toAdd (WithZero.unzero (hval_ne0 v.1 (Additive.toMul u)))
      map_zero' := by
        ext v
        have h1 : v.1.valuation K (fK ((1 : Dˣ) : D)) = 1 := by simp
        have hunz : WithZero.unzero (hval_ne0 v.1 (Additive.toMul (0 : Additive Dˣ))) = 1 := by
          apply WithZero.coe_injective
          rw [WithZero.coe_unzero, WithZero.coe_one]
          exact h1
        change Multiplicative.toAdd (WithZero.unzero (hval_ne0 v.1 (Additive.toMul 0))) = 0
        rw [hunz, toAdd_one]
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have hmul : WithZero.unzero (hval_ne0 v.1 (Additive.toMul (u₁ + u₂))) =
            WithZero.unzero (hval_ne0 v.1 (Additive.toMul u₁)) *
              WithZero.unzero (hval_ne0 v.1 (Additive.toMul u₂)) := by
          apply WithZero.coe_injective
          rw [WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero, WithZero.coe_unzero]
          simp [map_mul]
        change Multiplicative.toAdd (WithZero.unzero (hval_ne0 v.1 (Additive.toMul (u₁ + u₂)))) =
          Multiplicative.toAdd (WithZero.unzero (hval_ne0 v.1 (Additive.toMul u₁))) +
            Multiplicative.toAdd (WithZero.unzero (hval_ne0 v.1 (Additive.toMul u₂)))
        rw [hmul, toAdd_mul] }
  let φ : Additive Dˣ →ₗ[ℤ] (S_b → ℤ) := φ_add.toIntLinearMap
  let ι_add : Additive (𝓞 K)ˣ →+ Additive Dˣ :=
    MonoidHom.toAdditive (Units.map (f : 𝓞 K →* D))
  let ι : Additive (𝓞 K)ˣ →ₗ[ℤ] Additive Dˣ := ι_add.toIntLinearMap
  have hker_le : LinearMap.ker φ ≤ LinearMap.range ι := by
    intro u hu
    let uD : Dˣ := Additive.toMul u
    have hval_le_all : ∀ w : Dˣ,
        (∀ v : S_b, v.1.valuation K (fK (w : D)) = 1) →
        ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = fK (w : D) := by
      intro w hw
      refine HeightOneSpectrum.mem_integers_of_valuation_le_one K (fK (w : D)) fun v ↦ ?_
      by_cases hv : v ∈ S_b
      · exact le_of_eq (hw ⟨v, hv⟩)
      · have hbv : b ∉ v.asIdeal := fun h ↦ hv ((hSb_mem v).mpr h)
        obtain ⟨a, k, hwk⟩ := away_surj b (w : D)
        have hK : fK (w : D) * (algebraMap (𝓞 K) K b) ^ k = algebraMap (𝓞 K) K a := by
          simpa [map_mul, map_pow, hfK_comp] using congrArg fK hwk
        have hvb : v.valuation K (algebraMap (𝓞 K) K b) = 1 := by
          rw [v.valuation_of_algebraMap, v.intValuation_eq_one_iff_mem_primeCompl]
          exact hbv
        have hval_mul : v.valuation K (fK (w : D)) * 1 ^ k =
            v.valuation K (algebraMap (𝓞 K) K a) := by
          rw [← hvb, ← map_pow, ← map_mul, hK]
        rw [one_pow, mul_one] at hval_mul
        rw [hval_mul]
        exact v.valuation_le_one a
    have hu_one : ∀ v : S_b, v.1.valuation K (fK (uD : D)) = 1 := by
      intro v
      have h0 : φ u v = 0 := congrFun hu v
      have h1 : WithZero.unzero (hval_ne0 v.1 uD) = 1 := by
        simpa [φ, φ_add, uD] using h0
      rw [← WithZero.coe_unzero (hval_ne0 v.1 uD), h1, WithZero.coe_one]
    have hu_inv_one : ∀ v : S_b, v.1.valuation K (fK ((uD⁻¹ : Dˣ) : D)) = 1 := by
      intro v
      have hm : fK (uD : D) * fK ((uD⁻¹ : Dˣ) : D) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hvm := congrArg (v.1.valuation K) hm
      rw [map_mul, map_one, hu_one v, one_mul] at hvm
      exact hvm
    obtain ⟨x, hx⟩ := hval_le_all uD hu_one
    obtain ⟨y, hy⟩ := hval_le_all uD⁻¹ hu_inv_one
    have hxy : x * y = 1 := by
      apply IsFractionRing.injective (𝓞 K) K
      rw [map_mul, map_one, hx, hy, ← map_mul, Units.mul_inv, map_one]
    let ux : (𝓞 K)ˣ := ⟨x, y, hxy, mul_comm x y ▸ hxy⟩
    refine ⟨Additive.ofMul ux, ?_⟩
    change Additive.ofMul (Units.map (f : 𝓞 K →* D) ux) = u
    apply Additive.toMul.injective
    apply Units.ext
    apply hfK_inj
    change fK (f x) = fK (uD : D)
    rw [hfK_comp, hx]
  have hrange_fg : (LinearMap.range φ).FG := IsNoetherian.noetherian _
  have hker_fg : (LinearMap.ker φ).FG := by
    have : Module.Finite ℤ (Additive (𝓞 K)ˣ) := inferInstance
    have hι_fg : (LinearMap.range ι).FG := by
      rw [LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map ι
    have : IsNoetherian ℤ (LinearMap.range ι) := isNoetherian_of_isNoetherianRing_of_finite _ _
    have hsub : (LinearMap.ker φ).comap (LinearMap.range ι).subtype |>.FG :=
      IsNoetherian.noetherian _
    have hmap_eq : ((LinearMap.ker φ).comap (LinearMap.range ι).subtype).map
        (LinearMap.range ι).subtype = LinearMap.ker φ := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hker_le]
    rw [← hmap_eq]
    exact hsub.map _
  have htop_fg : (⊤ : Submodule ℤ (Additive Dˣ)).FG := by
    refine Submodule.fg_of_fg_map_of_fg_inf_ker φ ?_ ?_
    · rw [← LinearMap.range_eq_map]; exact hrange_fg
    · rw [top_inf_eq]; exact hker_fg
  obtain ⟨G_add, hG_span⟩ := htop_fg
  let G : Finset Dˣ := G_add.image Additive.toMul
  have hG_gen : ∀ u : Dˣ, ∃ e : Dˣ → ℤ, u = ∏ g ∈ G, g ^ (e g) := by
    intro u
    have hmem : Additive.ofMul u ∈ Submodule.span ℤ (G_add : Set (Additive Dˣ)) := by
      rw [hG_span]; exact Submodule.mem_top
    rw [Submodule.mem_span_finset] at hmem
    obtain ⟨c, _, hc_sum⟩ := hmem
    let e : Dˣ → ℤ := fun g ↦ c (Additive.ofMul g)
    refine ⟨e, ?_⟩
    have hsum' : ∑ g ∈ G, e g • Additive.ofMul g = Additive.ofMul u := by
      rw [← hc_sum, Finset.sum_image (fun x _ y _ h ↦ Additive.toMul.injective h)]
      rfl
    have hmul' := congrArg Additive.toMul hsum'
    simpa [toMul_sum, toMul_zsmul] using hmul'.symm
  have hclear : ∀ g : Dˣ, ∃ w : 𝓞 K, ∃ m : ℕ,
      w ≠ 0 ∧ IsUnit (f w) ∧ (g : D) * (f b ^ m) ^ 2 = f w := by
    intro g
    obtain ⟨a, k, hgk⟩ := away_surj b (g : D)
    by_cases hk : Even k
    · rcases hk with ⟨m, rfl⟩
      have ha0 : a ≠ 0 := by
        intro ha; rw [ha, map_zero] at hgk
        have hu : IsUnit (f b ^ (m + m)) := (IsLocalization.Away.algebraMap_isUnit b).pow _
        exact g.ne_zero (hu.mul_left_eq_zero.mp hgk)
      have heq : (g : D) * (f b ^ m) ^ 2 = f a := by
        calc (g : D) * (f b ^ m) ^ 2 = (g : D) * f b ^ (m + m) := by rw [sq, ← pow_add]
          _ = f a := hgk
      have hfu : IsUnit (f a) := by
        rw [← heq]
        exact g.isUnit.mul (((IsLocalization.Away.algebraMap_isUnit b).pow m).pow 2)
      exact ⟨a, m, ha0, hfu, heq⟩
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      rcases hodd with ⟨m, rfl⟩
      have ha0 : a * b ≠ 0 := by
        intro hab
        rcases mul_eq_zero.mp hab with ha | hb0
        · rw [ha, map_zero] at hgk
          have hu : IsUnit (f b ^ (2 * m + 1)) := (IsLocalization.Away.algebraMap_isUnit b).pow _
          exact g.ne_zero (hu.mul_left_eq_zero.mp hgk)
        · exact hb hb0
      have heq : (g : D) * (f b ^ (m + 1)) ^ 2 = f (a * b) := by
        calc (g : D) * (f b ^ (m + 1)) ^ 2 = ((g : D) * f b ^ (2 * m + 1)) * f b := by ring
          _ = f a * f b := by rw [hgk]
          _ = f (a * b) := (map_mul f a b).symm
      have hfu : IsUnit (f (a * b)) := by
        rw [← heq]
        exact g.isUnit.mul (((IsLocalization.Away.algebraMap_isUnit b).pow (m + 1)).pow 2)
      exact ⟨a * b, m + 1, ha0, hfu, heq⟩
  let wFn : Dˣ → 𝓞 K := fun g ↦ Classical.choose (hclear g)
  let mFn : Dˣ → ℕ := fun g ↦ Classical.choose (Classical.choose_spec (hclear g))
  have hwFn_spec : ∀ g : Dˣ, wFn g ≠ 0 ∧ IsUnit (f (wFn g)) ∧
      (g : D) * (f b ^ mFn g) ^ 2 = f (wFn g) := fun g ↦
    Classical.choose_spec (Classical.choose_spec (hclear g))
  let U : Finset (𝓞 K) := G.image wFn
  refine ⟨U, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨g, _, rfl⟩
    exact ⟨(hwFn_spec g).1, (hwFn_spec g).2.1⟩
  · intro u
    obtain ⟨e, hu⟩ := hG_gen u
    let tG : Finset Dˣ := G.filter (fun g ↦ e g % 2 = 1)
    let v₀ : Dˣ := ∏ g ∈ G, g ^ (e g / 2)
    have hu_split : u = (∏ g ∈ tG, g) * v₀ ^ 2 := by
      have hprod_each : ∀ g ∈ G,
          g ^ e g = (if e g % 2 = 1 then g else 1) * (g ^ (e g / 2)) ^ 2 := by
        intro g _
        have hmod := Int.emod_add_mul_ediv (e g) 2
        have hmod_cases : e g % 2 = 0 ∨ e g % 2 = 1 := Int.emod_two_eq_zero_or_one (e g)
        rcases hmod_cases with h0 | h1
        · simp only [h0, zero_ne_one, ↓reduceIte, one_mul]
          rw [← zpow_natCast, ← zpow_mul]
          congr 1; push_cast; omega
        · simp only [h1, ↓reduceIte]
          rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add]
          congr 1; push_cast; omega
      calc u = ∏ g ∈ G, g ^ e g := hu
        _ = ∏ g ∈ G, ((if e g % 2 = 1 then g else 1) * (g ^ (e g / 2)) ^ 2) :=
            Finset.prod_congr rfl hprod_each
        _ = (∏ g ∈ G, if e g % 2 = 1 then g else 1) * (∏ g ∈ G, (g ^ (e g / 2)) ^ 2) :=
            Finset.prod_mul_distrib
        _ = (∏ g ∈ tG, g) * v₀ ^ 2 := by
            rw [← Finset.prod_filter, Finset.prod_pow]
    have hreduce : ∀ s : Finset Dˣ, s ⊆ G →
        ∃ t ⊆ U, ∃ v : Dˣ, ((∏ g ∈ s, g : Dˣ) : D) = (∏ w ∈ t, f w) * (v : D) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨∅, Finset.empty_subset U, 1, by simp⟩
      | insert g s hgs ih =>
        intro hsG
        obtain ⟨t, htU, v, hv⟩ := ih ((Finset.subset_insert g s).trans hsG)
        have hgG : g ∈ G := hsG (Finset.mem_insert_self g s)
        have hwgU : wFn g ∈ U := Finset.mem_image_of_mem wFn hgG
        let ub : Dˣ := (IsLocalization.Away.algebraMap_isUnit b).unit
        have hg_eq : (g : D) = f (wFn g) * ((ub ^ mFn g)⁻¹ : Dˣ) ^ 2 := by
          have h1 := (hwFn_spec g).2.2
          have h2 : (f b ^ mFn g : D) = ((ub ^ mFn g : Dˣ) : D) := by simp [f, ub]
          rw [h2] at h1
          have hinv : ((ub ^ mFn g : Dˣ) : D) * (((ub ^ mFn g)⁻¹ : Dˣ) : D) = 1 :=
            Units.mul_inv (ub ^ mFn g)
          calc (g : D)
              = ((g : D) * ((ub ^ mFn g : Dˣ) : D) ^ 2) *
                  (((ub ^ mFn g)⁻¹ : Dˣ) : D) ^ 2 := by
                rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
            _ = f (wFn g) * (((ub ^ mFn g)⁻¹ : Dˣ) : D) ^ 2 := by rw [h1]
        by_cases hmem : wFn g ∈ t
        · let uw : Dˣ := (hwFn_spec g).2.1.unit
          refine ⟨t.erase (wFn g), (Finset.erase_subset _ _).trans htU,
            uw * (ub ^ mFn g)⁻¹ * v, ?_⟩
          rw [Finset.prod_insert hgs, Units.val_mul, hg_eq, hv]
          have hsplit_t : ∏ w ∈ t, f w = f (wFn g) * ∏ w ∈ t.erase (wFn g), f w :=
            (Finset.mul_prod_erase t (fun w ↦ f w) hmem).symm
          rw [hsplit_t]
          have huw : (uw : D) = f (wFn g) := rfl
          push_cast [Units.val_mul]
          rw [huw]
          ring
        · refine ⟨insert (wFn g) t, Finset.insert_subset hwgU htU, (ub ^ mFn g)⁻¹ * v, ?_⟩
          rw [Finset.prod_insert hgs, Units.val_mul, hg_eq, hv, Finset.prod_insert hmem]
          push_cast [Units.val_mul]
          ring
    obtain ⟨t, htU, v₁, hv₁⟩ := hreduce tG (Finset.filter_subset _ G)
    refine ⟨t, htU, v₁ * v₀, ?_⟩
    rw [hu_split, Units.val_mul, Units.val_pow_eq_pow_val, hv₁]
    push_cast [Units.val_mul]
    ring

end AwayHelpers

section MainTheorem

/-- **Interpretability of `ℤ` in localizations of rings of integers of number fields**:
for any number field `K` and nonzero algebraic integer `b : 𝓞 K`, the ring `ℤ` is first-order
interpretable (with parameters) in `Localization.Away b`. -/
theorem interpretable_int_localization_ringOfIntegers (K : Type) [Field K] [NumberField K]
    (b : 𝓞 K) (hb : b ≠ 0) :
    Interpretable Language.ring ℤ Language.ring (Localization.Away b) := by
  classical
  let D := Localization.Away b
  let f : 𝓞 K →+* D := algebraMap (𝓞 K) D
  have hb_nzd : Submonoid.powers b ≤ (𝓞 K)⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hb)
  have : IsDomain D := IsLocalization.isDomain_localization hb_nzd
  have : IsDedekindDomain D := IsLocalization.isDedekindDomain (𝓞 K) hb_nzd D
  have hf_inj : Function.Injective f := IsLocalization.injective D hb_nzd
  -- Step 1: Prime correspondence between `HeightOneSpectrum D` and `b`-avoiding primes of `𝓞 K`.
  have hcomap_ne_bot : ∀ P : HeightOneSpectrum D, Ideal.comap f P.asIdeal ≠ ⊥ := by
    intro P hbot
    obtain ⟨z, hzP, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
    obtain ⟨a, k, hzk⟩ := away_surj b z
    have hfa : f a ∈ P.asIdeal := hzk ▸ P.asIdeal.mul_mem_right _ hzP
    have ha0 : a = 0 := Ideal.mem_bot.mp (hbot ▸ hfa)
    rw [ha0, map_zero] at hzk
    have hu : IsUnit (f b ^ k) := (IsLocalization.Away.algebraMap_isUnit b).pow k
    exact hz0 (hu.mul_left_eq_zero.mp hzk)
  let comapPrime : HeightOneSpectrum D → HeightOneSpectrum (𝓞 K) := fun P ↦
    ⟨Ideal.comap f P.asIdeal,
      ((IsLocalization.isPrime_iff_isPrime_disjoint (Submonoid.powers b) D P.asIdeal).mp
        P.isPrime).1,
      hcomap_ne_bot P⟩
  have hcomap_not_b : ∀ P : HeightOneSpectrum D, b ∉ (comapPrime P).asIdeal := by
    intro P hmem
    have hdisj :=
      ((IsLocalization.isPrime_iff_isPrime_disjoint (Submonoid.powers b) D P.asIdeal).mp
        P.isPrime).2
    exact Set.disjoint_left.mp hdisj ⟨1, pow_one b⟩ hmem
  have hmap_comap : ∀ P : HeightOneSpectrum D, Ideal.map f (comapPrime P).asIdeal = P.asIdeal :=
    fun P ↦ IsLocalization.map_under (Submonoid.powers b) D P.asIdeal
  have hdisj_of_not_b : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), b ∉ 𝔭.asIdeal →
      Disjoint (Submonoid.powers b : Set (𝓞 K)) (𝔭.asIdeal : Set (𝓞 K)) := by
    intro 𝔭 hbp
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    exact hbp (𝔭.isPrime.mem_of_pow_mem k hmem)
  let mapPrime : (𝔭 : HeightOneSpectrum (𝓞 K)) → b ∉ 𝔭.asIdeal → HeightOneSpectrum D :=
    fun 𝔭 hbp ↦
      ⟨Ideal.map f 𝔭.asIdeal,
        IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers b) D 𝔭.asIdeal 𝔭.isPrime
          (hdisj_of_not_b 𝔭 hbp),
        by
          intro hbot
          obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
          have hfx : f x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem f hx)
          exact hx0 (hf_inj (hfx.trans (map_zero f).symm))⟩
  have hcomap_mapPrime : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (hbp : b ∉ 𝔭.asIdeal),
      comapPrime (mapPrime 𝔭 hbp) = 𝔭 := fun 𝔭 hbp ↦ by
    apply HeightOneSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers b) D 𝔭.isPrime
      (hdisj_of_not_b 𝔭 hbp)
  have hsq_mod_iff : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (hbp : b ∉ 𝔭.asIdeal) (x : 𝓞 K),
      (∃ z : D, z ^ 2 - f x ∈ (mapPrime 𝔭 hbp).asIdeal) ↔
        (∃ z : 𝓞 K, z ^ 2 - x ∈ 𝔭.asIdeal) := by
    intro 𝔭 hbp x
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨a, k, hzk⟩ := away_surj b z
      have hbk_not : b ^ k ∉ 𝔭.asIdeal := fun h ↦ hbp (𝔭.isPrime.mem_of_pow_mem k h)
      have hmax : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
      have htop : 𝔭.asIdeal ⊔ Ideal.span {b ^ k} = ⊤ := by
        by_contra hne
        have heq : 𝔭.asIdeal = 𝔭.asIdeal ⊔ Ideal.span {b ^ k} := hmax.eq_of_le hne le_sup_left
        exact hbk_not ((le_sup_right.trans heq.symm.le) (Ideal.subset_span rfl))
      rcases Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _) with
        ⟨q, hq, y, hy, hqy⟩
      rcases Ideal.mem_span_singleton.mp hy with ⟨r, rfl⟩
      have hrb_sub : b ^ k * r - 1 ∈ 𝔭.asIdeal := by
        have h1 : b ^ k * r - 1 = -q := by linear_combination hqy
        rw [h1]; exact 𝔭.asIdeal.neg_mem hq
      refine ⟨r * a, ?_⟩
      have hunder : Ideal.comap f (mapPrime 𝔭 hbp).asIdeal = 𝔭.asIdeal :=
        congrArg HeightOneSpectrum.asIdeal (hcomap_mapPrime 𝔭 hbp)
      rw [← hunder, Ideal.mem_comap]
      have hfa : f a = z * f b ^ k := hzk.symm
      have hid : f ((r * a) ^ 2 - x) =
          (f (b ^ k * r - 1) * (f (b ^ k * r) + 1)) * z ^ 2 + (z ^ 2 - f x) := by
        simp only [map_sub, map_pow, map_mul, map_one, hfa]
        ring
      rw [hid]
      exact (mapPrime 𝔭 hbp).asIdeal.add_mem
        ((mapPrime 𝔭 hbp).asIdeal.mul_mem_right _
          ((mapPrime 𝔭 hbp).asIdeal.mul_mem_right _ (Ideal.mem_map_of_mem f hrb_sub))) hz
    · rintro ⟨z, hz⟩
      refine ⟨f z, ?_⟩
      have h1 : (f z) ^ 2 - f x = f (z ^ 2 - x) := by simp [map_sub, map_pow]
      rw [h1]
      exact Ideal.mem_map_of_mem f hz
  -- Step 2: Subgroup `K_b`, quotient `Γ = Cl(𝓞 K) / (Sq ⊔ K_b)`, and 2-torsion `T2`.
  let S_b : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_containing hb).toFinset
  have hSb : ∀ v : HeightOneSpectrum (𝓞 K), v ∈ S_b ↔ b ∈ v.asIdeal := fun v ↦
    Set.Finite.mem_toFinset _
  let K_b : Subgroup (ClassGroup (𝓞 K)) :=
    Subgroup.closure {c | ∃ v ∈ S_b,
      c = ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩}
  have hKb_mem : ∀ v : HeightOneSpectrum (𝓞 K), b ∈ v.asIdeal →
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ∈ K_b := fun v hv ↦
    Subgroup.subset_closure ⟨v, (hSb v).mpr hv, rfl⟩
  let sqHom : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K) :=
    { toFun := fun c ↦ c ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y ↦ mul_pow x y 2 }
  let H : Subgroup (ClassGroup (𝓞 K)) := sqHom.range ⊔ K_b
  let Γ := ClassGroup (𝓞 K) ⧸ H
  let : Fintype Γ := Fintype.ofFinite Γ
  let Γlist : List Γ := (Finset.univ : Finset Γ).toList
  have hΓlist : ∀ γ : Γ, γ ∈ Γlist := fun γ ↦ Finset.mem_toList.mpr (Finset.mem_univ γ)
  -- Representative ideals `𝔠O γ` coprime to `(b)` with `[𝔠O γ] = (rep γ)⁻¹`.
  have h𝔠_ex : ∀ γ : Γ, ∃ I : (Ideal (𝓞 K))⁰,
      QuotientGroup.mk (s := H) (ClassGroup.mk0 I) = γ⁻¹ ∧
      IsCoprime I.1 (Ideal.span {b}) := by
    intro γ
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨I, hI_mk, hI_cop⟩ :=
      ClassGroup.exists_mk0_eq_and_isCoprime c⁻¹ (span_singleton_ne_bot hb)
    exact ⟨I, by rw [hI_mk, QuotientGroup.mk_inv], hI_cop⟩
  let 𝔠O : Γ → (Ideal (𝓞 K))⁰ := fun γ ↦ Classical.choose (h𝔠_ex γ)
  have h𝔠O_mk : ∀ γ : Γ,
      QuotientGroup.mk (s := H) (ClassGroup.mk0 (𝔠O γ)) = γ⁻¹ :=
    fun γ ↦ (Classical.choose_spec (h𝔠_ex γ)).1
  let 𝔠D : Γ → Ideal D := fun γ ↦ Ideal.map f (𝔠O γ).1
  have h𝔠D_ne : ∀ γ : Γ, 𝔠D γ ≠ ⊥ := by
    intro γ hbot
    obtain ⟨x, hx, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (𝔠O γ))
    have hfx : f x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem f hx)
    exact hx0 (hf_inj (hfx.trans (map_zero f).symm))
  let cPair : Γ → D × D := fun γ ↦
    let h := exists_pair_eq_ideal (h𝔠D_ne γ)
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hcPair : ∀ γ : Γ, Ideal.span {(cPair γ).1, (cPair γ).2} = 𝔠D γ := fun γ ↦
    Classical.choose_spec (Classical.choose_spec (exists_pair_eq_ideal (h𝔠D_ne γ)))
  let c₀ : Γ → 𝓞 K := fun γ ↦
    Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (𝔠O γ)))
  have hc₀ : ∀ γ : Γ, c₀ γ ∈ (𝔠O γ).1 ∧ c₀ γ ≠ 0 := fun γ ↦
    Classical.choose_spec
      (Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (𝔠O γ)))
  -- 2-torsion modulo `K_b`: `T2 = {c | c^2 ∈ K_b}`.
  let T2 : Finset (ClassGroup (𝓞 K)) := Finset.univ.filter (fun c ↦ c ^ 2 ∈ K_b)
  have hT2_mem : ∀ c : ClassGroup (𝓞 K), c ∈ T2 ↔ c ^ 2 ∈ K_b := fun c ↦ by
    simp [T2]
  have h𝔞_ex : ∀ c : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 I = c ∧ IsCoprime I.1 (Ideal.span {b}) := fun c ↦
    ClassGroup.exists_mk0_eq_and_isCoprime c (span_singleton_ne_bot hb)
  let 𝔞O : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰ := fun c ↦ Classical.choose (h𝔞_ex c)
  have h𝔞O_mk : ∀ c, ClassGroup.mk0 (𝔞O c) = c := fun c ↦ (Classical.choose_spec (h𝔞_ex c)).1
  let a₀ : ClassGroup (𝓞 K) → 𝓞 K := fun c ↦
    Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (𝔞O c)))
  have ha₀ : ∀ c, a₀ c ∈ (𝔞O c).1 ∧ a₀ c ≠ 0 := fun c ↦
    Classical.choose_spec
      (Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (𝔞O c)))
  have hwT_ex : ∀ c : ClassGroup (𝓞 K), c ∈ T2 →
      ∃ w : 𝓞 K, w ≠ 0 ∧ Ideal.map f ((𝔞O c).1 ^ 2) = Ideal.span {f w} := by
    intro c hc
    have hpow : ClassGroup.mk0 ((𝔞O c) ^ 2) ∈ K_b := by
      rw [map_pow, h𝔞O_mk c]; exact (hT2_mem c).mp hc
    obtain ⟨w, hw0, hweq⟩ := exists_map_principal_of_mem_Kb hb S_b hSb K_b rfl ((𝔞O c) ^ 2) hpow
    refine ⟨w, hw0, ?_⟩
    simpa only [SubmonoidClass.coe_pow] using hweq
  let wT : ClassGroup (𝓞 K) → 𝓞 K := fun c ↦
    if hc : c ∈ T2 then Classical.choose (hwT_ex c hc) else 1
  have hwT_ne : ∀ c ∈ T2, wT c ≠ 0 := fun c hc ↦ by
    simp only [wT, hc, ↓reduceDIte]
    exact (Classical.choose_spec (hwT_ex c hc)).1
  have hwT_eq : ∀ c ∈ T2, Ideal.map f ((𝔞O c).1 ^ 2) = Ideal.span {f (wT c)} := fun c hc ↦ by
    simp only [wT, hc, ↓reduceDIte]
    exact (Classical.choose_spec (hwT_ex c hc)).2
  -- Unit-square generators `U` and combined test set `W` and modulus `m₀`, `M₀`.
  obtain ⟨U, hU_unit, hU_gen⟩ := exists_unit_sq_generators hb
  let W : Finset (𝓞 K) := insert (-1) (U ∪ T2.image wT)
  have hW_ne : ∀ w ∈ W, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact neg_ne_zero.mpr one_ne_zero
    · rcases Finset.mem_union.mp hw' with hwU | hwT
      · exact (hU_unit w hwU).1
      · rcases Finset.mem_image.mp hwT with ⟨c, hc, rfl⟩
        exact hwT_ne c hc
  let Wlist : List (𝓞 K) := W.toList
  have hWlist : ∀ w : 𝓞 K, w ∈ Wlist ↔ w ∈ W := fun w ↦ Finset.mem_toList
  let m₀ : 𝓞 K := 2 * b * (∏ w ∈ W, w) * (∏ γ : Γ, c₀ γ) * (∏ c ∈ T2, a₀ c)
  have hm₀_ne : m₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) ?_) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr hW_ne
    · exact Finset.prod_ne_zero_iff.mpr (fun γ _ ↦ (hc₀ γ).2)
    · exact Finset.prod_ne_zero_iff.mpr (fun c _ ↦ (ha₀ c).2)
  let M₀ : D := f m₀
  have hM₀_not_props : ∀ P : HeightOneSpectrum D, M₀ ∉ P.asIdeal →
      (2 : 𝓞 K) ∉ (comapPrime P).asIdeal ∧
      (∀ w ∈ W, w ∉ (comapPrime P).asIdeal) ∧
      (∀ γ : Γ, c₀ γ ∉ (comapPrime P).asIdeal) ∧
      (∀ c ∈ T2, a₀ c ∉ (comapPrime P).asIdeal) := by
    intro P hP
    have hm : m₀ ∉ (comapPrime P).asIdeal := hP
    have hp := (comapPrime P).isPrime
    have h1 : 2 * b * (∏ w ∈ W, w) * (∏ γ : Γ, c₀ γ) ∉ (comapPrime P).asIdeal ∧
        (∏ c ∈ T2, a₀ c) ∉ (comapPrime P).asIdeal :=
      ⟨fun h ↦ hm ((comapPrime P).asIdeal.mul_mem_right _ h),
       fun h ↦ hm ((comapPrime P).asIdeal.mul_mem_left _ h)⟩
    have h2 : 2 * b * (∏ w ∈ W, w) ∉ (comapPrime P).asIdeal ∧
        (∏ γ : Γ, c₀ γ) ∉ (comapPrime P).asIdeal :=
      ⟨fun h ↦ h1.1 ((comapPrime P).asIdeal.mul_mem_right _ h),
       fun h ↦ h1.1 ((comapPrime P).asIdeal.mul_mem_left _ h)⟩
    have h3 : 2 * b ∉ (comapPrime P).asIdeal ∧ (∏ w ∈ W, w) ∉ (comapPrime P).asIdeal :=
      ⟨fun h ↦ h2.1 ((comapPrime P).asIdeal.mul_mem_right _ h),
       fun h ↦ h2.1 ((comapPrime P).asIdeal.mul_mem_left _ h)⟩
    refine ⟨fun h ↦ h3.1 ((comapPrime P).asIdeal.mul_mem_right _ h),
      fun w hw hmem ↦ h3.2 ((Finset.mul_prod_erase W id hw) ▸
        (comapPrime P).asIdeal.mul_mem_right _ hmem),
      fun γ hmem ↦ h2.2 ((Finset.mul_prod_erase Finset.univ c₀ (Finset.mem_univ γ)) ▸
        (comapPrime P).asIdeal.mul_mem_right _ hmem),
      fun c hc hmem ↦ h1.2 ((Finset.mul_prod_erase T2 a₀ hc) ▸
        (comapPrime P).asIdeal.mul_mem_right _ hmem)⟩
  -- Step 3: `IsTestPrime`, `QuadWitness`, `Rel`, and first-order formulas `testF`, `legF`.
  let IsTestPrime : HeightOneSpectrum D → Prop := fun Q ↦
    M₀ ∉ Q.asIdeal ∧ ∀ w ∈ W, ∃ z : D, z ^ 2 - f w ∈ Q.asIdeal
  let qPair2 : IdealPairTerm D (Fin 2) := varPair 0 1
  let testF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 2) :=
    (idealMemFormula qPair2 (rCon M₀)).not ⊓
      listAnd (Wlist.map fun w ↦
        (idealMemFormula (idealPairRelabel (Sum.inl : Fin 2 → Fin 2 ⊕ Unit) qPair2)
          (rSub (rMul (Term.var (Sum.inr ())) (Term.var (Sum.inr ()))) (rCon (f w)))).iExs Unit)
  have htest : ∀ a₁ a₂ : D, ∀ Q : HeightOneSpectrum D,
      Ideal.span {a₁, a₂} = Q.asIdeal → (testF.Realize ![a₁, a₂] ↔ IsTestPrime Q) := by
    intro a₁ a₂ Q hQ
    simp only [testF, qPair2, Formula.realize_inf, Formula.realize_not, realize_idealMemFormula_iff,
      realize_rCon, idealPairSpan_varPair, Matrix.cons_val_zero, Matrix.cons_val_one, hQ,
      realize_listAnd, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Formula.realize_iExs, idealPairSpan_relabel, realize_rSub, realize_rMul,
      Term.realize_var, Sum.elim_inr, IsTestPrime]
    constructor
    · rintro ⟨hM, hW⟩
      refine ⟨hM, fun w hw ↦ ?_⟩
      obtain ⟨z, hz⟩ := hW w ((hWlist w).mpr hw)
      refine ⟨z (), ?_⟩
      simpa [Function.comp_def, hQ, sq] using hz
    · rintro ⟨hM, hW⟩
      refine ⟨hM, fun w hw ↦ ?_⟩
      obtain ⟨z, hz⟩ := hW w ((hWlist w).mp hw)
      refine ⟨fun _ ↦ z, ?_⟩
      simpa [Function.comp_def, hQ, sq] using hz
  let QuadWitness : HeightOneSpectrum D → HeightOneSpectrum D → Γ → Ideal D → D → Prop :=
    fun P Q γ B π ↦ B ≠ ⊥ ∧ ¬ B ≤ Q.asIdeal ∧ P.asIdeal * 𝔠D γ * B ^ 2 = Ideal.span {π}
  let Rel : HeightOneSpectrum D → HeightOneSpectrum D → Prop := fun P Q ↦
    ∃ γ : Γ, ∃ B : Ideal D, ∃ π : D,
      QuadWitness P Q γ B π ∧ ∃ z : D, z ^ 2 - π ∈ Q.asIdeal
  let legBranch : Γ → Language.ring[[(Set.univ : Set D)]].Formula (Fin 4) := fun γ ↦
    let pP : IdealPairTerm D (Fin 4 ⊕ Fin 8) := varPair (Sum.inl 0) (Sum.inl 1)
    let qP : IdealPairTerm D (Fin 4 ⊕ Fin 8) := varPair (Sum.inl 2) (Sum.inl 3)
    let bP : IdealPairTerm D (Fin 4 ⊕ Fin 8) := varPair (Sum.inr 0) (Sum.inr 1)
    let tP : IdealPairTerm D (Fin 4 ⊕ Fin 8) := varPair (Sum.inr 2) (Sum.inr 3)
    let sP : IdealPairTerm D (Fin 4 ⊕ Fin 8) := varPair (Sum.inr 4) (Sum.inr 5)
    let cP : IdealPairTerm D (Fin 4 ⊕ Fin 8) := (rCon (cPair γ).1, rCon (cPair γ).2)
    let piP : IdealPairTerm D (Fin 4 ⊕ Fin 8) := (Term.var (Sum.inr 6), rZero)
    (idealNonzeroFormula bP ⊓
      (idealLeFormula bP qP).not ⊓
      idealMulFormula pP cP tP ⊓
      idealMulFormula bP bP sP ⊓
      idealMulFormula tP sP piP ⊓
      idealMemFormula qP
        (rSub (rMul (Term.var (Sum.inr 7)) (Term.var (Sum.inr 7)))
          (Term.var (Sum.inr 6)))).iExs (Fin 8)
  let legF : Language.ring[[(Set.univ : Set D)]].Formula (Fin 4) :=
    listOr (Γlist.map legBranch)
  have hleg : ∀ p₁ p₂ q₁ q₂ : D, ∀ P Q : HeightOneSpectrum D,
      Ideal.span {p₁, p₂} = P.asIdeal → Ideal.span {q₁, q₂} = Q.asIdeal →
      M₀ ∉ P.asIdeal → IsTestPrime Q → P ≠ Q → (legF.Realize ![p₁, p₂, q₁, q₂] ↔ Rel P Q) := by
    intro p₁ p₂ q₁ q₂ P Q hP hQ _ _ _
    simp only [legF, realize_listOr, List.mem_map]
    constructor
    · rintro ⟨_, ⟨γ, _, rfl⟩, hbr⟩
      simp only [legBranch, Formula.realize_iExs, Formula.realize_inf,
        realize_idealNonzeroFormula_iff, Formula.realize_not, realize_idealLeFormula_iff,
        realize_idealMulFormula_iff, realize_idealMemFormula_iff,
        idealPairSpan_def, realize_rCon, realize_rZero, realize_rSub, realize_rMul,
        Term.realize_var, Sum.elim_inr] at hbr
      rcases hbr with ⟨w, ⟨⟨⟨⟨⟨hBne, hBle⟩, hT⟩, hS⟩, hPi⟩, hZ⟩⟩
      refine ⟨γ, Ideal.span {w 0, w 1}, w 6, ⟨hBne, ?_, ?_⟩, w 7, ?_⟩
      · simpa [hQ] using hBle
      · have hT' : P.asIdeal * 𝔠D γ = Ideal.span {w 2, w 3} := by
          simpa [hP, hcPair γ] using hT
        have hS' : Ideal.span {w 0, w 1} ^ 2 = Ideal.span {w 4, w 5} := by
          simpa [sq] using hS
        have hPi' : Ideal.span {w 2, w 3} * Ideal.span {w 4, w 5} = Ideal.span {w 6} := by
          have hpair0 : Ideal.span ({w 6, 0} : Set D) = Ideal.span {w 6} := by simp
          simpa [hpair0] using hPi
        rw [hT', hS', hPi']
      · simpa [hQ, sq] using hZ
    · rintro ⟨γ, B, π, ⟨hBne, hBle, hBeq⟩, z, hz⟩
      refine ⟨legBranch γ, ⟨γ, hΓlist γ, rfl⟩, ?_⟩
      obtain ⟨b₁, b₂, hb_eq⟩ := exists_pair_eq_ideal hBne
      have hT_ne : P.asIdeal * 𝔠D γ ≠ ⊥ := mul_ne_zero P.ne_bot (h𝔠D_ne γ)
      obtain ⟨t₁, t₂, ht_eq⟩ := exists_pair_eq_ideal hT_ne
      have hS_ne : B ^ 2 ≠ ⊥ := pow_ne_zero 2 hBne
      obtain ⟨s₁, s₂, hs_eq⟩ := exists_pair_eq_ideal hS_ne
      simp only [legBranch, Formula.realize_iExs, Formula.realize_inf,
        realize_idealNonzeroFormula_iff, Formula.realize_not, realize_idealLeFormula_iff,
        realize_idealMulFormula_iff, realize_idealMemFormula_iff,
        idealPairSpan_def, realize_rCon, realize_rZero, realize_rSub, realize_rMul,
        Term.realize_var, Sum.elim_inr]
      refine ⟨![b₁, b₂, t₁, t₂, s₁, s₂, π, z], ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · simpa [hb_eq] using hBne
      · simpa [hb_eq, hQ] using hBle
      · simp [hP, hcPair γ, ht_eq]
      · simp [hb_eq, hs_eq, sq]
      · have hpair0 : Ideal.span ({π, 0} : Set D) = Ideal.span {π} := by simp
        simpa [ht_eq, hs_eq, hpair0] using hBeq
      · simpa [hQ, sq] using hz
  -- Step 4: Well-definedness of quadratic residue across witnesses.
  have hwellDef : ∀ {P Q : HeightOneSpectrum D} {γ₁ γ₂ : Γ} {B₁ B₂ : Ideal D} {π₁ π₂ : D},
      IsTestPrime Q → QuadWitness P Q γ₁ B₁ π₁ → QuadWitness P Q γ₂ B₂ π₂ →
      ((∃ z : D, z ^ 2 - π₁ ∈ Q.asIdeal) ↔ (∃ z : D, z ^ 2 - π₂ ∈ Q.asIdeal)) := by
    intro P Q γ₁ γ₂ B₁ B₂ π₁ π₂ hQtest ⟨hB₁ne, hB₁Q, hEq₁⟩ ⟨hB₂ne, hB₂Q, hEq₂⟩
    have hπ₁_ne : π₁ ≠ 0 := by
      intro h0
      have hbot : P.asIdeal * 𝔠D γ₁ * B₁ ^ 2 = ⊥ := by rw [hEq₁, h0, Ideal.span_singleton_zero]
      exact mul_ne_zero (mul_ne_zero P.ne_bot (h𝔠D_ne γ₁)) (pow_ne_zero 2 hB₁ne) hbot
    have hπ₂_ne : π₂ ≠ 0 := by
      intro h0
      have hbot : P.asIdeal * 𝔠D γ₂ * B₂ ^ 2 = ⊥ := by rw [hEq₂, h0, Ideal.span_singleton_zero]
      exact mul_ne_zero (mul_ne_zero P.ne_bot (h𝔠D_ne γ₂)) (pow_ne_zero 2 hB₂ne) hbot
    have hcomap_ne : ∀ B : Ideal D, B ≠ ⊥ → Ideal.comap f B ≠ ⊥ := by
      intro B hB hbot
      obtain ⟨z, hzB, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
      obtain ⟨a, k, hzk⟩ := away_surj b z
      have hfa : f a ∈ B := hzk ▸ B.mul_mem_right _ hzB
      have ha0 : a = 0 := Ideal.mem_bot.mp (hbot ▸ hfa)
      rw [ha0, map_zero] at hzk
      have hu : IsUnit (f b ^ k) := (IsLocalization.Away.algebraMap_isUnit b).pow k
      exact hz0 (hu.mul_left_eq_zero.mp hzk)
    let B'₁ : (Ideal (𝓞 K))⁰ :=
      ⟨Ideal.comap f B₁, mem_nonZeroDivisors_of_ne_zero (hcomap_ne B₁ hB₁ne)⟩
    let B'₂ : (Ideal (𝓞 K))⁰ :=
      ⟨Ideal.comap f B₂, mem_nonZeroDivisors_of_ne_zero (hcomap_ne B₂ hB₂ne)⟩
    have hmapB₁ : Ideal.map f B'₁.1 = B₁ := IsLocalization.map_under (Submonoid.powers b) D B₁
    have hmapB₂ : Ideal.map f B'₂.1 = B₂ := IsLocalization.map_under (Submonoid.powers b) D B₂
    let P' : (Ideal (𝓞 K))⁰ :=
      ⟨(comapPrime P).asIdeal, mem_nonZeroDivisors_of_ne_zero (comapPrime P).ne_bot⟩
    have hKb₁ : ClassGroup.mk0 (P' * 𝔠O γ₁ * B'₁ ^ 2) ∈ K_b := by
      refine mem_Kb_of_map_eq_span hb K_b hKb_mem (P' * 𝔠O γ₁ * B'₁ ^ 2) hπ₁_ne ?_
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
      rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, hmap_comap P, hmapB₁]
      exact hEq₁
    have hKb₂ : ClassGroup.mk0 (P' * 𝔠O γ₂ * B'₂ ^ 2) ∈ K_b := by
      refine mem_Kb_of_map_eq_span hb K_b hKb_mem (P' * 𝔠O γ₂ * B'₂ ^ 2) hπ₂_ne ?_
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
      rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, hmap_comap P, hmapB₂]
      exact hEq₂
    have hγ_eq : γ₁ = γ₂ := by
      have hH_mem : ∀ (γ : Γ) (B' : (Ideal (𝓞 K))⁰),
          ClassGroup.mk0 (P' * 𝔠O γ * B' ^ 2) ∈ K_b →
          QuotientGroup.mk (s := H) (ClassGroup.mk0 P') * γ⁻¹ = 1 := by
        intro γ B' hKb
        have h1 : ClassGroup.mk0 P' * ClassGroup.mk0 (𝔠O γ) * (ClassGroup.mk0 B') ^ 2 ∈ H := by
          have : ClassGroup.mk0 (P' * 𝔠O γ * B' ^ 2) ∈ H := (le_sup_right : K_b ≤ H) hKb
          simpa [map_mul, map_pow] using this
        have h2 : (ClassGroup.mk0 B') ^ 2 ∈ H :=
          (le_sup_left : sqHom.range ≤ H) ⟨ClassGroup.mk0 B', rfl⟩
        have h3 : ClassGroup.mk0 P' * ClassGroup.mk0 (𝔠O γ) ∈ H := by
          simpa [mul_inv_cancel_right] using H.mul_mem h1 (H.inv_mem h2)
        have hq : QuotientGroup.mk (s := H)
            (ClassGroup.mk0 P' * ClassGroup.mk0 (𝔠O γ)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr h3
        simpa [QuotientGroup.mk_mul, h𝔠O_mk γ] using hq
      have h1 := hH_mem γ₁ B'₁ hKb₁
      have h2 := hH_mem γ₂ B'₂ hKb₂
      exact inv_injective (mul_left_cancel (h1.trans h2.symm))
    subst hγ_eq
    have hB_cross : B₁ ^ 2 * Ideal.span {π₂} = B₂ ^ 2 * Ideal.span {π₁} := by
      calc B₁ ^ 2 * Ideal.span {π₂}
          = B₁ ^ 2 * (P.asIdeal * 𝔠D γ₁ * B₂ ^ 2) := by rw [hEq₂]
        _ = B₂ ^ 2 * (P.asIdeal * 𝔠D γ₁ * B₁ ^ 2) := by ring
        _ = B₂ ^ 2 * Ideal.span {π₁} := by rw [hEq₁]
    let y : ClassGroup (𝓞 K) := ClassGroup.mk0 B'₂ * (ClassGroup.mk0 B'₁)⁻¹
    have hyT2 : y ∈ T2 := by
      rw [hT2_mem]
      have hdiv := K_b.mul_mem hKb₂ (K_b.inv_mem hKb₁)
      have heq_y : ClassGroup.mk0 (P' * 𝔠O γ₁ * B'₂ ^ 2) *
          (ClassGroup.mk0 (P' * 𝔠O γ₁ * B'₁ ^ 2))⁻¹ = y ^ 2 := by
        simp only [map_mul, map_pow, y, mul_pow, inv_pow, mul_inv]
        rw [mul_mul_mul_comm]
        have h1 : ClassGroup.mk0 P' * ClassGroup.mk0 (𝔠O γ₁) *
            ((ClassGroup.mk0 P')⁻¹ * (ClassGroup.mk0 (𝔠O γ₁))⁻¹) = 1 := by
          rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, mul_one]
        rw [h1, one_mul]
      rwa [heq_y] at hdiv
    let JQ : Ideal (𝓞 K) := (comapPrime Q).asIdeal * Ideal.span {b}
    have hJQ_ne : JQ ≠ ⊥ :=
      mul_ne_zero (comapPrime Q).ne_bot (span_singleton_ne_bot hb)
    obtain ⟨E, hE_mk, hE_cop⟩ :=
      ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 B'₂)⁻¹ hJQ_ne
    have hE_not_Q : ¬ Ideal.map f E.1 ≤ Q.asIdeal := by
      intro hle
      have hle' : E.1 ≤ (comapPrime Q).asIdeal :=
        Ideal.le_comap_map.trans (Ideal.comap_mono hle)
      have hcopQ : IsCoprime E.1 (comapPrime Q).asIdeal := hE_cop.of_mul_right_left
      have htop : E.1 ⊔ (comapPrime Q).asIdeal = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcopQ
      rw [sup_eq_right.mpr hle'] at htop
      exact (comapPrime Q).isPrime.ne_top htop
    have hB2E_one : ClassGroup.mk0 (B'₂ * E) = 1 := by
      rw [map_mul, hE_mk, mul_inv_cancel]
    obtain ⟨s, hs⟩ := (ClassGroup.mk0_eq_one_iff (B'₂ * E).2).mp hB2E_one
    have hB2E_eq : B₂ * Ideal.map f E.1 = Ideal.span {f s} := by
      have hm := congrArg (Ideal.map f) hs
      simp only [Submonoid.coe_mul, Ideal.map_mul, hmapB₂, Ideal.map_span,
        Set.image_singleton] at hm
      exact hm
    have hfs_not_Q : f s ∉ Q.asIdeal := by
      intro hmem
      have hle : B₂ * Ideal.map f E.1 ≤ Q.asIdeal := by
        rw [hB2E_eq, Ideal.span_singleton_le_iff_mem]; exact hmem
      rcases Q.isPrime.mul_le.mp hle with h1 | h2
      · exact hB₂Q h1
      · exact hE_not_Q h2
    have hB1AE_one : ClassGroup.mk0 (B'₁ * 𝔞O y * E) = 1 := by
      rw [map_mul, map_mul, h𝔞O_mk y, hE_mk]
      dsimp only [y]
      rw [mul_comm (ClassGroup.mk0 B'₂) (ClassGroup.mk0 B'₁)⁻¹, ← mul_assoc,
        mul_inv_cancel, one_mul, mul_inv_cancel]
    obtain ⟨r, hr⟩ := (ClassGroup.mk0_eq_one_iff (B'₁ * 𝔞O y * E).2).mp hB1AE_one
    have hB1AE_eq : B₁ * Ideal.map f (𝔞O y).1 * Ideal.map f E.1 = Ideal.span {f r} := by
      have hm := congrArg (Ideal.map f) hr
      simp only [Submonoid.coe_mul, Ideal.map_mul, hmapB₁, Ideal.map_span,
        Set.image_singleton] at hm
      exact hm
    have hA_not_Q : ¬ Ideal.map f (𝔞O y).1 ≤ Q.asIdeal := by
      intro hle
      have ha_not : a₀ y ∉ (comapPrime Q).asIdeal :=
        (hM₀_not_props Q hQtest.1).2.2.2 y hyT2
      exact ha_not (hle (Ideal.mem_map_of_mem f (ha₀ y).1))
    have hfr_not_Q : f r ∉ Q.asIdeal := by
      intro hmem
      have hle : B₁ * Ideal.map f (𝔞O y).1 * Ideal.map f E.1 ≤ Q.asIdeal := by
        rw [hB1AE_eq, Ideal.span_singleton_le_iff_mem]; exact hmem
      rcases Q.isPrime.mul_le.mp hle with h12 | h3
      · rcases Q.isPrime.mul_le.mp h12 with h1 | h2
        · exact hB₁Q h1
        · exact hA_not_Q h2
      · exact hE_not_Q h3
    have hspan_eq : Ideal.span {(f r) ^ 2 * π₂} = Ideal.span {(f s) ^ 2 * π₁ * f (wT y)} := by
      have hw : Ideal.map f (𝔞O y).1 ^ 2 = Ideal.span {f (wT y)} := by
        rw [← Ideal.map_pow]; exact hwT_eq y hyT2
      calc Ideal.span {(f r) ^ 2 * π₂}
          = Ideal.span {f r} ^ 2 * Ideal.span {π₂} := by
            rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
        _ = (B₁ * Ideal.map f (𝔞O y).1 * Ideal.map f E.1) ^ 2 * Ideal.span {π₂} := by
            rw [hB1AE_eq]
        _ = (B₁ ^ 2 * Ideal.span {π₂}) * Ideal.map f (𝔞O y).1 ^ 2 * Ideal.map f E.1 ^ 2 := by
            ring
        _ = (B₂ ^ 2 * Ideal.span {π₁}) * Ideal.span {f (wT y)} * Ideal.map f E.1 ^ 2 := by
            rw [hB_cross, hw]
        _ = (B₂ * Ideal.map f E.1) ^ 2 * (Ideal.span {π₁} * Ideal.span {f (wT y)}) := by ring
        _ = Ideal.span {f s} ^ 2 * (Ideal.span {π₁} * Ideal.span {f (wT y)}) := by rw [hB2E_eq]
        _ = Ideal.span {(f s) ^ 2 * π₁ * f (wT y)} := by
            rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
              Ideal.span_singleton_mul_span_singleton, mul_assoc]
    obtain ⟨u, hu_eq⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
    obtain ⟨t, htU, v, hv_eq⟩ := hU_gen u
    have hrel_D : (f s) ^ 2 * π₁ * f (wT y) * ((∏ w ∈ t, f w) * (v : D) ^ 2) =
        (f r) ^ 2 * π₂ := by
      simpa [hv_eq] using hu_eq
    have : Q.asIdeal.IsMaximal := Q.isMaximal
    let : Field (D ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
    let qm : D →+* D ⧸ Q.asIdeal := Ideal.Quotient.mk Q.asIdeal
    have hsq_mod : ∀ x : D, (∃ z : D, z ^ 2 - x ∈ Q.asIdeal) ↔ IsSquare (qm x) := by
      intro x
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨qm z, ?_⟩
        have h0 : qm (z ^ 2 - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
        rw [map_sub, map_pow, sub_eq_zero] at h0
        simpa [sq] using h0.symm
      · rintro ⟨y, hy⟩
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨z, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
        rw [map_sub, map_pow, sub_eq_zero]
        simpa [sq] using hy.symm
    have hsq_w : ∀ w ∈ W, IsSquare (qm (f w)) ∧ qm (f w) ≠ 0 := by
      intro w hw
      refine ⟨(hsq_mod (f w)).mp (hQtest.2 w hw), fun h0 ↦ ?_⟩
      have hmemQ : f w ∈ Q.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact (hM₀_not_props Q hQtest.1).2.1 w hw hmemQ
    have hwy_mem : wT y ∈ W :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem wT hyT2))
    obtain ⟨⟨a_y, hay⟩, hay_ne⟩ := hsq_w (wT y) hwy_mem
    have hprod_sq : ∀ s : Finset (𝓞 K), (∀ w ∈ s, w ∈ W) → IsSquare (∏ w ∈ s, qm (f w)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨1, by simp⟩
      | insert w s' hws ih =>
        intro hsW
        rw [Finset.prod_insert hws]
        exact (hsq_w w (hsW w (Finset.mem_insert_self w s'))).1.mul
          (ih fun x hx ↦ hsW x (Finset.mem_insert_of_mem hx))
    have ht_sq : IsSquare (qm (∏ w ∈ t, f w)) ∧ qm (∏ w ∈ t, f w) ≠ 0 := by
      have htW : ∀ w ∈ t, w ∈ W := fun w hw ↦
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (htU hw))
      rw [map_prod]
      exact ⟨hprod_sq t htW, Finset.prod_ne_zero_iff.mpr fun w hw ↦ (hsq_w w (htW w hw)).2⟩
    obtain ⟨⟨a_t, hat⟩, hat_ne⟩ := ht_sq
    have hqm_s : qm (f s) ≠ 0 := fun h0 ↦ hfs_not_Q (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hqm_r : qm (f r) ≠ 0 := fun h0 ↦ hfr_not_Q (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hqm_v : qm (v : D) ≠ 0 := fun h0 ↦
      Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp h0) v.isUnit)
    have hqm_rel := congrArg qm hrel_D
    simp only [map_mul, map_pow] at hqm_rel
    rw [hay, hat] at hqm_rel
    have ha_y_ne : a_y ≠ 0 := fun h0 ↦ hay_ne (by rw [hay, h0, mul_zero])
    have ha_t_ne : a_t ≠ 0 := fun h0 ↦ hat_ne (by rw [hat, h0, mul_zero])
    let cL : D ⧸ Q.asIdeal := qm (f s) * a_y * a_t * qm (v : D)
    have hcL_ne : cL ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hqm_s ha_y_ne) ha_t_ne) hqm_v
    have hsq_eq : cL ^ 2 * qm π₁ = (qm (f r)) ^ 2 * qm π₂ := by
      dsimp only [cL]; linear_combination hqm_rel
    rw [hsq_mod, hsq_mod]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(qm (f r))⁻¹ * cL * x, ?_⟩
      have h1 : (qm (f r)) ^ 2 * qm π₂ = (cL * x) ^ 2 := by rw [← hsq_eq, hx]; ring
      calc qm π₂ = (qm (f r))⁻¹ ^ 2 * ((qm (f r)) ^ 2 * qm π₂) := by field_simp
        _ = (qm (f r))⁻¹ ^ 2 * (cL * x) ^ 2 := by rw [h1]
        _ = ((qm (f r))⁻¹ * cL * x) * ((qm (f r))⁻¹ * cL * x) := by ring
    · rintro ⟨x, hx⟩
      refine ⟨cL⁻¹ * qm (f r) * x, ?_⟩
      have h1 : cL ^ 2 * qm π₁ = (qm (f r) * x) ^ 2 := by rw [hsq_eq, hx]; ring
      calc qm π₁ = cL⁻¹ ^ 2 * (cL ^ 2 * qm π₁) := by field_simp
        _ = cL⁻¹ ^ 2 * (qm (f r) * x) ^ 2 := by rw [h1]
        _ = (cL⁻¹ * qm (f r) * x) * (cL⁻¹ * qm (f r) * x) := by ring
  -- Step 5: Universal bipartition realization `huniv` via `NumberField.exists_prime_quadRes_spec`.
  have huniv : ∀ (S T : Finset (HeightOneSpectrum D)),
      (∀ P ∈ S, M₀ ∉ P.asIdeal) → T ⊆ S →
      ∃ Q : HeightOneSpectrum D, IsTestPrime Q ∧ Q ∉ S ∧ ∀ P ∈ S, Rel P Q ↔ P ∉ T := by
    intro S T hSM hTS
    let JS : Ideal (𝓞 K) := Ideal.span {m₀} * ∏ P ∈ S, (comapPrime P).asIdeal
    have hJS_ne : JS ≠ ⊥ := mul_ne_zero (span_singleton_ne_bot hm₀_ne)
      (Finset.prod_ne_zero_iff.mpr fun P _ ↦ (comapPrime P).ne_bot)
    have hP_wit : ∀ P : HeightOneSpectrum D,
        ∃ (γ : Γ) (B' : (Ideal (𝓞 K))⁰) (πO : 𝓞 K),
          IsCoprime B'.1 JS ∧ πO ≠ 0 ∧
          P.asIdeal * 𝔠D γ * (Ideal.map f B'.1) ^ 2 = Ideal.span {f πO} := by
      intro P
      let P' : (Ideal (𝓞 K))⁰ :=
        ⟨(comapPrime P).asIdeal, mem_nonZeroDivisors_of_ne_zero (comapPrime P).ne_bot⟩
      let γ : Γ := QuotientGroup.mk (ClassGroup.mk0 P')
      have hH_in : ClassGroup.mk0 P' * ClassGroup.mk0 (𝔠O γ) ∈ H := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, h𝔠O_mk γ]
        exact mul_inv_cancel γ
      rcases Subgroup.mem_sup.mp hH_in with ⟨_, ⟨x, rfl⟩, k, hk, hxk⟩
      obtain ⟨B', hB'_mk, hB'_cop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime x⁻¹ hJS_ne
      have hKb_in : ClassGroup.mk0 (P' * 𝔠O γ * B' ^ 2) ∈ K_b := by
        have h1 : ClassGroup.mk0 (P' * 𝔠O γ * B' ^ 2) = k := by
          rw [map_mul, map_mul, map_pow, hB'_mk, ← hxk]
          change (x ^ 2 * k) * (x⁻¹) ^ 2 = k
          rw [mul_right_comm, ← mul_pow, mul_inv_cancel, one_pow, one_mul]
        rwa [h1]
      obtain ⟨πO, hπO_ne, hπO_eq⟩ :=
        exists_map_principal_of_mem_Kb hb S_b hSb K_b rfl (P' * 𝔠O γ * B' ^ 2) hKb_in
      refine ⟨γ, B', πO, hB'_cop, hπO_ne, ?_⟩
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow] at hπO_eq
      rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, hmap_comap P] at hπO_eq
      exact hπO_eq
    let γP : HeightOneSpectrum D → Γ := fun P ↦ Classical.choose (hP_wit P)
    let B'P : HeightOneSpectrum D → (Ideal (𝓞 K))⁰ :=
      fun P ↦ Classical.choose (Classical.choose_spec (hP_wit P))
    let πP : HeightOneSpectrum D → 𝓞 K :=
      fun P ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hP_wit P)))
    have hP_spec : ∀ P : HeightOneSpectrum D,
        IsCoprime (B'P P).1 JS ∧ πP P ≠ 0 ∧
        P.asIdeal * 𝔠D (γP P) * (Ideal.map f (B'P P).1) ^ 2 = Ideal.span {f (πP P)} :=
      fun P ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hP_wit P)))
    let b₀P : HeightOneSpectrum D → 𝓞 K := fun P ↦
      Classical.choose
        (Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (B'P P)))
    have hb₀P : ∀ P, b₀P P ∈ (B'P P).1 ∧ b₀P P ≠ 0 := fun P ↦
      Classical.choose_spec
        (Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (B'P P)))
    have hindep : ∀ t ⊆ S, ∀ u ⊆ W, t.Nonempty →
        ¬ IsSquare ((∏ P ∈ t, algebraMap (𝓞 K) K (πP P)) *
          (∏ w ∈ u, algebraMap (𝓞 K) K w)) := by
      intro t htS u huW ⟨P₀, hP₀t⟩ ⟨y, hy⟩
      have hP₀S : P₀ ∈ S := htS hP₀t
      let 𝔭₀ : HeightOneSpectrum (𝓞 K) := comapPrime P₀
      have hB_not_P₀ : ∀ P ∈ S, ¬ Ideal.map f (B'P P).1 ≤ P₀.asIdeal := by
        intro P _ hle
        have hle' : (B'P P).1 ≤ 𝔭₀.asIdeal := Ideal.le_comap_map.trans (Ideal.comap_mono hle)
        have hcop_prod : IsCoprime (B'P P).1 (∏ Q ∈ S, (comapPrime Q).asIdeal) :=
          (hP_spec P).1.of_mul_right_right
        have hprod_eq : ∏ Q ∈ S, (comapPrime Q).asIdeal =
            𝔭₀.asIdeal * ∏ Q ∈ S.erase P₀, (comapPrime Q).asIdeal :=
          (Finset.mul_prod_erase S (fun Q ↦ (comapPrime Q).asIdeal) hP₀S).symm
        rw [hprod_eq] at hcop_prod
        have hcop0 : IsCoprime (B'P P).1 𝔭₀.asIdeal := hcop_prod.of_mul_right_left
        have htop : (B'P P).1 ⊔ 𝔭₀.asIdeal = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop0
        rw [sup_eq_right.mpr hle'] at htop
        exact 𝔭₀.isPrime.ne_top htop
      have h𝔠_not_P₀ : ∀ γ : Γ, ¬ 𝔠D γ ≤ P₀.asIdeal := by
        intro γ hle
        exact (hM₀_not_props P₀ (hSM P₀ hP₀S)).2.2.1 γ (hle (Ideal.mem_map_of_mem f (hc₀ γ).1))
      have hval_eq_one_other : ∀ P ∈ t.erase P₀,
          𝔭₀.valuation K (algebraMap (𝓞 K) K (πP P)) = 1 := by
        intro P hP
        have hP_ne : P ≠ P₀ := (Finset.mem_erase.mp hP).1
        have hPS : P ∈ S := htS (Finset.mem_of_mem_erase hP)
        rw [𝔭₀.valuation_of_algebraMap, 𝔭₀.intValuation_eq_one_iff_mem_primeCompl]
        intro hmem
        have hle : P.asIdeal * 𝔠D (γP P) * (Ideal.map f (B'P P).1) ^ 2 ≤ P₀.asIdeal := by
          rw [(hP_spec P).2.2, Ideal.span_singleton_le_iff_mem]; exact hmem
        rcases P₀.isPrime.mul_le.mp hle with h12 | h3
        · rcases P₀.isPrime.mul_le.mp h12 with h1 | h2
          · have hmax : P.asIdeal.IsMaximal := P.isMaximal
            exact hP_ne (HeightOneSpectrum.ext (hmax.eq_of_le P₀.isPrime.ne_top h1))
          · exact h𝔠_not_P₀ (γP P) h2
        · exact hB_not_P₀ P hPS (P₀.isPrime.le_of_pow_le h3)
      have hval_w_one : ∀ w ∈ u, 𝔭₀.valuation K (algebraMap (𝓞 K) K w) = 1 := by
        intro w hw
        rw [𝔭₀.valuation_of_algebraMap, 𝔭₀.intValuation_eq_one_iff_mem_primeCompl]
        exact (hM₀_not_props P₀ (hSM P₀ hP₀S)).2.1 w (huW hw)
      have hπ₀_mem : πP P₀ ∈ 𝔭₀.asIdeal := by
        have hle : Ideal.span {f (πP P₀)} ≤ P₀.asIdeal := by
          rw [← (hP_spec P₀).2.2]
          exact Ideal.mul_le_left.trans Ideal.mul_le_left
        exact hle (Ideal.subset_span rfl)
      have hπ₀_not_sq : πP P₀ ∉ 𝔭₀.asIdeal ^ 2 := by
        intro hmem
        have hmemD : f (πP P₀) ∈ P₀.asIdeal ^ 2 := by
          rw [← hmap_comap P₀, ← Ideal.map_pow]
          exact Ideal.mem_map_of_mem f hmem
        have hle : P₀.asIdeal * (𝔠D (γP P₀) * (Ideal.map f (B'P P₀).1) ^ 2) ≤
            P₀.asIdeal * P₀.asIdeal := by
          rw [← mul_assoc, (hP_spec P₀).2.2, ← sq, Ideal.span_singleton_le_iff_mem]
          exact hmemD
        have hdvd : P₀.asIdeal * P₀.asIdeal ∣
            P₀.asIdeal * (𝔠D (γP P₀) * (Ideal.map f (B'P P₀).1) ^ 2) :=
          Ideal.dvd_iff_le.mpr hle
        have hdvd' : P₀.asIdeal ∣ 𝔠D (γP P₀) * (Ideal.map f (B'P P₀).1) ^ 2 :=
          (mul_dvd_mul_iff_left P₀.ne_bot).mp hdvd
        rcases P₀.isPrime.mul_le.mp (Ideal.dvd_iff_le.mp hdvd') with h1 | h2
        · exact h𝔠_not_P₀ (γP P₀) h1
        · exact hB_not_P₀ P₀ hP₀S (P₀.isPrime.le_of_pow_le h2)
      have hval_P₀ : 𝔭₀.valuation K (algebraMap (𝓞 K) K (πP P₀)) = WithZero.exp (-1 : ℤ) := by
        rw [𝔭₀.valuation_of_algebraMap]
        have hle1 : 𝔭₀.intValuation (πP P₀) ≤ WithZero.exp (-1 : ℤ) := by
          simpa using (𝔭₀.intValuation_le_pow_iff_mem (πP P₀) 1).mpr (by simpa using hπ₀_mem)
        have hnot2 : ¬ 𝔭₀.intValuation (πP P₀) ≤ WithZero.exp (-2 : ℤ) := by
          simpa using mt (𝔭₀.intValuation_le_pow_iff_mem (πP P₀) 2).mp hπ₀_not_sq
        rw [𝔭₀.intValuation_if_neg (hP_spec P₀).2.1] at hle1 hnot2 ⊢
        simp only [WithZero.exp_le_exp, neg_le_neg_iff] at hle1 hnot2
        have hcnt : (Associates.mk 𝔭₀.asIdeal).count
            (Associates.mk (Ideal.span {πP P₀})).factors = 1 := by omega
        simp [hcnt]
      have hval_lhs : 𝔭₀.valuation K ((∏ P ∈ t, algebraMap (𝓞 K) K (πP P)) *
          (∏ w ∈ u, algebraMap (𝓞 K) K w)) = WithZero.exp (-1 : ℤ) := by
        rw [map_mul, map_prod, map_prod,
          Finset.prod_eq_one hval_w_one, mul_one,
          ← Finset.mul_prod_erase t _ hP₀t,
          Finset.prod_eq_one hval_eq_one_other, mul_one, hval_P₀]
      have hval_rhs : 𝔭₀.valuation K (y * y) = WithZero.exp (-1 : ℤ) := by
        rw [← hy, hval_lhs]
      have hy_ne : 𝔭₀.valuation K y ≠ 0 := by
        intro h0
        rw [map_mul, h0, zero_mul] at hval_rhs
        exact WithZero.coe_ne_zero hval_rhs.symm
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hy_ne
      rw [map_mul, ← hk] at hval_rhs
      have hk_coe : (WithZero.exp (Multiplicative.toAdd k) : WithZero (Multiplicative ℤ)) =
          (k : WithZero (Multiplicative ℤ)) := by
        change WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd k)) = WithZero.coe k
        rw [ofAdd_toAdd]
      have hk_eq : (WithZero.exp (Multiplicative.toAdd k + Multiplicative.toAdd k) :
          WithZero (Multiplicative ℤ)) = WithZero.exp (-1 : ℤ) := by
        rw [WithZero.exp_add, hk_coe]
        exact hval_rhs
      have hint : Multiplicative.toAdd k + Multiplicative.toAdd k = -1 :=
        WithZero.exp_injective hk_eq
      omega
    have hbad_fin : (S.image comapPrime : Set (HeightOneSpectrum (𝓞 K))) ∪
        {𝔮 | m₀ ∈ 𝔮.asIdeal} ∪
        (⋃ P ∈ (S : Set (HeightOneSpectrum D)), {𝔮 | b₀P P ∈ 𝔮.asIdeal}) |>.Finite := by
      refine (((S.image comapPrime).finite_toSet.union (finite_primes_containing hm₀_ne)).union ?_)
      exact S.finite_toSet.biUnion fun P _ ↦ finite_primes_containing (hb₀P P).2
    obtain ⟨𝔮, h𝔮_notBad, h𝔮_W, h𝔮_S⟩ := NumberField.exists_prime_quadRes_spec
      hbad_fin.toFinset W hW_ne S T hTS πP (fun P _ ↦ (hP_spec P).2.1) hindep
    have h𝔮_clean : (∀ P ∈ S, comapPrime P ≠ 𝔮) ∧ m₀ ∉ 𝔮.asIdeal ∧
        (∀ P ∈ S, b₀P P ∉ 𝔮.asIdeal) := by
      rw [Set.Finite.mem_toFinset] at h𝔮_notBad
      refine ⟨fun P hPS heq ↦ h𝔮_notBad (Or.inl (Or.inl (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨P, hPS, heq⟩)))),
        fun hmem ↦ h𝔮_notBad (Or.inl (Or.inr hmem)),
        fun P hPS hmem ↦ h𝔮_notBad (Or.inr (Set.mem_biUnion hPS hmem))⟩
    have hbq : b ∉ 𝔮.asIdeal := by
      intro hbmem
      apply h𝔮_clean.2.1
      dsimp only [m₀]
      exact 𝔮.asIdeal.mul_mem_right _
        (𝔮.asIdeal.mul_mem_right _
          (𝔮.asIdeal.mul_mem_right _ (𝔮.asIdeal.mul_mem_left 2 hbmem)))
    let Q : HeightOneSpectrum D := mapPrime 𝔮 hbq
    have hQ_comap : comapPrime Q = 𝔮 := hcomap_mapPrime 𝔮 hbq
    have hQ_test : IsTestPrime Q := by
      refine ⟨?_, fun w hw ↦ (hsq_mod_iff 𝔮 hbq w).mpr (h𝔮_W w hw)⟩
      change m₀ ∉ (comapPrime Q).asIdeal
      rw [hQ_comap]
      exact h𝔮_clean.2.1
    have hQ_notS : Q ∉ S := fun hQS ↦ h𝔮_clean.1 Q hQS hQ_comap
    refine ⟨Q, hQ_test, hQ_notS, fun P hPS ↦ ?_⟩
    have hB_ne : Ideal.map f (B'P P).1 ≠ ⊥ := by
      intro hbot
      have h0 : f (b₀P P) = 0 :=
        Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem f (hb₀P P).1)
      exact (hb₀P P).2 (hf_inj (h0.trans (map_zero f).symm))
    have hB_notQ : ¬ Ideal.map f (B'P P).1 ≤ Q.asIdeal := by
      intro hle
      have hmem : b₀P P ∈ (comapPrime Q).asIdeal := hle (Ideal.mem_map_of_mem f (hb₀P P).1)
      rw [hQ_comap] at hmem
      exact h𝔮_clean.2.2 P hPS hmem
    have hwitP : QuadWitness P Q (γP P) (Ideal.map f (B'P P).1) (f (πP P)) :=
      ⟨hB_ne, hB_notQ, (hP_spec P).2.2⟩
    constructor
    · rintro ⟨γ', B', π', hwit', hz'⟩
      have hsqD : ∃ z : D, z ^ 2 - f (πP P) ∈ Q.asIdeal :=
        (hwellDef hQ_test hwit' hwitP).mp hz'
      exact (h𝔮_S P hPS).mp ((hsq_mod_iff 𝔮 hbq (πP P)).mp hsqD)
    · intro hPnotT
      have hsqO : ∃ z : 𝓞 K, z ^ 2 - πP P ∈ 𝔮.asIdeal := (h𝔮_S P hPS).mpr hPnotT
      exact ⟨γP P, Ideal.map f (B'P P).1, f (πP P), hwitP,
        (hsq_mod_iff 𝔮 hbq (πP P)).mpr hsqO⟩
  -- Step 6: Infinitely many primes avoid `M₀` (from `huniv`), then invoke `PrimeCardInterp`.
  have hinf : {P : HeightOneSpectrum D | M₀ ∉ P.asIdeal}.Infinite := by
    intro hfin
    obtain ⟨Q, hQtest, hQnot, _⟩ := huniv hfin.toFinset ∅
      (fun P hP ↦ hfin.mem_toFinset.mp hP) (Finset.empty_subset _)
    exact hQnot (hfin.mem_toFinset.mpr hQtest.1)
  exact interpretable_int_of_primePairFormula hinf IsTestPrime testF htest Rel legF hleg huniv

end MainTheorem

end FirstOrder.Ring
