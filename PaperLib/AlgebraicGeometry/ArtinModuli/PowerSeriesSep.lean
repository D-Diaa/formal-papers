module

public import PaperLib.AlgebraicGeometry.ArtinModuli.SeparatingTranscendence
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# DVR Prime Localizations and Power Series Separability

Provides the DVR localization and positive-characteristic separability infrastructure needed for
Néron `p`-desingularization.

## Main declarations

* `TauCeti.AlgebraicGeometry.isDiscreteValuationRing_and_irreducible_of_factor`: prime-factor
  DVR criterion for local integral domains.
* `TauCeti.AlgebraicGeometry.isPrime_span_C_mvPolynomial` and
  `TauCeti.AlgebraicGeometry.isDiscreteValuationRing_mvPolynomial_atPrime_C`: primality of
  `(C ϖ)` and DVR structure of `(MvPolynomial ι V)_{(C ϖ)}`.
* `TauCeti.AlgebraicGeometry.isPrime_span_C_mvPowerSeries` and
  `TauCeti.AlgebraicGeometry.isDiscreteValuationRing_mvPowerSeries_atPrime_C`: primality of
  `(MvPowerSeries.C ϖ)` and DVR structure of `(MvPowerSeries (Fin n) Λ)_{(C ϖ)}`.
* `TauCeti.AlgebraicGeometry.quotientAtPrimeSpanEquivFractionRing`: canonical residue field
  equivalence `Localization.AtPrime (Ideal.span {p}) ⧸ (p) ≃+* FractionRing (R ⧸ (p))`.
* `TauCeti.AlgebraicGeometry.hasSeparableMinimalRelations_mvPowerSeries`: proves
  `HasSeparableMinimalRelations` for the fraction-field extension
  `FractionRing (MvPolynomial (Fin n) k) → FractionRing (MvPowerSeries (Fin n) k)` over any
  finite field `k`.
-/

universe u

namespace TauCeti.AlgebraicGeometry

open MvPolynomial

section DVRHelpers

public section

/-- Any local integral domain `B` with a nonzero non-unit `ϖ` such that every nonzero element
factors as `u * ϖ ^ m` with `IsUnit u` is a discrete valuation ring with irreducible `ϖ`. -/
lemma isDiscreteValuationRing_and_irreducible_of_factor
    {B : Type*} [CommRing B] [IsDomain B] [IsLocalRing B]
    {ϖ : B} (hϖ_ne : ϖ ≠ 0) (hϖ_nu : ¬ IsUnit ϖ)
    (hfac : ∀ x : B, x ≠ 0 → ∃ (m : ℕ) (u : B), IsUnit u ∧ x = u * ϖ ^ m) :
    IsDiscreteValuationRing B ∧ Irreducible ϖ := by
  classical
  have hpir : IsPrincipalIdealRing B := by
    refine ⟨fun I ↦ ?_⟩
    by_cases hI : I = ⊥
    · subst hI; exact ⟨0, by simp⟩
    · have hex : ∃ m : ℕ, ∃ x ∈ I, ∃ u : B, IsUnit u ∧ x = u * ϖ ^ m := by
        have hne : ∃ x ∈ I, x ≠ 0 := by
          by_contra hall; push Not at hall
          exact hI (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
        obtain ⟨x, hxI, hx0⟩ := hne
        obtain ⟨m, u, hu, hxu⟩ := hfac x hx0
        exact ⟨m, x, hxI, u, hu, hxu⟩
      let k := Nat.find hex
      obtain ⟨x₀, hx₀I, u₀, hu₀, hx₀⟩ := Nat.find_spec hex
      refine ⟨ϖ ^ k, le_antisymm ?_ ?_⟩
      · intro y hyI
        by_cases hy0 : y = 0
        · subst hy0; exact Ideal.zero_mem _
        · obtain ⟨m, u, hu, hyu⟩ := hfac y hy0
          have hkm : k ≤ m := Nat.find_min' hex ⟨y, hyI, u, hu, hyu⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨u * ϖ ^ (m - k), ?_⟩
          calc (u * ϖ ^ (m - k)) * ϖ ^ k = u * (ϖ ^ (m - k) * ϖ ^ k) := mul_assoc _ _ _
            _ = u * ϖ ^ (m - k + k) := by rw [← pow_add]
            _ = u * ϖ ^ m := by rw [Nat.sub_add_cancel hkm]
            _ = y := hyu.symm
      · rw [Submodule.span_singleton_le_iff_mem]
        obtain ⟨u₀', hu₀'⟩ := hu₀
        have h1 : (↑u₀'⁻¹ : B) * x₀ = ϖ ^ k := by
          rw [hx₀, ← mul_assoc, ← hu₀', Units.inv_mul, one_mul]
        rw [← h1]
        exact I.mul_mem_left _ hx₀I
  have hdvr : IsDiscreteValuationRing B :=
    { toIsPrincipalIdealRing := hpir
      not_a_field' := fun hbot ↦ by
        have hmem : ϖ ∈ IsLocalRing.maximalIdeal B := by
          rw [IsLocalRing.mem_maximalIdeal]; exact hϖ_nu
        rw [hbot, Ideal.mem_bot] at hmem
        exact hϖ_ne hmem }
  have hirr : Irreducible ϖ := by
    refine ⟨hϖ_nu, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hϖ_ne (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hϖ_ne (by rw [hab, h0, mul_zero])
    obtain ⟨m, ua, hua, rfl⟩ := hfac a ha0
    obtain ⟨n, ub, hub, rfl⟩ := hfac b hb0
    have hpow : ϖ = (ua * ub) * ϖ ^ (m + n) := by
      calc ϖ = (ua * ϖ ^ m) * (ub * ϖ ^ n) := hab
        _ = (ua * ub) * (ϖ ^ m * ϖ ^ n) := by ring
        _ = (ua * ub) * ϖ ^ (m + n) := by rw [pow_add]
    have hmn : m + n = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : m + n = 0 := by omega
        rw [h0, pow_zero, mul_one] at hpow
        exact hϖ_nu (hpow ▸ hua.mul hub)
      · have hsplit : ϖ ^ (m + n) = ϖ * ϖ ^ (m + n - 1) := by
          conv_lhs => rw [← Nat.add_sub_cancel' (by omega : 1 ≤ m + n), pow_add, pow_one]
        rw [hsplit] at hpow
        have hsub : ϖ * (1 - (ua * ub) * ϖ ^ (m + n - 1)) = 0 := by
          linear_combination hpow
        have h1 : (ua * ub) * ϖ ^ (m + n - 1) = 1 :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hϖ_ne)).symm
        have hpos : 1 ≤ m + n - 1 := by omega
        have hsplit2 : ϖ ^ (m + n - 1) = ϖ * ϖ ^ (m + n - 2) := by
          have hk : m + n - 1 = 1 + (m + n - 2) := by omega
          conv_lhs => rw [hk, pow_add, pow_one]
        rw [hsplit2] at h1
        have hunit : ϖ * ((ua * ub) * ϖ ^ (m + n - 2)) = 1 := by linear_combination h1
        exact hϖ_nu (isUnit_of_mul_isUnit_left (hunit ▸ isUnit_one))
    rcases (by omega : m = 0 ∨ n = 0) with rfl | rfl
    · left; simpa using hua
    · right; simpa using hub
  exact ⟨hdvr, hirr⟩

/-- The principal ideal `(C ϖ)` in `MvPolynomial ι V` is prime for any discrete valuation ring
`V` with uniformizer `ϖ`. -/
lemma isPrime_span_C_mvPolynomial
    {V : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {ϖ : V} (hϖ : Irreducible ϖ) (ι : Type*) :
    (Ideal.span ({C ϖ} : Set (MvPolynomial ι V))).IsPrime := by
  have _ : (Ideal.span ({ϖ} : Set V)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let q : V →+* V ⧸ Ideal.span ({ϖ} : Set V) := Ideal.Quotient.mk _
  let φ : MvPolynomial ι V →+* MvPolynomial ι (V ⧸ Ideal.span ({ϖ} : Set V)) :=
    MvPolynomial.map q
  have hker : RingHom.ker φ = Ideal.span ({C ϖ} : Set (MvPolynomial ι V)) := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hp
      have hcoeff : ∀ m : ι →₀ ℕ, ϖ ∣ p.coeff m := fun m ↦ by
        have hm := congrArg (fun f : MvPolynomial ι _ ↦ f.coeff m) hp
        rw [coeff_map] at hm
        have hm0 : q (p.coeff m) = 0 := by simpa using hm
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm0)
      choose c hc using hcoeff
      refine ⟨∑ m ∈ p.support, monomial m (c m), ?_⟩
      conv_lhs => rw [p.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [C_mul_monomial, hc m]
    · rintro ⟨r, rfl⟩
      rw [map_mul, map_C]
      have : q ϖ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [this, map_zero, zero_mul]
  rw [← hker]
  have _ : Field (V ⧸ Ideal.span ({ϖ} : Set V)) := Ideal.Quotient.field _
  exact RingHom.ker_isPrime φ

/-- For a discrete valuation ring `V` with uniformizer `ϖ`, the localization
`(MvPolynomial ι V)_{(C ϖ)}` is a discrete valuation ring with uniformizer `algebraMap (C ϖ)`. -/
lemma isDiscreteValuationRing_mvPolynomial_atPrime_C
    {V : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {ϖ : V} (hϖ : Irreducible ϖ) (ι : Type*) :
    let P : Ideal (MvPolynomial ι V) := Ideal.span {C ϖ}
    have _ : P.IsPrime := isPrime_span_C_mvPolynomial hϖ ι
    IsDiscreteValuationRing (Localization.AtPrime P) ∧
      Irreducible (algebraMap (MvPolynomial ι V) (Localization.AtPrime P) (C ϖ)) := by
  classical
  intro P hP
  let A := Localization.AtPrime P
  let ϖ_A : A := algebraMap (MvPolynomial ι V) A (C ϖ)
  have hmem_max : ϖ_A ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P A]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have hϖ_ne : ϖ_A ≠ 0 := by
    intro h0
    obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl A (C ϖ)).mp h0
    have hne : (C ϖ : MvPolynomial ι V) ≠ 0 := fun hc ↦
      hϖ.ne_zero (MvPolynomial.C_eq_zero.mp hc)
    have hs_zero : s = 0 := (mul_eq_zero.mp hs0).resolve_right hne
    exact hs (hs_zero ▸ Ideal.zero_mem P)
  have hϖ_nu : ¬ IsUnit ϖ_A := by
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]; exact hmem_max
  have hfac_poly : ∀ f : MvPolynomial ι V, f ≠ 0 →
      ∃ (m : ℕ) (g : MvPolynomial ι V), g ∉ P ∧ f = C ϖ ^ m * g := by
    intro f hf
    have hV_fac : ∀ c : V, c ≠ 0 → ∃ (k : ℕ) (u : V), IsUnit u ∧ c = u * ϖ ^ k := fun c hc ↦ by
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
      exact ⟨k, u, u.isUnit, hu⟩
    have hex : ∃ k : ℕ, ∃ α : ι →₀ ℕ, ¬ (ϖ ^ (k + 1) ∣ f.coeff α) := by
      obtain ⟨α, hα⟩ : ∃ α : ι →₀ ℕ, f.coeff α ≠ 0 := by
        by_contra hall; push Not at hall
        exact hf (MvPolynomial.ext f 0 fun α ↦ by simp [hall α])
      obtain ⟨k, u, hu, hcu⟩ := hV_fac (f.coeff α) hα
      refine ⟨k, α, fun hdvd ↦ ?_⟩
      obtain ⟨q, hq⟩ := hdvd
      rw [hcu, pow_succ] at hq
      have hq' : ϖ ^ k * (u - ϖ * q) = 0 := by linear_combination hq
      have hpow0 : ϖ ^ k ≠ 0 := pow_ne_zero k hϖ.ne_zero
      have hunit : ϖ * q = u :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hq').resolve_left hpow0)).symm
      exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (hunit.symm ▸ hu))
    let m := Nat.find hex
    have hdvd_all : ∀ α : ι →₀ ℕ, ϖ ^ m ∣ f.coeff α := fun α ↦ by
      cases hm : m with
      | zero => simp
      | succ k =>
        by_contra hnd
        have hlt : k < Nat.find hex := by omega
        exact Nat.find_min hex hlt ⟨α, hnd⟩
    choose c hc using hdvd_all
    let g : MvPolynomial ι V := ∑ α ∈ f.support, monomial α (c α)
    have hfg : f = C ϖ ^ m * g := by
      rw [← map_pow]
      conv_lhs => rw [f.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [C_mul_monomial, hc α]
    have hg_notP : g ∉ P := by
      obtain ⟨α₀, hα₀⟩ := Nat.find_spec hex
      intro hgP
      rw [Ideal.mem_span_singleton] at hgP
      obtain ⟨q, hq⟩ := hgP
      apply hα₀
      have hcoeff_g : g.coeff α₀ = ϖ * q.coeff α₀ := by
        rw [hq, coeff_C_mul]
      have hcoeff_f : f.coeff α₀ = ϖ ^ m * g.coeff α₀ := by
        rw [hfg, ← map_pow, coeff_C_mul]
      rw [hcoeff_f, hcoeff_g, pow_succ]
      exact ⟨q.coeff α₀, by ring⟩
    exact ⟨m, g, hg_notP, hfg⟩
  refine isDiscreteValuationRing_and_irreducible_of_factor hϖ_ne hϖ_nu fun x hx ↦ ?_
  obtain ⟨⟨f, ⟨s, hs⟩⟩, hxs⟩ := IsLocalization.surj P.primeCompl x
  have hf0 : f ≠ 0 := by
    intro h0; apply hx
    rw [h0, map_zero] at hxs
    have hs_unit : IsUnit (algebraMap (MvPolynomial ι V) A s) :=
      IsLocalization.map_units A ⟨s, hs⟩
    exact hs_unit.mul_left_eq_zero.mp hxs
  obtain ⟨m, g, hgP, rfl⟩ := hfac_poly f hf0
  obtain ⟨ug, hug⟩ := IsLocalization.map_units A (⟨g, hgP⟩ : P.primeCompl)
  obtain ⟨us, hus⟩ := IsLocalization.map_units A (⟨s, hs⟩ : P.primeCompl)
  refine ⟨m, (ug * us⁻¹ : Aˣ), Units.isUnit _, ?_⟩
  apply (Units.mul_left_inj us).mp
  have hmul : x * (us : A) = algebraMap (MvPolynomial ι V) A (C ϖ ^ m * g) := by
    simpa [hus] using hxs
  rw [hmul, map_mul, map_pow, ← hug]
  change ϖ_A ^ m * (ug : A) = ((ug : A) * (↑us⁻¹ : A)) * ϖ_A ^ m * (us : A)
  calc ϖ_A ^ m * (ug : A) = (ug : A) * ϖ_A ^ m * 1 := by ring
    _ = (ug : A) * ϖ_A ^ m * ((↑us⁻¹ : A) * (us : A)) := by rw [Units.inv_mul]
    _ = ((ug : A) * (↑us⁻¹ : A)) * ϖ_A ^ m * (us : A) := by ring

/-- The principal ideal `(MvPowerSeries.C ϖ)` in `MvPowerSeries (Fin n) Λ` is prime for any
discrete valuation ring `Λ` with uniformizer `ϖ`. -/
lemma isPrime_span_C_mvPowerSeries
    {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {ϖ : Λ} (hϖ : Irreducible ϖ) (n : ℕ) :
    (Ideal.span ({MvPowerSeries.C ϖ} : Set (MvPowerSeries (Fin n) Λ))).IsPrime := by
  have _ : (Ideal.span ({ϖ} : Set Λ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let q : Λ →+* Λ ⧸ Ideal.span ({ϖ} : Set Λ) := Ideal.Quotient.mk _
  let φ : MvPowerSeries (Fin n) Λ →+* MvPowerSeries (Fin n) (Λ ⧸ Ideal.span ({ϖ} : Set Λ)) :=
    MvPowerSeries.map q
  have hker : RingHom.ker φ =
      Ideal.span ({MvPowerSeries.C ϖ} : Set (MvPowerSeries (Fin n) Λ)) := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hcoeff : ∀ α : Fin n →₀ ℕ, ϖ ∣ MvPowerSeries.coeff α f := fun α ↦ by
        have hα := congrArg (fun g : MvPowerSeries (Fin n) _ ↦ MvPowerSeries.coeff α g) hf
        rw [MvPowerSeries.coeff_map, map_zero] at hα
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hα)
      choose c hc using hcoeff
      let g : MvPowerSeries (Fin n) Λ := c
      refine ⟨g, ?_⟩
      ext α
      change MvPowerSeries.coeff α f = MvPowerSeries.coeff α (MvPowerSeries.C ϖ * g)
      rw [MvPowerSeries.coeff_C_mul]
      exact hc α
    · rintro ⟨g, rfl⟩
      rw [map_mul, MvPowerSeries.map_C]
      have : q ϖ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [this, map_zero, zero_mul]
  rw [← hker]
  have _ : Field (Λ ⧸ Ideal.span ({ϖ} : Set Λ)) := Ideal.Quotient.field _
  exact RingHom.ker_isPrime φ

/-- For a discrete valuation ring `Λ` with uniformizer `ϖ`, the localization
`(MvPowerSeries (Fin n) Λ)_{(C ϖ)}` is a discrete valuation ring with uniformizer
`algebraMap (MvPowerSeries.C ϖ)`. -/
lemma isDiscreteValuationRing_mvPowerSeries_atPrime_C
    {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {ϖ : Λ} (hϖ : Irreducible ϖ) (n : ℕ) :
    have _ : Nontrivial (MvPowerSeries (Fin n) Λ) :=
      Function.Injective.nontrivial MvPowerSeries.C_injective
    have _ : IsDomain (MvPowerSeries (Fin n) Λ) := NoZeroDivisors.to_isDomain _
    let P : Ideal (MvPowerSeries (Fin n) Λ) := Ideal.span {MvPowerSeries.C ϖ}
    have _ : P.IsPrime := isPrime_span_C_mvPowerSeries hϖ n
    have _ : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
    IsDiscreteValuationRing (Localization.AtPrime P) ∧
      Irreducible (algebraMap (MvPowerSeries (Fin n) Λ) (Localization.AtPrime P)
        (MvPowerSeries.C ϖ)) := by
  classical
  intro _ _ P hP _
  let B := Localization.AtPrime P
  let ϖ_B : B := algebraMap (MvPowerSeries (Fin n) Λ) B (MvPowerSeries.C ϖ)
  have hmem_max : ϖ_B ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P B]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have hϖ_ne : ϖ_B ≠ 0 := by
    intro h0
    obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl B _).mp h0
    have hne : (MvPowerSeries.C ϖ : MvPowerSeries (Fin n) Λ) ≠ 0 := fun hc ↦ by
      have h1 := congrArg MvPowerSeries.constantCoeff hc
      simp only [MvPowerSeries.constantCoeff_C, map_zero] at h1
      exact hϖ.ne_zero h1
    have hs_zero : s = 0 := (mul_eq_zero.mp hs0).resolve_right hne
    exact hs (hs_zero ▸ Ideal.zero_mem P)
  have hϖ_nu : ¬ IsUnit ϖ_B := by
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]; exact hmem_max
  have hfac_ser : ∀ f : MvPowerSeries (Fin n) Λ, f ≠ 0 →
      ∃ (m : ℕ) (g : MvPowerSeries (Fin n) Λ), g ∉ P ∧ f = MvPowerSeries.C ϖ ^ m * g := by
    intro f hf
    have hΛ_fac : ∀ c : Λ, c ≠ 0 → ∃ (k : ℕ) (u : Λ), IsUnit u ∧ c = u * ϖ ^ k := fun c hc ↦ by
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
      exact ⟨k, u, u.isUnit, hu⟩
    have hex : ∃ k : ℕ, ∃ α : Fin n →₀ ℕ, ¬ (ϖ ^ (k + 1) ∣ MvPowerSeries.coeff α f) := by
      obtain ⟨α, hα⟩ : ∃ α : Fin n →₀ ℕ, MvPowerSeries.coeff α f ≠ 0 := by
        by_contra hall; push Not at hall
        exact hf (MvPowerSeries.ext fun α ↦ by rw [hall α, map_zero])
      obtain ⟨k, u, hu, hcu⟩ := hΛ_fac (MvPowerSeries.coeff α f) hα
      refine ⟨k, α, fun hdvd ↦ ?_⟩
      obtain ⟨q, hq⟩ := hdvd
      rw [hcu, pow_succ] at hq
      have hq' : ϖ ^ k * (u - ϖ * q) = 0 := by linear_combination hq
      have hunit : ϖ * q = u :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hq').resolve_left (pow_ne_zero k hϖ.ne_zero))).symm
      exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (hunit.symm ▸ hu))
    let m := Nat.find hex
    have hdvd_all : ∀ α : Fin n →₀ ℕ, ϖ ^ m ∣ MvPowerSeries.coeff α f := fun α ↦ by
      cases hm : m with
      | zero => simp
      | succ k =>
        by_contra hnd
        have hlt : k < Nat.find hex := by omega
        exact Nat.find_min hex hlt ⟨α, hnd⟩
    choose c hc using hdvd_all
    let g : MvPowerSeries (Fin n) Λ := c
    have hfg : f = MvPowerSeries.C ϖ ^ m * g := by
      ext α
      rw [← map_pow, MvPowerSeries.coeff_C_mul]
      exact hc α
    have hg_notP : g ∉ P := by
      obtain ⟨α₀, hα₀⟩ := Nat.find_spec hex
      intro hgP
      rw [Ideal.mem_span_singleton] at hgP
      obtain ⟨q, hq⟩ := hgP
      apply hα₀
      have hcoeff_g : MvPowerSeries.coeff α₀ g = ϖ * MvPowerSeries.coeff α₀ q := by
        rw [hq, MvPowerSeries.coeff_C_mul]
      have hcoeff_f : MvPowerSeries.coeff α₀ f = ϖ ^ m * MvPowerSeries.coeff α₀ g := by
        rw [hfg, ← map_pow, MvPowerSeries.coeff_C_mul]
      rw [hcoeff_f, hcoeff_g, pow_succ]
      exact ⟨MvPowerSeries.coeff α₀ q, by ring⟩
    exact ⟨m, g, hg_notP, hfg⟩
  refine isDiscreteValuationRing_and_irreducible_of_factor hϖ_ne hϖ_nu fun x hx ↦ ?_
  obtain ⟨⟨f, ⟨s, hs⟩⟩, hxs⟩ := IsLocalization.surj P.primeCompl x
  have hf0 : f ≠ 0 := by
    intro h0; apply hx
    rw [h0, map_zero] at hxs
    have hs_unit : IsUnit (algebraMap (MvPowerSeries (Fin n) Λ) B s) :=
      IsLocalization.map_units B (⟨s, hs⟩ : P.primeCompl)
    exact hs_unit.mul_left_eq_zero.mp hxs
  obtain ⟨m, g, hgP, rfl⟩ := hfac_ser f hf0
  obtain ⟨ug, hug⟩ := IsLocalization.map_units B (⟨g, hgP⟩ : P.primeCompl)
  obtain ⟨us, hus⟩ := IsLocalization.map_units B (⟨s, hs⟩ : P.primeCompl)
  refine ⟨m, (ug * us⁻¹ : Bˣ), Units.isUnit _, ?_⟩
  apply (Units.mul_left_inj us).mp
  have hmul : x * (us : B) =
      algebraMap (MvPowerSeries (Fin n) Λ) B (MvPowerSeries.C ϖ ^ m * g) := by
    simpa [hus] using hxs
  rw [hmul, map_mul, map_pow, ← hug]
  change ϖ_B ^ m * (ug : B) = ((ug : B) * (↑us⁻¹ : B)) * ϖ_B ^ m * (us : B)
  calc ϖ_B ^ m * (ug : B) = (ug : B) * ϖ_B ^ m * 1 := by ring
    _ = (ug : B) * ϖ_B ^ m * ((↑us⁻¹ : B) * (us : B)) := by rw [Units.inv_mul]
    _ = ((ug : B) * (↑us⁻¹ : B)) * ϖ_B ^ m * (us : B) := by ring

/-- For any commutative ring `R` and prime ideal `P = Ideal.span {p}`, the residue ring
`Localization.AtPrime P ⧸ Ideal.span {algebraMap R _ p}` is isomorphic to
`FractionRing (R ⧸ P)`. -/
noncomputable def quotientAtPrimeSpanEquivFractionRing
    {R : Type u} [CommRing R] (p : R)
    [hP : (Ideal.span ({p} : Set R)).IsPrime] :
    (Localization.AtPrime (Ideal.span ({p} : Set R)) ⧸
      Ideal.span {algebraMap R (Localization.AtPrime (Ideal.span ({p} : Set R))) p}) ≃+*
      FractionRing (R ⧸ Ideal.span ({p} : Set R)) := by
  let P : Ideal R := Ideal.span {p}
  let A := Localization.AtPrime P
  let pA : A := algebraMap R A p
  let Q := R ⧸ P
  let K := FractionRing Q
  have _ : IsDomain Q := Ideal.Quotient.isDomain P
  let toK_R : R →+* K := (algebraMap Q K).comp (Ideal.Quotient.mk P)
  have htoK_unit : ∀ s : P.primeCompl, IsUnit (toK_R s.1) := fun s ↦ by
    apply IsUnit.mk0
    intro h0
    have hq0 : Ideal.Quotient.mk P s.1 = 0 :=
      IsFractionRing.injective Q K (by simpa [toK_R] using h0)
    exact s.2 (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  let toK_A : A →+* K := IsLocalization.lift (M := P.primeCompl) htoK_unit
  have htoK_ker : Ideal.span {pA} ≤ RingHom.ker toK_A := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change toK_A (algebraMap R A p) = 0
    rw [IsLocalization.lift_eq]
    have hmk0 : Ideal.Quotient.mk P p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp [toK_R, hmk0]
  let fwd : A ⧸ Ideal.span {pA} →+* K := Ideal.Quotient.lift (Ideal.span {pA}) toK_A htoK_ker
  let toRes_R : R →+* A ⧸ Ideal.span {pA} :=
    (Ideal.Quotient.mk (Ideal.span {pA})).comp (algebraMap R A)
  have htoRes_ker : P ≤ RingHom.ker toRes_R := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let toRes_Q : Q →+* A ⧸ Ideal.span {pA} := Ideal.Quotient.lift P toRes_R htoRes_ker
  have htoRes_unit : ∀ y : nonZeroDivisors Q, IsUnit (toRes_Q y.1) := fun y ↦ by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y.1
    have hr_notP : r ∉ P := fun hrP ↦ by
      have : y.1 = 0 := by rw [← hr]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hrP
      exact nonZeroDivisors.ne_zero y.2 this
    have hu : IsUnit (algebraMap R A r) := IsLocalization.map_units A (⟨r, hr_notP⟩ : P.primeCompl)
    rw [← hr]
    exact hu.map (Ideal.Quotient.mk (Ideal.span {pA}))
  let bwd : K →+* A ⧸ Ideal.span {pA} :=
    IsLocalization.lift (M := nonZeroDivisors Q) htoRes_unit
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext (nonZeroDivisors Q)
    apply Ideal.Quotient.ringHom_ext
    ext r
    change fwd (bwd (algebraMap Q K (Ideal.Quotient.mk P r))) =
      algebraMap Q K (Ideal.Quotient.mk P r)
    rw [IsLocalization.lift_eq]
    change fwd (Ideal.Quotient.mk (Ideal.span {pA}) (algebraMap R A r)) = _
    change toK_A (algebraMap R A r) = _
    exact IsLocalization.lift_eq htoK_unit r
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext P.primeCompl
    ext r
    change bwd (fwd (Ideal.Quotient.mk (Ideal.span {pA}) (algebraMap R A r))) =
      Ideal.Quotient.mk (Ideal.span {pA}) (algebraMap R A r)
    change bwd (toK_A (algebraMap R A r)) = _
    rw [IsLocalization.lift_eq]
    change bwd (algebraMap Q K (Ideal.Quotient.mk P r)) = _
    rw [IsLocalization.lift_eq]
    rfl

end

end DVRHelpers

section PowerSeriesSeparability

/-- Coordinatewise `p`-th power coefficient formula in `MvPowerSeries (Fin n) k` of characteristic
`p`: `(g ^ p).coeff α = (g.coeff (α / p)) ^ p` if `p ∣ α i` for all `i`, and `0` otherwise. -/
private lemma coeff_pow_char_mvPowerSeries
    {k : Type*} [CommRing k] {p : ℕ} (hp : p.Prime) [CharP k p] {n : ℕ}
    (g : MvPowerSeries (Fin n) k) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (g ^ p) =
      if ∀ i : Fin n, p ∣ α i then
        (MvPowerSeries.coeff (α.mapRange (· / p) (by simp)) g) ^ p
      else 0 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP (MvPowerSeries (Fin n) k) p :=
    charP_of_injective_algebraMap MvPowerSeries.C_injective p
  let M : ℕ := α.sum (fun _ c ↦ c) + 1
  let toFinsupp : (Fin n → Fin M) → (Fin n →₀ ℕ) := fun f ↦
    Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1)
  let box : Finset (Fin n →₀ ℕ) := Finset.univ.image toFinsupp
  have hmem_box : ∀ β : Fin n →₀ ℕ, (∀ i : Fin n, β i ≤ α i) → β ∈ box := fun β hβ ↦ by
    have hlt : ∀ i : Fin n, β i < M := fun i ↦ by
      have hbi : β i ≤ α i := hβ i
      have hle : α i ≤ α.sum (fun _ c ↦ c) := by
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      omega
    refine Finset.mem_image.mpr ⟨fun i ↦ ⟨β i, hlt i⟩, Finset.mem_univ _, ?_⟩
    ext i; simp [toFinsupp]
  let P : MvPolynomial (Fin n) k := ∑ m ∈ box, MvPolynomial.monomial m (MvPowerSeries.coeff m g)
  let h : MvPowerSeries (Fin n) k := g - (P : MvPowerSeries (Fin n) k)
  have hh_zero : ∀ β : Fin n →₀ ℕ, (∀ i : Fin n, β i ≤ α i) → MvPowerSeries.coeff β h = 0 := by
    intro β hβ
    have hPβ : MvPowerSeries.coeff β (P : MvPowerSeries (Fin n) k) = MvPowerSeries.coeff β g := by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single β]
      · simp
      · intro m _ hm; simp [MvPolynomial.coeff_monomial, hm]
      · intro hnot; exact absurd (hmem_box β hβ) hnot
    simp [h, hPβ]
  have hh_pow_zero : MvPowerSeries.coeff α (h ^ p) = 0 := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    rw [hp1, pow_succ', MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab_eq : ab.1 + ab.2 = α := Finset.mem_antidiagonal.mp hab
    have hle : ∀ i : Fin n, ab.1 i ≤ α i := fun i ↦ by
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hab_eq
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      omega
    rw [hh_zero ab.1 hle, zero_mul]
  have hg_split : g = (P : MvPowerSeries (Fin n) k) + h := by simp [h]
  conv_lhs => rw [hg_split]
  rw [add_pow_char, map_add, hh_pow_zero, add_zero]
  have hP_pow : ((P : MvPowerSeries (Fin n) k) ^ p) =
      ((P ^ p : MvPolynomial (Fin n) k) : MvPowerSeries (Fin n) k) :=
    (map_pow (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin n) (R := k)) P p).symm
  rw [hP_pow, MvPolynomial.coeff_coe]
  have _ : CharP (MvPolynomial (Fin n) k) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k) p
  have hP_exp : P ^ p =
      ∑ m ∈ box, MvPolynomial.monomial (p • m) ((MvPowerSeries.coeff m g) ^ p) := by
    dsimp [P]
    have hfr := map_sum (frobenius (MvPolynomial (Fin n) k) p)
      (fun m ↦ MvPolynomial.monomial m (MvPowerSeries.coeff m g)) box
    simp only [frobenius_def] at hfr
    rw [hfr]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.monomial_pow]
  rw [hP_exp, MvPolynomial.coeff_sum]
  split_ifs with hdvd
  · let q : Fin n →₀ ℕ := α.mapRange (· / p) (by simp)
    have hqp : p • q = α := by
      ext i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, q, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdvd i)
    have hq_box : q ∈ box := hmem_box q fun i ↦ by
      simp only [q, Finsupp.mapRange_apply]
      exact Nat.div_le_self (α i) p
    rw [Finset.sum_eq_single q]
    · rw [hqp, MvPolynomial.coeff_monomial]; simp [q]
    · intro m _ hmq
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro hpm
      exfalso; apply hmq
      ext i
      have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) (hpm.trans hqp.symm)
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact Nat.eq_of_mul_eq_mul_left hp.pos hi
    · intro hnot; exact absurd hq_box hnot
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro hpm
    exfalso; apply hdvd
    intro i
    have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hpm
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
    exact ⟨m i, hi.symm⟩

/-- Over any finite field `k`, the fraction-field extension
`FractionRing (MvPolynomial (Fin n) k) → FractionRing (MvPowerSeries (Fin n) k)` has separable
minimal relations. -/
public theorem hasSeparableMinimalRelations_mvPowerSeries
    {k : Type u} [Field k] [Finite k] (n : ℕ) :
    let R := MvPolynomial (Fin n) k
    let S := MvPowerSeries (Fin n) k
    have _ : Nontrivial S := Function.Injective.nontrivial MvPowerSeries.C_injective
    have _ : IsDomain S := NoZeroDivisors.to_isDomain S
    let φ : R →+* S := MvPolynomial.coeToMvPowerSeries.ringHom
    have hφ_inj : Function.Injective φ := fun p q h ↦
      MvPolynomial.ext p q fun α ↦ by
        have h1 : MvPowerSeries.coeff α (p : MvPowerSeries (Fin n) k) =
            MvPowerSeries.coeff α (q : MvPowerSeries (Fin n) k) :=
          congrArg (MvPowerSeries.coeff α) h
        simpa [MvPolynomial.coeff_coe] using h1
    @HasSeparableMinimalRelations (FractionRing R) (FractionRing S) _ _
      (RingHom.toAlgebra
        (IsFractionRing.map (K := FractionRing R) (L := FractionRing S) hφ_inj)) := by
  classical
  intro R S _ _ φ hφ_inj
  let _ : Algebra (FractionRing R) (FractionRing S) :=
    RingHom.toAlgebra (IsFractionRing.map (K := FractionRing R) (L := FractionRing S) hφ_inj)
  obtain ⟨p, hchar_k⟩ := CharP.exists k
  have hp_ne : p ≠ 0 := CharP.char_ne_zero_of_finite k p
  have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp_ne
  let K := FractionRing R
  let Ω := FractionRing S
  have _ : CharP R p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k) p
  have _ : CharP S p := charP_of_injective_algebraMap MvPowerSeries.C_injective p
  have _ : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective R K) p
  have _ : CharP Ω p := charP_of_injective_algebraMap (IsFractionRing.injective S Ω) p
  have _ : Fact p.Prime := ⟨hp⟩
  have hfrob_surj : Function.Surjective (frobenius k p) :=
    Finite.surjective_of_injective (frobenius_inj k p)
  let remFinsupp : (Fin n → Fin p) → (Fin n →₀ ℕ) := fun r ↦
    Finsupp.equivFunOnFinite.symm (fun i ↦ (r i).1)
  have hpoly_decomp : ∀ a : R, ∃ b : (Fin n → Fin p) → R,
      a = ∑ r : Fin n → Fin p, MvPolynomial.monomial (remFinsupp r) 1 * (b r) ^ p := by
    intro a
    have hroot : ∀ α : Fin n →₀ ℕ, ∃ c : k, c ^ p = a.coeff α := fun α ↦ hfrob_surj (a.coeff α)
    choose rt hrt using hroot
    let b : (Fin n → Fin p) → R := fun r ↦
      ∑ α ∈ a.support.filter (fun α ↦ (fun i ↦ ⟨α i % p, Nat.mod_lt _ hp.pos⟩) = r),
        MvPolynomial.monomial (α.mapRange (· / p) (by simp)) (rt α)
    refine ⟨b, ?_⟩
    have hb_pow : ∀ r : Fin n → Fin p,
        MvPolynomial.monomial (remFinsupp r) 1 * (b r) ^ p =
          ∑ α ∈ a.support.filter (fun α ↦ (fun i ↦ ⟨α i % p, Nat.mod_lt _ hp.pos⟩) = r),
            MvPolynomial.monomial α (a.coeff α) := by
      intro r
      dsimp [b]
      have hfr : (∑ α ∈ a.support.filter (fun α ↦
            (fun i : Fin n ↦ (⟨α i % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) = r),
            MvPolynomial.monomial (α.mapRange (· / p) (by simp)) (rt α)) ^ p =
          ∑ α ∈ a.support.filter (fun α ↦
            (fun i : Fin n ↦ (⟨α i % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) = r),
            (MvPolynomial.monomial (α.mapRange (· / p) (by simp)) (rt α)) ^ p :=
        map_sum (frobenius R p) _ _
      rw [hfr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, one_mul, hrt α]
      refine congrArg (fun γ ↦ MvPolynomial.monomial γ (a.coeff α)) ?_
      have hr : (fun i : Fin n ↦ (⟨α i % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) = r :=
        (Finset.mem_filter.mp hα).2
      ext i
      have hri : (r i).1 = α i % p := congrArg (fun f : Fin n → Fin p ↦ (f i).1) hr.symm
      change (r i).1 + p * (α i / p) = α i
      rw [hri]
      have := Nat.div_add_mod (α i) p
      omega
    simp_rw [hb_pow]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun α : Fin n →₀ ℕ ↦
      (fun i : Fin n ↦ (⟨α i % p, Nat.mod_lt _ hp.pos⟩ : Fin p)))
      (fun _ _ ↦ Finset.mem_univ _)]
    exact a.as_sum
  refine hasSeparableMinimalRelations_of_linearIndepOn_pow K Ω p hp fun s hs ↦ ?_
  rw [linearIndepOn_iff] at hs ⊢
  intro l hl hsum
  ext x
  by_cases hxs : x ∈ s
  · let coeffS : Finset K := s.image (fun y ↦ l y)
    obtain ⟨⟨d₁, hd₁⟩, hmult₁⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) coeffS
    obtain ⟨⟨d₂, hd₂⟩, hmult₂⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors S) s
    have hd₁0 : d₁ ≠ 0 := nonZeroDivisors.ne_zero hd₁
    have hd₂0 : d₂ ≠ 0 := nonZeroDivisors.ne_zero hd₂
    have ha_ex : ∀ y : s, ∃ a : R, algebraMap R K a = algebraMap R K d₁ * l y.1 := fun y ↦ by
      obtain ⟨a, ha⟩ := hmult₁ (l y.1) (Finset.mem_image_of_mem _ y.2)
      exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
    have hf_ex : ∀ y : s, ∃ f : S, algebraMap S Ω f = algebraMap S Ω d₂ * y.1 := fun y ↦ by
      obtain ⟨f, hf⟩ := hmult₂ y.1 y.2
      exact ⟨f, by simpa [Algebra.smul_def] using hf⟩
    choose a ha using ha_ex
    choose f hf using hf_ex
    have hcomm : ∀ r : R, algebraMap K Ω (algebraMap R K r) = algebraMap S Ω (φ r) := fun r ↦
      IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ_inj) r
    have hsum_S : ∑ y ∈ s.attach, φ (a y) * (f y) ^ p = 0 := by
      apply IsFractionRing.injective S Ω
      rw [map_zero, map_sum]
      have hterm : ∀ y : s,
          algebraMap S Ω (φ (a y) * (f y) ^ p) =
            algebraMap S Ω (φ d₁ * d₂ ^ p) * (l y.1 • (y.1 ^ p)) := fun y ↦ by
        rw [map_mul, map_pow, ← hcomm, ha y, hf y, map_mul, map_mul, map_pow,
          Algebra.smul_def, mul_pow, hcomm d₁]
        ring
      have hsum_eq : ∑ y ∈ s.attach, algebraMap S Ω (φ (a y) * (f y) ^ p) =
          algebraMap S Ω (φ d₁ * d₂ ^ p) * ∑ y ∈ s.attach, l y.1 • (y.1 ^ p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ hterm y
      rw [hsum_eq]
      have hl_zero : ∑ y ∈ s.attach, l y.1 • (y.1 ^ p) = 0 := by
        have hl_sub : l.support ⊆ s := fun z hz ↦ hl hz
        have h1 : ∑ y ∈ s, l y • (y ^ p) = 0 := by
          rw [← Finsupp.sum_of_support_subset l hl_sub (fun z c ↦ c • (z ^ p))
            (fun _ _ ↦ zero_smul _ _)]
          simpa [Finsupp.linearCombination_apply] using hsum
        rw [← h1]
        exact Finset.sum_attach s (fun y ↦ l y • y ^ p)
      rw [hl_zero, mul_zero]
    choose b hb using fun y : s ↦ hpoly_decomp (a y)
    let g : (Fin n → Fin p) → S := fun r ↦ ∑ y ∈ s.attach, φ (b y r) * f y
    have hg_sum : ∑ r : Fin n → Fin p,
        φ (MvPolynomial.monomial (remFinsupp r) 1) * (g r) ^ p = 0 := by
      have h1 : ∑ r : Fin n → Fin p, φ (MvPolynomial.monomial (remFinsupp r) 1) * (g r) ^ p =
          ∑ y ∈ s.attach, φ (a y) * (f y) ^ p := by
        calc ∑ r : Fin n → Fin p, φ (MvPolynomial.monomial (remFinsupp r) 1) * (g r) ^ p
            = ∑ r : Fin n → Fin p, ∑ y ∈ s.attach,
                φ (MvPolynomial.monomial (remFinsupp r) 1 * (b y r) ^ p) * (f y) ^ p := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp [g]
              have hfr := map_sum (frobenius S p) (fun y : s ↦ φ (b y r) * f y) s.attach
              simp only [frobenius_def] at hfr
              rw [hfr, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [mul_pow, map_mul, map_pow]; ring
          _ = ∑ y ∈ s.attach, ∑ r : Fin n → Fin p,
                φ (MvPolynomial.monomial (remFinsupp r) 1 * (b y r) ^ p) * (f y) ^ p :=
              Finset.sum_comm
          _ = ∑ y ∈ s.attach, φ (a y) * (f y) ^ p := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [← Finset.sum_mul, ← map_sum, ← hb y]
      rw [h1, hsum_S]
    have hg_zero : ∀ r : Fin n → Fin p, g r = 0 := by
      intro r
      ext β
      rw [map_zero]
      let α : Fin n →₀ ℕ := p • β + remFinsupp r
      have hα0 := congrArg (MvPowerSeries.coeff α) hg_sum
      rw [map_zero, map_sum] at hα0
      have hterm_r : ∀ r' : Fin n → Fin p,
          MvPowerSeries.coeff α (φ (MvPolynomial.monomial (remFinsupp r') 1) * (g r') ^ p) =
            if r' = r then (MvPowerSeries.coeff β (g r)) ^ p else 0 := by
        intro r'
        have hmon : φ (MvPolynomial.monomial (remFinsupp r') 1) =
            MvPowerSeries.monomial (remFinsupp r') 1 := by
          ext γ
          change MvPowerSeries.coeff γ ((MvPolynomial.monomial (remFinsupp r') (1 : k) : R) : S) = _
          rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial]
          by_cases h : remFinsupp r' = γ
          · subst h; simp
          · have h' : γ ≠ remFinsupp r' := Ne.symm h
            simp [h, h']
        rw [hmon, mul_comm, MvPowerSeries.coeff_mul_monomial]
        split_ifs with hle hr'eq hr'eq
        · subst hr'eq
          have hsub : α - remFinsupp r' = p • β := by ext i; simp [α]
          rw [hsub, mul_one, coeff_pow_char_mvPowerSeries hp]
          have hdvd : ∀ i : Fin n, p ∣ (p • β) i := fun i ↦ ⟨β i, rfl⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
          refine congrArg (fun γ ↦ (MvPowerSeries.coeff γ (g r')) ^ p) ?_
          ext i
          change (p * β i) / p = β i
          exact Nat.mul_div_cancel_left (β i) hp.pos
        · rw [mul_one, coeff_pow_char_mvPowerSeries hp]
          refine ite_eq_right_iff.mpr fun hdvd ↦ ?_
          exfalso; apply hr'eq
          ext i
          have hsubi : (α - remFinsupp r') i = p * β i + (r i).1 - (r' i).1 := by
            simp [α, remFinsupp]
          have hdi : p ∣ p * β i + (r i).1 - (r' i).1 := hsubi ▸ hdvd i
          have hlei : (r' i).1 ≤ p * β i + (r i).1 := by
            simpa [α, remFinsupp] using hle i
          obtain ⟨q, hq⟩ := hdi
          have hmod : (p * β i + (r i).1) % p = (r' i).1 % p := by
            have h1 : p * β i + (r i).1 = p * q + (r' i).1 := by omega
            rw [h1, Nat.mul_add_mod]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r i).2, Nat.mod_eq_of_lt (r' i).2] at hmod
          exact hmod.symm
        · subst hr'eq
          exfalso; apply hle
          intro i; simp [α]
        · rfl
      simp_rw [hterm_r] at hα0
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hα0
      exact eq_zero_of_pow_eq_zero hα0
    have hb_zero : ∀ (r : Fin n → Fin p) (y : s), b y r = 0 := by
      intro r
      let l_r : Ω →₀ K :=
        Finsupp.onFinset s (fun z ↦ if hz : z ∈ s then algebraMap R K (b ⟨z, hz⟩ r) else 0)
          (fun z hz ↦ by
            by_contra hnot
            exact hz (dite_eq_right_iff.mpr fun h ↦ absurd h hnot))
      have hl_r_sub : l_r.support ⊆ s := fun z hz ↦ by
        have hne : l_r z ≠ 0 := Finsupp.mem_support_iff.mp hz
        by_contra hnot
        exact hne (by simp [l_r, hnot])
      have hl_r_supp : l_r ∈ Finsupp.supported K K (s : Set Ω) := fun z hz ↦ hl_r_sub hz
      have hl_r_sum : Finsupp.linearCombination K _root_.id l_r = 0 := by
        have hmul : algebraMap S Ω d₂ * Finsupp.linearCombination K _root_.id l_r = 0 := by
          rw [Finsupp.linearCombination_apply,
            Finsupp.sum_of_support_subset l_r hl_r_sub (fun z c ↦ c • _root_.id z)
              (fun _ _ ↦ zero_smul _ _), Finset.mul_sum]
          have h1 : ∑ z ∈ s, algebraMap S Ω d₂ * (l_r z • z) = algebraMap S Ω (g r) := by
            rw [← Finset.sum_attach s (fun z ↦ algebraMap S Ω d₂ * (l_r z • z)), map_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hly : l_r y.1 = algebraMap R K (b y r) := by simp [l_r, y.2]
            rw [hly, Algebra.smul_def, hcomm, map_mul, hf y]
            ring
          exact h1.trans (by rw [hg_zero r, map_zero])
        have hd₂_ne : algebraMap S Ω d₂ ≠ 0 := fun h0 ↦
          hd₂0 (IsFractionRing.injective S Ω (by simpa using h0))
        exact (mul_eq_zero.mp hmul).resolve_left hd₂_ne
      have hl_r0 : l_r = 0 := hs l_r hl_r_supp hl_r_sum
      intro y
      have h0 : l_r y.1 = 0 := by rw [hl_r0]; rfl
      rw [show l_r y.1 = algebraMap R K (b y r) by simp [l_r, y.2]] at h0
      exact IsFractionRing.injective R K (by simpa using h0)
    have ha_x : a ⟨x, hxs⟩ = 0 := by
      rw [hb ⟨x, hxs⟩]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hb_zero r ⟨x, hxs⟩, zero_pow hp.ne_zero, mul_zero]
    have hmul0 : algebraMap R K d₁ * l x = 0 := by
      rw [← ha ⟨x, hxs⟩, ha_x, map_zero]
    have hd₁_ne : algebraMap R K d₁ ≠ 0 := fun h0 ↦
      hd₁0 (IsFractionRing.injective R K (by simpa using h0))
    exact (mul_eq_zero.mp hmul0).resolve_left hd₁_ne
  · exact Finsupp.notMem_support_iff.mp fun hxsupp ↦ hxs (hl hxsupp)

end PowerSeriesSeparability

end TauCeti.AlgebraicGeometry
