module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing

import PaperLib.NumberTheory.ArithmeticInterpretability.RobinsonTrace
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.Nonsquare
import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription
import TauCeti.Topology.Algebra.GroupWithZero.Squares

/-!
# Proof of Julia Robinson's Definability of Rings of Algebraic Integers in Number Fields

This module proves `FirstOrder.Ring.injectiveEmptyInterpretable_ringOfIntegers_in_numberField`:
for every algebraic number field `K : Type`, its ring of algebraic integers
`NumberField.RingOfIntegers K` is injectively $\emptyset$-interpretable in `K` in
`FirstOrder.Language.ring`.

Building atop the quadratic-form characterization of `IsTP` and `QuatTrace` proved in
`PaperLib.NumberTheory.ArithmeticInterpretability.RobinsonTrace`, this module proves:
1. **Soundness**: with `d = [K : ℚ]`, `M = 2^(2d+2)`, and `r = 2d^2 + 2d + 1`, every `x ∈ K`
   satisfying `∀ a b, IsTP a → b ≠ 0 → QuatDiff a b (M * x^r)` lies in `integralClosure ℤ K`.
2. **Completeness**: every `x ∈ integralClosure ℤ K` satisfies this predicate, proved via
   residue-field pigeonhole at odd finite places, exact odd-valuation shifts at dyadic places,
   and Artin–Whaples weak approximation.
3. **First-order encoding**: translating the predicate into a parameter-free formula of
   `FirstOrder.Language.ring` yields a 1-dimensional injective $\emptyset$-interpretation of
   `NumberField.RingOfIntegers K` in `K`.

## Main declarations

- `FirstOrder.Ring.injectiveEmptyInterpretable_ringOfIntegers_in_numberField`:
  injective $\emptyset$-interpretability of `NumberField.RingOfIntegers K` in `K`.
-/

namespace FirstOrder.Ring

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  TauCeti
open scoped WithZero Topology ValuativeRel

section Soundness

/-- The dyadic exponent `e_v = v_K(2)` at any finite place `v` of a number field `K`. -/
private noncomputable def dyadicExp {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let h2 : ((2 : ℕ) : v.adicCompletion K) ≠ 0 := by
    have : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    exact Nat.cast_ne_zero.mpr (by decide)
  natCastValuation (v.adicCompletion K) 2 h2

/-- Relation between `Valued.v (2 : v.adicCompletion K)` and `dyadicExp v`. -/
private lemma valued_two_eq_exp_neg_dyadicExp {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (2 : v.adicCompletion K) = WithZero.exp (-(dyadicExp v : ℤ)) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have h2 : ((2 : ℕ) : v.adicCompletion K) ≠ 0 := by
    have : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    exact Nat.cast_ne_zero.mpr (by decide)
  have hnorm := normalizedValuationWithZero_adicCompletion v (2 : v.adicCompletion K)
  have hnat := normalizedValuationWithZero_natCast (v.adicCompletion K) 2 h2
  rw [Nat.cast_ofNat] at hnat
  rw [hnat] at hnorm
  have hinv := congrArg Inv.inv hnorm
  simp only [inv_inv, ← WithZero.exp_neg] at hinv
  exact hinv.symm

/-- Relation between `v.valuation K 2` and `dyadicExp v`. -/
private lemma valuation_two_eq_exp_neg_dyadicExp {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K 2 = WithZero.exp (-(dyadicExp v : ℤ)) := by
  have h := valued_two_eq_exp_neg_dyadicExp v
  rw [← map_ofNat (algebraMap K (v.adicCompletion K)) 2, algebraMap_adicCompletion,
    Function.comp_apply, v.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply] at h
  exact h

/-- The dyadic valuation `e_v = v(2)` is bounded above by the degree `d = [K : ℚ]`. -/
private lemma dyadicExp_le_finrank {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    dyadicExp v ≤ Module.finrank ℚ K := by
  set e : ℕ := dyadicExp v
  have hv2 : v.intValuation (2 : 𝓞 K) ≤ WithZero.exp (-(e : ℤ)) := by
    have h1 := valuation_two_eq_exp_neg_dyadicExp v
    rw [← map_ofNat (algebraMap (𝓞 K) K) 2, HeightOneSpectrum.valuation_of_algebraMap] at h1
    exact h1.le
  have hmem : (2 : 𝓞 K) ∈ v.asIdeal ^ e :=
    (v.intValuation_le_pow_iff_mem (2 : 𝓞 K) e).mp hv2
  have hle : Ideal.span {(2 : 𝓞 K)} ≤ v.asIdeal ^ e :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hdvd : Ideal.absNorm (v.asIdeal ^ e) ∣ Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_pow, Ideal.absNorm_span_singleton] at hdvd
  have hnorm2 : (Algebra.norm ℤ (2 : 𝓞 K)).natAbs = 2 ^ Module.finrank ℚ K := by
    rw [show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank K, Int.natAbs_pow]
    norm_num
  rw [hnorm2] at hdvd
  have hle_pow : Ideal.absNorm v.asIdeal ^ e ≤ 2 ^ Module.finrank ℚ K :=
    Nat.le_of_dvd (by positivity) hdvd
  have h2le : 2 ≤ Ideal.absNorm v.asIdeal := by
    have hpos : 0 < Ideal.absNorm v.asIdeal :=
      Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff v.asIdeal).mpr
        (Ring.HasFiniteQuotients.finiteQuotient v.ne_bot))
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [ne_eq, Ideal.absNorm_eq_one_iff]
      exact v.isPrime.ne_top
    omega
  have h2pow : 2 ^ e ≤ 2 ^ Module.finrank ℚ K :=
    (Nat.pow_le_pow_left h2le e).trans hle_pow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow

/-- Every solution `t` of `QuatTrace a b t` is `v`-adically integral at every place `v` where
`(a, b)_v = -1` (including dyadic places). -/
private lemma valuation_le_one_of_quatTrace {K : Type} [Field K] [NumberField K]
    {a b t : K} (ha : IsTP a) (hb : b ≠ 0) (ht : QuatTrace a b t)
    {v : HeightOneSpectrum (𝓞 K)}
    (hv : hilbertSymbol (v.unitAtFinitePlace (Units.mk0 a ha.ne_zero))
      (v.unitAtFinitePlace (Units.mk0 b hb)) = -1) :
    v.valuation K t ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgt
    exact not_lt_of_ge zero_le hgt
  have hne2 : t ≠ 2 := by
    rintro rfl
    have h2le : v.valuation K 2 ≤ 1 := by
      rw [← map_ofNat (algebraMap (𝓞 K) K) 2]
      exact v.valuation_le_one 2
    exact not_lt_of_ge h2le hgt
  have hne_neg2 : t ≠ -2 := by
    rintro rfl
    have h2le : v.valuation K (-2) ≤ 1 := by
      rw [Valuation.map_neg, ← map_ofNat (algebraMap (𝓞 K) K) 2]
      exact v.valuation_le_one 2
    exact not_lt_of_ge h2le hgt
  have hnsq : ¬ IsSquare (algebraMap K (v.adicCompletion K) (t ^ 2 - 4)) := by
    rcases (quatTrace_iff_forall_hilbertSymbol ha hb t).mp ht v hv with h1 | h2 | h3
    · exact absurd h1 hne2
    · exact absurd h2 hne_neg2
    · exact h3
  -- Show `1 - 4 / t² = 1 + 4 * (-1 / t²)` is a square in `K_v` via Hensel.
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let tv : v.adicCompletion K := algebraMap K (v.adicCompletion K) t
  have htv0 : tv ≠ 0 := (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr ht0
  have hvtv_gt : 1 < Valued.v tv := by
    simpa [tv, algebraMap_adicCompletion, v.valuedAdicCompletion_eq_valuation'] using hgt
  have hm_lt : Valued.v (-(tv ^ 2)⁻¹) < 1 := by
    rw [Valuation.map_neg, map_inv₀, map_pow]
    have h1lt : (1 : ℤᵐ⁰) < Valued.v tv ^ 2 := by
      rw [pow_two]
      calc
        (1 : ℤᵐ⁰) < Valued.v tv := hvtv_gt
        _ = 1 * Valued.v tv := (one_mul _).symm
        _ ≤ Valued.v tv * Valued.v tv := by gcongr
    exact (inv_lt_one_iff₀).mpr (Or.inr h1lt)
  have hm_mem : -(tv ^ 2)⁻¹ ∈ 𝒪[v.adicCompletion K] := by
    rw [integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
      mem_adicCompletionIntegers]
    exact hm_lt.le
  let m : 𝒪[v.adicCompletion K] := ⟨-(tv ^ 2)⁻¹, hm_mem⟩
  have hequiv := ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
  have hm_res : IsLocalRing.residue 𝒪[v.adicCompletion K] m = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
    exact (hequiv.lt_one_iff_lt_one.mpr hm_lt).ne
  have hv4_le : Valued.v (4 : v.adicCompletion K) ≤ 1 := by
    rw [show (4 : v.adicCompletion K) = 2 * 2 by norm_num, map_mul,
      valued_two_eq_exp_neg_dyadicExp v, ← WithZero.exp_add]
    rw [← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by omega)
  have h4m_lt : Valued.v (4 * (m : v.adicCompletion K)) < 1 := by
    rw [map_mul]
    calc
      Valued.v (4 : v.adicCompletion K) * Valued.v (m : v.adicCompletion K)
          ≤ 1 * Valued.v (m : v.adicCompletion K) := by gcongr
      _ = Valued.v (m : v.adicCompletion K) := one_mul _
      _ < 1 := hm_lt
  have hu_val : Valued.v (1 + 4 * (m : v.adicCompletion K)) = 1 :=
    Valued.v.map_one_add_of_lt h4m_lt
  have hu0 : 1 + 4 * (m : v.adicCompletion K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu_val
    exact zero_ne_one hu_val
  let u : (v.adicCompletion K)ˣ := Units.mk0 (1 + 4 * (m : v.adicCompletion K)) hu0
  have hu_sq : IsSquare u :=
    isSquare_of_eq_one_add_four_mul rfl (hequiv.eq_one_iff_eq_one.mpr hu_val)
      ⟨0, by simp [hm_res]⟩
  obtain ⟨r, hr⟩ := Units.isSquare_coe_iff.mpr hu_sq
  apply hnsq
  refine ⟨tv * r, ?_⟩
  have hr' : r * r = 1 + 4 * (-(tv ^ 2)⁻¹) := hr.symm
  rw [map_sub, map_pow, map_ofNat]
  change tv ^ 2 - 4 = tv * r * (tv * r)
  calc
    tv ^ 2 - 4 = tv ^ 2 * (1 + 4 * (-(tv ^ 2)⁻¹)) := by field_simp [htv0]; ring
    _ = tv ^ 2 * (r * r) := by rw [← hr']
    _ = tv * r * (tv * r) := by ring

/-- Every element `z` satisfying `QuatDiff a b z` is `v`-adically integral at every `v` where
`(a, b)_v = -1`. -/
private lemma valuation_le_one_of_quatDiff {K : Type} [Field K] [NumberField K]
    {a b z : K} (ha : IsTP a) (hb : b ≠ 0) (hz : QuatDiff a b z)
    {v : HeightOneSpectrum (𝓞 K)}
    (hv : hilbertSymbol (v.unitAtFinitePlace (Units.mk0 a ha.ne_zero))
      (v.unitAtFinitePlace (Units.mk0 b hb)) = -1) :
    v.valuation K z ≤ 1 := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hsub⟩ := (quatDiff_iff a b z).mp hz
  have h1 := valuation_le_one_of_quatTrace ha hb ht₁ hv
  have h2 := valuation_le_one_of_quatTrace ha hb ht₂ hv
  have hz_eq : z = t₁ - t₂ := eq_sub_of_add_eq hsub
  rw [hz_eq]
  exact (Valuation.map_sub _ t₁ t₂).trans (max_le h1 h2)

/-- Every number field has at least two distinct finite places. -/
private lemma exists_ne_heightOneSpectrum {K : Type} [Field K] [NumberField K]
    (v₁ : HeightOneSpectrum (𝓞 K)) : ∃ v₂ : HeightOneSpectrum (𝓞 K), v₂ ≠ v₁ := by
  have exists_above (p : ℕ) (hp : 1 < p) :
      ∃ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal := by
    have htop : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
      intro h
      have h1 := congrArg Ideal.absNorm h
      rw [Ideal.absNorm_top, Ideal.absNorm_span_singleton,
        show (p : 𝓞 K) = algebraMap ℤ (𝓞 K) p by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank K, Int.natAbs_pow, Int.natAbs_natCast] at h1
      have hdpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hgt : 1 < p ^ Module.finrank ℚ K := one_lt_pow₀ hp hdpos.ne'
      omega
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) htop
    have hm_ne_bot : m ≠ ⊥ := by
      intro hbot
      have hp0 : (p : 𝓞 K) = 0 := by
        have hmem : (p : 𝓞 K) ∈ m := hle (Ideal.subset_span (Set.mem_singleton _))
        rwa [hbot, Ideal.mem_bot] at hmem
      have hp0' : (p : ℕ) = 0 := Nat.cast_eq_zero.mp hp0
      omega
    exact ⟨⟨m, hm.isPrime, hm_ne_bot⟩, hle (Ideal.subset_span (Set.mem_singleton _))⟩
  by_cases h2 : (2 : 𝓞 K) ∈ v₁.asIdeal
  · obtain ⟨v₂, hv₂⟩ := exists_above 3 (by decide)
    refine ⟨v₂, ?_⟩
    rintro rfl
    have h1 : (1 : 𝓞 K) ∈ v₂.asIdeal := by
      have hsub := v₂.asIdeal.sub_mem hv₂ h2
      simpa [show (3 : 𝓞 K) - 2 = 1 by norm_num] using hsub
    exact v₂.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  · obtain ⟨v₂, hv₂⟩ := exists_above 2 (by decide)
    exact ⟨v₂, fun h ↦ h2 (h ▸ hv₂)⟩

/-- Uniform dyadic-clearing multiplier `M(d) = 2^(2d + 2)`. -/
private def robinsonM (d : ℕ) : ℕ := 2 ^ (2 * d + 2)

/-- Uniform exponent `r(d) = 2d² + 2d + 1`. -/
private def robinsonR (d : ℕ) : ℕ := 2 * d ^ 2 + 2 * d + 1

/-- Semantic Robinson–Poonen predicate defining `integralClosure ℤ K` inside `K`. -/
private def RobinsonPred (K : Type) [Field K] [NumberField K] (x : K) : Prop :=
  ∀ a b : K, IsTP a → b ≠ 0 →
    QuatDiff a b ((robinsonM (Module.finrank ℚ K) : K) * x ^ robinsonR (Module.finrank ℚ K))

/-- **Soundness**: every `x ∈ K` satisfying `RobinsonPred K x` lies in `integralClosure ℤ K`. -/
private lemma mem_ringOfIntegers_of_robinsonPred {K : Type} [Field K] [NumberField K]
    (x : K) (hx : RobinsonPred K x) : x ∈ integralClosure ℤ K := by
  classical
  have hall : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ 1 := by
    intro v₁
    by_contra hgt
    push Not at hgt
    obtain ⟨v₂, hv₂⟩ := exists_ne_heightOneSpectrum v₁
    let S : Finset (HeightOneSpectrum (𝓞 K)) := {v₁, v₂}
    have hScard : Even (S.card + (∅ : Finset {w : InfinitePlace K // w.IsReal}).card) := by
      have : S.card = 2 := Finset.card_pair hv₂.symm
      rw [this, Finset.card_empty, add_zero]
      exact even_two
    obtain ⟨a, haS, -, haPos⟩ :=
      NumberField.QuadraticForm.exists_fieldUnit_not_isSquare_at_places S ∅
    obtain ⟨b, hbFin, -⟩ := NumberField.QuadraticForm.exists_hilbertSymbol_eq_ite a S ∅
      (fun v hv ↦ (haS v hv).2) (fun _ hw ↦ absurd hw (Finset.notMem_empty _)) hScard
    have haTP : IsTP (a : K) :=
      (isTP_iff_forall_realPlace_pos (a : K)).mpr
        ⟨a.ne_zero, fun w ↦ haPos w (Finset.notMem_empty w)⟩
    have hsym : hilbertSymbol (v₁.unitAtFinitePlace (Units.mk0 (a : K) haTP.ne_zero))
        (v₁.unitAtFinitePlace (Units.mk0 (b : K) b.ne_zero)) = -1 := by
      have h1 := hbFin v₁
      simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte] at h1
      rw [hilbertSymbol_comm]
      simpa using h1
    have hle := valuation_le_one_of_quatDiff haTP b.ne_zero (hx a b haTP b.ne_zero) hsym
    set d : ℕ := Module.finrank ℚ K
    have hx_ge : WithZero.exp (1 : ℤ) ≤ v₁.valuation K x := by
      obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt (lt_trans zero_lt_one hgt))
      rw [← hn] at hgt ⊢
      have hn' : (0 : ℤ) < Multiplicative.toAdd n := by
        have : WithZero.exp (0 : ℤ) < WithZero.exp (Multiplicative.toAdd n) := by
          simpa [WithZero.exp_zero, WithZero.exp_eq_coe_ofAdd] using hgt
        exact WithZero.exp_lt_exp.mp this
      have : (1 : ℤ) ≤ Multiplicative.toAdd n := by omega
      simpa [WithZero.exp_eq_coe_ofAdd] using WithZero.exp_le_exp.mpr this
    have hM_val : v₁.valuation K (robinsonM d : K) =
        WithZero.exp (-((2 * d + 2 : ℕ) * (dyadicExp v₁ : ℤ))) := by
      rw [robinsonM, Nat.cast_pow, Nat.cast_ofNat, map_pow, valuation_two_eq_exp_neg_dyadicExp v₁,
        ← WithZero.exp_nsmul, nsmul_eq_mul]
      congr 1
      ring
    have hxpow_ge : WithZero.exp (robinsonR d : ℤ) ≤ v₁.valuation K (x ^ robinsonR d) := by
      rw [map_pow]
      calc
        WithZero.exp (robinsonR d : ℤ) = WithZero.exp (1 : ℤ) ^ robinsonR d := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
        _ ≤ v₁.valuation K x ^ robinsonR d := pow_le_pow_left' hx_ge _
    have hprod_ge : WithZero.exp (1 : ℤ) ≤
        v₁.valuation K ((robinsonM d : K) * x ^ robinsonR d) := by
      have hed : dyadicExp v₁ ≤ d := dyadicExp_le_finrank v₁
      rw [map_mul, hM_val]
      calc
        WithZero.exp (1 : ℤ)
            ≤ WithZero.exp (-((2 * d + 2 : ℕ) * (dyadicExp v₁ : ℤ)) + (robinsonR d : ℤ)) := by
          refine WithZero.exp_le_exp.mpr ?_
          have hmul : (2 * d + 2 : ℤ) * (dyadicExp v₁ : ℤ) ≤ (2 * d + 2 : ℤ) * (d : ℤ) := by
            have : (dyadicExp v₁ : ℤ) ≤ (d : ℤ) := by exact_mod_cast hed
            nlinarith
          simp only [robinsonR]
          push_cast
          nlinarith
        _ = WithZero.exp (-((2 * d + 2 : ℕ) * (dyadicExp v₁ : ℤ))) *
              WithZero.exp (robinsonR d : ℤ) := by rw [WithZero.exp_add]
        _ ≤ WithZero.exp (-((2 * d + 2 : ℕ) * (dyadicExp v₁ : ℤ))) *
              v₁.valuation K (x ^ robinsonR d) := by gcongr
    have h1lt : (1 : ℤᵐ⁰) < WithZero.exp (1 : ℤ) := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by decide)
    exact not_lt_of_ge hle (h1lt.trans_le hprod_ge)
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x hall
  exact hy ▸ y.2

end Soundness

section Completeness

/-- Pigeonhole over a finite field of odd characteristic: for any `z`, there exists `t` such that
neither `t² - 4` nor `(t - z)² - 4` is a nonzero square. -/
private lemma exists_good_residue_pair {k : Type*} [Field k] [Finite k]
    (h2 : (2 : k) ≠ 0) (z : k) :
    ∃ t : k, (t = 2 ∨ t = -2 ∨ ¬ IsSquare (t ^ 2 - 4)) ∧
      (t - z = 2 ∨ t - z = -2 ∨ ¬ IsSquare ((t - z) ^ 2 - 4)) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let B : Finset k := Finset.univ.filter fun u : k ↦ u ^ 2 - 4 ≠ 0 ∧ IsSquare (u ^ 2 - 4)
  let G : Finset k := Finset.univ.filter fun u : k ↦ ¬ (u ^ 2 - 4 ≠ 0 ∧ IsSquare (u ^ 2 - 4))
  let u2 : kˣ := Units.mk0 2 h2
  let S : Finset kˣ := ((Finset.univ : Finset kˣ).erase u2).erase (-u2)
  let ψ : kˣ → k := fun r ↦ ((r : k) + 4 * ((r⁻¹ : kˣ) : k)) / 2
  have h2ne_neg2 : u2 ≠ -u2 := by
    intro h
    have hv : (2 : k) = -2 := congrArg Units.val h
    have h4 : (4 : k) = 0 := by linear_combination hv
    exact mul_ne_zero h2 h2 (by linear_combination h4)
  have hScard : S.card + 3 = Fintype.card k := by
    have hneg_mem : -u2 ∈ (Finset.univ : Finset kˣ).erase u2 :=
      Finset.mem_erase.mpr ⟨h2ne_neg2.symm, Finset.mem_univ _⟩
    have h1 : S.card + 1 = ((Finset.univ : Finset kˣ).erase u2).card :=
      Finset.card_erase_add_one hneg_mem
    have h2' : ((Finset.univ : Finset kˣ).erase u2).card + 1 = (Finset.univ : Finset kˣ).card :=
      Finset.card_erase_add_one (Finset.mem_univ u2)
    have h3 : (Finset.univ : Finset kˣ).card + 1 = Fintype.card k := by
      rw [Finset.card_univ, Fintype.card_units]
      exact Nat.sub_add_cancel Fintype.card_pos
    omega
  have hfib : ∀ u ∈ B, 2 ≤ (S.filter fun r ↦ ψ r = u).card := by
    intro u hu
    obtain ⟨hne, w, hw⟩ := (Finset.mem_filter.mp hu).2
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hw)
    have hprod : (u + w) * (u - w) = 4 := by
      have : u ^ 2 - w * w = 4 := by linear_combination hw
      linear_combination this
    have h4 : (4 : k) ≠ 0 := by
      rw [show (4 : k) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have h10 : u + w ≠ 0 := fun h ↦ h4 (by simpa [h] using hprod.symm)
    have h20 : u - w ≠ 0 := fun h ↦ h4 (by simpa [h] using hprod.symm)
    let r₁ : kˣ := Units.mk0 (u + w) h10
    let r₂ : kˣ := Units.mk0 (u - w) h20
    have hner : r₁ ≠ r₂ := by
      intro h
      have hv : u + w = u - w := congrArg Units.val h
      have h2w : 2 * w = 0 := by linear_combination hv
      exact mul_ne_zero h2 hw0 h2w
    have hψ₁ : ψ r₁ = u := by
      simp only [ψ, r₁, Units.val_mk0, Units.val_inv_eq_inv_val]
      have hinv : 4 * (u + w)⁻¹ = u - w := by
        field_simp [h10]
        linear_combination -hprod
      rw [hinv]
      field_simp [h2]
      ring
    have hψ₂ : ψ r₂ = u := by
      simp only [ψ, r₂, Units.val_mk0, Units.val_inv_eq_inv_val]
      have hinv : 4 * (u - w)⁻¹ = u + w := by
        field_simp [h20]
        linear_combination -hprod
      rw [hinv]
      field_simp [h2]
      ring
    have hnotpm2 : ∀ r : kˣ, ψ r = u → r ∈ S := by
      intro r hψ
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · rintro rfl
        have hu2 : u = -2 := by
          rw [← hψ]
          simp only [ψ, u2, Units.val_neg, Units.val_mk0, inv_neg, Units.val_inv_eq_inv_val]
          field_simp [h2]
          ring
        exact hne (by rw [hu2]; ring)
      · rintro rfl
        have hu2 : u = 2 := by
          rw [← hψ]
          simp only [ψ, u2, Units.val_mk0, Units.val_inv_eq_inv_val]
          field_simp [h2]
          ring
        exact hne (by rw [hu2]; ring)
    have hsub : ({r₁, r₂} : Finset kˣ) ⊆ S.filter (fun r ↦ ψ r = u) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.mem_filter.mpr ⟨hnotpm2 r₁ hψ₁, hψ₁⟩
      · obtain rfl := Finset.mem_singleton.mp hr'
        exact Finset.mem_filter.mpr ⟨hnotpm2 r₂ hψ₂, hψ₂⟩
    exact (Finset.card_pair hner).symm.le.trans (Finset.card_le_card hsub)
  have h2B : 2 * B.card ≤ S.card := by
    calc
      2 * B.card = ∑ _u ∈ B, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ B, (S.filter fun r ↦ ψ r = u).card := Finset.sum_le_sum hfib
      _ = (S.filter fun r ↦ ψ r ∈ B).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := ψ) (s := S.filter fun r ↦ ψ r ∈ B) (t := B)
          (fun r hr ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2)]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        congr 1
        ext r
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hr, hru⟩ ↦ ⟨⟨hr, hru ▸ hu⟩, hru⟩, fun ⟨⟨hr, _⟩, hru⟩ ↦ ⟨hr, hru⟩⟩
      _ ≤ S.card := Finset.card_filter_le _ _
  have hBG : B.card + G.card = Fintype.card k := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset k)) (p := fun u : k ↦ u ^ 2 - 4 ≠ 0 ∧ IsSquare (u ^ 2 - 4))
  let Gz : Finset k := G.image (· + z)
  have hGz_card : Gz.card = G.card :=
    Finset.card_image_of_injective G (add_left_injective z)
  have hgt : Fintype.card k < G.card + Gz.card := by
    rw [hGz_card]
    omega
  have hinter : (G ∩ Gz).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint G Gz := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : (G ∪ Gz).card ≤ Fintype.card k := by
      simpa using Finset.card_le_univ (G ∪ Gz)
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  obtain ⟨t, ht⟩ := hinter
  obtain ⟨htG, htGz⟩ := Finset.mem_inter.mp ht
  obtain ⟨t', ht'G, ht'eq⟩ := Finset.mem_image.mp htGz
  have hgood (u : k) (hu : u ∈ G) : u = 2 ∨ u = -2 ∨ ¬ IsSquare (u ^ 2 - 4) := by
    have hnot := (Finset.mem_filter.mp hu).2
    by_cases h0 : u ^ 2 - 4 = 0
    · have hfac : (u - 2) * (u + 2) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with h1 | h2'
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2'))
    · exact Or.inr (Or.inr fun hsq ↦ hnot ⟨h0, hsq⟩)
  refine ⟨t, hgood t htG, ?_⟩
  have hsub : t - z = t' := by linear_combination -ht'eq
  rw [hsub]
  exact hgood t' ht'G

/-- At an odd finite place `v`, any integral `y` whose residue satisfies `ȳ = ±2` or
`¬ IsSquare (ȳ² - 4)` admits at most one bad residue shift `m̄` for which `(y + m π)² - 4` fails
to be a nonzero nonsquare in `K_v`. -/
private lemma exists_bad_residue_odd {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [Finite (𝓞 K ⧸ v.asIdeal)]
    (h2u : IsUnit (2 : 𝒪[v.adicCompletion K]))
    {π : 𝒪[v.adicCompletion K]} (hπ : Irreducible π)
    (y : 𝒪[v.adicCompletion K])
    (hy : IsLocalRing.residue 𝒪[v.adicCompletion K] y = 2 ∨
      IsLocalRing.residue 𝒪[v.adicCompletion K] y = -2 ∨
      ¬ IsSquare (IsLocalRing.residue 𝒪[v.adicCompletion K] y ^ 2 - 4)) :
    ∃ bad : 𝓀[v.adicCompletion K], ∀ m : 𝒪[v.adicCompletion K],
      IsLocalRing.residue 𝒪[v.adicCompletion K] m ≠ bad →
        ((y + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K) ^ 2 - 4 ≠ 0 ∧
        ¬ IsSquare (((y + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K) ^ 2 - 4) := by
  let res := IsLocalRing.residue 𝒪[v.adicCompletion K]
  have h2res : (2 : 𝓀[v.adicCompletion K]) ≠ 0 := by
    have := (IsLocalRing.residue_ne_zero_iff_isUnit (2 : 𝒪[v.adicCompletion K])).mpr h2u
    simpa [map_ofNat] using this
  have hπres : res π = 0 :=
    (IsLocalRing.residue_eq_zero_iff π).mpr
      (by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span (Set.mem_singleton π))
  by_cases hpm : res y = 2 ∨ res y = -2
  · have hy0 : res (y ^ 2 - 4) = 0 := by
      rw [map_sub, map_pow, map_ofNat]
      rcases hpm with h | h <;> rw [h] <;> ring
    have hmem : y ^ 2 - 4 ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion K] :=
      (IsLocalRing.residue_eq_zero_iff _).mp hy0
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    obtain ⟨α, hα⟩ := hmem
    have h2y : (2 : 𝓀[v.adicCompletion K]) * res y ≠ 0 := by
      rcases hpm with h | h
      · rw [h]; exact mul_ne_zero h2res h2res
      · rw [h, mul_neg]; exact neg_ne_zero.mpr (mul_ne_zero h2res h2res)
    refine ⟨-(res α) / (2 * res y), fun m hm ↦ ?_⟩
    let uO : 𝒪[v.adicCompletion K] := α + 2 * y * m + m ^ 2 * π
    have hu_res : res uO ≠ 0 := by
      intro h0
      apply hm
      have hres : res α + 2 * res y * res m = 0 := by
        simpa [uO, map_add, map_mul, map_pow, map_ofNat, hπres] using h0
      change res m = -(res α) / (2 * res y)
      rw [eq_div_iff h2y]
      linear_combination hres
    have hu_unit : IsUnit uO := (IsLocalRing.residue_ne_zero_iff_isUnit uO).mp hu_res
    have hfac : (y + m * π) ^ 2 - 4 = π * uO := by
      have : (y + m * π) ^ 2 - 4 = (y ^ 2 - 4) + π * (2 * y * m + m ^ 2 * π) := by ring
      rw [this, hα]
      simp only [uO]
      ring
    have hcoe : ((y + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K) ^ 2 - 4 =
        (π : v.adicCompletion K) * (uO : v.adicCompletion K) := by
      have h' := congrArg (𝒪[v.adicCompletion K].subtype) hfac
      simpa only [map_sub, map_pow, map_mul, map_ofNat, Subring.coe_subtype] using h'
    have hπ0 : (π : v.adicCompletion K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
    have hu0 : (uO : v.adicCompletion K) ≠ 0 :=
      fun h ↦ hu_unit.ne_zero (Subtype.ext h)
    have hne0 : ((y + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K) ^ 2 - 4 ≠ 0 := by
      rw [hcoe]
      exact mul_ne_zero hπ0 hu0
    refine ⟨hne0, ?_⟩
    let πu : (v.adicCompletion K)ˣ := Units.mk0 (π : v.adicCompletion K) hπ0
    let wK : (v.adicCompletion K)ˣ :=
      Units.map (𝒪[v.adicCompletion K].subtype : 𝒪[v.adicCompletion K] →* v.adicCompletion K)
        hu_unit.unit
    have hπuni : IsUniformizer (v.adicCompletion K) πu :=
      (isUniformizer_def πu).mpr (normalizedValuation_irreducible hπ)
    have hw_even : Even (normalizedValuation (v.adicCompletion K) wK).toAdd := by
      have : normalizedValuation (v.adicCompletion K) wK = 1 :=
        normalizedValuation_integerUnits hu_unit.unit
      rw [this, toAdd_one]
      exact ⟨0, rfl⟩
    have hnsq_u := not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation hπuni hw_even
    intro hsq
    apply hnsq_u
    rw [hcoe] at hsq
    apply Units.isSquare_coe_iff.mp
    simpa only [Units.val_mul, πu, wK, Units.val_mk0, Units.coe_map, MonoidHom.coe_ofClass,
      Subring.coe_subtype, hu_unit.unit_spec] using hsq
  · have hnsq_res : ¬ IsSquare (res y ^ 2 - 4) := by
      rcases hy with h | h | h
      · exact absurd (Or.inl h) hpm
      · exact absurd (Or.inr h) hpm
      · exact h
    refine ⟨0, fun m _ ↦ ?_⟩
    let wO : 𝒪[v.adicCompletion K] := (y + m * π) ^ 2 - 4
    have hw_res : res wO = res y ^ 2 - 4 := by
      simp [wO, map_sub, map_add, map_mul, map_pow, map_ofNat, hπres]
    have hw_res0 : res wO ≠ 0 := by
      rw [hw_res]
      intro h0
      exact hnsq_res (h0 ▸ ⟨0, by simp⟩)
    have hw_unit : IsUnit wO := (IsLocalRing.residue_ne_zero_iff_isUnit wO).mp hw_res0
    have hcoe : ((y + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K) ^ 2 - 4 =
        (wO : v.adicCompletion K) := by
      change (𝒪[v.adicCompletion K].subtype (y + m * π)) ^ 2 - 4 = 𝒪[v.adicCompletion K].subtype wO
      simp only [wO, map_sub, map_pow, map_ofNat]
    have hne0 : ((y + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K) ^ 2 - 4 ≠ 0 := by
      rw [hcoe]
      exact fun h ↦ hw_unit.ne_zero (Subtype.ext h)
    refine ⟨hne0, fun hsq ↦ hnsq_res ?_⟩
    rw [hcoe] at hsq
    have hsq_u : IsSquare (Units.map
        (𝒪[v.adicCompletion K].subtype : 𝒪[v.adicCompletion K] →* v.adicCompletion K)
        hw_unit.unit) :=
      Units.isSquare_coe_iff.mp (by simpa [hw_unit.unit_spec] using hsq)
    have hsq_res_u : IsSquare (Units.map
        (IsLocalRing.residue 𝒪[v.adicCompletion K] :
          𝒪[v.adicCompletion K] →* 𝓀[v.adicCompletion K])
        hw_unit.unit) :=
      (isSquare_unitsMap_subtype_iff h2u hw_unit.unit).mp hsq_u
    rw [← hw_res]
    simpa [res, hw_unit.unit_spec] using Units.isSquare_coe_iff.mpr hsq_res_u

/-- Local nonsquare pair witness at an odd finite place `v` (`v(2) = 1`) for `z` with `v(z) ≤ 1`. -/
private lemma exists_local_nonsquare_pair_of_odd {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (h2 : v.valuation K 2 = 1)
    {z : K} (hz : v.valuation K z ≤ 1) :
    ∃ c : v.adicCompletion K,
      (c ^ 2 - 4 ≠ 0 ∧ ¬ IsSquare (c ^ 2 - 4)) ∧
      ((c - algebraMap K (v.adicCompletion K) z) ^ 2 - 4 ≠ 0 ∧
        ¬ IsSquare ((c - algebraMap K (v.adicCompletion K) z) ^ 2 - 4)) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have h2u : IsUnit (2 : 𝒪[v.adicCompletion K]) := by
    have hnat : IsUnit ((2 : ℕ) : 𝒪[v.adicCompletion K]) := by
      rw [isUnit_natCast_integer_adicCompletion_iff v 2]
      intro hmem
      have hlt := (v.intValuation_lt_one_iff_mem (2 : 𝓞 K)).mpr (by simpa using hmem)
      have heq : v.valuation K 2 = v.intValuation (2 : 𝓞 K) := by
        rw [← map_ofNat (algebraMap (𝓞 K) K) 2, HeightOneSpectrum.valuation_of_algebraMap]
      rw [heq] at h2
      exact hlt.ne h2
    simpa using hnat
  have h2res : (2 : 𝓀[v.adicCompletion K]) ≠ 0 := by
    have := (IsLocalRing.residue_ne_zero_iff_isUnit (2 : 𝒪[v.adicCompletion K])).mpr h2u
    simpa [map_ofNat] using this
  have hzO_mem : algebraMap K (v.adicCompletion K) z ∈ 𝒪[v.adicCompletion K] := by
    rw [integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
      mem_adicCompletionIntegers]
    simpa [algebraMap_adicCompletion, v.valuedAdicCompletion_eq_valuation'] using hz
  let zO : 𝒪[v.adicCompletion K] := ⟨algebraMap K (v.adicCompletion K) z, hzO_mem⟩
  obtain ⟨tbar, ht1, ht2⟩ := exists_good_residue_pair h2res
    (IsLocalRing.residue 𝒪[v.adicCompletion K] zO)
  obtain ⟨t0, ht0⟩ := IsLocalRing.residue_surjective tbar
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[v.adicCompletion K])
  obtain ⟨bad₁, hbad₁⟩ := exists_bad_residue_odd v h2u hπ t0 (by simpa [ht0] using ht1)
  obtain ⟨bad₂, hbad₂⟩ := exists_bad_residue_odd v h2u hπ (t0 - zO) (by
    simpa [map_sub, ht0] using ht2)
  have h01 : (0 : 𝓀[v.adicCompletion K]) ≠ 1 := zero_ne_one
  have h0n1 : (0 : 𝓀[v.adicCompletion K]) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  have h1n1 : (1 : 𝓀[v.adicCompletion K]) ≠ -1 := by
    intro h
    exact h2res (by linear_combination h)
  have hex_m : ∃ m : 𝒪[v.adicCompletion K],
      IsLocalRing.residue 𝒪[v.adicCompletion K] m ≠ bad₁ ∧
      IsLocalRing.residue 𝒪[v.adicCompletion K] m ≠ bad₂ := by
    by_cases h0 : (0 : 𝓀[v.adicCompletion K]) ≠ bad₁ ∧ (0 : 𝓀[v.adicCompletion K]) ≠ bad₂
    · exact ⟨0, by simpa using h0⟩
    · by_cases h1 : (1 : 𝓀[v.adicCompletion K]) ≠ bad₁ ∧ (1 : 𝓀[v.adicCompletion K]) ≠ bad₂
      · exact ⟨1, by simpa using h1⟩
      · refine ⟨-1, ?_⟩
        simp only [map_neg, map_one]
        push Not at h0 h1
        by_cases h01' : (0 : 𝓀[v.adicCompletion K]) = bad₁
        · have h12 : (1 : 𝓀[v.adicCompletion K]) = bad₂ := h1 (fun h ↦ h01 (h01'.trans h.symm))
          exact ⟨fun h ↦ h0n1 (h01'.trans h.symm), fun h ↦ h1n1 (h12.trans h.symm)⟩
        · have h02 : (0 : 𝓀[v.adicCompletion K]) = bad₂ := h0 h01'
          have h11 : (1 : 𝓀[v.adicCompletion K]) = bad₁ := by
            by_contra h11'
            exact h01 (h02.trans (h1 h11').symm)
          exact ⟨fun h ↦ h1n1 (h11.trans h.symm), fun h ↦ h0n1 (h02.trans h.symm)⟩
  obtain ⟨m, hm1, hm2⟩ := hex_m
  refine ⟨((t0 + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K), hbad₁ m hm1, ?_⟩
  have hdiff : ((t0 + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K) -
      algebraMap K (v.adicCompletion K) z =
      (((t0 - zO) + m * π : 𝒪[v.adicCompletion K]) : v.adicCompletion K) := by
    change 𝒪[v.adicCompletion K].subtype (t0 + m * π) - 𝒪[v.adicCompletion K].subtype zO =
      𝒪[v.adicCompletion K].subtype ((t0 - zO) + m * π)
    simp only [map_add, map_sub]
    ring
  rw [hdiff]
  exact hbad₂ m hm2

/-- Local nonsquare pair witness at a dyadic finite place `v` (`e_v ≥ 1`) for `z` with
`Valued.v z ≤ exp (-(2 e_v + 2))`: `c = 2 + π^(2 e_v + 1)` gives exact odd valuation `4 e_v + 1`. -/
private lemma exists_local_nonsquare_pair_of_dyadic {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (he : 1 ≤ dyadicExp v)
    {z : K} (hz : Valued.v (algebraMap K (v.adicCompletion K) z) ≤
      WithZero.exp (-(2 * (dyadicExp v : ℤ) + 2))) :
    ∃ c : v.adicCompletion K,
      (c ^ 2 - 4 ≠ 0 ∧ ¬ IsSquare (c ^ 2 - 4)) ∧
      ((c - algebraMap K (v.adicCompletion K) z) ^ 2 - 4 ≠ 0 ∧
        ¬ IsSquare ((c - algebraMap K (v.adicCompletion K) z) ^ 2 - 4)) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  set e : ℕ := dyadicExp v
  obtain ⟨π, hπ⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1))
  let c : v.adicCompletion K := 2 + π ^ (2 * e + 1)
  have hv2 : Valued.v (2 : v.adicCompletion K) = WithZero.exp (-(e : ℤ)) :=
    valued_two_eq_exp_neg_dyadicExp v
  have hvπpow (k : ℕ) : Valued.v (π ^ k) = WithZero.exp (-(k : ℤ)) := by
    rw [map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; ring
  have hvc : Valued.v c = WithZero.exp (-(e : ℤ)) := by
    have hlt : Valued.v (π ^ (2 * e + 1)) < Valued.v (2 : v.adicCompletion K) := by
      rw [hvπpow, hv2]
      exact WithZero.exp_lt_exp.mpr (by omega)
    simpa [c, hv2] using Valued.v.map_add_eq_of_lt_left hlt
  have hvc2 : Valued.v (c ^ 2 - 4) = WithZero.exp (-(4 * (e : ℤ) + 1)) := by
    have hid : c ^ 2 - 4 = 4 * π ^ (2 * e + 1) + π ^ (4 * e + 2) := by
      simp only [c]
      ring
    rw [hid]
    have hv4 : Valued.v (4 * π ^ (2 * e + 1)) = WithZero.exp (-(4 * (e : ℤ) + 1)) := by
      rw [map_mul, show (4 : v.adicCompletion K) = 2 * 2 by norm_num, map_mul, hv2, hvπpow,
        ← WithZero.exp_add, ← WithZero.exp_add]
      congr 1; push_cast; ring
    have hlt : Valued.v (π ^ (4 * e + 2)) < Valued.v (4 * π ^ (2 * e + 1)) := by
      rw [hvπpow, hv4]
      exact WithZero.exp_lt_exp.mpr (by omega)
    rw [Valued.v.map_add_eq_of_lt_left hlt, hv4]
  let zv : v.adicCompletion K := algebraMap K (v.adicCompletion K) z
  have hvcz2 : Valued.v ((c - zv) ^ 2 - 4) = WithZero.exp (-(4 * (e : ℤ) + 1)) := by
    have hid : (c - zv) ^ 2 - 4 = (c ^ 2 - 4) + (-2 * c * zv + zv ^ 2) := by ring
    rw [hid]
    have hterm1 : Valued.v (-2 * c * zv) < WithZero.exp (-(4 * (e : ℤ) + 1)) := by
      rw [map_mul, map_mul, Valuation.map_neg, hv2, hvc]
      calc
        WithZero.exp (-(e : ℤ)) * WithZero.exp (-(e : ℤ)) * Valued.v zv
            ≤ WithZero.exp (-(e : ℤ)) * WithZero.exp (-(e : ℤ)) *
                WithZero.exp (-(2 * (e : ℤ) + 2)) := by gcongr
        _ = WithZero.exp (-(4 * (e : ℤ) + 2)) := by
            rw [← WithZero.exp_add, ← WithZero.exp_add]; congr 1; ring
        _ < WithZero.exp (-(4 * (e : ℤ) + 1)) := WithZero.exp_lt_exp.mpr (by omega)
    have hterm2 : Valued.v (zv ^ 2) < WithZero.exp (-(4 * (e : ℤ) + 1)) := by
      rw [map_pow]
      calc
        Valued.v zv ^ 2 ≤ WithZero.exp (-(2 * (e : ℤ) + 2)) ^ 2 := pow_le_pow_left' hz 2
        _ = WithZero.exp (-(4 * (e : ℤ) + 4)) := by
            rw [pow_two, ← WithZero.exp_add]; congr 1; ring
        _ < WithZero.exp (-(4 * (e : ℤ) + 1)) := WithZero.exp_lt_exp.mpr (by omega)
    have hsum : Valued.v (-2 * c * zv + zv ^ 2) < Valued.v (c ^ 2 - 4) := by
      rw [hvc2]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt hterm1 hterm2)
    rw [Valued.v.map_add_eq_of_lt_left hsum, hvc2]
  have odd_not_sq (y : v.adicCompletion K)
      (hy : Valued.v y = WithZero.exp (-(4 * (e : ℤ) + 1))) : y ≠ 0 ∧ ¬ IsSquare y := by
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hy
      exact WithZero.exp_ne_zero hy.symm
    refine ⟨hy0, ?_⟩
    rintro ⟨s, hs⟩
    have hprod : Valued.v s * Valued.v s = WithZero.exp (-(4 * (e : ℤ) + 1)) := by
      rw [← map_mul, ← hs, hy]
    have hvs0 : Valued.v s ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact WithZero.exp_ne_zero hprod.symm
    have hlog := WithZero.log_mul hvs0 hvs0
    rw [hprod, WithZero.log_exp] at hlog
    omega
  exact ⟨c, odd_not_sq _ hvc2, odd_not_sq _ hvcz2⟩

/-- Open neighborhood of a local witness `c` preserving nonzero nonsquare values of `t² - 4` and
`(t - z)² - 4`. -/
private lemma exists_open_nhds_nonsquare_pair {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (z c : v.adicCompletion K)
    (hc1 : c ^ 2 - 4 ≠ 0 ∧ ¬ IsSquare (c ^ 2 - 4))
    (hc2 : (c - z) ^ 2 - 4 ≠ 0 ∧ ¬ IsSquare ((c - z) ^ 2 - 4)) :
    ∃ U : Set (v.adicCompletion K), IsOpen U ∧ c ∈ U ∧
      ∀ t ∈ U, ¬ IsSquare (t ^ 2 - 4) ∧ ¬ IsSquare ((t - z) ^ 2 - 4) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have h2 : (2 : v.adicCompletion K) ≠ 0 := by
    have : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    exact two_ne_zero
  have hsq_open : IsOpen {u : (v.adicCompletion K)ˣ | IsSquare u} := by
    simpa only [← square_eq_range_powMonoidHom, Subgroup.coe_square]
      using isOpen_range_powMonoidHom h2
  have hsq_nhds : {u : (v.adicCompletion K)ˣ | IsSquare u} ∈ 𝓝 (1 : (v.adicCompletion K)ˣ) :=
    hsq_open.mem_nhds IsSquare.one
  have hf1 : Continuous fun t : v.adicCompletion K ↦ t ^ 2 - 4 := by fun_prop
  have hf2 : Continuous fun t : v.adicCompletion K ↦ (t - z) ^ 2 - 4 := by fun_prop
  have hev1 := hf1.continuousAt.eventually_isSquare_div hsq_nhds hc1.1
  have hev2 := hf2.continuousAt.eventually_isSquare_div hsq_nhds hc2.1
  obtain ⟨U, hUsub, hUo, hcU⟩ := mem_nhds_iff.mp (hev1.and hev2)
  refine ⟨U, hUo, hcU, fun t ht ↦ ?_⟩
  obtain ⟨⟨ht1ne, hq1⟩, ⟨ht2ne, hq2⟩⟩ := hUsub ht
  refine ⟨fun hx ↦ hc1.2 ?_, fun hx ↦ hc2.2 ?_⟩
  · have : (t ^ 2 - 4) * ((t ^ 2 - 4) / (c ^ 2 - 4))⁻¹ = c ^ 2 - 4 := by
      field_simp [ht1ne, hc1.1]
    exact this ▸ hx.mul hq1.inv
  · have : ((t - z) ^ 2 - 4) * (((t - z) ^ 2 - 4) / ((c - z) ^ 2 - 4))⁻¹ = (c - z) ^ 2 - 4 := by
      field_simp [ht2ne, hc2.1]
    exact this ▸ hx.mul hq2.inv

/-- **Completeness**: every algebraic integer `x ∈ integralClosure ℤ K` satisfies
`RobinsonPred K x`. -/
private lemma robinsonPred_of_mem_ringOfIntegers {K : Type} [Field K] [NumberField K]
    (x : K) (hx : x ∈ integralClosure ℤ K) : RobinsonPred K x := by
  classical
  intro a b ha hb
  set d : ℕ := Module.finrank ℚ K
  set z : K := (robinsonM d : K) * x ^ robinsonR d
  have hx_val : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ 1 := fun v ↦
    v.valuation_le_one ⟨x, hx⟩
  have hz_val : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K z ≤ 1 := by
    intro v
    have hM : v.valuation K (robinsonM d : K) ≤ 1 := by
      rw [← map_natCast (algebraMap (𝓞 K) K) (robinsonM d)]
      exact v.valuation_le_one (robinsonM d : 𝓞 K)
    rw [show z = (robinsonM d : K) * x ^ robinsonR d from rfl, map_mul, map_pow]
    exact mul_le_one' hM (pow_le_one' (hx_val v) _)
  let aᵤ : Kˣ := Units.mk0 a ha.ne_zero
  let bᵤ : Kˣ := Units.mk0 b hb
  have hSfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      hilbertSymbol (v.unitAtFinitePlace aᵤ) (v.unitAtFinitePlace bᵤ)).Finite :=
    hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace aᵤ bᵤ
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hSfin.toFinset
  have hlocal : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ U : Set (v.adicCompletion K), IsOpen U ∧ U.Nonempty ∧
        ∀ t ∈ U, ¬ IsSquare (t ^ 2 - 4) ∧
          ¬ IsSquare ((t - algebraMap K (v.adicCompletion K) z) ^ 2 - 4) := by
    intro v
    by_cases hodd : dyadicExp v = 0
    · have hv2 : v.valuation K 2 = 1 := by
        rw [valuation_two_eq_exp_neg_dyadicExp v, hodd]
        simp
      obtain ⟨c, hc1, hc2⟩ := exists_local_nonsquare_pair_of_odd v hv2 (hz_val v)
      obtain ⟨U, hUo, hcU, hU⟩ := exists_open_nhds_nonsquare_pair v _ c hc1 hc2
      exact ⟨U, hUo, ⟨c, hcU⟩, hU⟩
    · have he : 1 ≤ dyadicExp v := Nat.pos_of_ne_zero hodd
      have hd1 : 1 ≤ d := Module.finrank_pos
      have hz_dyadic : Valued.v (algebraMap K (v.adicCompletion K) z) ≤
          WithZero.exp (-(2 * (dyadicExp v : ℤ) + 2)) := by
        rw [algebraMap_adicCompletion, Function.comp_apply, v.valuedAdicCompletion_eq_valuation',
          Algebra.algebraMap_self_apply]
        rw [show z = (robinsonM d : K) * x ^ robinsonR d from rfl, map_mul, map_pow,
          robinsonM, Nat.cast_pow, Nat.cast_ofNat, map_pow, valuation_two_eq_exp_neg_dyadicExp v,
          ← WithZero.exp_nsmul, nsmul_eq_mul]
        calc
          WithZero.exp ((2 * d + 2 : ℕ) * -(dyadicExp v : ℤ)) * v.valuation K x ^ robinsonR d
              ≤ WithZero.exp ((2 * d + 2 : ℕ) * -(dyadicExp v : ℤ)) * 1 := by
                have := pow_le_one' (hx_val v) (robinsonR d)
                gcongr
          _ = WithZero.exp ((2 * d + 2 : ℕ) * -(dyadicExp v : ℤ)) := mul_one _
          _ ≤ WithZero.exp (-(2 * (dyadicExp v : ℤ) + 2)) := by
            refine WithZero.exp_le_exp.mpr ?_
            push_cast
            have hd1' : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
            have he' : (1 : ℤ) ≤ (dyadicExp v : ℤ) := by exact_mod_cast he
            nlinarith
      obtain ⟨c, hc1, hc2⟩ := exists_local_nonsquare_pair_of_dyadic v he hz_dyadic
      obtain ⟨U, hUo, hcU, hU⟩ := exists_open_nhds_nonsquare_pair v _ c hc1 hc2
      exact ⟨U, hUo, ⟨c, hcU⟩, hU⟩
  choose U hUo hUne hU using hlocal
  have hdense := GlobalNumberFields.weakApproximation_denseRange (K := K) S ∅
  let W : Set ((∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∈ S}, v.1.adicCompletion K) ×
      (∀ w : {w : InfinitePlace K // w ∈ (∅ : Finset (InfinitePlace K))}, w.1.Completion)) :=
    (Set.univ.pi fun (v : {v : HeightOneSpectrum (𝓞 K) // v ∈ S}) ↦ U v.1) ×ˢ Set.univ
  have hWo : IsOpen W :=
    (isOpen_set_pi Set.finite_univ fun v _ ↦ hUo v.1).prod isOpen_univ
  have hWne : W.Nonempty := by
    choose c hc using hUne
    exact ⟨(fun v ↦ c v.1, fun w ↦ False.elim (Finset.notMem_empty w.1 w.2)),
      ⟨fun v _ ↦ hc v.1, trivial⟩⟩
  obtain ⟨_, hWmem, ⟨t₁, rfl⟩⟩ := (dense_iff_inter_open.mp hdense) W hWo hWne
  rw [quatDiff_iff]
  refine ⟨t₁, t₁ - z, ?_, ?_, by ring⟩
  · refine (quatTrace_iff_forall_hilbertSymbol ha hb t₁).mpr fun v hv ↦ Or.inr (Or.inr ?_)
    have hvS : v ∈ S := hSfin.mem_toFinset.mpr (by rw [Function.mem_mulSupport, hv]; decide)
    have ht1U : algebraMap K (v.adicCompletion K) t₁ ∈ U v := hWmem.1 ⟨v, hvS⟩ trivial
    simpa [map_sub, map_pow, map_ofNat] using (hU v _ ht1U).1
  · refine (quatTrace_iff_forall_hilbertSymbol ha hb (t₁ - z)).mpr fun v hv ↦ Or.inr (Or.inr ?_)
    have hvS : v ∈ S := hSfin.mem_toFinset.mpr (by rw [Function.mem_mulSupport, hv]; decide)
    have ht1U : algebraMap K (v.adicCompletion K) t₁ ∈ U v := hWmem.1 ⟨v, hvS⟩ trivial
    simpa [map_sub, map_pow, map_ofNat] using (hU v _ ht1U).2

/-- Combined semantic characterization: `RobinsonPred K x ↔ x ∈ integralClosure ℤ K`. -/
private lemma robinsonPred_iff_mem_ringOfIntegers {K : Type} [Field K] [NumberField K] (x : K) :
    RobinsonPred K x ↔ x ∈ integralClosure ℤ K :=
  ⟨mem_ringOfIntegers_of_robinsonPred x, robinsonPred_of_mem_ringOfIntegers x⟩

end Completeness

section FirstOrderEncoding

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Recursive natural-number power of a `Language.ring` term. -/
private def powRingTerm {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => powRingTerm t n * t

private lemma realize_powRingTerm {R α : Type*} [Ring R] [CompatibleRing R]
    (t : Language.ring.Term α) (n : ℕ) (v : α → R) :
    (powRingTerm t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero => simp [powRingTerm]
  | succ n ih => simp [powRingTerm, ih, pow_succ]

/-- Shorthand for the single free variable `x` inside a bounded ring formula over `Fin 1`. -/
private abbrev freeX {n : ℕ} : Language.ring.Term (Fin 1 ⊕ Fin n) :=
  Term.var (Sum.inl 0)

/-- Shorthand for bound variable `j : Fin n` inside a bounded ring formula over `Fin 1`. -/
private abbrev bVar {n : ℕ} (j : Fin n) : Language.ring.Term (Fin 1 ⊕ Fin n) :=
  Term.var (Sum.inr j)

/-- Bounded formula asserting `bVar 0 ≠ 0 ∧ ∃ s₁ s₂ s₃ s₄, bVar 0 = s₁² + s₂² + s₃² + s₄²`. -/
private def tpBoundedFormula : Language.ring.BoundedFormula (Fin 1) 2 :=
  BoundedFormula.not (Term.bdEqual (bVar (0 : Fin 2)) 0) ⊓
    BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
      (Term.bdEqual (bVar (0 : Fin 6))
        (bVar (2 : Fin 6) * bVar (2 : Fin 6) +
         bVar (3 : Fin 6) * bVar (3 : Fin 6) +
         bVar (4 : Fin 6) * bVar (4 : Fin 6) +
         bVar (5 : Fin 6) * bVar (5 : Fin 6))))))

/-- Bounded formula asserting `QuatTrace (bVar 0) (bVar 1) (bVar idx)` for `idx : Fin 4`. -/
private def quatTraceBoundedFormula (idx : Fin 4) : Language.ring.BoundedFormula (Fin 1) 4 :=
  BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
    (Term.bdEqual
      (bVar (idx.castAdd 3) * bVar (idx.castAdd 3) +
        intRingTerm 4 * bVar (0 : Fin 7) * bVar (1 : Fin 7) *
          (bVar (6 : Fin 7) * bVar (6 : Fin 7)))
      (intRingTerm 4 +
        intRingTerm 4 * bVar (0 : Fin 7) * (bVar (4 : Fin 7) * bVar (4 : Fin 7)) +
        intRingTerm 4 * bVar (1 : Fin 7) * (bVar (5 : Fin 7) * bVar (5 : Fin 7))))))

/-- Bounded formula asserting `QuatDiff (bVar 0) (bVar 1) (M(d) * x^r(d))`. -/
private def quatDiffBoundedFormula (d : ℕ) : Language.ring.BoundedFormula (Fin 1) 2 :=
  BoundedFormula.ex (BoundedFormula.ex
    (quatTraceBoundedFormula 2 ⊓ quatTraceBoundedFormula 3 ⊓
      Term.bdEqual
        (intRingTerm (robinsonM d : ℤ) * powRingTerm freeX (robinsonR d) + bVar (3 : Fin 4))
        (bVar (2 : Fin 4))))

/-- Parameter-free `Language.ring` formula defining `integralClosure ℤ K` in any number field `K`
of degree `d`. -/
private def robinsonRingFormula (d : ℕ) : Language.ring.Formula (Fin 1) :=
  BoundedFormula.all (BoundedFormula.all
    ((tpBoundedFormula ⊓ BoundedFormula.not (Term.bdEqual (bVar (1 : Fin 2)) 0)) ⟹
      quatDiffBoundedFormula d))

private lemma realize_tpBoundedFormula {K : Type} [Field K]
    (v : Fin 1 → K) (xs : Fin 2 → K) :
    tpBoundedFormula.Realize v xs ↔ IsTP (xs 0) := by
  rw [isTP_iff]
  simp only [tpBoundedFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, bVar,
    realize_add, realize_mul, FirstOrder.Ring.realize_zero, Term.realize_var, Sum.elim_inr,
    pow_two]
  refine and_congr Iff.rfl
    (exists_congr fun s₁ ↦ exists_congr fun s₂ ↦ exists_congr fun s₃ ↦ exists_congr fun s₄ ↦ ?_)
  let ys : Fin 6 → K := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs s₁) s₂) s₃) s₄
  have hy0 : ys 0 = xs 0 := by
    have : (0 : Fin 6) = ((((0 : Fin 2).castSucc).castSucc).castSucc).castSucc := rfl
    simp only [ys, this, Fin.snoc_castSucc]
  have hy2 : ys 2 = s₁ := by
    have : (2 : Fin 6) = (((Fin.last 2).castSucc).castSucc).castSucc := rfl
    simp only [ys, this, Fin.snoc_castSucc, Fin.snoc_last]
  have hy3 : ys 3 = s₂ := by
    have : (3 : Fin 6) = ((Fin.last 3).castSucc).castSucc := rfl
    simp only [ys, this, Fin.snoc_castSucc, Fin.snoc_last]
  have hy4 : ys 4 = s₃ := by
    have : (4 : Fin 6) = (Fin.last 4).castSucc := rfl
    simp only [ys, this, Fin.snoc_castSucc, Fin.snoc_last]
  have hy5 : ys 5 = s₄ := Fin.snoc_last _ _
  change (ys 0 = ys 2 * ys 2 + ys 3 * ys 3 + ys 4 * ys 4 + ys 5 * ys 5) ↔ _
  rw [hy0, hy2, hy3, hy4, hy5]

private lemma realize_quatTraceBoundedFormula {K : Type} [Field K]
    (idx : Fin 4) (v : Fin 1 → K) (xs : Fin 4 → K) :
    (quatTraceBoundedFormula idx).Realize v xs ↔ QuatTrace (xs 0) (xs 1) (xs idx) := by
  rw [quatTrace_iff]
  simp only [quatTraceBoundedFormula, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    bVar, realize_add, realize_mul, realize_intRingTerm, Term.realize_var, Sum.elim_inr,
    pow_two, Int.cast_ofNat]
  refine exists_congr fun u₁ ↦ exists_congr fun u₂ ↦ exists_congr fun u₃ ↦ ?_
  let ys : Fin 7 → K := Fin.snoc (Fin.snoc (Fin.snoc xs u₁) u₂) u₃
  have hcast : ys (idx.castAdd 3) = xs idx := by
    have : idx.castAdd 3 = ((idx.castSucc).castSucc).castSucc := by ext; simp
    simp only [ys, this, Fin.snoc_castSucc]
  have h0 : ys 0 = xs 0 := by
    have : (0 : Fin 7) = (((0 : Fin 4).castSucc).castSucc).castSucc := rfl
    simp only [ys, this, Fin.snoc_castSucc]
  have h1 : ys 1 = xs 1 := by
    have : (1 : Fin 7) = (((1 : Fin 4).castSucc).castSucc).castSucc := rfl
    simp only [ys, this, Fin.snoc_castSucc]
  have h4 : ys 4 = u₁ := by
    have : (4 : Fin 7) = ((Fin.last 4).castSucc).castSucc := rfl
    simp only [ys, this, Fin.snoc_castSucc, Fin.snoc_last]
  have h5 : ys 5 = u₂ := by
    have : (5 : Fin 7) = (Fin.last 5).castSucc := rfl
    simp only [ys, this, Fin.snoc_castSucc, Fin.snoc_last]
  have h6 : ys 6 = u₃ := Fin.snoc_last _ _
  change (ys (idx.castAdd 3) * ys (idx.castAdd 3) + 4 * ys 0 * ys 1 * (ys 6 * ys 6) =
      4 + 4 * ys 0 * (ys 4 * ys 4) + 4 * ys 1 * (ys 5 * ys 5)) ↔ _
  rw [hcast, h0, h1, h4, h5, h6]

private lemma realize_robinsonRingFormula {K : Type} [Field K] [NumberField K]
    (v : Fin 1 → K) :
    (robinsonRingFormula (Module.finrank ℚ K)).Realize v ↔ v 0 ∈ integralClosure ℤ K := by
  rw [← robinsonPred_iff_mem_ringOfIntegers (v 0)]
  simp only [robinsonRingFormula, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, quatDiffBoundedFormula, BoundedFormula.realize_ex,
    realize_tpBoundedFormula, realize_quatTraceBoundedFormula, bVar, freeX,
    realize_add, realize_mul, realize_intRingTerm, realize_powRingTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, FirstOrder.Ring.realize_zero, Int.cast_natCast]
  simp only [RobinsonPred, quatDiff_iff]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  let ab : Fin 2 → K := Fin.snoc (Fin.snoc (default : Fin 0 → K) a) b
  have h0 : ab 0 = a := by
    have : (0 : Fin 2) = (Fin.last 0).castSucc := rfl
    simp only [ab, this, Fin.snoc_castSucc, Fin.snoc_last]
  have h1 : ab 1 = b := Fin.snoc_last _ _
  change (IsTP (ab 0) ∧ ¬ ab 1 = 0 → _) ↔ _
  rw [h0, h1, and_imp]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun t₁ ↦ exists_congr fun t₂ ↦ ?_
  let xs : Fin 4 → K := Fin.snoc (Fin.snoc ab t₁) t₂
  have hx0 : xs 0 = a := by
    have : (0 : Fin 4) = ((0 : Fin 2).castSucc).castSucc := rfl
    simp only [xs, this, Fin.snoc_castSucc, h0]
  have hx1 : xs 1 = b := by
    have : (1 : Fin 4) = ((1 : Fin 2).castSucc).castSucc := rfl
    simp only [xs, this, Fin.snoc_castSucc, h1]
  have hx2 : xs 2 = t₁ := by
    have : (2 : Fin 4) = (Fin.last 2).castSucc := rfl
    simp only [xs, this, Fin.snoc_castSucc, Fin.snoc_last]
  have hx3 : xs 3 = t₂ := Fin.snoc_last _ _
  change (QuatTrace (xs 0) (xs 1) (xs 2) ∧ QuatTrace (xs 0) (xs 1) (xs 3)) ∧
      (robinsonM (Module.finrank ℚ K) : K) * v 0 ^ robinsonR (Module.finrank ℚ K) + xs 3 = xs 2 ↔
    QuatTrace a b t₁ ∧ QuatTrace a b t₂ ∧
      (robinsonM (Module.finrank ℚ K) : K) * v 0 ^ robinsonR (Module.finrank ℚ K) + t₂ = t₁
  rw [hx0, hx1, hx2, hx3, and_assoc]

/-- Function-graph formulas for a 1-dimensional definable subring of a field `K` in
`Language.ring[[∅]]`. -/
private noncomputable def subringFunFormula (K : Type) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(∅ : Set K)]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | _, .add =>
    (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
      (Term.equal (Term.var (Sum.inl (0, 0)) + Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0)))
  | _, .mul =>
    (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
      (Term.equal (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0)))
  | _, .neg =>
    (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
      (Term.equal (-Term.var (Sum.inl (0, 0))) (Term.var (Sum.inr 0)))
  | _, .zero =>
    (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
      (Term.equal 0 (Term.var (Sum.inr 0)))
  | _, .one =>
    (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
      (Term.equal 1 (Term.var (Sum.inr 0)))

private lemma subringFunFormula_add (K : Type) :
    subringFunFormula K ringFunc.add =
      (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
        (Term.equal (Term.var (Sum.inl (0, 0)) + Term.var (Sum.inl (1, 0)))
          (Term.var (Sum.inr 0))) := rfl

private lemma subringFunFormula_mul (K : Type) :
    subringFunFormula K ringFunc.mul =
      (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
        (Term.equal (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0)))
          (Term.var (Sum.inr 0))) := rfl

private lemma subringFunFormula_neg (K : Type) :
    subringFunFormula K ringFunc.neg =
      (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
        (Term.equal (-Term.var (Sum.inl (0, 0))) (Term.var (Sum.inr 0))) := rfl

private lemma subringFunFormula_zero (K : Type) :
    subringFunFormula K ringFunc.zero =
      (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
        (Term.equal 0 (Term.var (Sum.inr 0))) := rfl

private lemma subringFunFormula_one (K : Type) :
    subringFunFormula K ringFunc.one =
      (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
        (Term.equal 1 (Term.var (Sum.inr 0))) := rfl

/-- **Julia Robinson's algebraic-integer definability theorem**: for every algebraic number field
`K : Type`, its ring of algebraic integers `NumberField.RingOfIntegers K` is injectively
$\emptyset$-interpretable in `K` in `FirstOrder.Language.ring`. -/
public theorem injectiveEmptyInterpretable_ringOfIntegers_in_numberField
    (K : Type) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring (NumberField.RingOfIntegers K) Language.ring K := by
  let dom : Language.ring[[(∅ : Set K)]].Formula (Fin 1) :=
    (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
      (robinsonRingFormula (Module.finrank ℚ K))
  let eqF : Language.ring[[(∅ : Set K)]].Formula (Fin 1 ⊕ Fin 1) :=
    (Language.ring.lhomWithConstants (∅ : Set K)).onFormula
      (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
  have hdom : ∀ x : Fin 1 → K, dom.Realize x ↔ x 0 ∈ integralClosure ℤ K := fun x ↦ by
    rw [LHom.realize_onFormula, realize_robinsonRingFormula]
  let coord : {x : Fin 1 → K // dom.Realize x} → NumberField.RingOfIntegers K :=
    fun x ↦ ⟨x.1 0, (hdom x.1).mp x.2⟩
  let I : Interpretation Language.ring (NumberField.RingOfIntegers K) Language.ring K (∅ : Set K) :=
    Interpretation.ofAtomic 1 dom eqF coord
      (fun r ↦ ⟨⟨fun _ ↦ (r : K), (hdom _).mpr r.2⟩, Subtype.ext rfl⟩)
      (fun x y ↦ by
        simp only [eqF, LHom.realize_onFormula, Formula.realize_equal, Term.realize_var,
          Sum.elim_inl, Sum.elim_inr]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)
      (subringFunFormula K)
      (fun f x y ↦ by
        have heq_iff : ∀ r : NumberField.RingOfIntegers K, r = coord y ↔ (r : K) = y.1 0 :=
          fun r ↦ Subtype.ext_iff
        cases f with
        | add =>
          rw [subringFunFormula_add, LHom.realize_onFormula, Formula.realize_equal,
            CompatibleRing.funMap_add, heq_iff]
          simp only [realize_add, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
          rfl
        | mul =>
          rw [subringFunFormula_mul, LHom.realize_onFormula, Formula.realize_equal,
            CompatibleRing.funMap_mul, heq_iff]
          simp only [realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
          rfl
        | neg =>
          rw [subringFunFormula_neg, LHom.realize_onFormula, Formula.realize_equal,
            CompatibleRing.funMap_neg, heq_iff]
          simp only [realize_neg, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
          rfl
        | zero =>
          rw [subringFunFormula_zero, LHom.realize_onFormula, Formula.realize_equal,
            CompatibleRing.funMap_zero, heq_iff]
          simp only [realize_zero, Term.realize_var, Sum.elim_inr]
          rfl
        | one =>
          rw [subringFunFormula_one, LHom.realize_onFormula, Formula.realize_equal,
            CompatibleRing.funMap_one, heq_iff]
          simp only [realize_one, Term.realize_var, Sum.elim_inr]
          rfl)
      (fun r ↦ Empty.elim r)
      (fun r ↦ Empty.elim r)
  refine ⟨I, fun x y hxy ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  fin_cases i
  exact congrArg Subtype.val hxy

end FirstOrderEncoding

end FirstOrder.Ring
