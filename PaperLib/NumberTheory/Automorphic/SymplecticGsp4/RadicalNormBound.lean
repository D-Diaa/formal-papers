/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.LyingSatakeLift
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import Mathlib.Data.Nat.PrimeFin

import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bertrand Test-Prime Supply and Dedekind Norm Bounds for $\mathrm{GSp}_4$ Spinor Congruences

Establishes the Bertrand unramified test-prime supply, archimedean dominant-root nonvanishing,
and Dedekind ideal-norm divisibility congruence-length bounds for Ramanujan-tempered spinor Hecke
congruence families under standard Lean axioms.

## Main definitions

* `natSquarefreeRadical`: squarefree radical $\mathrm{rad}(n) =
  \prod_{p \in \mathrm{primeFactors}(n)} p$.

## Main results

* `natSquarefreeRadical_eq_prod`: characterizes `natSquarefreeRadical n` as `n.primeFactors.prod
  id`.
* `exists_bertrand_unramified_prime`: proves `2 ≤ natSquarefreeRadical (2 * N)` and produces a
  prime `q` satisfying `5 ≤ q ≤ 4 * natSquarefreeRadical (2 * N)` and `¬ (q ∣ 2 * N)` for every
  `1 ≤ N`.
* `norm_spinorCongruenceElt_bounds`: proves strict archimedean nonvanishing and upper bound
  `‖φ(spinorCongruenceElt m A ζ₁ ζ₂ q)‖ ≤ 2 * q ^ (2 * m + 2)` for unit-circle Satake-tempered
  traces at `1 ≤ m` and `5 ≤ q`.
* `prime_pow_exponent_le_of_spinor_congruence`: bounds any Dedekind prime-power congruence exponent
  `e` above any prime `ℓ` by `(q * (2 * m + 2) + 1) * [K : ℚ]`.
* `hidaCongruence_colength_le_radical_norm_bound`: multi-packet polynomial Hida congruence colength
  bound with constant `18` in `ℕ∞` in terms of `natSquarefreeRadical (2 * F.pktLevel)`,
  `2 * F.weightParam + 1`, and `(∑ i, [K_i : ℚ]) ^ 2`.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, Chapter XXII (§22.3, Bertrand's postulate).
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter I (§§5–6).
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Automorphic.SymplecticGsp4.RadicalNormBound

open CyclotomicTorsionCongruence DvrFittingTransfer IsDedekindDomain LyingSatakeLift NumberField
open SpinorHeckeFree
open scoped BigOperators NumberField

/-- Squarefree radical $\mathrm{rad}(n) = \prod_{p \in \mathrm{primeFactors}(n)} p$ (equal to $1$
at $n \in \{0, 1\}$). -/
@[expose]
def natSquarefreeRadical (n : ℕ) : ℕ :=
  n.primeFactors.prod id

/-- Characterization of `natSquarefreeRadical n` as the product over `n.primeFactors`. -/
@[simp]
theorem natSquarefreeRadical_eq_prod (n : ℕ) :
    natSquarefreeRadical n = n.primeFactors.prod id :=
  rfl

private theorem norm_unit_of_isOfFinOrder {K : Type*} [Field K] (ζ : (𝓞 K)ˣ)
    (hζ : IsOfFinOrder ζ) (φ : K →+* ℂ) :
    ‖φ (algebraMap (𝓞 K) K ζ)‖ = 1 := by
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
  have hval_pow : ((ζ : 𝓞 K) ^ n) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hn_eq, Units.val_one]
  have hmap_pow : (φ (algebraMap (𝓞 K) K ζ)) ^ n = 1 := by
    rw [← map_pow, ← map_pow, hval_pow, map_one, map_one]
  have hnorm_pow : ‖φ (algebraMap (𝓞 K) K ζ)‖ ^ n = 1 ^ n := by
    rw [← norm_pow, hmap_pow, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn_pos.ne').mp hnorm_pow

/-- For every positive level `1 ≤ N`, the squarefree radical `natSquarefreeRadical (2 * N)` is at
least `2` and Bertrand's postulate supplies an unramified prime `q` satisfying `5 ≤ q`,
`q ≤ 4 * natSquarefreeRadical (2 * N)`, and `¬ (q ∣ 2 * N)`. -/
theorem exists_bertrand_unramified_prime {N : ℕ} (hN : 1 ≤ N) :
    2 ≤ natSquarefreeRadical (2 * N) ∧
      ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ≤ 4 * natSquarefreeRadical (2 * N) ∧ ¬ (q ∣ 2 * N) := by
  have h2N_ne : 2 * N ≠ 0 := by omega
  have h2_mem : 2 ∈ (2 * N).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 N, h2N_ne⟩
  have hrad_pos : 0 < natSquarefreeRadical (2 * N) := by
    rw [natSquarefreeRadical_eq_prod]
    exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have h2_dvd : 2 ∣ natSquarefreeRadical (2 * N) := by
    rw [natSquarefreeRadical_eq_prod]
    exact Finset.dvd_prod_of_mem id h2_mem
  have h2_le_rad : 2 ≤ natSquarefreeRadical (2 * N) := Nat.le_of_dvd hrad_pos h2_dvd
  let B : ℕ := max 4 (natSquarefreeRadical (2 * N))
  have h4B : 4 ≤ B := le_max_left 4 (natSquarefreeRadical (2 * N))
  have hradB : natSquarefreeRadical (2 * N) ≤ B := le_max_right 4 (natSquarefreeRadical (2 * N))
  have hB_le : B ≤ 2 * natSquarefreeRadical (2 * N) := max_le (by omega) (by omega)
  obtain ⟨q, hq_prime, hBq, hq_le_2B⟩ :=
    Nat.exists_prime_lt_and_le_two_mul B (by omega)
  refine ⟨h2_le_rad, q, hq_prime, by omega, by omega, fun hdvd ↦ ?_⟩
  have hq_mem : q ∈ (2 * N).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, h2N_ne⟩
  have hq_dvd_rad : q ∣ natSquarefreeRadical (2 * N) := by
    rw [natSquarefreeRadical_eq_prod]
    exact Finset.dvd_prod_of_mem id hq_mem
  have hq_le_rad : q ≤ natSquarefreeRadical (2 * N) := Nat.le_of_dvd hrad_pos hq_dvd_rad
  omega

/-- At weight `1 ≤ m` and integer `5 ≤ q`, for any unit-circle Satake-tempered trace `A q ∈ 𝓞 K`,
finite-order units `ζ₁, ζ₂ ∈ (𝓞 K)ˣ`, and complex embedding `φ : K →+* ℂ`, the image of
`spinorCongruenceElt m A ζ₁ ζ₂ q` has strictly positive complex norm bounded above by
`2 * q ^ (2 * m + 2)`. -/
theorem norm_spinorCongruenceElt_bounds {K : Type*} [Field K] {m q : ℕ}
    (hm : 1 ≤ m) (hq5 : 5 ≤ q) (A : ℕ → 𝓞 K) (ζ₁ ζ₂ : (𝓞 K)ˣ)
    (hζ₁ : IsOfFinOrder ζ₁) (hζ₂ : IsOfFinOrder ζ₂) (φ : K →+* ℂ)
    (htemp : ∃ β : Fin 4 → ℂ, (∀ idx : Fin 4, ‖β idx‖ = 1) ∧
      φ (algebraMap (𝓞 K) K (A q)) = (q : ℂ) ^ (m + 1) * ∑ idx : Fin 4, β idx) :
    0 < ‖φ (algebraMap (𝓞 K) K (spinorCongruenceElt m A ζ₁ ζ₂ q))‖ ∧
      ‖φ (algebraMap (𝓞 K) K (spinorCongruenceElt m A ζ₁ ζ₂ q))‖ ≤
        2 * (q : ℝ) ^ (2 * m + 2) := by
  obtain ⟨β, hβ_norm, hAq_eq⟩ := htemp
  let z₁ : ℂ := φ (algebraMap (𝓞 K) K ζ₁)
  let z₂ : ℂ := φ (algebraMap (𝓞 K) K ζ₂)
  have hz₁ : ‖z₁‖ = 1 := norm_unit_of_isOfFinOrder ζ₁ hζ₁ φ
  have hz₂ : ‖z₂‖ = 1 := norm_unit_of_isOfFinOrder ζ₂ hζ₂ φ
  have hsum_β : ‖∑ idx : Fin 4, β idx‖ ≤ 4 := by
    calc ‖∑ idx : Fin 4, β idx‖
        ≤ ∑ idx : Fin 4, ‖β idx‖ := norm_sum_le Finset.univ β
      _ = ∑ _idx : Fin 4, (1 : ℝ) := Finset.sum_congr rfl fun idx _ ↦ hβ_norm idx
      _ = 4 := by norm_num
  have hq_norm : ‖(q : ℂ)‖ = (q : ℝ) := Complex.norm_natCast q
  have hAq_le : ‖φ (algebraMap (𝓞 K) K (A q))‖ ≤ 4 * (q : ℝ) ^ (m + 1) := by
    rw [hAq_eq, norm_mul, norm_pow, hq_norm]
    have hq_pow_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (m + 1) := by positivity
    nlinarith
  have hδ_eq : spinorCongruenceElt m A ζ₁ ζ₂ q =
      A q - ((q : 𝓞 K) ^ (2 * m + 2) * (ζ₁ : 𝓞 K) * (ζ₂ : 𝓞 K) +
        (q : 𝓞 K) ^ (2 * m + 1) * (ζ₂ : 𝓞 K) + (q : 𝓞 K) * (ζ₁ : 𝓞 K) + 1) :=
    rfl
  let dom : ℂ := (q : ℂ) ^ (2 * m + 2) * z₁ * z₂
  let rem : ℂ :=
    φ (algebraMap (𝓞 K) K (A q)) - ((q : ℂ) ^ (2 * m + 1) * z₂ + (q : ℂ) * z₁ + 1)
  have hmap_δ :
      φ (algebraMap (𝓞 K) K (spinorCongruenceElt m A ζ₁ ζ₂ q)) = rem - dom := by
    rw [hδ_eq]
    simp only [rem, dom, z₁, z₂, map_sub, map_add, map_mul, map_pow, map_natCast, map_one]
    ring
  have hdom_norm : ‖dom‖ = (q : ℝ) ^ (2 * m + 2) := by
    dsimp only [dom]
    rw [norm_mul, norm_mul, norm_pow, hq_norm, hz₁, hz₂, mul_one, mul_one]
  have ht1 : ‖(q : ℂ) ^ (2 * m + 1) * z₂‖ = (q : ℝ) ^ (2 * m + 1) := by
    rw [norm_mul, norm_pow, hq_norm, hz₂, mul_one]
  have ht2 : ‖(q : ℂ) * z₁‖ = (q : ℝ) := by
    rw [norm_mul, hq_norm, hz₁, mul_one]
  have hrem_le : ‖rem‖ ≤ 4 * (q : ℝ) ^ (m + 1) + (q : ℝ) ^ (2 * m + 1) + (q : ℝ) + 1 := by
    have h1 : ‖rem‖ ≤
        ‖φ (algebraMap (𝓞 K) K (A q))‖ + ‖(q : ℂ) ^ (2 * m + 1) * z₂ + (q : ℂ) * z₁ + 1‖ :=
      norm_sub_le _ _
    have h2 : ‖(q : ℂ) ^ (2 * m + 1) * z₂ + (q : ℂ) * z₁ + 1‖ ≤
        ‖(q : ℂ) ^ (2 * m + 1) * z₂ + (q : ℂ) * z₁‖ + ‖(1 : ℂ)‖ :=
      norm_add_le _ _
    have h3 : ‖(q : ℂ) ^ (2 * m + 1) * z₂ + (q : ℂ) * z₁‖ ≤
        ‖(q : ℂ) ^ (2 * m + 1) * z₂‖ + ‖(q : ℂ) * z₁‖ :=
      norm_add_le _ _
    rw [norm_one] at h2
    rw [ht1, ht2] at h3
    linarith
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hm_le_2m : m + 1 ≤ 2 * m := by omega
  have hpow_m : (q : ℝ) ^ (m + 1) ≤ (q : ℝ) ^ (2 * m) := pow_le_pow_right₀ hq_ge1 hm_le_2m
  have hpow_2m1 : (q : ℝ) ^ (2 * m + 1) = (q : ℝ) ^ (2 * m) * (q : ℝ) :=
    pow_succ (q : ℝ) (2 * m)
  have hpow_2m_pos : (0 : ℝ) < (q : ℝ) ^ (2 * m) := by positivity
  have h4q_lt : 4 * (q : ℝ) ^ (m + 1) < (q : ℝ) ^ (2 * m + 1) := by nlinarith
  have h1_le_2m1 : 1 ≤ 2 * m + 1 := by omega
  have hq_le_pow : (q : ℝ) ≤ (q : ℝ) ^ (2 * m + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hq_ge1 h1_le_2m1
  have hone_le_pow : (1 : ℝ) ≤ (q : ℝ) ^ (2 * m + 1) := one_le_pow₀ hq_ge1
  have hpow_2m2 : (q : ℝ) ^ (2 * m + 2) = (q : ℝ) ^ (2 * m + 1) * (q : ℝ) :=
    pow_succ (q : ℝ) (2 * m + 1)
  have hpow_2m1_pos : (0 : ℝ) < (q : ℝ) ^ (2 * m + 1) := by positivity
  have hrem_lt_dom : ‖rem‖ < (q : ℝ) ^ (2 * m + 2) := by nlinarith
  have htri_low : ‖dom‖ ≤ ‖rem - dom‖ + ‖rem‖ := by
    have heq : dom = rem - (rem - dom) := by ring
    calc ‖dom‖ = ‖rem - (rem - dom)‖ := congrArg norm heq
      _ ≤ ‖rem‖ + ‖rem - dom‖ := norm_sub_le _ _
      _ = ‖rem - dom‖ + ‖rem‖ := add_comm _ _
  have htri_high : ‖rem - dom‖ ≤ ‖rem‖ + ‖dom‖ := norm_sub_le _ _
  rw [hmap_δ]
  exact ⟨by linarith, by linarith⟩

/-- Dedekind ideal-norm divisibility bound: if `spinorCongruenceElt m A ζ₁ ζ₂ q ∈ 𝔭 ^ e` at a
height-one prime `𝔭` above a prime `ℓ` in a number field `K`, with `m ≥ 1`, `q ≥ 5`, finite-order
units `ζ₁, ζ₂ ∈ (𝓞 K)ˣ`, and unit-circle Satake-tempered trace `A q`, then
`e ≤ (q * (2 * m + 2) + 1) * [K : ℚ]`. -/
theorem prime_pow_exponent_le_of_spinor_congruence {K : Type*} [Field K] [NumberField K]
    {ℓ m q e : ℕ} [hℓ : Fact ℓ.Prime] (hm : 1 ≤ m) (hq5 : 5 ≤ q)
    (A : ℕ → 𝓞 K) (𝔭 : HeightOneSpectrum (𝓞 K)) (hℓ𝔭 : (ℓ : 𝓞 K) ∈ 𝔭.asIdeal)
    (ζ₁ ζ₂ : (𝓞 K)ˣ) (hζ₁ : IsOfFinOrder ζ₁) (hζ₂ : IsOfFinOrder ζ₂)
    (htemp : ∀ φ : K →+* ℂ, ∃ β : Fin 4 → ℂ, (∀ idx : Fin 4, ‖β idx‖ = 1) ∧
      φ (algebraMap (𝓞 K) K (A q)) = (q : ℂ) ^ (m + 1) * ∑ idx : Fin 4, β idx)
    (hmem : spinorCongruenceElt m A ζ₁ ζ₂ q ∈ 𝔭.asIdeal ^ e) :
    e ≤ (q * (2 * m + 2) + 1) * Module.finrank ℚ K := by
  classical
  let δ : 𝓞 K := spinorCongruenceElt m A ζ₁ ζ₂ q
  have hτ : ∀ τ : K →ₐ[ℚ] ℂ,
      0 < ‖τ (δ : K)‖ ∧ ‖τ (δ : K)‖ ≤ ((2 * q ^ (2 * m + 2) : ℕ) : ℝ) := by
    intro τ
    obtain ⟨hpos, hle⟩ :=
      norm_spinorCongruenceElt_bounds hm hq5 A ζ₁ ζ₂ hζ₁ hζ₂ τ.toRingHom (htemp τ.toRingHom)
    have hcoe : τ.toRingHom (algebraMap (𝓞 K) K δ) = τ (δ : K) := rfl
    rw [hcoe] at hpos hle
    refine ⟨hpos, le_trans hle ?_⟩
    push_cast
    exact le_rfl
  have hprod_eq : algebraMap ℚ ℂ (Algebra.norm ℚ (δ : K)) = ∏ τ : K →ₐ[ℚ] ℂ, τ (δ : K) :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ (δ : K)
  have hcast_eq : ((Algebra.norm ℤ δ : ℤ) : ℂ) = ∏ τ : K →ₐ[ℚ] ℂ, τ (δ : K) := by
    rw [← hprod_eq, ← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast]
  have hnorm_int : ‖((Algebra.norm ℤ δ : ℤ) : ℂ)‖ = (Ideal.absNorm (Ideal.span {δ}) : ℝ) := by
    rw [Ideal.absNorm_span_singleton, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  have habs_prod : (Ideal.absNorm (Ideal.span {δ}) : ℝ) = ∏ τ : K →ₐ[ℚ] ℂ, ‖τ (δ : K)‖ := by
    rw [← hnorm_int, hcast_eq, norm_prod]
  have habs_pos_r : (0 : ℝ) < (Ideal.absNorm (Ideal.span {δ}) : ℝ) := by
    rw [habs_prod]
    exact Finset.prod_pos fun τ _ ↦ (hτ τ).1
  have habs_pos : 0 < Ideal.absNorm (Ideal.span {δ}) := Nat.cast_pos.mp habs_pos_r
  have habs_le_r :
      (Ideal.absNorm (Ideal.span {δ}) : ℝ) ≤
        (((2 * q ^ (2 * m + 2)) ^ Module.finrank ℚ K : ℕ) : ℝ) := by
    rw [habs_prod]
    calc ∏ τ : K →ₐ[ℚ] ℂ, ‖τ (δ : K)‖
        ≤ ∏ _τ : K →ₐ[ℚ] ℂ, ((2 * q ^ (2 * m + 2) : ℕ) : ℝ) := by
          have hfin_prod : ∀ s : Finset (K →ₐ[ℚ] ℂ),
              (0 ≤ ∏ τ ∈ s, ‖τ (δ : K)‖) ∧
                (∏ τ ∈ s, ‖τ (δ : K)‖ ≤ ∏ _τ ∈ s, ((2 * q ^ (2 * m + 2) : ℕ) : ℝ)) := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              refine ⟨mul_nonneg (norm_nonneg _) ih.1, ?_⟩
              exact mul_le_mul (hτ a).2 ih.2 ih.1 (by positivity)
          exact (hfin_prod Finset.univ).2
      _ = ((2 * q ^ (2 * m + 2) : ℕ) : ℝ) ^ Fintype.card (K →ₐ[ℚ] ℂ) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = (((2 * q ^ (2 * m + 2)) ^ Module.finrank ℚ K : ℕ) : ℝ) := by
          rw [AlgHom.card ℚ K ℂ, Nat.cast_pow]
  have habs_le :
      Ideal.absNorm (Ideal.span {δ}) ≤ (2 * q ^ (2 * m + 2)) ^ Module.finrank ℚ K :=
    Nat.cast_le.mp habs_le_r
  have hdvd_ℓ : Ideal.absNorm 𝔭.asIdeal ∣ Ideal.absNorm (Ideal.span {(ℓ : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hℓ𝔭)
  rw [Ideal.absNorm_span_natCast] at hdvd_ℓ
  obtain ⟨f, _, hf_eq⟩ := (Nat.dvd_prime_pow hℓ.out).mp hdvd_ℓ
  have hne1 : Ideal.absNorm 𝔭.asIdeal ≠ 1 :=
    mt Ideal.absNorm_eq_one_iff.mp 𝔭.isPrime.ne_top
  have hf_pos : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with rfl | hpos
    · rw [pow_zero] at hf_eq
      exact absurd hf_eq hne1
    · exact hpos
  have hℓ_le_norm : ℓ ≤ Ideal.absNorm 𝔭.asIdeal := by
    rw [hf_eq]
    simpa only [pow_one] using Nat.pow_le_pow_right hℓ.out.pos hf_pos
  have hdvd_δ : Ideal.absNorm (𝔭.asIdeal ^ e) ∣ Ideal.absNorm (Ideal.span {δ}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [map_pow] at hdvd_δ
  have hpow_le_abs : (Ideal.absNorm 𝔭.asIdeal) ^ e ≤ Ideal.absNorm (Ideal.span {δ}) :=
    Nat.le_of_dvd habs_pos hdvd_δ
  have h2_ℓ : 2 ≤ ℓ := hℓ.out.two_le
  have h2_le_norm : 2 ≤ Ideal.absNorm 𝔭.asIdeal := by omega
  have h2_pow_le : 2 ^ e ≤ (Ideal.absNorm 𝔭.asIdeal) ^ e := Nat.pow_le_pow_left h2_le_norm e
  have hq_le_2pow : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
  have hbase_le : 2 * q ^ (2 * m + 2) ≤ 2 ^ (q * (2 * m + 2) + 1) := by
    calc 2 * q ^ (2 * m + 2)
        ≤ 2 * (2 ^ q) ^ (2 * m + 2) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq_le_2pow (2 * m + 2))
      _ = 2 * 2 ^ (q * (2 * m + 2)) := by rw [← pow_mul]
      _ = 2 ^ (q * (2 * m + 2) + 1) := by rw [← pow_succ']
  have hrhs_le :
      (2 * q ^ (2 * m + 2)) ^ Module.finrank ℚ K ≤
        2 ^ ((q * (2 * m + 2) + 1) * Module.finrank ℚ K) := by
    calc (2 * q ^ (2 * m + 2)) ^ Module.finrank ℚ K
        ≤ (2 ^ (q * (2 * m + 2) + 1)) ^ Module.finrank ℚ K :=
          Nat.pow_le_pow_left hbase_le (Module.finrank ℚ K)
      _ = 2 ^ ((q * (2 * m + 2) + 1) * Module.finrank ℚ K) := by rw [← pow_mul]
  have h2_final : 2 ^ e ≤ 2 ^ ((q * (2 * m + 2) + 1) * Module.finrank ℚ K) :=
    le_trans h2_pow_le (le_trans hpow_le_abs (le_trans habs_le hrhs_le))
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2_final

/-- Bertrand test-prime supply, archimedean dominant-root nonvanishing, and Dedekind ideal-norm
divisibility bound `len : ℕ∞` polynomially with sharp constant `18` in
`natSquarefreeRadical (2 * F.pktLevel)`, `2 * F.weightParam + 1`, and `(∑ i, [K_i : ℚ]) ^ 2` for
any tempered subdirect spinor Hecke congruence family. -/
theorem hidaCongruence_colength_le_radical_norm_bound {𝒪 𝕋 : Type*} [CommRing 𝒪] [CommRing 𝕋]
    [Algebra 𝒪 𝕋] {ℓ rDvr : ℕ} {len : ℕ∞} [Fact ℓ.Prime] (lam : 𝕋 →ₐ[𝒪] 𝒪)
    (F : SpinorPacketFamily) :
    1 ≤ F.pktLevel → 1 ≤ F.weightParam →
    IsTemperedSpinorFamily F →
    IsSubdirectSpinorHecke ℓ rDvr lam F →
    len ≤ 2 * Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) →
      len < ⊤ ∧
      len ≤ ((18 * rDvr * natSquarefreeRadical (2 * F.pktLevel) * (2 * F.weightParam + 1) *
        (∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i)) ^ 2 : ℕ) : ℕ∞) := by
  intro hN hm htemp hsub hlen
  rcases htemp with ⟨hfin, hsat⟩
  rcases hsub with ⟨_, _, _, 𝔭, m_exp, hlen_hida, hpkt⟩
  obtain ⟨h2_rad, q, hq_prime, hq5, hq_le_4R, hqN⟩ := exists_bertrand_unramified_prime hN
  let C : ℕ := 9 * natSquarefreeRadical (2 * F.pktLevel) * (2 * F.weightParam + 1)
  have hC_bound : q * (2 * F.weightParam + 2) + 1 ≤ C := by
    have h2m2 : 2 * F.weightParam + 2 ≤ (2 * F.weightParam + 1) * 2 := by omega
    have hmul1 : q * (2 * F.weightParam + 2) ≤
        (4 * natSquarefreeRadical (2 * F.pktLevel)) * ((2 * F.weightParam + 1) * 2) :=
      Nat.mul_le_mul hq_le_4R h2m2
    have h1_le : 1 ≤ natSquarefreeRadical (2 * F.pktLevel) * (2 * F.weightParam + 1) :=
      Nat.mul_pos (by omega) (by omega)
    dsimp only [C]
    nlinarith
  have hexp_le : ∀ i : Fin F.numPkts,
      m_exp i ≤ C * Module.finrank ℚ (F.coeffField i) := by
    intro i
    let _ : FiniteDimensional ℚ (F.coeffField i) := hfin i
    let _ : NumberField (F.coeffField i) := NumberField.mk
    obtain ⟨hℓ𝔭, hcong⟩ := hpkt i
    obtain ⟨ζ₁, ζ₂, hζ₁, hζ₂, hmem⟩ := hcong hq_prime hqN
    have hexp_q := prime_pow_exponent_le_of_spinor_congruence hm hq5
      (F.spinorTrace i) (𝔭 i) hℓ𝔭 ζ₁ ζ₂ hζ₁ hζ₂
      (fun φ ↦ by
        obtain ⟨β, _, hβ_norm, hAq⟩ := hsat i φ hq_prime hqN
        exact ⟨β, hβ_norm, hAq⟩)
      hmem
    exact le_trans hexp_q (Nat.mul_le_mul_right _ hC_bound)
  let d : Fin F.numPkts → ℕ := fun i ↦ Module.finrank ℚ (F.coeffField i)
  have hsum_le :
      (∑ i : Fin F.numPkts, d i * m_exp i) ≤ C * (∑ i : Fin F.numPkts, d i) ^ 2 := by
    calc ∑ i : Fin F.numPkts, d i * m_exp i
        ≤ ∑ i : Fin F.numPkts, d i * (C * d i) :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (d i) (hexp_le i)
      _ = C * ∑ i : Fin F.numPkts, d i * d i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ C * (∑ i : Fin F.numPkts, d i) ^ 2 := by
          refine Nat.mul_le_mul_left C ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left (d i) ?_
          exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) hi
  have hlen_18 :
      len ≤ ((18 * rDvr * natSquarefreeRadical (2 * F.pktLevel) * (2 * F.weightParam + 1) *
        (∑ i : Fin F.numPkts, d i) ^ 2 : ℕ) : ℕ∞) := by
    calc len
        ≤ 2 * Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) := hlen
      _ ≤ ((2 : ℕ) : ℕ∞) * ((rDvr * ∑ i : Fin F.numPkts, d i * m_exp i : ℕ) : ℕ∞) :=
          mul_le_mul_right hlen_hida 2
      _ = ((2 * (rDvr * ∑ i : Fin F.numPkts, d i * m_exp i) : ℕ) : ℕ∞) :=
          (Nat.cast_mul 2 _).symm
      _ ≤ ((2 * (rDvr * (C * (∑ i : Fin F.numPkts, d i) ^ 2)) : ℕ) : ℕ∞) :=
          ENat.natCast_le_natCast.mpr (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left rDvr hsum_le))
      _ = ((18 * rDvr * natSquarefreeRadical (2 * F.pktLevel) * (2 * F.weightParam + 1) *
            (∑ i : Fin F.numPkts, d i) ^ 2 : ℕ) : ℕ∞) := by
          refine congrArg Nat.cast ?_
          dsimp only [C]
          ring
  exact ⟨lt_of_le_of_lt hlen_18 (ENat.natCast_lt_top _), hlen_18⟩

end PaperLib.NumberTheory.Automorphic.SymplecticGsp4.RadicalNormBound

end
