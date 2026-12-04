/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.LiminfLimsup
public import PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatioCore1
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeightsCore1

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import PaperLib.NumberTheory.PrimeCounting.NthPrimeAsymptotic
import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.DistributionBridge
import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.SimplexDiscretization

/-!
# Maynard–Tao Bounded Prime Gaps

This module combines the continuous-to-discrete variational approximation
(`PaperLib.NumberTheory.Sieve.MaynardTaoFdn.SimplexDiscretization`) and the grid-weighted
multidimensional Selberg sieve (`PaperLib.NumberTheory.Sieve.MaynardTaoFdn.DistributionBridge`)
to establish the Maynard–Tao Bounded Prime Gaps Theorem and explicit finite prime-cluster bounds
under standard Lean axioms.

## Main definitions

- `nthPrimeGap`: the `m`-step prime gap `Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n`.
- `primeShiftTuple`: canonical injective admissible `k`-tuple of consecutive primes starting at
  the `k`-th prime (`Nat.nth Nat.Prime (k + i.val)`).
- `polymath8bShift50`: the explicit narrow admissible `50`-tuple of diameter `246`.

## Main results

- `admissible_prime_clusters_of_distribution_level`: master criterion yielding infinitely many
  `(m + 1)`-prime translates of any injective admissible `k`-tuple whenever
  `Nat.HasPrimeDistributionLevel θ` holds (`0 < θ < 1`) and `2 * m < θ * maynardSup k`.
- `admissible_prime_clusters_of_four_mul_lt_maynardSup`, `admissible_prime_clusters_of_le_half`,
  `infinite_admissible_prime_clusters_of_four_mul_lt_maynardSup`: unconditional prime-cluster
  theorems at `θ = 1 / 2` when `4 * m < maynardSup k`.
- `admissible_prime_clusters_of_elliottHalberstam`: conditional prime-cluster theorem under
  `ElliottHalberstamConjecture` when `2 * m < maynardSup k`.
- `maynard_tao_bounded_prime_gaps`, `maynard_tao_liminf_prime_gaps_lt_top`,
  `maynard_tao_explicit_prime_gaps_bound`: unconditional bounded gaps between primes and the
  explicit `O(m^3 exp(4 m))` bound.
- `maynard_tao_explicit_cluster_k_thousand`, `maynard_tao_liminf_gap_le_prime_thousand`:
  unconditional explicit prime clusters at `k = 1000`.
- `polymath8b_fifty_clusters_of_level`, `polymath8b_fifty_prime_gap_le_246_of_level`,
  `polymath8b_fifty_prime_gap_le_246_of_elliottHalberstam`: `246` prime-gap bounds from `k = 50`.

## References

- J. Maynard, *Small gaps between primes*, Ann. of Math. **181** (2015), no. 1, 383–413,
  DOI `10.4007/annals.2015.181.1.7`.
- D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many
  primes*, Res. Math. Sci. **1** (2014), Article 12, DOI `10.1186/s40687-014-0012-7`.
-/

public section

namespace PaperLib.NumberTheory.Sieve.MaynardTaoFdn.BoundedPrimeGaps

open Filter
open PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights
open PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MaynardSimplexRatio
open PaperLib.NumberTheory.Sieve.MaynardTaoFdn.SimplexDiscretization
open PaperLib.NumberTheory.Sieve.MaynardTaoFdn.DistributionBridge

/-! ### Prime Gaps and Canonical Admissible Tuples -/

/-- The `m`-step prime gap `p_{n+m} - p_n` (zero-indexed, `p_0 = 2`). -/
@[expose] noncomputable def nthPrimeGap (m n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n

/-- Definitional unfolding lemma for `nthPrimeGap`. -/
theorem nthPrimeGap_def (m n : ℕ) :
    nthPrimeGap m n = Nat.nth Nat.Prime (n + m) - Nat.nth Nat.Prime n :=
  rfl

/-- The `0`-step prime gap vanishes identically. -/
@[simp, grind =]
theorem nthPrimeGap_zero (n : ℕ) : nthPrimeGap 0 n = 0 := by
  simp [nthPrimeGap]

/-- Every `1`-step prime gap above `p_0 = 2` is at least `2`. -/
theorem nthPrimeGap_ge_two {n : ℕ} (hn : 1 ≤ n) : 2 ≤ nthPrimeGap 1 n := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : (Nat.nth Nat.Prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hq : (Nat.nth Nat.Prime (n + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)
  have hp_gt : 2 < Nat.nth Nat.Prime n := by
    simpa [Nat.nth_prime_zero_eq_two] using hmono (by omega : 0 < n)
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) := hmono (Nat.lt_succ_self n)
  have hp_odd : Odd (Nat.nth Nat.Prime n) := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd (Nat.nth Nat.Prime (n + 1)) := hq.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨a, ha⟩
  rcases hq_odd with ⟨b, hb⟩
  rw [nthPrimeGap_def]
  omega

/-- Canonical admissible `k`-tuple of consecutive primes `p_{k}, p_{k+1}, ..., p_{2k-1}`. -/
@[expose] noncomputable def primeShiftTuple (k : ℕ) : Fin k → ℕ :=
  fun i => Nat.nth Nat.Prime (k + i.val)

/-- Definitional unfolding lemma for `primeShiftTuple`. -/
theorem primeShiftTuple_def (k : ℕ) :
    primeShiftTuple k = fun i : Fin k => Nat.nth Nat.Prime (k + i.val) :=
  rfl

/-- `primeShiftTuple k` is strictly increasing. -/
theorem strictMono_primeShiftTuple (k : ℕ) : StrictMono (primeShiftTuple k) := by
  intro i j hij
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left hij k)

/-- `primeShiftTuple k` is injective. -/
theorem injective_primeShiftTuple (k : ℕ) : Function.Injective (primeShiftTuple k) :=
  (strictMono_primeShiftTuple k).injective

private lemma add_two_le_nth_prime (j : ℕ) : j + 2 ≤ Nat.nth Nat.Prime j := by
  induction j with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ j ih =>
    have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
    omega

/-- For every `k`, `primeShiftTuple k` is prime-admissible. -/
theorem isAdmissibleTuple_primeShiftTuple (k : ℕ) : IsAdmissibleTuple (primeShiftTuple k) := by
  rw [isAdmissibleTuple_iff_card_image_lt]
  intro p hp
  by_cases hpk : p ≤ k
  · have : NeZero p := ⟨hp.ne_zero⟩
    set s : Finset (ZMod p) :=
      Finset.univ.image (fun i : Fin k => (primeShiftTuple k i : ZMod p))
    have h0 : (0 : ZMod p) ∉ s := by
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have hdvd : p ∣ primeShiftTuple k i := (ZMod.natCast_eq_zero_iff _ p).mp hi
      have hpr : (primeShiftTuple k i).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + i.val)
      have heq : primeShiftTuple k i = p := (hpr.dvd_iff_eq hp.ne_one).mp hdvd
      have hge : k + 2 ≤ primeShiftTuple k i := by
        have h1 : k + 2 ≤ Nat.nth Nat.Prime k := add_two_le_nth_prime k
        have h2 : Nat.nth Nat.Prime k ≤ primeShiftTuple k i :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right k i.val)
        omega
      omega
    have hss : s ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun h_eq => h0 (h_eq ▸ Finset.mem_univ _)
    simpa [ZMod.card] using Finset.card_lt_card hss
  · have hlt : k < p := Nat.lt_of_not_ge hpk
    calc
      (Finset.univ.image (fun i : Fin k => (primeShiftTuple k i : ZMod p))).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
      _ < p := hlt

/-- Explicit narrow admissible `50`-tuple of diameter `246` (Polymath 2014). -/
def polymath8bShift50 : Fin 50 → ℕ :=
  ![0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 72, 78, 86, 90,
    96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 176,
    180, 182, 186, 188, 198, 200, 210, 212, 216, 218, 230, 240, 242, 246]

private lemma strictMono_polymath8bShift50 : StrictMono polymath8bShift50 :=
  Fin.strictMono_iff_lt_succ.mpr (by decide)

/-- `polymath8bShift50` is injective. -/
theorem injective_polymath8bShift50 : Function.Injective polymath8bShift50 :=
  strictMono_polymath8bShift50.injective

/-- Every entry of `polymath8bShift50` is at most `246`. -/
theorem polymath8bShift50_le_246 : ∀ i : Fin 50, polymath8bShift50 i ≤ 246 := by
  decide

private def polymath8bWitnessList : List (ℕ × ℕ) :=
  [(2, 1), (3, 2), (5, 1), (7, 4), (11, 6), (13, 12), (17, 10), (19, 3),
   (23, 1), (29, 4), (31, 16), (37, 14), (41, 1), (43, 2), (47, 7)]

private lemma polymath8b_small_primes_check :
    ∀ p ∈ (Finset.range 51).filter Nat.Prime,
      ∃ x ∈ polymath8bWitnessList,
        x.fst = p ∧ ∀ i : Fin 50, ¬ p ∣ (x.snd + polymath8bShift50 i) := by
  decide

/-- `polymath8bShift50` is prime-admissible. -/
theorem isAdmissibleTuple_polymath8bShift50 : IsAdmissibleTuple polymath8bShift50 := by
  intro p hp
  by_cases hp50 : p ≤ 50
  · have hmem : p ∈ (Finset.range 51).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    rcases polymath8b_small_primes_check p hmem with ⟨x, _, _, hx⟩
    exact ⟨x.snd, hx⟩
  · have hlt : 50 < p := Nat.lt_of_not_ge hp50
    have hcard :
        (Finset.univ.image (fun i : Fin 50 => (polymath8bShift50 i : ZMod p))).card < p := by
      calc
        (Finset.univ.image (fun i : Fin 50 => (polymath8bShift50 i : ZMod p))).card
            ≤ (Finset.univ : Finset (Fin 50)).card := Finset.card_image_le
        _ = 50 := Finset.card_fin 50
        _ < p := hlt
    have : NeZero p := ⟨hp.ne_zero⟩
    set s : Finset (ZMod p) :=
      Finset.univ.image (fun i : Fin 50 => (polymath8bShift50 i : ZMod p))
    have hex : ∃ x : ZMod p, x ∉ s := by
      by_contra h_all
      push Not at h_all
      have h_eq : s = Finset.univ := Finset.eq_univ_iff_forall.mpr h_all
      rw [h_eq, Finset.card_univ, ZMod.card] at hcard
      exact lt_irrefl p hcard
    rcases hex with ⟨x, hx⟩
    refine ⟨(-x).val, fun i hi => hx ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val] at hi
    have hxi : (polymath8bShift50 i : ZMod p) = x := by
      calc
        (polymath8bShift50 i : ZMod p) = x + (-x + (polymath8bShift50 i : ZMod p)) := by ring
        _ = x + 0 := by rw [hi]
        _ = x := add_zero x
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi⟩

/-! ### Master Prime-Cluster Criterion -/

/-- **Master Maynard–Tao prime-cluster criterion**: if `Nat.HasPrimeDistributionLevel θ` holds
with `0 < θ < 1` and `2 * m < θ * maynardSup k` (`k ≥ 2`, `m ≥ 1`), then every injective
admissible `k`-tuple `h` produces arbitrarily large `n` with at least `m + 1` primes among
`{n + h i}`. -/
theorem admissible_prime_clusters_of_distribution_level
    {k m : ℕ} {θ : ℝ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlev : Nat.HasPrimeDistributionLevel θ)
    (hM : 2 * (m : ℝ) < θ * maynardSup k)
    {h : Fin k → ℕ} (hinj : Function.Injective h) (hadm : IsAdmissibleTuple h) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      m + 1 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd : 1 ≤ d := by omega
  let lam : ℝ := (2 * (m : ℝ) / θ + maynardSup (d + 1)) / 2
  have hdiv_lt : 2 * (m : ℝ) / θ < maynardSup (d + 1) := (div_lt_iff₀ hθ0).mpr (by linarith)
  have hdiv_lt_lam : 2 * (m : ℝ) / θ < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < maynardSup (d + 1) := by dsimp [lam]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlam_pos : 0 < lam := lt_trans (div_pos (by positivity) hθ0) hdiv_lt_lam
  let θ' : ℝ := (2 * (m : ℝ) / lam + θ) / 2
  have h2m_lt_lam_θ : 2 * (m : ℝ) / lam < θ := by
    rw [div_lt_iff₀ hlam_pos]
    calc
      2 * (m : ℝ) = (2 * (m : ℝ) / θ) * θ := by field_simp
      _ < lam * θ := mul_lt_mul_of_pos_right hdiv_lt_lam hθ0
      _ = θ * lam := mul_comm _ _
  have h2m_div_lt_θ' : 2 * (m : ℝ) / lam < θ' := by dsimp [θ']; linarith
  have hθ'_lt : θ' < θ := by dsimp [θ']; linarith
  have hθ'0 : 0 < θ' := lt_trans (div_pos (by positivity) hlam_pos) h2m_div_lt_θ'
  have hm_lt_ratio : (m : ℝ) < (θ' / 2) * lam := by
    have hmul : 2 * (m : ℝ) < θ' * lam := (div_lt_iff₀ hlam_pos).mp h2m_div_lt_θ'
    linarith
  obtain ⟨A, hA, c, hc_sym, hI_pos, hdisc⟩ :=
    exists_symmetric_grid_table_of_lt_maynardSup hd hlam_lt
  rcases (isSymmetricGridTable_def (d + 1) A c).mp hc_sym with ⟨hc_bounds, hc_supp_d, hc_symm⟩
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hdisc_m :
      (m : ℝ) * discreteIntegralI (d + 1) A c <
        (θ' / 2) * (((d + 1 : ℕ) : ℝ) * discreteIntegralJ d A c) := by
    calc
      (m : ℝ) * discreteIntegralI (d + 1) A c
          < ((θ' / 2) * lam) * discreteIntegralI (d + 1) A c :=
        mul_lt_mul_of_pos_right hm_lt_ratio hI_pos
      _ = (θ' / 2) * (lam * discreteIntegralI (d + 1) A c) := by ring
      _ < (θ' / 2) * (((d + 1 : ℕ) : ℝ) * discreteIntegralJ d A c) :=
        mul_lt_mul_of_pos_left hdisc (by positivity)
  have hratio :
      (m : ℝ) * (A : ℝ) *
          (∑ a ∈ (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range A)).filter
            (fun a => ∑ i : Fin (d + 1), (a i + 1) ≤ A), (c a) ^ 2) <
        (θ' / 2) * ((d + 1 : ℕ) : ℝ) *
          ∑ a' ∈ Fintype.piFinset (fun _ : Fin d => Finset.range A),
            (∑ r₀ ∈ Finset.range A, c (Fin.snoc a' r₀)) ^ 2 := by
    have hpow := mul_lt_mul_of_pos_left hdisc_m (pow_pos hA_pos (d + 2))
    rw [discreteIntegralI_def, discreteIntegralJ_def, discreteSimplex_def] at hpow
    have hpow_ne : (A : ℝ) ≠ 0 := hA_pos.ne'
    have hLHS :
        (A : ℝ) ^ (d + 2) * ((m : ℝ) * (((A : ℝ) ^ (d + 1))⁻¹ *
            ∑ a ∈ (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range A)).filter
              (fun a => ∑ i : Fin (d + 1), (a i + 1) ≤ A), (c a) ^ 2)) =
          (m : ℝ) * (A : ℝ) *
            ∑ a ∈ (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range A)).filter
              (fun a => ∑ i : Fin (d + 1), (a i + 1) ≤ A), (c a) ^ 2 := by
      have hpow_split : (A : ℝ) ^ (d + 2) = (A : ℝ) ^ (d + 1) * (A : ℝ) := by ring
      rw [hpow_split]
      field_simp [hpow_ne]
    have hRHS :
        (A : ℝ) ^ (d + 2) * ((θ' / 2) * (((d + 1 : ℕ) : ℝ) * (((A : ℝ) ^ (d + 2))⁻¹ *
            ∑ a' ∈ Fintype.piFinset (fun _ : Fin d => Finset.range A),
              (∑ r₀ ∈ Finset.range A, c (Fin.snoc a' r₀)) ^ 2))) =
          (θ' / 2) * ((d + 1 : ℕ) : ℝ) *
            ∑ a' ∈ Fintype.piFinset (fun _ : Fin d => Finset.range A),
              (∑ r₀ ∈ Finset.range A, c (Fin.snoc a' r₀)) ^ 2 := by
      field_simp [hpow_ne]
    linarith
  have hc_supp : ∀ a, ¬ (∑ i : Fin (d + 1), (a i + 1) ≤ A) → c a = 0 := by
    intro a ha
    apply hc_supp_d
    rw [mem_discreteSimplex_iff]
    exact fun hmem => ha hmem.right
  exact sieve_prime_clusters_of_grid_table hd hm hA hθ'0 hθ'_lt hθ1.le hlev
    hc_bounds hc_supp hc_symm hratio hinj hadm

/-- **Unconditional Maynard–Tao prime-cluster criterion at `θ = 1 / 2`**: whenever
`4 * m < maynardSup k` (`k ≥ 2`, `m ≥ 1`), every injective admissible `k`-tuple `h` produces
arbitrarily large `n` with at least `m + 1` primes among `{n + h i}`. -/
theorem admissible_prime_clusters_of_four_mul_lt_maynardSup
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hM : 4 * (m : ℝ) < maynardSup k)
    {h : Fin k → ℕ} (hinj : Function.Injective h) (hadm : IsAdmissibleTuple h) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      m + 1 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsup_pos : 0 < maynardSup k := lt_trans (by positivity) hM
  let θ : ℝ := (2 * (m : ℝ) / maynardSup k + 1 / 2) / 2
  have hdiv : 2 * (m : ℝ) / maynardSup k < 1 / 2 := (div_lt_iff₀ hsup_pos).mpr (by linarith)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ_half : θ < 1 / 2 := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := lt_trans hθ_half (by norm_num)
  have hdiv_lt_θ : 2 * (m : ℝ) / maynardSup k < θ := by dsimp [θ]; linarith
  have hM' : 2 * (m : ℝ) < θ * maynardSup k := (div_lt_iff₀ hsup_pos).mp hdiv_lt_θ
  exact admissible_prime_clusters_of_distribution_level hk hm hθ0 hθ1
    (hasPrimeDistributionLevel_of_lt_half hθ_half) hM' hinj hadm

/-- **Unconditional prime-cluster criterion for `θ ≤ 1 / 2`**: if `0 < θ ≤ 1 / 2` and
`2 * m < θ * maynardSup k`, then unconditionally every injective admissible `k`-tuple `h`
produces arbitrarily large `n` with at least `m + 1` primes among `{n + h i}`. -/
theorem admissible_prime_clusters_of_le_half
    {k m : ℕ} {θ : ℝ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (hM : 2 * (m : ℝ) < θ * maynardSup k)
    {h : Fin k → ℕ} (hinj : Function.Injective h) (hadm : IsAdmissibleTuple h) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      m + 1 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsup_pos : 0 < maynardSup k := by
    by_contra hle
    push Not at hle
    have : θ * maynardSup k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0.le hle
    linarith
  have hM4 : 4 * (m : ℝ) < maynardSup k := by
    have hmul : θ * maynardSup k ≤ (1 / 2) * maynardSup k :=
      mul_le_mul_of_nonneg_right hθ hsup_pos.le
    linarith
  exact admissible_prime_clusters_of_four_mul_lt_maynardSup hk hm hM4 hinj hadm

private lemma infinite_of_forall_le {P : ℕ → Prop} (hP : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P n) :
    Set.Infinite {n : ℕ | P n} := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, hPn⟩ := hP (N + 1)
  exact ⟨n, hPn, by omega⟩

/-- **Unconditional infinite prime clusters**: whenever `4 * m < maynardSup k` (`k ≥ 2`, `m ≥ 1`),
infinitely many `n` have at least `m + 1` primes among `{n + h i}`. -/
theorem infinite_admissible_prime_clusters_of_four_mul_lt_maynardSup
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hM : 4 * (m : ℝ) < maynardSup k)
    {h : Fin k → ℕ} (hinj : Function.Injective h) (hadm : IsAdmissibleTuple h) :
    Set.Infinite {n : ℕ | m + 1 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card} :=
  infinite_of_forall_le (admissible_prime_clusters_of_four_mul_lt_maynardSup hk hm hM hinj hadm)

/-- **Conditional prime-cluster criterion under Elliott–Halberstam**: under
`ElliottHalberstamConjecture`, whenever `2 * m < maynardSup k` (`k ≥ 2`, `m ≥ 1`), every
injective admissible `k`-tuple `h` produces arbitrarily large `n` with at least `m + 1` primes
among `{n + h i}`. -/
theorem admissible_prime_clusters_of_elliottHalberstam
    (hEH : ElliottHalberstamConjecture) {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hM : 2 * (m : ℝ) < maynardSup k)
    {h : Fin k → ℕ} (hinj : Function.Injective h) (hadm : IsAdmissibleTuple h) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      m + 1 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsup_pos : 0 < maynardSup k := lt_trans (by positivity) hM
  let θ : ℝ := (2 * (m : ℝ) / maynardSup k + 1) / 2
  have hdiv : 2 * (m : ℝ) / maynardSup k < 1 := (div_lt_iff₀ hsup_pos).mpr (by linarith)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hdiv_lt_θ : 2 * (m : ℝ) / maynardSup k < θ := by dsimp [θ]; linarith
  have hM' : 2 * (m : ℝ) < θ * maynardSup k := (div_lt_iff₀ hsup_pos).mp hdiv_lt_θ
  exact admissible_prime_clusters_of_distribution_level hk hm hθ0 hθ1 (hEH.level hθ1) hM' hinj hadm

/-! ### Bounded Prime Gaps and Explicit Quantitative Bounds -/

/-- Translating infinitely many `(m + 1)`-prime clusters in a bounded injective tuple `h`
(`a ≤ h i ≤ b`) into infinitely many `m`-step prime gaps `nthPrimeGap m n ≤ b - a`. -/
theorem exists_prime_gap_le_of_admissible_clusters
    {k m a b : ℕ} {h : Fin k → ℕ} (hinj : Function.Injective h)
    (hbounds : ∀ i : Fin k, a ≤ h i ∧ h i ≤ b)
    (hclust : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      m + 1 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ nthPrimeGap m n ≤ b - a := by
  intro N
  obtain ⟨n, hn, hcard⟩ := hclust (Nat.nth Nat.Prime N)
  set S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => (n + h i).Prime)
  set P : Finset ℕ := S.image (fun i => n + h i)
  have hP_card : m + 1 ≤ P.card := by
    have hinj_n : Function.Injective (fun i : Fin k => n + h i) :=
      fun i j hij => hinj (Nat.add_left_cancel hij)
    simpa [P, Finset.card_image_of_injective _ hinj_n] using hcard
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  let p₀ : ℕ := P.min' hP_ne
  have hp₀_mem : p₀ ∈ P := Finset.min'_mem P hP_ne
  have hp₀_prime : p₀.Prime := by
    rcases Finset.mem_image.mp hp₀_mem with ⟨i₀, hi₀S, hi₀_eq⟩
    rw [← hi₀_eq]
    exact (Finset.mem_filter.mp hi₀S).right
  have hp₀_ge : n + a ≤ p₀ := by
    rcases Finset.mem_image.mp hp₀_mem with ⟨i₀, _, hi₀_eq⟩
    rw [← hi₀_eq]
    exact Nat.add_le_add_left (hbounds i₀).left n
  have hP_le : ∀ p ∈ P, p₀ ≤ p ∧ p ≤ p₀ + (b - a) := by
    intro p hp
    refine ⟨Finset.min'_le P p hp, ?_⟩
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    have hi_le : n + h i ≤ n + b := Nat.add_le_add_left (hbounds i).right n
    have hab : a ≤ b := le_trans (hbounds i).left (hbounds i).right
    omega
  set J : Finset ℕ := P.image (Nat.count Nat.Prime)
  have hP_inj_count :
      ∀ p ∈ P, ∀ q ∈ P, Nat.count Nat.Prime p = Nat.count Nat.Prime q → p = q := by
    intro p hp q hq hEq
    rcases Finset.mem_image.mp hp with ⟨ip, hipS, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨iq, hiqS, rfl⟩
    have hp_pr : (n + h ip).Prime := (Finset.mem_filter.mp hipS).right
    have hq_pr : (n + h iq).Prime := (Finset.mem_filter.mp hiqS).right
    calc
      n + h ip = Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h ip)) := (Nat.nth_count hp_pr).symm
      _ = Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h iq)) := by rw [hEq]
      _ = n + h iq := Nat.nth_count hq_pr
  have hJ_card : m + 1 ≤ J.card := by
    simpa [J, Finset.card_image_of_injOn hP_inj_count] using hP_card
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  let j₀ : ℕ := Nat.count Nat.Prime p₀
  let jₘ : ℕ := J.max' hJ_ne
  have hj₀_nth : Nat.nth Nat.Prime j₀ = p₀ := Nat.nth_count hp₀_prime
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hN_le_j₀ : N ≤ j₀ := by
    rw [← hmono.le_iff_le, hj₀_nth]
    omega
  have hJ_sub : J ⊆ Finset.Icc j₀ jₘ := by
    intro j hj
    refine Finset.mem_Icc.mpr ⟨?_, Finset.le_max' J j hj⟩
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨ip, hipS, rfl⟩
    have hp_pr : (n + h ip).Prime := (Finset.mem_filter.mp hipS).right
    rw [← hmono.le_iff_le, hj₀_nth, Nat.nth_count hp_pr]
    exact (hP_le (n + h ip) hp).left
  have hj₀_m_le : j₀ + m ≤ jₘ := by
    have hsub_card : J.card ≤ (Finset.Icc j₀ jₘ).card := Finset.card_le_card hJ_sub
    rw [Nat.card_Icc] at hsub_card
    omega
  have hjₘ_mem : jₘ ∈ J := Finset.max'_mem J hJ_ne
  rcases Finset.mem_image.mp hjₘ_mem with ⟨pₘ, hpₘP, hpₘ_eq⟩
  have hpₘ_prime : pₘ.Prime := by
    rcases Finset.mem_image.mp hpₘP with ⟨im, himS, rfl⟩
    exact (Finset.mem_filter.mp himS).right
  have hjₘ_nth : Nat.nth Nat.Prime jₘ = pₘ := by
    rw [← hpₘ_eq, Nat.nth_count hpₘ_prime]
  refine ⟨j₀, hN_le_j₀, ?_⟩
  rw [nthPrimeGap_def, hj₀_nth]
  have hnth_le : Nat.nth Nat.Prime (j₀ + m) ≤ pₘ := by
    rw [← hjₘ_nth]
    exact hmono.monotone hj₀_m_le
  have hpₘ_le : pₘ ≤ p₀ + (b - a) := (hP_le pₘ hpₘP).right
  omega

/-- Translating infinitely many `(m + 1)`-prime clusters in a bounded injective tuple `h`
(`a ≤ h i ≤ b`) into `liminf_{n → ∞} nthPrimeGap m n ≤ b - a` in `ENat`. -/
theorem liminf_nthPrimeGap_le_of_admissible_clusters
    {k m a b : ℕ} {h : Fin k → ℕ} (hinj : Function.Injective h)
    (hbounds : ∀ i : Fin k, a ≤ h i ∧ h i ≤ b)
    (hclust : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      m + 1 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card) :
    Filter.liminf (fun n : ℕ => (nthPrimeGap m n : ENat)) Filter.atTop ≤ ((b - a : ℕ) : ENat) := by
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, (nthPrimeGap m n : ENat) ≤ ((b - a : ℕ) : ENat) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hgap⟩ := exists_prime_gap_le_of_admissible_clusters hinj hbounds hclust N
    exact ⟨n, hn, Nat.cast_le.mpr hgap⟩
  exact Filter.liminf_le_of_frequently_le hfreq

/-- **Maynard–Tao Bounded Prime Gaps Theorem** (unconditional): for every `m ≥ 1`, there exists
`B : ℕ` such that `nthPrimeGap m n ≤ B` for infinitely many `n`. -/
theorem maynard_tao_bounded_prime_gaps {m : ℕ} (hm : 1 ≤ m) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ nthPrimeGap m n ≤ B := by
  let X : ℝ := (100000 : ℝ) * (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ))
  let k : ℕ := ⌈X⌉₊
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp_ge : (1 : ℝ) ≤ Real.exp (4 * (m : ℝ)) := Real.one_le_exp (by positivity)
  have hX_ge : ((100000 : ℕ) : ℝ) ≤ X := by
    dsimp [X]
    have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hmul : (1 : ℝ) ≤ (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ)) := by nlinarith
    nlinarith
  have hk_ge : 100000 ≤ k := by simpa using Nat.ceil_mono hX_ge
  have hk2 : 2 ≤ k := by omega
  have hM : 4 * (m : ℝ) < maynardSup k := maynardSup_gt_four_mul_of_ge hm le_rfl
  have hclust := admissible_prime_clusters_of_four_mul_lt_maynardSup hk2 hm hM
    (injective_primeShiftTuple k) (isAdmissibleTuple_primeShiftTuple k)
  have hbounds : ∀ i : Fin k, 0 ≤ primeShiftTuple k i ∧
      primeShiftTuple k i ≤ Nat.nth Nat.Prime (2 * k - 1) := by
    intro i
    refine ⟨Nat.zero_le _, ?_⟩
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  exact ⟨Nat.nth Nat.Prime (2 * k - 1) - 0,
    exists_prime_gap_le_of_admissible_clusters (injective_primeShiftTuple k) hbounds hclust⟩

/-- **Maynard–Tao finite `liminf` theorem** (unconditional): for every `m ≥ 1`,
`Filter.liminf (fun n => (nthPrimeGap m n : ENat)) Filter.atTop < ⊤`. -/
theorem maynard_tao_liminf_prime_gaps_lt_top {m : ℕ} (hm : 1 ≤ m) :
    Filter.liminf (fun n : ℕ => (nthPrimeGap m n : ENat)) Filter.atTop < ⊤ := by
  obtain ⟨B, hB⟩ := maynard_tao_bounded_prime_gaps hm
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, (nthPrimeGap m n : ENat) ≤ (B : ENat) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hgap⟩ := hB N
    exact ⟨n, hn, Nat.cast_le.mpr hgap⟩
  exact lt_of_le_of_lt (Filter.liminf_le_of_frequently_le hfreq) (WithTop.coe_lt_top B)

private lemma exists_nth_prime_le_mul_log :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ j : ℕ,
      (Nat.nth Nat.Prime j : ℝ) ≤ C₁ * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) := by
  have heq := PaperLib.Nat.nth_prime_zero_indexed_isEquivalent_mul_log
  have hev := heq.bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨J₀, hJ₀⟩ := hev
  let J : ℕ := max J₀ 2
  have hlog_pos : ∀ j : ℕ, 0 < ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) := by
    intro j
    have hj1 : (1 : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < j + 2)
    exact mul_pos (by linarith) (Real.log_pos hj1)
  let M₀ : ℝ := ∑ j ∈ Finset.range J,
    (Nat.nth Nat.Prime j : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))
  refine ⟨max 2 M₀, by positivity, fun j => ?_⟩
  by_cases hj : j < J
  · have hmem : j ∈ Finset.range J := Finset.mem_range.mpr hj
    have hle_sum :
        (Nat.nth Nat.Prime j : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) ≤ M₀ :=
      Finset.single_le_sum
        (f := fun i =>
          (Nat.nth Nat.Prime i : ℝ) / (((i + 2 : ℕ) : ℝ) * Real.log ((i + 2 : ℕ) : ℝ)))
        (fun i _ => div_nonneg (Nat.cast_nonneg _) (hlog_pos i).le) hmem
    have hle_C :
        (Nat.nth Nat.Prime j : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) ≤
          max 2 M₀ :=
      le_trans hle_sum (le_max_right 2 M₀)
    have hmul := (div_le_iff₀ (hlog_pos j)).mp hle_C
    exact hmul.trans_eq (mul_assoc _ _ _).symm
  · have hj_ge : J ≤ j := Nat.le_of_not_lt hj
    have hjJ₀ : J₀ ≤ j := le_trans (le_max_left J₀ 2) hj_ge
    have hj2 : 2 ≤ j := le_trans (le_max_right J₀ 2) hj_ge
    have hbd := hJ₀ j hjJ₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbd
    change |(Nat.nth Nat.Prime j : ℝ) - (j : ℝ) * Real.log (j : ℝ)| ≤
      1 * |(j : ℝ) * Real.log (j : ℝ)| at hbd
    have hj_pos : (0 : ℝ) ≤ (j : ℝ) * Real.log (j : ℝ) := by
      have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
      exact mul_nonneg (by positivity) (Real.log_pos hj1).le
    have hp_le : (Nat.nth Nat.Prime j : ℝ) ≤ 2 * ((j : ℝ) * Real.log (j : ℝ)) := by
      have h1 : (Nat.nth Nat.Prime j : ℝ) - (j : ℝ) * Real.log (j : ℝ) ≤
          |(Nat.nth Nat.Prime j : ℝ) - (j : ℝ) * Real.log (j : ℝ)| := le_abs_self _
      have h2 : |(j : ℝ) * Real.log (j : ℝ)| = (j : ℝ) * Real.log (j : ℝ) := abs_of_nonneg hj_pos
      linarith
    have hmono_mul :
        (j : ℝ) * Real.log (j : ℝ) ≤ ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) := by
      have hj_pos' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hle_r : (j : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + 2)
      have hle_log : Real.log (j : ℝ) ≤ Real.log ((j + 2 : ℕ) : ℝ) :=
        Real.log_le_log hj_pos' hle_r
      have hj_log_nn : 0 ≤ Real.log (j : ℝ) := by
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        exact Real.log_nonneg hj1
      exact mul_le_mul hle_r hle_log hj_log_nn (by positivity)
    have hC2 : (2 : ℝ) ≤ max 2 M₀ := le_max_left 2 M₀
    have h2 : 2 * ((j : ℝ) * Real.log (j : ℝ)) ≤
        max 2 M₀ * (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by
      calc
        2 * ((j : ℝ) * Real.log (j : ℝ))
            ≤ 2 * (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by linarith
        _ ≤ max 2 M₀ * (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hC2 (hlog_pos j).le
    exact (hp_le.trans h2).trans_eq (mul_assoc _ _ _).symm

/-- **Maynard–Tao explicit prime-gap bound** (Maynard 2015, Theorem 1.1): unconditionally under
standard Lean axioms, there exists an absolute constant `C > 0` such that for all `m ≥ 1` and
`N`, there is `n ≥ N` with `nthPrimeGap m n ≤ C * m^3 * exp(4 * m)`. -/
theorem maynard_tao_explicit_prime_gaps_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (nthPrimeGap m n : ℝ) ≤ C * (m : ℝ) ^ 3 * Real.exp (4 * (m : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_nth_prime_le_mul_log
  refine ⟨4 * 100000 * 400006 * C₁, by positivity, fun {m} hm N => ?_⟩
  let X : ℝ := (100000 : ℝ) * (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ))
  let k : ℕ := ⌈X⌉₊
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp_ge : (1 : ℝ) ≤ Real.exp (4 * (m : ℝ)) := Real.one_le_exp (by positivity)
  have hX_ge : ((100000 : ℕ) : ℝ) ≤ X := by
    dsimp [X]
    have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hmul : (1 : ℝ) ≤ (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ)) := by nlinarith
    nlinarith
  have hk_ge : 100000 ≤ k := by simpa using Nat.ceil_mono hX_ge
  have hk2 : 2 ≤ k := by omega
  have hM : 4 * (m : ℝ) < maynardSup k := maynardSup_gt_four_mul_of_ge hm le_rfl
  have hclust := admissible_prime_clusters_of_four_mul_lt_maynardSup hk2 hm hM
    (injective_primeShiftTuple k) (isAdmissibleTuple_primeShiftTuple k)
  have hbounds : ∀ i : Fin k, 0 ≤ primeShiftTuple k i ∧
      primeShiftTuple k i ≤ Nat.nth Nat.Prime (2 * k - 1) := by
    intro i
    refine ⟨Nat.zero_le _, ?_⟩
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  obtain ⟨n, hnN, hgap⟩ :=
    exists_prime_gap_le_of_admissible_clusters (injective_primeShiftTuple k) hbounds hclust N
  refine ⟨n, hnN, ?_⟩
  have hk_lt : (k : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2k1_eq : ((2 * k - 1 + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
    rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega]
    push_cast
    ring
  have h2k1_le : 2 * (k : ℝ) + 1 ≤ 4 * X := by
    have hX100 : (100000 : ℝ) ≤ X := by simpa using hX_ge
    linarith
  have h2k1_pos : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hlog_bd : Real.log (2 * (k : ℝ) + 1) ≤ 400006 * (m : ℝ) := by
    have hlog1 : Real.log (2 * (k : ℝ) + 1) ≤ Real.log (4 * X) :=
      Real.log_le_log h2k1_pos h2k1_le
    have hX_eq : 4 * X = 400000 * (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ)) := by
      dsimp [X]; ring
    have hlog400 : Real.log (400000 : ℝ) ≤ 400000 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 400000 by norm_num)
      linarith
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos hm_pos
      linarith
    have hlog400_le_m : Real.log (400000 : ℝ) ≤ 400000 * (m : ℝ) := by nlinarith
    calc
      Real.log (2 * (k : ℝ) + 1) ≤ Real.log (4 * X) := hlog1
      _ = Real.log (400000 * (m : ℝ) ^ 2 * Real.exp (4 * (m : ℝ))) := by rw [hX_eq]
      _ = Real.log 400000 + 2 * Real.log (m : ℝ) + 4 * (m : ℝ) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
            Real.log_mul (by norm_num) (pow_ne_zero 2 hm_pos.ne'), Real.log_pow]
          push_cast
          ring
      _ ≤ 400006 * (m : ℝ) := by linarith
  have hnth_bd : (Nat.nth Nat.Prime (2 * k - 1) : ℝ) ≤
      (4 * 100000 * 400006 * C₁) * (m : ℝ) ^ 3 * Real.exp (4 * (m : ℝ)) := by
    have h1 := hC₁ (2 * k - 1)
    rw [h2k1_eq] at h1
    have hlog_nn : 0 ≤ Real.log (2 * (k : ℝ) + 1) := by
      refine Real.log_nonneg ?_
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have h2 : C₁ * (2 * (k : ℝ) + 1) * Real.log (2 * (k : ℝ) + 1) ≤
        C₁ * (4 * X) * (400006 * (m : ℝ)) := by
      have ha : C₁ * (2 * (k : ℝ) + 1) ≤ C₁ * (4 * X) :=
        mul_le_mul_of_nonneg_left h2k1_le hC₁_pos.le
      calc
        C₁ * (2 * (k : ℝ) + 1) * Real.log (2 * (k : ℝ) + 1)
            ≤ C₁ * (4 * X) * Real.log (2 * (k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right ha hlog_nn
        _ ≤ C₁ * (4 * X) * (400006 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
    have h3 : C₁ * (4 * X) * (400006 * (m : ℝ)) =
        (4 * 100000 * 400006 * C₁) * (m : ℝ) ^ 3 * Real.exp (4 * (m : ℝ)) := by
      dsimp [X]; ring
    linarith
  have hgap_r : (nthPrimeGap m n : ℝ) ≤ (Nat.nth Nat.Prime (2 * k - 1) : ℝ) := by
    exact_mod_cast le_trans hgap (Nat.sub_le _ 0)
  exact le_trans hgap_r hnth_bd

/-! ### Explicit Finite-Tuple Bounds (`k = 1000` and `k = 50`) -/

/-- **Unconditional `k = 1000` prime-cluster theorem**: every injective admissible `1000`-tuple
has infinitely many translates containing at least `2` primes. -/
theorem maynard_tao_explicit_cluster_k_thousand
    {h : Fin 1000 → ℕ} (hinj : Function.Injective h) (hadm : IsAdmissibleTuple h) :
    Set.Infinite {n : ℕ | 2 ≤ (Finset.univ.filter (fun i : Fin 1000 => (n + h i).Prime)).card} :=
  infinite_admissible_prime_clusters_of_four_mul_lt_maynardSup (by decide) le_rfl
    (by simpa using maynardSup_thousand_gt_four) hinj hadm

/-- **Unconditional `k = 1000` prime-gap bound**:
`liminf_{n → ∞} (p_{n+1} - p_n) ≤ p_{1999} - p_{1000}` in `ENat`. -/
theorem maynard_tao_liminf_gap_le_prime_thousand :
    Filter.liminf (fun n : ℕ => (nthPrimeGap 1 n : ENat)) Filter.atTop ≤
      ((Nat.nth Nat.Prime 1999 - Nat.nth Nat.Prime 1000 : ℕ) : ENat) := by
  have hclust := admissible_prime_clusters_of_four_mul_lt_maynardSup (k := 1000) (m := 1)
    (by decide) le_rfl (by simpa using maynardSup_thousand_gt_four)
    (injective_primeShiftTuple 1000) (isAdmissibleTuple_primeShiftTuple 1000)
  have hbounds : ∀ i : Fin 1000,
      Nat.nth Nat.Prime 1000 ≤ primeShiftTuple 1000 i ∧
        primeShiftTuple 1000 i ≤ Nat.nth Nat.Prime 1999 := by
    intro i
    have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    exact ⟨hmono (by omega), hmono (by omega)⟩
  exact liminf_nthPrimeGap_le_of_admissible_clusters
    (injective_primeShiftTuple 1000) hbounds hclust

/-- **Polymath8b `k = 50` prime-cluster criterion**: under `Nat.HasPrimeDistributionLevel θ`
with `2 / 3 ≤ θ < 1`, every injective admissible `50`-tuple yields infinitely many `2`-prime
translates. -/
theorem polymath8b_fifty_clusters_of_level
    {θ : ℝ} (hθ_ge : 2 / 3 ≤ θ) (hθ1 : θ < 1) (hlev : Nat.HasPrimeDistributionLevel θ)
    {h : Fin 50 → ℕ} (hinj : Function.Injective h) (hadm : IsAdmissibleTuple h) :
    Set.Infinite {n : ℕ | 2 ≤ (Finset.univ.filter (fun i : Fin 50 => (n + h i).Prime)).card} := by
  have hθ0 : 0 < θ := by linarith
  have hM : 2 * ((1 : ℕ) : ℝ) < θ * maynardSup 50 := by
    have h50 : (3 : ℝ) < maynardSup 50 := maynardSup_fifty_gt_three
    have hmul : (2 / 3 : ℝ) * 3 < θ * maynardSup 50 :=
      mul_lt_mul' hθ_ge h50 (by norm_num) hθ0
    calc
      2 * ((1 : ℕ) : ℝ) = (2 / 3 : ℝ) * 3 := by norm_num
      _ < θ * maynardSup 50 := hmul
  exact infinite_of_forall_le
    (admissible_prime_clusters_of_distribution_level (by decide) le_rfl hθ0 hθ1 hlev hM hinj hadm)

/-- Under `Nat.HasPrimeDistributionLevel θ` (`2 / 3 ≤ θ < 1`), there exist arbitrarily large `n`
with `nthPrimeGap 1 n ≤ 246`. -/
theorem polymath8b_fifty_exists_prime_gap_le_246_of_level
    {θ : ℝ} (hθ_ge : 2 / 3 ≤ θ) (hθ1 : θ < 1) (hlev : Nat.HasPrimeDistributionLevel θ) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ nthPrimeGap 1 n ≤ 246 := by
  have hθ0 : 0 < θ := by linarith
  have hM : 2 * ((1 : ℕ) : ℝ) < θ * maynardSup 50 := by
    have h50 : (3 : ℝ) < maynardSup 50 := maynardSup_fifty_gt_three
    have hmul : (2 / 3 : ℝ) * 3 < θ * maynardSup 50 :=
      mul_lt_mul' hθ_ge h50 (by norm_num) hθ0
    calc
      2 * ((1 : ℕ) : ℝ) = (2 / 3 : ℝ) * 3 := by norm_num
      _ < θ * maynardSup 50 := hmul
  have hclust := admissible_prime_clusters_of_distribution_level (by decide) le_rfl hθ0 hθ1 hlev hM
    injective_polymath8bShift50 isAdmissibleTuple_polymath8bShift50
  have hbounds : ∀ i : Fin 50, 0 ≤ polymath8bShift50 i ∧ polymath8bShift50 i ≤ 246 :=
    fun i => ⟨Nat.zero_le _, polymath8bShift50_le_246 i⟩
  simpa using exists_prime_gap_le_of_admissible_clusters injective_polymath8bShift50 hbounds hclust

/-- **Polymath8b `246` prime-gap bound under distribution level**: under
`Nat.HasPrimeDistributionLevel θ` with `2 / 3 ≤ θ < 1`,
`liminf_{n → ∞} (p_{n+1} - p_n) ≤ 246` in `ENat`. -/
theorem polymath8b_fifty_prime_gap_le_246_of_level
    {θ : ℝ} (hθ_ge : 2 / 3 ≤ θ) (hθ1 : θ < 1) (hlev : Nat.HasPrimeDistributionLevel θ) :
    Filter.liminf (fun n : ℕ => (nthPrimeGap 1 n : ENat)) Filter.atTop ≤ (246 : ENat) := by
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, (nthPrimeGap 1 n : ENat) ≤ (246 : ENat) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hgap⟩ := polymath8b_fifty_exists_prime_gap_le_246_of_level hθ_ge hθ1 hlev N
    exact ⟨n, hn, Nat.cast_le.mpr hgap⟩
  exact Filter.liminf_le_of_frequently_le hfreq

/-- Under `ElliottHalberstamConjecture`, there exist arbitrarily large `n` with
`nthPrimeGap 1 n ≤ 246`. -/
theorem polymath8b_fifty_exists_prime_gap_le_246_of_elliottHalberstam
    (hEH : ElliottHalberstamConjecture) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ nthPrimeGap 1 n ≤ 246 :=
  polymath8b_fifty_exists_prime_gap_le_246_of_level
    (θ := 3 / 4) (by norm_num) (by norm_num) (hEH.level (by norm_num))

/-- **Polymath8b `246` prime-gap bound under Elliott–Halberstam**: under
`ElliottHalberstamConjecture`, `liminf_{n → ∞} (p_{n+1} - p_n) ≤ 246` in `ENat`. -/
theorem polymath8b_fifty_prime_gap_le_246_of_elliottHalberstam
    (hEH : ElliottHalberstamConjecture) :
    Filter.liminf (fun n : ℕ => (nthPrimeGap 1 n : ENat)) Filter.atTop ≤ (246 : ENat) :=
  polymath8b_fifty_prime_gap_le_246_of_level
    (θ := 3 / 4) (by norm_num) (by norm_num) (hEH.level (by norm_num))

/-! ### Sharpness and Non-Vacuity Witnesses -/

/-- Sharpness of admissibility: the consecutive `2`-tuple `![0, 1]` is not admissible
(modulo `p = 2`). -/
theorem not_isAdmissibleTuple_zero_one : ¬ IsAdmissibleTuple ![0, 1] := by
  intro hadm
  obtain ⟨a, ha⟩ := hadm 2 Nat.prime_two
  have h0 := ha 0
  have h1 := ha 1
  simp at h0 h1
  omega

private example :
    Function.Injective (primeShiftTuple 50) ∧ IsAdmissibleTuple (primeShiftTuple 50) ∧
      Function.Injective polymath8bShift50 ∧ IsAdmissibleTuple polymath8bShift50 ∧
      ∃ n : ℕ, 0 ≤ n ∧
        2 ≤ (Finset.univ.filter (fun i : Fin 1000 => (n + primeShiftTuple 1000 i).Prime)).card :=
  ⟨injective_primeShiftTuple 50, isAdmissibleTuple_primeShiftTuple 50,
    injective_polymath8bShift50, isAdmissibleTuple_polymath8bShift50,
    admissible_prime_clusters_of_four_mul_lt_maynardSup (by decide) le_rfl
      (by simpa using maynardSup_thousand_gt_four)
      (injective_primeShiftTuple 1000) (isAdmissibleTuple_primeShiftTuple 1000) 0⟩

end PaperLib.NumberTheory.Sieve.MaynardTaoFdn.BoundedPrimeGaps
