module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.KamekoSquaring

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Minimal Spikes, Singer's Theorem, and Cross-Rank Hit Conjectures

This module introduces spikes and minimal spikes in `MvPolynomial (Fin k) (ZMod 2)`, proves their
existence and uniqueness whenever Peterson's condition `(n + k).popcount ≤ k` holds together with
Singer's minimal spike hit theorem, and formulates Kameko's hit dimension conjecture and Sum's
generic spike conjecture along with complete unconditional rank-`0` and rank-`1` dimension formulas.

## Main declarations

- `AlgebraicTopology.spikeMonomial`, `AlgebraicTopology.IsSpikeMonomial`,
  `AlgebraicTopology.IsMinimalSpikeExponents`, `AlgebraicTopology.IsMinimalSpikeMonomial`: spikes
  and minimal spikes in `MvPolynomial (Fin k) (ZMod 2)`.
- `AlgebraicTopology.minimalSpike_length_eq_steenrodBeta`,
  `AlgebraicTopology.exists_unique_minimalSpikeMonomial`,
  `AlgebraicTopology.singer_minimal_spike_mem_mvHitSubmodule`: length identity `τ₀(z) = β(n)`,
  existence and uniqueness of minimal spikes, and Singer's minimal spike theorem.
- `AlgebraicTopology.KamekoHitDimensionConjecture`, `AlgebraicTopology.sumGenericSpikeDegree`,
  `AlgebraicTopology.SumGenericSpikeConjecture`,
  `AlgebraicTopology.finrank_mvHitIndecomposables_zero`,
  `AlgebraicTopology.finrank_mvHitIndecomposables_fin_one`,
  `AlgebraicTopology.kamekoHitDimensionConjecture_zero`,
  `AlgebraicTopology.kamekoHitDimensionConjecture_one`,
  `AlgebraicTopology.sumGenericSpikeConjecture_one`: cross-rank conjectures and rank-`0`/`1`
  solutions.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Part 1: Spikes, Minimal Spikes, and Singer's Minimal Spike Theorem -/

section MinimalSpikesAndSinger

private lemma finsupp_degree_eq_sum_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    d.degree = ∑ j : σ, d j := by
  rw [DFunLike.congr_fun Finsupp.degree_eq_weight_one d, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp

private lemma monomial_one_eq_prod_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    MvPolynomial.monomial d (1 : ZMod 2) =
      ∏ i : σ, (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) ^ d i := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- Spike exponent tuple `z(s) : Fin k →₀ ℕ` with `j`-th exponent `2 ^ s j - 1`. -/
noncomputable def spikeMonomial {k : ℕ} (s : Fin k → ℕ) : Fin k →₀ ℕ :=
  ∑ j : Fin k, Finsupp.single j (2 ^ s j - 1)

/-- Evaluation of `spikeMonomial s` at `j : Fin k`. -/
@[simp, grind =]
theorem spikeMonomial_apply {k : ℕ} (s : Fin k → ℕ) (j : Fin k) :
    spikeMonomial s j = 2 ^ s j - 1 := by
  simp only [spikeMonomial, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Predicate that `d : Fin k →₀ ℕ` is a spike (`d j = 2 ^ s_j - 1` for all `j`). -/
def IsSpikeMonomial {k : ℕ} (d : Fin k →₀ ℕ) : Prop :=
  ∃ s : Fin k → ℕ, d = spikeMonomial s

/-- Every `spikeMonomial s` satisfies `IsSpikeMonomial`. -/
theorem isSpikeMonomial_spikeMonomial {k : ℕ} (s : Fin k → ℕ) :
    IsSpikeMonomial (spikeMonomial s) :=
  ⟨s, rfl⟩

/-- Minimal spike exponent ordering (`s_0 > s_1 > ... > s_{r-2} ≥ s_{r-1} > 0`, `s_j = 0` for
`j ≥ r`). -/
def IsMinimalSpikeExponents {k : ℕ} (s : Fin k → ℕ) : Prop :=
  ∃ r ≤ k,
    (∀ j : Fin k, j.1 < r ↔ 0 < s j) ∧
    (∀ i j : Fin k, i.1 < j.1 → j.1 + 1 < r → s j < s i) ∧
    (∀ i j : Fin k, i.1 ≤ j.1 → j.1 < r → s j ≤ s i)

/-- Predicate that `d : Fin k →₀ ℕ` is a minimal spike (`d = spikeMonomial s` with
`IsMinimalSpikeExponents s`). -/
def IsMinimalSpikeMonomial {k : ℕ} (d : Fin k →₀ ℕ) : Prop :=
  ∃ s : Fin k → ℕ, IsMinimalSpikeExponents s ∧ d = spikeMonomial s

private lemma spikeMonomial_injective {k : ℕ} :
    Function.Injective (spikeMonomial (k := k)) := by
  intro s₁ s₂ h
  funext j
  have hj := DFunLike.congr_fun h j
  rw [spikeMonomial_apply, spikeMonomial_apply] at hj
  have hpow : 2 ^ s₁ j = 2 ^ s₂ j := by
    have := Nat.two_pow_pos (s₁ j)
    have := Nat.two_pow_pos (s₂ j)
    omega
  exact Nat.pow_right_injective (by decide : 1 < 2) hpow

private lemma popcount_mul_two_pow_add_two_pow_sub_one (q : ℕ) :
    ∀ u : ℕ, (q * 2 ^ u + (2 ^ u - 1)).popcount = q.popcount + u
  | 0 => by simp
  | u + 1 => by
    have hsplit : q * 2 ^ (u + 1) + (2 ^ (u + 1) - 1) =
        2 * (q * 2 ^ u + (2 ^ u - 1)) + 1 := by
      rw [pow_succ', ← mul_assoc, mul_comm q 2, mul_assoc]
      have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      omega
    rw [hsplit, Nat.popcount_two_mul_add_one, popcount_mul_two_pow_add_two_pow_sub_one q u]
    omega

private lemma fin_filter_lt_succ {k m : ℕ} (hmk : m + 1 ≤ k) :
    Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
      insert (⟨m, hmk⟩ : Fin k) (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma card_fin_filter_lt {k : ℕ} :
    ∀ {m : ℕ}, m ≤ k → (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)).card = m
  | 0, _ => by
    have hempty : Finset.univ.filter (fun j : Fin k ↦ j.1 < 0) = ∅ := by ext j; simp
    rw [hempty, Finset.card_empty]
  | m + 1, hmk => by
    rw [fin_filter_lt_succ hmk, Finset.card_insert_of_notMem (by simp),
      card_fin_filter_lt (by omega)]

private lemma popcount_sum_filter_strictAnti_two_pow {k : ℕ} :
    ∀ (m : ℕ), m ≤ k → ∀ (f : Fin k → ℕ),
      (∀ i j : Fin k, i.1 < j.1 → j.1 < m → f j < f i) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), 2 ^ f j).popcount = m
  | 0, _, _, _ => by
    have hempty : Finset.univ.filter (fun j : Fin k ↦ j.1 < 0) = ∅ := by ext j; simp
    rw [hempty, Finset.sum_empty, Nat.popcount_zero]
  | m + 1, hmk, f, hanti => by
    rw [fin_filter_lt_succ hmk, Finset.sum_insert (by simp)]
    let jm : Fin k := ⟨m, hmk⟩
    let u := f jm
    have hgt : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), u + 1 ≤ f j := fun j hj ↦ by
      have hjm : j.1 < m := (Finset.mem_filter.mp hj).2
      exact hanti j jm hjm (by dsimp [jm]; omega)
    have hfac : 2 ^ u + (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), 2 ^ f j) =
        2 ^ u * (2 * (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m),
          2 ^ (f j - (u + 1))) + 1) := by
      have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), 2 ^ f j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m),
            2 ^ u * (2 * 2 ^ (f j - (u + 1))) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hsub : f j = u + 1 + (f j - (u + 1)) := by have := hgt j hj; omega
        conv_lhs => rw [hsub, pow_add, pow_succ]
        ring
      rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hfac, Nat.popcount_two_pow_mul, Nat.popcount_two_mul_add_one,
      popcount_sum_filter_strictAnti_two_pow m (by omega) (fun j ↦ f j - (u + 1))
        fun i j hij hjm ↦ by
          have h1 := hanti i j hij (by omega)
          have h2 : u + 1 ≤ f j := hanti j jm hjm (by dsimp [jm]; omega)
          omega]

private lemma popcount_sum_two_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, 2 ^ f i).popcount ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    calc
      (2 ^ f x + ∑ i ∈ s', 2 ^ f i).popcount
        ≤ (2 ^ f x).popcount + (∑ i ∈ s', 2 ^ f i).popcount := Nat.popcount_add_le _ _
      _ = 1 + (∑ i ∈ s', 2 ^ f i).popcount := by rw [Nat.popcount_two_pow]
      _ ≤ 1 + s'.card := Nat.add_le_add_left ih 1
      _ = s'.card + 1 := Nat.add_comm _ _

private lemma minimalSpikeExponents_props {k : ℕ} {s : Fin k → ℕ}
    {r : ℕ} (hrk : r ≤ k) (hpos : ∀ j : Fin k, j.1 < r ↔ 0 < s j)
    (hstrict : ∀ i j : Fin k, i.1 < j.1 → j.1 + 1 < r → s j < s i)
    (hweak : ∀ i j : Fin k, i.1 ≤ j.1 → j.1 < r → s j ≤ s i) :
    let n := (spikeMonomial s).degree
    r = steenrodBeta n ∧ monomialTau (spikeMonomial s) 0 = r ∧
      (∀ _hr2 : 2 ≤ r, s ⟨r - 2, by omega⟩ = s ⟨r - 1, by omega⟩ →
        (n + r).popcount ≤ r - 1) := by
  intro n
  let F : ℕ → Finset (Fin k) := fun m ↦ Finset.univ.filter (fun j : Fin k ↦ j.1 < m)
  have hFcard : ∀ {m : ℕ}, m ≤ k → (F m).card = m := fun hm ↦ card_fin_filter_lt hm
  have hn_eq : n = ∑ j ∈ F r, (2 ^ s j - 1) := by
    dsimp only [n, F]
    rw [finsupp_degree_eq_sum_univ]
    have hall : (∑ j : Fin k, spikeMonomial s j) = ∑ j : Fin k, (2 ^ s j - 1) :=
      Finset.sum_congr rfl fun j _ ↦ spikeMonomial_apply s j
    rw [hall]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hs0 : s j = 0 := by have := mt (hpos j).mpr hj; omega
    simp [hs0]
  have htau0 : monomialTau (spikeMonomial s) 0 = r := by
    rw [monomialTau_def]
    have hbit : ∀ j : Fin k, monomialBit (spikeMonomial s) 0 j = if j ∈ F r then 1 else 0 := by
      intro j
      rw [monomialBit_zero_eq_mod_two, spikeMonomial_apply]
      by_cases hj : j.1 < r
      · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((hpos j).mp hj))
        have hmod : (2 ^ (a + 1) - 1) % 2 = 1 := by
          rw [pow_succ']
          have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
          omega
        simp [F, hj, ha, hmod]
      · have hs0 : s j = 0 := by have := mt (hpos j).mpr hj; omega
        simp [F, hj, hs0]
    simp_rw [hbit]
    rw [Finset.sum_boole, Nat.cast_id]
    simpa [F] using hFcard hrk
  have hsum_add_r : n + r = ∑ j ∈ F r, 2 ^ s j := by
    have hr_one : r = ∑ _j ∈ F r, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, hFcard hrk]
    conv_lhs =>
      rw [hn_eq]
      enter [2]
      rw [hr_one]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : 1 ≤ 2 ^ s j := Nat.one_le_two_pow
    omega
  have hpair : ∀ _hr2 : 2 ≤ r, s ⟨r - 2, by omega⟩ = s ⟨r - 1, by omega⟩ →
      (n + r).popcount ≤ r - 1 := by
    intro hr2 heq
    have hF1 : F r = insert ⟨r - 1, by omega⟩ (F (r - 1)) := by
      simpa [F, (by omega : r - 1 + 1 = r)] using
        fin_filter_lt_succ (k := k) (m := r - 1) (by omega)
    have hF2 : F (r - 1) = insert ⟨r - 2, by omega⟩ (F (r - 2)) := by
      simpa [F, (by omega : r - 2 + 1 = r - 1)] using
        fin_filter_lt_succ (k := k) (m := r - 2) (by omega)
    rw [hsum_add_r, hF1, Finset.sum_insert (by simp [F]), hF2,
      Finset.sum_insert (by simp [F]), ← add_assoc, heq]
    have hmerge : 2 ^ s ⟨r - 1, by omega⟩ + 2 ^ s ⟨r - 1, by omega⟩ =
        2 ^ (s ⟨r - 1, by omega⟩ + 1) := by ring
    rw [hmerge]
    calc
      (2 ^ (s ⟨r - 1, by omega⟩ + 1) + ∑ j ∈ F (r - 2), 2 ^ s j).popcount
        ≤ (2 ^ (s ⟨r - 1, by omega⟩ + 1)).popcount +
            (∑ j ∈ F (r - 2), 2 ^ s j).popcount := Nat.popcount_add_le _ _
      _ ≤ 1 + (F (r - 2)).card := by
          rw [Nat.popcount_two_pow]
          exact Nat.add_le_add_left (popcount_sum_two_pow_le _ _) 1
      _ = r - 1 := by rw [hFcard (by omega)]; omega
  rcases r with _ | r'
  · have hn0 : n = 0 := by simp [hn_eq, F]
    exact ⟨by simp [hn0], htau0, fun h ↦ by omega⟩
  · have hle_beta : steenrodBeta n ≤ r' + 1 := by
      rw [steenrodBeta_le_iff, hsum_add_r]
      exact (popcount_sum_two_pow_le _ _).trans (le_of_eq (hFcard hrk))
    have hgt_beta : r' < steenrodBeta n := by
      rw [lt_steenrodBeta_iff]
      let jr : Fin k := ⟨r', hrk⟩
      let u := s jr
      have hu1 : 1 ≤ u := (hpos jr).mp (by dsimp [jr]; omega)
      have hF1 : F (r' + 1) = insert jr (F r') := fin_filter_lt_succ hrk
      have hsum_r' : n + r' = (∑ j ∈ F r', 2 ^ s j) + (2 ^ u - 1) := by
        have hsum_copy := hsum_add_r
        rw [hF1, Finset.sum_insert (by simp [F, jr])] at hsum_copy
        change n + (r' + 1) = 2 ^ u + ∑ j ∈ F r', 2 ^ s j at hsum_copy
        have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
        omega
      by_cases hcase : r' = 0 ∨ u < s ⟨r' - 1, by omega⟩
      · have hall_gt : ∀ j ∈ F r', u + 1 ≤ s j := fun j hj ↦ by
          have hjlt : j.1 < r' := (Finset.mem_filter.mp hj).2
          rcases hcase with hr'0 | hlt_last
          · omega
          · have hle_last : s ⟨r' - 1, by omega⟩ ≤ s j :=
              hweak j ⟨r' - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            omega
        have hanti' : ∀ i j : Fin k, i.1 < j.1 → j.1 < r' → s j - u < s i - u := by
          intro i j hij hjr'
          have h1 := hstrict i j hij (by omega)
          have h2 : u + 1 ≤ s j := hall_gt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr'⟩)
          omega
        have hmul : (∑ j ∈ F r', 2 ^ s j) = (∑ j ∈ F r', 2 ^ (s j - u)) * 2 ^ u := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have := hall_gt j hj
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hsum_r', hmul, popcount_mul_two_pow_add_two_pow_sub_one,
          popcount_sum_filter_strictAnti_two_pow r' (by omega) _ hanti']
        omega
      · push Not at hcase
        rcases hcase with ⟨hr'0, hle_last⟩
        have hr'1 : 1 ≤ r' := Nat.pos_of_ne_zero hr'0
        let jprev : Fin k := ⟨r' - 1, by omega⟩
        have heq_u : s jprev = u := le_antisymm hle_last
          (hweak jprev jr (by dsimp [jprev, jr]; omega) (by dsimp [jr]; omega))
        have hF2 : F r' = insert jprev (F (r' - 1)) := by
          simpa [F, jprev, (by omega : r' - 1 + 1 = r')] using
            fin_filter_lt_succ (k := k) (m := r' - 1) (by omega)
        have hall_gt2 : ∀ j ∈ F (r' - 1), u + 1 ≤ s j := fun j hj ↦ by
          have hjlt : j.1 < r' - 1 := (Finset.mem_filter.mp hj).2
          have := hstrict j jprev (by dsimp [jprev]; omega) (by dsimp [jprev]; omega)
          omega
        have hanti2 : ∀ i j : Fin k, i.1 < j.1 → j.1 < r' - 1 →
            s j - (u + 1) < s i - (u + 1) := by
          intro i j hij hjr
          have h1 := hstrict i j hij (by omega)
          have h2 := hall_gt2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr⟩)
          omega
        have hsum_r'2 : n + r' =
            (∑ j ∈ F (r' - 1), 2 ^ (s j - (u + 1))) * 2 ^ (u + 1) + (2 ^ (u + 1) - 1) := by
          rw [hsum_r', hF2, Finset.sum_insert (by simp [F, jprev]), heq_u, Finset.sum_mul]
          have h1 : (∑ j ∈ F (r' - 1), 2 ^ s j) =
              ∑ j ∈ F (r' - 1), 2 ^ (s j - (u + 1)) * 2 ^ (u + 1) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have := hall_gt2 j hj
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h3 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
          rw [h1, pow_succ']
          omega
        rw [hsum_r'2, popcount_mul_two_pow_add_two_pow_sub_one,
          popcount_sum_filter_strictAnti_two_pow (r' - 1) (by omega) _ hanti2]
        omega
    exact ⟨by omega, htau0, hpair⟩

/-- Every minimal spike `z` of degree `n` satisfies `monomialTau z 0 = steenrodBeta n`. -/
theorem minimalSpike_length_eq_steenrodBeta {k : ℕ} {z : Fin k →₀ ℕ}
    (hz : IsMinimalSpikeMonomial z) :
    monomialTau z 0 = steenrodBeta z.degree := by
  rcases hz with ⟨s, ⟨r, hrk, hpos, hstrict, hweak⟩, rfl⟩
  have h := minimalSpikeExponents_props hrk hpos hstrict hweak
  exact h.2.1.trans h.1

private lemma minimalSpikeExponents_shift_down {k : ℕ} {s : Fin k → ℕ}
    (hs : IsMinimalSpikeExponents s) :
    IsMinimalSpikeExponents (fun j ↦ s j - 1) := by
  rcases hs with ⟨r, hrk, hpos, hstrict, hweak⟩
  have hweak_all : ∀ i j : Fin k, i.1 ≤ j.1 → s j ≤ s i := fun i j hij ↦ by
    by_cases hjr : j.1 < r
    · exact hweak i j hij hjr
    · have hsj0 : s j = 0 := by have := mt (hpos j).mpr hjr; omega
      omega
  rcases r with _ | r'
  · refine ⟨0, Nat.zero_le k, fun j ↦ ?_, by simp, by simp⟩
    have hs0 : s j = 0 := by have := mt (hpos j).mpr (by simp); omega
    simp [hs0]
  · by_cases hlast2 : 2 ≤ s ⟨r', hrk⟩
    · refine ⟨r' + 1, hrk, fun j ↦ ?_, fun i j hij hjr ↦ ?_, fun i j hij hjr ↦ ?_⟩
      · dsimp only
        constructor
        · intro hj
          have := hweak j ⟨r', hrk⟩ (by dsimp; omega) (by dsimp; omega)
          omega
        · intro hj
          exact (hpos j).mpr (by omega)
      · dsimp only
        have h1 := hstrict i j hij hjr
        have h2 := hweak j ⟨r', hrk⟩ (by dsimp; omega) (by dsimp; omega)
        omega
      · dsimp only
        have := hweak i j hij hjr
        omega
    · have hlast1 : s ⟨r', hrk⟩ = 1 := by
        have := (hpos ⟨r', hrk⟩).mp (by dsimp; omega)
        omega
      by_cases hprev1 : 1 ≤ r' ∧ s ⟨r' - 1, by omega⟩ = 1
      · rcases hprev1 with ⟨hr'1, hprev⟩
        refine ⟨r' - 1, by omega, fun j ↦ ?_, fun i j hij hjr ↦ ?_, fun i j hij hjr ↦ ?_⟩
        · dsimp only
          constructor
          · intro hj
            have := hstrict j ⟨r' - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            omega
          · intro hj
            by_contra hge
            have := hweak_all ⟨r' - 1, by omega⟩ j (by dsimp; omega)
            omega
        · dsimp only
          have h1 := hstrict i j hij (by omega)
          have h2 := hstrict j ⟨r' - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          omega
        · dsimp only
          have := hweak i j hij (by omega)
          omega
      · refine ⟨r', by omega, fun j ↦ ?_, fun i j hij hjr ↦ ?_, fun i j hij hjr ↦ ?_⟩
        · dsimp only
          constructor
          · intro hj
            have hr'1 : 1 ≤ r' := by omega
            have h2 : 2 ≤ s ⟨r' - 1, by omega⟩ := by
              have hp := (hpos ⟨r' - 1, by omega⟩).mp (by dsimp; omega)
              omega
            have h3 := hweak j ⟨r' - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            omega
          · intro hj
            by_contra hge
            have := hweak_all ⟨r', hrk⟩ j (by dsimp; omega)
            omega
        · dsimp only
          have h1 := hstrict i j hij (by omega)
          have hr'1 : 1 ≤ r' := by omega
          have h2 : 2 ≤ s ⟨r' - 1, by omega⟩ := by
            have hp := (hpos ⟨r' - 1, by omega⟩).mp (by dsimp; omega)
            omega
          have h3 := hweak j ⟨r' - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          omega
        · dsimp only
          have := hweak i j hij (by omega)
          omega

private lemma spikeMonomial_half_eq {k : ℕ} (s : Fin k → ℕ) :
    (spikeMonomial s).mapRange (· / 2) (by simp) = spikeMonomial (fun j ↦ s j - 1) := by
  ext j
  simp only [Finsupp.mapRange_apply, spikeMonomial_apply]
  rcases s j with _ | a
  · simp
  · rw [Nat.add_sub_cancel, pow_succ']
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega

private lemma minimalSpike_degree_shift_down {k : ℕ} {s : Fin k → ℕ} {r : ℕ}
    (hrk : r ≤ k) (hpos : ∀ j : Fin k, j.1 < r ↔ 0 < s j) :
    (spikeMonomial s).degree = 2 * (spikeMonomial fun j ↦ s j - 1).degree + r := by
  rw [finsupp_degree_eq_sum_univ, finsupp_degree_eq_sum_univ, Finset.mul_sum]
  have hr_sum : r = ∑ j : Fin k, if j.1 < r then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, card_fin_filter_lt hrk]
  rw [hr_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spikeMonomial_apply, spikeMonomial_apply]
  by_cases hj : j.1 < r
  · rw [ite_eq_left hj]
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((hpos j).mp hj))
    rw [ha, Nat.succ_sub_one, pow_succ']
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  · rw [ite_eq_right hj]
    have hs0 : s j = 0 := by have := mt (hpos j).mpr hj; omega
    simp [hs0]

private lemma minimalSpikeMonomial_unique_of_deg {k : ℕ} :
    ∀ (n : ℕ) {z₁ z₂ : Fin k →₀ ℕ},
      IsMinimalSpikeMonomial z₁ → z₁.degree = n →
      IsMinimalSpikeMonomial z₂ → z₂.degree = n → z₁ = z₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro z₁ z₂ ⟨s₁, hs₁, rfl⟩ hdeg₁ ⟨s₂, hs₂, rfl⟩ hdeg₂
    rcases hs₁ with ⟨r₁, hr₁k, hpos₁, hstrict₁, hweak₁⟩
    rcases hs₂ with ⟨r₂, hr₂k, hpos₂, hstrict₂, hweak₂⟩
    have hr₁ : r₁ = steenrodBeta n :=
      hdeg₁ ▸ (minimalSpikeExponents_props hr₁k hpos₁ hstrict₁ hweak₁).1
    have hr₂ : r₂ = steenrodBeta n :=
      hdeg₂ ▸ (minimalSpikeExponents_props hr₂k hpos₂ hstrict₂ hweak₂).1
    have hrr : r₁ = r₂ := hr₁.trans hr₂.symm
    subst hrr
    by_cases hn0 : n = 0
    · subst hn0
      have hr0 : r₁ = 0 := by simpa using hr₁
      subst hr0
      congr 1; funext j
      have h1 : s₁ j = 0 := by have := mt (hpos₁ j).mpr (by simp); omega
      have h2 : s₂ j = 0 := by have := mt (hpos₂ j).mpr (by simp); omega
      omega
    · have hr₁_pos : 0 < r₁ := hr₁ ▸ steenrodBeta_pos_iff.mpr (Nat.pos_of_ne_zero hn0)
      have hd₁ := minimalSpike_degree_shift_down hr₁k hpos₁
      have hd₂ := minimalSpike_degree_shift_down hr₁k hpos₂
      rw [hdeg₁] at hd₁
      rw [hdeg₂] at hd₂
      let n' := (spikeMonomial fun j ↦ s₁ j - 1).degree
      have hn'_lt : n' < n := by dsimp [n'] at *; omega
      have heq_shift := ih n' hn'_lt
        ⟨_, minimalSpikeExponents_shift_down ⟨r₁, hr₁k, hpos₁, hstrict₁, hweak₁⟩, rfl⟩ rfl
        ⟨_, minimalSpikeExponents_shift_down ⟨r₁, hr₁k, hpos₂, hstrict₂, hweak₂⟩, rfl⟩
        (by dsimp [n'] at *; omega)
      have hfun := spikeMonomial_injective heq_shift
      congr 1; funext j
      have hj : s₁ j - 1 = s₂ j - 1 := congrFun hfun j
      by_cases hjr : j.1 < r₁
      · have := (hpos₁ j).mp hjr
        have := (hpos₂ j).mp hjr
        omega
      · have h1 : s₁ j = 0 := by have := mt (hpos₁ j).mpr hjr; omega
        have h2 : s₂ j = 0 := by have := mt (hpos₂ j).mpr hjr; omega
        omega

/-- Existence and uniqueness of the minimal spike in `P_k` of degree `n`: exists if and only if
`(n + k).popcount ≤ k` (equivalently `steenrodBeta n ≤ k`), and is unique. -/
theorem exists_unique_minimalSpikeMonomial (k n : ℕ) :
    ((∃ z : Fin k →₀ ℕ, IsMinimalSpikeMonomial z ∧ z.degree = n) ↔ (n + k).popcount ≤ k) ∧
    (∀ z₁ z₂ : Fin k →₀ ℕ,
      IsMinimalSpikeMonomial z₁ → z₁.degree = n →
      IsMinimalSpikeMonomial z₂ → z₂.degree = n → z₁ = z₂) := by
  refine ⟨⟨?_, ?_⟩, fun z₁ z₂ hz₁ hd₁ hz₂ hd₂ ↦
    minimalSpikeMonomial_unique_of_deg n hz₁ hd₁ hz₂ hd₂⟩
  · rintro ⟨z, hz, rfl⟩
    have htau := minimalSpike_length_eq_steenrodBeta hz
    have hle : monomialTau z 0 ≤ k := by
      have h1 := monomialOddWeight_le_card z
      rw [← monomialTau_zero_eq_oddWeight, Fintype.card_fin] at h1
      exact h1
    exact steenrodBeta_le_iff.mp (htau ▸ hle)
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hpop
      have hrk : steenrodBeta n ≤ k := steenrodBeta_le_iff.mpr hpop
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨spikeMonomial (fun _ ↦ 0), ⟨fun _ ↦ 0, ⟨0, Nat.zero_le k, by simp, by simp,
          by simp⟩, rfl⟩, ?_⟩
        simp [finsupp_degree_eq_sum_univ]
      · let r := steenrodBeta n
        have hr1 : 1 ≤ r := steenrodBeta_pos_iff.mpr (Nat.pos_of_ne_zero hn0)
        have hr_le_n : r ≤ n := steenrodBeta_le_self n
        obtain ⟨m, hm⟩ := even_add_steenrodBeta hr1
        let n' := (n - r) / 2
        have hn_eq : n = 2 * n' + r := by dsimp [n', r] at *; omega
        have hn'_lt : n' < n := by omega
        have hn'_pop_r : (n' + r).popcount ≤ r := by
          have hnr : n + r = 2 * (n' + r) := by omega
          have h := popcount_add_steenrodBeta_le n
          change (n + r).popcount ≤ r at h
          rwa [hnr, Nat.popcount_two_mul] at h
        have hn'_pop_k : (n' + k).popcount ≤ k := popcount_add_le_of_le hrk hn'_pop_r
        obtain ⟨z', ⟨s', ⟨r', hr'k, hpos', hstrict', hweak'⟩, rfl⟩, hdeg'⟩ := ih n' hn'_lt hn'_pop_k
        have hprops' := minimalSpikeExponents_props hr'k hpos' hstrict' hweak'
        have hr'_eq : r' = steenrodBeta n' := hdeg' ▸ hprops'.1
        have hr'_le_r : r' ≤ r := hr'_eq ▸ steenrodBeta_le_iff.mpr hn'_pop_r
        have hweak'_all : ∀ i j : Fin k, i.1 ≤ j.1 → s' j ≤ s' i := fun i j hij ↦ by
          by_cases hjr' : j.1 < r'
          · exact hweak' i j hij hjr'
          · have hs0 : s' j = 0 := by have := mt (hpos' j).mpr hjr'; omega
            omega
        let s : Fin k → ℕ := fun j ↦ if j.1 < r then s' j + 1 else 0
        have hpos_s : ∀ j : Fin k, j.1 < r ↔ 0 < s j := fun j ↦ by
          dsimp [s]; split_ifs with h <;> omega
        have hdeg_s : (spikeMonomial s).degree = n := by
          have hsh : (fun j : Fin k ↦ s j - 1) = s' := by
            funext j; dsimp [s]
            by_cases hjr : j.1 < r
            · simp [hjr]
            · have hs0 : s' j = 0 := by have := mt (hpos' j).mpr (by omega); omega
              simp [hjr, hs0]
          rw [minimalSpike_degree_shift_down hrk hpos_s, hsh, hdeg', ← hn_eq]
        refine ⟨spikeMonomial s, ⟨s, ⟨r, hrk, hpos_s, ?_, ?_⟩, rfl⟩, hdeg_s⟩
        · intro i j hij hjr
          have hr2 : 2 ≤ r := by omega
          have hgt_r2 : r - 2 < (n' + (r - 1)).popcount := by
            have hlt : r - 2 < steenrodBeta n := by dsimp [r]; omega
            rw [lt_steenrodBeta_iff] at hlt
            have h2 : n + (r - 2) = 2 * (n' + (r - 1)) := by omega
            rwa [h2, Nat.popcount_two_mul] at hlt
          have hr'_ge : r - 2 ≤ r' := by
            by_contra hlt_r'
            have h1 : (n' + r').popcount ≤ r' := hr'_eq ▸ popcount_add_steenrodBeta_le n'
            have h2 : n' + (r - 1) = ((n' + r') + 2) + (r - 3 - r') := by omega
            have h3 := Nat.popcount_add_le (n' + r') 2
            have h4 := Nat.popcount_add_le ((n' + r') + 2) (r - 3 - r')
            rw [show (2 : ℕ).popcount = 1 from Nat.popcount_two_pow 1] at h3
            have h5 : (r - 3 - r').popcount ≤ r - 3 - r' := Nat.popcount_le_self _
            rw [← h2] at h4
            omega
          dsimp [s]
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          by_cases hjr'1 : j.1 + 1 < r'
          · have := hstrict' i j hij hjr'1; omega
          · by_cases hjr'_lt : j.1 < r'
            · have hj_eq : j.1 = r' - 1 := by omega
              have hr'_lt_r : r' < r := by omega
              have hr'2 : 2 ≤ r' := by omega
              have hneq_pair : s' ⟨r' - 2, by omega⟩ ≠ s' ⟨r' - 1, by omega⟩ := by
                intro heq_p
                have hp_le := hdeg' ▸ hprops'.2.2 hr'2 heq_p
                have hsplit_p : n' + (r - 1) = (n' + r') + (r - 1 - r') := by omega
                have hsub_p := Nat.popcount_add_le (n' + r') (r - 1 - r')
                have hself_p := Nat.popcount_le_self (r - 1 - r')
                rw [← hsplit_p] at hsub_p
                omega
              have hlt_p : s' ⟨r' - 1, by omega⟩ < s' ⟨r' - 2, by omega⟩ := by
                have := hweak' ⟨r' - 2, by omega⟩ ⟨r' - 1, by omega⟩ (by dsimp; omega)
                  (by dsimp; omega)
                omega
              have hji : s' j = s' ⟨r' - 1, by omega⟩ := congrArg s' (Fin.ext hj_eq)
              have hii : s' ⟨r' - 2, by omega⟩ ≤ s' i :=
                hweak'_all i ⟨r' - 2, by omega⟩ (by dsimp; omega)
              omega
            · have hsj0 : s' j = 0 := by have := mt (hpos' j).mpr hjr'_lt; omega
              have hsi_pos : 0 < s' i := (hpos' i).mp (by omega)
              omega
        · intro i j hij hjr
          dsimp [s]
          rw [ite_eq_left hjr, ite_eq_left (by omega)]
          exact Nat.add_le_add_right (hweak'_all i j hij) 1

/-- **Singer's Minimal Spike Theorem**: if `z` is a minimal spike of degree `n` in `P_k` and `d` is
any monomial of degree `n` satisfying `natSeqLexLT (monomialTau d) (monomialTau z)`, then
`monomial d c ∈ mvHitSubmodule (Fin k)`. -/
theorem singer_minimal_spike_mem_mvHitSubmodule {k n : ℕ} {z d : Fin k →₀ ℕ}
    (hz : IsMinimalSpikeMonomial z) (hzdeg : z.degree = n) (hddeg : d.degree = n)
    (htau : natSeqLexLT (monomialTau d) (monomialTau z)) (c : ZMod 2) :
    MvPolynomial.monomial d c ∈ mvHitSubmodule (Fin k) := by
  induction n using Nat.strong_induction_on generalizing z d c with
  | ind n ih =>
    rcases hz with ⟨s, hs, rfl⟩
    have hs_copy := hs
    rcases hs with ⟨r, hrk, hpos, hstrict, hweak⟩
    have hprops := minimalSpikeExponents_props hrk hpos hstrict hweak
    have hr_beta : r = steenrodBeta n := hzdeg ▸ hprops.1
    have hztau0 : monomialTau (spikeMonomial s) 0 = r := hprops.2.1
    rcases natSeqLexLT_zero_succ_iff.mp htau with hlt0 | ⟨heq0, htail⟩
    · rw [hztau0, hr_beta, monomialTau_zero_eq_oddWeight] at hlt0
      exact wood_monomial_mem_mvHitSubmodule hddeg hlt0 c
    · by_cases hn0 : n = 0
      · subst hn0
        have hr0 : r = 0 := by simpa using hr_beta
        subst hr0
        have hz0 : ∀ i, monomialTau (spikeMonomial s) i = 0 := fun i ↦ by
          refine monomialTau_eq_zero_of_lt_two_pow fun j ↦ ?_
          have hs0 : s j = 0 := by have := mt (hpos j).mpr (by simp); omega
          rw [spikeMonomial_apply, hs0]
          exact Nat.two_pow_pos i
        rcases htail with ⟨i, _, hlt⟩
        simp [hz0 (i + 1)] at hlt
      · have hr1 : 1 ≤ r := hr_beta ▸ steenrodBeta_pos_iff.mpr (Nat.pos_of_ne_zero hn0)
        let dOdd : Fin k →₀ ℕ := d.mapRange (· % 2) (by simp)
        let dHalf : Fin k →₀ ℕ := d.mapRange (· / 2) (by simp)
        have hd_split : d = dOdd + (dHalf + dHalf) := by
          ext j; simp only [dOdd, dHalf, Finsupp.add_apply, Finsupp.mapRange_apply]; omega
        have hdOdd_deg : dOdd.degree = r := by
          rw [finsupp_degree_eq_sum_univ]
          have : ∑ j : Fin k, dOdd j = monomialTau d 0 := by
            rw [monomialTau_def]
            exact Finset.sum_congr rfl fun j _ ↦ (monomialBit_zero_eq_mod_two d j).symm
          rw [this, heq0, hztau0]
        let n' := (spikeMonomial fun j ↦ s j - 1).degree
        have hn_eq : n = 2 * n' + r := by
          have := minimalSpike_degree_shift_down hrk hpos
          dsimp [n'] at *; omega
        have hdHalf_deg : dHalf.degree = n' := by
          have hsum : d.degree = dOdd.degree + (dHalf.degree + dHalf.degree) := by
            conv_lhs => rw [hd_split]
            rw [map_add, map_add]
          omega
        have htail' : natSeqLexLT (monomialTau dHalf)
            (monomialTau (spikeMonomial fun j ↦ s j - 1)) := by
          have h1 : (fun i ↦ monomialTau d (i + 1)) = monomialTau dHalf :=
            funext fun i ↦ monomialTau_succ d i
          have h2 : (fun i ↦ monomialTau (spikeMonomial s) (i + 1)) =
              monomialTau (spikeMonomial fun j ↦ s j - 1) := by
            funext i
            rw [monomialTau_succ, spikeMonomial_half_eq]
          rwa [h1, h2] at htail
        have hHalfHit : MvPolynomial.monomial dHalf (1 : ZMod 2) ∈ mvHitSubmodule (Fin k) :=
          ih n' (by omega) ⟨_, minimalSpikeExponents_shift_down hs_copy, rfl⟩ rfl hdHalf_deg
            htail' 1
        have hHalfHom : MvPolynomial.monomial dHalf (1 : ZMod 2) ∈
            MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) n' :=
          (MvPolynomial.mem_homogeneousSubmodule n' _).mpr
            (MvPolynomial.isHomogeneous_monomial _ hdHalf_deg)
        obtain ⟨Z, hZhom, hZeq⟩ := (mem_mvHitSubmodule_homogeneous_iff_sum_Icc hHalfHom).mp hHalfHit
        let S : Finset (Fin k) := dOdd.support
        have hScard : S.card = r := by
          have hr_sum : r = ∑ j ∈ S, dOdd j := by
            rw [← hdOdd_deg, finsupp_degree_eq_sum_univ]
            exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦
              Finsupp.notMem_support_iff.mp hj).symm
          have h1 : ∀ j ∈ S, dOdd j = 1 := fun j hj ↦ by
            have hne := Finsupp.mem_support_iff.mp hj
            simp only [dOdd, Finsupp.mapRange_apply] at hne ⊢
            omega
          rw [hr_sum, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        have hdOdd_prod : MvPolynomial.monomial dOdd (1 : ZMod 2) =
            ∏ j ∈ S, MvPolynomial.X j := by
          rw [monomial_one_eq_prod_univ]
          have hsub : (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin k) (ZMod 2))) =
              ∏ j ∈ S, MvPolynomial.X j ^ dOdd j :=
            Finset.prod_congr rfl fun j hj ↦ by
              have hne := Finsupp.mem_support_iff.mp hj
              have hdj1 : dOdd j = 1 := by
                simp only [dOdd, Finsupp.mapRange_apply] at hne ⊢; omega
              rw [hdj1, pow_one]
          rw [hsub]
          refine (Finset.prod_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        have hfac : MvPolynomial.monomial d c =
            c • ((∏ j ∈ S, MvPolynomial.X j) * (MvPolynomial.monomial dHalf 1) ^ 2) := by
          rw [← hdOdd_prod, sq, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, mul_one, ← hd_split,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hfac, hZeq]
        have hsq_sum : (∑ t ∈ Finset.Icc 1 (n' / 2), mvSteenrodSq t (Z t)) ^ 2 =
            ∑ t ∈ Finset.Icc 1 (n' / 2), (mvSteenrodSq t (Z t)) ^ 2 := by
          refine Finset.induction_on (Finset.Icc 1 (n' / 2)) (by simp) fun a s' has ihs ↦ ?_
          rw [Finset.sum_insert has, Finset.sum_insert has, CharTwo.add_sq, ihs]
        rw [hsq_sum, Finset.mul_sum]
        refine Submodule.smul_mem _ c (Submodule.sum_mem _ fun t ht ↦ ?_)
        obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        refine sqfree_mul_sq_mvSteenrodSq_mem_mvHitSubmodule S ?_ ht1 (by omega) (hZhom t ht)
        rw [hScard, show r + 2 * n' = n by omega, hr_beta]

end MinimalSpikesAndSinger

/-! ### Part 2: Kameko's Conjecture, Sum's Conjecture, and Low-Rank Hit Dimensions -/

section ConjecturesAndLowRank

/-- Kameko's hit dimension conjecture at rank `k` (parameterized by `k : ℕ`; holds for `k ≤ 4` and
fails for `k ≥ 5` by Sum 2010): the maximum over `n` of `dim (F₂ ⊗_𝒜 P_k)_n` equals
`∏_{i=1}^k (2^i - 1)`. -/
def KamekoHitDimensionConjecture (k : ℕ) : Prop :=
  (∀ n : ℕ,
    Module.finrank (ZMod 2) (MvHitIndecomposables (Fin k) n) ≤
      ∏ i : Fin k, (2 ^ (i.1 + 1) - 1)) ∧
  (∃ n : ℕ,
    Module.finrank (ZMod 2) (MvHitIndecomposables (Fin k) n) =
      ∏ i : Fin k, (2 ^ (i.1 + 1) - 1))

/-- Unfolding characterization of `AlgebraicTopology.KamekoHitDimensionConjecture`. -/
theorem KamekoHitDimensionConjecture_iff (k : ℕ) :
    KamekoHitDimensionConjecture k ↔
      (∀ n : ℕ,
        Module.finrank (ZMod 2) (MvHitIndecomposables (Fin k) n) ≤
          ∏ i : Fin k, (2 ^ (i.1 + 1) - 1)) ∧
      (∃ n : ℕ,
        Module.finrank (ZMod 2) (MvHitIndecomposables (Fin k) n) =
          ∏ i : Fin k, (2 ^ (i.1 + 1) - 1)) := Iff.rfl

/-- Sum's generic spike degree `n = 2^{s_1+...+s_{k-1}} + ... + 2^{s_1} - k + 1` associated with
parameters `s : Fin (k - 1) → ℕ`. -/
def sumGenericSpikeDegree (k : ℕ) (s : Fin (k - 1) → ℕ) : ℕ :=
  (∑ m : Fin (k - 1), 2 ^ (∑ j ∈ Finset.univ.filter (fun j : Fin (k - 1) ↦ j.1 ≤ m.1), s j)) +
    1 - k

/-- Sum's generic spike dimension conjecture at rank `k`: whenever `1 ≤ k` and `2 ≤ s j` for all
`j : Fin (k - 1)`, `dim (F₂ ⊗_𝒜 P_k)_{sumGenericSpikeDegree k s} = ∏_{i=1}^k (2^i - 1)`. -/
def SumGenericSpikeConjecture (k : ℕ) : Prop :=
  1 ≤ k → ∀ s : Fin (k - 1) → ℕ, (∀ j : Fin (k - 1), 2 ≤ s j) →
    Module.finrank (ZMod 2) (MvHitIndecomposables (Fin k) (sumGenericSpikeDegree k s)) =
      ∏ i : Fin k, (2 ^ (i.1 + 1) - 1)

/-- Unfolding characterization of `AlgebraicTopology.SumGenericSpikeConjecture`. -/
theorem SumGenericSpikeConjecture_iff (k : ℕ) :
    SumGenericSpikeConjecture k ↔
      (1 ≤ k → ∀ s : Fin (k - 1) → ℕ, (∀ j : Fin (k - 1), 2 ≤ s j) →
        Module.finrank (ZMod 2) (MvHitIndecomposables (Fin k) (sumGenericSpikeDegree k s)) =
          ∏ i : Fin k, (2 ^ (i.1 + 1) - 1)) := Iff.rfl

/-- For every variable indexing type `σ`, the degree-`0` indecomposable space
`MvHitIndecomposables σ 0` is `1`-dimensional over `ZMod 2`. -/
theorem finrank_mvHitIndecomposables_zero (σ : Type*) :
    Module.finrank (ZMod 2) (MvHitIndecomposables σ 0) = 1 := by
  classical
  have hdeg0 : ∀ m : σ →₀ ℕ, m.degree = 0 → m = 0 := fun m ↦
    Finsupp.induction m (fun _ ↦ rfl) fun i k m' _ hk0 _ hdeg ↦ by
      rw [map_add, Finsupp.degree_single] at hdeg; omega
  let e : MvHitIndecomposables σ 0 ≃ₗ[ZMod 2] ZMod 2 :=
    { Submodule.liftQ (mvHomogeneousHitSubmodule σ 0)
        ((MvPolynomial.lcoeff (ZMod 2) 0).comp
          (MvPolynomial.homogeneousSubmodule σ (ZMod 2) 0).subtype)
        (fun P hP ↦ coeff_zero_eq_zero_of_mem_mvHitSubmodule hP) with
      invFun := fun c ↦ Submodule.Quotient.mk
        ⟨MvPolynomial.C c, (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr
          (MvPolynomial.isHomogeneous_C σ c)⟩
      left_inv := fun x ↦ by
        obtain ⟨⟨P, hP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        apply (Submodule.Quotient.eq _).mpr
        change MvPolynomial.C (P.coeff 0) - P ∈ mvHitSubmodule σ
        have hPhom := (MvPolynomial.mem_homogeneousSubmodule 0 P).mp hP
        have hEq : MvPolynomial.C (P.coeff 0) = P := by
          ext m
          by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
            by_contra hne
            exact hm0 (hdeg0 m ((DFunLike.congr_fun Finsupp.degree_eq_weight_one m).trans
              (hPhom (Ne.symm hne))))
        rw [hEq, sub_self]
        exact Submodule.zero_mem _
      right_inv := fun c ↦ by
        change (MvPolynomial.C c : MvPolynomial σ (ZMod 2)).coeff 0 = c
        rw [MvPolynomial.coeff_C, ite_eq_left rfl] }
  exact e.finrank_eq.trans (Module.finrank_self (ZMod 2))

private lemma choose_spike_even_of_add_eq {s m a : ℕ} (ha : 1 ≤ a) (hsum : m + a = 2 ^ s - 1) :
    (m.choose a : ZMod 2) = 0 := by
  by_cases hlt : m < a
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · have hm_lt : m < 2 ^ s := by have := Nat.two_pow_pos s; omega
    have ha_sub : 2 ^ s - 1 - m = a := by omega
    have hpop_sum : (m + a).popcount = m.popcount + a.popcount := by
      have h1 := Nat.popcount_two_pow_sub_one_sub hm_lt
      rw [ha_sub] at h1
      rw [hsum, Nat.popcount_two_pow_sub_one]
      omega
    have hma_land : m &&& a = 0 := Nat.popcount_add_eq_iff_land_eq_zero.mp hpop_sum
    have hnot_odd : ¬ Odd (m.choose a) := by
      intro hodd
      have hsymm : m.choose a = ((m - a) + a).choose (m - a) := by
        conv_lhs => rw [show m = (m - a) + a by omega, ← Nat.choose_symm_add]
      rw [hsymm, Nat.odd_choose_add_iff_land_eq_zero] at hodd
      have hlor : m = (m - a) ||| a := by
        have := Nat.add_eq_lor_iff.mpr hodd
        omega
      have ha0 : a = 0 := by
        rw [← hma_land, hlor, Nat.eq_iff_testBit_eq]
        intro i
        simp only [Nat.testBit_and, Nat.testBit_or]
        cases (m - a).testBit i <;> cases a.testBit i <;> rfl
      omega
    rw [Nat.not_odd_iff_even] at hnot_odd
    obtain ⟨k, hk⟩ := hnot_odd
    rw [hk, Nat.cast_add]
    exact CharTwo.add_self_eq_zero _

/-- Complete hit dimension formula in rank `1`: `dim (F₂ ⊗_𝒜 P_1)_n` equals `1` if `n = 2 ^ s - 1`
for some `s : ℕ`, and `0` otherwise. -/
theorem finrank_mvHitIndecomposables_fin_one (n : ℕ) :
    ((∃ s : ℕ, n = 2 ^ s - 1) →
      Module.finrank (ZMod 2) (MvHitIndecomposables (Fin 1) n) = 1) ∧
    ((¬ ∃ s : ℕ, n = 2 ^ s - 1) →
      Module.finrank (ZMod 2) (MvHitIndecomposables (Fin 1) n) = 0) := by
  classical
  constructor
  · rintro ⟨s, rfl⟩
    let d0 : Fin 1 →₀ ℕ := Finsupp.single 0 (2 ^ s - 1)
    have hker : mvHitSubmodule (Fin 1) ≤ LinearMap.ker (MvPolynomial.lcoeff (ZMod 2) d0) := by
      rw [mvHitSubmodule_def, iSup_le_iff]
      rintro ⟨a, ha⟩ _ ⟨Q, rfl⟩
      change (mvSteenrodSq a Q).coeff d0 = 0
      rw [← MvPolynomial.support_sum_monomial_coeff Q, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hm_eq : MvPolynomial.monomial m (Q.coeff m) =
          Q.coeff m • (MvPolynomial.X (0 : Fin 1)) ^ (m 0) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        exact congrArg (fun d ↦ MvPolynomial.monomial d (Q.coeff m))
          (Finsupp.ext fun j ↦ by fin_cases j; simp)
      rw [hm_eq, map_smul, mvSteenrodSq_X_pow, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial]
      by_cases hmd : Finsupp.single (0 : Fin 1) (m 0 + a) = d0
      · have hsum : m 0 + a = 2 ^ s - 1 := by
          have := DFunLike.congr_fun hmd 0
          simpa [d0] using this
        rw [ite_eq_left hmd, choose_spike_even_of_add_eq ha hsum, zero_smul, smul_zero]
      · rw [ite_eq_right hmd]
    let e1 : MvHitIndecomposables (Fin 1) (2 ^ s - 1) ≃ₗ[ZMod 2] ZMod 2 :=
      { Submodule.liftQ (mvHomogeneousHitSubmodule (Fin 1) (2 ^ s - 1))
          ((MvPolynomial.lcoeff (ZMod 2) d0).comp
            (MvPolynomial.homogeneousSubmodule (Fin 1) (ZMod 2) (2 ^ s - 1)).subtype)
          (fun P hP ↦ hker hP) with
        invFun := fun c ↦ Submodule.Quotient.mk
          ⟨MvPolynomial.monomial d0 c, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_monomial _ (Finsupp.degree_single 0 (2 ^ s - 1)))⟩
        left_inv := fun x ↦ by
          obtain ⟨⟨P, hP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          apply (Submodule.Quotient.eq _).mpr
          change MvPolynomial.monomial d0 (P.coeff d0) - P ∈ mvHitSubmodule (Fin 1)
          have hPhom := (MvPolynomial.mem_homogeneousSubmodule (2 ^ s - 1) P).mp hP
          have hEq : MvPolynomial.monomial d0 (P.coeff d0) = P := by
            ext m
            by_cases hmd : m = d0
            · subst hmd; simp
            · rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hmd)]
              by_contra hne
              have hmdeg : m.degree = 2 ^ s - 1 :=
                (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).trans (hPhom (Ne.symm hne))
              rw [finsupp_degree_eq_sum_univ, Fin.sum_univ_one] at hmdeg
              refine hmd (Finsupp.ext fun j ↦ ?_)
              fin_cases j
              simp [d0, hmdeg]
          rw [hEq, sub_self]
          exact Submodule.zero_mem _
        right_inv := fun c ↦ by
          change (MvPolynomial.monomial d0 c).coeff d0 = c
          simp }
    exact e1.finrank_eq.trans (Module.finrank_self (ZMod 2))
  · intro hsp
    have hpop : 1 < (n + 1).popcount := by
      have hpos : 0 < (n + 1).popcount := Nat.popcount_pos_iff.mpr (by omega)
      have hne1 : (n + 1).popcount ≠ 1 := by
        intro h1
        obtain ⟨s, hs⟩ := Nat.popcount_eq_one_iff.mp h1
        exact hsp ⟨s, by omega⟩
      omega
    simpa using finrank_mvHitIndecomposables_eq_zero_of_lt_popcount (σ := Fin 1) (n := n)
      (by simpa using hpop)

/-- Kameko's hit dimension conjecture holds unconditionally in rank `0`. -/
theorem kamekoHitDimensionConjecture_zero : KamekoHitDimensionConjecture 0 := by
  refine ⟨fun n ↦ ?_, 0, ?_⟩
  · rcases n with _ | n'
    · simp [finrank_mvHitIndecomposables_zero]
    · have := finrank_mvHitIndecomposables_eq_zero_of_lt_popcount (σ := Fin 0) (n := n' + 1)
        (by simp [Nat.popcount_pos_iff])
      simp [this]
  · simp [finrank_mvHitIndecomposables_zero]

/-- Kameko's hit dimension conjecture holds unconditionally in rank `1`. -/
theorem kamekoHitDimensionConjecture_one : KamekoHitDimensionConjecture 1 := by
  classical
  have hprod : (∏ i : Fin 1, (2 ^ (i.1 + 1) - 1)) = 1 := by simp
  rw [KamekoHitDimensionConjecture_iff, hprod]
  refine ⟨fun n ↦ ?_, 0, ?_⟩
  · by_cases h : ∃ s : ℕ, n = 2 ^ s - 1
    · rw [(finrank_mvHitIndecomposables_fin_one n).1 h]
    · rw [(finrank_mvHitIndecomposables_fin_one n).2 h]; omega
  · simpa using finrank_mvHitIndecomposables_zero (Fin 1)

/-- Sum's generic spike conjecture holds unconditionally in rank `1`. -/
theorem sumGenericSpikeConjecture_one : SumGenericSpikeConjecture 1 := by
  intro _ s _
  have hdeg : sumGenericSpikeDegree 1 s = 0 := by
    simp [sumGenericSpikeDegree]
  rw [hdeg, finrank_mvHitIndecomposables_zero]
  simp

end ConjecturesAndLowRank

end AlgebraicTopology
