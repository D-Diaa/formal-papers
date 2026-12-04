/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import PaperLib.Data.Fintype.OrderStatistic
public import TauCeti.Data.Finset.Inversions

import PaperLib.InformationTheory.Coding.RankModulation.KendallMetric

/-!
# Kendall's Inversion Distribution and Sen's Pairwise-Slope Confidence Interval

This module develops the finite-sample combinatorial and rank-statistical foundations of
Kendall's (1938) permutation inversion distribution on `Equiv.Perm (Fin k)` and Sen's (1968)
distribution-free confidence interval for a linear slope parameter based on order statistics of
pairwise slopes.

On `Equiv.Perm (Fin k)`, right-multiplication by the reversal `Fin.revPerm` complements the
inversion count relative to `k.choose 2`, yielding exact symmetry of the inversion count
distribution, full integer support `{0, ..., k.choose 2}`, and the Mahonian probability
generating function factorization via `PaperLib.Equiv.Perm.inversionVecEquiv`.

In `PaperLib.ProbabilityTheory`, two-sided permutation tail probabilities `kendallTailLevel` and
maximal admissible order-statistic ranks `kendallMaxRank` calibrate symmetric rank acceptance
regions. For paired observations `(t, y)` on `Fin k`, `pairwiseSlope`, `kendallResidualStat`,
`concordantPairCount`, and `discordantPairCount` link residual concordance to inversions of the
relative rank permutation `(Tuple.sort ε)⁻¹ * Tuple.sort t`, establishing Sen's exact test
inversion identity for `theilSenInterval` when pairwise slopes are distinct as well as exact
finite-sample coverage characterizations at the true linear slope without requiring distinct
pairwise slopes.

## Main definitions

- `PaperLib.ProbabilityTheory.OrderedIndexPair`: strictly ordered index pairs `(fst, snd)` in
  `Fin k` with `fst < snd`.
- `PaperLib.ProbabilityTheory.kendallTailLevel`: two-sided Kendall permutation tail probability
  `2 * #{σ | I(σ) ≤ r} / k!`.
- `PaperLib.ProbabilityTheory.kendallMaxRank`: largest admissible critical rank `r` satisfying
  `2 * r < k.choose 2` and `kendallTailLevel k r ≤ γ`.
- `PaperLib.ProbabilityTheory.pairwiseSlope`: divided-difference slope `(y j - y i) / (t j - t i)`
  on `OrderedIndexPair k`.
- `PaperLib.ProbabilityTheory.kendallResidualStat`: Kendall's unnormalized residual concordance
  statistic.
- `PaperLib.ProbabilityTheory.concordantPairCount`,
  `PaperLib.ProbabilityTheory.discordantPairCount`: counts of concordant and discordant ordered
  index pairs.
- `PaperLib.ProbabilityTheory.theilSenLower`, `PaperLib.ProbabilityTheory.theilSenUpper`,
  `PaperLib.ProbabilityTheory.theilSenInterval`: lower/upper order-statistic endpoints and closed
  Theil–Sen confidence interval.

## Main results

- `PaperLib.Equiv.Perm.card_inversions_mul_revPerm`,
  `PaperLib.Equiv.Perm.card_filter_inversions_eq_sub`,
  `PaperLib.Equiv.Perm.exists_perm_card_inversions_eq`,
  `PaperLib.Equiv.Perm.sum_pow_card_inversions`: reversal complementation, distributional
  symmetry, full support, and Mahonian generating function of permutation inversion counts.
- `PaperLib.ProbabilityTheory.card_orderedIndexPair`,
  `PaperLib.ProbabilityTheory.kendallTailLevel_zero`,
  `PaperLib.ProbabilityTheory.kendallTailLevel_one`,
  `PaperLib.ProbabilityTheory.card_filter_inversions_Icc_div_factorial`,
  `PaperLib.ProbabilityTheory.isGreatest_kendallMaxRank`: ordered pair cardinality, boundary tail
  levels, central interval mass, and maximal critical rank feasibility.
- `PaperLib.ProbabilityTheory.kendallResidualStat_eq_sum_sign_pairwiseSlope`,
  `PaperLib.ProbabilityTheory.concordantPairCount_add_discordantPairCount`,
  `PaperLib.ProbabilityTheory.kendallResidualStat_linear_eq_sub`,
  `PaperLib.ProbabilityTheory.kendallResidualStat_linear_eq_choose_two_sub_two_mul`,
  `PaperLib.ProbabilityTheory.discordantPairCount_eq_card_inversions_sort`: slope-sign
  representation and relative rank-inversion identity.
- `PaperLib.ProbabilityTheory.theilSenLower_le_theilSenUpper`,
  `PaperLib.ProbabilityTheory.abs_kendallResidualStat_lt_iff_mem_theilSenInterval`,
  `PaperLib.ProbabilityTheory.mem_theilSenInterval_linear_iff_discordantPairCount`,
  `PaperLib.ProbabilityTheory.mem_theilSenInterval_linear_iff_pairCounts`,
  `PaperLib.ProbabilityTheory.mem_theilSenInterval_linear_iff_card_inversions`: interval
  nonemptiness, Sen's exact test inversion, and finite-sample coverage characterizations.

## References

- M. G. Kendall, *A new measure of rank correlation*, Biometrika **30** (1938), no. 1–2, 81–93,
  `doi:10.1093/biomet/30.1-2.81`.
- P. K. Sen, *Estimates of the regression coefficient based on Kendall's tau*, J. Amer. Statist.
  Assoc. **63** (1968), no. 324, 1379–1389, `doi:10.1080/01621459.1968.10480934`.
- H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., John Wiley & Sons, 2003,
  `doi:10.1002/0471722162`.
- M. Hollander, D. A. Wolfe, and E. Chicken, *Nonparametric Statistical Methods*, 3rd ed.,
  John Wiley & Sons, 2015, `doi:10.1002/9781119196037`.

## Tags

Kendall tau, permutation inversions, Mahonian generating function, Theil-Sen estimator,
Sen confidence interval, nonparametric regression
-/

public section

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

private lemma card_filter_lt_fin (k : ℕ) :
    (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).card = k.choose 2 := by
  have heq : (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2) =
      Finset.univ.inversions ⇑(Fin.revPerm : Perm (Fin k)) := by
    rw [Finset.inversions_univ]; ext ⟨i, j⟩; simp [Fin.rev_lt_rev]
  rw [heq, ← kendallDist_one_left, kendallDist_one_revPerm]

private lemma mul_revPerm_mul_revPerm {k : ℕ} (σ : Perm (Fin k)) :
    σ * Fin.revPerm * Fin.revPerm = σ := by
  ext i; simp

/-- Right-multiplying a permutation of `Fin k` by `Fin.revPerm` complements its inversion count
with respect to `k.choose 2`. -/
theorem card_inversions_mul_revPerm {k : ℕ} (σ : Perm (Fin k)) :
    (Finset.univ.inversions ⇑(σ * Fin.revPerm : Perm (Fin k))).card +
      (Finset.univ.inversions ⇑σ).card = k.choose 2 := by
  have hbij : (Finset.univ.inversions ⇑(σ * Fin.revPerm : Perm (Fin k))).card =
      ((Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).filter
        fun p ↦ ¬ σ p.2 < σ p.1).card := by
    rw [Finset.inversions_univ]
    refine Finset.card_bij (fun p _ ↦ (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hij, hσ⟩
      simp only [Perm.mul_apply, Fin.revPerm_apply] at hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hij⟩, lt_asymm hσ⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      exact Prod.ext (Fin.rev_injective (Prod.ext_iff.mp h).2)
        (Fin.rev_injective (Prod.ext_iff.mp h).1)
    · intro ⟨u, v⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨huv_mem, hnlt⟩
      have huv : u < v := (Finset.mem_filter.mp huv_mem).2
      have hlt : σ u < σ v := lt_of_le_of_ne (not_lt.mp hnlt) (σ.injective.ne huv.ne)
      refine ⟨(Fin.rev v, Fin.rev u), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.rev_lt_rev.mpr huv, ?_⟩, by simp⟩
      simpa using hlt
  have hpos : Finset.univ.inversions ⇑σ =
      (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).filter fun p ↦ σ p.2 < σ p.1 := by
    rw [Finset.inversions_univ, Finset.filter_filter]
  rw [hbij, hpos, add_comm, Finset.card_filter_add_card_filter_not, card_filter_lt_fin]

/-- Symmetry of the permutation inversion count distribution on `Equiv.Perm (Fin k)` under
reflection `d ↦ k.choose 2 - d`. -/
theorem card_filter_inversions_eq_sub {k d : ℕ} (hd : d ≤ k.choose 2) :
    (Finset.univ.filter fun σ : Perm (Fin k) ↦
        (Finset.univ.inversions ⇑σ).card = k.choose 2 - d).card =
      (Finset.univ.filter fun σ : Perm (Fin k) ↦
        (Finset.univ.inversions ⇑σ).card = d).card := by
  refine Finset.card_bij (fun σ _ ↦ σ * Fin.revPerm) ?_ ?_ ?_
  · intro σ hσ
    have hcard := (Finset.mem_filter.mp hσ).2
    have hsum := card_inversions_mul_revPerm σ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro σ₁ _ σ₂ _ h
    have h' := congrArg (· * Fin.revPerm) h
    rwa [mul_revPerm_mul_revPerm, mul_revPerm_mul_revPerm] at h'
  · intro τ hτ
    have hcard := (Finset.mem_filter.mp hτ).2
    have hsum := card_inversions_mul_revPerm (τ * Fin.revPerm)
    rw [mul_revPerm_mul_revPerm] at hsum
    exact ⟨τ * Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      mul_revPerm_mul_revPerm τ⟩

private lemma exists_inversionVec_sum_eq :
    ∀ {m d : ℕ}, d ≤ (m + 1).choose 2 →
      ∃ x : ∀ i : Fin m, Fin (i.val + 2), (∑ i : Fin m, (x i : ℕ)) = d
  | 0, d, hd => ⟨fun i ↦ i.elim0, by
      have hd0 : d = 0 := by simpa using hd
      simp [hd0]⟩
  | n + 1, d, hd => by
      have hchoose : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
        simpa [add_comm] using Nat.choose_succ_succ (n + 1) 1
      have hsub : d - min d (n + 1) ≤ (n + 1).choose 2 := by omega
      obtain ⟨x₀, hx₀⟩ := exists_inversionVec_sum_eq hsub
      let f : ∀ i : Fin (n + 1), Fin (i.val + 2) := fun i ↦
        if h : i.val < n then ⟨(x₀ ⟨i.val, h⟩).val, by have := (x₀ ⟨i.val, h⟩).isLt; omega⟩
        else ⟨min d (n + 1), by omega⟩
      refine ⟨f, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hinit : (∑ i : Fin n, (f (Fin.castSucc i) : ℕ)) = ∑ i : Fin n, (x₀ i : ℕ) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [f, Fin.is_lt]
      have hlast : (f (Fin.last n) : ℕ) = min d (n + 1) := by simp [f]
      rw [hinit, hx₀, hlast]
      omega

/-- Every integer `d ≤ k.choose 2` arises as the inversion count of some permutation in
`Equiv.Perm (Fin k)`. -/
theorem exists_perm_card_inversions_eq {k d : ℕ} (hd : d ≤ k.choose 2) :
    ∃ σ : Perm (Fin k), (Finset.univ.inversions ⇑σ).card = d := by
  rcases k with _ | m
  · refine ⟨1, ?_⟩
    have hd0 : d = 0 := by simpa using hd
    simp [hd0]
  · obtain ⟨x, hx⟩ := exists_inversionVec_sum_eq hd
    refine ⟨(inversionVecEquiv (m + 1)).symm x, ?_⟩
    rw [← sum_inversionVec_eq_card_inversions, inversionVec_inversionVecEquiv_symm]
    exact hx

/-- Mahonian probability generating function factorization for permutation inversion counts on
`Equiv.Perm (Fin k)`: $\sum_{\sigma \in \mathfrak{S}_k} q^{I(\sigma)} =
\prod_{j=0}^{k-2} \sum_{i=0}^{j+1} q^i$. -/
theorem sum_pow_card_inversions {R : Type*} [CommSemiring R] (k : ℕ) (q : R) :
    (∑ σ : Perm (Fin k), q ^ (Finset.univ.inversions ⇑σ).card) =
      ∏ j : Fin (k - 1), ∑ i ∈ Finset.range (j.val + 2), q ^ i := by
  rw [← (inversionVecEquiv k).symm.sum_comp]
  have hterm : ∀ x : (∀ j : Fin (k - 1), Fin (j.val + 2)),
      q ^ (Finset.univ.inversions ⇑((inversionVecEquiv k).symm x)).card =
        ∏ j : Fin (k - 1), q ^ (x j : ℕ) := fun x ↦ by
    rw [← sum_inversionVec_eq_card_inversions, inversionVec_inversionVecEquiv_symm,
      Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  exact (Fintype.prod_sum (fun (j : Fin (k - 1)) (i : Fin (j.val + 2)) ↦ q ^ (i : ℕ))).symm.trans
    (Finset.prod_congr rfl fun j _ ↦ Fin.sum_univ_eq_sum_range (fun i ↦ q ^ i) (j.val + 2))

end PaperLib.Equiv.Perm

namespace PaperLib.ProbabilityTheory

open _root_.Equiv (Perm)

private lemma card_filter_inversions_eq_zero (k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin k) ↦
      (Finset.univ.inversions ⇑σ).card = 0).card = 1 := by
  have heq : (Finset.univ.filter fun σ : Perm (Fin k) ↦
      (Finset.univ.inversions ⇑σ).card = 0) = {(1 : Perm (Fin k))} := by
    ext σ
    simp [← PaperLib.Equiv.Perm.kendallDist_one_right]
  rw [heq, Finset.card_singleton]

private lemma card_filter_inversions_eq_one (k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin k) ↦
      (Finset.univ.inversions ⇑σ).card = 1).card = k - 1 := by
  have heq : (Finset.univ.filter fun σ : Perm (Fin k) ↦
      (Finset.univ.inversions ⇑σ).card = 1) =
      Finset.univ.filter fun σ : Perm (Fin k) ↦
        PaperLib.Equiv.Perm.kendallDist (1 : Perm (Fin k)) σ = 1 := by
    ext σ; simp [PaperLib.Equiv.Perm.kendallDist_one_left]
  rw [heq, PaperLib.Equiv.Perm.card_kendallSphere_one]

/-- Strictly ordered index pair `(fst, snd)` in `Fin k` with `fst < snd`. -/
@[ext]
structure OrderedIndexPair (k : ℕ) : Type where
  /-- Smaller index in `Fin k`. -/
  fst : Fin k
  /-- Larger index in `Fin k`. -/
  snd : Fin k
  /-- Strict ordering `fst < snd`. -/
  lt : fst < snd
  deriving DecidableEq

namespace OrderedIndexPair

/-- Strict inequality `p.fst ≠ p.snd` for an ordered index pair `p`. -/
theorem ne {k : ℕ} (p : OrderedIndexPair k) : p.fst ≠ p.snd :=
  p.lt.ne

/-- Canonical equivalence between `OrderedIndexPair k` and `{p : Fin k × Fin k // p.1 < p.2}`. -/
@[expose, simps]
def equivSubtype (k : ℕ) :
    OrderedIndexPair k ≃ {p : Fin k × Fin k // p.1 < p.2} where
  toFun p := ⟨(p.fst, p.snd), p.lt⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `OrderedIndexPair k` transferred from
`{p : Fin k × Fin k // p.1 < p.2}`. -/
instance instFintype (k : ℕ) : Fintype (OrderedIndexPair k) :=
  Fintype.ofEquiv {p : Fin k × Fin k // p.1 < p.2} (equivSubtype k).symm

end OrderedIndexPair

/-- There are exactly `k.choose 2` strictly ordered index pairs in `Fin k`. -/
theorem card_orderedIndexPair (k : ℕ) : Fintype.card (OrderedIndexPair k) = k.choose 2 := by
  rw [Fintype.card_congr (OrderedIndexPair.equivSubtype k), Fintype.card_subtype]
  exact PaperLib.Equiv.Perm.card_filter_lt_fin k

/-- Two-sided permutation tail probability $2 \, \#\{\sigma \in \mathfrak{S}_k : I(\sigma) \le r\}
/ k!$ for Kendall's inversion count at threshold $r$. -/
noncomputable def kendallTailLevel (k r : ℕ) : ℝ :=
  2 * ((Finset.univ.filter fun σ : Perm (Fin k) ↦
    (Finset.univ.inversions ⇑σ).card ≤ r).card : ℝ) / (Nat.factorial k : ℝ)

/-- Unfolding equation for `kendallTailLevel`. -/
theorem kendallTailLevel_def (k r : ℕ) :
    kendallTailLevel k r =
      2 * ((Finset.univ.filter fun σ : Perm (Fin k) ↦
        (Finset.univ.inversions ⇑σ).card ≤ r).card : ℝ) / (Nat.factorial k : ℝ) := by rfl

/-- At threshold `r = 0`, only the identity permutation has zero inversions, so
`kendallTailLevel k 0 = 2 / k!`. -/
theorem kendallTailLevel_zero (k : ℕ) :
    kendallTailLevel k 0 = 2 / (Nat.factorial k : ℝ) := by
  rw [kendallTailLevel_def]
  simp only [Nat.le_zero, card_filter_inversions_eq_zero, Nat.cast_one, mul_one]

/-- For `k ≥ 2`, exactly `k` permutations in `Equiv.Perm (Fin k)` have at most one inversion, so
`kendallTailLevel k 1 = 2 * k / k!`. -/
theorem kendallTailLevel_one {k : ℕ} (hk : 2 ≤ k) :
    kendallTailLevel k 1 = 2 * (k : ℝ) / (Nat.factorial k : ℝ) := by
  rw [kendallTailLevel_def]
  let s₀ := Finset.univ.filter fun σ : Perm (Fin k) ↦
    (Finset.univ.inversions ⇑σ).card = 0
  let s₁ := Finset.univ.filter fun σ : Perm (Fin k) ↦
    (Finset.univ.inversions ⇑σ).card = 1
  have hunion : (Finset.univ.filter fun σ : Perm (Fin k) ↦
      (Finset.univ.inversions ⇑σ).card ≤ 1) = s₀ ∪ s₁ := by
    ext σ; simp only [s₀, s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint s₀ s₁ := Finset.disjoint_left.mpr fun σ h0 h1 ↦ by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hcard : (s₀ ∪ s₁).card = k := by
    rw [Finset.card_union_of_disjoint hdisj, card_filter_inversions_eq_zero,
      card_filter_inversions_eq_one]
    omega
  rw [hunion, hcard]

/-- Whenever `2 * r < k.choose 2`, the uniform probability that the inversion count of a random
permutation in `Equiv.Perm (Fin k)` lies in `[r + 1, k.choose 2 - r - 1]` equals
`1 - kendallTailLevel k r`. -/
theorem card_filter_inversions_Icc_div_factorial {k r : ℕ} (hr : 2 * r < k.choose 2) :
    ((Finset.univ.filter fun σ : Perm (Fin k) ↦
        r + 1 ≤ (Finset.univ.inversions ⇑σ).card ∧
          (Finset.univ.inversions ⇑σ).card ≤ k.choose 2 - r - 1).card : ℝ) /
      (Nat.factorial k : ℝ) = 1 - kendallTailLevel k r := by
  -- Step 1: Partition `Perm (Fin k)` into lower tail `L`, middle `M`, and upper tail `U`.
  let L := Finset.univ.filter fun σ : Perm (Fin k) ↦ (Finset.univ.inversions ⇑σ).card ≤ r
  let M := Finset.univ.filter fun σ : Perm (Fin k) ↦
    r + 1 ≤ (Finset.univ.inversions ⇑σ).card ∧
      (Finset.univ.inversions ⇑σ).card ≤ k.choose 2 - r - 1
  let U := Finset.univ.filter fun σ : Perm (Fin k) ↦
    k.choose 2 - r ≤ (Finset.univ.inversions ⇑σ).card
  have hLM : Disjoint L M := Finset.disjoint_left.mpr fun σ hL hM ↦ by
    have := (Finset.mem_filter.mp hL).2; have := (Finset.mem_filter.mp hM).2; omega
  have hLM_U : Disjoint (L ∪ M) U := Finset.disjoint_left.mpr fun σ hLM' hU ↦ by
    have := (Finset.mem_filter.mp hU).2
    rcases Finset.mem_union.mp hLM' with hL | hM
    · have := (Finset.mem_filter.mp hL).2; omega
    · have := (Finset.mem_filter.mp hM).2; omega
  have huniv : L ∪ M ∪ U = Finset.univ := by
    ext σ
    simp only [L, M, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  -- Step 2: Match `U` and `L` via reversal complementation `σ ↦ σ * Fin.revPerm`.
  have hUL : U.card = L.card := by
    refine Finset.card_bij (fun σ _ ↦ σ * Fin.revPerm) ?_ ?_ ?_
    · intro σ hσ
      have := (Finset.mem_filter.mp hσ).2
      have := PaperLib.Equiv.Perm.card_inversions_mul_revPerm σ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro σ₁ _ σ₂ _ h
      have h' := congrArg (· * Fin.revPerm) h
      simpa using h'
    · intro τ hτ
      have := (Finset.mem_filter.mp hτ).2
      have hsum := PaperLib.Equiv.Perm.card_inversions_mul_revPerm (τ * Fin.revPerm)
      have hinv : τ * Fin.revPerm * Fin.revPerm = τ := by ext i; simp
      rw [hinv] at hsum
      exact ⟨τ * Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hinv⟩
  -- Step 3: Sum the partition cardinalities to `k!` and convert to probabilities.
  have htot : L.card + M.card + L.card = k.factorial := by
    calc
      L.card + M.card + L.card = (L ∪ M).card + U.card := by
        rw [Finset.card_union_of_disjoint hLM, hUL]
      _ = (L ∪ M ∪ U).card := (Finset.card_union_of_disjoint hLM_U).symm
      _ = k.factorial := by rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have htotR : 2 * (L.card : ℝ) + (M.card : ℝ) = (k.factorial : ℝ) := by
    have hcast : ((L.card + M.card + L.card : ℕ) : ℝ) = (k.factorial : ℝ) :=
      congrArg Nat.cast htot
    push_cast at hcast; linarith
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [kendallTailLevel_def]
  change (M.card : ℝ) / (k.factorial : ℝ) = 1 - 2 * (L.card : ℝ) / (k.factorial : ℝ)
  field_simp [hfac_ne]; linarith

/-- If `2 * r < k.choose 2` and `kendallTailLevel k r < 1`, then the central inversion interval
`[r + 1, k.choose 2 - r - 1]` is nonempty (`r + 1 ≤ k.choose 2 - r - 1`). -/
theorem add_one_le_choose_two_sub_of_kendallTailLevel_lt_one {k r : ℕ}
    (hr : 2 * r < k.choose 2) (hlt : kendallTailLevel k r < 1) :
    r + 1 ≤ k.choose 2 - r - 1 := by
  have hpos : 0 < ((Finset.univ.filter fun σ : Perm (Fin k) ↦
      r + 1 ≤ (Finset.univ.inversions ⇑σ).card ∧
        (Finset.univ.inversions ⇑σ).card ≤ k.choose 2 - r - 1).card : ℝ) /
      (Nat.factorial k : ℝ) := by
    rw [card_filter_inversions_Icc_div_factorial hr]; linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hcard_pos : 0 < (Finset.univ.filter fun σ : Perm (Fin k) ↦
      r + 1 ≤ (Finset.univ.inversions ⇑σ).card ∧
        (Finset.univ.inversions ⇑σ).card ≤ k.choose 2 - r - 1).card := by
    have := mul_pos hpos hfac_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hfac_pos)] at this
    exact_mod_cast this
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcard_pos
  exact (Finset.mem_filter.mp hσ).2.1.trans (Finset.mem_filter.mp hσ).2.2

/-- Largest rank threshold `r` satisfying `2 * r < k.choose 2` and `kendallTailLevel k r ≤ γ`,
totalized to `0` when no such rank exists. -/
noncomputable def kendallMaxRank (k : ℕ) (γ : ℝ) : ℕ :=
  ((Finset.range (k.choose 2)).filter fun r ↦ 2 * r < k.choose 2 ∧ kendallTailLevel k r ≤ γ).sup id

/-- Unfolding equation for `kendallMaxRank`. -/
theorem kendallMaxRank_def (k : ℕ) (γ : ℝ) :
    kendallMaxRank k γ =
      ((Finset.range (k.choose 2)).filter
        fun r ↦ 2 * r < k.choose 2 ∧ kendallTailLevel k r ≤ γ).sup id := by rfl

/-- Every admissible rank `r` with `2 * r < k.choose 2` and `kendallTailLevel k r ≤ γ` is at most
`kendallMaxRank k γ`. -/
theorem le_kendallMaxRank {k r : ℕ} {γ : ℝ}
    (hr : 2 * r < k.choose 2) (hγ : kendallTailLevel k r ≤ γ) :
    r ≤ kendallMaxRank k γ := by
  rw [kendallMaxRank_def]
  exact Finset.le_sup (f := id) <| Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr, hγ⟩

/-- Feasibility of a nontrivial two-sided permutation test (`2 / k! ≤ γ < 1`) forces sample size
`3 ≤ k`. -/
theorem three_le_of_two_div_factorial_lt_one {k : ℕ} {γ : ℝ}
    (hlo : 2 / (Nat.factorial k : ℝ) ≤ γ) (hhi : γ < 1) : 3 ≤ k := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hgtN : 2 < k.factorial := by
    exact_mod_cast (div_lt_one hfac_pos).mp (lt_of_le_of_lt hlo hhi)
  rcases k with _ | _ | _ | k'
  · norm_num at hgtN
  · norm_num at hgtN
  · norm_num at hgtN
  · omega

/-- When `2 / k! ≤ γ < 1`, `kendallMaxRank k γ` is the greatest integer `r` satisfying
`2 * r < k.choose 2` and `kendallTailLevel k r ≤ γ`. -/
theorem isGreatest_kendallMaxRank {k : ℕ} {γ : ℝ}
    (hlo : 2 / (Nat.factorial k : ℝ) ≤ γ) (hhi : γ < 1) :
    IsGreatest {r : ℕ | 2 * r < k.choose 2 ∧ kendallTailLevel k r ≤ γ} (kendallMaxRank k γ) := by
  have hk3 : 3 ≤ k := three_le_of_two_div_factorial_lt_one hlo hhi
  have hchoose : 3 ≤ k.choose 2 := by simpa using Nat.choose_le_choose 2 hk3
  let s := (Finset.range (k.choose 2)).filter fun r ↦ 2 * r < k.choose 2 ∧ kendallTailLevel k r ≤ γ
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, by rwa [kendallTailLevel_zero]⟩⟩
  have hsup_eq : kendallMaxRank k γ = s.max' hs_ne := by
    rw [kendallMaxRank_def, ← Finset.sup'_eq_sup hs_ne, Finset.max'_eq_sup']
  exact ⟨by rw [hsup_eq]; exact (Finset.mem_filter.mp (s.max'_mem hs_ne)).2,
    fun r hr ↦ le_kendallMaxRank hr.1 hr.2⟩

/-- When `2 / k! ≤ γ < 1`, `2 * kendallMaxRank k γ < k.choose 2`. -/
theorem two_mul_kendallMaxRank_lt {k : ℕ} {γ : ℝ}
    (hlo : 2 / (Nat.factorial k : ℝ) ≤ γ) (hhi : γ < 1) :
    2 * kendallMaxRank k γ < k.choose 2 :=
  (isGreatest_kendallMaxRank hlo hhi).1.1

/-- When `2 / k! ≤ γ < 1`, `kendallTailLevel k (kendallMaxRank k γ) ≤ γ`. -/
theorem kendallTailLevel_kendallMaxRank_le {k : ℕ} {γ : ℝ}
    (hlo : 2 / (Nat.factorial k : ℝ) ≤ γ) (hhi : γ < 1) :
    kendallTailLevel k (kendallMaxRank k γ) ≤ γ :=
  (isGreatest_kendallMaxRank hlo hhi).1.2

/-- When `2 / k! ≤ γ < 1`, the central inversion interval at `kendallMaxRank k γ` satisfies
`kendallMaxRank k γ + 1 ≤ k.choose 2 - kendallMaxRank k γ - 1`. -/
theorem kendallMaxRank_add_one_le_choose_two_sub {k : ℕ} {γ : ℝ}
    (hlo : 2 / (Nat.factorial k : ℝ) ≤ γ) (hhi : γ < 1) :
    kendallMaxRank k γ + 1 ≤ k.choose 2 - kendallMaxRank k γ - 1 :=
  add_one_le_choose_two_sub_of_kendallTailLevel_lt_one
    (two_mul_kendallMaxRank_lt hlo hhi)
    (lt_of_le_of_lt (kendallTailLevel_kendallMaxRank_le hlo hhi) hhi)

section SlopesAndConcordance

variable {k : ℕ}

private lemma sign_mul_real (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    try simp
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    ring
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    ring
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    ring
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
    ring

private lemma sign_mul_self_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    Real.sign a * Real.sign a = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero a ha with h | h <;> simp [h]

/-- Pairwise divided-difference slope `(y p.snd - y p.fst) / (t p.snd - t p.fst)` on strictly
ordered index pairs `p : OrderedIndexPair k`. -/
noncomputable def pairwiseSlope (t y : Fin k → ℝ) (p : OrderedIndexPair k) : ℝ :=
  (y p.snd - y p.fst) / (t p.snd - t p.fst)

/-- Function-level unfolding equation for `pairwiseSlope`. -/
theorem pairwiseSlope_def (t y : Fin k → ℝ) :
    pairwiseSlope t y = fun p ↦ (y p.snd - y p.fst) / (t p.snd - t p.fst) := by rfl

/-- Pointwise evaluation of `pairwiseSlope`. -/
@[grind =]
theorem pairwiseSlope_apply (t y : Fin k → ℝ) (p : OrderedIndexPair k) :
    pairwiseSlope t y p = (y p.snd - y p.fst) / (t p.snd - t p.fst) := by rfl

/-- Under injective design points `t`, adding a linear trend `β₀ * t` shifts every pairwise slope
by `β₀`. -/
theorem pairwiseSlope_linear_add {t ε : Fin k → ℝ} (ht : Function.Injective t) (β₀ : ℝ)
    (p : OrderedIndexPair k) :
    pairwiseSlope t (fun i ↦ β₀ * t i + ε i) p = β₀ + pairwiseSlope t ε p := by
  have hne : t p.snd - t p.fst ≠ 0 := sub_ne_zero.mpr (ht.ne p.lt.ne')
  simp only [pairwiseSlope_apply]; field_simp [hne]; ring

/-- Kendall's unnormalized concordance statistic between design differences `t j - t i` and fitted
residual differences `(y j - β * t j) - (y i - β * t i)` across ordered index pairs. -/
noncomputable def kendallResidualStat (t y : Fin k → ℝ) (β : ℝ) : ℝ :=
  ∑ p : OrderedIndexPair k,
    Real.sign (t p.snd - t p.fst) * Real.sign ((y p.snd - β * t p.snd) - (y p.fst - β * t p.fst))

/-- Unfolding equation for `kendallResidualStat`. -/
theorem kendallResidualStat_def (t y : Fin k → ℝ) (β : ℝ) :
    kendallResidualStat t y β =
      ∑ p : OrderedIndexPair k,
        Real.sign (t p.snd - t p.fst) *
          Real.sign ((y p.snd - β * t p.snd) - (y p.fst - β * t p.fst)) := by rfl

/-- When the design points `t` are distinct, `kendallResidualStat t y β` equals the sum of signs
of `pairwiseSlope t y p - β` over all ordered index pairs `p`. -/
theorem kendallResidualStat_eq_sum_sign_pairwiseSlope {t y : Fin k → ℝ}
    (ht : Function.Injective t) (β : ℝ) :
    kendallResidualStat t y β =
      ∑ p : OrderedIndexPair k, Real.sign (pairwiseSlope t y p - β) := by
  rw [kendallResidualStat_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hne : t p.snd - t p.fst ≠ 0 := sub_ne_zero.mpr (ht.ne p.lt.ne')
  have hprod : (y p.snd - β * t p.snd) - (y p.fst - β * t p.fst) =
      (t p.snd - t p.fst) * (pairwiseSlope t y p - β) := by
    simp only [pairwiseSlope_apply]; field_simp [hne]; ring
  rw [hprod, sign_mul_real, ← mul_assoc, sign_mul_self_of_ne_zero hne, one_mul]

/-- Number of concordant ordered pairs `(i, j)` (`i < j`) satisfying
`0 < (t j - t i) * (ε j - ε i)`. -/
noncomputable def concordantPairCount (t ε : Fin k → ℝ) : ℕ :=
  (Finset.univ.filter fun p : OrderedIndexPair k ↦
    0 < (t p.snd - t p.fst) * (ε p.snd - ε p.fst)).card

/-- Unfolding equation for `concordantPairCount`. -/
theorem concordantPairCount_def (t ε : Fin k → ℝ) :
    concordantPairCount t ε =
      (Finset.univ.filter fun p : OrderedIndexPair k ↦
        0 < (t p.snd - t p.fst) * (ε p.snd - ε p.fst)).card := by rfl

/-- Number of discordant ordered pairs `(i, j)` (`i < j`) satisfying
`(t j - t i) * (ε j - ε i) < 0`. -/
noncomputable def discordantPairCount (t ε : Fin k → ℝ) : ℕ :=
  (Finset.univ.filter fun p : OrderedIndexPair k ↦
    (t p.snd - t p.fst) * (ε p.snd - ε p.fst) < 0).card

/-- Unfolding equation for `discordantPairCount`. -/
theorem discordantPairCount_def (t ε : Fin k → ℝ) :
    discordantPairCount t ε =
      (Finset.univ.filter fun p : OrderedIndexPair k ↦
        (t p.snd - t p.fst) * (ε p.snd - ε p.fst) < 0).card := by rfl

/-- When both `t` and `ε` are tie-free (`Function.Injective`), every ordered pair is either
concordant or discordant, so their counts sum to `k.choose 2`. -/
theorem concordantPairCount_add_discordantPairCount {t ε : Fin k → ℝ}
    (ht : Function.Injective t) (hε : Function.Injective ε) :
    concordantPairCount t ε + discordantPairCount t ε = k.choose 2 := by
  rw [concordantPairCount_def, discordantPairCount_def]
  have hneg : (Finset.univ.filter fun p : OrderedIndexPair k ↦
      (t p.snd - t p.fst) * (ε p.snd - ε p.fst) < 0) =
      Finset.univ.filter fun p : OrderedIndexPair k ↦
        ¬ 0 < (t p.snd - t p.fst) * (ε p.snd - ε p.fst) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hne : (t p.snd - t p.fst) * (ε p.snd - ε p.fst) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (ht.ne p.lt.ne')) (sub_ne_zero.mpr (hε.ne p.lt.ne'))
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩
  rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_univ, card_orderedIndexPair]

private lemma sum_sign_eq_card_pos_sub_card_neg {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i : ι, Real.sign (g i)) =
      ((Finset.univ.filter fun i : ι ↦ 0 < g i).card : ℝ) -
        ((Finset.univ.filter fun i : ι ↦ g i < 0).card : ℝ) := by
  have hterm : ∀ i : ι, Real.sign (g i) =
      (if 0 < g i then (1 : ℝ) else 0) - (if g i < 0 then (1 : ℝ) else 0) := fun i ↦ by
    rcases lt_trichotomy (g i) 0 with h | h | h
    · rw [Real.sign_of_neg h]; split_ifs <;> linarith
    · rw [h, Real.sign_zero]; simp
    · rw [Real.sign_of_pos h]; split_ifs <;> linarith
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_boole]

/-- At the true slope `β₀` of `y i = β₀ * t i + ε i`, `kendallResidualStat` equals the difference
between concordant and discordant pair counts of `(t, ε)`. -/
theorem kendallResidualStat_linear_eq_sub (t ε : Fin k → ℝ) (β₀ : ℝ) :
    kendallResidualStat t (fun i ↦ β₀ * t i + ε i) β₀ =
      (concordantPairCount t ε : ℝ) - (discordantPairCount t ε : ℝ) := by
  rw [kendallResidualStat_def, concordantPairCount_def, discordantPairCount_def]
  have hcongr : ∀ p : OrderedIndexPair k,
      Real.sign (t p.snd - t p.fst) *
          Real.sign (((β₀ * t p.snd + ε p.snd) - β₀ * t p.snd) -
            ((β₀ * t p.fst + ε p.fst) - β₀ * t p.fst)) =
        Real.sign ((t p.snd - t p.fst) * (ε p.snd - ε p.fst)) := fun p ↦ by
    have hsub : ((β₀ * t p.snd + ε p.snd) - β₀ * t p.snd) -
        ((β₀ * t p.fst + ε p.fst) - β₀ * t p.fst) = ε p.snd - ε p.fst := by ring
    rw [hsub, ← sign_mul_real]
  simp_rw [hcongr]
  exact sum_sign_eq_card_pos_sub_card_neg _

/-- For tie-free `t` and `ε`, `kendallResidualStat` at the true slope `β₀` equals
`k.choose 2 - 2 * discordantPairCount t ε`. -/
theorem kendallResidualStat_linear_eq_choose_two_sub_two_mul {t ε : Fin k → ℝ}
    (ht : Function.Injective t) (hε : Function.Injective ε) (β₀ : ℝ) :
    kendallResidualStat t (fun i ↦ β₀ * t i + ε i) β₀ =
      (k.choose 2 : ℝ) - 2 * (discordantPairCount t ε : ℝ) := by
  rw [kendallResidualStat_linear_eq_sub]
  have hsum : (concordantPairCount t ε : ℝ) + (discordantPairCount t ε : ℝ) =
      (k.choose 2 : ℝ) := by exact_mod_cast concordantPairCount_add_discordantPairCount ht hε
  linarith

/-- For tie-free `t` and `ε`, `discordantPairCount t ε` equals the inversion count of the relative
rank permutation `(Tuple.sort ε)⁻¹ * Tuple.sort t`. -/
theorem discordantPairCount_eq_card_inversions_sort {t ε : Fin k → ℝ}
    (ht : Function.Injective t) (hε : Function.Injective ε) :
    discordantPairCount t ε =
      (Finset.univ.inversions ⇑((Tuple.sort ε)⁻¹ * Tuple.sort t)).card := by
  -- Step 1: Express order-preservation of `Tuple.sort` for injective `t` and `ε`.
  have hst : StrictMono (t ∘ Tuple.sort t) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
  have hsε : StrictMono (ε ∘ Tuple.sort ε) :=
    (Tuple.monotone_sort ε).strictMono_of_injective (hε.comp (Tuple.sort ε).injective)
  have ht_iff : ∀ a b : Fin k, (Tuple.sort t)⁻¹ a < (Tuple.sort t)⁻¹ b ↔ t a < t b := fun a b ↦ by
    simpa [Function.comp_apply] using
      (hst.lt_iff_lt (a := (Tuple.sort t)⁻¹ a) (b := (Tuple.sort t)⁻¹ b)).symm
  have hε_iff : ∀ a b : Fin k, (Tuple.sort ε)⁻¹ a < (Tuple.sort ε)⁻¹ b ↔ ε a < ε b := fun a b ↦ by
    simpa [Function.comp_apply] using
      (hsε.lt_iff_lt (a := (Tuple.sort ε)⁻¹ a) (b := (Tuple.sort ε)⁻¹ b)).symm
  -- Step 2: Rewrite the inversion count as Kendall distance of inverse sorting permutations.
  have hkd : (Finset.univ.inversions ⇑((Tuple.sort ε)⁻¹ * Tuple.sort t)).card =
      PaperLib.Equiv.Perm.kendallDist ((Tuple.sort t)⁻¹) ((Tuple.sort ε)⁻¹) := by
    rw [PaperLib.Equiv.Perm.kendallDist_eq_inversions, inv_inv]
  rw [hkd, PaperLib.Equiv.Perm.kendallDist_eq_card_discordantPairs, discordantPairCount_def]
  -- Step 3: Biject unordered discordant index pairs onto `OrderedIndexPair k`.
  symm
  refine Finset.card_bij
    (fun p hp ↦ if h : p.1 < p.2 then ⟨p.1, p.2, h⟩
      else ⟨p.2, p.1, lt_of_le_of_ne (not_lt.mp h) (Finset.mem_filter.mp hp).2.1.symm⟩)
    ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨-, hε_lt, ht_lt⟩
    rw [ht_iff] at ht_lt; rw [hε_iff] at hε_lt
    by_cases huv : u < v
    · simp only [huv, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt) (sub_neg.mpr hε_lt)⟩
    · simp only [huv, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mul_neg_of_neg_of_pos (sub_neg.mpr ht_lt) (sub_pos.mpr hε_lt)⟩
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    have ht₁ : t u₁ < t v₁ := (ht_iff u₁ v₁).mp (Finset.mem_filter.mp hp₁).2.2.2
    have ht₂ : t u₂ < t v₂ := (ht_iff u₂ v₂).mp (Finset.mem_filter.mp hp₂).2.2.2
    by_cases h₁ : u₁ < v₁ <;> by_cases h₂ : u₂ < v₂ <;>
      simp only [h₁, h₂, ↓reduceDIte, OrderedIndexPair.mk.injEq] at heq
    · exact Prod.ext heq.1 heq.2
    · exfalso; rw [heq.1, heq.2] at ht₁; exact lt_asymm ht₁ ht₂
    · exfalso; rw [heq.1, heq.2] at ht₁; exact lt_asymm ht₁ ht₂
    · exact Prod.ext heq.2 heq.1
  · intro ⟨i, j, hij⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases mul_neg_iff.mp hq with ⟨ht_pos, hε_neg⟩ | ⟨ht_neg, hε_pos⟩
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.ne,
        (hε_iff j i).mpr (sub_neg.mp hε_neg), (ht_iff i j).mpr (sub_pos.mp ht_pos)⟩,
        by simp [hij]⟩
    · have hnot : ¬ j < i := lt_asymm hij
      exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.ne.symm,
        (hε_iff i j).mpr (sub_pos.mp hε_pos), (ht_iff j i).mpr (sub_neg.mp ht_neg)⟩,
        by simp [hnot]⟩

/-- Positive rescaling `t i ↦ t i / v` (`0 < v`) preserves `concordantPairCount`. -/
theorem concordantPairCount_div_const (t ε : Fin k → ℝ) {v : ℝ} (hv : 0 < v) :
    concordantPairCount (fun i ↦ t i / v) ε = concordantPairCount t ε := by
  rw [concordantPairCount_def, concordantPairCount_def]; congr 1; ext p
  have hdiv : (t p.snd / v - t p.fst / v) * (ε p.snd - ε p.fst) =
      ((t p.snd - t p.fst) * (ε p.snd - ε p.fst)) / v := by ring
  simp [hdiv, div_pos_iff_of_pos_right hv]

/-- Positive rescaling `t i ↦ t i / v` (`0 < v`) preserves `discordantPairCount`. -/
theorem discordantPairCount_div_const (t ε : Fin k → ℝ) {v : ℝ} (hv : 0 < v) :
    discordantPairCount (fun i ↦ t i / v) ε = discordantPairCount t ε := by
  rw [discordantPairCount_def, discordantPairCount_def]; congr 1; ext p
  have hdiv : (t p.snd / v - t p.fst / v) * (ε p.snd - ε p.fst) =
      ((t p.snd - t p.fst) * (ε p.snd - ε p.fst)) / v := by ring
  simp [hdiv, div_lt_iff₀ hv]

end SlopesAndConcordance

section TheilSenInterval

variable {k : ℕ}

/-- Lower endpoint of Sen's pairwise-slope confidence interval at rank `r`: the `(r + 1)`-th
smallest pairwise slope (`0`-indexed rank `r`), totalized to `0` when
`¬ (2 * r < Fintype.card (OrderedIndexPair k))`. -/
noncomputable def theilSenLower (t y : Fin k → ℝ) (r : ℕ) : ℝ :=
  if h : 2 * r < Fintype.card (OrderedIndexPair k) then
    Fintype.orderStatistic ⟨r, by omega⟩ (pairwiseSlope t y)
  else 0

/-- Unfolding equation for `theilSenLower`. -/
theorem theilSenLower_def (t y : Fin k → ℝ) (r : ℕ) :
    theilSenLower t y r =
      if h : 2 * r < Fintype.card (OrderedIndexPair k) then
        Fintype.orderStatistic ⟨r, by omega⟩ (pairwiseSlope t y)
      else 0 := by rfl

/-- Evaluation of `theilSenLower` in the valid regime `2 * r < k.choose 2`. -/
theorem theilSenLower_of_two_mul_lt {r : ℕ} (t y : Fin k → ℝ) (hr : 2 * r < k.choose 2) :
    theilSenLower t y r =
      Fintype.orderStatistic ⟨r, by rw [card_orderedIndexPair]; omega⟩ (pairwiseSlope t y) := by
  have hr' : 2 * r < Fintype.card (OrderedIndexPair k) := by rwa [card_orderedIndexPair]
  rw [theilSenLower_def]; split_ifs; rfl

/-- Upper endpoint of Sen's pairwise-slope confidence interval at rank `r`: the
`(k.choose 2 - r)`-th smallest pairwise slope (`0`-indexed rank `m - 1 - r`), totalized to `0`
when `¬ (2 * r < Fintype.card (OrderedIndexPair k))`. -/
noncomputable def theilSenUpper (t y : Fin k → ℝ) (r : ℕ) : ℝ :=
  if h : 2 * r < Fintype.card (OrderedIndexPair k) then
    Fintype.orderStatistic ⟨Fintype.card (OrderedIndexPair k) - 1 - r, by omega⟩
      (pairwiseSlope t y)
  else 0

/-- Unfolding equation for `theilSenUpper`. -/
theorem theilSenUpper_def (t y : Fin k → ℝ) (r : ℕ) :
    theilSenUpper t y r =
      if h : 2 * r < Fintype.card (OrderedIndexPair k) then
        Fintype.orderStatistic ⟨Fintype.card (OrderedIndexPair k) - 1 - r, by omega⟩
          (pairwiseSlope t y)
      else 0 := by rfl

/-- Evaluation of `theilSenUpper` in the valid regime `2 * r < k.choose 2`. -/
theorem theilSenUpper_of_two_mul_lt {r : ℕ} (t y : Fin k → ℝ) (hr : 2 * r < k.choose 2) :
    theilSenUpper t y r =
      Fintype.orderStatistic
        ⟨Fintype.card (OrderedIndexPair k) - 1 - r, by have := card_orderedIndexPair k; omega⟩
        (pairwiseSlope t y) := by
  have hr' : 2 * r < Fintype.card (OrderedIndexPair k) := by rwa [card_orderedIndexPair]
  rw [theilSenUpper_def]; split_ifs; rfl

/-- Sen's closed confidence interval `[theilSenLower t y r, theilSenUpper t y r]` of order-statistic
pairwise slopes. -/
noncomputable def theilSenInterval (t y : Fin k → ℝ) (r : ℕ) : Set ℝ :=
  Set.Icc (theilSenLower t y r) (theilSenUpper t y r)

/-- Unfolding equation for `theilSenInterval`. -/
theorem theilSenInterval_def (t y : Fin k → ℝ) (r : ℕ) :
    theilSenInterval t y r = Set.Icc (theilSenLower t y r) (theilSenUpper t y r) := by rfl

/-- Membership characterization for `theilSenInterval`. -/
@[grind =]
theorem mem_theilSenInterval_iff {t y : Fin k → ℝ} {r : ℕ} {β : ℝ} :
    β ∈ theilSenInterval t y r ↔ theilSenLower t y r ≤ β ∧ β ≤ theilSenUpper t y r := by
  rw [theilSenInterval_def, Set.mem_Icc]

/-- `theilSenLower t y r ≤ theilSenUpper t y r` holds unconditionally, so `theilSenInterval t y r`
is always nonempty. -/
theorem theilSenLower_le_theilSenUpper (t y : Fin k → ℝ) (r : ℕ) :
    theilSenLower t y r ≤ theilSenUpper t y r := by
  rw [theilSenLower_def, theilSenUpper_def]
  split_ifs with h
  · exact Fintype.orderStatistic_mono (pairwiseSlope t y) (Fin.mk_le_mk.mpr (by omega))
  · exact le_rfl

/-- **Sen's Exact Test-Inversion Theorem**: when design points `t` and pairwise slopes
`pairwiseSlope t y` are both injective and `2 * r < k.choose 2`, the Kendall residual test
accepts `β` (`|kendallResidualStat t y β| < k.choose 2 - 2 * r`) if and only if
`β ∈ theilSenInterval t y r`. -/
theorem abs_kendallResidualStat_lt_iff_mem_theilSenInterval {r : ℕ} {t y : Fin k → ℝ}
    (ht : Function.Injective t) (hs : Function.Injective (pairwiseSlope t y))
    (hr : 2 * r < k.choose 2) (β : ℝ) :
    |kendallResidualStat t y β| < (k.choose 2 : ℝ) - 2 * (r : ℝ) ↔
      β ∈ theilSenInterval t y r := by
  -- Step 1: Trichotomy-partition `OrderedIndexPair k` around `β` (`A_lt`, `A_eq`, `A_gt`).
  let s := pairwiseSlope t y
  let A_lt := Finset.univ.filter fun p : OrderedIndexPair k ↦ s p < β
  let A_eq := Finset.univ.filter fun p : OrderedIndexPair k ↦ s p = β
  let A_gt := Finset.univ.filter fun p : OrderedIndexPair k ↦ β < s p
  have hdisj1 : Disjoint A_lt A_eq := Finset.disjoint_left.mpr fun p h1 h2 ↦
    ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj2 : Disjoint (A_lt ∪ A_eq) A_gt := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    have hgt := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact lt_asymm (Finset.mem_filter.mp h1).2 hgt
    · exact ne_of_gt hgt (Finset.mem_filter.mp h2).2
  have huniv : A_lt ∪ A_eq ∪ A_gt = Finset.univ := by
    ext p
    simp only [A_lt, A_eq, A_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy (s p) β with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsum_card : A_lt.card + A_eq.card + A_gt.card = k.choose 2 := by
    calc
      A_lt.card + A_eq.card + A_gt.card = (A_lt ∪ A_eq).card + A_gt.card := by
        rw [Finset.card_union_of_disjoint hdisj1]
      _ = (A_lt ∪ A_eq ∪ A_gt).card := (Finset.card_union_of_disjoint hdisj2).symm
      _ = k.choose 2 := by rw [huniv, Finset.card_univ, card_orderedIndexPair]
  have hcard_le : (Finset.univ.filter fun p : OrderedIndexPair k ↦ s p ≤ β).card =
      A_lt.card + A_eq.card := by
    have heq : (Finset.univ.filter fun p : OrderedIndexPair k ↦ s p ≤ β) = A_lt ∪ A_eq := by
      ext p; simp [A_lt, A_eq, le_iff_lt_or_eq]
    rw [heq, Finset.card_union_of_disjoint hdisj1]
  -- Step 2: Use injectivity of `s` (`A_eq.card ≤ 1`) and express `kendallResidualStat`.
  have hA_eq_le : A_eq.card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
    hs ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
  have hstat : kendallResidualStat t y β = (A_gt.card : ℝ) - (A_lt.card : ℝ) := by
    rw [kendallResidualStat_eq_sum_sign_pairwiseSlope ht β, sum_sign_eq_card_pos_sub_card_neg]
    have hpos : (Finset.univ.filter fun p : OrderedIndexPair k ↦ 0 < s p - β) = A_gt := by
      ext p; simp [A_gt, s, sub_pos]
    have hneg : (Finset.univ.filter fun p : OrderedIndexPair k ↦ s p - β < 0) = A_lt := by
      ext p; simp [A_lt, s, sub_neg]
    change ((Finset.univ.filter fun p : OrderedIndexPair k ↦ 0 < s p - β).card : ℝ) -
      ((Finset.univ.filter fun p : OrderedIndexPair k ↦ s p - β < 0).card : ℝ) = _
    rw [hpos, hneg]
  -- Step 3: Reduce both sides to integer inequalities via order-statistic counting.
  rw [hstat, mem_theilSenInterval_iff, theilSenLower_of_two_mul_lt t y hr,
    theilSenUpper_of_two_mul_lt t y hr, Fintype.orderStatistic_le_iff, ← not_lt,
    Fintype.orderStatistic_lt_iff]
  change |(A_gt.card : ℝ) - (A_lt.card : ℝ)| < (k.choose 2 : ℝ) - 2 * (r : ℝ) ↔
    r < (Finset.univ.filter fun p : OrderedIndexPair k ↦ s p ≤ β).card ∧
      ¬ (Fintype.card (OrderedIndexPair k) - 1 - r < A_lt.card)
  rw [hcard_le, card_orderedIndexPair, abs_lt]
  have habs_iff : (-(k.choose 2 - 2 * (r : ℝ)) < (A_gt.card : ℝ) - (A_lt.card : ℝ) ∧
      (A_gt.card : ℝ) - (A_lt.card : ℝ) < (k.choose 2 : ℝ) - 2 * (r : ℝ)) ↔
      (-((k.choose 2 : ℤ) - 2 * (r : ℤ)) < (A_gt.card : ℤ) - (A_lt.card : ℤ) ∧
        (A_gt.card : ℤ) - (A_lt.card : ℤ) < (k.choose 2 : ℤ) - 2 * (r : ℤ)) := by
    constructor <;> intro ⟨h1, h2⟩ <;> constructor
    · exact_mod_cast (by linarith :
        -((k.choose 2 : ℝ) - 2 * (r : ℝ)) < (A_gt.card : ℝ) - (A_lt.card : ℝ))
    · exact_mod_cast h2
    · have h1' : -((k.choose 2 : ℝ) - 2 * (r : ℝ)) < (A_gt.card : ℝ) - (A_lt.card : ℝ) := by
        exact_mod_cast h1
      linarith
    · exact_mod_cast h2
  rw [habs_iff]; omega

/-- **Finite-Sample Coverage Characterization (Discordant Form)**: under `y i = β₀ * t i + ε i`
with tie-free `t` and `ε` and `2 * r < k.choose 2`, `β₀ ∈ theilSenInterval t y r` holds if and
only if `r + 1 ≤ discordantPairCount t ε ∧ discordantPairCount t ε ≤ k.choose 2 - r - 1`
(without requiring distinct pairwise slopes). -/
theorem mem_theilSenInterval_linear_iff_discordantPairCount {r : ℕ} {t ε : Fin k → ℝ}
    (ht : Function.Injective t) (hε : Function.Injective ε) (hr : 2 * r < k.choose 2) (β₀ : ℝ) :
    β₀ ∈ theilSenInterval t (fun i ↦ β₀ * t i + ε i) r ↔
      r + 1 ≤ discordantPairCount t ε ∧ discordantPairCount t ε ≤ k.choose 2 - r - 1 := by
  let y : Fin k → ℝ := fun i ↦ β₀ * t i + ε i
  -- Step 1: Identify `{p | pairwiseSlope t y p < β₀}` and `{p | pairwiseSlope t y p ≤ β₀}`
  -- with the set of discordant pairs.
  have hlt_eq : (Finset.univ.filter fun p : OrderedIndexPair k ↦ pairwiseSlope t y p < β₀) =
      Finset.univ.filter fun p : OrderedIndexPair k ↦
        (t p.snd - t p.fst) * (ε p.snd - ε p.fst) < 0 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
    rw [pairwiseSlope_linear_add ht β₀ p, add_lt_iff_neg_left, pairwiseSlope_apply,
      div_neg_iff, mul_neg_iff]
    tauto
  have hle_eq : (Finset.univ.filter fun p : OrderedIndexPair k ↦ pairwiseSlope t y p ≤ β₀) =
      Finset.univ.filter fun p : OrderedIndexPair k ↦ pairwiseSlope t y p < β₀ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : pairwiseSlope t y p ≠ β₀ := by
      rw [pairwiseSlope_linear_add ht β₀ p, ne_eq, add_eq_left, pairwiseSlope_apply]
      exact div_ne_zero (sub_ne_zero.mpr (hε.ne p.lt.ne')) (sub_ne_zero.mpr (ht.ne p.lt.ne'))
    exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩
  -- Step 2: Translate interval membership to order-statistic counting inequalities.
  rw [mem_theilSenInterval_iff, theilSenLower_of_two_mul_lt t y hr,
    theilSenUpper_of_two_mul_lt t y hr, Fintype.orderStatistic_le_iff, ← not_lt,
    Fintype.orderStatistic_lt_iff]
  change r < (Finset.univ.filter fun p : OrderedIndexPair k ↦ pairwiseSlope t y p ≤ β₀).card ∧
      ¬ (Fintype.card (OrderedIndexPair k) - 1 - r <
        (Finset.univ.filter fun p : OrderedIndexPair k ↦ pairwiseSlope t y p < β₀).card) ↔ _
  rw [hle_eq, hlt_eq, ← discordantPairCount_def, card_orderedIndexPair]; omega

/-- **Finite-Sample Coverage Characterization (Symmetric Concordant/Discordant Form)**: under
`y i = β₀ * t i + ε i` with tie-free `t` and `ε` and `2 * r < k.choose 2`,
`β₀ ∈ theilSenInterval t y r` holds if and only if both `concordantPairCount t ε` and
`discordantPairCount t ε` are at most `k.choose 2 - r - 1`. -/
theorem mem_theilSenInterval_linear_iff_pairCounts {r : ℕ} {t ε : Fin k → ℝ}
    (ht : Function.Injective t) (hε : Function.Injective ε) (hr : 2 * r < k.choose 2) (β₀ : ℝ) :
    β₀ ∈ theilSenInterval t (fun i ↦ β₀ * t i + ε i) r ↔
      concordantPairCount t ε ≤ k.choose 2 - r - 1 ∧
        discordantPairCount t ε ≤ k.choose 2 - r - 1 := by
  rw [mem_theilSenInterval_linear_iff_discordantPairCount ht hε hr β₀]
  have := concordantPairCount_add_discordantPairCount ht hε
  omega

/-- **Finite-Sample Coverage Characterization (Rank-Inversion Form)**: under
`y i = β₀ * t i + ε i` with tie-free `t` and `ε` and `2 * r < k.choose 2`, coverage of `β₀` by
`theilSenInterval t y r` is equivalent to the inversion count of `(Tuple.sort ε)⁻¹ * Tuple.sort t`
lying in `[r + 1, k.choose 2 - r - 1]`. -/
theorem mem_theilSenInterval_linear_iff_card_inversions {r : ℕ} {t ε : Fin k → ℝ}
    (ht : Function.Injective t) (hε : Function.Injective ε) (hr : 2 * r < k.choose 2) (β₀ : ℝ) :
    β₀ ∈ theilSenInterval t (fun i ↦ β₀ * t i + ε i) r ↔
      r + 1 ≤ (Finset.univ.inversions ⇑((Tuple.sort ε)⁻¹ * Tuple.sort t)).card ∧
        (Finset.univ.inversions ⇑((Tuple.sort ε)⁻¹ * Tuple.sort t)).card ≤
          k.choose 2 - r - 1 := by
  rw [mem_theilSenInterval_linear_iff_discordantPairCount ht hε hr β₀,
    discordantPairCount_eq_card_inversions_sort ht hε]

end TheilSenInterval

section Benchmarks

/-- Exact uniform permutation inversion probabilities on `Equiv.Perm (Fin 3)`:
`(1/6, 1/3, 1/3, 1/6)` across `d = 0, 1, 2, 3`, with `kendallTailLevel 3 0 = 1 / 3` and
`kendallMaxRank 3 (1 / 2) = 0`. -/
theorem kendall_inversion_probs_fin_three :
    ((Finset.univ.filter fun σ : Perm (Fin 3) ↦
        (Finset.univ.inversions ⇑σ).card = 0).card : ℝ) / (Nat.factorial 3 : ℝ) = 1 / 6 ∧
    ((Finset.univ.filter fun σ : Perm (Fin 3) ↦
        (Finset.univ.inversions ⇑σ).card = 1).card : ℝ) / (Nat.factorial 3 : ℝ) = 1 / 3 ∧
    ((Finset.univ.filter fun σ : Perm (Fin 3) ↦
        (Finset.univ.inversions ⇑σ).card = 2).card : ℝ) / (Nat.factorial 3 : ℝ) = 1 / 3 ∧
    ((Finset.univ.filter fun σ : Perm (Fin 3) ↦
        (Finset.univ.inversions ⇑σ).card = 3).card : ℝ) / (Nat.factorial 3 : ℝ) = 1 / 6 ∧
    kendallTailLevel 3 0 = 1 / 3 ∧
    kendallMaxRank 3 (1 / 2) = 0 := by
  have hc0 : (Finset.univ.filter fun σ : Perm (Fin 3) ↦
      (Finset.univ.inversions ⇑σ).card = 0).card = 1 := card_filter_inversions_eq_zero 3
  have hc1 : (Finset.univ.filter fun σ : Perm (Fin 3) ↦
      (Finset.univ.inversions ⇑σ).card = 1).card = 2 := card_filter_inversions_eq_one 3
  have hc2 : (Finset.univ.filter fun σ : Perm (Fin 3) ↦
      (Finset.univ.inversions ⇑σ).card = 2).card = 2 := by
    have h2 := PaperLib.Equiv.Perm.card_filter_inversions_eq_sub (k := 3) (d := 1) (by decide)
    have h32 : (3 : ℕ).choose 2 - 1 = 2 := by decide
    rwa [h32, hc1] at h2
  have hc3 : (Finset.univ.filter fun σ : Perm (Fin 3) ↦
      (Finset.univ.inversions ⇑σ).card = 3).card = 1 := by
    have h3 := PaperLib.Equiv.Perm.card_filter_inversions_eq_sub (k := 3) (d := 0) (by decide)
    have h30 : (3 : ℕ).choose 2 - 0 = 3 := by decide
    rwa [h30, hc0] at h3
  have htl0 : kendallTailLevel 3 0 = 1 / 3 := by
    rw [kendallTailLevel_zero]; norm_num [Nat.factorial]
  have htl1 : kendallTailLevel 3 1 = 1 := by
    rw [kendallTailLevel_one (by decide)]; norm_num [Nat.factorial]
  have hmr : kendallMaxRank 3 (1 / 2) = 0 := by
    have hlt2 : 2 * kendallMaxRank 3 (1 / 2) < (3 : ℕ).choose 2 :=
      two_mul_kendallMaxRank_lt (by norm_num [Nat.factorial]) (by norm_num)
    have hle_tl : kendallTailLevel 3 (kendallMaxRank 3 (1 / 2)) ≤ 1 / 2 :=
      kendallTailLevel_kendallMaxRank_le (by norm_num [Nat.factorial]) (by norm_num)
    have hchoose : (3 : ℕ).choose 2 = 3 := by decide
    rcases hk : kendallMaxRank 3 (1 / 2) with _ | _ | n
    · rfl
    · rw [hk, htl1] at hle_tl; linarith
    · omega
  rw [hc0, hc1, hc2, hc3, htl0, hmr]
  norm_num [Nat.factorial]

/-- Concrete `Fin 3` benchmark for `theilSenInterval`: for `t = ![0, 1, 3]` and `y = ![1, 3, 4]`,
the three pairwise slopes are `2`, `1`, and `1 / 2`, so at rank `r = 0` Sen's confidence interval
is `[1 / 2, 2]`. -/
theorem theilSenInterval_fin_three_example :
    theilSenInterval (![0, 1, 3] : Fin 3 → ℝ) (![1, 3, 4] : Fin 3 → ℝ) 0 =
      Set.Icc (1 / 2 : ℝ) 2 := by
  let t : Fin 3 → ℝ := ![0, 1, 3]
  let y : Fin 3 → ℝ := ![1, 3, 4]
  have hs_vals : ∀ p : OrderedIndexPair 3,
      pairwiseSlope t y p = 2 ∨ pairwiseSlope t y p = 1 ∨ pairwiseSlope t y p = 1 / 2 := by
    rintro ⟨i, j, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · left; norm_num [pairwiseSlope_apply, t, y]
    · right; left; norm_num [pairwiseSlope_apply, t, y]
    · right; right; norm_num [pairwiseSlope_apply, t, y]
  have hp01 : pairwiseSlope t y ⟨0, 1, by decide⟩ = 2 := by
    norm_num [pairwiseSlope_apply, t, y]
  have hp12 : pairwiseSlope t y ⟨1, 2, by decide⟩ = 1 / 2 := by
    norm_num [pairwiseSlope_apply, t, y]
  have hlo_le : theilSenLower t y 0 ≤ 1 / 2 := by
    rw [theilSenLower_of_two_mul_lt t y (by decide), Fintype.orderStatistic_le_iff]
    exact Finset.card_pos.mpr ⟨⟨1, 2, by decide⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hp12]⟩⟩
  have hle_lo : (1 / 2 : ℝ) ≤ theilSenLower t y 0 := by
    rw [theilSenLower_of_two_mul_lt t y (by decide)]
    refine Fintype.le_orderStatistic_of_forall_le _ fun p ↦ ?_
    rcases hs_vals p with h | h | h <;> linarith
  have hhi_le : theilSenUpper t y 0 ≤ 2 := by
    rw [theilSenUpper_of_two_mul_lt t y (by decide)]
    refine Fintype.orderStatistic_le_of_forall_le _ fun p ↦ ?_
    rcases hs_vals p with h | h | h <;> linarith
  have hle_hi : (2 : ℝ) ≤ theilSenUpper t y 0 := by
    rw [theilSenUpper_of_two_mul_lt t y (by decide), ← not_lt, Fintype.orderStatistic_lt_iff]
    have hsub : (Finset.univ.filter fun p : OrderedIndexPair 3 ↦ pairwiseSlope t y p < 2) ⊆
        Finset.univ.erase ⟨0, 1, by decide⟩ := fun p hp ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ by
        have hlt := (Finset.mem_filter.mp hp).2
        rw [heq] at hlt
        linarith [hp01], Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_orderedIndexPair] at hcard
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    simp only [card_orderedIndexPair, h3, not_lt]; omega
  rw [theilSenInterval_def, le_antisymm hlo_le hle_lo, le_antisymm hhi_le hle_hi]

end Benchmarks

end PaperLib.ProbabilityTheory

end
