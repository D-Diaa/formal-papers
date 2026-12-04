module

public import PaperLib.Probability.MixingCutoff.Basic
public import PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositions
public import Mathlib.Combinatorics.Derangements.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Derangements.Exponential

/-!
# Diaconis–Shahshahani Fixed-Point Lower Bound and Aldous–Diaconis Cut-Off

This module proves the Diaconis–Shahshahani (1981) fixed-point lower bound and the Aldous–Diaconis
cut-off at $t_n = \frac{1}{2} n \log n$ for the random transpositions walk on $\mathfrak{S}_n =
\mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$, building on the driving distribution and quantitative
upper bound established in `PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositions`:

1. **Fixed-point event and derangement asymptotics**: `Equiv.Perm.hasFixedPointFinset`, exact
   cardinality $n! - D_n$, exact uniform probability $1 - D_n / n!$, and convergence to $1 -
   e^{-1}$ as $n \to \infty$.
2. **Untouched-card coupling and Bonferroni lower bound**: coupling the $k$-step random
   transpositions walk to $2k$ uniform card draws, Bonferroni/inclusion-exclusion Poisson lower
   bound on `Equiv.Perm.hasFixedPointFinset`, and the asymptotic lower bound
   $$\|\nu_n^{\star k_n} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}} \ge e^{-1} - e^{-e^{2c}} -
   \varepsilon$$
   for $k_n \le \frac{1}{2} n \log n - c n$ ($c > 0$).
3. **Aldous–Diaconis cut-off**: Chebyshev second-moment bound on untouched cards and Markov's
   inequality for uniform fixed points yield `ProbabilityTheory.HasCutoff` at
   $t_n = \frac{1}{2} n \log n$.

## Main declarations

- `Equiv.Perm.hasFixedPointFinset`, `Equiv.Perm.hasFixedPointFinset_def`,
  `Equiv.Perm.mem_hasFixedPointFinset_iff`, `Equiv.Perm.card_hasFixedPointFinset`.
- `TauCeti.uniformProb_hasFixedPointFinset`, `TauCeti.tendsto_uniformProb_hasFixedPointFinset`,
  `TauCeti.uncovered_prob_le_groupConvPow_hasFixedPointFinset`,
  `TauCeti.diaconis_shahshahani_lower_bound_randomTranspositions`,
  `TauCeti.hasCutoff_randomTranspositions`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Nat Topology

/-! ### 1. Fixed-Point Set on $\mathfrak{S}_n$ -/

namespace Equiv.Perm

/-- The finite set of permutations in $\mathfrak{S}_n$ having at least one fixed point. -/
def hasFixedPointFinset (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ ∃ i : Fin n, σ i = i

/-- Unfolding formula for `Equiv.Perm.hasFixedPointFinset`. -/
theorem hasFixedPointFinset_def (n : ℕ) :
    hasFixedPointFinset n = Finset.univ.filter fun σ : Perm (Fin n) ↦ ∃ i : Fin n, σ i = i := rfl

/-- Membership in `Equiv.Perm.hasFixedPointFinset n` is equivalent to having a fixed point. -/
@[simp, grind =]
theorem mem_hasFixedPointFinset_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ hasFixedPointFinset n ↔ ∃ i : Fin n, σ i = i := by simp [hasFixedPointFinset_def]

/-- The cardinality of `Equiv.Perm.hasFixedPointFinset n` is $n! - D_n$. -/
theorem card_hasFixedPointFinset (n : ℕ) :
    (hasFixedPointFinset n).card = (n !) - numDerangements n := by
  classical
  have hcompl : (Finset.univ.filter fun σ : Perm (Fin n) ↦ ¬ ∃ i : Fin n, σ i = i).card =
      numDerangements n := by
    rw [← card_derangements_fin_eq_numDerangements (n := n), Fintype.card_subtype]
    congr 1; ext σ
    simp [mem_derangements_iff_fixedPoints_eq_empty, Set.eq_empty_iff_forall_notMem,
      Function.IsFixedPt]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Perm (Fin n))))
    (p := fun σ : Perm (Fin n) ↦ ∃ i : Fin n, σ i = i)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hcompl] at hsum
  rw [hasFixedPointFinset_def]; omega

end Equiv.Perm

namespace TauCeti

/-! ### 2. Fixed-Point Lower Bound and Aldous–Diaconis Cut-Off -/

/-- Exact uniform probability of having at least one fixed point in $\mathfrak{S}_n$:
$U_{\mathfrak{S}_n}(\mathrm{hasFixedPointFinset}\,n) = 1 - D_n / n!$. -/
theorem uniformProb_hasFixedPointFinset (n : ℕ) :
    ∑ σ ∈ Equiv.Perm.hasFixedPointFinset n, uniformProb (Equiv.Perm (Fin n)) σ =
      1 - (numDerangements n : ℝ) / (n ! : ℝ) := by
  have hfact_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hle : numDerangements n ≤ n ! := by
    rw [← card_derangements_fin_eq_numDerangements (n := n)]
    exact (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_perm, Fintype.card_fin])
  simp only [uniformProb_apply, Finset.sum_const, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
  rw [Equiv.Perm.card_hasFixedPointFinset, Nat.cast_sub hle]; field_simp [hfact_pos.ne']

/-- Asymptotic uniform probability of having at least one fixed point:
$U_{\mathfrak{S}_n}(\mathrm{hasFixedPointFinset}\,n) \to 1 - e^{-1}$ as $n \to \infty$. -/
theorem tendsto_uniformProb_hasFixedPointFinset :
    Tendsto (fun n ↦ ∑ σ ∈ Equiv.Perm.hasFixedPointFinset n, uniformProb (Equiv.Perm (Fin n)) σ)
      atTop (𝓝 (1 - Real.exp (-1))) := by
  simp_rw [uniformProb_hasFixedPointFinset]
  exact tendsto_const_nhds.sub numDerangements_tendsto_inv_e

private def swapProd {n : ℕ} : ∀ k : ℕ, (Fin k → Fin n × Fin n) → Equiv.Perm (Fin n)
  | 0, _ => 1
  | k + 1, w => Equiv.swap (w 0).1 (w 0).2 * swapProd k (fun i ↦ w i.succ)

private lemma swapProd_apply_eq_self {n : ℕ} : ∀ (k : ℕ) (w : Fin k → Fin n × Fin n) (a : Fin n),
    (∀ t : Fin k, (w t).1 ≠ a ∧ (w t).2 ≠ a) → swapProd k w a = a
  | 0, _, _, _ => rfl
  | k + 1, w, a, h => by
    simp only [swapProd, Equiv.Perm.coe_mul, Function.comp_apply,
      swapProd_apply_eq_self k (fun i ↦ w i.succ) a fun i ↦ h i.succ]
    exact Equiv.swap_apply_of_ne_of_ne (h 0).1.symm (h 0).2.symm

private lemma sum_groupConvPow_randomTranspositionDist_mul {n : ℕ} [NeZero n] (k : ℕ)
    (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), groupConvPow (randomTranspositionDist n) k σ * f σ =
      (1 / (n : ℝ) ^ (2 * k)) * ∑ w : Fin k → Fin n × Fin n, f (swapProd k w) := by
  induction k generalizing f with
  | zero =>
    rw [groupConvPow_zero, mul_zero, pow_zero, div_one, one_mul,
      Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · rw [Pi.single_eq_same, one_mul, Fintype.sum_unique]; rfl
    · intro σ _ hσ; rw [Pi.single_eq_of_ne hσ, zero_mul]
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  | succ k ih =>
    have hconv : ∑ σ : Equiv.Perm (Fin n),
          groupConvPow (randomTranspositionDist n) (k + 1) σ * f σ =
        ∑ τ : Equiv.Perm (Fin n), randomTranspositionDist n τ *
          ∑ ρ : Equiv.Perm (Fin n), groupConvPow (randomTranspositionDist n) k ρ * f (τ * ρ) := by
      simp_rw [groupConvPow_succ, groupConv_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ fun σ ↦ by
          simp only [Equiv.coe_mulLeft, mul_assoc, mul_inv_cancel_left]
    rw [hconv]; simp_rw [ih, ← mul_assoc, mul_comm (randomTranspositionDist n _), mul_assoc]
    rw [← Finset.mul_sum, sum_randomTranspositionDist_mul_real, ← mul_assoc,
      show (1 / (n : ℝ) ^ (2 * k)) * (1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) ^ (2 * (k + 1)) by
        rw [mul_add, mul_one, pow_add]; ring]
    congr 1; rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin n × Fin n)) _ _ fun _ ↦ rfl

private def drawsEquivPairs (n k : ℕ) : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) where
  toFun ω t := (ω ⟨2 * t.val, by omega⟩, ω ⟨2 * t.val + 1, by omega⟩)
  invFun w i :=
    if i.val % 2 = 0 then (w ⟨i.val / 2, by omega⟩).1 else (w ⟨i.val / 2, by omega⟩).2
  left_inv ω := funext fun ⟨i, hi⟩ ↦ by
    by_cases h : i % 2 = 0
    · simp only [ite_eq_left h]; congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [ite_eq_right h]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv w := funext fun ⟨t, ht⟩ ↦ Prod.ext
    (by simp only [ite_eq_left (show (2 * t) % 2 = 0 by omega)]
        congr 2; exact Fin.ext (by dsimp; omega))
    (by simp only [ite_eq_right (show (2 * t + 1) % 2 ≠ 0 by omega)]
        congr 2; exact Fin.ext (by dsimp; omega))

private lemma untouched_iff_drawsEquivPairs {n k : ℕ} (ω : Fin (2 * k) → Fin n) (a : Fin n) :
    (∀ t : Fin (2 * k), ω t ≠ a) ↔
      ∀ s : Fin k, (drawsEquivPairs n k ω s).1 ≠ a ∧ (drawsEquivPairs n k ω s).2 ≠ a :=
  ⟨fun h s ↦ ⟨h ⟨2 * s.val, by omega⟩, h ⟨2 * s.val + 1, by omega⟩⟩, fun h ⟨i, hi⟩ ↦ by
    have hs := h ⟨i / 2, by omega⟩
    by_cases he : i % 2 = 0
    · rw [show (⟨i, hi⟩ : Fin (2 * k)) = ⟨2 * (i / 2), by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hs.1
    · rw [show (⟨i, hi⟩ : Fin (2 * k)) = ⟨2 * (i / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hs.2⟩

/-- **Untouched-card coupling inequality**: the uniform probability that $2k$ draws from
$\mathrm{Fin}\,n$ miss at least one card is a lower bound on the probability that $k$ random
transpositions produce a permutation with at least one fixed point. -/
theorem uncovered_prob_le_groupConvPow_hasFixedPointFinset {n : ℕ} [NeZero n] (k : ℕ) :
    (uniformOn (Set.univ : Set (Fin (2 * k) → Fin n))).real (uncoveredEvent n (2 * k)) ≤
      ∑ σ ∈ Equiv.Perm.hasFixedPointFinset n, groupConvPow (randomTranspositionDist n) k σ := by
  classical
  rw [uniformOn_real_uncoveredEvent,
    show ∑ σ ∈ Equiv.Perm.hasFixedPointFinset n, groupConvPow (randomTranspositionDist n) k σ =
        ∑ σ : Equiv.Perm (Fin n), groupConvPow (randomTranspositionDist n) k σ *
          (if σ ∈ Equiv.Perm.hasFixedPointFinset n then (1 : ℝ) else 0) by
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1; ext σ; simp,
    sum_groupConvPow_randomTranspositionDist_mul, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Fintype.sum_equiv (drawsEquivPairs n k) _ _ fun _ ↦ rfl,
    show ((Finset.univ.filter (fun ω : Fin (2 * k) → Fin n ↦ ¬ Function.Surjective ω)).card : ℝ) =
      ∑ ω : Fin (2 * k) → Fin n, if ¬ Function.Surjective ω then (1 : ℝ) else 0 by
        rw [Finset.sum_boole]]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hsurj : Function.Surjective ω
  · simp only [hsurj, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
  · rw [ite_eq_left hsurj]
    simp only [Function.Surjective, not_forall, not_exists] at hsurj
    obtain ⟨a, ha⟩ := hsurj
    rw [ite_eq_left (Equiv.Perm.mem_hasFixedPointFinset_iff.mpr
      ⟨a, swapProd_apply_eq_self k _ a ((untouched_iff_drawsEquivPairs ω a).mp ha)⟩)]

private lemma uncovered_prob_antitone {n : ℕ} (hn : 1 ≤ n) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) :
    (uniformOn (Set.univ : Set (Fin m₂ → Fin n))).real (uncoveredEvent n m₂) ≤
      (uniformOn (Set.univ : Set (Fin m₁ → Fin n))).real (uncoveredEvent n m₁) := by
  classical
  rw [uniformOn_real_uncoveredEvent, uniformOn_real_uncoveredEvent]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let e : (Fin m₂ → Fin n) ≃ (Fin m₁ → Fin n) × (Fin (m₂ - m₁) → Fin n) :=
    (Equiv.arrowCongr (finCongr (Nat.add_sub_cancel' h12).symm) (Equiv.refl (Fin n))).trans
      ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin n))).trans
        (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin (m₂ - m₁)) (Fin n)))
  let S₂ := Finset.univ.filter (fun ω : Fin m₂ → Fin n ↦ ¬ Function.Surjective ω)
  let S₁ := Finset.univ.filter (fun ω : Fin m₁ → Fin n ↦ ¬ Function.Surjective ω)
  have hcard : S₂.card ≤ S₁.card * n ^ (m₂ - m₁) := by
    have hsub : S₂.image e ⊆ S₁ ×ˢ (Finset.univ : Finset (Fin (m₂ - m₁) → Fin n)) := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨ω, hω, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsurj ↦ ?_⟩,
        Finset.mem_univ _⟩
      apply (Finset.mem_filter.mp hω).2; intro y; obtain ⟨i, hi⟩ := hsurj y
      exact ⟨Fin.cast (Nat.add_sub_cancel' h12) (Fin.castAdd (m₂ - m₁) i),
        by simpa [e, finSumFinEquiv] using hi⟩
    calc S₂.card = (S₂.image e).card := (Finset.card_image_of_injective S₂ e.injective).symm
      _ ≤ (S₁ ×ˢ (Finset.univ : Finset (Fin (m₂ - m₁) → Fin n))).card := Finset.card_le_card hsub
      _ = S₁.card * n ^ (m₂ - m₁) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin]
  have hcast : (S₂.card : ℝ) ≤ (S₁.card : ℝ) * (n : ℝ) ^ (m₂ - m₁) := by exact_mod_cast hcard
  rw [div_le_div_iff₀ (pow_pos hn_pos m₂) (pow_pos hn_pos m₁)]
  calc (S₂.card : ℝ) * (n : ℝ) ^ m₁ ≤ (S₁.card : ℝ) * (n : ℝ) ^ (m₂ - m₁) * (n : ℝ) ^ m₁ :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = (S₁.card : ℝ) * (n : ℝ) ^ m₂ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h12]

private lemma alternating_sum_choose (s : ℕ) (hs : 1 ≤ s) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (s.choose j : ℝ) =
      (-1 : ℝ) ^ k * ((s - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : s.choose (k + 1) = (s - 1).choose k + (s - 1).choose (k + 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel hs).symm]
      exact Nat.choose_succ_succ (s - 1) k
    rw [hpas, Nat.cast_add, pow_succ]; ring

private lemma bonferroni_lower_bound_uncovered {n : ℕ} (hn : 1 ≤ n) (m r : ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * r),
        (-1 : ℝ) ^ (j - 1) * (n.choose j : ℝ) * (1 - (j : ℝ) / (n : ℝ)) ^ m ≤
      (uniformOn (Set.univ : Set (Fin m → Fin n))).real (uncoveredEvent n m) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [uniformOn_real_uncoveredEvent]
  let miss (ω : Fin m → Fin n) : Finset (Fin n) := Finset.univ.filter fun a ↦ ∀ t : Fin m, ω t ≠ a
  have hpoint : ∀ ω : Fin m → Fin n,
      ∑ j ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ (j - 1) * ((miss ω).card.choose j : ℝ) ≤
        if ¬ Function.Surjective ω then (1 : ℝ) else 0 := fun ω ↦ by
    by_cases hs0 : (miss ω).card = 0
    · have hsurj : Function.Surjective ω := fun a ↦ by
        by_contra hno; push Not at hno
        have hpos : 0 < (miss ω).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, hno⟩⟩
        omega
      rw [ite_eq_right (not_not.mpr hsurj), Finset.sum_eq_zero fun j hj ↦ by
        rw [hs0, Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hj).1; omega)]; simp]
    · have hnsurj : ¬ Function.Surjective ω := fun hsurj ↦ by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
        obtain ⟨t, ht⟩ := hsurj a; exact (Finset.mem_filter.mp ha).2 t ht
      rw [ite_eq_left hnsurj]
      have halt := alternating_sum_choose (miss ω).card (Nat.pos_of_ne_zero hs0) (2 * r)
      rw [show (-1 : ℝ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num, one_mul] at halt
      have hsplit : ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * ((miss ω).card.choose j : ℝ) =
          1 - ∑ j ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ (j - 1) * ((miss ω).card.choose j : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        rw [sub_eq_add_neg, add_comm]; congr 1; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
            by have := Finset.mem_Icc.mp hj; omega⟩)
          (fun i _ ↦ by simp [pow_succ])
      have : (0 : ℝ) ≤ (((miss ω).card - 1).choose (2 * r) : ℝ) := Nat.cast_nonneg _
      linarith
  have hcount_j : ∀ j : ℕ, ∑ ω : Fin m → Fin n, ((miss ω).card.choose j : ℝ) =
      (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) ^ m := fun j ↦ by
    have hnat : ∑ ω : Fin m → Fin n, (miss ω).card.choose j = n.choose j * (n - j) ^ m := by
      have h1 : ∀ ω : Fin m → Fin n, (miss ω).card.choose j =
          ((Finset.univ.powersetCard j : Finset (Finset (Fin n))).filter fun J ↦ J ⊆ miss ω).card :=
        fun ω ↦ by
          rw [← Finset.card_powersetCard j (miss ω)]
          congr 1; ext J; simp [Finset.mem_powersetCard, and_comm]
      simp_rw [h1, Finset.card_filter]; rw [Finset.sum_comm]
      have hinner : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          (∑ ω : Fin m → Fin n, if J ⊆ miss ω then 1 else 0) = (n - j) ^ m := fun J hJ ↦ by
        rw [← Finset.card_filter,
          show Finset.univ.filter (fun ω : Fin m → Fin n ↦ J ⊆ miss ω) =
            Fintype.piFinset (fun _ : Fin m ↦ Jᶜ) by
              ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
                Finset.mem_compl, Finset.subset_iff, miss]
              exact ⟨fun h t ht ↦ h ht t rfl, fun h a ha t ht ↦ h t (ht ▸ ha)⟩,
          Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hJ).2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hnat
  have hsum_eq : (∑ ω : Fin m → Fin n, ∑ j ∈ Finset.Icc 1 (2 * r),
        (-1 : ℝ) ^ (j - 1) * ((miss ω).card.choose j : ℝ)) / (n : ℝ) ^ m =
      ∑ j ∈ Finset.Icc 1 (2 * r),
        (-1 : ℝ) ^ (j - 1) * (n.choose j : ℝ) * (1 - (j : ℝ) / (n : ℝ)) ^ m := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, hcount_j j]
    by_cases hjn : j ≤ n
    · rw [Nat.cast_sub hjn, mul_assoc, mul_div_assoc, mul_div_assoc, ← div_pow]
      congr 2; congr 1; field_simp [hn_pos.ne']
    · have h0 : n.choose j = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hjn)
      simp [h0]
  rw [← hsum_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [show ((Finset.univ.filter (fun ω : Fin m → Fin n ↦ ¬ Function.Surjective ω)).card : ℝ) =
      ∑ ω : Fin m → Fin n, if ¬ Function.Surjective ω then (1 : ℝ) else 0 by rw [Finset.sum_boole]]
  exact Finset.sum_le_sum fun ω _ ↦ hpoint ω

private lemma tendsto_bonferroni_term (c : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) *
        (1 - (j : ℝ) / (n : ℝ)) ^ ⌊(n : ℝ) * Real.log (n : ℝ) - 2 * c * (n : ℝ)⌋₊)
      atTop (𝓝 ((Real.exp (2 * c)) ^ j / (j ! : ℝ))) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) / (n : ℝ) ^ j) atTop (𝓝 (1 / (j ! : ℝ))) := by
    have hprod_lim : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range j, (1 - (i : ℝ) / (n : ℝ)))
        atTop (𝓝 (∏ _i ∈ Finset.range j, (1 : ℝ))) :=
      tendsto_finsetProd (Finset.range j) fun i _ ↦ by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine Tendsto.congr' (EventuallyEq.symm ?_)
      (by simpa using hprod_lim.const_mul (1 / (j ! : ℝ)))
    filter_upwards [eventually_ge_atTop (max j 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_max_right j 1).trans hn
    have hjf_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hch : (n.choose j : ℝ) = (n.descFactorial j : ℝ) / (j ! : ℝ) :=
      eq_div_of_mul_eq hjf_ne (by
        have : (j ! : ℝ) * (n.choose j : ℝ) = (n.descFactorial j : ℝ) := by
          exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n j).symm
        linarith)
    have hprod_desc : (n.descFactorial j : ℝ) = ∏ i ∈ Finset.range j, ((n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i hi ↦
        Nat.cast_sub (le_trans (Finset.mem_range.mp hi).le ((le_max_left j 1).trans hn))
    rw [hch, hprod_desc, div_div, mul_comm (j ! : ℝ), ← div_div, div_eq_inv_mul (a := _ / _)]
    congr 1
    rw [show (n : ℝ) ^ j = ∏ _i ∈ Finset.range j, (n : ℝ) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by field_simp [hn_pos.ne']
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ j *
        (1 - (j : ℝ) / (n : ℝ)) ^ ⌊(n : ℝ) * Real.log (n : ℝ) - 2 * c * (n : ℝ)⌋₊)
      atTop (𝓝 ((Real.exp (2 * c)) ^ j)) := by
    have hexp_lim : Tendsto (fun n : ℕ ↦ (j : ℝ) * Real.log (n : ℝ) +
          (⌊(n : ℝ) * Real.log (n : ℝ) - 2 * c * (n : ℝ)⌋₊ : ℝ) *
            Real.log (1 - (j : ℝ) / (n : ℝ))) atTop (𝓝 (2 * c * (j : ℝ))) := by
      have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        (((isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop).congr' (by
            filter_upwards [eventually_ge_atTop 1] with n _; simp [Real.rpow_one])
      have hbound_lim : Tendsto (fun n : ℕ ↦
          (j : ℝ) / (n : ℝ) + 2 * (j : ℝ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) +
            2 * (j : ℝ) ^ 2 * |2 * c| * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds (x := (j : ℝ))).div_atTop
            tendsto_natCast_atTop_atTop).add
          (hlog_div_n.const_mul (2 * (j : ℝ) ^ 2))).add
          (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_mul
            (2 * (j : ℝ) ^ 2 * |2 * c|))
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim)
      filter_upwards [eventually_ge_atTop (max (2 * j) 2),
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
          (eventually_ge_atTop (2 * c + 1))] with n hn hlogn
      dsimp only [Function.comp_def] at hlogn
      have hn_ge2j : (2 * j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
      have hn_ge2 : 2 ≤ n := (le_max_right _ _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      set x : ℝ := (j : ℝ) / (n : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 / 2 := (div_le_div_iff₀ hn_pos (by norm_num)).mpr (by linarith)
      have hhi : Real.log (1 - x) ≤ -x :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
      have hlo : -(x + 2 * x ^ 2) ≤ Real.log (1 - x) := by
        rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
        refine (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr ?_
        rw [mul_comm]
        exact (by nlinarith : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2))).trans
          (mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]) (by linarith))
      set X : ℝ := (n : ℝ) * Real.log (n : ℝ) - 2 * c * (n : ℝ)
      have hM_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by dsimp [X]; nlinarith)
      have hM_ge : X - 1 ≤ (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
      have hM_nn : (0 : ℝ) ≤ (⌊X⌋₊ : ℝ) := Nat.cast_nonneg _
      have hX_abs : X ≤ (n : ℝ) * Real.log (n : ℝ) + |2 * c| * (n : ℝ) := by
        dsimp [X]; linarith [mul_le_mul_of_nonneg_right (neg_le_abs (2 * c)) hn_pos.le]
      have h1u := mul_le_mul_of_nonneg_left hhi hM_nn
      have h3u : -(X - 1) * x = -(j : ℝ) * Real.log (n : ℝ) + 2 * c * (j : ℝ) + x := by
        dsimp [X, x]; field_simp [hn_pos.ne']; ring
      have h1l := mul_le_mul_of_nonneg_left hlo hM_nn
      have h3l : -X * x = -(j : ℝ) * Real.log (n : ℝ) + 2 * c * (j : ℝ) := by
        dsimp [X, x]; field_simp [hn_pos.ne']; ring
      have h4l : X * (2 * x ^ 2) ≤ 2 * (j : ℝ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) +
          2 * (j : ℝ) ^ 2 * |2 * c| * (1 / (n : ℝ)) :=
        (mul_le_mul_of_nonneg_right hX_abs (by positivity)).trans_eq
          (by dsimp [x]; field_simp [hn_pos.ne'])
      rw [Real.norm_eq_abs, abs_le]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hpos2 : 0 ≤ 2 * (j : ℝ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) +
          2 * (j : ℝ) ^ 2 * |2 * c| * (1 / (n : ℝ)) := by positivity
      exact ⟨by nlinarith, by nlinarith⟩
    refine Tendsto.congr' (EventuallyEq.symm ?_) (by
      simpa [← Real.exp_nat_mul, mul_comm (j : ℝ)] using
        (Real.continuous_exp.tendsto _).comp hexp_lim)
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1sub_pos : 0 < 1 - (j : ℝ) / (n : ℝ) :=
      sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : j < n)))
    change (n : ℝ) ^ j * (1 - (j : ℝ) / (n : ℝ)) ^ _ = Real.exp _
    rw [Real.exp_add, mul_comm (Real.log (n : ℝ)) (j : ℝ), Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hn_pos, Real.exp_log h1sub_pos]
  refine Tendsto.congr' (EventuallyEq.symm ?_)
    (by simpa [one_div_mul_eq_div, div_eq_inv_mul, mul_comm] using h1.mul h2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]

/-- **Diaconis–Shahshahani (1981) fixed-point lower bound**: for every $c \in \mathbb{R}$, every
sequence $k_n \in \mathbb{N}$ satisfying $(k_n : \mathbb{R}) \le \frac{1}{2} n \log n - c n$
eventually, and every $\varepsilon > 0$, we have for all sufficiently large $n$:
$$\|\nu_n^{\star k_n} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}} \ge
(e^{-1} - e^{-e^{2c}}) - \varepsilon.$$ -/
theorem diaconis_shahshahani_lower_bound_randomTranspositions (c : ℝ)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, (k n : ℝ) ≤ ((n : ℝ) * Real.log n) / 2 - c * (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (Real.exp (-1) - Real.exp (-Real.exp (2 * c))) - ε ≤
        if h : n = 0 then 0 else
          have : NeZero n := ⟨h⟩
          tvDistVec (groupConvPow (randomTranspositionDist n) (k n))
            (uniformProb (Equiv.Perm (Fin n))) := by
  have hsum_exp : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (-Real.exp (2 * c)) ^ j / (j ! : ℝ))
      atTop (𝓝 (Real.exp (-Real.exp (2 * c)))) := by
    simpa only [← Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-Real.exp (2 * c))).tendsto_sum_nat
  have hsub_even : Tendsto (fun r : ℕ ↦
      1 - ∑ j ∈ Finset.range (2 * r + 1), (-Real.exp (2 * c)) ^ j / (j ! : ℝ))
      atTop (𝓝 (1 - Real.exp (-Real.exp (2 * c)))) :=
    tendsto_const_nhds.sub
      (hsum_exp.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun r hr ↦ by omega⟩))
  obtain ⟨r, hr_bound⟩ := (hsub_even.eventually
    (Ioi_mem_nhds (show 1 - Real.exp (-Real.exp (2 * c)) - ε / 3 <
      1 - Real.exp (-Real.exp (2 * c)) by linarith))).exists
  have hbonf_lim : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (2 * r),
        (-1 : ℝ) ^ (j - 1) * (n.choose j : ℝ) *
          (1 - (j : ℝ) / (n : ℝ)) ^ ⌊(n : ℝ) * Real.log (n : ℝ) - 2 * c * (n : ℝ)⌋₊)
      atTop (𝓝 (1 - ∑ j ∈ Finset.range (2 * r + 1), (-Real.exp (2 * c)) ^ j / (j ! : ℝ))) := by
    have hlim_sum := tendsto_finsetSum (Finset.Icc 1 (2 * r)) fun j _ ↦
      (tendsto_bonferroni_term c j).const_mul ((-1 : ℝ) ^ (j - 1))
    have htarget : ∑ j ∈ Finset.Icc 1 (2 * r),
          (-1 : ℝ) ^ (j - 1) * ((Real.exp (2 * c)) ^ j / (j ! : ℝ)) =
        1 - ∑ j ∈ Finset.range (2 * r + 1), (-Real.exp (2 * c)) ^ j / (j ! : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [show (1 : ℝ) - (∑ k ∈ Finset.range (2 * r), (-Real.exp (2 * c)) ^ (k + 1) /
            ((k + 1)! : ℝ) + 1) =
          -(∑ k ∈ Finset.range (2 * r), (-Real.exp (2 * c)) ^ (k + 1) / ((k + 1)! : ℝ)) by ring,
        ← Finset.sum_neg_distrib]
      exact (Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun i _ ↦ by
          rw [neg_eq_neg_one_mul (Real.exp (2 * c)), mul_pow, Nat.add_sub_cancel, pow_succ]
          ring)).symm
    rw [htarget] at hlim_sum; simpa [mul_assoc] using hlim_sum
  filter_upwards [eventually_ge_atTop 1, hk, hbonf_lim.eventually (Ioi_mem_nhds hr_bound),
    tendsto_uniformProb_hasFixedPointFinset.eventually
      (Iio_mem_nhds (show 1 - Real.exp (-1) < 1 - Real.exp (-1) + ε / 3 by linarith)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 * c))] with n hn hkn hbonf hunif hlog
  have hne0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hne0⟩
  simp only [dite_eq_right hne0]
  have hwalk := (hbonf.trans_le ((bonferroni_lower_bound_uncovered hn _ r).trans
    (uncovered_prob_antitone hn (Nat.le_floor (by push_cast; linarith))))).le.trans
    (uncovered_prob_le_groupConvPow_hasFixedPointFinset (n := n) (k n))
  have hprob_eq : ∑ σ : Equiv.Perm (Fin n), groupConvPow (randomTranspositionDist n) (k n) σ =
      ∑ σ : Equiv.Perm (Fin n), uniformProb (Equiv.Perm (Fin n)) σ := by
    rw [(isProbDist_groupConvPow (isProbDist_randomTranspositionDist n) (k n)).sum_eq_one,
      (isProbDist_uniformProb (G := Equiv.Perm (Fin n))).sum_eq_one]
  have htv := abs_sum_sub_le_tvDistVec hprob_eq (Equiv.Perm.hasFixedPointFinset n)
  rw [Finset.sum_sub_distrib] at htv
  have hdiff := (le_abs_self _).trans htv
  linarith

private def numFixedPoints {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = i).card

private lemma sum_numFixedPoints_perm {n : ℕ} (hn : 1 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), (numFixedPoints σ : ℝ) = (n ! : ℝ) := by
  have hnat : ∑ σ : Equiv.Perm (Fin n), numFixedPoints σ = n ! := by
    simp only [numFixedPoints, Finset.card_filter]; rw [Finset.sum_comm]
    have hfix : ∀ i : Fin n, (∑ σ : Equiv.Perm (Fin n), if σ i = i then 1 else 0) = (n - 1)! :=
      fun i ↦ by
        rw [← Finset.card_filter, show (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            σ i = i).card = Fintype.card {σ : Equiv.Perm (Fin n) // σ i = i} from
            (Fintype.card_subtype _).symm]
        let e : {σ : Equiv.Perm (Fin n) // σ i = i} ≃ Equiv.Perm {j : Fin n // j ≠ i} :=
          { toFun := fun ⟨σ, hσ⟩ ↦
              { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, fun h ↦ hj (σ.injective (h.trans hσ.symm))⟩
                invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, fun h ↦ hj (by
                  have := congrArg σ h; rw [σ.apply_symm_apply] at this; exact this.trans hσ)⟩
                left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.symm_apply_apply j)
                right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.apply_symm_apply j) }
            invFun := fun τ ↦
              ⟨{ toFun := fun j ↦ if hj : j = i then i else (τ ⟨j, hj⟩).1
                 invFun := fun j ↦ if hj : j = i then i else (τ.symm ⟨j, hj⟩).1
                 left_inv := fun j ↦ by
                   by_cases hj : j = i
                   · simp [hj]
                   · simp only [dite_eq_right hj, dite_eq_right (τ ⟨j, hj⟩).2, Subtype.coe_eta,
                       Equiv.symm_apply_apply]
                 right_inv := fun j ↦ by
                   by_cases hj : j = i
                   · simp [hj]
                   · simp only [dite_eq_right hj, dite_eq_right (τ.symm ⟨j, hj⟩).2, Subtype.coe_eta,
                       Equiv.apply_symm_apply] }, by simp⟩
            left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun j ↦ by
              by_cases hj : j = i <;> simp [hj, hσ]
            right_inv := fun τ ↦ Equiv.ext fun ⟨j, hj⟩ ↦ Subtype.ext (by simp [hj]) }
        rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl,
          Fintype.card_fin]
        have h1 : Fintype.card {x : Fin n // x = i} = 1 := Fintype.card_unique
        rw [h1]
    rw [Finset.sum_congr rfl fun i _ ↦ hfix i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hsucc : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hsucc, Nat.factorial_succ]; rw [← hsucc]
  exact_mod_cast hnat

private lemma chebyshev_miss_tail {n m M : ℕ} (hn2 : 2 ≤ n)
    (hμ_ge : 2 * (M : ℝ) ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ m) :
    ((Finset.univ.filter fun ω : Fin m → Fin n ↦
        (∑ a : Fin n, if ∀ t : Fin m, ω t ≠ a then (1 : ℝ) else 0) < (M : ℝ)).card : ℝ) /
        (n : ℝ) ^ m ≤ 4 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ m) := by
  classical
  let μ : ℝ := (n : ℝ) * (1 - 1 / (n : ℝ)) ^ m
  let Z : (Fin m → Fin n) → ℝ := fun ω ↦ ∑ a : Fin n, if ∀ t : Fin m, ω t ≠ a then (1 : ℝ) else 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
  have hμ_pos : 0 < μ := mul_pos hn_pos (pow_pos (sub_pos.mpr
    ((div_lt_one hn_pos).mpr (by exact_mod_cast hn2))) m)
  have hmiss1 (a : Fin n) :
      (Finset.univ.filter fun ω : Fin m → Fin n ↦ ∀ t : Fin m, ω t ≠ a).card = (n - 1) ^ m := by
    rw [show Finset.univ.filter (fun ω : Fin m → Fin n ↦ ∀ t : Fin m, ω t ≠ a) =
        Fintype.piFinset (fun _ : Fin m ↦ Finset.univ.erase a) by ext ω; simp,
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hmiss2 {a b : Fin n} (hab : a ≠ b) :
      (Finset.univ.filter fun ω : Fin m → Fin n ↦
          (∀ t : Fin m, ω t ≠ a) ∧ (∀ t : Fin m, ω t ≠ b)).card = (n - 2) ^ m := by
    rw [show Finset.univ.filter (fun ω : Fin m → Fin n ↦
          (∀ t : Fin m, ω t ≠ a) ∧ (∀ t : Fin m, ω t ≠ b)) =
        Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ.erase a).erase b) by
          ext ω; simp [and_comm, forall_and],
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  have h1sub : (1 - 1 / (n : ℝ)) ^ m = ((n : ℝ) - 1) ^ m / (n : ℝ) ^ m := by
    rw [← div_pow]; congr 1; field_simp [hn_pos.ne']
  have hZ1' : (n : ℝ) * ((n : ℝ) - 1) ^ m = (n : ℝ) ^ m * μ := by
    dsimp [μ]; rw [h1sub]; field_simp [hnm_pos.ne']
  have hZ1 : ∑ ω : Fin m → Fin n, Z ω = (n : ℝ) ^ m * μ := by
    rw [← hZ1']; dsimp [Z]; rw [Finset.sum_comm]
    simp [Finset.sum_boole, hmiss1, Nat.cast_sub (by omega : 1 ≤ n)]
  have hZ2 : ∑ ω : Fin m → Fin n, Z ω ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) ^ m + (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ m := by
    have hexp : ∀ ω : Fin m → Fin n, Z ω ^ 2 = ∑ a : Fin n, ∑ b : Fin n,
        if (∀ t : Fin m, ω t ≠ a) ∧ (∀ t : Fin m, ω t ≠ b) then (1 : ℝ) else 0 := fun ω ↦ by
      dsimp [Z]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp_all
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hinner : ∀ a : Fin n,
        (∑ ω : Fin m → Fin n, ∑ b : Fin n,
          if (∀ t : Fin m, ω t ≠ a) ∧ (∀ t : Fin m, ω t ≠ b) then (1 : ℝ) else 0) =
        ((n : ℝ) - 1) ^ m + ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ m := fun a ↦ by
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · simp [Finset.sum_boole, hmiss1 a, Nat.cast_sub (by omega : 1 ≤ n)]
      · rw [Finset.sum_congr rfl fun b hb ↦ by
            rw [Finset.sum_boole, hmiss2 (Finset.ne_of_mem_erase hb).symm,
              Nat.cast_pow, Nat.cast_sub hn2, Nat.cast_ofNat],
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp_rw [hinner]; simp; ring
  have hvar : ∑ ω : Fin m → Fin n, (Z ω - μ) ^ 2 ≤ (n : ℝ) ^ m * μ := by
    have hexp : ∑ ω : Fin m → Fin n, (Z ω - μ) ^ 2 =
        (∑ ω, Z ω ^ 2) - 2 * μ * (∑ ω, Z ω) + (n : ℝ) ^ m * μ ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        show ∀ ω, 2 * Z ω * μ = 2 * μ * Z ω from fun _ ↦ by ring, ← Finset.mul_sum]
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]
    have hcov : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ m ≤ (n : ℝ) ^ m * μ ^ 2 := by
      have hμ_sq : (n : ℝ) ^ m * μ ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ (2 * m) / (n : ℝ) ^ m := by
        dsimp [μ]; rw [h1sub, mul_pow, div_pow, ← pow_mul, mul_comm m 2]; field_simp [hnm_pos.ne']
      rw [hμ_sq, le_div_iff₀ hnm_pos]
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hpow : (n : ℝ) ^ m * ((n : ℝ) - 2) ^ m ≤ ((n : ℝ) - 1) ^ (2 * m) := by
        rw [← mul_pow, pow_mul]; exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) m
      exact (by ring : _ = ((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) ^ m * ((n : ℝ) - 2) ^ m)).trans_le
        (mul_le_mul (by nlinarith) hpow (by positivity) (by positivity))
    rw [hexp, hZ2, hZ1, hZ1']; linarith
  let Bad : Finset (Fin m → Fin n) := Finset.univ.filter fun ω ↦ Z ω < (M : ℝ)
  have hcheb : (Bad.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ ω : Fin m → Fin n, (Z ω - μ) ^ 2 :=
    ((by rw [Finset.sum_const, nsmul_eq_mul] :
        (Bad.card : ℝ) * (μ / 2) ^ 2 = ∑ _ω ∈ Bad, (μ / 2) ^ 2).trans_le
      (Finset.sum_le_sum fun ω hω ↦ by
        have := (Finset.mem_filter.mp hω).2
        have : 0 ≤ Z ω := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        nlinarith)).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  rw [div_le_div_iff₀ hnm_pos hμ_pos]; nlinarith [hcheb.trans hvar]

/-- **Aldous–Diaconis cut-off for the random transpositions walk on $\mathfrak{S}_n$**:
the total-variation profile $d_n(k) = \|\nu_n^{\star k} - U_{\mathfrak{S}_n}\|_{\mathrm{TV}}$
(with the trivial convention $d_0(k) = 0$) exhibits Aldous–Diaconis cut-off at
$t_n = \frac{1}{2} n \log n$. -/
theorem hasCutoff_randomTranspositions :
    HasCutoff
      (fun n k ↦ if h : n = 0 then 0 else
        have : NeZero n := ⟨h⟩
        tvDistVec (groupConvPow (randomTranspositionDist n) k) (uniformProb (Equiv.Perm (Fin n))))
      (fun n ↦ (n : ℝ) * Real.log n / 2) := by
  classical
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log n / 2) atTop atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog).atTop_mul_const
        (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  refine ⟨ht, fun ε hε0 _ ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
  · obtain ⟨a, _, ha_bound⟩ := diaconis_shahshahani_upper_bound_randomTranspositions
    have hc_lim : Tendsto (fun n : ℕ ↦ ε * Real.log (n : ℝ) / 2 - 1) atTop atTop := by
      simpa [sub_eq_add_neg, mul_div_assoc, div_mul_eq_mul_div] using
        (hlog.const_mul_atTop (half_pos hε0)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hupper_lim : Tendsto (fun n : ℕ ↦ a * Real.exp (-2 * (ε * Real.log (n : ℝ) / 2 - 1)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_mul] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hc_lim.const_mul_atTop zero_lt_two)).const_mul a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      simp only [dite_eq_right (by omega : n ≠ 0)]; exact tvDistVec_nonneg _ _
    · filter_upwards [eventually_ge_atTop 2, hc_lim.eventually (eventually_gt_atTop 0)] with
        n hn hcn
      simp only [dite_eq_right (by omega : n ≠ 0)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact ha_bound n hn (ε * Real.log n / 2 - 1) hcn ⌊(1 + ε) * ((n : ℝ) * Real.log n / 2)⌋₊
        (by linarith [Nat.lt_floor_add_one ((1 + ε) * ((n : ℝ) * Real.log n / 2))])
  · refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
    have hM_pos : 1 ≤ M := by
      have : (0 : ℕ) < M := by exact_mod_cast (div_pos zero_lt_two hδ).trans hM
      omega
    have hinvM : (1 : ℝ) / (M : ℝ) < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; rw [div_lt_iff₀ hδ] at hM; linarith
    let kSeq : ℕ → ℕ := fun n ↦ ⌊(1 - ε) * ((n : ℝ) * Real.log n / 2)⌋₊
    let μSeq : ℕ → ℝ := fun n ↦ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (2 * kSeq n)
    have hμ_lim : Tendsto μSeq atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp (by
        simpa [sub_eq_add_neg] using
          (hlog.const_mul_atTop hε0).atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))))
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      set x : ℝ := 1 / (n : ℝ)
      have hx1 : x ≤ 1 / 2 := (one_div_le_one_div hn_pos zero_lt_two).mpr (by exact_mod_cast hn)
      have h1sub : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
        rw [Real.exp_neg]; refine (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr ?_
        rw [mul_comm]
        exact (by nlinarith : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2))).trans
          (mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]) (by linarith))
      have h2k_le : (2 * kSeq n : ℝ) ≤ (1 - ε) * ((n : ℝ) * Real.log (n : ℝ)) := by
        linarith [Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - ε) (by positivity) :
          0 ≤ (1 - ε) * ((n : ℝ) * Real.log (n : ℝ) / 2))]
      have hkx : (2 * kSeq n : ℝ) * x ≤ Real.log n - ε * Real.log n := by
        dsimp [x]; rw [mul_one_div, div_le_iff₀ hn_pos]; linarith
      have hkx2 : 2 * ((2 * kSeq n : ℝ) * x ^ 2) ≤ 2 := by
        have h1 := mul_le_mul_of_nonneg_right
          (show (2 * kSeq n : ℝ) ≤ (n : ℝ) * Real.log n by nlinarith)
          (show 0 ≤ x ^ 2 by positivity)
        have h2 : (n : ℝ) * Real.log n * x ^ 2 = Real.log n / (n : ℝ) := by
          dsimp [x]; field_simp [hn_pos.ne']
        linarith [(div_le_one hn_pos).mpr ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))]
      have hpow : Real.exp ((2 * kSeq n : ℝ) * -(x + 2 * x ^ 2)) ≤ (1 - x) ^ (2 * kSeq n) := by
        rw [show (2 * kSeq n : ℝ) = ((2 * kSeq n : ℕ) : ℝ) by push_cast; rfl, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h1sub (2 * kSeq n)
      calc Real.exp (ε * Real.log (n : ℝ) - 2)
          ≤ Real.exp (Real.log n + (2 * kSeq n : ℝ) * -(x + 2 * x ^ 2)) :=
            Real.exp_le_exp.mpr (by
              have : (2 * kSeq n : ℝ) * -(x + 2 * x ^ 2) =
                -((2 * kSeq n : ℝ) * x) - 2 * ((2 * kSeq n : ℝ) * x ^ 2) := by ring
              linarith)
        _ = (n : ℝ) * Real.exp ((2 * kSeq n : ℝ) * -(x + 2 * x ^ 2)) := by
            rw [Real.exp_add, Real.exp_log hn_pos]
        _ ≤ μSeq n := mul_le_mul_of_nonneg_left hpow hn_pos.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
      ((hμ_lim.eventually (eventually_ge_atTop (2 * (M : ℝ)))).and
        (hμ_lim.eventually (eventually_gt_atTop (8 / δ)))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn2, hμ_ge_2M, hμ_gt_8δ⟩ := hN n hn
    have hne0 : n ≠ 0 := by omega
    have : NeZero n := ⟨hne0⟩
    simp only [dite_eq_right hne0]
    have htv_le1 : tvDistVec (groupConvPow (randomTranspositionDist n) (kSeq n))
        (uniformProb (Equiv.Perm (Fin n))) ≤ 1 :=
      tvDistVec_le_one (isProbDist_groupConvPow (isProbDist_randomTranspositionDist n) (kSeq n))
        isProbDist_uniformProb
    let A_M : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦ M ≤ numFixedPoints σ
    have hunif_AM : ∑ σ ∈ A_M, uniformProb (Equiv.Perm (Fin n)) σ ≤ 1 / (M : ℝ) := by
      have hmarkov : (M : ℝ) * (A_M.card : ℝ) ≤ (n ! : ℝ) := by
        rw [← sum_numFixedPoints_perm (by omega : 1 ≤ n)]
        calc (M : ℝ) * (A_M.card : ℝ) = ∑ _σ ∈ A_M, (M : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ σ ∈ A_M, (numFixedPoints σ : ℝ) :=
              Finset.sum_le_sum fun σ hσ ↦ Nat.cast_le.mpr (Finset.mem_filter.mp hσ).2
          _ ≤ ∑ σ : Equiv.Perm (Fin n), (numFixedPoints σ : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      simp only [uniformProb_apply, Finset.sum_const, nsmul_eq_mul, Fintype.card_perm,
        Fintype.card_fin]
      rw [← div_eq_mul_inv,
        div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) (by positivity)]
      linarith
    have hwalk_AM : 1 - 4 / μSeq n ≤
        ∑ σ ∈ A_M, groupConvPow (randomTranspositionDist n) (kSeq n) σ := by
      have hnm_pos : (0 : ℝ) < (n : ℝ) ^ (2 * kSeq n) := pow_pos (by positivity) _
      let Z : (Fin (2 * kSeq n) → Fin n) → ℝ := fun ω ↦
        ∑ a : Fin n, if ∀ t : Fin (2 * kSeq n), ω t ≠ a then (1 : ℝ) else 0
      let Bad := Finset.univ.filter fun ω : Fin (2 * kSeq n) → Fin n ↦ Z ω < (M : ℝ)
      have hbad_le : (Bad.card : ℝ) / (n : ℝ) ^ (2 * kSeq n) ≤ 4 / μSeq n :=
        chebyshev_miss_tail hn2 hμ_ge_2M
      rw [show ∑ σ ∈ A_M, groupConvPow (randomTranspositionDist n) (kSeq n) σ =
          (∑ ω : Fin (2 * kSeq n) → Fin n,
            if swapProd (kSeq n) (drawsEquivPairs n (kSeq n) ω) ∈ A_M then (1 : ℝ) else 0) /
          (n : ℝ) ^ (2 * kSeq n) by
        rw [show ∑ σ ∈ A_M, groupConvPow (randomTranspositionDist n) (kSeq n) σ =
            ∑ σ : Equiv.Perm (Fin n), groupConvPow (randomTranspositionDist n) (kSeq n) σ *
              (if σ ∈ A_M then (1 : ℝ) else 0) by
              simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
              congr 1; ext σ; simp,
          sum_groupConvPow_randomTranspositionDist_mul, one_div_mul_eq_div]
        congr 1; exact (Fintype.sum_equiv (drawsEquivPairs n (kSeq n)) _ _ fun _ ↦ rfl).symm]
      have hgood_le : ((Finset.univ.filter fun ω : Fin (2 * kSeq n) → Fin n ↦
            ¬ Z ω < (M : ℝ)).card : ℝ) ≤
          ∑ ω : Fin (2 * kSeq n) → Fin n,
            if swapProd (kSeq n) (drawsEquivPairs n (kSeq n) ω) ∈ A_M then (1 : ℝ) else 0 := by
        rw [show ((Finset.univ.filter fun ω : Fin (2 * kSeq n) → Fin n ↦
            ¬ Z ω < (M : ℝ)).card : ℝ) =
            ∑ ω : Fin (2 * kSeq n) → Fin n, if ¬ Z ω < (M : ℝ) then (1 : ℝ) else 0 by
              rw [Finset.sum_boole]]
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        by_cases hgood : ¬ Z ω < (M : ℝ)
        · rw [ite_eq_left hgood]
          have hZ_le_fix : Z ω ≤
              (numFixedPoints (swapProd (kSeq n) (drawsEquivPairs n (kSeq n) ω)) : ℝ) := by
            dsimp [Z, numFixedPoints]; rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_le_sum fun a _ ↦ ?_
            by_cases ha : ∀ t : Fin (2 * kSeq n), ω t ≠ a
            · rw [ite_eq_left ha, ite_eq_left (swapProd_apply_eq_self (kSeq n) _ a
                ((untouched_iff_drawsEquivPairs ω a).mp ha)), Nat.cast_one]
            · rw [ite_eq_right ha]; exact Nat.cast_nonneg _
          have hM_le_fix : M ≤
              numFixedPoints (swapProd (kSeq n) (drawsEquivPairs n (kSeq n) ω)) := by
            exact_mod_cast ((le_of_not_gt hgood).trans hZ_le_fix)
          have hmem : swapProd (kSeq n) (drawsEquivPairs n (kSeq n) ω) ∈ A_M :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_le_fix⟩
          rw [ite_eq_left hmem]
        · rw [ite_eq_right hgood]; split_ifs <;> norm_num
      have hcomp : ((Finset.univ.filter fun ω : Fin (2 * kSeq n) → Fin n ↦
            ¬ Z ω < (M : ℝ)).card : ℝ) / (n : ℝ) ^ (2 * kSeq n) =
          1 - (Bad.card : ℝ) / (n : ℝ) ^ (2 * kSeq n) := by
        have htot_nat := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * kSeq n) → Fin n)))
          (p := fun ω ↦ Z ω < (M : ℝ))
        rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin] at htot_nat
        have htot : (Bad.card : ℝ) + ((Finset.univ.filter fun ω : Fin (2 * kSeq n) → Fin n ↦
            ¬ Z ω < (M : ℝ)).card : ℝ) = (n : ℝ) ^ (2 * kSeq n) := by exact_mod_cast htot_nat
        field_simp [hnm_pos.ne']; linarith
      linarith [div_le_div_of_nonneg_right hgood_le hnm_pos.le]
    have hprob_eq : ∑ σ : Equiv.Perm (Fin n), groupConvPow (randomTranspositionDist n) (kSeq n) σ =
        ∑ σ : Equiv.Perm (Fin n), uniformProb (Equiv.Perm (Fin n)) σ := by
      rw [(isProbDist_groupConvPow (isProbDist_randomTranspositionDist n) (kSeq n)).sum_eq_one,
        (isProbDist_uniformProb (G := Equiv.Perm (Fin n))).sum_eq_one]
    have htv := abs_sum_sub_le_tvDistVec hprob_eq A_M; rw [Finset.sum_sub_distrib] at htv
    have h4μ_lt : 4 / μSeq n < δ / 2 := by
      rw [div_lt_div_iff₀ (lt_of_lt_of_le (by positivity) hμ_ge_2M) zero_lt_two]
      rw [div_lt_iff₀ hδ] at hμ_gt_8δ; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_abs_self _).trans htv], by linarith⟩

end TauCeti
