module

public import PaperLib.InformationTheory.RateDistortion.HeegardBerger.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Layer Typicality Covering and Conditional Binning Bounds

Non-i.i.d. product-PMF Chebyshev tail inequalities, single-letter log-likelihood decompositions,
and four-layer typicality covering and conditional random-binning tail bounds for the discrete
memoryless Heegard–Berger coding problem, proved under standard Lean axioms.

## Main declarations

- Product-PMF expectation and covering helpers (`InformationTheory`):
  `sum_pi_eval_mul`, `sum_pi_pair_mul`, `exists_le_of_pmf_expectation_le`,
  `sum_pi_prod_indicator`, `one_sub_pow_le_exp_neg`, `exp_neg_le_inv`, `sum_pi_pXY_eq_tower`.
- Single-letter channel marginals and mutual-information quantities (`InformationTheory`):
  `hbPX`, `hbPX_def`, `hbPX_apply`, `hbPX_pure`, `hbPW`, `hbPW_def`, `hbPW_apply`, `hbPW_pure`,
  `hbPUGivenW`, `hbPUGivenW_of_eq_zero`, `hbPUGivenW_pure`, `hbPYGivenX`, `hbPYGivenX_of_eq_zero`,
  `hbPX_mul_hbPYGivenX`, `hbI1`, `hbI2`, `hbI3`, `hbI1_pure`, `hbI2_pure`, `hbI3_pure`,
  `hbChannelRateNat_eq_hbI`, `hbI_nonneg`.
- Four-layer typicality sets and tail/covering/binning bounds (`InformationTheory`):
  `hbSetGX`, `hbSetA1`, `hbSetA12`, `hbSetB2`, `mem_hbSetGX_zero`, `notMem_hbSetA1_zero`,
  `notMem_hbSetA12_zero`, `notMem_hbSetB2_zero`, `hbSetA12_mem_hbSetA1`,
  `hbSetA1_block_distortion1_le`, `hbSetA12_expected_block_distortion2_le`,
  `exists_hbSetGX_compl_prob_le`, `exists_hbSetA1_covering_prob_ge`,
  `exists_hbSetA12_covering_prob_ge`, `exists_hbSetB2_compl_prob_le`, `hbSetB2_false_alarm_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Non-i.i.d. product-PMF expectation, variance, and Chebyshev tail bounds -/

section ProductChebyshev

private lemma piSplit_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (μ : ∀ k, PMF (α k)) (i : ι) (a : α i) (rest : ∀ k : {k // k ≠ i}, α k) :
    (PMF.pi μ ((Equiv.piSplitAt i α).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show eqv (a, rest) i = a by simp [eqv]]
  congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    ⟨fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
      fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal; simp [eqv, k.2]

/-- Marginal expectation formula for a single-coordinate function under a finite product PMF. -/
lemma sum_pi_eval_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] (μ : ∀ k, PMF (α k)) (i : ι) (g : α i → ℝ) :
    (∑ w : ∀ k, α k, (PMF.pi μ w).toReal * g (w i)) = ∑ a : α i, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a r ↦ by rw [show eqv (a, r) i = a by simp [eqv], piSplit_toReal μ i a r]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

/-- Pairwise expectation formula for a two-coordinate function at distinct indices `j ≠ i`
under a finite product PMF. -/
lemma sum_pi_pair_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] (μ : ∀ k, PMF (α k)) {i j : ι} (hne : j ≠ i) (G : α i → α j → ℝ) :
    (∑ w : ∀ k, α k, (PMF.pi μ w).toReal * G (w i) (w j)) =
      ∑ a : α i, ∑ b : α j, (μ i a).toReal * (μ j b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt i α).symm; let j₀ : {k : ι // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k),
      (PMF.pi μ (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) i) (eqv1 (a, rest) j) =
        (μ i a).toReal *
          ((PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal * G a (rest j₀)) :=
    fun a r ↦ by
      rw [show eqv1 (a, r) i = a by simp [eqv1],
        show eqv1 (a, r) j = r j₀ by simp [eqv1, j₀, hne], piSplit_toReal μ i a r]; ring
  simp_rw [hs1, ← Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_eval_mul (fun k : {k // k ≠ i} ↦ μ k.1) j₀ (fun b ↦ G a b), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {n : ℕ} {α : Fin n → Type*} [∀ t, Fintype (α t)]
    (μ : ∀ t, PMF (α t)) {g : ∀ t, α t → ℝ}
    (hmean : ∀ t, ∑ a : α t, (μ t a).toReal * g t a = 0) :
    (∑ w : ∀ t, α t, (PMF.pi μ w).toReal * (∑ t : Fin n, g t (w t)) ^ 2) =
      ∑ t : Fin n, ∑ a : α t, (μ t a).toReal * (g t a) ^ 2 := by
  have hexp : ∀ w : ∀ t, α t, (PMF.pi μ w).toReal * (∑ t : Fin n, g t (w t)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi μ w).toReal * (g i (w i) * g j (w j)) := fun w ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hpair : ∀ j : Fin n, (∑ w : ∀ t, α t, (PMF.pi μ w).toReal * (g i (w i) * g j (w j))) =
      if j = i then ∑ a : α i, (μ i a).toReal * (g i a) ^ 2 else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [← sq] using sum_pi_eval_mul μ j (fun a ↦ (g j a) ^ 2)
    · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul μ hji (fun a b ↦ g i a * g j b)]
      simp_rw [show ∀ a : α i, (∑ b : α j, (μ i a).toReal * (μ j b).toReal * (g i a * g j b)) =
          ((μ i a).toReal * g i a) * ∑ b : α j, (μ j b).toReal * g j b from fun a ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring,
        hmean j, mul_zero, Finset.sum_const_zero]
  simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_pi_chebyshev_indicator_le {n : ℕ} {α : Fin n → Type*}
    [∀ t, Fintype (α t)] (μ : ∀ t, PMF (α t)) (f : ∀ t, α t → ℝ) (B : ℝ)
    (hB : ∀ t a, |f t a| ≤ B) (S : Set (∀ t, α t)) (r : ℝ) (hr : 0 < r)
    (hS : ∀ w ∈ S, r ≤ |∑ t : Fin n, (f t (w t) - ∑ a : α t, (μ t a).toReal * f t a)|) :
    ∑ w : ∀ t, α t, S.indicator (fun w ↦ (PMF.pi μ w).toReal) w ≤ (n : ℝ) * B ^ 2 / r ^ 2 := by
  let m : Fin n → ℝ := fun t ↦ ∑ a : α t, (μ t a).toReal * f t a
  let g : ∀ t, α t → ℝ := fun t a ↦ f t a - m t
  have hmean : ∀ t, ∑ a : α t, (μ t a).toReal * g t a = 0 := fun t ↦ by
    dsimp only [g, m]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (μ t).sum_toReal_eq_one, one_mul, sub_self]
  have hvar : ∀ t, ∑ a : α t, (μ t a).toReal * (g t a) ^ 2 ≤ B ^ 2 := fun t ↦ by
    have hexp : ∑ a : α t, (μ t a).toReal * (g t a) ^ 2 =
        (∑ a : α t, (μ t a).toReal * (f t a) ^ 2) - (m t) ^ 2 := by
      simp_rw [show ∀ a : α t, (μ t a).toReal * (g t a) ^ 2 = (μ t a).toReal * (f t a) ^ 2 -
          2 * m t * ((μ t a).toReal * f t a) + (m t) ^ 2 * (μ t a).toReal from fun a ↦ by
        dsimp only [g]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, (μ t).sum_toReal_eq_one, mul_one]
      dsimp only [m]; ring
    have hsq_le : ∑ a : α t, (μ t a).toReal * (f t a) ^ 2 ≤ B ^ 2 :=
      (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr ((hB t a).trans (le_abs_self B))) ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, (μ t).sum_toReal_eq_one, one_mul])
    linarith [sq_nonneg (m t)]
  have htot : (∑ w : ∀ t, α t, (PMF.pi μ w).toReal * (∑ t : Fin n, g t (w t)) ^ 2) ≤
      (n : ℝ) * B ^ 2 := by
    rw [sum_pi_centered_sq μ hmean]; exact (Finset.sum_le_sum fun t _ ↦ hvar t).trans_eq (by simp)
  have hpt : ∀ w : ∀ t, α t, S.indicator (fun w ↦ (PMF.pi μ w).toReal) w * r ^ 2 ≤
      (PMF.pi μ w).toReal * (∑ t : Fin n, g t (w t)) ^ 2 := fun w ↦ by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]; exact mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rw [abs_of_pos hr]; exact hS w hw)) ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hw, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  refine (le_div_iff₀ (sq_pos_of_pos hr)).mpr ?_
  rw [Finset.sum_mul]; exact (Finset.sum_le_sum fun w _ ↦ hpt w).trans htot

private lemma sum_indicator_le_sum_of_mem {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (S : Set α) (T : ι → Set α) (hsub : ∀ a ∈ S, ∃ i, a ∈ T i) :
    (∑ a : α, S.indicator f a) ≤ ∑ i : ι, ∑ a : α, (T i).indicator f a := by
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ S
  · obtain ⟨i, hi⟩ := hsub a ha; rw [Set.indicator_of_mem ha]
    exact (Set.indicator_of_mem hi f).symm.trans_le
      (Finset.single_le_sum (fun j _ ↦ Set.indicator_nonneg (fun x _ ↦ hf x) a)
        (Finset.mem_univ i))
  · rw [Set.indicator_of_notMem ha]
    exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun x _ ↦ hf x) a

private lemma sum_indicator_compl_sub {α : Type*} [Fintype α] (f : α → ℝ) (S : Set α) :
    (∑ a : α, S.indicator f a) = (∑ a : α, f a) - ∑ a : α, Sᶜ.indicator f a := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ha]

/-- Probabilistic-method pigeonhole principle on a finite PMF: if the expectation of `f` under `μ`
is at most `B`, then some element `a` satisfies `f a ≤ B`. -/
lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall; obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos := ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

/-- Factorization of the product-PMF probability that every coordinate satisfies a predicate
`P m`. -/
lemma sum_pi_prod_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ m, Fintype (α m)] (ν : ∀ m, PMF (α m)) (P : ∀ m, α m → Prop)
    [∀ m, DecidablePred (P m)] :
    (∑ c : ∀ m, α m, (PMF.pi ν c).toReal * (if ∀ m : ι, P m (c m) then 1 else 0)) =
      ∏ m : ι, ∑ a : α m, (ν m a).toReal * (if P m a then 1 else 0) := by
  have hterm : ∀ c : ∀ m, α m,
      (PMF.pi ν c).toReal * (if ∀ m : ι, P m (c m) then 1 else 0) =
        ∏ m : ι, (ν m (c m)).toReal * (if P m (c m) then (1 : ℝ) else 0) := fun c ↦ by
    have hprod : (if ∀ m : ι, P m (c m) then (1 : ℝ) else 0) =
        ∏ m : ι, (if P m (c m) then (1 : ℝ) else 0) := by
      by_cases h : ∀ m : ι, P m (c m)
      · simp [h]
      · simp only [h, ite_false]; push Not at h; obtain ⟨m₀, hm₀⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])).symm
    rw [hprod, PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]; exact (Fintype.prod_sum fun m a ↦ (ν m a).toReal * (if P m a then 1 else 0)).symm

/-- Bernoulli-type exponential upper bound `(1 - y) ^ M ≤ Real.exp (-((M : ℝ) * y))` for
`y ≤ 1` and `M : ℕ`. -/
lemma one_sub_pow_le_exp_neg {y : ℝ} (hy : y ≤ 1) (M : ℕ) :
    (1 - y) ^ M ≤ Real.exp (-((M : ℝ) * y)) := by
  calc (1 - y) ^ M ≤ (Real.exp (-y)) ^ M :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-y)]) M
    _ = Real.exp (-((M : ℝ) * y)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Rational upper bound `Real.exp (-z) ≤ z⁻¹` for `0 < z`. -/
lemma exp_neg_le_inv {z : ℝ} (hz : 0 < z) : Real.exp (-z) ≤ z⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ hz (by linarith [Real.add_one_le_exp z])

private lemma prod_toReal_eq_zero_of_exists_zero {n : ℕ} {α : Fin n → Type*}
    (μ : ∀ t, PMF (α t)) {w : ∀ t, α t} (h : ∃ t : Fin n, μ t (w t) = 0) :
    (PMF.pi μ w).toReal = 0 := by
  obtain ⟨t, ht⟩ := h; rw [PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht, ENNReal.toReal_zero])

private lemma pos_of_pi_toReal_pos {n : ℕ} {α : Fin n → Type*}
    (μ : ∀ t, PMF (α t)) {w : ∀ t, α t} (hpos : 0 < (PMF.pi μ w).toReal) (t : Fin n) :
    μ t (w t) ≠ 0 ∧ 0 < (μ t (w t)).toReal := by
  have hne : μ t (w t) ≠ 0 := fun h0 ↦ hpos.ne' (prod_toReal_eq_zero_of_exists_zero μ ⟨t, h0⟩)
  exact ⟨hne, ENNReal.toReal_pos hne ((μ t).apply_ne_top _)⟩

private lemma finite_abs_bound {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : α, |f a| ≤ B := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ⟨∑ a : α, |f a|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun a ↦
    Finset.single_le_sum (fun b _ ↦ abs_nonneg (f b)) (Finset.mem_univ a)⟩

private lemma cheb_ex_of {α β : Type*} [Finite α] [Fintype β] (μ : α → PMF β)
    (f : α → β → ℝ) (γ₁ γ₂ : ℝ) (hd : 0 < γ₂ - γ₁)
    (P : ∀ n, (Fin n → α) → Prop) (T : ∀ n, (Fin n → α) → Set (Fin n → β))
    (hT : ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → α, P n x → ∀ w ∈ T n x,
      (n : ℝ) * (γ₂ - γ₁) ≤
        |∑ t : Fin n, (f (x t) (w t) - ∑ b : β, (μ (x t) b).toReal * f (x t) b)|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → α, P n x →
      ∑ w : Fin n → β, (T n x).indicator (fun w ↦ (PMF.pi (fun t ↦ μ (x t)) w).toReal) w ≤
        K / (n : ℝ) := by
  obtain ⟨B, _, hB⟩ := finite_abs_bound fun ab : α × β ↦ f ab.1 ab.2
  refine ⟨B ^ 2 / (γ₂ - γ₁) ^ 2, by positivity, fun {n} hn x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (sum_pi_chebyshev_indicator_le (fun t ↦ μ (x t)) (fun t b ↦ f (x t) b) B
    (fun t b ↦ hB (x t, b)) _ _ (mul_pos hn_pos hd) (hT hn x hx)).trans_eq ?_
  field_simp [hn_pos.ne', hd.ne']

private lemma cheb_abs_ex {α β : Type*} [Finite α] [Fintype β] (μ : α → PMF β)
    (f : α → β → ℝ) (c γ₁ γ₂ : ℝ) (hd : 0 < γ₂ - γ₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → α,
      |∑ t : Fin n, (∑ b : β, (μ (x t) b).toReal * f (x t) b) - (n : ℝ) * c| ≤ (n : ℝ) * γ₁ →
      ∑ w : Fin n → β,
        {w | (n : ℝ) * γ₂ ≤ |∑ t : Fin n, f (x t) (w t) - (n : ℝ) * c|}.indicator
          (fun w ↦ (PMF.pi (fun t ↦ μ (x t)) w).toReal) w ≤ K / (n : ℝ) :=
  cheb_ex_of μ f γ₁ γ₂ hd _ _ fun {n} _ x hm w (hw : (n : ℝ) * γ₂ ≤ _) ↦ by
    have hadd : (∑ t : Fin n, f (x t) (w t) - (n : ℝ) * c) =
        (∑ t : Fin n, (f (x t) (w t) - ∑ b : β, (μ (x t) b).toReal * f (x t) b)) +
          (∑ t : Fin n, (∑ b : β, (μ (x t) b).toReal * f (x t) b) - (n : ℝ) * c) := by
      rw [Finset.sum_sub_distrib]; ring
    linarith [hadd ▸ abs_add_le _ _, mul_sub (n : ℝ) γ₂ γ₁]

private lemma cheb_upper_ex {α β : Type*} [Finite α] [Fintype β] (μ : α → PMF β)
    (f : α → β → ℝ) (c γ₁ γ₂ : ℝ) (hd : 0 < γ₂ - γ₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → α,
      (∑ t : Fin n, (∑ b : β, (μ (x t) b).toReal * f (x t) b)) ≤ (n : ℝ) * (c + γ₁) →
      ∑ w : Fin n → β, {w | (n : ℝ) * (c + γ₂) < ∑ t : Fin n, f (x t) (w t)}.indicator
        (fun w ↦ (PMF.pi (fun t ↦ μ (x t)) w).toReal) w ≤ K / (n : ℝ) :=
  cheb_ex_of μ f γ₁ γ₂ hd _ _ fun {n} _ x hm w (hw : (n : ℝ) * (c + γ₂) < _) ↦
    (by rw [Finset.sum_sub_distrib]; linarith : (n : ℝ) * (γ₂ - γ₁) ≤ _).trans (le_abs_self _)

private lemma cheb_lower_ex {α β : Type*} [Finite α] [Fintype β] (μ : α → PMF β)
    (f : α → β → ℝ) (c γ₁ γ₂ : ℝ) (hd : 0 < γ₂ - γ₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → α,
      (n : ℝ) * (c - γ₁) ≤ (∑ t : Fin n, (∑ b : β, (μ (x t) b).toReal * f (x t) b)) →
      ∑ w : Fin n → β, {w | ∑ t : Fin n, f (x t) (w t) ≤ (n : ℝ) * (c - γ₂)}.indicator
        (fun w ↦ (PMF.pi (fun t ↦ μ (x t)) w).toReal) w ≤ K / (n : ℝ) :=
  cheb_ex_of μ f γ₁ γ₂ hd _ _ fun {n} _ x hm w (hw : _ ≤ (n : ℝ) * (c - γ₂)) ↦
    (by rw [Finset.sum_sub_distrib]; linarith : (n : ℝ) * (γ₂ - γ₁) ≤ -_).trans (neg_le_abs _)

private lemma ennreal_le_sum {α : Type*} [Fintype α] (f : α → ℝ≥0∞) (a : α) :
    f a ≤ ∑ b : α, f b :=
  Finset.single_le_sum (f := f) (fun _ _ ↦ by positivity) (Finset.mem_univ a)

end ProductChebyshev

/-! ### Single-letter channels, log-likelihood ratios, and rate identity -/

section SingleLetterChannels

private def condPMF {α β : Type*} [Fintype β] (b₀ : β) (q : PMF (α × β))
    (a : α) : PMF β :=
  if ha : q.map Prod.fst a = 0 then PMF.pure b₀
  else PMF.ofFintype (fun b ↦ q (a, b) / q.map Prod.fst a) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← q.map_fst_apply_fintype a]
    exact ENNReal.mul_inv_cancel ha ((q.map Prod.fst).apply_ne_top a))

private lemma condPMF_apply {α β : Type*} [Fintype β] (b₀ : β) (q : PMF (α × β))
    {a : α} (ha : q.map Prod.fst a ≠ 0) (b : β) :
    condPMF b₀ q a b = q (a, b) / q.map Prod.fst a := by
  dsimp only [condPMF]; split_ifs with h <;> [exact absurd h ha; simp]

private lemma mul_condPMF_eq {α β : Type*} [Fintype β] (b₀ : β) (q : PMF (α × β))
    (a : α) (b : β) : q.map Prod.fst a * condPMF b₀ q a b = q (a, b) := by
  by_cases ha : q.map Prod.fst a = 0
  · have hle : q (a, b) ≤ q.map Prod.fst a := by
      rw [q.map_fst_apply_fintype a]; exact ennreal_le_sum (fun b ↦ q (a, b)) b
    simp [ha, le_antisymm (hle.trans ha.le) (by positivity)]
  · rw [condPMF_apply b₀ q ha b]
    exact ENNReal.mul_div_cancel' (fun h ↦ absurd h ha)
      (fun h ↦ absurd h ((q.map Prod.fst).apply_ne_top a))

private lemma toReal_mul_condPMF_eq {α β : Type*} [Fintype β]
    (b₀ : β) (q : PMF (α × β)) (a : α) (b : β) :
    (q.map Prod.fst a).toReal * (condPMF b₀ q a b).toReal = (q (a, b)).toReal := by
  rw [← ENNReal.toReal_mul, mul_condPMF_eq]

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; rw [ite_eq_right_iff.mpr]; intro hab
    exact False.elim (ha (e.injective (by simpa using hab.symm)))

private lemma toReal_pmf_map_fintype_apply {α β : Type*} [Fintype α] (μ : PMF α) (f : α → β)
    (b : β) :
    (μ.map f b).toReal = ∑ a : α, by classical exact if b = f a then (μ a).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
    split_ifs <;> [exact μ.apply_ne_top a; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> simp

private lemma ne_zero_map_of_ne_zero {α β : Type*} (μ : PMF α) (f : α → β) {a : α}
    (ha : μ a ≠ 0) : μ.map f (f a) ≠ 0 :=
  (PMF.mem_support_iff _ _).mp <| (PMF.mem_support_map_iff f μ (f a)).mpr
    ⟨a, (PMF.mem_support_iff μ a).mpr ha, rfl⟩

private lemma sum_toReal_mul_log_map {Ω β : Type*} [Fintype Ω] [Fintype β]
    (μ : PMF Ω) (f : Ω → β) :
    (∑ z : Ω, (μ z).toReal * Real.log (μ.map f (f z)).toReal) =
      -pmfShannonEntropyReal (μ.map f) := by
  have hsum : (∑ z : Ω, (μ z).toReal * Real.log (μ.map f (f z)).toReal) =
      ∑ b : β, (μ.map f b).toReal * Real.log (μ.map f b).toReal := by
    classical
    simp_rw [toReal_pmf_map_fintype_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [Real.negMulLog]

private lemma toReal_map_pos {Ω α : Type*} (μ : PMF Ω) (f : Ω → α) {z : Ω} (hz : μ z ≠ 0) :
    0 < (μ.map f (f z)).toReal :=
  ENNReal.toReal_pos (ne_zero_map_of_ne_zero μ f hz) ((μ.map f).apply_ne_top _)

private lemma sum_toReal_mul_log_ratio3 {Ω α₁ α₂ α₃ : Type*} [Fintype Ω] [Fintype α₁]
    [Fintype α₂] [Fintype α₃] (μ : PMF Ω) (f₁ : Ω → α₁) (f₂ : Ω → α₂) (f₃ : Ω → α₃)
    (g : Ω → ℝ) (hg : ∀ z, μ z ≠ 0 →
      g z = Real.log ((μ.map f₁ (f₁ z)).toReal /
        ((μ.map f₂ (f₂ z)).toReal * (μ.map f₃ (f₃ z)).toReal))) :
    (∑ z : Ω, (μ z).toReal * g z) = pmfShannonEntropyReal (μ.map f₂) +
      pmfShannonEntropyReal (μ.map f₃) - pmfShannonEntropyReal (μ.map f₁) := by
  have hpt : ∀ z : Ω, (μ z).toReal * g z = (μ z).toReal * Real.log (μ.map f₁ (f₁ z)).toReal -
      (μ z).toReal * Real.log (μ.map f₂ (f₂ z)).toReal -
      (μ z).toReal * Real.log (μ.map f₃ (f₃ z)).toReal := fun z ↦ by
    by_cases hz : μ z = 0; · simp [hz]
    · have hp1 := toReal_map_pos μ f₁ hz; have hp2 := toReal_map_pos μ f₂ hz
      have hp3 := toReal_map_pos μ f₃ hz
      rw [hg z hz, Real.log_div hp1.ne' (mul_pos hp2 hp3).ne', Real.log_mul hp2.ne' hp3.ne']; ring
  simp_rw [hpt, Finset.sum_sub_distrib, sum_toReal_mul_log_map]; ring

private lemma sum_toReal_mul_log_ratio4 {Ω α₁ α₂ α₃ α₄ : Type*} [Fintype Ω] [Fintype α₁]
    [Fintype α₂] [Fintype α₃] [Fintype α₄] (μ : PMF Ω) (f₁ : Ω → α₁) (f₂ : Ω → α₂)
    (f₃ : Ω → α₃) (f₄ : Ω → α₄) (g : Ω → ℝ) (hg : ∀ z, μ z ≠ 0 →
      g z = Real.log (((μ.map f₁ (f₁ z)).toReal * (μ.map f₂ (f₂ z)).toReal) /
        ((μ.map f₃ (f₃ z)).toReal * (μ.map f₄ (f₄ z)).toReal))) :
    (∑ z : Ω, (μ z).toReal * g z) = pmfShannonEntropyReal (μ.map f₃) +
      pmfShannonEntropyReal (μ.map f₄) - pmfShannonEntropyReal (μ.map f₁) -
      pmfShannonEntropyReal (μ.map f₂) := by
  have hpt : ∀ z : Ω, (μ z).toReal * g z = (μ z).toReal * Real.log (μ.map f₁ (f₁ z)).toReal +
      (μ z).toReal * Real.log (μ.map f₂ (f₂ z)).toReal -
      (μ z).toReal * Real.log (μ.map f₃ (f₃ z)).toReal -
      (μ z).toReal * Real.log (μ.map f₄ (f₄ z)).toReal := fun z ↦ by
    by_cases hz : μ z = 0; · simp [hz]
    · have hp1 := toReal_map_pos μ f₁ hz; have hp2 := toReal_map_pos μ f₂ hz
      have hp3 := toReal_map_pos μ f₃ hz; have hp4 := toReal_map_pos μ f₄ hz
      rw [hg z hz, Real.log_div (mul_pos hp1 hp2).ne' (mul_pos hp3 hp4).ne',
        Real.log_mul hp1.ne' hp2.ne', Real.log_mul hp3.ne' hp4.ne']; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal_mul_log_map]; ring

private lemma pmfShannonEntropyReal_prod_channel {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W : α → PMF β) (q : PMF (α × β)) (hq : ∀ a b, q (a, b) = p a * W a b) :
    pmfShannonEntropyReal q =
      pmfShannonEntropyReal p + ∑ a : α, (p a).toReal * pmfShannonEntropyReal (W a) := by
  have hmul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.negMulLog (a * b) = b * Real.negMulLog a + a * Real.negMulLog b := fun a b ha hb ↦ by
    rcases ha.eq_or_lt with rfl | ha_pos; · simp
    rcases hb.eq_or_lt with rfl | hb_pos; · simp
    simp only [Real.negMulLog]; rw [Real.log_mul ha_pos.ne' hb_pos.ne']; ring
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hterm : ∀ a : α, ∑ b : β, Real.negMulLog (q (a, b)).toReal =
      Real.negMulLog (p a).toReal + (p a).toReal * pmfShannonEntropyReal (W a) := fun a ↦ by
    simp_rw [show ∀ b : β, Real.negMulLog (q (a, b)).toReal = (W a b).toReal *
        Real.negMulLog (p a).toReal + (p a).toReal * Real.negMulLog (W a b).toReal from fun b ↦ by
      rw [hq a b, ENNReal.toReal_mul]; exact hmul _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (W a).sum_toReal_eq_one,
      one_mul, pmfShannonEntropyReal_def]
  simp_rw [hterm, Finset.sum_add_distrib]

section HBChannels

variable {X Y W U : Type*}

/-- Marginal source PMF `p_X = p_{XY}.map Prod.fst`. -/
def hbPX (pXY : PMF (X × Y)) : PMF X := pXY.map Prod.fst

/-- Definitional unfolding of `hbPX`. -/
lemma hbPX_def (pXY : PMF (X × Y)) : hbPX pXY = pXY.map Prod.fst := by rfl

/-- Pointwise evaluation formula for `hbPX`. -/
lemma hbPX_apply (pXY : PMF (X × Y)) (x : X) : hbPX pXY x = pXY.map Prod.fst x := by
  rw [hbPX_def]

/-- Marginal source PMF of a Dirac source `PMF.pure z` is `PMF.pure z.1`. -/
@[simp]
lemma hbPX_pure (z : X × Y) : hbPX (PMF.pure z) = PMF.pure z.1 := by
  classical
  rw [hbPX_def]; ext x
  rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single z (fun _ h ↦ by simp [PMF.pure_apply, h])]
  simp [PMF.pure_apply]

/-- Induced marginal PMF `p_W` on the first auxiliary alphabet `W`. -/
def hbPW (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF W :=
  (hbJointPMF pXY κ).map fun z ↦ z.2.1

/-- Definitional unfolding of `hbPW`. -/
lemma hbPW_def (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    hbPW pXY κ = (hbJointPMF pXY κ).map fun z ↦ z.2.1 := by rfl

/-- Pointwise evaluation formula for `hbPW`. -/
lemma hbPW_apply (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (w : W) :
    hbPW pXY κ w = (hbJointPMF pXY κ).map (fun z ↦ z.2.1) w := by rw [hbPW_def]

private lemma hbJointPMF_pure (pXY : PMF (X × Y)) (w₀ : W) (u₀ : U) :
    hbJointPMF pXY (fun _ ↦ PMF.pure (w₀, u₀)) = pXY.map (fun xy ↦ (xy, (w₀, u₀))) := by
  classical
  ext ⟨xy₀, wu₀⟩
  rw [hbJointPMF_apply, PMF.map_apply, tsum_eq_single xy₀]
  · by_cases hwu : wu₀ = (w₀, u₀) <;> simp [PMF.pure_apply, hwu]
  · intro xy hxy; simp [Prod.ext_iff, Ne.symm hxy]

/-- Induced marginal `hbPW` of a constant Dirac channel `fun _ ↦ PMF.pure (w₀, u₀)` is
`PMF.pure w₀`. -/
@[simp]
lemma hbPW_pure (pXY : PMF (X × Y)) (w₀ : W) (u₀ : U) :
    hbPW pXY (fun _ ↦ PMF.pure (w₀, u₀)) = PMF.pure w₀ := by
  rw [hbPW_def, hbJointPMF_pure, PMF.map_comp]; exact PMF.map_const pXY w₀

private def hbPXW (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF (X × W) :=
  (hbJointPMF pXY κ).map fun z ↦ (z.1.1, z.2.1)

private def hbPWU (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF (W × U) :=
  (hbJointPMF pXY κ).map Prod.snd

private lemma hbPWU_pure (pXY : PMF (X × Y)) (w₁ : W) (u₁ : U) :
    hbPWU pXY (fun _ ↦ PMF.pure (w₁, u₁)) = PMF.pure (w₁, u₁) := by
  rw [hbPWU, hbJointPMF_pure, PMF.map_comp]; exact PMF.map_const pXY (w₁, u₁)

private def hbPXWU (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF (X × W × U) :=
  (hbJointPMF pXY κ).map fun z ↦ (z.1.1, z.2.1, z.2.2)

private def hbPYW (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF (Y × W) :=
  (hbJointPMF pXY κ).map fun z ↦ (z.1.2, z.2.1)

private def hbPWY (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF (W × Y) :=
  (hbJointPMF pXY κ).map fun z ↦ (z.2.1, z.1.2)

private def hbPUYW (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF (U × Y × W) :=
  (hbJointPMF pXY κ).map fun z ↦ (z.2.2, z.1.2, z.2.1)

private def hbPW_UY (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF (W × (U × Y)) :=
  (hbJointPMF pXY κ).map fun z ↦ (z.2.1, (z.2.2, z.1.2))

private def hbPWY_U (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : PMF ((W × Y) × U) :=
  (hbJointPMF pXY κ).map fun z ↦ ((z.2.1, z.1.2), z.2.2)

private def hbPW_X (κ : X → PMF (W × U)) (x : X) : PMF W := (κ x).map Prod.fst

private def hbPUGivenWX [Fintype U] (u₀ : U) (κ : X → PMF (W × U)) (w : W) (x : X) :
    PMF U := condPMF u₀ (κ x) w

/-- Conditional PMF `p(y | x)` extracted from `pXY` (defaulting to `PMF.pure y₀` when
`hbPX pXY x = 0`). -/
def hbPYGivenX [Fintype Y] (y₀ : Y) (pXY : PMF (X × Y)) (x : X) : PMF Y :=
  condPMF y₀ pXY x

/-- When `hbPX pXY x = 0`, `hbPYGivenX y₀ pXY x` defaults to `PMF.pure y₀`. -/
@[simp]
lemma hbPYGivenX_of_eq_zero [Fintype Y] (y₀ : Y) (pXY : PMF (X × Y)) (x : X)
    (hx : hbPX pXY x = 0) : hbPYGivenX y₀ pXY x = PMF.pure y₀ := by
  rw [hbPX_apply] at hx; dsimp only [hbPYGivenX, condPMF]; split_ifs; rfl

/-- Induced conditional PMF `p(u | w)` extracted from the `(W, U)` marginal of `hbJointPMF pXY κ`
(defaulting to `PMF.pure u₀` when `hbPW pXY κ w = 0`). -/
def hbPUGivenW [Fintype U] (u₀ : U) (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (w : W) : PMF U := condPMF u₀ (hbPWU pXY κ) w

/-- When `hbPW pXY κ w = 0`, `hbPUGivenW u₀ pXY κ w` defaults to `PMF.pure u₀`. -/
@[simp]
lemma hbPUGivenW_of_eq_zero [Fintype U] (u₀ : U) (pXY : PMF (X × Y))
    (κ : X → PMF (W × U)) (w : W) (hw : hbPW pXY κ w = 0) :
    hbPUGivenW u₀ pXY κ w = PMF.pure u₀ := by
  have h : (hbPWU pXY κ).map Prod.fst w = 0 := by rw [hbPWU, PMF.map_comp]; exact hw
  dsimp only [hbPUGivenW, condPMF]; split_ifs; rfl

private def hbPY_W [Fintype Y] (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (w : W) : PMF Y := condPMF y₀ (hbPWY pXY κ) w

private def hbPUY_W [Fintype U] [Fintype Y] (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y))
    (κ : X → PMF (W × U)) (w : W) : PMF (U × Y) := condPMF (u₀, y₀) (hbPW_UY pXY κ) w

private def hbPUGivenWY [Fintype U] (u₀ : U) (pXY : PMF (X × Y))
    (κ : X → PMF (W × U)) (w : W) (y : Y) : PMF U := condPMF u₀ (hbPWY_U pXY κ) (w, y)

private lemma hbPX_eq_map_joint (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    (hbJointPMF pXY κ).map (fun z ↦ z.1.1) = hbPX pXY := by
  rw [hbJointPMF_def, PMF.map_bind]; simp_rw [PMF.map_comp]
  change pXY.bind (fun xy ↦ (κ xy.1).map (Function.const (W × U) xy.1)) = hbPX pXY
  simp_rw [PMF.map_const]; rfl

private lemma hbPW_X_mul_hbPUGivenWX [Fintype U] (u₀ : U) (κ : X → PMF (W × U))
    (x : X) (w : W) (u : U) : hbPW_X κ x w * hbPUGivenWX u₀ κ w x u = κ x (w, u) :=
  mul_condPMF_eq u₀ (κ x) w u

/-- Marginal-times-conditional factorization `hbPX pXY x * hbPYGivenX y₀ pXY x y = pXY (x, y)`. -/
lemma hbPX_mul_hbPYGivenX [Fintype Y] (y₀ : Y) (pXY : PMF (X × Y)) (x : X)
    (y : Y) : hbPX pXY x * hbPYGivenX y₀ pXY x y = pXY (x, y) :=
  mul_condPMF_eq y₀ pXY x y

private lemma hbPW_mul_hbPUGivenW [Fintype U] (u₀ : U) (pXY : PMF (X × Y))
    (κ : X → PMF (W × U)) (w : W) (u : U) :
    hbPW pXY κ w * hbPUGivenW u₀ pXY κ w u = hbPWU pXY κ (w, u) := by
  have h : (hbPWU pXY κ).map Prod.fst = hbPW pXY κ := by rw [hbPWU, PMF.map_comp]; rfl
  rw [← h]; exact mul_condPMF_eq u₀ (hbPWU pXY κ) w u

/-- For a constant Dirac channel `fun _ ↦ PMF.pure (w₀, u₀)`, `hbPUGivenW u₀` equals `PMF.pure u₀`.
-/
@[simp]
lemma hbPUGivenW_pure [Fintype U] (u₀ : U) (pXY : PMF (X × Y)) (w₀ : W) (w : W) :
    hbPUGivenW u₀ pXY (fun _ ↦ PMF.pure (w₀, u₀)) w = PMF.pure u₀ := by
  by_cases hw : hbPW pXY (fun _ ↦ PMF.pure (w₀, u₀)) w = 0
  · exact hbPUGivenW_of_eq_zero u₀ pXY _ w hw
  · have hww : w = w₀ := by by_contra hne; exact hw (by simp [hbPW_pure, hne])
    subst hww; ext u
    have hmul := hbPW_mul_hbPUGivenW u₀ pXY (fun _ ↦ PMF.pure (w, u₀)) w u
    have hwu : hbPWU pXY (fun _ ↦ PMF.pure (w, u₀)) (w, u) = PMF.pure u₀ u := by
      rw [hbPWU, hbJointPMF_pure, PMF.map_comp]
      change (pXY.map (Function.const _ (w, u₀))) (w, u) = PMF.pure u₀ u
      rw [PMF.map_const, PMF.pure_apply, PMF.pure_apply]; by_cases hu : u = u₀ <;> simp [hu]
    rw [show hbPW pXY (fun _ ↦ PMF.pure (w, u₀)) w = 1 by simp, one_mul, hwu] at hmul
    exact hmul

private lemma hbPW_mul_hbPY_W [Fintype Y] (y₀ : Y) (pXY : PMF (X × Y))
    (κ : X → PMF (W × U)) (w : W) (y : Y) :
    hbPW pXY κ w * hbPY_W y₀ pXY κ w y = hbPWY pXY κ (w, y) := by
  have h : (hbPWY pXY κ).map Prod.fst = hbPW pXY κ := by rw [hbPWY, PMF.map_comp]; rfl
  rw [← h]; exact mul_condPMF_eq y₀ (hbPWY pXY κ) w y

private lemma pmf_map_eq_of_iff {α β γ : Type*} (μ : PMF α) (f : α → β) (g : α → γ)
    (b : β) (c : γ) (h : ∀ a, b = f a ↔ c = g a) : μ.map f b = μ.map g c := by
  classical
  simp only [PMF.map_apply]
  exact tsum_congr fun a ↦ by
    by_cases hb : b = f a <;> [simp [hb, (h a).1 hb]; simp [hb, mt (h a).2 hb]]

private lemma hbPW_UY_apply (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (w : W) (u : U) (y : Y) :
    hbPW_UY pXY κ (w, (u, y)) = hbPUYW pXY κ (u, y, w) :=
  pmf_map_eq_of_iff _ _ _ _ _ fun z ↦ by simp only [Prod.ext_iff]; tauto

private lemma hbPWY_U_apply (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (w : W) (y : Y) (u : U) :
    hbPWY_U pXY κ ((w, y), u) = hbPUYW pXY κ (u, y, w) :=
  pmf_map_eq_of_iff _ _ _ _ _ fun z ↦ by simp only [Prod.ext_iff]; tauto

private lemma hbPWY_apply_eq_hbPYW (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (w : W) (y : Y) :
    hbPWY pXY κ (w, y) = hbPYW pXY κ (y, w) :=
  pmf_map_eq_of_iff _ _ _ _ _ fun z ↦ by simp only [Prod.ext_iff]; tauto

private lemma hbPW_mul_hbPUY_W [Fintype Y] [Fintype U] (u₀ : U) (y₀ : Y)
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (w : W) (u : U) (y : Y) :
    hbPW pXY κ w * hbPUY_W u₀ y₀ pXY κ w (u, y) = hbPUYW pXY κ (u, y, w) := by
  have h : (hbPW_UY pXY κ).map Prod.fst = hbPW pXY κ := by rw [hbPW_UY, PMF.map_comp]; rfl
  rw [← h, hbPUY_W, mul_condPMF_eq, hbPW_UY_apply]

private lemma hbPWY_mul_hbPUGivenWY [Fintype U] (u₀ : U) (pXY : PMF (X × Y))
    (κ : X → PMF (W × U)) (w : W) (y : Y) (u : U) :
    hbPWY pXY κ (w, y) * hbPUGivenWY u₀ pXY κ w y u = hbPUYW pXY κ (u, y, w) := by
  have h : (hbPWY_U pXY κ).map Prod.fst = hbPWY pXY κ := by rw [hbPWY_U, PMF.map_comp]; rfl
  rw [← h, hbPUGivenWY, mul_condPMF_eq, hbPWY_U_apply]

private lemma hbPUY_W_eq_mul_of_ne_zero [Fintype Y] [Fintype U] (u₀ : U) (y₀ : Y)
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) {w : W} {u : U} {y : Y}
    (hne : hbPUYW pXY κ (u, y, w) ≠ 0) :
    0 < (hbPY_W y₀ pXY κ w y).toReal ∧ (hbPUY_W u₀ y₀ pXY κ w (u, y)).toReal =
      (hbPY_W y₀ pXY κ w y).toReal * (hbPUGivenWY u₀ pXY κ w y u).toReal ∧
      0 < (hbPUGivenW u₀ pXY κ w u).toReal ∧ 0 < (hbPUY_W u₀ y₀ pXY κ w (u, y)).toReal := by
  have h1 := hbPW_mul_hbPUY_W u₀ y₀ pXY κ w u y
  have h2 : hbPW pXY κ w * (hbPY_W y₀ pXY κ w y * hbPUGivenWY u₀ pXY κ w y u) =
      hbPUYW pXY κ (u, y, w) := by rw [← mul_assoc, hbPW_mul_hbPY_W, hbPWY_mul_hbPUGivenWY]
  have hw0 : hbPW pXY κ w ≠ 0 := fun h0 ↦ hne (by rw [← h1, h0, zero_mul])
  have huy0 : hbPUY_W u₀ y₀ pXY κ w (u, y) ≠ 0 := fun h0 ↦ hne (by rw [← h1, h0, mul_zero])
  have hwy0 : hbPWY pXY κ (w, y) ≠ 0 :=
    fun h0 ↦ hne (by rw [← hbPWY_mul_hbPUGivenWY u₀ pXY κ w y u, h0, zero_mul])
  have hy0 : hbPY_W y₀ pXY κ w y ≠ 0 :=
    fun h0 ↦ hwy0 (by rw [← hbPW_mul_hbPY_W y₀ pXY κ w y, h0, mul_zero])
  have hwu0 : hbPWU pXY κ (w, u) ≠ 0 :=
    (show (hbPUYW pXY κ).map (fun q ↦ (q.2.2, q.1)) = hbPWU pXY κ by
      rw [hbPUYW, PMF.map_comp]; rfl) ▸ ne_zero_map_of_ne_zero _ (fun q ↦ (q.2.2, q.1)) hne
  have hu0 : hbPUGivenW u₀ pXY κ w u ≠ 0 :=
    fun h0 ↦ hwu0 (by rw [← hbPW_mul_hbPUGivenW u₀ pXY κ w u, h0, mul_zero])
  rw [mul_comm (hbPW pXY κ w)] at h1 h2
  have heq : hbPUY_W u₀ y₀ pXY κ w (u, y) = hbPY_W y₀ pXY κ w y * hbPUGivenWY u₀ pXY κ w y u :=
    (ENNReal.mul_left_inj hw0 ((hbPW pXY κ).apply_ne_top w)).mp (h1.trans h2.symm)
  exact ⟨ENNReal.toReal_pos hy0 ((hbPY_W y₀ pXY κ w).apply_ne_top _),
    by rw [heq, ENNReal.toReal_mul],
    ENNReal.toReal_pos hu0 ((hbPUGivenW u₀ pXY κ w).apply_ne_top _),
    ENNReal.toReal_pos huy0 ((hbPUY_W u₀ y₀ pXY κ w).apply_ne_top _)⟩

private lemma map_hbJointPMF_factor {α : Type*} (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (f : (X × Y) × (W × U) → α) (a : α) (P₁ : X × Y → Prop) (P₂ : W × U → Prop) (x₀ : X)
    (hiff : ∀ xy wu, a = f (xy, wu) ↔ P₁ xy ∧ P₂ wu) (hx : ∀ xy, P₁ xy → xy.1 = x₀) :
    (hbJointPMF pXY κ).map f a =
      (∑' xy : X × Y, by classical exact if P₁ xy then pXY xy else 0) *
        (∑' wu : W × U, by classical exact if P₂ wu then κ x₀ wu else 0) := by
  classical
  rw [PMF.map_apply, tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun xy ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun wu ↦ ?_
  rw [hbJointPMF_apply, hiff xy wu]
  by_cases h1 : P₁ xy <;> simp [h1, hx xy]

private lemma hbPXW_apply (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (x : X) (w : W) :
    hbPXW pXY κ (x, w) = hbPX pXY x * hbPW_X κ x w := by
  rw [hbPXW, map_hbJointPMF_factor pXY κ _ (x, w) (fun xy ↦ x = xy.1) (fun wu ↦ w = wu.1) x
    (fun _ _ ↦ Prod.ext_iff) fun _ h ↦ h.symm]
  simp only [hbPX, hbPW_X, PMF.map_apply]

private lemma hbPXWU_apply (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (x : X) (w : W) (u : U) :
    hbPXWU pXY κ (x, w, u) = hbPX pXY x * κ x (w, u) := by
  rw [hbPXWU, map_hbJointPMF_factor pXY κ _ (x, w, u) (fun xy ↦ x = xy.1) (fun wu ↦ (w, u) = wu)
    x (fun _ _ ↦ by simp only [Prod.ext_iff]) fun _ h ↦ h.symm,
    tsum_eq_single (w, u) (fun _ h ↦ ite_eq_right (Ne.symm h)), ite_eq_left rfl,
    hbPX, PMF.map_apply]

section FiniteChannels

variable [Fintype X] [Fintype Y] [Fintype W] [Fintype U]

/-- Tower factorization of `PMF.pi (fun _ : Fin n ↦ pXY)` into source marginal `Xⁿ` and
conditional product `Yⁿ | Xⁿ`. -/
lemma sum_pi_pXY_eq_tower (y₀ : Y) (pXY : PMF (X × Y)) (n : ℕ)
    (φ : (Fin n → X) → (Fin n → Y) → ℝ) :
    (∑ z : Fin n → X × Y, (PMF.pi (fun _ : Fin n ↦ pXY) z).toReal *
      φ (fun t ↦ (z t).1) (fun t ↦ (z t).2)) =
      ∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ hbPX pXY) x).toReal *
        ∑ y : Fin n → Y, (PMF.pi (fun t ↦ hbPYGivenX y₀ pXY (x t)) y).toReal * φ x y := by
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    ⟨fun z ↦ (fun t ↦ (z t).1, fun t ↦ (z t).2), fun xy t ↦ (xy.1 t, xy.2 t),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [show (∑ z : Fin n → X × Y, (PMF.pi (fun _ : Fin n ↦ pXY) z).toReal *
      φ (fun t ↦ (z t).1) (fun t ↦ (z t).2)) = ∑ xy : (Fin n → X) × (Fin n → Y),
      (PMF.pi (fun _ : Fin n ↦ pXY) (e.symm xy)).toReal * φ xy.1 xy.2 from
    Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← mul_assoc]; congr 1
  simp only [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ ↦ (toReal_mul_condPMF_eq y₀ pXY (x t) (y t)).symm

private lemma sum_hbJointPMF_eq_tower (y₀ : Y) (u₀ : U) (pXY : PMF (X × Y))
    (κ : X → PMF (W × U)) (φ : X → W → U → Y → ℝ) :
    (∑ z : (X × Y) × (W × U), (hbJointPMF pXY κ z).toReal * φ z.1.1 z.2.1 z.2.2 z.1.2) =
      ∑ x : X, (hbPX pXY x).toReal * ∑ w : W, (hbPW_X κ x w).toReal *
        ∑ u : U, (hbPUGivenWX u₀ κ w x u).toReal *
          ∑ y : Y, (hbPYGivenX y₀ pXY x y).toReal * φ x w u y := by
  have hrhs : ∀ x w u, ∑ y : Y, (hbPX pXY x).toReal * ((hbPW_X κ x w).toReal *
      ((hbPUGivenWX u₀ κ w x u).toReal * ((hbPYGivenX y₀ pXY x y).toReal * φ x w u y))) =
      ∑ y : Y, (pXY (x, y)).toReal * (κ x (w, u)).toReal * φ x w u y := fun x w u ↦
    Finset.sum_congr rfl fun y _ ↦ by
      have h1 : (hbPX pXY x).toReal * (hbPYGivenX y₀ pXY x y).toReal = (pXY (x, y)).toReal :=
        toReal_mul_condPMF_eq y₀ pXY x y
      have h2 : (hbPW_X κ x w).toReal * (hbPUGivenWX u₀ κ w x u).toReal = (κ x (w, u)).toReal := by
        rw [← ENNReal.toReal_mul, hbPW_X_mul_hbPUGivenWX]
      rw [← h1, ← h2]; ring
  simp_rw [Finset.mul_sum, hrhs]; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hbJointPMF_apply, ENNReal.toReal_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm

private def hbIota1 (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (x : X) (w : W) : ℝ :=
  Real.log ((hbPW_X κ x w).toReal / (hbPW pXY κ w).toReal)

private def hbIota2 (u₀ : U) (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (x : X) (w : W) (u : U) : ℝ :=
  Real.log ((hbPUGivenWX u₀ κ w x u).toReal / (hbPUGivenW u₀ pXY κ w u).toReal)

private def hbIota3 (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (w : W) (u : U) (y : Y) : ℝ :=
  Real.log ((hbPUY_W u₀ y₀ pXY κ w (u, y)).toReal /
    ((hbPUGivenW u₀ pXY κ w u).toReal * (hbPY_W y₀ pXY κ w y).toReal))

/-- Single-letter mutual information $I(X; W)$ computed via expected log-likelihood ratio. -/
def hbI1 (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : ℝ :=
  ∑ z : (X × Y) × (W × U), (hbJointPMF pXY κ z).toReal * hbIota1 pXY κ z.1.1 z.2.1

/-- Single-letter conditional mutual information $I(X; U \mid W)$ computed via expected
log-likelihood ratio. -/
def hbI2 (u₀ : U) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : ℝ :=
  ∑ z : (X × Y) × (W × U), (hbJointPMF pXY κ z).toReal * hbIota2 u₀ pXY κ z.1.1 z.2.1 z.2.2

/-- Single-letter conditional mutual information $I(U; Y \mid W)$ computed via expected
log-likelihood ratio. -/
def hbI3 (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : ℝ :=
  ∑ z : (X × Y) × (W × U), (hbJointPMF pXY κ z).toReal * hbIota3 u₀ y₀ pXY κ z.2.1 z.2.2 z.1.2

private lemma entropy_map_eq_of_inj {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α)
    {f : α → β} (hf : Function.Injective f) :
    pmfShannonEntropyReal (μ.map f) = pmfShannonEntropyReal μ :=
  (pmfShannonEntropyReal_map_eq_iff μ f).2 hf.injOn

private lemma hbI1_eq (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    hbI1 pXY κ = pmfShannonEntropyReal (hbPX pXY) + pmfShannonEntropyReal (hbPW pXY κ) -
      pmfShannonEntropyReal (hbPXW pXY κ) := by
  have h := sum_toReal_mul_log_ratio3 (hbJointPMF pXY κ) (fun z ↦ (z.1.1, z.2.1)) (fun z ↦ z.1.1)
    (fun z ↦ z.2.1) (fun z ↦ hbIota1 pXY κ z.1.1 z.2.1) fun z hz ↦ by
      have hx : 0 < (hbPX pXY z.1.1).toReal := ENNReal.toReal_pos
        (by rw [← hbPX_eq_map_joint pXY κ]; exact ne_zero_map_of_ne_zero _ (fun q ↦ q.1.1) hz)
        ((hbPX pXY).apply_ne_top _)
      have hw : 0 < (hbPW pXY κ z.2.1).toReal := ENNReal.toReal_pos
        (by rw [hbPW_def]; exact ne_zero_map_of_ne_zero _ (fun q ↦ q.2.1) hz)
        ((hbPW pXY κ).apply_ne_top _)
      rw [hbIota1, hbPX_eq_map_joint pXY κ]
      change Real.log ((hbPW_X κ z.1.1 z.2.1).toReal / (hbPW pXY κ z.2.1).toReal) =
        Real.log ((hbPXW pXY κ (z.1.1, z.2.1)).toReal /
          ((hbPX pXY z.1.1).toReal * (hbPW pXY κ z.2.1).toReal))
      rw [hbPXW_apply, ENNReal.toReal_mul]; congr 1; field_simp [hx.ne', hw.ne']
  rw [hbPX_eq_map_joint pXY κ] at h; rw [hbPW_def]; dsimp only [hbPXW]; exact h

private lemma hbI2_eq (u₀ : U) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    hbI2 u₀ pXY κ = pmfShannonEntropyReal (hbPXW pXY κ) + pmfShannonEntropyReal (hbPWU pXY κ) -
      pmfShannonEntropyReal (hbPW pXY κ) - pmfShannonEntropyReal (hbPXWU pXY κ) := by
  refine (sum_toReal_mul_log_ratio4 (hbJointPMF pXY κ) (fun z ↦ (z.1.1, z.2.1, z.2.2))
    (fun z ↦ z.2.1) (fun z ↦ (z.1.1, z.2.1)) Prod.snd
    (fun z ↦ hbIota2 u₀ pXY κ z.1.1 z.2.1 z.2.2) fun z hz ↦ ?_).trans ?_
  · have hwu0 : hbPWU pXY κ (z.2.1, z.2.2) ≠ 0 := by
      dsimp only [hbPWU]; exact ne_zero_map_of_ne_zero _ Prod.snd hz
    have hw : 0 < (hbPW pXY κ z.2.1).toReal := ENNReal.toReal_pos
      (by rw [hbPW_def]; exact ne_zero_map_of_ne_zero _ (fun q ↦ q.2.1) hz)
      ((hbPW pXY κ).apply_ne_top _)
    have hxw : 0 < (hbPXW pXY κ (z.1.1, z.2.1)).toReal := ENNReal.toReal_pos
      (by dsimp only [hbPXW]; exact ne_zero_map_of_ne_zero _ (fun q ↦ (q.1.1, q.2.1)) hz)
      ((hbPXW pXY κ).apply_ne_top _)
    have huw : 0 < (hbPUGivenW u₀ pXY κ z.2.1 z.2.2).toReal := ENNReal.toReal_pos (fun h0 ↦
      hwu0 (by rw [← hbPW_mul_hbPUGivenW u₀ pXY κ z.2.1 z.2.2, h0, mul_zero]))
      ((hbPUGivenW u₀ pXY κ z.2.1).apply_ne_top _)
    have hA : hbPXWU pXY κ (z.1.1, z.2.1, z.2.2) =
        hbPXW pXY κ (z.1.1, z.2.1) * hbPUGivenWX u₀ κ z.2.1 z.1.1 z.2.2 := by
      rw [hbPXW_apply, mul_assoc, hbPW_X_mul_hbPUGivenWX, hbPXWU_apply]
    change Real.log _ = Real.log (((hbPXWU pXY κ (z.1.1, z.2.1, z.2.2)).toReal *
        (hbPW pXY κ z.2.1).toReal) /
      ((hbPXW pXY κ (z.1.1, z.2.1)).toReal * (hbPWU pXY κ (z.2.1, z.2.2)).toReal))
    rw [hA, ← hbPW_mul_hbPUGivenW u₀ pXY κ z.2.1 z.2.2, ENNReal.toReal_mul, ENNReal.toReal_mul]
    congr 1; field_simp [hxw.ne', hw.ne', huw.ne']
  · rw [hbPW_def]; dsimp only [hbPXW, hbPWU, hbPXWU]; ring

private lemma hbI3_eq (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    hbI3 u₀ y₀ pXY κ = pmfShannonEntropyReal (hbPWU pXY κ) +
      pmfShannonEntropyReal (hbPYW pXY κ) - pmfShannonEntropyReal (hbPW pXY κ) -
      pmfShannonEntropyReal (hbPUYW pXY κ) := by
  refine (sum_toReal_mul_log_ratio4 (hbJointPMF pXY κ) (fun z ↦ (z.2.2, z.1.2, z.2.1))
    (fun z ↦ z.2.1) Prod.snd (fun z ↦ (z.1.2, z.2.1))
    (fun z ↦ hbIota3 u₀ y₀ pXY κ z.2.1 z.2.2 z.1.2) fun z hz ↦ ?_).trans ?_
  · have hwu0 : hbPWU pXY κ (z.2.1, z.2.2) ≠ 0 := by
      dsimp only [hbPWU]; exact ne_zero_map_of_ne_zero _ Prod.snd hz
    have hyw0 : hbPYW pXY κ (z.1.2, z.2.1) ≠ 0 := by
      dsimp only [hbPYW]; exact ne_zero_map_of_ne_zero _ (fun q ↦ (q.1.2, q.2.1)) hz
    have hw : 0 < (hbPW pXY κ z.2.1).toReal := ENNReal.toReal_pos
      (by rw [hbPW_def]; exact ne_zero_map_of_ne_zero _ (fun q ↦ q.2.1) hz)
      ((hbPW pXY κ).apply_ne_top _)
    have huw : 0 < (hbPUGivenW u₀ pXY κ z.2.1 z.2.2).toReal := ENNReal.toReal_pos (fun h0 ↦
      hwu0 (by rw [← hbPW_mul_hbPUGivenW u₀ pXY κ z.2.1 z.2.2, h0, mul_zero]))
      ((hbPUGivenW u₀ pXY κ z.2.1).apply_ne_top _)
    have hyw : 0 < (hbPY_W y₀ pXY κ z.2.1 z.1.2).toReal := ENNReal.toReal_pos (fun h0 ↦
      hyw0 (hbPWY_apply_eq_hbPYW pXY κ z.2.1 z.1.2 ▸
        by rw [← hbPW_mul_hbPY_W y₀ pXY κ z.2.1 z.1.2, h0, mul_zero]))
      ((hbPY_W y₀ pXY κ z.2.1).apply_ne_top _)
    change Real.log _ = Real.log (((hbPUYW pXY κ (z.2.2, z.1.2, z.2.1)).toReal *
        (hbPW pXY κ z.2.1).toReal) /
      ((hbPWU pXY κ (z.2.1, z.2.2)).toReal * (hbPYW pXY κ (z.1.2, z.2.1)).toReal))
    rw [← hbPW_mul_hbPUY_W u₀ y₀ pXY κ z.2.1 z.2.2 z.1.2,
      ← hbPW_mul_hbPUGivenW u₀ pXY κ z.2.1 z.2.2,
      ← hbPWY_apply_eq_hbPYW, ← hbPW_mul_hbPY_W y₀ pXY κ z.2.1 z.1.2, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    congr 1; field_simp [hw.ne', huw.ne', hyw.ne']
  · rw [hbPW_def]; dsimp only [hbPWU, hbPYW, hbPUYW]; ring

private lemma hb_markov_entropy_identity (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    pmfShannonEntropyReal ((hbJointPMF pXY κ).map fun z ↦ (z.1.1, z.1.2, z.2.1)) -
        pmfShannonEntropyReal (hbJointPMF pXY κ) =
      pmfShannonEntropyReal (hbPXW pXY κ) - pmfShannonEntropyReal (hbPXWU pXY κ) := by
  let μ := hbJointPMF pXY κ
  let pXYW := μ.map fun z ↦ (z.1.1, z.1.2, z.2.1)
  let eXY_W : ((X × Y) × W) ≃ (X × Y × W) :=
    ⟨fun p ↦ (p.1.1, p.1.2, p.2), fun q ↦ ((q.1, q.2.1), q.2.2), fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      fun ⟨_, _, _⟩ ↦ rfl⟩
  let eX_WU : (X × (W × U)) ≃ (X × W × U) :=
    ⟨fun p ↦ (p.1, p.2.1, p.2.2), fun q ↦ (q.1, (q.2.1, q.2.2)), fun ⟨_, ⟨_, _⟩⟩ ↦ rfl,
      fun ⟨_, _, _⟩ ↦ rfl⟩
  have hpXYW_eq : ∀ xy w, pXYW.map eXY_W.symm (xy, w) = pXY xy * hbPW_X κ xy.1 w :=
    fun ⟨x, y⟩ w ↦ by
      rw [pmf_map_equiv_apply]
      change pXYW (x, y, w) = pXY (x, y) * hbPW_X κ x w
      rw [map_hbJointPMF_factor pXY κ _ (x, y, w) (fun xy' ↦ (x, y) = xy') (fun wu ↦ w = wu.1) x
        (fun _ _ ↦ by simp only [Prod.ext_iff, and_assoc])
        fun _ h ↦ (congrArg Prod.fst h).symm,
        tsum_eq_single (x, y) (fun _ h ↦ ite_eq_right (Ne.symm h)), ite_eq_left rfl,
        hbPW_X, PMF.map_apply]
  have h1 : pmfShannonEntropyReal pXYW = pmfShannonEntropyReal pXY +
      ∑ xy : X × Y, (pXY xy).toReal * pmfShannonEntropyReal (hbPW_X κ xy.1) :=
    (entropy_map_eq_of_inj pXYW eXY_W.symm.injective).symm.trans
      (pmfShannonEntropyReal_prod_channel pXY (fun xy ↦ hbPW_X κ xy.1) _ hpXYW_eq)
  have h2 := pmfShannonEntropyReal_prod_channel pXY (fun xy ↦ κ xy.1) μ
    (hbJointPMF_apply pXY κ ⟨·, ·⟩)
  have h3 := pmfShannonEntropyReal_prod_channel (hbPX pXY) (hbPW_X κ) _ (hbPXW_apply pXY κ)
  have h4 : pmfShannonEntropyReal (hbPXWU pXY κ) = pmfShannonEntropyReal (hbPX pXY) +
      ∑ x : X, (hbPX pXY x).toReal * pmfShannonEntropyReal (κ x) :=
    (entropy_map_eq_of_inj _ eX_WU.symm.injective).symm.trans
      (pmfShannonEntropyReal_prod_channel (hbPX pXY) κ _ fun x wu ↦ by
        rw [pmf_map_equiv_apply]; exact hbPXWU_apply pXY κ x wu.1 wu.2)
  have hsum_xy : ∀ φ : X → ℝ,
      (∑ xy : X × Y, (pXY xy).toReal * φ xy.1) = ∑ x : X, (hbPX pXY x).toReal * φ x := fun φ ↦ by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul, hbPX, pXY.map_fst_apply_fintype x,
      ENNReal.toReal_sum fun y _ ↦ pXY.apply_ne_top (x, y)]
  rw [h1, h2, h3, h4, hsum_xy (fun x ↦ pmfShannonEntropyReal (hbPW_X κ x)),
    hsum_xy (fun x ↦ pmfShannonEntropyReal (κ x))]; ring

/-- Rate identity expressing `hbChannelRateNat pXY κ` as `hbI1 + hbI2 - hbI3`. -/
lemma hbChannelRateNat_eq_hbI (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    hbChannelRateNat pXY κ = hbI1 pXY κ + hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ := by
  rw [hbChannelRateNat_def, hbI1_eq, hbI2_eq, hbI3_eq]; dsimp only
  have hpx := hbPX_eq_map_joint pXY κ; have hmarkov := hb_markov_entropy_identity pXY κ; rw [hpx]
  change (pmfShannonEntropyReal (hbPX pXY) + pmfShannonEntropyReal (hbPW pXY κ) -
      pmfShannonEntropyReal (hbPXW pXY κ)) +
    (pmfShannonEntropyReal ((hbJointPMF pXY κ).map fun z ↦ (z.1.1, z.1.2, z.2.1)) +
      pmfShannonEntropyReal (hbPUYW pXY κ) - pmfShannonEntropyReal (hbPYW pXY κ) -
      pmfShannonEntropyReal (hbJointPMF pXY κ)) = _; linarith

private lemma hbEntropyRV {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF Ω) {f : Ω → α} (hf : Measurable f) :
    shannonEntropyRVReal f μ.toMeasure = pmfShannonEntropyReal (μ.map f) := by
  rw [shannonEntropyRVReal_def, μ.toMeasure_map f hf, shannonEntropyReal_toMeasure]

private lemma top_measurableSingletonClass (α : Type*) :
    @MeasurableSingletonClass α (⊤ : MeasurableSpace α) :=
  @MeasurableSingletonClass.mk α ⊤ fun _ ↦ trivial

private lemma hb_info_nonneg_of_measurable [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace W]
    [MeasurableSingletonClass W] [MeasurableSpace U] [MeasurableSingletonClass U]
    (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    0 ≤ hbI1 pXY κ ∧ 0 ≤ hbI2 u₀ pXY κ ∧ 0 ≤ hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ := by
  let μ := hbJointPMF pXY κ
  have hfX : Measurable (fun z : (X × Y) × (W × U) ↦ z.1.1) := measurable_fst.fst
  have hfW : Measurable (fun z : (X × Y) × (W × U) ↦ z.2.1) := measurable_snd.fst
  have hfU : Measurable (fun z : (X × Y) × (W × U) ↦ z.2.2) := measurable_snd.snd
  have hmi : (mutualInfoRV (fun z ↦ z.1.1) (fun z ↦ z.2.1) μ.toMeasure).toReal = hbI1 pXY κ := by
    rw [toReal_mutualInfoRV_eq_add_sub_joint hfX.aemeasurable hfW.aemeasurable, hbEntropyRV μ hfX,
      hbEntropyRV μ hfW, hbEntropyRV μ (hfX.prodMk hfW), hbPX_eq_map_joint pXY κ, hbI1_eq]; rfl
  have hcmi2 : condMutualInfoRVReal (fun z ↦ z.1.1) (fun z ↦ z.2.2) (fun z ↦ z.2.1) μ.toMeasure =
      hbI2 u₀ pXY κ := by
    rw [condMutualInfoRVReal_eq_joint hfX.aemeasurable hfU.aemeasurable hfW.aemeasurable,
      hbEntropyRV μ (hfX.prodMk hfW), hbEntropyRV μ (hfU.prodMk hfW),
      hbEntropyRV μ ((hfX.prodMk hfU).prodMk hfW), hbEntropyRV μ hfW, hbI2_eq]
    have hUW : pmfShannonEntropyReal (μ.map fun z ↦ (z.2.2, z.2.1)) =
        pmfShannonEntropyReal (hbPWU pXY κ) :=
      (show (hbPWU pXY κ).map Prod.swap = μ.map (fun z ↦ (z.2.2, z.2.1)) by
        rw [hbPWU, PMF.map_comp]; rfl) ▸ entropy_map_eq_of_inj _ Prod.swap_injective
    let e : (X × W × U) ≃ ((X × U) × W) :=
      ⟨fun ⟨x, w, u⟩ ↦ ((x, u), w), fun ⟨⟨x, u⟩, w⟩ ↦ (x, w, u), fun ⟨_, _, _⟩ ↦ rfl,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    have hXUW : pmfShannonEntropyReal (μ.map fun z ↦ ((z.1.1, z.2.2), z.2.1)) =
        pmfShannonEntropyReal (hbPXWU pXY κ) :=
      (show (hbPXWU pXY κ).map e = μ.map (fun z ↦ ((z.1.1, z.2.2), z.2.1)) by
        rw [hbPXWU, PMF.map_comp]; rfl) ▸ entropy_map_eq_of_inj _ e.injective
    change pmfShannonEntropyReal (hbPXW pXY κ) +
        pmfShannonEntropyReal (μ.map fun z ↦ (z.2.2, z.2.1)) -
        pmfShannonEntropyReal (μ.map fun z ↦ ((z.1.1, z.2.2), z.2.1)) -
        pmfShannonEntropyReal (hbPW pXY κ) = _; rw [hUW, hXUW]; ring
  have hrate := hbChannelRateNat_eq_mutualInfoRV_add_condMutualInfoRVReal pXY κ
  rw [hbChannelRateNat_eq_hbI u₀ y₀ pXY κ, hmi] at hrate
  refine ⟨hmi ▸ ENNReal.toReal_nonneg, hcmi2 ▸ condMutualInfoRVReal_nonneg hfX.aemeasurable
    hfU.aemeasurable hfW.aemeasurable, (show hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ =
      condMutualInfoRVReal (fun z ↦ z.1.1) (fun z ↦ z.2.2) (fun z ↦ (z.1.2, z.2.1))
        μ.toMeasure by linarith) ▸ condMutualInfoRVReal_nonneg hfX.aemeasurable
    hfU.aemeasurable (measurable_fst.snd.prodMk hfW).aemeasurable⟩

/-- Nonnegativity of `hbI1`, `hbI2`, and `hbI2 - hbI3` for every finite-alphabet channel. -/
lemma hbI_nonneg (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    0 ≤ hbI1 pXY κ ∧ 0 ≤ hbI2 u₀ pXY κ ∧ 0 ≤ hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ :=
  @hb_info_nonneg_of_measurable X Y W U _ _ _ _
    ⊤ (top_measurableSingletonClass X) ⊤ (top_measurableSingletonClass Y)
    ⊤ (top_measurableSingletonClass W) ⊤ (top_measurableSingletonClass U) u₀ y₀ pXY κ

/-- For a constant Dirac channel `fun _ ↦ PMF.pure (w₀, u₀)`, `hbI1` vanishes. -/
@[simp]
lemma hbI1_pure (pXY : PMF (X × Y)) (w₀ : W) (u₀ : U) :
    hbI1 pXY (fun _ ↦ PMF.pure (w₀, u₀)) = 0 := by
  rw [hbI1_eq, hbPW_pure, pmfShannonEntropyReal_pure]
  have hXW : hbPXW pXY (fun _ ↦ PMF.pure (w₀, u₀)) = (hbPX pXY).map fun x ↦ (x, w₀) := by
    rw [hbPXW, hbJointPMF_pure, hbPX, PMF.map_comp, PMF.map_comp]; rfl
  rw [hXW, entropy_map_eq_of_inj _ fun _ _ h ↦ (Prod.mk.inj h).1]; ring

/-- For a constant Dirac channel `fun _ ↦ PMF.pure (w₁, u₁)`, `hbI2` vanishes. -/
@[simp]
lemma hbI2_pure (u₀ : U) (pXY : PMF (X × Y)) (w₁ : W) (u₁ : U) :
    hbI2 u₀ pXY (fun _ ↦ PMF.pure (w₁, u₁)) = 0 := by
  rw [hbI2_eq, hbPW_pure, hbPWU_pure, pmfShannonEntropyReal_pure, pmfShannonEntropyReal_pure]
  have hXW : hbPXW pXY (fun _ ↦ PMF.pure (w₁, u₁)) = (hbPX pXY).map fun x ↦ (x, w₁) := by
    rw [hbPXW, hbJointPMF_pure, hbPX, PMF.map_comp, PMF.map_comp]; rfl
  have hXWU : hbPXWU pXY (fun _ ↦ PMF.pure (w₁, u₁)) = (hbPX pXY).map fun x ↦ (x, w₁, u₁) := by
    rw [hbPXWU, hbJointPMF_pure, hbPX, PMF.map_comp, PMF.map_comp]; rfl
  rw [hXW, hXWU, entropy_map_eq_of_inj _ fun _ _ h ↦ (Prod.mk.inj h).1,
    entropy_map_eq_of_inj _ fun _ _ h ↦ (Prod.mk.inj h).1]; ring

/-- For a constant Dirac channel `fun _ ↦ PMF.pure (w₁, u₁)`, `hbI3` vanishes. -/
@[simp]
lemma hbI3_pure (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (w₁ : W) (u₁ : U) :
    hbI3 u₀ y₀ pXY (fun _ ↦ PMF.pure (w₁, u₁)) = 0 := by
  rw [hbI3_eq, hbPW_pure, hbPWU_pure, pmfShannonEntropyReal_pure, pmfShannonEntropyReal_pure]
  have hYW : hbPYW pXY (fun _ ↦ PMF.pure (w₁, u₁)) = (pXY.map Prod.snd).map fun y ↦ (y, w₁) := by
    rw [hbPYW, hbJointPMF_pure, PMF.map_comp, PMF.map_comp]; rfl
  have hUYW : hbPUYW pXY (fun _ ↦ PMF.pure (w₁, u₁)) =
      (pXY.map Prod.snd).map fun y ↦ (u₁, y, w₁) := by
    rw [hbPUYW, hbJointPMF_pure, PMF.map_comp, PMF.map_comp]; rfl
  rw [hYW, hUYW, entropy_map_eq_of_inj _ fun _ _ h ↦ (Prod.mk.inj h).1,
    entropy_map_eq_of_inj _ fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1]; ring

end FiniteChannels

end HBChannels

end SingleLetterChannels

/-! ### Four-layer typicality sets and tail/change-of-measure bounds -/

section TypicalityLayers

private lemma sum_toReal_mul_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    (∑ a : α, (p a).toReal * c) = c := by
  rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

private lemma sum_indicator_pi_eq_zero {n : ℕ} {α : Fin n → Type*} [∀ t, Fintype (α t)]
    (μ : ∀ t, PMF (α t)) (S : Set (∀ t, α t)) (hS : ∀ w ∈ S, ∃ t, μ t (w t) = 0) :
    ∑ w : ∀ t, α t, S.indicator (fun w ↦ (PMF.pi μ w).toReal) w = 0 :=
  Finset.sum_eq_zero fun w _ ↦ by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]; exact prod_toReal_eq_zero_of_exists_zero μ (hS w hw)
    · rw [Set.indicator_of_notMem hw]

private lemma exp_sum_log_div_pi {n : ℕ} (q₁ q₂ : Fin n → ℝ)
    (hq₁ : ∀ t, 0 < q₁ t) (hq₂ : ∀ t, 0 < q₂ t) :
    Real.exp (∑ t, Real.log (q₁ t / q₂ t)) = (∏ t, q₁ t) / (∏ t, q₂ t) := by
  rw [Real.exp_sum, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun t _ ↦ Real.exp_log (div_pos (hq₁ t) (hq₂ t))

private lemma exp_neg_mul_le_of_div {a b t : ℝ} (hb : 0 < b) (h : a / b ≤ Real.exp t) :
    Real.exp (-t) * a ≤ b := by
  have hmul : a ≤ Real.exp t * b := (div_le_iff₀ hb).mp h
  calc Real.exp (-t) * a ≤ Real.exp (-t) * (Real.exp t * b) :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = b := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

section Layers

variable {X Y W U Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]

private def hbE3 (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (x : X) (w : W) (u : U) : ℝ :=
  ∑ y : Y, (hbPYGivenX y₀ pXY x y).toReal * hbIota3 u₀ y₀ pXY κ w u y

private def hbEd2 (y₀ : Y) (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ)
    (g₂ : W → U → Y → Xhat₂) (x : X) (w : W) (u : U) : ℝ :=
  ∑ y : Y, (hbPYGivenX y₀ pXY x y).toReal * d₂ x (g₂ w u y)

private def hbF1 (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (x : X) : ℝ :=
  ∑ w : W, (hbPW_X κ x w).toReal * hbIota1 pXY κ x w

private def hbFd1 (κ : X → PMF (W × U)) (d₁ : X → Xhat₁ → ℝ) (g₁ : W → Xhat₁) (x : X) : ℝ :=
  ∑ w : W, (hbPW_X κ x w).toReal * d₁ x (g₁ w)

private def hbF2 (u₀ : U) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (x : X) (w : W) : ℝ :=
  ∑ u : U, (hbPUGivenWX u₀ κ w x u).toReal * hbIota2 u₀ pXY κ x w u

private def hbF3 (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (x : X) (w : W) : ℝ :=
  ∑ u : U, (hbPUGivenWX u₀ κ w x u).toReal * hbE3 u₀ y₀ pXY κ x w u

private def hbFd2 (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ)
    (κ : X → PMF (W × U)) (g₂ : W → U → Y → Xhat₂) (x : X) (w : W) : ℝ :=
  ∑ u : U, (hbPUGivenWX u₀ κ w x u).toReal * hbEd2 y₀ pXY d₂ g₂ x w u

private def hbG2Bar (u₀ : U) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (x : X) : ℝ :=
  ∑ w : W, (hbPW_X κ x w).toReal * hbF2 u₀ pXY κ x w

private def hbG3Bar (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (x : X) : ℝ :=
  ∑ w : W, (hbPW_X κ x w).toReal * hbF3 u₀ y₀ pXY κ x w

private def hbGd2Bar (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ)
    (κ : X → PMF (W × U)) (g₂ : W → U → Y → Xhat₂) (x : X) : ℝ :=
  ∑ w : W, (hbPW_X κ x w).toReal * hbFd2 u₀ y₀ pXY d₂ κ g₂ x w

/-- Layer-0 typical source set `G_X(n, δ)`: source words `xⁿ` whose conditional expectations of
`hbIota1`, `d₁`, `hbIota2`, `hbIota3`, and `d₂` under `W, U, Y | X` concentrate within `n * δ / 4`
around their single-letter means. -/
def hbSetGX (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ)
    (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) (n : ℕ) (δ : ℝ) : Set (Fin n → X) :=
  {x | (∀ t : Fin n, hbPX pXY (x t) ≠ 0) ∧
    |∑ t : Fin n, hbF1 pXY κ (x t) - (n : ℝ) * hbI1 pXY κ| ≤ (n : ℝ) * δ / 4 ∧
    (∑ t : Fin n, hbFd1 κ d₁ g₁ (x t)) ≤
      (n : ℝ) * (hbExpectedDistortion1 pXY κ d₁ g₁ + δ / 4) ∧
    |∑ t : Fin n, hbG2Bar u₀ pXY κ (x t) - (n : ℝ) * hbI2 u₀ pXY κ| ≤ (n : ℝ) * δ / 4 ∧
    |∑ t : Fin n, hbG3Bar u₀ y₀ pXY κ (x t) - (n : ℝ) * hbI3 u₀ y₀ pXY κ| ≤ (n : ℝ) * δ / 4 ∧
    (∑ t : Fin n, hbGd2Bar u₀ y₀ pXY d₂ κ g₂ (x t)) ≤
      (n : ℝ) * (hbExpectedDistortion2 pXY κ d₂ g₂ + δ / 4)}

/-- Layer-1 typicality set `A_1(n, δ)`: pairs `(xⁿ, wⁿ)` with `hbPXW`-positive coordinates,
log-likelihood ratio sum `∑ hbIota1` within `n * (I₁ ± δ)`, empirical `d₁` distortion within
`n * (Ed₁ + δ)`, and conditional `U, Y | X, W` averages within `n * δ / 2`. -/
def hbSetA1 (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ)
    (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) (n : ℕ) (δ : ℝ) : Set ((Fin n → X) × (Fin n → W)) :=
  {xw | (∀ t : Fin n, hbPXW pXY κ (xw.1 t, xw.2 t) ≠ 0) ∧
    (n : ℝ) * (hbI1 pXY κ - δ) < ∑ t : Fin n, hbIota1 pXY κ (xw.1 t) (xw.2 t) ∧
    (∑ t : Fin n, hbIota1 pXY κ (xw.1 t) (xw.2 t)) ≤ (n : ℝ) * (hbI1 pXY κ + δ) ∧
    (∑ t : Fin n, d₁ (xw.1 t) (g₁ (xw.2 t))) ≤
      (n : ℝ) * (hbExpectedDistortion1 pXY κ d₁ g₁ + δ) ∧
    |∑ t : Fin n, hbF2 u₀ pXY κ (xw.1 t) (xw.2 t) - (n : ℝ) * hbI2 u₀ pXY κ| ≤
      (n : ℝ) * δ / 2 ∧
    |∑ t : Fin n, hbF3 u₀ y₀ pXY κ (xw.1 t) (xw.2 t) - (n : ℝ) * hbI3 u₀ y₀ pXY κ| ≤
      (n : ℝ) * δ / 2 ∧
    (∑ t : Fin n, hbFd2 u₀ y₀ pXY d₂ κ g₂ (xw.1 t) (xw.2 t)) ≤
      (n : ℝ) * (hbExpectedDistortion2 pXY κ d₂ g₂ + δ / 2)}

/-- Layer-2 typicality set `A_{12}(n, δ)`: triples `(xⁿ, wⁿ, uⁿ)` extending `hbSetA1` with
`hbPXWU`-positive coordinates, `∑ hbIota2` within `n * (I₂ ± δ)`, conditional `hbIota3` expectation
exceeding `n * (I₃ - 2 * δ)`, and conditional `d₂` expectation at most `n * (Ed₂ + 2 * δ)`. -/
def hbSetA12 (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ)
    (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) (n : ℕ) (δ : ℝ) :
    Set ((Fin n → X) × (Fin n → W) × (Fin n → U)) :=
  {xwu | (xwu.1, xwu.2.1) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ ∧
    (∀ t : Fin n, hbPXWU pXY κ (xwu.1 t, xwu.2.1 t, xwu.2.2 t) ≠ 0) ∧
    (n : ℝ) * (hbI2 u₀ pXY κ - δ) <
      ∑ t : Fin n, hbIota2 u₀ pXY κ (xwu.1 t) (xwu.2.1 t) (xwu.2.2 t) ∧
    (∑ t : Fin n, hbIota2 u₀ pXY κ (xwu.1 t) (xwu.2.1 t) (xwu.2.2 t)) ≤
      (n : ℝ) * (hbI2 u₀ pXY κ + δ) ∧
    (n : ℝ) * (hbI3 u₀ y₀ pXY κ - 2 * δ) <
      ∑ t : Fin n, hbE3 u₀ y₀ pXY κ (xwu.1 t) (xwu.2.1 t) (xwu.2.2 t) ∧
    (∑ t : Fin n, hbEd2 y₀ pXY d₂ g₂ (xwu.1 t) (xwu.2.1 t) (xwu.2.2 t)) ≤
      (n : ℝ) * (hbExpectedDistortion2 pXY κ d₂ g₂ + 2 * δ)}

/-- Layer-3 decoder typicality set `B_2(n, δ)`: triples `(wⁿ, uⁿ, yⁿ)` with `hbPUYW`-positive
coordinates satisfying the likelihood-ratio test
`exp (n * (I₃ - 3 * δ)) * ∏ p(u_t | w_t) p(y_t | w_t) < ∏ p(u_t, y_t | w_t)`. -/
def hbSetB2 (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (n : ℕ) (δ : ℝ) : Set ((Fin n → W) × (Fin n → U) × (Fin n → Y)) :=
  {wuy | (∀ t : Fin n, hbPUYW pXY κ (wuy.2.1 t, wuy.2.2 t, wuy.1 t) ≠ 0) ∧
    Real.exp ((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ)) *
        ∏ t : Fin n, ((hbPUGivenW u₀ pXY κ (wuy.1 t) (wuy.2.1 t)).toReal *
          (hbPY_W y₀ pXY κ (wuy.1 t) (wuy.2.2 t)).toReal) <
      ∏ t : Fin n, (hbPUY_W u₀ y₀ pXY κ (wuy.1 t) (wuy.2.1 t, wuy.2.2 t)).toReal}

/-- At blocklength `n = 0`, every empty word belongs to `hbSetGX`. -/
@[simp]
lemma mem_hbSetGX_zero (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ)
    (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) (δ : ℝ) (x : Fin 0 → X) :
    x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ 0 δ :=
  ⟨fun t ↦ Fin.elim0 t, by simp, by simp, by simp, by simp, by simp⟩

/-- At blocklength `n = 0`, `hbSetA1` is empty. -/
@[simp]
lemma notMem_hbSetA1_zero (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ)
    (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) (δ : ℝ) (x : Fin 0 → X) (w : Fin 0 → W) :
    (x, w) ∉ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ 0 δ := fun h ↦ by
  simpa using h.2.1

/-- At blocklength `n = 0`, `hbSetA12` is empty. -/
@[simp]
lemma notMem_hbSetA12_zero (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ)
    (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) (δ : ℝ) (x : Fin 0 → X) (w : Fin 0 → W) (u : Fin 0 → U) :
    (x, w, u) ∉ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ 0 δ := fun h ↦
  notMem_hbSetA1_zero u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ x w h.1

/-- At blocklength `n = 0`, `hbSetB2` is empty. -/
@[simp]
lemma notMem_hbSetB2_zero (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (δ : ℝ) (w : Fin 0 → W) (u : Fin 0 → U) (y : Fin 0 → Y) :
    (w, u, y) ∉ hbSetB2 u₀ y₀ pXY κ 0 δ := fun h ↦ by
  simpa using h.2

/-- Projection from `hbSetA12` to `hbSetA1`. -/
lemma hbSetA12_mem_hbSetA1 {u₀ : U} {y₀ : Y} {pXY : PMF (X × Y)}
    {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {κ : X → PMF (W × U)} {g₁ : W → Xhat₁}
    {g₂ : W → U → Y → Xhat₂} {n : ℕ} {δ : ℝ} {x : Fin n → X} {w : Fin n → W} {u : Fin n → U}
    (hxwu : (x, w, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ) :
    (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ :=
  hxwu.1

/-- Any pair `(x, w) ∈ hbSetA1` satisfies the per-symbol uninformed distortion bound `Ed₁ + δ`. -/
lemma hbSetA1_block_distortion1_le {u₀ : U} {y₀ : Y} {pXY : PMF (X × Y)}
    {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {κ : X → PMF (W × U)} {g₁ : W → Xhat₁}
    {g₂ : W → U → Y → Xhat₂} {n : ℕ} (hn : 0 < n) {δ : ℝ} {x : Fin n → X} {w : Fin n → W}
    (hxw : (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (x t) (g₁ (w t)) ≤
      hbExpectedDistortion1 pXY κ d₁ g₁ + δ := by
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]; exact hxw.2.2.2.1.trans_eq (by ring)

/-- For any `(x, w, u) ∈ hbSetA12`, the conditional expectation over `Yⁿ` given `xⁿ` of the
per-symbol informed distortion `d₂(x_t, g₂(w_t, u_t, y_t))` is at most `Ed₂ + 2 * δ`. -/
lemma hbSetA12_expected_block_distortion2_le {u₀ : U} {y₀ : Y} {pXY : PMF (X × Y)}
    {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {κ : X → PMF (W × U)} {g₁ : W → Xhat₁}
    {g₂ : W → U → Y → Xhat₂} {n : ℕ} (hn : 0 < n) {δ : ℝ}
    {x : Fin n → X} {w : Fin n → W} {u : Fin n → U}
    (hxwu : (x, w, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ) :
    ∑ y : Fin n → Y, (PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t)) y).toReal *
      ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (w t) (u t) (y t))) ≤
        hbExpectedDistortion2 pXY κ d₂ g₂ + 2 * δ := by
  simp_rw [fun y ↦ show (PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t)) y).toReal *
      ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (w t) (u t) (y t))) =
      (n : ℝ)⁻¹ * ∑ t : Fin n, (PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t)) y).toReal *
        d₂ (x t) (g₂ (w t) (u t) (y t)) by rw [mul_left_comm, Finset.mul_sum]]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [fun t ↦ sum_pi_eval_mul (fun s : Fin n ↦ hbPYGivenX y₀ pXY (x s)) t
    (fun yt ↦ d₂ (x t) (g₂ (w t) (u t) yt))]
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
  exact hxwu.2.2.2.2.2.trans_eq (by ring)

/-- Chebyshev `O(1 / n)` tail bound on the probability that `Xⁿ ∉ hbSetGX`. -/
lemma exists_hbSetGX_compl_prob_le (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y))
    (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {n : ℕ}, 0 < n →
      ∑ x : Fin n → X, (hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ)ᶜ.indicator
        (fun x ↦ (PMF.pi (fun _ : Fin n ↦ hbPX pXY) x).toReal) x ≤ C₀ / (n : ℝ) := by
  let px : Unit → PMF X := fun _ ↦ hbPX pXY
  obtain ⟨K₁, _, hS₁⟩ := cheb_abs_ex px (fun _ ↦ hbF1 pXY κ) (hbI1 pXY κ) 0 (δ / 4) (by linarith)
  obtain ⟨Kd₁, _, hS₂⟩ := cheb_upper_ex px (fun _ ↦ hbFd1 κ d₁ g₁)
    (hbExpectedDistortion1 pXY κ d₁ g₁) 0 (δ / 4) (by linarith)
  obtain ⟨K₂, _, hS₃⟩ := cheb_abs_ex px (fun _ ↦ hbG2Bar u₀ pXY κ)
    (hbI2 u₀ pXY κ) 0 (δ / 4) (by linarith)
  obtain ⟨K₃, _, hS₄⟩ := cheb_abs_ex px (fun _ ↦ hbG3Bar u₀ y₀ pXY κ)
    (hbI3 u₀ y₀ pXY κ) 0 (δ / 4) (by linarith)
  obtain ⟨Kd₂, _, hS₅⟩ := cheb_upper_ex px (fun _ ↦ hbGd2Bar u₀ y₀ pXY d₂ κ g₂)
    (hbExpectedDistortion2 pXY κ d₂ g₂) 0 (δ / 4) (by linarith)
  refine ⟨K₁ + Kd₁ + K₂ + K₃ + Kd₂, by positivity, fun {n} hn ↦ ?_⟩
  let μ : Fin n → PMF X := fun _ ↦ hbPX pXY
  let p_n : (Fin n → X) → ℝ := fun x ↦ (PMF.pi μ x).toReal
  let S : Fin 6 → Set (Fin n → X) := fun i ↦ match i with
    | 0 => {x | ¬ ∀ t, hbPX pXY (x t) ≠ 0}
    | 1 => {x | (n : ℝ) * (δ / 4) ≤ |∑ t, hbF1 pXY κ (x t) - (n : ℝ) * hbI1 pXY κ|}
    | 2 => {x | (n : ℝ) * (hbExpectedDistortion1 pXY κ d₁ g₁ + δ / 4) < ∑ t, hbFd1 κ d₁ g₁ (x t)}
    | 3 => {x | (n : ℝ) * (δ / 4) ≤ |∑ t, hbG2Bar u₀ pXY κ (x t) - (n : ℝ) * hbI2 u₀ pXY κ|}
    | 4 => {x | (n : ℝ) * (δ / 4) ≤ |∑ t, hbG3Bar u₀ y₀ pXY κ (x t) - (n : ℝ) * hbI3 u₀ y₀ pXY κ|}
    | 5 => {x | (n : ℝ) * (hbExpectedDistortion2 pXY κ d₂ g₂ + δ / 4) <
        ∑ t, hbGd2Bar u₀ y₀ pXY d₂ κ g₂ (x t)}
  have hS₀ : ∑ x, (S 0).indicator p_n x = 0 :=
    sum_indicator_pi_eq_zero μ (S 0) fun x hx ↦ by simpa [S] using hx
  have hsum := sum_indicator_le_sum_of_mem p_n (fun _ ↦ ENNReal.toReal_nonneg)
    (hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ)ᶜ S fun x hx ↦ by
      by_contra hnot; push Not at hnot; apply hx
      exact ⟨by simpa [S] using hnot 0,
        (not_le.mp (show ¬ _ ≤ _ from hnot 1)).le.trans_eq (by ring),
        le_of_not_gt (show ¬ _ < _ from hnot 2),
        (not_le.mp (show ¬ _ ≤ _ from hnot 3)).le.trans_eq (by ring),
        (not_le.mp (show ¬ _ ≤ _ from hnot 4)).le.trans_eq (by ring),
        le_of_not_gt (show ¬ _ < _ from hnot 5)⟩
  have htw (φ : X → W → U → Y → ℝ) := (sum_hbJointPMF_eq_tower y₀ u₀ pXY κ φ).symm
  have h1 : (∑ x, (hbPX pXY x).toReal * hbF1 pXY κ x) = hbI1 pXY κ := by
    have h := htw fun x w _ _ ↦ hbIota1 pXY κ x w; simp_rw [sum_toReal_mul_const] at h; exact h
  have h2 : (∑ x, (hbPX pXY x).toReal * hbFd1 κ d₁ g₁ x) = hbExpectedDistortion1 pXY κ d₁ g₁ := by
    have h := htw fun x w _ _ ↦ d₁ x (g₁ w); simp_rw [sum_toReal_mul_const] at h
    rw [hbExpectedDistortion1_def]; exact h
  have h3 : (∑ x, (hbPX pXY x).toReal * hbG2Bar u₀ pXY κ x) = hbI2 u₀ pXY κ := by
    have h := htw fun x w u _ ↦ hbIota2 u₀ pXY κ x w u; simp_rw [sum_toReal_mul_const] at h; exact h
  have h4 : (∑ x, (hbPX pXY x).toReal * hbG3Bar u₀ y₀ pXY κ x) = hbI3 u₀ y₀ pXY κ :=
    htw fun _ w u y ↦ hbIota3 u₀ y₀ pXY κ w u y
  have h5 : (∑ x, (hbPX pXY x).toReal * hbGd2Bar u₀ y₀ pXY d₂ κ g₂ x) =
      hbExpectedDistortion2 pXY κ d₂ g₂ := by
    rw [hbExpectedDistortion2_def]; exact htw fun x w u y ↦ d₂ x (g₂ w u y)
  have b1 := hS₁ hn (fun _ ↦ ()) (by dsimp only [px]; simp [h1])
  have b2 := hS₂ hn (fun _ ↦ ()) (by dsimp only [px]; simp [h2])
  have b3 := hS₃ hn (fun _ ↦ ()) (by dsimp only [px]; simp [h3])
  have b4 := hS₄ hn (fun _ ↦ ()) (by dsimp only [px]; simp [h4])
  have b5 := hS₅ hn (fun _ ↦ ()) (by dsimp only [px]; simp [h5])
  rw [Fin.sum_univ_six] at hsum; simp only [add_div]; linarith

private lemma hbSetA1_pw_lower {u₀ : U} {y₀ : Y} {pXY : PMF (X × Y)}
    {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {κ : X → PMF (W × U)} {g₁ : W → Xhat₁}
    {g₂ : W → U → Y → Xhat₂} {n : ℕ} {δ : ℝ} {x : Fin n → X} {w : Fin n → W}
    (hxw : (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ) :
    Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ))) *
        (PMF.pi (fun t : Fin n ↦ hbPW_X κ (x t)) w).toReal ≤
      (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal := by
  have hp1 : ∀ t, 0 < (hbPW_X κ (x t) (w t)).toReal := fun t ↦
    ENNReal.toReal_pos (fun h0 ↦ hxw.1 t (by rw [hbPXW_apply, h0, mul_zero]))
      ((hbPW_X κ (x t)).apply_ne_top _)
  have hp2 : ∀ t, 0 < (hbPW pXY κ (w t)).toReal := fun t ↦ ENNReal.toReal_pos (fun h0 ↦ by
    have hmap : hbPW pXY κ = (hbPXW pXY κ).map Prod.snd := by rw [hbPXW, PMF.map_comp]; rfl
    have hw_le : hbPXW pXY κ (x t, w t) ≤ hbPW pXY κ (w t) := by
      rw [hmap, (hbPXW pXY κ).map_snd_apply_fintype (w t)]
      exact ennreal_le_sum (fun x' ↦ hbPXW pXY κ (x', w t)) (x t)
    exact hxw.1 t (le_antisymm (hw_le.trans h0.le) (by positivity))) ((hbPW pXY κ).apply_ne_top _)
  have hpw_pos : 0 < (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun t _ ↦ hp2 t
  have hratio : Real.exp (∑ t : Fin n, hbIota1 pXY κ (x t) (w t)) =
      (PMF.pi (fun t : Fin n ↦ hbPW_X κ (x t)) w).toReal /
        (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal := by
    simp only [hbIota1, PMF.pi_apply, ENNReal.toReal_prod]; exact exp_sum_log_div_pi _ _ hp1 hp2
  exact exp_neg_mul_le_of_div hpw_pos (hratio ▸ Real.exp_le_exp.mpr hxw.2.2.1)

/-- Combined first-layer covering probability lower bound under `PMF.pi (fun _ ↦ hbPW pXY κ)`:
for every `xⁿ ∈ hbSetGX`, a random `Wⁿ ~ hbPW^n` hits `hbSetA1(xⁿ)` with probability at least
`(1 - C₁ / n) * exp (-n * (I₁ + δ))`. -/
lemma exists_hbSetA1_covering_prob_ge (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y))
    (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {n : ℕ}, 0 < n → ∀ x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ,
      (1 - C₁ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ))) ≤
        ∑ w : Fin n → W, {w | (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}.indicator
          (fun w ↦ (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal) w := by
  obtain ⟨K₁, _, hS₁⟩ := cheb_abs_ex (hbPW_X κ) (hbIota1 pXY κ) (hbI1 pXY κ) (δ / 4) δ (by linarith)
  obtain ⟨Kd₁, _, hS₂⟩ := cheb_upper_ex (hbPW_X κ) (fun x w ↦ d₁ x (g₁ w))
    (hbExpectedDistortion1 pXY κ d₁ g₁) (δ / 4) δ (by linarith)
  obtain ⟨K₂, _, hS₃⟩ :=
    cheb_abs_ex (hbPW_X κ) (hbF2 u₀ pXY κ) (hbI2 u₀ pXY κ) (δ / 4) (δ / 2) (by linarith)
  obtain ⟨K₃, _, hS₄⟩ :=
    cheb_abs_ex (hbPW_X κ) (hbF3 u₀ y₀ pXY κ) (hbI3 u₀ y₀ pXY κ) (δ / 4) (δ / 2) (by linarith)
  obtain ⟨Kd₂, _, hS₅⟩ := cheb_upper_ex (hbPW_X κ) (hbFd2 u₀ y₀ pXY d₂ κ g₂)
    (hbExpectedDistortion2 pXY κ d₂ g₂) (δ / 4) (δ / 2) (by linarith)
  refine ⟨K₁ + Kd₁ + K₂ + K₃ + Kd₂, by positivity, fun {n} hn x hx ↦ ?_⟩
  rcases hx with ⟨hx_supp, hx₁, hxd₁, hx₂, hx₃, hxd₂⟩
  let μ : Fin n → PMF W := fun t ↦ hbPW_X κ (x t)
  let p_n : (Fin n → W) → ℝ := fun w ↦ (PMF.pi μ w).toReal
  let A : Set (Fin n → W) := {w | (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}
  let S : Fin 6 → Set (Fin n → W) := fun i ↦ match i with
    | 0 => {w | ¬ ∀ t, hbPXW pXY κ (x t, w t) ≠ 0}
    | 1 => {w | (n : ℝ) * δ ≤ |∑ t, hbIota1 pXY κ (x t) (w t) - (n : ℝ) * hbI1 pXY κ|}
    | 2 => {w | (n : ℝ) * (hbExpectedDistortion1 pXY κ d₁ g₁ + δ) < ∑ t, d₁ (x t) (g₁ (w t))}
    | 3 => {w | (n : ℝ) * (δ / 2) ≤ |∑ t, hbF2 u₀ pXY κ (x t) (w t) - (n : ℝ) * hbI2 u₀ pXY κ|}
    | 4 => {w | (n : ℝ) * (δ / 2) ≤
        |∑ t, hbF3 u₀ y₀ pXY κ (x t) (w t) - (n : ℝ) * hbI3 u₀ y₀ pXY κ|}
    | 5 => {w | (n : ℝ) * (hbExpectedDistortion2 pXY κ d₂ g₂ + δ / 2) <
        ∑ t, hbFd2 u₀ y₀ pXY d₂ κ g₂ (x t) (w t)}
  have hS₀ : ∑ w, (S 0).indicator p_n w = 0 := sum_indicator_pi_eq_zero μ (S 0) fun w hw ↦ by
    obtain ⟨t, ht⟩ : ∃ t, hbPXW pXY κ (x t, w t) = 0 := by simpa [S] using hw
    rw [hbPXW_apply] at ht; exact ⟨t, (mul_eq_zero.mp ht).resolve_left (hx_supp t)⟩
  have hsum := sum_indicator_le_sum_of_mem p_n (fun _ ↦ ENNReal.toReal_nonneg) Aᶜ S fun w hw ↦ by
    by_contra hnot; push Not at hnot; apply hw
    have h1 := hnot 1; simp only [S, mem_ofPred_eq] at h1
    rcases abs_lt.mp (not_le.mp h1) with ⟨h1l, h1r⟩
    exact ⟨by simpa [S] using hnot 0, by linarith, by linarith,
      le_of_not_gt (show ¬ _ < _ from hnot 2),
      (not_le.mp (show ¬ _ ≤ _ from hnot 3)).le.trans_eq (by ring),
      (not_le.mp (show ¬ _ ≤ _ from hnot 4)).le.trans_eq (by ring),
      le_of_not_gt (show ¬ _ < _ from hnot 5)⟩
  have b1 := hS₁ hn x (by simpa [hbF1, div_eq_mul_inv, mul_assoc] using hx₁)
  have b2 := hS₂ hn x (by simpa [hbFd1, mul_add] using hxd₁)
  have b3 := hS₃ hn x (by simpa [hbG2Bar, div_eq_mul_inv, mul_assoc] using hx₂)
  have b4 := hS₄ hn x (by simpa [hbG3Bar, div_eq_mul_inv, mul_assoc] using hx₃)
  have b5 := hS₅ hn x (by simpa [hbGd2Bar, mul_add] using hxd₂)
  rw [Fin.sum_univ_six] at hsum
  have hmem : 1 - (K₁ + Kd₁ + K₂ + K₃ + Kd₂) / (n : ℝ) ≤ ∑ w : Fin n → W, A.indicator p_n w := by
    rw [sum_indicator_compl_sub p_n A, (PMF.pi μ).sum_toReal_eq_one]; simp only [add_div]; linarith
  refine (mul_le_mul_of_nonneg_right hmem (Real.exp_pos _).le).trans ?_
  change _ ≤ ∑ w : Fin n → W, A.indicator
    (fun w ↦ (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal) w
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hw : w ∈ A
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, mul_comm]; exact hbSetA1_pw_lower hw
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul]

private lemma hbSetA12_qu_lower {u₀ : U} {y₀ : Y} {pXY : PMF (X × Y)}
    {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {κ : X → PMF (W × U)} {g₁ : W → Xhat₁}
    {g₂ : W → U → Y → Xhat₂} {n : ℕ} {δ : ℝ} {x : Fin n → X} {w : Fin n → W} {u : Fin n → U}
    (hxwu : (x, w, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ) :
    Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ))) *
        (PMF.pi (fun t : Fin n ↦ hbPUGivenWX u₀ κ (w t) (x t)) u).toReal ≤
      (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (w t)) u).toReal := by
  have hpos_t : ∀ t : Fin n, 0 < (hbPUGivenW u₀ pXY κ (w t) (u t)).toReal ∧
      0 < (hbPUGivenWX u₀ κ (w t) (x t) (u t)).toReal := fun t ↦ by
    have hwu_le : hbPXWU pXY κ (x t, w t, u t) ≤ hbPWU pXY κ (w t, u t) := by
      have hmap : hbPWU pXY κ = (hbPXWU pXY κ).map Prod.snd := by rw [hbPXWU, PMF.map_comp]; rfl
      rw [hmap, (hbPXWU pXY κ).map_snd_apply_fintype (w t, u t)]
      exact ennreal_le_sum (fun x' ↦ hbPXWU pXY κ (x', w t, u t)) (x t)
    have hwu0 : hbPWU pXY κ (w t, u t) ≠ 0 :=
      fun h0 ↦ hxwu.2.1 t (le_antisymm (hwu_le.trans h0.le) (by positivity))
    exact ⟨ENNReal.toReal_pos (fun h0 ↦ hwu0 (by rw [← hbPW_mul_hbPUGivenW, h0, mul_zero]))
        ((hbPUGivenW u₀ pXY κ (w t)).apply_ne_top _),
      ENNReal.toReal_pos (fun h0 ↦ hxwu.2.1 t (by
        rw [hbPXWU_apply, ← hbPW_X_mul_hbPUGivenWX u₀ κ (x t) (w t) (u t), h0, mul_zero, mul_zero]))
        ((hbPUGivenWX u₀ κ (w t) (x t)).apply_ne_top _)⟩
  have hqu_pos : 0 < (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (w t)) u).toReal := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun t _ ↦ (hpos_t t).1
  have hratio : Real.exp (∑ t : Fin n, hbIota2 u₀ pXY κ (x t) (w t) (u t)) =
      (PMF.pi (fun t : Fin n ↦ hbPUGivenWX u₀ κ (w t) (x t)) u).toReal /
        (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (w t)) u).toReal := by
    simp only [hbIota2, PMF.pi_apply, ENNReal.toReal_prod]
    exact exp_sum_log_div_pi _ _ (fun t ↦ (hpos_t t).2) (fun t ↦ (hpos_t t).1)
  exact exp_neg_mul_le_of_div hqu_pos (hratio ▸ Real.exp_le_exp.mpr hxwu.2.2.2.1)

/-- Combined second-layer covering probability lower bound under `PMF.pi (hbPUGivenW u₀ pXY κ ∘ w)`:
for every `(xⁿ, wⁿ) ∈ hbSetA1`, a random `Uⁿ ~ ∏ hbPUGivenW(· | w_t)` hits `hbSetA12(xⁿ, wⁿ)` with
probability at least `(1 - C₂ / n) * exp (-n * (I₂ + δ))`. -/
lemma exists_hbSetA12_covering_prob_ge (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y))
    (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {n : ℕ}, 0 < n →
      ∀ x w, (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ →
      (1 - C₂ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ))) ≤
        ∑ u : Fin n → U, {u | (x, w, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}.indicator
          (fun u ↦ (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (w t)) u).toReal) u := by
  let q : X × W → PMF U := fun p ↦ hbPUGivenWX u₀ κ p.2 p.1
  obtain ⟨K₂, hK₂, hS₁⟩ := cheb_abs_ex q (fun p ↦ hbIota2 u₀ pXY κ p.1 p.2)
    (hbI2 u₀ pXY κ) (δ / 2) δ (by linarith)
  obtain ⟨K₃, hK₃, hS₂⟩ := cheb_lower_ex q (fun p ↦ hbE3 u₀ y₀ pXY κ p.1 p.2)
    (hbI3 u₀ y₀ pXY κ) (δ / 2) (2 * δ) (by linarith)
  obtain ⟨Kd₂, hKd₂, hS₃⟩ := cheb_upper_ex q (fun p ↦ hbEd2 y₀ pXY d₂ g₂ p.1 p.2)
    (hbExpectedDistortion2 pXY κ d₂ g₂) (δ / 2) (2 * δ) (by linarith)
  refine ⟨K₂ + K₃ + Kd₂, by positivity, fun {n} hn x w hxw ↦ ?_⟩
  have hxw_copy := hxw; rcases hxw with ⟨hxw_supp, _, _, _, hxw₂, hxw₃, hxwd₂⟩
  dsimp only at hxw_supp hxw₂ hxw₃ hxwd₂
  let μ : Fin n → PMF U := fun t ↦ hbPUGivenWX u₀ κ (w t) (x t)
  let p_n : (Fin n → U) → ℝ := fun u ↦ (PMF.pi μ u).toReal
  let A : Set (Fin n → U) := {u | (x, w, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}
  let S : Fin 4 → Set (Fin n → U) := fun i ↦ match i with
    | 0 => {u | ¬ ∀ t, hbPXWU pXY κ (x t, w t, u t) ≠ 0}
    | 1 => {u | (n : ℝ) * δ ≤ |∑ t, hbIota2 u₀ pXY κ (x t) (w t) (u t) - (n : ℝ) * hbI2 u₀ pXY κ|}
    | 2 => {u | ∑ t, hbE3 u₀ y₀ pXY κ (x t) (w t) (u t) ≤ (n : ℝ) * (hbI3 u₀ y₀ pXY κ - 2 * δ)}
    | 3 => {u | (n : ℝ) * (hbExpectedDistortion2 pXY κ d₂ g₂ + 2 * δ) <
        ∑ t, hbEd2 y₀ pXY d₂ g₂ (x t) (w t) (u t)}
  have hS₀ : ∑ u, (S 0).indicator p_n u = 0 := sum_indicator_pi_eq_zero μ (S 0) fun u hu ↦ by
    obtain ⟨t, ht⟩ : ∃ t, hbPXWU pXY κ (x t, w t, u t) = 0 := by simpa [S] using hu
    have heq : hbPXW pXY κ (x t, w t) * hbPUGivenWX u₀ κ (w t) (x t) (u t) = 0 := by
      rw [hbPXW_apply, mul_assoc, hbPW_X_mul_hbPUGivenWX, ← hbPXWU_apply, ht]
    exact ⟨t, (mul_eq_zero.mp heq).resolve_left (hxw_supp t)⟩
  have hsum := sum_indicator_le_sum_of_mem p_n (fun _ ↦ ENNReal.toReal_nonneg) Aᶜ S fun u hu ↦ by
    by_contra hnot; push Not at hnot; apply hu
    have h1 := hnot 1; simp only [S, mem_ofPred_eq] at h1
    rcases abs_lt.mp (not_le.mp h1) with ⟨h1l, h1r⟩
    exact ⟨hxw_copy, by simpa [S] using hnot 0, by linarith, by linarith,
      lt_of_not_ge (show ¬ _ ≤ _ from hnot 2), le_of_not_gt (show ¬ _ < _ from hnot 3)⟩
  have b1 := hS₁ hn (fun t ↦ (x t, w t))
    (by simpa [q, hbF2, div_eq_mul_inv, mul_assoc] using hxw₂)
  have b2 := hS₂ hn (fun t ↦ (x t, w t))
    (by simpa [q, hbF3] using show (n : ℝ) * (hbI3 u₀ y₀ pXY κ - δ / 2) ≤
      ∑ t, hbF3 u₀ y₀ pXY κ (x t) (w t) by linarith [(abs_le.mp hxw₃).1])
  have b3 := hS₃ hn (fun t ↦ (x t, w t))
    (by simpa [q, hbFd2, mul_add, div_eq_mul_inv, mul_assoc] using hxwd₂)
  rw [Fin.sum_univ_four] at hsum
  have hmem : 1 - (K₂ + K₃ + Kd₂) / (n : ℝ) ≤ ∑ u : Fin n → U, A.indicator p_n u := by
    rw [sum_indicator_compl_sub p_n A, (PMF.pi μ).sum_toReal_eq_one]; simp only [add_div]; linarith
  refine (mul_le_mul_of_nonneg_right hmem (Real.exp_pos _).le).trans ?_
  change _ ≤ ∑ u : Fin n → U, A.indicator
    (fun u ↦ (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (w t)) u).toReal) u
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hu : u ∈ A
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_comm]; exact hbSetA12_qu_lower hu
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_mul]

/-- Markov-lemma `O(1 / n)` tail bound on `Yⁿ ∉ hbSetB2(wⁿ, uⁿ)` given `(xⁿ, wⁿ, uⁿ) ∈ hbSetA12`.
-/
lemma exists_hbSetB2_compl_prob_le (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y))
    (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U)) (g₁ : W → Xhat₁)
    (g₂ : W → U → Y → Xhat₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {n : ℕ}, 0 < n → ∀ x w u,
      (x, w, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ →
      ∑ y : Fin n → Y, {y | (w, u, y) ∉ hbSetB2 u₀ y₀ pXY κ n δ}.indicator
        (fun y ↦ (PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t)) y).toReal) y ≤ C₃ / (n : ℝ) := by
  obtain ⟨K₃, hK₃, hS_tail⟩ := cheb_lower_ex (fun p : X × W × U ↦ hbPYGivenX y₀ pXY p.1)
    (fun p y ↦ hbIota3 u₀ y₀ pXY κ p.2.1 p.2.2 y) (hbI3 u₀ y₀ pXY κ) (2 * δ) (3 * δ) (by linarith)
  refine ⟨K₃, hK₃, fun {n} hn x w u hxwu ↦ ?_⟩
  let μ : Fin n → PMF Y := fun t ↦ hbPYGivenX y₀ pXY (x t)
  let p_n : (Fin n → Y) → ℝ := fun y ↦ (PMF.pi μ y).toReal
  let S : Fin 2 → Set (Fin n → Y) := fun i ↦ match i with
    | 0 => {y | p_n y = 0}
    | 1 => {y | ∑ t, hbIota3 u₀ y₀ pXY κ (w t) (u t) (y t) ≤ (n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ)}
  have hS_zero : ∑ y, (S 0).indicator p_n y = 0 := Finset.sum_eq_zero fun y _ ↦
    if hy : y ∈ S 0 then (Set.indicator_of_mem hy p_n).trans hy else Set.indicator_of_notMem hy p_n
  have b_tail : ∑ y, (S 1).indicator p_n y ≤ K₃ / (n : ℝ) :=
    hS_tail hn (fun t ↦ (x t, w t, u t)) (by simpa [hbE3, mul_sub] using hxwu.2.2.2.2.1.le)
  have hsum := sum_indicator_le_sum_of_mem p_n (fun _ ↦ ENNReal.toReal_nonneg)
    {y | (w, u, y) ∉ hbSetB2 u₀ y₀ pXY κ n δ} S fun y hy ↦ by
      by_cases hp0 : p_n y = 0; · exact ⟨0, hp0⟩
      · refine ⟨1, ?_⟩; dsimp only [S]
        have hp_pos : 0 < p_n y := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
        have hne_all : ∀ t : Fin n, hbPUYW pXY κ (u t, y t, w t) ≠ 0 := fun t ↦ by
          have ht := hxwu.2.1 t; dsimp only at ht; rw [hbPXWU_apply] at ht
          have hxy : pXY (x t, y t) ≠ 0 := (hbPX_mul_hbPYGivenX y₀ pXY (x t) (y t)) ▸
            mul_ne_zero (mul_ne_zero_iff.mp ht).1 (pos_of_pi_toReal_pos μ hp_pos t).1
          exact @ne_zero_map_of_ne_zero _ _ (hbJointPMF pXY κ) (fun q ↦ (q.2.2, q.1.2, q.2.1))
            ((x t, y t), (w t, u t))
            (by rw [hbJointPMF_apply]; exact mul_ne_zero hxy (mul_ne_zero_iff.mp ht).2)
        have hpos := fun t ↦ hbPUY_W_eq_mul_of_ne_zero u₀ y₀ pXY κ (hne_all t)
        have hfail : ∏ t : Fin n, (hbPUY_W u₀ y₀ pXY κ (w t) (u t, y t)).toReal ≤
            Real.exp ((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ)) * ∏ t : Fin n,
              ((hbPUGivenW u₀ pXY κ (w t) (u t)).toReal *
                (hbPY_W y₀ pXY κ (w t) (y t)).toReal) := by
          by_contra hlt; exact hy ⟨hne_all, lt_of_not_ge hlt⟩
        have hexp_eq : Real.exp (∑ t : Fin n, hbIota3 u₀ y₀ pXY κ (w t) (u t) (y t)) =
            (∏ t : Fin n, (hbPUY_W u₀ y₀ pXY κ (w t) (u t, y t)).toReal) / ∏ t : Fin n,
              ((hbPUGivenW u₀ pXY κ (w t) (u t)).toReal * (hbPY_W y₀ pXY κ (w t) (y t)).toReal) :=
          exp_sum_log_div_pi _ _ (fun t ↦ (hpos t).2.2.2) fun t ↦
            mul_pos (hpos t).2.2.1 (hpos t).1
        exact Real.exp_le_exp.mp (hexp_eq ▸ (div_le_iff₀
          (Finset.prod_pos fun t _ ↦ mul_pos (hpos t).2.2.1 (hpos t).1)).mpr hfail)
  rw [Fin.sum_univ_two] at hsum; linarith

/-- Exponential false-alarm bound: for any fixed `(wⁿ, yⁿ)`, an independent
`Uⁿ ~ ∏ hbPUGivenW(·|w_t)` falls in `hbSetB2(wⁿ, ·, yⁿ)` with probability at most
`exp (-n * (I₃ - 3 * δ))`. -/
lemma hbSetB2_false_alarm_le (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y))
    (κ : X → PMF (W × U)) (n : ℕ) (δ : ℝ) (w : Fin n → W) (y : Fin n → Y) :
    (∑ u : Fin n → U,
        {u | (w, u, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ}.indicator
          (fun u ↦ (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (w t)) u).toReal) u) ≤
      Real.exp (-((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ))) := by
  have hpt : ∀ u : Fin n → U,
      {u | (w, u, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ}.indicator
          (fun u ↦ (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (w t)) u).toReal) u ≤
        Real.exp (-((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ))) *
          (PMF.pi (fun t : Fin n ↦ hbPUGivenWY u₀ pXY κ (w t) (y t)) u).toReal := fun u ↦ by
    by_cases hu : (w, u, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
    · simp only [Set.indicator, mem_ofPred_eq, hu, ↓reduceIte]; rcases hu with ⟨hne, hlt⟩
      have hs := fun t ↦ hbPUY_W_eq_mul_of_ne_zero u₀ y₀ pXY κ (hne t)
      have hpy : 0 < ∏ t : Fin n, (hbPY_W y₀ pXY κ (w t) (y t)).toReal :=
        Finset.prod_pos fun t _ ↦ (hs t).1
      dsimp only at hlt
      rw [Finset.prod_mul_distrib, mul_comm (∏ t, (hbPUGivenW u₀ pXY κ (w t) (u t)).toReal),
        (Finset.prod_congr rfl fun t _ ↦ (hs t).2.1).trans Finset.prod_mul_distrib] at hlt
      have hm := mul_lt_mul_of_pos_left hlt
        (Real.exp_pos (-((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ))))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_left_comm] at hm
      simpa [PMF.pi_apply, ENNReal.toReal_prod] using (lt_of_mul_lt_mul_left hm hpy.le).le
    · simp only [Set.indicator, mem_ofPred_eq, hu, ↓reduceIte]; positivity
  refine (Finset.sum_le_sum fun u _ ↦ hpt u).trans_eq ?_
  rw [← Finset.mul_sum,
    (PMF.pi (fun t ↦ hbPUGivenWY u₀ pXY κ (w t) (y t))).sum_toReal_eq_one, mul_one]

end Layers

end TypicalityLayers

end InformationTheory

end
