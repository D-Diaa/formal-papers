module

public import PaperLib.Probability.RandomWalk.DayCriterion

import PaperLib.Probability.Concentration.CylinderLargeDeviations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Gerl's Fundamental Step-Ratio Limit Theorem for Group Random Walks

This module proves Gerl's fundamental step-ratio limit theorem (Gerl 1978; Woess 2000) for
discrete random walks on an arbitrary group $G$ driven by a probability mass function
$\mu \in \mathcal{P}(G)$ (`PMF G`) under standard Lean axioms:

1. **Subexponentially weighted binomial concentration**: internal Hoeffding moment-generating
   tail bounds and unimodal binomial mode estimates showing that if $p \in (0, 1)$, $b_k \ge 0$
   has subexponential upper growth, and
   $A_j = \sum_{k=0}^j \binom{j}{k} (1 - p)^{j-k} p^k b_k$ satisfies $A_j^{1/j} \to 1$, then
   $A_{j+1} / A_j \to 1$.
2. **Root-asymptotic and step-ratio limits (Gerl's fundamental theorem)**:
   `PMF.eventually_pos_mulConvPow_of_isAperiodic`,
   `PMF.tendsto_mulConvPow_rpow_inv_of_isAperiodic`,
   `PMF.tendsto_mulConvPow_succ_div_of_isAperiodic`,
   `PMF.tendsto_returnProb_succ_div_of_isAperiodic`, and
   `PMF.tendsto_mulConvPow_add_div_of_isAperiodic`, proving via the lazy-atom decomposition
   $\mu^{* m} = \alpha\,\delta_1 + (1 - \alpha)\,\nu$ and the spectral-radius identity
   $\lambda(G, \mu)^m = \alpha + (1 - \alpha)\,\lambda(G, \nu)$ that for every non-degenerate
   aperiodic walk $\mu$ on $G$, every $g \in G$, and every $k \in \mathbb{N}$,
   $$\lim_{n \to \infty} (\mu^{* n}(g))^{1/n} = \lambda(G, \mu)
     \qquad\text{and}\qquad
     \lim_{n \to \infty} \frac{\mu^{* (n+k)}(g)}{\mu^{* n}(g)} = \lambda(G, \mu)^k.$$
3. **Lazy-walk preservation and `[Nontrivial]` witnesses**: `PMF.isNonDegenerate_lazyWalk`,
   `PMF.isAperiodic_lazyWalk`, positive witness
   `PMF.tendsto_returnProb_succ_div_lazyWalk_intSimpleWalk` for the lazy simple walk on
   `Multiplicative ℤ`, and hypothesis-sharpness witness
   `PMF.not_tendsto_returnProb_succ_div_intSimpleWalk` showing that aperiodicity cannot be
   omitted.

## Main declarations

- `PMF.binomial_hoeffding_tail_le`, `PMF.binomial_mode_ge_inv`,
  `PMF.tendsto_binomial_weighted_succ_div`.
- `PMF.eventually_pos_mulConvPow_of_isAperiodic`.
- `PMF.tendsto_mulConvPow_rpow_inv_of_isAperiodic`,
  `PMF.tendsto_mulConvPow_succ_div_of_isAperiodic`,
  `PMF.tendsto_returnProb_succ_div_of_isAperiodic`,
  `PMF.tendsto_mulConvPow_add_div_of_isAperiodic`.
- `PMF.isNonDegenerate_lazyWalk`, `PMF.isAperiodic_lazyWalk`,
  `PMF.isNonDegenerate_lazyWalk_intSimpleWalk`, `PMF.isAperiodic_lazyWalk_intSimpleWalk`,
  `PMF.tendsto_returnProb_succ_div_lazyWalk_intSimpleWalk`,
  `PMF.not_isAperiodic_intSimpleWalk`, `PMF.not_tendsto_returnProb_succ_div_intSimpleWalk`.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal Finset Topology

namespace PMF

/-! ### 1. Pure Analytic Binomial Concentration Tools -/

section BinomialConcentration

private lemma binomial_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k *
        Real.exp (t * ((k : ℝ) - p * (j : ℝ)))) ≤
      Real.exp ((j : ℝ) * t ^ 2 / 8) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
      (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k *
          Real.exp (t * ((k : ℝ) - p * (j : ℝ))) =
        (p * Real.exp (t * (1 - p))) ^ k *
          ((1 - p) * Real.exp (-(t * p))) ^ (j - k) * (j.choose k : ℝ) := by
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : t * ((k : ℝ) - p * (j : ℝ)) =
        (k : ℝ) * (t * (1 - p)) + ((j - k : ℕ) : ℝ) * (-(t * p)) := by
      rw [Nat.cast_sub hkj]; ring
    rw [hexp, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow]; ring
  rw [Finset.sum_congr rfl hterm, ← add_pow]
  calc (p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-(t * p))) ^ j
      ≤ (Real.exp (t ^ 2 / 8)) ^ j :=
        pow_le_pow_left₀ (add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)
          (mul_nonneg (sub_nonneg.mpr hp1) (Real.exp_pos _).le))
          (ProbabilityTheory.bernoulliHoeffding_mgf_le hp0 hp1 t) j
    _ = Real.exp ((j : ℝ) * t ^ 2 / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma binomial_hoeffding_one_sided {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (hs : s ^ 2 = 1) (j : ℕ) :
    (∑ k ∈ (Finset.range (j + 1)).filter (fun k : ℕ ↦ δ * (j : ℝ) ≤ s * ((k : ℝ) - p * (j : ℝ))),
        (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k) ≤
      Real.exp (-2 * δ ^ 2 * (j : ℝ)) := by
  have hB_nn (k : ℕ) : 0 ≤ (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp1) _))
      (pow_nonneg hp0 _)
  have hle :
      (∑ k ∈ (Finset.range (j + 1)).filter
            (fun k : ℕ ↦ δ * (j : ℝ) ≤ s * ((k : ℝ) - p * (j : ℝ))),
          (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k) ≤
        Real.exp (-(4 * δ * (δ * (j : ℝ)))) *
          ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k *
            Real.exp ((4 * δ * s) * ((k : ℝ) - p * (j : ℝ))) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (hB_nn k) (Real.exp_pos _).le))
    have h4δ : 0 ≤ 4 * δ := by positivity
    have h1 : 4 * δ * (δ * (j : ℝ)) ≤ (4 * δ * s) * ((k : ℝ) - p * (j : ℝ)) := by
      rw [mul_assoc (4 * δ) s]
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hk).2 h4δ
    calc (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k
        = Real.exp (-(4 * δ * (δ * (j : ℝ)))) *
            ((j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k * Real.exp (4 * δ * (δ * (j : ℝ)))) := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := by gcongr
  calc _ ≤ Real.exp (-(4 * δ * (δ * (j : ℝ)))) * Real.exp ((j : ℝ) * (4 * δ * s) ^ 2 / 8) :=
        hle.trans (mul_le_mul_of_nonneg_left (binomial_mgf_le hp0 hp1 j (4 * δ * s))
          (Real.exp_pos _).le)
    _ = Real.exp (-2 * δ ^ 2 * (j : ℝ)) := by
        rw [← Real.exp_add]; congr 1
        have hsq : (4 * δ * s) ^ 2 = 16 * δ ^ 2 := by rw [mul_pow, hs, mul_one]; ring
        rw [hsq]; ring

/-- Two-sided Hoeffding tail bound for binomial sums of deviation at least `δ * j` from
`p * j`. -/
theorem binomial_hoeffding_tail_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    (∑ k ∈ (Finset.range (j + 1)).filter (fun k : ℕ ↦ δ * (j : ℝ) ≤ |(k : ℝ) - p * (j : ℝ)|),
        (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k) ≤
      2 * Real.exp (-2 * δ ^ 2 * (j : ℝ)) := by
  let f : ℕ → ℝ := fun k ↦ (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k
  have hB_nn (k : ℕ) : 0 ≤ f k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp1) _))
      (pow_nonneg hp0 _)
  let s₁ : Finset ℕ :=
    (Finset.range (j + 1)).filter (fun k : ℕ ↦ δ * (j : ℝ) ≤ (1 : ℝ) * ((k : ℝ) - p * (j : ℝ)))
  let s₂ : Finset ℕ :=
    (Finset.range (j + 1)).filter (fun k : ℕ ↦ δ * (j : ℝ) ≤ (-1 : ℝ) * ((k : ℝ) - p * (j : ℝ)))
  have hsub :
      (Finset.range (j + 1)).filter (fun k : ℕ ↦ δ * (j : ℝ) ≤ |(k : ℝ) - p * (j : ℝ)|) ⊆
        s₁ ∪ s₂ := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_abs.mp hk.2 with h1 | h2
    · exact Or.inl ⟨hk.1, by simpa using h1⟩
    · exact Or.inr ⟨hk.1, by simpa using h2⟩
  have hunion : ∑ k ∈ s₁ ∪ s₂, f k ≤ (∑ k ∈ s₁, f k) + ∑ k ∈ s₂, f k := by
    have h_eq := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
    have h_inter : 0 ≤ ∑ k ∈ s₁ ∩ s₂, f k := Finset.sum_nonneg fun k _ ↦ hB_nn k
    linarith
  calc _ ≤ ∑ k ∈ s₁ ∪ s₂, f k := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hB_nn k
    _ ≤ (∑ k ∈ s₁, f k) + ∑ k ∈ s₂, f k := hunion
    _ ≤ Real.exp (-2 * δ ^ 2 * (j : ℝ)) + Real.exp (-2 * δ ^ 2 * (j : ℝ)) :=
        add_le_add (binomial_hoeffding_one_sided hp0 hp1 hδ 1 (by norm_num) j)
          (binomial_hoeffding_one_sided hp0 hp1 hδ (-1) (by norm_num) j)
    _ = 2 * Real.exp (-2 * δ ^ 2 * (j : ℝ)) := by ring

/-- Unimodal binomial mode lower bound: for `q ∈ (0, 1)` and `1 ≤ k`, choosing `j` so that `k`
is a mode of `Binomial(j, q)` yields `j ≥ k` and `(j + 1)⁻¹ ≤ C(j, k) (1 - q)^(j - k) q^k`. -/
theorem binomial_mode_ge_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ j : ℕ, k ≤ j ∧ (j + 1 : ℝ)⁻¹ ≤ (j.choose k : ℝ) * (1 - q) ^ (j - k) * q ^ k := by
  let N : ℕ := ⌈(k : ℝ) / q⌉₊
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_lt_div : (k : ℝ) < (k : ℝ) / q := (lt_div_iff₀ hq0).mpr (by nlinarith)
  have hk_lt_N_nat : k < N := by exact_mod_cast hk_lt_div.trans_le (Nat.le_ceil _)
  let j : ℕ := N - 1
  have hj_ge : k ≤ j := by omega
  have hj1_real : (j + 1 : ℝ) = (N : ℝ) := by exact_mod_cast (show j + 1 = N by omega)
  have hNq_ge : (k : ℝ) ≤ (j + 1 : ℝ) * q := by
    rw [hj1_real]; exact (div_le_iff₀ hq0).mp (Nat.le_ceil _)
  have hNq_lt : (j + 1 : ℝ) * q < (k : ℝ) + 1 := by
    have h1 : (N : ℝ) < (k : ℝ) / q + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) < 1 / q := (one_lt_div hq0).mpr hq1
    exact (lt_div_iff₀ hq0).mp (by rw [add_div, hj1_real]; linarith)
  let P : ℕ → ℝ := fun i ↦ (j.choose i : ℝ) * (1 - q) ^ (j - i) * q ^ i
  have hP_nn (i : ℕ) : 0 ≤ P i :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hq1.le) _))
      (pow_nonneg hq0.le _)
  have hstep (i : ℕ) (hi : i < j) :
      P (i + 1) * ((i + 1 : ℝ) * (1 - q)) = P i * ((j - i : ℝ) * q) := by
    have hch : (j.choose (i + 1) : ℝ) * (i + 1 : ℝ) = (j.choose i : ℝ) * (j - i : ℝ) := by
      have h : ((j.choose (i + 1) * (i + 1) : ℕ) : ℝ) = ((j.choose i * (j - i) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq j i
      simpa [Nat.cast_sub hi.le] using h
    have hpow : (1 - q) ^ (j - i) = (1 - q) ^ (j - (i + 1)) * (1 - q) := by
      rw [← pow_succ, show j - (i + 1) + 1 = j - i by omega]
    dsimp only [P]
    rw [hpow, pow_succ]
    calc (j.choose (i + 1) : ℝ) * (1 - q) ^ (j - (i + 1)) * (q ^ i * q) *
            ((i + 1 : ℝ) * (1 - q))
        = ((j.choose (i + 1) : ℝ) * (i + 1 : ℝ)) *
            ((1 - q) ^ (j - (i + 1)) * (1 - q) * q ^ i * q) := by ring
      _ = ((j.choose i : ℝ) * (j - i : ℝ)) *
            ((1 - q) ^ (j - (i + 1)) * (1 - q) * q ^ i * q) := by rw [hch]
      _ = _ := by ring
  have hinc (i : ℕ) (hi : i < k) : P i ≤ P (i + 1) := by
    have hpos : 0 < (i + 1 : ℝ) * (1 - q) := mul_pos (by positivity) (sub_pos.mpr hq1)
    have hcomp : (i + 1 : ℝ) * (1 - q) ≤ (j - i : ℝ) * q := by
      have hi1 : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
      linarith
    have hmul : P i * ((i + 1 : ℝ) * (1 - q)) ≤ P (i + 1) * ((i + 1 : ℝ) * (1 - q)) :=
      (mul_le_mul_of_nonneg_left hcomp (hP_nn i)).trans_eq
        (hstep i (lt_of_lt_of_le hi hj_ge)).symm
    exact le_of_mul_le_mul_right hmul hpos
  have hdec (i : ℕ) (hik : k ≤ i) (hij : i < j) : P (i + 1) ≤ P i := by
    have hpos : 0 < (i + 1 : ℝ) * (1 - q) := mul_pos (by positivity) (sub_pos.mpr hq1)
    have hcomp : (j - i : ℝ) * q ≤ (i + 1 : ℝ) * (1 - q) := by
      have hi1 : (k : ℝ) + 1 ≤ (i : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hik
      linarith
    have hmul : P (i + 1) * ((i + 1 : ℝ) * (1 - q)) ≤ P i * ((i + 1 : ℝ) * (1 - q)) :=
      (hstep i hij).trans_le (mul_le_mul_of_nonneg_left hcomp (hP_nn i))
    exact le_of_mul_le_mul_right hmul hpos
  have hmax_left : ∀ d i : ℕ, i + d = k → P i ≤ P k := fun d ↦ by
    induction d with
    | zero => intro i hi; rw [Nat.add_zero] at hi; rw [hi]
    | succ d ih => intro i hi; exact (hinc i (by omega)).trans (ih (i + 1) (by omega))
  have hmax_right : ∀ d : ℕ, k + d ≤ j → P (k + d) ≤ P k := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih => intro hd; exact (hdec (k + d) (by omega) (by omega)).trans (ih (by omega))
  have hmax (i : ℕ) (hi : i ≤ j) : P i ≤ P k := by
    rcases le_total i k with hik | hki
    · exact hmax_left (k - i) i (by omega)
    · simpa [show k + (i - k) = i by omega] using hmax_right (i - k) (by omega)
  have hsum_one : ∑ i ∈ Finset.range (j + 1), P i = 1 := by
    have h := add_pow q (1 - q) j
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [P]; ring
  have hbound : (1 : ℝ) ≤ (j + 1 : ℝ) * P k := by
    calc (1 : ℝ) = ∑ i ∈ Finset.range (j + 1), P i := hsum_one.symm
      _ ≤ ∑ _i ∈ Finset.range (j + 1), P k :=
          Finset.sum_le_sum fun i hi ↦ hmax i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = (j + 1 : ℝ) * P k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  exact ⟨j, hj_ge, (inv_le_iff_one_le_mul₀' (by positivity)).mpr hbound⟩

private lemma binomial_weighted_tail_bound {p δ C : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ : 0 < δ) (hC : 0 < C) {b : ℕ → ℝ}
    (hb_bd : ∀ k, b k ≤ C * (Real.exp (δ ^ 2 / 4)) ^ k) (j : ℕ)
    (hbigj : p + δ / 2 ≤ (δ / 2) * (j : ℝ)) (hδ_half : δ ≤ (1 - p) / 2) :
    let B : ℕ → ℕ → ℝ := fun n k ↦ (n.choose k : ℝ) * (1 - p) ^ (n - k) * p ^ k
    let S : Finset ℕ :=
      (Finset.range (j + 1)).filter fun k : ℕ ↦ |(k : ℝ) - p * (j : ℝ)| < δ * (j : ℝ)
    (∑ k ∈ (Finset.range (j + 1)).filter (fun k : ℕ ↦ ¬ (k ∈ S)), B j k * b k) ≤
        2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ j ∧
      (∑ k ∈ (Finset.range (j + 2)).filter (fun k : ℕ ↦ ¬ (k ∈ S)), B (j + 1) k * b k) ≤
        2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ (j + 1) := by
  intro B S
  have hB_nn (n k : ℕ) : 0 ≤ B n k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp1.le) _))
      (pow_nonneg hp0.le _)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (δ ^ 2 / 4) := Real.one_le_exp (by positivity)
  have hT_eq : (Finset.range (j + 1)).filter (fun k : ℕ ↦ ¬ (k ∈ S)) =
      (Finset.range (j + 1)).filter (fun k : ℕ ↦ δ * (j : ℝ) ≤ |(k : ℝ) - p * (j : ℝ)|) := by
    ext k; simp only [Finset.mem_filter, S, not_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
  have h1 : (∑ k ∈ (Finset.range (j + 1)).filter (fun k : ℕ ↦ ¬ (k ∈ S)), B j k * b k) ≤
      2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ j := by
    rw [hT_eq]
    calc _ ≤ ∑ k ∈ (Finset.range (j + 1)).filter
                (fun k : ℕ ↦ δ * (j : ℝ) ≤ |(k : ℝ) - p * (j : ℝ)|),
              B j k * (C * (Real.exp (δ ^ 2 / 4)) ^ j) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hB_nn j k)
            have hkj : k ≤ j :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
            exact (hb_bd k).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hexp_ge1 hkj) hC.le)
      _ = (C * (Real.exp (δ ^ 2 / 4)) ^ j) *
            ∑ k ∈ (Finset.range (j + 1)).filter
              (fun k : ℕ ↦ δ * (j : ℝ) ≤ |(k : ℝ) - p * (j : ℝ)|), B j k := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ (C * (Real.exp (δ ^ 2 / 4)) ^ j) * (2 * Real.exp (-2 * δ ^ 2 * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (binomial_hoeffding_tail_le hp0.le hp1.le hδ j) (by positivity)
      _ = 2 * C * (Real.exp ((j : ℝ) * (δ ^ 2 / 4)) * Real.exp (-2 * δ ^ 2 * (j : ℝ))) := by
            rw [← Real.exp_nat_mul]; ring
      _ ≤ 2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ j := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]
            gcongr; nlinarith
  have hT'_sub : (Finset.range (j + 2)).filter (fun k : ℕ ↦ ¬ (k ∈ S)) ⊆
      (Finset.range (j + 2)).filter
        (fun k : ℕ ↦ (δ / 2) * ((j + 1 : ℕ) : ℝ) ≤ |(k : ℝ) - p * ((j + 1 : ℕ) : ℝ)|) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    by_cases hkj : k = j + 1
    · subst hkj
      have hdiff :
          ((j + 1 : ℕ) : ℝ) - p * ((j + 1 : ℕ) : ℝ) = (1 - p) * ((j + 1 : ℕ) : ℝ) := by ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hp1.le) (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · have hk_le : k ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk.1)
      have hk_mem : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      have hge : δ * (j : ℝ) ≤ |(k : ℝ) - p * (j : ℝ)| := by
        by_contra hlt; exact hk.2 (Finset.mem_filter.mpr ⟨hk_mem, not_le.mp hlt⟩)
      have htri : |(k : ℝ) - p * (j : ℝ)| ≤ |(k : ℝ) - p * ((j : ℝ) + 1)| + p := by
        have hid : (k : ℝ) - p * (j : ℝ) = ((k : ℝ) - p * ((j : ℝ) + 1)) + p := by ring
        rw [hid]; exact (abs_add_le _ _).trans (by rw [abs_of_pos hp0])
      push_cast; linarith
  have h2 : (∑ k ∈ (Finset.range (j + 2)).filter (fun k : ℕ ↦ ¬ (k ∈ S)), B (j + 1) k * b k) ≤
      2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ (j + 1) := by
    have hsum_bd := (Finset.sum_le_sum_of_subset_of_nonneg hT'_sub
      fun k _ _ ↦ hB_nn (j + 1) k).trans
      (binomial_hoeffding_tail_le hp0.le hp1.le (half_pos hδ) (j + 1))
    calc _ ≤ ∑ k ∈ (Finset.range (j + 2)).filter (fun k : ℕ ↦ ¬ (k ∈ S)),
              B (j + 1) k * (C * (Real.exp (δ ^ 2 / 4)) ^ (j + 1)) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hB_nn (j + 1) k)
            have hkj : k ≤ j + 1 :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
            exact (hb_bd k).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hexp_ge1 hkj) hC.le)
      _ = (C * (Real.exp (δ ^ 2 / 4)) ^ (j + 1)) *
            ∑ k ∈ (Finset.range (j + 2)).filter (fun k : ℕ ↦ ¬ (k ∈ S)), B (j + 1) k := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ (C * (Real.exp (δ ^ 2 / 4)) ^ (j + 1)) *
            (2 * Real.exp (-2 * (δ / 2) ^ 2 * ((j + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = 2 * C * (Real.exp (((j + 1 : ℕ) : ℝ) * (δ ^ 2 / 4)) *
            Real.exp (-2 * (δ / 2) ^ 2 * ((j + 1 : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]; ring
      _ = 2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ (j + 1) := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
  exact ⟨h1, h2⟩

/-- Pure analytic binomial concentration ratio lemma: if `p ∈ (0, 1)`, `b : ℕ → ℝ` is nonnegative
with subexponential upper envelope, and `A j = ∑_{k=0}^j C(j,k) (1-p)^{j-k} p^k b_k` satisfies
`(A j)^{1/j} → 1`, then `A (j + 1) / A j → 1`. -/
theorem tendsto_binomial_weighted_succ_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {b : ℕ → ℝ} (hb_nn : ∀ k, 0 ≤ b k)
    (hb_growth : ∀ ε > 0, ∃ C > 0, ∀ k, b k ≤ C * (1 + ε) ^ k)
    (hA_tend : Tendsto (fun j : ℕ ↦
        (∑ k ∈ Finset.range (j + 1),
          (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k * b k) ^ ((j : ℝ)⁻¹))
      atTop (𝓝 1)) :
    Tendsto (fun j : ℕ ↦
        (∑ k ∈ Finset.range (j + 2),
          ((j + 1).choose k : ℝ) * (1 - p) ^ (j + 1 - k) * p ^ k * b k) /
        (∑ k ∈ Finset.range (j + 1),
          (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k * b k))
      atTop (𝓝 1) := by
  let B : ℕ → ℕ → ℝ := fun j k ↦ (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k
  let A : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.range (j + 1), B j k * b k
  change Tendsto (fun j ↦ A (j + 1) / A j) atTop (𝓝 1)
  have hB_nn (j k : ℕ) : 0 ≤ B j k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp1.le) _))
      (pow_nonneg hp0.le _)
  have hB_ratio (j k : ℕ) (hk : k ≤ j) :
      B (j + 1) k = ((j + 1 : ℝ) / ((j + 1 - k : ℕ) : ℝ) * (1 - p)) * B j k := by
    have hch :
        (j.choose k : ℝ) * (j + 1 : ℝ) = ((j + 1).choose k : ℝ) * ((j + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq j k
    have hden_pos : (0 : ℝ) < ((j + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < j + 1 - k by omega)
    have hpow : (1 - p) ^ (j + 1 - k) = (1 - p) * (1 - p) ^ (j - k) := by
      rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ']
    dsimp only [B]
    rw [hpow, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
    calc ((j + 1).choose k : ℝ) * ((1 - p) * (1 - p) ^ (j - k)) * p ^ k * ((j + 1 - k : ℕ) : ℝ)
        = (((j + 1).choose k : ℝ) * ((j + 1 - k : ℕ) : ℝ)) *
            ((1 - p) * (1 - p) ^ (j - k) * p ^ k) := by ring
      _ = ((j.choose k : ℝ) * (j + 1 : ℝ)) *
            ((1 - p) * (1 - p) ^ (j - k) * p ^ k) := by rw [← hch]
      _ = _ := by ring
  rw [Metric.tendsto_atTop]
  intro γ hγ
  let δ : ℝ := min ((1 - p) / 2) (min (γ * (1 - p) / (4 * (1 + γ))) (γ * (1 - p) / 8))
  have hδ_pos : 0 < δ := lt_min (by linarith)
    (lt_min (div_pos (mul_pos hγ (sub_pos.mpr hp1)) (by positivity))
      (div_pos (mul_pos hγ (sub_pos.mpr hp1)) (by norm_num)))
  have hδ_half : δ ≤ (1 - p) / 2 := min_le_left _ _
  have h1mp_sub : 0 < 1 - p - δ := by linarith
  have hupper_fac : (1 - p) / (1 - p - δ) < 1 + γ / 2 := by
    rw [div_lt_iff₀ h1mp_sub]
    have hmul : δ * (4 * (1 + γ)) ≤ γ * (1 - p) :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hlower_fac : 1 - γ / 2 < (1 - p) / (1 - p + 2 * δ) := by
    rw [lt_div_iff₀ (by linarith)]
    have hδ2 : δ ≤ γ * (1 - p) / 8 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  obtain ⟨C, hC_pos, hC_raw⟩ := hb_growth (Real.exp (δ ^ 2 / 4) - 1)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  have hC_bound (k : ℕ) : b k ≤ C * (Real.exp (δ ^ 2 / 4)) ^ k := by simpa using hC_raw k
  let r : ℝ := Real.exp (-(δ ^ 2 / 8))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hev_A : ∀ᶠ j : ℕ in atTop, r ^ j < A j := by
    filter_upwards [hA_tend.eventually (Ioi_mem_nhds hr_lt1), eventually_ge_atTop 1] with j hj hj1
    have hA_nn : 0 ≤ A j := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB_nn j k) (hb_nn k)
    have hpow := pow_lt_pow_left₀ hj hr_pos.le (show j ≠ 0 by omega)
    have hcancel : ((A j) ^ ((j : ℝ)⁻¹)) ^ j = A j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    exact hcancel ▸ hpow
  have hbase_decay : Tendsto (fun j : ℕ ↦ r ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
  have hev_sm1 : ∀ᶠ j : ℕ in atTop, 2 * C * r ^ j < γ / 2 := by
    have h0 : Tendsto (fun j : ℕ ↦ 2 * C * r ^ j) atTop (𝓝 0) := by
      simpa using hbase_decay.const_mul (2 * C)
    exact h0.eventually (Iio_mem_nhds (half_pos hγ))
  have hev_sm2 : ∀ᶠ j : ℕ in atTop, 2 * C * Real.exp (-(δ ^ 2 / 4)) * r ^ j < γ / 2 := by
    have h0 : Tendsto (fun j : ℕ ↦ 2 * C * Real.exp (-(δ ^ 2 / 4)) * r ^ j) atTop (𝓝 0) := by
      simpa using hbase_decay.const_mul (2 * C * Real.exp (-(δ ^ 2 / 4)))
    exact h0.eventually (Iio_mem_nhds (half_pos hγ))
  have hev_bigj : ∀ᶠ j : ℕ in atTop, p + δ / 2 ≤ (δ / 2) * (j : ℝ) := by
    obtain ⟨J, hJ⟩ := exists_nat_gt ((p + δ / 2) / (δ / 2))
    filter_upwards [eventually_ge_atTop J] with j hj
    have h1 := (div_le_iff₀ (half_pos hδ_pos)).mp (hJ.le.trans (Nat.cast_le.mpr hj))
    linarith
  rcases eventually_atTop.mp (hev_A.and (hev_sm1.and (hev_sm2.and hev_bigj))) with ⟨J₀, hJ₀⟩
  refine ⟨J₀, fun j hj ↦ ?_⟩
  rcases hJ₀ j hj with ⟨hAj_gt, hsm1, hsm2, hbigj⟩
  have hAj_pos : 0 < A j := lt_trans (pow_pos hr_pos j) hAj_gt
  let S : Finset ℕ :=
    (Finset.range (j + 1)).filter fun k : ℕ ↦ |(k : ℝ) - p * (j : ℝ)| < δ * (j : ℝ)
  let T : Finset ℕ := (Finset.range (j + 1)).filter fun k : ℕ ↦ ¬ (k ∈ S)
  let T' : Finset ℕ := (Finset.range (j + 2)).filter fun k : ℕ ↦ ¬ (k ∈ S)
  have hS_sub : S ⊆ Finset.range (j + 2) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
  have hAj_split : A j = (∑ k ∈ S, B j k * b k) + ∑ k ∈ T, B j k * b k := by
    have hfilt : (Finset.range (j + 1)).filter (fun k : ℕ ↦ k ∈ S) = S := by
      ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hk ↦ (Finset.mem_filter.mp hk).1
    rw [← hfilt]; exact (Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1)) _ _).symm
  have hAj1_split : A (j + 1) = (∑ k ∈ S, B (j + 1) k * b k) + ∑ k ∈ T', B (j + 1) k * b k := by
    have hfilt : (Finset.range (j + 2)).filter (fun k : ℕ ↦ k ∈ S) = S := by
      ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hk ↦ hS_sub hk
    rw [← hfilt]; exact (Finset.sum_filter_add_sum_filter_not (Finset.range (j + 2)) _ _).symm
  obtain ⟨hTj_le, hT'j_le⟩ := binomial_weighted_tail_bound hp0 hp1 hδ_pos hC_pos
    hC_bound j hbigj hδ_half
  have hmain_upper :
      (∑ k ∈ S, B (j + 1) k * b k) ≤ ((1 - p) / (1 - p - δ)) * ∑ k ∈ S, B j k * b k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hmem := Finset.mem_filter.mp hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    have hk_ub : (k : ℝ) - p * (j : ℝ) < δ * (j : ℝ) := (abs_lt.mp hmem.2).2
    have hden_pos : (0 : ℝ) < ((j + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < j + 1 - k by omega)
    have hden_ge : (1 - p - δ) * (j + 1 : ℝ) ≤ ((j + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ j + 1)]; push_cast; nlinarith
    have hfac_le : (j + 1 : ℝ) / ((j + 1 - k : ℕ) : ℝ) * (1 - p) ≤ (1 - p) / (1 - p - δ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos h1mp_sub]; nlinarith
    calc B (j + 1) k * b k
        = ((j + 1 : ℝ) / ((j + 1 - k : ℕ) : ℝ) * (1 - p)) * (B j k * b k) := by
          rw [hB_ratio j k hkj]; ring
      _ ≤ (1 - p) / (1 - p - δ) * (B j k * b k) :=
          mul_le_mul_of_nonneg_right hfac_le (mul_nonneg (hB_nn j k) (hb_nn k))
  have hmain_lower :
      ((1 - p) / (1 - p + 2 * δ)) * (∑ k ∈ S, B j k * b k) ≤ ∑ k ∈ S, B (j + 1) k * b k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hmem := Finset.mem_filter.mp hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    have hk_lb : -(δ * (j : ℝ)) < (k : ℝ) - p * (j : ℝ) := (abs_lt.mp hmem.2).1
    have hden_pos : (0 : ℝ) < ((j + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < j + 1 - k by omega)
    have hden_le : ((j + 1 - k : ℕ) : ℝ) ≤ (1 - p + 2 * δ) * (j + 1 : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ j + 1)]; push_cast; nlinarith
    have hfac_ge : (1 - p) / (1 - p + 2 * δ) ≤
        (j + 1 : ℝ) / ((j + 1 - k : ℕ) : ℝ) * (1 - p) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hden_pos]; nlinarith
    calc (1 - p) / (1 - p + 2 * δ) * (B j k * b k)
        ≤ ((j + 1 : ℝ) / ((j + 1 - k : ℕ) : ℝ) * (1 - p)) * (B j k * b k) :=
          mul_le_mul_of_nonneg_right hfac_ge (mul_nonneg (hB_nn j k) (hb_nn k))
      _ = B (j + 1) k * b k := by rw [hB_ratio j k hkj]; ring
  have hratio_T : (∑ k ∈ T, B j k * b k) / A j < γ / 2 := by
    have hexp_div : (Real.exp (-(δ ^ 2 / 4))) ^ j / r ^ j = r ^ j := by
      rw [← div_pow, ← Real.exp_sub]; congr 2; ring
    calc (∑ k ∈ T, B j k * b k) / A j
        ≤ (2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ j) / A j :=
          div_le_div_of_nonneg_right hTj_le hAj_pos.le
      _ ≤ (2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ j) / r ^ j :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hr_pos j) hAj_gt.le
      _ = 2 * C * r ^ j := by rw [mul_div_assoc, hexp_div]
      _ < γ / 2 := hsm1
  have hratio_T' : (∑ k ∈ T', B (j + 1) k * b k) / A j < γ / 2 := by
    have hexp_div : (Real.exp (-(δ ^ 2 / 4))) ^ (j + 1) / r ^ j =
        Real.exp (-(δ ^ 2 / 4)) * r ^ j := by
      rw [pow_succ', mul_div_assoc, ← div_pow, ← Real.exp_sub]; congr 3; ring
    calc (∑ k ∈ T', B (j + 1) k * b k) / A j
        ≤ (2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ (j + 1)) / A j :=
          div_le_div_of_nonneg_right hT'j_le hAj_pos.le
      _ ≤ (2 * C * (Real.exp (-(δ ^ 2 / 4))) ^ (j + 1)) / r ^ j :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hr_pos j) hAj_gt.le
      _ = 2 * C * Real.exp (-(δ ^ 2 / 4)) * r ^ j := by rw [mul_div_assoc, hexp_div]; ring
      _ < γ / 2 := hsm2
  have hS_le_Aj : (∑ k ∈ S, B j k * b k) ≤ A j := by
    rw [hAj_split]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB_nn j k) (hb_nn k))
  have hAj1_ub : A (j + 1) / A j < 1 + γ := by
    have hstep1 : (∑ k ∈ S, B (j + 1) k * b k) / A j ≤ (1 - p) / (1 - p - δ) := by
      calc (∑ k ∈ S, B (j + 1) k * b k) / A j
          ≤ ((1 - p) / (1 - p - δ) * ∑ k ∈ S, B j k * b k) / A j :=
            div_le_div_of_nonneg_right hmain_upper hAj_pos.le
        _ = (1 - p) / (1 - p - δ) * ((∑ k ∈ S, B j k * b k) / A j) := mul_div_assoc _ _ _
        _ ≤ (1 - p) / (1 - p - δ) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hAj_pos).mpr hS_le_Aj)
              (div_nonneg (sub_nonneg.mpr hp1.le) h1mp_sub.le)
        _ = (1 - p) / (1 - p - δ) := mul_one _
    rw [hAj1_split, add_div]
    linarith [hstep1, hupper_fac, hratio_T']
  have hAj1_lb : 1 - γ < A (j + 1) / A j := by
    have hS_div : (∑ k ∈ S, B j k * b k) / A j = 1 - (∑ k ∈ T, B j k * b k) / A j := by
      have : (∑ k ∈ S, B j k * b k) / A j + (∑ k ∈ T, B j k * b k) / A j = 1 := by
        rw [← add_div, ← hAj_split, div_self hAj_pos.ne']
      linarith
    have hT'_nn : 0 ≤ ∑ k ∈ T', B (j + 1) k * b k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB_nn (j + 1) k) (hb_nn k)
    have h1 :
        (1 - p) / (1 - p + 2 * δ) * (1 - (∑ k ∈ T, B j k * b k) / A j) ≤ A (j + 1) / A j := by
      rw [← hS_div, ← mul_div_assoc]
      calc ((1 - p) / (1 - p + 2 * δ) * ∑ k ∈ S, B j k * b k) / A j
          ≤ (∑ k ∈ S, B (j + 1) k * b k) / A j :=
            div_le_div_of_nonneg_right hmain_lower hAj_pos.le
        _ ≤ A (j + 1) / A j := by
            rw [hAj1_split]
            exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hT'_nn) hAj_pos.le
    have hfac_le1 : (1 - p) / (1 - p + 2 * δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hprod_ge : (1 - p) / (1 - p + 2 * δ) - (∑ k ∈ T, B j k * b k) / A j ≤
        (1 - p) / (1 - p + 2 * δ) * (1 - (∑ k ∈ T, B j k * b k) / A j) := by
      have hT_nn : 0 ≤ (∑ k ∈ T, B j k * b k) / A j :=
        div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB_nn j k) (hb_nn k)) hAj_pos.le
      have hmul := mul_le_mul_of_nonneg_right hfac_le1 hT_nn
      linarith
    linarith [h1, hprod_ge, hlower_fac, hratio_T]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_of_residue_classes {f : ℕ → ℝ} {L : ℝ} {m : ℕ} (hm : 0 < m)
    (hres : ∀ r < m, Tendsto (fun j : ℕ ↦ f (m * j + r)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  choose J hJ using fun r : Fin m ↦ Metric.tendsto_atTop.mp (hres r.1 r.2) ε hε
  refine ⟨m * Finset.univ.sup J, fun n hn ↦ ?_⟩
  let r : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
  have hq_ge : J r ≤ n / m := (Finset.le_sup (f := J) (Finset.mem_univ r)).trans
    ((Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hn))
  have hdiv := hJ r (n / m) hq_ge
  rwa [show m * (n / m) + r.1 = n from Nat.div_add_mod n m] at hdiv

end BinomialConcentration

/-! ### 2. Gerl's Fundamental Theorem -/

section GerlFundamentalTheorem

variable {G : Type*} [Group G]

private lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hc0 : Tendsto (fun x : ℝ ↦ c ^ x) (𝓝 0) (𝓝 (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto
  rw [Real.rpow_zero] at hc0
  exact hc0.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_inv_add_one_rpow_inv :
    Tendsto (fun j : ℕ ↦ ((j + 1 : ℝ)⁻¹) ^ ((j : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j : ℕ ↦ ((j + 1 : ℝ)) ^ (-((j + 1 : ℝ)⁻¹))) atTop (𝓝 1) :=
    (tendsto_rpow_neg_div.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop)).congr fun _ ↦ by simp [neg_div, one_div]
  have hexp : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1) / (j : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun j : ℕ ↦ 1 + (j : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hprod := h1.rpow hexp (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [← Real.rpow_mul hj1_pos.le, Real.inv_rpow hj1_pos.le, ← Real.rpow_neg hj1_pos.le]
  congr 1; field_simp

/-- If `μ : PMF G` is non-degenerate and aperiodic, then for every `g : G` the convolution power
weight `(μ.mulConvPow n g).toReal` is eventually strictly positive. -/
theorem eventually_pos_mulConvPow_of_isAperiodic {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic) (g : G) :
    ∀ᶠ n : ℕ in atTop, 0 < (μ.mulConvPow n g).toReal := by
  rcases isAperiodic_iff_toReal.mp hap with ⟨n₀, _, hret⟩
  obtain ⟨k, _, hk⟩ := hμ.exists_pos_toReal_mulConvPow g
  filter_upwards [eventually_ge_atTop (n₀ + k)] with n hn
  have hmul := μ.toReal_mul_le_mulConvPow_add (n - k) k 1 g
  rw [show n - k + k = n by omega, one_mul] at hmul
  exact lt_of_lt_of_le (mul_pos (hret (n - k) (by omega)) hk) hmul

/-- **Root-asymptotic limit at arbitrary target `g : G`**: if `μ : PMF G` is non-degenerate and
aperiodic, then `((μ.mulConvPow n g).toReal) ^ (1 / n) → μ.spectralRadius` for every `g : G`. -/
theorem tendsto_mulConvPow_rpow_inv_of_isAperiodic {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic) (g : G) :
    Tendsto (fun n : ℕ ↦ ((μ.mulConvPow n g).toReal) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 μ.spectralRadius) := by
  have hret := tendsto_returnProb_rpow_inv_of_isAperiodic hap
  have hlam_pos : 0 < μ.spectralRadius := spectralRadius_pos_of_isNonDegenerate hμ
  obtain ⟨k₁, _, hc₁⟩ := hμ.exists_pos_toReal_mulConvPow g
  obtain ⟨k₂, _, hc₂⟩ := hμ.exists_pos_toReal_mulConvPow g⁻¹
  have hlower : Tendsto (fun n : ℕ ↦
      ((μ.mulConvPow k₁ g).toReal) ^ ((n : ℝ)⁻¹) *
        (((μ.mulConvPow (n - k₁) 1).toReal) ^ (((n - k₁ : ℕ) : ℝ)⁻¹)) ^
          (((n - k₁ : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 μ.spectralRadius) := by
    have hexp : Tendsto (fun n : ℕ ↦ ((n - k₁ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - (k₁ : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (k₁ : ℝ))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (k₁ + 1)] with n hn
      rw [Nat.cast_sub (by omega)]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have h2 := (hret.comp (tendsto_sub_atTop_nat k₁)).rpow hexp (Or.inl hlam_pos.ne')
    rw [Real.rpow_one] at h2
    simpa [one_mul] using (tendsto_const_rpow_inv hc₁).mul h2
  have hupper : Tendsto (fun n : ℕ ↦
      (((μ.mulConvPow k₂ g⁻¹).toReal)⁻¹) ^ ((n : ℝ)⁻¹) *
        (((μ.mulConvPow (n + k₂) 1).toReal) ^ (((n + k₂ : ℕ) : ℝ)⁻¹)) ^
          (((n + k₂ : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 μ.spectralRadius) := by
    have hexp : Tendsto (fun n : ℕ ↦ ((n + k₂ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 + (k₂ : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (k₂ : ℝ))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      push_cast
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have h2 := (hret.comp (tendsto_add_atTop_nat k₂)).rpow hexp (Or.inl hlam_pos.ne')
    rw [Real.rpow_one] at h2
    simpa [one_mul] using (tendsto_const_rpow_inv (inv_pos.mpr hc₂)).mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (k₁ + 1)] with n hn
    have hmul := μ.toReal_mul_le_mulConvPow_add k₁ (n - k₁) g 1
    rw [show k₁ + (n - k₁) = n by omega, mul_one] at hmul
    have hpow := Real.rpow_le_rpow (z := (n : ℝ)⁻¹) (mul_nonneg hc₁.le ENNReal.toReal_nonneg)
      hmul (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hc₁.le ENNReal.toReal_nonneg] at hpow
    have hnk_ne : ((n - k₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (((μ.mulConvPow (n - k₁) 1).toReal) ^ (((n - k₁ : ℕ) : ℝ)⁻¹)) ^
        (((n - k₁ : ℕ) : ℝ) / (n : ℝ)) = ((μ.mulConvPow (n - k₁) 1).toReal) ^ ((n : ℝ)⁻¹) := by
      rw [← Real.rpow_mul ENNReal.toReal_nonneg]; congr 1; field_simp
    rwa [hrew]
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hmul : (μ.mulConvPow n g).toReal ≤
        ((μ.mulConvPow k₂ g⁻¹).toReal)⁻¹ * (μ.mulConvPow (n + k₂) 1).toReal := by
      rw [le_inv_mul_iff₀ hc₂, mul_comm]
      simpa [mul_inv_cancel] using μ.toReal_mul_le_mulConvPow_add n k₂ g g⁻¹
    have hpow := Real.rpow_le_rpow (z := (n : ℝ)⁻¹) ENNReal.toReal_nonneg hmul
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow (inv_pos.mpr hc₂).le ENNReal.toReal_nonneg] at hpow
    have hnk_ne : ((n + k₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (((μ.mulConvPow (n + k₂) 1).toReal) ^ (((n + k₂ : ℕ) : ℝ)⁻¹)) ^
        (((n + k₂ : ℕ) : ℝ) / (n : ℝ)) = ((μ.mulConvPow (n + k₂) 1).toReal) ^ ((n : ℝ)⁻¹) := by
      rw [← Real.rpow_mul ENNReal.toReal_nonneg]; congr 1; field_simp
    rwa [hrew]

private lemma mulConvPow_mul (μ : PMF G) (m : ℕ) :
    ∀ j : ℕ, (μ.mulConvPow m).mulConvPow j = μ.mulConvPow (m * j)
  | 0 => by simp
  | j + 1 => by rw [mulConvPow_succ, mulConvPow_mul μ m j, ← mulConvPow_add, Nat.mul_succ]

private lemma toReal_mulConv_atom_decomp {ρ ν : PMF G} {α : ℝ}
    (hdecomp : ∀ y : G, (ρ y).toReal = α * (PMF.pure (1 : G) y).toReal + (1 - α) * (ν y).toReal)
    (τ : PMF G) (y : G) :
    ((ρ.mulConv τ) y).toReal = α * (τ y).toReal + (1 - α) * ((ν.mulConv τ) y).toReal := by
  rw [toReal_mulConv_apply]
  have hpt (s : G) : (ρ s).toReal * (τ (s⁻¹ * y)).toReal =
      α * ((PMF.pure (1 : G) s).toReal * (τ (s⁻¹ * y)).toReal) +
        (1 - α) * ((ν s).toReal * (τ (s⁻¹ * y)).toReal) := by rw [hdecomp s]; ring
  simp_rw [hpt]
  rw [(((PMF.pure (1 : G)).summable_toReal_mulConv τ y).mul_left α).tsum_add
      ((ν.summable_toReal_mulConv τ y).mul_left (1 - α)),
    tsum_mul_left, tsum_mul_left, ← toReal_mulConv_apply, ← toReal_mulConv_apply, pure_one_mulConv]

private lemma toReal_mulConvPow_atom_decomp {ρ ν : PMF G} {α : ℝ}
    (hdecomp : ∀ y : G, (ρ y).toReal = α * (PMF.pure (1 : G) y).toReal + (1 - α) * (ν y).toReal)
    (η : PMF G) :
    ∀ (j : ℕ) (y : G),
      (((ρ.mulConvPow j).mulConv η) y).toReal =
        ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k *
          (((ν.mulConvPow k).mulConv η) y).toReal
  | 0, y => by simp
  | j + 1, y => by
    rw [mulConvPow_succ_left, mulConv_assoc, toReal_mulConv_atom_decomp hdecomp]
    have hconv : ((ν.mulConv ((ρ.mulConvPow j).mulConv η)) y).toReal =
        ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k *
          (((ν.mulConvPow (k + 1)).mulConv η) y).toReal := by
      rw [toReal_mulConv_apply]
      have hterm (s : G) :
          (ν s).toReal * (((ρ.mulConvPow j).mulConv η) (s⁻¹ * y)).toReal =
            ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k *
              ((ν s).toReal * (((ν.mulConvPow k).mulConv η) (s⁻¹ * y)).toReal) := by
        rw [toReal_mulConvPow_atom_decomp hdecomp η j (s⁻¹ * y), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hterm]
      rw [Summable.tsum_finsetSum fun k _ ↦
        (ν.summable_toReal_mulConv ((ν.mulConvPow k).mulConv η) y).mul_left _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tsum_mul_left, ← toReal_mulConv_apply, ← mulConv_assoc, ← mulConvPow_succ_left]
    rw [toReal_mulConvPow_atom_decomp hdecomp η j y, hconv, Finset.mul_sum, Finset.mul_sum]
    have hA := Finset.sum_range_succ'
      (fun k ↦ α * ((j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k *
        (((ν.mulConvPow k).mulConv η) y).toReal)) j
    have hB := Finset.sum_range_succ
      (fun k ↦ (1 - α) * ((j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k *
        (((ν.mulConvPow (k + 1)).mulConv η) y).toReal)) j
    have hC := Finset.sum_range_succ'
      (fun k ↦ ((j + 1).choose k : ℝ) * α ^ (j + 1 - k) * (1 - α) ^ k *
        (((ν.mulConvPow k).mulConv η) y).toReal) (j + 1)
    have hD := Finset.sum_range_succ
      (fun k ↦ ((j + 1).choose (k + 1) : ℝ) * α ^ (j + 1 - (k + 1)) * (1 - α) ^ (k + 1) *
        (((ν.mulConvPow (k + 1)).mulConv η) y).toReal) j
    have hpascal :
        (∑ k ∈ Finset.range j, α * ((j.choose (k + 1) : ℝ) * α ^ (j - (k + 1)) *
            (1 - α) ^ (k + 1) * (((ν.mulConvPow (k + 1)).mulConv η) y).toReal)) +
          ∑ k ∈ Finset.range j, (1 - α) * ((j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k *
            (((ν.mulConvPow (k + 1)).mulConv η) y).toReal) =
          ∑ k ∈ Finset.range j, ((j + 1).choose (k + 1) : ℝ) * α ^ (j + 1 - (k + 1)) *
            (1 - α) ^ (k + 1) * (((ν.mulConvPow (k + 1)).mulConv η) y).toReal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k < j := Finset.mem_range.mp hk
      have hsub1 : α * α ^ (j - (k + 1)) = α ^ (j - k) := by
        rw [← pow_succ', show j - (k + 1) + 1 = j - k by omega]
      rw [show j + 1 - (k + 1) = j - k by omega, Nat.choose_succ_succ, Nat.cast_add, pow_succ']
      calc _ = (j.choose (k + 1) : ℝ) * (α * α ^ (j - (k + 1))) * ((1 - α) * (1 - α) ^ k) *
              (((ν.mulConvPow (k + 1)).mulConv η) y).toReal +
            (j.choose k : ℝ) * α ^ (j - k) * ((1 - α) * (1 - α) ^ k) *
              (((ν.mulConvPow (k + 1)).mulConv η) y).toReal := by ring
        _ = _ := by rw [hsub1]; ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      pow_zero, one_mul, mul_one] at hA hB hC hD
    rw [hA, hB, hC, hD, ← mul_assoc α, ← pow_succ' α, ← mul_assoc (1 - α), ← pow_succ' (1 - α)]
    linarith [hpascal]

private lemma exists_pow_growth_bound_of_spectralRadius (ν : PMF G) {u : ℝ}
    (hu : ν.spectralRadius < u) :
    ∃ C > 0, ∀ k : ℕ, (ν.mulConvPow k 1).toReal ≤ C * u ^ k := by
  have hu_pos : 0 < u := lt_of_le_of_lt ν.spectralRadius_nonneg hu
  rcases eventually_atTop.mp (eventually_lt_of_limsup_lt hu
    ν.isBoundedUnder_returnProb_rpow_inv) with ⟨K, hK⟩
  let C : ℝ := 1 + ∑ k ∈ Finset.range (max K 1), (ν.mulConvPow k 1).toReal / u ^ k
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (max K 1), (ν.mulConvPow k 1).toReal / u ^ k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg ENNReal.toReal_nonneg (pow_nonneg hu_pos.le k)
  refine ⟨C, by linarith, fun k ↦ ?_⟩
  by_cases hk : max K 1 ≤ k
  · have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (hK k (le_trans (le_max_left K 1) hk)).le k
    have hcancel : (((ν.mulConvPow k 1).toReal) ^ ((k : ℝ)⁻¹)) ^ k = (ν.mulConvPow k 1).toReal := by
      have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hcancel] at hpow
    exact hpow.trans (le_mul_of_one_le_left (pow_nonneg hu_pos.le k) (by linarith))
  · have hsingle := Finset.single_le_sum
      (f := fun i : ℕ ↦ (ν.mulConvPow i 1).toReal / u ^ i)
      (fun i _ ↦ div_nonneg ENNReal.toReal_nonneg (pow_nonneg hu_pos.le i))
      (Finset.mem_range.mpr (not_le.mp hk))
    exact (div_le_iff₀ (pow_pos hu_pos k)).mp (by linarith)

/-- Remove the atom at `1` from `ρ : PMF G` whenever `0 < (ρ 1).toReal < 1`. -/
private lemma exists_atom_free_decomp (ρ : PMF G) (hα0 : 0 < (ρ 1).toReal)
    (hα1 : (ρ 1).toReal < 1) :
    ∃ ν : PMF G, ∀ y : G,
      (ρ y).toReal =
        (ρ 1).toReal * (PMF.pure (1 : G) y).toReal + (1 - (ρ 1).toReal) * (ν y).toReal := by
  classical
  set α : ℝ := (ρ 1).toReal
  have h1ma_pos : 0 < 1 - α := sub_pos.mpr hα1
  let β : ℝ≥0∞ := ENNReal.ofReal (1 - α)
  have hβ_ne0 : β ≠ 0 := (ENNReal.ofReal_pos.mpr h1ma_pos).ne'
  have hβ_netop : β ≠ ⊤ := ENNReal.ofReal_ne_top
  have hν_sum : HasSum (fun y : G ↦ if y = 1 then (0 : ℝ≥0∞) else ρ y / β) 1 := by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    have h1 : ρ 1 + ∑' y : G, (if y = 1 then (0 : ℝ≥0∞) else ρ y) = 1 := by
      have hsing : (∑' y : G, if y = 1 then ρ 1 else (0 : ℝ≥0∞)) = ρ 1 := by
        rw [tsum_eq_single (1 : G)] <;> simp +contextual
      calc ρ 1 + ∑' y : G, (if y = 1 then (0 : ℝ≥0∞) else ρ y)
          = (∑' y : G, if y = 1 then ρ 1 else (0 : ℝ≥0∞)) +
              ∑' y : G, (if y = 1 then (0 : ℝ≥0∞) else ρ y) := by rw [hsing]
        _ = ∑' y : G, ((if y = 1 then ρ 1 else (0 : ℝ≥0∞)) + (if y = 1 then 0 else ρ y)) :=
            tsum_add.symm
        _ = ∑' y : G, ρ y := tsum_congr fun y ↦ by split_ifs with h <;> simp [h]
        _ = 1 := ρ.tsum_coe
    have htail : (∑' y : G, (if y = 1 then (0 : ℝ≥0∞) else ρ y)) = β := by
      have hρ1 : ρ 1 = ENNReal.ofReal α := (ENNReal.ofReal_toReal (ρ.apply_ne_top 1)).symm
      have hadd : ENNReal.ofReal α + β = 1 := by
        dsimp only [β]
        rw [← ENNReal.ofReal_add hα0.le h1ma_pos.le, add_sub_cancel, ENNReal.ofReal_one]
      rw [hρ1, ← hadd] at h1
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp h1
    have hrew : (fun y : G ↦ if y = 1 then (0 : ℝ≥0∞) else ρ y / β) =
        fun y : G ↦ (if y = 1 then (0 : ℝ≥0∞) else ρ y) * β⁻¹ :=
      funext fun y ↦ by split_ifs <;> simp [div_eq_mul_inv]
    rw [hrew, ENNReal.tsum_mul_right, htail]
    exact ENNReal.mul_inv_cancel hβ_ne0 hβ_netop
  let ν : PMF G := ⟨fun y : G ↦ if y = 1 then 0 else ρ y / β, hν_sum⟩
  have hν_apply (y : G) : ν y = if y = 1 then 0 else ρ y / β := rfl
  refine ⟨ν, fun y ↦ ?_⟩
  by_cases hy : y = 1
  · subst hy
    simp [hν_apply, α]
  · have hνy : (ν y).toReal = (ρ y).toReal / (1 - α) := by
      rw [hν_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hy), ENNReal.toReal_div,
        ENNReal.toReal_ofReal h1ma_pos.le]
    rw [hνy, PMF.pure_apply_of_ne 1 y hy, ENNReal.toReal_zero, mul_zero, zero_add,
      mul_div_cancel₀ _ h1ma_pos.ne']

private lemma le_of_tendsto_of_frequently_le {a b : ℕ → ℝ} {L₁ L₂ : ℝ}
    (ha : Tendsto a atTop (𝓝 L₁)) (hb : Tendsto b atTop (𝓝 L₂))
    (hfreq : ∃ᶠ n : ℕ in atTop, a n ≤ b n) : L₁ ≤ L₂ := by
  by_contra hlt
  push Not at hlt
  have h1 : ∀ᶠ n : ℕ in atTop, (L₁ + L₂) / 2 < a n := ha.eventually (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ n : ℕ in atTop, b n < (L₁ + L₂) / 2 := hb.eventually (Iio_mem_nhds (by linarith))
  have hcontra : ∀ᶠ n : ℕ in atTop, ¬ (a n ≤ b n) := by
    filter_upwards [h1, h2] with n hn1 hn2; linarith
  exact hfreq hcontra

/-- Spectral-radius identity `λ^m = α + (1 - α) r_ν` for the lazy-atom decomposition
`μ^{*m} = α δ_1 + (1 - α) ν`. -/
private lemma spectralRadius_pow_eq_atom_decomp {μ ν : PMF G} (hap : μ.IsAperiodic)
    {m : ℕ} (hm : 0 < m) (hα0 : 0 < (μ.mulConvPow m 1).toReal)
    (hα1 : (μ.mulConvPow m 1).toReal < 1) (hrν : 0 < ν.spectralRadius)
    (hbinom : ∀ j : ℕ, (μ.mulConvPow (m * j) 1).toReal =
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (μ.mulConvPow m 1).toReal ^ (j - k) *
        (1 - (μ.mulConvPow m 1).toReal) ^ k * (ν.mulConvPow k 1).toReal) :
    μ.spectralRadius ^ m =
      (μ.mulConvPow m 1).toReal + (1 - (μ.mulConvPow m 1).toReal) * ν.spectralRadius := by
  set α : ℝ := (μ.mulConvPow m 1).toReal
  set rν : ℝ := ν.spectralRadius
  have h1ma_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hret_mj : Tendsto (fun j : ℕ ↦ ((μ.mulConvPow (m * j) 1).toReal) ^ ((j : ℝ)⁻¹))
      atTop (𝓝 (μ.spectralRadius ^ m)) := by
    have hcomp := (tendsto_returnProb_rpow_inv_of_isAperiodic hap).comp
      (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left m hab)
        fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hm⟩)
    refine (hcomp.pow m).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    dsimp only [Function.comp]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1; push_cast
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨C, hC_pos, hC⟩ := exists_pow_growth_bound_of_spectralRadius ν
      (lt_add_of_pos_right rν (div_pos hε h1ma_pos))
    have hM_eq : α + (1 - α) * (rν + ε / (1 - α)) = α + (1 - α) * rν + ε := by field_simp; ring
    have hM_pos : 0 < α + (1 - α) * rν + ε := by positivity
    have hrhs : Tendsto (fun j : ℕ ↦ C ^ ((j : ℝ)⁻¹) * (α + (1 - α) * rν + ε))
        atTop (𝓝 (α + (1 - α) * rν + ε)) := by
      simpa [one_mul] using (tendsto_const_rpow_inv hC_pos).mul_const (α + (1 - α) * rν + ε)
    refine le_of_tendsto_of_tendsto hret_mj hrhs ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hbd : (μ.mulConvPow (m * j) 1).toReal ≤ C * (α + (1 - α) * rν + ε) ^ j := by
      rw [hbinom j, ← hM_eq]
      calc _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k *
                (C * (rν + ε / (1 - α)) ^ k) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hC k)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα0.le _))
                  (pow_nonneg h1ma_pos.le _))
        _ = C * ∑ k ∈ Finset.range (j + 1), ((1 - α) * (rν + ε / (1 - α))) ^ k *
              α ^ (j - k) * (j.choose k : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
        _ = C * (α + (1 - α) * (rν + ε / (1 - α))) ^ j := by rw [← add_pow, add_comm]
    calc ((μ.mulConvPow (m * j) 1).toReal) ^ ((j : ℝ)⁻¹)
        ≤ (C * (α + (1 - α) * rν + ε) ^ j) ^ ((j : ℝ)⁻¹) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hbd (by positivity)
      _ = C ^ ((j : ℝ)⁻¹) * (α + (1 - α) * rν + ε) := by
          rw [Real.mul_rpow hC_pos.le (pow_nonneg hM_pos.le j), ← Real.rpow_natCast,
            ← Real.rpow_mul hM_pos.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
            Real.rpow_one]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let s : ℝ := max (rν / 2) (rν - ε / (1 - α))
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hrν) (le_max_left _ _)
    have hs_lt : s < rν := max_lt (half_lt_self hrν) (sub_lt_self rν (div_pos hε h1ma_pos))
    have hs_ge : α + (1 - α) * rν ≤ α + (1 - α) * s + ε := by
      have : rν - ε / (1 - α) ≤ s := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left this h1ma_pos.le
      rw [mul_sub, mul_div_cancel₀ _ h1ma_pos.ne'] at hmul
      linarith
    set M : ℝ := α + (1 - α) * s
    have hM_pos : 0 < M := by positivity
    set q : ℝ := (1 - α) * s / M
    have hq0 : 0 < q := div_pos (mul_pos h1ma_pos hs_pos) hM_pos
    have hq1 : q < 1 := (div_lt_one hM_pos).mpr (by linarith)
    have h1mq : 1 - q = α / M := by
      dsimp only [q, M]; field_simp; ring
    have hfreq_k : ∃ᶠ k : ℕ in atTop, s < ((ν.mulConvPow k 1).toReal) ^ ((k : ℝ)⁻¹) :=
      frequently_lt_of_lt_limsup ν.isCoboundedUnder_returnProb_rpow_inv hs_lt
    have hfreq_j : ∃ᶠ j : ℕ in atTop,
        ((j + 1 : ℝ)⁻¹) ^ ((j : ℝ)⁻¹) * M ≤ ((μ.mulConvPow (m * j) 1).toReal) ^ ((j : ℝ)⁻¹) := by
      rw [frequently_atTop] at hfreq_k ⊢
      intro N
      obtain ⟨k, hk_ge, hsk⟩ := hfreq_k (max N 1)
      have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk_ge
      have hsk_pow : s ^ k ≤ (ν.mulConvPow k 1).toReal := by
        have hpow := pow_le_pow_left₀ hs_pos.le hsk.le k
        have hcancel : (((ν.mulConvPow k 1).toReal) ^ ((k : ℝ)⁻¹)) ^ k =
            (ν.mulConvPow k 1).toReal := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
        exact hcancel ▸ hpow
      obtain ⟨j, hjk, hmode⟩ := binomial_mode_ge_inv hq0 hq1 hk1
      have hj1 : 1 ≤ j := le_trans hk1 hjk
      refine ⟨j, le_trans (le_trans (le_max_left N 1) hk_ge) hjk, ?_⟩
      have hterm_eq : (j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k * s ^ k =
          M ^ j * ((j.choose k : ℝ) * (1 - q) ^ (j - k) * q ^ k) := by
        rw [h1mq, div_pow, div_pow, mul_pow]
        have hMpow : M ^ (j - k) * M ^ k = M ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
        have hMne1 : M ^ (j - k) ≠ 0 := pow_ne_zero _ hM_pos.ne'
        have hMne2 : M ^ k ≠ 0 := pow_ne_zero _ hM_pos.ne'
        rw [← hMpow]; field_simp
      have hlower : (j + 1 : ℝ)⁻¹ * M ^ j ≤ (μ.mulConvPow (m * j) 1).toReal := by
        rw [hbinom j]
        calc (j + 1 : ℝ)⁻¹ * M ^ j
            = M ^ j * (j + 1 : ℝ)⁻¹ := mul_comm _ _
          _ ≤ M ^ j * ((j.choose k : ℝ) * (1 - q) ^ (j - k) * q ^ k) :=
              mul_le_mul_of_nonneg_left hmode (pow_nonneg hM_pos.le j)
          _ = (j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k * s ^ k := hterm_eq.symm
          _ ≤ (j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k * (ν.mulConvPow k 1).toReal :=
              mul_le_mul_of_nonneg_left hsk_pow
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα0.le _))
                  (pow_nonneg h1ma_pos.le _))
          _ ≤ _ := Finset.single_le_sum
              (f := fun i : ℕ ↦ (j.choose i : ℝ) * α ^ (j - i) * (1 - α) ^ i *
                (ν.mulConvPow i 1).toReal)
              (fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg hα0.le _)) (pow_nonneg h1ma_pos.le _)) ENNReal.toReal_nonneg)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
      calc ((j + 1 : ℝ)⁻¹) ^ ((j : ℝ)⁻¹) * M
          = ((j + 1 : ℝ)⁻¹ * M ^ j) ^ ((j : ℝ)⁻¹) := by
            rw [Real.mul_rpow (by positivity) (pow_nonneg hM_pos.le j), ← Real.rpow_natCast,
              ← Real.rpow_mul hM_pos.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
              Real.rpow_one]
        _ ≤ ((μ.mulConvPow (m * j) 1).toReal) ^ ((j : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hlower (by positivity)
    have hM_le : M ≤ μ.spectralRadius ^ m :=
      le_of_tendsto_of_frequently_le (by simpa [one_mul] using
        tendsto_inv_add_one_rpow_inv.mul_const M) hret_mj hfreq_j
    linarith

/-- Step-`m` ratio convergence for sufficiently large `m` on a nontrivial group. -/
private lemma tendsto_mulConvPow_add_m_div {μ : PMF G} (hμ : μ.IsNonDegenerate)
    (hap : μ.IsAperiodic) {x : G} (hx : x ≠ 1) (g : G) {n₀ k₁ k₂ kg m : ℕ}
    (hret : ∀ n ≥ n₀, 0 < (μ.mulConvPow n 1).toReal)
    (hk₁ : 0 < (μ.mulConvPow k₁ x).toReal)
    (hk₂ : 0 < (μ.mulConvPow k₂ x⁻¹).toReal)
    (hkg : 0 < (μ.mulConvPow kg g⁻¹).toReal)
    (hm : n₀ + k₁ + k₂ + kg + 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (μ.mulConvPow (n + m) g).toReal / (μ.mulConvPow n g).toReal)
      atTop (𝓝 (μ.spectralRadius ^ m)) := by
  have hm_pos : 0 < m := by omega
  have hlam_pos : 0 < μ.spectralRadius := spectralRadius_pos_of_isNonDegenerate hμ
  set α : ℝ := (μ.mulConvPow m 1).toReal
  have hα_pos : 0 < α := hret m (by omega)
  have hmx_pos : 0 < (μ.mulConvPow m x).toReal := by
    have h2 := μ.toReal_mul_le_mulConvPow_add (m - k₁) k₁ 1 x
    rw [show m - k₁ + k₁ = m by omega, one_mul] at h2
    exact lt_of_lt_of_le (mul_pos (hret (m - k₁) (by omega)) hk₁) h2
  have hmxinv_pos : 0 < (μ.mulConvPow m x⁻¹).toReal := by
    have h2 := μ.toReal_mul_le_mulConvPow_add (m - k₂) k₂ 1 x⁻¹
    rw [show m - k₂ + k₂ = m by omega, one_mul] at h2
    exact lt_of_lt_of_le (mul_pos (hret (m - k₂) (by omega)) hk₂) h2
  have hα_lt1 : α < 1 := by
    classical
    have hsum := (μ.mulConvPow m).summable_toReal.sum_le_tsum (insert (1 : G) ({x} : Finset G))
      (fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [Finset.sum_pair hx.symm, tsum_toReal_eq_one] at hsum; linarith
  have h1ma_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  obtain ⟨ν, hν_decomp⟩ := exists_atom_free_decomp (μ.mulConvPow m) hα_pos hα_lt1
  have hν2_pos : 0 < (ν.mulConvPow 2 1).toReal := by
    have hνx : 0 < (ν x).toReal := by
      have h := hν_decomp x
      rw [PMF.pure_apply_of_ne 1 x hx, ENNReal.toReal_zero, mul_zero, zero_add] at h
      exact (mul_pos_iff_of_pos_left h1ma_pos).mp (h ▸ hmx_pos)
    have hνxinv : 0 < (ν x⁻¹).toReal := by
      have h := hν_decomp x⁻¹
      rw [PMF.pure_apply_of_ne 1 x⁻¹ (inv_ne_one.mpr hx), ENNReal.toReal_zero, mul_zero,
        zero_add] at h
      exact (mul_pos_iff_of_pos_left h1ma_pos).mp (h ▸ hmxinv_pos)
    have h := ν.toReal_mul_le_mulConvPow_add 1 1 x x⁻¹
    rw [mulConvPow_one, mul_inv_cancel] at h
    exact lt_of_lt_of_le (mul_pos hνx hνxinv) h
  set rν : ℝ := ν.spectralRadius
  have hrν_pos : 0 < rν := by
    have hν_even (k : ℕ) : ((ν.mulConvPow 2 1).toReal) ^ k ≤ (ν.mulConvPow (2 * k) 1).toReal := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.mul_succ]
        exact (mul_le_mul_of_nonneg_right ih hν2_pos.le).trans
          (by simpa [mul_one] using ν.toReal_mul_le_mulConvPow_add (2 * k) 2 1 1)
    set s0 : ℝ := ((ν.mulConvPow 2 1).toReal) ^ ((2 : ℝ)⁻¹)
    have hs0_pos : 0 < s0 := Real.rpow_pos_of_pos hν2_pos _
    have hfreq : ∃ᶠ n : ℕ in atTop, s0 ≤ ((ν.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹) := by
      rw [frequently_atTop]; intro N; refine ⟨2 * (N + 1), by omega, ?_⟩
      have hpow : s0 ^ (2 * (N + 1)) ≤ (ν.mulConvPow (2 * (N + 1)) 1).toReal := by
        have hs0_sq : s0 ^ 2 = (ν.mulConvPow 2 1).toReal := by
          dsimp only [s0]; rw [← Real.rpow_natCast, ← Real.rpow_mul hν2_pos.le]; norm_num
        rw [pow_mul, hs0_sq]; exact hν_even (N + 1)
      calc s0 = (s0 ^ (2 * (N + 1))) ^ (((2 * (N + 1) : ℕ) : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs0_pos.le,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hs0_pos.le _) hpow (by positivity)
    exact lt_of_lt_of_le hs0_pos (le_limsup_of_frequently_le hfreq
      ν.isBoundedUnder_returnProb_rpow_inv)
  have hbinom (j r : ℕ) (y : G) :
      (μ.mulConvPow (m * j + r) y).toReal =
        ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * α ^ (j - k) * (1 - α) ^ k *
          (((ν.mulConvPow k).mulConv (μ.mulConvPow r)) y).toReal := by
    have hconv : μ.mulConvPow (m * j + r) =
        ((μ.mulConvPow m).mulConvPow j).mulConv (μ.mulConvPow r) := by
      rw [mulConvPow_mul, mulConvPow_add]
    rw [hconv]
    exact toReal_mulConvPow_atom_decomp hν_decomp (μ.mulConvPow r) j y
  have hspec_eq : μ.spectralRadius ^ m = α + (1 - α) * rν :=
    spectralRadius_pow_eq_atom_decomp hap hm_pos hα_pos hα_lt1 hrν_pos
      (fun j ↦ by simpa [mulConvPow_zero, mulConv_pure_one] using hbinom j 0 1)
  set Λ : ℝ := μ.spectralRadius ^ m
  have hΛ_pos : 0 < Λ := pow_pos hlam_pos m
  set p : ℝ := (1 - α) * rν / Λ
  have hp0 : 0 < p := div_pos (mul_pos h1ma_pos hrν_pos) hΛ_pos
  have hp1 : p < 1 := (div_lt_one hΛ_pos).mpr (by linarith [hspec_eq])
  have h1mp : 1 - p = α / Λ := by dsimp only [p]; field_simp; linarith [hspec_eq]
  refine tendsto_of_residue_classes hm_pos fun r hr ↦ ?_
  let q : ℕ → ℝ := fun k ↦ (((ν.mulConvPow k).mulConv (μ.mulConvPow r)) g).toReal
  let b : ℕ → ℝ := fun k ↦ q k / rν ^ k
  have hb_nn (k : ℕ) : 0 ≤ b k := div_nonneg ENNReal.toReal_nonneg (pow_nonneg hrν_pos.le k)
  have hc_pos : 0 < (μ.mulConvPow (2 * m - r) g⁻¹).toReal := by
    have h2 := μ.toReal_mul_le_mulConvPow_add (2 * m - r - kg) kg 1 g⁻¹
    rw [show 2 * m - r - kg + kg = 2 * m - r by omega, one_mul] at h2
    exact lt_of_lt_of_le (mul_pos (hret (2 * m - r - kg) (by omega)) hkg) h2
  have hq_le (k : ℕ) : q k * (μ.mulConvPow (2 * m - r) g⁻¹).toReal ≤
      α ^ 2 * (ν.mulConvPow k 1).toReal +
        2 * α * (1 - α) * (ν.mulConvPow (k + 1) 1).toReal +
        (1 - α) ^ 2 * (ν.mulConvPow (k + 2) 1).toReal := by
    have h1 : q k * (μ.mulConvPow (2 * m - r) g⁻¹).toReal ≤
        (((ν.mulConvPow k).mulConv (μ.mulConvPow (2 * m))) 1).toReal := by
      dsimp only [q]
      rw [toReal_mulConv_apply, toReal_mulConv_apply, ← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun s ↦ ?_)
        (((ν.mulConvPow k).summable_toReal_mulConv (μ.mulConvPow r) g).mul_right _)
        ((ν.mulConvPow k).summable_toReal_mulConv (μ.mulConvPow (2 * m)) 1)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have h := μ.toReal_mul_le_mulConvPow_add r (2 * m - r) (s⁻¹ * g) g⁻¹
      simpa [show r + (2 * m - r) = 2 * m by omega, mul_assoc] using h
    have h2m (z : G) : (μ.mulConvPow (2 * m) z).toReal =
        α ^ 2 * (PMF.pure (1 : G) z).toReal + 2 * α * (1 - α) * (ν z).toReal +
          (1 - α) ^ 2 * (ν.mulConvPow 2 z).toReal := by
      have h := hbinom 2 0 z
      rw [show m * 2 + 0 = 2 * m by omega] at h
      rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [mulConvPow_zero, mulConv_pure_one]
    have hconv2m : (((ν.mulConvPow k).mulConv (μ.mulConvPow (2 * m))) 1).toReal =
        α ^ 2 * (ν.mulConvPow k 1).toReal + 2 * α * (1 - α) * (ν.mulConvPow (k + 1) 1).toReal +
          (1 - α) ^ 2 * (ν.mulConvPow (k + 2) 1).toReal := by
      rw [toReal_mulConv_apply]
      have hpt (s : G) : (ν.mulConvPow k s).toReal * (μ.mulConvPow (2 * m) (s⁻¹ * 1)).toReal =
          α ^ 2 * ((ν.mulConvPow k s).toReal * (PMF.pure (1 : G) (s⁻¹ * 1)).toReal) +
            2 * α * (1 - α) * ((ν.mulConvPow k s).toReal * (ν (s⁻¹ * 1)).toReal) +
            (1 - α) ^ 2 * ((ν.mulConvPow k s).toReal * (ν.mulConvPow 2 (s⁻¹ * 1)).toReal) := by
        rw [h2m]; ring
      have hs1 := ((ν.mulConvPow k).summable_toReal_mulConv (PMF.pure 1) 1).mul_left (α ^ 2)
      have hs2 := ((ν.mulConvPow k).summable_toReal_mulConv ν 1).mul_left (2 * α * (1 - α))
      have hs3 := ((ν.mulConvPow k).summable_toReal_mulConv (ν.mulConvPow 2) 1).mul_left
        ((1 - α) ^ 2)
      simp_rw [hpt]
      rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
        tsum_mul_left, ← toReal_mulConv_apply, ← toReal_mulConv_apply, ← toReal_mulConv_apply,
        mulConv_pure_one, ← mulConvPow_succ, ← mulConvPow_add]
    exact h1.trans_eq hconv2m
  have hb_growth : ∀ ε > 0, ∃ C > 0, ∀ k, b k ≤ C * (1 + ε) ^ k := by
    intro ε hε
    obtain ⟨C₀, hC₀, hbd⟩ := exists_pow_growth_bound_of_spectralRadius ν
      (lt_mul_of_one_lt_right hrν_pos (by linarith : 1 < 1 + ε))
    set u : ℝ := rν * (1 + ε)
    let K_c : ℝ := (μ.mulConvPow (2 * m - r) g⁻¹).toReal⁻¹ * C₀ *
      (α ^ 2 + 2 * α * (1 - α) * u + (1 - α) ^ 2 * u ^ 2)
    have hKc_pos : 0 < K_c := by positivity
    refine ⟨K_c, hKc_pos, fun k ↦ ?_⟩
    have hq_k : q k ≤ K_c * u ^ k := by
      have h1 : q k * (μ.mulConvPow (2 * m - r) g⁻¹).toReal ≤
          (K_c * u ^ k) * (μ.mulConvPow (2 * m - r) g⁻¹).toReal := by
        refine (hq_le k).trans ?_
        have h0 := hbd k; have h1' := hbd (k + 1); have h2' := hbd (k + 2)
        have hc2 : 0 ≤ 2 * α * (1 - α) := by positivity
        have hsum := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left h0 (sq_nonneg α))
          (mul_le_mul_of_nonneg_left h1' hc2))
          (mul_le_mul_of_nonneg_left h2' (sq_nonneg (1 - α)))
        refine hsum.trans_eq ?_
        have hc_ne : (μ.mulConvPow (2 * m - r) g⁻¹).toReal ≠ 0 := hc_pos.ne'
        dsimp only [K_c]; rw [pow_succ, pow_succ]; field_simp; ring
      exact le_of_mul_le_mul_right h1 hc_pos
    dsimp only [b]
    rw [div_le_iff₀ (pow_pos hrν_pos k)]
    exact hq_k.trans_eq (by dsimp only [u]; rw [mul_pow]; ring)
  have hA_eq (j : ℕ) :
      (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k * b k) =
        Λ⁻¹ ^ j * (μ.mulConvPow (m * j + r) g).toReal := by
    rw [hbinom j r g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [b, q]
    rw [h1mp, show p = (1 - α) * rν / Λ from rfl, div_pow, div_pow, mul_pow]
    have hΛpow : Λ ^ (j - k) * Λ ^ k = Λ ^ j := by rw [← pow_add, Nat.sub_add_cancel hkj]
    have h1 : Λ ^ (j - k) ≠ 0 := pow_ne_zero _ hΛ_pos.ne'
    have h2 : Λ ^ k ≠ 0 := pow_ne_zero _ hΛ_pos.ne'
    have h3 : rν ^ k ≠ 0 := pow_ne_zero _ hrν_pos.ne'
    rw [inv_pow, ← hΛpow]; field_simp
  have hA_tend : Tendsto (fun j : ℕ ↦
      (∑ k ∈ Finset.range (j + 1),
        (j.choose k : ℝ) * (1 - p) ^ (j - k) * p ^ k * b k) ^ ((j : ℝ)⁻¹))
      atTop (𝓝 1) := by
    have hbase := (tendsto_mulConvPow_rpow_inv_of_isAperiodic hμ hap g).comp
      (tendsto_atTop_atTop_of_monotone
        (fun a b hab ↦ Nat.add_le_add_right (Nat.mul_le_mul_left m hab) r)
        fun b ↦ ⟨b, le_trans (Nat.le_mul_of_pos_left b hm_pos) (Nat.le_add_right _ _)⟩)
    have hexp : Tendsto (fun j : ℕ ↦ ((m * j + r : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 (m : ℝ)) := by
      have h0 : Tendsto (fun j : ℕ ↦ (m : ℝ) + (r : ℝ) * (j : ℝ)⁻¹) atTop (𝓝 (m : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (m : ℝ))).add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (r : ℝ))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with j hj
      push_cast
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hrpow := hbase.rpow hexp (Or.inl hlam_pos.ne')
    rw [Real.rpow_natCast] at hrpow
    have hmul := hrpow.const_mul Λ⁻¹
    rw [inv_mul_cancel₀ hΛ_pos.ne'] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    dsimp only [Function.comp]
    rw [hA_eq j, Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hΛ_pos.le) j) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast Λ⁻¹ j, ← Real.rpow_mul (inv_nonneg.mpr hΛ_pos.le),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
      ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 2
    have hne : ((m * j + r : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.add_pos_left (Nat.mul_pos hm_pos hj) r).ne'
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hconc := (tendsto_binomial_weighted_succ_div hp0 hp1 hb_nn hb_growth hA_tend).const_mul Λ
  rw [mul_one] at hconc
  refine hconc.congr fun j ↦ ?_
  rw [hA_eq (j + 1), hA_eq j, show m * (j + 1) + r = m * j + r + m by ring, pow_succ']
  have h1 : Λ⁻¹ ^ j ≠ 0 := pow_ne_zero _ (inv_ne_zero hΛ_pos.ne')
  have h2 : Λ ≠ 0 := hΛ_pos.ne'
  field_simp

/-- **Gerl's Fundamental Theorem** (arbitrary target `g : G`): if `μ : PMF G` is non-degenerate
and aperiodic, then
`(μ.mulConvPow (n + 1) g).toReal / (μ.mulConvPow n g).toReal → μ.spectralRadius`. -/
theorem tendsto_mulConvPow_succ_div_of_isAperiodic {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic) (g : G) :
    Tendsto (fun n : ℕ ↦ (μ.mulConvPow (n + 1) g).toReal / (μ.mulConvPow n g).toReal)
      atTop (𝓝 μ.spectralRadius) := by
  by_cases htriv : ∀ x : G, x = 1
  · have : Subsingleton G := ⟨fun a b ↦ by rw [htriv a, htriv b]⟩
    have hone (ν : PMF G) (y : G) : (ν y).toReal = 1 := by
      have h : ν y = 1 := by
        rw [← ν.tsum_coe, tsum_eq_single y fun z hz ↦ (hz (Subsingleton.elim z y)).elim]
      rw [h, ENNReal.toReal_one]
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hspec : μ.spectralRadius = 1 := by
      rw [spectralRadius_def]
      simp [hone]
    rw [hspec]
    exact hconst.congr fun n ↦ by rw [hone, hone, div_one]
  · push Not at htriv
    rcases htriv with ⟨x, hx⟩
    rcases isAperiodic_iff_toReal.mp hap with ⟨n₀, _, hret⟩
    obtain ⟨k₁, _, hk₁⟩ := hμ.exists_pos_toReal_mulConvPow x
    obtain ⟨k₂, _, hk₂⟩ := hμ.exists_pos_toReal_mulConvPow x⁻¹
    obtain ⟨kg, _, hkg⟩ := hμ.exists_pos_toReal_mulConvPow g⁻¹
    let m : ℕ := n₀ + k₁ + k₂ + kg + 1
    have hm := tendsto_mulConvPow_add_m_div hμ hap hx g hret hk₁ hk₂ hkg le_rfl
    have hm1 := tendsto_mulConvPow_add_m_div hμ hap hx g hret hk₁ hk₂ hkg (Nat.le_succ m)
    have hlam_pos : 0 < μ.spectralRadius := spectralRadius_pos_of_isNonDegenerate hμ
    have hdiv := hm1.div hm (pow_ne_zero m hlam_pos.ne')
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero m hlam_pos.ne')] at hdiv
    rw [← tendsto_add_atTop_iff_nat m]
    refine hdiv.congr' ?_
    filter_upwards [eventually_pos_mulConvPow_of_isAperiodic hμ hap g] with n hn
    have hne : (μ.mulConvPow n g).toReal ≠ 0 := hn.ne'
    change ((μ.mulConvPow (n + (m + 1)) g).toReal / (μ.mulConvPow n g).toReal) /
        ((μ.mulConvPow (n + m) g).toReal / (μ.mulConvPow n g).toReal) = _
    rw [show n + (m + 1) = n + m + 1 by omega]
    field_simp

/-- **Gerl's Fundamental Theorem** (return probabilities at `1 : G`): if `μ : PMF G` is
non-degenerate and aperiodic, then
`(μ.mulConvPow (n + 1) 1).toReal / (μ.mulConvPow n 1).toReal → μ.spectralRadius`. -/
theorem tendsto_returnProb_succ_div_of_isAperiodic {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic) :
    Tendsto (fun n : ℕ ↦ (μ.mulConvPow (n + 1) 1).toReal / (μ.mulConvPow n 1).toReal)
      atTop (𝓝 μ.spectralRadius) :=
  tendsto_mulConvPow_succ_div_of_isAperiodic hμ hap 1

/-- **Multi-step ratio limit**: if `μ : PMF G` is non-degenerate and aperiodic, then for every
`g : G` and `k : ℕ`,
`(μ.mulConvPow (n + k) g).toReal / (μ.mulConvPow n g).toReal → μ.spectralRadius ^ k`. -/
theorem tendsto_mulConvPow_add_div_of_isAperiodic {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic) (g : G) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (μ.mulConvPow (n + k) g).toReal / (μ.mulConvPow n g).toReal)
      atTop (𝓝 (μ.spectralRadius ^ k))
  | 0 => by
    rw [pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_pos_mulConvPow_of_isAperiodic hμ hap g] with n hn
    simp [hn.ne']
  | k + 1 => by
    have ih := tendsto_mulConvPow_add_div_of_isAperiodic hμ hap g k
    have hsucc := (tendsto_mulConvPow_succ_div_of_isAperiodic hμ hap g).comp
      (tendsto_add_atTop_nat k)
    have hmul := hsucc.mul ih
    rw [← pow_succ'] at hmul
    refine hmul.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat k).eventually
      (eventually_pos_mulConvPow_of_isAperiodic hμ hap g)] with n hn
    change ((μ.mulConvPow (n + k + 1) g).toReal / (μ.mulConvPow (n + k) g).toReal) *
        ((μ.mulConvPow (n + k) g).toReal / (μ.mulConvPow n g).toReal) = _
    rw [div_mul_div_cancel₀ hn.ne', Nat.add_assoc]

end GerlFundamentalTheorem

/-! ### 3. Lazy-Walk Preservation and Non-Degenerate `[Nontrivial]` Witnesses -/

section Witnesses

variable {G : Type*} [Group G]

/-- Passing to the lazy walk preserves non-degeneracy. -/
theorem isNonDegenerate_lazyWalk {μ : PMF G} (hμ : μ.IsNonDegenerate) :
    (lazyWalk μ).IsNonDegenerate := by
  rw [isNonDegenerate_iff, eq_top_iff, ← isNonDegenerate_iff.mp hμ]
  refine Subsemigroup.closure_mono fun g hg ↦ ?_
  rw [← PMF.toReal_apply_pos_iff] at hg ⊢
  rw [toReal_lazyWalk_apply]
  have h1 : 0 ≤ (PMF.pure (1 : G) g).toReal := ENNReal.toReal_nonneg
  linarith

/-- The lazy walk `lazyWalk μ` is aperiodic for every `μ : PMF G`. -/
theorem isAperiodic_lazyWalk (μ : PMF G) : (lazyWalk μ).IsAperiodic := by
  rw [isAperiodic_iff_toReal]
  have h1_pos : 0 < (lazyWalk μ 1).toReal := by
    rw [toReal_lazyWalk_apply, PMF.pure_apply_self, ENNReal.toReal_one]
    linarith [ENNReal.toReal_nonneg (a := μ 1)]
  refine ⟨1, le_rfl, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rwa [mulConvPow_one]
  | succ k _ ih =>
    have hmul := (lazyWalk μ).toReal_mul_le_mulConvPow_add k 1 1 1
    rw [mulConvPow_one, mul_one] at hmul
    exact lt_of_lt_of_le (mul_pos ih h1_pos) hmul

/-- Positive `[Nontrivial]` witness: `lazyWalk intSimpleWalk` is non-degenerate on
`Multiplicative ℤ`. -/
theorem isNonDegenerate_lazyWalk_intSimpleWalk : (lazyWalk intSimpleWalk).IsNonDegenerate :=
  isNonDegenerate_lazyWalk isNonDegenerate_intSimpleWalk

/-- Positive `[Nontrivial]` witness: `lazyWalk intSimpleWalk` is aperiodic on
`Multiplicative ℤ`. -/
theorem isAperiodic_lazyWalk_intSimpleWalk : (lazyWalk intSimpleWalk).IsAperiodic :=
  isAperiodic_lazyWalk intSimpleWalk

/-- Positive `[Nontrivial]` witness for Gerl's fundamental theorem on `Multiplicative ℤ`:
the consecutive return-probability ratios of `lazyWalk intSimpleWalk` converge to its spectral
radius. -/
theorem tendsto_returnProb_succ_div_lazyWalk_intSimpleWalk :
    Tendsto (fun n : ℕ ↦ ((lazyWalk intSimpleWalk).mulConvPow (n + 1) 1).toReal /
        ((lazyWalk intSimpleWalk).mulConvPow n 1).toReal)
      atTop (𝓝 (lazyWalk intSimpleWalk).spectralRadius) :=
  tendsto_returnProb_succ_div_of_isAperiodic isNonDegenerate_lazyWalk_intSimpleWalk
    isAperiodic_lazyWalk_intSimpleWalk

private lemma intSimpleWalk_mulConvPow_parity :
    ∀ (n : ℕ) (x : Multiplicative ℤ), intSimpleWalk.mulConvPow n x ≠ 0 →
      Even (Multiplicative.toAdd x + (n : ℤ))
  | 0, x, hx => by
    rw [mulConvPow_zero] at hx
    have hx1 : x = 1 := by
      by_contra hne; exact hx (PMF.pure_apply_of_ne 1 x hne)
    subst hx1; simp
  | n + 1, x, hx => by
    have hmem : x ∈ (intSimpleWalk.mulConvPow (n + 1)).support :=
      (PMF.mem_support_iff _ _).mpr hx
    rw [mulConvPow_succ, support_mulConv] at hmem
    rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, rfl⟩
    have iha := intSimpleWalk_mulConvPow_parity n a ((PMF.mem_support_iff _ _).mp ha)
    have hb_pos : 0 < (intSimpleWalk b).toReal := (intSimpleWalk.toReal_apply_pos_iff b).mpr hb
    rw [toReal_intSimpleWalk_apply] at hb_pos
    split_ifs at hb_pos with hb_cases
    · have hb_even : Even (Multiplicative.toAdd b + 1) := by
        rcases hb_cases with rfl | rfl
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
      have heq : Multiplicative.toAdd (a * b) + ((n + 1 : ℕ) : ℤ) =
          (Multiplicative.toAdd a + (n : ℤ)) + (Multiplicative.toAdd b + 1) := by
        rw [toAdd_mul]; push_cast; ring
      rw [heq]
      exact iha.add hb_even
    · exact absurd hb_pos (lt_irrefl 0)

private lemma intSimpleWalk_mulConvPow_odd_one (k : ℕ) :
    (intSimpleWalk.mulConvPow (2 * k + 1) 1).toReal = 0 := by
  have hzero : intSimpleWalk.mulConvPow (2 * k + 1) 1 = 0 := by
    by_contra hne
    have hev := intSimpleWalk_mulConvPow_parity (2 * k + 1) 1 hne
    rcases hev with ⟨r, hr⟩
    simp only [toAdd_one, zero_add] at hr
    omega
  rw [hzero, ENNReal.toReal_zero]

/-- Negative `[Nontrivial]` witness: `intSimpleWalk` on `Multiplicative ℤ` is not aperiodic. -/
theorem not_isAperiodic_intSimpleWalk : ¬ intSimpleWalk.IsAperiodic := by
  rw [isAperiodic_iff_toReal]
  rintro ⟨n₀, _, hret⟩
  have hpos := hret (2 * n₀ + 1) (by omega)
  rw [intSimpleWalk_mulConvPow_odd_one n₀] at hpos
  exact lt_irrefl 0 hpos

/-- Hypothesis-sharpness witness on `[Nontrivial]` `Multiplicative ℤ`: dropping aperiodicity
breaks Gerl's fundamental theorem, since `intSimpleWalk` is non-degenerate with strictly positive
spectral radius while its odd-step return probabilities vanish identically. -/
theorem not_tendsto_returnProb_succ_div_intSimpleWalk :
    ¬ Tendsto (fun n : ℕ ↦ (intSimpleWalk.mulConvPow (n + 1) 1).toReal /
        (intSimpleWalk.mulConvPow n 1).toReal)
      atTop (𝓝 intSimpleWalk.spectralRadius) := by
  intro htend
  have heven_pos (k : ℕ) : 0 < (intSimpleWalk.mulConvPow (2 * k) 1).toReal := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : 0 < (intSimpleWalk.mulConvPow 2 1).toReal := by
        have h := intSimpleWalk.toReal_mul_le_mulConvPow_add 1 1
          (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1 : ℤ))
        rw [mulConvPow_one, ← ofAdd_add] at h
        have h1 : (intSimpleWalk (Multiplicative.ofAdd (1 : ℤ))).toReal = 1 / 2 := by simp
        have h2' : (intSimpleWalk (Multiplicative.ofAdd (-1 : ℤ))).toReal = 1 / 2 := by
          rw [toReal_intSimpleWalk_apply]
          split_ifs with hcond
          · rfl
          · exact absurd (Or.inr rfl) hcond
        have h0 : Multiplicative.ofAdd ((1 : ℤ) + (-1 : ℤ)) = (1 : Multiplicative ℤ) := by
          norm_num
        rw [h1, h2', h0] at h
        linarith
      have hmul := intSimpleWalk.toReal_mul_le_mulConvPow_add (2 * k) 2 1 1
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, mul_one] at hmul
      exact lt_of_lt_of_le (mul_pos ih h2) hmul
  have hsub := htend.comp (tendsto_atTop_atTop_of_monotone
    (fun a b hab ↦ Nat.mul_le_mul_left 2 hab) fun b ↦ ⟨b, by omega⟩)
  have hzero : Tendsto (fun k : ℕ ↦ (intSimpleWalk.mulConvPow (2 * k + 1) 1).toReal /
      (intSimpleWalk.mulConvPow (2 * k) 1).toReal) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [intSimpleWalk_mulConvPow_odd_one k, zero_div]
  have heq : intSimpleWalk.spectralRadius = 0 := tendsto_nhds_unique hsub hzero
  have hpos : 0 < intSimpleWalk.spectralRadius :=
    spectralRadius_pos_of_isNonDegenerate isNonDegenerate_intSimpleWalk
  linarith [heven_pos 0]

end Witnesses

end PMF

end
