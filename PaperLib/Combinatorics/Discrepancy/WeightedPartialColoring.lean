module

public import PaperLib.Combinatorics.Discrepancy.WeightedColoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Paired-Coordinate Weighted Partial Coloring and Sparse $\ell_1$-Matrix $\ell_\infty$ Approximation

This module builds on `PaperLib.Combinatorics.Discrepancy.WeightedColoring` to prove:

1. **Weighted signed sum convenience wrapper (`Discrepancy.weightedSignSum`,
   `Discrepancy.sum_exp_mul_weightedSignSum_le`)**: thin specialization of
   `Discrepancy.weightedSum` and `Discrepancy.sum_exp_mul_weightedSum_signVecOfBool_le` to
   Rademacher sign vectors $\sigma(b) : \alpha \to \{1, -1\}$.
2. **Paired-coordinate balanced partial coloring (`Discrepancy.exists_paired_partial_coloring`)**:
   for $n \ge 200$ and rows $v_i \in \mathbb{R}^n$ with $\|v_i\|_2 \le \sigma$, existence of
   $\eta \in \{-1, 0, 1\}^n$ with $\ge \lfloor n / 25 \rfloor$ entries equal to $-1$ and
   $\ge \lfloor n / 25 \rfloor$ equal to $1$, and $|\langle v_i, \eta \rangle| \le 20 \sigma
   \sqrt{1 + \max(0, \log(M / n))}$.
3. **Sparse $\ell_1$-matrix $\ell_\infty$ approximation
   (`Discrepancy.exists_sparse_l1_approx_linf`)**: universal constant $C > 0$ such that any
   $M \times N$ matrix $A$ with $|A_{i,k}| \le 1$, $x \in \mathbb{R}^N$, and $m \ge 1$ admits
   an $m$-sparse $y$ with $\|A(x - y)\|_\infty \le C \|x\|_1 m^{-1/2}
   \sqrt{1 + \max(0, \log(M / m))}$, plus impossibility at $m = 0$ and $2 \times 2$ sharpness.
-/

public section

namespace Discrepancy

/-! ### Section 1: Weighted Rademacher Signed Sum Wrapper -/

section WeightedSignSum

variable {α : Type*}

/-- Weighted Rademacher signed sum $\sum_{v \in S} w_v \sigma(b)_v$ on $S \subseteq \alpha$. -/
@[expose] noncomputable def weightedSignSum (S : Finset α) (w : α → ℝ) (b : α → Bool) : ℝ :=
  weightedSum S w (signVecOfBool b)

/-- Explicit function-level formula for `Discrepancy.weightedSignSum`. -/
lemma weightedSignSum_def (S : Finset α) (w : α → ℝ) :
    weightedSignSum S w = fun b ↦ ∑ v ∈ S, w v * signVecOfBool b v := by
  ext b; exact weightedSum_apply S w (signVecOfBool b)

/-- Pointwise evaluation of `Discrepancy.weightedSignSum`. -/
@[simp, grind =] lemma weightedSignSum_apply (S : Finset α) (w : α → ℝ) (b : α → Bool) :
    weightedSignSum S w b = ∑ v ∈ S, w v * signVecOfBool b v :=
  weightedSum_apply S w (signVecOfBool b)

/-- Sub-Gaussian weighted Rademacher MGF bound in terms of `Discrepancy.weightedSignSum`. -/
theorem sum_exp_mul_weightedSignSum_le [Fintype α] [DecidableEq α] (S : Finset α) (w : α → ℝ)
    (t : ℝ) :
    (∑ b : α → Bool, Real.exp (t * weightedSignSum S w b)) ≤
      (2 : ℝ) ^ Fintype.card α * Real.exp ((∑ v ∈ S, w v ^ 2) * t ^ 2 / 2) := by
  simpa only [weightedSignSum_apply, weightedSum_apply] using
    sum_exp_mul_weightedSum_signVecOfBool_le S w t

end WeightedSignSum

/-! ### Section 2: Paired-Coordinate Balanced Partial Coloring -/

section PairedPartialColoring

private def pairIdx {n : ℕ} (p : Fin (n / 2) × Fin 2) : Fin n :=
  ⟨2 * p.1.1 + p.2.1, by have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩

private lemma pairIdx_injective {n : ℕ} : Function.Injective (pairIdx (n := n)) := by
  intro p₁ p₂ h; have h1 := congrArg Fin.val h; dsimp only [pairIdx] at h1
  have h2 := p₁.2.isLt; have h3 := p₂.2.isLt; ext <;> omega

private def pairSignVec {n : ℕ} (b : Fin (n / 2) → Bool) (k : Fin n) : ℝ :=
  if hk : k.1 < 2 * (n / 2) then
    if k.1 % 2 = 0 then signVecOfBool b ⟨k.1 / 2, by omega⟩
    else -signVecOfBool b ⟨k.1 / 2, by omega⟩
  else 0

private lemma pairSignVec_even {n : ℕ} (b : Fin (n / 2) → Bool) (j : Fin (n / 2)) :
    pairSignVec b ⟨2 * j.1, by omega⟩ = signVecOfBool b j := by
  simp [pairSignVec, show 2 * j.1 < 2 * (n / 2) by omega, show (2 * j.1) % 2 = 0 by omega,
    show (2 * j.1) / 2 = j.1 by omega]

private lemma pairSignVec_odd {n : ℕ} (b : Fin (n / 2) → Bool) (j : Fin (n / 2)) :
    pairSignVec b ⟨2 * j.1 + 1, by omega⟩ = -signVecOfBool b j := by
  simp [pairSignVec, show 2 * j.1 + 1 < 2 * (n / 2) by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]

private lemma sum_mul_pairSignVec {n : ℕ} (u : Fin n → ℝ) (b : Fin (n / 2) → Bool) :
    ∑ k : Fin n, u k * pairSignVec b k =
      ∑ j : Fin (n / 2), (u ⟨2 * j.1, by omega⟩ - u ⟨2 * j.1 +
        1, by omega⟩) * signVecOfBool b j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < 2 * (n / 2))]
  have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬k.1 < 2 * (n / 2)),
      u k * pairSignVec b k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [pairSignVec, (Finset.mem_filter.mp hk).2]
  rw [htail, add_zero]
  have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < 2 * (n / 2)),
        u k * pairSignVec b k =
          ∑ p : Fin (n / 2) × Fin 2, u (pairIdx p) * pairSignVec b (pairIdx p) := by
    refine (Finset.sum_bij (fun p _ ↦ pairIdx p)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [pairIdx]; have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩)
      (fun _ _ _ _ h ↦ pairIdx_injective h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hklt : k.1 < 2 * (n / 2) := (Finset.mem_filter.mp hk).2
    refine ⟨(⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩), Finset.mem_univ _, ?_⟩
    ext; dsimp only [pairIdx]; omega
  rw [hbij, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Fin.sum_univ_two]; simp only [pairIdx, Fin.val_zero, add_zero, Fin.val_one,
      pairSignVec_even, pairSignVec_odd]; ring

private lemma pairDiff_sq_sum_le {n : ℕ} (u : Fin n → ℝ) :
    ∑ j : Fin (n / 2), (u ⟨2 * j.1, by omega⟩ - u ⟨2 * j.1 + 1, by omega⟩) ^ 2 ≤
      2 * ∑ k : Fin n, u k ^ 2 := by
  have hsum_le : ∑ j : Fin (n / 2), (u ⟨2 * j.1, by omega⟩ - u ⟨2 * j.1 + 1, by omega⟩) ^ 2 ≤
      2 * ∑ j : Fin (n / 2), (u ⟨2 * j.1, by omega⟩ ^ 2 + u ⟨2 * j.1 + 1, by omega⟩ ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
      nlinarith [sq_nonneg (u ⟨2 * j.1, by omega⟩ + u ⟨2 * j.1 + 1, by omega⟩)]
  have hsub : ∑ j : Fin (n / 2), (u ⟨2 * j.1, by omega⟩ ^ 2 + u ⟨2 * j.1 + 1, by omega⟩ ^ 2) ≤
      ∑ k : Fin n, u k ^ 2 := by
    have hprod : ∑ j : Fin (n / 2), (u ⟨2 * j.1, by omega⟩ ^ 2 + u ⟨2 * j.1 + 1, by omega⟩ ^ 2) =
        ∑ p : Fin (n / 2) × Fin 2, u (pairIdx p) ^ 2 := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.sum_univ_two]; rfl
    rw [hprod, ← Finset.sum_image (f := fun k : Fin n ↦ u k ^ 2)
      (fun _ _ _ _ h ↦ pairIdx_injective h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  linarith

private lemma paired_entropy_budget_le (n M : ℕ) (hn : 200 ≤ n) :
    (M : ℝ) * (6 * Real.exp (-50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ)))))) ≤
      3 * ((n / 2 : ℕ) : ℝ) / 25 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm'_lb : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hdivr : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hexp50 : 6 * Real.exp (-50) ≤ (1 / 25 : ℝ) := by
    have h250 : (150 : ℝ) < Real.exp 50 := by
      have h2_lt := pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide : 50 ≠ 0)
      rw [← Real.exp_nat_mul] at h2_lt; norm_num at h2_lt; linarith
    rw [Real.exp_neg]; linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 150) h250]
  by_cases hM0 : M = 0
  · rw [hM0]; simp only [Nat.cast_zero, zero_mul]; positivity
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    have hMn_le : (M : ℝ) * Real.exp (-50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))))) ≤
        (n : ℝ) * Real.exp (-50) := by
      by_cases hMn : (M : ℝ) ≤ (n : ℝ)
      · exact mul_le_mul hMn (Real.exp_le_exp.mpr
          (by linarith [le_max_left 0 (Real.log ((M : ℝ) / (n : ℝ)))]))
            (Real.exp_pos _).le (by positivity)
      · have hratio : 1 < (M : ℝ) / (n : ℝ) := (one_lt_div hn_pos).mpr (lt_of_not_ge hMn)
        have hlog_nn := Real.log_nonneg hratio.le
        have hexp_log : Real.exp (-50 * Real.log ((M : ℝ) / (n : ℝ))) ≤ (n : ℝ) / (M : ℝ) := by
          have h1 := Real.exp_le_exp.mpr (by linarith : -50 * Real.log ((M : ℝ) / (n : ℝ)) ≤
            -Real.log ((M : ℝ) / (n : ℝ)))
          rwa [Real.exp_neg, Real.exp_log (div_pos hM_pos hn_pos), inv_div] at h1
        rw [show Real.exp (-50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))))) =
            Real.exp (-50) * Real.exp (-50 * Real.log ((M : ℝ) / (n : ℝ))) by
          rw [max_eq_right hlog_nn, ← Real.exp_add]; congr 1; ring]
        calc (M : ℝ) * (Real.exp (-50) * Real.exp (-50 * Real.log ((M : ℝ) / (n : ℝ))))
            ≤ (M : ℝ) * (Real.exp (-50) * ((n : ℝ) / (M : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_log (Real.exp_pos _).le) hM_pos.le
          _ = (n : ℝ) * Real.exp (-50) := by field_simp [hM_pos.ne']
    calc (M : ℝ) * (6 * Real.exp (-50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))))))
        ≤ 6 * ((n : ℝ) * Real.exp (-50)) := by linarith
      _ ≤ (1 / 25 : ℝ) * (n : ℝ) := by linarith [mul_le_mul_of_nonneg_right hexp50 hn_pos.le]
      _ ≤ 3 * ((n / 2 : ℕ) : ℝ) / 25 := by linarith

/-- **Paired-coordinate balanced partial-coloring theorem**: given $n \ge 200$, $M \in \mathbb{N}$,
row vectors $v_0, \dots, v_{M-1} \in \mathbb{R}^n$, and $\sigma > 0$ with
$\sum_{k=0}^{n-1} v_{i,k}^2 \le \sigma^2$, there exists $\eta : \mathrm{Fin}\,n \to \mathbb{R}$
taking values in $\{-1, 0, 1\}$ with at least $\lfloor n / 25 \rfloor$ entries equal to $-1$ and
at least $\lfloor n / 25 \rfloor$ equal to $1$, such that
$|\sum_{k=0}^{n-1} v_{i,k} \eta_k| \le 20 \sigma \sqrt{1 + \max(0, \log(M / n))}$ for all $i$. -/
theorem exists_paired_partial_coloring {n M : ℕ} (hn : 200 ≤ n) (v : Fin M → Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hv : ∀ i : Fin M, ∑ k : Fin n, v i k ^ 2 ≤ σ ^ 2) :
    ∃ η : Fin n → ℝ, (∀ k : Fin n, η k ∈ ({-1, 0, 1} : Set ℝ)) ∧
      n / 25 ≤ (Finset.univ.filter fun k : Fin n ↦ η k = -1).card ∧
      n / 25 ≤ (Finset.univ.filter fun k : Fin n ↦ η k = 1).card ∧
      ∀ i : Fin M, |∑ k : Fin n, v i k * η k| ≤
        20 * σ * √(1 + max 0 (Real.log ((M : ℝ) / (n : ℝ)))) := by
  classical
  set m' : ℕ := n / 2
  let w : Fin M → Fin m' → ℝ := fun i j ↦ v i ⟨2 * j.1, by omega⟩ - v i ⟨2 * j.1 + 1, by omega⟩
  let Δ : ℝ := 20 * σ * √(1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))))
  have hlog_ge1 : 1 ≤ 1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))) :=
    le_add_of_nonneg_right (le_max_left 0 _)
  have hΔ_pos : 0 < Δ := by positivity
  let Ipos : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ 0 < ∑ j : Fin m', w i j ^ 2
  let F : ∀ _i : Ipos, (Fin m' → Bool) → ℤ :=
    fun i b ↦ weightedDiscrepancyBucket Finset.univ (w i.1) Δ (signVecOfBool b)
  let jointMap : (Fin m' → Bool) → (Ipos → ℤ) := fun b i ↦ F i b
  have hH_le : uniformEntropy jointMap ≤ 3 * (m' : ℝ) / 25 := by
    have hterm_le : ∀ i : Ipos, uniformEntropy (F i) ≤
        6 * Real.exp (-50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))))) := fun i ↦ by
      have hi_pos : 0 < ∑ j : Fin m', w i.1 j ^ 2 := (Finset.mem_filter.mp i.2).2
      have hsqrt_le : √(∑ j : Fin m', w i.1 j ^ 2) ≤ √2 * σ := by
        calc √(∑ j : Fin m', w i.1 j ^ 2) ≤ √(2 * σ ^ 2) := Real.sqrt_le_sqrt
              ((pairDiff_sq_sum_le (v i.1)).trans (mul_le_mul_of_nonneg_left (hv i.1) zero_le_two))
          _ = √2 * σ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
      set lam₀ : ℝ := Δ / (√2 * σ)
      have hlam₀_eq : lam₀ = 10 * √2 * √(1 + max 0 (Real.log ((M : ℝ) / (n : ℝ)))) := by
        dsimp only [lam₀, Δ]; have hsqrt2_sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
        field_simp [hσ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']; nlinarith [hsqrt2_sq]
      have hlam₀_ge2 : 2 ≤ lam₀ := by
        rw [hlam₀_eq]
        have h1 : 1 ≤ √2 := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
        have h2 : 1 ≤ √(1 + max 0 (Real.log ((M : ℝ) / (n : ℝ)))) :=
          Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hlog_ge1)
        nlinarith
      have hanti := partialColoringGauge_antitoneOn (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr (div_pos hΔ_pos (Real.sqrt_pos.mpr hi_pos)))
        (div_le_div_of_nonneg_left hΔ_pos.le (Real.sqrt_pos.mpr hi_pos) hsqrt_le)
      have hlam₀_sq : -lam₀ ^ 2 / 4 = -50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ)))) := by
        rw [hlam₀_eq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by linarith)]; ring
      have hgauge_le : partialColoringGauge (Δ / √(∑ j : Fin m', w i.1 j ^ 2)) ≤
          10 * Real.exp (-50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))))) :=
        hanti.trans_eq ((partialColoringGauge_of_two_le hlam₀_ge2).trans (by rw [hlam₀_sq]))
      have hent := uniformEntropy_weightedDiscrepancyBucket_le hi_pos hΔ_pos
      change uniformEntropy (F i) ≤ (3 / 5) * partialColoringGauge (Δ / √(∑ j, w i.1 j ^ 2)) at hent
      linarith
    have hcard_le : Ipos.card ≤ M :=
      (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin M)
    calc uniformEntropy jointMap ≤ ∑ i : Ipos, uniformEntropy (F i) := uniformEntropy_pi_le F
      _ ≤ ∑ _i : Ipos, 6 * Real.exp (-50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))))) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ ≤ (M : ℝ) * (6 * Real.exp (-50 * (1 + max 0 (Real.log ((M : ℝ) / (n : ℝ)))))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ ≤ 3 * (m' : ℝ) / 25 := paired_entropy_budget_le n M hn
  obtain ⟨y, hy⟩ := exists_card_fiber_ge_mul_exp_neg_uniformEntropy jointMap
  let Fib : Finset (Fin m' → Bool) := Finset.univ.filter fun b ↦ jointMap b = y
  have hFib_ge : (2 : ℝ) ^ m' * Real.exp (-3 * (m' : ℝ) / 25) ≤ (Fib.card : ℝ) := by
    have hcard_dom : (Fintype.card (Fin m' → Bool) : ℝ) = (2 : ℝ) ^ m' := by simp
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by positivity)).trans (hcard_dom ▸ hy)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (by positivity) (Real.exp_pos _)).trans_le hFib_ge))
  let Ball : Finset (Fin m' → Bool) :=
    Finset.univ.filter fun b : Fin m' → Bool ↦ (hammingDist b b₀ : ℝ) < (m' : ℝ) / 10
  have hBall_lt : (Ball.card : ℝ) < (Fib.card : ℝ) := by
    have hcb := card_hammingBall_lt_div_ten b₀
    rw [Fintype.card_fin] at hcb; exact hcb.trans_le hFib_ge
  obtain ⟨b₁, hb₁Fib, hb₁notBall⟩ := Finset.not_subset.mp fun hsub ↦
    not_le_of_gt (Nat.cast_lt.mp hBall_lt) (Finset.card_le_card hsub)
  have hdist_ge : (m' : ℝ) / 10 ≤ (hammingDist b₁ b₀ : ℝ) := by
    simpa only [Ball, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hb₁notBall
  have hcard_ge_n25 : n / 25 ≤ hammingDist b₁ b₀ := by
    have hdiv25 : ((n / 25 : ℕ) : ℝ) * 25 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 25
    have hdiv : (n : ℝ) ≤ 2 * (m' : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * m' + 1)
    have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Nat.cast_le (α := ℝ).mp (by linarith [hdist_ge])
  let η : Fin n → ℝ := fun k ↦ (pairSignVec b₁ k - pairSignVec b₀ k) / 2
  have hη_mem : ∀ k : Fin n, η k ∈ ({-1, 0, 1} : Set ℝ) := fun k ↦ by
    dsimp only [η, pairSignVec]; split_ifs <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    · by_cases h1 : b₁ ⟨k.1 / 2, by omega⟩ <;> by_cases h0 : b₀ ⟨k.1 / 2, by omega⟩ <;>
        simp [h1, h0, signVecOfBool_apply]
      norm_num
    · by_cases h1 : b₁ ⟨k.1 / 2, by omega⟩ <;> by_cases h0 : b₀ ⟨k.1 / 2, by omega⟩ <;>
        simp [h1, h0, signVecOfBool_apply]
      norm_num
    · norm_num
  let diffIdx : Finset (Fin m') := Finset.univ.filter fun j : Fin m' ↦ b₁ j ≠ b₀ j
  have hdiff_card : diffIdx.card = hammingDist b₁ b₀ := rfl
  let mapNeg : Fin m' → Fin n :=
    fun j ↦ if b₁ j then ⟨2 * j.1 + 1, by omega⟩ else ⟨2 * j.1, by omega⟩
  let mapPos : Fin m' → Fin n :=
    fun j ↦ if b₁ j then ⟨2 * j.1, by omega⟩ else ⟨2 * j.1 + 1, by omega⟩
  have hcard_target : ∀ (f : Fin m' → Fin n) (val : ℝ), Function.Injective f →
      (∀ j, b₁ j ≠ b₀ j → η (f j) = val) →
      n / 25 ≤ (Finset.univ.filter fun k : Fin n ↦ η k = val).card := fun f val hinj hval ↦ by
    refine hcard_ge_n25.trans ?_; rw [← hdiff_card, ← Finset.card_image_of_injective diffIdx hinj]
    refine Finset.card_le_card fun k hk ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval j (Finset.mem_filter.mp hj).2⟩
  have hneg_card : n / 25 ≤ (Finset.univ.filter fun k : Fin n ↦ η k = -1).card :=
    hcard_target mapNeg (-1) (fun j₁ j₂ h ↦ by
      have h1 := congrArg Fin.val h
      by_cases hb1 : b₁ j₁ <;> by_cases hb2 : b₁ j₂ <;> simp [mapNeg, hb1,
        hb2] at h1 <;> ext <;> omega)
      (fun j hne ↦ by dsimp only [η, mapNeg]; cases hb1 : b₁ j <;> cases hb0 : b₀ j <;>
        simp_all [pairSignVec_even, pairSignVec_odd, signVecOfBool_apply] <;> norm_num)
  have hpos_card : n / 25 ≤ (Finset.univ.filter fun k : Fin n ↦ η k = 1).card :=
    hcard_target mapPos 1 (fun j₁ j₂ h ↦ by
      have h1 := congrArg Fin.val h
      by_cases hb1 : b₁ j₁ <;> by_cases hb2 : b₁ j₂ <;> simp [mapPos, hb1,
        hb2] at h1 <;> ext <;> omega)
      (fun j hne ↦ by dsimp only [η, mapPos]; cases hb1 : b₁ j <;> cases hb0 : b₀ j <;>
        simp_all [pairSignVec_even, pairSignVec_odd, signVecOfBool_apply])
  refine ⟨η, hη_mem, hneg_card, hpos_card, fun i ↦ ?_⟩
  have hsum_eq : ∑ k : Fin n, v i k * η k =
      weightedSum Finset.univ (w i) (fun j ↦ (signVecOfBool b₁ j - signVecOfBool b₀ j) / 2) := by
    have hlin : ∑ k : Fin n, v i k * η k =
        ((∑ k : Fin n, v i k * pairSignVec b₁ k) - ∑ k : Fin n, v i k * pairSignVec b₀ k) / 2 := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [η]; ring
    rw [hlin, sum_mul_pairSignVec (v i) b₁, sum_mul_pairSignVec (v i) b₀,
      ← Finset.sum_sub_distrib, Finset.sum_div, weightedSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
  rw [hsum_eq]
  by_cases hi : i ∈ Ipos
  · exact abs_half_sub_weightedSum_le_of_weightedDiscrepancyBucket_eq hΔ_pos
      ((congr_fun (Finset.mem_filter.mp hb₁Fib).2 ⟨i, hi⟩).trans
        (congr_fun (Finset.mem_filter.mp hb₀).2 ⟨i, hi⟩).symm)
  · have hsum0 : ∑ j : Fin m', (w i j) ^ 2 = 0 := le_antisymm
      (le_of_not_gt (by simpa [Ipos] using hi)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [weightedSum_eq_zero_of_sum_sq_eq_zero hsum0, abs_zero]
    exact hΔ_pos.le

end PairedPartialColoring

/-! ### Section 3: Sparse $\ell_1$-Matrix $\ell_\infty$ Approximation -/

section SparseApproximation

private noncomputable def approxScale (M : ℕ) (t : ℝ) : ℝ :=
  t ^ (-(1 / 2 : ℝ)) * √(1 + max 0 (Real.log ((M : ℝ) / t)))

private lemma approxScale_nonneg (M : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ approxScale M t := by
  dsimp only [approxScale]; positivity

private lemma approxScale_antitoneOn (M : ℕ) : AntitoneOn (approxScale M) (Set.Ioi 0) := by
  intro x hx y hy hxy; rw [Set.mem_Ioi] at hx hy; dsimp only [approxScale]
  have hrpow : y ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (by norm_num))
  have hsqrt : √(1 + max 0 (Real.log ((M : ℝ) / y))) ≤ √(1 + max 0 (Real.log ((M : ℝ) / x))) := by
    refine Real.sqrt_le_sqrt (add_le_add le_rfl (max_le_max_left 0 ?_))
    by_cases hM : M = 0
    · simp [hM]
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      exact Real.log_le_log (div_pos hM_pos hy) (div_le_div_of_nonneg_left hM_pos.le hx hxy)
  exact mul_le_mul hrpow hsqrt (Real.sqrt_nonneg _) (Real.rpow_nonneg hx.le _)

private lemma approxScale_thirtynine_fortieths (M : ℕ) {n : ℝ} (hn : 0 < n) :
    (1 + 1 / 80 : ℝ) * approxScale M n ≤ approxScale M ((39 / 40 : ℝ) * n) := by
  set u : ℝ := (39 / 40 : ℝ) * n; have hu : 0 < u := by positivity
  have hcoeff_ge : (1 + 1 / 80 : ℝ) ≤ (39 / 40 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq : ((1 + 1 / 80 : ℝ) * √(39 / 40 : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← one_div,
      le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hsqrt_le : √(1 + max 0 (Real.log ((M : ℝ) / n))) ≤
      √(1 + max 0 (Real.log ((M : ℝ) / u))) := by
    refine Real.sqrt_le_sqrt (add_le_add le_rfl (max_le_max_left 0 ?_))
    by_cases hM : M = 0
    · simp [hM]
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      exact Real.log_le_log (div_pos hM_pos hn)
        (div_le_div_of_nonneg_left hM_pos.le hu (by dsimp only [u]; linarith))
  calc (1 + 1 / 80 : ℝ) * approxScale M n
      = ((1 + 1 / 80 : ℝ) * n ^ (-(1 / 2 : ℝ))) * √(1 + max 0 (Real.log ((M : ℝ) / n))) := by
          dsimp only [approxScale]; ring
    _ ≤ ((39 / 40 : ℝ) ^ (-(1 / 2 : ℝ)) * n ^ (-(1 / 2 : ℝ))) *
          √(1 + max 0 (Real.log ((M : ℝ) / u))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_ge (Real.rpow_nonneg hn.le _))
          hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = approxScale M u := by dsimp only [approxScale, u]; rw [Real.mul_rpow (by norm_num) hn.le]

private lemma markov_filter_support {N : ℕ} {z : Fin N → ℝ} (hz : ∑ k : Fin N, |z k| ≤ 1)
    (S : Finset (Fin N)) (hn : 800 < S.card) :
    let T := S.filter fun k : Fin N ↦ |z k| ≤ 4 / (S.card : ℝ)
    200 ≤ T.card ∧ 3 * S.card ≤ 4 * T.card ∧ S.card ≤ 2 * T.card := by
  intro T; have hn_pos : (0 : ℝ) < (S.card : ℝ) := by positivity
  have hsum_lb : ((S \ T).card : ℝ) * (4 / (S.card : ℝ)) ≤ ∑ k ∈ S \ T, |z k| := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦ (lt_of_not_ge fun hle ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk).1, hle⟩)).le
  have hreal : (4 : ℝ) * ((S \ T).card : ℝ) ≤ (S.card : ℝ) := by
    have h1 := hsum_lb.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans hz)
    have h2 := mul_le_mul_of_nonneg_right h1 hn_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hn_pos.ne', one_mul] at h2; linarith
  have h4 : 4 * (S \ T).card ≤ S.card := by exact_mod_cast hreal
  have hcard_eq : T.card + (S \ T).card = S.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

private lemma paired_step_l2_bound {M N n n' : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (A : Fin M → Fin N → ℝ) (hA : ∀ i k, |A i k| ≤ 1) (z : Fin N → ℝ) (hz : ∑ k : Fin N, |z k| ≤ 1)
    (T : Finset (Fin N)) (hTz : ∀ k ∈ T, |z k| ≤ 4 / (n : ℝ)) (e : Fin n' ≃ T) (i : Fin M) :
    ∑ j : Fin n', (A i (e j).1 * z (e j).1) ^ 2 ≤ (2 / √(n : ℝ)) ^ 2 := by
  have hstep1 : ∑ j : Fin n', (A i (e j).1 * z (e j).1) ^ 2 ≤ ∑ j : Fin n', z (e j).1 ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _)
        (by rw [← sq_abs]; nlinarith [hA i (e j).1, abs_nonneg (A i (e j).1)])
  have hsumT : ∑ j : Fin n', z (e j).1 ^ 2 = ∑ k ∈ T, z k ^ 2 := by
    rw [Fintype.sum_equiv e (fun j ↦ z (e j).1 ^ 2) (fun x : T ↦ z x.1 ^ 2) (fun _ ↦ rfl),
      Finset.sum_coe_sort T (fun k ↦ z k ^ 2)]
  have hstep2 : ∑ k ∈ T, z k ^ 2 ≤ (4 / (n : ℝ)) * ∑ k ∈ T, |z k| := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hTz k hk) (abs_nonneg _)
  have hstep3 : ∑ k ∈ T, |z k| ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans hz
  have hσ2 : (2 / √(n : ℝ)) ^ 2 = 4 / (n : ℝ) := by rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
  linarith [mul_le_mul_of_nonneg_left hstep3 (by positivity : 0 ≤ (4 / (n : ℝ)))]

private lemma log_ratio_le_two_approx {M n n' : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hn'_pos : (0 : ℝ) < (n' : ℝ)) (hle : n ≤ 2 * n') :
    √(1 + max 0 (Real.log ((M : ℝ) / (n' : ℝ)))) ≤
      √2 * √(1 + max 0 (Real.log ((M : ℝ) / (n : ℝ)))) := by
  rw [← Real.sqrt_mul zero_le_two]; refine Real.sqrt_le_sqrt ?_
  by_cases hM : M = 0
  · simp only [hM, Nat.cast_zero, zero_div, Real.log_zero, max_self, add_zero]; norm_num
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hn'_half : (n : ℝ) / 2 ≤ (n' : ℝ) := by
      have : (n : ℝ) ≤ 2 * (n' : ℝ) := by exact_mod_cast hle
      linarith
    have hlog_le : Real.log ((M : ℝ) / (n' : ℝ)) ≤ Real.log 2 + Real.log ((M : ℝ) / (n : ℝ)) :=
      (Real.log_le_log (div_pos hM_pos hn'_pos)
        ((div_le_div_of_nonneg_left hM_pos.le (by positivity) hn'_half).trans_eq
          (by ring))).trans_eq (Real.log_mul two_ne_zero (div_pos hM_pos hn_pos).ne')
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hmax_le : max 0 (Real.log ((M : ℝ) / (n' : ℝ))) ≤
        1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))) :=
      max_le (by linarith [le_max_left 0 (Real.log ((M : ℝ) / (n : ℝ)))])
        (by linarith [le_max_right 0 (Real.log ((M : ℝ) / (n : ℝ)))])
    linarith [le_max_left 0 (Real.log ((M : ℝ) / (n : ℝ)))]

private lemma exists_sparse_l1_approx_step {M N : ℕ} (A : Fin M → Fin N → ℝ)
    (hA : ∀ i k, |A i k| ≤ 1) {z : Fin N → ℝ} (hz : ∑ k : Fin N, |z k| ≤ 1)
    (hn : 800 < (Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card) :
    ∃ z' : Fin N → ℝ, (∑ k : Fin N, |z' k|) ≤ 1 ∧
      (Finset.univ.filter fun k : Fin N ↦ z' k ≠ 0).card <
        (Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card ∧
      ((Finset.univ.filter fun k : Fin N ↦ z' k ≠ 0).card : ℝ) ≤
        (39 / 40 : ℝ) * ((Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card : ℝ) ∧
      ∀ i : Fin M, |∑ k : Fin N, A i k * (z k - z' k)| ≤
        60 * approxScale M ((Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card : ℝ) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ z k ≠ 0
  set n : ℕ := S.card; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let T : Finset (Fin N) := S.filter fun k : Fin N ↦ |z k| ≤ 4 / (n : ℝ)
  obtain ⟨hn'_ge_200, h3n_le_4n', hn_le_2n'⟩ := markov_filter_support hz S hn
  set n' : ℕ := T.card; let e : Fin n' ≃ T := (T.equivFin).symm
  let v : Fin M → Fin n' → ℝ := fun i j ↦ A i (e j).1 * z (e j).1
  let σ : ℝ := 2 / √(n : ℝ); have hσ_pos : 0 < σ := by positivity
  obtain ⟨η₀, hη₀_mem, hη₀_neg, hη₀_pos, hη₀_disc⟩ :=
    exists_paired_partial_coloring hn'_ge_200 v hσ_pos
      fun i ↦ paired_step_l2_bound hn_pos A hA z hz T (fun _ hk ↦ (Finset.mem_filter.mp hk).2) e i
  let η : Fin N → ℝ := fun k ↦ if hk : k ∈ T then η₀ (e.symm ⟨k, hk⟩) else 0
  have hη_ej : ∀ j : Fin n', η (e j).1 = η₀ j := fun j ↦ by
    simp only [η, (e j).2, ↓reduceDIte, Subtype.coe_eta, e.symm_apply_apply]
  have hη_mem : ∀ k : Fin N, η k = -1 ∨ η k = 0 ∨ η k = 1 := fun k ↦ by
    dsimp only [η]; split_ifs with hk
    · have hm := hη₀_mem (e.symm ⟨k, hk⟩)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; exact hm
    · exact Or.inr (Or.inl rfl)
  let dotAbs : ℝ := ∑ k : Fin N, |z k| * η k
  let s : ℝ := if 0 ≤ dotAbs then -1 else 1
  have hs_pm : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
  have hs_abs : s * dotAbs ≤ 0 := by dsimp only [s]; split_ifs <;> linarith
  let z' : Fin N → ℝ := fun k ↦ z k * (1 + s * η k)
  have hnonneg_fac : ∀ k : Fin N, 0 ≤ 1 + s * η k := fun k ↦ by
    rcases hs_pm with hs | hs <;> rcases hη_mem k with hk | hk | hk <;> simp only [hs,
      hk] <;> norm_num
  have hz'_l1 : ∑ k : Fin N, |z' k| ≤ 1 := by
    have hpt : ∀ k : Fin N, |z' k| = |z k| + s * (|z k| * η k) := fun k ↦ by
      dsimp only [z']; rw [abs_mul, abs_of_nonneg (hnonneg_fac k)]; ring
    calc ∑ k : Fin N, |z' k| = (∑ k : Fin N, |z k|) + s * ∑ k : Fin N, |z k| * η k := by
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ k : Fin N, |z k|) + s * dotAbs := rfl
      _ ≤ 1 := by linarith [hz, hs_abs]
  let S' : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ z' k ≠ 0
  have hS'_sub : S' ⊆ S := fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hk0 ↦
    (Finset.mem_filter.mp hk).2 (by simp [z', hk0])⟩
  let killed : Finset (Fin N) := T.filter fun k ↦ η k = -s
  have hkilled_sub : killed ⊆ S := (Finset.filter_subset _ T).trans (Finset.filter_subset _ S)
  have hkilled_disj : Disjoint S' killed := Finset.disjoint_left.mpr fun k hkS' hkKill ↦ by
    have h1s : 1 + s * η k = 0 := by
      rcases hs_pm with hs | hs <;> rw [(Finset.mem_filter.mp hkKill).2, hs] <;> norm_num
    exact (Finset.mem_filter.mp hkS').2 (by dsimp only [z']; rw [h1s, mul_zero])
  have hkilled_card : n' / 25 ≤ killed.card := by
    have hbij : (Finset.univ.filter fun j : Fin n' ↦ η₀ j = -s).card ≤ killed.card :=
      Finset.card_le_card_of_injOn (fun j ↦ (e j).1)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨(e j).2, (hη_ej j).trans (Finset.mem_filter.mp hj).2⟩)
        (fun j₁ _ j₂ _ h ↦ e.injective (Subtype.ext h))
    have htarget : n' / 25 ≤ (Finset.univ.filter fun j : Fin n' ↦ η₀ j = -s).card := by
      rcases hs_pm with hs | hs <;> rw [hs]
      · simpa using hη₀_neg
      · simpa using hη₀_pos
    exact htarget.trans hbij
  have hS'_ub : S'.card + n' / 25 ≤ n := by
    have := Finset.card_union_of_disjoint hkilled_disj
    have := Finset.card_le_card (Finset.union_subset hS'_sub hkilled_sub)
    omega
  have hS'_lt : S'.card < n := by omega
  have hS'_ratio : (S'.card : ℝ) ≤ (39 / 40 : ℝ) * (n : ℝ) := by
    have h40 : (40 : ℝ) * (S'.card : ℝ) ≤ 39 * (n : ℝ) := by
      exact_mod_cast (by omega : 40 * S'.card ≤ 39 * n)
    linarith
  refine ⟨z', hz'_l1, hS'_lt, hS'_ratio, fun i ↦ ?_⟩
  have hsum_eq : ∑ k : Fin N, A i k * (z k - z' k) = -s * ∑ j : Fin n', v i j * η₀ j := by
    have h1 : ∑ k : Fin N, A i k * (z k - z' k) = -s * ∑ k : Fin N, A i k * z k * η k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [z']; ring
    rw [h1]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k ∈ T)]
    have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k ∉ T), A i k * z k * η k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [η, (Finset.mem_filter.mp hk).2]
    rw [htail, add_zero, show Finset.univ.filter (fun k : Fin N ↦ k ∈ T) = T by ext k; simp,
      ← Finset.sum_coe_sort T,
      ← Fintype.sum_equiv e (fun j ↦ A i (e j).1 * z (e j).1 * η (e j).1)
        (fun x : T ↦ A i x.1 * z x.1 * η x.1) (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [v]; rw [hη_ej j]
  rw [hsum_eq, abs_mul, abs_neg, show |s| = 1 by rcases hs_pm with hs | hs <;> simp [hs], one_mul]
  have h40_le : 40 * √2 ≤ (60 : ℝ) := by
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
  have hrpow_sqrt : (√(n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  calc |∑ j : Fin n', v i j * η₀ j|
      ≤ 20 * σ * √(1 + max 0 (Real.log ((M : ℝ) / (n' : ℝ)))) := hη₀_disc i
    _ ≤ 20 * σ * (√2 * √(1 + max 0 (Real.log ((M : ℝ) / (n : ℝ))))) :=
        mul_le_mul_of_nonneg_left (log_ratio_le_two_approx hn_pos hn'_pos hn_le_2n')
          (mul_pos (by norm_num) hσ_pos).le
    _ = (40 * √2) * approxScale M (n : ℝ) := by dsimp only [σ, approxScale]; rw [← hrpow_sqrt]; ring
    _ ≤ 60 * approxScale M (n : ℝ) :=
      mul_le_mul_of_nonneg_right h40_le (approxScale_nonneg M hn_pos)

private lemma exists_sparse_l1_approx_unit {M N m : ℕ} (hm : 1 ≤ m)
    (A : Fin M → Fin N → ℝ) (hA : ∀ i k, |A i k| ≤ 1) :
    ∀ n : ℕ, ∀ z : Fin N → ℝ, (∑ k : Fin N, |z k| ≤ 1) →
      (Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card ≤ n →
      ∃ y : Fin N → ℝ, (Finset.univ.filter fun k : Fin N ↦ y k ≠ 0).card ≤ m ∧
        ∀ i : Fin M, |∑ k : Fin N, A i k * (z k - y k)| ≤
          2 * 5000 * approxScale M (m : ℝ) - 5000 * approxScale M (max (m : ℝ) (n : ℝ)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hcard; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    by_cases hle_m : (Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card ≤ m
    · refine ⟨z, hle_m, fun i ↦ ?_⟩; simp only [sub_self, mul_zero, Finset.sum_const_zero, abs_zero]
      have hmax_ge : (m : ℝ) ≤ max (m : ℝ) (n : ℝ) := le_max_left _ _
      have hanti := approxScale_antitoneOn M (Set.mem_Ioi.mpr hm_pos)
        (Set.mem_Ioi.mpr (lt_of_lt_of_le hm_pos hmax_ge)) hmax_ge
      linarith [approxScale_nonneg M hm_pos]
    · have hgt_m : m < (Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card := lt_of_not_ge hle_m
      have hm_lt_n : m < n := lt_of_lt_of_le hgt_m hcard
      by_cases hle_800 : (Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card ≤ 800
      · refine ⟨0, by simp, fun i ↦ ?_⟩
        have hlinf : |∑ k : Fin N, A i k * (z k - 0)| ≤ 1 := by
          calc |∑ k : Fin N, A i k * (z k - 0)| = |∑ k : Fin N, A i k * z k| := by simp
            _ ≤ ∑ k : Fin N, |A i k * z k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin N, |z k| := Finset.sum_le_sum fun k _ ↦ by
                rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hA i k)
            _ ≤ 1 := hz
        have hm_rpow : (800 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_neg hm_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
            (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast (lt_of_lt_of_le hgt_m hle_800).le)
              (by norm_num))
        have h1_sqrt : 1 ≤ √(1 + max 0 (Real.log ((M : ℝ) / (m : ℝ)))) :=
          Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (le_max_left 0 _)))
        have hfm_ge : (800 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ approxScale M (m : ℝ) :=
          hm_rpow.trans ((mul_one _).symm.trans_le
            (mul_le_mul_of_nonneg_left h1_sqrt (Real.rpow_nonneg hm_pos.le _)))
        have h5000_ge : 1 ≤ 5000 * approxScale M (m : ℝ) := by
          have hsq : ((1 / 30 : ℝ) * √800) ^ 2 ≤ 1 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have h800_gt : (1 / 30 : ℝ) ≤ (800 : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← one_div,
              le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            exact le_of_sq_le_sq hsq (by norm_num)
          linarith
        have hmax_ge : (m : ℝ) ≤ max (m : ℝ) (n : ℝ) := le_max_left _ _
        have hanti := approxScale_antitoneOn M (Set.mem_Ioi.mpr hm_pos)
          (Set.mem_Ioi.mpr (lt_of_lt_of_le hm_pos hmax_ge)) hmax_ge
        simp only [Pi.zero_apply] at *; linarith
      · set n₀ := (Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card
        obtain ⟨z', hz'_l1, hz'_lt, hz'_ratio, hz'_disc⟩ :=
          exists_sparse_l1_approx_step A hA hz (lt_of_not_ge hle_800)
        set n₁ := (Finset.univ.filter fun k : Fin N ↦ z' k ≠ 0).card
        have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hgt_m.le)
        have hn₀_le_n : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
        have hmax_n_eq : max (m : ℝ) (n : ℝ) = (n : ℝ) :=
          max_eq_right (by exact_mod_cast hm_lt_n.le)
        have hfn_le_fn₀ := approxScale_antitoneOn M (Set.mem_Ioi.mpr hn₀_pos)
          (Set.mem_Ioi.mpr (lt_of_lt_of_le hn₀_pos hn₀_le_n)) hn₀_le_n
        have hfn₀_le_fm := approxScale_antitoneOn M (Set.mem_Ioi.mpr hm_pos)
          (Set.mem_Ioi.mpr hn₀_pos) (by exact_mod_cast hgt_m.le)
        by_cases hn₁_le_m : n₁ ≤ m
        · refine ⟨z', hn₁_le_m, fun i ↦ ?_⟩
          rw [hmax_n_eq]; linarith [hz'_disc i,
            approxScale_nonneg M (lt_of_lt_of_le hn₀_pos hn₀_le_n)]
        · have hm_lt_n₁ : m < n₁ := lt_of_not_ge hn₁_le_m
          obtain ⟨y, hy_card, hy_disc⟩ := ih n₁ (lt_of_lt_of_le hz'_lt hcard) z' hz'_l1 le_rfl
          refine ⟨y, hy_card, fun i ↦ ?_⟩
          have htri : |∑ k : Fin N, A i k * (z k - y k)| ≤
              |∑ k : Fin N, A i k * (z k - z' k)| + |∑ k : Fin N, A i k * (z' k - y k)| := by
            have heq : ∑ k : Fin N, A i k * (z k - y k) =
                (∑ k : Fin N, A i k * (z k - z' k)) + ∑ k : Fin N, A i k * (z' k - y k) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            rw [heq]; exact abs_add_le _ _
          have hy_disc' := hy_disc i
          rw [max_eq_right (by exact_mod_cast hm_lt_n₁.le : (m : ℝ) ≤ (n₁ : ℝ))] at hy_disc'
          rw [hmax_n_eq]
          have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hm_lt_n₁.le)
          have hgap : (1 + 1 / 80 : ℝ) * approxScale M (n₀ : ℝ) ≤ approxScale M (n₁ : ℝ) :=
            (approxScale_thirtynine_fortieths M hn₀_pos).trans (approxScale_antitoneOn M
              (Set.mem_Ioi.mpr hn₁_pos) (Set.mem_Ioi.mpr (mul_pos (by norm_num) hn₀_pos)) hz'_ratio)
          have h5000_gap : 60 * approxScale M (n₀ : ℝ) ≤
              5000 * approxScale M (n₁ : ℝ) - 5000 * approxScale M (n₀ : ℝ) := by
            linarith [approxScale_nonneg M hn₀_pos]
          linarith [hz'_disc i]

/-- **Sparse $\ell_1$-matrix $\ell_\infty$ approximation theorem**: there exists an absolute
constant $C > 0$ such that for all $M, N, m \in \mathbb{N}$ with $1 \le m$, every matrix
$A : \mathrm{Fin}\,M \to \mathrm{Fin}\,N \to \mathbb{R}$ with $|A_{i,k}| \le 1$, and every
$x : \mathrm{Fin}\,N \to \mathbb{R}$, there exists $y : \mathrm{Fin}\,N \to \mathbb{R}$ with
$|\{k \mid y_k \ne 0\}| \le m$ and
$|\sum_{k=0}^{N-1} A_{i,k}(x_k - y_k)| \le C (\sum_k |x_k|) m^{-1/2}
\sqrt{1 + \max(0, \log(M / m))}$ for all $i : \mathrm{Fin}\,M$. -/
theorem exists_sparse_l1_approx_linf :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N m : ℕ) (_hm : 1 ≤ m) (A : Fin M → Fin N → ℝ),
        (∀ i k, |A i k| ≤ 1) → ∀ x : Fin N → ℝ, ∃ y : Fin N → ℝ,
          (Finset.univ.filter fun k : Fin N ↦ y k ≠ 0).card ≤ m ∧
          ∀ i : Fin M, |∑ k : Fin N, A i k * (x k - y k)| ≤
            C * (∑ k : Fin N, |x k|) * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
              √(1 + max 0 (Real.log ((M : ℝ) / (m : ℝ)))) := by
  classical
  refine ⟨10000, by norm_num, fun M N m hm A hA x ↦ ?_⟩
  set L : ℝ := ∑ k : Fin N, |x k|; have hL_nonneg : 0 ≤ L :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hL0 : L = 0
  · refine ⟨0, by simp, fun i ↦ ?_⟩
    have hx0 : ∀ k : Fin N, x k = 0 := fun k ↦ abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hL0 k (Finset.mem_univ k))
    simp [hx0, hL0]
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    let z : Fin N → ℝ := fun k ↦ x k / L
    have hz_l1 : ∑ k : Fin N, |z k| ≤ 1 := by
      have hsum_eq : ∑ k : Fin N, |z k| = (∑ k : Fin N, |x k|) / L := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [z]; rw [abs_div, abs_of_pos hL_pos]
      rw [hsum_eq, div_self hL_pos.ne']
    obtain ⟨y₀, hy₀_card, hy₀_disc⟩ := exists_sparse_l1_approx_unit hm A hA
      (Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card z hz_l1 le_rfl
    let y : Fin N → ℝ := fun k ↦ L * y₀ k
    have hy_card : (Finset.univ.filter fun k : Fin N ↦ y k ≠ 0).card ≤ m := by
      have hfilt : (Finset.univ.filter fun k : Fin N ↦ y k ≠ 0) =
          Finset.univ.filter fun k : Fin N ↦ y₀ k ≠ 0 := by ext k; simp [y, hL_pos.ne']
      rwa [hfilt]
    refine ⟨y, hy_card, fun i ↦ ?_⟩
    have hscale : ∑ k : Fin N, A i k * (x k - y k) = L * ∑ k : Fin N, A i k * (z k - y₀ k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [z, y]; field_simp [hL_pos.ne']
    have hmax_pos : (0 : ℝ) < max (m : ℝ) ((Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr hm) (le_max_left _ _)
    have hsub_le : 2 * 5000 * approxScale M (m : ℝ) -
        5000 * approxScale M (max (m : ℝ) ((Finset.univ.filter fun k : Fin N ↦ z k ≠ 0).card : ℝ)) ≤
        10000 * approxScale M (m : ℝ) := by linarith [approxScale_nonneg M hmax_pos]
    rw [hscale, abs_mul, abs_of_pos hL_pos]
    calc L * |∑ k : Fin N, A i k * (z k - y₀ k)| ≤ L * (10000 * approxScale M (m : ℝ)) :=
          mul_le_mul_of_nonneg_left ((hy₀_disc i).trans hsub_le) hL_pos.le
      _ = 10000 * L * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
            √(1 + max 0 (Real.log ((M : ℝ) / (m : ℝ)))) := by dsimp only [approxScale]; ring

/-- Impossibility at sparsity budget $m = 0$: for $M = N = 1$, $A = (1)$, $x = (1)$, every
$0$-sparse vector $y$ has error $1$, whereas the $m = 0$ bound evaluates to $0$. -/
lemma not_exists_sparse_l1_approx_linf_zero :
    ¬ ∀ (M N : ℕ) (A : Fin M → Fin N → ℝ), (∀ i k, |A i k| ≤ 1) →
      ∀ x : Fin N → ℝ, ∃ y : Fin N → ℝ,
        (Finset.univ.filter fun k : Fin N ↦ y k ≠ 0).card ≤ 0 ∧
        ∀ i : Fin M, |∑ k : Fin N, A i k * (x k - y k)| ≤
          10000 * (∑ k : Fin N, |x k|) * (0 : ℝ) ^ (-(1 / 2 : ℝ)) *
            √(1 + max 0 (Real.log ((M : ℝ) / (0 : ℝ)))) := by
  intro h; obtain ⟨y, hy_card, hy_disc⟩ := h 1 1 (fun _ _ ↦ 1) (fun _ _ ↦ by norm_num) (fun _ ↦ 1)
  have hy0 : y 0 = 0 := by
    by_contra hne
    have h1 : 1 ≤ (Finset.univ.filter fun k : Fin 1 ↦ y k ≠ 0).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hne⟩⟩
    omega
  have h0 := hy_disc 0; rw [Real.zero_rpow (by norm_num)] at h0; simp [hy0] at h0; linarith

/-- Sharpness and non-vacuity witness on the $2 \times 2$ Hadamard matrix
$A = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ and $x = (1, 1)$: every $1$-sparse vector
$y \in \mathbb{R}^2$ incurs $\ell_\infty$ error at least $1$. -/
lemma exists_hadamard_two_sparse_lower_bound :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ), (∀ i k, |A i k| ≤ 1) ∧ x ≠ 0 ∧
      ∀ y : Fin 2 → ℝ, (Finset.univ.filter fun k : Fin 2 ↦ y k ≠ 0).card ≤ 1 →
        ∃ i : Fin 2, 1 ≤ |∑ k : Fin 2, A i k * (x k - y k)| := by
  let A : Fin 2 → Fin 2 → ℝ := ![ ![1, 1], ![1, -1] ]; let x : Fin 2 → ℝ := ![1, 1]
  refine ⟨A, x, fun i k ↦ ?_, fun hx ↦ ?_, fun y hy ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num [A]
  · have := congr_fun hx 0; simp [x] at this
  · have hy0 : y 0 = 0 ∨ y 1 = 0 := by
      by_contra hboth; push Not at hboth
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ Finset.univ.filter fun k : Fin 2 ↦ y k ≠ 0 := by
        intro k _; fin_cases k <;> simp [hboth]
      have hcard := Finset.card_le_card hsub
      rw [show ({0, 1} : Finset (Fin 2)).card = 2 by decide] at hcard; omega
    rcases hy0 with h0 | h1
    · have hsum : 2 ≤ |∑ k : Fin 2, A 0 k * (x k - y k)| + |∑ k : Fin 2, A 1 k * (x k - y k)| := by
        simp only [Fin.sum_univ_two, Fin.isValue, A, x, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, h0, sub_zero, one_mul, neg_mul]
        have htri := abs_add_le (1 + (1 - y 1)) (1 + -(1 - y 1))
        rwa [show (1 + (1 - y 1)) + (1 + -(1 - y 1)) = (2 : ℝ) by ring, abs_of_pos two_pos] at htri
      by_cases h0_ge : 1 ≤ |∑ k : Fin 2, A 0 k * (x k - y k)|
      · exact ⟨0, h0_ge⟩
      · exact ⟨1, by linarith⟩
    · have hsum : 2 ≤ |∑ k : Fin 2, A 0 k * (x k - y k)| + |∑ k : Fin 2, A 1 k * (x k - y k)| := by
        simp only [Fin.sum_univ_two, Fin.isValue, A, x, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, h1, sub_zero, one_mul, neg_mul]
        have htri := abs_add_le ((1 - y 0) + 1) (-((1 - y 0) + -1))
        rwa [abs_neg, show ((1 - y 0) + 1) + -((1 - y 0) + -1) = (2 : ℝ) by ring,
          abs_of_pos two_pos] at htri
      by_cases h0_ge : 1 ≤ |∑ k : Fin 2, A 0 k * (x k - y k)|
      · exact ⟨0, h0_ge⟩
      · exact ⟨1, by linarith⟩

end SparseApproximation

end Discrepancy
