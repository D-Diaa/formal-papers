module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.RandomWalk.SymmetricLazyWalk
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Gaussian Binomial Bounds, 1D Vertical Hitting-Time Law, and Lazy-Walk Pascal Expansion

This module proves elementary Gaussian upper bounds on symmetric binomial probabilities
`binom(n, m) 2⁻ⁿ`, identifies the 1D recursive vertical first-hitting probabilities
`vertHitProbStep v z` with the Ballot/Kemperman formula `hittingTimeProb z k`, establishes unit
total mass `∑' k, hittingTimeProb z k = 1` via boundedness of discrete harmonic sequences on `ℕ`,
proves the explicit `O(1/z)` inverse-square-root moment estimate
`∑' k, hittingTimeProb z k / √(z + 2k) ≤ hittingTimeInvSqrtConst / z`, and supplies the shared
negative-binomial / lazy-walk Pascal expansion theorems used for multi-dimensional half-space
random walks.

## Main declarations

- `PaperLib.ProbabilityTheory.binomial_gaussian_bound`,
  `PaperLib.ProbabilityTheory.binomial_gaussian_bound_intFloor`: elementary Gaussian upper bounds
  on symmetric binomial probabilities derived from `centralBinom_div_two_pow_le`.
- `PaperLib.ProbabilityTheory.hittingTimeProb`, `PaperLib.ProbabilityTheory.vertHitProbStep`,
  `PaperLib.ProbabilityTheory.vertHitProbStep_eq_ite`,
  `PaperLib.ProbabilityTheory.vertHitProbStep_eq_hittingTimeProb`: Ballot/Kemperman 1D vertical
  first-passage hitting-time distribution and exact recursive characterization.
- `PaperLib.ProbabilityTheory.tsum_vertHitProbStep`,
  `PaperLib.ProbabilityTheory.tsum_hittingTimeProb`: unit total mass for all `z ≥ 1`.
- `PaperLib.ProbabilityTheory.hittingTimeInvSqrtConst`,
  `PaperLib.ProbabilityTheory.summable_hittingTimeProb_div_sqrt`,
  `PaperLib.ProbabilityTheory.tsum_hittingTimeProb_div_sqrt_le`,
  `PaperLib.ProbabilityTheory.tsum_vertHitProbStep_div_sqrt_le`: explicit `O(1/z)`
  inverse-square-root moment bounds.
- `PaperLib.ProbabilityTheory.sum_range_choose_pascal`,
  `PaperLib.ProbabilityTheory.sum_range_choose_hockey`,
  `PaperLib.ProbabilityTheory.summable_negBinom_and_tsum`,
  `PaperLib.ProbabilityTheory.lazyHitRec_eq_sum`,
  `PaperLib.ProbabilityTheory.tsum_lazyHitRec_eq_one`,
  `PaperLib.ProbabilityTheory.tsum_lazyHitRec_div_sqrt_le`: reusable Pascal/negative-binomial
  identities for lazy 1D hitting-time recurrences.
- Witness: `PaperLib.ProbabilityTheory.hittingTimeProb_one_zero`.

## References

- K. Uchiyama, *Green's Functions for Random Walks on $\mathbb{Z}^N$*, Proc. London Math. Soc.
  77 (1998), 215–240. DOI `10.1112/s0024611598000458`.
- F. Spitzer, *Principles of Random Walk*, Graduate Texts in Mathematics, Springer (1964).
  DOI `10.1007/978-1-4684-6257-9`.
-/

public section

open Filter Topology ProbabilityTheory
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### Elementary Gaussian Binomial Bound (`\label{lem:hsp-gaussian-binom}`) -/

section GaussianBinomial

private lemma choose_sub_le_exp {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, k ≤ n / 2 →
      (n.choose (n / 2 - k) : ℝ) ≤
        (n.choose (n / 2) : ℝ) *
          Real.exp (-(((k : ℝ) * ((n - 2 * (n / 2) : ℕ) : ℝ) + (k : ℝ) ^ 2) / (n : ℝ))) := by
  set a := n / 2
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hka
    have ih' := ih (Nat.le_of_succ_le hka)
    set r := a - (k + 1)
    have hr_succ : r + 1 = a - k := by omega
    have habs' : (n.choose (a - k) : ℝ) * (a - k : ℕ) = (n.choose r : ℝ) * (n - r : ℕ) := by
      have : n.choose (a - k) * (a - k) = n.choose r * (n - r) := by
        rw [← hr_succ]; exact Nat.choose_succ_right_eq n r
      exact_mod_cast this
    have hnr_pos : (0 : ℝ) < (n - r : ℕ) := Nat.cast_pos.mpr (by omega)
    have hnr_le : ((n - r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - r ≤ n)
    have hratio : ((a - k : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ≤
        Real.exp (-((((n - 2 * a : ℕ) : ℝ) + 2 * (k : ℝ) + 1) / (n : ℝ))) := by
      have h1 : ((a - k : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) =
          1 - (((n - 2 * a : ℕ) : ℝ) + 2 * (k : ℝ) + 1) / ((n - r : ℕ) : ℝ) := by
        rw [eq_sub_iff_add_eq, ← add_div]
        have hcast : ((a - k : ℕ) : ℝ) + (((n - 2 * a : ℕ) : ℝ) + 2 * (k : ℝ) + 1) =
            ((n - r : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (a - k) + ((n - 2 * a) + 2 * k + 1) = n - r)
        rw [hcast, div_self hnr_pos.ne']
      rw [h1]
      have h2 := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ ((n - 2 * a : ℕ) : ℝ) + 2 * (k : ℝ) + 1) hnr_pos hnr_le
      have h3 := Real.add_one_le_exp (-((((n - 2 * a : ℕ) : ℝ) + 2 * (k : ℝ) + 1) / (n : ℝ)))
      linarith
    have hstep : (n.choose r : ℝ) =
        (n.choose (a - k) : ℝ) * (((a - k : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) := by
      field_simp [hnr_pos.ne']; linarith [habs']
    change (n.choose r : ℝ) ≤ _
    rw [hstep]
    calc
      (n.choose (a - k) : ℝ) * (((a - k : ℕ) : ℝ) / ((n - r : ℕ) : ℝ))
        ≤ (n.choose a : ℝ) *
            Real.exp (-(((k : ℝ) * ((n - 2 * a : ℕ) : ℝ) + (k : ℝ) ^ 2) / (n : ℝ))) *
            Real.exp (-((((n - 2 * a : ℕ) : ℝ) + 2 * (k : ℝ) + 1) / (n : ℝ))) :=
          mul_le_mul ih' hratio (by positivity) (by positivity)
      _ = (n.choose a : ℝ) * Real.exp (-(((((k + 1 : ℕ) : ℝ) * ((n - 2 * a : ℕ) : ℝ) +
            ((k + 1 : ℕ) : ℝ) ^ 2) / (n : ℝ)))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Elementary Gaussian upper bound on symmetric binomial probabilities (`n ≥ 1`, `m ≤ n`). -/
theorem binomial_gaussian_bound {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    (n.choose m : ℝ) * (2 : ℝ)⁻¹ ^ n ≤
      Real.exp (1 / 4) / Real.sqrt ((n : ℝ) + 1) *
        Real.exp (-(((n : ℝ) / 2 - (m : ℝ)) ^ 2 / (n : ℝ))) := by
  have hle_a : ∀ m' : ℕ, m' ≤ n / 2 →
      (n.choose m' : ℝ) * (2 : ℝ)⁻¹ ^ n ≤
        Real.exp (1 / 4) / Real.sqrt ((n : ℝ) + 1) *
          Real.exp (-(((n : ℝ) / 2 - (m' : ℝ)) ^ 2 / (n : ℝ))) := by
    intro m' hm'
    set a := n / 2
    set k := a - m'
    have hch := choose_sub_le_exp hn k (by omega)
    rw [show a - k = m' by omega] at hch
    have hcb : (n.choose a : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
      have h := centralBinom_div_two_pow_le n
      rwa [div_eq_mul_inv, ← inv_pow] at h
    have hexp_le : ((n : ℝ) / 2 - (m' : ℝ)) ^ 2 - 1 / 4 ≤
        (k : ℝ) * ((n - 2 * a : ℕ) : ℝ) + (k : ℝ) ^ 2 := by
      have hkm : (m' : ℝ) = (a : ℝ) - (k : ℝ) := by
        linarith [show (m' : ℝ) + (k : ℝ) = (a : ℝ) by exact_mod_cast (by omega : m' + k = a)]
      rcases (by omega : n = 2 * a ∨ n = 2 * a + 1) with hev | hod
      · have hn' : (n : ℝ) = 2 * (a : ℝ) := by exact_mod_cast hev
        rw [show n - 2 * a = 0 by omega, hn', hkm]
        push_cast; ring_nf; linarith
      · have hn' : (n : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast hod
        rw [show n - 2 * a = 1 by omega, hn', hkm]
        push_cast; ring_nf; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1n : (1 : ℝ) / (4 * (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hexp : Real.exp (-(((k : ℝ) * ((n - 2 * a : ℕ) : ℝ) + (k : ℝ) ^ 2) / (n : ℝ))) ≤
        Real.exp (1 / 4) * Real.exp (-(((n : ℝ) / 2 - (m' : ℝ)) ^ 2 / (n : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiv := div_le_div_of_nonneg_right hexp_le hn_pos.le
      have hsplit : (((n : ℝ) / 2 - (m' : ℝ)) ^ 2 - 1 / 4) / (n : ℝ) =
          ((n : ℝ) / 2 - (m' : ℝ)) ^ 2 / (n : ℝ) - 1 / (4 * (n : ℝ)) := by
        field_simp [hn_pos.ne']
      linarith
    calc
      (n.choose m' : ℝ) * (2 : ℝ)⁻¹ ^ n
        ≤ ((n.choose a : ℝ) * (2 : ℝ)⁻¹ ^ n) *
            Real.exp (-(((k : ℝ) * ((n - 2 * a : ℕ) : ℝ) + (k : ℝ) ^ 2) / (n : ℝ))) := by
          linarith [mul_le_mul_of_nonneg_right hch (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ n)]
      _ ≤ (1 / Real.sqrt ((n : ℝ) + 1)) *
            (Real.exp (1 / 4) * Real.exp (-(((n : ℝ) / 2 - (m' : ℝ)) ^ 2 / (n : ℝ)))) :=
          mul_le_mul hcb hexp (by positivity) (by positivity)
      _ = Real.exp (1 / 4) / Real.sqrt ((n : ℝ) + 1) *
            Real.exp (-(((n : ℝ) / 2 - (m' : ℝ)) ^ 2 / (n : ℝ))) := by ring
  by_cases h : m ≤ n / 2
  · exact hle_a m h
  · rw [← Nat.choose_symm hm]
    have hsq : ((n : ℝ) / 2 - ((n - m : ℕ) : ℝ)) ^ 2 = ((n : ℝ) / 2 - (m : ℝ)) ^ 2 := by
      rw [Nat.cast_sub hm]; ring
    simpa only [hsq] using hle_a (n - m) (by omega)

/-- Integer-floor centered variant of `binomial_gaussian_bound` (`n ≥ 1`, `m ≤ n`). -/
theorem binomial_gaussian_bound_intFloor {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    (n.choose m : ℝ) * (2 : ℝ)⁻¹ ^ n ≤
      Real.exp 1 / Real.sqrt (n : ℝ) *
        Real.exp (-((((n / 2 : ℕ) : ℤ) - (m : ℤ) : ℝ) ^ 2 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 1 / Real.sqrt (n : ℝ) := by
    rw [one_div, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_le_sqrt (by linarith))
  have hcb : (n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 / Real.sqrt (n : ℝ) := by
    have h := centralBinom_div_two_pow_le n
    rw [div_eq_mul_inv, ← inv_pow] at h
    exact h.trans hsqrt
  set a := n / 2
  have hcore : (n.choose m : ℝ) ≤ (n.choose a : ℝ) *
      Real.exp 1 * Real.exp (-((((a : ℤ) - (m : ℤ) : ℝ) ^ 2) / (n : ℝ))) := by
    by_cases hma : m ≤ a
    · set k := a - m
      have hch := choose_sub_le_exp hn k (by omega)
      rw [show a - k = m by omega] at hch
      have hkd : ((a : ℤ) - (m : ℤ) : ℝ) = (k : ℝ) := by
        push_cast
        linarith [show (m : ℝ) + (k : ℝ) = (a : ℝ) by exact_mod_cast (by omega : m + k = a)]
      have hexp : Real.exp (-(((k : ℝ) * ((n - 2 * a : ℕ) : ℝ) + (k : ℝ) ^ 2) / (n : ℝ))) ≤
          Real.exp 1 * Real.exp (-((k : ℝ) ^ 2 / (n : ℝ))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ (k : ℝ) * ((n - 2 * a : ℕ) : ℝ) / (n : ℝ) := by positivity
        linarith [show -(((k : ℝ) * ((n - 2 * a : ℕ) : ℝ) + (k : ℝ) ^ 2) / (n : ℝ)) =
            -((k : ℝ) * ((n - 2 * a : ℕ) : ℝ) / (n : ℝ)) - (k : ℝ) ^ 2 / (n : ℝ) by ring]
      rw [hkd, mul_assoc]
      exact hch.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    · set k := a - (n - m)
      have hch := choose_sub_le_exp hn k (by omega)
      rw [show a - k = n - m by omega, Nat.choose_symm hm] at hch
      set k' := m - a
      have hk'_le : (k' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k' ≤ n)
      have hind : ((k' : ℝ) ^ 2 - (k' : ℝ)) ≤
          (k : ℝ) * ((n - 2 * a : ℕ) : ℝ) + (k : ℝ) ^ 2 := by
        rcases (by omega : n = 2 * a ∨ n = 2 * a + 1) with hev | hod
        · rw [show k = k' by omega, show n - 2 * a = 0 by omega]
          push_cast; linarith [show (0 : ℝ) ≤ (k' : ℝ) by positivity]
        · have hk'r : (k' : ℝ) = (k : ℝ) + 1 := by exact_mod_cast (by omega : k' = k + 1)
          rw [show n - 2 * a = 1 by omega, hk'r]; push_cast; ring_nf; linarith
      have hexp : Real.exp (-(((k : ℝ) * ((n - 2 * a : ℕ) : ℝ) + (k : ℝ) ^ 2) / (n : ℝ))) ≤
          Real.exp 1 * Real.exp (-((k' : ℝ) ^ 2 / (n : ℝ))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hkn : (k' : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hk'_le
        have hdiv := div_le_div_of_nonneg_right hind hn_pos.le
        linarith [show ((k' : ℝ) ^ 2 - (k' : ℝ)) / (n : ℝ) =
            (k' : ℝ) ^ 2 / (n : ℝ) - (k' : ℝ) / (n : ℝ) by ring]
      have hkd : (((a : ℤ) - (m : ℤ) : ℝ) ^ 2) = (k' : ℝ) ^ 2 := by
        have h' : (a : ℝ) + (k' : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : a + k' = m)
        push_cast; nlinarith
      rw [hkd, mul_assoc]
      exact hch.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  calc
    (n.choose m : ℝ) * (2 : ℝ)⁻¹ ^ n
      ≤ ((n.choose a : ℝ) * (2 : ℝ)⁻¹ ^ n) *
          (Real.exp 1 * Real.exp (-((((a : ℤ) - (m : ℤ) : ℝ) ^ 2) / (n : ℝ)))) := by
        linarith [mul_le_mul_of_nonneg_right hcore (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ n)]
    _ ≤ (1 / Real.sqrt (n : ℝ)) *
          (Real.exp 1 * Real.exp (-((((a : ℤ) - (m : ℤ) : ℝ) ^ 2) / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
    _ = Real.exp 1 / Real.sqrt (n : ℝ) *
          Real.exp (-((((a : ℤ) - (m : ℤ) : ℝ) ^ 2) / (n : ℝ))) := by ring

end GaussianBinomial

/-! ### 1D Vertical Hitting-Time Law and `O(1/z)` Moment Bound (`\label{def:hsp-hitting-time}`) -/

section HittingTime1D

/-- Ballot/Kemperman 1D first-passage hitting-time probability at time `z + 2k` starting at
height `z`. -/
noncomputable def hittingTimeProb (z k : ℕ) : ℝ :=
  (z : ℝ) / ((z + 2 * k : ℕ) : ℝ) * ((z + 2 * k).choose k : ℝ) * (2 : ℝ)⁻¹ ^ (z + 2 * k)

/-- Definitional expansion of `hittingTimeProb`. -/
theorem hittingTimeProb_def (z k : ℕ) :
    hittingTimeProb z k =
      (z : ℝ) / ((z + 2 * k : ℕ) : ℝ) * ((z + 2 * k).choose k : ℝ) * (2 : ℝ)⁻¹ ^ (z + 2 * k) :=
  (rfl)

theorem hittingTimeProb_nonneg (z k : ℕ) : 0 ≤ hittingTimeProb z k := by
  rw [hittingTimeProb_def]; positivity

/-- Recursive `v`-step vertical first-hitting probability `V(v, z)` for a 1D simple symmetric
random walk starting at `z` to first hit `0` at time `v`. -/
noncomputable def vertHitProbStep : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | v + 1, z + 1 => (1 / 2 : ℝ) * (vertHitProbStep v (z + 2) + vertHitProbStep v z)

@[simp] theorem vertHitProbStep_zero_zero : vertHitProbStep 0 0 = 1 := (rfl)

@[simp] theorem vertHitProbStep_zero_succ (z : ℕ) : vertHitProbStep 0 (z + 1) = 0 := (rfl)

@[simp] theorem vertHitProbStep_succ_zero (v : ℕ) : vertHitProbStep (v + 1) 0 = 0 := (rfl)

@[simp] theorem vertHitProbStep_succ_succ (v z : ℕ) :
    vertHitProbStep (v + 1) (z + 1) =
      (1 / 2 : ℝ) * (vertHitProbStep v (z + 2) + vertHitProbStep v z) := (rfl)

theorem vertHitProbStep_nonneg : ∀ v z : ℕ, 0 ≤ vertHitProbStep v z
  | 0, 0 => zero_le_one
  | 0, _ + 1 => le_refl 0
  | _ + 1, 0 => le_refl 0
  | v + 1, z + 1 => by
    rw [vertHitProbStep_succ_succ]
    linarith [vertHitProbStep_nonneg v (z + 2), vertHitProbStep_nonneg v z]

/-- Closed-form identification of `vertHitProbStep v z` with `hittingTimeProb`. -/
theorem vertHitProbStep_eq_ite : ∀ v z : ℕ,
    vertHitProbStep v z =
      if z = 0 then (if v = 0 then 1 else 0)
      else if z ≤ v ∧ (v - z) % 2 = 0 then hittingTimeProb z ((v - z) / 2) else 0 := by
  intro v; induction v with
  | zero => intro z; cases z <;> simp
  | succ v ih =>
    intro z; cases z with
    | zero => simp
    | succ z =>
      rw [vertHitProbStep_succ_succ, ih (z + 2), ih z]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hcond : z + 1 ≤ v + 1 ∧ (v + 1 - (z + 1)) % 2 = 0
      · simp only [hcond, and_self, ↓reduceIte]
        set k := (v - z) / 2
        rw [show (v + 1 - (z + 1)) / 2 = k by omega]
        by_cases hk0 : k = 0
        · rw [hk0]
          have hvz : v = z := by omega
          subst hvz
          cases v with
          | zero => simp [hittingTimeProb_def]
          | succ m =>
            have h1 : ¬ (m + 1 + 2 ≤ m + 1 ∧ (m + 1 - (m + 1 + 2)) % 2 = 0) := by omega
            have h2 : m + 1 ≤ m + 1 ∧ (m + 1 - (m + 1)) % 2 = 0 := by omega
            simp only [Nat.succ_ne_zero, h1, h2, and_self, ↓reduceIte, Nat.sub_self,
              zero_add, hittingTimeProb_def, Nat.mul_zero, add_zero, Nat.choose_zero_right,
              Nat.cast_one, mul_one]
            rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)),
              div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))), pow_succ']; ring
        · have hhi : z + 2 ≤ v ∧ (v - (z + 2)) % 2 = 0 := by omega
          have hhi_k : (v - (z + 2)) / 2 = k - 1 := by omega
          cases z with
          | zero =>
            have hv0 : v ≠ 0 := by omega
            simp only [↓reduceIte, hhi, and_self, hv0, hhi_k, hittingTimeProb_def]
            rw [show 2 + 2 * (k - 1) = 2 * k by omega, show 1 + 2 * k = 2 * k + 1 by omega]
            have hch : (2 * k + 1) * (2 * k).choose (k - 1) = (2 * k + 1).choose k * k := by
              have h := Nat.add_one_mul_choose_eq (2 * k) (k - 1)
              rw [show k - 1 + 1 = k by omega] at h; exact h
            have hch' : ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).choose (k - 1) : ℝ) =
                ((2 * k + 1).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hch
            have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
            have h2k1_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
            rw [add_zero, pow_succ']
            calc
              (1 / 2 : ℝ) * (((0 + 2 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) *
                  ((2 * k).choose (k - 1) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k))
                = (((2 * k).choose (k - 1) : ℝ) / (2 * (k : ℝ))) * (2 : ℝ)⁻¹ ^ (2 * k) := by
                  push_cast; field_simp [h2k_ne]
              _ = ((0 + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1).choose k : ℝ) *
                  ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (2 * k)) := by
                  have hrat : ((2 * k).choose (k - 1) : ℝ) / (2 * (k : ℝ)) =
                      ((2 * k + 1).choose k : ℝ) / (2 * ((2 * k + 1 : ℕ) : ℝ)) := by
                    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
                    field_simp [hk_ne, h2k1_ne]
                    linarith [hch']
                  rw [hrat]; simp only [zero_add, Nat.cast_one]; ring
          | succ m =>
            have hlo : m + 1 ≤ v ∧ (v - (m + 1)) % 2 = 0 := by omega
            simp only [Nat.succ_ne_zero, ↓reduceIte, hhi, hlo, and_self, hhi_k, hittingTimeProb_def]
            rw [show m + 1 + 2 + 2 * (k - 1) = v by omega,
              show m + 1 + 2 * k = v by omega, show m + 1 + 1 + 2 * k = v + 1 by omega]
            have hab1 : (v + 1) * v.choose (k - 1) = (v + 1).choose k * k := by
              have h := Nat.add_one_mul_choose_eq v (k - 1)
              rw [show k - 1 + 1 = k by omega] at h; exact h
            have hab2 : v.choose k * (v + 1) = (v + 1).choose k * (v + 1 - k) :=
              Nat.choose_mul_succ_eq v k
            have h1r : ((v + 1 : ℕ) : ℝ) * (v.choose (k - 1) : ℝ) =
                ((v + 1).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hab1
            have h2r : (v.choose k : ℝ) * ((v + 1 : ℕ) : ℝ) =
                ((v + 1).choose k : ℝ) * ((v + 1 - k : ℕ) : ℝ) := by exact_mod_cast hab2
            have hvkr : ((v + 1 - k : ℕ) : ℝ) = (m + 1 : ℝ) + (k : ℝ) + 1 := by
              exact_mod_cast (by omega : v + 1 - k = m + 1 + k + 1)
            have hvr : (v : ℝ) = (m + 1 : ℝ) + 2 * (k : ℝ) := by
              exact_mod_cast (by omega : v = m + 1 + 2 * k)
            have hcomb : ((v + 1 : ℕ) : ℝ) *
                (((m + 1 + 2 : ℕ) : ℝ) * (v.choose (k - 1) : ℝ) +
                  ((m + 1 : ℕ) : ℝ) * (v.choose k : ℝ)) =
                ((m + 1 + 1 : ℕ) : ℝ) * (v : ℝ) * ((v + 1).choose k : ℝ) := by
              calc
                _ = ((m + 1 + 2 : ℕ) : ℝ) * (((v + 1 : ℕ) : ℝ) * (v.choose (k - 1) : ℝ)) +
                    ((m + 1 : ℕ) : ℝ) * ((v.choose k : ℝ) * ((v + 1 : ℕ) : ℝ)) := by ring
                _ = (((m + 1 + 2 : ℕ) : ℝ) * (k : ℝ) +
                    ((m + 1 : ℕ) : ℝ) * ((v + 1 - k : ℕ) : ℝ)) * ((v + 1).choose k : ℝ) := by
                  rw [h1r, h2r]; ring
                _ = _ := by rw [hvkr, hvr]; push_cast; ring
            have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
            have hv1_ne : ((v + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
            rw [pow_succ']
            have hfac : (((m + 1 + 2 : ℕ) : ℝ) * (v.choose (k - 1) : ℝ) +
                ((m + 1 : ℕ) : ℝ) * (v.choose k : ℝ)) / (v : ℝ) =
                ((m + 1 + 1 : ℕ) : ℝ) * ((v + 1).choose k : ℝ) / ((v + 1 : ℕ) : ℝ) := by
              rw [div_eq_div_iff hv_ne hv1_ne]; linarith [hcomb]
            calc
              (1 / 2 : ℝ) * (((m + 1 + 2 : ℕ) : ℝ) / (v : ℝ) * (v.choose (k - 1) : ℝ) *
                  (2 : ℝ)⁻¹ ^ v + ((m + 1 : ℕ) : ℝ) / (v : ℝ) * (v.choose k : ℝ) *
                  (2 : ℝ)⁻¹ ^ v)
                = (((m + 1 + 2 : ℕ) : ℝ) * (v.choose (k - 1) : ℝ) +
                    ((m + 1 : ℕ) : ℝ) * (v.choose k : ℝ)) / (v : ℝ) *
                  ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ v) := by ring
              _ = _ := by rw [hfac]; ring
      · have hhi : ¬ (z + 2 ≤ v ∧ (v - (z + 2)) % 2 = 0) := by omega
        have hlo : ¬ (z ≤ v ∧ (v - z) % 2 = 0) := by omega
        simp only [hcond, hhi, ↓reduceIte]
        cases z with
        | zero => simp [show v ≠ 0 by omega]
        | succ m =>
          simp only [Nat.succ_ne_zero, hlo, ↓reduceIte]; ring

theorem vertHitProbStep_eq_hittingTimeProb {z : ℕ} (hz : 1 ≤ z) (k : ℕ) :
    vertHitProbStep (z + 2 * k) z = hittingTimeProb z k := by
  rw [vertHitProbStep_eq_ite]
  have hcond : z ≤ z + 2 * k ∧ (z + 2 * k - z) % 2 = 0 := by omega
  simp [show z ≠ 0 by omega, hcond]

private lemma sum_range_vertHitProbStep_le_one :
    ∀ N z : ℕ, ∑ v ∈ Finset.range N, vertHitProbStep v z ≤ 1 := by
  intro N; induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro z; cases z with
    | zero =>
      rw [Finset.sum_range_succ']
      simp only [vertHitProbStep_zero_zero, vertHitProbStep_succ_zero, Finset.sum_const_zero,
        zero_add, le_refl]
    | succ z =>
      rw [Finset.sum_range_succ', vertHitProbStep_zero_succ, add_zero]
      simp_rw [vertHitProbStep_succ_succ]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith [ih (z + 2), ih z]

theorem summable_vertHitProbStep (z : ℕ) : Summable (fun v : ℕ ↦ vertHitProbStep v z) :=
  summable_of_sum_range_le (fun v ↦ vertHitProbStep_nonneg v z)
    (fun N ↦ sum_range_vertHitProbStep_le_one N z)

/-- The 1D simple symmetric random walk started at any `z : ℕ` hits `0` with probability `1`. -/
theorem tsum_vertHitProbStep (z : ℕ) : ∑' v : ℕ, vertHitProbStep v z = 1 := by
  set S : ℕ → ℝ := fun z ↦ ∑' v : ℕ, vertHitProbStep v z
  have hS0 : S 0 = 1 := by
    have : (fun v : ℕ ↦ vertHitProbStep v 0) = fun v ↦ if v = 0 then (1 : ℝ) else 0 :=
      funext fun v ↦ by cases v <;> simp
    change ∑' v : ℕ, vertHitProbStep v 0 = 1
    rw [this, tsum_ite_eq]
  have hS_le : ∀ n : ℕ, S n ≤ 1 := fun n ↦
    Real.tsum_le_of_sum_range_le (fun v ↦ vertHitProbStep_nonneg v n)
      (fun N ↦ sum_range_vertHitProbStep_le_one N n)
  have hS_nn : ∀ n : ℕ, 0 ≤ S n := fun n ↦ tsum_nonneg fun v ↦ vertHitProbStep_nonneg v n
  have hrec : ∀ n : ℕ, S (n + 1) = (1 / 2 : ℝ) * (S (n + 2) + S n) := fun n ↦ by
    change ∑' v : ℕ, vertHitProbStep v (n + 1) = _
    rw [(summable_vertHitProbStep (n + 1)).tsum_eq_zero_add, vertHitProbStep_zero_succ, zero_add]
    simp_rw [vertHitProbStep_succ_succ]
    rw [tsum_mul_left, (summable_vertHitProbStep (n + 2)).tsum_add (summable_vertHitProbStep n)]
  have hlin : ∀ n : ℕ, S n = 1 + (n : ℝ) * (S 1 - 1) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · simp [hS0]
      · simp
      · have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega); have hr := hrec n
        push_cast at h1 h0 ⊢; linarith
  have hS1 : S 1 = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - S 1))
      have hmul : 1 < (N : ℝ) * (1 - S 1) := by rwa [div_lt_iff₀ (by linarith)] at hN
      linarith [hS_nn N, hlin N]
    · linarith [hS_le 1]
  have h := hlin z; rw [hS1, sub_self, mul_zero, add_zero] at h; exact h

private lemma vertHitProbStep_tsum_congr {z : ℕ} (hz : 1 ≤ z) (φ : ℕ → ℝ) :
    (∑' v : ℕ, vertHitProbStep v z * φ v) =
      ∑' k : ℕ, hittingTimeProb z k * φ (z + 2 * k) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ z + 2 * k.1) ?_ ?_ ?_
  · intro k₁ k₂ h; exact Subtype.ext (by dsimp at h; omega)
  · intro v hv
    have hv' : vertHitProbStep v z ≠ 0 := left_ne_zero_of_mul (Function.mem_support.mp hv)
    rw [vertHitProbStep_eq_ite] at hv'
    simp only [show z ≠ 0 by omega, ↓reduceIte] at hv'
    by_cases hc : z ≤ v ∧ (v - z) % 2 = 0
    · refine ⟨⟨(v - z) / 2, ?_⟩, ?_⟩
      · rw [Function.mem_support]
        have hveq : z + 2 * ((v - z) / 2) = v := by omega
        rw [← vertHitProbStep_eq_hittingTimeProb hz ((v - z) / 2), hveq]
        exact Function.mem_support.mp hv
      · dsimp; omega
    · simp [hc] at hv'
  · intro k
    rw [vertHitProbStep_eq_hittingTimeProb hz k.1]

theorem summable_hittingTimeProb {z : ℕ} (hz : 1 ≤ z) :
    Summable (fun k : ℕ ↦ hittingTimeProb z k) :=
  ((summable_vertHitProbStep z).comp_injective
    (show Function.Injective (fun k : ℕ ↦ z + 2 * k) from fun k₁ k₂ h ↦ by dsimp at h; omega)).congr
      fun k ↦ vertHitProbStep_eq_hittingTimeProb hz k

/-- The Ballot/Kemperman first-passage probabilities sum to `1` for every `z ≥ 1`. -/
theorem tsum_hittingTimeProb {z : ℕ} (hz : 1 ≤ z) : ∑' k : ℕ, hittingTimeProb z k = 1 := by
  have h := vertHitProbStep_tsum_congr hz (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h; rw [← h, tsum_vertHitProbStep z]

/-- Explicit constant `e^{1/4} (32 + 1/4)` in the `O(1/z)` vertical hitting-time moment bound. -/
noncomputable def hittingTimeInvSqrtConst : ℝ := Real.exp (1 / 4) * (32 + 1 / 4)

/-- Definitional expansion of `hittingTimeInvSqrtConst`. -/
theorem hittingTimeInvSqrtConst_def :
    hittingTimeInvSqrtConst = Real.exp (1 / 4) * (32 + 1 / 4) := (rfl)

theorem hittingTimeInvSqrtConst_pos : 0 < hittingTimeInvSqrtConst := by
  rw [hittingTimeInvSqrtConst_def]; positivity

/-- Summability of `k ↦ hittingTimeProb z k / √(z + 2k)` for `z ≥ 1`. -/
theorem summable_hittingTimeProb_div_sqrt {z : ℕ} (hz : 1 ≤ z) :
    Summable (fun k : ℕ ↦ hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ)) :=
  (summable_hittingTimeProb hz).of_nonneg_of_le
    (fun k ↦ div_nonneg (hittingTimeProb_nonneg z k) (Real.sqrt_nonneg _)) fun k ↦ by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((z + 2 * k : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast (by omega : 1 ≤ z + 2 * k)
      exact div_le_self (hittingTimeProb_nonneg z k) h1

/-- Explicit `O(1/z)` inverse-square-root moment bound (`\label{prop:hsp-hitting-time-moment}`). -/
theorem tsum_hittingTimeProb_div_sqrt_le {z : ℕ} (hz : 1 ≤ z) :
    ∑' k : ℕ, hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ) ≤
      hittingTimeInvSqrtConst / (z : ℝ) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
  have hterm : ∀ k : ℕ, hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ) ≤
      Real.exp (1 / 4) * ((z : ℝ) / ((z + 2 * k : ℕ) : ℝ) ^ 2 *
        Real.exp (-((z : ℝ) ^ 2 / (4 * ((z + 2 * k : ℕ) : ℝ))))) := fun k ↦ by
    set n := z + 2 * k
    have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hgb := binomial_gaussian_bound hn (by omega : k ≤ n)
    have hdiff : ((n : ℝ) / 2 - (k : ℝ)) ^ 2 / (n : ℝ) = (z : ℝ) ^ 2 / (4 * (n : ℝ)) := by
      have hnr : (n : ℝ) = (z : ℝ) + 2 * (k : ℝ) := by exact_mod_cast rfl
      rw [hnr]; field_simp [hn_pos.ne']; ring
    rw [hdiff] at hgb
    have hsq : (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt hn_pos.le).symm.trans_le
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
    rw [hittingTimeProb_def]
    calc
      (z : ℝ) / (n : ℝ) * (n.choose k : ℝ) * (2 : ℝ)⁻¹ ^ n / Real.sqrt (n : ℝ)
        = (z : ℝ) / (n : ℝ) / Real.sqrt (n : ℝ) * ((n.choose k : ℝ) * (2 : ℝ)⁻¹ ^ n) := by ring
      _ ≤ (z : ℝ) / (n : ℝ) / Real.sqrt (n : ℝ) *
            (Real.exp (1 / 4) / Real.sqrt ((n : ℝ) + 1) *
              Real.exp (-((z : ℝ) ^ 2 / (4 * (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left hgb (by positivity)
      _ = Real.exp (1 / 4) * ((z : ℝ) / ((n : ℝ) * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n : ℝ))) *
            Real.exp (-((z : ℝ) ^ 2 / (4 * (n : ℝ))))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) (Real.exp_nonneg _)
          rw [sq]
          exact div_le_div_of_nonneg_left hz_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hsq hn_pos.le)
  have hsmall : ∀ k : ℕ, hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ) ≤
      Real.exp (1 / 4) * 32 / (z : ℝ) ^ 3 := fun k ↦ by
    set n := z + 2 * k
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ n)
    set u : ℝ := (z : ℝ) ^ 2 / (4 * (n : ℝ))
    have hu_pos : 0 < u := by positivity
    have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
      rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hu_pos), ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos u)]
      linarith [Real.quadratic_le_exp_of_nonneg hu_pos.le]
    calc
      _ ≤ Real.exp (1 / 4) * ((z : ℝ) / (n : ℝ) ^ 2 * (2 / u ^ 2)) :=
        (hterm k).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_neg (by positivity)) (Real.exp_nonneg _))
      _ = Real.exp (1 / 4) * 32 / (z : ℝ) ^ 3 := by
        simp only [u]; field_simp [hz_pos.ne', hn_pos.ne']; ring
  refine Real.tsum_le_of_sum_range_le
    (fun k ↦ div_nonneg (hittingTimeProb_nonneg z k) (Real.sqrt_nonneg _)) fun N ↦ ?_
  by_cases hN : N ≤ z ^ 2
  · have hsum_le : ∑ k ∈ Finset.range N,
        hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ) ≤
        ∑ _k ∈ Finset.range N, (Real.exp (1 / 4) * 32 / (z : ℝ) ^ 3) :=
      Finset.sum_le_sum fun k _ ↦ hsmall k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    calc
      _ ≤ (N : ℝ) * (Real.exp (1 / 4) * 32 / (z : ℝ) ^ 3) := hsum_le
      _ ≤ ((z ^ 2 : ℕ) : ℝ) * (Real.exp (1 / 4) * 32 / (z : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
      _ = Real.exp (1 / 4) * 32 / (z : ℝ) := by push_cast; field_simp [hz_pos.ne']
      _ ≤ hittingTimeInvSqrtConst / (z : ℝ) := by
          rw [hittingTimeInvSqrtConst_def]
          exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (1 / 4 : ℝ)]) hz_pos.le
  · push Not at hN
    rw [← Finset.sum_range_add_sum_Ico _ hN.le]
    have hhead : ∑ k ∈ Finset.range (z ^ 2),
        hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ) ≤
        Real.exp (1 / 4) * 32 / (z : ℝ) := by
      have hsum_le : ∑ k ∈ Finset.range (z ^ 2),
          hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ) ≤
          ∑ _k ∈ Finset.range (z ^ 2), (Real.exp (1 / 4) * 32 / (z : ℝ) ^ 3) :=
        Finset.sum_le_sum fun k _ ↦ hsmall k
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      calc _ ≤ ((z ^ 2 : ℕ) : ℝ) * (Real.exp (1 / 4) * 32 / (z : ℝ) ^ 3) := hsum_le
        _ = _ := by push_cast; field_simp [hz_pos.ne']
    have htail_pt : ∀ k ∈ Finset.Ico (z ^ 2) N,
        hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ) ≤
          Real.exp (1 / 4) * (z : ℝ) / 4 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := by nlinarith [(Finset.mem_Ico.mp hk).1]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hquad : 4 * (k : ℝ) * ((k : ℝ) + 1) ≤ ((z + 2 * k : ℕ) : ℝ) ^ 2 := by
        have hge : (2 * (k : ℝ) + 1) ≤ ((z + 2 * k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * k + 1 ≤ z + 2 * k)
        nlinarith
      have hexp_nn : 0 ≤ (z : ℝ) ^ 2 / (4 * ((z + 2 * k : ℕ) : ℝ)) := by positivity
      have hexp1 : Real.exp (-((z : ℝ) ^ 2 / (4 * ((z + 2 * k : ℕ) : ℝ)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      calc
        _ ≤ Real.exp (1 / 4) * ((z : ℝ) / ((z + 2 * k : ℕ) : ℝ) ^ 2 * 1) :=
            (hterm k).trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (Real.exp_nonneg _))
        _ ≤ Real.exp (1 / 4) * ((z : ℝ) / (4 * (k : ℝ) * ((k : ℝ) + 1))) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hz_pos.le (by positivity) hquad) (Real.exp_nonneg _)
        _ = Real.exp (1 / 4) * (z : ℝ) / 4 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
    have htele : ∑ k ∈ Finset.Ico (z ^ 2) N, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        1 / ((z ^ 2 : ℕ) : ℝ) - 1 / (N : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hgen : ∀ j : ℕ, ∑ i ∈ Finset.range j,
          (1 / ((z ^ 2 + i : ℕ) : ℝ) - 1 / ((z ^ 2 + i + 1 : ℕ) : ℝ)) =
          1 / ((z ^ 2 : ℕ) : ℝ) - 1 / ((z ^ 2 + j : ℕ) : ℝ) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have h := hgen (N - z ^ 2)
      rw [show z ^ 2 + (N - z ^ 2) = N by omega] at h
      exact h
    have htail : ∑ k ∈ Finset.Ico (z ^ 2) N,
        hittingTimeProb z k / Real.sqrt ((z + 2 * k : ℕ) : ℝ) ≤
        Real.exp (1 / 4) * (1 / 4) / (z : ℝ) :=
      calc
        _ ≤ Real.exp (1 / 4) * (z : ℝ) / 4 * (1 / ((z ^ 2 : ℕ) : ℝ) - 1 / (N : ℝ)) := by
            rw [← htele, Finset.mul_sum]; exact Finset.sum_le_sum htail_pt
        _ ≤ Real.exp (1 / 4) * (z : ℝ) / 4 * (1 / ((z ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ = _ := by push_cast; field_simp [hz_pos.ne']
    rw [hittingTimeInvSqrtConst_def]
    linarith [show Real.exp (1 / 4) * (32 + 1 / 4) / (z : ℝ) =
      Real.exp (1 / 4) * 32 / (z : ℝ) + Real.exp (1 / 4) * (1 / 4) / (z : ℝ) by ring]

/-- Moment bound indexed directly over `v : ℕ` (`vertHitProbStep v z / √v`). -/
theorem tsum_vertHitProbStep_div_sqrt_le {z : ℕ} (hz : 1 ≤ z) :
    ∑' v : ℕ, vertHitProbStep v z / Real.sqrt (v : ℝ) ≤ hittingTimeInvSqrtConst / (z : ℝ) := by
  have h := vertHitProbStep_tsum_congr hz (fun v ↦ (Real.sqrt (v : ℝ))⁻¹)
  simp_rw [← div_eq_mul_inv] at h; rw [h]; exact tsum_hittingTimeProb_div_sqrt_le hz

end HittingTime1D

/-! ### Negative Binomial Normalization and Lazy-Walk Pascal Identities -/

section LazyWalkPascal

/-- Pascal-shift sum identity used in finite-step lazy-walk decompositions. -/
theorem sum_range_choose_pascal (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f (k + 1)) +
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k) =
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * f k := by
  have hL1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f (k + 1) =
      (∑ k ∈ Finset.range n, (n.choose k : ℝ) * f (k + 1)) + f (n + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hL2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k =
      (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * f (k + 1)) + f 0 := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hR : ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * f k =
      (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * f (k + 1)) + f 0 + f (n + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
      Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hmid : (∑ k ∈ Finset.range n, (n.choose k : ℝ) * f (k + 1)) +
      (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * f (k + 1)) =
      ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ', Nat.cast_add]; ring
  rw [hL1, hL2, hR]; linarith

/-- Hockey-stick binomial identity: `∑_{b=0}^g C(b + m, b) = C(g + m + 1, g)`. -/
theorem sum_range_choose_hockey (m g : ℕ) :
    ∑ b ∈ Finset.range (g + 1), (b + m).choose b = (g + m + 1).choose g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ, ih, show g + 1 + m = g + m + 1 by omega]
    have h := Nat.choose_succ_succ' (g + m + 1) g
    linarith [h]

/-- Summability and unit total mass of the negative binomial distribution (`0 < p ≤ 1`). -/
theorem summable_negBinom_and_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ m : ℕ,
      Summable (fun g : ℕ ↦ ((g + m).choose g : ℝ) * p ^ (m + 1) * (1 - p) ^ g) ∧
      ∑' g : ℕ, ((g + m).choose g : ℝ) * p ^ (m + 1) * (1 - p) ^ g = 1 := by
  have hlt : 1 - p < 1 := by linarith
  have hnn : 0 ≤ 1 - p := by linarith
  have hsum_1 : Summable (fun a : ℕ ↦ p * (1 - p) ^ a) :=
    (summable_geometric_of_lt_one hnn hlt).mul_left p
  have htsum_1 : ∑' a : ℕ, p * (1 - p) ^ a = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hnn hlt, sub_sub_cancel]; field_simp [hp0.ne']
  intro m; induction m with
  | zero =>
    have hterm : (fun g : ℕ ↦ ((g + 0).choose g : ℝ) * p ^ 1 * (1 - p) ^ g) =
        fun g ↦ p * (1 - p) ^ g := funext fun g ↦ by simp
    rw [hterm]; exact ⟨hsum_1, htsum_1⟩
  | succ k ih =>
    obtain ⟨hsum_k, htsum_k⟩ := ih
    let f₁ : ℕ → ℝ := fun a ↦ p * (1 - p) ^ a
    let fₖ : ℕ → ℝ := fun b ↦ ((b + k).choose b : ℝ) * p ^ (k + 1) * (1 - p) ^ b
    have hprod : Summable (fun q : ℕ × ℕ ↦ f₁ q.1 * fₖ q.2) :=
      Summable.mul_of_nonneg hsum_1 hsum_k
        (fun _ ↦ mul_nonneg hp0.le (pow_nonneg hnn _))
        (fun _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
          (pow_nonneg hnn _))
    have hcoef : ∀ g : ℕ, ∑ a ∈ Finset.range (g + 1), f₁ a * fₖ (g - a) =
        ((g + (k + 1)).choose g : ℝ) * p ^ (k + 2) * (1 - p) ^ g := fun g ↦ by
      have h1 : ∀ a ∈ Finset.range (g + 1), f₁ a * fₖ (g - a) =
          ((g - a + k).choose (g - a) : ℝ) * (p ^ (k + 2) * (1 - p) ^ g) := fun a ha ↦ by
        have hag : a ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hpow : (1 - p) ^ a * (1 - p) ^ (g - a) = (1 - p) ^ g := by
          rw [← pow_add, Nat.add_sub_of_le hag]
        dsimp [f₁, fₖ]
        calc
          _ = ((g - a + k).choose (g - a) : ℝ) * ((p * p ^ (k + 1)) *
                ((1 - p) ^ a * (1 - p) ^ (g - a))) := by ring
          _ = _ := by rw [← pow_succ', hpow]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      have hrev : ∑ a ∈ Finset.range (g + 1), ((g - a + k).choose (g - a) : ℝ) =
          ∑ b ∈ Finset.range (g + 1), ((b + k).choose b : ℝ) := by
        rw [← Finset.sum_range_reflect (fun b ↦ ((b + k).choose b : ℝ)) (g + 1)]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [show g + 1 - 1 - a = g - a by omega]
      rw [hrev]
      have hhk : (∑ b ∈ Finset.range (g + 1), ((b + k).choose b : ℝ)) =
          ((g + k + 1).choose g : ℝ) := by exact_mod_cast sum_range_choose_hockey k g
      rw [hhk, show g + (k + 1) = g + k + 1 by omega]; ring
    refine ⟨(summable_sum_mul_range_of_summable_mul hprod).congr hcoef, ?_⟩
    have hmul := hsum_1.tsum_mul_tsum_eq_tsum_sum_range hsum_k hprod
    have hcongr : ∑' g : ℕ, ∑ a ∈ Finset.range (g + 1), f₁ a * fₖ (g - a) =
        ∑' g : ℕ, ((g + (k + 1)).choose g : ℝ) * p ^ (k + 2) * (1 - p) ^ g :=
      tsum_congr hcoef
    rw [← hcongr, ← hmul, htsum_1, htsum_k, mul_one]

/-- Shared diagonal equivalence `ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1)` grouping `(k, g)` by `n = k + g`. -/
private def diagEquiv : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) where
  toFun q := ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
  invFun s := (s.2.1, s.1 - s.2.1)
  left_inv q := by ext <;> simp
  right_inv s := by
    rcases s with ⟨n, ⟨k, hk⟩⟩
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    have hsum : k + (n - k) = n := Nat.add_sub_of_le hkn
    refine Sigma.ext hsum ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hsum)).mpr rfl

/-- Lazy-walk Pascal expansion: any 1D hitting-time recurrence `M` with vertical activity
probability `p` and holding probability `1 - p` expands in terms of `vertHitProbStep`. -/
theorem lazyHitRec_eq_sum {M : ℕ → ℕ → ℝ} {p : ℝ}
    (h00 : M 0 0 = 1) (h0s : ∀ z, M 0 (z + 1) = 0) (hs0 : ∀ n, M (n + 1) 0 = 0)
    (hrec : ∀ n z, M (n + 1) (z + 1) =
      (p / 2) * (M n (z + 2) + M n z) + (1 - p) * M n (z + 1)) :
    ∀ n z : ℕ, M (n + 1) (z + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - k) *
        vertHitProbStep (k + 1) (z + 1) := by
  intro n; induction n with
  | zero =>
    intro z
    rw [hrec 0 z, h0s (z + 1), zero_add, h0s z, mul_zero, add_zero]
    simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
      pow_one, Nat.sub_self, pow_zero, mul_one]
    cases z with
    | zero => rw [h00, vertHitProbStep_succ_succ, vertHitProbStep_zero_succ,
        vertHitProbStep_zero_zero]; ring
    | succ z => rw [h0s z, vertHitProbStep_succ_succ, vertHitProbStep_zero_succ,
        vertHitProbStep_zero_succ]; ring
  | succ n ih =>
    intro z
    rw [hrec (n + 1) z, ih (z + 1), ih z]
    have hz_term : M (n + 1) z =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - k) *
          vertHitProbStep (k + 1) z := by
      cases z with
      | zero => rw [hs0 n]; symm; exact Finset.sum_eq_zero fun k _ ↦ by simp
      | succ m => exact ih m
    rw [hz_term]
    have h1 : (p / 2) * ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ (k + 1) *
          (1 - p) ^ (n - k) * vertHitProbStep (k + 1) (z + 2)) +
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - k) *
          vertHitProbStep (k + 1) z) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (p ^ ((k + 1) + 1) * (1 - p) ^ (n + 1 - (k + 1)) *
            vertHitProbStep ((k + 1) + 1) (z + 1)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
      conv_rhs => rw [vertHitProbStep_succ_succ (k + 1) z]
      rw [pow_succ]; ring
    have h2 : (1 - p) * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ (k + 1) *
          (1 - p) ^ (n - k) * vertHitProbStep (k + 1) (z + 1) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (p ^ (k + 1) * (1 - p) ^ (n + 1 - k) * vertHitProbStep (k + 1) (z + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
    rw [h1, h2]
    rw [sum_range_choose_pascal n (fun k ↦
      p ^ (k + 1) * (1 - p) ^ (n + 1 - k) * vertHitProbStep (k + 1) (z + 1))]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unit total hitting probability for any lazy 1D hitting-time recurrence with `0 < p ≤ 1`. -/
theorem tsum_lazyHitRec_eq_one {M : ℕ → ℕ → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h00 : M 0 0 = 1) (h0s : ∀ z, M 0 (z + 1) = 0) (hs0 : ∀ n, M (n + 1) 0 = 0)
    (hrec : ∀ n z, M (n + 1) (z + 1) =
      (p / 2) * (M n (z + 2) + M n z) + (1 - p) * M n (z + 1)) (z : ℕ) :
    Summable (fun n : ℕ ↦ M n z) ∧ ∑' n : ℕ, M n z = 1 := by
  have h1p : 0 ≤ 1 - p := by linarith
  cases z with
  | zero =>
    have heq : (fun n : ℕ ↦ M n 0) = fun n ↦ if n = 0 then (1 : ℝ) else 0 := funext fun n ↦ by
      cases n <;> simp [h00, hs0]
    rw [heq]; exact ⟨summable_of_ne_finset_zero (s := {0}) (fun _ h ↦ by simp_all), tsum_ite_eq 0 1⟩
  | succ z =>
    have hexp := lazyHitRec_eq_sum h00 h0s hs0 hrec
    let w : ℕ → ℝ := fun k ↦ vertHitProbStep (k + 1) (z + 1)
    let term : ℕ × ℕ → ℝ := fun q ↦
      (((q.2 + q.1).choose q.2 : ℝ) * p ^ (q.1 + 1) * (1 - p) ^ q.2) * w q.1
    have hterm_nn : ∀ q, 0 ≤ term q := fun q ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
        (pow_nonneg h1p _)) (vertHitProbStep_nonneg _ _)
    have hrow_sum : ∀ k : ℕ, Summable (fun g ↦ term (k, g)) := fun k ↦
      (summable_negBinom_and_tsum hp0 hp1 k).1.mul_right (w k)
    have hrow_tsum : ∀ k : ℕ, ∑' g : ℕ, term (k, g) = w k := fun k ↦ by
      change ∑' g : ℕ, (((g + k).choose g : ℝ) * p ^ (k + 1) * (1 - p) ^ g) * w k = w k
      rw [tsum_mul_right, (summable_negBinom_and_tsum hp0 hp1 k).2, one_mul]
    have houter : Summable (fun k : ℕ ↦ ∑' g : ℕ, term (k, g)) := by
      simp_rw [hrow_tsum]
      exact (summable_vertHitProbStep (z + 1)).comp_injective Nat.succ_injective
    have hprod_sum : Summable term :=
      (summable_prod_of_nonneg hterm_nn).mpr ⟨hrow_sum, houter⟩
    have hsum_val : ∑' q : ℕ × ℕ, term q = 1 := by
      rw [hprod_sum.tsum_prod]
      simp_rw [hrow_tsum]
      have hs := (summable_vertHitProbStep (z + 1)).tsum_eq_zero_add
      rw [vertHitProbStep_zero_succ, zero_add] at hs
      rw [← hs, tsum_vertHitProbStep (z + 1)]
    have hsig : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ term (diagEquiv.symm s)) :=
      diagEquiv.symm.summable_iff.mpr hprod_sum
    have hM_eq : ∀ n : ℕ, ∑ j : Fin (n + 1), term (diagEquiv.symm ⟨n, j⟩) = M (n + 1) (z + 1) := by
      intro n
      rw [hexp n z]
      have heq : (∑ j : Fin (n + 1), term (diagEquiv.symm ⟨n, j⟩)) =
          ∑ k ∈ Finset.range (n + 1), term (k, n - k) := by
        simpa [diagEquiv] using
          (Fin.sum_univ_eq_sum_range (fun k ↦ term (k, n - k)) (n + 1))
      rw [heq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [term, w]
      rw [show n - k + k = n by omega, Nat.choose_symm_of_eq_add (by omega : n = (n - k) + k)]
    have hshift : Summable (fun n : ℕ ↦ M (n + 1) (z + 1)) :=
      hsig.sigma.congr fun n ↦ by rw [tsum_fintype, hM_eq n]
    have hM_sum : Summable (fun n : ℕ ↦ M n (z + 1)) := (summable_nat_add_iff 1).mp hshift
    refine ⟨hM_sum, ?_⟩
    rw [hM_sum.tsum_eq_zero_add, h0s z, zero_add]
    have hts : ∑' n : ℕ, M (n + 1) (z + 1) =
        ∑' s : Σ n : ℕ, Fin (n + 1), term (diagEquiv.symm s) := by
      rw [hsig.tsum_sigma]
      exact tsum_congr fun n ↦ by rw [tsum_fintype, hM_eq n]
    rw [hts, diagEquiv.symm.tsum_eq term, hsum_val]

/-- `O(1/z)` inverse-square-root moment bound for any lazy 1D hitting-time recurrence
with `0 < p ≤ 1`. -/
theorem tsum_lazyHitRec_div_sqrt_le {M : ℕ → ℕ → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h00 : M 0 0 = 1) (h0s : ∀ z, M 0 (z + 1) = 0) (hs0 : ∀ n, M (n + 1) 0 = 0)
    (hrec : ∀ n z, M (n + 1) (z + 1) =
      (p / 2) * (M n (z + 2) + M n z) + (1 - p) * M n (z + 1)) {z : ℕ} (hz : 1 ≤ z) :
    Summable (fun n : ℕ ↦ M n z / Real.sqrt (n : ℝ)) ∧
      ∑' n : ℕ, M n z / Real.sqrt (n : ℝ) ≤ hittingTimeInvSqrtConst / (z : ℝ) := by
  have h1p : 0 ≤ 1 - p := by linarith
  obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
  have hexp := lazyHitRec_eq_sum h00 h0s hs0 hrec
  obtain ⟨hM_sum, _⟩ := tsum_lazyHitRec_eq_one hp0 hp1 h00 h0s hs0 hrec (z' + 1)
  have hM_nn : ∀ n, 0 ≤ M n (z' + 1) := fun n ↦ by
    cases n with
    | zero => rw [h0s]
    | succ n =>
      rw [hexp n z']
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
          (pow_nonneg h1p _)) (vertHitProbStep_nonneg _ _)
  have hdiv_sum : Summable (fun n : ℕ ↦ M n (z' + 1) / Real.sqrt (n : ℝ)) :=
    hM_sum.of_nonneg_of_le (fun n ↦ div_nonneg (hM_nn n) (Real.sqrt_nonneg _)) fun n ↦ by
      cases n with
      | zero => simp [h0s]
      | succ n =>
        have h1 : (1 : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          exact_mod_cast (by omega : 1 ≤ n + 1)
        exact div_le_self (hM_nn (n + 1)) h1
  refine ⟨hdiv_sum, ?_⟩
  let w : ℕ → ℝ := fun k ↦ vertHitProbStep (k + 1) (z' + 1) / Real.sqrt ((k + 1 : ℕ) : ℝ)
  let term : ℕ × ℕ → ℝ := fun q ↦
    (((q.2 + q.1).choose q.2 : ℝ) * p ^ (q.1 + 1) * (1 - p) ^ q.2) * w q.1
  have hterm_nn : ∀ q, 0 ≤ term q := fun q ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
      (pow_nonneg h1p _)) (div_nonneg (vertHitProbStep_nonneg _ _) (Real.sqrt_nonneg _))
  have hrow_sum : ∀ k : ℕ, Summable (fun g ↦ term (k, g)) := fun k ↦
    (summable_negBinom_and_tsum hp0 hp1 k).1.mul_right (w k)
  have hrow_tsum : ∀ k : ℕ, ∑' g : ℕ, term (k, g) = w k := fun k ↦ by
    change ∑' g : ℕ, (((g + k).choose g : ℝ) * p ^ (k + 1) * (1 - p) ^ g) * w k = w k
    rw [tsum_mul_right, (summable_negBinom_and_tsum hp0 hp1 k).2, one_mul]
  have hv_div_sum : Summable (fun v : ℕ ↦ vertHitProbStep v (z' + 1) / Real.sqrt (v : ℝ)) :=
    (summable_vertHitProbStep (z' + 1)).of_nonneg_of_le
      (fun v ↦ div_nonneg (vertHitProbStep_nonneg _ _) (Real.sqrt_nonneg _)) fun v ↦ by
        cases v with
        | zero => simp
        | succ v =>
          have h1 : (1 : ℝ) ≤ Real.sqrt ((v + 1 : ℕ) : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            exact_mod_cast (by omega : 1 ≤ v + 1)
          exact div_le_self (vertHitProbStep_nonneg _ _) h1
  have houter : Summable (fun k : ℕ ↦ ∑' g : ℕ, term (k, g)) := by
    simp_rw [hrow_tsum]
    exact hv_div_sum.comp_injective Nat.succ_injective
  have hprod_sum : Summable term :=
    (summable_prod_of_nonneg hterm_nn).mpr ⟨hrow_sum, houter⟩
  have hsig : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ term (diagEquiv.symm s)) :=
    diagEquiv.symm.summable_iff.mpr hprod_sum
  have hmaj_sum : Summable (fun n : ℕ ↦ ∑ j : Fin (n + 1), term (diagEquiv.symm ⟨n, j⟩)) :=
    hsig.sigma.congr fun n ↦ by rw [tsum_fintype]
  have hpt_le : ∀ n : ℕ, M (n + 1) (z' + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      ∑ j : Fin (n + 1), term (diagEquiv.symm ⟨n, j⟩) := fun n ↦ by
    have heq : (∑ j : Fin (n + 1), term (diagEquiv.symm ⟨n, j⟩)) =
        ∑ k ∈ Finset.range (n + 1), term (k, n - k) := by
      simpa [diagEquiv] using
        (Fin.sum_univ_eq_sum_range (fun k ↦ term (k, n - k)) (n + 1))
    rw [heq, hexp n z', Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [term, w]
    rw [show n - k + k = n by omega, Nat.choose_symm_of_eq_add (by omega : n = (n - k) + k),
      mul_div_assoc]
    have hsqrt : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k + 1 ≤ n + 1))
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (vertHitProbStep_nonneg _ _)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) hsqrt)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg h1p _))
  rw [hdiv_sum.tsum_eq_zero_add, h0s z', zero_div, zero_add]
  have h1 : ∑' n : ℕ, M (n + 1) (z' + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      ∑' n : ℕ, ∑ j : Fin (n + 1), term (diagEquiv.symm ⟨n, j⟩) :=
    (hdiv_sum.comp_injective Nat.succ_injective).tsum_le_tsum hpt_le hmaj_sum
  have h2 : ∑' n : ℕ, ∑ j : Fin (n + 1), term (diagEquiv.symm ⟨n, j⟩) = ∑' q, term q := by
    rw [← diagEquiv.symm.tsum_eq term, hsig.tsum_sigma]
    exact tsum_congr fun n ↦ by rw [tsum_fintype]
  have h3 : ∑' q, term q = ∑' v : ℕ, vertHitProbStep v (z' + 1) / Real.sqrt (v : ℝ) := by
    rw [hprod_sum.tsum_prod]
    simp_rw [hrow_tsum]
    have hs := hv_div_sum.tsum_eq_zero_add
    rw [vertHitProbStep_zero_succ, zero_div, zero_add] at hs
    exact hs.symm
  exact (h1.trans_eq (h2.trans h3)).trans (tsum_vertHitProbStep_div_sqrt_le (Nat.succ_pos z'))

end LazyWalkPascal

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Concrete witness: `hittingTimeProb 1 0 = 1 / 2`. -/
theorem hittingTimeProb_one_zero : hittingTimeProb 1 0 = 1 / 2 := by
  rw [hittingTimeProb_def]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
