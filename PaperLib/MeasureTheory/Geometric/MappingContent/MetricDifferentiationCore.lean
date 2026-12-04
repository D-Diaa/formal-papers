/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Geometric.MappingContent.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Gauge

/-!
# Quantitative Metric Differentiation Core Lemmas

This module proves the three analytic building blocks used in the unconditional proof of the
Azzam–Schul quantitative metric differentiation packing theorem (J. Azzam and R. Schul,
*A quantitative metric differentiation theorem*, *Proc. Amer. Math. Soc.* **142** (2014),
`doi:10.1090/s0002-9939-2014-11874-0`, Theorem 1.1):

1. One-dimensional discrete dyadic submartingale energy telescoping (`sum_oscEnergy_total_le`)
   and linear approximation on intervals of small oscillation energy
   (`oneDim_linear_approx_of_oscEnergy_le`).
2. The dyadic $1/3$-shift covering lemma (`exists_shifted_dyadic_cover`).
3. Carathéodory–Minkowski gauge smoothing (`exists_seminorm_approx_of_homogeneous`).

## References

- J. Azzam and R. Schul, *A quantitative metric differentiation theorem*, *Proc. Amer. Math. Soc.*
  **142** (2014), 1923–1932, `doi:10.1090/s0002-9939-2014-11874-0`.
-/

public section

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section Step1OneDim

/-- Dyadic chord speed `2^k * dist (g (j * 2^(-k))) (g ((j + 1) * 2^(-k)))` of a 1D curve `g`. -/
noncomputable def dyadicSpeed {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (k : ℕ) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ k * dist (g ((j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))))
    (g (((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ))))

/-- Definitional unfolding of `PaperLib.MeasureTheory.dyadicSpeed`. -/
theorem dyadicSpeed_def {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y) (k : ℕ) (j : ℤ) :
    dyadicSpeed g k j = (2 : ℝ) ^ k * dist (g ((j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))))
      (g (((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))) := by rfl

/-- Dyadic chord speed is nonnegative. -/
theorem dyadicSpeed_nonneg {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (k : ℕ) (j : ℤ) : 0 ≤ dyadicSpeed g k j := by
  unfold dyadicSpeed; positivity

/-- Dyadic chord speed of a constant curve is zero. -/
@[simp]
theorem dyadicSpeed_const {Y : Type*} [PseudoMetricSpace Y] (y₀ : Y) (k : ℕ) (j : ℤ) :
    dyadicSpeed (fun _ ↦ y₀) k j = 0 := by
  simp [dyadicSpeed]

/-- Dyadic chord speed of a `1`-Lipschitz curve is at most `1`. -/
theorem dyadicSpeed_le_one {Y : Type*} [PseudoMetricSpace Y] {g : ℝ → Y}
    (hg : LipschitzWith 1 g) (k : ℕ) (j : ℤ) : dyadicSpeed g k j ≤ 1 := by
  unfold dyadicSpeed
  have hlip := hg.dist_le_mul ((j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
    (((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  have hsub : (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) - ((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
      -(2 : ℝ) ^ (-(k : ℤ)) := by push_cast; ring
  rw [hsub, abs_neg, abs_of_pos (by positivity)] at hlip
  calc (2 : ℝ) ^ k * dist _ _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) := by gcongr
    _ = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]

private lemma dyadicSpeed_submartingale {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (k : ℕ) (j : ℤ) :
    dyadicSpeed g k j ≤
      (dyadicSpeed g (k + 1) (2 * j) + dyadicSpeed g (k + 1) (2 * j + 1)) / 2 := by
  unfold dyadicSpeed
  have h2k : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  have hp0 : (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
      ((2 * j : ℤ) : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [h2k]; push_cast; ring
  have hp2 : ((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
      ((2 * j + 1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [h2k]; push_cast; ring
  have htri := dist_triangle (g (((2 * j : ℤ) : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))))
    (g (((2 * j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))))
    (g (((2 * j + 1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))))
  rw [hp0, hp2]
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  rw [hpow]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  nlinarith

/-- Elementary quadratic submartingale inequality: if `0 ≤ a ≤ (b₁ + b₂) / 2`, then
`((b₁ - a)^2 + (b₂ - a)^2) / 2 ≤ (b₁^2 + b₂^2) / 2 - a^2`. -/
private lemma sq_jump_le_sub_sq {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hsub : a ≤ (b₁ + b₂) / 2) :
    ((b₁ - a) ^ 2 + (b₂ - a) ^ 2) / 2 ≤ (b₁ ^ 2 + b₂ ^ 2) / 2 - a ^ 2 := by
  nlinarith

/-- Integer dyadic index range `[-R * 2^k, R * 2^k)` covering `[-R, R]`. -/
def intRange (R k : ℕ) : Finset ℤ :=
  Finset.Ico (-(R : ℤ) * (2 : ℤ) ^ k) ((R : ℤ) * (2 : ℤ) ^ k)

/-- Definitional unfolding of `PaperLib.MeasureTheory.intRange`. -/
theorem intRange_def (R k : ℕ) :
    intRange R k = Finset.Ico (-(R : ℤ) * (2 : ℤ) ^ k) ((R : ℤ) * (2 : ℤ) ^ k) := by rfl

/-- The dyadic index range for `R = 0` is empty. -/
@[simp]
theorem intRange_zero_left (k : ℕ) : intRange 0 k = ∅ := by
  simp [intRange]

/-- Splitting a sum over `intRange R (k + 1)` into even and odd indices over `intRange R k`. -/
private lemma sum_intRange_succ (R k : ℕ) (φ : ℤ → ℝ) :
    ∑ j ∈ intRange R (k + 1), φ j =
      ∑ j ∈ intRange R k, (φ (2 * j) + φ (2 * j + 1)) := by
  have h2k : (R : ℤ) * (2 : ℤ) ^ (k + 1) = 2 * ((R : ℤ) * (2 : ℤ) ^ k) := by rw [pow_succ]; ring
  have h2k' : -(R : ℤ) * (2 : ℤ) ^ (k + 1) = 2 * (-(R : ℤ) * (2 : ℤ) ^ k) := by rw [pow_succ]; ring
  have hbij : ∑ j ∈ intRange R (k + 1), φ j =
      ∑ p ∈ intRange R k ×ˢ (Finset.univ : Finset Bool),
        φ (if p.2 then 2 * p.1 + 1 else 2 * p.1) := by
    refine (Finset.sum_bij (fun p _ ↦ if p.2 then 2 * p.1 + 1 else 2 * p.1) ?_ ?_ ?_ ?_).symm
    · intro ⟨j, b⟩ hj
      simp only [Finset.mem_product, intRange, Finset.mem_Ico, Finset.mem_univ, and_true] at hj ⊢
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · intro ⟨j₁, b₁⟩ _ ⟨j₂, b₂⟩ _ h
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact Prod.ext (by omega) rfl
      · omega
      · omega
      · exact Prod.ext (by omega) rfl
    · intro x hx
      refine ⟨(x / 2, x % 2 = 1), ?_, ?_⟩
      · simp only [Finset.mem_product, intRange, Finset.mem_Ico, Finset.mem_univ, and_true] at hx ⊢
        omega
      · dsimp only
        by_cases hmod : x % 2 = 1
        · simp only [hmod, decide_true, ↓reduceIte]; omega
        · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [add_comm]

/-- One-step dyadic squared jump energy over `[-R, R]` at level `k`. -/
private noncomputable def levelJump {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (R k : ℕ) : ℝ :=
  ∑ j ∈ intRange R k,
    (2 : ℝ) ^ (-(k : ℤ)) *
      (((dyadicSpeed g (k + 1) (2 * j) - dyadicSpeed g k j) ^ 2 +
        (dyadicSpeed g (k + 1) (2 * j + 1) - dyadicSpeed g k j) ^ 2) / 2)

/-- Second moment of dyadic speeds at level `k` over `[-R, R]`. -/
private noncomputable def levelSecondMoment {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (R k : ℕ) : ℝ :=
  ∑ j ∈ intRange R k, (2 : ℝ) ^ (-(k : ℤ)) * (dyadicSpeed g k j) ^ 2

private lemma levelJump_le_sub_secondMoment {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (R k : ℕ) :
    levelJump g R k ≤ levelSecondMoment g R (k + 1) - levelSecondMoment g R k := by
  unfold levelJump levelSecondMoment
  rw [sum_intRange_succ, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hstep := sq_jump_le_sub_sq (dyadicSpeed_nonneg g k j) (dyadicSpeed_submartingale g k j)
  have h2 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by
    rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  rw [h2]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  nlinarith

private lemma levelSecondMoment_nonneg {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (R k : ℕ) : 0 ≤ levelSecondMoment g R k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma levelSecondMoment_le {Y : Type*} [PseudoMetricSpace Y] {g : ℝ → Y}
    (hg : LipschitzWith 1 g) (R k : ℕ) :
    levelSecondMoment g R k ≤ 2 * (R : ℝ) := by
  unfold levelSecondMoment
  calc ∑ j ∈ intRange R k, (2 : ℝ) ^ (-(k : ℤ)) * (dyadicSpeed g k j) ^ 2
      ≤ ∑ _j ∈ intRange R k, (2 : ℝ) ^ (-(k : ℤ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := dyadicSpeed_nonneg g k j
        have h2 := dyadicSpeed_le_one hg k j
        have hsq : (dyadicSpeed g k j) ^ 2 ≤ 1 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) by positivity]
    _ = ((intRange R k).card : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (R : ℝ) := by
        have hcard : (intRange R k).card = 2 * R * 2 ^ k := by
          unfold intRange
          rw [Int.card_Ico]
          have h1 : (R : ℤ) * (2 : ℤ) ^ k - (-(R : ℤ) * (2 : ℤ) ^ k) =
              ((2 * R * 2 ^ k : ℕ) : ℤ) := by push_cast; ring
          rw [h1, Int.toNat_natCast]
        rw [hcard]
        push_cast
        have hc : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        calc 2 * (R : ℝ) * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))
            = 2 * (R : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))) := by ring
          _ = 2 * (R : ℝ) := by rw [hc, mul_one]

private lemma sum_levelJump_le {Y : Type*} [PseudoMetricSpace Y] {g : ℝ → Y}
    (hg : LipschitzWith 1 g) (R a N : ℕ) :
    ∑ k ∈ Finset.range N, levelJump g R (a + k) ≤ 2 * (R : ℝ) := by
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, levelJump g R (a + k) ≤
      levelSecondMoment g R (a + n) - levelSecondMoment g R a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_succ]
      linarith [levelJump_le_sub_secondMoment g R (a + n)]
  linarith [htel N, levelSecondMoment_nonneg g R a, levelSecondMoment_le hg R (a + N)]

/-- `M`-step dyadic oscillation energy of `g` on `[j * 2^(-k), (j + 1) * 2^(-k)]`. -/
noncomputable def oscEnergy {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (M k : ℕ) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ (-((k + M : ℕ) : ℤ)) *
    ∑ r ∈ Finset.range (2 ^ M),
      (dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j) ^ 2

/-- Definitional unfolding of `PaperLib.MeasureTheory.oscEnergy`. -/
theorem oscEnergy_def {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y) (M k : ℕ) (j : ℤ) :
    oscEnergy g M k j = (2 : ℝ) ^ (-((k + M : ℕ) : ℤ)) *
      ∑ r ∈ Finset.range (2 ^ M),
        (dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j) ^ 2 := by rfl

/-- The `M`-step dyadic oscillation energy is nonnegative. -/
theorem oscEnergy_nonneg {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (M k : ℕ) (j : ℤ) : 0 ≤ oscEnergy g M k j := by
  unfold oscEnergy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The `0`-step dyadic oscillation energy vanishes. -/
@[simp]
theorem oscEnergy_zero_steps {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (k : ℕ) (j : ℤ) : oscEnergy g 0 k j = 0 := by
  simp [oscEnergy]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

/-- Splitting a sum over `Finset.range (2 ^ M)` into coarse index `q < 2^s`, child bit `b ∈ {0,1}`,
and fine remainder `t < 2^(M - 1 - s)`. -/
private lemma sum_range_pow_two_split {M s : ℕ} (hs : s < M) (φ : ℕ → ℝ) :
    ∑ r ∈ Finset.range (2 ^ M), φ (r / 2 ^ (M - 1 - s)) =
      (2 ^ (M - 1 - s) : ℝ) * ∑ p ∈ Finset.range (2 ^ (s + 1)), φ p := by
  have hM : 2 ^ M = 2 ^ (s + 1) * 2 ^ (M - 1 - s) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (M - 1 - s) := by positivity
  have hbij : ∑ r ∈ Finset.range (2 ^ M), φ (r / 2 ^ (M - 1 - s)) =
      ∑ x ∈ Finset.range (2 ^ (s + 1)) ×ˢ Finset.range (2 ^ (M - 1 - s)), φ x.1 := by
    refine (Finset.sum_bij (fun x _ ↦ x.1 * 2 ^ (M - 1 - s) + x.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨p, t⟩ hx
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
      rw [hM]
      have h1 : (p + 1) * 2 ^ (M - 1 - s) ≤ 2 ^ (s + 1) * 2 ^ (M - 1 - s) :=
        Nat.mul_le_mul_right _ hx.1
      nlinarith
    · intro ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ heq
      simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
      dsimp only at heq
      have hp : p₁ = p₂ := by
        have hq1 : (p₁ * 2 ^ (M - 1 - s) + t₁) / 2 ^ (M - 1 - s) = p₁ := by
          rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt h₁.2, add_zero]
        have hq2 : (p₂ * 2 ^ (M - 1 - s) + t₂) / 2 ^ (M - 1 - s) = p₂ := by
          rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt h₂.2, add_zero]
        rw [← hq1, ← hq2, heq]
      subst hp
      exact Prod.ext rfl (by omega)
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨(r / 2 ^ (M - 1 - s), r % 2 ^ (M - 1 - s)), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hM]), Nat.mod_lt r hpos⟩
      · exact (Nat.div_add_mod' r (2 ^ (M - 1 - s)))
    · intro ⟨p, t⟩ hx
      simp only [Finset.mem_product, Finset.mem_range] at hx
      dsimp only
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hx.2, add_zero]
  rw [hbij, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; rfl

/-- Bounding the sum of `oscEnergy` at level `k` over `intRange R k` by `M` shifted `levelJump`s. -/
private lemma sum_oscEnergy_le_levelJump {Y : Type*} [PseudoMetricSpace Y] (g : ℝ → Y)
    (R M k : ℕ) :
    ∑ j ∈ intRange R k, oscEnergy g M k j ≤
      (M : ℝ) * ∑ s ∈ Finset.range M, levelJump g R (k + s) := by
  have hterm : ∀ j : ℤ, oscEnergy g M k j ≤
      (M : ℝ) * ∑ s ∈ Finset.range M,
        (2 : ℝ) ^ (-((k + s : ℕ) : ℤ)) *
          ∑ q ∈ Finset.range (2 ^ s),
            (((dyadicSpeed g (k + s + 1) (2 * (j * (2 : ℤ) ^ s + (q : ℤ))) -
                dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + (q : ℤ))) ^ 2 +
              (dyadicSpeed g (k + s + 1) (2 * (j * (2 : ℤ) ^ s + (q : ℤ)) + 1) -
                dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + (q : ℤ))) ^ 2) / 2) := by
    intro j
    unfold oscEnergy
    have hcs : ∀ r ∈ Finset.range (2 ^ M),
        (dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j) ^ 2 ≤
          (M : ℝ) * ∑ s ∈ Finset.range M,
            (dyadicSpeed g (k + s + 1) (j * (2 : ℤ) ^ (s + 1) + ((r / 2 ^ (M - 1 - s) : ℕ) : ℤ)) -
              dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + ((r / 2 ^ (M - s) : ℕ) : ℤ))) ^ 2 := by
      intro r hr
      simp only [Finset.mem_range] at hr
      let a : ℕ → ℝ := fun s ↦
        dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + ((r / 2 ^ (M - s) : ℕ) : ℤ))
      have ha0 : a 0 = dyadicSpeed g k j := by
        dsimp only [a]
        rw [Nat.sub_zero, Nat.div_eq_of_lt hr]
        simp
      have haM : a M = dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) := by
        dsimp only [a]
        simp
      have htel : a M - a 0 = ∑ s ∈ Finset.range M, (a (s + 1) - a s) :=
        (Finset.sum_range_sub a M).symm
      rw [← ha0, ← haM, htel]
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range M) (f := fun s ↦ a (s + 1) - a s)
      rw [Finset.card_range] at hsq
      refine hsq.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Finset.mem_range] at hs
      have hsub : M - (s + 1) = M - 1 - s := by omega
      dsimp only [a]
      rw [hsub, add_assoc]
    calc (2 : ℝ) ^ (-((k + M : ℕ) : ℤ)) *
            ∑ r ∈ Finset.range (2 ^ M),
              (dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j) ^ 2
        ≤ (2 : ℝ) ^ (-((k + M : ℕ) : ℤ)) *
            ∑ r ∈ Finset.range (2 ^ M),
              ((M : ℝ) * ∑ s ∈ Finset.range M,
                (dyadicSpeed g (k + s + 1)
                    (j * (2 : ℤ) ^ (s + 1) + ((r / 2 ^ (M - 1 - s) : ℕ) : ℤ)) -
                  dyadicSpeed g (k + s)
                    (j * (2 : ℤ) ^ s + ((r / 2 ^ (M - s) : ℕ) : ℤ))) ^ 2) := by
          gcongr with r hr
          exact hcs r hr
      _ = (M : ℝ) * ∑ s ∈ Finset.range M,
            (2 : ℝ) ^ (-((k + M : ℕ) : ℤ)) *
              ∑ r ∈ Finset.range (2 ^ M),
                (dyadicSpeed g (k + s + 1)
                    (j * (2 : ℤ) ^ (s + 1) + ((r / 2 ^ (M - 1 - s) : ℕ) : ℤ)) -
                  dyadicSpeed g (k + s)
                    (j * (2 : ℤ) ^ s + (((r / 2 ^ (M - 1 - s)) / 2 : ℕ) : ℤ))) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
            mul_comm ((2 : ℝ) ^ (-((k + M : ℕ) : ℤ))) (M : ℝ), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [Finset.mem_range] at hs
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Nat.div_div_eq_div_mul, ← pow_succ, show M - 1 - s + 1 = M - s by omega]
      _ = (M : ℝ) * ∑ s ∈ Finset.range M,
            (2 : ℝ) ^ (-((k + s : ℕ) : ℤ)) *
              ∑ q ∈ Finset.range (2 ^ s),
                (((dyadicSpeed g (k + s + 1) (2 * (j * (2 : ℤ) ^ s + (q : ℤ))) -
                    dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + (q : ℤ))) ^ 2 +
                  (dyadicSpeed g (k + s + 1) (2 * (j * (2 : ℤ) ^ s + (q : ℤ)) + 1) -
                    dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + (q : ℤ))) ^ 2) / 2) := by
          congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [Finset.mem_range] at hs
          rw [sum_range_pow_two_split hs (φ := fun p ↦
            (dyadicSpeed g (k + s + 1) (j * (2 : ℤ) ^ (s + 1) + (p : ℤ)) -
              dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + ((p / 2 : ℕ) : ℤ))) ^ 2)]
          have hpow : (2 : ℝ) ^ (-((k + M : ℕ) : ℤ)) * (2 ^ (M - 1 - s) : ℝ) =
              (2 : ℝ) ^ (-((k + s : ℕ) : ℤ)) / 2 := by
            rw [← zpow_natCast (2 : ℝ) (M - 1 - s),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show (-((k + M : ℕ) : ℤ)) + ((M - 1 - s : ℕ) : ℤ) = -((k + s : ℕ) : ℤ) + (-1 : ℤ)
                by omega,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num; ring
          rw [← mul_assoc, hpow]
          have hsplit2 : ∀ ψ : ℕ → ℝ,
              ∑ p ∈ Finset.range (2 ^ (s + 1)), ψ p =
                ∑ q ∈ Finset.range (2 ^ s), (ψ (2 * q) + ψ (2 * q + 1)) := by
            intro ψ
            rw [pow_succ, mul_comm]
            have hbij : ∑ p ∈ Finset.range (2 * 2 ^ s), ψ p =
                ∑ x ∈ Finset.range (2 ^ s) ×ˢ Finset.range 2, ψ (2 * x.1 + x.2) := by
              refine (Finset.sum_bij (fun x _ ↦ 2 * x.1 + x.2) ?_ ?_ ?_ ?_).symm
              · intro ⟨q, b⟩ hx
                simp only [Finset.mem_product, Finset.mem_range] at hx ⊢; omega
              · intro ⟨q₁, b₁⟩ h₁ ⟨q₂, b₂⟩ h₂ heq
                simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
                exact Prod.ext (by omega) (by omega)
              · intro p hp
                simp only [Finset.mem_range] at hp
                exact ⟨(p / 2, p % 2), by simp only [Finset.mem_product, Finset.mem_range]; omega,
                  by omega⟩
              · intro _ _; rfl
            rw [hbij, Finset.sum_product]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp [Finset.sum_range_succ]
          rw [hsplit2, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have h2q0 : (2 * q) / 2 = q := by omega
          have h2q1 : (2 * q + 1) / 2 = q := by omega
          have hidx0 : j * (2 : ℤ) ^ (s + 1) + ((2 * q : ℕ) : ℤ) =
              2 * (j * (2 : ℤ) ^ s + (q : ℤ)) := by rw [pow_succ]; push_cast; ring
          have hidx1 : j * (2 : ℤ) ^ (s + 1) + ((2 * q + 1 : ℕ) : ℤ) =
              2 * (j * (2 : ℤ) ^ s + (q : ℤ)) + 1 := by rw [pow_succ]; push_cast; ring
          rw [h2q0, h2q1, hidx0, hidx1]
          ring
  calc ∑ j ∈ intRange R k, oscEnergy g M k j
      ≤ ∑ j ∈ intRange R k,
          (M : ℝ) * ∑ s ∈ Finset.range M,
            (2 : ℝ) ^ (-((k + s : ℕ) : ℤ)) *
              ∑ q ∈ Finset.range (2 ^ s),
                (((dyadicSpeed g (k + s + 1) (2 * (j * (2 : ℤ) ^ s + (q : ℤ))) -
                    dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + (q : ℤ))) ^ 2 +
                  (dyadicSpeed g (k + s + 1) (2 * (j * (2 : ℤ) ^ s + (q : ℤ)) + 1) -
                    dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + (q : ℤ))) ^ 2) / 2) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (M : ℝ) * ∑ s ∈ Finset.range M, levelJump g R (k + s) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        unfold levelJump
        have hbij : ∑ j ∈ intRange R k, ∑ q ∈ Finset.range (2 ^ s),
            (2 : ℝ) ^ (-((k + s : ℕ) : ℤ)) *
              (((dyadicSpeed g (k + s + 1) (2 * (j * (2 : ℤ) ^ s + (q : ℤ))) -
                  dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + (q : ℤ))) ^ 2 +
                (dyadicSpeed g (k + s + 1) (2 * (j * (2 : ℤ) ^ s + (q : ℤ)) + 1) -
                  dyadicSpeed g (k + s) (j * (2 : ℤ) ^ s + (q : ℤ))) ^ 2) / 2) =
            ∑ j' ∈ intRange R (k + s),
              (2 : ℝ) ^ (-((k + s : ℕ) : ℤ)) *
                (((dyadicSpeed g (k + s + 1) (2 * j') - dyadicSpeed g (k + s) j') ^ 2 +
                  (dyadicSpeed g (k + s + 1) (2 * j' + 1) -
                    dyadicSpeed g (k + s) j') ^ 2) / 2) := by
          rw [← Finset.sum_product']
          have h2s_pos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
          refine Finset.sum_bij (fun x _ ↦ x.1 * (2 : ℤ) ^ s + (x.2 : ℤ)) ?_ ?_ ?_ ?_
          · intro ⟨j, q⟩ hx
            simp only [Finset.mem_product, intRange, Finset.mem_Ico, Finset.mem_range] at hx ⊢
            rw [pow_add]
            have hq : (q : ℤ) < (2 : ℤ) ^ s := by exact_mod_cast hx.2
            have h1 : (j + 1) * (2 : ℤ) ^ s ≤ (R : ℤ) * (2 : ℤ) ^ k * (2 : ℤ) ^ s :=
              mul_le_mul_of_nonneg_right (by omega) h2s_pos.le
            have h2 : -(R : ℤ) * (2 : ℤ) ^ k * (2 : ℤ) ^ s ≤ j * (2 : ℤ) ^ s :=
              mul_le_mul_of_nonneg_right (by omega) h2s_pos.le
            exact ⟨by nlinarith, by nlinarith⟩
          · intro ⟨j₁, q₁⟩ h₁ ⟨j₂, q₂⟩ h₂ heq
            simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
            have hq1 : (q₁ : ℤ) < (2 : ℤ) ^ s := by exact_mod_cast h₁.2
            have hq2 : (q₂ : ℤ) < (2 : ℤ) ^ s := by exact_mod_cast h₂.2
            have hj : j₁ = j₂ := by
              have hd1 : (j₁ * (2 : ℤ) ^ s + (q₁ : ℤ)) / (2 : ℤ) ^ s = j₁ := by
                rw [Int.mul_add_ediv_right _ _ h2s_pos.ne',
                  Int.ediv_eq_zero_of_lt (Int.natCast_nonneg q₁) hq1, add_zero]
              have hd2 : (j₂ * (2 : ℤ) ^ s + (q₂ : ℤ)) / (2 : ℤ) ^ s = j₂ := by
                rw [Int.mul_add_ediv_right _ _ h2s_pos.ne',
                  Int.ediv_eq_zero_of_lt (Int.natCast_nonneg q₂) hq2, add_zero]
              rw [← hd1, ← hd2, heq]
            subst hj
            have : (q₁ : ℤ) = (q₂ : ℤ) := by linarith
            exact Prod.ext rfl (by exact_mod_cast this)
          · intro j' hj'
            simp only [intRange, Finset.mem_Ico] at hj'
            rw [pow_add] at hj'
            have hmod_nn : 0 ≤ j' % (2 : ℤ) ^ s := Int.emod_nonneg j' h2s_pos.ne'
            have hmod_lt : j' % (2 : ℤ) ^ s < (2 : ℤ) ^ s := Int.emod_lt_of_pos j' h2s_pos
            refine ⟨(j' / (2 : ℤ) ^ s, (j' % (2 : ℤ) ^ s).toNat), ?_, ?_⟩
            · simp only [Finset.mem_product, intRange, Finset.mem_Ico, Finset.mem_range]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · have hdiv := Int.ediv_mul_add_emod j' ((2 : ℤ) ^ s)
                nlinarith
              · have hdiv := Int.ediv_mul_add_emod j' ((2 : ℤ) ^ s)
                nlinarith
              · have hcast : ((j' % (2 : ℤ) ^ s).toNat : ℤ) < (2 : ℤ) ^ s := by
                  rwa [Int.toNat_of_nonneg hmod_nn]
                exact_mod_cast hcast
            · rw [Int.toNat_of_nonneg hmod_nn]
              exact Int.ediv_mul_add_emod j' ((2 : ℤ) ^ s)
          · intro _ _; rfl
        rw [← hbij]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]

/-- Global 1D Carleson energy bound: for any `1`-Lipschitz curve `g : ℝ → Y` and integers `R, M, N`,
the sum of `oscEnergy g M k j` over `0 ≤ k < N` and `j ∈ intRange R k` is at most `2 * R * M^2`. -/
theorem sum_oscEnergy_total_le {Y : Type*} [PseudoMetricSpace Y] {g : ℝ → Y}
    (hg : LipschitzWith 1 g) (R M N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ j ∈ intRange R k, oscEnergy g M k j ≤
      2 * (R : ℝ) * (M : ℝ) ^ 2 := by
  calc ∑ k ∈ Finset.range N, ∑ j ∈ intRange R k, oscEnergy g M k j
      ≤ ∑ k ∈ Finset.range N, (M : ℝ) * ∑ s ∈ Finset.range M, levelJump g R (k + s) :=
        Finset.sum_le_sum fun k _ ↦ sum_oscEnergy_le_levelJump g R M k
    _ = (M : ℝ) * ∑ s ∈ Finset.range M, ∑ k ∈ Finset.range N, levelJump g R (s + k) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_comm]
    _ ≤ (M : ℝ) * ∑ _s ∈ Finset.range M, (2 * (R : ℝ)) := by
        gcongr with s _
        exact sum_levelJump_le hg R s N
    _ = 2 * (R : ℝ) * (M : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Triangle inequality along a discrete chain of points. -/
private lemma dist_le_sum_Ico {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    {p q : ℕ} (hpq : p ≤ q) :
    dist (a p) (a q) ≤ ∑ r ∈ Finset.Ico p q, dist (a r) (a (r + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show p + (m + 1) = (p + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    linarith [ih (Nat.le_add_right p m), dist_triangle (a p) (a (p + m)) (a (p + m + 1))]

/-- One-dimensional linear approximation on `[j * 2^(-k), (j + 1) * 2^(-k)]` from small
`M`-step oscillation energy. -/
theorem oneDim_linear_approx_of_oscEnergy_le {Y : Type*} [PseudoMetricSpace Y]
    {g : ℝ → Y} (hg : LipschitzWith 1 g) {M k : ℕ} {j : ℤ} {η₁ : ℝ} (hη₁ : 0 < η₁)
    (hE : (2 : ℝ) ^ k * oscEnergy g M k j ≤ η₁ ^ 2) :
    ∀ s ∈ Icc ((j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) (((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ))),
      ∀ t ∈ Icc ((j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) (((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ))),
        |dist (g s) (g t) - (dyadicSpeed g k j * |s - t|)| ≤
          (2 * η₁ + 4 * (2 : ℝ) ^ (-(M : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hL2 : (∑ r ∈ Finset.range (2 ^ M),
      (dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j) ^ 2) ≤
      (2 : ℝ) ^ M * η₁ ^ 2 := by
    unfold oscEnergy at hE
    have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (-((k + M : ℕ) : ℤ)) = ((2 : ℝ) ^ M)⁻¹ := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (k : ℤ) + -((k + M : ℕ) : ℤ) = -(M : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [← mul_assoc, hpow] at hE
    have hmul := mul_le_mul_of_nonneg_left hE h2M_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ h2M_pos.ne', one_mul] at hmul
  have hL1 : ∑ r ∈ Finset.range (2 ^ M),
      |dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j| ≤
      (2 : ℝ) ^ M * η₁ := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range (2 ^ M))
      (f := fun r ↦ |dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j|)
    rw [Finset.card_range] at hsq
    have hsq' : (∑ r ∈ Finset.range (2 ^ M),
        |dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j|) ^ 2 ≤
        ((2 : ℝ) ^ M * η₁) ^ 2 := by
      calc _ ≤ ((2 ^ M : ℕ) : ℝ) * ∑ r ∈ Finset.range (2 ^ M),
              |dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j| ^ 2 := hsq
        _ = (2 : ℝ) ^ M * ∑ r ∈ Finset.range (2 ^ M),
              (dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j) ^ 2 := by
            push_cast; simp only [sq_abs]
        _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ M * η₁ ^ 2) := by gcongr
        _ = ((2 : ℝ) ^ M * η₁) ^ 2 := by ring
    exact le_of_sq_le_sq hsq' (by positivity)
  let h : ℝ := (2 : ℝ) ^ (-((k + M : ℕ) : ℤ))
  have hh_pos : 0 < h := by positivity
  have hh_mul : (2 : ℝ) ^ M * h = (2 : ℝ) ^ (-(k : ℤ)) := by
    dsimp only [h]
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  let a : ℕ → ℝ := fun r ↦ ((j * (2 : ℤ) ^ M + (r : ℤ)) : ℝ) * h
  have ha0 : a 0 = (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
    dsimp only [a]; push_cast; rw [add_zero, mul_assoc, hh_mul]
  have ha_end : a (2 ^ M) = ((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
    dsimp only [a]; push_cast
    calc ((j : ℝ) * (2 : ℝ) ^ M + (2 : ℝ) ^ M) * h
        = ((j : ℝ) + 1) * ((2 : ℝ) ^ M * h) := by ring
      _ = ((j : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ)) := by rw [hh_mul]
  have ha_diff : ∀ p q : ℕ, p ≤ q → a q - a p = ((q - p : ℕ) : ℝ) * h := fun p q hpq ↦ by
    dsimp only [a]; rw [Nat.cast_sub hpq]; push_cast; ring
  have hstep_dist : ∀ r : ℕ,
      dist (g (a r)) (g (a (r + 1))) = h * dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) := by
    intro r
    unfold dyadicSpeed
    have hc : h * (2 : ℝ) ^ (k + M) = 1 := by
      dsimp only [h]
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    have har : a r = ((j * (2 : ℤ) ^ M + (r : ℤ) : ℤ) : ℝ) * h := by
      dsimp only [a]; push_cast; ring
    have har1 : a (r + 1) = ((j * (2 : ℤ) ^ M + (r : ℤ) + 1 : ℤ) : ℝ) * h := by
      dsimp only [a]; push_cast; ring
    rw [har, har1]
    calc dist (g (((j * (2 : ℤ) ^ M + (r : ℤ) : ℤ) : ℝ) * h))
            (g (((j * (2 : ℤ) ^ M + (r : ℤ) + 1 : ℤ) : ℝ) * h))
        = (h * (2 : ℝ) ^ (k + M)) *
            dist (g (((j * (2 : ℤ) ^ M + (r : ℤ) : ℤ) : ℝ) * h))
              (g (((j * (2 : ℤ) ^ M + (r : ℤ) + 1 : ℤ) : ℝ) * h)) := by rw [hc, one_mul]
      _ = h * ((2 : ℝ) ^ (k + M) *
            dist (g (((j * (2 : ℤ) ^ M + (r : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-((k + M : ℕ) : ℤ))))
              (g (((j * (2 : ℤ) ^ M + (r : ℤ) + 1 : ℤ) : ℝ) *
                (2 : ℝ) ^ (-((k + M : ℕ) : ℤ))))) := by
            dsimp only [h]; ring
  have hchord : dist (g (a 0)) (g (a (2 ^ M))) = dyadicSpeed g k j * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [ha0, ha_end]
    unfold dyadicSpeed
    have hc : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    calc dist _ _ = ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))) * dist _ _ := by rw [hc, one_mul]
      _ = ((2 : ℝ) ^ k * dist _ _) * (2 : ℝ) ^ (-(k : ℤ)) := by ring
  have hL1_h : h * ∑ r ∈ Finset.range (2 ^ M),
      |dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j| ≤
      η₁ * (2 : ℝ) ^ (-(k : ℤ)) := by
    calc h * _ ≤ h * ((2 : ℝ) ^ M * η₁) := by gcongr
      _ = η₁ * ((2 : ℝ) ^ M * h) := by ring
      _ = η₁ * (2 : ℝ) ^ (-(k : ℤ)) := by rw [hh_mul]
  have hexcess : (∑ r ∈ Finset.range (2 ^ M), dist (g (a r)) (g (a (r + 1)))) -
      dist (g (a 0)) (g (a (2 ^ M))) ≤ η₁ * (2 : ℝ) ^ (-(k : ℤ)) := by
    simp_rw [hstep_dist]
    rw [← Finset.mul_sum, hchord]
    have hconst : dyadicSpeed g k j * (2 : ℝ) ^ (-(k : ℤ)) =
        h * ∑ _r ∈ Finset.range (2 ^ M), dyadicSpeed g k j := by
      rw [← hh_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib]
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ ↦ le_abs_self _) hh_pos.le).trans hL1_h
  have hgrid : ∀ p q : ℕ, p ≤ q → q ≤ 2 ^ M →
      |dist (g (a p)) (g (a q)) - dyadicSpeed g k j * (a q - a p)| ≤
        2 * η₁ * (2 : ℝ) ^ (-(k : ℤ)) := by
    intro p q hpq hqM
    have hupper := dist_le_sum_Ico (g ∘ a) hpq
    dsimp only [Function.comp] at hupper
    have hsplit : ∑ r ∈ Finset.range (2 ^ M), dist (g (a r)) (g (a (r + 1))) =
        (∑ r ∈ Finset.Ico 0 p, dist (g (a r)) (g (a (r + 1)))) +
        (∑ r ∈ Finset.Ico p q, dist (g (a r)) (g (a (r + 1)))) +
        (∑ r ∈ Finset.Ico q (2 ^ M), dist (g (a r)) (g (a (r + 1)))) := by
      rw [Finset.sum_Ico_consecutive _ (Nat.zero_le p) hpq,
        Finset.sum_Ico_consecutive _ (Nat.zero_le q) hqM, Nat.Ico_zero_eq_range]
    have htri1 : dist (g (a 0)) (g (a (2 ^ M))) ≤
        dist (g (a 0)) (g (a p)) + dist (g (a p)) (g (a q)) + dist (g (a q)) (g (a (2 ^ M))) := by
      linarith [dist_triangle (g (a 0)) (g (a p)) (g (a q)),
        dist_triangle (g (a 0)) (g (a q)) (g (a (2 ^ M)))]
    have hlo : (∑ r ∈ Finset.Ico p q, dist (g (a r)) (g (a (r + 1)))) - dist (g (a p)) (g (a q)) ≤
        η₁ * (2 : ℝ) ^ (-(k : ℤ)) := by
      have hd1 := dist_le_sum_Ico (g ∘ a) (Nat.zero_le p)
      have hd3 := dist_le_sum_Ico (g ∘ a) hqM
      dsimp only [Function.comp] at hd1 hd3
      linarith
    have hsum_vs_lin : |(∑ r ∈ Finset.Ico p q, dist (g (a r)) (g (a (r + 1)))) -
        dyadicSpeed g k j * (a q - a p)| ≤ η₁ * (2 : ℝ) ^ (-(k : ℤ)) := by
      simp_rw [hstep_dist]
      rw [← Finset.mul_sum, ha_diff p q hpq]
      have hlin : dyadicSpeed g k j * (((q - p : ℕ) : ℝ) * h) =
          h * ∑ _r ∈ Finset.Ico p q, dyadicSpeed g k j := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      rw [hlin, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hh_pos]
      have hsub_Ico : Finset.Ico p q ⊆ Finset.range (2 ^ M) := fun r hr ↦ by
        simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
      calc h * |∑ r ∈ Finset.Ico p q,
              (dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j)|
          ≤ h * ∑ r ∈ Finset.Ico p q,
              |dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ h * ∑ r ∈ Finset.range (2 ^ M),
              |dyadicSpeed g (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) - dyadicSpeed g k j| := by
            gcongr
        _ ≤ η₁ * (2 : ℝ) ^ (-(k : ℤ)) := hL1_h
    have habs1 : |dist (g (a p)) (g (a q)) -
        ∑ r ∈ Finset.Ico p q, dist (g (a r)) (g (a (r + 1)))| ≤ η₁ * (2 : ℝ) ^ (-(k : ℤ)) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have habs2 := abs_le.mp hsum_vs_lin
    have habs1' := abs_le.mp habs1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsnap : ∀ u ∈ Icc (a 0) (a (2 ^ M)), ∃ r ≤ 2 ^ M, |u - a r| ≤ h := by
    intro u ⟨hu0, hu1⟩
    let r : ℕ := min (2 ^ M) ⌊(u - a 0) / h⌋₊
    refine ⟨r, min_le_left _ _, ?_⟩
    have hnn : 0 ≤ (u - a 0) / h := div_nonneg (sub_nonneg.mpr hu0) hh_pos.le
    by_cases hle : ⌊(u - a 0) / h⌋₊ ≤ 2 ^ M
    · have hr : r = ⌊(u - a 0) / h⌋₊ := min_eq_right hle
      rw [hr]
      have hfl1 : (⌊(u - a 0) / h⌋₊ : ℝ) ≤ (u - a 0) / h := Nat.floor_le hnn
      have hfl2 : (u - a 0) / h < (⌊(u - a 0) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have har : a ⌊(u - a 0) / h⌋₊ = a 0 + (⌊(u - a 0) / h⌋₊ : ℝ) * h := by
        have := ha_diff 0 ⌊(u - a 0) / h⌋₊ (Nat.zero_le _)
        simp only [Nat.sub_zero] at this; linarith
      rw [har]
      have hm1 : (⌊(u - a 0) / h⌋₊ : ℝ) * h ≤ u - a 0 := (le_div_iff₀ hh_pos).mp hfl1
      have hm2 : u - a 0 < ((⌊(u - a 0) / h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp hfl2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hr : r = 2 ^ M := min_eq_left (Nat.le_of_not_le hle)
      rw [hr]
      have hge : ((2 ^ M : ℕ) : ℝ) ≤ (u - a 0) / h := by
        have hlt : 2 ^ M < ⌊(u - a 0) / h⌋₊ := Nat.lt_of_not_le hle
        exact (Nat.cast_le.mpr hlt.le).trans (Nat.floor_le hnn)
      have hge' : a (2 ^ M) ≤ u := by
        have := ha_diff 0 (2 ^ M) (Nat.zero_le _)
        simp only [Nat.sub_zero] at this
        have := (le_div_iff₀ hh_pos).mp hge
        linarith
      have heq : u = a (2 ^ M) := le_antisymm hu1 hge'
      rw [heq, sub_self, abs_zero]; exact hh_pos.le
  have hmain_le : ∀ s ∈ Icc (a 0) (a (2 ^ M)), ∀ t ∈ Icc (a 0) (a (2 ^ M)), s ≤ t →
      |dist (g s) (g t) - (dyadicSpeed g k j * |s - t|)| ≤
        (2 * η₁ + 4 * (2 : ℝ) ^ (-(M : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) := by
    intro s hs t ht hst
    obtain ⟨p, hpM, hsp⟩ := hsnap s hs
    obtain ⟨q, hqM, htq⟩ := hsnap t ht
    have hgrid_pq : |dist (g (a p)) (g (a q)) - (dyadicSpeed g k j * |a p - a q|)| ≤
        2 * η₁ * (2 : ℝ) ^ (-(k : ℤ)) := by
      rcases le_total p q with hpq | hqp
      · have hdiff_nn : 0 ≤ a q - a p := by rw [ha_diff p q hpq]; positivity
        rw [abs_sub_comm (a p) (a q), abs_of_nonneg hdiff_nn]
        exact hgrid p q hpq hqM
      · have hdiff_nn : 0 ≤ a p - a q := by rw [ha_diff q p hqp]; positivity
        rw [dist_comm, abs_of_nonneg hdiff_nn]
        exact hgrid q p hqp hpM
    have hdist_err : |dist (g s) (g t) - dist (g (a p)) (g (a q))| ≤ 2 * h := by
      have hgs : dist (g s) (g (a p)) ≤ h := by
        have := hg.dist_le_mul s (a p); rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
        exact this.trans hsp
      have hgt : dist (g t) (g (a q)) ≤ h := by
        have := hg.dist_le_mul t (a q); rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
        exact this.trans htq
      have h1 : dist (g s) (g t) ≤ dist (g (a p)) (g (a q)) + 2 * h := by
        have h1a := dist_triangle (g s) (g (a p)) (g t)
        have h1b := dist_triangle (g (a p)) (g (a q)) (g t)
        rw [dist_comm (g (a q)) (g t)] at h1b
        linarith
      have h2 : dist (g (a p)) (g (a q)) ≤ dist (g s) (g t) + 2 * h := by
        have h2a := dist_triangle (g (a p)) (g s) (g (a q))
        have h2b := dist_triangle (g s) (g t) (g (a q))
        rw [dist_comm (g (a p)) (g s)] at h2a
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlin_err : |dyadicSpeed g k j * |s - t| - (dyadicSpeed g k j * |a p - a q|)| ≤ 2 * h := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (dyadicSpeed_nonneg g k j)]
      have hdiff_abs : |(|s - t|) - (|a p - a q|)| ≤ 2 * h := by
        have h1 : |(s - t) - (a p - a q)| ≤ 2 * h := by
          calc |(s - t) - (a p - a q)| = |(s - a p) - (t - a q)| := by ring_nf
            _ ≤ |s - a p| + |t - a q| := abs_sub _ _
            _ ≤ h + h := add_le_add hsp htq
            _ = 2 * h := by ring
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans h1
      calc dyadicSpeed g k j * |(|s - t|) - (|a p - a q|)|
          ≤ 1 * (2 * h) := mul_le_mul (dyadicSpeed_le_one hg k j) hdiff_abs (abs_nonneg _)
            zero_le_one
        _ = 2 * h := one_mul _
    have hh_eq : h = (2 : ℝ) ^ (-(M : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
      dsimp only [h]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have h1 := abs_le.mp hdist_err
    have h2 := abs_le.mp hgrid_pq
    have h3 := abs_le.mp hlin_err
    rw [hh_eq] at h1 h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro s hs t ht
  rw [← ha0, ← ha_end] at hs ht
  rcases le_total s t with hst | hts
  · exact hmain_le s hs t ht hst
  · rw [dist_comm, abs_sub_comm s t]
    exact hmain_le t ht s hs hts

end Step1OneDim

section Step2OneThirdShift

private lemma two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    have : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by omega
    rcases this with h | h <;> simp [h]

/-- **Dyadic `1/3`-shift covering lemma**: every interval `[a, b]` of length at most
`(1/6) * 2^(-k)` is contained in a level-`k` dyadic interval of either the standard grid
(`α = false`, shift `0`) or the `1/3`-shifted grid (`α = true`, shift `1/3`). -/
theorem exists_shifted_dyadic_cover (k : ℕ) {a b : ℝ}
    (hlen : b - a ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) :
    ∃ (α : Bool) (j : ℤ),
      let shift : ℝ := if α then (1 / 3 : ℝ) else 0
      (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + shift ≤ a ∧
      b ≤ ((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + shift := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul_cancel : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  let A : ℝ := (2 : ℝ) ^ k * a
  let B : ℝ := (2 : ℝ) ^ k * b
  have hBA : B - A ≤ 1 / 6 := by
    have := mul_le_mul_of_nonneg_left hlen h2k_pos.le
    calc B - A = (2 : ℝ) ^ k * (b - a) := by dsimp [A, B]; ring
      _ ≤ (2 : ℝ) ^ k * ((1 / 6 : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) := this
      _ = (1 / 6 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))) := by ring
      _ = 1 / 6 := by rw [hmul_cancel, mul_one]
  let j₀ : ℤ := ⌊A⌋
  have hj₀_le : (j₀ : ℝ) ≤ A := Int.floor_le A
  have hA_lt : A < (j₀ : ℝ) + 1 := Int.lt_floor_add_one A
  by_cases hB : B ≤ (j₀ : ℝ) + 1
  · refine ⟨false, j₀, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have := mul_le_mul_of_nonneg_right hj₀_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)))
      calc (j₀ : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ A * (2 : ℝ) ^ (-(k : ℤ)) := this
        _ = a * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))) := by dsimp [A]; ring
        _ = a := by rw [hmul_cancel, mul_one]
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)))
      calc b = b * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))) := by rw [hmul_cancel, mul_one]
        _ = B * (2 : ℝ) ^ (-(k : ℤ)) := by dsimp [B]; ring
        _ ≤ ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ)) := this
        _ = ((j₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by push_cast; rfl
  · push Not at hB
    let q : ℕ := 2 ^ k / 3
    let r : ℕ := 2 ^ k % 3
    have hqr : 2 ^ k = 3 * q + r := (Nat.div_add_mod (2 ^ k) 3).symm
    have hr_cases : r = 1 ∨ r = 2 := by
      have hne := two_pow_mod_three_ne_zero k
      have hlt : r < 3 := Nat.mod_lt _ (by norm_num)
      omega
    have h2k_div3 : (2 : ℝ) ^ k * (1 / 3 : ℝ) = (q : ℝ) + (r : ℝ) / 3 := by
      have hcast : ((2 ^ k : ℕ) : ℝ) = 3 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr
      push_cast at hcast
      linarith
    have hr_lo : (1 / 3 : ℝ) ≤ (r : ℝ) / 3 := by
      rcases hr_cases with h | h <;> rw [h] <;> norm_num
    have hr_hi : (r : ℝ) / 3 ≤ 2 / 3 := by
      rcases hr_cases with h | h <;> rw [h] <;> norm_num
    let j : ℤ := j₀ - (q : ℤ)
    have hj_lo : (j : ℝ) + (2 : ℝ) ^ k * (1 / 3 : ℝ) ≤ A := by
      rw [h2k_div3]; dsimp only [j]; push_cast; linarith
    have hj_hi : B ≤ ((j + 1 : ℤ) : ℝ) + (2 : ℝ) ^ k * (1 / 3 : ℝ) := by
      rw [h2k_div3]; dsimp only [j]; push_cast; linarith
    refine ⟨true, j, ?_, ?_⟩
    · simp only [↓reduceIte]
      have := mul_le_mul_of_nonneg_right hj_lo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)))
      calc (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + 1 / 3
          = ((j : ℝ) + (2 : ℝ) ^ k * (1 / 3 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
            rw [add_mul, mul_assoc, mul_comm ((1 / 3 : ℝ)), ← mul_assoc, hmul_cancel, one_mul]
        _ ≤ A * (2 : ℝ) ^ (-(k : ℤ)) := this
        _ = a * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))) := by dsimp [A]; ring
        _ = a := by rw [hmul_cancel, mul_one]
    · simp only [↓reduceIte]
      have := mul_le_mul_of_nonneg_right hj_hi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)))
      calc b = b * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ))) := by rw [hmul_cancel, mul_one]
        _ = B * (2 : ℝ) ^ (-(k : ℤ)) := by dsimp [B]; ring
        _ ≤ (((j + 1 : ℤ) : ℝ) + (2 : ℝ) ^ k * (1 / 3 : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) := this
        _ = ((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + 1 / 3 := by
            rw [add_mul, mul_assoc, mul_comm ((1 / 3 : ℝ)), ← mul_assoc, hmul_cancel, one_mul]

end Step2OneThirdShift

section Step3GaugeSmoothing

/-- **Carathéodory–Minkowski gauge smoothing**: given a `1`-homogeneous symmetric function `ψ`
with `0 ≤ ψ w ≤ ‖w‖` approximating `dist (f x) (f y)` within `τ * side Q` on `closedSet Q`,
there is a seminorm `N` on `ℝ^d` approximating `ψ w` within
`max α (2 * (d + 2) * (1 + α) * τ / α) * ‖w‖` for every `α > 0`. -/
theorem exists_seminorm_approx_of_homogeneous {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {f : EuclideanSpace ℝ (Fin d) → Y} {Q : UnitDyadicCube d}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_nn : ∀ w, 0 ≤ ψ w)
    (hψ_le : ∀ w, ψ w ≤ ‖w‖)
    (hψ_smul : ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin d)), ψ (r • w) = |r| * ψ w)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α)
    (happrox : ∀ x ∈ UnitDyadicCube.closedSet Q, ∀ y ∈ UnitDyadicCube.closedSet Q,
      |dist (f x) (f y) - ψ (x - y)| ≤ τ * UnitDyadicCube.side Q) :
    ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ w : EuclideanSpace ℝ (Fin d),
        |N w - ψ w| ≤ max α (2 * ((d + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * ‖w‖ := by
  let ψt : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ψ u + α * ‖u‖
  have hψt_smul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin d)), ψt (r • u) = |r| * ψt u := by
    intro r u
    dsimp only [ψt]
    rw [hψ_smul, norm_smul, Real.norm_eq_abs]; ring
  have hψt_lo : ∀ u, α * ‖u‖ ≤ ψt u := fun u ↦ by dsimp only [ψt]; linarith [hψ_nn u]
  have hψt_hi : ∀ u, ψt u ≤ (1 + α) * ‖u‖ := fun u ↦ by dsimp only [ψt]; linarith [hψ_le u]
  let S : Set (EuclideanSpace ℝ (Fin d)) := {u | ψt u ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ S
  have hS_bal : Balanced ℝ S := fun r hr ↦ by
    rintro _ ⟨u, hu, rfl⟩
    change ψt (r • u) ≤ 1
    rw [hψt_smul]
    have hnn : 0 ≤ ψt u := (mul_nonneg hα.le (norm_nonneg u)).trans (hψt_lo u)
    rw [Real.norm_eq_abs] at hr
    nlinarith [show ψt u ≤ 1 from hu]
  have hB_bal : Balanced ℝ B := hS_bal.convexHull
  have hB_conv : Convex ℝ B := convex_convexHull ℝ S
  have hball_sub_S : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / (1 + α)) ⊆ S := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    change ψt u ≤ 1
    have h1 : (1 + α) * ‖u‖ < (1 + α) * (1 / (1 + α)) :=
      mul_lt_mul_of_pos_left hu (by positivity)
    rw [mul_one_div_cancel (by positivity : (1 + α : ℝ) ≠ 0)] at h1
    linarith [hψt_hi u]
  have hB_nhds : B ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity))
      (hball_sub_S.trans (subset_convexHull ℝ S))
  have hB_abs : Absorbent ℝ B := absorbent_nhds_zero hB_nhds
  have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := mem_of_mem_nhds hB_nhds
  let N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) := gaugeSeminorm hB_bal hB_conv hB_abs
  have hN_eq : ∀ w, N w = gauge B w := fun _ ↦ rfl
  have hN_upper : ∀ w, N w ≤ ψt w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp only [map_zero, ψt, norm_zero, mul_zero, add_zero]; exact hψ_nn 0
    · have hψt_pos : 0 < ψt w :=
        lt_of_lt_of_le (mul_pos hα (norm_pos_iff.mpr hw)) (hψt_lo w)
      have hmem : (ψt w)⁻¹ • w ∈ S := by
        change ψt ((ψt w)⁻¹ • w) ≤ 1
        rw [hψt_smul, abs_of_pos (inv_pos.mpr hψt_pos), inv_mul_cancel₀ hψt_pos.ne']
      have hmemB : w ∈ ψt w • B := by
        refine ⟨(ψt w)⁻¹ • w, subset_convexHull ℝ S hmem, ?_⟩
        dsimp only
        rw [smul_smul, mul_inv_cancel₀ hψt_pos.ne', one_smul]
      exact gauge_le_of_mem hψt_pos.le hmemB
  have hB_psi_bound : ∀ u ∈ B, ψ u ≤ 1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α := by
    intro u hu
    obtain ⟨ι, instFin, z, c, hzS, hind, hc_pos, hc_sum, hcu⟩ :=
      eq_pos_convex_span_of_mem_convexHull hu
    let _ := instFin
    have hcard : Fintype.card ι ≤ d + 1 :=
      calc Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (range z)) + 1 :=
            hind.card_le_finrank_succ
        _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 :=
            Nat.succ_le_succ (Submodule.finrank_le _)
        _ = d + 1 := by rw [finrank_euclideanSpace_fin]
    let k := Fintype.card ι
    let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
    let v : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ c (e i) • z (e i)
    have hv_sum : ∑ i : Fin k, v i = u := by
      rw [← hcu]
      exact Fintype.sum_equiv e (fun i ↦ c (e i) • z (e i)) (fun j ↦ c j • z j) fun _ ↦ rfl
    have hv_norm : ∑ i : Fin k, ‖v i‖ ≤ 1 / α := by
      calc ∑ i : Fin k, ‖c (e i) • z (e i)‖
          = ∑ i : Fin k, c (e i) * ‖z (e i)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hc_pos (e i)).le]
        _ ≤ ∑ i : Fin k, c (e i) * (1 / α) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hz : ψt (z (e i)) ≤ 1 := hzS ⟨e i, rfl⟩
            have hzn : ‖z (e i)‖ ≤ 1 / α := (le_div_iff₀' hα).mpr ((hψt_lo _).trans hz)
            exact mul_le_mul_of_nonneg_left hzn (hc_pos (e i)).le
        _ = (∑ i : Fin k, c (e i)) * (1 / α) := (Finset.sum_mul _ _ _).symm
        _ = (∑ j : ι, c j) * (1 / α) := by
            rw [Fintype.sum_equiv e (fun i ↦ c (e i)) c fun _ ↦ rfl]
        _ = 1 / α := by rw [hc_sum, one_mul]
    have hv_psi : ∑ i : Fin k, ψ (v i) ≤ 1 := by
      calc ∑ i : Fin k, ψ (c (e i) • z (e i))
          = ∑ i : Fin k, c (e i) * ψ (z (e i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hψ_smul, abs_of_pos (hc_pos (e i))]
        _ ≤ ∑ i : Fin k, c (e i) * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hz : ψt (z (e i)) ≤ 1 := hzS ⟨e i, rfl⟩
            have hzp : ψ (z (e i)) ≤ 1 := by
              dsimp only [ψt] at hz; linarith [mul_nonneg hα.le (norm_nonneg (z (e i)))]
            exact mul_le_mul_of_nonneg_left hzp (hc_pos (e i)).le
        _ = ∑ j : ι, c j := by
            simp only [mul_one]
            exact Fintype.sum_equiv e (fun i ↦ c (e i)) c fun _ ↦ rfl
        _ = 1 := hc_sum
    let s : ℝ := (α / 2) * UnitDyadicCube.side Q
    have hs_pos : 0 < s := by
      have := UnitDyadicCube.side_pos Q; positivity
    let p : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      UnitDyadicCube.center Q +
        s • ∑ i : Fin k, if (i : ℕ) < n then v i else 0
    have hp_mem : ∀ n : ℕ, p n ∈ UnitDyadicCube.closedSet Q := by
      intro n
      have hnorm_p : ‖p n - UnitDyadicCube.center Q‖ ≤ UnitDyadicCube.side Q / 2 := by
        have hsub : p n - UnitDyadicCube.center Q =
            s • ∑ i : Fin k, if (i : ℕ) < n then v i else 0 := by simp [p]
        rw [hsub, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hsum_le : ‖∑ i : Fin k, if (i : ℕ) < n then v i else 0‖ ≤ 1 / α := by
          calc _ ≤ ∑ i : Fin k, ‖if (i : ℕ) < n then v i else 0‖ := norm_sum_le _ _
            _ ≤ ∑ i : Fin k, ‖v i‖ := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
            _ ≤ 1 / α := hv_norm
        calc s * ‖∑ i : Fin k, if (i : ℕ) < n then v i else 0‖
            ≤ ((α / 2) * UnitDyadicCube.side Q) * (1 / α) :=
              mul_le_mul_of_nonneg_left hsum_le hs_pos.le
          _ = UnitDyadicCube.side Q / 2 := by field_simp [hα.ne']
      intro idx
      have hcoord : |p n idx - UnitDyadicCube.center Q idx| ≤ UnitDyadicCube.side Q / 2 := by
        have h1 : |p n idx - UnitDyadicCube.center Q idx| ≤ ‖p n - UnitDyadicCube.center Q‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p n - UnitDyadicCube.center Q) idx
        exact h1.trans hnorm_p
      have habs := abs_le.mp hcoord
      simp only [UnitDyadicCube.center_apply] at habs
      exact ⟨by linarith, by linarith⟩
    have hp0 : p 0 = UnitDyadicCube.center Q := by simp [p]
    have hpk : p k = UnitDyadicCube.center Q + s • u := by
      dsimp only [p]
      congr 2
      rw [← hv_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    have hp_step : ∀ (r : ℕ) (hr : r < k), p (r + 1) - p r = s • v ⟨r, hr⟩ := by
      intro r hr
      dsimp only [p]
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨r, hr⟩]
      · simp
      · intro i _ hne
        have hne' : (i : ℕ) ≠ r := fun h ↦ hne (Fin.ext h)
        by_cases hlt : (i : ℕ) < r
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have h1 : ¬ (i : ℕ) < r + 1 := by omega
          simp [hlt, h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htri := dist_le_sum_Ico (f ∘ p) (Nat.zero_le k)
    dsimp only [Function.comp] at htri
    have hlo_end : s * ψ u - τ * UnitDyadicCube.side Q ≤ dist (f (p 0)) (f (p k)) := by
      have h1 := happrox (p k) (hp_mem k) (p 0) (hp_mem 0)
      have hsub : p k - p 0 = s • u := by rw [hpk, hp0]; simp
      rw [hsub, hψ_smul, abs_of_pos hs_pos, dist_comm] at h1
      linarith [(abs_le.mp h1).1]
    have hhi_sum : ∑ r ∈ Finset.Ico 0 k, dist (f (p r)) (f (p (r + 1))) ≤
        s + (k : ℝ) * (τ * UnitDyadicCube.side Q) := by
      have hterm_le : ∀ (r : ℕ) (hr : r ∈ Finset.Ico 0 k),
          dist (f (p r)) (f (p (r + 1))) ≤
            s * ψ (v ⟨r, (Finset.mem_Ico.mp hr).2⟩) + τ * UnitDyadicCube.side Q := by
        intro r hr
        have hrk : r < k := (Finset.mem_Ico.mp hr).2
        have h1 := happrox (p (r + 1)) (hp_mem (r + 1)) (p r) (hp_mem r)
        rw [hp_step r hrk, hψ_smul, abs_of_pos hs_pos, dist_comm] at h1
        linarith [(abs_le.mp h1).2]
      calc ∑ r ∈ Finset.Ico 0 k, dist (f (p r)) (f (p (r + 1)))
          ≤ ∑ r ∈ Finset.Ico 0 k,
              ((if hr : r < k then s * ψ (v ⟨r, hr⟩) else 0) + τ * UnitDyadicCube.side Q) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrk : r < k := (Finset.mem_Ico.mp hr).2
            simpa [hrk] using hterm_le r hr
        _ = (∑ r ∈ Finset.Ico 0 k, if hr : r < k then s * ψ (v ⟨r, hr⟩) else 0) +
              (k : ℝ) * (τ * UnitDyadicCube.side Q) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
        _ = s * (∑ i : Fin k, ψ (v i)) + (k : ℝ) * (τ * UnitDyadicCube.side Q) := by
            congr 1
            rw [Nat.Ico_zero_eq_range, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [i.isLt]
        _ ≤ s * 1 + (k : ℝ) * (τ * UnitDyadicCube.side Q) := by
            gcongr
        _ = s + (k : ℝ) * (τ * UnitDyadicCube.side Q) := by rw [mul_one]
    have hcomb : s * ψ u ≤ s + ((k + 1 : ℕ) : ℝ) * (τ * UnitDyadicCube.side Q) := by
      push_cast; linarith
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hcard
    have hcomb2 : s * ψ u ≤ s + ((d + 2 : ℕ) : ℝ) * (τ * UnitDyadicCube.side Q) := by
      have hnn : 0 ≤ τ * UnitDyadicCube.side Q := mul_nonneg hτ (UnitDyadicCube.side_nonneg Q)
      nlinarith
    have hdiv := (le_div_iff₀' hs_pos).mpr hcomb2
    refine hdiv.trans_eq ?_
    have hside_ne : UnitDyadicCube.side Q ≠ 0 := (UnitDyadicCube.side_pos Q).ne'
    dsimp only [s]
    field_simp [hα.ne', hside_ne]
  have hpsi_le_N : ∀ w, ψ w ≤ (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α) * N w := by
    intro w
    have hC_nn : 0 ≤ 1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α := by positivity
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let t : ℝ := N w + δ / (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α + 1)
    have ht_pos : 0 < t := by
      have hN_nn : 0 ≤ N w := apply_nonneg N w
      have hden_pos : 0 < 1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α + 1 := by positivity
      linarith [div_pos hδ hden_pos]
    have hlt1 : gauge B (t⁻¹ • w) < 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht_pos.le), ← hN_eq, smul_eq_mul,
        inv_mul_lt_iff₀ ht_pos, mul_one]
      have hden_pos : 0 < 1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α + 1 := by positivity
      linarith [div_pos hδ hden_pos]
    have hmem : t⁻¹ • w ∈ B := setOfPred_gauge_lt_one_subset_self hB_conv h0B hB_abs hlt1
    have hbd := hB_psi_bound (t⁻¹ • w) hmem
    rw [hψ_smul, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_le_iff₀ ht_pos] at hbd
    have hden_pos : 0 < 1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α + 1 := by positivity
    have hfrac : (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α) *
        (δ / (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      nlinarith
    calc ψ w ≤ t * (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α) := hbd
      _ = (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α) * N w +
          (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α) *
            (δ / (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α + 1)) := by dsimp [t]; ring
      _ ≤ (1 + 2 * ((d + 2 : ℕ) : ℝ) * τ / α) * N w + δ := by linarith
  refine ⟨N, fun w ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := hpsi_le_N w
    have h2 : N w ≤ (1 + α) * ‖w‖ := (hN_upper w).trans (hψt_hi w)
    have h3 : (2 * ((d + 2 : ℕ) : ℝ) * τ / α) * N w ≤
        (2 * ((d + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * ‖w‖ := by
      calc (2 * ((d + 2 : ℕ) : ℝ) * τ / α) * N w
          ≤ (2 * ((d + 2 : ℕ) : ℝ) * τ / α) * ((1 + α) * ‖w‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * ((d + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * ‖w‖ := by ring
    have h4 : (2 * ((d + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * ‖w‖ ≤
        max α (2 * ((d + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)
    linarith
  · have h1 := hN_upper w
    dsimp only [ψt] at h1
    have h2 : α * ‖w‖ ≤ max α (2 * ((d + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)
    linarith

end Step3GaugeSmoothing

end PaperLib.MeasureTheory
