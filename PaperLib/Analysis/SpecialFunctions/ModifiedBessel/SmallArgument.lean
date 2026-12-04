module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Small-Argument Taylor Bounds and Asymptotics for Modified Bessel Functions

Quantitative small-argument Taylor remainder bounds, `O(x^2)` and `O(x^3)` asymptotic
expansions near the origin, and square-root scaling limits for the modified Bessel functions of
the first kind `Real.besselI 0` and `Real.besselI 1`.

## Main declarations

* `Real.besselI_nonneg_of_nonneg`: nonnegativity of `Real.besselI n x` for `n : ℕ` and `0 ≤ x`.
* `Real.besselI_zero_left_sub_one_nonneg`, `Real.besselI_zero_left_sub_one_le`,
  `Real.isBigO_besselI_zero_left_sub_one`: quantitative lower and upper remainder bounds
  `0 ≤ I_0(x) - 1 ≤ x^2 / 2` for `|x| ≤ 2` and `I_0(x) - 1 = O(x^2)` as `x → 0`.
* `Real.besselI_one_sub_half_nonneg`, `Real.besselI_one_sub_half_le`,
  `Real.abs_besselI_one_sub_half_le`, `Real.isBigO_besselI_one_sub_half`: quantitative lower and
  upper remainder bounds `0 ≤ I_1(x) - x / 2 ≤ x^3 / 8` for `0 ≤ x ≤ 2`, symmetric bound
  `|I_1(x) - x / 2| ≤ |x|^3 / 8` for `|x| ≤ 2`, and `I_1(x) - x / 2 = O(x^3)` as `x → 0`.
* `Real.tendsto_besselI_one_div_sqrt`: right-hand limit `I_1(2 a √t) / √t → a` as `t → 0⁺`.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Nat Topology

namespace Real

private lemma two_pow_le_factorial_sq (k : ℕ) : (2 : ℝ) ^ k ≤ ((k + 1)! : ℝ) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      nlinarith
    have hfac : (k + 1 + 1)! = (k + 2) * (k + 1)! := Nat.factorial_succ (k + 1)
    calc
      (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * ((k + 1)! : ℝ) ^ 2 := by gcongr
      _ = (((k + 1 + 1)! : ℕ) : ℝ) ^ 2 := by push_cast [hfac]; ring

private lemma two_mul_two_pow_le_factorial_mul (k : ℕ) :
    2 * (2 : ℝ) ^ k ≤ ((k + 1)! : ℝ) * ((k + 2)! : ℝ) := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    have hk1 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hk2 : (2 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 3)
    have hprod : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) := by nlinarith
    have hfac1 : (k + 1 + 1)! = (k + 2) * (k + 1)! := Nat.factorial_succ (k + 1)
    have hfac2 : (k + 1 + 2)! = (k + 3) * (k + 2)! := Nat.factorial_succ (k + 2)
    have hpos : 0 ≤ ((k + 1)! : ℝ) * ((k + 2)! : ℝ) := by positivity
    calc
      2 * (2 : ℝ) ^ (k + 1) = 2 * (2 * (2 : ℝ) ^ k) := by ring
      _ ≤ 2 * (((k + 1)! : ℝ) * ((k + 2)! : ℝ)) := by gcongr
      _ ≤ (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) * (((k + 1)! : ℝ) * ((k + 2)! : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod hpos
      _ = (((k + 1 + 1)! : ℕ) : ℝ) * (((k + 1 + 2)! : ℕ) : ℝ) := by
        push_cast [hfac1, hfac2]; ring

/-- Nonnegativity of `Real.besselI n x` for natural-number order `n` and `0 ≤ x`. -/
theorem besselI_nonneg_of_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI n x :=
  hasSum_le (fun j ↦ by positivity) hasSum_zero (hasSum_besselI_natCast n x)

/-- For every real `x`, `1 ≤ Real.besselI 0 x`, i.e., `0 ≤ Real.besselI 0 x - 1`. -/
theorem besselI_zero_left_sub_one_nonneg (x : ℝ) : 0 ≤ besselI 0 x - 1 :=
  sub_nonneg.mpr (one_le_besselI_zero_left x)

/-- Quantitative small-argument upper bound `Real.besselI 0 x - 1 ≤ x ^ 2 / 2` for `|x| ≤ 2`. -/
theorem besselI_zero_left_sub_one_le {x : ℝ} (hx : |x| ≤ 2) :
    besselI 0 x - 1 ≤ x ^ 2 / 2 := by
  have hs0 : HasSum (fun j : ℕ ↦ (x / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))) (besselI 0 x) := by
    simpa using hasSum_besselI_natCast 0 x
  have hs1 :
      HasSum (fun k : ℕ ↦ (x / 2) ^ (2 * (k + 1)) / (((k + 1)! : ℝ) * ((k + 1)! : ℝ)))
        (besselI 0 x - 1) := by
    rw [← hasSum_nat_add_iff' 1] at hs0
    simpa using hs0
  have hgeom :
      HasSum (fun k : ℕ ↦ (x / 2) ^ 2 * ((1 / 2 : ℝ) ^ k)) (x ^ 2 / 2) := by
    have h1 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
      have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hg using 1; norm_num
    have hmul := h1.mul_left ((x / 2) ^ 2)
    have heq : (x / 2) ^ 2 * 2 = x ^ 2 / 2 := by ring
    rwa [heq] at hmul
  have hdom : ∀ k : ℕ,
      (x / 2) ^ (2 * (k + 1)) / (((k + 1)! : ℝ) * ((k + 1)! : ℝ)) ≤
        (x / 2) ^ 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    have hxhalf : (x / 2) ^ 2 ≤ 1 := by
      have habs : |x / 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      nlinarith [sq_abs (x / 2), abs_nonneg (x / 2)]
    have hpow : (x / 2) ^ (2 * (k + 1)) ≤ (x / 2) ^ 2 := by
      have hpow1 : ((x / 2) ^ 2) ^ k ≤ 1 := pow_le_one₀ (sq_nonneg _) hxhalf
      calc
        (x / 2) ^ (2 * (k + 1)) = (x / 2) ^ 2 * ((x / 2) ^ 2) ^ k := by
          rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (x / 2) ^ 2 * 1 := by gcongr
        _ = (x / 2) ^ 2 := mul_one _
    have hfac : (2 : ℝ) ^ k ≤ ((k + 1)! : ℝ) * ((k + 1)! : ℝ) := by
      simpa [sq] using two_pow_le_factorial_sq k
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    calc
      (x / 2) ^ (2 * (k + 1)) / (((k + 1)! : ℝ) * ((k + 1)! : ℝ))
          ≤ (x / 2) ^ 2 / (2 : ℝ) ^ k :=
        div_le_div₀ (sq_nonneg _) hpow h2pos hfac
      _ = (x / 2) ^ 2 * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow, div_eq_mul_inv]
  exact hasSum_le hdom hs1 hgeom

/-- Asymptotic expansion `Real.besselI 0 x - 1 = O(x ^ 2)` as `x → 0`. -/
theorem isBigO_besselI_zero_left_sub_one :
    (fun x : ℝ ↦ besselI 0 x - 1) =O[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
  rw [isBigO_iff]
  refine ⟨1 / 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 2)] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hnonneg := besselI_zero_left_sub_one_nonneg x
  have hle := besselI_zero_left_sub_one_le hx.le
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (sq_nonneg x)]
  linarith

/-- Lower bound `x / 2 ≤ Real.besselI 1 x` for `0 ≤ x`. -/
theorem besselI_one_sub_half_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI 1 x - x / 2 := by
  have hs0 :
      HasSum (fun j : ℕ ↦ (x / 2) ^ (2 * j + 1) / ((j ! : ℝ) * ((j + 1)! : ℝ))) (besselI 1 x) := by
    simpa using hasSum_besselI_natCast 1 x
  rw [← hasSum_nat_add_iff' 1] at hs0
  have hs1 :
      HasSum (fun k : ℕ ↦ (x / 2) ^ (2 * (k + 1) + 1) / (((k + 1)! : ℝ) * ((k + 2)! : ℝ)))
        (besselI 1 x - x / 2) := by
    simpa [Nat.factorial] using hs0
  exact hasSum_le (fun k ↦ by positivity) hasSum_zero hs1

/-- Quantitative small-argument upper bound `Real.besselI 1 x - x / 2 ≤ x ^ 3 / 8`
for `0 ≤ x ≤ 2`. -/
theorem besselI_one_sub_half_le {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    besselI 1 x - x / 2 ≤ x ^ 3 / 8 := by
  have hs0 :
      HasSum (fun j : ℕ ↦ (x / 2) ^ (2 * j + 1) / ((j ! : ℝ) * ((j + 1)! : ℝ))) (besselI 1 x) := by
    simpa using hasSum_besselI_natCast 1 x
  rw [← hasSum_nat_add_iff' 1] at hs0
  have hs1 :
      HasSum (fun k : ℕ ↦ (x / 2) ^ (2 * (k + 1) + 1) / (((k + 1)! : ℝ) * ((k + 2)! : ℝ)))
        (besselI 1 x - x / 2) := by
    simpa [Nat.factorial] using hs0
  have hgeom :
      HasSum (fun k : ℕ ↦ ((x / 2) ^ 3 / 2) * ((1 / 2 : ℝ) ^ k)) (x ^ 3 / 8) := by
    have h1 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
      have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hg using 1; norm_num
    have hmul := h1.mul_left ((x / 2) ^ 3 / 2)
    have heq : ((x / 2) ^ 3 / 2) * 2 = x ^ 3 / 8 := by ring
    rwa [heq] at hmul
  have hdom : ∀ k : ℕ,
      (x / 2) ^ (2 * (k + 1) + 1) / (((k + 1)! : ℝ) * ((k + 2)! : ℝ)) ≤
        ((x / 2) ^ 3 / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hxhalf0 : 0 ≤ x / 2 := by linarith
    have hxhalf1 : x / 2 ≤ 1 := by linarith
    have hxsq : (x / 2) ^ 2 ≤ 1 := by nlinarith
    have hpow : (x / 2) ^ (2 * (k + 1) + 1) ≤ (x / 2) ^ 3 := by
      have hpow1 : ((x / 2) ^ 2) ^ k ≤ 1 := pow_le_one₀ (sq_nonneg _) hxsq
      calc
        (x / 2) ^ (2 * (k + 1) + 1) = (x / 2) ^ 3 * ((x / 2) ^ 2) ^ k := by
          rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (x / 2) ^ 3 * 1 := by gcongr
        _ = (x / 2) ^ 3 := mul_one _
    have hfac := two_mul_two_pow_le_factorial_mul k
    have h2pos : (0 : ℝ) < 2 * (2 : ℝ) ^ k := by positivity
    calc
      (x / 2) ^ (2 * (k + 1) + 1) / (((k + 1)! : ℝ) * ((k + 2)! : ℝ))
          ≤ (x / 2) ^ 3 / (2 * (2 : ℝ) ^ k) :=
        div_le_div₀ (by positivity) hpow h2pos hfac
      _ = ((x / 2) ^ 3 / 2) * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow]; ring
  exact hasSum_le hdom hs1 hgeom

/-- Symmetric two-sided remainder bound `|Real.besselI 1 x - x / 2| ≤ |x| ^ 3 / 8`
for `|x| ≤ 2`. -/
theorem abs_besselI_one_sub_half_le {x : ℝ} (hx : |x| ≤ 2) :
    |besselI 1 x - x / 2| ≤ |x| ^ 3 / 8 := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0, abs_of_nonneg (besselI_one_sub_half_nonneg hx0)]
    exact besselI_one_sub_half_le hx0 (by rwa [abs_of_nonneg hx0] at hx)
  · have hnx0 : 0 ≤ -x := neg_nonneg.mpr hx0
    have hnx2 : -x ≤ 2 := by rwa [abs_of_nonpos hx0] at hx
    have hneg : besselI (1 : ℤ) (-x) = (-1 : ℝ) ^ (1 : ℤ) * besselI (1 : ℤ) x :=
      besselI_int_neg 1 x
    simp only [Int.cast_one, zpow_one, neg_one_mul] at hneg
    have hrel : besselI 1 x - x / 2 = -(besselI 1 (-x) - (-x) / 2) := by linarith
    rw [hrel, abs_neg, abs_of_nonneg (besselI_one_sub_half_nonneg hnx0), abs_of_nonpos hx0]
    exact besselI_one_sub_half_le hnx0 hnx2

/-- Asymptotic expansion `Real.besselI 1 x - x / 2 = O(x ^ 3)` as `x → 0`. -/
theorem isBigO_besselI_one_sub_half :
    (fun x : ℝ ↦ besselI 1 x - x / 2) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
  rw [isBigO_iff]
  refine ⟨1 / 8, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 2)] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hle := abs_besselI_one_sub_half_le hx.le
  linarith

/-- Right-hand limit `Real.besselI 1 (2 * a * √t) / √t → a` as `t → 0⁺`. -/
theorem tendsto_besselI_one_div_sqrt (a : ℝ) :
    Tendsto (fun t : ℝ ↦ besselI 1 (2 * a * Real.sqrt t) / Real.sqrt t) (𝓝[>] 0) (𝓝 a) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let M : ℝ := |a| + 1
  have hMpos : 0 < M := by positivity
  refine ⟨min (1 / M ^ 2) (ε / M ^ 3), by positivity, fun t ht0 htdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htdist
  have ht1 : t < 1 / M ^ 2 := lt_of_lt_of_le htdist (min_le_left _ _)
  have ht2 : t < ε / M ^ 3 := lt_of_lt_of_le htdist (min_le_right _ _)
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsqrt_le : Real.sqrt t ≤ 1 / M := by
    have hsq : t ≤ (1 / M) ^ 2 := by
      rw [div_pow, one_pow]
      exact ht1.le
    calc
      Real.sqrt t ≤ Real.sqrt ((1 / M) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / M := Real.sqrt_sq (by positivity)
  have hz_abs : |2 * a * Real.sqrt t| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsqrt_pos]
    have haM : |a| ≤ M := by simp [M]
    calc
      2 * |a| * Real.sqrt t ≤ 2 * M * (1 / M) := by gcongr
      _ = 2 := by field_simp
  have hrem := abs_besselI_one_sub_half_le hz_abs
  have halg :
      besselI 1 (2 * a * Real.sqrt t) / Real.sqrt t - a =
        (besselI 1 (2 * a * Real.sqrt t) - (2 * a * Real.sqrt t) / 2) / Real.sqrt t := by
    field_simp
  rw [Real.dist_eq, halg, abs_div, abs_of_pos hsqrt_pos]
  have hnum :
      |2 * a * Real.sqrt t| ^ 3 / 8 = |a| ^ 3 * t * Real.sqrt t := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsqrt_pos]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    calc
      (2 * |a| * Real.sqrt t) ^ 3 / 8 = |a| ^ 3 * (Real.sqrt t ^ 2) * Real.sqrt t := by ring
      _ = |a| ^ 3 * t * Real.sqrt t := by rw [hsq]
  have haM : |a| ≤ M := by simp [M]
  calc
    |besselI 1 (2 * a * Real.sqrt t) - (2 * a * Real.sqrt t) / 2| / Real.sqrt t
        ≤ (|2 * a * Real.sqrt t| ^ 3 / 8) / Real.sqrt t :=
      div_le_div_of_nonneg_right hrem hsqrt_pos.le
    _ = |a| ^ 3 * t := by
      rw [hnum]
      field_simp
    _ ≤ M ^ 3 * t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) haM 3) ht0.le
    _ < M ^ 3 * (ε / M ^ 3) := mul_lt_mul_of_pos_left ht2 (by positivity)
    _ = ε := by field_simp

end Real
