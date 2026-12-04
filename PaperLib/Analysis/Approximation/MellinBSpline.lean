module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Mellin B-Spline Kernels

Defines the Mellin B-spline kernel $B_n(z)$ of order $n \in \mathbb{N}$ on $(0, \infty)$ under
standard Lean axioms, proving general-order properties ($n = 1$ Haar box form, continuity on
$(0, \infty)$ for $n \ge 2$, compact support in $[e^{-n/2}, e^{n/2}]$ for $n \ge 1$) and order-2
and order-3 closed forms, positivity, infima, logarithmic-moment bounds, and unit Haar integrals.

## Main declarations

* General (`Real`): `Real.mellinBSpline`, `Real.mellinBSpline_def`,
  `Real.mellinBSpline_eq_of_two_le`, `Real.mellinBSpline_one_eq`,
  `Real.continuousOn_mellinBSpline`, `Real.mellinBSpline_eq_zero_of_not_mem_Icc`.
* Orders 2 & 3 (`Real`): `Real.mellinBSpline_two_eq`, `Real.mellinBSpline_two_nonneg`,
  `Real.mellinBSpline_two_le_one`, `Real.mellinBSpline_two_exp_one`,
  `Real.sInf_mellinBSpline_two_Icc_one_exp`, `Real.half_le_mellinBSpline_two_of_mem_Icc`,
  `Real.sInf_mellinBSpline_two_symm_Icc`, `Real.exists_bound_mellinBSpline_two_mul_rpow`,
  `Real.mellinBSpline_three_nonneg`, `Real.one_eighth_le_mellinBSpline_three_of_mem_Icc`,
  `Real.sInf_mellinBSpline_three_Icc_one_exp`, `Real.exists_bound_mellinBSpline_three_mul_rpow`.
* Haar integrals (`MeasureTheory`): `MeasureTheory.integrableOn_mellinBSpline_two_div`,
  `MeasureTheory.integral_mellinBSpline_two_div`,
  `MeasureTheory.integrableOn_mellinBSpline_two_mul_rpow_div`,
  `MeasureTheory.integrableOn_mellinBSpline_three_div`,
  `MeasureTheory.integral_mellinBSpline_three_div`,
  `MeasureTheory.integrableOn_mellinBSpline_three_mul_rpow_div`.
-/

public section

open Set

namespace Real

/-! ### Alternating Binomial Sums and General Mellin B-Spline Kernels -/

private lemma alternating_binomial_sum_zero :
    ∀ (n j : ℕ), j < n →
      (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (k : ℝ) ^ j) = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
      have h := add_pow (-1 : ℝ) 1 (n + 1)
      rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero n)] at h
      simpa [mul_assoc] using h.symm
  | n + 1, j + 1, hj => by
      have hjn : j < n := Nat.lt_of_succ_lt_succ hj
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero j), mul_zero, add_zero]
      have hcongr :
          (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ (i + 1) * ((n + 1).choose (i + 1) : ℝ) *
            ((i + 1 : ℕ) : ℝ) ^ (j + 1)) = -((n + 1 : ℝ) * ∑ i ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((i : ℝ) + 1) ^ j) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hch : ((n + 1).choose (i + 1) * (i + 1) : ℝ) = ((n + 1) * n.choose i : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
        rw [pow_succ (-1 : ℝ) i, pow_succ ((i + 1 : ℕ) : ℝ) j]
        have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
        calc _ = -((-1 : ℝ) ^ i * (((n + 1).choose (i + 1) * (i + 1) : ℝ) *
                    ((i + 1 : ℕ) : ℝ) ^ j)) := by push_cast; ring
             _ = -((n + 1 : ℝ) * ((-1 : ℝ) ^ i * (n.choose i : ℝ) * ((i : ℝ) + 1) ^ j)) := by
                    rw [hch, hcast]; ring
      rw [hcongr]
      suffices (∑ i ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((i : ℝ) + 1) ^ j) = 0 by rw [this, mul_zero, neg_zero]
      simp_rw [add_pow (_ : ℝ) 1 j, one_pow, mul_one, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [show (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) *
            ((i : ℝ) ^ m * (j.choose m : ℝ))) = (j.choose m : ℝ) * ∑ i ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ i * (n.choose i : ℝ) * (i : ℝ) ^ m from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        alternating_binomial_sum_zero n m
          (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hjn), mul_zero]

private lemma alternating_binomial_sum_sub_pow {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * (y - (k : ℝ)) ^ (n - 1)) = 0 := by
  have hpow : ∀ k : ℕ, (y - (k : ℝ)) ^ (n - 1) = ∑ j ∈ Finset.range n,
      ((n - 1).choose j : ℝ) * y ^ (n - 1 - j) * (-1 : ℝ) ^ j * (k : ℝ) ^ j := fun k ↦ by
    rw [sub_eq_add_neg, add_comm y, add_pow (-(k : ℝ)) y (n - 1), Nat.sub_add_cancel hn]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_eq_neg_one_mul (k : ℝ), mul_pow]; ring
  simp_rw [hpow, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [show (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        (((n - 1).choose j : ℝ) * y ^ (n - 1 - j) * (-1 : ℝ) ^ j * (k : ℝ) ^ j)) =
      ((n - 1).choose j : ℝ) * y ^ (n - 1 - j) * (-1 : ℝ) ^ j * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * (k : ℝ) ^ j from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    alternating_binomial_sum_zero n j (Finset.mem_range.mp hj), mul_zero]

private lemma pos_pow_eq_max_pow {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (if 0 < t then t ^ m else 0) = (max t 0) ^ m := by
  split_ifs with ht
  · rw [max_eq_left ht.le]
  · rw [max_eq_right (not_lt.mp ht), zero_pow (by omega)]

/-- The Mellin B-spline kernel $B_n(z)$ of positive integer order $n \ge 1$ evaluated at
$z \in \mathbb{R}$ (set to $0$ at $n = 0$):
$B_n(z) = \frac{1}{(n - 1)!} \sum_{k = 0}^n (-1)^k \binom{n}{k}
  (\frac{n}{2} + \log z - k)_+^{n - 1}$,
where $(t)_+^m = t^m$ for $t > 0$ and $0$ for $t \le 0$. -/
noncomputable def mellinBSpline (n : ℕ) (z : ℝ) : ℝ :=
  if n = 0 then 0
  else ((n - 1).factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (n.choose k : ℝ) *
      (if 0 < (n : ℝ) / 2 + Real.log z - (k : ℝ) then
        ((n : ℝ) / 2 + Real.log z - (k : ℝ)) ^ (n - 1) else 0)

/-- Definitional unfolding of `Real.mellinBSpline`. -/
theorem mellinBSpline_def (n : ℕ) (z : ℝ) :
    mellinBSpline n z = if n = 0 then 0
      else ((n - 1).factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          (if 0 < (n : ℝ) / 2 + Real.log z - (k : ℝ) then
            ((n : ℝ) / 2 + Real.log z - (k : ℝ)) ^ (n - 1) else 0) := by
  rfl

/-- For order $n \ge 2$, the truncated powers in `Real.mellinBSpline` coincide with
$(\max(\frac{n}{2} + \log z - k, 0))^{n - 1}$. -/
theorem mellinBSpline_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) (z : ℝ) :
    mellinBSpline n z = ((n - 1).factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        (max ((n : ℝ) / 2 + Real.log z - (k : ℝ)) 0) ^ (n - 1) := by
  rw [mellinBSpline_def]; split_ifs with h0
  · omega
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pos_pow_eq_max_pow (by omega)]

/-- On $(0, \infty)$, the first-order Mellin B-spline kernel $B_1(z)$ is the central Haar box
spline $\mathbf{1}_{(e^{-1/2}, e^{1/2}]}(z)$. -/
theorem mellinBSpline_one_eq {z : ℝ} (hz : 0 < z) :
    mellinBSpline 1 z =
      if z ∈ Set.Ioc (Real.exp (-(1 / 2 : ℝ))) (Real.exp (1 / 2 : ℝ)) then 1 else 0 := by
  rw [mellinBSpline_def]
  simp only [one_ne_zero, ↓reduceIte, tsub_self, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, pow_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, sub_zero, pow_one, neg_mul,
    Set.mem_Ioc, ← Real.lt_log_iff_exp_lt hz, ← Real.log_le_iff_le_exp hz]
  by_cases h1 : -(1 / 2 : ℝ) < Real.log z <;> by_cases h2 : Real.log z ≤ 1 / 2 <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;> split_ifs <;> linarith

/-- For every order $n \ge 2$, the Mellin B-spline kernel $B_n$ is continuous on $(0, \infty)$. -/
theorem continuousOn_mellinBSpline {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (mellinBSpline n) (Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ fun z _ ↦ mellinBSpline_eq_of_two_le hn z
  have hsum : ∀ s : Finset ℕ, ContinuousOn
      (fun z : ℝ ↦ ∑ k ∈ s, (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        (max ((n : ℝ) / 2 + Real.log z - (k : ℝ)) 0) ^ (n - 1)) (Set.Ioi 0) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.sum_empty] using continuousOn_const
    | cons k t _ ih =>
        simp_rw [Finset.sum_cons]
        refine ContinuousOn.add (continuousOn_const.mul (ContinuousOn.pow (ContinuousOn.sup
          ((continuousOn_const.add (continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)).sub
            continuousOn_const) continuousOn_const) _)) ih
  exact continuousOn_const.mul (hsum _)

/-- For $n \ge 1$ and $z > 0$, the Mellin B-spline kernel $B_n(z)$ vanishes outside the compact
interval $[e^{-n/2}, e^{n/2}]$. -/
theorem mellinBSpline_eq_zero_of_not_mem_Icc {n : ℕ} {z : ℝ} (hn : 1 ≤ n) (hz : 0 < z)
    (hz_not : z ∉ Set.Icc (Real.exp (-(n : ℝ) / 2)) (Real.exp ((n : ℝ) / 2))) :
    mellinBSpline n z = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz_not
  rw [mellinBSpline_def]; split_ifs with h0
  · omega
  · rcases hz_not with hlt | hgt
    · have hlog : Real.log z < -(n : ℝ) / 2 := (Real.log_lt_iff_lt_exp hz).mpr hlt
      rw [Finset.sum_eq_zero fun k _ ↦ by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        split_ifs <;> [linarith; exact mul_zero _], mul_zero]
    · have hlog : (n : ℝ) / 2 < Real.log z := (Real.lt_log_iff_exp_lt hz).mpr hgt
      rw [Finset.sum_congr rfl fun k hk ↦ by
        have hkle : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        split_ifs <;> [rfl; linarith], alternating_binomial_sum_sub_pow hn, mul_zero]

/-! ### Second-Order Mellin B-Spline Kernel -/

/-- Closed-form expression for the second-order Mellin B-spline kernel:
$B_2(z) = \max(0, 1 - |\log z|)$. -/
theorem mellinBSpline_two_eq (z : ℝ) : mellinBSpline 2 z = max 0 (1 - |Real.log z|) := by
  rw [mellinBSpline_eq_of_two_le (le_refl 2)]
  simp only [Nat.cast_one, pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  norm_num [Nat.factorial, Nat.choose]
  rw [abs_eq_max_neg]; simp only [max_def]; split_ifs <;> linarith

/-- The second-order Mellin B-spline kernel is everywhere nonnegative. -/
theorem mellinBSpline_two_nonneg (z : ℝ) : 0 ≤ mellinBSpline 2 z := by
  rw [mellinBSpline_two_eq]; exact le_max_left 0 _

/-- The second-order Mellin B-spline kernel is bounded above by $1$. -/
theorem mellinBSpline_two_le_one (z : ℝ) : mellinBSpline 2 z ≤ 1 := by
  rw [mellinBSpline_two_eq]; exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

/-- At $z = e$, the second-order Mellin B-spline kernel vanishes: $B_2(e) = 0$. -/
theorem mellinBSpline_two_exp_one : mellinBSpline 2 (Real.exp 1) = 0 := by
  rw [mellinBSpline_two_eq, Real.log_exp, abs_one, sub_self, max_self]

/-- The infimum of $B_2(z)$ over $[1, e]$ is $0$. -/
theorem sInf_mellinBSpline_two_Icc_one_exp :
    sInf (mellinBSpline 2 '' Set.Icc 1 (Real.exp 1)) = 0 :=
  IsLeast.csInf_eq ⟨⟨Real.exp 1, ⟨Real.one_le_exp zero_le_one, le_rfl⟩,
    mellinBSpline_two_exp_one⟩, fun _ ⟨z, _, hz⟩ ↦ hz ▸ mellinBSpline_two_nonneg z⟩

/-- On $[e^{-1/2}, e^{1/2}]$, the second-order Mellin B-spline kernel satisfies
$B_2(z) \ge 1/2$. -/
theorem half_le_mellinBSpline_two_of_mem_Icc {z : ℝ}
    (hz : z ∈ Set.Icc (Real.exp (-(1 / 2 : ℝ))) (Real.exp (1 / 2 : ℝ))) :
    (1 / 2 : ℝ) ≤ mellinBSpline 2 z := by
  have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz.1
  have habs : |Real.log z| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [(Real.le_log_iff_exp_le hzpos).mpr hz.1],
      (Real.log_le_iff_le_exp hzpos).mpr hz.2⟩
  rw [mellinBSpline_two_eq]; exact le_trans (by linarith) (le_max_right 0 (1 - |Real.log z|))

/-- The infimum of $B_2(z)$ over $[e^{-1/2}, e^{1/2}]$ equals $1/2$. -/
theorem sInf_mellinBSpline_two_symm_Icc :
    sInf (mellinBSpline 2 '' Set.Icc (Real.exp (-(1 / 2 : ℝ))) (Real.exp (1 / 2 : ℝ))) = 1 / 2 :=
  IsLeast.csInf_eq ⟨⟨Real.exp (1 / 2 : ℝ), ⟨Real.exp_le_exp.mpr (by norm_num), le_rfl⟩, by
      rw [mellinBSpline_two_eq, Real.log_exp]; norm_num⟩,
    fun _ ⟨_, hz, h⟩ ↦ h ▸ half_le_mellinBSpline_two_of_mem_Icc hz⟩

/-- For every $r \ge 0$, $|B_2(z)|\,|\log z|^r$ is uniformly bounded on $(0, \infty)$. -/
theorem exists_bound_mellinBSpline_two_mul_rpow {r : ℝ} (hr : 0 ≤ r) :
    ∃ C ≥ 0, ∀ z > 0, |mellinBSpline 2 z| * |Real.log z| ^ r ≤ C := by
  refine ⟨1, zero_le_one, fun z _ ↦ ?_⟩
  rw [abs_of_nonneg (mellinBSpline_two_nonneg z)]
  rcases le_or_gt |Real.log z| 1 with hle | hgt
  · simpa using mul_le_mul (mellinBSpline_two_le_one z)
      (Real.rpow_le_one (abs_nonneg _) hle hr) (Real.rpow_nonneg (abs_nonneg _) r) zero_le_one
  · rw [mellinBSpline_two_eq, max_eq_left (by linarith), zero_mul]; exact zero_le_one

/-! ### Third-Order Mellin B-Spline Kernel -/

private noncomputable def bsplineThreeAux (x : ℝ) : ℝ :=
  if x ≤ -(3 / 2 : ℝ) then 0
  else if x ≤ -(1 / 2 : ℝ) then (3 / 2 + x) ^ 2 / 2
  else if x ≤ (1 / 2 : ℝ) then 3 / 4 - x ^ 2
  else if x ≤ (3 / 2 : ℝ) then (3 / 2 - x) ^ 2 / 2
  else 0

private lemma bsplineThreeAux_eq_max_sum (x : ℝ) :
    bsplineThreeAux x = (2 : ℝ)⁻¹ * (max (3 / 2 + x) 0 ^ 2 - 3 * max (1 / 2 + x) 0 ^ 2 +
      3 * max (x - 1 / 2) 0 ^ 2 - max (x - 3 / 2) 0 ^ 2) := by
  unfold bsplineThreeAux; split_ifs
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]; norm_num
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]; ring

private lemma mellinBSpline_three_eq_aux (z : ℝ) :
    mellinBSpline 3 z = bsplineThreeAux (Real.log z) := by
  rw [mellinBSpline_eq_of_two_le (by norm_num), bsplineThreeAux_eq_max_sum]
  simp only [Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]
  rw [show (3 / 2 : ℝ) + Real.log z - 1 = 1 / 2 + Real.log z by ring,
    show (3 / 2 : ℝ) + Real.log z - 2 = Real.log z - 1 / 2 by ring,
    show (3 / 2 : ℝ) + Real.log z - 3 = Real.log z - 3 / 2 by ring]; ring

private lemma bsplineThreeAux_nonneg (x : ℝ) : 0 ≤ bsplineThreeAux x := by
  unfold bsplineThreeAux; split_ifs <;> first | exact le_rfl | positivity | nlinarith

private lemma bsplineThreeAux_le (x : ℝ) : bsplineThreeAux x ≤ 3 / 4 := by
  unfold bsplineThreeAux; split_ifs <;> nlinarith

private lemma bsplineThreeAux_eq_zero_of_not_mem_Icc {x : ℝ}
    (hx : x ∉ Set.Icc (-(3 / 2 : ℝ)) (3 / 2)) : bsplineThreeAux x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  unfold bsplineThreeAux; split_ifs <;> rcases hx with h | h <;> first | rfl | linarith

private lemma bsplineThreeAux_abs (x : ℝ) : bsplineThreeAux |x| = bsplineThreeAux x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx]; unfold bsplineThreeAux; split_ifs <;> nlinarith

private lemma continuous_bsplineThreeAux : Continuous bsplineThreeAux := by
  rw [show bsplineThreeAux = _ from funext bsplineThreeAux_eq_max_sum]; fun_prop

/-- For all $z \in \mathbb{R}$, the third-order Mellin B-spline kernel is nonnegative. -/
theorem mellinBSpline_three_nonneg (z : ℝ) : 0 ≤ mellinBSpline 3 z := by
  rw [mellinBSpline_three_eq_aux]; exact bsplineThreeAux_nonneg (Real.log z)

/-- On $[1, e]$, the third-order Mellin B-spline kernel satisfies $B_3(z) \ge 1/8$. -/
theorem one_eighth_le_mellinBSpline_three_of_mem_Icc (z : ℝ)
    (hz : z ∈ Set.Icc 1 (Real.exp 1)) : (1 / 8 : ℝ) ≤ mellinBSpline 3 z := by
  have hlog0 : 0 ≤ Real.log z := Real.log_nonneg hz.1
  have hlog1 : Real.log z ≤ 1 :=
    (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one hz.1)).mpr hz.2
  rw [mellinBSpline_three_eq_aux]; unfold bsplineThreeAux; split_ifs <;> nlinarith

/-- The infimum of $B_3(z)$ over $[1, e]$ equals $1/8$. -/
theorem sInf_mellinBSpline_three_Icc_one_exp :
    sInf (mellinBSpline 3 '' Set.Icc 1 (Real.exp 1)) = 1 / 8 :=
  IsLeast.csInf_eq ⟨⟨Real.exp 1, ⟨Real.one_le_exp zero_le_one, le_rfl⟩, by
      rw [mellinBSpline_three_eq_aux, Real.log_exp]; unfold bsplineThreeAux; norm_num⟩,
    fun _ ⟨z, hz, h⟩ ↦ h ▸ one_eighth_le_mellinBSpline_three_of_mem_Icc z hz⟩

/-- For every $r \ge 0$, $|B_3(z)|\,|\log z|^r$ is uniformly bounded on $(0, \infty)$. -/
theorem exists_bound_mellinBSpline_three_mul_rpow {r : ℝ} (hr : 0 ≤ r) :
    ∃ C ≥ 0, ∀ z > 0, |mellinBSpline 3 z| * |Real.log z| ^ r ≤ C := by
  refine ⟨(3 / 4 : ℝ) * (3 / 2 : ℝ) ^ r, by positivity, fun z _ ↦ ?_⟩
  rw [abs_of_nonneg (mellinBSpline_three_nonneg z), mellinBSpline_three_eq_aux]
  rcases le_or_gt |Real.log z| (3 / 2) with hle | hgt
  · exact mul_le_mul (bsplineThreeAux_le _) (Real.rpow_le_rpow (abs_nonneg _) hle hr)
      (Real.rpow_nonneg (abs_nonneg _) r) (by positivity)
  · have hnot : Real.log z ∉ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) := by
      rw [Set.mem_Icc, ← abs_le]; exact not_le.mpr hgt
    rw [bsplineThreeAux_eq_zero_of_not_mem_Icc hnot, zero_mul]; positivity

end Real

namespace MeasureTheory

open Real

/-! ### Multiplicative Haar Integrals and Logarithmic Moments -/

private lemma integrable_of_continuous_support_Icc {g : ℝ → ℝ} {a : ℝ}
    (hg : Continuous g) (hsupp : ∀ x, x ∉ Set.Icc (-a) a → g x = 0) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      by_contra fun hnot ↦ hx (hsupp x hnot))

private lemma integrableOn_div_of_log_comp {f g : ℝ → ℝ} {a : ℝ}
    (heq : Set.EqOn f (fun z ↦ g (Real.log z) / z) (Set.Ioi 0))
    (hg : Continuous g) (hsupp : ∀ x, x ∉ Set.Icc (-a) a → g x = 0) :
    IntegrableOn f (Set.Ioi 0) volume := by
  have heq' : Set.EqOn f (fun z : ℝ ↦ z⁻¹ • g (Real.log z)) (Set.Ioi 0) := fun z hz ↦ by
    rw [heq hz]; simp [smul_eq_mul, div_eq_inv_mul]
  rw [integrableOn_congr_fun heq' measurableSet_Ioi, integrableOn_comp_log_Ioi_zero g]
  exact integrable_of_continuous_support_Icc hg hsupp

private lemma integral_div_eq_two_mul_Ioc {f g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (heq : Set.EqOn f (fun z ↦ g (Real.log z) / z) (Set.Ioi 0))
    (hg : Continuous g) (hsupp : ∀ x, x ∉ Set.Icc (-a) a → g x = 0) (heven : ∀ x, g |x| = g x) :
    (∫ z in Set.Ioi (0 : ℝ), f z) = 2 * ∫ x in Set.Ioc (0 : ℝ) a, g x := by
  have heq' : Set.EqOn f (fun z : ℝ ↦ z⁻¹ • g (Real.log z)) (Set.Ioi 0) := fun z hz ↦ by
    rw [heq hz]; simp [smul_eq_mul, div_eq_inv_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi heq', integral_comp_log_Ioi_zero]
  conv_lhs => rw [show g = fun x ↦ g |x| from funext fun x ↦ (heven x).symm]
  have hint := integrable_of_continuous_support_Icc hg hsupp
  rw [integral_comp_abs (f := g), ← Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    setIntegral_congr_fun measurableSet_Ioi (g := fun _ : ℝ ↦ 0)
      fun x hx ↦ hsupp x fun h ↦ by linarith [mem_Ioi.mp hx, h.2],
    integral_zero, add_zero]

private lemma max_zero_one_sub_abs_eq_zero {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    max 0 (1 - |x|) = 0 := by
  rw [Set.mem_Icc, ← abs_le, not_le] at hx; exact max_eq_left (by linarith)

/-- The second-order Mellin B-spline kernel is integrable with respect to $\mathrm{d}z / z$. -/
theorem integrableOn_mellinBSpline_two_div :
    IntegrableOn (fun z : ℝ ↦ Real.mellinBSpline 2 z / z) (Set.Ioi 0) volume :=
  integrableOn_div_of_log_comp (a := 1) (g := fun x ↦ max 0 (1 - |x|))
    (fun z _ ↦ by rw [mellinBSpline_two_eq]) (by fun_prop) fun _ ↦ max_zero_one_sub_abs_eq_zero

/-- Unit Haar integral of $B_2$: $\int_0^\infty B_2(z)\,\frac{\mathrm{d}z}{z} = 1$. -/
theorem integral_mellinBSpline_two_div :
    (∫ z in Set.Ioi (0 : ℝ), Real.mellinBSpline 2 z / z) = 1 := by
  rw [integral_div_eq_two_mul_Ioc zero_le_one (g := fun x ↦ max 0 (1 - |x|))
    (fun z _ ↦ by rw [mellinBSpline_two_eq]) (by fun_prop)
    (fun _ ↦ max_zero_one_sub_abs_eq_zero) (fun x ↦ by simp),
    setIntegral_congr_fun measurableSet_Ioc (g := fun x : ℝ ↦ 1 - x)
      (fun x hx ↦ by rw [abs_of_pos hx.1, max_eq_right (by linarith [hx.2])]),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp; norm_num

/-- Every $r$-th ($r \ge 0$) absolute logarithmic moment of $B_2$ is Haar-integrable on
$(0, \infty)$. -/
theorem integrableOn_mellinBSpline_two_mul_rpow_div {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun z : ℝ ↦ |Real.mellinBSpline 2 z| * |Real.log z| ^ r / z)
      (Set.Ioi 0) volume :=
  integrableOn_div_of_log_comp (a := 1) (g := fun x ↦ |max 0 (1 - |x|)| * |x| ^ r)
    (fun z _ ↦ by rw [mellinBSpline_two_eq])
    ((continuous_const.max (continuous_const.sub continuous_abs)).abs.mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr hr))
    fun _ hx ↦ by rw [max_zero_one_sub_abs_eq_zero hx, abs_zero, zero_mul]

/-- The third-order Mellin B-spline kernel is integrable with respect to $\mathrm{d}z / z$. -/
theorem integrableOn_mellinBSpline_three_div :
    IntegrableOn (fun z : ℝ ↦ Real.mellinBSpline 3 z / z) (Set.Ioi 0) volume :=
  integrableOn_div_of_log_comp (a := 3 / 2) (g := Real.bsplineThreeAux)
    (fun z _ ↦ by rw [Real.mellinBSpline_three_eq_aux])
    Real.continuous_bsplineThreeAux fun _ ↦ Real.bsplineThreeAux_eq_zero_of_not_mem_Icc

/-- Unit Haar integral of $B_3$: $\int_0^\infty B_3(z)\,\frac{\mathrm{d}z}{z} = 1$. -/
theorem integral_mellinBSpline_three_div :
    (∫ z in Set.Ioi (0 : ℝ), Real.mellinBSpline 3 z / z) = 1 := by
  rw [integral_div_eq_two_mul_Ioc (by norm_num : (0 : ℝ) ≤ 3 / 2) (g := Real.bsplineThreeAux)
    (fun z _ ↦ by rw [Real.mellinBSpline_three_eq_aux]) Real.continuous_bsplineThreeAux
    (fun _ ↦ Real.bsplineThreeAux_eq_zero_of_not_mem_Icc) Real.bsplineThreeAux_abs]
  have hint := integrable_of_continuous_support_Icc (a := 3 / 2)
    Real.continuous_bsplineThreeAux fun _ ↦ Real.bsplineThreeAux_eq_zero_of_not_mem_Icc
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
  have hmid1 : (∫ x in Set.Ioc (0 : ℝ) (1 / 2), Real.bsplineThreeAux x) = 1 / 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x : ℝ ↦ 3 / 4 - x ^ 2)
        (fun x hx ↦ by unfold Real.bsplineThreeAux; split_ifs <;> linarith [hx.1, hx.2]),
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_pow 2)]
    simp; norm_num
  have hmid2 : (∫ x in Set.Ioc (1 / 2 : ℝ) (3 / 2), Real.bsplineThreeAux x) = 1 / 6 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x : ℝ ↦ (3 / 2 - x) ^ 2 / 2)
        (fun x hx ↦ by unfold Real.bsplineThreeAux; split_ifs <;> linarith [hx.1, hx.2]),
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) (3 / 2)]
    simp; norm_num
  rw [hmid1, hmid2]; norm_num

/-- Every $r$-th ($r \ge 0$) absolute logarithmic moment of $B_3$ is Haar-integrable on
$(0, \infty)$. -/
theorem integrableOn_mellinBSpline_three_mul_rpow_div {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun z : ℝ ↦ |Real.mellinBSpline 3 z| * |Real.log z| ^ r / z)
      (Set.Ioi 0) volume :=
  integrableOn_div_of_log_comp (a := 3 / 2) (g := fun x ↦ |Real.bsplineThreeAux x| * |x| ^ r)
    (fun z _ ↦ by rw [Real.mellinBSpline_three_eq_aux])
    (Real.continuous_bsplineThreeAux.abs.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hr))
    fun _ hx ↦ by rw [Real.bsplineThreeAux_eq_zero_of_not_mem_Icc hx, abs_zero, zero_mul]

end MeasureTheory
