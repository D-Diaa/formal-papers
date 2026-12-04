/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Two-Phase Sublinear Decay for Implicit Quadratic Descent Recurrences

Analysis of nonnegative real sequences $\{a_k\}_{k \ge 0}$ satisfying the implicit quadratic
descent recurrence
$$a_k - a_{k+1} \ge \alpha a_{k+1}^2 \qquad (\alpha > 0,\, k \ge 0)$$
(Beck, *First-Order Methods in Optimization*, Lemma 11.17). Each step either contracts by at least
$1 / \sqrt{2}$ when $\alpha a_k > 2$ or increases the reciprocal $1 / a_k$ by at least
$\alpha / 2$, yielding for every $N \ge 2$ the explicit two-phase rate
$$a_N \le \max\Bigl\{\Bigl(\frac{1}{\sqrt{2}}\Bigr)^{N-1} a_0,\; \frac{4}{\alpha(N-1)}\Bigr\}.$$

## Main results

* `Optimization.sublinear_decay_step_dichotomy`: one-step dichotomy showing either
  $v \le u / \sqrt{2}$ or $\alpha u \le 2$ with $v + (\alpha / 2) u v \le u$.
* `Optimization.sublinear_decay_of_sq_diff_le`: global two-phase bound for all $N \ge 2$.

## References

* Amir Beck, *First-Order Methods in Optimization*, SIAM, Philadelphia, PA, 2017, Lemma 11.17
  (`doi:10.1137/1.9781611974997`).
* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Springer, Boston, 2004
  (`doi:10.1007/978-1-4419-8853-9`).

## Tags

first-order methods, quadratic descent recurrence, sublinear convergence
-/

public section

namespace Optimization

section SublinearRecurrence

private lemma sublinear_decay_recip_step {α u v : ℝ} (hα : 0 < α) (hv : 0 ≤ v)
    (hsmall : α * u ≤ 2) (hstep : α * v ^ 2 ≤ u - v) :
    v + (α / 2) * u * v ≤ u := by
  rcases le_total v (u / 2) with hv_le | hv_ge
  · nlinarith
  · have hquad : (α / 2) * u * v ≤ α * v ^ 2 := by
      have hpos : 0 ≤ α * v * (v - u / 2) := mul_nonneg (mul_nonneg hα.le hv) (by linarith)
      linarith [show α * v ^ 2 - (α / 2) * u * v = α * v * (v - u / 2) by ring]
    linarith

private lemma sublinear_decay_antitone {α : ℝ} {a : ℕ → ℝ} (hα : 0 < α)
    (hstep : ∀ k, α * (a (k + 1)) ^ 2 ≤ a k - a (k + 1)) : Antitone a :=
  antitone_nat_of_succ_le fun k ↦ by
    have hnonneg : 0 ≤ α * (a (k + 1)) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
    linarith [hstep k]

private lemma sublinear_decay_geom_half {α : ℝ} {a : ℕ → ℝ} (hα : 0 < α)
    (hstep : ∀ k, α * (a (k + 1)) ^ 2 ≤ a k - a (k + 1)) :
    ∀ j : ℕ, 2 < α * a j → a j ≤ (1 / 2 : ℝ) ^ j * a 0 := by
  have hmono := sublinear_decay_antitone hα hstep
  intro j hj
  induction j with
  | zero => simp
  | succ r ih =>
    have hr : 2 < α * a r :=
      hj.trans_le (mul_le_mul_of_nonneg_left (hmono (Nat.le_succ r)) hα.le)
    have hhalf : a (r + 1) ≤ (1 / 2 : ℝ) * a r := by
      nlinarith [hstep r]
    calc
      a (r + 1) ≤ (1 / 2 : ℝ) * a r := hhalf
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * a 0) :=
          mul_le_mul_of_nonneg_left (ih hr) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (r + 1) * a 0 := by rw [pow_succ']; ring

private lemma sublinear_decay_inv_linear {α : ℝ} {a : ℕ → ℝ} (hα : 0 < α)
    (hstep : ∀ k, α * (a (k + 1)) ^ 2 ≤ a k - a (k + 1)) (k0 d : ℕ) :
    α * a k0 ≤ 2 → 0 < a (k0 + d) → ((d + 1 : ℕ) : ℝ) * (α / 2) ≤ 1 / a (k0 + d) := by
  have hmono := sublinear_decay_antitone hα hstep
  induction d with
  | zero =>
    intro hk0 hpos
    simp only [Nat.add_zero] at hpos ⊢
    rw [Nat.cast_one, one_mul, le_div_iff₀ hpos]
    linarith
  | succ t ih =>
    intro hk0 hpos
    have ht_pos : 0 < a (k0 + t) := hpos.trans_le (hmono (by omega))
    have hsmall_t : α * a (k0 + t) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hmono (Nat.le_add_right k0 t)) hα.le).trans hk0
    have hone_step : 1 / a (k0 + t) + α / 2 ≤ 1 / a (k0 + (t + 1)) := by
      have heq : k0 + (t + 1) = k0 + t + 1 := by omega
      rw [heq] at hpos ⊢
      have hprod := sublinear_decay_recip_step hα hpos.le hsmall_t (hstep (k0 + t))
      have hmul : (1 / a (k0 + t) + α / 2) * (a (k0 + t) * a (k0 + t + 1)) ≤
          (1 / a (k0 + t + 1)) * (a (k0 + t) * a (k0 + t + 1)) := by
        have h1 : (1 / a (k0 + t) + α / 2) * (a (k0 + t) * a (k0 + t + 1)) =
            a (k0 + t + 1) + (α / 2) * a (k0 + t) * a (k0 + t + 1) := by
          field_simp [ht_pos.ne']
        have h2 : (1 / a (k0 + t + 1)) * (a (k0 + t) * a (k0 + t + 1)) = a (k0 + t) := by
          field_simp [hpos.ne']
        linarith
      exact le_of_mul_le_mul_right hmul (mul_pos ht_pos hpos)
    have hih := ih hk0 ht_pos
    have hcast : ((t + 1 + 1 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- One-step dichotomy for $u, v \ge 0$ and $\alpha > 0$ satisfying $\alpha v^2 \le u - v$:
either $v \le u / \sqrt{2}$ (which occurs when $\alpha u > 2$), or $\alpha u \le 2$ and
$v + (\alpha / 2) u v \le u$ (so $v^{-1} - u^{-1} \ge \alpha / 2$ when $v > 0$). -/
theorem sublinear_decay_step_dichotomy {α u v : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hstep : α * v ^ 2 ≤ u - v) :
    v ≤ u / Real.sqrt 2 ∨ (α * u ≤ 2 ∧ v + (α / 2) * u * v ≤ u) := by
  by_cases hbig : 2 < α * u
  · left
    by_contra hgt
    push Not at hgt
    have hu_pos : 0 < u := by nlinarith
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hv_gt : u < Real.sqrt 2 * v := by linarith [(div_lt_iff₀ hsq2).mp hgt]
    have hv_pos : 0 < v := by nlinarith
    have hsq : u ^ 2 < 2 * v ^ 2 := by
      have h1 : u ^ 2 < (Real.sqrt 2 * v) ^ 2 := by nlinarith
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at h1
    have h1 : α * u ^ 2 < 2 * (α * v ^ 2) := by nlinarith
    have h2 : 2 * u < α * u ^ 2 := by nlinarith
    linarith
  · right
    push Not at hbig
    exact ⟨hbig, sublinear_decay_recip_step hα hv hbig hstep⟩

/-- **Beck's two-phase sublinear rate (Lemma 11.17):** if $\{a_k\}_{k \ge 0}$ is nonnegative,
$\alpha > 0$, and $a_k - a_{k+1} \ge \alpha a_{k+1}^2$ for all $k \ge 0$, then for every
$N \ge 2$, $a_N \le \max\{(1 / \sqrt{2})^{N-1} a_0,\, 4 / (\alpha (N - 1))\}$. -/
theorem sublinear_decay_of_sq_diff_le {α : ℝ} {a : ℕ → ℝ} (hα : 0 < α) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, α * (a (k + 1)) ^ 2 ≤ a k - a (k + 1)) {N : ℕ} (hN : 2 ≤ N) :
    a N ≤ max ((1 / Real.sqrt 2) ^ (N - 1) * a 0) (4 / (α * ((N - 1 : ℕ) : ℝ))) := by
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hinv_sq2_le_one : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one hsq2]
    have h1 : (1 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
    nlinarith
  have hhalf_eq : (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hmono : Antitone a := sublinear_decay_antitone hα hstep
  have hgeom_half := sublinear_decay_geom_half hα hstep
  classical
  -- Step 1: Split on whether the sequence enters $\alpha a_k \le 2$ by step $N$.
  by_cases hex : ∃ k ≤ N, α * a k ≤ 2
  · obtain ⟨hk0_le, hk0⟩ := Nat.find_spec hex
    set k0 := Nat.find hex
    set d := N - k0
    have hN_eq : k0 + d = N := Nat.add_sub_of_le hk0_le
    -- Step 2: Compare time spent in the geometric phase ($k_0 - 1$) vs. algebraic phase ($d$).
    by_cases hd : d ≤ k0 - 1
    · have hk0_pos : 1 ≤ k0 := by omega
      have hpred_lt : k0 - 1 < k0 := by omega
      have hpred_le : k0 - 1 ≤ N := by omega
      have hpred_big : 2 < α * a (k0 - 1) := by
        by_contra hnot
        push Not at hnot
        exact Nat.find_min hex hpred_lt ⟨hpred_le, hnot⟩
      refine le_max_of_le_left ?_
      have hpow_le : (1 / 2 : ℝ) ^ (k0 - 1) ≤ (1 / Real.sqrt 2) ^ (N - 1) := by
        rw [hhalf_eq, ← pow_mul]
        exact pow_le_pow_of_le_one (by positivity) hinv_sq2_le_one (by omega : N - 1 ≤ 2 * (k0 - 1))
      calc
        a N ≤ a (k0 - 1) := hmono hpred_le
        _ ≤ (1 / 2 : ℝ) ^ (k0 - 1) * a 0 := hgeom_half (k0 - 1) hpred_big
        _ ≤ (1 / Real.sqrt 2) ^ (N - 1) * a 0 :=
            mul_le_mul_of_nonneg_right hpow_le (ha 0)
    · -- Step 3: Accumulate reciprocal increments over the algebraic phase.
      refine le_max_of_le_right ?_
      rcases eq_or_lt_of_le (ha N) with haN_zero | haN_pos
      · rw [← haN_zero]; positivity
      · have ha_kd_pos : 0 < a (k0 + d) := by rwa [hN_eq]
        have hlin := sublinear_decay_inv_linear hα hstep k0 d hk0 ha_kd_pos
        rw [hN_eq] at hlin
        have hscale : α * ((N - 1 : ℕ) : ℝ) / 4 ≤ ((d + 1 : ℕ) : ℝ) * (α / 2) := by
          have hnat_le : ((N - 1 : ℕ) : ℝ) ≤ 2 * ((d + 1 : ℕ) : ℝ) := by
            have hcast : ((N - 1 : ℕ) : ℝ) ≤ ((2 * (d + 1) : ℕ) : ℝ) :=
              Nat.cast_le.mpr (by omega)
            simpa [Nat.cast_mul] using hcast
          nlinarith
        have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [le_div_iff₀ (mul_pos hα hNm1_pos)]
        have hmul := (le_div_iff₀ haN_pos).mp (hscale.trans hlin)
        linarith
  · push Not at hex
    refine le_max_of_le_left ?_
    have hpow_le : (1 / 2 : ℝ) ^ N ≤ (1 / Real.sqrt 2) ^ (N - 1) := by
      rw [hhalf_eq, ← pow_mul]
      exact pow_le_pow_of_le_one (by positivity) hinv_sq2_le_one (by omega : N - 1 ≤ 2 * N)
    calc
      a N ≤ (1 / 2 : ℝ) ^ N * a 0 := hgeom_half N (hex N le_rfl)
      _ ≤ (1 / Real.sqrt 2) ^ (N - 1) * a 0 := mul_le_mul_of_nonneg_right hpow_le (ha 0)

end SublinearRecurrence

end Optimization

end
