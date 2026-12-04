/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor

/-!
# Approximate Taylor Polynomials and Uniform Error Bounds

This module defines univariate approximate Taylor polynomials
`PaperLib.Approximation.approxTaylorPoly` from arbitrary coefficient sequences `a : ℕ → ℝ`,
establishes their algebraic properties, continuity, and agreement with Mathlib's
`taylorWithinEval`, and proves coefficient-perturbation and uniform Taylor error bounds (both
non-strict and strict) on symmetric closed intervals `[t₀ - r, t₀ + r]`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Approximation.approxTaylorPoly`: the degree-`m` approximate Taylor polynomial
  `∑ j ∈ Finset.range (m + 1), a j * (t - t₀) ^ j / (j.factorial : ℝ)` centered at `t₀`.

## Main results

* `PaperLib.Approximation.approxTaylorPoly_def`,
  `PaperLib.Approximation.approxTaylorPoly_at_center`,
  `PaperLib.Approximation.approxTaylorPoly_zero`,
  `PaperLib.Approximation.approxTaylorPoly_succ`,
  `PaperLib.Approximation.continuous_approxTaylorPoly`,
  `PaperLib.Approximation.approxTaylorPoly_eq_taylorWithinEval`: evaluation, recursion, continuity,
  and agreement with `taylorWithinEval` for exact `iteratedDerivWithin` coefficients.
* `PaperLib.Approximation.abs_approxTaylorPoly_sub_approxTaylorPoly_le`: coefficient perturbation
  bound for two approximate Taylor polynomials on `[t₀ - r, t₀ + r]`.
* `PaperLib.Approximation.abs_sub_approxTaylorPoly_le`,
  `PaperLib.Approximation.abs_sub_approxTaylorPoly_lt`: non-strict and strict uniform Taylor
  approximation error bounds on `[t₀ - r, t₀ + r]`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer-Verlag, Berlin, 1993, `doi:10.1007/978-3-662-02888-9`,
  ISBN `978-3-540-50627-0`.
* E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  Cambridge, 2003, `doi:10.1017/cbo9780511801181`, ISBN `978-0-521-00794-8`.

## Tags

approximate Taylor polynomial, Taylor remainder, perturbation bound, uniform approximation
-/

public section

noncomputable section

namespace PaperLib.Approximation

open scoped BigOperators Nat
open Set

/-! ### Approximate Taylor Polynomials -/

/-- The degree-`m` approximate Taylor polynomial centered at `t₀` with coefficients `a j`:
$P_m(t) = \sum_{j = 0}^{m} \frac{a_j}{j!}(t - t_0)^j$. -/
def approxTaylorPoly (a : ℕ → ℝ) (m : ℕ) (t₀ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), a j * (t - t₀) ^ j / (j.factorial : ℝ)

/-- Definitional unfolding of `PaperLib.Approximation.approxTaylorPoly`. -/
theorem approxTaylorPoly_def (a : ℕ → ℝ) (m : ℕ) (t₀ t : ℝ) :
    approxTaylorPoly a m t₀ t =
      ∑ j ∈ Finset.range (m + 1), a j * (t - t₀) ^ j / (j.factorial : ℝ) := by rfl

/-- Evaluating an approximate Taylor polynomial at its center `t₀` returns `a 0`. -/
@[simp] theorem approxTaylorPoly_at_center (a : ℕ → ℝ) (m : ℕ) (t₀ : ℝ) :
    approxTaylorPoly a m t₀ t₀ = a 0 := by
  rw [approxTaylorPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro _ _ hj0; simp [zero_pow hj0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

/-- The degree-`0` approximate Taylor polynomial is the constant `a 0`. -/
@[simp] theorem approxTaylorPoly_zero (a : ℕ → ℝ) (t₀ t : ℝ) :
    approxTaylorPoly a 0 t₀ t = a 0 := by simp [approxTaylorPoly_def]

/-- Degree-successor recurrence for `PaperLib.Approximation.approxTaylorPoly`. -/
theorem approxTaylorPoly_succ (a : ℕ → ℝ) (m : ℕ) (t₀ t : ℝ) :
    approxTaylorPoly a (m + 1) t₀ t =
      approxTaylorPoly a m t₀ t + a (m + 1) * (t - t₀) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  rw [approxTaylorPoly_def, approxTaylorPoly_def, Finset.sum_range_succ]

/-- Every approximate Taylor polynomial is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_approxTaylorPoly (a : ℕ → ℝ) (m : ℕ) (t₀ : ℝ) :
    Continuous (approxTaylorPoly a m t₀) := by
  unfold approxTaylorPoly; fun_prop

/-- With exact `iteratedDerivWithin` coefficients, `approxTaylorPoly` equals `taylorWithinEval`.
-/
theorem approxTaylorPoly_eq_taylorWithinEval (f : ℝ → ℝ) (m : ℕ) (s : Set ℝ) (t₀ t : ℝ) :
    approxTaylorPoly (fun j ↦ iteratedDerivWithin j f s t₀) m t₀ t =
      taylorWithinEval f m s t₀ t := by
  rw [approxTaylorPoly_def, taylor_within_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]; ring

/-! ### Perturbation and Uniform Error Bounds -/

private lemma abs_approxTaylor_term_sub_le {x y d t t₀ r : ℝ} {j : ℕ}
    (ht : |t - t₀| ≤ r) (hd : |x - y| ≤ d) :
    |x * (t - t₀) ^ j / (j.factorial : ℝ) - y * (t - t₀) ^ j / (j.factorial : ℝ)| ≤
      d * r ^ j / (j.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  rw [show x * (t - t₀) ^ j / (j.factorial : ℝ) - y * (t - t₀) ^ j / (j.factorial : ℝ) =
    (x - y) * (t - t₀) ^ j / (j.factorial : ℝ) by ring,
    abs_div, abs_mul, abs_pow, abs_of_pos hfac]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hd (pow_le_pow_left₀ (abs_nonneg _) ht j) (pow_nonneg (abs_nonneg _) j)
      ((abs_nonneg _).trans hd)) hfac.le

/-- Coefficient perturbation bound for two approximate Taylor polynomials on `[t₀ - r, t₀ + r]`.
-/
theorem abs_approxTaylorPoly_sub_approxTaylorPoly_le {a b δ : ℕ → ℝ} {m : ℕ} {t₀ r t : ℝ}
    (ht : |t - t₀| ≤ r) (hδ : ∀ j ≤ m, |a j - b j| ≤ δ j) :
    |approxTaylorPoly a m t₀ t - approxTaylorPoly b m t₀ t| ≤
      ∑ j ∈ Finset.range (m + 1), δ j * r ^ j / (j.factorial : ℝ) := by
  rw [approxTaylorPoly_def, approxTaylorPoly_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦
    abs_approxTaylor_term_sub_le ht (hδ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))

private lemma abs_sub_exact_taylor_le {f : ℝ → ℝ} {m : ℕ} {t₀ r t M : ℝ}
    (hr : 0 ≤ r) (ht : t ∈ Icc (t₀ - r) (t₀ + r))
    (hf : ContDiffOn ℝ (m + 1) f (Icc (t₀ - r) (t₀ + r)))
    (hrem : ∀ ξ ∈ Ioo (t₀ - r) (t₀ + r), |iteratedDeriv (m + 1) f ξ| ≤ M) :
    |f t - approxTaylorPoly (fun j ↦ iteratedDeriv j f t₀) m t₀ t| ≤
      M * r ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  rcases eq_or_ne t₀ t with rfl | hne
  · rw [approxTaylorPoly_at_center, iteratedDeriv_zero, sub_self, abs_zero]
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp
    · have hM : 0 ≤ M := (abs_nonneg _).trans (hrem t₀ ⟨by linarith, by linarith⟩); positivity
  · have hrpos : 0 < r := lt_of_le_of_ne hr fun h ↦ hne (by linarith [ht.1, ht.2, h])
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
      (hf.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht))
    have hf_at : ContDiffAt ℝ (m + 1) f t₀ :=
      hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
    have hpoly : approxTaylorPoly (fun j ↦ iteratedDeriv j f t₀) m t₀ t =
        taylorWithinEval f m (uIcc t₀ t) t₀ t := by
      rw [← approxTaylorPoly_eq_taylorWithinEval, approxTaylorPoly_def, approxTaylorPoly_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m)
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne)
          (hf_at.of_le (by exact_mod_cast hjm)) left_mem_uIcc]
    have hξ_mem : ξ ∈ Ioo (t₀ - r) (t₀ + r) :=
      ⟨lt_of_le_of_lt (le_min (by linarith) ht.1) hξ.1,
        lt_of_lt_of_le hξ.2 (max_le (by linarith) ht.2)⟩
    have habs_t : |t - t₀| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hpoly, hlag, abs_div, abs_mul, abs_pow, abs_of_pos hfac]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hrem ξ hξ_mem) (pow_le_pow_left₀ (abs_nonneg _) habs_t (m + 1))
        (pow_nonneg (abs_nonneg _) _) ((abs_nonneg _).trans (hrem ξ hξ_mem))) hfac.le

/-- **Uniform approximate Taylor error theorem on `[t₀ - r, t₀ + r]`**:
$|f(t) - P_m(a; t_0, t)| \le \sum_{j = 0}^m \delta_j r^j / j! + M r^{m + 1} / (m + 1)!$. -/
theorem abs_sub_approxTaylorPoly_le {f : ℝ → ℝ} {a δ : ℕ → ℝ} {m : ℕ} {t₀ r t M : ℝ}
    (hr : 0 ≤ r) (ht : t ∈ Icc (t₀ - r) (t₀ + r))
    (hf : ContDiffOn ℝ (m + 1) f (Icc (t₀ - r) (t₀ + r)))
    (hcoeff : ∀ j ≤ m, |iteratedDeriv j f t₀ - a j| ≤ δ j)
    (hrem : ∀ ξ ∈ Ioo (t₀ - r) (t₀ + r), |iteratedDeriv (m + 1) f ξ| ≤ M) :
    |f t - approxTaylorPoly a m t₀ t| ≤
      (∑ j ∈ Finset.range (m + 1), δ j * r ^ j / (j.factorial : ℝ)) +
        M * r ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have habs_t : |t - t₀| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  linarith [abs_sub_exact_taylor_le hr ht hf hrem,
    abs_approxTaylorPoly_sub_approxTaylorPoly_le habs_t hcoeff,
    abs_sub_le (f t) (approxTaylorPoly (fun j ↦ iteratedDeriv j f t₀) m t₀ t)
      (approxTaylorPoly a m t₀ t)]

/-- Strict uniform approximate Taylor error theorem on `[t₀ - r, t₀ + r]` when every coefficient
error bound is strict (`|iteratedDeriv j f t₀ - a j| < δ j` for all `j ≤ m`). -/
theorem abs_sub_approxTaylorPoly_lt {f : ℝ → ℝ} {a δ : ℕ → ℝ} {m : ℕ} {t₀ r t M : ℝ}
    (hr : 0 ≤ r) (ht : t ∈ Icc (t₀ - r) (t₀ + r))
    (hf : ContDiffOn ℝ (m + 1) f (Icc (t₀ - r) (t₀ + r)))
    (hcoeff : ∀ j ≤ m, |iteratedDeriv j f t₀ - a j| < δ j)
    (hrem : ∀ ξ ∈ Ioo (t₀ - r) (t₀ + r), |iteratedDeriv (m + 1) f ξ| ≤ M) :
    |f t - approxTaylorPoly a m t₀ t| <
      (∑ j ∈ Finset.range (m + 1), δ j * r ^ j / (j.factorial : ℝ)) +
        M * r ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have habs_t : |t - t₀| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 : |approxTaylorPoly (fun j ↦ iteratedDeriv j f t₀) m t₀ t -
      approxTaylorPoly a m t₀ t| <
      ∑ j ∈ Finset.range (m + 1), δ j * r ^ j / (j.factorial : ℝ) := by
    rw [approxTaylorPoly_def, approxTaylorPoly_def, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum
      (fun j hj ↦ abs_approxTaylor_term_sub_le habs_t
        (hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), by
        simpa [pow_zero, Nat.factorial_zero] using hcoeff 0 (Nat.zero_le m)⟩)
  linarith [abs_sub_exact_taylor_le hr ht hf hrem,
    abs_sub_le (f t) (approxTaylorPoly (fun j ↦ iteratedDeriv j f t₀) m t₀ t)
      (approxTaylorPoly a m t₀ t)]

end PaperLib.Approximation
