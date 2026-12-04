/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Real Jacobi Theta Functions $\vartheta_2$ and $\vartheta_4$: Modular Duality and Splitting

This module complements `RealTheta` ($\vartheta_3$) and `LemniscaticMoment` ($\vartheta_4$) with
the real-variable companion theta series
$\vartheta_2(x) = \sum_{n \in \mathbb{Z}} e^{-\pi (n - 1/2)^2 x}$ on $(0, \infty)$, proving its
bridge to Mathlib's `HurwitzZeta.evenKernel`, the modular duality
$\vartheta_4(1 / x) = \sqrt{x}\,\vartheta_2(x)$ and
$\vartheta_2(1 / x) = \sqrt{x}\,\vartheta_4(x)$, uniform exponential decay estimates at $+\infty$
and $0^+$, and Whittaker--Watson's parity splitting identities
$\vartheta_3(x) = \vartheta_3(4x) + \vartheta_2(4x)$ and
$\vartheta_4(x) = \vartheta_3(4x) - \vartheta_2(4x)$. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Real.jacobiTheta₂`: the real half-shifted Jacobi theta function
  $\vartheta_2(x) = \sum_{n \in \mathbb{Z}} e^{-\pi (n - 1/2)^2 x}$.

## Main results

* `Real.jacobiTheta₂_def`, `Real.summable_exp_neg_pi_mul_sub_half_sq_int`,
  `Real.hasSum_jacobiTheta₂`, `Real.jacobiTheta₂_nonneg`, `Real.jacobiTheta₂_pos`:
  unfolding, absolute convergence, nonnegativity, and strict positivity on $(0, \infty)$.
* `Real.jacobiTheta₂_eq_evenKernel_half`, `Real.jacobiTheta₄_eq_cosKernel_half`:
  identifications with `HurwitzZeta.evenKernel` and `HurwitzZeta.cosKernel` at parameter $1 / 2$.
* `Real.jacobiTheta₄_inv`, `Real.jacobiTheta₂_inv`:
  modular inversion laws under $x \mapsto 1 / x$.
* `Real.exists_jacobiTheta₂_le_mul_exp`, `Real.exists_jacobiTheta₄_sub_one_le_mul_exp`,
  `Real.exists_jacobiTheta₂_sub_inv_sqrt_le_mul_exp_inv`,
  `Real.exists_jacobiTheta₄_le_mul_exp_inv`:
  uniform exponential decay estimates at $+\infty$ and $0^+$.
* `Real.jacobiTheta₃_sub_jacobiTheta₄`, `Real.jacobiTheta₃_eq_jacobiTheta₃_add_jacobiTheta₂`,
  `Real.jacobiTheta₄_eq_jacobiTheta₃_sub_jacobiTheta₂`:
  Whittaker--Watson parity splitting identities.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, Cambridge University Press,
  1996, `doi:10.1017/9781009004091`.
* D. B. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983,
  `doi:10.1007/978-1-4899-2843-6`.
* D. A. Cox, *The Arithmetic-Geometric Mean of Gauss*, in *Pi: A Source Book*, Springer, 1997,
  `doi:10.1007/978-1-4757-2736-4_55`.

## Tags

Jacobi theta function, modular duality, Hurwitz zeta kernel, parity splitting, Whittaker-Watson
-/

public section

noncomputable section

open Set

namespace Real

/-! ### Definition, Summability, Positivity, and Bridges -/

/-- The real Jacobi theta function
$\vartheta_2(x) = \sum_{n \in \mathbb{Z}} e^{-\pi (n - 1/2)^2 x}$. -/
def jacobiTheta₂ (x : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 * x)

/-- Definitional unfolding of `Real.jacobiTheta₂`. -/
lemma jacobiTheta₂_def (x : ℝ) :
    jacobiTheta₂ x = ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 * x) := by
  rw [jacobiTheta₂]

private lemma jacobiTheta₂_term_eq_shift (x : ℝ) (n : ℤ) :
    Real.exp (-Real.pi * (((n + 1 : ℤ) : ℝ) - 1 / 2) ^ 2 * x) =
      Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x) := by
  congr 1
  push_cast
  ring

/-- For every $x > 0$, the half-shifted Gaussian lattice series
$\sum_{n \in \mathbb{Z}} e^{-\pi (n - 1/2)^2 x}$ is summable. -/
theorem summable_exp_neg_pi_mul_sub_half_sq_int {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 * x) := by
  have h := (HurwitzZeta.hasSum_int_evenKernel (1 / 2 : ℝ) hx).summable
  rw [← (Equiv.addRight (1 : ℤ)).summable_iff]
  refine h.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, Equiv.coe_addRight]
  exact (jacobiTheta₂_term_eq_shift x n).symm

/-- `HasSum` witness for `Real.jacobiTheta₂` at $x > 0$. -/
theorem hasSum_jacobiTheta₂ {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 * x)) (jacobiTheta₂ x) := by
  rw [jacobiTheta₂_def]
  exact (summable_exp_neg_pi_mul_sub_half_sq_int hx).hasSum

/-- Nonnegativity of `Real.jacobiTheta₂` for all real arguments. -/
theorem jacobiTheta₂_nonneg (x : ℝ) : 0 ≤ jacobiTheta₂ x := by
  rw [jacobiTheta₂_def]
  exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Strict positivity $\vartheta_2(x) > 0$ for every $x > 0$. -/
theorem jacobiTheta₂_pos {x : ℝ} (hx : 0 < x) : 0 < jacobiTheta₂ x := by
  rw [jacobiTheta₂_def]
  exact (summable_exp_neg_pi_mul_sub_half_sq_int hx).tsum_pos
    (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- Bridge from `Real.jacobiTheta₂` to `HurwitzZeta.evenKernel (1 / 2)` on $(0, \infty)$. -/
theorem jacobiTheta₂_eq_evenKernel_half {x : ℝ} (hx : 0 < x) :
    jacobiTheta₂ x = HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x := by
  have h1 := HurwitzZeta.hasSum_int_evenKernel (1 / 2 : ℝ) hx
  have h2 : HasSum (fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x))
      (jacobiTheta₂ x) := by
    refine ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hasSum_jacobiTheta₂ hx)).congr_fun
      fun n ↦ ?_
    dsimp only [Function.comp_apply, Equiv.coe_addRight]
    exact (jacobiTheta₂_term_eq_shift x n).symm
  exact h2.unique h1

/-- Bridge from `Real.jacobiTheta₄` to `HurwitzZeta.cosKernel (1 / 2)` on $(0, \infty)$. -/
theorem jacobiTheta₄_eq_cosKernel_half {x : ℝ} (hx : 0 < x) :
    jacobiTheta₄ x = HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) x := by
  have h1 := HurwitzZeta.hasSum_int_cosKernel (1 / 2 : ℝ) hx
  have h2 : HasSum (fun n : ℤ ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ)) *
        ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) : ℝ) : ℂ)) (jacobiTheta₄ x : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr (hasSum_jacobiTheta₄ hx)).congr_fun fun n ↦ ?_
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ)) =
          (-1 : ℂ) ^ n := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) =
          (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hexp]
    push_cast
    rfl
  exact Complex.ofReal_injective (h2.unique h1)

/-! ### Modular Duality Laws -/

/-- Modular duality on $(0, \infty)$:
$\vartheta_4(1 / x) = \sqrt{x}\,\vartheta_2(x)$. -/
theorem jacobiTheta₄_inv {x : ℝ} (hx : 0 < x) :
    jacobiTheta₄ (1 / x) = Real.sqrt x * jacobiTheta₂ x := by
  have hfe := HurwitzZeta.evenKernel_functional_equation ((1 / 2 : ℝ) : UnitAddCircle) x
  rw [← jacobiTheta₂_eq_evenKernel_half hx, ← jacobiTheta₄_eq_cosKernel_half (one_div_pos.mpr hx),
    ← Real.sqrt_eq_rpow] at hfe
  have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [hfe]
  field_simp [hsqrt]

/-- Modular duality on $(0, \infty)$:
$\vartheta_2(1 / x) = \sqrt{x}\,\vartheta_4(x)$. -/
theorem jacobiTheta₂_inv {x : ℝ} (hx : 0 < x) :
    jacobiTheta₂ (1 / x) = Real.sqrt x * jacobiTheta₄ x := by
  have h := jacobiTheta₄_inv (one_div_pos.mpr hx)
  rw [one_div_one_div, Real.sqrt_div zero_le_one, Real.sqrt_one] at h
  have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hsqrt] at h ⊢
  linarith

/-! ### Exponential Decay at $+\infty$ and $0^+$ -/

/-- Uniform exponential decay of `Real.jacobiTheta₂` on $[c, \infty)$ for any $c > 0$. -/
theorem exists_jacobiTheta₂_le_mul_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c, jacobiTheta₂ x ≤ C * Real.exp (-Real.pi * x / 4) := by
  refine ⟨Real.exp (Real.pi * c / 4) * jacobiTheta₂ c,
    mul_pos (Real.exp_pos _) (jacobiTheta₂_pos hc), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hc.trans_le hx
  rw [jacobiTheta₂_def, jacobiTheta₂_def, ← tsum_mul_left, ← tsum_mul_right]
  refine (summable_exp_neg_pi_mul_sub_half_sq_int hx0).tsum_le_tsum (fun n ↦ ?_)
    (((summable_exp_neg_pi_mul_sub_half_sq_int hc).mul_left _).mul_right _)
  have hq : (1 / 4 : ℝ) ≤ ((n : ℝ) - 1 / 2) ^ 2 := by
    have h2 : (1 : ℤ) ≤ (2 * n - 1) ^ 2 := by
      rcases le_or_gt n 0 with hn | hn <;> nlinarith
    have h2R : (1 : ℝ) ≤ ((2 * n - 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h2
    have heq : ((n : ℝ) - 1 / 2) ^ 2 = (((2 * n - 1 : ℤ) : ℝ) ^ 2) / 4 := by
      push_cast
      ring
    linarith
  rw [← Real.exp_add, ← Real.exp_add]
  gcongr
  have hdiff : 0 ≤ Real.pi * (((n : ℝ) - 1 / 2) ^ 2 - 1 / 4) * (x - c) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hq)) (sub_nonneg.mpr hx)
  linarith

private lemma norm_ite_neg_one_zpow_mul_exp (x : ℝ) (n : ℤ) :
    ‖if n = 0 then (0 : ℝ) else (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)‖ =
      if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := by
  split_ifs
  · simp
  · rw [norm_mul, norm_zpow, Real.norm_eq_abs, abs_neg, abs_one, one_zpow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma abs_jacobiTheta₄_sub_one_le_two_mul_riemannPsi {x : ℝ} (hx : 0 < x) :
    |jacobiTheta₄ x - 1| ≤ 2 * riemannPsi x := by
  have hsum4 := hasSum_jacobiTheta₄ hx
  have hsum3 := hasSum_jacobiTheta₃ hx
  have heq : jacobiTheta₄ x - 1 =
      ∑' n : ℤ, (if n = 0 then (0 : ℝ) else (-1 : ℝ) ^ n *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)) := by
    have hs := hsum4.summable.tsum_eq_add_tsum_ite 0
    rw [hsum4.tsum_eq] at hs
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, Real.exp_zero, mul_one, zpow_zero] at hs
    linarith
  have hite : Summable fun n : ℤ ↦
      ‖if n = 0 then (0 : ℝ) else (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)‖ := by
    refine (summable_exp_neg_pi_mul_sq_int hx).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_ite_neg_one_zpow_mul_exp]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have h3 :
      (∑' n : ℤ, (if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (n : ℝ) ^ 2 * x))) =
        jacobiTheta₃ x - 1 := by
    have hs := hsum3.summable.tsum_eq_add_tsum_ite 0
    rw [hsum3.tsum_eq] at hs
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, Real.exp_zero] at hs
    linarith
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∑' n : ℤ, (if n = 0 then (0 : ℝ) else (-1 : ℝ) ^ n *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * x))‖
      ≤ ∑' n : ℤ, (if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)) :=
        (norm_tsum_le_tsum_norm hite).trans_eq
          (tsum_congr fun n ↦ norm_ite_neg_one_zpow_mul_exp x n)
    _ = jacobiTheta₃ x - 1 := h3
    _ = 2 * riemannPsi x := by linarith [jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx]

/-- Uniform exponential decay of $|\vartheta_4(x) - 1|$ on $[c, \infty)$ for any $c > 0$. -/
theorem exists_jacobiTheta₄_sub_one_le_mul_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c, |jacobiTheta₄ x - 1| ≤ C * Real.exp (-Real.pi * x) := by
  obtain ⟨C, hC, hbound⟩ := exists_riemannPsi_le_mul_exp hc
  refine ⟨2 * C, by positivity, fun x hx ↦ ?_⟩
  calc
    |jacobiTheta₄ x - 1| ≤ 2 * riemannPsi x :=
      abs_jacobiTheta₄_sub_one_le_two_mul_riemannPsi (hc.trans_le hx)
    _ ≤ 2 * (C * Real.exp (-Real.pi * x)) := mul_le_mul_of_nonneg_left (hbound x hx) (by norm_num)
    _ = 2 * C * Real.exp (-Real.pi * x) := by ring

/-- Uniform exponential decay of $|\vartheta_2(x) - 1 / \sqrt{x}|$ on $(0, c]$ ($c > 0$). -/
theorem exists_jacobiTheta₂_sub_inv_sqrt_le_mul_exp_inv {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ∈ Ioc 0 c,
      |jacobiTheta₂ x - 1 / Real.sqrt x| ≤ C / Real.sqrt x * Real.exp (-Real.pi / x) := by
  obtain ⟨C, hC, hbound⟩ := exists_jacobiTheta₄_sub_one_le_mul_exp (one_div_pos.mpr hc)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hident : jacobiTheta₂ x - 1 / Real.sqrt x = (jacobiTheta₄ (1 / x) - 1) / Real.sqrt x := by
    have hinv := jacobiTheta₄_inv hx.1
    field_simp [hsqrt.ne'] at hinv ⊢
    linarith
  have hge : 1 / c ≤ 1 / x := one_div_le_one_div_of_le hx.1 hx.2
  rw [hident, abs_div, abs_of_pos hsqrt]
  calc
    |jacobiTheta₄ (1 / x) - 1| / Real.sqrt x
      ≤ (C * Real.exp (-Real.pi * (1 / x))) / Real.sqrt x :=
        div_le_div_of_nonneg_right (hbound (1 / x) hge) hsqrt.le
    _ = C / Real.sqrt x * Real.exp (-Real.pi / x) := by
        rw [mul_one_div, mul_div_right_comm]

/-- Uniform exponential decay of $\vartheta_4(x)$ as $x \to 0^+$ on $(0, c]$ ($c > 0$). -/
theorem exists_jacobiTheta₄_le_mul_exp_inv {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ∈ Ioc 0 c,
      jacobiTheta₄ x ≤ C / Real.sqrt x * Real.exp (-Real.pi / (4 * x)) := by
  obtain ⟨C, hC, hbound⟩ := exists_jacobiTheta₂_le_mul_exp (one_div_pos.mpr hc)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hident : jacobiTheta₄ x = jacobiTheta₂ (1 / x) / Real.sqrt x := by
    have hinv := jacobiTheta₂_inv hx.1
    field_simp [hsqrt.ne'] at hinv ⊢
    linarith
  have hge : 1 / c ≤ 1 / x := one_div_le_one_div_of_le hx.1 hx.2
  rw [hident]
  calc
    jacobiTheta₂ (1 / x) / Real.sqrt x
      ≤ (C * Real.exp (-Real.pi * (1 / x) / 4)) / Real.sqrt x :=
        div_le_div_of_nonneg_right (hbound (1 / x) hge) hsqrt.le
    _ = C / Real.sqrt x * Real.exp (-Real.pi / (4 * x)) := by
        have harg : -Real.pi * (1 / x) / 4 = -Real.pi / (4 * x) := by ring
        rw [harg, mul_div_right_comm]

/-! ### Whittaker--Watson Parity Splitting Identities -/

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [zpow_mul]
  norm_num

private lemma neg_one_zpow_two_mul_add_one (k : ℤ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), neg_one_zpow_two_mul]
  norm_num

/-- Parity splitting identity: for every $x > 0$,
$\vartheta_3(x) - \vartheta_4(x) = 2\,\vartheta_2(4x)$. -/
theorem jacobiTheta₃_sub_jacobiTheta₄ {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x - jacobiTheta₄ x = 2 * jacobiTheta₂ (4 * x) := by
  have h3 := summable_exp_neg_pi_mul_sq_int hx
  have h4 := summable_neg_one_zpow_mul_exp_neg_pi_mul_sq_int hx
  rw [jacobiTheta₃_def, jacobiTheta₄_def, ← h3.tsum_sub h4,
    TauCeti.tsum_int_eq_sum_fin_tsum (h3.sub h4) 2, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  have heven :
      (∑' q : ℤ,
        (Real.exp (-Real.pi * ((q * 2 : ℤ) : ℝ) ^ 2 * x) -
          (-1 : ℝ) ^ (q * 2) * Real.exp (-Real.pi * ((q * 2 : ℤ) : ℝ) ^ 2 * x))) = 0 := by
    rw [← tsum_zero]
    refine tsum_congr fun q ↦ ?_
    rw [mul_comm q 2, neg_one_zpow_two_mul]
    ring
  have hodd :
      (∑' q : ℤ,
        (Real.exp (-Real.pi * ((q * 2 + 1 : ℤ) : ℝ) ^ 2 * x) -
          (-1 : ℝ) ^ (q * 2 + 1) * Real.exp (-Real.pi * ((q * 2 + 1 : ℤ) : ℝ) ^ 2 * x))) =
        2 * jacobiTheta₂ (4 * x) := by
    rw [jacobiTheta₂_def, ← (Equiv.addRight (-1 : ℤ)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    dsimp only [Equiv.coe_addRight]
    rw [mul_comm _ 2, neg_one_zpow_two_mul_add_one]
    have harg :
        -Real.pi * ((2 * (q + -1) + 1 : ℤ) : ℝ) ^ 2 * x =
          -Real.pi * ((q : ℝ) - 1 / 2) ^ 2 * (4 * x) := by
      push_cast
      ring
    rw [harg]
    ring
  rw [heven, hodd, zero_add]

/-- Whittaker--Watson duplication identity: for every $x > 0$,
$\vartheta_3(x) = \vartheta_3(4x) + \vartheta_2(4x)$. -/
theorem jacobiTheta₃_eq_jacobiTheta₃_add_jacobiTheta₂ {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x = jacobiTheta₃ (4 * x) + jacobiTheta₂ (4 * x) := by
  linarith [jacobiTheta₃_add_jacobiTheta₄ hx, jacobiTheta₃_sub_jacobiTheta₄ hx]

/-- Whittaker--Watson duplication identity: for every $x > 0$,
$\vartheta_4(x) = \vartheta_3(4x) - \vartheta_2(4x)$. -/
theorem jacobiTheta₄_eq_jacobiTheta₃_sub_jacobiTheta₂ {x : ℝ} (hx : 0 < x) :
    jacobiTheta₄ x = jacobiTheta₃ (4 * x) - jacobiTheta₂ (4 * x) := by
  linarith [jacobiTheta₃_add_jacobiTheta₄ hx, jacobiTheta₃_sub_jacobiTheta₄ hx]

end Real

end
