module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macdonald's Spherical Function Formula, Harish-Chandra $\Xi_q$ Bounds, and Unitary Extensions

This module develops I. G. Macdonald's explicit formula (1971) and W. Casselman's algebraic theory
(1980) for normalized unramified $K$-spherical matrix coefficients
$\Phi_\beta(g) = \langle \pi_\beta(g) v_0, v_0 \rangle$ ($\Phi_\beta(1) = 1$) on split general
linear groups $\mathrm{GL}_m(F)$ and unramified quasi-split odd unitary groups $\mathrm{U}_3(E/F)$,
providing the local spherical matrix-coefficient inputs for tempered Bessel integrals and unramified
Gan--Gross--Prasad $L$-ratios (R. N. Harris 2014; Y. Liu 2016).

## Main declarations

* **Rank-1 Harish-Chandra $c$-function and Poincaré identity**:
  `harishChandraC2`, `harishChandraC2_eq_sub_div`, `harishChandraC2_mul_left`,
  `harishChandraC2_inv`, `harishChandraC2_add_swap`, `harishChandraC2_self`,
  `harishChandraC2_trivial_dom`, `harishChandraC2_trivial_antidom`.
* **Complete homogeneous Schur polynomials and singularity-free $\mathrm{GL}_2$ formula**:
  `completeHomog2`, `completeHomog2_zero`, `completeHomog2_one`, `completeHomog2_two`,
  `completeHomog2_comm`, `completeHomog2_mul`, `completeHomog2_self`, `completeHomog2_inv`,
  `completeHomog2_succ_left`, `completeHomog2_succ_right`, `completeHomog2_add_two`,
  `add_mul_completeHomog2_succ`, `sub_mul_completeHomog2`, `completeHomog2_eq_sub_div`,
  `norm_completeHomog2_le`, `macdonaldGL2Poly`, `macdonaldGL2Poly_zero`, `macdonaldGL2Poly_one`,
  `macdonaldGL2Poly_add_two`, `macdonaldGL2Poly_comm`, `macdonaldGL2Poly_mul_params`,
  `macdonaldGL2Poly_inv_params`, `sub_mul_macdonaldGL2Poly`, `macdonaldGL2Poly_eq_cFunction_sum`,
  `macdonaldGL2`, `macdonaldGL2_zero`, `macdonaldGL2_one`, `macdonaldGL2_add_two`,
  `macdonaldGL2_comm`, `macdonaldGL2_mul_params`, `macdonaldGL2_inv_params`,
  `macdonaldGL2_eq_cFunction_sum`, `continuous_macdonaldGL2_right`,
  `tendsto_cFunction_sum_macdonaldGL2_wall`.
* **Full diagonal GGP torus extension, Harish-Chandra $\Xi_q$, and sharp tempered bounds**:
  `macdonaldGL2Diag`, `macdonaldGL2Diag_natCast`, `macdonaldGL2Diag_zero`,
  `macdonaldGL2Diag_neg_natCast`, `macdonaldGL2Diag_comm`, `macdonaldGL2Diag_neg_eq_inv`,
  `macdonaldGL2Diag_neg_eq_conj`, `macdonaldGL2Poly_self`, `macdonaldGL2_self`,
  `harishChandraXiGL2`, `harishChandraXiGL2_zero`, `harishChandraXiGL2_pos`,
  `harishChandraXiGL2_eq_rpow`, `macdonaldGL2_one_one_eq_xi`,
  `macdonaldGL2Poly_eq_endpoints_add_ico`, `norm_macdonaldGL2Poly_le_self_one`,
  `norm_macdonaldGL2_le_one_one`, `norm_macdonaldGL2_le_one_one_re`,
  `norm_macdonaldGL2_le_xi`, `norm_macdonaldGL2Diag_le_xi`.
* **General-rank $\mathrm{GL}_m(F)$ Weyl summation and unramified $\mathrm{U}_3(E/F)$**:
  `weylTwoRhoPairing`, `weylTwoRhoPairing_two_dom`, `poincareGL`, `poincareGL_zero`,
  `poincareGL_one`, `poincareGL_two`, `poincareGL_three`, `harishChandraCM`,
  `harishChandraCM_two`, `harishChandraCM_three`, `macdonaldGeneralM`,
  `macdonaldGeneralM_comp_perm`, `macdonaldGeneralM_two_eq_macdonaldGL2`,
  `harishChandraCM_sum_perm_three`, `macdonaldGeneralM_three_zero`, `u3CartanShellIndex`,
  `u3CartanShellIndex_zero`, `u3CartanShellIndex_succ`, `harishChandraCU3`,
  `harishChandraCU3_eq_mul_div`, `harishChandraCU3_inv_eq_div`, `harishChandraCU3_add_inv`,
  `macdonaldU3Poly`, `macdonaldU3Poly_zero`, `macdonaldU3Poly_one`, `macdonaldU3Poly_add_two`,
  `macdonaldU3Poly_inv`, `sub_inv_mul_macdonaldU3Poly`, `macdonaldU3`, `macdonaldU3_zero`,
  `macdonaldU3_inv`, `macdonaldU3_eq_cFunction_sum`, `norm_macdonaldU3_le_one`,
  `macdonaldU3_untempered_trivial_eq_one`.
* **Cartan shell volumes, spherical Hecke recurrence, untempered counterexamples, and $L$-ratios**:
  `gl2CartanShellIndex`, `gl2CartanShellIndex_zero`, `gl2CartanShellIndex_succ`,
  `gl2CartanShellIndex_of_pos`, `gl2CartanShellIndex_two`, `sum_gl2CartanShellIndex`,
  `macdonaldGL2_hecke_step`,
  `macdonaldGL2_hecke_recurrence`, `macdonaldGL2_hecke_recurrence_real`,
  `macdonaldGL2_inv_self_eq_one`, `macdonaldGL2_untempered_trivial_eq_one`,
  `harishChandraXiGL2_lt_one`, `summable_harishChandraXiGL2`,
  `tendsto_harishChandraXiGL2_atTop_zero`, `summable_norm_macdonaldGL2Diag_of_tempered`,
  `not_summable_norm_macdonaldGL2_untempered_trivial`, `hasSum_completeHomog2`,
  `hasSum_macdonaldGL2_mul_pow`.

## Source correspondence

* Companion TeX `MacdonaldSphericalFormula.tex` (`\label{sec:ubr-macdonald-spherical-formula}`):
  `\label{def:ubr-hc-c2}`, `\label{prop:ubr-hc-c2-identities}`,
  `\label{def:ubr-complete-homog-macdonald-gl2}`, `\label{prop:ubr-complete-homog-properties}`,
  `\label{thm:ubr-macdonald-gl2-c-function}`, `\label{def:ubr-torus-diag-xi}`,
  `\label{prop:ubr-torus-diag-symmetries}`, `\label{thm:ubr-xi-bridge-tempered-bound}`,
  `\label{def:ubr-macdonald-general-m}`, `\label{thm:ubr-macdonald-general-m-properties}`,
  `\label{def:ubr-macdonald-u3}`, `\label{thm:ubr-macdonald-u3-theorems}`,
  `\label{def:ubr-cartan-shell-index}`, `\label{prop:ubr-cartan-shell-witnesses}`,
  `\label{thm:ubr-hecke-recurrence-and-untempered}`,
  `\label{thm:ubr-bessel-summability-and-l-ratio}`.
-/

@[expose] public section

namespace ClassicalGroups.UnramifiedBesselRatio.MacdonaldSphericalFormula

open Filter

/-! ### 1. Harish-Chandra $c$-Function and Poincaré Identity on $\mathrm{GL}_2$ -/

/-- The Harish-Chandra $c$-coefficient $(1 - q^{-1} b_1 / b_0) / (1 - b_1 / b_0)$ on
$\mathrm{GL}_2(F)$ at Satake parameters $(b_0, b_1)$. -/
noncomputable def harishChandraC2 (qInv b₀ b₁ : ℂ) : ℂ :=
  (1 - qInv * b₁ / b₀) / (1 - b₁ / b₀)

/-- Clearing $b_0^{-1}$ gives $(b_0 - q^{-1} b_1) / (b_0 - b_1)$ whenever $b_0 \ne 0$. -/
theorem harishChandraC2_eq_sub_div (qInv : ℂ) {b₀ : ℂ} (hb₀ : b₀ ≠ 0) (b₁ : ℂ) :
    harishChandraC2 qInv b₀ b₁ = (b₀ - qInv * b₁) / (b₀ - b₁) := by
  unfold harishChandraC2
  have h_num : 1 - qInv * b₁ / b₀ = (b₀ - qInv * b₁) / b₀ := by field_simp [hb₀]
  have h_den : 1 - b₁ / b₀ = (b₀ - b₁) / b₀ := by field_simp [hb₀]
  rw [h_num, h_den, div_div_div_cancel_right₀ hb₀]

/-- Invariance of `harishChandraC2` under simultaneous nonzero scalar twists. -/
theorem harishChandraC2_mul_left (qInv : ℂ) {t : ℂ} (ht : t ≠ 0) (b₀ b₁ : ℂ) :
    harishChandraC2 qInv (t * b₀) (t * b₁) = harishChandraC2 qInv b₀ b₁ := by
  unfold harishChandraC2
  have h_r1 : t * b₁ / (t * b₀) = b₁ / b₀ := mul_div_mul_left b₁ b₀ ht
  have h_r2 : qInv * (t * b₁) / (t * b₀) = qInv * b₁ / b₀ := by
    rw [show qInv * (t * b₁) = t * (qInv * b₁) by ring]
    exact mul_div_mul_left (qInv * b₁) b₀ ht
  rw [h_r1, h_r2]

/-- Contragredient inversion swaps the Satake arguments of `harishChandraC2`. -/
theorem harishChandraC2_inv (qInv : ℂ) {b₀ b₁ : ℂ} (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) :
    harishChandraC2 qInv b₀⁻¹ b₁⁻¹ = harishChandraC2 qInv b₁ b₀ := by
  unfold harishChandraC2
  have h_r1 : b₁⁻¹ / b₀⁻¹ = b₀ / b₁ := by field_simp [hb₀, hb₁]
  have h_r2 : qInv * b₁⁻¹ / b₀⁻¹ = qInv * b₀ / b₁ := by field_simp [hb₀, hb₁]
  rw [h_r1, h_r2]

/-- **Macdonald's Fundamental Poincaré Identity for $\mathrm{GL}_2$**: for $b_0, b_1 \ne 0$ with
$b_0 \ne b_1$, $c(q^{-1}; b_0, b_1) + c(q^{-1}; b_1, b_0) = 1 + q^{-1}$. -/
theorem harishChandraC2_add_swap (qInv : ℂ) {b₀ b₁ : ℂ}
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hne : b₀ ≠ b₁) :
    harishChandraC2 qInv b₀ b₁ + harishChandraC2 qInv b₁ b₀ = 1 + qInv := by
  rw [harishChandraC2_eq_sub_div qInv hb₀ b₁, harishChandraC2_eq_sub_div qInv hb₁ b₀]
  have h01 : b₀ - b₁ ≠ 0 := sub_ne_zero.mpr hne
  have h10 : b₁ - b₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [h01, h10]
  ring

/-- On the singular Weyl wall $b_0 = b_1 = b \ne 0$, the formal ratio `harishChandraC2` vanishes. -/
theorem harishChandraC2_self (qInv : ℂ) {b : ℂ} (hb : b ≠ 0) : harishChandraC2 qInv b b = 0 := by
  unfold harishChandraC2
  rw [div_self hb, sub_self, div_zero]

/-- Casselman vanishing of the anti-dominant $c$-coefficient at $(q^{-1/2}, q^{1/2})$. -/
theorem harishChandraC2_trivial_antidom {qHalfInv : ℂ} (hq0 : qHalfInv ≠ 0) :
    harishChandraC2 (qHalfInv ^ 2) qHalfInv qHalfInv⁻¹ = 0 := by
  unfold harishChandraC2
  have h_num : 1 - qHalfInv ^ 2 * qHalfInv⁻¹ / qHalfInv = 0 := by
    field_simp [hq0]
    ring
  rw [h_num, zero_div]

/-- At the dominant trivial-representation parameter $(q^{1/2}, q^{-1/2})$,
$c(q^{-1}; q^{1/2}, q^{-1/2}) = 1 + q^{-1}$. -/
theorem harishChandraC2_trivial_dom {qHalfInv : ℂ}
    (hq0 : qHalfInv ≠ 0) (hq1 : 1 - qHalfInv ^ 2 ≠ 0) :
    harishChandraC2 (qHalfInv ^ 2) qHalfInv⁻¹ qHalfInv = 1 + qHalfInv ^ 2 := by
  have h_ne : qHalfInv⁻¹ ≠ qHalfInv := fun h_eq => hq1 (by
    have h_id : 1 - qHalfInv ^ 2 = qHalfInv * (qHalfInv⁻¹ - qHalfInv) := by field_simp [hq0]
    rw [h_id, h_eq, sub_self, mul_zero])
  have h_sum := harishChandraC2_add_swap (qHalfInv ^ 2) (inv_ne_zero hq0) hq0 h_ne
  rw [harishChandraC2_trivial_antidom hq0, add_zero] at h_sum
  exact h_sum

/-! ### 2. Complete Homogeneous Schur Polynomials and Singularity-Free $\mathrm{GL}_2$ Formula -/

/-- Complete homogeneous symmetric polynomial $h_n(b_0, b_1) = s_{(n, 0)}(b_0, b_1)$. -/
def completeHomog2 (b₀ b₁ : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), b₀ ^ j * b₁ ^ (n - j)

/-- Normalization $h_0(b_0, b_1) = 1$. -/
@[simp] theorem completeHomog2_zero (b₀ b₁ : ℂ) : completeHomog2 b₀ b₁ 0 = 1 := by
  simp [completeHomog2]

/-- Degree-$1$ evaluation $h_1(b_0, b_1) = b_0 + b_1$. -/
theorem completeHomog2_one (b₀ b₁ : ℂ) : completeHomog2 b₀ b₁ 1 = b₀ + b₁ := by
  unfold completeHomog2
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Degree-$2$ evaluation $h_2(b_0, b_1) = b_0^2 + b_0 b_1 + b_1^2$. -/
theorem completeHomog2_two (b₀ b₁ : ℂ) : completeHomog2 b₀ b₁ 2 = b₀ ^ 2 + b₀ * b₁ + b₁ ^ 2 := by
  unfold completeHomog2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Weyl $S_2$-symmetry $h_n(b_0, b_1) = h_n(b_1, b_0)$. -/
theorem completeHomog2_comm (b₀ b₁ : ℂ) (n : ℕ) :
    completeHomog2 b₀ b₁ n = completeHomog2 b₁ b₀ n := by
  unfold completeHomog2
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h_sub : n + 1 - 1 - j = n - j := by omega
  rw [h_sub, Nat.sub_sub_self hj_le, mul_comm]

/-- Degree-$n$ scaling homogeneity $h_n(t b_0, t b_1) = t^n h_n(b_0, b_1)$. -/
theorem completeHomog2_mul (t b₀ b₁ : ℂ) (n : ℕ) :
    completeHomog2 (t * b₀) (t * b₁) n = t ^ n * completeHomog2 b₀ b₁ n := by
  unfold completeHomog2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_pow, mul_pow, show t ^ j * b₀ ^ j * (t ^ (n - j) * b₁ ^ (n - j)) =
    (t ^ j * t ^ (n - j)) * (b₀ ^ j * b₁ ^ (n - j)) by ring, ← pow_add, Nat.add_sub_of_le hj_le]

/-- Diagonal specialization $h_n(b, b) = (n + 1) b^n$. -/
theorem completeHomog2_self (b : ℂ) (n : ℕ) : completeHomog2 b b n = (n + 1 : ℂ) * b ^ n := by
  unfold completeHomog2
  have h_term : ∀ j ∈ Finset.range (n + 1), b ^ j * b ^ (n - j) = b ^ n := fun j hj => by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [Finset.sum_congr rfl h_term, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Contragredient duality $h_n(b_0^{-1}, b_1^{-1}) = (b_0 b_1)^{-n} h_n(b_0, b_1)$. -/
theorem completeHomog2_inv {b₀ b₁ : ℂ} (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (n : ℕ) :
    completeHomog2 b₀⁻¹ b₁⁻¹ n = ((b₀ * b₁)⁻¹) ^ n * completeHomog2 b₀ b₁ n := by
  have h0 : b₀⁻¹ = (b₀ * b₁)⁻¹ * b₁ := by field_simp [hb₀, hb₁]
  have h1 : b₁⁻¹ = (b₀ * b₁)⁻¹ * b₀ := by field_simp [hb₀, hb₁]
  rw [h0, h1, completeHomog2_mul, completeHomog2_comm b₁ b₀ n]

/-- Left-peeling recurrence $h_{n+1}(b_0, b_1) = b_0 h_n(b_0, b_1) + b_1^{n+1}$. -/
theorem completeHomog2_succ_left (b₀ b₁ : ℂ) (n : ℕ) :
    completeHomog2 b₀ b₁ (n + 1) = b₀ * completeHomog2 b₀ b₁ n + b₁ ^ (n + 1) := by
  unfold completeHomog2
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Right-peeling recurrence $h_{n+1}(b_0, b_1) = h_n(b_0, b_1) b_1 + b_0^{n+1}$. -/
theorem completeHomog2_succ_right (b₀ b₁ : ℂ) (n : ℕ) :
    completeHomog2 b₀ b₁ (n + 1) = completeHomog2 b₀ b₁ n * b₁ + b₀ ^ (n + 1) := by
  rw [completeHomog2_comm b₀ b₁ (n + 1), completeHomog2_succ_left b₁ b₀ n,
    completeHomog2_comm b₁ b₀ n]
  ring

/-- Two-step decomposition $h_{n+2}(b_0, b_1) = b_0^{n+2} + b_1^{n+2} + b_0 b_1 h_n(b_0, b_1)$. -/
theorem completeHomog2_add_two (b₀ b₁ : ℂ) (n : ℕ) : completeHomog2 b₀ b₁ (n + 2) =
      b₀ ^ (n + 2) + b₁ ^ (n + 2) + b₀ * b₁ * completeHomog2 b₀ b₁ n := by
  rw [completeHomog2_succ_left b₀ b₁ (n + 1), completeHomog2_succ_right b₀ b₁ n]
  ring

/-- Three-term Pieri recurrence $(b_0 + b_1) h_{n+1} = h_{n+2} + b_0 b_1 h_n$. -/
theorem add_mul_completeHomog2_succ (b₀ b₁ : ℂ) (n : ℕ) :
    (b₀ + b₁) * completeHomog2 b₀ b₁ (n + 1) =
      completeHomog2 b₀ b₁ (n + 2) + b₀ * b₁ * completeHomog2 b₀ b₁ n := by
  linear_combination -(completeHomog2_succ_left b₀ b₁ (n + 1)) +
    b₁ * (completeHomog2_succ_left b₀ b₁ n)

/-- **Vandermonde Bialternant Identity**: $(b_0 - b_1) h_n(b_0, b_1) = b_0^{n+1} - b_1^{n+1}$. -/
theorem sub_mul_completeHomog2 (b₀ b₁ : ℂ) (n : ℕ) :
    (b₀ - b₁) * completeHomog2 b₀ b₁ n = b₀ ^ (n + 1) - b₁ ^ (n + 1) := by
  induction n with
  | zero =>
    rw [completeHomog2_zero]
    ring
  | succ m ih =>
    rw [completeHomog2_succ_left]
    linear_combination b₀ * ih

/-- Rational Weyl character form $h_n(b_0, b_1) = (b_0^{n+1} - b_1^{n+1}) / (b_0 - b_1)$. -/
theorem completeHomog2_eq_sub_div {b₀ b₁ : ℂ} (hne : b₀ ≠ b₁) (n : ℕ) :
    completeHomog2 b₀ b₁ n = (b₀ ^ (n + 1) - b₁ ^ (n + 1)) / (b₀ - b₁) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact sub_mul_completeHomog2 b₀ b₁ n

/-- Triangle-inequality bound $\Vert h_n(b_0, b_1) \Vert \le n + 1$ on $\Vert b_i \Vert \le 1$. -/
theorem norm_completeHomog2_le {b₀ b₁ : ℂ} (hb₀ : ‖b₀‖ ≤ 1) (hb₁ : ‖b₁‖ ≤ 1) (n : ℕ) :
    ‖completeHomog2 b₀ b₁ n‖ ≤ (n + 1 : ℝ) := by
  unfold completeHomog2
  refine le_trans (norm_sum_le _ _) ?_
  have h_le : (∑ j ∈ Finset.range (n + 1), ‖b₀ ^ j * b₁ ^ (n - j)‖) ≤
      ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_pow, norm_pow]
    nlinarith [pow_le_one₀ (norm_nonneg b₀) hb₀ (n := j),
      pow_le_one₀ (norm_nonneg b₁) hb₁ (n := n - j),
      pow_nonneg (norm_nonneg b₀) j, pow_nonneg (norm_nonneg b₁) (n - j)]
  refine le_trans h_le ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith

/-- Singularity-free polynomial core $P_k(q^{-1}; b_0, b_1)$ of Macdonald's formula. -/
def macdonaldGL2Poly (qInv b₀ b₁ : ℂ) : ℕ → ℂ
  | 0 => 1 + qInv
  | 1 => completeHomog2 b₀ b₁ 1
  | k + 2 => completeHomog2 b₀ b₁ (k + 2) - qInv * (b₀ * b₁) * completeHomog2 b₀ b₁ k

/-- Value of `macdonaldGL2Poly` at $k = 0$. -/
@[simp] theorem macdonaldGL2Poly_zero (qInv b₀ b₁ : ℂ) :
    macdonaldGL2Poly qInv b₀ b₁ 0 = 1 + qInv := rfl

/-- Value of `macdonaldGL2Poly` at $k = 1$. -/
@[simp] theorem macdonaldGL2Poly_one (qInv b₀ b₁ : ℂ) :
    macdonaldGL2Poly qInv b₀ b₁ 1 = b₀ + b₁ := completeHomog2_one b₀ b₁

/-- Value of `macdonaldGL2Poly` at $k + 2$. -/
theorem macdonaldGL2Poly_add_two (qInv b₀ b₁ : ℂ) (k : ℕ) : macdonaldGL2Poly qInv b₀ b₁ (k + 2) =
      completeHomog2 b₀ b₁ (k + 2) - qInv * (b₀ * b₁) * completeHomog2 b₀ b₁ k := rfl

/-- Weyl symmetry of `macdonaldGL2Poly` in $(b_0, b_1)$. -/
theorem macdonaldGL2Poly_comm (qInv b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldGL2Poly qInv b₀ b₁ k = macdonaldGL2Poly qInv b₁ b₀ k := by
  match k with
  | 0 => rfl
  | 1 => rw [macdonaldGL2Poly_one, macdonaldGL2Poly_one, add_comm]
  | m + 2 =>
    rw [macdonaldGL2Poly_add_two, macdonaldGL2Poly_add_two,
      completeHomog2_comm b₀ b₁ (m + 2), completeHomog2_comm b₀ b₁ m, mul_comm b₀ b₁]

/-- Twist homogeneity $P_k(q^{-1}; t b_0, t b_1) = t^k P_k(q^{-1}; b_0, b_1)$. -/
theorem macdonaldGL2Poly_mul_params (qInv t b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldGL2Poly qInv (t * b₀) (t * b₁) k = t ^ k * macdonaldGL2Poly qInv b₀ b₁ k := by
  match k with
  | 0 => simp
  | 1 =>
    rw [macdonaldGL2Poly_one, macdonaldGL2Poly_one]
    ring
  | m + 2 =>
    rw [macdonaldGL2Poly_add_two, macdonaldGL2Poly_add_two,
      completeHomog2_mul t b₀ b₁ (m + 2), completeHomog2_mul t b₀ b₁ m]
    ring

/-- Contragredient inversion of `macdonaldGL2Poly` for $b_0, b_1 \ne 0$. -/
theorem macdonaldGL2Poly_inv_params (qInv : ℂ) {b₀ b₁ : ℂ} (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (k : ℕ) :
    macdonaldGL2Poly qInv b₀⁻¹ b₁⁻¹ k =
      ((b₀ * b₁)⁻¹) ^ k * macdonaldGL2Poly qInv b₀ b₁ k := by
  have h0 : b₀⁻¹ = (b₀ * b₁)⁻¹ * b₁ := by field_simp [hb₀, hb₁]
  have h1 : b₁⁻¹ = (b₀ * b₁)⁻¹ * b₀ := by field_simp [hb₀, hb₁]
  rw [h0, h1, macdonaldGL2Poly_mul_params, macdonaldGL2Poly_comm qInv b₁ b₀ k]

/-- **Universal Bialternant Identity for `macdonaldGL2Poly`** across all $k \in \mathbb{N}$:
$(b_0 - b_1) P_k = b_0^k (b_0 - q^{-1} b_1) - b_1^k (b_1 - q^{-1} b_0)$. -/
theorem sub_mul_macdonaldGL2Poly (qInv b₀ b₁ : ℂ) (k : ℕ) :
    (b₀ - b₁) * macdonaldGL2Poly qInv b₀ b₁ k =
      b₀ ^ k * (b₀ - qInv * b₁) - b₁ ^ k * (b₁ - qInv * b₀) := by
  match k with
  | 0 =>
    rw [macdonaldGL2Poly_zero]
    ring
  | 1 =>
    rw [macdonaldGL2Poly_one]
    ring
  | m + 2 =>
    rw [macdonaldGL2Poly_add_two]
    linear_combination (sub_mul_completeHomog2 b₀ b₁ (m + 2)) -
      qInv * (b₀ * b₁) * (sub_mul_completeHomog2 b₀ b₁ m)

/-- Equivalence of `macdonaldGL2Poly` with the Harish-Chandra $c$-function Weyl sum. -/
theorem macdonaldGL2Poly_eq_cFunction_sum (qInv : ℂ) {b₀ b₁ : ℂ}
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hne : b₀ ≠ b₁) (k : ℕ) :
    macdonaldGL2Poly qInv b₀ b₁ k =
      harishChandraC2 qInv b₀ b₁ * b₀ ^ k + harishChandraC2 qInv b₁ b₀ * b₁ ^ k := by
  rw [harishChandraC2_eq_sub_div qInv hb₀ b₁, harishChandraC2_eq_sub_div qInv hb₁ b₀]
  have h01 : b₀ - b₁ ≠ 0 := sub_ne_zero.mpr hne
  have h10 : b₁ - b₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  apply mul_left_cancel₀ h01
  rw [sub_mul_macdonaldGL2Poly qInv b₀ b₁ k]
  field_simp [h01, h10]
  ring

/-- **Macdonald's Normalized Spherical Function on $\mathrm{GL}_2(F)$** (Schur polynomial form). -/
noncomputable def macdonaldGL2 (qHalfInv b₀ b₁ : ℂ) (k : ℕ) : ℂ :=
  qHalfInv ^ k / (1 + qHalfInv ^ 2) * macdonaldGL2Poly (qHalfInv ^ 2) b₀ b₁ k

/-- Identity normalization $\Phi_{q, (b_0, b_1)}(0) = 1$ whenever $1 + q^{-1} \ne 0$. -/
theorem macdonaldGL2_zero {qHalfInv : ℂ} (hq : 1 + qHalfInv ^ 2 ≠ 0) (b₀ b₁ : ℂ) :
    macdonaldGL2 qHalfInv b₀ b₁ 0 = 1 := by
  unfold macdonaldGL2
  rw [pow_zero, macdonaldGL2Poly_zero]
  exact div_mul_cancel₀ 1 hq

/-- First Cartan shell value $\Phi_{q, (b_0, b_1)}(1) = \frac{q^{-1/2}}{1 + q^{-1}} (b_0 + b_1)$. -/
theorem macdonaldGL2_one (qHalfInv b₀ b₁ : ℂ) :
    macdonaldGL2 qHalfInv b₀ b₁ 1 = qHalfInv / (1 + qHalfInv ^ 2) * (b₀ + b₁) := by
  unfold macdonaldGL2
  rw [pow_one, macdonaldGL2Poly_one]

/-- Higher Cartan shell Schur expansion ($k + 2 \ge 2$) of `macdonaldGL2`. -/
theorem macdonaldGL2_add_two (qHalfInv b₀ b₁ : ℂ) (k : ℕ) : macdonaldGL2 qHalfInv b₀ b₁ (k + 2) =
      qHalfInv ^ (k + 2) / (1 + qHalfInv ^ 2) *
        (completeHomog2 b₀ b₁ (k + 2) - qHalfInv ^ 2 * (b₀ * b₁) * completeHomog2 b₀ b₁ k) := rfl

/-- Weyl $S_2$-invariance $\Phi_{q, (b_0, b_1)}(k) = \Phi_{q, (b_1, b_0)}(k)$. -/
theorem macdonaldGL2_comm (qHalfInv b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldGL2 qHalfInv b₀ b₁ k = macdonaldGL2 qHalfInv b₁ b₀ k := by
  unfold macdonaldGL2
  rw [macdonaldGL2Poly_comm]

/-- Central-twist homogeneity $\Phi_{q, (t b_0, t b_1)}(k) = t^k \Phi_{q, (b_0, b_1)}(k)$. -/
theorem macdonaldGL2_mul_params (qHalfInv t b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldGL2 qHalfInv (t * b₀) (t * b₁) k = t ^ k * macdonaldGL2 qHalfInv b₀ b₁ k := by
  unfold macdonaldGL2
  rw [macdonaldGL2Poly_mul_params]
  ring

/-- Contragredient parameter inversion on `macdonaldGL2` for $b_0, b_1 \ne 0$. -/
theorem macdonaldGL2_inv_params (qHalfInv : ℂ) {b₀ b₁ : ℂ} (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (k : ℕ) :
    macdonaldGL2 qHalfInv b₀⁻¹ b₁⁻¹ k =
      ((b₀ * b₁)⁻¹) ^ k * macdonaldGL2 qHalfInv b₀ b₁ k := by
  unfold macdonaldGL2
  rw [macdonaldGL2Poly_inv_params _ hb₀ hb₁ k]
  ring

/-- **Macdonald's $c$-Function Theorem on $\mathrm{GL}_2(F)$**: for regular $b_0 \ne b_1$
in $\mathbb{C}^\times$, `macdonaldGL2` equals Macdonald's $c$-function sum. -/
theorem macdonaldGL2_eq_cFunction_sum (qHalfInv : ℂ) {b₀ b₁ : ℂ}
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hne : b₀ ≠ b₁) (k : ℕ) :
    macdonaldGL2 qHalfInv b₀ b₁ k =
      qHalfInv ^ k / (1 + qHalfInv ^ 2) *
        (harishChandraC2 (qHalfInv ^ 2) b₀ b₁ * b₀ ^ k +
          harishChandraC2 (qHalfInv ^ 2) b₁ b₀ * b₁ ^ k) := by
  unfold macdonaldGL2
  rw [macdonaldGL2Poly_eq_cFunction_sum (qHalfInv ^ 2) hb₀ hb₁ hne k]

/-- Continuity of $b_1 \mapsto \Phi_{q, (b_0, b_1)}(k)$ on $\mathbb{C}$. -/
theorem continuous_macdonaldGL2_right (qHalfInv b₀ : ℂ) (k : ℕ) :
    Continuous (fun b₁ : ℂ => macdonaldGL2 qHalfInv b₀ b₁ k) := by
  have h_homog : ∀ n : ℕ, Continuous (fun b₁ : ℂ => completeHomog2 b₀ b₁ n) := by
    intro n
    induction n with
    | zero =>
      simp only [completeHomog2_zero]
      exact continuous_const
    | succ m ih =>
      rw [show (fun b₁ : ℂ => completeHomog2 b₀ b₁ (m + 1)) =
        fun b₁ : ℂ => b₀ * completeHomog2 b₀ b₁ m + b₁ ^ (m + 1) from
        funext (fun b₁ => completeHomog2_succ_left b₀ b₁ m)]
      exact (continuous_const.mul ih).add (continuous_pow (m + 1))
  unfold macdonaldGL2
  refine continuous_const.mul ?_
  match k with
  | 0 => exact continuous_const
  | 1 => exact h_homog 1
  | m + 2 =>
    unfold macdonaldGL2Poly
    exact (h_homog (m + 2)).sub
      ((continuous_const.mul (continuous_const.mul continuous_id)).mul (h_homog m))

/-- **Removable Singularity Theorem Across the Weyl Wall**: as $b_1 \to b_0 \ne 0$ ($b_1 \ne b_0$),
Macdonald's $c$-function sum converges to `macdonaldGL2 qHalfInv b₀ b₀ k`. -/
theorem tendsto_cFunction_sum_macdonaldGL2_wall (qHalfInv : ℂ) {b₀ : ℂ} (hb₀ : b₀ ≠ 0) (k : ℕ) :
    Tendsto
      (fun b₁ : ℂ =>
        qHalfInv ^ k / (1 + qHalfInv ^ 2) *
          (harishChandraC2 (qHalfInv ^ 2) b₀ b₁ * b₀ ^ k +
            harishChandraC2 (qHalfInv ^ 2) b₁ b₀ * b₁ ^ k))
      (nhdsWithin b₀ {b₀}ᶜ)
      (nhds (macdonaldGL2 qHalfInv b₀ b₀ k)) := by
  refine (((continuous_macdonaldGL2_right qHalfInv b₀ k).continuousAt).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [isOpen_compl_singleton.mem_nhds hb₀] with b₁ hb₁ hne
  exact macdonaldGL2_eq_cFunction_sum qHalfInv hb₀ hb₁ (Ne.symm hne) k

/-! ### 3. Full GGP Torus Extension $\mathrm{diag}(\varpi^n, 1)$, $\Xi_q$, and Tempered Bounds -/

/-- Bilateral extension of `macdonaldGL2` to the GGP diagonal subgroup
$H(F) = \{\mathrm{diag}(\varpi^n, 1) : n \in \mathbb{Z}\} \hookrightarrow \mathrm{GL}_2(F)$. -/
noncomputable def macdonaldGL2Diag (qHalfInv b₀ b₁ : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then macdonaldGL2 qHalfInv b₀ b₁ n.natAbs
  else (b₀ * b₁) ^ n * macdonaldGL2 qHalfInv b₀ b₁ n.natAbs

/-- Agreement of `macdonaldGL2Diag` with `macdonaldGL2` on $n = k \ge 0$. -/
@[simp] theorem macdonaldGL2Diag_natCast (qHalfInv b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldGL2Diag qHalfInv b₀ b₁ (k : ℤ) = macdonaldGL2 qHalfInv b₀ b₁ k := by
  simp [macdonaldGL2Diag]

/-- Normalization $\Phi^{\mathrm{diag}}_{q, (b_0, b_1)}(0) = 1$ when $1 + q^{-1} \ne 0$. -/
theorem macdonaldGL2Diag_zero {qHalfInv : ℂ} (hq : 1 + qHalfInv ^ 2 ≠ 0) (b₀ b₁ : ℂ) :
    macdonaldGL2Diag qHalfInv b₀ b₁ 0 = 1 := by
  change macdonaldGL2Diag qHalfInv b₀ b₁ ((0 : ℕ) : ℤ) = 1
  rw [macdonaldGL2Diag_natCast, macdonaldGL2_zero hq]

/-- Evaluation $\Phi^{\mathrm{diag}}(-k) = (b_0 b_1)^{-k} \Phi(k)$ for all $k \in \mathbb{N}$. -/
theorem macdonaldGL2Diag_neg_natCast (qHalfInv b₀ b₁ : ℂ) (k : ℕ) :
    macdonaldGL2Diag qHalfInv b₀ b₁ (-(k : ℤ)) =
      (b₀ * b₁) ^ (-(k : ℤ)) * macdonaldGL2 qHalfInv b₀ b₁ k := by
  match k with
  | 0 => simp [macdonaldGL2Diag]
  | m + 1 =>
    unfold macdonaldGL2Diag
    have h_neg : ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) := by omega
    simp only [h_neg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]

/-- Weyl symmetry of `macdonaldGL2Diag` across all $n \in \mathbb{Z}$. -/
theorem macdonaldGL2Diag_comm (qHalfInv b₀ b₁ : ℂ) (n : ℤ) :
    macdonaldGL2Diag qHalfInv b₀ b₁ n = macdonaldGL2Diag qHalfInv b₁ b₀ n := by
  unfold macdonaldGL2Diag
  rw [macdonaldGL2_comm, mul_comm b₀ b₁]

/-- **Contragredient Torus Duality**: for $b_0, b_1 \in \mathbb{C}^\times$ and $n \in \mathbb{Z}$,
$\Phi^{\mathrm{diag}}_{q, (b_0, b_1)}(-n) = \Phi^{\mathrm{diag}}_{q, (b_0^{-1}, b_1^{-1})}(n)$. -/
theorem macdonaldGL2Diag_neg_eq_inv (qHalfInv : ℂ) {b₀ b₁ : ℂ}
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (n : ℤ) :
    macdonaldGL2Diag qHalfInv b₀ b₁ (-n) = macdonaldGL2Diag qHalfInv b₀⁻¹ b₁⁻¹ n := by
  have h_prod : b₀ * b₁ ≠ 0 := mul_ne_zero hb₀ hb₁
  cases n with
  | ofNat k =>
    change macdonaldGL2Diag qHalfInv b₀ b₁ (-(k : ℤ)) =
      macdonaldGL2Diag qHalfInv b₀⁻¹ b₁⁻¹ (k : ℤ)
    rw [macdonaldGL2Diag_neg_natCast, macdonaldGL2Diag_natCast,
      macdonaldGL2_inv_params qHalfInv hb₀ hb₁ k, zpow_neg, zpow_natCast, inv_pow]
  | negSucc m =>
    change macdonaldGL2Diag qHalfInv b₀ b₁ ((m + 1 : ℕ) : ℤ) =
      macdonaldGL2Diag qHalfInv b₀⁻¹ b₁⁻¹ (-((m + 1 : ℕ) : ℤ))
    rw [macdonaldGL2Diag_natCast, macdonaldGL2Diag_neg_natCast,
      macdonaldGL2_inv_params qHalfInv hb₀ hb₁ (m + 1), ← mul_inv, zpow_neg, inv_zpow, inv_inv,
      zpow_natCast, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h_prod, one_pow, one_mul]

/-- **Unitary Hermitian Symmetry**: for real $q^{-1/2} \in \mathbb{R}$ and tempered
$\Vert b_0 \Vert = \Vert b_1 \Vert = 1$,
$\Phi^{\mathrm{diag}}_{q, (b_0, b_1)}(-n) = \overline{\Phi^{\mathrm{diag}}_{q, (b_0, b_1)}(n)}$. -/
theorem macdonaldGL2Diag_neg_eq_conj (qHalfInv : ℝ) {b₀ b₁ : ℂ}
    (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) (n : ℤ) :
    macdonaldGL2Diag (qHalfInv : ℂ) b₀ b₁ (-n) =
      starRingEnd ℂ (macdonaldGL2Diag (qHalfInv : ℂ) b₀ b₁ n) := by
  have h_unit : ∀ {z : ℂ}, ‖z‖ = 1 → z ≠ 0 ∧ starRingEnd ℂ z = z⁻¹ := fun {z} hz => by
    have hz_ne : z ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hz
      norm_num at hz
    refine ⟨hz_ne, mul_left_cancel₀ hz_ne ?_⟩
    rw [mul_inv_cancel₀ hz_ne, Complex.mul_conj', hz]
    norm_num
  obtain ⟨hb₀_ne, h_conj0⟩ := h_unit hb₀
  obtain ⟨hb₁_ne, h_conj1⟩ := h_unit hb₁
  have h_homog : ∀ m : ℕ,
      starRingEnd ℂ (completeHomog2 b₀ b₁ m) = completeHomog2 b₀⁻¹ b₁⁻¹ m := fun m => by
    unfold completeHomog2
    simp only [map_sum, map_mul, map_pow, h_conj0, h_conj1]
  have h_phi : ∀ m : ℕ,
      starRingEnd ℂ (macdonaldGL2 (qHalfInv : ℂ) b₀ b₁ m) =
        macdonaldGL2 (qHalfInv : ℂ) b₀⁻¹ b₁⁻¹ m := fun m => by
    unfold macdonaldGL2
    rw [map_mul, map_div₀]
    simp only [map_pow, map_add, map_one, Complex.conj_ofReal]
    congr 1
    match m with
    | 0 => simp [macdonaldGL2Poly, Complex.conj_ofReal]
    | 1 => exact h_homog 1
    | l + 2 =>
      unfold macdonaldGL2Poly
      simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, h_conj0, h_conj1,
        h_homog (l + 2), h_homog l]
  rw [macdonaldGL2Diag_neg_eq_inv (qHalfInv : ℂ) hb₀_ne hb₁_ne n]
  unfold macdonaldGL2Diag
  split_ifs with hn
  · exact (h_phi n.natAbs).symm
  · rw [map_mul, map_zpow₀, map_mul, h_conj0, h_conj1, h_phi n.natAbs]

/-- Degenerate evaluation $P_k(q^{-1}; b, b) = b^k \bigl((k + 1) - (k - 1) q^{-1}\bigr)$. -/
theorem macdonaldGL2Poly_self (qInv b : ℂ) (k : ℕ) :
    macdonaldGL2Poly qInv b b k = b ^ k * ((k + 1 : ℂ) - ((k : ℂ) - 1) * qInv) := by
  match k with
  | 0 =>
    rw [macdonaldGL2Poly_zero]
    push_cast
    ring
  | 1 =>
    rw [macdonaldGL2Poly_one]
    push_cast
    ring
  | m + 2 =>
    rw [macdonaldGL2Poly_add_two, completeHomog2_self b (m + 2), completeHomog2_self b m]
    push_cast
    ring

/-- **Degenerate Weyl-Wall Limit of `macdonaldGL2`** at equal parameters $b_0 = b_1 = b$. -/
theorem macdonaldGL2_self (qHalfInv b : ℂ) (k : ℕ) : macdonaldGL2 qHalfInv b b k =
      qHalfInv ^ k * b ^ k *
        (((k + 1 : ℂ) - ((k : ℂ) - 1) * qHalfInv ^ 2) / (1 + qHalfInv ^ 2)) := by
  unfold macdonaldGL2
  rw [macdonaldGL2Poly_self]
  ring

/-- **Harish-Chandra's Elementary Spherical Function $\Xi_q(k)$ on $\mathrm{GL}_2(F)$**. -/
noncomputable def harishChandraXiGL2 (q : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt q)⁻¹ ^ k * (((k + 1 : ℝ) * (q - 1) + 2) / (q + 1))

/-- Normalization $\Xi_q(0) = 1$ whenever $q + 1 \ne 0$. -/
theorem harishChandraXiGL2_zero {q : ℝ} (hq : q + 1 ≠ 0) : harishChandraXiGL2 q 0 = 1 := by
  unfold harishChandraXiGL2
  rw [pow_zero, one_mul, show ((0 : ℕ) + 1 : ℝ) * (q - 1) + 2 = q + 1 by
    push_cast
    ring, div_self hq]

/-- Strict positivity $\Xi_q(k) > 0$ for all $q \ge 1$ and $k \in \mathbb{N}$. -/
theorem harishChandraXiGL2_pos {q : ℝ} (hq : 1 ≤ q) (k : ℕ) : 0 < harishChandraXiGL2 q k := by
  unfold harishChandraXiGL2
  have h_sqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have h_num_pos : 0 < ((k : ℝ) + 1) * (q - 1) + 2 := by
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    nlinarith
  have h_den_pos : 0 < q + 1 := by linarith
  positivity

/-- Real-power representation $\Xi_q(k) = q^{-k/2} \frac{(k + 1)(q - 1) + 2}{q + 1}$ for $q > 0$. -/
theorem harishChandraXiGL2_eq_rpow {q : ℝ} (hq : 0 < q) (k : ℕ) : harishChandraXiGL2 q k =
      q ^ (-(k : ℝ) / 2) * (((k + 1 : ℝ) * (q - 1) + 2) / (q + 1)) := by
  unfold harishChandraXiGL2
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq.le, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  congr 1
  ring

/-- **Bridge Identity (`macdonaldGL2` at $(1, 1)$ Equals Harish-Chandra's $\Xi_q(k)$)**. -/
theorem macdonaldGL2_one_one_eq_xi {q : ℝ} (hq : 0 < q) (k : ℕ) :
    macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ) 1 1 k = (harishChandraXiGL2 q k : ℂ) := by
  rw [macdonaldGL2_self]
  unfold harishChandraXiGL2
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hqp1_ne : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : q + 1 ≠ 0)
  have h_sq : (((Real.sqrt q)⁻¹ : ℝ) : ℂ) ^ 2 = (q : ℂ)⁻¹ := by
    norm_cast
    rw [inv_pow, Real.sq_sqrt hq.le]
  have h_den_ne : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := fun h0 => hqp1_ne (by
    rw [show (q : ℂ) + 1 = (q : ℂ) * (1 + (q : ℂ)⁻¹) by field_simp [hq_ne], h0, mul_zero])
  rw [one_pow, mul_one, h_sq]
  push_cast
  congr 1
  field_simp [hq_ne, hqp1_ne, h_den_ne]
  ring

/-- **Positive-Coefficient Interior Expansion** of `macdonaldGL2Poly` for $k \ge 1$. -/
theorem macdonaldGL2Poly_eq_endpoints_add_ico (qInv b₀ b₁ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    macdonaldGL2Poly qInv b₀ b₁ k =
      (b₀ ^ k + b₁ ^ k) + (1 - qInv) * ∑ j ∈ Finset.Ico 1 k, b₀ ^ j * b₁ ^ (k - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  match m with
  | 0 => simp [macdonaldGL2Poly, completeHomog2_one]
  | l + 1 =>
    change macdonaldGL2Poly qInv b₀ b₁ (l + 2) =
      (b₀ ^ (l + 2) + b₁ ^ (l + 2)) +
        (1 - qInv) * ∑ j ∈ Finset.Ico 1 (l + 2), b₀ ^ j * b₁ ^ (l + 2 - j)
    rw [macdonaldGL2Poly_add_two, completeHomog2_add_two]
    have h_ico : (∑ j ∈ Finset.Ico 1 (l + 2), b₀ ^ j * b₁ ^ (l + 2 - j)) =
        b₀ * b₁ * completeHomog2 b₀ b₁ l := by
      rw [Finset.sum_Ico_eq_sum_range]
      unfold completeHomog2
      rw [Finset.mul_sum]
      change (∑ i ∈ Finset.range (l + 1), b₀ ^ (1 + i) * b₁ ^ (l + 2 - (1 + i))) = _
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < l + 1 := Finset.mem_range.mp hi
      rw [show l + 2 - (1 + i) = l - i + 1 by omega, pow_add, pow_one, pow_add, pow_one]
      ring
    rw [h_ico]
    ring

/-- Norm bound on `macdonaldGL2Poly` over $\Vert b_i \Vert \le 1$ when $0 \le q^{-1} \le 1$. -/
theorem norm_macdonaldGL2Poly_le_self_one {qInv : ℝ} (hq0 : 0 ≤ qInv) (hq1 : qInv ≤ 1)
    {b₀ b₁ : ℂ} (hb₀ : ‖b₀‖ ≤ 1) (hb₁ : ‖b₁‖ ≤ 1) (k : ℕ) :
    ‖macdonaldGL2Poly (qInv : ℂ) b₀ b₁ k‖ ≤ (k + 1 : ℝ) - ((k : ℝ) - 1) * qInv := by
  match k with
  | 0 =>
    rw [macdonaldGL2Poly_zero, show (1 : ℂ) + (qInv : ℂ) = ((1 + qInv : ℝ) : ℂ) by
      push_cast
      ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    push_cast
    linarith
  | 1 =>
    rw [macdonaldGL2Poly_one, show ((1 : ℕ) + 1 : ℝ) - (((1 : ℕ) : ℝ) - 1) * qInv = 2 by
      push_cast
      ring]
    exact le_trans (norm_add_le b₀ b₁) (by linarith)
  | m + 2 =>
    rw [macdonaldGL2Poly_add_two, completeHomog2_add_two,
      show b₀ ^ (m + 2) + b₁ ^ (m + 2) + b₀ * b₁ * completeHomog2 b₀ b₁ m -
        (qInv : ℂ) * (b₀ * b₁) * completeHomog2 b₀ b₁ m =
        (b₀ ^ (m + 2) + b₁ ^ (m + 2)) +
          ((1 - qInv : ℝ) : ℂ) * (b₀ * b₁ * completeHomog2 b₀ b₁ m) by
        push_cast
        ring]
    have h_end : ‖b₀ ^ (m + 2) + b₁ ^ (m + 2)‖ ≤ 2 := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_pow, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg b₀) hb₀ (n := m + 2),
        pow_le_one₀ (norm_nonneg b₁) hb₁ (n := m + 2)]
    have h_int : ‖((1 - qInv : ℝ) : ℂ) * (b₀ * b₁ * completeHomog2 b₀ b₁ m)‖ ≤
        (1 - qInv) * (m + 1 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, norm_mul]
      have h_hm := norm_completeHomog2_le hb₀ hb₁ m
      have h_b01 : ‖b₀‖ * ‖b₁‖ ≤ 1 := by nlinarith [norm_nonneg b₀, norm_nonneg b₁]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [norm_nonneg (completeHomog2 b₀ b₁ m)]) (by linarith)
    rw [show ((m + 2 : ℕ) + 1 : ℝ) - (((m + 2 : ℕ) : ℝ) - 1) * qInv =
        2 + (1 - qInv) * (m + 1 : ℝ) by
      push_cast
      ring]
    exact le_trans (norm_add_le _ _) (add_le_add h_end h_int)

/-- **Sharp Tempered Bound on `macdonaldGL2` (Norm Form)** for $0 \le q^{-1/2} \le 1$ and
$\Vert b_0 \Vert = \Vert b_1 \Vert = 1$. -/
theorem norm_macdonaldGL2_le_one_one {qHalfInv : ℝ} (hr0 : 0 ≤ qHalfInv) (hr1 : qHalfInv ≤ 1)
    {b₀ b₁ : ℂ} (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) (k : ℕ) :
    ‖macdonaldGL2 (qHalfInv : ℂ) b₀ b₁ k‖ ≤ ‖macdonaldGL2 (qHalfInv : ℂ) 1 1 k‖ := by
  have h_poly := norm_macdonaldGL2Poly_le_self_one (sq_nonneg qHalfInv)
    (sq_le_one_iff₀ hr0 |>.mpr hr1) hb₀.le hb₁.le k
  have h_cast_sq : ((qHalfInv : ℂ) ^ 2) = ((qHalfInv ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have h_poly_one : ‖macdonaldGL2Poly ((qHalfInv ^ 2 : ℝ) : ℂ) 1 1 k‖ =
      (k + 1 : ℝ) - ((k : ℝ) - 1) * qHalfInv ^ 2 := by
    rw [macdonaldGL2Poly_self, one_pow, one_mul,
      show (k + 1 : ℂ) - ((k : ℂ) - 1) * ((qHalfInv ^ 2 : ℝ) : ℂ) =
        (((k + 1 : ℝ) - ((k : ℝ) - 1) * qHalfInv ^ 2 : ℝ) : ℂ) by
        push_cast
        ring,
      Complex.norm_real, Real.norm_of_nonneg (le_trans (norm_nonneg _) h_poly)]
  unfold macdonaldGL2
  rw [norm_mul, norm_mul, h_cast_sq, h_poly_one]
  exact mul_le_mul_of_nonneg_left h_poly (norm_nonneg _)

/-- **Pointwise Harish-Chandra $\Xi_q$ Bound for Tempered Spherical Functions** ($q > 1$). -/
theorem norm_macdonaldGL2_le_xi {q : ℝ} (hq : 1 < q)
    {b₀ b₁ : ℂ} (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) (k : ℕ) :
    ‖macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ k‖ ≤ harishChandraXiGL2 q k := by
  have hq_pos : 0 < q := by linarith
  have h_sqrt_gt : 1 < Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hq
  calc
    ‖macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ k‖
        ≤ ‖macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ) 1 1 k‖ :=
          norm_macdonaldGL2_le_one_one (by positivity) (inv_le_one_of_one_le₀ h_sqrt_gt.le)
            hb₀ hb₁ k
    _ = ‖(harishChandraXiGL2 q k : ℂ)‖ := by rw [macdonaldGL2_one_one_eq_xi hq_pos k]
    _ = harishChandraXiGL2 q k := by
          rw [Complex.norm_real, Real.norm_of_nonneg (harishChandraXiGL2_pos hq.le k).le]

/-- **Sharp Tempered Bound on `macdonaldGL2` (Real-Value Form)** for $0 < q^{-1/2} < 1$. -/
theorem norm_macdonaldGL2_le_one_one_re {qHalfInv : ℝ} (hr0 : 0 < qHalfInv) (hr1 : qHalfInv < 1)
    {b₀ b₁ : ℂ} (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) (k : ℕ) :
    ‖macdonaldGL2 (qHalfInv : ℂ) b₀ b₁ k‖ ≤ (macdonaldGL2 (qHalfInv : ℂ) 1 1 k).re := by
  let q : ℝ := qHalfInv⁻¹ ^ 2
  have h_inv_gt : 1 < qHalfInv⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
  have hq_gt : 1 < q := one_lt_pow₀ h_inv_gt (by norm_num)
  have hq_pos : 0 < q := by linarith
  have h_sqrt : (Real.sqrt q)⁻¹ = qHalfInv := by
    dsimp [q]
    rw [Real.sqrt_sq (by positivity), inv_inv]
  have h_re : (macdonaldGL2 (qHalfInv : ℂ) 1 1 k).re = harishChandraXiGL2 q k := by
    rw [← h_sqrt, macdonaldGL2_one_one_eq_xi hq_pos k, Complex.ofReal_re]
  rw [h_re, ← h_sqrt]
  exact norm_macdonaldGL2_le_xi hq_gt hb₀ hb₁ k

/-- **Bilateral GGP Torus $\Xi_q$ Bound**: $\Vert \Phi^{\mathrm{diag}}(n) \Vert \le \Xi_q(|n|)$. -/
theorem norm_macdonaldGL2Diag_le_xi {q : ℝ} (hq : 1 < q)
    {b₀ b₁ : ℂ} (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) (n : ℤ) :
    ‖macdonaldGL2Diag (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ n‖ ≤
      harishChandraXiGL2 q n.natAbs := by
  unfold macdonaldGL2Diag
  split_ifs with hn
  · exact norm_macdonaldGL2_le_xi hq hb₀ hb₁ n.natAbs
  · rw [norm_mul, norm_zpow, norm_mul, hb₀, hb₁, mul_one, one_zpow, one_mul]
    exact norm_macdonaldGL2_le_xi hq hb₀ hb₁ n.natAbs

/-! ### 4. General-Rank $\mathrm{GL}_m(F)$ Weyl Summation and Unramified $\mathrm{U}_3(E/F)$ -/

/-- Pairing $\langle 2\rho, \lambda \rangle$ with the positive-root sum $2\rho$. -/
def weylTwoRhoPairing (m : ℕ) (lam : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i : ℤ)) * lam i

/-- On $\mathrm{GL}_2$, $\langle 2\rho, (k, 0) \rangle = k$. -/
@[simp] theorem weylTwoRhoPairing_two_dom (k : ℤ) : weylTwoRhoPairing 2 ![k, 0] = k := by
  unfold weylTwoRhoPairing
  rw [Fin.sum_univ_two]
  simp

/-- The Iwahori Poincaré polynomial $P_m(q^{-1}) = \prod_{r = 0}^{m - 1} \sum_{j = 0}^r q^{-j}$. -/
def poincareGL (m : ℕ) (qInv : ℂ) : ℂ :=
  ∏ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1), qInv ^ j

/-- Normalization $P_0(q^{-1}) = 1$. -/
@[simp] theorem poincareGL_zero (qInv : ℂ) : poincareGL 0 qInv = 1 := by simp [poincareGL]

/-- Normalization $P_1(q^{-1}) = 1$. -/
@[simp] theorem poincareGL_one (qInv : ℂ) : poincareGL 1 qInv = 1 := by simp [poincareGL]

/-- Evaluation $P_2(q^{-1}) = 1 + q^{-1}$. -/
theorem poincareGL_two (qInv : ℂ) : poincareGL 2 qInv = 1 + qInv := by
  simp only [poincareGL, Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

/-- Evaluation $P_3(q^{-1}) = (1 + q^{-1})(1 + q^{-1} + q^{-2})$. -/
theorem poincareGL_three (qInv : ℂ) : poincareGL 3 qInv = (1 + qInv) * (1 + qInv + qInv ^ 2) := by
  simp only [poincareGL, Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

/-- General-rank Harish-Chandra $c$-product on $\mathrm{GL}_m(F)$. -/
noncomputable def harishChandraCM (m : ℕ) (qInv : ℂ) (β : Fin m → ℂˣ) : ℂ :=
  ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
    harishChandraC2 qInv (β i : ℂ) (β j : ℂ)

/-- At $m = 2$, `harishChandraCM` reduces to `harishChandraC2`. -/
theorem harishChandraCM_two (qInv : ℂ) (β : Fin 2 → ℂˣ) :
    harishChandraCM 2 qInv β = harishChandraC2 qInv (β 0 : ℂ) (β 1 : ℂ) := by
  unfold harishChandraCM
  rw [Fin.prod_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
  rw [hf0, hf1, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- At $m = 3$, `harishChandraCM` is the product over the three positive roots of type $A_2$. -/
theorem harishChandraCM_three (qInv : ℂ) (β : Fin 3 → ℂˣ) : harishChandraCM 3 qInv β =
      harishChandraC2 qInv (β 0 : ℂ) (β 1 : ℂ) *
        harishChandraC2 qInv (β 0 : ℂ) (β 2 : ℂ) *
        harishChandraC2 qInv (β 1 : ℂ) (β 2 : ℂ) := by
  unfold harishChandraCM
  rw [Fin.prod_univ_three]
  have hf0 : Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
  have hf2 : Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [hf0, hf1, hf2, Finset.prod_pair h12, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- **General-Rank Macdonald Spherical Function Formula on $\mathrm{GL}_m(F)$**. -/
noncomputable def macdonaldGeneralM (m : ℕ) (qHalfInv : ℂ)
    (β : Fin m → ℂˣ) (lam : Fin m → ℤ) : ℂ :=
  qHalfInv ^ (weylTwoRhoPairing m lam) / poincareGL m (qHalfInv ^ 2) *
    ∑ w : Equiv.Perm (Fin m),
      harishChandraCM m (qHalfInv ^ 2) (β ∘ w) * ∏ i : Fin m, ((β (w i) : ℂ) ^ (lam i))

/-- Full Weyl $S_m$-invariance $\Phi^{\mathrm{GL}_m}_{\beta \circ \sigma}(\lambda) =
\Phi^{\mathrm{GL}_m}_\beta(\lambda)$. -/
theorem macdonaldGeneralM_comp_perm (m : ℕ) (qHalfInv : ℂ)
    (β : Fin m → ℂˣ) (σ : Equiv.Perm (Fin m)) (lam : Fin m → ℤ) :
    macdonaldGeneralM m qHalfInv (β ∘ σ) lam = macdonaldGeneralM m qHalfInv β lam := by
  unfold macdonaldGeneralM
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

private lemma sum_perm_fin_two {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    (∑ w : Equiv.Perm (Fin 2), f w) = f 1 + f (Equiv.swap 0 1) := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp
  rfl

private lemma sum_perm_fin_three {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    (∑ w : Equiv.Perm (Fin 3), f w) =
      f 1 + f (Equiv.swap 1 2) + f (Equiv.swap 0 1) + f (Equiv.swap 0 1 * Equiv.swap 1 2) +
        f (Equiv.swap 0 2) + f (Equiv.swap 0 2 * Equiv.swap 1 2) := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [sum_perm_fin_two, sum_perm_fin_two, sum_perm_fin_two]
  have h1 : Equiv.Perm.decomposeFin.symm ((0 : Fin 3), (1 : Equiv.Perm (Fin 2))) = 1 := by decide
  have h2 : Equiv.Perm.decomposeFin.symm ((0 : Fin 3), Equiv.swap 0 1) = Equiv.swap 1 2 := by
    decide
  have h3 : Equiv.Perm.decomposeFin.symm ((1 : Fin 3), (1 : Equiv.Perm (Fin 2))) =
      Equiv.swap 0 1 := by decide
  have h4 : Equiv.Perm.decomposeFin.symm ((1 : Fin 3), Equiv.swap 0 1) =
      Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  have h5 : Equiv.Perm.decomposeFin.symm ((2 : Fin 3), (1 : Equiv.Perm (Fin 2))) =
      Equiv.swap 0 2 := by decide
  have h6 : Equiv.Perm.decomposeFin.symm ((2 : Fin 3), Equiv.swap 0 1) =
      Equiv.swap 0 2 * Equiv.swap 1 2 := by decide
  rw [h1, h2, h3, h4, h5, h6]
  simp only [add_assoc]

/-- **Rank-2 Consistency Bridge**: `macdonaldGeneralM 2` at $(k, 0)$ equals `macdonaldGL2`. -/
theorem macdonaldGeneralM_two_eq_macdonaldGL2 (qHalfInv : ℂ) {β : Fin 2 → ℂˣ}
    (hne : β 0 ≠ β 1) (k : ℕ) :
    macdonaldGeneralM 2 qHalfInv β ![(k : ℤ), 0] =
      macdonaldGL2 qHalfInv (β 0 : ℂ) (β 1 : ℂ) k := by
  unfold macdonaldGeneralM
  rw [weylTwoRhoPairing_two_dom, zpow_natCast, poincareGL_two, sum_perm_fin_two]
  rw [harishChandraCM_two, harishChandraCM_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one,
    zpow_natCast, zpow_zero, mul_one]
  exact (macdonaldGL2_eq_cFunction_sum qHalfInv (Units.ne_zero _) (Units.ne_zero _)
    (Units.val_inj.not.mpr hne) k).symm

/-- **Macdonald's Non-Abelian $S_3$ Poincaré Identity on $\mathrm{GL}_3(F)$**. -/
theorem harishChandraCM_sum_perm_three (qInv : ℂ) {β : Fin 3 → ℂˣ}
    (h01 : β 0 ≠ β 1) (h02 : β 0 ≠ β 2) (h12 : β 1 ≠ β 2) :
    (∑ w : Equiv.Perm (Fin 3), harishChandraCM 3 qInv (β ∘ w)) =
      (1 + qInv) * (1 + qInv + qInv ^ 2) := by
  rw [sum_perm_fin_three]
  simp only [harishChandraCM_three, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hs1 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hs2 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  simp only [hs0, hs1, hs2, Equiv.swap_apply_left]
  repeat rw [harishChandraC2_eq_sub_div qInv (Units.ne_zero _) _]
  have hd01 : (β 0 : ℂ) - (β 1 : ℂ) ≠ 0 := sub_ne_zero.mpr (Units.val_inj.not.mpr h01)
  have hd10 : (β 1 : ℂ) - (β 0 : ℂ) ≠ 0 := sub_ne_zero.mpr (Units.val_inj.not.mpr h01.symm)
  have hd02 : (β 0 : ℂ) - (β 2 : ℂ) ≠ 0 := sub_ne_zero.mpr (Units.val_inj.not.mpr h02)
  have hd20 : (β 2 : ℂ) - (β 0 : ℂ) ≠ 0 := sub_ne_zero.mpr (Units.val_inj.not.mpr h02.symm)
  have hd12 : (β 1 : ℂ) - (β 2 : ℂ) ≠ 0 := sub_ne_zero.mpr (Units.val_inj.not.mpr h12)
  have hd21 : (β 2 : ℂ) - (β 1 : ℂ) ≠ 0 := sub_ne_zero.mpr (Units.val_inj.not.mpr h12.symm)
  field_simp [hd01, hd10, hd02, hd20, hd12, hd21]
  ring

/-- Identity normalization $\Phi^{\mathrm{GL}_3}_\beta(0) = 1$ on $\mathrm{GL}_3(F)$. -/
theorem macdonaldGeneralM_three_zero {qHalfInv : ℂ} {β : Fin 3 → ℂˣ}
    (h01 : β 0 ≠ β 1) (h02 : β 0 ≠ β 2) (h12 : β 1 ≠ β 2)
    (hq : poincareGL 3 (qHalfInv ^ 2) ≠ 0) :
    macdonaldGeneralM 3 qHalfInv β 0 = 1 := by
  unfold macdonaldGeneralM
  have h_rho : weylTwoRhoPairing 3 0 = 0 := by simp [weylTwoRhoPairing]
  have h_prod : ∀ w : Equiv.Perm (Fin 3),
      (∏ i : Fin 3, ((β (w i) : ℂ) ^ ((0 : Fin 3 → ℤ) i))) = 1 := fun _ => by simp
  simp only [h_rho, zpow_zero, h_prod, mul_one]
  rw [harishChandraCM_sum_perm_three (qHalfInv ^ 2) h01 h02 h12, ← poincareGL_three]
  exact div_mul_cancel₀ 1 hq

/-- Cartan shell index $V_{\mathrm{U}_3, q}(k)$ on unramified odd unitary $\mathrm{U}_3(E/F)$. -/
def u3CartanShellIndex (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => q ^ (4 * k + 1) * (q ^ 3 + 1)

/-- Shell $k = 0$ volume $V_{\mathrm{U}_3, q}(0) = 1$. -/
@[simp] theorem u3CartanShellIndex_zero (q : ℝ) : u3CartanShellIndex q 0 = 1 := rfl

/-- Shell $k + 1$ volume $V_{\mathrm{U}_3, q}(k + 1) = q^{4k + 1}(q^3 + 1)$. -/
@[simp] theorem u3CartanShellIndex_succ (q : ℝ) (k : ℕ) :
    u3CartanShellIndex q (k + 1) = q ^ (4 * k + 1) * (q ^ 3 + 1) := rfl

/-- Non-reduced $BC_1$ Harish-Chandra $c$-factor on unramified $\mathrm{U}_3(E/F)$ ($q_E = q^2$). -/
noncomputable def harishChandraCU3 (qInv a : ℂ) : ℂ :=
  (1 - qInv ^ 2 / a) * (1 + qInv / a) / (1 - 1 / a ^ 2)

/-- Cleared-denominator form $c_{\mathrm{U}_3}(q^{-1}; \alpha) =
\frac{(\alpha - q^{-2})(\alpha + q^{-1})}{\alpha^2 - 1}$ for $\alpha \ne 0$. -/
theorem harishChandraCU3_eq_mul_div (qInv : ℂ) {a : ℂ} (ha : a ≠ 0) :
    harishChandraCU3 qInv a = (a - qInv ^ 2) * (a + qInv) / (a ^ 2 - 1) := by
  unfold harishChandraCU3
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h_num : (1 - qInv ^ 2 / a) * (1 + qInv / a) =
      ((a - qInv ^ 2) * (a + qInv)) / a ^ 2 := by field_simp [ha]
  have h_den : 1 - 1 / a ^ 2 = (a ^ 2 - 1) / a ^ 2 := by field_simp [ha2]
  rw [h_num, h_den, div_div_div_cancel_right₀ ha2]

/-- Common-denominator expression for $c_{\mathrm{U}_3}(q^{-1}; \alpha^{-1})$. -/
theorem harishChandraCU3_inv_eq_div (qInv a : ℂ) :
    harishChandraCU3 qInv a⁻¹ = -((1 - qInv ^ 2 * a) * (1 + qInv * a)) / (a ^ 2 - 1) := by
  unfold harishChandraCU3
  have h_inv_den : 1 - 1 / (a⁻¹) ^ 2 = -(a ^ 2 - 1) := by
    rw [inv_pow, div_inv_eq_mul, one_mul]
    ring
  rw [div_inv_eq_mul, div_inv_eq_mul, h_inv_den, div_neg, ← neg_div]

/-- **Macdonald's $BC_1$ Poincaré Identity for $\mathrm{U}_3(E/F)$**. -/
theorem harishChandraCU3_add_inv (qInv : ℂ) {a : ℂ} (ha : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) :
    harishChandraCU3 qInv a + harishChandraCU3 qInv a⁻¹ = 1 + qInv ^ 3 := by
  have h_sq1 : a ^ 2 - 1 ≠ 0 := fun h0 => by
    rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linear_combination h0) with hp | hm
    · exact ha1 (sub_eq_zero.mp hp)
    · exact ham1 (eq_neg_of_add_eq_zero_left hm)
  rw [harishChandraCU3_eq_mul_div qInv ha, harishChandraCU3_inv_eq_div qInv a]
  field_simp [h_sq1]
  ring

/-- Singularity-free Schur polynomial core of Macdonald's $\mathrm{U}_3(E/F)$ spherical function. -/
noncomputable def macdonaldU3Poly (qInv a : ℂ) : ℕ → ℂ
  | 0 => 1 + qInv ^ 3
  | 1 => completeHomog2 a a⁻¹ 1 + (qInv - qInv ^ 2) * completeHomog2 a a⁻¹ 0
  | k + 2 =>
      completeHomog2 a a⁻¹ (k + 2) +
        (qInv - qInv ^ 2) * completeHomog2 a a⁻¹ (k + 1) - qInv ^ 3 * completeHomog2 a a⁻¹ k

/-- Value of `macdonaldU3Poly` at $k = 0$. -/
@[simp] theorem macdonaldU3Poly_zero (qInv a : ℂ) : macdonaldU3Poly qInv a 0 = 1 + qInv ^ 3 := rfl

/-- Value of `macdonaldU3Poly` at $k = 1$. -/
theorem macdonaldU3Poly_one (qInv a : ℂ) :
    macdonaldU3Poly qInv a 1 = a + a⁻¹ + (qInv - qInv ^ 2) := by
  unfold macdonaldU3Poly
  rw [completeHomog2_one, completeHomog2_zero]
  ring

/-- Value of `macdonaldU3Poly` at $k + 2$. -/
theorem macdonaldU3Poly_add_two (qInv a : ℂ) (k : ℕ) : macdonaldU3Poly qInv a (k + 2) =
      completeHomog2 a a⁻¹ (k + 2) +
        (qInv - qInv ^ 2) * completeHomog2 a a⁻¹ (k + 1) - qInv ^ 3 * completeHomog2 a a⁻¹ k := rfl

/-- Relative Weyl symmetry $\alpha \leftrightarrow \alpha^{-1}$ of `macdonaldU3Poly`. -/
theorem macdonaldU3Poly_inv (qInv a : ℂ) (k : ℕ) :
    macdonaldU3Poly qInv a⁻¹ k = macdonaldU3Poly qInv a k := by
  match k with
  | 0 => rfl
  | 1 =>
    rw [macdonaldU3Poly_one, macdonaldU3Poly_one, inv_inv]
    ring
  | m + 2 =>
    rw [macdonaldU3Poly_add_two, macdonaldU3Poly_add_two, inv_inv,
      completeHomog2_comm a⁻¹ a (m + 2), completeHomog2_comm a⁻¹ a (m + 1),
      completeHomog2_comm a⁻¹ a m]

/-- Bialternant identity for `macdonaldU3Poly` over $\mathbb{C}^\times$. -/
theorem sub_inv_mul_macdonaldU3Poly (qInv : ℂ) {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    (a - a⁻¹) * macdonaldU3Poly qInv a k =
      a ^ k * (a + (qInv - qInv ^ 2) - qInv ^ 3 * a⁻¹) -
        (a⁻¹) ^ k * (a⁻¹ + (qInv - qInv ^ 2) - qInv ^ 3 * a) := by
  have h_prod : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  match k with
  | 0 =>
    rw [macdonaldU3Poly_zero]
    ring
  | 1 =>
    rw [macdonaldU3Poly_one]
    linear_combination -qInv ^ 3 * h_prod + qInv ^ 3 * h_prod
  | m + 2 =>
    rw [macdonaldU3Poly_add_two]
    linear_combination (sub_mul_completeHomog2 a a⁻¹ (m + 2)) +
      (qInv - qInv ^ 2) * (sub_mul_completeHomog2 a a⁻¹ (m + 1)) -
      qInv ^ 3 * (sub_mul_completeHomog2 a a⁻¹ m) +
      qInv ^ 3 * (a ^ (m + 1) - (a⁻¹) ^ (m + 1)) * h_prod

/-- **Normalized Macdonald Spherical Function on Unramified $\mathrm{U}_3(E/F)$**. -/
noncomputable def macdonaldU3 (qInv a : ℂ) (k : ℕ) : ℂ :=
  (qInv ^ 2) ^ k / (1 + qInv ^ 3) * macdonaldU3Poly qInv a k

/-- Normalization $\Phi^{\mathrm{U}_3}_{q, \alpha}(0) = 1$ when $1 + q^{-3} \ne 0$. -/
theorem macdonaldU3_zero {qInv : ℂ} (hq : 1 + qInv ^ 3 ≠ 0) (a : ℂ) :
    macdonaldU3 qInv a 0 = 1 := by
  unfold macdonaldU3
  rw [pow_zero, macdonaldU3Poly_zero]
  exact div_mul_cancel₀ 1 hq

/-- Relative Weyl symmetry of `macdonaldU3` under $\alpha \mapsto \alpha^{-1}$. -/
theorem macdonaldU3_inv (qInv a : ℂ) (k : ℕ) : macdonaldU3 qInv a⁻¹ k = macdonaldU3 qInv a k := by
  unfold macdonaldU3
  rw [macdonaldU3Poly_inv]

/-- **Macdonald's $BC_1$ $c$-Function Theorem on $\mathrm{U}_3(E/F)$**. -/
theorem macdonaldU3_eq_cFunction_sum (qInv : ℂ) {a : ℂ}
    (ha : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) (k : ℕ) :
    macdonaldU3 qInv a k =
      (qInv ^ 2) ^ k / (1 + qInv ^ 3) *
        (harishChandraCU3 qInv a * a ^ k + harishChandraCU3 qInv a⁻¹ * (a⁻¹) ^ k) := by
  unfold macdonaldU3
  congr 1
  have h_sq1 : a ^ 2 - 1 ≠ 0 := fun h0 => by
    rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linear_combination h0) with hp | hm
    · exact ha1 (sub_eq_zero.mp hp)
    · exact ham1 (eq_neg_of_add_eq_zero_left hm)
  have h_sub : a - a⁻¹ ≠ 0 := fun h0 => h_sq1 (by
    linear_combination a * h0 + mul_inv_cancel₀ ha)
  apply mul_left_cancel₀ h_sub
  rw [sub_inv_mul_macdonaldU3Poly qInv ha k, harishChandraCU3_eq_mul_div qInv ha,
    harishChandraCU3_inv_eq_div qInv a]
  field_simp [ha, h_sq1]
  ring

/-- **Sharp Tempered Bound for Unramified $\mathrm{U}_3(E/F)$** when $0 \le q^{-1} \le 1$ and
$\Vert \alpha \Vert = 1$. -/
theorem norm_macdonaldU3_le_one {qInv : ℝ} (hq0 : 0 ≤ qInv) (hq1 : qInv ≤ 1)
    {a : ℂ} (ha : ‖a‖ = 1) (k : ℕ) :
    ‖macdonaldU3 (qInv : ℂ) a k‖ ≤ ‖macdonaldU3 (qInv : ℂ) 1 k‖ := by
  have ha_inv : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  have h_diff0 : 0 ≤ qInv - qInv ^ 2 := by nlinarith
  have h_cube1 : 0 ≤ 1 - qInv ^ 3 := by nlinarith [pow_le_one₀ hq0 hq1 (n := 3)]
  have h_poly : ‖macdonaldU3Poly (qInv : ℂ) a k‖ ≤ ‖macdonaldU3Poly (qInv : ℂ) 1 k‖ := by
    match k with
    | 0 => simp [macdonaldU3Poly]
    | 1 =>
      rw [macdonaldU3Poly_one, macdonaldU3Poly_one, inv_one,
        show (1 : ℂ) + 1 + ((qInv : ℂ) - (qInv : ℂ) ^ 2) =
          ((2 + (qInv - qInv ^ 2) : ℝ) : ℂ) by
          push_cast
          ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith),
        show (qInv : ℂ) - (qInv : ℂ) ^ 2 = ((qInv - qInv ^ 2 : ℝ) : ℂ) by
          push_cast
          ring]
      refine le_trans (norm_add_le _ _) ?_
      rw [Complex.norm_real, Real.norm_of_nonneg h_diff0]
      linarith [norm_add_le a a⁻¹]
    | m + 2 =>
      have ha_ne : a ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at ha
        norm_num at ha
      rw [macdonaldU3Poly_add_two, completeHomog2_add_two, mul_inv_cancel₀ ha_ne, one_mul,
        show a ^ (m + 2) + (a⁻¹) ^ (m + 2) + completeHomog2 a a⁻¹ m +
          ((qInv : ℂ) - (qInv : ℂ) ^ 2) * completeHomog2 a a⁻¹ (m + 1) -
          (qInv : ℂ) ^ 3 * completeHomog2 a a⁻¹ m =
          (a ^ (m + 2) + (a⁻¹) ^ (m + 2)) +
            ((qInv - qInv ^ 2 : ℝ) : ℂ) * completeHomog2 a a⁻¹ (m + 1) +
            ((1 - qInv ^ 3 : ℝ) : ℂ) * completeHomog2 a a⁻¹ m by
          push_cast
          ring,
        show macdonaldU3Poly (qInv : ℂ) 1 (m + 2) =
          ((2 + (qInv - qInv ^ 2) * (m + 2 : ℝ) + (1 - qInv ^ 3) * (m + 1 : ℝ) : ℝ) : ℂ) by
          rw [macdonaldU3Poly_add_two, inv_one, completeHomog2_self 1 (m + 2),
            completeHomog2_self 1 (m + 1), completeHomog2_self 1 m]
          push_cast
          ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hb1 : ‖a ^ (m + 2) + (a⁻¹) ^ (m + 2)‖ ≤ 2 := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_pow, norm_pow, ha, ha_inv, one_pow]
        norm_num
      have hb2 : ‖((qInv - qInv ^ 2 : ℝ) : ℂ) * completeHomog2 a a⁻¹ (m + 1)‖ ≤
          (qInv - qInv ^ 2) * (m + 2 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_diff0]
        have hm1 := norm_completeHomog2_le ha.le ha_inv.le (m + 1)
        push_cast at hm1
        exact mul_le_mul_of_nonneg_left (by linarith) h_diff0
      have hb3 : ‖((1 - qInv ^ 3 : ℝ) : ℂ) * completeHomog2 a a⁻¹ m‖ ≤
          (1 - qInv ^ 3) * (m + 1 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_cube1]
        exact mul_le_mul_of_nonneg_left (norm_completeHomog2_le ha.le ha_inv.le m) h_cube1
      exact le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add hb1 hb2))
        hb3)
  unfold macdonaldU3
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left h_poly (norm_nonneg _)

/-- Untempered trivial representation of $\mathrm{U}_3(E/F)$ at $\alpha = q^2$. -/
theorem macdonaldU3_untempered_trivial_eq_one {qInv : ℂ}
    (hq0 : qInv ≠ 0) (hq1 : (qInv ^ 2)⁻¹ ≠ 1) (hqm1 : (qInv ^ 2)⁻¹ ≠ -1)
    (hq3 : 1 + qInv ^ 3 ≠ 0) (k : ℕ) :
    macdonaldU3 qInv (qInv ^ 2)⁻¹ k = 1 := by
  have hq2 : qInv ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have ha : (qInv ^ 2)⁻¹ ≠ 0 := inv_ne_zero hq2
  rw [macdonaldU3_eq_cFunction_sum qInv ha hq1 hqm1 k, inv_inv]
  have hc_anti : harishChandraCU3 qInv (qInv ^ 2) = 0 := by
    unfold harishChandraCU3
    rw [div_self hq2, sub_self, zero_mul, zero_div]
  have hc_dom : harishChandraCU3 qInv (qInv ^ 2)⁻¹ = 1 + qInv ^ 3 := by
    have h_sum := harishChandraCU3_add_inv qInv ha hq1 hqm1
    rw [inv_inv, hc_anti, add_zero] at h_sum
    exact h_sum
  have hq2k : (qInv ^ 2) ^ k ≠ 0 := pow_ne_zero k hq2
  rw [hc_dom, hc_anti, zero_mul, add_zero, inv_pow]
  field_simp [hq3, hq2k]

/-! ### 5. Cartan Shell Volumes, Hecke Recurrence, Untempered Counterexample, and $L$-Ratios -/

/-- Cartan double-coset shell index $V_q(k)$ on $\mathrm{GL}_2(F)$. -/
def gl2CartanShellIndex (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => q ^ k * (q + 1)

/-- Shell $k = 0$ index $V_q(0) = 1$. -/
@[simp] theorem gl2CartanShellIndex_zero (q : ℝ) : gl2CartanShellIndex q 0 = 1 := rfl

/-- Shell $k + 1$ index $V_q(k + 1) = q^k (q + 1)$. -/
@[simp] theorem gl2CartanShellIndex_succ (q : ℝ) (k : ℕ) :
    gl2CartanShellIndex q (k + 1) = q ^ k * (q + 1) := rfl

/-- Uniform positive-shell formula $V_q(k) = q^{k - 1}(q + 1)$ for $k \ge 1$. -/
theorem gl2CartanShellIndex_of_pos (q : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    gl2CartanShellIndex q k = q ^ (k - 1) * (q + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Dyadic Cartan shell witnesses $V_2(0) = 1$, $V_2(1) = 3$, and $V_2(2) = 6$. -/
theorem gl2CartanShellIndex_two :
    gl2CartanShellIndex 2 0 = 1 ∧ gl2CartanShellIndex 2 1 = 3 ∧ gl2CartanShellIndex 2 2 = 6 := by
  norm_num [gl2CartanShellIndex]

/-- Closed-form ball volume $\sum_{j = 0}^k V_q(j)$ in the Bruhat-Tits tree ($q \ne 1$). -/
theorem sum_gl2CartanShellIndex {q : ℝ} (hq : q ≠ 1) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), gl2CartanShellIndex q j) =
      (q ^ (k + 1) + q ^ k - 2) / (q - 1) := by
  have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  induction k with
  | zero =>
    simp only [Finset.sum_range_one, gl2CartanShellIndex_zero, zero_add, pow_one, pow_zero]
    field_simp [hqm1]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, gl2CartanShellIndex_succ]
    field_simp [hqm1]
    ring

/-- Denominator-free two-step Hecke recurrence for `macdonaldGL2` ($k \ge 1$). -/
theorem macdonaldGL2_hecke_step {qHalfInv : ℂ} (hq : 1 + qHalfInv ^ 2 ≠ 0)
    (b₀ b₁ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    qHalfInv * (b₀ + b₁) * macdonaldGL2 qHalfInv b₀ b₁ k =
      macdonaldGL2 qHalfInv b₀ b₁ (k + 1) +
        qHalfInv ^ 2 * (b₀ * b₁) * macdonaldGL2 qHalfInv b₀ b₁ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  match m with
  | 0 =>
    change qHalfInv * (b₀ + b₁) * macdonaldGL2 qHalfInv b₀ b₁ 1 =
      macdonaldGL2 qHalfInv b₀ b₁ 2 +
        qHalfInv ^ 2 * (b₀ * b₁) * macdonaldGL2 qHalfInv b₀ b₁ 0
    rw [macdonaldGL2_one, macdonaldGL2_add_two qHalfInv b₀ b₁ 0, macdonaldGL2_zero hq,
      completeHomog2_two, completeHomog2_zero]
    field_simp [hq]
    ring
  | 1 =>
    change qHalfInv * (b₀ + b₁) * macdonaldGL2 qHalfInv b₀ b₁ 2 =
      macdonaldGL2 qHalfInv b₀ b₁ 3 +
        qHalfInv ^ 2 * (b₀ * b₁) * macdonaldGL2 qHalfInv b₀ b₁ 1
    rw [macdonaldGL2_add_two qHalfInv b₀ b₁ 0, macdonaldGL2_add_two qHalfInv b₀ b₁ 1,
      macdonaldGL2_one, completeHomog2_succ_left b₀ b₁ 2, completeHomog2_two,
      completeHomog2_one, completeHomog2_zero]
    field_simp [hq]
    ring
  | n + 2 =>
    change qHalfInv * (b₀ + b₁) * macdonaldGL2 qHalfInv b₀ b₁ (n + 3) =
      macdonaldGL2 qHalfInv b₀ b₁ (n + 4) +
        qHalfInv ^ 2 * (b₀ * b₁) * macdonaldGL2 qHalfInv b₀ b₁ (n + 2)
    rw [macdonaldGL2_add_two qHalfInv b₀ b₁ (n + 1),
      macdonaldGL2_add_two qHalfInv b₀ b₁ (n + 2),
      macdonaldGL2_add_two qHalfInv b₀ b₁ n]
    have h_hi := add_mul_completeHomog2_succ b₀ b₁ (n + 2)
    have h_lo := add_mul_completeHomog2_succ b₀ b₁ n
    field_simp [hq]
    linear_combination qHalfInv ^ (n + 4) * h_hi - qHalfInv ^ (n + 6) * (b₀ * b₁) * h_lo

/-- **Spherical Hecke Operator Eigenfunction Recursion on $\mathrm{GL}_2(F)$** ($k \ge 1$). -/
theorem macdonaldGL2_hecke_recurrence {qHalfInv : ℂ}
    (hq0 : qHalfInv ≠ 0) (hq : 1 + qHalfInv ^ 2 ≠ 0)
    (b₀ b₁ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ((qHalfInv ^ 2)⁻¹ + 1) * macdonaldGL2 qHalfInv b₀ b₁ 1 *
        macdonaldGL2 qHalfInv b₀ b₁ k =
      (qHalfInv ^ 2)⁻¹ * macdonaldGL2 qHalfInv b₀ b₁ (k + 1) +
        b₀ * b₁ * macdonaldGL2 qHalfInv b₀ b₁ (k - 1) := by
  have hq2 : qHalfInv ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have h_phi1 : ((qHalfInv ^ 2)⁻¹ + 1) * macdonaldGL2 qHalfInv b₀ b₁ 1 =
      (qHalfInv ^ 2)⁻¹ * (qHalfInv * (b₀ + b₁)) := by
    rw [macdonaldGL2_one]
    field_simp [hq0, hq2, hq]
  rw [h_phi1, mul_assoc, macdonaldGL2_hecke_step hq b₀ b₁ hk]
  field_simp [hq2]

/-- Real-$q$ form of the spherical Hecke recursion ($q > 0$, $k \ge 1$). -/
theorem macdonaldGL2_hecke_recurrence_real {q : ℝ} (hq : 0 < q) (b₀ b₁ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ((q : ℂ) + 1) * macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ 1 *
        macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ k =
      (q : ℂ) * macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ (k + 1) +
        b₀ * b₁ * macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ (k - 1) := by
  have h_sqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hr_ne : (((Real.sqrt q)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero h_sqrt_pos.ne')
  have h_sq_inv : ((((Real.sqrt q)⁻¹ : ℝ) : ℂ) ^ 2)⁻¹ = (q : ℂ) := by
    norm_cast
    rw [inv_pow, inv_inv, Real.sq_sqrt hq.le]
  have h_den_ne : (1 : ℂ) + (((Real.sqrt q)⁻¹ : ℝ) : ℂ) ^ 2 ≠ 0 :=
    by exact_mod_cast (by positivity : 0 < 1 + (Real.sqrt q)⁻¹ ^ 2).ne'
  have h_rec := macdonaldGL2_hecke_recurrence hr_ne h_den_ne b₀ b₁ hk
  rwa [h_sq_inv] at h_rec

/-- **Algebraic Untempered Trivial-Representation Identity**: at $(q^{1/2}, q^{-1/2})$,
`macdonaldGL2` equals $1$ across all shells $k \in \mathbb{N}$. -/
theorem macdonaldGL2_inv_self_eq_one {qHalfInv : ℂ}
    (hq0 : qHalfInv ≠ 0) (hq : 1 + qHalfInv ^ 2 ≠ 0) (k : ℕ) :
    macdonaldGL2 qHalfInv qHalfInv⁻¹ qHalfInv k = 1 := by
  have h_pair : ∀ n : ℕ, macdonaldGL2 qHalfInv qHalfInv⁻¹ qHalfInv n = 1 ∧
      macdonaldGL2 qHalfInv qHalfInv⁻¹ qHalfInv (n + 1) = 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨macdonaldGL2_zero hq _ _, ?_⟩
      rw [macdonaldGL2_one]
      field_simp [hq0, hq]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h_step := macdonaldGL2_hecke_step hq qHalfInv⁻¹ qHalfInv (Nat.succ_pos m)
      change qHalfInv * (qHalfInv⁻¹ + qHalfInv) *
          macdonaldGL2 qHalfInv qHalfInv⁻¹ qHalfInv (m + 1) =
        macdonaldGL2 qHalfInv qHalfInv⁻¹ qHalfInv (m + 2) +
          qHalfInv ^ 2 * (qHalfInv⁻¹ * qHalfInv) *
            macdonaldGL2 qHalfInv qHalfInv⁻¹ qHalfInv m at h_step
      rw [ih.1, ih.2, inv_mul_cancel₀ hq0,
        show qHalfInv * (qHalfInv⁻¹ + qHalfInv) = 1 + qHalfInv ^ 2 by field_simp [hq0]] at h_step
      linear_combination -h_step
  exact (h_pair k).1

/-- **Untempered Growth Counterexample (`rpow` Form)**: at $(q^{1/2}, q^{-1/2})$, $\Phi(k) = 1$. -/
theorem macdonaldGL2_untempered_trivial_eq_one {q : ℝ} (hq : 0 < q) (k : ℕ) :
    macdonaldGL2 ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) k = 1 := by
  have hr_ne : ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne'
  have h_inv : ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)⁻¹ := by
    norm_cast
    rw [Real.rpow_neg hq.le, inv_inv]
  have h_den_ne : (1 : ℂ) + ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ^ 2 ≠ 0 :=
    by exact_mod_cast (by positivity : 0 < 1 + (q ^ (-(1 / 2 : ℝ))) ^ 2).ne'
  rw [h_inv]
  exact macdonaldGL2_inv_self_eq_one hr_ne h_den_ne k

/-- Strict decay $\Xi_q(k) < 1$ at every nontrivial Cartan shell $k \ge 1$ when $q > 1$. -/
theorem harishChandraXiGL2_lt_one {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    harishChandraXiGL2 q k < 1 := by
  have hq_pos : 0 < q := by linarith
  let s : ℝ := Real.sqrt q
  have hs_gt : 1 < s := by
    dsimp [s]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hq
  have hs_pos : 0 < s := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h_ind : ∀ n : ℕ, ((n + 1 : ℕ) + 1 : ℝ) * (s ^ 2 - 1) + 2 < (s ^ 2 + 1) * s ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      push_cast
      nlinarith [sq_pos_of_pos (by linarith : 0 < s - 1)]
    | succ l ih =>
      have h_step : (((l + 2 : ℕ) + 1 : ℝ) * (s ^ 2 - 1) + 2) ≤
          s * (((l + 1 : ℕ) + 1 : ℝ) * (s ^ 2 - 1) + 2) := by
        push_cast
        have hs1 : 0 < s - 1 := by linarith
        have hs2 : 0 < s ^ 2 - 1 := by nlinarith
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hs2.le, mul_pos hs1 hs2]
      calc
        (((l + 2 : ℕ) + 1 : ℝ) * (s ^ 2 - 1) + 2)
            ≤ s * (((l + 1 : ℕ) + 1 : ℝ) * (s ^ 2 - 1) + 2) := h_step
        _ < s * ((s ^ 2 + 1) * s ^ (l + 1)) := mul_lt_mul_of_pos_left ih hs_pos
        _ = (s ^ 2 + 1) * s ^ (l + 2) := by ring
  have h_ineq := h_ind m
  rw [Real.sq_sqrt hq_pos.le] at h_ineq
  unfold harishChandraXiGL2
  change s⁻¹ ^ (m + 1) * ((((m + 1 : ℕ) + 1 : ℝ) * (q - 1) + 2) / (q + 1)) < 1
  rw [inv_pow, inv_mul_lt_iff₀ (pow_pos hs_pos (m + 1)), div_lt_iff₀ (by linarith)]
  linarith

/-- **Summability of Harish-Chandra's $\Xi_q(k)$ Across Dominant Cartan Shells** ($q > 1$). -/
theorem summable_harishChandraXiGL2 {q : ℝ} (hq : 1 < q) : Summable (harishChandraXiGL2 q) := by
  have h_sqrt_gt : 1 < Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hq
  let r : ℝ := (Real.sqrt q)⁻¹
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ h_sqrt_gt
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nonneg]
  refine (((summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm).mul_left
    ((q - 1) / (q + 1))).add (summable_geometric_of_lt_one hr_nonneg hr_lt)).congr fun k => ?_
  unfold harishChandraXiGL2
  dsimp [r]
  field_simp [show q + 1 ≠ 0 by linarith]
  ring

/-- Decay at infinity $\lim_{k \to \infty} \Xi_q(k) = 0$ for every $q > 1$. -/
theorem tendsto_harishChandraXiGL2_atTop_zero {q : ℝ} (hq : 1 < q) :
    Tendsto (harishChandraXiGL2 q) atTop (nhds 0) :=
  (summable_harishChandraXiGL2 hq).tendsto_atTop_zero

/-- **Unconditional $L^1$-Summability of Tempered Spherical Functions on the GGP Torus**. -/
theorem summable_norm_macdonaldGL2Diag_of_tempered {q : ℝ} (hq : 1 < q)
    {b₀ b₁ : ℂ} (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    Summable (fun n : ℤ =>
      ‖macdonaldGL2Diag (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ n‖) := by
  have h_xi := summable_harishChandraXiGL2 hq
  have h_pos_ray : Summable (fun k : ℕ =>
      ‖macdonaldGL2Diag (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ (Int.ofNat k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa using norm_macdonaldGL2Diag_le_xi hq hb₀ hb₁ (k : ℤ)) h_xi
  have h_neg_ray : Summable (fun k : ℕ =>
      ‖macdonaldGL2Diag (((Real.sqrt q)⁻¹ : ℝ) : ℂ) b₀ b₁ (Int.negSucc k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa [Int.natAbs_negSucc] using
        norm_macdonaldGL2Diag_le_xi hq hb₀ hb₁ (Int.negSucc k))
      ((summable_nat_add_iff 1).mpr h_xi)
  refine (HasSum.int_rec h_pos_ray.hasSum h_neg_ray.hasSum).summable.congr fun n => ?_
  cases n
  · rfl
  · rfl

/-- **Sharpness of the Tempered Hypothesis**: non-summability at $(q^{1/2}, q^{-1/2})$. -/
theorem not_summable_norm_macdonaldGL2_untempered_trivial {q : ℝ} (hq : 0 < q) :
    ¬ Summable (fun k : ℕ =>
      ‖macdonaldGL2 ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) k‖) := by
  intro h_sum
  have h_zero := h_sum.tendsto_atTop_zero
  rw [show (fun k : ℕ =>
      ‖macdonaldGL2 ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) k‖) = fun _ => (1 : ℝ) from
      funext (fun k => by rw [macdonaldGL2_untempered_trivial_eq_one hq k, norm_one])] at h_zero
  have h_eq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h_zero
  norm_num at h_eq

/-- Cauchy-product series $\sum_{n = 0}^\infty h_n(x_0, x_1) = (1 - x_0)^{-1}(1 - x_1)^{-1}$. -/
theorem hasSum_completeHomog2 {x₀ x₁ : ℂ} (hx₀ : ‖x₀‖ < 1) (hx₁ : ‖x₁‖ < 1) :
    HasSum (fun n : ℕ => completeHomog2 x₀ x₁ n) ((1 - x₀)⁻¹ * (1 - x₁)⁻¹) := by
  have hs₀ : HasSum (fun i : ℕ => x₀ ^ i) (1 - x₀)⁻¹ := hasSum_geometric_of_norm_lt_one hx₀
  have hs₁ : HasSum (fun j : ℕ => x₁ ^ j) (1 - x₁)⁻¹ := hasSum_geometric_of_norm_lt_one hx₁
  have h_abs₀ : Summable (fun i : ℕ => ‖x₀ ^ i‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x₀) hx₀
  have h_abs₁ : Summable (fun j : ℕ => ‖x₁ ^ j‖) := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x₁) hx₁
  have h_prod := hasSum_sum_range_mul_of_summable_norm h_abs₀ h_abs₁
  rw [hs₀.tsum_eq, hs₁.tsum_eq] at h_prod
  simpa only [completeHomog2] using h_prod

/-- **Unilateral Satake Generating Series of `macdonaldGL2`**. -/
theorem hasSum_macdonaldGL2_mul_pow {qHalfInv b₀ b₁ t : ℂ} (hq : 1 + qHalfInv ^ 2 ≠ 0)
    (hx₀ : ‖qHalfInv * t * b₀‖ < 1) (hx₁ : ‖qHalfInv * t * b₁‖ < 1) :
    HasSum (fun k : ℕ => macdonaldGL2 qHalfInv b₀ b₁ k * t ^ k)
      ((1 - qHalfInv ^ 3 * (b₀ + b₁) / (1 + qHalfInv ^ 2) * t) /
        ((1 - qHalfInv * b₀ * t) * (1 - qHalfInv * b₁ * t))) := by
  let x₀ : ℂ := qHalfInv * t * b₀
  let x₁ : ℂ := qHalfInv * t * b₁
  change ‖x₀‖ < 1 at hx₀
  change ‖x₁‖ < 1 at hx₁
  have h_not_one : ∀ {z : ℂ}, ‖z‖ < 1 → 1 - z ≠ 0 := fun hz h0 => by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hz
    exact lt_irrefl 1 hz
  have h_x0_ne : 1 - x₀ ≠ 0 := h_not_one hx₀
  have h_x1_ne : 1 - x₁ ≠ 0 := h_not_one hx₁
  have h_cauchy := hasSum_completeHomog2 hx₀ hx₁
  have h_shift_h : HasSum (fun k : ℕ => completeHomog2 x₀ x₁ (k + 2))
      ((1 - x₀)⁻¹ * (1 - x₁)⁻¹ - (1 + (x₀ + x₁))) := by
    simpa [Finset.sum_range_succ, Finset.sum_range_one, completeHomog2_zero, completeHomog2_one]
      using (hasSum_nat_add_iff' (f := fun n => completeHomog2 x₀ x₁ n) 2).mpr h_cauchy
  have h_tail : HasSum (fun k : ℕ => macdonaldGL2 qHalfInv b₀ b₁ (k + 2) * t ^ (k + 2))
      ((1 + qHalfInv ^ 2)⁻¹ * (((1 - x₀)⁻¹ * (1 - x₁)⁻¹ - (1 + (x₀ + x₁))) -
        qHalfInv ^ 2 * (x₀ * x₁) * ((1 - x₀)⁻¹ * (1 - x₁)⁻¹))) := by
    refine ((h_shift_h.sub (h_cauchy.mul_left (qHalfInv ^ 2 * (x₀ * x₁)))).mul_left
      (1 + qHalfInv ^ 2)⁻¹).congr_fun fun k => ?_
    rw [macdonaldGL2_add_two,
      show completeHomog2 x₀ x₁ (k + 2) = (qHalfInv * t) ^ (k + 2) * completeHomog2 b₀ b₁ (k + 2)
        from completeHomog2_mul (qHalfInv * t) b₀ b₁ (k + 2),
      show completeHomog2 x₀ x₁ k = (qHalfInv * t) ^ k * completeHomog2 b₀ b₁ k
        from completeHomog2_mul (qHalfInv * t) b₀ b₁ k]
    dsimp [x₀, x₁]
    field_simp [hq]
    ring
  rw [← hasSum_nat_add_iff' 2]
  have h_eq_val : ((1 - qHalfInv ^ 3 * (b₀ + b₁) / (1 + qHalfInv ^ 2) * t) /
      ((1 - qHalfInv * b₀ * t) * (1 - qHalfInv * b₁ * t))) -
      ∑ i ∈ Finset.range 2, macdonaldGL2 qHalfInv b₀ b₁ i * t ^ i =
      (1 + qHalfInv ^ 2)⁻¹ * (((1 - x₀)⁻¹ * (1 - x₁)⁻¹ - (1 + (x₀ + x₁))) -
        qHalfInv ^ 2 * (x₀ * x₁) * ((1 - x₀)⁻¹ * (1 - x₁)⁻¹)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one,
      macdonaldGL2_zero hq, macdonaldGL2_one]
    have h_rx0 : qHalfInv * b₀ * t = x₀ := by
      dsimp [x₀]
      ring
    have h_rx1 : qHalfInv * b₁ * t = x₁ := by
      dsimp [x₁]
      ring
    have h_sum_x : qHalfInv ^ 3 * (b₀ + b₁) / (1 + qHalfInv ^ 2) * t =
        qHalfInv ^ 2 * (x₀ + x₁) / (1 + qHalfInv ^ 2) := by
      dsimp [x₀, x₁]
      ring
    have h_term1 : qHalfInv / (1 + qHalfInv ^ 2) * (b₀ + b₁) * t =
        (x₀ + x₁) / (1 + qHalfInv ^ 2) := by
      dsimp [x₀, x₁]
      ring
    rw [h_rx0, h_rx1, h_sum_x, h_term1]
    field_simp [hq, h_x0_ne, h_x1_ne]
    ring
  rwa [h_eq_val]

end ClassicalGroups.UnramifiedBesselRatio.MacdonaldSphericalFormula
