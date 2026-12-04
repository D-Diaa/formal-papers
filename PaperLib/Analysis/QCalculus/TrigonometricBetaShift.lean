module

public import PaperLib.Analysis.QCalculus.TrigonometricBetaKernel

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected

/-!
# Contiguous Shift Relations and Analytic Continuation for the $S^2 \times S^1$ Beta Kernel

This module proves the downward and upward three-term contiguous shift identities for the
desingularized $S^2 \times S^1$ trigonometric beta integral and its closed-form product,
connectedness of open complex annuli, four-step one-variable analytic continuation from the
square-root balanced region $\sqrt{\lVert q \rVert} < \lVert \prod_j a_j \rVert$ to the full
balanced domain $\lVert q \rVert < \lVert \prod_j a_j \rVert$, and the inductive reduction of the
general-flux identity to the zero-sum flux case $\sum_i u_i = 0$. All results are proved under
standard Lean axioms.

## Main declarations

* Single-factor shifts: `QCalculus.trigBetaFactor_shift_sub_one`,
  `QCalculus.trigBetaFactor_shift_add_one`.
* Downward and upward kernel and three-term contiguous relations:
  `QCalculus.trigBetaKernel_shift_down`, `QCalculus.trigBetaLHS_threeTerm_down`,
  `QCalculus.trigBetaDesingRHS_threeTerm_down`, `QCalculus.trigBetaKernel_shift_up`,
  `QCalculus.trigBetaLHS_threeTerm_up`, `QCalculus.trigBetaDesingRHS_threeTerm_up`.
* Annulus connectedness and analytic continuation: `QCalculus.isPreconnected_annulus`,
  `QCalculus.trigBetaLHS_eq_desingRHS_of_sqrt_balanced`.
* Reduction to zero total flux: `QCalculus.trigBetaLHS_eq_desingRHS_of_sum_zero`.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace QCalculus

/-! ### Single-Factor Shift Identities -/

section FactorShifts

/-- Downward shift identity for `QCalculus.trigBetaFactor`:
$F_{q, m - 1}(q^{1/2} w) = (1 - (q^{1/2})^m / w) F_{q, m}(w)$ whenever
$(q^{1/2})^{|m|} w \ne 1$. -/
theorem trigBetaFactor_shift_sub_one {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0)
    (m : ℤ) (hw1 : (q ^ (1 / 2 : ℂ)) ^ m.natAbs * w ≠ 1) :
    trigBetaFactor q (m - 1) (q ^ (1 / 2 : ℂ) * w) =
      (1 - (q ^ (1 / 2 : ℂ)) ^ m / w) * trigBetaFactor q m w := by
  rw [trigBetaFactor_apply, trigBetaFactor_apply]
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hs2 : s ^ 2 = q := cpow_half_sq_nat q
  rcases lt_or_ge 0 m with hm | hm
  · set k : ℕ := (m - 1).toNat
    have hk : (k : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
    rw [Int.toNat_eq_zero.mpr (by omega), Int.toNat_eq_zero.mpr (by omega),
      show (m - 1).natAbs = k by omega, show m.natAbs = k + 1 by omega,
      pow_zero, pow_zero, one_mul, one_mul, show m = (k + 1 : ℕ) by omega, zpow_natCast,
      show q * s ^ k / (s * w) = s ^ (k + 1) / w by
        rw [← hs2, pow_succ']; field_simp [hs0, hw]; ring,
      show s ^ k * (s * w) = s ^ (k + 1) * w by rw [pow_succ]; ring,
      TauCeti.qPochhammerInf_eq_mul_shift hq1 (s ^ (k + 1) / w),
      show s ^ (k + 1) / w * q = q * s ^ (k + 1) / w by ring, mul_div_assoc]
  · set k : ℕ := (-m).toNat
    have hk : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have habs2 : m.natAbs = k := by omega
    have h1sub : 1 - s ^ k * w ≠ 0 := sub_ne_zero.mpr (by simpa [habs2, s] using hw1.symm)
    rw [show (-(m - 1)).toNat = k + 1 by omega, show (m - 1).natAbs = k + 1 by omega, habs2,
      show m = -(k : ℤ) by omega,
      show q * s ^ (k + 1) / (s * w) = q * s ^ k / w by rw [pow_succ]; field_simp [hs0, hw],
      show s ^ (k + 1) * (s * w) = s ^ k * w * q by rw [pow_succ, ← hs2]; ring,
      show -s / (s * w) = -(1 : ℂ) / w by field_simp [hs0, hw]]
    have hpre : (-(1 : ℂ) / w) ^ (k + 1) =
        (1 - s ^ (-(k : ℤ)) / w) * (-s / w) ^ k / (1 - s ^ k * w) := by
      have hsk : s ^ k ≠ 0 := pow_ne_zero k hs0
      rw [zpow_neg, zpow_natCast, div_pow, div_pow, pow_succ,
        show (-s) ^ k = (-1 : ℂ) ^ k * s ^ k by rw [← mul_pow]; ring]
      field_simp [hw, hsk, h1sub]; ring
    rw [hpre, TauCeti.qPochhammerInf_eq_mul_shift hq1 (s ^ k * w)]
    field_simp [h1sub]

/-- Upward shift identity for `QCalculus.trigBetaFactor`:
$F_{q, m + 1}(q^{1/2} w) = (1 - (q^{1/2})^m w) F_{q, m}(w)$ whenever
$(q^{1/2})^{|m|} w \ne 1$. -/
theorem trigBetaFactor_shift_add_one {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0)
    (m : ℤ) (hw1 : (q ^ (1 / 2 : ℂ)) ^ m.natAbs * w ≠ 1) :
    trigBetaFactor q (m + 1) (q ^ (1 / 2 : ℂ) * w) =
      (1 - (q ^ (1 / 2 : ℂ)) ^ m * w) * trigBetaFactor q m w := by
  rw [trigBetaFactor_apply, trigBetaFactor_apply]
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hs2 : s ^ 2 = q := cpow_half_sq_nat q
  rcases le_or_gt 0 m with hm | hm
  · set k : ℕ := m.natAbs
    have h1sub : 1 - s ^ k * w ≠ 0 := sub_ne_zero.mpr (by simpa [k, s] using hw1.symm)
    rw [Int.toNat_eq_zero.mpr (by omega), Int.toNat_eq_zero.mpr (by omega),
      show (m + 1).natAbs = k + 1 by omega, pow_zero, pow_zero, one_mul, one_mul,
      show m = (k : ℤ) from (Int.natAbs_of_nonneg hm).symm, zpow_natCast,
      show q * s ^ (k + 1) / (s * w) = q * s ^ k / w by rw [pow_succ]; field_simp [hs0, hw],
      show s ^ (k + 1) * (s * w) = s ^ k * w * q by rw [pow_succ, ← hs2]; ring,
      TauCeti.qPochhammerInf_eq_mul_shift hq1 (s ^ k * w),
      ← mul_div_assoc, mul_div_mul_left _ _ h1sub]
  · set k : ℕ := (-(m + 1)).toNat
    have hk : (k : ℤ) = -(m + 1) := Int.toNat_of_nonneg (by omega)
    rw [show (-m).toNat = k + 1 by omega, show (m + 1).natAbs = k by omega,
      show m.natAbs = k + 1 by omega, show m = -((k + 1 : ℕ) : ℤ) by omega,
      show q * s ^ k / (s * w) = s ^ (k + 1) / w by
        rw [← hs2, pow_succ']; field_simp [hs0, hw]; ring,
      show s ^ k * (s * w) = s ^ (k + 1) * w by rw [pow_succ]; ring,
      show -s / (s * w) = -(1 : ℂ) / w by field_simp [hs0, hw]]
    have hpre : (-(1 : ℂ) / w) ^ k * (1 - s ^ (k + 1) / w) =
        (1 - s ^ (-((k + 1 : ℕ) : ℤ)) * w) * (-s / w) ^ (k + 1) := by
      have hsk : s ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hs0
      rw [zpow_neg, zpow_natCast, div_pow, div_pow,
        show (-s) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) * s ^ (k + 1) by rw [← mul_pow]; ring,
        pow_succ (-1 : ℂ), pow_succ w]
      field_simp [hw, hsk]; ring
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (s ^ (k + 1) / w),
      show s ^ (k + 1) / w * q = q * s ^ (k + 1) / w by ring,
      mul_div_assoc, ← mul_assoc, hpre, mul_assoc]

end FactorShifts

/-! ### Three-Term Contiguous Shift Identities -/

section ContiguousShifts

private lemma norm_s_mul_lt_one {q w : ℂ} (hq1 : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    ‖q ^ (1 / 2 : ℂ) * w‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg w) (norm_cpow_half_lt_one hq1).le).trans_lt hw

private lemma prod_update_shift (a : Fin 4 → ℂ) (j : Fin 4) (c : ℂ) :
    ∏ i : Fin 4, Function.update a j (c * a j) i = c * ∏ i : Fin 4, a i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Finset.prod_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ a,
    mul_assoc, Finset.mul_prod_erase Finset.univ a (Finset.mem_univ j)]

private lemma sum_update_sub_one (u : Fin 4 → ℤ) (j : Fin 4) :
    ∑ i : Fin 4, Function.update u j (u j - 1) i = (∑ i : Fin 4, u i) - 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ u,
    sub_add_eq_add_sub, Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)]

private lemma sum_update_add_one (u : Fin 4 → ℤ) (j : Fin 4) :
    ∑ i : Fin 4, Function.update u j (u j + 1) i = (∑ i : Fin 4, u i) + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ u,
    add_right_comm, Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)]

private lemma s_pow_mul_ne_one_of_norm_lt_one {q w : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ)
    (hw : ‖w‖ < 1) : (q ^ (1 / 2 : ℂ)) ^ n * w ≠ 1 := fun h ↦ by
  have h1 : ‖(q ^ (1 / 2 : ℂ)) ^ n * w‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg w)
      (pow_le_one₀ (norm_nonneg _) (norm_cpow_half_lt_one hq1).le)).trans_lt hw
  rw [h, norm_one] at h1; exact lt_irrefl 1 h1

private lemma norm_prod_fin4_lt_one {a : Fin 4 → ℂ} (ha : ∀ j : Fin 4, ‖a j‖ < 1) :
    ‖∏ j : Fin 4, a j‖ < 1 := by
  rw [norm_prod, Fin.prod_univ_four]
  have h01 : ‖a 0‖ * ‖a 1‖ < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) (ha 1).le).trans_lt (ha 0)
  have h012 : ‖a 0‖ * ‖a 1‖ * ‖a 2‖ < 1 :=
    (mul_le_of_le_one_right (by positivity) (ha 2).le).trans_lt h01
  exact (mul_le_of_le_one_right (by positivity) (ha 3).le).trans_lt h012

private lemma norm_s_lt_norm_prod {q : ℂ} {a : Fin 4 → ℂ}
    (hbal : ‖q‖ < ‖q ^ (1 / 2 : ℂ) * ∏ j : Fin 4, a j‖) :
    ‖q ^ (1 / 2 : ℂ)‖ < ‖∏ j : Fin 4, a j‖ := by
  have h1 : ‖q ^ (1 / 2 : ℂ)‖ * ‖q ^ (1 / 2 : ℂ)‖ < ‖q ^ (1 / 2 : ℂ)‖ * ‖∏ j : Fin 4, a j‖ := by
    rw [← norm_mul, ← sq, cpow_half_sq_nat, ← norm_mul]; exact hbal
  exact lt_of_mul_lt_mul_left h1 (norm_nonneg _)

/-- Downward kernel shift identity: replacing $(a_j, u_j) \mapsto (q^{1/2} a_j, u_j - 1)$
multiplies `QCalculus.trigBetaKernel` by
$(1 - (q^{1/2})^{u_j + y}/(a_j z))(1 - (q^{1/2})^{u_j - y} z/a_j)$. -/
theorem trigBetaKernel_shift_down {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (j : Fin 4) (ha0 : a j ≠ 0) (y : ℤ) {z : ℂ} (hz : z ≠ 0)
    (h1 : (q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs * (a j * z) ≠ 1)
    (h2 : (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * (a j / z) ≠ 1) :
    trigBetaKernel q (Function.update a j (q ^ (1 / 2 : ℂ) * a j))
        (Function.update u j (u j - 1)) y z =
      (1 - (q ^ (1 / 2 : ℂ)) ^ (u j + y) / (a j * z)) *
        (1 - (q ^ (1 / 2 : ℂ)) ^ (u j - y) * z / a j) *
        trigBetaKernel q a u y z := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  rw [trigBetaKernel_apply, trigBetaKernel_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)],
    show u j - 1 + y = (u j + y) - 1 by ring, show u j - 1 - y = (u j - y) - 1 by ring,
    mul_assoc s (a j) z, mul_div_assoc s (a j) z,
    trigBetaFactor_shift_sub_one hq0 hq1 (mul_ne_zero ha0 hz) (u j + y) h1,
    trigBetaFactor_shift_sub_one hq0 hq1 (div_ne_zero ha0 hz) (u j - y) h2,
    div_div_eq_mul_div]
  ring

/-- Upward kernel shift identity: replacing $(a_j, u_j) \mapsto (q^{1/2} a_j, u_j + 1)$
multiplies `QCalculus.trigBetaKernel` by
$(1 - (q^{1/2})^{u_j + y} a_j z)(1 - (q^{1/2})^{u_j - y} a_j / z)$. -/
theorem trigBetaKernel_shift_up {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (j : Fin 4) (ha0 : a j ≠ 0) (y : ℤ) {z : ℂ} (hz : z ≠ 0)
    (h1 : (q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs * (a j * z) ≠ 1)
    (h2 : (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * (a j / z) ≠ 1) :
    trigBetaKernel q (Function.update a j (q ^ (1 / 2 : ℂ) * a j))
        (Function.update u j (u j + 1)) y z =
      (1 - (q ^ (1 / 2 : ℂ)) ^ (u j + y) * a j * z) *
        (1 - (q ^ (1 / 2 : ℂ)) ^ (u j - y) * a j / z) *
        trigBetaKernel q a u y z := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  rw [trigBetaKernel_apply, trigBetaKernel_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)],
    show u j + 1 + y = (u j + y) + 1 by ring, show u j + 1 - y = (u j - y) + 1 by ring,
    mul_assoc s (a j) z, mul_div_assoc s (a j) z,
    trigBetaFactor_shift_add_one hq0 hq1 (mul_ne_zero ha0 hz) (u j + y) h1,
    trigBetaFactor_shift_add_one hq0 hq1 (div_ne_zero ha0 hz) (u j - y) h2,
    ← mul_assoc, ← mul_div_assoc]
  ring

private lemma shifted_hyp {q : ℂ} {a : Fin 4 → ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖q ^ (1 / 2 : ℂ) * ∏ j : Fin 4, a j‖) (j : Fin 4) :
    (∀ k : Fin 4, ‖Function.update a j (q ^ (1 / 2 : ℂ) * a j) k‖ < 1) ∧
    (∀ k : Fin 4, Function.update a j (q ^ (1 / 2 : ℂ) * a j) k ≠ 0) ∧
    ‖q‖ < ‖∏ k : Fin 4, Function.update a j (q ^ (1 / 2 : ℂ) * a j) k‖ :=
  ⟨fun k ↦ by by_cases hkj : k = j
              · subst hkj; simpa using norm_s_mul_lt_one hq1 (ha k)
              · rw [Function.update_of_ne hkj]; exact ha k,
   fun k ↦ by by_cases hkj : k = j
              · subst hkj; simpa using mul_ne_zero (cpow_half_ne_zero hq0) (ha0 k)
              · rw [Function.update_of_ne hkj]; exact ha0 k,
   by rw [prod_update_shift]; exact hbal⟩

/-- Three-term downward contiguous relation for `QCalculus.trigBetaLHS`: with
$\tilde b_j = a_j (q^{1/2})^{-u_j}$,
$\tilde b_0 L(a^{(0)}, u^{\downarrow 0}) - \tilde b_1 L(a^{(1)}, u^{\downarrow 1})
= (\tilde b_0 - \tilde b_1)(1 - (\tilde b_0 \tilde b_1)^{-1}) L(a, u)$. -/
theorem trigBetaLHS_threeTerm_down {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖q ^ (1 / 2 : ℂ) * ∏ j : Fin 4, a j‖) :
    let s : ℂ := q ^ (1 / 2 : ℂ)
    let bt : Fin 4 → ℂ := fun j ↦ a j * s ^ (-u j)
    bt 0 * trigBetaLHS q (Function.update a 0 (s * a 0)) (Function.update u 0 (u 0 - 1)) -
      bt 1 * trigBetaLHS q (Function.update a 1 (s * a 1)) (Function.update u 1 (u 1 - 1)) =
    (bt 0 - bt 1) * (1 - (bt 0 * bt 1)⁻¹) * trigBetaLHS q a u := by
  intro s bt
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hbt0 : ∀ j : Fin 4, bt j ≠ 0 := fun j ↦ mul_ne_zero (ha0 j) (zpow_ne_zero _ hs0)
  have hsh0 := shifted_hyp hq0 hq1 ha ha0 hbal 0
  have hsh1 := shifted_hyp hq0 hq1 ha ha0 hbal 1
  have hterm : ∀ y : ℤ,
      bt 0 * trigBetaKernelTerm q (Function.update a 0 (s * a 0))
          (Function.update u 0 (u 0 - 1)) y -
        bt 1 * trigBetaKernelTerm q (Function.update a 1 (s * a 1))
          (Function.update u 1 (u 1 - 1)) y =
      (bt 0 - bt 1) * (1 - (bt 0 * bt 1)⁻¹) * trigBetaKernelTerm q a u y := fun y ↦ by
    rw [trigBetaKernelTerm_def, trigBetaKernelTerm_def, trigBetaKernelTerm_def]
    have hi0 := (continuousOn_const.mul (continuousOn_trigBetaKernel_sphere
      (u := Function.update u 0 (u 0 - 1)) hq0 hq1 hsh0.1 hsh0.2.1 y)).circleIntegrable
      zero_le_one (f := fun z ↦ bt 0 * _)
    have hi1 := (continuousOn_const.mul (continuousOn_trigBetaKernel_sphere
      (u := Function.update u 1 (u 1 - 1)) hq0 hq1 hsh1.1 hsh1.2.1 y)).circleIntegrable
      zero_le_one (f := fun z ↦ bt 1 * _)
    rw [mul_left_comm (bt 0), mul_left_comm (bt 1), ← mul_sub,
      mul_left_comm ((bt 0 - bt 1) * _)]
    congr 1
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hi0 hi1]
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hsh : ∀ j : Fin 4,
        trigBetaKernel q (Function.update a j (s * a j)) (Function.update u j (u j - 1)) y z =
          (1 - s ^ (u j + y) / (a j * z)) * (1 - s ^ (u j - y) * z / a j) *
            trigBetaKernel q a u y z := fun j ↦
      trigBetaKernel_shift_down hq0 hq1 j (ha0 j) y hz0
        (s_pow_mul_ne_one_of_norm_lt_one hq1 _ (by rw [norm_mul, hz1, mul_one]; exact ha j))
        (s_pow_mul_ne_one_of_norm_lt_one hq1 _ (by rw [norm_div, hz1, div_one]; exact ha j))
    rw [hsh 0, hsh 1]
    have hexp : ∀ j : Fin 4,
        bt j * ((1 - s ^ (u j + y) / (a j * z)) * (1 - s ^ (u j - y) * z / a j)) =
          bt j + (bt j)⁻¹ - (s ^ y / z + s ^ (-y) * z) := fun j ↦ by
      have h1 : s ^ (u j + y) / (a j * z) = (bt j)⁻¹ * (s ^ y / z) := by
        simp only [bt, mul_inv, ← zpow_neg, neg_neg, zpow_add₀ hs0]; field_simp [ha0 j, hz0]
      have h2 : s ^ (u j - y) * z / a j = (bt j)⁻¹ * (s ^ (-y) * z) := by
        simp only [bt, mul_inv, ← zpow_neg, neg_neg, sub_eq_add_neg, zpow_add₀ hs0]
        field_simp [ha0 j]
      have hsy : s ^ y * s ^ (-y) = 1 := by rw [← zpow_add₀ hs0, add_neg_cancel, zpow_zero]
      have hbtj := hbt0 j
      rw [h1, h2]
      calc bt j * ((1 - (bt j)⁻¹ * (s ^ y / z)) * (1 - (bt j)⁻¹ * (s ^ (-y) * z)))
          = bt j + (bt j)⁻¹ * (s ^ y * s ^ (-y) * (z / z)) - (s ^ y / z + s ^ (-y) * z) := by
            field_simp [hbtj, hz0]; ring
        _ = bt j + (bt j)⁻¹ - (s ^ y / z + s ^ (-y) * z) := by
            rw [hsy, div_self hz0, mul_one, mul_one]
    have hdiff : bt 0 * ((1 - s ^ (u 0 + y) / (a 0 * z)) * (1 - s ^ (u 0 - y) * z / a 0)) -
        bt 1 * ((1 - s ^ (u 1 + y) / (a 1 * z)) * (1 - s ^ (u 1 - y) * z / a 1)) =
        (bt 0 - bt 1) * (1 - (bt 0 * bt 1)⁻¹) := by
      rw [hexp 0, hexp 1]; have h0 := hbt0 0; have h1 := hbt0 1; field_simp [h0, h1]; ring
    linear_combination z⁻¹ * trigBetaKernel q a u y z * hdiff
  rw [trigBetaLHS_def, trigBetaLHS_def, trigBetaLHS_def,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_trigBetaKernelTerm hq0 hq1 hsh0.1 hsh0.2.1 hsh0.2.2).mul_left (bt 0)).tsum_sub
      ((summable_trigBetaKernelTerm hq0 hq1 hsh1.1 hsh1.2.1 hsh1.2.2).mul_left (bt 1))]
  exact tsum_congr hterm

/-- Three-term upward contiguous relation for `QCalculus.trigBetaLHS`: with
$b_j = a_j (q^{1/2})^{u_j}$,
$b_0^{-1} L(a^{(0)}, u^{\uparrow 0}) - b_1^{-1} L(a^{(1)}, u^{\uparrow 1})
= (b_0^{-1} - b_1^{-1})(1 - b_0 b_1) L(a, u)$. -/
theorem trigBetaLHS_threeTerm_up {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖q ^ (1 / 2 : ℂ) * ∏ j : Fin 4, a j‖) :
    let s : ℂ := q ^ (1 / 2 : ℂ)
    let b : Fin 4 → ℂ := fun j ↦ a j * s ^ (u j)
    (b 0)⁻¹ * trigBetaLHS q (Function.update a 0 (s * a 0)) (Function.update u 0 (u 0 + 1)) -
      (b 1)⁻¹ * trigBetaLHS q (Function.update a 1 (s * a 1)) (Function.update u 1 (u 1 + 1)) =
    ((b 0)⁻¹ - (b 1)⁻¹) * (1 - b 0 * b 1) * trigBetaLHS q a u := by
  intro s b
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hb0 : ∀ j : Fin 4, b j ≠ 0 := fun j ↦ mul_ne_zero (ha0 j) (zpow_ne_zero _ hs0)
  have hsh0 := shifted_hyp hq0 hq1 ha ha0 hbal 0
  have hsh1 := shifted_hyp hq0 hq1 ha ha0 hbal 1
  have hterm : ∀ y : ℤ,
      (b 0)⁻¹ * trigBetaKernelTerm q (Function.update a 0 (s * a 0))
          (Function.update u 0 (u 0 + 1)) y -
        (b 1)⁻¹ * trigBetaKernelTerm q (Function.update a 1 (s * a 1))
          (Function.update u 1 (u 1 + 1)) y =
      ((b 0)⁻¹ - (b 1)⁻¹) * (1 - b 0 * b 1) * trigBetaKernelTerm q a u y := fun y ↦ by
    rw [trigBetaKernelTerm_def, trigBetaKernelTerm_def, trigBetaKernelTerm_def]
    have hi0 := (continuousOn_const.mul (continuousOn_trigBetaKernel_sphere
      (u := Function.update u 0 (u 0 + 1)) hq0 hq1 hsh0.1 hsh0.2.1 y)).circleIntegrable
      zero_le_one (f := fun z ↦ (b 0)⁻¹ * _)
    have hi1 := (continuousOn_const.mul (continuousOn_trigBetaKernel_sphere
      (u := Function.update u 1 (u 1 + 1)) hq0 hq1 hsh1.1 hsh1.2.1 y)).circleIntegrable
      zero_le_one (f := fun z ↦ (b 1)⁻¹ * _)
    rw [mul_left_comm (b 0)⁻¹, mul_left_comm (b 1)⁻¹, ← mul_sub,
      mul_left_comm (((b 0)⁻¹ - (b 1)⁻¹) * _)]
    congr 1
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hi0 hi1]
    refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hsh : ∀ j : Fin 4,
        trigBetaKernel q (Function.update a j (s * a j)) (Function.update u j (u j + 1)) y z =
          (1 - s ^ (u j + y) * a j * z) * (1 - s ^ (u j - y) * a j / z) *
            trigBetaKernel q a u y z := fun j ↦
      trigBetaKernel_shift_up hq0 hq1 j (ha0 j) y hz0
        (s_pow_mul_ne_one_of_norm_lt_one hq1 _ (by rw [norm_mul, hz1, mul_one]; exact ha j))
        (s_pow_mul_ne_one_of_norm_lt_one hq1 _ (by rw [norm_div, hz1, div_one]; exact ha j))
    rw [hsh 0, hsh 1]
    have hexp : ∀ j : Fin 4,
        (b j)⁻¹ * ((1 - s ^ (u j + y) * a j * z) * (1 - s ^ (u j - y) * a j / z)) =
          (b j)⁻¹ + b j - (s ^ y * z + s ^ (-y) / z) := fun j ↦ by
      have h1 : s ^ (u j + y) * a j * z = b j * (s ^ y * z) := by
        simp only [b, zpow_add₀ hs0]; ring
      have h2 : s ^ (u j - y) * a j / z = b j * (s ^ (-y) / z) := by
        simp only [b, sub_eq_add_neg, zpow_add₀ hs0]; ring
      have hsy : s ^ y * s ^ (-y) = 1 := by rw [← zpow_add₀ hs0, add_neg_cancel, zpow_zero]
      have hbj := hb0 j
      rw [h1, h2]
      calc (b j)⁻¹ * ((1 - b j * (s ^ y * z)) * (1 - b j * (s ^ (-y) / z)))
          = (b j)⁻¹ + b j * (s ^ y * s ^ (-y) * (z / z)) - (s ^ y * z + s ^ (-y) / z) := by
            field_simp [hbj, hz0]; ring
        _ = (b j)⁻¹ + b j - (s ^ y * z + s ^ (-y) / z) := by
            rw [hsy, div_self hz0, mul_one, mul_one]
    have hdiff : (b 0)⁻¹ * ((1 - s ^ (u 0 + y) * a 0 * z) * (1 - s ^ (u 0 - y) * a 0 / z)) -
        (b 1)⁻¹ * ((1 - s ^ (u 1 + y) * a 1 * z) * (1 - s ^ (u 1 - y) * a 1 / z)) =
        ((b 0)⁻¹ - (b 1)⁻¹) * (1 - b 0 * b 1) := by
      rw [hexp 0, hexp 1]; have h0 := hb0 0; have h1 := hb0 1; field_simp [h0, h1]; ring
    linear_combination z⁻¹ * trigBetaKernel q a u y z * hdiff
  rw [trigBetaLHS_def, trigBetaLHS_def, trigBetaLHS_def,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_trigBetaKernelTerm hq0 hq1 hsh0.1 hsh0.2.1 hsh0.2.2).mul_left (b 0)⁻¹).tsum_sub
      ((summable_trigBetaKernelTerm hq0 hq1 hsh1.1 hsh1.2.1 hsh1.2.2).mul_left (b 1)⁻¹)]
  exact tsum_congr hterm

private lemma rhs_prefactor_eq_inv {q A : ℂ} {S : ℤ} (hq0 : q ≠ 0) (hA0 : A ≠ 0) :
    (-A / q ^ (1 / 2 : ℂ)) ^ (-S).toNat *
      (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ S.natAbs * A) q /
        TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ S.natAbs / A) q) =
    (trigBetaFactor q S A)⁻¹ := by
  have hs0 : q ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hq0
  rw [trigBetaFactor_apply, mul_inv, inv_div, ← inv_pow]
  congr 2; field_simp [hs0, hA0]

private lemma prod_Ioi_shift_ratio {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ i : Fin 4, ‖a i‖ < 1) (ha0 : ∀ i : Fin 4, a i ≠ 0)
    (j : Fin 4) (δ : ℤ) (hδ : δ = -1 ∨ δ = 1) :
    let s : ℂ := q ^ (1 / 2 : ℂ)
    (∏ i : Fin 4, ∏ k ∈ Finset.Ioi i,
      trigBetaFactor q (Function.update u j (u j + δ) i + Function.update u j (u j + δ) k)
        (Function.update a j (s * a j) i * Function.update a j (s * a j) k)) =
    (∏ k ∈ Finset.univ.erase j,
      (if δ = -1 then 1 - s ^ (u j + u k) / (a j * a k)
       else 1 - s ^ (u j + u k) * (a j * a k))) *
    (∏ i : Fin 4, ∏ k ∈ Finset.Ioi i, trigBetaFactor q (u i + u k) (a i * a k)) := by
  intro s
  have h1ne : (1 : ℤ) ≠ -1 := by decide
  have hpair : ∀ (i k : Fin 4), i < k →
      trigBetaFactor q (Function.update u j (u j + δ) i + Function.update u j (u j + δ) k)
          (Function.update a j (s * a j) i * Function.update a j (s * a j) k) =
        (if i = j then
          (if δ = -1 then 1 - s ^ (u j + u k) / (a j * a k)
           else 1 - s ^ (u j + u k) * (a j * a k))
         else if k = j then
          (if δ = -1 then 1 - s ^ (u j + u i) / (a j * a i)
           else 1 - s ^ (u j + u i) * (a j * a i))
         else 1) * trigBetaFactor q (u i + u k) (a i * a k) := by
    intro i k hik
    have hne : i ≠ k := hik.ne
    have hne1 : s ^ (u i + u k).natAbs * (a i * a k) ≠ 1 :=
      s_pow_mul_ne_one_of_norm_lt_one hq1 _ (by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (ha k).le).trans_lt (ha i))
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Function.update_self, Function.update_of_ne hne.symm, mul_assoc]
      rcases hδ with rfl | rfl
      · simp only [↓reduceIte, show u i + -1 + u k = u i + u k - 1 by ring]
        exact trigBetaFactor_shift_sub_one hq0 hq1 (mul_ne_zero (ha0 i) (ha0 k)) (u i + u k) hne1
      · simp only [h1ne, ↓reduceIte, show u i + 1 + u k = u i + u k + 1 by ring]
        exact trigBetaFactor_shift_add_one hq0 hq1 (mul_ne_zero (ha0 i) (ha0 k)) (u i + u k) hne1
    · by_cases hkj : k = j
      · subst hkj
        simp only [hij, ↓reduceIte, Function.update_self, Function.update_of_ne hij]
        rw [show a i * (s * a k) = s * (a i * a k) by ring]
        rcases hδ with rfl | rfl
        · simp only [↓reduceIte, show u i + (u k + -1) = u i + u k - 1 by ring,
            add_comm (u k) (u i), mul_comm (a k) (a i)]
          exact trigBetaFactor_shift_sub_one hq0 hq1 (mul_ne_zero (ha0 i) (ha0 k)) (u i + u k) hne1
        · simp only [h1ne, ↓reduceIte, show u i + (u k + 1) = u i + u k + 1 by ring,
            add_comm (u k) (u i), mul_comm (a k) (a i)]
          exact trigBetaFactor_shift_add_one hq0 hq1 (mul_ne_zero (ha0 i) (ha0 k)) (u i + u k) hne1
      · simp only [hij, hkj, ↓reduceIte, Function.update_of_ne hij, Function.update_of_ne hkj,
          one_mul]
  have hcongr :
      (∏ i : Fin 4, ∏ k ∈ Finset.Ioi i,
        trigBetaFactor q (Function.update u j (u j + δ) i + Function.update u j (u j + δ) k)
          (Function.update a j (s * a j) i * Function.update a j (s * a j) k)) =
      (∏ i : Fin 4, ∏ k ∈ Finset.Ioi i,
        (if i = j then
          (if δ = -1 then 1 - s ^ (u j + u k) / (a j * a k)
           else 1 - s ^ (u j + u k) * (a j * a k))
         else if k = j then
          (if δ = -1 then 1 - s ^ (u j + u i) / (a j * a i)
           else 1 - s ^ (u j + u i) * (a j * a i))
         else 1)) *
      (∏ i : Fin 4, ∏ k ∈ Finset.Ioi i, trigBetaFactor q (u i + u k) (a i * a k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k hk ↦ hpair i k (Finset.mem_Ioi.mp hk)
  rw [hcongr]; congr 1
  have hI0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hI1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have hI2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have hI3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  have hE0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have hE1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have hE2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have hE3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [Fin.prod_univ_four, hI0, hI1, hI2, hI3]
  match j with
  | 0 =>
    rw [hE0]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Finset.prod_empty, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, ↓reduceIte,
      mul_one]
  | 1 =>
    rw [hE1]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Finset.prod_empty, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, ↓reduceIte,
      mul_one]
  | 2 =>
    rw [hE2]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Finset.prod_empty, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, ↓reduceIte,
      mul_one, one_mul]
    ring
  | 3 =>
    rw [hE3]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Finset.prod_empty, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, ↓reduceIte,
      mul_one, one_mul]
    ring

/-- Three-term downward contiguous relation for `QCalculus.trigBetaDesingRHS`. -/
theorem trigBetaDesingRHS_threeTerm_down {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖q ^ (1 / 2 : ℂ) * ∏ j : Fin 4, a j‖) :
    let s : ℂ := q ^ (1 / 2 : ℂ)
    let bt : Fin 4 → ℂ := fun j ↦ a j * s ^ (-u j)
    bt 0 * trigBetaDesingRHS q (Function.update a 0 (s * a 0)) (Function.update u 0 (u 0 - 1)) -
      bt 1 * trigBetaDesingRHS q (Function.update a 1 (s * a 1)) (Function.update u 1 (u 1 - 1)) =
    (bt 0 - bt 1) * (1 - (bt 0 * bt 1)⁻¹) * trigBetaDesingRHS q a u := by
  intro s bt
  set S : ℤ := ∑ i : Fin 4, u i
  set A : ℂ := ∏ i : Fin 4, a i
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hs1 : ‖s‖ < 1 := norm_cpow_half_lt_one hq1
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha0 i
  have hA1 : ‖A‖ < 1 := norm_prod_fin4_lt_one ha
  have hsA_lt : ‖s‖ < ‖A‖ := norm_s_lt_norm_prod hbal
  have hden_ne : 1 - s ^ S / A ≠ 0 := by
    refine sub_ne_zero.mpr (Ne.symm fun h ↦ ?_)
    rcases le_or_gt 1 S with hS | hS
    · have hlt : ‖s ^ S / A‖ < 1 := by
        rw [norm_div, norm_zpow, div_lt_one (norm_pos_iff.mpr hA0),
          show S = ((S.natAbs : ℕ) : ℤ) by omega, zpow_natCast]
        exact ((pow_le_pow_of_le_one (norm_nonneg s) hs1.le (by omega)).trans_eq
          (pow_one _)).trans_lt hsA_lt
      rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
    · have hgt : 1 < ‖s ^ S / A‖ := by
        rw [norm_div, norm_zpow, one_lt_div (norm_pos_iff.mpr hA0),
          show S = -((-S).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
        exact hA1.trans_le ((one_le_inv₀ (pow_pos (norm_pos_iff.mpr hs0) _)).mpr
          (pow_le_one₀ (norm_nonneg s) hs1.le))
      rw [h, norm_one] at hgt; exact lt_irrefl 1 hgt
  have hstep : ∀ j : Fin 4,
      trigBetaDesingRHS q (Function.update a j (s * a j)) (Function.update u j (u j - 1)) =
        ((∏ k ∈ Finset.univ.erase j, (1 - s ^ (u j + u k) / (a j * a k))) / (1 - s ^ S / A)) *
          trigBetaDesingRHS q a u := fun j ↦ by
    rw [trigBetaDesingRHS_def, trigBetaDesingRHS_def, prod_update_shift, sum_update_sub_one,
      rhs_prefactor_eq_inv hq0 hA0, rhs_prefactor_eq_inv hq0 (mul_ne_zero hs0 hA0),
      trigBetaFactor_shift_sub_one hq0 hq1 hA0 S (s_pow_mul_ne_one_of_norm_lt_one hq1 _ hA1),
      mul_inv]
    have hpr := prod_Ioi_shift_ratio (u := u) hq0 hq1 ha ha0 j (-1) (Or.inl rfl)
    simp only [↓reduceIte, ← sub_eq_add_neg] at hpr
    rw [hpr]; ring
  rw [hstep 0, hstep 1]
  set x : Fin 4 → ℂ := fun i ↦ (bt i)⁻¹
  have hx_eq : ∀ i : Fin 4, x i = s ^ (u i) / a i := fun i ↦ by
    simp only [x, bt, mul_inv, ← zpow_neg, neg_neg, div_eq_mul_inv, mul_comm]
  have hx_prod : x 0 * x 1 * x 2 * x 3 = s ^ S / A := by
    simp only [hx_eq, S, A, Fin.sum_univ_four, Fin.prod_univ_four, zpow_add₀ hs0]
    field_simp [ha0 0, ha0 1, ha0 2, ha0 3]
  have hpair_x : ∀ i k : Fin 4, s ^ (u i + u k) / (a i * a k) = x i * x k := fun i k ↦ by
    simp only [hx_eq, zpow_add₀ hs0]; ring
  have hx0 : x 0 ≠ 0 := inv_ne_zero (mul_ne_zero (ha0 0) (zpow_ne_zero _ hs0))
  have hx1 : x 1 ≠ 0 := inv_ne_zero (mul_ne_zero (ha0 1) (zpow_ne_zero _ hs0))
  have halg :
      bt 0 * ((∏ k ∈ Finset.univ.erase (0 : Fin 4), (1 - s ^ (u 0 + u k) / (a 0 * a k))) /
          (1 - s ^ S / A)) -
        bt 1 * ((∏ k ∈ Finset.univ.erase (1 : Fin 4), (1 - s ^ (u 1 + u k) / (a 1 * a k))) /
          (1 - s ^ S / A)) =
      (bt 0 - bt 1) * (1 - (bt 0 * bt 1)⁻¹) := by
    have he0 : ∏ k ∈ Finset.univ.erase (0 : Fin 4), (1 - s ^ (u 0 + u k) / (a 0 * a k)) =
        (1 - x 0 * x 1) * (1 - x 0 * x 2) * (1 - x 0 * x 3) := by
      rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, hpair_x]
      ring
    have he1 : ∏ k ∈ Finset.univ.erase (1 : Fin 4), (1 - s ^ (u 1 + u k) / (a 1 * a k)) =
        (1 - x 0 * x 1) * (1 - x 1 * x 2) * (1 - x 1 * x 3) := by
      rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, hpair_x]
      ring
    rw [he0, he1, ← hx_prod, show bt 0 = (x 0)⁻¹ from (inv_inv _).symm,
      show bt 1 = (x 1)⁻¹ from (inv_inv _).symm]
    have h1x : 1 - x 0 * x 1 * x 2 * x 3 ≠ 0 := by rwa [hx_prod]
    field_simp [hx0, hx1, h1x]; ring
  linear_combination trigBetaDesingRHS q a u * halg

/-- Three-term upward contiguous relation for `QCalculus.trigBetaDesingRHS`. -/
theorem trigBetaDesingRHS_threeTerm_up {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖q ^ (1 / 2 : ℂ) * ∏ j : Fin 4, a j‖) :
    let s : ℂ := q ^ (1 / 2 : ℂ)
    let b : Fin 4 → ℂ := fun j ↦ a j * s ^ (u j)
    (b 0)⁻¹ * trigBetaDesingRHS q (Function.update a 0 (s * a 0))
        (Function.update u 0 (u 0 + 1)) -
      (b 1)⁻¹ * trigBetaDesingRHS q (Function.update a 1 (s * a 1))
        (Function.update u 1 (u 1 + 1)) =
    ((b 0)⁻¹ - (b 1)⁻¹) * (1 - b 0 * b 1) * trigBetaDesingRHS q a u := by
  intro s b
  set S : ℤ := ∑ i : Fin 4, u i
  set A : ℂ := ∏ i : Fin 4, a i
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hs1 : ‖s‖ < 1 := norm_cpow_half_lt_one hq1
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha0 i
  have hA1 : ‖A‖ < 1 := norm_prod_fin4_lt_one ha
  have hsA_lt : ‖s‖ < ‖A‖ := norm_s_lt_norm_prod hbal
  have hden_ne : 1 - s ^ S * A ≠ 0 := by
    refine sub_ne_zero.mpr (Ne.symm fun h ↦ ?_)
    rcases le_or_gt 0 S with hS | hS
    · have hlt : ‖s ^ S * A‖ < 1 := by
        rw [norm_mul, norm_zpow, show S = ((S.natAbs : ℕ) : ℤ) by omega, zpow_natCast]
        exact (mul_le_of_le_one_left (norm_nonneg A) (pow_le_one₀ (norm_nonneg s) hs1.le)).trans_lt
          hA1
      rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
    · have hgt : 1 < ‖s ^ S * A‖ := by
        rw [norm_mul, norm_zpow, show S = -((-S).toNat : ℤ) by omega, zpow_neg, zpow_natCast,
          inv_mul_eq_div, one_lt_div (pow_pos (norm_pos_iff.mpr hs0) _)]
        exact ((pow_le_pow_of_le_one (norm_nonneg s) hs1.le (by omega)).trans_eq
          (pow_one _)).trans_lt hsA_lt
      rw [h, norm_one] at hgt; exact lt_irrefl 1 hgt
  have hstep : ∀ j : Fin 4,
      trigBetaDesingRHS q (Function.update a j (s * a j)) (Function.update u j (u j + 1)) =
        ((∏ k ∈ Finset.univ.erase j, (1 - s ^ (u j + u k) * (a j * a k))) / (1 - s ^ S * A)) *
          trigBetaDesingRHS q a u := fun j ↦ by
    rw [trigBetaDesingRHS_def, trigBetaDesingRHS_def, prod_update_shift, sum_update_add_one,
      rhs_prefactor_eq_inv hq0 hA0, rhs_prefactor_eq_inv hq0 (mul_ne_zero hs0 hA0),
      trigBetaFactor_shift_add_one hq0 hq1 hA0 S (s_pow_mul_ne_one_of_norm_lt_one hq1 _ hA1),
      mul_inv]
    have hpr := prod_Ioi_shift_ratio (u := u) hq0 hq1 ha ha0 j 1 (Or.inr rfl)
    simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hpr
    rw [hpr]; ring
  rw [hstep 0, hstep 1]
  have hb_prod : b 0 * b 1 * b 2 * b 3 = s ^ S * A := by
    simp only [b, S, A, Fin.sum_univ_four, Fin.prod_univ_four, zpow_add₀ hs0]; ring
  have hpair_b : ∀ i k : Fin 4, s ^ (u i + u k) * (a i * a k) = b i * b k := fun i k ↦ by
    simp only [b, zpow_add₀ hs0]; ring
  have hb0 : b 0 ≠ 0 := mul_ne_zero (ha0 0) (zpow_ne_zero _ hs0)
  have hb1 : b 1 ≠ 0 := mul_ne_zero (ha0 1) (zpow_ne_zero _ hs0)
  have halg :
      (b 0)⁻¹ * ((∏ k ∈ Finset.univ.erase (0 : Fin 4), (1 - s ^ (u 0 + u k) * (a 0 * a k))) /
          (1 - s ^ S * A)) -
        (b 1)⁻¹ * ((∏ k ∈ Finset.univ.erase (1 : Fin 4), (1 - s ^ (u 1 + u k) * (a 1 * a k))) /
          (1 - s ^ S * A)) =
      ((b 0)⁻¹ - (b 1)⁻¹) * (1 - b 0 * b 1) := by
    have he0 : ∏ k ∈ Finset.univ.erase (0 : Fin 4), (1 - s ^ (u 0 + u k) * (a 0 * a k)) =
        (1 - b 0 * b 1) * (1 - b 0 * b 2) * (1 - b 0 * b 3) := by
      rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, hpair_b]
      ring
    have he1 : ∏ k ∈ Finset.univ.erase (1 : Fin 4), (1 - s ^ (u 1 + u k) * (a 1 * a k)) =
        (1 - b 0 * b 1) * (1 - b 1 * b 2) * (1 - b 1 * b 3) := by
      rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, hpair_b]
      ring
    rw [he0, he1, ← hb_prod]
    have h1b : 1 - b 0 * b 1 * b 2 * b 3 ≠ 0 := by rwa [hb_prod]
    field_simp [hb0, hb1, h1b]; ring
  linear_combination trigBetaDesingRHS q a u * halg

end ContiguousShifts

/-! ### Annulus Connectedness and Analytic Continuation -/

section AnalyticContinuation

/-- Every open complex annulus $\{w \in \mathbb{C} \mid r < \lVert w \rVert < R\}$ with
$0 < r < R$ is preconnected. -/
theorem isPreconnected_annulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsPreconnected {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} := by
  let S : Set ℂ := {z : ℂ | Real.log r < z.re ∧ z.re < Real.log R}
  have hS_conv : Convex ℝ S := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp
    change Real.log r < (a • z₁ + b • z₂).re ∧ (a • z₁ + b • z₂).re < Real.log R
    rw [hre]
    have h1 : Real.log r < z₁.re := hz₁.1
    have h2 : Real.log r < z₂.re := hz₂.1
    have h3 : z₁.re < Real.log R := hz₁.2
    have h4 : z₂.re < Real.log R := hz₂.2
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; exact ⟨by linarith, by linarith⟩
    · have hlr : a * Real.log r + b * Real.log r = Real.log r := by rw [← add_mul, hab, one_mul]
      have hlR : a * Real.log R + b * Real.log R = Real.log R := by rw [← add_mul, hab, one_mul]
      exact ⟨by linarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb],
        by linarith [mul_lt_mul_of_pos_left h3 ha', mul_le_mul_of_nonneg_left h4.le hb]⟩
  have himg : Complex.exp '' S = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      change r < ‖Complex.exp z‖ ∧ ‖Complex.exp z‖ < R
      rw [Complex.norm_exp]
      exact ⟨by rw [← Real.exp_log hr]; exact Real.exp_lt_exp.mpr hz.1,
        by rw [← Real.exp_log (hr.trans hrR)]; exact Real.exp_lt_exp.mpr hz.2⟩
    · rintro ⟨hw1, hw2⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log (norm_ne_zero_iff.mp (hr.trans hw1).ne')⟩
      change Real.log r < (Complex.log w).re ∧ (Complex.log w).re < Real.log R
      rw [Complex.log_re]
      exact ⟨Real.log_lt_log hr hw1, Real.log_lt_log (hr.trans hw1) hw2⟩
  rw [← himg]
  exact hS_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn

/-- Four-step one-variable analytic continuation from the square-root balanced region
$\sqrt{\lVert q \rVert} < \lVert \prod_j a_j \rVert$ to the full balanced domain
$\lVert q \rVert < \lVert \prod_j a_j \rVert$. -/
theorem trigBetaLHS_eq_desingRHS_of_sqrt_balanced {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u : Fin 4 → ℤ)
    (hsqrt : ∀ a : Fin 4 → ℂ, (∀ j : Fin 4, ‖a j‖ < 1) → (∀ j : Fin 4, a j ≠ 0) →
      Real.sqrt ‖q‖ < ‖∏ j : Fin 4, a j‖ →
      trigBetaLHS q a u = trigBetaDesingRHS q a u) :
    ∀ a : Fin 4 → ℂ, (∀ j : Fin 4, ‖a j‖ < 1) → (∀ j : Fin 4, a j ≠ 0) →
      ‖q‖ < ‖∏ j : Fin 4, a j‖ →
      trigBetaLHS q a u = trigBetaDesingRHS q a u := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let ρ : ℝ := ‖q‖ ^ (1 / 8 : ℝ)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hqpos _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one hqpos.le hq1 (by norm_num)
  have hρ4 : ρ ^ (4 : ℕ) = Real.sqrt ‖q‖ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; norm_num
  have hstep : ∀ k : ℕ, k ≤ 4 → ∀ a : Fin 4 → ℂ,
      (∀ j : Fin 4, ‖a j‖ < 1) → (∀ j : Fin 4, a j ≠ 0) → ‖q‖ < ‖∏ j : Fin 4, a j‖ →
      (∀ j : Fin 4, k ≤ j.val → ρ < ‖a j‖) →
      trigBetaLHS q a u = trigBetaDesingRHS q a u := by
    intro k
    induction k with
    | zero =>
      intro _ a ha ha0 _ hρ
      refine hsqrt a ha ha0 ?_
      rw [← hρ4, norm_prod, Fin.prod_univ_four, pow_succ, pow_succ, pow_succ, pow_one]
      have h01 := mul_lt_mul'' (hρ 0 (Nat.zero_le _)) (hρ 1 (Nat.zero_le _)) hρ_pos.le hρ_pos.le
      have h012 := mul_lt_mul'' h01 (hρ 2 (Nat.zero_le _)) (by positivity) hρ_pos.le
      exact mul_lt_mul'' h012 (hρ 3 (Nat.zero_le _)) (by positivity) hρ_pos.le
    | succ k ih =>
      intro hk4 a ha ha0 hbal hρ
      let j₀ : Fin 4 := ⟨k, by omega⟩
      have ha_erase : ∀ i ∈ Finset.univ.erase j₀, a i ≠ 0 ∧ ‖a i‖ < 1 :=
        fun i _ ↦ ⟨ha0 i, ha i⟩
      let r : ℝ := ‖q‖ / ∏ i ∈ Finset.univ.erase j₀, ‖a i‖
      let A : Set ℂ := {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}
      have hP_pos : 0 < ∏ i ∈ Finset.univ.erase j₀, ‖a i‖ :=
        Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (ha0 i)
      have ha_mem : a j₀ ∈ A := ⟨by
        rw [div_lt_iff₀ hP_pos]
        rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ j₀), norm_mul, norm_prod] at hbal
        exact hbal, ha j₀⟩
      have hr_pos : 0 < r := div_pos hqpos hP_pos
      have hr_lt : r < 1 := ha_mem.1.trans ha_mem.2
      have hA_open : IsOpen A :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hL_an := (differentiableOn_trigBetaLHS_update hq0 hq1 u j₀ ha_erase).analyticOnNhd
        hA_open
      have hR_an := (differentiableOn_trigBetaDesingRHS_update hq0 hq1 u j₀ ha_erase).analyticOnNhd
        hA_open
      let w₀ : ℂ := ((max r ρ + 1) / 2 : ℝ)
      have hw₀_norm : ‖w₀‖ = (max r ρ + 1) / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hw₀_gt_r : r < ‖w₀‖ := by rw [hw₀_norm]; linarith [le_max_left r ρ, max_lt hr_lt hρ_lt]
      have hw₀_gt_ρ : ρ < ‖w₀‖ := by rw [hw₀_norm]; linarith [le_max_right r ρ, max_lt hr_lt hρ_lt]
      have hw₀_lt_1 : ‖w₀‖ < 1 := by rw [hw₀_norm]; linarith [max_lt hr_lt hρ_lt]
      have hev : (fun w ↦ trigBetaLHS q (Function.update a j₀ w) u) =ᶠ[𝓝 w₀]
          (fun w ↦ trigBetaDesingRHS q (Function.update a j₀ w) u) := by
        refine Filter.eventually_of_mem
          ((hA_open.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds
            ⟨⟨hw₀_gt_r, hw₀_lt_1⟩, hw₀_gt_ρ⟩) fun w hw ↦ ?_
        refine ih (by omega) (Function.update a j₀ w)
          (fun i ↦ by by_cases hij : i = j₀
                      · subst hij; simpa using hw.1.2
                      · rw [Function.update_of_ne hij]; exact ha i)
          (fun i ↦ by by_cases hij : i = j₀
                      · subst hij; simpa using norm_ne_zero_iff.mp (hr_pos.trans hw.1.1).ne'
                      · rw [Function.update_of_ne hij]; exact ha0 i)
          (by rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self,
                Finset.prod_congr rfl fun i hi ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hi) w a,
                norm_mul, norm_prod]
              exact (div_lt_iff₀ hP_pos).mp hw.1.1)
          (fun i hi ↦ by by_cases hij : i = j₀
                         · subst hij; simpa using hw.2
                         · rw [Function.update_of_ne hij]
                           exact hρ i (by have : i.val ≠ k := fun h ↦ hij (Fin.ext h); omega))
      simpa using (hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
        (isPreconnected_annulus hr_pos hr_lt) ⟨hw₀_gt_r, hw₀_lt_1⟩ hev) ha_mem
  intro a ha ha0 hbal
  exact hstep 4 le_rfl a ha ha0 hbal fun j hj ↦ absurd hj (by omega)

end AnalyticContinuation

/-! ### Reduction to Zero Total Magnetic Flux -/

section SumZeroReduction

private lemma exists_ball_avoiding_two (z w₁ w₂ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ Metric.ball z δ, w ≠ w₁ ∧ w ≠ w₂ := by
  let p₁ : ℂ := z + ((δ / 2 : ℝ) : ℂ)
  let p₂ : ℂ := z + ((δ / 3 : ℝ) : ℂ)
  let p₃ : ℂ := z + ((δ / 4 : ℝ) : ℂ)
  have hmem : ∀ c : ℝ, 0 < c → c < δ → z + (c : ℂ) ∈ Metric.ball z δ := fun c hc1 hc2 ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hc1.le]; exact hc2
  have h12 : p₁ ≠ p₂ := fun h ↦ by linarith [Complex.ofReal_injective (add_left_cancel h)]
  have h13 : p₁ ≠ p₃ := fun h ↦ by linarith [Complex.ofReal_injective (add_left_cancel h)]
  have h23 : p₂ ≠ p₃ := fun h ↦ by linarith [Complex.ofReal_injective (add_left_cancel h)]
  by_cases h1 : p₁ ≠ w₁ ∧ p₁ ≠ w₂
  · exact ⟨p₁, hmem (δ / 2) (by linarith) (by linarith), h1⟩
  · by_cases h2 : p₂ ≠ w₁ ∧ p₂ ≠ w₂
    · exact ⟨p₂, hmem (δ / 3) (by linarith) (by linarith), h2⟩
    · refine ⟨p₃, hmem (δ / 4) (by linarith) (by linarith), ?_, ?_⟩
      · intro h; subst h
        have hp1 : p₁ = w₂ := by tauto
        have hp2 : p₂ = w₂ := by tauto
        exact h12 (hp1.trans hp2.symm)
      · intro h; subst h
        have hp1 : p₁ = w₁ := by tauto
        have hp2 : p₂ = w₁ := by tauto
        exact h12 (hp1.trans hp2.symm)

private lemma eq_at_of_eq_avoiding_two {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (u : Fin 4 → ℤ)
    {a : Fin 4 → ℂ} (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hsqrt : Real.sqrt ‖q‖ < ‖∏ j : Fin 4, a j‖) (w₁ w₂ : ℂ)
    (heq : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 →
      Real.sqrt ‖q‖ < ‖∏ j : Fin 4, Function.update a 0 w j‖ → w ≠ w₁ → w ≠ w₂ →
      trigBetaLHS q (Function.update a 0 w) u = trigBetaDesingRHS q (Function.update a 0 w) u) :
    trigBetaLHS q a u = trigBetaDesingRHS q a u := by
  have hP_pos : 0 < ∏ k ∈ Finset.univ.erase (0 : Fin 4), ‖a k‖ :=
    Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr (ha0 k)
  let V : Set ℂ :=
    {w : ℂ | Real.sqrt ‖q‖ / ∏ k ∈ Finset.univ.erase (0 : Fin 4), ‖a k‖ < ‖w‖ ∧ ‖w‖ < 1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have ha0V : a 0 ∈ V := ⟨by
    rw [div_lt_iff₀ hP_pos]
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ 0), norm_mul, norm_prod] at hsqrt
    exact hsqrt, ha 0⟩
  have hmem_clos : a 0 ∈ closure (V \ {w₁, w₂}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hV_open (a 0) ha0V
    obtain ⟨w, hw_ball, hw1, hw2⟩ := exists_ball_avoiding_two (a 0) w₁ w₂ (lt_min hε hδ₀)
    exact ⟨w, ⟨hball (Metric.ball_subset_ball (min_le_right _ _) hw_ball),
      by rintro (rfl | rfl) <;> contradiction⟩,
      by rw [dist_comm]; exact (Metric.mem_ball.mp hw_ball).trans_le (min_le_left _ _)⟩
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hmem_clos
  have hupd_cont : Continuous (fun w : ℂ ↦ Function.update a 0 w) :=
    continuous_pi fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hk]; exact continuous_const
  have hbal0 : ‖q‖ < ‖∏ j : Fin 4, a j‖ := by
    have : Real.sqrt ‖q‖ ≤ 1 := ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq1)).le
    have hq_le : ‖q‖ ≤ Real.sqrt ‖q‖ := by
      nlinarith [Real.mul_self_sqrt (norm_nonneg q), Real.sqrt_nonneg ‖q‖]
    exact hq_le.trans_lt hsqrt
  have hU_open : IsOpen {b : Fin 4 → ℂ |
      (∀ j : Fin 4, ‖b j‖ < 1) ∧ (∀ j : Fin 4, b j ≠ 0) ∧ ‖q‖ < ‖∏ j : Fin 4, b j‖} := by
    have h1 : IsOpen {b : Fin 4 → ℂ | ∀ j : Fin 4, ‖b j‖ < 1} := by
      rw [show {b : Fin 4 → ℂ | ∀ j : Fin 4, ‖b j‖ < 1} =
          ⋂ j : Fin 4, {b : Fin 4 → ℂ | ‖b j‖ < 1} by ext b; simp]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_apply j).norm continuous_const
    have h2 : IsOpen {b : Fin 4 → ℂ | ∀ j : Fin 4, b j ≠ 0} := by
      rw [show {b : Fin 4 → ℂ | ∀ j : Fin 4, b j ≠ 0} =
          ⋂ j : Fin 4, {b : Fin 4 → ℂ | b j ≠ 0} by ext b; simp]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (continuous_apply j)
    have h3 : IsOpen {b : Fin 4 → ℂ | ‖q‖ < ‖∏ j : Fin 4, b j‖} :=
      isOpen_lt continuous_const
        (continuous_finsetProd Finset.univ fun j _ ↦ continuous_apply j).norm
    rw [show {b : Fin 4 → ℂ | (∀ j : Fin 4, ‖b j‖ < 1) ∧ (∀ j : Fin 4, b j ≠ 0) ∧
        ‖q‖ < ‖∏ j : Fin 4, b j‖} = {b | ∀ j : Fin 4, ‖b j‖ < 1} ∩
          ({b | ∀ j : Fin 4, b j ≠ 0} ∩ {b | ‖q‖ < ‖∏ j : Fin 4, b j‖}) by ext b; simp]
    exact h1.inter (h2.inter h3)
  have hupd_at : ContinuousAt (fun w : ℂ ↦ Function.update a 0 w) (a 0) := hupd_cont.continuousAt
  have hL_at : ContinuousAt (fun b ↦ trigBetaLHS q b u) (Function.update a 0 (a 0)) := by
    rw [Function.update_eq_self]
    exact (continuousOn_trigBetaLHS hq0 hq1 u).continuousAt (hU_open.mem_nhds ⟨ha, ha0, hbal0⟩)
  have hR_at : ContinuousAt (fun b ↦ trigBetaDesingRHS q b u) (Function.update a 0 (a 0)) := by
    rw [Function.update_eq_self]
    exact (continuousOn_trigBetaDesingRHS hq1 u).continuousAt (hU_open.mem_nhds ⟨ha, ha0, hbal0⟩)
  have hL_cont : ContinuousAt (fun w ↦ trigBetaLHS q (Function.update a 0 w) u) (a 0) :=
    hL_at.comp hupd_at
  have hR_cont : ContinuousAt (fun w ↦ trigBetaDesingRHS q (Function.update a 0 w) u) (a 0) :=
    hR_at.comp hupd_at
  have hagree : ∀ n : ℕ, trigBetaLHS q (Function.update a 0 (seq n)) u =
      trigBetaDesingRHS q (Function.update a 0 (seq n)) u := fun n ↦ by
    have hmem := hseq_mem n
    have h0 : seq n ≠ 0 := norm_ne_zero_iff.mp
      ((div_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hq0)) hP_pos).trans hmem.1.1).ne'
    have hprod_gt : Real.sqrt ‖q‖ < ‖∏ j : Fin 4, Function.update a 0 (seq n) j‖ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0), Function.update_self,
        Finset.prod_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ a,
        norm_mul, norm_prod]
      exact (div_lt_iff₀ hP_pos).mp hmem.1.1
    exact heq (seq n) hmem.1.2 h0 hprod_gt
      (fun h ↦ hmem.2 (Or.inl h)) (fun h ↦ hmem.2 (Or.inr h))
  simpa using tendsto_nhds_unique ((hL_cont.tendsto.comp hseq_tend).congr hagree)
    (hR_cont.tendsto.comp hseq_tend)

private lemma update_zero_hyp {q : ℂ} {a : Fin 4 → ℂ} {w : ℂ} (hq0 : q ≠ 0)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0) (hw1 : ‖w‖ < 1) (hw0 : w ≠ 0)
    (hw_sqrt : Real.sqrt ‖q‖ < ‖∏ j : Fin 4, Function.update a 0 w j‖) :
    (∀ j : Fin 4, ‖Function.update a 0 w j‖ < 1) ∧
    (∀ j : Fin 4, Function.update a 0 w j ≠ 0) ∧
    ‖q‖ < ‖q ^ (1 / 2 : ℂ) * ∏ j : Fin 4, Function.update a 0 w j‖ :=
  ⟨fun j ↦ by by_cases hj : j = 0
              · subst hj; simpa using hw1
              · rw [Function.update_of_ne hj]; exact ha j,
   fun j ↦ by by_cases hj : j = 0
              · subst hj; simpa using hw0
              · rw [Function.update_of_ne hj]; exact ha0 j,
   by rw [norm_mul, norm_cpow_half]
      calc ‖q‖ = Real.sqrt ‖q‖ * Real.sqrt ‖q‖ := (Real.mul_self_sqrt (norm_nonneg q)).symm
        _ < Real.sqrt ‖q‖ * ‖∏ j : Fin 4, Function.update a 0 w j‖ :=
            mul_lt_mul_of_pos_left hw_sqrt (Real.sqrt_pos.mpr (norm_pos_iff.mpr hq0))⟩

/-- Main inductive reduction to zero total magnetic flux: if
`trigBetaLHS q a u = trigBetaDesingRHS q a u` holds whenever $\sum_{i=0}^{3} u_i = 0$ on the
balanced domain, then it holds for all $u \in \mathbb{Z}^4$ on the balanced domain. -/
theorem trigBetaLHS_eq_desingRHS_of_sum_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hzero : ∀ (u : Fin 4 → ℤ), (∑ i : Fin 4, u i) = 0 →
      ∀ (a : Fin 4 → ℂ), (∀ j : Fin 4, ‖a j‖ < 1) → (∀ j : Fin 4, a j ≠ 0) →
        ‖q‖ < ‖∏ j : Fin 4, a j‖ →
        trigBetaLHS q a u = trigBetaDesingRHS q a u) :
    ∀ (u : Fin 4 → ℤ) (a : Fin 4 → ℂ), (∀ j : Fin 4, ‖a j‖ < 1) → (∀ j : Fin 4, a j ≠ 0) →
      ‖q‖ < ‖∏ j : Fin 4, a j‖ →
      trigBetaLHS q a u = trigBetaDesingRHS q a u := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  suffices h : ∀ (n : ℕ) (u : Fin 4 → ℤ), (∑ i : Fin 4, u i).natAbs = n →
      ∀ (a : Fin 4 → ℂ), (∀ j : Fin 4, ‖a j‖ < 1) → (∀ j : Fin 4, a j ≠ 0) →
        ‖q‖ < ‖∏ j : Fin 4, a j‖ → trigBetaLHS q a u = trigBetaDesingRHS q a u from
    fun u a ha ha0 hbal ↦ h (∑ i : Fin 4, u i).natAbs u rfl a ha ha0 hbal
  intro n
  induction n with
  | zero => intro u hu a ha ha0 hbal; exact hzero u (Int.natAbs_eq_zero.mp hu) a ha ha0 hbal
  | succ n ih =>
    intro u hu
    refine trigBetaLHS_eq_desingRHS_of_sqrt_balanced hq0 hq1 u fun a ha ha0 hsqrt ↦ ?_
    rcases lt_or_gt_of_ne (fun h : ∑ i : Fin 4, u i = 0 ↦ by simp [h] at hu) with hneg | hpos
    · refine eq_at_of_eq_avoiding_two hq0 hq1 u ha ha0 hsqrt
        (a 1 * s ^ (u 1 - u 0)) (a 1 * s ^ (u 0 + u 1))⁻¹
        fun w hw1 hw0 hw_sqrt hne1 hne2 ↦ ?_
      let a' : Fin 4 → ℂ := Function.update a 0 w
      obtain ⟨ha', ha'0, hbal'⟩ := update_zero_hyp hq0 ha ha0 hw1 hw0 hw_sqrt
      have hsh0 := shifted_hyp hq0 hq1 ha' ha'0 hbal' 0
      have hsh1 := shifted_hyp hq0 hq1 ha' ha'0 hbal' 1
      have hL := trigBetaLHS_threeTerm_up (u := u) hq0 hq1 ha' ha'0 hbal'
      have hR := trigBetaDesingRHS_threeTerm_up (u := u) hq0 hq1 ha' ha'0 hbal'
      dsimp only at hL hR
      rw [ih _ (by rw [sum_update_add_one]; omega) _ hsh0.1 hsh0.2.1 hsh0.2.2,
        ih _ (by rw [sum_update_add_one]; omega) _ hsh1.1 hsh1.2.1 hsh1.2.2] at hL
      have hcoeff : ((a' 0 * s ^ u 0)⁻¹ - (a' 1 * s ^ u 1)⁻¹) *
          (1 - a' 0 * s ^ u 0 * (a' 1 * s ^ u 1)) ≠ 0 := by
        have ha'1 : a' 1 = a 1 := Function.update_of_ne (by decide) w a
        have ha'0_eq : a' 0 = w := Function.update_self 0 w a
        refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ hne1 ?_) (sub_ne_zero.mpr fun h ↦ hne2 ?_)
        · have h' := inv_injective h; rw [ha'0_eq, ha'1] at h'
          calc w = w * s ^ u 0 * s ^ (-u 0) := by
                rw [mul_assoc, ← zpow_add₀ hs0, add_neg_cancel, zpow_zero, mul_one]
            _ = a 1 * s ^ u 1 * s ^ (-u 0) := by rw [h']
            _ = a 1 * s ^ (u 1 - u 0) := by rw [mul_assoc, ← zpow_add₀ hs0, sub_eq_add_neg]
        · rw [ha'0_eq, ha'1] at h
          exact eq_inv_of_mul_eq_one_left (by rw [zpow_add₀ hs0]; linear_combination -h)
      exact mul_left_cancel₀ hcoeff (hL.symm.trans hR)
    · refine eq_at_of_eq_avoiding_two hq0 hq1 u ha ha0 hsqrt
        (a 1 * s ^ (u 0 - u 1)) (s ^ (u 0 + u 1) / a 1)
        fun w hw1 hw0 hw_sqrt hne1 hne2 ↦ ?_
      let a' : Fin 4 → ℂ := Function.update a 0 w
      obtain ⟨ha', ha'0, hbal'⟩ := update_zero_hyp hq0 ha ha0 hw1 hw0 hw_sqrt
      have hsh0 := shifted_hyp hq0 hq1 ha' ha'0 hbal' 0
      have hsh1 := shifted_hyp hq0 hq1 ha' ha'0 hbal' 1
      have hL := trigBetaLHS_threeTerm_down (u := u) hq0 hq1 ha' ha'0 hbal'
      have hR := trigBetaDesingRHS_threeTerm_down (u := u) hq0 hq1 ha' ha'0 hbal'
      dsimp only at hL hR
      rw [ih _ (by rw [sum_update_sub_one]; omega) _ hsh0.1 hsh0.2.1 hsh0.2.2,
        ih _ (by rw [sum_update_sub_one]; omega) _ hsh1.1 hsh1.2.1 hsh1.2.2] at hL
      have hcoeff : (a' 0 * s ^ (-u 0) - a' 1 * s ^ (-u 1)) *
          (1 - (a' 0 * s ^ (-u 0) * (a' 1 * s ^ (-u 1)))⁻¹) ≠ 0 := by
        have ha'1 : a' 1 = a 1 := Function.update_of_ne (by decide) w a
        have ha'0_eq : a' 0 = w := Function.update_self 0 w a
        refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ hne1 ?_) (sub_ne_zero.mpr fun h ↦ hne2 ?_)
        · rw [ha'0_eq, ha'1] at h
          calc w = w * s ^ (-u 0) * s ^ u 0 := by
                rw [mul_assoc, ← zpow_add₀ hs0, neg_add_cancel, zpow_zero, mul_one]
            _ = a 1 * s ^ (-u 1) * s ^ u 0 := by rw [h]
            _ = a 1 * s ^ (u 0 - u 1) := by
                rw [mul_assoc, ← zpow_add₀ hs0, show -u 1 + u 0 = u 0 - u 1 by ring]
        · have h' := inv_eq_one.mp h.symm; rw [ha'0_eq, ha'1] at h'
          have hsu : s ^ (-u 0) * s ^ (-u 1) = (s ^ (u 0 + u 1))⁻¹ := by
            rw [← zpow_add₀ hs0, ← zpow_neg, show -(u 0 + u 1) = -u 0 + -u 1 by ring]
          have h1 : (w * a 1) * (s ^ (u 0 + u 1))⁻¹ = 1 := by rw [← hsu]; linear_combination h'
          exact (eq_div_iff (ha0 1)).mpr
            (by simpa using (mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ hs0)).mp h1)
      exact mul_left_cancel₀ hcoeff (hL.symm.trans hR)

end SumZeroReduction

end QCalculus
