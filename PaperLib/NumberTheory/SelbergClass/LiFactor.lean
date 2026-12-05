module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# Möbius Li Factors and Unconditional Bombieri–Lagarias Equivalence

General $\beta$-shifted Möbius Li factors
$$w_{a,\beta}(\rho) = \frac{\rho - a}{\rho + a - 2\beta}, \qquad
  \lambda(n; a, \beta) = \sum_{k \in \iota} \mathrm{Re}\!\left(1 - w_{a,\beta}(\rho_k)^n\right)$$
over arbitrary (possibly infinite) indexed multisets `ρ : ι → ℂ` satisfying the Blaschke condition
$\sum_k (1 + |\mathrm{Re}(\rho_k)|) / (1 + \|\rho_k + a - 2\beta\|)^2 < \infty$ and pole exclusion
$\rho_k \ne 2\beta - a$.

Using the exact telescoping identity
$1 - w^n = n(1 - w) - (1 - w)^2 \sum_{j=0}^{n-1} (n - 1 - j) w^j$
and Dirichlet's simultaneous approximation theorem via pigeonhole on $[0, 1)^{|S|}$ (`Q = 6`), we
prove the full four-way Bombieri–Lagarias equivalence unconditionally under standard Lean axioms
for both
$a < \beta$ and $\beta < a$, symmetric critical-line criteria, and a polynomial-growth converse.

## Main declarations

- **Factors & terms**: `mobiusLiFactor`, `criticalMobiusLiFactor`, `classicalLiFactor`,
  `generalizedLiTerm`, `generalizedLiTermZ`, `modifiedLiTerm`, `modifiedLiTermZ`,
  `classicalLiTermZ`, `modifiedLiReSum`, `modifiedLiCoeffRe`, `classicalLiCoeffRe`,
  `criticalMobiusLiFactor_zero_inv`, `modifiedLiTermZ_zero_neg`,
  `modifiedLiCoeffRe_zero_eq_classicalLiCoeffRe`.
- **Geometry & reflections**: `mobiusLiFactor_eq_one_add`, `criticalMobiusLiFactor_eq_one_add`,
  `norm_sq_sub_norm_sq_mobius`, `norm_mobiusLiFactor_sq`, `norm_criticalMobiusLiFactor_sq`,
  `norm_mobiusLiFactor_eq_one_iff`, `norm_mobiusLiFactor_le_one_iff_of_lt`,
  `norm_mobiusLiFactor_lt_one_iff_of_lt`, `one_lt_norm_mobiusLiFactor_iff_of_lt`,
  `norm_mobiusLiFactor_le_one_iff_of_gt`, `norm_mobiusLiFactor_lt_one_iff_of_gt`,
  `one_lt_norm_mobiusLiFactor_iff_of_gt`, `mobiusLiFactor_conj_refl`, `mobiusLiFactor_refl`,
  `generalizedLiTermZ_conj_refl`, `generalizedLiTermZ_refl`, `classicalLiTermZ_conj_refl`,
  `tsum_re_generalizedLiTermZ_neg_of_equiv`, `re_one_sub_pow_eq_cos`,
  `re_one_sub_pow_nonneg_of_norm_le_one`, `re_one_sub_pow_pos_of_norm_lt_one`.
- **Telescoping & Blaschke summability**: `one_sub_pow_eq_linear_sub_quad`,
  `abs_re_one_sub_pow_le_of_norm_le`, `abs_re_one_sub_one_add_pow_le`, `HasBlaschkeConvergence`,
  `hasBlaschkeConvergence_iff_unshifted`, `finite_norm_le_of_hasBlaschkeConvergence`,
  `summable_norm_sub_one_sq`, `summable_abs_norm_sq_sub_one`, `summable_abs_re_sub_one`,
  `tendsto_norm_sub_one_cofinite`, `tendsto_norm_mobiusLiFactor_cofinite`,
  `summable_abs_re_generalizedLiTerm`, `summable_re_generalizedLiTerm`,
  `modifiedLiReSum_le_quadratic`, `exists_poly_bound_modifiedLiReSum`,
  `forall_root_test_le_one_of_norm_le_one`.
- **Dirichlet & oscillation**: `dirichlet_simultaneous_cos_ge_half`,
  `exists_neg_exp_of_exists_norm_gt_one`, `exists_root_test_gt_one_of_exists_norm_gt_one`.
- **Main TFAE theorems**: `norm_le_one_tfae`, `modified_bombieri_lagarias_tfae`,
  `modified_bombieri_lagarias_tfae_of_lt`, `symmetric_conj_refl_tfae`, `symmetric_refl_tfae`,
  `critical_line_tfae`, `critical_line_refl_tfae`, `forall_re_eq_of_isBigO_poly`,
  `forall_re_eq_of_abs_poly_bound`, `forall_re_eq_of_isBigO_poly_refl`.
- **Witnesses & counterexamples**: `modifiedLiReSum_empty`,
  `hasBlaschkeConvergence_witness_nat`, `not_hasBlaschkeConvergence_zero_nat`,
  `pole_misprint_counterexample`, `critical_line_zero_term_witness`,
  `footnote_sign_flip_counterexample`, `subsequence_oscillation_witness`.
-/

@[expose] public section

namespace SelbergClass

open Filter Topology

noncomputable section

private lemma two_mul_half_cast : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num

/-! ### 1. Core Möbius Factors and Li Terms -/

/-- The general $\beta$-shifted Möbius Li factor $(\rho - a) / (\rho + a - 2\beta)$. -/
def mobiusLiFactor (a β : ℝ) (ρ : ℂ) : ℂ :=
  (ρ - (a : ℂ)) / (ρ + (a : ℂ) - 2 * (β : ℂ))

lemma mobiusLiFactor_def (a β : ℝ) (ρ : ℂ) :
    mobiusLiFactor a β ρ = (ρ - (a : ℂ)) / (ρ + (a : ℂ) - 2 * (β : ℂ)) := rfl

@[simp] lemma mobiusLiFactor_at_param (a β : ℝ) : mobiusLiFactor a β (a : ℂ) = 0 := by
  simp [mobiusLiFactor]

lemma mobiusLiFactor_self_eq_one (a : ℝ) {ρ : ℂ} (hρ : ρ ≠ (a : ℂ)) :
    mobiusLiFactor a a ρ = 1 := by
  rw [mobiusLiFactor, show ρ + (a : ℂ) - 2 * (a : ℂ) = ρ - (a : ℂ) by ring,
    div_self (sub_ne_zero.mpr hρ)]

lemma mobiusLiFactor_eq_zero_iff (a β : ℝ) {ρ : ℂ} (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    mobiusLiFactor a β ρ = 0 ↔ ρ = (a : ℂ) := by
  rw [mobiusLiFactor, div_eq_zero_iff]; simp [h_pole, sub_eq_zero]

lemma mobiusLiFactor_ne_zero (a β : ℝ) {ρ : ℂ} (hρ : ρ ≠ (a : ℂ))
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) : mobiusLiFactor a β ρ ≠ 0 := by
  rw [ne_eq, mobiusLiFactor_eq_zero_iff a β h_pole]; exact hρ

/-- The critical-line ($\beta = 1/2$) Möbius Li factor $(\rho - a) / (\rho + a - 1)$. -/
def criticalMobiusLiFactor (a : ℝ) (ρ : ℂ) : ℂ := mobiusLiFactor a (1 / 2) ρ

lemma criticalMobiusLiFactor_def (a : ℝ) (ρ : ℂ) :
    criticalMobiusLiFactor a ρ = mobiusLiFactor a (1 / 2) ρ := rfl

lemma criticalMobiusLiFactor_eq (a : ℝ) (ρ : ℂ) :
    criticalMobiusLiFactor a ρ = (ρ - (a : ℂ)) / (ρ + (a : ℂ) - 1) := by
  rw [criticalMobiusLiFactor, mobiusLiFactor, two_mul_half_cast]

lemma criticalMobiusLiFactor_zero (ρ : ℂ) : criticalMobiusLiFactor 0 ρ = ρ / (ρ - 1) := by
  rw [criticalMobiusLiFactor_eq]; simp

/-- The classical Li factor $1 - 1 / \rho$. -/
def classicalLiFactor (ρ : ℂ) : ℂ := 1 - 1 / ρ

lemma classicalLiFactor_def (ρ : ℂ) : classicalLiFactor ρ = 1 - 1 / ρ := rfl

lemma classicalLiFactor_eq_div {ρ : ℂ} (hρ : ρ ≠ 0) : classicalLiFactor ρ = (ρ - 1) / ρ := by
  rw [classicalLiFactor]; field_simp [hρ]

/-- At $a = 0$, the inverse of the critical Möbius Li factor equals `classicalLiFactor ρ`
whenever $\rho \ne 0$. -/
theorem criticalMobiusLiFactor_zero_inv {ρ : ℂ} (hρ : ρ ≠ 0) :
    (criticalMobiusLiFactor 0 ρ)⁻¹ = classicalLiFactor ρ := by
  rw [criticalMobiusLiFactor_zero, inv_div, classicalLiFactor_eq_div hρ]

/-- The $n$-th generalized Li summand $1 - w_{a,\beta}(\rho)^n$ for $n \in \mathbb{N}$. -/
def generalizedLiTerm (a β : ℝ) (n : ℕ) (ρ : ℂ) : ℂ := 1 - mobiusLiFactor a β ρ ^ n

lemma generalizedLiTerm_def (a β : ℝ) (n : ℕ) (ρ : ℂ) :
    generalizedLiTerm a β n ρ = 1 - mobiusLiFactor a β ρ ^ n := rfl

@[simp] lemma generalizedLiTerm_zero (a β : ℝ) (ρ : ℂ) : generalizedLiTerm a β 0 ρ = 0 := by
  simp [generalizedLiTerm]

lemma generalizedLiTerm_one (a β : ℝ) (ρ : ℂ) :
    generalizedLiTerm a β 1 ρ = 1 - mobiusLiFactor a β ρ := by simp [generalizedLiTerm]

/-- The $n$-th generalized Li summand $1 - w_{a,\beta}(\rho)^n$ for $n \in \mathbb{Z}$. -/
def generalizedLiTermZ (a β : ℝ) (n : ℤ) (ρ : ℂ) : ℂ := 1 - mobiusLiFactor a β ρ ^ n

lemma generalizedLiTermZ_def (a β : ℝ) (n : ℤ) (ρ : ℂ) :
    generalizedLiTermZ a β n ρ = 1 - mobiusLiFactor a β ρ ^ n := rfl

@[simp] lemma generalizedLiTermZ_zero (a β : ℝ) (ρ : ℂ) : generalizedLiTermZ a β 0 ρ = 0 := by
  simp [generalizedLiTermZ]

@[simp] lemma generalizedLiTermZ_natCast (a β : ℝ) (n : ℕ) (ρ : ℂ) :
    generalizedLiTermZ a β n ρ = generalizedLiTerm a β n ρ := by
  simp [generalizedLiTermZ, generalizedLiTerm]

lemma generalizedLiTermZ_one (a β : ℝ) (ρ : ℂ) :
    generalizedLiTermZ a β 1 ρ = 1 - mobiusLiFactor a β ρ := by simp [generalizedLiTermZ]

/-- The $n$-th modified Li summand $1 - ((\rho - a) / (\rho + a - 1))^n$ for $n \in \mathbb{N}$. -/
def modifiedLiTerm (a : ℝ) (n : ℕ) (ρ : ℂ) : ℂ := generalizedLiTerm a (1 / 2) n ρ

lemma modifiedLiTerm_def (a : ℝ) (n : ℕ) (ρ : ℂ) :
    modifiedLiTerm a n ρ = generalizedLiTerm a (1 / 2) n ρ := rfl

lemma modifiedLiTerm_eq (a : ℝ) (n : ℕ) (ρ : ℂ) :
    modifiedLiTerm a n ρ = 1 - criticalMobiusLiFactor a ρ ^ n := rfl

@[simp] lemma modifiedLiTerm_zero (a : ℝ) (ρ : ℂ) : modifiedLiTerm a 0 ρ = 0 := by
  simp [modifiedLiTerm]

lemma modifiedLiTerm_one (a : ℝ) (ρ : ℂ) :
    modifiedLiTerm a 1 ρ = 1 - criticalMobiusLiFactor a ρ := by simp [modifiedLiTerm_eq]

/-- The $n$-th modified Li summand $1 - ((\rho - a) / (\rho + a - 1))^n$ for $n \in \mathbb{Z}$. -/
def modifiedLiTermZ (a : ℝ) (n : ℤ) (ρ : ℂ) : ℂ := generalizedLiTermZ a (1 / 2) n ρ

lemma modifiedLiTermZ_def (a : ℝ) (n : ℤ) (ρ : ℂ) :
    modifiedLiTermZ a n ρ = generalizedLiTermZ a (1 / 2) n ρ := rfl

@[simp] lemma modifiedLiTermZ_zero (a : ℝ) (ρ : ℂ) : modifiedLiTermZ a 0 ρ = 0 := by
  simp [modifiedLiTermZ]

@[simp] lemma modifiedLiTermZ_natCast (a : ℝ) (n : ℕ) (ρ : ℂ) :
    modifiedLiTermZ a n ρ = modifiedLiTerm a n ρ := by simp [modifiedLiTermZ, modifiedLiTerm]

/-- The $n$-th classical Li summand $1 - (1 - 1 / \rho)^n$ for $n \in \mathbb{Z}$. -/
def classicalLiTermZ (n : ℤ) (ρ : ℂ) : ℂ := 1 - classicalLiFactor ρ ^ n

lemma classicalLiTermZ_def (n : ℤ) (ρ : ℂ) :
    classicalLiTermZ n ρ = 1 - classicalLiFactor ρ ^ n := rfl

@[simp] lemma classicalLiTermZ_zero (ρ : ℂ) : classicalLiTermZ 0 ρ = 0 := by
  simp [classicalLiTermZ]

lemma classicalLiTermZ_one (ρ : ℂ) : classicalLiTermZ 1 ρ = 1 - classicalLiFactor ρ := by
  simp [classicalLiTermZ]

/-- At $a = 0$, the $(-n)$-th modified Li summand equals the $n$-th classical Li summand
whenever $\rho \ne 0$. -/
theorem modifiedLiTermZ_zero_neg (n : ℤ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    modifiedLiTermZ 0 (-n) ρ = classicalLiTermZ n ρ := by
  rw [modifiedLiTermZ, generalizedLiTermZ, classicalLiTermZ, ← criticalMobiusLiFactor_def,
    zpow_neg, ← inv_zpow, criticalMobiusLiFactor_zero_inv hρ]

/-- The real-part sum $\sum_{k \in \iota} \mathrm{Re}(1 - w_{a,\beta}(\rho_k)^n)$ for
$n \in \mathbb{N}$. -/
def modifiedLiReSum (a β : ℝ) (n : ℕ) {ι : Type*} (ρ : ι → ℂ) : ℝ :=
  ∑' k : ι, (generalizedLiTerm a β n (ρ k)).re

lemma modifiedLiReSum_def (a β : ℝ) (n : ℕ) {ι : Type*} (ρ : ι → ℂ) :
    modifiedLiReSum a β n ρ = ∑' k : ι, (generalizedLiTerm a β n (ρ k)).re := rfl

@[simp] lemma modifiedLiReSum_zero (a β : ℝ) {ι : Type*} (ρ : ι → ℂ) :
    modifiedLiReSum a β 0 ρ = 0 := by simp [modifiedLiReSum]

/-- The modified Li sum over the empty index type vanishes identically. -/
theorem modifiedLiReSum_empty (a β : ℝ) (n : ℕ) :
    modifiedLiReSum a β n (Empty.elim : Empty → ℂ) = 0 := by simp [modifiedLiReSum]

/-- The real part of the $n$-th modified Li coefficient at $\beta = 1/2$. -/
def modifiedLiCoeffRe (a : ℝ) (n : ℕ) {ι : Type*} (ρ : ι → ℂ) : ℝ :=
  modifiedLiReSum a (1 / 2) n ρ

lemma modifiedLiCoeffRe_def (a : ℝ) (n : ℕ) {ι : Type*} (ρ : ι → ℂ) :
    modifiedLiCoeffRe a n ρ = modifiedLiReSum a (1 / 2) n ρ := rfl

@[simp] lemma modifiedLiCoeffRe_zero (a : ℝ) {ι : Type*} (ρ : ι → ℂ) :
    modifiedLiCoeffRe a 0 ρ = 0 := by simp [modifiedLiCoeffRe]

/-- The real part of the $n$-th classical Li coefficient for $n \in \mathbb{Z}$. -/
def classicalLiCoeffRe (n : ℤ) {ι : Type*} (ρ : ι → ℂ) : ℝ :=
  ∑' k : ι, (classicalLiTermZ n (ρ k)).re

lemma classicalLiCoeffRe_def (n : ℤ) {ι : Type*} (ρ : ι → ℂ) :
    classicalLiCoeffRe n ρ = ∑' k : ι, (classicalLiTermZ n (ρ k)).re := rfl

@[simp] lemma classicalLiCoeffRe_zero {ι : Type*} (ρ : ι → ℂ) :
    classicalLiCoeffRe 0 ρ = 0 := by simp [classicalLiCoeffRe]

/-- At $a = 0$, `modifiedLiCoeffRe 0 n ρ` equals `classicalLiCoeffRe (-n) ρ` when every
$\rho_k \ne 0$. -/
theorem modifiedLiCoeffRe_zero_eq_classicalLiCoeffRe (n : ℕ) {ι : Type*} {ρ : ι → ℂ}
    (hρ : ∀ k, ρ k ≠ 0) :
    modifiedLiCoeffRe 0 n ρ = classicalLiCoeffRe (-(n : ℤ)) ρ := by
  rw [modifiedLiCoeffRe, modifiedLiReSum, classicalLiCoeffRe]
  refine tsum_congr fun k ↦ ?_
  have h := modifiedLiTermZ_zero_neg (-(n : ℤ)) (hρ k)
  rw [neg_neg, modifiedLiTermZ_natCast, modifiedLiTerm_def] at h; rw [h]

/-! ### 2. Exact Möbius Geometry and Reflection Symmetries -/

/-- Exact decomposition $w_{a,\beta}(\rho) = 1 + 2(\beta - a) / (\rho + a - 2\beta)$ away from
the pole $\rho = 2\beta - a$. -/
theorem mobiusLiFactor_eq_one_add (a β : ℝ) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    mobiusLiFactor a β ρ =
      1 + 2 * ((β : ℂ) - (a : ℂ)) / (ρ + (a : ℂ) - 2 * (β : ℂ)) := by
  rw [mobiusLiFactor]; field_simp [h_pole]; ring

/-- Exact decomposition of `criticalMobiusLiFactor` away from $\rho = 1 - a$. -/
theorem criticalMobiusLiFactor_eq_one_add (a : ℝ) {ρ : ℂ} (h_pole : ρ + (a : ℂ) - 1 ≠ 0) :
    criticalMobiusLiFactor a ρ = 1 + (1 - 2 * (a : ℂ)) / (ρ + (a : ℂ) - 1) := by
  have h := mobiusLiFactor_eq_one_add a (1 / 2) (by rw [two_mul_half_cast]; exact h_pole)
  rw [← criticalMobiusLiFactor_def, two_mul_half_cast] at h
  rw [h]; push_cast; ring_nf

/-- Exact squared-norm difference identity:
$\|\rho - a\|^2 - \|\rho + a - 2\beta\|^2 = 4(\beta - a)(\mathrm{Re}(\rho) - \beta)$. -/
theorem norm_sq_sub_norm_sq_mobius (a β : ℝ) (ρ : ℂ) :
    ‖ρ - (a : ℂ)‖ ^ 2 - ‖ρ + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2 =
      4 * (β - a) * (ρ.re - β) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, Complex.sub_im,
    Complex.add_im, Complex.mul_im]
  ring

/-- Exact norm-square identity for $w_{a,\beta}(\rho)$ away from $\rho = 2\beta - a$. -/
theorem norm_mobiusLiFactor_sq (a β : ℝ) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ‖mobiusLiFactor a β ρ‖ ^ 2 =
      1 + 4 * (β - a) * (ρ.re - β) / ‖ρ + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2 := by
  rw [mobiusLiFactor, norm_div, div_pow]
  have hd : ‖ρ + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr h_pole)
  have hdiff := norm_sq_sub_norm_sq_mobius a β ρ
  field_simp [hd]; linarith

/-- Exact norm-square identity for `criticalMobiusLiFactor` away from $\rho = 1 - a$. -/
theorem norm_criticalMobiusLiFactor_sq (a : ℝ) {ρ : ℂ} (h_pole : ρ + (a : ℂ) - 1 ≠ 0) :
    ‖criticalMobiusLiFactor a ρ‖ ^ 2 =
      1 + (1 - 2 * a) * (2 * ρ.re - 1) / ‖ρ + (a : ℂ) - 1‖ ^ 2 := by
  have h := norm_mobiusLiFactor_sq a (1 / 2) (by rw [two_mul_half_cast]; exact h_pole)
  rw [← criticalMobiusLiFactor_def, two_mul_half_cast] at h; rw [h]; ring

private lemma sq_sub_one_eq_of_pole (a β : ℝ) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ‖mobiusLiFactor a β ρ‖ ^ 2 - 1 =
      4 * (β - a) * (ρ.re - β) / ‖ρ + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2 := by
  rw [norm_mobiusLiFactor_sq a β h_pole]; ring

private lemma norm_le_one_iff_prod_nonpos (a β : ℝ) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ‖mobiusLiFactor a β ρ‖ ≤ 1 ↔ 4 * (β - a) * (ρ.re - β) ≤ 0 := by
  have h0 : 0 ≤ ‖mobiusLiFactor a β ρ‖ := norm_nonneg _
  have hd : 0 < ‖ρ + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h_pole)
  have hsq : ‖mobiusLiFactor a β ρ‖ ≤ 1 ↔ ‖mobiusLiFactor a β ρ‖ ^ 2 - 1 ≤ 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hsq, sq_sub_one_eq_of_pole a β h_pole, div_le_iff₀ hd, zero_mul]

/-- For $a \ne \beta$ and $\rho \ne 2\beta - a$, $\|w_{a,\beta}(\rho)\| = 1 \iff
\mathrm{Re}(\rho) = \beta$. -/
theorem norm_mobiusLiFactor_eq_one_iff {a β : ℝ} (hab : a ≠ β) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ‖mobiusLiFactor a β ρ‖ = 1 ↔ ρ.re = β := by
  have h0 : 0 ≤ ‖mobiusLiFactor a β ρ‖ := norm_nonneg _
  have hd : 0 < ‖ρ + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h_pole)
  have hsq : ‖mobiusLiFactor a β ρ‖ = 1 ↔ ‖mobiusLiFactor a β ρ‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith⟩
  rw [hsq, ← sub_eq_zero, sq_sub_one_eq_of_pole a β h_pole, div_eq_zero_iff]
  simp [hd.ne', sub_ne_zero.mpr hab.symm, sub_eq_zero]

/-- For $a < \beta$ and $\rho \ne 2\beta - a$, $\|w_{a,\beta}(\rho)\| \le 1 \iff
\mathrm{Re}(\rho) \le \beta$. -/
theorem norm_mobiusLiFactor_le_one_iff_of_lt {a β : ℝ} (hab : a < β) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ‖mobiusLiFactor a β ρ‖ ≤ 1 ↔ ρ.re ≤ β := by
  rw [norm_le_one_iff_prod_nonpos a β h_pole]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For $a < \beta$ and $\rho \ne 2\beta - a$, $\|w_{a,\beta}(\rho)\| < 1 \iff
\mathrm{Re}(\rho) < \beta$. -/
theorem norm_mobiusLiFactor_lt_one_iff_of_lt {a β : ℝ} (hab : a < β) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ‖mobiusLiFactor a β ρ‖ < 1 ↔ ρ.re < β := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, norm_mobiusLiFactor_le_one_iff_of_lt hab h_pole,
    ne_eq, ne_eq, norm_mobiusLiFactor_eq_one_iff hab.ne h_pole]

/-- For $a < \beta$ and $\rho \ne 2\beta - a$, $1 < \|w_{a,\beta}(\rho)\| \iff
\beta < \mathrm{Re}(\rho)$. -/
theorem one_lt_norm_mobiusLiFactor_iff_of_lt {a β : ℝ} (hab : a < β) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    1 < ‖mobiusLiFactor a β ρ‖ ↔ β < ρ.re := by
  rw [← not_le, ← not_le, norm_mobiusLiFactor_le_one_iff_of_lt hab h_pole]

/-- For $\beta < a$ and $\rho \ne 2\beta - a$, $\|w_{a,\beta}(\rho)\| \le 1 \iff
\beta \le \mathrm{Re}(\rho)$. -/
theorem norm_mobiusLiFactor_le_one_iff_of_gt {a β : ℝ} (hab : β < a) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ‖mobiusLiFactor a β ρ‖ ≤ 1 ↔ β ≤ ρ.re := by
  rw [norm_le_one_iff_prod_nonpos a β h_pole]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For $\beta < a$ and $\rho \ne 2\beta - a$, $\|w_{a,\beta}(\rho)\| < 1 \iff
\beta < \mathrm{Re}(\rho)$. -/
theorem norm_mobiusLiFactor_lt_one_iff_of_gt {a β : ℝ} (hab : β < a) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ‖mobiusLiFactor a β ρ‖ < 1 ↔ β < ρ.re := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, norm_mobiusLiFactor_le_one_iff_of_gt hab h_pole,
    ne_eq, ne_eq, norm_mobiusLiFactor_eq_one_iff hab.ne' h_pole, eq_comm]

/-- For $\beta < a$ and $\rho \ne 2\beta - a$, $1 < \|w_{a,\beta}(\rho)\| \iff
\mathrm{Re}(\rho) < \beta$. -/
theorem one_lt_norm_mobiusLiFactor_iff_of_gt {a β : ℝ} (hab : β < a) {ρ : ℂ}
    (h_pole : ρ + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    1 < ‖mobiusLiFactor a β ρ‖ ↔ ρ.re < β := by
  rw [← not_le, ← not_le, norm_mobiusLiFactor_le_one_iff_of_gt hab h_pole]

/-- Conjugate reflection involution:
$w_{a,\beta}(2\beta - \overline{\rho}) = \overline{w_{a,\beta}(\rho)}^{-1}$. -/
theorem mobiusLiFactor_conj_refl (a β : ℝ) (ρ : ℂ) :
    mobiusLiFactor a β (2 * (β : ℂ) - starRingEnd ℂ ρ) =
      (starRingEnd ℂ (mobiusLiFactor a β ρ))⁻¹ := by
  rw [mobiusLiFactor, mobiusLiFactor, map_div₀, inv_div]
  have h1 : 2 * (β : ℂ) - starRingEnd ℂ ρ - (a : ℂ) =
      -(starRingEnd ℂ (ρ + (a : ℂ) - 2 * (β : ℂ))) := by
    simp only [map_sub, map_add, map_mul, map_ofNat, Complex.conj_ofReal]; ring
  have h2 : 2 * (β : ℂ) - starRingEnd ℂ ρ + (a : ℂ) - 2 * (β : ℂ) =
      -(starRingEnd ℂ (ρ - (a : ℂ))) := by
    simp only [map_sub, Complex.conj_ofReal]; ring
  rw [h1, h2, neg_div_neg_eq]

/-- Point reflection involution: $w_{a,\beta}(2\beta - \rho) = w_{a,\beta}(\rho)^{-1}$. -/
theorem mobiusLiFactor_refl (a β : ℝ) (ρ : ℂ) :
    mobiusLiFactor a β (2 * (β : ℂ) - ρ) = (mobiusLiFactor a β ρ)⁻¹ := by
  rw [mobiusLiFactor, mobiusLiFactor, inv_div]
  have h1 : 2 * (β : ℂ) - ρ - (a : ℂ) = -(ρ + (a : ℂ) - 2 * (β : ℂ)) := by ring
  have h2 : 2 * (β : ℂ) - ρ + (a : ℂ) - 2 * (β : ℂ) = -(ρ - (a : ℂ)) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- Critical-line specialization of `mobiusLiFactor_conj_refl`. -/
theorem criticalMobiusLiFactor_conj_refl (a : ℝ) (ρ : ℂ) :
    criticalMobiusLiFactor a (1 - starRingEnd ℂ ρ) =
      (starRingEnd ℂ (criticalMobiusLiFactor a ρ))⁻¹ := by
  rw [criticalMobiusLiFactor, criticalMobiusLiFactor, ← two_mul_half_cast,
    mobiusLiFactor_conj_refl]

/-- Critical-line specialization of `mobiusLiFactor_refl`. -/
theorem criticalMobiusLiFactor_refl (a : ℝ) (ρ : ℂ) :
    criticalMobiusLiFactor a (1 - ρ) = (criticalMobiusLiFactor a ρ)⁻¹ := by
  rw [criticalMobiusLiFactor, criticalMobiusLiFactor, ← two_mul_half_cast, mobiusLiFactor_refl]

/-- Conjugate reflection for the classical Li factor away from $0$ and $1$. -/
theorem classicalLiFactor_conj_refl {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    classicalLiFactor (1 - starRingEnd ℂ ρ) = (starRingEnd ℂ (classicalLiFactor ρ))⁻¹ := by
  have hne : 1 - starRingEnd ℂ ρ ≠ 0 := by
    intro h; apply h1
    simpa using congrArg (starRingEnd ℂ) (sub_eq_zero.mp h).symm
  rw [classicalLiFactor_eq_div hne, classicalLiFactor_eq_div h0, map_div₀, inv_div]
  simp only [map_sub, map_one]
  have hnum : 1 - starRingEnd ℂ ρ - 1 = -starRingEnd ℂ ρ := by ring
  have hden : 1 - starRingEnd ℂ ρ = -(starRingEnd ℂ ρ - 1) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Under $\rho \mapsto 2\beta - \overline{\rho}$, negating $n \in \mathbb{Z}$ conjugates the
generalized Li summand. -/
theorem generalizedLiTermZ_conj_refl (a β : ℝ) (n : ℤ) (ρ : ℂ) :
    generalizedLiTermZ a β (-n) (2 * (β : ℂ) - starRingEnd ℂ ρ) =
      starRingEnd ℂ (generalizedLiTermZ a β n ρ) := by
  rw [generalizedLiTermZ, generalizedLiTermZ, mobiusLiFactor_conj_refl, zpow_neg, inv_zpow,
    inv_inv, map_sub, map_one, map_zpow₀]

/-- Under $\rho \mapsto 2\beta - \rho$, negating $n \in \mathbb{Z}$ preserves the generalized Li
summand. -/
theorem generalizedLiTermZ_refl (a β : ℝ) (n : ℤ) (ρ : ℂ) :
    generalizedLiTermZ a β (-n) (2 * (β : ℂ) - ρ) = generalizedLiTermZ a β n ρ := by
  rw [generalizedLiTermZ, generalizedLiTermZ, mobiusLiFactor_refl, zpow_neg, inv_zpow, inv_inv]

/-- Under $\rho \mapsto 1 - \overline{\rho}$, negating $n \in \mathbb{Z}$ conjugates the modified
Li summand. -/
theorem modifiedLiTermZ_conj_refl (a : ℝ) (n : ℤ) (ρ : ℂ) :
    modifiedLiTermZ a (-n) (1 - starRingEnd ℂ ρ) = starRingEnd ℂ (modifiedLiTermZ a n ρ) := by
  rw [modifiedLiTermZ, modifiedLiTermZ, ← two_mul_half_cast, generalizedLiTermZ_conj_refl]

/-- Under $\rho \mapsto 1 - \overline{\rho}$, negating $n \in \mathbb{Z}$ conjugates the classical
Li summand for $\rho \notin \{0, 1\}$. -/
theorem classicalLiTermZ_conj_refl (n : ℤ) {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    classicalLiTermZ (-n) (1 - starRingEnd ℂ ρ) = starRingEnd ℂ (classicalLiTermZ n ρ) := by
  rw [classicalLiTermZ, classicalLiTermZ, classicalLiFactor_conj_refl h0 h1, zpow_neg, inv_zpow,
    inv_inv, map_sub, map_one, map_zpow₀]

/-- For a multiset invariant under $\rho \mapsto 2\beta - \overline{\rho}$ via a bijection
$e : \iota \simeq \iota$, the real-part sum is even in $n \in \mathbb{Z}$. -/
theorem tsum_re_generalizedLiTermZ_neg_of_equiv (a β : ℝ) (n : ℤ) {ι : Type*} (ρ : ι → ℂ)
    (e : ι ≃ ι) (he : ∀ k, ρ (e k) = 2 * (β : ℂ) - starRingEnd ℂ (ρ k)) :
    ∑' k : ι, (generalizedLiTermZ a β (-n) (ρ k)).re =
      ∑' k : ι, (generalizedLiTermZ a β n (ρ k)).re := by
  rw [← Equiv.tsum_eq e (fun k ↦ (generalizedLiTermZ a β (-n) (ρ k)).re)]
  exact tsum_congr fun k ↦ by rw [he k, generalizedLiTermZ_conj_refl, Complex.conj_re]

/-- For a multiset invariant under $\rho \mapsto 1 - \overline{\rho}$ via $e : \iota \simeq \iota$
avoiding $\{0, 1\}$, `classicalLiCoeffRe` is even in $n \in \mathbb{Z}$. -/
theorem classicalLiCoeffRe_neg_of_equiv (n : ℤ) {ι : Type*} (ρ : ι → ℂ)
    (h0 : ∀ k, ρ k ≠ 0) (h1 : ∀ k, ρ k ≠ 1)
    (e : ι ≃ ι) (he : ∀ k, ρ (e k) = 1 - starRingEnd ℂ (ρ k)) :
    classicalLiCoeffRe (-n) ρ = classicalLiCoeffRe n ρ := by
  rw [classicalLiCoeffRe, classicalLiCoeffRe,
    ← Equiv.tsum_eq e (fun k ↦ (classicalLiTermZ (-n) (ρ k)).re)]
  exact tsum_congr fun k ↦ by rw [he k, classicalLiTermZ_conj_refl n (h0 k) (h1 k), Complex.conj_re]

/-- Under conjugate-reflection invariance avoiding $\{0, 1\}$, `modifiedLiCoeffRe 0 n ρ` equals
`classicalLiCoeffRe n ρ`. -/
theorem modifiedLiCoeffRe_zero_eq_classicalLiCoeffRe_pos (n : ℕ) {ι : Type*} (ρ : ι → ℂ)
    (h0 : ∀ k, ρ k ≠ 0) (h1 : ∀ k, ρ k ≠ 1)
    (e : ι ≃ ι) (he : ∀ k, ρ (e k) = 1 - starRingEnd ℂ (ρ k)) :
    modifiedLiCoeffRe 0 n ρ = classicalLiCoeffRe (n : ℤ) ρ := by
  rw [modifiedLiCoeffRe_zero_eq_classicalLiCoeffRe n h0,
    classicalLiCoeffRe_neg_of_equiv (n : ℤ) ρ h0 h1 e he]

/-- Unconditional polar cosine formula $\mathrm{Re}(1 - w^n) = 1 - \|w\|^n \cos(n \arg w)$ for
all $w \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
theorem re_one_sub_pow_eq_cos (w : ℂ) (n : ℕ) :
    (1 - w ^ n).re = 1 - ‖w‖ ^ n * Real.cos ((n : ℝ) * Complex.arg w) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_cases hw : w = 0
    · simp [hw, zero_pow hn]
    · have hpol : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      rw [Complex.sub_re, Complex.one_re]
      congr 1
      calc
        (w ^ n).re
            = (((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) ^ n).re := by
              rw [← hpol]
        _ = ‖w‖ ^ n * (Complex.exp ((((n : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I)).re := by
              rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
              have hexp : (n : ℂ) * ((Complex.arg w : ℂ) * Complex.I) =
                  (((n : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        _ = ‖w‖ ^ n * Real.cos ((n : ℝ) * Complex.arg w) := by
              rw [Complex.exp_ofReal_mul_I_re]

/-- Polar cosine formula for `generalizedLiTerm`. -/
theorem re_generalizedLiTerm_eq_cos (a β : ℝ) (n : ℕ) (ρ : ℂ) :
    (generalizedLiTerm a β n ρ).re =
      1 - ‖mobiusLiFactor a β ρ‖ ^ n *
        Real.cos ((n : ℝ) * Complex.arg (mobiusLiFactor a β ρ)) := by
  rw [generalizedLiTerm, re_one_sub_pow_eq_cos]

/-- Nonnegativity of $\mathrm{Re}(1 - w^n)$ on the closed unit disk $\|w\| \le 1$. -/
theorem re_one_sub_pow_nonneg_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    0 ≤ (1 - w ^ n).re := by
  rw [Complex.sub_re, Complex.one_re, sub_nonneg]
  calc (w ^ n).re ≤ ‖w ^ n‖ := Complex.re_le_norm _
    _ = ‖w‖ ^ n := norm_pow w n
    _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg w) hw n
    _ = 1 := one_pow n

/-- Strict positivity of $\mathrm{Re}(1 - w^n)$ on the open unit disk $\|w\| < 1$ for $n \ge 1$. -/
theorem re_one_sub_pow_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < (1 - w ^ n).re := by
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  calc (w ^ n).re ≤ ‖w ^ n‖ := Complex.re_le_norm _
    _ = ‖w‖ ^ n := norm_pow w n
    _ < 1 := pow_lt_one₀ (norm_nonneg w) hw (Nat.one_le_iff_ne_zero.mp hn)

/-! ### 3. Telescoping Polynomial Identity and Universal Term Bounds -/

/-- Exact telescoping ring identity expressing $1 - w^n$ as its linear part $n(1 - w)$ minus a
quadratic remainder in $(1 - w)^2$. -/
theorem one_sub_pow_eq_linear_sub_quad (w : ℂ) (n : ℕ) :
    1 - w ^ n = (n : ℂ) * (1 - w) -
      (1 - w) ^ 2 * ∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : ℂ) * w ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : ∑ j ∈ Finset.range (n + 1), ((n + 1 - 1 - j : ℕ) : ℂ) * w ^ j =
        (∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : ℂ) * w ^ j) +
          ∑ j ∈ Finset.range n, w ^ j := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul,
        add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
    have hgeom : (1 - w) * ∑ j ∈ Finset.range n, w ^ j = 1 - w ^ n := by
      simpa [mul_comm] using geom_sum_mul_neg w n
    rw [hsum, mul_add]
    calc
      1 - w ^ (n + 1) = (1 - w ^ n) + (1 - w) * w ^ n := by rw [pow_succ]; ring
      _ = ((n : ℂ) * (1 - w) -
            (1 - w) ^ 2 * ∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : ℂ) * w ^ j) +
            (1 - w) * (1 - (1 - w) * ∑ j ∈ Finset.range n, w ^ j) := by rw [ih, hgeom]; ring
      _ = ((n + 1 : ℕ) : ℂ) * (1 - w) -
            ((1 - w) ^ 2 * ∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : ℂ) * w ^ j +
              (1 - w) ^ 2 * ∑ j ∈ Finset.range n, w ^ j) := by push_cast; ring

/-- Universal real-part bound on $1 - w^n$ for $\|w\| \le R$ ($R \ge 1$):
$|\mathrm{Re}(1 - w^n)| \le n |\mathrm{Re}(w - 1)| + n^2 \|w - 1\|^2 R^n$. -/
theorem abs_re_one_sub_pow_le_of_norm_le {w : ℂ} {R : ℝ} (hR : 1 ≤ R) (hw : ‖w‖ ≤ R) (n : ℕ) :
    |(1 - w ^ n).re| ≤ (n : ℝ) * |(w - 1).re| + (n : ℝ) ^ 2 * ‖w - 1‖ ^ 2 * R ^ n := by
  rw [one_sub_pow_eq_linear_sub_quad w n, Complex.sub_re]
  have h1 : |((n : ℂ) * (1 - w)).re| = (n : ℝ) * |(w - 1).re| := by
    have hre : ((n : ℂ) * (1 - w)).re = -(n : ℝ) * (w - 1).re := by simp [Complex.mul_re]; ring
    rw [hre, abs_mul, abs_neg, Nat.abs_cast]
  have hsum : ‖∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : ℂ) * w ^ j‖ ≤ (n : ℝ) ^ 2 * R ^ n := by
    calc
      ‖∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : ℂ) * w ^ j‖
          ≤ ∑ j ∈ Finset.range n, ‖((n - 1 - j : ℕ) : ℂ) * w ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, (n : ℝ) * R ^ n := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjn : j < n := Finset.mem_range.mp hj
          rw [norm_mul, Complex.norm_natCast, norm_pow]
          exact mul_le_mul (by exact_mod_cast (by omega : n - 1 - j ≤ n))
            ((pow_le_pow_left₀ (norm_nonneg w) hw j).trans (pow_le_pow_right₀ hR hjn.le))
            (pow_nonneg (norm_nonneg w) j) (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 * R ^ n := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : |((1 - w) ^ 2 * ∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : ℂ) * w ^ j).re| ≤
      (n : ℝ) ^ 2 * ‖w - 1‖ ^ 2 * R ^ n := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, norm_sub_rev]
    calc ‖w - 1‖ ^ 2 * ‖∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : ℂ) * w ^ j‖
        ≤ ‖w - 1‖ ^ 2 * ((n : ℝ) ^ 2 * R ^ n) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (n : ℝ) ^ 2 * ‖w - 1‖ ^ 2 * R ^ n := by ring
  exact (abs_sub _ _).trans (by rw [h1]; linarith)

private lemma abs_re_one_sub_pow_le_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    |(1 - w ^ n).re| ≤ (n : ℝ) * |(w - 1).re| + (n : ℝ) ^ 2 * ‖w - 1‖ ^ 2 := by
  simpa using abs_re_one_sub_pow_le_of_norm_le le_rfl hw n

/-- Universal binomial-type real-part inequality for every $z \in \mathbb{C}$ and
$n \in \mathbb{N}$. -/
theorem abs_re_one_sub_one_add_pow_le (z : ℂ) (n : ℕ) :
    |(1 - (1 + z) ^ n).re| ≤
      (n : ℝ) * |z.re| + (n : ℝ) ^ 2 * ‖z‖ ^ 2 * (1 + ‖z‖) ^ n := by
  have hw : ‖1 + z‖ ≤ 1 + ‖z‖ := (norm_add_le 1 z).trans (by simp)
  simpa [add_sub_cancel_left] using
    abs_re_one_sub_pow_le_of_norm_le (le_add_of_nonneg_right (norm_nonneg z)) hw n

/-- Exact algebraic bound relating $|\mathrm{Re}(w - 1)|$ to $|\|w\|^2 - 1|$ and $\|w - 1\|^2$. -/
theorem abs_re_sub_one_le (w : ℂ) : |(w - 1).re| ≤ (|‖w‖ ^ 2 - 1| + ‖w - 1‖ ^ 2) / 2 := by
  have hid : 2 * (w - 1).re = (‖w‖ ^ 2 - 1) - ‖w - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  have habs : |2 * (w - 1).re| ≤ |‖w‖ ^ 2 - 1| + |‖w - 1‖ ^ 2| := by rw [hid]; exact abs_sub _ _
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg ‖w - 1‖)] at habs
  linarith

/-! ### 4. Blaschke Convergence and Universal Lagarias Summability -/

/-- The Blaschke-type convergence condition for an indexed multiset $\rho : \iota \to \mathbb{C}$:
$\sum_{k \in \iota} (1 + |\mathrm{Re}(\rho_k)|) / (1 + \|\rho_k + a - 2\beta\|)^2 < \infty$. -/
def HasBlaschkeConvergence (a β : ℝ) {ι : Type*} (ρ : ι → ℂ) : Prop :=
  Summable (fun k : ι ↦ (1 + |(ρ k).re|) / (1 + ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖) ^ 2)

lemma hasBlaschkeConvergence_def (a β : ℝ) {ι : Type*} (ρ : ι → ℂ) :
    HasBlaschkeConvergence a β ρ ↔
      Summable (fun k : ι ↦ (1 + |(ρ k).re|) / (1 + ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖) ^ 2) :=
  Iff.rfl

private lemma blaschke_shift_le (r : ℝ) (hr : 0 ≤ r) (z w c : ℂ) (hzw : ‖z‖ ≤ ‖w‖ + ‖c‖) :
    (1 + r) / (1 + ‖w‖) ^ 2 ≤ (1 + ‖c‖) ^ 2 * ((1 + r) / (1 + ‖z‖) ^ 2) := by
  have h1 : 1 + ‖z‖ ≤ (1 + ‖c‖) * (1 + ‖w‖) := by
    nlinarith [norm_nonneg w, norm_nonneg c]
  have hsq : (1 + ‖z‖) ^ 2 ≤ (1 + ‖c‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h1 2
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The Blaschke convergence condition is independent of the shift $a - 2\beta$. -/
theorem hasBlaschkeConvergence_iff_unshifted (a β : ℝ) {ι : Type*} (ρ : ι → ℂ) :
    HasBlaschkeConvergence a β ρ ↔
      Summable (fun k : ι ↦ (1 + |(ρ k).re|) / (1 + ‖ρ k‖) ^ 2) := by
  set c : ℂ := (a : ℂ) - 2 * (β : ℂ)
  have h_eq : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) = ρ k + c := fun k ↦ by simp [c]; ring
  constructor
  · intro hB
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hB.mul_left ((1 + ‖c‖) ^ 2))
    rw [h_eq k]
    exact blaschke_shift_le _ (abs_nonneg _) (ρ k + c) (ρ k) c (norm_add_le (ρ k) c)
  · intro hU
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hU.mul_left ((1 + ‖c‖) ^ 2))
    rw [h_eq k]
    simpa [norm_neg] using blaschke_shift_le _ (abs_nonneg _) (ρ k) (ρ k + c) (-c)
      (by simpa [add_neg_cancel_right] using norm_add_le (ρ k + c) (-c))

/-- Parameter invariance of `HasBlaschkeConvergence`. -/
theorem hasBlaschkeConvergence_iff_param (a β a' β' : ℝ) {ι : Type*} (ρ : ι → ℂ) :
    HasBlaschkeConvergence a β ρ ↔ HasBlaschkeConvergence a' β' ρ := by
  rw [hasBlaschkeConvergence_iff_unshifted, ← hasBlaschkeConvergence_iff_unshifted a' β']

private lemma summable_of_nonneg_of_le_cofinite {ι : Type*} {f g : ι → ℝ} {S : Set ι}
    (hS : S.Finite) (hg : Summable g) (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hfg : ∀ k, k ∉ S → f k ≤ g k) : Summable f := by
  classical
  have hfin : Summable (fun k : ι ↦ if k ∈ S then f k else 0) :=
    summable_of_ne_finset_zero (s := hS.toFinset) fun k hk ↦ by
      simp only [Set.Finite.mem_toFinset] at hk; simp [hk]
  refine Summable.of_nonneg_of_le hf0 (fun k ↦ ?_) (hfin.add hg)
  by_cases hk : k ∈ S
  · simp [hk, hg0 k]
  · simp [hk, hfg k hk]

section BlaschkeTheory

variable {a β : ℝ} {ι : Type*} {ρ : ι → ℂ}

/-- Under `HasBlaschkeConvergence`, only finitely many indices lie in any bounded disk around
the pole $2\beta - a$. -/
theorem finite_norm_le_of_hasBlaschkeConvergence (hB : HasBlaschkeConvergence a β ρ) (M : ℝ) :
    {k : ι | ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖ ≤ M}.Finite := by
  by_cases hM : M < 0
  · suffices {k : ι | ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖ ≤ M} = ∅ by rw [this]; exact Set.finite_empty
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hM.trans_le (norm_nonneg _)
  · push Not at hM
    set c : ℝ := 1 / (1 + M) ^ 2
    have hev : ∀ᶠ k in cofinite,
        (1 + |(ρ k).re|) / (1 + ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖) ^ 2 < c :=
      hB.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity : 0 < c))
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hk ⊢
    have hden : (1 + ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖) ^ 2 ≤ (1 + M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc c ≤ 1 / (1 + ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hden
      _ ≤ (1 + |(ρ k).re|) / (1 + ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖) ^ 2 :=
            div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

private lemma one_add_norm_sq_le_four_mul {z : ℂ} (hz : 1 < ‖z‖) :
    (1 + ‖z‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (show 1 + ‖z‖ ≤ 2 * ‖z‖ by linarith) 2
  linarith [show (2 * ‖z‖) ^ 2 = 4 * ‖z‖ ^ 2 by ring]

/-- Summability of $1 / \|\rho_k + a - 2\beta\|^2$ under Blaschke convergence and pole exclusion. -/
theorem summable_inv_norm_sq_of_hasBlaschkeConvergence (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    Summable (fun k : ι ↦ 1 / ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2) := by
  refine summable_of_nonneg_of_le_cofinite (finite_norm_le_of_hasBlaschkeConvergence hB 1)
    (hB.mul_left 4) (fun _ ↦ by positivity) (fun _ ↦ by positivity) fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hk
  have hd : 0 < ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖ := norm_pos_iff.mpr (h_pole k)
  have hsq := one_add_norm_sq_le_four_mul hk
  have hnum : (1 : ℝ) ≤ 1 + |(ρ k).re| := le_add_of_nonneg_right (abs_nonneg _)
  rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hd) (by positivity)]
  nlinarith

/-- Under Blaschke convergence and pole exclusion,
$\sum_k \|w_{a,\beta}(\rho_k) - 1\|^2 < \infty$. -/
theorem summable_norm_sub_one_sq (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    Summable (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k) - 1‖ ^ 2) := by
  refine ((summable_inv_norm_sq_of_hasBlaschkeConvergence hB h_pole).mul_left
    ((2 * (β - a)) ^ 2)).congr fun k ↦ ?_
  rw [mobiusLiFactor_eq_one_add a β (h_pole k), add_sub_cancel_left, norm_div, div_pow]
  have hnum : ‖(2 : ℂ) * ((β : ℂ) - (a : ℂ))‖ = |2 * (β - a)| := by
    rw [show (2 : ℂ) * ((β : ℂ) - (a : ℂ)) = ((2 * (β - a) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnum, sq_abs]; ring

/-- Under Blaschke convergence and pole exclusion,
$\sum_k |\|w_{a,\beta}(\rho_k)\|^2 - 1| < \infty$. -/
theorem summable_abs_norm_sq_sub_one (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    Summable (fun k : ι ↦ |‖mobiusLiFactor a β (ρ k)‖ ^ 2 - 1|) := by
  set C : ℝ := 16 * |β - a| * max 1 |β|
  refine summable_of_nonneg_of_le_cofinite (finite_norm_le_of_hasBlaschkeConvergence hB 1)
    (hB.mul_left C) (fun _ ↦ abs_nonneg _) (fun _ ↦ by positivity) fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hk
  rw [sq_sub_one_eq_of_pole a β (h_pole k), abs_div,
    abs_of_nonneg (sq_nonneg ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖)]
  have hd : 0 < ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖ := norm_pos_iff.mpr (h_pole k)
  have hsq := one_add_norm_sq_le_four_mul hk
  have hre : |(ρ k).re - β| ≤ max 1 |β| * (1 + |(ρ k).re|) := by
    nlinarith [abs_sub (ρ k).re β, le_max_left (1 : ℝ) |β|, le_max_right (1 : ℝ) |β|,
      abs_nonneg (ρ k).re]
  have hnum : |4 * (β - a) * ((ρ k).re - β)| ≤
      4 * |β - a| * max 1 |β| * (1 + |(ρ k).re|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 4 * |β - a|)
    linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hd) (by positivity)]
  calc |4 * (β - a) * ((ρ k).re - β)| * (1 + ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖) ^ 2
      ≤ (4 * |β - a| * max 1 |β| * (1 + |(ρ k).re|)) *
          (4 * ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2) :=
        mul_le_mul hnum hsq (by positivity) (by positivity)
    _ = C * (1 + |(ρ k).re|) * ‖ρ k + (a : ℂ) - 2 * (β : ℂ)‖ ^ 2 := by simp only [C]; ring

/-- Under Blaschke convergence and pole exclusion,
$\sum_k |\mathrm{Re}(w_{a,\beta}(\rho_k) - 1)| < \infty$. -/
theorem summable_abs_re_sub_one (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    Summable (fun k : ι ↦ |(mobiusLiFactor a β (ρ k) - 1).re|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ abs_re_sub_one_le (mobiusLiFactor a β (ρ k)))
    (((summable_abs_norm_sq_sub_one hB h_pole).add
      (summable_norm_sub_one_sq hB h_pole)).div_const 2)

/-- Under Blaschke convergence and pole exclusion, $\|w_{a,\beta}(\rho_k) - 1\| \to 0$ along
`cofinite`. -/
theorem tendsto_norm_sub_one_cofinite (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    Tendsto (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k) - 1‖) cofinite (nhds 0) := by
  have h : Tendsto (fun k : ι ↦ Real.sqrt (‖mobiusLiFactor a β (ρ k) - 1‖ ^ 2))
      cofinite (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp
      (summable_norm_sub_one_sq hB h_pole).tendsto_cofinite_zero
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

/-- Under Blaschke convergence and pole exclusion, $\|w_{a,\beta}(\rho_k)\| \to 1$ along
`cofinite`. -/
theorem tendsto_norm_mobiusLiFactor_cofinite (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    Tendsto (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖) cofinite (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine ((Metric.tendsto_nhds.mp (tendsto_norm_sub_one_cofinite hB h_pole)) ε hε).mono
    fun k hk ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
  rw [Real.dist_eq]
  have htri : |‖mobiusLiFactor a β (ρ k)‖ - 1| ≤ ‖mobiusLiFactor a β (ρ k) - 1‖ := by
    simpa [norm_one] using abs_norm_sub_norm_le (mobiusLiFactor a β (ρ k)) 1
  exact htri.trans_lt hk

/-- Uniform upper bound on $\|w_{a,\beta}(\rho_k)\|$ under Blaschke convergence. -/
theorem exists_norm_mobiusLiFactor_le (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ k : ι, ‖mobiusLiFactor a β (ρ k)‖ ≤ R := by
  classical
  have hev : ∀ᶠ k in cofinite, ‖mobiusLiFactor a β (ρ k)‖ < 2 :=
    (tendsto_norm_mobiusLiFactor_cofinite hB h_pole).eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_cofinite] at hev
  set F : Finset ι := hev.toFinset
  by_cases hF : F.Nonempty
  · refine ⟨max 2 (F.sup' hF (fun k ↦ ‖mobiusLiFactor a β (ρ k)‖)),
      le_trans (by norm_num) (le_max_left _ _), fun k ↦ ?_⟩
    by_cases hk : k ∈ F
    · exact (Finset.le_sup' (fun k ↦ ‖mobiusLiFactor a β (ρ k)‖) hk).trans (le_max_right _ _)
    · exact (show ‖mobiusLiFactor a β (ρ k)‖ < 2 by simpa [F] using hk).le.trans (le_max_left _ _)
  · exact ⟨2, by norm_num, fun k ↦
      (show ‖mobiusLiFactor a β (ρ k)‖ < 2 by simpa [F] using fun h ↦ hF ⟨k, h⟩).le⟩

/-- `Set.range (fun k ↦ ‖mobiusLiFactor a β (ρ k)‖)` is bounded above. -/
theorem bddAbove_range_norm_mobiusLiFactor (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    BddAbove (Set.range (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖)) := by
  obtain ⟨R, _, hR⟩ := exists_norm_mobiusLiFactor_le hB h_pole
  exact ⟨R, by rintro _ ⟨k, rfl⟩; exact hR k⟩

/-- Lagarias absolute summability: for every $n \in \mathbb{N}$,
$\sum_{k \in \iota} |\mathrm{Re}(1 - w_{a,\beta}(\rho_k)^n)| < \infty$. -/
theorem summable_abs_re_generalizedLiTerm (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) (n : ℕ) :
    Summable (fun k : ι ↦ |(generalizedLiTerm a β n (ρ k)).re|) := by
  obtain ⟨R, hR1, hR⟩ := exists_norm_mobiusLiFactor_le hB h_pole
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (((summable_abs_re_sub_one hB h_pole).mul_left (n : ℝ)).add
      ((summable_norm_sub_one_sq hB h_pole).mul_left ((n : ℝ) ^ 2 * R ^ n)))
  have hb := abs_re_one_sub_pow_le_of_norm_le hR1 (hR k) n
  rw [generalizedLiTerm]; linarith

/-- Lagarias summability of the real-part Li series for every $n \in \mathbb{N}$. -/
theorem summable_re_generalizedLiTerm (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) (n : ℕ) :
    Summable (fun k : ι ↦ (generalizedLiTerm a β n (ρ k)).re) :=
  (summable_abs_re_generalizedLiTerm hB h_pole n).of_abs

/-- Nonnegativity of `modifiedLiReSum` whenever every factor lies in the closed unit disk. -/
theorem modifiedLiReSum_nonneg_of_norm_le_one (hle : ∀ k, ‖mobiusLiFactor a β (ρ k)‖ ≤ 1)
    (n : ℕ) : 0 ≤ modifiedLiReSum a β n ρ :=
  tsum_nonneg fun k ↦ re_one_sub_pow_nonneg_of_norm_le_one (hle k) n

/-- Explicit quadratic-in-$n$ upper bound on `modifiedLiReSum` when $\|w_{a,\beta}(\rho_k)\| \le 1$
for all $k$. -/
theorem modifiedLiReSum_le_quadratic (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (hle : ∀ k, ‖mobiusLiFactor a β (ρ k)‖ ≤ 1) (n : ℕ) :
    modifiedLiReSum a β n ρ ≤
      (n : ℝ) * (∑' k : ι, |(mobiusLiFactor a β (ρ k) - 1).re|) +
        (n : ℝ) ^ 2 * (∑' k : ι, ‖mobiusLiFactor a β (ρ k) - 1‖ ^ 2) := by
  have h1 := (summable_abs_re_sub_one hB h_pole).mul_left (n : ℝ)
  have h2 := (summable_norm_sub_one_sq hB h_pole).mul_left ((n : ℝ) ^ 2)
  rw [modifiedLiReSum, ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add h1 h2]
  exact (summable_re_generalizedLiTerm hB h_pole n).tsum_le_tsum
    (fun k ↦ (le_abs_self _).trans (abs_re_one_sub_pow_le_of_norm_le_one (hle k) n)) (h1.add h2)

/-- Polynomial (quadratic) growth bound on `modifiedLiReSum` when $\|w_{a,\beta}(\rho_k)\| \le 1$
for all $k$. -/
theorem exists_poly_bound_modifiedLiReSum (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (hle : ∀ k, ‖mobiusLiFactor a β (ρ k)‖ ≤ 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ n : ℕ,
      0 ≤ modifiedLiReSum a β n ρ ∧
        modifiedLiReSum a β n ρ ≤ C₁ * (n : ℝ) + C₂ * (n : ℝ) ^ 2 := by
  refine ⟨∑' k : ι, |(mobiusLiFactor a β (ρ k) - 1).re|, tsum_nonneg fun _ ↦ abs_nonneg _,
    ∑' k : ι, ‖mobiusLiFactor a β (ρ k) - 1‖ ^ 2, tsum_nonneg fun _ ↦ sq_nonneg _, fun n ↦
    ⟨modifiedLiReSum_nonneg_of_norm_le_one hle n, ?_⟩⟩
  linarith [modifiedLiReSum_le_quadratic hB h_pole hle n]

/-- Root-test upper bound: when $\|w_{a,\beta}(\rho_k)\| \le 1$ for all $k$,
$|\lambda(n; a, \beta)|^{1/n} \le 1 + \varepsilon$ eventually for every $\varepsilon > 0$. -/
theorem forall_root_test_le_one_of_norm_le_one (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (hle : ∀ k, ‖mobiusLiFactor a β (ρ k)‖ ≤ 1) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε := by
  intro ε hε
  obtain ⟨C₁, _, C₂, _, hbound⟩ := exists_poly_bound_modifiedLiReSum hB h_pole hle
  have hinv_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have ht1 := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hinv_lt).const_mul C₁
  have ht2 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) hinv_lt).const_mul C₂
  have htsum : Tendsto (fun n : ℕ ↦
      C₁ * ((n : ℝ) ^ 1 * ((1 + ε)⁻¹) ^ n) + C₂ * ((n : ℝ) ^ 2 * ((1 + ε)⁻¹) ^ n))
      atTop (nhds 0) := by simpa using ht1.add ht2
  have hev : ∀ᶠ n : ℕ in atTop,
      C₁ * ((n : ℝ) ^ 1 * ((1 + ε)⁻¹) ^ n) + C₂ * ((n : ℝ) ^ 2 * ((1 + ε)⁻¹) ^ n) < 1 :=
    htsum.eventually (gt_mem_nhds zero_lt_one)
  refine (hev.and (eventually_ge_atTop 1)).mono fun n ⟨hlt, hn⟩ ↦ ?_
  have h1e : 0 < 1 + ε := by linarith
  have hpow : 0 < (1 + ε) ^ n := pow_pos h1e n
  have hle_pow : |modifiedLiReSum a β n ρ| ≤ (1 + ε) ^ n := by
    have ⟨hnn, hub⟩ := hbound n
    rw [abs_of_nonneg hnn]
    have hmul : (C₁ * (n : ℝ) + C₂ * (n : ℝ) ^ 2) * ((1 + ε) ^ n)⁻¹ ≤ 1 := by
      rw [← inv_pow]
      have heq : (C₁ * (n : ℝ) + C₂ * (n : ℝ) ^ 2) * ((1 + ε)⁻¹) ^ n =
          C₁ * ((n : ℝ) ^ 1 * ((1 + ε)⁻¹) ^ n) + C₂ * ((n : ℝ) ^ 2 * ((1 + ε)⁻¹) ^ n) := by ring
      rw [heq]; exact hlt.le
    have h' := mul_le_mul_of_nonneg_right hmul hpow.le
    rw [mul_assoc, inv_mul_cancel₀ hpow.ne', mul_one, one_mul] at h'
    exact hub.trans h'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ))
      ≤ ((1 + ε) ^ n) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (abs_nonneg _) hle_pow (by positivity)
    _ = (1 + ε) ^ ((n : ℝ) * (1 / (n : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1e.le]
    _ = 1 + ε := by rw [mul_one_div_cancel hn_pos.ne', Real.rpow_one]

/-! ### 5. Dirichlet Simultaneous Approximation and Unconditional Oscillation -/

/-- Dirichlet's simultaneous approximation lemma in cosine form via the pigeonhole principle:
for any finite set `S : Finset ι`, angles `θ : ι → ℝ`, and `N₀ : ℕ`, there exists `n` with
`N₀ ≤ n ≤ 6 ^ S.card * N₀` (and `1 ≤ n` when `1 ≤ N₀`) such that `cos (n * θ k) ≥ 1 / 2` for
every `k ∈ S`. -/
theorem dirichlet_simultaneous_cos_ge_half (S : Finset ι) (θ : ι → ℝ) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ n ≤ 6 ^ S.card * N₀ ∧
      ∀ k ∈ S, (1 / 2 : ℝ) ≤ Real.cos ((n : ℝ) * θ k) := by
  classical
  let α : ι → ℝ := fun k ↦ (N₀ : ℝ) * θ k / (2 * Real.pi)
  let box : Fin (6 ^ S.card + 1) → ({k // k ∈ S} → Fin 6) := fun j k ↦
    ⟨⌊6 * Int.fract ((j : ℝ) * α k.1)⌋₊,
      (Nat.floor_lt (by linarith [Int.fract_nonneg ((j : ℝ) * α k.1)])).mpr (by
        have hlt := Int.fract_lt_one ((j : ℝ) * α k.1)
        norm_num; linarith)⟩
  have hcard : Fintype.card ({k // k ∈ S} → Fin 6) < Fintype.card (Fin (6 ^ S.card + 1)) := by
    simp
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have ⟨p, q, hpq, hpq_eq⟩ :
      ∃ p q : Fin (6 ^ S.card + 1), p.val < q.val ∧ box p = box q := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
    · exact ⟨j₁, j₂, h, heq⟩
    · exact ⟨j₂, j₁, h, heq.symm⟩
  refine ⟨(q.val - p.val) * N₀, Nat.le_mul_of_pos_left N₀ (Nat.sub_pos_of_lt hpq),
    Nat.mul_le_mul_right N₀ (by have := Nat.lt_succ_iff.mp q.isLt; omega), fun k hk ↦ ?_⟩
  have hk_eq : ⌊6 * Int.fract ((p : ℝ) * α k)⌋₊ = ⌊6 * Int.fract ((q : ℝ) * α k)⌋₊ :=
    congrArg (fun f ↦ (f ⟨k, hk⟩).val) hpq_eq
  set b : ℕ := ⌊6 * Int.fract ((p : ℝ) * α k)⌋₊
  have hp_lo : (b : ℝ) ≤ 6 * Int.fract ((p : ℝ) * α k) :=
    Nat.floor_le (by linarith [Int.fract_nonneg ((p : ℝ) * α k)])
  have hp_hi : 6 * Int.fract ((p : ℝ) * α k) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_lo : (b : ℝ) ≤ 6 * Int.fract ((q : ℝ) * α k) := by
    rw [show b = ⌊6 * Int.fract ((q : ℝ) * α k)⌋₊ from hk_eq]
    exact Nat.floor_le (by linarith [Int.fract_nonneg ((q : ℝ) * α k)])
  have hq_hi : 6 * Int.fract ((q : ℝ) * α k) < (b : ℝ) + 1 := by
    rw [show b = ⌊6 * Int.fract ((q : ℝ) * α k)⌋₊ from hk_eq]; exact Nat.lt_floor_add_one _
  have hdiff : |Int.fract ((q : ℝ) * α k) - Int.fract ((p : ℝ) * α k)| < 1 / 6 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  set r : ℤ := ⌊(q : ℝ) * α k⌋ - ⌊(p : ℝ) * α k⌋
  set m : ℕ := q.val - p.val
  have hfract : (m : ℝ) * α k - (r : ℝ) =
      Int.fract ((q : ℝ) * α k) - Int.fract ((p : ℝ) * α k) := by
    simp only [m, r, Nat.cast_sub hpq.le, Int.fract, Int.cast_sub]; ring
  set δ : ℝ := (((m * N₀ : ℕ) : ℝ)) * θ k - (r : ℝ) * (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hδ_eq : δ = 2 * Real.pi * ((m : ℝ) * α k - (r : ℝ)) := by
    simp only [δ, α, Nat.cast_mul]; field_simp [hpi.ne']
  have hδ_abs : |δ| ≤ Real.pi / 3 := by
    rw [hδ_eq, abs_mul, abs_of_pos hpi, hfract]
    linarith [mul_lt_mul_of_pos_left hdiff hpi]
  have hcos_eq : Real.cos (((m * N₀ : ℕ) : ℝ) * θ k) = Real.cos |δ| := by
    have harg : (((m * N₀ : ℕ) : ℝ)) * θ k = δ + (r : ℝ) * (2 * Real.pi) := by simp [δ]
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_abs]
  rw [hcos_eq, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg δ, hδ_abs.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hδ_abs

private lemma exists_max_norm_finset_and_gap (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (h_gt : ∃ k₀, 1 < ‖mobiusLiFactor a β (ρ k₀)‖) :
    let M : ℝ := sSup (Set.range (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖))
    1 < M ∧ (∀ k : ι, ‖mobiusLiFactor a β (ρ k)‖ ≤ M) ∧
      ∃ S : Finset ι, S.Nonempty ∧
        (∀ k : ι, k ∈ S ↔ ‖mobiusLiFactor a β (ρ k)‖ = M) ∧
        ∃ R : ℝ, 1 ≤ R ∧ R < M ∧ ∀ k : ι, k ∉ S → ‖mobiusLiFactor a β (ρ k)‖ ≤ R := by
  classical
  obtain ⟨k₀, hk₀⟩ := h_gt
  set w : ι → ℂ := fun k ↦ mobiusLiFactor a β (ρ k)
  set M : ℝ := sSup (Set.range (fun k : ι ↦ ‖w k‖))
  have hle_M : ∀ k, ‖w k‖ ≤ M := fun k ↦
    le_csSup (bddAbove_range_norm_mobiusLiFactor hB h_pole) ⟨k, rfl⟩
  have h1M : 1 < M := hk₀.trans_le (hle_M k₀)
  have hten := tendsto_norm_mobiusLiFactor_cofinite hB h_pole
  have hF_fin : {k : ι | ‖w k₀‖ ≤ ‖w k‖}.Finite := by
    have hev := Filter.eventually_cofinite.mp (hten.eventually (gt_mem_nhds hk₀))
    simpa [not_lt] using hev
  set F : Finset ι := hF_fin.toFinset
  have hk₀_mem : k₀ ∈ F := by simp [F]
  obtain ⟨k_max, _, hk_max_ge⟩ := Finset.exists_max_image F (fun k ↦ ‖w k‖) ⟨k₀, hk₀_mem⟩
  have hM_eq : M = ‖w k_max‖ := by
    refine le_antisymm (csSup_le ⟨‖w k₀‖, k₀, rfl⟩ ?_) (hle_M k_max)
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ∈ F
    · exact hk_max_ge k hk
    · exact (show ‖w k‖ < ‖w k₀‖ by simpa [F] using hk).le.trans (hk_max_ge k₀ hk₀_mem)
  have hS_fin : {k : ι | ‖w k‖ = M}.Finite :=
    hF_fin.subset fun k hk ↦ by simp only [Set.mem_ofPred_eq] at hk ⊢; rw [hk]; exact hle_M k₀
  set S : Finset ι := hS_fin.toFinset
  have hS_iff : ∀ k, k ∈ S ↔ ‖w k‖ = M := fun k ↦ by simp [S]
  have hmid_gt : 1 < (1 + M) / 2 := by linarith
  have hG_fin : {k : ι | (1 + M) / 2 ≤ ‖w k‖ ∧ ‖w k‖ < M}.Finite :=
    (Filter.eventually_cofinite.mp (hten.eventually (gt_mem_nhds hmid_gt))).subset fun k hk ↦ by
      simp only [Set.mem_ofPred_eq, not_lt] at hk ⊢; exact hk.1
  set G : Finset ι := hG_fin.toFinset
  refine ⟨h1M, hle_M, S, ⟨k_max, (hS_iff k_max).mpr hM_eq.symm⟩, hS_iff, ?_⟩
  by_cases hG : G.Nonempty
  · obtain ⟨k_g, hk_g_mem, hk_g_ge⟩ := Finset.exists_max_image G (fun k ↦ ‖w k‖) hG
    have hk_g_prop : (1 + M) / 2 ≤ ‖w k_g‖ ∧ ‖w k_g‖ < M := by simpa [G] using hk_g_mem
    refine ⟨‖w k_g‖, hmid_gt.le.trans hk_g_prop.1, hk_g_prop.2, fun k hk ↦ ?_⟩
    have hlt : ‖w k‖ < M := lt_of_le_of_ne (hle_M k) (fun h ↦ hk ((hS_iff k).mpr h))
    by_cases hlo : (1 + M) / 2 ≤ ‖w k‖
    · exact hk_g_ge k (by simp [G, hlo, hlt])
    · exact (not_le.mp hlo).le.trans hk_g_prop.1
  · refine ⟨(1 + M) / 2, hmid_gt.le, by linarith, fun k hk ↦ ?_⟩
    have hlt : ‖w k‖ < M := lt_of_le_of_ne (hle_M k) (fun h ↦ hk ((hS_iff k).mpr h))
    by_contra h; push Not at h
    exact hG ⟨k, hG_fin.mem_toFinset.mpr ⟨h.le, hlt⟩⟩

private lemma exists_neg_pow_from_gap (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (h_gt : ∃ k₀, 1 < ‖mobiusLiFactor a β (ρ k₀)‖) :
    let M : ℝ := sSup (Set.range (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖))
    ∃ m : ℝ, 0 < m ∧ ∀ N₀ : ℕ, ∃ n : ℕ, max N₀ 1 ≤ n ∧
      modifiedLiReSum a β n ρ ≤ -m * M ^ n := by
  set M : ℝ := sSup (Set.range (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖))
  obtain ⟨h1M, _, S, hS_ne, hS_iff, R, hR1, hRM, hR_bound⟩ :=
    exists_max_norm_finset_and_gap hB h_pole h_gt
  set w : ι → ℂ := fun k ↦ mobiusLiFactor a β (ρ k)
  set cS : ℝ := (S.card : ℝ)
  have hcS_pos : 0 < cS := Nat.cast_pos.mpr hS_ne.card_pos
  set C₁ : ℝ := ∑' k : ι, |(w k - 1).re|
  set C₂ : ℝ := ∑' k : ι, ‖w k - 1‖ ^ 2
  have h1_sum := summable_abs_re_sub_one hB h_pole
  have h2_sum := summable_norm_sub_one_sq hB h_pole
  have hM_pos : 0 < M := zero_lt_one.trans h1M
  have hM_inv_lt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1M
  have ht0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hM_inv_lt).const_mul cS
  have ht1 := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hM_inv_lt).const_mul C₁
  have ht2 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity)
    ((div_lt_one hM_pos).mpr hRM)).const_mul C₂
  have htsum : Tendsto (fun n : ℕ ↦ cS * (M⁻¹) ^ n + C₁ * ((n : ℝ) ^ 1 * (M⁻¹) ^ n) +
      C₂ * ((n : ℝ) ^ 2 * (R / M) ^ n)) atTop (nhds 0) := by
    simpa using (ht0.add ht1).add ht2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (htsum.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < cS / 4)))
  refine ⟨cS / 4, by linarith, fun N₀ ↦ ?_⟩
  obtain ⟨n, hn_ge, _, hcos⟩ := dirichlet_simultaneous_cos_ge_half S
    (fun k ↦ Complex.arg (w k)) (max (max N₀ 1) N₁)
  refine ⟨n, (le_max_left (max N₀ 1) N₁).trans hn_ge, ?_⟩
  have hf_sum := summable_re_generalizedLiTerm hB h_pole n
  rw [modifiedLiReSum, ← hf_sum.sum_add_tsum_compl (s := S)]
  have hmain : ∑ k ∈ S, (generalizedLiTerm a β n (ρ k)).re ≤ cS - (cS / 2) * M ^ n := by
    calc ∑ k ∈ S, (generalizedLiTerm a β n (ρ k)).re
        ≤ ∑ _k ∈ S, (1 - (1 / 2 : ℝ) * M ^ n) := Finset.sum_le_sum fun k hk ↦ by
          rw [re_generalizedLiTerm_eq_cos, (hS_iff k).mp hk]
          nlinarith [hcos k hk, pow_nonneg hM_pos.le n]
      _ = cS - (cS / 2) * M ^ n := by simp only [Finset.sum_const, nsmul_eq_mul, cS]; ring
  set g : ι → ℝ := fun k ↦ (n : ℝ) * |(w k - 1).re| + (n : ℝ) ^ 2 * R ^ n * ‖w k - 1‖ ^ 2
  have hg_sum : Summable g := (h1_sum.mul_left (n : ℝ)).add (h2_sum.mul_left ((n : ℝ) ^ 2 * R ^ n))
  have hrem : ∑' k : ↑(S : Set ι)ᶜ, (generalizedLiTerm a β n (ρ k)).re ≤
      (n : ℝ) * C₁ + (n : ℝ) ^ 2 * R ^ n * C₂ := by
    have h1 : ∑' k : ↑(S : Set ι)ᶜ, (generalizedLiTerm a β n (ρ k)).re ≤
        ∑' k : ↑(S : Set ι)ᶜ, g k :=
      (hf_sum.subtype (· ∈ (S : Set ι)ᶜ)).tsum_le_tsum (fun k ↦ by
        have hk_not : k.1 ∉ S := fun hm ↦ k.2 (Finset.mem_coe.mpr hm)
        have hle := (le_abs_self _).trans
          (abs_re_one_sub_pow_le_of_norm_le hR1 (hR_bound k.1 hk_not) n)
        rw [generalizedLiTerm]; linarith) (hg_sum.subtype (· ∈ (S : Set ι)ᶜ))
    have h2 : ∑' k : ↑(S : Set ι)ᶜ, g k ≤ ∑' k : ι, g k :=
      Summable.tsum_subtype_le g (S : Set ι)ᶜ (fun k ↦ by positivity) hg_sum
    refine h1.trans (h2.trans ?_)
    rw [Summable.tsum_add (h1_sum.mul_left (n : ℝ)) (h2_sum.mul_left ((n : ℝ) ^ 2 * R ^ n)),
      tsum_mul_left, tsum_mul_left]
  have hMpow_pos : 0 < M ^ n := pow_pos hM_pos n
  have hsmall : cS * (M⁻¹) ^ n + C₁ * ((n : ℝ) ^ 1 * (M⁻¹) ^ n) +
      C₂ * ((n : ℝ) ^ 2 * (R / M) ^ n) < cS / 4 :=
    hN₁ n ((le_max_right (max N₀ 1) N₁).trans hn_ge)
  have hdom : cS + (n : ℝ) * C₁ + (n : ℝ) ^ 2 * R ^ n * C₂ ≤ (cS / 4) * M ^ n := by
    refine (div_le_iff₀ hMpow_pos).mp ?_
    have hrew : (cS + (n : ℝ) * C₁ + (n : ℝ) ^ 2 * R ^ n * C₂) / M ^ n =
        cS * (M⁻¹) ^ n + C₁ * ((n : ℝ) ^ 1 * (M⁻¹) ^ n) +
          C₂ * ((n : ℝ) ^ 2 * (R / M) ^ n) := by
      rw [inv_pow, div_pow]; field_simp [hMpow_pos.ne']
    rw [hrew]; exact hsmall.le
  linarith

/-- Unconditional exponential oscillation theorem: whenever Blaschke convergence and pole exclusion
hold and some factor satisfies $\|w_{a,\beta}(\rho_{k_0})\| > 1$, for every $\varepsilon < \log M$
($M = \sup_k \|w_{a,\beta}(\rho_k)\|$), every $c > 0$, and every $N_0 \in \mathbb{N}$, there exists
$n \ge \max(N_0, 1)$ with $\mathrm{Re}\,\lambda(n; a, \beta) < -c e^{\varepsilon n}$. -/
theorem exists_neg_exp_of_exists_norm_gt_one (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (h_gt : ∃ k₀, 1 < ‖mobiusLiFactor a β (ρ k₀)‖)
    {ε : ℝ} (hε : ε < Real.log (sSup (Set.range (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖))))
    {c : ℝ} (hc : 0 < c) (N₀ : ℕ) :
    ∃ n : ℕ, max N₀ 1 ≤ n ∧ modifiedLiReSum a β n ρ < -c * Real.exp (ε * (n : ℝ)) := by
  set M : ℝ := sSup (Set.range (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖))
  obtain ⟨h1M, _⟩ := exists_max_norm_finset_and_gap hB h_pole h_gt
  have hM_pos : 0 < M := zero_lt_one.trans h1M
  obtain ⟨m, hm_pos, hneg⟩ := exists_neg_pow_from_gap hB h_pole h_gt
  have hexp_lt : Real.exp ε < M := by
    have h := Real.exp_lt_exp.mpr hε; rwa [Real.exp_log hM_pos] at h
  have ht : Tendsto (fun n : ℕ ↦ c * (Real.exp ε / M) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hM_pos).mpr hexp_lt)).const_mul c
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hm_pos))
  obtain ⟨n, hn_ge, hle⟩ := hneg (max N₀ N₁)
  refine ⟨n, (max_le_max_right 1 (le_max_left N₀ N₁)).trans hn_ge, ?_⟩
  have hMpow_pos : 0 < M ^ n := pow_pos hM_pos n
  have hmul := mul_lt_mul_of_pos_right
    (hN₁ n ((le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hn_ge))) hMpow_pos
  rw [div_pow] at hmul
  have hsimp : c * (Real.exp ε ^ n / M ^ n) * M ^ n = c * Real.exp (ε * (n : ℝ)) := by
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) ε]; field_simp [hMpow_pos.ne']
  rw [hsimp] at hmul; linarith

/-- Root-test failure whenever some factor lies strictly outside the closed unit disk. -/
theorem exists_root_test_gt_one_of_exists_norm_gt_one (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (h_gt : ∃ k₀, 1 < ‖mobiusLiFactor a β (ρ k₀)‖) :
    ∃ ε : ℝ, 0 < ε ∧
      ¬ (∀ᶠ n : ℕ in atTop, |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε) := by
  set M : ℝ := sSup (Set.range (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖))
  obtain ⟨h1M, _⟩ := exists_max_norm_finset_and_gap hB h_pole h_gt
  have hM_pos : 0 < M := zero_lt_one.trans h1M
  obtain ⟨m, hm_pos, hneg⟩ := exists_neg_pow_from_gap hB h_pole h_gt
  refine ⟨(M - 1) / 2, by linarith, fun hev ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have h1e_pos : 0 < 1 + (M - 1) / 2 := by linarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hM_pos).mpr (by linarith : 1 + (M - 1) / 2 < M))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hm_pos))
  obtain ⟨n, hn_ge, hle⟩ := hneg (max N₀ N₁)
  have hn_N0 : N₀ ≤ n := (le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hn_ge)
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (by have := (le_max_right (max N₀ N₁) 1).trans hn_ge; omega)
  have hMpow_pos : 0 < M ^ n := pow_pos hM_pos n
  have hpow_lt : (1 + (M - 1) / 2) ^ n < m * M ^ n := by
    have hmul := mul_lt_mul_of_pos_right
      (hN₁ n ((le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hn_ge))) hMpow_pos
    rwa [div_pow, div_mul_cancel₀ _ hMpow_pos.ne'] at hmul
  have habs_gt : (1 + (M - 1) / 2) ^ n < |modifiedLiReSum a β n ρ| := by
    rw [abs_of_neg (by nlinarith : modifiedLiReSum a β n ρ < 0)]; linarith
  have hroot_gt : 1 + (M - 1) / 2 < |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) := by
    calc 1 + (M - 1) / 2
        = (1 + (M - 1) / 2) ^ ((n : ℝ) * (1 / (n : ℝ))) := by
          rw [mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ = ((1 + (M - 1) / 2) ^ n) ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1e_pos.le]
      _ < |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) :=
          Real.rpow_lt_rpow (pow_nonneg h1e_pos.le n) habs_gt (by positivity)
  linarith [hN₀ n hn_N0]

/-! ### 6. Main Unconditional TFAE Theorems -/

/-- Norm-level four-way Bombieri–Lagarias equivalence for arbitrary real parameters $(a, \beta)$
and any Blaschke-convergent multiset avoiding $2\beta - a$. -/
theorem norm_le_one_tfae (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    [ ∀ k : ι, ‖mobiusLiFactor a β (ρ k)‖ ≤ 1,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε ].TFAE := by
  tfae_have 1 → 2 := fun hle n _ ↦ modifiedLiReSum_nonneg_of_norm_le_one hle n
  tfae_have 2 → 3 := fun hpos ε _ ↦ ⟨1, zero_lt_one, fun n hn ↦ by
    linarith [hpos n hn, (Real.exp_pos (ε * (n : ℝ))).le]⟩
  tfae_have 3 → 1 := by
    intro hbound; by_contra hnot; push Not at hnot
    obtain ⟨h1M, _⟩ := exists_max_norm_finset_and_gap hB h_pole hnot
    set M : ℝ := sSup (Set.range (fun k : ι ↦ ‖mobiusLiFactor a β (ρ k)‖))
    have hlog : 0 < Real.log M := Real.log_pos h1M
    obtain ⟨c, hc, hc_bound⟩ := hbound (Real.log M / 2) (by linarith)
    obtain ⟨n, hn_ge, hlt⟩ := exists_neg_exp_of_exists_norm_gt_one hB h_pole hnot
      (show Real.log M / 2 < Real.log M by linarith) hc 1
    linarith [hc_bound n ((le_max_right 1 1).trans hn_ge)]
  tfae_have 1 → 4 := fun hle ↦ forall_root_test_le_one_of_norm_le_one hB h_pole hle
  tfae_have 4 → 1 := by
    intro hroot; by_contra hnot; push Not at hnot
    obtain ⟨ε, hε, hfail⟩ := exists_root_test_gt_one_of_exists_norm_gt_one hB h_pole hnot
    exact hfail (hroot ε hε)
  tfae_finish

/-- Unconditional modified Bombieri–Lagarias equivalence for $a < \beta$:
$\mathrm{Re}(\rho_k) \le \beta$ for all $k$ is equivalent to nonnegativity of the modified Li sums,
sub-exponential lower bounds, and the root-test bound $\le 1 + \varepsilon$. -/
theorem modified_bombieri_lagarias_tfae (hab : a < β) (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    [ ∀ k : ι, (ρ k).re ≤ β,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε ].TFAE := by
  have heq : (∀ k : ι, (ρ k).re ≤ β) = (∀ k : ι, ‖mobiusLiFactor a β (ρ k)‖ ≤ 1) :=
    propext (forall_congr' fun k ↦ (norm_mobiusLiFactor_le_one_iff_of_lt hab (h_pole k)).symm)
  rw [heq]; exact norm_le_one_tfae hB h_pole

/-- Dual unconditional modified Bombieri–Lagarias equivalence for $\beta < a$: the half-plane
inequality flips to $\beta \le \mathrm{Re}(\rho_k)$, while the Li-sum conditions remain
nonnegativity (`0 ≤`), exponential lower bounds (`-c * exp(ε * n) ≤`), and root-test `≤ 1 + ε`. -/
theorem modified_bombieri_lagarias_tfae_of_lt (hab : β < a) (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0) :
    [ ∀ k : ι, β ≤ (ρ k).re,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε ].TFAE := by
  have heq : (∀ k : ι, β ≤ (ρ k).re) = (∀ k : ι, ‖mobiusLiFactor a β (ρ k)‖ ≤ 1) :=
    propext (forall_congr' fun k ↦ (norm_mobiusLiFactor_le_one_iff_of_gt hab (h_pole k)).symm)
  rw [heq]; exact norm_le_one_tfae hB h_pole

private lemma symmetric_re_tfae (hab : a ≠ β) (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (h_sym : ∀ k : ι, ∃ k' : ι, (ρ k').re = 2 * β - (ρ k).re) :
    [ ∀ k : ι, (ρ k).re = β,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε ].TFAE := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have heq : (∀ k : ι, (ρ k).re = β) = (∀ k : ι, (ρ k).re ≤ β) := propext
      ⟨fun h k ↦ (h k).le, fun h k ↦ le_antisymm (h k)
        (by obtain ⟨k', hk'⟩ := h_sym k; linarith [h k'])⟩
    rw [heq]; exact modified_bombieri_lagarias_tfae hlt hB h_pole
  · have heq : (∀ k : ι, (ρ k).re = β) = (∀ k : ι, β ≤ (ρ k).re) := propext
      ⟨fun h k ↦ (h k).ge, fun h k ↦ le_antisymm
        (by obtain ⟨k', hk'⟩ := h_sym k; linarith [h k']) (h k)⟩
    rw [heq]; exact modified_bombieri_lagarias_tfae_of_lt hgt hB h_pole

/-- Unconditional four-way equivalence for a multiset closed under conjugate reflection
$\rho \mapsto 2\beta - \overline{\rho}$ and any parameter $a \ne \beta$. -/
theorem symmetric_conj_refl_tfae (hab : a ≠ β) (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (h_sym : ∀ k : ι, ∃ k' : ι, ρ k' = 2 * (β : ℂ) - starRingEnd ℂ (ρ k)) :
    [ ∀ k : ι, (ρ k).re = β,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε ].TFAE :=
  symmetric_re_tfae hab hB h_pole fun k ↦ by obtain ⟨k', hk'⟩ := h_sym k; exact ⟨k', by simp [hk']⟩

/-- Unconditional four-way equivalence for a multiset closed under point reflection
$\rho \mapsto 2\beta - \rho$ and any parameter $a \ne \beta$. -/
theorem symmetric_refl_tfae (hab : a ≠ β) (hB : HasBlaschkeConvergence a β ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 2 * (β : ℂ) ≠ 0)
    (h_sym : ∀ k : ι, ∃ k' : ι, ρ k' = 2 * (β : ℂ) - ρ k) :
    [ ∀ k : ι, (ρ k).re = β,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ modifiedLiReSum a β n ρ,
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, |modifiedLiReSum a β n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε ].TFAE :=
  symmetric_re_tfae hab hB h_pole fun k ↦ by obtain ⟨k', hk'⟩ := h_sym k; exact ⟨k', by simp [hk']⟩

/-- Critical-line specialization ($\beta = 1/2$) of `symmetric_conj_refl_tfae` for $a \ne 1/2$. -/
theorem critical_line_tfae (ha : a ≠ 1 / 2) (hB : HasBlaschkeConvergence a (1 / 2) ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 1 ≠ 0)
    (h_sym : ∀ k : ι, ∃ k' : ι, ρ k' = 1 - starRingEnd ℂ (ρ k)) :
    [ ∀ k : ι, (ρ k).re = 1 / 2,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ modifiedLiCoeffRe a n ρ,
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ modifiedLiCoeffRe a n ρ,
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, |modifiedLiCoeffRe a n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε ].TFAE := by
  simpa only [modifiedLiCoeffRe_def] using symmetric_conj_refl_tfae ha hB
    (fun k ↦ by rw [two_mul_half_cast]; exact h_pole k)
    (fun k ↦ by rw [two_mul_half_cast]; exact h_sym k)

/-- Critical-line specialization ($\beta = 1/2$) of `symmetric_refl_tfae` for $a \ne 1/2$. -/
theorem critical_line_refl_tfae (ha : a ≠ 1 / 2) (hB : HasBlaschkeConvergence a (1 / 2) ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 1 ≠ 0)
    (h_sym : ∀ k : ι, ∃ k' : ι, ρ k' = 1 - ρ k) :
    [ ∀ k : ι, (ρ k).re = 1 / 2,
      ∀ n : ℕ, 1 ≤ n → 0 ≤ modifiedLiCoeffRe a n ρ,
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ modifiedLiCoeffRe a n ρ,
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, |modifiedLiCoeffRe a n ρ| ^ (1 / (n : ℝ)) ≤ 1 + ε ].TFAE := by
  simpa only [modifiedLiCoeffRe_def] using symmetric_refl_tfae ha hB
    (fun k ↦ by rw [two_mul_half_cast]; exact h_pole k)
    (fun k ↦ by rw [two_mul_half_cast]; exact h_sym k)

private lemma exp_lower_of_poly_lower {f : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hpoly : ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ^ d ≤ f n) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → -c * Real.exp (ε * (n : ℝ)) ≤ f n := by
  intro ε hε
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one d (Real.exp_pos (-ε)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  set B : ℝ := max 1 ((Finset.range (N + 1)).sup' (by simp) (fun k : ℕ ↦ (k : ℝ) ^ d))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hle_B : ∀ n : ℕ, (n : ℝ) ^ d ≤ B * Real.exp (ε * (n : ℝ)) := by
    intro n
    have hexp_pos : 0 < Real.exp (ε * (n : ℝ)) := Real.exp_pos _
    by_cases hn : n < N + 1
    · have h1 : (n : ℝ) ^ d ≤ B := (Finset.le_sup' (f := fun k : ℕ ↦ (k : ℝ) ^ d)
        (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      have h2 : 1 ≤ Real.exp (ε * (n : ℝ)) := Real.one_le_exp (by positivity)
      calc (n : ℝ) ^ d ≤ B := h1
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * Real.exp (ε * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (by linarith)
    · have hlt := hN n (by omega)
      have hpow : (Real.exp (-ε)) ^ n = (Real.exp (ε * (n : ℝ)))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      rw [hpow] at hlt
      have h' := mul_le_mul_of_nonneg_right hlt.le hexp_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one, one_mul] at h'
      nlinarith
  refine ⟨max |C| 1 * B, by positivity, fun n hn ↦ ?_⟩
  have hC : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_left (hle_B n) (by positivity : 0 ≤ max |C| 1)
  have hpow_nn : 0 ≤ (n : ℝ) ^ d := by positivity
  nlinarith [hpoly n hn]

/-- Any one-sided polynomial lower bound $-C n^d \le \mathrm{Re}\,\lambda(n, a)$ forces all zeros
of a conjugate-reflection-invariant Blaschke-convergent multiset onto the critical line
$\mathrm{Re}(\rho) = 1/2$. -/
theorem forall_re_eq_of_isBigO_poly (ha : a ≠ 1 / 2) (hB : HasBlaschkeConvergence a (1 / 2) ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 1 ≠ 0)
    (h_sym : ∀ k : ι, ∃ k' : ι, ρ k' = 1 - starRingEnd ℂ (ρ k))
    (C : ℝ) (d : ℕ) (hpoly : ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ^ d ≤ modifiedLiCoeffRe a n ρ) :
    ∀ k : ι, (ρ k).re = 1 / 2 :=
  ((critical_line_tfae ha hB h_pole h_sym).out 1 3).mpr (exp_lower_of_poly_lower hpoly)

/-- Any two-sided polynomial growth bound $|\mathrm{Re}\,\lambda(n, a)| \le C (1 + n)^d$ forces
all zeros of a conjugate-reflection-invariant Blaschke-convergent multiset onto
$\mathrm{Re}(\rho) = 1/2$. -/
theorem forall_re_eq_of_abs_poly_bound (ha : a ≠ 1 / 2) (hB : HasBlaschkeConvergence a (1 / 2) ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 1 ≠ 0)
    (h_sym : ∀ k : ι, ∃ k' : ι, ρ k' = 1 - starRingEnd ℂ (ρ k))
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hpoly : ∀ n : ℕ, 1 ≤ n → |modifiedLiCoeffRe a n ρ| ≤ C * (1 + (n : ℝ)) ^ d) :
    ∀ k : ι, (ρ k).re = 1 / 2 := by
  refine forall_re_eq_of_isBigO_poly ha hB h_pole h_sym (C * (2 : ℝ) ^ d) d fun n hn ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1n : (1 + (n : ℝ)) ^ d ≤ (2 * (n : ℝ)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  have hlow := (abs_le.mp (hpoly n hn)).1
  rw [mul_pow] at h1n; nlinarith

/-- Point-reflection variant of `forall_re_eq_of_isBigO_poly`. -/
theorem forall_re_eq_of_isBigO_poly_refl (ha : a ≠ 1 / 2)
    (hB : HasBlaschkeConvergence a (1 / 2) ρ)
    (h_pole : ∀ k, ρ k + (a : ℂ) - 1 ≠ 0)
    (h_sym : ∀ k : ι, ∃ k' : ι, ρ k' = 1 - ρ k)
    (C : ℝ) (d : ℕ) (hpoly : ∀ n : ℕ, 1 ≤ n → -C * (n : ℝ) ^ d ≤ modifiedLiCoeffRe a n ρ) :
    ∀ k : ι, (ρ k).re = 1 / 2 :=
  ((critical_line_refl_tfae ha hB h_pole h_sym).out 1 3).mpr (exp_lower_of_poly_lower hpoly)

end BlaschkeTheory

/-! ### 7. Non-Vacuity Witnesses and Source Discrepancy Counterexamples -/

/-- Positive non-vacuity witness on an infinite `[Nontrivial]` index type `ℕ`: the sequence
$\rho_k = 1/2 + (k + 1) i$ satisfies `HasBlaschkeConvergence` for every $(a, \beta)$. -/
theorem hasBlaschkeConvergence_witness_nat (a β : ℝ) :
    HasBlaschkeConvergence a β
      (fun k : ℕ ↦ (1 / 2 : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.I) := by
  rw [hasBlaschkeConvergence_iff_unshifted]
  have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hp.mul_left (3 / 2 : ℝ))
  have hre : ((1 / 2 : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.I).re = 1 / 2 := by simp
  have hnorm_ge : (k : ℝ) + 1 ≤ ‖(1 / 2 : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖ :=
    calc (k : ℝ) + 1 = ((1 / 2 : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im := by simp
      _ ≤ ‖(1 / 2 : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖ := Complex.im_le_norm _
  rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-- Negative non-vacuity witness on `ℕ`: the constant sequence $\rho_k = 0$ fails
`HasBlaschkeConvergence` for every $(a, \beta)$. -/
theorem not_hasBlaschkeConvergence_zero_nat (a β : ℝ) :
    ¬ HasBlaschkeConvergence a β (fun _ : ℕ ↦ (0 : ℂ)) := by
  rw [hasBlaschkeConvergence_iff_unshifted]
  intro h
  have ht := h.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  have hconst : (fun _ : ℕ ↦ (1 + |((0 : ℂ)).re|) / (1 + ‖(0 : ℂ)‖) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext; simp
  rw [hconst] at ht
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) ht
  norm_num at h10

/-- Erratum 1 witness: at $a = 0, \beta = 1/2$, $a - 2\beta = -1$ is not a pole of
`mobiusLiFactor`, whereas $2\beta - a = 1$ is the actual pole where the denominator vanishes. -/
theorem pole_misprint_counterexample :
    (((-1 : ℂ) + (0 : ℝ) - 2 * ((1 / 2 : ℝ) : ℂ)) ≠ 0) ∧
      ((1 : ℂ) + (0 : ℝ) - 2 * ((1 / 2 : ℝ) : ℂ) = 0) := by
  constructor <;> norm_num

private lemma mobius_half_pm_I_div_two :
    mobiusLiFactor 0 (1 / 2) (1 / 2 + Complex.I / 2) = -Complex.I ∧
    mobiusLiFactor 0 (1 / 2) (1 / 2 - Complex.I / 2) = Complex.I ∧
    mobiusLiFactor 1 (1 / 2) (1 / 2 + Complex.I / 2) = Complex.I ∧
    mobiusLiFactor 1 (1 / 2) (1 / 2 - Complex.I / 2) = -Complex.I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [mobiusLiFactor]; push_cast
    rw [div_eq_iff (by intro h; have := congrArg Complex.re h; norm_num at this)]
    ring_nf; simp [Complex.I_sq]; ring

/-- Erratum 2 witness: for `ρ = ![1/2 + I/2, 1/2 - I/2]` at $a = 0, \beta = 1/2$, every zero has
$\mathrm{Re}(\rho_k) = 1/2$ (not strictly $< 1/2$), every modified Li coefficient is nonnegative,
and `modifiedLiCoeffRe 0 4 ρ = 0` (refuting strict positivity on the critical line). -/
theorem critical_line_zero_term_witness :
    let ρ : Fin 2 → ℂ := ![1 / 2 + Complex.I / 2, 1 / 2 - Complex.I / 2]
    HasBlaschkeConvergence 0 (1 / 2) ρ ∧
      (∀ k, ρ k + (0 : ℝ) - 1 ≠ 0) ∧
      (∀ k, (ρ k).re = 1 / 2) ∧
      (∀ n : ℕ, 0 ≤ modifiedLiCoeffRe 0 n ρ) ∧
      modifiedLiCoeffRe 0 4 ρ = 0 := by
  intro ρ
  obtain ⟨hw0, hw1, _, _⟩ := mobius_half_pm_I_div_two
  refine ⟨hasSum_fintype _ |>.summable, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> (intro h; have := congrArg Complex.re h; simp [ρ] at this; norm_num at this)
  · intro k; fin_cases k <;> simp [ρ]
  · intro n
    refine modifiedLiReSum_nonneg_of_norm_le_one (fun k ↦ ?_) n
    fin_cases k
    · change ‖mobiusLiFactor 0 (1 / 2) (1 / 2 + Complex.I / 2)‖ ≤ 1
      rw [hw0, norm_neg, Complex.norm_I]
    · change ‖mobiusLiFactor 0 (1 / 2) (1 / 2 - Complex.I / 2)‖ ≤ 1
      rw [hw1, Complex.norm_I]
  · rw [modifiedLiCoeffRe, modifiedLiReSum, tsum_fintype, Fin.sum_univ_two]
    change (generalizedLiTerm 0 (1 / 2) 4 (1 / 2 + Complex.I / 2)).re +
      (generalizedLiTerm 0 (1 / 2) 4 (1 / 2 - Complex.I / 2)).re = 0
    simp only [generalizedLiTerm, hw0, hw1]
    norm_num [pow_succ, Complex.I_sq]

/-- Erratum 3 witness: for $\beta = 1/2 < 1 = a$ and `ρ = ![1/2 + I/2, 1/2 - I/2]`, every zero
lies on $\mathrm{Re}(\rho_k) = 1/2$, yet `modifiedLiCoeffRe 1 1 ρ = 2 > 0`, refuting the claimed
$\le 0$ sign reversal for $\beta < a$. -/
theorem footnote_sign_flip_counterexample :
    let ρ : Fin 2 → ℂ := ![1 / 2 + Complex.I / 2, 1 / 2 - Complex.I / 2]
    ((1 / 2 : ℝ) < 1) ∧
      HasBlaschkeConvergence 1 (1 / 2) ρ ∧
      (∀ k, ρ k + (1 : ℝ) - 1 ≠ 0) ∧
      (∀ k, (ρ k).re = 1 / 2) ∧
      modifiedLiCoeffRe 1 1 ρ = 2 := by
  intro ρ
  obtain ⟨_, _, hw0, hw1⟩ := mobius_half_pm_I_div_two
  refine ⟨by norm_num, hasSum_fintype _ |>.summable, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> (intro h; have := congrArg Complex.re h; simp [ρ] at this)
  · intro k; fin_cases k <;> simp [ρ]
  · rw [modifiedLiCoeffRe, modifiedLiReSum, tsum_fintype, Fin.sum_univ_two]
    change (generalizedLiTerm 1 (1 / 2) 1 (1 / 2 + Complex.I / 2)).re +
      (generalizedLiTerm 1 (1 / 2) 1 (1 / 2 - Complex.I / 2)).re = 2
    simp only [generalizedLiTerm, pow_one, hw0, hw1]; norm_num

/-- Subsequence-oscillation witness: for `ρ = ![2, 2/3]` at $a = 0, \beta = 1/2$, both zeros
satisfy $\mathrm{Re}(\rho_k) > 1/2$ with Möbius factors $2$ and $-2$, so the modified Li
coefficients equal $+2 > 0$ at every odd index $2m + 1$ while diverging exponentially negatively
as $2 - 2 \cdot 4^m$ at even indices $2m$. -/
theorem subsequence_oscillation_witness :
    let ρ : Fin 2 → ℂ := ![(2 : ℂ), (2 / 3 : ℂ)]
    (∀ k, (1 / 2 : ℝ) < (ρ k).re) ∧
      (∀ m : ℕ, modifiedLiCoeffRe 0 (2 * m + 1) ρ = 2) ∧
      (∀ m : ℕ, modifiedLiCoeffRe 0 (2 * m) ρ = 2 - 2 * (4 : ℝ) ^ m) := by
  intro ρ
  have hw0 : mobiusLiFactor 0 (1 / 2) (2 : ℂ) = 2 := by rw [mobiusLiFactor]; norm_num
  have hw1 : mobiusLiFactor 0 (1 / 2) (2 / 3 : ℂ) = -2 := by rw [mobiusLiFactor]; norm_num
  refine ⟨fun k ↦ by fin_cases k <;> simp [ρ] <;> norm_num, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [modifiedLiCoeffRe, modifiedLiReSum, tsum_fintype, Fin.sum_univ_two]
    change (generalizedLiTerm 0 (1 / 2) (2 * m + 1) (2 : ℂ)).re +
      (generalizedLiTerm 0 (1 / 2) (2 * m + 1) (2 / 3 : ℂ)).re = 2
    simp only [generalizedLiTerm, hw0, hw1]
    have hpow : (-2 : ℂ) ^ (2 * m + 1) = -(2 : ℂ) ^ (2 * m + 1) := by
      rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
    rw [hpow, Complex.sub_re, Complex.sub_re, Complex.one_re, Complex.neg_re]; ring
  · rw [modifiedLiCoeffRe, modifiedLiReSum, tsum_fintype, Fin.sum_univ_two]
    change (generalizedLiTerm 0 (1 / 2) (2 * m) (2 : ℂ)).re +
      (generalizedLiTerm 0 (1 / 2) (2 * m) (2 / 3 : ℂ)).re = 2 - 2 * (4 : ℝ) ^ m
    simp only [generalizedLiTerm, hw0, hw1]
    have hpow : (-2 : ℂ) ^ (2 * m) = (2 : ℂ) ^ (2 * m) := by
      rw [neg_pow, Even.neg_one_pow ⟨m, by ring⟩, one_mul]
    have h2m : ((2 : ℂ) ^ (2 * m)).re = (4 : ℝ) ^ m := by
      have hc : (2 : ℂ) ^ (2 * m) = (((4 : ℝ) ^ m : ℝ) : ℂ) := by rw [pow_mul]; norm_num
      rw [hc, Complex.ofReal_re]
    rw [hpow, Complex.sub_re, Complex.one_re, h2m]; ring

end

end SelbergClass

end
