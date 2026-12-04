/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unramified Satake Characteristic Operators and Godement–Jacquet Local Euler Factors

Algebraic and complex-analytic theory of unramified local standard $L$-factors for
$\mathrm{GL}_n$, complete homogeneous symmetric polynomials in Satake parameters, and the
unramified Godement–Jacquet matrix-valuation series matching identity (Godement–Jacquet 1972 §6,
Bump 1997 Proposition 3.1.3 and Theorem 3.3.1, Goldfeld–Hundley Chapter 10):

* **Entire uniformizer complex powers and Satake characteristic operators**:
  `GodementJacquet.SatakeEuler.qPowNeg` models $q^{-s} = \exp(-s \log q)$ as an entire function of
  $s \in \mathbb{C}$ satisfying exact exponent laws and agreeing with `(q : ℂ) ^ (-s)` for $q > 0$
  (`GodementJacquet.SatakeEuler.qPowNeg_eq_cpow`); `GodementJacquet.SatakeEuler.satakeCharMatrix`
  and `GodementJacquet.SatakeEuler.unramifiedLocalL` define $I_n - q^{-s}\,\mathrm{diag}(\alpha)$
  and $L_v(s, \alpha) = \mathrm{det}(I_n - q^{-s}\,\mathrm{diag}(\alpha))^{-1}$;
* **Valuation shells and complete homogeneous symmetric polynomials**:
  `GodementJacquet.SatakeEuler.multiIndexWeight`, `GodementJacquet.SatakeEuler.valuationShell`,
  and `GodementJacquet.SatakeEuler.completeSymmPoly` construct $\{k \in \mathbb{N}^n \mid
  \sum_i k_i = m\}$ and $h_m(\alpha_1, \dots, \alpha_n)$, proving $h_0(\alpha) = 1$,
  $h_1(\alpha) = \sum_i \alpha_i = \mathrm{tr}(\mathrm{diag}(\alpha))$, permutation invariance,
  homogeneity, and step recurrences;
* **Unramified local Godement–Jacquet valuation series matching**:
  `GodementJacquet.SatakeEuler.tsum_unramifiedZetaTerm_eq_unramifiedLocalL` and
  `GodementJacquet.SatakeEuler.tsum_completeSymmPoly_eq_unramifiedLocalL` prove absolute
  convergence and exact equality of both the $n$-fold Cartan valuation sum and the grouped series
  $\sum_{m=0}^\infty h_m(\alpha)\,q^{-ms}$ with $L_v(s, \alpha)$ on $\|\alpha_i q^{-s}\| < 1$;
* **Analytic regularity, convergence half-planes, contragredient duality, and partial Euler
  products**: non-vanishing and complex differentiability, Ramanujan ($\mathrm{Re}(s) > 0$) and
  Jacquet–Shalika ($\mathrm{Re}(s) \ge 1/2$, hence $\mathrm{Re}(s) \ge 1$) half-planes,
  contragredient Satake duality and unitary conjugation, and partial global Euler products
  $L_T(s, \pi)$ with $T$-adic multi-place Godement–Jacquet series matching;
* **Classical $\mathrm{GL}_2$ Hecke witness and boundary sharpness**: quadratic Hecke Euler
  polynomial, explicit dyadic evaluation $L_2(1, (i, -i)) = 4/5$, and pole/divergence at $\|\alpha_0
  q^{-0}\| = 1$.

## Main declarations

- `GodementJacquet.SatakeEuler.qPowNeg`, `GodementJacquet.SatakeEuler.qPowNeg_eq_cpow`,
  `GodementJacquet.SatakeEuler.norm_qPowNeg`
- `GodementJacquet.SatakeEuler.satakeCharMatrix`,
  `GodementJacquet.SatakeEuler.det_satakeCharMatrix`,
  `GodementJacquet.SatakeEuler.unramifiedLocalL`,
  `GodementJacquet.SatakeEuler.unramifiedLocalL_eq_prod`
- `GodementJacquet.SatakeEuler.multiIndexWeight`, `GodementJacquet.SatakeEuler.valuationShell`,
  `GodementJacquet.SatakeEuler.mem_valuationShell_iff_sum`,
  `GodementJacquet.SatakeEuler.completeSymmPoly`,
  `GodementJacquet.SatakeEuler.completeSymmPoly_one_eq_trace`,
  `GodementJacquet.SatakeEuler.completeSymmPoly_comp_equiv`,
  `GodementJacquet.SatakeEuler.completeSymmPoly_succ_vars`,
  `GodementJacquet.SatakeEuler.completeSymmPoly_succ_succ`
- `GodementJacquet.SatakeEuler.unramifiedZetaTerm`,
  `GodementJacquet.SatakeEuler.summable_norm_unramifiedZetaTerm`,
  `GodementJacquet.SatakeEuler.tsum_unramifiedZetaTerm_eq_unramifiedLocalL`,
  `GodementJacquet.SatakeEuler.tsum_completeSymmPoly_eq_unramifiedLocalL`
- `GodementJacquet.SatakeEuler.unramifiedLocalL_ne_zero`,
  `GodementJacquet.SatakeEuler.differentiableAt_unramifiedLocalL`,
  `GodementJacquet.SatakeEuler.ramanujan_halfPlane_convergence`,
  `GodementJacquet.SatakeEuler.jacquetShalika_halfPlane_convergence`
- `GodementJacquet.SatakeEuler.contragredientSatake`,
  `GodementJacquet.SatakeEuler.det_satakeCharMatrix_contragredient`,
  `GodementJacquet.SatakeEuler.contragredientSatake_eq_conj_of_unitary`,
  `GodementJacquet.SatakeEuler.unramifiedLocalL_contragredient_conj`
- `GodementJacquet.SatakeEuler.partialStandardL`,
  `GodementJacquet.SatakeEuler.partialStandardL_union_disjoint`,
  `GodementJacquet.SatakeEuler.multiPlaceZetaTerm`,
  `GodementJacquet.SatakeEuler.tsum_multiPlaceZetaTerm_eq_partialStandardL`
- `GodementJacquet.SatakeEuler.det_satakeCharMatrix_rank_two`,
  `GodementJacquet.SatakeEuler.dyadicTemperedWitness`,
  `GodementJacquet.SatakeEuler.unramifiedLocalL_dyadicTemperedWitness_one`,
  `GodementJacquet.SatakeEuler.det_satakeCharMatrix_zero_eq_zero`,
  `GodementJacquet.SatakeEuler.not_summable_unramifiedZetaTerm_trivial_zero`
-/

public section

open scoped BigOperators

namespace PaperLib.GodementJacquet.SatakeEuler

/-! ### Entire uniformizer complex powers `qPowNeg` -/

section UniformizerPower

/-- Entire complex power $q^{-s} := \exp(-s \log q)$ associated with a local residue cardinality
$q \in \mathbb{R}$ and complex parameter $s \in \mathbb{C}$. -/
@[expose]
noncomputable def qPowNeg (q : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log q : ℂ))

/-- Unfolding formula for `GodementJacquet.SatakeEuler.qPowNeg`. -/
lemma qPowNeg_def (q : ℝ) (s : ℂ) : qPowNeg q s = Complex.exp (-s * (Real.log q : ℂ)) := rfl

@[simp]
theorem qPowNeg_zero (q : ℝ) : qPowNeg q 0 = 1 := by
  rw [qPowNeg_def, neg_zero, zero_mul, Complex.exp_zero]

@[simp]
theorem qPowNeg_one_left (s : ℂ) : qPowNeg 1 s = 1 := by
  rw [qPowNeg_def, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- For every $q \in \mathbb{R}$ and $s \in \mathbb{C}$, `qPowNeg q s` is nonzero. -/
theorem qPowNeg_ne_zero (q : ℝ) (s : ℂ) : qPowNeg q s ≠ 0 :=
  Complex.exp_ne_zero (-s * (Real.log q : ℂ))

/-- Additive exponent law $q^{-(s_1 + s_2)} = q^{-s_1} q^{-s_2}$ on $\mathbb{C}$. -/
theorem qPowNeg_add (q : ℝ) (s₁ s₂ : ℂ) :
    qPowNeg q (s₁ + s₂) = qPowNeg q s₁ * qPowNeg q s₂ := by
  rw [qPowNeg_def, qPowNeg_def, qPowNeg_def, ← Complex.exp_add]
  congr 1
  ring

/-- Negation law $q^{-(-s)} = (q^{-s})^{-1}$ on $\mathbb{C}$. -/
theorem qPowNeg_neg (q : ℝ) (s : ℂ) : qPowNeg q (-s) = (qPowNeg q s)⁻¹ := by
  rw [qPowNeg_def, qPowNeg_def, neg_neg, ← Complex.exp_neg]
  congr 1
  ring

/-- Subtraction law $q^{-(s_1 - s_2)} = q^{-s_1} / q^{-s_2}$ on $\mathbb{C}$. -/
theorem qPowNeg_sub (q : ℝ) (s₁ s₂ : ℂ) :
    qPowNeg q (s₁ - s₂) = qPowNeg q s₁ / qPowNeg q s₂ := by
  rw [sub_eq_add_neg, qPowNeg_add, qPowNeg_neg, div_eq_mul_inv]

/-- Natural-number multiple law $q^{-m s} = (q^{-s})^m$ for all $m \in \mathbb{N}$. -/
theorem qPowNeg_natCast_mul (q : ℝ) (m : ℕ) (s : ℂ) :
    qPowNeg q ((m : ℂ) * s) = (qPowNeg q s) ^ m := by
  rw [qPowNeg_def, qPowNeg_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Complex conjugation commutes with `qPowNeg q` because $\log q \in \mathbb{R}$. -/
theorem qPowNeg_conj (q : ℝ) (s : ℂ) :
    qPowNeg q (starRingEnd ℂ s) = starRingEnd ℂ (qPowNeg q s) := by
  rw [qPowNeg_def, qPowNeg_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal]

/-- Bridge to Mathlib's complex power: for $q > 0$, `qPowNeg q s = (q : ℂ) ^ (-s)`. -/
theorem qPowNeg_eq_cpow {q : ℝ} (hq : 0 < q) (s : ℂ) :
    qPowNeg q s = (q : ℂ) ^ (-s) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [qPowNeg_def, Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_log hq.le]
  congr 1
  ring

/-- Evaluation at $s = 1$: for $q > 0$, `qPowNeg q 1 = (q : ℂ)⁻¹`. -/
theorem qPowNeg_one_right {q : ℝ} (hq : 0 < q) : qPowNeg q 1 = (q : ℂ)⁻¹ := by
  rw [qPowNeg_def, neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hq]

/-- Archimedean norm identity $\|q^{-s}\| = q^{-\mathrm{Re}(s)}$ for $q > 0$ and
$s \in \mathbb{C}$. -/
theorem norm_qPowNeg {q : ℝ} (hq : 0 < q) (s : ℂ) : ‖qPowNeg q s‖ = q ^ (-s.re) := by
  rw [qPowNeg_def, Complex.norm_exp, Real.rpow_def_of_pos hq]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- Positivity of `‖qPowNeg q s‖` for all $q \in \mathbb{R}$ and $s \in \mathbb{C}$. -/
theorem norm_qPowNeg_pos (q : ℝ) (s : ℂ) : 0 < ‖qPowNeg q s‖ := by
  rw [qPowNeg_def, Complex.norm_exp]
  exact Real.exp_pos _

/-- For $q > 1$ and $\mathrm{Re}(s) > 0$, we have $\|q^{-s}\| < 1$. -/
theorem norm_qPowNeg_lt_one_of_re_pos {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ‖qPowNeg q s‖ < 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [norm_qPowNeg hq0, Real.rpow_def_of_pos hq0, Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (Real.log_pos hq) (neg_neg_of_pos hs)

/-- Complex differentiability of `qPowNeg q` at any $s \in \mathbb{C}$. -/
theorem differentiableAt_qPowNeg (q : ℝ) (s : ℂ) : DifferentiableAt ℂ (qPowNeg q) s := by
  have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ -z * (Real.log q : ℂ)) s :=
    differentiableAt_id.fun_neg.fun_mul (differentiableAt_const (Real.log q : ℂ))
  exact hlin.cexp

/-- `qPowNeg q` is an entire function on $\mathbb{C}$. -/
theorem differentiable_qPowNeg (q : ℝ) : Differentiable ℂ (qPowNeg q) :=
  fun s ↦ differentiableAt_qPowNeg q s

end UniformizerPower

/-! ### Unramified Satake characteristic matrix and local standard $L$-factor -/

section SatakeOperator

/-- Unramified Satake characteristic matrix $I_n - q^{-s}\,\mathrm{diag}(\alpha) \in
M_n(\mathbb{C})$. -/
@[expose]
noncomputable def satakeCharMatrix {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  1 - qPowNeg q s • Matrix.diagonal α

/-- Unfolding formula for `GodementJacquet.SatakeEuler.satakeCharMatrix`. -/
lemma satakeCharMatrix_def {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) :
    satakeCharMatrix q α s = 1 - qPowNeg q s • Matrix.diagonal α := rfl

@[simp]
theorem satakeCharMatrix_apply_same {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) (i : Fin n) :
    satakeCharMatrix q α s i i = 1 - α i * qPowNeg q s := by
  simp only [satakeCharMatrix_def, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    Matrix.diagonal_apply_eq, smul_eq_mul, mul_comm]

/-- Off-diagonal entries of `satakeCharMatrix q α s` vanish. -/
theorem satakeCharMatrix_apply_of_ne {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) {i j : Fin n}
    (hij : i ≠ j) : satakeCharMatrix q α s i j = 0 := by
  simp only [satakeCharMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply,
    Matrix.diagonal_apply_ne _ hij, smul_zero, sub_zero]

/-- Diagonal presentation $I_n - q^{-s}\,\mathrm{diag}(\alpha) =
\mathrm{diag}(1 - \alpha_1 q^{-s}, \dots, 1 - \alpha_n q^{-s})$. -/
theorem satakeCharMatrix_eq_diagonal {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) :
    satakeCharMatrix q α s = Matrix.diagonal (fun i ↦ 1 - α i * qPowNeg q s) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [satakeCharMatrix_apply_same, Matrix.diagonal_apply_eq]
  · rw [satakeCharMatrix_apply_of_ne q α s hij, Matrix.diagonal_apply_ne _ hij]

/-- Determinant factorization $\mathrm{det}(I_n - q^{-s}\,\mathrm{diag}(\alpha)) =
\prod_{i=1}^n (1 - \alpha_i q^{-s})$. -/
theorem det_satakeCharMatrix {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) :
    Matrix.det (satakeCharMatrix q α s) = ∏ i : Fin n, (1 - α i * qPowNeg q s) := by
  rw [satakeCharMatrix_eq_diagonal, Matrix.det_diagonal]

/-- Weyl-group $S_n$ invariance of $\mathrm{det}(I_n - q^{-s}\,\mathrm{diag}(\alpha))$. -/
theorem det_satakeCharMatrix_comp_equiv {n : ℕ} (q : ℝ) (α : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) (s : ℂ) :
    Matrix.det (satakeCharMatrix q (α ∘ σ) s) = Matrix.det (satakeCharMatrix q α s) := by
  rw [det_satakeCharMatrix, det_satakeCharMatrix]
  exact Equiv.prod_comp σ (fun i ↦ 1 - α i * qPowNeg q s)

/-- Unramified local standard $L$-factor
$L_v(s, \alpha) := \mathrm{det}(I_n - q^{-s}\,\mathrm{diag}(\alpha))^{-1}$ for $\mathrm{GL}_n$. -/
@[expose]
noncomputable def unramifiedLocalL {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) : ℂ :=
  (Matrix.det (satakeCharMatrix q α s))⁻¹

/-- Unfolding formula for `GodementJacquet.SatakeEuler.unramifiedLocalL`. -/
lemma unramifiedLocalL_def {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) :
    unramifiedLocalL q α s = (Matrix.det (satakeCharMatrix q α s))⁻¹ := rfl

/-- Degree-$n$ Euler factor decomposition
$L_v(s, \alpha) = \prod_{i=1}^n (1 - \alpha_i q^{-s})^{-1}$. -/
theorem unramifiedLocalL_eq_prod {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) :
    unramifiedLocalL q α s = ∏ i : Fin n, (1 - α i * qPowNeg q s)⁻¹ := by
  rw [unramifiedLocalL_def, det_satakeCharMatrix, Finset.prod_inv_distrib]

/-- Weyl-group $S_n$ permutation invariance of the unramified local $L$-factor. -/
theorem unramifiedLocalL_comp_equiv {n : ℕ} (q : ℝ) (α : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) (s : ℂ) :
    unramifiedLocalL q (α ∘ σ) s = unramifiedLocalL q α s := by
  rw [unramifiedLocalL_def, unramifiedLocalL_def, det_satakeCharMatrix_comp_equiv]

@[simp]
theorem unramifiedLocalL_zero_rank (q : ℝ) (α : Fin 0 → ℂ) (s : ℂ) :
    unramifiedLocalL q α s = 1 := by
  rw [unramifiedLocalL_eq_prod, Finset.univ_eq_empty, Finset.prod_empty]

/-- Rank-$1$ specialization recovering Tate's unramified $\mathrm{GL}_1$ Euler factor. -/
theorem unramifiedLocalL_rank_one (q : ℝ) (α : Fin 1 → ℂ) (s : ℂ) :
    unramifiedLocalL q α s = (1 - α 0 * qPowNeg q s)⁻¹ := by
  rw [unramifiedLocalL_eq_prod, Fin.prod_univ_one]

end SatakeOperator

/-! ### Valuation shells and complete homogeneous symmetric polynomials $h_m(\alpha)$ -/

section SymmetricPolynomials

/-- Total valuation weight $|k| = \sum_{i=1}^n k_i$ of a multi-index $k : \mathrm{Fin}\,n \to
\mathbb{N}$. -/
@[expose]
def multiIndexWeight {n : ℕ} (k : Fin n → ℕ) : ℕ := ∑ i : Fin n, k i

/-- Unfolding formula for `GodementJacquet.SatakeEuler.multiIndexWeight`. -/
lemma multiIndexWeight_def {n : ℕ} (k : Fin n → ℕ) : multiIndexWeight k = ∑ i : Fin n, k i := rfl

@[simp]
theorem multiIndexWeight_zero (n : ℕ) : multiIndexWeight (0 : Fin n → ℕ) = 0 := by
  simp only [multiIndexWeight_def, Pi.zero_apply, Finset.sum_const_zero]

/-- A multi-index has total weight $0$ if and only if every coordinate vanishes. -/
theorem multiIndexWeight_eq_zero_iff {n : ℕ} {k : Fin n → ℕ} :
    multiIndexWeight k = 0 ↔ k = 0 := by
  rw [multiIndexWeight_def, Finset.sum_eq_zero_iff]
  exact ⟨fun hk ↦ funext fun i ↦ hk i (Finset.mem_univ i), fun hk i _ ↦ by rw [hk, Pi.zero_apply]⟩

/-- Every coordinate $k_i$ is bounded above by the total multi-index weight $|k|$. -/
theorem le_multiIndexWeight {n : ℕ} (k : Fin n → ℕ) (i : Fin n) : k i ≤ multiIndexWeight k := by
  rw [multiIndexWeight_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Permutation invariance of `multiIndexWeight` under `Equiv.Perm (Fin n)`. -/
theorem multiIndexWeight_comp_equiv {n : ℕ} (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    multiIndexWeight (k ∘ σ) = multiIndexWeight k :=
  Equiv.sum_comp σ k

/-- Weight of `Fin.cons k₀ k` splits as `k₀ + multiIndexWeight k`. -/
theorem multiIndexWeight_cons {n : ℕ} (k₀ : ℕ) (k : Fin n → ℕ) :
    multiIndexWeight (Fin.cons k₀ k) = k₀ + multiIndexWeight k :=
  Fin.sum_cons k₀ k

/-- Finite shell $\{k : \mathrm{Fin}\,n \to \mathbb{N} \mid \sum_{i=1}^n k_i = m\}$ of
multi-indices of total valuation $m$. -/
@[expose]
def valuationShell (n m : ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.univ : Finset (Fin n → Fin (m + 1))).map
    ⟨fun f i ↦ (f i : ℕ), fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩).filter
    (fun k ↦ multiIndexWeight k = m)

@[simp]
theorem mem_valuationShell_iff {n m : ℕ} {k : Fin n → ℕ} :
    k ∈ valuationShell n m ↔ multiIndexWeight k = m := by
  simp only [valuationShell, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · exact fun ⟨_, hm⟩ ↦ hm
  · intro hm
    refine ⟨⟨fun i ↦ ⟨k i, ?_⟩, rfl⟩, hm⟩
    exact Nat.lt_succ_of_le (hm ▸ le_multiIndexWeight k i)

/-- Exact coordinate-sum membership characterization
$k \in \mathrm{valuationShell}(n, m) \iff \sum_{i=1}^n k_i = m$. -/
theorem mem_valuationShell_iff_sum {n m : ℕ} {k : Fin n → ℕ} :
    k ∈ valuationShell n m ↔ ∑ i : Fin n, k i = m := by
  rw [mem_valuationShell_iff, multiIndexWeight_def]

@[simp]
theorem valuationShell_zero_right (n : ℕ) : valuationShell n 0 = {0} := by
  ext k
  rw [mem_valuationShell_iff, Finset.mem_singleton, multiIndexWeight_eq_zero_iff]

@[simp]
theorem valuationShell_zero_left_succ (m : ℕ) : valuationShell 0 (m + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_valuationShell_iff, multiIndexWeight_def, Finset.univ_eq_empty, Finset.sum_empty] at hk
  exact Nat.zero_ne_add_one m hk

/-- Complete homogeneous symmetric polynomial
$h_m(\alpha_1, \dots, \alpha_n) := \sum_{\sum_i k_i = m} \prod_{i=1}^n \alpha_i^{k_i}$. -/
@[expose]
noncomputable def completeSymmPoly (n m : ℕ) (α : Fin n → ℂ) : ℂ :=
  ∑ k ∈ valuationShell n m, ∏ i : Fin n, (α i) ^ (k i)

/-- Unfolding formula for `GodementJacquet.SatakeEuler.completeSymmPoly`. -/
lemma completeSymmPoly_def (n m : ℕ) (α : Fin n → ℂ) :
    completeSymmPoly n m α = ∑ k ∈ valuationShell n m, ∏ i : Fin n, (α i) ^ (k i) := rfl

@[simp]
theorem completeSymmPoly_zero (n : ℕ) (α : Fin n → ℂ) : completeSymmPoly n 0 α = 1 := by
  rw [completeSymmPoly_def, valuationShell_zero_right, Finset.sum_singleton]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]

@[simp]
theorem completeSymmPoly_zero_vars_succ (m : ℕ) (α : Fin 0 → ℂ) :
    completeSymmPoly 0 (m + 1) α = 0 := by
  rw [completeSymmPoly_def, valuationShell_zero_left_succ, Finset.sum_empty]

/-- In a single Satake variable ($n = 1$), $h_m(\alpha_0) = \alpha_0^m$. -/
theorem completeSymmPoly_rank_one (m : ℕ) (α : Fin 1 → ℂ) :
    completeSymmPoly 1 m α = (α 0) ^ m := by
  have hshell : valuationShell 1 m = {fun _ ↦ m} := by
    ext k
    rw [mem_valuationShell_iff_sum, Fin.sum_univ_one, Finset.mem_singleton]
    exact ⟨fun hk ↦ funext fun i ↦ by rw [Fin.eq_zero i, hk], fun hk ↦ congrFun hk 0⟩
  rw [completeSymmPoly_def, hshell, Finset.sum_singleton, Fin.prod_univ_one]

/-- Degree-$1$ evaluation $h_1(\alpha_1, \dots, \alpha_n) = \sum_{i=1}^n \alpha_i$. -/
theorem completeSymmPoly_one (n : ℕ) (α : Fin n → ℂ) :
    completeSymmPoly n 1 α = ∑ i : Fin n, α i := by
  classical
  have hshell : valuationShell n 1 = Finset.univ.image (fun i : Fin n ↦ Pi.single i 1) := by
    ext k
    rw [mem_valuationShell_iff_sum, Finset.mem_image]
    constructor
    · intro hk
      have hex : ∃ i : Fin n, k i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i : Fin n, k i = 0 := Finset.sum_eq_zero (fun i _ ↦ hall i)
        omega
      rcases hex with ⟨i₀, hi₀⟩
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      have hsplit : k i₀ + ∑ j ∈ Finset.univ.erase i₀, k j = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        exact hk
      have hi₀_eq : k i₀ = 1 := by omega
      have hrest : ∑ j ∈ Finset.univ.erase i₀, k j = 0 := by omega
      have hrest_zero := Finset.sum_eq_zero_iff.mp hrest
      funext j
      by_cases hj : j = i₀
      · subst hj
        rw [Pi.single_eq_same, hi₀_eq]
      · rw [Pi.single_eq_of_ne hj]
        exact (hrest_zero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).symm
    · rintro ⟨i₀, _, rfl⟩
      exact Fintype.sum_pi_single' i₀ (1 : ℕ)
  rw [completeSymmPoly_def, hshell]
  rw [Finset.sum_image fun i _ j _ hij ↦ by
    by_contra hne
    have hval := congrFun hij i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
    exact one_ne_zero hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have herase : ∏ j ∈ Finset.univ.erase i, (α j) ^ ((Pi.single i (1 : ℕ) : Fin n → ℕ) j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, pow_zero]
  rw [Pi.single_eq_same, pow_one, herase, mul_one]

/-- Degree-$1$ matrix-trace identity $h_1(\alpha) = \mathrm{tr}(\mathrm{diag}(\alpha))$. -/
theorem completeSymmPoly_one_eq_trace (n : ℕ) (α : Fin n → ℂ) :
    completeSymmPoly n 1 α = Matrix.trace (Matrix.diagonal α) := by
  rw [completeSymmPoly_one, Matrix.trace_diagonal]

/-- Symmetric-group invariance $h_m(\alpha \circ \sigma) = h_m(\alpha)$ for $\sigma \in S_n$. -/
theorem completeSymmPoly_comp_equiv (n m : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    completeSymmPoly n m (α ∘ σ) = completeSymmPoly n m α := by
  rw [completeSymmPoly_def, completeSymmPoly_def]
  refine Finset.sum_bij (fun k _ ↦ k ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_valuationShell_iff] at hk ⊢
    rw [multiIndexWeight_comp_equiv, hk]
  · intro k₁ _ k₂ _ hcomp
    funext i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hcomp (σ i)
  · intro k hk
    refine ⟨k ∘ σ, ?_, ?_⟩
    · rw [mem_valuationShell_iff] at hk ⊢
      rw [multiIndexWeight_comp_equiv, hk]
    · funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
  · intro k _
    have hprod := Equiv.prod_comp σ (fun j ↦ (α j) ^ (k (σ.symm j)))
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans hprod
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Degree-$m$ homogeneity $h_m(c \alpha) = c^m h_m(\alpha)$ for every scalar $c \in \mathbb{C}$. -/
theorem completeSymmPoly_mul_const (n m : ℕ) (c : ℂ) (α : Fin n → ℂ) :
    completeSymmPoly n m (fun i ↦ c * α i) = c ^ m * completeSymmPoly n m α := by
  rw [completeSymmPoly_def, completeSymmPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_sum : ∑ i : Fin n, k i = m := mem_valuationShell_iff_sum.mp hk
  have hmul : ∏ i : Fin n, (c * α i) ^ (k i) =
      (∏ i : Fin n, c ^ (k i)) * ∏ i : Fin n, (α i) ^ (k i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ mul_pow c (α i) (k i)
  rw [hmul, Finset.prod_pow_eq_pow_sum, hk_sum]

/-- Recursive splitting of `∏ i, β i ^ Fin.cons k₀ k i` along `Fin.prod_univ_succ`. -/
private lemma prod_pow_cons {n : ℕ} (β : Fin (n + 1) → ℂ) (k₀ : ℕ) (k : Fin n → ℕ) :
    (∏ i : Fin (n + 1), (β i) ^ (Fin.cons k₀ k i)) =
      (β 0) ^ k₀ * ∏ j : Fin n, (β j.succ) ^ (k j) := by
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]

/-- Variable-splitting recurrence
$h_m(\alpha_0, \alpha_1, \dots, \alpha_n) = \sum_{j=0}^m \alpha_0^j\,h_{m - j}(\alpha_1, \dots,
\alpha_n)$. -/
theorem completeSymmPoly_succ_vars (n m : ℕ) (α : Fin (n + 1) → ℂ) :
    completeSymmPoly (n + 1) m α =
      ∑ j ∈ Finset.range (m + 1), (α 0) ^ j * completeSymmPoly n (m - j) (α ∘ Fin.succ) := by
  let S : Finset ((_ : ℕ) × (Fin n → ℕ)) :=
    (Finset.range (m + 1)).sigma (fun j ↦ valuationShell n (m - j))
  have hbij : completeSymmPoly (n + 1) m α =
      ∑ p ∈ S, (α 0) ^ p.1 * ∏ i : Fin n, (α i.succ) ^ (p.2 i) := by
    rw [completeSymmPoly_def]
    refine (Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hj_mem, hk_mem⟩
      have hj : p.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hk : multiIndexWeight p.2 = m - p.1 := mem_valuationShell_iff.mp hk_mem
      rw [mem_valuationShell_iff, multiIndexWeight_cons, hk, Nat.add_sub_of_le hj]
    · intro p₁ _ p₂ _ hcons
      have hfst : p₁.1 = p₂.1 := by simpa only [Fin.cons_zero] using congrFun hcons 0
      have hsnd : p₁.2 = p₂.2 := funext fun i ↦ by
        simpa only [Fin.cons_succ] using congrFun hcons i.succ
      exact Sigma.ext hfst (heq_of_eq hsnd)
    · intro k hk
      have hk_wt : multiIndexWeight k = m := mem_valuationShell_iff.mp hk
      have hcons_k : Fin.cons (k 0) (Fin.tail k) = k := Fin.cons_self_tail k
      have hsum_k : k 0 + multiIndexWeight (Fin.tail k) = m := by
        rw [← multiIndexWeight_cons, hcons_k, hk_wt]
      refine ⟨⟨k 0, Fin.tail k⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hcons_k⟩
      · dsimp only
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega))
      · dsimp only
        rw [mem_valuationShell_iff]
        omega
    · intro p _
      exact (prod_pow_cons α p.1 p.2).symm
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [completeSymmPoly_def, Finset.mul_sum]
  rfl

/-- Two-term Pascal step recurrence
$h_{m+1}(\alpha_0, \dots, \alpha_n) = \alpha_0\,h_m(\alpha_0, \dots, \alpha_n) +
h_{m+1}(\alpha_1, \dots, \alpha_n)$. -/
theorem completeSymmPoly_succ_succ (n m : ℕ) (α : Fin (n + 1) → ℂ) :
    completeSymmPoly (n + 1) (m + 1) α =
      α 0 * completeSymmPoly (n + 1) m α + completeSymmPoly n (m + 1) (α ∘ Fin.succ) := by
  rw [completeSymmPoly_succ_vars n (m + 1) α, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  rw [completeSymmPoly_succ_vars n m α, Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range (m + 1),
        (α 0) ^ (k + 1) * completeSymmPoly n (m - k) (α ∘ Fin.succ) =
      ∑ k ∈ Finset.range (m + 1),
        α 0 * ((α 0) ^ k * completeSymmPoly n (m - k) (α ∘ Fin.succ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', mul_assoc]
  rw [hsum]

end SymmetricPolynomials

/-! ### Unramified local Godement–Jacquet valuation series matching -/

section LocalZetaMatching

/-- Multi-index summand $(\prod_{i=1}^n \alpha_i^{k_i})\,(q^{-s})^{\sum_{i=1}^n k_i}$ of the
unramified local Godement–Jacquet zeta integral. -/
@[expose]
noncomputable def unramifiedZetaTerm {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ)
    (k : Fin n → ℕ) : ℂ :=
  (∏ i : Fin n, (α i) ^ (k i)) * (qPowNeg q s) ^ (multiIndexWeight k)

/-- Unfolding formula for `GodementJacquet.SatakeEuler.unramifiedZetaTerm`. -/
lemma unramifiedZetaTerm_def {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) (k : Fin n → ℕ) :
    unramifiedZetaTerm q α s k =
      (∏ i : Fin n, (α i) ^ (k i)) * (qPowNeg q s) ^ (multiIndexWeight k) := rfl

/-- Factored coordinatewise geometric presentation
$\mathrm{unramifiedZetaTerm}(q, \alpha, s, k) = \prod_{i=1}^n (\alpha_i q^{-s})^{k_i}$. -/
theorem unramifiedZetaTerm_eq_prod {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) (k : Fin n → ℕ) :
    unramifiedZetaTerm q α s k = ∏ i : Fin n, (α i * qPowNeg q s) ^ (k i) := by
  rw [unramifiedZetaTerm_def, multiIndexWeight_def, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (mul_pow (α i) (qPowNeg q s) (k i)).symm

/-- General $n$-fold absolute summability of $k \mapsto \prod_{i=1}^n \beta_i^{k_i}$ on
$\|\beta_i\| < 1$. -/
private lemma summable_norm_prod_pow {n : ℕ} {β : Fin n → ℂ} (hβ : ∀ i : Fin n, ‖β i‖ < 1) :
    Summable (fun k : Fin n → ℕ ↦ ‖∏ i : Fin n, (β i) ^ (k i)‖) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    have hf : Summable (fun k₀ : ℕ ↦ ‖(β 0) ^ k₀‖) := by
      simp only [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg (β 0)) (hβ 0)
    have hg : Summable (fun k' : Fin n → ℕ ↦ ‖∏ j : Fin n, (β j.succ) ^ (k' j)‖) :=
      ih (fun j ↦ hβ j.succ)
    have hprod : Summable (fun p : ℕ × (Fin n → ℕ) ↦
        ‖(β 0) ^ p.1‖ * ‖∏ j : Fin n, (β j.succ) ^ (p.2 j)‖) :=
      Summable.mul_of_nonneg hf hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [← e.summable_iff]
    refine hprod.congr fun p ↦ ?_
    dsimp only [Function.comp_apply, e, Fin.consEquiv_apply]
    rw [prod_pow_cons, norm_mul]

/-- General $n$-fold product evaluation $\sum_{k \in \mathbb{N}^n} \prod_{i=1}^n \beta_i^{k_i} =
\prod_{i=1}^n (1 - \beta_i)^{-1}$ on $\|\beta_i\| < 1$. -/
private lemma tsum_prod_pow_eq {n : ℕ} {β : Fin n → ℂ} (hβ : ∀ i : Fin n, ‖β i‖ < 1) :
    (∑' k : Fin n → ℕ, ∏ i : Fin n, (β i) ^ (k i)) = ∏ i : Fin n, (1 - β i)⁻¹ := by
  induction n with
  | zero =>
    rw [tsum_fintype]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.univ_unique, Finset.sum_singleton]
  | succ n ih =>
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    have hf : Summable (fun k₀ : ℕ ↦ ‖(β 0) ^ k₀‖) := by
      simp only [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg (β 0)) (hβ 0)
    have hg : Summable (fun k' : Fin n → ℕ ↦ ‖∏ j : Fin n, (β j.succ) ^ (k' j)‖) :=
      summable_norm_prod_pow (fun j ↦ hβ j.succ)
    rw [← e.tsum_eq]
    have hcongr : (∑' p : ℕ × (Fin n → ℕ), ∏ i : Fin (n + 1), (β i) ^ (e p i)) =
        ∑' p : ℕ × (Fin n → ℕ), (β 0) ^ p.1 * ∏ j : Fin n, (β j.succ) ^ (p.2 j) := by
      refine tsum_congr fun p ↦ ?_
      exact prod_pow_cons β p.1 p.2
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm hf hg, tsum_geometric_of_norm_lt_one (hβ 0),
      ih (fun j ↦ hβ j.succ), Fin.prod_univ_succ]

/-- Absolute summability of each $1$-dimensional Satake geometric factor
$k \mapsto (\alpha_i q^{-s})^k$ when $\|\alpha_i q^{-s}\| < 1$. -/
theorem summable_norm_geometric_satake {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) (i : Fin n) :
    Summable (fun k : ℕ ↦ ‖(α i * qPowNeg q s) ^ k‖) := by
  simp only [norm_pow]
  exact summable_geometric_of_lt_one (norm_nonneg _) (hα i)

/-- Closed-form `tsum` of each $1$-dimensional Satake geometric factor:
$\sum_{k=0}^\infty (\alpha_i q^{-s})^k = (1 - \alpha_i q^{-s})^{-1}$. -/
theorem tsum_geometric_satake {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) (i : Fin n) :
    (∑' k : ℕ, (α i * qPowNeg q s) ^ k) = (1 - α i * qPowNeg q s)⁻¹ :=
  tsum_geometric_of_norm_lt_one (hα i)

/-- Absolute summability of the $n$-fold unramified Godement–Jacquet valuation series
whenever $\|\alpha_i q^{-s}\| < 1$ for every $i$. -/
theorem summable_norm_unramifiedZetaTerm {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    Summable (fun k : Fin n → ℕ ↦ ‖unramifiedZetaTerm q α s k‖) := by
  have hnorm : (fun k : Fin n → ℕ ↦ ‖unramifiedZetaTerm q α s k‖) =
      fun k : Fin n → ℕ ↦ ‖∏ i : Fin n, (α i * qPowNeg q s) ^ (k i)‖ := by
    funext k
    rw [unramifiedZetaTerm_eq_prod]
  rw [hnorm]
  exact summable_norm_prod_pow hα

/-- Summability in $\mathbb{C}$ of `unramifiedZetaTerm q α s` when $\|\alpha_i q^{-s}\| < 1$. -/
theorem summable_unramifiedZetaTerm {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    Summable (unramifiedZetaTerm q α s) :=
  (summable_norm_unramifiedZetaTerm hα).of_norm

/-- Unramified local Godement–Jacquet matching theorem (`tsum` form): for $\|\alpha_i q^{-s}\| < 1$,
the $n$-fold Cartan / elementary-divisor valuation sum equals $L_v(s, \alpha)$. -/
theorem tsum_unramifiedZetaTerm_eq_unramifiedLocalL {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    (∑' k : Fin n → ℕ, unramifiedZetaTerm q α s k) = unramifiedLocalL q α s := by
  rw [tsum_congr (unramifiedZetaTerm_eq_prod q α s), tsum_prod_pow_eq hα, unramifiedLocalL_eq_prod]

/-- Unramified local Godement–Jacquet matching theorem (`HasSum` form). -/
theorem hasSum_unramifiedZetaTerm {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    HasSum (unramifiedZetaTerm q α s) (unramifiedLocalL q α s) := by
  rw [← tsum_unramifiedZetaTerm_eq_unramifiedLocalL hα]
  exact (summable_unramifiedZetaTerm hα).hasSum

/-- Expanded explicit formula
$\sum_{k : \mathrm{Fin}\,n \to \mathbb{N}} (\prod_{i=1}^n \alpha_i^{k_i})\,(q^{-s})^{\sum_{i=1}^n
k_i} = L_v(s, \alpha)$ whenever $\|\alpha_i q^{-s}\| < 1$ for all $i$. -/
theorem tsum_pow_mul_qPowNeg_eq_unramifiedLocalL {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    (∑' k : Fin n → ℕ, (∏ i : Fin n, (α i) ^ (k i)) * (qPowNeg q s) ^ (∑ i : Fin n, k i)) =
      unramifiedLocalL q α s :=
  tsum_unramifiedZetaTerm_eq_unramifiedLocalL hα

/-- Equivalence identifying the weight-$m$ fiber with `valuationShell n m`. -/
private def fiberEquivValuationShell (n m : ℕ) :
    { k : Fin n → ℕ // multiIndexWeight k = m } ≃ { k // k ∈ valuationShell n m } where
  toFun x := ⟨x.1, mem_valuationShell_iff.mpr x.2⟩
  invFun y := ⟨y.1, mem_valuationShell_iff.mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite fiber sum of `unramifiedZetaTerm q α s` over weight-$m$ multi-indices. -/
private lemma hasSum_fiber_unramifiedZetaTerm (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (s : ℂ) :
    HasSum (fun c : { k : Fin n → ℕ // multiIndexWeight k = m } ↦ unramifiedZetaTerm q α s c.1)
      (completeSymmPoly n m α * (qPowNeg q s) ^ m) := by
  rw [← (fiberEquivValuationShell n m).symm.hasSum_iff]
  have hfin : HasSum (fun y : { k // k ∈ valuationShell n m } ↦ unramifiedZetaTerm q α s y.1)
      (∑ y : { k // k ∈ valuationShell n m }, unramifiedZetaTerm q α s y.1) := hasSum_fintype _
  have hsum : (∑ y : { k // k ∈ valuationShell n m }, unramifiedZetaTerm q α s y.1) =
      completeSymmPoly n m α * (qPowNeg q s) ^ m := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (valuationShell n m) (unramifiedZetaTerm q α s),
      completeSymmPoly_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [unramifiedZetaTerm_def, mem_valuationShell_iff.mp hk]
  rw [← hsum]
  exact hfin

/-- Finite fiber sum of norms `‖unramifiedZetaTerm q α s‖` over weight-$m$ multi-indices. -/
private lemma hasSum_fiber_norm_unramifiedZetaTerm (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (s : ℂ) :
    HasSum (fun c : { k : Fin n → ℕ // multiIndexWeight k = m } ↦ ‖unramifiedZetaTerm q α s c.1‖)
      (∑ k ∈ valuationShell n m, ‖unramifiedZetaTerm q α s k‖) := by
  rw [← (fiberEquivValuationShell n m).symm.hasSum_iff]
  have hfin : HasSum (fun y : { k // k ∈ valuationShell n m } ↦ ‖unramifiedZetaTerm q α s y.1‖)
      (∑ y : { k // k ∈ valuationShell n m }, ‖unramifiedZetaTerm q α s y.1‖) := hasSum_fintype _
  have hsum : (∑ y : { k // k ∈ valuationShell n m }, ‖unramifiedZetaTerm q α s y.1‖) =
      ∑ k ∈ valuationShell n m, ‖unramifiedZetaTerm q α s k‖ := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (valuationShell n m) (fun k ↦ ‖unramifiedZetaTerm q α s k‖)]
  rw [← hsum]
  exact hfin

/-- Absolute summability of $\sum_{m=0}^\infty \|h_m(\alpha)\,(q^{-s})^m\|$ whenever
$\|\alpha_i q^{-s}\| < 1$ for all $i$. -/
theorem summable_norm_completeSymmPoly_mul_qPowNeg {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    Summable (fun m : ℕ ↦ ‖completeSymmPoly n m α * (qPowNeg q s) ^ m‖) := by
  let σ := Equiv.sigmaFiberEquiv (multiIndexWeight (n := n))
  have htot : HasSum (fun p : (m : ℕ) × { k : Fin n → ℕ // multiIndexWeight k = m } ↦
      ‖unramifiedZetaTerm q α s p.2.1‖)
      (∑' k : Fin n → ℕ, ‖unramifiedZetaTerm q α s k‖) :=
    σ.hasSum_iff.mpr (summable_norm_unramifiedZetaTerm hα).hasSum
  have hmaj_hasSum : HasSum (fun m : ℕ ↦ ∑ k ∈ valuationShell n m, ‖unramifiedZetaTerm q α s k‖)
      (∑' k : Fin n → ℕ, ‖unramifiedZetaTerm q α s k‖) :=
    htot.sigma fun m ↦ hasSum_fiber_norm_unramifiedZetaTerm n m q α s
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj_hasSum.summable
  have h_eq : completeSymmPoly n m α * (qPowNeg q s) ^ m =
      ∑ k ∈ valuationShell n m, unramifiedZetaTerm q α s k := by
    rw [completeSymmPoly_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [unramifiedZetaTerm_def, mem_valuationShell_iff.mp hk]
  rw [h_eq]
  exact norm_sum_le (valuationShell n m) (unramifiedZetaTerm q α s)

/-- `HasSum` evaluation $\sum_{m=0}^\infty h_m(\alpha_1, \dots, \alpha_n)\,q^{-m s} =
L_v(s, \alpha)$ via fiberwise grouping by total valuation $m = \sum_i k_i$. -/
theorem hasSum_completeSymmPoly_eq_unramifiedLocalL {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    HasSum (fun m : ℕ ↦ completeSymmPoly n m α * (qPowNeg q s) ^ m) (unramifiedLocalL q α s) := by
  let σ := Equiv.sigmaFiberEquiv (multiIndexWeight (n := n))
  have htot : HasSum (fun p : (m : ℕ) × { k : Fin n → ℕ // multiIndexWeight k = m } ↦
      unramifiedZetaTerm q α s p.2.1) (unramifiedLocalL q α s) :=
    σ.hasSum_iff.mpr (hasSum_unramifiedZetaTerm hα)
  exact htot.sigma fun m ↦ hasSum_fiber_unramifiedZetaTerm n m q α s

/-- Complete symmetric polynomial power-series expansion (`tsum` form):
$\sum_{m=0}^\infty h_m(\alpha_1, \dots, \alpha_n)\,q^{-m s} = L_v(s, \alpha)$ whenever
$\|\alpha_i q^{-s}\| < 1$ for all $i$. -/
theorem tsum_completeSymmPoly_eq_unramifiedLocalL {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    (∑' m : ℕ, completeSymmPoly n m α * (qPowNeg q s) ^ m) = unramifiedLocalL q α s :=
  (hasSum_completeSymmPoly_eq_unramifiedLocalL hα).tsum_eq

end LocalZetaMatching

/-! ### Analytic regularity, non-vanishing, and Ramanujan / Jacquet–Shalika half-planes -/

section AnalyticRegularity

/-- Finite-product rule for `DifferentiableAt ℂ` on a `Finset`. -/
private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {s : ℂ}
    (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) s) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ S, f i z) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableAt_const (1 : ℂ)
  | insert a B ha ih =>
    have h_eq : (fun z ↦ ∏ i ∈ insert a B, f i z) = fun z ↦ f a z * ∏ i ∈ B, f i z :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a B)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Nonnegative finite-product monotonicity on `ℝ`. -/
private lemma real_prod_le_prod {ι : Type*} (S : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_rfl]
  | insert a B ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfB : 0 ≤ ∏ i ∈ B, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := (hf a (Finset.mem_insert_self a B)).trans
      (hfg a (Finset.mem_insert_self a B))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a B))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hfB hga

/-- When $\|z\| < 1$, the linear factor $1 - z$ is nonzero. -/
theorem one_sub_mul_qPowNeg_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro hsub
  have heq : z = 1 := (sub_eq_zero.mp hsub).symm
  rw [heq, norm_one] at hz
  exact lt_irrefl (1 : ℝ) hz

/-- Non-vanishing of $\mathrm{det}(I_n - q^{-s}\,\mathrm{diag}(\alpha))$ on $\|\alpha_i q^{-s}\| <
1$. -/
theorem det_satakeCharMatrix_ne_zero {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    Matrix.det (satakeCharMatrix q α s) ≠ 0 := by
  rw [det_satakeCharMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ one_sub_mul_qPowNeg_ne_zero (hα i)

/-- Invertibility of $I_n - q^{-s}\,\mathrm{diag}(\alpha) \in M_n(\mathbb{C})$ when
$\|\alpha_i q^{-s}\| < 1$. -/
theorem isUnit_satakeCharMatrix {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    IsUnit (satakeCharMatrix q α s) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_satakeCharMatrix_ne_zero hα

/-- Non-vanishing $L_v(s, \alpha) \ne 0$ whenever $\|\alpha_i q^{-s}\| < 1$ for all $i$. -/
theorem unramifiedLocalL_ne_zero {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    unramifiedLocalL q α s ≠ 0 :=
  inv_ne_zero (det_satakeCharMatrix_ne_zero hα)

/-- The inverse Euler factor $s \mapsto \mathrm{det}(I_n - q^{-s}\,\mathrm{diag}(\alpha))$ is
entire on $\mathbb{C}$ for all $q \in \mathbb{R}$ and $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$. -/
theorem differentiable_det_satakeCharMatrix {n : ℕ} (q : ℝ) (α : Fin n → ℂ) :
    Differentiable ℂ (fun s ↦ Matrix.det (satakeCharMatrix q α s)) := by
  intro s
  have h_eq : (fun z ↦ Matrix.det (satakeCharMatrix q α z)) =
      fun z ↦ ∏ i ∈ (Finset.univ : Finset (Fin n)), (1 - α i * qPowNeg q z) :=
    funext fun z ↦ det_satakeCharMatrix q α z
  rw [h_eq]
  refine differentiableAt_finset_prod Finset.univ fun i _ ↦ ?_
  exact (differentiableAt_const (1 : ℂ)).fun_sub
    ((differentiableAt_const (α i)).fun_mul (differentiableAt_qPowNeg q s))

/-- Complex differentiability of $s \mapsto L_v(s, \alpha)$ when $\|\alpha_i q^{-s}\| < 1$ for all
$i$. -/
theorem differentiableAt_unramifiedLocalL {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    DifferentiableAt ℂ (unramifiedLocalL q α) s :=
  (differentiable_det_satakeCharMatrix q α s).fun_inv (det_satakeCharMatrix_ne_zero hα)

/-- Upper archimedean norm bound
$\|L_v(s, \alpha)\| \le \prod_{i=1}^n (1 - \|\alpha_i q^{-s}\|)^{-1}$ on $\|\alpha_i q^{-s}\| <
1$. -/
theorem norm_unramifiedLocalL_le {n : ℕ} {q : ℝ} {α : Fin n → ℂ} {s : ℂ}
    (hα : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1) :
    ‖unramifiedLocalL q α s‖ ≤ ∏ i : Fin n, (1 - ‖α i * qPowNeg q s‖)⁻¹ := by
  rw [unramifiedLocalL_eq_prod, norm_prod]
  refine real_prod_le_prod Finset.univ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_inv]
  have hpos : 0 < 1 - ‖α i * qPowNeg q s‖ := sub_pos.mpr (hα i)
  have htri : 1 - ‖α i * qPowNeg q s‖ ≤ ‖(1 : ℂ) - α i * qPowNeg q s‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (α i * qPowNeg q s)
  exact inv_anti₀ hpos htri

/-- Under Ramanujan-tempered Satake parameters ($\|\alpha_i\| \le 1$) and $q > 1$, the spectral
bound $\|\alpha_i q^{-s}\| < 1$ holds throughout $\mathrm{Re}(s) > 0$. -/
theorem norm_mul_qPowNeg_lt_one_of_ramanujan {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) (i : Fin n) :
    ‖α i * qPowNeg q s‖ < 1 := by
  rw [norm_mul]
  have hqpow_pos : 0 < ‖qPowNeg q s‖ := norm_qPowNeg_pos q s
  have hqpow_lt : ‖qPowNeg q s‖ < 1 := norm_qPowNeg_lt_one_of_re_pos hq hs
  calc
    ‖α i‖ * ‖qPowNeg q s‖ ≤ 1 * ‖qPowNeg q s‖ :=
      mul_le_mul_of_nonneg_right (hα i) hqpow_pos.le
    _ = ‖qPowNeg q s‖ := one_mul _
    _ < 1 := hqpow_lt

/-- **Ramanujan-Tempered Half-Plane Theorem**: if $q > 1$ and $\|\alpha_i\| \le 1$ for all $i$,
then for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$, both local series converge absolutely
to $L_v(s, \alpha)$, and $L_v(s, \alpha)$ is nonzero and holomorphic at $s$. -/
theorem ramanujan_halfPlane_convergence {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : Fin n → ℕ ↦ ‖unramifiedZetaTerm q α s k‖) ∧
      (∑' k : Fin n → ℕ, unramifiedZetaTerm q α s k) = unramifiedLocalL q α s ∧
      (∑' m : ℕ, completeSymmPoly n m α * (qPowNeg q s) ^ m) = unramifiedLocalL q α s ∧
      unramifiedLocalL q α s ≠ 0 ∧
      DifferentiableAt ℂ (unramifiedLocalL q α) s := by
  have hlt : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1 :=
    norm_mul_qPowNeg_lt_one_of_ramanujan hq hα hs
  exact ⟨summable_norm_unramifiedZetaTerm hlt,
    tsum_unramifiedZetaTerm_eq_unramifiedLocalL hlt,
    tsum_completeSymmPoly_eq_unramifiedLocalL hlt,
    unramifiedLocalL_ne_zero hlt,
    differentiableAt_unramifiedLocalL hlt⟩

/-- Under the Jacquet–Shalika bound $\|\alpha_i\| < q^{1/2}$ and $q > 1$, the spectral radius bound
$\|\alpha_i q^{-s}\| < 1$ holds for all $\mathrm{Re}(s) \ge 1/2$. -/
theorem norm_mul_qPowNeg_lt_one_of_jacquetShalika {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ < q ^ ((1 : ℝ) / 2)) {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re) (i : Fin n) :
    ‖α i * qPowNeg q s‖ < 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [norm_mul, norm_qPowNeg hq0]
  have hpow_half_pos : 0 < q ^ (-((1 : ℝ) / 2)) := Real.rpow_pos_of_pos hq0 (-((1 : ℝ) / 2))
  have hpow_le : q ^ (-s.re) ≤ q ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)
  have hprod_one : q ^ ((1 : ℝ) / 2) * q ^ (-((1 : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero]
  calc
    ‖α i‖ * q ^ (-s.re) ≤ ‖α i‖ * q ^ (-((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hpow_le (norm_nonneg (α i))
    _ < q ^ ((1 : ℝ) / 2) * q ^ (-((1 : ℝ) / 2)) :=
      mul_lt_mul_of_pos_right (hα i) hpow_half_pos
    _ = 1 := hprod_one

/-- **Jacquet–Shalika Half-Plane Theorem** ($\mathrm{Re}(s) \ge 1/2$): if $q > 1$ and
$\|\alpha_i\| < q^{1/2}$ for all $i$, then for all $\mathrm{Re}(s) \ge 1/2$, both local series
converge absolutely to $L_v(s, \alpha)$, and $L_v(s, \alpha)$ is nonzero and holomorphic at $s$. -/
theorem jacquetShalika_halfPlane_convergence {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ < q ^ ((1 : ℝ) / 2)) {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re) :
    Summable (fun k : Fin n → ℕ ↦ ‖unramifiedZetaTerm q α s k‖) ∧
      (∑' k : Fin n → ℕ, unramifiedZetaTerm q α s k) = unramifiedLocalL q α s ∧
      (∑' m : ℕ, completeSymmPoly n m α * (qPowNeg q s) ^ m) = unramifiedLocalL q α s ∧
      unramifiedLocalL q α s ≠ 0 ∧
      DifferentiableAt ℂ (unramifiedLocalL q α) s := by
  have hlt : ∀ i : Fin n, ‖α i * qPowNeg q s‖ < 1 :=
    norm_mul_qPowNeg_lt_one_of_jacquetShalika hq hα hs
  exact ⟨summable_norm_unramifiedZetaTerm hlt,
    tsum_unramifiedZetaTerm_eq_unramifiedLocalL hlt,
    tsum_completeSymmPoly_eq_unramifiedLocalL hlt,
    unramifiedLocalL_ne_zero hlt,
    differentiableAt_unramifiedLocalL hlt⟩

/-- Classical Euler-product half-plane specialization ($\mathrm{Re}(s) \ge 1$) under the
Jacquet–Shalika bound $\|\alpha_i\| < q^{1/2}$. -/
theorem jacquetShalika_eulerHalfPlane_convergence {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ < q ^ ((1 : ℝ) / 2)) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable (fun k : Fin n → ℕ ↦ ‖unramifiedZetaTerm q α s k‖) ∧
      (∑' k : Fin n → ℕ, unramifiedZetaTerm q α s k) = unramifiedLocalL q α s ∧
      (∑' m : ℕ, completeSymmPoly n m α * (qPowNeg q s) ^ m) = unramifiedLocalL q α s ∧
      unramifiedLocalL q α s ≠ 0 ∧
      DifferentiableAt ℂ (unramifiedLocalL q α) s :=
  jacquetShalika_halfPlane_convergence hq hα (by linarith)

end AnalyticRegularity

/-! ### Contragredient Satake duality and unitary conjugation symmetry -/

section Contragredient

/-- Contragredient Satake parameter tuple $\widetilde{\alpha}_i := \alpha_i^{-1}$. -/
@[expose]
noncomputable def contragredientSatake {n : ℕ} (α : Fin n → ℂ) : Fin n → ℂ := fun i ↦ (α i)⁻¹

/-- Unfolding formula for `GodementJacquet.SatakeEuler.contragredientSatake`. -/
lemma contragredientSatake_def {n : ℕ} (α : Fin n → ℂ) :
    contragredientSatake α = fun i ↦ (α i)⁻¹ := rfl

@[simp]
theorem contragredientSatake_apply {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    contragredientSatake α i = (α i)⁻¹ := rfl

@[simp]
theorem contragredientSatake_involution {n : ℕ} (α : Fin n → ℂ) :
    contragredientSatake (contragredientSatake α) = α :=
  funext fun i ↦ inv_inv (α i)

/-- For unitary Satake parameters ($\|\alpha_i\| = 1$), $\widetilde{\alpha}_i =
\overline{\alpha_i}$. -/
theorem contragredientSatake_eq_conj_of_unitary {n : ℕ} {α : Fin n → ℂ}
    (hunit : ∀ i : Fin n, ‖α i‖ = 1) :
    contragredientSatake α = fun i ↦ starRingEnd ℂ (α i) :=
  funext fun i ↦ Complex.inv_eq_conj (hunit i)

/-- Exact algebraic contragredient determinant relation for nonzero Satake parameters
$\alpha_i \ne 0$. -/
theorem det_satakeCharMatrix_contragredient {n : ℕ} (q : ℝ) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) (s : ℂ) :
    Matrix.det (satakeCharMatrix q (contragredientSatake α) s) =
      (-1 : ℂ) ^ n * (Matrix.det (Matrix.diagonal α))⁻¹ * (qPowNeg q s) ^ n *
        Matrix.det (satakeCharMatrix q α (-s)) := by
  rw [det_satakeCharMatrix, det_satakeCharMatrix, Matrix.det_diagonal]
  have hfactor : ∀ i : Fin n,
      1 - contragredientSatake α i * qPowNeg q s =
        (-1 : ℂ) * (α i)⁻¹ * qPowNeg q s * (1 - α i * qPowNeg q (-s)) := by
    intro i
    have hαi : α i ≠ 0 := hα i
    have hq_ne : qPowNeg q s ≠ 0 := qPowNeg_ne_zero q s
    rw [contragredientSatake_apply, qPowNeg_neg]
    field_simp [hαi, hq_ne]
    ring
  rw [Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib]

/-- Exact contragredient relation for `unramifiedLocalL` when $\alpha_i \ne 0$ for all $i$. -/
theorem unramifiedLocalL_contragredient {n : ℕ} (q : ℝ) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) (s : ℂ) :
    unramifiedLocalL q (contragredientSatake α) s =
      (-1 : ℂ) ^ n * Matrix.det (Matrix.diagonal α) * (qPowNeg q (-s)) ^ n *
        unramifiedLocalL q α (-s) := by
  rw [unramifiedLocalL_def, unramifiedLocalL_def, det_satakeCharMatrix_contragredient q hα s,
    qPowNeg_neg]
  simp only [mul_inv, inv_inv]
  have hneg_inv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
    rw [← inv_pow]
    norm_num
  rw [hneg_inv, inv_pow]

/-- Unitary contragredient conjugation symmetry for the Satake determinant: when $\|\alpha_i\| = 1$
for all $i$, $\mathrm{det}(I_n - q^{-\bar{s}}\,\mathrm{diag}(\widetilde{\alpha})) =
\overline{\mathrm{det}(I_n - q^{-s}\,\mathrm{diag}(\alpha))}$. -/
theorem det_satakeCharMatrix_contragredient_conj {n : ℕ} (q : ℝ) {α : Fin n → ℂ}
    (hunit : ∀ i : Fin n, ‖α i‖ = 1) (s : ℂ) :
    Matrix.det (satakeCharMatrix q (contragredientSatake α) (starRingEnd ℂ s)) =
      starRingEnd ℂ (Matrix.det (satakeCharMatrix q α s)) := by
  rw [contragredientSatake_eq_conj_of_unitary hunit, det_satakeCharMatrix, det_satakeCharMatrix,
    qPowNeg_conj, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_sub, map_one, map_mul]

/-- Unitary contragredient conjugation symmetry $L_v(\bar{s}, \widetilde{\alpha}) =
\overline{L_v(s, \alpha)}$ when $\|\alpha_i\| = 1$ for all $i$. -/
theorem unramifiedLocalL_contragredient_conj {n : ℕ} (q : ℝ) {α : Fin n → ℂ}
    (hunit : ∀ i : Fin n, ‖α i‖ = 1) (s : ℂ) :
    unramifiedLocalL q (contragredientSatake α) (starRingEnd ℂ s) =
      starRingEnd ℂ (unramifiedLocalL q α s) := by
  rw [unramifiedLocalL_def, unramifiedLocalL_def, det_satakeCharMatrix_contragredient_conj q hunit,
    map_inv₀]

end Contragredient

/-! ### Partial global standard Euler product $L^S(s, \pi)$ and multi-place matching -/

section PartialEulerProduct

/-- Partial global standard Euler product $L_T(s, \pi) := \prod_{v \in T} L_v(s, \alpha_v)$. -/
@[expose]
noncomputable def partialStandardL {V : Type*} {n : ℕ} (T : Finset V) (q : V → ℝ)
    (α : V → Fin n → ℂ) (s : ℂ) : ℂ :=
  ∏ v ∈ T, unramifiedLocalL (q v) (α v) s

/-- Unfolding formula for `GodementJacquet.SatakeEuler.partialStandardL`. -/
lemma partialStandardL_def {V : Type*} {n : ℕ} (T : Finset V) (q : V → ℝ)
    (α : V → Fin n → ℂ) (s : ℂ) :
    partialStandardL T q α s = ∏ v ∈ T, unramifiedLocalL (q v) (α v) s := rfl

@[simp]
theorem partialStandardL_empty {V : Type*} {n : ℕ} (q : V → ℝ) (α : V → Fin n → ℂ) (s : ℂ) :
    partialStandardL (∅ : Finset V) q α s = 1 := by
  rw [partialStandardL_def, Finset.prod_empty]

@[simp]
theorem partialStandardL_singleton {V : Type*} {n : ℕ} (v : V) (q : V → ℝ)
    (α : V → Fin n → ℂ) (s : ℂ) :
    partialStandardL {v} q α s = unramifiedLocalL (q v) (α v) s := by
  rw [partialStandardL_def, Finset.prod_singleton]

/-- Inserting a fresh unramified place $v \notin T$ multiplies `partialStandardL` by
$L_v(s, \alpha_v)$. -/
theorem partialStandardL_insert {V : Type*} [DecidableEq V] {n : ℕ} {v : V} {T : Finset V}
    (hv : v ∉ T) (q : V → ℝ) (α : V → Fin n → ℂ) (s : ℂ) :
    partialStandardL (insert v T) q α s =
      unramifiedLocalL (q v) (α v) s * partialStandardL T q α s := by
  rw [partialStandardL_def, partialStandardL_def, Finset.prod_insert hv]

/-- Multiplicativity of `partialStandardL` across disjoint finite sets of places $T_1, T_2$. -/
theorem partialStandardL_union_disjoint {V : Type*} [DecidableEq V] {n : ℕ}
    {T₁ T₂ : Finset V} (hdisj : Disjoint T₁ T₂) (q : V → ℝ) (α : V → Fin n → ℂ) (s : ℂ) :
    partialStandardL (T₁ ∪ T₂) q α s =
      partialStandardL T₁ q α s * partialStandardL T₂ q α s := by
  rw [partialStandardL_def, partialStandardL_def, partialStandardL_def, Finset.prod_union hdisj]

/-- Non-vanishing $L_T(s, \pi) \ne 0$ whenever $\|\alpha_{v, i} q_v^{-s}\| < 1$ for all $v \in
T$. -/
theorem partialStandardL_ne_zero {V : Type*} {n : ℕ} {T : Finset V} {q : V → ℝ}
    {α : V → Fin n → ℂ} {s : ℂ}
    (hα : ∀ v ∈ T, ∀ i : Fin n, ‖α v i * qPowNeg (q v) s‖ < 1) :
    partialStandardL T q α s ≠ 0 := by
  rw [partialStandardL_def]
  exact Finset.prod_ne_zero_iff.mpr fun v hv ↦ unramifiedLocalL_ne_zero (hα v hv)

/-- Holomorphicity of $s \mapsto L_T(s, \pi)$ when $\|\alpha_{v, i} q_v^{-s}\| < 1$ for all $v \in
T$. -/
theorem differentiableAt_partialStandardL {V : Type*} {n : ℕ} {T : Finset V} {q : V → ℝ}
    {α : V → Fin n → ℂ} {s : ℂ}
    (hα : ∀ v ∈ T, ∀ i : Fin n, ‖α v i * qPowNeg (q v) s‖ < 1) :
    DifferentiableAt ℂ (partialStandardL T q α) s :=
  differentiableAt_finset_prod T fun v hv ↦ differentiableAt_unramifiedLocalL (hα v hv)

/-- Multi-place unramified Godement–Jacquet summand indexed by $T$-adic valuation tuples
$K : T \to \mathrm{Fin}\,n \to \mathbb{N}$. -/
@[expose]
noncomputable def multiPlaceZetaTerm {V : Type*} {n : ℕ} (T : Finset V) (q : V → ℝ)
    (α : V → Fin n → ℂ) (s : ℂ) (K : T → Fin n → ℕ) : ℂ :=
  ∏ v : T, unramifiedZetaTerm (q v.1) (α v.1) s (K v)

/-- Unfolding formula for `GodementJacquet.SatakeEuler.multiPlaceZetaTerm`. -/
lemma multiPlaceZetaTerm_def {V : Type*} {n : ℕ} (T : Finset V) (q : V → ℝ)
    (α : V → Fin n → ℂ) (s : ℂ) (K : T → Fin n → ℕ) :
    multiPlaceZetaTerm T q α s K = ∏ v : T, unramifiedZetaTerm (q v.1) (α v.1) s (K v) := rfl

/-- Bijection splitting valuation tuples on `insert v₀ T` (`v₀ ∉ T`). -/
private def insertPlaceTupleEquiv {V : Type*} [DecidableEq V] {W : Type*} {v₀ : V} {T : Finset V}
    (hv₀ : v₀ ∉ T) : (W × (T → W)) ≃ (↥(insert v₀ T) → W) where
  toFun p u :=
    if hu : u.1 = v₀ then p.1
    else p.2 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
  invFun K :=
    (K ⟨v₀, Finset.mem_insert_self v₀ T⟩, fun u ↦ K ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
  left_inv p := by
    ext
    · simp only [↓reduceDIte]
    · rename_i u
      have hne : u.1 ≠ v₀ := fun h ↦ hv₀ (h ▸ u.2)
      simp only [hne, ↓reduceDIte, Subtype.coe_eta]
  right_inv K := by
    funext u
    by_cases hu : u.1 = v₀
    · simp only [hu, ↓reduceDIte]
      exact congrArg K (Subtype.ext hu.symm)
    · simp only [hu, ↓reduceDIte, Subtype.coe_eta]

/-- Factorization of `multiPlaceZetaTerm` across `insertPlaceTupleEquiv`. -/
private lemma multiPlaceZetaTerm_insert_equiv {V : Type*} [DecidableEq V] {n : ℕ} {v₀ : V}
    {T : Finset V} (hv₀ : v₀ ∉ T) (q : V → ℝ) (α : V → Fin n → ℂ) (s : ℂ)
    (p : (Fin n → ℕ) × (T → Fin n → ℕ)) :
    multiPlaceZetaTerm (insert v₀ T) q α s (insertPlaceTupleEquiv hv₀ p) =
      unramifiedZetaTerm (q v₀) (α v₀) s p.1 * multiPlaceZetaTerm T q α s p.2 := by
  let e := insertPlaceTupleEquiv (W := Fin n → ℕ) hv₀
  let f : V → ℂ := fun x ↦
    if hx : x ∈ insert v₀ T then unramifiedZetaTerm (q x) (α x) s (e p ⟨x, hx⟩) else 1
  have hlhs : multiPlaceZetaTerm (insert v₀ T) q α s (e p) = ∏ x ∈ insert v₀ T, f x := by
    rw [multiPlaceZetaTerm_def, Finset.univ_eq_attach, ← Finset.prod_attach (insert v₀ T) f]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp only [f, u.2, ↓reduceDIte]
  rw [hlhs, Finset.prod_insert hv₀, ← Finset.prod_attach T f]
  have hhead : f v₀ = unramifiedZetaTerm (q v₀) (α v₀) s p.1 := by
    dsimp only [f, e, insertPlaceTupleEquiv, Equiv.coe_fn_mk]
    simp only [Finset.mem_insert_self, ↓reduceDIte]
  have htail : (∏ u ∈ T.attach, f u.1) = multiPlaceZetaTerm T q α s p.2 := by
    rw [multiPlaceZetaTerm_def, Finset.univ_eq_attach]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hmem : u.1 ∈ insert v₀ T := Finset.mem_insert_of_mem u.2
    have hne : u.1 ≠ v₀ := fun h ↦ hv₀ (h ▸ u.2)
    dsimp only [f, e, insertPlaceTupleEquiv, Equiv.coe_fn_mk]
    simp only [hmem, hne, ↓reduceDIte, Subtype.coe_eta]
  rw [hhead, htail]

/-- Absolute summability of the $T$-adic multi-place Godement–Jacquet valuation series over
$K : T \to \mathrm{Fin}\,n \to \mathbb{N}$ whenever $\|\alpha_{v, i} q_v^{-s}\| < 1$. -/
theorem summable_norm_multiPlaceZetaTerm {V : Type*} {n : ℕ} {T : Finset V} {q : V → ℝ}
    {α : V → Fin n → ℂ} {s : ℂ}
    (hα : ∀ v ∈ T, ∀ i : Fin n, ‖α v i * qPowNeg (q v) s‖ < 1) :
    Summable (fun K : T → Fin n → ℕ ↦ ‖multiPlaceZetaTerm T q α s K‖) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (hasSum_fintype _).summable
  | insert v₀ T hv₀ ih =>
    let e := insertPlaceTupleEquiv (W := Fin n → ℕ) hv₀
    have hf : Summable (fun k₀ : Fin n → ℕ ↦ ‖unramifiedZetaTerm (q v₀) (α v₀) s k₀‖) :=
      summable_norm_unramifiedZetaTerm (hα v₀ (Finset.mem_insert_self v₀ T))
    have hg : Summable (fun K' : T → Fin n → ℕ ↦ ‖multiPlaceZetaTerm T q α s K'‖) :=
      ih (fun v hv ↦ hα v (Finset.mem_insert_of_mem hv))
    have hprod : Summable (fun p : (Fin n → ℕ) × (T → Fin n → ℕ) ↦
        ‖unramifiedZetaTerm (q v₀) (α v₀) s p.1‖ * ‖multiPlaceZetaTerm T q α s p.2‖) :=
      Summable.mul_of_nonneg hf hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [← e.summable_iff]
    refine hprod.congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [multiPlaceZetaTerm_insert_equiv hv₀ q α s p, norm_mul]

/-- Factorized multi-place Godement–Jacquet matching theorem: summing the $T$-adic valuation
series over all $K : T \to \mathrm{Fin}\,n \to \mathbb{N}$ recovers `partialStandardL T q α s`. -/
theorem tsum_multiPlaceZetaTerm_eq_partialStandardL {V : Type*} {n : ℕ} {T : Finset V}
    {q : V → ℝ} {α : V → Fin n → ℂ} {s : ℂ}
    (hα : ∀ v ∈ T, ∀ i : Fin n, ‖α v i * qPowNeg (q v) s‖ < 1) :
    (∑' K : T → Fin n → ℕ, multiPlaceZetaTerm T q α s K) = partialStandardL T q α s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [tsum_fintype, partialStandardL_empty]
    simp only [multiPlaceZetaTerm_def, Finset.univ_eq_empty, Finset.prod_empty, Finset.univ_unique,
      Finset.sum_singleton]
  | insert v₀ T hv₀ ih =>
    let e := insertPlaceTupleEquiv (W := Fin n → ℕ) hv₀
    have hf : Summable (fun k₀ : Fin n → ℕ ↦ ‖unramifiedZetaTerm (q v₀) (α v₀) s k₀‖) :=
      summable_norm_unramifiedZetaTerm (hα v₀ (Finset.mem_insert_self v₀ T))
    have hg : Summable (fun K' : T → Fin n → ℕ ↦ ‖multiPlaceZetaTerm T q α s K'‖) :=
      summable_norm_multiPlaceZetaTerm (fun v hv ↦ hα v (Finset.mem_insert_of_mem hv))
    rw [← e.tsum_eq]
    rw [tsum_congr (multiPlaceZetaTerm_insert_equiv hv₀ q α s),
      ← tsum_mul_tsum_of_summable_norm hf hg,
      tsum_unramifiedZetaTerm_eq_unramifiedLocalL (hα v₀ (Finset.mem_insert_self v₀ T)),
      ih (fun v hv ↦ hα v (Finset.mem_insert_of_mem hv)), partialStandardL_insert hv₀]

/-- Product-of-series expansion of `partialStandardL` in terms of $h_m(\alpha_v)$ across $v \in
T$. -/
theorem partialStandardL_eq_prod_tsum {V : Type*} {n : ℕ} {T : Finset V} {q : V → ℝ}
    {α : V → Fin n → ℂ} {s : ℂ}
    (hα : ∀ v ∈ T, ∀ i : Fin n, ‖α v i * qPowNeg (q v) s‖ < 1) :
    partialStandardL T q α s =
      ∏ v ∈ T, ∑' m : ℕ, completeSymmPoly n m (α v) * (qPowNeg (q v) s) ^ m := by
  rw [partialStandardL_def]
  exact Finset.prod_congr rfl fun v hv ↦ (tsum_completeSymmPoly_eq_unramifiedLocalL (hα v hv)).symm

end PartialEulerProduct

/-! ### Classical $n = 2$ Hecke witness and spectral-radius sharpness counterexample -/

section RankTwoAndSharpness

/-- Classical $\mathrm{GL}_2$ quadratic Satake determinant expansion:
$\mathrm{det}(I_2 - q^{-s}\,\mathrm{diag}(\alpha_0, \alpha_1)) =
1 - (\alpha_0 + \alpha_1) q^{-s} + \alpha_0 \alpha_1 q^{-2s}$. -/
theorem det_satakeCharMatrix_rank_two (q : ℝ) (α : Fin 2 → ℂ) (s : ℂ) :
    Matrix.det (satakeCharMatrix q α s) =
      1 - (α 0 + α 1) * qPowNeg q s + (α 0 * α 1) * (qPowNeg q s) ^ 2 := by
  rw [det_satakeCharMatrix, Fin.prod_univ_two]
  ring

/-- Matrix trace-and-determinant form of the $\mathrm{GL}_2$ Satake polynomial:
$1 - \mathrm{tr}(\mathrm{diag}(\alpha))\,q^{-s} + \mathrm{det}(\mathrm{diag}(\alpha))\,q^{-2s}$. -/
theorem det_satakeCharMatrix_rank_two_trace_det (q : ℝ) (α : Fin 2 → ℂ) (s : ℂ) :
    Matrix.det (satakeCharMatrix q α s) =
      1 - Matrix.trace (Matrix.diagonal α) * qPowNeg q s +
        Matrix.det (Matrix.diagonal α) * (qPowNeg q s) ^ 2 := by
  rw [det_satakeCharMatrix_rank_two, Matrix.trace_diagonal, Matrix.det_diagonal,
    Fin.sum_univ_two, Fin.prod_univ_two]

/-- Classical $\mathrm{GL}_2$ Hecke local Euler factor
$L_v(s, (\alpha_0, \alpha_1)) = (1 - (\alpha_0 + \alpha_1) q^{-s} + \alpha_0 \alpha_1
q^{-2s})^{-1}$. -/
theorem unramifiedLocalL_rank_two (q : ℝ) (α : Fin 2 → ℂ) (s : ℂ) :
    unramifiedLocalL q α s =
      (1 - (α 0 + α 1) * qPowNeg q s + (α 0 * α 1) * (qPowNeg q s) ^ 2)⁻¹ := by
  rw [unramifiedLocalL_def, det_satakeCharMatrix_rank_two]

/-- Explicit degree-$2$ complete homogeneous symmetric polynomial in two variables:
$h_2(\alpha_0, \alpha_1) = \alpha_0^2 + \alpha_0 \alpha_1 + \alpha_1^2$. -/
theorem completeSymmPoly_two_rank_two (α : Fin 2 → ℂ) :
    completeSymmPoly 2 2 α = (α 0) ^ 2 + α 0 * α 1 + (α 1) ^ 2 := by
  rw [completeSymmPoly_succ_vars 1 2 α, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.sub_zero, completeSymmPoly_rank_one, Function.comp_apply,
    Fin.succ_zero_eq_one]
  ring

/-- Explicit Ramanujan-tempered unitary $\mathrm{GL}_2$ Satake parameter tuple
$\alpha = (i, -i)$ with trace $a_2 = 0$ and central character $\omega(2) = 1$. -/
@[expose]
def dyadicTemperedWitness : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Every coordinate of `dyadicTemperedWitness` has norm $1$. -/
theorem norm_dyadicTemperedWitness (i : Fin 2) : ‖dyadicTemperedWitness i‖ = 1 := by
  rcases i with ⟨_ | ⟨_ | k⟩, hk⟩
  · change ‖Complex.I‖ = 1
    exact Complex.norm_I
  · change ‖-Complex.I‖ = 1
    rw [norm_neg, Complex.norm_I]
  · omega

/-- Closed-form evaluation at $q = 2$, $s = 1$ for $\alpha = (i, -i)$:
$L_2(1, (i, -i)) = (1 + 2^{-2})^{-1} = 4 / 5$. -/
theorem unramifiedLocalL_dyadicTemperedWitness_one :
    unramifiedLocalL 2 dyadicTemperedWitness 1 = 4 / 5 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [unramifiedLocalL_rank_two, qPowNeg_one_right h2]
  have h0 : dyadicTemperedWitness 0 = Complex.I := rfl
  have h1 : dyadicTemperedWitness 1 = -Complex.I := rfl
  rw [h0, h1, Complex.ofReal_ofNat]
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [add_neg_cancel, zero_mul, sub_zero, hI, one_mul]
  norm_num

/-- Closed-form evaluation of the $2$-dimensional Godement–Jacquet valuation series at $q = 2$,
$s = 1$ on `dyadicTemperedWitness`. -/
theorem tsum_dyadicTemperedWitness_one :
    (∑' k : Fin 2 → ℕ, unramifiedZetaTerm 2 dyadicTemperedWitness 1 k) = 4 / 5 := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hα : ∀ i : Fin 2, ‖dyadicTemperedWitness i‖ ≤ 1 :=
    fun i ↦ (norm_dyadicTemperedWitness i).le
  have hs : (0 : ℝ) < (1 : ℂ).re := by simp only [Complex.one_re, zero_lt_one]
  rw [(ramanujan_halfPlane_convergence hq hα hs).2.1, unramifiedLocalL_dyadicTemperedWitness_one]

/-- Boundary spectral norm identity: at $s = 0$ and $z = 1$, $\|z \cdot q^{-0}\| = 1$. -/
theorem norm_mul_qPowNeg_zero_eq_one (q : ℝ) {z : ℂ} (hz : z = 1) :
    ‖z * qPowNeg q 0‖ = 1 := by
  rw [hz, qPowNeg_zero, mul_one, norm_one]

/-- **Boundary Pole Witness** (general index): if $\alpha_{i_0} = 1$, then
$\mathrm{det}(I_n - q^{-0}\,\mathrm{diag}(\alpha)) = 0$. -/
theorem det_satakeCharMatrix_zero_eq_zero_of_mem {n : ℕ} (q : ℝ) {α : Fin n → ℂ} {i₀ : Fin n}
    (hα : α i₀ = 1) : Matrix.det (satakeCharMatrix q α 0) = 0 := by
  rw [det_satakeCharMatrix]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [hα, qPowNeg_zero, mul_one, sub_self]

/-- **Boundary Pole Witness** ($\alpha_0 = 1$): for $n + 1 \ge 1$ and $\alpha_0 = 1$,
$\mathrm{det}(I_{n+1} - q^{-0}\,\mathrm{diag}(\alpha)) = 0$. -/
theorem det_satakeCharMatrix_zero_eq_zero {n : ℕ} (q : ℝ) {α : Fin (n + 1) → ℂ} (hα : α 0 = 1) :
    Matrix.det (satakeCharMatrix q α 0) = 0 :=
  det_satakeCharMatrix_zero_eq_zero_of_mem q hα

/-- **Spectral-Radius Sharpness Counterexample** (multi-index valuation series): for $n \ge 1$ and
$\alpha_i = 1$ at $s = 0$, the valuation series fails to be summable. -/
theorem not_summable_unramifiedZetaTerm_trivial_zero {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    ¬ Summable (fun k : Fin n → ℕ ↦
      (∏ i : Fin n, ((1 : ℂ)) ^ (k i)) * (qPowNeg q 0) ^ (∑ i : Fin n, k i)) := by
  intro hsum
  let i₀ : Fin n := ⟨0, hn⟩
  let ι : ℕ → (Fin n → ℕ) := fun m ↦ Function.update 0 i₀ m
  have hι_inj : Function.Injective ι := fun m₁ m₂ hm ↦ by
    simpa only [ι, Function.update_self] using congrFun hm i₀
  have hsub : Summable (fun m : ℕ ↦
      (∏ i : Fin n, ((1 : ℂ)) ^ (ι m i)) * (qPowNeg q 0) ^ (∑ i : Fin n, ι m i)) :=
    hsum.comp_injective hι_inj
  have hconst : (fun m : ℕ ↦
      (∏ i : Fin n, ((1 : ℂ)) ^ (ι m i)) * (qPowNeg q 0) ^ (∑ i : Fin n, ι m i)) =
      fun _ : ℕ ↦ (1 : ℂ) := by
    funext m
    simp only [one_pow, Finset.prod_const_one, qPowNeg_zero, mul_one]
  rw [hconst] at hsub
  have htend := hsub.tendsto_atTop_zero
  rw [tendsto_const_nhds_iff] at htend
  exact one_ne_zero htend

/-- **Spectral-Radius Sharpness Counterexample** (symmetric-polynomial series): for $n \ge 1$ and
$\alpha_i = 1$ at $s = 0$, $\sum_{m=0}^\infty h_m(1, \dots, 1)\,q^{-0 \cdot m}$ fails to be
summable. -/
theorem not_summable_completeSymmPoly_trivial_zero {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    ¬ Summable (fun m : ℕ ↦ completeSymmPoly n m (fun _ ↦ 1) * (qPowNeg q 0) ^ m) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  let i₀ : Fin n := ⟨0, hn⟩
  have hge_one : ∀ m : ℕ, 1 ≤ ‖completeSymmPoly n m (fun _ ↦ 1) * (qPowNeg q 0) ^ m‖ := by
    intro m
    let km : Fin n → ℕ := Function.update 0 i₀ m
    have hkm_mem : km ∈ valuationShell n m := by
      rw [mem_valuationShell_iff_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have herase : ∑ j ∈ Finset.univ.erase i₀, km j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [km, Function.update_of_ne (Finset.mem_erase.mp hj).1, Pi.zero_apply]
      rw [herase]
      simp only [km, Function.update_self, add_zero]
    have hcard_pos : 1 ≤ (valuationShell n m).card := Finset.one_le_card.mpr ⟨km, hkm_mem⟩
    have hpoly : completeSymmPoly n m (fun _ ↦ 1) = ((valuationShell n m).card : ℂ) := by
      rw [completeSymmPoly_def]
      simp only [one_pow, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpoly, qPowNeg_zero, one_pow, mul_one, Complex.norm_natCast]
    exact_mod_cast hcard_pos
  rcases (Metric.tendsto_atTop.mp htend) ((1 : ℝ) / 2) (by norm_num) with ⟨N, hN⟩
  have hdist := hN N le_rfl
  rw [dist_zero_right] at hdist
  have h1 := hge_one N
  linarith

end RankTwoAndSharpness

end PaperLib.GodementJacquet.SatakeEuler

end
