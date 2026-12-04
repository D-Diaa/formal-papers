module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Distributions.WickComplex
import PaperLib.Probability.Moments.Isserlis
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Marcus's Permanent Inequality, Gaussian Product Inequalities, and Frenkel's Theorem

This module establishes the foundations of the Gaussian product inequality (GPI) program:

1. **Marcus's permanent inequality** for real positive-semidefinite matrices:
   `∏ i, S i i ≤ S.permanent`, nonnegativity `0 ≤ S.permanent`, and the sharp diagonal equality
   characterization when every diagonal entry is nonzero.
2. **Canonical definitions and universal probability-space transfer**:
   `PaperLib.ProbabilityTheory.GaussianProductInequality`, the open
   `PaperLib.ProbabilityTheory.GaussianProductConjecture`, and transfer lemmas lifting inequalities
   and independence equality characterizations from `multivariateGaussian 0 S` to arbitrary centered
   jointly Gaussian random vectors `HasGaussianLaw (fun ω i ↦ X i ω) P` on any probability space
   `(Ω, P)`.
3. **Frenkel's theorem (2008)**:
   `S.permanent ≤ ∫ x, (∏ i, x i ^ 2) ∂(multivariateGaussian 0 S)` via complex Wick polynomials,
   yielding `PaperLib.ProbabilityTheory.gaussianProductInequality_two` (the complete exponent-`2`
   case $\mathrm{GPI}_n(2, \dots, 2)$ with its non-degenerate equality characterization) and the
   arbitrary-space corollary
   `PaperLib.ProbabilityTheory.HasGaussianLaw.prod_integral_sq_le_integral_prod_sq`.
4. **Sharpness and non-vacuity witnesses**:
   a symmetric indefinite `3 × 3` matrix violating Marcus's permanent inequality (`-2 < -1`), and a
   singular rank-`1` positive-semidefinite `3 × 3` matrix witnessing sharpness of the non-zero
   diagonal hypothesis in the GPI equality characterization.

## Main declarations

- **Marcus's permanent inequality**: `PaperLib.Matrix.PosSemidef.prod_diag_le_permanent`,
  `PaperLib.Matrix.PosSemidef.permanent_eq_prod_diag_iff`,
  `PaperLib.Matrix.PosSemidef.permanent_nonneg`.
- **Gaussian product inequality & conjecture**:
  `PaperLib.ProbabilityTheory.GaussianProductInequality`,
  `PaperLib.ProbabilityTheory.gaussianProductInequality_def`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.posSemidef_covMatrix`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.hasLaw_toLp_multivariateGaussian_zero`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.iIndepFun_iff_cov_eq_zero`,
  `PaperLib.ProbabilityTheory.GaussianProductInequality.ineq_of_hasGaussianLaw`,
  `PaperLib.ProbabilityTheory.GaussianProductInequality.eq_iff_of_hasGaussianLaw`,
  `PaperLib.ProbabilityTheory.GaussianProductInequality.eq_iff_iIndepFun_of_hasGaussianLaw`,
  `PaperLib.ProbabilityTheory.GaussianProductInequality.apply_hasGaussianLaw`,
  `PaperLib.ProbabilityTheory.GaussianProductInequality.even_pow_of_hasGaussianLaw`,
  `PaperLib.ProbabilityTheory.GaussianProductConjecture`,
  `PaperLib.ProbabilityTheory.gaussianProductConjecture_def`,
  `PaperLib.ProbabilityTheory.gaussianProductConjecture_iff_even_pos`.
- **Frenkel's theorem**:
  `PaperLib.ProbabilityTheory.permanent_le_integral_prod_sq_multivariateGaussian_zero`,
  `PaperLib.ProbabilityTheory.gaussianProductInequality_two`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.prod_integral_sq_le_integral_prod_sq`.
- **Sharpness witnesses**: `PaperLib.Matrix.not_prod_diag_le_permanent_of_not_posSemidef`,
  `PaperLib.ProbabilityTheory.exists_posSemidef_fin3_eq_not_diag`.
-/

public section

open Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators Nat

/-! ### 1. Marcus's Permanent Inequality for Real PSD Matrices -/

namespace PaperLib.Matrix

section MarcusPermanent

open scoped MatrixOrder

/-- Permanent of the `(a, b)` cofactor submatrix of a `(k + 1) × (k + 1)` real matrix `C`,
deleting row `a` and column `b`. -/
private def minorPerm {k : ℕ} (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (a b : Fin (k + 1)) : ℝ :=
  ∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, C (a.succAbove (τ l)) (b.succAbove l)

private def permSendToZero {k : ℕ} (b : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv' b).trans ((Equiv.optionCongr τ).trans (finSuccEquiv k).symm)

private lemma permSendToZero_apply_self {k : ℕ} (b : Fin (k + 1)) (τ : Equiv.Perm (Fin k)) :
    permSendToZero b τ b = 0 := by
  simp [permSendToZero]

private lemma permSendToZero_apply_succAbove {k : ℕ} (b : Fin (k + 1)) (τ : Equiv.Perm (Fin k))
    (l : Fin k) :
    permSendToZero b τ (b.succAbove l) = (τ l).succ := by
  simp [permSendToZero]

private lemma permSendToZero_uncurry_bijective (k : ℕ) :
    Function.Bijective (fun p : Fin (k + 1) × Equiv.Perm (Fin k) ↦ permSendToZero p.1 p.2) := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun ⟨b₁, τ₁⟩ ⟨b₂, τ₂⟩ h ↦ ?_, ?_⟩
  · dsimp only at h
    have hb : b₁ = b₂ := by
      have h0 : permSendToZero b₂ τ₂ b₁ = permSendToZero b₂ τ₂ b₂ := by
        calc permSendToZero b₂ τ₂ b₁ = permSendToZero b₁ τ₁ b₁ := by rw [h]
          _ = 0 := permSendToZero_apply_self b₁ τ₁
          _ = permSendToZero b₂ τ₂ b₂ := (permSendToZero_apply_self b₂ τ₂).symm
      exact (permSendToZero b₂ τ₂).injective h0
    subst hb
    have hτ : τ₁ = τ₂ := by
      ext l
      have hl : permSendToZero b₁ τ₁ (b₁.succAbove l) =
          permSendToZero b₁ τ₂ (b₁.succAbove l) := by rw [h]
      rw [permSendToZero_apply_succAbove, permSendToZero_apply_succAbove] at hl
      exact congrArg Fin.val (Fin.succ_injective _ hl)
    subst hτ; rfl
  · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
      Nat.factorial_succ]

private lemma succ_succAbove_zero {k : ℕ} (a : Fin (k + 1)) :
    a.succ.succAbove (0 : Fin (k + 1)) = 0 := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · exact Fin.succ_pos a

private lemma succ_succAbove_succ {k : ℕ} (a : Fin (k + 1)) (l : Fin k) :
    a.succ.succAbove l.succ = (a.succAbove l).succ := by
  by_cases h : l.castSucc < a
  · rw [Fin.succAbove_of_castSucc_lt a l h, Fin.succAbove_of_castSucc_lt a.succ l.succ]
    · simp [Fin.castSucc_succ]
    · simpa [Fin.castSucc_succ] using Fin.succ_lt_succ_iff.mpr h
  · push Not at h
    rw [Fin.succAbove_of_le_castSucc a l h, Fin.succAbove_of_le_castSucc a.succ l.succ]
    · exact Fin.succ_le_succ_iff.mpr h

/-- Recursive expansion of the permanent of a real symmetric `(k + 2) × (k + 2)` matrix along its
first row and column. -/
private lemma permanent_succ_succ_of_isSymm {k : ℕ}
    {S : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hSymm : S.IsSymm) :
    S.permanent =
      S 0 0 * (S.submatrix Fin.succ Fin.succ).permanent +
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
        S 0 a.succ * S 0 b.succ * minorPerm (S.submatrix Fin.succ Fin.succ) a b := by
  rw [Matrix.permanent, ← (Equiv.Perm.decomposeFin' (n := k)).symm.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  · simp only [Equiv.Perm.decomposeFin'_symm, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp [Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← (Equiv.ofBijective _ (permSendToZero_uncurry_bijective k)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Equiv.ofBijective_apply, Equiv.Perm.decomposeFin'_symm, minorPerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'Symm_zero,
      b.prod_univ_succAbove (fun x ↦ S (Equiv.Perm.decomposeFin'Symm a.succ
        (permSendToZero b τ) x.succ) x.succ)]
    simp only [Equiv.Perm.decomposeFin'Symm_succ, permSendToZero_apply_self,
      permSendToZero_apply_succAbove, succ_succAbove_zero, succ_succAbove_succ,
      Matrix.submatrix_apply]
    rw [hSymm.apply a.succ 0, mul_assoc]

/-- Sum-of-squares identity establishing positive semidefiniteness of the cofactor-permanent form
for any real positive-semidefinite matrix `C`. -/
private lemma factorial_mul_sum_minorPerm_eq_sum_sq {k : ℕ}
    {C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hC : C.PosSemidef) (v : Fin (k + 1) → ℝ) :
    (k.factorial : ℝ) *
        (∑ a : Fin (k + 1), ∑ b : Fin (k + 1), v a * v b * minorPerm C a b) =
      ∑ f : Fin k → Fin (k + 1),
        (∑ a : Fin (k + 1), v a *
          ∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, CFC.sqrt C (a.succAbove (τ l)) (f l)) ^ 2 := by
  let R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := CFC.sqrt C
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have hR_sq : R * R = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hRR : ∀ i j : Fin (k + 1), ∑ r : Fin (k + 1), R i r * R j r = C i j := fun i j ↦ by
    calc ∑ r : Fin (k + 1), R i r * R j r
        = ∑ r : Fin (k + 1), R i r * R r j :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hR_symm.apply r j]
      _ = (R * R) i j := (Matrix.mul_apply (M := R) (N := R) (i := i) (k := j)).symm
      _ = C i j := by rw [hR_sq]
  have hterm : ∀ f : Fin k → Fin (k + 1),
      (∑ a : Fin (k + 1), v a *
        ∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, R (a.succAbove (τ l)) (f l)) ^ 2 =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), v a * v b *
        ∑ τ₁ : Equiv.Perm (Fin k), ∑ τ₂ : Equiv.Perm (Fin k),
          ∏ l : Fin k, (R (a.succAbove (τ₁ l)) (f l) * R (b.succAbove (τ₂ l)) (f l)) := fun f ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show (v a * ∑ τ₁ : Equiv.Perm (Fin k), ∏ l, R (a.succAbove (τ₁ l)) (f l)) *
        (v b * ∑ τ₂ : Equiv.Perm (Fin k), ∏ l, R (b.succAbove (τ₂ l)) (f l)) =
        v a * v b * ((∑ τ₁ : Equiv.Perm (Fin k), ∏ l, R (a.succAbove (τ₁ l)) (f l)) *
          (∑ τ₂ : Equiv.Perm (Fin k), ∏ l, R (b.succAbove (τ₂ l)) (f l))) by ring]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  simp_rw [show CFC.sqrt C = R from rfl, hterm]
  rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  rw [show (k.factorial : ℝ) * (v a * v b * minorPerm C a b) =
      v a * v b * ((k.factorial : ℝ) * minorPerm C a b) by ring]
  congr 1
  have hswap :
      (∑ f : Fin k → Fin (k + 1), ∑ τ₁ : Equiv.Perm (Fin k), ∑ τ₂ : Equiv.Perm (Fin k),
        ∏ l : Fin k, (R (a.succAbove (τ₁ l)) (f l) * R (b.succAbove (τ₂ l)) (f l))) =
      ∑ τ₂ : Equiv.Perm (Fin k), ∑ τ₁ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin (k + 1),
        ∏ l : Fin k, (R (a.succAbove (τ₁ l)) (f l) * R (b.succAbove (τ₂ l)) (f l)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  have hinner : ∀ τ₂ : Equiv.Perm (Fin k),
      (∑ τ₁ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin (k + 1),
        ∏ l : Fin k, (R (a.succAbove (τ₁ l)) (f l) * R (b.succAbove (τ₂ l)) (f l))) =
      minorPerm C a b := fun τ₂ ↦ by
    have hprod_sum : ∀ τ₁ : Equiv.Perm (Fin k),
        (∑ f : Fin k → Fin (k + 1),
          ∏ l : Fin k, (R (a.succAbove (τ₁ l)) (f l) * R (b.succAbove (τ₂ l)) (f l))) =
        ∏ l : Fin k, C (a.succAbove ((τ₁ * τ₂⁻¹) l)) (b.succAbove l) := fun τ₁ ↦ by
      rw [(Fintype.prod_sum fun l r ↦
        R (a.succAbove (τ₁ l)) r * R (b.succAbove (τ₂ l)) r).symm]
      simp_rw [hRR]
      exact Fintype.prod_equiv τ₂ _ _ fun l ↦ by simp [Equiv.Perm.mul_apply]
    simp_rw [hprod_sum]
    exact Equiv.sum_comp (Equiv.mulRight τ₂⁻¹)
      (fun τ : Equiv.Perm (Fin k) ↦ ∏ l : Fin k, C (a.succAbove (τ l)) (b.succAbove l))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma sum_minorPerm_nonneg {k : ℕ}
    {C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hC : C.PosSemidef) (v : Fin (k + 1) → ℝ) :
    0 ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), v a * v b * minorPerm C a b := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsq : 0 ≤ (k.factorial : ℝ) *
      (∑ a : Fin (k + 1), ∑ b : Fin (k + 1), v a * v b * minorPerm C a b) := by
    rw [factorial_mul_sum_minorPerm_eq_sum_sq hC v]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact nonneg_of_mul_nonneg_right hsq hfac

private lemma minorPerm_eq_of_offDiag_zero {k : ℕ}
    {C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hdiag : ∀ x y : Fin (k + 1), x ≠ y → C x y = 0) (a b : Fin (k + 1)) :
    minorPerm C a b = if a = b then ∏ l : Fin k, C (a.succAbove l) (a.succAbove l) else 0 := by
  rw [minorPerm]
  split_ifs with hab
  · subst hab
    refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin k)) ?_ (fun h ↦ (h (mem_univ _)).elim)).trans
      (by simp)
    intro τ _ hτ
    obtain ⟨l, hl⟩ : ∃ l : Fin k, τ l ≠ l := by
      by_contra h
      push Not at h
      exact hτ (Equiv.ext h)
    exact Finset.prod_eq_zero (mem_univ l)
      (hdiag _ _ fun heq ↦ hl (Fin.succAbove_right_injective heq))
  · refine Finset.sum_eq_zero fun τ _ ↦ ?_
    obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
    refine Finset.prod_eq_zero (mem_univ (τ.symm l')) (hdiag _ _ ?_)
    rw [Equiv.apply_symm_apply, hl']
    exact (b.succAbove_ne _).symm

/-- **Marcus's Permanent Inequality**: for every real positive-semidefinite matrix
`S : Matrix (Fin n) (Fin n) ℝ`, the product of its diagonal entries is bounded above by its
permanent: `∏ i, S i i ≤ S.permanent`. -/
theorem PosSemidef.prod_diag_le_permanent {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    ∏ i : Fin n, S i i ≤ S.permanent := by
  induction n with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ m ih =>
    cases m with
    | zero => simp [Matrix.permanent_unique]
    | succ k =>
      have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
      let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := S.submatrix Fin.succ Fin.succ
      have hC : C.PosSemidef := hS.submatrix Fin.succ
      rw [Fin.prod_univ_succ, permanent_succ_succ_of_isSymm hSymm]
      have h1 : S 0 0 * ∏ i : Fin (k + 1), C i i ≤ S 0 0 * C.permanent :=
        mul_le_mul_of_nonneg_left (ih hC) hS.diag_nonneg
      have h2 : 0 ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
          S 0 a.succ * S 0 b.succ * minorPerm C a b :=
        sum_minorPerm_nonneg hC (fun a ↦ S 0 a.succ)
      simpa [C] using add_le_add h1 h2

/-- Every real positive-semidefinite matrix has a nonnegative permanent. -/
theorem PosSemidef.permanent_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    0 ≤ S.permanent :=
  (Finset.prod_nonneg fun _ _ ↦ hS.diag_nonneg).trans (PosSemidef.prod_diag_le_permanent hS)

/-- **Equality Case of Marcus's Permanent Inequality**: if `S : Matrix (Fin n) (Fin n) ℝ` is
positive semidefinite and has no zero diagonal entries, then `S.permanent = ∏ i, S i i` holds if
and only if `S` is diagonal. -/
theorem PosSemidef.permanent_eq_prod_diag_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ i : Fin n, S i i ≠ 0) :
    S.permanent = ∏ i : Fin n, S i i ↔ ∀ i j : Fin n, i ≠ j → S i j = 0 := by
  refine ⟨?_, fun hzero ↦ ?_⟩
  · induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m ih =>
      cases m with
      | zero =>
        intro _ i j hij
        exact (hij (Fin.eq_zero i |>.trans (Fin.eq_zero j).symm)).elim
      | succ k =>
        intro heq
        have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
        let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := S.submatrix Fin.succ Fin.succ
        have hC : C.PosSemidef := hS.submatrix Fin.succ
        have hC_diag : ∀ a : Fin (k + 1), C a a ≠ 0 := fun a ↦ hdiag a.succ
        have h0_pos : 0 < S 0 0 := lt_of_le_of_ne hS.diag_nonneg (Ne.symm (hdiag 0))
        have h1 : S 0 0 * ∏ a : Fin (k + 1), C a a ≤ S 0 0 * C.permanent :=
          mul_le_mul_of_nonneg_left (PosSemidef.prod_diag_le_permanent hC) h0_pos.le
        have h2 : 0 ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            S 0 a.succ * S 0 b.succ * minorPerm C a b :=
          sum_minorPerm_nonneg hC (fun a ↦ S 0 a.succ)
        rw [permanent_succ_succ_of_isSymm hSymm, Fin.prod_univ_succ] at heq
        have hC_eq : C.permanent = ∏ a : Fin (k + 1), C a a := by
          have hmul : S 0 0 * C.permanent = S 0 0 * ∏ a : Fin (k + 1), C a a := by
            change S 0 0 * C.permanent +
                ∑ a, ∑ b, S 0 a.succ * S 0 b.succ * minorPerm C a b =
              S 0 0 * ∏ a, C a a at heq
            linarith
          exact mul_left_cancel₀ h0_pos.ne' hmul
        have hQ_zero : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            S 0 a.succ * S 0 b.succ * minorPerm C a b = 0 := by
          change S 0 0 * C.permanent +
              ∑ a, ∑ b, S 0 a.succ * S 0 b.succ * minorPerm C a b =
            S 0 0 * ∏ a, C a a at heq
          rw [hC_eq] at heq
          linarith
        have hC_off : ∀ a b : Fin (k + 1), a ≠ b → C a b = 0 := ih hC hC_diag hC_eq
        have hQ_diag : ∑ a : Fin (k + 1),
            S 0 a.succ ^ 2 * ∏ l : Fin k, C (a.succAbove l) (a.succAbove l) = 0 := by
          rw [← hQ_zero]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a (fun b _ hba ↦ by
            rw [minorPerm_eq_of_offDiag_zero hC_off, ite_eq_right (Ne.symm hba), mul_zero])
            (fun h ↦ (h (mem_univ a)).elim), minorPerm_eq_of_offDiag_zero hC_off]
          simp [sq]
        have hrow0 : ∀ a : Fin (k + 1), S 0 a.succ = 0 := fun a ↦ by
          have hterm_zero : S 0 a.succ ^ 2 * ∏ l : Fin k, C (a.succAbove l) (a.succAbove l) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
              mul_nonneg (sq_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ hC.diag_nonneg)).mp hQ_diag a (mem_univ a)
          have hprod_pos : 0 < ∏ l : Fin k, C (a.succAbove l) (a.succAbove l) :=
            Finset.prod_pos fun l _ ↦
              lt_of_le_of_ne hC.diag_nonneg (Ne.symm (hC_diag (a.succAbove l)))
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm_zero).resolve_right hprod_pos.ne')
        intro i j
        refine Fin.cases ?_ (fun a ↦ ?_) i
        · refine Fin.cases (fun h ↦ (h rfl).elim) (fun b _ ↦ hrow0 b) j
        · refine Fin.cases (fun _ ↦ by
            have hs : S a.succ 0 = S 0 a.succ := hSymm.apply 0 a.succ
            rw [hs]; exact hrow0 a)
            (fun b hab ↦ hC_off a b (fun h ↦ hab (congrArg Fin.succ h))) j
  · have hEq : S = Matrix.diagonal (fun i ↦ S i i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, hzero i j hij]
    rw [hEq, Matrix.permanent_diagonal]
    simp

/-- Sharpness witness for Marcus's permanent inequality: the symmetric indefinite `3 × 3` matrix
with `-1` on the diagonal and `1` off the diagonal is not positive semidefinite and satisfies
`S.permanent = -2 < -1 = ∏ i, S i i`. -/
theorem not_prod_diag_le_permanent_of_not_posSemidef :
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ,
      S.IsSymm ∧ ¬ S.PosSemidef ∧ S.permanent < ∏ i : Fin 3, S i i := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else 1
  have hSymm : S.IsSymm := by
    ext i j; simp [S, eq_comm]
  have hNotPsd : ¬ S.PosSemidef := fun h ↦ by
    have h0 : 0 ≤ S 0 0 := h.diag_nonneg
    norm_num [S] at h0
  let C : Matrix (Fin 2) (Fin 2) ℝ := S.submatrix Fin.succ Fin.succ
  have hCSymm : C.IsSymm := by
    ext i j; simp [C, S, eq_comm]
  have hCperm : C.permanent = 2 := by
    rw [permanent_succ_succ_of_isSymm hCSymm]
    have h1 : (C.submatrix Fin.succ Fin.succ).permanent = -1 := by
      rw [Matrix.permanent_unique]; simp [C, S]
    have h2 : minorPerm (C.submatrix Fin.succ Fin.succ) 0 0 = 1 := by
      simp [minorPerm]
    change C 0 0 * (C.submatrix Fin.succ Fin.succ).permanent +
        ∑ a : Fin 1, ∑ b : Fin 1,
          C 0 a.succ * C 0 b.succ * minorPerm (C.submatrix Fin.succ Fin.succ) a b = 2
    rw [h1, Fin.sum_univ_one, Fin.sum_univ_one, h2]
    norm_num [C, S]
  have hSperm : S.permanent = -2 := by
    rw [permanent_succ_succ_of_isSymm hSymm]
    change S 0 0 * C.permanent +
        ∑ a : Fin 2, ∑ b : Fin 2, S 0 a.succ * S 0 b.succ * minorPerm C a b = -2
    have hm : ∀ a b : Fin 2, minorPerm C a b = C (a.succAbove 0) (b.succAbove 0) := fun a b ↦ by
      rw [minorPerm, Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_one]; rfl
    rw [hCperm]
    simp_rw [hm]
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.succAbove_zero, C, S]
    norm_num
  have hdiag : ∏ i : Fin 3, S i i = -1 := by
    simp [S]; norm_num
  exact ⟨S, hSymm, hNotPsd, by linarith⟩

end MarcusPermanent

end PaperLib.Matrix

/-! ### 2. Gaussian Product Inequality, Transfer Lemmas, and Open Conjecture -/

namespace PaperLib.ProbabilityTheory

section GaussianProductDefs

/-- The **Gaussian Product Inequality** $\mathrm{GPI}_n(p_1, \dots, p_n)$ for dimension `n` and
real exponent vector `p : Fin n → ℝ`: for every centered `n`-dimensional Gaussian law
`multivariateGaussian 0 S` with positive-semidefinite covariance matrix `S`,
`∏ i, 𝔼[|X_i|^{p_i}] ≤ 𝔼[∏ i, |X_i|^{p_i}]`, and when every coordinate variance `S i i` is nonzero,
equality holds if and only if `S` is diagonal (i.e. the coordinates are mutually independent). -/
@[expose] def GaussianProductInequality (n : ℕ) (p : Fin n → ℝ) : Prop :=
  ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef →
    (∏ i : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), |x i| ^ p i ∂(multivariateGaussian 0 S)) ≤
      (∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ p i) ∂(multivariateGaussian 0 S)) ∧
    ((∀ i : Fin n, S i i ≠ 0) →
      ((∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ p i) ∂(multivariateGaussian 0 S)) =
        (∏ i : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), |x i| ^ p i ∂(multivariateGaussian 0 S)) ↔
        ∀ i j : Fin n, i ≠ j → S i j = 0))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.GaussianProductInequality`. -/
theorem gaussianProductInequality_def (n : ℕ) (p : Fin n → ℝ) :
    GaussianProductInequality n p =
      (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef →
        (∏ i : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), |x i| ^ p i ∂(multivariateGaussian 0 S)) ≤
          (∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ p i)
            ∂(multivariateGaussian 0 S)) ∧
        ((∀ i : Fin n, S i i ≠ 0) →
          ((∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ p i)
              ∂(multivariateGaussian 0 S)) =
            (∏ i : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), |x i| ^ p i
              ∂(multivariateGaussian 0 S)) ↔
            ∀ i j : Fin n, i ≠ j → S i j = 0))) := rfl

private lemma measurable_abs_rpow_coord {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i| ^ p i) :=
  (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).measurable.pow_const _

private lemma measurable_prod_abs_rpow_coord {n : ℕ} (p : Fin n → ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, |x i| ^ p i) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ measurable_abs_rpow_coord p i

/-- The covariance matrix `Matrix.of fun i j ↦ cov[X i, X j; P]` of any jointly Gaussian family
`X : Fin n → Ω → ℝ` is positive semidefinite. -/
theorem HasGaussianLaw.posSemidef_covMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    (Matrix.of fun i j ↦ cov[X i, X j; P]).PosSemidef := by
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ toLp 2 (fun i ↦ X i ω)
  have hY : HasGaussianLaw Y P :=
    hX.map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have := hY.isGaussian_map
  have hcov : Matrix.of (fun i j ↦ cov[X i, X j; P]) = TauCeti.covMatrix (P.map Y) := by
    ext i j
    rw [Matrix.of_apply, TauCeti.covMatrix_apply,
      covariance_map (by fun_prop) (by fun_prop) hY.aemeasurable]
    rfl
  rw [hcov]
  exact TauCeti.posSemidef_covMatrix (P.map Y) IsGaussian.memLp_two_id

/-- Any centered jointly Gaussian family `X : Fin n → Ω → ℝ` on an arbitrary probability space
`(Ω, P)` pushes forward via `WithLp.toLp 2` to `multivariateGaussian 0 S`, where
`S = Matrix.of fun i j ↦ cov[X i, X j; P]`. -/
theorem HasGaussianLaw.hasLaw_toLp_multivariateGaussian_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0) :
    HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω))
      (multivariateGaussian 0 (Matrix.of fun i j ↦ cov[X i, X j; P])) P := by
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ toLp 2 (fun i ↦ X i ω)
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ cov[X i, X j; P]
  have hY : HasGaussianLaw Y P :=
    hX.map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have := hY.isGaussian_map
  have hS_psd : S.PosSemidef := HasGaussianLaw.posSemidef_covMatrix hX
  have hcov : TauCeti.covMatrix (P.map Y) = S := by
    ext i j
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hY.aemeasurable]
    rfl
  refine ⟨hY.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · change ∫ x, x ∂(P.map Y) = ∫ x, x ∂(multivariateGaussian 0 S)
    rw [integral_id_multivariateGaussian]
    ext i
    rw [eval_integral_piLp (fun j ↦ IsGaussian.integrable_dual (P.map Y) (EuclideanSpace.proj j)),
      integral_map hY.aemeasurable (by fun_prop)]
    simpa [Y] using hmean i
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map Y) IsGaussian.memLp_two_id x y, hcov,
      covarianceBilin_multivariateGaussian hS_psd x y]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Coordinates of a jointly Gaussian family `X : Fin n → Ω → ℝ` are mutually independent if and
only if all their pairwise off-diagonal covariances vanish. -/
theorem HasGaussianLaw.iIndepFun_iff_cov_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    iIndepFun X P ↔ ∀ i j : Fin n, i ≠ j → cov[X i, X j; P] = 0 := by
  refine ⟨fun hind i j hij ↦ ?_, hX.iIndepFun_of_covariance_eq_zero⟩
  exact (hind.indepFun hij).covariance_eq_zero (hX.eval i).memLp_two (hX.eval j).memLp_two

/-- Transfer of `PaperLib.ProbabilityTheory.GaussianProductInequality` to any centered jointly
Gaussian random vector on an arbitrary probability space `(Ω, P)`. -/
theorem GaussianProductInequality.ineq_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : Fin n → ℝ} (hGPI : GaussianProductInequality n p)
    {X : Fin n → Ω → ℝ} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0) :
    ∏ i : Fin n, ∫ ω, |X i ω| ^ p i ∂P ≤ ∫ ω, (∏ i : Fin n, |X i ω| ^ p i) ∂P := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ cov[X i, X j; P]
  have hLaw := HasGaussianLaw.hasLaw_toLp_multivariateGaussian_zero hX hmean
  have hS_psd : S.PosSemidef := HasGaussianLaw.posSemidef_covMatrix hX
  have hprod : ∫ ω, (∏ i : Fin n, |X i ω| ^ p i) ∂P =
      ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ p i) ∂(multivariateGaussian 0 S) := by
    simpa [Function.comp_def] using
      hLaw.integral_comp (measurable_prod_abs_rpow_coord p).aestronglyMeasurable
  have hmarg : ∀ i : Fin n, ∫ ω, |X i ω| ^ p i ∂P =
      ∫ x : EuclideanSpace ℝ (Fin n), |x i| ^ p i ∂(multivariateGaussian 0 S) := fun i ↦ by
    simpa [Function.comp_def] using
      hLaw.integral_comp (measurable_abs_rpow_coord p i).aestronglyMeasurable
  rw [hprod]
  simp_rw [hmarg]
  exact (hGPI S hS_psd).1

/-- Combined inequality and non-degenerate equality characterization of
`PaperLib.ProbabilityTheory.GaussianProductInequality` on an arbitrary probability space `(Ω, P)`.
-/
theorem GaussianProductInequality.apply_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : Fin n → ℝ} (hGPI : GaussianProductInequality n p)
    {X : Fin n → Ω → ℝ} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0) :
    (∏ i : Fin n, ∫ ω, |X i ω| ^ p i ∂P ≤ ∫ ω, (∏ i : Fin n, |X i ω| ^ p i) ∂P) ∧
    ((∀ i : Fin n, Var[X i; P] ≠ 0) →
      ((∫ ω, (∏ i : Fin n, |X i ω| ^ p i) ∂P = ∏ i : Fin n, ∫ ω, |X i ω| ^ p i ∂P) ↔
        iIndepFun X P)) := by
  refine ⟨hGPI.ineq_of_hasGaussianLaw hX hmean, fun hvar ↦ ?_⟩
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ cov[X i, X j; P]
  have hLaw := HasGaussianLaw.hasLaw_toLp_multivariateGaussian_zero hX hmean
  have hS_psd : S.PosSemidef := HasGaussianLaw.posSemidef_covMatrix hX
  have hdiag : ∀ i : Fin n, S i i ≠ 0 := fun i ↦ by
    simpa [S, covariance_self (hX.eval i).aemeasurable] using hvar i
  have hprod : ∫ ω, (∏ i : Fin n, |X i ω| ^ p i) ∂P =
      ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ p i) ∂(multivariateGaussian 0 S) := by
    simpa [Function.comp_def] using
      hLaw.integral_comp (measurable_prod_abs_rpow_coord p).aestronglyMeasurable
  have hmarg : ∀ i : Fin n, ∫ ω, |X i ω| ^ p i ∂P =
      ∫ x : EuclideanSpace ℝ (Fin n), |x i| ^ p i ∂(multivariateGaussian 0 S) := fun i ↦ by
    simpa [Function.comp_def] using
      hLaw.integral_comp (measurable_abs_rpow_coord p i).aestronglyMeasurable
  rw [hprod]
  simp_rw [hmarg]
  rw [(hGPI S hS_psd).2 hdiag]
  exact (HasGaussianLaw.iIndepFun_iff_cov_eq_zero hX).symm

/-- Complete equality characterization for `PaperLib.ProbabilityTheory.GaussianProductInequality`
with strictly positive exponents on an arbitrary probability space `(Ω, P)`: equality holds if and
only if either some coordinate has zero variance (hence vanishes almost surely) or the coordinates
are mutually independent. -/
theorem GaussianProductInequality.eq_iff_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : Fin n → ℝ} (hGPI : GaussianProductInequality n p)
    {X : Fin n → Ω → ℝ} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0) (hp : ∀ i : Fin n, 0 < p i) :
    (∫ ω, (∏ i : Fin n, |X i ω| ^ p i) ∂P = ∏ i : Fin n, ∫ ω, |X i ω| ^ p i ∂P) ↔
      (∃ i : Fin n, Var[X i; P] = 0) ∨ iIndepFun X P := by
  by_cases hdeg : ∃ i : Fin n, Var[X i; P] = 0
  · refine ⟨fun _ ↦ Or.inl hdeg, fun _ ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := hdeg
    have hsq_int : ∫ ω, X i₀ ω ^ 2 ∂P = 0 := by
      have hvar := variance_eq_integral (hX.eval i₀).aemeasurable
      simpa [hmean i₀, hi₀] using hvar.symm
    have hsq_ae : (fun ω ↦ X i₀ ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X i₀ ω))
        ((hX.eval i₀).memLp_two.integrable_sq)).mp hsq_int
    have hzero_ae : X i₀ =ᵐ[P] 0 := by
      filter_upwards [hsq_ae] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hpow_ae : (fun ω ↦ |X i₀ ω| ^ p i₀) =ᵐ[P] 0 := by
      filter_upwards [hzero_ae] with ω hω
      simp [hω, Real.zero_rpow (hp i₀).ne']
    have hprod_ae : (fun ω ↦ ∏ i : Fin n, |X i ω| ^ p i) =ᵐ[P] 0 := by
      filter_upwards [hpow_ae] with ω hω
      exact Finset.prod_eq_zero (mem_univ i₀) hω
    have hlhs : ∫ ω, (∏ i : Fin n, |X i ω| ^ p i) ∂P = 0 := by
      rw [integral_congr_ae hprod_ae]
      simp
    have hm0 : ∫ ω, |X i₀ ω| ^ p i₀ ∂P = 0 := by
      rw [integral_congr_ae hpow_ae]
      simp
    rw [hlhs, Finset.prod_eq_zero (mem_univ i₀) hm0]
  · have hvar : ∀ i : Fin n, Var[X i; P] ≠ 0 := by
      push Not at hdeg; exact hdeg
    rw [(hGPI.apply_hasGaussianLaw hX hmean).2 hvar]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hdeg⟩

/-- Non-degenerate equality characterization for
`PaperLib.ProbabilityTheory.GaussianProductInequality` on an arbitrary probability space `(Ω, P)`:
when `0 < p i` and `Var[X i; P] ≠ 0` for every coordinate `i`, equality holds if and only if the
coordinates `X` are mutually independent. -/
theorem GaussianProductInequality.eq_iff_iIndepFun_of_hasGaussianLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {p : Fin n → ℝ}
    (hGPI : GaussianProductInequality n p) {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0)
    (hp : ∀ i : Fin n, 0 < p i) (hvar : ∀ i : Fin n, Var[X i; P] ≠ 0) :
    (∫ ω, (∏ i : Fin n, |X i ω| ^ p i) ∂P = ∏ i : Fin n, ∫ ω, |X i ω| ^ p i ∂P) ↔
      iIndepFun X P := by
  rw [hGPI.eq_iff_of_hasGaussianLaw hX hmean hp]
  exact ⟨fun h ↦ h.resolve_left (by push Not; exact hvar), Or.inr⟩

/-- Specialization of `PaperLib.ProbabilityTheory.GaussianProductInequality.apply_hasGaussianLaw`
to even natural-number exponents `m : Fin n → ℕ`, rewriting `|X i ω| ^ (m i : ℝ)` as `X i ω ^ m i`.
-/
theorem GaussianProductInequality.even_pow_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i : Fin n, Even (m i))
    (hGPI : GaussianProductInequality n (fun i ↦ (m i : ℝ)))
    {X : Fin n → Ω → ℝ} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0) :
    (∏ i : Fin n, ∫ ω, X i ω ^ m i ∂P ≤ ∫ ω, (∏ i : Fin n, X i ω ^ m i) ∂P) ∧
    ((∀ i : Fin n, Var[X i; P] ≠ 0) →
      ((∫ ω, (∏ i : Fin n, X i ω ^ m i) ∂P = ∏ i : Fin n, ∫ ω, X i ω ^ m i ∂P) ↔
        iIndepFun X P)) := by
  have heq : ∀ (i : Fin n) (t : ℝ), |t| ^ (m i : ℝ) = t ^ m i := fun i t ↦ by
    rw [Real.rpow_natCast, (hm i).pow_abs]
  simpa only [heq] using hGPI.apply_hasGaussianLaw hX hmean

/-- **The Gaussian Product Conjecture** (open problem; strictly a `Prop` predicate): for every
dimension `n : ℕ` and positive even integers `2 * (k i + 1)` (`i : Fin n`), the Gaussian product
inequality
`PaperLib.ProbabilityTheory.GaussianProductInequality n (fun i ↦ ((2 * (k i + 1) : ℕ) : ℝ))`
holds.

Conjectured in its general even-exponent form by Li and Wei (*A Gaussian inequality for expected
absolute products*, J. Theor. Probab. 25 (2012), 92–99), extending the `2`-exponent permanent
theorem of Frenkel (*Pfaffians, Hafnians and products of real linear functionals*, Math. Res. Lett.
15 (2008), 351–358). Low-dimensional and special-exponent cases include all `n ≤ 2`, `n = 3` for
arbitrary positive even exponents (Lan–Hu–Sun, *J. Math. Anal. Appl.* 485 (2020);
Herry–Malicet–Poly, *A short proof of a strong form of the three dimensional Gaussian product
inequality*, Proc. Amer. Math. Soc. (2023)), and partial higher-dimensional cases, while the
general statement for all `n` and all positive even exponents remains open. -/
@[expose] def GaussianProductConjecture : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ),
    GaussianProductInequality n (fun i ↦ ((2 * (k i + 1) : ℕ) : ℝ))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.GaussianProductConjecture`. -/
theorem gaussianProductConjecture_def :
    GaussianProductConjecture =
      (∀ (n : ℕ) (k : Fin n → ℕ),
        GaussianProductInequality n (fun i ↦ ((2 * (k i + 1) : ℕ) : ℝ))) := rfl

/-- Equivalent formulation of `PaperLib.ProbabilityTheory.GaussianProductConjecture` quantifying
over arbitrary families of positive even natural numbers. -/
theorem gaussianProductConjecture_iff_even_pos :
    GaussianProductConjecture ↔
      ∀ (n : ℕ) (m : Fin n → ℕ), (∀ i : Fin n, 0 < m i) → (∀ i : Fin n, Even (m i)) →
        GaussianProductInequality n (fun i ↦ (m i : ℝ)) := by
  refine ⟨fun h n m hpos heven ↦ ?_, fun h n k ↦
    h n (fun i ↦ 2 * (k i + 1)) (fun i ↦ by omega) (fun i ↦ ⟨k i + 1, by omega⟩)⟩
  let k : Fin n → ℕ := fun i ↦ m i / 2 - 1
  have hm : (fun i : Fin n ↦ ((2 * (k i + 1) : ℕ) : ℝ)) = fun i ↦ (m i : ℝ) := by
    ext i
    congr 1
    obtain ⟨r, hr⟩ := heven i
    have hpos_i := hpos i
    dsimp only [k]
    omega
  rw [← hm]
  exact h n k

end GaussianProductDefs

/-! ### 3. Frenkel's Theorem (2008) — $\mathrm{GPI}_n(2, \dots, 2)$ -/

section FrenkelTheorem

open scoped MatrixOrder

private noncomputable def splitStdGaussianEquiv (a b : ℕ) :
    (Fin (a + b) → ℝ) ≃ᵐ (Fin a → ℝ) × (Fin b → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) ↦ ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ ℝ))

private lemma measurePreserving_splitStdGaussianEquiv (a b : ℕ) :
    MeasurePreserving (splitStdGaussianEquiv a b)
      (stdRealGaussianPi (a + b))
      ((stdRealGaussianPi a).prod (stdRealGaussianPi b)) := by
  rw [stdRealGaussianPi_def, stdRealGaussianPi_def, stdRealGaussianPi_def]
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) ↦ ℝ) finSumFinEquiv).symm
      (Measure.pi fun _ : Fin (a + b) ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin a ⊕ Fin b ↦ gaussianReal 0 1) :=
    (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (a + b) ↦ gaussianReal 0 1) finSumFinEquiv).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ ℝ))
      (Measure.pi fun _ : Fin a ⊕ Fin b ↦ gaussianReal 0 1)
      ((Measure.pi fun _ : Fin a ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin b ↦ gaussianReal 0 1)) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ gaussianReal 0 1)
  exact h2.comp h1

private lemma splitStdGaussianEquiv_apply_fst {a b : ℕ} (z : Fin (a + b) → ℝ) (k : Fin a) :
    (splitStdGaussianEquiv a b z).1 k = z (Fin.castAdd b k) := rfl

private lemma splitStdGaussianEquiv_apply_snd {a b : ℕ} (z : Fin (a + b) → ℝ) (k : Fin b) :
    (splitStdGaussianEquiv a b z).2 k = z (Fin.natAdd a k) := rfl

private noncomputable def splitTripleStdGaussianEquiv (n : ℕ) :
    (Fin (n + (n + n)) → ℝ) ≃ᵐ (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (splitStdGaussianEquiv n (n + n)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin n → ℝ)) (splitStdGaussianEquiv n n))

private lemma measurePreserving_splitTripleStdGaussianEquiv (n : ℕ) :
    MeasurePreserving (splitTripleStdGaussianEquiv n)
      (stdRealGaussianPi (n + (n + n)))
      ((stdRealGaussianPi n).prod ((stdRealGaussianPi n).prod (stdRealGaussianPi n))) :=
  ((MeasurePreserving.id (stdRealGaussianPi n)).prod
    (measurePreserving_splitStdGaussianEquiv n n)).comp
      (measurePreserving_splitStdGaussianEquiv n (n + n))

/-- Pigeonhole lemma for bipartite pairings: any pair partition of `Fin n ⊕ Fin n` that is not a
pure cross-pairing must contain a pair consisting of two `Sum.inr` elements. -/
private lemma exists_inr_pair_of_not_cross {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n ⊕ Fin n))} (hP : P.IsPairing)
    (hnot : ¬ ∀ C ∈ P.parts, ∃ i j : Fin n, C = {Sum.inl i, Sum.inr j}) :
    ∃ C ∈ P.parts, ∃ j j' : Fin n, j ≠ j' ∧ C = {Sum.inr j, Sum.inr j'} := by
  by_contra hno
  push Not at hno hnot
  obtain ⟨C₀, hC₀, hC₀_not⟩ := hnot
  have hle : ∀ C ∈ P.parts,
      #(C.filter fun z ↦ z.isRight = true) ≤ #(C.filter fun z ↦ z.isLeft = true) := by
    intro C hC
    obtain ⟨u, v, huv, hC_eq⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hP C hC)
    cases u with
    | inl i =>
      cases v with
      | inl i' => rw [hC_eq]; simp [Finset.filter_insert, Finset.filter_singleton]
      | inr j => rw [hC_eq]; simp [Finset.filter_insert, Finset.filter_singleton]
    | inr j =>
      cases v with
      | inl i => rw [hC_eq]; simp [Finset.filter_insert, Finset.filter_singleton]
      | inr j' => exact (hno C hC j j' (fun h ↦ huv (congrArg Sum.inr h)) hC_eq).elim
  have hlt : #(C₀.filter fun z ↦ z.isRight = true) < #(C₀.filter fun z ↦ z.isLeft = true) := by
    obtain ⟨u, v, huv, hC₀_eq⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hP C₀ hC₀)
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        rw [hC₀_eq]
        simp [Finset.filter_insert, Finset.filter_singleton]
      | inr j => exact (hC₀_not i j hC₀_eq).elim
    | inr j =>
      cases v with
      | inl i => exact (hC₀_not i j (hC₀_eq.trans (Finset.pair_comm _ _))).elim
      | inr j' => exact (hno C₀ hC₀ j j' (fun h ↦ huv (congrArg Sum.inr h)) hC₀_eq).elim
  have hsum_lt :
      ∑ C ∈ P.parts, #(C.filter fun z ↦ z.isRight = true) <
        ∑ C ∈ P.parts, #(C.filter fun z ↦ z.isLeft = true) :=
    Finset.sum_lt_sum hle ⟨C₀, hC₀, hlt⟩
  have hcard_filter : ∀ p : Fin n ⊕ Fin n → Bool,
      ∑ C ∈ P.parts, #(C.filter fun z ↦ p z = true) =
        #((Finset.univ : Finset (Fin n ⊕ Fin n)).filter fun z ↦ p z = true) := fun p ↦ by
    have hdisj : Set.PairwiseDisjoint (P.parts : Set (Finset (Fin n ⊕ Fin n)))
        (fun C ↦ C.filter fun z ↦ p z = true) := fun A hA B hB hne ↦
      (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep hA hB hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, _, _, hp⟩ ↦ hp, fun hp ↦ ?_⟩
    obtain ⟨C, hC, hz⟩ := P.exists_mem (Finset.mem_univ z)
    exact ⟨C, hC, hz, hp⟩
  have hL : #((Finset.univ : Finset (Fin n ⊕ Fin n)).filter fun z ↦ z.isLeft = true) = n := by
    rw [show (Finset.univ : Finset (Fin n ⊕ Fin n)).filter (fun z ↦ z.isLeft = true) =
        Finset.univ.image Sum.inl by ext z; cases z <;> simp,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hR : #((Finset.univ : Finset (Fin n ⊕ Fin n)).filter fun z ↦ z.isRight = true) = n := by
    rw [show (Finset.univ : Finset (Fin n ⊕ Fin n)).filter (fun z ↦ z.isRight = true) =
        Finset.univ.image Sum.inr by ext z; cases z <;> simp,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  rw [hcard_filter Sum.isRight, hcard_filter Sum.isLeft, hR, hL] at hsum_lt
  exact lt_irrefl n hsum_lt

private lemma map_stdRealGaussianPi_eq_multivariateGaussian_zero_fin {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) :
    (stdRealGaussianPi n).map
        (fun g : Fin n → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 g)) =
      multivariateGaussian 0 S := by
  have hcomp :
      (fun g : Fin n → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 g)) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) ∘ (toLp 2) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), stdRealGaussianPi_def,
    map_pi_eq_stdGaussian, ← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]

/-- Helper for evaluating `Fin (n + (n + n))` sums of block-structured complex linear forms. -/
private def wickCoeffTriple {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (a b c : ℂ)
    (i : Fin n) (idx : Fin (n + (n + n))) : ℂ :=
  match finSumFinEquiv.symm idx with
  | Sum.inl k => a * (R i k : ℂ)
  | Sum.inr r => match finSumFinEquiv.symm r with
    | Sum.inl k => b * (R i k : ℂ)
    | Sum.inr k => c * (R i k : ℂ)

private lemma sum_wickCoeffTriple_eval {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (a b c : ℂ)
    (i : Fin n) (z : Fin (n + (n + n)) → ℝ) :
    (∑ idx : Fin (n + (n + n)), wickCoeffTriple R a b c i idx * (z idx : ℂ)) =
      a * ((∑ k : Fin n, R i k * (splitTripleStdGaussianEquiv n z).1 k : ℝ) : ℂ) +
      b * ((∑ k : Fin n, R i k * (splitTripleStdGaussianEquiv n z).2.1 k : ℝ) : ℂ) +
      c * ((∑ k : Fin n, R i k * (splitTripleStdGaussianEquiv n z).2.2 k : ℝ) : ℂ) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, ← add_assoc]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      change wickCoeffTriple R a b c i (finSumFinEquiv (Sum.inl k)) * _ = _
      simp only [wickCoeffTriple, Equiv.symm_apply_apply]
      change a * (R i k : ℂ) * (z (Fin.castAdd (n + n) k) : ℂ) =
        a * ((R i k : ℂ) * (z (Fin.castAdd (n + n) k) : ℂ))
      ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      change wickCoeffTriple R a b c i (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl k)))) * _ =
        _
      simp only [wickCoeffTriple, Equiv.symm_apply_apply]
      change b * (R i k : ℂ) * (z (Fin.natAdd n (Fin.castAdd n k)) : ℂ) =
        b * ((R i k : ℂ) * (z (Fin.natAdd n (Fin.castAdd n k)) : ℂ))
      ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change wickCoeffTriple R a b c i (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr k)))) * _ =
      _
    simp only [wickCoeffTriple, Equiv.symm_apply_apply]
    change c * (R i k : ℂ) * (z (Fin.natAdd n (Fin.natAdd n k)) : ℂ) =
      c * ((R i k : ℂ) * (z (Fin.natAdd n (Fin.natAdd n k)) : ℂ))
    ring

private lemma sum_wickCoeffTriple_mul {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ) (i j : Fin n) :
    (∑ idx : Fin (n + (n + n)),
        wickCoeffTriple R a₁ b₁ c₁ i idx * wickCoeffTriple R a₂ b₂ c₂ j idx) =
      (a₁ * a₂ + b₁ * b₂ + c₁ * c₂) * ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : (∑ k : Fin n, wickCoeffTriple R a₁ b₁ c₁ i (Fin.castAdd (n + n) k) *
        wickCoeffTriple R a₂ b₂ c₂ j (Fin.castAdd (n + n) k)) =
      (a₁ * a₂) * ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change wickCoeffTriple R a₁ b₁ c₁ i (finSumFinEquiv (Sum.inl k)) *
        wickCoeffTriple R a₂ b₂ c₂ j (finSumFinEquiv (Sum.inl k)) = _
    simp only [wickCoeffTriple, Equiv.symm_apply_apply]; ring
  have h2 : (∑ k : Fin n, wickCoeffTriple R a₁ b₁ c₁ i (Fin.natAdd n (Fin.castAdd n k)) *
        wickCoeffTriple R a₂ b₂ c₂ j (Fin.natAdd n (Fin.castAdd n k))) =
      (b₁ * b₂) * ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change wickCoeffTriple R a₁ b₁ c₁ i (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl k)))) *
        wickCoeffTriple R a₂ b₂ c₂ j (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl k)))) = _
    simp only [wickCoeffTriple, Equiv.symm_apply_apply]; ring
  have h3 : (∑ k : Fin n, wickCoeffTriple R a₁ b₁ c₁ i (Fin.natAdd n (Fin.natAdd n k)) *
        wickCoeffTriple R a₂ b₂ c₂ j (Fin.natAdd n (Fin.natAdd n k))) =
      (c₁ * c₂) * ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change wickCoeffTriple R a₁ b₁ c₁ i (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr k)))) *
        wickCoeffTriple R a₂ b₂ c₂ j (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr k)))) = _
    simp only [wickCoeffTriple, Equiv.symm_apply_apply]; ring
  rw [h1, h2, h3]; ring

/-- Helper for evaluating `Fin (n + n)` sums of block-structured complex linear forms. -/
private def wickCoeffDouble {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (a b : ℂ)
    (i : Fin n) (idx : Fin (n + n)) : ℂ :=
  match finSumFinEquiv.symm idx with
  | Sum.inl k => a * (R i k : ℂ)
  | Sum.inr k => b * (R i k : ℂ)

private lemma sum_wickCoeffDouble_eval {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (a b : ℂ)
    (i : Fin n) (z : Fin (n + n) → ℝ) :
    (∑ idx : Fin (n + n), wickCoeffDouble R a b i idx * (z idx : ℂ)) =
      a * ((∑ k : Fin n, R i k * (splitStdGaussianEquiv n n z).1 k : ℝ) : ℂ) +
      b * ((∑ k : Fin n, R i k * (splitStdGaussianEquiv n n z).2 k : ℝ) : ℂ) := by
  rw [Fin.sum_univ_add]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change wickCoeffDouble R a b i (finSumFinEquiv (Sum.inl k)) * _ = _
    simp only [wickCoeffDouble, Equiv.symm_apply_apply]
    change a * (R i k : ℂ) * (z (Fin.castAdd n k) : ℂ) =
      a * ((R i k : ℂ) * (z (Fin.castAdd n k) : ℂ))
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change wickCoeffDouble R a b i (finSumFinEquiv (Sum.inr k)) * _ = _
    simp only [wickCoeffDouble, Equiv.symm_apply_apply]
    change b * (R i k : ℂ) * (z (Fin.natAdd n k) : ℂ) =
      b * ((R i k : ℂ) * (z (Fin.natAdd n k) : ℂ))
    ring

private lemma sum_wickCoeffDouble_mul {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (a₁ b₁ a₂ b₂ : ℂ) (i j : Fin n) :
    (∑ idx : Fin (n + n), wickCoeffDouble R a₁ b₁ i idx * wickCoeffDouble R a₂ b₂ j idx) =
      (a₁ * a₂ + b₁ * b₂) * ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ k : Fin n, wickCoeffDouble R a₁ b₁ i (Fin.castAdd n k) *
        wickCoeffDouble R a₂ b₂ j (Fin.castAdd n k)) =
      (a₁ * a₂) * ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change wickCoeffDouble R a₁ b₁ i (finSumFinEquiv (Sum.inl k)) *
        wickCoeffDouble R a₂ b₂ j (finSumFinEquiv (Sum.inl k)) = _
    simp only [wickCoeffDouble, Equiv.symm_apply_apply]; ring
  have h2 : (∑ k : Fin n, wickCoeffDouble R a₁ b₁ i (Fin.natAdd n k) *
        wickCoeffDouble R a₂ b₂ j (Fin.natAdd n k)) =
      (b₁ * b₂) * ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change wickCoeffDouble R a₁ b₁ i (finSumFinEquiv (Sum.inr k)) *
        wickCoeffDouble R a₂ b₂ j (finSumFinEquiv (Sum.inr k)) = _
    simp only [wickCoeffDouble, Equiv.symm_apply_apply]; ring
  rw [h1, h2]; ring

/-- Real Wick polynomial associated to a square matrix `R : Matrix (Fin n) (Fin n) ℝ`, obtained by
expanding `∫ h, ∏ i, (X_i(g) + i X_i(h)) ∂(stdRealGaussianPi n)`. -/
private noncomputable def wickPoly {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) : ℝ :=
  ∑ A : Finset (Fin n),
    (if Even #A then
      (-1 : ℝ) ^ (#A / 2) *
        ∫ h : Fin n → ℝ, (∏ i ∈ A, ∑ k : Fin n, R i k * h k) ∂(stdRealGaussianPi n)
      else 0) *
    ∏ i ∈ Aᶜ, ∑ k : Fin n, R i k * g k

private lemma wickPoly_ofReal_eq_integral {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) :
    (wickPoly R g : ℂ) =
      ∫ h : Fin n → ℝ,
        (∏ i : Fin n,
          (((∑ k : Fin n, R i k * g k : ℝ) : ℂ) +
            Complex.I * ((∑ k : Fin n, R i k * h k : ℝ) : ℂ)))
        ∂(stdRealGaussianPi n) := by
  let μ := stdRealGaussianPi n
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i v ↦ ∑ k : Fin n, R i k * v k
  have hF_exp : ∀ h : Fin n → ℝ,
      (∏ i : Fin n, ((X i g : ℂ) + Complex.I * (X i h : ℂ))) =
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          ((∏ i ∈ Aᶜ, (X i g : ℂ)) * Complex.I ^ #A) *
            (∏ i ∈ A, ∑ k : Fin n, (R i k : ℂ) * (h k : ℂ)) := fun h ↦ by
    have hcomm : (∏ i : Fin n, ((X i g : ℂ) + Complex.I * (X i h : ℂ))) =
        ∏ i ∈ (Finset.univ : Finset (Fin n)), (Complex.I * (X i h : ℂ) + (X i g : ℂ)) :=
      Finset.prod_congr rfl fun i _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hcompl : (Finset.univ : Finset (Fin n)) \ A = Aᶜ := rfl
    rw [hcompl, Finset.prod_mul_distrib, Finset.prod_const]
    have hlin : (∏ i ∈ A, (X i h : ℂ)) = ∏ i ∈ A, ∑ k : Fin n, (R i k : ℂ) * (h k : ℂ) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [X, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hlin]; ring
  symm
  change ∫ h : Fin n → ℝ, (∏ i : Fin n, ((X i g : ℂ) + Complex.I * (X i h : ℂ))) ∂μ = _
  simp_rw [hF_exp]
  rw [integral_finsetSum _ fun A _ ↦
    (integrable_prod_finset_linForm_stdRealGaussianPi A (fun i k ↦ (R i k : ℂ))).const_mul _]
  simp only [wickPoly, Complex.ofReal_sum, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [integral_const_mul]
  have hreal_int : (∫ h : Fin n → ℝ, (∏ i ∈ A, ∑ k : Fin n, (R i k : ℂ) * (h k : ℂ)) ∂μ) =
      ((∫ h : Fin n → ℝ, (∏ i ∈ A, X i h) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    simp [X, Complex.ofReal_prod, Complex.ofReal_sum, Complex.ofReal_mul]
  rcases Nat.even_or_odd #A with hEv | hOd
  · obtain ⟨m, hm⟩ := hEv
    have hIpow : Complex.I ^ #A = (((-1 : ℝ) ^ (#A / 2) : ℝ) : ℂ) := by
      rw [hm, show m + m = 2 * m by omega, pow_mul, Complex.I_sq, show 2 * m / 2 = m by omega]
      push_cast; rfl
    rw [hreal_int, hIpow]
    have hEv' : Even #A := ⟨m, hm⟩
    simp only [hEv', ↓reduceIte, X, μ]
    push_cast; ring
  · have hzero_c :
        ∫ h : Fin n → ℝ, (∏ i ∈ A, ∑ k : Fin n, (R i k : ℂ) * (h k : ℂ)) ∂μ = 0 := by
      rw [integral_prod_finset_linForm_stdRealGaussianPi,
        Finset.filter_eq_empty_iff.mpr fun _ _ ↦
          Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hOd),
        Finset.sum_empty]
    have hnotEv : ¬ Even #A := Nat.not_even_iff_odd.mpr hOd
    rw [hzero_c, mul_zero]
    simp [ite_eq_right hnotEv]

private lemma integrable_prod_mul_prod_linForm_real {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (A B : Finset (Fin n)) :
    Integrable (fun g : Fin n → ℝ ↦
      (∏ i ∈ A, ∑ k : Fin n, R i k * g k) * (∏ j ∈ B, ∑ k : Fin n, R j k * g k))
      (stdRealGaussianPi n) := by
  have hc : Integrable (fun g : Fin n → ℝ ↦
      ∏ u ∈ A.disjSum B, ∑ k : Fin n, (R (Sum.elim id id u) k : ℂ) * (g k : ℂ))
      (stdRealGaussianPi n) :=
    integrable_prod_finset_linForm_stdRealGaussianPi (A.disjSum B)
      (fun u k ↦ (R (Sum.elim id id u) k : ℂ))
  refine hc.re.congr (ae_of_all _ fun g ↦ ?_)
  have hcast : (∏ u ∈ A.disjSum B, ∑ k : Fin n, (R (Sum.elim id id u) k : ℂ) * (g k : ℂ)) =
      (((∏ i ∈ A, ∑ k : Fin n, R i k * g k) *
        (∏ j ∈ B, ∑ k : Fin n, R j k * g k) : ℝ) : ℂ) := by
    rw [Finset.prod_disjSum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
    congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ by
      simp [Complex.ofReal_sum, Complex.ofReal_mul]
  change (∏ u ∈ A.disjSum B, ∑ k : Fin n, (R (Sum.elim id id u) k : ℂ) * (g k : ℂ)).re = _
  rw [hcast, Complex.ofReal_re]

private lemma integral_wickCoeffTriple_eq_permanent {n : ℕ}
    {S R : Matrix (Fin n) (Fin n) ℝ}
    (hRR : ∀ i j : Fin n, ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) = (S i j : ℂ)) :
    ∫ z : Fin (n + (n + n)) → ℝ,
        (∏ i : Fin n, ∑ a : Fin (n + (n + n)),
          wickCoeffTriple R 1 Complex.I 0 i a * (z a : ℂ)) *
        (∏ j : Fin n, ∑ a : Fin (n + (n + n)),
          wickCoeffTriple R 1 0 Complex.I j a * (z a : ℂ))
      ∂(stdRealGaussianPi (n + (n + n))) = (S.permanent : ℂ) := by
  have hXX : ∀ i i' : Fin n,
      ∑ a, wickCoeffTriple R 1 Complex.I 0 i a * wickCoeffTriple R 1 Complex.I 0 i' a = 0 := by
    intro i i'; rw [sum_wickCoeffTriple_mul, hRR]
    have h0 : (1 : ℂ) * 1 + Complex.I * Complex.I + 0 * 0 = 0 := by
      rw [mul_one, mul_zero, add_zero, ← sq, Complex.I_sq]; ring
    rw [h0, zero_mul]
  have hYY : ∀ j j' : Fin n,
      ∑ a, wickCoeffTriple R 1 0 Complex.I j a * wickCoeffTriple R 1 0 Complex.I j' a = 0 := by
    intro j j'; rw [sum_wickCoeffTriple_mul, hRR]
    have h0 : (1 : ℂ) * 1 + 0 * 0 + Complex.I * Complex.I = 0 := by
      rw [mul_one, mul_zero, add_zero, ← sq, Complex.I_sq]; ring
    rw [h0, zero_mul]
  have hXY : ∀ i j : Fin n,
      ∑ a, wickCoeffTriple R 1 Complex.I 0 i a * wickCoeffTriple R 1 0 Complex.I j a =
        (S i j : ℂ) := fun i j ↦ by rw [sum_wickCoeffTriple_mul, hRR]; ring
  rw [integral_mul_prod_linForm_eq_permanent _ _ hXX hYY
    (S.map Complex.ofReal) (fun i j ↦ (hXY i j).symm) Finset.univ Finset.univ (Equiv.refl _)]
  let eU : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val, fun i ↦ ⟨i, mem_univ i⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  rw [Matrix.permanent, Matrix.permanent, Complex.ofReal_sum,
    ← (Equiv.permCongr eU).sum_comp
      (fun σ : Equiv.Perm (Fin n) ↦ ((∏ i : Fin n, S (σ i) i : ℝ) : ℂ))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Complex.ofReal_prod]
  exact Fintype.prod_equiv eU _ _ fun i ↦ by simp [eU, Equiv.permCongr_apply]

private lemma integral_wickPoly_sq_eq_permanent {n : ℕ}
    {S R : Matrix (Fin n) (Fin n) ℝ}
    (hRR : ∀ i j : Fin n, ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) = (S i j : ℂ)) :
    ∫ g : Fin n → ℝ, wickPoly R g ^ 2 ∂(stdRealGaussianPi n) = S.permanent := by
  let μ := stdRealGaussianPi n
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun g h ↦
    ∏ i : Fin n, (((∑ k : Fin n, R i k * g k : ℝ) : ℂ) +
      Complex.I * ((∑ k : Fin n, R i k * h k : ℝ) : ℂ))
  let cX := wickCoeffTriple R 1 Complex.I 0
  let cY := wickCoeffTriple R 1 0 Complex.I
  have hcX (z : Fin (n + (n + n)) → ℝ) (i : Fin n) :
      (∑ a, cX i a * (z a : ℂ)) =
        ((∑ k, R i k * (splitTripleStdGaussianEquiv n z).1 k : ℝ) : ℂ) +
        Complex.I * ((∑ k, R i k * (splitTripleStdGaussianEquiv n z).2.1 k : ℝ) : ℂ) := by
    simpa [cX] using sum_wickCoeffTriple_eval R 1 Complex.I 0 i z
  have hcY (z : Fin (n + (n + n)) → ℝ) (j : Fin n) :
      (∑ a, cY j a * (z a : ℂ)) =
        ((∑ k, R j k * (splitTripleStdGaussianEquiv n z).1 k : ℝ) : ℂ) +
        Complex.I * ((∑ k, R j k * (splitTripleStdGaussianEquiv n z).2.2 k : ℝ) : ℂ) := by
    simpa [cY] using sum_wickCoeffTriple_eval R 1 0 Complex.I j z
  have hmp := measurePreserving_splitTripleStdGaussianEquiv n
  have hjoint_int : Integrable
      (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ F p.1 p.2.1 * F p.1 p.2.2)
      (μ.prod (μ.prod μ)) := by
    rw [← hmp.integrable_comp_emb (splitTripleStdGaussianEquiv n).measurableEmbedding]
    refine (integrable_prod_finset_linForm_stdRealGaussianPi
      (Finset.univ : Finset (Fin n ⊕ Fin n)) (Sum.elim cX cY)).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_def, F]
    rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ hcX z i
    · exact Finset.prod_congr rfl fun j _ ↦ hcY z j
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ∫ g : Fin n → ℝ, ((wickPoly R g ^ 2 : ℝ) : ℂ) ∂μ
      = ∫ g : Fin n → ℝ, (∫ h, F g h ∂μ) * (∫ h, F g h ∂μ) ∂μ :=
        integral_congr_ae (ae_of_all _ fun g ↦ by
          dsimp only; rw [sq, Complex.ofReal_mul, wickPoly_ofReal_eq_integral])
    _ = ∫ g : Fin n → ℝ, (∫ q : (Fin n → ℝ) × (Fin n → ℝ), F g q.1 * F g q.2 ∂(μ.prod μ)) ∂μ :=
        integral_congr_ae (ae_of_all _ fun g ↦ (integral_prod_mul (F g) (F g)).symm)
    _ = ∫ p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)),
          F p.1 p.2.1 * F p.1 p.2.2 ∂(μ.prod (μ.prod μ)) := (integral_prod _ hjoint_int).symm
    _ = ∫ z : Fin (n + (n + n)) → ℝ,
          F (splitTripleStdGaussianEquiv n z).1 (splitTripleStdGaussianEquiv n z).2.1 *
          F (splitTripleStdGaussianEquiv n z).1 (splitTripleStdGaussianEquiv n z).2.2
          ∂(stdRealGaussianPi (n + (n + n))) :=
        (hmp.integral_comp (splitTripleStdGaussianEquiv n).measurableEmbedding _).symm
    _ = ∫ z : Fin (n + (n + n)) → ℝ,
          (∏ i : Fin n, ∑ a, cX i a * (z a : ℂ)) * (∏ j : Fin n, ∑ a, cY j a * (z a : ℂ))
          ∂(stdRealGaussianPi (n + (n + n))) :=
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only [F]; congr 1
          · exact Finset.prod_congr rfl fun i _ ↦ (hcX z i).symm
          · exact Finset.prod_congr rfl fun j _ ↦ (hcY z j).symm)
    _ = (S.permanent : ℂ) := integral_wickCoeffTriple_eq_permanent hRR

private lemma integral_prod_mul_wickPoly_eq_permanent {n : ℕ}
    {S R : Matrix (Fin n) (Fin n) ℝ}
    (hRR : ∀ i j : Fin n, ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) = (S i j : ℂ)) :
    ∫ g : Fin n → ℝ, (∏ i : Fin n, ∑ k : Fin n, R i k * g k) * wickPoly R g
        ∂(stdRealGaussianPi n) = S.permanent := by
  let μ := stdRealGaussianPi n
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun g h ↦
    ∏ i : Fin n, (((∑ k : Fin n, R i k * g k : ℝ) : ℂ) +
      Complex.I * ((∑ k : Fin n, R i k * h k : ℝ) : ℂ))
  let cX := wickCoeffTriple R 1 Complex.I 0
  let cY := wickCoeffTriple R 1 0 Complex.I
  let cU := wickCoeffDouble R 1 0
  let cV := wickCoeffDouble R 1 Complex.I
  have hcU (z : Fin (n + n) → ℝ) (i : Fin n) :
      (∑ a, cU i a * (z a : ℂ)) =
        ((∑ k, R i k * (splitStdGaussianEquiv n n z).1 k : ℝ) : ℂ) := by
    simpa [cU] using sum_wickCoeffDouble_eval R 1 0 i z
  have hcV (z : Fin (n + n) → ℝ) (j : Fin n) :
      (∑ a, cV j a * (z a : ℂ)) =
        ((∑ k, R j k * (splitStdGaussianEquiv n n z).1 k : ℝ) : ℂ) +
        Complex.I * ((∑ k, R j k * (splitStdGaussianEquiv n n z).2 k : ℝ) : ℂ) := by
    simpa [cV] using sum_wickCoeffDouble_eval R 1 Complex.I j z
  have hVV : ∀ j j' : Fin n, ∑ a, cV j a * cV j' a = 0 := fun j j' ↦ by
    rw [sum_wickCoeffDouble_mul, hRR]
    have h0 : (1 : ℂ) * 1 + Complex.I * Complex.I = 0 := by
      rw [mul_one, ← sq, Complex.I_sq]; ring
    rw [h0, zero_mul]
  have hYY : ∀ j j' : Fin n, ∑ a, cY j a * cY j' a = 0 := fun j j' ↦ by
    rw [sum_wickCoeffTriple_mul, hRR]
    have h0 : (1 : ℂ) * 1 + 0 * 0 + Complex.I * Complex.I = 0 := by
      rw [mul_one, mul_zero, add_zero, ← sq, Complex.I_sq]; ring
    rw [h0, zero_mul]
  have hUV_XY : ∀ i j : Fin n, ∑ a, cU i a * cV j a = ∑ a, cX i a * cY j a := fun i j ↦ by
    rw [sum_wickCoeffDouble_mul, sum_wickCoeffTriple_mul]; ring
  have hdouble_eq_triple :
      (∫ z : Fin (n + n) → ℝ,
          (∏ u ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), ∑ a, Sum.elim cU cV u a * (z a : ℂ))
          ∂(stdRealGaussianPi (n + n))) =
      ∫ z : Fin (n + (n + n)) → ℝ,
          (∏ u ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), ∑ a, Sum.elim cX cY u a * (z a : ℂ))
          ∂(stdRealGaussianPi (n + (n + n))) := by
    rw [integral_prod_finset_linForm_stdRealGaussianPi,
      integral_prod_finset_linForm_stdRealGaussianPi]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    by_cases hcross : ∀ C ∈ P.parts, ∃ i j : Fin n, C = {Sum.inl i, Sum.inr j}
    · refine Finset.prod_congr rfl fun C hC ↦ ?_
      obtain ⟨i, j, rfl⟩ := hcross C hC
      rw [pairBlockWeight_pairCov_eq_blockPairCov, pairBlockWeight_pairCov_eq_blockPairCov,
        blockPairCov_pair _ Sum.inl_ne_inr, blockPairCov_pair _ Sum.inl_ne_inr,
        pairCov_apply, pairCov_apply]
      simpa [Sum.elim_inl, Sum.elim_inr] using hUV_XY i j
    · obtain ⟨C, hC, j, j', hjj', rfl⟩ :=
        exists_inr_pair_of_not_cross (Finset.mem_filter.mp hP).2 hcross
      have hne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr j' := fun h ↦ hjj' (Sum.inr.inj h)
      have hl : ∏ B ∈ P.parts, pairBlockWeight (pairCov (Sum.elim cU cV)) B = 0 :=
        Finset.prod_eq_zero hC (by
          rw [pairBlockWeight_pairCov_eq_blockPairCov, blockPairCov_pair _ hne, pairCov_apply]
          simpa using hVV j j')
      have hr : ∏ B ∈ P.parts, pairBlockWeight (pairCov (Sum.elim cX cY)) B = 0 :=
        Finset.prod_eq_zero hC (by
          rw [pairBlockWeight_pairCov_eq_blockPairCov, blockPairCov_pair _ hne, pairCov_apply]
          simpa using hYY j j')
      rw [hl, hr]
  have hmp := measurePreserving_splitStdGaussianEquiv n n
  have hjoint_int : Integrable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (∏ i : Fin n, ((∑ k : Fin n, R i k * p.1 k : ℝ) : ℂ)) * F p.1 p.2) (μ.prod μ) := by
    rw [← hmp.integrable_comp_emb (splitStdGaussianEquiv n n).measurableEmbedding]
    refine (integrable_prod_finset_linForm_stdRealGaussianPi
      (Finset.univ : Finset (Fin n ⊕ Fin n)) (Sum.elim cU cV)).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_def, F]
    rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ hcU z i
    · exact Finset.prod_congr rfl fun j _ ↦ hcV z j
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ∫ g : Fin n → ℝ, (((∏ i, ∑ k, R i k * g k) * wickPoly R g : ℝ) : ℂ) ∂μ
      = ∫ g : Fin n → ℝ, (∏ i, ((∑ k, R i k * g k : ℝ) : ℂ)) * (∫ h, F g h ∂μ) ∂μ :=
        integral_congr_ae (ae_of_all _ fun g ↦ by
          dsimp only; rw [Complex.ofReal_mul, Complex.ofReal_prod, wickPoly_ofReal_eq_integral])
    _ = ∫ g : Fin n → ℝ, (∫ h, (∏ i, ((∑ k, R i k * g k : ℝ) : ℂ)) * F g h ∂μ) ∂μ :=
        integral_congr_ae (ae_of_all _ fun g ↦ (integral_const_mul _ _).symm)
    _ = ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
          (∏ i, ((∑ k, R i k * p.1 k : ℝ) : ℂ)) * F p.1 p.2 ∂(μ.prod μ) :=
        (integral_prod _ hjoint_int).symm
    _ = ∫ z : Fin (n + n) → ℝ,
          (∏ i, ((∑ k, R i k * (splitStdGaussianEquiv n n z).1 k : ℝ) : ℂ)) *
            F (splitStdGaussianEquiv n n z).1 (splitStdGaussianEquiv n n z).2
          ∂(stdRealGaussianPi (n + n)) :=
        (hmp.integral_comp (splitStdGaussianEquiv n n).measurableEmbedding _).symm
    _ = ∫ z : Fin (n + n) → ℝ,
          (∏ u ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), ∑ a, Sum.elim cU cV u a * (z a : ℂ))
          ∂(stdRealGaussianPi (n + n)) :=
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only [F]; rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
          congr 1
          · exact Finset.prod_congr rfl fun i _ ↦ (hcU z i).symm
          · exact Finset.prod_congr rfl fun j _ ↦ (hcV z j).symm)
    _ = ∫ z : Fin (n + (n + n)) → ℝ,
          (∏ u ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), ∑ a, Sum.elim cX cY u a * (z a : ℂ))
          ∂(stdRealGaussianPi (n + (n + n))) := hdouble_eq_triple
    _ = ∫ z : Fin (n + (n + n)) → ℝ,
          (∏ i : Fin n, ∑ a, cX i a * (z a : ℂ)) * (∏ j : Fin n, ∑ a, cY j a * (z a : ℂ))
          ∂(stdRealGaussianPi (n + (n + n))) :=
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [Fintype.prod_sum_type]; simp [Sum.elim_inl, Sum.elim_inr])
    _ = (S.permanent : ℂ) := integral_wickCoeffTriple_eq_permanent hRR

/-- **Frenkel's Permanent Lower Bound (2008)**: for every real positive-semidefinite matrix
`S : Matrix (Fin n) (Fin n) ℝ`, the permanent of `S` is bounded above by the expectation of the
product of squared coordinates under `multivariateGaussian 0 S`:
`S.permanent ≤ ∫ x, (∏ i, x i ^ 2) ∂(multivariateGaussian 0 S)`. -/
theorem permanent_le_integral_prod_sq_multivariateGaussian_zero {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    S.permanent ≤
      ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, x i ^ 2) ∂(multivariateGaussian 0 S) := by
  let μ : Measure (Fin n → ℝ) := stdRealGaussianPi n
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hRR : ∀ i j : Fin n, ∑ k : Fin n, (R i k : ℂ) * (R j k : ℂ) = (S i j : ℂ) := fun i j ↦ by
    exact_mod_cast (calc ∑ k : Fin n, R i k * R j k
      _ = ∑ k : Fin n, R i k * R k j := Finset.sum_congr rfl fun k _ ↦ by rw [hR_symm.apply k j]
      _ = (R * R) i j := (Matrix.mul_apply (M := R) (N := R) (i := i) (k := j)).symm
      _ = S i j := by rw [hR_sq])
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i g ↦ ∑ k : Fin n, R i k * g k
  have hXsq_int : Integrable (fun g : Fin n → ℝ ↦ (∏ i : Fin n, X i g) ^ 2) μ := by
    simpa [sq, X] using integrable_prod_mul_prod_linForm_real R Finset.univ Finset.univ
  have hXW_int : Integrable (fun g : Fin n → ℝ ↦ (∏ i : Fin n, X i g) * wickPoly R g) μ := by
    have hrew : (fun g : Fin n → ℝ ↦ (∏ i : Fin n, X i g) * wickPoly R g) =
        fun g ↦ ∑ A : Finset (Fin n),
          (if Even #A then (-1 : ℝ) ^ (#A / 2) * ∫ h, (∏ i ∈ A, X i h) ∂μ else 0) *
            ((∏ i : Fin n, X i g) * (∏ j ∈ Aᶜ, X j g)) := by
      ext g; simp only [wickPoly, X, μ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun A _ ↦
      (integrable_prod_mul_prod_linForm_real R Finset.univ Aᶜ).const_mul _
  have hWsq_int : Integrable (fun g : Fin n → ℝ ↦ wickPoly R g ^ 2) μ := by
    have hrew : (fun g : Fin n → ℝ ↦ wickPoly R g ^ 2) =
        fun g ↦ ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          ((if Even #A then (-1 : ℝ) ^ (#A / 2) * ∫ h, (∏ i ∈ A, X i h) ∂μ else 0) *
            (if Even #B then (-1 : ℝ) ^ (#B / 2) * ∫ h, (∏ i ∈ B, X i h) ∂μ else 0)) *
            ((∏ i ∈ Aᶜ, X i g) * (∏ j ∈ Bᶜ, X j g)) := by
      ext g; rw [sq, wickPoly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by dsimp only [X, μ]; ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun A _ ↦
      integrable_finsetSum Finset.univ fun B _ ↦
        (integrable_prod_mul_prod_linForm_real R Aᶜ Bᶜ).const_mul _
  have hdiff_nn : 0 ≤ ∫ g : Fin n → ℝ, ((∏ i : Fin n, X i g) - wickPoly R g) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp_diff :
      ∫ g : Fin n → ℝ, ((∏ i : Fin n, X i g) - wickPoly R g) ^ 2 ∂μ =
        (∫ g : Fin n → ℝ, (∏ i : Fin n, X i g) ^ 2 ∂μ) -
        2 * (∫ g : Fin n → ℝ, (∏ i : Fin n, X i g) * wickPoly R g ∂μ) +
        (∫ g : Fin n → ℝ, wickPoly R g ^ 2 ∂μ) := by
    have hpt : (fun g : Fin n → ℝ ↦ ((∏ i : Fin n, X i g) - wickPoly R g) ^ 2) =
        fun g ↦ ((∏ i : Fin n, X i g) ^ 2 - 2 * ((∏ i : Fin n, X i g) * wickPoly R g)) +
          wickPoly R g ^ 2 := by ext g; ring
    rw [hpt,
      integral_add (f := fun g ↦ (∏ i : Fin n, X i g) ^ 2 -
          2 * ((∏ i : Fin n, X i g) * wickPoly R g))
        (g := fun g ↦ wickPoly R g ^ 2) (hXsq_int.sub (hXW_int.const_mul 2)) hWsq_int,
      integral_sub hXsq_int (hXW_int.const_mul 2), integral_const_mul]
  have hpush : ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, x i ^ 2)
        ∂(multivariateGaussian 0 S) =
      ∫ g : Fin n → ℝ, (∏ i : Fin n, X i g) ^ 2 ∂μ := by
    let T : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun g ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (toLp 2 g)
    have hT_cont : Continuous T :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous.comp (PiLp.continuous_toLp 2 _)
    rw [← map_stdRealGaussianPi_eq_multivariateGaussian_zero_fin S,
      integral_map hT_cont.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only [T]
    rw [Finset.prod_pow]
    exact congrArg (· ^ 2) <|
      Finset.prod_congr rfl fun i _ ↦ Matrix.toEuclideanCLM_apply_apply R (toLp 2 g) i
  rw [hpush]
  rw [hexp_diff, integral_prod_mul_wickPoly_eq_permanent hRR,
    integral_wickPoly_sq_eq_permanent hRR] at hdiff_nn
  linarith

/-- **Frenkel's Theorem (2008)**: the Gaussian product inequality $\mathrm{GPI}_n(2, \dots, 2)$
holds in every dimension `n : ℕ`, with non-degenerate equality if and only if the covariance
matrix is diagonal. -/
theorem gaussianProductInequality_two (n : ℕ) :
    GaussianProductInequality n (fun _ ↦ 2) := by
  intro S hS
  have hmarg : ∀ i : Fin n,
      ∫ x : EuclideanSpace ℝ (Fin n), |x i| ^ (2 : ℝ) ∂(multivariateGaussian 0 S) = S i i := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
    have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i| ^ (2 : ℝ)) =
        fun x ↦ (x i) ^ 2 := by
      ext x; simp [sq_abs]
    rw [hpt, ← integral_map hmp.measurable.aemeasurable
      (f := fun t : ℝ ↦ t ^ 2) (by fun_prop), hmp.map_eq,
      TauCeti.Probability.integral_sq_gaussianReal, PiLp.zero_apply, zero_pow two_ne_zero,
      add_zero, Real.coe_toNNReal _ hS.diag_nonneg]
  have hprod_eq :
      ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ (2 : ℝ)) ∂(multivariateGaussian 0 S) =
        ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, x i ^ 2) ∂(multivariateGaussian 0 S) :=
    integral_congr_ae (ae_of_all _ fun x ↦
      Finset.prod_congr rfl fun i _ ↦ by rw [Real.rpow_two, sq_abs])
  have hineq : ∏ i : Fin n, S i i ≤
      ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, x i ^ 2) ∂(multivariateGaussian 0 S) :=
    (PaperLib.Matrix.PosSemidef.prod_diag_le_permanent hS).trans
      (permanent_le_integral_prod_sq_multivariateGaussian_zero hS)
  refine ⟨by rw [hprod_eq]; simpa only [hmarg] using hineq, fun hdiag ↦ ?_⟩
  rw [hprod_eq]
  simp_rw [hmarg]
  refine ⟨fun heq ↦ ?_, fun hzero ↦ ?_⟩
  · have hperm_eq : S.permanent = ∏ i : Fin n, S i i :=
      le_antisymm (heq ▸ permanent_le_integral_prod_sq_multivariateGaussian_zero hS)
        (PaperLib.Matrix.PosSemidef.prod_diag_le_permanent hS)
    exact (PaperLib.Matrix.PosSemidef.permanent_eq_prod_diag_iff hS hdiag).mp hperm_eq
  · have hgauss : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin n ↦ x i)
        (multivariateGaussian 0 S) :=
      (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 S)).map_equiv
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
    have hind : iIndepFun (fun i (x : EuclideanSpace ℝ (Fin n)) ↦ x i)
        (multivariateGaussian 0 S) :=
      hgauss.iIndepFun_of_covariance_eq_zero fun i j hij ↦ by
        rw [covariance_eval_multivariateGaussian hS, hzero i j hij]
    rw [hind.integral_fun_prod_comp (f := fun _ (t : ℝ) ↦ t ^ 2) (fun _ ↦ by fun_prop)
      (fun _ ↦ by fun_prop)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa [Real.rpow_two, sq_abs] using hmarg i

/-- **Frenkel's Theorem on Arbitrary Probability Spaces**: for any centered jointly Gaussian family
`X : Fin n → Ω → ℝ` on an arbitrary probability space `(Ω, P)`,
`∏ i, 𝔼[X_i^2] ≤ 𝔼[∏ i, X_i^2]`. -/
theorem HasGaussianLaw.prod_integral_sq_le_integral_prod_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0) :
    ∏ i : Fin n, ∫ ω, X i ω ^ 2 ∂P ≤ ∫ ω, (∏ i : Fin n, X i ω ^ 2) ∂P :=
  ((gaussianProductInequality_two n).even_pow_of_hasGaussianLaw
    (m := fun _ ↦ 2) (fun _ ↦ even_two) hX hmean).1

end FrenkelTheorem

/-! ### 4. Sharpness Witness for the Non-Degeneracy Hypothesis -/

section SharpnessWitnesses

/-- Sharpness witness for the nonzero-variance hypothesis in the GPI equality characterization:
there exists a positive-semidefinite non-diagonal `3 × 3` covariance matrix `S` (with `S 0 0 = 0`
and `S 1 2 = 1 ≠ 0`) for which equality holds in $\mathrm{GPI}_3(2, 2, 2)$ because the first
coordinate vanishes almost surely. -/
theorem exists_posSemidef_fin3_eq_not_diag :
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ,
      S.PosSemidef ∧
      (∫ x : EuclideanSpace ℝ (Fin 3), (∏ i : Fin 3, |x i| ^ (2 : ℝ))
          ∂(multivariateGaussian 0 S) =
        ∏ i : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), |x i| ^ (2 : ℝ)
          ∂(multivariateGaussian 0 S)) ∧
      ∃ i j : Fin 3, i ≠ j ∧ S i j ≠ 0 := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∨ j = 0 then (0 : ℝ) else 1
  have hS : S.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j; simp [Matrix.conjTranspose_apply, S, or_comm]
    · have hquad : star x ⬝ᵥ (S *ᵥ x) = (x 1 + x 2) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three, Fin.isValue, S,
          Matrix.of_apply]
        norm_num
        ring
      rw [hquad]
      exact sq_nonneg _
  have hgauss : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦ x i)
      (multivariateGaussian 0 S) :=
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 S)).map_equiv
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
  have hmean : ∀ i : Fin 3,
      ∫ x : EuclideanSpace ℝ (Fin 3), x i ∂(multivariateGaussian 0 S) = 0 := fun i ↦ by
    simp
  have hvar0 : Var[fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0; multivariateGaussian 0 S] = 0 := by
    rw [variance_eval_multivariateGaussian hS 0]
    simp [S]
  have heq :
      ∫ x : EuclideanSpace ℝ (Fin 3), (∏ i : Fin 3, |x i| ^ (2 : ℝ))
          ∂(multivariateGaussian 0 S) =
        ∏ i : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), |x i| ^ (2 : ℝ)
          ∂(multivariateGaussian 0 S) :=
    ((gaussianProductInequality_two 3).eq_iff_of_hasGaussianLaw hgauss hmean
      (fun _ ↦ two_pos)).mpr (Or.inl ⟨0, hvar0⟩)
  refine ⟨S, hS, heq, 1, 2, by decide, by simp [S]⟩

end SharpnessWitnesses

end PaperLib.ProbabilityTheory
