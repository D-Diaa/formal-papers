module

public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Moments.Covariance

/-!
# Gaussian Polynomial Calculus: Integration by Parts and Covariance Differentiation

This module develops polynomial Gaussian calculus for centered multivariate Gaussian laws
`multivariateGaussian 0 S` and centered jointly Gaussian random vectors, building on the
combinatorial Isserlis–Wick expansion in `PaperLib.Probability.Moments.Isserlis`:

1. **Symmetric off-diagonal elementary matrices** (`PaperLib.Matrix.symmOffDiag`), representing the
   unit symmetric perturbation `E_{ij} + E_{ji}` of an off-diagonal covariance entry.
2. **Combinatorial Wick / Isserlis polynomials** (`PaperLib.ProbabilityTheory.gaussMonomialPoly`
   and `PaperLib.ProbabilityTheory.gaussMvPoly`), smooth on `Matrix ι ι ℝ` (with the elementwise
   norm) and agreeing with multivariate Gaussian expectations whenever `S.PosSemidef`.
3. **Multivariate Gaussian integration by parts (Stein identity)** for monomials, multivariate
   polynomials under `multivariateGaussian 0 S`, and centered jointly Gaussian random vectors.
4. **Off-diagonal covariance differentiation (Price's identity)** differentiating
   `t ↦ gaussMonomialPoly m (S + t • PaperLib.Matrix.symmOffDiag i j)` and
   `t ↦ gaussMvPoly h (S + t • PaperLib.Matrix.symmOffDiag i j)` for `i ≠ j`, together with the
   corresponding expectation identities for `multivariateGaussian 0 S`.
5. **Non-vacuity and sharpness witnesses**: concrete bivariate evaluation of
   `gaussMonomialPoly ![2, 2]` on `Matrix.of fun a b : Fin 2 ↦ if a = b then 1 else t`
   (`1 + 2 * t ^ 2`, derivative `4 * t`), and a diagonal sharpness witness (`i = j = 0`,
   `m = ![2]`) showing that `i ≠ j` is essential for the unit coefficient (versus `1 / 2` on the
   diagonal).

## Main declarations

- **Symmetric off-diagonal elementary matrix (`PaperLib.Matrix`)**:
  `PaperLib.Matrix.symmOffDiag`, `PaperLib.Matrix.symmOffDiag_def`,
  `PaperLib.Matrix.symmOffDiag_apply`, `PaperLib.Matrix.symmOffDiag_comm`,
  `PaperLib.Matrix.isSymm_symmOffDiag`.
- **Wick / Isserlis polynomials (`PaperLib.ProbabilityTheory`)**:
  `PaperLib.ProbabilityTheory.gaussMonomialPoly`,
  `PaperLib.ProbabilityTheory.gaussMonomialPoly_def`,
  `PaperLib.ProbabilityTheory.gaussMonomialPoly_zero_exp`,
  `PaperLib.ProbabilityTheory.gaussMonomialPoly_of_odd`,
  `PaperLib.ProbabilityTheory.ContDiff.gaussMonomialPoly`,
  `PaperLib.ProbabilityTheory.contDiff_gaussMonomialPoly`,
  `PaperLib.ProbabilityTheory.integral_prod_pow_multivariateGaussian_zero_eq_gaussMonomialPoly`,
  `PaperLib.ProbabilityTheory.gaussMvPoly`,
  `PaperLib.ProbabilityTheory.gaussMvPoly_def`,
  `PaperLib.ProbabilityTheory.gaussMvPoly_zero`,
  `PaperLib.ProbabilityTheory.gaussMvPoly_C`,
  `PaperLib.ProbabilityTheory.gaussMvPoly_monomial`,
  `PaperLib.ProbabilityTheory.gaussMvPoly_add`,
  `PaperLib.ProbabilityTheory.gaussMvPoly_smul`,
  `PaperLib.ProbabilityTheory.ContDiff.gaussMvPoly`,
  `PaperLib.ProbabilityTheory.contDiff_gaussMvPoly`,
  `PaperLib.ProbabilityTheory.integrable_eval_mvPolynomial_multivariateGaussian_zero`,
  `PaperLib.ProbabilityTheory.integral_eval_mvPolynomial_multivariateGaussian_zero`.
- **Gaussian integration by parts (Stein identity)**:
  `PaperLib.ProbabilityTheory.gaussMonomialPoly_ibp`,
  `PaperLib.ProbabilityTheory.gaussMvPoly_X_mul`,
  `PaperLib.ProbabilityTheory.integral_mul_prod_pow_multivariateGaussian_zero`,
  `PaperLib.ProbabilityTheory.integral_mul_eval_mvPolynomial_multivariateGaussian_zero`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.integral_mul_eval_mvPolynomial`.
- **Off-diagonal covariance differentiation (Price's identity)**:
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussMonomialPoly_symmOffDiag_zero`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussMonomialPoly_symmOffDiag`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussMvPoly_symmOffDiag`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussMvPoly_symmOffDiag_zero`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussMvPoly_symmOffDiag_zero_eq_integral`,
  `PaperLib.ProbabilityTheory.hasDerivAt_integral_eval_mvPolynomial_symmOffDiag`.
- **Non-vacuity & sharpness witnesses**:
  `PaperLib.ProbabilityTheory.gaussMonomialPoly_two_two_fin_two`,
  `PaperLib.ProbabilityTheory.deriv_gaussMonomialPoly_two_two_fin_two`,
  `PaperLib.ProbabilityTheory.deriv_gaussMonomialPoly_single_diag_fin_one`,
  `PaperLib.ProbabilityTheory.gaussMvPoly_pderiv_pderiv_X_sq_fin_one`,
  `PaperLib.ProbabilityTheory.deriv_gaussMonomialPoly_single_diag_ne_gaussMvPoly_pderiv_pderiv`.
-/

public section

open Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators Nat Real Topology

/-! ### 1. Symmetric Off-Diagonal Elementary Matrix -/

namespace PaperLib.Matrix

/-- Symmetric elementary perturbation matrix `E_{ij} + E_{ji}` with entries
`(if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)`. For `i ≠ j`, its `(i, j)`
and `(j, i)` entries equal `1` and all other entries vanish. -/
@[expose] def symmOffDiag {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)

/-- Definitional expansion of `PaperLib.Matrix.symmOffDiag`. -/
theorem symmOffDiag_def {ι : Type*} [DecidableEq ι] (i j : ι) :
    symmOffDiag i j =
      Matrix.of fun a b ↦ (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.symmOffDiag`. -/
@[simp, grind =]
theorem symmOffDiag_apply {ι : Type*} [DecidableEq ι] (i j a b : ι) :
    symmOffDiag i j a b =
      (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0) :=
  rfl

/-- `PaperLib.Matrix.symmOffDiag` is symmetric in its index arguments `i` and `j`. -/
theorem symmOffDiag_comm {ι : Type*} [DecidableEq ι] (i j : ι) :
    symmOffDiag i j = symmOffDiag j i := by
  ext a b; simp [symmOffDiag_apply, add_comm]

/-- `PaperLib.Matrix.symmOffDiag i j` is a symmetric matrix. -/
theorem isSymm_symmOffDiag {ι : Type*} [DecidableEq ι] (i j : ι) :
    (symmOffDiag i j).IsSymm :=
  Matrix.IsSymm.ext fun a b ↦ by simp [symmOffDiag_apply, add_comm, and_comm]

end PaperLib.Matrix

/-! ### 2. Wick / Isserlis Monomial and Multivariate Polynomials -/

namespace PaperLib.ProbabilityTheory

open scoped Matrix.Norms.Elementwise in
private lemma contDiff_matrix_entry {ι : Type*} [Fintype ι] (i j : ι) :
    ContDiff ℝ ⊤ (fun S : Matrix ι ι ℝ ↦ S i j) := by
  let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun S ↦ S i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun S ↦ by rw [one_mul]; exact (norm_le_pi_norm (S i) j).trans (norm_le_pi_norm S i)
  exact L.contDiff

section MonomialAndMvPoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Combinatorial Wick / Isserlis monomial polynomial associated with exponent multi-index
`m : ι → ℕ` and matrix `S : Matrix ι ι ℝ`, defined as the sum over all pair partitions of
`Σ k : ι, Fin (m k)` of the product of pair block weights `S u.1 v.1`. When `S.PosSemidef`, this
equals `∫ x, (∏ k, x k ^ m k) ∂(multivariateGaussian 0 S)`. -/
@[expose] noncomputable def gaussMonomialPoly (m : ι → ℕ) (S : Matrix ι ι ℝ) : ℝ :=
  ∑ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Σ k : ι, Fin (m k))) ↦ P.IsPairing),
    ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ S u.1 v.1) B

/-- Definitional expansion of `PaperLib.ProbabilityTheory.gaussMonomialPoly`. -/
theorem gaussMonomialPoly_def (m : ι → ℕ) (S : Matrix ι ι ℝ) :
    gaussMonomialPoly m S =
      ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Σ k : ι, Fin (m k))) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ S u.1 v.1) B :=
  rfl

/-- For the zero exponent multi-index, `gaussMonomialPoly 0 S = 1`. -/
@[simp]
theorem gaussMonomialPoly_zero_exp (S : Matrix ι ι ℝ) :
    gaussMonomialPoly (0 : ι → ℕ) S = 1 := by
  rw [gaussMonomialPoly_def]
  have huniv : (Finset.univ : Finset (Σ k : ι, Fin ((0 : ι → ℕ) k))) = ∅ := by
    ext u; exact Fin.elim0 u.2
  have hbot : (⊥ : Finpartition (Finset.univ : Finset (Σ k : ι, Fin ((0 : ι → ℕ) k)))).parts = ∅ :=
    Finpartition.parts_eq_empty_iff.mpr huniv
  have huniq :
      (Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Σ k : ι, Fin ((0 : ι → ℕ) k))) ↦
          P.IsPairing)) = {⊥} := by
    ext P; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    have hP : P = ⊥ := by ext B; rw [Finpartition.parts_eq_empty_iff.mpr huniv, hbot]
    subst hP
    exact ⟨fun _ ↦ rfl, fun _ ↦ Finpartition.isPairing_iff.mpr fun B hB ↦ by
      rw [hbot] at hB; exact (notMem_empty B hB).elim⟩
  rw [huniq, sum_singleton, hbot, prod_empty]

/-- For any odd total degree `Odd (∑ k, m k)`, `gaussMonomialPoly m S = 0`. -/
theorem gaussMonomialPoly_of_odd {m : ι → ℕ} (hm : Odd (∑ k : ι, m k)) (S : Matrix ι ι ℝ) :
    gaussMonomialPoly m S = 0 := by
  rw [gaussMonomialPoly_def]
  have hcard : #(Finset.univ : Finset (Σ k : ι, Fin (m k))) = ∑ k : ι, m k := by
    simp [Fintype.card_sigma]
  rw [filter_eq_empty_iff.mpr fun _ _ ↦
      Finpartition.not_isPairing_of_not_even (hcard ▸ Nat.not_even_iff_odd.mpr hm),
    sum_empty]

/-- Composition of `gaussMonomialPoly m` with any matrix-valued map `A : E → Matrix ι ι ℝ` having
`C^n` entries is `C^n` (for any regularity `n : WithTop ℕ∞`, without fixing a norm on
`Matrix ι ι ℝ`). -/
theorem ContDiff.gaussMonomialPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (m : ι → ℕ) {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) :
    ContDiff ℝ n (fun x ↦ gaussMonomialPoly m (A x)) := by
  simp_rw [gaussMonomialPoly_def, pairBlockWeight_def]
  exact ContDiff.sum fun P _ ↦ contDiff_prod fun B _ ↦
    contDiff_const.mul (ContDiff.sum fun p _ ↦ hA p.1.1 p.2.1)

open scoped Matrix.Norms.Elementwise in
/-- Smoothness (in fact real-analyticity, `ContDiff ℝ ⊤`) of `gaussMonomialPoly m` on
`Matrix ι ι ℝ` equipped with the elementwise norm (`Matrix.Norms.Elementwise`). -/
theorem contDiff_gaussMonomialPoly (m : ι → ℕ) :
    ContDiff ℝ ⊤ (gaussMonomialPoly m) :=
  ContDiff.gaussMonomialPoly m contDiff_matrix_entry

/-- **Monomial Gaussian Expectation = Wick Polynomial**: for any positive-semidefinite covariance
matrix `S : Matrix ι ι ℝ` and multi-index `m : ι → ℕ`, the expectation of `∏ k, x k ^ m k` under
`multivariateGaussian 0 S` equals `gaussMonomialPoly m S`. -/
theorem integral_prod_pow_multivariateGaussian_zero_eq_gaussMonomialPoly
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : ι → ℕ) :
    ∫ x : EuclideanSpace ℝ ι, (∏ k : ι, x k ^ m k) ∂(multivariateGaussian 0 S) =
      gaussMonomialPoly m S := by
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ ∏ k : ι, x k ^ m k) =
      fun x ↦ ∏ u ∈ (Finset.univ : Finset (Σ k : ι, Fin (m k))), x u.1 := by
    ext x; rw [Fintype.prod_sigma]; exact Finset.prod_congr rfl fun k _ ↦ by simp
  rw [hfun, integral_prod_eval_multivariateGaussian_zero hS Finset.univ Sigma.fst,
    gaussMonomialPoly_def]

/-- Combinatorial Gaussian expectation functional on multivariate polynomials `h : MvPolynomial ι ℝ`
evaluated at `S : Matrix ι ι ℝ`, expanding `h` into monomials and applying `gaussMonomialPoly`.
When `S.PosSemidef`, this equals the centered Gaussian expectation of `h`. -/
@[expose] noncomputable def gaussMvPoly (h : MvPolynomial ι ℝ) (S : Matrix ι ι ℝ) : ℝ :=
  ∑ d ∈ h.support, h.coeff d * gaussMonomialPoly (fun k ↦ d k) S

/-- Definitional expansion of `PaperLib.ProbabilityTheory.gaussMvPoly`. -/
theorem gaussMvPoly_def (h : MvPolynomial ι ℝ) (S : Matrix ι ι ℝ) :
    gaussMvPoly h S = ∑ d ∈ h.support, h.coeff d * gaussMonomialPoly (fun k ↦ d k) S :=
  rfl

/-- `gaussMvPoly` vanishes on the zero polynomial. -/
@[simp]
theorem gaussMvPoly_zero (S : Matrix ι ι ℝ) : gaussMvPoly (0 : MvPolynomial ι ℝ) S = 0 := by
  simp [gaussMvPoly_def]

/-- `gaussMvPoly` on a single monomial `MvPolynomial.monomial d c`. -/
@[simp]
theorem gaussMvPoly_monomial (d : ι →₀ ℕ) (c : ℝ) (S : Matrix ι ι ℝ) :
    gaussMvPoly (MvPolynomial.monomial d c) S = c * gaussMonomialPoly (fun k ↦ d k) S := by
  rw [gaussMvPoly_def]
  by_cases hc : c = 0
  · subst hc; simp
  · simp [MvPolynomial.support_monomial, hc, MvPolynomial.coeff_monomial]

/-- `gaussMvPoly` on a constant polynomial `MvPolynomial.C c` equals `c`. -/
@[simp]
theorem gaussMvPoly_C (c : ℝ) (S : Matrix ι ι ℝ) : gaussMvPoly (MvPolynomial.C c) S = c := by
  rw [MvPolynomial.C_apply, gaussMvPoly_monomial,
    show (fun k : ι ↦ (0 : ι →₀ ℕ) k) = (0 : ι → ℕ) from rfl, gaussMonomialPoly_zero_exp, mul_one]

/-- Additivity of `gaussMvPoly` in the polynomial argument. -/
theorem gaussMvPoly_add (h₁ h₂ : MvPolynomial ι ℝ) (S : Matrix ι ι ℝ) :
    gaussMvPoly (h₁ + h₂) S = gaussMvPoly h₁ S + gaussMvPoly h₂ S := by
  have hsub (p : MvPolynomial ι ℝ) (u : Finset (ι →₀ ℕ)) (hpu : p.support ⊆ u) :
      gaussMvPoly p S = ∑ d ∈ u, p.coeff d * gaussMonomialPoly (fun k ↦ d k) S := by
    rw [gaussMvPoly_def]
    exact Finset.sum_subset hpu fun d _ hd ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [hsub (h₁ + h₂) (h₁.support ∪ h₂.support) Finsupp.support_add,
    hsub h₁ (h₁.support ∪ h₂.support) subset_union_left,
    hsub h₂ (h₁.support ∪ h₂.support) subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]

/-- Scalar homogeneity of `gaussMvPoly` in the polynomial argument. -/
theorem gaussMvPoly_smul (c : ℝ) (h : MvPolynomial ι ℝ) (S : Matrix ι ι ℝ) :
    gaussMvPoly (c • h) S = c * gaussMvPoly h S := by
  have hsub : (c • h).support ⊆ h.support := fun d hd ↦ by
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul,
      mul_ne_zero_iff] at hd ⊢
    exact hd.2
  rw [gaussMvPoly_def, gaussMvPoly_def, Finset.mul_sum,
    Finset.sum_subset hsub fun d _ hd ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private lemma gaussMvPoly_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ)
    (S : Matrix ι ι ℝ) :
    gaussMvPoly (∑ a ∈ s, f a) S = ∑ a ∈ s, gaussMvPoly (f a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, gaussMvPoly_add, ih, sum_insert ha]

/-- Composition of `gaussMvPoly h` with any matrix-valued map `A : E → Matrix ι ι ℝ` having `C^n`
entries is `C^n` (for any regularity `n : WithTop ℕ∞`, without fixing a norm on `Matrix ι ι ℝ`). -/
theorem ContDiff.gaussMvPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (h : MvPolynomial ι ℝ) {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) :
    ContDiff ℝ n (fun x ↦ gaussMvPoly h (A x)) := by
  simp_rw [gaussMvPoly_def]
  exact ContDiff.sum fun d _ ↦ contDiff_const.mul (ContDiff.gaussMonomialPoly (fun k ↦ d k) hA)

open scoped Matrix.Norms.Elementwise in
/-- Smoothness (in fact real-analyticity, `ContDiff ℝ ⊤`) of `gaussMvPoly h` on `Matrix ι ι ℝ`
equipped with the elementwise norm (`Matrix.Norms.Elementwise`). -/
theorem contDiff_gaussMvPoly (h : MvPolynomial ι ℝ) :
    ContDiff ℝ ⊤ (gaussMvPoly h) :=
  ContDiff.gaussMvPoly h contDiff_matrix_entry

/-- Every multivariate polynomial evaluation `x ↦ MvPolynomial.eval (fun k ↦ x k) h` is integrable
under `multivariateGaussian 0 S`. -/
theorem integrable_eval_mvPolynomial_multivariateGaussian_zero
    (S : Matrix ι ι ℝ) (h : MvPolynomial ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (fun k ↦ x k) h)
      (multivariateGaussian 0 S) := by
  rw [show (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (fun k ↦ x k) h) =
      fun x ↦ ∑ d ∈ h.support, h.coeff d * ∏ k : ι, x k ^ d k by
    ext x; exact MvPolynomial.eval_eq' (fun k ↦ x k) h]
  refine integrable_finsetSum h.support fun d _ ↦ ?_
  simpa using (TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) 0 S (fun k ↦ d k)).const_mul (h.coeff d)

/-- **Multivariate Polynomial Gaussian Expectation**: for any positive-semidefinite covariance
matrix `S : Matrix ι ι ℝ` and multivariate polynomial `h : MvPolynomial ι ℝ`, the expectation of
`MvPolynomial.eval (fun k ↦ x k) h` under `multivariateGaussian 0 S` equals `gaussMvPoly h S`. -/
theorem integral_eval_mvPolynomial_multivariateGaussian_zero
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (h : MvPolynomial ι ℝ) :
    ∫ x : EuclideanSpace ℝ ι, MvPolynomial.eval (fun k ↦ x k) h ∂(multivariateGaussian 0 S) =
      gaussMvPoly h S := by
  rw [show (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (fun k ↦ x k) h) =
        fun x ↦ ∑ d ∈ h.support, h.coeff d * ∏ k : ι, x k ^ d k by
      ext x; exact MvPolynomial.eval_eq' (fun k ↦ x k) h,
    integral_finsetSum h.support fun d _ ↦ by
      simpa using (TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) 0 S (fun k ↦ d k)).const_mul (h.coeff d),
    gaussMvPoly_def]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [integral_const_mul,
      integral_prod_pow_multivariateGaussian_zero_eq_gaussMonomialPoly hS (fun k ↦ d k)]

end MonomialAndMvPoly

/-! ### 3. Combinatorial Equivalence Helpers for Index Erasure -/

section EraseHelpers

private def eraseEquivOfEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : s ≃ t) {x : α} (hx : x ∈ s) :
    (s.erase x) ≃ (t.erase (e ⟨x, hx⟩).1) where
  toFun u := ⟨(e ⟨u.1, mem_of_mem_erase u.2⟩).1, mem_erase.mpr ⟨fun hEq ↦ (mem_erase.mp u.2).1
    (congrArg Subtype.val (e.injective (Subtype.ext hEq))), (e ⟨u.1, mem_of_mem_erase u.2⟩).2⟩⟩
  invFun v := ⟨(e.symm ⟨v.1, mem_of_mem_erase v.2⟩).1, mem_erase.mpr ⟨fun hEq ↦
    (mem_erase.mp v.2).1 (by
      simpa using congrArg (fun w ↦ (e w).1)
        (Subtype.ext hEq : e.symm ⟨v.1, mem_of_mem_erase v.2⟩ = ⟨x, hx⟩)),
    (e.symm ⟨v.1, mem_of_mem_erase v.2⟩).2⟩⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

private def sigmaUnivCongr {ι : Type*} [Fintype ι]
    {m₁ m₂ : ι → ℕ} (hm : m₁ = m₂) :
    (Finset.univ : Finset (Σ k : ι, Fin (m₁ k))) ≃
      (Finset.univ : Finset (Σ k : ι, Fin (m₂ k))) where
  toFun u := ⟨⟨u.1.1, u.1.2.cast (congrFun hm u.1.1)⟩, mem_univ _⟩
  invFun v := ⟨⟨v.1.1, v.1.2.cast (congrFun hm.symm v.1.1)⟩, mem_univ _⟩
  left_inv _ := Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
  right_inv _ := Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))

private def sigmaEraseInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (u : Σ k : ι, Fin (m k))
    (w : (Finset.univ : Finset (Σ k : ι, Fin (Function.update m u.1 (m u.1 - 1) k)))) :
    ((Finset.univ : Finset (Σ k : ι, Fin (m k))).erase u) :=
  let hm : m u.1 - 1 + 1 = m u.1 := by have := u.2.isLt; omega
  let u' : Fin (m u.1 - 1 + 1) := u.2.cast hm.symm
  if h : w.1.1 = u.1 then
    ⟨⟨u.1, (u'.succAbove (w.1.2.cast (by rw [h, Function.update_self]))).cast hm⟩,
      mem_erase.mpr ⟨fun hEq ↦ Fin.succAbove_ne u' _ (Fin.ext (by
        have h2 : (u'.succAbove _).cast hm = u.2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
        simpa [u'] using congrArg Fin.val h2)), mem_univ _⟩⟩
  else
    ⟨⟨w.1.1, w.1.2.cast (Function.update_of_ne h (m u.1 - 1) m)⟩,
      mem_erase.mpr ⟨fun hEq ↦ h (congrArg Sigma.fst hEq), mem_univ _⟩⟩

private lemma sigmaEraseInv_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (u : Σ k : ι, Fin (m k))
    (w : (Finset.univ : Finset (Σ k : ι, Fin (Function.update m u.1 (m u.1 - 1) k)))) :
    (sigmaEraseInv m u w).1.1 = w.1.1 := by
  dsimp only [sigmaEraseInv]; split_ifs with h
  · exact h.symm
  · rfl

private lemma sigmaEraseInv_bijective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (u : Σ k : ι, Fin (m k)) : Function.Bijective (sigmaEraseInv m u) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · let hm : m u.1 - 1 + 1 = m u.1 := by have := u.2.isLt; omega
    let u' : Fin (m u.1 - 1 + 1) := u.2.cast hm.symm
    intro ⟨⟨k₁, r₁⟩, _⟩ ⟨⟨k₂, r₂⟩, _⟩ hEq
    have hval := congrArg Subtype.val hEq
    apply Subtype.ext; dsimp only [sigmaEraseInv] at hval
    by_cases h₁ : k₁ = u.1 <;> by_cases h₂ : k₂ = u.1
    · subst h₁; subst h₂; simp only [↓reduceDIte] at hval
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hval).2
      have h3 := Fin.succAbove_right_injective (p := u')
        (Fin.ext (by simpa [u'] using congrArg Fin.val h2))
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val h3)))
    · simp only [h₁, h₂, ↓reduceDIte] at hval; exact absurd (congrArg Sigma.fst hval).symm h₂
    · simp only [h₁, h₂, ↓reduceDIte] at hval; exact absurd (congrArg Sigma.fst hval) h₁
    · simp only [h₁, h₂, ↓reduceDIte] at hval
      have hk : k₁ = k₂ := congrArg Sigma.fst hval; subst hk
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hval).2
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val h2)))
  · simp only [Fintype.card_coe, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_sigma,
      Fintype.card_fin]
    rw [← Finset.add_sum_erase _ _ (mem_univ u.1), ← Finset.add_sum_erase _ m (mem_univ u.1),
      Function.update_self, Finset.sum_congr rfl fun k hk ↦
        Function.update_of_ne (mem_erase.mp hk).1 (m u.1 - 1) m]
    change m u.1 - 1 + ∑ x ∈ Finset.univ.erase u.1, m x =
      m u.1 + ∑ x ∈ Finset.univ.erase u.1, m x - 1
    have := u.2.isLt; omega

private noncomputable def sigmaEraseEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (u : Σ k : ι, Fin (m k)) :
    ((Finset.univ : Finset (Σ k : ι, Fin (m k))).erase u) ≃
      (Finset.univ : Finset (Σ k : ι, Fin (Function.update m u.1 (m u.1 - 1) k))) :=
  (Equiv.ofBijective (sigmaEraseInv m u) (sigmaEraseInv_bijective m u)).symm

private lemma sigmaEraseEquiv_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (u : Σ k : ι, Fin (m k))
    (v : ((Finset.univ : Finset (Σ k : ι, Fin (m k))).erase u)) :
    (sigmaEraseEquiv m u v).1.1 = v.1.1 := by
  have h1 := sigmaEraseInv_fst m u (sigmaEraseEquiv m u v)
  have h2 : sigmaEraseInv m u (sigmaEraseEquiv m u v) = v :=
    (Equiv.ofBijective (sigmaEraseInv m u) (sigmaEraseInv_bijective m u)).apply_symm_apply v
  rw [← h1, h2]

end EraseHelpers

/-! ### 4. Multivariate Gaussian Integration by Parts (Stein Identity) -/

section SteinIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Combinatorial Gaussian Integration by Parts (Stein Identity)**: for any symmetric matrix
`S : Matrix ι ι ℝ`, coordinate `i : ι`, and multi-index `m : ι → ℕ`, incrementing the `i`-th
exponent expands `gaussMonomialPoly (Function.update m i (m i + 1)) S` as the covariance-weighted
sum `∑ j, S i j * (m j : ℝ) * gaussMonomialPoly (Function.update m j (m j - 1)) S`. -/
theorem gaussMonomialPoly_ibp {S : Matrix ι ι ℝ} (hS : S.IsSymm) (i : ι) (m : ι → ℕ) :
    gaussMonomialPoly (Function.update m i (m i + 1)) S =
      ∑ j : ι, S i j * (m j : ℝ) * gaussMonomialPoly (Function.update m j (m j - 1)) S := by
  let m' : ι → ℕ := Function.update m i (m i + 1)
  let x₀ : Σ k : ι, Fin (m' k) :=
    ⟨i, (Fin.last (m i)).cast (Function.update_self i (m i + 1) m).symm⟩
  have hm_back : Function.update m' x₀.1 (m' x₀.1 - 1) = m := by
    ext k; by_cases hk : k = i <;> simp [m', x₀, hk]
  let e₀ : ((Finset.univ : Finset (Σ k : ι, Fin (m' k))).erase x₀) ≃
      (Finset.univ : Finset (Σ k : ι, Fin (m k))) :=
    (sigmaEraseEquiv m' x₀).trans (sigmaUnivCongr hm_back)
  have he₀_fst : ∀ v, (e₀ v).1.1 = v.1.1 := fun v ↦ by
    simpa [e₀, sigmaUnivCongr] using sigmaEraseEquiv_fst m' x₀ v
  rw [gaussMonomialPoly_def,
    Finpartition.sum_filter_isPairing_eq_sum_erase (mem_univ x₀)
      (pairBlockWeight (fun u v : Σ k : ι, Fin (m' k) ↦ S u.1 v.1))]
  have hreindex :
      (∑ y ∈ (Finset.univ : Finset (Σ k : ι, Fin (m' k))).erase x₀,
          pairBlockWeight (fun u v : Σ k : ι, Fin (m' k) ↦ S u.1 v.1) {x₀, y} *
            ∑ Q ∈ Finset.univ.filter
                (fun Q : Finpartition
                  (((Finset.univ : Finset (Σ k : ι, Fin (m' k))).erase x₀).erase y) ↦
                  Q.IsPairing),
              ∏ B ∈ Q.parts, pairBlockWeight (fun u v ↦ S u.1 v.1) B) =
        ∑ u : Σ k : ι, Fin (m k),
          S i u.1 * gaussMonomialPoly (Function.update m u.1 (m u.1 - 1)) S := by
    rw [← Finset.sum_attach ((Finset.univ : Finset (Σ k : ι, Fin (m' k))).erase x₀),
      ← Finset.sum_attach (Finset.univ : Finset (Σ k : ι, Fin (m k)))]
    refine Fintype.sum_equiv e₀ _ _ fun y ↦ ?_
    rw [pairBlockWeight_pair (mem_erase.mp y.2).1.symm (hS.apply _ _).symm,
      show S x₀.1 y.1.1 = S i (e₀ y).1.1 by rw [he₀_fst y]]
    congr 1
    let eRem := (eraseEquivOfEquiv e₀ y.2).trans (sigmaEraseEquiv m (e₀ y).1)
    have heRem_fst : ∀ z, (eRem z).1.1 = z.1.1 := fun z ↦ by
      dsimp only [eRem, Equiv.trans_apply]; rw [sigmaEraseEquiv_fst]
      exact he₀_fst ⟨z.1, mem_of_mem_erase z.2⟩
    rw [gaussMonomialPoly_def]
    exact sum_isPairing_pairBlockWeight_equiv eRem
      (fun a b ↦ (hS.apply a.1 b.1).symm) (fun a b ↦ (hS.apply a.1 b.1).symm)
      fun a b _ ↦ by rw [heRem_fst a, heRem_fst b]
  rw [hreindex, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Algebraic Multivariate Polynomial Gaussian Integration by Parts**: for any symmetric matrix
`S : Matrix ι ι ℝ`, coordinate `i : ι`, and polynomial `h : MvPolynomial ι ℝ`,
`gaussMvPoly (X i * h) S = ∑ j, S i j * gaussMvPoly (pderiv j h) S`. -/
theorem gaussMvPoly_X_mul {S : Matrix ι ι ℝ} (hS : S.IsSymm) (i : ι) (h : MvPolynomial ι ℝ) :
    gaussMvPoly (MvPolynomial.X i * h) S =
      ∑ j : ι, S i j * gaussMvPoly (MvPolynomial.pderiv j h) S := by
  conv_lhs => rw [h.as_sum]
  conv_rhs => rw [h.as_sum]
  rw [Finset.mul_sum, gaussMvPoly_sum]
  simp_rw [map_sum, gaussMvPoly_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hX : MvPolynomial.X i * MvPolynomial.monomial d (h.coeff d) =
      MvPolynomial.monomial (d + Finsupp.single i (1 : ℕ)) (h.coeff d) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  have hupd_add : (fun k : ι ↦ (d + Finsupp.single i (1 : ℕ)) k) =
      Function.update (fun k ↦ d k) i (d i + 1) := by
    ext k; by_cases hk : k = i <;> simp [hk]
  rw [hX, gaussMvPoly_monomial, hupd_add, gaussMonomialPoly_ibp hS i (fun k ↦ d k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial, gaussMvPoly_monomial,
    show (fun k : ι ↦ (d - Finsupp.single j (1 : ℕ)) k) =
        Function.update (fun k ↦ d k) j (d j - 1) by
      ext k; by_cases hk : k = j <;> simp [hk]]
  ring

/-- **Monomial Gaussian Integration by Parts (Stein Identity)** under `multivariateGaussian 0 S` for
any positive-semidefinite covariance matrix `S : Matrix ι ι ℝ`. -/
theorem integral_mul_prod_pow_multivariateGaussian_zero
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (m : ι → ℕ) :
    ∫ x : EuclideanSpace ℝ ι, x i * (∏ k : ι, x k ^ m k) ∂(multivariateGaussian 0 S) =
      ∑ j : ι, S i j * (m j : ℝ) *
        ∫ x : EuclideanSpace ℝ ι,
          (∏ k : ι, x k ^ Function.update m j (m j - 1) k) ∂(multivariateGaussian 0 S) := by
  have hpt : (fun x : EuclideanSpace ℝ ι ↦ x i * (∏ k : ι, x k ^ m k)) =
      fun x ↦ ∏ k : ι, x k ^ Function.update m i (m i + 1) k := by
    ext x
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ x k ^ Function.update m i (m i + 1) k)
        (mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ x k ^ m k) (mem_univ i)]
    simp only [Function.update_self, pow_succ', mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [hpt,
    integral_prod_pow_multivariateGaussian_zero_eq_gaussMonomialPoly hS
      (Function.update m i (m i + 1)),
    gaussMonomialPoly_ibp (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian) i m]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_prod_pow_multivariateGaussian_zero_eq_gaussMonomialPoly hS]

/-- **Multivariate Polynomial Gaussian Integration by Parts (Stein Identity)** under
`multivariateGaussian 0 S` for any positive-semidefinite covariance matrix `S : Matrix ι ι ℝ`. -/
theorem integral_mul_eval_mvPolynomial_multivariateGaussian_zero
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (h : MvPolynomial ι ℝ) :
    ∫ x : EuclideanSpace ℝ ι, x i * MvPolynomial.eval (fun k ↦ x k) h ∂(multivariateGaussian 0 S) =
      ∑ j : ι, S i j *
        ∫ x : EuclideanSpace ℝ ι,
          MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.pderiv j h)
          ∂(multivariateGaussian 0 S) := by
  rw [show (fun x : EuclideanSpace ℝ ι ↦ x i * MvPolynomial.eval (fun k ↦ x k) h) =
        fun x ↦ MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.X i * h) by ext x; simp [map_mul],
    integral_eval_mvPolynomial_multivariateGaussian_zero hS (MvPolynomial.X i * h),
    gaussMvPoly_X_mul (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian) i h]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_eval_mvPolynomial_multivariateGaussian_zero hS]

end SteinIBP

/-- **Stein's Identity for Centered Jointly Gaussian Random Families**: for any centered jointly
Gaussian family `X : ι → Ω → ℝ` (`HasGaussianLaw (fun ω i ↦ X i ω) P`, `∀ k, ∫ ω, X k ω ∂P = 0`),
coordinate `i : ι`, and multivariate polynomial `h : MvPolynomial ι ℝ`,
`𝔼[X_i · h(X)] = ∑ j, cov(X_i, X_j) · 𝔼[(∂_j h)(X)]`. -/
theorem HasGaussianLaw.integral_mul_eval_mvPolynomial {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) (i : ι) (h : MvPolynomial ι ℝ) :
    ∫ ω, X i ω * MvPolynomial.eval (fun k ↦ X k ω) h ∂P =
      ∑ j : ι, cov[X i, X j; P] *
        ∫ ω, MvPolynomial.eval (fun k ↦ X k ω) (MvPolynomial.pderiv j h) ∂P := by
  classical
  let Φ : Ω → EuclideanSpace ℝ ι := fun ω ↦ toLp 2 (fun k ↦ X k ω)
  have hΦ : HasGaussianLaw Φ P := hX.toLp_pi 2
  have := hX.isProbabilityMeasure
  have hΦ_gauss : IsGaussian (P.map Φ) := hΦ.isGaussian_map
  have hmean_map : ∫ y, y ∂(P.map Φ) = 0 := by
    ext k
    rw [eval_integral_piLp (fun v ↦ IsGaussian.integrable_dual (P.map Φ) (EuclideanSpace.proj v)),
      integral_map hΦ.aemeasurable (by fun_prop)]
    simpa [Φ] using hmean k
  let S : Matrix ι ι ℝ := TauCeti.covMatrix (P.map Φ)
  have hS_psd : S.PosSemidef := TauCeti.posSemidef_covMatrix (P.map Φ) IsGaussian.memLp_two_id
  have hmap_eq : P.map Φ = multivariateGaussian 0 S := by
    apply IsGaussian.ext (by simp [hmean_map])
    ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map Φ) IsGaussian.memLp_two_id x y,
      covarianceBilin_multivariateGaussian hS_psd x y]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, S]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcov (j : ι) : S i j = cov[X i, X j; P] := by
    rw [show S i j = cov[fun z : EuclideanSpace ℝ ι ↦ z i, fun z ↦ z j; P.map Φ] from
        TauCeti.covMatrix_apply (P.map Φ) i j,
      covariance, covariance,
      show ∫ z : EuclideanSpace ℝ ι, z i ∂(P.map Φ) = ∫ ω, X i ω ∂P by
        simpa [Φ] using integral_map hΦ.aemeasurable (f := fun z : EuclideanSpace ℝ ι ↦ z i)
          (by fun_prop),
      show ∫ z : EuclideanSpace ℝ ι, z j ∂(P.map Φ) = ∫ ω, X j ω ∂P by
        simpa [Φ] using integral_map hΦ.aemeasurable (f := fun z : EuclideanSpace ℝ ι ↦ z j)
          (by fun_prop)]
    simpa [Φ] using integral_map hΦ.aemeasurable
      (f := fun z : EuclideanSpace ℝ ι ↦ (z i - ∫ ω, X i ω ∂P) * (z j - ∫ ω, X j ω ∂P))
      (by fun_prop)
  have hcont (p : MvPolynomial ι ℝ) :
      Continuous (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (fun k ↦ x k) p) := by
    rw [show (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (fun k ↦ x k) p) =
        fun x ↦ ∑ d ∈ p.support, p.coeff d * ∏ k : ι, x k ^ d k by
      ext x; exact MvPolynomial.eval_eq' (fun k ↦ x k) p]
    fun_prop
  have hlhs : ∫ ω, X i ω * MvPolynomial.eval (fun k ↦ X k ω) h ∂P =
      ∫ x : EuclideanSpace ℝ ι,
        x i * MvPolynomial.eval (fun k ↦ x k) h ∂(multivariateGaussian 0 S) := by
    rw [← hmap_eq]
    exact (integral_map hΦ.aemeasurable
      (((EuclideanSpace.proj i).continuous.mul (hcont h)).aestronglyMeasurable)).symm
  have hrhs (j : ι) : ∫ ω, MvPolynomial.eval (fun k ↦ X k ω) (MvPolynomial.pderiv j h) ∂P =
      ∫ x : EuclideanSpace ℝ ι,
        MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.pderiv j h) ∂(multivariateGaussian 0 S) := by
    rw [← hmap_eq]
    exact (integral_map hΦ.aemeasurable
      (hcont (MvPolynomial.pderiv j h)).aestronglyMeasurable).symm
  rw [hlhs, integral_mul_eval_mvPolynomial_multivariateGaussian_zero hS_psd i h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcov j, hrhs j]

/-! ### 5. Off-Diagonal Covariance Differentiation (Price's Identity) -/

section PriceIdentity

private lemma hasDerivAt_pairBlockWeight_add_smul {α : Type*} (K E : α → α → ℝ) (B : Finset α) :
    HasDerivAt (fun t : ℝ ↦ pairBlockWeight (fun u v ↦ K u v + t * E u v) B)
      (pairBlockWeight E B) 0 := by
  simp_rw [pairBlockWeight_def]
  exact (HasDerivAt.fun_sum fun p _ ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (E p.1 p.2)).const_add (K p.1 p.2)).const_mul _

private lemma pairBlockWeight_symmOffDiag_pair {ι : Type*} [DecidableEq ι]
    {m : ι → ℕ} {i j : ι} (hij : i ≠ j) (u : Fin (m i)) (v : Fin (m j)) :
    pairBlockWeight (fun a b : Σ k : ι, Fin (m k) ↦ PaperLib.Matrix.symmOffDiag i j a.1 b.1)
      ({⟨i, u⟩, ⟨j, v⟩} : Finset (Σ k : ι, Fin (m k))) = 1 := by
  have hne : (⟨i, u⟩ : Σ k : ι, Fin (m k)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
  rw [pairBlockWeight_pair hne ((PaperLib.Matrix.isSymm_symmOffDiag i j).apply _ _).symm]
  simp [PaperLib.Matrix.symmOffDiag_apply, hij, hij.symm]

private lemma sum_isPairing_and_mem_parts_erase {α : Type*} [DecidableEq α]
    {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x) (f : Finset α → ℝ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing ∧ {x, y} ∈ P.parts),
        ∏ C ∈ P.parts.erase {x, y}, f C) =
      ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsPairing),
        ∏ C ∈ Q.parts, f C := by
  let g : Finset α → ℝ := fun B ↦ if B = {x, y} then 1 else f B
  have h := Finpartition.sum_filter_isPairing_and_mem_parts hx hy g
  have hlhs :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing ∧ {x, y} ∈ P.parts),
          ∏ B ∈ P.parts, g B) =
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing ∧ {x, y} ∈ P.parts),
          ∏ C ∈ P.parts.erase {x, y}, f C :=
    Finset.sum_congr rfl fun P hP ↦ by
      rw [← Finset.mul_prod_erase P.parts g (mem_filter.mp hP).2.2]
      simp only [g, ↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun C hC ↦ by simp [(mem_erase.mp hC).1]
  have hrhs :
      g {x, y} *
          (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsPairing),
            ∏ B ∈ Q.parts, g B) =
        ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsPairing),
          ∏ C ∈ Q.parts, f C := by
    simp only [g, ↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun Q _ ↦ Finset.prod_congr rfl fun C hC ↦ ?_
    have hne : C ≠ {x, y} := by
      rintro rfl; have hxmem : x ∈ (s.erase x).erase y := Q.le hC (mem_insert_self x {y})
      simp at hxmem
    simp [hne]
  rw [← hlhs, ← hrhs]; exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Off-Diagonal Covariance Differentiation at `t = 0` (Price's Identity for Monomials)**: for any
symmetric matrix `S : Matrix ι ι ℝ`, distinct indices `i ≠ j`, and multi-index `m : ι → ℕ`, the
derivative of `t ↦ gaussMonomialPoly m (S + t • PaperLib.Matrix.symmOffDiag i j)` at `0` equals
`(m i : ℝ) * (m j : ℝ)` times `gaussMonomialPoly` at the doubly decremented multi-index. -/
theorem hasDerivAt_gaussMonomialPoly_symmOffDiag_zero
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {i j : ι} (hij : i ≠ j) (m : ι → ℕ) :
    HasDerivAt (fun t : ℝ ↦ gaussMonomialPoly m (S + t • PaperLib.Matrix.symmOffDiag i j))
      ((m i : ℝ) * (m j : ℝ) *
        gaussMonomialPoly (Function.update (Function.update m i (m i - 1)) j (m j - 1)) S) 0 := by
  let A := Σ k : ι, Fin (m k)
  let pairings := Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset A) ↦ P.IsPairing)
  let KS : A → A → ℝ := fun u v ↦ S u.1 v.1
  let KE : A → A → ℝ := fun u v ↦ PaperLib.Matrix.symmOffDiag i j u.1 v.1
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ gaussMonomialPoly m (S + t • PaperLib.Matrix.symmOffDiag i j))
        (∑ P ∈ pairings, ∑ B ∈ P.parts,
          (∏ C ∈ P.parts.erase B, pairBlockWeight KS C) * pairBlockWeight KE B) 0 := by
    rw [show (fun t : ℝ ↦ gaussMonomialPoly m (S + t • PaperLib.Matrix.symmOffDiag i j)) =
        fun t ↦ ∑ P ∈ pairings, ∏ B ∈ P.parts,
          pairBlockWeight (fun u v : A ↦ KS u v + t * KE u v) B by
      ext t; rfl]
    refine HasDerivAt.fun_sum fun P _ ↦ ?_
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := P.parts)
      (f := fun B t ↦ pairBlockWeight (fun u v : A ↦ KS u v + t * KE u v) B)
      (f' := fun B ↦ pairBlockWeight KE B) (x := (0 : ℝ))
      fun B _ ↦ hasDerivAt_pairBlockWeight_add_smul KS KE B
  suffices hsum_eq :
      (∑ P ∈ pairings, ∑ B ∈ P.parts,
          (∏ C ∈ P.parts.erase B, pairBlockWeight KS C) * pairBlockWeight KE B) =
        (m i : ℝ) * (m j : ℝ) *
          gaussMonomialPoly (Function.update (Function.update m i (m i - 1)) j (m j - 1)) S by
    rwa [← hsum_eq]
  let pairIJ : Fin (m i) × Fin (m j) → Finset A := fun p ↦ ({⟨i, p.1⟩, ⟨j, p.2⟩} : Finset A)
  have hpairIJ_inj : Function.Injective pairIJ := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hEq
    dsimp only [pairIJ] at hEq
    have hu : (⟨i, u₁⟩ : A) ∈ ({⟨i, u₂⟩, ⟨j, v₂⟩} : Finset A) := hEq ▸ mem_insert_self _ _
    have hv : (⟨j, v₁⟩ : A) ∈ ({⟨i, u₂⟩, ⟨j, v₂⟩} : Finset A) :=
      hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hu hv
    refine Prod.ext ?_ ?_
    · rcases hu with h1 | h2
      · exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      · exact (hij (congrArg Sigma.fst h2)).elim
    · rcases hv with h1 | h2
      · exact (hij.symm (congrArg Sigma.fst h1)).elim
      · exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  have hinner (P : Finpartition (Finset.univ : Finset A)) (hP : P.IsPairing) :
      (∑ B ∈ P.parts, (∏ C ∈ P.parts.erase B, pairBlockWeight KS C) * pairBlockWeight KE B) =
        ∑ p : Fin (m i) × Fin (m j),
          if pairIJ p ∈ P.parts then
            ∏ C ∈ P.parts.erase (pairIJ p), pairBlockWeight KS C else 0 := by
    let ijBlocks : Finset (Finset A) := Finset.univ.image pairIJ
    have hzero : ∀ B ∈ P.parts, B ∉ ijBlocks →
        (∏ C ∈ P.parts.erase B, pairBlockWeight KS C) * pairBlockWeight KE B = 0 := by
      intro B hB hnot
      suffices pairBlockWeight KE B = 0 by rw [this, mul_zero]
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hP B hB)
      rw [pairBlockWeight_pair hab ((PaperLib.Matrix.isSymm_symmOffDiag i j).apply _ _).symm]
      dsimp only [KE]; rw [PaperLib.Matrix.symmOffDiag_apply]
      have h1 : ¬ (a.1 = i ∧ b.1 = j) := by
        rintro ⟨ha, hb⟩; apply hnot
        rcases a with ⟨ka, ua⟩; rcases b with ⟨kb, ub⟩; dsimp only at ha hb; subst ha; subst hb
        exact mem_image.mpr ⟨(ua, ub), mem_univ _, rfl⟩
      have h2 : ¬ (a.1 = j ∧ b.1 = i) := by
        rintro ⟨ha, hb⟩; apply hnot
        rcases a with ⟨ka, ua⟩; rcases b with ⟨kb, ub⟩; dsimp only at ha hb; subst ha; subst hb
        exact mem_image.mpr ⟨(ub, ua), mem_univ _, Finset.pair_comm _ _⟩
      simp [h1, h2]
    rw [(Finset.sum_subset inter_subset_left fun B hB hnot ↦
        hzero B hB fun hmem ↦ hnot (mem_inter.mpr ⟨hB, hmem⟩)).symm,
      show (∑ B ∈ P.parts ∩ ijBlocks,
          (∏ C ∈ P.parts.erase B, pairBlockWeight KS C) * pairBlockWeight KE B) =
          ∑ B ∈ ijBlocks,
            if B ∈ P.parts then ∏ C ∈ P.parts.erase B, pairBlockWeight KS C else 0 by
        rw [← Finset.sum_filter, show ijBlocks.filter (· ∈ P.parts) = P.parts ∩ ijBlocks by
          ext B; simp [and_comm]]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        obtain ⟨⟨u, v⟩, _, rfl⟩ := mem_image.mp (mem_inter.mp hB).2
        rw [pairBlockWeight_symmOffDiag_pair hij u v, mul_one],
      Finset.sum_image fun _ _ _ _ h ↦ hpairIJ_inj h]
  calc
    (∑ P ∈ pairings, ∑ B ∈ P.parts,
        (∏ C ∈ P.parts.erase B, pairBlockWeight KS C) * pairBlockWeight KE B)
      = ∑ P ∈ pairings, ∑ p : Fin (m i) × Fin (m j),
          if pairIJ p ∈ P.parts then
            ∏ C ∈ P.parts.erase (pairIJ p), pairBlockWeight KS C else 0 :=
        Finset.sum_congr rfl fun P hP ↦ hinner P (mem_filter.mp hP).2
    _ = ∑ p : Fin (m i) × Fin (m j),
          ∑ P ∈ pairings.filter (fun P ↦ pairIJ p ∈ P.parts),
            ∏ C ∈ P.parts.erase (pairIJ p), pairBlockWeight KS C := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_filter]
    _ = ∑ _p : Fin (m i) × Fin (m j),
          gaussMonomialPoly (Function.update (Function.update m i (m i - 1)) j (m j - 1)) S := by
        refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
        have hfilt : pairings.filter (fun P ↦ pairIJ (u, v) ∈ P.parts) =
            Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset A) ↦
              P.IsPairing ∧ ({⟨i, u⟩, ⟨j, v⟩} : Finset A) ∈ P.parts) := by
          ext P; simp [pairings, pairIJ]
        have hv_mem : (⟨j, v⟩ : A) ∈ (Finset.univ : Finset A).erase ⟨i, u⟩ :=
          mem_erase.mpr ⟨fun h ↦ hij.symm (congrArg Sigma.fst h), mem_univ _⟩
        rw [hfilt, sum_isPairing_and_mem_parts_erase (mem_univ (⟨i, u⟩ : A)) hv_mem
          (pairBlockWeight KS), gaussMonomialPoly_def]
        let m₁ : ι → ℕ := Function.update m i (m i - 1)
        let e₁ := sigmaEraseEquiv m (⟨i, u⟩ : A)
        let w : Σ k : ι, Fin (m₁ k) := (e₁ ⟨⟨j, v⟩, hv_mem⟩).1
        have hw_fst : w.1 = j := by
          simpa [w, e₁] using sigmaEraseEquiv_fst m (⟨i, u⟩ : A) ⟨⟨j, v⟩, hv_mem⟩
        have hm₂ : Function.update m₁ w.1 (m₁ w.1 - 1) =
            Function.update (Function.update m i (m i - 1)) j (m j - 1) := by
          rw [hw_fst]; dsimp only [m₁]; rw [Function.update_of_ne hij.symm (m i - 1) m]
        let eTot := ((eraseEquivOfEquiv e₁ hv_mem).trans (sigmaEraseEquiv m₁ w)).trans
          (sigmaUnivCongr hm₂)
        have heTot_fst : ∀ z, (eTot z).1.1 = z.1.1 := fun z ↦ by
          dsimp only [eTot, Equiv.trans_apply, sigmaUnivCongr, Equiv.coe_fn_mk]
          rw [sigmaEraseEquiv_fst]
          exact sigmaEraseEquiv_fst m (⟨i, u⟩ : A) ⟨z.1, mem_of_mem_erase z.2⟩
        exact sum_isPairing_pairBlockWeight_equiv eTot
          (fun a b ↦ (hS.apply a.1 b.1).symm) (fun a b ↦ (hS.apply a.1 b.1).symm)
          fun a b _ ↦ by rw [heTot_fst a, heTot_fst b]
    _ = (m i : ℝ) * (m j : ℝ) *
          gaussMonomialPoly (Function.update (Function.update m i (m i - 1)) j (m j - 1)) S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

/-- **Off-Diagonal Covariance Differentiation at Arbitrary `t₀` (Price's Identity for Monomials)**:
for any symmetric matrix `S : Matrix ι ι ℝ`, distinct indices `i ≠ j`, multi-index `m : ι → ℕ`,
and `t₀ : ℝ`, the derivative of
`t ↦ gaussMonomialPoly m (S + t • PaperLib.Matrix.symmOffDiag i j)` at `t₀` equals
`(m i : ℝ) * (m j : ℝ)` times `gaussMonomialPoly` at the decremented exponent evaluated at
`S + t₀ • PaperLib.Matrix.symmOffDiag i j`. -/
theorem hasDerivAt_gaussMonomialPoly_symmOffDiag
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {i j : ι} (hij : i ≠ j) (m : ι → ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussMonomialPoly m (S + t • PaperLib.Matrix.symmOffDiag i j))
      ((m i : ℝ) * (m j : ℝ) *
        gaussMonomialPoly (Function.update (Function.update m i (m i - 1)) j (m j - 1))
          (S + t₀ • PaperLib.Matrix.symmOffDiag i j)) t₀ := by
  have hS' : (S + t₀ • PaperLib.Matrix.symmOffDiag i j).IsSymm :=
    hS.add ((PaperLib.Matrix.isSymm_symmOffDiag i j).smul t₀)
  have h0 : HasDerivAt
      (fun s : ℝ ↦ gaussMonomialPoly m
        (S + t₀ • PaperLib.Matrix.symmOffDiag i j + s • PaperLib.Matrix.symmOffDiag i j))
      ((m i : ℝ) * (m j : ℝ) *
        gaussMonomialPoly (Function.update (Function.update m i (m i - 1)) j (m j - 1))
          (S + t₀ • PaperLib.Matrix.symmOffDiag i j)) (t₀ - t₀) := by
    rw [sub_self]; exact hasDerivAt_gaussMonomialPoly_symmOffDiag_zero hS' hij m
  have hcomp := h0.comp (h := fun t : ℝ ↦ t - t₀) t₀ ((hasDerivAt_id t₀).sub_const t₀)
  have hfn : (fun t : ℝ ↦ gaussMonomialPoly m
      (S + t₀ • PaperLib.Matrix.symmOffDiag i j + (t - t₀) • PaperLib.Matrix.symmOffDiag i j)) =
      fun t : ℝ ↦ gaussMonomialPoly m (S + t • PaperLib.Matrix.symmOffDiag i j) := by
    ext t; congr 1; rw [add_assoc, ← add_smul, add_sub_cancel]
  simpa [Function.comp_def, hfn] using hcomp

/-- **Off-Diagonal Covariance Differentiation (Price's Identity for Multivariate Polynomials)**:
for any symmetric matrix `S : Matrix ι ι ℝ`, distinct indices `i ≠ j`, polynomial
`h : MvPolynomial ι ℝ`, and `t₀ : ℝ`, the derivative of
`t ↦ gaussMvPoly h (S + t • PaperLib.Matrix.symmOffDiag i j)` at `t₀` equals
`gaussMvPoly (MvPolynomial.pderiv i (MvPolynomial.pderiv j h))` evaluated at
`S + t₀ • PaperLib.Matrix.symmOffDiag i j`. -/
theorem hasDerivAt_gaussMvPoly_symmOffDiag
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {i j : ι} (hij : i ≠ j)
    (h : MvPolynomial ι ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussMvPoly h (S + t • PaperLib.Matrix.symmOffDiag i j))
      (gaussMvPoly (MvPolynomial.pderiv i (MvPolynomial.pderiv j h))
        (S + t₀ • PaperLib.Matrix.symmOffDiag i j)) t₀ := by
  rw [show (fun t : ℝ ↦ gaussMvPoly h (S + t • PaperLib.Matrix.symmOffDiag i j)) =
      fun t ↦ ∑ d ∈ h.support,
        h.coeff d * gaussMonomialPoly (fun k ↦ d k) (S + t • PaperLib.Matrix.symmOffDiag i j) by
    ext t; exact gaussMvPoly_def h _]
  have hsum :
      HasDerivAt (fun t : ℝ ↦ ∑ d ∈ h.support,
          h.coeff d * gaussMonomialPoly (fun k ↦ d k) (S + t • PaperLib.Matrix.symmOffDiag i j))
        (∑ d ∈ h.support,
          h.coeff d * ((d i : ℝ) * (d j : ℝ) *
            gaussMonomialPoly (Function.update (Function.update (fun k ↦ d k) i (d i - 1)) j
              (d j - 1)) (S + t₀ • PaperLib.Matrix.symmOffDiag i j))) t₀ :=
    HasDerivAt.fun_sum fun d _ ↦
      (hasDerivAt_gaussMonomialPoly_symmOffDiag hS hij (fun k ↦ d k) t₀).const_mul (h.coeff d)
  suffices hval :
      (∑ d ∈ h.support,
          h.coeff d * ((d i : ℝ) * (d j : ℝ) *
            gaussMonomialPoly (Function.update (Function.update (fun k ↦ d k) i (d i - 1)) j
              (d j - 1)) (S + t₀ • PaperLib.Matrix.symmOffDiag i j))) =
        gaussMvPoly (MvPolynomial.pderiv i (MvPolynomial.pderiv j h))
          (S + t₀ • PaperLib.Matrix.symmOffDiag i j) by
    rwa [← hval]
  conv_rhs => rw [h.as_sum]
  simp_rw [map_sum, gaussMvPoly_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial, gaussMvPoly_monomial,
    show (d - Finsupp.single j (1 : ℕ)) i = d i by simp [hij],
    show (fun k : ι ↦ (d - Finsupp.single j (1 : ℕ) - Finsupp.single i (1 : ℕ)) k) =
        Function.update (Function.update (fun k ↦ d k) i (d i - 1)) j (d j - 1) by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hij]
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hkj, hki]]
  ring

/-- **Off-Diagonal Covariance Differentiation at `t = 0` for Multivariate Polynomials**: for any
symmetric matrix `S : Matrix ι ι ℝ`, distinct indices `i ≠ j`, and polynomial
`h : MvPolynomial ι ℝ`, the derivative of
`t ↦ gaussMvPoly h (S + t • PaperLib.Matrix.symmOffDiag i j)` at `0` equals
`gaussMvPoly (MvPolynomial.pderiv i (MvPolynomial.pderiv j h)) S`. -/
theorem hasDerivAt_gaussMvPoly_symmOffDiag_zero
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {i j : ι} (hij : i ≠ j) (h : MvPolynomial ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussMvPoly h (S + t • PaperLib.Matrix.symmOffDiag i j))
      (gaussMvPoly (MvPolynomial.pderiv i (MvPolynomial.pderiv j h)) S) 0 := by
  simpa using hasDerivAt_gaussMvPoly_symmOffDiag hS hij h 0

/-- **Price's Identity at a Positive-Semidefinite Covariance Matrix**: for any `S.PosSemidef`,
`i ≠ j`, and `h : MvPolynomial ι ℝ`, the derivative of
`t ↦ gaussMvPoly h (S + t • PaperLib.Matrix.symmOffDiag i j)` at `0` equals the centered Gaussian
expectation of `MvPolynomial.pderiv i (MvPolynomial.pderiv j h)`. -/
theorem hasDerivAt_gaussMvPoly_symmOffDiag_zero_eq_integral
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι} (hij : i ≠ j) (h : MvPolynomial ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussMvPoly h (S + t • PaperLib.Matrix.symmOffDiag i j))
      (∫ x : EuclideanSpace ℝ ι,
        MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.pderiv i (MvPolynomial.pderiv j h))
        ∂(multivariateGaussian 0 S)) 0 := by
  rw [integral_eval_mvPolynomial_multivariateGaussian_zero hS]
  exact hasDerivAt_gaussMvPoly_symmOffDiag_zero
    (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian) hij h

/-- **Price's Identity for Gaussian Expectations**: whenever
`S + t • PaperLib.Matrix.symmOffDiag i j` remains positive-semidefinite in a neighborhood of `t₀`,
the centered Gaussian expectation of `h` along `t ↦ S + t • PaperLib.Matrix.symmOffDiag i j` is
differentiable at `t₀` with derivative equal to the expectation of
`MvPolynomial.pderiv i (MvPolynomial.pderiv j h)`. -/
theorem hasDerivAt_integral_eval_mvPolynomial_symmOffDiag
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {i j : ι} (hij : i ≠ j) (h : MvPolynomial ι ℝ) {t₀ : ℝ}
    (hpsd : ∀ᶠ t in 𝓝 t₀, (S + t • PaperLib.Matrix.symmOffDiag i j).PosSemidef) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ ι,
        MvPolynomial.eval (fun k ↦ x k) h
        ∂(multivariateGaussian 0 (S + t • PaperLib.Matrix.symmOffDiag i j)))
      (∫ x : EuclideanSpace ℝ ι,
        MvPolynomial.eval (fun k ↦ x k) (MvPolynomial.pderiv i (MvPolynomial.pderiv j h))
        ∂(multivariateGaussian 0 (S + t₀ • PaperLib.Matrix.symmOffDiag i j))) t₀ := by
  have hbase := hasDerivAt_gaussMvPoly_symmOffDiag hS hij h t₀
  rw [← integral_eval_mvPolynomial_multivariateGaussian_zero hpsd.self_of_nhds] at hbase
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [hpsd] with t ht
  exact integral_eval_mvPolynomial_multivariateGaussian_zero ht h

end PriceIdentity

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete bivariate non-vacuity witness: for `m = ![2, 2]` and the symmetric `2 × 2` matrix
`S = Matrix.of (fun a b : Fin 2 ↦ if a = b then 1 else t)` (entries `1` on the diagonal and `t`
off the diagonal), `gaussMonomialPoly ![2, 2] S = 1 + 2 * t ^ 2`. -/
theorem gaussMonomialPoly_two_two_fin_two (t : ℝ) :
    gaussMonomialPoly ![2, 2] (Matrix.of fun a b : Fin 2 ↦ if a = b then 1 else t) =
      1 + 2 * t ^ 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 1 else t
  have hS : S.IsSymm := Matrix.IsSymm.ext fun a b ↦ by simp [S, eq_comm]
  have h00 : gaussMonomialPoly ![0, 0] S = 1 := by
    rw [show (![0, 0] : Fin 2 → ℕ) = 0 by ext k; fin_cases k <;> rfl, gaussMonomialPoly_zero_exp]
  have h02 : gaussMonomialPoly ![0, 2] S = 1 := by
    rw [show (![0, 2] : Fin 2 → ℕ) = Function.update ![0, 1] 1 ((![0, 1] : Fin 2 → ℕ) 1 + 1) by
        ext k; fin_cases k <;> rfl,
      gaussMonomialPoly_ibp hS 1 ![0, 1], Fin.sum_univ_two,
      show Function.update (![0, 1] : Fin 2 → ℕ) 1 ((![0, 1] : Fin 2 → ℕ) 1 - 1) = ![0, 0] by
        ext k; fin_cases k <;> rfl]
    simp [S, h00]
  have h11 : gaussMonomialPoly ![1, 1] S = t := by
    rw [show (![1, 1] : Fin 2 → ℕ) = Function.update ![0, 1] 0 ((![0, 1] : Fin 2 → ℕ) 0 + 1) by
        ext k; fin_cases k <;> rfl,
      gaussMonomialPoly_ibp hS 0 ![0, 1], Fin.sum_univ_two,
      show Function.update (![0, 1] : Fin 2 → ℕ) 1 ((![0, 1] : Fin 2 → ℕ) 1 - 1) = ![0, 0] by
        ext k; fin_cases k <;> rfl]
    simp [S, h00]
  change gaussMonomialPoly ![2, 2] S = 1 + 2 * t ^ 2
  rw [show (![2, 2] : Fin 2 → ℕ) = Function.update ![1, 2] 0 ((![1, 2] : Fin 2 → ℕ) 0 + 1) by
      ext k; fin_cases k <;> rfl,
    gaussMonomialPoly_ibp hS 0 ![1, 2], Fin.sum_univ_two,
    show Function.update (![1, 2] : Fin 2 → ℕ) 0 ((![1, 2] : Fin 2 → ℕ) 0 - 1) = ![0, 2] by
      ext k; fin_cases k <;> rfl,
    show Function.update (![1, 2] : Fin 2 → ℕ) 1 ((![1, 2] : Fin 2 → ℕ) 1 - 1) = ![1, 1] by
      ext k; fin_cases k <;> rfl]
  simp [S, h02, h11]; ring

/-- Concrete bivariate off-diagonal derivative witness: differentiating
`s ↦ gaussMonomialPoly ![2, 2] (Matrix.of fun a b : Fin 2 ↦ if a = b then 1 else s)` at `t` yields
`4 * t`. -/
theorem deriv_gaussMonomialPoly_two_two_fin_two (t : ℝ) :
    deriv (fun s : ℝ ↦ gaussMonomialPoly ![2, 2]
        (Matrix.of fun a b : Fin 2 ↦ if a = b then 1 else s)) t = 4 * t := by
  rw [show (fun s : ℝ ↦ gaussMonomialPoly ![2, 2]
      (Matrix.of fun a b : Fin 2 ↦ if a = b then 1 else s)) =
      fun s : ℝ ↦ 1 + 2 * s ^ 2 from funext gaussMonomialPoly_two_two_fin_two]
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s ^ 2) (4 * t) t := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (hpow.const_mul (2 : ℝ)).const_add (1 : ℝ) using 1; ring
  exact hd.deriv

/-- Univariate variance derivative witness: for `m = ![2]` on `Fin 1`, the derivative of
`t ↦ gaussMonomialPoly ![2] (1 + t • Matrix.single 0 0 1)` at `0` equals `1`. -/
theorem deriv_gaussMonomialPoly_single_diag_fin_one :
    deriv (fun t : ℝ ↦ gaussMonomialPoly ![2]
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) + t • Matrix.single 0 0 1)) 0 = 1 := by
  have heval (t : ℝ) :
      gaussMonomialPoly ![2] ((1 : Matrix (Fin 1) (Fin 1) ℝ) + t • Matrix.single 0 0 1) =
        1 + t := by
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1 + t • Matrix.single 0 0 1
    have hS : S.IsSymm := Matrix.IsSymm.ext fun a b ↦ by fin_cases a; fin_cases b; rfl
    change gaussMonomialPoly ![2] S = 1 + t
    rw [show (![2] : Fin 1 → ℕ) = Function.update ![1] 0 ((![1] : Fin 1 → ℕ) 0 + 1) by
        ext k; fin_cases k; rfl,
      gaussMonomialPoly_ibp hS 0 ![1], Fin.sum_univ_one,
      show Function.update (![1] : Fin 1 → ℕ) 0 ((![1] : Fin 1 → ℕ) 0 - 1) = 0 by
        ext k; fin_cases k; rfl]
    simp [S]
  rw [show (fun t : ℝ ↦ gaussMonomialPoly ![2]
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) + t • Matrix.single 0 0 1)) = fun t ↦ 1 + t from
    funext heval]
  exact ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).deriv

/-- Second partial derivative witness for `X 0 ^ 2` on `Fin 1`:
`gaussMvPoly (pderiv 0 (pderiv 0 (X 0 ^ 2))) 1 = 2`. -/
theorem gaussMvPoly_pderiv_pderiv_X_sq_fin_one :
    gaussMvPoly (MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ 2)))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = 2 := by
  have hp1 : MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) =
      MvPolynomial.C 2 * MvPolynomial.X 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    have h2 : (2 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
    simp [h2]
  rw [hp1, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one, gaussMvPoly_C]

/-- **Diagonal Sharpness Witness for Price's Identity**: on `Fin 1` with `i = j = 0` and `m = ![2]`,
differentiating with respect to the diagonal entry via `Matrix.single 0 0 1` yields `1`, whereas
`gaussMvPoly (pderiv 0 (pderiv 0 (X 0 ^ 2))) 1 = 2`, demonstrating that the off-diagonal hypothesis
`i ≠ j` is essential for the unit coefficient (versus `1 / 2` on the diagonal). -/
theorem deriv_gaussMonomialPoly_single_diag_ne_gaussMvPoly_pderiv_pderiv :
    deriv (fun t : ℝ ↦ gaussMonomialPoly ![2]
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) + t • Matrix.single 0 0 1)) 0 ≠
      gaussMvPoly (MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ 2)))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [deriv_gaussMonomialPoly_single_diag_fin_one, gaussMvPoly_pderiv_pderiv_X_sq_fin_one]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
