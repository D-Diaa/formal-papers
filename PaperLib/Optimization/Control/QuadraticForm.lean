/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.BivariateLaurent
public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Optimization.Control.ConicShift

/-!
# Bivariate Laurent Quadratic Differential Forms

This module develops discrete-time quadratic differential forms (QDFs) represented by bivariate
Laurent polynomial matrices `Matrix ι κ (LaurentPolynomial.BivariateLaurent R)`, pullbacks along
univariate Laurent matrix operators, diagonal reduction $\phi(\sigma^{-1}, \sigma)$, $\ell^2$
quadratic cost functionals, Fréchet and Gâteaux derivatives, and global convexity:

1. **Bivariate matrix dual, symmetry, and differential forms**: `bivarMatDual`, `IsSymmBivarMat`,
   `bivarScalarForm`, `bilinearDiffForm`, `quadDiffForm`, and `IsNonnegQDF`.
2. **Pullback along Laurent matrix operators**: variable lifts `liftVarX` and `liftVarY`, the
   congruence pullback `pullbackBivarMat`, symmetry/nonnegativity preservation, and pullback
   identities for `bilinearDiffForm` and `quadDiffForm`.
3. **Diagonal specialization $\phi(\sigma^{-1}, \sigma)$**: `diagEval`, `diagLaurentMat`, and
   compatibility with `bivarMatDual`, `laurentAdjointMat`, and `pullbackBivarMat`.
4. **$\ell^2$ quadratic cost, calculus, and convexity**: `qdfCost`, summability and
   inner-product representation `tsum_bilinearDiffForm_eq_inner` and `qdfCost_eq_inner`,
   self-adjointness, exact second-order expansion `qdfCost_add`, Fréchet/Gâteaux derivatives
   `hasFDerivAt_qdfCost` and `hasGateauxDerivAt_qdfCost`, and global convexity
   `convexOn_qdfCost_of_nonneg` and `convexOn_qdfCost`.

## Main declarations

* `PaperLib.BehavioralControl.bivarMatDual`, `PaperLib.BehavioralControl.IsSymmBivarMat`,
  `PaperLib.BehavioralControl.bivarScalarForm`, `PaperLib.BehavioralControl.bilinearDiffForm`,
  `PaperLib.BehavioralControl.quadDiffForm`, `PaperLib.BehavioralControl.IsNonnegQDF`
* `PaperLib.BehavioralControl.liftVarX`, `PaperLib.BehavioralControl.liftVarY`,
  `PaperLib.BehavioralControl.pullbackBivarMat`,
  `PaperLib.BehavioralControl.bilinearDiffForm_pullbackBivarMat`,
  `PaperLib.BehavioralControl.quadDiffForm_pullbackBivarMat`,
  `PaperLib.BehavioralControl.IsNonnegQDF.pullback`
* `PaperLib.BehavioralControl.diagEval`, `PaperLib.BehavioralControl.diagLaurentMat`,
  `PaperLib.BehavioralControl.laurentAdjointMat_diagLaurentMat`,
  `PaperLib.BehavioralControl.diagLaurentMat_pullbackBivarMat`
* `PaperLib.BehavioralControl.qdfCost`,
  `PaperLib.BehavioralControl.summable_bilinearDiffForm_l2`,
  `PaperLib.BehavioralControl.tsum_bilinearDiffForm_eq_inner`,
  `PaperLib.BehavioralControl.qdfCost_eq_inner`,
  `PaperLib.BehavioralControl.qdfCost_one_eq_norm_sq`,
  `PaperLib.BehavioralControl.qdfCost_pullback`,
  `PaperLib.BehavioralControl.isSelfAdjoint_laurentMatrixCLM_diagLaurentMat`,
  `PaperLib.BehavioralControl.qdfCost_nonneg_of_isNonnegQDF`,
  `PaperLib.BehavioralControl.qdfCost_add`, `PaperLib.BehavioralControl.hasFDerivAt_qdfCost`,
  `PaperLib.BehavioralControl.hasGateauxDerivAt_qdfCost`,
  `PaperLib.BehavioralControl.convexOn_qdfCost_of_nonneg`,
  `PaperLib.BehavioralControl.convexOn_qdfCost`
-/

public section

open scoped ENNReal InnerProductSpace BigOperators LaurentPolynomial Matrix

namespace PaperLib.BehavioralControl

/-! ### Bivariate Matrix Dual, Symmetry, and Differential Forms -/

section BivariateForms

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The transpose-swap dual `Φ*(x, y) = Φ(y, x)ᵀ` of a bivariate Laurent polynomial matrix `Φ`. -/
noncomputable def bivarMatDual {ι κ : Type*}
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) :
    Matrix κ ι (LaurentPolynomial.BivariateLaurent R) :=
  Matrix.of fun j i ↦ LaurentPolynomial.swapXY (Φ i j)

/-- Definitional equation for `PaperLib.BehavioralControl.bivarMatDual`. -/
theorem bivarMatDual_def {ι κ : Type*} (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) :
    bivarMatDual Φ = Matrix.of fun j i ↦ LaurentPolynomial.swapXY (Φ i j) := by rfl

@[simp, grind =]
theorem bivarMatDual_apply {ι κ : Type*} (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R))
    (j : κ) (i : ι) : bivarMatDual Φ j i = LaurentPolynomial.swapXY (Φ i j) := by rfl

@[simp]
theorem bivarMatDual_bivarMatDual {ι κ : Type*}
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) :
    bivarMatDual (bivarMatDual Φ) = Φ := by
  ext i j
  simp

@[simp]
theorem bivarMatDual_zero {ι κ : Type*} :
    bivarMatDual (0 : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) = 0 := by
  ext j i
  simp

/-- Additivity of `bivarMatDual`. -/
theorem bivarMatDual_add {ι κ : Type*}
    (Φ Ψ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) :
    bivarMatDual (Φ + Ψ) = bivarMatDual Φ + bivarMatDual Ψ := by
  ext j i
  simp

/-- Scalar homogeneity of `bivarMatDual`. -/
theorem bivarMatDual_smul {ι κ : Type*} (c : R)
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) :
    bivarMatDual (c • Φ) = c • bivarMatDual Φ := by
  ext j i
  simp

@[simp]
theorem bivarMatDual_one {ι : Type*} [DecidableEq ι] :
    bivarMatDual (1 : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) = 1 := by
  ext j i
  by_cases h : i = j <;> simp [Matrix.one_apply, h, Ne.symm]

/-- `bivarMatDual` reverses matrix multiplication. -/
theorem bivarMatDual_mul {ι μ κ : Type*} [Fintype μ]
    (A : Matrix ι μ (LaurentPolynomial.BivariateLaurent R))
    (B : Matrix μ κ (LaurentPolynomial.BivariateLaurent R)) :
    bivarMatDual (A * B) = bivarMatDual B * bivarMatDual A := by
  ext k i
  simp [Matrix.mul_apply, map_sum, map_mul, mul_comm]

/-- Symmetry predicate `Φ*(x, y) = Φ(x, y)` for a square bivariate Laurent polynomial matrix. -/
def IsSymmBivarMat {ι : Type*} (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) : Prop :=
  bivarMatDual Φ = Φ

/-- Definitional equation for `PaperLib.BehavioralControl.IsSymmBivarMat`. -/
theorem isSymmBivarMat_def {ι : Type*} (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) :
    IsSymmBivarMat Φ = (bivarMatDual Φ = Φ) := by rfl

@[simp, grind =]
theorem isSymmBivarMat_iff {ι : Type*} (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) :
    IsSymmBivarMat Φ ↔ bivarMatDual Φ = Φ := by rfl

/-- The identity bivariate Laurent polynomial matrix is symmetric. -/
theorem isSymmBivarMat_one {ι : Type*} [DecidableEq ι] :
    IsSymmBivarMat (1 : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) := by
  rw [isSymmBivarMat_iff]
  exact bivarMatDual_one

/-- Sum of symmetric bivariate Laurent polynomial matrices is symmetric. -/
theorem IsSymmBivarMat.add {ι : Type*} {Φ Ψ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)}
    (hΦ : IsSymmBivarMat Φ) (hΨ : IsSymmBivarMat Ψ) : IsSymmBivarMat (Φ + Ψ) := by
  rw [isSymmBivarMat_iff, bivarMatDual_add, (isSymmBivarMat_iff Φ).mp hΦ,
    (isSymmBivarMat_iff Ψ).mp hΨ]

/-- Scalar multiple of a symmetric bivariate Laurent polynomial matrix is symmetric. -/
theorem IsSymmBivarMat.smul {ι : Type*} {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)}
    (hΦ : IsSymmBivarMat Φ) (c : R) : IsSymmBivarMat (c • Φ) := by
  rw [isSymmBivarMat_iff, bivarMatDual_smul, (isSymmBivarMat_iff Φ).mp hΦ]

/-- Scalar bilinear differential form associated with `p : BivariateLaurent R`, evaluating
`∑_{r, s} p_{r, s} u(k + r) v(k + s)` at time `k : ℤ`. -/
noncomputable def bivarScalarForm (p : LaurentPolynomial.BivariateLaurent R)
    (u v : ℤ → R) (k : ℤ) : R :=
  p.coeff.sum fun s q ↦ q.coeff.sum fun r c ↦ c * u (k + r) * v (k + s)

/-- Definitional equation for `PaperLib.BehavioralControl.bivarScalarForm`. -/
theorem bivarScalarForm_def (p : LaurentPolynomial.BivariateLaurent R) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm p u v k =
      p.coeff.sum fun s q ↦ q.coeff.sum fun r c ↦ c * u (k + r) * v (k + s) := by rfl

@[simp]
theorem bivarScalarForm_zero (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (0 : LaurentPolynomial.BivariateLaurent R) u v k = 0 := by
  simp [bivarScalarForm_def, AddMonoidAlgebra.coeff_zero]

/-- Additivity of `bivarScalarForm` in the bivariate Laurent polynomial argument. -/
theorem bivarScalarForm_add (p q : LaurentPolynomial.BivariateLaurent R) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (p + q) u v k = bivarScalarForm p u v k + bivarScalarForm q u v k := by
  rw [bivarScalarForm_def, bivarScalarForm_def, bivarScalarForm_def, AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun s ↦ by simp [AddMonoidAlgebra.coeff_zero]) fun s a b ↦ ?_
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by ring

/-- Evaluation of `bivarScalarForm` on a scaled monomial `C (C c) * monomial R l m`. -/
theorem bivarScalarForm_C_C_mul_monomial (c : R) (l m : ℤ) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (LaurentPolynomial.C (LaurentPolynomial.C c) *
      LaurentPolynomial.monomial R l m) u v k = c * u (k + l) * v (k + m) := by
  rw [bivarScalarForm_def, LaurentPolynomial.monomial_def, ← mul_assoc, ← map_mul,
    ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp [AddMonoidAlgebra.coeff_zero]),
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

/-- Scalar homogeneity of `bivarScalarForm` in the bivariate Laurent polynomial argument. -/
theorem bivarScalarForm_smul (a : R) (p : LaurentPolynomial.BivariateLaurent R)
    (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (a • p) u v k = a * bivarScalarForm p u v k := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq =>
    rw [smul_add, bivarScalarForm_add, bivarScalarForm_add, hp, hq, mul_add]
  | C_C_mul_monomial l m c =>
    have hsmul : a • (LaurentPolynomial.C (LaurentPolynomial.C c) *
        LaurentPolynomial.monomial R l m) =
        LaurentPolynomial.C (LaurentPolynomial.C (a * c)) * LaurentPolynomial.monomial R l m := by
      rw [Algebra.smul_def]
      change LaurentPolynomial.C (LaurentPolynomial.C a) *
          (LaurentPolynomial.C (LaurentPolynomial.C c) * LaurentPolynomial.monomial R l m) =
        LaurentPolynomial.C (LaurentPolynomial.C (a * c)) * LaurentPolynomial.monomial R l m
      rw [← mul_assoc, ← map_mul, ← map_mul]
    rw [hsmul, bivarScalarForm_C_C_mul_monomial, bivarScalarForm_C_C_mul_monomial]
    ring

@[simp, grind =]
theorem bivarScalarForm_monomial (l m : ℤ) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (LaurentPolynomial.monomial R l m) u v k = u (k + l) * v (k + m) := by
  simpa using bivarScalarForm_C_C_mul_monomial (1 : R) l m u v k

@[simp, grind =]
theorem bivarScalarForm_C_C (c : R) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (LaurentPolynomial.C (LaurentPolynomial.C c)) u v k = c * u k * v k := by
  simpa using bivarScalarForm_C_C_mul_monomial c 0 0 u v k

@[simp]
theorem bivarScalarForm_one (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (1 : LaurentPolynomial.BivariateLaurent R) u v k = u k * v k := by
  simpa using bivarScalarForm_monomial (R := R) 0 0 u v k

/-- Swapping `x ↔ y` in `bivarScalarForm` swaps the two trajectory arguments `u` and `v`. -/
theorem bivarScalarForm_swapXY (p : LaurentPolynomial.BivariateLaurent R) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (LaurentPolynomial.swapXY p) u v k = bivarScalarForm p v u k := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq =>
    rw [map_add, bivarScalarForm_add, bivarScalarForm_add, hp, hq]
  | C_C_mul_monomial l m c =>
    rw [map_mul, LaurentPolynomial.swapXY_C_C, LaurentPolynomial.swapXY_monomial,
      bivarScalarForm_C_C_mul_monomial, bivarScalarForm_C_C_mul_monomial]
    ring

@[simp]
theorem bivarScalarForm_zero_left (p : LaurentPolynomial.BivariateLaurent R) (v : ℤ → R) (k : ℤ) :
    bivarScalarForm p 0 v k = 0 := by
  simp [bivarScalarForm_def]

@[simp]
theorem bivarScalarForm_zero_right (p : LaurentPolynomial.BivariateLaurent R)
    (u : ℤ → R) (k : ℤ) : bivarScalarForm p u 0 k = 0 := by
  simp [bivarScalarForm_def]

/-- Left additivity of `bivarScalarForm` in the first trajectory argument. -/
theorem bivarScalarForm_add_left (p : LaurentPolynomial.BivariateLaurent R)
    (u₁ u₂ v : ℤ → R) (k : ℤ) :
    bivarScalarForm p (u₁ + u₂) v k = bivarScalarForm p u₁ v k + bivarScalarForm p u₂ v k := by
  rw [bivarScalarForm_def, bivarScalarForm_def, bivarScalarForm_def, Finsupp.sum, Finsupp.sum,
    Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Right additivity of `bivarScalarForm` in the second trajectory argument. -/
theorem bivarScalarForm_add_right (p : LaurentPolynomial.BivariateLaurent R)
    (u v₁ v₂ : ℤ → R) (k : ℤ) :
    bivarScalarForm p u (v₁ + v₂) k = bivarScalarForm p u v₁ k + bivarScalarForm p u v₂ k := by
  rw [← bivarScalarForm_swapXY, bivarScalarForm_add_left, bivarScalarForm_swapXY,
    bivarScalarForm_swapXY]

/-- Left scalar homogeneity of `bivarScalarForm` in the first trajectory argument. -/
theorem bivarScalarForm_smul_left (p : LaurentPolynomial.BivariateLaurent R)
    (a : R) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm p (a • u) v k = a * bivarScalarForm p u v k := by
  rw [bivarScalarForm_def, bivarScalarForm_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Right scalar homogeneity of `bivarScalarForm` in the second trajectory argument. -/
theorem bivarScalarForm_smul_right (p : LaurentPolynomial.BivariateLaurent R)
    (a : R) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm p u (a • v) k = a * bivarScalarForm p u v k := by
  rw [← bivarScalarForm_swapXY, bivarScalarForm_smul_left, bivarScalarForm_swapXY]

private lemma bivarScalarForm_sum_left {α : Type*} (s : Finset α)
    (p : LaurentPolynomial.BivariateLaurent R) (u : α → ℤ → R) (v : ℤ → R) (k : ℤ) :
    bivarScalarForm p (fun t ↦ ∑ a ∈ s, u a t) v k = ∑ a ∈ s, bivarScalarForm p (u a) v k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Pi.zero_def] using bivarScalarForm_zero_left p v k
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ b ∈ insert a s, u b t) = u a + fun t ↦ ∑ b ∈ s, u b t := by
      ext t; simp [Finset.sum_insert ha]
    rw [hfun, bivarScalarForm_add_left, Finset.sum_insert ha, ih]

private lemma bivarScalarForm_sum_right {α : Type*} (s : Finset α)
    (p : LaurentPolynomial.BivariateLaurent R) (u : ℤ → R) (v : α → ℤ → R) (k : ℤ) :
    bivarScalarForm p u (fun t ↦ ∑ a ∈ s, v a t) k = ∑ a ∈ s, bivarScalarForm p u (v a) k := by
  rw [← bivarScalarForm_swapXY, bivarScalarForm_sum_left]
  exact Finset.sum_congr rfl fun a _ ↦ bivarScalarForm_swapXY p (v a) u k

private lemma bivarScalarForm_sum {α : Type*} (s : Finset α)
    (p : α → LaurentPolynomial.BivariateLaurent R) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (∑ a ∈ s, p a) u v k = ∑ a ∈ s, bivarScalarForm (p a) u v k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, bivarScalarForm_add, Finset.sum_insert ha, ih]

/-- Matrix bilinear differential form associated with `Φ : Matrix ι κ (BivariateLaurent R)`. -/
noncomputable def bilinearDiffForm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R))
    (w₁ : ℤ → (ι → R)) (w₂ : ℤ → (κ → R)) (k : ℤ) : R :=
  ∑ i : ι, ∑ j : κ, bivarScalarForm (Φ i j) (fun t ↦ w₁ t i) (fun t ↦ w₂ t j) k

/-- Definitional equation for `PaperLib.BehavioralControl.bilinearDiffForm`. -/
theorem bilinearDiffForm_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R))
    (w₁ : ℤ → (ι → R)) (w₂ : ℤ → (κ → R)) (k : ℤ) :
    bilinearDiffForm Φ w₁ w₂ k =
      ∑ i : ι, ∑ j : κ, bivarScalarForm (Φ i j) (fun t ↦ w₁ t i) (fun t ↦ w₂ t j) k := by rfl

@[simp]
theorem bilinearDiffForm_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w₁ : ℤ → (ι → R)) (w₂ : ℤ → (κ → R)) (k : ℤ) :
    bilinearDiffForm (0 : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) w₁ w₂ k = 0 := by
  simp [bilinearDiffForm_def]

@[simp]
theorem bilinearDiffForm_zero_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) (w₂ : ℤ → (κ → R)) (k : ℤ) :
    bilinearDiffForm Φ 0 w₂ k = 0 := by
  rw [bilinearDiffForm_def]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    bivarScalarForm_zero_left (Φ i j) (fun t ↦ w₂ t j) k

@[simp]
theorem bilinearDiffForm_zero_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) (w₁ : ℤ → (ι → R)) (k : ℤ) :
    bilinearDiffForm Φ w₁ 0 k = 0 := by
  rw [bilinearDiffForm_def]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    bivarScalarForm_zero_right (Φ i j) (fun t ↦ w₁ t i) k

/-- Left additivity of `bilinearDiffForm` in the first trajectory. -/
theorem bilinearDiffForm_add_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R))
    (w₁ w₁' : ℤ → (ι → R)) (w₂ : ℤ → (κ → R)) (k : ℤ) :
    bilinearDiffForm Φ (w₁ + w₁') w₂ k =
      bilinearDiffForm Φ w₁ w₂ k + bilinearDiffForm Φ w₁' w₂ k := by
  simp only [bilinearDiffForm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact bivarScalarForm_add_left (Φ i j) (fun t ↦ w₁ t i) (fun t ↦ w₁' t i) (fun t ↦ w₂ t j) k

/-- Right additivity of `bilinearDiffForm` in the second trajectory. -/
theorem bilinearDiffForm_add_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R))
    (w₁ : ℤ → (ι → R)) (w₂ w₂' : ℤ → (κ → R)) (k : ℤ) :
    bilinearDiffForm Φ w₁ (w₂ + w₂') k =
      bilinearDiffForm Φ w₁ w₂ k + bilinearDiffForm Φ w₁ w₂' k := by
  simp only [bilinearDiffForm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact bivarScalarForm_add_right (Φ i j) (fun t ↦ w₁ t i) (fun t ↦ w₂ t j) (fun t ↦ w₂' t j) k

/-- Left scalar homogeneity of `bilinearDiffForm` in the first trajectory. -/
theorem bilinearDiffForm_smul_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R))
    (a : R) (w₁ : ℤ → (ι → R)) (w₂ : ℤ → (κ → R)) (k : ℤ) :
    bilinearDiffForm Φ (a • w₁) w₂ k = a * bilinearDiffForm Φ w₁ w₂ k := by
  simp only [bilinearDiffForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact bivarScalarForm_smul_left (Φ i j) a (fun t ↦ w₁ t i) (fun t ↦ w₂ t j) k

/-- Right scalar homogeneity of `bilinearDiffForm` in the second trajectory. -/
theorem bilinearDiffForm_smul_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R))
    (a : R) (w₁ : ℤ → (ι → R)) (w₂ : ℤ → (κ → R)) (k : ℤ) :
    bilinearDiffForm Φ w₁ (a • w₂) k = a * bilinearDiffForm Φ w₁ w₂ k := by
  simp only [bilinearDiffForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact bivarScalarForm_smul_right (Φ i j) a (fun t ↦ w₁ t i) (fun t ↦ w₂ t j) k

/-- Evaluating the bilinear differential form of `bivarMatDual Φ` swaps the two trajectories. -/
theorem bilinearDiffForm_bivarMatDual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R))
    (w₁ : ℤ → (κ → R)) (w₂ : ℤ → (ι → R)) (k : ℤ) :
    bilinearDiffForm (bivarMatDual Φ) w₁ w₂ k = bilinearDiffForm Φ w₂ w₁ k := by
  rw [bilinearDiffForm_def, bilinearDiffForm_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bivarMatDual_apply, bivarScalarForm_swapXY]

/-- A symmetric bivariate matrix induces a symmetric bilinear differential form. -/
theorem IsSymmBivarMat.bilinearDiffForm_comm {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)} (hΦ : IsSymmBivarMat Φ)
    (w₁ w₂ : ℤ → (ι → R)) (k : ℤ) :
    bilinearDiffForm Φ w₁ w₂ k = bilinearDiffForm Φ w₂ w₁ k := by
  rw [← (isSymmBivarMat_iff Φ).mp hΦ, bilinearDiffForm_bivarMatDual, (isSymmBivarMat_iff Φ).mp hΦ]

/-- Quadratic differential form `Q_Φ(w)(k) = L_Φ(w, w)(k)` induced by a square bivariate Laurent
polynomial matrix `Φ`. -/
noncomputable def quadDiffForm {ι : Type*} [Fintype ι]
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) (w : ℤ → (ι → R)) (k : ℤ) : R :=
  bilinearDiffForm Φ w w k

/-- Definitional equation for `PaperLib.BehavioralControl.quadDiffForm`. -/
theorem quadDiffForm_def {ι : Type*} [Fintype ι]
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) (w : ℤ → (ι → R)) (k : ℤ) :
    quadDiffForm Φ w k = bilinearDiffForm Φ w w k := by rfl

@[simp]
theorem quadDiffForm_zero {ι : Type*} [Fintype ι] (w : ℤ → (ι → R)) (k : ℤ) :
    quadDiffForm (0 : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) w k = 0 := by
  exact bilinearDiffForm_zero w w k

/-- Additivity of `quadDiffForm` in the bivariate matrix argument. -/
theorem quadDiffForm_add {ι : Type*} [Fintype ι]
    (Φ Ψ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) (w : ℤ → (ι → R)) (k : ℤ) :
    quadDiffForm (Φ + Ψ) w k = quadDiffForm Φ w k + quadDiffForm Ψ w k := by
  simp only [quadDiffForm_def, bilinearDiffForm_def, Matrix.add_apply, bivarScalarForm_add,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `quadDiffForm` in the bivariate matrix argument. -/
theorem quadDiffForm_smul {ι : Type*} [Fintype ι] (c : R)
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) (w : ℤ → (ι → R)) (k : ℤ) :
    quadDiffForm (c • Φ) w k = c * quadDiffForm Φ w k := by
  simp only [quadDiffForm_def, bilinearDiffForm_def, Matrix.smul_apply, bivarScalarForm_smul,
    Finset.mul_sum]

@[simp]
theorem quadDiffForm_one {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℤ → (ι → R)) (k : ℤ) :
    quadDiffForm (1 : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) w k =
      ∑ i : ι, w k i * w k i := by
  rw [quadDiffForm_def, bilinearDiffForm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pointwise nonnegativity predicate for a quadratic differential form `Q_Φ`. -/
def IsNonnegQDF [LE R] {ι : Type*} [Fintype ι]
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) : Prop :=
  ∀ (w : ℤ → (ι → R)) (k : ℤ), 0 ≤ quadDiffForm Φ w k

/-- Definitional equation for `PaperLib.BehavioralControl.IsNonnegQDF`. -/
theorem isNonnegQDF_def [LE R] {ι : Type*} [Fintype ι]
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) :
    IsNonnegQDF Φ = ∀ (w : ℤ → (ι → R)) (k : ℤ), 0 ≤ quadDiffForm Φ w k := by rfl

/-- Characterization of `IsNonnegQDF`. -/
theorem isNonnegQDF_iff [LE R] {ι : Type*} [Fintype ι]
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) :
    IsNonnegQDF Φ ↔ ∀ (w : ℤ → (ι → R)) (k : ℤ), 0 ≤ quadDiffForm Φ w k := by rfl

end CommSemiring

/-- Over a linearly ordered commutative ring, the identity bivariate matrix defines a nonnegative
quadratic differential form. -/
theorem isNonnegQDF_one {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsNonnegQDF (1 : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) := by
  intro w k
  rw [quadDiffForm_one]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w k i)

end BivariateForms

/-! ### Pullback Along a Laurent Matrix Operator -/

section Pullback

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Ring homomorphism lifting univariate Laurent polynomials into the first variable `x` of
`BivariateLaurent R`. -/
noncomputable def liftVarX : R[T;T⁻¹] →+* LaurentPolynomial.BivariateLaurent R :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp LaurentPolynomial.C)
    (LaurentPolynomial.varXUnit R)

/-- Definitional equation for `PaperLib.BehavioralControl.liftVarX`. -/
theorem liftVarX_def :
    liftVarX R = LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp LaurentPolynomial.C)
      (LaurentPolynomial.varXUnit R) := by rfl

@[simp, grind =]
theorem liftVarX_C (c : R) :
    liftVarX R (LaurentPolynomial.C c) = LaurentPolynomial.C (LaurentPolynomial.C c) := by
  simp [liftVarX_def]

@[simp, grind =]
theorem liftVarX_T (k : ℤ) :
    liftVarX R (LaurentPolynomial.T k) = LaurentPolynomial.monomial R k 0 := by
  simp [liftVarX_def]

variable (R) in
/-- Ring homomorphism lifting univariate Laurent polynomials into the second variable `y` of
`BivariateLaurent R`. -/
noncomputable def liftVarY : R[T;T⁻¹] →+* LaurentPolynomial.BivariateLaurent R :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp LaurentPolynomial.C)
    (LaurentPolynomial.varYUnit R)

/-- Definitional equation for `PaperLib.BehavioralControl.liftVarY`. -/
theorem liftVarY_def :
    liftVarY R = LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp LaurentPolynomial.C)
      (LaurentPolynomial.varYUnit R) := by rfl

@[simp, grind =]
theorem liftVarY_C (c : R) :
    liftVarY R (LaurentPolynomial.C c) = LaurentPolynomial.C (LaurentPolynomial.C c) := by
  simp [liftVarY_def]

@[simp, grind =]
theorem liftVarY_T (k : ℤ) :
    liftVarY R (LaurentPolynomial.T k) = LaurentPolynomial.monomial R 0 k := by
  simp [liftVarY_def]

@[simp]
theorem swapXY_liftVarX (p : R[T;T⁻¹]) :
    LaurentPolynomial.swapXY (liftVarX R p) = liftVarY R p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T k c => simp

@[simp]
theorem swapXY_liftVarY (p : R[T;T⁻¹]) :
    LaurentPolynomial.swapXY (liftVarY R p) = liftVarX R p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T k c => simp

private lemma bivarScalarForm_mul_liftVarX_liftVarY
    (a b : R[T;T⁻¹]) (p : LaurentPolynomial.BivariateLaurent R) (u v : ℤ → R) (k : ℤ) :
    bivarScalarForm (liftVarX R a * p * liftVarY R b) u v k =
      bivarScalarForm p (laurentOp a u) (laurentOp b v) k := by
  induction a using LaurentPolynomial.induction_on' with
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add, add_mul, add_mul, bivarScalarForm_add, h₁, h₂, laurentOp_add,
      bivarScalarForm_add_left]
  | C_mul_T l₁ c₁ =>
    induction b using LaurentPolynomial.induction_on' with
    | add b₁ b₂ h₁ h₂ =>
      rw [map_add, mul_add, bivarScalarForm_add, h₁, h₂, laurentOp_add, bivarScalarForm_add_right]
    | C_mul_T m₁ c₂ =>
      induction p using LaurentPolynomial.bivariate_induction_on with
      | add p₁ p₂ h₁ h₂ =>
        rw [mul_add, add_mul, bivarScalarForm_add, bivarScalarForm_add, h₁, h₂]
      | C_C_mul_monomial l m s =>
        have hpoly :
            liftVarX R (LaurentPolynomial.C c₁ * LaurentPolynomial.T l₁) *
                (LaurentPolynomial.C (LaurentPolynomial.C s) * LaurentPolynomial.monomial R l m) *
                liftVarY R (LaurentPolynomial.C c₂ * LaurentPolynomial.T m₁) =
              LaurentPolynomial.C (LaurentPolynomial.C (c₁ * s * c₂)) *
                LaurentPolynomial.monomial R (l₁ + l) (m + m₁) := by
          rw [map_mul, liftVarX_C, liftVarX_T, map_mul, liftVarY_C, liftVarY_T]
          have hC : LaurentPolynomial.C (LaurentPolynomial.C c₁) *
              LaurentPolynomial.C (LaurentPolynomial.C s) *
              LaurentPolynomial.C (LaurentPolynomial.C c₂) =
              LaurentPolynomial.C (LaurentPolynomial.C (c₁ * s * c₂)) := by
            simp only [map_mul]
          have hM : LaurentPolynomial.monomial R l₁ 0 * LaurentPolynomial.monomial R l m *
              LaurentPolynomial.monomial R 0 m₁ =
              LaurentPolynomial.monomial R (l₁ + l) (m + m₁) := by
            simp only [LaurentPolynomial.monomial_mul_monomial, zero_add, add_zero]
          calc LaurentPolynomial.C (LaurentPolynomial.C c₁) * LaurentPolynomial.monomial R l₁ 0 *
                (LaurentPolynomial.C (LaurentPolynomial.C s) * LaurentPolynomial.monomial R l m) *
                (LaurentPolynomial.C (LaurentPolynomial.C c₂) * LaurentPolynomial.monomial R 0 m₁)
              = (LaurentPolynomial.C (LaurentPolynomial.C c₁) *
                  LaurentPolynomial.C (LaurentPolynomial.C s) *
                  LaurentPolynomial.C (LaurentPolynomial.C c₂)) *
                (LaurentPolynomial.monomial R l₁ 0 * LaurentPolynomial.monomial R l m *
                  LaurentPolynomial.monomial R 0 m₁) := by ring
            _ = LaurentPolynomial.C (LaurentPolynomial.C (c₁ * s * c₂)) *
                  LaurentPolynomial.monomial R (l₁ + l) (m + m₁) := by rw [hC, hM]
        rw [hpoly, bivarScalarForm_C_C_mul_monomial, bivarScalarForm_C_C_mul_monomial]
        simp only [laurentOp_mul, laurentOp_C, laurentOp_T, Pi.smul_apply, smul_eq_mul,
          seqShift_apply]
        rw [show k + (l₁ + l) = k + l + l₁ by ring, show k + (m + m₁) = k + m + m₁ by ring]
        ring

/-- Congruence pullback `M(x)ᵀ Φ(x, y) M(y)` of a bivariate Laurent matrix `Φ` along a univariate
Laurent matrix operator `M`. -/
noncomputable def pullbackBivarMat {ι μ : Type*} [Fintype ι] (M : Matrix ι μ R[T;T⁻¹])
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) :
    Matrix μ μ (LaurentPolynomial.BivariateLaurent R) :=
  (M.map (liftVarX R))ᵀ * Φ * (M.map (liftVarY R))

/-- Definitional equation for `PaperLib.BehavioralControl.pullbackBivarMat`. -/
theorem pullbackBivarMat_def {ι μ : Type*} [Fintype ι] (M : Matrix ι μ R[T;T⁻¹])
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) :
    pullbackBivarMat M Φ = (M.map (liftVarX R))ᵀ * Φ * (M.map (liftVarY R)) := by rfl

/-- `bivarMatDual` commutes with congruence pullback `pullbackBivarMat`. -/
theorem bivarMatDual_pullbackBivarMat {ι μ : Type*} [Fintype ι] (M : Matrix ι μ R[T;T⁻¹])
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) :
    bivarMatDual (pullbackBivarMat M Φ) = pullbackBivarMat M (bivarMatDual Φ) := by
  rw [pullbackBivarMat_def, pullbackBivarMat_def, bivarMatDual_mul, bivarMatDual_mul,
    Matrix.mul_assoc]
  have hY : bivarMatDual (M.map (liftVarY R)) = (M.map (liftVarX R))ᵀ := by
    ext j i; simp
  have hX : bivarMatDual (M.map (liftVarX R))ᵀ = M.map (liftVarY R) := by
    ext i j; simp
  rw [hY, hX]

/-- Pullback along any Laurent matrix operator preserves bivariate symmetry. -/
theorem IsSymmBivarMat.pullback {ι μ : Type*} [Fintype ι] (M : Matrix ι μ R[T;T⁻¹])
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)} (hΦ : IsSymmBivarMat Φ) :
    IsSymmBivarMat (pullbackBivarMat M Φ) := by
  rw [isSymmBivarMat_iff, bivarMatDual_pullbackBivarMat, (isSymmBivarMat_iff Φ).mp hΦ]

/-- Bilinear differential form pullback identity: evaluating `pullbackBivarMat M Φ` on latent
trajectories `l₁, l₂` equals evaluating `Φ` on `laurentMatrixOp M l₁` and
`laurentMatrixOp M l₂`. -/
theorem bilinearDiffForm_pullbackBivarMat {ι μ : Type*} [Fintype ι] [Fintype μ]
    (M : Matrix ι μ R[T;T⁻¹]) (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R))
    (l₁ l₂ : ℤ → (μ → R)) (k : ℤ) :
    bilinearDiffForm (pullbackBivarMat M Φ) l₁ l₂ k =
      bilinearDiffForm Φ (laurentMatrixOp M l₁) (laurentMatrixOp M l₂) k := by
  rw [bilinearDiffForm_def, bilinearDiffForm_def, pullbackBivarMat_def]
  have hEntry (a b : μ) :
      (((M.map (liftVarX R))ᵀ * Φ * M.map (liftVarY R)) a b) =
        ∑ i : ι, ∑ j : ι, liftVarX R (M i a) * Φ i j * liftVarY R (M j b) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    exact Finset.sum_comm
  let f : μ → μ → ι → ι → R := fun a b i j ↦
    bivarScalarForm (Φ i j) (laurentOp (M i a) (fun t ↦ l₁ t a))
      (laurentOp (M j b) (fun t ↦ l₂ t b)) k
  have hswap :
      (∑ a : μ, ∑ b : μ, ∑ i : ι, ∑ j : ι, f a b i j) =
        ∑ i : ι, ∑ j : ι, ∑ a : μ, ∑ b : μ, f a b i j := by
    calc ∑ a : μ, ∑ b : μ, ∑ i : ι, ∑ j : ι, f a b i j
        = ∑ a : μ, ∑ i : ι, ∑ b : μ, ∑ j : ι, f a b i j :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ i : ι, ∑ a : μ, ∑ b : μ, ∑ j : ι, f a b i j := Finset.sum_comm
      _ = ∑ i : ι, ∑ a : μ, ∑ j : ι, ∑ b : μ, f a b i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, ∑ a : μ, ∑ b : μ, f a b i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  calc ∑ a : μ, ∑ b : μ,
        bivarScalarForm (((M.map (liftVarX R))ᵀ * Φ * M.map (liftVarY R)) a b)
          (fun t ↦ l₁ t a) (fun t ↦ l₂ t b) k
      = ∑ a : μ, ∑ b : μ, ∑ i : ι, ∑ j : ι, f a b i j := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hEntry a b, bivarScalarForm_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [bivarScalarForm_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact bivarScalarForm_mul_liftVarX_liftVarY (M i a) (M j b) (Φ i j) _ _ k
    _ = ∑ i : ι, ∑ j : ι, ∑ a : μ, ∑ b : μ, f a b i j := hswap
    _ = ∑ i : ι, ∑ j : ι,
          bivarScalarForm (Φ i j) (fun t ↦ laurentMatrixOp M l₁ t i)
            (fun t ↦ laurentMatrixOp M l₂ t j) k := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [laurentMatrixOp_apply, f]
        rw [bivarScalarForm_sum_left]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [bivarScalarForm_sum_right]

/-- Quadratic differential form pullback identity:
`quadDiffForm (pullbackBivarMat M Φ) l k = quadDiffForm Φ (laurentMatrixOp M l) k`. -/
theorem quadDiffForm_pullbackBivarMat {ι μ : Type*} [Fintype ι] [Fintype μ]
    (M : Matrix ι μ R[T;T⁻¹]) (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R))
    (l : ℤ → (μ → R)) (k : ℤ) :
    quadDiffForm (pullbackBivarMat M Φ) l k = quadDiffForm Φ (laurentMatrixOp M l) k := by
  exact bilinearDiffForm_pullbackBivarMat M Φ l l k

/-- Pullback along any Laurent matrix operator preserves pointwise QDF nonnegativity. -/
theorem IsNonnegQDF.pullback [LE R] {ι μ : Type*} [Fintype ι] [Fintype μ]
    (M : Matrix ι μ R[T;T⁻¹]) {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)}
    (hΦ : IsNonnegQDF Φ) : IsNonnegQDF (pullbackBivarMat M Φ) := by
  intro l k
  rw [quadDiffForm_pullbackBivarMat]
  exact hΦ (laurentMatrixOp M l) k

end Pullback

/-! ### Diagonal Specialization $\phi(\sigma^{-1}, \sigma)$ -/

section DiagonalSpecialization

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Diagonal specialization homomorphism `BivariateLaurent R →+* R[T;T⁻¹]` sending `x ↦ T⁻¹` and
`y ↦ T`. -/
noncomputable def diagEval : LaurentPolynomial.BivariateLaurent R →+* R[T;T⁻¹] :=
  LaurentPolynomial.evalTwo LaurentPolynomial.C (LaurentPolynomial.genericUnit R)⁻¹
    (LaurentPolynomial.genericUnit R)

/-- Definitional equation for `PaperLib.BehavioralControl.diagEval`. -/
theorem diagEval_def :
    diagEval R = LaurentPolynomial.evalTwo LaurentPolynomial.C (LaurentPolynomial.genericUnit R)⁻¹
      (LaurentPolynomial.genericUnit R) := by rfl

@[simp, grind =]
theorem diagEval_C_C (c : R) :
    diagEval R (LaurentPolynomial.C (LaurentPolynomial.C c)) = LaurentPolynomial.C c := by
  simp [diagEval_def]

@[simp, grind =]
theorem diagEval_varX : diagEval R (LaurentPolynomial.varX R) = LaurentPolynomial.T (-1) := by
  simp [diagEval_def]

@[simp, grind =]
theorem diagEval_varY : diagEval R (LaurentPolynomial.varY R) = LaurentPolynomial.T 1 := by
  simp [diagEval_def]

@[simp, grind =]
theorem diagEval_monomial (l m : ℤ) :
    diagEval R (LaurentPolynomial.monomial R l m) = LaurentPolynomial.T (m - l) := by
  rw [diagEval_def, LaurentPolynomial.evalTwo_monomial, inv_zpow',
    LaurentPolynomial.genericUnit_zpow_val, LaurentPolynomial.genericUnit_zpow_val,
    ← LaurentPolynomial.T_add, neg_add_eq_sub]

/-- Diagonal specialization intertwines `swapXY` with the univariate involution `invert`. -/
theorem diagEval_swapXY (p : LaurentPolynomial.BivariateLaurent R) :
    diagEval R (LaurentPolynomial.swapXY p) = LaurentPolynomial.invert (diagEval R p) := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp [hp, hq]
  | C_C_mul_monomial l m c => simp [neg_sub]

/-- Diagonal specialization sends `liftVarX R p` to `invert p`. -/
theorem diagEval_liftVarX (p : R[T;T⁻¹]) :
    diagEval R (liftVarX R p) = LaurentPolynomial.invert p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T k c => simp

/-- Diagonal specialization is a left inverse to `liftVarY R`. -/
theorem diagEval_liftVarY (p : R[T;T⁻¹]) : diagEval R (liftVarY R p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T k c => simp

/-- Entrywise diagonal specialization `Φ(T⁻¹, T)` of a bivariate Laurent polynomial matrix. -/
noncomputable def diagLaurentMat {ι κ : Type*}
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) : Matrix ι κ R[T;T⁻¹] :=
  Φ.map (diagEval R)

/-- Definitional equation for `PaperLib.BehavioralControl.diagLaurentMat`. -/
theorem diagLaurentMat_def {ι κ : Type*}
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) :
    diagLaurentMat Φ = Φ.map (diagEval R) := by rfl

@[simp, grind =]
theorem diagLaurentMat_apply {ι κ : Type*}
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) (i : ι) (j : κ) :
    diagLaurentMat Φ i j = diagEval R (Φ i j) := by rfl

@[simp]
theorem diagLaurentMat_one {ι : Type*} [DecidableEq ι] :
    diagLaurentMat (1 : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `diagLaurentMat` intertwines `bivarMatDual` with the univariate reciprocal adjoint
`laurentAdjointMat`. -/
theorem laurentAdjointMat_diagLaurentMat {ι κ : Type*}
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent R)) :
    laurentAdjointMat (diagLaurentMat Φ) = diagLaurentMat (bivarMatDual Φ) := by
  ext j i
  simp [laurentAdjointMat_apply, diagLaurentMat_apply, bivarMatDual_apply, diagEval_swapXY]

/-- Diagonal specialization converts `pullbackBivarMat M Φ` into the univariate congruence
`laurentAdjointMat M * diagLaurentMat Φ * M`. -/
theorem diagLaurentMat_pullbackBivarMat {ι μ : Type*} [Fintype ι]
    (M : Matrix ι μ R[T;T⁻¹]) (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent R)) :
    diagLaurentMat (pullbackBivarMat M Φ) = laurentAdjointMat M * diagLaurentMat Φ * M := by
  rw [diagLaurentMat_def, pullbackBivarMat_def, Matrix.map_mul, Matrix.map_mul]
  have hX : (M.map (liftVarX R))ᵀ.map (diagEval R) = laurentAdjointMat M := by
    ext j i
    simp [laurentAdjointMat_apply, diagEval_liftVarX]
  have hY : (M.map (liftVarY R)).map (diagEval R) = M := by
    ext i j
    simp [diagEval_liftVarY]
  rw [hX, hY, ← diagLaurentMat_def]

end CommSemiring

end DiagonalSpecialization

/-! ### $\ell^2$ Quadratic Cost Functional, Calculus, and Convexity -/

section L2QuadraticCost

private lemma laurentScalarCLM_C_mul_T_apply (c : ℝ) (k : ℤ)
    (y : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℤ) :
    laurentScalarCLM (LaurentPolynomial.C c * LaurentPolynomial.T k) y t = c * y (t + k) := by
  rw [laurentScalarCLM_apply, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _)]

private lemma laurentScalarCLM_T_apply (k : ℤ) (y : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℤ) :
    laurentScalarCLM (LaurentPolynomial.T k) y t = y (t + k) := by
  simpa using laurentScalarCLM_C_mul_T_apply 1 k y t

private lemma summable_bivarScalarForm_l2 (p : LaurentPolynomial.BivariateLaurent ℝ)
    (x y : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable (bivarScalarForm p (fun t ↦ x t) (fun t ↦ y t)) := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq =>
    have heq : bivarScalarForm (p + q) (fun t ↦ x t) (fun t ↦ y t) =
        bivarScalarForm p (fun t ↦ x t) (fun t ↦ y t) +
          bivarScalarForm q (fun t ↦ x t) (fun t ↦ y t) := by
      ext k; exact bivarScalarForm_add p q _ _ k
    rw [heq]
    exact hp.add hq
  | C_C_mul_monomial l m c =>
    have heq : bivarScalarForm (LaurentPolynomial.C (LaurentPolynomial.C c) *
        LaurentPolynomial.monomial ℝ l m) (fun t ↦ x t) (fun t ↦ y t) =
        fun k ↦ c * ⟪laurentScalarCLM (LaurentPolynomial.T l) x k,
          laurentScalarCLM (LaurentPolynomial.T m) y k⟫_ℝ := by
      ext k
      rw [bivarScalarForm_C_C_mul_monomial, laurentScalarCLM_T_apply, laurentScalarCLM_T_apply,
        RCLike.inner_apply, RCLike.conj_to_real]
      ring
    rw [heq]
    exact (lp.summable_inner (laurentScalarCLM (LaurentPolynomial.T l) x)
      (laurentScalarCLM (LaurentPolynomial.T m) y)).mul_left c

private lemma tsum_bivarScalarForm_eq_inner (p : LaurentPolynomial.BivariateLaurent ℝ)
    (x y : lp (fun _ : ℤ ↦ ℝ) 2) :
    ∑' k : ℤ, bivarScalarForm p (fun t ↦ x t) (fun t ↦ y t) k =
      ⟪x, laurentScalarCLM (diagEval ℝ p) y⟫_ℝ := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq =>
    simp_rw [bivarScalarForm_add]
    rw [Summable.tsum_add (summable_bivarScalarForm_l2 p x y)
      (summable_bivarScalarForm_l2 q x y), hp, hq, map_add, laurentScalarCLM_add,
      add_apply, inner_add_right]
  | C_C_mul_monomial l m c =>
    simp_rw [bivarScalarForm_C_C_mul_monomial]
    rw [map_mul, diagEval_C_C, diagEval_monomial, lp.inner_eq_tsum]
    refine ((Equiv.subRight l).tsum_eq fun k ↦ c * x (k + l) * y (k + m)).symm.trans ?_
    refine tsum_congr fun k ↦ ?_
    rw [Equiv.subRight_apply, sub_add_cancel, laurentScalarCLM_C_mul_T_apply, RCLike.inner_apply,
      RCLike.conj_to_real, show k - l + m = k + (m - l) by ring]
    ring

/-- The $\ell^2$ quadratic cost functional `J_Φ(w) = ∑'_{k ∈ ℤ} Q_Φ(w)(k)` on `L2Seq ι`. -/
noncomputable def qdfCost {ι : Type*} [Fintype ι]
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)) (w : L2Seq ι) : ℝ :=
  ∑' k : ℤ, quadDiffForm Φ (fun t i ↦ (w t).ofLp i) k

/-- Definitional equation for `PaperLib.BehavioralControl.qdfCost`. -/
theorem qdfCost_def {ι : Type*} [Fintype ι]
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)) (w : L2Seq ι) :
    qdfCost Φ w = ∑' k : ℤ, quadDiffForm Φ (fun t i ↦ (w t).ofLp i) k := by rfl

/-- The time series of pointwise bilinear differential form values is summable on `L2Seq`. -/
theorem summable_bilinearDiffForm_l2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent ℝ)) (w₁ : L2Seq ι) (w₂ : L2Seq κ) :
    Summable (bilinearDiffForm Φ (fun t i ↦ (w₁ t).ofLp i) (fun t j ↦ (w₂ t).ofLp j)) := by
  have heq : bilinearDiffForm Φ (fun t i ↦ (w₁ t).ofLp i) (fun t j ↦ (w₂ t).ofLp j) =
      fun k ↦ ∑ i : ι, ∑ j : κ,
        bivarScalarForm (Φ i j) (fun t ↦ coordLift i w₁ t) (fun t ↦ coordLift j w₂ t) k := by
    ext k
    simp [bilinearDiffForm_def, coordLift_apply]
  rw [heq]
  exact summable_sum fun i _ ↦ summable_sum fun j _ ↦
    summable_bivarScalarForm_l2 (Φ i j) (coordLift i w₁) (coordLift j w₂)

/-- Inner-product representation of the summed bilinear differential form via the diagonal
Laurent operator `laurentMatrixCLM (diagLaurentMat Φ)`. -/
theorem tsum_bilinearDiffForm_eq_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ (LaurentPolynomial.BivariateLaurent ℝ)) (w₁ : L2Seq ι) (w₂ : L2Seq κ) :
    ∑' k : ℤ, bilinearDiffForm Φ (fun t i ↦ (w₁ t).ofLp i) (fun t j ↦ (w₂ t).ofLp j) k =
      ⟪w₁, laurentMatrixCLM (diagLaurentMat Φ) w₂⟫_ℝ := by
  have hstep :
      ∑' k : ℤ, bilinearDiffForm Φ (fun t i ↦ (w₁ t).ofLp i) (fun t j ↦ (w₂ t).ofLp j) k =
        ∑ i : ι, ∑ j : κ,
          ∑' k : ℤ, bivarScalarForm (Φ i j) (fun t ↦ coordLift i w₁ t)
            (fun t ↦ coordLift j w₂ t) k := by
    have hfun :
        (fun k : ℤ ↦ bilinearDiffForm Φ (fun t i ↦ (w₁ t).ofLp i) (fun t j ↦ (w₂ t).ofLp j) k) =
        fun k : ℤ ↦ ∑ i : ι, ∑ j : κ,
          bivarScalarForm (Φ i j) (fun t ↦ coordLift i w₁ t) (fun t ↦ coordLift j w₂ t) k := by
      ext k
      simp [bilinearDiffForm_def, coordLift_apply]
    rw [hfun, Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦
      summable_bivarScalarForm_l2 (Φ i j) (coordLift i w₁) (coordLift j w₂)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Summable.tsum_finsetSum fun j _ ↦
      summable_bivarScalarForm_l2 (Φ i j) (coordLift i w₁) (coordLift j w₂)
  rw [hstep, laurentMatrixCLM_def, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_bivarScalarForm_eq_inner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, diagLaurentMat_apply, coordEmbed_def,
    ContinuousLinearMap.adjoint_inner_right]

/-- Inner-product representation `qdfCost Φ w = ⟪w, laurentMatrixCLM (diagLaurentMat Φ) w⟫_ℝ`. -/
theorem qdfCost_eq_inner {ι : Type*} [Fintype ι]
    (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)) (w : L2Seq ι) :
    qdfCost Φ w = ⟪w, laurentMatrixCLM (diagLaurentMat Φ) w⟫_ℝ := by
  exact tsum_bilinearDiffForm_eq_inner Φ w w

/-- The identity bivariate matrix induces the squared $\ell^2$ norm cost `‖w‖ ^ 2`. -/
theorem qdfCost_one_eq_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (w : L2Seq ι) :
    qdfCost (1 : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)) w = ‖w‖ ^ 2 := by
  rw [qdfCost_eq_inner, diagLaurentMat_one, laurentMatrixCLM_one, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- Pullback identity for the $\ell^2$ quadratic cost functional `qdfCost`. -/
theorem qdfCost_pullback {ι μ : Type*} [Fintype ι] [Fintype μ]
    (M : Matrix ι μ ℝ[T;T⁻¹]) (Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ))
    (l : L2Seq μ) :
    qdfCost (pullbackBivarMat M Φ) l = qdfCost Φ (laurentMatrixCLM M l) := by
  rw [qdfCost_eq_inner, qdfCost_eq_inner, diagLaurentMat_pullbackBivarMat,
    laurentMatrixCLM_mul, laurentMatrixCLM_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← adjoint_laurentMatrixCLM,
    ContinuousLinearMap.adjoint_inner_right]

/-- The diagonal Laurent operator of a symmetric bivariate matrix is self-adjoint on `L2Seq ι`. -/
theorem isSelfAdjoint_laurentMatrixCLM_diagLaurentMat {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)} (hΦ : IsSymmBivarMat Φ) :
    IsSelfAdjoint (laurentMatrixCLM (diagLaurentMat Φ)) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_laurentMatrixCLM,
    laurentAdjointMat_diagLaurentMat, (isSymmBivarMat_iff Φ).mp hΦ]

/-- Pointwise nonnegativity of `Q_Φ` implies nonnegativity of the $\ell^2$ cost `qdfCost Φ`. -/
theorem qdfCost_nonneg_of_isNonnegQDF {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)} (hnn : IsNonnegQDF Φ) (w : L2Seq ι) :
    0 ≤ qdfCost Φ w := by
  rw [qdfCost_def]
  exact tsum_nonneg fun k ↦ (isNonnegQDF_iff Φ).mp hnn _ k

/-- Exact second-order Taylor expansion of `qdfCost Φ` for a symmetric bivariate matrix `Φ`. -/
theorem qdfCost_add {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)} (hΦ : IsSymmBivarMat Φ)
    (w h : L2Seq ι) :
    qdfCost Φ (w + h) =
      qdfCost Φ w + ⟪(2 : ℝ) • laurentMatrixCLM (diagLaurentMat Φ) w, h⟫_ℝ + qdfCost Φ h := by
  let A := laurentMatrixCLM (diagLaurentMat Φ)
  have hAdj : A.adjoint = A := by
    have hsa := isSelfAdjoint_laurentMatrixCLM_diagLaurentMat hΦ
    rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at hsa
  have hcross : ⟪w, A h⟫_ℝ = ⟪A w, h⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
  rw [qdfCost_eq_inner, qdfCost_eq_inner, qdfCost_eq_inner]
  change ⟪w + h, A (w + h)⟫_ℝ = ⟪w, A w⟫_ℝ + ⟪(2 : ℝ) • A w, h⟫_ℝ + ⟪h, A h⟫_ℝ
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross,
    real_inner_comm (A w) h, inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

/-- Fréchet differentiability of `qdfCost Φ` at every `w : L2Seq ι` for symmetric `Φ`, with
gradient `(2 : ℝ) • laurentMatrixCLM (diagLaurentMat Φ) w`. -/
theorem hasFDerivAt_qdfCost {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)} (hΦ : IsSymmBivarMat Φ)
    (w : L2Seq ι) :
    HasFDerivAt (qdfCost Φ)
      (InnerProductSpace.toDual ℝ (L2Seq ι)
        ((2 : ℝ) • laurentMatrixCLM (diagLaurentMat Φ) w)) w := by
  let A := laurentMatrixCLM (diagLaurentMat Φ)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.mpr
    ⟨c / (‖A‖ + 1), div_pos hc (by positivity), fun h hh ↦ ?_⟩
  have hh_norm : ‖h‖ < c / (‖A‖ + 1) := by simpa [dist_zero_right] using hh
  have hdiff : qdfCost Φ (w + h) - qdfCost Φ w -
      InnerProductSpace.toDual ℝ (L2Seq ι) ((2 : ℝ) • A w) h = ⟪h, A h⟫_ℝ := by
    rw [qdfCost_add hΦ w h, InnerProductSpace.toDual_apply_apply, qdfCost_eq_inner Φ h]
    change (qdfCost Φ w + ⟪(2 : ℝ) • A w, h⟫_ℝ + ⟪h, A h⟫_ℝ) - qdfCost Φ w -
      ⟪(2 : ℝ) • A w, h⟫_ℝ = ⟪h, A h⟫_ℝ
    ring
  rw [hdiff]
  have h1 : ‖⟪h, A h⟫_ℝ‖ ≤ ‖h‖ * (‖A‖ * ‖h‖) :=
    (norm_inner_le_norm h (A h)).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm h) (norm_nonneg h))
  have h2 : ‖A‖ * ‖h‖ ≤ c := by
    have ha1 : ‖A‖ * ‖h‖ ≤ (‖A‖ + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
    have ha2 : (‖A‖ + 1) * ‖h‖ ≤ (‖A‖ + 1) * (c / (‖A‖ + 1)) :=
      mul_le_mul_of_nonneg_left hh_norm.le (by positivity)
    rw [mul_div_cancel₀ c (by positivity)] at ha2
    exact ha1.trans ha2
  calc ‖⟪h, A h⟫_ℝ‖
      ≤ ‖h‖ * (‖A‖ * ‖h‖) := h1
    _ = (‖A‖ * ‖h‖) * ‖h‖ := mul_comm _ _
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)

/-- Gâteaux differentiability of `qdfCost Φ` at every `w : L2Seq ι` for symmetric `Φ`. -/
theorem hasGateauxDerivAt_qdfCost {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)} (hΦ : IsSymmBivarMat Φ)
    (w : L2Seq ι) :
    HasGateauxDerivAt (qdfCost Φ)
      (InnerProductSpace.toDual ℝ (L2Seq ι) ((2 : ℝ) • laurentMatrixCLM (diagLaurentMat Φ) w)) w :=
  (hasFDerivAt_qdfCost hΦ w).hasGateauxDerivAt

/-- Global convexity of `qdfCost Φ` on `L2Seq ι` whenever `Φ` is symmetric and `qdfCost Φ` is
nonnegative on `L2Seq ι`. -/
theorem convexOn_qdfCost_of_nonneg {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)}
    (hΦ : IsSymmBivarMat Φ) (hnn : ∀ w : L2Seq ι, 0 ≤ qdfCost Φ w) :
    ConvexOn ℝ Set.univ (qdfCost Φ) := by
  rw [convex_univ.convexOn_iff_forall_hasGateauxDerivWithinAt_le
    (fun z _ ↦ (hasGateauxDerivAt_qdfCost hΦ z).hasGateauxDerivWithinAt Set.univ)]
  intro x _ y _
  have hadd := qdfCost_add hΦ x (y - x)
  rw [add_sub_cancel] at hadd
  rw [InnerProductSpace.toDual_apply_apply]
  linarith [hnn (y - x)]

/-- Global convexity of `qdfCost Φ` on `L2Seq ι` whenever `Φ` is symmetric and pointwise
nonnegative. -/
theorem convexOn_qdfCost {ι : Type*} [Fintype ι]
    {Φ : Matrix ι ι (LaurentPolynomial.BivariateLaurent ℝ)}
    (hΦ : IsSymmBivarMat Φ) (hnn : IsNonnegQDF Φ) :
    ConvexOn ℝ Set.univ (qdfCost Φ) :=
  convexOn_qdfCost_of_nonneg hΦ (qdfCost_nonneg_of_isNonnegQDF hnn)

end L2QuadraticCost

/-! ### Nontrivial Positive and Negative Witnesses over `ℝ` -/

section Witnesses

/-- Positive and negative `IsSymmBivarMat` witnesses on the nontrivial bivariate Laurent matrix
ring `Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ)`. -/
private theorem exists_nontrivial_isSymmBivarMat_witnesses :
    ∃ Φ_sym Φ_nonsym : Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ),
      Nontrivial (Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ)) ∧
      IsSymmBivarMat Φ_sym ∧ ¬ IsSymmBivarMat Φ_nonsym := by
  let Φ_sym : Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ) :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then LaurentPolynomial.varX ℝ
      else if i = 1 ∧ j = 0 then LaurentPolynomial.varY ℝ
      else 1
  let Φ_nonsym : Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then LaurentPolynomial.varX ℝ else 0
  have hsym : IsSymmBivarMat Φ_sym := by
    rw [isSymmBivarMat_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Φ_sym]
  have hnonsym : ¬ IsSymmBivarMat Φ_nonsym := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ) ↦
      M 0 0) ((isSymmBivarMat_iff Φ_nonsym).mp h)
    simp only [bivarMatDual_apply, Matrix.of_apply, and_self, ↓reduceIte,
      LaurentPolynomial.swapXY_varX, Φ_nonsym] at h00
    exact LaurentPolynomial.varX_ne_varY h00.symm
  exact ⟨Φ_sym, Φ_nonsym, inferInstance, hsym, hnonsym⟩

/-- Positive and negative `IsNonnegQDF` witnesses on the nontrivial bivariate Laurent matrix ring
`Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ)`. -/
private theorem exists_nontrivial_isNonnegQDF_witnesses :
    ∃ Φ_pos Φ_neg : Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ),
      Nontrivial (Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ)) ∧
      IsNonnegQDF Φ_pos ∧ ¬ IsNonnegQDF Φ_neg := by
  let Φ_pos : Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ) := 1
  let Φ_neg : Matrix (Fin 2) (Fin 2) (LaurentPolynomial.BivariateLaurent ℝ) :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then LaurentPolynomial.C (LaurentPolynomial.C (-1 : ℝ)) else 0
  have hneg : ¬ IsNonnegQDF Φ_neg := by
    intro h
    have hval := h (fun _ _ ↦ (1 : ℝ)) 0
    have hcalc : quadDiffForm Φ_neg (fun _ _ ↦ (1 : ℝ)) 0 = -1 := by
      rw [quadDiffForm_def, bilinearDiffForm_def, Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single (0 : Fin 2)]
        · have h00 : Φ_neg 0 0 = LaurentPolynomial.C (LaurentPolynomial.C (-1 : ℝ)) := by
            simp [Φ_neg]
          rw [h00, bivarScalarForm_C_C]
          ring
        · intro j _ hj
          have h0j : Φ_neg 0 j = 0 := by simp [Φ_neg, hj]
          rw [h0j, bivarScalarForm_zero]
        · intro h0; exact absurd (Finset.mem_univ (0 : Fin 2)) h0
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hij : Φ_neg i j = 0 := by simp [Φ_neg, hi]
        rw [hij, bivarScalarForm_zero]
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin 2)) h0
    linarith
  exact ⟨Φ_pos, Φ_neg, inferInstance, isNonnegQDF_one, hneg⟩

end Witnesses

end PaperLib.BehavioralControl
