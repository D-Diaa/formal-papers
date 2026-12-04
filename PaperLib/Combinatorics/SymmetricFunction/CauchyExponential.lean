/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.SchurImmanant
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Matrix Schur Evaluation and the Cauchy Exponential Expansion

This module defines the matrix Schur polynomial evaluation `Matrix.schurEval` on square matrices
of arbitrary size via the Okounkov--Olshanski immanant sum
`s_μ(A) = (m!)⁻¹ ∑_{I : Fin m → Fin N} Imm^μ(A_I)`, establishes its functoriality, similarity
invariance, continuity, vanishing beyond row-count `N`, and proves the Cauchy exponential identity
`exp(tr A) = ∑_{m=0}^∞ ∑_{μ ⊢ m} d_μ s_μ(A)` where `d_μ = f^μ / m! = (∏_{c ∈ μ} h_μ(c))⁻¹`.

## Main declarations

* `YoungDiagram.hookProd`, `YoungDiagram.plancherelLinearWeight`,
  `YoungDiagram.plancherelLinearWeight_eq_inv_hookProd`: the normalized linear Plancherel weight
  `d_μ = f^μ / |μ|! = (∏_{c ∈ μ} h_μ(c))⁻¹`.
* `Matrix.schurEval`, `Matrix.schurEval_def`, `Matrix.schurEval_partition_zero`,
  `Matrix.schurEval_diagonal`, `Matrix.schurEval_conj`, `Matrix.schurEval_conj_units`,
  `Matrix.schurEval_transpose`, `Matrix.schurEval_smul`, `Matrix.schurEval_map`,
  `Matrix.schurEval_one`, `Matrix.schurEval_zeroMatrix`, `Matrix.schurEval_of_isHermitian`,
  `Matrix.continuous_schurEval`, `Matrix.schurEval_eq_zero_of_lt_colLen`: definition and
  algebraic/spectral/analytic properties of matrix Schur evaluation.
* `Matrix.sum_standardCount_div_factorial_mul_schurEval`,
  `Matrix.sum_plancherelLinearWeight_mul_schurEval`,
  `Matrix.sum_complex_plancherelLinearWeight_mul_schurEval`,
  `Matrix.complex_exp_trace_eq_tsum_schur`:
  the degree-`m` identity `∑_{μ ⊢ m} d_μ s_μ(A) = (tr A)^m / m!` and the Cauchy exponential
  series `exp(tr A) = ∑' m, ∑ μ : m.Partition, d_μ s_μ(A)` for every `A : Matrix (Fin N) (Fin N) ℂ`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators Nat

namespace YoungDiagram

/-- The product of all hook lengths of a Young diagram `μ`:
$\prod_{c \in \mu} h_\mu(c)$. -/
def hookProd (μ : YoungDiagram) : ℕ :=
  ∏ c ∈ μ.cells, μ.hookLength c

theorem hookProd_def (μ : YoungDiagram) :
    μ.hookProd = ∏ c ∈ μ.cells, μ.hookLength c := rfl

theorem hookProd_pos (μ : YoungDiagram) : 0 < μ.hookProd :=
  μ.prod_hookLength_pos

/-- The linear Plancherel specialization weight $d_\mu = s_\mu\{\delta_{k,1}\} = f^\mu / |\mu|!$. -/
noncomputable def plancherelLinearWeight (μ : YoungDiagram) : ℝ :=
  (TauCeti.standardCount μ : ℝ) / ((μ.card)! : ℝ)

theorem plancherelLinearWeight_def (μ : YoungDiagram) :
    μ.plancherelLinearWeight = (TauCeti.standardCount μ : ℝ) / ((μ.card)! : ℝ) := rfl

theorem plancherelLinearWeight_pos (μ : YoungDiagram) : 0 < μ.plancherelLinearWeight := by
  have hf : (0 : ℝ) < TauCeti.standardCount μ := Nat.cast_pos.mpr (TauCeti.standardCount_pos μ)
  have hfac : (0 : ℝ) < (μ.card)! := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [plancherelLinearWeight_def]
  exact div_pos hf hfac

theorem plancherelLinearWeight_nonneg (μ : YoungDiagram) : 0 ≤ μ.plancherelLinearWeight :=
  (μ.plancherelLinearWeight_pos).le

@[simp, grind =]
theorem plancherelLinearWeight_bot : (⊥ : YoungDiagram).plancherelLinearWeight = 1 := by
  have hcard : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hcount : TauCeti.standardCount ⊥ = 1 :=
    TauCeti.standardCount_eq_one_of_colLen_le_one (by simp)
  rw [plancherelLinearWeight_def, hcard, hcount]
  norm_num

/-- Hook-length expression for the linear Plancherel weight:
$d_\mu = \bigl(\prod_{c \in \mu} h_\mu(c)\bigr)^{-1}$. -/
theorem plancherelLinearWeight_eq_inv_hookProd (μ : YoungDiagram) :
    μ.plancherelLinearWeight = (μ.hookProd : ℝ)⁻¹ := by
  rw [plancherelLinearWeight_def,
    TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength (K := ℝ), hookProd_def]
  have hfac : ((μ.card)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod : (∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr μ.prod_hookLength_pos.ne'
  push_cast
  field_simp

end YoungDiagram

namespace Matrix

section SchurEval

variable {R : Type*} [Field R]

/-- Evaluation of the Schur polynomial $s_\mu$ on an arbitrary square matrix $A \in M_N(R)$,
defined via the Okounkov--Olshanski immanant sum:
$s_\mu(A) := \frac{1}{|\mu|!} \sum_{I : [m] \to [N]} \mathrm{Imm}^\mu(A_I)$.
-/
noncomputable def schurEval {N m : ℕ} (μ : m.Partition) (A : Matrix (Fin N) (Fin N) R) : R :=
  (m.factorial : R)⁻¹ *
    ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ (A.submatrix I I)

theorem schurEval_def {N m : ℕ} (μ : m.Partition) (A : Matrix (Fin N) (Fin N) R) :
    Matrix.schurEval μ A =
      (m.factorial : R)⁻¹ * ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ (A.submatrix I I) :=
  rfl

/-- Similarity invariance of `Matrix.schurEval`: $s_\mu(U A U^{-1}) = s_\mu(A)$ for every
invertible matrix $U \in \mathrm{GL}_N(R)$. -/
@[simp, grind =]
theorem schurEval_conj {N m : ℕ} (μ : m.Partition) (A : Matrix (Fin N) (Fin N) R)
    (U : (Matrix (Fin N) (Fin N) R)ˣ) :
    Matrix.schurEval μ ((U : Matrix (Fin N) (Fin N) R) * A *
      (U : Matrix (Fin N) (Fin N) R)⁻¹) = Matrix.schurEval μ A := by
  have hinv : (U : Matrix (Fin N) (Fin N) R)⁻¹ = U.inv := by
    change (↑U)⁻¹ = (↑(U⁻¹) : Matrix (Fin N) (Fin N) R)
    exact (Matrix.coe_units_inv U).symm
  rw [hinv, schurEval_def, schurEval_def]
  congr 1
  have hrow : ∀ M : Matrix (Fin N) (Fin N) R,
      ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ (M.submatrix I I) =
        ∑ σ : Equiv.Perm (Fin m), (TauCeti.spechtChar μ σ : R) *
          ∑ I : Fin m → Fin N, ∏ a : Fin m, M (I a) (I (σ a)) := fun M ↦ by
    have h1 : ∀ I : Fin m → Fin N,
        Matrix.spechtImmanant μ (M.submatrix I I) =
          ∑ σ : Equiv.Perm (Fin m), (TauCeti.spechtChar μ σ : R) *
            ∏ a : Fin m, M (I a) (I (σ a)) := fun I ↦ by
      rw [← Matrix.spechtImmanant_transpose, Matrix.spechtImmanant_eq_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Matrix.transpose_apply, Matrix.submatrix_apply]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hrow, hrow]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [TauCeti.sum_prod_conj_eq]

/-- Similarity invariance of `Matrix.schurEval` written with `U.val` and `U.inv`. -/
theorem schurEval_conj_units {N m : ℕ} (μ : m.Partition) (A : Matrix (Fin N) (Fin N) R)
    (U : (Matrix (Fin N) (Fin N) R)ˣ) :
    Matrix.schurEval μ (U.val * A * U.inv) = Matrix.schurEval μ A := by
  simp

/-- Transpose invariance of `Matrix.schurEval`: $s_\mu(A^{\mathsf{T}}) = s_\mu(A)$. -/
@[simp, grind =]
theorem schurEval_transpose {N m : ℕ} (μ : m.Partition) (A : Matrix (Fin N) (Fin N) R) :
    Matrix.schurEval μ Aᵀ = Matrix.schurEval μ A := by
  rw [schurEval_def, schurEval_def]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Matrix.transpose_submatrix, Matrix.spechtImmanant_transpose]

/-- Scalar homogeneity of `Matrix.schurEval`: $s_\mu(c A) = c^{|\mu|} s_\mu(A)$. -/
theorem schurEval_smul {N m : ℕ} (μ : m.Partition) (c : R) (A : Matrix (Fin N) (Fin N) R) :
    Matrix.schurEval μ (c • A) = c ^ m * Matrix.schurEval μ A := by
  rw [schurEval_def, schurEval_def]
  have himm : ∀ I : Fin m → Fin N,
      Matrix.spechtImmanant μ ((c • A).submatrix I I) =
        c ^ m * Matrix.spechtImmanant μ (A.submatrix I I) := fun I ↦ by
    simp only [Matrix.spechtImmanant_eq_sum, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [himm, ← Finset.mul_sum]
  ring

/-- Functoriality of `Matrix.schurEval` under field homomorphisms. -/
@[simp, grind =]
theorem schurEval_map {S : Type*} [Field S] (f : R →+* S) {N m : ℕ}
    (μ : m.Partition) (A : Matrix (Fin N) (Fin N) R) :
    Matrix.schurEval μ (A.map f) = f (Matrix.schurEval μ A) := by
  rw [schurEval_def, schurEval_def, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsub : (A.map f).submatrix I I = (A.submatrix I I).map f := rfl
  rw [hsub, Matrix.spechtImmanant_map]

/-- For the unique partition of `0`, `Matrix.schurEval μ A = 1`. -/
@[simp, grind =]
theorem schurEval_partition_zero {N : ℕ} (μ : (0 : ℕ).Partition) (A : Matrix (Fin N) (Fin N) R) :
    Matrix.schurEval μ A = 1 := by
  rw [schurEval_def]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  have hI : ∀ I : Fin 0 → Fin N,
      Matrix.spechtImmanant μ (A.submatrix I I) = 1 := fun I ↦ by
    rw [Matrix.spechtImmanant_eq_sum]
    have hperm : ∀ σ : Equiv.Perm (Fin 0),
        (TauCeti.spechtChar μ σ : R) * ∏ i : Fin 0, (A.submatrix I I) (σ i) i =
          (TauCeti.spechtChar μ σ : R) := fun σ ↦ by simp
    simp_rw [hperm]
    rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0))]
    have hone : TauCeti.spechtChar μ 1 = 1 := by
      have hcard : (YoungDiagram.ofPartition μ).card = 0 := YoungDiagram.card_ofPartition μ
      have hbot : YoungDiagram.ofPartition μ = ⊥ :=
        YoungDiagram.ext ((Finset.card_eq_zero.mp hcard).trans YoungDiagram.cells_bot.symm)
      have hsc : TauCeti.standardCount (YoungDiagram.ofPartition μ) = 1 := by
        rw [hbot]
        exact TauCeti.standardCount_eq_one_of_colLen_le_one (by simp)
      rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule, hsc]
      rfl
    rw [hone]
    exact Int.cast_one
  have hsub : (∑ I : Fin 0 → Fin N, Matrix.spechtImmanant μ (A.submatrix I I)) =
      Matrix.spechtImmanant μ (A.submatrix default default) :=
    Fintype.sum_subsingleton _ default
  rw [hsub, hI default]

/-- For a diagonal matrix $\mathrm{diag}(\xi)$, `Matrix.schurEval μ` recovers the Schur polynomial
$s_\mu(\xi)$. -/
@[simp, grind =]
theorem schurEval_diagonal [CharZero R] {N m : ℕ} (μ : m.Partition) (ξ : Fin N → R) :
    Matrix.schurEval μ (Matrix.diagonal ξ) =
      MvPolynomial.eval ξ (TauCeti.schurPoly (Fin N) R μ) := by
  have hfac : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [schurEval_def, TauCeti.sum_spechtImmanant_submatrix_diagonal, inv_mul_cancel_left₀ hfac]

/-- Evaluation at the zero matrix: `s_μ(0) = 1` if `m = 0` and `0` if `m > 0`. -/
@[simp, grind =]
theorem schurEval_zeroMatrix [CharZero R] {N m : ℕ} (μ : m.Partition) :
    Matrix.schurEval μ (0 : Matrix (Fin N) (Fin N) R) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    have h0 : (0 : Matrix (Fin N) (Fin N) R) = Matrix.diagonal 0 := by simp
    rw [h0, schurEval_diagonal, TauCeti.schurPoly_eq_rename, MvPolynomial.eval_rename]
    have hhom := TauCeti.isHomogeneous_diagramSchurPoly (N := Fintype.card (Fin N)) (R := R)
      (μ := YoungDiagram.ofPartition μ)
    rw [YoungDiagram.card_ofPartition] at hhom
    have hcoeff0 : ∀ d : Fin (Fintype.card (Fin N)) →₀ ℕ,
        (TauCeti.diagramSchurPoly (Fintype.card (Fin N)) R
          (YoungDiagram.ofPartition μ)).coeff d ≠ 0 → d ≠ 0 := by
      intro d hd hzero
      have hdeg := hhom hd
      rw [hzero] at hdeg
      change Finsupp.degree (0 : Fin (Fintype.card (Fin N)) →₀ ℕ) = m at hdeg
      simp at hdeg
      exact hm hdeg.symm
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdne : d ≠ 0 := hcoeff0 d (MvPolynomial.mem_support_iff.mp hd)
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdne (Finsupp.ext hall)
    have hpow : (0 : R) ^ d i = 0 := zero_pow hi
    have hprod : (∏ j : Fin (Fintype.card (Fin N)), (0 : R) ^ d j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hpow
    simp [hprod]

/-- Evaluation at the identity matrix equals the Schur polynomial evaluated at all `1`s. -/
theorem schurEval_one [CharZero R] {N m : ℕ} (μ : m.Partition) :
    Matrix.schurEval μ (1 : Matrix (Fin N) (Fin N) R) =
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : R)) (TauCeti.schurPoly (Fin N) R μ) := by
  rw [← Matrix.diagonal_one, schurEval_diagonal]

/-- Complex Hermitian spectral evaluation of `Matrix.schurEval`: for Hermitian
$K \in M_N(\mathbb{C})$, $s_\mu(K) = s_\mu(\lambda_0(K), \dots, \lambda_{N-1}(K))$. -/
theorem schurEval_of_isHermitian {N m : ℕ} (μ : m.Partition)
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian) :
    Matrix.schurEval μ K =
      ((MvPolynomial.eval hK.eigenvalues (TauCeti.schurPoly (Fin N) ℝ μ) : ℝ) : ℂ) := by
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [schurEval_def, TauCeti.sum_spechtImmanant_submatrix_of_isHermitian μ hK,
    inv_mul_cancel_left₀ hfac]

/-- **Degree-$m$ linear Plancherel identity for matrices over any characteristic-zero field**:
$\sum_{\mu \vdash m} \frac{f^\mu}{m!} s_\mu(A) = \frac{(\mathrm{tr} A)^m}{m!}$. -/
theorem sum_standardCount_div_factorial_mul_schurEval [CharZero R] {N m : ℕ}
    (A : Matrix (Fin N) (Fin N) R) :
    ∑ μ : m.Partition,
        ((TauCeti.standardCount (YoungDiagram.ofPartition μ) : R) / (m.factorial : R)) *
          Matrix.schurEval μ A =
      (Matrix.trace A) ^ m / (m.factorial : R) := by
  have hterm : ∀ μ : m.Partition,
      ((TauCeti.standardCount (YoungDiagram.ofPartition μ) : R) / (m.factorial : R)) *
          Matrix.schurEval μ A =
        ((m.factorial : R)⁻¹ * (m.factorial : R)⁻¹) *
          ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : R) *
            ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ (A.submatrix I I)) := fun μ ↦ by
    rw [schurEval_def, TauCeti.finrank_spechtModule]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ I : Fin m → Fin N,
      ∑ μ : m.Partition,
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : R) *
            Matrix.spechtImmanant μ (A.submatrix I I) =
        (m.factorial : R) * ∏ a : Fin m, A (I a) (I a) := fun I ↦ by
    simpa [Matrix.submatrix_apply] using
      (Matrix.sum_finrank_spechtModule_mul_spechtImmanant (R := R) (A.submatrix I I))
  have hpow : (∑ I : Fin m → Fin N, ∏ a : Fin m, A (I a) (I a)) = (Matrix.trace A) ^ m := by
    change _ = (∑ i : Fin N, A i i) ^ m
    symm
    exact Finset.sum_pow' (Finset.univ : Finset (Fin N)) (fun i ↦ A i i) m
  have hdouble :
      (∑ I : Fin m → Fin N, ∑ μ : m.Partition,
        ((m.factorial : R)⁻¹ * (m.factorial : R)⁻¹) *
          ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : R) *
            Matrix.spechtImmanant μ (A.submatrix I I))) =
      ((m.factorial : R)⁻¹ * (m.factorial : R)⁻¹) *
        ((m.factorial : R) * (Matrix.trace A) ^ m) := by
    simp_rw [← Finset.mul_sum, hinner, ← Finset.mul_sum, hpow]
  rw [hdouble]
  have hfac : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-- **Degree-$m$ linear Plancherel identity for real matrices**:
$\sum_{\mu \vdash m} d_\mu \, s_\mu(A) = \frac{(\mathrm{tr} A)^m}{m!}$. -/
theorem sum_plancherelLinearWeight_mul_schurEval {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ∑ μ : m.Partition,
        (YoungDiagram.ofPartition μ).plancherelLinearWeight * Matrix.schurEval μ A =
      (Matrix.trace A) ^ m / (m.factorial : ℝ) := by
  have h := sum_standardCount_div_factorial_mul_schurEval (R := ℝ) (m := m) A
  refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans h
  rw [YoungDiagram.plancherelLinearWeight_def, YoungDiagram.card_ofPartition]

/-- **Degree-$m$ linear Plancherel identity for complex matrices**:
$\sum_{\mu \vdash m} (d_\mu : \mathbb{C}) \, s_\mu(A) = \frac{(\mathrm{tr} A)^m}{m!}$. -/
theorem sum_complex_plancherelLinearWeight_mul_schurEval {N m : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ∑ μ : m.Partition,
        ((YoungDiagram.ofPartition μ).plancherelLinearWeight : ℂ) * Matrix.schurEval μ A =
      (Matrix.trace A) ^ m / (m.factorial : ℂ) := by
  have h := sum_standardCount_div_factorial_mul_schurEval (R := ℂ) (m := m) A
  refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans h
  rw [YoungDiagram.plancherelLinearWeight_def, YoungDiagram.card_ofPartition]
  push_cast
  rfl

end SchurEval

section ComplexExponentialAndVanishing

/-- Continuity of `Matrix.schurEval μ` on $M_N(\mathbb{C})$. -/
@[fun_prop]
theorem continuous_schurEval {N m : ℕ} (μ : m.Partition) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ ↦ Matrix.schurEval μ A) := by
  simp_rw [Matrix.schurEval_def, Matrix.spechtImmanant_eq_sum, Matrix.submatrix_apply]
  fun_prop

private theorem poly_eq_zero_of_nat_eval_eq_zero (P : Polynomial ℂ)
    (h : ∀ n : ℕ, P.eval (n : ℂ) = 0) : P = 0 := by
  by_contra hP
  have hcard : (Finset.image (Nat.cast : ℕ → ℂ) (Finset.range (P.natDegree + 1))).card =
      P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : Finset.image (Nat.cast : ℕ → ℂ) (Finset.range (P.natDegree + 1)) ⊆
      P.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (h n))
  have hle : P.natDegree + 1 ≤ P.roots.card := by
    rw [← hcard]
    exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  exact absurd (hle.trans (Polynomial.card_roots' P)) (Nat.not_succ_le_self _)

private theorem schurEval_eq_mvPolynomial {N m : ℕ} (μ : m.Partition) :
    ∃ P : MvPolynomial (Fin N × Fin N) ℂ,
      ∀ A : Matrix (Fin N) (Fin N) ℂ,
        Matrix.schurEval μ A = MvPolynomial.eval (fun p ↦ A p.1 p.2) P := by
  refine ⟨MvPolynomial.C ((m.factorial : ℂ)⁻¹) *
    ∑ I : Fin m → Fin N, ∑ σ : Equiv.Perm (Fin m),
      MvPolynomial.C ((TauCeti.spechtChar μ σ : ℤ) : ℂ) *
        ∏ a : Fin m, MvPolynomial.X (I (σ a), I a), fun A ↦ ?_⟩
  rw [schurEval_def]
  simp only [map_mul, map_sum, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Matrix.spechtImmanant_eq_sum]
  rfl

private theorem eval_aeval_line {N : ℕ} (P : MvPolynomial (Fin N × Fin N) ℂ)
    (H₁ H₂ : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Polynomial.eval z (MvPolynomial.aeval (fun p : Fin N × Fin N ↦
      Polynomial.C (H₁ p.1 p.2) + Polynomial.C (H₂ p.1 p.2) * Polynomial.X) P) =
      MvPolynomial.eval (fun p : Fin N × Fin N ↦ (H₁ + z • H₂) p.1 p.2) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p q hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, hp, MvPolynomial.eval_X, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Vanishing of `Matrix.schurEval` when row count exceeds matrix size**: if $N < \ell(\mu)$,
then $s_\mu(A) = 0$ for every $A \in M_N(\mathbb{C})$. -/
theorem schurEval_eq_zero_of_lt_colLen {N m : ℕ} {μ : m.Partition}
    (hN : N < (YoungDiagram.ofPartition μ).colLen 0) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.schurEval μ A = 0 := by
  have hzero_diag : ∀ ξ : Fin N → ℂ, Matrix.schurEval μ (Matrix.diagonal ξ) = 0 := fun ξ ↦ by
    rw [schurEval_diagonal,
      (TauCeti.schurPoly_eq_zero_iff (σ := Fin N) (R := ℂ) (μ := μ)).mpr (by simpa using hN),
      map_zero]
  have hzero_herm : ∀ H : Matrix (Fin N) (Fin N) ℂ, H.IsHermitian → Matrix.schurEval μ H = 0 :=
    fun H hH ↦ by
      let U : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
        { val := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
          inv := star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
          val_inv := Unitary.coe_mul_star_self hH.eigenvectorUnitary
          inv_val := Unitary.coe_star_mul_self hH.eigenvectorUnitary }
      have hHeq : H = U.val * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * U.inv := by
        conv_lhs => rw [hH.spectral_theorem]
        simp [U, Unitary.conjStarAlgAut_apply, Function.comp_def]
      rw [hHeq, schurEval_conj_units, hzero_diag]
  obtain ⟨P, hP⟩ := schurEval_eq_mvPolynomial (N := N) μ
  let H₁ : Matrix (Fin N) (Fin N) ℂ := (2 : ℂ)⁻¹ • (A + Aᴴ)
  let H₂ : Matrix (Fin N) (Fin N) ℂ := (-(2 : ℂ)⁻¹ * Complex.I) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp [H₁, Matrix.conjTranspose_apply]
    ring
  have hH₂ : H₂.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp [H₂, Matrix.conjTranspose_apply]
    ring
  have hline : ∀ t : ℝ, (H₁ + (t : ℂ) • H₂).IsHermitian := fun t ↦ by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
    have h1 : (starRingEnd ℂ) (H₁ j i) = H₁ i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH₁.eq i) j
    have h2 : (starRingEnd ℂ) (H₂ j i) = H₂ i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH₂.eq i) j
    rw [h1, h2]
  let Q : Polynomial ℂ :=
    MvPolynomial.aeval (fun p : Fin N × Fin N ↦
      Polynomial.C (H₁ p.1 p.2) + Polynomial.C (H₂ p.1 p.2) * Polynomial.X) P
  have hQ_eval : ∀ z : ℂ, Q.eval z = Matrix.schurEval μ (H₁ + z • H₂) := fun z ↦ by
    rw [hP, eval_aeval_line]
  have hQ_zero : Q = 0 := poly_eq_zero_of_nat_eval_eq_zero Q fun n ↦ by
    rw [hQ_eval (n : ℂ)]
    exact hzero_herm (H₁ + (n : ℂ) • H₂) (hline (n : ℝ))
  have hA : H₁ + Complex.I • H₂ = A := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def]
    calc
      2⁻¹ * (A i j + (starRingEnd ℂ) (A j i)) +
          Complex.I * (-2⁻¹ * Complex.I * (A i j - (starRingEnd ℂ) (A j i)))
          = 2⁻¹ * (A i j + (starRingEnd ℂ) (A j i)) -
              2⁻¹ * (Complex.I * Complex.I) * (A i j - (starRingEnd ℂ) (A j i)) := by ring
      _ = 2⁻¹ * (A i j + (starRingEnd ℂ) (A j i)) +
            2⁻¹ * (A i j - (starRingEnd ℂ) (A j i)) := by rw [Complex.I_mul_I]; ring
      _ = A i j := by ring
  have hval := hQ_eval Complex.I
  rw [hQ_zero, Polynomial.eval_zero, hA] at hval
  exact hval.symm

/-- **Cauchy exponential character expansion for complex square matrices**:
$\exp(\mathrm{tr} A) = \sum_{m=0}^\infty \sum_{\mu \vdash m} d_\mu \, s_\mu(A)$
for every $A \in M_N(\mathbb{C})$. -/
theorem complex_exp_trace_eq_tsum_schur {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Complex.exp (Matrix.trace A) =
      ∑' m : ℕ, ∑ μ : m.Partition,
        ((YoungDiagram.ofPartition μ).plancherelLinearWeight : ℂ) * Matrix.schurEval μ A := by
  simp_rw [sum_complex_plancherelLinearWeight_mul_schurEval, Complex.exp_eq_exp_ℂ]
  rw [NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]

/-- Concrete $2 \times 2$ non-vacuity witness verifying `Matrix.schurEval` on the zero
partition `∅`. -/
theorem schurEval_two_empty_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 5]
    Matrix.schurEval (Nat.Partition.indiscrete 0) A = 1 :=
  Matrix.schurEval_partition_zero _ _

end ComplexExponentialAndVanishing

end Matrix
