/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.DegreeLT

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Discrete Gaussian Quadrature via Simultaneous Matrix Congruence

Develops $D$-point Gaussian quadrature for finitely supported discrete weighted measures
$\mu(p) = \sum_{i \in \iota} w_i \, p(x_i)$ on `ℝ[X]` over any finite index type
`{ι : Type*} [Fintype ι]`, using simultaneous congruence diagonalization
(`Matrix.PosDef.exists_simultaneous_congruence_diag`) of the Gram matrix and the
multiplication-by-$X$ matrix on `Polynomial.degreeLT ℝ D`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Polynomial.discreteMeasureEval`, `Polynomial.HasDiscreteSupport`,
  `Polynomial.discreteMeasureEval_sq_pos_of_mem_degreeLT`: weighted evaluation and support.
- `Polynomial.IsDiscreteGaussSystem`, `Polynomial.discreteGramMatrix`,
  `Polynomial.discreteMulXMatrix`, `Polynomial.discreteGramMatrix_posDef`,
  `Polynomial.isDiscreteGaussSystem_of_basis_gev`,
  `Polynomial.exists_isDiscreteGaussSystem_of_basis`, `Polynomial.exists_isDiscreteGaussSystem`.
- `Polynomial.IsDiscreteGaussSystem.natDegree_eq`, `.injective_eigval`, `.eval_eq_zero_of_ne`,
  `.eval_self_ne_zero`, `.eq_C_mul_lagrange_basis`, `Polynomial.discreteGaussWeight`,
  `.discreteMeasureEval_eq_sum_gaussWeight`, `.sum_discreteGaussWeight`,
  `.sq_discreteMeasureEval_poly_eq_weight`, `.fullSupport_equiv`.
- `Polynomial.hasDiscreteSupport_finThree_witness`,
  `Polynomial.isDiscreteGaussSystem_finThree_two_witness`: `Fin 3`, `D = 2` sharpness witness.
-/

public section

noncomputable section

open scoped Matrix Polynomial

namespace Polynomial

section DiscreteMeasure

variable {ι : Type*} [Fintype ι]

/-- Evaluation of a real polynomial against a finitely supported discrete weighted measure
`∑ i : ι, weights i * p.eval (nodes i)`. -/
def discreteMeasureEval (nodes weights : ι → ℝ) (p : ℝ[X]) : ℝ :=
  ∑ i : ι, weights i * p.eval (nodes i)

/-- Definitional expansion of `Polynomial.discreteMeasureEval`. -/
theorem discreteMeasureEval_def (nodes weights : ι → ℝ) (p : ℝ[X]) :
    discreteMeasureEval nodes weights p = ∑ i : ι, weights i * p.eval (nodes i) := by rfl

@[simp] theorem discreteMeasureEval_zero (nodes weights : ι → ℝ) :
    discreteMeasureEval nodes weights 0 = 0 := by simp [discreteMeasureEval_def]

@[simp] theorem discreteMeasureEval_add (nodes weights : ι → ℝ) (p q : ℝ[X]) :
    discreteMeasureEval nodes weights (p + q) =
      discreteMeasureEval nodes weights p + discreteMeasureEval nodes weights q := by
  simp [discreteMeasureEval_def, mul_add, Finset.sum_add_distrib]

@[simp] theorem discreteMeasureEval_sub (nodes weights : ι → ℝ) (p q : ℝ[X]) :
    discreteMeasureEval nodes weights (p - q) =
      discreteMeasureEval nodes weights p - discreteMeasureEval nodes weights q := by
  simp [discreteMeasureEval_def, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem discreteMeasureEval_neg (nodes weights : ι → ℝ) (p : ℝ[X]) :
    discreteMeasureEval nodes weights (-p) = -discreteMeasureEval nodes weights p := by
  simp [discreteMeasureEval_def, Finset.sum_neg_distrib]

@[simp] theorem discreteMeasureEval_smul (nodes weights : ι → ℝ) (c : ℝ) (p : ℝ[X]) :
    discreteMeasureEval nodes weights (c • p) = c * discreteMeasureEval nodes weights p := by
  simp only [discreteMeasureEval_def, eval_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem discreteMeasureEval_C (nodes weights : ι → ℝ) (c : ℝ) :
    discreteMeasureEval nodes weights (C c) = c * ∑ i : ι, weights i := by
  simp only [discreteMeasureEval_def, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem discreteMeasureEval_one (nodes weights : ι → ℝ) :
    discreteMeasureEval nodes weights 1 = ∑ i : ι, weights i := by simp [discreteMeasureEval_def]

/-- Scaling by `C c` inside `discreteMeasureEval` pulls out the constant factor `c`. -/
theorem discreteMeasureEval_C_mul (nodes weights : ι → ℝ) (c : ℝ) (p : ℝ[X]) :
    discreteMeasureEval nodes weights (C c * p) = c * discreteMeasureEval nodes weights p := by
  rw [← smul_eq_C_mul, discreteMeasureEval_smul]

/-- Finite-sum linearity of `discreteMeasureEval`. -/
theorem discreteMeasureEval_sum {κ : Type*} (nodes weights : ι → ℝ) (s : Finset κ)
    (f : κ → ℝ[X]) :
    discreteMeasureEval nodes weights (∑ k ∈ s, f k) =
      ∑ k ∈ s, discreteMeasureEval nodes weights (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [hk, ih]

/-- Commutativity of multiplication inside `discreteMeasureEval`. -/
theorem discreteMeasureEval_mul_comm (nodes weights : ι → ℝ) (p q : ℝ[X]) :
    discreteMeasureEval nodes weights (p * q) =
      discreteMeasureEval nodes weights (q * p) := by rw [mul_comm]

/-- Nonnegativity of `discreteMeasureEval nodes weights (p ^ 2)` when all weights are
nonnegative. -/
theorem discreteMeasureEval_sq_nonneg {nodes weights : ι → ℝ} (hw : ∀ i, 0 ≤ weights i)
    (p : ℝ[X]) : 0 ≤ discreteMeasureEval nodes weights (p ^ 2) := by
  rw [discreteMeasureEval_def]
  exact Finset.sum_nonneg fun i _ ↦ by rw [eval_pow]; exact mul_nonneg (hw i) (sq_nonneg _)

end DiscreteMeasure

section Support

/-- A weighted node family `(nodes, weights)` has discrete support of order `D` if all weights are
nonnegative and there exist `D` indices with pairwise distinct nodes and strictly positive
weights. -/
def HasDiscreteSupport {ι : Type*} (nodes weights : ι → ℝ) (D : ℕ) : Prop :=
  (∀ i, 0 ≤ weights i) ∧
    ∃ S : Finset ι, S.card = D ∧ Set.InjOn nodes S ∧ ∀ i ∈ S, 0 < weights i

/-- Definitional expansion of `Polynomial.HasDiscreteSupport`. -/
theorem hasDiscreteSupport_def {ι : Type*} (nodes weights : ι → ℝ) (D : ℕ) :
    HasDiscreteSupport nodes weights D =
      ((∀ i, 0 ≤ weights i) ∧
        ∃ S : Finset ι, S.card = D ∧ Set.InjOn nodes S ∧ ∀ i ∈ S, 0 < weights i) := by rfl

/-- Characterization of `Polynomial.HasDiscreteSupport` as an equivalence. -/
theorem hasDiscreteSupport_iff {ι : Type*} (nodes weights : ι → ℝ) (D : ℕ) :
    HasDiscreteSupport nodes weights D ↔
      (∀ i, 0 ≤ weights i) ∧
        ∃ S : Finset ι, S.card = D ∧ Set.InjOn nodes S ∧ ∀ i ∈ S, 0 < weights i :=
  Iff.rfl

/-- Every weight of a `HasDiscreteSupport` configuration is nonnegative. -/
theorem HasDiscreteSupport.nonneg {ι : Type*} {nodes weights : ι → ℝ} {D : ℕ}
    (h : HasDiscreteSupport nodes weights D) (i : ι) : 0 ≤ weights i := h.1 i

/-- Downward monotonicity of `HasDiscreteSupport` in the degree parameter `D`. -/
theorem HasDiscreteSupport.mono {ι : Type*} {nodes weights : ι → ℝ} {D D' : ℕ}
    (h : HasDiscreteSupport nodes weights D) (hD : D' ≤ D) :
    HasDiscreteSupport nodes weights D' := by
  rcases h with ⟨hnonneg, S, hcard, hinj, hpos⟩
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hD)
  exact ⟨hnonneg, S', hS'card, hinj.mono hS'sub, fun i hi ↦ hpos i (hS'sub hi)⟩

/-- Any support order `D` cannot exceed the cardinality of the finite index type `ι`. -/
theorem HasDiscreteSupport.card_le {ι : Type*} [Fintype ι] {nodes weights : ι → ℝ} {D : ℕ}
    (h : HasDiscreteSupport nodes weights D) : D ≤ Fintype.card ι := by
  rcases h with ⟨_, S, hcard, _, _⟩; exact hcard ▸ Finset.card_le_univ S

/-- Strict positivity of `discreteMeasureEval nodes weights (p ^ 2)` for nonzero polynomials of
degree strictly less than `D` when `(nodes, weights)` has discrete support of order `D`. -/
theorem discreteMeasureEval_sq_pos_of_mem_degreeLT {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {D : ℕ} (h : HasDiscreteSupport nodes weights D)
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ D) (hp0 : p ≠ 0) :
    0 < discreteMeasureEval nodes weights (p ^ 2) := by
  rcases h with ⟨hnonneg, S, hcard, hinj, hpos⟩
  have hex : ∃ i₀ ∈ S, p.eval (nodes i₀) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hp0 <| eq_zero_of_degree_lt_of_eval_index_eq_zero S hinj
      (hcard ▸ Polynomial.mem_degreeLT.mp hp) hall
  obtain ⟨i₀, hi₀, hpi₀⟩ := hex
  rw [discreteMeasureEval_def]
  refine Finset.sum_pos'
    (fun i _ ↦ by rw [eval_pow]; exact mul_nonneg (hnonneg i) (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀,
      by rw [eval_pow]; exact mul_pos (hpos i₀ hi₀) (sq_pos_of_ne_zero hpi₀)⟩

end Support

section GaussSystem

variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that `poly : Fin D → ℝ[X]` lies in `Polynomial.degreeLT ℝ D`, is
orthonormal with respect to `discreteMeasureEval nodes weights`, and diagonalizes multiplication
by `X` with eigenvalues `eigval : Fin D → ℝ`. -/
def IsDiscreteGaussSystem (nodes weights : ι → ℝ) (D : ℕ) (eigval : Fin D → ℝ)
    (poly : Fin D → ℝ[X]) : Prop :=
  (∀ m : Fin D, poly m ∈ Polynomial.degreeLT ℝ D) ∧
    (∀ s m : Fin D,
      discreteMeasureEval nodes weights (poly s * poly m) = if s = m then 1 else 0) ∧
    (∀ s m : Fin D,
      discreteMeasureEval nodes weights (X * poly s * poly m) = if s = m then eigval s else 0)

/-- Definitional expansion of `Polynomial.IsDiscreteGaussSystem`. -/
theorem isDiscreteGaussSystem_def (nodes weights : ι → ℝ) (D : ℕ) (eigval : Fin D → ℝ)
    (poly : Fin D → ℝ[X]) :
    IsDiscreteGaussSystem nodes weights D eigval poly =
      ((∀ m : Fin D, poly m ∈ Polynomial.degreeLT ℝ D) ∧
        (∀ s m, discreteMeasureEval nodes weights (poly s * poly m) = if s = m then 1 else 0) ∧
        (∀ s m, discreteMeasureEval nodes weights (X * poly s * poly m) =
          if s = m then eigval s else 0)) := by rfl

/-- Equivalence characterization of `Polynomial.IsDiscreteGaussSystem`. -/
theorem isDiscreteGaussSystem_iff (nodes weights : ι → ℝ) (D : ℕ) (eigval : Fin D → ℝ)
    (poly : Fin D → ℝ[X]) :
    IsDiscreteGaussSystem nodes weights D eigval poly ↔
      (∀ m : Fin D, poly m ∈ Polynomial.degreeLT ℝ D) ∧
        (∀ s m, discreteMeasureEval nodes weights (poly s * poly m) = if s = m then 1 else 0) ∧
        (∀ s m, discreteMeasureEval nodes weights (X * poly s * poly m) =
          if s = m then eigval s else 0) := Iff.rfl

/-- Constructor for `Polynomial.IsDiscreteGaussSystem`. -/
theorem IsDiscreteGaussSystem.mk {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ}
    {poly : Fin D → ℝ[X]} (hmem : ∀ m : Fin D, poly m ∈ Polynomial.degreeLT ℝ D)
    (horth : ∀ s m : Fin D,
      discreteMeasureEval nodes weights (poly s * poly m) = if s = m then 1 else 0)
    (hw : ∀ s m : Fin D,
      discreteMeasureEval nodes weights (X * poly s * poly m) = if s = m then eigval s else 0) :
    IsDiscreteGaussSystem nodes weights D eigval poly := ⟨hmem, horth, hw⟩

/-- Each polynomial in a discrete Gauss system belongs to `Polynomial.degreeLT ℝ D`. -/
theorem IsDiscreteGaussSystem.mem_degreeLT
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (h : IsDiscreteGaussSystem nodes weights D eigval poly) (m : Fin D) :
    poly m ∈ Polynomial.degreeLT ℝ D := h.1 m

/-- Orthonormality of a discrete Gauss system under `discreteMeasureEval nodes weights`. -/
theorem IsDiscreteGaussSystem.orthonormal
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (h : IsDiscreteGaussSystem nodes weights D eigval poly) (s m : Fin D) :
    discreteMeasureEval nodes weights (poly s * poly m) = if s = m then 1 else 0 := h.2.1 s m

/-- Diagonalization of multiplication by `X` in a discrete Gauss system. -/
theorem IsDiscreteGaussSystem.weighted_ortho
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (h : IsDiscreteGaussSystem nodes weights D eigval poly) (s m : Fin D) :
    discreteMeasureEval nodes weights (X * poly s * poly m) =
      if s = m then eigval s else 0 := h.2.2 s m

/-- The `D × D` Gram matrix of a polynomial family `Q : Fin D → ℝ[X]` with respect to
`discreteMeasureEval nodes weights`. -/
def discreteGramMatrix {D : ℕ} (nodes weights : ι → ℝ) (Q : Fin D → ℝ[X]) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun t u ↦ discreteMeasureEval nodes weights (Q t * Q u)

/-- Unapplied definitional expansion of `Polynomial.discreteGramMatrix`. -/
theorem discreteGramMatrix_def {D : ℕ} (nodes weights : ι → ℝ) (Q : Fin D → ℝ[X]) :
    discreteGramMatrix nodes weights Q =
      Matrix.of fun t u ↦ discreteMeasureEval nodes weights (Q t * Q u) := by rfl

/-- Entrywise application of `Polynomial.discreteGramMatrix`. -/
@[simp, grind =] theorem discreteGramMatrix_apply {D : ℕ} (nodes weights : ι → ℝ)
    (Q : Fin D → ℝ[X]) (t u : Fin D) :
    discreteGramMatrix nodes weights Q t u = discreteMeasureEval nodes weights (Q t * Q u) := by rfl

/-- The `D × D` multiplication-by-`X` matrix of a polynomial family `Q : Fin D → ℝ[X]` with
respect to `discreteMeasureEval nodes weights`. -/
def discreteMulXMatrix {D : ℕ} (nodes weights : ι → ℝ) (Q : Fin D → ℝ[X]) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun t u ↦ discreteMeasureEval nodes weights (X * Q t * Q u)

/-- Unapplied definitional expansion of `Polynomial.discreteMulXMatrix`. -/
theorem discreteMulXMatrix_def {D : ℕ} (nodes weights : ι → ℝ) (Q : Fin D → ℝ[X]) :
    discreteMulXMatrix nodes weights Q =
      Matrix.of fun t u ↦ discreteMeasureEval nodes weights (X * Q t * Q u) := by rfl

/-- Entrywise application of `Polynomial.discreteMulXMatrix`. -/
@[simp, grind =] theorem discreteMulXMatrix_apply {D : ℕ} (nodes weights : ι → ℝ)
    (Q : Fin D → ℝ[X]) (t u : Fin D) :
    discreteMulXMatrix nodes weights Q t u =
      discreteMeasureEval nodes weights (X * Q t * Q u) := by rfl

/-- Symmetry of `Polynomial.discreteGramMatrix`. -/
theorem discreteGramMatrix_isSymm {D : ℕ} (nodes weights : ι → ℝ) (Q : Fin D → ℝ[X]) :
    (discreteGramMatrix nodes weights Q).IsSymm := by ext t u; simp [mul_comm]

/-- Symmetry of `Polynomial.discreteMulXMatrix`. -/
theorem discreteMulXMatrix_isSymm {D : ℕ} (nodes weights : ι → ℝ) (Q : Fin D → ℝ[X]) :
    (discreteMulXMatrix nodes weights Q).IsSymm := by
  ext t u; simp only [Matrix.transpose_apply, discreteMulXMatrix_apply]; congr 1; ring

private lemma mul_sum_smul_mul_sum_smul {D : ℕ} (p : ℝ[X]) (a b : Fin D → ℝ)
    (Q : Fin D → ℝ[X]) :
    p * (∑ t : Fin D, a t • Q t) * (∑ u : Fin D, b u • Q u) =
      ∑ t : Fin D, ∑ u : Fin D, (a t * b u) • (p * Q t * Q u) := by
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by simp only [smul_eq_C_mul, map_mul]; ring

private lemma transpose_mul_mul_apply {D : ℕ} (A M : Matrix (Fin D) (Fin D) ℝ) (s m : Fin D) :
    (Aᵀ * M * A) s m = ∑ t : Fin D, ∑ u : Fin D, (A t s * A u m) * M t u := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

/-- Positive definiteness of `Polynomial.discreteGramMatrix` for any linearly independent family
in `Polynomial.degreeLT ℝ D` under discrete support of order `D`. -/
theorem discreteGramMatrix_posDef {D : ℕ} {nodes weights : ι → ℝ}
    (hsupp : HasDiscreteSupport nodes weights D) {Q : Fin D → ℝ[X]}
    (hQ_li : LinearIndependent ℝ Q) (hQ_mem : ∀ t, Q t ∈ Polynomial.degreeLT ℝ D) :
    Matrix.PosDef (discreteGramMatrix nodes weights Q) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (discreteGramMatrix_isSymm nodes weights Q)) fun x hx ↦ ?_
  let p : ℝ[X] := ∑ t : Fin D, x t • Q t
  rw [show star x ⬝ᵥ (discreteGramMatrix nodes weights Q *ᵥ x) =
      discreteMeasureEval nodes weights (p ^ 2) by
    rw [show p ^ 2 = ∑ t : Fin D, ∑ u : Fin D, (x t * x u) • (Q t * Q u) from by
      simpa [p, sq] using mul_sum_smul_mul_sum_smul 1 x x Q, discreteMeasureEval_sum]
    simp only [discreteMeasureEval_sum, discreteMeasureEval_smul, star_trivial, dotProduct,
      Matrix.mulVec, discreteGramMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring]
  exact discreteMeasureEval_sq_pos_of_mem_degreeLT hsupp
    ((Polynomial.degreeLT ℝ D).sum_mem fun t _ ↦
      (Polynomial.degreeLT ℝ D).smul_mem (x t) (hQ_mem t))
    fun hp0 ↦ hx (_root_.funext fun t ↦ (Fintype.linearIndependent_iff.mp hQ_li) x hp0 t)

/-- Given any family `Q : Fin D → ℝ[X]` in `Polynomial.degreeLT ℝ D` and a matrix
`A : Matrix (Fin D) (Fin D) ℝ` simultaneously congruence-diagonalizing its Gram and
multiplication-by-`X` matrices (`Aᵀ * G_Q * A = 1` and `Aᵀ * F_Q * A = Matrix.diagonal eigval`),
the transformed family `fun m ↦ ∑ t, A t m • Q t` forms a discrete Gauss system. -/
theorem isDiscreteGaussSystem_of_basis_gev {D : ℕ} (nodes weights : ι → ℝ)
    {Q : Fin D → ℝ[X]} (hQ_mem : ∀ t, Q t ∈ Polynomial.degreeLT ℝ D)
    {A : Matrix (Fin D) (Fin D) ℝ} {eigval : Fin D → ℝ}
    (hG : Aᵀ * discreteGramMatrix nodes weights Q * A = 1)
    (hF : Aᵀ * discreteMulXMatrix nodes weights Q * A = Matrix.diagonal eigval) :
    IsDiscreteGaussSystem nodes weights D eigval (fun m ↦ ∑ t : Fin D, A t m • Q t) := by
  refine IsDiscreteGaussSystem.mk
    (fun m ↦ (Polynomial.degreeLT ℝ D).sum_mem fun t _ ↦
      (Polynomial.degreeLT ℝ D).smul_mem (A t m) (hQ_mem t))
    (fun s m ↦ ?_) (fun s m ↦ ?_)
  · have h1 := mul_sum_smul_mul_sum_smul 1 (fun t ↦ A t s) (fun u ↦ A u m) Q
    simp only [one_mul] at h1
    rw [h1, discreteMeasureEval_sum]
    simp only [discreteMeasureEval_sum, discreteMeasureEval_smul, ← discreteGramMatrix_apply]
    rw [← transpose_mul_mul_apply A (discreteGramMatrix nodes weights Q) s m, hG, Matrix.one_apply]
  · rw [mul_sum_smul_mul_sum_smul X (fun t ↦ A t s) (fun u ↦ A u m) Q, discreteMeasureEval_sum]
    simp only [discreteMeasureEval_sum, discreteMeasureEval_smul, ← discreteMulXMatrix_apply]
    rw [← transpose_mul_mul_apply A (discreteMulXMatrix nodes weights Q) s m, hF,
      Matrix.diagonal_apply]

/-- Existence of a generalized congruence transformation and resulting discrete Gauss system for
any linearly independent family `Q : Fin D → ℝ[X]` in `Polynomial.degreeLT ℝ D`. -/
theorem exists_isDiscreteGaussSystem_of_basis {D : ℕ} {nodes weights : ι → ℝ}
    (hsupp : HasDiscreteSupport nodes weights D) {Q : Fin D → ℝ[X]}
    (hQ_li : LinearIndependent ℝ Q) (hQ_mem : ∀ t, Q t ∈ Polynomial.degreeLT ℝ D) :
    ∃ (A : Matrix (Fin D) (Fin D) ℝ) (eigval : Fin D → ℝ),
      IsUnit A ∧ Aᵀ * discreteGramMatrix nodes weights Q * A = 1 ∧
        Aᵀ * discreteMulXMatrix nodes weights Q * A = Matrix.diagonal eigval ∧
        IsDiscreteGaussSystem nodes weights D eigval (fun m ↦ ∑ t : Fin D, A t m • Q t) := by
  obtain ⟨A, eigval, hA, hG, hF⟩ := Matrix.PosDef.exists_simultaneous_congruence_diag
    (discreteGramMatrix_posDef hsupp hQ_li hQ_mem) (discreteMulXMatrix_isSymm nodes weights Q)
  exact ⟨A, eigval, hA, hG, hF, isDiscreteGaussSystem_of_basis_gev nodes weights hQ_mem hG hF⟩

/-- Existence of a `D`-point discrete Gauss system for any configuration `(nodes, weights)` with
discrete support of order `D`. -/
theorem exists_isDiscreteGaussSystem {D : ℕ} {nodes weights : ι → ℝ}
    (hsupp : HasDiscreteSupport nodes weights D) :
    ∃ (eigval : Fin D → ℝ) (poly : Fin D → ℝ[X]),
      IsDiscreteGaussSystem nodes weights D eigval poly := by
  let Q : Fin D → ℝ[X] := fun t ↦ (degreeLT.basis ℝ D t : ℝ[X])
  obtain ⟨A, eigval, -, -, -, hsys⟩ := exists_isDiscreteGaussSystem_of_basis hsupp
    ((degreeLT.basis ℝ D).linearIndependent.map' (Polynomial.degreeLT ℝ D).subtype
      (Submodule.ker_subtype _)) fun t ↦ (degreeLT.basis ℝ D t).2
  exact ⟨eigval, fun m ↦ ∑ t : Fin D, A t m • Q t, hsys⟩

end GaussSystem

section StructureAndExactness

variable {ι : Type*} [Fintype ι]

private lemma natDegree_prod_X_sub_C_univ {κ : Type*} [Fintype κ] (f : κ → ℝ) :
    (∏ i : κ, (X - C (f i))).natDegree = Fintype.card κ := by
  rw [show (∏ i : κ, (X - C (f i))) = ((Finset.univ.val.map f).map fun a ↦ X - C a).prod from
      by rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl,
    natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]; rfl

private lemma degree_prod_X_sub_C_univ {κ : Type*} [Fintype κ] (f : κ → ℝ) :
    (∏ i : κ, (X - C (f i))).degree = (Fintype.card κ : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_prod_X_sub_C f Finset.univ).ne_zero,
    natDegree_prod_X_sub_C_univ f]

private lemma monic_sub_mem_degreeLT {D : ℕ} {f g : ℝ[X]} (hf : f.Monic) (hg : g.Monic)
    (hfd : f.natDegree = D) (hgd : g.natDegree = D) : f - g ∈ Polynomial.degreeLT ℝ D := by
  rw [Polynomial.mem_degreeLT, degree_lt_iff_coeff_zero]; intro k hk
  rcases eq_or_ne k D with rfl | hkd
  · rw [coeff_sub, show f.coeff k = 1 from hfd ▸ hf.coeff_natDegree,
      show g.coeff k = 1 from hgd ▸ hg.coeff_natDegree, sub_self]
  · have hlt : D < k := lt_of_le_of_ne hk (Ne.symm hkd)
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hfd ▸ hlt),
      coeff_eq_zero_of_natDegree_lt (hgd ▸ hlt), sub_self]

private lemma eq_of_sub_sq_zero {nodes weights : ι → ℝ} {D : ℕ}
    (hsupp : HasDiscreteSupport nodes weights D) {p q : ℝ[X]}
    (hpq : p - q ∈ Polynomial.degreeLT ℝ D)
    (h0 : discreteMeasureEval nodes weights ((p - q) ^ 2) = 0) : p = q := by
  by_contra hne; exact (discreteMeasureEval_sq_pos_of_mem_degreeLT hsupp hpq
    (sub_ne_zero.mpr hne)).ne' h0

private theorem isDiscreteGaussSystem_ne_zero
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly) (m : Fin D) : poly m ≠ 0 :=
  fun hm0 ↦ by have h1 := hsys.orthonormal m m; simp [hm0] at h1

private theorem isDiscreteGaussSystem_linearIndependent
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly) : LinearIndependent ℝ poly := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have h0 : discreteMeasureEval nodes weights ((∑ m : Fin D, c m • poly m) * poly s) = 0 := by
    rw [hc, zero_mul, discreteMeasureEval_zero]
  rw [Finset.sum_mul, discreteMeasureEval_sum, Finset.sum_eq_single s
    (fun m _ hms ↦ by
      rw [smul_mul_assoc, discreteMeasureEval_smul, hsys.orthonormal m s]; simp [hms])
    (fun hs ↦ (hs (Finset.mem_univ s)).elim), smul_mul_assoc, discreteMeasureEval_smul,
    hsys.orthonormal s s] at h0
  simp only [↓reduceIte, mul_one] at h0; exact h0

private theorem mem_span_poly_of_mem_degreeLT
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ D) :
    ∃ c : Fin D → ℝ, q = ∑ m : Fin D, c m • poly m := by
  let bVec : Fin D → Polynomial.degreeLT ℝ D := fun m ↦ ⟨poly m, hsys.mem_degreeLT m⟩
  let B := basisOfLinearIndependentOfCardEqFinrank' bVec
    (Fintype.linearIndependent_iff.mpr fun c hc m ↦
      (Fintype.linearIndependent_iff.mp (isDiscreteGaussSystem_linearIndependent hsys)) c
        (by simpa [bVec] using congrArg Subtype.val hc) m)
    (by rw [Module.finrank_eq_card_basis (degreeLT.basis ℝ D)])
  exact ⟨fun m ↦ B.repr ⟨q, hq⟩ m,
    by simpa [bVec, B] using (congrArg Subtype.val (B.sum_repr ⟨q, hq⟩)).symm⟩

private theorem discreteMeasureEval_nodal_mul_eq_zero
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly) (m : Fin D)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ D) :
    discreteMeasureEval nodes weights (((X - C (eigval m)) * poly m) * q) = 0 := by
  obtain ⟨c, rfl⟩ := mem_span_poly_of_mem_degreeLT hsys hq
  rw [Finset.mul_sum, discreteMeasureEval_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [mul_smul_comm, discreteMeasureEval_smul, sub_mul, sub_mul, discreteMeasureEval_sub,
    hsys.weighted_ortho m s, C_mul', smul_mul_assoc, discreteMeasureEval_smul, hsys.orthonormal m s]
  split_ifs with hms <;> simp [hms]

private theorem nodal_factor_not_mem_degreeLT
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsupp : HasDiscreteSupport nodes weights D)
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly) (m : Fin D) :
    (X - C (eigval m)) * poly m ∉ Polynomial.degreeLT ℝ D := fun hmem ↦ by
  linarith [show discreteMeasureEval nodes weights (((X - C (eigval m)) * poly m) ^ 2) = 0 by
      rw [sq]; exact discreteMeasureEval_nodal_mul_eq_zero hsys m hmem,
    discreteMeasureEval_sq_pos_of_mem_degreeLT hsupp hmem
      (mul_ne_zero (X_sub_C_ne_zero (eigval m)) (isDiscreteGaussSystem_ne_zero hsys m))]

private theorem natDegree_nodal_factor
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsupp : HasDiscreteSupport nodes weights D)
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly) (m : Fin D) :
    ((X - C (eigval m)) * poly m).natDegree = D := by
  have hm_nd : (poly m).natDegree < D := by
    have hm_deg := Polynomial.mem_degreeLT.mp (hsys.mem_degreeLT m)
    rwa [degree_eq_natDegree (isDiscreteGaussSystem_ne_zero hsys m), Nat.cast_lt] at hm_deg
  have hle : ((X - C (eigval m)) * poly m).natDegree ≤ D := by
    have h := natDegree_mul_le (p := X - C (eigval m)) (q := poly m)
    rw [natDegree_X_sub_C] at h; omega
  have hge : D ≤ ((X - C (eigval m)) * poly m).natDegree := by
    by_contra hlt; push Not at hlt
    exact nodal_factor_not_mem_degreeLT hsupp hsys m
      (Polynomial.mem_degreeLT.mpr (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt)))
  exact le_antisymm hle hge

/-- Every basis polynomial `poly m` of a `D`-point discrete Gauss system has natural degree
`D - 1`. -/
theorem IsDiscreteGaussSystem.natDegree_eq
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) (m : Fin D) :
    (poly m).natDegree = D - 1 := by
  have hnd := natDegree_nodal_factor hsupp hsys m
  have hmul := natDegree_mul (X_sub_C_ne_zero (eigval m)) (isDiscreteGaussSystem_ne_zero hsys m)
  rw [natDegree_X_sub_C] at hmul; omega

private theorem nodal_factor_proportional
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsupp : HasDiscreteSupport nodes weights D)
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly) (m s : Fin D) :
    C (((X - C (eigval s)) * poly s).leadingCoeff) * ((X - C (eigval m)) * poly m) =
      C (((X - C (eigval m)) * poly m).leadingCoeff) * ((X - C (eigval s)) * poly s) := by
  set rm : ℝ[X] := (X - C (eigval m)) * poly m
  set rs : ℝ[X] := (X - C (eigval s)) * poly s
  have hrm_lc : rm.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (mul_ne_zero (X_sub_C_ne_zero (eigval m)) (isDiscreteGaussSystem_ne_zero hsys m))
  have hrs_lc : rs.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (mul_ne_zero (X_sub_C_ne_zero (eigval s)) (isDiscreteGaussSystem_ne_zero hsys s))
  set fm : ℝ[X] := C rm.leadingCoeff⁻¹ * rm
  set fs : ℝ[X] := C rs.leadingCoeff⁻¹ * rs
  have hdiff_mem : fm - fs ∈ Polynomial.degreeLT ℝ D := monic_sub_mem_degreeLT
    (by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hrm_lc])
    (by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hrs_lc])
    ((natDegree_C_mul (inv_ne_zero hrm_lc)).trans (natDegree_nodal_factor hsupp hsys m))
    ((natDegree_C_mul (inv_ne_zero hrs_lc)).trans (natDegree_nodal_factor hsupp hsys s))
  have hsc := congrArg (C (rs.leadingCoeff * rm.leadingCoeff) * ·)
    (eq_of_sub_sq_zero hsupp hdiff_mem <| by
      rw [sq, show (fm - fs) * (fm - fs) = C rm.leadingCoeff⁻¹ * (rm * (fm - fs)) -
          C rs.leadingCoeff⁻¹ * (rs * (fm - fs)) from by simp only [fm, fs]; ring,
        discreteMeasureEval_sub, discreteMeasureEval_C_mul, discreteMeasureEval_C_mul,
        discreteMeasureEval_nodal_mul_eq_zero hsys m hdiff_mem,
        discreteMeasureEval_nodal_mul_eq_zero hsys s hdiff_mem]; ring)
  simp only [fm, fs, ← mul_assoc, ← map_mul] at hsc
  rw [mul_assoc, mul_inv_cancel₀ hrm_lc, mul_one, mul_comm rs.leadingCoeff rm.leadingCoeff,
    mul_assoc, mul_inv_cancel₀ hrs_lc, mul_one] at hsc; exact hsc

/-- All eigenvalues (quadrature nodes) of a `D`-point discrete Gauss system are pairwise
distinct. -/
theorem IsDiscreteGaussSystem.injective_eigval
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) :
    Function.Injective eigval := by
  intro m s hms
  have hprop := nodal_factor_proportional hsupp hsys m s
  rw [hms] at hprop
  set a : ℝ := ((X - C (eigval s)) * poly s).leadingCoeff
  set b : ℝ := ((X - C (eigval s)) * poly m).leadingCoeff
  have hpoly : C a * poly m = C b * poly s := mul_left_cancel₀ (X_sub_C_ne_zero (eigval s)) <| by
    rw [show (X - C (eigval s)) * (C a * poly m) = C a * ((X - C (eigval s)) * poly m) by ring,
      hprop]; ring
  by_contra hne
  let c : Fin D → ℝ := fun k ↦ (if k = m then a else 0) + (if k = s then -b else 0)
  have hc0 : ∑ k : Fin D, c k • poly k = 0 := by
    simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, smul_eq_C_mul, map_neg, neg_mul, hpoly]; ring
  have hcm := (Fintype.linearIndependent_iff.mp (isDiscreteGaussSystem_linearIndependent hsys))
    c hc0 m
  simp only [c, ↓reduceIte, hne, add_zero] at hcm
  exact leadingCoeff_ne_zero.mpr
    (mul_ne_zero (X_sub_C_ne_zero _) (isDiscreteGaussSystem_ne_zero hsys s)) hcm

/-- Each `poly m` vanishes at every other eigenvalue `eigval s` (`s ≠ m`). -/
theorem IsDiscreteGaussSystem.eval_eq_zero_of_ne
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) {s m : Fin D} (hsm : s ≠ m) :
    (poly m).eval (eigval s) = 0 := by
  have hprop := congrArg (eval (eigval s)) (nodal_factor_proportional hsupp hsys m s)
  simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero] at hprop
  have hcs_ne : ((X - C (eigval s)) * poly s).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (mul_ne_zero (X_sub_C_ne_zero _) (isDiscreteGaussSystem_ne_zero hsys s))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprop).resolve_left hcs_ne)).resolve_left
    (sub_ne_zero.mpr fun h ↦ hsm (hsys.injective_eigval hsupp h))

/-- Each `poly m` is nonzero at its own eigenvalue `eigval m`. -/
theorem IsDiscreteGaussSystem.eval_self_ne_zero
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) (m : Fin D) :
    (poly m).eval (eigval m) ≠ 0 := fun hm0 ↦
  isDiscreteGaussSystem_ne_zero hsys m <|
    eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ (hsys.injective_eigval hsupp).injOn
      (by rw [Finset.card_univ, Fintype.card_fin]
          exact Polynomial.mem_degreeLT.mp (hsys.mem_degreeLT m))
      fun s _ ↦ by
        rcases eq_or_ne s m with rfl | hsm <;> [exact hm0; exact hsys.eval_eq_zero_of_ne hsupp hsm]

/-- Each basis polynomial `poly m` is a nonzero constant multiple of the `m`-th Lagrange basis
polynomial at the eigenvalues `eigval`. -/
theorem IsDiscreteGaussSystem.eq_C_mul_lagrange_basis
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) (m : Fin D) :
    poly m = C ((poly m).eval (eigval m)) * Lagrange.basis Finset.univ eigval m := by
  have hinj : Set.InjOn eigval (Finset.univ : Finset (Fin D)) :=
    (hsys.injective_eigval hsupp).injOn
  refine eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj
    (by rw [Finset.card_univ, Fintype.card_fin]
        exact Polynomial.mem_degreeLT.mp (hsys.mem_degreeLT m))
    (by rw [degree_C_mul (hsys.eval_self_ne_zero hsupp m),
          Lagrange.degree_basis hinj (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
        exact WithBot.coe_lt_coe.mpr (Nat.sub_lt m.pos one_pos))
    fun s _ ↦ by
      rw [eval_mul, eval_C]
      rcases eq_or_ne s m with rfl | hsm
      · rw [Lagrange.eval_basis_self hinj (Finset.mem_univ s), mul_one]
      · rw [hsys.eval_eq_zero_of_ne hsupp hsm,
          Lagrange.eval_basis_of_ne hsm.symm (Finset.mem_univ s), mul_zero]

/-- The Christoffel-type Gaussian quadrature weight `((poly m).eval (eigval m) ^ 2)⁻¹` associated
to the `m`-th node `eigval m`. -/
def discreteGaussWeight {D : ℕ} (poly : Fin D → ℝ[X]) (eigval : Fin D → ℝ) (m : Fin D) : ℝ :=
  ((poly m).eval (eigval m) ^ 2)⁻¹

/-- Definitional expansion of `Polynomial.discreteGaussWeight`. -/
theorem discreteGaussWeight_def {D : ℕ} (poly : Fin D → ℝ[X]) (eigval : Fin D → ℝ) (m : Fin D) :
    discreteGaussWeight poly eigval m = ((poly m).eval (eigval m) ^ 2)⁻¹ := by rfl

/-- Positivity of `Polynomial.discreteGaussWeight` whenever `(poly m).eval (eigval m) ≠ 0`. -/
theorem discreteGaussWeight_pos {D : ℕ} {poly : Fin D → ℝ[X]} {eigval : Fin D → ℝ} {m : Fin D}
    (hm : (poly m).eval (eigval m) ≠ 0) : 0 < discreteGaussWeight poly eigval m := by
  rw [discreteGaussWeight_def]; exact inv_pos.mpr (sq_pos_of_ne_zero hm)

/-- Every discrete Gaussian quadrature weight is strictly positive. -/
theorem IsDiscreteGaussSystem.discreteGaussWeight_pos
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) (m : Fin D) :
    0 < discreteGaussWeight poly eigval m :=
  Polynomial.discreteGaussWeight_pos (hsys.eval_self_ne_zero hsupp m)

private theorem discreteMeasureEval_lagrange_basis
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) (m : Fin D) :
    discreteMeasureEval nodes weights (Lagrange.basis Finset.univ eigval m) =
      discreteGaussWeight poly eigval m := by
  have hinj : Set.InjOn eigval (Finset.univ : Finset (Fin D)) :=
    (hsys.injective_eigval hsupp).injOn
  have hlag : ∀ k : Fin D,
      Lagrange.basis Finset.univ eigval k = C (((poly k).eval (eigval k))⁻¹) * poly k := fun k ↦ by
    conv_rhs => arg 2; rw [hsys.eq_C_mul_lagrange_basis hsupp k]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hsys.eval_self_ne_zero hsupp k), map_one, one_mul]
  rw [show Lagrange.basis Finset.univ eigval m =
      ∑ s : Fin D, Lagrange.basis Finset.univ eigval m * Lagrange.basis Finset.univ eigval s from
    by rw [← Finset.mul_sum, Lagrange.sum_basis hinj ⟨m, Finset.mem_univ m⟩, mul_one],
    discreteMeasureEval_sum, Finset.sum_eq_single m (fun s _ hsm ↦ by
      rw [hlag m, hlag s, show (C ((poly m).eval (eigval m))⁻¹ * poly m) *
          (C ((poly s).eval (eigval s))⁻¹ * poly s) =
        C (((poly m).eval (eigval m))⁻¹ * ((poly s).eval (eigval s))⁻¹) * (poly m * poly s)
        from by rw [map_mul]; ring, discreteMeasureEval_C_mul, hsys.orthonormal m s]
      simp [hsm.symm]) (fun hm ↦ (hm (Finset.mem_univ m)).elim), hlag m,
    show (C ((poly m).eval (eigval m))⁻¹ * poly m) * (C ((poly m).eval (eigval m))⁻¹ * poly m) =
      C ((((poly m).eval (eigval m)) ^ 2)⁻¹) * (poly m * poly m) from by
      rw [← inv_pow, sq, map_mul]; ring,
    discreteMeasureEval_C_mul, hsys.orthonormal m m]; simp [discreteGaussWeight_def]

private theorem nodal_poly_eq_C_mul_nodal_factor
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) (m : Fin D) :
    (∏ s : Fin D, (X - C (eigval s))) =
      C (((X - C (eigval m)) * poly m).leadingCoeff⁻¹) * ((X - C (eigval m)) * poly m) := by
  set ω : ℝ[X] := ∏ s : Fin D, (X - C (eigval s))
  set rm : ℝ[X] := (X - C (eigval m)) * poly m
  have hinj : Set.InjOn eigval (Finset.univ : Finset (Fin D)) :=
    (hsys.injective_eigval hsupp).injOn
  have hω_deg : ω.degree = (D : WithBot ℕ) := (degree_prod_X_sub_C_univ eigval).trans (by simp)
  have hrm_ne : rm ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero (eigval m)) (isDiscreteGaussSystem_ne_zero hsys m)
  have hrm_lc : rm.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hrm_ne
  refine eq_of_degree_le_of_eval_index_eq Finset.univ hinj
    (by rw [Finset.card_univ, Fintype.card_fin, hω_deg])
    (by rw [hω_deg, degree_C_mul (inv_ne_zero hrm_lc), degree_eq_natDegree hrm_ne,
      natDegree_nodal_factor hsupp hsys m])
    (by rw [(monic_prod_X_sub_C eigval Finset.univ).leadingCoeff, leadingCoeff_mul,
      leadingCoeff_C, inv_mul_cancel₀ hrm_lc]) fun s _ ↦ ?_
  rw [show ω.eval (eigval s) = 0 from by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp)]
  simp only [rm, eval_mul, eval_C, eval_sub, eval_X]
  rcases eq_or_ne s m with rfl | hsm <;>
    [simp; rw [hsys.eval_eq_zero_of_ne hsupp hsm, mul_zero, mul_zero]]

private theorem discreteMeasureEval_nodal_poly_mul_eq_zero {nodes weights : ι → ℝ} {D : ℕ}
    (hD : 1 ≤ D) {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLT ℝ D) :
    discreteMeasureEval nodes weights ((∏ s : Fin D, (X - C (eigval s))) * q) = 0 := by
  rw [nodal_poly_eq_C_mul_nodal_factor hsys hsupp ⟨0, hD⟩, mul_assoc, discreteMeasureEval_C_mul,
    discreteMeasureEval_nodal_mul_eq_zero hsys ⟨0, hD⟩ hq, mul_zero]

/-- **Gaussian quadrature exactness up to degree `2 * D - 1`**: for every polynomial `p : ℝ[X]` of
natural degree at most `2 * D - 1` (`1 ≤ D`), the discrete weighted measure `μ(p)` equals the
`D`-point quadrature sum at nodes `eigval` with weights `discreteGaussWeight poly eigval`. -/
theorem IsDiscreteGaussSystem.discreteMeasureEval_eq_sum_gaussWeight {nodes weights : ι → ℝ}
    {D : ℕ} (hD : 1 ≤ D) {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * D - 1) :
    discreteMeasureEval nodes weights p =
      ∑ m : Fin D, discreteGaussWeight poly eigval m * p.eval (eigval m) := by
  let ω : ℝ[X] := ∏ s : Fin D, (X - C (eigval s))
  have hω_monic : ω.Monic := monic_prod_X_sub_C eigval Finset.univ
  let q : ℝ[X] := p /ₘ ω
  let r : ℝ[X] := p %ₘ ω
  have hp_eq : p = r + ω * q := (modByMonic_add_div p ω).symm
  have hω_deg : ω.degree = (D : WithBot ℕ) := (degree_prod_X_sub_C_univ eigval).trans (by simp)
  have hr_mem : r ∈ Polynomial.degreeLT ℝ D := by
    rw [Polynomial.mem_degreeLT, ← hω_deg]; exact degree_modByMonic_lt p hω_monic
  have hq_mem : q ∈ Polynomial.degreeLT ℝ D := by
    by_cases hq0 : q = 0
    · rw [hq0]; exact (Polynomial.degreeLT ℝ D).zero_mem
    · have hr_lt : r.degree < (ω * q).degree := (degree_modByMonic_lt p hω_monic).trans_le <| by
        rw [degree_mul'
            (by rw [hω_monic.leadingCoeff, one_mul]; exact leadingCoeff_ne_zero.mpr hq0),
          degree_eq_natDegree hq0]
        exact le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (Nat.zero_le _))
      have hωq_nd : (ω * q).natDegree ≤ p.natDegree := (natDegree_eq_of_degree_eq <| by
        rw [hp_eq, add_comm]; exact degree_add_eq_left_of_degree_lt hr_lt).ge
      have hmul_nd : (ω * q).natDegree = D + q.natDegree := by
        rw [natDegree_mul hω_monic.ne_zero hq0,
          (natDegree_prod_X_sub_C_univ eigval).trans (Fintype.card_fin D)]
      rw [Polynomial.mem_degreeLT, degree_eq_natDegree hq0, Nat.cast_lt]; omega
  have hinj : Set.InjOn eigval (Finset.univ : Finset (Fin D)) :=
    (hsys.injective_eigval hsupp).injOn
  have hr_interp :
      r = ∑ m : Fin D, C (r.eval (eigval m)) * Lagrange.basis Finset.univ eigval m := by
    simpa [Lagrange.interpolate_apply] using Lagrange.eq_interpolate hinj (by
      rw [Finset.card_univ, Fintype.card_fin]; exact Polynomial.mem_degreeLT.mp hr_mem)
  rw [show discreteMeasureEval nodes weights p = discreteMeasureEval nodes weights r by
    rw [hp_eq, discreteMeasureEval_add,
      discreteMeasureEval_nodal_poly_mul_eq_zero hD hsys hsupp hq_mem, add_zero]]
  conv_lhs => rw [hr_interp, discreteMeasureEval_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [discreteMeasureEval_C_mul, discreteMeasureEval_lagrange_basis hsys hsupp m,
    show r.eval (eigval m) = p.eval (eigval m) by
      rw [hp_eq, eval_add, eval_mul, show ω.eval (eigval m) = 0 from by
        rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp),
        zero_mul, add_zero], mul_comm]

/-- The Gaussian quadrature weights sum to the total mass `discreteMeasureEval nodes weights 1`. -/
theorem IsDiscreteGaussSystem.sum_discreteGaussWeight {nodes weights : ι → ℝ} {D : ℕ}
    (hD : 1 ≤ D) {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) :
    ∑ m : Fin D, discreteGaussWeight poly eigval m = discreteMeasureEval nodes weights 1 := by
  simpa using (hsys.discreteMeasureEval_eq_sum_gaussWeight hD hsupp (p := 1) (by simp)).symm

/-- The square of `discreteMeasureEval nodes weights (poly m)` equals the `m`-th discrete
Gaussian quadrature weight. -/
theorem IsDiscreteGaussSystem.sq_discreteMeasureEval_poly_eq_weight
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hsupp : HasDiscreteSupport nodes weights D) (m : Fin D) :
    discreteMeasureEval nodes weights (poly m) ^ 2 = discreteGaussWeight poly eigval m := by
  have hm_ne := hsys.eval_self_ne_zero hsupp m
  have hmu : discreteMeasureEval nodes weights (poly m) =
      (poly m).eval (eigval m) * discreteGaussWeight poly eigval m := by
    conv_lhs => rw [hsys.eq_C_mul_lagrange_basis hsupp m]
    rw [discreteMeasureEval_C_mul, discreteMeasureEval_lagrange_basis hsys hsupp m]
  rw [hmu, discreteGaussWeight_def, mul_pow, inv_pow]; field_simp [hm_ne]

/-- **Full-support recovery**: when `D = Fintype.card ι`, `nodes` is injective, and every weight
is strictly positive, the eigenvalues `eigval` biject with `nodes`, the quadrature weights agree
with `weights`, and each `poly m` acts as a scaled Kronecker delta on `nodes`. -/
theorem IsDiscreteGaussSystem.fullSupport_equiv [DecidableEq ι]
    {nodes weights : ι → ℝ} {D : ℕ} {eigval : Fin D → ℝ} {poly : Fin D → ℝ[X]}
    (hsys : IsDiscreteGaussSystem nodes weights D eigval poly)
    (hcard : D = Fintype.card ι) (hinj : Function.Injective nodes)
    (hw : ∀ i, 0 < weights i) :
    ∃ e : Fin D ≃ ι, ∀ m : Fin D,
      eigval m = nodes (e m) ∧
      discreteGaussWeight poly eigval m = weights (e m) ∧
      (∀ i : ι, (poly m).eval (nodes i) = if i = e m then (poly m).eval (nodes i) else 0) ∧
      (poly m).eval (nodes (e m)) ^ 2 = (weights (e m))⁻¹ := by
  by_cases hD0 : D = 0
  · subst hD0; exact ⟨(Fintype.equivFinOfCardEq hcard.symm).symm, fun m ↦ Fin.elim0 m⟩
  · have hD : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hsupp : HasDiscreteSupport nodes weights D :=
      ⟨fun i ↦ (hw i).le, Finset.univ, by simp [hcard], hinj.injOn, fun i _ ↦ hw i⟩
    let ω : ℝ[X] := ∏ m : Fin D, (X - C (eigval m))
    let N : ℝ[X] := ∏ i : ι, (X - C (nodes i))
    have hdiff_mem : N - ω ∈ Polynomial.degreeLT ℝ D :=
      monic_sub_mem_degreeLT (monic_prod_X_sub_C nodes Finset.univ)
        (monic_prod_X_sub_C eigval Finset.univ)
        ((natDegree_prod_X_sub_C_univ nodes).trans hcard.symm)
        ((natDegree_prod_X_sub_C_univ eigval).trans (Fintype.card_fin D))
    have hN_eq_ω : N = ω := eq_of_sub_sq_zero hsupp hdiff_mem <| by
      have hN_orth : discreteMeasureEval nodes weights (N * (N - ω)) = 0 := by
        rw [discreteMeasureEval_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [eval_mul, show N.eval (nodes i) = 0 from by
          rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp),
          zero_mul, mul_zero]
      rw [sq, sub_mul, discreteMeasureEval_sub, hN_orth,
        discreteMeasureEval_nodal_poly_mul_eq_zero hD hsys hsupp hdiff_mem, sub_zero]
    have hex_map : ∀ m : Fin D, ∃ i : ι, eigval m = nodes i := fun m ↦ by
      have h0 : N.eval (eigval m) = 0 := by
        rw [hN_eq_ω, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
      rw [eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, _, hi⟩ := h0; exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    choose f hf using hex_map
    let e : Fin D ≃ ι := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun m₁ m₂ hm ↦ hsys.injective_eigval hsupp (by rw [hf m₁, hf m₂, hm]),
        by rw [Fintype.card_fin, hcard]⟩)
    refine ⟨e, fun m ↦ ?_⟩
    have he_eq : eigval m = nodes (e m) := hf m
    have hdelta :
        ∀ i : ι, (poly m).eval (nodes i) = if i = e m then (poly m).eval (nodes i) else 0 := by
      intro i; split_ifs with him
      · rfl
      · rw [show nodes i = eigval (e.symm i) from by
            rw [hf (e.symm i)]; exact congrArg nodes (Equiv.apply_symm_apply e i).symm]
        exact hsys.eval_eq_zero_of_ne hsupp fun h ↦ him (by rw [← h, Equiv.apply_symm_apply])
    have hsq_eq : (poly m).eval (nodes (e m)) ^ 2 = (weights (e m))⁻¹ := by
      have h1 := hsys.orthonormal m m
      simp only [↓reduceIte, discreteMeasureEval_def, eval_mul] at h1
      rw [Finset.sum_eq_single (e m) (fun i _ him ↦ by rw [hdelta i]; simp [him])
        (fun hm ↦ (hm (Finset.mem_univ (e m))).elim), ← sq] at h1
      have hw_ne : weights (e m) ≠ 0 := (hw (e m)).ne'; field_simp [hw_ne]; linarith
    exact ⟨he_eq, by rw [discreteGaussWeight_def, he_eq, hsq_eq, inv_inv], hdelta, hsq_eq⟩

end StructureAndExactness

section Witness

/-- Concrete non-degenerate `Fin 3` support witness of order `D = 2` with nodes `![-1, 0, 1]` and
weights `![1, 2, 1]`. -/
theorem hasDiscreteSupport_finThree_witness :
    HasDiscreteSupport ![-1, 0, 1] ![1, 2, 1] 2 := by
  refine ⟨fun i ↦ ?_, {(0 : Fin 3), 1}, by decide, ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> norm_num
  · intro i hi j hj hij; fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp_all

/-- Concrete `D = 2` discrete Gauss system witness on nodes `![-1, 0, 1]` and weights `![1, 2, 1]`,
with nodes `± √2 / 2`, equal Christoffel weights `2`, exact integration through degree `3`, and
strict failure of exactness at `X ^ 4`. -/
theorem isDiscreteGaussSystem_finThree_two_witness :
    let nodes : Fin 3 → ℝ := ![-1, 0, 1]
    let weights : Fin 3 → ℝ := ![1, 2, 1]
    let eigval : Fin 2 → ℝ := ![-(Real.sqrt 2 / 2), Real.sqrt 2 / 2]
    let poly : Fin 2 → ℝ[X] :=
      ![C (Real.sqrt 2 / 4) - C (1 / 2) * X, C (Real.sqrt 2 / 4) + C (1 / 2) * X]
    IsDiscreteGaussSystem nodes weights 2 eigval poly ∧
      (∀ m : Fin 2, discreteGaussWeight poly eigval m = 2) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 3 →
        discreteMeasureEval nodes weights p =
          ∑ m : Fin 2, discreteGaussWeight poly eigval m * p.eval (eigval m)) ∧
      discreteMeasureEval nodes weights (X ^ 4) ≠
        ∑ m : Fin 2, discreteGaussWeight poly eigval m * (X ^ 4).eval (eigval m) := by
  dsimp only
  set nodes : Fin 3 → ℝ := ![-1, 0, 1]
  set weights : Fin 3 → ℝ := ![1, 2, 1]
  set eigval : Fin 2 → ℝ := ![-(Real.sqrt 2 / 2), Real.sqrt 2 / 2]
  set poly : Fin 2 → ℝ[X] :=
    ![C (Real.sqrt 2 / 4) - C (1 / 2) * X, C (Real.sqrt 2 / 4) + C (1 / 2) * X]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsys : IsDiscreteGaussSystem nodes weights 2 eigval poly := by
    refine IsDiscreteGaussSystem.mk (fun m ↦ ?_) (fun s m ↦ ?_) (fun s m ↦ ?_)
    · fin_cases m <;> rw [Polynomial.mem_degreeLT] <;>
        first
        | exact (degree_sub_le _ _).trans_lt (max_lt
            (degree_C_le.trans_lt (by decide)) ((degree_C_mul_X_le _).trans_lt (by decide)))
        | exact (degree_add_le _ _).trans_lt (max_lt
            (degree_C_le.trans_lt (by decide)) ((degree_C_mul_X_le _).trans_lt (by decide)))
    · fin_cases s <;> fin_cases m <;>
        simp [discreteMeasureEval_def, Fin.sum_univ_three, nodes, weights, poly] <;> nlinarith [hsq]
    · fin_cases s <;> fin_cases m <;>
        simp [discreteMeasureEval_def, Fin.sum_univ_three, nodes, weights, eigval, poly] <;>
        nlinarith [hsq]
  have hwt : ∀ m : Fin 2, discreteGaussWeight poly eigval m = 2 := by
    intro m; fin_cases m <;> simp only [discreteGaussWeight_def]
    · have h0 : (poly 0).eval (eigval 0) ^ 2 = (1 / 2 : ℝ) := by
        simp [poly, eigval]; nlinarith [hsq]
      change ((poly 0).eval (eigval 0) ^ 2)⁻¹ = 2; rw [h0]; norm_num
    · have h1 : (poly 1).eval (eigval 1) ^ 2 = (1 / 2 : ℝ) := by
        simp [poly, eigval]; nlinarith [hsq]
      change ((poly 1).eval (eigval 1) ^ 2)⁻¹ = 2; rw [h1]; norm_num
  have hexact : ∀ p : ℝ[X], p.natDegree ≤ 3 → discreteMeasureEval nodes weights p =
      ∑ m : Fin 2, discreteGaussWeight poly eigval m * p.eval (eigval m) := fun p hp ↦
    hsys.discreteMeasureEval_eq_sum_gaussWeight (by norm_num) hasDiscreteSupport_finThree_witness hp
  have hsharp : discreteMeasureEval nodes weights (X ^ 4) ≠
      ∑ m : Fin 2, discreteGaussWeight poly eigval m * (X ^ 4).eval (eigval m) := by
    rw [show discreteMeasureEval nodes weights (X ^ 4) = 2 by
          simp [discreteMeasureEval_def, Fin.sum_univ_three, nodes, weights]; norm_num,
        show (∑ m : Fin 2, discreteGaussWeight poly eigval m * (X ^ 4).eval (eigval m)) = 1 by
          rw [Fin.sum_univ_two, hwt 0, hwt 1]; simp [eigval]
          nlinarith [hsq, show (Real.sqrt 2 / 2) ^ 4 = (1 / 4 : ℝ) by nlinarith [hsq]]]
    norm_num
  exact ⟨hsys, hwt, hexact, hsharp⟩

end Witness

end Polynomial
