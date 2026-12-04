/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Symmetric Positive Matrix Scaling and Out-of-Sample Kernel Barycenters

This module develops symmetric positive diagonal matrix scaling (`D(v) R D(v)`, symmetric
Sinkhorn–Knopp / DAD congruence) for symmetric nonnegative real matrices with strictly positive
diagonal, together with out-of-sample kernel probability weights and ensemble convex-hull
containment:

1. **Symmetric diagonal congruence (`Matrix.dadScale`)**: entrywise symmetric scaling
   `v i * R i j * v j` defined without decidable equality, matrix factorization
   `diagonal v * R * diagonal v`, multiplicative semigroup action, transposition and symmetry
   preservation, and entrywise nonnegativity and positivity laws.
2. **Uniform positive symmetric scaling (`Matrix.IsUniformDADScaling`)**: positive scaling vectors
   achieving constant row and column sums `c`, symmetry reduction to row sums, total entry mass
   `Fintype.card ι * c`, square-root target rescaling `v ↦ √a • v`, and doubly stochastic
   realization at `c = 1`.
3. **Variational existence and global uniqueness (`Matrix.existsUnique_isUniformDADScaling`)**:
   global vector-level uniqueness via strict exponential monotonicity on logarithmic potentials
   (`Matrix.IsUniformDADScaling.eq`), coercive variational existence on the zero-sum hyperplane,
   the canonical scaling vector `Matrix.uniformDADScalingVec`, and the uniform marginal
   normalization `c = (Fintype.card ι : ℝ)⁻¹` of total mass `1`.
4. **Out-of-sample kernel probability weights (`Matrix.dadOutOfSampleWeights`)**: normalized kernel
   weights `(v i * r i) / ∑ j, v j * r j`, positivity, unit sum, bundled standard-simplex
   membership (`Convexity.StdSimplex`), invariance under nonzero scalar rescaling, in-sample row
   consistency with `Matrix.dadScale`, and convex-hull containment
   `∑ i, dadOutOfSampleWeights v r i • X i ∈ convexHull ℝ (Set.range X)`.
5. **Sharpness and rational benchmark witnesses**: non-uniqueness on the `2 × 2` swap matrix
   `Matrix.of ![![0, 1], ![1, 0]]` with zero diagonal, non-existence for `c ≤ 0`, and an explicit
   non-uniform `2 × 2` rational scaling witness.

## Main declarations

* `Matrix.dadScale`, `Matrix.dadScale_def`, `Matrix.dadScale_apply`,
  `Matrix.dadScale_eq_diagonal_mul_mul_diagonal`, `Matrix.dadScale_one`, `Matrix.dadScale_mul_vec`,
  `Matrix.transpose_dadScale`, `Matrix.IsSymm.dadScale`, `Matrix.dadScale_nonneg`,
  `Matrix.dadScale_pos`, `Matrix.dadScale_diag_pos`.
* `Matrix.IsUniformDADScaling`, `Matrix.isUniformDADScaling_def`, `Matrix.isUniformDADScaling_iff`,
  `Matrix.isUniformDADScaling_iff_of_isSymm`, `Matrix.IsUniformDADScaling.smul_target`,
  `Matrix.IsUniformDADScaling.sum_sum_dadScale`,
  `Matrix.IsUniformDADScaling.dadScale_mem_doublyStochastic`.
* `Matrix.IsUniformDADScaling.eq`, `Matrix.exists_isUniformDADScaling`,
  `Matrix.existsUnique_isUniformDADScaling`, `Matrix.uniformDADScalingVec`,
  `Matrix.uniformDADScalingVec_spec`, `Matrix.eq_uniformDADScalingVec_of_isUniformDADScaling`,
  `Matrix.existsUnique_isUniformDADScaling_inv_card`,
  `Matrix.sum_sum_dadScale_uniformDADScalingVec_inv_card`.
* `Matrix.dadOutOfSampleWeights`, `Matrix.dadOutOfSampleStdSimplex`,
  `Matrix.dadOutOfSampleWeights_mem_stdSimplex`, `Matrix.dadOutOfSampleWeights_row_eq`,
  `Matrix.sum_dadOutOfSampleWeights_smul_mem_convexHull`.
* `Matrix.isUniformDADScaling_swapMatrixFinTwo_one`,
  `Matrix.isUniformDADScaling_swapMatrixFinTwo_two_half`,
  `Matrix.not_existsUnique_isUniformDADScaling_swapMatrixFinTwo`,
  `Matrix.not_exists_isUniformDADScaling_of_nonpos`,
  `Matrix.uniformDADScalingVec_benchmarkMatrixFinTwo_eq`.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Symmetric diagonal congruence (`dadScale`) -/

section Congruence

/-- Symmetric diagonal congruence of a square matrix `R` by a vector `v`, with `(i, j)` entry
`(v i * R i j) * v j`, defined without requiring decidable equality on the index type `ι`. -/
def dadScale {ι α : Type*} [Mul α] (R : Matrix ι ι α) (v : ι → α) : Matrix ι ι α :=
  Matrix.of fun i j ↦ v i * R i j * v j

/-- Defining matrix formula for `Matrix.dadScale`. -/
lemma dadScale_def {ι α : Type*} [Mul α] (R : Matrix ι ι α) (v : ι → α) :
    R.dadScale v = Matrix.of fun i j ↦ v i * R i j * v j := by
  rfl

@[simp, grind =]
lemma dadScale_apply {ι α : Type*} [Mul α] (R : Matrix ι ι α) (v : ι → α) (i j : ι) :
    R.dadScale v i j = v i * R i j * v j := by
  rfl

/-- Over a finite index type with decidable equality and a semiring of scalars, `R.dadScale v`
coincides with the matrix product `diagonal v * R * diagonal v`. -/
lemma dadScale_eq_diagonal_mul_mul_diagonal {ι α : Type*} [Fintype ι] [DecidableEq ι] [Semiring α]
    (R : Matrix ι ι α) (v : ι → α) :
    R.dadScale v = diagonal v * R * diagonal v := by
  ext i j; simp [diagonal_mul, mul_diagonal]

/-- Scaling by the all-ones vector `1` leaves `R` unchanged. -/
@[simp]
lemma dadScale_one {ι α : Type*} [MulOneClass α] (R : Matrix ι ι α) : R.dadScale 1 = R := by
  ext i j; simp

/-- Symmetric scaling of the zero matrix is the zero matrix. -/
@[simp]
lemma zero_dadScale {ι α : Type*} [MulZeroClass α] (v : ι → α) :
    (0 : Matrix ι ι α).dadScale v = 0 := by
  ext i j; simp

/-- Symmetric scaling of any matrix by the zero vector is the zero matrix. -/
@[simp]
lemma dadScale_zero {ι α : Type*} [MulZeroClass α] (R : Matrix ι ι α) : R.dadScale 0 = 0 := by
  ext i j; simp

/-- Over a commutative semigroup, scaling by `v * w` equals scaling by `v` and then by `w`. -/
lemma dadScale_mul_vec {ι α : Type*} [CommSemigroup α] (R : Matrix ι ι α) (v w : ι → α) :
    R.dadScale (v * w) = (R.dadScale v).dadScale w := by
  ext i j; simp only [dadScale_apply, Pi.mul_apply]; ac_rfl

/-- Over a commutative semigroup, transposition commutes with `Matrix.dadScale`. -/
lemma transpose_dadScale {ι α : Type*} [CommSemigroup α] (R : Matrix ι ι α) (v : ι → α) :
    (R.dadScale v)ᵀ = Rᵀ.dadScale v := by
  ext i j; simp only [transpose_apply, dadScale_apply]; ac_rfl

/-- Over a commutative semigroup, symmetric diagonal congruence preserves matrix symmetry. -/
lemma IsSymm.dadScale {ι α : Type*} [CommSemigroup α] {R : Matrix ι ι α} (hR : R.IsSymm)
    (v : ι → α) : (R.dadScale v).IsSymm := by
  rw [IsSymm, transpose_dadScale, hR.eq]

/-- Over an ordered semiring, nonnegative matrices scaled by nonnegative vectors remain
nonnegative. -/
lemma dadScale_nonneg {ι α : Type*} [Semiring α] [PartialOrder α] [IsOrderedRing α]
    {R : Matrix ι ι α} {v : ι → α} (hR : ∀ i j, 0 ≤ R i j) (hv : ∀ i, 0 ≤ v i) (i j : ι) :
    0 ≤ R.dadScale v i j :=
  mul_nonneg (mul_nonneg (hv i) (hR i j)) (hv j)

/-- Over a strictly ordered semiring, strictly positive matrices scaled by strictly positive
vectors remain entrywise strictly positive. -/
lemma dadScale_pos {ι α : Type*} [Semiring α] [PartialOrder α] [IsStrictOrderedRing α]
    {R : Matrix ι ι α} {v : ι → α} (hR : ∀ i j, 0 < R i j) (hv : ∀ i, 0 < v i) (i j : ι) :
    0 < R.dadScale v i j :=
  mul_pos (mul_pos (hv i) (hR i j)) (hv j)

/-- Scaling by a strictly positive vector preserves strict positivity of diagonal entries. -/
lemma dadScale_diag_pos {ι α : Type*} [Semiring α] [PartialOrder α] [IsStrictOrderedRing α]
    {R : Matrix ι ι α} {v : ι → α} (hDiag : ∀ i, 0 < R i i) (hv : ∀ i, 0 < v i) (i : ι) :
    0 < R.dadScale v i i :=
  mul_pos (mul_pos (hv i) (hDiag i)) (hv i)

end Congruence

/-! ### 2. Uniform positive symmetric scaling (`IsUniformDADScaling`) -/

section UniformScaling

variable {ι : Type*} [Fintype ι]

/-- A vector `v : ι → ℝ` is a uniform positive symmetric `c`-scaling of `R : Matrix ι ι ℝ` if `v`
is entrywise strictly positive and every row sum and column sum of `R.dadScale v` equals `c`. -/
def IsUniformDADScaling (R : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) : Prop :=
  (∀ i, 0 < v i) ∧ (∀ i, ∑ j, R.dadScale v i j = c) ∧ (∀ j, ∑ i, R.dadScale v i j = c)

/-- Defining proposition for `Matrix.IsUniformDADScaling`. -/
lemma isUniformDADScaling_def (R : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    R.IsUniformDADScaling c v =
      ((∀ i, 0 < v i) ∧ (∀ i, ∑ j, R.dadScale v i j = c) ∧
        (∀ j, ∑ i, R.dadScale v i j = c)) := by
  rfl

@[simp, grind =]
lemma isUniformDADScaling_iff {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ} :
    R.IsUniformDADScaling c v ↔
      (∀ i, 0 < v i) ∧ (∀ i, ∑ j, R.dadScale v i j = c) ∧
        (∀ j, ∑ i, R.dadScale v i j = c) := by
  rfl

/-- Every coordinate of a uniform positive symmetric scaling vector is strictly positive. -/
lemma IsUniformDADScaling.pos {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (i : ι) : 0 < v i := hv.1 i

/-- Every coordinate of a uniform positive symmetric scaling vector is nonnegative. -/
lemma IsUniformDADScaling.nonneg {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (i : ι) : 0 ≤ v i := (hv.pos i).le

/-- Every coordinate of a uniform positive symmetric scaling vector is nonzero. -/
lemma IsUniformDADScaling.ne_zero {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (i : ι) : v i ≠ 0 := (hv.pos i).ne'

/-- Every row sum of `R.dadScale v` equals `c` when `R.IsUniformDADScaling c v`. -/
lemma IsUniformDADScaling.row_sum {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (i : ι) : ∑ j, R.dadScale v i j = c := hv.2.1 i

/-- Every column sum of `R.dadScale v` equals `c` when `R.IsUniformDADScaling c v`. -/
lemma IsUniformDADScaling.col_sum {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (j : ι) : ∑ i, R.dadScale v i j = c := hv.2.2 j

/-- For symmetric `R`, `R.IsUniformDADScaling c v` reduces to positivity of `v` and row sums. -/
lemma isUniformDADScaling_iff_of_isSymm {R : Matrix ι ι ℝ} (hSymm : R.IsSymm) {c : ℝ}
    {v : ι → ℝ} :
    R.IsUniformDADScaling c v ↔
      (∀ i, 0 < v i) ∧ (∀ i, ∑ j, R.dadScale v i j = c) := by
  refine ⟨fun h ↦ ⟨h.pos, h.row_sum⟩, fun ⟨hpos, hrow⟩ ↦ ⟨hpos, hrow, fun j ↦ ?_⟩⟩
  have hSymm' : (R.dadScale v).IsSymm := hSymm.dadScale v
  have hswap : ∀ i, R.dadScale v i j = R.dadScale v j i := fun i ↦ hSymm'.apply j i
  simp_rw [hswap]
  exact hrow j

/-- The total sum of all entries of `R.dadScale v` under `R.IsUniformDADScaling c v` equals
`(Fintype.card ι : ℝ) * c`. -/
lemma IsUniformDADScaling.sum_sum_dadScale {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) :
    ∑ i, ∑ j, R.dadScale v i j = (Fintype.card ι : ℝ) * c := by
  simp_rw [hv.row_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Rescaling a uniform `c`-scaling vector `v` by `Real.sqrt a` (`0 < a`) produces a uniform
`(a * c)`-scaling vector. -/
lemma IsUniformDADScaling.smul_target {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) {a : ℝ} (ha : 0 < a) :
    R.IsUniformDADScaling (a * c) (Real.sqrt a • v) := by
  have hentry : ∀ i j, R.dadScale (Real.sqrt a • v) i j = a * R.dadScale v i j := fun i j ↦ by
    calc
      R.dadScale (Real.sqrt a • v) i j
        = (Real.sqrt a * Real.sqrt a) * (v i * R i j * v j) := by
            simp only [dadScale_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = a * R.dadScale v i j := by rw [Real.mul_self_sqrt ha.le, dadScale_apply]
  refine ⟨fun i ↦ mul_pos (Real.sqrt_pos_of_pos ha) (hv.pos i), fun i ↦ ?_, fun j ↦ ?_⟩
  · simp_rw [hentry, ← Finset.mul_sum, hv.row_sum i]
  · simp_rw [hentry, ← Finset.mul_sum, hv.col_sum j]

/-- Rescaling a uniform `c`-scaling (`0 < c`) to any target `d > 0` via `Real.sqrt (d / c) • v`. -/
lemma IsUniformDADScaling.rescale_target {R : Matrix ι ι ℝ} {c d : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (hc : 0 < c) (hd : 0 < d) :
    R.IsUniformDADScaling d (Real.sqrt (d / c) • v) := by
  have h := hv.smul_target (div_pos hd hc)
  rwa [div_mul_cancel₀ d hc.ne'] at h

/-- When `R` is nonnegative and `v` is a uniform `1`-scaling, `R.dadScale v` is doubly
stochastic. -/
lemma IsUniformDADScaling.dadScale_mem_doublyStochastic [DecidableEq ι] {R : Matrix ι ι ℝ}
    {v : ι → ℝ} (hNonneg : ∀ i j, 0 ≤ R i j) (hv : R.IsUniformDADScaling 1 v) :
    R.dadScale v ∈ doublyStochastic ℝ ι :=
  mem_doublyStochastic_iff_sum.2 ⟨dadScale_nonneg hNonneg hv.nonneg, hv.row_sum, hv.col_sum⟩

end UniformScaling

/-! ### 3. Variational existence, global uniqueness, and canonical scaling vector -/

section ExistenceUniqueness

variable {ι : Type*} [Fintype ι]

private lemma exp_sub_mul_sub_nonneg (x y : ℝ) : 0 ≤ (Real.exp y - Real.exp x) * (y - x) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hxy)) (sub_nonneg.2 hxy)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (Real.exp_le_exp.2 hyx)) (sub_nonpos.2 hyx)

private lemma eq_of_exp_sub_mul_sub_eq_zero {x y : ℝ}
    (h : (Real.exp y - Real.exp x) * (y - x) = 0) : x = y := by
  rcases mul_eq_zero.1 h with hexp | hsub
  · exact (Real.exp_injective (sub_eq_zero.1 hexp)).symm
  · linarith

/-- **Uniqueness of positive-diagonal symmetric matrix scaling**: for any square matrix
`R : Matrix ι ι ℝ` with nonnegative entries and strictly positive diagonal, at most one vector
`v : ι → ℝ` satisfies `R.IsUniformDADScaling c v`. -/
theorem IsUniformDADScaling.eq {R : Matrix ι ι ℝ} {c : ℝ} {v w : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (hw : R.IsUniformDADScaling c w)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) :
    v = w := by
  let a : ι → ℝ := fun i ↦ Real.log (v i)
  let b : ι → ℝ := fun i ↦ Real.log (w i)
  have hexp_a : ∀ i, Real.exp (a i) = v i := fun i ↦ Real.exp_log (hv.pos i)
  have hexp_b : ∀ i, Real.exp (b i) = w i := fun i ↦ Real.exp_log (hw.pos i)
  let term : ι → ι → ℝ := fun i j ↦
    R i j * (Real.exp (b i + b j) - Real.exp (a i + a j)) * ((b i + b j) - (a i + a j))
  have hterm_eq : ∀ i j,
      term i j = (R.dadScale w i j - R.dadScale v i j) * ((b i - a i) + (b j - a j)) := by
    intro i j; simp only [term, Real.exp_add, hexp_a, hexp_b, dadScale_apply]; ring
  have hterm_nonneg : ∀ i j, 0 ≤ term i j := fun i j ↦ by
    dsimp only [term]; rw [mul_assoc]
    exact mul_nonneg (hNonneg i j) (exp_sub_mul_sub_nonneg (a i + a j) (b i + b j))
  have hsum_zero : ∑ i, ∑ j, term i j = 0 := by
    have hrow_diff : ∀ i, ∑ j, (R.dadScale w i j - R.dadScale v i j) = 0 := fun i ↦ by
      rw [Finset.sum_sub_distrib, hw.row_sum i, hv.row_sum i, sub_self]
    have hcol_diff : ∀ j, ∑ i, (R.dadScale w i j - R.dadScale v i j) = 0 := fun j ↦ by
      rw [Finset.sum_sub_distrib, hw.col_sum j, hv.col_sum j, sub_self]
    calc
      ∑ i, ∑ j, term i j
        = ∑ i, ∑ j, ((R.dadScale w i j - R.dadScale v i j) * (b i - a i) +
            (R.dadScale w i j - R.dadScale v i j) * (b j - a j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hterm_eq i j, mul_add]
      _ = (∑ i, (∑ j, (R.dadScale w i j - R.dadScale v i j)) * (b i - a i)) +
            ∑ j, (∑ i, (R.dadScale w i j - R.dadScale v i j)) * (b j - a j) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              rw [Finset.sum_comm (f := fun i j ↦
                (R.dadScale w i j - R.dadScale v i j) * (b j - a j))]
              simp_rw [← Finset.sum_mul]
      _ = 0 := by simp_rw [hrow_diff, hcol_diff, zero_mul, Finset.sum_const_zero, add_zero]
  have hall_zero : ∀ i, term i i = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j).1 hsum_zero
    exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg i j).1
      (h1 i (Finset.mem_univ i)) i (Finset.mem_univ i)
  funext i
  have hii := hall_zero i
  dsimp only [term] at hii
  rw [mul_assoc] at hii
  have hab : a i + a i = b i + b i :=
    eq_of_exp_sub_mul_sub_eq_zero ((mul_eq_zero.1 hii).resolve_left (hDiag i).ne')
  rw [← hexp_a i, ← hexp_b i, show a i = b i by linarith]

private noncomputable def dadLogPotential (R : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, R i j * Real.exp (u i + u j)

private lemma continuous_dadLogPotential (R : Matrix ι ι ℝ) : Continuous (dadLogPotential R) := by
  unfold dadLogPotential; fun_prop

private lemma dadLogPotential_diag_le {R : Matrix ι ι ℝ} (hNonneg : ∀ i j, 0 ≤ R i j)
    (u : ι → ℝ) (k : ι) : R k k * Real.exp (u k + u k) ≤ dadLogPotential R u := by
  have hinner : R k k * Real.exp (u k + u k) ≤ ∑ j, R k j * Real.exp (u k + u j) :=
    Finset.single_le_sum (f := fun j ↦ R k j * Real.exp (u k + u j))
      (fun j _ ↦ mul_nonneg (hNonneg k j) (Real.exp_nonneg _)) (Finset.mem_univ k)
  exact hinner.trans <|
    Finset.single_le_sum (f := fun i ↦ ∑ j, R i j * Real.exp (u i + u j))
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hNonneg i j) (Real.exp_nonneg _))
      (Finset.mem_univ k)

private lemma sublevel_subset_pi_Icc [Nonempty ι] {R : Matrix ι ι ℝ}
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) (hcard : 2 ≤ Fintype.card ι) :
    ∃ B : ℝ, ∀ u : ι → ℝ, ∑ i, u i = 0 → dadLogPotential R u ≤ dadLogPotential R 0 →
      u ∈ Set.univ.pi fun _ ↦ Set.Icc (-B) B := by
  classical
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ R i i
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).2 fun i _ ↦ hDiag i
  have hδ_le : ∀ i, δ ≤ R i i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  let M : ℝ := Real.log (dadLogPotential R 0 / δ) / 2
  refine ⟨((Fintype.card ι : ℝ) - 1) * M, fun u hu_sum hu_pot j _ ↦ ?_⟩
  obtain ⟨k, -, hk_max⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hk_ge : ∀ i, u i ≤ u k := fun i ↦ hk_max i (Finset.mem_univ i)
  have hk_nonneg : 0 ≤ u k := by
    have hsum_le : (0 : ℝ) ≤ ∑ _i : ι, u k := hu_sum ▸ Finset.sum_le_sum fun i _ ↦ hk_ge i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    exact nonneg_of_mul_nonneg_right hsum_le (Nat.cast_pos.2 Fintype.card_pos)
  have hcard_sub_one : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.2 hcard
    linarith
  have huk_le_M : u k ≤ M := by
    have h1 : δ * Real.exp (u k + u k) ≤ dadLogPotential R 0 :=
      (mul_le_mul_of_nonneg_right (hδ_le k) (Real.exp_nonneg _)).trans
        ((dadLogPotential_diag_le hNonneg u k).trans hu_pot)
    have hexp_le : Real.exp (u k + u k) ≤ dadLogPotential R 0 / δ := (le_div_iff₀' hδ_pos).2 h1
    have hlog := Real.log_le_log (Real.exp_pos (u k + u k)) hexp_le
    rw [Real.log_exp] at hlog
    dsimp only [M]; linarith
  have hj_upper : u j ≤ ((Fintype.card ι : ℝ) - 1) * M := by
    have h1 : u k ≤ ((Fintype.card ι : ℝ) - 1) * u k := by
      simpa using mul_le_mul_of_nonneg_right hcard_sub_one hk_nonneg
    exact (hk_ge j).trans (h1.trans (mul_le_mul_of_nonneg_left huk_le_M (by linarith)))
  have hj_lower : -(((Fintype.card ι : ℝ) - 1) * M) ≤ u j := by
    have herase : u j + ∑ i ∈ Finset.univ.erase j, u i = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), hu_sum]
    have hneg_uj : -u j ≤ ∑ _i ∈ Finset.univ.erase j, u k := by
      rw [show -u j = ∑ i ∈ Finset.univ.erase j, u i by linarith]
      exact Finset.sum_le_sum fun i _ ↦ hk_ge i
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hneg_uj
    linarith [hneg_uj.trans (mul_le_mul_of_nonneg_left huk_le_M (by linarith))]
  exact ⟨hj_lower, hj_upper⟩

private lemma row_sum_exp_eq_of_isMinOn_hyperplane {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    {uStar : ι → ℝ} (hu_sum : ∑ i, uStar i = 0)
    (hmin : ∀ u : ι → ℝ, ∑ i, u i = 0 → dadLogPotential R uStar ≤ dadLogPotential R u)
    (a b : ι) :
    ∑ j, R a j * Real.exp (uStar a + uStar j) =
      ∑ j, R b j * Real.exp (uStar b + uStar j) := by
  classical
  let η : ι → ℝ := fun k ↦ (if k = a then 1 else 0) - (if k = b then 1 else 0)
  have hη_sum : ∑ k, η k = 0 := by simp [η, Finset.sum_sub_distrib]
  let g : ℝ → ι → ℝ := fun t k ↦ uStar k + t * η k
  have hg_zero : g 0 = uStar := by ext k; simp [g]
  have hg_mem : ∀ t : ℝ, ∑ k, g t k = 0 := fun t ↦ by
    simp_rw [g, Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum, hη_sum, mul_zero, add_zero]
  have hLocalMin : IsLocalMin (fun t ↦ dadLogPotential R (g t)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa only [hg_zero] using hmin (g t) (hg_mem t)
  let W : ι → ι → ℝ := fun i j ↦ R i j * Real.exp (uStar i + uStar j)
  have hW_symm : ∀ i j, W i j = W j i := fun i j ↦ by
    have hRij : R i j = R j i := (hSymm.apply i j).symm
    dsimp only [W]; rw [hRij, add_comm (uStar i) (uStar j)]
  have hDeriv : HasDerivAt (fun t ↦ dadLogPotential R (g t))
      (∑ i, ∑ j, W i j * (η i + η j)) 0 := by
    dsimp only [dadLogPotential]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ g t i + g t j) (η i + η j) 0 := by
      have hi : HasDerivAt (fun t : ℝ ↦ uStar i + t * η i) (η i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η i)).const_add (uStar i)
      have hj : HasDerivAt (fun t : ℝ ↦ uStar j + t * η j) (η j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η j)).const_add (uStar j)
      exact hi.add hj
    exact (hlin.exp.const_mul (R i j)).congr_deriv (by rw [hg_zero]; dsimp only [W]; ring)
  have hZero : ∑ i, ∑ j, W i j * (η i + η j) = 0 := hLocalMin.hasDerivAt_eq_zero hDeriv
  let S : ι → ℝ := fun i ↦ ∑ j, W i j
  have hηS : ∑ i, η i * S i = S a - S b := by simp [η, sub_mul, Finset.sum_sub_distrib]
  have hExpand : ∑ i, ∑ j, W i j * (η i + η j) = 2 * (S a - S b) := by
    calc
      ∑ i, ∑ j, W i j * (η i + η j)
        = (∑ i, η i * ∑ j, W i j) + ∑ j, η j * ∑ i, W i j := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = (∑ i, η i * S i) + ∑ j, η j * S j := by
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ congrArg (η j * ·)
              (Finset.sum_congr rfl fun i _ ↦ hW_symm i j)
      _ = 2 * (S a - S b) := by rw [hηS]; ring
  rw [hExpand] at hZero
  dsimp only [S, W] at hZero
  linarith

/-- **Existence of uniform positive symmetric scaling**: for any nonempty finite index type `ι`,
any symmetric nonnegative matrix `R : Matrix ι ι ℝ` with strictly positive diagonal, and any
`c > 0`, there exists a vector `v : ι → ℝ` satisfying `R.IsUniformDADScaling c v`. -/
theorem exists_isUniformDADScaling [Nonempty ι] {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} (hc : 0 < c) :
    ∃ v : ι → ℝ, R.IsUniformDADScaling c v := by
  by_cases hcard : Fintype.card ι ≤ 1
  · have hSub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hcard
    refine ⟨fun i ↦ Real.sqrt (c / R i i),
      (isUniformDADScaling_iff_of_isSymm hSymm).2
        ⟨fun i ↦ Real.sqrt_pos_of_pos (div_pos hc (hDiag i)), fun i ↦ ?_⟩⟩
    rw [Fintype.sum_subsingleton _ i, dadScale_apply]
    calc
      Real.sqrt (c / R i i) * R i i * Real.sqrt (c / R i i)
        = (Real.sqrt (c / R i i) * Real.sqrt (c / R i i)) * R i i := by ring
      _ = (c / R i i) * R i i := by rw [Real.mul_self_sqrt (div_pos hc (hDiag i)).le]
      _ = c := div_mul_cancel₀ c (hDiag i).ne'
  · have hcard2 : 2 ≤ Fintype.card ι := by omega
    let K : Set (ι → ℝ) := {u | (∑ i, u i = 0) ∧ dadLogPotential R u ≤ dadLogPotential R 0}
    have h0_mem : (0 : ι → ℝ) ∈ K := ⟨by simp, le_rfl⟩
    have hClosedK : IsClosed K :=
      (isClosed_eq (f := fun u : ι → ℝ ↦ ∑ i, u i) (g := fun _ ↦ (0 : ℝ))
        (by fun_prop) continuous_const).inter
        (isClosed_le (continuous_dadLogPotential R) continuous_const)
    obtain ⟨B, hSub⟩ := sublevel_subset_pi_Icc hNonneg hDiag hcard2
    have hCompactK : IsCompact K :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := -B) (b := B)).of_isClosed_subset hClosedK
        fun u hu ↦ hSub u hu.1 hu.2
    obtain ⟨uStar, huStarK, huStarMin⟩ :=
      hCompactK.exists_isMinOn ⟨0, h0_mem⟩ (continuous_dadLogPotential R).continuousOn
    have hGlobalMin : ∀ u : ι → ℝ, ∑ i, u i = 0 →
        dadLogPotential R uStar ≤ dadLogPotential R u := fun u hu ↦ by
      rcases le_or_gt (dadLogPotential R u) (dadLogPotential R 0) with hle | hgt
      · exact huStarMin ⟨hu, hle⟩
      · exact (huStarMin h0_mem).trans hgt.le
    let i₀ : ι := Classical.arbitrary ι
    let s : ℝ := ∑ j, R i₀ j * Real.exp (uStar i₀ + uStar j)
    have hs_eq : ∀ i, ∑ j, R i j * Real.exp (uStar i + uStar j) = s := fun i ↦
      row_sum_exp_eq_of_isMinOn_hyperplane hSymm huStarK.1 hGlobalMin i i₀
    have hs_pos : 0 < s :=
      (mul_pos (hDiag i₀) (Real.exp_pos (uStar i₀ + uStar i₀))).trans_le <|
        Finset.single_le_sum (f := fun j ↦ R i₀ j * Real.exp (uStar i₀ + uStar j))
          (fun j _ ↦ mul_nonneg (hNonneg i₀ j) (Real.exp_nonneg _)) (Finset.mem_univ i₀)
    let v : ι → ℝ := fun i ↦ Real.sqrt (c / s) * Real.exp (uStar i)
    refine ⟨v, (isUniformDADScaling_iff_of_isSymm hSymm).2
      ⟨fun i ↦ mul_pos (Real.sqrt_pos_of_pos (div_pos hc hs_pos)) (Real.exp_pos _), fun i ↦ ?_⟩⟩
    have hentry : ∀ j, R.dadScale v i j = (c / s) * (R i j * Real.exp (uStar i + uStar j)) := by
      intro j
      calc
        R.dadScale v i j
          = (Real.sqrt (c / s) * Real.sqrt (c / s)) *
              (R i j * (Real.exp (uStar i) * Real.exp (uStar j))) := by
                rw [dadScale_apply]; dsimp only [v]; ring
        _ = (c / s) * (R i j * Real.exp (uStar i + uStar j)) := by
              rw [Real.mul_self_sqrt (div_pos hc hs_pos).le, ← Real.exp_add]
    simp_rw [hentry, ← Finset.mul_sum, hs_eq i]
    exact div_mul_cancel₀ c hs_pos.ne'

/-- **Existence and uniqueness of uniform positive symmetric matrix scaling (symmetric
Sinkhorn–Knopp / DAD theorem)**: for any nonempty finite index type `ι`, any symmetric nonnegative
matrix `R : Matrix ι ι ℝ` with strictly positive diagonal, and any `c > 0`, there exists a unique
vector `v : ι → ℝ` satisfying `R.IsUniformDADScaling c v`. -/
theorem existsUnique_isUniformDADScaling [Nonempty ι] {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} (hc : 0 < c) :
    ∃! v : ι → ℝ, R.IsUniformDADScaling c v := by
  obtain ⟨v, hv⟩ := exists_isUniformDADScaling hSymm hNonneg hDiag hc
  exact ⟨v, hv, fun w hw ↦ hw.eq hv hNonneg hDiag⟩

/-- Canonical uniform positive symmetric `c`-scaling vector of `R`, selected via
`Classical.epsilon`. -/
noncomputable def uniformDADScalingVec (R : Matrix ι ι ℝ) (c : ℝ) : ι → ℝ :=
  Classical.epsilon fun v ↦ R.IsUniformDADScaling c v

/-- Defining formula for `Matrix.uniformDADScalingVec`. -/
lemma uniformDADScalingVec_def (R : Matrix ι ι ℝ) (c : ℝ) :
    R.uniformDADScalingVec c = Classical.epsilon fun v ↦ R.IsUniformDADScaling c v := by
  rfl

/-- Under symmetry, entrywise nonnegativity, strict diagonal positivity, and `c > 0`,
`R.uniformDADScalingVec c` satisfies `R.IsUniformDADScaling c`. -/
theorem uniformDADScalingVec_spec [Nonempty ι] {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} (hc : 0 < c) :
    R.IsUniformDADScaling c (R.uniformDADScalingVec c) :=
  Classical.epsilon_spec (exists_isUniformDADScaling hSymm hNonneg hDiag hc)

/-- Every coordinate of `R.uniformDADScalingVec c` is strictly positive. -/
theorem uniformDADScalingVec_pos [Nonempty ι] {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} (hc : 0 < c) (i : ι) :
    0 < R.uniformDADScalingVec c i :=
  (uniformDADScalingVec_spec hSymm hNonneg hDiag hc).pos i

/-- Every row sum of `R.dadScale (R.uniformDADScalingVec c)` equals `c`. -/
theorem dadScale_uniformDADScalingVec_row_sum [Nonempty ι] {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} (hc : 0 < c) (i : ι) :
    ∑ j, R.dadScale (R.uniformDADScalingVec c) i j = c :=
  (uniformDADScalingVec_spec hSymm hNonneg hDiag hc).row_sum i

/-- Every column sum of `R.dadScale (R.uniformDADScalingVec c)` equals `c`. -/
theorem dadScale_uniformDADScalingVec_col_sum [Nonempty ι] {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} (hc : 0 < c) (j : ι) :
    ∑ i, R.dadScale (R.uniformDADScalingVec c) i j = c :=
  (uniformDADScalingVec_spec hSymm hNonneg hDiag hc).col_sum j

/-- Any vector `v` satisfying `R.IsUniformDADScaling c v` on a nonnegative matrix `R` with
strictly positive diagonal coincides with `R.uniformDADScalingVec c`. -/
theorem eq_uniformDADScalingVec_of_isUniformDADScaling {R : Matrix ι ι ℝ}
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) :
    v = R.uniformDADScalingVec c :=
  hv.eq (Classical.epsilon_spec ⟨v, hv⟩) hNonneg hDiag

/-- On a nonempty index type, any matrix `R` with nonnegative entries and strictly positive
diagonal admitting a uniform positive symmetric `c`-scaling must satisfy `0 < c`. -/
theorem IsUniformDADScaling.target_pos [Nonempty ι] {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) :
    0 < c := by
  let i₀ : ι := Classical.arbitrary ι
  have hle : R.dadScale v i₀ i₀ ≤ ∑ j, R.dadScale v i₀ j :=
    Finset.single_le_sum (fun j _ ↦ dadScale_nonneg hNonneg hv.nonneg i₀ j) (Finset.mem_univ i₀)
  exact (dadScale_diag_pos hDiag hv.pos i₀).trans_le (hle.trans_eq (hv.row_sum i₀))

/-- Necessary and sufficient condition `0 < c` for existence of a uniform `c`-scaling. -/
theorem exists_isUniformDADScaling_iff [Nonempty ι] {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} :
    (∃ v : ι → ℝ, R.IsUniformDADScaling c v) ↔ 0 < c :=
  ⟨fun ⟨_, hv⟩ ↦ hv.target_pos hNonneg hDiag, exists_isUniformDADScaling hSymm hNonneg hDiag⟩

/-- Necessary and sufficient condition `0 < c` for unique existence of a uniform `c`-scaling. -/
theorem existsUnique_isUniformDADScaling_iff [Nonempty ι] {R : Matrix ι ι ℝ} (hSymm : R.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) {c : ℝ} :
    (∃! v : ι → ℝ, R.IsUniformDADScaling c v) ↔ 0 < c :=
  ⟨fun ⟨_, hv, _⟩ ↦ hv.target_pos hNonneg hDiag,
    existsUnique_isUniformDADScaling hSymm hNonneg hDiag⟩

/-- Specialization of `Matrix.existsUnique_isUniformDADScaling` to `c = (Fintype.card ι : ℝ)⁻¹`. -/
theorem existsUnique_isUniformDADScaling_inv_card [Nonempty ι] {R : Matrix ι ι ℝ}
    (hSymm : R.IsSymm) (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) :
    ∃! v : ι → ℝ, R.IsUniformDADScaling (Fintype.card ι : ℝ)⁻¹ v :=
  existsUnique_isUniformDADScaling hSymm hNonneg hDiag
    (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))

/-- Specification of `R.uniformDADScalingVec (Fintype.card ι : ℝ)⁻¹`. -/
theorem uniformDADScalingVec_inv_card_spec [Nonempty ι] {R : Matrix ι ι ℝ}
    (hSymm : R.IsSymm) (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) :
    R.IsUniformDADScaling (Fintype.card ι : ℝ)⁻¹
      (R.uniformDADScalingVec (Fintype.card ι : ℝ)⁻¹) :=
  uniformDADScalingVec_spec hSymm hNonneg hDiag (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))

/-- Strict positivity of `R.uniformDADScalingVec (Fintype.card ι : ℝ)⁻¹`. -/
theorem uniformDADScalingVec_inv_card_pos [Nonempty ι] {R : Matrix ι ι ℝ}
    (hSymm : R.IsSymm) (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) (i : ι) :
    0 < R.uniformDADScalingVec (Fintype.card ι : ℝ)⁻¹ i :=
  (uniformDADScalingVec_inv_card_spec hSymm hNonneg hDiag).pos i

/-- Row-sum identity `= (Fintype.card ι : ℝ)⁻¹` for uniform-marginal symmetric scaling. -/
theorem dadScale_uniformDADScalingVec_inv_card_row_sum [Nonempty ι] {R : Matrix ι ι ℝ}
    (hSymm : R.IsSymm) (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) (i : ι) :
    ∑ j, R.dadScale (R.uniformDADScalingVec (Fintype.card ι : ℝ)⁻¹) i j =
      (Fintype.card ι : ℝ)⁻¹ :=
  (uniformDADScalingVec_inv_card_spec hSymm hNonneg hDiag).row_sum i

/-- Column-sum identity `= (Fintype.card ι : ℝ)⁻¹` for uniform-marginal symmetric scaling. -/
theorem dadScale_uniformDADScalingVec_inv_card_col_sum [Nonempty ι] {R : Matrix ι ι ℝ}
    (hSymm : R.IsSymm) (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) (j : ι) :
    ∑ i, R.dadScale (R.uniformDADScalingVec (Fintype.card ι : ℝ)⁻¹) i j =
      (Fintype.card ι : ℝ)⁻¹ :=
  (uniformDADScalingVec_inv_card_spec hSymm hNonneg hDiag).col_sum j

/-- With uniform marginal `(Fintype.card ι : ℝ)⁻¹`, the total sum of all entries of
`R.dadScale (R.uniformDADScalingVec (Fintype.card ι : ℝ)⁻¹)` equals `1`. -/
theorem sum_sum_dadScale_uniformDADScalingVec_inv_card [Nonempty ι] {R : Matrix ι ι ℝ}
    (hSymm : R.IsSymm) (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i) :
    ∑ i, ∑ j, R.dadScale (R.uniformDADScalingVec (Fintype.card ι : ℝ)⁻¹) i j = 1 := by
  rw [(uniformDADScalingVec_inv_card_spec hSymm hNonneg hDiag).sum_sum_dadScale]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- With unit marginal `c = 1`, `R.dadScale (R.uniformDADScalingVec 1)` is doubly stochastic. -/
theorem dadScale_uniformDADScalingVec_one_mem_doublyStochastic [DecidableEq ι] [Nonempty ι]
    {R : Matrix ι ι ℝ} (hSymm : R.IsSymm) (hNonneg : ∀ i j, 0 ≤ R i j)
    (hDiag : ∀ i, 0 < R i i) :
    R.dadScale (R.uniformDADScalingVec 1) ∈ doublyStochastic ℝ ι :=
  (uniformDADScalingVec_spec hSymm hNonneg hDiag zero_lt_one).dadScale_mem_doublyStochastic hNonneg

end ExistenceUniqueness

/-! ### 4. Out-of-sample kernel probability weights and convex-hull barycenter -/

section OutOfSampleWeights

variable {ι : Type*} [Fintype ι]

/-- Out-of-sample kernel probability weights `(v i * r i) / ∑ j, v j * r j` associated with a
scaling vector `v : ι → ℝ` and kernel evaluation vector `r : ι → ℝ`. -/
noncomputable def dadOutOfSampleWeights (v r : ι → ℝ) (i : ι) : ℝ :=
  (v i * r i) / ∑ j, v j * r j

/-- Defining formula for `Matrix.dadOutOfSampleWeights`. -/
lemma dadOutOfSampleWeights_def (v r : ι → ℝ) :
    dadOutOfSampleWeights v r = fun i ↦ (v i * r i) / ∑ j, v j * r j := by
  rfl

@[simp, grind =]
lemma dadOutOfSampleWeights_apply (v r : ι → ℝ) (i : ι) :
    dadOutOfSampleWeights v r i = (v i * r i) / ∑ j, v j * r j := by
  rfl

/-- On a nonempty finite index type, strictly positive vectors `v` and `r` have strictly positive
inner product `∑ j, v j * r j`. -/
lemma dadOutOfSampleWeights_denom_pos [Nonempty ι] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) : 0 < ∑ j, v j * r j :=
  Finset.sum_pos (fun j _ ↦ mul_pos (hv j) (hr j)) Finset.univ_nonempty

/-- For strictly positive `v` and `r` on a nonempty finite index type, every weight
`dadOutOfSampleWeights v r i` is strictly positive. -/
lemma dadOutOfSampleWeights_pos [Nonempty ι] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) (i : ι) : 0 < dadOutOfSampleWeights v r i :=
  div_pos (mul_pos (hv i) (hr i)) (dadOutOfSampleWeights_denom_pos hv hr)

/-- Entrywise nonnegativity of `dadOutOfSampleWeights v r` for nonnegative vectors `v` and `r`. -/
lemma dadOutOfSampleWeights_nonneg_of_nonneg {v r : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hr : ∀ i, 0 ≤ r i) (i : ι) : 0 ≤ dadOutOfSampleWeights v r i :=
  div_nonneg (mul_nonneg (hv i) (hr i)) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j) (hr j))

/-- Entrywise nonnegativity of `dadOutOfSampleWeights v r` for strictly positive `v` and `r`. -/
lemma dadOutOfSampleWeights_nonneg [Nonempty ι] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) (i : ι) : 0 ≤ dadOutOfSampleWeights v r i :=
  (dadOutOfSampleWeights_pos hv hr i).le

/-- Whenever `∑ j, v j * r j ≠ 0`, the out-of-sample kernel weights sum to `1`. -/
lemma sum_dadOutOfSampleWeights_eq_one_of_ne_zero {v r : ι → ℝ} (hdenom : ∑ j, v j * r j ≠ 0) :
    ∑ i, dadOutOfSampleWeights v r i = 1 := by
  simp_rw [dadOutOfSampleWeights_apply, ← Finset.sum_div]; exact div_self hdenom

/-- For strictly positive `v` and `r` on a nonempty finite index type, the weights sum to `1`. -/
lemma sum_dadOutOfSampleWeights_eq_one [Nonempty ι] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) : ∑ i, dadOutOfSampleWeights v r i = 1 :=
  sum_dadOutOfSampleWeights_eq_one_of_ne_zero (dadOutOfSampleWeights_denom_pos hv hr).ne'

/-- Bundled element of `Convexity.StdSimplex ℝ ι` induced by `dadOutOfSampleWeights v r` for
strictly positive `v` and `r` on a nonempty finite index type. -/
noncomputable def dadOutOfSampleStdSimplex [Nonempty ι] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) : Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (dadOutOfSampleWeights v r)
  nonneg i := by simpa using dadOutOfSampleWeights_nonneg hv hr i
  total := by simpa [Finsupp.sum_fintype] using sum_dadOutOfSampleWeights_eq_one hv hr

/-- Defining structure of `Matrix.dadOutOfSampleStdSimplex`. -/
lemma dadOutOfSampleStdSimplex_def [Nonempty ι] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) :
    dadOutOfSampleStdSimplex hv hr =
      { weights := Finsupp.equivFunOnFinite.symm (dadOutOfSampleWeights v r)
        nonneg := fun i ↦ by simpa using dadOutOfSampleWeights_nonneg hv hr i
        total := by simpa [Finsupp.sum_fintype] using sum_dadOutOfSampleWeights_eq_one hv hr } := by
  rfl

@[simp, grind =]
lemma weights_dadOutOfSampleStdSimplex_apply [Nonempty ι] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) (i : ι) :
    (dadOutOfSampleStdSimplex hv hr).weights i = dadOutOfSampleWeights v r i := by
  simp [dadOutOfSampleStdSimplex]

/-- Membership of `dadOutOfSampleWeights v r` in the standard simplex of weight vectors on `ι`
(the range of `Convexity.StdSimplex.weights`). -/
theorem dadOutOfSampleWeights_mem_stdSimplex [Nonempty ι] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) :
    dadOutOfSampleWeights v r ∈
      Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) :=
  ⟨dadOutOfSampleStdSimplex hv hr,
    funext fun i ↦ weights_dadOutOfSampleStdSimplex_apply hv hr i⟩

/-- Rescaling `v` by any nonzero scalar `a` leaves `dadOutOfSampleWeights` unchanged. -/
lemma dadOutOfSampleWeights_smul_left {a : ℝ} (ha : a ≠ 0) (v r : ι → ℝ) :
    dadOutOfSampleWeights (a • v) r = dadOutOfSampleWeights v r := by
  ext i
  simp only [dadOutOfSampleWeights_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left (v i * r i) (∑ j, v j * r j) ha

/-- Rescaling `r` by any nonzero scalar `a` leaves `dadOutOfSampleWeights` unchanged. -/
lemma dadOutOfSampleWeights_smul_right {a : ℝ} (ha : a ≠ 0) (v r : ι → ℝ) :
    dadOutOfSampleWeights v (a • r) = dadOutOfSampleWeights v r := by
  ext i
  have hnum : v i * (a * r i) = a * (v i * r i) := by ring
  have hden : (∑ j, v j * (a * r j)) = a * ∑ j, v j * r j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [dadOutOfSampleWeights_apply, Pi.smul_apply, smul_eq_mul, hnum, hden]
  exact mul_div_mul_left (v i * r i) (∑ j, v j * r j) ha

/-- **In-sample Nyström row consistency**: when `v` satisfies `R.IsUniformDADScaling c v`,
evaluating `dadOutOfSampleWeights v` on the `i₀`-th row `R i₀` recovers `R.dadScale v i₀ j / c`. -/
theorem dadOutOfSampleWeights_row_eq {R : Matrix ι ι ℝ} {c : ℝ} {v : ι → ℝ}
    (hv : R.IsUniformDADScaling c v) (i₀ j : ι) :
    dadOutOfSampleWeights v (R i₀) j = R.dadScale v i₀ j / c := by
  have hrow : v i₀ * ∑ k, v k * R i₀ k = c := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun k _ ↦ by simp only [dadScale_apply]; ring).trans (hv.row_sum i₀)
  have hden : ∑ k, v k * R i₀ k = c / v i₀ :=
    eq_div_of_mul_eq (hv.ne_zero i₀) (by rw [mul_comm, hrow])
  rw [dadOutOfSampleWeights_apply, hden, div_div_eq_mul_div, dadScale_apply]
  ring

/-- **Convex-hull containment (nonnegative form)**: for any real module `E`, nonnegative vectors
`v, r : ι → ℝ` with `0 < ∑ j, v j * r j`, and ensemble `X : ι → E`, the kernel barycenter
`∑ i, dadOutOfSampleWeights v r i • X i` lies in `convexHull ℝ (Set.range X)`. -/
theorem sum_dadOutOfSampleWeights_smul_mem_convexHull_of_nonneg
    {E : Type*} [AddCommGroup E] [Module ℝ E] {v r : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hr : ∀ i, 0 ≤ r i) (hdenom : 0 < ∑ j, v j * r j) (X : ι → E) :
    ∑ i, dadOutOfSampleWeights v r i • X i ∈ convexHull ℝ (Set.range X) :=
  (convex_convexHull ℝ (Set.range X)).sum_mem
    (fun i _ ↦ dadOutOfSampleWeights_nonneg_of_nonneg hv hr i)
    (sum_dadOutOfSampleWeights_eq_one_of_ne_zero hdenom.ne')
    (fun i _ ↦ subset_convexHull ℝ (Set.range X) (Set.mem_range_self i))

/-- **Convex-hull containment**: for any nonempty finite index type `ι`, any real module `E`, any
strictly positive vectors `v, r : ι → ℝ`, and any ensemble `X : ι → E`, the out-of-sample kernel
barycenter `∑ i, dadOutOfSampleWeights v r i • X i` belongs to `convexHull ℝ (Set.range X)`. -/
theorem sum_dadOutOfSampleWeights_smul_mem_convexHull [Nonempty ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E] {v r : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i) (X : ι → E) :
    ∑ i, dadOutOfSampleWeights v r i • X i ∈ convexHull ℝ (Set.range X) :=
  sum_dadOutOfSampleWeights_smul_mem_convexHull_of_nonneg
    (fun i ↦ (hv i).le) (fun i ↦ (hr i).le) (dadOutOfSampleWeights_denom_pos hv hr) X

end OutOfSampleWeights

/-! ### 5. Sharpness and non-uniform rational benchmark witnesses -/

section Witnesses

/-- The `2 × 2` off-diagonal swap matrix `![![0, 1], ![1, 0]]`, whose diagonal entries vanish. -/
def swapMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- `Matrix.swapMatrixFinTwo` is symmetric. -/
lemma isSymm_swapMatrixFinTwo : swapMatrixFinTwo.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [swapMatrixFinTwo]

/-- `Matrix.swapMatrixFinTwo` is entrywise nonnegative. -/
lemma swapMatrixFinTwo_nonneg (i j : Fin 2) : 0 ≤ swapMatrixFinTwo i j := by
  fin_cases i <;> fin_cases j <;> norm_num [swapMatrixFinTwo]

/-- Both diagonal entries of `Matrix.swapMatrixFinTwo` vanish, violating `0 < R i i`. -/
lemma swapMatrixFinTwo_diag_eq_zero (i : Fin 2) : swapMatrixFinTwo i i = 0 := by
  fin_cases i <;> norm_num [swapMatrixFinTwo]

/-- The all-ones vector `![1, 1]` satisfies `swapMatrixFinTwo.IsUniformDADScaling 1`. -/
theorem isUniformDADScaling_swapMatrixFinTwo_one :
    swapMatrixFinTwo.IsUniformDADScaling 1 ![1, 1] := by
  rw [isUniformDADScaling_iff_of_isSymm isSymm_swapMatrixFinTwo]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two, swapMatrixFinTwo]

/-- The non-uniform vector `![2, 1 / 2]` also satisfies `swapMatrixFinTwo.IsUniformDADScaling 1`. -/
theorem isUniformDADScaling_swapMatrixFinTwo_two_half :
    swapMatrixFinTwo.IsUniformDADScaling 1 ![2, 1 / 2] := by
  rw [isUniformDADScaling_iff_of_isSymm isSymm_swapMatrixFinTwo]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [Fin.sum_univ_two, swapMatrixFinTwo, dadScale]

/-- The vectors `![2, 1 / 2]` and `![1, 1]` in `Fin 2 → ℝ` are distinct. -/
lemma two_half_ne_one_finTwo : (![2, 1 / 2] : Fin 2 → ℝ) ≠ ![1, 1] := by
  intro h; have h0 := congrFun h 0; norm_num at h0

/-- **Sharpness of strict diagonal positivity (`0 < R i i`)**: `Matrix.swapMatrixFinTwo` is
symmetric and nonnegative with total support, yet admits two distinct uniform `1`-scalings. -/
theorem not_existsUnique_isUniformDADScaling_swapMatrixFinTwo :
    ¬ ∃! v : Fin 2 → ℝ, swapMatrixFinTwo.IsUniformDADScaling 1 v := by
  rintro ⟨v, _, hv_uniq⟩
  exact two_half_ne_one_finTwo <|
    (hv_uniq ![2, 1 / 2] isUniformDADScaling_swapMatrixFinTwo_two_half).trans
      (hv_uniq ![1, 1] isUniformDADScaling_swapMatrixFinTwo_one).symm

/-- **Sharpness of positive target marginal (`0 < c`)**: for any nonempty finite index type `ι`,
any nonnegative matrix `R` with strictly positive diagonal, and any `c ≤ 0`, there is no vector `v`
satisfying `R.IsUniformDADScaling c v`. -/
theorem not_exists_isUniformDADScaling_of_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    {R : Matrix ι ι ℝ} (hNonneg : ∀ i j, 0 ≤ R i j) (hDiag : ∀ i, 0 < R i i)
    {c : ℝ} (hc : c ≤ 0) :
    ¬ ∃ v : ι → ℝ, R.IsUniformDADScaling c v := by
  rintro ⟨v, hv⟩
  exact (hv.target_pos hNonneg hDiag).not_ge hc

/-- Concrete non-uniform symmetric strictly positive `2 × 2` matrix `![![2, 3], ![3, 9 / 2]]`. -/
noncomputable def benchmarkMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 3], ![3, 9 / 2]]

/-- The non-uniform rational vector `![1 / 2, 1 / 3]` satisfies
`benchmarkMatrixFinTwo.IsUniformDADScaling 1`. -/
theorem isUniformDADScaling_benchmarkMatrixFinTwo :
    benchmarkMatrixFinTwo.IsUniformDADScaling 1 ![1 / 2, 1 / 3] := by
  have hSymm : benchmarkMatrixFinTwo.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [benchmarkMatrixFinTwo]
  rw [isUniformDADScaling_iff_of_isSymm hSymm]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [Fin.sum_univ_two, benchmarkMatrixFinTwo, dadScale]

/-- By uniqueness, `benchmarkMatrixFinTwo.uniformDADScalingVec 1` equals `![1 / 2, 1 / 3]`. -/
theorem uniformDADScalingVec_benchmarkMatrixFinTwo_eq :
    benchmarkMatrixFinTwo.uniformDADScalingVec 1 = ![1 / 2, 1 / 3] :=
  (eq_uniformDADScalingVec_of_isUniformDADScaling
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [benchmarkMatrixFinTwo])
    (fun i ↦ by fin_cases i <;> norm_num [benchmarkMatrixFinTwo])
    isUniformDADScaling_benchmarkMatrixFinTwo).symm

end Witnesses

end Matrix
