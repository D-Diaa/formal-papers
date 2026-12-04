module

public import PaperLib.Optimization.LinearProgramming.BoxQuadratic.Relaxations

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Linear Programming Duality and KKT Optimality for RLT Relaxations

This module establishes linear programming duality, attainment, and complementary-slackness
Karush–Kuhn–Tucker (`KKT`) optimality for the `RLT` relaxation `(R)` and its dual `(R-D)` over a
finite index type `ι`:

1. **RLT dual `(R-D)` and KKT conditions**: `PaperLib.Optimization.rltDualObj`,
   `PaperLib.Optimization.IsRLTDualFeasible`, `PaperLib.Optimization.rltDualVal`, and
   `PaperLib.Optimization.IsRLTKKT`.
2. **Lagrangian duality gap, weak duality, and LP strong duality**:
   `PaperLib.Optimization.trace_transpose_mul_eq_sum`,
   `PaperLib.Optimization.rlt_duality_gap_eq`, `PaperLib.Optimization.rlt_weak_duality`,
   `PaperLib.Optimization.isMinOn_rltFeasibleSet_iff_kkt`,
   `PaperLib.Optimization.rlt_strong_duality_and_attainment`, and
   `PaperLib.Optimization.rltDualVal_eq_rltVal`.

## Main definitions

- `PaperLib.Optimization.rltDualObj`, `PaperLib.Optimization.IsRLTDualFeasible`,
  `PaperLib.Optimization.rltDualVal`, `PaperLib.Optimization.IsRLTKKT`.

## Main results

- `PaperLib.Optimization.trace_transpose_mul_eq_sum`,
  `PaperLib.Optimization.rlt_duality_gap_eq`, `PaperLib.Optimization.rlt_weak_duality`,
  `PaperLib.Optimization.isMinOn_rltFeasibleSet_iff_kkt`,
  `PaperLib.Optimization.rlt_strong_duality_and_attainment`,
  `PaperLib.Optimization.rltDualVal_eq_rltVal`.

## References

- H. D. Sherali and W. P. Adams, *A Reformulation-Linearization Technique for Solving Discrete and
  Continuous Nonconvex Problems*, Springer (1999), DOI: 10.1007/978-1-4757-4388-3.
- K. M. Anstreicher, *Semidefinite programming versus the reformulation-linearization technique
  for nonconvex quadratically constrained quadratic programming*, J. Global Optim. (2009),
  DOI: 10.1007/s10898-008-9372-0.
- A. Bachem and W. Kern, *Linear Programming Duality*, Springer (1992),
  DOI: 10.1007/978-3-642-58152-6.
-/

public section

open Matrix Set
open scoped BigOperators

namespace PaperLib.Optimization

/-! ### RLT Dual `(R-D)` and LP KKT Optimality -/

section RLTDuality

variable {ι : Type*} [Fintype ι]

/-- Dual objective $-e^\top u - \frac{1}{2} e^\top W e$ of the RLT dual `(R-D)`. -/
@[expose] noncomputable def rltDualObj (u : ι → ℝ) (W : Matrix ι ι ℝ) : ℝ :=
  -((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ u) -
    (1 / 2 : ℝ) * ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (W *ᵥ (fun _ : ι ↦ (1 : ℝ))))

/-- Definitional formula for `PaperLib.Optimization.rltDualObj`. -/
lemma rltDualObj_def (u : ι → ℝ) (W : Matrix ι ι ℝ) :
    rltDualObj u W =
      -((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ u) -
        (1 / 2 : ℝ) * ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (W *ᵥ (fun _ : ι ↦ (1 : ℝ)))) := rfl

/-- Coordinate sum formula for `PaperLib.Optimization.rltDualObj`. -/
@[simp, grind =] theorem rltDualObj_eq_sum (u : ι → ℝ) (W : Matrix ι ι ℝ) :
    rltDualObj u W = -(∑ i : ι, u i) - (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, W i j := by
  simp [rltDualObj_def, dotProduct, mulVec]

/-- Dual feasibility predicate for `(R-D)`: `W` and `Z` are symmetric,
`-u + v - W e + Yᵀ e = c`, `W - Y - Yᵀ + Z = Q`, and `u, v, W, Y, Z ≥ 0`. -/
@[expose] def IsRLTDualFeasible (Q : Matrix ι ι ℝ) (c u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) : Prop :=
  W.IsSymm ∧ Z.IsSymm ∧
    -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) = c ∧
    W - Y - Yᵀ + Z = Q ∧
    (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
    (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, 0 ≤ Z i j)

/-- Definitional equality for `PaperLib.Optimization.IsRLTDualFeasible`. -/
lemma isRLTDualFeasible_def (Q : Matrix ι ι ℝ) (c u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) :
    IsRLTDualFeasible Q c u v W Y Z =
      (W.IsSymm ∧ Z.IsSymm ∧
        -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) = c ∧
        W - Y - Yᵀ + Z = Q ∧
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
        (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, 0 ≤ Z i j)) := rfl

/-- Characterization of `PaperLib.Optimization.IsRLTDualFeasible`. -/
@[grind =] lemma isRLTDualFeasible_iff {Q : Matrix ι ι ℝ} {c u v : ι → ℝ}
    {W Y Z : Matrix ι ι ℝ} :
    IsRLTDualFeasible Q c u v W Y Z ↔
      W.IsSymm ∧ Z.IsSymm ∧
        -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) = c ∧
        W - Y - Yᵀ + Z = Q ∧
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
        (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, 0 ≤ Z i j) := .rfl

/-- Dual optimal value of the RLT dual `(R-D)`. -/
@[expose] noncomputable def rltDualVal (Q : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ),
    IsRLTDualFeasible Q c u v W Y Z ∧ r = rltDualObj u W}

/-- Definitional formula for `PaperLib.Optimization.rltDualVal`. -/
lemma rltDualVal_def (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    rltDualVal Q c =
      sSup {r : ℝ | ∃ (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ),
        IsRLTDualFeasible Q c u v W Y Z ∧ r = rltDualObj u W} := rfl

/-- Primal–dual KKT optimality conditions for `(R)` and `(R-D)`. -/
@[expose] def IsRLTKKT (Q : Matrix ι ι ℝ) (c x : ι → ℝ) (X : Matrix ι ι ℝ)
    (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) : Prop :=
  (x, X) ∈ rltFeasibleSet ι ∧
    IsRLTDualFeasible Q c u v W Y Z ∧
    u ⬝ᵥ (fun i ↦ 1 - x i) = 0 ∧
    v ⬝ᵥ x = 0 ∧
    (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) - Matrix.vecMulVec (fun _ ↦ 1) x +
      Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace = 0 ∧
    (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace = 0 ∧
    (Zᵀ * X).trace = 0

/-- Definitional equality for `PaperLib.Optimization.IsRLTKKT`. -/
lemma isRLTKKT_def (Q : Matrix ι ι ℝ) (c x : ι → ℝ) (X : Matrix ι ι ℝ)
    (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) :
    IsRLTKKT Q c x X u v W Y Z =
      ((x, X) ∈ rltFeasibleSet ι ∧
        IsRLTDualFeasible Q c u v W Y Z ∧
        u ⬝ᵥ (fun i ↦ 1 - x i) = 0 ∧
        v ⬝ᵥ x = 0 ∧
        (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) - Matrix.vecMulVec (fun _ ↦ 1) x +
          Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace = 0 ∧
        (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace = 0 ∧
        (Zᵀ * X).trace = 0) := rfl

/-- Characterization of `PaperLib.Optimization.IsRLTKKT`. -/
@[grind =] lemma isRLTKKT_iff {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    {u v : ι → ℝ} {W Y Z : Matrix ι ι ℝ} :
    IsRLTKKT Q c x X u v W Y Z ↔
      (x, X) ∈ rltFeasibleSet ι ∧
        IsRLTDualFeasible Q c u v W Y Z ∧
        u ⬝ᵥ (fun i ↦ 1 - x i) = 0 ∧
        v ⬝ᵥ x = 0 ∧
        (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) - Matrix.vecMulVec (fun _ ↦ 1) x +
          Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace = 0 ∧
        (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace = 0 ∧
        (Zᵀ * X).trace = 0 := .rfl

/-- Double-sum formula `(Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j`. -/
lemma trace_transpose_mul_eq_sum {α : Type*} [Fintype α] (A B : Matrix α α ℝ) :
    (Aᵀ * B).trace = ∑ i : α, ∑ j : α, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Exact Lagrangian duality gap identity between `(R)` and `(R-D)`. -/
theorem rlt_duality_gap_eq {Q : Matrix ι ι ℝ} {c : ι → ℝ} (x : ι → ℝ) {X : Matrix ι ι ℝ}
    (hX : X.IsSymm) {u v : ι → ℝ} {W Y Z : Matrix ι ι ℝ}
    (hW : W.IsSymm)
    (hc : -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) = c)
    (hQ : W - Y - Yᵀ + Z = Q) :
    liftedQuadObj Q c x X - rltDualObj u W =
      u ⬝ᵥ (fun i ↦ 1 - x i) +
      v ⬝ᵥ x +
      (1 / 2 : ℝ) * (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) -
        Matrix.vecMulVec (fun _ ↦ 1) x + Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace +
      (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace +
      (1 / 2 : ℝ) * (Zᵀ * X).trace := by
  rw [liftedQuadObj_eq_sum, rltDualObj_eq_sum, ← hQ, ← hc,
    trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply]
  simp only [dotProduct, mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Matrix.transpose_apply]
  simp only [sub_mul, add_mul, mul_sub, mul_add, mul_one, one_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
  have hYX : ∑ i : ι, ∑ j : ι, Y j i * X i j = ∑ i : ι, ∑ j : ι, Y i j * X i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hX.apply i j]
  have hWx_swap : ∑ i : ι, ∑ j : ι, W i j * x j = ∑ i : ι, ∑ j : ι, W i j * x i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW.apply i j]
  have hYx : ∑ i : ι, ∑ j : ι, Y j i * x i = ∑ i : ι, ∑ j : ι, Y i j * x j :=
    Finset.sum_comm
  rw [hYX, hWx_swap, hYx]
  linarith

/-- Weak duality between `(R)` and `(R-D)`: for any primal feasible `(x, X)` and dual feasible
`(u, v, W, Y, Z)`, `rltDualObj u W ≤ liftedQuadObj Q c x X`. -/
theorem rlt_weak_duality {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ rltFeasibleSet ι) {u v : ι → ℝ} {W Y Z : Matrix ι ι ℝ}
    (hd : IsRLTDualFeasible Q c u v W Y Z) :
    rltDualObj u W ≤ liftedQuadObj Q c x X := by
  obtain ⟨hxbox, hXsymm, h1, h2, h3⟩ := mem_rltFeasibleSet_iff_matrix_ineq.mp hp
  obtain ⟨hWsymm, _, hc, hQ, hu, hv, hW, hY, hZ⟩ := hd
  have hgap := rlt_duality_gap_eq x hXsymm hWsymm hc hQ
  have ht1 : 0 ≤ u ⬝ᵥ (fun i ↦ 1 - x i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (sub_nonneg.mpr (hxbox i).2)
  have ht2 : 0 ≤ v ⬝ᵥ x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hxbox i).1
  have ht3 : 0 ≤ (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) -
      Matrix.vecMulVec (fun _ ↦ 1) x + Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace := by
    rw [trace_transpose_mul_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW i j) (by simpa [Matrix.vecMulVec_apply] using h1 i j)
  have ht4 : 0 ≤ (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace := by
    rw [trace_transpose_mul_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hY i j) (by simpa [Matrix.vecMulVec_apply] using h2 i j)
  have ht5 : 0 ≤ (Zᵀ * X).trace := by
    rw [trace_transpose_mul_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hZ i j) (h3 i j)
  linarith

private abbrev RLTPrimalVar (ι : Type*) := ι ⊕ (ι × ι)

private inductive RLTConstraintIdx (ι : Type*)
  | upper (i : ι)
  | lower (i : ι)
  | mccLower (p : ι × ι)
  | mccUpper (p : ι × ι)
  | nonnegX (p : ι × ι)
  | symmX (p : ι × ι)
  deriving Fintype, DecidableEq

private def rltLPMatrix (ι : Type*) [DecidableEq ι] :
    Matrix (RLTConstraintIdx ι) (RLTPrimalVar ι) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .upper i, Sum.inl k => if i = k then -1 else 0
    | .upper _, Sum.inr _ => 0
    | .lower i, Sum.inl k => if i = k then 1 else 0
    | .lower _, Sum.inr _ => 0
    | .mccLower (i, j), Sum.inl k => (if k = i then -1 else 0) + (if k = j then -1 else 0)
    | .mccLower p, Sum.inr q => if p = q then 1 else 0
    | .mccUpper (_, j), Sum.inl k => if k = j then 1 else 0
    | .mccUpper p, Sum.inr q => if p = q then -1 else 0
    | .nonnegX _, Sum.inl _ => 0
    | .nonnegX p, Sum.inr q => if p = q then 1 else 0
    | .symmX _, Sum.inl _ => 0
    | .symmX (i, j), Sum.inr (a, b) =>
        (if i = a ∧ j = b then 1 else 0) - (if j = a ∧ i = b then 1 else 0)

section RLTLPMatrixHelpers

variable [DecidableEq ι]

private lemma sum_pair_ite (i j : ι) (f : ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, (if i = a ∧ j = b then f a b else 0)) = f i j := by
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦
    ite_eq_right fun h ↦ absurd h.1.symm ha) (by simp),
    Finset.sum_eq_single j (fun b _ hb ↦ ite_eq_right fun h ↦ absurd h.2.symm hb) (by simp)]
  simp

private lemma sum_fst_ite (k : ι) (f : ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, (if k = i then f i j else 0)) = ∑ j : ι, f k j := by
  rw [Finset.sum_comm]
  simp

private lemma sum_snd_ite (k : ι) (f : ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, (if k = j then f i j else 0)) = ∑ i : ι, f i k := by
  simp

private lemma rltLPMatrix_mulVec_upper (z : RLTPrimalVar ι → ℝ) (i : ι) :
    (rltLPMatrix ι *ᵥ z) (.upper i) = -z (.inl i) := by
  simp [rltLPMatrix, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma rltLPMatrix_mulVec_lower (z : RLTPrimalVar ι → ℝ) (i : ι) :
    (rltLPMatrix ι *ᵥ z) (.lower i) = z (.inl i) := by
  simp [rltLPMatrix, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma rltLPMatrix_mulVec_mccLower (z : RLTPrimalVar ι → ℝ) (i j : ι) :
    (rltLPMatrix ι *ᵥ z) (.mccLower (i, j)) = z (.inr (i, j)) - z (.inl i) - z (.inl j) := by
  simp [rltLPMatrix, mulVec, dotProduct, Fintype.sum_sum_type, add_mul, Finset.sum_add_distrib]
  ring

private lemma rltLPMatrix_mulVec_mccUpper (z : RLTPrimalVar ι → ℝ) (i j : ι) :
    (rltLPMatrix ι *ᵥ z) (.mccUpper (i, j)) = z (.inl j) - z (.inr (i, j)) := by
  simp [rltLPMatrix, mulVec, dotProduct, Fintype.sum_sum_type]
  ring

private lemma rltLPMatrix_mulVec_nonnegX (z : RLTPrimalVar ι → ℝ) (i j : ι) :
    (rltLPMatrix ι *ᵥ z) (.nonnegX (i, j)) = z (.inr (i, j)) := by
  simp [rltLPMatrix, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma rltLPMatrix_mulVec_symmX (z : RLTPrimalVar ι → ℝ) (i j : ι) :
    (rltLPMatrix ι *ᵥ z) (.symmX (i, j)) = z (.inr (i, j)) - z (.inr (j, i)) := by
  simp only [rltLPMatrix, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add, sub_mul, ite_mul, one_mul,
    Finset.sum_sub_distrib]
  rw [sum_pair_ite i j (fun a b ↦ z (.inr (a, b))),
    sum_pair_ite j i (fun a b ↦ z (.inr (a, b)))]

omit [DecidableEq ι] in
private lemma sum_rltConstraintIdx (f : RLTConstraintIdx ι → ℝ) :
    (∑ r : RLTConstraintIdx ι, f r) =
      (∑ i : ι, f (.upper i)) + (∑ i : ι, f (.lower i)) +
      (∑ p : ι × ι, f (.mccLower p)) + (∑ p : ι × ι, f (.mccUpper p)) +
      (∑ p : ι × ι, f (.nonnegX p)) + (∑ p : ι × ι, f (.symmX p)) := by
  let toSum : RLTConstraintIdx ι → ι ⊕ ι ⊕ (ι × ι) ⊕ (ι × ι) ⊕ (ι × ι) ⊕ (ι × ι)
    | .upper i => .inl i
    | .lower i => .inr (.inl i)
    | .mccLower p => .inr (.inr (.inl p))
    | .mccUpper p => .inr (.inr (.inr (.inl p)))
    | .nonnegX p => .inr (.inr (.inr (.inr (.inl p))))
    | .symmX p => .inr (.inr (.inr (.inr (.inr p))))
  let ofSum : ι ⊕ ι ⊕ (ι × ι) ⊕ (ι × ι) ⊕ (ι × ι) ⊕ (ι × ι) → RLTConstraintIdx ι
    | .inl i => .upper i
    | .inr (.inl i) => .lower i
    | .inr (.inr (.inl p)) => .mccLower p
    | .inr (.inr (.inr (.inl p))) => .mccUpper p
    | .inr (.inr (.inr (.inr (.inl p)))) => .nonnegX p
    | .inr (.inr (.inr (.inr (.inr p)))) => .symmX p
  have hleft : Function.LeftInverse ofSum toSum := by
    rintro (i | i | p | p | p | p) <;> rfl
  have hright : Function.RightInverse ofSum toSum := by
    rintro (i | i | p | p | p | p) <;> rfl
  let e : RLTConstraintIdx ι ≃ ι ⊕ ι ⊕ (ι × ι) ⊕ (ι × ι) ⊕ (ι × ι) ⊕ (ι × ι) :=
    ⟨toSum, ofSum, hleft, hright⟩
  rw [Fintype.sum_equiv e f (fun s ↦ f (ofSum s)) (fun r ↦ congrArg f (hleft r).symm)]
  simp only [Fintype.sum_sum_type, ofSum]
  ring

private lemma rltLPMatrix_transpose_mulVec_inl (y : RLTConstraintIdx ι → ℝ) (k : ι) :
    ((rltLPMatrix ι)ᵀ *ᵥ y) (.inl k) =
      -y (.upper k) + y (.lower k) -
        ∑ j : ι, (y (.mccLower (k, j)) + y (.mccLower (j, k))) +
        ∑ i : ι, y (.mccUpper (i, k)) := by
  simp only [Matrix.mulVec_transpose, vecMul, dotProduct]
  rw [sum_rltConstraintIdx]
  simp only [rltLPMatrix, Matrix.of_apply, mul_ite, mul_neg, mul_one, mul_zero, mul_add,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type, Finset.sum_add_distrib]
  rw [sum_fst_ite k (fun i j ↦ -y (.mccLower (i, j))),
    sum_snd_ite k (fun i j ↦ -y (.mccLower (i, j))),
    sum_snd_ite k (fun i j ↦ y (.mccUpper (i, j)))]
  simp only [Finset.sum_neg_distrib]
  ring

private lemma sum_pair_ite' (i j : ι) (f : ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, (if a = i ∧ b = j then f a b else 0)) = f i j := by
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦
    ite_eq_right fun h ↦ absurd h.1 ha) (by simp),
    Finset.sum_eq_single j (fun b _ hb ↦ ite_eq_right fun h ↦ absurd h.2 hb) (by simp)]
  simp

private lemma sum_pair_ite_swap (i j : ι) (f : ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, (if b = i ∧ a = j then f a b else 0)) = f j i := by
  rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦
    ite_eq_right fun h ↦ absurd h.2 ha) (by simp),
    Finset.sum_eq_single i (fun b _ hb ↦ ite_eq_right fun h ↦ absurd h.1 hb) (by simp)]
  simp

private lemma rltLPMatrix_transpose_mulVec_inr (y : RLTConstraintIdx ι → ℝ) (i j : ι) :
    ((rltLPMatrix ι)ᵀ *ᵥ y) (.inr (i, j)) =
      y (.mccLower (i, j)) - y (.mccUpper (i, j)) + y (.nonnegX (i, j)) +
        y (.symmX (i, j)) - y (.symmX (j, i)) := by
  simp only [Matrix.mulVec_transpose, vecMul, dotProduct]
  rw [sum_rltConstraintIdx]
  simp only [rltLPMatrix, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_neg, mul_sub, Finset.sum_sub_distrib,
    Prod.mk.injEq]
  rw [sum_pair_ite' i j (fun a b ↦ y (.mccLower (a, b))),
    sum_pair_ite' i j (fun a b ↦ -y (.mccUpper (a, b))),
    sum_pair_ite' i j (fun a b ↦ y (.nonnegX (a, b))),
    sum_pair_ite' i j (fun a b ↦ y (.symmX (a, b))),
    sum_pair_ite_swap i j (fun a b ↦ y (.symmX (a, b)))]
  ring

end RLTLPMatrixHelpers

/-- **LP optimality characterization for `(R)` and `(R-D)`**: `(x, X) ∈ rltFeasibleSet ι` is an
optimal solution of `(R)` iff there exist multipliers `(u, v, W, Y, Z)` satisfying
`PaperLib.Optimization.IsRLTKKT`. -/
theorem isMinOn_rltFeasibleSet_iff_kkt {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ)
    {x : ι → ℝ} {X : Matrix ι ι ℝ} (hp : (x, X) ∈ rltFeasibleSet ι) :
    IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2)
        (rltFeasibleSet ι) (x, X) ↔
      ∃ (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ), IsRLTKKT Q c x X u v W Y Z := by
  classical
  have hXsymm : X.IsSymm := (mem_rltFeasibleSet_iff_matrix_ineq.mp hp).2.1
  refine ⟨fun hmin ↦ ?_, fun ⟨u, v, W, Y, Z, hkkt⟩ q hy ↦ ?_⟩
  · let pack : (ι → ℝ) × Matrix ι ι ℝ → (RLTPrimalVar ι → ℝ) := fun q ↦
      Sum.elim q.1 (fun p ↦ q.2 p.1 p.2)
    let unpack : (RLTPrimalVar ι → ℝ) → (ι → ℝ) × Matrix ι ι ℝ := fun z ↦
      (fun i ↦ z (.inl i), Matrix.of fun i j ↦ z (.inr (i, j)))
    have hunpack_pack : ∀ q, unpack (pack q) = q := fun ⟨y, M⟩ ↦ by ext i j <;> rfl
    let b : RLTConstraintIdx ι → ℝ := fun row ↦ match row with
      | .upper _ => -1
      | .lower _ => 0
      | .mccLower _ => -1
      | .mccUpper _ => 0
      | .nonnegX _ => 0
      | .symmX _ => 0
    let cost : RLTPrimalVar ι → ℝ := Sum.elim c (fun p ↦ (1 / 2 : ℝ) * Q p.1 p.2)
    have hcost_eq : ∀ q : (ι → ℝ) × Matrix ι ι ℝ,
        cost ⬝ᵥ pack q = liftedQuadObj Q c q.1 q.2 := fun ⟨y, M⟩ ↦ by
      rw [liftedQuadObj_eq_sum]
      simp only [cost, pack, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_prod_type]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    have hfeas_iff : ∀ z : RLTPrimalVar ι → ℝ,
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible (rltLPMatrix ι) b z ↔
          unpack z ∈ rltFeasibleSet ι := by
      intro z
      rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
        mem_rltFeasibleSet_iff_matrix_ineq]
      refine ⟨fun h ↦ ⟨fun i ↦ ⟨?_, ?_⟩, ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩,
          fun ⟨hbox, hsym, hml, hmu, hnx⟩ row ↦ ?_⟩
      · simpa [b, rltLPMatrix_mulVec_lower] using h (.lower i)
      · have hi := h (.upper i); rw [rltLPMatrix_mulVec_upper] at hi; dsimp [b] at hi; linarith
      · ext i j
        have h1 := h (.symmX (i, j)); rw [rltLPMatrix_mulVec_symmX] at h1; dsimp [b] at h1
        have h2 := h (.symmX (j, i)); rw [rltLPMatrix_mulVec_symmX] at h2; dsimp [b] at h2
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        linarith
      · have hij := h (.mccLower (i, j)); rw [rltLPMatrix_mulVec_mccLower] at hij; dsimp [b] at hij
        simp only [Matrix.of_apply]; linarith
      · have hij := h (.mccUpper (i, j)); rw [rltLPMatrix_mulVec_mccUpper] at hij; dsimp [b] at hij
        simp only [Matrix.of_apply]; linarith
      · simpa [b, rltLPMatrix_mulVec_nonnegX] using h (.nonnegX (i, j))
      · rcases row with i | i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
        · rw [rltLPMatrix_mulVec_upper]; dsimp [b]; linarith [(hbox i).2]
        · rw [rltLPMatrix_mulVec_lower]; exact (hbox i).1
        · rw [rltLPMatrix_mulVec_mccLower]; dsimp [b]
          have := hml i j; simp only [Matrix.of_apply] at this; linarith
        · rw [rltLPMatrix_mulVec_mccUpper]; dsimp [b]
          have := hmu i j; simp only [Matrix.of_apply] at this; linarith
        · rw [rltLPMatrix_mulVec_nonnegX]; exact hnx i j
        · rw [rltLPMatrix_mulVec_symmX]; dsimp [b]
          have := hsym.apply i j; simp only [Matrix.of_apply] at this
          linarith
    have hopt_lp :
        LinearProgramming.IsUnrestrictedIneqPrimalOptimal (rltLPMatrix ι) b cost (pack (x, X)) := by
      refine ⟨(hfeas_iff (pack (x, X))).mpr (by simpa only [hunpack_pack] using hp), fun z hz ↦ ?_⟩
      have hz_eq : pack (unpack z) = z := by ext (i | ⟨i, j⟩) <;> rfl
      rw [← hz_eq, hcost_eq, hcost_eq]
      exact hmin ((hfeas_iff z).mp hz)
    obtain ⟨y, hyOpt, hyEq⟩ :=
      LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
        hopt_lp
    have hyFeas := hyOpt.isUnrestrictedIneqDualFeasible
    have hyComp : ∀ row : RLTConstraintIdx ι,
        ((rltLPMatrix ι *ᵥ pack (x, X)) row - b row) * y row = 0 :=
      (LinearProgramming.unrestrictedIneq_complementary_slackness_iff
        hopt_lp.isUnrestrictedIneqPrimalFeasible hyFeas).mp hyEq.symm
    let u : ι → ℝ := fun i ↦ y (.upper i)
    let v : ι → ℝ := fun i ↦ y (.lower i)
    let W : Matrix ι ι ℝ := Matrix.of fun i j ↦ y (.mccLower (i, j)) + y (.mccLower (j, i))
    let Y : Matrix ι ι ℝ := Matrix.of fun i j ↦ y (.mccUpper (i, j))
    let Z : Matrix ι ι ℝ := Matrix.of fun i j ↦ y (.nonnegX (i, j)) + y (.nonnegX (j, i))
    have hc_eq : -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) = c := by
      ext k
      have hcol := congrFun hyFeas.transpose_mulVec_eq (.inl k)
      rw [rltLPMatrix_transpose_mulVec_inl] at hcol
      simp only [cost, Sum.elim_inl] at hcol
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, mulVec, dotProduct, W, Y,
        Matrix.transpose_apply, Matrix.of_apply, mul_one, u, v]
      linarith
    have hQ_eq : W - Y - Yᵀ + Z = Q := by
      ext i j
      have h1 := congrFun hyFeas.transpose_mulVec_eq (.inr (i, j))
      have h2 := congrFun hyFeas.transpose_mulVec_eq (.inr (j, i))
      rw [rltLPMatrix_transpose_mulVec_inr] at h1 h2
      simp only [cost, Sum.elim_inr] at h1 h2
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, W, Y, Z,
        Matrix.of_apply]
      linarith [hQ.apply i j]
    have hdFeas : IsRLTDualFeasible Q c u v W Y Z :=
      ⟨by ext i j; simp [W, add_comm], by ext i j; simp [Z, add_comm], hc_eq, hQ_eq,
        fun i ↦ hyFeas.nonneg (.upper i), fun i ↦ hyFeas.nonneg (.lower i),
        fun i j ↦ add_nonneg (hyFeas.nonneg (.mccLower (i, j)))
          (hyFeas.nonneg (.mccLower (j, i))),
        fun i j ↦ hyFeas.nonneg (.mccUpper (i, j)),
        fun i j ↦ add_nonneg (hyFeas.nonneg (.nonnegX (i, j))) (hyFeas.nonneg (.nonnegX (j, i)))⟩
    have hcs_u : u ⬝ᵥ (fun i ↦ 1 - x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hci := hyComp (.upper i)
      rw [rltLPMatrix_mulVec_upper] at hci
      dsimp [b, pack, u] at hci ⊢
      linarith
    have hcs_v : v ⬝ᵥ x = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hci := hyComp (.lower i)
      rw [rltLPMatrix_mulVec_lower] at hci
      dsimp [b, pack, v] at hci ⊢
      linarith
    have hcs_W : (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) -
        Matrix.vecMulVec (fun _ ↦ 1) x + Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace = 0 := by
      rw [trace_transpose_mul_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have h1 := hyComp (.mccLower (i, j))
      have h2 := hyComp (.mccLower (j, i))
      rw [rltLPMatrix_mulVec_mccLower] at h1 h2
      dsimp [b, pack] at h1 h2
      have hij : X j i = X i j := hXsymm.apply i j
      rw [hij] at h2
      simp only [W, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
        mul_one, one_mul]
      calc (y (.mccLower (i, j)) + y (.mccLower (j, i))) * (X i j - x i - x j + 1)
          = (X i j - x i - x j - -1) * y (.mccLower (i, j)) +
            (X i j - x j - x i - -1) * y (.mccLower (j, i)) := by ring
        _ = 0 := by rw [h1, h2, add_zero]
    have hcs_Y : (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace = 0 := by
      rw [trace_transpose_mul_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hci := hyComp (.mccUpper (i, j))
      rw [rltLPMatrix_mulVec_mccUpper] at hci
      dsimp [b, pack] at hci
      simp only [Y, Matrix.of_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, one_mul]
      linarith
    have hcs_Z : (Zᵀ * X).trace = 0 := by
      rw [trace_transpose_mul_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have h1 := hyComp (.nonnegX (i, j))
      have h2 := hyComp (.nonnegX (j, i))
      rw [rltLPMatrix_mulVec_nonnegX] at h1 h2
      dsimp [b, pack] at h1 h2
      have hij : X j i = X i j := hXsymm.apply i j
      rw [hij] at h2
      simp only [Z, Matrix.of_apply]
      calc (y (.nonnegX (i, j)) + y (.nonnegX (j, i))) * X i j
          = (X i j - 0) * y (.nonnegX (i, j)) + (X i j - 0) * y (.nonnegX (j, i)) := by ring
        _ = 0 := by rw [h1, h2, add_zero]
    exact ⟨u, v, W, Y, Z, hp, hdFeas, hcs_u, hcs_v, hcs_W, hcs_Y, hcs_Z⟩
  · change liftedQuadObj Q c x X ≤ liftedQuadObj Q c q.1 q.2
    have hgap_x := rlt_duality_gap_eq x hXsymm hkkt.2.1.1 hkkt.2.1.2.2.1 hkkt.2.1.2.2.2.1
    rw [hkkt.2.2.1, hkkt.2.2.2.1, hkkt.2.2.2.2.1, hkkt.2.2.2.2.2.1, hkkt.2.2.2.2.2.2] at hgap_x
    have hgap0 : liftedQuadObj Q c x X = rltDualObj u W := by linarith
    exact hgap0.trans_le (rlt_weak_duality hy hkkt.2.1)

/-- **Strong LP duality and attainment for `(R)` and `(R-D)`**: for symmetric `Q` and `c : ι → ℝ`,
primal and dual optimal solutions are attained and `rltDualVal Q c = rltVal Q c`. -/
theorem rlt_strong_duality_and_attainment {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ) :
    ∃ (x : ι → ℝ) (X : Matrix ι ι ℝ) (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ),
      IsRLTKKT Q c x X u v W Y Z ∧
        liftedQuadObj Q c x X = rltVal Q c ∧
        rltDualObj u W = rltVal Q c := by
  obtain ⟨⟨x, X⟩, hp, hmin⟩ := exists_isMinOn_rltFeasibleSet Q c
  obtain ⟨u, v, W, Y, Z, hkkt⟩ := (isMinOn_rltFeasibleSet_iff_kkt hQ c hp).mp hmin
  have hval : liftedQuadObj Q c x X = rltVal Q c :=
    (isMinOn_rltFeasibleSet_iff_eq_rltVal hp).mp hmin
  have hgap := rlt_duality_gap_eq x hp.2.1 hkkt.2.1.1 hkkt.2.1.2.2.1 hkkt.2.1.2.2.2.1
  rw [hkkt.2.2.1, hkkt.2.2.2.1, hkkt.2.2.2.2.1, hkkt.2.2.2.2.2.1, hkkt.2.2.2.2.2.2] at hgap
  exact ⟨x, X, u, v, W, Y, Z, hkkt, hval, by linarith⟩

/-- Strong LP duality equality `rltDualVal Q c = rltVal Q c` for symmetric `Q`. -/
theorem rltDualVal_eq_rltVal {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ) :
    rltDualVal Q c = rltVal Q c := by
  obtain ⟨x, X, u, v, W, Y, Z, hkkt, _, hd⟩ := rlt_strong_duality_and_attainment hQ c
  refine le_antisymm ?_ (hd ▸ le_csSup ?_ ⟨u, v, W, Y, Z, hkkt.2.1, rfl⟩)
  · refine csSup_le ⟨rltDualObj u W, ⟨u, v, W, Y, Z, hkkt.2.1, rfl⟩⟩ ?_
    rintro _ ⟨u', v', W', Y', Z', hd', rfl⟩
    exact (rlt_weak_duality hkkt.1 hd').trans_eq ((isMinOn_rltFeasibleSet_iff_eq_rltVal hkkt.1).mp
      ((isMinOn_rltFeasibleSet_iff_kkt hQ c hkkt.1).mpr ⟨u, v, W, Y, Z, hkkt⟩))
  · exact ⟨liftedQuadObj Q c x X,
      by rintro _ ⟨u', v', W', Y', Z', hd', rfl⟩; exact rlt_weak_duality hkkt.1 hd'⟩

end RLTDuality

end PaperLib.Optimization
