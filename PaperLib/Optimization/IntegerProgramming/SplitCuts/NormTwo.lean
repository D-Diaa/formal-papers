module

public import PaperLib.Optimization.IntegerProgramming.SplitCuts.Subadditive

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# $\ell_2$-Normalized CGP Representability via Rank-One Quadratic Normalizations

This module proves that every violated tight cut in the homogeneous disjunctive cut cone
$\mathcal{C}(A, b, \pi, \eta)$ — and in particular every undominated canonical subadditive
cut separating a nonnegative point $\bar{x} \ge 0$ — is an **optimal** solution of the
$\ell_2$-normalized cut-generating program $\mathrm{CGP}(A, b, \pi, \eta, D, 2, \bar{x})$ for an
explicit symmetric positive semidefinite rank-$1$ normalization matrix $D$:

- Selection of an active linear piece `PaperLib.Optimization.SplitCuts.cgpActiveFunctional` for
  the coordinatewise minimum/maximum objective at `(u⋆, v⋆)`, with explicit evaluation
  (`cgpActiveFunctional_dotProduct`), exact attainment (`cgpActiveFunctional_dotProduct_eq`), and
  global domination over the entire cut cone (`InCutCone.obj_le_cgpActiveFunctional_dotProduct`).
- Construction of the rank-$1$ symmetric positive semidefinite normalization matrix
  `PaperLib.Optimization.SplitCuts.cgpRankOneNormMatrix`
  ($D = \frac{1}{\|c\|_2 (c^\top z^\star)} c c^\top$), coordinate evaluation
  (`cgpRankOneNormMatrix_apply`), symmetry (`cgpRankOneNormMatrix_isSymm`), positive
  semidefiniteness (`cgpRankOneNormMatrix_posSemidef`), and exact $\ell_2$-norm evaluation
  (`norm_cgpRankOneNormMatrix_mulVec_two`).
- **General $\ell_2$-CGP optimality theorem** (`exists_posSemidef_isCgpOptimal_two`): any tight
  cone point $(g^\star, h^\star, u^\star, v^\star)$ with $(g^\star)^\top \bar{x} - h^\star > 0$
  for $\bar{x} \ge 0$ is optimal for $\mathrm{CGP}(A, b, \pi, \eta, D, 2, \bar{x})$ for a symmetric
  positive semidefinite matrix $D$.
- **Subadditive cut $\ell_2$-CGP representability**
  (`exists_subaddSplit_isCgpOptimal_two`, `cgpNormTwoPsdClosure_subset_subaddCutClosure`,
  `cgpNormTwoClosure_subset_subaddCutClosure`): every canonical subadditive cut cutting off
  $\bar{x} \ge 0$ (at $t^\star = \{-b^\top w\}$) is generated as an optimal solution of
  $\mathrm{CGP}(A, b, \pi, \eta, D, 2, \bar{x})$ for an integer split disjunction $(\pi, \eta)$
  and symmetric positive semidefinite $D$, so both the general closure `cgpNormTwoClosure` and the
  PSD-normalized closure `cgpNormTwoPsdClosure` of $\ell_2$-CGP cuts are contained in the closure
  `subaddCutClosure` of canonical subadditive cuts.

## Main declarations

- `PaperLib.Optimization.SplitCuts.cgpActiveFunctional`,
  `PaperLib.Optimization.SplitCuts.cgpActiveFunctional_dotProduct`,
  `PaperLib.Optimization.SplitCuts.cgpActiveFunctional_dotProduct_eq`,
  `PaperLib.Optimization.SplitCuts.InCutCone.obj_le_cgpActiveFunctional_dotProduct`: active linear
  majorant for the exact reduced CGP objective.
- `PaperLib.Optimization.SplitCuts.cgpRankOneNormMatrix`,
  `PaperLib.Optimization.SplitCuts.cgpRankOneNormMatrix_apply`,
  `PaperLib.Optimization.SplitCuts.cgpRankOneNormMatrix_isSymm`,
  `PaperLib.Optimization.SplitCuts.cgpRankOneNormMatrix_posSemidef`,
  `PaperLib.Optimization.SplitCuts.norm_cgpRankOneNormMatrix_mulVec_two`: rank-$1$ symmetric
  positive semidefinite normalization matrix and exact $\ell_2$-norm formula.
- `PaperLib.Optimization.SplitCuts.exists_posSemidef_isCgpOptimal_two`: every violated tight
  disjunctive cone cut is $\ell_2$-CGP optimal for some symmetric positive semidefinite
  normalization matrix.
- `PaperLib.Optimization.SplitCuts.cgpNormTwoClosure`,
  `PaperLib.Optimization.SplitCuts.mem_cgpNormTwoClosure_iff`,
  `PaperLib.Optimization.SplitCuts.cgpNormTwoPsdClosure`,
  `PaperLib.Optimization.SplitCuts.mem_cgpNormTwoPsdClosure_iff`,
  `PaperLib.Optimization.SplitCuts.subaddCutClosure`,
  `PaperLib.Optimization.SplitCuts.mem_subaddCutClosure_iff`,
  `PaperLib.Optimization.SplitCuts.exists_subaddSplit_isCgpOptimal_two`,
  `PaperLib.Optimization.SplitCuts.cgpNormTwoClosure_subset_cgpNormTwoPsdClosure`,
  `PaperLib.Optimization.SplitCuts.cgpNormTwoPsdClosure_subset_subaddCutClosure`,
  `PaperLib.Optimization.SplitCuts.cgpNormTwoClosure_subset_subaddCutClosure`: $\ell_2$-CGP
  representability of canonical subadditive cuts and closure inclusions.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics **271**, Springer, Cham, 2014, DOI `10.1007/978-3-319-11008-0`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  DOI `10.1002/9781118627372`.
- E. Balas, S. Ceria, and G. Cornuéjols, "A lift-and-project cutting plane algorithm for mixed
  0–1 programs", *Math. Program.* **58** (1993), 295–324, DOI `10.1007/bf01581273`.
- A. Caprara and A. N. Letchford, "On the separation of split cuts and related inequalities",
  *Math. Program.* **94** (2003), 279–294, DOI `10.1007/s10107-002-0320-3`.
- K. Andersen, G. Cornuéjols, and Y. Li, "Reduce-and-Split Cuts: Improving the Performance of
  Mixed-Integer Gomory Cuts", *Management Science* **51** (2005), 1720–1732,
  DOI `10.1287/mnsc.1050.0382`.
- G. Cornuéjols, "Valid inequalities for mixed integer linear programs", *Math. Program.* **112**
  (2008), 3–44, DOI `10.1007/s10107-006-0086-0`.
-/

public section

open scoped Matrix ENNReal

namespace PaperLib.Optimization.SplitCuts

section NormTwoRepresentability

variable {m n : Type*} [Fintype m] [Fintype n]

/-- An active linear functional $c^\star = (c_u^\star, c_v^\star)$ on $(m \oplus 1) \oplus
(m \oplus 1)$ supporting the exact reduced CGP objective at `(u⋆, v⋆)` for `xbar`: for each
coordinate `j`, selects whichever branch attains `cgpOptimalCut A π u⋆ v⋆ j`, and selects
whichever branch attains `cgpOptimalRhs b η u⋆ v⋆`. -/
@[expose]
noncomputable def cgpActiveFunctional (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (xbar : n → ℝ) (ustar vstar : m ⊕ Unit → ℝ) : (m ⊕ Unit) ⊕ (m ⊕ Unit) → ℝ := by
  classical
  exact fun r ↦
    match r with
    | Sum.inl (Sum.inl i) =>
        (∑ j : n, if disjLhsU A π ustar j ≤ disjLhsV A π vstar j then xbar j * A i j else 0) -
          if disjRhsV b η vstar ≤ disjRhsU b η ustar then b i else 0
    | Sum.inl (Sum.inr ()) =>
        (∑ j : n, if disjLhsU A π ustar j ≤ disjLhsV A π vstar j then xbar j * π j else 0) -
          if disjRhsV b η vstar ≤ disjRhsU b η ustar then η else 0
    | Sum.inr (Sum.inl i) =>
        (∑ j : n, if disjLhsU A π ustar j ≤ disjLhsV A π vstar j then 0 else xbar j * A i j) -
          if disjRhsV b η vstar ≤ disjRhsU b η ustar then 0 else b i
    | Sum.inr (Sum.inr ()) =>
        (∑ j : n, if disjLhsU A π ustar j ≤ disjLhsV A π vstar j then 0 else -(xbar j * π j)) -
          if disjRhsV b η vstar ≤ disjRhsU b η ustar then 0 else -(η + 1)

/-- Explicit dot-product evaluation of `cgpActiveFunctional` against any `(u, v)`. -/
lemma cgpActiveFunctional_dotProduct (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (xbar : n → ℝ) (ustar vstar u v : m ⊕ Unit → ℝ) :
    cgpActiveFunctional A b π η xbar ustar vstar ⬝ᵥ Sum.elim u v =
      (∑ j : n, xbar j *
        (if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
         then disjLhsU A π u j else disjLhsV A π v j)) -
      (if disjRhsV b η vstar ≤ disjRhsU b η ustar
       then disjRhsU b η u else disjRhsV b η v) := by
  classical
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    cgpActiveFunctional]
  have h1 :
      ∑ i : m,
          ((∑ j : n,
              if disjLhsU A π ustar j ≤ disjLhsV A π vstar j then xbar j * A i j else 0) -
            if disjRhsV b η vstar ≤ disjRhsU b η ustar then b i else 0) * u (Sum.inl i) =
        (∑ j : n,
          if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
          then xbar j * (Aᵀ *ᵥ fun i ↦ u (Sum.inl i)) j else 0) -
        (if disjRhsV b η vstar ≤ disjRhsU b η ustar
         then b ⬝ᵥ fun i ↦ u (Sum.inl i) else 0) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · simp
    · split_ifs
      · rfl
      · simp
  have h2 :
      ∑ i : m,
          ((∑ j : n,
              if disjLhsU A π ustar j ≤ disjLhsV A π vstar j then 0 else xbar j * A i j) -
            if disjRhsV b η vstar ≤ disjRhsU b η ustar then 0 else b i) * v (Sum.inl i) =
        (∑ j : n,
          if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
          then 0 else xbar j * (Aᵀ *ᵥ fun i ↦ v (Sum.inl i)) j) -
        (if disjRhsV b η vstar ≤ disjRhsU b η ustar
         then 0 else b ⬝ᵥ fun i ↦ v (Sum.inl i)) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · simp
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    · split_ifs
      · simp
      · rfl
  rw [h1, h2]
  have hcomb :
      (∑ j : n,
        if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
        then xbar j * (Aᵀ *ᵥ fun i ↦ u (Sum.inl i)) j else 0) +
      (∑ j : n,
        if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
        then xbar j * π j else 0) * u (Sum.inr ()) +
      (∑ j : n,
        if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
        then 0 else xbar j * (Aᵀ *ᵥ fun i ↦ v (Sum.inl i)) j) +
      (∑ j : n,
        if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
        then 0 else -(xbar j * π j)) * v (Sum.inr ()) =
      ∑ j : n, xbar j *
        (if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
         then disjLhsU A π u j else disjLhsV A π v j) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp only [disjLhsU_apply, disjLhsV_apply] <;> ring
  have hrhs :
      (if disjRhsV b η vstar ≤ disjRhsU b η ustar then b ⬝ᵥ fun i ↦ u (Sum.inl i) else 0) +
      (if disjRhsV b η vstar ≤ disjRhsU b η ustar then η else 0) * u (Sum.inr ()) +
      (if disjRhsV b η vstar ≤ disjRhsU b η ustar then 0 else b ⬝ᵥ fun i ↦ v (Sum.inl i)) +
      (if disjRhsV b η vstar ≤ disjRhsU b η ustar then 0 else -(η + 1)) * v (Sum.inr ()) =
      if disjRhsV b η vstar ≤ disjRhsU b η ustar
      then disjRhsU b η u else disjRhsV b η v := by
    split_ifs <;> simp only [disjRhsU_eq, disjRhsV_eq] <;> ring
  linarith [hcomb, hrhs]

/-- Exact attainment: at `(u⋆, v⋆)`, the active linear functional equals the exact reduced CGP
objective `(cgpOptimalCut A π u⋆ v⋆) ⬝ᵥ xbar - cgpOptimalRhs b η u⋆ v⋆`. -/
theorem cgpActiveFunctional_dotProduct_eq (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (xbar : n → ℝ) (ustar vstar : m ⊕ Unit → ℝ) :
    cgpActiveFunctional A b π η xbar ustar vstar ⬝ᵥ Sum.elim ustar vstar =
      cgpOptimalCut A π ustar vstar ⬝ᵥ xbar - cgpOptimalRhs b η ustar vstar := by
  rw [cgpActiveFunctional_dotProduct]
  congr 1
  · simp only [dotProduct, cgpOptimalCut_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [min_eq_left h, mul_comm]
    · rw [min_eq_right (le_of_not_ge h), mul_comm]
  · rw [cgpOptimalRhs_def]
    split_ifs with h
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h)]

/-- Global linear domination: for every `(g, h, u, v)` in the disjunctive cut cone and `xbar ≥ 0`,
$g^\top \bar{x} - h \le c^\star \cdot (u, v)$. -/
theorem InCutCone.obj_le_cgpActiveFunctional_dotProduct
    {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {xbar g : n → ℝ} {h : ℝ} {ustar vstar u v : m ⊕ Unit → ℝ}
    (hxbar : 0 ≤ xbar) (hcone : InCutCone A b π η g h u v) :
    g ⬝ᵥ xbar - h ≤ cgpActiveFunctional A b π η xbar ustar vstar ⬝ᵥ Sum.elim u v := by
  rw [cgpActiveFunctional_dotProduct]
  have hg : g ⬝ᵥ xbar ≤
      ∑ j : n, xbar j *
        (if disjLhsU A π ustar j ≤ disjLhsV A π vstar j
         then disjLhsU A π u j else disjLhsV A π v j) := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm (g j) (xbar j)]
    refine mul_le_mul_of_nonneg_left ?_ (hxbar j)
    split_ifs
    · exact hcone.1 j
    · exact hcone.2.1 j
  have hh :
      (if disjRhsV b η vstar ≤ disjRhsU b η ustar
       then disjRhsU b η u else disjRhsV b η v) ≤ h := by
    split_ifs
    · exact hcone.2.2.1
    · exact hcone.2.2.2.1
  linarith

/-- Rank-$1$ symmetric matrix $D(c, \alpha) = \frac{1}{\|c\|_2 \cdot \alpha} c c^\top$ on a
finite coordinate space `ι`, scaled so that $\|D(c, \alpha) z\|_2 = |c^\top z| / \alpha$ whenever
$c \ne 0$ and $\alpha > 0$. -/
@[expose]
noncomputable def cgpRankOneNormMatrix {ι : Type*} [Fintype ι] (c : ι → ℝ) (α : ℝ) :
    Matrix ι ι ℝ :=
  (1 / (‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c‖ * α)) • Matrix.vecMulVec c c

/-- Coordinate evaluation of `cgpRankOneNormMatrix`. -/
@[grind =]
lemma cgpRankOneNormMatrix_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (α : ℝ) (i j : ι) :
    cgpRankOneNormMatrix c α i j =
      (1 / (‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c‖ * α)) * (c i * c j) :=
  rfl

/-- Symmetry of `cgpRankOneNormMatrix`. -/
theorem cgpRankOneNormMatrix_isSymm {ι : Type*} [Fintype ι] (c : ι → ℝ) (α : ℝ) :
    (cgpRankOneNormMatrix c α).IsSymm := by
  ext i j
  simp [cgpRankOneNormMatrix, Matrix.vecMulVec_apply, mul_comm]

/-- Positive semidefiniteness of `cgpRankOneNormMatrix c α` for every `α ≥ 0`. -/
theorem cgpRankOneNormMatrix_posSemidef {ι : Type*} [Fintype ι] (c : ι → ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    (cgpRankOneNormMatrix c α).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (cgpRankOneNormMatrix_isSymm c α).eq
  · have hscale : 0 ≤ 1 / (‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c‖ * α) :=
      div_nonneg zero_le_one (mul_nonneg (norm_nonneg _) hα)
    have hsum :
        x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * cgpRankOneNormMatrix c α i j * xj) =
          (1 / (‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c‖ * α)) *
            (x.sum fun i xi ↦ xi * c i) ^ 2 := by
      simp only [cgpRankOneNormMatrix, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        star_trivial, sq, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact mul_nonneg hscale (sq_nonneg _)

/-- Exact $\ell_2$-norm formula: for `c ≠ 0` and `α > 0`,
$\|D(c, \alpha) z\|_2 = |c^\top z| / \alpha$. -/
theorem norm_cgpRankOneNormMatrix_mulVec_two {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : c ≠ 0)
    {α : ℝ} (hα : 0 < α) (z : ι → ℝ) :
    ‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm (cgpRankOneNormMatrix c α *ᵥ z)‖ =
      |c ⬝ᵥ z| / α := by
  have hc_norm_ne : ‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c‖ ≠ 0 := by
    intro hzero
    have h0 : (WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c = 0 := norm_eq_zero.mp hzero
    exact hc ((WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm.injective (by simpa using h0))
  have hc_norm_pos : 0 < ‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc_norm_ne)
  have hmv :
      cgpRankOneNormMatrix c α *ᵥ z =
        ((c ⬝ᵥ z) / (‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c‖ * α)) • c := by
    ext i
    simp only [cgpRankOneNormMatrix, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Pi.smul_apply, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have heq :
      (WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm (cgpRankOneNormMatrix c α *ᵥ z) =
        ((c ⬝ᵥ z) / (‖(WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c‖ * α)) •
          (WithLp.equiv (2 : ℝ≥0∞) (ι → ℝ)).symm c := by
    rw [hmv]
    rfl
  rw [heq, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos hc_norm_pos hα)]
  field_simp [hc_norm_pos.ne', hα.ne']

/-- **$\ell_2$-normalized CGP optimality for any violated tight disjunctive cone cut.**
Given `xbar ≥ 0` and nonnegative multipliers `(u⋆, v⋆)` whose tight disjunctive cut
`(g⋆, h⋆) = (cgpOptimalCut A π u⋆ v⋆, cgpOptimalRhs b η u⋆ v⋆)` strictly violates `xbar`
($g^{\star\top} \bar{x} - h^\star > 0$), there exists a symmetric positive semidefinite
normalization matrix $D$ such that `(g⋆, h⋆, u⋆, v⋆)` is optimal for
$\mathrm{CGP}(A, b, \pi, \eta, D, 2, \bar{x})$ with $\|D (u^\star, v^\star)\|_2 = 1$. -/
theorem exists_posSemidef_isCgpOptimal_two (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    {xbar : n → ℝ} (hxbar : 0 ≤ xbar) {ustar vstar : m ⊕ Unit → ℝ}
    (hu : 0 ≤ ustar) (hv : 0 ≤ vstar)
    (hpos : 0 < cgpOptimalCut A π ustar vstar ⬝ᵥ xbar - cgpOptimalRhs b η ustar vstar) :
    ∃ D : Matrix ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ,
      D.PosSemidef ∧
      ‖(WithLp.equiv (2 : ℝ≥0∞) _).symm (D *ᵥ Sum.elim ustar vstar)‖ = 1 ∧
      IsCgpOptimal A b π η D 2 xbar
        (cgpOptimalCut A π ustar vstar) (cgpOptimalRhs b η ustar vstar) ustar vstar := by
  let c := cgpActiveFunctional A b π η xbar ustar vstar
  let α := cgpOptimalCut A π ustar vstar ⬝ᵥ xbar - cgpOptimalRhs b η ustar vstar
  have hcz : c ⬝ᵥ Sum.elim ustar vstar = α :=
    cgpActiveFunctional_dotProduct_eq A b π η xbar ustar vstar
  have hc_ne : c ≠ 0 := by
    intro h0
    have : (0 : ℝ) = α := by simpa [h0] using hcz
    linarith
  let D := cgpRankOneNormMatrix c α
  have hD_norm : ∀ u v : m ⊕ Unit → ℝ,
      ‖(WithLp.equiv (2 : ℝ≥0∞) _).symm (D *ᵥ Sum.elim u v)‖ = |c ⬝ᵥ Sum.elim u v| / α :=
    fun u v ↦ norm_cgpRankOneNormMatrix_mulVec_two hc_ne hpos (Sum.elim u v)
  have hnorm_star : ‖(WithLp.equiv (2 : ℝ≥0∞) _).symm (D *ᵥ Sum.elim ustar vstar)‖ = 1 := by
    rw [hD_norm, hcz, abs_of_pos hpos, div_self hpos.ne']
  refine ⟨D, cgpRankOneNormMatrix_posSemidef c hpos.le, hnorm_star, ?_, ?_⟩
  · exact ⟨cgpOptimal_inCutCone A b π η hu hv, hnorm_star.le⟩
  · intro g' h' u' v' hfeas
    have hdom : g' ⬝ᵥ xbar - h' ≤ c ⬝ᵥ Sum.elim u' v' :=
      hfeas.1.obj_le_cgpActiveFunctional_dotProduct hxbar
    have hnorm_le : |c ⬝ᵥ Sum.elim u' v'| / α ≤ 1 := by
      rw [← hD_norm u' v']
      exact hfeas.2
    have habs_le : |c ⬝ᵥ Sum.elim u' v'| ≤ α := (div_le_one hpos).mp hnorm_le
    exact hdom.trans ((le_abs_self _).trans habs_le)

/-- **$\ell_2$-normalized CGP representability of canonical subadditive cuts.**
Whenever `xbar ≥ 0` is strictly cut off by the canonical subadditive inequality at
$t^\star = \{-b^\top w\}$, there exist a valid integer split disjunction $(\pi, \eta)$ and a
symmetric positive semidefinite normalization matrix $D$ such that the equivalent split cut
$(g^\star, h^\star, u^\star, v^\star)$ is an optimal solution of
$\mathrm{CGP}(A, b, \pi, \eta, D, 2, \bar{x})$. -/
theorem exists_subaddSplit_isCgpOptimal_two (A : Matrix m n ℝ) (b : m → ℝ) (w : m → ℝ)
    {xbar : n → ℝ} (hxbar : 0 ≤ xbar)
    (hviol : subaddCutVec A w (Int.fract (-(b ⬝ᵥ w))) ⬝ᵥ xbar <
      subaddPhi w (Int.fract (-(b ⬝ᵥ w))) (-b)) :
    ∃ (π : n → ℤ) (η : ℤ)
      (D : Matrix ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ)
      (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ),
      D.PosSemidef ∧
      IsCgpOptimal A b (fun j ↦ (π j : ℝ)) (η : ℝ) D 2 xbar g h u v ∧
      (∀ x : n → ℝ, g ⬝ᵥ x ≤ h ↔
        subaddPhi w (Int.fract (-(b ⬝ᵥ w))) (-b) ≤
          subaddCutVec A w (Int.fract (-(b ⬝ᵥ w))) ⬝ᵥ x) := by
  let π := subaddSplitDisj A b w
  let η := subaddSplitEta b w
  let u := subaddSplitU b w
  let v := subaddSplitV b w
  have hrhs : cgpOptimalRhs b (η : ℝ) u v = subaddSplitH b w := by
    rw [cgpOptimalRhs_def, subaddSplit_disjRhsU_eq_disjRhsV, max_self]
    rfl
  have hcut_eq : cgpOptimalCut A (fun j ↦ (π j : ℝ)) u v = subaddSplitG A b w := rfl
  have hpos : 0 < subaddSplitG A b w ⬝ᵥ xbar - subaddSplitH b w := by
    set t := Int.fract (-(b ⬝ᵥ w))
    have h1t : 0 < 1 - t := sub_pos.mpr (Int.fract_lt_one _)
    have hg : subaddSplitG A b w ⬝ᵥ xbar = -(1 - t) * (subaddCutVec A w t ⬝ᵥ xbar) := by
      simp only [dotProduct, subaddSplitG_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change -(1 - t) * subaddCutVec A w t j * xbar j =
        -(1 - t) * (subaddCutVec A w t j * xbar j)
      ring
    rw [hg, subaddSplitH_eq]
    change 0 < -(1 - t) * (subaddCutVec A w t ⬝ᵥ xbar) - -(1 - t) * subaddPhi w t (-b)
    nlinarith
  have hpos' :
      0 < cgpOptimalCut A (fun j ↦ (π j : ℝ)) u v ⬝ᵥ xbar - cgpOptimalRhs b (η : ℝ) u v := by
    rwa [hcut_eq, hrhs]
  obtain ⟨D, hDpsd, _, hopt⟩ :=
    exists_posSemidef_isCgpOptimal_two A b (fun j ↦ (π j : ℝ)) (η : ℝ) hxbar
      (subaddSplitU_nonneg b w) (subaddSplitV_nonneg b w) hpos'
  rw [hcut_eq, hrhs] at hopt
  exact ⟨π, η, D, subaddSplitG A b w, subaddSplitH b w, u, v, hDpsd, hopt,
    subaddSplit_ineq_iff_subaddCut A b w⟩

/-- The closure of $\ell_2$-normalized CGP cuts over valid integer split disjunctions: the set of
points $x \in \tilde{X}(A, b)$ not cut off by any optimal cut of $\mathrm{CGP}(A, b, \pi, \eta,
D, 2, x)$ for any integer split disjunction $(\pi, \eta)$ and matrix $D$. -/
@[expose]
def cgpNormTwoClosure (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x ∈ relaxRegion A b |
    ∀ (π : n → ℤ) (η : ℤ)
      (D : Matrix ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ)
      (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ),
      IsCgpOptimal A b (fun j ↦ (π j : ℝ)) (η : ℝ) D 2 x g h u v →
      g ⬝ᵥ x ≤ h}

/-- Membership characterization for `cgpNormTwoClosure`. -/
lemma mem_cgpNormTwoClosure_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ cgpNormTwoClosure A b ↔
      x ∈ relaxRegion A b ∧
      ∀ (π : n → ℤ) (η : ℤ)
        (D : Matrix ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ)
        (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ),
        IsCgpOptimal A b (fun j ↦ (π j : ℝ)) (η : ℝ) D 2 x g h u v →
        g ⬝ᵥ x ≤ h :=
  Iff.rfl

/-- The closure of $\ell_2$-normalized CGP cuts over valid integer split disjunctions with
symmetric positive semidefinite normalization matrices: the set of points $x \in \tilde{X}(A, b)$
not cut off by any optimal cut of $\mathrm{CGP}(A, b, \pi, \eta, D, 2, x)$ for any integer split
disjunction $(\pi, \eta)$ and positive semidefinite matrix $D$. -/
@[expose]
def cgpNormTwoPsdClosure (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x ∈ relaxRegion A b |
    ∀ (π : n → ℤ) (η : ℤ)
      (D : Matrix ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ)
      (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ),
      D.PosSemidef →
      IsCgpOptimal A b (fun j ↦ (π j : ℝ)) (η : ℝ) D 2 x g h u v →
      g ⬝ᵥ x ≤ h}

/-- Membership characterization for `cgpNormTwoPsdClosure`. -/
lemma mem_cgpNormTwoPsdClosure_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ cgpNormTwoPsdClosure A b ↔
      x ∈ relaxRegion A b ∧
      ∀ (π : n → ℤ) (η : ℤ)
        (D : Matrix ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ)
        (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ),
        D.PosSemidef →
        IsCgpOptimal A b (fun j ↦ (π j : ℝ)) (η : ℝ) D 2 x g h u v →
        g ⬝ᵥ x ≤ h :=
  Iff.rfl

/-- Restricting normalization matrices to positive semidefinite ones gives a larger closure. -/
theorem cgpNormTwoClosure_subset_cgpNormTwoPsdClosure (A : Matrix m n ℝ) (b : m → ℝ) :
    cgpNormTwoClosure A b ⊆ cgpNormTwoPsdClosure A b :=
  fun _ ⟨hx_rel, hx_cgp⟩ ↦ ⟨hx_rel, fun π η D g h u v _ hopt ↦ hx_cgp π η D g h u v hopt⟩

/-- The closure of canonical subadditive cuts over all $w \in \mathbb{R}^m$ with
$t^\star = \{-b^\top w\}$. -/
@[expose]
def subaddCutClosure (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x ∈ relaxRegion A b |
    ∀ w : m → ℝ,
      subaddPhi w (Int.fract (-(b ⬝ᵥ w))) (-b) ≤
        subaddCutVec A w (Int.fract (-(b ⬝ᵥ w))) ⬝ᵥ x}

/-- Membership characterization for `subaddCutClosure`. -/
lemma mem_subaddCutClosure_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ subaddCutClosure A b ↔
      x ∈ relaxRegion A b ∧
      ∀ w : m → ℝ,
        subaddPhi w (Int.fract (-(b ⬝ᵥ w))) (-b) ≤
          subaddCutVec A w (Int.fract (-(b ⬝ᵥ w))) ⬝ᵥ x :=
  Iff.rfl

/-- **PSD closure inclusion.** Every point in the PSD-normalized $\ell_2$-CGP closure satisfies
every canonical subadditive cut. -/
theorem cgpNormTwoPsdClosure_subset_subaddCutClosure (A : Matrix m n ℝ) (b : m → ℝ) :
    cgpNormTwoPsdClosure A b ⊆ subaddCutClosure A b := by
  rintro x ⟨hx_rel, hx_cgp⟩
  refine ⟨hx_rel, fun w ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨π, η, D, g, h, u, v, hDpsd, hopt, hiff⟩ :=
    exists_subaddSplit_isCgpOptimal_two A b w hx_rel.2 hnot
  have hle : g ⬝ᵥ x ≤ h := hx_cgp π η D g h u v hDpsd hopt
  exact not_le_of_gt hnot ((hiff x).mp hle)

/-- **Closure inclusion.** Every point in the $\ell_2$-CGP closure satisfies every canonical
subadditive cut (so the $\ell_2$-CGP closure is at least as tight as the subadditive Gomory cut
closure). -/
theorem cgpNormTwoClosure_subset_subaddCutClosure (A : Matrix m n ℝ) (b : m → ℝ) :
    cgpNormTwoClosure A b ⊆ subaddCutClosure A b :=
  fun _ hx ↦
    cgpNormTwoPsdClosure_subset_subaddCutClosure A b
      (cgpNormTwoClosure_subset_cgpNormTwoPsdClosure A b hx)

end NormTwoRepresentability

end PaperLib.Optimization.SplitCuts
