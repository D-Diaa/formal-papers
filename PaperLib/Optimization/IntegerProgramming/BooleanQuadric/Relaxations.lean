module

public import PaperLib.Optimization.IntegerProgramming.BooleanQuadric.Defs
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shor Semidefinite and McCormick Envelope Relaxations

Convex relaxations for the Boolean Quadric Polytope $\mathrm{BQP}_n$ and the Quadratic Programming
Box polytope $\mathrm{QPB}_n$: the Shor semidefinite relaxation via Schur complement and spectral
eigen-cut separation, together with the off-diagonal and diagonal McCormick envelope inequalities
and exact two-variable sufficiency of the McCormick envelope.

## Main definitions

- **Shor SDP lift and feasibility**:
  `PaperLib.Optimization.BooleanQuadric.sdpLiftMatrix`,
  `PaperLib.Optimization.BooleanQuadric.IsSDPFeasible`.
- **McCormick envelope feasibility and linear inequalities**:
  `PaperLib.Optimization.BooleanQuadric.IsMcCormickFeasible`,
  `PaperLib.Optimization.BooleanQuadric.IsDiagMcCormickFeasible`,
  `PaperLib.Optimization.BooleanQuadric.mcCormickNonneg`,
  `PaperLib.Optimization.BooleanQuadric.mcCormickLeLeft`,
  `PaperLib.Optimization.BooleanQuadric.mcCormickLeRight`,
  `PaperLib.Optimization.BooleanQuadric.mcCormickGeSumSubOne`.

## Main results

- `PaperLib.Optimization.BooleanQuadric.isSDPFeasible_iff_schur`,
  `PaperLib.Optimization.BooleanQuadric.isSDPFeasible_qpbLift`,
  `PaperLib.Optimization.BooleanQuadric.convex_isSDPFeasible`,
  `PaperLib.Optimization.BooleanQuadric.isSDPFeasible_of_mem_qpbPolytope`,
  `PaperLib.Optimization.BooleanQuadric.IsSDPFeasible.isSymm`,
  `PaperLib.Optimization.BooleanQuadric.IsSDPFeasible.quadForm_nonneg`,
  `PaperLib.Optimization.BooleanQuadric.IsSDPFeasible.diag_ge_sq`,
  `PaperLib.Optimization.BooleanQuadric.IsSDPFeasible.two_mul_fst_sub_diag_le_one`: Schur
  complement equivalence, convexity, and quadratic eigen-cut validity of the Shor SDP relaxation.
- `PaperLib.Optimization.BooleanQuadric.not_isSDPFeasible_iff_exists_eigencut`,
  `PaperLib.Optimization.BooleanQuadric.isSDPFeasible_iff_eigenvalues_nonneg`,
  `PaperLib.Optimization.BooleanQuadric.isSDPFeasible_iff_minEigenvalue_nonneg`,
  `PaperLib.Optimization.BooleanQuadric.not_isSDPFeasible_iff_exists_unit_eigencut`,
  `PaperLib.Optimization.BooleanQuadric.minEigenvalue_le_eigencut`,
  `PaperLib.Optimization.BooleanQuadric.eigencut_eq_minEigenvalue_of_eigenvector`,
  `PaperLib.Optimization.BooleanQuadric.exists_eigenvector_neg_eigencut_of_not_isSDPFeasible`:
  spectral and unit-vector eigen-cut separation for the Shor SDP relaxation.
- `PaperLib.Optimization.BooleanQuadric.validQPB_mcCormickNonneg`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_mcCormickLeLeft`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_mcCormickLeRight`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_mcCormickGeSumSubOne`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_mcCormickNonneg`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_mcCormickLeLeft`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_mcCormickLeRight`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_mcCormickGeSumSubOne`,
  `PaperLib.Optimization.BooleanQuadric.isMcCormickFeasible_of_mem_qpbPolytope`,
  `PaperLib.Optimization.BooleanQuadric.isDiagMcCormickFeasible_of_mem_qpbPolytope`,
  `PaperLib.Optimization.BooleanQuadric.two_mul_fst_sub_diag_le_one_of_mem_qpbPolytope`,
  `PaperLib.Optimization.BooleanQuadric.IsSDPFeasible.eval_eigencut_diag_le`,
  `PaperLib.Optimization.BooleanQuadric.IsMcCormickFeasible.fst_nonneg_le_one`,
  `PaperLib.Optimization.BooleanQuadric.IsMcCormickFeasible.fst_mem_Icc`,
  `PaperLib.Optimization.BooleanQuadric.IsMcCormickFeasible.offDiag_nonneg`,
  `PaperLib.Optimization.BooleanQuadric.evalQPB_nonneg_of_isMcCormickFeasible_of_two_vars`:
  validity of the McCormick envelope inequalities and exact two-variable sufficiency.

## References

- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I -
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175,
  `doi:10.1007/bf01580665`.
- M. Padberg, *The boolean quadric polytope: Some characteristics, facets and relatives*,
  Mathematical Programming 45 (1989), 139–172, `doi:10.1007/bf01589101`.
- Y. Nesterov, *Semidefinite relaxation and nonconvex quadratic optimization*, Optimization Methods
  and Software 9 (1998), 141–160, `doi:10.1080/10556789808805690`.
- Z.-Q. Luo, W.-K. Ma, A. M.-C. So, Y. Ye, and S.-Z. Zhang, *Semidefinite Relaxation of Quadratic
  Optimization Problems*, IEEE Signal Processing Magazine 27 (2010), 20–34,
  `doi:10.1109/msp.2010.936019`.
- H. D. Sherali and W. P. Adams, *A Reformulation-Linearization Technique for Solving Discrete and
  Continuous Nonconvex Problems*, Springer, 1999, `doi:10.1007/978-1-4757-4388-3`.
- H. Wolkowicz, R. Saigal, and L. Vandenberghe, *Handbook of Semidefinite Programming*, Springer,
  2000, `doi:10.1007/978-1-4615-4381-7`.
- M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer, 1997,
  `doi:10.1007/978-3-642-04295-9`.
-/

public section

namespace PaperLib.Optimization.BooleanQuadric

open scoped Matrix

/-! ### 1. Shor SDP lift, Schur complement, and eigen-cut separation -/

/-- The Shor lifted $(n + 1) \times (n + 1)$ block matrix
$\begin{bmatrix} 1 & x^\top \\ x & X \end{bmatrix}$ associated with `(x, X) : QPBPoint n`. -/
@[expose] def sdpLiftMatrix {n : ℕ} (p : QPBPoint n) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun _ j ↦ p.1 j)
    (Matrix.of fun i _ ↦ p.1 i) p.2

/-- Definitional formula for `sdpLiftMatrix`. -/
theorem sdpLiftMatrix_def {n : ℕ} (p : QPBPoint n) :
    sdpLiftMatrix p =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun _ j ↦ p.1 j)
        (Matrix.of fun i _ ↦ p.1 i) p.2 := rfl

@[simp]
theorem sdpLiftMatrix_inl_inl {n : ℕ} (p : QPBPoint n) (u v : Unit) :
    sdpLiftMatrix p (Sum.inl u) (Sum.inl v) = 1 := rfl

@[simp]
theorem sdpLiftMatrix_inl_inr {n : ℕ} (p : QPBPoint n) (u : Unit) (j : Fin n) :
    sdpLiftMatrix p (Sum.inl u) (Sum.inr j) = p.1 j := rfl

@[simp]
theorem sdpLiftMatrix_inr_inl {n : ℕ} (p : QPBPoint n) (i : Fin n) (v : Unit) :
    sdpLiftMatrix p (Sum.inr i) (Sum.inl v) = p.1 i := rfl

@[simp]
theorem sdpLiftMatrix_inr_inr {n : ℕ} (p : QPBPoint n) (i j : Fin n) :
    sdpLiftMatrix p (Sum.inr i) (Sum.inr j) = p.2 i j := rfl

@[simp]
theorem isSymm_sdpLiftMatrix_iff {n : ℕ} (p : QPBPoint n) :
    (sdpLiftMatrix p).IsSymm ↔ p.2.IsSymm := by
  constructor
  · intro h
    ext i j
    exact h.apply (Sum.inr i) (Sum.inr j)
  · intro h
    ext a b
    rcases a with _ | i <;> rcases b with _ | j
    · simp
    · simp
    · simp
    · simpa using h.apply i j

/-- `sdpLiftMatrix p` is Hermitian if and only if `p.2` is symmetric. -/
theorem isHermitian_sdpLiftMatrix_iff {n : ℕ} (p : QPBPoint n) :
    (sdpLiftMatrix p).IsHermitian ↔ p.2.IsSymm :=
  Matrix.isHermitian_iff_isSymm.trans (isSymm_sdpLiftMatrix_iff p)

private lemma sdpLiftMatrix_convex_comb {n : ℕ} (p₁ p₂ : QPBPoint n) {a b : ℝ}
    (hab : a + b = 1) :
    sdpLiftMatrix (a • p₁ + b • p₂) = a • sdpLiftMatrix p₁ + b • sdpLiftMatrix p₂ := by
  ext x y
  rcases x with u | i <;> rcases y with v | j <;> simp [hab]

/-- Feasibility of `p : QPBPoint n` in the Shor semidefinite relaxation, meaning that the
$(n + 1) \times (n + 1)$ lifted matrix `sdpLiftMatrix p` is positive semidefinite. -/
def IsSDPFeasible {n : ℕ} (p : QPBPoint n) : Prop :=
  (sdpLiftMatrix p).PosSemidef

/-- Definitional unfolding of `IsSDPFeasible`. -/
theorem isSDPFeasible_def {n : ℕ} (p : QPBPoint n) :
    IsSDPFeasible p = (sdpLiftMatrix p).PosSemidef := by rfl

/-- Characterization of `IsSDPFeasible` as positive semidefiniteness of `sdpLiftMatrix p`. -/
theorem isSDPFeasible_iff {n : ℕ} (p : QPBPoint n) :
    IsSDPFeasible p ↔ (sdpLiftMatrix p).PosSemidef := by rfl

/-- Extracting `Matrix.PosSemidef` from `IsSDPFeasible`. -/
theorem IsSDPFeasible.posSemidef {n : ℕ} {p : QPBPoint n} (hp : IsSDPFeasible p) :
    (sdpLiftMatrix p).PosSemidef := hp

/-- Every Shor-SDP-feasible point `(x, X)` has a symmetric matrix component `X`. -/
theorem IsSDPFeasible.isSymm {n : ℕ} {p : QPBPoint n} (hp : IsSDPFeasible p) : p.2.IsSymm :=
  (isHermitian_sdpLiftMatrix_iff p).mp hp.isHermitian

private lemma sum_prod_symm_eq {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f j i = f i j) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ q : PairIdx n, 2 * f q.fst q.snd) + ∑ i : Fin n, f i i := by
  rw [← Fintype.sum_prod_type (f := fun x : Fin n × Fin n ↦ f x.1 x.2)]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
    (fun x ↦ x.1 = x.2) (fun x ↦ f x.1 x.2)).symm
  have hdiag :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 = x.2), f x.1 x.2 =
        ∑ i : Fin n, f i i :=
    (Finset.sum_bij (fun (i : Fin n) _ ↦ (i, i)) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
      (fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        exact ⟨x.1, Finset.mem_univ _, Prod.ext rfl hx.2⟩)
      (fun _ _ ↦ rfl)).symm
  have hoff := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 ≠ x.2))
    (fun x ↦ x.1 < x.2) (fun x ↦ f x.1 x.2)).symm
  have hlt :
      ∑ x ∈ (Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 ≠ x.2)).filter
          (fun x ↦ x.1 < x.2), f x.1 x.2 = ∑ q : PairIdx n, f q.fst q.snd :=
    Finset.sum_bij
      (fun x hx ↦ ⟨x.1, x.2, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg (fun q ↦ (q.fst, q.snd)) h)
      (fun q _ ↦ ⟨(q.fst, q.snd), by simp [q.lt, ne_of_lt q.lt], PairIdx.ext rfl rfl⟩)
      (fun _ _ ↦ rfl)
  have hgt :
      ∑ x ∈ (Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 ≠ x.2)).filter
          (fun x ↦ ¬ x.1 < x.2), f x.1 x.2 = ∑ q : PairIdx n, f q.fst q.snd :=
    Finset.sum_bij
      (fun x hx ↦ ⟨x.2, x.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        exact lt_of_le_of_ne hx.2 hx.1.symm⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦
        have hp := congrArg (fun q ↦ (q.fst, q.snd)) h
        Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
      (fun q _ ↦ ⟨(q.snd, q.fst), by simp [ne_of_gt q.lt, le_of_lt q.lt], PairIdx.ext rfl rfl⟩)
      (fun x _ ↦ (hf x.1 x.2).symm)
  have hmul2 : (∑ q : PairIdx n, f q.fst q.snd) + (∑ q : PairIdx n, f q.fst q.snd) =
      ∑ q : PairIdx n, 2 * f q.fst q.snd := by rw [← two_mul, Finset.mul_sum]
  rw [hsplit, hdiag, hoff, hlt, hgt, hmul2, add_comm]

private lemma dotProduct_mulVec_sdpLiftMatrix_eq_schur {n : ℕ} (p : QPBPoint n) (v₀ : ℝ)
    (v : Fin n → ℝ) :
    (Sum.elim (fun _ ↦ v₀) v) ⬝ᵥ (sdpLiftMatrix p) *ᵥ (Sum.elim (fun _ ↦ v₀) v) =
      (v₀ + v ⬝ᵥ p.1) ^ 2 + v ⬝ᵥ (p.2 - Matrix.vecMulVec p.1 p.1) *ᵥ v := by
  rcases p with ⟨x, X⟩
  have hsq :
      (∑ i : Fin n, v i * x i) ^ 2 = ∑ i : Fin n, v i * ∑ j : Fin n, x i * x j * v j := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcross :
      ∑ i : Fin n, v i * (x i * v₀) = v₀ * ∑ i : Fin n, x i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcross2 : ∑ i : Fin n, v i * x i = ∑ i : Fin n, x i * v i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsub :
      ∑ i : Fin n, v i * ∑ j : Fin n, (X i j * v j - x i * x j * v j) =
        (∑ i : Fin n, v i * ∑ j : Fin n, X i j * v j) -
          ∑ i : Fin n, v i * ∑ j : Fin n, x i * x j * v j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, sdpLiftMatrix_inl_inl, sdpLiftMatrix_inl_inr,
    sdpLiftMatrix_inr_inl, sdpLiftMatrix_inr_inr, Matrix.sub_apply, Matrix.vecMulVec_apply,
    one_mul, mul_add, sub_mul, Finset.sum_add_distrib]
  rw [add_sq, hsq, hcross, hcross2, hsub]
  ring

private lemma dotProduct_mulVec_sdpLiftMatrix_eq_eigencut {n : ℕ} {p : QPBPoint n}
    (hsym : p.2.IsSymm) (v₀ : ℝ) (v : Fin n → ℝ) :
    (Sum.elim (fun _ ↦ v₀) v) ⬝ᵥ (sdpLiftMatrix p) *ᵥ (Sum.elim (fun _ ↦ v₀) v) =
      (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
        (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) + v₀ ^ 2 := by
  rcases p with ⟨x, X⟩
  have hX : ∀ i j, X j i = X i j := fun i j ↦ hsym.apply i j
  have hquad :
      ∑ i : Fin n, v i * (∑ j : Fin n, X i j * v j) =
        (∑ q : PairIdx n, 2 * v q.fst * v q.snd * X q.fst q.snd) +
          ∑ i : Fin n, v i ^ 2 * X i i := by
    have hsplit := sum_prod_symm_eq (fun i j ↦ v i * v j * X i j) fun i j ↦ by
      rw [hX i j]
      ring
    calc
      ∑ i : Fin n, v i * (∑ j : Fin n, X i j * v j)
          = ∑ i : Fin n, ∑ j : Fin n, v i * v j * X i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ q : PairIdx n, 2 * (v q.fst * v q.snd * X q.fst q.snd)) +
            ∑ i : Fin n, v i * v i * X i i := hsplit
      _ = (∑ q : PairIdx n, 2 * v q.fst * v q.snd * X q.fst q.snd) +
            ∑ i : Fin n, v i ^ 2 * X i i := by
        congr 1
        · exact Finset.sum_congr rfl fun q _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin :
      v₀ * (∑ j : Fin n, x j * v j) + ∑ i : Fin n, v i * (x i * v₀) =
        ∑ i : Fin n, 2 * v i * v₀ * x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, sdpLiftMatrix_inl_inl, sdpLiftMatrix_inl_inr,
    sdpLiftMatrix_inr_inl, sdpLiftMatrix_inr_inr, one_mul, mul_add, Finset.sum_add_distrib]
  rw [hquad]
  linarith

private lemma sumElim_decomp {n : ℕ} (z : Unit ⊕ Fin n → ℝ) :
    z = Sum.elim (fun _ ↦ z (Sum.inl ())) (fun i ↦ z (Sum.inr i)) := by
  ext x
  rcases x with ⟨⟩ | i <;> rfl

/-- Schur complement equivalence for the Shor SDP relaxation: `sdpLiftMatrix p` is positive
semidefinite if and only if `p.2 - Matrix.vecMulVec p.1 p.1` is positive semidefinite. -/
theorem isSDPFeasible_iff_schur {n : ℕ} (p : QPBPoint n) :
    IsSDPFeasible p ↔ (p.2 - Matrix.vecMulVec p.1 p.1).PosSemidef := by
  have hsym_vec : (Matrix.vecMulVec p.1 p.1).IsSymm := Matrix.transpose_vecMulVec p.1 p.1
  have hherm_iff :
      (sdpLiftMatrix p).IsHermitian ↔ (p.2 - Matrix.vecMulVec p.1 p.1).IsHermitian := by
    rw [isHermitian_sdpLiftMatrix_iff, Matrix.isHermitian_iff_isSymm]
    constructor
    · intro h
      exact h.sub hsym_vec
    · intro h
      simpa using h.add hsym_vec
  rw [isSDPFeasible_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec, hherm_iff]
  constructor
  · rintro ⟨hh, hpos⟩
    refine ⟨hh, fun v ↦ ?_⟩
    have hv := hpos (Sum.elim (fun _ ↦ -(v ⬝ᵥ p.1)) v)
    simpa [dotProduct_mulVec_sdpLiftMatrix_eq_schur] using hv
  · rintro ⟨hh, hpos⟩
    refine ⟨hh, fun z ↦ ?_⟩
    rw [sumElim_decomp z, star_trivial, dotProduct_mulVec_sdpLiftMatrix_eq_schur]
    exact add_nonneg (sq_nonneg _) (by simpa using hpos (fun i ↦ z (Sum.inr i)))

/-- Every rank-1 box lift `qpbLift x` is Shor-SDP feasible. -/
theorem isSDPFeasible_qpbLift {n : ℕ} (x : Fin n → ℝ) : IsSDPFeasible (qpbLift x) := by
  rw [isSDPFeasible_iff_schur]
  have hzero : (qpbLift x).2 - Matrix.vecMulVec (qpbLift x).1 (qpbLift x).1 = 0 := by
    ext i j
    simp [qpbLift_fst, qpbLift_snd, Matrix.vecMulVec_apply]
  rw [hzero]
  exact Matrix.PosSemidef.zero

/-- The Shor-SDP feasible set `{p : QPBPoint n | IsSDPFeasible p}` is convex. -/
theorem convex_isSDPFeasible (n : ℕ) : Convex ℝ {p : QPBPoint n | IsSDPFeasible p} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isSDPFeasible_iff, sdpLiftMatrix_convex_comb p₁ p₂ hab]
  exact (hp₁.posSemidef.smul ha).add (hp₂.posSemidef.smul hb)

/-- Every point `p ∈ qpbPolytope n` is Shor-SDP feasible. -/
theorem isSDPFeasible_of_mem_qpbPolytope {n : ℕ} {p : QPBPoint n} (hp : p ∈ qpbPolytope n) :
    IsSDPFeasible p := by
  rw [qpbPolytope_def] at hp
  refine convexHull_min (fun q hq ↦ ?_) (convex_isSDPFeasible n) hp
  rcases mem_qpbGen_iff.mp hq with ⟨x, _, rfl⟩
  exact isSDPFeasible_qpbLift x

/-- Every Shor-SDP-feasible point satisfies the quadratic eigen-cut inequality for all vectors
`(v₀, v)`. -/
theorem IsSDPFeasible.quadForm_nonneg {n : ℕ} {p : QPBPoint n} (hp : IsSDPFeasible p)
    (v₀ : ℝ) (v : Fin n → ℝ) :
    0 ≤ (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
      (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) + v₀ ^ 2 := by
  have h := hp.posSemidef.dotProduct_mulVec_nonneg (Sum.elim (fun _ ↦ v₀) v)
  rwa [star_trivial, dotProduct_mulVec_sdpLiftMatrix_eq_eigencut hp.isSymm] at h

/-- Every Shor-SDP-feasible point `(x, X)` satisfies `x_i ^ 2 ≤ X_{ii}` for all `i`. -/
theorem IsSDPFeasible.diag_ge_sq {n : ℕ} {p : QPBPoint n} (hp : IsSDPFeasible p) (i : Fin n) :
    p.1 i ^ 2 ≤ p.2 i i := by
  have h := (isSDPFeasible_iff_schur p |>.mp hp).diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at h
  nlinarith

/-- Every Shor-SDP-feasible point `(x, X)` satisfies `2 * x_i - X_{ii} ≤ 1` for all `i`. -/
theorem IsSDPFeasible.two_mul_fst_sub_diag_le_one {n : ℕ} {p : QPBPoint n} (hp : IsSDPFeasible p)
    (i : Fin n) : 2 * p.1 i - p.2 i i ≤ 1 := by
  nlinarith [hp.diag_ge_sq i, sq_nonneg (p.1 i - 1)]

/-- A point `(x, X)` with symmetric matrix `X` fails to be Shor-SDP feasible if and only if
there exists `(v₀, v)` producing a strictly negative quadratic eigen-cut. -/
theorem not_isSDPFeasible_iff_exists_eigencut {n : ℕ} {p : QPBPoint n} (hsym : p.2.IsSymm) :
    ¬ IsSDPFeasible p ↔
      ∃ (v₀ : ℝ) (v : Fin n → ℝ),
        (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
          (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) +
          v₀ ^ 2 < 0 := by
  constructor
  · intro hnot
    rw [isSDPFeasible_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hnot
    push Not at hnot
    obtain ⟨z, hz⟩ := hnot (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym)
    refine ⟨z (Sum.inl ()), fun i ↦ z (Sum.inr i), ?_⟩
    have hz' : z ⬝ᵥ (sdpLiftMatrix p) *ᵥ z < 0 := by simpa [star_trivial] using hz
    rwa [sumElim_decomp z, dotProduct_mulVec_sdpLiftMatrix_eq_eigencut hsym] at hz'
  · rintro ⟨v₀, v, hv⟩ hp
    linarith [hp.quadForm_nonneg v₀ v]

/-- For symmetric `p.2`, Shor-SDP feasibility holds if and only if every eigenvalue of
`sdpLiftMatrix p` is nonnegative. -/
theorem isSDPFeasible_iff_eigenvalues_nonneg {n : ℕ} {p : QPBPoint n} (hsym : p.2.IsSymm) :
    IsSDPFeasible p ↔ ∀ k, 0 ≤ (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues k :=
  (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).posSemidef_iff_eigenvalues_nonneg

/-- For symmetric `p.2`, Shor-SDP feasibility holds if and only if the minimum eigenvalue of
`sdpLiftMatrix p` is nonnegative. -/
theorem isSDPFeasible_iff_minEigenvalue_nonneg {n : ℕ} {p : QPBPoint n} (hsym : p.2.IsSymm) :
    IsSDPFeasible p ↔
      0 ≤ Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues := by
  rw [isSDPFeasible_iff_eigenvalues_nonneg hsym, Finset.le_inf'_iff]
  exact ⟨fun h k _ ↦ h k, fun h k ↦ h k (Finset.mem_univ k)⟩

/-- Unit-vector eigen-cut separation characterization: for symmetric `p.2`, `¬ IsSDPFeasible p`
if and only if some unit vector `(v₀, v)` attains a strictly negative quadratic eigen-cut. -/
theorem not_isSDPFeasible_iff_exists_unit_eigencut {n : ℕ} {p : QPBPoint n} (hsym : p.2.IsSymm) :
    ¬ IsSDPFeasible p ↔
      ∃ (v₀ : ℝ) (v : Fin n → ℝ),
        v₀ ^ 2 + (∑ i : Fin n, v i ^ 2) = 1 ∧
        (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
          (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) +
          v₀ ^ 2 < 0 := by
  constructor
  · intro hnot
    obtain ⟨v₀, v, hneg⟩ := (not_isSDPFeasible_iff_exists_eigencut hsym).mp hnot
    let r2 : ℝ := v₀ ^ 2 + ∑ i : Fin n, v i ^ 2
    have hr2_pos : 0 < r2 := by
      by_contra hr2_le
      have hr2_zero : r2 = 0 := le_antisymm (not_lt.mp hr2_le)
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, v i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hv0 : v₀ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [hr2_zero]) (sq_nonneg v₀))
      have hsum_zero : ∑ j : Fin n, v j ^ 2 = 0 := by linarith [hr2_zero, sq_nonneg v₀]
      have hv_zero : ∀ i, v i = 0 := fun i ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp
          hsum_zero i (Finset.mem_univ i))
      simp [hv0, hv_zero] at hneg
    let r : ℝ := Real.sqrt r2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
    refine ⟨v₀ / r, fun i ↦ v i / r, ?_, ?_⟩
    · rw [show (v₀ / r) ^ 2 + ∑ i : Fin n, (v i / r) ^ 2 = r2 / r ^ 2 by
        simp only [div_pow, ← Finset.sum_div]; ring, hr_sq, div_self hr2_pos.ne']
    · have hscale :
          (∑ q : PairIdx n, 2 * (v q.fst / r) * (v q.snd / r) * p.2 q.fst q.snd) +
            (∑ i : Fin n, (v i / r) ^ 2 * p.2 i i) +
            (∑ i : Fin n, 2 * (v i / r) * (v₀ / r) * p.1 i) + (v₀ / r) ^ 2 =
          ((∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
            (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) +
            v₀ ^ 2) / r ^ 2 := by
        rw [show (v₀ / r) ^ 2 = v₀ ^ 2 / r ^ 2 by ring,
          show ∑ q : PairIdx n, 2 * (v q.fst / r) * (v q.snd / r) * p.2 q.fst q.snd =
            (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) / r ^ 2 by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ ↦ by ring,
          show ∑ i : Fin n, (v i / r) ^ 2 * p.2 i i =
            (∑ i : Fin n, v i ^ 2 * p.2 i i) / r ^ 2 by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
          show ∑ i : Fin n, 2 * (v i / r) * (v₀ / r) * p.1 i =
            (∑ i : Fin n, 2 * v i * v₀ * p.1 i) / r ^ 2 by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        ring
      rw [hscale]
      exact div_neg_of_neg_of_pos hneg (sq_pos_of_pos hr_pos)
  · rintro ⟨v₀, v, _, hneg⟩
    exact (not_isSDPFeasible_iff_exists_eigencut hsym).mpr ⟨v₀, v, hneg⟩

/-- Minimum eigenvalue spectral Rayleigh bound: for symmetric `p.2`, the minimum eigenvalue
`lam := Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues` bounds every unit-vector eigen-cut
from below. -/
theorem minEigenvalue_le_eigencut {n : ℕ} {p : QPBPoint n} (hsym : p.2.IsSymm)
    (w₀ : ℝ) (w : Fin n → ℝ) (hw : w₀ ^ 2 + (∑ i : Fin n, w i ^ 2) = 1) :
    Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues ≤
      (∑ q : PairIdx n, 2 * w q.fst * w q.snd * p.2 q.fst q.snd) +
        (∑ i : Fin n, w i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * w i * w₀ * p.1 i) + w₀ ^ 2 := by
  let hM : (sdpLiftMatrix p).IsHermitian := (isHermitian_sdpLiftMatrix_iff p).mpr hsym
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues
  let z : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ w₀) w
  let U : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := hM.eigenvectorUnitary
  let y : Unit ⊕ Fin n → ℝ := (star U) *ᵥ z
  have hspec : sdpLiftMatrix p = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hM.spectral_theorem
  have hstarU : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hzy : z ᵥ* U = y := by rw [← Matrix.mulVec_transpose, ← hstarU]
  have hy_norm : y ⬝ᵥ y = z ⬝ᵥ z := by
    calc
      y ⬝ᵥ y = (z ᵥ* U) ⬝ᵥ (star U *ᵥ z) := by rw [hzy]
      _ = z ⬝ᵥ (U * star U) *ᵥ z := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
      _ = z ⬝ᵥ z := by
        rw [show U * star U = 1 from Unitary.coe_mul_star_self hM.eigenvectorUnitary,
          Matrix.one_mulVec]
  have hz_one : z ⬝ᵥ z = 1 := by
    simpa [z, dotProduct, Fintype.sum_sum_type, sq] using hw
  have hquad_diag :
      z ⬝ᵥ (sdpLiftMatrix p) *ᵥ z = ∑ j : Unit ⊕ Fin n, hM.eigenvalues j * y j ^ 2 := by
    calc
      z ⬝ᵥ (sdpLiftMatrix p) *ᵥ z
        = z ⬝ᵥ (U * (Matrix.diagonal hM.eigenvalues * star U)) *ᵥ z := by
          conv_lhs => rw [hspec, Matrix.mul_assoc]
      _ = (z ᵥ* U) ⬝ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ (star U *ᵥ z)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
      _ = y ⬝ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ y) := by rw [hzy]
      _ = ∑ j : Unit ⊕ Fin n, hM.eigenvalues j * y j ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← dotProduct_mulVec_sdpLiftMatrix_eq_eigencut hsym w₀ w]
  change lamMin ≤ z ⬝ᵥ (sdpLiftMatrix p) *ᵥ z
  rw [hquad_diag]
  calc
    lamMin = lamMin * (z ⬝ᵥ z) := by rw [hz_one, mul_one]
    _ = ∑ j : Unit ⊕ Fin n, lamMin * y j ^ 2 := by
        rw [← hy_norm]
        dsimp only [dotProduct]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Unit ⊕ Fin n, hM.eigenvalues j * y j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)

/-- Universal minimum-eigenvalue unit-eigenvector eigen-cut separation: when `p.2` is symmetric
and `¬ IsSDPFeasible p`, the minimum eigenvalue `lam` of `sdpLiftMatrix p` is strictly negative, and
every unit eigenvector `(v₀, v)` of `sdpLiftMatrix p` for `lam` attains `lam` as its eigen-cut
value (minimizing the eigen-cut over all unit vectors `(w₀, w)`) while yielding an inequality valid
on all of `qpbPolytope n`. -/
theorem eigencut_eq_minEigenvalue_of_eigenvector {n : ℕ} {p : QPBPoint n}
    (hsym : p.2.IsSymm) (hnot : ¬ IsSDPFeasible p) (v₀ : ℝ) (v : Fin n → ℝ)
    (hv_norm : v₀ ^ 2 + (∑ i : Fin n, v i ^ 2) = 1)
    (hv_eig : (sdpLiftMatrix p) *ᵥ Sum.elim (fun _ ↦ v₀) v =
      (Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues) •
        Sum.elim (fun _ ↦ v₀) v) :
    Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues < 0 ∧
      ((∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
          (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) + v₀ ^ 2 =
        Finset.univ.inf' Finset.univ_nonempty
          (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues) ∧
      (∀ (w₀ : ℝ) (w : Fin n → ℝ), w₀ ^ 2 + (∑ i : Fin n, w i ^ 2) = 1 →
        Finset.univ.inf' Finset.univ_nonempty
            (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues ≤
          (∑ q : PairIdx n, 2 * w q.fst * w q.snd * p.2 q.fst q.snd) +
            (∑ i : Fin n, w i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * w i * w₀ * p.1 i) + w₀ ^ 2) ∧
      (∀ p' ∈ qpbPolytope n,
        0 ≤ (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p'.2 q.fst q.snd) +
          (∑ i : Fin n, v i ^ 2 * p'.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p'.1 i) +
          v₀ ^ 2) := by
  have hlam_neg :
      Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues < 0 := by
    by_contra hge
    exact hnot ((isSDPFeasible_iff_minEigenvalue_nonneg hsym).mpr (not_lt.mp hge))
  have hquad_eq :
      (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
        (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) + v₀ ^ 2 =
      Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues := by
    rw [← dotProduct_mulVec_sdpLiftMatrix_eq_eigencut hsym v₀ v, hv_eig,
      dotProduct_smul, smul_eq_mul]
    have hdot_one : Sum.elim (fun _ : Unit ↦ v₀) v ⬝ᵥ Sum.elim (fun _ : Unit ↦ v₀) v = 1 := by
      simpa [dotProduct, Fintype.sum_sum_type, sq] using hv_norm
    rw [hdot_one, mul_one]
  exact ⟨hlam_neg, hquad_eq, fun w₀ w hw ↦ minEigenvalue_le_eigencut hsym w₀ w hw,
    fun p' hp' ↦ (isSDPFeasible_of_mem_qpbPolytope hp').quadForm_nonneg v₀ v⟩

/-- Spectral eigenvector separation characterization: when `p.2` is symmetric and
`¬ IsSDPFeasible p`, the minimum eigenvalue `lam` of `sdpLiftMatrix p` is strictly negative and
there exists a unit eigenvector `(v₀, v)` maximizing the eigen-cut violation over all unit
vectors, while yielding an inequality valid on all of `qpbPolytope n`. -/
theorem exists_eigenvector_neg_eigencut_of_not_isSDPFeasible {n : ℕ} {p : QPBPoint n}
    (hsym : p.2.IsSymm) (hnot : ¬ IsSDPFeasible p) :
    ∃ (lam v₀ : ℝ) (v : Fin n → ℝ),
      lam < 0 ∧
      lam = Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_sdpLiftMatrix_iff p |>.mpr hsym).eigenvalues ∧
      v₀ ^ 2 + (∑ i : Fin n, v i ^ 2) = 1 ∧
      (sdpLiftMatrix p) *ᵥ Sum.elim (fun _ ↦ v₀) v = lam • Sum.elim (fun _ ↦ v₀) v ∧
      (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
        (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) + v₀ ^ 2 = lam ∧
      (∀ (w₀ : ℝ) (w : Fin n → ℝ), w₀ ^ 2 + (∑ i : Fin n, w i ^ 2) = 1 →
        lam ≤ (∑ q : PairIdx n, 2 * w q.fst * w q.snd * p.2 q.fst q.snd) +
          (∑ i : Fin n, w i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * w i * w₀ * p.1 i) + w₀ ^ 2) ∧
      (∀ p' ∈ qpbPolytope n,
        0 ≤ (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p'.2 q.fst q.snd) +
          (∑ i : Fin n, v i ^ 2 * p'.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p'.1 i) +
          v₀ ^ 2) := by
  let hM : (sdpLiftMatrix p).IsHermitian := (isHermitian_sdpLiftMatrix_iff p).mpr hsym
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.eigenvalues
  let u : EuclideanSpace ℝ (Unit ⊕ Fin n) := hM.eigenvectorBasis k
  let v₀ : ℝ := u (Sum.inl ())
  let v : Fin n → ℝ := fun i ↦ u (Sum.inr i)
  have hu_elim : Sum.elim (fun _ ↦ v₀) v = ⇑u := by ext x; rcases x with ⟨⟩ | i <;> rfl
  have hu_norm : v₀ ^ 2 + ∑ i : Fin n, v i ^ 2 = 1 := by
    have hnorm_sq : ‖u‖ ^ 2 = ∑ x : Unit ⊕ Fin n, (u x) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hM.eigenvectorBasis.orthonormal.1 k, one_pow, Fintype.sum_sum_type,
      Fintype.sum_unique] at hnorm_sq
    exact hnorm_sq.symm
  have heig : (sdpLiftMatrix p) *ᵥ Sum.elim (fun _ ↦ v₀) v = lamMin • Sum.elim (fun _ ↦ v₀) v := by
    rw [hu_elim, show lamMin = hM.eigenvalues k from hk]
    exact hM.mulVec_eigenvectorBasis k
  obtain ⟨hlam_neg, hquad_eq, hrayleigh, hqpb⟩ :=
    eigencut_eq_minEigenvalue_of_eigenvector hsym hnot v₀ v hu_norm heig
  exact ⟨lamMin, v₀, v, hlam_neg, rfl, hu_norm, heig, hquad_eq, hrayleigh, hqpb⟩

/-! ### 2. McCormick inequalities (`IsMcCormickFeasible` and `IsDiagMcCormickFeasible`) -/

/-- Off-diagonal McCormick envelope feasibility for `(x, X) : QPBPoint n`:
for all `i ≠ j`, `X_{ij} ≤ x_i`, `X_{ij} ≤ x_j`, `0 ≤ X_{ij}`, and `x_i + x_j - 1 ≤ X_{ij}`. -/
def IsMcCormickFeasible {n : ℕ} (p : QPBPoint n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    p.2 i j ≤ p.1 i ∧ p.2 i j ≤ p.1 j ∧ 0 ≤ p.2 i j ∧ p.1 i + p.1 j - 1 ≤ p.2 i j

/-- Definitional formula for `IsMcCormickFeasible`. -/
theorem isMcCormickFeasible_def {n : ℕ} (p : QPBPoint n) :
    IsMcCormickFeasible p =
      ∀ i j : Fin n, i ≠ j →
        p.2 i j ≤ p.1 i ∧ p.2 i j ≤ p.1 j ∧ 0 ≤ p.2 i j ∧ p.1 i + p.1 j - 1 ≤ p.2 i j := by rfl

/-- Characterization of `IsMcCormickFeasible`. -/
theorem isMcCormickFeasible_iff {n : ℕ} (p : QPBPoint n) :
    IsMcCormickFeasible p ↔
      ∀ i j : Fin n, i ≠ j →
        p.2 i j ≤ p.1 i ∧ p.2 i j ≤ p.1 j ∧ 0 ≤ p.2 i j ∧ p.1 i + p.1 j - 1 ≤ p.2 i j := by
  rfl

/-- Diagonal McCormick / box-secant feasibility for `(x, X) : QPBPoint n`:
for every `i`, `0 ≤ x_i ≤ 1` and `0 ≤ X_{ii} ≤ x_i`. -/
def IsDiagMcCormickFeasible {n : ℕ} (p : QPBPoint n) : Prop :=
  ∀ i : Fin n, 0 ≤ p.1 i ∧ p.1 i ≤ 1 ∧ p.2 i i ≤ p.1 i ∧ 0 ≤ p.2 i i

/-- Definitional formula for `IsDiagMcCormickFeasible`. -/
theorem isDiagMcCormickFeasible_def {n : ℕ} (p : QPBPoint n) :
    IsDiagMcCormickFeasible p =
      ∀ i : Fin n, 0 ≤ p.1 i ∧ p.1 i ≤ 1 ∧ p.2 i i ≤ p.1 i ∧ 0 ≤ p.2 i i := by rfl

/-- Characterization of `IsDiagMcCormickFeasible`. -/
theorem isDiagMcCormickFeasible_iff {n : ℕ} (p : QPBPoint n) :
    IsDiagMcCormickFeasible p ↔
      ∀ i : Fin n, 0 ≤ p.1 i ∧ p.1 i ≤ 1 ∧ p.2 i i ≤ p.1 i ∧ 0 ≤ p.2 i i := by rfl

private lemma sum_pairIdx_pi_single_mul {n : ℕ} (q : PairIdx n) (c : ℝ) (f : PairIdx n → ℝ) :
    ∑ r : PairIdx n, (Pi.single q c : PairIdx n → ℝ) r * f r = c * f q := by
  classical
  simp [Pi.single_apply]

private lemma sum_fin_pi_single_mul {n : ℕ} (i : Fin n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ r : Fin n, (Pi.single i c : Fin n → ℝ) r * f r = c * f i := by
  classical
  simp [Pi.single_apply]

/-- McCormick nonnegativity inequality $y_{ij} \ge 0$ for `q = (i, j) : PairIdx n`. -/
@[expose] def mcCormickNonneg {n : ℕ} (q : PairIdx n) : BQPIneq n where
  lin := 0
  quad := Pi.single q 1
  const := 0

@[simp]
theorem mcCormickNonneg_lin {n : ℕ} (q : PairIdx n) : (mcCormickNonneg q).lin = 0 := rfl

@[simp]
theorem mcCormickNonneg_quad {n : ℕ} (q : PairIdx n) :
    (mcCormickNonneg q).quad = Pi.single q 1 := rfl

@[simp]
theorem mcCormickNonneg_const {n : ℕ} (q : PairIdx n) : (mcCormickNonneg q).const = 0 := rfl

/-- McCormick upper bound $x_i - y_{ij} \ge 0$ for `q = (i, j) : PairIdx n`. -/
@[expose] def mcCormickLeLeft {n : ℕ} (q : PairIdx n) : BQPIneq n where
  lin := Pi.single q.fst 1
  quad := Pi.single q (-1)
  const := 0

@[simp]
theorem mcCormickLeLeft_lin {n : ℕ} (q : PairIdx n) :
    (mcCormickLeLeft q).lin = Pi.single q.fst 1 := rfl

@[simp]
theorem mcCormickLeLeft_quad {n : ℕ} (q : PairIdx n) :
    (mcCormickLeLeft q).quad = Pi.single q (-1) := rfl

@[simp]
theorem mcCormickLeLeft_const {n : ℕ} (q : PairIdx n) : (mcCormickLeLeft q).const = 0 := rfl

/-- McCormick upper bound $x_j - y_{ij} \ge 0$ for `q = (i, j) : PairIdx n`. -/
@[expose] def mcCormickLeRight {n : ℕ} (q : PairIdx n) : BQPIneq n where
  lin := Pi.single q.snd 1
  quad := Pi.single q (-1)
  const := 0

@[simp]
theorem mcCormickLeRight_lin {n : ℕ} (q : PairIdx n) :
    (mcCormickLeRight q).lin = Pi.single q.snd 1 := rfl

@[simp]
theorem mcCormickLeRight_quad {n : ℕ} (q : PairIdx n) :
    (mcCormickLeRight q).quad = Pi.single q (-1) := rfl

@[simp]
theorem mcCormickLeRight_const {n : ℕ} (q : PairIdx n) : (mcCormickLeRight q).const = 0 := rfl

/-- McCormick lower-envelope inequality $y_{ij} - x_i - x_j + 1 \ge 0$
for `q = (i, j) : PairIdx n`. -/
@[expose] def mcCormickGeSumSubOne {n : ℕ} (q : PairIdx n) : BQPIneq n where
  lin := -(Pi.single q.fst 1 + Pi.single q.snd 1)
  quad := Pi.single q 1
  const := 1

@[simp]
theorem mcCormickGeSumSubOne_lin {n : ℕ} (q : PairIdx n) :
    (mcCormickGeSumSubOne q).lin = -(Pi.single q.fst 1 + Pi.single q.snd 1) := rfl

@[simp]
theorem mcCormickGeSumSubOne_quad {n : ℕ} (q : PairIdx n) :
    (mcCormickGeSumSubOne q).quad = Pi.single q 1 := rfl

@[simp]
theorem mcCormickGeSumSubOne_const {n : ℕ} (q : PairIdx n) :
    (mcCormickGeSumSubOne q).const = 1 := rfl

@[simp]
theorem mcCormickNonneg_evalBQP {n : ℕ} (q : PairIdx n) (p : BQPPoint n) :
    (mcCormickNonneg q).evalBQP p = p.2 q := by
  rw [BQPIneq.evalBQP_def]
  simp [sum_pairIdx_pi_single_mul]

@[simp]
theorem mcCormickNonneg_evalQPB {n : ℕ} (q : PairIdx n) (p : QPBPoint n) :
    (mcCormickNonneg q).evalQPB p = p.2 q.fst q.snd := by
  rw [← BQPIneq.evalBQP_qpbToBQP, mcCormickNonneg_evalBQP, qpbToBQP_apply_snd]

@[simp]
theorem mcCormickNonneg_evalVec {n : ℕ} (q : PairIdx n) (x : Fin n → ℝ) :
    (mcCormickNonneg q).evalVec x = x q.fst * x q.snd := by
  rw [← BQPIneq.evalQPB_qpbLift, mcCormickNonneg_evalQPB, qpbLift_snd]

@[simp]
theorem mcCormickLeLeft_evalBQP {n : ℕ} (q : PairIdx n) (p : BQPPoint n) :
    (mcCormickLeLeft q).evalBQP p = p.1 q.fst - p.2 q := by
  rw [BQPIneq.evalBQP_def]
  simp [sum_pairIdx_pi_single_mul, sum_fin_pi_single_mul]
  ring

@[simp]
theorem mcCormickLeLeft_evalQPB {n : ℕ} (q : PairIdx n) (p : QPBPoint n) :
    (mcCormickLeLeft q).evalQPB p = p.1 q.fst - p.2 q.fst q.snd := by
  rw [← BQPIneq.evalBQP_qpbToBQP, mcCormickLeLeft_evalBQP, qpbToBQP_apply_fst,
    qpbToBQP_apply_snd]

@[simp]
theorem mcCormickLeLeft_evalVec {n : ℕ} (q : PairIdx n) (x : Fin n → ℝ) :
    (mcCormickLeLeft q).evalVec x = x q.fst - x q.fst * x q.snd := by
  rw [← BQPIneq.evalQPB_qpbLift, mcCormickLeLeft_evalQPB, qpbLift_fst, qpbLift_snd]

@[simp]
theorem mcCormickLeRight_evalBQP {n : ℕ} (q : PairIdx n) (p : BQPPoint n) :
    (mcCormickLeRight q).evalBQP p = p.1 q.snd - p.2 q := by
  rw [BQPIneq.evalBQP_def]
  simp [sum_pairIdx_pi_single_mul, sum_fin_pi_single_mul]
  ring

@[simp]
theorem mcCormickLeRight_evalQPB {n : ℕ} (q : PairIdx n) (p : QPBPoint n) :
    (mcCormickLeRight q).evalQPB p = p.1 q.snd - p.2 q.fst q.snd := by
  rw [← BQPIneq.evalBQP_qpbToBQP, mcCormickLeRight_evalBQP, qpbToBQP_apply_fst,
    qpbToBQP_apply_snd]

@[simp]
theorem mcCormickLeRight_evalVec {n : ℕ} (q : PairIdx n) (x : Fin n → ℝ) :
    (mcCormickLeRight q).evalVec x = x q.snd - x q.fst * x q.snd := by
  rw [← BQPIneq.evalQPB_qpbLift, mcCormickLeRight_evalQPB, qpbLift_fst, qpbLift_snd]

@[simp]
theorem mcCormickGeSumSubOne_evalBQP {n : ℕ} (q : PairIdx n) (p : BQPPoint n) :
    (mcCormickGeSumSubOne q).evalBQP p = p.2 q - p.1 q.fst - p.1 q.snd + 1 := by
  rw [BQPIneq.evalBQP_def]
  simp only [mcCormickGeSumSubOne_lin, mcCormickGeSumSubOne_quad, mcCormickGeSumSubOne_const,
    Pi.neg_apply, Pi.add_apply, neg_add_rev, neg_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, sum_pairIdx_pi_single_mul, sum_fin_pi_single_mul, one_mul]
  ring

@[simp]
theorem mcCormickGeSumSubOne_evalQPB {n : ℕ} (q : PairIdx n) (p : QPBPoint n) :
    (mcCormickGeSumSubOne q).evalQPB p = p.2 q.fst q.snd - p.1 q.fst - p.1 q.snd + 1 := by
  rw [← BQPIneq.evalBQP_qpbToBQP, mcCormickGeSumSubOne_evalBQP, qpbToBQP_apply_fst,
    qpbToBQP_apply_snd]

@[simp]
theorem mcCormickGeSumSubOne_evalVec {n : ℕ} (q : PairIdx n) (x : Fin n → ℝ) :
    (mcCormickGeSumSubOne q).evalVec x = x q.fst * x q.snd - x q.fst - x q.snd + 1 := by
  rw [← BQPIneq.evalQPB_qpbLift, mcCormickGeSumSubOne_evalQPB, qpbLift_fst, qpbLift_snd]

/-- `mcCormickNonneg q` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_mcCormickNonneg {n : ℕ} (q : PairIdx n) : (mcCormickNonneg q).ValidQPB := by
  rw [validQPB_iff_forall_box]
  intro x hx
  rw [mcCormickNonneg_evalVec]
  exact mul_nonneg (hx q.fst).1 (hx q.snd).1

/-- `mcCormickLeLeft q` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_mcCormickLeLeft {n : ℕ} (q : PairIdx n) : (mcCormickLeLeft q).ValidQPB := by
  rw [validQPB_iff_forall_box]
  intro x hx
  rw [mcCormickLeLeft_evalVec]
  nlinarith [(hx q.fst).1, (hx q.snd).2]

/-- `mcCormickLeRight q` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_mcCormickLeRight {n : ℕ} (q : PairIdx n) : (mcCormickLeRight q).ValidQPB := by
  rw [validQPB_iff_forall_box]
  intro x hx
  rw [mcCormickLeRight_evalVec]
  nlinarith [(hx q.fst).2, (hx q.snd).1]

/-- `mcCormickGeSumSubOne q` is valid on $\mathrm{QPB}_n$. -/
theorem validQPB_mcCormickGeSumSubOne {n : ℕ} (q : PairIdx n) :
    (mcCormickGeSumSubOne q).ValidQPB := by
  rw [validQPB_iff_forall_box]
  intro x hx
  rw [mcCormickGeSumSubOne_evalVec]
  nlinarith [(hx q.fst).2, (hx q.snd).2]

/-- `mcCormickNonneg q` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_mcCormickNonneg {n : ℕ} (q : PairIdx n) : (mcCormickNonneg q).ValidBQP :=
  validBQP_of_validQPB _ (validQPB_mcCormickNonneg q)

/-- `mcCormickLeLeft q` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_mcCormickLeLeft {n : ℕ} (q : PairIdx n) : (mcCormickLeLeft q).ValidBQP :=
  validBQP_of_validQPB _ (validQPB_mcCormickLeLeft q)

/-- `mcCormickLeRight q` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_mcCormickLeRight {n : ℕ} (q : PairIdx n) : (mcCormickLeRight q).ValidBQP :=
  validBQP_of_validQPB _ (validQPB_mcCormickLeRight q)

/-- `mcCormickGeSumSubOne q` is valid on $\mathrm{BQP}_n$. -/
theorem validBQP_mcCormickGeSumSubOne {n : ℕ} (q : PairIdx n) :
    (mcCormickGeSumSubOne q).ValidBQP :=
  validBQP_of_validQPB _ (validQPB_mcCormickGeSumSubOne q)

/-- Every point in $\mathrm{QPB}_n$ satisfies all off-diagonal McCormick inequalities. -/
theorem isMcCormickFeasible_of_mem_qpbPolytope {n : ℕ} {p : QPBPoint n}
    (hp : p ∈ qpbPolytope n) : IsMcCormickFeasible p := by
  have hsym := isSymm_of_mem_qpbPolytope hp
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := (BQPIneq.validQPB_def _ ▸ validQPB_mcCormickLeLeft ⟨i, j, hlt⟩) p hp
    have h2 := (BQPIneq.validQPB_def _ ▸ validQPB_mcCormickLeRight ⟨i, j, hlt⟩) p hp
    have h3 := (BQPIneq.validQPB_def _ ▸ validQPB_mcCormickNonneg ⟨i, j, hlt⟩) p hp
    have h4 := (BQPIneq.validQPB_def _ ▸ validQPB_mcCormickGeSumSubOne ⟨i, j, hlt⟩) p hp
    simp only [mcCormickLeLeft_evalQPB, mcCormickLeRight_evalQPB, mcCormickNonneg_evalQPB,
      mcCormickGeSumSubOne_evalQPB] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, h3, by linarith⟩
  · have h1 := (BQPIneq.validQPB_def _ ▸ validQPB_mcCormickLeRight ⟨j, i, hgt⟩) p hp
    have h2 := (BQPIneq.validQPB_def _ ▸ validQPB_mcCormickLeLeft ⟨j, i, hgt⟩) p hp
    have h3 := (BQPIneq.validQPB_def _ ▸ validQPB_mcCormickNonneg ⟨j, i, hgt⟩) p hp
    have h4 := (BQPIneq.validQPB_def _ ▸ validQPB_mcCormickGeSumSubOne ⟨j, i, hgt⟩) p hp
    simp only [mcCormickLeLeft_evalQPB, mcCormickLeRight_evalQPB, mcCormickNonneg_evalQPB,
      mcCormickGeSumSubOne_evalQPB] at h1 h2 h3 h4
    have hij_eq : p.2 i j = p.2 j i := hsym.apply j i
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Every point in $\mathrm{QPB}_n$ satisfies the diagonal McCormick inequalities
`0 ≤ x_i ≤ 1` and `0 ≤ X_{ii} ≤ x_i`. -/
theorem isDiagMcCormickFeasible_of_mem_qpbPolytope {n : ℕ} {p : QPBPoint n}
    (hp : p ∈ qpbPolytope n) : IsDiagMcCormickFeasible p := by
  intro i
  have hfst := fst_mem_Icc_of_mem_qpbPolytope hp i
  have hsnd := snd_mem_Icc_of_mem_qpbPolytope hp i i
  exact ⟨hfst.1, hfst.2, diag_le_fst_of_mem_qpbPolytope hp i, hsnd.1⟩

/-- Every point `(x, X) ∈ QPB_n` satisfies the diagonal lower-envelope bound
`2 * x_i - X_{ii} ≤ 1`. -/
theorem two_mul_fst_sub_diag_le_one_of_mem_qpbPolytope {n : ℕ} {p : QPBPoint n}
    (hp : p ∈ qpbPolytope n) (i : Fin n) : 2 * p.1 i - p.2 i i ≤ 1 :=
  (isSDPFeasible_of_mem_qpbPolytope hp).two_mul_fst_sub_diag_le_one i

/-- Replacing `X_{ii}` by `x_i` under the diagonal secant hypothesis `X_{ii} ≤ x_i` relaxes the
Shor SDP eigen-cut to a linear inequality on `(x, y)` in `BQPPoint n`. -/
theorem IsSDPFeasible.eval_eigencut_diag_le {n : ℕ} {p : QPBPoint n} (hsdp : IsSDPFeasible p)
    (hdiag : ∀ i, p.2 i i ≤ p.1 i) (v₀ : ℝ) (v : Fin n → ℝ) :
    0 ≤ (∑ q : PairIdx n, 2 * v q.fst * v q.snd * p.2 q.fst q.snd) +
      (∑ i : Fin n, (v i ^ 2 + 2 * v i * v₀) * p.1 i) + v₀ ^ 2 := by
  have hq := hsdp.quadForm_nonneg v₀ v
  have hsum :
      (∑ i : Fin n, v i ^ 2 * p.2 i i) + (∑ i : Fin n, 2 * v i * v₀ * p.1 i) ≤
        ∑ i : Fin n, (v i ^ 2 + 2 * v i * v₀) * p.1 i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg (v i))
    linarith
  linarith

/-- For `n ≥ 2`, any point `(x, X)` satisfying `IsMcCormickFeasible` automatically satisfies the
unit-box bounds `0 ≤ x_i ≤ 1` for every coordinate `i`. -/
theorem IsMcCormickFeasible.fst_nonneg_le_one {n : ℕ} (hn : 2 ≤ n) {p : QPBPoint n}
    (hp : IsMcCormickFeasible p) (i : Fin n) : 0 ≤ p.1 i ∧ p.1 i ≤ 1 := by
  let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := fun heq ↦ by
    have hval : i.1 = (i.1 + 1) % n := congrArg Fin.val heq
    by_cases hlast : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hval; omega
  obtain ⟨h1, _, h3, h4⟩ := hp i j hij
  exact ⟨le_trans h3 h1, by linarith⟩

/-- For `n ≥ 2`, any point `(x, X)` satisfying `IsMcCormickFeasible` has `x_i ∈ [0, 1]` for all
`i`. -/
theorem IsMcCormickFeasible.fst_mem_Icc {n : ℕ} (hn : 2 ≤ n) {p : QPBPoint n}
    (hp : IsMcCormickFeasible p) (i : Fin n) : p.1 i ∈ Set.Icc (0 : ℝ) 1 :=
  hp.fst_nonneg_le_one hn i

/-- Every point `(x, X)` satisfying `IsMcCormickFeasible` has nonnegative off-diagonal entries
`0 ≤ X_{ij}` for all `i ≠ j`. -/
theorem IsMcCormickFeasible.offDiag_nonneg {n : ℕ} {p : QPBPoint n} (hp : IsMcCormickFeasible p)
    {i j : Fin n} (hij : i ≠ j) : 0 ≤ p.2 i j :=
  (hp i j hij).2.2.1

private lemma evalBQP_of_two_vars {n : ℕ} (I : BQPIneq n) (q : PairIdx n)
    (hlin : ∀ r : Fin n, r ≠ q.fst → r ≠ q.snd → I.lin r = 0)
    (hquad : ∀ r : PairIdx n, r ≠ q → I.quad r = 0) (p : BQPPoint n) :
    I.evalBQP p =
      I.quad q * p.2 q + (I.lin q.fst * p.1 q.fst + I.lin q.snd * p.1 q.snd) + I.const := by
  have hq_sum : ∑ r : PairIdx n, I.quad r * p.2 r = I.quad q * p.2 q :=
    Finset.sum_eq_single q (fun r _ hr ↦ by rw [hquad r hr, zero_mul])
      fun h ↦ absurd (Finset.mem_univ q) h
  have hl_sum :
      ∑ r : Fin n, I.lin r * p.1 r = I.lin q.fst * p.1 q.fst + I.lin q.snd * p.1 q.snd := by
    rw [← Finset.sum_subset (Finset.subset_univ {q.fst, q.snd}), Finset.sum_pair q.lt.ne]
    intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [hlin r hr.1 hr.2, zero_mul]
  rw [BQPIneq.evalBQP_def, hq_sum, hl_sum]

/-- Two-variable sufficiency of the off-diagonal McCormick envelope: if `I : BQPIneq n` is valid
on $\mathrm{BQP}_n$ and supported on at most a single pair `q : PairIdx n`, then `0 ≤ I.evalQPB p`
for every `p : QPBPoint n` satisfying `IsMcCormickFeasible p`. -/
theorem evalQPB_nonneg_of_isMcCormickFeasible_of_two_vars {n : ℕ} {I : BQPIneq n}
    (hI : I.ValidBQP) {p : QPBPoint n} (hmc : IsMcCormickFeasible p) (q : PairIdx n)
    (hlin : ∀ r : Fin n, r ≠ q.fst → r ≠ q.snd → I.lin r = 0)
    (hquad : ∀ r : PairIdx n, r ≠ q → I.quad r = 0) :
    0 ≤ I.evalQPB p := by
  classical
  have hne : q.fst ≠ q.snd := q.lt.ne
  obtain ⟨h1, h2, h3, h4⟩ := hmc q.fst q.snd hne
  have hbin : ∀ x : Fin n → ℝ, IsBinaryVec x → 0 ≤ I.evalVec x :=
    (validBQP_iff_forall_binary I).mp hI
  have hb00 : IsBinaryVec (0 : Fin n → ℝ) := by
    rw [isBinaryVec_def]
    exact fun _ ↦ Or.inl rfl
  have hb10 : IsBinaryVec (Pi.single q.fst 1 : Fin n → ℝ) := by
    rw [isBinaryVec_def]
    intro r
    by_cases hr : r = q.fst <;> simp [hr]
  have hb01 : IsBinaryVec (Pi.single q.snd 1 : Fin n → ℝ) := by
    rw [isBinaryVec_def]
    intro r
    by_cases hr : r = q.snd <;> simp [hr]
  have hb11 : IsBinaryVec (Pi.single q.fst 1 + Pi.single q.snd 1 : Fin n → ℝ) := by
    rw [isBinaryVec_def]
    intro r
    by_cases hr1 : r = q.fst
    · subst hr1; right; simp [Pi.single_eq_of_ne hne]
    · by_cases hr2 : r = q.snd
      · subst hr2; right; simp [Pi.single_eq_of_ne hne.symm]
      · left; simp [Pi.single_eq_of_ne hr1, Pi.single_eq_of_ne hr2]
  have hv00 := hbin _ hb00
  have hv10 := hbin _ hb10
  have hv01 := hbin _ hb01
  have hv11 := hbin _ hb11
  simp only [← BQPIneq.evalBQP_bqpLift, evalBQP_of_two_vars I q hlin hquad] at hv00 hv10 hv01 hv11
  simp only [bqpLift_fst, bqpLift_snd, Pi.zero_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm] at hv00 hv10 hv01 hv11
  rw [← BQPIneq.evalBQP_qpbToBQP, evalBQP_of_two_vars I q hlin hquad, qpbToBQP_apply_fst,
    qpbToBQP_apply_snd]
  have hcomb :
      I.quad q * p.2 q.fst q.snd + (I.lin q.fst * p.1 q.fst + I.lin q.snd * p.1 q.snd) + I.const =
        (1 - p.1 q.fst - p.1 q.snd + p.2 q.fst q.snd) * I.const +
          (p.1 q.fst - p.2 q.fst q.snd) * (I.lin q.fst + I.const) +
          (p.1 q.snd - p.2 q.fst q.snd) * (I.lin q.snd + I.const) +
          p.2 q.fst q.snd * (I.quad q + I.lin q.fst + I.lin q.snd + I.const) := by ring
  rw [hcomb]
  have hw00 : 0 ≤ (1 - p.1 q.fst - p.1 q.snd + p.2 q.fst q.snd) * I.const :=
    mul_nonneg (by linarith) (by linarith)
  have hw10 : 0 ≤ (p.1 q.fst - p.2 q.fst q.snd) * (I.lin q.fst + I.const) :=
    mul_nonneg (by linarith) (by linarith)
  have hw01 : 0 ≤ (p.1 q.snd - p.2 q.fst q.snd) * (I.lin q.snd + I.const) :=
    mul_nonneg (by linarith) (by linarith)
  have hw11 : 0 ≤ p.2 q.fst q.snd * (I.quad q + I.lin q.fst + I.lin q.snd + I.const) :=
    mul_nonneg h3 (by linarith)
  linarith

end PaperLib.Optimization.BooleanQuadric

end
