module

public import PaperLib.Optimization.IntegerProgramming.BooleanQuadric.Defs

import Mathlib.Analysis.Convex.Combination

/-!
# Burer--Letchford Equivalence for Boolean Quadric and Box Polytopes

Bernoulli product convex-combination representation of rank-1 continuous lifts on $[0, 1]^n$ in
terms of binary lifts on $\{0, 1\}^n$, and the resulting Burer--Letchford projection and validity
equivalence between $\mathrm{QPB}_n$ and $\mathrm{BQP}_n$.

## Main definitions

- `PaperLib.Optimization.BooleanQuadric.boolVec`: binary indicator vector in `Fin n → ℝ` for a
  Boolean assignment `Fin n → Bool`.
- `PaperLib.Optimization.BooleanQuadric.bernoulliWeight`: independent Bernoulli product weights on
  Boolean assignments `Fin n → Bool`.

## Main results

- `PaperLib.Optimization.BooleanQuadric.bernoulliWeight_nonneg`,
  `PaperLib.Optimization.BooleanQuadric.sum_bernoulliWeight`,
  `PaperLib.Optimization.BooleanQuadric.sum_bernoulliWeight_mul_boolVec`,
  `PaperLib.Optimization.BooleanQuadric.sum_bernoulliWeight_mul_boolVec_mul`,
  `PaperLib.Optimization.BooleanQuadric.sum_bernoulliWeight_smul_bqpLift`: multilinear moment
  identities and exact convex-combination representation of `bqpLift x`.
- `PaperLib.Optimization.BooleanQuadric.bqpLift_mem_bqpPolytope_of_mem_Icc`,
  `PaperLib.Optimization.BooleanQuadric.qpbToBQP_mem_bqpPolytope`,
  `PaperLib.Optimization.BooleanQuadric.qpbToBQP_image_qpbPolytope`: projection equality
  `(qpbToBQP n) '' (qpbPolytope n) = bqpPolytope n`.
- `PaperLib.Optimization.BooleanQuadric.evalVec_nonneg_of_validBQP`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_of_validBQP`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_iff_validBQP`: Burer--Letchford validity
  equivalence between $\mathrm{QPB}_n$ and $\mathrm{BQP}_n$.

## References

- M. Padberg, *The boolean quadric polytope: Some characteristics, facets and relatives*,
  Mathematical Programming 45 (1989), 139–172, `doi:10.1007/bf01589101`.
- S. Burer and A. N. Letchford, *On Nonconvex Quadratic Programming with Box Constraints*,
  SIAM Journal on Optimization 20 (2009), 1073–1089, `doi:10.1137/080729529`.
- M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer, 1997,
  `doi:10.1007/978-3-642-04295-9`.
- H. D. Sherali and W. P. Adams, *A Reformulation-Linearization Technique for Solving Discrete and
  Continuous Nonconvex Problems*, Springer, 1999, `doi:10.1007/978-1-4757-4388-3`.
-/

public section

namespace PaperLib.Optimization.BooleanQuadric

/-! ### 1. Boolean indicator vectors and Bernoulli product weights -/

/-- Binary indicator vector in `Fin n → ℝ` associated with a Boolean assignment
`b : Fin n → Bool`. -/
@[expose] def boolVec {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if b i then 1 else 0

/-- Coordinate evaluation of `boolVec`. -/
@[simp]
theorem boolVec_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolVec b i = if b i then 1 else 0 := rfl

/-- Every `boolVec b` is a binary vector in `{0, 1}^n`. -/
theorem isBinaryVec_boolVec {n : ℕ} (b : Fin n → Bool) : IsBinaryVec (boolVec b) :=
  isBinaryVec_of_bool b

/-- Independent Bernoulli product weight `∏ i, (if b i then x i else 1 - x i)` on Boolean
assignments `b : Fin n → Bool` for `x : Fin n → ℝ`. -/
def bernoulliWeight {n : ℕ} (x : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if b i then x i else 1 - x i

/-- Definitional formula for `bernoulliWeight`. -/
theorem bernoulliWeight_def {n : ℕ} (x : Fin n → ℝ) (b : Fin n → Bool) :
    bernoulliWeight x b = ∏ i : Fin n, if b i then x i else 1 - x i := by rfl

/-- Each Bernoulli product weight `bernoulliWeight x b` is nonnegative whenever `x ∈ [0, 1]^n`. -/
theorem bernoulliWeight_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin n → Bool) : 0 ≤ bernoulliWeight x b := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (hx i).1
  · exact sub_nonneg.mpr (hx i).2

private lemma sum_bernoulliWeight_mul_prod_boolVec {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ b : Fin n → Bool, bernoulliWeight x b * ∏ i ∈ S, boolVec b i = ∏ i ∈ S, x i := by
  let f : Fin n → Bool → ℝ :=
    fun k c ↦ (if c then x k else 1 - x k) * (if k ∈ S then (if c then 1 else 0) else 1)
  have hprod : ∀ b : Fin n → Bool,
      ∏ k : Fin n, f k (b k) = bernoulliWeight x b * ∏ i ∈ S, boolVec b i := fun b ↦ by
    rw [Finset.prod_mul_distrib, bernoulliWeight_def]
    congr 1
    simpa only [boolVec_apply] using Fintype.prod_ite_mem S (boolVec b)
  have hsum : ∀ k : Fin n, ∑ c : Bool, f k c = if k ∈ S then x k else 1 := fun k ↦ by
    rw [Fintype.sum_bool]
    dsimp [f]
    split_ifs <;> ring
  calc
    ∑ b : Fin n → Bool, bernoulliWeight x b * ∏ i ∈ S, boolVec b i
      = ∑ b : Fin n → Bool, ∏ k : Fin n, f k (b k) :=
        Finset.sum_congr rfl fun b _ ↦ (hprod b).symm
    _ = ∏ k : Fin n, ∑ c : Bool, f k c := (Fintype.prod_sum f).symm
    _ = ∏ k : Fin n, (if k ∈ S then x k else 1) :=
        Finset.prod_congr rfl fun k _ ↦ hsum k
    _ = ∏ i ∈ S, x i := Fintype.prod_ite_mem S x

/-- The Bernoulli product weights over all Boolean assignments `Fin n → Bool` sum to `1`. -/
theorem sum_bernoulliWeight {n : ℕ} (x : Fin n → ℝ) :
    ∑ b : Fin n → Bool, bernoulliWeight x b = 1 := by
  simpa only [Finset.prod_empty, mul_one] using sum_bernoulliWeight_mul_prod_boolVec x ∅

/-- First moment of the Bernoulli product weights: the weighted average of `boolVec b i`
is `x i`. -/
theorem sum_bernoulliWeight_mul_boolVec {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    ∑ b : Fin n → Bool, bernoulliWeight x b * boolVec b i = x i := by
  simpa only [Finset.prod_singleton] using sum_bernoulliWeight_mul_prod_boolVec x {i}

/-- Pairwise second moment of the Bernoulli product weights: for `i ≠ j`, the weighted average of
`boolVec b i * boolVec b j` is `x i * x j`. -/
theorem sum_bernoulliWeight_mul_boolVec_mul {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ b : Fin n → Bool, bernoulliWeight x b * (boolVec b i * boolVec b j) = x i * x j := by
  simpa only [Finset.prod_pair hij] using sum_bernoulliWeight_mul_prod_boolVec x {i, j}

/-- Exact convex-combination representation of `bqpLift x` by binary lifts `bqpLift (boolVec b)`
with weights `bernoulliWeight x b`. -/
theorem sum_bernoulliWeight_smul_bqpLift {n : ℕ} (x : Fin n → ℝ) :
    ∑ b : Fin n → Bool, bernoulliWeight x b • bqpLift (boolVec b) = bqpLift x := by
  ext i
  · simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      bqpLift_fst]
    exact sum_bernoulliWeight_mul_boolVec x i
  · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      bqpLift_snd]
    exact sum_bernoulliWeight_mul_boolVec_mul x i.lt.ne

/-! ### 2. Burer--Letchford projection and validity equivalence -/

/-- For every `x ∈ [0, 1]^n`, its off-diagonal rank-1 lift `bqpLift x` belongs to
`bqpPolytope n`. -/
theorem bqpLift_mem_bqpPolytope_of_mem_Icc {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : bqpLift x ∈ bqpPolytope n := by
  rw [← sum_bernoulliWeight_smul_bqpLift x]
  exact (convex_bqpPolytope n).sum_mem
    (fun b _ ↦ bernoulliWeight_nonneg hx b)
    (sum_bernoulliWeight x)
    (fun b _ ↦ bqpLift_mem_bqpPolytope (isBinaryVec_boolVec b))

/-- The projection `qpbToBQP n` maps every point of `qpbPolytope n` into `bqpPolytope n`. -/
theorem qpbToBQP_mem_bqpPolytope {n : ℕ} {p : QPBPoint n} (hp : p ∈ qpbPolytope n) :
    qpbToBQP n p ∈ bqpPolytope n := by
  rw [qpbPolytope_def] at hp
  refine convexHull_min (fun q hq ↦ ?_) ((convex_bqpPolytope n).linear_preimage (qpbToBQP n)) hp
  rw [mem_qpbGen_iff] at hq
  rcases hq with ⟨x, hx, rfl⟩
  simpa only [Set.mem_preimage, qpbToBQP_qpbLift] using bqpLift_mem_bqpPolytope_of_mem_Icc hx

/-- Exact Burer--Letchford projection equality:
`(qpbToBQP n) '' (qpbPolytope n) = bqpPolytope n`. -/
theorem qpbToBQP_image_qpbPolytope (n : ℕ) : (qpbToBQP n) '' (qpbPolytope n) = bqpPolytope n := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hp ↦ qpbToBQP_mem_bqpPolytope hp) ?_
  rw [bqpPolytope_def]
  refine convexHull_min (fun p hp ↦ ?_) ((convex_qpbPolytope n).linear_image (qpbToBQP n))
  rw [mem_bqpVertices_iff] at hp
  rcases hp with ⟨x, hx, rfl⟩
  exact ⟨qpbLift x, qpbLift_mem_qpbPolytope hx.mem_Icc, qpbToBQP_qpbLift x⟩

/-- Any inequality valid on `bqpPolytope n` evaluates nonnegatively on `bqpLift x` for all
`x ∈ [0, 1]^n`. -/
theorem evalVec_nonneg_of_validBQP {n : ℕ} {I : BQPIneq n} (h : I.ValidBQP) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ I.evalVec x := by
  rw [← BQPIneq.evalBQP_bqpLift]
  rw [BQPIneq.validBQP_def] at h
  exact h (bqpLift x) (bqpLift_mem_bqpPolytope_of_mem_Icc hx)

/-- Every inequality valid on `bqpPolytope n` is also valid on `qpbPolytope n`. -/
theorem validQPB_of_validBQP {n : ℕ} {I : BQPIneq n} (h : I.ValidBQP) : I.ValidQPB := by
  rw [BQPIneq.validQPB_def]
  rw [BQPIneq.validBQP_def] at h
  intro p hp
  rw [← BQPIneq.evalBQP_qpbToBQP]
  exact h (qpbToBQP n p) (qpbToBQP_mem_bqpPolytope hp)

/-- Equivalence of valid inequalities: a `BQPIneq n` is valid on `qpbPolytope n` if and only if
it is valid on `bqpPolytope n`. -/
theorem validQPB_iff_validBQP {n : ℕ} (I : BQPIneq n) : I.ValidQPB ↔ I.ValidBQP :=
  ⟨validBQP_of_validQPB I, validQPB_of_validBQP⟩

end PaperLib.Optimization.BooleanQuadric

end
