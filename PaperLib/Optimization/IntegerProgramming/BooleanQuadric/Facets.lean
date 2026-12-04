module

public import PaperLib.Optimization.IntegerProgramming.BooleanQuadric.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-Dimensionality and Facet Theory of the Boolean Quadric Polytope

Establishes the full-dimensionality of the Boolean Quadric Polytope $\mathrm{BQP}_n$ inside
`BQPPoint n` of dimension $n + \binom{n}{2}$, defines faces, tight binary vertices, and
facet-defining inequalities, and proves the standard sufficient facet criteria (via affinely
independent tight binary vertices or invertible coordinate matrices), uniqueness up to positive
scaling, and conic extremality of facets.

## Main definitions

- **Low-weight binary vertices & basis**: `PaperLib.Optimization.BooleanQuadric.bqpWeight0`,
  `PaperLib.Optimization.BooleanQuadric.bqpWeight1`,
  `PaperLib.Optimization.BooleanQuadric.bqpWeight2`,
  `PaperLib.Optimization.BooleanQuadric.bqpBasisVerts`.
- **Coordinate equivalences**: `PaperLib.Optimization.BooleanQuadric.pairIdxDecodeAux`,
  `PaperLib.Optimization.BooleanQuadric.pairIdxEquivFin`,
  `PaperLib.Optimization.BooleanQuadric.bqpSumEquiv`,
  `PaperLib.Optimization.BooleanQuadric.bqpPointEquiv`,
  `PaperLib.Optimization.BooleanQuadric.bqpCoordsInt`.
- **Faces, tight vertices, and facets**:
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.faceBQP`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.tightVerticesBQP`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.IsFacetBQP`.

## Main results

- `PaperLib.Optimization.BooleanQuadric.affineIndependent_bqpBasisVerts`,
  `PaperLib.Optimization.BooleanQuadric.affineSpan_bqpBasisVerts`,
  `PaperLib.Optimization.BooleanQuadric.affineSpan_bqpPolytope`,
  `PaperLib.Optimization.BooleanQuadric.bqpIneq_eq_zero_of_forall_evalBQP_eq_zero`,
  `PaperLib.Optimization.BooleanQuadric.bqpIneq_eq_zero_of_forall_binary_evalVec_eq_zero`:
  full-dimensionality of $\mathrm{BQP}_n$ and vanishing-inequality uniqueness.
- `PaperLib.Optimization.BooleanQuadric.linearIndependent_of_map_mul_eq_smul_one`,
  `PaperLib.Optimization.BooleanQuadric.affineIndependent_iff_linearIndependent_of_evalBQP_eq_zero`:
  matrix-rank and tight-hyperplane independence criteria.
- `PaperLib.Optimization.BooleanQuadric.BQPIneq.isFacetBQP_iff`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.IsFacetBQP.ker_evalLinear_eq`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.IsFacetBQP.mem_affineSpan_faceBQP_iff`,
  `PaperLib.Optimization.BooleanQuadric.isFacetBQP_of_affineIndependent_tight`,
  `PaperLib.Optimization.BooleanQuadric.isFacetBQP_of_evalLinear_ne_zero_of_affineIndependent_tight`
  (and matrix criteria `isFacetBQP_of_map_mul_eq_smul_one`,
  `isFacetBQP_of_int_matrix_mul_eq_smul_one`,
  `isFacetBQP_of_bqpCoordsInt_mul_eq_smul_one`,
  `isFacetBQP_of_bqpPointEquiv_mul_eq_smul_one`):
  hyperplane characterization and sufficient tight-vertex / matrix facet criteria.
- `PaperLib.Optimization.BooleanQuadric.BQPIneq.IsFacetBQP.eq_smul_of_validBQP_of_face_subset`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.IsFacetBQP.eq_smul_pos_of_validBQP_of_face_subset`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.IsFacetBQP.sum_const_eq_of_isConicImpliedBy`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.IsFacetBQP.exists_smul_of_isConicImpliedBy`:
  uniqueness up to positive scaling and conic extremality of facets.

## References

- M. Padberg, *The boolean quadric polytope: Some characteristics, facets and relatives*,
  Mathematical Programming 45 (1989), 139–172, `doi:10.1007/bf01589101`.
- C. De Simone, *The cut polytope and the Boolean quadric polytope*, Discrete Mathematics 79
  (1990), 71–75, `doi:10.1016/0012-365x(90)90056-n`.
- M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer, 1997,
  `doi:10.1007/978-3-642-04295-9`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  `doi:10.1007/978-3-319-11008-0`.
- B. Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003,
  `doi:10.1007/978-1-4613-0019-9`.
-/

public section

namespace PaperLib.Optimization.BooleanQuadric

open scoped Matrix

/-! ### 1. Low-weight binary lifts and full-dimensionality of $\mathrm{BQP}_n$ -/

/-- The all-zero binary vector of length `n`. -/
@[expose] def bqpWeight0 {n : ℕ} : Fin n → ℝ := 0

/-- Definitional formula for `bqpWeight0`. -/
theorem bqpWeight0_def {n : ℕ} : (bqpWeight0 : Fin n → ℝ) = 0 := rfl

@[simp]
theorem bqpWeight0_apply {n : ℕ} (i : Fin n) : bqpWeight0 i = 0 := rfl

@[simp]
theorem bqpLift_bqpWeight0 {n : ℕ} : bqpLift (bqpWeight0 (n := n)) = 0 := by
  ext <;> simp

/-- The weight-1 standard basis binary vector `e_i` of length `n`. -/
@[expose] def bqpWeight1 {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

/-- Definitional formula for `bqpWeight1`. -/
theorem bqpWeight1_def {n : ℕ} (i : Fin n) : bqpWeight1 i = Pi.single i (1 : ℝ) := rfl

theorem bqpWeight1_apply {n : ℕ} (i j : Fin n) :
    bqpWeight1 i j = if j = i then 1 else 0 := by
  classical
  simp [bqpWeight1, Pi.single_apply]

@[simp]
theorem bqpWeight1_apply_self {n : ℕ} (i : Fin n) : bqpWeight1 i i = 1 := by
  simp [bqpWeight1_apply]

@[simp]
theorem bqpWeight1_apply_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : bqpWeight1 i j = 0 := by
  simp [bqpWeight1_apply, h]

@[simp]
theorem bqpWeight1_mul_pair {n : ℕ} (i : Fin n) (q : PairIdx n) :
    bqpWeight1 i q.fst * bqpWeight1 i q.snd = 0 := by
  have hne : q.fst ≠ q.snd := ne_of_lt q.lt
  by_cases h1 : q.fst = i
  · have h2 : q.snd ≠ i := fun h ↦ hne (h1.trans h.symm)
    simp [h1, h2]
  · simp [h1]

/-- The weight-2 binary vector `e_i + e_j` corresponding to `q = (i, j) : PairIdx n`. -/
@[expose] def bqpWeight2 {n : ℕ} (q : PairIdx n) : Fin n → ℝ :=
  Pi.single q.fst 1 + Pi.single q.snd 1

/-- Definitional formula for `bqpWeight2`. -/
theorem bqpWeight2_def {n : ℕ} (q : PairIdx n) :
    bqpWeight2 q = Pi.single q.fst (1 : ℝ) + Pi.single q.snd 1 := rfl

theorem bqpWeight2_apply {n : ℕ} (q : PairIdx n) (k : Fin n) :
    bqpWeight2 q k = if k = q.fst ∨ k = q.snd then 1 else 0 := by
  classical
  have hne : q.fst ≠ q.snd := ne_of_lt q.lt
  by_cases h1 : k = q.fst
  · subst h1
    simp [bqpWeight2, hne]
  · by_cases h2 : k = q.snd
    · subst h2
      simp [bqpWeight2, hne.symm]
    · simp [bqpWeight2, h1, h2]

@[simp]
theorem bqpWeight2_apply_fst {n : ℕ} (q : PairIdx n) : bqpWeight2 q q.fst = 1 := by
  simp [bqpWeight2_apply]

@[simp]
theorem bqpWeight2_apply_snd {n : ℕ} (q : PairIdx n) : bqpWeight2 q q.snd = 1 := by
  simp [bqpWeight2_apply]

@[simp]
theorem bqpWeight2_apply_of_ne {n : ℕ} {q : PairIdx n} {k : Fin n}
    (hk1 : k ≠ q.fst) (hk2 : k ≠ q.snd) : bqpWeight2 q k = 0 := by
  simp [bqpWeight2_apply, hk1, hk2]

@[simp]
theorem bqpWeight2_mul_pair {n : ℕ} (q r : PairIdx n) :
    bqpWeight2 q r.fst * bqpWeight2 q r.snd = if r = q then 1 else 0 := by
  classical
  by_cases hrq : r = q
  · subst hrq
    simp
  · simp only [hrq, ↓reduceIte]
    rw [bqpWeight2_apply, bqpWeight2_apply]
    have hlt1 : r.fst.val < r.snd.val := r.lt
    have hlt2 : q.fst.val < q.snd.val := q.lt
    have hne : ¬ ((r.fst = q.fst ∨ r.fst = q.snd) ∧ (r.snd = q.fst ∨ r.snd = q.snd)) := by
      rintro ⟨h1 | h1, h2 | h2⟩
      · have : r.fst.val = q.fst.val := congrArg Fin.val h1
        have : r.snd.val = q.fst.val := congrArg Fin.val h2
        omega
      · exact hrq (PairIdx.ext h1 h2)
      · have : r.fst.val = q.snd.val := congrArg Fin.val h1
        have : r.snd.val = q.fst.val := congrArg Fin.val h2
        omega
      · have : r.fst.val = q.snd.val := congrArg Fin.val h1
        have : r.snd.val = q.snd.val := congrArg Fin.val h2
        omega
    by_cases h1 : r.fst = q.fst ∨ r.fst = q.snd
    · have h2 : ¬ (r.snd = q.fst ∨ r.snd = q.snd) := fun h2 ↦ hne ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- The zero vector `bqpWeight0` is binary. -/
theorem isBinaryVec_bqpWeight0 {n : ℕ} : IsBinaryVec (bqpWeight0 (n := n)) := by
  rw [isBinaryVec_def]
  exact fun _ ↦ Or.inl rfl

/-- Each standard basis vector `bqpWeight1 i` is binary. -/
theorem isBinaryVec_bqpWeight1 {n : ℕ} (i : Fin n) : IsBinaryVec (bqpWeight1 i) := by
  rw [isBinaryVec_def]
  intro j
  by_cases h : j = i
  · right; simp [h]
  · left; simp [h]

/-- Each weight-2 vector `bqpWeight2 q` is binary. -/
theorem isBinaryVec_bqpWeight2 {n : ℕ} (q : PairIdx n) : IsBinaryVec (bqpWeight2 q) := by
  rw [isBinaryVec_def]
  intro k
  by_cases h1 : k = q.fst
  · right; simp [h1]
  · by_cases h2 : k = q.snd
    · right; simp [h2]
    · left; simp [h1, h2]

@[simp]
theorem evalVec_bqpWeight0 {n : ℕ} (I : BQPIneq n) :
    I.evalVec (bqpWeight0 (n := n)) = I.const := by
  simp [BQPIneq.evalVec_def]

@[simp]
theorem evalVec_bqpWeight1 {n : ℕ} (I : BQPIneq n) (i : Fin n) :
    I.evalVec (bqpWeight1 i) = I.lin i + I.const := by
  classical
  rw [BQPIneq.evalVec_def]
  simp only [bqpWeight1_mul_pair, mul_zero, Finset.sum_const_zero, zero_add]
  have hsum : ∑ j : Fin n, I.lin j * bqpWeight1 i j = I.lin i := by
    refine (Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ ?_)).trans ?_
    · exact absurd (Finset.mem_univ i) hi
    · simp
  rw [hsum]

@[simp]
theorem evalVec_bqpWeight2 {n : ℕ} (I : BQPIneq n) (q : PairIdx n) :
    I.evalVec (bqpWeight2 q) = I.quad q + I.lin q.fst + I.lin q.snd + I.const := by
  classical
  rw [BQPIneq.evalVec_def]
  have hquad :
      ∑ r : PairIdx n, I.quad r * (bqpWeight2 q r.fst * bqpWeight2 q r.snd) = I.quad q := by
    simp only [bqpWeight2_mul_pair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hlin : ∑ k : Fin n, I.lin k * bqpWeight2 q k = I.lin q.fst + I.lin q.snd := by
    have hpt : ∀ k : Fin n,
        I.lin k * bqpWeight2 q k =
          I.lin k * bqpWeight1 q.fst k + I.lin k * bqpWeight1 q.snd k := by
      intro k
      change I.lin k * (bqpWeight1 q.fst k + bqpWeight1 q.snd k) = _
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hs (i : Fin n) : ∑ k : Fin n, I.lin k * bqpWeight1 i k = I.lin i := by
      refine (Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ ?_)).trans ?_
      · exact absurd (Finset.mem_univ _) h
      · simp
    rw [hs, hs]
  rw [hquad, hlin]
  ring

/-- The canonical $1 + n + \binom{n}{2}$ binary lifts of Hamming weight at most 2 in
$\mathrm{BQP}_n$. -/
@[expose] def bqpBasisVerts (n : ℕ) : Unit ⊕ Fin n ⊕ PairIdx n → BQPPoint n
  | Sum.inl () => bqpLift bqpWeight0
  | Sum.inr (Sum.inl i) => bqpLift (bqpWeight1 i)
  | Sum.inr (Sum.inr q) => bqpLift (bqpWeight2 q)

/-- Definitional formula for `bqpBasisVerts`. -/
theorem bqpBasisVerts_def (n : ℕ) :
    bqpBasisVerts n = fun
      | Sum.inl () => bqpLift bqpWeight0
      | Sum.inr (Sum.inl i) => bqpLift (bqpWeight1 i)
      | Sum.inr (Sum.inr q) => bqpLift (bqpWeight2 q) := rfl

@[simp]
theorem bqpBasisVerts_inl (n : ℕ) :
    bqpBasisVerts n (Sum.inl ()) = bqpLift bqpWeight0 := rfl

@[simp]
theorem bqpBasisVerts_inr_inl {n : ℕ} (i : Fin n) :
    bqpBasisVerts n (Sum.inr (Sum.inl i)) = bqpLift (bqpWeight1 i) := rfl

@[simp]
theorem bqpBasisVerts_inr_inr {n : ℕ} (q : PairIdx n) :
    bqpBasisVerts n (Sum.inr (Sum.inr q)) = bqpLift (bqpWeight2 q) := rfl

/-- Every vertex in `bqpBasisVerts n` lies in `bqpVertices n`. -/
theorem bqpBasisVerts_mem_bqpVertices (n : ℕ) (x : Unit ⊕ Fin n ⊕ PairIdx n) :
    bqpBasisVerts n x ∈ bqpVertices n := by
  rcases x with ⟨⟩ | i | q
  · exact bqpLift_mem_bqpVertices isBinaryVec_bqpWeight0
  · exact bqpLift_mem_bqpVertices (isBinaryVec_bqpWeight1 i)
  · exact bqpLift_mem_bqpVertices (isBinaryVec_bqpWeight2 q)

/-- Every vertex in `bqpBasisVerts n` lies in `bqpPolytope n`. -/
theorem bqpBasisVerts_mem_bqpPolytope (n : ℕ) (x : Unit ⊕ Fin n ⊕ PairIdx n) :
    bqpBasisVerts n x ∈ bqpPolytope n := by
  rcases x with ⟨⟩ | i | q
  · exact bqpLift_mem_bqpPolytope isBinaryVec_bqpWeight0
  · exact bqpLift_mem_bqpPolytope (isBinaryVec_bqpWeight1 i)
  · exact bqpLift_mem_bqpPolytope (isBinaryVec_bqpWeight2 q)

/-- The $1 + n + \binom{n}{2}$ low-weight binary lifts `bqpBasisVerts n` are affinely
independent in `BQPPoint n`. -/
theorem affineIndependent_bqpBasisVerts (n : ℕ) : AffineIndependent ℝ (bqpBasisVerts n) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : BQPPoint n),
    Finset.weightedVSubOfPoint_apply] at hsum
  simp only [vsub_eq_sub, sub_zero] at hsum
  have hsum' :
      (∑ i : Fin n, w (Sum.inr (Sum.inl i)) • bqpLift (bqpWeight1 i)) +
        (∑ q : PairIdx n, w (Sum.inr (Sum.inr q)) • bqpLift (bqpWeight2 q)) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type] at hsum
    simpa using hsum
  have hw2 : ∀ q : PairIdx n, w (Sum.inr (Sum.inr q)) = 0 := by
    intro r
    have hcoord := congrFun (congrArg (LinearMap.snd ℝ (Fin n → ℝ) (PairIdx n → ℝ)) hsum') r
    simp only [map_add, map_sum, map_zero, LinearMap.snd_apply, Pi.add_apply, Pi.zero_apply,
      Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, bqpLift_snd,
      bqpWeight1_mul_pair, mul_zero, Finset.sum_const_zero, zero_add,
      bqpWeight2_mul_pair] at hcoord
    simpa using hcoord
  have hw1 : ∀ i : Fin n, w (Sum.inr (Sum.inl i)) = 0 := by
    intro j
    have hcoord := congrFun (congrArg (LinearMap.fst ℝ (Fin n → ℝ) (PairIdx n → ℝ)) hsum') j
    simp only [map_add, map_sum, map_zero, LinearMap.fst_apply, Pi.add_apply, Pi.zero_apply,
      Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, bqpLift_fst, hw2, zero_mul,
      Finset.sum_const_zero, add_zero, bqpWeight1_apply] at hcoord
    simpa using hcoord
  have hw0 : w (Sum.inl ()) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type] at hw
    simpa [hw1, hw2] using hw
  rintro (⟨⟩ | i | q)
  · exact hw0
  · exact hw1 i
  · exact hw2 q

/-- The affine span of `bqpBasisVerts n` is the entire ambient space `BQPPoint n`. -/
theorem affineSpan_bqpBasisVerts (n : ℕ) :
    affineSpan ℝ (Set.range (bqpBasisVerts n)) = ⊤ := by
  rw [(affineIndependent_bqpBasisVerts n).affineSpan_eq_top_iff_card_eq_finrank_add_one]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, card_pairIdx,
    finrank_bqpPoint]
  ring

/-- $\mathrm{BQP}_n$ is full-dimensional in `BQPPoint n`: its affine span equals `⊤`. -/
theorem affineSpan_bqpPolytope (n : ℕ) : affineSpan ℝ (bqpPolytope n) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← affineSpan_bqpBasisVerts n]
  exact affineSpan_mono ℝ (Set.range_subset_iff.mpr (bqpBasisVerts_mem_bqpPolytope n))

/-- A linear quadric inequality vanishing on every binary vector `x ∈ {0, 1}^n` is identically
zero. -/
theorem bqpIneq_eq_zero_of_forall_binary_evalVec_eq_zero {n : ℕ} {I : BQPIneq n}
    (h : ∀ x : Fin n → ℝ, IsBinaryVec x → I.evalVec x = 0) : I = 0 := by
  have hconst : I.const = 0 := by
    simpa using h bqpWeight0 isBinaryVec_bqpWeight0
  have hlin : ∀ i : Fin n, I.lin i = 0 := by
    intro i
    have hi := h (bqpWeight1 i) (isBinaryVec_bqpWeight1 i)
    simp only [evalVec_bqpWeight1, hconst, add_zero] at hi
    exact hi
  have hquad : ∀ q : PairIdx n, I.quad q = 0 := by
    intro q
    have hq := h (bqpWeight2 q) (isBinaryVec_bqpWeight2 q)
    simp only [evalVec_bqpWeight2, hlin, hconst, add_zero] at hq
    exact hq
  ext i
  · exact hlin i
  · exact hquad i
  · exact hconst

/-- A linear quadric inequality vanishing everywhere on $\mathrm{BQP}_n$ is identically zero. -/
theorem bqpIneq_eq_zero_of_forall_evalBQP_eq_zero {n : ℕ} {I : BQPIneq n}
    (h : ∀ p ∈ bqpPolytope n, I.evalBQP p = 0) : I = 0 :=
  bqpIneq_eq_zero_of_forall_binary_evalVec_eq_zero fun x hx ↦
    h (bqpLift x) (bqpLift_mem_bqpPolytope hx)

/-! ### 2. Coordinate equivalences and matrix-rank independence criteria -/

/-- Auxiliary colexicographic decoder mapping `(m, k)` to the unique pair `(i, j)` with `m < j`,
`i < j`, and `(m + 1).choose 2 + k = j.choose 2 + i`. -/
@[expose] def pairIdxDecodeAux (m k : ℕ) : ℕ × ℕ :=
  if k < m + 1 then (k, m + 1) else pairIdxDecodeAux (m + 1) (k - (m + 1))
termination_by k
decreasing_by omega

/-- Specification of `pairIdxDecodeAux`: returns `(i, j)` with `i < j` and
`j.choose 2 + i = (m + 1).choose 2 + k`. -/
theorem pairIdxDecodeAux_spec (m k : ℕ) :
    (pairIdxDecodeAux m k).1 < (pairIdxDecodeAux m k).2 ∧
      (pairIdxDecodeAux m k).2.choose 2 + (pairIdxDecodeAux m k).1 = (m + 1).choose 2 + k := by
  fun_induction pairIdxDecodeAux m k with
  | case1 m k hk =>
    exact ⟨hk, rfl⟩
  | case2 m k hk ih =>
    have hchoose : ((m + 1) + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hstep : ((m + 1) + 1).choose 2 + (k - (m + 1)) = (m + 1).choose 2 + k := by
      rw [hchoose]
      omega
    exact ⟨ih.1, ih.2.trans hstep⟩

private theorem pairIdxDecodeAux_eq {m k i j : ℕ} (hmj : m + 1 ≤ j) (hij : i < j)
    (heq : (m + 1).choose 2 + k = j.choose 2 + i) :
    pairIdxDecodeAux m k = (i, j) := by
  fun_induction pairIdxDecodeAux m k generalizing i j with
  | case1 m k hk =>
    have hchoose : ((m + 1) + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hjk : j = m + 1 := by
      by_contra hne
      have hle : (m + 1) + 1 ≤ j := by omega
      have hc : ((m + 1) + 1).choose 2 ≤ j.choose 2 := Nat.choose_le_choose 2 hle
      omega
    subst hjk
    have hki : k = i := by omega
    rw [hki]
  | case2 m k hk ih =>
    have hne : j ≠ m + 1 := by
      intro h
      subst h
      omega
    have hmj' : (m + 1) + 1 ≤ j := by omega
    have hchoose : ((m + 1) + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    exact ih hmj' hij (by omega)

/-- Computable colexicographic equivalence `PairIdx n ≃ Fin (n.choose 2)` sending `(i, j)` with
`i < j` to `j.choose 2 + i`. -/
@[expose] def pairIdxEquivFin (n : ℕ) : PairIdx n ≃ Fin (n.choose 2) where
  toFun q := ⟨q.snd.val.choose 2 + q.fst.val, by
    have h1 : q.fst.val < q.snd.val := q.lt
    have h2 : q.snd.val + 1 ≤ n := q.snd.isLt
    have h3 : (q.snd.val + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 h2
    have h4 : (q.snd.val + 1).choose 2 = q.snd.val.choose 2 + q.snd.val := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega⟩
  invFun k :=
    let p := pairIdxDecodeAux 0 k.val
    have hspec : p.1 < p.2 ∧ p.2.choose 2 + p.1 = k.val := by
      simpa [p, Nat.choose_succ_self] using pairIdxDecodeAux_spec 0 k.val
    have hlt : p.2 < n := by
      by_contra hn
      have hle : n ≤ p.2 := Nat.not_lt.mp hn
      have hc : n.choose 2 ≤ p.2.choose 2 := Nat.choose_le_choose 2 hle
      exact absurd (hc.trans (Nat.le_add_right _ _)) (not_le_of_gt (hspec.2.symm ▸ k.isLt))
    ⟨⟨p.1, Nat.lt_trans hspec.1 hlt⟩, ⟨p.2, hlt⟩, hspec.1⟩
  left_inv q := by
    apply PairIdx.ext
    · apply Fin.ext
      have heq := pairIdxDecodeAux_eq (m := 0) (k := q.snd.val.choose 2 + q.fst.val)
        (i := q.fst.val) (j := q.snd.val) (by have := q.lt; omega) q.lt (by simp)
      exact congrArg Prod.fst heq
    · apply Fin.ext
      have heq := pairIdxDecodeAux_eq (m := 0) (k := q.snd.val.choose 2 + q.fst.val)
        (i := q.fst.val) (j := q.snd.val) (by have := q.lt; omega) q.lt (by simp)
      exact congrArg Prod.snd heq
  right_inv k := by
    apply Fin.ext
    have hspec := pairIdxDecodeAux_spec 0 k.val
    simpa [Nat.choose_succ_self] using hspec.2

@[simp]
theorem pairIdxEquivFin_apply_val (n : ℕ) (q : PairIdx n) :
    (pairIdxEquivFin n q).val = q.snd.val.choose 2 + q.fst.val := rfl

/-- Canonical linear equivalence `BQPPoint n ≃ₗ[ℝ] (Fin n ⊕ PairIdx n → ℝ)`. -/
@[expose] def bqpSumEquiv (n : ℕ) : BQPPoint n ≃ₗ[ℝ] (Fin n ⊕ PairIdx n → ℝ) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (fun i ↦ f (Sum.inl i), fun q ↦ f (Sum.inr q))
  left_inv p := by ext <;> rfl
  right_inv f := by ext x; cases x <;> rfl
  map_add' _ _ := by ext x; cases x <;> rfl
  map_smul' _ _ := by ext x; cases x <;> rfl

@[simp]
theorem bqpSumEquiv_apply_inl {n : ℕ} (p : BQPPoint n) (i : Fin n) :
    bqpSumEquiv n p (Sum.inl i) = p.1 i := rfl

@[simp]
theorem bqpSumEquiv_apply_inr {n : ℕ} (p : BQPPoint n) (q : PairIdx n) :
    bqpSumEquiv n p (Sum.inr q) = p.2 q := rfl

@[simp]
theorem bqpSumEquiv_symm_apply_fst {n : ℕ} (f : Fin n ⊕ PairIdx n → ℝ) (i : Fin n) :
    ((bqpSumEquiv n).symm f).1 i = f (Sum.inl i) := rfl

@[simp]
theorem bqpSumEquiv_symm_apply_snd {n : ℕ} (f : Fin n ⊕ PairIdx n → ℝ) (q : PairIdx n) :
    ((bqpSumEquiv n).symm f).2 q = f (Sum.inr q) := rfl

/-- Computable linear equivalence identifying `BQPPoint n` with `Fin (n + n.choose 2) → ℝ` via
`pairIdxEquivFin n`. -/
@[expose] def bqpPointEquiv (n : ℕ) : BQPPoint n ≃ₗ[ℝ] (Fin (n + n.choose 2) → ℝ) where
  toFun p := Fin.addCases p.1 (fun idx ↦ p.2 ((pairIdxEquivFin n).symm idx))
  invFun f :=
    (fun i ↦ f (Fin.castAdd (n.choose 2) i),
      fun q ↦ f (Fin.natAdd n (pairIdxEquivFin n q)))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv f := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun idx ↦ ?_) k
    · simp
    · simp
  map_add' p₁ p₂ := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun idx ↦ ?_) k <;> simp
  map_smul' c p := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun idx ↦ ?_) k <;> simp

@[simp]
theorem bqpPointEquiv_apply_castAdd {n : ℕ} (p : BQPPoint n) (i : Fin n) :
    bqpPointEquiv n p (Fin.castAdd (n.choose 2) i) = p.1 i := by
  simp [bqpPointEquiv]

@[simp]
theorem bqpPointEquiv_apply_natAdd {n : ℕ} (p : BQPPoint n) (idx : Fin (n.choose 2)) :
    bqpPointEquiv n p (Fin.natAdd n idx) = p.2 ((pairIdxEquivFin n).symm idx) := by
  simp [bqpPointEquiv]

/-- Integer-valued coordinate representation of `bqpLift (x : Fin n → ℤ)` in
`Fin (n + n.choose 2) → ℤ`, matching `bqpPointEquiv n`. -/
@[expose] def bqpCoordsInt {n : ℕ} (x : Fin n → ℤ) : Fin (n + n.choose 2) → ℤ :=
  Fin.addCases x fun idx ↦
    let q := (pairIdxEquivFin n).symm idx
    x q.fst * x q.snd

@[simp]
theorem bqpCoordsInt_castAdd {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    bqpCoordsInt x (Fin.castAdd (n.choose 2) i) = x i := by
  simp [bqpCoordsInt]

@[simp]
theorem bqpCoordsInt_natAdd {n : ℕ} (x : Fin n → ℤ) (idx : Fin (n.choose 2)) :
    bqpCoordsInt x (Fin.natAdd n idx) =
      x ((pairIdxEquivFin n).symm idx).fst * x ((pairIdxEquivFin n).symm idx).snd := by
  simp [bqpCoordsInt]

theorem bqpPointEquiv_bqpLift_intCast {n : ℕ} (x : Fin n → ℤ) (j : Fin (n + n.choose 2)) :
    bqpPointEquiv n (bqpLift fun i ↦ (x i : ℝ)) j = (bqpCoordsInt x j : ℝ) := by
  refine Fin.addCases (fun i ↦ ?_) (fun idx ↦ ?_) j
  · simp
  · simp

/-- If a linear image `f (p i)` of `p : ι → E` has a right inverse matrix `W` up to a nonzero
scalar `c • 1`, then `p` is linearly independent. -/
theorem linearIndependent_of_map_mul_eq_smul_one
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq ι]
    (f : E →ₗ[ℝ] (κ → ℝ)) (p : ι → E) (W : Matrix κ ι ℝ) (c : ℝ) (hc : c ≠ 0)
    (hMul : Matrix.of (fun i j ↦ f (p i) j) * W = c • (1 : Matrix ι ι ℝ)) :
    LinearIndependent ℝ p := by
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmap : ∑ i : ι, a i • f (p i) = 0 := by
    have := congrArg f ha
    simpa [map_sum, map_smul] using this
  have hvecMul : a ᵥ* Matrix.of (fun i j ↦ f (p i) j) = 0 := by
    ext j
    have hcoord := congrFun hmap j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoord
  have hprod : (a ᵥ* Matrix.of (fun i j ↦ f (p i) j)) ᵥ* W = 0 := by
    rw [hvecMul, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, hMul, Matrix.vecMul_smul, Matrix.vecMul_one] at hprod
  intro i
  have hi := congrFun hprod i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc

/-- When `I.const ≠ 0`, a family of points lying on the tight hyperplane `{p | I.evalBQP p = 0}`
is affinely independent if and only if it is linearly independent. -/
theorem affineIndependent_iff_linearIndependent_of_evalBQP_eq_zero {n : ℕ} {I : BQPIneq n}
    (hconst : I.const ≠ 0) {ι : Type*} {p : ι → BQPPoint n}
    (htight : ∀ k, I.evalBQP (p k) = 0) :
    AffineIndependent ℝ p ↔ LinearIndependent ℝ p := by
  classical
  refine ⟨fun haff ↦ ?_, LinearIndependent.affineIndependent ℝ⟩
  rw [linearIndependent_iff']
  intro s w hsum i hi
  have heval : ∀ k, I.evalLinear (p k) = -I.const := by
    intro k
    have hk : I.evalLinear (p k) + I.const = 0 := htight k
    linarith
  have hlin0 : I.evalLinear (∑ k ∈ s, w k • p k) = 0 := by
    rw [hsum, map_zero]
  rw [map_sum] at hlin0
  simp_rw [map_smul, smul_eq_mul, heval, ← Finset.sum_mul] at hlin0
  have hw0 : ∑ k ∈ s, w k = 0 := by
    rcases mul_eq_zero.mp hlin0 with h | h
    · exact h
    · exact absurd (neg_eq_zero.mp h) hconst
  have hwsub : s.weightedVSub p w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 0,
      Finset.weightedVSubOfPoint_apply]
    simpa [vsub_eq_sub] using hsum
  exact haff s w hw0 hwsub i hi

/-! ### 3. Faces, tight vertices, and facets of $\mathrm{BQP}_n$ -/

namespace BQPIneq

/-- The face of $\mathrm{BQP}_n$ induced by `I : BQPIneq n`, consisting of all points in
`bqpPolytope n` at which `I` is tight (`I.evalBQP p = 0`). -/
def faceBQP {n : ℕ} (I : BQPIneq n) : Set (BQPPoint n) :=
  {p ∈ bqpPolytope n | I.evalBQP p = 0}

/-- Definitional formula for `BQPIneq.faceBQP`. -/
theorem faceBQP_def {n : ℕ} (I : BQPIneq n) :
    I.faceBQP = {p ∈ bqpPolytope n | I.evalBQP p = 0} := by rfl

@[simp]
theorem mem_faceBQP_iff {n : ℕ} {I : BQPIneq n} {p : BQPPoint n} :
    p ∈ I.faceBQP ↔ p ∈ bqpPolytope n ∧ I.evalBQP p = 0 := by rfl

/-- Every point of `I.faceBQP` belongs to `bqpPolytope n`. -/
theorem faceBQP_subset_bqpPolytope {n : ℕ} (I : BQPIneq n) : I.faceBQP ⊆ bqpPolytope n :=
  fun _ hp ↦ hp.1

/-- A tight binary lift lies in `I.faceBQP`. -/
theorem bqpLift_mem_faceBQP {n : ℕ} {I : BQPIneq n} {x : Fin n → ℝ}
    (hx : IsBinaryVec x) (htight : I.evalVec x = 0) :
    bqpLift x ∈ I.faceBQP :=
  ⟨bqpLift_mem_bqpPolytope hx, by simpa using htight⟩

/-- Every face `I.faceBQP` is convex. -/
theorem convex_faceBQP {n : ℕ} (I : BQPIneq n) : Convex ℝ I.faceBQP := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_bqpPolytope n hp.1 hq.1 ha hb hab, ?_⟩
  have hp0 : I.evalLinear p = -I.const := by
    have : I.evalLinear p + I.const = 0 := hp.2
    linarith
  have hq0 : I.evalLinear q = -I.const := by
    have : I.evalLinear q + I.const = 0 := hq.2
    linarith
  change I.evalLinear (a • p + b • q) + I.const = 0
  have hb' : b = 1 - a := by linarith
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp0, hq0, hb']
  ring

/-- The set of tight rank-1 binary vertices of `I : BQPIneq n` on $\mathrm{BQP}_n$. -/
def tightVerticesBQP {n : ℕ} (I : BQPIneq n) : Set (BQPPoint n) :=
  {p ∈ bqpVertices n | I.evalBQP p = 0}

/-- Definitional formula for `BQPIneq.tightVerticesBQP`. -/
theorem tightVerticesBQP_def {n : ℕ} (I : BQPIneq n) :
    I.tightVerticesBQP = {p ∈ bqpVertices n | I.evalBQP p = 0} := by rfl

@[simp]
theorem mem_tightVerticesBQP_iff {n : ℕ} {I : BQPIneq n} {p : BQPPoint n} :
    p ∈ I.tightVerticesBQP ↔ p ∈ bqpVertices n ∧ I.evalBQP p = 0 := by rfl

/-- Every tight vertex belongs to `bqpVertices n`. -/
theorem tightVerticesBQP_subset_bqpVertices {n : ℕ} (I : BQPIneq n) :
    I.tightVerticesBQP ⊆ bqpVertices n :=
  fun _ hp ↦ hp.1

/-- Every tight vertex belongs to `I.faceBQP`. -/
theorem tightVerticesBQP_subset_faceBQP {n : ℕ} (I : BQPIneq n) :
    I.tightVerticesBQP ⊆ I.faceBQP := by
  rintro p ⟨hpv, hpe⟩
  rw [mem_bqpVertices_iff] at hpv
  rcases hpv with ⟨x, hx, rfl⟩
  exact ⟨bqpLift_mem_bqpPolytope hx, hpe⟩

/-- A tight binary lift lies in `I.tightVerticesBQP`. -/
theorem bqpLift_mem_tightVerticesBQP {n : ℕ} {I : BQPIneq n} {x : Fin n → ℝ}
    (hx : IsBinaryVec x) (htight : I.evalVec x = 0) :
    bqpLift x ∈ I.tightVerticesBQP :=
  ⟨bqpLift_mem_bqpVertices hx, by simpa using htight⟩

/-- `I.evalLinear = 0` if and only if both `I.lin = 0` and `I.quad = 0`. -/
theorem evalLinear_eq_zero_iff {n : ℕ} {I : BQPIneq n} :
    I.evalLinear = 0 ↔ I.lin = 0 ∧ I.quad = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun q ↦ ?_⟩
    · have hi := congrArg (fun f : BQPPoint n →ₗ[ℝ] ℝ ↦ f (Pi.single i 1, 0)) h
      classical
      simpa [evalLinear_apply, Pi.single_apply] using hi
    · have hq := congrArg (fun f : BQPPoint n →ₗ[ℝ] ℝ ↦ f (0, Pi.single q 1)) h
      classical
      simpa [evalLinear_apply, Pi.single_apply] using hq
  · rintro ⟨hlin, hquad⟩
    refine LinearMap.ext fun p ↦ ?_
    simp [evalLinear_apply, hlin, hquad]

/-- If `I.evalLinear ≠ 0`, then `I ≠ 0`. -/
theorem ne_zero_of_evalLinear_ne_zero {n : ℕ} {I : BQPIneq n} (h : I.evalLinear ≠ 0) : I ≠ 0 := by
  intro h0
  apply h
  subst h0
  rw [evalLinear_eq_zero_iff]
  exact ⟨zero_lin, zero_quad⟩

/-- When `I.evalLinear = 0`, `I.evalBQP` takes the constant value `I.const`. -/
theorem evalBQP_eq_const_of_evalLinear_eq_zero {n : ℕ} {I : BQPIneq n}
    (h : I.evalLinear = 0) (p : BQPPoint n) : I.evalBQP p = I.const := by
  rw [evalBQP_def, (evalLinear_eq_zero_iff.mp h).1, (evalLinear_eq_zero_iff.mp h).2]
  simp

/-- If `I` is tight at some point of $\mathrm{BQP}_n$ and strictly positive at another, then
`I.evalLinear ≠ 0`. -/
theorem evalLinear_ne_zero_of_faceBQP_nonempty_of_exists_pos {n : ℕ} {I : BQPIneq n}
    (hne : I.faceBQP.Nonempty) (hpos : ∃ p ∈ bqpPolytope n, 0 < I.evalBQP p) :
    I.evalLinear ≠ 0 := by
  intro h0
  rcases hne with ⟨p₀, hp₀⟩
  rcases hpos with ⟨p₁, _, hp₁⟩
  have hc0 : I.const = 0 := by
    rw [← evalBQP_eq_const_of_evalLinear_eq_zero h0 p₀]
    exact hp₀.2
  rw [evalBQP_eq_const_of_evalLinear_eq_zero h0 p₁, hc0] at hp₁
  exact lt_irrefl (0 : ℝ) hp₁

/-- Any valid inequality with nonzero linear part is strictly positive at some point of
$\mathrm{BQP}_n$. -/
theorem exists_pos_evalBQP_of_validBQP_of_evalLinear_ne_zero {n : ℕ} {I : BQPIneq n}
    (hval : I.ValidBQP) (hlin : I.evalLinear ≠ 0) :
    ∃ p ∈ bqpPolytope n, 0 < I.evalBQP p := by
  rw [validBQP_def] at hval
  by_contra hnone
  push Not at hnone
  have hzero : ∀ p ∈ bqpPolytope n, I.evalBQP p = 0 :=
    fun p hp ↦ le_antisymm (hnone p hp) (hval p hp)
  exact ne_zero_of_evalLinear_ne_zero hlin (bqpIneq_eq_zero_of_forall_evalBQP_eq_zero hzero)

/-- Any valid inequality with nonzero linear part is strictly positive at some binary vertex. -/
theorem exists_binary_pos_evalVec_of_validBQP_of_evalLinear_ne_zero {n : ℕ} {I : BQPIneq n}
    (hval : I.ValidBQP) (hlin : I.evalLinear ≠ 0) :
    ∃ x : Fin n → ℝ, IsBinaryVec x ∧ 0 < I.evalVec x := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ x : Fin n → ℝ, IsBinaryVec x → I.evalVec x = 0 :=
    fun x hx ↦ le_antisymm (hnone x hx) ((validBQP_iff_forall_binary I).mp hval x hx)
  exact ne_zero_of_evalLinear_ne_zero hlin
    (bqpIneq_eq_zero_of_forall_binary_evalVec_eq_zero hzero)

/-- `I : BQPIneq n` is facet-defining for $\mathrm{BQP}_n$ if it is valid for $\mathrm{BQP}_n$,
its tight face `I.faceBQP` is nonempty, `I` is strictly positive at some point of
$\mathrm{BQP}_n$, and `I.faceBQP` spans an affine subspace of codimension 1 inside
`BQPPoint n`. -/
def IsFacetBQP {n : ℕ} (I : BQPIneq n) : Prop :=
  I.ValidBQP ∧ I.faceBQP.Nonempty ∧ (∃ p ∈ bqpPolytope n, 0 < I.evalBQP p) ∧
    Module.finrank ℝ (affineSpan ℝ I.faceBQP).direction + 1 = Module.finrank ℝ (BQPPoint n)

/-- Definitional unfolding of `BQPIneq.IsFacetBQP`. -/
theorem isFacetBQP_def {n : ℕ} (I : BQPIneq n) :
    I.IsFacetBQP ↔
      I.ValidBQP ∧ I.faceBQP.Nonempty ∧ (∃ p ∈ bqpPolytope n, 0 < I.evalBQP p) ∧
        Module.finrank ℝ (affineSpan ℝ I.faceBQP).direction + 1 = Module.finrank ℝ (BQPPoint n) :=
  by rfl

/-- Characterization of `BQPIneq.IsFacetBQP` using `I.evalLinear ≠ 0`. -/
theorem isFacetBQP_iff {n : ℕ} {I : BQPIneq n} :
    I.IsFacetBQP ↔
      I.ValidBQP ∧ I.evalLinear ≠ 0 ∧ I.faceBQP.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ I.faceBQP).direction + 1 =
          Module.finrank ℝ (BQPPoint n) := by
  refine ⟨fun ⟨hval, hne, hpos, hdim⟩ ↦ ?_, fun ⟨hval, hlin, hne, hdim⟩ ↦ ?_⟩
  · exact ⟨hval, evalLinear_ne_zero_of_faceBQP_nonempty_of_exists_pos hne hpos, hne, hdim⟩
  · exact ⟨hval, hne, exists_pos_evalBQP_of_validBQP_of_evalLinear_ne_zero hval hlin, hdim⟩

namespace IsFacetBQP

theorem validBQP {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) : I.ValidBQP :=
  hI.1

theorem faceBQP_nonempty {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) : I.faceBQP.Nonempty :=
  hI.2.1

theorem exists_pos_evalBQP {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) :
    ∃ p ∈ bqpPolytope n, 0 < I.evalBQP p :=
  hI.2.2.1

theorem finrank_direction_add_one {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) :
    Module.finrank ℝ (affineSpan ℝ I.faceBQP).direction + 1 = Module.finrank ℝ (BQPPoint n) :=
  hI.2.2.2

theorem evalLinear_ne_zero {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) : I.evalLinear ≠ 0 :=
  evalLinear_ne_zero_of_faceBQP_nonempty_of_exists_pos hI.faceBQP_nonempty hI.exists_pos_evalBQP

theorem ne_zero {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) : I ≠ 0 :=
  ne_zero_of_evalLinear_ne_zero hI.evalLinear_ne_zero

theorem pos_dim {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  have hfin : Module.finrank ℝ (BQPPoint 0) = 0 := by
    rw [finrank_bqpPoint]
    simp
  have hdim := hI.finrank_direction_add_one
  omega

end IsFacetBQP

/-- Constant inequalities `(0, 0, c)` are never facet-defining for $\mathrm{BQP}_n$. -/
theorem not_isFacetBQP_const (n : ℕ) (c : ℝ) :
    ¬ (⟨0, 0, c⟩ : BQPIneq n).IsFacetBQP := by
  intro hI
  apply hI.evalLinear_ne_zero
  rw [evalLinear_eq_zero_iff]
  exact ⟨rfl, rfl⟩

/-- The zero inequality is never facet-defining for $\mathrm{BQP}_n$. -/
theorem not_isFacetBQP_zero (n : ℕ) : ¬ (0 : BQPIneq n).IsFacetBQP :=
  not_isFacetBQP_const n 0

end BQPIneq

private lemma direction_affineSpan_faceBQP_le_ker {n : ℕ} (I J : BQPIneq n)
    (hJtight : ∀ p ∈ I.faceBQP, J.evalBQP p = 0) (hne : I.faceBQP.Nonempty) :
    (affineSpan ℝ I.faceBQP).direction ≤ LinearMap.ker J.evalLinear := by
  rcases hne with ⟨p₀, hp₀⟩
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
  rintro v ⟨p, hp, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
  have hp_ev := hJtight p hp
  have hp₀_ev := hJtight p₀ hp₀
  have hsub : J.evalLinear p - J.evalLinear p₀ = J.evalBQP p - J.evalBQP p₀ := by
    have h1 : J.evalBQP p = J.evalLinear p + J.const := rfl
    have h2 : J.evalBQP p₀ = J.evalLinear p₀ + J.const := rfl
    linarith
  rw [hsub, hp_ev, hp₀_ev, sub_self]

private lemma finrank_ker_evalLinear_add_one {n : ℕ} {I : BQPIneq n} (hlin : I.evalLinear ≠ 0) :
    Module.finrank ℝ (LinearMap.ker I.evalLinear) + 1 = Module.finrank ℝ (BQPPoint n) := by
  have hne : ∃ v : BQPPoint n, I.evalLinear v ≠ 0 := by
    by_contra hv
    push Not at hv
    exact hlin (LinearMap.ext hv)
  rcases hne with ⟨v₀, hv₀⟩
  have hrange : LinearMap.range I.evalLinear = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨(r / I.evalLinear v₀) • v₀, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
  have hrk := LinearMap.finrank_range_add_finrank_ker I.evalLinear
  rw [hrange, finrank_top, Module.finrank_self, add_comm] at hrk
  exact hrk

private lemma exists_smul_of_ker_le_ker {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hker : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ μ : ℝ, g = μ • f := by
  have hne : ∃ v₀ : E, f v₀ ≠ 0 := by
    by_contra hv
    push Not at hv
    exact hf (LinearMap.ext hv)
  rcases hne with ⟨v₀, hv₀⟩
  refine ⟨g v₀ / f v₀, LinearMap.ext fun v ↦ ?_⟩
  have hmem : v - (f v / f v₀) • v₀ ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀, sub_self]
  have hg := LinearMap.mem_ker.mp (hker hmem)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hg
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hg]
  ring

/-- For any facet-defining inequality `I`, the direction of `affineSpan ℝ I.faceBQP` equals
`LinearMap.ker I.evalLinear`. -/
theorem BQPIneq.IsFacetBQP.ker_evalLinear_eq {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) :
    LinearMap.ker I.evalLinear = (affineSpan ℝ I.faceBQP).direction := by
  have hle : (affineSpan ℝ I.faceBQP).direction ≤ LinearMap.ker I.evalLinear :=
    direction_affineSpan_faceBQP_le_ker I I (fun _ hp ↦ hp.2) hI.faceBQP_nonempty
  have hdim1 := hI.finrank_direction_add_one
  have hdim2 := finrank_ker_evalLinear_add_one hI.evalLinear_ne_zero
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (Nat.add_right_cancel (hdim1.trans hdim2.symm))).symm

/-- For any facet-defining inequality `I`, the affine span of `I.faceBQP` is the tight
hyperplane `{p | I.evalBQP p = 0}`. -/
theorem BQPIneq.IsFacetBQP.mem_affineSpan_faceBQP_iff {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP)
    (p : BQPPoint n) : p ∈ affineSpan ℝ I.faceBQP ↔ I.evalBQP p = 0 := by
  rcases hI.faceBQP_nonempty with ⟨p₀, hp₀⟩
  have hp₀span : p₀ ∈ affineSpan ℝ I.faceBQP := subset_affineSpan ℝ I.faceBQP hp₀
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀span p, ← hI.ker_evalLinear_eq,
    LinearMap.mem_ker, vsub_eq_sub, map_sub]
  have hsub : I.evalLinear p - I.evalLinear p₀ = I.evalBQP p - I.evalBQP p₀ := by
    have h1 : I.evalBQP p = I.evalLinear p + I.const := rfl
    have h2 : I.evalBQP p₀ = I.evalLinear p₀ + I.const := rfl
    linarith
  rw [hsub, hp₀.2, sub_zero]

/-- Positive scalar multiples of a facet-defining inequality are facet-defining. -/
theorem BQPIneq.IsFacetBQP.smul {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP) {c : ℝ}
    (hc : 0 < c) : (c • I).IsFacetBQP := by
  have hface : (c • I).faceBQP = I.faceBQP := by
    ext p
    simp [BQPIneq.mem_faceBQP_iff, BQPIneq.evalBQP_smul, hc.ne']
  refine ⟨hI.validBQP.smul hc.le, ?_, ?_, ?_⟩
  · rw [hface]
    exact hI.faceBQP_nonempty
  · rcases hI.exists_pos_evalBQP with ⟨p, hp, hpos⟩
    exact ⟨p, hp, by rw [BQPIneq.evalBQP_smul]; exact mul_pos hc hpos⟩
  · rw [hface]
    exact hI.finrank_direction_add_one

/-- Sufficient criterion for `I : BQPIneq n` with nonzero linear part to be a facet of
$\mathrm{BQP}_n$: it suffices to exhibit $n + \binom{n}{2}$ affinely independent tight binary
vertices. -/
theorem isFacetBQP_of_evalLinear_ne_zero_of_affineIndependent_tight {n : ℕ} {I : BQPIneq n}
    (hval : I.ValidBQP) (hlin : I.evalLinear ≠ 0) {m : ℕ} (hm : m = n + n.choose 2)
    (v : Fin m → Fin n → ℝ) (hbin : ∀ k, IsBinaryVec (v k)) (htight : ∀ k, I.evalVec (v k) = 0)
    (hind : AffineIndependent ℝ (fun k ↦ bqpLift (v k))) :
    I.IsFacetBQP := by
  have hn0 : 0 < n := by
    by_contra hn
    have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst h0
    apply hlin
    refine LinearMap.ext fun p ↦ ?_
    have h1 : p.1 = 0 := Subsingleton.elim _ _
    have h2 : p.2 = 0 := funext fun q ↦ q.fst.elim0
    simp [BQPIneq.evalLinear_apply, h1, h2]
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hne : I.faceBQP.Nonempty :=
    ⟨bqpLift (v ⟨0, hm_pos⟩), I.bqpLift_mem_faceBQP (hbin _) (htight _)⟩
  have hpos := BQPIneq.exists_pos_evalBQP_of_validBQP_of_evalLinear_ne_zero hval hlin
  refine ⟨hval, hne, hpos, le_antisymm ?_ ?_⟩
  · have hle := direction_affineSpan_faceBQP_le_ker I I (fun _ hp ↦ hp.2) hne
    have hdim := finrank_ker_evalLinear_add_one hlin
    have hmono := Submodule.finrank_mono hle
    exact (Nat.add_le_add_right hmono 1).trans_eq hdim
  · have hsub : Set.range (fun k ↦ bqpLift (v k)) ⊆ I.faceBQP := by
      rintro _ ⟨k, rfl⟩
      exact I.bqpLift_mem_faceBQP (hbin k) (htight k)
    have hdir :
        (affineSpan ℝ (Set.range (fun k ↦ bqpLift (v k)))).direction ≤
          (affineSpan ℝ I.faceBQP).direction :=
      AffineSubspace.direction_le (affineSpan_mono ℝ hsub)
    have hmono := Submodule.finrank_mono hdir
    rw [direction_affineSpan] at hmono
    have hind_dim := hind.finrank_vectorSpan_add_one
    rw [Fintype.card_fin] at hind_dim
    have hbqp := finrank_bqpPoint n
    exact (hbqp.trans (hm.symm.trans hind_dim.symm)).trans_le (Nat.add_le_add_right hmono 1)

/-- Sufficient criterion for `I : BQPIneq n` ($n \ge 1$) to be a facet of $\mathrm{BQP}_n$:
validity, strict positivity at some binary vector, and $n + \binom{n}{2}$ affinely independent
tight binary vertices. -/
theorem isFacetBQP_of_affineIndependent_tight {n : ℕ} (hn : 0 < n) {I : BQPIneq n}
    (hval : I.ValidBQP) (hstrict : ∃ x : Fin n → ℝ, IsBinaryVec x ∧ 0 < I.evalVec x)
    {m : ℕ} (hm : m = n + n.choose 2) (v : Fin m → Fin n → ℝ)
    (hbin : ∀ k, IsBinaryVec (v k)) (htight : ∀ k, I.evalVec (v k) = 0)
    (hind : AffineIndependent ℝ (fun k ↦ bqpLift (v k))) :
    I.IsFacetBQP := by
  have hm_pos : 0 < m := by omega
  have hne : I.faceBQP.Nonempty :=
    ⟨bqpLift (v ⟨0, hm_pos⟩), I.bqpLift_mem_faceBQP (hbin _) (htight _)⟩
  rcases hstrict with ⟨x, hx, hxpos⟩
  have hpos : ∃ p ∈ bqpPolytope n, 0 < I.evalBQP p :=
    ⟨bqpLift x, bqpLift_mem_bqpPolytope hx, by simpa using hxpos⟩
  have hlin := BQPIneq.evalLinear_ne_zero_of_faceBQP_nonempty_of_exists_pos hne hpos
  exact isFacetBQP_of_evalLinear_ne_zero_of_affineIndependent_tight
    hval hlin hm v hbin htight hind

/-- Matrix-right-inverse facet criterion over `ℝ`: if `n > 0`, `I` is valid and strictly positive
on some binary vector, and `m = n + n.choose 2` tight binary vertices map under a linear map
`f : BQPPoint n →ₗ[ℝ] (κ → ℝ)` to rows of a matrix `M` satisfying `M * W = c • 1` with `c ≠ 0`,
then `I` is facet-defining for $\mathrm{BQP}_n$. -/
theorem isFacetBQP_of_map_mul_eq_smul_one {n : ℕ} (hn : 0 < n) {I : BQPIneq n}
    (hval : I.ValidBQP) (hstrict : ∃ x : Fin n → ℝ, IsBinaryVec x ∧ 0 < I.evalVec x)
    {m : ℕ} (hm : m = n + n.choose 2) (v : Fin m → Fin n → ℝ)
    (hbin : ∀ k, IsBinaryVec (v k)) (htight : ∀ k, I.evalVec (v k) = 0)
    {κ : Type*} [Fintype κ] (f : BQPPoint n →ₗ[ℝ] (κ → ℝ)) (W : Matrix κ (Fin m) ℝ)
    (c : ℝ) (hc : c ≠ 0)
    (hMul : Matrix.of (fun k j ↦ f (bqpLift (v k)) j) * W = c • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    I.IsFacetBQP := by
  have hlin : LinearIndependent ℝ (fun k ↦ bqpLift (v k)) :=
    linearIndependent_of_map_mul_eq_smul_one f (fun k ↦ bqpLift (v k)) W c hc hMul
  exact isFacetBQP_of_affineIndependent_tight hn hval hstrict hm v hbin htight
    (LinearIndependent.affineIndependent ℝ hlin)

/-- Integer-matrix facet criterion: if `A : Matrix (Fin m) κ ℤ` agrees with `f (bqpLift (v k))`
after casting to `ℝ` and `A * W = c • 1` over `ℤ` with `c ≠ 0`, then `I` is facet-defining for
$\mathrm{BQP}_n$. -/
theorem isFacetBQP_of_int_matrix_mul_eq_smul_one {n : ℕ} (hn : 0 < n) {I : BQPIneq n}
    (hval : I.ValidBQP) (hstrict : ∃ x : Fin n → ℝ, IsBinaryVec x ∧ 0 < I.evalVec x)
    {m : ℕ} (hm : m = n + n.choose 2) (v : Fin m → Fin n → ℝ)
    (hbin : ∀ k, IsBinaryVec (v k)) (htight : ∀ k, I.evalVec (v k) = 0)
    {κ : Type*} [Fintype κ] (f : BQPPoint n →ₗ[ℝ] (κ → ℝ))
    (A : Matrix (Fin m) κ ℤ) (W : Matrix κ (Fin m) ℤ) (c : ℤ) (hc : c ≠ 0)
    (hA : ∀ k j, f (bqpLift (v k)) j = (A k j : ℝ))
    (hMul : A * W = c • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    I.IsFacetBQP := by
  have hMulR :
      Matrix.of (fun k j ↦ f (bqpLift (v k)) j) * W.map (Int.cast : ℤ → ℝ) =
        (c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have heq :
        Matrix.of (fun k j ↦ f (bqpLift (v k)) j) = A.map (Int.castRingHom ℝ) := by
      ext k j
      exact hA k j
    have hW : W.map (Int.cast : ℤ → ℝ) = W.map (Int.castRingHom ℝ) := rfl
    rw [heq, hW, ← Matrix.map_mul, hMul]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  exact isFacetBQP_of_map_mul_eq_smul_one hn hval hstrict hm v hbin htight f
    (W.map (Int.cast : ℤ → ℝ)) (c : ℝ) (Int.cast_ne_zero.mpr hc) hMulR

/-- Direct `ℤ`-vertex matrix facet criterion using `bqpCoordsInt` and `bqpPointEquiv n`: checking
`(Matrix.of fun k j ↦ bqpCoordsInt (v k) j) * W = c • 1` over `ℤ` (typically by `decide`)
immediately certifies `I.IsFacetBQP`. -/
theorem isFacetBQP_of_bqpCoordsInt_mul_eq_smul_one {n : ℕ} (hn : 0 < n) {I : BQPIneq n}
    (hval : I.ValidBQP) (hstrict : ∃ x : Fin n → ℝ, IsBinaryVec x ∧ 0 < I.evalVec x)
    {m : ℕ} (hm : m = n + n.choose 2) (v : Fin m → Fin n → ℤ)
    (hbin : ∀ k, IsBinaryVec (fun i ↦ (v k i : ℝ)))
    (htight : ∀ k, I.evalVec (fun i ↦ (v k i : ℝ)) = 0)
    (W : Matrix (Fin (n + n.choose 2)) (Fin m) ℤ) (c : ℤ) (hc : c ≠ 0)
    (hMul : Matrix.of (fun k j ↦ bqpCoordsInt (v k) j) * W = c • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    I.IsFacetBQP :=
  isFacetBQP_of_int_matrix_mul_eq_smul_one hn hval hstrict hm (fun k i ↦ (v k i : ℝ)) hbin htight
    (bqpPointEquiv n).toLinearMap (Matrix.of fun k j ↦ bqpCoordsInt (v k) j) W c hc
    (fun k j ↦ bqpPointEquiv_bqpLift_intCast (v k) j) hMul

/-- Real-matrix facet criterion specialized to `bqpPointEquiv n`. -/
theorem isFacetBQP_of_bqpPointEquiv_mul_eq_smul_one {n : ℕ} (hn : 0 < n) {I : BQPIneq n}
    (hval : I.ValidBQP) (hstrict : ∃ x : Fin n → ℝ, IsBinaryVec x ∧ 0 < I.evalVec x)
    {m : ℕ} (hm : m = n + n.choose 2) (v : Fin m → Fin n → ℝ)
    (hbin : ∀ k, IsBinaryVec (v k)) (htight : ∀ k, I.evalVec (v k) = 0)
    (W : Matrix (Fin (n + n.choose 2)) (Fin m) ℝ) (c : ℝ) (hc : c ≠ 0)
    (hMul :
      Matrix.of (fun k j ↦ bqpPointEquiv n (bqpLift (v k)) j) * W =
        c • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    I.IsFacetBQP :=
  isFacetBQP_of_map_mul_eq_smul_one hn hval hstrict hm v hbin htight
    (bqpPointEquiv n).toLinearMap W c hc hMul

/-! ### 4. Uniqueness up to positive scaling and conic extremality of facets -/

namespace BQPIneq

/-- Uniqueness of facet-defining inequalities up to nonnegative scaling: if `I` is facet-defining
for $\mathrm{BQP}_n$ and `J` is valid for $\mathrm{BQP}_n$ and tight on the entire face
`I.faceBQP`, then `J = μ • I` for some `μ ≥ 0`. -/
theorem IsFacetBQP.eq_smul_of_validBQP_of_face_subset {n : ℕ} {I J : BQPIneq n}
    (hI : I.IsFacetBQP) (hJval : J.ValidBQP) (hJtight : ∀ p ∈ I.faceBQP, J.evalBQP p = 0) :
    ∃ μ : ℝ, 0 ≤ μ ∧ J = μ • I := by
  have hker : LinearMap.ker I.evalLinear ≤ LinearMap.ker J.evalLinear := by
    rw [hI.ker_evalLinear_eq]
    exact direction_affineSpan_faceBQP_le_ker I J hJtight hI.faceBQP_nonempty
  rcases exists_smul_of_ker_le_ker hI.evalLinear_ne_zero hker with ⟨μ, hμ⟩
  have hlin : J.lin = μ • I.lin := by
    ext i
    have hi := congrArg (fun f : BQPPoint n →ₗ[ℝ] ℝ ↦ f (Pi.single i 1, 0)) hμ
    classical
    simpa [evalLinear_apply, Pi.single_apply] using hi
  have hquad : J.quad = μ • I.quad := by
    ext q
    have hq := congrArg (fun f : BQPPoint n →ₗ[ℝ] ℝ ↦ f (0, Pi.single q 1)) hμ
    classical
    simpa [evalLinear_apply, Pi.single_apply] using hq
  rcases hI.faceBQP_nonempty with ⟨p₀, hp₀⟩
  have hconst : J.const = μ * I.const := by
    have hJ0 : J.evalLinear p₀ + J.const = 0 := hJtight p₀ hp₀
    have hI0 : I.evalLinear p₀ = -I.const := by
      have : I.evalLinear p₀ + I.const = 0 := hp₀.2
      linarith
    have hlin0 : J.evalLinear p₀ = μ * I.evalLinear p₀ := by
      simpa [LinearMap.smul_apply, smul_eq_mul] using
        congrArg (fun f : BQPPoint n →ₗ[ℝ] ℝ ↦ f p₀) hμ
    rw [hI0] at hlin0
    linarith
  have hJeq : J = μ • I := by
    ext i
    · exact congrFun hlin i
    · exact congrFun hquad i
    · exact hconst
  rcases hI.exists_pos_evalBQP with ⟨p₁, hp₁, hpos₁⟩
  rw [validBQP_def] at hJval
  have hJ1 : 0 ≤ J.evalBQP p₁ := hJval p₁ hp₁
  rw [hJeq, evalBQP_smul] at hJ1
  have hμnonneg : 0 ≤ μ := nonneg_of_mul_nonneg_left hJ1 hpos₁
  exact ⟨μ, hμnonneg, hJeq⟩

/-- Positive-scaling uniqueness for nonzero valid inequalities tight on a facet `I.faceBQP`: if
`J ≠ 0`, then `J = μ • I` with `0 < μ`. -/
theorem IsFacetBQP.eq_smul_pos_of_validBQP_of_face_subset {n : ℕ} {I J : BQPIneq n}
    (hI : I.IsFacetBQP) (hJval : J.ValidBQP) (hJne : J ≠ 0)
    (hJtight : ∀ p ∈ I.faceBQP, J.evalBQP p = 0) :
    ∃ μ : ℝ, 0 < μ ∧ J = μ • I := by
  rcases hI.eq_smul_of_validBQP_of_face_subset hJval hJtight with ⟨μ, hμ0, hJeq⟩
  refine ⟨μ, lt_of_le_of_ne hμ0 ?_, hJeq⟩
  intro h0
  apply hJne
  rw [hJeq, ← h0, zero_smul]

private lemma evalLinear_eq_sum_of_conic {n k : ℕ} {I : BQPIneq n} {lam : Fin k → ℝ}
    {J : Fin k → BQPIneq n} (hlin : ∑ i, lam i • (J i).lin = I.lin)
    (hquad : ∑ i, lam i • (J i).quad = I.quad) :
    I.evalLinear = ∑ i : Fin k, lam i • (J i).evalLinear := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [evalLinear_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hq :
      ∑ q : PairIdx n, I.quad q * p.2 q =
        ∑ i : Fin k, lam i * (∑ q : PairIdx n, (J i).quad q * p.2 q) := by
    rw [← hquad]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
  have hl :
      ∑ r : Fin n, I.lin r * p.1 r =
        ∑ i : Fin k, lam i * (∑ r : Fin n, (J i).lin r * p.1 r) := by
    rw [← hlin]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
  rw [hq, hl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every conic representation of a facet-defining inequality `I` by valid inequalities has zero
constant slack and every positively weighted term is a nonnegative multiple of `I`. -/
theorem IsFacetBQP.sum_const_eq_of_isConicImpliedBy {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP)
    {F : Set (BQPIneq n)} (hF : ∀ K ∈ F, K.ValidBQP) {k : ℕ} {lam : Fin k → ℝ}
    {J : Fin k → BQPIneq n} (hlam : ∀ i, 0 ≤ lam i) (hJ : ∀ i, J i ∈ F)
    (hlin : ∑ i, lam i • (J i).lin = I.lin) (hquad : ∑ i, lam i • (J i).quad = I.quad)
    (hconst : ∑ i, lam i * (J i).const ≤ I.const) :
    ∑ i, lam i * (J i).const = I.const ∧
      ∀ i, 0 < lam i → ∃ ν : ℝ, 0 ≤ ν ∧ J i = ν • I := by
  have heval_sum : ∀ p : BQPPoint n,
      ∑ i : Fin k, lam i * (J i).evalBQP p =
        I.evalLinear p + ∑ i : Fin k, lam i * (J i).const := by
    intro p
    have hfl :=
      congrArg (fun f : BQPPoint n →ₗ[ℝ] ℝ ↦ f p) (evalLinear_eq_sum_of_conic hlin hquad)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hfl
    rw [hfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change lam i * ((J i).evalLinear p + (J i).const) = _
    ring
  have hJval : ∀ i p, p ∈ bqpPolytope n → 0 ≤ (J i).evalBQP p := fun i ↦ by
    have hv := hF (J i) (hJ i)
    rw [validBQP_def] at hv
    exact hv
  rcases hI.faceBQP_nonempty with ⟨p₀, hp₀⟩
  have hsum_nonneg : ∀ p ∈ I.faceBQP, 0 ≤ ∑ i : Fin k, lam i * (J i).evalBQP p := by
    intro p hp
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (hJval i p hp.1)
  have hsum_le : ∀ p ∈ I.faceBQP, ∑ i : Fin k, lam i * (J i).evalBQP p ≤ 0 := by
    intro p hp
    rw [heval_sum p]
    have hp0 : I.evalLinear p + I.const = 0 := hp.2
    linarith
  have hconst_eq : ∑ i : Fin k, lam i * (J i).const = I.const := by
    have h0 := hsum_nonneg p₀ hp₀
    rw [heval_sum p₀] at h0
    have hp0 : I.evalLinear p₀ + I.const = 0 := hp₀.2
    linarith
  refine ⟨hconst_eq, fun i₀ hi₀ ↦ ?_⟩
  have htight_i₀ : ∀ p ∈ I.faceBQP, (J i₀).evalBQP p = 0 := by
    intro p hp
    have hsum0 : ∑ i : Fin k, lam i * (J i).evalBQP p = 0 :=
      le_antisymm (hsum_le p hp) (hsum_nonneg p hp)
    have hterm0 : lam i₀ * (J i₀).evalBQP p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hlam i) (hJval i p hp.1)).mp hsum0 i₀ (Finset.mem_univ i₀)
    exact (mul_eq_zero.mp hterm0).resolve_left hi₀.ne'
  exact hI.eq_smul_of_validBQP_of_face_subset (hF (J i₀) (hJ i₀)) htight_i₀

/-- Conic extremality of facets: if a facet-defining inequality `I` of $\mathrm{BQP}_n$ is
conically implied by a family `F` of valid inequalities, then `F` already contains a positive
scalar multiple of `I` (equivalently `I = μ • J` for some `J ∈ F` and `μ > 0`). -/
theorem IsFacetBQP.exists_smul_of_isConicImpliedBy {n : ℕ} {I : BQPIneq n} (hI : I.IsFacetBQP)
    {F : Set (BQPIneq n)} (hF : ∀ J ∈ F, J.ValidBQP) (himp : IsConicImpliedBy F I) :
    ∃ J ∈ F, ∃ μ : ℝ, 0 < μ ∧ I = μ • J := by
  rw [isConicImpliedBy_def] at himp
  rcases himp with ⟨k, lam, J, hlam, hJ, hlin, hquad, hconst⟩
  have hfl := evalLinear_eq_sum_of_conic hlin hquad
  have hex : ∃ i₀ : Fin k, lam i₀ • (J i₀).evalLinear ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hI.evalLinear_ne_zero
    rw [hfl]
    exact Finset.sum_eq_zero fun i _ ↦ hnone i
  rcases hex with ⟨i₀, hi₀⟩
  have hlam_pos : 0 < lam i₀ := by
    refine lt_of_le_of_ne (hlam i₀) fun h0 ↦ hi₀ ?_
    rw [← h0, zero_smul]
  have hJi₀_lin : (J i₀).evalLinear ≠ 0 := by
    intro h0
    apply hi₀
    rw [h0, smul_zero]
  have hactive :=
    (hI.sum_const_eq_of_isConicImpliedBy hF hlam hJ hlin hquad hconst).2 i₀ hlam_pos
  rcases hactive with ⟨ν, hν0, hJeq⟩
  have hν_pos : 0 < ν := by
    refine lt_of_le_of_ne hν0 fun h0 ↦ hJi₀_lin ?_
    have hJ0 : J i₀ = 0 := by rw [hJeq, ← h0, zero_smul]
    rw [hJ0, evalLinear_eq_zero_iff]
    exact ⟨zero_lin, zero_quad⟩
  refine ⟨J i₀, hJ i₀, ν⁻¹, inv_pos.mpr hν_pos, ?_⟩
  rw [hJeq, smul_smul, inv_mul_cancel₀ hν_pos.ne', one_smul]

end BQPIneq

end PaperLib.Optimization.BooleanQuadric

end
