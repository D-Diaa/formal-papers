module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boolean Quadric and Quadratic Programming Box Polytopes

Foundational definitions and algebraic API for the Boolean Quadric Polytope $\mathrm{BQP}_n$,
the Quadratic Programming Box polytope $\mathrm{QPB}_n$, linear inequalities on the lifted
quadric space, validity predicates, coefficient norms, cut violations/depths, and conic
implication/closure.

## Main definitions

- **Index type & lifted ambient spaces**: `PaperLib.Optimization.BooleanQuadric.PairIdx`,
  `PaperLib.Optimization.BooleanQuadric.BQPPoint`,
  `PaperLib.Optimization.BooleanQuadric.QPBPoint`.
- **Rank-1 lifts, projection, and polytopes**: `PaperLib.Optimization.BooleanQuadric.bqpLift`,
  `PaperLib.Optimization.BooleanQuadric.qpbLift`,
  `PaperLib.Optimization.BooleanQuadric.qpbToBQP`,
  `PaperLib.Optimization.BooleanQuadric.IsBinaryVec`,
  `PaperLib.Optimization.BooleanQuadric.bqpVertices`,
  `PaperLib.Optimization.BooleanQuadric.bqpPolytope`,
  `PaperLib.Optimization.BooleanQuadric.qpbGen`,
  `PaperLib.Optimization.BooleanQuadric.qpbPolytope`.
- **Linear inequalities (`BQPIneq`)**: `PaperLib.Optimization.BooleanQuadric.BQPIneq`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.evalLinear`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.evalBQP`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.evalQPB`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.evalVec`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.ValidBQP`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.ValidQPB`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.coeffNormSq`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.coeffNorm`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.cutViolation`,
  `PaperLib.Optimization.BooleanQuadric.BQPIneq.cutDepth`.
- **Conic implication and conic closure**:
  `PaperLib.Optimization.BooleanQuadric.IsConicImpliedBy`,
  `PaperLib.Optimization.BooleanQuadric.IsTwoConicImpliedBy`,
  `PaperLib.Optimization.BooleanQuadric.conicClosure`.

## Main results

- `PaperLib.Optimization.BooleanQuadric.card_pairIdx`,
  `PaperLib.Optimization.BooleanQuadric.finrank_bqpPoint`: dimension of the lifted BQP space.
- `PaperLib.Optimization.BooleanQuadric.convex_bqpPolytope`,
  `PaperLib.Optimization.BooleanQuadric.convex_qpbPolytope`,
  `PaperLib.Optimization.BooleanQuadric.isSymm_of_mem_qpbPolytope`,
  `PaperLib.Optimization.BooleanQuadric.fst_mem_Icc_of_mem_qpbPolytope`,
  `PaperLib.Optimization.BooleanQuadric.snd_mem_Icc_of_mem_qpbPolytope`,
  `PaperLib.Optimization.BooleanQuadric.diag_le_fst_of_mem_qpbPolytope`: convexity and basic
  structural bounds on $\mathrm{BQP}_n$ and $\mathrm{QPB}_n$.
- `PaperLib.Optimization.BooleanQuadric.validBQP_iff_forall_binary`,
  `PaperLib.Optimization.BooleanQuadric.validQPB_iff_forall_box`,
  `PaperLib.Optimization.BooleanQuadric.validBQP_of_validQPB`: generator characterizations of
  validity on $\mathrm{BQP}_n$ and $\mathrm{QPB}_n$.
- `PaperLib.Optimization.BooleanQuadric.IsTwoConicImpliedBy.isConicImpliedBy`,
  `PaperLib.Optimization.BooleanQuadric.IsConicImpliedBy.evalBQP_nonneg`,
  `PaperLib.Optimization.BooleanQuadric.conicClosure_antitone`,
  `PaperLib.Optimization.BooleanQuadric.conicClosure_eq_of_subset_of_isConicImpliedBy`: conic
  implication and closure invariance.

## References

- M. Padberg, *The boolean quadric polytope: Some characteristics, facets and relatives*,
  Mathematical Programming 45 (1989), 139–172, `doi:10.1007/bf01589101`.
- S. Burer and A. N. Letchford, *On Nonconvex Quadratic Programming with Box Constraints*,
  SIAM Journal on Optimization 20 (2009), 1073–1089, `doi:10.1137/080729529`.
- C. De Simone, *The cut polytope and the Boolean quadric polytope*, Discrete Mathematics 79
  (1990), 71–75, `doi:10.1016/0012-365x(90)90056-n`.
- M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer, 1997,
  `doi:10.1007/978-3-642-04295-9`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
-/

public section

namespace PaperLib.Optimization.BooleanQuadric

/-! ### 1. Index type and lifted ambient spaces -/

/-- Strictly ordered index pair `(i, j)` in `Fin n × Fin n` with `i < j`. -/
@[ext]
structure PairIdx (n : ℕ) where
  /-- Smaller coordinate index `i`. -/
  fst : Fin n
  /-- Larger coordinate index `j`. -/
  snd : Fin n
  /-- Strict ordering `i < j`. -/
  lt : fst < snd
  deriving DecidableEq

/-- Canonical equivalence between `PairIdx n` and `{p : Fin n × Fin n // p.1 < p.2}`. -/
@[expose] def pairIdxEquivSubtype (n : ℕ) : PairIdx n ≃ {p : Fin n × Fin n // p.1 < p.2} where
  toFun q := ⟨(q.fst, q.snd), q.lt⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePairIdx (n : ℕ) : Fintype (PairIdx n) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.1 < p.2} (pairIdxEquivSubtype n).symm

/-- There are $\binom{n}{2}$ strictly ordered index pairs in `PairIdx n`. -/
theorem card_pairIdx (n : ℕ) : Fintype.card (PairIdx n) = n.choose 2 := by
  rw [Fintype.card_congr (pairIdxEquivSubtype n), Fintype.card_subtype]
  simpa using Fintype.card_product_filter_lt (α := Fin n)

/-- Ambient vector space of the Boolean Quadric Polytope $\mathrm{BQP}_n$, pairing linear
variables `x : Fin n → ℝ` with strictly upper-triangular bilinear variables `y : PairIdx n → ℝ`. -/
abbrev BQPPoint (n : ℕ) := (Fin n → ℝ) × (PairIdx n → ℝ)

/-- Ambient vector space of the Quadratic Programming Box polytope $\mathrm{QPB}_n$, pairing
linear variables `x : Fin n → ℝ` with a full matrix `X : Matrix (Fin n) (Fin n) ℝ`. -/
abbrev QPBPoint (n : ℕ) := (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ

/-- The real vector-space dimension of `BQPPoint n` is $n + \binom{n}{2}$. -/
theorem finrank_bqpPoint (n : ℕ) : Module.finrank ℝ (BQPPoint n) = n + n.choose 2 := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, card_pairIdx]

/-! ### 2. Rank-1 lifts, projection, and polytopes $\mathrm{BQP}_n$ and $\mathrm{QPB}_n$ -/

/-- The rank-1 Boolean quadric lift mapping `x : Fin n → ℝ` to `(x, fun (i, j) ↦ x i * x j)`. -/
@[expose] def bqpLift {n : ℕ} (x : Fin n → ℝ) : BQPPoint n :=
  (x, fun p ↦ x p.fst * x p.snd)

@[simp]
theorem bqpLift_fst {n : ℕ} (x : Fin n → ℝ) : (bqpLift x).1 = x := rfl

@[simp]
theorem bqpLift_snd {n : ℕ} (x : Fin n → ℝ) (p : PairIdx n) :
    (bqpLift x).2 p = x p.fst * x p.snd := rfl

/-- The rank-1 matrix lift mapping `x : Fin n → ℝ` to `(x, x xᵀ)`. -/
@[expose] def qpbLift {n : ℕ} (x : Fin n → ℝ) : QPBPoint n :=
  (x, Matrix.vecMulVec x x)

@[simp]
theorem qpbLift_fst {n : ℕ} (x : Fin n → ℝ) : (qpbLift x).1 = x := rfl

@[simp]
theorem qpbLift_snd {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    (qpbLift x).2 i j = x i * x j := rfl

/-- The matrix component of `qpbLift x` is symmetric. -/
theorem isSymm_qpbLift_snd {n : ℕ} (x : Fin n → ℝ) : (qpbLift x).2.IsSymm := by
  ext i j
  exact mul_comm (x j) (x i)

/-- Linear projection from `QPBPoint n` to `BQPPoint n` extracting the linear vector and the
strictly upper-triangular entries of the matrix. -/
@[expose] def qpbToBQP (n : ℕ) : QPBPoint n →ₗ[ℝ] BQPPoint n where
  toFun p := (p.1, fun q ↦ p.2 q.fst q.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem qpbToBQP_apply_fst {n : ℕ} (p : QPBPoint n) : (qpbToBQP n p).1 = p.1 := rfl

@[simp]
theorem qpbToBQP_apply_snd {n : ℕ} (p : QPBPoint n) (q : PairIdx n) :
    (qpbToBQP n p).2 q = p.2 q.fst q.snd := rfl

@[simp]
theorem qpbToBQP_qpbLift {n : ℕ} (x : Fin n → ℝ) : qpbToBQP n (qpbLift x) = bqpLift x := rfl

/-- Predicate stating that every coordinate of `x : Fin n → ℝ` lies in `{0, 1}`. -/
def IsBinaryVec {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

/-- Definitional unfolding of `IsBinaryVec`. -/
theorem isBinaryVec_def {n : ℕ} (x : Fin n → ℝ) :
    IsBinaryVec x = ∀ i, x i = 0 ∨ x i = 1 := by rfl

/-- Every coordinate of a binary vector lies in `[0, 1]`. -/
theorem IsBinaryVec.mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) (i : Fin n) :
    x i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx i with h | h <;> rw [h] <;> norm_num

/-- Every coordinate of a binary vector is nonnegative. -/
theorem IsBinaryVec.nonneg {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) (i : Fin n) :
    0 ≤ x i :=
  (hx.mem_Icc i).1

/-- Every coordinate of a binary vector is at most `1`. -/
theorem IsBinaryVec.le_one {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) (i : Fin n) :
    x i ≤ 1 :=
  (hx.mem_Icc i).2

/-- Every coordinate of a binary vector is idempotent: `(x i) ^ 2 = x i`. -/
theorem IsBinaryVec.sq_eq {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) (i : Fin n) :
    x i ^ 2 = x i := by
  rcases hx i with h | h <;> rw [h] <;> norm_num

/-- Indicator vector of a Boolean assignment is binary. -/
theorem isBinaryVec_of_bool {n : ℕ} (b : Fin n → Bool) :
    IsBinaryVec (fun i ↦ if b i then (1 : ℝ) else 0) := by
  intro i
  cases b i <;> simp

/-- The set of rank-1 binary lifts generating $\mathrm{BQP}_n$. -/
def bqpVertices (n : ℕ) : Set (BQPPoint n) :=
  {p | ∃ x : Fin n → ℝ, IsBinaryVec x ∧ p = bqpLift x}

/-- Definitional formula for `bqpVertices`. -/
theorem bqpVertices_def (n : ℕ) :
    bqpVertices n = {p | ∃ x : Fin n → ℝ, IsBinaryVec x ∧ p = bqpLift x} := by rfl

/-- Membership characterization for `bqpVertices`. -/
theorem mem_bqpVertices_iff {n : ℕ} {p : BQPPoint n} :
    p ∈ bqpVertices n ↔ ∃ x : Fin n → ℝ, IsBinaryVec x ∧ p = bqpLift x := by rfl

/-- The Boolean Quadric Polytope $\mathrm{BQP}_n = \mathrm{conv}(\mathrm{bqpVertices}_n)$. -/
def bqpPolytope (n : ℕ) : Set (BQPPoint n) :=
  convexHull ℝ (bqpVertices n)

/-- Definitional formula for `bqpPolytope`. -/
theorem bqpPolytope_def (n : ℕ) :
    bqpPolytope n = convexHull ℝ (bqpVertices n) := by rfl

/-- The generating set of rank-1 box lifts `{(x, x xᵀ) | x ∈ [0, 1]^n}` for $\mathrm{QPB}_n$. -/
def qpbGen (n : ℕ) : Set (QPBPoint n) :=
  {p | ∃ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ p = qpbLift x}

/-- Definitional formula for `qpbGen`. -/
theorem qpbGen_def (n : ℕ) :
    qpbGen n = {p | ∃ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ p = qpbLift x} := by rfl

/-- Membership characterization for `qpbGen`. -/
theorem mem_qpbGen_iff {n : ℕ} {p : QPBPoint n} :
    p ∈ qpbGen n ↔ ∃ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ p = qpbLift x := by rfl

/-- The Quadratic Programming Box polytope $\mathrm{QPB}_n = \mathrm{conv}(\mathrm{qpbGen}_n)$. -/
def qpbPolytope (n : ℕ) : Set (QPBPoint n) :=
  convexHull ℝ (qpbGen n)

/-- Definitional formula for `qpbPolytope`. -/
theorem qpbPolytope_def (n : ℕ) :
    qpbPolytope n = convexHull ℝ (qpbGen n) := by rfl

/-- $\mathrm{BQP}_n$ is convex. -/
theorem convex_bqpPolytope (n : ℕ) : Convex ℝ (bqpPolytope n) :=
  convex_convexHull ℝ (bqpVertices n)

/-- $\mathrm{QPB}_n$ is convex. -/
theorem convex_qpbPolytope (n : ℕ) : Convex ℝ (qpbPolytope n) :=
  convex_convexHull ℝ (qpbGen n)

/-- The lift of a binary vector belongs to `bqpVertices n`. -/
theorem bqpLift_mem_bqpVertices {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    bqpLift x ∈ bqpVertices n :=
  ⟨x, hx, rfl⟩

/-- The lift of a binary vector belongs to `bqpPolytope n`. -/
theorem bqpLift_mem_bqpPolytope {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    bqpLift x ∈ bqpPolytope n :=
  subset_convexHull ℝ (bqpVertices n) (bqpLift_mem_bqpVertices hx)

/-- The lift of a unit-box vector belongs to `qpbGen n`. -/
theorem qpbLift_mem_qpbGen {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    qpbLift x ∈ qpbGen n :=
  ⟨x, hx, rfl⟩

/-- The lift of a unit-box vector belongs to `qpbPolytope n`. -/
theorem qpbLift_mem_qpbPolytope {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    qpbLift x ∈ qpbPolytope n :=
  subset_convexHull ℝ (qpbGen n) (qpbLift_mem_qpbGen hx)

/-- $\mathrm{BQP}_n$ is nonempty. -/
theorem nonempty_bqpPolytope (n : ℕ) : (bqpPolytope n).Nonempty :=
  ⟨bqpLift (0 : Fin n → ℝ), bqpLift_mem_bqpPolytope fun _ ↦ Or.inl rfl⟩

/-- $\mathrm{QPB}_n$ is nonempty. -/
theorem nonempty_qpbPolytope (n : ℕ) : (qpbPolytope n).Nonempty :=
  ⟨qpbLift (0 : Fin n → ℝ), qpbLift_mem_qpbPolytope fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Every point `(x, X) ∈ QPB_n` has a symmetric matrix component `X`. -/
theorem isSymm_of_mem_qpbPolytope {n : ℕ} {p : QPBPoint n} (hp : p ∈ qpbPolytope n) :
    p.2.IsSymm := by
  have hconv : Convex ℝ {q : QPBPoint n | q.2.IsSymm} := by
    intro q₁ hq₁ q₂ hq₂ a b _ _ _
    exact (hq₁.smul a).add (hq₂.smul b)
  refine convexHull_min (fun q hq ↦ ?_) hconv hp
  rcases hq with ⟨x, _, rfl⟩
  exact isSymm_qpbLift_snd x

/-- Every point `(x, X) ∈ QPB_n` satisfies `x i ∈ [0, 1]` for all `i`. -/
theorem fst_mem_Icc_of_mem_qpbPolytope {n : ℕ} {p : QPBPoint n} (hp : p ∈ qpbPolytope n)
    (i : Fin n) : p.1 i ∈ Set.Icc (0 : ℝ) 1 := by
  have hlin : IsLinearMap ℝ (fun q : QPBPoint n ↦ q.1 i) :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hconv : Convex ℝ {q : QPBPoint n | q.1 i ∈ Set.Icc (0 : ℝ) 1} :=
    (convex_Icc (0 : ℝ) 1).is_linear_preimage hlin
  refine convexHull_min (fun q hq ↦ ?_) hconv hp
  rcases hq with ⟨x, hx, rfl⟩
  exact hx i

/-- Every point `(x, X) ∈ QPB_n` satisfies `X i j ∈ [0, 1]` for all `i, j`. -/
theorem snd_mem_Icc_of_mem_qpbPolytope {n : ℕ} {p : QPBPoint n} (hp : p ∈ qpbPolytope n)
    (i j : Fin n) : p.2 i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hlin : IsLinearMap ℝ (fun q : QPBPoint n ↦ q.2 i j) :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hconv : Convex ℝ {q : QPBPoint n | q.2 i j ∈ Set.Icc (0 : ℝ) 1} :=
    (convex_Icc (0 : ℝ) 1).is_linear_preimage hlin
  refine convexHull_min (fun q hq ↦ ?_) hconv hp
  rcases hq with ⟨x, hx, rfl⟩
  have hi := hx i
  have hj := hx j
  exact ⟨mul_nonneg hi.1 hj.1, (mul_le_of_le_one_right hi.1 hj.2).trans hi.2⟩

/-- Every point `(x, X) ∈ QPB_n` satisfies the diagonal bound `X i i ≤ x i` for all `i`. -/
theorem diag_le_fst_of_mem_qpbPolytope {n : ℕ} {p : QPBPoint n} (hp : p ∈ qpbPolytope n)
    (i : Fin n) : p.2 i i ≤ p.1 i := by
  have hlin : IsLinearMap ℝ (fun q : QPBPoint n ↦ q.2 i i - q.1 i) :=
    ⟨fun _ _ ↦ by dsimp; ring, fun _ _ ↦ by dsimp; ring⟩
  have hconv : Convex ℝ {q : QPBPoint n | q.2 i i - q.1 i ≤ 0} :=
    convex_halfSpace_le hlin 0
  have hsub : p.2 i i - p.1 i ≤ 0 := by
    refine convexHull_min (fun q hq ↦ ?_) hconv hp
    rcases hq with ⟨x, hx, rfl⟩
    have hi := hx i
    change x i * x i - x i ≤ 0
    nlinarith [hi.1, hi.2]
  linarith

/-! ### 3. Linear inequalities on quadric space (`BQPIneq`) -/

/-- A linear inequality $\sum_{i < j} \beta_{ij} X_{ij} + \sum_i \alpha_i x_i + \gamma \ge 0$
on the lifted quadric space of dimension $n$. -/
@[ext]
structure BQPIneq (n : ℕ) where
  /-- Linear coefficients $\alpha_i$ multiplying $x_i$. -/
  lin : Fin n → ℝ
  /-- Strictly upper-triangular bilinear coefficients $\beta_{ij}$ ($i < j$) for $X_{ij}$. -/
  quad : PairIdx n → ℝ
  /-- Constant term $\gamma$. -/
  const : ℝ

namespace BQPIneq

/-- Zero inequality `0 ≥ 0`. -/
instance instZero (n : ℕ) : Zero (BQPIneq n) where
  zero := ⟨0, 0, 0⟩

/-- Coordinatewise addition of `BQPIneq n`. -/
instance instAdd (n : ℕ) : Add (BQPIneq n) where
  add I J := ⟨I.lin + J.lin, I.quad + J.quad, I.const + J.const⟩

/-- Coordinatewise negation of `BQPIneq n`. -/
instance instNeg (n : ℕ) : Neg (BQPIneq n) where
  neg I := ⟨-I.lin, -I.quad, -I.const⟩

/-- Coordinatewise subtraction of `BQPIneq n`. -/
instance instSub (n : ℕ) : Sub (BQPIneq n) where
  sub I J := ⟨I.lin - J.lin, I.quad - J.quad, I.const - J.const⟩

/-- Real scalar multiplication on `BQPIneq n`. -/
instance instSMul (n : ℕ) : SMul ℝ (BQPIneq n) where
  smul c I := ⟨c • I.lin, c • I.quad, c * I.const⟩

@[simp] theorem zero_lin {n : ℕ} : (0 : BQPIneq n).lin = 0 := rfl

@[simp] theorem zero_quad {n : ℕ} : (0 : BQPIneq n).quad = 0 := rfl

@[simp] theorem zero_const {n : ℕ} : (0 : BQPIneq n).const = 0 := rfl

@[simp] theorem add_lin {n : ℕ} (I J : BQPIneq n) : (I + J).lin = I.lin + J.lin := rfl

@[simp] theorem add_quad {n : ℕ} (I J : BQPIneq n) : (I + J).quad = I.quad + J.quad := rfl

@[simp] theorem add_const {n : ℕ} (I J : BQPIneq n) : (I + J).const = I.const + J.const := rfl

@[simp] theorem neg_lin {n : ℕ} (I : BQPIneq n) : (-I).lin = -I.lin := rfl

@[simp] theorem neg_quad {n : ℕ} (I : BQPIneq n) : (-I).quad = -I.quad := rfl

@[simp] theorem neg_const {n : ℕ} (I : BQPIneq n) : (-I).const = -I.const := rfl

@[simp] theorem sub_lin {n : ℕ} (I J : BQPIneq n) : (I - J).lin = I.lin - J.lin := rfl

@[simp] theorem sub_quad {n : ℕ} (I J : BQPIneq n) : (I - J).quad = I.quad - J.quad := rfl

@[simp] theorem sub_const {n : ℕ} (I J : BQPIneq n) : (I - J).const = I.const - J.const := rfl

@[simp] theorem smul_lin {n : ℕ} (c : ℝ) (I : BQPIneq n) : (c • I).lin = c • I.lin := rfl

@[simp] theorem smul_quad {n : ℕ} (c : ℝ) (I : BQPIneq n) : (c • I).quad = c • I.quad := rfl

@[simp] theorem smul_const {n : ℕ} (c : ℝ) (I : BQPIneq n) : (c • I).const = c * I.const := rfl

/-- Additive commutative group structure on `BQPIneq n`. -/
instance instAddCommGroup (n : ℕ) : AddCommGroup (BQPIneq n) where
  add_assoc I J K := by ext <;> simp [add_assoc]
  zero_add I := by ext <;> simp
  add_zero I := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel I := by ext <;> simp
  add_comm I J := by ext <;> simp [add_comm]
  sub_eq_add_neg I J := by ext <;> simp [sub_eq_add_neg]

/-- Real vector-space (`Module ℝ`) structure on `BQPIneq n`. -/
instance instModule (n : ℕ) : Module ℝ (BQPIneq n) where
  one_smul I := by ext <;> simp
  mul_smul a b I := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a I J := by ext <;> simp [mul_add]
  add_smul a b I := by ext <;> simp [add_mul]
  zero_smul I := by ext <;> simp

/-- The homogeneous linear part of `I : BQPIneq n` as a linear functional on `BQPPoint n`. -/
@[expose] def evalLinear {n : ℕ} (I : BQPIneq n) : BQPPoint n →ₗ[ℝ] ℝ where
  toFun p := (∑ q : PairIdx n, I.quad q * p.2 q) + (∑ i : Fin n, I.lin i * p.1 i)
  map_add' p₁ p₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm, ← Finset.mul_sum]
    ring

/-- Evaluation of `I.evalLinear` on a point `p : BQPPoint n`. -/
@[simp]
theorem evalLinear_apply {n : ℕ} (I : BQPIneq n) (p : BQPPoint n) :
    I.evalLinear p = (∑ q : PairIdx n, I.quad q * p.2 q) + (∑ i : Fin n, I.lin i * p.1 i) := rfl

/-- Evaluation of `I : BQPIneq n` on a point `p : BQPPoint n`:
$\sum_{i < j} \beta_{ij} y_{ij} + \sum_i \alpha_i x_i + \gamma$. -/
@[expose] def evalBQP {n : ℕ} (I : BQPIneq n) (p : BQPPoint n) : ℝ :=
  I.evalLinear p + I.const

/-- Evaluation of `I : BQPIneq n` on a point `p : QPBPoint n` via `qpbToBQP`. -/
@[expose] def evalQPB {n : ℕ} (I : BQPIneq n) (p : QPBPoint n) : ℝ :=
  I.evalBQP (qpbToBQP n p)

/-- Evaluation of `I : BQPIneq n` on a vector `x : Fin n → ℝ` via the rank-1 lift `bqpLift`. -/
@[expose] def evalVec {n : ℕ} (I : BQPIneq n) (x : Fin n → ℝ) : ℝ :=
  I.evalBQP (bqpLift x)

/-- Definitional formula for `BQPIneq.evalBQP`. -/
theorem evalBQP_def {n : ℕ} (I : BQPIneq n) (p : BQPPoint n) :
    I.evalBQP p =
      (∑ q : PairIdx n, I.quad q * p.2 q) + (∑ i : Fin n, I.lin i * p.1 i) + I.const := rfl

/-- Definitional formula for `BQPIneq.evalQPB`. -/
theorem evalQPB_def {n : ℕ} (I : BQPIneq n) (p : QPBPoint n) :
    I.evalQPB p =
      (∑ q : PairIdx n, I.quad q * p.2 q.fst q.snd) + (∑ i : Fin n, I.lin i * p.1 i) + I.const :=
  rfl

/-- Definitional formula for `BQPIneq.evalVec`. -/
theorem evalVec_def {n : ℕ} (I : BQPIneq n) (x : Fin n → ℝ) :
    I.evalVec x =
      (∑ q : PairIdx n, I.quad q * (x q.fst * x q.snd)) + (∑ i : Fin n, I.lin i * x i) +
        I.const := rfl

@[simp]
theorem evalBQP_qpbToBQP {n : ℕ} (I : BQPIneq n) (p : QPBPoint n) :
    I.evalBQP (qpbToBQP n p) = I.evalQPB p := rfl

@[simp]
theorem evalQPB_qpbLift {n : ℕ} (I : BQPIneq n) (x : Fin n → ℝ) :
    I.evalQPB (qpbLift x) = I.evalVec x := rfl

@[simp]
theorem evalBQP_bqpLift {n : ℕ} (I : BQPIneq n) (x : Fin n → ℝ) :
    I.evalBQP (bqpLift x) = I.evalVec x := rfl

@[simp]
theorem evalBQP_smul {n : ℕ} (c : ℝ) (I : BQPIneq n) (p : BQPPoint n) :
    (c • I).evalBQP p = c * I.evalBQP p := by
  simp only [evalBQP_def, smul_quad, smul_lin, smul_const, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

@[simp]
theorem evalQPB_smul {n : ℕ} (c : ℝ) (I : BQPIneq n) (p : QPBPoint n) :
    (c • I).evalQPB p = c * I.evalQPB p :=
  evalBQP_smul c I (qpbToBQP n p)

@[simp]
theorem evalBQP_add {n : ℕ} (I J : BQPIneq n) (p : BQPPoint n) :
    (I + J).evalBQP p = I.evalBQP p + J.evalBQP p := by
  simp only [evalBQP_def, add_quad, add_lin, add_const, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

@[simp]
theorem evalQPB_add {n : ℕ} (I J : BQPIneq n) (p : QPBPoint n) :
    (I + J).evalQPB p = I.evalQPB p + J.evalQPB p :=
  evalBQP_add I J (qpbToBQP n p)

@[simp]
theorem evalBQP_zero {n : ℕ} (p : BQPPoint n) : (0 : BQPIneq n).evalBQP p = 0 := by
  simp [evalBQP_def]

@[simp]
theorem evalQPB_zero {n : ℕ} (p : QPBPoint n) : (0 : BQPIneq n).evalQPB p = 0 :=
  evalBQP_zero (qpbToBQP n p)

/-- Validity of `I : BQPIneq n` on the Boolean Quadric Polytope $\mathrm{BQP}_n$. -/
def ValidBQP {n : ℕ} (I : BQPIneq n) : Prop :=
  ∀ p ∈ bqpPolytope n, 0 ≤ I.evalBQP p

/-- Definitional unfolding of `BQPIneq.ValidBQP`. -/
theorem validBQP_def {n : ℕ} (I : BQPIneq n) :
    I.ValidBQP = ∀ p ∈ bqpPolytope n, 0 ≤ I.evalBQP p := by rfl

/-- Validity of `I : BQPIneq n` on the Quadratic Programming Box polytope $\mathrm{QPB}_n$. -/
def ValidQPB {n : ℕ} (I : BQPIneq n) : Prop :=
  ∀ p ∈ qpbPolytope n, 0 ≤ I.evalQPB p

/-- Definitional unfolding of `BQPIneq.ValidQPB`. -/
theorem validQPB_def {n : ℕ} (I : BQPIneq n) :
    I.ValidQPB = ∀ p ∈ qpbPolytope n, 0 ≤ I.evalQPB p := by rfl

/-- Nonnegative scalar multiple of a BQP-valid inequality is BQP-valid. -/
theorem ValidBQP.smul {n : ℕ} {I : BQPIneq n} (hI : I.ValidBQP) {c : ℝ} (hc : 0 ≤ c) :
    (c • I).ValidBQP := by
  intro p hp
  rw [evalBQP_smul]
  exact mul_nonneg hc (hI p hp)

/-- Sum of two BQP-valid inequalities is BQP-valid. -/
theorem ValidBQP.add {n : ℕ} {I J : BQPIneq n} (hI : I.ValidBQP) (hJ : J.ValidBQP) :
    (I + J).ValidBQP := by
  intro p hp
  rw [evalBQP_add]
  exact add_nonneg (hI p hp) (hJ p hp)

/-- Nonnegative scalar multiple of a QPB-valid inequality is QPB-valid. -/
theorem ValidQPB.smul {n : ℕ} {I : BQPIneq n} (hI : I.ValidQPB) {c : ℝ} (hc : 0 ≤ c) :
    (c • I).ValidQPB := by
  intro p hp
  rw [evalQPB_smul]
  exact mul_nonneg hc (hI p hp)

/-- Sum of two QPB-valid inequalities is QPB-valid. -/
theorem ValidQPB.add {n : ℕ} {I J : BQPIneq n} (hI : I.ValidQPB) (hJ : J.ValidQPB) :
    (I + J).ValidQPB := by
  intro p hp
  rw [evalQPB_add]
  exact add_nonneg (hI p hp) (hJ p hp)

/-- Squared Euclidean norm of the non-constant coefficients $(\beta, \alpha)$ of `I : BQPIneq n`. -/
def coeffNormSq {n : ℕ} (I : BQPIneq n) : ℝ :=
  (∑ q : PairIdx n, I.quad q ^ 2) + (∑ i : Fin n, I.lin i ^ 2)

/-- Euclidean norm $\sqrt{\|\beta\|_2^2 + \|\alpha\|_2^2}$ of the non-constant coefficients of
`I : BQPIneq n`. -/
noncomputable def coeffNorm {n : ℕ} (I : BQPIneq n) : ℝ :=
  Real.sqrt I.coeffNormSq

/-- Violation `-I.evalQPB p` of `I : BQPIneq n` at a point `p : QPBPoint n`. -/
def cutViolation {n : ℕ} (I : BQPIneq n) (p : QPBPoint n) : ℝ :=
  -I.evalQPB p

/-- Normalized cut depth `I.cutViolation p / I.coeffNorm` of `I : BQPIneq n` at `p : QPBPoint n`. -/
noncomputable def cutDepth {n : ℕ} (I : BQPIneq n) (p : QPBPoint n) : ℝ :=
  I.cutViolation p / I.coeffNorm

/-- Definitional formula for `BQPIneq.coeffNormSq`. -/
theorem coeffNormSq_def {n : ℕ} (I : BQPIneq n) :
    I.coeffNormSq = (∑ q : PairIdx n, I.quad q ^ 2) + (∑ i : Fin n, I.lin i ^ 2) := by rfl

/-- Definitional formula for `BQPIneq.coeffNorm`. -/
theorem coeffNorm_def {n : ℕ} (I : BQPIneq n) :
    I.coeffNorm = Real.sqrt I.coeffNormSq := by rfl

/-- Definitional formula for `BQPIneq.cutViolation`. -/
theorem cutViolation_def {n : ℕ} (I : BQPIneq n) (p : QPBPoint n) :
    I.cutViolation p = -I.evalQPB p := by rfl

/-- Definitional formula for `BQPIneq.cutDepth`. -/
theorem cutDepth_def {n : ℕ} (I : BQPIneq n) (p : QPBPoint n) :
    I.cutDepth p = I.cutViolation p / I.coeffNorm := by rfl

/-- The squared coefficient norm of `I : BQPIneq n` is nonnegative. -/
theorem coeffNormSq_nonneg {n : ℕ} (I : BQPIneq n) : 0 ≤ I.coeffNormSq :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The coefficient norm of `I : BQPIneq n` is nonnegative. -/
theorem coeffNorm_nonneg {n : ℕ} (I : BQPIneq n) : 0 ≤ I.coeffNorm :=
  Real.sqrt_nonneg I.coeffNormSq

/-- Squaring `I.coeffNorm` recovers `I.coeffNormSq`. -/
theorem coeffNorm_sq {n : ℕ} (I : BQPIneq n) : I.coeffNorm ^ 2 = I.coeffNormSq :=
  Real.sq_sqrt I.coeffNormSq_nonneg

/-- Strict positivity of `I.coeffNormSq` implies strict positivity of `I.coeffNorm`. -/
theorem coeffNorm_pos_of_pos {n : ℕ} {I : BQPIneq n} (h : 0 < I.coeffNormSq) :
    0 < I.coeffNorm :=
  Real.sqrt_pos.mpr h

end BQPIneq

/-- `I : BQPIneq n` is valid on $\mathrm{BQP}_n$ if and only if `I.evalVec x ≥ 0` for every
binary vector `x ∈ {0, 1}^n`. -/
theorem validBQP_iff_forall_binary {n : ℕ} (I : BQPIneq n) :
    I.ValidBQP ↔ ∀ x : Fin n → ℝ, IsBinaryVec x → 0 ≤ I.evalVec x := by
  constructor
  · intro hI x hx
    exact hI (bqpLift x) (bqpLift_mem_bqpPolytope hx)
  · intro h p hp
    have hconv : Convex ℝ {q : BQPPoint n | 0 ≤ I.evalBQP q} := by
      have hhs : Convex ℝ {q : BQPPoint n | -I.const ≤ I.evalLinear q} :=
        convex_halfSpace_ge I.evalLinear.isLinear (-I.const)
      convert hhs using 1
      ext q
      change (0 ≤ I.evalLinear q + I.const) ↔ (-I.const ≤ I.evalLinear q)
      constructor <;> intro hq <;> linarith
    refine convexHull_min (fun q hq ↦ ?_) hconv hp
    rcases hq with ⟨x, hx, rfl⟩
    exact h x hx

/-- `I : BQPIneq n` is valid on $\mathrm{QPB}_n$ if and only if `I.evalVec x ≥ 0` for every
unit-box vector `x ∈ [0, 1]^n`. -/
theorem validQPB_iff_forall_box {n : ℕ} (I : BQPIneq n) :
    I.ValidQPB ↔ ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ I.evalVec x := by
  constructor
  · intro hI x hx
    exact hI (qpbLift x) (qpbLift_mem_qpbPolytope hx)
  · intro h p hp
    have hlin : IsLinearMap ℝ (fun q : QPBPoint n ↦ I.evalLinear (qpbToBQP n q)) :=
      (I.evalLinear.comp (qpbToBQP n)).isLinear
    have hconv : Convex ℝ {q : QPBPoint n | 0 ≤ I.evalQPB q} := by
      have hhs : Convex ℝ {q : QPBPoint n | -I.const ≤ I.evalLinear (qpbToBQP n q)} :=
        convex_halfSpace_ge hlin (-I.const)
      convert hhs using 1
      ext q
      change (0 ≤ I.evalLinear (qpbToBQP n q) + I.const) ↔
        (-I.const ≤ I.evalLinear (qpbToBQP n q))
      constructor <;> intro hq <;> linarith
    refine convexHull_min (fun q hq ↦ ?_) hconv hp
    rcases hq with ⟨x, hx, rfl⟩
    exact h x hx

/-- Every inequality valid on $\mathrm{QPB}_n$ is also valid on $\mathrm{BQP}_n$. -/
theorem validBQP_of_validQPB {n : ℕ} (I : BQPIneq n) (h : I.ValidQPB) : I.ValidBQP :=
  (validBQP_iff_forall_binary I).mpr fun x hx ↦
    (validQPB_iff_forall_box I).mp h x hx.mem_Icc

/-! ### 4. Conic implication and conic closure -/

/-- `I : BQPIneq n` is conically implied by a family `F : Set (BQPIneq n)` if there is a finite
nonnegative combination of inequalities in `F` matching `I.lin` and `I.quad` with constant term
at most `I.const`. -/
def IsConicImpliedBy {n : ℕ} (F : Set (BQPIneq n)) (I : BQPIneq n) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (J : Fin k → BQPIneq n),
    (∀ i, 0 ≤ lam i) ∧
    (∀ i, J i ∈ F) ∧
    (∑ i, lam i • (J i).lin = I.lin) ∧
    (∑ i, lam i • (J i).quad = I.quad) ∧
    (∑ i, lam i * (J i).const ≤ I.const)

/-- Definitional unfolding of `IsConicImpliedBy`. -/
theorem isConicImpliedBy_def {n : ℕ} (F : Set (BQPIneq n)) (I : BQPIneq n) :
    IsConicImpliedBy F I =
      (∃ (k : ℕ) (lam : Fin k → ℝ) (J : Fin k → BQPIneq n),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, J i ∈ F) ∧
        (∑ i, lam i • (J i).lin = I.lin) ∧ (∑ i, lam i • (J i).quad = I.quad) ∧
        (∑ i, lam i * (J i).const ≤ I.const)) := by rfl

/-- `I : BQPIneq n` is conically implied by two inequalities in `F : Set (BQPIneq n)`. -/
def IsTwoConicImpliedBy {n : ℕ} (F : Set (BQPIneq n)) (I : BQPIneq n) : Prop :=
  ∃ (lam₁ lam₂ : ℝ) (J₁ J₂ : BQPIneq n),
    0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ J₁ ∈ F ∧ J₂ ∈ F ∧
    (lam₁ • J₁.lin + lam₂ • J₂.lin = I.lin) ∧
    (lam₁ • J₁.quad + lam₂ • J₂.quad = I.quad) ∧
    (lam₁ * J₁.const + lam₂ * J₂.const ≤ I.const)

/-- Definitional unfolding of `IsTwoConicImpliedBy`. -/
theorem isTwoConicImpliedBy_def {n : ℕ} (F : Set (BQPIneq n)) (I : BQPIneq n) :
    IsTwoConicImpliedBy F I =
      (∃ (lam₁ lam₂ : ℝ) (J₁ J₂ : BQPIneq n),
        0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ J₁ ∈ F ∧ J₂ ∈ F ∧
        (lam₁ • J₁.lin + lam₂ • J₂.lin = I.lin) ∧
        (lam₁ • J₁.quad + lam₂ • J₂.quad = I.quad) ∧
        (lam₁ * J₁.const + lam₂ * J₂.const ≤ I.const)) := by rfl

/-- Two-inequality conic implication is a special case of general conic implication. -/
theorem IsTwoConicImpliedBy.isConicImpliedBy {n : ℕ} {F : Set (BQPIneq n)} {I : BQPIneq n}
    (h : IsTwoConicImpliedBy F I) : IsConicImpliedBy F I := by
  rcases h with ⟨lam₁, lam₂, J₁, J₂, hlam₁, hlam₂, hJ₁, hJ₂, hlin, hquad, hconst⟩
  refine ⟨2, ![lam₁, lam₂], ![J₁, J₂], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hlam₁
    · exact hlam₂
  · intro i
    fin_cases i
    · exact hJ₁
    · exact hJ₂
  · simpa [Fin.sum_univ_two] using hlin
  · simpa [Fin.sum_univ_two] using hquad
  · simpa [Fin.sum_univ_two] using hconst

/-- If `I` is conically implied by `F` and `p : BQPPoint n` satisfies every inequality in `F`,
then `p` satisfies `I`. -/
theorem IsConicImpliedBy.evalBQP_nonneg {n : ℕ} {F : Set (BQPIneq n)} {I : BQPIneq n}
    (h : IsConicImpliedBy F I) {p : BQPPoint n} (hp : ∀ J ∈ F, 0 ≤ J.evalBQP p) :
    0 ≤ I.evalBQP p := by
  rcases h with ⟨k, lam, J, hlam, hJ, hlin, hquad, hconst⟩
  have hsum_nonneg : 0 ≤ ∑ r : Fin k, lam r * (J r).evalBQP p :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r) (hp (J r) (hJ r))
  have hquad_eq :
      ∑ q : PairIdx n, I.quad q * p.2 q =
        ∑ r : Fin k, lam r * (∑ q : PairIdx n, (J r).quad q * p.2 q) := by
    rw [← hquad]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
  have hlin_eq :
      ∑ i : Fin n, I.lin i * p.1 i =
        ∑ r : Fin k, lam r * (∑ i : Fin n, (J r).lin i * p.1 i) := by
    rw [← hlin]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
  have hsum_eq :
      ∑ r : Fin k, lam r * (J r).evalBQP p =
        (∑ q : PairIdx n, I.quad q * p.2 q) + (∑ i : Fin n, I.lin i * p.1 i) +
          ∑ r : Fin k, lam r * (J r).const := by
    rw [hquad_eq, hlin_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [BQPIneq.evalBQP_def]
    ring
  rw [BQPIneq.evalBQP_def]
  linarith

/-- The set of points in `BQPPoint n` satisfying every linear inequality in `F`. -/
def conicClosure {n : ℕ} (F : Set (BQPIneq n)) : Set (BQPPoint n) :=
  {p | ∀ I ∈ F, 0 ≤ I.evalBQP p}

/-- Definitional formula for `conicClosure`. -/
theorem conicClosure_def {n : ℕ} (F : Set (BQPIneq n)) :
    conicClosure F = {p | ∀ I ∈ F, 0 ≤ I.evalBQP p} := by rfl

/-- Membership characterization for `conicClosure`. -/
theorem mem_conicClosure_iff {n : ℕ} {F : Set (BQPIneq n)} {p : BQPPoint n} :
    p ∈ conicClosure F ↔ ∀ I ∈ F, 0 ≤ I.evalBQP p := by rfl

/-- Larger families of inequalities cut out smaller feasible sets. -/
theorem conicClosure_antitone {n : ℕ} {F₁ F₂ : Set (BQPIneq n)} (h : F₁ ⊆ F₂) :
    conicClosure F₂ ⊆ conicClosure F₁ :=
  fun _ hp I hI ↦ hp I (h hI)

/-- If `F₁ ⊆ F₂` and every inequality in `F₂` is conically implied by `F₁`, then `F₁` and `F₂`
define the same feasible set in `BQPPoint n`. -/
theorem conicClosure_eq_of_subset_of_isConicImpliedBy {n : ℕ} {F₁ F₂ : Set (BQPIneq n)}
    (hsub : F₁ ⊆ F₂) (himp : ∀ I ∈ F₂, IsConicImpliedBy F₁ I) :
    conicClosure F₂ = conicClosure F₁ :=
  Set.Subset.antisymm (conicClosure_antitone hsub) fun p hp I hI ↦
    (himp I hI).evalBQP_nonneg (p := p) hp

end PaperLib.Optimization.BooleanQuadric

end
