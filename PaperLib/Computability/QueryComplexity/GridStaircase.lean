module

public import PaperLib.Computability.QueryComplexity.LocalMin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Grid Graph $\ell_1$ Geometry and Origin-Anchored Staircase Potentials

This module formalizes the $\ell_1$ metric geometry and unit-distance simple graph structure of
the $d$-dimensional discrete grid $[n]^d$, together with the origin-anchored folded staircase
potential family and its off-diagonal uniform relational weight matrix used in relational adversary
lower bounds for local search:

1. **Grid $\ell_1$ geometry and adjacency (`GridGraph`)**:
   Defines the $d$-dimensional grid vertex space $[n]^d$ (`QueryComplexity.GridVertex`),
   coordinate distance $\delta_i(x, y) = |x_i - y_i|$ (`QueryComplexity.coordDist`),
   $\ell_1$-distance $\mathrm{dist}_1(x, y)$ (`QueryComplexity.gridL1Dist`), $\ell_1$-norm
   $\|x\|_1$ (`QueryComplexity.gridNorm`), and the $d$-dimensional grid graph $G_{d, n}$
   (`QueryComplexity.gridGraph`), along with symmetry, definiteness, origin-vanishing,
   single-coordinate update identities, and adjacency separation witnesses on $[2]^3$.
2. **Origin-anchored folded staircase potentials (`OriginStaircase`)**:
   Defines the origin staircase segment $\mathcal{S}_z \subseteq [n]^d$
   (`QueryComplexity.GridVertex.OriginSegment`) connecting $(0, \dots, 0)$ to $z$ in
   lexicographic coordinate order and the folded staircase potential $f^{\mathrm{stair}}_z$
   (`QueryComplexity.GridVertex.originStaircaseFunc`) equal to $-\|x\|_1$ on $\mathcal{S}_z$ and
   $+\|x\|_1$ outside $\mathcal{S}_z$. Proves that for $d, n \ge 1$, the target vertex $z$ is the
   unique local minimum of $f^{\mathrm{stair}}_z$ on $G_{d, n}$
   (`QueryComplexity.GridVertex.isLocalMin_originStaircaseFunc_iff`), whence distinct targets cannot
   share a local minimum (`QueryComplexity.GridVertex.disjoint_isLocalMin_originStaircaseFunc`).
3. **Off-diagonal uniform relational weight matrix**:
   Defines the off-diagonal uniform relational weight matrix $W_{\mathrm{unif}}$ on $[n]^d$
   (`QueryComplexity.GridVertex.originStaircaseUniformWeight`) and establishes its diagonal
   vanishing, off-diagonal unit value, non-negativity, symmetry, grid cardinality
   `QueryComplexity.GridVertex.card` ($|[n]^d| = n^d$), and constant row sum $n^d - 1$
   (`QueryComplexity.GridVertex.sum_originStaircaseUniformWeight`).

## Main definitions

- `QueryComplexity.GridVertex`, `QueryComplexity.coordDist`, `QueryComplexity.gridL1Dist`,
  `QueryComplexity.gridNorm`, `QueryComplexity.gridGraph`: the $d$-dimensional grid $[n]^d$,
  coordinate distance, $\ell_1$-distance, $\ell_1$-norm, and unit-$\ell_1$ simple graph $G_{d, n}$.
- `QueryComplexity.GridVertex.OriginSegment`: origin-anchored folded staircase segment
  $\mathcal{S}_z \subseteq [n]^d$ from $(0, \dots, 0)$ to $z$.
- `QueryComplexity.GridVertex.originStaircaseFunc`: folded staircase potential
  $f^{\mathrm{stair}}_z : [n]^d \to \mathbb{R}$ taking value $-\|x\|_1$ on $\mathcal{S}_z$ and
  $+\|x\|_1$ outside $\mathcal{S}_z$.
- `QueryComplexity.GridVertex.originStaircaseUniformWeight`: off-diagonal uniform relational weight
  matrix $W_{\mathrm{unif}} : [n]^d \times [n]^d \to \mathbb{R}$ vanishing on the diagonal and
  equal to $1$ off the diagonal.

## Main results

- `QueryComplexity.gridL1Dist_update`, `QueryComplexity.gridNorm_update_add`: exact
  $\ell_1$-distance and $\ell_1$-norm identities under single-coordinate updates $x[r \mapsto v]$.
- `QueryComplexity.GridVertex.coord_le_of_originSegment`,
  `QueryComplexity.GridVertex.gridNorm_le_of_originSegment`: coordinatewise and $\ell_1$-norm
  domination $x_j \le z_j$ and $\|x\|_1 \le \|z\|_1$ for all $x \in \mathcal{S}_z$.
- `QueryComplexity.GridVertex.originStaircaseFunc_self_le`,
  `QueryComplexity.GridVertex.isLocalMin_originStaircaseFunc_self`: global and local minimality of
  the target $z$ for $f^{\mathrm{stair}}_z$ whenever $d \ge 1$.
- `QueryComplexity.GridVertex.isLocalMin_originStaircaseFunc_iff`,
  `QueryComplexity.GridVertex.disjoint_isLocalMin_originStaircaseFunc`: unique local minimum
  characterization $\mathrm{IsLocalMin}(G_{d, n}, f^{\mathrm{stair}}_z, x) \iff x = z$ for
  $d, n \ge 1$ and pairwise disjointness of local minima across distinct targets.
- `QueryComplexity.GridVertex.card`,
  `QueryComplexity.GridVertex.sum_originStaircaseUniformWeight`: grid vertex cardinality $n^d$ and
  constant row sum $n^d - 1$ for $W_{\mathrm{unif}}$ ($n \ge 1$).

## Notation

- $[n]^d$: the grid vertex space `QueryComplexity.GridVertex d n` $= \mathrm{Fin}(d) \to
  \mathrm{Fin}(n)$.
- $\delta_i(x, y)$ and $\mathrm{dist}_1(x, y)$: coordinate distance
  `QueryComplexity.coordDist x y i` and $\ell_1$-distance `QueryComplexity.gridL1Dist x y`.
- $\|x\|_1$: $\ell_1$-norm `QueryComplexity.gridNorm x` from the origin $(0, \dots, 0)$.
- $G_{d, n}$: the $d$-dimensional grid graph `QueryComplexity.gridGraph d n`.
- $\mathcal{S}_z$, $f^{\mathrm{stair}}_z$, and $W_{\mathrm{unif}}$: origin staircase segment
  `QueryComplexity.GridVertex.OriginSegment z`, staircase potential
  `QueryComplexity.GridVertex.originStaircaseFunc z`, and off-diagonal uniform weight matrix
  `QueryComplexity.GridVertex.originStaircaseUniformWeight d n`.

## Implementation notes

- `QueryComplexity.GridVertex` is defined as an `abbrev` so `Fintype`, `DecidableEq`, and
  `Function.update` instances on `Fin d → Fin n` resolve without unfolding barriers, while
  definitional `_def` lemmas are provided alongside every public definition.
- `QueryComplexity.GridVertex.originStaircaseFunc` uses `Classical.propDecidable` internally so
  that callers need not carry `[Decidable (OriginSegment z x)]` binders, and
  `QueryComplexity.GridVertex.originStaircaseFunc_eq_ite` bridges to any custom decidability
  instance.

## References

- D. Aldous, "Minimization algorithms and random walk on the $d$-cube", *Annals of Probability*
  11 (1983), no. 2, 403–413.
- S. Aaronson, "Lower bounds for local search by quantum arguments", *SIAM Journal on Computing*
  35 (2006), no. 4, 804–824.
- S. Zhang, "Tight bounds for randomized and quantum local search", *SIAM Journal on Computing*
  39 (2009), no. 3, 948–977.
-/

@[expose] public section

section GridGraph

namespace QueryComplexity

/-- A vertex of the $d$-dimensional grid $[n]^d$, represented as a coordinate map
$\mathrm{Fin}(d) \to \mathrm{Fin}(n)$. -/
abbrev GridVertex (d n : ℕ) : Type := Fin d → Fin n

/-- Definitional equality for `QueryComplexity.GridVertex`. -/
lemma gridVertex_def (d n : ℕ) : GridVertex d n = (Fin d → Fin n) :=
  rfl

variable {d n : ℕ}

/-- One-dimensional coordinate distance $|x_i - y_i|$ on $[n]^d$ at coordinate $i$. -/
def coordDist (x y : GridVertex d n) (i : Fin d) : ℕ :=
  ((x i : ℤ) - (y i : ℤ)).natAbs

/-- Definitional equality for `QueryComplexity.coordDist`. -/
lemma coordDist_def (x y : GridVertex d n) (i : Fin d) :
    coordDist x y i = ((x i : ℤ) - (y i : ℤ)).natAbs :=
  rfl

/-- Coordinate distance is symmetric: $|x_i - y_i| = |y_i - x_i|$. -/
lemma coordDist_comm (x y : GridVertex d n) (i : Fin d) : coordDist x y i = coordDist y x i := by
  rw [coordDist_def, coordDist_def, ← Int.natAbs_neg, neg_sub]

/-- Coordinate distance from $x$ to itself at coordinate $i$ is zero. -/
@[simp, grind =]
lemma coordDist_self (x : GridVertex d n) (i : Fin d) : coordDist x x i = 0 := by
  simp only [coordDist_def, sub_self, Int.natAbs_zero]

/-- Coordinate distance at coordinate $i$ is zero if and only if $x_i = y_i$. -/
@[simp, grind =]
lemma coordDist_eq_zero_iff {x y : GridVertex d n} {i : Fin d} :
    coordDist x y i = 0 ↔ x i = y i := by
  rw [coordDist_def, Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj, Fin.ext_iff]

/-- The $\ell_1$-distance $\sum_{i \in \mathrm{Fin}(d)} |x_i - y_i|$ on $[n]^d$. -/
def gridL1Dist (x y : GridVertex d n) : ℕ :=
  ∑ i : Fin d, coordDist x y i

/-- Definitional equality for `QueryComplexity.gridL1Dist`. -/
lemma gridL1Dist_def (x y : GridVertex d n) :
    gridL1Dist x y = ∑ i : Fin d, coordDist x y i :=
  rfl

/-- Symmetry of the $\ell_1$-distance `QueryComplexity.gridL1Dist` on $[n]^d$. -/
lemma gridL1Dist_comm (x y : GridVertex d n) : gridL1Dist x y = gridL1Dist y x := by
  rw [gridL1Dist_def, gridL1Dist_def]
  exact Finset.sum_congr rfl fun i _ ↦ coordDist_comm x y i

/-- The $\ell_1$-distance from any grid vertex $x$ to itself is zero. -/
@[simp, grind =]
lemma gridL1Dist_self (x : GridVertex d n) : gridL1Dist x x = 0 := by
  simp only [gridL1Dist_def, coordDist_self, Finset.sum_const_zero]

/-- The $\ell_1$-distance between $x$ and $y$ in $[n]^d$ is zero if and only if $x = y$. -/
@[simp, grind =]
lemma gridL1Dist_eq_zero_iff {x y : GridVertex d n} :
    gridL1Dist x y = 0 ↔ x = y := by
  rw [gridL1Dist_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, coordDist_eq_zero_iff, forall_true_left, funext_iff]

/-- The $\ell_1$-norm $\sum_{i \in \mathrm{Fin}(d)} x_i$ of $x \in [n]^d$ from the origin. -/
def gridNorm (x : GridVertex d n) : ℕ :=
  ∑ i : Fin d, (x i : ℕ)

/-- Definitional equality for `QueryComplexity.gridNorm`. -/
lemma gridNorm_def (x : GridVertex d n) : gridNorm x = ∑ i : Fin d, (x i : ℕ) :=
  rfl

/-- At the origin $(0, \dots, 0) \in [n]^d$ ($n \ne 0$), `QueryComplexity.gridNorm` vanishes. -/
@[simp, grind =]
lemma gridNorm_zero [NeZero n] :
    gridNorm (d := d) (fun _ ↦ (0 : Fin n)) = 0 := by
  simp only [gridNorm_def, Fin.val_zero, Finset.sum_const_zero]

/-- Updating coordinate $r$ of $x$ to $v$ gives $\ell_1$-distance $|x_r - v|$ from $x$. -/
lemma gridL1Dist_update (x : GridVertex d n) (r : Fin d) (v : Fin n) :
    gridL1Dist x (Function.update x r v) = ((x r : ℤ) - (v : ℤ)).natAbs := by
  rw [gridL1Dist_def, Finset.sum_eq_single r]
  · simp only [coordDist_def, Function.update_self]
  · intro i _ hir
    simp only [coordDist_def, ne_eq, hir, not_false_eq_true, Function.update_of_ne, sub_self,
      Int.natAbs_zero]
  · intro hr
    exact False.elim (hr (Finset.mem_univ r))

/-- Updating coordinate $r$ to $v$ satisfies $\|x[r \mapsto v]\|_1 + x_r = \|x\|_1 + v$. -/
lemma gridNorm_update_add (x : GridVertex d n) (r : Fin d) (v : Fin n) :
    gridNorm (Function.update x r v) + (x r : ℕ) = gridNorm x + (v : ℕ) := by
  rw [gridNorm_def, gridNorm_def]
  have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ (Function.update x r v i : ℕ))
    (Finset.mem_univ r)
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ (x i : ℕ))
    (Finset.mem_univ r)
  have hcongr : ∑ i ∈ Finset.univ.erase r, (Function.update x r v i : ℕ) =
      ∑ i ∈ Finset.univ.erase r, (x i : ℕ) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self] at h1
  omega

variable (d n) in
/-- The $d$-dimensional grid graph on $[n]^d$ with unit $\ell_1$-distance adjacency. -/
def gridGraph : SimpleGraph (GridVertex d n) where
  Adj x y := gridL1Dist x y = 1
  symm := ⟨fun _ _ h ↦ by rwa [gridL1Dist_comm]⟩
  loopless := ⟨fun x h ↦ Nat.zero_ne_one ((gridL1Dist_self x).symm.trans h)⟩

variable (d n) in
/-- Definitional equality for `QueryComplexity.gridGraph`. -/
lemma gridGraph_def :
    gridGraph d n =
      { Adj := fun x y ↦ gridL1Dist x y = 1
        symm := ⟨fun _ _ h ↦ by rwa [gridL1Dist_comm]⟩
        loopless := ⟨fun x h ↦ Nat.zero_ne_one ((gridL1Dist_self x).symm.trans h)⟩ } :=
  rfl

/-- Two vertices $x, y \in [n]^d$ are adjacent in `QueryComplexity.gridGraph` if and only if
$\mathrm{dist}_1(x, y) = 1$. -/
@[simp, grind =]
lemma gridGraph_adj_iff {x y : GridVertex d n} :
    (gridGraph d n).Adj x y ↔ gridL1Dist x y = 1 :=
  Iff.rfl

end QueryComplexity

end GridGraph

section GridGraphWitnesses

namespace QueryComplexity

/-- Non-vacuity witness: $(0,0,0)$ and $(1,0,0)$ are adjacent in the $3$-dimensional cube
$[2]^3$. -/
lemma gridGraph_adj_witness :
    (gridGraph 3 2).Adj (fun _ ↦ 0) (Function.update (fun _ ↦ (0 : Fin 2)) (0 : Fin 3) 1) := by
  rw [gridGraph_adj_iff]
  decide

/-- Non-tautology witness: $(0,0,0)$ and $(1,1,1)$ are not adjacent in the $3$-dimensional cube
$[2]^3$. -/
lemma not_gridGraph_adj_witness : ¬ (gridGraph 3 2).Adj (fun _ ↦ 0) (fun _ ↦ 1) := by
  rw [gridGraph_adj_iff]
  decide

end QueryComplexity

end GridGraphWitnesses

section OriginStaircase

namespace QueryComplexity.GridVertex

variable {d n : ℕ}

/-- The origin-anchored folded staircase segment $\mathcal{S}_z \subseteq [n]^d$ from
$(0, \dots, 0)$ to $z \in [n]^d$. -/
def OriginSegment (z x : GridVertex d n) : Prop :=
  ∃ r : Fin d,
    (∀ j : Fin d, j < r → x j = z j) ∧ x r ≤ z r ∧ (∀ j : Fin d, r < j → (x j : ℕ) = 0)

/-- Definitional equality for `QueryComplexity.GridVertex.OriginSegment`. -/
lemma originSegment_def (z x : GridVertex d n) :
    OriginSegment z x =
      (∃ r : Fin d,
        (∀ j : Fin d, j < r → x j = z j) ∧ x r ≤ z r ∧
          (∀ j : Fin d, r < j → (x j : ℕ) = 0)) :=
  rfl

/-- A vertex $x \in [n]^d$ lies on the origin staircase segment of $z$ if and only if it agrees
with $z$ before some coordinate $r$, satisfies $x_r \le z_r$, and vanishes after $r$. -/
@[simp, grind =]
lemma originSegment_iff {z x : GridVertex d n} :
    OriginSegment z x ↔ ∃ r : Fin d,
      (∀ j : Fin d, j < r → x j = z j) ∧ x r ≤ z r ∧ (∀ j : Fin d, r < j → (x j : ℕ) = 0) :=
  Iff.rfl

/-- Every target vertex $z \in [n]^d$ ($d \ge 1$) lies on its own origin staircase segment. -/
lemma originSegment_self (hd : 1 ≤ d) (z : GridVertex d n) : OriginSegment z z := by
  refine ⟨⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩, fun _ _ ↦ rfl, le_rfl, fun j hj ↦ ?_⟩
  rw [Fin.lt_def] at hj
  change d - 1 < j.1 at hj
  omega

/-- The origin $(0, \dots, 0) \in [n]^d$ ($d, n \ge 1$) lies on every origin staircase segment. -/
lemma originSegment_zero (hd : 1 ≤ d) (hn : 1 ≤ n) (z : GridVertex d n) :
    OriginSegment z (fun _ ↦ ⟨0, hn⟩) :=
  ⟨⟨0, hd⟩, fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj),
    Nat.zero_le (z ⟨0, hd⟩).1, fun _ _ ↦ rfl⟩

/-- Every coordinate of a vertex $x$ on the origin staircase segment of $z$ is at most the
corresponding coordinate of $z$. -/
lemma coord_le_of_originSegment {z x : GridVertex d n} (hx : OriginSegment z x) (j : Fin d) :
    (x j : ℕ) ≤ (z j : ℕ) := by
  rcases hx with ⟨r, hlt, hr, hgt⟩
  rcases lt_trichotomy j r with hjr | rfl | hrj
  · rw [hlt j hjr]
  · exact hr
  · rw [hgt j hrj]
    exact Nat.zero_le _

/-- On $[3]^3$, there exist a target $z$ and a vertex $x$ distinct from both $0$ and $z$ such that
$x$ lies on the origin staircase segment of $z$. -/
lemma exists_originSegment_ne_zero_ne :
    ∃ z x : GridVertex 3 3, x ≠ 0 ∧ x ≠ z ∧ OriginSegment z x := by
  refine ⟨fun _ ↦ 2, Function.update 0 0 1, ?_, ?_, ?_⟩
  · intro h
    have h0 : Function.update (0 : GridVertex 3 3) 0 1 0 = 0 := congrFun h 0
    rw [Function.update_self] at h0
    exact (by decide : (1 : Fin 3) ≠ 0) h0
  · intro h
    have h0 : Function.update (0 : GridVertex 3 3) 0 1 0 = 2 := congrFun h 0
    rw [Function.update_self] at h0
    exact (by decide : (1 : Fin 3) ≠ 2) h0
  · refine ⟨0, fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj), by decide, fun j hj ↦ ?_⟩
    rw [Function.update_of_ne (ne_of_gt hj)]
    rfl

/-- On $[3]^3$, there exist vertices $z$ and $x$ such that $x$ does not lie on the origin staircase
segment of $z$. -/
lemma exists_not_originSegment : ∃ z x : GridVertex 3 3, ¬ OriginSegment z x :=
  ⟨0, fun _ ↦ 1, fun h ↦ Nat.not_succ_le_zero 0 (coord_le_of_originSegment h 0)⟩

/-- Every vertex $x$ on the origin staircase segment of $z$ has $\ell_1$-norm at most $\|z\|_1$. -/
lemma gridNorm_le_of_originSegment {z x : GridVertex d n} (hx : OriginSegment z x) :
    gridNorm x ≤ gridNorm z :=
  Finset.sum_le_sum fun j _ ↦ coord_le_of_originSegment hx j

/-- The origin-anchored staircase potential $f^{\mathrm{stair}}_z : [n]^d \to \mathbb{R}$, equal to
$-\|x\|_1$ on $\mathcal{S}_z$ and $+\|x\|_1$ outside $\mathcal{S}_z$. -/
noncomputable def originStaircaseFunc (z x : GridVertex d n) : ℝ := by
  classical exact if OriginSegment z x then -(gridNorm x : ℝ) else (gridNorm x : ℝ)

/-- Definitional equality for `QueryComplexity.GridVertex.originStaircaseFunc`. -/
lemma originStaircaseFunc_def (z x : GridVertex d n) :
    originStaircaseFunc z x =
      have := Classical.propDecidable (OriginSegment z x)
      if OriginSegment z x then -(gridNorm x : ℝ) else (gridNorm x : ℝ) :=
  rfl

/-- Given any decidability witness for `QueryComplexity.GridVertex.OriginSegment`,
`QueryComplexity.GridVertex.originStaircaseFunc` agrees with the corresponding conditional
expression. -/
lemma originStaircaseFunc_eq_ite (z x : GridVertex d n) [Decidable (OriginSegment z x)] :
    originStaircaseFunc z x =
      if OriginSegment z x then -(gridNorm x : ℝ) else (gridNorm x : ℝ) := by
  rw [originStaircaseFunc_def]
  split_ifs <;> rfl

/-- On the origin staircase segment of $z$, $f^{\mathrm{stair}}_z(x) = -\|x\|_1$. -/
lemma originStaircaseFunc_of_originSegment {z x : GridVertex d n} (hx : OriginSegment z x) :
    originStaircaseFunc z x = -(gridNorm x : ℝ) := by
  simp only [originStaircaseFunc, hx, ↓reduceIte]

/-- Outside the origin staircase segment of $z$, $f^{\mathrm{stair}}_z(x) = \|x\|_1$. -/
lemma originStaircaseFunc_of_not_originSegment {z x : GridVertex d n} (hx : ¬ OriginSegment z x) :
    originStaircaseFunc z x = (gridNorm x : ℝ) := by
  simp only [originStaircaseFunc, hx, ↓reduceIte]

/-- Any two origin staircase functions agree at every vertex $x$ outside both origin segments. -/
lemma originStaircaseFunc_eq_of_not_originSegment {y z x : GridVertex d n}
    (hy : ¬ OriginSegment y x) (hz : ¬ OriginSegment z x) :
    originStaircaseFunc y x = originStaircaseFunc z x := by
  rw [originStaircaseFunc_of_not_originSegment hy, originStaircaseFunc_of_not_originSegment hz]

/-- For $d \ge 1$, the target vertex $z$ is a global minimum of $f^{\mathrm{stair}}_z$ on
$[n]^d$. -/
lemma originStaircaseFunc_self_le (hd : 1 ≤ d) (z x : GridVertex d n) :
    originStaircaseFunc z z ≤ originStaircaseFunc z x := by
  rw [originStaircaseFunc_of_originSegment (originSegment_self hd z)]
  by_cases hx : OriginSegment z x
  · rw [originStaircaseFunc_of_originSegment hx, neg_le_neg_iff]
    exact Nat.cast_le.mpr (gridNorm_le_of_originSegment hx)
  · rw [originStaircaseFunc_of_not_originSegment hx]
    linarith [Nat.cast_nonneg (α := ℝ) (gridNorm z), Nat.cast_nonneg (α := ℝ) (gridNorm x)]

/-- For $d \ge 1$, the target vertex $z$ is a local minimum of $f^{\mathrm{stair}}_z$ on
$G_{d, n}$. -/
lemma isLocalMin_originStaircaseFunc_self (hd : 1 ≤ d) (z : GridVertex d n) :
    IsLocalMin (gridGraph d n) (originStaircaseFunc z) z :=
  isLocalMin_of_forall_le (gridGraph d n) (originStaircaseFunc_self_le hd z)

/-- For $d \ge 1$ and $n \ge 1$, no vertex outside the origin staircase segment of $z$ is a local
minimum of $f^{\mathrm{stair}}_z$ on $G_{d, n}$. -/
lemma not_isLocalMin_originStaircaseFunc_of_not_originSegment (hd : 1 ≤ d) (hn : 1 ≤ n)
    {z x : GridVertex d n} (hx : ¬ OriginSegment z x) :
    ¬ IsLocalMin (gridGraph d n) (originStaircaseFunc z) x := by
  intro hmin
  rw [isLocalMin_iff] at hmin
  have hx_ne : x ≠ (fun _ ↦ ⟨0, hn⟩) := fun h ↦ hx (h ▸ originSegment_zero hd hn z)
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 1 ≤ (x i : ℕ) := by
    by_contra! hzero
    exact hx_ne (funext fun i ↦ Fin.ext (Nat.lt_one_iff.mp (hzero i)))
  let a' : Fin n := ⟨(x i : ℕ) - 1, by omega⟩
  have ha' : (a' : ℕ) = (x i : ℕ) - 1 := rfl
  have hadj : (gridGraph d n).Adj x (Function.update x i a') := by
    rw [gridGraph_adj_iff, gridL1Dist_update, ha']
    omega
  have hnorm : gridNorm (Function.update x i a') + 1 = gridNorm x := by
    have hadd := gridNorm_update_add x i a'
    rw [ha'] at hadd
    omega
  have hy_le :
      originStaircaseFunc z (Function.update x i a') ≤ (gridNorm (Function.update x i a') : ℝ) := by
    by_cases hy : OriginSegment z (Function.update x i a')
    · rw [originStaircaseFunc_of_originSegment hy]
      linarith [Nat.cast_nonneg (α := ℝ) (gridNorm (Function.update x i a'))]
    · rw [originStaircaseFunc_of_not_originSegment hy]
  have hnorm_cast : (gridNorm (Function.update x i a') : ℝ) + 1 = (gridNorm x : ℝ) := by
    exact_mod_cast hnorm
  linarith [originStaircaseFunc_of_not_originSegment hx, hmin hadj]

/-- No vertex $x \ne z$ on the origin staircase segment of $z$ is a local minimum of
$f^{\mathrm{stair}}_z$ on $G_{d, n}$. -/
lemma not_isLocalMin_originStaircaseFunc_of_originSegment_ne {z x : GridVertex d n}
    (hx : OriginSegment z x) (hne : x ≠ z) :
    ¬ IsLocalMin (gridGraph d n) (originStaircaseFunc z) x := by
  classical
  intro hmin
  rw [isLocalMin_iff] at hmin
  let Dset : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ x j ≠ z j
  have hD_ne : Dset.Nonempty := by
    by_contra! hempty
    apply hne
    funext j
    by_contra hj
    exact Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  let rStar : Fin d := Dset.min' hD_ne
  have hrStar_ne : x rStar ≠ z rStar := (Finset.mem_filter.mp (Finset.min'_mem Dset hD_ne)).2
  have hrStar_lt : (x rStar : ℕ) < (z rStar : ℕ) :=
    lt_of_le_of_ne (coord_le_of_originSegment hx rStar) fun h ↦ hrStar_ne (Fin.ext h)
  have hlt_eq : ∀ j : Fin d, j < rStar → x j = z j := fun j hj ↦ by
    by_contra hne_j
    exact not_le_of_gt hj
      (Finset.min'_le Dset j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩))
  rcases hx with ⟨r, hlt_r, hr_le, hgt_r⟩
  have hrrStar : r ≤ rStar := by
    by_contra! hlt
    exact hrStar_ne (hlt_r rStar hlt)
  let a' : Fin n := ⟨(x rStar : ℕ) + 1, Nat.lt_of_le_of_lt hrStar_lt (z rStar).2⟩
  have ha' : (a' : ℕ) = (x rStar : ℕ) + 1 := rfl
  have hadj : (gridGraph d n).Adj x (Function.update x rStar a') := by
    rw [gridGraph_adj_iff, gridL1Dist_update, ha']
    omega
  have hnorm : gridNorm (Function.update x rStar a') = gridNorm x + 1 := by
    have hadd := gridNorm_update_add x rStar a'
    rw [ha'] at hadd
    omega
  have hy_seg : OriginSegment z (Function.update x rStar a') := by
    refine ⟨rStar, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
    · rw [Function.update_of_ne (ne_of_lt hj)]
      exact hlt_eq j hj
    · rw [Function.update_self]
      exact hrStar_lt
    · rw [Function.update_of_ne (ne_of_gt hj)]
      exact hgt_r j (lt_of_le_of_lt hrrStar hj)
  have hnorm_cast : (gridNorm (Function.update x rStar a') : ℝ) = (gridNorm x : ℝ) + 1 := by
    exact_mod_cast hnorm
  linarith [originStaircaseFunc_of_originSegment ⟨r, hlt_r, hr_le, hgt_r⟩,
    originStaircaseFunc_of_originSegment hy_seg, hmin hadj]

/-- For $d \ge 1$ and $n \ge 1$, a vertex $x \in [n]^d$ is a local minimum of
$f^{\mathrm{stair}}_z$ on $G_{d, n}$ if and only if $x = z$. -/
theorem isLocalMin_originStaircaseFunc_iff (hd : 1 ≤ d) (hn : 1 ≤ n) (z x : GridVertex d n) :
    IsLocalMin (gridGraph d n) (originStaircaseFunc z) x ↔ x = z := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isLocalMin_originStaircaseFunc_self hd _⟩
  by_contra hne
  by_cases hx : OriginSegment z x
  · exact not_isLocalMin_originStaircaseFunc_of_originSegment_ne hx hne hmin
  · exact not_isLocalMin_originStaircaseFunc_of_not_originSegment hd hn hx hmin

/-- Distinct targets $y \ne z$ in $[n]^d$ ($d, n \ge 1$) cannot share a common local minimum $v$ of
their origin staircase functions on $G_{d, n}$. -/
lemma disjoint_isLocalMin_originStaircaseFunc (hd : 1 ≤ d) (hn : 1 ≤ n)
    {y z v : GridVertex d n} (hy : IsLocalMin (gridGraph d n) (originStaircaseFunc y) v)
    (hz : IsLocalMin (gridGraph d n) (originStaircaseFunc z) v) : y = z := by
  rw [isLocalMin_originStaircaseFunc_iff hd hn] at hy hz
  exact hy.symm.trans hz

variable (d n) in
/-- The off-diagonal uniform relational weight matrix on $[n]^d$, equal to $0$ on the diagonal and
$1$ off the diagonal. -/
def originStaircaseUniformWeight (y z : GridVertex d n) : ℝ :=
  if y = z then 0 else 1

/-- Definitional equality for `QueryComplexity.GridVertex.originStaircaseUniformWeight`. -/
lemma originStaircaseUniformWeight_def (d n : ℕ) :
    originStaircaseUniformWeight d n = fun y z : GridVertex d n ↦ if y = z then 0 else 1 :=
  rfl

/-- On the diagonal $y = z$, `QueryComplexity.GridVertex.originStaircaseUniformWeight` vanishes. -/
@[simp, grind =]
lemma originStaircaseUniformWeight_self (y : GridVertex d n) :
    originStaircaseUniformWeight d n y y = 0 := by
  simp only [originStaircaseUniformWeight, ↓reduceIte]

/-- Off the diagonal ($y \ne z$), `QueryComplexity.GridVertex.originStaircaseUniformWeight` equals
$1$. -/
@[simp, grind =]
lemma originStaircaseUniformWeight_of_ne {y z : GridVertex d n} (hne : y ≠ z) :
    originStaircaseUniformWeight d n y z = 1 := by
  simp only [originStaircaseUniformWeight, hne, ↓reduceIte]

/-- Every entry of `QueryComplexity.GridVertex.originStaircaseUniformWeight` is non-negative. -/
lemma originStaircaseUniformWeight_nonneg (y z : GridVertex d n) :
    0 ≤ originStaircaseUniformWeight d n y z := by
  by_cases h : y = z
  · subst h
    simp
  · rw [originStaircaseUniformWeight_of_ne h]
    norm_num

/-- The off-diagonal uniform relational weight matrix is symmetric. -/
lemma originStaircaseUniformWeight_symm (y z : GridVertex d n) :
    originStaircaseUniformWeight d n y z = originStaircaseUniformWeight d n z y := by
  by_cases h : y = z
  · subst h
    rfl
  · rw [originStaircaseUniformWeight_of_ne h, originStaircaseUniformWeight_of_ne (Ne.symm h)]

/-- The cardinality of the grid vertex set $[n]^d$ is $n^d$. -/
lemma card (d n : ℕ) : Fintype.card (GridVertex d n) = n ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For $n \ge 1$, every row of `QueryComplexity.GridVertex.originStaircaseUniformWeight` on
$[n]^d$ sums to $n^d - 1$. -/
lemma sum_originStaircaseUniformWeight (hn : 1 ≤ n) (y : GridVertex d n) :
    ∑ z : GridVertex d n, originStaircaseUniformWeight d n y z = (n ^ d : ℝ) - 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (fun z ↦ originStaircaseUniformWeight d n y z)
    (Finset.mem_univ y)
  rw [originStaircaseUniformWeight_self, zero_add] at h1
  have hcongr : ∑ z ∈ Finset.univ.erase y, originStaircaseUniformWeight d n y z =
      ∑ _ ∈ Finset.univ.erase y, (1 : ℝ) :=
    Finset.sum_congr rfl fun z hz ↦
      originStaircaseUniformWeight_of_ne (Finset.ne_of_mem_erase hz).symm
  rw [← h1, hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, card,
    Nat.cast_sub (Nat.one_le_pow d n hn), Nat.cast_pow, Nat.cast_one]

end QueryComplexity.GridVertex

end OriginStaircase
