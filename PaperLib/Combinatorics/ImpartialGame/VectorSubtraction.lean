module

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import Mathlib.Algebra.Ring.Periodic

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Vector Games, Two-Move Subtraction Periodicity, Dilation, and Partial-Function Nim-Periodicity

This module develops the general combinatorial game theory of finite-dimensional vector games,
two-dimensional transfer games, block dilations, two-move vector subtraction periodicity, and
generalized Nim-periodicity for impartial rulesets defined by partial functions on `Digraph`:

1. **Vector games (`Digraph.vectorGame`)**:
   - `Digraph.vectorGame S` on `Fin n → ℕ` for any move set `S : Set (Fin n → ℤ)`, with
     out-local finiteness for finite `S` (`Digraph.vectorGame_isOutLocallyFinite`),
     `Digraph.IsVectorSubtractionSet`, and coordinate-sum well-foundedness
     (`Digraph.vectorGame_wellFounded_flip_of_subtraction`).
2. **Two-dimensional vector games and transfer games (`Digraph.vectorGame2D`)**:
   - `Digraph.vectorGame2D S` on `ℕ × ℕ` for `S : Set (ℤ × ℤ)`, `Digraph.IsVectorTransferSet2D`
     with lexicographic well-foundedness (`Digraph.vectorGame2D_wellFounded_flip`), out-local
     finiteness (`Digraph.vectorGame2D_isOutLocallyFinite`), and explicit isomorphism
     `Digraph.vectorGame2DIso` with `Digraph.vectorGame` at dimension `2`.
3. **Dilation of two-dimensional vector games**:
   - `Digraph.dilateSet2D` scaling move vectors by `(m, n)` (`0 < m`, `0 < n`), preserving
     well-foundedness and out-local finiteness, with the block-copy Grundy theorem
     `Digraph.grundy_vectorGame2D_dilate` and period-scaling corollaries for pure and eventual
     horizontal and vertical periods.
4. **Two-move vector subtraction periodicity**:
   - `Digraph.twoMoveSubSet` for `{-u, -v}` (`u ≠ 0`, `v ≠ 0`) on `Fin n → ℕ`, proving Grundy
     periodicity `Digraph.grundy_vectorGame_twoMove_periodic` in direction `u + v` and P-position
     periodicity `Digraph.isPPosition_vectorGame_twoMove_periodic` (Larsson–Saha–Yokoo 2024).
5. **Partial-function rulesets and generalized Nim-periodicity**:
   - `Digraph.ofPartialFns` on arbitrary `V : Type*`, `Digraph.IsNimPeriodicIn`, the commuting
     domain-equivalence criterion `Digraph.isNimPeriodicIn_of_commute`, and the sharp Grundy
     upper bound `Digraph.grundy_ofPartialFns_le_of_nimPeriodic`.

## Main declarations

- `Digraph.vectorGame`, `Digraph.IsVectorSubtractionSet`,
  `Digraph.vectorGame_isOutLocallyFinite`, `Digraph.vectorGame_wellFounded_flip_of_subtraction`
- `Digraph.vectorGame2D`, `Digraph.IsVectorTransferSet2D`, `Digraph.vectorGame2DIso`,
  `Digraph.vectorGame2D_isOutLocallyFinite`, `Digraph.vectorGame2D_wellFounded_flip`
- `Digraph.dilateSet2D`, `Digraph.grundy_vectorGame2D_dilate`,
  `Digraph.HasHorizPeriod`, `Digraph.HasEventualHorizPeriod`
- `Digraph.twoMoveSubSet`, `Digraph.grundy_vectorGame_twoMove_periodic`,
  `Digraph.isPPosition_vectorGame_twoMove_periodic`
- `Digraph.ofPartialFns`, `Digraph.IsNimPeriodicIn`, `Digraph.isNimPeriodicIn_of_commute`,
  `Digraph.grundy_ofPartialFns_le_of_nimPeriodic`
-/

public section

open Function Relation Set

namespace Digraph

/-! ### 1. Finite-dimensional vector games -/

section VectorGame

/-- The impartial normal-play *vector game* on `Fin n → ℕ` determined by a move set
`S : Set (Fin n → ℤ)`, where a legal move from `x` adds some `u ∈ S` such that all resulting
coordinates remain nonnegative. -/
@[expose] def vectorGame {n : ℕ} (S : Set (Fin n → ℤ)) : Digraph (Fin n → ℕ) where
  Adj x y := ∃ u ∈ S, ∀ i, (y i : ℤ) = (x i : ℤ) + u i

/-- Definitional unfolding of `Digraph.vectorGame`. -/
lemma vectorGame_def {n : ℕ} (S : Set (Fin n → ℤ)) :
    vectorGame S = ⟨fun x y ↦ ∃ u ∈ S, ∀ i, (y i : ℤ) = (x i : ℤ) + u i⟩ := rfl

/-- Adjacency in `Digraph.vectorGame S` holds if and only if `y` is obtained from `x` by adding
some vector `u ∈ S`. -/
@[simp, grind =]
theorem vectorGame_adj_iff {n : ℕ} {S : Set (Fin n → ℤ)} {x y : Fin n → ℕ} :
    (vectorGame S).Adj x y ↔ ∃ u ∈ S, ∀ i, (y i : ℤ) = (x i : ℤ) + u i := .rfl

/-- A move set `S : Set (Fin n → ℤ)` is a *vector subtraction set* if every vector in `S` is
componentwise nonpositive and nonzero (preventing self-loops). -/
@[expose] def IsVectorSubtractionSet {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∀ u ∈ S, (∀ i, u i ≤ 0) ∧ u ≠ 0

/-- Definitional unfolding of `Digraph.IsVectorSubtractionSet`. -/
lemma isVectorSubtractionSet_def {n : ℕ} (S : Set (Fin n → ℤ)) :
    IsVectorSubtractionSet S = ∀ u ∈ S, (∀ i, u i ≤ 0) ∧ u ≠ 0 := rfl

/-- Characterization of `Digraph.IsVectorSubtractionSet`. -/
@[simp, grind =]
theorem isVectorSubtractionSet_iff {n : ℕ} {S : Set (Fin n → ℤ)} :
    IsVectorSubtractionSet S ↔ ∀ u ∈ S, (∀ i, u i ≤ 0) ∧ u ≠ 0 := .rfl

/-- Any vector game with finitely many move vectors is out-locally finite. -/
theorem vectorGame_isOutLocallyFinite {n : ℕ} {S : Set (Fin n → ℤ)} (hS : S.Finite) :
    (vectorGame S).IsOutLocallyFinite := by
  intro x
  let step : (Fin n → ℤ) → (Fin n → ℕ) := fun u i ↦ ((x i : ℤ) + u i).toNat
  refine (hS.image step).subset fun y hy ↦ ?_
  rw [mem_outNeighborSet_iff, vectorGame_adj_iff] at hy
  obtain ⟨u, huS, hyu⟩ := hy
  refine ⟨u, huS, funext fun i ↦ ?_⟩
  simp only [step, ← hyu i, Int.toNat_natCast]

/-- Every vector subtraction game has well-founded reverse move relation, witnessed by the strict
decrease of the coordinate sum `∑ i, x i`. -/
theorem vectorGame_wellFounded_flip_of_subtraction {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : IsVectorSubtractionSet S) :
    WellFounded (flip (vectorGame S).Adj) := by
  refine wellFounded_flip_of_measure (f := fun x : Fin n → ℕ ↦ ∑ i, x i) ?_
  intro x y hxy
  rw [vectorGame_adj_iff] at hxy
  obtain ⟨u, huS, hyu⟩ := hxy
  obtain ⟨hle, hne⟩ := hS u huS
  have hle_coord : ∀ i, y i ≤ x i := fun i ↦ by
    have hi := hle i
    have hEq := hyu i
    omega
  have hlt_coord : ∃ i, y i < x i := by
    by_contra! hge
    apply hne
    ext i
    have hi1 := hle i
    have hi2 := hge i
    have hEq := hyu i
    simp only [Pi.zero_apply]
    omega
  obtain ⟨i₀, hi₀⟩ := hlt_coord
  exact Finset.sum_lt_sum (fun i _ ↦ hle_coord i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

end VectorGame

/-! ### 2. Two-dimensional vector games and transfer games -/

section VectorGame2D

/-- The two-dimensional impartial vector game on `ℕ × ℕ` determined by `S : Set (ℤ × ℤ)`. -/
@[expose] def vectorGame2D (S : Set (ℤ × ℤ)) : Digraph (ℕ × ℕ) where
  Adj p q := ∃ u ∈ S, (q.1 : ℤ) = (p.1 : ℤ) + u.1 ∧ (q.2 : ℤ) = (p.2 : ℤ) + u.2

/-- Definitional unfolding of `Digraph.vectorGame2D`. -/
lemma vectorGame2D_def (S : Set (ℤ × ℤ)) :
    vectorGame2D S =
      ⟨fun p q ↦ ∃ u ∈ S, (q.1 : ℤ) = (p.1 : ℤ) + u.1 ∧ (q.2 : ℤ) = (p.2 : ℤ) + u.2⟩ := rfl

/-- Adjacency in `Digraph.vectorGame2D S`. -/
@[simp, grind =]
theorem vectorGame2D_adj_iff {S : Set (ℤ × ℤ)} {p q : ℕ × ℕ} :
    (vectorGame2D S).Adj p q ↔
      ∃ u ∈ S, (q.1 : ℤ) = (p.1 : ℤ) + u.1 ∧ (q.2 : ℤ) = (p.2 : ℤ) + u.2 := .rfl

/-- A 2D move set `S : Set (ℤ × ℤ)` is a *transfer move set* if every vector `(dx, dy) ∈ S`
strictly decreases the lexicographic order on `ℕ × ℕ`, i.e., `dx < 0`, or `dx = 0` and `dy < 0`. -/
@[expose] def IsVectorTransferSet2D (S : Set (ℤ × ℤ)) : Prop :=
  ∀ u ∈ S, u.1 < 0 ∨ (u.1 = 0 ∧ u.2 < 0)

/-- Definitional unfolding of `Digraph.IsVectorTransferSet2D`. -/
lemma isVectorTransferSet2D_def (S : Set (ℤ × ℤ)) :
    IsVectorTransferSet2D S = ∀ u ∈ S, u.1 < 0 ∨ (u.1 = 0 ∧ u.2 < 0) := rfl

/-- Characterization of `Digraph.IsVectorTransferSet2D`. -/
@[simp, grind =]
theorem isVectorTransferSet2D_iff {S : Set (ℤ × ℤ)} :
    IsVectorTransferSet2D S ↔ ∀ u ∈ S, u.1 < 0 ∨ (u.1 = 0 ∧ u.2 < 0) := .rfl

/-- Any 2D vector game with finitely many move vectors is out-locally finite. -/
theorem vectorGame2D_isOutLocallyFinite {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    (vectorGame2D S).IsOutLocallyFinite := by
  intro p
  let step : ℤ × ℤ → ℕ × ℕ := fun u ↦ (((p.1 : ℤ) + u.1).toNat, ((p.2 : ℤ) + u.2).toNat)
  refine (hS.image step).subset fun q hq ↦ ?_
  rw [mem_outNeighborSet_iff, vectorGame2D_adj_iff] at hq
  obtain ⟨u, huS, hq1, hq2⟩ := hq
  refine ⟨u, huS, ?_⟩
  ext <;> simp only [step, ← hq1, ← hq2, Int.toNat_natCast]

/-- Every 2D transfer move set gives a well-founded reverse move relation via the lexicographic
product order on `ℕ × ℕ`. -/
theorem vectorGame2D_wellFounded_flip {S : Set (ℤ × ℤ)} (hS : IsVectorTransferSet2D S) :
    WellFounded (flip (vectorGame2D S).Adj) := by
  refine Subrelation.wf (r := Prod.Lex (· < ·) (· < ·)) ?_ (wellFounded_lt.prod_lex wellFounded_lt)
  rintro ⟨q1, q2⟩ ⟨p1, p2⟩ hpq
  rw [flip, vectorGame2D_adj_iff] at hpq
  obtain ⟨u, huS, hq1, hq2⟩ := hpq
  rcases hS u huS with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.left q2 p2 (by omega)
  · have hEq : q1 = p1 := by omega
    subst q1
    exact Prod.Lex.right p1 (by omega)

/-- Explicit digraph isomorphism identifying `Digraph.vectorGame2D S` on `ℕ × ℕ` with the
two-dimensional `Digraph.vectorGame` on `Fin 2 → ℕ`. -/
@[expose] def vectorGame2DIso (S : Set (ℤ × ℤ)) :
    (vectorGame2D S).Iso (vectorGame ((fun u : ℤ × ℤ ↦ ![u.1, u.2]) '' S)) where
  toEquiv :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl }
  map_rel_iff' := by
    intro p q
    simp only [vectorGame_adj_iff, vectorGame2D_adj_iff, mem_image]
    constructor
    · rintro ⟨w, ⟨u, huS, rfl⟩, h⟩
      have h0 : (q.1 : ℤ) = (p.1 : ℤ) + u.1 := h 0
      have h1 : (q.2 : ℤ) = (p.2 : ℤ) + u.2 := h 1
      exact ⟨u, huS, h0, h1⟩
    · rintro ⟨u, huS, h1, h2⟩
      refine ⟨![u.1, u.2], ⟨u, huS, rfl⟩, fun i ↦ ?_⟩
      fin_cases i
      · exact h1
      · exact h2

@[simp]
theorem vectorGame2DIso_apply (S : Set (ℤ × ℤ)) (p : ℕ × ℕ) :
    vectorGame2DIso S p = ![p.1, p.2] := rfl

@[simp]
theorem vectorGame2DIso_symm_apply (S : Set (ℤ × ℤ)) (f : Fin 2 → ℕ) :
    (vectorGame2DIso S).symm f = (f 0, f 1) := rfl

end VectorGame2D

/-! ### 3. Periodicity predicates and dilation of 2D vector games -/

section PeriodicityAndDilation

/-- A 2D array `f : ℕ × ℕ → ℕ` has *pure horizontal period* `p > 0` if `f` is periodic in
`(p, 0)`. -/
@[expose] def HasHorizPeriod (f : ℕ × ℕ → ℕ) (p : ℕ) : Prop :=
  0 < p ∧ Function.Periodic f (p, 0)

/-- Definitional unfolding of `Digraph.HasHorizPeriod`. -/
lemma hasHorizPeriod_def (f : ℕ × ℕ → ℕ) (p : ℕ) :
    HasHorizPeriod f p = (0 < p ∧ Function.Periodic f (p, 0)) := rfl

/-- Characterization of `Digraph.HasHorizPeriod`. -/
@[simp, grind =]
theorem hasHorizPeriod_iff {f : ℕ × ℕ → ℕ} {p : ℕ} :
    HasHorizPeriod f p ↔ 0 < p ∧ ∀ x y, f (x + p, y) = f (x, y) := by
  simp only [HasHorizPeriod, Function.Periodic, Prod.mk_add_mk, add_zero, Prod.forall]

/-- A 2D array `f : ℕ × ℕ → ℕ` has *eventual horizontal period* `p > 0` starting at preperiod
`x₀` if `f (x + p, y) = f (x, y)` for all `x ≥ x₀` and all `y`. -/
@[expose] def HasEventualHorizPeriod (f : ℕ × ℕ → ℕ) (x₀ p : ℕ) : Prop :=
  0 < p ∧ ∀ x ≥ x₀, ∀ y, f (x + p, y) = f (x, y)

/-- Definitional unfolding of `Digraph.HasEventualHorizPeriod`. -/
lemma hasEventualHorizPeriod_def (f : ℕ × ℕ → ℕ) (x₀ p : ℕ) :
    HasEventualHorizPeriod f x₀ p = (0 < p ∧ ∀ x ≥ x₀, ∀ y, f (x + p, y) = f (x, y)) := rfl

/-- Characterization of `Digraph.HasEventualHorizPeriod`. -/
@[simp, grind =]
theorem hasEventualHorizPeriod_iff {f : ℕ × ℕ → ℕ} {x₀ p : ℕ} :
    HasEventualHorizPeriod f x₀ p ↔ 0 < p ∧ ∀ x ≥ x₀, ∀ y, f (x + p, y) = f (x, y) := .rfl

/-- Minimal pure horizontal period predicate on `ℕ × ℕ → ℕ`. -/
def IsMinHorizPeriod (f : ℕ × ℕ → ℕ) (p : ℕ) : Prop :=
  HasHorizPeriod f p ∧ ∀ p', HasHorizPeriod f p' → p ≤ p'

/-- Characterization of `Digraph.IsMinHorizPeriod`. -/
theorem isMinHorizPeriod_iff {f : ℕ × ℕ → ℕ} {p : ℕ} :
    IsMinHorizPeriod f p ↔ HasHorizPeriod f p ∧ ∀ p', HasHorizPeriod f p' → p ≤ p' := .rfl

/-- Minimal pure vertical period predicate on `ℕ × ℕ → ℕ`. -/
def IsMinVertPeriod (f : ℕ × ℕ → ℕ) (q : ℕ) : Prop :=
  0 < q ∧ Function.Periodic f (0, q) ∧ ∀ q', 0 < q' → Function.Periodic f (0, q') → q ≤ q'

/-- Characterization of `Digraph.IsMinVertPeriod`. -/
theorem isMinVertPeriod_iff {f : ℕ × ℕ → ℕ} {q : ℕ} :
    IsMinVertPeriod f q ↔
      0 < q ∧ Function.Periodic f (0, q) ∧ ∀ q', 0 < q' → Function.Periodic f (0, q') → q ≤ q' :=
  .rfl

/-- Minimal eventual horizontal period predicate on `ℕ × ℕ → ℕ` (least eventual period `p > 0`). -/
def IsMinEventualHorizPeriod (f : ℕ × ℕ → ℕ) (p : ℕ) : Prop :=
  (∃ x₀, HasEventualHorizPeriod f x₀ p) ∧
    ∀ p', (∃ x₀, HasEventualHorizPeriod f x₀ p') → p ≤ p'

/-- Characterization of `Digraph.IsMinEventualHorizPeriod`. -/
theorem isMinEventualHorizPeriod_iff {f : ℕ × ℕ → ℕ} {p : ℕ} :
    IsMinEventualHorizPeriod f p ↔
      (∃ x₀, HasEventualHorizPeriod f x₀ p) ∧
        ∀ p', (∃ x₀, HasEventualHorizPeriod f x₀ p') → p ≤ p' := .rfl

/-- Scaling a 2D move set `S : Set (ℤ × ℤ)` horizontally by `m` and vertically by `n`. -/
@[expose] def dilateSet2D (m n : ℕ) (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  (fun u : ℤ × ℤ ↦ ((m : ℤ) * u.1, (n : ℤ) * u.2)) '' S

/-- Definitional unfolding of `Digraph.dilateSet2D`. -/
lemma dilateSet2D_def (m n : ℕ) (S : Set (ℤ × ℤ)) :
    dilateSet2D m n S = (fun u : ℤ × ℤ ↦ ((m : ℤ) * u.1, (n : ℤ) * u.2)) '' S := rfl

/-- Membership characterization for `Digraph.dilateSet2D`. -/
@[simp, grind =]
theorem mem_dilateSet2D {m n : ℕ} {S : Set (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ dilateSet2D m n S ↔ ∃ u ∈ S, ((m : ℤ) * u.1, (n : ℤ) * u.2) = v := .rfl

/-- Positive dilation preserves `Digraph.IsVectorTransferSet2D`. -/
theorem isVectorTransferSet2D_dilateSet2D {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {S : Set (ℤ × ℤ)} (hS : IsVectorTransferSet2D S) :
    IsVectorTransferSet2D (dilateSet2D m n S) := by
  rintro _ ⟨u, huS, rfl⟩
  rcases hS u huS with h1 | ⟨h1, h2⟩
  · left; nlinarith
  · right; refine ⟨by simp [h1], by nlinarith⟩

/-- Positive dilation preserves finiteness of 2D move sets. -/
theorem dilateSet2D_finite {m n : ℕ} {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    (dilateSet2D m n S).Finite :=
  hS.image _

private lemma int_add_mul_nonneg_iff {m : ℕ} (hm : 0 < m) (x : ℕ) (d : ℤ) :
    0 ≤ (x : ℤ) + (m : ℤ) * d ↔ 0 ≤ ((x / m : ℕ) : ℤ) + d := by
  have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hmod : (0 : ℤ) ≤ x % m ∧ ((x % m : ℕ) : ℤ) < m :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt x hm)⟩
  have hdiv : (x : ℤ) = (m : ℤ) * (x / m : ℕ) + (x % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod x m).symm
  constructor <;> intro h
  · by_contra! hlt
    have hle : ((x / m : ℕ) : ℤ) + d ≤ -1 := by omega
    nlinarith
  · rw [hdiv]
    have hmul : (0 : ℤ) ≤ (m : ℤ) * (((x / m : ℕ) : ℤ) + d) := mul_nonneg hmZ.le h
    linarith

private lemma nat_div_of_eq_add_mul {m : ℕ} (hm : 0 < m) {x x' : ℕ} {d : ℤ}
    (hx' : (x' : ℤ) = (x : ℤ) + (m : ℤ) * d) :
    ((x' / m : ℕ) : ℤ) = ((x / m : ℕ) : ℤ) + d := by
  have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hdiv : (x : ℤ) = (m : ℤ) * (x / m : ℕ) + (x % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod x m).symm
  have hdiv' : (x' : ℤ) = (m : ℤ) * (x' / m : ℕ) + (x' % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod x' m).symm
  have hr : (0 : ℤ) ≤ (x % m : ℕ) ∧ ((x % m : ℕ) : ℤ) < m :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt x hm)⟩
  have hr' : (0 : ℤ) ≤ (x' % m : ℕ) ∧ ((x' % m : ℕ) : ℤ) < m :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt x' hm)⟩
  have hdiff : (m : ℤ) * (((x' / m : ℕ) : ℤ) - (((x / m : ℕ) : ℤ) + d)) =
      ((x % m : ℕ) : ℤ) - ((x' % m : ℕ) : ℤ) := by linarith
  have hlt1 : (m : ℤ) * (((x' / m : ℕ) : ℤ) - (((x / m : ℕ) : ℤ) + d)) < m := by linarith
  have hlt2 : -(m : ℤ) < (m : ℤ) * (((x' / m : ℕ) : ℤ) - (((x / m : ℕ) : ℤ) + d)) := by
    linarith
  have hz : ((x' / m : ℕ) : ℤ) - (((x / m : ℕ) : ℤ) + d) = 0 := by nlinarith
  omega

/-- Reverse well-foundedness transfers to any positive dilation of a well-founded 2D vector game. -/
theorem vectorGame2D_dilate_wellFounded_flip {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {S : Set (ℤ × ℤ)} (hwf : WellFounded (flip (vectorGame2D S).Adj)) :
    WellFounded (flip (vectorGame2D (dilateSet2D m n S)).Adj) := by
  refine Subrelation.wf (r := InvImage (flip (vectorGame2D S).Adj) fun p ↦ (p.1 / m, p.2 / n))
    ?_ (InvImage.wf _ hwf)
  rintro ⟨x', y'⟩ ⟨x, y⟩ hadj
  rw [flip, vectorGame2D_adj_iff] at hadj
  obtain ⟨_, ⟨u, huS, rfl⟩, hx', hy'⟩ := hadj
  refine ⟨u, huS, ?_, ?_⟩
  · exact nat_div_of_eq_add_mul hm hx'
  · exact nat_div_of_eq_add_mul hn hy'

/-- **Dilation Block-Copy Theorem (`Lengyel 2020, Prop. 2.2`).** Scaling every move vector in a
well-founded out-locally finite 2D vector game by `(m, n)` (`0 < m, 0 < n`) replaces each entry
`(x, y)` of the Grundy array by an `m × n` block copy of `(x / m, y / n)`. -/
theorem grundy_vectorGame2D_dilate {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {S : Set (ℤ × ℤ)}
    (hwf : WellFounded (flip (vectorGame2D S).Adj)) (hfin : (vectorGame2D S).IsOutLocallyFinite)
    (hwf' : WellFounded (flip (vectorGame2D (dilateSet2D m n S)).Adj))
    (hfin' : (vectorGame2D (dilateSet2D m n S)).IsOutLocallyFinite) (x y : ℕ) :
    (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (x, y) =
      (vectorGame2D S).grundy hwf hfin (x / m, y / n) := by
  induction p : (x, y) using hwf'.induction generalizing x y with
  | h p ih =>
    subst p
    refine grundy_eq_iff.mpr ⟨?_, ?_⟩
    · rintro ⟨x', y'⟩ hxy'
      rw [ih (x', y') hxy' x' y' rfl]
      rw [vectorGame2D_adj_iff] at hxy'
      obtain ⟨_, ⟨u, huS, rfl⟩, hx', hy'⟩ := hxy'
      exact grundy_ne_of_adj ⟨u, huS, nat_div_of_eq_add_mul hm hx',
        nat_div_of_eq_add_mul hn hy'⟩
    · intro b hb
      obtain ⟨⟨qx, qy⟩, hq, hbg⟩ := exists_adj_grundy_eq hb
      rw [vectorGame2D_adj_iff] at hq
      obtain ⟨u, huS, hqx, hqy⟩ := hq
      have hxnn : 0 ≤ (x : ℤ) + (m : ℤ) * u.1 :=
        (int_add_mul_nonneg_iff hm x u.1).mpr (by rw [← hqx]; exact Int.natCast_nonneg _)
      have hynn : 0 ≤ (y : ℤ) + (n : ℤ) * u.2 :=
        (int_add_mul_nonneg_iff hn y u.2).mpr (by rw [← hqy]; exact Int.natCast_nonneg _)
      let x' : ℕ := ((x : ℤ) + (m : ℤ) * u.1).toNat
      let y' : ℕ := ((y : ℤ) + (n : ℤ) * u.2).toNat
      have hx' : (x' : ℤ) = (x : ℤ) + (m : ℤ) * u.1 := Int.toNat_of_nonneg hxnn
      have hy' : (y' : ℤ) = (y : ℤ) + (n : ℤ) * u.2 := Int.toNat_of_nonneg hynn
      have hadj : (vectorGame2D (dilateSet2D m n S)).Adj (x, y) (x', y') :=
        ⟨((m : ℤ) * u.1, (n : ℤ) * u.2), ⟨u, huS, rfl⟩, hx', hy'⟩
      have hdivx : x' / m = qx := Int.natCast_inj.mp (by
        rw [nat_div_of_eq_add_mul hm hx', hqx])
      have hdivy : y' / n = qy := Int.natCast_inj.mp (by
        rw [nat_div_of_eq_add_mul hn hy', hqy])
      refine ⟨(x', y'), hadj, ?_⟩
      rw [ih (x', y') hadj x' y' rfl, hdivx, hdivy, hbg]

/-- Dilation preserves pure horizontal period `1`, and multiplies any minimal pure horizontal
period `p > 1` by `m`. -/
theorem isMinHorizPeriod_dilateSet2D {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {S : Set (ℤ × ℤ)}
    (hwf : WellFounded (flip (vectorGame2D S).Adj)) (hfin : (vectorGame2D S).IsOutLocallyFinite)
    (hwf' : WellFounded (flip (vectorGame2D (dilateSet2D m n S)).Adj))
    (hfin' : (vectorGame2D (dilateSet2D m n S)).IsOutLocallyFinite) {p : ℕ}
    (hp : IsMinHorizPeriod ((vectorGame2D S).grundy hwf hfin) p) :
    IsMinHorizPeriod ((vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin')
      (if p = 1 then 1 else m * p) := by
  let g := (vectorGame2D S).grundy hwf hfin
  have hg' : ∀ x y,
      (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (x, y) = g (x / m, y / n) :=
    grundy_vectorGame2D_dilate hm hn hwf hfin hwf' hfin'
  rcases hp with ⟨⟨hp0, hper⟩, hmin⟩
  by_cases hp1 : p = 1
  · subst hp1
    simp only [↓reduceIte]
    refine ⟨⟨Nat.one_pos, fun ⟨x, y⟩ ↦ ?_⟩, fun p' hp' ↦ hp'.1⟩
    simp only [Prod.mk_add_mk, add_zero]
    rw [hg', hg']
    have hconst : ∀ a b, g (a, b) = g (0, b) := fun a b ↦ by
      induction a with
      | zero => rfl
      | succ a ih => simpa [Nat.add_comm] using (hper (a, b)).trans ih
    rw [hconst ((x + 1) / m), hconst (x / m)]
  · simp only [hp1, ↓reduceIte]
    have hper_mp : HasHorizPeriod ((vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin')
        (m * p) := by
      refine hasHorizPeriod_iff.mpr ⟨mul_pos hm hp0, fun x y ↦ ?_⟩
      rw [hg', hg', Nat.add_mul_div_left x p hm]
      simpa [Prod.mk_add_mk, add_zero] using hper (x / m, y / n)
    refine ⟨hper_mp, fun p' ⟨hp'0, hper'⟩ ↦ ?_⟩
    by_contra! hlt
    have hrem : p' % m = 0 := by
      by_contra hnz
      have hrem_pos : 0 < p' % m := Nat.pos_of_ne_zero hnz
      have hrem_lt : p' % m < m := Nat.mod_lt p' hm
      have hstep : ∀ x y, g (x + 1, y) = g (x, y) := by
        intro x y
        have h1 : (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * (x + 1) + p', n * y) =
            (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * (x + 1), n * y) := by
          simpa [Prod.mk_add_mk] using hper' (m * (x + 1), n * y)
        have h2 : (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin'
              (m * x + (m - 1) + p', n * y) =
            (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * x + (m - 1), n * y) := by
          simpa [Prod.mk_add_mk] using hper' (m * x + (m - 1), n * y)
        rw [hg', hg'] at h1 h2
        have hd1 : (m * (x + 1) + p') / m = x + 1 + p' / m := Nat.mul_add_div hm (x + 1) p'
        have hd0 : m * (x + 1) / m = x + 1 := Nat.mul_div_right (x + 1) hm
        have hd2 : (m * x + (m - 1)) / m = x := by
          rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
        have hd3 : (m * x + (m - 1) + p') / m = x + p' / m + 1 := by
          have hdivmod : m * (p' / m) + p' % m = p' := Nat.div_add_mod p' m
          have hdecomp : m * x + (m - 1) + p' =
              m * (x + p' / m + 1) + (p' % m - 1) := by
            rw [Nat.mul_add, Nat.mul_add, mul_one]
            zify [Nat.one_le_iff_ne_zero.mpr hm.ne',
              Nat.one_le_iff_ne_zero.mpr hrem_pos.ne']
            have hz : (m : ℤ) * (p' / m : ℕ) + (p' % m : ℕ) = (p' : ℤ) := by
              exact_mod_cast hdivmod
            linarith
          have hlt_rem : p' % m - 1 < m := by omega
          rw [hdecomp, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt_rem, add_zero]
        rw [hd1, hd0, Nat.mul_div_right y hn] at h1
        rw [hd3, hd2, Nat.mul_div_right y hn] at h2
        exact h1.symm.trans (by simpa [Nat.add_right_comm] using h2)
      have hle : p ≤ 1 := hmin 1 (hasHorizPeriod_iff.mpr ⟨Nat.one_pos, hstep⟩)
      omega
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hrem
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left hp'0
    have hk_lt : k < p := (Nat.mul_lt_mul_left hm).mp hlt
    have hk_per : HasHorizPeriod g k := by
      refine hasHorizPeriod_iff.mpr ⟨hk0, fun x y ↦ ?_⟩
      have h1 : (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * x + m * k, n * y) =
          (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * x, n * y) := by
        simpa [Prod.mk_add_mk] using hper' (m * x, n * y)
      rw [hg', hg', ← Nat.mul_add, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm,
        Nat.mul_div_right _ hn] at h1
      exact h1
    exact (hmin k hk_per).not_gt hk_lt

/-- Dilation preserves pure vertical period `1`, and multiplies any minimal pure vertical period
`q > 1` by `n`. -/
theorem isMinVertPeriod_dilateSet2D {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {S : Set (ℤ × ℤ)}
    (hwf : WellFounded (flip (vectorGame2D S).Adj)) (hfin : (vectorGame2D S).IsOutLocallyFinite)
    (hwf' : WellFounded (flip (vectorGame2D (dilateSet2D m n S)).Adj))
    (hfin' : (vectorGame2D (dilateSet2D m n S)).IsOutLocallyFinite) {q : ℕ}
    (hq : IsMinVertPeriod ((vectorGame2D S).grundy hwf hfin) q) :
    IsMinVertPeriod ((vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin')
      (if q = 1 then 1 else n * q) := by
  let g := (vectorGame2D S).grundy hwf hfin
  have hg' : ∀ x y,
      (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (x, y) = g (x / m, y / n) :=
    grundy_vectorGame2D_dilate hm hn hwf hfin hwf' hfin'
  rcases hq with ⟨hq0, hper, hmin⟩
  by_cases hq1 : q = 1
  · subst hq1
    simp only [↓reduceIte]
    refine ⟨Nat.one_pos, fun ⟨x, y⟩ ↦ ?_, fun q' hq' _ ↦ hq'⟩
    simp only [Prod.mk_add_mk, add_zero]
    rw [hg', hg']
    have hconst : ∀ a b, g (a, b) = g (a, 0) := fun a b ↦ by
      induction b with
      | zero => rfl
      | succ b ih => simpa [Nat.add_comm] using (hper (a, b)).trans ih
    rw [hconst (x / m) ((y + 1) / n), hconst (x / m) (y / n)]
  · simp only [hq1, ↓reduceIte]
    have hper_nq :
        Function.Periodic ((vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin') (0, n * q) := by
      intro ⟨x, y⟩
      simp only [Prod.mk_add_mk]
      rw [hg', hg', Nat.add_mul_div_left y q hn]
      simpa using hper (x / m, y / n)
    refine ⟨mul_pos hn hq0, hper_nq, fun q' hq'0 hper' ↦ ?_⟩
    by_contra! hlt
    have hrem : q' % n = 0 := by
      by_contra hnz
      have hrem_pos : 0 < q' % n := Nat.pos_of_ne_zero hnz
      have hrem_lt : q' % n < n := Nat.mod_lt q' hn
      have hstep : Function.Periodic g (0, 1) := by
        intro ⟨x, y⟩
        have h1 : (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * x, n * (y + 1) + q') =
            (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * x, n * (y + 1)) := by
          simpa [Prod.mk_add_mk] using hper' (m * x, n * (y + 1))
        have h2 : (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin'
              (m * x, n * y + (n - 1) + q') =
            (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * x, n * y + (n - 1)) := by
          simpa [Prod.mk_add_mk] using hper' (m * x, n * y + (n - 1))
        rw [hg', hg'] at h1 h2
        have hd1 : (n * (y + 1) + q') / n = y + 1 + q' / n := Nat.mul_add_div hn (y + 1) q'
        have hd0 : n * (y + 1) / n = y + 1 := Nat.mul_div_right (y + 1) hn
        have hd2 : (n * y + (n - 1)) / n = y := by
          rw [Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega : n - 1 < n), add_zero]
        have hd3 : (n * y + (n - 1) + q') / n = y + q' / n + 1 := by
          have hdivmod : n * (q' / n) + q' % n = q' := Nat.div_add_mod q' n
          have hdecomp : n * y + (n - 1) + q' =
              n * (y + q' / n + 1) + (q' % n - 1) := by
            rw [Nat.mul_add, Nat.mul_add, mul_one]
            zify [Nat.one_le_iff_ne_zero.mpr hn.ne',
              Nat.one_le_iff_ne_zero.mpr hrem_pos.ne']
            have hz : (n : ℤ) * (q' / n : ℕ) + (q' % n : ℕ) = (q' : ℤ) := by
              exact_mod_cast hdivmod
            linarith
          have hlt_rem : q' % n - 1 < n := by omega
          rw [hdecomp, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt_rem, add_zero]
        rw [hd1, hd0, Nat.mul_div_right x hm] at h1
        rw [hd3, hd2, Nat.mul_div_right x hm] at h2
        exact h1.symm.trans (by simpa [Nat.add_right_comm] using h2)
      have hle : q ≤ 1 := hmin 1 Nat.one_pos hstep
      omega
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hrem
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left hq'0
    have hk_lt : k < q := (Nat.mul_lt_mul_left hn).mp hlt
    have hk_per : Function.Periodic g (0, k) := by
      intro ⟨x, y⟩
      have h1 : (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * x, n * y + n * k) =
          (vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin' (m * x, n * y) := by
        simpa [Prod.mk_add_mk] using hper' (m * x, n * y)
      rw [hg', hg', ← Nat.mul_add, Nat.mul_div_right _ hm, Nat.mul_div_right _ hn,
        Nat.mul_div_right _ hn] at h1
      exact h1
    exact (hmin k hk0 hk_per).not_gt hk_lt

/-- Dilation preserves eventual horizontal period-candidate `m * p` from preperiod `m * x₀`. -/
theorem hasEventualHorizPeriod_dilateSet2D {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {S : Set (ℤ × ℤ)}
    (hwf : WellFounded (flip (vectorGame2D S).Adj)) (hfin : (vectorGame2D S).IsOutLocallyFinite)
    (hwf' : WellFounded (flip (vectorGame2D (dilateSet2D m n S)).Adj))
    (hfin' : (vectorGame2D (dilateSet2D m n S)).IsOutLocallyFinite) {x₀ p : ℕ}
    (hp : HasEventualHorizPeriod ((vectorGame2D S).grundy hwf hfin) x₀ p) :
    HasEventualHorizPeriod ((vectorGame2D (dilateSet2D m n S)).grundy hwf' hfin')
      (m * x₀) (m * p) := by
  refine hasEventualHorizPeriod_iff.mpr ⟨mul_pos hm hp.1, fun x hx y ↦ ?_⟩
  rw [grundy_vectorGame2D_dilate hm hn hwf hfin hwf' hfin',
    grundy_vectorGame2D_dilate hm hn hwf hfin hwf' hfin',
    Nat.add_mul_div_left x p hm]
  exact hp.2 (x / m) (Nat.le_div_iff_mul_le hm |>.mpr (by simpa [Nat.mul_comm] using hx)) (y / n)

end PeriodicityAndDilation

/-! ### 4. Two-move vector subtraction periodicity -/

section TwoMoveSubtraction

/-- The two-move vector subtraction set `{-u, -v}` on `Fin n → ℕ`. -/
@[expose] def twoMoveSubSet {n : ℕ} (u v : Fin n → ℕ) : Set (Fin n → ℤ) :=
  {fun i ↦ -(u i : ℤ), fun i ↦ -(v i : ℤ)}

/-- Definitional unfolding of `Digraph.twoMoveSubSet`. -/
lemma twoMoveSubSet_def {n : ℕ} (u v : Fin n → ℕ) :
    twoMoveSubSet u v = {fun i ↦ -(u i : ℤ), fun i ↦ -(v i : ℤ)} := rfl

/-- Characterization of adjacency in the two-move vector subtraction game `{-u, -v}`. -/
theorem twoMoveSubSet_adj_iff {n : ℕ} {u v x y : Fin n → ℕ} :
    (vectorGame (twoMoveSubSet u v)).Adj x y ↔ y + u = x ∨ y + v = x := by
  simp only [vectorGame_adj_iff, twoMoveSubSet, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl, h⟩
    · left; ext i; have := h i; dsimp only at this; simp only [Pi.add_apply]; omega
    · right; ext i; have := h i; dsimp only at this; simp only [Pi.add_apply]; omega
  · rintro (rfl | rfl)
    · exact ⟨fun i ↦ -(u i : ℤ), Or.inl rfl, fun i ↦ by simp⟩
    · exact ⟨fun i ↦ -(v i : ℤ), Or.inr rfl, fun i ↦ by simp⟩

/-- A two-move subtraction set `{-u, -v}` with nonzero `u, v` is a finite vector subtraction
set. -/
theorem twoMoveSubSet_isVectorSubtractionSet {n : ℕ} {u v : Fin n → ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsVectorSubtractionSet (twoMoveSubSet u v) := by
  rintro w (rfl | rfl)
  · refine ⟨fun i ↦ Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), fun h ↦ hu ?_⟩
    ext i
    have hi := congrFun h i
    simp only [Pi.zero_apply, Int.neg_eq_zero, Int.natCast_eq_zero] at hi
    exact hi
  · refine ⟨fun i ↦ Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), fun h ↦ hv ?_⟩
    ext i
    have hi := congrFun h i
    simp only [Pi.zero_apply, Int.neg_eq_zero, Int.natCast_eq_zero] at hi
    exact hi

/-- Finiteness of `Digraph.twoMoveSubSet u v`. -/
theorem twoMoveSubSet_finite {n : ℕ} (u v : Fin n → ℕ) : (twoMoveSubSet u v).Finite :=
  (Set.finite_singleton _).insert _

/-- Every position in a two-move vector subtraction game has Grundy value at most `2`. -/
theorem grundy_twoMoveSubSet_le_two {n : ℕ} {u v : Fin n → ℕ}
    (hwf : WellFounded (flip (vectorGame (twoMoveSubSet u v)).Adj))
    (hfin : (vectorGame (twoMoveSubSet u v)).IsOutLocallyFinite) (x : Fin n → ℕ) :
    (vectorGame (twoMoveSubSet u v)).grundy hwf hfin x ≤ 2 := by
  let G := vectorGame (twoMoveSubSet u v)
  have hsub : G.outNeighborSet x ⊆
      ({fun i ↦ x i - u i, fun i ↦ x i - v i} : Finset (Fin n → ℕ)) := by
    intro y hy
    rw [mem_outNeighborSet_iff, twoMoveSubSet_adj_iff] at hy
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    rcases hy with rfl | rfl
    · left; ext i; simp
    · right; ext i; simp
  have hcard : (hfin x).toFinset.card ≤ 2 := by
    have hle : (hfin x).toFinset ⊆
        ({fun i ↦ x i - u i, fun i ↦ x i - v i} : Finset (Fin n → ℕ)) := fun y hy ↦
      hsub ((hfin x).mem_toFinset.mp hy)
    exact (Finset.card_le_card hle).trans Finset.card_le_two
  by_contra! hlt
  change 2 < G.grundy hwf hfin x at hlt
  have hrange : Finset.range 3 ⊆ (hfin x).toFinset.image (G.grundy hwf hfin) := by
    intro b hb
    obtain ⟨y, hy, hgy⟩ := exists_adj_grundy_eq (b := b)
      (by rw [Finset.mem_range] at hb; omega : b < G.grundy hwf hfin x)
    exact Finset.mem_image.mpr ⟨y, (hfin x).mem_toFinset.mpr hy, hgy⟩
  have hlen := (Finset.card_le_card hrange).trans Finset.card_image_le
  rw [Finset.card_range] at hlen
  omega

/-- **Two-Move Vector Subtraction Periodicity.** In the two-move vector subtraction game
`{-u, -v}` on `Fin n → ℕ`, the Grundy function is periodic in `u + v`. -/
theorem grundy_vectorGame_twoMove_periodic {n : ℕ} {u v : Fin n → ℕ}
    (hwf : WellFounded (flip (vectorGame (twoMoveSubSet u v)).Adj))
    (hfin : (vectorGame (twoMoveSubSet u v)).IsOutLocallyFinite) :
    Function.Periodic ((vectorGame (twoMoveSubSet u v)).grundy hwf hfin) (u + v) := by
  let G := vectorGame (twoMoveSubSet u v)
  have hle2 : ∀ z, G.grundy hwf hfin z ≤ 2 := grundy_twoMoveSubSet_le_two hwf hfin
  have h01 : ∀ x : Fin n → ℕ,
      (G.grundy hwf hfin x = 0 → G.grundy hwf hfin (x + u + v) = 0) ∧
      (G.grundy hwf hfin x = 1 → G.grundy hwf hfin (x + u + v) = 1) := by
    intro x
    have hxu_adj : G.Adj (x + u) x := twoMoveSubSet_adj_iff.mpr (Or.inl rfl)
    have hxv_adj : G.Adj (x + v) x := twoMoveSubSet_adj_iff.mpr (Or.inr rfl)
    have hxuv_u : G.Adj (x + u + v) (x + u) := twoMoveSubSet_adj_iff.mpr (Or.inr rfl)
    have hxuv_v : G.Adj (x + u + v) (x + v) :=
      twoMoveSubSet_adj_iff.mpr (Or.inl (by rw [add_right_comm]))
    have hall_uv : ∀ y, G.Adj (x + u + v) y → y = x + u ∨ y = x + v := by
      intro y hy
      rw [twoMoveSubSet_adj_iff] at hy
      rcases hy with h | h
      · right; ext i; have := congrFun h i; simp only [Pi.add_apply] at this ⊢; omega
      · left; ext i; have := congrFun h i; simp only [Pi.add_apply] at this ⊢; omega
    constructor
    · intro hx0
      refine grundy_eq_iff.mpr ⟨fun y hy heq ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
      rcases hall_uv y hy with rfl | rfl
      · exact grundy_ne_of_adj hxu_adj (hx0.trans heq.symm)
      · exact grundy_ne_of_adj hxv_adj (hx0.trans heq.symm)
    · intro hx1
      have hne_u : G.grundy hwf hfin (x + u) ≠ 1 :=
        fun h ↦ grundy_ne_of_adj hxu_adj (hx1.trans h.symm)
      have hne_v : G.grundy hwf hfin (x + v) ≠ 1 :=
        fun h ↦ grundy_ne_of_adj hxv_adj (hx1.trans h.symm)
      have hex0 : G.grundy hwf hfin (x + u) = 0 ∨ G.grundy hwf hfin (x + v) = 0 := by
        by_contra! hnot
        have hu2 : G.grundy hwf hfin (x + u) = 2 := by have := hle2 (x + u); omega
        have hv2 : G.grundy hwf hfin (x + v) = 2 := by have := hle2 (x + v); omega
        obtain ⟨y1, hy1, hy1_0⟩ :=
          exists_adj_grundy_eq (b := 0) (by omega : 0 < G.grundy hwf hfin (x + u))
        obtain ⟨y2, hy2, hy2_0⟩ :=
          exists_adj_grundy_eq (b := 0) (by omega : 0 < G.grundy hwf hfin (x + v))
        obtain ⟨z, hxz, hz0⟩ := exists_adj_grundy_eq (b := 0) (by omega : 0 < G.grundy hwf hfin x)
        rw [twoMoveSubSet_adj_iff] at hxz hy1 hy2
        rcases hy1 with h1 | h1
        · have hy1_eq : y1 = x := by
            ext i; have := congrFun h1 i; simp only [Pi.add_apply] at this; omega
          rw [hy1_eq, hx1] at hy1_0
          omega
        rcases hy2 with h2 | h2
        swap
        · have hy2_eq : y2 = x := by
            ext i; have := congrFun h2 i; simp only [Pi.add_apply] at this; omega
          rw [hy2_eq, hx1] at hy2_0
          omega
        rcases hxz with hz | hz
        · have hy2_adj : G.Adj y2 z := by
            refine twoMoveSubSet_adj_iff.mpr (Or.inr ?_)
            ext i
            have hi2 := congrFun h2 i
            have hiz := congrFun hz i
            simp only [Pi.add_apply] at hi2 hiz ⊢; omega
          exact grundy_ne_of_adj hy2_adj (hz0.trans hy2_0.symm)
        · have hy1_adj : G.Adj y1 z := by
            refine twoMoveSubSet_adj_iff.mpr (Or.inl ?_)
            ext i
            have hi1 := congrFun h1 i
            have hiz := congrFun hz i
            simp only [Pi.add_apply] at hi1 hiz ⊢; omega
          exact grundy_ne_of_adj hy1_adj (hz0.trans hy1_0.symm)
      refine grundy_eq_iff.mpr ⟨fun y hy heq ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hall_uv y hy with rfl | rfl
        · exact hne_u heq
        · exact hne_v heq
      · have hb0 : b = 0 := by omega
        subst hb0
        rcases hex0 with hu0 | hv0
        · exact ⟨x + u, hxuv_u, hu0⟩
        · exact ⟨x + v, hxuv_v, hv0⟩
  intro x
  change G.grundy hwf hfin (x + (u + v)) = G.grundy hwf hfin x
  rw [← add_assoc]
  rcases Nat.lt_trichotomy (G.grundy hwf hfin x) 2 with hx2 | hx2 | hx2
  · have hcases : G.grundy hwf hfin x = 0 ∨ G.grundy hwf hfin x = 1 := by omega
    rcases hcases with hx0 | hx1
    · rw [(h01 x).1 hx0, hx0]
    · rw [(h01 x).2 hx1, hx1]
  · obtain ⟨y0, hy0, hy0_eq⟩ := exists_adj_grundy_eq (b := 0) (by omega : 0 < G.grundy hwf hfin x)
    obtain ⟨y1, hy1, hy1_eq⟩ := exists_adj_grundy_eq (b := 1) (by omega : 1 < G.grundy hwf hfin x)
    have hxy0_adj : G.Adj (x + u + v) (y0 + u + v) := by
      rw [twoMoveSubSet_adj_iff] at hy0 ⊢
      rcases hy0 with h | h
      · left; ext i; have := congrFun h i; simp only [Pi.add_apply] at this ⊢; omega
      · right; ext i; have := congrFun h i; simp only [Pi.add_apply] at this ⊢; omega
    have hxy1_adj : G.Adj (x + u + v) (y1 + u + v) := by
      rw [twoMoveSubSet_adj_iff] at hy1 ⊢
      rcases hy1 with h | h
      · left; ext i; have := congrFun h i; simp only [Pi.add_apply] at this ⊢; omega
      · right; ext i; have := congrFun h i; simp only [Pi.add_apply] at this ⊢; omega
    have hy0_per : G.grundy hwf hfin (y0 + u + v) = 0 := (h01 y0).1 hy0_eq
    have hy1_per : G.grundy hwf hfin (y1 + u + v) = 1 := (h01 y1).2 hy1_eq
    have h2 : G.grundy hwf hfin (x + u + v) = 2 := by
      have hle := hle2 (x + u + v)
      have hne0 : G.grundy hwf hfin (x + u + v) ≠ 0 :=
        fun h ↦ grundy_ne_of_adj hxy0_adj (hy0_per.trans h.symm)
      have hne1 : G.grundy hwf hfin (x + u + v) ≠ 1 :=
        fun h ↦ grundy_ne_of_adj hxy1_adj (hy1_per.trans h.symm)
      omega
    rw [h2, hx2]
  · have := hle2 x
    omega

/-- **Larsson–Saha–Yokoo Two-Move Periodicity (`2024`).** In the two-move vector subtraction
game `{-u, -v}`, `x + u + v` has the same outcome class (`IsPPosition`) as `x`. -/
theorem isPPosition_vectorGame_twoMove_periodic {n : ℕ} {u v : Fin n → ℕ}
    (hwf : WellFounded (flip (vectorGame (twoMoveSubSet u v)).Adj))
    (hfin : (vectorGame (twoMoveSubSet u v)).IsOutLocallyFinite) (x : Fin n → ℕ) :
    (vectorGame (twoMoveSubSet u v)).IsPPosition hwf (x + u + v) ↔
      (vectorGame (twoMoveSubSet u v)).IsPPosition hwf x := by
  rw [← grundy_eq_zero_iff_isPPosition (hfin := hfin),
    ← grundy_eq_zero_iff_isPPosition (hfin := hfin), add_assoc,
    grundy_vectorGame_twoMove_periodic hwf hfin x]

end TwoMoveSubtraction

/-! ### 5. Partial-function rulesets and generalized Nim-periodicity -/

section PartialFns

/-- The impartial game digraph on `V : Type*` whose options from `x` are `{y | ∃ i, f i x = some y}`
for a family of partial functions `f : ι → V → Option V`. -/
@[expose] def ofPartialFns {ι V : Type*} (f : ι → V → Option V) : Digraph V where
  Adj x y := ∃ i, f i x = some y

/-- Definitional unfolding of `Digraph.ofPartialFns`. -/
lemma ofPartialFns_def {ι V : Type*} (f : ι → V → Option V) :
    ofPartialFns f = ⟨fun x y ↦ ∃ i, f i x = some y⟩ := rfl

/-- Characterization of adjacency in `Digraph.ofPartialFns`. -/
@[simp, grind =]
theorem ofPartialFns_adj_iff {ι V : Type*} {f : ι → V → Option V} {x y : V} :
    (ofPartialFns f).Adj x y ↔ ∃ i, f i x = some y := .rfl

/-- An impartial partial-function ruleset `f : ι → V → Option V` is *Nim-periodic in `i`* if
every application of `f i` XOR-toggles the Grundy value by `1`. -/
def IsNimPeriodicIn {ι V : Type*} (f : ι → V → Option V)
    (hwf : WellFounded (flip (ofPartialFns f).Adj)) (hfin : (ofPartialFns f).IsOutLocallyFinite)
    (i : ι) : Prop :=
  ∀ x y, f i x = some y →
    (ofPartialFns f).grundy hwf hfin y = (ofPartialFns f).grundy hwf hfin x ^^^ 1

/-- Characterization of `Digraph.IsNimPeriodicIn`. -/
@[simp, grind =]
theorem isNimPeriodicIn_iff {ι V : Type*} {f : ι → V → Option V}
    {hwf : WellFounded (flip (ofPartialFns f).Adj)} {hfin : (ofPartialFns f).IsOutLocallyFinite}
    {i : ι} :
    IsNimPeriodicIn f hwf hfin i ↔
      ∀ x y, f i x = some y →
        (ofPartialFns f).grundy hwf hfin y = (ofPartialFns f).grundy hwf hfin x ^^^ 1 := .rfl

/-- Definitional unfolding of `Digraph.IsNimPeriodicIn`. -/
lemma isNimPeriodicIn_def {ι V : Type*} (f : ι → V → Option V)
    (hwf : WellFounded (flip (ofPartialFns f).Adj)) (hfin : (ofPartialFns f).IsOutLocallyFinite)
    (i : ι) :
    IsNimPeriodicIn f hwf hfin i =
      (∀ x y, f i x = some y →
        (ofPartialFns f).grundy hwf hfin y = (ofPartialFns f).grundy hwf hfin x ^^^ 1) :=
  propext isNimPeriodicIn_iff

private lemma xor_one_involution (a : ℕ) : (a ^^^ 1) ^^^ 1 = a := by
  rw [Nat.xor_assoc]
  simp

private lemma xor_one_even {a : ℕ} (ha : a % 2 = 0) : a ^^^ 1 = a + 1 := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    have h0 : a.testBit 0 = false := by simp [Nat.testBit_zero, ha]
    have h1 : (a + 1).testBit 0 = true := by simp [Nat.testBit_zero]; omega
    simp [h0, h1]
  | succ k =>
    have hpow_gt : 1 < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
    have h1 : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hpow_gt
    have hdiv : (a + 1) / 2 ^ (k + 1) = a / 2 ^ (k + 1) := by
      have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
      obtain ⟨m, hm⟩ := h2
      have hdiv_even : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
      have hpow : a / (2 * m) = (a / 2) / m := (Nat.div_div_eq_div_mul a 2 m).symm
      have hpow1 : (a + 1) / (2 * m) = ((a + 1) / 2) / m :=
        (Nat.div_div_eq_div_mul (a + 1) 2 m).symm
      rw [hm, hpow, hpow1, show (a + 1) / 2 = a / 2 by omega]
    simp [Nat.testBit_eq_decide_div_mod_eq, h1, hdiv]

private lemma xor_one_odd {a : ℕ} (ha : a % 2 = 1) : a ^^^ 1 = a - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have hm : m % 2 = 0 := by omega
  have h1 : m ^^^ 1 = m + 1 := xor_one_even hm
  rw [← h1, xor_one_involution]
  omega

private lemma xor_one_ne_self (a : ℕ) : a ^^^ 1 ≠ a := by
  by_cases ha : a % 2 = 0
  · rw [xor_one_even ha]; omega
  · rw [xor_one_odd (by omega)]; omega

private lemma xor_one_lt_of_lt_even {a b : ℕ} (ha : a % 2 = 0) (hb : b < a) :
    b ^^^ 1 < a := by
  by_cases hbe : b % 2 = 0
  · rw [xor_one_even hbe]; omega
  · rw [xor_one_odd (by omega)]; omega

private lemma xor_one_lt_of_lt_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b < a - 1) :
    b ^^^ 1 < a := by
  by_cases hbe : b % 2 = 0
  · rw [xor_one_even hbe]; omega
  · rw [xor_one_odd (by omega)]; omega

/-- **Generalized Nim-Periodicity.** If `f i` commutes with every `f j` wherever both compositions
are defined, and whenever `f i x = some y` every `j ≠ i` satisfies mutual existence of `f j x`,
`f j y`, and `f i (f j x)`, then `ofPartialFns f` is Nim-periodic in `f i`. -/
theorem isNimPeriodicIn_of_commute {ι V : Type*} {f : ι → V → Option V}
    (hwf : WellFounded (flip (ofPartialFns f).Adj)) (hfin : (ofPartialFns f).IsOutLocallyFinite)
    {i : ι}
    (hcomm : ∀ j x xj xi z₁ z₂, f j x = some xj → f i x = some xi →
      f i xj = some z₁ → f j xi = some z₂ → z₁ = z₂)
    (hdom : ∀ j, j ≠ i → ∀ x xi, f i x = some xi →
      (((f j x).isSome ↔ (f j xi).isSome) ∧ ((f j x).isSome ↔ ((f j x).bind (f i)).isSome))) :
    IsNimPeriodicIn f hwf hfin i := by
  intro x₀ y₀ hxy₀
  induction x₀ using hwf.induction generalizing y₀ with
  | h x ih =>
    let G := ofPartialFns f
    set a := G.grundy hwf hfin y₀
    have ha_xor : ∀ j xj, j ≠ i → f j x = some xj →
        ∃ yj, f i xj = some yj ∧ f j y₀ = some yj ∧
          G.grundy hwf hfin yj = G.grundy hwf hfin xj ^^^ 1 := by
      intro j xj hji hxj
      have hdomj := hdom j hji x y₀ hxy₀
      have hsome_x : (f j x).isSome := by simp [hxj]
      have hsome_bind : ((f j x).bind (f i)).isSome := hdomj.2.mp hsome_x
      have hsome_y : (f j y₀).isSome := hdomj.1.mp hsome_x
      rw [hxj, Option.bind_some, Option.isSome_iff_exists] at hsome_bind
      rw [Option.isSome_iff_exists] at hsome_y
      obtain ⟨z₁, hz₁⟩ := hsome_bind
      obtain ⟨z₂, hz₂⟩ := hsome_y
      have hz_eq : z₁ = z₂ := hcomm j x xj y₀ z₁ z₂ hxj hxy₀ hz₁ hz₂
      subst hz_eq
      exact ⟨z₁, hz₁, hz₂, ih xj (by exact ⟨j, hxj⟩) z₁ hz₁⟩
    have ha_back : ∀ j yj, j ≠ i → f j y₀ = some yj →
        ∃ xj, f j x = some xj ∧ f i xj = some yj ∧
          G.grundy hwf hfin yj = G.grundy hwf hfin xj ^^^ 1 := by
      intro j yj hji hyj
      have hdomj := hdom j hji x y₀ hxy₀
      have hsome_y : (f j y₀).isSome := by simp [hyj]
      have hsome_x : (f j x).isSome := hdomj.1.mpr hsome_y
      rw [Option.isSome_iff_exists] at hsome_x
      obtain ⟨xj, hxj⟩ := hsome_x
      obtain ⟨yj', hyj', hyj0', hgy'⟩ := ha_xor j xj hji hxj
      have hy_eq : yj' = yj := Option.some.inj (hyj0'.symm.trans hyj)
      subst hy_eq
      exact ⟨xj, hxj, hyj', hgy'⟩
    have hgx : G.grundy hwf hfin x = a ^^^ 1 := by
      refine grundy_eq_iff.mpr ⟨?_, ?_⟩
      · intro z hxz hgz
        obtain ⟨j, hj⟩ := hxz
        by_cases hji : j = i
        · subst hji
          have hz_eq : z = y₀ := Option.some.inj (hj.symm.trans hxy₀)
          subst hz_eq
          exact xor_one_ne_self a hgz.symm
        · obtain ⟨yj, -, hyj, hgy⟩ := ha_xor j z hji hj
          have hgy_eq : G.grundy hwf hfin yj = a := by rw [hgy, hgz, xor_one_involution]
          exact grundy_ne_of_adj (by exact ⟨j, hyj⟩) hgy_eq
      · intro b hb
        by_cases ha_even : a % 2 = 0
        · rw [xor_one_even ha_even] at hb
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
          · obtain ⟨yj, ⟨j, hyj⟩, hgyj⟩ :=
              exists_adj_grundy_eq (b := b ^^^ 1) (xor_one_lt_of_lt_even ha_even hlt)
            have hji : j ≠ i := by
              intro hij
              subst j
              have hrec : G.grundy hwf hfin yj = a ^^^ 1 := ih y₀ (by exact ⟨i, hxy₀⟩) yj hyj
              have := xor_one_lt_of_lt_even ha_even hlt
              rw [hrec, xor_one_even ha_even] at hgyj
              omega
            obtain ⟨xj, hxj, -, hgy⟩ := ha_back j yj hji hyj
            refine ⟨xj, ⟨j, hxj⟩, ?_⟩
            have hgxj : G.grundy hwf hfin xj = G.grundy hwf hfin yj ^^^ 1 := by
              rw [hgy, xor_one_involution]
            rw [hgxj, hgyj, xor_one_involution]
          · exact ⟨y₀, ⟨i, hxy₀⟩, rfl⟩
        · have ha_odd : a % 2 = 1 := by omega
          rw [xor_one_odd ha_odd] at hb
          obtain ⟨yj, ⟨j, hyj⟩, hgyj⟩ :=
            exists_adj_grundy_eq (b := b ^^^ 1) (xor_one_lt_of_lt_odd ha_odd hb)
          have hji : j ≠ i := by
            intro hij
            subst j
            have hrec : G.grundy hwf hfin yj = a ^^^ 1 := ih y₀ (by exact ⟨i, hxy₀⟩) yj hyj
            rw [hrec, xor_one_odd ha_odd] at hgyj
            have hb_eq : b = a := by
              calc
                b = (b ^^^ 1) ^^^ 1 := (xor_one_involution b).symm
                _ = (a - 1) ^^^ 1 := by rw [← hgyj]
                _ = a := by rw [xor_one_even (by omega)]; omega
            omega
          obtain ⟨xj, hxj, -, hgy⟩ := ha_back j yj hji hyj
          refine ⟨xj, ⟨j, hxj⟩, ?_⟩
          have hgxj : G.grundy hwf hfin xj = G.grundy hwf hfin yj ^^^ 1 := by
            rw [hgy, xor_one_involution]
          rw [hgxj, hgyj, xor_one_involution]
    change G.grundy hwf hfin y₀ = G.grundy hwf hfin x ^^^ 1
    rw [hgx, xor_one_involution]

private lemma xor_one_le_max_xor {n m : ℕ} (h : n ≤ max m (m ^^^ 1)) :
    n ^^^ 1 ≤ max m (m ^^^ 1) := by
  by_cases hm : m % 2 = 0
  · have hm1 : m ^^^ 1 = m + 1 := xor_one_even hm
    rw [hm1] at h ⊢
    have hmax : max m (m + 1) = m + 1 := by omega
    rw [hmax] at h ⊢
    by_cases hn : n % 2 = 0
    · rw [xor_one_even hn]; omega
    · rw [xor_one_odd (by omega)]; omega
  · have hm1 : m ^^^ 1 = m - 1 := xor_one_odd (by omega)
    rw [hm1] at h ⊢
    have hmax : max m (m - 1) = m := by omega
    rw [hmax] at h ⊢
    by_cases hn : n % 2 = 0
    · rw [xor_one_even hn]; omega
    · rw [xor_one_odd (by omega)]; omega

/-- **Grundy Upper Bound under Nim-Periodic Partial Functions.** If an impartial ruleset on `V`
given by `k` partial functions `f : Fin k → V → Option V` is Nim-periodic on a subset
`I : Finset (Fin k)` of size `l`, then every position has Grundy value at most
`max (k - l) ((k - l) ^^^ 1)`. -/
theorem grundy_ofPartialFns_le_of_nimPeriodic {k : ℕ} {V : Type*} (f : Fin k → V → Option V)
    (hwf : WellFounded (flip (ofPartialFns f).Adj)) (hfin : (ofPartialFns f).IsOutLocallyFinite)
    (I : Finset (Fin k)) (hI : ∀ i ∈ I, IsNimPeriodicIn f hwf hfin i) (x : V) :
    (ofPartialFns f).grundy hwf hfin x ≤ max (k - I.card) ((k - I.card) ^^^ 1) := by
  induction x using hwf.induction with
  | h x ih =>
    by_cases hex : ∃ i ∈ I, (f i x).isSome
    · obtain ⟨i, hiI, hsome⟩ := hex
      rw [Option.isSome_iff_exists] at hsome
      obtain ⟨y, hy⟩ := hsome
      have hxy : (ofPartialFns f).Adj x y := ⟨i, hy⟩
      have hflip : (ofPartialFns f).grundy hwf hfin x =
          (ofPartialFns f).grundy hwf hfin y ^^^ 1 := by
        rw [hI i hiI x y hy, xor_one_involution]
      rw [hflip]
      exact xor_one_le_max_xor (ih y hxy)
    · classical
      push Not at hex
      have hex' : ∀ i ∈ I, f i x = none := fun i hi ↦ Option.not_isSome_iff_eq_none.mp (hex i hi)
      let rem : Finset (Fin k) := Finset.univ \ I
      have hcard_rem : rem.card = k - I.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      let optSet : Finset V := rem.biUnion fun i ↦ (f i x).toFinset
      have hsub : (ofPartialFns f).outNeighborSet x ⊆ (optSet : Set V) := by
        intro y hy
        rw [mem_outNeighborSet_iff, ofPartialFns_adj_iff] at hy
        obtain ⟨i, hi⟩ := hy
        have hnotI : i ∉ I := by
          intro hmem
          have := hex' i hmem
          rw [this] at hi
          simp at hi
        exact Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotI⟩, Option.mem_toFinset.mpr hi⟩)
      have hfin_sub : (hfin x).toFinset ⊆ optSet := fun y hy ↦
        hsub ((hfin x).mem_toFinset.mp hy)
      have hopt_card : optSet.card ≤ rem.card := by
        calc
          optSet.card ≤ ∑ i ∈ rem, (f i x).toFinset.card := by
            dsimp only [optSet]
            exact Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ rem, 1 := Finset.sum_le_sum fun i _ ↦ by
            cases f i x <;> simp
          _ = rem.card := by simp
      have hle_card : (hfin x).toFinset.card ≤ k - I.card :=
        (Finset.card_le_card hfin_sub).trans (hopt_card.trans hcard_rem.le)
      have hgrundy_le : (ofPartialFns f).grundy hwf hfin x ≤ k - I.card := by
        by_contra! hlt
        have hrange : Finset.range (k - I.card + 1) ⊆
            (hfin x).toFinset.image ((ofPartialFns f).grundy hwf hfin) := by
          intro b hb
          obtain ⟨y, hy, hgy⟩ := exists_adj_grundy_eq (b := b)
            (by rw [Finset.mem_range] at hb; omega : b < (ofPartialFns f).grundy hwf hfin x)
          exact Finset.mem_image.mpr ⟨y, (hfin x).mem_toFinset.mpr hy, hgy⟩
        have hlen := (Finset.card_le_card hrange).trans Finset.card_image_le
        rw [Finset.card_range] at hlen
        omega
      exact hgrundy_le.trans (le_max_left _ _)

end PartialFns

end Digraph
