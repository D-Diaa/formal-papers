module

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Mul

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Rational Two-Player Bimatrix Games, Weyl–Vorob'ev Rationality, and Quartic Reductions

This module establishes the rational equilibrium theory of finite two-player bimatrix games under
standard Lean axioms, proves the Weyl–Vorob'ev theorem that every nonempty rational bimatrix game
admits a rational mixed Nash equilibrium, constructs the Lagrange four-square quadratic polynomial
system and single quartic sum-of-squares polynomial characterizing bimatrix Nash equilibria, and
provides explicit base cases and three-player irrationality counterexamples:

- **Canonical rational bimatrix games and bimatrix Nash equilibria**: `GameTheory.RatBimatrixGame`,
  two-player action family `GameTheory.bimatrixActionSpace`, strategic-form payoffs
  `GameTheory.bimatrixPayoff`, algebraic bimatrix Nash equilibria `GameTheory.IsBimatrixNash` over
  any preordered commutative semiring, active-support indifference characterizations
  (`GameTheory.isBimatrixNash_iff_support`), rational-to-real scalar extension invariance
  (`GameTheory.IsBimatrixNash.map_ratCast`), and equivalence over `ℝ` with
  `GameTheory.IsMixedNashEquilibrium` (`GameTheory.isBimatrixNash_real_iff_isMixedNashEquilibrium`).
- **Weyl–Vorob'ev rationality theorem**: rational descent of linear inequality feasibility from `ℝ`
  to `ℚ` via Fourier–Motzkin / Farkas duality (`GameTheory.exists_rat_mulVec_le_of_exists_real`),
  deducing that every nonempty `m × n` rational bimatrix game possesses a rational mixed-strategy
  Nash equilibrium (`GameTheory.exists_rat_isBimatrixNash`,
  `GameTheory.RatBimatrixGame.exists_rat_isNash`).
- **Lagrange four-square quadratic system and quartic sum-of-squares polynomial**: ambient variable
  dimension `GameTheory.bimatrixQuadDim m n = 9 * (m + 1) + 9 * (n + 1)` with row/column strategy
  coordinates (`GameTheory.bimatrixRowVar`, `GameTheory.bimatrixColVar`) and four-square slack
  blocks (`GameTheory.bimatrixRowSlackVar`, `GameTheory.bimatrixColSlackVar`,
  `GameTheory.bimatrixRowGapSlackVar`, `GameTheory.bimatrixColGapSlackVar`), quadratic polynomial
  list `GameTheory.bimatrixQuadPolys` of total degree at most `2`, and quartic sum-of-squares
  polynomial `GameTheory.bimatrixQuarticPoly` of total degree at most `4`
  (`GameTheory.totalDegree_bimatrixQuarticPoly_le`), together with global nonnegativity
  (`GameTheory.aeval_bimatrixQuarticPoly_nonneg`), zero-locus soundness over any strictly ordered
  commutative `ℚ`-algebra (`GameTheory.isBimatrixNash_of_aeval_bimatrixQuarticPoly_eq_zero`), and
  rational zero existence via `Nat.sum_four_squares`
  (`GameTheory.exists_rat_aeval_bimatrixQuarticPoly_eq_zero`,
  `GameTheory.exists_rat_eval_bimatrixQuarticPoly_eq_zero`).
- **Base cases, empty-action sharpness, and Nash's 3-player irrationality phenomenon**: closed-form
  rational pure Nash equilibria on `1 × (n + 1)` games
  (`GameTheory.exists_pure_rat_isBimatrixNash_one_row`), empty-action nonexistence for `0 × n` and
  `m × 0` games (`GameTheory.not_exists_isBimatrixNash_fin_zero`,
  `GameTheory.not_exists_isBimatrixNash_fin_zero_right`), and a cyclic `2 × 2 × 2` three-player
  integer-payoff game (`GameTheory.nashThreePlayerIntPayoff`) whose unique real mixed Nash
  equilibrium satisfies `(2 * p + 1) ^ 2 = 3` and therefore admits no rational mixed Nash
  equilibrium (`GameTheory.exists_three_player_int_game_no_rational_nash`).

## Main declarations

- `GameTheory.RatBimatrixGame`, `GameTheory.bimatrixActionSpace`, `GameTheory.bimatrixPayoff`,
  `GameTheory.IsBimatrixNash`, `GameTheory.RatBimatrixGame.IsNash`: canonical rational bimatrix game
  carrier, two-player payoff family, and bimatrix Nash equilibrium predicate.
- `GameTheory.isBimatrixNash_iff_support`, `GameTheory.IsBimatrixNash.map_ratCast`,
  `GameTheory.isBimatrixNash_weights_iff_isMixedNashEquilibrium`,
  `GameTheory.isBimatrixNash_real_iff_isMixedNashEquilibrium`: support indifference, rational cast
  invariance, and bridge to `GameTheory.IsMixedNashEquilibrium`.
- `GameTheory.exists_rat_mulVec_le_of_exists_real`, `GameTheory.exists_rat_isBimatrixNash`,
  `GameTheory.RatBimatrixGame.exists_rat_isNash`: rational feasibility transfer and the
  Weyl–Vorob'ev rationality theorem for two-player bimatrix games.
- `GameTheory.bimatrixQuadDim`, `GameTheory.bimatrixRowVar`, `GameTheory.bimatrixColVar`,
  `GameTheory.bimatrixQuadPolys`, `GameTheory.bimatrixQuarticPoly`,
  `GameTheory.totalDegree_bimatrixQuarticPoly_le`, `GameTheory.aeval_bimatrixQuarticPoly_nonneg`,
  `GameTheory.isBimatrixNash_of_aeval_bimatrixQuarticPoly_eq_zero`,
  `GameTheory.exists_rat_aeval_bimatrixQuarticPoly_eq_zero`,
  `GameTheory.exists_rat_eval_bimatrixQuarticPoly_eq_zero`: Lagrange four-square quadratic system
  and quartic sum-of-squares reduction.
- `GameTheory.exists_pure_rat_isBimatrixNash_one_row`,
  `GameTheory.not_exists_isBimatrixNash_fin_zero`, `GameTheory.nashThreePlayerIntPayoff`,
  `GameTheory.exists_three_player_int_game_no_rational_nash`: explicit base cases and sharpness
  counterexamples.
-/

@[expose] public section

namespace GameTheory

open scoped Matrix

/-! ### Canonical rational bimatrix games and bimatrix Nash equilibria -/

section BimatrixDefs

/-- Canonical rational two-player bimatrix game with nonempty row action set
`Fin (rowsMinusOne + 1)`, nonempty column action set `Fin (colsMinusOne + 1)`, and rational payoff
matrices `payoff1` (row player $0$) and `payoff2` (column player $1$). -/
@[ext]
structure RatBimatrixGame where
  /-- Number of row actions minus one, indexing row actions by `Fin (rowsMinusOne + 1)`. -/
  rowsMinusOne : ℕ
  /-- Number of column actions minus one, indexing column actions by `Fin (colsMinusOne + 1)`. -/
  colsMinusOne : ℕ
  /-- Rational payoff matrix $A \in \mathbb{Q}^{(m+1) \times (n+1)}$ of player $0$ (row player). -/
  payoff1 : Matrix (Fin (rowsMinusOne + 1)) (Fin (colsMinusOne + 1)) ℚ
  /-- Rational payoff matrix $B \in \mathbb{Q}^{(m+1) \times (n+1)}$ of player $1$ (column
  player). -/
  payoff2 : Matrix (Fin (rowsMinusOne + 1)) (Fin (colsMinusOne + 1)) ℚ

/-- Two-player action-space family indexed by `Fin 2` assigning `Fin m` to row player $0$ and
`Fin n` to column player $1$. -/
abbrev bimatrixActionSpace (m n : ℕ) : Fin 2 → Type :=
  Fin.cases (Fin m) (fun _ ↦ Fin n)

/-- Definitional equality for `bimatrixActionSpace`. -/
theorem bimatrixActionSpace_def (m n : ℕ) :
    bimatrixActionSpace m n = Fin.cases (Fin m) (fun _ ↦ Fin n) := rfl

/-- Row player $0$'s action type in `bimatrixActionSpace m n` is `Fin m`. -/
theorem bimatrixActionSpace_zero (m n : ℕ) : bimatrixActionSpace m n 0 = Fin m := rfl

/-- Column player $1$'s action type in `bimatrixActionSpace m n` is `Fin n`. -/
theorem bimatrixActionSpace_one (m n : ℕ) : bimatrixActionSpace m n 1 = Fin n := rfl

/-- Coordinatewise `Fintype` instance on `bimatrixActionSpace m n`. -/
instance instFintypeBimatrixActionSpace {m n : ℕ} (p : Fin 2) :
    Fintype (bimatrixActionSpace m n p) :=
  match p with
  | 0 => inferInstanceAs (Fintype (Fin m))
  | 1 => inferInstanceAs (Fintype (Fin n))

/-- Coordinatewise `DecidableEq` instance on `bimatrixActionSpace m n`. -/
instance instDecidableEqBimatrixActionSpace {m n : ℕ} (p : Fin 2) :
    DecidableEq (bimatrixActionSpace m n p) :=
  match p with
  | 0 => inferInstanceAs (DecidableEq (Fin m))
  | 1 => inferInstanceAs (DecidableEq (Fin n))

/-- Coordinatewise `Nonempty` instance on `bimatrixActionSpace m n` when `[NeZero m] [NeZero n]`. -/
instance instNonemptyBimatrixActionSpace {m n : ℕ} [NeZero m] [NeZero n] (p : Fin 2) :
    Nonempty (bimatrixActionSpace m n p) :=
  match p with
  | 0 => inferInstanceAs (Nonempty (Fin m))
  | 1 => inferInstanceAs (Nonempty (Fin n))

/-- Two-player strategic-form payoff profile on `bimatrixActionSpace m n` associated to payoff
matrices `A B : Matrix (Fin m) (Fin n) K`, assigning `A (s 0) (s 1)` to player $0$ and
`B (s 0) (s 1)` to player $1$. -/
def bimatrixPayoff {K : Type*} {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    Fin 2 → (∀ p : Fin 2, bimatrixActionSpace m n p) → K :=
  Fin.cases (fun s ↦ A (s 0) (s 1)) (fun _ s ↦ B (s 0) (s 1))

/-- Definitional equality for `bimatrixPayoff`. -/
theorem bimatrixPayoff_def {K : Type*} {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    bimatrixPayoff A B = Fin.cases (fun s ↦ A (s 0) (s 1)) (fun _ s ↦ B (s 0) (s 1)) := rfl

@[simp, grind =]
lemma bimatrixPayoff_zero {K : Type*} {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K)
    (s : ∀ p : Fin 2, bimatrixActionSpace m n p) :
    bimatrixPayoff A B 0 s = A (s 0) (s 1) := rfl

@[simp, grind =]
lemma bimatrixPayoff_one {K : Type*} {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K)
    (s : ∀ p : Fin 2, bimatrixActionSpace m n p) :
    bimatrixPayoff A B 1 s = B (s 0) (s 1) := rfl

/-- Algebraic mixed-strategy Nash equilibrium predicate for a two-player `m × n` bimatrix game
`(A, B)` over a preordered commutative semiring `K`: `x` and `y` are nonnegative probability vectors
such that every pure row action achieves at most `x ⬝ᵥ (A *ᵥ y)` against `y` and every pure column
action achieves at most `y ⬝ᵥ (Bᵀ *ᵥ x)` against `x`. -/
def IsBimatrixNash {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) (x : Fin m → K) (y : Fin n → K) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j = 1) ∧
    (∀ i, (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y)) ∧ (∀ j, (Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x))

/-- Definitional equality for `IsBimatrixNash`. -/
theorem isBimatrixNash_def {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) (x : Fin m → K) (y : Fin n → K) :
    IsBimatrixNash A B x y =
      ((∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j = 1) ∧
        (∀ i, (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y)) ∧ (∀ j, (Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x))) := rfl

@[simp, grind =]
lemma isBimatrixNash_iff {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K} :
    IsBimatrixNash A B x y ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j = 1) ∧
        (∀ i, (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y)) ∧ (∀ j, (Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x)) := Iff.rfl

/-- Row strategy coordinates are nonnegative in a bimatrix Nash equilibrium. -/
theorem IsBimatrixNash.row_nonneg {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K}
    (h : IsBimatrixNash A B x y) (i : Fin m) : 0 ≤ x i := h.1 i

/-- Row strategy coordinates sum to `1` in a bimatrix Nash equilibrium. -/
theorem IsBimatrixNash.row_sum {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K}
    (h : IsBimatrixNash A B x y) : ∑ i, x i = 1 := h.2.1

/-- Column strategy coordinates are nonnegative in a bimatrix Nash equilibrium. -/
theorem IsBimatrixNash.col_nonneg {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K}
    (h : IsBimatrixNash A B x y) (j : Fin n) : 0 ≤ y j := h.2.2.1 j

/-- Column strategy coordinates sum to `1` in a bimatrix Nash equilibrium. -/
theorem IsBimatrixNash.col_sum {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K}
    (h : IsBimatrixNash A B x y) : ∑ j, y j = 1 := h.2.2.2.1

/-- Row best-response inequality `(A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y)` in a bimatrix Nash equilibrium. -/
theorem IsBimatrixNash.row_bestResponse {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K}
    (h : IsBimatrixNash A B x y) (i : Fin m) : (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y) := h.2.2.2.2.1 i

/-- Column best-response inequality `(Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x)` in a bimatrix Nash
equilibrium. -/
theorem IsBimatrixNash.col_bestResponse {K : Type*} [CommSemiring K] [Preorder K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} {x : Fin m → K} {y : Fin n → K}
    (h : IsBimatrixNash A B x y) (j : Fin n) : (Bᵀ *ᵥ x) j ≤ y ⬝ᵥ (Bᵀ *ᵥ x) := h.2.2.2.2.2 j

/-- Rational mixed-strategy Nash equilibrium predicate on `RatBimatrixGame`. -/
def RatBimatrixGame.IsNash (G : RatBimatrixGame)
    (x : Fin (G.rowsMinusOne + 1) → ℚ) (y : Fin (G.colsMinusOne + 1) → ℚ) : Prop :=
  IsBimatrixNash G.payoff1 G.payoff2 x y

/-- Definitional equality for `RatBimatrixGame.IsNash`. -/
theorem RatBimatrixGame.isNash_def (G : RatBimatrixGame)
    (x : Fin (G.rowsMinusOne + 1) → ℚ) (y : Fin (G.colsMinusOne + 1) → ℚ) :
    G.IsNash x y = IsBimatrixNash G.payoff1 G.payoff2 x y := rfl

@[simp, grind =]
lemma RatBimatrixGame.isNash_iff {G : RatBimatrixGame}
    {x : Fin (G.rowsMinusOne + 1) → ℚ} {y : Fin (G.colsMinusOne + 1) → ℚ} :
    G.IsNash x y ↔ IsBimatrixNash G.payoff1 G.payoff2 x y := Iff.rfl

end BimatrixDefs

/-! ### Support indifference, scalar-extension invariance, and mixed-extension bridge -/

section SupportAndBridge

private lemma apply_eq_dotProduct_of_pos {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {k : ℕ} {w u : Fin k → K} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (hu_le : ∀ i, u i ≤ w ⬝ᵥ u) {i : Fin k} (hi : 0 < w i) :
    u i = w ⬝ᵥ u := by
  refine le_antisymm (hu_le i) ?_
  by_contra hlt
  push Not at hlt
  have hstrict : w ⬝ᵥ u < ∑ c : Fin k, w c * (w ⬝ᵥ u) :=
    Finset.sum_lt_sum (fun c _ ↦ mul_le_mul_of_nonneg_left (hu_le c) (hw_nn c))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hi⟩
  rw [← Finset.sum_mul, hw_sum, one_mul] at hstrict
  exact (lt_irrefl (w ⬝ᵥ u)) hstrict

/-- Active-support indifference for the row player: over a linearly ordered strictly ordered
commutative ring, every row `i` played with positive weight `0 < x i` in a bimatrix Nash
equilibrium achieves the equilibrium payoff `x ⬝ᵥ (A *ᵥ y)`. -/
theorem IsBimatrixNash.mulVec_eq_dotProduct_left {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) K}
    {x : Fin m → K} {y : Fin n → K} (h : IsBimatrixNash A B x y) {i : Fin m} (hi : 0 < x i) :
    (A *ᵥ y) i = x ⬝ᵥ (A *ᵥ y) :=
  apply_eq_dotProduct_of_pos h.row_nonneg h.row_sum h.row_bestResponse hi

/-- Active-support indifference for the column player: over a linearly ordered strictly ordered
commutative ring, every column `j` played with positive weight `0 < y j` in a bimatrix Nash
equilibrium achieves the equilibrium payoff `y ⬝ᵥ (Bᵀ *ᵥ x)`. -/
theorem IsBimatrixNash.mulVec_eq_dotProduct_right {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) K}
    {x : Fin m → K} {y : Fin n → K} (h : IsBimatrixNash A B x y) {j : Fin n} (hj : 0 < y j) :
    (Bᵀ *ᵥ x) j = y ⬝ᵥ (Bᵀ *ᵥ x) :=
  apply_eq_dotProduct_of_pos h.col_nonneg h.col_sum h.col_bestResponse hj

/-- **Support indifference characterization of bimatrix Nash equilibrium**: over a linearly ordered
strictly ordered commutative ring `K`, `(x, y)` satisfies `IsBimatrixNash A B x y` if and only if
`x` and `y` are nonnegative probability vectors and every active pure action (`0 < x i`, resp.
`0 < y j`) weakly dominates every alternative pure action against the opponent's mixed strategy. -/
theorem isBimatrixNash_iff_support {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) K}
    {x : Fin m → K} {y : Fin n → K} :
    IsBimatrixNash A B x y ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j = 1) ∧
        (∀ i, 0 < x i → ∀ i', (A *ᵥ y) i' ≤ (A *ᵥ y) i) ∧
        (∀ j, 0 < y j → ∀ j', (Bᵀ *ᵥ x) j' ≤ (Bᵀ *ᵥ x) j) := by
  constructor
  · intro h
    refine ⟨h.row_nonneg, h.row_sum, h.col_nonneg, h.col_sum,
      fun i hi i' ↦ (h.mulVec_eq_dotProduct_left hi).symm ▸ h.row_bestResponse i',
      fun j hj j' ↦ (h.mulVec_eq_dotProduct_right hj).symm ▸ h.col_bestResponse j'⟩
  · rintro ⟨hx_nn, hx_sum, hy_nn, hy_sum, hx_supp, hy_supp⟩
    have hdom {k : ℕ} {w u : Fin k → K} (hw_nn : ∀ c, 0 ≤ w c) (hw_sum : ∑ c, w c = 1)
        (hsupp : ∀ c, 0 < w c → ∀ c', u c' ≤ u c) (c' : Fin k) : u c' ≤ w ⬝ᵥ u := by
      have hconst : u c' = ∑ c : Fin k, w c * u c' := by rw [← Finset.sum_mul, hw_sum, one_mul]
      rw [hconst, dotProduct]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      by_cases hc0 : w c = 0
      · simp [hc0]
      · exact mul_le_mul_of_nonneg_left
          (hsupp c (lt_of_le_of_ne (hw_nn c) (Ne.symm hc0)) c') (hw_nn c)
    exact ⟨hx_nn, hx_sum, hy_nn, hy_sum, hdom hx_nn hx_sum hx_supp, hdom hy_nn hy_sum hy_supp⟩

/-- **Scalar-extension invariance from `ℚ` to `ℝ`**: a rational strategy pair `(x, y)` is a bimatrix
Nash equilibrium of `(A, B)` over `ℚ` if and only if its coordinatewise real cast is a bimatrix Nash
equilibrium of `(A.map Rat.cast, B.map Rat.cast)` over `ℝ`. -/
theorem IsBimatrixNash.map_ratCast {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℚ}
    {x : Fin m → ℚ} {y : Fin n → ℚ} :
    IsBimatrixNash A B x y ↔
      IsBimatrixNash (A.map (Rat.cast : ℚ → ℝ)) (B.map (Rat.cast : ℚ → ℝ))
        (fun i ↦ (x i : ℝ)) (fun j ↦ (y j : ℝ)) := by
  have hAy (i : Fin m) :
      ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j ↦ (y j : ℝ)) i = ((A *ᵥ y) i : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  have hBx (j : Fin n) :
      ((B.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ fun i ↦ (x i : ℝ)) j = ((Bᵀ *ᵥ x) j : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  have hxAy :
      (fun i ↦ (x i : ℝ)) ⬝ᵥ ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j ↦ (y j : ℝ)) =
        ((x ⬝ᵥ (A *ᵥ y) : ℚ) : ℝ) := by simp [dotProduct, hAy]
  have hyBx :
      (fun j ↦ (y j : ℝ)) ⬝ᵥ ((B.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ fun i ↦ (x i : ℝ)) =
        ((y ⬝ᵥ (Bᵀ *ᵥ x) : ℚ) : ℝ) := by simp [dotProduct, hBx]
  have hx_sum : (∑ i : Fin m, (x i : ℝ) = 1) ↔ ∑ i : Fin m, x i = 1 := by
    rw [← Rat.cast_sum, ← Rat.cast_one, Rat.cast_inj]
  have hy_sum : (∑ j : Fin n, (y j : ℝ) = 1) ↔ ∑ j : Fin n, y j = 1 := by
    rw [← Rat.cast_sum, ← Rat.cast_one, Rat.cast_inj]
  simp only [isBimatrixNash_iff, hAy, hBx, hxAy, hyBx, Rat.cast_nonneg, hx_sum, hy_sum,
    Rat.cast_le]

private def bimatrixProfileEquiv (m n : ℕ) :
    (∀ p : Fin 2, bimatrixActionSpace m n p) ≃ Fin m × Fin n where
  toFun s := (s 0, s 1)
  invFun ij := Fin.cases ij.1 (fun _ ↦ ij.2)
  left_inv s := by ext p; fin_cases p <;> rfl
  right_inv _ := rfl

private lemma mixedPayoff_bimatrixPayoff_zero {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (σ : ∀ p : Fin 2, Convexity.StdSimplex ℝ (bimatrixActionSpace m n p)) :
    mixedPayoff (bimatrixPayoff A B) 0 σ =
      ⇑(σ 0).weights ⬝ᵥ (A *ᵥ ⇑(σ 1).weights) := by
  rw [mixedPayoff_apply, ← (bimatrixProfileEquiv m n).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (σ 0).weights i * (σ 1).weights j * A i j = (σ 0).weights i * (A i j * (σ 1).weights j)
  ring

private lemma mixedPayoff_bimatrixPayoff_one {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (σ : ∀ p : Fin 2, Convexity.StdSimplex ℝ (bimatrixActionSpace m n p)) :
    mixedPayoff (bimatrixPayoff A B) 1 σ =
      ⇑(σ 1).weights ⬝ᵥ (Bᵀ *ᵥ ⇑(σ 0).weights) := by
  rw [mixedPayoff_apply, ← (bimatrixProfileEquiv m n).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [Fin.prod_univ_two, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  change (σ 0).weights i * (σ 1).weights j * B i j = (σ 1).weights j * (B i j * (σ 0).weights i)
  ring

/-- For any mixed-strategy simplex profile `σ` on `bimatrixActionSpace m n`, its weight vectors
`(⇑(σ 0).weights, ⇑(σ 1).weights)` form a bimatrix Nash equilibrium of `(A, B)` if and only if `σ`
satisfies `IsMixedNashEquilibrium (bimatrixPayoff A B) σ`. -/
theorem isBimatrixNash_weights_iff_isMixedNashEquilibrium {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ)
    (σ : ∀ p : Fin 2, Convexity.StdSimplex ℝ (bimatrixActionSpace m n p)) :
    IsBimatrixNash A B ⇑(σ 0).weights ⇑(σ 1).weights ↔
      IsMixedNashEquilibrium (bimatrixPayoff A B) σ := by
  rw [isMixedNashEquilibrium_iff_pure, Fin.forall_fin_two]
  have hsingle_vec {k : ℕ} (c : Fin k) :
      (⇑(Convexity.StdSimplex.single (R := ℝ) c).weights : Fin k → ℝ) = Pi.single c 1 := by
    ext d; simp [Convexity.StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply,
      eq_comm]
  have hp0 (i : Fin m) :
      mixedPayoff (bimatrixPayoff A B) 0
          (Function.update σ 0 (Convexity.StdSimplex.single (X := bimatrixActionSpace m n 0) i)) =
        (A *ᵥ ⇑(σ 1).weights) i := by
    rw [mixedPayoff_bimatrixPayoff_zero]
    have h0 : Function.update σ 0
        (Convexity.StdSimplex.single (X := bimatrixActionSpace m n 0) i) 0 =
        Convexity.StdSimplex.single (X := bimatrixActionSpace m n 0) i :=
      Function.update_self 0 _ σ
    have h1 : Function.update σ 0
        (Convexity.StdSimplex.single (X := bimatrixActionSpace m n 0) i) 1 = σ 1 :=
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
    rw [h0, h1]
    change ⇑(Convexity.StdSimplex.single (R := ℝ) i).weights ⬝ᵥ (A *ᵥ ⇑(σ 1).weights) = _
    rw [hsingle_vec i]
    simp [dotProduct, Pi.single_apply]
  have hp1 (j : Fin n) :
      mixedPayoff (bimatrixPayoff A B) 1
          (Function.update σ 1 (Convexity.StdSimplex.single (X := bimatrixActionSpace m n 1) j)) =
        (Bᵀ *ᵥ ⇑(σ 0).weights) j := by
    rw [mixedPayoff_bimatrixPayoff_one]
    have h1 : Function.update σ 1
        (Convexity.StdSimplex.single (X := bimatrixActionSpace m n 1) j) 1 =
        Convexity.StdSimplex.single (X := bimatrixActionSpace m n 1) j :=
      Function.update_self 1 _ σ
    have h0 : Function.update σ 1
        (Convexity.StdSimplex.single (X := bimatrixActionSpace m n 1) j) 0 = σ 0 :=
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
    rw [h1, h0]
    change ⇑(Convexity.StdSimplex.single (R := ℝ) j).weights ⬝ᵥ (Bᵀ *ᵥ ⇑(σ 0).weights) = _
    rw [hsingle_vec j]
    simp [dotProduct, Pi.single_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hp0 i, mixedPayoff_bimatrixPayoff_zero]; exact h.row_bestResponse i
    · rw [hp1 j, mixedPayoff_bimatrixPayoff_one]; exact h.col_bestResponse j
  · rintro ⟨h0, h1⟩
    refine ⟨(σ 0).weights_nonneg, (σ 0).total_of_fintype, (σ 1).weights_nonneg,
      (σ 1).total_of_fintype, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := h0 i; rwa [hp0 i, mixedPayoff_bimatrixPayoff_zero] at hi
    · have hj := h1 j; rwa [hp1 j, mixedPayoff_bimatrixPayoff_one] at hj

/-- **Bridge between real `IsBimatrixNash` and `IsMixedNashEquilibrium`**: real vectors
`x : Fin m → ℝ` and `y : Fin n → ℝ` satisfy `IsBimatrixNash A B x y` if and only if they arise as
the weight vectors of a mixed-strategy Nash equilibrium `σ` of `bimatrixPayoff A B` on
`bimatrixActionSpace m n`. -/
theorem isBimatrixNash_real_iff_isMixedNashEquilibrium {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {x : Fin m → ℝ} {y : Fin n → ℝ} :
    IsBimatrixNash A B x y ↔
      ∃ σ : ∀ p : Fin 2, Convexity.StdSimplex ℝ (bimatrixActionSpace m n p),
        ⇑(σ 0).weights = x ∧ ⇑(σ 1).weights = y ∧
          IsMixedNashEquilibrium (bimatrixPayoff A B) σ := by
  constructor
  · intro h
    obtain ⟨σ₀, hσ₀⟩ :=
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨h.row_nonneg, h.row_sum⟩
    obtain ⟨σ₁, hσ₁⟩ :=
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨h.col_nonneg, h.col_sum⟩
    let σ : ∀ p : Fin 2, Convexity.StdSimplex ℝ (bimatrixActionSpace m n p) :=
      Fin.cases σ₀ (fun _ ↦ σ₁)
    have h0 : ⇑(σ 0).weights = x := hσ₀
    have h1 : ⇑(σ 1).weights = y := hσ₁
    refine ⟨σ, h0, h1, (isBimatrixNash_weights_iff_isMixedNashEquilibrium A B σ).mp ?_⟩
    rwa [h0, h1]
  · rintro ⟨σ, rfl, rfl, hσ⟩
    exact (isBimatrixNash_weights_iff_isMixedNashEquilibrium A B σ).mpr hσ

end SupportAndBridge

/-! ### Weyl–Vorob'ev rationality theorem for two-player bimatrix games -/

section WeylVorobev

/-- **Rational feasibility transfer from `ℝ` to `ℚ`**: if a finite system of linear inequalities
`M *ᵥ z ≤ rhs` with rational matrix `M : Matrix R C ℚ` and rational right-hand side `rhs : R → ℚ`
admits a real solution `z_ℝ : C → ℝ` after scalar extension to `ℝ`, then it admits a rational
solution `z_ℚ : C → ℚ`. -/
theorem exists_rat_mulVec_le_of_exists_real {R C : Type*} [Finite R] [Fintype C]
    (M : Matrix R C ℚ) (rhs : R → ℚ)
    (hreal : ∃ z : C → ℝ, (M.map (Rat.cast : ℚ → ℝ)) *ᵥ z ≤ fun r ↦ (rhs r : ℝ)) :
    ∃ z : C → ℚ, M *ᵥ z ≤ rhs := by
  let _ := Fintype.ofFinite R
  by_contra hno
  rw [M.exists_mulVec_le_iff_not_exists_dual rhs, not_not] at hno
  obtain ⟨w, hw, hMw, hwrhs⟩ := hno
  obtain ⟨z, hz⟩ := hreal
  let wR : R → ℝ := fun r ↦ (w r : ℝ)
  let MR : Matrix R C ℝ := M.map (Rat.cast : ℚ → ℝ)
  let rhsR : R → ℝ := fun r ↦ (rhs r : ℝ)
  have hwR : ∀ r, 0 ≤ wR r := fun r ↦ Rat.cast_nonneg.mpr (hw r)
  have hMwR : MRᵀ *ᵥ wR = 0 := by
    ext c
    rw [Pi.zero_apply]
    have hc : ((Mᵀ *ᵥ w) c : ℝ) = 0 := by rw [congrFun hMw c, Pi.zero_apply, Rat.cast_zero]
    simpa only [MR, wR, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Rat.cast_sum, Rat.cast_mul] using hc
  have hwrhsR : wR ⬝ᵥ rhsR < 0 := by
    have hcast : wR ⬝ᵥ rhsR = ((w ⬝ᵥ rhs : ℚ) : ℝ) := by simp [wR, rhsR, dotProduct]
    exact hcast ▸ Rat.cast_lt_zero.mpr hwrhs
  have hle : wR ⬝ᵥ (MR *ᵥ z) ≤ wR ⬝ᵥ rhsR :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hz r) (hwR r)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMwR, zero_dotProduct] at hle
  exact not_lt_of_ge hle hwrhsR

/-- Equivalence between real feasibility and rational feasibility for a finite rational linear
inequality system `M *ᵥ z ≤ rhs`. -/
theorem exists_real_mulVec_le_iff_exists_rat {R C : Type*} [Finite R] [Fintype C]
    (M : Matrix R C ℚ) (rhs : R → ℚ) :
    (∃ z : C → ℝ, (M.map (Rat.cast : ℚ → ℝ)) *ᵥ z ≤ fun r ↦ (rhs r : ℝ)) ↔
      ∃ z : C → ℚ, M *ᵥ z ≤ rhs := by
  refine ⟨exists_rat_mulVec_le_of_exists_real M rhs, fun ⟨z, hz⟩ ↦ ⟨fun c ↦ (z c : ℝ), fun r ↦ ?_⟩⟩
  have hr : ((M *ᵥ z) r : ℝ) ≤ (rhs r : ℝ) := Rat.cast_le.mpr (hz r)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul] using hr

private abbrev SupportCol (m n : ℕ) : Type := Fin m ⊕ Fin n ⊕ Bool

private abbrev SupportRow (m n : ℕ) : Type :=
  (Fin m × Bool × Bool) ⊕ (Fin n × Bool × Bool) ⊕ (Bool × Bool)

private def supportMatrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n)) :
    Matrix (SupportRow m n) (SupportCol m n) ℚ :=
  Matrix.of fun r c ↦
    match r with
    | Sum.inl (i, false, false) => match c with | Sum.inl i' => if i' = i then -1 else 0 | _ => 0
    | Sum.inl (i, false, true) =>
        if i ∉ S₁ then match c with | Sum.inl i' => if i' = i then 1 else 0 | _ => 0 else 0
    | Sum.inl (i, true, false) =>
        match c with
        | Sum.inr (Sum.inl j) => A i j
        | Sum.inr (Sum.inr false) => -1
        | _ => 0
    | Sum.inl (i, true, true) =>
        if i ∈ S₁ then
          match c with
          | Sum.inr (Sum.inl j) => -A i j
          | Sum.inr (Sum.inr false) => 1
          | _ => 0
        else 0
    | Sum.inr (Sum.inl (j, false, false)) =>
        match c with | Sum.inr (Sum.inl j') => if j' = j then -1 else 0 | _ => 0
    | Sum.inr (Sum.inl (j, false, true)) =>
        if j ∉ S₂ then
          match c with | Sum.inr (Sum.inl j') => if j' = j then 1 else 0 | _ => 0
        else 0
    | Sum.inr (Sum.inl (j, true, false)) =>
        match c with
        | Sum.inl i => B i j
        | Sum.inr (Sum.inr true) => -1
        | _ => 0
    | Sum.inr (Sum.inl (j, true, true)) =>
        if j ∈ S₂ then
          match c with
          | Sum.inl i => -B i j
          | Sum.inr (Sum.inr true) => 1
          | _ => 0
        else 0
    | Sum.inr (Sum.inr (false, false)) => match c with | Sum.inl _ => 1 | _ => 0
    | Sum.inr (Sum.inr (false, true)) => match c with | Sum.inl _ => -1 | _ => 0
    | Sum.inr (Sum.inr (true, false)) => match c with | Sum.inr (Sum.inl _) => 1 | _ => 0
    | Sum.inr (Sum.inr (true, true)) => match c with | Sum.inr (Sum.inl _) => -1 | _ => 0

private def supportRhs (m n : ℕ) : SupportRow m n → ℚ
  | Sum.inr (Sum.inr (false, false)) => 1
  | Sum.inr (Sum.inr (false, true)) => -1
  | Sum.inr (Sum.inr (true, false)) => 1
  | Sum.inr (Sum.inr (true, true)) => -1
  | _ => 0

private lemma supportMatrix_mulVec_le_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Algebra ℚ K] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n)) (z : SupportCol m n → K) :
    ((supportMatrix A B S₁ S₂).map (algebraMap ℚ K)) *ᵥ z ≤
        (fun r ↦ algebraMap ℚ K (supportRhs m n r)) ↔
      let x : Fin m → K := fun i ↦ z (Sum.inl i)
      let y : Fin n → K := fun j ↦ z (Sum.inr (Sum.inl j))
      let α : K := z (Sum.inr (Sum.inr false))
      let β : K := z (Sum.inr (Sum.inr true))
      let AK : Matrix (Fin m) (Fin n) K := A.map (algebraMap ℚ K)
      let BK : Matrix (Fin m) (Fin n) K := B.map (algebraMap ℚ K)
      (∀ i, 0 ≤ x i) ∧ (∀ i ∉ S₁, x i ≤ 0) ∧ (∑ i, x i = 1) ∧
        (∀ j, 0 ≤ y j) ∧ (∀ j ∉ S₂, y j ≤ 0) ∧ (∑ j, y j = 1) ∧
        (∀ i, (AK *ᵥ y) i ≤ α) ∧ (∀ i ∈ S₁, α ≤ (AK *ᵥ y) i) ∧
        (∀ j, (BKᵀ *ᵥ x) j ≤ β) ∧ (∀ j ∈ S₂, β ≤ (BKᵀ *ᵥ x) j) := by
  dsimp only
  let x : Fin m → K := fun i ↦ z (Sum.inl i)
  let y : Fin n → K := fun j ↦ z (Sum.inr (Sum.inl j))
  let α : K := z (Sum.inr (Sum.inr false))
  let β : K := z (Sum.inr (Sum.inr true))
  let AK : Matrix (Fin m) (Fin n) K := A.map (algebraMap ℚ K)
  let BK : Matrix (Fin m) (Fin n) K := B.map (algebraMap ℚ K)
  let rowLe (r : SupportRow m n) : Prop :=
    (((supportMatrix A B S₁ S₂).map (algebraMap ℚ K)) *ᵥ z) r ≤
      algebraMap ℚ K (supportRhs m n r)
  have heval (r : SupportRow m n) :
      rowLe r ↔
        (∑ i : Fin m, algebraMap ℚ K (supportMatrix A B S₁ S₂ r (Sum.inl i)) * x i) +
          (∑ j : Fin n, algebraMap ℚ K (supportMatrix A B S₁ S₂ r (Sum.inr (Sum.inl j))) * y j) +
          (algebraMap ℚ K (supportMatrix A B S₁ S₂ r (Sum.inr (Sum.inr true))) * β +
            algebraMap ℚ K (supportMatrix A B S₁ S₂ r (Sum.inr (Sum.inr false))) * α) ≤
          algebraMap ℚ K (supportRhs m n r) := by
    simp only [rowLe, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool,
      Matrix.map_apply, x, y, α, β, add_assoc]
  have hi0 (i : Fin m) : rowLe (Sum.inl (i, false, false)) ↔ 0 ≤ x i := by
    rw [heval]; simp [supportMatrix, supportRhs, apply_ite (algebraMap ℚ K)]
  have hi1 (i : Fin m) : rowLe (Sum.inl (i, false, true)) ↔ (i ∉ S₁ → x i ≤ 0) := by
    rw [heval]
    by_cases hi : i ∈ S₁ <;> simp [supportMatrix, supportRhs, hi, apply_ite (algebraMap ℚ K)]
  have hi2 (i : Fin m) : rowLe (Sum.inl (i, true, false)) ↔ (AK *ᵥ y) i ≤ α := by
    rw [heval]
    simp only [supportMatrix, supportRhs, Matrix.of_apply, map_zero, map_neg, map_one, zero_mul,
      Finset.sum_const_zero, zero_add, neg_one_mul, AK, Matrix.mulVec, dotProduct,
      Matrix.map_apply]
    constructor <;> intro h <;> linarith
  have hi3 (i : Fin m) : rowLe (Sum.inl (i, true, true)) ↔ (i ∈ S₁ → α ≤ (AK *ᵥ y) i) := by
    rw [heval]
    by_cases hi : i ∈ S₁
    · simp only [supportMatrix, supportRhs, hi, ↓reduceIte, Matrix.of_apply, map_zero, map_neg,
        map_one, zero_mul, Finset.sum_const_zero, zero_add, one_mul, neg_mul,
        Finset.sum_neg_distrib, AK, Matrix.mulVec, dotProduct, Matrix.map_apply, true_implies]
      constructor <;> intro h <;> linarith
    · simp [supportMatrix, supportRhs, hi]
  have hj0 (j : Fin n) : rowLe (Sum.inr (Sum.inl (j, false, false))) ↔ 0 ≤ y j := by
    rw [heval]; simp [supportMatrix, supportRhs, apply_ite (algebraMap ℚ K)]
  have hj1 (j : Fin n) : rowLe (Sum.inr (Sum.inl (j, false, true))) ↔ (j ∉ S₂ → y j ≤ 0) := by
    rw [heval]
    by_cases hj : j ∈ S₂ <;> simp [supportMatrix, supportRhs, hj, apply_ite (algebraMap ℚ K)]
  have hj2 (j : Fin n) : rowLe (Sum.inr (Sum.inl (j, true, false))) ↔ (BKᵀ *ᵥ x) j ≤ β := by
    rw [heval]
    simp only [supportMatrix, supportRhs, Matrix.of_apply, map_zero, map_neg, map_one, zero_mul,
      Finset.sum_const_zero, add_zero, neg_one_mul, BK, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.map_apply]
    constructor <;> intro h <;> linarith
  have hj3 (j : Fin n) :
      rowLe (Sum.inr (Sum.inl (j, true, true))) ↔ (j ∈ S₂ → β ≤ (BKᵀ *ᵥ x) j) := by
    rw [heval]
    by_cases hj : j ∈ S₂
    · simp only [supportMatrix, supportRhs, hj, ↓reduceIte, Matrix.of_apply, map_zero, map_neg,
        map_one, zero_mul, Finset.sum_const_zero, add_zero, one_mul, neg_mul,
        Finset.sum_neg_distrib, BK, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.map_apply, true_implies]
      constructor <;> intro h <;> linarith
    · simp [supportMatrix, supportRhs, hj]
  have hs0 : rowLe (Sum.inr (Sum.inr (false, false))) ↔ ∑ i, x i ≤ 1 := by
    rw [heval]; simp [supportMatrix, supportRhs]
  have hs1 : rowLe (Sum.inr (Sum.inr (false, true))) ↔ 1 ≤ ∑ i, x i := by
    rw [heval]
    simp only [supportMatrix, supportRhs, Matrix.of_apply, map_neg, map_one, map_zero, neg_one_mul,
      Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, neg_le_neg_iff]
  have hs2 : rowLe (Sum.inr (Sum.inr (true, false))) ↔ ∑ j, y j ≤ 1 := by
    rw [heval]; simp [supportMatrix, supportRhs]
  have hs3 : rowLe (Sum.inr (Sum.inr (true, true))) ↔ 1 ≤ ∑ j, y j := by
    rw [heval]
    simp only [supportMatrix, supportRhs, Matrix.of_apply, map_neg, map_one, map_zero, neg_one_mul,
      Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add, neg_le_neg_iff]
  change (∀ r, rowLe r) ↔ _
  constructor
  · intro h
    exact ⟨fun i ↦ (hi0 i).mp (h _), fun i hi ↦ (hi1 i).mp (h _) hi,
      le_antisymm (hs0.mp (h _)) (hs1.mp (h _)),
      fun j ↦ (hj0 j).mp (h _), fun j hj ↦ (hj1 j).mp (h _) hj,
      le_antisymm (hs2.mp (h _)) (hs3.mp (h _)),
      fun i ↦ (hi2 i).mp (h _), fun i hi ↦ (hi3 i).mp (h _) hi,
      fun j ↦ (hj2 j).mp (h _), fun j hj ↦ (hj3 j).mp (h _) hj⟩
  · rintro ⟨hx0, hx1, hxs, hy0, hy1, hys, hA0, hA1, hB0, hB1⟩ r
    rcases r with ⟨i, _ | _, _ | _⟩ | ⟨j, _ | _, _ | _⟩ | ⟨_ | _, _ | _⟩
    · exact (hi0 i).mpr (hx0 i)
    · exact (hi1 i).mpr (hx1 i)
    · exact (hi2 i).mpr (hA0 i)
    · exact (hi3 i).mpr (hA1 i)
    · exact (hj0 j).mpr (hy0 j)
    · exact (hj1 j).mpr (hy1 j)
    · exact (hj2 j).mpr (hB0 j)
    · exact (hj3 j).mpr (hB1 j)
    · exact hs0.mpr hxs.le
    · exact hs1.mpr hxs.ge
    · exact hs2.mpr hys.le
    · exact hs3.mpr hys.ge

/-- **Weyl–Vorob'ev rationality theorem for two-player bimatrix games**: every finite two-player
bimatrix game with nonempty row and column action sets (`[NeZero m] [NeZero n]`) and rational
payoff matrices `A B : Matrix (Fin m) (Fin n) ℚ` admits a rational mixed-strategy Nash equilibrium
`(x, y)` with `x : Fin m → ℚ` and `y : Fin n → ℚ`. -/
theorem exists_rat_isBimatrixNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) :
    ∃ (x : Fin m → ℚ) (y : Fin n → ℚ), IsBimatrixNash A B x y := by
  classical
  let AR : Matrix (Fin m) (Fin n) ℝ := A.map (Rat.cast : ℚ → ℝ)
  let BR : Matrix (Fin m) (Fin n) ℝ := B.map (Rat.cast : ℚ → ℝ)
  obtain ⟨σ, hσ⟩ := exists_isMixedNashEquilibrium (bimatrixPayoff AR BR)
  let xR : Fin m → ℝ := ⇑(σ 0).weights
  let yR : Fin n → ℝ := ⇑(σ 1).weights
  have hNashR : IsBimatrixNash AR BR xR yR :=
    (isBimatrixNash_weights_iff_isMixedNashEquilibrium AR BR σ).mpr hσ
  let S₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < xR i
  let S₂ : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < yR j
  let zR : SupportCol m n → ℝ := fun c ↦
    match c with
    | Sum.inl i => xR i
    | Sum.inr (Sum.inl j) => yR j
    | Sum.inr (Sum.inr false) => xR ⬝ᵥ (AR *ᵥ yR)
    | Sum.inr (Sum.inr true) => yR ⬝ᵥ (BRᵀ *ᵥ xR)
  have halgR : (algebraMap ℚ ℝ : ℚ → ℝ) = Rat.cast := rfl
  have hzR : ((supportMatrix A B S₁ S₂).map (Rat.cast : ℚ → ℝ)) *ᵥ zR ≤
      fun r ↦ (supportRhs m n r : ℝ) := by
    rw [← halgR, supportMatrix_mulVec_le_iff]
    refine ⟨hNashR.row_nonneg,
      fun i hi ↦ not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩),
      hNashR.row_sum, hNashR.col_nonneg,
      fun j hj ↦ not_lt.mp fun hpos ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩),
      hNashR.col_sum, hNashR.row_bestResponse,
      fun i hi ↦ (hNashR.mulVec_eq_dotProduct_left (Finset.mem_filter.mp hi).2).ge,
      hNashR.col_bestResponse,
      fun j hj ↦ (hNashR.mulVec_eq_dotProduct_right (Finset.mem_filter.mp hj).2).ge⟩
  obtain ⟨zQ, hzQ⟩ :=
    exists_rat_mulVec_le_of_exists_real (supportMatrix A B S₁ S₂) (supportRhs m n) ⟨zR, hzR⟩
  have hzQ' : ((supportMatrix A B S₁ S₂).map (algebraMap ℚ ℚ)) *ᵥ zQ ≤
      fun r ↦ algebraMap ℚ ℚ (supportRhs m n r) := by
    simpa [show (algebraMap ℚ ℚ : ℚ → ℚ) = id from rfl] using hzQ
  rw [supportMatrix_mulVec_le_iff] at hzQ'
  have hAQ : A.map (algebraMap ℚ ℚ) = A := by ext i j; rfl
  have hBQ : B.map (algebraMap ℚ ℚ) = B := by ext i j; rfl
  rw [hAQ, hBQ] at hzQ'
  rcases hzQ' with
    ⟨hx_nn, hx_out, hx_sum, hy_nn, hy_out, hy_sum, hAy_le, hAy_ge, hBx_le, hBx_ge⟩
  refine ⟨fun i ↦ zQ (Sum.inl i), fun j ↦ zQ (Sum.inr (Sum.inl j)),
    isBimatrixNash_iff_support.mpr ⟨hx_nn, hx_sum, hy_nn, hy_sum, ?_, ?_⟩⟩
  · intro i hi i'
    exact (hAy_le i').trans (hAy_ge i (by_contra fun hnot ↦ not_le_of_gt hi (hx_out i hnot)))
  · intro j hj j'
    exact (hBx_le j').trans (hBx_ge j (by_contra fun hnot ↦ not_le_of_gt hj (hy_out j hnot)))

/-- Every `RatBimatrixGame` admits a rational mixed-strategy Nash equilibrium. -/
theorem RatBimatrixGame.exists_rat_isNash (G : RatBimatrixGame) :
    ∃ (x : Fin (G.rowsMinusOne + 1) → ℚ) (y : Fin (G.colsMinusOne + 1) → ℚ), G.IsNash x y :=
  exists_rat_isBimatrixNash G.payoff1 G.payoff2

end WeylVorobev

/-! ### Lagrange four-square quadratic system and quartic sum-of-squares reduction -/

section QuarticReduction

/-- Ambient polynomial variable count `9 * (m + 1) + 9 * (n + 1)` for the Lagrange four-square
quadratic system encoding Nash equilibria of an `(m + 1) × (n + 1)` bimatrix game. -/
def bimatrixQuadDim (m n : ℕ) : ℕ := 9 * (m + 1) + 9 * (n + 1)

/-- Definitional formula for `bimatrixQuadDim`. -/
@[grind =]
theorem bimatrixQuadDim_def (m n : ℕ) : bimatrixQuadDim m n = 9 * (m + 1) + 9 * (n + 1) := rfl

/-- Variable index in `Fin (bimatrixQuadDim m n)` representing row strategy coordinate `x i`. -/
def bimatrixRowVar {m n : ℕ} (i : Fin (m + 1)) : Fin (bimatrixQuadDim m n) :=
  ⟨i.1, by dsimp only [bimatrixQuadDim]; omega⟩

/-- Definitional formula for `bimatrixRowVar`. -/
theorem bimatrixRowVar_def {m n : ℕ} (i : Fin (m + 1)) :
    bimatrixRowVar (m := m) (n := n) i = ⟨i.1, by dsimp only [bimatrixQuadDim]; omega⟩ := rfl

@[simp, grind =]
lemma val_bimatrixRowVar {m n : ℕ} (i : Fin (m + 1)) :
    (bimatrixRowVar (m := m) (n := n) i).1 = i.1 := rfl

/-- Variable index in `Fin (bimatrixQuadDim m n)` representing column strategy coordinate `y j`. -/
def bimatrixColVar {m n : ℕ} (j : Fin (n + 1)) : Fin (bimatrixQuadDim m n) :=
  ⟨(m + 1) + j.1, by dsimp only [bimatrixQuadDim]; omega⟩

/-- Definitional formula for `bimatrixColVar`. -/
theorem bimatrixColVar_def {m n : ℕ} (j : Fin (n + 1)) :
    bimatrixColVar (m := m) (n := n) j =
      ⟨(m + 1) + j.1, by dsimp only [bimatrixQuadDim]; omega⟩ := rfl

@[simp, grind =]
lemma val_bimatrixColVar {m n : ℕ} (j : Fin (n + 1)) :
    (bimatrixColVar (m := m) (n := n) j).1 = (m + 1) + j.1 := rfl

/-- Four-square slack variable index for nonnegativity `0 ≤ x i` (`t : Fin 4`). -/
def bimatrixRowSlackVar {m n : ℕ} (i : Fin (m + 1)) (t : Fin 4) : Fin (bimatrixQuadDim m n) :=
  ⟨(m + 1) + (n + 1) + 4 * i.1 + t.1, by dsimp only [bimatrixQuadDim]; omega⟩

@[simp, grind =] lemma val_bimatrixRowSlackVar {m n : ℕ} (i : Fin (m + 1)) (t : Fin 4) :
    (bimatrixRowSlackVar (m := m) (n := n) i t).1 = (m + 1) + (n + 1) + 4 * i.1 + t.1 := rfl

/-- Four-square slack variable index for nonnegativity `0 ≤ y j` (`t : Fin 4`). -/
def bimatrixColSlackVar {m n : ℕ} (j : Fin (n + 1)) (t : Fin 4) : Fin (bimatrixQuadDim m n) :=
  ⟨5 * (m + 1) + (n + 1) + 4 * j.1 + t.1, by dsimp only [bimatrixQuadDim]; omega⟩

@[simp, grind =] lemma val_bimatrixColSlackVar {m n : ℕ} (j : Fin (n + 1)) (t : Fin 4) :
    (bimatrixColSlackVar (m := m) (n := n) j t).1 = 5 * (m + 1) + (n + 1) + 4 * j.1 + t.1 := rfl

/-- Four-square slack variable index for the row best-response gap (`t : Fin 4`). -/
def bimatrixRowGapSlackVar {m n : ℕ} (i : Fin (m + 1)) (t : Fin 4) : Fin (bimatrixQuadDim m n) :=
  ⟨5 * (m + 1) + 5 * (n + 1) + 4 * i.1 + t.1, by dsimp only [bimatrixQuadDim]; omega⟩

@[simp, grind =] lemma val_bimatrixRowGapSlackVar {m n : ℕ} (i : Fin (m + 1)) (t : Fin 4) :
    (bimatrixRowGapSlackVar (m := m) (n := n) i t).1 =
      5 * (m + 1) + 5 * (n + 1) + 4 * i.1 + t.1 := rfl

/-- Four-square slack variable index for the column best-response gap (`t : Fin 4`). -/
def bimatrixColGapSlackVar {m n : ℕ} (j : Fin (n + 1)) (t : Fin 4) : Fin (bimatrixQuadDim m n) :=
  ⟨9 * (m + 1) + 5 * (n + 1) + 4 * j.1 + t.1, by dsimp only [bimatrixQuadDim]; omega⟩

@[simp, grind =] lemma val_bimatrixColGapSlackVar {m n : ℕ} (j : Fin (n + 1)) (t : Fin 4) :
    (bimatrixColGapSlackVar (m := m) (n := n) j t).1 =
      9 * (m + 1) + 5 * (n + 1) + 4 * j.1 + t.1 := rfl

/-- List of quadratic polynomials in `bimatrixQuadDim m n` variables whose common rational zeros
are the Nash equilibria of `(A, B)` padded by Lagrange four-square slack coordinates. -/
noncomputable def bimatrixQuadPolys {m n : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    List (MvPolynomial (Fin (bimatrixQuadDim m n)) ℚ) :=
  [(∑ i : Fin (m + 1), MvPolynomial.X (bimatrixRowVar i)) - 1,
    (∑ j : Fin (n + 1), MvPolynomial.X (bimatrixColVar j)) - 1] ++
    (List.finRange (m + 1)).map (fun i ↦ MvPolynomial.X (bimatrixRowVar i) -
      ∑ t : Fin 4, MvPolynomial.X (bimatrixRowSlackVar i t) ^ 2) ++
    (List.finRange (n + 1)).map (fun j ↦ MvPolynomial.X (bimatrixColVar j) -
      ∑ t : Fin 4, MvPolynomial.X (bimatrixColSlackVar j t) ^ 2) ++
    (List.finRange (m + 1)).map (fun i ↦
      (∑ i' : Fin (m + 1), ∑ j : Fin (n + 1), MvPolynomial.C (A i' j) *
        (MvPolynomial.X (bimatrixRowVar i') * MvPolynomial.X (bimatrixColVar j))) -
      (∑ j : Fin (n + 1), MvPolynomial.C (A i j) * MvPolynomial.X (bimatrixColVar j)) -
      ∑ t : Fin 4, MvPolynomial.X (bimatrixRowGapSlackVar i t) ^ 2) ++
    (List.finRange (n + 1)).map (fun j ↦
      (∑ j' : Fin (n + 1), ∑ i : Fin (m + 1), MvPolynomial.C (B i j') *
        (MvPolynomial.X (bimatrixColVar j') * MvPolynomial.X (bimatrixRowVar i))) -
      (∑ i : Fin (m + 1), MvPolynomial.C (B i j) * MvPolynomial.X (bimatrixRowVar i)) -
      ∑ t : Fin 4, MvPolynomial.X (bimatrixColGapSlackVar j t) ^ 2)

/-- Definitional expansion of `bimatrixQuadPolys`. -/
theorem bimatrixQuadPolys_def {m n : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    bimatrixQuadPolys A B =
      [(∑ i : Fin (m + 1), MvPolynomial.X (bimatrixRowVar i)) - 1,
        (∑ j : Fin (n + 1), MvPolynomial.X (bimatrixColVar j)) - 1] ++
        (List.finRange (m + 1)).map (fun i ↦ MvPolynomial.X (bimatrixRowVar i) -
          ∑ t : Fin 4, MvPolynomial.X (bimatrixRowSlackVar i t) ^ 2) ++
        (List.finRange (n + 1)).map (fun j ↦ MvPolynomial.X (bimatrixColVar j) -
          ∑ t : Fin 4, MvPolynomial.X (bimatrixColSlackVar j t) ^ 2) ++
        (List.finRange (m + 1)).map (fun i ↦
          (∑ i' : Fin (m + 1), ∑ j : Fin (n + 1), MvPolynomial.C (A i' j) *
            (MvPolynomial.X (bimatrixRowVar i') * MvPolynomial.X (bimatrixColVar j))) -
          (∑ j : Fin (n + 1), MvPolynomial.C (A i j) * MvPolynomial.X (bimatrixColVar j)) -
          ∑ t : Fin 4, MvPolynomial.X (bimatrixRowGapSlackVar i t) ^ 2) ++
        (List.finRange (n + 1)).map (fun j ↦
          (∑ j' : Fin (n + 1), ∑ i : Fin (m + 1), MvPolynomial.C (B i j') *
            (MvPolynomial.X (bimatrixColVar j') * MvPolynomial.X (bimatrixRowVar i))) -
          (∑ i : Fin (m + 1), MvPolynomial.C (B i j) * MvPolynomial.X (bimatrixRowVar i)) -
          ∑ t : Fin 4, MvPolynomial.X (bimatrixColGapSlackVar j t) ^ 2) := rfl

/-- Single quartic sum-of-squares polynomial `∑ p ∈ bimatrixQuadPolys A B, p ^ 2` encoding all
Nash equilibrium conditions of `(A, B)`. -/
noncomputable def bimatrixQuarticPoly {m n : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    MvPolynomial (Fin (bimatrixQuadDim m n)) ℚ :=
  ((bimatrixQuadPolys A B).map (· ^ 2)).sum

/-- Definitional formula for `bimatrixQuarticPoly`. -/
theorem bimatrixQuarticPoly_def {m n : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    bimatrixQuarticPoly A B = ((bimatrixQuadPolys A B).map (· ^ 2)).sum := rfl

private lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℚ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)

private lemma totalDegree_X_le_two {σ : Type*} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℚ).totalDegree ≤ 2 := by
  rw [MvPolynomial.totalDegree_X]; omega

private lemma totalDegree_X_sq_le {σ : Type*} (v : σ) :
    ((MvPolynomial.X v : MvPolynomial σ ℚ) ^ 2).totalDegree ≤ 2 := by
  rw [MvPolynomial.totalDegree_X_pow]

private lemma totalDegree_C_mul_X_le {σ : Type*} (c : ℚ) (v : σ) :
    (MvPolynomial.C c * (MvPolynomial.X v : MvPolynomial σ ℚ)).totalDegree ≤ 2 := by
  have h := MvPolynomial.totalDegree_mul (MvPolynomial.C c) (MvPolynomial.X v : MvPolynomial σ ℚ)
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at h; omega

private lemma totalDegree_C_mul_X_mul_X_le {σ : Type*} (c : ℚ) (u v : σ) :
    (MvPolynomial.C c *
      ((MvPolynomial.X u : MvPolynomial σ ℚ) * MvPolynomial.X v)).totalDegree ≤ 2 := by
  have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C c)
    ((MvPolynomial.X u : MvPolynomial σ ℚ) * MvPolynomial.X v)
  have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.X u : MvPolynomial σ ℚ) (MvPolynomial.X v)
  rw [MvPolynomial.totalDegree_C] at h1
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X] at h2
  omega

/-- Every polynomial in `bimatrixQuadPolys A B` has total degree at most `2`. -/
theorem totalDegree_mem_bimatrixQuadPolys_le {m n : ℕ}
    {A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ}
    {p : MvPolynomial (Fin (bimatrixQuadDim m n)) ℚ} (hp : p ∈ bimatrixQuadPolys A B) :
    p.totalDegree ≤ 2 := by
  simp only [bimatrixQuadPolys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hp
  rcases hp with (((hp | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩
  · rcases hp with rfl | rfl <;>
      exact totalDegree_sub_le
        (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_X_le_two _)
        (by rw [MvPolynomial.totalDegree_one]; omega)
  · exact totalDegree_sub_le (totalDegree_X_le_two _)
      (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_X_sq_le _)
  · exact totalDegree_sub_le (totalDegree_X_le_two _)
      (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_X_sq_le _)
  · exact totalDegree_sub_le
      (totalDegree_sub_le
        (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
          MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_C_mul_X_mul_X_le _ _ _)
        (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_C_mul_X_le _ _))
      (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_X_sq_le _)
  · exact totalDegree_sub_le
      (totalDegree_sub_le
        (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
          MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_C_mul_X_mul_X_le _ _ _)
        (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_C_mul_X_le _ _))
      (MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ totalDegree_X_sq_le _)

/-- The quartic sum-of-squares polynomial `bimatrixQuarticPoly A B` has total degree at most `4`. -/
theorem totalDegree_bimatrixQuarticPoly_le {m n : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    (bimatrixQuarticPoly A B).totalDegree ≤ 4 := by
  suffices ∀ l : List (MvPolynomial (Fin (bimatrixQuadDim m n)) ℚ),
      (∀ p ∈ l, p.totalDegree ≤ 2) → ((l.map (· ^ 2)).sum).totalDegree ≤ 4 from
    this (bimatrixQuadPolys A B) fun _ ↦ totalDegree_mem_bimatrixQuadPolys_le
  intro l hl
  induction l with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih fun q hq ↦
        hl q (List.mem_cons_of_mem p hq)))
      have hp := MvPolynomial.totalDegree_pow p 2
      have hp2 := hl p List.mem_cons_self
      omega

private lemma list_sum_sq_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : Type*} (l : List α) (f : α → K) : 0 ≤ (l.map fun a ↦ f a ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a _ ih => exact add_nonneg (sq_nonneg (f a)) ih

private lemma list_sum_sq_eq_zero_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : Type*} (l : List α) (f : α → K) :
    (l.map fun a ↦ f a ^ 2).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
      rw [add_eq_zero_iff_of_nonneg (sq_nonneg (f a)) (list_sum_sq_nonneg as f), sq_eq_zero_iff, ih]

private lemma aeval_bimatrixQuarticPoly_eq_sum {K : Type*} [CommSemiring K] [Algebra ℚ K]
    {m n : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (z : Fin (bimatrixQuadDim m n) → K) :
    MvPolynomial.aeval z (bimatrixQuarticPoly A B) =
      ((bimatrixQuadPolys A B).map fun p ↦ MvPolynomial.aeval z p ^ 2).sum := by
  rw [bimatrixQuarticPoly_def]
  induction bimatrixQuadPolys A B with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Over any linearly ordered strictly ordered commutative `ℚ`-algebra `K` (such as `ℚ` or `ℝ`),
`bimatrixQuarticPoly A B` evaluates nonnegatively at every point `z`. -/
theorem aeval_bimatrixQuarticPoly_nonneg {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Algebra ℚ K] {m n : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (z : Fin (bimatrixQuadDim m n) → K) :
    0 ≤ MvPolynomial.aeval z (bimatrixQuarticPoly A B) := by
  rw [aeval_bimatrixQuarticPoly_eq_sum]
  exact list_sum_sq_nonneg (bimatrixQuadPolys A B) (MvPolynomial.aeval z)

/-- Over `ℚ`, `bimatrixQuarticPoly A B` evaluates nonnegatively at every point `z`. -/
theorem eval_bimatrixQuarticPoly_nonneg {m n : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (z : Fin (bimatrixQuadDim m n) → ℚ) :
    0 ≤ MvPolynomial.eval z (bimatrixQuarticPoly A B) :=
  aeval_bimatrixQuarticPoly_nonneg A B z

/-- **Zero-locus soundness of `bimatrixQuarticPoly`**: over any linearly ordered strictly ordered
commutative `ℚ`-algebra `K` (in particular `ℚ` or `ℝ`), if `MvPolynomial.aeval z
(bimatrixQuarticPoly A B) = 0`, then the projected row and column coordinate vectors
`x i = z (bimatrixRowVar i)` and `y j = z (bimatrixColVar j)` form a bimatrix Nash equilibrium of
`(A.map (algebraMap ℚ K), B.map (algebraMap ℚ K))`. -/
theorem isBimatrixNash_of_aeval_bimatrixQuarticPoly_eq_zero {K : Type*} [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] [Algebra ℚ K] {m n : ℕ}
    {A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ} {z : Fin (bimatrixQuadDim m n) → K}
    (hz : MvPolynomial.aeval z (bimatrixQuarticPoly A B) = 0) :
    IsBimatrixNash (A.map (algebraMap ℚ K)) (B.map (algebraMap ℚ K))
      (fun i : Fin (m + 1) ↦ z (bimatrixRowVar i))
      (fun j : Fin (n + 1) ↦ z (bimatrixColVar j)) := by
  rw [aeval_bimatrixQuarticPoly_eq_sum, list_sum_sq_eq_zero_iff] at hz
  let x : Fin (m + 1) → K := fun i ↦ z (bimatrixRowVar i)
  let y : Fin (n + 1) → K := fun j ↦ z (bimatrixColVar j)
  let AK : Matrix (Fin (m + 1)) (Fin (n + 1)) K := A.map (algebraMap ℚ K)
  let BK : Matrix (Fin (m + 1)) (Fin (n + 1)) K := B.map (algebraMap ℚ K)
  rw [isBimatrixNash_iff]
  refine ⟨fun i ↦ ?_, ?_, fun j ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := hz _ (by
      simp only [bimatrixQuadPolys, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
    simp only [map_sub, MvPolynomial.aeval_X, map_sum, map_pow, sub_eq_zero] at hi
    exact hi.symm ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hsum := hz _ (by
      simp only [bimatrixQuadPolys, List.mem_append, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
    simpa only [map_sub, map_sum, MvPolynomial.aeval_X, map_one, sub_eq_zero] using hsum
  · have hj := hz _ (by
      simp only [bimatrixQuadPolys, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    simp only [map_sub, MvPolynomial.aeval_X, map_sum, map_pow, sub_eq_zero] at hj
    exact hj.symm ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hsum := hz _ (by
      simp only [bimatrixQuadPolys, List.mem_append, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))))
    simpa only [map_sub, map_sum, MvPolynomial.aeval_X, map_one, sub_eq_zero] using hsum
  · have hi := hz _ (by
      simp only [bimatrixQuadPolys, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨i, rfl⟩))
    simp only [map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      at hi
    have hquad : (∑ i' : Fin (m + 1), ∑ j : Fin (n + 1),
        algebraMap ℚ K (A i' j) * (x i' * y j)) = x ⬝ᵥ (AK *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, AK, Matrix.map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlin : (∑ j : Fin (n + 1), algebraMap ℚ K (A i j) * y j) = (AK *ᵥ y) i := by
      simp [Matrix.mulVec, dotProduct, AK]
    have hslack : 0 ≤ ∑ t : Fin 4, z (bimatrixRowGapSlackVar i t) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change (AK *ᵥ y) i ≤ x ⬝ᵥ (AK *ᵥ y)
    linarith [hi, hquad, hlin, hslack]
  · have hj := hz _ (by
      simp only [bimatrixQuadPolys, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨j, rfl⟩)
    simp only [map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      at hj
    have hquad : (∑ j' : Fin (n + 1), ∑ i : Fin (m + 1),
        algebraMap ℚ K (B i j') * (y j' * x i)) = y ⬝ᵥ (BKᵀ *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, BK, Matrix.transpose_apply, Matrix.map_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlin : (∑ i : Fin (m + 1), algebraMap ℚ K (B i j) * x i) = (BKᵀ *ᵥ x) j := by
      simp [Matrix.mulVec, dotProduct, BK]
    have hslack : 0 ≤ ∑ t : Fin 4, z (bimatrixColGapSlackVar j t) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change (BKᵀ *ᵥ x) j ≤ y ⬝ᵥ (BKᵀ *ᵥ x)
    linarith [hj, hquad, hlin, hslack]

/-- Rational specialization of `isBimatrixNash_of_aeval_bimatrixQuarticPoly_eq_zero` for
`MvPolynomial.eval`. -/
theorem isBimatrixNash_of_eval_bimatrixQuarticPoly_eq_zero {m n : ℕ}
    {A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ} {z : Fin (bimatrixQuadDim m n) → ℚ}
    (hz : MvPolynomial.eval z (bimatrixQuarticPoly A B) = 0) :
    IsBimatrixNash A B
      (fun i : Fin (m + 1) ↦ z (bimatrixRowVar i))
      (fun j : Fin (n + 1) ↦ z (bimatrixColVar j)) := by
  have h := isBimatrixNash_of_aeval_bimatrixQuarticPoly_eq_zero (K := ℚ) hz
  have hA : A.map (algebraMap ℚ ℚ) = A := by ext i j; rfl
  have hB : B.map (algebraMap ℚ ℚ) = B := by ext i j; rfl
  rwa [hA, hB] at h

private lemma exists_rat_sum_fin_four_sq {r : ℚ} (hr : 0 ≤ r) :
    ∃ s : Fin 4 → ℚ, ∑ t : Fin 4, s t ^ 2 = r := by
  obtain ⟨a₀, a₁, a₂, a₃, hsum⟩ := Nat.sum_four_squares (r.num.natAbs * r.den)
  refine ⟨fun t ↦ match t with
    | 0 => (a₀ : ℚ) / r.den | 1 => (a₁ : ℚ) / r.den
    | 2 => (a₂ : ℚ) / r.den | 3 => (a₃ : ℚ) / r.den, ?_⟩
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hnum : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
    have hz : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr)
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) hz
  have hcast : (a₀ : ℚ) ^ 2 + (a₁ : ℚ) ^ 2 + (a₂ : ℚ) ^ 2 + (a₃ : ℚ) ^ 2 =
      (r.num : ℚ) * (r.den : ℚ) := hnum ▸ by exact_mod_cast hsum
  rw [Fin.sum_univ_four]
  calc
    ((a₀ : ℚ) / r.den) ^ 2 + ((a₁ : ℚ) / r.den) ^ 2 +
        ((a₂ : ℚ) / r.den) ^ 2 + ((a₃ : ℚ) / r.den) ^ 2
      = ((a₀ : ℚ) ^ 2 + (a₁ : ℚ) ^ 2 + (a₂ : ℚ) ^ 2 + (a₃ : ℚ) ^ 2) / (r.den : ℚ) ^ 2 := by ring
    _ = ((r.num : ℚ) * (r.den : ℚ)) / ((r.den : ℚ) * (r.den : ℚ)) := by rw [hcast, sq]
    _ = r := (mul_div_mul_right (r.num : ℚ) (r.den : ℚ) hden_ne).trans r.num_div_den

/-- **Rational zero existence for `bimatrixQuarticPoly` (`aeval` form)**: for every rational
`(m + 1) × (n + 1)` bimatrix game `(A, B)`, there exists a rational vector
`z : Fin (bimatrixQuadDim m n) → ℚ` at which `bimatrixQuarticPoly A B` vanishes. -/
theorem exists_rat_aeval_bimatrixQuarticPoly_eq_zero {m n : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    ∃ z : Fin (bimatrixQuadDim m n) → ℚ,
      MvPolynomial.aeval z (bimatrixQuarticPoly A B) = 0 := by
  obtain ⟨x, y, hNash⟩ := exists_rat_isBimatrixNash A B
  choose sx hsx using fun i : Fin (m + 1) ↦ exists_rat_sum_fin_four_sq (hNash.row_nonneg i)
  choose sy hsy using fun j : Fin (n + 1) ↦ exists_rat_sum_fin_four_sq (hNash.col_nonneg j)
  choose sA hsA using fun i : Fin (m + 1) ↦
    exists_rat_sum_fin_four_sq (sub_nonneg.mpr (hNash.row_bestResponse i))
  choose sB hsB using fun j : Fin (n + 1) ↦
    exists_rat_sum_fin_four_sq (sub_nonneg.mpr (hNash.col_bestResponse j))
  let z : Fin (bimatrixQuadDim m n) → ℚ := fun k ↦
    if h0 : k.1 < m + 1 then x ⟨k.1, h0⟩
    else if h1 : k.1 < (m + 1) + (n + 1) then y ⟨k.1 - (m + 1), by omega⟩
    else if h2 : k.1 < 5 * (m + 1) + (n + 1) then
      sx ⟨(k.1 - ((m + 1) + (n + 1))) / 4, by omega⟩
        ⟨(k.1 - ((m + 1) + (n + 1))) % 4, by omega⟩
    else if h3 : k.1 < 5 * (m + 1) + 5 * (n + 1) then
      sy ⟨(k.1 - (5 * (m + 1) + (n + 1))) / 4, by omega⟩
        ⟨(k.1 - (5 * (m + 1) + (n + 1))) % 4, by omega⟩
    else if h4 : k.1 < 9 * (m + 1) + 5 * (n + 1) then
      sA ⟨(k.1 - (5 * (m + 1) + 5 * (n + 1))) / 4, by omega⟩
        ⟨(k.1 - (5 * (m + 1) + 5 * (n + 1))) % 4, by omega⟩
    else
      sB ⟨(k.1 - (9 * (m + 1) + 5 * (n + 1))) / 4,
        by have hk : k.1 < 9 * (m + 1) + 9 * (n + 1) := k.2; omega⟩
        ⟨(k.1 - (9 * (m + 1) + 5 * (n + 1))) % 4, by omega⟩
  have hdiv {L : ℕ} (off : ℕ) (i : Fin L) (t : Fin 4)
      (h : ((off + 4 * i.1 + t.1) - off) / 4 < L) :
      (⟨((off + 4 * i.1 + t.1) - off) / 4, h⟩ : Fin L) = i := by
    apply Fin.ext; dsimp only; have := i.2; have := t.2; omega
  have hmod (off i : ℕ) (t : Fin 4) (h : ((off + 4 * i + t.1) - off) % 4 < 4) :
      (⟨((off + 4 * i + t.1) - off) % 4, h⟩ : Fin 4) = t := by
    apply Fin.ext; dsimp only; have := t.2; omega
  have hz_row (i : Fin (m + 1)) : z (bimatrixRowVar i) = x i :=
    dite_eq_left_of_eq_true (eq_true i.2)
  have hz_col (j : Fin (n + 1)) : z (bimatrixColVar j) = y j := by
    dsimp only [z, bimatrixColVar]
    have hj := j.2
    split_ifs <;> try omega
    exact congrArg y (by apply Fin.ext; dsimp only; omega)
  have hz_sx (i : Fin (m + 1)) (t : Fin 4) : z (bimatrixRowSlackVar i t) = sx i t := by
    dsimp only [z, bimatrixRowSlackVar]
    have hi := i.2; have ht := t.2
    split_ifs <;> try omega
    rw [hdiv ((m + 1) + (n + 1)) i t _, hmod ((m + 1) + (n + 1)) i.1 t _]
  have hz_sy (j : Fin (n + 1)) (t : Fin 4) : z (bimatrixColSlackVar j t) = sy j t := by
    dsimp only [z, bimatrixColSlackVar]
    have hj := j.2; have ht := t.2
    split_ifs <;> try omega
    rw [hdiv (5 * (m + 1) + (n + 1)) j t _, hmod (5 * (m + 1) + (n + 1)) j.1 t _]
  have hz_sA (i : Fin (m + 1)) (t : Fin 4) : z (bimatrixRowGapSlackVar i t) = sA i t := by
    dsimp only [z, bimatrixRowGapSlackVar]
    have hi := i.2; have ht := t.2
    split_ifs <;> try omega
    rw [hdiv (5 * (m + 1) + 5 * (n + 1)) i t _, hmod (5 * (m + 1) + 5 * (n + 1)) i.1 t _]
  have hz_sB (j : Fin (n + 1)) (t : Fin 4) : z (bimatrixColGapSlackVar j t) = sB j t := by
    dsimp only [z, bimatrixColGapSlackVar]
    have hj := j.2; have ht := t.2
    split_ifs <;> try omega
    rw [hdiv (9 * (m + 1) + 5 * (n + 1)) j t _, hmod (9 * (m + 1) + 5 * (n + 1)) j.1 t _]
  refine ⟨z, ?_⟩
  rw [aeval_bimatrixQuarticPoly_eq_sum, list_sum_sq_eq_zero_iff]
  intro p hp
  simp only [bimatrixQuadPolys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hp
  rcases hp with (((hp | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩
  · rcases hp with rfl | rfl
    · simp [hz_row, hNash.row_sum]
    · simp [hz_col, hNash.col_sum]
  · simp [hz_row, hz_sx, hsx i]
  · simp [hz_col, hz_sy, hsy j]
  · simp only [map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.aeval_X, hz_row, hz_col, hz_sA,
      hsA i]
    have hquad :
        (∑ i' : Fin (m + 1), ∑ j : Fin (n + 1), A i' j * (x i' * y j)) = x ⬝ᵥ (A *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change _ - (A *ᵥ y) i - _ = 0
    rw [hquad]; ring
  · simp only [map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.aeval_X, hz_row, hz_col, hz_sB,
      hsB j]
    have hquad :
        (∑ j' : Fin (n + 1), ∑ i : Fin (m + 1), B i j' * (y j' * x i)) = y ⬝ᵥ (Bᵀ *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change _ - (Bᵀ *ᵥ x) j - _ = 0
    rw [hquad]; ring

/-- **Rational zero existence for `bimatrixQuarticPoly` (`eval` form)**: for every rational
`(m + 1) × (n + 1)` bimatrix game `(A, B)`, there exists a rational vector
`z : Fin (bimatrixQuadDim m n) → ℚ` with `MvPolynomial.eval z (bimatrixQuarticPoly A B) = 0`. -/
theorem exists_rat_eval_bimatrixQuarticPoly_eq_zero {m n : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    ∃ z : Fin (bimatrixQuadDim m n) → ℚ,
      MvPolynomial.eval z (bimatrixQuarticPoly A B) = 0 :=
  exists_rat_aeval_bimatrixQuarticPoly_eq_zero A B

end QuarticReduction

/-! ### Base cases, empty-action sharpness, and Nash's 3-player irrationality phenomenon -/

section BaseCasesAndSharpness

/-- On a `1 × (n + 1)` bimatrix game `(A, B)` over an ordered commutative ring, if `j_max` maximizes
`B 0 ·`, then `(fun _ ↦ 1, Pi.single j_max 1)` is a pure bimatrix Nash equilibrium. -/
theorem isBimatrixNash_one_row_single {K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {n : ℕ} (A B : Matrix (Fin 1) (Fin (n + 1)) K) {j_max : Fin (n + 1)}
    (hj : ∀ j : Fin (n + 1), B 0 j ≤ B 0 j_max) :
    IsBimatrixNash A B (fun _ ↦ 1) (Pi.single j_max 1) := by
  rw [isBimatrixNash_iff]
  refine ⟨fun _ ↦ zero_le_one, by simp, fun j ↦ ?_, by simp [Pi.single_apply],
    fun i ↦ by rw [Fin.eq_zero i]; simp [dotProduct],
    fun j ↦ by simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hj j⟩
  by_cases h : j = j_max
  · subst h; simp
  · simp [h]

/-- **Closed-form `1 × (n + 1)` rational pure equilibrium base case**: every `1 × (n + 1)` rational
bimatrix game admits a pure rational Nash equilibrium `(fun _ ↦ 1, Pi.single j_max 1)`. -/
theorem exists_pure_rat_isBimatrixNash_one_row {n : ℕ}
    (A B : Matrix (Fin 1) (Fin (n + 1)) ℚ) :
    ∃ j_max : Fin (n + 1), IsBimatrixNash A B (fun _ ↦ 1) (Pi.single j_max 1) := by
  obtain ⟨j_max, -, hj_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin (n + 1) ↦ B 0 j) Finset.univ_nonempty
  exact ⟨j_max, isBimatrixNash_one_row_single A B fun j ↦ hj_max j (Finset.mem_univ j)⟩

/-- **Empty-row sharpness**: when `m = 0`, no bimatrix Nash equilibrium exists over `ℚ` (since the
empty sum of row weights is `0 ≠ 1`). -/
theorem not_exists_isBimatrixNash_fin_zero {n : ℕ} (A B : Matrix (Fin 0) (Fin n) ℚ) :
    ¬ ∃ (x : Fin 0 → ℚ) (y : Fin n → ℚ), IsBimatrixNash A B x y := by
  rintro ⟨x, _, h⟩; have hsum := h.row_sum; simp at hsum

/-- **Empty-column sharpness**: when `n = 0`, no bimatrix Nash equilibrium exists over `ℚ` (since
the empty sum of column weights is `0 ≠ 1`). -/
theorem not_exists_isBimatrixNash_fin_zero_right {m : ℕ} (A B : Matrix (Fin m) (Fin 0) ℚ) :
    ¬ ∃ (x : Fin m → ℚ) (y : Fin 0 → ℚ), IsBimatrixNash A B x y := by
  rintro ⟨_, y, h⟩; have hsum := h.col_sum; simp at hsum

/-- Cyclic three-player `2 × 2 × 2` integer-payoff game demonstrating Nash's 1951 irrationality
phenomenon: player `i ∈ Fin 3` receives `0` when playing action `0`, and when playing action `1`
receives `1 - 2 * a_{i+1} - 2 * a_{i+1} * a_{i+2}` (taking values `1, -1, 1, -3` on
`(0, 0), (1, 0), (0, 1), (1, 1)`). -/
def nashThreePlayerIntPayoff (i : Fin 3) (a : Fin 3 → Fin 2) : ℤ :=
  ((a i : ℕ) : ℤ) *
    (1 - 2 * ((a (i + 1) : ℕ) : ℤ) - 2 * ((a (i + 1) : ℕ) : ℤ) * ((a (i + 2) : ℕ) : ℤ))

/-- Definitional formula for `nashThreePlayerIntPayoff`. -/
theorem nashThreePlayerIntPayoff_def (i : Fin 3) (a : Fin 3 → Fin 2) :
    nashThreePlayerIntPayoff i a =
      ((a i : ℕ) : ℤ) *
        (1 - 2 * ((a (i + 1) : ℕ) : ℤ) -
          2 * ((a (i + 1) : ℕ) : ℤ) * ((a (i + 2) : ℕ) : ℤ)) := rfl

@[simp, grind =]
lemma nashThreePlayerIntPayoff_apply (i : Fin 3) (a : Fin 3 → Fin 2) :
    nashThreePlayerIntPayoff i a =
      ((a i : ℕ) : ℤ) *
        (1 - 2 * ((a (i + 1) : ℕ) : ℤ) -
          2 * ((a (i + 1) : ℕ) : ℤ) * ((a (i + 2) : ℕ) : ℤ)) := rfl

private def finThreePiTwoEquiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun a := (a 0, a 1, a 2)
  invFun t | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
  left_inv a := by ext k; fin_cases k <;> rfl
  right_inv _ := rfl

private lemma mixedPayoff_nashThreePlayer_single
    (σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 3) (b : Fin 2) :
    mixedPayoff (fun k a ↦ (nashThreePlayerIntPayoff k a : ℝ)) i
        (Function.update σ i (.single b)) =
      if b = 0 then 0
      else 1 - 2 * (σ (i + 1)).weights 1 -
        2 * (σ (i + 1)).weights 1 * (σ (i + 2)).weights 1 := by
  rw [mixedPayoff_apply, ← finThreePiTwoEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hw0 : (σ 0).weights 0 = 1 - (σ 0).weights 1 := by
    have := (σ 0).total_fin_two; linarith
  have hw1 : (σ 1).weights 0 = 1 - (σ 1).weights 1 := by
    have := (σ 1).total_fin_two; linarith
  have hw2 : (σ 2).weights 0 = 1 - (σ 2).weights 1 := by
    have := (σ 2).total_fin_two; linarith
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h01, h02, h11, h12, h21,
      h22, Fin.sum_univ_two, Fin.prod_univ_three, finThreePiTwoEquiv, Equiv.coe_fn_symm_mk,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Convexity.StdSimplex.weights_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      nashThreePlayerIntPayoff_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_mul, Int.cast_sub,
      one_ne_zero, ↓reduceIte, hw0, hw1, hw2] <;>
    ring

private lemma nashThreePlayer_bestResponse_imp
    {σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2)}
    (h : IsMixedNashEquilibrium (fun k a ↦ (nashThreePlayerIntPayoff k a : ℝ)) σ) (i : Fin 3) :
    (0 < (σ i).weights 0 →
        1 - 2 * (σ (i + 1)).weights 1 -
          2 * (σ (i + 1)).weights 1 * (σ (i + 2)).weights 1 ≤ 0) ∧
      (0 < (σ i).weights 1 →
        0 ≤ 1 - 2 * (σ (i + 1)).weights 1 -
          2 * (σ (i + 1)).weights 1 * (σ (i + 2)).weights 1) := by
  have hsupp := isMixedNashEquilibrium_iff_support.mp h i
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hineq := hsupp 0 1 h0
    rw [mixedPayoff_nashThreePlayer_single, mixedPayoff_nashThreePlayer_single] at hineq
    simpa using hineq
  · have hineq := hsupp 1 0 h1
    rw [mixedPayoff_nashThreePlayer_single, mixedPayoff_nashThreePlayer_single] at hineq
    simpa using hineq

private lemma nashThreePlayer_weights_pos_and_lt_one
    {σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2)}
    (h : IsMixedNashEquilibrium (fun k a ↦ (nashThreePlayerIntPayoff k a : ℝ)) σ) (i : Fin 3) :
    0 < (σ i).weights 1 ∧ (σ i).weights 1 < 1 := by
  have hi_nn0 := (σ i).weights_nonneg 0; have hi_nn1 := (σ i).weights_nonneg 1
  have hi_tot := (σ i).total_fin_two
  have hi1_nn0 := (σ (i + 1)).weights_nonneg 0; have hi1_nn1 := (σ (i + 1)).weights_nonneg 1
  have hi1_tot := (σ (i + 1)).total_fin_two
  have hi2_nn0 := (σ (i + 2)).weights_nonneg 0; have hi2_nn1 := (σ (i + 2)).weights_nonneg 1
  have hi2_tot := (σ (i + 2)).total_fin_two
  have hbr_i := nashThreePlayer_bestResponse_imp h i
  have hbr_i1 := nashThreePlayer_bestResponse_imp h (i + 1)
  have hbr_i2 := nashThreePlayer_bestResponse_imp h (i + 2)
  have hadd11 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have hadd12 : i + 1 + 2 = i := by fin_cases i <;> decide
  have hadd21 : i + 2 + 1 = i := by fin_cases i <;> decide
  have hadd22 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
  rw [hadd11, hadd12] at hbr_i1; rw [hadd21, hadd22] at hbr_i2
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hp0 : (σ i).weights 1 = 0 := le_antisymm (not_lt.mp hle) hi_nn1
    have hr0_zero : (σ (i + 2)).weights 0 = 0 := by_contra fun hne ↦ by
      nlinarith [hbr_i2.1 (lt_of_le_of_ne hi2_nn0 (Ne.symm hne)), hp0]
    have hr1 : (σ (i + 2)).weights 1 = 1 := by linarith
    have hq1_zero : (σ (i + 1)).weights 1 = 0 := by_contra fun hne ↦ by
      nlinarith [hbr_i1.2 (lt_of_le_of_ne hi1_nn1 (Ne.symm hne)), hr1, hp0]
    nlinarith [hbr_i.1 (show 0 < (σ i).weights 0 by linarith), hq1_zero, hr1]
  · by_contra hge
    have hp1 : (σ i).weights 1 = 1 := by linarith
    have hr1_zero : (σ (i + 2)).weights 1 = 0 := by_contra fun hne ↦ by
      nlinarith [hbr_i2.2 (lt_of_le_of_ne hi2_nn1 (Ne.symm hne)), hp1, hi1_nn1]
    have hq0_zero : (σ (i + 1)).weights 0 = 0 := by_contra fun hne ↦ by
      nlinarith [hbr_i1.1 (lt_of_le_of_ne hi1_nn0 (Ne.symm hne)), hr1_zero]
    have hq1 : (σ (i + 1)).weights 1 = 1 := by linarith
    nlinarith [hbr_i.2 (show 0 < (σ i).weights 1 by linarith), hq1, hr1_zero]

private lemma inv_rel_anti {x x' y y' : ℝ} (_hx : 0 < x) (hx' : 0 < x') (hy : 0 < y)
    (h1 : 2 * x * (1 + y) = 1) (h2 : 2 * x' * (1 + y') = 1) (hyy' : y < y') :
    x' < x := by
  have hdiff : (x - x') * (2 * (1 + y)) = 2 * x' * (y' - y) := by nlinarith
  nlinarith

/-- Every mixed-strategy Nash equilibrium `σ` of `nashThreePlayerIntPayoff` over `ℝ` is symmetric
across all three players and satisfies `(2 * (σ 0).weights 1 + 1) ^ 2 = 3`. -/
theorem eq_and_sq_eq_three_of_isMixedNashEquilibrium_nashThreePlayerIntPayoff
    {σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2)}
    (h : IsMixedNashEquilibrium (fun k a ↦ (nashThreePlayerIntPayoff k a : ℝ)) σ) :
    (σ 0).weights 1 = (σ 1).weights 1 ∧
      (σ 1).weights 1 = (σ 2).weights 1 ∧
      (2 * (σ 0).weights 1 + 1) ^ 2 = 3 := by
  let p := (σ 0).weights 1; let q := (σ 1).weights 1; let r := (σ 2).weights 1
  obtain ⟨hp_pos, hp_lt⟩ := nashThreePlayer_weights_pos_and_lt_one h 0
  obtain ⟨hq_pos, hq_lt⟩ := nashThreePlayer_weights_pos_and_lt_one h 1
  obtain ⟨hr_pos, hr_lt⟩ := nashThreePlayer_weights_pos_and_lt_one h 2
  have heq (i : Fin 3) (hi0 : 0 < (σ i).weights 0) (hi1 : 0 < (σ i).weights 1) :
      2 * (σ (i + 1)).weights 1 * (1 + (σ (i + 2)).weights 1) = 1 := by
    have hb := nashThreePlayer_bestResponse_imp h i
    nlinarith [hb.1 hi0, hb.2 hi1]
  have heq0 : 2 * q * (1 + r) = 1 :=
    heq 0 (by have := (σ 0).total_fin_two; linarith) hp_pos
  have heq1 : 2 * r * (1 + p) = 1 :=
    heq 1 (by have := (σ 1).total_fin_two; linarith) hq_pos
  have heq2 : 2 * p * (1 + q) = 1 :=
    heq 2 (by have := (σ 2).total_fin_two; linarith) hr_pos
  have hpq : p = q := by
    rcases lt_trichotomy p q with hlt | heq' | hgt
    · have hpr : p < r := inv_rel_anti hr_pos hp_pos hp_pos heq1 heq2 hlt
      have hqr : q < r := inv_rel_anti hr_pos hq_pos hp_pos heq1 heq0 hpr
      exact False.elim (lt_asymm hlt (inv_rel_anti hp_pos hq_pos hq_pos heq2 heq0 hqr))
    · exact heq'
    · have hrp : r < p := inv_rel_anti hp_pos hr_pos hq_pos heq2 heq1 hgt
      have hrq : r < q := inv_rel_anti hq_pos hr_pos hr_pos heq0 heq1 hrp
      exact False.elim (lt_asymm hgt (inv_rel_anti hq_pos hp_pos hr_pos heq0 heq2 hrq))
  have hqr : q = r := by rw [← hpq] at heq0; nlinarith [heq0, heq2, hp_pos]
  exact ⟨hpq, hqr, by rw [← hpq] at heq2; nlinarith [heq2]⟩

private lemma rat_sq_ne_three (s : ℚ) : s ^ 2 ≠ 3 := by
  intro hs
  have hden_ne : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_ne_zero
  have hq : (s.num : ℚ) ^ 2 = 3 * (s.den : ℚ) ^ 2 := by
    have hdiv : ((s.num : ℚ) / s.den) ^ 2 = 3 := by rwa [s.num_div_den]
    rw [div_pow] at hdiv
    exact (div_eq_iff (pow_ne_zero 2 hden_ne)).mp hdiv
  have hz : s.num ^ 2 = 3 * (s.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : s.num.natAbs ^ 2 = 3 * s.den ^ 2 := by
    have habs : (s.num.natAbs : ℤ) ^ 2 = s.num ^ 2 := Int.natAbs_sq s.num
    exact_mod_cast habs.trans hz
  have hdvd_a : 3 ∣ s.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨s.den ^ 2, hn⟩
  obtain ⟨k, hk⟩ := id hdvd_a
  have hbk : s.den ^ 2 = 3 * k ^ 2 := by rw [hk] at hn; nlinarith
  have hdvd_b : 3 ∣ s.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨k ^ 2, hbk⟩
  have hdvd_one : 3 ∣ 1 := s.reduced ▸ Nat.dvd_gcd hdvd_a hdvd_b
  omega

/-- `nashThreePlayerIntPayoff` admits no mixed-strategy Nash equilibrium with rational strategy
weights. -/
theorem not_exists_rat_isMixedNashEquilibrium_nashThreePlayerIntPayoff :
    ¬ ∃ σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2),
      IsMixedNashEquilibrium (fun i a ↦ (nashThreePlayerIntPayoff i a : ℝ)) σ ∧
        ∀ (i : Fin 3) (a : Fin 2), ∃ q : ℚ, (σ i).weights a = (q : ℝ) := by
  rintro ⟨σ, hσ, hrat⟩
  obtain ⟨-, -, hsq⟩ := eq_and_sq_eq_three_of_isMixedNashEquilibrium_nashThreePlayerIntPayoff hσ
  obtain ⟨q, hq⟩ := hrat 0 1
  rw [hq] at hsq
  exact rat_sq_ne_three (2 * q + 1) (by exact_mod_cast hsq)

/-- **Nash's 3-player irrationality theorem**: there exists a three-player `2 × 2 × 2` game with
integer payoffs that possesses a real mixed-strategy Nash equilibrium, yet possesses **no**
mixed-strategy Nash equilibrium with rational strategy weights. This shows that the two-player
assumption in `exists_rat_isBimatrixNash` cannot be relaxed even to three binary-action players. -/
theorem exists_three_player_int_game_no_rational_nash :
    ∃ u : Fin 3 → (Fin 3 → Fin 2) → ℤ,
      (∃ σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2),
        IsMixedNashEquilibrium (fun i a ↦ (u i a : ℝ)) σ) ∧
      ¬ ∃ σ : Fin 3 → Convexity.StdSimplex ℝ (Fin 2),
        IsMixedNashEquilibrium (fun i a ↦ (u i a : ℝ)) σ ∧
          ∀ (i : Fin 3) (a : Fin 2), ∃ q : ℚ, (σ i).weights a = (q : ℝ) :=
  ⟨nashThreePlayerIntPayoff,
    exists_isMixedNashEquilibrium (fun i a ↦ (nashThreePlayerIntPayoff i a : ℝ)),
    not_exists_rat_isMixedNashEquilibrium_nashThreePlayerIntPayoff⟩

private def ratMatchingPenniesMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = j then 1 else -1

/-- Nontrivial `2 × 2` separation witness for `IsBimatrixNash` over `ℚ`: rational Matching Pennies
admits the uniform mixed equilibrium `(1/2, 1/2)` while admitting no pure equilibrium
`(Pi.single i₀ 1, Pi.single j₀ 1)`. -/
theorem exists_nontrivial_rat_isBimatrixNash_no_pure :
    ∃ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ),
      Nontrivial (Fin m) ∧ Nontrivial (Fin n) ∧
        IsBimatrixNash A B x y ∧
        ¬ ∃ (i₀ : Fin m) (j₀ : Fin n),
          IsBimatrixNash A B (Pi.single i₀ 1) (Pi.single j₀ 1) := by
  refine ⟨2, 2, ratMatchingPenniesMatrix, -ratMatchingPenniesMatrix, fun _ ↦ 1 / 2,
    fun _ ↦ 1 / 2, inferInstance, inferInstance, ?_, ?_⟩
  · rw [isBimatrixNash_iff]
    refine ⟨fun _ ↦ by norm_num, by simp, fun _ ↦ by norm_num, by simp,
      fun i ↦ by fin_cases i <;> simp [ratMatchingPenniesMatrix, Matrix.mulVec, dotProduct],
      fun j ↦ by fin_cases j <;> simp [ratMatchingPenniesMatrix, Matrix.mulVec, dotProduct]⟩
  · rintro ⟨i₀, j₀, h⟩
    have hrow := h.row_bestResponse
    have hcol := h.col_bestResponse
    fin_cases i₀ <;> fin_cases j₀
    · have hc := hcol 1
      simp [ratMatchingPenniesMatrix, Matrix.mulVec, dotProduct] at hc; linarith
    · have hr := hrow 1
      simp [ratMatchingPenniesMatrix, Matrix.mulVec, dotProduct] at hr; linarith
    · have hr := hrow 0
      simp [ratMatchingPenniesMatrix, Matrix.mulVec, dotProduct] at hr; linarith
    · have hc := hcol 0
      simp [ratMatchingPenniesMatrix, Matrix.mulVec, dotProduct] at hc; linarith

/-- Nontrivial negative witness for `IsBimatrixNash` over `ℚ` on a `2 × 2` game. -/
theorem exists_nontrivial_not_isBimatrixNash :
    ∃ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ),
      Nontrivial (Fin m) ∧ Nontrivial (Fin n) ∧ ¬ IsBimatrixNash A B x y := by
  obtain ⟨m, n, A, B, _, _, hm, hn, -, hno⟩ := exists_nontrivial_rat_isBimatrixNash_no_pure
  obtain ⟨i₀⟩ : Nonempty (Fin m) := hm.to_nonempty
  obtain ⟨j₀⟩ : Nonempty (Fin n) := hn.to_nonempty
  exact ⟨m, n, A, B, Pi.single i₀ 1, Pi.single j₀ 1, hm, hn, fun h ↦ hno ⟨i₀, j₀, h⟩⟩

end BaseCasesAndSharpness

end GameTheory

end
