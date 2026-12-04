module

public import PaperLib.Optimization.GameTheory.ClearedBimatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Two-Action Polymatrix Games and Reduction to Two-Player Bimatrix Games

This module defines bipartite two-action rational polymatrix games (`BipartitePolymatrixGame N`)
with `N` Left players and `N` Right players, their $\varepsilon$-well-supported Nash equilibria
(`IsEpsWSNE`), the Daskalakis–Goldberg–Papadimitriou / Chen–Deng–Teng / Rubinstein
hide-and-seek embedding into a single `(2 * N) × (2 * N)` two-player rational bimatrix game
(`BipartitePolymatrixGame.toRatBimatrixGame`), and exact/approximate gadget lemmas for clamped
affine arithmetic, threshold comparisons, and Boolean gates at $\varepsilon$-well-supported Nash
equilibria.

## Main declarations

- `PaperLib.Optimization.GameTheory.BimatrixPPAD.BipartitePolymatrixGame`: bipartite two-action
  rational polymatrix game with linear payoff advantages `advL` and `advR`.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.IsEpsWSNE`: $\varepsilon$-well-supported Nash
  equilibrium predicate over `ℚ`.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.BipartitePolymatrixGame.toRatBimatrixGame`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.isEpsWSNE_of_isBimatrixNash`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.isEpsWSNE_of_toRatBimatrixGame_isNash`:
  reduction from bipartite polymatrix $\varepsilon$-WSNE to exact two-player bimatrix Nash
  equilibrium via the hide-and-seek pursuit-evasion matrix `±M · I_N`.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.IsEpsWSNE.clampedAffine`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.IsEpsWSNE.threshold_gt`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.IsEpsWSNE.threshold_lt`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.IsEpsWSNE.boolNot`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.IsEpsWSNE.boolAnd`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.IsEpsWSNE.boolOr`:
  generalized-circuit gadget soundness at $\varepsilon$-well-supported Nash equilibria.
-/

public section

namespace PaperLib.Optimization.GameTheory.BimatrixPPAD

open scoped Matrix
open _root_.GameTheory

/-! ### Bipartite Two-Action Polymatrix Games and $\varepsilon$-WSNE -/

/-- A bipartite two-action rational polymatrix game with `N` Left players and `N` Right players.
Each player selects action `0` or `1`; action `0` has baseline payoff `0` and action `1` has
affine payoff advantage `advL` (resp. `advR`) over action `0`. -/
structure BipartitePolymatrixGame (N : ℕ) where
  /-- Constant bias `c^L_i` in Left player `i`'s advantage of action `1` over action `0`. -/
  biasL : Fin N → ℚ
  /-- Linear interaction weight `w^L_{i, j}` of Right player `j` on Left player `i`. -/
  weightL : Fin N → Fin N → ℚ
  /-- Constant bias `c^R_j` in Right player `j`'s advantage of action `1` over action `0`. -/
  biasR : Fin N → ℚ
  /-- Linear interaction weight `w^R_{j, i}` of Left player `i` on Right player `j`. -/
  weightR : Fin N → Fin N → ℚ

/-- Payoff advantage of action `1` over action `0` for Left player `i` against Right probabilities
`q : Fin N → ℚ`. -/
def BipartitePolymatrixGame.advL {N : ℕ} (G : BipartitePolymatrixGame N)
    (q : Fin N → ℚ) (i : Fin N) : ℚ :=
  G.biasL i + ∑ j : Fin N, G.weightL i j * q j

/-- Definitional formula for `BipartitePolymatrixGame.advL`. -/
theorem BipartitePolymatrixGame.advL_def {N : ℕ} (G : BipartitePolymatrixGame N)
    (q : Fin N → ℚ) (i : Fin N) :
    G.advL q i = G.biasL i + ∑ j : Fin N, G.weightL i j * q j := by rfl

/-- Payoff advantage of action `1` over action `0` for Right player `j` against Left probabilities
`p : Fin N → ℚ`. -/
def BipartitePolymatrixGame.advR {N : ℕ} (G : BipartitePolymatrixGame N)
    (p : Fin N → ℚ) (j : Fin N) : ℚ :=
  G.biasR j + ∑ i : Fin N, G.weightR j i * p i

/-- Definitional formula for `BipartitePolymatrixGame.advR`. -/
theorem BipartitePolymatrixGame.advR_def {N : ℕ} (G : BipartitePolymatrixGame N)
    (p : Fin N → ℚ) (j : Fin N) :
    G.advR p j = G.biasR j + ∑ i : Fin N, G.weightR j i * p i := by rfl

/-- An $\varepsilon$-well-supported Nash equilibrium `(p, q)` of a bipartite two-action polymatrix
game `G`: every probability lies in `[0, 1]`, any player whose advantage strictly exceeds `ε`
plays action `1` with probability `1`, and any player whose advantage is strictly below `-ε` plays
action `0` with probability `1`. -/
def IsEpsWSNE {N : ℕ} (G : BipartitePolymatrixGame N) (ε : ℚ) (p q : Fin N → ℚ) : Prop :=
  (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
  (∀ j, 0 ≤ q j ∧ q j ≤ 1) ∧
  (∀ i, ε < G.advL q i → p i = 1) ∧
  (∀ i, G.advL q i < -ε → p i = 0) ∧
  (∀ j, ε < G.advR p j → q j = 1) ∧
  (∀ j, G.advR p j < -ε → q j = 0)

/-- Definitional formula for `IsEpsWSNE`. -/
theorem isEpsWSNE_def {N : ℕ} (G : BipartitePolymatrixGame N) (ε : ℚ) (p q : Fin N → ℚ) :
    IsEpsWSNE G ε p q =
      ((∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
       (∀ j, 0 ≤ q j ∧ q j ≤ 1) ∧
       (∀ i, ε < G.advL q i → p i = 1) ∧
       (∀ i, G.advL q i < -ε → p i = 0) ∧
       (∀ j, ε < G.advR p j → q j = 1) ∧
       (∀ j, G.advR p j < -ε → q j = 0)) := by rfl

/-! ### Hide-and-Seek Embedding into a Single Two-Player Bimatrix Game -/

/-- Unscaled row-player `(2 * N) × (2 * N)` payoff matrix embedding `G` with hide-and-seek
pursuit weight `M`. Row `2 * i + a` represents Left player `i` playing action `a ∈ {0, 1}`,
and column `2 * j + b` represents Right player `j` playing action `b ∈ {0, 1}`. -/
def BipartitePolymatrixGame.toBimatrixPayoff1 {N : ℕ} (G : BipartitePolymatrixGame N) (M : ℚ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℚ :=
  Matrix.of fun r c ↦
    let i : Fin N := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    let j : Fin N := ⟨c.1 / 2, Nat.div_lt_of_lt_mul c.2⟩
    (if i = j then M else 0) +
      if r.1 % 2 = 1 then
        G.biasL i + if c.1 % 2 = 1 then (N : ℚ) * G.weightL i j else 0
      else 0

/-- Definitional formula for `BipartitePolymatrixGame.toBimatrixPayoff1`. -/
theorem BipartitePolymatrixGame.toBimatrixPayoff1_apply {N : ℕ}
    (G : BipartitePolymatrixGame N) (M : ℚ) (r c : Fin (2 * N)) :
    G.toBimatrixPayoff1 M r c =
      (if r.1 / 2 = c.1 / 2 then M else 0) +
        if r.1 % 2 = 1 then
          G.biasL ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩ +
            if c.1 % 2 = 1 then
              (N : ℚ) * G.weightL ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
                ⟨c.1 / 2, Nat.div_lt_of_lt_mul c.2⟩
            else 0
        else 0 := by
  simp [BipartitePolymatrixGame.toBimatrixPayoff1, Fin.ext_iff]

/-- Unscaled column-player `(2 * N) × (2 * N)` payoff matrix embedding `G` with hide-and-seek
evasion weight `-M`. -/
def BipartitePolymatrixGame.toBimatrixPayoff2 {N : ℕ} (G : BipartitePolymatrixGame N) (M : ℚ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℚ :=
  Matrix.of fun r c ↦
    let i : Fin N := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    let j : Fin N := ⟨c.1 / 2, Nat.div_lt_of_lt_mul c.2⟩
    (if i = j then -M else 0) +
      if c.1 % 2 = 1 then
        G.biasR j + if r.1 % 2 = 1 then (N : ℚ) * G.weightR j i else 0
      else 0

/-- Definitional formula for `BipartitePolymatrixGame.toBimatrixPayoff2`. -/
theorem BipartitePolymatrixGame.toBimatrixPayoff2_apply {N : ℕ}
    (G : BipartitePolymatrixGame N) (M : ℚ) (r c : Fin (2 * N)) :
    G.toBimatrixPayoff2 M r c =
      (if r.1 / 2 = c.1 / 2 then -M else 0) +
        if c.1 % 2 = 1 then
          G.biasR ⟨c.1 / 2, Nat.div_lt_of_lt_mul c.2⟩ +
            if r.1 % 2 = 1 then
              (N : ℚ) * G.weightR ⟨c.1 / 2, Nat.div_lt_of_lt_mul c.2⟩
                ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
            else 0
        else 0 := by
  simp [BipartitePolymatrixGame.toBimatrixPayoff2, Fin.ext_iff]

/-- Scaled `(2 * N) × (2 * N)` `RatBimatrixGame` embedding a nonempty bipartite polymatrix game `G`
with hide-and-seek weight `M` and positive overall scaling factor `scale`. -/
def BipartitePolymatrixGame.toRatBimatrixGame {N : ℕ} (G : BipartitePolymatrixGame N)
    (hN : 0 < N) (M scale : ℚ) : RatBimatrixGame where
  rowsMinusOne := 2 * N - 1
  colsMinusOne := 2 * N - 1
  payoff1 := Matrix.of fun r c ↦
    scale * G.toBimatrixPayoff1 M (r.cast (by omega)) (c.cast (by omega))
  payoff2 := Matrix.of fun r c ↦
    scale * G.toBimatrixPayoff2 M (r.cast (by omega)) (c.cast (by omega))

/-- Definitional formula for the row count of `toRatBimatrixGame`. -/
@[simp] theorem BipartitePolymatrixGame.toRatBimatrixGame_rowsMinusOne {N : ℕ}
    (G : BipartitePolymatrixGame N) (hN : 0 < N) (M scale : ℚ) :
    (G.toRatBimatrixGame hN M scale).rowsMinusOne = 2 * N - 1 := by rfl

/-- Definitional formula for the column count of `toRatBimatrixGame`. -/
@[simp] theorem BipartitePolymatrixGame.toRatBimatrixGame_colsMinusOne {N : ℕ}
    (G : BipartitePolymatrixGame N) (hN : 0 < N) (M scale : ℚ) :
    (G.toRatBimatrixGame hN M scale).colsMinusOne = 2 * N - 1 := by rfl

/-- Definitional formula for player 1's payoff matrix in `toRatBimatrixGame`. -/
theorem BipartitePolymatrixGame.toRatBimatrixGame_payoff1_apply {N : ℕ}
    (G : BipartitePolymatrixGame N) (hN : 0 < N) (M scale : ℚ)
    (r : Fin ((G.toRatBimatrixGame hN M scale).rowsMinusOne + 1))
    (c : Fin ((G.toRatBimatrixGame hN M scale).colsMinusOne + 1)) :
    (G.toRatBimatrixGame hN M scale).payoff1 r c =
      scale * G.toBimatrixPayoff1 M
        ⟨r.1, by have := r.isLt; have := G.toRatBimatrixGame_rowsMinusOne hN M scale; omega⟩
        ⟨c.1, by have := c.isLt; have := G.toRatBimatrixGame_colsMinusOne hN M scale; omega⟩ := by
  rfl

/-- Definitional formula for player 2's payoff matrix in `toRatBimatrixGame`. -/
theorem BipartitePolymatrixGame.toRatBimatrixGame_payoff2_apply {N : ℕ}
    (G : BipartitePolymatrixGame N) (hN : 0 < N) (M scale : ℚ)
    (r : Fin ((G.toRatBimatrixGame hN M scale).rowsMinusOne + 1))
    (c : Fin ((G.toRatBimatrixGame hN M scale).colsMinusOne + 1)) :
    (G.toRatBimatrixGame hN M scale).payoff2 r c =
      scale * G.toBimatrixPayoff2 M
        ⟨r.1, by have := r.isLt; have := G.toRatBimatrixGame_rowsMinusOne hN M scale; omega⟩
        ⟨c.1, by have := c.isLt; have := G.toRatBimatrixGame_colsMinusOne hN M scale; omega⟩ := by
  rfl

/-- Total probability mass assigned to player block `i : Fin N` inside a length-`2 * N` mixed
strategy `x : Fin (2 * N) → ℚ`. -/
def blockMass {N : ℕ} (x : Fin (2 * N) → ℚ) (i : Fin N) : ℚ :=
  x ⟨2 * i.1, by omega⟩ + x ⟨2 * i.1 + 1, by omega⟩

/-- Definitional formula for `blockMass`. -/
theorem blockMass_def {N : ℕ} (x : Fin (2 * N) → ℚ) (i : Fin N) :
    blockMass x i = x ⟨2 * i.1, by omega⟩ + x ⟨2 * i.1 + 1, by omega⟩ := by rfl

/-- Conditional probability of playing action `1` within player block `i : Fin N`. -/
def condProb {N : ℕ} (x : Fin (2 * N) → ℚ) (i : Fin N) : ℚ :=
  x ⟨2 * i.1 + 1, by omega⟩ / blockMass x i

/-- Definitional formula for `condProb`. -/
theorem condProb_def {N : ℕ} (x : Fin (2 * N) → ℚ) (i : Fin N) :
    condProb x i = x ⟨2 * i.1 + 1, by omega⟩ / blockMass x i := by rfl

/-! ### Sum Decomposition and Block-Mass Concentration -/

private def finTwoMulEquiv (N : ℕ) : Fin (2 * N) ≃ Fin N × Fin 2 where
  toFun r := (⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩, ⟨r.1 % 2, Nat.mod_lt r.1 (by decide)⟩)
  invFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  left_inv r := by ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨i, a⟩
    ext
    · dsimp; omega
    · dsimp; omega

private lemma sum_fin_two_mul {N : ℕ} (f : Fin (2 * N) → ℚ) :
    ∑ r : Fin (2 * N), f r =
      ∑ i : Fin N, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  rw [← (finTwoMulEquiv N).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

private lemma sum_blockMass {N : ℕ} (x : Fin (2 * N) → ℚ) :
    ∑ i : Fin N, blockMass x i = ∑ r : Fin (2 * N), x r := by
  rw [sum_fin_two_mul]; rfl

private lemma mulVec_payoff1_even {N : ℕ} (G : BipartitePolymatrixGame N) (M : ℚ)
    (y : Fin (2 * N) → ℚ) (i : Fin N) :
    (G.toBimatrixPayoff1 M *ᵥ y) ⟨2 * i.1, by omega⟩ = M * blockMass y i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_two_mul]
  have hterm : ∀ j : Fin N,
      G.toBimatrixPayoff1 M ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ *
        y ⟨2 * j.1, by omega⟩ +
      G.toBimatrixPayoff1 M ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ *
        y ⟨2 * j.1 + 1, by omega⟩ =
      if i = j then M * blockMass y j else 0 := fun j ↦ by
    rw [BipartitePolymatrixGame.toBimatrixPayoff1_apply,
      BipartitePolymatrixGame.toBimatrixPayoff1_apply]
    have hdiv1 : (2 * i.1) / 2 = i.1 := by omega
    have hdiv2 : (2 * j.1) / 2 = j.1 := by omega
    have hdiv3 : (2 * j.1 + 1) / 2 = j.1 := by omega
    have hmod : (2 * i.1) % 2 = 0 := by omega
    simp only [hdiv1, hdiv2, hdiv3, hmod, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
    by_cases hij : i = j
    · subst hij; simp [blockMass, mul_add]
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma mulVec_payoff1_odd {N : ℕ} (G : BipartitePolymatrixGame N) (M : ℚ)
    (y : Fin (2 * N) → ℚ) (hy_sum : ∑ c, y c = 1) (i : Fin N) :
    (G.toBimatrixPayoff1 M *ᵥ y) ⟨2 * i.1 + 1, by omega⟩ =
      M * blockMass y i + G.biasL i +
        ∑ j : Fin N, (N : ℚ) * G.weightL i j * y ⟨2 * j.1 + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_two_mul]
  have hterm : ∀ j : Fin N,
      G.toBimatrixPayoff1 M ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ *
        y ⟨2 * j.1, by omega⟩ +
      G.toBimatrixPayoff1 M ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ *
        y ⟨2 * j.1 + 1, by omega⟩ =
      (if i = j then M * blockMass y j else 0) + G.biasL i * blockMass y j +
        (N : ℚ) * G.weightL i j * y ⟨2 * j.1 + 1, by omega⟩ := fun j ↦ by
    rw [BipartitePolymatrixGame.toBimatrixPayoff1_apply,
      BipartitePolymatrixGame.toBimatrixPayoff1_apply]
    have hdiv1 : (2 * i.1 + 1) / 2 = i.1 := by omega
    have hdiv2 : (2 * j.1) / 2 = j.1 := by omega
    have hdiv3 : (2 * j.1 + 1) / 2 = j.1 := by omega
    have hmod1 : (2 * i.1 + 1) % 2 = 1 := by omega
    have hmod2 : (2 * j.1) % 2 = 0 := by omega
    have hmod3 : (2 * j.1 + 1) % 2 = 1 := by omega
    simp only [hdiv1, hdiv2, hdiv3, hmod1, hmod2, hmod3, show (0 : ℕ) ≠ 1 by decide,
      ↓reduceIte, add_zero, Fin.eta]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, blockMass]; ring
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp only [hij, hne, ↓reduceIte, zero_add, blockMass]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, sum_blockMass, hy_sum, mul_one]

private lemma mulVec_payoff2_even {N : ℕ} (G : BipartitePolymatrixGame N) (M : ℚ)
    (x : Fin (2 * N) → ℚ) (j : Fin N) :
    ((G.toBimatrixPayoff2 M)ᵀ *ᵥ x) ⟨2 * j.1, by omega⟩ = -M * blockMass x j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [sum_fin_two_mul]
  have hterm : ∀ i : Fin N,
      G.toBimatrixPayoff2 M ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ *
        x ⟨2 * i.1, by omega⟩ +
      G.toBimatrixPayoff2 M ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ *
        x ⟨2 * i.1 + 1, by omega⟩ =
      if j = i then -M * blockMass x i else 0 := fun i ↦ by
    rw [BipartitePolymatrixGame.toBimatrixPayoff2_apply,
      BipartitePolymatrixGame.toBimatrixPayoff2_apply]
    have hdiv1 : (2 * i.1) / 2 = i.1 := by omega
    have hdiv2 : (2 * i.1 + 1) / 2 = i.1 := by omega
    have hdiv3 : (2 * j.1) / 2 = j.1 := by omega
    have hmod : (2 * j.1) % 2 = 0 := by omega
    simp only [hdiv1, hdiv2, hdiv3, hmod, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
    by_cases hji : j = i
    · subst hji; simp [blockMass, mul_add]
    · have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
      simp [hji, hne]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma mulVec_payoff2_odd {N : ℕ} (G : BipartitePolymatrixGame N) (M : ℚ)
    (x : Fin (2 * N) → ℚ) (hx_sum : ∑ r, x r = 1) (j : Fin N) :
    ((G.toBimatrixPayoff2 M)ᵀ *ᵥ x) ⟨2 * j.1 + 1, by omega⟩ =
      -M * blockMass x j + G.biasR j +
        ∑ i : Fin N, (N : ℚ) * G.weightR j i * x ⟨2 * i.1 + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [sum_fin_two_mul]
  have hterm : ∀ i : Fin N,
      G.toBimatrixPayoff2 M ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ *
        x ⟨2 * i.1, by omega⟩ +
      G.toBimatrixPayoff2 M ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ *
        x ⟨2 * i.1 + 1, by omega⟩ =
      (if j = i then -M * blockMass x i else 0) + G.biasR j * blockMass x i +
        (N : ℚ) * G.weightR j i * x ⟨2 * i.1 + 1, by omega⟩ := fun i ↦ by
    rw [BipartitePolymatrixGame.toBimatrixPayoff2_apply,
      BipartitePolymatrixGame.toBimatrixPayoff2_apply]
    have hdiv1 : (2 * i.1) / 2 = i.1 := by omega
    have hdiv2 : (2 * i.1 + 1) / 2 = i.1 := by omega
    have hdiv3 : (2 * j.1 + 1) / 2 = j.1 := by omega
    have hmod1 : (2 * i.1) % 2 = 0 := by omega
    have hmod2 : (2 * i.1 + 1) % 2 = 1 := by omega
    have hmod3 : (2 * j.1 + 1) % 2 = 1 := by omega
    simp only [hdiv1, hdiv2, hdiv3, hmod1, hmod2, hmod3, show (0 : ℕ) ≠ 1 by decide,
      ↓reduceIte, add_zero, Fin.eta]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, blockMass]; ring
    · have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
      simp only [hji, hne, ↓reduceIte, zero_add, blockMass]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, sum_blockMass, hx_sum, mul_one]

private lemma abs_payoff1_dev_le {N : ℕ} (G : BipartitePolymatrixGame N) (M U : ℚ)
    {y : Fin (2 * N) → ℚ} (hy_nn : ∀ c, 0 ≤ y c) (hy_sum : ∑ c, y c = 1)
    (hBoundL : ∀ i j, |G.biasL i| + (N : ℚ) * |G.weightL i j| ≤ U)
    (i : Fin N) :
    |(G.toBimatrixPayoff1 M *ᵥ y) ⟨2 * i.1 + 1, by omega⟩ - M * blockMass y i| ≤ U := by
  rw [mulVec_payoff1_odd G M y hy_sum i, add_assoc, add_sub_cancel_left]
  have h1a := abs_add_le (G.biasL i)
    (∑ j : Fin N, (N : ℚ) * G.weightL i j * y ⟨2 * j.1 + 1, by omega⟩)
  have h1b := Finset.abs_sum_le_sum_abs
    (fun j : Fin N ↦ (N : ℚ) * G.weightL i j * y ⟨2 * j.1 + 1, by omega⟩) Finset.univ
  have h2 : ∑ j : Fin N, |(N : ℚ) * G.weightL i j * y ⟨2 * j.1 + 1, by omega⟩| ≤
      ∑ j : Fin N, (U - |G.biasL i|) * blockMass y j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn0 : 0 ≤ y ⟨2 * j.1, by omega⟩ := hy_nn _
    have hnn1 : 0 ≤ y ⟨2 * j.1 + 1, by omega⟩ := hy_nn _
    have hle_mass : y ⟨2 * j.1 + 1, by omega⟩ ≤ blockMass y j := by
      simp only [blockMass]; linarith
    have hcoef : |(N : ℚ) * G.weightL i j| ≤ U - |G.biasL i| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]; linarith [hBoundL i j]
    rw [abs_mul, abs_of_nonneg hnn1]
    calc |(N : ℚ) * G.weightL i j| * y ⟨2 * j.1 + 1, by omega⟩
        ≤ (U - |G.biasL i|) * y ⟨2 * j.1 + 1, by omega⟩ :=
          mul_le_mul_of_nonneg_right hcoef hnn1
      _ ≤ (U - |G.biasL i|) * blockMass y j :=
          mul_le_mul_of_nonneg_left hle_mass (le_trans (abs_nonneg _) hcoef)
  rw [← Finset.mul_sum, sum_blockMass, hy_sum, mul_one] at h2
  linarith

private lemma abs_payoff2_dev_le {N : ℕ} (G : BipartitePolymatrixGame N) (M U : ℚ)
    {x : Fin (2 * N) → ℚ} (hx_nn : ∀ r, 0 ≤ x r) (hx_sum : ∑ r, x r = 1)
    (hBoundR : ∀ j i, |G.biasR j| + (N : ℚ) * |G.weightR j i| ≤ U)
    (j : Fin N) :
    |((G.toBimatrixPayoff2 M)ᵀ *ᵥ x) ⟨2 * j.1 + 1, by omega⟩ - (-M * blockMass x j)| ≤
      U := by
  rw [mulVec_payoff2_odd G M x hx_sum j, add_assoc, add_sub_cancel_left]
  have h1a := abs_add_le (G.biasR j)
    (∑ i : Fin N, (N : ℚ) * G.weightR j i * x ⟨2 * i.1 + 1, by omega⟩)
  have h1b := Finset.abs_sum_le_sum_abs
    (fun i : Fin N ↦ (N : ℚ) * G.weightR j i * x ⟨2 * i.1 + 1, by omega⟩) Finset.univ
  have h2 : ∑ i : Fin N, |(N : ℚ) * G.weightR j i * x ⟨2 * i.1 + 1, by omega⟩| ≤
      ∑ i : Fin N, (U - |G.biasR j|) * blockMass x i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn0 : 0 ≤ x ⟨2 * i.1, by omega⟩ := hx_nn _
    have hnn1 : 0 ≤ x ⟨2 * i.1 + 1, by omega⟩ := hx_nn _
    have hle_mass : x ⟨2 * i.1 + 1, by omega⟩ ≤ blockMass x i := by
      simp only [blockMass]; linarith
    have hcoef : |(N : ℚ) * G.weightR j i| ≤ U - |G.biasR j| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]; linarith [hBoundR j i]
    rw [abs_mul, abs_of_nonneg hnn1]
    calc |(N : ℚ) * G.weightR j i| * x ⟨2 * i.1 + 1, by omega⟩
        ≤ (U - |G.biasR j|) * x ⟨2 * i.1 + 1, by omega⟩ :=
          mul_le_mul_of_nonneg_right hcoef hnn1
      _ ≤ (U - |G.biasR j|) * blockMass x i :=
          mul_le_mul_of_nonneg_left hle_mass (le_trans (abs_nonneg _) hcoef)
  rw [← Finset.mul_sum, sum_blockMass, hx_sum, mul_one] at h2
  linarith

/-- **Hide-and-seek reduction from bipartite polymatrix $\varepsilon$-WSNE to exact two-player
bimatrix Nash equilibrium**: if `M > 4 * N * U` and `2 * N * U * W ≤ ε * M`, then every exact
rational Nash equilibrium `(x, y)` of `(G.toBimatrixPayoff1 M, G.toBimatrixPayoff2 M)` assigns
strictly positive mass to every block and its conditional probabilities `(condProb x, condProb y)`
form an $\varepsilon$-well-supported Nash equilibrium of `G`. -/
theorem isEpsWSNE_of_isBimatrixNash {N : ℕ} (hN : 0 < N)
    (G : BipartitePolymatrixGame N) (M U W ε : ℚ)
    (hU : 0 < U) (_hW : 0 ≤ W)
    (hM₁ : 4 * (N : ℚ) * U < M) (hM₂ : 2 * (N : ℚ) * U * W ≤ ε * M)
    (hBoundL : ∀ i j, |G.biasL i| + (N : ℚ) * |G.weightL i j| ≤ U)
    (hBoundR : ∀ j i, |G.biasR j| + (N : ℚ) * |G.weightR j i| ≤ U)
    (hSumL : ∀ i, ∑ j : Fin N, |G.weightL i j| ≤ W)
    (hSumR : ∀ j, ∑ i : Fin N, |G.weightR j i| ≤ W)
    {x y : Fin (2 * N) → ℚ}
    (hNash : IsBimatrixNash (G.toBimatrixPayoff1 M) (G.toBimatrixPayoff2 M) x y) :
    (∀ i, 0 < blockMass x i) ∧ (∀ j, 0 < blockMass y j) ∧
      IsEpsWSNE G ε (condProb x) (condProb y) := by
  have hNpos : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have hMpos : 0 < M := by nlinarith
  have ⟨hx_nn, hx_sum, hy_nn, hy_sum, hrow_br, hcol_br⟩ := isBimatrixNash_iff_support.mp hNash
  have hrow_dev (i : Fin N) :
      |(G.toBimatrixPayoff1 M *ᵥ y) ⟨2 * i.1 + 1, by omega⟩ - M * blockMass y i| ≤ U :=
    abs_payoff1_dev_le G M U hy_nn hy_sum hBoundL i
  have hcol_dev (j : Fin N) :
      |((G.toBimatrixPayoff2 M)ᵀ *ᵥ x) ⟨2 * j.1 + 1, by omega⟩ - (-M * blockMass x j)| ≤ U :=
    abs_payoff2_dev_le G M U hx_nn hx_sum hBoundR j
  have hrow_band (i : Fin N) (a : Fin 2) :
      M * blockMass y i - U ≤ (G.toBimatrixPayoff1 M *ᵥ y) ⟨2 * i.1 + a.1, by omega⟩ ∧
      (G.toBimatrixPayoff1 M *ᵥ y) ⟨2 * i.1 + a.1, by omega⟩ ≤ M * blockMass y i + U := by
    fin_cases a
    · simp only [add_zero, mulVec_payoff1_even]; constructor <;> linarith
    · have h := abs_le.mp (hrow_dev i); constructor <;> linarith
  have hcol_band (j : Fin N) (b : Fin 2) :
      -M * blockMass x j - U ≤
        ((G.toBimatrixPayoff2 M)ᵀ *ᵥ x) ⟨2 * j.1 + b.1, by omega⟩ ∧
      ((G.toBimatrixPayoff2 M)ᵀ *ᵥ x) ⟨2 * j.1 + b.1, by omega⟩ ≤
        -M * blockMass x j + U := by
    fin_cases b
    · simp only [add_zero, mulVec_payoff2_even]; constructor <;> linarith
    · have h := abs_le.mp (hcol_dev j); constructor <;> linarith
  -- Choose a block `jmax` maximizing `blockMass y` and `imin` minimizing `blockMass x`.
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ (blockMass y) hne
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ (blockMass x) hne
  have hjmax_ge : 1 / (N : ℚ) ≤ blockMass y jmax := by
    have hsum_le : ∑ j : Fin N, blockMass y j ≤ ∑ _j : Fin N, blockMass y jmax :=
      Finset.sum_le_sum fun j _ ↦ hjmax j (Finset.mem_univ j)
    rw [sum_blockMass, hy_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at hsum_le
    rw [div_le_iff₀ hNpos]; linarith
  -- First prove `blockMass x i ≤ blockMass x imin + 2 * U / M` for every `i`.
  have hX_spread : ∀ i : Fin N, M * (blockMass x i - blockMass x imin) ≤ 2 * U := by
    intro i
    by_contra hgt
    push Not at hgt
    -- Column player strictly prefers `imin` over both actions in block `i`, so `blockMass y i = 0`.
    have hyi_zero : blockMass y i = 0 := by
      have hzero_act : ∀ b : Fin 2, y ⟨2 * i.1 + b.1, by omega⟩ = 0 := fun b ↦ by
        by_contra hne0
        have hpos : 0 < y ⟨2 * i.1 + b.1, by omega⟩ :=
          lt_of_le_of_ne (hy_nn _) (Ne.symm hne0)
        have hbr := hcol_br ⟨2 * i.1 + b.1, by omega⟩ hpos ⟨2 * imin.1, by omega⟩
        have hb1 := (hcol_band i b).2
        have hb2 := (hcol_band imin 0).1
        simp only [Fin.val_zero, add_zero] at hb2
        linarith
      have h0 := hzero_act 0; have h1 := hzero_act 1
      simp only [Fin.val_zero, Fin.val_one, add_zero] at h0 h1
      simp [blockMass, h0, h1]
    -- Since `blockMass y jmax ≥ 1/N` and `M > 4*N*U`, row player puts 0 mass on block `i`.
    have hxi_zero : blockMass x i = 0 := by
      have hzero_act : ∀ a : Fin 2, x ⟨2 * i.1 + a.1, by omega⟩ = 0 := fun a ↦ by
        by_contra hne0
        have hpos : 0 < x ⟨2 * i.1 + a.1, by omega⟩ :=
          lt_of_le_of_ne (hx_nn _) (Ne.symm hne0)
        have hbr := hrow_br ⟨2 * i.1 + a.1, by omega⟩ hpos ⟨2 * jmax.1, by omega⟩
        have hb1 := (hrow_band i a).2
        have hb2 := (hrow_band jmax 0).1
        simp only [Fin.val_zero, add_zero] at hb2
        have hMj : 4 * U < M * blockMass y jmax := by
          have h1 : M * (1 / (N : ℚ)) ≤ M * blockMass y jmax :=
            mul_le_mul_of_nonneg_left hjmax_ge hMpos.le
          have h2 : 4 * U < M * (1 / (N : ℚ)) := by
            rw [mul_one_div, lt_div_iff₀ hNpos]; linarith
          linarith
        rw [hyi_zero, mul_zero] at hb1
        linarith
      have h0 := hzero_act 0; have h1 := hzero_act 1
      simp only [Fin.val_zero, Fin.val_one, add_zero] at h0 h1
      simp [blockMass, h0, h1]
    have himin_nn : 0 ≤ blockMass x imin := add_nonneg (hx_nn _) (hx_nn _)
    rw [hxi_zero] at hgt
    nlinarith
  -- Deduce `|N * blockMass x i - 1| ≤ 2 * N * U / M` and `0 < blockMass x i` for all `i`.
  have hX_conc : ∀ i : Fin N, M * |(N : ℚ) * blockMass x i - 1| ≤ 2 * (N : ℚ) * U := by
    intro i
    have hsum_x : ∑ k : Fin N, blockMass x k = 1 := by rw [sum_blockMass, hx_sum]
    have hdiff : ∀ k : Fin N, M * (blockMass x k - blockMass x i) ≤ 2 * U := fun k ↦ by
      have h1 := hX_spread k
      have h2 : blockMass x imin ≤ blockMass x i := himin i (Finset.mem_univ i)
      nlinarith
    have hdiff' : ∀ k : Fin N, M * (blockMass x i - blockMass x k) ≤ 2 * U := fun k ↦ by
      have h1 := hX_spread i
      have h2 : blockMass x imin ≤ blockMass x k := himin k (Finset.mem_univ k)
      nlinarith
    have hup : M * ((N : ℚ) * blockMass x i - 1) ≤ 2 * (N : ℚ) * U := by
      have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hdiff' k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_x] at hs
      linarith
    have hlo : M * (1 - (N : ℚ) * blockMass x i) ≤ 2 * (N : ℚ) * U := by
      have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hdiff k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_x] at hs
      linarith
    rw [← abs_of_pos hMpos, ← abs_mul, abs_le]
    constructor <;> linarith
  have hX_pos : ∀ i : Fin N, 0 < blockMass x i := fun i ↦ by
    have hi := hX_conc i
    rw [← abs_of_pos hMpos, ← abs_mul, abs_le] at hi
    have hpos : 0 < (N : ℚ) * blockMass x i := by nlinarith [hi.1]
    nlinarith
  -- Every `blockMass x i > 0`, so row player plays every block `i`, giving `M*(Y_jmax - Y_i) ≤ 2U`.
  have hY_spread : ∀ j : Fin N, M * (blockMass y jmax - blockMass y j) ≤ 2 * U := by
    intro j
    have hpos_j := hX_pos j
    have hex_a : ∃ a : Fin 2, 0 < x ⟨2 * j.1 + a.1, by omega⟩ := by
      by_contra hall; push Not at hall
      have h0 := hall 0; have h1 := hall 1
      simp only [Fin.val_zero, Fin.val_one, add_zero] at h0 h1
      have hnn0 := hx_nn ⟨2 * j.1, by omega⟩; have hnn1 := hx_nn ⟨2 * j.1 + 1, by omega⟩
      simp only [blockMass] at hpos_j; linarith
    obtain ⟨a, ha⟩ := hex_a
    have hbr := hrow_br ⟨2 * j.1 + a.1, by omega⟩ ha ⟨2 * jmax.1, by omega⟩
    have hb1 := (hrow_band j a).2
    have hb2 := (hrow_band jmax 0).1
    simp only [Fin.val_zero, add_zero] at hb2
    linarith
  have hY_conc : ∀ j : Fin N, M * |(N : ℚ) * blockMass y j - 1| ≤ 2 * (N : ℚ) * U := by
    intro j
    have hsum_y : ∑ k : Fin N, blockMass y k = 1 := by rw [sum_blockMass, hy_sum]
    have hdiff : ∀ k : Fin N, M * (blockMass y k - blockMass y j) ≤ 2 * U := fun k ↦ by
      have h1 := hY_spread j
      have h2 : blockMass y k ≤ blockMass y jmax := hjmax k (Finset.mem_univ k)
      nlinarith
    have hdiff' : ∀ k : Fin N, M * (blockMass y j - blockMass y k) ≤ 2 * U := fun k ↦ by
      have h1 := hY_spread k
      have h2 : blockMass y j ≤ blockMass y jmax := hjmax j (Finset.mem_univ j)
      nlinarith
    have hup : M * ((N : ℚ) * blockMass y j - 1) ≤ 2 * (N : ℚ) * U := by
      have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hdiff' k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_y] at hs
      linarith
    have hlo : M * (1 - (N : ℚ) * blockMass y j) ≤ 2 * (N : ℚ) * U := by
      have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hdiff k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_y] at hs
      linarith
    rw [← abs_of_pos hMpos, ← abs_mul, abs_le]
    constructor <;> linarith
  have hY_pos : ∀ j : Fin N, 0 < blockMass y j := fun j ↦ by
    have hj := hY_conc j
    rw [← abs_of_pos hMpos, ← abs_mul, abs_le] at hj
    have hpos : 0 < (N : ℚ) * blockMass y j := by nlinarith [hj.1]
    nlinarith
  -- Conditional probabilities lie in `[0, 1]`.
  have hp_mem : ∀ i : Fin N, 0 ≤ condProb x i ∧ condProb x i ≤ 1 := fun i ↦ by
    have hpos := hX_pos i
    have h0 := hx_nn ⟨2 * i.1, by omega⟩; have h1 := hx_nn ⟨2 * i.1 + 1, by omega⟩
    exact ⟨div_nonneg h1 hpos.le, (div_le_one hpos).mpr (by simp only [blockMass]; linarith)⟩
  have hq_mem : ∀ j : Fin N, 0 ≤ condProb y j ∧ condProb y j ≤ 1 := fun j ↦ by
    have hpos := hY_pos j
    have h0 := hy_nn ⟨2 * j.1, by omega⟩; have h1 := hy_nn ⟨2 * j.1 + 1, by omega⟩
    exact ⟨div_nonneg h1 hpos.le, (div_le_one hpos).mpr (by simp only [blockMass]; linarith)⟩
  -- Row payoff difference approximates `G.advL (condProb y) i` within `ε`.
  have hrow_diff (i : Fin N) :
      |((G.toBimatrixPayoff1 M *ᵥ y) ⟨2 * i.1 + 1, by omega⟩ -
        (G.toBimatrixPayoff1 M *ᵥ y) ⟨2 * i.1, by omega⟩) - G.advL (condProb y) i| ≤
        ε := by
    rw [mulVec_payoff1_odd G M y hy_sum i, mulVec_payoff1_even G M y i,
      BipartitePolymatrixGame.advL_def]
    have hrewrite :
        (M * blockMass y i + G.biasL i +
          ∑ j : Fin N, (N : ℚ) * G.weightL i j * y ⟨2 * j.1 + 1, by omega⟩ -
            M * blockMass y i) -
        (G.biasL i + ∑ j : Fin N, G.weightL i j * condProb y j) =
        ∑ j : Fin N, ((N : ℚ) * blockMass y j - 1) * G.weightL i j * condProb y j := by
      rw [show (M * blockMass y i + G.biasL i +
            ∑ j : Fin N, (N : ℚ) * G.weightL i j * y ⟨2 * j.1 + 1, by omega⟩ -
            M * blockMass y i) -
          (G.biasL i + ∑ j : Fin N, G.weightL i j * condProb y j) =
          ∑ j : Fin N, ((N : ℚ) * G.weightL i j * y ⟨2 * j.1 + 1, by omega⟩ -
            G.weightL i j * condProb y j) by rw [Finset.sum_sub_distrib]; ring]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmy : y ⟨2 * j.1 + 1, by omega⟩ = blockMass y j * condProb y j := by
        simp only [condProb]; rw [mul_div_cancel₀ _ (hY_pos j).ne']
      rw [hmy]; ring
    rw [hrewrite]
    have hM_bound : M * |∑ j : Fin N, ((N : ℚ) * blockMass y j - 1) * G.weightL i j *
        condProb y j| ≤ M * ε := by
      calc M * |∑ j : Fin N, ((N : ℚ) * blockMass y j - 1) * G.weightL i j * condProb y j|
          ≤ M * ∑ j : Fin N, |((N : ℚ) * blockMass y j - 1) * G.weightL i j * condProb y j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hMpos.le
        _ = ∑ j : Fin N,
              (M * |(N : ℚ) * blockMass y j - 1|) * |G.weightL i j| * |condProb y j| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_mul]; ring
        _ ≤ ∑ j : Fin N, (2 * (N : ℚ) * U) * |G.weightL i j| * 1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hq1 : |condProb y j| ≤ 1 := by
              rw [abs_of_nonneg (hq_mem j).1]; exact (hq_mem j).2
            calc (M * |(N : ℚ) * blockMass y j - 1|) * |G.weightL i j| * |condProb y j|
                ≤ (2 * (N : ℚ) * U) * |G.weightL i j| * |condProb y j| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hY_conc j) (abs_nonneg _)) (abs_nonneg _)
              _ ≤ (2 * (N : ℚ) * U) * |G.weightL i j| * 1 :=
                  mul_le_mul_of_nonneg_left hq1 (mul_nonneg (by positivity) (abs_nonneg _))
        _ = (2 * (N : ℚ) * U) * ∑ j : Fin N, |G.weightL i j| := by
            simp only [mul_one, ← Finset.mul_sum]
        _ ≤ 2 * (N : ℚ) * U * W :=
            mul_le_mul_of_nonneg_left (hSumL i) (by positivity)
        _ ≤ M * ε := by linarith
    exact le_of_mul_le_mul_left hM_bound hMpos
  -- Column payoff difference approximates `G.advR (condProb x) j` within `ε`.
  have hcol_diff (j : Fin N) :
      |(((G.toBimatrixPayoff2 M)ᵀ *ᵥ x) ⟨2 * j.1 + 1, by omega⟩ -
        ((G.toBimatrixPayoff2 M)ᵀ *ᵥ x) ⟨2 * j.1, by omega⟩) - G.advR (condProb x) j| ≤
        ε := by
    rw [mulVec_payoff2_odd G M x hx_sum j, mulVec_payoff2_even G M x j,
      BipartitePolymatrixGame.advR_def]
    have hrewrite :
        (-M * blockMass x j + G.biasR j +
          ∑ i : Fin N, (N : ℚ) * G.weightR j i * x ⟨2 * i.1 + 1, by omega⟩ -
          -M * blockMass x j) -
        (G.biasR j + ∑ i : Fin N, G.weightR j i * condProb x i) =
        ∑ i : Fin N, ((N : ℚ) * blockMass x i - 1) * G.weightR j i * condProb x i := by
      rw [show (-M * blockMass x j + G.biasR j +
            ∑ i : Fin N, (N : ℚ) * G.weightR j i * x ⟨2 * i.1 + 1, by omega⟩ -
            -M * blockMass x j) -
          (G.biasR j + ∑ i : Fin N, G.weightR j i * condProb x i) =
          ∑ i : Fin N, ((N : ℚ) * G.weightR j i * x ⟨2 * i.1 + 1, by omega⟩ -
            G.weightR j i * condProb x i) by rw [Finset.sum_sub_distrib]; ring]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmx : x ⟨2 * i.1 + 1, by omega⟩ = blockMass x i * condProb x i := by
        simp only [condProb]; rw [mul_div_cancel₀ _ (hX_pos i).ne']
      rw [hmx]; ring
    rw [hrewrite]
    have hM_bound : M * |∑ i : Fin N, ((N : ℚ) * blockMass x i - 1) * G.weightR j i *
        condProb x i| ≤ M * ε := by
      calc M * |∑ i : Fin N, ((N : ℚ) * blockMass x i - 1) * G.weightR j i * condProb x i|
          ≤ M * ∑ i : Fin N, |((N : ℚ) * blockMass x i - 1) * G.weightR j i * condProb x i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hMpos.le
        _ = ∑ i : Fin N,
              (M * |(N : ℚ) * blockMass x i - 1|) * |G.weightR j i| * |condProb x i| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by
              rw [abs_mul, abs_mul]; ring
        _ ≤ ∑ i : Fin N, (2 * (N : ℚ) * U) * |G.weightR j i| * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hp1 : |condProb x i| ≤ 1 := by
              rw [abs_of_nonneg (hp_mem i).1]; exact (hp_mem i).2
            calc (M * |(N : ℚ) * blockMass x i - 1|) * |G.weightR j i| * |condProb x i|
                ≤ (2 * (N : ℚ) * U) * |G.weightR j i| * |condProb x i| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hX_conc i) (abs_nonneg _)) (abs_nonneg _)
              _ ≤ (2 * (N : ℚ) * U) * |G.weightR j i| * 1 :=
                  mul_le_mul_of_nonneg_left hp1 (mul_nonneg (by positivity) (abs_nonneg _))
        _ = (2 * (N : ℚ) * U) * ∑ i : Fin N, |G.weightR j i| := by
            simp only [mul_one, ← Finset.mul_sum]
        _ ≤ 2 * (N : ℚ) * U * W :=
            mul_le_mul_of_nonneg_left (hSumR j) (by positivity)
        _ ≤ M * ε := by linarith
    exact le_of_mul_le_mul_left hM_bound hMpos
  refine ⟨hX_pos, hY_pos, hp_mem, hq_mem, ?_, ?_, ?_, ?_⟩
  · intro i hgt
    have hdiff := (abs_le.mp (hrow_diff i)).1
    have hx0 : x ⟨2 * i.1, by omega⟩ = 0 := by
      by_contra hne0
      have hpos : 0 < x ⟨2 * i.1, by omega⟩ := lt_of_le_of_ne (hx_nn _) (Ne.symm hne0)
      have hbr := hrow_br ⟨2 * i.1, by omega⟩ hpos ⟨2 * i.1 + 1, by omega⟩
      linarith
    simp only [condProb, blockMass, hx0, zero_add]
    have hpos1 : 0 < x ⟨2 * i.1 + 1, by omega⟩ := by
      have := hX_pos i; simp only [blockMass, hx0, zero_add] at this; exact this
    exact div_self hpos1.ne'
  · intro i hlt
    have hdiff := (abs_le.mp (hrow_diff i)).2
    have hx1 : x ⟨2 * i.1 + 1, by omega⟩ = 0 := by
      by_contra hne0
      have hpos : 0 < x ⟨2 * i.1 + 1, by omega⟩ := lt_of_le_of_ne (hx_nn _) (Ne.symm hne0)
      have hbr := hrow_br ⟨2 * i.1 + 1, by omega⟩ hpos ⟨2 * i.1, by omega⟩
      linarith
    simp [condProb, hx1]
  · intro j hgt
    have hdiff := (abs_le.mp (hcol_diff j)).1
    have hy0 : y ⟨2 * j.1, by omega⟩ = 0 := by
      by_contra hne0
      have hpos : 0 < y ⟨2 * j.1, by omega⟩ := lt_of_le_of_ne (hy_nn _) (Ne.symm hne0)
      have hbr := hcol_br ⟨2 * j.1, by omega⟩ hpos ⟨2 * j.1 + 1, by omega⟩
      linarith
    simp only [condProb, blockMass, hy0, zero_add]
    have hpos1 : 0 < y ⟨2 * j.1 + 1, by omega⟩ := by
      have := hY_pos j; simp only [blockMass, hy0, zero_add] at this; exact this
    exact div_self hpos1.ne'
  · intro j hlt
    have hdiff := (abs_le.mp (hcol_diff j)).2
    have hy1 : y ⟨2 * j.1 + 1, by omega⟩ = 0 := by
      by_contra hne0
      have hpos : 0 < y ⟨2 * j.1 + 1, by omega⟩ := lt_of_le_of_ne (hy_nn _) (Ne.symm hne0)
      have hbr := hcol_br ⟨2 * j.1 + 1, by omega⟩ hpos ⟨2 * j.1, by omega⟩
      linarith
    simp [condProb, hy1]

/-- Scaled version of `isEpsWSNE_of_isBimatrixNash` directly consuming a `RatBimatrixGame.IsNash`
equilibrium of `G.toRatBimatrixGame hN M scale` for any `scale > 0`. -/
theorem isEpsWSNE_of_toRatBimatrixGame_isNash {N : ℕ} (hN : 0 < N)
    (G : BipartitePolymatrixGame N) (M scale U W ε : ℚ)
    (hscale : 0 < scale) (hU : 0 < U) (hW : 0 ≤ W)
    (hM₁ : 4 * (N : ℚ) * U < M) (hM₂ : 2 * (N : ℚ) * U * W ≤ ε * M)
    (hBoundL : ∀ i j, |G.biasL i| + (N : ℚ) * |G.weightL i j| ≤ U)
    (hBoundR : ∀ j i, |G.biasR j| + (N : ℚ) * |G.weightR j i| ≤ U)
    (hSumL : ∀ i, ∑ j : Fin N, |G.weightL i j| ≤ W)
    (hSumR : ∀ j, ∑ i : Fin N, |G.weightR j i| ≤ W)
    {x : Fin ((G.toRatBimatrixGame hN M scale).rowsMinusOne + 1) → ℚ}
    {y : Fin ((G.toRatBimatrixGame hN M scale).colsMinusOne + 1) → ℚ}
    (hNash : (G.toRatBimatrixGame hN M scale).IsNash x y) :
    let x' : Fin (2 * N) → ℚ := fun r ↦
      x (r.cast (by rw [BipartitePolymatrixGame.toRatBimatrixGame_rowsMinusOne]; omega))
    let y' : Fin (2 * N) → ℚ := fun c ↦
      y (c.cast (by rw [BipartitePolymatrixGame.toRatBimatrixGame_colsMinusOne]; omega))
    (∀ i, 0 < blockMass x' i) ∧ (∀ j, 0 < blockMass y' j) ∧
      IsEpsWSNE G ε (condProb x') (condProb y') := by
  have hdimR : (G.toRatBimatrixGame hN M scale).rowsMinusOne + 1 = 2 * N := by
    rw [BipartitePolymatrixGame.toRatBimatrixGame_rowsMinusOne]; omega
  have hdimC : (G.toRatBimatrixGame hN M scale).colsMinusOne + 1 = 2 * N := by
    rw [BipartitePolymatrixGame.toRatBimatrixGame_colsMinusOne]; omega
  let eR : Fin (2 * N) ≃ Fin ((G.toRatBimatrixGame hN M scale).rowsMinusOne + 1) :=
    finCongr hdimR.symm
  let eC : Fin (2 * N) ≃ Fin ((G.toRatBimatrixGame hN M scale).colsMinusOne + 1) :=
    finCongr hdimC.symm
  let x' : Fin (2 * N) → ℚ := fun r ↦ x (eR r)
  let y' : Fin (2 * N) → ℚ := fun c ↦ y (eC c)
  have hcast_eR (r : Fin (2 * N)) : (eR r).cast hdimR = r := by ext; rfl
  have hcast_eC (c : Fin (2 * N)) : (eC c).cast hdimC = c := by ext; rfl
  have hNash_scaled : IsBimatrixNash (scale • G.toBimatrixPayoff1 M)
      (scale • G.toBimatrixPayoff2 M) x' y' := by
    rw [RatBimatrixGame.isNash_iff, isBimatrixNash_iff] at hNash
    rw [isBimatrixNash_iff]
    have hAy (r : Fin (2 * N)) :
        ((scale • G.toBimatrixPayoff1 M) *ᵥ y') r =
          ((G.toRatBimatrixGame hN M scale).payoff1 *ᵥ y) (eR r) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      rw [← eC.sum_comp (fun c ↦ (G.toRatBimatrixGame hN M scale).payoff1 (eR r) c * y c)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change scale * G.toBimatrixPayoff1 M r c * y (eC c) =
        scale * G.toBimatrixPayoff1 M ((eR r).cast hdimR) ((eC c).cast hdimC) * y (eC c)
      rw [hcast_eR r, hcast_eC c]
    have hBx (c : Fin (2 * N)) :
        ((scale • G.toBimatrixPayoff2 M)ᵀ *ᵥ x') c =
          ((G.toRatBimatrixGame hN M scale).payoff2ᵀ *ᵥ x) (eC c) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← eR.sum_comp (fun r ↦ (G.toRatBimatrixGame hN M scale).payoff2 r (eC c) * x r)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change scale * G.toBimatrixPayoff2 M r c * x (eR r) =
        scale * G.toBimatrixPayoff2 M ((eR r).cast hdimR) ((eC c).cast hdimC) * x (eR r)
      rw [hcast_eR r, hcast_eC c]
    have hxAy : x' ⬝ᵥ ((scale • G.toBimatrixPayoff1 M) *ᵥ y') =
        x ⬝ᵥ ((G.toRatBimatrixGame hN M scale).payoff1 *ᵥ y) := by
      simp only [dotProduct, hAy]
      exact eR.sum_comp (fun r ↦ x r * ((G.toRatBimatrixGame hN M scale).payoff1 *ᵥ y) r)
    have hyBx : y' ⬝ᵥ ((scale • G.toBimatrixPayoff2 M)ᵀ *ᵥ x') =
        y ⬝ᵥ ((G.toRatBimatrixGame hN M scale).payoff2ᵀ *ᵥ x) := by
      simp only [dotProduct, hBx]
      exact eC.sum_comp (fun c ↦ y c * ((G.toRatBimatrixGame hN M scale).payoff2ᵀ *ᵥ x) c)
    refine ⟨fun r ↦ hNash.1 (eR r), ?_, fun c ↦ hNash.2.2.1 (eC c), ?_,
      fun r ↦ by rw [hAy, hxAy]; exact hNash.2.2.2.2.1 (eR r),
      fun c ↦ by rw [hBx, hyBx]; exact hNash.2.2.2.2.2 (eC c)⟩
    · exact (eR.sum_comp x).trans hNash.2.1
    · exact (eC.sum_comp y).trans hNash.2.2.2.1
  have hNash_unscaled := (isBimatrixNash_smul_iff hscale hscale).mp hNash_scaled
  exact isEpsWSNE_of_isBimatrixNash hN G M U W ε hU hW hM₁ hM₂ hBoundL hBoundR hSumL hSumR
    hNash_unscaled

/-! ### Generalized-Circuit Gadget Lemmas at $\varepsilon$-WSNE -/

/-- **Clamped affine gadget**: if `ε < 1 / 2`, Right player `w` has advantage `p v - expr`, and
Left player `v` has advantage `1 / 2 - q w`, then `|p v - max 0 (min 1 expr)| ≤ ε`. -/
theorem IsEpsWSNE.clampedAffine {N : ℕ} {G : BipartitePolymatrixGame N} {ε : ℚ}
    {p q : Fin N → ℚ} (h : IsEpsWSNE G ε p q) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    {v w : Fin N} {expr : ℚ}
    (hw : G.advR p w = p v - expr) (hv : G.advL q v = 1 / 2 - q w) :
    |p v - max 0 (min 1 expr)| ≤ ε := by
  have hpv := h.1 v
  by_cases hgt : expr + ε < p v
  · have hqw : q w = 1 := h.2.2.2.2.1 w (by linarith)
    have hpv0 : p v = 0 := h.2.2.2.1 v (by linarith)
    have hexpr : expr < 0 := by linarith
    have hclamp : max (0 : ℚ) (min 1 expr) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left hexpr.le]
    rw [hpv0, hclamp, sub_self, abs_zero]; exact hε0
  · by_cases hlt : p v < expr - ε
    · have hqw : q w = 0 := h.2.2.2.2.2 w (by linarith)
      have hpv1 : p v = 1 := h.2.2.1 v (by linarith)
      have hexpr : 1 < expr := by linarith
      have hclamp : max (0 : ℚ) (min 1 expr) = 1 := by
        rw [min_eq_left hexpr.le, max_eq_right (by norm_num)]
      rw [hpv1, hclamp, sub_self, abs_zero]; exact hε0
    · rw [abs_le]
      have h1 : p v ≤ expr + ε := not_lt.mp hgt
      have h2 : expr - ε ≤ p v := not_lt.mp hlt
      constructor
      · have : max (0 : ℚ) (min 1 expr) ≤ p v + ε := by
          apply max_le (by linarith)
          exact le_trans (min_le_right 1 expr) (by linarith)
        linarith
      · have : p v - ε ≤ max (0 : ℚ) (min 1 expr) := by
          apply le_trans _ (le_max_right 0 (min 1 expr))
          exact le_min (by linarith) (by linarith)
        linarith

/-- **Threshold gate (strictly above)**: if `p u > thresh + ε`, then the threshold output bit `p b`
equals `1`. -/
theorem IsEpsWSNE.threshold_gt {N : ℕ} {G : BipartitePolymatrixGame N} {ε : ℚ}
    {p q : Fin N → ℚ} (h : IsEpsWSNE G ε p q) (hε : ε < 1 / 2)
    {u b t : Fin N} {thresh : ℚ}
    (ht : G.advR p t = p u - thresh) (hb : G.advL q b = q t - 1 / 2)
    (hgt : thresh + ε < p u) : p b = 1 := by
  have hqt : q t = 1 := h.2.2.2.2.1 t (by linarith)
  exact h.2.2.1 b (by linarith)

/-- **Threshold gate (strictly below)**: if `p u < thresh - ε`, then the threshold output bit `p b`
equals `0`. -/
theorem IsEpsWSNE.threshold_lt {N : ℕ} {G : BipartitePolymatrixGame N} {ε : ℚ}
    {p q : Fin N → ℚ} (h : IsEpsWSNE G ε p q) (hε : ε < 1 / 2)
    {u b t : Fin N} {thresh : ℚ}
    (ht : G.advR p t = p u - thresh) (hb : G.advL q b = q t - 1 / 2)
    (hlt : p u < thresh - ε) : p b = 0 := by
  have hqt : q t = 0 := h.2.2.2.2.2 t (by linarith)
  exact h.2.2.2.1 b (by linarith)

/-- Encodes a Boolean as `0` or `1` in `ℚ`. -/
def boolToRat (b : Bool) : ℚ := if b then 1 else 0

/-- Definitional formula for `boolToRat`. -/
theorem boolToRat_def (b : Bool) : boolToRat b = if b then 1 else 0 := by rfl

/-- **Exact Boolean copy gate** from Left to Right (`q r = boolToRat b` when
`p l = boolToRat b`). -/
theorem IsEpsWSNE.boolCopyR {N : ℕ} {G : BipartitePolymatrixGame N} {ε : ℚ}
    {p q : Fin N → ℚ} (h : IsEpsWSNE G ε p q) (hε : ε < 1 / 2)
    {r : Fin N} {a : Bool} {val : ℚ} (hval : val = boolToRat a)
    (hr : G.advR p r = val - 1 / 2) : q r = boolToRat a := by
  cases a
  · simp only [boolToRat, Bool.false_eq_true, ↓reduceIte] at hval ⊢
    exact h.2.2.2.2.2 r (by linarith)
  · simp only [boolToRat, ↓reduceIte] at hval ⊢
    exact h.2.2.2.2.1 r (by linarith)

/-- **Exact Boolean copy gate** from Right to Left (`p l = boolToRat b` when
`q r = boolToRat b`). -/
theorem IsEpsWSNE.boolCopyL {N : ℕ} {G : BipartitePolymatrixGame N} {ε : ℚ}
    {p q : Fin N → ℚ} (h : IsEpsWSNE G ε p q) (hε : ε < 1 / 2)
    {l r : Fin N} {a : Bool} (hq : q r = boolToRat a)
    (hl : G.advL q l = q r - 1 / 2) : p l = boolToRat a := by
  cases a
  · simp only [boolToRat, Bool.false_eq_true, ↓reduceIte] at hq ⊢
    exact h.2.2.2.1 l (by linarith)
  · simp only [boolToRat, ↓reduceIte] at hq ⊢
    exact h.2.2.1 l (by linarith)

/-- **Exact Boolean NOT gate** on Right player `r` (`advR p r = 1 / 2 - val`). -/
theorem IsEpsWSNE.boolNotR {N : ℕ} {G : BipartitePolymatrixGame N} {ε : ℚ}
    {p q : Fin N → ℚ} (h : IsEpsWSNE G ε p q) (hε : ε < 1 / 2)
    {r : Fin N} {a : Bool} {val : ℚ} (hval : val = boolToRat a)
    (hr : G.advR p r = 1 / 2 - val) : q r = boolToRat (!a) := by
  cases a
  · simp only [boolToRat, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hval ⊢
    exact h.2.2.2.2.1 r (by linarith)
  · simp only [boolToRat, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hval ⊢
    exact h.2.2.2.2.2 r (by linarith)

/-- **Exact Boolean AND gate** on Right player `r` (`advR p r = val₁ + val₂ - 3 / 2`). -/
theorem IsEpsWSNE.boolAndR {N : ℕ} {G : BipartitePolymatrixGame N} {ε : ℚ}
    {p q : Fin N → ℚ} (h : IsEpsWSNE G ε p q) (hε : ε < 1 / 2)
    {r : Fin N} {a b : Bool} {val₁ val₂ : ℚ}
    (hval₁ : val₁ = boolToRat a) (hval₂ : val₂ = boolToRat b)
    (hr : G.advR p r = val₁ + val₂ - 3 / 2) : q r = boolToRat (a && b) := by
  cases a <;> cases b <;>
    simp only [boolToRat, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false,
      Bool.true_and] at hval₁ hval₂ ⊢
  · exact h.2.2.2.2.2 r (by linarith)
  · exact h.2.2.2.2.2 r (by linarith)
  · exact h.2.2.2.2.2 r (by linarith)
  · exact h.2.2.2.2.1 r (by linarith)

/-- **Exact Boolean OR gate** on Right player `r` (`advR p r = val₁ + val₂ - 1 / 2`). -/
theorem IsEpsWSNE.boolOrR {N : ℕ} {G : BipartitePolymatrixGame N} {ε : ℚ}
    {p q : Fin N → ℚ} (h : IsEpsWSNE G ε p q) (hε : ε < 1 / 2)
    {r : Fin N} {a b : Bool} {val₁ val₂ : ℚ}
    (hval₁ : val₁ = boolToRat a) (hval₂ : val₂ = boolToRat b)
    (hr : G.advR p r = val₁ + val₂ - 1 / 2) : q r = boolToRat (a || b) := by
  cases a <;> cases b <;>
    simp only [boolToRat, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false,
      Bool.true_or] at hval₁ hval₂ ⊢
  · exact h.2.2.2.2.2 r (by linarith)
  · exact h.2.2.2.2.1 r (by linarith)
  · exact h.2.2.2.2.1 r (by linarith)
  · exact h.2.2.2.2.1 r (by linarith)

end PaperLib.Optimization.GameTheory.BimatrixPPAD

end
