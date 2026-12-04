module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.ColoredComposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Colored Stochastic Fused Vertex Model

This module develops local arrow configurations, finite rectangular ensembles, height functions,
and fused vertex weights ($U$, $W$, and $\widehat{W}$) for the colored (higher-rank) stochastic
fused vertex model, in which each horizontal and vertical lattice edge may carry an arbitrary
nonnegative multiplicity of arrows of each color `k : Fin n`.

## Main Definitions

- `ProbabilityTheory.FusedArrowConfig`: local arrow configuration `(A, B; C, D)` of `n`-color
  multiplicity vectors at a vertex, together with arrow conservation `ConservesArrows` and total
  edge counts `totalA`, `totalB`, `totalC`, `totalD`.
- `ProbabilityTheory.RectFusedEnsemble`: arrow-conserving colored fused path ensemble on a finite
  rectangle `Fin M × Fin N`, with entrance/exit data (`HasRectEntranceData`, `HasWestEntranceData`,
  `topExit`, `rightExit`) and height functions (`horizEdgeArrows`, `totalWestGe`, `heightRightGe`,
  `heightLeftGe`, `boundaryHeightProfile`).
- `ProbabilityTheory.fusedIntermediateSet`: the finite set of nonnegative intermediate color
  vectors `P` bounded coordinatewise by `min (B i) (C i)` with total coordinate sum `p`.
- `ProbabilityTheory.fusedUWeight`, `ProbabilityTheory.fusedWWeight`, and
  `ProbabilityTheory.fusedWHatWeight`: the spectral-parameter fused vertex weights
  $U_{z; r, s}$, $W_{x; r, s}$, and $\widehat{W}_{x; r, s; R}$ over an arbitrary field `𝕜`.

## Main Results

- `ProbabilityTheory.FusedArrowConfig.ConservesArrows.total_eq` and
  `ProbabilityTheory.FusedArrowConfig.ConservesArrows.suffix_eq`: total and color-suffix arrow
  conservation at a vertex.
- `ProbabilityTheory.RectFusedEnsemble.column_arrow_conservation_general` and
  `ProbabilityTheory.RectFusedEnsemble.column_arrow_conservation`: columnwise conservation of
  fused colored height functions across a rectangle.
- `ProbabilityTheory.fusedUWeight_eq_zero_of_ne`, `ProbabilityTheory.fusedWWeight_eq_zero_of_ne`,
  and `ProbabilityTheory.fusedWHatWeight_eq_zero_of_ne`: vanishing outside arrow conservation.
- `ProbabilityTheory.fusedWWeight_eq_explicit`: expanded explicit formula for `fusedWWeight`.
- `ProbabilityTheory.fusedUWeight_zero_vert`, `ProbabilityTheory.fusedWWeight_zero_vert`,
  `ProbabilityTheory.fusedWHatWeight_zero_vert`, and
  `ProbabilityTheory.fusedWHatWeight_saturated`: closed-form vertical-empty evaluations and
  horizontal-saturation normalization $\widehat{W}_{x; r, s; R}(0, R e_k; 0, R e_k) = 1$.
- `ProbabilityTheory.example_fusedWeights_nontrivial`: concrete rational evaluations on `n = 2`
  confirming explicit nonzero values for `fusedUWeight`, `fusedWWeight`, and `fusedWHatWeight`.

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Colored Fused Arrow Configurations -/

/-- Local arrow configuration at a vertex of the `n`-color fused vertex model:
`A k`, `B k`, `C k`, and `D k` are the numbers of arrows of color `k : Fin n` entering vertically
(bottom), entering horizontally (left), exiting vertically (top), and exiting horizontally
(right), respectively. -/
@[ext]
structure FusedArrowConfig (n : ℕ) where
  /-- Vertically entering arrow multiplicities (bottom edge). -/
  A : Fin n → ℕ
  /-- Horizontally entering arrow multiplicities (left edge). -/
  B : Fin n → ℕ
  /-- Vertically exiting arrow multiplicities (top edge). -/
  C : Fin n → ℕ
  /-- Horizontally exiting arrow multiplicities (right edge). -/
  D : Fin n → ℕ

instance FusedArrowConfig.instDecidableEq {n : ℕ} : DecidableEq (FusedArrowConfig n) :=
  fun x y ↦
    decidable_of_iff (x.A = y.A ∧ x.B = y.B ∧ x.C = y.C ∧ x.D = y.D)
      ⟨fun ⟨hA, hB, hC, hD⟩ ↦ FusedArrowConfig.ext hA hB hC hD,
        fun h ↦ by cases h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A fused vertex configuration conserves arrows if for every color `k : Fin n`, the incoming
multiplicity `A k + B k` equals the outgoing multiplicity `C k + D k`. -/
def FusedArrowConfig.ConservesArrows {n : ℕ} (cfg : FusedArrowConfig n) : Prop :=
  ∀ k : Fin n, cfg.A k + cfg.B k = cfg.C k + cfg.D k

/-- Unfolding lemma for `FusedArrowConfig.ConservesArrows`. -/
theorem FusedArrowConfig.conservesArrows_def {n : ℕ} (cfg : FusedArrowConfig n) :
    cfg.ConservesArrows = (∀ k : Fin n, cfg.A k + cfg.B k = cfg.C k + cfg.D k) := by
  rfl

/-- Characterization of `FusedArrowConfig.ConservesArrows`. -/
theorem FusedArrowConfig.conservesArrows_iff {n : ℕ} (cfg : FusedArrowConfig n) :
    cfg.ConservesArrows ↔ ∀ k : Fin n, cfg.A k + cfg.B k = cfg.C k + cfg.D k :=
  Iff.rfl

/-- Coordinatewise arrow conservation is equivalent to the vector identity `A + B = C + D`. -/
theorem FusedArrowConfig.conservesArrows_iff_add_eq {n : ℕ} (cfg : FusedArrowConfig n) :
    cfg.ConservesArrows ↔ cfg.A + cfg.B = cfg.C + cfg.D := by
  rw [conservesArrows_iff, funext_iff]
  rfl

instance FusedArrowConfig.instDecidableConservesArrows {n : ℕ} (cfg : FusedArrowConfig n) :
    Decidable cfg.ConservesArrows :=
  decidable_of_iff _ cfg.conservesArrows_iff.symm

/-- Total number of vertically entering arrows across all colors. -/
def FusedArrowConfig.totalA {n : ℕ} (cfg : FusedArrowConfig n) : ℕ :=
  Combinatorics.coordSum cfg.A

/-- Total number of horizontally entering arrows across all colors. -/
def FusedArrowConfig.totalB {n : ℕ} (cfg : FusedArrowConfig n) : ℕ :=
  Combinatorics.coordSum cfg.B

/-- Total number of vertically exiting arrows across all colors. -/
def FusedArrowConfig.totalC {n : ℕ} (cfg : FusedArrowConfig n) : ℕ :=
  Combinatorics.coordSum cfg.C

/-- Total number of horizontally exiting arrows across all colors. -/
def FusedArrowConfig.totalD {n : ℕ} (cfg : FusedArrowConfig n) : ℕ :=
  Combinatorics.coordSum cfg.D

/-- Unfolding lemma for `FusedArrowConfig.totalA`. -/
theorem FusedArrowConfig.totalA_def {n : ℕ} (cfg : FusedArrowConfig n) :
    cfg.totalA = Combinatorics.coordSum cfg.A := by
  rfl

/-- Unfolding lemma for `FusedArrowConfig.totalB`. -/
theorem FusedArrowConfig.totalB_def {n : ℕ} (cfg : FusedArrowConfig n) :
    cfg.totalB = Combinatorics.coordSum cfg.B := by
  rfl

/-- Unfolding lemma for `FusedArrowConfig.totalC`. -/
theorem FusedArrowConfig.totalC_def {n : ℕ} (cfg : FusedArrowConfig n) :
    cfg.totalC = Combinatorics.coordSum cfg.C := by
  rfl

/-- Unfolding lemma for `FusedArrowConfig.totalD`. -/
theorem FusedArrowConfig.totalD_def {n : ℕ} (cfg : FusedArrowConfig n) :
    cfg.totalD = Combinatorics.coordSum cfg.D := by
  rfl

/-- Local arrow conservation implies conservation of total arrow counts `totalA + totalB =
totalC + totalD`. -/
theorem FusedArrowConfig.ConservesArrows.total_eq {n : ℕ} {cfg : FusedArrowConfig n}
    (h : cfg.ConservesArrows) :
    cfg.totalA + cfg.totalB = cfg.totalC + cfg.totalD := by
  rw [totalA_def, totalB_def, totalC_def, totalD_def,
    ← Combinatorics.coordSum_add, ← Combinatorics.coordSum_add,
    (conservesArrows_iff_add_eq cfg).mp h]

/-- Local arrow conservation implies conservation of suffix color counts for every color
threshold `c : ℕ`. -/
theorem FusedArrowConfig.ConservesArrows.suffix_eq {n : ℕ} {cfg : FusedArrowConfig n}
    (h : cfg.ConservesArrows) (c : ℕ) :
    Combinatorics.coordSuffixSum cfg.A c + Combinatorics.coordSuffixSum cfg.B c =
      Combinatorics.coordSuffixSum cfg.C c + Combinatorics.coordSuffixSum cfg.D c := by
  rw [Combinatorics.coordSuffixSum_def, Combinatorics.coordSuffixSum_def,
    Combinatorics.coordSuffixSum_def, Combinatorics.coordSuffixSum_def,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ h k

/-! ### 2. Rectangular Colored Fused Ensembles and Height Functions -/

/-- A colored fused path ensemble on a finite rectangle `Fin M × Fin N`, assigning an
arrow-conserving `n`-color fused configuration to each site `(i, j)` with matching horizontal
and vertical shared edges. -/
@[ext]
structure RectFusedEnsemble (n M N : ℕ) where
  /-- Local fused arrow configuration at each site `(i, j) ∈ Fin M × Fin N`. -/
  cfg : Fin M → Fin N → FusedArrowConfig n
  /-- Every site satisfies local arrow conservation. -/
  conserves : ∀ (i : Fin M) (j : Fin N), (cfg i j).ConservesArrows
  /-- Horizontal edge compatibility between columns `i` and `i + 1`. -/
  horiz_consistent : ∀ (i : ℕ) (hi : i + 1 < M) (j : Fin N),
    (cfg ⟨i, by omega⟩ j).D = (cfg ⟨i + 1, hi⟩ j).B
  /-- Vertical edge compatibility between rows `j` and `j + 1`. -/
  vert_consistent : ∀ (i : Fin M) (j : ℕ) (hj : j + 1 < N),
    (cfg i ⟨j, by omega⟩).C = (cfg i ⟨j + 1, hj⟩).A

instance RectFusedEnsemble.instDecidableEq {n M N : ℕ} :
    DecidableEq (RectFusedEnsemble n M N) := fun E₁ E₂ ↦
  decidable_of_iff (E₁.cfg = E₂.cfg)
    ⟨fun h ↦ RectFusedEnsemble.ext h, fun h ↦ congrArg RectFusedEnsemble.cfg h⟩

/-- A rectangular fused ensemble has entrance data `(σ, τ)` if arrow vectors `σ j` enter from
the west along row `j` and arrow vectors `τ i` enter from the south along column `i`. -/
def RectFusedEnsemble.HasRectEntranceData {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (σ : Fin N → Fin n → ℕ) (τ : Fin M → Fin n → ℕ) : Prop :=
  (∀ (hM : 0 < M) (j : Fin N), (E.cfg ⟨0, hM⟩ j).B = σ j) ∧
    (∀ (hN : 0 < N) (i : Fin M), (E.cfg i ⟨0, hN⟩).A = τ i)

/-- Unfolding lemma for `RectFusedEnsemble.HasRectEntranceData`. -/
theorem RectFusedEnsemble.hasRectEntranceData_def {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (σ : Fin N → Fin n → ℕ) (τ : Fin M → Fin n → ℕ) :
    E.HasRectEntranceData σ τ =
      ((∀ (hM : 0 < M) (j : Fin N), (E.cfg ⟨0, hM⟩ j).B = σ j) ∧
        (∀ (hN : 0 < N) (i : Fin M), (E.cfg i ⟨0, hN⟩).A = τ i)) := by
  rfl

/-- Characterization of `RectFusedEnsemble.HasRectEntranceData`. -/
theorem RectFusedEnsemble.hasRectEntranceData_iff {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (σ : Fin N → Fin n → ℕ) (τ : Fin M → Fin n → ℕ) :
    E.HasRectEntranceData σ τ ↔
      (∀ (hM : 0 < M) (j : Fin N), (E.cfg ⟨0, hM⟩ j).B = σ j) ∧
        (∀ (hN : 0 < N) (i : Fin M), (E.cfg i ⟨0, hN⟩).A = τ i) :=
  Iff.rfl

/-- A rectangular fused ensemble has west entrance data `σ` if arrow vectors `σ j` enter from
the west and no arrows enter from the south. -/
def RectFusedEnsemble.HasWestEntranceData {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (σ : Fin N → Fin n → ℕ) : Prop :=
  E.HasRectEntranceData σ (fun _ ↦ 0)

/-- Unfolding lemma for `RectFusedEnsemble.HasWestEntranceData`. -/
theorem RectFusedEnsemble.hasWestEntranceData_def {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (σ : Fin N → Fin n → ℕ) :
    E.HasWestEntranceData σ = E.HasRectEntranceData σ (fun _ ↦ 0) := by
  rfl

/-- Characterization of `RectFusedEnsemble.HasWestEntranceData`. -/
@[simp]
theorem RectFusedEnsemble.hasWestEntranceData_iff {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (σ : Fin N → Fin n → ℕ) :
    E.HasWestEntranceData σ ↔ E.HasRectEntranceData σ (fun _ ↦ 0) :=
  Iff.rfl

/-- Arrow vector exiting the top boundary at column `i` (totalized to `0` when `N = 0`). -/
def RectFusedEnsemble.topExit {n M N : ℕ} (E : RectFusedEnsemble n M N) (i : Fin M) :
    Fin n → ℕ :=
  if hN : 0 < N then (E.cfg i ⟨N - 1, by omega⟩).C else 0

/-- Unfolding lemma for `RectFusedEnsemble.topExit`. -/
theorem RectFusedEnsemble.topExit_def {n M N : ℕ} (E : RectFusedEnsemble n M N) (i : Fin M) :
    E.topExit i = if hN : 0 < N then (E.cfg i ⟨N - 1, by omega⟩).C else 0 := by
  rfl

/-- Top exit arrow vector when `0 < N`. -/
@[simp]
theorem RectFusedEnsemble.topExit_of_pos {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (hN : 0 < N) (i : Fin M) :
    E.topExit i = (E.cfg i ⟨N - 1, by omega⟩).C := by
  simp [topExit_def, hN]

/-- Arrow vector exiting the right boundary at row `j` (totalized to `0` when `M = 0`). -/
def RectFusedEnsemble.rightExit {n M N : ℕ} (E : RectFusedEnsemble n M N) (j : Fin N) :
    Fin n → ℕ :=
  if hM : 0 < M then (E.cfg ⟨M - 1, by omega⟩ j).D else 0

/-- Unfolding lemma for `RectFusedEnsemble.rightExit`. -/
theorem RectFusedEnsemble.rightExit_def {n M N : ℕ} (E : RectFusedEnsemble n M N) (j : Fin N) :
    E.rightExit j = if hM : 0 < M then (E.cfg ⟨M - 1, by omega⟩ j).D else 0 := by
  rfl

/-- Right exit arrow vector when `0 < M`. -/
@[simp]
theorem RectFusedEnsemble.rightExit_of_pos {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (hM : 0 < M) (j : Fin N) :
    E.rightExit j = (E.cfg ⟨M - 1, by omega⟩ j).D := by
  simp [rightExit_def, hM]

/-- Horizontal arrow multiplicity vector crossing the vertical cut at `x = i + 1/2` (between
columns `i - 1` and `i`, or the west entrance edge when `i = 0`) along row `r` (totalized to
`0` when `M = 0` or `M < i`). -/
def RectFusedEnsemble.horizEdgeArrows {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (i : ℕ) (r : Fin N) : Fin n → ℕ :=
  if i = 0 then
    if hM : 0 < M then (E.cfg ⟨0, hM⟩ r).B else 0
  else if hi : 0 < i ∧ i ≤ M then
    (E.cfg ⟨i - 1, by omega⟩ r).D
  else 0

/-- Unfolding lemma for `RectFusedEnsemble.horizEdgeArrows`. -/
theorem RectFusedEnsemble.horizEdgeArrows_def {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (i : ℕ) (r : Fin N) :
    E.horizEdgeArrows i r =
      if i = 0 then
        if hM : 0 < M then (E.cfg ⟨0, hM⟩ r).B else 0
      else if hi : 0 < i ∧ i ≤ M then
        (E.cfg ⟨i - 1, by omega⟩ r).D
      else 0 := by
  rfl

/-- At `i = 0`, `horizEdgeArrows` gives the west incoming vector when `0 < M`. -/
@[simp]
theorem RectFusedEnsemble.horizEdgeArrows_zero {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (hM : 0 < M) (r : Fin N) :
    E.horizEdgeArrows 0 r = (E.cfg ⟨0, hM⟩ r).B := by
  simp [horizEdgeArrows_def, hM]

/-- At `i + 1` with `i < M`, `horizEdgeArrows` gives the outgoing right vector of column `i`. -/
@[simp]
theorem RectFusedEnsemble.horizEdgeArrows_succ {n M N : ℕ} (E : RectFusedEnsemble n M N)
    {i : ℕ} (hi : i < M) (r : Fin N) :
    E.horizEdgeArrows (i + 1) r = (E.cfg ⟨i, hi⟩ r).D := by
  have hcond : 0 < i + 1 ∧ i + 1 ≤ M := ⟨Nat.succ_pos i, hi⟩
  simp [horizEdgeArrows_def, hcond]

/-- At `i < M`, `horizEdgeArrows` equals the incoming left vector of column `i`. -/
theorem RectFusedEnsemble.horizEdgeArrows_eq_B {n M N : ℕ} (E : RectFusedEnsemble n M N)
    {i : ℕ} (hi : i < M) (r : Fin N) :
    E.horizEdgeArrows i r = (E.cfg ⟨i, hi⟩ r).B := by
  cases i with
  | zero => exact E.horizEdgeArrows_zero (by omega) r
  | succ k =>
    rw [E.horizEdgeArrows_succ (by omega) r]
    exact E.horiz_consistent k hi r

/-- At `i = M`, `horizEdgeArrows` equals `rightExit`. -/
@[simp]
theorem RectFusedEnsemble.horizEdgeArrows_right {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (r : Fin N) :
    E.horizEdgeArrows M r = E.rightExit r := by
  by_cases hM : 0 < M
  · have hM0 : M ≠ 0 := by omega
    simp [horizEdgeArrows_def, hM, hM0]
  · have hM0 : M = 0 := by omega
    subst hM0
    simp [horizEdgeArrows_def, rightExit_def]

/-- Total number of west-entering arrows of color at least `c : ℕ`. -/
def RectFusedEnsemble.totalWestGe {n M N : ℕ} (E : RectFusedEnsemble n M N) (c : ℕ) : ℕ :=
  if hM : 0 < M then
    ∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg ⟨0, hM⟩ r).B c
  else 0

/-- Unfolding lemma for `RectFusedEnsemble.totalWestGe`. -/
theorem RectFusedEnsemble.totalWestGe_def {n M N : ℕ} (E : RectFusedEnsemble n M N) (c : ℕ) :
    E.totalWestGe c =
      if hM : 0 < M then
        ∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg ⟨0, hM⟩ r).B c
      else 0 := by
  rfl

/-- Simplification of `totalWestGe` when `0 < M`. -/
@[simp]
theorem RectFusedEnsemble.totalWestGe_of_pos {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (hM : 0 < M) (c : ℕ) :
    E.totalWestGe c = ∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg ⟨0, hM⟩ r).B c := by
  simp [totalWestGe_def, hM]

/-- Number of horizontal arrows of color at least `c : ℕ` crossing `x = i + 1/2` strictly below
height `j`. -/
def RectFusedEnsemble.heightRightGe {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c i j : ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.1 < j),
    Combinatorics.coordSuffixSum (E.horizEdgeArrows i r) c

/-- Unfolding lemma for `RectFusedEnsemble.heightRightGe`. -/
theorem RectFusedEnsemble.heightRightGe_def {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c i j : ℕ) :
    E.heightRightGe c i j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.1 < j),
        Combinatorics.coordSuffixSum (E.horizEdgeArrows i r) c := by
  rfl

/-- Complementary height function counting west-entering arrows of color at least `c` minus
those crossing `x = i + 1/2` strictly below height `j`. -/
def RectFusedEnsemble.heightLeftGe {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c i j : ℕ) : ℤ :=
  (E.totalWestGe c : ℤ) - (E.heightRightGe c i j : ℤ)

/-- Unfolding lemma for `RectFusedEnsemble.heightLeftGe`. -/
theorem RectFusedEnsemble.heightLeftGe_def {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c i j : ℕ) :
    E.heightLeftGe c i j = (E.totalWestGe c : ℤ) - (E.heightRightGe c i j : ℤ) := by
  rfl

/-- Height profile traced along the east boundary `(M, 0) → (M, N)` and then the north boundary
`(M, N) → (0, N)` of the rectangle. -/
def RectFusedEnsemble.boundaryHeightProfile {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c k : ℕ) : ℤ :=
  if k ≤ N then E.heightLeftGe c M k else E.heightLeftGe c (M + N - k) N

/-- Unfolding lemma for `RectFusedEnsemble.boundaryHeightProfile`. -/
theorem RectFusedEnsemble.boundaryHeightProfile_def {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c k : ℕ) :
    E.boundaryHeightProfile c k =
      if k ≤ N then E.heightLeftGe c M k else E.heightLeftGe c (M + N - k) N := by
  rfl

/-- Evaluation of `boundaryHeightProfile` on the east boundary `k ≤ N`. -/
@[simp]
theorem RectFusedEnsemble.boundaryHeightProfile_of_le {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c : ℕ) {k : ℕ} (hk : k ≤ N) :
    E.boundaryHeightProfile c k = E.heightLeftGe c M k := by
  simp [boundaryHeightProfile_def, hk]

/-- Evaluation of `boundaryHeightProfile` on the north boundary `N < k`. -/
theorem RectFusedEnsemble.boundaryHeightProfile_of_gt {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c : ℕ) {k : ℕ} (hk : N < k) :
    E.boundaryHeightProfile c k = E.heightLeftGe c (M + N - k) N := by
  simp [boundaryHeightProfile_def, not_le.mpr hk]

/-- At height `j = 0`, no arrows cross below `0`, so `heightRightGe c i 0 = 0`. -/
@[simp]
theorem RectFusedEnsemble.heightRightGe_zero_right {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c i : ℕ) :
    E.heightRightGe c i 0 = 0 := by
  simp [heightRightGe_def]

/-- At height `j = 0`, `heightLeftGe c i 0` equals `totalWestGe c`. -/
@[simp]
theorem RectFusedEnsemble.heightLeftGe_zero_right {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c i : ℕ) :
    E.heightLeftGe c i 0 = (E.totalWestGe c : ℤ) := by
  simp [heightLeftGe_def]

/-- Along the west boundary `i = 0`, `heightRightGe c 0 N` equals `totalWestGe c` when `0 < M`. -/
@[simp]
theorem RectFusedEnsemble.heightRightGe_zero_left {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (hM : 0 < M) (c : ℕ) :
    E.heightRightGe c 0 N = E.totalWestGe c := by
  rw [heightRightGe_def, totalWestGe_of_pos E hM]
  have hfilt : Finset.univ.filter (fun r : Fin N ↦ r.1 < N) = Finset.univ := by
    ext r; simp
  rw [hfilt]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [E.horizEdgeArrows_zero hM r]

/-- At the northwest corner `(0, N)`, `heightLeftGe` vanishes whenever `0 < M`. -/
@[simp]
theorem RectFusedEnsemble.heightLeftGe_zero_top {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (hM : 0 < M) (c : ℕ) :
    E.heightLeftGe c 0 N = 0 := by
  simp [heightLeftGe_def, E.heightRightGe_zero_left hM c]

/-- At the southeast endpoint `k = 0`, the boundary height profile equals `totalWestGe c`. -/
theorem RectFusedEnsemble.boundaryHeightProfile_zero {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (c : ℕ) :
    E.boundaryHeightProfile c 0 = (E.totalWestGe c : ℤ) := by
  simp

/-- At the northwest endpoint `k = M + N`, the boundary height profile vanishes when `0 < M`. -/
@[simp]
theorem RectFusedEnsemble.boundaryHeightProfile_end {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (hM : 0 < M) (c : ℕ) :
    E.boundaryHeightProfile c (M + N) = 0 := by
  rw [boundaryHeightProfile_def]
  have hgt : ¬ M + N ≤ N := by omega
  simp [hgt, E.heightLeftGe_zero_top hM c]

private theorem fused_column_vert_sum_eq {n M N : ℕ} (E : RectFusedEnsemble n M N)
    (hN : 0 < N) (c : ℕ) (i : Fin M) :
    (∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg i r).A c) +
        Combinatorics.coordSuffixSum (E.topExit i) c =
      (∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg i r).C c) +
        Combinatorics.coordSuffixSum (E.cfg i ⟨0, hN⟩).A c := by
  cases N with
  | zero => omega
  | succ k =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, E.topExit_of_pos hN i]
    have hmatch :
        (∑ r : Fin k, Combinatorics.coordSuffixSum (E.cfg i r.succ).A c) =
          ∑ r : Fin k, Combinatorics.coordSuffixSum (E.cfg i r.castSucc).C c :=
      Finset.sum_congr rfl fun r _ ↦ by
        have hvc := E.vert_consistent i r.1 (by omega)
        have h1 : (⟨r.1, by omega⟩ : Fin (k + 1)) = r.castSucc := rfl
        have h2 : (⟨r.1 + 1, by omega⟩ : Fin (k + 1)) = r.succ := rfl
        rw [h1, h2] at hvc
        rw [hvc]
    have hlast : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
    have hzero : (⟨0, hN⟩ : Fin (k + 1)) = 0 := rfl
    rw [hmatch, hlast, hzero]
    omega

/-- General columnwise arrow conservation for a rectangular fused ensemble: incoming arrows of
color at least `c` on the left and bottom of column `i` equal outgoing arrows of color at least
`c` on the right and top of column `i`. -/
theorem RectFusedEnsemble.column_arrow_conservation_general {n M N : ℕ}
    (E : RectFusedEnsemble n M N) (hN : 0 < N) (i : Fin M) (c : ℕ) :
    E.heightRightGe c i.1 N + Combinatorics.coordSuffixSum (E.cfg i ⟨0, hN⟩).A c =
      E.heightRightGe c (i.1 + 1) N + Combinatorics.coordSuffixSum (E.topExit i) c := by
  have hfilt : Finset.univ.filter (fun r : Fin N ↦ r.1 < N) = Finset.univ := by
    ext r; simp
  have hL : E.heightRightGe c i.1 N =
      ∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg i r).B c := by
    rw [heightRightGe_def, hfilt]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [E.horizEdgeArrows_eq_B i.2 r]
  have hR : E.heightRightGe c (i.1 + 1) N =
      ∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg i r).D c := by
    rw [heightRightGe_def, hfilt]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [E.horizEdgeArrows_succ i.2 r]
  have hcons :
      (∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg i r).A c) +
        (∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg i r).B c) =
      (∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg i r).C c) +
        (∑ r : Fin N, Combinatorics.coordSuffixSum (E.cfg i r).D c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (E.conserves i r).suffix_eq c
  have htel := fused_column_vert_sum_eq E hN c i
  rw [hL, hR]
  omega

/-- Columnwise arrow conservation under west-boundary entrance data (no arrows entering from
the south). -/
theorem RectFusedEnsemble.column_arrow_conservation {n M N : ℕ}
    (E : RectFusedEnsemble n M N) {σ : Fin N → Fin n → ℕ}
    (hN : 0 < N) (hE : E.HasWestEntranceData σ) {i : ℕ} (hi : i < M) (c : ℕ) :
    E.heightRightGe c i N =
      E.heightRightGe c (i + 1) N + Combinatorics.coordSuffixSum (E.topExit ⟨i, hi⟩) c := by
  have hgen := E.column_arrow_conservation_general hN ⟨i, hi⟩ c
  have ha0 : (E.cfg ⟨i, hi⟩ ⟨0, hN⟩).A = 0 := hE.2 hN ⟨i, hi⟩
  have hzero : Combinatorics.coordSuffixSum (0 : Fin n → ℕ) c = 0 := by
    simp [Combinatorics.coordSuffixSum_def]
  simpa [ha0, hzero] using hgen

/-! ### 3. Fused Vertex Weights $U$, $W$, and $\widehat{W}$ -/

/-- The finite set of nonnegative `n`-color intermediate multiplicity vectors `P` satisfying
`P i ≤ min (B i) (C i)` for every `i : Fin n` and total sum `Combinatorics.coordSum P = p`. -/
def fusedIntermediateSet {n : ℕ} (B C : Fin n → ℕ) (p : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.range (min (B i) (C i) + 1)).filter
    fun P ↦ Combinatorics.coordSum P = p

/-- Unfolding lemma for `fusedIntermediateSet`. -/
theorem fusedIntermediateSet_def {n : ℕ} (B C : Fin n → ℕ) (p : ℕ) :
    fusedIntermediateSet B C p =
      (Fintype.piFinset fun i : Fin n ↦ Finset.range (min (B i) (C i) + 1)).filter
        fun P ↦ Combinatorics.coordSum P = p := by
  rfl

/-- Membership characterization for `fusedIntermediateSet`. -/
@[simp]
theorem mem_fusedIntermediateSet {n : ℕ} {B C P : Fin n → ℕ} {p : ℕ} :
    P ∈ fusedIntermediateSet B C p ↔
      (∀ i : Fin n, P i ≤ min (B i) (C i)) ∧ Combinatorics.coordSum P = p := by
  simp [fusedIntermediateSet_def, Fintype.mem_piFinset, Finset.mem_range]

/-- At total sum `p = 0`, `fusedIntermediateSet B C 0` is the singleton `{0}`. -/
@[simp]
theorem fusedIntermediateSet_zero {n : ℕ} (B C : Fin n → ℕ) :
    fusedIntermediateSet B C 0 = {0} := by
  ext P
  simp only [mem_fusedIntermediateSet, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hsum⟩
    rw [Combinatorics.coordSum_def, Finset.sum_eq_zero_iff] at hsum
    funext i
    exact hsum i (Finset.mem_univ i)
  · rintro rfl
    exact ⟨fun _ ↦ Nat.zero_le _, Combinatorics.coordSum_zero⟩

/-- Stochastic fused vertex weight $U_{z; r, s}(\bm{A}, \bm{B}; \bm{C}, \bm{D})$ over an
arbitrary field `𝕜`, with quantum parameter `q`, spectral parameter `z`, spin parameter `r`,
and fusion parameter `s`. -/
def fusedUWeight {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q z r s : 𝕜) (A B C D : Fin n → ℕ) : 𝕜 :=
  if A + B = C + D then
    let a := Combinatorics.coordSum A
    let b := Combinatorics.coordSum B
    let c := Combinatorics.coordSum C
    let d := Combinatorics.coordSum D
    z ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) * s ^ (2 * d) *
      q ^ Combinatorics.crossingForm (fun i ↦ (D i : ℤ)) (fun i ↦ (C i : ℤ)) *
      (TauCeti.qPochhammer (r ^ 2) q d / TauCeti.qPochhammer (r ^ 2) q b) *
      ∑ p ∈ Finset.range (min b c + 1),
        (r ^ (-2 : ℤ) * z) ^ p *
          (TauCeti.qPochhammer (r ^ (-2 : ℤ) * s ^ 2 * z) q (c - p) *
              TauCeti.qPochhammer (r ^ 2 * z⁻¹) q p *
              TauCeti.qPochhammer z q (b - p) /
            TauCeti.qPochhammer (s ^ 2 * z) q (c + d - p)) *
          ∑ P ∈ fusedIntermediateSet B C p,
            q ^ Combinatorics.crossingForm
                (fun i ↦ (B i : ℤ) - (D i : ℤ) - (P i : ℤ)) (fun i ↦ (P i : ℤ)) *
              ∏ i : Fin n,
                (TauCeti.qPochhammer q q (C i + D i - P i) /
                    (TauCeti.qPochhammer q q (D i) * TauCeti.qPochhammer q q (C i - P i))) *
                  (TauCeti.qPochhammer q q (B i) /
                    (TauCeti.qPochhammer q q (P i) * TauCeti.qPochhammer q q (B i - P i)))
  else 0

/-- Unfolding lemma for `fusedUWeight`. -/
theorem fusedUWeight_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q z r s : 𝕜) (A B C D : Fin n → ℕ) :
    fusedUWeight q z r s A B C D =
      if A + B = C + D then
        let a := Combinatorics.coordSum A
        let b := Combinatorics.coordSum B
        let c := Combinatorics.coordSum C
        let d := Combinatorics.coordSum D
        z ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) * s ^ (2 * d) *
          q ^ Combinatorics.crossingForm (fun i ↦ (D i : ℤ)) (fun i ↦ (C i : ℤ)) *
          (TauCeti.qPochhammer (r ^ 2) q d / TauCeti.qPochhammer (r ^ 2) q b) *
          ∑ p ∈ Finset.range (min b c + 1),
            (r ^ (-2 : ℤ) * z) ^ p *
              (TauCeti.qPochhammer (r ^ (-2 : ℤ) * s ^ 2 * z) q (c - p) *
                  TauCeti.qPochhammer (r ^ 2 * z⁻¹) q p *
                  TauCeti.qPochhammer z q (b - p) /
                TauCeti.qPochhammer (s ^ 2 * z) q (c + d - p)) *
              ∑ P ∈ fusedIntermediateSet B C p,
                q ^ Combinatorics.crossingForm
                    (fun i ↦ (B i : ℤ) - (D i : ℤ) - (P i : ℤ)) (fun i ↦ (P i : ℤ)) *
                  ∏ i : Fin n,
                    (TauCeti.qPochhammer q q (C i + D i - P i) /
                        (TauCeti.qPochhammer q q (D i) * TauCeti.qPochhammer q q (C i - P i))) *
                      (TauCeti.qPochhammer q q (B i) /
                        (TauCeti.qPochhammer q q (P i) * TauCeti.qPochhammer q q (B i - P i)))
      else 0 := by
  rfl

/-- Rescaled fused vertex weight $W_{x; r, s}(\bm{A}, \bm{B}; \bm{C}, \bm{D}) =
(-s)^{-|\bm{D}|} U_{x / s; r, s}(\bm{A}, \bm{B}; \bm{C}, \bm{D})$. -/
def fusedWWeight {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜) (A B C D : Fin n → ℕ) : 𝕜 :=
  (-s) ^ (-((Combinatorics.coordSum D : ℕ) : ℤ)) * fusedUWeight q (x / s) r s A B C D

/-- Unfolding lemma for `fusedWWeight`. -/
theorem fusedWWeight_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜) (A B C D : Fin n → ℕ) :
    fusedWWeight q x r s A B C D =
      (-s) ^ (-((Combinatorics.coordSum D : ℕ) : ℤ)) * fusedUWeight q (x / s) r s A B C D := by
  rfl

/-- Normalized fused vertex weight $\widehat{W}_{x; r, s; R}(\bm{A}, \bm{B}; \bm{C}, \bm{D}) =
W_{x; r, s}(\bm{A}, \bm{B}; \bm{C}, \bm{D}) (-s)^{-R} \frac{(sx; q)_R}{(s^{-1} x; q)_R}$ for
horizontal saturation threshold `R : ℕ`. -/
def fusedWHatWeight {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜) (R : ℕ)
    (A B C D : Fin n → ℕ) : 𝕜 :=
  fusedWWeight q x r s A B C D * (-s) ^ (-(R : ℤ)) *
    (TauCeti.qPochhammer (s * x) q R / TauCeti.qPochhammer (s⁻¹ * x) q R)

/-- Unfolding lemma for `fusedWHatWeight`. -/
theorem fusedWHatWeight_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜) (R : ℕ)
    (A B C D : Fin n → ℕ) :
    fusedWHatWeight q x r s R A B C D =
      fusedWWeight q x r s A B C D * (-s) ^ (-(R : ℤ)) *
        (TauCeti.qPochhammer (s * x) q R / TauCeti.qPochhammer (s⁻¹ * x) q R) := by
  rfl

/-! ### 4. Vanishing, Explicit $W$-Expansion, and Special Evaluations -/

/-- `fusedUWeight` vanishes whenever arrow conservation `A + B = C + D` fails. -/
theorem fusedUWeight_eq_zero_of_ne {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q z r s : 𝕜)
    {A B C D : Fin n → ℕ} (h : A + B ≠ C + D) :
    fusedUWeight q z r s A B C D = 0 := by
  rw [fusedUWeight_def]
  simp [h]

/-- `fusedUWeight` vanishes when the local configuration fails `ConservesArrows`. -/
theorem fusedUWeight_eq_zero_of_not_conservesArrows {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q z r s : 𝕜)
    {cfg : FusedArrowConfig n} (h : ¬ cfg.ConservesArrows) :
    fusedUWeight q z r s cfg.A cfg.B cfg.C cfg.D = 0 :=
  fusedUWeight_eq_zero_of_ne q z r s (mt (FusedArrowConfig.conservesArrows_iff_add_eq cfg).mpr h)

/-- `fusedWWeight` vanishes whenever arrow conservation `A + B = C + D` fails. -/
theorem fusedWWeight_eq_zero_of_ne {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜)
    {A B C D : Fin n → ℕ} (h : A + B ≠ C + D) :
    fusedWWeight q x r s A B C D = 0 := by
  rw [fusedWWeight_def, fusedUWeight_eq_zero_of_ne q (x / s) r s h, mul_zero]

/-- `fusedWWeight` vanishes when the local configuration fails `ConservesArrows`. -/
theorem fusedWWeight_eq_zero_of_not_conservesArrows {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜)
    {cfg : FusedArrowConfig n} (h : ¬ cfg.ConservesArrows) :
    fusedWWeight q x r s cfg.A cfg.B cfg.C cfg.D = 0 :=
  fusedWWeight_eq_zero_of_ne q x r s (mt (FusedArrowConfig.conservesArrows_iff_add_eq cfg).mpr h)

/-- `fusedWHatWeight` vanishes whenever arrow conservation `A + B = C + D` fails. -/
theorem fusedWHatWeight_eq_zero_of_ne {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜) (R : ℕ)
    {A B C D : Fin n → ℕ} (h : A + B ≠ C + D) :
    fusedWHatWeight q x r s R A B C D = 0 := by
  rw [fusedWHatWeight_def, fusedWWeight_eq_zero_of_ne q x r s h, zero_mul, zero_mul]

/-- `fusedWHatWeight` vanishes when the local configuration fails `ConservesArrows`. -/
theorem fusedWHatWeight_eq_zero_of_not_conservesArrows {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (q x r s : 𝕜) (R : ℕ) {cfg : FusedArrowConfig n} (h : ¬ cfg.ConservesArrows) :
    fusedWHatWeight q x r s R cfg.A cfg.B cfg.C cfg.D = 0 :=
  fusedWHatWeight_eq_zero_of_ne q x r s R
    (mt (FusedArrowConfig.conservesArrows_iff_add_eq cfg).mpr h)

private theorem neg_one_zpow_neg {𝕜 : Type*} [Field 𝕜] (d : ℕ) :
    ((-1 : 𝕜) ^ (-(d : ℤ))) = (-1 : 𝕜) ^ d := by
  rw [zpow_neg, zpow_natCast]
  apply inv_eq_of_mul_eq_one_left
  rw [← mul_pow]
  simp

private theorem neg_mul_zpow_neg_cancel {𝕜 : Type*} [Field 𝕜] {s : 𝕜} (hs : s ≠ 0) (b d : ℕ) :
    (-s) ^ (-(d : ℤ)) * (s ^ ((d : ℤ) - b))⁻¹ * s ^ (2 * d) = (-1 : 𝕜) ^ d * s ^ b := by
  have h1 : (-s) ^ (-(d : ℤ)) = (-1 : 𝕜) ^ d * s ^ (-(d : ℤ)) := by
    rw [show -s = (-1 : 𝕜) * s by ring, mul_zpow, neg_one_zpow_neg]
  have h2 : (s ^ ((d : ℤ) - b))⁻¹ = s ^ ((b : ℤ) - d) := by
    rw [← zpow_neg]
    congr 1
    ring
  have h3 : s ^ (2 * d) = s ^ ((2 * d : ℕ) : ℤ) := (zpow_natCast s (2 * d)).symm
  rw [h1, h2, h3]
  calc
    (-1 : 𝕜) ^ d * s ^ (-(d : ℤ)) * s ^ ((b : ℤ) - d) * s ^ ((2 * d : ℕ) : ℤ)
        = (-1 : 𝕜) ^ d * (s ^ (-(d : ℤ)) * s ^ ((b : ℤ) - d) * s ^ ((2 * d : ℕ) : ℤ)) := by
          ring
    _ = (-1 : 𝕜) ^ d * s ^ (-(d : ℤ) + ((b : ℤ) - d) + (2 * d : ℕ)) := by
          rw [← zpow_add₀ hs, ← zpow_add₀ hs]
    _ = (-1 : 𝕜) ^ d * s ^ (b : ℤ) := by
          congr 2; push_cast; ring
    _ = (-1 : 𝕜) ^ d * s ^ b := by
          rw [zpow_natCast]

/-- Explicit expanded formula for `fusedWWeight` when `s ≠ 0`. -/
theorem fusedWWeight_eq_explicit {𝕜 : Type*} [Field 𝕜] {n : ℕ} {q x r s : 𝕜} (hs : s ≠ 0)
    (A B C D : Fin n → ℕ) :
    fusedWWeight q x r s A B C D =
      if A + B = C + D then
        let a := Combinatorics.coordSum A
        let b := Combinatorics.coordSum B
        let c := Combinatorics.coordSum C
        let d := Combinatorics.coordSum D
        (-1 : 𝕜) ^ d * x ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) * s ^ b *
          q ^ Combinatorics.crossingForm (fun i ↦ (D i : ℤ)) (fun i ↦ (C i : ℤ)) *
          (TauCeti.qPochhammer (r ^ 2) q d / TauCeti.qPochhammer (r ^ 2) q b) *
          ∑ p ∈ Finset.range (min b c + 1),
            (r ^ 2 * s) ^ (-(p : ℤ)) * x ^ p *
              (TauCeti.qPochhammer (r ^ (-2 : ℤ) * s * x) q (c - p) *
                  TauCeti.qPochhammer (r ^ 2 * s * x⁻¹) q p *
                  TauCeti.qPochhammer (s⁻¹ * x) q (b - p) /
                TauCeti.qPochhammer (s * x) q (c + d - p)) *
              ∑ P ∈ fusedIntermediateSet B C p,
                q ^ Combinatorics.crossingForm
                    (fun i ↦ (B i : ℤ) - (D i : ℤ) - (P i : ℤ)) (fun i ↦ (P i : ℤ)) *
                  ∏ i : Fin n,
                    (TauCeti.qPochhammer q q (C i + D i - P i) /
                        (TauCeti.qPochhammer q q (D i) * TauCeti.qPochhammer q q (C i - P i))) *
                      (TauCeti.qPochhammer q q (B i) /
                        (TauCeti.qPochhammer q q (P i) * TauCeti.qPochhammer q q (B i - P i)))
      else 0 := by
  by_cases hcons : A + B = C + D
  · rw [fusedWWeight_def, fusedUWeight_def]
    simp only [hcons, ↓reduceIte]
    set a := Combinatorics.coordSum A
    set b := Combinatorics.coordSum B
    set c := Combinatorics.coordSum C
    set d := Combinatorics.coordSum D
    have hpre :
        (-s) ^ (-(d : ℤ)) * ((x / s) ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) * s ^ (2 * d)) =
          (-1 : 𝕜) ^ d * x ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) * s ^ b := by
      rw [div_zpow, div_eq_mul_inv]
      calc
        (-s) ^ (-(d : ℤ)) *
            (x ^ ((d : ℤ) - b) * (s ^ ((d : ℤ) - b))⁻¹ * r ^ (2 * ((c : ℤ) - a)) * s ^ (2 * d))
            = ((-s) ^ (-(d : ℤ)) * (s ^ ((d : ℤ) - b))⁻¹ * s ^ (2 * d)) *
                x ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) := by ring
        _ = (-1 : 𝕜) ^ d * s ^ b * x ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) := by
              rw [neg_mul_zpow_neg_cancel hs b d]
        _ = (-1 : 𝕜) ^ d * x ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) * s ^ b := by ring
    have harg1 : r ^ (-2 : ℤ) * s ^ 2 * (x / s) = r ^ (-2 : ℤ) * s * x := by
      field_simp [hs]
    have harg2 : r ^ 2 * (x / s)⁻¹ = r ^ 2 * s * x⁻¹ := by
      rw [inv_div, div_eq_mul_inv, mul_assoc]
    have harg3 : x / s = s⁻¹ * x := by
      rw [div_eq_inv_mul]
    have harg4 : s ^ 2 * (x / s) = s * x := by
      field_simp [hs]
    have hterm : ∀ p : ℕ, (r ^ (-2 : ℤ) * (x / s)) ^ p = (r ^ 2 * s) ^ (-(p : ℤ)) * x ^ p := by
      intro p
      have hr2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
      rw [hr2, mul_pow, inv_pow, div_pow, zpow_neg, zpow_natCast, mul_pow, mul_inv, div_eq_mul_inv]
      ring
    rw [show ∀ (u v w : 𝕜), (-s) ^ (-(d : ℤ)) * (u * v * w) =
      ((-s) ^ (-(d : ℤ)) * u) * v * w by intro u v w; ring]
    rw [show (-s) ^ (-(d : ℤ)) *
        ((x / s) ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) * s ^ (2 * d) *
          q ^ Combinatorics.crossingForm (fun i ↦ (D i : ℤ)) (fun i ↦ (C i : ℤ))) =
        ((-s) ^ (-(d : ℤ)) * ((x / s) ^ ((d : ℤ) - b) * r ^ (2 * ((c : ℤ) - a)) * s ^ (2 * d))) *
          q ^ Combinatorics.crossingForm (fun i ↦ (D i : ℤ)) (fun i ↦ (C i : ℤ)) by ring]
    rw [hpre]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hterm p, harg1, harg2, harg4, harg3]
  · rw [fusedWWeight_eq_zero_of_ne q x r s hcons]
    simp [hcons]

/-- Vertical-empty evaluation of `fusedUWeight`: when no vertical arrows enter or exit
(`A = C = 0`) and `D = B`, the weight collapses to `s ^ (2 * b) * (z; q)_b / (s ^ 2 * z; q)_b`
under the natural nonvanishing denominator conditions. -/
theorem fusedUWeight_zero_vert {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q z r s : 𝕜) (B : Fin n → ℕ)
    (hr : TauCeti.qPochhammer (r ^ 2) q (Combinatorics.coordSum B) ≠ 0)
    (hq : ∀ i : Fin n, TauCeti.qPochhammer q q (B i) ≠ 0) :
    fusedUWeight q z r s 0 B 0 B =
      s ^ (2 * Combinatorics.coordSum B) *
        (TauCeti.qPochhammer z q (Combinatorics.coordSum B) /
          TauCeti.qPochhammer (s ^ 2 * z) q (Combinatorics.coordSum B)) := by
  rw [fusedUWeight_def]
  simp only [↓reduceIte]
  set b := Combinatorics.coordSum B
  have hzero_fn : (fun i : Fin n ↦ ((0 : Fin n → ℕ) i : ℤ)) = (0 : Fin n → ℤ) := by
    funext i
    simp
  have hcross1 :
      Combinatorics.crossingForm (fun i ↦ (B i : ℤ)) (fun i ↦ ((0 : Fin n → ℕ) i : ℤ)) = 0 := by
    rw [hzero_fn, Combinatorics.crossingForm_zero_right]
  have hcross2 :
      Combinatorics.crossingForm
          (fun i ↦ (0 : ℤ) - ((0 : Fin n → ℕ) i : ℤ))
          (fun i ↦ ((0 : Fin n → ℕ) i : ℤ)) = 0 := by
    rw [hzero_fn, Combinatorics.crossingForm_zero_right]
  have hprod :
      ∏ i : Fin n,
        (TauCeti.qPochhammer q q ((0 : Fin n → ℕ) i + B i - (0 : Fin n → ℕ) i) /
            (TauCeti.qPochhammer q q (B i) *
              TauCeti.qPochhammer q q ((0 : Fin n → ℕ) i - (0 : Fin n → ℕ) i))) *
          (TauCeti.qPochhammer q q (B i) /
            (TauCeti.qPochhammer q q ((0 : Fin n → ℕ) i) *
              TauCeti.qPochhammer q q (B i - (0 : Fin n → ℕ) i))) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [div_self (hq i)]
  simp only [Combinatorics.coordSum_zero, Nat.cast_zero, sub_self, mul_zero, zpow_zero, one_mul,
    hcross1, mul_one, div_self hr, Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton,
    pow_zero, Nat.sub_zero, TauCeti.qPochhammer_zero, fusedIntermediateSet_zero, hcross2, hprod]

/-- Vertical-empty evaluation of `fusedWWeight`: when `A = C = 0` and `D = B`, the weight
collapses to `(-s) ^ b * (s⁻¹ * x; q)_b / (s * x; q)_b` whenever `s ≠ 0` and the relevant
`q`-Pochhammer denominators do not vanish. -/
theorem fusedWWeight_zero_vert {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜) (B : Fin n → ℕ)
    (hs : s ≠ 0)
    (hr : TauCeti.qPochhammer (r ^ 2) q (Combinatorics.coordSum B) ≠ 0)
    (hq : ∀ i : Fin n, TauCeti.qPochhammer q q (B i) ≠ 0) :
    fusedWWeight q x r s 0 B 0 B =
      (-s) ^ Combinatorics.coordSum B *
        (TauCeti.qPochhammer (s⁻¹ * x) q (Combinatorics.coordSum B) /
          TauCeti.qPochhammer (s * x) q (Combinatorics.coordSum B)) := by
  rw [fusedWWeight_def, fusedUWeight_zero_vert q (x / s) r s B hr hq]
  set b := Combinatorics.coordSum B
  have h1 : (-s) ^ (-(b : ℤ)) * s ^ (2 * b) = (-s) ^ b := by
    have hpow : (-s) ^ (-(b : ℤ)) * (s ^ ((b : ℤ) - b))⁻¹ * s ^ (2 * b) = (-1 : 𝕜) ^ b * s ^ b :=
      neg_mul_zpow_neg_cancel hs b b
    simp only [sub_self, zpow_zero, inv_one, mul_one] at hpow
    rw [hpow, ← mul_pow]
    ring
  have h2 : x / s = s⁻¹ * x := div_eq_inv_mul x s
  rw [h2, ← mul_assoc, h1]
  rw [show s ^ 2 * (s⁻¹ * x) = s * x by field_simp [hs]]

/-- Vertical-empty evaluation of `fusedWHatWeight`: for any horizontal arrow vector `B` with
total count `Combinatorics.coordSum B = R`, `fusedWHatWeight q x r s R 0 B 0 B = 1` under
the natural nonvanishing denominator conditions. -/
theorem fusedWHatWeight_zero_vert {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜) (R : ℕ)
    (B : Fin n → ℕ) (hB : Combinatorics.coordSum B = R)
    (hs : s ≠ 0)
    (hr : TauCeti.qPochhammer (r ^ 2) q R ≠ 0)
    (hq : ∀ i : Fin n, TauCeti.qPochhammer q q (B i) ≠ 0)
    (hsx : TauCeti.qPochhammer (s * x) q R ≠ 0)
    (hsinvx : TauCeti.qPochhammer (s⁻¹ * x) q R ≠ 0) :
    fusedWHatWeight q x r s R 0 B 0 B = 1 := by
  rw [fusedWHatWeight_def, fusedWWeight_zero_vert q x r s B hs (hB.symm ▸ hr) hq, hB]
  have hneg : (-s) ≠ 0 := neg_ne_zero.mpr hs
  have hcancel : (-s) ^ R * (-s) ^ (-(R : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hneg, add_neg_cancel, zpow_zero]
  have hqcancel :
      (TauCeti.qPochhammer (s⁻¹ * x) q R / TauCeti.qPochhammer (s * x) q R) *
        (TauCeti.qPochhammer (s * x) q R / TauCeti.qPochhammer (s⁻¹ * x) q R) = 1 := by
    rw [div_mul_div_comm, mul_comm (TauCeti.qPochhammer (s⁻¹ * x) q R),
      div_self (mul_ne_zero hsx hsinvx)]
  calc
    (-s) ^ R * (TauCeti.qPochhammer (s⁻¹ * x) q R / TauCeti.qPochhammer (s * x) q R) *
        (-s) ^ (-(R : ℤ)) *
        (TauCeti.qPochhammer (s * x) q R / TauCeti.qPochhammer (s⁻¹ * x) q R)
        = ((-s) ^ R * (-s) ^ (-(R : ℤ))) *
            ((TauCeti.qPochhammer (s⁻¹ * x) q R / TauCeti.qPochhammer (s * x) q R) *
              (TauCeti.qPochhammer (s * x) q R / TauCeti.qPochhammer (s⁻¹ * x) q R)) := by ring
    _ = 1 * 1 := by rw [hcancel, hqcancel]
    _ = 1 := one_mul 1

/-- Horizontal-saturation normalization of `fusedWHatWeight`: for every color `k : Fin n` and
saturation level `R : ℕ`, $\widehat{W}_{x; r, s; R}(0, R e_k; 0, R e_k) = 1$ under the natural
nonvanishing denominator conditions. -/
theorem fusedWHatWeight_saturated {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q x r s : 𝕜) (R : ℕ)
    (k : Fin n)
    (hs : s ≠ 0)
    (hr : TauCeti.qPochhammer (r ^ 2) q R ≠ 0)
    (hq : TauCeti.qPochhammer q q R ≠ 0)
    (hsx : TauCeti.qPochhammer (s * x) q R ≠ 0)
    (hsinvx : TauCeti.qPochhammer (s⁻¹ * x) q R ≠ 0) :
    fusedWHatWeight q x r s R 0 (R • Combinatorics.stdBasis k) 0
        (R • Combinatorics.stdBasis k) = 1 := by
  have hsum : Combinatorics.coordSum (R • Combinatorics.stdBasis (R := ℕ) k) = R := by
    rw [Combinatorics.coordSum_def]
    simp only [Pi.smul_apply, smul_eq_mul, Combinatorics.stdBasis_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hqB : ∀ i : Fin n,
      TauCeti.qPochhammer q q ((R • Combinatorics.stdBasis (R := ℕ) k) i) ≠ 0 := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, Combinatorics.stdBasis_apply]
    split_ifs
    · simpa using hq
    · simp
  exact fusedWHatWeight_zero_vert q x r s R (R • Combinatorics.stdBasis k) hsum hs hr hqB hsx hsinvx

/-! ### 5. Explicit Rational Evaluations -/

/-- Concrete rational evaluations with `n = 2` colors and horizontal vector `B = ![1, 1]`
exhibiting explicit nonzero values of `fusedUWeight`, `fusedWWeight`, and `fusedWHatWeight`. -/
theorem example_fusedWeights_nontrivial :
    fusedUWeight (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 0 ![1, 1] 0 ![1, 1] = 7 / 155 ∧
    fusedWWeight (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 0 ![1, 1] 0 ![1, 1] = 4 / 35 ∧
    fusedWHatWeight (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 2 0 ![1, 1] 0 ![1, 1] = 1 ∧
    fusedWHatWeight (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 1 0 ![1, 1] 0 ![1, 1] = -(2 / 5) := by
  have hB : Combinatorics.coordSum (![1, 1] : Fin 2 → ℕ) = 2 := by
    simp [Combinatorics.coordSum_def, Fin.sum_univ_two]
  have hr : TauCeti.qPochhammer ((1 / 3 : ℚ) ^ 2) (1 / 2) 2 ≠ 0 := by
    simp [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  have hq : ∀ i : Fin 2, TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2) ((![1, 1] : Fin 2 → ℕ) i) ≠ 0 := by
    intro i
    fin_cases i <;> simp [TauCeti.qPochhammer_one] <;> norm_num
  have hs : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have hU : fusedUWeight (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 0 ![1, 1] 0 ![1, 1] = 7 / 155 := by
    rw [fusedUWeight_zero_vert (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) ![1, 1] (hB.symm ▸ hr) hq, hB]
    simp only [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  have hW : fusedWWeight (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 0 ![1, 1] 0 ![1, 1] = 4 / 35 := by
    rw [fusedWWeight_zero_vert (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) ![1, 1] hs (hB.symm ▸ hr) hq, hB]
    simp only [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  have hWHat2 :
      fusedWHatWeight (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 2 0 ![1, 1] 0 ![1, 1] = 1 := by
    refine fusedWHatWeight_zero_vert (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 2 ![1, 1] hB hs hr hq ?_ ?_
    · simp only [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]; norm_num
    · simp only [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]; norm_num
  have hWHat1 :
      fusedWHatWeight (1 / 2 : ℚ) (1 / 4) (1 / 3) (1 / 2) 1 0 ![1, 1] 0 ![1, 1] = -(2 / 5) := by
    rw [fusedWHatWeight_def, hW]
    simp only [TauCeti.qPochhammer_one]
    norm_num
  exact ⟨hU, hW, hWHat2, hWHat1⟩

end ProbabilityTheory
