module

public import PaperLib.Probability.StatisticalMechanics.StochasticSixVertex.Defs

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Stochastic Six-Vertex Quadrant Evolution, Sequential Tiling, Height Functions, and Base Cases

Building on `PaperLib.Probability.StatisticalMechanics.StochasticSixVertex.Defs`, this module
constructs the full-quadrant deterministic and probabilistic evolution of the inhomogeneous
Stochastic Six-Vertex (S6V) and Complemented Stochastic Six-Vertex (CS6V) models:

1. **Quadrant edge occupancies and horizontal complementation**: recursive construction of CS6V
   and S6V vertical and horizontal edge occupancies (`PaperLib.ProbabilityTheory.cs6vVertEdge`,
   `PaperLib.ProbabilityTheory.cs6vHorizEdge`, `PaperLib.ProbabilityTheory.cs6vEdges`,
   `PaperLib.ProbabilityTheory.cs6vEmptyVert`, `PaperLib.ProbabilityTheory.cs6vEmptyHoriz`,
   `PaperLib.ProbabilityTheory.s6vVertEdge`, `PaperLib.ProbabilityTheory.s6vHorizEdge`,
   `PaperLib.ProbabilityTheory.s6vStepVert`, `PaperLib.ProbabilityTheory.s6vStepHoriz`), exact
   pathwise horizontal complementation, rectangle locality, and measurability.
2. **Sequential anti-diagonal tiling and Markov transition law**: explicit anti-diagonal Cantor
   enumeration `PaperLib.ProbabilityTheory.s6vSeqOrder : ℕ ≃ ℕ × ℕ` (`(0, 0), (1, 0), (0, 1),
   (2, 0), (1, 1), (0, 2), ...`), causal dependence of vertex inputs on strictly preceding sites,
   independence of the current coin from the entire prior history under
   `PaperLib.ProbabilityTheory.s6vMeasure`, and exact sequential six-vertex transition
   probabilities.
3. **Height functions, conservation laws, and Lipschitz regularity**: general-boundary CS6V height
   `PaperLib.ProbabilityTheory.cs6vBdryHeight` with rectangle flux conservation, empty-boundary
   CS6V height `PaperLib.ProbabilityTheory.cs6vHeight`, step-initial-data S6V height
   `PaperLib.ProbabilityTheory.s6vHeight`, pathwise identity
   `s6vHeight ω x y + cs6vHeight ω x y = y`, monotonicity, box locality, measurability, sharp
   upper/lower bounds, and `ℓ¹` `1`-Lipschitz continuity.
4. **Unconditional degenerate base cases**: deterministic and almost-sure exact evaluations when
   `b₂ ≡ 1` (`cs6vHeight = 0`, `s6vHeight = y`) and when `b₂ ≡ 0` (`cs6vHeight = min x y`,
   `s6vHeight = y - min x y` for arbitrary `b₁`).

## Main declarations

- `PaperLib.ProbabilityTheory.cs6vVertEdge`, `PaperLib.ProbabilityTheory.cs6vHorizEdge`,
  `PaperLib.ProbabilityTheory.cs6vEdges`, `PaperLib.ProbabilityTheory.cs6vEmptyVert`,
  `PaperLib.ProbabilityTheory.cs6vEmptyHoriz`, `PaperLib.ProbabilityTheory.s6vStepVert`,
  `PaperLib.ProbabilityTheory.s6vStepHoriz`: quadrant edge occupancies and horizontal
  complementation.
- `PaperLib.ProbabilityTheory.s6vSeqOrder`,
  `PaperLib.ProbabilityTheory.indepFun_s6vSeqHistory_coin`,
  `PaperLib.ProbabilityTheory.s6vMeasure_real_seq_cs6vStep`,
  `PaperLib.ProbabilityTheory.s6vMeasure_real_seq_s6vStep`: anti-diagonal sequential tiling
  bijection, history-coin independence, and sequential Markov tiling laws.
- `PaperLib.ProbabilityTheory.cs6vBdryHeight`, `PaperLib.ProbabilityTheory.cs6vHeight`,
  `PaperLib.ProbabilityTheory.s6vHeight`, `PaperLib.ProbabilityTheory.s6vHeight_add_cs6vHeight`,
  `PaperLib.ProbabilityTheory.abs_cs6vHeight_sub_le`,
  `PaperLib.ProbabilityTheory.abs_s6vHeight_sub_le`: height functions, rectangle conservation,
  complementation, and `1`-Lipschitz bounds.
- `PaperLib.ProbabilityTheory.ae_cs6vHeight_eq_zero_of_b2_one`,
  `PaperLib.ProbabilityTheory.ae_s6vHeight_eq_of_b2_one`,
  `PaperLib.ProbabilityTheory.ae_cs6vHeight_eq_min_of_b2_zero`,
  `PaperLib.ProbabilityTheory.ae_s6vHeight_eq_sub_min_of_b2_zero`: unconditional base cases at
  `b₂ ≡ 1` and `b₂ ≡ 0` under standard Lean axioms.

## References

- A. Borodin, I. Corwin, and V. Gorin, *Stochastic six-vertex model*, Duke Math. J. 165 (2016),
  563–624, DOI `10.1215/00127094-3166843`.
- A. Aggarwal, *Convergence of the stochastic six-vertex model to the ASEP*, Math. Phys. Anal.
  Geom. 20 (2017), DOI `10.1007/s11040-016-9235-8`.
- L.-H. Gwa and H. Spohn, *Six-vertex model, roughened surfaces, and an asymmetric spin
  Hamiltonian*, Phys. Rev. Lett. 68 (1992), 725–728, DOI `10.1103/physrevlett.68.725`.
- P. Bleher and K. Liechty, *Random Matrices and the Six-Vertex Model*, CRM Monograph Series,
  American Mathematical Society, 2013, DOI `10.1090/crmm/032`.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Quadrant Edge Occupancies and Pathwise Horizontal Complementation -/

section QuadrantEvolution

/-- Internal row scan computing horizontal edge occupancies along a single lattice row from an
incoming vertical-edge profile `vRow`, left boundary value `lh`, and row coins `cRow`. -/
private def scanQuadRow (step : (Bool × Bool) → Bool → Bool → Bool × Bool)
    (vRow : ℕ → Bool) (lh : Bool) (cRow : ℕ → Bool × Bool) : ℕ → Bool
  | 0 => lh
  | x + 1 => (step (cRow x) (vRow x) (scanQuadRow step vRow lh cRow x)).2

/-- Internal row iteration computing the vertical-edge profile entering row `y` from bottom
boundary `botBdry`, left boundary `leftBdry`, and quadrant coins `ω`. -/
private def iterQuadVert (step : (Bool × Bool) → Bool → Bool → Bool × Bool)
    (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) : ℕ → ℕ → Bool
  | 0 => botBdry
  | y + 1 => fun x ↦
    (step (ω (x, y)) (iterQuadVert step botBdry leftBdry ω y x)
      (scanQuadRow step (iterQuadVert step botBdry leftBdry ω y) (leftBdry y)
        (fun i ↦ ω (i, y)) x)).1

/-- Vertical edge occupancy of the CS6V model with bottom boundary `botBdry` and left boundary
`leftBdry`: `cs6vVertEdge botBdry leftBdry ω x 0 = botBdry x`, and `cs6vVertEdge ... x (y + 1)` is
the top output of vertex `(x, y)`. -/
def cs6vVertEdge (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) : Bool :=
  iterQuadVert cs6vVertexStep botBdry leftBdry ω y x

/-- Horizontal edge occupancy of the CS6V model with bottom boundary `botBdry` and left boundary
`leftBdry`: `cs6vHorizEdge botBdry leftBdry ω 0 y = leftBdry y`, and `cs6vHorizEdge ... (x + 1) y`
is the right output of vertex `(x, y)`. -/
def cs6vHorizEdge (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) : Bool :=
  scanQuadRow cs6vVertexStep (iterQuadVert cs6vVertexStep botBdry leftBdry ω y) (leftBdry y)
    (fun i ↦ ω (i, y)) x

/-- Output edge pair `(top, right)` exiting vertex `(x, y)` in the CS6V model with boundary data
`(botBdry, leftBdry)`. -/
def cs6vEdges (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) : Bool × Bool :=
  (cs6vVertEdge botBdry leftBdry ω x (y + 1), cs6vHorizEdge botBdry leftBdry ω (x + 1) y)

/-- Definitional expansion of `cs6vEdges` into `(top, right)` output edges. -/
theorem cs6vEdges_def (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vEdges botBdry leftBdry ω x y =
      (cs6vVertEdge botBdry leftBdry ω x (y + 1),
        cs6vHorizEdge botBdry leftBdry ω (x + 1) y) := by rfl

@[simp, grind =] theorem cs6vVertEdge_zero (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x : ℕ) :
    cs6vVertEdge botBdry leftBdry ω x 0 = botBdry x := by rfl

@[simp, grind =] theorem cs6vHorizEdge_zero (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (y : ℕ) :
    cs6vHorizEdge botBdry leftBdry ω 0 y = leftBdry y := by rfl

@[simp, grind =] theorem cs6vVertEdge_succ (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv)
    (x y : ℕ) : cs6vVertEdge botBdry leftBdry ω x (y + 1) =
      (cs6vVertexStep (ω (x, y)) (cs6vVertEdge botBdry leftBdry ω x y)
        (cs6vHorizEdge botBdry leftBdry ω x y)).1 := by rfl

@[simp, grind =] theorem cs6vHorizEdge_succ (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv)
    (x y : ℕ) : cs6vHorizEdge botBdry leftBdry ω (x + 1) y =
      (cs6vVertexStep (ω (x, y)) (cs6vVertEdge botBdry leftBdry ω x y)
        (cs6vHorizEdge botBdry leftBdry ω x y)).2 := by rfl

@[simp, grind =] theorem cs6vEdges_eq_vertexStep (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv)
    (x y : ℕ) : cs6vEdges botBdry leftBdry ω x y =
      cs6vVertexStep (ω (x, y)) (cs6vVertEdge botBdry leftBdry ω x y)
        (cs6vHorizEdge botBdry leftBdry ω x y) := by exact Prod.ext rfl rfl

/-- Vertical edge occupancy of the S6V model with general bottom boundary `botBdry` and left
boundary `leftBdry`. -/
def s6vVertEdge (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) : Bool :=
  iterQuadVert s6vVertexStep botBdry leftBdry ω y x

/-- Horizontal edge occupancy of the S6V model with general bottom boundary `botBdry` and left
boundary `leftBdry`. -/
def s6vHorizEdge (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) : Bool :=
  scanQuadRow s6vVertexStep (iterQuadVert s6vVertexStep botBdry leftBdry ω y) (leftBdry y)
    (fun i ↦ ω (i, y)) x

/-- Output edge pair `(top, right)` exiting vertex `(x, y)` in the S6V model with boundary data
`(botBdry, leftBdry)`. -/
def s6vEdges (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) : Bool × Bool :=
  (s6vVertEdge botBdry leftBdry ω x (y + 1), s6vHorizEdge botBdry leftBdry ω (x + 1) y)

/-- Definitional expansion of `s6vEdges`. -/
theorem s6vEdges_def (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) :
    s6vEdges botBdry leftBdry ω x y =
      (s6vVertEdge botBdry leftBdry ω x (y + 1),
        s6vHorizEdge botBdry leftBdry ω (x + 1) y) := by rfl

@[simp, grind =] theorem s6vVertEdge_zero (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x : ℕ) :
    s6vVertEdge botBdry leftBdry ω x 0 = botBdry x := by rfl

@[simp, grind =] theorem s6vHorizEdge_zero (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (y : ℕ) :
    s6vHorizEdge botBdry leftBdry ω 0 y = leftBdry y := by rfl

@[simp, grind =] theorem s6vVertEdge_succ (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) :
    s6vVertEdge botBdry leftBdry ω x (y + 1) =
      (s6vVertexStep (ω (x, y)) (s6vVertEdge botBdry leftBdry ω x y)
        (s6vHorizEdge botBdry leftBdry ω x y)).1 := by rfl

@[simp, grind =] theorem s6vHorizEdge_succ (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv)
    (x y : ℕ) : s6vHorizEdge botBdry leftBdry ω (x + 1) y =
      (s6vVertexStep (ω (x, y)) (s6vVertEdge botBdry leftBdry ω x y)
        (s6vHorizEdge botBdry leftBdry ω x y)).2 := by rfl

@[simp, grind =] theorem s6vEdges_eq_vertexStep (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv)
    (x y : ℕ) : s6vEdges botBdry leftBdry ω x y =
      s6vVertexStep (ω (x, y)) (s6vVertEdge botBdry leftBdry ω x y)
        (s6vHorizEdge botBdry leftBdry ω x y) := by exact Prod.ext rfl rfl

/-- General-boundary pathwise horizontal complementation between S6V and CS6V across the entire
quadrant. -/
theorem cs6vEdge_not_leftBdry_eq (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) :
    ∀ x y : ℕ,
      cs6vVertEdge botBdry (fun j ↦ !(leftBdry j)) ω x y =
          s6vVertEdge botBdry leftBdry ω x y ∧
        cs6vHorizEdge botBdry (fun j ↦ !(leftBdry j)) ω x y =
          !(s6vHorizEdge botBdry leftBdry ω x y) := by
  suffices ∀ n x y, x + y = n →
      cs6vVertEdge botBdry (fun j ↦ !(leftBdry j)) ω x y = s6vVertEdge botBdry leftBdry ω x y ∧
        cs6vHorizEdge botBdry (fun j ↦ !(leftBdry j)) ω x y =
          !(s6vHorizEdge botBdry leftBdry ω x y) from fun x y ↦ this (x + y) x y rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hxy; subst hxy; constructor
    · cases y with
      | zero => rfl
      | succ y =>
        obtain ⟨ihv, ihh⟩ := ih (x + y) (by omega) x y rfl
        rw [cs6vVertEdge_succ, s6vVertEdge_succ, ihv, ihh, cs6vVertexStep_not_right]
    · cases x with
      | zero => rfl
      | succ x =>
        obtain ⟨ihv, ihh⟩ := ih (x + y) (by omega) x y rfl
        rw [cs6vHorizEdge_succ, s6vHorizEdge_succ, ihv, ihh, cs6vVertexStep_not_right]

/-- Vertical edge occupancy of the empty-boundary CS6V model (`botBdry = false`,
`leftBdry = false`). -/
def cs6vEmptyVert (ω : S6VCoinEnv) : ℕ → ℕ → Bool :=
  cs6vVertEdge (fun _ ↦ false) (fun _ ↦ false) ω

/-- Definitional expansion of `cs6vEmptyVert`. -/
theorem cs6vEmptyVert_def (ω : S6VCoinEnv) :
    cs6vEmptyVert ω = cs6vVertEdge (fun _ ↦ false) (fun _ ↦ false) ω := by rfl

/-- Horizontal edge occupancy of the empty-boundary CS6V model (`botBdry = false`,
`leftBdry = false`). -/
def cs6vEmptyHoriz (ω : S6VCoinEnv) : ℕ → ℕ → Bool :=
  cs6vHorizEdge (fun _ ↦ false) (fun _ ↦ false) ω

/-- Definitional expansion of `cs6vEmptyHoriz`. -/
theorem cs6vEmptyHoriz_def (ω : S6VCoinEnv) :
    cs6vEmptyHoriz ω = cs6vHorizEdge (fun _ ↦ false) (fun _ ↦ false) ω := by rfl

theorem cs6vEmptyVert_zero (ω : S6VCoinEnv) (x : ℕ) : cs6vEmptyVert ω x 0 = false := by rfl

theorem cs6vEmptyHoriz_zero (ω : S6VCoinEnv) (y : ℕ) : cs6vEmptyHoriz ω 0 y = false := by rfl

theorem cs6vEmptyVert_succ (ω : S6VCoinEnv) (x y : ℕ) : cs6vEmptyVert ω x (y + 1) =
    (cs6vVertexStep (ω (x, y)) (cs6vEmptyVert ω x y) (cs6vEmptyHoriz ω x y)).1 := by rfl

theorem cs6vEmptyHoriz_succ (ω : S6VCoinEnv) (x y : ℕ) : cs6vEmptyHoriz ω (x + 1) y =
    (cs6vVertexStep (ω (x, y)) (cs6vEmptyVert ω x y) (cs6vEmptyHoriz ω x y)).2 := by rfl

/-- Vertical edge occupancy of the step-initial-data S6V model (`botBdry = false`,
`leftBdry = true`). -/
def s6vStepVert (ω : S6VCoinEnv) : ℕ → ℕ → Bool :=
  s6vVertEdge (fun _ ↦ false) (fun _ ↦ true) ω

/-- Definitional expansion of `s6vStepVert`. -/
theorem s6vStepVert_def (ω : S6VCoinEnv) :
    s6vStepVert ω = s6vVertEdge (fun _ ↦ false) (fun _ ↦ true) ω := by rfl

/-- Horizontal edge occupancy of the step-initial-data S6V model (`botBdry = false`,
`leftBdry = true`). -/
def s6vStepHoriz (ω : S6VCoinEnv) : ℕ → ℕ → Bool :=
  s6vHorizEdge (fun _ ↦ false) (fun _ ↦ true) ω

/-- Definitional expansion of `s6vStepHoriz`. -/
theorem s6vStepHoriz_def (ω : S6VCoinEnv) :
    s6vStepHoriz ω = s6vHorizEdge (fun _ ↦ false) (fun _ ↦ true) ω := by rfl

@[simp, grind =] theorem s6vStepVert_zero (ω : S6VCoinEnv) (x : ℕ) :
    s6vStepVert ω x 0 = false := by rfl

@[simp, grind =] theorem s6vStepHoriz_zero (ω : S6VCoinEnv) (y : ℕ) :
    s6vStepHoriz ω 0 y = true := by rfl

@[simp, grind =] theorem s6vStepVert_succ (ω : S6VCoinEnv) (x y : ℕ) :
    s6vStepVert ω x (y + 1) =
      (s6vVertexStep (ω (x, y)) (s6vStepVert ω x y) (s6vStepHoriz ω x y)).1 := by rfl

@[simp, grind =] theorem s6vStepHoriz_succ (ω : S6VCoinEnv) (x y : ℕ) :
    s6vStepHoriz ω (x + 1) y =
      (s6vVertexStep (ω (x, y)) (s6vStepVert ω x y) (s6vStepHoriz ω x y)).2 := by rfl

/-- Pathwise vertical edge equality between empty-boundary CS6V and step-initial-data S6V. -/
@[simp, grind =] theorem cs6vEmptyVert_eq_s6vStepVert (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vEmptyVert ω x y = s6vStepVert ω x y :=
  (cs6vEdge_not_leftBdry_eq (fun _ ↦ false) (fun _ ↦ true) ω x y).1

/-- Pathwise horizontal edge complementation between empty-boundary CS6V and step-initial-data
S6V. -/
@[simp, grind =] theorem cs6vEmptyHoriz_eq_not_s6vStepHoriz (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vEmptyHoriz ω x y = !(s6vStepHoriz ω x y) :=
  (cs6vEdge_not_leftBdry_eq (fun _ ↦ false) (fun _ ↦ true) ω x y).2

private theorem cs6vEdge_congr_aux (botBdry leftBdry : ℕ → Bool) :
    ∀ n x y : ℕ, x + y = n →
      (∀ {ω₁ ω₂ : S6VCoinEnv},
        (∀ p ∈ Finset.range (x + 1) ×ˢ Finset.range y, ω₁ p = ω₂ p) →
        cs6vVertEdge botBdry leftBdry ω₁ x y = cs6vVertEdge botBdry leftBdry ω₂ x y) ∧
      (∀ {ω₁ ω₂ : S6VCoinEnv},
        (∀ p ∈ Finset.range x ×ˢ Finset.range (y + 1), ω₁ p = ω₂ p) →
        cs6vHorizEdge botBdry leftBdry ω₁ x y = cs6vHorizEdge botBdry leftBdry ω₂ x y) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hxy; subst hxy; constructor
    · intro ω₁ ω₂ hω; cases y with
      | zero => rfl
      | succ y =>
        obtain ⟨ihv, ihh⟩ := ih (x + y) (by omega) x y rfl
        have hc := hω (x, y) (mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩)
        have hv := ihv fun p hp ↦ hω p <| by simp only [mem_product, mem_range] at hp ⊢; omega
        have hh := ihh fun p hp ↦ hω p <| by simp only [mem_product, mem_range] at hp ⊢; omega
        rw [cs6vVertEdge_succ, cs6vVertEdge_succ, hc, hv, hh]
    · intro ω₁ ω₂ hω; cases x with
      | zero => rfl
      | succ x =>
        obtain ⟨ihv, ihh⟩ := ih (x + y) (by omega) x y rfl
        have hc := hω (x, y) (mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩)
        have hv := ihv fun p hp ↦ hω p <| by simp only [mem_product, mem_range] at hp ⊢; omega
        have hh := ihh fun p hp ↦ hω p <| by simp only [mem_product, mem_range] at hp ⊢; omega
        rw [cs6vHorizEdge_succ, cs6vHorizEdge_succ, hc, hv, hh]

/-- `cs6vVertEdge botBdry leftBdry ω x y` depends only on the coins in
`Finset.range (x + 1) ×ˢ Finset.range y`. -/
theorem cs6vVertEdge_congr {botBdry leftBdry : ℕ → Bool} {ω₁ ω₂ : S6VCoinEnv} {x y : ℕ}
    (h : ∀ p ∈ Finset.range (x + 1) ×ˢ Finset.range y, ω₁ p = ω₂ p) :
    cs6vVertEdge botBdry leftBdry ω₁ x y = cs6vVertEdge botBdry leftBdry ω₂ x y :=
  (cs6vEdge_congr_aux botBdry leftBdry (x + y) x y rfl).1 h

/-- `cs6vHorizEdge botBdry leftBdry ω x y` depends only on the coins in
`Finset.range x ×ˢ Finset.range (y + 1)`. -/
theorem cs6vHorizEdge_congr {botBdry leftBdry : ℕ → Bool} {ω₁ ω₂ : S6VCoinEnv} {x y : ℕ}
    (h : ∀ p ∈ Finset.range x ×ˢ Finset.range (y + 1), ω₁ p = ω₂ p) :
    cs6vHorizEdge botBdry leftBdry ω₁ x y = cs6vHorizEdge botBdry leftBdry ω₂ x y :=
  (cs6vEdge_congr_aux botBdry leftBdry (x + y) x y rfl).2 h

/-- `s6vVertEdge botBdry leftBdry ω x y` depends only on the coins in
`Finset.range (x + 1) ×ˢ Finset.range y`. -/
theorem s6vVertEdge_congr {botBdry leftBdry : ℕ → Bool} {ω₁ ω₂ : S6VCoinEnv} {x y : ℕ}
    (h : ∀ p ∈ Finset.range (x + 1) ×ˢ Finset.range y, ω₁ p = ω₂ p) :
    s6vVertEdge botBdry leftBdry ω₁ x y = s6vVertEdge botBdry leftBdry ω₂ x y := by
  rw [← (cs6vEdge_not_leftBdry_eq botBdry leftBdry ω₁ x y).1,
    ← (cs6vEdge_not_leftBdry_eq botBdry leftBdry ω₂ x y).1]
  exact cs6vVertEdge_congr h

/-- `s6vHorizEdge botBdry leftBdry ω x y` depends only on the coins in
`Finset.range x ×ˢ Finset.range (y + 1)`. -/
theorem s6vHorizEdge_congr {botBdry leftBdry : ℕ → Bool} {ω₁ ω₂ : S6VCoinEnv} {x y : ℕ}
    (h : ∀ p ∈ Finset.range x ×ˢ Finset.range (y + 1), ω₁ p = ω₂ p) :
    s6vHorizEdge botBdry leftBdry ω₁ x y = s6vHorizEdge botBdry leftBdry ω₂ x y := by
  have heq := cs6vHorizEdge_congr (botBdry := botBdry) (leftBdry := fun j ↦ !(leftBdry j)) h
  rw [(cs6vEdge_not_leftBdry_eq botBdry leftBdry ω₁ x y).2,
    (cs6vEdge_not_leftBdry_eq botBdry leftBdry ω₂ x y).2, Bool.not_inj_iff] at heq
  exact heq

private theorem measurable_of_finset_congr {α : Type*} [MeasurableSpace α]
    (S : Finset (ℕ × ℕ)) (f : S6VCoinEnv → α)
    (hf : ∀ {ω₁ ω₂ : S6VCoinEnv}, (∀ p ∈ S, ω₁ p = ω₂ p) → f ω₁ = f ω₂) : Measurable f := by
  let extCfg : (S → Bool × Bool) → S6VCoinEnv :=
    fun g p ↦ if hp : p ∈ S then g ⟨p, hp⟩ else (false, false)
  have heq : f = (fun g : S → Bool × Bool ↦ f (extCfg g)) ∘
      (fun (ω : S6VCoinEnv) (p : S) ↦ ω p.1) := by
    funext ω; exact hf fun p hp ↦ by simp [extCfg, hp]
  rw [heq]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun p ↦ measurable_pi_apply p.1)

/-- Every CS6V vertical edge observable is measurable on `S6VCoinEnv`. -/
theorem measurable_cs6vVertEdge (botBdry leftBdry : ℕ → Bool) (x y : ℕ) :
    Measurable (fun ω ↦ cs6vVertEdge botBdry leftBdry ω x y) :=
  measurable_of_finset_congr (Finset.range (x + 1) ×ˢ Finset.range y) _ cs6vVertEdge_congr

/-- Every CS6V horizontal edge observable is measurable on `S6VCoinEnv`. -/
theorem measurable_cs6vHorizEdge (botBdry leftBdry : ℕ → Bool) (x y : ℕ) :
    Measurable (fun ω ↦ cs6vHorizEdge botBdry leftBdry ω x y) :=
  measurable_of_finset_congr (Finset.range x ×ˢ Finset.range (y + 1)) _ cs6vHorizEdge_congr

theorem measurable_cs6vEdges (botBdry leftBdry : ℕ → Bool) (x y : ℕ) :
    Measurable (fun ω ↦ cs6vEdges botBdry leftBdry ω x y) :=
  (measurable_cs6vVertEdge botBdry leftBdry x (y + 1)).prodMk
    (measurable_cs6vHorizEdge botBdry leftBdry (x + 1) y)

theorem measurable_s6vStepVert (x y : ℕ) : Measurable (fun ω ↦ s6vStepVert ω x y) :=
  measurable_of_finset_congr (Finset.range (x + 1) ×ˢ Finset.range y) _ s6vVertEdge_congr

theorem measurable_s6vStepHoriz (x y : ℕ) : Measurable (fun ω ↦ s6vStepHoriz ω x y) :=
  measurable_of_finset_congr (Finset.range x ×ˢ Finset.range (y + 1)) _ s6vHorizEdge_congr

end QuadrantEvolution

/-! ### 2. Sequential Anti-Diagonal Tiling Order and Conditional Markov Law -/

section SequentialTiling

/-- Successor step in the anti-diagonal enumeration `(0, 0), (1, 0), (0, 1), (2, 0), (1, 1),
(0, 2), ...` of `ℕ × ℕ`. -/
def s6vSeqNext (p : ℕ × ℕ) : ℕ × ℕ :=
  match p.1 with
  | 0 => (p.2 + 1, 0)
  | i + 1 => (i, p.2 + 1)

/-- Definitional expansion of `s6vSeqNext`. -/
theorem s6vSeqNext_def (p : ℕ × ℕ) :
    s6vSeqNext p = match p.1 with | 0 => (p.2 + 1, 0) | i + 1 => (i, p.2 + 1) := by rfl

private def s6vSeqFun : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => s6vSeqNext (s6vSeqFun t)

private def s6vSeqIdx (p : ℕ × ℕ) : ℕ :=
  (p.1 + p.2) * (p.1 + p.2 + 1) / 2 + p.2

private theorem s6vSeqIdx_next (p : ℕ × ℕ) :
    s6vSeqIdx (s6vSeqNext p) = s6vSeqIdx p + 1 := by
  rcases p with ⟨x, y⟩; cases x with
  | zero =>
    simp only [s6vSeqNext, s6vSeqIdx, zero_add, add_zero]
    rw [show (y + 1) * (y + 2) = y * (y + 1) + 2 * (y + 1) by ring,
      Nat.add_mul_div_left _ _ (by omega)]
    omega
  | succ x =>
    simp only [s6vSeqNext, s6vSeqIdx, show x + (y + 1) = x + 1 + y by omega]; omega

private theorem s6vSeqIdx_s6vSeqFun (t : ℕ) : s6vSeqIdx (s6vSeqFun t) = t := by
  induction t with | zero => rfl | succ t ih => rw [s6vSeqFun, s6vSeqIdx_next, ih]

private theorem s6vSeqFun_s6vSeqIdx (p : ℕ × ℕ) : s6vSeqFun (s6vSeqIdx p) = p := by
  suffices ∀ d x y, x + y = d → s6vSeqFun (s6vSeqIdx (x, y)) = (x, y) from
    this (p.1 + p.2) p.1 p.2 rfl
  intro d; induction d with
  | zero => intro x y hxy; obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by omega, by omega⟩; rfl
  | succ d ihd =>
    intro x y; induction y generalizing x with
    | zero =>
      intro hxy; obtain rfl : x = d + 1 := by omega
      have hidx : s6vSeqIdx (d + 1, 0) = s6vSeqIdx (0, d) + 1 := s6vSeqIdx_next (0, d)
      rw [hidx, s6vSeqFun, ihd 0 d (by omega), s6vSeqNext]
    | succ y ihy =>
      intro hxy
      have hidx : s6vSeqIdx (x, y + 1) = s6vSeqIdx (x + 1, y) + 1 := s6vSeqIdx_next (x + 1, y)
      rw [hidx, s6vSeqFun, ihy (x + 1) (by omega), s6vSeqNext]

/-- Sequential anti-diagonal tiling bijection `ℕ ≃ ℕ × ℕ` enumerating `0`-indexed first-quadrant
vertices as `(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), ...` (corresponding to
`(1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (1, 3), ...` in `ℤ_{≥ 1}²`). -/
def s6vSeqOrder : ℕ ≃ ℕ × ℕ where
  toFun := s6vSeqFun
  invFun := s6vSeqIdx
  left_inv := s6vSeqIdx_s6vSeqFun
  right_inv := s6vSeqFun_s6vSeqIdx

@[simp, grind =] theorem s6vSeqOrder_zero : s6vSeqOrder 0 = (0, 0) := by rfl

@[simp, grind =] theorem s6vSeqOrder_one : s6vSeqOrder 1 = (1, 0) := by rfl

@[simp, grind =] theorem s6vSeqOrder_two : s6vSeqOrder 2 = (0, 1) := by rfl

theorem s6vSeqOrder_succ (t : ℕ) : s6vSeqOrder (t + 1) = s6vSeqNext (s6vSeqOrder t) := by rfl

theorem s6vSeqOrder_symm_apply (p : ℕ × ℕ) :
    s6vSeqOrder.symm p = (p.1 + p.2) * (p.1 + p.2 + 1) / 2 + p.2 := by rfl

@[simp, grind =] theorem s6vSeqOrder_symm_zero : s6vSeqOrder.symm (0, 0) = 0 := by rfl

/-- The anti-diagonal coordinate sum `t ↦ (s6vSeqOrder t).1 + (s6vSeqOrder t).2` is
nondecreasing. -/
theorem s6vSeqOrder_add_mono : Monotone (fun t ↦ (s6vSeqOrder t).1 + (s6vSeqOrder t).2) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [s6vSeqOrder_succ]; rcases s6vSeqOrder t with ⟨x, y⟩; cases x <;> dsimp [s6vSeqNext] <;> omega

/-- Any lattice site with strictly smaller coordinate sum precedes in `s6vSeqOrder`. -/
theorem s6vSeqOrder_symm_lt_of_add_lt {p q : ℕ × ℕ} (h : p.1 + p.2 < q.1 + q.2) :
    s6vSeqOrder.symm p < s6vSeqOrder.symm q := by
  by_contra hge
  have hle := s6vSeqOrder_add_mono (Nat.le_of_not_lt hge)
  simp only [Equiv.apply_symm_apply] at hle; omega

/-- Incoming `(bottom, left)` edge pair entering vertex `s6vSeqOrder t` at sequential step `t` in
the CS6V model with boundary `(botBdry, leftBdry)`. -/
def cs6vSeqInputs (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (t : ℕ) : Bool × Bool :=
  (cs6vVertEdge botBdry leftBdry ω (s6vSeqOrder t).1 (s6vSeqOrder t).2,
    cs6vHorizEdge botBdry leftBdry ω (s6vSeqOrder t).1 (s6vSeqOrder t).2)

/-- Definitional expansion of `cs6vSeqInputs`. -/
theorem cs6vSeqInputs_def (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (t : ℕ) :
    cs6vSeqInputs botBdry leftBdry ω t =
      (cs6vVertEdge botBdry leftBdry ω (s6vSeqOrder t).1 (s6vSeqOrder t).2,
        cs6vHorizEdge botBdry leftBdry ω (s6vSeqOrder t).1 (s6vSeqOrder t).2) := by rfl

/-- Incoming `(south, west)` edge pair entering vertex `s6vSeqOrder t` at sequential step `t` in
the step-initial-data S6V model. -/
def s6vStepSeqInputs (ω : S6VCoinEnv) (t : ℕ) : Bool × Bool :=
  (s6vStepVert ω (s6vSeqOrder t).1 (s6vSeqOrder t).2,
    s6vStepHoriz ω (s6vSeqOrder t).1 (s6vSeqOrder t).2)

/-- Definitional expansion of `s6vStepSeqInputs`. -/
theorem s6vStepSeqInputs_def (ω : S6VCoinEnv) (t : ℕ) :
    s6vStepSeqInputs ω t =
      (s6vStepVert ω (s6vSeqOrder t).1 (s6vSeqOrder t).2,
        s6vStepHoriz ω (s6vSeqOrder t).1 (s6vSeqOrder t).2) := by rfl

/-- Causal locality of CS6V sequential tiling: the inputs entering `s6vSeqOrder t` depend only on
the coins at strictly earlier steps `{s6vSeqOrder s | s < t}`. -/
theorem cs6vSeqInputs_congr {botBdry leftBdry : ℕ → Bool} {ω₁ ω₂ : S6VCoinEnv} {t : ℕ}
    (h : ∀ s < t, ω₁ (s6vSeqOrder s) = ω₂ (s6vSeqOrder s)) :
    cs6vSeqInputs botBdry leftBdry ω₁ t = cs6vSeqInputs botBdry leftBdry ω₂ t := by
  have hlt : ∀ p : ℕ × ℕ, p.1 + p.2 < (s6vSeqOrder t).1 + (s6vSeqOrder t).2 → ω₁ p = ω₂ p := by
    intro p hp
    have hs : s6vSeqOrder.symm p < t := by simpa using s6vSeqOrder_symm_lt_of_add_lt hp
    simpa using h (s6vSeqOrder.symm p) hs
  refine Prod.ext (cs6vVertEdge_congr fun p hp ↦ ?_) (cs6vHorizEdge_congr fun p hp ↦ ?_) <;>
    (simp only [mem_product, mem_range] at hp; exact hlt p (by omega))

/-- Causal locality of S6V sequential tiling: the inputs entering `s6vSeqOrder t` depend only on
the coins at strictly earlier steps `{s6vSeqOrder s | s < t}`. -/
theorem s6vStepSeqInputs_congr {ω₁ ω₂ : S6VCoinEnv} {t : ℕ}
    (h : ∀ s < t, ω₁ (s6vSeqOrder s) = ω₂ (s6vSeqOrder s)) :
    s6vStepSeqInputs ω₁ t = s6vStepSeqInputs ω₂ t := by
  have hc := cs6vSeqInputs_congr (botBdry := fun _ ↦ false) (leftBdry := fun _ ↦ false) h
  simp only [cs6vSeqInputs_def, ← cs6vEmptyVert_def, ← cs6vEmptyHoriz_def,
    cs6vEmptyVert_eq_s6vStepVert, cs6vEmptyHoriz_eq_not_s6vStepHoriz, Prod.mk.injEq,
    Bool.not_inj_iff] at hc
  exact Prod.ext hc.1 hc.2

/-- Finite coin history `(ω (s6vSeqOrder 0), ..., ω (s6vSeqOrder (t - 1)))` before sequential step
`t`. -/
def s6vSeqHistory (t : ℕ) (ω : S6VCoinEnv) : Fin t → Bool × Bool :=
  fun s ↦ ω (s6vSeqOrder s.1)

/-- Definitional expansion of `s6vSeqHistory`. -/
theorem s6vSeqHistory_def (t : ℕ) (ω : S6VCoinEnv) :
    s6vSeqHistory t ω = fun s : Fin t ↦ ω (s6vSeqOrder s.1) := by rfl

@[simp, grind =] theorem s6vSeqHistory_apply (t : ℕ) (ω : S6VCoinEnv) (s : Fin t) :
    s6vSeqHistory t ω s = ω (s6vSeqOrder s.1) := by rfl

theorem measurable_s6vSeqHistory (t : ℕ) : Measurable (s6vSeqHistory t) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply (s6vSeqOrder s.1)

/-- Deterministic map extracting the CS6V inputs at step `t` purely from the prior coin history
`Fin t → Bool × Bool`. -/
def cs6vSeqInputsOfHistory (botBdry leftBdry : ℕ → Bool) (t : ℕ)
    (hist : Fin t → Bool × Bool) : Bool × Bool :=
  cs6vSeqInputs botBdry leftBdry
    (fun p ↦
      if hp : s6vSeqOrder.symm p < t then hist ⟨s6vSeqOrder.symm p, hp⟩ else (false, false))
    t

@[simp] theorem cs6vSeqInputsOfHistory_s6vSeqHistory (botBdry leftBdry : ℕ → Bool) (t : ℕ)
    (ω : S6VCoinEnv) :
    cs6vSeqInputsOfHistory botBdry leftBdry t (s6vSeqHistory t ω) =
      cs6vSeqInputs botBdry leftBdry ω t :=
  cs6vSeqInputs_congr fun _ hs ↦ by simp [hs]

/-- Deterministic map extracting the step-initial-data S6V inputs at step `t` purely from the
prior coin history `Fin t → Bool × Bool`. -/
def s6vStepSeqInputsOfHistory (t : ℕ) (hist : Fin t → Bool × Bool) : Bool × Bool :=
  s6vStepSeqInputs
    (fun p ↦
      if hp : s6vSeqOrder.symm p < t then hist ⟨s6vSeqOrder.symm p, hp⟩ else (false, false))
    t

@[simp] theorem s6vStepSeqInputsOfHistory_s6vSeqHistory (t : ℕ) (ω : S6VCoinEnv) :
    s6vStepSeqInputsOfHistory t (s6vSeqHistory t ω) = s6vStepSeqInputs ω t :=
  s6vStepSeqInputs_congr fun _ hs ↦ by simp [hs]

/-- Under `s6vMeasure b₁ b₂`, the sequential coins `t ↦ ω (s6vSeqOrder t)` are mutually
independent. -/
theorem iIndepFun_s6vSeqOrder_s6vMeasure (b₁ b₂ : ℕ → ℕ → ℝ) :
    iIndepFun (fun (t : ℕ) (ω : S6VCoinEnv) ↦ ω (s6vSeqOrder t)) (s6vMeasure b₁ b₂) :=
  (iIndepFun_eval_s6vMeasure b₁ b₂).precomp s6vSeqOrder.injective

/-- Under `s6vMeasure b₁ b₂`, the coin `ω ↦ ω (s6vSeqOrder t)` at step `t` is independent of the
entire prior coin history `s6vSeqHistory t`. -/
theorem indepFun_s6vSeqHistory_coin (b₁ b₂ : ℕ → ℕ → ℝ) (t : ℕ) :
    IndepFun (s6vSeqHistory t) (fun ω : S6VCoinEnv ↦ ω (s6vSeqOrder t)) (s6vMeasure b₁ b₂) :=
  (iIndepFun_s6vSeqOrder_s6vMeasure b₁ b₂).indepFun_prefix
    (fun s ↦ measurable_pi_apply (s6vSeqOrder s)) t

/-- Under `s6vMeasure b₁ b₂`, the coin at `s6vSeqOrder t` is independent of the pair consisting of
the prior coin history and the incoming CS6V edges at `s6vSeqOrder t`. -/
theorem indepFun_cs6vSeqHistory_inputs_coin (b₁ b₂ : ℕ → ℕ → ℝ) (botBdry leftBdry : ℕ → Bool)
    (t : ℕ) :
    IndepFun (fun ω : S6VCoinEnv ↦ (s6vSeqHistory t ω, cs6vSeqInputs botBdry leftBdry ω t))
      (fun ω : S6VCoinEnv ↦ ω (s6vSeqOrder t)) (s6vMeasure b₁ b₂) := by
  have heq : (fun ω : S6VCoinEnv ↦ (s6vSeqHistory t ω, cs6vSeqInputs botBdry leftBdry ω t)) =
      (fun hist ↦ (hist, cs6vSeqInputsOfHistory botBdry leftBdry t hist)) ∘ s6vSeqHistory t := by
    funext ω; simp
  rw [heq]
  exact (indepFun_s6vSeqHistory_coin b₁ b₂ t).comp (measurable_of_countable _) measurable_id

private theorem s6vMeasure_real_seq_factor (b₁ b₂ : ℕ → ℕ → ℝ) (t : ℕ)
    (S₁ : Set (Fin t → Bool × Bool)) (S₂ : Set (Bool × Bool)) :
    (s6vMeasure b₁ b₂).real ((s6vSeqHistory t ⁻¹' S₁) ∩
        ((fun ω : S6VCoinEnv ↦ ω (s6vSeqOrder t)) ⁻¹' S₂)) =
      (s6vMeasure b₁ b₂).real (s6vSeqHistory t ⁻¹' S₁) *
        (s6vSiteMeasure (b₁ (s6vSeqOrder t).1 (s6vSeqOrder t).2)
          (b₂ (s6vSeqOrder t).1 (s6vSeqOrder t).2)).real S₂ := by
  have hind := (indepFun_s6vSeqHistory_coin b₁ b₂ t).measure_inter_preimage_eq_mul S₁ S₂
    (MeasurableSet.of_discrete (s := S₁)) (MeasurableSet.of_discrete (s := S₂))
  rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def,
    ← Measure.map_apply (measurable_pi_apply (s6vSeqOrder t))
      (MeasurableSet.of_discrete (s := S₂)),
    map_eval_s6vMeasure, ← measureReal_def]

/-- Sequential Markov tiling law for CS6V: for any history event `E : Set (Fin t → Bool × Bool)`,
input pair `(iv, ih)`, and output pair `(ov, oh)` at `p = s6vSeqOrder t`, the joint probability
factors as the history-input probability times `cs6vVertexWeight (b₁ p.1 p.2) (b₂ p.1 p.2) iv ih
ov oh`. -/
theorem s6vMeasure_real_seq_cs6vStep {b₁ b₂ : ℕ → ℕ → ℝ} (hb : IsS6VWeightField b₁ b₂)
    (botBdry leftBdry : ℕ → Bool) (t : ℕ) (E : Set (Fin t → Bool × Bool))
    (iv ih ov oh : Bool) :
    (s6vMeasure b₁ b₂).real
        {ω | s6vSeqHistory t ω ∈ E ∧ cs6vSeqInputs botBdry leftBdry ω t = (iv, ih) ∧
          cs6vEdges botBdry leftBdry ω (s6vSeqOrder t).1 (s6vSeqOrder t).2 = (ov, oh)} =
      (s6vMeasure b₁ b₂).real
        {ω | s6vSeqHistory t ω ∈ E ∧ cs6vSeqInputs botBdry leftBdry ω t = (iv, ih)} *
        cs6vVertexWeight (b₁ (s6vSeqOrder t).1 (s6vSeqOrder t).2)
          (b₂ (s6vSeqOrder t).1 (s6vSeqOrder t).2) iv ih ov oh := by
  set p := s6vSeqOrder t
  let S₁ : Set (Fin t → Bool × Bool) :=
    {h | h ∈ E ∧ cs6vSeqInputsOfHistory botBdry leftBdry t h = (iv, ih)}
  let S₂ : Set (Bool × Bool) := {c | cs6vVertexStep c iv ih = (ov, oh)}
  have hA : {ω : S6VCoinEnv | s6vSeqHistory t ω ∈ E ∧
      cs6vSeqInputs botBdry leftBdry ω t = (iv, ih)} = s6vSeqHistory t ⁻¹' S₁ := by
    ext ω; simp [S₁]
  have hinter : {ω : S6VCoinEnv | s6vSeqHistory t ω ∈ E ∧
      cs6vSeqInputs botBdry leftBdry ω t = (iv, ih) ∧
      cs6vEdges botBdry leftBdry ω p.1 p.2 = (ov, oh)} =
      (s6vSeqHistory t ⁻¹' S₁) ∩ ((fun ω : S6VCoinEnv ↦ ω p) ⁻¹' S₂) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, S₁, S₂,
      cs6vSeqInputsOfHistory_s6vSeqHistory, cs6vEdges_eq_vertexStep, cs6vSeqInputs_def,
      Prod.mk.injEq]
    exact ⟨fun ⟨hE, ⟨h1, h2⟩, ho⟩ ↦ ⟨⟨hE, h1, h2⟩, by rwa [← h1, ← h2]⟩,
      fun ⟨⟨hE, h1, h2⟩, ho⟩ ↦ ⟨hE, ⟨h1, h2⟩, by rwa [h1, h2]⟩⟩
  rw [hinter, s6vMeasure_real_seq_factor, ← hA,
    s6vSiteMeasure_real_cs6vVertexStep_eq (hb.mem_Icc_left p.1 p.2) (hb.mem_Icc_right p.1 p.2)]

/-- Sequential Markov tiling law for step-initial-data S6V: for any history event
`E : Set (Fin t → Bool × Bool)`, input pair `(sv, sh)`, and output pair `(ov, oh)` at
`p = s6vSeqOrder t`, the joint probability factors as the history-input probability times
`s6vVertexWeight (b₁ p.1 p.2) (b₂ p.1 p.2) sv sh ov oh`. -/
theorem s6vMeasure_real_seq_s6vStep {b₁ b₂ : ℕ → ℕ → ℝ} (hb : IsS6VWeightField b₁ b₂)
    (t : ℕ) (E : Set (Fin t → Bool × Bool)) (sv sh ov oh : Bool) :
    (s6vMeasure b₁ b₂).real
        {ω | s6vSeqHistory t ω ∈ E ∧ s6vStepSeqInputs ω t = (sv, sh) ∧
          (s6vStepVert ω (s6vSeqOrder t).1 ((s6vSeqOrder t).2 + 1),
            s6vStepHoriz ω ((s6vSeqOrder t).1 + 1) (s6vSeqOrder t).2) = (ov, oh)} =
      (s6vMeasure b₁ b₂).real
        {ω | s6vSeqHistory t ω ∈ E ∧ s6vStepSeqInputs ω t = (sv, sh)} *
        s6vVertexWeight (b₁ (s6vSeqOrder t).1 (s6vSeqOrder t).2)
          (b₂ (s6vSeqOrder t).1 (s6vSeqOrder t).2) sv sh ov oh := by
  set p := s6vSeqOrder t
  let S₁ : Set (Fin t → Bool × Bool) := {h | h ∈ E ∧ s6vStepSeqInputsOfHistory t h = (sv, sh)}
  let S₂ : Set (Bool × Bool) := {c | s6vVertexStep c sv sh = (ov, oh)}
  have hA : {ω : S6VCoinEnv | s6vSeqHistory t ω ∈ E ∧ s6vStepSeqInputs ω t = (sv, sh)} =
      s6vSeqHistory t ⁻¹' S₁ := by ext ω; simp [S₁]
  have hinter : {ω : S6VCoinEnv | s6vSeqHistory t ω ∈ E ∧ s6vStepSeqInputs ω t = (sv, sh) ∧
      (s6vStepVert ω p.1 (p.2 + 1), s6vStepHoriz ω (p.1 + 1) p.2) = (ov, oh)} =
      (s6vSeqHistory t ⁻¹' S₁) ∩ ((fun ω : S6VCoinEnv ↦ ω p) ⁻¹' S₂) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, S₁, S₂,
      s6vStepSeqInputsOfHistory_s6vSeqHistory, s6vStepVert_succ, s6vStepHoriz_succ,
      s6vStepSeqInputs_def, Prod.mk.injEq]
    exact ⟨fun ⟨hE, ⟨h1, h2⟩, ho1, ho2⟩ ↦
        ⟨⟨hE, h1, h2⟩, Prod.ext (by rwa [← h1, ← h2]) (by rwa [← h1, ← h2])⟩,
      fun ⟨⟨hE, h1, h2⟩, ho⟩ ↦
        ⟨hE, ⟨h1, h2⟩, by rw [h1, h2, ho], by rw [h1, h2, ho]⟩⟩
  rw [hinter, s6vMeasure_real_seq_factor, ← hA,
    s6vSiteMeasure_real_s6vVertexStep_eq (hb.mem_Icc_left p.1 p.2) (hb.mem_Icc_right p.1 p.2)]

end SequentialTiling

/-! ### 3. Height Functions, Conservation Laws, Complementation, and Lipschitz Bounds -/

section HeightFunctions

/-- General-boundary CS6V height function at `(x, y) ∈ ℕ × ℕ`: number of lines entering `[1, x] ×
[1, y]` across the left boundary plus number of lines exiting across the top boundary. -/
def cs6vBdryHeight (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) : ℕ :=
  ∑ j ∈ Finset.range y, (leftBdry j).toNat +
    ∑ i ∈ Finset.range x, (cs6vVertEdge botBdry leftBdry ω i y).toNat

/-- Definitional expansion of `cs6vBdryHeight`. -/
theorem cs6vBdryHeight_def (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vBdryHeight botBdry leftBdry ω x y =
      ∑ j ∈ Finset.range y, (leftBdry j).toNat +
        ∑ i ∈ Finset.range x, (cs6vVertEdge botBdry leftBdry ω i y).toNat := by rfl

@[simp] theorem cs6vBdryHeight_zero_left (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (y : ℕ) :
    cs6vBdryHeight botBdry leftBdry ω 0 y = ∑ j ∈ Finset.range y, (leftBdry j).toNat := by
  simp [cs6vBdryHeight_def]

@[simp] theorem cs6vBdryHeight_zero_right (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x : ℕ) :
    cs6vBdryHeight botBdry leftBdry ω x 0 = ∑ i ∈ Finset.range x, (botBdry i).toNat := by
  simp [cs6vBdryHeight_def]

theorem cs6vBdryHeight_succ_left (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vBdryHeight botBdry leftBdry ω (x + 1) y =
      cs6vBdryHeight botBdry leftBdry ω x y + (cs6vVertEdge botBdry leftBdry ω x y).toNat := by
  rw [cs6vBdryHeight_def, cs6vBdryHeight_def, Finset.sum_range_succ, Nat.add_assoc]

private theorem cs6vRow_conservation (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) :
    (∑ i ∈ Finset.range x, (cs6vVertEdge botBdry leftBdry ω i (y + 1)).toNat) +
        (leftBdry y).toNat =
      (∑ i ∈ Finset.range x, (cs6vVertEdge botBdry leftBdry ω i y).toNat) +
        (cs6vHorizEdge botBdry leftBdry ω x y).toNat := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hstep := cs6vVertexStep_toNat_add (ω (x, y))
      (cs6vVertEdge botBdry leftBdry ω x y) (cs6vHorizEdge botBdry leftBdry ω x y)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, cs6vVertEdge_succ, cs6vHorizEdge_succ]
    omega

theorem cs6vBdryHeight_succ_right (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vBdryHeight botBdry leftBdry ω x (y + 1) =
      cs6vBdryHeight botBdry leftBdry ω x y + (cs6vHorizEdge botBdry leftBdry ω x y).toNat := by
  have hrow := cs6vRow_conservation botBdry leftBdry ω x y
  rw [cs6vBdryHeight_def, cs6vBdryHeight_def, Finset.sum_range_succ]; omega

/-- Rectangle flux conservation for `cs6vBdryHeight`: left boundary inflow plus top boundary
outflow equals bottom boundary inflow plus right boundary outflow on `[1, x] × [1, y]`. -/
theorem cs6vBdryHeight_eq_sum_bot_add_horiz (botBdry leftBdry : ℕ → Bool) (ω : S6VCoinEnv)
    (x y : ℕ) :
    cs6vBdryHeight botBdry leftBdry ω x y =
      ∑ i ∈ Finset.range x, (botBdry i).toNat +
        ∑ j ∈ Finset.range y, (cs6vHorizEdge botBdry leftBdry ω x j).toNat := by
  induction y with
  | zero => simp
  | succ y ih => rw [cs6vBdryHeight_succ_right, ih, Finset.sum_range_succ, Nat.add_assoc]

/-- Locality of `cs6vBdryHeight` on the `x × y` vertex box `Finset.range x ×ˢ Finset.range y`. -/
theorem cs6vBdryHeight_congr {botBdry leftBdry : ℕ → Bool} {ω₁ ω₂ : S6VCoinEnv} {x y : ℕ}
    (h : ∀ p ∈ Finset.range x ×ˢ Finset.range y, ω₁ p = ω₂ p) :
    cs6vBdryHeight botBdry leftBdry ω₁ x y = cs6vBdryHeight botBdry leftBdry ω₂ x y := by
  rw [cs6vBdryHeight_def, cs6vBdryHeight_def]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ congrArg Bool.toNat (cs6vVertEdge_congr fun p hp ↦ ?_)
  rw [mem_range] at hi; simp only [mem_product, mem_range] at hp
  exact h p (mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hp.2⟩)

/-- Height function `H(x, y)` of the empty-boundary CS6V model at `(x, y) ∈ ℕ × ℕ`. -/
def cs6vHeight (ω : S6VCoinEnv) (x y : ℕ) : ℕ :=
  cs6vBdryHeight (fun _ ↦ false) (fun _ ↦ false) ω x y

/-- Definitional expansion of `cs6vHeight`. -/
theorem cs6vHeight_def (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vHeight ω x y = cs6vBdryHeight (fun _ ↦ false) (fun _ ↦ false) ω x y := by rfl

@[simp, grind =] theorem cs6vHeight_zero_left (ω : S6VCoinEnv) (y : ℕ) : cs6vHeight ω 0 y = 0 := by
  simp [cs6vHeight_def]

@[simp, grind =] theorem cs6vHeight_zero_right (ω : S6VCoinEnv) (x : ℕ) : cs6vHeight ω x 0 = 0 := by
  simp [cs6vHeight_def]

/-- Top-boundary vertical-edge sum representation of `cs6vHeight ω x y`. -/
theorem cs6vHeight_eq_sum_vert (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vHeight ω x y = ∑ i ∈ Finset.range x, (cs6vEmptyVert ω i y).toNat := by
  rw [cs6vHeight_def, cs6vBdryHeight_def]
  simp only [Bool.toNat_false, sum_const_zero, zero_add, cs6vEmptyVert_def]

/-- Right-boundary horizontal-edge sum representation of `cs6vHeight ω x y`. -/
theorem cs6vHeight_eq_sum_horiz (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vHeight ω x y = ∑ j ∈ Finset.range y, (cs6vEmptyHoriz ω x j).toNat := by
  rw [cs6vHeight_def, cs6vBdryHeight_eq_sum_bot_add_horiz]
  simp only [Bool.toNat_false, sum_const_zero, zero_add, cs6vEmptyHoriz_def]

/-- Horizontal unit-step increment of `cs6vHeight`. -/
theorem cs6vHeight_succ_left (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vHeight ω (x + 1) y = cs6vHeight ω x y + (cs6vEmptyVert ω x y).toNat := by
  rw [cs6vHeight_def, cs6vBdryHeight_succ_left, ← cs6vHeight_def, ← cs6vEmptyVert_def]

/-- Vertical unit-step increment of `cs6vHeight`. -/
theorem cs6vHeight_succ_right (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vHeight ω x (y + 1) = cs6vHeight ω x y + (cs6vEmptyHoriz ω x y).toNat := by
  rw [cs6vHeight_def, cs6vBdryHeight_succ_right, ← cs6vHeight_def, ← cs6vEmptyHoriz_def]

theorem cs6vHeight_mono_left (ω : S6VCoinEnv) (y : ℕ) : Monotone (fun x ↦ cs6vHeight ω x y) :=
  monotone_nat_of_le_succ fun x ↦ by rw [cs6vHeight_succ_left]; omega

theorem cs6vHeight_mono_right (ω : S6VCoinEnv) (x : ℕ) : Monotone (fun y ↦ cs6vHeight ω x y) :=
  monotone_nat_of_le_succ fun y ↦ by rw [cs6vHeight_succ_right]; omega

/-- Joint coordinate monotonicity of `cs6vHeight`. -/
theorem cs6vHeight_mono (ω : S6VCoinEnv) {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    cs6vHeight ω x₁ y₁ ≤ cs6vHeight ω x₂ y₂ :=
  (cs6vHeight_mono_left ω y₁ hx).trans (cs6vHeight_mono_right ω x₂ hy)

theorem cs6vHeight_le_left (ω : S6VCoinEnv) (x y : ℕ) : cs6vHeight ω x y ≤ x := by
  rw [cs6vHeight_eq_sum_vert]
  exact (Finset.sum_le_sum fun i _ ↦ Bool.toNat_le (cs6vEmptyVert ω i y)).trans_eq (by simp)

theorem cs6vHeight_le_right (ω : S6VCoinEnv) (x y : ℕ) : cs6vHeight ω x y ≤ y := by
  rw [cs6vHeight_eq_sum_horiz]
  exact (Finset.sum_le_sum fun j _ ↦ Bool.toNat_le (cs6vEmptyHoriz ω x j)).trans_eq (by simp)

/-- `cs6vHeight ω x y` is bounded above by `min x y` for all `x, y : ℕ`. -/
theorem cs6vHeight_le_min (ω : S6VCoinEnv) (x y : ℕ) : cs6vHeight ω x y ≤ min x y :=
  le_min (cs6vHeight_le_left ω x y) (cs6vHeight_le_right ω x y)

/-- `cs6vHeight ω x y` depends only on the coins in `Finset.range x ×ˢ Finset.range y`. -/
theorem cs6vHeight_congr {ω₁ ω₂ : S6VCoinEnv} {x y : ℕ}
    (h : ∀ p ∈ Finset.range x ×ˢ Finset.range y, ω₁ p = ω₂ p) :
    cs6vHeight ω₁ x y = cs6vHeight ω₂ x y :=
  cs6vBdryHeight_congr h

/-- `ω ↦ cs6vHeight ω x y` is measurable on `S6VCoinEnv`. -/
theorem measurable_cs6vHeight (x y : ℕ) : Measurable (fun ω ↦ cs6vHeight ω x y) :=
  measurable_of_finset_congr (Finset.range x ×ˢ Finset.range y) _ cs6vHeight_congr

private theorem abs_nat_mono_step_le (f : ℕ → ℕ)
    (hf : ∀ k, f (k + 1) = f k ∨ f (k + 1) = f k + 1) (a b : ℕ) :
    |(f a : ℤ) - f b| ≤ |(a : ℤ) - b| := by
  have hle : ∀ u d, f u ≤ f (u + d) ∧ f (u + d) ≤ f u + d := by
    intro u d; induction d with
    | zero => simp
    | succ d ih => rcases hf (u + d) with h0 | h1 <;> rw [← Nat.add_assoc] <;> omega
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨h1, h2⟩ := hle a d
    rw [abs_le, Nat.cast_add, show (a : ℤ) - ((a : ℤ) + d) = -(d : ℤ) by ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg d)]
    constructor <;> omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    obtain ⟨h1, h2⟩ := hle b d
    rw [abs_le, Nat.cast_add, show ((b : ℤ) + d) - b = (d : ℤ) by ring,
      abs_of_nonneg (Nat.cast_nonneg d)]
    constructor <;> omega

/-- Global `ℓ¹` `1`-Lipschitz bound for `cs6vHeight` on `ℕ × ℕ`. -/
theorem abs_cs6vHeight_sub_le (ω : S6VCoinEnv) (x₁ y₁ x₂ y₂ : ℕ) :
    |(cs6vHeight ω x₁ y₁ : ℤ) - cs6vHeight ω x₂ y₂| ≤ |(x₁ : ℤ) - x₂| + |(y₁ : ℤ) - y₂| := by
  have hx := abs_nat_mono_step_le (fun x ↦ cs6vHeight ω x y₁)
    (fun x ↦ by rw [cs6vHeight_succ_left]; cases cs6vEmptyVert ω x y₁ <;> simp) x₁ x₂
  have hy := abs_nat_mono_step_le (fun y ↦ cs6vHeight ω x₂ y)
    (fun y ↦ by rw [cs6vHeight_succ_right]; cases cs6vEmptyHoriz ω x₂ y <;> simp) y₁ y₂
  calc
    |(cs6vHeight ω x₁ y₁ : ℤ) - cs6vHeight ω x₂ y₂| =
        |((cs6vHeight ω x₁ y₁ : ℤ) - cs6vHeight ω x₂ y₁) +
          ((cs6vHeight ω x₂ y₁ : ℤ) - cs6vHeight ω x₂ y₂)| := by ring_nf
    _ ≤ |(cs6vHeight ω x₁ y₁ : ℤ) - cs6vHeight ω x₂ y₁| +
          |(cs6vHeight ω x₂ y₁ : ℤ) - cs6vHeight ω x₂ y₂| := abs_add_le _ _
    _ ≤ |(x₁ : ℤ) - x₂| + |(y₁ : ℤ) - y₂| := add_le_add hx hy

/-- Height function `h(x, y)` of the step-initial-data S6V model at `(x, y) ∈ ℕ × ℕ`, counting the
horizontal lines crossing `{x} × [1, y]`. -/
def s6vHeight (ω : S6VCoinEnv) (x y : ℕ) : ℕ :=
  ∑ j ∈ Finset.range y, (s6vStepHoriz ω x j).toNat

/-- Definitional expansion of `s6vHeight`. -/
theorem s6vHeight_def (ω : S6VCoinEnv) (x y : ℕ) :
    s6vHeight ω x y = ∑ j ∈ Finset.range y, (s6vStepHoriz ω x j).toNat := by rfl

@[simp, grind =] theorem s6vHeight_zero_left (ω : S6VCoinEnv) (y : ℕ) : s6vHeight ω 0 y = y := by
  simp [s6vHeight_def]

@[simp, grind =] theorem s6vHeight_zero_right (ω : S6VCoinEnv) (x : ℕ) : s6vHeight ω x 0 = 0 := by
  simp [s6vHeight_def]

/-- Vertical unit-step increment of `s6vHeight`. -/
theorem s6vHeight_succ_right (ω : S6VCoinEnv) (x y : ℕ) :
    s6vHeight ω x (y + 1) = s6vHeight ω x y + (s6vStepHoriz ω x y).toNat := by
  rw [s6vHeight_def, s6vHeight_def, Finset.sum_range_succ]

/-- Exact pathwise horizontal complementation identity `h(x, y) + H(x, y) = y`. -/
theorem s6vHeight_add_cs6vHeight (ω : S6VCoinEnv) (x y : ℕ) :
    s6vHeight ω x y + cs6vHeight ω x y = y := by
  have hbit (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
  rw [s6vHeight_def, cs6vHeight_eq_sum_horiz, ← Finset.sum_add_distrib]
  simp [hbit]

/-- `s6vHeight ω x y` never exceeds `y`. -/
theorem s6vHeight_le_right (ω : S6VCoinEnv) (x y : ℕ) : s6vHeight ω x y ≤ y := by
  have h := s6vHeight_add_cs6vHeight ω x y; omega

/-- Pathwise expression `H(x, y) = y - h(x, y)`. -/
theorem cs6vHeight_eq_sub_s6vHeight (ω : S6VCoinEnv) (x y : ℕ) :
    cs6vHeight ω x y = y - s6vHeight ω x y := by
  have h := s6vHeight_add_cs6vHeight ω x y; omega

/-- Pathwise expression `h(x, y) = y - H(x, y)`. -/
theorem s6vHeight_eq_sub_cs6vHeight (ω : S6VCoinEnv) (x y : ℕ) :
    s6vHeight ω x y = y - cs6vHeight ω x y := by
  have h := s6vHeight_add_cs6vHeight ω x y; omega

/-- Real-valued pathwise complementation `(cs6vHeight ω x y : ℝ) = y - s6vHeight ω x y`. -/
theorem cs6vHeight_cast_real_eq (ω : S6VCoinEnv) (x y : ℕ) :
    (cs6vHeight ω x y : ℝ) = (y : ℝ) - (s6vHeight ω x y : ℝ) := by
  have h : (s6vHeight ω x y : ℝ) + (cs6vHeight ω x y : ℝ) = (y : ℝ) := by
    exact_mod_cast s6vHeight_add_cs6vHeight ω x y
  linarith

/-- Real-valued pathwise complementation `(s6vHeight ω x y : ℝ) = y - cs6vHeight ω x y`. -/
theorem s6vHeight_cast_real_eq (ω : S6VCoinEnv) (x y : ℕ) :
    (s6vHeight ω x y : ℝ) = (y : ℝ) - (cs6vHeight ω x y : ℝ) := by
  linarith [cs6vHeight_cast_real_eq ω x y]

/-- Step-initial-data S6V rectangle conservation: the `y` lines entering `[1, x] × [1, y]` from
the left exit either across the right boundary (`s6vHeight ω x y`) or across the top boundary. -/
theorem eq_s6vHeight_add_sum_stepVert (ω : S6VCoinEnv) (x y : ℕ) :
    y = s6vHeight ω x y + ∑ i ∈ Finset.range x, (s6vStepVert ω i y).toNat := by
  have hvert : (∑ i ∈ Finset.range x, (s6vStepVert ω i y).toNat) = cs6vHeight ω x y := by
    rw [cs6vHeight_eq_sum_vert]; simp
  rw [hvert, s6vHeight_add_cs6vHeight]

/-- Integer horizontal unit-step decrement `(h(x + 1, y) : ℤ) = h(x, y) - (s6vStepVert ω x y)`. -/
theorem s6vHeight_succ_left_int (ω : S6VCoinEnv) (x y : ℕ) :
    (s6vHeight ω (x + 1) y : ℤ) = (s6vHeight ω x y : ℤ) - (s6vStepVert ω x y).toNat := by
  have h1 := eq_s6vHeight_add_sum_stepVert ω x y
  have h2 := eq_s6vHeight_add_sum_stepVert ω (x + 1) y
  rw [Finset.sum_range_succ] at h2; omega

theorem s6vHeight_antitone_left (ω : S6VCoinEnv) (y : ℕ) : Antitone (fun x ↦ s6vHeight ω x y) :=
  antitone_nat_of_succ_le fun x ↦ by have h := s6vHeight_succ_left_int ω x y; omega

theorem s6vHeight_mono_right (ω : S6VCoinEnv) (x : ℕ) : Monotone (fun y ↦ s6vHeight ω x y) :=
  monotone_nat_of_le_succ fun y ↦ by rw [s6vHeight_succ_right]; omega

/-- Sharp integer lower bound `max (y - x) 0 ≤ s6vHeight ω x y`. -/
theorem max_sub_zero_le_s6vHeight (ω : S6VCoinEnv) (x y : ℕ) :
    max ((y : ℤ) - x) 0 ≤ (s6vHeight ω x y : ℤ) := by
  have hsum := s6vHeight_add_cs6vHeight ω x y
  have hle := cs6vHeight_le_left ω x y
  omega

/-- `s6vHeight ω x y` depends only on the coins in `Finset.range x ×ˢ Finset.range y`. -/
theorem s6vHeight_congr {ω₁ ω₂ : S6VCoinEnv} {x y : ℕ}
    (h : ∀ p ∈ Finset.range x ×ˢ Finset.range y, ω₁ p = ω₂ p) :
    s6vHeight ω₁ x y = s6vHeight ω₂ x y := by
  rw [s6vHeight_eq_sub_cs6vHeight, s6vHeight_eq_sub_cs6vHeight, cs6vHeight_congr h]

/-- `ω ↦ s6vHeight ω x y` is measurable on `S6VCoinEnv`. -/
theorem measurable_s6vHeight (x y : ℕ) : Measurable (fun ω ↦ s6vHeight ω x y) :=
  measurable_of_finset_congr (Finset.range x ×ˢ Finset.range y) _ s6vHeight_congr

/-- Global `ℓ¹` `1`-Lipschitz bound for `s6vHeight` on `ℕ × ℕ`. -/
theorem abs_s6vHeight_sub_le (ω : S6VCoinEnv) (x₁ y₁ x₂ y₂ : ℕ) :
    |(s6vHeight ω x₁ y₁ : ℤ) - s6vHeight ω x₂ y₂| ≤ |(x₁ : ℤ) - x₂| + |(y₁ : ℤ) - y₂| := by
  have hdiff : (s6vHeight ω x₁ y₁ : ℤ) - s6vHeight ω x₂ y₁ =
      -((cs6vHeight ω x₁ y₁ : ℤ) - cs6vHeight ω x₂ y₁) := by
    have h1 : (s6vHeight ω x₁ y₁ : ℤ) + cs6vHeight ω x₁ y₁ = y₁ := by
      exact_mod_cast s6vHeight_add_cs6vHeight ω x₁ y₁
    have h2 : (s6vHeight ω x₂ y₁ : ℤ) + cs6vHeight ω x₂ y₁ = y₁ := by
      exact_mod_cast s6vHeight_add_cs6vHeight ω x₂ y₁
    linarith
  have hx : |(s6vHeight ω x₁ y₁ : ℤ) - s6vHeight ω x₂ y₁| ≤ |(x₁ : ℤ) - x₂| := by
    rw [hdiff, abs_neg]; simpa using abs_cs6vHeight_sub_le ω x₁ y₁ x₂ y₁
  have hy := abs_nat_mono_step_le (fun y ↦ s6vHeight ω x₂ y)
    (fun y ↦ by rw [s6vHeight_succ_right]; cases s6vStepHoriz ω x₂ y <;> simp) y₁ y₂
  calc
    |(s6vHeight ω x₁ y₁ : ℤ) - s6vHeight ω x₂ y₂| =
        |((s6vHeight ω x₁ y₁ : ℤ) - s6vHeight ω x₂ y₁) +
          ((s6vHeight ω x₂ y₁ : ℤ) - s6vHeight ω x₂ y₂)| := by ring_nf
    _ ≤ |(s6vHeight ω x₁ y₁ : ℤ) - s6vHeight ω x₂ y₁| +
          |(s6vHeight ω x₂ y₁ : ℤ) - s6vHeight ω x₂ y₂| := abs_add_le _ _
    _ ≤ |(x₁ : ℤ) - x₂| + |(y₁ : ℤ) - y₂| := add_le_add hx hy

end HeightFunctions

/-! ### 4. Unconditional Degenerate Base Cases (`b₂ ≡ 1` and `b₂ ≡ 0`) -/

section BaseCases

/-- When `(ω (i, j)).2 = true` at every site, all empty-boundary CS6V edges remain unoccupied. -/
theorem cs6vEmptyEdge_eq_false_of_snd_true {ω : S6VCoinEnv}
    (hω : ∀ i j, (ω (i, j)).2 = true) :
    ∀ x y : ℕ, cs6vEmptyVert ω x y = false ∧ cs6vEmptyHoriz ω x y = false := by
  suffices ∀ n x y, x + y = n → cs6vEmptyVert ω x y = false ∧ cs6vEmptyHoriz ω x y = false from
    fun x y ↦ this (x + y) x y rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hxy; subst hxy; constructor
    · cases y with
      | zero => rfl
      | succ y =>
        obtain ⟨ihv, ihh⟩ := ih (x + y) (by omega) x y rfl
        rw [cs6vEmptyVert_succ, ihv, ihh, cs6vVertexStep_false_false, hω x y]; rfl
    · cases x with
      | zero => rfl
      | succ x =>
        obtain ⟨ihv, ihh⟩ := ih (x + y) (by omega) x y rfl
        rw [cs6vEmptyHoriz_succ, ihv, ihh, cs6vVertexStep_false_false, hω x y]; rfl

/-- Pathwise `b₂ ≡ 1` base case for `cs6vHeight`: if `(ω (i, j)).2 = true` everywhere, then
`cs6vHeight ω x y = 0` for all `x, y : ℕ`. -/
theorem cs6vHeight_eq_zero_of_snd_true {ω : S6VCoinEnv} (hω : ∀ i j, (ω (i, j)).2 = true)
    (x y : ℕ) : cs6vHeight ω x y = 0 := by
  rw [cs6vHeight_eq_sum_vert]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(cs6vEmptyEdge_eq_false_of_snd_true hω i y).1]; rfl

/-- Pathwise `b₂ ≡ 1` base case for `s6vHeight`: if `(ω (i, j)).2 = true` everywhere, then
`s6vHeight ω x y = y` for all `x, y : ℕ`. -/
theorem s6vHeight_eq_of_snd_true {ω : S6VCoinEnv} (hω : ∀ i j, (ω (i, j)).2 = true)
    (x y : ℕ) : s6vHeight ω x y = y := by
  rw [s6vHeight_eq_sub_cs6vHeight, cs6vHeight_eq_zero_of_snd_true hω, Nat.sub_zero]

/-- Almost surely under `s6vMeasure b₁ (fun _ _ ↦ 1)`, `cs6vHeight ω x y = 0` for all
`x, y : ℕ`. -/
theorem ae_cs6vHeight_eq_zero_of_b2_one (b₁ : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂s6vMeasure b₁ (fun _ _ ↦ 1), ∀ x y, cs6vHeight ω x y = 0 := by
  filter_upwards [ae_snd_eq_true_s6vMeasure_const_one b₁] with ω hω x y
  exact cs6vHeight_eq_zero_of_snd_true hω x y

/-- Almost surely under `s6vMeasure b₁ (fun _ _ ↦ 1)`, `s6vHeight ω x y = y` for all
`x, y : ℕ`. -/
theorem ae_s6vHeight_eq_of_b2_one (b₁ : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂s6vMeasure b₁ (fun _ _ ↦ 1), ∀ x y, s6vHeight ω x y = y := by
  filter_upwards [ae_snd_eq_true_s6vMeasure_const_one b₁] with ω hω x y
  exact s6vHeight_eq_of_snd_true hω x y

/-- When `(ω (i, j)).2 = false` at every site, every line entering from the left turns north at the
diagonal `x = y` and crosses all higher horizontal lines deterministically:
`s6vStepVert ω x y = decide (x < y)` and `s6vStepHoriz ω x y = decide (x ≤ y)`, independently of
all Type-III coins `(ω (i, j)).1`. -/
theorem s6vStepEdge_eq_decide_of_snd_false {ω : S6VCoinEnv}
    (hω : ∀ i j, (ω (i, j)).2 = false) :
    ∀ x y : ℕ, s6vStepVert ω x y = decide (x < y) ∧ s6vStepHoriz ω x y = decide (x ≤ y) := by
  suffices ∀ n x y, x + y = n →
      s6vStepVert ω x y = decide (x < y) ∧ s6vStepHoriz ω x y = decide (x ≤ y) from
    fun x y ↦ this (x + y) x y rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hxy; subst hxy; constructor
    · cases y with
      | zero => simp
      | succ y =>
        obtain ⟨ihv, ihh⟩ := ih (x + y) (by omega) x y rfl
        rw [s6vStepVert_succ, ihv, ihh]
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · simp [hlt, hlt.le, show x < y + 1 by omega]
        · simp [hω x x]
        · simp [show ¬ x < y by omega, show ¬ x ≤ y by omega, show ¬ x < y + 1 by omega]
    · cases x with
      | zero => simp
      | succ x =>
        obtain ⟨ihv, ihh⟩ := ih (x + y) (by omega) x y rfl
        rw [s6vStepHoriz_succ, ihv, ihh]
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · simp [hlt, hlt.le, show x + 1 ≤ y by omega]
        · simp [hω x x]
        · simp [show ¬ x < y by omega, show ¬ x ≤ y by omega, show ¬ x + 1 ≤ y by omega]

/-- Pathwise `b₂ ≡ 0` base case for `cs6vHeight`: if `(ω (i, j)).2 = false` everywhere, then
`cs6vHeight ω x y = min x y` for all `x, y : ℕ`, regardless of the first coins `(ω (i, j)).1`. -/
theorem cs6vHeight_eq_min_of_snd_false {ω : S6VCoinEnv} (hω : ∀ i j, (ω (i, j)).2 = false)
    (x y : ℕ) : cs6vHeight ω x y = min x y := by
  have hsum : ∀ k y : ℕ, (∑ i ∈ Finset.range k, (decide (i < y)).toNat) = min k y := by
    intro k y; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; by_cases hk : k < y <;> simp [hk] <;> omega
  rw [cs6vHeight_eq_sum_vert]
  have hcongr : (∑ i ∈ Finset.range x, (cs6vEmptyVert ω i y).toNat) =
      ∑ i ∈ Finset.range x, (decide (i < y)).toNat :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [cs6vEmptyVert_eq_s6vStepVert, (s6vStepEdge_eq_decide_of_snd_false hω i y).1]
  rw [hcongr, hsum]

/-- Pathwise `b₂ ≡ 0` base case for `s6vHeight`: if `(ω (i, j)).2 = false` everywhere, then
`s6vHeight ω x y = y - min x y` for all `x, y : ℕ`, regardless of the first coins
`(ω (i, j)).1`. -/
theorem s6vHeight_eq_sub_min_of_snd_false {ω : S6VCoinEnv} (hω : ∀ i j, (ω (i, j)).2 = false)
    (x y : ℕ) : s6vHeight ω x y = y - min x y := by
  rw [s6vHeight_eq_sub_cs6vHeight, cs6vHeight_eq_min_of_snd_false hω]

/-- Almost surely under `s6vMeasure b₁ (fun _ _ ↦ 0)`, `cs6vHeight ω x y = min x y` for all
`x, y : ℕ` and arbitrary `b₁`. -/
theorem ae_cs6vHeight_eq_min_of_b2_zero (b₁ : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂s6vMeasure b₁ (fun _ _ ↦ 0), ∀ x y, cs6vHeight ω x y = min x y := by
  filter_upwards [ae_snd_eq_false_s6vMeasure_const_zero b₁] with ω hω x y
  exact cs6vHeight_eq_min_of_snd_false hω x y

/-- Almost surely under `s6vMeasure b₁ (fun _ _ ↦ 0)`, `s6vHeight ω x y = y - min x y` for all
`x, y : ℕ` and arbitrary `b₁`. -/
theorem ae_s6vHeight_eq_sub_min_of_b2_zero (b₁ : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂s6vMeasure b₁ (fun _ _ ↦ 0), ∀ x y, s6vHeight ω x y = y - min x y := by
  filter_upwards [ae_snd_eq_false_s6vMeasure_const_zero b₁] with ω hω x y
  exact s6vHeight_eq_sub_min_of_snd_false hω x y

end BaseCases

end PaperLib.ProbabilityTheory
