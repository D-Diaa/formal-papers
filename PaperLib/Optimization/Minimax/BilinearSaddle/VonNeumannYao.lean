/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.LinearProgramming.MixedForm
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Von Neumann's Matrix-Game Minimax Toolkit, LP Duality, and Yao's Minimax Principle

This module develops, under standard Lean axioms, the bilinear saddle-point toolkit for finite
two-player zero-sum matrix games, mixed linear programming duality for game values, and Yao's
minimax principle for randomized algorithms over `Convexity.StdSimplex` and `PMF`:

1. **Von Neumann matrix-game minimax and saddle-point toolkit**: lower and upper mixed matrix-game
   values (`matrixGameDualValue`, `matrixGamePrimalValue`), pure-extremum reductions, strong
   minimax equality with simultaneous saddle-point attainment, equivalence with mixed-strategy
   Nash equilibria, pure best-response characterization, extremum attainment at saddle points, and
   support complementary slackness.
2. **Linear programming duality equivalence for matrix games**: canonical mixed-form primal and dual
   LP formulations, feasibility characterizations, value achievability criteria, simultaneous
   primal-dual LP optimality induced by any saddle point, and exact equality between LP optimal
   values and the von Neumann game value.
3. **Yao's minimax principle over `Convexity.StdSimplex` and `PMF`**: expected cost kernels
   (`expectedCost`, `expectedCostPMF`), canonical equivalences between `Convexity.StdSimplex ℝ α`
   and `PMF α` (`stdSimplexEquivPMF`), Yao's distributional lower bound for randomized algorithms,
   and exact Yao minimax equality with simultaneous optimal randomized algorithm and worst-case
   input distribution.

## Main definitions

* `PaperLib.Optimization.BilinearSaddle.matrixGameDualValue`,
  `PaperLib.Optimization.BilinearSaddle.matrixGamePrimalValue`: lower (maximin) and upper (minimax)
  mixed values of a finite matrix game.
* `PaperLib.Optimization.BilinearSaddle.matrixGameLPPrimalCost`,
  `PaperLib.Optimization.BilinearSaddle.matrixGameLPEqMatrix`,
  `PaperLib.Optimization.BilinearSaddle.matrixGameLPEqRhs`,
  `PaperLib.Optimization.BilinearSaddle.matrixGameLPIneqMatrix`: mixed-form linear program data for
  a finite two-player zero-sum matrix game.
* `PaperLib.Optimization.BilinearSaddle.expectedCost`,
  `PaperLib.Optimization.BilinearSaddle.expectedCostPMF`,
  `PaperLib.Optimization.BilinearSaddle.stdSimplexEquivPMF`: expected cost kernels and canonical
  equivalence `Convexity.StdSimplex ℝ α ≃ PMF α`.
* `PaperLib.Optimization.BilinearSaddle.yaoBitGuessCost`: two-bit guessing cost kernel on
  `Fin 2 × Fin 2`.

## Main results

* `PaperLib.Optimization.BilinearSaddle.vonNeumann_matrixGame_minimax`,
  `PaperLib.Optimization.BilinearSaddle.vonNeumann_matrixGame_minimax_eq`,
  `PaperLib.Optimization.BilinearSaddle.vonNeumann_matrixGame_pureExtremum_eq`,
  `PaperLib.Optimization.BilinearSaddle.exists_saddlePoint_pureExtremum_eq`:
  von Neumann finite matrix-game minimax equality and saddle-point attainment.
* `PaperLib.Optimization.BilinearSaddle.nashEquilibrium_zeroSum_iff_saddlePoint`,
  `PaperLib.Optimization.BilinearSaddle.isSaddlePoint_matrixGame_iff_bestResponse`,
  `PaperLib.Optimization.BilinearSaddle.matrixGame_saddlePoint_pure_extremum_eq`,
  `PaperLib.Optimization.BilinearSaddle.matrixGame_saddlePoint_support_compl`:
  Nash-equilibrium, pure best-response, and complementary-slackness saddle-point characterizations.
* `PaperLib.Optimization.BilinearSaddle.isMixedLPPrimalOptimal_and_dualOptimal_of_isSaddlePoint`,
  `PaperLib.Optimization.BilinearSaddle.lp_duality_matrixGame_value_eq`:
  mixed-LP primal-dual optimality and game-value duality equivalence.
* `PaperLib.Optimization.BilinearSaddle.yao_minimax_randomized_lowerBound`,
  `PaperLib.Optimization.BilinearSaddle.yao_minimax_distributional_le_worstCase`,
  `PaperLib.Optimization.BilinearSaddle.yao_minimax_eq`,
  `PaperLib.Optimization.BilinearSaddle.exists_yao_minimax_optimal`,
  `PaperLib.Optimization.BilinearSaddle.yao_minimax_eq_pmf`:
  Yao's minimax principle over finite simplices and `PMF`.

## References

* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen 100 (1928),
  295–320, doi:10.1007/bf01448847.
* M. Sion, *On general minimax theorems*, Pacific Journal of Mathematics 8 (1958), 171–176,
  doi:10.2140/pjm.1958.8.171.
* A. C.-C. Yao, *Probabilistic computations: Toward a unified measure of complexity*,
  Proc. 18th IEEE Symposium on Foundations of Computer Science (FOCS 1977), 222–227,
  doi:10.1109/SFCS.1977.24.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  doi:10.1017/cbo9780511804441.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  doi:10.1515/9781400873173.

## Tags

minimax, von Neumann, Yao, matrix game, saddle point, linear programming duality
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.BilinearSaddle

/-! ### Von Neumann finite zero-sum matrix-game minimax and saddle-point toolkit -/

section VonNeumannMatrixGame

/-- Lower (maximin) mixed value $\max_{q \in \Delta(N)} \min_{p \in \Delta(M)} \Phi_A(p, q)$ of a
finite matrix game $A : M \to N \to \mathbb{R}$. -/
noncomputable def matrixGameDualValue {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) : ℝ :=
  GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A)

/-- Definitional equality for `matrixGameDualValue`. -/
theorem matrixGameDualValue_def {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) :
    matrixGameDualValue A =
      GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) := by
  rfl

/-- Upper (minimax) mixed value $\min_{p \in \Delta(M)} \max_{q \in \Delta(N)} \Phi_A(p, q)$ of a
finite matrix game $A : M \to N \to \mathbb{R}$. -/
noncomputable def matrixGamePrimalValue {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) : ℝ :=
  GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A)

/-- Definitional equality for `matrixGamePrimalValue`. -/
theorem matrixGamePrimalValue_def {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) :
    matrixGamePrimalValue A =
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) := by
  rfl

/-- Weak minimax inequality for finite matrix games:
`matrixGameDualValue A ≤ matrixGamePrimalValue A` whenever `M` and `N` are nonempty. -/
theorem matrixGameDualValue_le_matrixGamePrimalValue {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    matrixGameDualValue A ≤ matrixGamePrimalValue A := by
  rw [matrixGameDualValue_def, matrixGamePrimalValue_def, GameTheory.vonNeumann_minimax]

/-- Pure-extremum representation of the dual (maximin) matrix-game value:
`matrixGameDualValue A = ⨆ q : Convexity.StdSimplex ℝ N, min_{i : M} ∑ j, A i j * q.weights j`. -/
theorem matrixGameDualValue_eq_iSup_inf' {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] (A : M → N → ℝ) :
    matrixGameDualValue A =
      ⨆ q : Convexity.StdSimplex ℝ N,
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j) := by
  rw [matrixGameDualValue_def, GameTheory.maximinValue_def, Set.image_univ, sSup_range]
  refine iSup_congr fun q ↦ ?_
  exact GameTheory.sInf_matrixBilinearPayoff_eq_inf' A q

/-- Pure-extremum representation of the primal (minimax) matrix-game value:
`matrixGamePrimalValue A = ⨅ p : Convexity.StdSimplex ℝ M, max_{j : N} ∑ i, p.weights i * A i j`. -/
theorem matrixGamePrimalValue_eq_iInf_sup' {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty N] (A : M → N → ℝ) :
    matrixGamePrimalValue A =
      ⨅ p : Convexity.StdSimplex ℝ M,
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, p.weights i * A i j) := by
  rw [matrixGamePrimalValue_def, GameTheory.minimaxValue_def, Set.image_univ, sInf_range]
  refine iInf_congr fun p ↦ ?_
  exact GameTheory.sSup_matrixBilinearPayoff_eq_sup' A p

/-- **Von Neumann's matrix-game minimax theorem with simultaneous saddle-point attainment**:
every finite matrix game $A : M \to N \to \mathbb{R}$ over nonempty finite action spaces $M, N$
admits a mixed-strategy saddle point $(p^*, q^*) \in \Delta(M) \times \Delta(N)$ simultaneously
attaining both the maximin lower value and the minimax upper value. -/
theorem vonNeumann_matrixGame_minimax {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    ∃ pStar : Convexity.StdSimplex ℝ M, ∃ qStar : Convexity.StdSimplex ℝ N,
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) pStar qStar ∧
        GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) =
          GameTheory.matrixBilinearPayoff A pStar qStar ∧
        GameTheory.matrixBilinearPayoff A pStar qStar =
          GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) :=
  GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff A

/-- **Von Neumann's minimax value equality** for finite matrix games:
`maximinValue = minimaxValue` for `GameTheory.matrixBilinearPayoff A`. -/
theorem vonNeumann_matrixGame_minimax_eq {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) =
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) :=
  GameTheory.vonNeumann_minimax A

/-- **Pure-extremum form of von Neumann's minimax theorem**:
$\sup_{q \in \Delta(N)} \min_{i \in M} \sum_{j \in N} A_{ij} q_j =
\inf_{p \in \Delta(M)} \max_{j \in N} \sum_{i \in M} p_i A_{ij}$. -/
theorem vonNeumann_matrixGame_pureExtremum_eq {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    (⨆ q : Convexity.StdSimplex ℝ N,
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j)) =
      (⨅ p : Convexity.StdSimplex ℝ M,
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, p.weights i * A i j)) := by
  rw [← matrixGameDualValue_eq_iSup_inf', ← matrixGamePrimalValue_eq_iInf_sup',
    matrixGameDualValue_def, matrixGamePrimalValue_def, vonNeumann_matrixGame_minimax_eq]

/-- Simultaneous saddle-point attainment in pure-extremum form. -/
theorem exists_saddlePoint_pureExtremum_eq {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    ∃ pStar : Convexity.StdSimplex ℝ M, ∃ qStar : Convexity.StdSimplex ℝ N,
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) pStar qStar ∧
        (⨆ q : Convexity.StdSimplex ℝ N,
            Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j)) =
          GameTheory.matrixBilinearPayoff A pStar qStar ∧
        GameTheory.matrixBilinearPayoff A pStar qStar =
          (⨅ p : Convexity.StdSimplex ℝ M,
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, p.weights i * A i j)) := by
  obtain ⟨pStar, qStar, hs, hmin, hmax⟩ := vonNeumann_matrixGame_minimax A
  refine ⟨pStar, qStar, hs, ?_, ?_⟩
  · rw [← matrixGameDualValue_eq_iSup_inf', matrixGameDualValue_def]
    exact hmin
  · rw [← matrixGamePrimalValue_eq_iInf_sup', matrixGamePrimalValue_def]
    exact hmax

/-! ### Mixed Nash equilibrium and pure best-response characterization -/

section NashAndBestResponse

universe u

/-- Constrained mixed-strategy Nash equilibria of a zero-sum matrix game coincide with constrained
bilinear saddle points. -/
theorem nashEquilibriumOn_zeroSum_iff_saddlePoint {M N : Type u} [Fintype M] [Fintype N]
    {S : Set (Convexity.StdSimplex ℝ M)} {T : Set (Convexity.StdSimplex ℝ N)}
    {A : M → N → ℝ} {p : Convexity.StdSimplex ℝ M} {q : Convexity.StdSimplex ℝ N} :
    GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet S T)
        (GameTheory.zeroSumPayoff (GameTheory.matrixBilinearPayoff A))
        (GameTheory.twoPlayerProfile p q) ↔
      p ∈ S ∧ q ∈ T ∧
        IsSaddlePointOn S T (GameTheory.matrixBilinearPayoff A) p q :=
  GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn

/-- Unconstrained mixed-strategy Nash equilibria of a zero-sum matrix game coincide with bilinear
saddle points on `Set.univ ×ˢ Set.univ`. -/
theorem nashEquilibrium_zeroSum_iff_saddlePoint {M N : Type u} [Fintype M] [Fintype N]
    {A : M → N → ℝ} {p : Convexity.StdSimplex ℝ M} {q : Convexity.StdSimplex ℝ N} :
    GameTheory.IsNashEquilibrium
        (GameTheory.zeroSumPayoff (GameTheory.matrixBilinearPayoff A))
        (GameTheory.twoPlayerProfile p q) ↔
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) p q :=
  GameTheory.isNashEquilibrium_zeroSumPayoff_iff

end NashAndBestResponse

private lemma matrixBilinearPayoff_eq_sum_row {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    GameTheory.matrixBilinearPayoff A p q =
      ∑ i : M, p.weights i * ∑ j : N, A i j * q.weights j := by
  rw [GameTheory.matrixBilinearPayoff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma matrixBilinearPayoff_eq_sum_col {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    GameTheory.matrixBilinearPayoff A p q =
      ∑ j : N, (∑ i : M, p.weights i * A i j) * q.weights j := by
  rw [GameTheory.matrixBilinearPayoff_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

private lemma inf'_le_matrixBilinearPayoff {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] (A : M → N → ℝ)
    (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j) ≤
      GameTheory.matrixBilinearPayoff A p q := by
  rw [matrixBilinearPayoff_eq_sum_row]
  calc Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j)
      = (∑ i, p.weights i) *
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j) := by
        rw [p.total_of_fintype, one_mul]
    _ = ∑ i, p.weights i *
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ i, p.weights i * (∑ j, A i j * q.weights j) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.inf'_le (fun k ↦ ∑ j, A k j * q.weights j) (Finset.mem_univ i))
            (p.weights_nonneg i)

private lemma matrixBilinearPayoff_le_sup' {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty N] (A : M → N → ℝ)
    (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    GameTheory.matrixBilinearPayoff A p q ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, p.weights i * A i j) := by
  rw [matrixBilinearPayoff_eq_sum_col]
  calc ∑ j, (∑ i, p.weights i * A i j) * q.weights j
      ≤ ∑ j, (Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ ∑ i, p.weights i * A i k)) * q.weights j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun k ↦ ∑ i, p.weights i * A i k) (Finset.mem_univ j))
            (q.weights_nonneg j)
    _ = (Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ ∑ i, p.weights i * A i k)) * ∑ j, q.weights j :=
        (Finset.mul_sum _ _ _).symm
    _ = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ∑ i, p.weights i * A i k) := by
        rw [q.total_of_fintype, mul_one]

/-- **Pure best-response characterization of mixed saddle points**: $(p, q) \in \Delta(M) \times
\Delta(N)$ is a saddle point of $\Phi_A$ if and only if no pure row deviation yields strictly less
than $\Phi_A(p, q)$ against $q$ and no pure column deviation yields strictly more than
$\Phi_A(p, q)$ against $p$. -/
theorem isSaddlePoint_matrixGame_iff_bestResponse {M N : Type*} [Fintype M] [Fintype N]
    {A : M → N → ℝ} {p : Convexity.StdSimplex ℝ M} {q : Convexity.StdSimplex ℝ N} :
    IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) p q ↔
      (∀ i : M, GameTheory.matrixBilinearPayoff A p q ≤ ∑ j, A i j * q.weights j) ∧
        (∀ j : N, ∑ i, p.weights i * A i j ≤ GameTheory.matrixBilinearPayoff A p q) := by
  refine ⟨fun hs ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hrow, hcol⟩ p' _ q' _ ↦ ?_⟩
  · rw [← GameTheory.matrixBilinearPayoff_single_left]
    exact hs (Convexity.StdSimplex.single i) (Set.mem_univ _) q (Set.mem_univ _)
  · rw [← GameTheory.matrixBilinearPayoff_single_right]
    exact hs p (Set.mem_univ _) (Convexity.StdSimplex.single j) (Set.mem_univ _)
  · have hcolBound :
        GameTheory.matrixBilinearPayoff A p q' ≤ GameTheory.matrixBilinearPayoff A p q := by
      rw [matrixBilinearPayoff_eq_sum_col]
      calc ∑ j : N, (∑ i : M, p.weights i * A i j) * q'.weights j
          ≤ ∑ j : N, GameTheory.matrixBilinearPayoff A p q * q'.weights j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hcol j) (q'.weights_nonneg j)
        _ = GameTheory.matrixBilinearPayoff A p q * ∑ j : N, q'.weights j :=
            (Finset.mul_sum _ _ _).symm
        _ = GameTheory.matrixBilinearPayoff A p q := by
            rw [q'.total_of_fintype, mul_one]
    have hrowBound :
        GameTheory.matrixBilinearPayoff A p q ≤ GameTheory.matrixBilinearPayoff A p' q := by
      rw [matrixBilinearPayoff_eq_sum_row A p' q]
      calc GameTheory.matrixBilinearPayoff A p q
          = (∑ i : M, p'.weights i) * GameTheory.matrixBilinearPayoff A p q := by
            rw [p'.total_of_fintype, one_mul]
        _ = ∑ i : M, p'.weights i * GameTheory.matrixBilinearPayoff A p q :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ i : M, p'.weights i * (∑ j : N, A i j * q.weights j) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hrow i) (p'.weights_nonneg i)
    exact hcolBound.trans hrowBound

/-- At any saddle point $(p^*, q^*)$ of a finite matrix game $A$, the worst-case pure column
response against $p^*$ and the best-case pure row response against $q^*$ both equal
$\Phi_A(p^*, q^*)$. -/
theorem matrixGame_saddlePoint_pure_extremum_eq {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    {A : M → N → ℝ} {pStar : Convexity.StdSimplex ℝ M} {qStar : Convexity.StdSimplex ℝ N}
    (hs : IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) pStar qStar) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, pStar.weights i * A i j) =
      GameTheory.matrixBilinearPayoff A pStar qStar ∧
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * qStar.weights j) =
      GameTheory.matrixBilinearPayoff A pStar qStar := by
  obtain ⟨hrow, hcol⟩ := isSaddlePoint_matrixGame_iff_bestResponse.mp hs
  exact ⟨le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hcol j)
      (matrixBilinearPayoff_le_sup' A pStar qStar),
    le_antisymm (inf'_le_matrixBilinearPayoff A pStar qStar)
      (Finset.le_inf' _ _ fun i _ ↦ hrow i)⟩

/-- **Support complementary slackness for mixed saddle points**: every pure strategy played with
strictly positive probability in a saddle point $(p^*, q^*)$ attains the exact saddle value
$\Phi_A(p^*, q^*)$. -/
theorem matrixGame_saddlePoint_support_compl {M N : Type*} [Fintype M] [Fintype N]
    {A : M → N → ℝ} {pStar : Convexity.StdSimplex ℝ M} {qStar : Convexity.StdSimplex ℝ N}
    (hs : IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) pStar qStar) :
    (∀ i : M, 0 < pStar.weights i →
        ∑ j, A i j * qStar.weights j = GameTheory.matrixBilinearPayoff A pStar qStar) ∧
      (∀ j : N, 0 < qStar.weights j →
        ∑ i, pStar.weights i * A i j = GameTheory.matrixBilinearPayoff A pStar qStar) := by
  obtain ⟨hrow, hcol⟩ := isSaddlePoint_matrixGame_iff_bestResponse.mp hs
  let v := GameTheory.matrixBilinearPayoff A pStar qStar
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hsum0 : ∑ i' : M, pStar.weights i' * (∑ j, A i' j * qStar.weights j - v) = 0 := by
      have hpay : ∑ i' : M, pStar.weights i' * ∑ j, A i' j * qStar.weights j = v :=
        (matrixBilinearPayoff_eq_sum_row A pStar qStar).symm
      have hconst : ∑ i' : M, pStar.weights i' * v = v := by
        rw [← Finset.sum_mul, pStar.total_of_fintype, one_mul]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hpay, hconst, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      mul_nonneg (pStar.weights_nonneg i')
        (sub_nonneg.mpr (hrow i'))).mp hsum0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hi.ne')
  · have hsum0 : ∑ j' : N, (v - ∑ i, pStar.weights i * A i j') * qStar.weights j' = 0 := by
      have hconst : ∑ j' : N, v * qStar.weights j' = v := by
        rw [← Finset.mul_sum, qStar.total_of_fintype, mul_one]
      have hpay : ∑ j' : N, (∑ i, pStar.weights i * A i j') * qStar.weights j' = v :=
        (matrixBilinearPayoff_eq_sum_col A pStar qStar).symm
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, hconst, hpay, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (sub_nonneg.mpr (hcol j'))
        (qStar.weights_nonneg j')).mp hsum0 j (Finset.mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right hj.ne')).symm

end VonNeumannMatrixGame

/-! ### Mixed-LP duality equivalence for matrix games -/

section MatrixGameLP

/-- Primal cost vector `c : M ⊕ Unit → ℝ` for the row minimizer's mixed LP
$\min_{(p, v)} v$ subject to $\sum_i p_i = 1$, $p \ge 0$, and $v - \sum_i p_i A_{ij} \ge 0$. -/
def matrixGameLPPrimalCost (M : Type*) : M ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional equality for `matrixGameLPPrimalCost`. -/
theorem matrixGameLPPrimalCost_def (M : Type*) :
    matrixGameLPPrimalCost M = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) := by
  rfl

/-- Primal equality constraint matrix enforcing $\sum_i p_i = 1$ on variables
`(p, v) : M ⊕ Unit → ℝ`. -/
def matrixGameLPEqMatrix (M : Type*) : Matrix Unit (M ⊕ Unit) ℝ :=
  Matrix.of fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

/-- Definitional equality for `matrixGameLPEqMatrix`. -/
theorem matrixGameLPEqMatrix_def (M : Type*) :
    matrixGameLPEqMatrix M = Matrix.of fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) := by
  rfl

/-- Primal equality right-hand side `1` enforcing probability normalization $\sum_i p_i = 1$. -/
def matrixGameLPEqRhs : Unit → ℝ :=
  fun _ ↦ 1

/-- Definitional equality for `matrixGameLPEqRhs`. -/
theorem matrixGameLPEqRhs_def : matrixGameLPEqRhs = fun _ : Unit ↦ (1 : ℝ) := by
  rfl

/-- Primal inequality constraint matrix `A_ineq : Matrix (M ⊕ N) (M ⊕ Unit) ℝ` enforcing $p_i \ge 0$
(for `.inl i`) and $v - \sum_i p_i A_{ij} \ge 0$ (for `.inr j`) in the convention
`0 ≤ (A_ineq *ᵥ x) r`. -/
def matrixGameLPIneqMatrix {M N : Type*} [DecidableEq M] (A : M → N → ℝ) :
    Matrix (M ⊕ N) (M ⊕ Unit) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl i, .inl i' => if i = i' then 1 else 0
    | .inl _, .inr _ => 0
    | .inr j, .inl i => -A i j
    | .inr _, .inr _ => 1

/-- Definitional equality for `matrixGameLPIneqMatrix`. -/
theorem matrixGameLPIneqMatrix_def {M N : Type*} [DecidableEq M] (A : M → N → ℝ) :
    matrixGameLPIneqMatrix A =
      Matrix.of fun r c ↦
        match r, c with
        | .inl i, .inl i' => if i = i' then 1 else 0
        | .inl _, .inr _ => 0
        | .inr j, .inl i => -A i j
        | .inr _, .inr _ => 1 := by
  rfl

/-- Characterization of primal feasibility in the mixed-LP formulation of a matrix game:
`Sum.elim p (fun _ ↦ v)` is primal feasible iff $p$ lies in the standard simplex and
$\sum_i p_i A_{ij} \le v$ for every column $j \in N$. -/
theorem isMixedLPPrimalFeasible_matrixGame_iff {M N : Type*} [Fintype M] [DecidableEq M]
    (A : M → N → ℝ) (p : M → ℝ) (v : ℝ) :
    LinearProgramming.IsMixedLPPrimalFeasible (matrixGameLPEqMatrix M) matrixGameLPEqRhs
        (matrixGameLPIneqMatrix A) 0 (Sum.elim p (fun _ ↦ v)) ↔
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ j, ∑ i, p i * A i j ≤ v) := by
  rw [LinearProgramming.isMixedLPPrimalFeasible_iff]
  have heq : (matrixGameLPEqMatrix M *ᵥ Sum.elim p (fun _ ↦ v) = matrixGameLPEqRhs) ↔
      ∑ i, p i = 1 := by
    rw [funext_iff]
    simp [matrixGameLPEqMatrix_def, matrixGameLPEqRhs_def, Matrix.mulVec, dotProduct]
  have hineq : (∀ r : M ⊕ N, (0 : M ⊕ N → ℝ) r ≤
      (matrixGameLPIneqMatrix A *ᵥ Sum.elim p (fun _ ↦ v)) r) ↔
      (∀ i, 0 ≤ p i) ∧ (∀ j, ∑ i, p i * A i j ≤ v) := by
    rw [Sum.forall]
    refine and_congr ?_ ?_
    · refine forall_congr' fun i ↦ ?_
      simp [matrixGameLPIneqMatrix_def, Matrix.mulVec, dotProduct]
    · refine forall_congr' fun j ↦ ?_
      simp only [Pi.zero_apply, matrixGameLPIneqMatrix_def, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Fintype.univ_punit,
        Finset.sum_singleton, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      have hcomm : ∑ i, A i j * p i = ∑ i, p i * A i j :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      constructor <;> intro h <;> linarith
  rw [heq, hineq]
  tauto

/-- Characterization of dual feasibility in the mixed-LP formulation of a matrix game:
`(fun _ ↦ u, Sum.elim s q)` is dual feasible iff $s \ge 0$, $q \in \Delta(N)$, and
$u + s_i = \sum_j A_{ij} q_j$ for every row $i \in M$. -/
theorem isMixedLPDualFeasible_matrixGame_iff {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (A : M → N → ℝ) (u : ℝ) (s : M → ℝ) (q : N → ℝ) :
    LinearProgramming.IsMixedLPDualFeasible (matrixGameLPEqMatrix M) (matrixGameLPIneqMatrix A)
        (matrixGameLPPrimalCost M) (fun _ ↦ u) (Sum.elim s q) ↔
      (∀ i, 0 ≤ s i) ∧ (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧
        (∀ i, u + s i = ∑ j, A i j * q j) := by
  rw [LinearProgramming.isMixedLPDualFeasible_iff, funext_iff, Sum.forall, Sum.forall]
  have hcol1 : (∀ i : M, ((matrixGameLPEqMatrix M)ᵀ *ᵥ (fun _ : Unit ↦ u) +
      (matrixGameLPIneqMatrix A)ᵀ *ᵥ Sum.elim s q) (.inl i) =
      matrixGameLPPrimalCost M (.inl i)) ↔
      ∀ i : M, u + s i = ∑ j, A i j * q j := by
    refine forall_congr' fun i ↦ ?_
    simp only [Pi.add_apply, matrixGameLPEqMatrix_def, matrixGameLPIneqMatrix_def,
      matrixGameLPPrimalCost_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Sum.elim_inl, Fintype.univ_punit, Finset.sum_singleton,
      Fintype.sum_sum_type, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    have hite : (∑ a : M, (if a = i then (1 : ℝ) else 0) * s a) = s i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha
        simp [ha]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hite]
    constructor <;> intro h <;> linarith
  have hcol2 : (∀ x : Unit, ((matrixGameLPEqMatrix M)ᵀ *ᵥ (fun _ : Unit ↦ u) +
      (matrixGameLPIneqMatrix A)ᵀ *ᵥ Sum.elim s q) (.inr x) =
      matrixGameLPPrimalCost M (.inr x)) ↔ ∑ j, q j = 1 := by
    simp [matrixGameLPEqMatrix_def, matrixGameLPIneqMatrix_def, matrixGameLPPrimalCost_def,
      Matrix.mulVec, dotProduct, Function.swap]
  rw [hcol1, hcol2]
  tauto

/-- **Primal LP value achievability equivalence**: a target upper bound `v` is achievable by some
mixed row strategy $p \in \Delta(M)$ ($\forall j, \sum_i p_i A_{ij} \le v$) if and only if
`v ≥ minimaxValue Set.univ Set.univ (matrixBilinearPayoff A)`. -/
theorem achievable_matrixGame_value_iff_ge_minimaxValue {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) (v : ℝ) :
    (∃ p : Convexity.StdSimplex ℝ M, ∀ j : N, ∑ i, p.weights i * A i j ≤ v) ↔
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) ≤ v := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hv ↦ ?_⟩
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, p.weights i * A i j) ≤ v :=
      Finset.sup'_le _ _ fun j _ ↦ hp j
    let q₀ : Convexity.StdSimplex ℝ N := Convexity.StdSimplex.barycenter
    rw [← matrixGamePrimalValue_def, matrixGamePrimalValue_eq_iInf_sup']
    exact (ciInf_le ⟨Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q₀.weights j), by
      rintro _ ⟨p', rfl⟩
      exact (inf'_le_matrixBilinearPayoff A p' q₀).trans
        (matrixBilinearPayoff_le_sup' A p' q₀)⟩ p).trans hsup
  · obtain ⟨pStar, qStar, hs, _, hmax⟩ := vonNeumann_matrixGame_minimax A
    obtain ⟨_, hcol⟩ := isSaddlePoint_matrixGame_iff_bestResponse.mp hs
    exact ⟨pStar, fun j ↦ (hcol j).trans (hmax.le.trans hv)⟩

/-- **Dual LP value achievability equivalence**: a lower bound `u` is achievable by some mixed
column strategy $q \in \Delta(N)$ ($\forall i, u \le \sum_j A_{ij} q_j$) if and only if
`u ≤ maximinValue Set.univ Set.univ (matrixBilinearPayoff A)`. -/
theorem achievable_matrixGame_dualValue_iff_le_maximinValue {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) (u : ℝ) :
    (∃ q : Convexity.StdSimplex ℝ N, ∀ i : M, u ≤ ∑ j, A i j * q.weights j) ↔
      u ≤ GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hinf : u ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j) :=
      Finset.le_inf' _ _ fun i _ ↦ hq i
    let p₀ : Convexity.StdSimplex ℝ M := Convexity.StdSimplex.barycenter
    rw [← matrixGameDualValue_def, matrixGameDualValue_eq_iSup_inf']
    exact hinf.trans (le_ciSup ⟨Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ ∑ i, p₀.weights i * A i j), by
      rintro _ ⟨q', rfl⟩
      exact (inf'_le_matrixBilinearPayoff A p₀ q').trans
        (matrixBilinearPayoff_le_sup' A p₀ q')⟩ q)
  · obtain ⟨pStar, qStar, hs, hmin, _⟩ := vonNeumann_matrixGame_minimax A
    obtain ⟨hrow, _⟩ := isSaddlePoint_matrixGame_iff_bestResponse.mp hs
    exact ⟨qStar, fun i ↦ (hu.trans hmin.le).trans (hrow i)⟩

/-- Any mixed-strategy saddle point $(p^*, q^*)$ induces simultaneous primal and dual optimal
solutions to the matrix-game mixed LP with objective values equal to $\Phi_A(p^*, q^*)$. -/
theorem isMixedLPPrimalOptimal_and_dualOptimal_of_isSaddlePoint {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq M] {A : M → N → ℝ}
    {pStar : Convexity.StdSimplex ℝ M} {qStar : Convexity.StdSimplex ℝ N}
    (hs : IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) pStar qStar) :
    let vStar := GameTheory.matrixBilinearPayoff A pStar qStar
    let xStar : M ⊕ Unit → ℝ := Sum.elim (fun i ↦ pStar.weights i) (fun _ ↦ vStar)
    let yEqStar : Unit → ℝ := fun _ ↦ vStar
    let yIneqStar : M ⊕ N → ℝ :=
      Sum.elim (fun i ↦ ∑ j, A i j * qStar.weights j - vStar) (fun j ↦ qStar.weights j)
    LinearProgramming.IsMixedLPPrimalOptimal (matrixGameLPEqMatrix M) matrixGameLPEqRhs
        (matrixGameLPIneqMatrix A) 0 (matrixGameLPPrimalCost M) xStar ∧
      LinearProgramming.IsMixedLPDualOptimal (matrixGameLPEqMatrix M) (matrixGameLPIneqMatrix A)
        matrixGameLPEqRhs 0 (matrixGameLPPrimalCost M) yEqStar yIneqStar ∧
      matrixGameLPPrimalCost M ⬝ᵥ xStar = vStar ∧
      matrixGameLPEqRhs ⬝ᵥ yEqStar + (0 : M ⊕ N → ℝ) ⬝ᵥ yIneqStar = vStar := by
  intro vStar xStar yEqStar yIneqStar
  obtain ⟨hrow, hcol⟩ := isSaddlePoint_matrixGame_iff_bestResponse.mp hs
  have hP : LinearProgramming.IsMixedLPPrimalFeasible (matrixGameLPEqMatrix M) matrixGameLPEqRhs
      (matrixGameLPIneqMatrix A) 0 xStar :=
    (isMixedLPPrimalFeasible_matrixGame_iff A _ vStar).mpr
      ⟨pStar.weights_nonneg, pStar.total_of_fintype, hcol⟩
  have hD : LinearProgramming.IsMixedLPDualFeasible (matrixGameLPEqMatrix M)
      (matrixGameLPIneqMatrix A) (matrixGameLPPrimalCost M) yEqStar yIneqStar :=
    (isMixedLPDualFeasible_matrixGame_iff A vStar _ _).mpr
      ⟨fun i ↦ sub_nonneg.mpr (hrow i), qStar.weights_nonneg, qStar.total_of_fintype,
        fun i ↦ add_sub_cancel _ _⟩
  have hcostP : matrixGameLPPrimalCost M ⬝ᵥ xStar = vStar := by
    simp [xStar, matrixGameLPPrimalCost_def, dotProduct]
  have hcostD : matrixGameLPEqRhs ⬝ᵥ yEqStar + (0 : M ⊕ N → ℝ) ⬝ᵥ yIneqStar = vStar := by
    simp [yEqStar, matrixGameLPEqRhs_def, dotProduct]
  have hcs : ∀ r : M ⊕ N,
      ((matrixGameLPIneqMatrix A *ᵥ xStar) r - (0 : M ⊕ N → ℝ) r) * yIneqStar r = 0 :=
    (LinearProgramming.mixedLP_complementary_slackness_iff hP hD).mp (hcostP.trans hcostD.symm)
  exact ⟨LinearProgramming.isMixedLPPrimalOptimal_of_complementary_slackness hP hD hcs,
    LinearProgramming.isMixedLPDualOptimal_of_complementary_slackness hP hD hcs,
    hcostP, hcostD⟩

/-- **LP-duality game-value equivalence**: for every finite matrix game $A : M \to N \to \mathbb{R}$
over nonempty finite action spaces, the mixed-LP primal infimal value, mixed-LP dual supremal
value, maximin game value, and minimax game value all coincide and are simultaneously attained. -/
theorem lp_duality_matrixGame_value_eq {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] [DecidableEq M] (A : M → N → ℝ) :
    (∃ (xStar : M ⊕ Unit → ℝ) (yEqStar : Unit → ℝ) (yIneqStar : M ⊕ N → ℝ),
      LinearProgramming.IsMixedLPPrimalOptimal (matrixGameLPEqMatrix M) matrixGameLPEqRhs
        (matrixGameLPIneqMatrix A) 0 (matrixGameLPPrimalCost M) xStar ∧
      LinearProgramming.IsMixedLPDualOptimal (matrixGameLPEqMatrix M) (matrixGameLPIneqMatrix A)
        matrixGameLPEqRhs 0 (matrixGameLPPrimalCost M) yEqStar yIneqStar ∧
      matrixGameLPPrimalCost M ⬝ᵥ xStar =
        GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) ∧
      matrixGameLPEqRhs ⬝ᵥ yEqStar + (0 : M ⊕ N → ℝ) ⬝ᵥ yIneqStar =
        GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A)) ∧
    sInf ((fun x ↦ matrixGameLPPrimalCost M ⬝ᵥ x) ''
        {x | LinearProgramming.IsMixedLPPrimalFeasible (matrixGameLPEqMatrix M)
          matrixGameLPEqRhs (matrixGameLPIneqMatrix A) 0 x}) =
      sSup ((fun y : (Unit → ℝ) × (M ⊕ N → ℝ) ↦
          matrixGameLPEqRhs ⬝ᵥ y.1 + (0 : M ⊕ N → ℝ) ⬝ᵥ y.2) ''
        {y | LinearProgramming.IsMixedLPDualFeasible (matrixGameLPEqMatrix M)
          (matrixGameLPIneqMatrix A) (matrixGameLPPrimalCost M) y.1 y.2}) ∧
    sInf ((fun x ↦ matrixGameLPPrimalCost M ⬝ᵥ x) ''
        {x | LinearProgramming.IsMixedLPPrimalFeasible (matrixGameLPEqMatrix M)
          matrixGameLPEqRhs (matrixGameLPIneqMatrix A) 0 x}) =
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) := by
  obtain ⟨pStar, qStar, hs, hmin, hmax⟩ := vonNeumann_matrixGame_minimax A
  obtain ⟨hPopt, hDopt, hcostP, hcostD⟩ :=
    isMixedLPPrimalOptimal_and_dualOptimal_of_isSaddlePoint hs
  refine ⟨⟨_, _, _, hPopt, hDopt, hcostP.trans hmin.symm, hcostD.trans hmax⟩, ?_, ?_⟩
  · exact LinearProgramming.sInf_mixedLPPrimalObj_eq_sSup_mixedLPDualObj_of_feasible
      ⟨_, hPopt.isMixedLPPrimalFeasible⟩ ⟨_, _, hDopt.isMixedLPDualFeasible⟩
  · exact hPopt.dotProduct_eq_sInf.symm.trans (hcostP.trans hmax)

end MatrixGameLP

/-! ### Yao's minimax principle for randomized algorithms and cost kernels -/

section YaoMinimax

/-- Expected cost $\mathbb{E}_{a \sim \nu,\, x \sim \mu}[\mathrm{cost}(a, x)] =
\sum_{a \in \mathcal{A}} \sum_{x \in \mathcal{X}} \nu(a)\,\mathrm{cost}(a, x)\,\mu(x)$ of a
randomized algorithm $\nu \in \Delta(\mathcal{A})$ against an input distribution
$\mu \in \Delta(\mathcal{X})$. -/
noncomputable def expectedCost {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (ν : Convexity.StdSimplex ℝ 𝓐) (μ : Convexity.StdSimplex ℝ 𝓧) : ℝ :=
  ∑ a, ∑ x, ν.weights a * cost a x * μ.weights x

/-- Definitional equality for `expectedCost`. -/
theorem expectedCost_def {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧] (cost : 𝓐 → 𝓧 → ℝ) :
    expectedCost cost =
      fun (ν : Convexity.StdSimplex ℝ 𝓐) (μ : Convexity.StdSimplex ℝ 𝓧) ↦
        ∑ a, ∑ x, ν.weights a * cost a x * μ.weights x := by
  rfl

/-- `expectedCost` coincides with `GameTheory.matrixBilinearPayoff`. -/
theorem expectedCost_eq_matrixBilinearPayoff {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (ν : Convexity.StdSimplex ℝ 𝓐) (μ : Convexity.StdSimplex ℝ 𝓧) :
    expectedCost cost ν μ = GameTheory.matrixBilinearPayoff cost ν μ := by
  rfl

/-- Expected cost of a deterministic algorithm `StdSimplex.single a` on input distribution `μ`. -/
@[simp, grind =]
theorem expectedCost_single_left {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (a : 𝓐) (μ : Convexity.StdSimplex ℝ 𝓧) :
    expectedCost cost (Convexity.StdSimplex.single a) μ = ∑ x, cost a x * μ.weights x :=
  GameTheory.matrixBilinearPayoff_single_left cost a μ

/-- Expected cost of randomized algorithm `ν` on a single deterministic input
`StdSimplex.single x`. -/
@[simp, grind =]
theorem expectedCost_single_right {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (ν : Convexity.StdSimplex ℝ 𝓐) (x : 𝓧) :
    expectedCost cost ν (Convexity.StdSimplex.single x) = ∑ a, ν.weights a * cost a x :=
  GameTheory.matrixBilinearPayoff_single_right cost ν x

/-- Expected cost of deterministic algorithm `a` on deterministic input `x` is `cost a x`. -/
@[simp (high), grind =]
theorem expectedCost_single_single {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (a : 𝓐) (x : 𝓧) :
    expectedCost cost (Convexity.StdSimplex.single a) (Convexity.StdSimplex.single x) = cost a x :=
  GameTheory.matrixBilinearPayoff_single_single cost a x

/-- Canonical map from `Convexity.StdSimplex ℝ α` to `PMF α` on a finite type `α`. -/
noncomputable def stdSimplexToPMF {α : Type*} [Fintype α] (s : Convexity.StdSimplex ℝ α) : PMF α :=
  (ProbabilityTheory.isProbDist_weights s).toPMF

/-- Definitional equality for `stdSimplexToPMF`. -/
theorem stdSimplexToPMF_def {α : Type*} [Fintype α] (s : Convexity.StdSimplex ℝ α) :
    stdSimplexToPMF s = (ProbabilityTheory.isProbDist_weights s).toPMF := by
  rfl

/-- Real probability mass of `stdSimplexToPMF s` at `a` equals `s.weights a`. -/
@[simp, grind =]
theorem toReal_stdSimplexToPMF_apply {α : Type*} [Fintype α]
    (s : Convexity.StdSimplex ℝ α) (a : α) :
    (stdSimplexToPMF s a).toReal = s.weights a :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply _ a

/-- Canonical map from `PMF α` to `Convexity.StdSimplex ℝ α` on a finite type `α`. -/
noncomputable def pmfToStdSimplex {α : Type*} [Fintype α] (P : PMF α) :
    Convexity.StdSimplex ℝ α where
  weights := Finsupp.equivFunOnFinite.symm P.toProbDist
  nonneg a := P.isProbDist_toProbDist.nonneg a
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact P.isProbDist_toProbDist.sum_eq_one

/-- Definitional equality for `pmfToStdSimplex`. -/
theorem pmfToStdSimplex_def {α : Type*} [Fintype α] (P : PMF α) :
    pmfToStdSimplex P =
      { weights := Finsupp.equivFunOnFinite.symm P.toProbDist
        nonneg := fun a ↦ P.isProbDist_toProbDist.nonneg a
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact P.isProbDist_toProbDist.sum_eq_one } := by
  rfl

/-- Weight of `pmfToStdSimplex P` at `a` equals `(P a).toReal`. -/
@[simp, grind =]
theorem weights_pmfToStdSimplex_apply {α : Type*} [Fintype α] (P : PMF α) (a : α) :
    (pmfToStdSimplex P).weights a = (P a).toReal := by
  rfl

/-- Left-inverse law between `stdSimplexToPMF` and `pmfToStdSimplex`. -/
@[simp]
theorem stdSimplexToPMF_pmfToStdSimplex {α : Type*} [Fintype α] (P : PMF α) :
    stdSimplexToPMF (pmfToStdSimplex P) = P :=
  P.toPMF_toProbDist

/-- Right-inverse law between `pmfToStdSimplex` and `stdSimplexToPMF`. -/
@[simp]
theorem pmfToStdSimplex_stdSimplexToPMF {α : Type*} [Fintype α]
    (s : Convexity.StdSimplex ℝ α) :
    pmfToStdSimplex (stdSimplexToPMF s) = s := by
  ext a
  exact toReal_stdSimplexToPMF_apply s a

/-- Canonical equivalence `Convexity.StdSimplex ℝ α ≃ PMF α` on any finite type `α`. -/
noncomputable def stdSimplexEquivPMF (α : Type*) [Fintype α] :
    Convexity.StdSimplex ℝ α ≃ PMF α where
  toFun := stdSimplexToPMF
  invFun := pmfToStdSimplex
  left_inv := pmfToStdSimplex_stdSimplexToPMF
  right_inv := stdSimplexToPMF_pmfToStdSimplex

/-- Forward application formula for `stdSimplexEquivPMF`. -/
@[simp]
theorem stdSimplexEquivPMF_apply {α : Type*} [Fintype α] (s : Convexity.StdSimplex ℝ α) :
    stdSimplexEquivPMF α s = stdSimplexToPMF s := by
  rfl

/-- Inverse application formula for `stdSimplexEquivPMF`. -/
@[simp]
theorem stdSimplexEquivPMF_symm_apply {α : Type*} [Fintype α] (P : PMF α) :
    (stdSimplexEquivPMF α).symm P = pmfToStdSimplex P := by
  rfl

/-- Expected cost of a `PMF`-valued randomized algorithm `ν : PMF 𝓐` against an input distribution
`μ : PMF 𝓧`. -/
noncomputable def expectedCostPMF {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (ν : PMF 𝓐) (μ : PMF 𝓧) : ℝ :=
  ∑ a, ∑ x, (ν a).toReal * cost a x * (μ x).toReal

/-- Definitional equality for `expectedCostPMF`. -/
theorem expectedCostPMF_def {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧] (cost : 𝓐 → 𝓧 → ℝ) :
    expectedCostPMF cost =
      fun (ν : PMF 𝓐) (μ : PMF 𝓧) ↦ ∑ a, ∑ x, (ν a).toReal * cost a x * (μ x).toReal := by
  rfl

/-- `expectedCostPMF` reduces directly to `expectedCost` via `pmfToStdSimplex`. -/
theorem expectedCostPMF_eq_expectedCost {𝓐 𝓧 : Type*} [Fintype 𝓐] [Fintype 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (ν : PMF 𝓐) (μ : PMF 𝓧) :
    expectedCostPMF cost ν μ = expectedCost cost (pmfToStdSimplex ν) (pmfToStdSimplex μ) := by
  rfl

/-- **Yao's two-sided expected-cost inequality**: for any input distribution
$\mu \in \Delta(\mathcal{X})$ and any randomized algorithm $\nu \in \Delta(\mathcal{A})$,
$\min_{a \in \mathcal{A}} \mathbb{E}_{x \sim \mu}[\mathrm{cost}(a, x)] \le
\mathbb{E}_{a \sim \nu,\, x \sim \mu}[\mathrm{cost}(a, x)] \le
\max_{x \in \mathcal{X}} \mathbb{E}_{a \sim \nu}[\mathrm{cost}(a, x)]$. -/
theorem yao_minimax_randomized_lowerBound {𝓐 𝓧 : Type*}
    [Fintype 𝓐] [Fintype 𝓧] [Nonempty 𝓐] [Nonempty 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (ν : Convexity.StdSimplex ℝ 𝓐) (μ : Convexity.StdSimplex ℝ 𝓧) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * μ.weights x) ≤
      expectedCost cost ν μ ∧
    expectedCost cost ν μ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, ν.weights a * cost a x) :=
  ⟨inf'_le_matrixBilinearPayoff cost ν μ, matrixBilinearPayoff_le_sup' cost ν μ⟩

/-- **Yao's distributional lower bound for randomized algorithms**: for ANY input distribution
$\mu \in \Delta(\mathcal{X})$ and ANY randomized algorithm $\nu \in \Delta(\mathcal{A})$, the best
deterministic algorithm's expected cost under $\mu$ lower-bounds the worst-case expected cost of
$\nu$. -/
theorem yao_minimax_distributional_le_worstCase {𝓐 𝓧 : Type*}
    [Fintype 𝓐] [Fintype 𝓧] [Nonempty 𝓐] [Nonempty 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (ν : Convexity.StdSimplex ℝ 𝓐) (μ : Convexity.StdSimplex ℝ 𝓧) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * μ.weights x) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, ν.weights a * cost a x) :=
  (yao_minimax_randomized_lowerBound cost ν μ).1.trans
    (yao_minimax_randomized_lowerBound cost ν μ).2

/-- **Yao's minimax principle (exact equality on finite domains)**:
$\sup_{\mu \in \Delta(\mathcal{X})} \min_{a \in \mathcal{A}} \mathbb{E}_{x \sim
\mu}[\mathrm{cost}(a, x)] =
\inf_{\nu \in \Delta(\mathcal{A})} \max_{x \in \mathcal{X}} \mathbb{E}_{a \sim \nu}[\mathrm{cost}(a,
  x)]$. -/
theorem yao_minimax_eq {𝓐 𝓧 : Type*}
    [Fintype 𝓐] [Fintype 𝓧] [Nonempty 𝓐] [Nonempty 𝓧] (cost : 𝓐 → 𝓧 → ℝ) :
    (⨆ μ : Convexity.StdSimplex ℝ 𝓧,
        Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * μ.weights x)) =
      (⨅ ν : Convexity.StdSimplex ℝ 𝓐,
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, ν.weights a * cost a x)) :=
  vonNeumann_matrixGame_pureExtremum_eq cost

/-- **Yao's minimax principle with simultaneous optimal randomized algorithm and hard input
distribution**: there exist $\nu^* \in \Delta(\mathcal{A})$ and $\mu^* \in \Delta(\mathcal{X})$
attaining both sides of Yao's minimax equality. -/
theorem exists_yao_minimax_optimal {𝓐 𝓧 : Type*}
    [Fintype 𝓐] [Fintype 𝓧] [Nonempty 𝓐] [Nonempty 𝓧] (cost : 𝓐 → 𝓧 → ℝ) :
    ∃ νStar : Convexity.StdSimplex ℝ 𝓐, ∃ μStar : Convexity.StdSimplex ℝ 𝓧,
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * μStar.weights x) =
        expectedCost cost νStar μStar ∧
      expectedCost cost νStar μStar =
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, νStar.weights a * cost a x) ∧
      (⨆ μ : Convexity.StdSimplex ℝ 𝓧,
          Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * μ.weights x)) =
        expectedCost cost νStar μStar ∧
      expectedCost cost νStar μStar =
        (⨅ ν : Convexity.StdSimplex ℝ 𝓐,
          Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, ν.weights a * cost a x)) := by
  obtain ⟨νStar, μStar, hs, hsup_eq, hinf_eq⟩ := exists_saddlePoint_pureExtremum_eq cost
  obtain ⟨hworst, hbest⟩ := matrixGame_saddlePoint_pure_extremum_eq hs
  exact ⟨νStar, μStar, hbest, hworst.symm, hsup_eq, hinf_eq⟩

/-- **Yao's distributional lower bound over `PMF`**: for any input distribution `μ : PMF 𝓧` and
any randomized algorithm `ν : PMF 𝓐`, the best deterministic expected cost under `μ` lower-bounds
the worst-case expected cost of `ν`. -/
theorem yao_minimax_randomized_lowerBound_pmf {𝓐 𝓧 : Type*}
    [Fintype 𝓐] [Fintype 𝓧] [Nonempty 𝓐] [Nonempty 𝓧]
    (cost : 𝓐 → 𝓧 → ℝ) (ν : PMF 𝓐) (μ : PMF 𝓧) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * (μ x).toReal) ≤
      expectedCostPMF cost ν μ ∧
    expectedCostPMF cost ν μ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, (ν a).toReal * cost a x) :=
  yao_minimax_randomized_lowerBound cost (pmfToStdSimplex ν) (pmfToStdSimplex μ)

/-- **Yao's minimax principle over `PMF`**:
$\sup_{\mu : \mathrm{PMF}\,\mathcal{X}} \min_{a \in \mathcal{A}} \mathbb{E}_{x \sim
\mu}[\mathrm{cost}(a, x)] =
\inf_{\nu : \mathrm{PMF}\,\mathcal{A}} \max_{x \in \mathcal{X}} \mathbb{E}_{a \sim
\nu}[\mathrm{cost}(a, x)]$. -/
theorem yao_minimax_eq_pmf {𝓐 𝓧 : Type*}
    [Fintype 𝓐] [Fintype 𝓧] [Nonempty 𝓐] [Nonempty 𝓧] (cost : 𝓐 → 𝓧 → ℝ) :
    (⨆ μ : PMF 𝓧,
        Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * (μ x).toReal)) =
      (⨅ ν : PMF 𝓐,
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, (ν a).toReal * cost a x)) := by
  have h1 : (⨆ μ : Convexity.StdSimplex ℝ 𝓧,
      Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ ∑ x, cost a x * (stdSimplexEquivPMF 𝓧 μ x).toReal)) =
      (⨆ μ : PMF 𝓧,
        Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * (μ x).toReal)) :=
    (stdSimplexEquivPMF 𝓧).iSup_comp
      (g := fun μ : PMF 𝓧 ↦
        Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ x, cost a x * (μ x).toReal))
  have h2 : (⨅ ν : Convexity.StdSimplex ℝ 𝓐,
      Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ ∑ a, (stdSimplexEquivPMF 𝓐 ν a).toReal * cost a x)) =
      (⨅ ν : PMF 𝓐,
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, (ν a).toReal * cost a x)) :=
    (stdSimplexEquivPMF 𝓐).iInf_comp
      (g := fun ν : PMF 𝓐 ↦
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ∑ a, (ν a).toReal * cost a x))
  rw [← h1, ← h2]
  simpa only [stdSimplexEquivPMF_apply, toReal_stdSimplexToPMF_apply] using yao_minimax_eq cost

end YaoMinimax

/-! ### Concrete `Fin 2` witnesses for Matching Pennies and Yao lower-bound sharpness -/

section BilinearSaddleWitnesses

/-- Two-bit guessing cost kernel on `Fin 2 × Fin 2` assigning cost `0` when algorithm `a` matches
input `x` (`a = x`) and cost `1` on mismatch (`a ≠ x`). -/
def yaoBitGuessCost (a x : Fin 2) : ℝ :=
  if a = x then 0 else 1

/-- Definitional equality for `yaoBitGuessCost`. -/
theorem yaoBitGuessCost_def :
    yaoBitGuessCost = fun (a x : Fin 2) ↦ if a = x then 0 else 1 := by
  rfl

/-- Entrywise evaluation of `yaoBitGuessCost`. -/
@[simp, grind =]
theorem yaoBitGuessCost_apply (a x : Fin 2) :
    yaoBitGuessCost a x = if a = x then 0 else 1 := by
  rfl

private lemma yaoBitGuessCost_det_worstCase (a : Fin 2) :
    Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 ↦ yaoBitGuessCost a x) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_
    fin_cases a <;> fin_cases x <;> norm_num [yaoBitGuessCost_apply]
  · calc (1 : ℝ) = yaoBitGuessCost a (a + 1) := by
          fin_cases a <;> norm_num [yaoBitGuessCost_apply]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 ↦ yaoBitGuessCost a x) :=
          Finset.le_sup' (fun x : Fin 2 ↦ yaoBitGuessCost a x) (Finset.mem_univ (a + 1))

private lemma yaoBitGuessCost_barycenter_input (a : Fin 2) :
    ∑ x : Fin 2, yaoBitGuessCost a x *
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights x = 1 / 2 := by
  fin_cases a <;>
    simp [Fin.sum_univ_two, Convexity.StdSimplex.weights_barycenter_apply, yaoBitGuessCost_apply]

private lemma yaoBitGuessCost_barycenter_alg (x : Fin 2) :
    ∑ a : Fin 2, (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights a *
        yaoBitGuessCost a x = 1 / 2 := by
  fin_cases x <;>
    simp [Fin.sum_univ_two, Convexity.StdSimplex.weights_barycenter_apply, yaoBitGuessCost_apply]

/-- Nontrivial `Fin 2` witnesses for von Neumann's minimax theorem, LP duality, and Yao's minimax
principle (kept `private` to avoid polluting the public `PaperLib` API). -/
private theorem exists_nontrivial_bilinearSaddle_witnesses :
    Nontrivial (Fin 2) ∧
    IsSaddlePointOn Set.univ Set.univ
      (GameTheory.matrixBilinearPayoff GameTheory.matchingPenniesMatrix)
      Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter ∧
    GameTheory.matrixBilinearPayoff GameTheory.matchingPenniesMatrix
      Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter = 0 ∧
    (∀ i : Fin 2, GameTheory.matrixBilinearPayoff GameTheory.matchingPenniesMatrix
        Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter ≤
      ∑ j, GameTheory.matchingPenniesMatrix i j *
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights j) ∧
    (∀ j : Fin 2, ∑ i,
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights i *
          GameTheory.matchingPenniesMatrix i j ≤
      GameTheory.matrixBilinearPayoff GameTheory.matchingPenniesMatrix
        Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter) ∧
    (∃ (xStar : Fin 2 ⊕ Unit → ℝ) (yEqStar : Unit → ℝ) (yIneqStar : Fin 2 ⊕ Fin 2 → ℝ),
      LinearProgramming.IsMixedLPPrimalOptimal (matrixGameLPEqMatrix (Fin 2)) matrixGameLPEqRhs
        (matrixGameLPIneqMatrix GameTheory.matchingPenniesMatrix) 0
        (matrixGameLPPrimalCost (Fin 2)) xStar ∧
      LinearProgramming.IsMixedLPDualOptimal (matrixGameLPEqMatrix (Fin 2))
        (matrixGameLPIneqMatrix GameTheory.matchingPenniesMatrix) matrixGameLPEqRhs 0
        (matrixGameLPPrimalCost (Fin 2)) yEqStar yIneqStar ∧
      matrixGameLPPrimalCost (Fin 2) ⬝ᵥ xStar = 0 ∧
      matrixGameLPEqRhs ⬝ᵥ yEqStar + (0 : Fin 2 ⊕ Fin 2 → ℝ) ⬝ᵥ yIneqStar = 0) ∧
    (∀ a : Fin 2,
      Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 ↦ yaoBitGuessCost a x) = 1) ∧
    Finset.univ.inf' Finset.univ_nonempty
      (fun a : Fin 2 ↦ ∑ x : Fin 2, yaoBitGuessCost a x *
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights x) = 1 / 2 ∧
    Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin 2 ↦ ∑ a : Fin 2,
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights a *
          yaoBitGuessCost a x) = 1 / 2 ∧
    expectedCost yaoBitGuessCost Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter =
      1 / 2 := by
  have hs := GameTheory.isSaddlePointOn_matchingPenniesMatrix_barycenter
  have hval : GameTheory.matrixBilinearPayoff GameTheory.matchingPenniesMatrix
      Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter = 0 :=
    GameTheory.matrixBilinearPayoff_matchingPenniesMatrix_barycenter_left _
  obtain ⟨hrow, hcol⟩ := isSaddlePoint_matrixGame_iff_bestResponse.mp hs
  obtain ⟨hPopt, hDopt, hcostP, hcostD⟩ :=
    isMixedLPPrimalOptimal_and_dualOptimal_of_isSaddlePoint hs
  have hyao_inf : Finset.univ.inf' Finset.univ_nonempty
      (fun a : Fin 2 ↦ ∑ x : Fin 2, yaoBitGuessCost a x *
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights x) = 1 / 2 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun a _ ↦ (yaoBitGuessCost_barycenter_input a).ge)
    exact (Finset.inf'_le
      (fun a : Fin 2 ↦ ∑ x : Fin 2, yaoBitGuessCost a x *
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights x)
      (Finset.mem_univ (0 : Fin 2))).trans (yaoBitGuessCost_barycenter_input 0).le
  have hyao_sup : Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin 2 ↦ ∑ a : Fin 2,
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights a *
          yaoBitGuessCost a x) = 1 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ (yaoBitGuessCost_barycenter_alg x).le) ?_
    exact (yaoBitGuessCost_barycenter_alg 0).ge.trans
      (Finset.le_sup'
        (fun x : Fin 2 ↦ ∑ a : Fin 2,
          (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights a *
            yaoBitGuessCost a x)
        (Finset.mem_univ (0 : Fin 2)))
  have hyao_exp : expectedCost yaoBitGuessCost
      Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter = 1 / 2 := by
    rw [expectedCost_eq_matrixBilinearPayoff, matrixBilinearPayoff_eq_sum_col]
    simp_rw [yaoBitGuessCost_barycenter_alg, ← Finset.mul_sum,
      (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).total_of_fintype, mul_one]
  exact ⟨inferInstance, hs, hval, hrow, hcol,
    ⟨_, _, _, hPopt, hDopt, hcostP.trans hval, hcostD.trans hval⟩,
    yaoBitGuessCost_det_worstCase, hyao_inf, hyao_sup, hyao_exp⟩

end BilinearSaddleWitnesses

end PaperLib.Optimization.BilinearSaddle

end
