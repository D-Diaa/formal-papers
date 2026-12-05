module

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Unstaggered Central Projections and Space-Time Balance

Reusable 2D Cartesian finite-volume unstaggered central (UC) projection operators, quadrature
derivations, quadratic exactness, space-time divergence-balance identities, and well-balanced
error-function step invariance on canonical real modules and Banach spaces:

1. **2D grid operators and projections** (`\label{def:uc-proj-averages-projections}`):
   `avgX`, `avgY`, `stagAvgX`, `stagAvgY`, `jumpX`, `jumpY`, `stagJumpX`, `stagJumpY`,
   `forwardDiffX`, `forwardDiffY`, `forwardProj2D`, `backwardProj2D` over `[AddCommGroup E]` /
   `[Module ℝ E]`.
2. **Quadratic exactness** (`\label{thm:uc-proj-quadratic-exact}`):
   `forwardProj2D_quadratic` and `backwardProj2D_quadratic` over `ℝ` for bivariate quadratics.
3. **Exact 2D Lebesgue integral derivation** (`\label{thm:uc-proj-quadrature}`):
   `cellRecon2D`, `stagRecon2D`, `forwardProj2D_eq_sum_integral`, and
   `backwardProj2D_eq_sum_integral` over `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]`,
   `[CompleteSpace E]`.
4. **Exact 2D space-time divergence-balance identity** (`\label{thm:uc-proj-spacetime-balance}`):
   `spacetime_divergence_integral_eq`, `spacetime_balance_integral_eq`, and
   `spacetime_cellAverage_balance_eq` for $C^1$ fields satisfying $w_t + F_x + G_y = S$ on
   $[x_0, x_1] \times [y_0, y_1] \times [t_0, t_1]$.
5. **General well-balanced error-function step theorem** (`\label{thm:uc-proj-well-balanced-step}`):
   `ucErrorPredictor`, `ucErrorEvolution`, `ucErrorBackward`, and `ucWellBalancedStep` preserving
   zero perturbation for $k$-step `Nat.iterate`.

## Main declarations

- `PaperLib.NumericalAnalysis.FiniteVolume`: `avgX`, `avgY`, `stagAvgX`, `stagAvgY`, `jumpX`,
  `jumpY`, `stagJumpX`, `stagJumpY`, `forwardDiffX`, `forwardDiffY`, `forwardProj2D`,
  `backwardProj2D`, `forwardProj2D_zero`, `backwardProj2D_zero`, `forwardProj2D_const`,
  `backwardProj2D_const`, `forwardProj2D_add`, `forwardProj2D_smul`, `backwardProj2D_add`,
  `backwardProj2D_smul`, `forwardProj2D_quadratic`, `backwardProj2D_quadratic`, `cellRecon2D`,
  `stagRecon2D`, `forwardProj2D_eq_sum_integral`, `backwardProj2D_eq_sum_integral`,
  `spacetime_divergence_integral_eq`, `spacetime_balance_integral_eq`,
  `spacetime_cellAverage_balance_eq`, `ucErrorPredictor`, `ucErrorEvolution`, `ucErrorBackward`,
  `ucWellBalancedStep`, `ucErrorPredictor_zero`, `ucErrorEvolution_zero`,
  `ucErrorBackward_zero`, `ucWellBalancedStep_zero`, `ucWellBalancedStep_iterate_zero`.

## References

- G.-S. Jiang and E. Tadmor, *Nonoscillatory Central Schemes for Multidimensional Hyperbolic
  Conservation Laws*, SIAM J. Sci. Comput. **19** (1998), doi:10.1137/s106482759631041x.
- R. Touma, U. Koley, and C. Klingenberg, *Well-Balanced Unstaggered Central Schemes for the
  Euler Equations with Gravitation*, SIAM J. Sci. Comput. **38** (2016),
  doi:10.1137/140992667.
- R. Touma and S. Khankan, *Well-balanced unstaggered central schemes for one and
  two-dimensional shallow water equation systems*, Appl. Math. Comput. **218** (2011),
  doi:10.1016/j.amc.2011.11.059.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002,
  doi:10.1017/cbo9780511791253.
- R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems*, SIAM, 2007, doi:10.1137/1.9780898717839.
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis.FiniteVolume

open _root_.NumericalAnalysis.FiniteVolume

/-! ### 1. 2D Averages, Jumps, Forward Differences, and Projections -/

section GridOperators

section GridJumps

variable {E : Type*} [AddCommGroup E]

/-- Horizontal primal cell-interface jump $u_{i+1,j} - u_{i,j}$. -/
def jumpX (u : ℤ → ℤ → E) (i j : ℤ) : E := u (i + 1) j - u i j

/-- Vertical primal cell-interface jump $u_{i,j+1} - u_{i,j}$. -/
def jumpY (u : ℤ → ℤ → E) (i j : ℤ) : E := u i (j + 1) - u i j

/-- Horizontal staggered jump $v_{i,j} - v_{i-1,j}$ across primal center $x_i$. -/
def stagJumpX (v : ℤ → ℤ → E) (i j : ℤ) : E := v i j - v (i - 1) j

/-- Vertical staggered jump $v_{i,j} - v_{i,j-1}$ across primal center $y_j$. -/
def stagJumpY (v : ℤ → ℤ → E) (i j : ℤ) : E := v i j - v i (j - 1)

theorem jumpX_def (u : ℤ → ℤ → E) (i j : ℤ) : jumpX u i j = u (i + 1) j - u i j := by rfl

theorem jumpY_def (u : ℤ → ℤ → E) (i j : ℤ) : jumpY u i j = u i (j + 1) - u i j := by rfl

theorem stagJumpX_def (v : ℤ → ℤ → E) (i j : ℤ) :
    stagJumpX v i j = v i j - v (i - 1) j := by rfl

theorem stagJumpY_def (v : ℤ → ℤ → E) (i j : ℤ) :
    stagJumpY v i j = v i j - v i (j - 1) := by rfl

/-- Staggered horizontal jump equals the shifted primal horizontal jump. -/
theorem stagJumpX_eq_jumpX (v : ℤ → ℤ → E) (i j : ℤ) :
    stagJumpX v i j = jumpX v (i - 1) j := by rw [stagJumpX_def, jumpX_def, sub_add_cancel]

/-- Staggered vertical jump equals the shifted primal vertical jump. -/
theorem stagJumpY_eq_jumpY (v : ℤ → ℤ → E) (i j : ℤ) :
    stagJumpY v i j = jumpY v i (j - 1) := by rw [stagJumpY_def, jumpY_def, sub_add_cancel]

@[simp, grind =] theorem jumpX_zero (i j : ℤ) :
    jumpX (0 : ℤ → ℤ → E) i j = 0 := by simp [jumpX]

@[simp, grind =] theorem jumpY_zero (i j : ℤ) :
    jumpY (0 : ℤ → ℤ → E) i j = 0 := by simp [jumpY]

@[simp, grind =] theorem stagJumpX_zero (i j : ℤ) :
    stagJumpX (0 : ℤ → ℤ → E) i j = 0 := by rw [stagJumpX_eq_jumpX]; simp

@[simp, grind =] theorem stagJumpY_zero (i j : ℤ) :
    stagJumpY (0 : ℤ → ℤ → E) i j = 0 := by rw [stagJumpY_eq_jumpY]; simp

@[simp] theorem jumpX_const (c : E) (i j : ℤ) : jumpX (fun _ _ ↦ c) i j = 0 := by simp [jumpX]

@[simp] theorem jumpY_const (c : E) (i j : ℤ) : jumpY (fun _ _ ↦ c) i j = 0 := by simp [jumpY]

@[simp] theorem stagJumpX_const (c : E) (i j : ℤ) :
    stagJumpX (fun _ _ ↦ c) i j = 0 := by simp [stagJumpX_eq_jumpX]

@[simp] theorem stagJumpY_const (c : E) (i j : ℤ) :
    stagJumpY (fun _ _ ↦ c) i j = 0 := by simp [stagJumpY_eq_jumpY]

@[simp, grind =] theorem jumpX_add (u₁ u₂ : ℤ → ℤ → E) (i j : ℤ) :
    jumpX (u₁ + u₂) i j = jumpX u₁ i j + jumpX u₂ i j := by simp [jumpX]; abel

@[simp, grind =] theorem jumpY_add (u₁ u₂ : ℤ → ℤ → E) (i j : ℤ) :
    jumpY (u₁ + u₂) i j = jumpY u₁ i j + jumpY u₂ i j := by simp [jumpY]; abel

@[simp, grind =] theorem stagJumpX_add (v₁ v₂ : ℤ → ℤ → E) (i j : ℤ) :
    stagJumpX (v₁ + v₂) i j = stagJumpX v₁ i j + stagJumpX v₂ i j := by
  simp only [stagJumpX_eq_jumpX, jumpX_add]

@[simp, grind =] theorem stagJumpY_add (v₁ v₂ : ℤ → ℤ → E) (i j : ℤ) :
    stagJumpY (v₁ + v₂) i j = stagJumpY v₁ i j + stagJumpY v₂ i j := by
  simp only [stagJumpY_eq_jumpY, jumpY_add]

end GridJumps

section GridModuleOps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Horizontal primal cell-interface average $\frac{1}{2}(u_{i,j} + u_{i+1,j})$. -/
def avgX (u : ℤ → ℤ → E) (i j : ℤ) : E := (1 / 2 : ℝ) • (u i j + u (i + 1) j)

/-- Vertical primal cell-interface average $\frac{1}{2}(u_{i,j} + u_{i,j+1})$. -/
def avgY (u : ℤ → ℤ → E) (i j : ℤ) : E := (1 / 2 : ℝ) • (u i j + u i (j + 1))

/-- Horizontal staggered average $\frac{1}{2}(v_{i-1,j} + v_{i,j})$ centered at $x_i$. -/
def stagAvgX (v : ℤ → ℤ → E) (i j : ℤ) : E := (1 / 2 : ℝ) • (v (i - 1) j + v i j)

/-- Vertical staggered average $\frac{1}{2}(v_{i,j-1} + v_{i,j})$ centered at $y_j$. -/
def stagAvgY (v : ℤ → ℤ → E) (i j : ℤ) : E := (1 / 2 : ℝ) • (v i (j - 1) + v i j)

/-- Forward finite difference in $x$: $\Delta x^{-1}(u_{i+1,j} - u_{i,j})$. -/
def forwardDiffX (dx : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) : E := dx⁻¹ • (u (i + 1) j - u i j)

/-- Forward finite difference in $y$: $\Delta y^{-1}(u_{i,j+1} - u_{i,j})$. -/
def forwardDiffY (dy : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) : E := dy⁻¹ • (u i (j + 1) - u i j)

theorem avgX_def (u : ℤ → ℤ → E) (i j : ℤ) :
    avgX u i j = (1 / 2 : ℝ) • (u i j + u (i + 1) j) := by rfl

theorem avgY_def (u : ℤ → ℤ → E) (i j : ℤ) :
    avgY u i j = (1 / 2 : ℝ) • (u i j + u i (j + 1)) := by rfl

theorem stagAvgX_def (v : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgX v i j = (1 / 2 : ℝ) • (v (i - 1) j + v i j) := by rfl

theorem stagAvgY_def (v : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgY v i j = (1 / 2 : ℝ) • (v i (j - 1) + v i j) := by rfl

theorem forwardDiffX_def (dx : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffX dx u i j = dx⁻¹ • (u (i + 1) j - u i j) := by rfl

theorem forwardDiffY_def (dy : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffY dy u i j = dy⁻¹ • (u i (j + 1) - u i j) := by rfl

/-- Staggered horizontal average equals the shifted primal horizontal average. -/
theorem stagAvgX_eq_avgX (v : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgX v i j = avgX v (i - 1) j := by rw [stagAvgX_def, avgX_def, sub_add_cancel]

/-- Staggered vertical average equals the shifted primal vertical average. -/
theorem stagAvgY_eq_avgY (v : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgY v i j = avgY v i (j - 1) := by rw [stagAvgY_def, avgY_def, sub_add_cancel]

/-- Relation between `forwardDiffX` and `jumpX`. -/
theorem forwardDiffX_eq_smul_jumpX (dx : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffX dx u i j = dx⁻¹ • jumpX u i j := by rfl

/-- Relation between `forwardDiffY` and `jumpY`. -/
theorem forwardDiffY_eq_smul_jumpY (dy : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffY dy u i j = dy⁻¹ • jumpY u i j := by rfl

/-- Slice compatibility between `forwardDiffX` and 1D `forwardDiff`. -/
theorem forwardDiffX_eq_forwardDiff (dx : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffX dx u i j = forwardDiff dx (fun k ↦ u k j) i := by
  rw [forwardDiffX_def, forwardDiff_def]

/-- Slice compatibility between `forwardDiffY` and 1D `forwardDiff`. -/
theorem forwardDiffY_eq_forwardDiff (dy : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffY dy u i j = forwardDiff dy (fun l ↦ u i l) j := by
  rw [forwardDiffY_def, forwardDiff_def]

@[simp, grind =] theorem avgX_zero (i j : ℤ) : avgX (0 : ℤ → ℤ → E) i j = 0 := by simp [avgX]

@[simp, grind =] theorem avgY_zero (i j : ℤ) : avgY (0 : ℤ → ℤ → E) i j = 0 := by simp [avgY]

@[simp, grind =] theorem stagAvgX_zero (i j : ℤ) :
    stagAvgX (0 : ℤ → ℤ → E) i j = 0 := by rw [stagAvgX_eq_avgX]; simp

@[simp, grind =] theorem stagAvgY_zero (i j : ℤ) :
    stagAvgY (0 : ℤ → ℤ → E) i j = 0 := by rw [stagAvgY_eq_avgY]; simp

@[simp, grind =] theorem forwardDiffX_zero (dx : ℝ) (i j : ℤ) :
    forwardDiffX dx (0 : ℤ → ℤ → E) i j = 0 := by simp [forwardDiffX]

@[simp, grind =] theorem forwardDiffY_zero (dy : ℝ) (i j : ℤ) :
    forwardDiffY dy (0 : ℤ → ℤ → E) i j = 0 := by simp [forwardDiffY]

@[simp] theorem avgX_const (c : E) (i j : ℤ) : avgX (fun _ _ ↦ c) i j = c := by
  rw [avgX_def, ← two_smul ℝ c, smul_smul]; norm_num

@[simp] theorem avgY_const (c : E) (i j : ℤ) : avgY (fun _ _ ↦ c) i j = c := by
  rw [avgY_def, ← two_smul ℝ c, smul_smul]; norm_num

@[simp] theorem stagAvgX_const (c : E) (i j : ℤ) :
    stagAvgX (fun _ _ ↦ c) i j = c := by simp [stagAvgX_eq_avgX]

@[simp] theorem stagAvgY_const (c : E) (i j : ℤ) :
    stagAvgY (fun _ _ ↦ c) i j = c := by simp [stagAvgY_eq_avgY]

@[simp] theorem forwardDiffX_const (dx : ℝ) (c : E) (i j : ℤ) :
    forwardDiffX dx (fun _ _ ↦ c) i j = 0 := by simp [forwardDiffX]

@[simp] theorem forwardDiffY_const (dy : ℝ) (c : E) (i j : ℤ) :
    forwardDiffY dy (fun _ _ ↦ c) i j = 0 := by simp [forwardDiffY]

@[simp, grind =] theorem avgX_add (u₁ u₂ : ℤ → ℤ → E) (i j : ℤ) :
    avgX (u₁ + u₂) i j = avgX u₁ i j + avgX u₂ i j := by
  simp only [avgX_def, Pi.add_apply, ← smul_add]; congr 1; abel

@[simp, grind =] theorem avgY_add (u₁ u₂ : ℤ → ℤ → E) (i j : ℤ) :
    avgY (u₁ + u₂) i j = avgY u₁ i j + avgY u₂ i j := by
  simp only [avgY_def, Pi.add_apply, ← smul_add]; congr 1; abel

@[simp, grind =] theorem stagAvgX_add (v₁ v₂ : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgX (v₁ + v₂) i j = stagAvgX v₁ i j + stagAvgX v₂ i j := by simp [stagAvgX_eq_avgX]

@[simp, grind =] theorem stagAvgY_add (v₁ v₂ : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgY (v₁ + v₂) i j = stagAvgY v₁ i j + stagAvgY v₂ i j := by simp [stagAvgY_eq_avgY]

@[simp, grind =] theorem forwardDiffX_add (dx : ℝ) (u₁ u₂ : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffX dx (u₁ + u₂) i j = forwardDiffX dx u₁ i j + forwardDiffX dx u₂ i j := by
  simp only [forwardDiffX_eq_smul_jumpX, jumpX_add, smul_add]

@[simp, grind =] theorem forwardDiffY_add (dy : ℝ) (u₁ u₂ : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffY dy (u₁ + u₂) i j = forwardDiffY dy u₁ i j + forwardDiffY dy u₂ i j := by
  simp only [forwardDiffY_eq_smul_jumpY, jumpY_add, smul_add]

@[simp, grind =] theorem avgX_smul (c : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    avgX (c • u) i j = c • avgX u i j := by
  simp only [avgX_def, Pi.smul_apply, ← smul_add, smul_comm (1 / 2 : ℝ) c]

@[simp, grind =] theorem avgY_smul (c : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    avgY (c • u) i j = c • avgY u i j := by
  simp only [avgY_def, Pi.smul_apply, ← smul_add, smul_comm (1 / 2 : ℝ) c]

@[simp, grind =] theorem stagAvgX_smul (c : ℝ) (v : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgX (c • v) i j = c • stagAvgX v i j := by simp [stagAvgX_eq_avgX]

@[simp, grind =] theorem stagAvgY_smul (c : ℝ) (v : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgY (c • v) i j = c • stagAvgY v i j := by simp [stagAvgY_eq_avgY]

@[simp, grind =] theorem jumpX_smul (c : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    jumpX (c • u) i j = c • jumpX u i j := by simp [jumpX_def, smul_sub]

@[simp, grind =] theorem jumpY_smul (c : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    jumpY (c • u) i j = c • jumpY u i j := by simp [jumpY_def, smul_sub]

@[simp, grind =] theorem stagJumpX_smul (c : ℝ) (v : ℤ → ℤ → E) (i j : ℤ) :
    stagJumpX (c • v) i j = c • stagJumpX v i j := by simp [stagJumpX_eq_jumpX]

@[simp, grind =] theorem stagJumpY_smul (c : ℝ) (v : ℤ → ℤ → E) (i j : ℤ) :
    stagJumpY (c • v) i j = c • stagJumpY v i j := by simp [stagJumpY_eq_jumpY]

@[simp, grind =] theorem forwardDiffX_smul (dx c : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffX dx (c • u) i j = c • forwardDiffX dx u i j := by
  simp only [forwardDiffX_eq_smul_jumpX, jumpX_smul, smul_comm dx⁻¹ c]

@[simp, grind =] theorem forwardDiffY_smul (dy c : ℝ) (u : ℤ → ℤ → E) (i j : ℤ) :
    forwardDiffY dy (c • u) i j = c • forwardDiffY dy u i j := by
  simp only [forwardDiffY_eq_smul_jumpY, jumpY_smul, smul_comm dy⁻¹ c]

/-- Second-order forward projection from primal cell values `u` and scaled slopes `ux`, `uy`
onto the staggered cell center $(x_{i+1/2}, y_{j+1/2})$. -/
def forwardProj2D (u ux uy : ℤ → ℤ → E) (i j : ℤ) : E :=
  (1 / 2 : ℝ) • (avgX u i j + avgX u i (j + 1)) -
    (1 / 16 : ℝ) • (jumpX ux i j + jumpX ux i (j + 1)) -
    (1 / 16 : ℝ) • (jumpY uy i j + jumpY uy (i + 1) j)

/-- Second-order backward projection from staggered cell values `v` and scaled slopes `vx`, `vy`
onto the primal cell center $(x_i, y_j)$. -/
def backwardProj2D (v vx vy : ℤ → ℤ → E) (i j : ℤ) : E :=
  (1 / 2 : ℝ) • (stagAvgX v i (j - 1) + stagAvgX v i j) -
    (1 / 16 : ℝ) • (stagJumpX vx i (j - 1) + stagJumpX vx i j) -
    (1 / 16 : ℝ) • (stagJumpY vy (i - 1) j + stagJumpY vy i j)

theorem forwardProj2D_def (u ux uy : ℤ → ℤ → E) (i j : ℤ) :
    forwardProj2D u ux uy i j = (1 / 2 : ℝ) • (avgX u i j + avgX u i (j + 1)) -
      (1 / 16 : ℝ) • (jumpX ux i j + jumpX ux i (j + 1)) -
      (1 / 16 : ℝ) • (jumpY uy i j + jumpY uy (i + 1) j) := by rfl

theorem backwardProj2D_def (v vx vy : ℤ → ℤ → E) (i j : ℤ) :
    backwardProj2D v vx vy i j = (1 / 2 : ℝ) • (stagAvgX v i (j - 1) + stagAvgX v i j) -
      (1 / 16 : ℝ) • (stagJumpX vx i (j - 1) + stagJumpX vx i j) -
      (1 / 16 : ℝ) • (stagJumpY vy (i - 1) j + stagJumpY vy i j) := by rfl

/-- Symmetry between backward and forward 2D projections via a unit index shift. -/
theorem backwardProj2D_eq_forwardProj2D (v vx vy : ℤ → ℤ → E) (i j : ℤ) :
    backwardProj2D v vx vy i j = forwardProj2D v vx vy (i - 1) (j - 1) := by
  rw [backwardProj2D_def, forwardProj2D_def, stagAvgX_eq_avgX, stagAvgX_eq_avgX,
    stagJumpX_eq_jumpX, stagJumpX_eq_jumpX, stagJumpY_eq_jumpY, stagJumpY_eq_jumpY,
    sub_add_cancel, sub_add_cancel]

/-- Alternative vertical-average form of `forwardProj2D`. -/
theorem forwardProj2D_eq_avgY (u ux uy : ℤ → ℤ → E) (i j : ℤ) :
    forwardProj2D u ux uy i j = (1 / 2 : ℝ) • (avgY u i j + avgY u (i + 1) j) -
      (1 / 16 : ℝ) • (jumpX ux i j + jumpX ux i (j + 1)) -
      (1 / 16 : ℝ) • (jumpY uy i j + jumpY uy (i + 1) j) := by
  rw [forwardProj2D_def]
  have havg : avgX u i j + avgX u i (j + 1) = avgY u i j + avgY u (i + 1) j := by
    rw [avgX_def, avgX_def, avgY_def, avgY_def, ← smul_add, ← smul_add]; congr 1; abel
  rw [havg]

@[simp, grind =] theorem forwardProj2D_zero (i j : ℤ) :
    forwardProj2D (0 : ℤ → ℤ → E) 0 0 i j = 0 := by simp [forwardProj2D]

@[simp, grind =] theorem backwardProj2D_zero (i j : ℤ) :
    backwardProj2D (0 : ℤ → ℤ → E) 0 0 i j = 0 := by simp [backwardProj2D_eq_forwardProj2D]

@[simp] theorem forwardProj2D_const (c cx cy : E) (i j : ℤ) :
    forwardProj2D (fun _ _ ↦ c) (fun _ _ ↦ cx) (fun _ _ ↦ cy) i j = c := by
  rw [forwardProj2D_def, avgX_const, avgX_const, jumpX_const, jumpX_const, jumpY_const,
    jumpY_const, ← two_smul ℝ c, smul_smul]; norm_num

@[simp] theorem backwardProj2D_const (c cx cy : E) (i j : ℤ) :
    backwardProj2D (fun _ _ ↦ c) (fun _ _ ↦ cx) (fun _ _ ↦ cy) i j = c := by
  simp [backwardProj2D_eq_forwardProj2D]

@[simp] theorem forwardProj2D_const_zero_slopes (c : E) (i j : ℤ) :
    forwardProj2D (fun _ _ ↦ c) 0 0 i j = c := by
  rw [forwardProj2D_def, avgX_const, avgX_const, jumpX_zero, jumpX_zero, jumpY_zero,
    jumpY_zero, ← two_smul ℝ c, smul_smul]; norm_num

@[simp] theorem backwardProj2D_const_zero_slopes (c : E) (i j : ℤ) :
    backwardProj2D (fun _ _ ↦ c) 0 0 i j = c := by simp [backwardProj2D_eq_forwardProj2D]

@[simp, grind =] theorem forwardProj2D_add (u₁ u₂ ux₁ ux₂ uy₁ uy₂ : ℤ → ℤ → E) (i j : ℤ) :
    forwardProj2D (u₁ + u₂) (ux₁ + ux₂) (uy₁ + uy₂) i j =
      forwardProj2D u₁ ux₁ uy₁ i j + forwardProj2D u₂ ux₂ uy₂ i j := by
  simp only [forwardProj2D_def, avgX_add, jumpX_add, jumpY_add, smul_add]; abel

@[simp, grind =] theorem backwardProj2D_add (v₁ v₂ vx₁ vx₂ vy₁ vy₂ : ℤ → ℤ → E) (i j : ℤ) :
    backwardProj2D (v₁ + v₂) (vx₁ + vx₂) (vy₁ + vy₂) i j =
      backwardProj2D v₁ vx₁ vy₁ i j + backwardProj2D v₂ vx₂ vy₂ i j := by
  simp [backwardProj2D_eq_forwardProj2D]

@[simp, grind =] theorem forwardProj2D_smul (c : ℝ) (u ux uy : ℤ → ℤ → E) (i j : ℤ) :
    forwardProj2D (c • u) (c • ux) (c • uy) i j = c • forwardProj2D u ux uy i j := by
  simp only [forwardProj2D_def, avgX_smul, jumpX_smul, jumpY_smul, ← smul_add,
    smul_sub, smul_comm _ c]

@[simp, grind =] theorem backwardProj2D_smul (c : ℝ) (v vx vy : ℤ → ℤ → E) (i j : ℤ) :
    backwardProj2D (c • v) (c • vx) (c • vy) i j = c • backwardProj2D v vx vy i j := by
  simp [backwardProj2D_eq_forwardProj2D]

end GridModuleOps

end GridOperators

/-! ### 2. Quadratic Polynomial Exactness -/

section QuadraticExactness

/-- Exactness of `forwardProj2D` on bivariate quadratic polynomials
$p(x, y) = a x^2 + b x y + c y^2 + d x + e y + f$: sampling $p$ at primal cell centers
$(x_m, y_n)$ with exact scaled partial derivatives $u^x = \Delta x (2 a x + b y + d)$ and
$u^y = \Delta y (b x + 2 c y + e)$ recovers $p(x_{i+1/2}, y_{j+1/2})$ identically. -/
theorem forwardProj2D_quadratic (dx dy a b c d e f : ℝ) (i j : ℤ) :
    forwardProj2D
      (fun m n ↦ a * cellCenter dx m ^ 2 + b * cellCenter dx m * cellCenter dy n +
        c * cellCenter dy n ^ 2 + d * cellCenter dx m + e * cellCenter dy n + f)
      (fun m n ↦ dx * (2 * a * cellCenter dx m + b * cellCenter dy n + d))
      (fun m n ↦ dy * (b * cellCenter dx m + 2 * c * cellCenter dy n + e)) i j =
      a * cellRightEdge dx i ^ 2 + b * cellRightEdge dx i * cellRightEdge dy j +
        c * cellRightEdge dy j ^ 2 + d * cellRightEdge dx i + e * cellRightEdge dy j + f := by
  rw [forwardProj2D_def, avgX_def, avgX_def, jumpX_def, jumpX_def, jumpY_def, jumpY_def]
  simp only [smul_eq_mul, cellCenter_def, cellRightEdge_def, Int.cast_add, Int.cast_one]
  ring

/-- Exactness of `backwardProj2D` on bivariate quadratic polynomials
$p(x, y) = a x^2 + b x y + c y^2 + d x + e y + f$: sampling $p$ at staggered cell centers
$(x_{m+1/2}, y_{n+1/2})$ with exact scaled partial derivatives recovers $p(x_i, y_j)$
identically. -/
theorem backwardProj2D_quadratic (dx dy a b c d e f : ℝ) (i j : ℤ) :
    backwardProj2D
      (fun m n ↦ a * cellRightEdge dx m ^ 2 + b * cellRightEdge dx m * cellRightEdge dy n +
        c * cellRightEdge dy n ^ 2 + d * cellRightEdge dx m + e * cellRightEdge dy n + f)
      (fun m n ↦ dx * (2 * a * cellRightEdge dx m + b * cellRightEdge dy n + d))
      (fun m n ↦ dy * (b * cellRightEdge dx m + 2 * c * cellRightEdge dy n + e)) i j =
      a * cellCenter dx i ^ 2 + b * cellCenter dx i * cellCenter dy j +
        c * cellCenter dy j ^ 2 + d * cellCenter dx i + e * cellCenter dy j + f := by
  rw [backwardProj2D_def, stagAvgX_def, stagAvgX_def, stagJumpX_def, stagJumpX_def,
    stagJumpY_def, stagJumpY_def]
  simp only [smul_eq_mul, cellCenter_def, cellRightEdge_def, Int.cast_sub, Int.cast_one]
  ring

end QuadraticExactness

/-! ### 3. Exact 2D Lebesgue Integral Derivation -/

section ProjectionQuadrature

section ReconDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Piecewise-linear primal-cell reconstruction on cell $C_{i,j}$. -/
def cellRecon2D (dx dy : ℝ) (u ux uy : ℤ → ℤ → E) (i j : ℤ) (x y : ℝ) : E :=
  u i j + ((x - cellCenter dx i) / dx) • ux i j + ((y - cellCenter dy j) / dy) • uy i j

/-- Piecewise-linear staggered-cell reconstruction on dual cell $D_{i+1/2,j+1/2}$. -/
def stagRecon2D (dx dy : ℝ) (v vx vy : ℤ → ℤ → E) (i j : ℤ) (x y : ℝ) : E :=
  v i j + ((x - cellRightEdge dx i) / dx) • vx i j + ((y - cellRightEdge dy j) / dy) • vy i j

theorem cellRecon2D_def (dx dy : ℝ) (u ux uy : ℤ → ℤ → E) (i j : ℤ) (x y : ℝ) :
    cellRecon2D dx dy u ux uy i j x y = u i j + ((x - cellCenter dx i) / dx) • ux i j +
      ((y - cellCenter dy j) / dy) • uy i j := by rfl

theorem stagRecon2D_def (dx dy : ℝ) (v vx vy : ℤ → ℤ → E) (i j : ℤ) (x y : ℝ) :
    stagRecon2D dx dy v vx vy i j x y = v i j + ((x - cellRightEdge dx i) / dx) • vx i j +
      ((y - cellRightEdge dy j) / dy) • vy i j := by rfl

@[simp, grind =] theorem cellRecon2D_center (dx dy : ℝ) (u ux uy : ℤ → ℤ → E) (i j : ℤ) :
    cellRecon2D dx dy u ux uy i j (cellCenter dx i) (cellCenter dy j) = u i j := by
  simp [cellRecon2D]

@[simp, grind =] theorem stagRecon2D_center (dx dy : ℝ) (v vx vy : ℤ → ℤ → E) (i j : ℤ) :
    stagRecon2D dx dy v vx vy i j (cellRightEdge dx i) (cellRightEdge dy j) = v i j := by
  simp [stagRecon2D]

@[simp, grind =] theorem cellRecon2D_zero (dx dy : ℝ) (i j : ℤ) (x y : ℝ) :
    cellRecon2D dx dy (0 : ℤ → ℤ → E) 0 0 i j x y = 0 := by simp [cellRecon2D]

@[simp, grind =] theorem stagRecon2D_zero (dx dy : ℝ) (i j : ℤ) (x y : ℝ) :
    stagRecon2D dx dy (0 : ℤ → ℤ → E) 0 0 i j x y = 0 := by simp [stagRecon2D]

@[simp] theorem cellRecon2D_const (dx dy : ℝ) (c : E) (i j : ℤ) (x y : ℝ) :
    cellRecon2D dx dy (fun _ _ ↦ c) 0 0 i j x y = c := by simp [cellRecon2D]

@[simp] theorem stagRecon2D_const (dx dy : ℝ) (c : E) (i j : ℤ) (x y : ℝ) :
    stagRecon2D dx dy (fun _ _ ↦ c) 0 0 i j x y = c := by simp [stagRecon2D]

@[simp, grind =] theorem cellRecon2D_add (dx dy : ℝ) (u₁ u₂ ux₁ ux₂ uy₁ uy₂ : ℤ → ℤ → E)
    (i j : ℤ) (x y : ℝ) :
    cellRecon2D dx dy (u₁ + u₂) (ux₁ + ux₂) (uy₁ + uy₂) i j x y =
      cellRecon2D dx dy u₁ ux₁ uy₁ i j x y + cellRecon2D dx dy u₂ ux₂ uy₂ i j x y := by
  simp only [cellRecon2D_def, Pi.add_apply, smul_add]; abel

@[simp, grind =] theorem stagRecon2D_add (dx dy : ℝ) (v₁ v₂ vx₁ vx₂ vy₁ vy₂ : ℤ → ℤ → E)
    (i j : ℤ) (x y : ℝ) :
    stagRecon2D dx dy (v₁ + v₂) (vx₁ + vx₂) (vy₁ + vy₂) i j x y =
      stagRecon2D dx dy v₁ vx₁ vy₁ i j x y + stagRecon2D dx dy v₂ vx₂ vy₂ i j x y := by
  simp only [stagRecon2D_def, Pi.add_apply, smul_add]; abel

@[simp, grind =] theorem cellRecon2D_smul (dx dy c : ℝ) (u ux uy : ℤ → ℤ → E)
    (i j : ℤ) (x y : ℝ) :
    cellRecon2D dx dy (c • u) (c • ux) (c • uy) i j x y =
      c • cellRecon2D dx dy u ux uy i j x y := by
  simp only [cellRecon2D_def, Pi.smul_apply, smul_add, smul_comm _ c]

@[simp, grind =] theorem stagRecon2D_smul (dx dy c : ℝ) (v vx vy : ℤ → ℤ → E)
    (i j : ℤ) (x y : ℝ) :
    stagRecon2D dx dy (c • v) (c • vx) (c • vy) i j x y =
      c • stagRecon2D dx dy v vx vy i j x y := by
  simp only [stagRecon2D_def, Pi.smul_apply, smul_add, smul_comm _ c]

private lemma stagRecon2D_eq_cellRecon2D_shift (dx dy : ℝ) (v vx vy : ℤ → ℤ → E)
    (i j : ℤ) (x y : ℝ) :
    stagRecon2D dx dy v vx vy i j x y =
      cellRecon2D dx dy v vx vy i j (x - dx / 2) (y - dy / 2) := by
  rw [stagRecon2D_def, cellRecon2D_def, cellRightEdge_def, cellCenter_def,
    cellRightEdge_def, cellCenter_def,
    show x - ((i : ℝ) + 1 / 2) * dx = x - dx / 2 - (i : ℝ) * dx by ring,
    show y - ((j : ℝ) + 1 / 2) * dy = y - dy / 2 - (j : ℝ) * dy by ring]

end ReconDefs

section Quadrature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma intervalIntegral_sub_div (a b t₀ h : ℝ) :
    ∫ t in a..b, (t - t₀) / h = (b - a) * (a + b - 2 * t₀) / (2 * h) := by
  rw [intervalIntegral.integral_div]
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t - t₀)) t :=
    fun t _ ↦ (((hasDerivAt_id t).sub_const t₀).pow 2).congr_deriv (by simp)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_const_mul] at hint
  have hi : ∫ t in a..b, (t - t₀) = (b - a) * (a + b - 2 * t₀) / 2 := by linarith
  rw [hi]; ring

private lemma intervalIntegral_intervalIntegral_affine2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (a b c d x₀ y₀ sx sy : ℝ) (u₀ ux₀ uy₀ : E)
    (hxLen : b - a = dx / 2) (hyLen : d - c = dy / 2)
    (hxOff : a + b - 2 * x₀ = sx * (dx / 2)) (hyOff : c + d - 2 * y₀ = sy * (dy / 2)) :
    (∫ x in a..b, ∫ y in c..d, (u₀ + ((x - x₀) / dx) • ux₀ + ((y - y₀) / dy) • uy₀)) =
      ((1 / 4 : ℝ) * (dx * dy)) • u₀ + ((sx / 16 : ℝ) * (dx * dy)) • ux₀ +
        ((sy / 16 : ℝ) * (dx * dy)) • uy₀ := by
  have hinner : ∀ x : ℝ,
      (∫ y in c..d, (u₀ + ((x - x₀) / dx) • ux₀ + ((y - y₀) / dy) • uy₀)) =
        (d - c) • u₀ + ((x - x₀) / dx) • ((d - c) • ux₀) +
          ((d - c) * (c + d - 2 * y₀) / (2 * dy)) • uy₀ := fun x ↦ by
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ ((y - y₀) / dy) • uy₀) MeasureTheory.volume c d :=
      Continuous.intervalIntegrable (by fun_prop) c d
    rw [intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_smul_const, intervalIntegral_sub_div, smul_add, smul_comm]
  simp_rw [hinner]
  have hx1b : IntervalIntegrable (fun x : ℝ ↦ ((x - x₀) / dx) • ((d - c) • ux₀))
      MeasureTheory.volume a b := Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hx1b) intervalIntegrable_const,
    intervalIntegral.integral_add intervalIntegrable_const hx1b,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const, intervalIntegral_sub_div,
    smul_smul, smul_smul, smul_smul, hxLen, hyLen, hxOff, hyOff,
    show (dx / 2) * (dy / 2) = (1 / 4 : ℝ) * (dx * dy) by ring,
    show (dx / 2) * (sx * (dx / 2)) / (2 * dx) * (dy / 2) =
      (sx / 16 : ℝ) * (dx * dy) by field_simp [hdx]; ring,
    show (dx / 2) * ((dy / 2) * (sy * (dy / 2)) / (2 * dy)) =
      (sy / 16 : ℝ) * (dx * dy) by field_simp [hdy]; ring]

/-- Exact 2D Lebesgue integral derivation of `forwardProj2D`: summing the four corner-quadrant
iterated `intervalIntegral`s of `cellRecon2D` over $D_{i+1/2,j+1/2} = [x_i, x_{i+1}] \times
[y_j, y_{j+1}]$ and dividing by $\Delta x\,\Delta y$ yields `forwardProj2D u ux uy i j`. -/
theorem forwardProj2D_eq_sum_integral {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (u ux uy : ℤ → ℤ → E) (i j : ℤ) :
    (dx * dy)⁻¹ •
      ((∫ x in cellCenter dx i..cellRightEdge dx i,
          ∫ y in cellCenter dy j..cellRightEdge dy j, cellRecon2D dx dy u ux uy i j x y) +
       (∫ x in cellRightEdge dx i..cellCenter dx (i + 1),
          ∫ y in cellCenter dy j..cellRightEdge dy j,
            cellRecon2D dx dy u ux uy (i + 1) j x y) +
       (∫ x in cellCenter dx i..cellRightEdge dx i,
          ∫ y in cellRightEdge dy j..cellCenter dy (j + 1),
            cellRecon2D dx dy u ux uy i (j + 1) x y) +
       (∫ x in cellRightEdge dx i..cellCenter dx (i + 1),
          ∫ y in cellRightEdge dy j..cellCenter dy (j + 1),
            cellRecon2D dx dy u ux uy (i + 1) (j + 1) x y)) =
      forwardProj2D u ux uy i j := by
  simp only [cellRecon2D_def]
  have hl : ∀ d k, cellRightEdge d k - cellCenter d k = d / 2 := fun d k ↦ by
    rw [cellRightEdge_def, cellCenter_def]; ring
  have hr : ∀ d k, cellCenter d (k + 1) - cellRightEdge d k = d / 2 := fun d k ↦ by
    rw [cellCenter_def, cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
  have ho0 : ∀ d k, cellCenter d k + cellRightEdge d k - 2 * cellCenter d k = 1 * (d / 2) :=
    fun d k ↦ by rw [cellCenter_def, cellRightEdge_def]; ring
  have ho1 : ∀ d k,
      cellRightEdge d k + cellCenter d (k + 1) - 2 * cellCenter d (k + 1) = (-1) * (d / 2) :=
    fun d k ↦ by rw [cellRightEdge_def, cellCenter_def, Int.cast_add, Int.cast_one]; ring
  rw [intervalIntegral_intervalIntegral_affine2D hdx hdy _ _ _ _ _ _ 1 1 _ _ _
      (hl dx i) (hl dy j) (ho0 dx i) (ho0 dy j),
    intervalIntegral_intervalIntegral_affine2D hdx hdy _ _ _ _ _ _ (-1) 1 _ _ _
      (hr dx i) (hl dy j) (ho1 dx i) (ho0 dy j),
    intervalIntegral_intervalIntegral_affine2D hdx hdy _ _ _ _ _ _ 1 (-1) _ _ _
      (hl dx i) (hr dy j) (ho0 dx i) (ho1 dy j),
    intervalIntegral_intervalIntegral_affine2D hdx hdy _ _ _ _ _ _ (-1) (-1) _ _ _
      (hr dx i) (hr dy j) (ho1 dx i) (ho1 dy j)]
  have hdxy : dx * dy ≠ 0 := mul_ne_zero hdx hdy
  have hcancel : ∀ r : ℝ, (dx * dy)⁻¹ * (r * (dx * dy)) = r := fun r ↦ by field_simp [hdxy]
  simp only [smul_add, smul_smul]; simp_rw [hcancel]
  rw [forwardProj2D_def, avgX_def, avgX_def, jumpX_def, jumpX_def, jumpY_def, jumpY_def]
  simp only [smul_add, smul_sub, smul_smul]; norm_num; abel

omit [CompleteSpace E] in
private lemma intervalIntegral_stagRecon2D_eq_shift (dx dy : ℝ) (v vx vy : ℤ → ℤ → E)
    (i' j' : ℤ) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, stagRecon2D dx dy v vx vy i' j' x y) =
      ∫ x in (a - dx / 2)..(b - dx / 2),
        ∫ y in (c - dy / 2)..(d - dy / 2), cellRecon2D dx dy v vx vy i' j' x y := by
  simp_rw [stagRecon2D_eq_cellRecon2D_shift, intervalIntegral.integral_comp_sub_right]
  rw [intervalIntegral.integral_comp_sub_right
    (fun x ↦ ∫ y in (c - dy / 2)..(d - dy / 2), cellRecon2D dx dy v vx vy i' j' x y) (dx / 2)]

/-- Exact 2D Lebesgue integral derivation of `backwardProj2D`: summing the four corner-quadrant
iterated `intervalIntegral`s of `stagRecon2D` over $C_{i,j} = [x_{i-1/2}, x_{i+1/2}] \times
[y_{j-1/2}, y_{j+1/2}]$ and dividing by $\Delta x\,\Delta y$ yields `backwardProj2D v vx vy i j`.
-/
theorem backwardProj2D_eq_sum_integral {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (v vx vy : ℤ → ℤ → E) (i j : ℤ) :
    (dx * dy)⁻¹ •
      ((∫ x in cellLeftEdge dx i..cellCenter dx i,
          ∫ y in cellLeftEdge dy j..cellCenter dy j,
            stagRecon2D dx dy v vx vy (i - 1) (j - 1) x y) +
       (∫ x in cellCenter dx i..cellRightEdge dx i,
          ∫ y in cellLeftEdge dy j..cellCenter dy j,
            stagRecon2D dx dy v vx vy i (j - 1) x y) +
       (∫ x in cellLeftEdge dx i..cellCenter dx i,
          ∫ y in cellCenter dy j..cellRightEdge dy j,
            stagRecon2D dx dy v vx vy (i - 1) j x y) +
       (∫ x in cellCenter dx i..cellRightEdge dx i,
          ∫ y in cellCenter dy j..cellRightEdge dy j,
            stagRecon2D dx dy v vx vy i j x y)) =
      backwardProj2D v vx vy i j := by
  simp_rw [intervalIntegral_stagRecon2D_eq_shift]
  have hxL : cellLeftEdge dx i - dx / 2 = cellCenter dx (i - 1) := by
    rw [cellLeftEdge_def, cellCenter_def, Int.cast_sub, Int.cast_one]; ring
  have hyL : cellLeftEdge dy j - dy / 2 = cellCenter dy (j - 1) := by
    rw [cellLeftEdge_def, cellCenter_def, Int.cast_sub, Int.cast_one]; ring
  have hxM : cellCenter dx i - dx / 2 = cellRightEdge dx (i - 1) := by
    rw [cellCenter_def, cellRightEdge_def, Int.cast_sub, Int.cast_one]; ring
  have hyM : cellCenter dy j - dy / 2 = cellRightEdge dy (j - 1) := by
    rw [cellCenter_def, cellRightEdge_def, Int.cast_sub, Int.cast_one]; ring
  have hxR : cellRightEdge dx i - dx / 2 = cellCenter dx i := by
    rw [cellRightEdge_def, cellCenter_def]; ring
  have hyR : cellRightEdge dy j - dy / 2 = cellCenter dy j := by
    rw [cellRightEdge_def, cellCenter_def]; ring
  have hfwd := forwardProj2D_eq_sum_integral hdx hdy v vx vy (i - 1) (j - 1)
  simp only [sub_add_cancel] at hfwd
  rw [hxL, hyL, hxM, hyM, hxR, hyR, hfwd, ← backwardProj2D_eq_forwardProj2D]

end Quadrature

end ProjectionQuadrature

/-! ### 4. Exact 2D Space-Time Divergence-Balance Identity -/

section SpaceTimeBalance

open MeasureTheory Set

section ContinuityHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma intervalIntegrable_sliceY_of_continuousOn {g : ℝ → ℝ → ℝ → E}
    {x₀ x₁ y₀ y₁ t₀ t₁ x t : ℝ} (hx_mem : x ∈ Icc x₀ x₁) (ht_mem : t ∈ Icc t₀ t₁)
    (hy : y₀ ≤ y₁) (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁)) :
    IntervalIntegrable (fun y ↦ g x y t) MeasureTheory.volume y₀ y₁ :=
  (hg.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
    fun _ hy_m ↦ ⟨hx_mem, (uIcc_of_le hy).subset hy_m, ht_mem⟩).intervalIntegrable

variable [NormedSpace ℝ E]

private lemma intervalIntegral_swap_of_continuousOn {f : ℝ → ℝ → E} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap <|
    (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (uIoc_subset_uIcc.trans (uIcc_of_le hab).subset)
        (uIoc_subset_uIcc.trans (uIcc_of_le hcd).subset))

private lemma continuousOn_intervalIntegral_param {X : Type*} [MetricSpace X]
    {f : X → ℝ → E} {K : Set X} {a b : ℝ} (hK : IsCompact K) (hab : a ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (K ×ˢ Icc a b)) :
    ContinuousOn (fun p ↦ ∫ z in a..b, f p z) K := by
  intro p₀ hp₀
  have huc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hL : 0 < |b - a| + 1 := by positivity
  obtain ⟨δ, hδ, hunif⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (|b - a| + 1)) (div_pos hε hL)
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
  have hsub : (∫ z in a..b, f p z) - ∫ z in a..b, f p₀ z = ∫ z in a..b, (f p z - f p₀ z) :=
    (intervalIntegral.integral_sub
      ((hf.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hz ↦ ⟨hp, (uIcc_of_le hab).subset hz⟩).intervalIntegrable)
      ((hf.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hz ↦ ⟨hp₀, (uIcc_of_le hab).subset hz⟩).intervalIntegrable)).symm
  rw [dist_eq_norm, hsub]
  have hle : ‖∫ z in a..b, (f p z - f p₀ z)‖ ≤ (ε / (|b - a| + 1)) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ by
      have hzIcc : z ∈ Icc a b := (uIcc_of_le hab).subset (uIoc_subset_uIcc hz)
      rw [← dist_eq_norm]
      exact (hunif (p, z) ⟨hp, hzIcc⟩ (p₀, z) ⟨hp₀, hzIcc⟩ (by simpa [Prod.dist_eq] using hdist)).le
  calc ‖∫ z in a..b, (f p z - f p₀ z)‖ ≤ (ε / (|b - a| + 1)) * |b - a| := hle
    _ < (ε / (|b - a| + 1)) * (|b - a| + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hL)
    _ = ε := by field_simp [hL.ne']

private lemma continuousOn_intY_of_continuousOn {g : ℝ → ℝ → ℝ → E}
    {x₀ x₁ y₀ y₁ t₀ t₁ : ℝ} (hy : y₀ ≤ y₁)
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in y₀..y₁, g p.1 y p.2) (Icc x₀ x₁ ×ˢ Icc t₀ t₁) :=
  continuousOn_intervalIntegral_param (isCompact_Icc.prod isCompact_Icc) hy
    (hg.comp (continuousOn_fst.fst.prodMk (continuousOn_snd.prodMk continuousOn_fst.snd))
      fun _ hq ↦ ⟨hq.1.1, hq.2, hq.1.2⟩)

private lemma intervalIntegrable_intY_of_continuousOn {g : ℝ → ℝ → ℝ → E}
    {x₀ x₁ y₀ y₁ t₀ t₁ t : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (ht_mem : t ∈ Icc t₀ t₁)
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁)) :
    IntervalIntegrable (fun x ↦ ∫ y in y₀..y₁, g x y t) MeasureTheory.volume x₀ x₁ :=
  ((continuousOn_intY_of_continuousOn hy hg).comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx_m ↦ ⟨(uIcc_of_le hx).subset hx_m, ht_mem⟩).intervalIntegrable

private lemma intervalIntegrable_intXY_of_continuousOn {g : ℝ → ℝ → ℝ → E}
    {x₀ x₁ y₀ y₁ t₀ t₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (ht : t₀ ≤ t₁)
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁)) :
    IntervalIntegrable (fun t ↦ ∫ x in x₀..x₁, ∫ y in y₀..y₁, g x y t)
      MeasureTheory.volume t₀ t₁ :=
  ((continuousOn_intervalIntegral_param (f := fun t x ↦ ∫ y in y₀..y₁, g x y t)
    (K := Icc t₀ t₁) isCompact_Icc hx <| by
    simpa [Function.comp_def, Function.uncurry_def] using
      (continuousOn_intY_of_continuousOn hy hg).comp (continuousOn_snd.prodMk continuousOn_fst)
      (fun _ (hq : _ ∈ Icc t₀ t₁ ×ˢ Icc x₀ x₁) ↦ ⟨hq.2, hq.1⟩)).mono
    (uIcc_of_le ht).subset).intervalIntegrable

private lemma tripleIntegral_add3 {f g h : ℝ → ℝ → ℝ → E} {x₀ x₁ y₀ y₁ t₀ t₁ : ℝ}
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (ht : t₀ ≤ t₁)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁))
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁))
    (hh : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ h p.1 p.2.1 p.2.2)
      (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁)) :
    (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, (f x y t + g x y t + h x y t)) =
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, f x y t) +
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, g x y t) +
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, h x y t) := by
  have hadd_y : ∀ t ∈ uIcc t₀ t₁, ∀ x ∈ uIcc x₀ x₁,
      (∫ y in y₀..y₁, (f x y t + g x y t + h x y t)) =
        (∫ y in y₀..y₁, f x y t) + (∫ y in y₀..y₁, g x y t) +
          ∫ y in y₀..y₁, h x y t := fun t ht_m x hx_m ↦ by
    have hx' := (uIcc_of_le hx).subset hx_m; have ht' := (uIcc_of_le ht).subset ht_m
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_sliceY_of_continuousOn hx' ht' hy hf).add
          (intervalIntegrable_sliceY_of_continuousOn hx' ht' hy hg))
        (intervalIntegrable_sliceY_of_continuousOn hx' ht' hy hh),
      intervalIntegral.integral_add (intervalIntegrable_sliceY_of_continuousOn hx' ht' hy hf)
        (intervalIntegrable_sliceY_of_continuousOn hx' ht' hy hg)]
  have hadd_x : ∀ t ∈ uIcc t₀ t₁,
      (∫ x in x₀..x₁, ∫ y in y₀..y₁, (f x y t + g x y t + h x y t)) =
        (∫ x in x₀..x₁, ∫ y in y₀..y₁, f x y t) + (∫ x in x₀..x₁, ∫ y in y₀..y₁, g x y t) +
          ∫ x in x₀..x₁, ∫ y in y₀..y₁, h x y t := fun t ht_m ↦ by
    have ht' := (uIcc_of_le ht).subset ht_m
    rw [intervalIntegral.integral_congr (hadd_y t ht_m), intervalIntegral.integral_add
        ((intervalIntegrable_intY_of_continuousOn hx hy ht' hf).add
          (intervalIntegrable_intY_of_continuousOn hx hy ht' hg))
        (intervalIntegrable_intY_of_continuousOn hx hy ht' hh),
      intervalIntegral.integral_add (intervalIntegrable_intY_of_continuousOn hx hy ht' hf)
        (intervalIntegrable_intY_of_continuousOn hx hy ht' hg)]
  rw [intervalIntegral.integral_congr hadd_x, intervalIntegral.integral_add
      ((intervalIntegrable_intXY_of_continuousOn hx hy ht hf).add
        (intervalIntegrable_intXY_of_continuousOn hx hy ht hg))
      (intervalIntegrable_intXY_of_continuousOn hx hy ht hh),
    intervalIntegral.integral_add (intervalIntegrable_intXY_of_continuousOn hx hy ht hf)
      (intervalIntegrable_intXY_of_continuousOn hx hy ht hg)]

end ContinuityHelpers

section BalanceIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {w wt F Fx G Gy S : ℝ → ℝ → ℝ → E} {x₀ x₁ y₀ y₁ t₀ t₁ : ℝ}
  (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (ht : t₀ ≤ t₁)
  (hw_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ w p.1 p.2.1 p.2.2)
    (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁))
  (hwt_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ wt p.1 p.2.1 p.2.2)
    (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁))
  (hFx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Fx p.1 p.2.1 p.2.2)
    (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁))
  (hGy_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Gy p.1 p.2.1 p.2.2)
    (Icc x₀ x₁ ×ˢ Icc y₀ y₁ ×ˢ Icc t₀ t₁))
  (hwt_deriv : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc y₀ y₁, ∀ t ∈ Icc t₀ t₁,
    HasDerivAt (fun τ ↦ w x y τ) (wt x y t) t)
  (hFx_deriv : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc y₀ y₁, ∀ t ∈ Icc t₀ t₁,
    HasDerivAt (fun ξ ↦ F ξ y t) (Fx x y t) x)
  (hGy_deriv : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc y₀ y₁, ∀ t ∈ Icc t₀ t₁,
    HasDerivAt (fun η ↦ G x η t) (Gy x y t) y)
  (hpde : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc y₀ y₁, ∀ t ∈ Icc t₀ t₁,
    wt x y t + Fx x y t + Gy x y t = S x y t)

include hx hy ht hw_cont hwt_cont hFx_cont hGy_cont hwt_deriv hFx_deriv hGy_deriv hpde in
/-- Exact 2D space-time divergence identity over $[x_0, x_1] \times [y_0, y_1] \times [t_0, t_1]$:
for $C^1$ fields `w, F, G` with continuous partial derivatives `wt, Fx, Gy` satisfying
$w_t + F_x + G_y = S$ pointwise on the space-time box, the volume integral of `S` splits into the
net temporal mass change plus the lateral boundary flux integrals in $x$ and $y$. -/
theorem spacetime_divergence_integral_eq :
    (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, S x y t) =
      ((∫ x in x₀..x₁, ∫ y in y₀..y₁, w x y t₁) -
        ∫ x in x₀..x₁, ∫ y in y₀..y₁, w x y t₀) +
      (∫ t in t₀..t₁, ∫ y in y₀..y₁, (F x₁ y t - F x₀ y t)) +
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, (G x y₁ t - G x y₀ t)) := by
  have hcongr_S :
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, S x y t) =
        ∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, (wt x y t + Fx x y t + Gy x y t) :=
    intervalIntegral.integral_congr fun t ht_m ↦ intervalIntegral.integral_congr fun x hx_m ↦
      intervalIntegral.integral_congr fun y hy_m ↦ (hpde x ((uIcc_of_le hx).subset hx_m) y
        ((uIcc_of_le hy).subset hy_m) t ((uIcc_of_le ht).subset ht_m)).symm
  have hwt_term :
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, wt x y t) =
        (∫ x in x₀..x₁, ∫ y in y₀..y₁, w x y t₁) -
          ∫ x in x₀..x₁, ∫ y in y₀..y₁, w x y t₀ := by
    rw [intervalIntegral_swap_of_continuousOn ht hx (f := fun t x ↦ ∫ y in y₀..y₁, wt x y t)
      ((continuousOn_intY_of_continuousOn hy hwt_cont).comp
        (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩)]
    have hinner_x : ∀ x ∈ uIcc x₀ x₁,
        (∫ t in t₀..t₁, ∫ y in y₀..y₁, wt x y t) =
          (∫ y in y₀..y₁, w x y t₁) - ∫ y in y₀..y₁, w x y t₀ := fun x hx_m ↦ by
      have hx' := (uIcc_of_le hx).subset hx_m
      rw [intervalIntegral_swap_of_continuousOn ht hy (f := fun t y ↦ wt x y t)
        (hwt_cont.comp (continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst))
          fun _ hp ↦ ⟨hx', hp.2, hp.1⟩)]
      have hftc_t : ∀ y ∈ uIcc y₀ y₁, (∫ t in t₀..t₁, wt x y t) = w x y t₁ - w x y t₀ :=
        fun y hy_m ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht_m ↦ hwt_deriv x hx' y ((uIcc_of_le hy).subset hy_m) t
            ((uIcc_of_le ht).subset ht_m))
          (hwt_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
            fun _ ht_m ↦ ⟨hx', (uIcc_of_le hy).subset hy_m,
              (uIcc_of_le ht).subset ht_m⟩).intervalIntegrable
      rw [intervalIntegral.integral_congr hftc_t]
      exact intervalIntegral.integral_sub
        (intervalIntegrable_sliceY_of_continuousOn hx' ⟨ht, le_rfl⟩ hy hw_cont)
        (intervalIntegrable_sliceY_of_continuousOn hx' ⟨le_rfl, ht⟩ hy hw_cont)
    rw [intervalIntegral.integral_congr hinner_x]
    exact intervalIntegral.integral_sub
      (intervalIntegrable_intY_of_continuousOn hx hy ⟨ht, le_rfl⟩ hw_cont)
      (intervalIntegrable_intY_of_continuousOn hx hy ⟨le_rfl, ht⟩ hw_cont)
  have hFx_term :
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, Fx x y t) =
        ∫ t in t₀..t₁, ∫ y in y₀..y₁, (F x₁ y t - F x₀ y t) := by
    refine intervalIntegral.integral_congr fun t ht_m ↦ ?_
    have ht' := (uIcc_of_le ht).subset ht_m
    rw [intervalIntegral_swap_of_continuousOn hx hy (f := fun x y ↦ Fx x y t)
      (hFx_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
        fun _ hp ↦ ⟨hp.1, hp.2, ht'⟩)]
    refine intervalIntegral.integral_congr fun y hy_m ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx_m ↦ hFx_deriv x ((uIcc_of_le hx).subset hx_m) y
          ((uIcc_of_le hy).subset hy_m) t ht')
        (hFx_cont.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun _ hx_m ↦ ⟨(uIcc_of_le hx).subset hx_m,
            (uIcc_of_le hy).subset hy_m, ht'⟩).intervalIntegrable
  have hGy_term :
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, Gy x y t) =
        ∫ t in t₀..t₁, ∫ x in x₀..x₁, (G x y₁ t - G x y₀ t) :=
    intervalIntegral.integral_congr fun t ht_m ↦ intervalIntegral.integral_congr fun x hx_m ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy_m ↦ hGy_deriv x ((uIcc_of_le hx).subset hx_m) y
          ((uIcc_of_le hy).subset hy_m) t ((uIcc_of_le ht).subset ht_m))
        (intervalIntegrable_sliceY_of_continuousOn
          ((uIcc_of_le hx).subset hx_m) ((uIcc_of_le ht).subset ht_m) hy hGy_cont)
  rw [hcongr_S, tripleIntegral_add3 hx hy ht hwt_cont hFx_cont hGy_cont,
    hwt_term, hFx_term, hGy_term]

include hx hy ht hw_cont hwt_cont hFx_cont hGy_cont hwt_deriv hFx_deriv hGy_deriv hpde in
/-- Exact 2D space-time balance integral identity: expresses the final-time spatial integral
at $t_1$ as the initial-time spatial integral at $t_0$ minus the $x$- and $y$-boundary flux
integrals plus the space-time source integral. -/
theorem spacetime_balance_integral_eq :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, w x y t₁) =
      (∫ x in x₀..x₁, ∫ y in y₀..y₁, w x y t₀) -
      (∫ t in t₀..t₁, ∫ y in y₀..y₁, (F x₁ y t - F x₀ y t)) -
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, (G x y₁ t - G x y₀ t)) +
      (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, S x y t) := by
  rw [spacetime_divergence_integral_eq hx hy ht hw_cont hwt_cont hFx_cont hGy_cont
    hwt_deriv hFx_deriv hGy_deriv hpde]
  abel

include hx hy ht hw_cont hwt_cont hFx_cont hGy_cont hwt_deriv hFx_deriv hGy_deriv hpde in
/-- Cell-averaged space-time balance identity over $[x_0, x_1] \times [y_0, y_1] \times [t_0, t_1]$
upon dividing by the cell area $(x_1 - x_0)(y_1 - y_0)$. -/
theorem spacetime_cellAverage_balance_eq :
    ((x₁ - x₀) * (y₁ - y₀))⁻¹ • (∫ x in x₀..x₁, ∫ y in y₀..y₁, w x y t₁) =
      ((x₁ - x₀) * (y₁ - y₀))⁻¹ • (∫ x in x₀..x₁, ∫ y in y₀..y₁, w x y t₀) -
      ((x₁ - x₀) * (y₁ - y₀))⁻¹ • (∫ t in t₀..t₁, ∫ y in y₀..y₁, (F x₁ y t - F x₀ y t)) -
      ((x₁ - x₀) * (y₁ - y₀))⁻¹ • (∫ t in t₀..t₁, ∫ x in x₀..x₁, (G x y₁ t - G x y₀ t)) +
      ((x₁ - x₀) * (y₁ - y₀))⁻¹ •
        (∫ t in t₀..t₁, ∫ x in x₀..x₁, ∫ y in y₀..y₁, S x y t) := by
  have hscaled := congrArg (fun z : E ↦ ((x₁ - x₀) * (y₁ - y₀))⁻¹ • z)
    (spacetime_balance_integral_eq hx hy ht hw_cont hwt_cont hFx_cont hGy_cont
      hwt_deriv hFx_deriv hGy_deriv hpde)
  simpa only [smul_add, smul_sub] using hscaled

end BalanceIdentities

/-- Concrete non-vacuity witness for `spacetime_balance_integral_eq` with
$w(x,y,t) = x y + t$, $F(x,y,t) = x^2$, $G(x,y,t) = y^2$, $S(x,y,t) = 1 + 2 x + 2 y$ on
$[0, 1] \times [0, 2] \times [0, 1]$. -/
private theorem spacetime_balance_integral_eq_witness :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..2, (x * y + 1)) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..2, (x * y + 0)) -
      (∫ _ in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..2, ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) -
      (∫ _ in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, ((2 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) +
      (∫ _ in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..2, (1 + 2 * x + 2 * y)) := by
  refine spacetime_balance_integral_eq (w := fun x y t ↦ x * y + t) (wt := fun _ _ _ ↦ 1)
    (F := fun x _ _ ↦ x ^ 2) (Fx := fun x _ _ ↦ 2 * x) (G := fun _ y _ ↦ y ^ 2)
    (Gy := fun _ y _ ↦ 2 * y) (S := fun x y _ ↦ 1 + 2 * x + 2 * y)
    zero_le_one (by norm_num) zero_le_one (Continuous.continuousOn (by fun_prop))
    continuousOn_const (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) ?_ ?_ ?_ ?_
  · intro x _ y _ t _; simpa using ((hasDerivAt_id t).const_add (x * y))
  · intro x _ y _ t _; exact (hasDerivAt_pow 2 x).congr_deriv (by ring)
  · intro x _ y _ t _; exact (hasDerivAt_pow 2 y).congr_deriv (by ring)
  · intro _ _ _ _ _ _; rfl

end SpaceTimeBalance

/-! ### 5. General Well-Balanced Error-Function Step Theorem -/

section WellBalancedErrorScheme

section ErrorScheme

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Half-step predictor for the balance-law error $\Delta U = U - \tilde{U}$ using flux
Jacobian actions `JF`, `JG`, linear source `S`, and slope operators `slopeX`, `slopeY`. -/
def ucErrorPredictor (dt dx dy : ℝ) (JF JG : E → E → E) (S : E →ₗ[ℝ] E)
    (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E) (uEq dU : ℤ → ℤ → E) (i j : ℤ) : E :=
  dU i j + (dt / 2 : ℝ) • (dx⁻¹ • (JF (uEq i j) (slopeX uEq i j) -
      JF (dU i j + uEq i j) (slopeX (dU + uEq) i j)) +
    dy⁻¹ • (JG (uEq i j) (slopeY uEq i j) -
      JG (dU i j + uEq i j) (slopeY (dU + uEq) i j)) + S (dU i j))

/-- Staggered evolution step for the balance-law error $\Delta U_{i+1/2,j+1/2}^{n+1}$ from
projected staggered data `dUStag` and half-step predicted data `dUHalf`, using the physical
$y$-flux `G` consistently on all four $y$-difference terms. -/
def ucErrorEvolution (dt dx dy : ℝ) (F G : E → E) (S : E →ₗ[ℝ] E)
    (uEq dUStag dUHalf : ℤ → ℤ → E) (i j : ℤ) : E :=
  dUStag i j - (dt / 2 : ℝ) • ((forwardDiffX dx (fun a b ↦ F (dUHalf a b + uEq a b)) i j -
        forwardDiffX dx (fun a b ↦ F (uEq a b)) i j) +
      (forwardDiffX dx (fun a b ↦ F (dUHalf a b + uEq a b)) i (j + 1) -
        forwardDiffX dx (fun a b ↦ F (uEq a b)) i (j + 1))) -
    (dt / 2 : ℝ) • ((forwardDiffY dy (fun a b ↦ G (dUHalf a b + uEq a b)) i j -
        forwardDiffY dy (fun a b ↦ G (uEq a b)) i j) +
      (forwardDiffY dy (fun a b ↦ G (dUHalf a b + uEq a b)) (i + 1) j -
        forwardDiffY dy (fun a b ↦ G (uEq a b)) (i + 1) j)) +
    dt • ((1 / 4 : ℝ) • (S (dUHalf i j) + S (dUHalf (i + 1) j) +
      S (dUHalf i (j + 1)) + S (dUHalf (i + 1) (j + 1))))

/-- Backward projection step recovering the updated primal error $\Delta U_{i,j}^{n+1}$ from
staggered error values `dUStag` using slope operators `slopeX`, `slopeY`. -/
def ucErrorBackward (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E)
    (dUStag : ℤ → ℤ → E) (i j : ℤ) : E :=
  backwardProj2D dUStag (slopeX dUStag) (slopeY dUStag) i j

/-- Full single time-step of the 2D well-balanced unstaggered central error-function scheme,
composing `ucErrorPredictor`, `forwardProj2D`, `ucErrorEvolution`, and `ucErrorBackward`. -/
def ucWellBalancedStep (dt dx dy : ℝ) (F G : E → E) (JF JG : E → E → E) (S : E →ₗ[ℝ] E)
    (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E) (uEq dU : ℤ → ℤ → E) : ℤ → ℤ → E :=
  ucErrorBackward slopeX slopeY (ucErrorEvolution dt dx dy F G S uEq
    (forwardProj2D dU (slopeX dU) (slopeY dU))
    (ucErrorPredictor dt dx dy JF JG S slopeX slopeY uEq dU))

theorem ucErrorPredictor_def (dt dx dy : ℝ) (JF JG : E → E → E) (S : E →ₗ[ℝ] E)
    (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E) (uEq dU : ℤ → ℤ → E) (i j : ℤ) :
    ucErrorPredictor dt dx dy JF JG S slopeX slopeY uEq dU i j = dU i j + (dt / 2 : ℝ) •
      (dx⁻¹ • (JF (uEq i j) (slopeX uEq i j) - JF (dU i j + uEq i j) (slopeX (dU + uEq) i j)) +
        dy⁻¹ • (JG (uEq i j) (slopeY uEq i j) - JG (dU i j + uEq i j) (slopeY (dU + uEq) i j)) +
        S (dU i j)) := by rfl

theorem ucErrorEvolution_def (dt dx dy : ℝ) (F G : E → E) (S : E →ₗ[ℝ] E)
    (uEq dUStag dUHalf : ℤ → ℤ → E) (i j : ℤ) :
    ucErrorEvolution dt dx dy F G S uEq dUStag dUHalf i j = dUStag i j -
      (dt / 2 : ℝ) • ((forwardDiffX dx (fun a b ↦ F (dUHalf a b + uEq a b)) i j -
          forwardDiffX dx (fun a b ↦ F (uEq a b)) i j) +
        (forwardDiffX dx (fun a b ↦ F (dUHalf a b + uEq a b)) i (j + 1) -
          forwardDiffX dx (fun a b ↦ F (uEq a b)) i (j + 1))) -
      (dt / 2 : ℝ) • ((forwardDiffY dy (fun a b ↦ G (dUHalf a b + uEq a b)) i j -
          forwardDiffY dy (fun a b ↦ G (uEq a b)) i j) +
        (forwardDiffY dy (fun a b ↦ G (dUHalf a b + uEq a b)) (i + 1) j -
          forwardDiffY dy (fun a b ↦ G (uEq a b)) (i + 1) j)) +
      dt • ((1 / 4 : ℝ) • (S (dUHalf i j) + S (dUHalf (i + 1) j) +
        S (dUHalf i (j + 1)) + S (dUHalf (i + 1) (j + 1)))) := by rfl

theorem ucErrorBackward_def (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E)
    (dUStag : ℤ → ℤ → E) (i j : ℤ) :
    ucErrorBackward slopeX slopeY dUStag i j =
      backwardProj2D dUStag (slopeX dUStag) (slopeY dUStag) i j := by rfl

theorem ucWellBalancedStep_def (dt dx dy : ℝ) (F G : E → E) (JF JG : E → E → E)
    (S : E →ₗ[ℝ] E) (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E) (uEq dU : ℤ → ℤ → E) :
    ucWellBalancedStep dt dx dy F G JF JG S slopeX slopeY uEq dU =
      ucErrorBackward slopeX slopeY (ucErrorEvolution dt dx dy F G S uEq
        (forwardProj2D dU (slopeX dU) (slopeY dU))
        (ucErrorPredictor dt dx dy JF JG S slopeX slopeY uEq dU)) := by rfl

/-- Zero error preservation in the half-step predictor: if $\Delta U_{i,j}^n = 0$ everywhere,
then $\Delta U_{i,j}^{n+1/2} = 0$ identically, without assumptions on `JF`, `JG`, or slopes. -/
theorem ucErrorPredictor_zero (dt dx dy : ℝ) (JF JG : E → E → E) (S : E →ₗ[ℝ] E)
    (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E) (uEq : ℤ → ℤ → E)
    {dU : ℤ → ℤ → E} (hdU : ∀ i j, dU i j = 0) (i j : ℤ) :
    ucErrorPredictor dt dx dy JF JG S slopeX slopeY uEq dU i j = 0 := by
  have hdU_eq : dU = 0 := by ext a b; exact hdU a b
  rw [ucErrorPredictor_def, hdU_eq]; simp

/-- Zero error preservation in the staggered evolution step: if $\Delta U^n_{\text{stag}} = 0$
and $\Delta U^{n+1/2} = 0$ everywhere, then $\Delta U_{i+1/2,j+1/2}^{n+1} = 0$ identically. -/
theorem ucErrorEvolution_zero (dt dx dy : ℝ) (F G : E → E) (S : E →ₗ[ℝ] E)
    (uEq : ℤ → ℤ → E) {dUStag dUHalf : ℤ → ℤ → E}
    (hStag : ∀ i j, dUStag i j = 0) (hHalf : ∀ i j, dUHalf i j = 0) (i j : ℤ) :
    ucErrorEvolution dt dx dy F G S uEq dUStag dUHalf i j = 0 := by
  have h1 : dUStag = 0 := by ext a b; exact hStag a b
  have h2 : dUHalf = 0 := by ext a b; exact hHalf a b
  rw [ucErrorEvolution_def, h1, h2]; simp

/-- Zero error preservation in the backward projection step for zero-preserving slope operators. -/
theorem ucErrorBackward_zero (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E)
    (hslopeX : slopeX 0 = 0) (hslopeY : slopeY 0 = 0)
    {dUStag : ℤ → ℤ → E} (hStag : ∀ i j, dUStag i j = 0) (i j : ℤ) :
    ucErrorBackward slopeX slopeY dUStag i j = 0 := by
  have h1 : dUStag = 0 := by ext a b; exact hStag a b
  rw [ucErrorBackward_def, h1, hslopeX, hslopeY, backwardProj2D_zero]

/-- Single-step well-balancing of `ucWellBalancedStep` for any steady-state background `uEq`
and zero-preserving slope operators `slopeX`, `slopeY`. -/
theorem ucWellBalancedStep_zero (dt dx dy : ℝ) (F G : E → E) (JF JG : E → E → E)
    (S : E →ₗ[ℝ] E) (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E)
    (hslopeX : slopeX 0 = 0) (hslopeY : slopeY 0 = 0) (uEq : ℤ → ℤ → E)
    {dU : ℤ → ℤ → E} (hdU : ∀ i j, dU i j = 0) (i j : ℤ) :
    ucWellBalancedStep dt dx dy F G JF JG S slopeX slopeY uEq dU i j = 0 := by
  have h1 : dU = 0 := by ext a b; exact hdU a b
  rw [ucWellBalancedStep_def]
  have hHalf := ucErrorPredictor_zero dt dx dy JF JG S slopeX slopeY uEq hdU
  have hStag : ∀ a b, forwardProj2D dU (slopeX dU) (slopeY dU) a b = 0 := fun a b ↦ by
    rw [h1, hslopeX, hslopeY, forwardProj2D_zero]
  have hEvo := ucErrorEvolution_zero dt dx dy F G S uEq hStag hHalf
  exact ucErrorBackward_zero slopeX slopeY hslopeX hslopeY hEvo i j

/-- Multi-step well-balancing: $k$ iterations of `ucWellBalancedStep` preserve the zero error
profile $\Delta U = 0$ for every $k \in \mathbb{N}$. -/
theorem ucWellBalancedStep_iterate_zero (dt dx dy : ℝ) (F G : E → E) (JF JG : E → E → E)
    (S : E →ₗ[ℝ] E) (slopeX slopeY : (ℤ → ℤ → E) → ℤ → ℤ → E)
    (hslopeX : slopeX 0 = 0) (hslopeY : slopeY 0 = 0) (uEq : ℤ → ℤ → E)
    {dU : ℤ → ℤ → E} (hdU : ∀ i j, dU i j = 0) (k : ℕ) (i j : ℤ) :
    (ucWellBalancedStep dt dx dy F G JF JG S slopeX slopeY uEq)^[k] dU i j = 0 := by
  induction k generalizing dU i j with
  | zero => simpa using hdU i j
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (ucWellBalancedStep_zero dt dx dy F G JF JG S slopeX slopeY hslopeX hslopeY uEq hdU)
      i j

end ErrorScheme

/-- Concrete positive multi-step witness of `ucWellBalancedStep_iterate_zero` using finite
difference slopes on a non-constant equilibrium profile. -/
private theorem ucWellBalancedStep_iterate_witness (k : ℕ) (i j : ℤ) :
    (ucWellBalancedStep 1 1 1 id Neg.neg (fun _ dxu ↦ dxu) (fun _ dyu ↦ -dyu)
      0 (forwardDiffX 1) (forwardDiffY 1) (fun a b ↦ (a : ℝ) + (b : ℝ)))^[k] 0 i j = 0 := by
  refine ucWellBalancedStep_iterate_zero 1 1 1 id Neg.neg (fun _ dxu ↦ dxu) (fun _ dyu ↦ -dyu)
    0 (forwardDiffX 1) (forwardDiffY 1) ?_ ?_ (fun a b ↦ (a : ℝ) + (b : ℝ))
    (fun _ _ ↦ rfl) k i j <;> (ext a b; simp)

end WellBalancedErrorScheme

end PaperLib.NumericalAnalysis.FiniteVolume
