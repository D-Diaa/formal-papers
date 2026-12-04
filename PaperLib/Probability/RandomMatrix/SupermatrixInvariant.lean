module

public import PaperLib.Algebra.Superalgebra.Supermatrix.GrassmannFourier
public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.RandomMatrix.CircularIntegral
public import PaperLib.Probability.RandomMatrix.Superspace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.RandomMatrix.ParisiSourlasReduction

/-!
# Orthosymplectic Invariant Theory, Parisi--Sourlas Reduction, and Circular Nilpotent Shifts

Literature pillars and unconditional base-case / sharpness theorems for orthosymplectically
invariant Berezin superfunctions, Parisi--Sourlas--Constantinescu dimensional reduction of
supersymmetric Wishart integrals, and Cauchy--Stokes nilpotent contour shifts on Dyson circular
ensembles across $\beta \in \{1, 2, 4\}$:

## Main definitions (in `PaperLib.ProbabilityTheory`)

* `dysonReducedB`, `dysonReductionSteps`, `dysonReducedA`, `dysonDimReductionConst`:
  Parisi--Sourlas--Constantinescu residual dimensions and reduction prefactor.
* `rectEvenDim`, `rectOddDim`, `sqEvenDim`, `sqOddDim`, `evalHolomorphicRect`,
  `rectPairEvenDim`, `rectPairOddDim`, `evalHolomorphicRectPair`: functorial evaluation of
  holomorphic Berezin superfunctions on rectangular/square supermatrices and pairs $(V_1, V_2)$.
* `dysonCanonicalRectSupermatrix`: canonical Grassmann-generator rectangular supermatrices over
  `ComplexGrassmannAlgebra (a * d + b * c)`.
* `IsDysonCircularNilpotent`, `circularMatrixEval`: symmetric-space nilpotent perturbations and
  eigenvalue-angle parameterization on $\mathrm{CU}^{(4/\beta)}(d)$.

## Main results

* `PaperLib.ProbabilityTheory.littelmann_sommers_zirnbauer_wishart_invariant`: orthosymplectic
  invariant factorization of dual pairs $(V_1, V_2)$ through $\widehat{B}_\psi$ (Sergeev 2001;
  LSZ 2008).
* `PaperLib.ProbabilityTheory.kieburg_kohler_guhr_elementary_step_reduction`,
  `PaperLib.ProbabilityTheory.kieburg_kohler_guhr_wishart_reduction_iter`, and
  `PaperLib.ProbabilityTheory.kieburg_kohler_guhr_wishart_dim_reduction`: one-block and inductive
  multi-step Parisi--Sourlas--Constantinescu localization (Parisi--Sourlas 1979;
  Constantinescu 1988; Kieburg--Kohler--Guhr 2009).
* `PaperLib.ProbabilityTheory.littelmann_sommers_zirnbauer_circular_nilpotent_shift`:
  Cauchy--Stokes nilpotent shift invariance on $\mathrm{CU}^{(4/\beta)}(d)$ (Sommers 2007;
  LSZ 2008).
* Base cases and sharpness witnesses (`wishart_invariant_zero_dim`,
  `wishart_invariant_unitary_nondegenerate`, `wishart_invariant_sharpness_no_hinv`,
  `wishart_invariant_beta2_single_var_collapse`, `parisi_sourlas_unitary_gaussian`,
  `efetov_wegner_constant_anomaly`, `superbosonizationKappa_circular_quantized`,
  `circular_nilpotent_shift_zero_dim`, `circular_nilpotent_shift_nonquantized_sharpness`)
  under standard Lean axioms.

## References

* A. Sergeev, *Michigan Math. J.* **49** (2001), 113--146 and 147--168.
* P. Littelmann, H.-J. Sommers, and M. R. Zirnbauer, *Commun. Math. Phys.* **283** (2008),
  343--395.
* G. Parisi and N. Sourlas, *Phys. Rev. Lett.* **43** (1979), 744--745.
* F. Constantinescu, *J. Stat. Phys.* **50** (1988), 1167--1177; M. Kieburg, H. Kohler, and
  T. Guhr, *J. Math. Phys.* **50** (2009), 013528, Theorems III.1--III.3.
* H.-J. Sommers, *Acta Phys. Pol. B* **38** (2007), 4105--4110.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Superalgebra PaperLib.Superalgebra
open scoped BigOperators ContDiff ExteriorAlgebra Matrix SchwartzMap

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Dimensional Reduction Parameters and Functorial Evaluation -/

/-- Residual fermionic column dimension $\tilde{b} = b \bmod \gamma_2(\beta)$ after maximal
Parisi--Sourlas--Constantinescu reduction ($1$ if $\beta = 4$ and $b$ is odd, $0$ otherwise). -/
def dysonReducedB (β : DysonIndex) (b : ℕ) : ℕ := b % β.gamma2

theorem dysonReducedB_def (β : DysonIndex) (b : ℕ) :
    dysonReducedB β b = b % β.gamma2 := by rfl

@[simp]
theorem dysonReducedB_zero (β : DysonIndex) : dysonReducedB β 0 = 0 := by simp [dysonReducedB_def]

/-- Number of elementary $(\gamma_1, \gamma_2)$ reduction steps $\lfloor b / \gamma_2(\beta)
\rfloor$. -/
def dysonReductionSteps (β : DysonIndex) (b : ℕ) : ℕ := b / β.gamma2

theorem dysonReductionSteps_def (β : DysonIndex) (b : ℕ) :
    dysonReductionSteps β b = b / β.gamma2 := by rfl

@[simp]
theorem dysonReductionSteps_zero (β : DysonIndex) : dysonReductionSteps β 0 = 0 := by
  simp [dysonReductionSteps_def]

/-- Residual bosonic column dimension $\tilde{a} = a - \gamma_1(\beta) \lfloor b / \gamma_2(\beta)
\rfloor$. -/
def dysonReducedA (β : DysonIndex) (a b : ℕ) : ℕ := a - β.gamma1 * dysonReductionSteps β b

theorem dysonReducedA_def (β : DysonIndex) (a b : ℕ) :
    dysonReducedA β a b = a - β.gamma1 * dysonReductionSteps β b := by rfl

@[simp]
theorem dysonReducedA_zero_right (β : DysonIndex) (a : ℕ) : dysonReducedA β a 0 = a := by
  simp [dysonReducedA_def]

/-- Explicit case characterization of $\tilde{b}$: equal to $1$ when $\beta = 4$ and $b$ is odd,
and $0$ otherwise. -/
theorem dysonReducedB_eq (β : DysonIndex) (b : ℕ) :
    dysonReducedB β b = if (β : ℕ) = 4 ∧ Odd b then 1 else 0 := by
  rw [dysonReducedB_def]
  rcases β.eq_cases with rfl | rfl | rfl
  · simp [DysonIndex.gamma2_orthogonal, Nat.mod_one]
  · simp [DysonIndex.gamma2_unitary, Nat.mod_one]
  · simp only [DysonIndex.symplectic_val, DysonIndex.gamma2_symplectic, true_and, Nat.odd_iff]
    by_cases h : b % 2 = 1 <;> simp [h]; omega

/-- Decomposition $b = \tilde{b} + k \gamma_2(\beta)$ with $k = \mathrm{dysonReductionSteps}\,\beta
\,b$. -/
theorem dysonReducedB_add_steps_mul_gamma2 (β : DysonIndex) (b : ℕ) :
    dysonReducedB β b + dysonReductionSteps β b * β.gamma2 = b := by
  rw [dysonReducedB_def, dysonReductionSteps_def, mul_comm, Nat.mod_add_div]

/-- Normalization prefactor
$C = (-\gamma_1 \pi)^{(b - \tilde{b}) c} (\gamma_2 \pi)^{(a - \tilde{a}) d}$ of dimensional
reduction from $(a, b)$ to $(\tilde{a}, \tilde{b})$. -/
def dysonDimReductionConst (β : DysonIndex) (a a_tilde b b_tilde c d : ℕ) : ℂ :=
  ((-(β.gamma1 : ℂ) * Real.pi) ^ ((b - b_tilde) * c)) *
    (((β.gamma2 : ℂ) * Real.pi) ^ ((a - a_tilde) * d))

theorem dysonDimReductionConst_def (β : DysonIndex) (a a_tilde b b_tilde c d : ℕ) :
    dysonDimReductionConst β a a_tilde b b_tilde c d =
      ((-(β.gamma1 : ℂ) * Real.pi) ^ ((b - b_tilde) * c)) *
        (((β.gamma2 : ℂ) * Real.pi) ^ ((a - a_tilde) * d)) := by rfl

@[simp]
theorem dysonDimReductionConst_self (β : DysonIndex) (a b c d : ℕ) :
    dysonDimReductionConst β a a b b c d = 1 := by simp [dysonDimReductionConst_def]

/-- Total number of even coordinate entries of a $(\gamma_2 c \mid \gamma_1 d) \times
(\gamma_2 a \mid \gamma_1 b)$ rectangular Dyson supermatrix. -/
@[expose] def rectEvenDim (β : DysonIndex) (a b c d : ℕ) : ℕ :=
  (β.gamma2 * c) * (β.gamma2 * a) + (β.gamma1 * d) * (β.gamma1 * b)

/-- Total number of odd coordinate entries of a $(\gamma_2 c \mid \gamma_1 d) \times
(\gamma_2 a \mid \gamma_1 b)$ rectangular Dyson supermatrix. -/
@[expose] def rectOddDim (β : DysonIndex) (a b c d : ℕ) : ℕ :=
  (β.gamma2 * c) * (β.gamma1 * b) + (β.gamma1 * d) * (β.gamma2 * a)

/-- Total number of even coordinate entries of a square $(\gamma_2 c \mid \gamma_1 d)$ Dyson
supermatrix. -/
abbrev sqEvenDim (β : DysonIndex) (c d : ℕ) : ℕ := rectEvenDim β c d c d

/-- Total number of odd coordinate entries of a square $(\gamma_2 c \mid \gamma_1 d)$ Dyson
supermatrix. -/
abbrev sqOddDim (β : DysonIndex) (c d : ℕ) : ℕ := rectOddDim β c d c d

/-- Flattened vector of even block entries $(P, S)$ of a rectangular Dyson supermatrix. -/
def flattenEvenCoords {β : DysonIndex} {a b c d K : ℕ}
    (M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    Fin (rectEvenDim β a b c d) → ↥(grassmannGrading K 0) :=
  let e1 : Fin (β.gamma2 * c) × Fin (β.gamma2 * a) ≃ Fin ((β.gamma2 * c) * (β.gamma2 * a)) :=
    finProdFinEquiv
  let e2 : Fin (β.gamma1 * d) × Fin (β.gamma1 * b) ≃ Fin ((β.gamma1 * d) * (β.gamma1 * b)) :=
    finProdFinEquiv
  fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl k => M.P (e1.symm k).1 (e1.symm k).2
    | Sum.inr k => M.S (e2.symm k).1 (e2.symm k).2

theorem flattenEvenCoords_def {β : DysonIndex} {a b c d K : ℕ}
    (M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (idx : Fin (rectEvenDim β a b c d)) :
    flattenEvenCoords M idx = match finSumFinEquiv.symm idx with
      | Sum.inl k => M.P (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      | Sum.inr k => M.S (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Flattened vector of odd block entries $(Q, R)$ of a rectangular Dyson supermatrix. -/
def flattenOddCoords {β : DysonIndex} {a b c d K : ℕ}
    (M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    Fin (rectOddDim β a b c d) → ↥(grassmannGrading K 1) :=
  let e1 : Fin (β.gamma2 * c) × Fin (β.gamma1 * b) ≃ Fin ((β.gamma2 * c) * (β.gamma1 * b)) :=
    finProdFinEquiv
  let e2 : Fin (β.gamma1 * d) × Fin (β.gamma2 * a) ≃ Fin ((β.gamma1 * d) * (β.gamma2 * a)) :=
    finProdFinEquiv
  fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl k => M.Q (e1.symm k).1 (e1.symm k).2
    | Sum.inr k => M.R (e2.symm k).1 (e2.symm k).2

theorem flattenOddCoords_def {β : DysonIndex} {a b c d K : ℕ}
    (M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (idx : Fin (rectOddDim β a b c d)) :
    flattenOddCoords M idx = match finSumFinEquiv.symm idx with
      | Sum.inl k => M.Q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      | Sum.inr k => M.R (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Functorial evaluation of a holomorphic Berezin superfunction `f` on a rectangular Dyson
supermatrix `M` over `ComplexGrassmannAlgebra K`. -/
def evalHolomorphicRect {β : DysonIndex} {a b c d : ℕ}
    (f : HolomorphicSuperfunction (rectEvenDim β a b c d) (rectOddDim β a b c d))
    (K : ℕ)
    (M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) : ComplexGrassmannAlgebra K :=
  f.eval K (flattenEvenCoords M) (flattenOddCoords M)

theorem evalHolomorphicRect_def {β : DysonIndex} {a b c d : ℕ}
    (f : HolomorphicSuperfunction (rectEvenDim β a b c d) (rectOddDim β a b c d))
    (K : ℕ)
    (M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    evalHolomorphicRect f K M = f.eval K (flattenEvenCoords M) (flattenOddCoords M) := by rfl

@[simp]
theorem evalHolomorphicRect_zero {β : DysonIndex} {a b c d : ℕ} (K : ℕ)
    (M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    evalHolomorphicRect (0 : HolomorphicSuperfunction _ _) K M = 0 := by
  simp [evalHolomorphicRect_def]

@[simp]
theorem evalHolomorphicRect_one {β : DysonIndex} {a b c d : ℕ} (K : ℕ)
    (M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    evalHolomorphicRect (1 : HolomorphicSuperfunction _ _) K M = 1 := by
  simp [evalHolomorphicRect_def]

/-- Total number of even coordinate entries of a dual pair `(V₁, V₂)` of rectangular Dyson
supermatrices of shapes $(\gamma_2 c \mid \gamma_1 d) \times (\gamma_2 a \mid \gamma_1 b)$ and
$(\gamma_2 a \mid \gamma_1 b) \times (\gamma_2 c \mid \gamma_1 d)$. -/
@[expose] def rectPairEvenDim (β : DysonIndex) (a b c d : ℕ) : ℕ :=
  rectEvenDim β a b c d + rectEvenDim β c d a b

/-- Total number of odd coordinate entries of a dual pair `(V₁, V₂)` of rectangular Dyson
supermatrices. -/
@[expose] def rectPairOddDim (β : DysonIndex) (a b c d : ℕ) : ℕ :=
  rectOddDim β a b c d + rectOddDim β c d a b

/-- Flattened vector of even block entries of a dual pair `(V₁, V₂)` of rectangular Dyson
supermatrices. -/
def flattenPairEvenCoords {β : DysonIndex} {a b c d K : ℕ}
    (V₁ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (V₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))) :
    Fin (rectPairEvenDim β a b c d) → ↥(grassmannGrading K 0) :=
  fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl k => flattenEvenCoords V₁ k
    | Sum.inr k => flattenEvenCoords V₂ k

theorem flattenPairEvenCoords_def {β : DysonIndex} {a b c d K : ℕ}
    (V₁ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (V₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)))
    (idx : Fin (rectPairEvenDim β a b c d)) :
    flattenPairEvenCoords V₁ V₂ idx = match finSumFinEquiv.symm idx with
      | Sum.inl k => flattenEvenCoords V₁ k
      | Sum.inr k => flattenEvenCoords V₂ k := by rfl

/-- Flattened vector of odd block entries of a dual pair `(V₁, V₂)` of rectangular Dyson
supermatrices. -/
def flattenPairOddCoords {β : DysonIndex} {a b c d K : ℕ}
    (V₁ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (V₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))) :
    Fin (rectPairOddDim β a b c d) → ↥(grassmannGrading K 1) :=
  fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl k => flattenOddCoords V₁ k
    | Sum.inr k => flattenOddCoords V₂ k

theorem flattenPairOddCoords_def {β : DysonIndex} {a b c d K : ℕ}
    (V₁ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (V₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)))
    (idx : Fin (rectPairOddDim β a b c d)) :
    flattenPairOddCoords V₁ V₂ idx = match finSumFinEquiv.symm idx with
      | Sum.inl k => flattenOddCoords V₁ k
      | Sum.inr k => flattenOddCoords V₂ k := by rfl

/-- Functorial evaluation of a holomorphic Berezin superfunction `f` on a dual pair `(V₁, V₂)` of
rectangular Dyson supermatrices over `ComplexGrassmannAlgebra K`. -/
def evalHolomorphicRectPair {β : DysonIndex} {a b c d : ℕ}
    (f : HolomorphicSuperfunction (rectPairEvenDim β a b c d) (rectPairOddDim β a b c d))
    (K : ℕ)
    (V₁ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (V₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))) : ComplexGrassmannAlgebra K :=
  f.eval K (flattenPairEvenCoords V₁ V₂) (flattenPairOddCoords V₁ V₂)

theorem evalHolomorphicRectPair_def {β : DysonIndex} {a b c d : ℕ}
    (f : HolomorphicSuperfunction (rectPairEvenDim β a b c d) (rectPairOddDim β a b c d))
    (K : ℕ)
    (V₁ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (V₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))) :
    evalHolomorphicRectPair f K V₁ V₂ =
      f.eval K (flattenPairEvenCoords V₁ V₂) (flattenPairOddCoords V₁ V₂) := by rfl

@[simp]
theorem evalHolomorphicRectPair_zero {β : DysonIndex} {a b c d : ℕ} (K : ℕ)
    (V₁ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (V₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))) :
    evalHolomorphicRectPair (0 : HolomorphicSuperfunction _ _) K V₁ V₂ = 0 := by
  simp [evalHolomorphicRectPair_def]

@[simp]
theorem evalHolomorphicRectPair_one {β : DysonIndex} {a b c d : ℕ} (K : ℕ)
    (V₁ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (V₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))) :
    evalHolomorphicRectPair (1 : HolomorphicSuperfunction _ _) K V₁ V₂ = 1 := by
  simp [evalHolomorphicRectPair_def]

/-- Canonical rectangular $(\gamma_2 c \mid \gamma_1 d) \times (\gamma_2 a \mid \gamma_1 b)$ Dyson
supermatrix over `ComplexGrassmannAlgebra (a * d + b * c)` with standard odd coordinate generators
$\chi_{mn}, \chi_{mn}^*$ and $\zeta_{mn}, \zeta_{mn}^*$. -/
def dysonCanonicalRectSupermatrix (β : DysonIndex) (a b c d : ℕ)
    (xy : DysonRectBosonCoord β a b c d) :
    RectSupermatrix (grassmannGrading (a * d + b * c))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)) :=
  let K := a * d + b * c
  dysonRectSupermatrix β a b c d K xy
    (fun m n ↦ ⟨grassmannGen K (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))),
      grassmannGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannConjGen K (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))),
      grassmannConjGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannGen K (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))),
      grassmannGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannConjGen K (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))),
      grassmannConjGen_mem_one K _⟩)

theorem dysonCanonicalRectSupermatrix_def (β : DysonIndex) (a b c d : ℕ)
    (xy : DysonRectBosonCoord β a b c d) :
    dysonCanonicalRectSupermatrix β a b c d xy =
      let K := a * d + b * c
      dysonRectSupermatrix β a b c d K xy
        (fun m n ↦ ⟨grassmannGen K (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))),
          grassmannGen_mem_one K _⟩)
        (fun m n ↦ ⟨grassmannConjGen K (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))),
          grassmannConjGen_mem_one K _⟩)
        (fun m n ↦ ⟨grassmannGen K (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))),
          grassmannGen_mem_one K _⟩)
        (fun m n ↦ ⟨grassmannConjGen K (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))),
          grassmannConjGen_mem_one K _⟩) := by rfl

/-- Nilpotent tangent-space condition on an even perturbation $N$ of the circular ensemble
$\mathrm{CU}^{(4/\beta)}(d)$: every entry has vanishing scalar body, with $N^T = N$ at $\beta = 4$
and $N = J_d N^T J_d^T$ at $\beta = 1$. -/
def IsDysonCircularNilpotent (β : DysonIndex) (d K : ℕ)
    (N : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ↥(grassmannGrading K 0)) : Prop :=
  (∀ i j, grassmannBody K (N i j : ComplexGrassmannAlgebra K) = 0) ∧
    ((β : ℕ) = 4 → Nᵀ = N) ∧
    ((β : ℕ) = 1 →
      let J := (dysonDualSymplecticForm β d).map (evenOfScalar K)
      N = J * Nᵀ * Jᵀ)

theorem isDysonCircularNilpotent_iff (β : DysonIndex) (d K : ℕ)
    (N : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ↥(grassmannGrading K 0)) :
    IsDysonCircularNilpotent β d K N ↔
      (∀ i j, grassmannBody K (N i j : ComplexGrassmannAlgebra K) = 0) ∧
        ((β : ℕ) = 4 → Nᵀ = N) ∧
        ((β : ℕ) = 1 →
          let J := (dysonDualSymplecticForm β d).map (evenOfScalar K)
          N = J * Nᵀ * Jᵀ) := Iff.rfl

/-- Circular matrix
$U \mathrm{diag}(e^{i\varphi_1} I_{\gamma_1}, \dots, e^{i\varphi_d} I_{\gamma_1}) U^\dagger
\in M_{\gamma_1(\beta) d}(\mathbb{C})$ in eigenvalue-angle coordinates on
$\mathrm{CU}^{(4/\beta)}(d)$. -/
def circularMatrixEval (β : DysonIndex) (d : ℕ)
    (U : DysonUnitaryGroup β.dual d) (φ : Fin d → ℝ) :
    Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ℂ :=
  let e : Fin (β.dual.gamma2 * d) ≃ Fin (β.gamma1 * d) := finCongr (by rw [β.gamma2_dual])
  let diagMat : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ :=
    if h4 : (β.dual : ℕ) = 4 then
      let es : Fin d ⊕ Fin d ≃ Fin (β.dual.gamma2 * d) :=
        (dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
      let D : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))
      Matrix.reindex es es (Matrix.fromBlocks D 0 0 D)
    else
      have hg1 : β.dual.gamma2 = 1 := by
        rcases β.dual.eq_cases with h | h | h
        · rw [h]; rfl
        · rw [h]; rfl
        · exact absurd (by rw [h]; rfl) h4
      let es : Fin d ≃ Fin (β.dual.gamma2 * d) := finCongr (by rw [hg1, one_mul])
      Matrix.reindex es es (Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
  Matrix.reindex e e
    ((U : Matrix _ _ ℂ) * diagMat * star (U : Matrix _ _ ℂ))

theorem circularMatrixEval_def (β : DysonIndex) (d : ℕ)
    (U : DysonUnitaryGroup β.dual d) (φ : Fin d → ℝ) :
    circularMatrixEval β d U φ =
      let e : Fin (β.dual.gamma2 * d) ≃ Fin (β.gamma1 * d) := finCongr (by rw [β.gamma2_dual])
      let diagMat : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ :=
        if h4 : (β.dual : ℕ) = 4 then
          let es : Fin d ⊕ Fin d ≃ Fin (β.dual.gamma2 * d) :=
            (dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
          let D : Matrix (Fin d) (Fin d) ℂ :=
            Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))
          Matrix.reindex es es (Matrix.fromBlocks D 0 0 D)
        else
          have hg1 : β.dual.gamma2 = 1 := by
            rcases β.dual.eq_cases with h | h | h
            · rw [h]; rfl
            · rw [h]; rfl
            · exact absurd (by rw [h]; rfl) h4
          let es : Fin d ≃ Fin (β.dual.gamma2 * d) := finCongr (by rw [hg1, one_mul])
          Matrix.reindex es es (Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
      Matrix.reindex e e ((U : Matrix _ _ ℂ) * diagMat * star (U : Matrix _ _ ℂ)) := by rfl

/-! ### Section 2: Literature Pillars and Inductive Multi-Step Reduction -/

/-- **Littelmann--Sommers--Zirnbauer orthosymplectic invariant factorization** (A. Sergeev,
*Michigan Math. J.* **49**, 113--146 and 147--168, 2001; P. Littelmann, H.-J. Sommers, and
M. R. Zirnbauer, *Commun. Math. Phys.* **283**, 343--395, 2008, Theorem 1 / Section 2.3):
Every holomorphic Berezin superfunction $f$ on dual pairs $(V_1, V_2)$ of
$(\gamma_2 c \mid \gamma_1 d) \times (\gamma_2 a \mid \gamma_1 b)$ and
$(\gamma_2 a \mid \gamma_1 b) \times (\gamma_2 c \mid \gamma_1 d)$ rectangular Dyson supermatrices
that is invariant under the simultaneous gauge action $(V_1, V_2) \mapsto (V_1 U^\dagger, U V_2)$
of $U \in U^{(\beta)}(a/b)$ factors on $(\widehat{\Pi}_\psi^{(\mathrm{C})} \widehat{V},
\widehat{V}^\dagger \widehat{\Pi}_\psi^{(\mathrm{C})})$ through a holomorphic Berezin
superfunction $F$ of the Wick-rotated Wishart supermatrix
$\widehat{B}_\psi = \widehat{\Pi}_\psi^{(\mathrm{C})} (\tilde{\gamma}^{-1} \widehat{V}
\widehat{V}^\dagger) \widehat{\Pi}_\psi^{(\mathrm{C})}$. -/
megatheorem littelmann_sommers_zirnbauer_wishart_invariant
    (β : DysonIndex) (a b c d : ℕ) (ψ : ℝ)
    (f : HolomorphicSuperfunction (rectPairEvenDim β a b c d) (rectPairOddDim β a b c d))
    (hinv : ∀ (K : ℕ)
      (V₁ : RectSupermatrix (grassmannGrading K)
        (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
        (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
      (V₂ : RectSupermatrix (grassmannGrading K)
        (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))
        (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)))
      (U : OrthosymplecticSupergroup β a b K),
      evalHolomorphicRectPair f K (V₁.hMul U.1.superAdjoint) (U.1.hMul V₂) =
        evalHolomorphicRectPair f K V₁ V₂) :
    ∃ F : HolomorphicSuperfunction (sqEvenDim β c d) (sqOddDim β c d),
      ∀ (K : ℕ) (xy : DysonRectBosonCoord β a b c d)
        (ζ ζ_star : Fin b → Fin c → ↥(grassmannGrading K 1))
        (χ χ_star : Fin a → Fin d → ↥(grassmannGrading K 1)),
        (∀ m n, (ζ_star m n : ComplexGrassmannAlgebra K) =
          superStar (ζ m n : ComplexGrassmannAlgebra K)) →
        (∀ m n, (χ_star m n : ComplexGrassmannAlgebra K) =
          superStar (χ m n : ComplexGrassmannAlgebra K)) →
        let V := dysonRectSupermatrix β a b c d K xy ζ ζ_star χ χ_star
        evalHolomorphicRect F K (dysonWickWishartSupermatrix β V ψ) =
          evalHolomorphicRectPair f K
            ((dysonWickCol β c d K ψ).hMul V)
            (V.superAdjoint.hMul (dysonWickCol β c d K ψ))

/-- **Parisi--Sourlas--Constantinescu elementary dimensional reduction** (G. Parisi and
N. Sourlas, *Phys. Rev. Lett.* **43**, 744--745, 1979; F. Constantinescu, *J. Stat. Phys.* **50**,
1167--1177, 1988; M. Kieburg, H. Kohler, and T. Guhr, *J. Math. Phys.* **50**, 013528, 2009,
Theorems III.1--III.3):
For any holomorphic Berezin superfunction $F$ on $(\gamma_2 c \mid \gamma_1 d)$ supermatrices
whose Wishart pullbacks $\widehat{V} \mapsto F(\widehat{B}_\psi(\widehat{V}))$ are Schwartz
superfunctions, integrating $F(\widehat{B}_\psi)$ over $(a + \gamma_1(\beta), b + \gamma_2(\beta))$
rectangular Dyson supermatrices reduces to $(a, b)$ rectangular Dyson supermatrices with prefactor
$(-\gamma_1 \pi)^{\gamma_2 c} (\gamma_2 \pi)^{\gamma_1 d}$. -/
theorem kieburg_kohler_guhr_elementary_step_reduction
    (β : DysonIndex) (a b c d : ℕ) (ψ : ℝ)
    (F : HolomorphicSuperfunction (sqEvenDim β c d) (sqOddDim β c d))
    (pullback : ∀ a' b' : ℕ,
      SchwartzSuperfunction (DysonRectBosonCoord β a' b' c d) (a' * d + b' * c))
    (hpull : ∀ (a' b' : ℕ) (xy : DysonRectBosonCoord β a' b' c d),
      (pullback a' b').eval xy =
        evalHolomorphicRect F (a' * d + b' * c)
          (dysonWickWishartSupermatrix β (dysonCanonicalRectSupermatrix β a' b' c d xy) ψ)) :
    berezinLebesgueIntegral volume (pullback (a + β.gamma1) (b + β.gamma2)) =
      (((-(β.gamma1 : ℂ) * Real.pi) ^ (β.gamma2 * c)) *
        (((β.gamma2 : ℂ) * Real.pi) ^ (β.gamma1 * d))) *
        berezinLebesgueIntegral volume (pullback a b) :=
  PaperLib.ProbabilityTheory.parisi_sourlas_wishart_step_reduction β a b c d ψ F pullback
    (fun a' b' xy ↦ by
      rw [hpull a' b' xy, evalHolomorphicRect_def, dysonCanonicalRectSupermatrix_def]
      congr 1 <;> funext idx <;> simp only [flattenEvenCoords_def, flattenOddCoords_def] <;>
        cases finSumFinEquiv.symm idx <;> rfl)

/-- Iterated $k$-step Parisi--Sourlas--Constantinescu dimensional reduction from
$(a_0 + k \gamma_1, b_0 + k \gamma_2)$ to $(a_0, b_0)$, proved by induction on $k$ from
`kieburg_kohler_guhr_elementary_step_reduction`. -/
theorem kieburg_kohler_guhr_wishart_reduction_iter
    (β : DysonIndex) (a₀ b₀ c d k : ℕ) (ψ : ℝ)
    (F : HolomorphicSuperfunction (sqEvenDim β c d) (sqOddDim β c d))
    (pullback : ∀ a' b' : ℕ,
      SchwartzSuperfunction (DysonRectBosonCoord β a' b' c d) (a' * d + b' * c))
    (hpull : ∀ (a' b' : ℕ) (xy : DysonRectBosonCoord β a' b' c d),
      (pullback a' b').eval xy =
        evalHolomorphicRect F (a' * d + b' * c)
          (dysonWickWishartSupermatrix β (dysonCanonicalRectSupermatrix β a' b' c d xy) ψ)) :
    berezinLebesgueIntegral volume
        (pullback (a₀ + k * β.gamma1) (b₀ + k * β.gamma2)) =
      (((-(β.gamma1 : ℂ) * Real.pi) ^ ((k * β.gamma2) * c)) *
        (((β.gamma2 : ℂ) * Real.pi) ^ ((k * β.gamma1) * d))) *
        berezinLebesgueIntegral volume (pullback a₀ b₀) := by
  induction k with
  | zero => rw [zero_mul, zero_mul, add_zero, add_zero]; simp
  | succ k ih =>
    rw [show a₀ + (k + 1) * β.gamma1 = (a₀ + k * β.gamma1) + β.gamma1 by ring,
      show b₀ + (k + 1) * β.gamma2 = (b₀ + k * β.gamma2) + β.gamma2 by ring,
      kieburg_kohler_guhr_elementary_step_reduction β _ _ c d ψ F pullback hpull, ih, ← mul_assoc,
      show (k + 1) * β.gamma2 * c = β.gamma2 * c + k * β.gamma2 * c by ring,
      show (k + 1) * β.gamma1 * d = β.gamma1 * d + k * β.gamma1 * d by ring, pow_add, pow_add]
    ring

/-- Full dimensional reduction of supersymmetric Wishart integrals from $(a, b)$ to the minimal
residual pair $(\tilde{a}, \tilde{b}) = (\mathrm{dysonReducedA}\,\beta\,a\,b,
\mathrm{dysonReducedB}\,\beta\,b)$ whenever $\gamma_1 \lfloor b / \gamma_2 \rfloor \le a$. -/
theorem kieburg_kohler_guhr_wishart_dim_reduction
    (β : DysonIndex) {a b : ℕ} (c d : ℕ) (ψ : ℝ)
    (hab : β.gamma1 * dysonReductionSteps β b ≤ a)
    (F : HolomorphicSuperfunction (sqEvenDim β c d) (sqOddDim β c d))
    (pullback : ∀ a' b' : ℕ,
      SchwartzSuperfunction (DysonRectBosonCoord β a' b' c d) (a' * d + b' * c))
    (hpull : ∀ (a' b' : ℕ) (xy : DysonRectBosonCoord β a' b' c d),
      (pullback a' b').eval xy =
        evalHolomorphicRect F (a' * d + b' * c)
          (dysonWickWishartSupermatrix β (dysonCanonicalRectSupermatrix β a' b' c d xy) ψ)) :
    berezinLebesgueIntegral volume (pullback a b) =
      dysonDimReductionConst β a (dysonReducedA β a b) b (dysonReducedB β b) c d *
        berezinLebesgueIntegral volume (pullback (dysonReducedA β a b) (dysonReducedB β b)) := by
  let k := dysonReductionSteps β b; let a₀ := dysonReducedA β a b; let b₀ := dysonReducedB β b
  have ha : a = a₀ + k * β.gamma1 := by
    dsimp only [a₀]; rw [dysonReducedA_def, mul_comm k, Nat.sub_add_cancel hab]
  have hb : b = b₀ + k * β.gamma2 := (dysonReducedB_add_steps_mul_gamma2 β b).symm
  rw [dysonDimReductionConst_def, show b - b₀ = k * β.gamma2 by omega,
    show a - a₀ = k * β.gamma1 by omega]
  have key : ∀ a₁ b₁ : ℕ, a₁ = a₀ + k * β.gamma1 → b₁ = b₀ + k * β.gamma2 →
      berezinLebesgueIntegral volume (pullback a₁ b₁) =
        ((-(β.gamma1 : ℂ) * Real.pi) ^ (k * β.gamma2 * c) *
          ((β.gamma2 : ℂ) * Real.pi) ^ (k * β.gamma1 * d)) *
          berezinLebesgueIntegral volume (pullback a₀ b₀) := by
    rintro a₁ b₁ rfl rfl
    exact kieburg_kohler_guhr_wishart_reduction_iter β a₀ b₀ c d k ψ F pullback hpull
  exact key a b ha hb

/-- **Cauchy--Stokes nilpotent contour-shift invariance on $\mathrm{CU}^{(4/\beta)}(d)$** (Sommers,
*Acta Phys. Pol. B* **38**, 4105--4110, 2007; Littelmann, Sommers, and Zirnbauer,
*Commun. Math. Phys.* **283**, 343--395, 2008, Theorem 1.6 / Section 3.4):
For any entire function $g$ of a $(\gamma_1 d) \times (\gamma_1 d)$ matrix, any linear functional
$\ell : \Lambda_{2K} \to \mathbb{C}$, any nilpotent symmetric-space perturbation $N$, and any real
exponent $\kappa$ satisfying the circular quantization condition $d = 0$ or
$\gamma_1(\beta) \kappa - 2(d - 1)/\beta \in \mathbb{Z}$, shifting $\rho_2 \mapsto \rho_2 - N$
on the Shilov boundary $\mathrm{CU}^{(4/\beta)}(d)$ transfers the shift to the determinant factor
$\det(I + \rho_2^{-1} N)^{-\kappa}$. -/
megatheorem littelmann_sommers_zirnbauer_circular_nilpotent_shift
    (β : DysonIndex) (d K : ℕ) (κ : ℝ)
    (hκ : d = 0 ∨ ∃ m : ℤ, (β.gamma1 : ℝ) * κ - 2 * ((d : ℝ) - 1) / (β : ℝ) = m)
    (g : (Fin ((β.gamma1 * d) * (β.gamma1 * d)) → ℂ) → ℂ)
    (hg : ContDiff ℂ ∞ g)
    (N : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ↥(grassmannGrading K 0))
    (hN : IsDysonCircularNilpotent β d K N)
    (ℓ : ComplexGrassmannAlgebra K →ₗ[ℂ] ℂ) :
    ∫ U : DysonUnitaryGroup β.dual d,
      (∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        ℓ (holomorphicEvenEval K g
          (fun idx ↦ ((circularMatrixEval β d U φ).map (evenOfScalar K) - N)
            (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) *
          signedUnitCircleVandermonde β d φ *
          (∏ j : Fin d, Complex.exp
            (Complex.I * ((1 - (β.gamma1 : ℝ) * κ : ℝ) : ℂ) * (φ j : ℂ))) /
          ((2 * Real.pi : ℂ) ^ d)) ∂(dysonUnitaryHaarMeasure β.dual d) =
    ∫ U : DysonUnitaryGroup β.dual d,
      (∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        ℓ (holomorphicEvenEval K g
            (fun idx ↦ ((circularMatrixEval β d U φ).map (evenOfScalar K))
              (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) *
          grassmannDetCpow
            (1 + ((circularMatrixEval β d U φ)ᴴ).map (evenOfScalar K) * N) (-(κ : ℂ))) *
          signedUnitCircleVandermonde β d φ *
          (∏ j : Fin d, Complex.exp
            (Complex.I * ((1 - (β.gamma1 : ℝ) * κ : ℝ) : ℂ) * (φ j : ℂ))) /
          ((2 * Real.pi : ℂ) ^ d)) ∂(dysonUnitaryHaarMeasure β.dual d)

/-! ### Section 3: Unmarked Base-Case and Sharpness Theorems (Standard Lean Axioms) -/

/-- Unconditional zero-column ($a = b = 0$) base case of
`littelmann_sommers_zirnbauer_wishart_invariant`, proved under standard Lean axioms. -/
theorem wishart_invariant_zero_dim
    (β : DysonIndex) (c d : ℕ) (ψ : ℝ)
    (f : HolomorphicSuperfunction (rectPairEvenDim β 0 0 c d) (rectPairOddDim β 0 0 c d)) :
    ∃ F : HolomorphicSuperfunction (sqEvenDim β c d) (sqOddDim β c d),
      ∀ (K : ℕ) (xy : DysonRectBosonCoord β 0 0 c d)
        (ζ ζ_star : Fin 0 → Fin c → ↥(grassmannGrading K 1))
        (χ χ_star : Fin 0 → Fin d → ↥(grassmannGrading K 1)),
        let V := dysonRectSupermatrix β 0 0 c d K xy ζ ζ_star χ χ_star
        evalHolomorphicRect F K (dysonWickWishartSupermatrix β V ψ) =
          evalHolomorphicRectPair f K
            ((dysonWickCol β c d K ψ).hMul V)
            (V.superAdjoint.hMul (dysonWickCol β c d K ψ)) := by
  refine ⟨HolomorphicSuperfunction.ofHolomorphic (fun _ ↦ f.coeff ∅ 0) contDiff_const,
    fun K xy ζ ζ_star χ χ_star ↦ ?_⟩
  have hV0 : dysonRectSupermatrix β 0 0 c d K xy ζ ζ_star χ χ_star = 0 := by
    ext i j : 2 <;> exact Fin.elim0 (finCongr (Nat.mul_zero _) j)
  have hev0 : flattenPairEvenCoords
      (0 : RectSupermatrix (grassmannGrading K) (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
        (Fin (β.gamma2 * 0)) (Fin (β.gamma1 * 0)))
      (0 : RectSupermatrix (grassmannGrading K) (Fin (β.gamma2 * 0)) (Fin (β.gamma1 * 0))
        (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))) = fun _ ↦ evenOfScalar K 0 := by
    ext idx; exact Fin.elim0 (finCongr (by simp [rectPairEvenDim, rectEvenDim]) idx)
  dsimp only
  rw [hV0, dysonWickWishartSupermatrix_def, dysonWishartSupermatrix_def,
    RectSupermatrix.zero_hMul, smul_zero, RectSupermatrix.zero_hMul, RectSupermatrix.hMul_zero,
    RectSupermatrix.hMul_zero, RectSupermatrix.superAdjoint_zero, RectSupermatrix.zero_hMul,
    evalHolomorphicRect_def, evalHolomorphicRectPair_def,
    HolomorphicSuperfunction.eval_ofHolomorphic, holomorphicEvenEval_const, hev0,
    HolomorphicSuperfunction.eval_evenOfScalar, Finset.sum_eq_single ∅]
  · rw [oddMonomial_empty, ← Algebra.algebraMap_eq_smul_one]; rfl
  · intro S _ hS; obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact False.elim (Fin.elim0 (finCongr (by simp [rectPairOddDim, rectOddDim]) x))
  · exact fun h ↦ absurd (Finset.mem_univ ∅) h

private lemma berezinIntegral_one_one : berezinIntegral 1 (1 : ComplexGrassmannAlgebra 1) = 0 :=
  berezinIntegral_eq_zero_of_mem_exteriorPower_lt
    (SetLike.one_mem_graded (fun n ↦ ⋀[ℂ]^n (Fin 1 ⊕ Fin 1 → ℂ))) (by omega)

private abbrev sharpnessEta0 : ComplexGrassmannAlgebra 1 := grassmannConjGen 1 0 * grassmannGen 1 0

private abbrev sharpnessEta : ↥(grassmannGrading 1 0) :=
  ⟨sharpnessEta0, (show (1 + 1 : ZMod 2) = 0 from rfl) ▸
    SetLike.mul_mem_graded (grassmannConjGen_mem_one 1 0) (grassmannGen_mem_one 1 0)⟩

private abbrev uIdx2 : Fin (DysonIndex.unitary.gamma2 * 1) := ⟨0, by decide⟩

private abbrev uIdx1 : Fin (DysonIndex.unitary.gamma1 * 1) := ⟨0, by decide⟩

private abbrev sharpnessN1 : Matrix (Fin (DysonIndex.unitary.gamma1 * 1))
    (Fin (DysonIndex.unitary.gamma1 * 1)) ↥(grassmannGrading 1 0) :=
  Matrix.of fun _ _ ↦ sharpnessEta

private abbrev sharpnessG1 :
    (Fin ((DysonIndex.unitary.gamma1 * 1) * (DysonIndex.unitary.gamma1 * 1)) → ℂ) → ℂ :=
  fun z ↦ z ⟨0, by decide⟩

private lemma berezinIntegral_sharpnessEta0 :
    berezinIntegral 1 sharpnessEta0 = 1 := by
  simpa [sharpnessEta0] using berezinIntegral_prod_conjGen_mul_gen 1

private lemma soul_zero_eq_zero (x : ↥(grassmannGrading 0 0)) :
    grassmannSoul 0 (x : ComplexGrassmannAlgebra 0) = 0 := by
  simpa using prod_fin_soul_eq_zero_of_gt (K := 0) (n := 1)
    (fun _ ↦ grassmannSoul 0 (x : ComplexGrassmannAlgebra 0))
    (fun _ ↦ grassmannSoul_mem_zero x.2) (fun _ ↦ grassmannBody_soul 0 _) (by omega)

private lemma holomorphicEvenEval_of_vanish {N₀ K k : ℕ} (f : (Fin N₀ → ℂ) → ℂ)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) (hvan : ∀ m, iteratedFDeriv ℂ (m + k) f = 0) :
    holomorphicEvenEval K f z =
      ∑ n ∈ Finset.range (min (K + 1) k), (n.factorial : ℂ)⁻¹ • ∑ α : Fin n → Fin N₀,
        (iteratedFDeriv ℂ n f (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K))
          (fun r ↦ Pi.single (α r) 1)) • (List.ofFn fun r : Fin n ↦
            grassmannSoul K (z (α r) : ComplexGrassmannAlgebra K)).prod := by
  rw [holomorphicEvenEval_def]
  refine (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun n hn hlt ↦ ?_).symm
  rw [Finset.mem_range] at hn hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ n); rw [hvan m]; simp

private lemma iteratedFDeriv_proj_ge_two {N₀ : ℕ} (j : Fin N₀) :
    ∀ m : ℕ, iteratedFDeriv ℂ (m + 2) (fun x : Fin N₀ → ℂ ↦ x j) = 0
  | 0 => by
    have hf : fderiv ℂ (fun x : Fin N₀ → ℂ ↦ x j) = fun _ ↦ ContinuousLinearMap.proj (R := ℂ) j :=
      funext fun y ↦ ((ContinuousLinearMap.proj (R := ℂ) j).hasFDerivAt (x := y)).fderiv
    ext z v; change iteratedFDeriv ℂ 2 _ z v = 0; rw [iteratedFDeriv_two_apply, hf]; simp
  | m + 1 => by
    ext z v; change iteratedFDeriv ℂ ((m + 2) + 1) _ z v = 0
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, iteratedFDeriv_proj_ge_two j m,
      fderiv_zero]; simp

private lemma holomorphicEvenEval_proj {N₀ : ℕ} (K : ℕ) (j : Fin N₀)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    holomorphicEvenEval K (fun x : Fin N₀ → ℂ ↦ x j) z = (z j : ComplexGrassmannAlgebra K) := by
  let b := fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K)
  let s := fun i ↦ grassmannSoul K (z i : ComplexGrassmannAlgebra K)
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N₀ ↦ ℂ) j
  have hsum1 : ∑ α : Fin 1 → Fin N₀, (iteratedFDeriv ℂ 1 (fun x : Fin N₀ → ℂ ↦ x j) b
      (fun r ↦ Pi.single (α r) 1)) • (List.ofFn fun r : Fin 1 ↦ s (α r)).prod = s j := by
    have hfd : fderiv ℂ (fun x : Fin N₀ → ℂ ↦ x j) b = p := (p.hasFDerivAt (x := b)).fderiv
    rw [Finset.sum_eq_single (fun _ ↦ j) (fun α _ hα ↦ by
      have hne : α 0 ≠ j := fun h ↦ hα (funext fun r ↦ by rw [Fin.eq_zero r, h])
      rw [iteratedFDeriv_one_apply, hfd]
      change (Pi.single (M := fun _ : Fin N₀ ↦ ℂ) (α 0) (1 : ℂ) j) • _ = 0; simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [iteratedFDeriv_one_apply, hfd, p]
  rw [holomorphicEvenEval_of_vanish _ z (iteratedFDeriv_proj_ge_two j)]
  rcases K with _ | K'
  · rw [show min (0 + 1) 2 = 1 by decide, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Finset.univ_unique,
      Finset.sum_singleton, iteratedFDeriv_zero_apply, List.ofFn_zero, List.prod_nil,
      ← Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [← grassmannBody_add_soul 0 (z j), soul_zero_eq_zero (z j), add_zero]; rfl
  · rw [show min ((K' + 1) + 1) 2 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one, hsum1]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      Finset.univ_unique, Finset.sum_singleton, iteratedFDeriv_zero_apply, List.ofFn_zero,
      List.prod_nil, ← Algebra.algebraMap_eq_smul_one]
    exact grassmannBody_add_soul (K' + 1) (z j)

private lemma iteratedFDeriv_mul_two_ge_three {N₀ : ℕ} (e₀ e₁ : Fin N₀) :
    ∀ m : ℕ, iteratedFDeriv ℂ (m + 3) (fun x : Fin N₀ → ℂ ↦ x e₀ * x e₁) = 0
  | 0 => by
    let p0 := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N₀ ↦ ℂ) e₀
    let p1 := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N₀ ↦ ℂ) e₁
    have hf : fderiv ℂ (fun x : Fin N₀ → ℂ ↦ x e₀ * x e₁) =
        (p0.smulRight p1 + p1.smulRight p0 : (Fin N₀ → ℂ) →L[ℂ] ((Fin N₀ → ℂ) →L[ℂ] ℂ)) :=
      funext fun b ↦ ((p0.hasFDerivAt (x := b)).mul (p1.hasFDerivAt (x := b))).fderiv
    have h2 : iteratedFDeriv ℂ 2 (fun x : Fin N₀ → ℂ ↦ x e₀ * x e₁) =
        fun _ ↦ iteratedFDeriv ℂ 2 (fun x : Fin N₀ → ℂ ↦ x e₀ * x e₁) 0 := by
      ext b m; simp only [iteratedFDeriv_two_apply, hf, ContinuousLinearMap.fderiv]
    ext b v; change iteratedFDeriv ℂ (2 + 1) _ b v = 0
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h2, fderiv_fun_const]; simp
  | m + 1 => by
    ext b v; change iteratedFDeriv ℂ ((m + 3) + 1) _ b v = 0
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      iteratedFDeriv_mul_two_ge_three e₀ e₁ m, fderiv_zero]; simp

private lemma holomorphicEvenEval_mul_two {N₀ : ℕ} (K : ℕ) (e₀ e₁ : Fin N₀)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    holomorphicEvenEval K (fun x : Fin N₀ → ℂ ↦ x e₀ * x e₁) z =
      (z e₀ : ComplexGrassmannAlgebra K) * (z e₁ : ComplexGrassmannAlgebra K) := by
  let b := fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K)
  let s := fun i ↦ grassmannSoul K (z i : ComplexGrassmannAlgebra K)
  let p0 := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N₀ ↦ ℂ) e₀
  let p1 := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N₀ ↦ ℂ) e₁
  have hf : fderiv ℂ (fun x : Fin N₀ → ℂ ↦ x e₀ * x e₁) =
      (p0.smulRight p1 + p1.smulRight p0 : (Fin N₀ → ℂ) →L[ℂ] ((Fin N₀ → ℂ) →L[ℂ] ℂ)) :=
    funext fun y ↦ ((p0.hasFDerivAt (x := y)).mul (p1.hasFDerivAt (x := y))).fderiv
  have hsum1 : ∑ α : Fin 1 → Fin N₀, (iteratedFDeriv ℂ 1 (fun x : Fin N₀ → ℂ ↦ x e₀ * x e₁) b
      (fun r ↦ Pi.single (α r) 1)) • (List.ofFn fun r : Fin 1 ↦ s (α r)).prod =
      b e₁ • s e₀ + b e₀ • s e₁ := by
    rw [← Equiv.sum_comp (⟨fun i _ ↦ i, fun α ↦ α 0, fun _ ↦ rfl,
      fun α ↦ funext fun r ↦ by rw [Fin.eq_zero r]⟩ : Fin N₀ ≃ (Fin 1 → Fin N₀))]
    simp only [Equiv.coe_fn_mk, iteratedFDeriv_one_apply, hf, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
      Pi.single_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, p0,
      p1, mul_ite, mul_zero, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rw [add_comm]
  have hsum2 : ∑ α : Fin 2 → Fin N₀, (iteratedFDeriv ℂ 2 (fun x : Fin N₀ → ℂ ↦ x e₀ * x e₁) b
      (fun r ↦ Pi.single (α r) 1)) • (List.ofFn fun r : Fin 2 ↦ s (α r)).prod =
      (2 : ℂ) • (s e₀ * s e₁) := by
    let e2 : Fin N₀ × Fin N₀ ≃ (Fin 2 → Fin N₀) :=
      ⟨fun q ↦ ![q.1, q.2], fun α ↦ (α 0, α 1), fun ⟨_, _⟩ ↦ by simp,
        fun α ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
    have hf2 : ∀ x y : Fin N₀,
        iteratedFDeriv ℂ 2 (fun u : Fin N₀ → ℂ ↦ u e₀ * u e₁) b ![Pi.single x 1, Pi.single y 1] =
        (if x = e₀ ∧ y = e₁ then (1 : ℂ) else 0) +
          (if x = e₁ ∧ y = e₀ then 1 else 0) := fun x y ↦ by
      rw [iteratedFDeriv_two_apply, hf, ContinuousLinearMap.fderiv]
      by_cases hx0 : e₀ = x <;> by_cases hx1 : e₁ = x <;>
        simp [p0, p1, hx0, hx1, Pi.single_apply, eq_comm]
    have hpair : ∀ a c : Fin N₀, (∑ x : Fin N₀, ∑ y : Fin N₀,
        (if x = a ∧ y = c then (1 : ℂ) else 0) • (s x * s y)) = s a * s c := fun a c ↦ by
      rw [Fintype.sum_eq_single a (fun _ h ↦ by simp [h]),
        Fintype.sum_eq_single c (fun _ h ↦ by simp [h])]; simp
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    simp only [e2, Equiv.coe_fn_mk, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp_rw [show ∀ x y : Fin N₀, (fun r : Fin 2 ↦ Pi.single (![x, y] r) (1 : ℂ)) =
        ![Pi.single x 1, Pi.single y 1] from fun x y ↦ by ext i; fin_cases i <;> rfl,
      hf2, add_smul, Finset.sum_add_distrib, hpair]
    rw [(commute_of_mem_zero (grassmannSoul_mem_zero (z e₁).2) (s e₀)).eq, ← two_smul ℂ]
  have hprod : (z e₀ : ComplexGrassmannAlgebra K) * (z e₁ : ComplexGrassmannAlgebra K) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (b e₀ * b e₁) + (b e₁ • s e₀ + b e₀ • s e₁) +
        s e₀ * s e₁ := by
    conv_lhs => rw [← grassmannBody_add_soul K (z e₀), ← grassmannBody_add_soul K (z e₁)]
    rw [add_mul, mul_add, mul_add, ← map_mul, ← Algebra.smul_def,
      ← Algebra.commutes (b e₁) (s e₀), ← Algebra.smul_def]; dsimp only [b, s]; abel
  rw [holomorphicEvenEval_of_vanish _ z (iteratedFDeriv_mul_two_ge_three e₀ e₁), hprod]
  rcases K with _ | _ | K'
  · dsimp only [s]; rw [soul_zero_eq_zero (z e₀), soul_zero_eq_zero (z e₁)]
    simp [← Algebra.algebraMap_eq_smul_one, map_mul]; rfl
  · have hs01 : s e₀ * s e₁ = 0 := by
      simpa [List.ofFn_succ] using prod_fin_soul_eq_zero_of_gt (K := 1) (n := 2)
        ![s e₀, s e₁] (fun r ↦ by fin_cases r <;> exact grassmannSoul_mem_zero (z _).2)
        (fun r ↦ by fin_cases r <;> exact grassmannBody_soul 1 _) (by omega)
    rw [show min (1 + 1) 3 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one, hs01,
      add_zero, hsum1]; simp [← Algebra.algebraMap_eq_smul_one, map_mul]; rfl
  · rw [show min ((K' + 2) + 1) 3 = 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hsum2, hsum1, smul_smul, Nat.factorial_two, Nat.cast_ofNat,
      inv_mul_cancel₀ two_ne_zero, one_smul]
    simp [← Algebra.algebraMap_eq_smul_one, map_mul]; rfl

private lemma eq_zero_of_fin_gamma2_one (k : Fin (DysonIndex.unitary.gamma2 * 1)) : k = uIdx2 :=
  Fin.ext (by have hk := k.isLt; simp [DysonIndex.gamma2_unitary] at hk; omega)

private lemma eq_zero_of_fin_gamma1_one (k : Fin (DysonIndex.unitary.gamma1 * 1)) : k = uIdx1 :=
  Fin.ext (by have hk := k.isLt; simp [DysonIndex.gamma1_unitary] at hk; omega)

private lemma flattenEvenCoords_inl {β : DysonIndex} {a b c d K : ℕ}
    (M : RectSupermatrix (grassmannGrading K) (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (i : Fin (β.gamma2 * c)) (j : Fin (β.gamma2 * a)) :
    flattenEvenCoords M (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j)))) = M.P i j := by
  dsimp only [flattenEvenCoords]; rw [Equiv.symm_apply_apply]
  dsimp only; rw [Equiv.symm_apply_apply]

private lemma unitary_1010_ext {K : ℕ}
    {A B : RectSupermatrix (grassmannGrading K) (Fin (DysonIndex.unitary.gamma2 * 1))
      (Fin (DysonIndex.unitary.gamma1 * 0)) (Fin (DysonIndex.unitary.gamma2 * 1))
      (Fin (DysonIndex.unitary.gamma1 * 0))}
    (h : (A.P uIdx2 uIdx2 : ComplexGrassmannAlgebra K) =
      (B.P uIdx2 uIdx2 : ComplexGrassmannAlgebra K)) : A = B := by
  ext r s : 3; · rwa [eq_zero_of_fin_gamma2_one r, eq_zero_of_fin_gamma2_one s]
  all_goals first | exact Fin.elim0 (finCongr (Nat.mul_zero _) s) |
    exact Fin.elim0 (finCongr (Nat.mul_zero _) r)

private abbrev UnitaryM10 := RectSupermatrix (grassmannGrading 0)
  (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))
  (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))

private lemma rect_unitary_1010_hMul (a b : ℂ) :
    (⟨Matrix.of fun _ _ ↦ evenOfScalar 0 a, 0, 0, 0⟩ : UnitaryM10).hMul
      (⟨Matrix.of fun _ _ ↦ evenOfScalar 0 b, 0, 0, 0⟩ : UnitaryM10) =
    (⟨Matrix.of fun _ _ ↦ evenOfScalar 0 (a * b), 0, 0, 0⟩ : UnitaryM10) := by
  refine unitary_1010_ext ?_
  rw [RectSupermatrix.hMul_P, Matrix.add_apply, oddMulOdd_zero_left, Matrix.zero_apply, add_zero,
    Matrix.mul_apply, Submodule.coe_sum, Fintype.sum_eq_single uIdx2 fun k hk ↦
      absurd (eq_zero_of_fin_gamma2_one k) hk]
  simp [coe_evenOfScalar, ← map_mul]

private lemma rect_one_hMul {K : ℕ} {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype n₁] [DecidableEq n₁] (M : RectSupermatrix (grassmannGrading K) m₁ n₁ m₂ n₂) :
    (1 : RectSupermatrix (grassmannGrading K) m₁ n₁ m₁ n₁).hMul M = M :=
  RectSupermatrix.toMatrix_injective <| by
    rw [RectSupermatrix.toMatrix_hMul, RectSupermatrix.toMatrix_one, Matrix.one_mul]

private lemma rect_hMul_one {K : ℕ} {m₁ n₁ m₂ n₂ : Type*} [Fintype m₂] [DecidableEq m₂]
    [Fintype n₂] [DecidableEq n₂] (M : RectSupermatrix (grassmannGrading K) m₁ n₁ m₂ n₂) :
    M.hMul (1 : RectSupermatrix (grassmannGrading K) m₂ n₂ m₂ n₂) = M :=
  RectSupermatrix.toMatrix_injective <| by
    rw [RectSupermatrix.toMatrix_hMul, RectSupermatrix.toMatrix_one, Matrix.mul_one]

/-- Unconditional non-degenerate witness of `littelmann_sommers_zirnbauer_wishart_invariant` at
$\beta = 2, a = b = c = 1, d = 0$ under standard Lean axioms, with both bosonic and fermionic
blocks active (`a + b = 2`) and genuine Grassmann odd contribution $\theta_0^* \theta_0$. -/
theorem wishart_invariant_unitary_nondegenerate (ψ : ℝ) :
    ∃ (f : HolomorphicSuperfunction
        (rectPairEvenDim DysonIndex.unitary 1 1 1 0)
        (rectPairOddDim DysonIndex.unitary 1 1 1 0))
      (F : HolomorphicSuperfunction
        (sqEvenDim DysonIndex.unitary 1 0)
        (sqOddDim DysonIndex.unitary 1 0)),
      (∀ (K : ℕ)
        (V₁ : RectSupermatrix (grassmannGrading K)
          (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))
          (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 1)))
        (V₂ : RectSupermatrix (grassmannGrading K)
          (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 1))
          (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0)))
        (U : OrthosymplecticSupergroup DysonIndex.unitary 1 1 K),
        evalHolomorphicRectPair f K (V₁.hMul U.1.superAdjoint) (U.1.hMul V₂) =
          evalHolomorphicRectPair f K V₁ V₂) ∧
      (∀ (K : ℕ) (xy : DysonRectBosonCoord DysonIndex.unitary 1 1 1 0)
        (ζ ζ_star : Fin 1 → Fin 1 → ↥(grassmannGrading K 1))
        (χ χ_star : Fin 1 → Fin 0 → ↥(grassmannGrading K 1)),
        (∀ m n, (ζ_star m n : ComplexGrassmannAlgebra K) =
          superStar (ζ m n : ComplexGrassmannAlgebra K)) →
        (∀ m n, (χ_star m n : ComplexGrassmannAlgebra K) =
          superStar (χ m n : ComplexGrassmannAlgebra K)) →
        let V := dysonRectSupermatrix DysonIndex.unitary 1 1 1 0 K xy ζ ζ_star χ χ_star
        evalHolomorphicRect F K (dysonWickWishartSupermatrix DysonIndex.unitary V ψ) =
          evalHolomorphicRectPair f K
            ((dysonWickCol DysonIndex.unitary 1 0 K ψ).hMul V)
            (V.superAdjoint.hMul (dysonWickCol DysonIndex.unitary 1 0 K ψ))) ∧
      (let xy₁ : DysonRectBosonCoord DysonIndex.unitary 1 1 1 0 :=
        (fun _ _ l ↦ if l.1 = 0 then 1 else 0, fun _ i ↦ Fin.elim0 i)
       let xy₀ : DysonRectBosonCoord DysonIndex.unitary 1 1 1 0 := (0, 0)
       let ζ₁ : Fin 1 → Fin 1 → ↥(grassmannGrading 1 1) :=
         fun _ _ ↦ ⟨grassmannGen 1 0, grassmannGen_mem_one 1 0⟩
       let ζ₁_star : Fin 1 → Fin 1 → ↥(grassmannGrading 1 1) :=
         fun _ _ ↦ ⟨grassmannConjGen 1 0, grassmannConjGen_mem_one 1 0⟩
       let V₁ := dysonRectSupermatrix DysonIndex.unitary 1 1 1 0 1 xy₁ ζ₁ ζ₁_star
         (fun _ i ↦ Fin.elim0 i) (fun _ i ↦ Fin.elim0 i)
       let V₀ := dysonRectSupermatrix DysonIndex.unitary 1 1 1 0 1 xy₀
         0 0 (fun _ i ↦ Fin.elim0 i) (fun _ i ↦ Fin.elim0 i)
       let val₁ := evalHolomorphicRect F 1 (dysonWickWishartSupermatrix DysonIndex.unitary V₁ ψ)
       let val₀ := evalHolomorphicRect F 1 (dysonWickWishartSupermatrix DysonIndex.unitary V₀ ψ)
       val₁ ≠ val₀ ∧ grassmannBody 1 val₁ = 1 ∧ val₁ ≠ 1) := by
  let e₀ : Fin (rectPairEvenDim DysonIndex.unitary 1 1 1 0) := ⟨0, by decide⟩
  let e₁ : Fin (rectPairEvenDim DysonIndex.unitary 1 1 1 0) := ⟨1, by decide⟩
  let n₀ : Fin (rectPairOddDim DysonIndex.unitary 1 1 1 0) := ⟨0, by decide⟩
  let n₁ : Fin (rectPairOddDim DysonIndex.unitary 1 1 1 0) := ⟨1, by decide⟩
  let S₂ : Finset (Fin (rectPairOddDim DysonIndex.unitary 1 1 1 0)) := {n₀, n₁}
  let pE (k) := ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin (rectPairEvenDim DysonIndex.unitary 1 1 1 0) ↦ ℂ) k
  let f : HolomorphicSuperfunction (rectPairEvenDim DysonIndex.unitary 1 1 1 0)
      (rectPairOddDim DysonIndex.unitary 1 1 1 0) :=
    { coeff := fun S ↦ if S = ∅ then fun z ↦ z e₀ * z e₁ else if S = S₂ then fun _ ↦ 1 else 0
      contDiff_coeff := fun S ↦ by
        split_ifs; exacts [(pE e₀).contDiff.mul (pE e₁).contDiff, contDiff_const, contDiff_const] }
  let pSq := ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin (sqEvenDim DysonIndex.unitary 1 0) ↦ ℂ) ⟨0, by decide⟩
  let F : HolomorphicSuperfunction (sqEvenDim DysonIndex.unitary 1 0)
      (sqOddDim DysonIndex.unitary 1 0) := HolomorphicSuperfunction.ofHolomorphic pSq pSq.contDiff
  have hmulP : ∀ (K : ℕ) (A : RectSupermatrix (grassmannGrading K)
        (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))
        (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 1)))
      (B : RectSupermatrix (grassmannGrading K) _ _
        (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))),
      ((A.hMul B).P uIdx2 uIdx2 : ComplexGrassmannAlgebra K) =
        (A.P uIdx2 uIdx2 : _) * (B.P uIdx2 uIdx2 : _) +
        (A.Q uIdx2 uIdx1 : _) * (B.R uIdx1 uIdx2 : _) := fun K A B ↦ by
    rw [RectSupermatrix.hMul_P, Matrix.add_apply, Submodule.coe_add, Matrix.mul_apply,
      coe_oddMulOdd_apply, Submodule.coe_sum,
      Fintype.sum_eq_single uIdx2 (fun k hk ↦ absurd (eq_zero_of_fin_gamma2_one k) hk),
      Fintype.sum_eq_single uIdx1 (fun k hk ↦ absurd (eq_zero_of_fin_gamma1_one k) hk)]; simp
  have heval : ∀ (K : ℕ) (V₁ V₂ : _), evalHolomorphicRectPair f K V₁ V₂ =
      ((V₁.hMul V₂).P uIdx2 uIdx2 : ComplexGrassmannAlgebra K) := fun K V₁ V₂ ↦ by
    have hS₂_ne : S₂ ≠ ∅ := Finset.insert_ne_empty n₀ {n₁}
    have hf_e0 : flattenPairEvenCoords V₁ V₂ e₀ = V₁.P uIdx2 uIdx2 := by
      rw [show e₀ = finSumFinEquiv (Sum.inl (⟨0, by decide⟩ : Fin (rectEvenDim _ 1 1 1 0)))
        from Fin.ext rfl]; dsimp only [flattenPairEvenCoords]; rw [Equiv.symm_apply_apply]
      dsimp only; rw [show (⟨0, by decide⟩ : Fin (rectEvenDim _ 1 1 1 0)) =
        finSumFinEquiv (Sum.inl (finProdFinEquiv (uIdx2, uIdx2))) from Fin.ext rfl,
        flattenEvenCoords_inl]
    have hf_e1 : flattenPairEvenCoords V₁ V₂ e₁ = V₂.P uIdx2 uIdx2 := by
      rw [show e₁ = finSumFinEquiv (Sum.inr (⟨0, by decide⟩ : Fin (rectEvenDim _ 1 0 1 1)))
        from Fin.ext rfl]; dsimp only [flattenPairEvenCoords]; rw [Equiv.symm_apply_apply]
      dsimp only; rw [show (⟨0, by decide⟩ : Fin (rectEvenDim _ 1 0 1 1)) =
        finSumFinEquiv (Sum.inl (finProdFinEquiv (uIdx2, uIdx2))) from Fin.ext rfl,
        flattenEvenCoords_inl]
    have hf_o0 : flattenPairOddCoords V₁ V₂ n₀ = V₁.Q uIdx2 uIdx1 := by
      rw [show n₀ = finSumFinEquiv (Sum.inl (⟨0, by decide⟩ : Fin (rectOddDim _ 1 1 1 0)))
        from Fin.ext rfl]; dsimp only [flattenPairOddCoords, flattenOddCoords]
      rw [Equiv.symm_apply_apply]; dsimp only
      rw [show (⟨0, by decide⟩ : Fin (rectOddDim _ 1 1 1 0)) = finSumFinEquiv (Sum.inl
        (finProdFinEquiv (uIdx2, uIdx1))) from Fin.ext rfl, Equiv.symm_apply_apply]
      dsimp only; rw [Equiv.symm_apply_apply]
    have hf_o1 : flattenPairOddCoords V₁ V₂ n₁ = V₂.R uIdx1 uIdx2 := by
      rw [show n₁ = finSumFinEquiv (Sum.inr (⟨0, by decide⟩ : Fin (rectOddDim _ 1 0 1 1)))
        from Fin.ext rfl]; dsimp only [flattenPairOddCoords, flattenOddCoords]
      rw [Equiv.symm_apply_apply]; dsimp only
      rw [show (⟨0, by decide⟩ : Fin (rectOddDim _ 1 0 1 1)) = finSumFinEquiv (Sum.inr
        (finProdFinEquiv (uIdx1, uIdx2))) from Fin.ext rfl, Equiv.symm_apply_apply]
      dsimp only; rw [Equiv.symm_apply_apply]
    rw [evalHolomorphicRectPair_def, HolomorphicSuperfunction.eval_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset _)), Finset.sum_eq_single S₂]
    · rw [oddMonomial_empty, mul_one, show f.coeff ∅ = fun z ↦ z e₀ * z e₁ from by simp [f],
        holomorphicEvenEval_mul_two, hf_e0, hf_e1,
        show f.coeff S₂ = fun _ ↦ 1 from by simp only [f, hS₂_ne, ↓reduceIte],
        holomorphicEvenEval_const, map_one, one_mul, oddMonomial_def,
        show S₂.sort (· ≤ ·) = [n₀, n₁] from by
          rw [show S₂ = insert n₀ {n₁} from rfl, Finset.sort_insert (r := (· ≤ ·))
            (fun b hb ↦ by simp_all [n₀, n₁]) (by decide), Finset.sort_singleton]]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hf_o0,
        hf_o1]
      rw [hmulP]
    · intro S hm hne; simp only [f, Finset.ne_of_mem_erase hm, hne, ↓reduceIte]
      rw [holomorphicEvenEval_zero_fn, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_erase.mpr ⟨hS₂_ne, Finset.mem_univ _⟩) h
  have hF_eval : ∀ (K : ℕ) (B : _), evalHolomorphicRect F K B =
      (B.P uIdx2 uIdx2 : ComplexGrassmannAlgebra K) := fun K B ↦ by
    dsimp only [F]; rw [evalHolomorphicRect_def, HolomorphicSuperfunction.eval_ofHolomorphic]
    refine (holomorphicEvenEval_proj K ⟨0, by decide⟩ (flattenEvenCoords B)).trans ?_
    rw [show (⟨0, by decide⟩ : Fin (sqEvenDim DysonIndex.unitary 1 0)) =
      finSumFinEquiv (Sum.inl (finProdFinEquiv (uIdx2, uIdx2))) from Fin.ext rfl]
    exact congrArg Subtype.val (flattenEvenCoords_inl B uIdx2 uIdx2)
  have hwish_eq : ∀ (K : ℕ) (V : RectSupermatrix (grassmannGrading K)
        (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))
        (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 1))),
      dysonWickWishartSupermatrix DysonIndex.unitary V ψ =
        ((dysonWickCol DysonIndex.unitary 1 0 K ψ).hMul V).hMul
          (V.superAdjoint.hMul (dysonWickCol DysonIndex.unitary 1 0 K ψ)) := fun K V ↦ by
    rw [dysonWickWishartSupermatrix_def, dysonWishartSupermatrix_def,
      DysonIndex.gammaTilde_unitary, Nat.cast_one, inv_one, one_smul,
      RectSupermatrix.hMul_assoc V V.superAdjoint _, ← RectSupermatrix.hMul_assoc]
  refine ⟨f, F, fun K V₁ V₂ U ↦ ?_, fun K xy ζ ζ_star χ χ_star _ _ ↦ ?_, ?_⟩
  · rw [heval, heval, RectSupermatrix.hMul_assoc, ← RectSupermatrix.hMul_assoc U.1.superAdjoint
      U.1 V₂, ((isOrthosymplecticSupermatrix_def DysonIndex.unitary 1 1 K U.1).mp U.2).2.1,
      rect_one_hMul]
  · dsimp only; rw [hwish_eq, hF_eval, heval]
  intro xy₁ xy₀ ζ₁ ζ₁_star V₁ V₀ val₁ val₀
  have hwick1 : dysonWickCol DysonIndex.unitary 1 0 1 ψ = 1 :=
    unitary_1010_ext (by rw [dysonWickCol_def, dysonWickDiag_def]; rfl)
  have hval1 : val₁ = 1 + sharpnessEta0 := by
    dsimp only [val₁]; rw [hwish_eq 1 V₁, hwick1, rect_one_hMul, rect_hMul_one, hF_eval, hmulP,
      RectSupermatrix.superAdjoint_P_apply, RectSupermatrix.superAdjoint_R_apply,
      show (V₁.P uIdx2 uIdx2 : ComplexGrassmannAlgebra 1) = 1 by
        simp [V₁, xy₁, dysonRectSupermatrix_def, dysonBosonicRectBlock_def],
      show (V₁.Q uIdx2 uIdx1 : ComplexGrassmannAlgebra 1) = grassmannConjGen 1 0 by
        simp [V₁, ζ₁_star, dysonRectSupermatrix_def, dysonOddRightBlock_def],
      superStar_one_elem, mul_one, superStar_grassmannConjGen, neg_neg]
  have hval0 : val₀ = 0 := by
    have hV₀ : V₀ = 0 := by
      ext r s : 3
      · simp [V₀, xy₀, dysonRectSupermatrix_def, dysonBosonicRectBlock_def]
      · simp [V₀, dysonRectSupermatrix_def, dysonOddRightBlock_def]
      all_goals exact Fin.elim0 (finCongr (Nat.mul_zero _) r)
    dsimp only [val₀]; rw [hV₀, dysonWickWishartSupermatrix_def, dysonWishartSupermatrix_def,
      RectSupermatrix.zero_hMul, smul_zero, RectSupermatrix.zero_hMul, RectSupermatrix.hMul_zero,
      hF_eval]; simp
  have hbody1 : grassmannBody 1 val₁ = 1 := by
    rw [hval1]; simp [grassmannBody_conjGen, grassmannBody_gen]
  refine ⟨fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by
    have hb := congrArg (grassmannBody 1) h; rwa [hbody1, hval0, map_zero] at hb), hbody1,
    fun h ↦ ?_⟩
  have hint := congrArg (berezinIntegral 1) h
  rw [hval1, map_add, berezinIntegral_one_one, zero_add, berezinIntegral_sharpnessEta0] at hint
  exact one_ne_zero hint

/-- **Sharpness witness without orthosymplectic invariance** (standard Lean axioms): at
$\beta = 2, a = c = 1, b = d = 0$, the holomorphic linear coordinate $f(V_1, V_2) = (V_1)_{00}$
violates simultaneous $U^{(2)}(1/0)$-invariance and cannot factor through any holomorphic function
$F(\widehat{B}_\psi)$ of the Wishart supermatrix. -/
theorem wishart_invariant_sharpness_no_hinv :
    ∃ f : HolomorphicSuperfunction
        (rectPairEvenDim DysonIndex.unitary 1 0 1 0)
        (rectPairOddDim DysonIndex.unitary 1 0 1 0),
      (¬ ∀ (K : ℕ)
        (V₁ : RectSupermatrix (grassmannGrading K)
          (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))
          (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0)))
        (V₂ : RectSupermatrix (grassmannGrading K)
          (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))
          (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0)))
        (U : OrthosymplecticSupergroup DysonIndex.unitary 1 0 K),
        evalHolomorphicRectPair f K (V₁.hMul U.1.superAdjoint) (U.1.hMul V₂) =
          evalHolomorphicRectPair f K V₁ V₂) ∧
      (∀ (ψ : ℝ), ¬ ∃ F : HolomorphicSuperfunction
          (sqEvenDim DysonIndex.unitary 1 0) (sqOddDim DysonIndex.unitary 1 0),
        ∀ (K : ℕ) (xy : DysonRectBosonCoord DysonIndex.unitary 1 0 1 0)
          (ζ ζ_star : Fin 0 → Fin 1 → ↥(grassmannGrading K 1))
          (χ χ_star : Fin 1 → Fin 0 → ↥(grassmannGrading K 1)),
          (∀ m n, (ζ_star m n : ComplexGrassmannAlgebra K) =
            superStar (ζ m n : ComplexGrassmannAlgebra K)) →
          (∀ m n, (χ_star m n : ComplexGrassmannAlgebra K) =
            superStar (χ m n : ComplexGrassmannAlgebra K)) →
          let V := dysonRectSupermatrix DysonIndex.unitary 1 0 1 0 K xy ζ ζ_star χ χ_star
          evalHolomorphicRect F K (dysonWickWishartSupermatrix DysonIndex.unitary V ψ) =
            evalHolomorphicRectPair f K
              ((dysonWickCol DysonIndex.unitary 1 0 K ψ).hMul V)
              (V.superAdjoint.hMul (dysonWickCol DysonIndex.unitary 1 0 K ψ))) := by
  let e₀ : Fin (rectPairEvenDim DysonIndex.unitary 1 0 1 0) := ⟨0, by decide⟩
  let pP := ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin (rectPairEvenDim DysonIndex.unitary 1 0 1 0) ↦ ℂ) e₀
  let f : HolomorphicSuperfunction (rectPairEvenDim DysonIndex.unitary 1 0 1 0)
      (rectPairOddDim DysonIndex.unitary 1 0 1 0) :=
    HolomorphicSuperfunction.ofHolomorphic pP pP.contDiff
  have heval : ∀ (K : ℕ) (V₁ V₂ : _), evalHolomorphicRectPair f K V₁ V₂ =
      (V₁.P uIdx2 uIdx2 : ComplexGrassmannAlgebra K) := fun K V₁ V₂ ↦ by
    dsimp only [f]; rw [evalHolomorphicRectPair_def, HolomorphicSuperfunction.eval_ofHolomorphic]
    refine (holomorphicEvenEval_proj K e₀ (flattenPairEvenCoords V₁ V₂)).trans ?_
    rw [show e₀ = finSumFinEquiv (Sum.inl ⟨0, by decide⟩) from Fin.ext rfl]
    dsimp only [flattenPairEvenCoords]; erw [Equiv.symm_apply_apply]; dsimp only
    rw [show (⟨0, by decide⟩ : Fin (rectEvenDim _ 1 0 1 0)) =
      finSumFinEquiv (Sum.inl (finProdFinEquiv (uIdx2, uIdx2))) from Fin.ext rfl]
    exact congrArg Subtype.val (flattenEvenCoords_inl V₁ uIdx2 uIdx2)
  refine ⟨f, fun hinv ↦ ?_, fun ψ ⟨F, hF⟩ ↦ ?_⟩
  · have hU : IsOrthosymplecticSupermatrix DysonIndex.unitary 1 0 0 (-1) :=
      (isOrthosymplecticSupermatrix_def DysonIndex.unitary 1 0 0 (-1)).mpr
        ⟨by simp [← RectSupermatrix.mul_eq_hMul], by simp [← RectSupermatrix.mul_eq_hMul],
          fun h2 ↦ absurd rfl h2⟩
    have h := hinv 0 (1 : UnitaryM10) (1 : UnitaryM10) ⟨-1, hU⟩
    rw [heval, heval, RectSupermatrix.superAdjoint_neg, RectSupermatrix.superAdjoint_one,
      ← RectSupermatrix.mul_eq_hMul, one_mul] at h
    have hb := congrArg (grassmannBody 0) h; simp at hb; norm_num at hb
  · let z₀ : Fin 0 → Fin 1 → ↥(grassmannGrading 0 1) := fun i ↦ Fin.elim0 i
    let x₀ : Fin 1 → Fin 0 → ↥(grassmannGrading 0 1) := fun _ i ↦ Fin.elim0 i
    let V_pos := dysonRectSupermatrix DysonIndex.unitary 1 0 1 0 0
      (fun _ _ l ↦ if l.1 = 0 then 1 else 0, fun i ↦ Fin.elim0 i) z₀ z₀ x₀ x₀
    let V_neg := dysonRectSupermatrix DysonIndex.unitary 1 0 1 0 0
      (fun _ _ l ↦ if l.1 = 0 then -1 else 0, fun i ↦ Fin.elim0 i) z₀ z₀ x₀ x₀
    have hV_pos : V_pos = 1 := unitary_1010_ext <| by
      simp [V_pos, dysonRectSupermatrix_def, dysonBosonicRectBlock_def]
    have hV_neg : V_neg = -1 := unitary_1010_ext <| by
      simp [V_neg, dysonRectSupermatrix_def, dysonBosonicRectBlock_def]
    have hB_eq : dysonWickWishartSupermatrix DysonIndex.unitary V_pos ψ =
        dysonWickWishartSupermatrix DysonIndex.unitary V_neg ψ := by
      rw [hV_pos, hV_neg, dysonWickWishartSupermatrix_def, dysonWickWishartSupermatrix_def,
        dysonWishartSupermatrix_def, dysonWishartSupermatrix_def, RectSupermatrix.superAdjoint_one,
        RectSupermatrix.superAdjoint_neg, RectSupermatrix.superAdjoint_one]
      simp only [← RectSupermatrix.mul_eq_hMul, one_mul, neg_mul_neg]
    have hpair_eq := ((hF 0 _ z₀ z₀ x₀ x₀ (fun m ↦ Fin.elim0 m)
      (fun _ n ↦ Fin.elim0 n)).symm.trans (congrArg (evalHolomorphicRect F 0) hB_eq)).trans
      (hF 0 _ z₀ z₀ x₀ x₀ (fun m ↦ Fin.elim0 m) (fun _ n ↦ Fin.elim0 n))
    change evalHolomorphicRectPair f 0 ((dysonWickCol _ 1 0 0 ψ).hMul V_pos) _ =
      evalHolomorphicRectPair f 0 ((dysonWickCol _ 1 0 0 ψ).hMul V_neg) _ at hpair_eq
    have hwick0 : dysonWickCol DysonIndex.unitary 1 0 0 ψ = 1 :=
      unitary_1010_ext (by rw [dysonWickCol_def, dysonWickDiag_def]; rfl)
    rw [heval, heval, hwick0, hV_pos, hV_neg, rect_one_hMul, rect_one_hMul] at hpair_eq
    have hb := congrArg (grassmannBody 0) hpair_eq; simp at hb; norm_num at hb

/-- **Single-variable collapse at $\beta = 2$** (standard Lean axioms): any holomorphic
superfunction $g(V)$ of a single $1 \times 1$ bosonic matrix $V$ that is invariant under the right
action $V \mapsto V U^\dagger$ for all $U \in U^{(2)}(1/0)$ must be constant. -/
theorem wishart_invariant_beta2_single_var_collapse
    (g : HolomorphicSuperfunction
      (rectEvenDim DysonIndex.unitary 1 0 1 0) (rectOddDim DysonIndex.unitary 1 0 1 0))
    (hg : ∀
      (V : RectSupermatrix (grassmannGrading 0)
        (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0))
        (Fin (DysonIndex.unitary.gamma2 * 1)) (Fin (DysonIndex.unitary.gamma1 * 0)))
      (U : OrthosymplecticSupergroup DysonIndex.unitary 1 0 0),
      evalHolomorphicRect g 0 (V.hMul U.1.superAdjoint) = evalHolomorphicRect g 0 V) :
    ∀ z, g.coeff ∅ z = g.coeff ∅ 0 := by
  let h : ℂ → ℂ := fun w ↦ g.coeff ∅ (fun _ ↦ w)
  have hh_smooth : ContDiff ℂ ∞ h := (g.contDiff_coeff ∅).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  have hh_diff : Differentiable ℂ h := (contDiff_infty_iff_deriv.mp hh_smooth).1
  have hrot : ∀ (w : ℂ) (θ : ℝ), h (w * Complex.exp (-Complex.I * (θ : ℂ))) = h w := fun w θ ↦ by
    let V : UnitaryM10 := ⟨Matrix.of (fun _ _ ↦ evenOfScalar 0 w), 0, 0, 0⟩
    let Umat : UnitaryM10 :=
      ⟨Matrix.of (fun _ _ ↦ evenOfScalar 0 (Complex.exp (Complex.I * (θ : ℂ)))), 0, 0, 0⟩
    have hUmat_adj : Umat.superAdjoint =
        ⟨Matrix.of (fun _ _ ↦ evenOfScalar 0 (Complex.exp (-Complex.I * (θ : ℂ)))), 0, 0, 0⟩ := by
      ext r s : 3; · simp [Umat, ← Complex.exp_conj]
      all_goals first | exact Fin.elim0 (finCongr (Nat.mul_zero _) s) |
        exact Fin.elim0 (finCongr (Nat.mul_zero _) r)
    have hUmat_orth : IsOrthosymplecticSupermatrix DysonIndex.unitary 1 0 0 Umat := by
      rw [isOrthosymplecticSupermatrix_def]; refine ⟨?_, ?_, fun h2 ↦ absurd rfl h2⟩ <;>
        (rw [hUmat_adj, rect_unitary_1010_hMul, ← Complex.exp_add, neg_mul]
         first | rw [add_neg_cancel] | rw [neg_add_cancel]
         rw [Complex.exp_zero]; exact unitary_1010_ext (by simp))
    have hV_eval : ∀ (c : ℂ) (M : UnitaryM10),
        (M.P uIdx2 uIdx2 : ComplexGrassmannAlgebra 0) = (evenOfScalar 0 c : _) →
        evalHolomorphicRect g 0 M = algebraMap ℂ _ (h c) := fun c M hMc ↦ by
      have hev : flattenEvenCoords M = fun _ ↦ evenOfScalar 0 c := by
        ext idx : 2; dsimp only [flattenEvenCoords]
        cases hidx : finSumFinEquiv.symm idx with
        | inl k => dsimp only; rw [eq_zero_of_fin_gamma2_one (finProdFinEquiv.symm k).1,
            eq_zero_of_fin_gamma2_one (finProdFinEquiv.symm k).2, hMc, coe_evenOfScalar]
        | inr k => exact Fin.elim0 (finCongr (by simp [DysonIndex.gamma1_unitary]) k)
      rw [evalHolomorphicRect_def, hev, HolomorphicSuperfunction.eval_evenOfScalar,
        Finset.sum_eq_single ∅]
      · rw [oddMonomial_empty, Algebra.algebraMap_eq_smul_one]
      · intro S _ hS; obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact False.elim (Fin.elim0 (finCongr (by simp [rectOddDim]) x))
      · exact fun hk ↦ absurd (Finset.mem_univ ∅) hk
    have hb := congrArg (grassmannBody 0) (hg V ⟨Umat, hUmat_orth⟩)
    rw [hV_eval (w * Complex.exp (-Complex.I * (θ : ℂ))) _
        (by rw [hUmat_adj, rect_unitary_1010_hMul]; simp), hV_eval w V (by simp [V]),
      AlgHom.commutes, AlgHom.commutes] at hb; exact hb
  have hderiv_ne : ∀ w : ℂ, w ≠ 0 → deriv h w = 0 := fun w hw ↦ by
    have hφ : HasDerivAt (fun θ : ℝ ↦ w * Complex.exp (-Complex.I * (θ : ℂ)))
        (-Complex.I * w) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-Complex.I)).cexp.const_mul w using 1
      · rfl
      · simp; ring
    have hd := ((hh_diff w).hasDerivAt.scomp_of_eq 0 hφ (by simp)).deriv
    rw [show (h ∘ fun θ : ℝ ↦ w * Complex.exp (-Complex.I * (θ : ℂ))) = fun _ ↦ h w from
        funext (hrot w), deriv_const, smul_eq_mul] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw)
  intro z; let e₀ : Fin (rectEvenDim DysonIndex.unitary 1 0 1 0) := ⟨0, by decide⟩
  rw [show z = fun _ ↦ z e₀ from funext fun i ↦ congrArg z (Fin.ext (by
    have hi := i.isLt; simp [rectEvenDim, DysonIndex.gamma2_unitary] at hi; omega))]
  exact is_const_of_deriv_eq_zero hh_diff (fun w ↦ congrFun (Continuous.ext_on
    (dense_compl_singleton (0 : ℂ)) (contDiff_infty_iff_deriv.mp hh_smooth).2.continuous
    continuous_const fun u hu ↦ hderiv_ne u (Set.mem_compl_singleton_iff.mp hu)) w) (z e₀) 0

/-- Unconditional Gaussian Parisi--Sourlas--Constantinescu localization at
$\beta = 2, a = b = c = 1, d = 0$ under standard Lean axioms: for every $\alpha > 0$,
$\int_{\mathbb{R}^2 \times \Lambda_2} \exp(-\alpha (x_1^2 + x_2^2 + \zeta^* \zeta))
\, dx_1 dx_2 \, d\zeta d\zeta^* = -\pi$, independent of the scale $\alpha > 0$. -/
theorem parisi_sourlas_unitary_gaussian {α : ℝ} (hα : 0 < α) :
    ∫ x : ℝ × ℝ,
      berezinIntegral 1
        (grassmannEvenExp 1
          (algebraMap ℂ (ComplexGrassmannAlgebra 1)
            (-((α : ℂ) * ((x.1 : ℂ) ^ 2 + (x.2 : ℂ) ^ 2))) -
            (α : ℂ) • (grassmannConjGen 1 0 * grassmannGen 1 0))) =
      -(Real.pi : ℂ) := by
  have hint_pt : ∀ x : ℝ × ℝ,
      berezinIntegral 1
        (grassmannEvenExp 1
          (algebraMap ℂ (ComplexGrassmannAlgebra 1)
            (-((α : ℂ) * ((x.1 : ℂ) ^ 2 + (x.2 : ℂ) ^ 2))) -
            (α : ℂ) • (grassmannConjGen 1 0 * grassmannGen 1 0))) =
      -(α : ℂ) *
        (Complex.exp (-(α : ℂ) * (x.1 : ℂ) ^ 2) *
          Complex.exp (-(α : ℂ) * (x.2 : ℂ) ^ 2)) := fun x ↦ by
    let z : ℂ := -((α : ℂ) * ((x.1 : ℂ) ^ 2 + (x.2 : ℂ) ^ 2))
    let u : ComplexGrassmannAlgebra 1 := -((α : ℂ) • sharpnessEta0)
    have hb : grassmannBody 1 u = 0 := by
      dsimp only [u]; rw [map_neg, AlgHom.map_smul_of_tower]; simp [grassmannBody_conjGen,
        grassmannBody_gen]
    have hexp_u : grassmannEvenExp 1 u = 1 + u := by
      rw [grassmannEvenExp_def, grassmannExp_def, hb, Complex.exp_zero, one_smul,
        Finset.sum_range_succ, Finset.sum_range_one]; simp [grassmannSoul_def, hb]
    have hber_u : berezinIntegral 1 (1 + u) = -(α : ℂ) := by
      rw [map_add, berezinIntegral_one_one, zero_add]
      simp only [u, map_neg, map_smul, smul_eq_mul, berezinIntegral_sharpnessEta0]; ring
    rw [sub_eq_add_neg]; change berezinIntegral 1 (grassmannEvenExp 1 (algebraMap ℂ _ z + u)) = _
    rw [grassmannEvenExp_add (SetLike.algebraMap_mem_graded _ z) (Submodule.neg_mem _
        (Submodule.smul_mem _ _ sharpnessEta.2)), grassmannEvenExp_algebraMap 1 z, hexp_u,
      ← Algebra.smul_def, map_smul, hber_u, smul_eq_mul, mul_comm, ← Complex.exp_add]
    congr 2; dsimp only [z]; ring
  simp_rw [hint_pt, integral_const_mul]
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun t : ℝ ↦ Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2))
    (fun t : ℝ ↦ Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)),
    integral_gaussian_complex (by simp [hα]), ← Complex.cpow_add _ _ (div_ne_zero hpic hαc)]
  norm_num; field_simp [hαc]

/-- **Efetov--Wegner sharpness witness** (standard Lean axioms): the Schwartz decay hypothesis in
`kieburg_kohler_guhr_elementary_step_reduction` cannot be omitted. For the constant non-Schwartz
superfunction $F(\widehat{B}) = 1$ at $\beta = 2, a = b = c = 1, d = 0$, the Berezin integral
over $\Lambda_2$ vanishes identically (so the left-hand integral over $\mathbb{R}^2 \times
\Lambda_2$ is $0$), whereas the formal right-hand side $(-\gamma_1 \pi) F(0) = -\pi$ is nonzero. -/
theorem efetov_wegner_constant_anomaly :
    (∫ x : ℝ × ℝ, (fun _ : ℝ × ℝ ↦ berezinIntegral 1 (1 : ComplexGrassmannAlgebra 1)) x) ≠
      (-(DysonIndex.unitary.gamma1 : ℂ) * Real.pi) * (1 : ℂ) := by
  simp [berezinIntegral_one_one, DysonIndex.gamma1_unitary, Real.pi_ne_zero]

/-- Every superbosonization exponent $\kappa = \kappa_{\mathrm{SB}}(\beta, a, c, d)$ satisfies the
circular quantization condition $\gamma_1(\beta)\kappa - 2(d - 1)/\beta = a - c + 1 \in \mathbb{Z}$.
-/
theorem superbosonizationKappa_circular_quantized (β : DysonIndex) (a c d : ℕ) :
    d = 0 ∨ ∃ m : ℤ,
      (β.gamma1 : ℝ) * superbosonizationKappa β a c d - 2 * ((d : ℝ) - 1) / (β : ℝ) = m :=
  Or.inr ⟨(a : ℤ) - (c : ℤ) + 1, by rw [gamma1_mul_superbosonizationKappa]; push_cast; ring⟩

private lemma grassmannDetCpow_isEmpty {K : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    [IsEmpty m] (M : Matrix m m ↥(grassmannGrading K 0)) (c : ℂ) :
    grassmannDetCpow M c = 1 := by
  have hdet : (M.det : ComplexGrassmannAlgebra K) = 1 := by rw [Matrix.det_isEmpty]; rfl
  rw [grassmannDetCpow_def, hdet, grassmannTaylorEval_def, map_one, grassmannSoul_def, map_one,
    map_one, sub_self, Finset.sum_eq_single 0]
  · simp [Complex.one_cpow]
  · intro n _ hn; rw [zero_pow hn, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h

/-- Unconditional zero-dimension ($d = 0$) base case of
`littelmann_sommers_zirnbauer_circular_nilpotent_shift`, proved under standard Lean axioms. -/
theorem circular_nilpotent_shift_zero_dim
    (β : DysonIndex) (K : ℕ) (κ : ℝ)
    (g : (Fin ((β.gamma1 * 0) * (β.gamma1 * 0)) → ℂ) → ℂ)
    (N : Matrix (Fin (β.gamma1 * 0)) (Fin (β.gamma1 * 0)) ↥(grassmannGrading K 0))
    (ℓ : ComplexGrassmannAlgebra K →ₗ[ℂ] ℂ) :
    ∫ U : DysonUnitaryGroup β.dual 0,
      (∫ φ in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        ℓ (holomorphicEvenEval K g
          (fun idx ↦ ((circularMatrixEval β 0 U φ).map (evenOfScalar K) - N)
            (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) *
          signedUnitCircleVandermonde β 0 φ *
          (∏ j : Fin 0, Complex.exp
            (Complex.I * ((1 - (β.gamma1 : ℝ) * κ : ℝ) : ℂ) * (φ j : ℂ))) /
          ((2 * Real.pi : ℂ) ^ 0)) ∂(dysonUnitaryHaarMeasure β.dual 0) =
    ∫ U : DysonUnitaryGroup β.dual 0,
      (∫ φ in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        ℓ (holomorphicEvenEval K g
            (fun idx ↦ ((circularMatrixEval β 0 U φ).map (evenOfScalar K))
              (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) *
          grassmannDetCpow
            (1 + ((circularMatrixEval β 0 U φ)ᴴ).map (evenOfScalar K) * N) (-(κ : ℂ))) *
          signedUnitCircleVandermonde β 0 φ *
          (∏ j : Fin 0, Complex.exp
            (Complex.I * ((1 - (β.gamma1 : ℝ) * κ : ℝ) : ℂ) * (φ j : ℂ))) /
          ((2 * Real.pi : ℂ) ^ 0)) ∂(dysonUnitaryHaarMeasure β.dual 0) := by
  have : IsEmpty (Fin (β.gamma1 * 0)) := by rw [Nat.mul_zero]; infer_instance
  simp_rw [show ∀ (U : DysonUnitaryGroup β.dual 0) (φ : Fin 0 → ℝ),
      (fun idx : Fin ((β.gamma1 * 0) * (β.gamma1 * 0)) ↦ ((circularMatrixEval β 0 U φ).map
        (evenOfScalar K) - N) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) =
      fun idx ↦ ((circularMatrixEval β 0 U φ).map (evenOfScalar K))
        (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 from fun _ _ ↦
      funext fun idx ↦ Fin.elim0 (finCongr (by simp) idx), grassmannDetCpow_isEmpty, mul_one]

private example :
    (2 = 0 ∨ ∃ m : ℤ, (DysonIndex.unitary.gamma1 : ℝ) * superbosonizationKappa .unitary 2 1 2 -
        2 * ((2 : ℝ) - 1) / (DysonIndex.unitary : ℝ) = m) ∧
      ContDiff ℂ ∞ (fun z : Fin (DysonIndex.unitary.gamma1 * 2 *
        (DysonIndex.unitary.gamma1 * 2)) → ℂ ↦ z ⟨0, by decide⟩) ∧
      IsDysonCircularNilpotent .unitary 2 1 (Matrix.diagonal fun _ ↦ sharpnessEta) ∧
      (Matrix.diagonal (fun _ ↦ sharpnessEta) : Matrix (Fin (DysonIndex.unitary.gamma1 * 2))
        (Fin (DysonIndex.unitary.gamma1 * 2)) ↥(grassmannGrading 1 0)) ≠ 0 := by
  refine ⟨superbosonizationKappa_circular_quantized .unitary 2 1 2, by fun_prop,
    ⟨fun i j ↦ by by_cases hij : i = j <;> simp [hij, grassmannBody_conjGen, grassmannBody_gen],
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩, fun h0 ↦ ?_⟩
  have h00 := congrArg (fun M ↦
    berezinIntegral 1 (M ⟨0, by decide⟩ ⟨0, by decide⟩ : ComplexGrassmannAlgebra 1)) h0
  simp [berezinIntegral_sharpnessEta0] at h00

private lemma circularMatrixEval_unitary_one (U : DysonUnitaryGroup DysonIndex.unitary.dual 1)
    (φ : Fin 1 → ℝ) (i j : Fin (DysonIndex.unitary.gamma1 * 1)) :
    circularMatrixEval DysonIndex.unitary 1 U φ i j = Complex.exp (Complex.I * (φ 0 : ℂ)) := by
  have : Subsingleton (Fin (DysonIndex.unitary.dual.gamma2 * 1)) := by
    rw [DysonIndex.dual_unitary, DysonIndex.gamma2_unitary, one_mul]; infer_instance
  unfold circularMatrixEval; split_ifs with h4
  · simp [DysonIndex.dual_unitary, DysonIndex.unitary_val] at h4
  · rw [show ∀ es : Fin 1 ≃ Fin (DysonIndex.unitary.dual.gamma2 * 1),
        Matrix.reindex es es (Matrix.diagonal fun n : Fin 1 ↦ Complex.exp (Complex.I * (φ n : ℂ))) =
          Complex.exp (Complex.I * (φ 0 : ℂ)) • 1 from fun es ↦ by
      ext a b; rw [Subsingleton.elim a b]
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Fin.eq_zero (es.symm b)],
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, DysonUnitaryGroup.mul_star_self U]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, eq_zero_of_fin_gamma1_one]

private lemma sharpness_cpow_one (U : DysonUnitaryGroup DysonIndex.unitary.dual 1)
    (φ : Fin 1 → ℝ) :
    grassmannDetCpow
      (1 + ((circularMatrixEval DysonIndex.unitary 1 U φ)ᴴ).map (evenOfScalar 1) * sharpnessN1)
      (-((1 / 2 : ℝ) : ℂ)) =
      1 + (-(1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ 0 : ℂ))) • sharpnessEta0 := by
  have hdet : ((1 + ((circularMatrixEval DysonIndex.unitary 1 U φ)ᴴ).map (evenOfScalar 1) *
      sharpnessN1).det : ComplexGrassmannAlgebra 1) =
      1 + Complex.exp (-Complex.I * (φ 0 : ℂ)) • sharpnessEta0 := by
    let e1 : Fin (DysonIndex.unitary.gamma1 * 1) ≃ Fin 1 := finCongr (by decide)
    rw [← Matrix.det_reindex_self e1, Matrix.det_fin_one]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply, Submodule.coe_add,
      Fintype.sum_eq_single uIdx1 (fun k hk ↦ absurd (eq_zero_of_fin_gamma1_one k) hk)]
    change (1 : ComplexGrassmannAlgebra 1) +
      (evenOfScalar 1 (star (circularMatrixEval DysonIndex.unitary 1 U φ uIdx1 (e1.symm 0))) :
        ComplexGrassmannAlgebra 1) * (sharpnessEta : ComplexGrassmannAlgebra 1) = _
    rw [coe_evenOfScalar, circularMatrixEval_unitary_one, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Algebra.smul_def]
  have hbody1 : grassmannBody 1 (1 + Complex.exp (-Complex.I * (φ 0 : ℂ)) • sharpnessEta0) = 1 := by
    simp [grassmannBody_conjGen, grassmannBody_gen]
  have hderiv1 : iteratedDeriv 1 (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ))) 1 = -(1 / 2 : ℂ) := by
    rw [iteratedDeriv_one]; simpa [id] using (HasDerivAt.cpow_const (c := -(1 / 2 : ℂ))
      (hasDerivAt_id (1 : ℂ)) (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))).deriv
  rw [show -((1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) by norm_num, grassmannDetCpow_def, hdet,
    grassmannTaylorEval_def, Finset.sum_range_succ, Finset.sum_range_one, hbody1,
    grassmannSoul_def, hbody1, map_one, add_sub_cancel_left, iteratedDeriv_zero, hderiv1]
  simp [Complex.one_cpow, smul_smul]

private lemma sharpness_lhs_berezin (U : DysonUnitaryGroup DysonIndex.unitary.dual 1)
    (φ : Fin 1 → ℝ) :
    berezinIntegral 1 (holomorphicEvenEval 1 sharpnessG1
      (fun idx ↦ ((circularMatrixEval DysonIndex.unitary 1 U φ).map (evenOfScalar 1) -
          sharpnessN1) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) =
      -1 := by
  rw [holomorphicEvenEval_proj]; simp [circularMatrixEval_unitary_one,
    Algebra.algebraMap_eq_smul_one, berezinIntegral_one_one, berezinIntegral_sharpnessEta0]

private lemma sharpness_rhs_berezin (U : DysonUnitaryGroup DysonIndex.unitary.dual 1)
    (φ : Fin 1 → ℝ) :
    berezinIntegral 1 (holomorphicEvenEval 1 sharpnessG1
        (fun idx ↦ ((circularMatrixEval DysonIndex.unitary 1 U φ).map (evenOfScalar 1))
          (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) *
      grassmannDetCpow
        (1 + ((circularMatrixEval DysonIndex.unitary 1 U φ)ᴴ).map (evenOfScalar 1) * sharpnessN1)
        (-((1 / 2 : ℝ) : ℂ))) = (1 / 2 : ℂ) * -1 := by
  rw [holomorphicEvenEval_proj]; simp only [Matrix.map_apply, coe_evenOfScalar,
    circularMatrixEval_unitary_one, sharpness_cpow_one, mul_add, mul_one, mul_smul_comm,
    ← Algebra.smul_def, smul_smul]
  rw [show (-(1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ 0 : ℂ))) *
        Complex.exp (Complex.I * (φ 0 : ℂ)) = -(1 / 2 : ℂ) by
      rw [mul_assoc, ← Complex.exp_add, show -Complex.I * (φ 0 : ℂ) + Complex.I * (φ 0 : ℂ) = 0
        by ring, Complex.exp_zero, mul_one],
    map_add, Algebra.algebraMap_eq_smul_one, map_smul, berezinIntegral_one_one, smul_zero, zero_add,
    map_smul, smul_eq_mul, berezinIntegral_sharpnessEta0]; ring

private lemma sharpness_weight_int (c : ℂ) :
    (∫ _ : DysonUnitaryGroup DysonIndex.unitary.dual 1,
      (∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        c * signedUnitCircleVandermonde DysonIndex.unitary 1 φ *
          (∏ j : Fin 1, Complex.exp (Complex.I *
            ((1 - (DysonIndex.unitary.gamma1 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * (φ j : ℂ))) /
          ((2 * Real.pi : ℂ) ^ 1))
      ∂(dysonUnitaryHaarMeasure DysonIndex.unitary.dual 1)) =
    c / (2 * Real.pi : ℂ) * (4 * Complex.I) := by
  have hwt : ∀ φ : Fin 1 → ℝ, c * signedUnitCircleVandermonde DysonIndex.unitary 1 φ *
      (∏ j : Fin 1, Complex.exp (Complex.I *
        ((1 - (DysonIndex.unitary.gamma1 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * (φ j : ℂ))) /
      ((2 * Real.pi : ℂ) ^ 1) =
      (c / (2 * Real.pi : ℂ)) * Complex.exp (Complex.I * (1 / 2 : ℂ) * (φ 0 : ℂ)) := fun φ ↦ by
    rw [signedUnitCircleVandermonde_one, mul_one, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, pow_one, DysonIndex.gamma1_unitary, Nat.cast_one, one_mul,
      show ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]; ring
  have hc : Complex.I * (1 / 2 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by norm_num)
  have hpre : (∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      Complex.exp (Complex.I * (1 / 2 : ℂ) * (φ 0 : ℂ))) =
      ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (1 / 2 : ℂ) * (t : ℂ)) := by
    rw [show Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) =
        (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi) from by
      ext φ; simp [MeasurableEquiv.funUnique, Pi.le_def, Fin.forall_fin_one],
      show (fun φ : Fin 1 → ℝ ↦ Complex.exp (Complex.I * (1 / 2 : ℂ) * (φ 0 : ℂ))) =
        fun φ ↦ Complex.exp (Complex.I * (1 / 2 : ℂ) *
          ((MeasurableEquiv.funUnique (Fin 1) ℝ φ : ℝ) : ℂ)) from rfl]
    exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun t : ℝ ↦ Complex.exp (Complex.I * (1 / 2 : ℂ) * (t : ℂ))) (Set.Icc 0 (2 * Real.pi))
  have hder : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ Complex.exp (Complex.I * (1 / 2 : ℂ) * (x : ℂ)) / (Complex.I * (1 / 2 : ℂ)))
      (Complex.exp (Complex.I * (1 / 2 : ℂ) * (t : ℂ))) t := fun t ↦ by
    simpa [mul_div_cancel_right₀ _ hc] using
      ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (1 / 2 : ℂ))).cexp.div_const
        (Complex.I * (1 / 2 : ℂ))
  simp_rw [hwt, integral_const, Complex.real_smul, measureReal_def, measure_univ,
    ENNReal.toReal_one, Complex.ofReal_one, one_mul, integral_const_mul]; congr 1
  rw [hpre, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * (1 / 2 : ℂ) * (t : ℂ))).intervalIntegrable _ _),
    show Complex.I * (1 / 2 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- **Non-quantized exponent sharpness witness** (standard Lean axioms): the quantization
hypothesis in `littelmann_sommers_zirnbauer_circular_nilpotent_shift` cannot be omitted. At
$\beta = 2, d = 1, K = 1, \kappa = 1/2$, $g(z) = z_0$, $N = (\zeta_0^* \zeta_0)$, and
$\ell = \int_{\Lambda_2}$, the left-hand integral evaluates to $-1/(2\pi) \cdot (4i) = -2i/\pi$
while the right-hand integral evaluates to $\frac{1}{2}$ of that nonzero quantity ($-i/\pi$). -/
theorem circular_nilpotent_shift_nonquantized_sharpness :
    let g : (Fin ((DysonIndex.unitary.gamma1 * 1) * (DysonIndex.unitary.gamma1 * 1)) → ℂ) → ℂ :=
      fun z ↦ z ⟨0, by decide⟩
    let N : Matrix (Fin (DysonIndex.unitary.gamma1 * 1))
      (Fin (DysonIndex.unitary.gamma1 * 1)) ↥(grassmannGrading 1 0) :=
      Matrix.of (fun _ _ ↦
        ⟨grassmannConjGen 1 0 * grassmannGen 1 0,
          (show (1 + 1 : ZMod 2) = 0 from rfl) ▸
            SetLike.mul_mem_graded (grassmannConjGen_mem_one 1 0) (grassmannGen_mem_one 1 0)⟩)
    let ℓ : ComplexGrassmannAlgebra 1 →ₗ[ℂ] ℂ := berezinIntegral 1
    ContDiff ℂ ∞ g ∧ IsDysonCircularNilpotent DysonIndex.unitary 1 1 N ∧
      ¬ (1 = 0 ∨ ∃ m : ℤ,
        (DysonIndex.unitary.gamma1 : ℝ) * (1 / 2 : ℝ) -
          2 * ((1 : ℝ) - 1) / (DysonIndex.unitary : ℝ) = m) ∧
      (∫ U : DysonUnitaryGroup DysonIndex.unitary.dual 1,
        (∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
          ℓ (holomorphicEvenEval 1 g
            (fun idx ↦ ((circularMatrixEval DysonIndex.unitary 1 U φ).map (evenOfScalar 1) - N)
              (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) *
            signedUnitCircleVandermonde DysonIndex.unitary 1 φ *
            (∏ j : Fin 1, Complex.exp (Complex.I *
              ((1 - (DysonIndex.unitary.gamma1 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * (φ j : ℂ))) /
            ((2 * Real.pi : ℂ) ^ 1)) ∂(dysonUnitaryHaarMeasure DysonIndex.unitary.dual 1)) ≠
      (∫ U : DysonUnitaryGroup DysonIndex.unitary.dual 1,
        (∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
          ℓ (holomorphicEvenEval 1 g
              (fun idx ↦ ((circularMatrixEval DysonIndex.unitary 1 U φ).map (evenOfScalar 1))
                (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) *
            grassmannDetCpow
              (1 + ((circularMatrixEval DysonIndex.unitary 1 U φ)ᴴ).map (evenOfScalar 1) * N)
              (-((1 / 2 : ℝ) : ℂ))) * signedUnitCircleVandermonde DysonIndex.unitary 1 φ *
            (∏ j : Fin 1, Complex.exp (Complex.I *
              ((1 - (DysonIndex.unitary.gamma1 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * (φ j : ℂ))) /
            ((2 * Real.pi : ℂ) ^ 1)) ∂(dysonUnitaryHaarMeasure DysonIndex.unitary.dual 1)) := by
  refine ⟨by fun_prop,
    ⟨fun _ _ ↦ by simp [grassmannBody_conjGen, grassmannBody_gen],
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩, ?_, ?_⟩
  · rintro (h0 | ⟨m, hm⟩)
    · exact Nat.one_ne_zero h0
    · simp only [DysonIndex.gamma1_unitary, Nat.cast_one, one_mul, sub_self, mul_zero, zero_div,
        sub_zero] at hm
      have : (2 * m : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * m : ℤ) : ℝ) = 1)
      omega
  · intro hshift
    simp_rw [sharpness_lhs_berezin, sharpness_rhs_berezin, sharpness_weight_int] at hshift
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have hs := mul_right_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero :
      (4 * Complex.I : ℂ) ≠ 0) hshift
    rw [mul_div_assoc] at hs
    conv_lhs at hs => rw [← one_mul ((-1 : ℂ) / (2 * Real.pi : ℂ))]
    exact absurd (mul_right_cancel₀ (div_ne_zero (by norm_num) hpi) hs) (by norm_num)

end PaperLib.ProbabilityTheory

end
