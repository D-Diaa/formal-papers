module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Positive Matrices, Projective Cocycles, Norm Walks, and Criticality Hypotheses

Foundational carriers, projective actions, norm cocycles, semi-Markovian norm walks, stopping-time
survival events, harmonic potentials, and the five Furstenberg–Kesten / Guivarc'h–Le Page / Pham
hypotheses for products of independent identically distributed positive random matrices, formalized
under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.vecL1Norm`, `PaperLib.ProbabilityTheory.colL1Norm`,
  `PaperLib.ProbabilityTheory.rowL1Norm`, `PaperLib.ProbabilityTheory.matL1Norm`,
  `PaperLib.ProbabilityTheory.colSumMin`, `PaperLib.ProbabilityTheory.matScaleNorm`,
  `PaperLib.ProbabilityTheory.IsNonnegMatrix`, `PaperLib.ProbabilityTheory.IsAllowableMatrix`,
  `PaperLib.ProbabilityTheory.IsBoundedPositiveMatrix`.
- `PaperLib.ProbabilityTheory.projActRight`, `PaperLib.ProbabilityTheory.projActLeft`,
  `PaperLib.ProbabilityTheory.posMatrixCocycle`, `PaperLib.ProbabilityTheory.matProdRange`,
  `PaperLib.ProbabilityTheory.matProdLeft`, `PaperLib.ProbabilityTheory.rayleighCDF`.
- `PaperLib.ProbabilityTheory.iidSeqMeasure`, `PaperLib.ProbabilityTheory.posMatrixProjChain`,
  `PaperLib.ProbabilityTheory.posMatrixWalk`, `PaperLib.ProbabilityTheory.posMatrixLeftWalk`,
  `PaperLib.ProbabilityTheory.posMatrixSurvivalEvent`,
  `PaperLib.ProbabilityTheory.posMatrixDualSurvivalEvent`,
  `PaperLib.ProbabilityTheory.posMatrixLeftDualSurvivalEvent`,
  `PaperLib.ProbabilityTheory.posMatrixSurvivalProb`,
  `PaperLib.ProbabilityTheory.posMatrixDualSurvivalProb`,
  `PaperLib.ProbabilityTheory.posMatrixLeftDualSurvivalProb`,
  `PaperLib.ProbabilityTheory.posMatrixKilledOp`.
- `PaperLib.ProbabilityTheory.posMatrixLyapunovExp`,
  `PaperLib.ProbabilityTheory.posMatrixExpansionSet`,
  `PaperLib.ProbabilityTheory.posMatrixHarmonicPotential`,
  `PaperLib.ProbabilityTheory.posMatrixWalkVariance`,
  `PaperLib.ProbabilityTheory.posMatrixWalkStdDev`.
- `PaperLib.ProbabilityTheory.HasPosMatrixLogMoment`,
  `PaperLib.ProbabilityTheory.IsStronglyIrreduciblePosMatrixLaw`,
  `PaperLib.ProbabilityTheory.IsUniformlyBoundedPosMatrixLaw`,
  `PaperLib.ProbabilityTheory.IsCriticalPosMatrixLaw`,
  `PaperLib.ProbabilityTheory.HasUniformPosMatrixExpansion`,
  `PaperLib.ProbabilityTheory.IsCriticalStronglyIrreduciblePosMatrixWalk`.

## Main results

- `PaperLib.ProbabilityTheory.vecL1Norm_mulVec_le`,
  `PaperLib.ProbabilityTheory.vecL1Norm_vecMul_le`,
  `PaperLib.ProbabilityTheory.matL1Norm_mul_le`,
  `PaperLib.ProbabilityTheory.colSumMin_mul_vecL1Norm_le_vecL1Norm_mulVec`.
- `PaperLib.ProbabilityTheory.projActRight_mem_stdSimplex`,
  `PaperLib.ProbabilityTheory.projActLeft_mem_stdSimplex`,
  `PaperLib.ProbabilityTheory.projActRight_mul`,
  `PaperLib.ProbabilityTheory.posMatrixCocycle_mul`,
  `PaperLib.ProbabilityTheory.matProdRange_isAllowableMatrix`,
  `PaperLib.ProbabilityTheory.matProdLeft_eq_transpose_matProdRange_transpose`.
- `PaperLib.ProbabilityTheory.rayleighCDF_eq`,
  `PaperLib.ProbabilityTheory.rayleighCDF_div_eq`,
  `PaperLib.ProbabilityTheory.tendsto_rayleighCDF_atTop`.
- `PaperLib.ProbabilityTheory.isProbabilityMeasure_iidSeqMeasure`,
  `PaperLib.ProbabilityTheory.measurable_posMatrixWalk`,
  `PaperLib.ProbabilityTheory.measurableSet_posMatrixSurvivalEvent`,
  `PaperLib.ProbabilityTheory.measurable_uncurry_posMatrixHarmonicPotential`,
  `PaperLib.ProbabilityTheory.IsCriticalPosMatrixLaw.posMatrixLyapunovExp_eq_zero`.

## References

- H. Furstenberg and H. Kesten, *Products of random matrices*, Ann. Math. Statist. **31** (1960),
  457–469, `doi:10.1214/aoms/1177705909`.
- H. Kesten, *Random difference equations and renewal theory for products of random matrices*,
  Acta Math. **131** (1973), 207–248, `doi:10.1007/bf02392040`.
- É. Le Page, *Théorèmes limites pour les produits de matrices aléatoires*, Lecture Notes in
  Math. **928**, Springer, Berlin (1982), 258–303, `doi:10.1007/bfb0093229`.
- Y. Guivarc'h and É. Le Page, *Spectral gap properties for linear random walks and Pareto's
  asymptotics for affine stochastic recursions*, Ann. Inst. Henri Poincaré Probab. Stat. **52**
  (2016), 503–574, `doi:10.1214/15-aihp668`.
- I. Grama, É. Le Page, and M. Peigné, *Conditioned limit theorems for products of random
  matrices*, Probab. Theory Relat. Fields **168** (2017), 601–639,
  `doi:10.1007/s00440-016-0719-z`.
- C. Pham, *Conditioned limit theorems for products of positive random matrices*, ALEA Lat. Am. J.
  Probab. Math. Stat. **15** (2018), 67–100, `doi:10.30757/alea.v15-04`.

## Tags

positive matrices, random matrix products, projective cocycle, Lyapunov exponent,
harmonic potential, Rayleigh distribution
-/

public section

open Matrix Convexity MeasureTheory Filter Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Vector and Matrix $L^1$ Norms -/

section Norms

variable {p : ℕ}

/-- The $L^1$ norm $|x| = \sum_i |x_i|$ of a vector $x \in \mathbb{R}^p$. -/
def vecL1Norm (x : Fin p → ℝ) : ℝ := ∑ i, |x i|

theorem vecL1Norm_def (x : Fin p → ℝ) : vecL1Norm x = ∑ i, |x i| := by rfl

theorem vecL1Norm_nonneg (x : Fin p → ℝ) : 0 ≤ vecL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =] theorem vecL1Norm_zero : vecL1Norm (0 : Fin p → ℝ) = 0 := by simp [vecL1Norm]

@[simp, grind =] theorem vecL1Norm_neg (x : Fin p → ℝ) : vecL1Norm (-x) = vecL1Norm x := by
  simp [vecL1Norm]

@[simp] theorem vecL1Norm_eq_zero {x : Fin p → ℝ} : vecL1Norm x = 0 ↔ x = 0 := by
  rw [vecL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [funext_iff]

theorem vecL1Norm_pos_of_ne_zero {x : Fin p → ℝ} (hx : x ≠ 0) : 0 < vecL1Norm x :=
  lt_of_le_of_ne (vecL1Norm_nonneg x) (Ne.symm (mt vecL1Norm_eq_zero.mp hx))

@[simp, grind =] theorem vecL1Norm_smul (c : ℝ) (x : Fin p → ℝ) :
    vecL1Norm (c • x) = |c| * vecL1Norm x := by
  simp [vecL1Norm_def, abs_mul, Finset.mul_sum]

theorem vecL1Norm_of_nonneg {x : Fin p → ℝ} (hx : ∀ i, 0 ≤ x i) : vecL1Norm x = ∑ i, x i :=
  Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

/-- Every vector in the standard simplex has $L^1$ norm equal to $1$. -/
theorem vecL1Norm_eq_one_of_mem_stdSimplex {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    vecL1Norm x = 1 := by
  rcases hx with ⟨t, rfl⟩
  rw [vecL1Norm_of_nonneg fun i ↦ t.weights_nonneg i, t.total_of_fintype]

@[simp, grind =] theorem vecL1Norm_single (i : Fin p) (c : ℝ) :
    vecL1Norm (Pi.single i c : Fin p → ℝ) = |c| := by
  rw [vecL1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem continuous_vecL1Norm : Continuous (vecL1Norm (p := p)) := by unfold vecL1Norm; fun_prop

theorem measurable_vecL1Norm : Measurable (vecL1Norm (p := p)) := continuous_vecL1Norm.measurable

/-- The $L^1$ norm $|M_{\bullet, j}| = \sum_i |M_{i,j}|$ of column $j$ of a matrix $M$. -/
def colL1Norm (M : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) : ℝ := ∑ i, |M i j|

theorem colL1Norm_def (M : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    colL1Norm M j = ∑ i, |M i j| := by rfl

/-- The $L^1$ norm $|M_{i, \bullet}| = \sum_j |M_{i,j}|$ of row $i$ of a matrix $M$. -/
def rowL1Norm (M : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) : ℝ := ∑ j, |M i j|

theorem rowL1Norm_def (M : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    rowL1Norm M i = ∑ j, |M i j| := by rfl

/-- The entrywise $L^1$ norm $|M| = \sum_{i,j} |M_{i,j}|$ of a $p \times p$ real matrix $M$. -/
def matL1Norm (M : Matrix (Fin p) (Fin p) ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem matL1Norm_def (M : Matrix (Fin p) (Fin p) ℝ) : matL1Norm M = ∑ i, ∑ j, |M i j| := by rfl

section MatNormLemmas

variable (M N : Matrix (Fin p) (Fin p) ℝ)

theorem colL1Norm_nonneg (j : Fin p) : 0 ≤ colL1Norm M j :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem rowL1Norm_nonneg (i : Fin p) : 0 ≤ rowL1Norm M i :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem matL1Norm_nonneg : 0 ≤ matL1Norm M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =] theorem colL1Norm_zero (j : Fin p) :
    colL1Norm (0 : Matrix (Fin p) (Fin p) ℝ) j = 0 := by simp [colL1Norm]

@[simp, grind =] theorem rowL1Norm_zero (i : Fin p) :
    rowL1Norm (0 : Matrix (Fin p) (Fin p) ℝ) i = 0 := by simp [rowL1Norm]

@[simp, grind =] theorem matL1Norm_zero : matL1Norm (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  simp [matL1Norm]

@[simp, grind =] theorem colL1Norm_transpose (i : Fin p) : colL1Norm Mᵀ i = rowL1Norm M i := by rfl

@[simp, grind =] theorem rowL1Norm_transpose (j : Fin p) : rowL1Norm Mᵀ j = colL1Norm M j := by rfl

@[simp, grind =] theorem matL1Norm_transpose : matL1Norm Mᵀ = matL1Norm M := by
  simpa [matL1Norm_def] using Finset.sum_comm

theorem matL1Norm_eq_sum_colL1Norm : matL1Norm M = ∑ j, colL1Norm M j := by
  simpa [matL1Norm_def, colL1Norm_def] using Finset.sum_comm

theorem matL1Norm_eq_sum_rowL1Norm : matL1Norm M = ∑ i, rowL1Norm M i := by rfl

theorem colL1Norm_eq_vecL1Norm_mulVec_single (j : Fin p) :
    colL1Norm M j = vecL1Norm (M *ᵥ Pi.single j 1) := by
  simp [colL1Norm_def, vecL1Norm_def, Matrix.mulVec_single]

theorem rowL1Norm_eq_vecL1Norm_vecMul_single (i : Fin p) :
    rowL1Norm M i = vecL1Norm (Pi.single i 1 ᵥ* M) := by
  simp [rowL1Norm_def, vecL1Norm_def, Matrix.single_vecMul]

theorem colL1Norm_le_matL1Norm (j : Fin p) : colL1Norm M j ≤ matL1Norm M := by
  rw [matL1Norm_eq_sum_colL1Norm]
  exact Finset.single_le_sum (fun k _ ↦ colL1Norm_nonneg M k) (Finset.mem_univ j)

theorem rowL1Norm_le_matL1Norm (i : Fin p) : rowL1Norm M i ≤ matL1Norm M :=
  Finset.single_le_sum (fun k _ ↦ rowL1Norm_nonneg M k) (Finset.mem_univ i)

/-- Submultiplicativity $|M x| \le |M| |x|$ for left matrix-vector multiplication. -/
theorem vecL1Norm_mulVec_le (x : Fin p → ℝ) : vecL1Norm (M *ᵥ x) ≤ matL1Norm M * vecL1Norm x := by
  calc vecL1Norm (M *ᵥ x) = ∑ i, |∑ j, M i j * x j| := by
        simp [vecL1Norm_def, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i, ∑ j, |M i j| * |x j| := Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ = ∑ j, colL1Norm M j * |x j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [colL1Norm_def, Finset.sum_mul]
    _ ≤ ∑ j, matL1Norm M * |x j| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (colL1Norm_le_matL1Norm M j) (abs_nonneg _)
    _ = matL1Norm M * vecL1Norm x := by rw [← Finset.mul_sum, vecL1Norm_def]

/-- Submultiplicativity $|x M| \le |x| |M|$ for right vector-matrix multiplication. -/
theorem vecL1Norm_vecMul_le (x : Fin p → ℝ) : vecL1Norm (x ᵥ* M) ≤ vecL1Norm x * matL1Norm M := by
  rw [← Matrix.mulVec_transpose, mul_comm, ← matL1Norm_transpose]
  exact vecL1Norm_mulVec_le Mᵀ x

/-- Submultiplicativity $|M N| \le |M| |N|$ of the entrywise matrix $L^1$ norm. -/
theorem matL1Norm_mul_le : matL1Norm (M * N) ≤ matL1Norm M * matL1Norm N := by
  calc matL1Norm (M * N) = ∑ i, ∑ j, |∑ k, M i k * N k j| := by
        simp [matL1Norm_def, Matrix.mul_apply]
    _ ≤ ∑ i, ∑ j, ∑ k, |M i k| * |N k j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
    _ = ∑ k, colL1Norm M k * rowL1Norm N k := by
        trans ∑ i, ∑ k, ∑ j, |M i k| * |N k j|
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, colL1Norm_def, rowL1Norm_def]
    _ ≤ ∑ k, colL1Norm M k * matL1Norm N := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (rowL1Norm_le_matL1Norm N k) (colL1Norm_nonneg M k)
    _ = matL1Norm M * matL1Norm N := by rw [← Finset.sum_mul, ← matL1Norm_eq_sum_colL1Norm]

end MatNormLemmas

@[simp, grind =] theorem colL1Norm_one (j : Fin p) :
    colL1Norm (1 : Matrix (Fin p) (Fin p) ℝ) j = 1 := by
  rw [colL1Norm_eq_vecL1Norm_mulVec_single, Matrix.one_mulVec, vecL1Norm_single, abs_one]

@[simp, grind =] theorem rowL1Norm_one (i : Fin p) :
    rowL1Norm (1 : Matrix (Fin p) (Fin p) ℝ) i = 1 := by
  rw [← colL1Norm_transpose, Matrix.transpose_one, colL1Norm_one]

@[simp, grind =] theorem matL1Norm_one : matL1Norm (1 : Matrix (Fin p) (Fin p) ℝ) = p := by
  simp [matL1Norm_eq_sum_colL1Norm]

theorem continuous_matL1Norm : Continuous (matL1Norm (p := p)) := by unfold matL1Norm; fun_prop

theorem measurable_matL1Norm : Measurable (matL1Norm (p := p)) := continuous_matL1Norm.measurable

end Norms

/-! ### Nonnegative, Allowable, and $\mathcal{S}^+(B)$ Matrices -/

section PositiveMatrices

variable {p : ℕ}

/-- A $p \times p$ real matrix $M$ belongs to $\mathcal{S}^+$ if all its entries are
nonnegative. -/
def IsNonnegMatrix (M : Matrix (Fin p) (Fin p) ℝ) : Prop := ∀ i j, 0 ≤ M i j

theorem isNonnegMatrix_iff {M : Matrix (Fin p) (Fin p) ℝ} :
    IsNonnegMatrix M ↔ ∀ i j, 0 ≤ M i j := by rfl

theorem IsNonnegMatrix.one : IsNonnegMatrix (1 : Matrix (Fin p) (Fin p) ℝ) := fun i j ↦ by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

section NonnegLemmas

variable {M N : Matrix (Fin p) (Fin p) ℝ} {x : Fin p → ℝ}

theorem IsNonnegMatrix.transpose (hM : IsNonnegMatrix M) : IsNonnegMatrix Mᵀ := fun i j ↦ hM j i

theorem IsNonnegMatrix.mul (hM : IsNonnegMatrix M) (hN : IsNonnegMatrix N) :
    IsNonnegMatrix (M * N) := fun i j ↦ by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM i k) (hN k j)

theorem IsNonnegMatrix.mulVec_nonneg (hM : IsNonnegMatrix M) (hx : ∀ i, 0 ≤ x i) :
    ∀ i, 0 ≤ (M *ᵥ x) i := fun i ↦ by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hx j)

theorem IsNonnegMatrix.vecMul_nonneg (hM : IsNonnegMatrix M) (hx : ∀ i, 0 ≤ x i) :
    ∀ j, 0 ≤ (x ᵥ* M) j := fun j ↦ by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hM i j)

theorem IsNonnegMatrix.colL1Norm_eq (hM : IsNonnegMatrix M) (j : Fin p) :
    colL1Norm M j = ∑ i, M i j := Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hM i j)

theorem IsNonnegMatrix.rowL1Norm_eq (hM : IsNonnegMatrix M) (i : Fin p) :
    rowL1Norm M i = ∑ j, M i j := Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hM i j)

theorem IsNonnegMatrix.vecL1Norm_mulVec (hM : IsNonnegMatrix M) (hx : ∀ i, 0 ≤ x i) :
    vecL1Norm (M *ᵥ x) = ∑ i, (M *ᵥ x) i := vecL1Norm_of_nonneg (hM.mulVec_nonneg hx)

theorem IsNonnegMatrix.vecL1Norm_vecMul (hM : IsNonnegMatrix M) (hx : ∀ i, 0 ≤ x i) :
    vecL1Norm (x ᵥ* M) = ∑ j, (x ᵥ* M) j := vecL1Norm_of_nonneg (hM.vecMul_nonneg hx)

end NonnegLemmas

/-- A nonnegative matrix is allowable if every column and every row has strictly positive $L^1$
norm. -/
def IsAllowableMatrix (M : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsNonnegMatrix M ∧ (∀ j, 0 < colL1Norm M j) ∧ (∀ i, 0 < rowL1Norm M i)

theorem isAllowableMatrix_iff {M : Matrix (Fin p) (Fin p) ℝ} :
    IsAllowableMatrix M ↔ IsNonnegMatrix M ∧ (∀ j, 0 < colL1Norm M j) ∧ ∀ i, 0 < rowL1Norm M i :=
  by rfl

theorem IsAllowableMatrix.one : IsAllowableMatrix (1 : Matrix (Fin p) (Fin p) ℝ) :=
  ⟨IsNonnegMatrix.one, fun _ ↦ by simp, fun _ ↦ by simp⟩

section AllowableLemmas

variable {M N : Matrix (Fin p) (Fin p) ℝ} {x : Fin p → ℝ}

theorem IsAllowableMatrix.transpose (hM : IsAllowableMatrix M) : IsAllowableMatrix Mᵀ :=
  ⟨hM.1.transpose, hM.2.2, hM.2.1⟩

theorem IsAllowableMatrix.vecL1Norm_mulVec_pos (hM : IsAllowableMatrix M)
    (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) : 0 < vecL1Norm (M *ᵥ x) := by
  have hsum : vecL1Norm (M *ᵥ x) = ∑ j, colL1Norm M j * x j := by
    rw [hM.1.vecL1Norm_mulVec hx]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hM.1.colL1Norm_eq, Finset.sum_mul]
  rw [hsum]
  have hpos : ∃ j, 0 < x j := by
    by_contra h; push Not at h
    exact hx0 (funext fun j ↦ le_antisymm (h j) (hx j))
  rcases hpos with ⟨j₀, hj₀⟩
  exact lt_of_lt_of_le (mul_pos (hM.2.1 j₀) hj₀)
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (colL1Norm_nonneg M j) (hx j))
      (Finset.mem_univ j₀))

theorem IsAllowableMatrix.vecL1Norm_vecMul_pos (hM : IsAllowableMatrix M)
    (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) : 0 < vecL1Norm (x ᵥ* M) := by
  rw [← Matrix.mulVec_transpose]
  exact hM.transpose.vecL1Norm_mulVec_pos hx hx0

theorem IsAllowableMatrix.mul (hM : IsAllowableMatrix M) (hN : IsAllowableMatrix N) :
    IsAllowableMatrix (M * N) := by
  refine ⟨hM.1.mul hN.1, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [colL1Norm_eq_vecL1Norm_mulVec_single, ← Matrix.mulVec_mulVec]
    have hne : N *ᵥ Pi.single j 1 ≠ 0 := fun h0 ↦ by
      have hpos := hN.2.1 j
      rw [colL1Norm_eq_vecL1Norm_mulVec_single, h0, vecL1Norm_zero] at hpos
      exact lt_irrefl 0 hpos
    exact hM.vecL1Norm_mulVec_pos
      (hN.1.mulVec_nonneg fun k ↦ by by_cases hk : k = j <;> simp [hk]) hne
  · rw [rowL1Norm_eq_vecL1Norm_vecMul_single, ← Matrix.vecMul_vecMul]
    have hne : Pi.single i 1 ᵥ* M ≠ 0 := fun h0 ↦ by
      have hpos := hM.2.2 i
      rw [rowL1Norm_eq_vecL1Norm_vecMul_single, h0, vecL1Norm_zero] at hpos
      exact lt_irrefl 0 hpos
    exact hN.vecL1Norm_vecMul_pos
      (hM.1.vecMul_nonneg fun k ↦ by by_cases hk : k = i <;> simp [hk]) hne

theorem IsAllowableMatrix.matL1Norm_pos [NeZero p] (hM : IsAllowableMatrix M) : 0 < matL1Norm M :=
  lt_of_lt_of_le (hM.2.1 0) (colL1Norm_le_matL1Norm M 0)

end AllowableLemmas

private theorem continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ s.inf' hs (fun i ↦ f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i t hi ih =>
    by_cases ht : t.Nonempty
    · have hEq : (fun a ↦ (insert i t).inf' hs (fun j ↦ f j a)) =
          fun a ↦ min (f i a) (t.inf' ht (fun j ↦ f j a)) :=
        funext fun a ↦ Finset.inf'_insert ht _
      rw [hEq]
      exact (hf i (Finset.mem_insert_self i t)).min
        (ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf i (Finset.mem_singleton_self i)

section ColSumMin

variable [NeZero p]

/-- Minimum column sum $v(M) = \min_j \sum_i M_{i,j}$ for a $p \times p$ matrix with $p \ne 0$. -/
def colSumMin (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty fun j ↦ ∑ i, M i j

theorem colSumMin_def (M : Matrix (Fin p) (Fin p) ℝ) :
    colSumMin M = Finset.inf' Finset.univ Finset.univ_nonempty fun j ↦ ∑ i, M i j := by rfl

theorem colSumMin_le (M : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) : colSumMin M ≤ ∑ i, M i j :=
  Finset.inf'_le (f := fun k ↦ ∑ i, M i k) (Finset.mem_univ j)

theorem colSumMin_pos {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsAllowableMatrix M) :
    0 < colSumMin M :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ by rw [← hM.1.colL1Norm_eq]; exact hM.2.1 j

/-- Lower bound $v(M) |x| \le |M x|$ for any nonnegative matrix $M$ and nonnegative vector $x$. -/
theorem colSumMin_mul_vecL1Norm_le_vecL1Norm_mulVec {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsNonnegMatrix M) {x : Fin p → ℝ} (hx : ∀ i, 0 ≤ x i) :
    colSumMin M * vecL1Norm x ≤ vecL1Norm (M *ᵥ x) := by
  rw [vecL1Norm_of_nonneg hx, hM.vecL1Norm_mulVec hx, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (colSumMin_le M j) (hx j)

theorem continuous_colSumMin : Continuous (colSumMin (p := p)) := by
  unfold colSumMin
  exact continuous_finset_inf' Finset.univ Finset.univ_nonempty
    (fun j (M : Matrix (Fin p) (Fin p) ℝ) ↦ ∑ i, M i j) fun j _ ↦ by fun_prop

theorem measurable_colSumMin : Measurable (colSumMin (p := p)) := continuous_colSumMin.measurable

/-- Scale norm $\mathfrak{n}(M) = \max(v(M)^{-1}, |M|)$ for a $p \times p$ matrix with $p \ne 0$. -/
noncomputable def matScaleNorm (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  max (colSumMin M)⁻¹ (matL1Norm M)

theorem matScaleNorm_def (M : Matrix (Fin p) (Fin p) ℝ) :
    matScaleNorm M = max (colSumMin M)⁻¹ (matL1Norm M) := by rfl

theorem matScaleNorm_pos {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsAllowableMatrix M) :
    0 < matScaleNorm M := lt_of_lt_of_le hM.matL1Norm_pos (le_max_right _ _)

theorem measurable_matScaleNorm : Measurable (matScaleNorm (p := p)) :=
  (measurable_colSumMin.inv).max measurable_matL1Norm

end ColSumMin

/-- The uniformly positive cone $\mathcal{S}^+(B)$ of strictly positive matrices whose entry ratios
lie in $[B^{-1}, B]$ for $B \ge 1$. -/
def IsBoundedPositiveMatrix (B : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  1 ≤ B ∧ (∀ i j, 0 < M i j) ∧ ∀ i j k l, B⁻¹ ≤ M i j / M k l ∧ M i j / M k l ≤ B

theorem isBoundedPositiveMatrix_iff {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ} :
    IsBoundedPositiveMatrix B M ↔
      1 ≤ B ∧ (∀ i j, 0 < M i j) ∧ ∀ i j k l, B⁻¹ ≤ M i j / M k l ∧ M i j / M k l ≤ B := by rfl

theorem IsBoundedPositiveMatrix.isNonnegMatrix {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) : IsNonnegMatrix M := fun i j ↦ (hM.2.1 i j).le

theorem IsBoundedPositiveMatrix.isAllowableMatrix [NeZero p] {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) : IsAllowableMatrix M := by
  refine ⟨hM.isNonnegMatrix, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [hM.isNonnegMatrix.colL1Norm_eq]
    exact lt_of_lt_of_le (hM.2.1 0 j)
      (Finset.single_le_sum (fun i _ ↦ (hM.2.1 i j).le) (Finset.mem_univ 0))
  · rw [hM.isNonnegMatrix.rowL1Norm_eq]
    exact lt_of_lt_of_le (hM.2.1 i 0)
      (Finset.single_le_sum (fun j _ ↦ (hM.2.1 i j).le) (Finset.mem_univ 0))

theorem IsBoundedPositiveMatrix.transpose {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) : IsBoundedPositiveMatrix B Mᵀ :=
  ⟨hM.1, fun i j ↦ hM.2.1 j i, fun i j k l ↦ hM.2.2 j i l k⟩

end PositiveMatrices

/-! ### Projective Actions, Norm Cocycle, Matrix Products, and Rayleigh CDF -/

section ProjectiveActionsAndProducts

variable {p : ℕ}

private theorem nonneg_and_ne_zero_of_mem_stdSimplex {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    (∀ i, 0 ≤ x i) ∧ x ≠ 0 := by
  rcases hx with ⟨t, rfl⟩
  refine ⟨fun i ↦ t.weights_nonneg i, fun h0 ↦ ?_⟩
  have htot := t.total_of_fintype
  have hzero : (∑ i : Fin p, t.weights i) = 0 := by simp [congr_fun h0]
  linarith

/-- Right projective action $x \cdot M = |x M|^{-1} (x M)$ on $\mathbb{R}^p$. -/
noncomputable def projActRight (x : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : Fin p → ℝ :=
  (vecL1Norm (x ᵥ* M))⁻¹ • (x ᵥ* M)

theorem projActRight_def (x : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    projActRight x M = (vecL1Norm (x ᵥ* M))⁻¹ • (x ᵥ* M) := by rfl

/-- Left projective action $M \cdot x = |M x|^{-1} (M x)$ on $\mathbb{R}^p$. -/
noncomputable def projActLeft (M : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) : Fin p → ℝ :=
  (vecL1Norm (M *ᵥ x))⁻¹ • (M *ᵥ x)

theorem projActLeft_def (M : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    projActLeft M x = (vecL1Norm (M *ᵥ x))⁻¹ • (M *ᵥ x) := by rfl

/-- Logarithmic norm cocycle $\rho(x, M) = \ln |x M|$. -/
noncomputable def posMatrixCocycle (x : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Real.log (vecL1Norm (x ᵥ* M))

theorem posMatrixCocycle_def (x : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    posMatrixCocycle x M = Real.log (vecL1Norm (x ᵥ* M)) := by rfl

theorem projActRight_mem_stdSimplex_of_pos {x : Fin p → ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hM : IsNonnegMatrix M) (hpos : 0 < vecL1Norm (x ᵥ* M)) :
    projActRight x M ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) := by
  obtain ⟨hx_nn, _⟩ := nonneg_and_ne_zero_of_mem_stdSimplex hx
  rw [StdSimplex.range_toFun_comp_weights]
  refine ⟨Set.mem_iInter.2 fun j ↦ mul_nonneg (inv_nonneg.2 hpos.le) (hM.vecMul_nonneg hx_nn j),
    ?_⟩
  simp only [Set.mem_ofPred_eq, projActRight_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← hM.vecL1Norm_vecMul hx_nn, inv_mul_cancel₀ hpos.ne']

theorem projActRight_mem_stdSimplex {x : Fin p → ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hM : IsAllowableMatrix M) :
    projActRight x M ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) := by
  obtain ⟨hx_nn, hx_ne⟩ := nonneg_and_ne_zero_of_mem_stdSimplex hx
  exact projActRight_mem_stdSimplex_of_pos hx hM.1 (hM.vecL1Norm_vecMul_pos hx_nn hx_ne)

theorem projActLeft_mem_stdSimplex {x : Fin p → ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsAllowableMatrix M)
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    projActLeft M x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) := by
  simpa [projActLeft_def, projActRight_def, Matrix.vecMul_transpose] using
    projActRight_mem_stdSimplex hx hM.transpose

theorem projActRight_mul {x : Fin p → ℝ} {M N : Matrix (Fin p) (Fin p) ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hM : IsAllowableMatrix M) : projActRight (projActRight x M) N = projActRight x (M * N) := by
  obtain ⟨hx_nn, hx_ne⟩ := nonneg_and_ne_zero_of_mem_stdSimplex hx
  have hpos : 0 < vecL1Norm (x ᵥ* M) := hM.vecL1Norm_vecMul_pos hx_nn hx_ne
  simp only [projActRight_def, Matrix.smul_vecMul, Matrix.vecMul_vecMul, vecL1Norm_smul,
    abs_of_pos (inv_pos.2 hpos), smul_smul, _root_.mul_inv_rev, inv_inv]
  rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

theorem vecMul_eq_exp_posMatrixCocycle_smul_projActRight {x : Fin p → ℝ}
    {M : Matrix (Fin p) (Fin p) ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hM : IsAllowableMatrix M) : x ᵥ* M = Real.exp (posMatrixCocycle x M) • projActRight x M := by
  obtain ⟨hx_nn, hx_ne⟩ := nonneg_and_ne_zero_of_mem_stdSimplex hx
  have hpos : 0 < vecL1Norm (x ᵥ* M) := hM.vecL1Norm_vecMul_pos hx_nn hx_ne
  rw [posMatrixCocycle_def, projActRight_def, Real.exp_log hpos, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

/-- Cocycle identity $\rho(x, M N) = \rho(x \cdot M, N) + \rho(x, M)$ for allowable $M, N$ and
$x \in \Delta_{p-1}$. -/
theorem posMatrixCocycle_mul {x : Fin p → ℝ} {M N : Matrix (Fin p) (Fin p) ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hM : IsAllowableMatrix M) (hN : IsAllowableMatrix N) :
    posMatrixCocycle x (M * N) = posMatrixCocycle (projActRight x M) N + posMatrixCocycle x M := by
  obtain ⟨hx_nn, hx_ne⟩ := nonneg_and_ne_zero_of_mem_stdSimplex hx
  have hMpos : 0 < vecL1Norm (x ᵥ* M) := hM.vecL1Norm_vecMul_pos hx_nn hx_ne
  have hMNpos : 0 < vecL1Norm (x ᵥ* (M * N)) := (hM.mul hN).vecL1Norm_vecMul_pos hx_nn hx_ne
  simp only [posMatrixCocycle_def, projActRight_def, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
    vecL1Norm_smul, abs_of_pos (inv_pos.2 hMpos)]
  rw [Real.log_mul (inv_pos.2 hMpos).ne' hMNpos.ne', Real.log_inv]; ring

private theorem continuous_uncurry_vecMul :
    Continuous (fun q : (Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ ↦ q.1 ᵥ* q.2) := by
  rw [continuous_pi_iff]; intro j; simp only [Matrix.vecMul, dotProduct]; fun_prop

private theorem continuous_uncurry_mulVec :
    Continuous (fun q : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦ q.1 *ᵥ q.2) := by
  rw [continuous_pi_iff]; intro i; simp only [Matrix.mulVec, dotProduct]; fun_prop

theorem measurable_projActRight :
    Measurable (fun q : (Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ ↦ projActRight q.1 q.2) := by
  unfold projActRight
  have hvm := continuous_uncurry_vecMul (p := p) |>.measurable
  exact (measurable_vecL1Norm.comp hvm).inv.smul hvm

theorem measurable_projActLeft :
    Measurable (fun q : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦ projActLeft q.1 q.2) := by
  unfold projActLeft
  have hmv := continuous_uncurry_mulVec (p := p) |>.measurable
  exact (measurable_vecL1Norm.comp hmv).inv.smul hmv

theorem measurable_posMatrixCocycle :
    Measurable (fun q : (Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ ↦ posMatrixCocycle q.1 q.2) := by
  unfold posMatrixCocycle
  exact Real.measurable_log.comp (measurable_vecL1Norm.comp continuous_uncurry_vecMul.measurable)

private theorem measurable_matrix_mul {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin p) (Fin p) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a * g a :=
  Matrix.measurable_iff.2 fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      (hf.eval_matrix (i := i) (j := k)).mul (hg.eval_matrix (i := k) (j := j))

/-- Right matrix product $M_{a,b} = M_a M_{a+1} \cdots M_{b-1}$, equal to $1$ when $b \le a$. -/
def matProdRange (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (a b : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  ((List.range (b - a)).map fun k ↦ M (a + k)).prod

theorem matProdRange_def (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (a b : ℕ) :
    matProdRange M a b = ((List.range (b - a)).map fun k ↦ M (a + k)).prod := by rfl

theorem matProdRange_of_le (M : ℕ → Matrix (Fin p) (Fin p) ℝ) {a b : ℕ} (h : b ≤ a) :
    matProdRange M a b = 1 := by
  simp [matProdRange_def, Nat.sub_eq_zero_of_le h]

@[simp, grind =] theorem matProdRange_self (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (a : ℕ) :
    matProdRange M a a = 1 := matProdRange_of_le M le_rfl

theorem matProdRange_succ_right (M : ℕ → Matrix (Fin p) (Fin p) ℝ) {a b : ℕ} (h : a ≤ b) :
    matProdRange M a (b + 1) = matProdRange M a b * M b := by
  rw [matProdRange_def, show b + 1 - a = b - a + 1 by omega, List.range_succ, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton, show a + (b - a) = b by omega,
    matProdRange_def]

theorem matProdRange_isAllowableMatrix {M : ℕ → Matrix (Fin p) (Fin p) ℝ} {a b : ℕ}
    (hM : ∀ k, a ≤ k → k < b → IsAllowableMatrix (M k)) :
    IsAllowableMatrix (matProdRange M a b) := by
  induction b with
  | zero => rw [matProdRange_of_le M (Nat.zero_le a)]; exact IsAllowableMatrix.one
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [matProdRange_succ_right M hab]
      exact (ih fun k hka hkb ↦ hM k hka (Nat.lt_succ_of_lt hkb)).mul
        (hM b hab (Nat.lt_succ_self b))
    · rw [matProdRange_of_le M (by omega)]; exact IsAllowableMatrix.one

theorem measurable_matProdRange (a b : ℕ) :
    Measurable (fun M : ℕ → Matrix (Fin p) (Fin p) ℝ ↦ matProdRange M a b) := by
  induction b with
  | zero => simp [matProdRange_of_le _ (Nat.zero_le a)]
  | succ b ih =>
    by_cases hab : a ≤ b
    · simp_rw [matProdRange_succ_right _ hab]
      exact measurable_matrix_mul ih (measurable_pi_apply b)
    · simp [matProdRange_of_le _ (by omega : b + 1 ≤ a)]

/-- Left matrix product $M_{n,0}^{\mathrm{L}} = M_{n-1} \cdots M_1 M_0$, with $M_{0,0}^{\mathrm{L}}
= 1$. -/
def matProdLeft (M : ℕ → Matrix (Fin p) (Fin p) ℝ) : ℕ → Matrix (Fin p) (Fin p) ℝ
  | 0 => 1
  | n + 1 => M n * matProdLeft M n

@[simp, grind =] theorem matProdLeft_zero (M : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    matProdLeft M 0 = 1 := by rfl

@[simp, grind =] theorem matProdLeft_succ (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    matProdLeft M (n + 1) = M n * matProdLeft M n := by rfl

/-- Transpose identity $M_{n,0}^{\mathrm{L}} = ((M^\top)_{0,n})^\top$. -/
theorem matProdLeft_eq_transpose_matProdRange_transpose (M : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) : matProdLeft M n = (matProdRange (fun k ↦ (M k)ᵀ) 0 n)ᵀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [matProdLeft_succ, matProdRange_succ_right _ (Nat.zero_le n), Matrix.transpose_mul,
      Matrix.transpose_transpose, ih]

theorem measurable_matProdLeft (n : ℕ) :
    Measurable (fun M : ℕ → Matrix (Fin p) (Fin p) ℝ ↦ matProdLeft M n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => simp_rw [matProdLeft_succ]; exact measurable_matrix_mul (measurable_pi_apply n) ih

/-- Standard Rayleigh cumulative distribution function $\Phi^+(u) = \int_0^u s e^{-s^2 / 2}\,ds$. -/
noncomputable def rayleighCDF (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, s * Real.exp (-s ^ 2 / 2)

theorem rayleighCDF_def (u : ℝ) :
    rayleighCDF u = ∫ s in (0 : ℝ)..u, s * Real.exp (-s ^ 2 / 2) := by rfl

/-- Closed-form Rayleigh formula $\Phi^+(u) = 1 - e^{-u^2 / 2}$ for all $u \in \mathbb{R}$. -/
theorem rayleighCDF_eq (u : ℝ) : rayleighCDF u = 1 - Real.exp (-u ^ 2 / 2) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) (s * Real.exp (-s ^ 2 / 2)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-s) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      convert (hsq.neg).div_const (2 : ℝ) using 1; ring
    convert (h1.exp).neg using 1; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ s * Real.exp (-s ^ 2 / 2)) volume 0 u :=
    (by fun_prop : Continuous fun s : ℝ ↦ s * Real.exp (-s ^ 2 / 2)).intervalIntegrable 0 u
  rw [rayleighCDF_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]; ring

/-- Rescaled Rayleigh formula $\Phi^+(t / \sigma) = 1 - e^{-t^2 / (2 \sigma^2)}$. -/
theorem rayleighCDF_div_eq (t σ : ℝ) :
    rayleighCDF (t / σ) = 1 - Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  rw [rayleighCDF_eq]
  by_cases hσ : σ = 0
  · subst hσ; simp
  · congr 2; field_simp

@[simp, grind =] theorem rayleighCDF_zero : rayleighCDF 0 = 0 := by simp [rayleighCDF_eq]

theorem rayleighCDF_nonneg (u : ℝ) : 0 ≤ rayleighCDF u := by
  rw [rayleighCDF_eq]
  linarith [Real.exp_le_one_iff.2 (show -u ^ 2 / 2 ≤ 0 by nlinarith [sq_nonneg u])]

theorem rayleighCDF_lt_one (u : ℝ) : rayleighCDF u < 1 := by
  rw [rayleighCDF_eq]; linarith [Real.exp_pos (-u ^ 2 / 2)]

theorem monotoneOn_rayleighCDF : MonotoneOn rayleighCDF (Set.Ici 0) := by
  intro u hu v hv huv
  rw [rayleighCDF_eq, rayleighCDF_eq]
  have hsq : u ^ 2 ≤ v ^ 2 := by nlinarith [Set.mem_Ici.1 hu, Set.mem_Ici.1 hv]
  linarith [Real.exp_le_exp.2 (show -v ^ 2 / 2 ≤ -u ^ 2 / 2 by linarith)]

theorem continuous_rayleighCDF : Continuous rayleighCDF := by
  have hEq : rayleighCDF = fun u : ℝ ↦ 1 - Real.exp (-u ^ 2 / 2) := funext rayleighCDF_eq
  rw [hEq]; fun_prop

theorem tendsto_rayleighCDF_atTop : Tendsto rayleighCDF atTop (𝓝 1) := by
  have hEq : rayleighCDF = fun u : ℝ ↦ 1 - Real.exp (-(u ^ 2 / 2)) :=
    funext fun u ↦ by rw [rayleighCDF_eq]; ring_nf
  rw [hEq]
  have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := by
    simpa only [sq, id_eq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
  have hdiv : Tendsto (fun u : ℝ ↦ -(u ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hdiv)

end ProjectiveActionsAndProducts

/-! ### Semi-Markovian Random Walk, Survival Events, Potential, and Criticality Hypotheses -/

section WalkAndHypotheses

variable {p : ℕ} {E : Type*}

/-- Canonical infinite product probability law $\mathbb{P}_\nu = \bigotimes_{k \in \mathbb{N}} \nu$
on `ℕ → E`. -/
noncomputable def iidSeqMeasure [MeasurableSpace E] (ν : Measure E) : Measure (ℕ → E) :=
  Measure.infinitePi (fun _ : ℕ ↦ ν)

theorem iidSeqMeasure_def [MeasurableSpace E] (ν : Measure E) :
    iidSeqMeasure ν = Measure.infinitePi (fun _ : ℕ ↦ ν) := by rfl

/-- The infinite product measure `iidSeqMeasure ν` of a probability measure `ν` is a probability
measure. -/
instance isProbabilityMeasure_iidSeqMeasure [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidSeqMeasure ν) := by
  rw [iidSeqMeasure_def]; infer_instance

/-- Projective Markov chain $X_n(x, \omega) = x \cdot M_{0,n}(\omega)$ on $\Delta_{p-1}$. -/
noncomputable def posMatrixProjChain (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (n : ℕ) (e : ℕ → E) : Fin p → ℝ :=
  projActRight x (matProdRange (fun k ↦ mat (e k)) 0 n)

theorem posMatrixProjChain_def (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (n : ℕ) (e : ℕ → E) :
    posMatrixProjChain mat x n e = projActRight x (matProdRange (fun k ↦ mat (e k)) 0 n) := by rfl

/-- Right-action norm random walk $S_n(x, a, \omega) = a + \ln |x M_{0,n}(\omega)|$. -/
noncomputable def posMatrixWalk (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (a : ℝ) (n : ℕ) (e : ℕ → E) : ℝ :=
  a + Real.log (vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n))

theorem posMatrixWalk_def (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (a : ℝ) (n : ℕ) (e : ℕ → E) :
    posMatrixWalk mat x a n e =
      a + Real.log (vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n)) := by rfl

theorem posMatrixWalk_shift_a (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (a b : ℝ) (n : ℕ) (e : ℕ → E) :
    posMatrixWalk mat x (a + b) n e = b + posMatrixWalk mat x a n e := by
  simp only [posMatrixWalk_def]; ring

/-- Left-action norm random walk $S'_n(x, a, \omega) = a + \ln |M_{n,0}^{\mathrm{L}}(\omega) x|$. -/
noncomputable def posMatrixLeftWalk (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (a : ℝ) (n : ℕ) (e : ℕ → E) : ℝ :=
  a + Real.log (vecL1Norm (matProdLeft (fun k ↦ mat (e k)) n *ᵥ x))

theorem posMatrixLeftWalk_def (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (a : ℝ) (n : ℕ) (e : ℕ → E) :
    posMatrixLeftWalk mat x a n e =
      a + Real.log (vecL1Norm (matProdLeft (fun k ↦ mat (e k)) n *ᵥ x)) := by rfl

/-- Survival event $\mathcal{T}_n(x, a) = \{\forall 1 \le k \le n,\, S_k(x, a) > 0\}$. -/
def posMatrixSurvivalEvent (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (a : ℝ) (n : ℕ) : Set (ℕ → E) :=
  {e | ∀ k, 1 ≤ k → k ≤ n → 0 < posMatrixWalk mat x a k e}

theorem mem_posMatrixSurvivalEvent_iff (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) (e : ℕ → E) :
    e ∈ posMatrixSurvivalEvent mat x a n ↔
      ∀ k, 1 ≤ k → k ≤ n → 0 < posMatrixWalk mat x a k e := by rfl

@[simp] theorem posMatrixSurvivalEvent_zero (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) : posMatrixSurvivalEvent mat x a 0 = Set.univ := by
  ext e; simp only [mem_posMatrixSurvivalEvent_iff, Set.mem_univ, iff_true]; omega

/-- Right dual survival event $\mathcal{T}_n^+(x, a) = \{\forall 1 \le k \le n,\, S_k(x, a) < 0\}$.
-/
def posMatrixDualSurvivalEvent (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (a : ℝ) (n : ℕ) : Set (ℕ → E) :=
  {e | ∀ k, 1 ≤ k → k ≤ n → posMatrixWalk mat x a k e < 0}

theorem mem_posMatrixDualSurvivalEvent_iff (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) (e : ℕ → E) :
    e ∈ posMatrixDualSurvivalEvent mat x a n ↔
      ∀ k, 1 ≤ k → k ≤ n → posMatrixWalk mat x a k e < 0 := by rfl

/-- Left dual survival event
$\mathcal{T}_n^{\prime +}(x, a) = \{\forall 1 \le k \le n,\, S'_k(x, a) < 0\}$. -/
def posMatrixLeftDualSurvivalEvent (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ)
    (a : ℝ) (n : ℕ) : Set (ℕ → E) :=
  {e | ∀ k, 1 ≤ k → k ≤ n → posMatrixLeftWalk mat x a k e < 0}

theorem mem_posMatrixLeftDualSurvivalEvent_iff
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) (a : ℝ) (n : ℕ) (e : ℕ → E) :
    e ∈ posMatrixLeftDualSurvivalEvent mat x a n ↔
      ∀ k, 1 ≤ k → k ≤ n → posMatrixLeftWalk mat x a k e < 0 := by rfl

variable [MeasurableSpace E]

/-- Survival probability $p_n(x, a) = (\mathbb{P}_\nu)_{\mathbb{R}}(\mathcal{T}_n(x, a))$. -/
noncomputable def posMatrixSurvivalProb (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (iidSeqMeasure ν).real (posMatrixSurvivalEvent mat x a n)

theorem posMatrixSurvivalProb_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    posMatrixSurvivalProb ν mat x a n =
      (iidSeqMeasure ν).real (posMatrixSurvivalEvent mat x a n) := by rfl

/-- Right dual survival probability
$p_n^+(x, a) = (\mathbb{P}_\nu)_{\mathbb{R}}(\mathcal{T}_n^+(x, a))$. -/
noncomputable def posMatrixDualSurvivalProb (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (iidSeqMeasure ν).real (posMatrixDualSurvivalEvent mat x a n)

theorem posMatrixDualSurvivalProb_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    posMatrixDualSurvivalProb ν mat x a n =
      (iidSeqMeasure ν).real (posMatrixDualSurvivalEvent mat x a n) := by rfl

/-- Left dual survival probability
$p_n^{\prime +}(x, a) = (\mathbb{P}_\nu)_{\mathbb{R}}(\mathcal{T}_n^{\prime +}(x, a))$. -/
noncomputable def posMatrixLeftDualSurvivalProb (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (iidSeqMeasure ν).real (posMatrixLeftDualSurvivalEvent mat x a n)

theorem posMatrixLeftDualSurvivalProb_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    posMatrixLeftDualSurvivalProb ν mat x a n =
      (iidSeqMeasure ν).real (posMatrixLeftDualSurvivalEvent mat x a n) := by rfl

/-- Killed Markov transition operator $(\widetilde{P}_+ \psi)(x, a) =
\int_E \mathbf{1}_{\{a + \rho(x, M(y)) > 0\}} \psi(x \cdot M(y), a + \rho(x, M(y)))\,d\nu(y)$. -/
noncomputable def posMatrixKilledOp (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (ψ : (Fin p → ℝ) → ℝ → ℝ) (x : Fin p → ℝ) (a : ℝ) : ℝ :=
  ∫ e, (if 0 < a + posMatrixCocycle x (mat e) then
    ψ (projActRight x (mat e)) (a + posMatrixCocycle x (mat e)) else 0) ∂ν

theorem posMatrixKilledOp_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (ψ : (Fin p → ℝ) → ℝ → ℝ) (x : Fin p → ℝ) (a : ℝ) :
    posMatrixKilledOp ν mat ψ x a =
      ∫ e, (if 0 < a + posMatrixCocycle x (mat e) then
        ψ (projActRight x (mat e)) (a + posMatrixCocycle x (mat e)) else 0) ∂ν := by rfl

/-- Upper Lyapunov exponent $\pi(\nu, M) = \lim_{n \to \infty} n^{-1} \mathbb{E}[\ln |M_{0,n}|]$. -/
noncomputable def posMatrixLyapunovExp (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦
    (n : ℝ)⁻¹ * ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) ∂(iidSeqMeasure ν)

theorem posMatrixLyapunovExp_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ) :
    posMatrixLyapunovExp ν mat = Filter.limUnder Filter.atTop fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) ∂(iidSeqMeasure ν) := by rfl

/-- Uniform expansion set
$\mathcal{E}_\delta = \{A \in \mathcal{S}^+ \mid \forall x \in \Delta_{p-1},\, \rho(x, A) \ge
\delta\}$. -/
def posMatrixExpansionSet (δ : ℝ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {M | IsNonnegMatrix M ∧
    ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      δ ≤ posMatrixCocycle x M}

theorem mem_posMatrixExpansionSet_iff {δ : ℝ} {M : Matrix (Fin p) (Fin p) ℝ} :
    M ∈ posMatrixExpansionSet δ ↔ IsNonnegMatrix M ∧
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
        δ ≤ posMatrixCocycle x M := by rfl

/-- Harmonic potential
$V_{\nu, M}(x, a) = \lim_{n \to \infty} \int_{\mathcal{T}_n(x, a)} S_n(x, a)\,d\mathbb{P}_\nu$. -/
noncomputable def posMatrixHarmonicPotential (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦
    ∫ e in posMatrixSurvivalEvent mat x a n, posMatrixWalk mat x a n e ∂(iidSeqMeasure ν)

theorem posMatrixHarmonicPotential_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) :
    posMatrixHarmonicPotential ν mat x a = Filter.limUnder Filter.atTop fun n : ℕ ↦
      ∫ e in posMatrixSurvivalEvent mat x a n, posMatrixWalk mat x a n e ∂(iidSeqMeasure ν) := by
  rfl

/-- Canonical asymptotic walk variance
$\sigma^2(\nu, M) = \lim_{n \to \infty} n^{-1} \mathbb{E}[S_n(e^{(0)}, 0)^2]$. -/
noncomputable def posMatrixWalkVariance [NeZero p] (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦
    (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat (StdSimplex.single (0 : Fin p)).weights 0 n e) ^ 2
      ∂(iidSeqMeasure ν)

theorem posMatrixWalkVariance_def [NeZero p] (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) :
    posMatrixWalkVariance ν mat = Filter.limUnder Filter.atTop fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∫ e, (posMatrixWalk mat (StdSimplex.single (0 : Fin p)).weights 0 n e) ^ 2
        ∂(iidSeqMeasure ν) := by rfl

/-- Canonical asymptotic walk standard deviation $\sigma(\nu, M) = \sqrt{\sigma^2(\nu, M)}$. -/
noncomputable def posMatrixWalkStdDev [NeZero p] (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Real.sqrt (posMatrixWalkVariance ν mat)

theorem posMatrixWalkStdDev_def [NeZero p] (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) :
    posMatrixWalkStdDev ν mat = Real.sqrt (posMatrixWalkVariance ν mat) := by rfl

private theorem measurable_matProdRange_eval {α : Type*} [MeasurableSpace α]
    {g : ℕ → α → Matrix (Fin p) (Fin p) ℝ} (hg : ∀ k, Measurable (g k)) (n : ℕ) :
    Measurable fun z ↦ matProdRange (fun k ↦ g k z) 0 n := by
  induction n with
  | zero =>
    have h0 : (fun z : α ↦ matProdRange (fun k ↦ g k z) 0 0) = fun _ ↦ 1 :=
      funext fun _ ↦ matProdRange_self _ 0
    rw [h0]; exact measurable_const
  | succ n ih =>
    have hsucc : (fun z : α ↦ matProdRange (fun k ↦ g k z) 0 (n + 1)) =
        fun z ↦ matProdRange (fun k ↦ g k z) 0 n * g n z :=
      funext fun _ ↦ matProdRange_succ_right _ (Nat.zero_le n)
    rw [hsucc]; exact measurable_matrix_mul ih (hg n)

theorem measurable_posMatrixWalk_uncurry {mat : E → Matrix (Fin p) (Fin p) ℝ}
    (hmat : Measurable mat) (n : ℕ) :
    Measurable (fun q : ((Fin p → ℝ) × ℝ) × (ℕ → E) ↦ posMatrixWalk mat q.1.1 q.1.2 n q.2) := by
  let Z := ((Fin p → ℝ) × ℝ) × (ℕ → E)
  have hx : ∀ i : Fin p, Measurable fun q : Z ↦ q.1.1 i := fun i ↦
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have ha : Measurable fun q : Z ↦ q.1.2 := measurable_snd.comp measurable_fst
  have hM : Measurable fun q : Z ↦ matProdRange (fun k ↦ mat (q.2 k)) 0 n :=
    measurable_matProdRange_eval
      (fun k ↦ hmat.comp ((measurable_pi_apply k).comp measurable_snd)) n
  have hnrm : Measurable fun q : Z ↦
      vecL1Norm (q.1.1 ᵥ* matProdRange (fun k ↦ mat (q.2 k)) 0 n) := by
    have hEq : (fun q : Z ↦ vecL1Norm (q.1.1 ᵥ* matProdRange (fun k ↦ mat (q.2 k)) 0 n)) =
        fun q ↦ ∑ j : Fin p, |∑ i : Fin p, q.1.1 i * matProdRange (fun k ↦ mat (q.2 k)) 0 n i j| :=
      by ext q; simp [vecL1Norm_def, Matrix.vecMul, dotProduct]
    rw [hEq]
    exact Finset.measurable_sum _ fun j _ ↦ continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ (hx i).mul (hM.eval_matrix (i := i) (j := j)))
  unfold posMatrixWalk
  exact ha.add (Real.measurable_log.comp hnrm)

theorem measurable_posMatrixWalk {mat : E → Matrix (Fin p) (Fin p) ℝ}
    (hmat : Measurable mat) (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    Measurable (posMatrixWalk mat x a n) :=
  (measurable_posMatrixWalk_uncurry hmat n).comp
    ((measurable_const (a := (x, a))).prodMk measurable_id)

theorem measurableSet_posMatrixSurvivalEvent_uncurry {mat : E → Matrix (Fin p) (Fin p) ℝ}
    (hmat : Measurable mat) (n : ℕ) :
    MeasurableSet {q : ((Fin p → ℝ) × ℝ) × (ℕ → E) |
      q.2 ∈ posMatrixSurvivalEvent mat q.1.1 q.1.2 n} := by
  have hEq : {q : ((Fin p → ℝ) × ℝ) × (ℕ → E) |
      q.2 ∈ posMatrixSurvivalEvent mat q.1.1 q.1.2 n} =
      ⋂ k ∈ Finset.Icc 1 n,
        {q : ((Fin p → ℝ) × ℝ) × (ℕ → E) | 0 < posMatrixWalk mat q.1.1 q.1.2 k q.2} := by
    ext q; simp [mem_posMatrixSurvivalEvent_iff, Finset.mem_Icc]
  rw [hEq]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_Ioi.preimage (measurable_posMatrixWalk_uncurry hmat k)

theorem measurableSet_posMatrixSurvivalEvent {mat : E → Matrix (Fin p) (Fin p) ℝ}
    (hmat : Measurable mat) (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    MeasurableSet (posMatrixSurvivalEvent mat x a n) :=
  (measurableSet_posMatrixSurvivalEvent_uncurry hmat n).preimage
    ((measurable_const (a := (x, a))).prodMk measurable_id)

/-- Unconditional Borel measurability of the uncurried harmonic potential
$(x, a) \mapsto V_{\nu, M}(x, a)$ under measurability of $M$ alone. -/
theorem measurable_uncurry_posMatrixHarmonicPotential (ν : Measure E) [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) :
    Measurable (Function.uncurry (posMatrixHarmonicPotential ν mat)) := by
  have hstep : ∀ n : ℕ, StronglyMeasurable fun q : (Fin p → ℝ) × ℝ ↦
      ∫ e in posMatrixSurvivalEvent mat q.1 q.2 n,
        posMatrixWalk mat q.1 q.2 n e ∂(iidSeqMeasure ν) := by
    intro n
    let S : Set (((Fin p → ℝ) × ℝ) × (ℕ → E)) :=
      {r | r.2 ∈ posMatrixSurvivalEvent mat r.1.1 r.1.2 n}
    have hS : MeasurableSet S := measurableSet_posMatrixSurvivalEvent_uncurry hmat n
    have hind : StronglyMeasurable
        (S.indicator fun r : ((Fin p → ℝ) × ℝ) × (ℕ → E) ↦ posMatrixWalk mat r.1.1 r.1.2 n r.2) :=
      (measurable_posMatrixWalk_uncurry hmat n).stronglyMeasurable.indicator hS
    have hEq : (fun q : (Fin p → ℝ) × ℝ ↦
        ∫ e in posMatrixSurvivalEvent mat q.1 q.2 n,
          posMatrixWalk mat q.1 q.2 n e ∂(iidSeqMeasure ν)) =
        fun q : (Fin p → ℝ) × ℝ ↦
          ∫ e, S.indicator (fun r ↦ posMatrixWalk mat r.1.1 r.1.2 n r.2) (q, e)
            ∂(iidSeqMeasure ν) := by
      ext q
      rw [← integral_indicator (measurableSet_posMatrixSurvivalEvent hmat q.1 q.2 n)]
      congr 1
    rw [hEq]
    exact hind.integral_prod_right'
  have hfn : Function.uncurry (posMatrixHarmonicPotential ν mat) =
      fun q : (Fin p → ℝ) × ℝ ↦ Filter.limUnder Filter.atTop fun n : ℕ ↦
        ∫ e in posMatrixSurvivalEvent mat q.1 q.2 n,
          posMatrixWalk mat q.1 q.2 n e ∂(iidSeqMeasure ν) := by
    ext ⟨x, a⟩; rfl
  rw [hfn]
  exact (StronglyMeasurable.limUnder hstep).measurable

/-- Hypothesis (H1): $\delta > 0$ and $\int_E |\ln \mathfrak{n}(M(y))|^{2 + \delta}\,d\nu(y) <
\infty$. -/
def HasPosMatrixLogMoment [NeZero p] (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (δ : ℝ) : Prop :=
  0 < δ ∧ Integrable (fun e ↦ |Real.log (matScaleNorm (mat e))| ^ (2 + δ)) ν

/-- Hypothesis (H2) (strong irreducibility): no affine subspace $\mathcal{A} \subseteq \mathbb{R}^p$
has $\mathcal{A} \cap (\mathbb{R}_+^p \setminus \{0\})$ nonempty, $\mathcal{A} \cap \mathbb{R}_+^p$
bounded, and $\mathcal{A} \cap \mathbb{R}_+^p$ invariant under $x \mapsto x M(y)$ for $\nu$-a.e.
$y$. -/
def IsStronglyIrreduciblePosMatrixLaw (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ¬ ∃ A : AffineSubspace ℝ (Fin p → ℝ),
    ((A : Set (Fin p → ℝ)) ∩ {x | (∀ i, 0 ≤ x i) ∧ x ≠ 0}).Nonempty ∧
    Bornology.IsBounded ((A : Set (Fin p → ℝ)) ∩ {x | ∀ i, 0 ≤ x i}) ∧
    ∀ᵐ e ∂ν, ∀ x ∈ A, (∀ i, 0 ≤ x i) → x ᵥ* mat e ∈ A

/-- Hypothesis (H3): $0 < \delta \le 1$ and $M(y) \in \mathcal{S}^+(\delta^{-1})$ for $\nu$-a.e.
$y$. -/
def IsUniformlyBoundedPosMatrixLaw (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∀ᵐ e ∂ν, IsBoundedPositiveMatrix δ⁻¹ (mat e)

/-- Hypothesis (H4) (criticality): $\ln |M_{0,n}|$ is integrable at every step and
$n^{-1} \mathbb{E}[\ln |M_{0,n}|] \to 0$. -/
def IsCriticalPosMatrixLaw (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ n, Integrable (fun e ↦ Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)))
    (iidSeqMeasure ν)) ∧
  Tendsto
    (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) ∂(iidSeqMeasure ν))
    atTop (𝓝 0)

/-- Hypothesis (H5): $\delta > 0$ and $\nu_{\mathbb{R}}(\{y \mid M(y) \in \mathcal{E}_\delta\}) >
0$. -/
def HasUniformPosMatrixExpansion (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (δ : ℝ) : Prop :=
  0 < δ ∧ 0 < ν.real {e | mat e ∈ posMatrixExpansionSet δ}

/-- Conjunction of hypotheses (H1)–(H5) characterizing a critical strongly irreducible
positive-matrix random walk with parameter $\delta$. -/
def IsCriticalStronglyIrreduciblePosMatrixWalk [NeZero p] (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (δ : ℝ) : Prop :=
  HasPosMatrixLogMoment ν mat δ ∧ IsStronglyIrreduciblePosMatrixLaw ν mat ∧
    IsUniformlyBoundedPosMatrixLaw ν mat δ ∧ IsCriticalPosMatrixLaw ν mat ∧
    HasUniformPosMatrixExpansion ν mat δ

theorem hasPosMatrixLogMoment_iff [NeZero p] {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ} :
    HasPosMatrixLogMoment ν mat δ ↔
      0 < δ ∧ Integrable (fun e ↦ |Real.log (matScaleNorm (mat e))| ^ (2 + δ)) ν := by rfl

theorem isStronglyIrreduciblePosMatrixLaw_iff {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} :
    IsStronglyIrreduciblePosMatrixLaw ν mat ↔
      ¬ ∃ A : AffineSubspace ℝ (Fin p → ℝ),
        ((A : Set (Fin p → ℝ)) ∩ {x | (∀ i, 0 ≤ x i) ∧ x ≠ 0}).Nonempty ∧
        Bornology.IsBounded ((A : Set (Fin p → ℝ)) ∩ {x | ∀ i, 0 ≤ x i}) ∧
        ∀ᵐ e ∂ν, ∀ x ∈ A, (∀ i, 0 ≤ x i) → x ᵥ* mat e ∈ A := by rfl

theorem isUniformlyBoundedPosMatrixLaw_iff {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ} :
    IsUniformlyBoundedPosMatrixLaw ν mat δ ↔
      0 < δ ∧ δ ≤ 1 ∧ ∀ᵐ e ∂ν, IsBoundedPositiveMatrix δ⁻¹ (mat e) := by rfl

theorem isCriticalPosMatrixLaw_iff {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} :
    IsCriticalPosMatrixLaw ν mat ↔
      (∀ n, Integrable (fun e ↦ Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)))
        (iidSeqMeasure ν)) ∧
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) ∂(iidSeqMeasure ν))
        atTop (𝓝 0) := by rfl

theorem hasUniformPosMatrixExpansion_iff {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ} :
    HasUniformPosMatrixExpansion ν mat δ ↔
      0 < δ ∧ 0 < ν.real {e | mat e ∈ posMatrixExpansionSet δ} := by rfl

theorem isCriticalStronglyIrreduciblePosMatrixWalk_iff [NeZero p] {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ} :
    IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ ↔
      HasPosMatrixLogMoment ν mat δ ∧ IsStronglyIrreduciblePosMatrixLaw ν mat ∧
        IsUniformlyBoundedPosMatrixLaw ν mat δ ∧ IsCriticalPosMatrixLaw ν mat ∧
        HasUniformPosMatrixExpansion ν mat δ := by rfl

/-- Project the log-scale moment hypothesis (H1) from a critical strongly irreducible
positive-matrix walk. -/
theorem IsCriticalStronglyIrreduciblePosMatrixWalk.hasPosMatrixLogMoment [NeZero p]
    {ν : Measure E} {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (h : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    HasPosMatrixLogMoment ν mat δ := h.1

/-- Project the strong irreducibility hypothesis (H2) from a critical strongly irreducible
positive-matrix walk. -/
theorem IsCriticalStronglyIrreduciblePosMatrixWalk.isStronglyIrreducible [NeZero p]
    {ν : Measure E} {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (h : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    IsStronglyIrreduciblePosMatrixLaw ν mat := h.2.1

/-- Project the uniformly bounded positive entry ratio hypothesis (H3) from a critical strongly
irreducible positive-matrix walk. -/
theorem IsCriticalStronglyIrreduciblePosMatrixWalk.isUniformlyBounded [NeZero p]
    {ν : Measure E} {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (h : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    IsUniformlyBoundedPosMatrixLaw ν mat δ := h.2.2.1

/-- Project the zero upper Lyapunov exponent hypothesis (H4) from a critical strongly irreducible
positive-matrix walk. -/
theorem IsCriticalStronglyIrreduciblePosMatrixWalk.isCritical [NeZero p]
    {ν : Measure E} {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (h : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    IsCriticalPosMatrixLaw ν mat := h.2.2.2.1

/-- Project the uniform positive step hypothesis (H5) from a critical strongly irreducible
positive-matrix walk. -/
theorem IsCriticalStronglyIrreduciblePosMatrixWalk.hasUniformExpansion [NeZero p]
    {ν : Measure E} {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (h : IsCriticalStronglyIrreduciblePosMatrixWalk ν mat δ) :
    HasUniformPosMatrixExpansion ν mat δ := h.2.2.2.2

theorem IsCriticalPosMatrixLaw.posMatrixLyapunovExp_eq_zero {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (h : IsCriticalPosMatrixLaw ν mat) :
    posMatrixLyapunovExp ν mat = 0 := h.2.limUnder_eq

end WalkAndHypotheses

end PaperLib.ProbabilityTheory
