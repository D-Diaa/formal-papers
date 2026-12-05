module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Geometry.RealAlgebraic.SignStrata
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.CramerExtreme
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Gomory Mixed-Integer Cuts and Stage-1/Stage-2 Cut Polynomials

This module develops Gomory mixed-integer (GMI) cutting planes, their Stage-1 hyperplane
arrangement in dual multiplier space, degree-2 piecewise polynomial representations on arrangement
cells, and simultaneous `K`-cut polynomial lifts:

- **GMI cut coefficients and validity**: fractional-form (`Optimization.gmiFracCoeff`,
  `Optimization.gmiCutFracCoeffs`, `Optimization.gmiCutFracRhs`), cleared-denominator
  (`Optimization.gmiClearedCoeff`, `Optimization.gmiClearedRhs`, `Optimization.gmiCutCoeffs`,
  `Optimization.gmiCutRhs`), halfspace `≤`-form (`Optimization.gmiCutLeCoeffs`,
  `Optimization.gmiCutLeRhs`), mixed-integer continuous coefficients
  (`Optimization.gmiMixedContCoeff`, `Optimization.gmiMixedClearedContCoeff`), equivalence after
  clearing `(1 - f₀) > 0`, global bounds `0 ≤ gmiClearedCoeff f₀ fᵢ ≤ gmiClearedRhs f₀ ≤ 1 / 4`,
  mixed-integer and pure-integer cut validity (`Optimization.gmiMixedCut_valid_of_eq`,
  `Optimization.gmiCut_valid_of_eq`), and slack-eliminated GMI cuts for integer inequality systems
  `A x ≤ b` (`Optimization.gmiSlackCutLeCoeffs`, `Optimization.gmiSlackCutLeRhs`,
  `Optimization.gmiCutSlack_valid_of_le`).
- **GMI hyperplane arrangement and degree-2 cell polynomials**: affine hyperplane polynomials
  (`Optimization.affinePoly`), the Stage-1 GMI hyperplane list (`Optimization.gmiHyperplanesList`,
  `Optimization.gmiHyperplanes`) with degree `≤ 1` and count
  `≤ 8 * (n + 1) * (⌈U⌉₊ + 1) ^ 2 * (⌈Matrix.maxColL1Norm A⌉₊ + 1) * (⌈Matrix.vecL1Norm b⌉₊ + 1)`
  (reusing `Matrix.vecL1Norm`, `Matrix.colL1Norm`, and `Matrix.maxColL1Norm`), sign-pattern
  invariance of floors and `fᵢ ≤ f₀` (`Optimization.gmi_floors_and_cmp_eq_of_signVector_eq`),
  degree-2 cell polynomials and packed substitution (`Optimization.packCutPolys`,
  `Optimization.gmiCellPolys`, `Optimization.gmiCutLeCellPolys`, `Optimization.gmiCutLeSubst`), and
  degree-`2d` pullback (`Optimization.totalDegree_bind₁_gmiCellPolys_le`).
- **Simultaneous multi-cut GMI lifts and witness**: simultaneous `K`-cut coordinate packing
  (`Optimization.simPackEquiv`, `Optimization.simPack`, `Optimization.simUnpack`), lifted
  hyperplanes (`Optimization.simGmiHyperplanes`) of degree `≤ 1`, degree-2 simultaneous cell
  substitutions (`Optimization.simGmiCellPolys`, `Optimization.simGmiCutLeSubst`) with degree-`2d`
  pullback (`Optimization.totalDegree_bind₁_simGmi_le`), and a concrete LP-vertex separation
  witness on `Fin 2` (`Optimization.gmiCut_separates_fin_two`).

The true sequential multi-cut GMI extension incorporating continuous slack variables is developed in
`PaperLib.Optimization.IntegerProgramming.SequentialGmi`.

## Main declarations

- `Optimization.gmiFracCoeff`, `Optimization.gmiClearedCoeff`, `Optimization.gmiClearedRhs`,
  `Optimization.gmiMixedContCoeff`, `Optimization.gmiMixedClearedContCoeff`,
  `Optimization.gmiCutFracCoeffs`, `Optimization.gmiCutFracRhs`,
  `Optimization.gmiCutCoeffs`, `Optimization.gmiCutRhs`,
  `Optimization.gmiCutLeCoeffs`, `Optimization.gmiCutLeRhs`,
  `Optimization.gmiMixedCut_valid_of_eq`, `Optimization.gmiCut_valid_of_eq`,
  `Optimization.gmiSlackCutLeCoeffs`, `Optimization.gmiSlackCutLeRhs`,
  `Optimization.gmiCutSlack_valid_of_le`: GMI cut formulas, clearing, and validity.
- `Optimization.abs_dotProduct_le_mul_vecL1Norm`, `Optimization.affinePoly`,
  `Optimization.gmiHyperplanesList`, `Optimization.gmiHyperplanes`,
  `Optimization.gmiHyperplanes_length_le`, `Optimization.gmi_floors_and_cmp_eq_of_signVector_eq`,
  `Optimization.packCutPolys`, `Optimization.gmiCellPolys`, `Optimization.gmiCutLeCellPolys`,
  `Optimization.gmiCutLeSubst`, `Optimization.gmiCellPolys_eval_eq_of_sign_eq`,
  `Optimization.gmiCutLeSubst_eval_eq_of_sign_eq`,
  `Optimization.totalDegree_bind₁_gmiCellPolys_le`: Stage-1 hyperplanes and degree-`2d` pullback.
- `Optimization.simPackEquiv`, `Optimization.simPack`, `Optimization.simUnpack`,
  `Optimization.simGmiHyperplanes`, `Optimization.simGmiCellPolys`,
  `Optimization.simGmiCutLeSubst`, `Optimization.simGmiCutLeSubst_eval_eq_of_sign_eq`,
  `Optimization.totalDegree_bind₁_simGmi_le`: simultaneous `K`-cut GMI lifts.
- `Optimization.gmiCut_separates_fin_two`: concrete `Fin 2` separation witness.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Optimization

open PaperLib.Matrix (vecL1Norm vecL1Norm_def vecL1Norm_nonneg)

/-! ### Gomory Mixed-Integer (GMI) Cut Coefficients and Validity -/

section GmiScalar

/-- The fractional-form Gomory mixed-integer (GMI) coefficient on an integer variable with
column fractional part `fᵢ` and RHS fractional part `f₀`. -/
noncomputable def gmiFracCoeff (f₀ fᵢ : ℝ) : ℝ :=
  if fᵢ ≤ f₀ then fᵢ else f₀ * (1 - fᵢ) / (1 - f₀)

lemma gmiFracCoeff_def (f₀ fᵢ : ℝ) :
    gmiFracCoeff f₀ fᵢ = if fᵢ ≤ f₀ then fᵢ else f₀ * (1 - fᵢ) / (1 - f₀) := rfl

@[simp] lemma gmiFracCoeff_of_le {f₀ fᵢ : ℝ} (h : fᵢ ≤ f₀) : gmiFracCoeff f₀ fᵢ = fᵢ :=
  ite_eq_left h

@[simp] lemma gmiFracCoeff_of_gt {f₀ fᵢ : ℝ} (h : f₀ < fᵢ) :
    gmiFracCoeff f₀ fᵢ = f₀ * (1 - fᵢ) / (1 - f₀) := ite_eq_right (not_le_of_gt h)

/-- The cleared-denominator GMI coefficient `(1 - f₀) * gmiFracCoeff f₀ fᵢ`, which avoids
division by `1 - f₀` and yields a quadratic polynomial on each arrangement cell. -/
noncomputable def gmiClearedCoeff (f₀ fᵢ : ℝ) : ℝ :=
  if fᵢ ≤ f₀ then fᵢ * (1 - f₀) else f₀ * (1 - fᵢ)

lemma gmiClearedCoeff_def (f₀ fᵢ : ℝ) :
    gmiClearedCoeff f₀ fᵢ = if fᵢ ≤ f₀ then fᵢ * (1 - f₀) else f₀ * (1 - fᵢ) := rfl

@[simp] lemma gmiClearedCoeff_of_le {f₀ fᵢ : ℝ} (h : fᵢ ≤ f₀) :
    gmiClearedCoeff f₀ fᵢ = fᵢ * (1 - f₀) := ite_eq_left h

@[simp] lemma gmiClearedCoeff_of_gt {f₀ fᵢ : ℝ} (h : f₀ < fᵢ) :
    gmiClearedCoeff f₀ fᵢ = f₀ * (1 - fᵢ) := ite_eq_right (not_le_of_gt h)

/-- The cleared-denominator GMI right-hand side `f₀ * (1 - f₀)`. -/
def gmiClearedRhs (f₀ : ℝ) : ℝ := f₀ * (1 - f₀)

lemma gmiClearedRhs_def (f₀ : ℝ) : gmiClearedRhs f₀ = f₀ * (1 - f₀) := rfl

@[simp] lemma gmiClearedRhs_zero : gmiClearedRhs 0 = 0 := by simp [gmiClearedRhs_def]

@[simp] lemma gmiClearedRhs_one : gmiClearedRhs 1 = 0 := by simp [gmiClearedRhs_def]

/-- The fractional-form GMI coefficient on a continuous variable with row combination `aᵢ`
and RHS fractional part `f₀`. -/
noncomputable def gmiMixedContCoeff (f₀ aᵢ : ℝ) : ℝ :=
  if 0 ≤ aᵢ then aᵢ else -(f₀ / (1 - f₀)) * aᵢ

lemma gmiMixedContCoeff_def (f₀ aᵢ : ℝ) :
    gmiMixedContCoeff f₀ aᵢ = if 0 ≤ aᵢ then aᵢ else -(f₀ / (1 - f₀)) * aᵢ := rfl

@[simp] lemma gmiMixedContCoeff_of_nonneg {f₀ aᵢ : ℝ} (h : 0 ≤ aᵢ) :
    gmiMixedContCoeff f₀ aᵢ = aᵢ := ite_eq_left h

@[simp] lemma gmiMixedContCoeff_of_neg {f₀ aᵢ : ℝ} (h : aᵢ < 0) :
    gmiMixedContCoeff f₀ aᵢ = -(f₀ / (1 - f₀)) * aᵢ := ite_eq_right (not_le_of_gt h)

/-- The cleared-denominator GMI coefficient on a continuous variable with row combination `aᵢ`
and RHS fractional part `f₀`. -/
noncomputable def gmiMixedClearedContCoeff (f₀ aᵢ : ℝ) : ℝ :=
  if 0 ≤ aᵢ then (1 - f₀) * aᵢ else -f₀ * aᵢ

lemma gmiMixedClearedContCoeff_def (f₀ aᵢ : ℝ) :
    gmiMixedClearedContCoeff f₀ aᵢ = if 0 ≤ aᵢ then (1 - f₀) * aᵢ else -f₀ * aᵢ := rfl

@[simp] lemma gmiMixedClearedContCoeff_of_nonneg {f₀ aᵢ : ℝ} (h : 0 ≤ aᵢ) :
    gmiMixedClearedContCoeff f₀ aᵢ = (1 - f₀) * aᵢ := ite_eq_left h

@[simp] lemma gmiMixedClearedContCoeff_of_neg {f₀ aᵢ : ℝ} (h : aᵢ < 0) :
    gmiMixedClearedContCoeff f₀ aᵢ = -f₀ * aᵢ := ite_eq_right (not_le_of_gt h)

/-- Clearing the positive denominator `1 - f₀` turns `gmiFracCoeff` into `gmiClearedCoeff`. -/
lemma one_sub_mul_gmiFracCoeff {f₀ fᵢ : ℝ} (hf₀ : f₀ ≠ 1) :
    (1 - f₀) * gmiFracCoeff f₀ fᵢ = gmiClearedCoeff f₀ fᵢ := by
  have hne : 1 - f₀ ≠ 0 := sub_ne_zero.mpr hf₀.symm
  by_cases h : fᵢ ≤ f₀
  · simp [h, mul_comm]
  · simp [gmiFracCoeff_of_gt (lt_of_not_ge h), gmiClearedCoeff_of_gt (lt_of_not_ge h)]
    field_simp [hne]

/-- Clearing the positive denominator `1 - f₀` turns `gmiMixedContCoeff` into
`gmiMixedClearedContCoeff`. -/
lemma one_sub_mul_gmiMixedContCoeff {f₀ aᵢ : ℝ} (hf₀ : f₀ ≠ 1) :
    (1 - f₀) * gmiMixedContCoeff f₀ aᵢ = gmiMixedClearedContCoeff f₀ aᵢ := by
  have hne : 1 - f₀ ≠ 0 := sub_ne_zero.mpr hf₀.symm
  by_cases h : 0 ≤ aᵢ
  · simp [h]
  · simp [gmiMixedContCoeff_of_neg (lt_of_not_ge h),
      gmiMixedClearedContCoeff_of_neg (lt_of_not_ge h)]
    field_simp [hne]

/-- Nonnegativity of `gmiClearedCoeff` on `[0, 1] × [0, 1]`. -/
lemma gmiClearedCoeff_nonneg {f₀ fᵢ : ℝ} (hf₀0 : 0 ≤ f₀) (hf₀1 : f₀ ≤ 1)
    (hfᵢ0 : 0 ≤ fᵢ) (hfᵢ1 : fᵢ ≤ 1) : 0 ≤ gmiClearedCoeff f₀ fᵢ := by
  by_cases h : fᵢ ≤ f₀
  · simp only [gmiClearedCoeff_of_le h]; exact mul_nonneg hfᵢ0 (sub_nonneg.mpr hf₀1)
  · simp only [gmiClearedCoeff_of_gt (lt_of_not_ge h)]; exact mul_nonneg hf₀0 (sub_nonneg.mpr hfᵢ1)

/-- `gmiClearedCoeff f₀ fᵢ ≤ gmiClearedRhs f₀` for `f₀ ∈ [0, 1]`. -/
lemma gmiClearedCoeff_le_gmiClearedRhs {f₀ : ℝ} (hf₀0 : 0 ≤ f₀) (hf₀1 : f₀ ≤ 1) (fᵢ : ℝ) :
    gmiClearedCoeff f₀ fᵢ ≤ gmiClearedRhs f₀ := by
  rw [gmiClearedRhs_def]
  by_cases h : fᵢ ≤ f₀
  · simp only [gmiClearedCoeff_of_le h]; exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hf₀1)
  · simp only [gmiClearedCoeff_of_gt (lt_of_not_ge h)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_of_not_ge h) 1) hf₀0

/-- `gmiClearedRhs f₀` satisfies `0 ≤ gmiClearedRhs f₀ ≤ 1 / 4` on `[0, 1]`. -/
lemma gmiClearedRhs_nonneg_and_le {f₀ : ℝ} (hf₀0 : 0 ≤ f₀) (hf₀1 : f₀ ≤ 1) :
    0 ≤ gmiClearedRhs f₀ ∧ gmiClearedRhs f₀ ≤ 1 / 4 := by
  rw [gmiClearedRhs_def]; refine ⟨mul_nonneg hf₀0 (sub_nonneg.mpr hf₀1), ?_⟩
  nlinarith [sq_nonneg (f₀ - 1 / 2)]

/-- `gmiClearedCoeff f₀ fᵢ` lies in `[0, 1 / 4]` on `[0, 1] × [0, 1]`. -/
lemma gmiClearedCoeff_nonneg_and_le {f₀ fᵢ : ℝ} (hf₀0 : 0 ≤ f₀) (hf₀1 : f₀ ≤ 1)
    (hfᵢ0 : 0 ≤ fᵢ) (hfᵢ1 : fᵢ ≤ 1) :
    0 ≤ gmiClearedCoeff f₀ fᵢ ∧ gmiClearedCoeff f₀ fᵢ ≤ 1 / 4 :=
  ⟨gmiClearedCoeff_nonneg hf₀0 hf₀1 hfᵢ0 hfᵢ1,
    (gmiClearedCoeff_le_gmiClearedRhs hf₀0 hf₀1 fᵢ).trans
      (gmiClearedRhs_nonneg_and_le hf₀0 hf₀1).2⟩

/-- Nonnegativity of `gmiMixedClearedContCoeff` for `f₀ ∈ [0, 1]`. -/
lemma gmiMixedClearedContCoeff_nonneg {f₀ : ℝ} (hf₀0 : 0 ≤ f₀) (hf₀1 : f₀ ≤ 1) (aᵢ : ℝ) :
    0 ≤ gmiMixedClearedContCoeff f₀ aᵢ := by
  by_cases h : 0 ≤ aᵢ
  · simp only [gmiMixedClearedContCoeff_of_nonneg h]; exact mul_nonneg (sub_nonneg.mpr hf₀1) h
  · simp only [gmiMixedClearedContCoeff_of_neg (lt_of_not_ge h)]; nlinarith [lt_of_not_ge h]

/-- Magnitude bound `gmiMixedClearedContCoeff f₀ aᵢ ≤ |aᵢ|` for `f₀ ∈ [0, 1]`. -/
lemma gmiMixedClearedContCoeff_le_abs {f₀ : ℝ} (hf₀0 : 0 ≤ f₀) (hf₀1 : f₀ ≤ 1) (aᵢ : ℝ) :
    gmiMixedClearedContCoeff f₀ aᵢ ≤ |aᵢ| := by
  by_cases h : 0 ≤ aᵢ
  · simp only [gmiMixedClearedContCoeff_of_nonneg h, abs_of_nonneg h]
    exact mul_le_of_le_one_left h (by linarith)
  · have ha : aᵢ < 0 := lt_of_not_ge h
    simp only [gmiMixedClearedContCoeff_of_neg ha, abs_of_neg ha]; nlinarith

end GmiScalar

section GmiVector

section CoeffDefs

variable {m n : Type*} [Fintype m]

/-- Fractional-form pure-integer GMI cut coefficients for `A x = b` with multiplier `u`. -/
noncomputable def gmiCutFracCoeffs (A : Matrix m n ℝ) (b u : m → ℝ) : n → ℝ :=
  fun i ↦ gmiFracCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i))

lemma gmiCutFracCoeffs_def (A : Matrix m n ℝ) (b u : m → ℝ) :
    gmiCutFracCoeffs A b u =
      fun i ↦ gmiFracCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i)) := rfl

@[simp, grind =] lemma gmiCutFracCoeffs_apply (A : Matrix m n ℝ) (b u : m → ℝ) (i : n) :
    gmiCutFracCoeffs A b u i = gmiFracCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i)) := rfl

/-- Fractional-form GMI cut right-hand side `Int.fract (u ⬝ᵥ b)`. -/
noncomputable def gmiCutFracRhs (b u : m → ℝ) : ℝ := Int.fract (u ⬝ᵥ b)

lemma gmiCutFracRhs_def (b u : m → ℝ) : gmiCutFracRhs b u = Int.fract (u ⬝ᵥ b) := rfl

/-- Cleared-denominator GMI cut coefficients `(1 - f₀) * gmiCutFracCoeffs A b u`. -/
noncomputable def gmiCutCoeffs (A : Matrix m n ℝ) (b u : m → ℝ) : n → ℝ :=
  fun i ↦ gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i))

lemma gmiCutCoeffs_def (A : Matrix m n ℝ) (b u : m → ℝ) :
    gmiCutCoeffs A b u =
      fun i ↦ gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i)) := rfl

@[simp, grind =] lemma gmiCutCoeffs_apply (A : Matrix m n ℝ) (b u : m → ℝ) (i : n) :
    gmiCutCoeffs A b u i = gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i)) := rfl

/-- Cleared-denominator GMI cut right-hand side `f₀ * (1 - f₀)`. -/
noncomputable def gmiCutRhs (b u : m → ℝ) : ℝ := gmiClearedRhs (Int.fract (u ⬝ᵥ b))

lemma gmiCutRhs_def (b u : m → ℝ) : gmiCutRhs b u = gmiClearedRhs (Int.fract (u ⬝ᵥ b)) := rfl

/-- Halfspace `≤`-form cleared GMI cut coefficients `-gmiCutCoeffs A b u`. -/
noncomputable def gmiCutLeCoeffs (A : Matrix m n ℝ) (b u : m → ℝ) : n → ℝ := -gmiCutCoeffs A b u

lemma gmiCutLeCoeffs_def (A : Matrix m n ℝ) (b u : m → ℝ) :
    gmiCutLeCoeffs A b u = -gmiCutCoeffs A b u := rfl

@[simp, grind =] lemma gmiCutLeCoeffs_apply (A : Matrix m n ℝ) (b u : m → ℝ) (i : n) :
    gmiCutLeCoeffs A b u i = -gmiCutCoeffs A b u i := rfl

/-- Halfspace `≤`-form cleared GMI cut right-hand side `-gmiCutRhs b u`. -/
noncomputable def gmiCutLeRhs (b u : m → ℝ) : ℝ := -gmiCutRhs b u

lemma gmiCutLeRhs_def (b u : m → ℝ) : gmiCutLeRhs b u = -gmiCutRhs b u := rfl

/-- Fractional-form mixed-integer GMI cut coefficients for `A x = b` with integer index set `I`. -/
noncomputable def gmiMixedCutFracCoeffs (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (u : m → ℝ) [DecidablePred (· ∈ I)] : n → ℝ :=
  fun i ↦
    if i ∈ I then gmiFracCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i))
    else gmiMixedContCoeff (Int.fract (u ⬝ᵥ b)) (u ⬝ᵥ A.col i)

lemma gmiMixedCutFracCoeffs_def (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (u : m → ℝ) [DecidablePred (· ∈ I)] :
    gmiMixedCutFracCoeffs A b I u = fun i ↦
      if i ∈ I then gmiFracCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i))
      else gmiMixedContCoeff (Int.fract (u ⬝ᵥ b)) (u ⬝ᵥ A.col i) := rfl

@[simp, grind =] lemma gmiMixedCutFracCoeffs_apply (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (u : m → ℝ) [DecidablePred (· ∈ I)] (i : n) :
    gmiMixedCutFracCoeffs A b I u i =
      if i ∈ I then gmiFracCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i))
      else gmiMixedContCoeff (Int.fract (u ⬝ᵥ b)) (u ⬝ᵥ A.col i) := rfl

/-- Cleared-denominator mixed-integer GMI cut coefficients for `A x = b` with integer set `I`. -/
noncomputable def gmiMixedCutCoeffs (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (u : m → ℝ) [DecidablePred (· ∈ I)] : n → ℝ :=
  fun i ↦
    if i ∈ I then gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i))
    else gmiMixedClearedContCoeff (Int.fract (u ⬝ᵥ b)) (u ⬝ᵥ A.col i)

lemma gmiMixedCutCoeffs_def (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (u : m → ℝ) [DecidablePred (· ∈ I)] :
    gmiMixedCutCoeffs A b I u = fun i ↦
      if i ∈ I then gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i))
      else gmiMixedClearedContCoeff (Int.fract (u ⬝ᵥ b)) (u ⬝ᵥ A.col i) := rfl

@[simp, grind =] lemma gmiMixedCutCoeffs_apply (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (u : m → ℝ) [DecidablePred (· ∈ I)] (i : n) :
    gmiMixedCutCoeffs A b I u i =
      if i ∈ I then gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u ⬝ᵥ A.col i))
      else gmiMixedClearedContCoeff (Int.fract (u ⬝ᵥ b)) (u ⬝ᵥ A.col i) := rfl

/-- Coordinate bounds `0 ≤ gmiCutCoeffs A b u i ≤ gmiCutRhs b u ≤ 1 / 4`. -/
lemma gmiCutCoeffs_bounds (A : Matrix m n ℝ) (b u : m → ℝ) (i : n) :
    0 ≤ gmiCutCoeffs A b u i ∧
      gmiCutCoeffs A b u i ≤ gmiCutRhs b u ∧
      gmiCutRhs b u ≤ 1 / 4 := by
  have hf00 : 0 ≤ Int.fract (u ⬝ᵥ b) := Int.fract_nonneg _
  have hf01 : Int.fract (u ⬝ᵥ b) ≤ 1 := (Int.fract_lt_one _).le
  have hfi0 : 0 ≤ Int.fract (u ⬝ᵥ A.col i) := Int.fract_nonneg _
  have hfi1 : Int.fract (u ⬝ᵥ A.col i) ≤ 1 := (Int.fract_lt_one _).le
  exact ⟨gmiClearedCoeff_nonneg hf00 hf01 hfi0 hfi1,
    gmiClearedCoeff_le_gmiClearedRhs hf00 hf01 (Int.fract (u ⬝ᵥ A.col i)),
    (gmiClearedRhs_nonneg_and_le hf00 hf01).2⟩

end CoeffDefs

section Validity

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Equivalence between the fractional-form and cleared-denominator GMI cuts. -/
lemma gmiCut_frac_iff_cleared (A : Matrix m n ℝ) (b u : m → ℝ) (x : n → ℝ) :
    gmiCutFracRhs b u ≤ gmiCutFracCoeffs A b u ⬝ᵥ x ↔
      gmiCutRhs b u ≤ gmiCutCoeffs A b u ⬝ᵥ x := by
  have h1 : 0 < 1 - Int.fract (u ⬝ᵥ b) := sub_pos.mpr (Int.fract_lt_one _)
  rw [← mul_le_mul_iff_right₀ h1]
  have hrhs : (1 - Int.fract (u ⬝ᵥ b)) * gmiCutFracRhs b u = gmiCutRhs b u := by
    rw [gmiCutFracRhs_def, gmiCutRhs_def, gmiClearedRhs_def, mul_comm]
  have hlhs : (1 - Int.fract (u ⬝ᵥ b)) * (gmiCutFracCoeffs A b u ⬝ᵥ x) =
      gmiCutCoeffs A b u ⬝ᵥ x := by
    simp only [dotProduct, Finset.mul_sum, gmiCutFracCoeffs_apply, gmiCutCoeffs_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, one_sub_mul_gmiFracCoeff (Int.fract_lt_one _).ne]
  rw [hrhs, hlhs]

/-- Equivalence between `gmiCutRhs b u ≤ gmiCutCoeffs A b u ⬝ᵥ x` and the `≤` form. -/
lemma gmiCut_cleared_iff_le (A : Matrix m n ℝ) (b u : m → ℝ) (x : n → ℝ) :
    gmiCutRhs b u ≤ gmiCutCoeffs A b u ⬝ᵥ x ↔
      gmiCutLeCoeffs A b u ⬝ᵥ x ≤ gmiCutLeRhs b u := by
  rw [gmiCutLeCoeffs_def, gmiCutLeRhs_def, neg_dotProduct, neg_le_neg_iff]

/-- **Mixed-integer GMI cut validity (cleared and fractional forms).** Every nonnegative
mixed-integer solution `x` to `A *ᵥ x = b` with `x ∈ mixedIntPoints I` satisfies the cleared
mixed-integer GMI cut. -/
theorem gmiMixedCut_valid_of_eq (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (u : m → ℝ) [DecidablePred (· ∈ I)] {x : n → ℝ}
    (hAx : A *ᵥ x = b) (hx0 : 0 ≤ x) (hxint : x ∈ mixedIntPoints I) :
    gmiCutRhs b u ≤ gmiMixedCutCoeffs A b I u ⬝ᵥ x := by
  classical
  rw [mem_mixedIntPoints_iff] at hxint
  set f₀ := Int.fract (u ⬝ᵥ b)
  have hf00 : 0 ≤ f₀ := Int.fract_nonneg _
  have hf01 : f₀ < 1 := Int.fract_lt_one _
  have h1f0 : 0 < 1 - f₀ := sub_pos.mpr hf01
  have hint_ex : ∀ i, ∃ mᵢ : ℤ, (i ∈ I → ∃ z : ℤ, (z : ℝ) = x i) ∧
      (i ∉ I → mᵢ = 0) ∧
      (i ∈ I → mᵢ = if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then ⌊u ⬝ᵥ A.col i⌋
        else ⌊u ⬝ᵥ A.col i⌋ + 1) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨z, hz⟩ := hxint i hi
      exact ⟨if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then ⌊u ⬝ᵥ A.col i⌋ else ⌊u ⬝ᵥ A.col i⌋ + 1,
        fun _ ↦ ⟨z, hz⟩, fun hni ↦ False.elim (hni hi), fun _ ↦ rfl⟩
    · exact ⟨0, fun hi' ↦ False.elim (hi hi'), fun _ ↦ rfl, fun hi' ↦ False.elim (hi hi')⟩
  choose mᵢ hm_int hm_out hm_in using hint_ex
  have hzint : ∀ i, ∃ z : ℤ, (mᵢ i : ℝ) * x i = (z : ℝ) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨z, hz⟩ := hm_int i hi
      exact ⟨mᵢ i * z, by rw [Int.cast_mul, hz]⟩
    · rw [hm_out i hi, Int.cast_zero, zero_mul]
      exact ⟨0, Int.cast_zero.symm⟩
  choose zᵢ hzᵢ using hzint
  let k : ℤ := ⌊u ⬝ᵥ b⌋ - ∑ i : n, zᵢ i
  have hsum_id : ∑ i : n, (u ⬝ᵥ A.col i - (mᵢ i : ℝ)) * x i = (k : ℝ) + f₀ := by
    have hdot : ∑ i : n, (u ⬝ᵥ A.col i) * x i = u ⬝ᵥ b := by
      rw [← hAx, Matrix.dotProduct_mulVec]
      rfl
    simp_rw [sub_mul, Finset.sum_sub_distrib, hdot]
    have hm_sum : ∑ i : n, (mᵢ i : ℝ) * x i = ((∑ i : n, zᵢ i : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hzᵢ i
    rw [hm_sum]
    have hfl : (⌊u ⬝ᵥ b⌋ : ℝ) + f₀ = u ⬝ᵥ b := Int.floor_add_fract (u ⬝ᵥ b)
    simp only [k, Int.cast_sub]
    linarith
  have hterm_pos : ∀ i : n,
      (u ⬝ᵥ A.col i - (mᵢ i : ℝ)) * x i ≤
        (if i ∈ I then
          if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then Int.fract (u ⬝ᵥ A.col i) else 0
        else if 0 ≤ u ⬝ᵥ A.col i then u ⬝ᵥ A.col i else 0) * x i := by
    intro i
    refine mul_le_mul_of_nonneg_right ?_ (hx0 i)
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, hm_in i hi]
      have ha : (⌊u ⬝ᵥ A.col i⌋ : ℝ) + Int.fract (u ⬝ᵥ A.col i) = u ⬝ᵥ A.col i :=
        Int.floor_add_fract _
      by_cases hfi : Int.fract (u ⬝ᵥ A.col i) ≤ f₀
      · rw [ite_eq_left hfi, ite_eq_left hfi]
        linarith
      · rw [ite_eq_right hfi, ite_eq_right hfi]
        push_cast
        linarith [Int.fract_lt_one (u ⬝ᵥ A.col i)]
    · rw [ite_eq_right hi, hm_out i hi, Int.cast_zero, sub_zero]
      split_ifs with h0
      · exact le_rfl
      · exact (lt_of_not_ge h0).le
  have hterm_neg : ∀ i : n,
      ((mᵢ i : ℝ) - u ⬝ᵥ A.col i) * x i ≤
        (if i ∈ I then
          if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then 0 else 1 - Int.fract (u ⬝ᵥ A.col i)
        else if 0 ≤ u ⬝ᵥ A.col i then 0 else -(u ⬝ᵥ A.col i)) * x i := by
    intro i
    refine mul_le_mul_of_nonneg_right ?_ (hx0 i)
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, hm_in i hi]
      have ha : (⌊u ⬝ᵥ A.col i⌋ : ℝ) + Int.fract (u ⬝ᵥ A.col i) = u ⬝ᵥ A.col i :=
        Int.floor_add_fract _
      by_cases hfi : Int.fract (u ⬝ᵥ A.col i) ≤ f₀
      · rw [ite_eq_left hfi, ite_eq_left hfi]
        linarith [Int.fract_nonneg (u ⬝ᵥ A.col i)]
      · rw [ite_eq_right hfi, ite_eq_right hfi]
        push_cast
        linarith
    · rw [ite_eq_right hi, hm_out i hi, Int.cast_zero, zero_sub]
      split_ifs with h0
      · exact neg_nonpos.mpr h0
      · exact le_rfl
  have hcoeff_split : ∀ i : n,
      gmiMixedCutCoeffs A b I u i =
        (1 - f₀) * (if i ∈ I then
          if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then Int.fract (u ⬝ᵥ A.col i) else 0
        else if 0 ≤ u ⬝ᵥ A.col i then u ⬝ᵥ A.col i else 0) +
        f₀ * (if i ∈ I then
          if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then 0 else 1 - Int.fract (u ⬝ᵥ A.col i)
        else if 0 ≤ u ⬝ᵥ A.col i then 0 else -(u ⬝ᵥ A.col i)) := by
    intro i
    rw [gmiMixedCutCoeffs_apply]
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
      by_cases hfi : Int.fract (u ⬝ᵥ A.col i) ≤ f₀
      · rw [gmiClearedCoeff_of_le hfi, ite_eq_left hfi, ite_eq_left hfi]
        ring
      · have hgt : f₀ < Int.fract (u ⬝ᵥ A.col i) := lt_of_not_ge hfi
        rw [gmiClearedCoeff_of_gt hgt, ite_eq_right hfi, ite_eq_right hfi]
        ring
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]
      by_cases h0 : 0 ≤ u ⬝ᵥ A.col i
      · rw [gmiMixedClearedContCoeff_of_nonneg h0, ite_eq_left h0, ite_eq_left h0]
        change (1 - f₀) * (u ⬝ᵥ A.col i) = (1 - f₀) * (u ⬝ᵥ A.col i) + f₀ * 0
        ring
      · have hneg : u ⬝ᵥ A.col i < 0 := lt_of_not_ge h0
        rw [gmiMixedClearedContCoeff_of_neg hneg, ite_eq_right h0, ite_eq_right h0]
        change -f₀ * (u ⬝ᵥ A.col i) = (1 - f₀) * 0 + f₀ * (-(u ⬝ᵥ A.col i))
        ring
  have hcut_decomp :
      gmiMixedCutCoeffs A b I u ⬝ᵥ x =
        (1 - f₀) * ∑ i : n, (if i ∈ I then
          if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then Int.fract (u ⬝ᵥ A.col i) else 0
        else if 0 ≤ u ⬝ᵥ A.col i then u ⬝ᵥ A.col i else 0) * x i +
        f₀ * ∑ i : n, (if i ∈ I then
          if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then 0 else 1 - Int.fract (u ⬝ᵥ A.col i)
        else if 0 ≤ u ⬝ᵥ A.col i then 0 else -(u ⬝ᵥ A.col i)) * x i := by
    rw [dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoeff_split i]
    ring
  have hS1_nonneg : 0 ≤ ∑ i : n, (if i ∈ I then
      if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then Int.fract (u ⬝ᵥ A.col i) else 0
    else if 0 ≤ u ⬝ᵥ A.col i then u ⬝ᵥ A.col i else 0) * x i := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hx0 i)
    split_ifs with hi hfi h0
    · exact Int.fract_nonneg _
    · exact le_rfl
    · exact h0
    · exact le_rfl
  have hS2_nonneg : 0 ≤ ∑ i : n, (if i ∈ I then
      if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then 0 else 1 - Int.fract (u ⬝ᵥ A.col i)
    else if 0 ≤ u ⬝ᵥ A.col i then 0 else -(u ⬝ᵥ A.col i)) * x i := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hx0 i)
    split_ifs with hi hfi h0
    · exact le_rfl
    · exact (sub_pos.mpr (Int.fract_lt_one _)).le
    · exact le_rfl
    · exact (neg_pos.mpr (lt_of_not_ge h0)).le
  rw [gmiCutRhs_def, gmiClearedRhs_def, hcut_decomp]
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsum1 : f₀ ≤ ∑ i : n, (if i ∈ I then
        if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then Int.fract (u ⬝ᵥ A.col i) else 0
      else if 0 ≤ u ⬝ᵥ A.col i then u ⬝ᵥ A.col i else 0) * x i := by
      calc f₀ ≤ (k : ℝ) + f₀ := by linarith
        _ = ∑ i : n, (u ⬝ᵥ A.col i - (mᵢ i : ℝ)) * x i := hsum_id.symm
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm_pos i
    have h1 := mul_le_mul_of_nonneg_left hsum1 h1f0.le
    have h2 : 0 ≤ f₀ * ∑ i : n, (if i ∈ I then
        if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then 0 else 1 - Int.fract (u ⬝ᵥ A.col i)
      else if 0 ≤ u ⬝ᵥ A.col i then 0 else -(u ⬝ᵥ A.col i)) * x i :=
      mul_nonneg hf00 hS2_nonneg
    linarith
  · have hk1 : k + 1 ≤ 0 := Int.lt_iff_add_one_le.mp hk
    have hkR : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast hk1
    have hneg_sum : ∑ i : n, ((mᵢ i : ℝ) - u ⬝ᵥ A.col i) * x i = -((k : ℝ) + f₀) := by
      calc ∑ i : n, ((mᵢ i : ℝ) - u ⬝ᵥ A.col i) * x i
          = -∑ i : n, (u ⬝ᵥ A.col i - (mᵢ i : ℝ)) * x i := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -((k : ℝ) + f₀) := congrArg Neg.neg hsum_id
    have hsum2 : 1 - f₀ ≤ ∑ i : n, (if i ∈ I then
        if Int.fract (u ⬝ᵥ A.col i) ≤ f₀ then 0 else 1 - Int.fract (u ⬝ᵥ A.col i)
      else if 0 ≤ u ⬝ᵥ A.col i then 0 else -(u ⬝ᵥ A.col i)) * x i := by
      calc 1 - f₀ ≤ -((k : ℝ) + f₀) := by linarith
        _ = ∑ i : n, ((mᵢ i : ℝ) - u ⬝ᵥ A.col i) * x i := hneg_sum.symm
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm_neg i
    have h2 := mul_le_mul_of_nonneg_left hsum2 hf00
    have h1 := mul_nonneg h1f0.le hS1_nonneg
    linarith

/-- Fractional-form mixed-integer GMI cut validity. -/
theorem gmiMixedCutFrac_valid_of_eq (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (u : m → ℝ) [DecidablePred (· ∈ I)] {x : n → ℝ}
    (hAx : A *ᵥ x = b) (hx0 : 0 ≤ x) (hxint : x ∈ mixedIntPoints I) :
    gmiCutFracRhs b u ≤ gmiMixedCutFracCoeffs A b I u ⬝ᵥ x := by
  have h1 : 0 < 1 - Int.fract (u ⬝ᵥ b) := sub_pos.mpr (Int.fract_lt_one _)
  rw [← mul_le_mul_iff_right₀ h1]
  have hrhs : (1 - Int.fract (u ⬝ᵥ b)) * gmiCutFracRhs b u = gmiCutRhs b u := by
    rw [gmiCutFracRhs_def, gmiCutRhs_def, gmiClearedRhs_def, mul_comm]
  have hlhs : (1 - Int.fract (u ⬝ᵥ b)) * (gmiMixedCutFracCoeffs A b I u ⬝ᵥ x) =
      gmiMixedCutCoeffs A b I u ⬝ᵥ x := by
    simp only [dotProduct, Finset.mul_sum, gmiMixedCutFracCoeffs_apply, gmiMixedCutCoeffs_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, ← mul_assoc, one_sub_mul_gmiFracCoeff (Int.fract_lt_one _).ne]
    · simp only [hi, ↓reduceIte, ← mul_assoc,
        one_sub_mul_gmiMixedContCoeff (Int.fract_lt_one _).ne]
  rw [hrhs, hlhs]
  exact gmiMixedCut_valid_of_eq A b I u hAx hx0 hxint

/-- **Pure-integer GMI cut validity.** Every nonnegative integer solution `x` to `A *ᵥ x = b`
satisfies the cleared-denominator GMI cut `gmiCutRhs b u ≤ gmiCutCoeffs A b u ⬝ᵥ x` (and hence
both the fractional form and halfspace `≤` form). -/
theorem gmiCut_valid_of_eq (A : Matrix m n ℝ) (b u : m → ℝ) {x : n → ℝ}
    (hAx : A *ᵥ x = b) (hx0 : 0 ≤ x) (hxint : x ∈ intPoints n) :
    gmiCutRhs b u ≤ gmiCutCoeffs A b u ⬝ᵥ x := by
  classical
  have hxmix : x ∈ mixedIntPoints (Set.univ : Set n) := by
    rw [mem_intPoints_iff] at hxint
    rw [mem_mixedIntPoints_iff]
    exact fun i _ ↦ hxint i
  have h := gmiMixedCut_valid_of_eq A b Set.univ u hAx hx0 hxmix
  have heq : gmiMixedCutCoeffs A b Set.univ u = gmiCutCoeffs A b u := by
    ext i
    simp [gmiMixedCutCoeffs_apply, gmiCutCoeffs_apply]
  rwa [heq] at h

/-- Fractional-form pure-integer GMI cut validity. -/
theorem gmiCutFrac_valid_of_eq (A : Matrix m n ℝ) (b u : m → ℝ) {x : n → ℝ}
    (hAx : A *ᵥ x = b) (hx0 : 0 ≤ x) (hxint : x ∈ intPoints n) :
    gmiCutFracRhs b u ≤ gmiCutFracCoeffs A b u ⬝ᵥ x :=
  (gmiCut_frac_iff_cleared A b u x).mpr (gmiCut_valid_of_eq A b u hAx hx0 hxint)

/-- Halfspace `≤`-form pure-integer GMI cut validity. -/
theorem gmiCutLe_valid_of_eq (A : Matrix m n ℝ) (b u : m → ℝ) {x : n → ℝ}
    (hAx : A *ᵥ x = b) (hx0 : 0 ≤ x) (hxint : x ∈ intPoints n) :
    gmiCutLeCoeffs A b u ⬝ᵥ x ≤ gmiCutLeRhs b u :=
  (gmiCut_cleared_iff_le A b u x).mp (gmiCut_valid_of_eq A b u hAx hx0 hxint)

end Validity

end GmiVector

section GmiSlack

section SlackDefs

variable {m n : Type*} [Fintype m]

/-- Cleared GMI slack multiplier vector `γ_r = gmiClearedCoeff (fract (u ⬝ᵥ b)) (fract (u r))`
for the slack variables `s = b - A x` in an integer inequality system `A x ≤ b`. -/
noncomputable def gmiSlackMults (b u : m → ℝ) : m → ℝ :=
  fun r ↦ gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u r))

lemma gmiSlackMults_def (b u : m → ℝ) :
    gmiSlackMults b u = fun r ↦ gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u r)) :=
  rfl

@[simp, grind =]
lemma gmiSlackMults_apply (b u : m → ℝ) (r : m) :
    gmiSlackMults b u r = gmiClearedCoeff (Int.fract (u ⬝ᵥ b)) (Int.fract (u r)) :=
  rfl

/-- Cleared GMI halfspace `≤` cut coefficients after eliminating integer slack variables
`s = b - A x` from `A x ≤ b`. -/
noncomputable def gmiSlackCutLeCoeffs (A : Matrix m n ℝ) (b u : m → ℝ) : n → ℝ :=
  gmiSlackMults b u ᵥ* A - gmiCutCoeffs A b u

lemma gmiSlackCutLeCoeffs_def (A : Matrix m n ℝ) (b u : m → ℝ) :
    gmiSlackCutLeCoeffs A b u = gmiSlackMults b u ᵥ* A - gmiCutCoeffs A b u :=
  rfl

/-- Cleared GMI halfspace `≤` cut right-hand side after eliminating integer slack variables
`s = b - A x` from `A x ≤ b`. -/
noncomputable def gmiSlackCutLeRhs (b u : m → ℝ) : ℝ :=
  gmiSlackMults b u ⬝ᵥ b - gmiCutRhs b u

lemma gmiSlackCutLeRhs_def (b u : m → ℝ) :
    gmiSlackCutLeRhs b u = gmiSlackMults b u ⬝ᵥ b - gmiCutRhs b u :=
  rfl

end SlackDefs

/-- **Slack-form GMI cut validity.** For any integer inequality system `A : Matrix m n ℤ` and
`b : m → ℤ`, every nonnegative integer point `x` with `A_ℝ *ᵥ x ≤ b_ℝ` satisfies the
slack-eliminated GMI inequality `gmiSlackCutLeCoeffs A_ℝ b_ℝ u ⬝ᵥ x ≤ gmiSlackCutLeRhs b_ℝ u`. -/
theorem gmiCutSlack_valid_of_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (u : m → ℝ) {x : n → ℝ}
    (hAx : A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun r ↦ (b r : ℝ)) (hx0 : 0 ≤ x)
    (hxint : x ∈ intPoints n) :
    gmiSlackCutLeCoeffs (A.map (Int.cast : ℤ → ℝ)) (fun r ↦ (b r : ℝ)) u ⬝ᵥ x ≤
      gmiSlackCutLeRhs (fun r ↦ (b r : ℝ)) u := by
  classical
  let Aℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let bℝ : m → ℝ := fun r ↦ (b r : ℝ)
  let s : m → ℝ := bℝ - Aℝ *ᵥ x
  have hs0 : 0 ≤ s := fun r ↦ sub_nonneg.mpr (hAx r)
  rw [mem_intPoints_iff] at hxint
  choose zx hzx using hxint
  have hsint : s ∈ intPoints m := by
    rw [mem_intPoints_iff]
    intro r
    refine ⟨b r - ∑ j : n, A r j * zx j, ?_⟩
    simp only [s, Pi.sub_apply, bℝ, Aℝ, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.cast_sub, Int.cast_sum, Int.cast_mul, hzx]
  let M : Matrix m (n ⊕ m) ℝ := Matrix.of fun r ↦ Sum.elim (Aℝ r) ((1 : Matrix m m ℝ) r)
  let y : n ⊕ m → ℝ := Sum.elim x s
  have hMy : M *ᵥ y = bℝ := by
    ext r
    simp only [M, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr]
    have hsum1 : ∑ i : m, (1 : Matrix m m ℝ) r i * s i = s r := by
      simp [Matrix.one_apply, Finset.sum_ite_eq]
    rw [hsum1]
    simp [s, Matrix.mulVec, dotProduct]
  have hy0 : 0 ≤ y := fun k ↦ by
    cases k with
    | inl j => exact hx0 j
    | inr r => exact hs0 r
  have hyint : y ∈ intPoints (n ⊕ m) := by
    rw [mem_intPoints_iff]
    intro k
    cases k with
    | inl j => exact ⟨zx j, hzx j⟩
    | inr r => exact (mem_intPoints_iff.mp hsint) r
  have hvalid := gmiCut_valid_of_eq M bℝ u hMy hy0 hyint
  have hcol_r : ∀ r : m, M.col (Sum.inr r) = Pi.single r 1 := fun r ↦ by
    ext q
    simp [M, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hdot_y : gmiCutCoeffs M bℝ u ⬝ᵥ y =
      gmiCutCoeffs Aℝ bℝ u ⬝ᵥ x + gmiSlackMults bℝ u ⬝ᵥ s := by
    simp only [dotProduct, Fintype.sum_sum_type, y, Sum.elim_inl, Sum.elim_inr,
      gmiCutCoeffs_apply, gmiSlackMults_apply]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hudot : u ⬝ᵥ M.col (Sum.inr r) = u r := by
      rw [hcol_r r]
      simp [dotProduct, Pi.single_apply]
    change gmiClearedCoeff (Int.fract (u ⬝ᵥ bℝ)) (Int.fract (u ⬝ᵥ M.col (Sum.inr r))) * s r =
      gmiClearedCoeff (Int.fract (u ⬝ᵥ bℝ)) (Int.fract (u r)) * s r
    rw [hudot]
  rw [hdot_y] at hvalid
  have hs_dot : gmiSlackMults bℝ u ⬝ᵥ s =
      gmiSlackMults bℝ u ⬝ᵥ bℝ - (gmiSlackMults bℝ u ᵥ* Aℝ) ⬝ᵥ x := by
    simp only [s, dotProduct_sub, Matrix.dotProduct_mulVec]
  rw [hs_dot] at hvalid
  rw [gmiSlackCutLeCoeffs_def, gmiSlackCutLeRhs_def, sub_dotProduct]
  linarith

end GmiSlack

/-! ### Norms, Affine Polynomials, and Stage-1 GMI Hyperplane Arrangement -/

section NormsAndAffine

/-- Hölder `(ℓ^∞, ℓ¹)` dot-product bound:
if `∀ r, |u r| ≤ U`, then `|u ⬝ᵥ v| ≤ U * vecL1Norm v`. -/
theorem abs_dotProduct_le_mul_vecL1Norm {m : Type*} [Fintype m] {u v : m → ℝ} {U : ℝ}
    (hu : ∀ r, |u r| ≤ U) : |u ⬝ᵥ v| ≤ U * vecL1Norm v := by
  calc |u ⬝ᵥ v| = |∑ r : m, u r * v r| := rfl
    _ ≤ ∑ r : m, |u r * v r| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : m, |u r| * |v r| := Finset.sum_congr rfl fun r _ ↦ abs_mul (u r) (v r)
    _ ≤ ∑ r : m, U * |v r| :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hu r) (abs_nonneg (v r))
    _ = U * vecL1Norm v := by rw [vecL1Norm_def, Finset.mul_sum]

private lemma vecL1Norm_col_eq_colL1Norm {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (i : n) : vecL1Norm (A.col i) = Matrix.colL1Norm A i :=
  Finset.sum_congr rfl fun r _ ↦ (Real.norm_eq_abs (A r i)).symm

private lemma totalDegree_sub_le' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg, ← neg_one_smul R q]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max le_rfl (MvPolynomial.totalDegree_smul_le _ _))

/-- Affine hyperplane polynomial `(∑ r, C (v r) * X r) - C c` in `MvPolynomial (Fin m) ℝ`. -/
noncomputable def affinePoly {m : ℕ} (v : Fin m → ℝ) (c : ℝ) : MvPolynomial (Fin m) ℝ :=
  (∑ r : Fin m, MvPolynomial.C (v r) * MvPolynomial.X r) - MvPolynomial.C c

lemma affinePoly_def {m : ℕ} (v : Fin m → ℝ) (c : ℝ) :
    affinePoly v c =
      (∑ r : Fin m, MvPolynomial.C (v r) * MvPolynomial.X r) - MvPolynomial.C c := rfl

@[simp, grind =] theorem eval_affinePoly {m : ℕ} (v : Fin m → ℝ) (c : ℝ) (u : Fin m → ℝ) :
    MvPolynomial.eval u (affinePoly v c) = u ⬝ᵥ v - c := by
  simp only [affinePoly_def, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm (v r) (u r)

theorem totalDegree_affinePoly_le {m : ℕ} (v : Fin m → ℝ) (c : ℝ) :
    (affinePoly v c).totalDegree ≤ 1 := by
  rw [affinePoly_def]
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ (by simp [MvPolynomial.totalDegree_C]))
  exact MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
    (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])

end NormsAndAffine

section GmiArrangement

private lemma length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (C : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ C) : (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := hf a List.mem_cons_self
    have ht := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    omega

private lemma card_Icc_neg_add_one (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) ((B : ℤ) + 1)).card = 2 * B + 2 := by
  rw [Int.card_Icc]
  have h : (B : ℤ) + 1 + 1 - -(B : ℤ) = ((2 * B + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

private lemma card_Icc_neg_self (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
  rw [Int.card_Icc]
  have h : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

private lemma floor_mem_Icc_of_abs_le {x : ℝ} {B : ℕ} (hx : |x| ≤ (B : ℝ)) :
    ⌊x⌋ ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; exact hx1),
    Int.cast_le.mp ((Int.floor_le x).trans (by push_cast; exact hx2))⟩

private lemma floor_eq_of_sign_affinePoly {m : ℕ} {v u₁ u₂ : Fin m → ℝ} {B : ℕ}
    (hv : |u₁ ⬝ᵥ v| ≤ (B : ℝ))
    (hsign : ∀ k : ℤ, k ∈ Finset.Icc (-(B : ℤ)) ((B : ℤ) + 1) →
      SignType.sign (MvPolynomial.eval u₂ (affinePoly v (k : ℝ))) =
        SignType.sign (MvPolynomial.eval u₁ (affinePoly v (k : ℝ)))) :
    ⌊u₂ ⬝ᵥ v⌋ = ⌊u₁ ⬝ᵥ v⌋ := by
  set k : ℤ := ⌊u₁ ⬝ᵥ v⌋
  have hk_icc := Finset.mem_Icc.mp (floor_mem_Icc_of_abs_le hv)
  have hlow2 : (k : ℝ) ≤ u₂ ⬝ᵥ v := by
    have hs := hsign k (Finset.mem_Icc.mpr ⟨hk_icc.1, by omega⟩)
    have hlow : 0 ≤ MvPolynomial.eval u₂ (affinePoly v (k : ℝ)) := by
      rw [← sign_nonneg_iff (α := ℝ), hs, sign_nonneg_iff, eval_affinePoly, sub_nonneg]
      exact Int.floor_le (u₁ ⬝ᵥ v)
    rwa [eval_affinePoly, sub_nonneg] at hlow
  have hhi2 : u₂ ⬝ᵥ v < (k : ℝ) + 1 := by
    have hs := hsign (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hhi : MvPolynomial.eval u₂ (affinePoly v ((k + 1 : ℤ) : ℝ)) < 0 := by
      rw [← sign_eq_neg_one_iff (α := ℝ), hs, sign_eq_neg_one_iff, eval_affinePoly, sub_neg,
        Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one (u₁ ⬝ᵥ v)
    rwa [eval_affinePoly, sub_neg, Int.cast_add, Int.cast_one] at hhi
  exact Int.floor_eq_iff.mpr ⟨hlow2, hhi2⟩

/-- Explicit list of Stage-1 GMI affine hyperplanes on `Fin m → ℝ` for box radius `U`. -/
noncomputable def gmiHyperplanesList {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) : List (MvPolynomial (Fin m) ℝ) :=
  let B₀ : ℕ := ⌈U * vecL1Norm b⌉₊
  let Bᵢ (i : Fin n) : ℕ := ⌈U * Matrix.colL1Norm A i⌉₊
  ((Finset.Icc (-(B₀ : ℤ)) ((B₀ : ℤ) + 1)).toList.map fun (k₀ : ℤ) ↦ affinePoly b (k₀ : ℝ)) ++
  ((List.finRange n).flatMap fun i ↦
    (Finset.Icc (-(Bᵢ i : ℤ)) ((Bᵢ i : ℤ) + 1)).toList.map fun (kᵢ : ℤ) ↦
      affinePoly (A.col i) (kᵢ : ℝ)) ++
  ((List.finRange n).flatMap fun i ↦
    (Finset.Icc (-(Bᵢ i : ℤ)) (Bᵢ i : ℤ)).toList.flatMap fun (kᵢ : ℤ) ↦
      (Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ)).toList.map fun (k₀ : ℤ) ↦
        affinePoly (A.col i - b) ((kᵢ - k₀ : ℤ) : ℝ))

lemma gmiHyperplanesList_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (U : ℝ) :
    gmiHyperplanesList A b U =
      let B₀ : ℕ := ⌈U * vecL1Norm b⌉₊
      let Bᵢ (i : Fin n) : ℕ := ⌈U * Matrix.colL1Norm A i⌉₊
      ((Finset.Icc (-(B₀ : ℤ)) ((B₀ : ℤ) + 1)).toList.map fun (k₀ : ℤ) ↦
        affinePoly b (k₀ : ℝ)) ++
      ((List.finRange n).flatMap fun i ↦
        (Finset.Icc (-(Bᵢ i : ℤ)) ((Bᵢ i : ℤ) + 1)).toList.map fun (kᵢ : ℤ) ↦
          affinePoly (A.col i) (kᵢ : ℝ)) ++
      ((List.finRange n).flatMap fun i ↦
        (Finset.Icc (-(Bᵢ i : ℤ)) (Bᵢ i : ℤ)).toList.flatMap fun (kᵢ : ℤ) ↦
          (Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ)).toList.map fun (k₀ : ℤ) ↦
            affinePoly (A.col i - b) ((kᵢ - k₀ : ℤ) : ℝ)) := rfl

/-- Indexed family of Stage-1 GMI hyperplanes backed by `gmiHyperplanesList`. -/
noncomputable def gmiHyperplanes {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) : Fin (gmiHyperplanesList A b U).length → MvPolynomial (Fin m) ℝ :=
  fun idx ↦ (gmiHyperplanesList A b U).get idx

lemma gmiHyperplanes_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (U : ℝ) :
    gmiHyperplanes A b U = fun idx ↦ (gmiHyperplanesList A b U).get idx := rfl

@[simp, grind =] lemma gmiHyperplanes_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) (idx : Fin (gmiHyperplanesList A b U).length) :
    gmiHyperplanes A b U idx = (gmiHyperplanesList A b U).get idx := rfl

theorem gmiHyperplanes_totalDegree_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) (idx : Fin (gmiHyperplanesList A b U).length) :
    (gmiHyperplanes A b U idx).totalDegree ≤ 1 := by
  have hmem : gmiHyperplanes A b U idx ∈ gmiHyperplanesList A b U := List.get_mem _ idx
  rw [gmiHyperplanesList_def] at hmem
  rcases List.mem_append.mp hmem with h01 | h2
  · rcases List.mem_append.mp h01 with h0 | h1
    · rcases List.mem_map.mp h0 with ⟨k₀, _, heq⟩; rw [← heq]; exact totalDegree_affinePoly_le _ _
    · rcases List.mem_flatMap.mp h1 with ⟨i, _, hi⟩
      rcases List.mem_map.mp hi with ⟨kᵢ, _, heq⟩; rw [← heq]; exact totalDegree_affinePoly_le _ _
  · rcases List.mem_flatMap.mp h2 with ⟨i, _, hi⟩
    rcases List.mem_flatMap.mp hi with ⟨kᵢ, _, hkᵢ⟩
    rcases List.mem_map.mp hkᵢ with ⟨k₀, _, heq⟩; rw [← heq]; exact totalDegree_affinePoly_le _ _

/-- Polynomial count bound for the Stage-1 GMI hyperplane arrangement on `[-U, U]^m`. -/
theorem gmiHyperplanes_length_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {U : ℝ} (hU : 0 ≤ U) :
    (gmiHyperplanesList A b U).length ≤
      8 * (n + 1) * (⌈U⌉₊ + 1) ^ 2 *
        (⌈Matrix.maxColL1Norm A⌉₊ + 1) * (⌈vecL1Norm b⌉₊ + 1) := by
  let B₀ : ℕ := ⌈U * vecL1Norm b⌉₊; let Bᵢ (i : Fin n) : ℕ := ⌈U * Matrix.colL1Norm A i⌉₊
  let B_A : ℕ := ⌈U * Matrix.maxColL1Norm A⌉₊
  have hBi_le (i : Fin n) : Bᵢ i ≤ B_A :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Matrix.colL1Norm_le_maxColL1Norm A i) hU)
  have hB0 : B₀ + 1 ≤ (⌈U⌉₊ + 1) * (⌈vecL1Norm b⌉₊ + 1) := by
    have hc : B₀ ≤ ⌈U⌉₊ * ⌈vecL1Norm b⌉₊ := Nat.ceil_le.mpr (by
      push_cast; exact mul_le_mul (Nat.le_ceil U) (Nat.le_ceil (vecL1Norm b))
        (vecL1Norm_nonneg b) (Nat.cast_nonneg _))
    nlinarith
  have hBA : B_A + 1 ≤ (⌈U⌉₊ + 1) * (⌈Matrix.maxColL1Norm A⌉₊ + 1) := by
    have hc : B_A ≤ ⌈U⌉₊ * ⌈Matrix.maxColL1Norm A⌉₊ := Nat.ceil_le.mpr (by
      push_cast; exact mul_le_mul (Nat.le_ceil U) (Nat.le_ceil (Matrix.maxColL1Norm A))
        (Matrix.maxColL1Norm_nonneg A) (Nat.cast_nonneg _))
    nlinarith
  rw [gmiHyperplanesList_def]; simp only [List.length_append]
  have hl0 : ((Finset.Icc (-(B₀ : ℤ)) ((B₀ : ℤ) + 1)).toList.map fun (k₀ : ℤ) ↦
      affinePoly b (k₀ : ℝ)).length = 2 * B₀ + 2 := by
    rw [List.length_map, Finset.length_toList, card_Icc_neg_add_one]
  have hl1 : ((List.finRange n).flatMap fun i ↦
      (Finset.Icc (-(Bᵢ i : ℤ)) ((Bᵢ i : ℤ) + 1)).toList.map fun (kᵢ : ℤ) ↦
        affinePoly (A.col i) (kᵢ : ℝ)).length ≤ n * (2 * B_A + 2) := by
    refine (length_flatMap_le _ _ (2 * B_A + 2) fun i _ ↦ ?_).trans_eq
      (by rw [List.length_finRange])
    rw [List.length_map, Finset.length_toList, card_Icc_neg_add_one]; have hi := hBi_le i; omega
  have hl2 : ((List.finRange n).flatMap fun i ↦
      (Finset.Icc (-(Bᵢ i : ℤ)) (Bᵢ i : ℤ)).toList.flatMap fun (kᵢ : ℤ) ↦
        (Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ)).toList.map fun (k₀ : ℤ) ↦
          affinePoly (A.col i - b) ((kᵢ - k₀ : ℤ) : ℝ)).length ≤
      n * ((2 * B_A + 1) * (2 * B₀ + 1)) := by
    refine (length_flatMap_le _ _ ((2 * B_A + 1) * (2 * B₀ + 1)) fun i _ ↦ ?_).trans_eq
      (by rw [List.length_finRange])
    refine (length_flatMap_le _ _ (2 * B₀ + 1) fun _ _ ↦ ?_).trans ?_
    · rw [List.length_map, Finset.length_toList, card_Icc_neg_self]
    · rw [Finset.length_toList, card_Icc_neg_self]
      exact Nat.mul_le_mul_right _ (by have hi := hBi_le i; omega)
  set Mᵤ : ℕ := ⌈U⌉₊ + 1
  set M_A : ℕ := ⌈Matrix.maxColL1Norm A⌉₊ + 1
  set M_b : ℕ := ⌈vecL1Norm b⌉₊ + 1
  have hMᵤ : 1 ≤ Mᵤ := Nat.succ_le_succ (Nat.zero_le _)
  have hMA : 1 ≤ M_A := Nat.succ_le_succ (Nat.zero_le _)
  have hMb : 1 ≤ M_b := Nat.succ_le_succ (Nat.zero_le _)
  have h0 : 2 * B₀ + 2 ≤ 2 * Mᵤ ^ 2 * M_A * M_b := by nlinarith
  have h1 : n * (2 * B_A + 2) ≤ 2 * n * Mᵤ ^ 2 * M_A * M_b := by
    have : 2 * B_A + 2 ≤ 2 * Mᵤ ^ 2 * M_A * M_b := by nlinarith
    nlinarith
  have h2 : n * ((2 * B_A + 1) * (2 * B₀ + 1)) ≤ 4 * n * Mᵤ ^ 2 * M_A * M_b := by
    have : (2 * B_A + 1) * (2 * B₀ + 1) ≤ 4 * Mᵤ ^ 2 * M_A * M_b := by nlinarith
    nlinarith
  calc _ ≤ (2 * B₀ + 2) + n * (2 * B_A + 2) + n * ((2 * B_A + 1) * (2 * B₀ + 1)) := by
          rw [hl0]; exact Nat.add_le_add (Nat.add_le_add_left hl1 _) hl2
    _ ≤ 2 * Mᵤ ^ 2 * M_A * M_b + 2 * n * Mᵤ ^ 2 * M_A * M_b + 4 * n * Mᵤ ^ 2 * M_A * M_b := by
          gcongr
    _ ≤ 8 * (n + 1) * Mᵤ ^ 2 * M_A * M_b := by nlinarith

/-- Sign-vector invariance across `gmiHyperplanes A b U` preserves `⌊u ⬝ᵥ b⌋`,
`⌊u ⬝ᵥ A.col i⌋`, and `Int.fract (u ⬝ᵥ A.col i) ≤ Int.fract (u ⬝ᵥ b)` when `u₁ ∈ [-U, U]^m`. -/
theorem gmi_floors_and_cmp_eq_of_signVector_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (_hU : 0 ≤ U)
    {u₁ u₂ : Fin m → ℝ}
    (hu₁ : u₁ ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-U) U)
    (hsign : MvPolynomial.signVector (gmiHyperplanes A b U) u₂ =
      MvPolynomial.signVector (gmiHyperplanes A b U) u₁) :
    ⌊u₂ ⬝ᵥ b⌋ = ⌊u₁ ⬝ᵥ b⌋ ∧
      (∀ i : Fin n, ⌊u₂ ⬝ᵥ A.col i⌋ = ⌊u₁ ⬝ᵥ A.col i⌋) ∧
      (∀ i : Fin n,
        (Int.fract (u₂ ⬝ᵥ A.col i) ≤ Int.fract (u₂ ⬝ᵥ b)) ↔
          (Int.fract (u₁ ⬝ᵥ A.col i) ≤ Int.fract (u₁ ⬝ᵥ b))) := by
  have hu₁_abs : ∀ r : Fin m, |u₁ r| ≤ U := fun r ↦
    abs_le.mpr ⟨(hu₁ r (Set.mem_univ r)).1, (hu₁ r (Set.mem_univ r)).2⟩
  have hmem_sign : ∀ p ∈ gmiHyperplanesList A b U,
      SignType.sign (MvPolynomial.eval u₂ p) = SignType.sign (MvPolynomial.eval u₁ p) := by
    intro p hp; obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hp
    have hidx' : SignType.sign (MvPolynomial.eval u₂ (gmiHyperplanes A b U idx)) =
        SignType.sign (MvPolynomial.eval u₁ (gmiHyperplanes A b U idx)) := congrFun hsign idx
    rwa [gmiHyperplanes_apply, hidx] at hidx'
  let B₀ : ℕ := ⌈U * vecL1Norm b⌉₊
  let Bᵢ (i : Fin n) : ℕ := ⌈U * Matrix.colL1Norm A i⌉₊
  have hb_bound : |u₁ ⬝ᵥ b| ≤ (B₀ : ℝ) :=
    (abs_dotProduct_le_mul_vecL1Norm hu₁_abs).trans (Nat.le_ceil _)
  have hk0 : ⌊u₂ ⬝ᵥ b⌋ = ⌊u₁ ⬝ᵥ b⌋ := by
    refine floor_eq_of_sign_affinePoly hb_bound fun k hk ↦ hmem_sign _ ?_
    rw [gmiHyperplanesList_def]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hk, rfl⟩))))
  have hki : ∀ i : Fin n, ⌊u₂ ⬝ᵥ A.col i⌋ = ⌊u₁ ⬝ᵥ A.col i⌋ := fun i ↦ by
    have hi_bound : |u₁ ⬝ᵥ A.col i| ≤ (Bᵢ i : ℝ) := by
      dsimp only [Bᵢ]; rw [← vecL1Norm_col_eq_colL1Norm]
      exact (abs_dotProduct_le_mul_vecL1Norm hu₁_abs).trans (Nat.le_ceil _)
    refine floor_eq_of_sign_affinePoly hi_bound fun k hk ↦ hmem_sign _ ?_
    rw [gmiHyperplanesList_def]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hk, rfl⟩⟩))))
  refine ⟨hk0, hki, fun i ↦ ?_⟩
  have hi_bound : |u₁ ⬝ᵥ A.col i| ≤ (Bᵢ i : ℝ) := by
    dsimp only [Bᵢ]; rw [← vecL1Norm_col_eq_colL1Norm]
    exact (abs_dotProduct_le_mul_vecL1Norm hu₁_abs).trans (Nat.le_ceil _)
  let p := affinePoly (A.col i - b) ((⌊u₁ ⬝ᵥ A.col i⌋ - ⌊u₁ ⬝ᵥ b⌋ : ℤ) : ℝ)
  have hp_mem : p ∈ gmiHyperplanesList A b U := by
    rw [gmiHyperplanesList_def]
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨⌊u₁ ⬝ᵥ A.col i⌋,
        Finset.mem_toList.mpr (floor_mem_Icc_of_abs_le hi_bound),
        List.mem_map.mpr ⟨⌊u₁ ⬝ᵥ b⌋,
          Finset.mem_toList.mpr (floor_mem_Icc_of_abs_le hb_bound), rfl⟩⟩⟩))
  have hp_le : MvPolynomial.eval u₂ p ≤ 0 ↔ MvPolynomial.eval u₁ p ≤ 0 := by
    rw [← sign_nonpos_iff (α := ℝ), hmem_sign p hp_mem, sign_nonpos_iff]
  have hfr (x : ℝ) : Int.fract x = x - (⌊x⌋ : ℝ) := (Int.self_sub_floor x).symm
  have he1 : MvPolynomial.eval u₁ p = Int.fract (u₁ ⬝ᵥ A.col i) - Int.fract (u₁ ⬝ᵥ b) := by
    rw [hfr, hfr]; simp only [p, eval_affinePoly, dotProduct_sub, Int.cast_sub]; ring
  have he2 : MvPolynomial.eval u₂ p = Int.fract (u₂ ⬝ᵥ A.col i) - Int.fract (u₂ ⬝ᵥ b) := by
    rw [hfr, hfr, hk0, hki i]; simp only [p, eval_affinePoly, dotProduct_sub, Int.cast_sub]; ring
  rw [he2, he1, sub_nonpos, sub_nonpos] at hp_le; exact hp_le

theorem gmi_floors_and_cmp_eq_of_mem_signCell {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (hU : 0 ≤ U)
    {u₁ u₂ : Fin m → ℝ}
    (hu₁ : u₁ ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-U) U)
    (hu₂ : u₂ ∈ MvPolynomial.signCell (gmiHyperplanes A b U) u₁) :
    ⌊u₂ ⬝ᵥ b⌋ = ⌊u₁ ⬝ᵥ b⌋ ∧
      (∀ i : Fin n, ⌊u₂ ⬝ᵥ A.col i⌋ = ⌊u₁ ⬝ᵥ A.col i⌋) ∧
      (∀ i : Fin n,
        (Int.fract (u₂ ⬝ᵥ A.col i) ≤ Int.fract (u₂ ⬝ᵥ b)) ↔
          (Int.fract (u₁ ⬝ᵥ A.col i) ≤ Int.fract (u₁ ⬝ᵥ b))) :=
  gmi_floors_and_cmp_eq_of_signVector_eq hU hu₁ (MvPolynomial.signVector_eq_of_mem_signCell hu₂)

end GmiArrangement

/-! ### Degree-2 GMI Cell Polynomials and Simultaneous `K`-Cut Lifts -/

section GmiCellPolynomials

private lemma cutAlphaVar_inj {K n : ℕ} {j₁ j₂ : Fin K} {i₁ i₂ : Fin n}
    (h : cutAlphaVar j₁ i₁ = cutAlphaVar j₂ i₂) : j₁ = j₂ ∧ i₁ = i₂ := by
  classical
  let cuts : Fin K → (Fin n → ℝ) × ℝ := fun j ↦
    if j = j₁ then (Pi.single i₁ 1, 0) else (0, 0)
  have hv := congrArg (packCuts cuts) h
  rw [packCuts_cutAlphaVar, packCuts_cutAlphaVar] at hv
  by_cases hj : j₂ = j₁
  · subst hj; simp only [cuts, ite_eq_left rfl, Pi.single_eq_same] at hv
    refine ⟨rfl, by_contra fun hne ↦ ?_⟩
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at hv; norm_num at hv
  · simp only [cuts, ite_eq_left rfl, ite_eq_right hj, Pi.single_eq_same, Pi.zero_apply] at hv
    norm_num at hv

private lemma cutBetaVar_inj {K n : ℕ} {j₁ j₂ : Fin K}
    (h : cutBetaVar (n := n) j₁ = cutBetaVar (n := n) j₂) : j₁ = j₂ := by
  classical
  let cuts : Fin K → (Fin n → ℝ) × ℝ := fun j ↦ (0, if j = j₁ then 1 else 0)
  have hv := congrArg (packCuts cuts) h
  rw [packCuts_cutBetaVar, packCuts_cutBetaVar] at hv
  by_contra hj
  dsimp only [cuts] at hv; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hj)] at hv; norm_num at hv

private lemma cutAlphaVar_ne_cutBetaVar {K n : ℕ} (j₁ j₂ : Fin K) (i : Fin n) :
    cutAlphaVar j₁ i ≠ cutBetaVar j₂ := fun h ↦ by
  have hv := congrArg (packCuts (fun _ : Fin K ↦ ((0 : Fin n → ℝ), (1 : ℝ)))) h
  rw [packCuts_cutAlphaVar, packCuts_cutBetaVar] at hv; norm_num at hv

/-- Every index in `Fin (K * (n + 1))` is either a `cutBetaVar` or a `cutAlphaVar`. -/
theorem exists_cutVar {K n : ℕ} (idx : Fin (K * (n + 1))) :
    (∃ j : Fin K, idx = cutBetaVar j) ∨ (∃ j : Fin K, ∃ i : Fin n, idx = cutAlphaVar j i) := by
  by_contra hno; push Not at hno; classical
  let y : Fin (K * (n + 1)) → ℝ := Pi.single idx 1
  have hu0 : unpackCuts y = (0 : Fin K → (Fin n → ℝ) × ℝ) := by
    ext j r
    · rw [unpackCuts_fst]; exact Pi.single_eq_of_ne (Ne.symm (hno.2 j r)) 1
    · rw [unpackCuts_snd]; exact Pi.single_eq_of_ne (Ne.symm (hno.1 j)) 1
  have hp0 : packCuts (0 : Fin K → (Fin n → ℝ) × ℝ) = 0 := by
    have h0 : unpackCuts (0 : Fin (K * (n + 1)) → ℝ) = 0 := by ext j r <;> simp
    rw [← h0, packCuts_unpackCuts]
  have hy : y = 0 := by rw [← packCuts_unpackCuts y, hu0, hp0]
  have h1 : (1 : ℝ) = 0 := by simpa [y] using congrFun hy idx
  norm_num at h1

/-- Pack `K` polynomial cut vectors into `Fin (K * (n + 1)) → MvPolynomial σ ℝ`. -/
noncomputable def packCutPolys {K n : ℕ} {σ : Type*}
    (cuts : Fin K → (Fin n → MvPolynomial σ ℝ) × MvPolynomial σ ℝ) :
    Fin (K * (n + 1)) → MvPolynomial σ ℝ :=
  let _ := Classical.propDecidable
  fun idx ↦
    if hβ : ∃ j : Fin K, idx = cutBetaVar j then (cuts hβ.choose).2
    else
      have hα := (exists_cutVar idx).resolve_left hβ
      (cuts hα.choose).1 hα.choose_spec.choose

lemma packCutPolys_def {K n : ℕ} {σ : Type*}
    (cuts : Fin K → (Fin n → MvPolynomial σ ℝ) × MvPolynomial σ ℝ) :
    let _ := Classical.propDecidable
    packCutPolys cuts = fun idx ↦
      if hβ : ∃ j : Fin K, idx = cutBetaVar j then (cuts hβ.choose).2
      else
        have hα := (exists_cutVar idx).resolve_left hβ
        (cuts hα.choose).1 hα.choose_spec.choose := rfl

@[simp] theorem packCutPolys_cutBetaVar {K n : ℕ} {σ : Type*}
    (cuts : Fin K → (Fin n → MvPolynomial σ ℝ) × MvPolynomial σ ℝ) (j : Fin K) :
    packCutPolys cuts (cutBetaVar j) = (cuts j).2 := by
  let _ := Classical.propDecidable; rw [packCutPolys_def]; dsimp only
  split_ifs with hβ
  · exact congrArg (fun j' ↦ (cuts j').2) (cutBetaVar_inj hβ.choose_spec).symm
  · exact absurd ⟨j, rfl⟩ hβ

@[simp] theorem packCutPolys_cutAlphaVar {K n : ℕ} {σ : Type*}
    (cuts : Fin K → (Fin n → MvPolynomial σ ℝ) × MvPolynomial σ ℝ) (j : Fin K) (i : Fin n) :
    packCutPolys cuts (cutAlphaVar j i) = (cuts j).1 i := by
  let _ := Classical.propDecidable; rw [packCutPolys_def]; dsimp only
  split_ifs with hβ
  · exact absurd hβ.choose_spec (cutAlphaVar_ne_cutBetaVar j hβ.choose i)
  · obtain ⟨hj, hi⟩ := cutAlphaVar_inj ((exists_cutVar _).resolve_left hβ).choose_spec.choose_spec
    exact congrArg₂ (fun j' i' ↦ (cuts j').1 i') hj.symm hi.symm

theorem eval_packCutPolys {K n : ℕ} {σ : Type*} (w : σ → ℝ)
    (cuts : Fin K → (Fin n → MvPolynomial σ ℝ) × MvPolynomial σ ℝ) :
    (fun idx ↦ MvPolynomial.eval w (packCutPolys cuts idx)) =
      packCuts (fun j ↦ (fun i ↦ MvPolynomial.eval w ((cuts j).1 i),
        MvPolynomial.eval w (cuts j).2)) := by
  ext idx
  rcases exists_cutVar idx with ⟨j, rfl⟩ | ⟨j, i, rfl⟩
  · rw [packCutPolys_cutBetaVar, packCuts_cutBetaVar]
  · rw [packCutPolys_cutAlphaVar, packCuts_cutAlphaVar]

theorem totalDegree_packCutPolys_le {K n : ℕ} {σ : Type*} {d : ℕ}
    (cuts : Fin K → (Fin n → MvPolynomial σ ℝ) × MvPolynomial σ ℝ)
    (hd1 : ∀ j i, ((cuts j).1 i).totalDegree ≤ d)
    (hd2 : ∀ j, ((cuts j).2).totalDegree ≤ d) (idx : Fin (K * (n + 1))) :
    (packCutPolys cuts idx).totalDegree ≤ d := by
  rcases exists_cutVar idx with ⟨j, rfl⟩ | ⟨j, i, rfl⟩
  · rw [packCutPolys_cutBetaVar]; exact hd2 j
  · rw [packCutPolys_cutAlphaVar]; exact hd1 j i

private lemma totalDegree_one_sub_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (1 - p).totalDegree ≤ max 0 p.totalDegree := by
  have h1 : (1 : MvPolynomial σ ℝ).totalDegree = 0 := by
    simpa only [map_one] using MvPolynomial.totalDegree_C (1 : ℝ)
  exact (totalDegree_sub_le' 1 p).trans (by rw [h1])

/-- Cell-wise quadratic polynomials representing `(gmiCutCoeffs, gmiCutRhs)` on the cell of `u₀`. -/
noncomputable def gmiCellPolys {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b u₀ : Fin m → ℝ) : Fin (n + 1) → MvPolynomial (Fin m) ℝ :=
  let f₀ := affinePoly b (⌊u₀ ⬝ᵥ b⌋ : ℝ)
  let fi (i : Fin n) := affinePoly (A.col i) (⌊u₀ ⬝ᵥ A.col i⌋ : ℝ)
  Fin.lastCases (f₀ * (1 - f₀)) fun i ↦
    if Int.fract (u₀ ⬝ᵥ A.col i) ≤ Int.fract (u₀ ⬝ᵥ b) then fi i * (1 - f₀) else f₀ * (1 - fi i)

lemma gmiCellPolys_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b u₀ : Fin m → ℝ) :
    gmiCellPolys A b u₀ =
      let f₀ := affinePoly b (⌊u₀ ⬝ᵥ b⌋ : ℝ)
      let fi (i : Fin n) := affinePoly (A.col i) (⌊u₀ ⬝ᵥ A.col i⌋ : ℝ)
      Fin.lastCases (f₀ * (1 - f₀)) fun i ↦
        if Int.fract (u₀ ⬝ᵥ A.col i) ≤ Int.fract (u₀ ⬝ᵥ b) then fi i * (1 - f₀)
        else f₀ * (1 - fi i) := rfl

@[simp] lemma gmiCellPolys_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b u₀ : Fin m → ℝ) (i : Fin n) :
    gmiCellPolys A b u₀ i.castSucc =
      if Int.fract (u₀ ⬝ᵥ A.col i) ≤ Int.fract (u₀ ⬝ᵥ b) then
        affinePoly (A.col i) (⌊u₀ ⬝ᵥ A.col i⌋ : ℝ) * (1 - affinePoly b (⌊u₀ ⬝ᵥ b⌋ : ℝ))
      else
        affinePoly b (⌊u₀ ⬝ᵥ b⌋ : ℝ) * (1 - affinePoly (A.col i) (⌊u₀ ⬝ᵥ A.col i⌋ : ℝ)) := by
  simp [gmiCellPolys_def]

@[simp] lemma gmiCellPolys_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b u₀ : Fin m → ℝ) :
    gmiCellPolys A b u₀ (Fin.last n) =
      affinePoly b (⌊u₀ ⬝ᵥ b⌋ : ℝ) * (1 - affinePoly b (⌊u₀ ⬝ᵥ b⌋ : ℝ)) := by
  simp [gmiCellPolys_def]

/-- Halfspace `≤`-form cell polynomials `-gmiCellPolys A b u₀`. -/
noncomputable def gmiCutLeCellPolys {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b u₀ : Fin m → ℝ) : Fin (n + 1) → MvPolynomial (Fin m) ℝ := fun r ↦ -gmiCellPolys A b u₀ r

lemma gmiCutLeCellPolys_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b u₀ : Fin m → ℝ) :
    gmiCutLeCellPolys A b u₀ = fun r ↦ -gmiCellPolys A b u₀ r := rfl

@[simp, grind =] lemma gmiCutLeCellPolys_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b u₀ : Fin m → ℝ) (r : Fin (n + 1)) :
    gmiCutLeCellPolys A b u₀ r = -gmiCellPolys A b u₀ r := rfl

/-- Packed `1`-cut substitution `Fin (1 * (n + 1)) → MvPolynomial (Fin m) ℝ`. -/
noncomputable def gmiCutLeSubst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b u₀ : Fin m → ℝ) : Fin (1 * (n + 1)) → MvPolynomial (Fin m) ℝ :=
  packCutPolys ![(fun i ↦ gmiCutLeCellPolys A b u₀ i.castSucc,
    gmiCutLeCellPolys A b u₀ (Fin.last n))]

lemma gmiCutLeSubst_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b u₀ : Fin m → ℝ) :
    gmiCutLeSubst A b u₀ = packCutPolys ![(fun i ↦ gmiCutLeCellPolys A b u₀ i.castSucc,
      gmiCutLeCellPolys A b u₀ (Fin.last n))] := rfl

theorem totalDegree_gmiCellPolys_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b u₀ : Fin m → ℝ) (r : Fin (n + 1)) : (gmiCellPolys A b u₀ r).totalDegree ≤ 2 := by
  have hd0 := totalDegree_affinePoly_le b (⌊u₀ ⬝ᵥ b⌋ : ℝ)
  have hd10 : (1 - affinePoly b (⌊u₀ ⬝ᵥ b⌋ : ℝ)).totalDegree ≤ 1 :=
    (totalDegree_one_sub_le _).trans (max_le (Nat.zero_le 1) hd0)
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · rw [gmiCellPolys_last]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hd0 hd10)
  · have hdi := totalDegree_affinePoly_le (A.col i) (⌊u₀ ⬝ᵥ A.col i⌋ : ℝ)
    have hd1i : (1 - affinePoly (A.col i) (⌊u₀ ⬝ᵥ A.col i⌋ : ℝ)).totalDegree ≤ 1 :=
      (totalDegree_one_sub_le _).trans (max_le (Nat.zero_le 1) hdi)
    rw [gmiCellPolys_castSucc]; split_ifs
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdi hd10)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hd0 hd1i)

theorem totalDegree_gmiCutLeSubst_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b u₀ : Fin m → ℝ) (idx : Fin (1 * (n + 1))) : (gmiCutLeSubst A b u₀ idx).totalDegree ≤ 2 := by
  rw [gmiCutLeSubst_def]
  refine totalDegree_packCutPolys_le _ (fun j i ↦ ?_) (fun j ↦ ?_) idx
  · have hj0 : j = 0 := Fin.eq_zero j; subst hj0; rw [Matrix.cons_val_zero]; dsimp only
    rw [gmiCutLeCellPolys_apply, MvPolynomial.totalDegree_neg]
    exact totalDegree_gmiCellPolys_le A b u₀ i.castSucc
  · have hj0 : j = 0 := Fin.eq_zero j; subst hj0; rw [Matrix.cons_val_zero]; dsimp only
    rw [gmiCutLeCellPolys_apply, MvPolynomial.totalDegree_neg]
    exact totalDegree_gmiCellPolys_le A b u₀ (Fin.last n)

private lemma gmiCellPolys_eval_eq_of_floors_and_cmp {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b u₀ u : Fin m → ℝ} (hk0 : ⌊u ⬝ᵥ b⌋ = ⌊u₀ ⬝ᵥ b⌋)
    (hki : ∀ i : Fin n, ⌊u ⬝ᵥ A.col i⌋ = ⌊u₀ ⬝ᵥ A.col i⌋)
    (hcmp : ∀ i : Fin n,
      (Int.fract (u ⬝ᵥ A.col i) ≤ Int.fract (u ⬝ᵥ b)) ↔
        (Int.fract (u₀ ⬝ᵥ A.col i) ≤ Int.fract (u₀ ⬝ᵥ b))) :
    (∀ i : Fin n, MvPolynomial.eval u (gmiCellPolys A b u₀ i.castSucc) = gmiCutCoeffs A b u i) ∧
      MvPolynomial.eval u (gmiCellPolys A b u₀ (Fin.last n)) = gmiCutRhs b u := by
  have hf0 : MvPolynomial.eval u (affinePoly b (⌊u₀ ⬝ᵥ b⌋ : ℝ)) = Int.fract (u ⬝ᵥ b) := by
    rw [eval_affinePoly, ← hk0, Int.self_sub_floor]
  have hfi (i : Fin n) :
      MvPolynomial.eval u (affinePoly (A.col i) (⌊u₀ ⬝ᵥ A.col i⌋ : ℝ)) =
        Int.fract (u ⬝ᵥ A.col i) := by rw [eval_affinePoly, ← hki i, Int.self_sub_floor]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [gmiCellPolys_castSucc, gmiCutCoeffs_apply]
    by_cases hle0 : Int.fract (u₀ ⬝ᵥ A.col i) ≤ Int.fract (u₀ ⬝ᵥ b)
    · rw [ite_eq_left hle0, map_mul, map_sub, map_one, hfi i, hf0,
        gmiClearedCoeff_of_le ((hcmp i).mpr hle0)]
    · rw [ite_eq_right hle0, map_mul, map_sub, map_one, hf0, hfi i,
        gmiClearedCoeff_of_gt (lt_of_not_ge (mt (hcmp i).mp hle0))]
  · rw [gmiCellPolys_last, map_mul, map_sub, map_one, hf0, gmiCutRhs_def, gmiClearedRhs_def]

/-- Exact evaluation of `gmiCellPolys` on `u` sharing the Stage-1 sign vector of
`u₀ ∈ [-U, U]^m`. -/
theorem gmiCellPolys_eval_eq_of_sign_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (hU : 0 ≤ U) {u₀ u : Fin m → ℝ}
    (hu₀ : u₀ ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-U) U)
    (hsign : MvPolynomial.signVector (gmiHyperplanes A b U) u =
      MvPolynomial.signVector (gmiHyperplanes A b U) u₀) :
    (∀ i : Fin n, MvPolynomial.eval u (gmiCellPolys A b u₀ i.castSucc) = gmiCutCoeffs A b u i) ∧
      MvPolynomial.eval u (gmiCellPolys A b u₀ (Fin.last n)) = gmiCutRhs b u := by
  obtain ⟨hk0, hki, hcmp⟩ := gmi_floors_and_cmp_eq_of_signVector_eq hU hu₀ hsign
  exact gmiCellPolys_eval_eq_of_floors_and_cmp hk0 hki hcmp

/-- Packed `≤`-cut evaluation on `u` sharing the Stage-1 sign vector of `u₀ ∈ [-U, U]^m`. -/
theorem gmiCutLeSubst_eval_eq_of_sign_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (hU : 0 ≤ U) {u₀ u : Fin m → ℝ}
    (hu₀ : u₀ ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-U) U)
    (hsign : MvPolynomial.signVector (gmiHyperplanes A b U) u =
      MvPolynomial.signVector (gmiHyperplanes A b U) u₀) :
    (fun idx ↦ MvPolynomial.eval u (gmiCutLeSubst A b u₀ idx)) =
      packCuts ![(gmiCutLeCoeffs A b u, gmiCutLeRhs b u)] := by
  obtain ⟨hcoeffs, hrhs⟩ := gmiCellPolys_eval_eq_of_sign_eq hU hu₀ hsign
  rw [gmiCutLeSubst_def, eval_packCutPolys]; congr 1; refine funext fun j ↦ ?_
  have hj0 : j = 0 := Fin.eq_zero j; subst hj0
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · rw [Matrix.cons_val_zero, Matrix.cons_val_zero]; dsimp only
    rw [gmiCutLeCellPolys_apply, map_neg, hcoeffs i, gmiCutLeCoeffs_apply]
  · rw [Matrix.cons_val_zero, Matrix.cons_val_zero, gmiCutLeCellPolys_apply, map_neg, hrhs,
      gmiCutLeRhs_def]

theorem gmiCutLeSubst_eval_eq_of_mem_signCell {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (hU : 0 ≤ U) {u₀ u : Fin m → ℝ}
    (hu₀ : u₀ ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-U) U)
    (hu : u ∈ MvPolynomial.signCell (gmiHyperplanes A b U) u₀) :
    (fun idx ↦ MvPolynomial.eval u (gmiCutLeSubst A b u₀ idx)) =
      packCuts ![(gmiCutLeCoeffs A b u, gmiCutLeRhs b u)] :=
  gmiCutLeSubst_eval_eq_of_sign_eq hU hu₀ (MvPolynomial.signVector_eq_of_mem_signCell hu)

theorem totalDegree_bind₁_gmiCellPolys_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b u₀ : Fin m → ℝ) (p : MvPolynomial (Fin (1 * (n + 1))) ℝ) :
    (MvPolynomial.bind₁ (gmiCutLeSubst A b u₀) p).totalDegree ≤ 2 * p.totalDegree :=
  (MvPolynomial.totalDegree_bind₁_le (totalDegree_gmiCutLeSubst_le A b u₀) p).trans_eq
    (Nat.mul_comm _ _)

/-- Equivalence packing `K` dual multiplier vectors `Fin K → Fin m → ℝ` into `Fin (K * m) → ℝ`. -/
def simPackEquiv (K m : ℕ) : (Fin K → Fin m → ℝ) ≃ (Fin (K * m) → ℝ) where
  toFun u idx := let p := finProdFinEquiv.symm idx; u p.1 p.2
  invFun w j r := w (finProdFinEquiv (j, r))
  left_inv u := by ext j r; dsimp only; rw [finProdFinEquiv.symm_apply_apply]
  right_inv w := by
    ext idx; obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective idx
    dsimp only; rw [finProdFinEquiv.symm_apply_apply]

/-- Pack `K` dual multiplier vectors `Fin K → Fin m → ℝ` into `Fin (K * m) → ℝ`. -/
def simPack {K m : ℕ} (u : Fin K → Fin m → ℝ) : Fin (K * m) → ℝ := simPackEquiv K m u

/-- Unpack `Fin (K * m) → ℝ` into `K` dual multiplier vectors `Fin K → Fin m → ℝ`. -/
def simUnpack {K m : ℕ} (w : Fin (K * m) → ℝ) : Fin K → Fin m → ℝ := (simPackEquiv K m).symm w

lemma simPack_def {K m : ℕ} (u : Fin K → Fin m → ℝ) : simPack u = simPackEquiv K m u := rfl

lemma simUnpack_def {K m : ℕ} (w : Fin (K * m) → ℝ) :
    simUnpack w = (simPackEquiv K m).symm w := rfl

@[simp] lemma simPack_simUnpack {K m : ℕ} (w : Fin (K * m) → ℝ) : simPack (simUnpack w) = w :=
  (simPackEquiv K m).apply_symm_apply w

@[simp] lemma simUnpack_simPack {K m : ℕ} (u : Fin K → Fin m → ℝ) : simUnpack (simPack u) = u :=
  (simPackEquiv K m).symm_apply_apply u

@[simp, grind =] lemma simPack_apply {K m : ℕ} (u : Fin K → Fin m → ℝ) (j : Fin K) (r : Fin m) :
    simPack u (finProdFinEquiv (j, r)) = u j r := by
  change u (finProdFinEquiv.symm (finProdFinEquiv (j, r))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j, r))).2 = u j r
  rw [finProdFinEquiv.symm_apply_apply]

@[simp, grind =] lemma simUnpack_apply {K m : ℕ} (w : Fin (K * m) → ℝ) (j : Fin K) (r : Fin m) :
    simUnpack w j r = w (finProdFinEquiv (j, r)) := rfl

/-- Simultaneous `K`-cut Stage-1 hyperplane lift on `Fin (K * m) → ℝ`. -/
noncomputable def simGmiHyperplanes {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) (K : ℕ) :
    Fin (K * (gmiHyperplanesList A b U).length) → MvPolynomial (Fin (K * m)) ℝ := fun idx ↦
  let p := finProdFinEquiv.symm idx
  MvPolynomial.rename (fun r : Fin m ↦ finProdFinEquiv (p.1, r)) (gmiHyperplanes A b U p.2)

lemma simGmiHyperplanes_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (U : ℝ)
    (K : ℕ) : simGmiHyperplanes A b U K = fun idx ↦
      let p := finProdFinEquiv.symm idx
      MvPolynomial.rename (fun r : Fin m ↦ finProdFinEquiv (p.1, r))
        (gmiHyperplanes A b U p.2) := rfl

theorem simGmiHyperplanes_totalDegree_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (U : ℝ) (K : ℕ) (idx : Fin (K * (gmiHyperplanesList A b U).length)) :
    (simGmiHyperplanes A b U K idx).totalDegree ≤ 1 := by
  rw [simGmiHyperplanes_def]
  exact (MvPolynomial.totalDegree_rename_le _ _).trans (gmiHyperplanes_totalDegree_le A b U _)

theorem simGmiHyperplanes_card_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {U : ℝ} (hU : 0 ≤ U) (K : ℕ) :
    Fintype.card (Fin (K * (gmiHyperplanesList A b U).length)) ≤
      K * (8 * (n + 1) * (⌈U⌉₊ + 1) ^ 2 *
        (⌈Matrix.maxColL1Norm A⌉₊ + 1) * (⌈vecL1Norm b⌉₊ + 1)) := by
  rw [Fintype.card_fin]; exact Nat.mul_le_mul_left K (gmiHyperplanes_length_le A b hU)

/-- Helper building the `j`-th signed renamed GMI polynomial pair for simultaneous `K`-cut lifts. -/
noncomputable def simCutPair {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : Fin K → Fin m → ℝ) (s : ℝ) (j : Fin K) :
    (Fin n → MvPolynomial (Fin (K * m)) ℝ) × MvPolynomial (Fin (K * m)) ℝ :=
  (fun i ↦ MvPolynomial.C s * MvPolynomial.rename (fun r : Fin m ↦ finProdFinEquiv (j, r))
    (gmiCellPolys A b (u₀ j) i.castSucc),
  MvPolynomial.C s * MvPolynomial.rename (fun r : Fin m ↦ finProdFinEquiv (j, r))
    (gmiCellPolys A b (u₀ j) (Fin.last n)))

lemma simCutPair_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : Fin K → Fin m → ℝ) (s : ℝ) (j : Fin K) :
    simCutPair A b u₀ s j =
      (fun i ↦ MvPolynomial.C s * MvPolynomial.rename (fun r : Fin m ↦ finProdFinEquiv (j, r))
        (gmiCellPolys A b (u₀ j) i.castSucc),
      MvPolynomial.C s * MvPolynomial.rename (fun r : Fin m ↦ finProdFinEquiv (j, r))
        (gmiCellPolys A b (u₀ j) (Fin.last n))) := rfl

/-- Positive-form simultaneous `K`-cut cell polynomials on `Fin (K * m) → ℝ`. -/
noncomputable def simGmiCellPolys {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : Fin K → Fin m → ℝ) :
    Fin (K * (n + 1)) → MvPolynomial (Fin (K * m)) ℝ :=
  packCutPolys (simCutPair A b u₀ 1)

lemma simGmiCellPolys_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : Fin K → Fin m → ℝ) :
    simGmiCellPolys A b u₀ = packCutPolys (simCutPair A b u₀ 1) := rfl

/-- Packed halfspace `≤`-form simultaneous `K`-cut cell substitution. -/
noncomputable def simGmiCutLeSubst {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : Fin K → Fin m → ℝ) :
    Fin (K * (n + 1)) → MvPolynomial (Fin (K * m)) ℝ :=
  packCutPolys (simCutPair A b u₀ (-1))

lemma simGmiCutLeSubst_def {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : Fin K → Fin m → ℝ) :
    simGmiCutLeSubst A b u₀ = packCutPolys (simCutPair A b u₀ (-1)) := rfl

theorem totalDegree_simGmiCutLeSubst_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : Fin K → Fin m → ℝ) (idx : Fin (K * (n + 1))) :
    (simGmiCutLeSubst A b u₀ idx).totalDegree ≤ 2 := by
  rw [simGmiCutLeSubst_def]
  refine totalDegree_packCutPolys_le _ (fun j i ↦ ?_) (fun j ↦ ?_) idx
  · dsimp only [simCutPair]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_gmiCellPolys_le A b _ _)
  · dsimp only [simCutPair]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_gmiCellPolys_le A b _ _)

/-- Exact simultaneous `K`-cut evaluation on `simPack u`. -/
theorem simGmiCutLeSubst_eval_eq_of_sign_eq {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (hU : 0 ≤ U)
    {u₀ u : Fin K → Fin m → ℝ}
    (hu₀ : ∀ j : Fin K, u₀ j ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-U) U)
    (hsign : MvPolynomial.signVector (simGmiHyperplanes A b U K) (simPack u) =
      MvPolynomial.signVector (simGmiHyperplanes A b U K) (simPack u₀)) :
    (fun idx ↦ MvPolynomial.eval (simPack u) (simGmiCutLeSubst A b u₀ idx)) =
      packCuts (fun j : Fin K ↦ (gmiCutLeCoeffs A b (u j), gmiCutLeRhs b (u j))) := by
  have hsign_j : ∀ j : Fin K,
      MvPolynomial.signVector (gmiHyperplanes A b U) (u j) =
        MvPolynomial.signVector (gmiHyperplanes A b U) (u₀ j) := fun j ↦ by
    ext q; have hq := congrFun hsign (finProdFinEquiv (j, q))
    rw [MvPolynomial.signVector_apply, MvPolynomial.signVector_apply, simGmiHyperplanes_def] at hq
    dsimp only at hq
    rw [finProdFinEquiv.symm_apply_apply, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hq
    have hu : (simPack u ∘ fun r : Fin m ↦ finProdFinEquiv (j, r)) = u j := by ext r; simp
    have hu0 : (simPack u₀ ∘ fun r : Fin m ↦ finProdFinEquiv (j, r)) = u₀ j := by ext r; simp
    simpa [hu, hu0] using hq
  rw [simGmiCutLeSubst_def, eval_packCutPolys]
  congr 1; refine funext fun j ↦ ?_
  have hev := gmiCellPolys_eval_eq_of_sign_eq hU (hu₀ j) (hsign_j j)
  have hu : (simPack u ∘ fun r : Fin m ↦ finProdFinEquiv (j, r)) = u j := by ext r; simp
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · dsimp only [simCutPair]
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename, hu, hev.1 i, neg_one_mul,
      gmiCutLeCoeffs_apply]
  · dsimp only [simCutPair]
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename, hu, hev.2, neg_one_mul,
      gmiCutLeRhs_def]

theorem simGmiCutLeSubst_eval_eq_of_mem_signCell {m n K : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {U : ℝ} (hU : 0 ≤ U)
    {u₀ u : Fin K → Fin m → ℝ}
    (hu₀ : ∀ j : Fin K, u₀ j ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-U) U)
    (hu : simPack u ∈ MvPolynomial.signCell (simGmiHyperplanes A b U K) (simPack u₀)) :
    (fun idx ↦ MvPolynomial.eval (simPack u) (simGmiCutLeSubst A b u₀ idx)) =
      packCuts (fun j : Fin K ↦ (gmiCutLeCoeffs A b (u j), gmiCutLeRhs b (u j))) :=
  simGmiCutLeSubst_eval_eq_of_sign_eq hU hu₀ (MvPolynomial.signVector_eq_of_mem_signCell hu)

theorem totalDegree_bind₁_simGmi_le {m n K : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (u₀ : Fin K → Fin m → ℝ) (p : MvPolynomial (Fin (K * (n + 1))) ℝ) :
    (MvPolynomial.bind₁ (simGmiCutLeSubst A b u₀) p).totalDegree ≤ 2 * p.totalDegree :=
  (MvPolynomial.totalDegree_bind₁_le (totalDegree_simGmiCutLeSubst_le A b u₀) p).trans_eq
    (Nat.mul_comm _ _)

end GmiCellPolynomials

/-! ### Concrete Separation Witness on `Fin 2` -/

section Witnesses

/-- Concrete `Fin 2` GMI cut witness: for `2 x₀ + x₁ = 3` (`x ≥ 0`) with multiplier `u = ![1 / 2]`,
the LP vertex `x_lp = ![3 / 2, 0]` is LP-feasible and non-integral, strictly violated by the
cleared GMI cut `x₁ ≥ 1`, while every nonnegative integer solution (including `![0, 3]` and
`![1, 1]`) satisfies the cut. -/
theorem gmiCut_separates_fin_two :
    let A : Matrix (Fin 1) (Fin 2) ℝ := ![![2, 1]]
    let b : Fin 1 → ℝ := ![3]
    let u : Fin 1 → ℝ := ![1 / 2]
    let x_lp : Fin 2 → ℝ := ![3 / 2, 0]
    (A *ᵥ x_lp = b ∧ 0 ≤ x_lp) ∧ x_lp ∉ intPoints (Fin 2) ∧
      gmiCutCoeffs A b u ⬝ᵥ x_lp < gmiCutRhs b u ∧
      gmiCutLeRhs b u < gmiCutLeCoeffs A b u ⬝ᵥ x_lp ∧
      (∀ x : Fin 2 → ℝ, A *ᵥ x = b → 0 ≤ x → x ∈ intPoints (Fin 2) →
        gmiCutRhs b u ≤ gmiCutCoeffs A b u ⬝ᵥ x ∧
          gmiCutLeCoeffs A b u ⬝ᵥ x ≤ gmiCutLeRhs b u) ∧
      (A *ᵥ ![0, 3] = b ∧ (0 : Fin 2 → ℝ) ≤ ![0, 3] ∧
        (![0, 3] : Fin 2 → ℝ) ∈ intPoints (Fin 2)) ∧
      (A *ᵥ ![1, 1] = b ∧ (0 : Fin 2 → ℝ) ≤ ![1, 1] ∧
        (![1, 1] : Fin 2 → ℝ) ∈ intPoints (Fin 2)) := by
  intro A b u x_lp
  have hAx_lp : A *ᵥ x_lp = b := by
    ext i; fin_cases i; simp [A, b, x_lp, Matrix.mulVec, dotProduct]; norm_num
  have hx0_lp : 0 ≤ x_lp := fun i ↦ by fin_cases i <;> simp [x_lp]; norm_num
  have hx_nonint : x_lp ∉ intPoints (Fin 2) := by
    intro hx; obtain ⟨z, hz⟩ := (mem_intPoints_iff.mp hx) 0
    have hz' : (z : ℝ) = 3 / 2 := by simpa [x_lp] using hz
    have h1 : (1 : ℤ) < z := Int.cast_lt.mp (by rw [hz']; norm_num)
    have h2 : z < (2 : ℤ) := Int.cast_lt.mp (by rw [hz']; norm_num)
    omega
  have hub : u ⬝ᵥ b = 3 / 2 := by simp [u, b, dotProduct]; norm_num
  have huA0 : u ⬝ᵥ A.col 0 = 1 := by change ∑ r : Fin 1, u r * A r 0 = 1; simp [u, A]
  have huA1 : u ⬝ᵥ A.col 1 = 1 / 2 := by change ∑ r : Fin 1, u r * A r 1 = 1 / 2; simp [u, A]
  have hfl32 : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfr32 : Int.fract (3 / 2 : ℝ) = 1 / 2 := by rw [← Int.self_sub_floor, hfl32]; norm_num
  have hfr12 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hrhs : gmiCutRhs b u = 1 / 4 := by
    rw [gmiCutRhs_def, gmiClearedRhs_def, hub, hfr32]; norm_num
  have hcoeff0 : gmiCutCoeffs A b u 0 = 0 := by
    rw [gmiCutCoeffs_apply, hub, huA0, hfr32, Int.fract_one,
      gmiClearedCoeff_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hcoeff1 : gmiCutCoeffs A b u 1 = 1 / 4 := by
    rw [gmiCutCoeffs_apply, hub, huA1, hfr32, hfr12, gmiClearedCoeff_of_le le_rfl]; norm_num
  have hdot_lp : gmiCutCoeffs A b u ⬝ᵥ x_lp = 0 := by
    rw [dotProduct, Fin.sum_univ_two, hcoeff0, hcoeff1]; norm_num [x_lp]
  have hsep : gmiCutCoeffs A b u ⬝ᵥ x_lp < gmiCutRhs b u := by rw [hdot_lp, hrhs]; norm_num
  have hsep_le : gmiCutLeRhs b u < gmiCutLeCoeffs A b u ⬝ᵥ x_lp := by
    rw [gmiCutLeRhs_def, gmiCutLeCoeffs_def, neg_dotProduct, neg_lt_neg_iff]; exact hsep
  refine ⟨⟨hAx_lp, hx0_lp⟩, hx_nonint, hsep, hsep_le,
    fun x hAx hx0 hxint ↦ ⟨gmiCut_valid_of_eq A b u hAx hx0 hxint,
      gmiCutLe_valid_of_eq A b u hAx hx0 hxint⟩, ?_, ?_⟩
  · refine ⟨by ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct],
      fun i ↦ by fin_cases i <;> norm_num,
      mem_intPoints_iff.mpr fun i ↦ by
        fin_cases i <;> [exact ⟨0, by norm_num⟩; exact ⟨3, by norm_num⟩]⟩
  · refine ⟨by ext i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num,
      mem_intPoints_iff.mpr fun i ↦ by
        fin_cases i <;> [exact ⟨1, by norm_num⟩; exact ⟨1, by norm_num⟩]⟩

end Witnesses

end Optimization
