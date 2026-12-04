module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.LinearAlgebra.UnitaryGroup
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Orthogonal Conjugation Invariance and Block Decomposition of GOE Matrices

This module develops the theory of scaled real Gaussian Orthogonal Ensemble (GOE) matrices,
their invariance under conjugation by the orthogonal group `O(n)`, and the induced
independence and exact Gaussian distributions of orthonormal projections and bilinear forms.

## Main Definitions

* `ProbabilityTheory.scaledGOEEntryVariance`: entrywise variance `(if i = j then 2 else 1) * σ ^ 2`
  for a real GOE matrix scaled by `σ`.
* `ProbabilityTheory.scaledGOEMeasure`: canonical law `(goeMatrixMeasure n).map (fun G ↦ σ • G)`
  of an `n × n` real GOE matrix scaled by `σ`.
* `ProbabilityTheory.IsScaledGOEMatrix`: predicate asserting that a random `n × n` real matrix is
  a real GOE matrix scaled by `σ`.

## Main Results

* `ProbabilityTheory.hasLaw_scaledGOEMeasure_iff_isScaledGOEMatrix`: equivalence between
  `IsScaledGOEMatrix N σ P` and `HasLaw N (scaledGOEMeasure n σ) P`.
* `ProbabilityTheory.measurePreserving_conj_goeMatrixMeasure` and
  `ProbabilityTheory.measurePreserving_conj_scaledGOEMeasure`: conjugation `G ↦ R * G * Rᵀ` by
  any orthogonal matrix `R ∈ O(n)` preserves `goeMatrixMeasure n` and `scaledGOEMeasure n σ`.
* `ProbabilityTheory.IsGOEMatrix.conj_orthogonalGroup`,
  `ProbabilityTheory.IsScaledGOEMatrix.conj_orthogonalGroup`, and their transpose variants:
  orthogonal conjugation invariance of `IsGOEMatrix` and `IsScaledGOEMatrix`.
* `ProbabilityTheory.IsScaledGOEMatrix.submatrix_isOrthonormalCols`: compressing a scaled GOE
  matrix by an orthonormal-column matrix `U` yields a smaller scaled GOE matrix `Uᵀ * N * U`.
* `ProbabilityTheory.IsScaledGOEMatrix.hasLaw_offDiagBlock`,
  `ProbabilityTheory.IsScaledGOEMatrix.indepFun_diagBlocks`,
  `ProbabilityTheory.IsScaledGOEMatrix.indepFun_diag_offDiagBlock`, and
  `ProbabilityTheory.IsScaledGOEMatrix.indepFun_diag_offDiagBlocks`: for mutually orthogonal
  orthonormal-column matrices `U, V`, the off-diagonal block `Uᵀ * N * V` has i.i.d. centered
  Gaussian entries of variance `σ ^ 2`, and the blocks `Uᵀ * N * U`, `Vᵀ * N * V`, `Uᵀ * N * V`
  are mutually independent.
* `ProbabilityTheory.IsScaledGOEMatrix.hasLaw_bilinear_of_orthonormal` and
  `ProbabilityTheory.IsScaledGOEMatrix.hasLaw_sum_bilinear_ne`: exact centered Gaussian laws for
  orthonormal bilinear forms and their linear combinations.
* `ProbabilityTheory.exists_nontrivial_scaledGOEMatrix_conj_witness`: concrete `2 × 2` nontrivial
  rotation witness with `σ = 3`.

All results are proved under standard Lean axioms.
-/

open MeasureTheory Matrix PaperLib.ProbabilityTheory
open scoped Matrix NNReal

namespace ProbabilityTheory

public section

/-! ### Scaled GOE Entry Variance, Measure, and Predicate -/

/-- Entrywise variance of a real GOE matrix scaled by `σ`: diagonal entries have variance
`2 * σ ^ 2` and off-diagonal entries have variance `σ ^ 2`. -/
def scaledGOEEntryVariance {n : ℕ} (σ : ℝ) (i j : Fin n) : NNReal :=
  ⟨(if i = j then 2 else 1) * σ ^ 2, by positivity⟩

/-- Definitional unfolding of `ProbabilityTheory.scaledGOEEntryVariance`. -/
theorem scaledGOEEntryVariance_def {n : ℕ} (σ : ℝ) (i j : Fin n) :
    scaledGOEEntryVariance σ i j = ⟨(if i = j then 2 else 1) * σ ^ 2, by positivity⟩ := by
  rfl

/-- On the diagonal, `ProbabilityTheory.scaledGOEEntryVariance` equals `2 * σ ^ 2`. -/
@[simp]
theorem scaledGOEEntryVariance_diag {n : ℕ} (σ : ℝ) (i : Fin n) :
    scaledGOEEntryVariance σ i i = ⟨2 * σ ^ 2, by positivity⟩ := by
  rw [scaledGOEEntryVariance_def]
  ext
  simp

/-- Off the diagonal, `ProbabilityTheory.scaledGOEEntryVariance` equals `σ ^ 2`. -/
@[simp]
theorem scaledGOEEntryVariance_of_ne {n : ℕ} (σ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    scaledGOEEntryVariance σ i j = ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [scaledGOEEntryVariance_def]
  ext
  simp [hij]

/-- Canonical probability measure on `Matrix (Fin n) (Fin n) ℝ` of a real GOE matrix scaled by
`σ`, obtained as the pushforward of `ProbabilityTheory.goeMatrixMeasure n` under `G ↦ σ • G`. -/
noncomputable def scaledGOEMeasure (n : ℕ) (σ : ℝ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (goeMatrixMeasure n).map (fun G ↦ σ • G)

/-- Definitional unfolding of `ProbabilityTheory.scaledGOEMeasure`. -/
theorem scaledGOEMeasure_def (n : ℕ) (σ : ℝ) :
    scaledGOEMeasure n σ = (goeMatrixMeasure n).map (fun G ↦ σ • G) := by
  rfl

private lemma measurable_smul_matrix (n : ℕ) (σ : ℝ) :
    Measurable (fun G : Matrix (Fin n) (Fin n) ℝ ↦ σ • G) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_const_mul σ).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- `ProbabilityTheory.scaledGOEMeasure n σ` is a probability measure for every `n : ℕ` and
`σ : ℝ`. -/
instance isProbabilityMeasure_scaledGOEMeasure (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (scaledGOEMeasure n σ) := by
  rw [scaledGOEMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_smul_matrix n σ).aemeasurable).2
    inferInstance

/-- Scaling a GOE measure by `1` recovers `ProbabilityTheory.goeMatrixMeasure n`. -/
@[simp]
theorem scaledGOEMeasure_one (n : ℕ) : scaledGOEMeasure n 1 = goeMatrixMeasure n := by
  rw [scaledGOEMeasure_def]
  have h1 : (fun G : Matrix (Fin n) (Fin n) ℝ ↦ (1 : ℝ) • G) = id := funext fun G ↦ one_smul ℝ G
  rw [h1, Measure.map_id]

/-- Predicate asserting that `N : Ω → Matrix (Fin n) (Fin n) ℝ` is a real Gaussian Orthogonal
Ensemble (GOE) matrix scaled by `σ` under `P`: `P` is a probability measure, `N ω` is `P`-almost
surely symmetric (`IsHermitian`), the upper-triangular entries `(N · i j)_{i ≤ j}` are mutually
independent under `P`, diagonal entries have law `gaussianReal 0 ⟨2 * σ ^ 2, _⟩`, and strictly
upper-triangular entries have law `gaussianReal 0 ⟨σ ^ 2, _⟩`. -/
def IsScaledGOEMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (N : Ω → Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, (N ω).IsHermitian) ∧
    iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ N ω u.1.1 u.1.2) P ∧
    (∀ i, HasLaw (fun ω ↦ N ω i i) (gaussianReal 0 ⟨2 * σ ^ 2, by positivity⟩) P) ∧
    (∀ i j, i < j → HasLaw (fun ω ↦ N ω i j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)

/-- Definitional unfolding of `ProbabilityTheory.IsScaledGOEMatrix`. -/
theorem isScaledGOEMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (N : Ω → Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (P : Measure Ω) :
    IsScaledGOEMatrix N σ P =
      (IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, (N ω).IsHermitian) ∧
        iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ N ω u.1.1 u.1.2) P ∧
        (∀ i, HasLaw (fun ω ↦ N ω i i) (gaussianReal 0 ⟨2 * σ ^ 2, by positivity⟩) P) ∧
        (∀ i j, i < j → HasLaw (fun ω ↦ N ω i j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsScaledGOEMatrix` by its five defining conditions. -/
@[simp, grind =]
theorem isScaledGOEMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (N : Ω → Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (P : Measure Ω) :
    IsScaledGOEMatrix N σ P ↔
      IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, (N ω).IsHermitian) ∧
        iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ N ω u.1.1 u.1.2) P ∧
        (∀ i, HasLaw (fun ω ↦ N ω i i) (gaussianReal 0 ⟨2 * σ ^ 2, by positivity⟩) P) ∧
        (∀ i j, i < j → HasLaw (fun ω ↦ N ω i j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) := by
  rfl

section IsScaledGOEMatrixAPI

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℝ}
  {σ : ℝ} {P : Measure Ω}

/-- Convenience constructor for `ProbabilityTheory.IsScaledGOEMatrix` from pointwise symmetry
`∀ ω, (N ω).IsHermitian`. -/
theorem IsScaledGOEMatrix.of_forall (hP : IsProbabilityMeasure P) (hHerm : ∀ ω, (N ω).IsHermitian)
    (hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ N ω u.1.1 u.1.2) P)
    (hdiag : ∀ i, HasLaw (fun ω ↦ N ω i i) (gaussianReal 0 ⟨2 * σ ^ 2, by positivity⟩) P)
    (hoff : ∀ i j, i < j → HasLaw (fun ω ↦ N ω i j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IsScaledGOEMatrix N σ P :=
  ⟨hP, Filter.Eventually.of_forall hHerm, hindep, hdiag, hoff⟩

/-- A scaled GOE matrix lives on a probability space. -/
theorem IsScaledGOEMatrix.isProbabilityMeasure (hN : IsScaledGOEMatrix N σ P) :
    IsProbabilityMeasure P :=
  hN.1

/-- A scaled GOE matrix is `P`-almost surely symmetric (`IsHermitian`). -/
theorem IsScaledGOEMatrix.ae_isHermitian (hN : IsScaledGOEMatrix N σ P) :
    ∀ᵐ ω ∂P, (N ω).IsHermitian :=
  hN.2.1

/-- `P`-almost everywhere entry symmetry `N ω j i = N ω i j` for a scaled GOE matrix. -/
theorem IsScaledGOEMatrix.ae_apply_symm (hN : IsScaledGOEMatrix N σ P) (i j : Fin n) :
    ∀ᵐ ω ∂P, N ω j i = N ω i j :=
  hN.ae_isHermitian.mono fun ω hω ↦ by simpa only [star_trivial] using hω.apply i j

/-- The upper-triangular entries of a scaled GOE matrix are mutually independent. -/
theorem IsScaledGOEMatrix.iIndepFun_upper (hN : IsScaledGOEMatrix N σ P) :
    iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ N ω u.1.1 u.1.2) P :=
  hN.2.2.1

/-- Diagonal entries of a scaled GOE matrix have law `gaussianReal 0 ⟨2 * σ ^ 2, _⟩`. -/
theorem IsScaledGOEMatrix.hasLaw_diag (hN : IsScaledGOEMatrix N σ P) (i : Fin n) :
    HasLaw (fun ω ↦ N ω i i) (gaussianReal 0 ⟨2 * σ ^ 2, by positivity⟩) P :=
  hN.2.2.2.1 i

/-- Strictly upper-triangular entries of a scaled GOE matrix have law
`gaussianReal 0 ⟨σ ^ 2, _⟩`. -/
theorem IsScaledGOEMatrix.hasLaw_of_lt (hN : IsScaledGOEMatrix N σ P) {i j : Fin n} (hij : i < j) :
    HasLaw (fun ω ↦ N ω i j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P :=
  hN.2.2.2.2 i j hij

/-- Distinct-index entries of a scaled GOE matrix have law `gaussianReal 0 ⟨σ ^ 2, _⟩`. -/
theorem IsScaledGOEMatrix.hasLaw_of_ne (hN : IsScaledGOEMatrix N σ P) {i j : Fin n} (hij : i ≠ j) :
    HasLaw (fun ω ↦ N ω i j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hN.hasLaw_of_lt hlt
  · exact (hN.hasLaw_of_lt hlt).congr (hN.ae_apply_symm j i)

/-- Every entry `(i, j)` of a scaled GOE matrix has law
`gaussianReal 0 (scaledGOEEntryVariance σ i j)`. -/
theorem IsScaledGOEMatrix.hasLaw_apply (hN : IsScaledGOEMatrix N σ P) (i j : Fin n) :
    HasLaw (fun ω ↦ N ω i j) (gaussianReal 0 (scaledGOEEntryVariance σ i j)) P := by
  by_cases h : i = j
  · subst h
    simpa only [scaledGOEEntryVariance_diag] using hN.hasLaw_diag i
  · simpa only [scaledGOEEntryVariance_of_ne σ h] using hN.hasLaw_of_ne h

/-- Every entry `(i, j)` of a scaled GOE matrix is `AEMeasurable` under `P`. -/
theorem IsScaledGOEMatrix.aemeasurable_apply (hN : IsScaledGOEMatrix N σ P) (i j : Fin n) :
    AEMeasurable (fun ω ↦ N ω i j) P :=
  (hN.hasLaw_apply i j).aemeasurable

/-- A scaled GOE matrix map `N : Ω → Matrix (Fin n) (Fin n) ℝ` is `AEMeasurable` under `P`. -/
theorem IsScaledGOEMatrix.aemeasurable (hN : IsScaledGOEMatrix N σ P) : AEMeasurable N P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hN.aemeasurable_apply i j

/-- Every entry `(i, j)` of a scaled GOE matrix is `P`-integrable. -/
theorem IsScaledGOEMatrix.integrable_apply (hN : IsScaledGOEMatrix N σ P) (i j : Fin n) :
    Integrable (fun ω ↦ N ω i j) P :=
  (hN.hasLaw_apply i j).integrable (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

/-- Every entry `(i, j)` of a scaled GOE matrix has expectation `0`. -/
theorem IsScaledGOEMatrix.integral_apply (hN : IsScaledGOEMatrix N σ P) (i j : Fin n) :
    ∫ ω, N ω i j ∂P = 0 := by
  rw [(hN.hasLaw_apply i j).integral_eq, integral_id_gaussianReal]

end IsScaledGOEMatrixAPI

/-! ### Equivalence with `IsGOEMatrix` and `scaledGOEMeasure` -/

private lemma hasLaw_const_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v v' : NNReal} (hX : HasLaw X (gaussianReal 0 v) P) (σ : ℝ)
    (hv : (v' : ℝ) = σ ^ 2 * v) :
    HasLaw (fun ω ↦ σ * X ω) (gaussianReal 0 v') P := by
  have hv_eq : NNReal.mk (σ ^ 2) (sq_nonneg σ) * v = v' := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    exact hv.symm
  have hmap : (gaussianReal 0 v).map (σ * ·) = gaussianReal 0 v' := by
    simpa only [mul_zero, hv_eq] using gaussianReal_map_const_mul (μ := 0) (v := v) σ
  refine ⟨(measurable_const_mul σ).comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [show (fun ω ↦ σ * X ω) = (σ * ·) ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul σ).aemeasurable hX.aemeasurable,
    hX.map_eq, hmap]

/-- A scaled GOE matrix with scale `σ = 1` is equivalent to an unscaled GOE matrix. -/
theorem isScaledGOEMatrix_one_iff_isGOEMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} :
    IsScaledGOEMatrix G 1 P ↔ IsGOEMatrix G P := by
  have h2 : (⟨2 * (1 : ℝ) ^ 2, by positivity⟩ : NNReal) = 2 := by
    apply Subtype.ext
    change 2 * (1 : ℝ) ^ 2 = (2 : ℝ)
    norm_num
  have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : NNReal) = 1 := by
    apply Subtype.ext
    change (1 : ℝ) ^ 2 = (1 : ℝ)
    norm_num
  rw [isScaledGOEMatrix_iff, isGOEMatrix_iff, h2, h1]
  rfl

/-- Scaling a real GOE matrix by `σ : ℝ` produces a scaled GOE matrix with parameter `σ`. -/
theorem IsGOEMatrix.smul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    (hG : IsGOEMatrix G P) (σ : ℝ) :
    IsScaledGOEMatrix (fun ω ↦ σ • G ω) σ P := by
  have hHerm : ∀ᵐ ω ∂P, (σ • G ω).IsHermitian :=
    hG.ae_isHermitian.mono fun ω hω ↦ Matrix.IsHermitian.ext fun i j ↦ by
      simpa only [Matrix.smul_apply, smul_eq_mul, star_trivial] using
        congrArg (σ * ·) (by simpa only [star_trivial] using hω.apply i j)
  have hindep : iIndepFun
      (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ (σ • G ω) u.1.1 u.1.2) P := by
    have hcomp := hG.iIndepFun_upper.comp (fun _ ↦ (σ * ·)) (fun _ ↦ measurable_const_mul σ)
    simpa only [Function.comp_def, Matrix.smul_apply, smul_eq_mul] using hcomp
  refine ⟨hG.isProbabilityMeasure, hHerm, hindep, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [Matrix.smul_apply, smul_eq_mul] using
      hasLaw_const_mul_gaussianReal (hG.hasLaw_diag i) σ (by change 2 * σ ^ 2 = σ ^ 2 * 2; ring)
  · simpa only [Matrix.smul_apply, smul_eq_mul] using
      hasLaw_const_mul_gaussianReal (hG.hasLaw_of_lt hij) σ (by change σ ^ 2 = σ ^ 2 * 1; ring)

private lemma scaledGOEMeasure_eq_map_pi (n : ℕ) (σ : ℝ) :
    scaledGOEMeasure n σ =
      (Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
        gaussianReal 0 (scaledGOEEntryVariance σ u.1.1 u.1.2)).map goeMatrixFromUpper := by
  let μ₀ : {p : Fin n × Fin n // p.1 ≤ p.2} → Measure ℝ :=
    fun u ↦ gaussianReal 0 (goeEntryVariance u.1.1 u.1.2)
  let μσ : {p : Fin n × Fin n // p.1 ≤ p.2} → Measure ℝ :=
    fun u ↦ gaussianReal 0 (scaledGOEEntryVariance σ u.1.1 u.1.2)
  let scale : ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) →
      ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    fun x u ↦ σ * x u
  have hscale_meas : Measurable scale :=
    measurable_pi_iff.mpr fun u ↦ (measurable_const_mul σ).comp (measurable_pi_apply u)
  have hcomm : (fun G : Matrix (Fin n) (Fin n) ℝ ↦ σ • G) ∘ goeMatrixFromUpper =
      goeMatrixFromUpper ∘ scale := by
    funext x
    ext i j
    by_cases hij : i ≤ j
    · simp only [Function.comp_apply, Matrix.smul_apply, smul_eq_mul,
        goeMatrixFromUpper_apply_of_le _ hij, scale]
    · have hji : j ≤ i := le_of_not_ge hij
      simp only [Function.comp_apply, Matrix.smul_apply, smul_eq_mul,
        goeMatrixFromUpper_apply_of_ge _ hji, scale]
  have hmap_scale : (Measure.pi μ₀).map scale = Measure.pi μσ := by
    have hindep : iIndepFun (fun u ↦ fun x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ ↦ σ * x u)
        (Measure.pi μ₀) :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ (σ * ·))
        (fun _ ↦ measurable_const_mul σ)
    have hlaw : ∀ u, HasLaw (fun x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ ↦ σ * x u)
        (μσ u) (Measure.pi μ₀) := by
      intro u
      have hev : HasLaw (fun x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ ↦ x u)
          (μ₀ u) (Measure.pi μ₀) :=
        (measurePreserving_eval μ₀ u).hasLaw
      refine hasLaw_const_mul_gaussianReal hev σ ?_
      by_cases heq : u.1.1 = u.1.2
      · rw [heq, scaledGOEEntryVariance_diag, goeEntryVariance_self]
        change 2 * σ ^ 2 = σ ^ 2 * 2
        ring
      · rw [scaledGOEEntryVariance_of_ne σ heq, goeEntryVariance_of_ne heq]
        change σ ^ 2 = σ ^ 2 * 1
        ring
    exact (hindep.hasLaw_pi hlaw).map_eq
  rw [scaledGOEMeasure_def, goeMatrixMeasure_def,
    Measure.map_map (measurable_smul_matrix n σ) measurable_goeMatrixFromUpper, hcomm,
    ← Measure.map_map measurable_goeMatrixFromUpper hscale_meas, hmap_scale]

/-- A scaled GOE matrix has law equal to the canonical measure
`ProbabilityTheory.scaledGOEMeasure n σ`. -/
theorem IsScaledGOEMatrix.hasLaw_scaledGOEMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hN : IsScaledGOEMatrix N σ P) :
    HasLaw N (scaledGOEMeasure n σ) P := by
  have hpi : HasLaw (fun ω u ↦ N ω u.1.1 u.1.2)
      (Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
        gaussianReal 0 (scaledGOEEntryVariance σ u.1.1 u.1.2)) P :=
    hN.iIndepFun_upper.hasLaw_pi fun u ↦ hN.hasLaw_apply u.1.1 u.1.2
  have hcomp : HasLaw (fun ω ↦ goeMatrixFromUpper (fun u ↦ N ω u.1.1 u.1.2))
      (scaledGOEMeasure n σ) P := by
    rw [scaledGOEMeasure_eq_map_pi]
    exact (hasLaw_map measurable_goeMatrixFromUpper.aemeasurable).comp hpi
  exact hcomp.congr (hN.ae_isHermitian.mono fun ω hω ↦ (goeMatrixFromUpper_eq_self hω).symm)

private lemma measurableSet_isHermitian_matrix (n : ℕ) :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian} =
      ⋂ i : Fin n, ⋂ j : Fin n, {A : Matrix (Fin n) (Fin n) ℝ | A j i = A i j} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ by simpa only [star_trivial] using h.apply i j,
      fun h ↦ Matrix.IsHermitian.ext fun i j ↦ by simpa only [star_trivial] using h i j⟩
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun ?_ ?_
  · exact (measurable_pi_apply i).comp (measurable_pi_apply j)
  · exact (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- The identity map on `Matrix (Fin n) (Fin n) ℝ` is a scaled GOE matrix under
`ProbabilityTheory.scaledGOEMeasure n σ`. -/
theorem isScaledGOEMatrix_id_scaledGOEMeasure (n : ℕ) (σ : ℝ) :
    IsScaledGOEMatrix id σ (scaledGOEMeasure n σ) := by
  let μπ : Measure ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      gaussianReal 0 (scaledGOEEntryVariance σ u.1.1 u.1.2)
  have haeHerm : ∀ᵐ A ∂scaledGOEMeasure n σ, A.IsHermitian := by
    rw [scaledGOEMeasure_eq_map_pi,
      ae_map_iff measurable_goeMatrixFromUpper.aemeasurable (measurableSet_isHermitian_matrix n)]
    exact Filter.Eventually.of_forall fun x ↦ isHermitian_goeMatrixFromUpper x
  let extract : Matrix (Fin n) (Fin n) ℝ → ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    fun A u ↦ A u.1.1 u.1.2
  have hextract_meas : Measurable extract :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1.2).comp (measurable_pi_apply u.1.1)
  have hcomp : extract ∘ goeMatrixFromUpper = id := by
    funext x u
    exact goeMatrixFromUpper_apply_of_le x u.2
  have hmap_extract : (scaledGOEMeasure n σ).map extract = μπ := by
    rw [scaledGOEMeasure_eq_map_pi, Measure.map_map hextract_meas measurable_goeMatrixFromUpper,
      hcomp, Measure.map_id]
  have hlaw_u : ∀ u : {p : Fin n × Fin n // p.1 ≤ p.2},
      HasLaw (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A u.1.1 u.1.2)
        (gaussianReal 0 (scaledGOEEntryVariance σ u.1.1 u.1.2)) (scaledGOEMeasure n σ) := by
    intro u
    have hev := (measurePreserving_eval (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      gaussianReal 0 (scaledGOEEntryVariance σ u.1.1 u.1.2)) u).hasLaw
    have hex : HasLaw extract μπ (scaledGOEMeasure n σ) :=
      ⟨hextract_meas.aemeasurable, hmap_extract⟩
    exact hev.comp hex
  have hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      fun A : Matrix (Fin n) (Fin n) ℝ ↦ A u.1.1 u.1.2) (scaledGOEMeasure n σ) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun u ↦ (hlaw_u u).aemeasurable]
    rw [show (fun (A : Matrix (Fin n) (Fin n) ℝ) u ↦ A u.1.1 u.1.2) = extract from rfl,
      hmap_extract]
    exact congrArg Measure.pi (funext fun u ↦ (hlaw_u u).map_eq.symm)
  refine ⟨inferInstance, haeHerm, hindep, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [id_eq, scaledGOEEntryVariance_diag] using hlaw_u ⟨(i, i), le_rfl⟩
  · simpa only [id_eq, scaledGOEEntryVariance_of_ne σ hij.ne] using hlaw_u ⟨(i, j), hij.le⟩

/-- On a probability space `(Ω, P)`, `N` is a scaled GOE matrix with parameter `σ` if and only if
`N` has law `ProbabilityTheory.scaledGOEMeasure n σ`. -/
theorem hasLaw_scaledGOEMeasure_iff_isScaledGOEMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    HasLaw N (scaledGOEMeasure n σ) P ↔ IsScaledGOEMatrix N σ P := by
  refine ⟨fun hN ↦ ?_, fun hN ↦ hN.hasLaw_scaledGOEMeasure⟩
  have hid := isScaledGOEMatrix_id_scaledGOEMeasure n σ
  have hae : ∀ᵐ ω ∂P, (N ω).IsHermitian := by
    have hset := measurableSet_isHermitian_matrix n
    rw [← hN.map_eq] at hid
    exact ae_of_ae_map hN.aemeasurable hid.ae_isHermitian
  let extract : Matrix (Fin n) (Fin n) ℝ → ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    fun A u ↦ A u.1.1 u.1.2
  have hextract_meas : Measurable extract :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1.2).comp (measurable_pi_apply u.1.1)
  have hlaw_u : ∀ u : {p : Fin n × Fin n // p.1 ≤ p.2},
      HasLaw (fun ω ↦ N ω u.1.1 u.1.2)
        (gaussianReal 0 (scaledGOEEntryVariance σ u.1.1 u.1.2)) P := by
    intro u
    exact (hid.hasLaw_apply u.1.1 u.1.2).comp hN
  have hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ N ω u.1.1 u.1.2)
      P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun u ↦ (hlaw_u u).aemeasurable]
    have hmap_ex : P.map (extract ∘ N) = (scaledGOEMeasure n σ).map extract := by
      rw [← AEMeasurable.map_map_of_aemeasurable hextract_meas.aemeasurable hN.aemeasurable,
        hN.map_eq]
    have hid_pi : (scaledGOEMeasure n σ).map extract =
        Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
          gaussianReal 0 (scaledGOEEntryVariance σ u.1.1 u.1.2) := by
      have h := hid.iIndepFun_upper.hasLaw_pi
        (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ hid.hasLaw_apply u.1.1 u.1.2)
      exact h.map_eq
    rw [show (fun ω u ↦ N ω u.1.1 u.1.2) = extract ∘ N from rfl, hmap_ex, hid_pi]
    exact congrArg Measure.pi (funext fun u ↦ (hlaw_u u).map_eq.symm)
  refine ⟨inferInstance, hae, hindep, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [scaledGOEEntryVariance_diag] using hlaw_u ⟨(i, i), le_rfl⟩
  · simpa only [scaledGOEEntryVariance_of_ne σ hij.ne] using hlaw_u ⟨(i, j), hij.le⟩

/-! ### Orthogonal Conjugation Invariance -/

private lemma goeMatrixMeasure_eq_map_stdGaussianMatrix (n : ℕ) :
    goeMatrixMeasure n =
      (TauCeti.Probability.stdGaussianMatrix n n).map symmetrizedGaussianMatrix := by
  have hpi_goe : HasLaw
      (fun x : Fin n × Fin n → ℝ ↦ symmetrizedGaussianMatrix fun i j ↦ x (i, j))
      (goeMatrixMeasure n) (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1) :=
    (isGOEMatrix_symmetrizedGaussianMatrix_pi n).hasLaw_goeMatrixMeasure
  have hstd := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n n).map_eq
  have hmeas_of : Measurable
      (fun x : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) :=
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n n).measurable
  rw [← hstd, Measure.map_map measurable_symmetrizedGaussianMatrix hmeas_of]
  exact hpi_goe.map_eq.symm

private lemma conj_symmetrizedGaussianMatrix {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℝ) :
    R * symmetrizedGaussianMatrix X * Rᵀ = symmetrizedGaussianMatrix (R * X * Rᵀ) := by
  rw [symmetrizedGaussianMatrix_def, symmetrizedGaussianMatrix_def]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.mul_assoc]

private lemma measurable_conj_matrix {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun G : Matrix (Fin n) (Fin n) ℝ ↦ R * G * Rᵀ) := by
  have hcont : Continuous (fun G : Matrix (Fin n) (Fin n) ℝ ↦ R * G * Rᵀ) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact hcont.measurable

/-- Orthogonal conjugation `G ↦ R * G * Rᵀ` preserves the canonical GOE probability measure
`ProbabilityTheory.goeMatrixMeasure n`. -/
theorem measurePreserving_conj_goeMatrixMeasure {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun G ↦ R * G * Rᵀ) (goeMatrixMeasure n) (goeMatrixMeasure n) := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hR
  have hmp_left : MeasurePreserving (fun X : Matrix (Fin n) (Fin n) ℝ ↦ R * X)
      (TauCeti.Probability.stdGaussianMatrix n n)
      (TauCeti.Probability.stdGaussianMatrix n n) :=
    TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix hRtR
  have hmp_right : MeasurePreserving (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X * Rᵀ)
      (TauCeti.Probability.stdGaussianMatrix n n)
      (TauCeti.Probability.stdGaussianMatrix n n) :=
    TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix
      (by simpa only [Matrix.transpose_transpose] using hRRt)
  have hmp_std : MeasurePreserving (fun X : Matrix (Fin n) (Fin n) ℝ ↦ R * X * Rᵀ)
      (TauCeti.Probability.stdGaussianMatrix n n)
      (TauCeti.Probability.stdGaussianMatrix n n) :=
    hmp_right.comp hmp_left
  refine ⟨measurable_conj_matrix R, ?_⟩
  rw [goeMatrixMeasure_eq_map_stdGaussianMatrix n,
    Measure.map_map (measurable_conj_matrix R) measurable_symmetrizedGaussianMatrix]
  have hcomp : (fun G ↦ R * G * Rᵀ) ∘ symmetrizedGaussianMatrix =
      symmetrizedGaussianMatrix ∘ (fun X ↦ R * X * Rᵀ) :=
    funext fun X ↦ conj_symmetrizedGaussianMatrix R X
  rw [hcomp, ← Measure.map_map measurable_symmetrizedGaussianMatrix (measurable_conj_matrix R),
    hmp_std.map_eq]

/-- Orthogonal conjugation `G ↦ R * G * Rᵀ` preserves the scaled GOE probability measure
`ProbabilityTheory.scaledGOEMeasure n σ`. -/
theorem measurePreserving_conj_scaledGOEMeasure {n : ℕ} (σ : ℝ) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun G ↦ R * G * Rᵀ) (scaledGOEMeasure n σ) (scaledGOEMeasure n σ) := by
  refine ⟨measurable_conj_matrix R, ?_⟩
  rw [scaledGOEMeasure_def,
    Measure.map_map (measurable_conj_matrix R) (measurable_smul_matrix n σ)]
  have hcomm : (fun G : Matrix (Fin n) (Fin n) ℝ ↦ R * G * Rᵀ) ∘ (fun G ↦ σ • G) =
      (fun G ↦ σ • G) ∘ (fun G ↦ R * G * Rᵀ) := by
    funext G
    simp only [Function.comp_apply, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcomm, ← Measure.map_map (measurable_smul_matrix n σ) (measurable_conj_matrix R),
    (measurePreserving_conj_goeMatrixMeasure hR).map_eq]

/-- Orthogonal conjugation `G ↦ R * G * Rᵀ` preserves the GOE property. -/
theorem IsGOEMatrix.conj_orthogonalGroup {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsGOEMatrix (fun ω ↦ R * G ω * Rᵀ) P := by
  have := hG.isProbabilityMeasure
  exact hasLaw_goeMatrixMeasure_iff_isGOEMatrix.mp
    ((measurePreserving_conj_goeMatrixMeasure hR).hasLaw.comp hG.hasLaw_goeMatrixMeasure)

/-- Transpose orthogonal conjugation `G ↦ Rᵀ * G * R` preserves the GOE property. -/
theorem IsGOEMatrix.conj_orthogonalGroup_transpose {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsGOEMatrix (fun ω ↦ Rᵀ * G ω * R) P := by
  have hRt : Rᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
      (by simpa only [Matrix.transpose_transpose] using
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR)
  simpa only [Matrix.transpose_transpose] using IsGOEMatrix.conj_orthogonalGroup hG hRt

/-- Orthogonal conjugation `N ↦ R * N * Rᵀ` preserves the scaled GOE property. -/
theorem IsScaledGOEMatrix.conj_orthogonalGroup {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω} (hN : IsScaledGOEMatrix N σ P)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsScaledGOEMatrix (fun ω ↦ R * N ω * Rᵀ) σ P := by
  have := hN.isProbabilityMeasure
  exact hasLaw_scaledGOEMeasure_iff_isScaledGOEMatrix.mp
    ((measurePreserving_conj_scaledGOEMeasure σ hR).hasLaw.comp hN.hasLaw_scaledGOEMeasure)

/-- Transpose orthogonal conjugation `N ↦ Rᵀ * N * R` preserves the scaled GOE property. -/
theorem IsScaledGOEMatrix.conj_orthogonalGroup_transpose {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω} (hN : IsScaledGOEMatrix N σ P)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsScaledGOEMatrix (fun ω ↦ Rᵀ * N ω * R) σ P := by
  have hRt : Rᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
      (by simpa only [Matrix.transpose_transpose] using
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR)
  simpa only [Matrix.transpose_transpose] using hN.conj_orthogonalGroup hRt

/-! ### Orthonormal Completion Helpers -/

private lemma le_of_isOrthonormalCols {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) : r ≤ n := by
  have hinj := hU.toLinearIsometry.injective
  have hle := LinearMap.finrank_le_finrank_of_injective (f := hU.toLinearIsometry.toLinearMap) hinj
  simpa only [finrank_euclideanSpace_fin] using hle

private lemma exists_orthogonal_extending_isOrthonormalCols {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    ∃ (hr : r ≤ n) (R : Matrix (Fin n) (Fin n) ℝ),
      R ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      ∀ (i : Fin n) (a : Fin r), R i ⟨a.1, lt_of_lt_of_le a.2 hr⟩ = U i a := by
  have hr : r ≤ n := le_of_isOrthonormalCols hU
  obtain ⟨U_perp, hUp, horth, _⟩ := Matrix.exists_isOrthonormalCols_compl hU
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hj : j.1 < r then U i ⟨j.1, hj⟩ else U_perp i ⟨j.1 - r, by omega⟩
  have hUtU : Uᵀ * U = 1 := (Matrix.isOrthonormalCols_iff).mp hU
  have hUptUp : U_perpᵀ * U_perp = 1 := (Matrix.isOrthonormalCols_iff).mp hUp
  have hUptU : U_perpᵀ * U = 0 := by
    have := congrArg Matrix.transpose horth
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using this
  have hRtR : Rᵀ * R = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, R]
    by_cases hj : j.1 < r <;> by_cases hk : k.1 < r
    · simp only [hj, hk, ↓reduceDIte]
      have h := congrFun (congrFun hUtU ⟨j.1, hj⟩) ⟨k.1, hk⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
      rw [h]
      simp [Fin.ext_iff]
    · simp only [hj, hk, ↓reduceDIte]
      have h := congrFun (congrFun horth ⟨j.1, hj⟩) ⟨k.1 - r, by omega⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      rw [h, Matrix.one_apply_ne (by intro heq; subst heq; exact hk hj)]
    · simp only [hj, hk, ↓reduceDIte]
      have h := congrFun (congrFun hUptU ⟨j.1 - r, by omega⟩) ⟨k.1, hk⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      rw [h, Matrix.one_apply_ne (by intro heq; subst heq; exact hj hk)]
    · simp only [hj, hk, ↓reduceDIte]
      have h := congrFun (congrFun hUptUp ⟨j.1 - r, by omega⟩) ⟨k.1 - r, by omega⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
      rw [h]
      have hiff : (⟨j.1 - r, by omega⟩ : Fin (n - r)) = ⟨k.1 - r, by omega⟩ ↔ j = k := by
        simp only [Fin.ext_iff]
        omega
      simp [hiff]
  refine ⟨hr, R, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hRtR, fun i a ↦ ?_⟩
  simp [R, a.2]

private lemma exists_orthogonal_extending_two_isOrthonormalCols {n r s : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hUV : Uᵀ * V = 0) :
    ∃ (hrs : r + s ≤ n) (R : Matrix (Fin n) (Fin n) ℝ),
      R ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (∀ (i : Fin n) (a : Fin r),
        R i ⟨a.1, lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right r s) hrs)⟩ = U i a) ∧
      (∀ (i : Fin n) (b : Fin s), R i ⟨r + b.1, by omega⟩ = V i b) := by
  let W : Matrix (Fin n) (Fin (r + s)) ℝ := Matrix.of fun i k ↦
    if hk : k.1 < r then U i ⟨k.1, hk⟩ else V i ⟨k.1 - r, by omega⟩
  have hUtU : Uᵀ * U = 1 := (Matrix.isOrthonormalCols_iff).mp hU
  have hVtV : Vᵀ * V = 1 := (Matrix.isOrthonormalCols_iff).mp hV
  have hVtU : Vᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUV
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using this
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, W]
    by_cases hj : j.1 < r <;> by_cases hk : k.1 < r
    · simp only [hj, hk, ↓reduceDIte]
      have h := congrFun (congrFun hUtU ⟨j.1, hj⟩) ⟨k.1, hk⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
      rw [h]
      simp [Fin.ext_iff]
    · simp only [hj, hk, ↓reduceDIte]
      have h := congrFun (congrFun hUV ⟨j.1, hj⟩) ⟨k.1 - r, by omega⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      rw [h, Matrix.one_apply_ne (by intro heq; subst heq; exact hk hj)]
    · simp only [hj, hk, ↓reduceDIte]
      have h := congrFun (congrFun hVtU ⟨j.1 - r, by omega⟩) ⟨k.1, hk⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      rw [h, Matrix.one_apply_ne (by intro heq; subst heq; exact hj hk)]
    · simp only [hj, hk, ↓reduceDIte]
      have h := congrFun (congrFun hVtV ⟨j.1 - r, by omega⟩) ⟨k.1 - r, by omega⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
      rw [h]
      have hiff : (⟨j.1 - r, by omega⟩ : Fin s) = ⟨k.1 - r, by omega⟩ ↔ j = k := by
        simp only [Fin.ext_iff]
        omega
      simp [hiff]
  obtain ⟨hrs, R, hR, hRW⟩ := exists_orthogonal_extending_isOrthonormalCols hW
  refine ⟨hrs, R, hR, fun i a ↦ ?_, fun i b ↦ ?_⟩
  · have h := hRW i ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_add_right r s)⟩
    simpa [W, a.2] using h
  · have h := hRW i ⟨r + b.1, by omega⟩
    have hnot : ¬ (r + b.1 < r) := by omega
    have hsub : (⟨r + b.1 - r, by omega⟩ : Fin s) = b := by ext; dsimp; omega
    simpa [W, hnot, hsub] using h

private lemma transpose_mul_mul_eq_submatrix {n r s : ℕ}
    (A R : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin n) (Fin s) ℝ)
    (ιU : Fin r → Fin n) (ιV : Fin s → Fin n)
    (hU : ∀ i a, R i (ιU a) = U i a) (hV : ∀ i b, R i (ιV b) = V i b) :
    Uᵀ * A * V = (Rᵀ * A * R).submatrix ιU ιV := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hV k b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hU i a]

/-! ### Orthonormal Projections, Principal Submatrices, and Block Independence -/

/-- Compressing a scaled GOE matrix `N` by an orthonormal-column matrix
`U : Matrix (Fin n) (Fin r) ℝ` produces an `r × r` scaled GOE matrix `Uᵀ * N * U` with the same
scale parameter `σ`. -/
theorem IsScaledGOEMatrix.submatrix_isOrthonormalCols {Ω : Type*} [MeasurableSpace Ω]
    {n r : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hN : IsScaledGOEMatrix N σ P) {U : Matrix (Fin n) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    IsScaledGOEMatrix (fun ω ↦ Uᵀ * N ω * U) σ P := by
  obtain ⟨hr, R, hR, hRU⟩ := exists_orthogonal_extending_isOrthonormalCols hU
  let ι : Fin r → Fin n := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hr⟩
  have hι_strict : StrictMono ι := fun a b hab ↦ hab
  let M : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ Rᵀ * N ω * R
  have hM : IsScaledGOEMatrix M σ P := hN.conj_orthogonalGroup_transpose hR
  have heq : (fun ω ↦ Uᵀ * N ω * U) = fun ω ↦ (M ω).submatrix ι ι := by
    funext ω
    exact transpose_mul_mul_eq_submatrix (N ω) R U U ι ι hRU hRU
  rw [heq]
  have hHerm : ∀ᵐ ω ∂P, ((M ω).submatrix ι ι).IsHermitian :=
    hM.ae_isHermitian.mono fun ω hω ↦ Matrix.IsHermitian.ext fun a b ↦ by
      simpa only [Matrix.submatrix_apply, star_trivial] using hω.apply (ι a) (ι b)
  let emb : {p : Fin r × Fin r // p.1 ≤ p.2} → {p : Fin n × Fin n // p.1 ≤ p.2} :=
    fun u ↦ ⟨(ι u.1.1, ι u.1.2), hι_strict.monotone u.2⟩
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext
    · exact hι_strict.injective (congrArg (fun w ↦ w.1.1) huv)
    · exact hι_strict.injective (congrArg (fun w ↦ w.1.2) huv)
  have hindep : iIndepFun (fun u : {p : Fin r × Fin r // p.1 ≤ p.2} ↦
      fun ω ↦ ((M ω).submatrix ι ι) u.1.1 u.1.2) P := by
    simpa only [Matrix.submatrix_apply, Function.comp_def, emb] using
      hM.iIndepFun_upper.precomp hemb_inj
  refine ⟨hM.isProbabilityMeasure, hHerm, hindep, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [Matrix.submatrix_apply] using hM.hasLaw_diag (ι i)
  · simpa only [Matrix.submatrix_apply] using hM.hasLaw_of_lt (hι_strict hij)

private lemma map_smul_stdGaussianMatrix_eq_map_pi (r s : ℕ) (σ : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix r s).map (fun M ↦ σ • M) =
      (Measure.pi fun _ : Fin r × Fin s ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun x : Fin r × Fin s → ℝ ↦ Matrix.of fun a b ↦ x (a, b)) := by
  let fromPi : (Fin r × Fin s → ℝ) → Matrix (Fin r) (Fin s) ℝ :=
    fun x ↦ Matrix.of fun a b ↦ x (a, b)
  let scale : (Fin r × Fin s → ℝ) → (Fin r × Fin s → ℝ) := fun x p ↦ σ * x p
  have hfromPi_meas : Measurable fromPi :=
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix r s).measurable
  have hscale_meas : Measurable scale :=
    measurable_pi_iff.mpr fun p ↦ (measurable_const_mul σ).comp (measurable_pi_apply p)
  have hsmul_meas : Measurable (fun M : Matrix (Fin r) (Fin s) ℝ ↦ σ • M) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_const_mul σ).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hstd := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix r s).map_eq
  have hcomm : (fun M : Matrix (Fin r) (Fin s) ℝ ↦ σ • M) ∘ fromPi = fromPi ∘ scale := by
    funext x
    ext a b
    simp [fromPi, scale]
  have hmap_scale :
      (Measure.pi fun _ : Fin r × Fin s ↦ gaussianReal 0 1).map scale =
        Measure.pi fun _ : Fin r × Fin s ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    have hindep : iIndepFun (fun p ↦ fun x : Fin r × Fin s → ℝ ↦ σ * x p)
        (Measure.pi fun _ : Fin r × Fin s ↦ gaussianReal 0 1) :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ (σ * ·))
        (fun _ ↦ measurable_const_mul σ)
    have hlaw : ∀ p : Fin r × Fin s, HasLaw (fun x : Fin r × Fin s → ℝ ↦ σ * x p)
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
        (Measure.pi fun _ : Fin r × Fin s ↦ gaussianReal 0 1) := by
      intro p
      have hev : HasLaw (fun x : Fin r × Fin s → ℝ ↦ x p)
          (gaussianReal 0 1) (Measure.pi fun _ : Fin r × Fin s ↦ gaussianReal 0 1) :=
        (measurePreserving_eval (fun _ : Fin r × Fin s ↦ gaussianReal 0 1) p).hasLaw
      exact hasLaw_const_mul_gaussianReal hev σ (by change σ ^ 2 = σ ^ 2 * 1; ring)
    exact (hindep.hasLaw_pi hlaw).map_eq
  rw [← hstd, Measure.map_map hsmul_meas hfromPi_meas, hcomm,
    ← Measure.map_map hfromPi_meas hscale_meas, hmap_scale]

/-- For mutually orthogonal orthonormal-column matrices `U` and `V`, the off-diagonal block
`Uᵀ * N * V` of a scaled GOE matrix `N` has the law of a `σ`-scaled standard Gaussian matrix. -/
theorem IsScaledGOEMatrix.hasLaw_offDiagBlock {Ω : Type*} [MeasurableSpace Ω]
    {n r s : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hN : IsScaledGOEMatrix N σ P)
    {U : Matrix (Fin n) (Fin r) ℝ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hUV : Uᵀ * V = 0) :
    HasLaw (fun ω ↦ Uᵀ * N ω * V)
      ((TauCeti.Probability.stdGaussianMatrix r s).map (fun M ↦ σ • M)) P := by
  obtain ⟨hrs, R, hR, hRU, hRV⟩ := exists_orthogonal_extending_two_isOrthonormalCols hU hV hUV
  let ιU : Fin r → Fin n := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right r s) hrs)⟩
  let ιV : Fin s → Fin n := fun b ↦ ⟨r + b.1, by omega⟩
  have hlt : ∀ a b, ιU a < ιV b := fun a b ↦ by
    change (ιU a).1 < (ιV b).1
    simp only [ιU, ιV]
    omega
  let M : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ Rᵀ * N ω * R
  have hM : IsScaledGOEMatrix M σ P := hN.conj_orthogonalGroup_transpose hR
  have heq : (fun ω ↦ Uᵀ * N ω * V) = fun ω ↦ (M ω).submatrix ιU ιV := by
    funext ω
    exact transpose_mul_mul_eq_submatrix (N ω) R U V ιU ιV hRU hRV
  rw [heq, map_smul_stdGaussianMatrix_eq_map_pi]
  let emb : Fin r × Fin s → {p : Fin n × Fin n // p.1 ≤ p.2} :=
    fun p ↦ ⟨(ιU p.1, ιV p.2), (hlt p.1 p.2).le⟩
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    have h1 : (ιU p.1).1 = (ιU q.1).1 := congrArg (fun w ↦ w.1.1.1) hpq
    have h2 : (ιV p.2).1 = (ιV q.2).1 := congrArg (fun w ↦ w.1.2.1) hpq
    apply Prod.ext
    · exact Fin.ext h1
    · exact Fin.ext (by simp only [ιV] at h2; omega)
  have hindep : iIndepFun (fun p : Fin r × Fin s ↦ fun ω ↦ M ω (ιU p.1) (ιV p.2)) P := by
    simpa only [Function.comp_def, emb] using hM.iIndepFun_upper.precomp hemb_inj
  have hpi : HasLaw (fun ω (p : Fin r × Fin s) ↦ M ω (ιU p.1) (ιV p.2))
      (Measure.pi fun _ : Fin r × Fin s ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P :=
    hindep.hasLaw_pi fun p ↦ hM.hasLaw_of_lt (hlt p.1 p.2)
  have hfromPi_meas : Measurable
      (fun x : Fin r × Fin s → ℝ ↦ Matrix.of fun a b ↦ x (a, b)) :=
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix r s).measurable
  have hcomp := (hasLaw_map hfromPi_meas.aemeasurable).comp hpi
  exact hcomp.congr (Filter.Eventually.of_forall fun ω ↦ by
    ext a b
    simp [Matrix.submatrix_apply])

private lemma indepFun_blocks_of_isScaledGOEMatrix {Ω : Type*} [MeasurableSpace Ω]
    {n r s : ℕ} {M : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hM : IsScaledGOEMatrix M σ P) (hrs : r + s ≤ n) :
    let ιU : Fin r → Fin n :=
      fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right r s) hrs)⟩
    let ιV : Fin s → Fin n := fun b ↦ ⟨r + b.1, by omega⟩
    IndepFun (fun ω ↦ (M ω).submatrix ιU ιU) (fun ω ↦ (M ω).submatrix ιV ιV) P ∧
    IndepFun (fun ω ↦ ((M ω).submatrix ιU ιU, (M ω).submatrix ιV ιV))
      (fun ω ↦ (M ω).submatrix ιU ιV) P := by
  intro ιU ιV
  let Idx := {p : Fin n × Fin n // p.1 ≤ p.2}
  obtain ⟨SU, hSU⟩ : ∃ S : Finset Idx, ∀ u, u ∈ S ↔ u.1.1.1 < r ∧ u.1.2.1 < r :=
    ⟨Finset.univ.filter fun u ↦ u.1.1.1 < r ∧ u.1.2.1 < r, fun u ↦ by simp⟩
  obtain ⟨SV, hSV⟩ : ∃ S : Finset Idx,
      ∀ u, u ∈ S ↔ r ≤ u.1.1.1 ∧ u.1.1.1 < r + s ∧ r ≤ u.1.2.1 ∧ u.1.2.1 < r + s :=
    ⟨Finset.univ.filter fun u ↦
      r ≤ u.1.1.1 ∧ u.1.1.1 < r + s ∧ r ≤ u.1.2.1 ∧ u.1.2.1 < r + s, fun u ↦ by simp⟩
  obtain ⟨SDiag, hSDiag⟩ : ∃ S : Finset Idx, ∀ u, u ∈ S ↔ u ∈ SU ∨ u ∈ SV :=
    ⟨SU ∪ SV, fun u ↦ Finset.mem_union⟩
  obtain ⟨SUV, hSUV⟩ : ∃ S : Finset Idx,
      ∀ u, u ∈ S ↔ u.1.1.1 < r ∧ r ≤ u.1.2.1 ∧ u.1.2.1 < r + s :=
    ⟨Finset.univ.filter fun u ↦ u.1.1.1 < r ∧ r ≤ u.1.2.1 ∧ u.1.2.1 < r + s, fun u ↦ by simp⟩
  have hdisj_UV : Disjoint SU SV := by
    rw [Finset.disjoint_left]
    intro u huU huV
    have h1 := (hSU u).mp huU
    have h2 := (hSV u).mp huV
    omega
  have hdisj_diag_off : Disjoint SDiag SUV := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h2 := (hSUV u).mp hu2
    rcases (hSDiag u).mp hu1 with hU | hV
    · have := (hSU u).mp hU; omega
    · have := (hSV u).mp hV; omega
  have hmeas_entry : ∀ u : Idx, AEMeasurable (fun ω ↦ M ω u.1.1 u.1.2) P :=
    fun u ↦ hM.aemeasurable_apply u.1.1 u.1.2
  have hindep_UV_raw := hM.iIndepFun_upper.indepFun_finset₀ SU SV hdisj_UV hmeas_entry
  have hindep_diag_off_raw :=
    hM.iIndepFun_upper.indepFun_finset₀ SDiag SUV hdisj_diag_off hmeas_entry
  let buildU : (SU → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun f ↦
    goeMatrixFromUpper fun u ↦
      f ⟨⟨(ιU u.1.1, ιU u.1.2), u.2⟩, (hSU _).mpr ⟨u.1.1.2, u.1.2.2⟩⟩
  let buildV : (SV → ℝ) → Matrix (Fin s) (Fin s) ℝ := fun f ↦
    goeMatrixFromUpper fun u ↦
      f ⟨⟨(ιV u.1.1, ιV u.1.2), by
          change (ιV u.1.1).1 ≤ (ιV u.1.2).1
          simp only [ιV]
          have := u.2
          omega⟩, (hSV _).mpr (by simp only [ιV]; omega)⟩
  let buildUV : (SUV → ℝ) → Matrix (Fin r) (Fin s) ℝ := fun f ↦
    Matrix.of fun a b ↦
      f ⟨⟨(ιU a, ιV b), by
          change (ιU a).1 ≤ (ιV b).1
          simp only [ιU, ιV]
          omega⟩, (hSUV _).mpr (by simp only [ιU, ιV]; omega)⟩
  let buildDiag : (SDiag → ℝ) → Matrix (Fin r) (Fin r) ℝ × Matrix (Fin s) (Fin s) ℝ := fun f ↦
    (buildU fun u ↦ f ⟨u.1, (hSDiag u.1).mpr (Or.inl u.2)⟩,
     buildV fun u ↦ f ⟨u.1, (hSDiag u.1).mpr (Or.inr u.2)⟩)
  have hmeas_buildU : Measurable buildU :=
    measurable_goeMatrixFromUpper.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hmeas_buildV : Measurable buildV :=
    measurable_goeMatrixFromUpper.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hmeas_buildUV : Measurable buildUV :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hmeas_resU : Measurable (fun (f : SDiag → ℝ) (u : SU) ↦
      f ⟨u.1, (hSDiag u.1).mpr (Or.inl u.2)⟩) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hmeas_resV : Measurable (fun (f : SDiag → ℝ) (u : SV) ↦
      f ⟨u.1, (hSDiag u.1).mpr (Or.inr u.2)⟩) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hmeas_buildDiag : Measurable buildDiag :=
    (hmeas_buildU.comp hmeas_resU).prodMk (hmeas_buildV.comp hmeas_resV)
  have haeU : (fun ω ↦ buildU fun u : SU ↦ M ω u.1.1.1 u.1.1.2) =ᵐ[P]
      fun ω ↦ (M ω).submatrix ιU ιU :=
    hM.ae_isHermitian.mono fun ω hω ↦ by
      have hHermU : ((M ω).submatrix ιU ιU).IsHermitian :=
        Matrix.IsHermitian.ext fun a b ↦ by
          simpa only [Matrix.submatrix_apply, star_trivial] using hω.apply (ιU a) (ιU b)
      simpa only [buildU, Matrix.submatrix_apply] using goeMatrixFromUpper_eq_self hHermU
  have haeV : (fun ω ↦ buildV fun u : SV ↦ M ω u.1.1.1 u.1.1.2) =ᵐ[P]
      fun ω ↦ (M ω).submatrix ιV ιV :=
    hM.ae_isHermitian.mono fun ω hω ↦ by
      have hHermV : ((M ω).submatrix ιV ιV).IsHermitian :=
        Matrix.IsHermitian.ext fun a b ↦ by
          simpa only [Matrix.submatrix_apply, star_trivial] using hω.apply (ιV a) (ιV b)
      simpa only [buildV, Matrix.submatrix_apply] using goeMatrixFromUpper_eq_self hHermV
  have haeDiag : (fun ω ↦ buildDiag fun u : SDiag ↦ M ω u.1.1.1 u.1.1.2) =ᵐ[P]
      fun ω ↦ ((M ω).submatrix ιU ιU, (M ω).submatrix ιV ιV) :=
    (haeU.and haeV).mono fun ω ⟨h1, h2⟩ ↦ Prod.ext h1 h2
  have heqUV : (fun ω ↦ buildUV fun u : SUV ↦ M ω u.1.1.1 u.1.1.2) =
      fun ω ↦ (M ω).submatrix ιU ιV := by
    funext ω
    ext a b
    rfl
  refine ⟨?_, ?_⟩
  · exact IndepFun.congr (hindep_UV_raw.comp hmeas_buildU hmeas_buildV) haeU haeV
  · rw [← heqUV]
    exact IndepFun.congr (hindep_diag_off_raw.comp hmeas_buildDiag hmeas_buildUV) haeDiag
      Filter.EventuallyEq.rfl

/-- For mutually orthogonal orthonormal-column matrices `U` and `V`, the diagonal compressed
blocks `Uᵀ * N * U` and `Vᵀ * N * V` of a scaled GOE matrix `N` are independent. -/
theorem IsScaledGOEMatrix.indepFun_diagBlocks {Ω : Type*} [MeasurableSpace Ω]
    {n r s : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hN : IsScaledGOEMatrix N σ P)
    {U : Matrix (Fin n) (Fin r) ℝ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hUV : Uᵀ * V = 0) :
    IndepFun (fun ω ↦ Uᵀ * N ω * U) (fun ω ↦ Vᵀ * N ω * V) P := by
  obtain ⟨hrs, R, hR, hRU, hRV⟩ := exists_orthogonal_extending_two_isOrthonormalCols hU hV hUV
  let ιU : Fin r → Fin n := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right r s) hrs)⟩
  let ιV : Fin s → Fin n := fun b ↦ ⟨r + b.1, by omega⟩
  have hM := hN.conj_orthogonalGroup_transpose hR
  have h := (indepFun_blocks_of_isScaledGOEMatrix hM hrs).1
  have heqU : (fun ω ↦ Uᵀ * N ω * U) = fun ω ↦ (Rᵀ * N ω * R).submatrix ιU ιU :=
    funext fun ω ↦ transpose_mul_mul_eq_submatrix (N ω) R U U ιU ιU hRU hRU
  have heqV : (fun ω ↦ Vᵀ * N ω * V) = fun ω ↦ (Rᵀ * N ω * R).submatrix ιV ιV :=
    funext fun ω ↦ transpose_mul_mul_eq_submatrix (N ω) R V V ιV ιV hRV hRV
  rwa [heqU, heqV]

/-- For mutually orthogonal orthonormal-column matrices `U` and `V`, the joint pair of diagonal
compressed blocks `(Uᵀ * N * U, Vᵀ * N * V)` is independent of the off-diagonal block
`Uᵀ * N * V`. -/
theorem IsScaledGOEMatrix.indepFun_diag_offDiagBlocks {Ω : Type*} [MeasurableSpace Ω]
    {n r s : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hN : IsScaledGOEMatrix N σ P)
    {U : Matrix (Fin n) (Fin r) ℝ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hUV : Uᵀ * V = 0) :
    IndepFun (fun ω ↦ (Uᵀ * N ω * U, Vᵀ * N ω * V)) (fun ω ↦ Uᵀ * N ω * V) P := by
  obtain ⟨hrs, R, hR, hRU, hRV⟩ := exists_orthogonal_extending_two_isOrthonormalCols hU hV hUV
  let ιU : Fin r → Fin n := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right r s) hrs)⟩
  let ιV : Fin s → Fin n := fun b ↦ ⟨r + b.1, by omega⟩
  have hM := hN.conj_orthogonalGroup_transpose hR
  have h := (indepFun_blocks_of_isScaledGOEMatrix hM hrs).2
  have heqU : (fun ω ↦ Uᵀ * N ω * U) = fun ω ↦ (Rᵀ * N ω * R).submatrix ιU ιU :=
    funext fun ω ↦ transpose_mul_mul_eq_submatrix (N ω) R U U ιU ιU hRU hRU
  have heqV : (fun ω ↦ Vᵀ * N ω * V) = fun ω ↦ (Rᵀ * N ω * R).submatrix ιV ιV :=
    funext fun ω ↦ transpose_mul_mul_eq_submatrix (N ω) R V V ιV ιV hRV hRV
  have heqUV : (fun ω ↦ Uᵀ * N ω * V) = fun ω ↦ (Rᵀ * N ω * R).submatrix ιU ιV :=
    funext fun ω ↦ transpose_mul_mul_eq_submatrix (N ω) R U V ιU ιV hRU hRV
  have heqPair : (fun ω ↦ (Uᵀ * N ω * U, Vᵀ * N ω * V)) =
      fun ω ↦ ((Rᵀ * N ω * R).submatrix ιU ιU, (Rᵀ * N ω * R).submatrix ιV ιV) := by
    funext ω
    exact Prod.ext (congrFun heqU ω) (congrFun heqV ω)
  rwa [heqPair, heqUV]

/-- For mutually orthogonal orthonormal-column matrices `U` and `V`, the diagonal compressed block
`Uᵀ * N * U` is independent of the off-diagonal block `Uᵀ * N * V`. -/
theorem IsScaledGOEMatrix.indepFun_diag_offDiagBlock {Ω : Type*} [MeasurableSpace Ω]
    {n r s : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hN : IsScaledGOEMatrix N σ P)
    {U : Matrix (Fin n) (Fin r) ℝ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hUV : Uᵀ * V = 0) :
    IndepFun (fun ω ↦ Uᵀ * N ω * U) (fun ω ↦ Uᵀ * N ω * V) P :=
  (hN.indepFun_diag_offDiagBlocks hU hV hUV).comp measurable_fst measurable_id

/-! ### Exact Gaussian Laws of Orthonormal Bilinear Forms -/

/-- For orthonormal vectors `u, v : Fin n → ℝ`, the bilinear form `u ⬝ᵥ (N ω *ᵥ v)` of a scaled
GOE matrix `N` has law `gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem IsScaledGOEMatrix.hasLaw_bilinear_of_orthonormal {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hN : IsScaledGOEMatrix N σ P) {u v : Fin n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    HasLaw (fun ω ↦ u ⬝ᵥ (N ω *ᵥ v)) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
  let V : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    fin_cases a; fin_cases b
    simpa [U, Matrix.mul_apply, dotProduct] using hu
  have hV : V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    fin_cases a; fin_cases b
    simpa [V, Matrix.mul_apply, dotProduct] using hv
  have hUV : Uᵀ * V = 0 := by
    ext a b
    fin_cases a; fin_cases b
    simpa [U, V, Matrix.mul_apply, dotProduct] using huv
  obtain ⟨hrs, R, hR, hRU, hRV⟩ := exists_orthogonal_extending_two_isOrthonormalCols hU hV hUV
  let ιU : Fin 1 → Fin n := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right 1 1) hrs)⟩
  let ιV : Fin 1 → Fin n := fun b ↦ ⟨1 + b.1, by omega⟩
  have hlt : ιU 0 < ιV 0 := by
    change (ιU 0).1 < (ιV 0).1
    simp [ιU, ιV]
  have hM := hN.conj_orthogonalGroup_transpose hR
  have heq : (fun ω ↦ u ⬝ᵥ (N ω *ᵥ v)) = fun ω ↦ (Rᵀ * N ω * R) (ιU 0) (ιV 0) := by
    funext ω
    have hsub := congrFun (congrFun (transpose_mul_mul_eq_submatrix (N ω) R U V ιU ιV hRU hRV) 0) 0
    simp only [Matrix.submatrix_apply] at hsub
    rw [← hsub]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, V, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact hM.hasLaw_of_lt hlt

private lemma hasLaw_finset_sum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {v : ι → NNReal}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P)
    (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal 0 (∑ i ∈ s, v i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  | @insert a s ha ih =>
    have hmeas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hlaw i).aemeasurable
    have hind : IndepFun (fun ω ↦ ∑ i ∈ s, X i ω) (X a) P := by
      have h := hindep.indepFun_finsetSum_of_notMem₀ hmeas ha
      have hsum_eq : (∑ j ∈ s, X j) = fun ω ↦ ∑ i ∈ s, X i ω :=
        funext fun ω ↦ Finset.sum_apply ω s X
      rwa [hsum_eq] at h
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind.symm (hlaw a) ih
    have heq_fun : (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
        X a + fun ω ↦ ∑ i ∈ s, X i ω := by
      funext ω
      simp [Finset.sum_insert ha]
    rw [heq_fun, Finset.sum_insert ha]
    exact ⟨(hlaw a).aemeasurable.add ih.aemeasurable, by simpa only [add_zero] using hadd⟩

/-- For an orthogonal matrix `R ∈ O(n)` with columns `u k := fun i ↦ R i k`, fixed index `j`,
and weights `c : Fin n → ℝ`, the linear combination `∑ k ≠ j, c k * (u j ⬝ᵥ (N ω *ᵥ u k))`
of off-diagonal bilinear forms has exact centered Gaussian law with variance
`σ ^ 2 * ∑ k ≠ j, c k ^ 2`. -/
theorem IsScaledGOEMatrix.hasLaw_sum_bilinear_ne {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {N : Ω → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω}
    (hN : IsScaledGOEMatrix N σ P) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) (c : Fin n → ℝ) :
    HasLaw
      (fun ω ↦ ∑ k ∈ Finset.univ.erase j, c k * ((fun i ↦ R i j) ⬝ᵥ (N ω *ᵥ (fun i ↦ R i k))))
      (gaussianReal 0 ⟨σ ^ 2 * ∑ k ∈ Finset.univ.erase j, c k ^ 2, by positivity⟩) P := by
  have := hN.isProbabilityMeasure
  let M : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ Rᵀ * N ω * R
  have hM : IsScaledGOEMatrix M σ P := hN.conj_orthogonalGroup_transpose hR
  have hbilin : ∀ ω k, (fun i ↦ R i j) ⬝ᵥ (N ω *ᵥ (fun i ↦ R i k)) = M ω j k := by
    intro ω k
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  let emb : {k : Fin n // k ≠ j} → {p : Fin n × Fin n // p.1 ≤ p.2} :=
    fun k ↦ ⟨(min j k.1, max j k.1), min_le_max⟩
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ h
    have hmin : min j k₁.1 = min j k₂.1 := congrArg (fun w ↦ w.1.1) h
    have hmax : max j k₁.1 = max j k₂.1 := congrArg (fun w ↦ w.1.2) h
    apply Subtype.ext
    rcases lt_or_gt_of_ne k₁.2 with h1 | h1
    · rw [min_eq_right h1.le] at hmin
      rw [max_eq_left h1.le] at hmax
      rcases lt_or_gt_of_ne k₂.2 with h2 | h2
      · rw [min_eq_right h2.le] at hmin
        exact hmin
      · rw [max_eq_right h2.le] at hmax
        exact absurd hmax h2.ne
    · rw [min_eq_left h1.le] at hmin
      rw [max_eq_right h1.le] at hmax
      rcases lt_or_gt_of_ne k₂.2 with h2 | h2
      · rw [min_eq_right h2.le] at hmin
        exact absurd hmin.symm h2.ne
      · rw [max_eq_right h2.le] at hmax
        exact hmax
  have hindep_upper : iIndepFun
      (fun k : {k : Fin n // k ≠ j} ↦ fun ω ↦ c k.1 * M ω (min j k.1) (max j k.1)) P :=
    (hM.iIndepFun_upper.precomp hemb_inj).comp (fun k ↦ (c k.1 * ·))
      (fun k ↦ measurable_const_mul (c k.1))
  have hae_symm : ∀ k : {k : Fin n // k ≠ j},
      (fun ω ↦ c k.1 * M ω (min j k.1) (max j k.1)) =ᵐ[P] fun ω ↦ c k.1 * M ω j k.1 := by
    intro k
    rcases lt_or_gt_of_ne k.2 with hlt | hlt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact (hM.ae_apply_symm j k.1).mono fun ω hω ↦ congrArg (c k.1 * ·) hω
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  have hindep_row : iIndepFun (fun k : {k : Fin n // k ≠ j} ↦ fun ω ↦ c k.1 * M ω j k.1) P :=
    hindep_upper.congr hae_symm
  have hlaw_term : ∀ k : {k : Fin n // k ≠ j},
      HasLaw (fun ω ↦ c k.1 * M ω j k.1)
        (gaussianReal 0 ⟨σ ^ 2 * c k.1 ^ 2, by positivity⟩) P := by
    intro k
    refine hasLaw_const_mul_gaussianReal (hM.hasLaw_of_ne k.2.symm) (c k.1) ?_
    change σ ^ 2 * c k.1 ^ 2 = c k.1 ^ 2 * σ ^ 2
    ring
  have hsum := hasLaw_finset_sum_gaussianReal hindep_row hlaw_term Finset.univ
  have hsum_fun :
      (fun ω ↦ ∑ k : {k : Fin n // k ≠ j}, c k.1 * M ω j k.1) =
        fun ω ↦ ∑ k ∈ Finset.univ.erase j,
          c k * ((fun i ↦ R i j) ⬝ᵥ (N ω *ᵥ (fun i ↦ R i k))) := by
    funext ω
    simp_rw [hbilin ω]
    refine Finset.sum_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hsum_var :
      (∑ k : {k : Fin n // k ≠ j}, (⟨σ ^ 2 * c k.1 ^ 2, by positivity⟩ : ℝ≥0)) =
        ⟨σ ^ 2 * ∑ k ∈ Finset.univ.erase j, c k ^ 2, by positivity⟩ := by
    apply NNReal.eq
    have hcoe := NNReal.coe_sum Finset.univ
      (fun k : {k : Fin n // k ≠ j} ↦ (⟨σ ^ 2 * c k.1 ^ 2, by positivity⟩ : ℝ≥0))
    refine hcoe.trans ?_
    change ∑ k : {k : Fin n // k ≠ j}, σ ^ 2 * c k.1 ^ 2 =
      σ ^ 2 * ∑ k ∈ Finset.univ.erase j, c k ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  exact hsum_fun ▸ hsum_var ▸ hsum

/-! ### Nontrivial Witness -/

/-- Concrete `2 × 2` nontrivial witness with scale `σ = 3` and the non-diagonal rotation
`R = !![3 / 5, -4 / 5; 4 / 5, 3 / 5] ∈ O(2)`, exhibiting `IsScaledGOEMatrix`, orthogonal
conjugation invariance, and the exact centered Gaussian law `N(0, 9)` of the off-diagonal
bilinear form. -/
theorem exists_nontrivial_scaledGOEMatrix_conj_witness :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ,
      R ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      R 0 1 ≠ 0 ∧
      IsScaledGOEMatrix id 3 (scaledGOEMeasure 2 3) ∧
      IsScaledGOEMatrix (fun G ↦ R * G * Rᵀ) 3 (scaledGOEMeasure 2 3) ∧
      HasLaw (fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ (fun i ↦ R i 0) ⬝ᵥ (G *ᵥ (fun i ↦ R i 1)))
        (gaussianReal 0 ⟨3 ^ 2, sq_nonneg 3⟩) (scaledGOEMeasure 2 3) := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
  have hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply] <;> norm_num
  have hne : R 0 1 ≠ 0 := by
    simp [R]
  have hid : IsScaledGOEMatrix id 3 (scaledGOEMeasure 2 3) :=
    isScaledGOEMatrix_id_scaledGOEMeasure 2 3
  have hu : (fun i ↦ R i 0) ⬝ᵥ (fun i ↦ R i 0) = 1 := by
    simp [R, dotProduct, Fin.sum_univ_two]
    norm_num
  have hv : (fun i ↦ R i 1) ⬝ᵥ (fun i ↦ R i 1) = 1 := by
    simp [R, dotProduct, Fin.sum_univ_two]
    norm_num
  have huv : (fun i ↦ R i 0) ⬝ᵥ (fun i ↦ R i 1) = 0 := by
    simp [R, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨R, hR, hne, hid, hid.conj_orthogonalGroup hR,
    hid.hasLaw_bilinear_of_orthonormal hu hv huv⟩

end

end ProbabilityTheory
